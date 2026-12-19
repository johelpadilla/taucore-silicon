from __future__ import annotations

import subprocess
import sys

import numpy as np
from scipy.stats import rankdata

import taucore


def test_rtl_320_xor_parity_and_backend_equivalence() -> None:
    u1 = np.tile([0, 0, 1, 1], 80).astype(np.uint8)
    u2 = np.tile([0, 1, 0, 1], 80).astype(np.uint8)
    v_ok = (u1 ^ u2).astype(np.uint8)
    v_flt = u1.copy()

    r_py_ok = taucore.eval_rtl_320(u1, u2, v_ok, use_native=False)
    r_py_flt = taucore.eval_rtl_320(u1, u2, v_flt, use_native=False)

    assert r_py_ok["dyad_num_1v"] == 0
    assert r_py_ok["dyad_num_2v"] == 0
    assert r_py_ok["triad_parity_num"] == 320
    assert abs(r_py_flt["triad_parity_num"] - r_py_ok["triad_parity_num"]) == 320

    # If C11 backend is available, assert 0-bit discrepancy against NumPy LUT-16
    if taucore.get_backend_name() == "c11-native":
        r_c_ok = taucore.eval_rtl_320(u1, u2, v_ok, use_native=True)
        r_c_flt = taucore.eval_rtl_320(u1, u2, v_flt, use_native=True)
        assert r_c_ok == r_py_ok
        assert r_c_flt == r_py_flt


def test_biofouling_invariance_and_cancellation_kappa() -> None:
    rng = np.random.default_rng(123)
    x_base = rng.normal(0.0, 1.0, size=(4, 200))
    c_base = np.eye(4)
    c_cur = np.eye(4)
    # Exact balanced opposing shifts (+0.40 on edge (0,1), -0.40 on edge (2,3))
    c_cur[0, 1] = c_cur[1, 0] = 0.40
    c_cur[2, 3] = c_cur[3, 2] = -0.40

    tel = taucore.compute_cancellation_telemetry(c_cur, c_base)
    assert abs(tel["signed_shift_abs"]) < 1e-12
    assert tel["D_E"] > 0.13
    assert abs(tel["kappa"] - 1.0) < 1e-12

    # Strictly increasing C^1 biofouling map leaves rank correlations invariant
    x_fouled = np.exp(0.75 * x_base) + 0.25 * (x_base ** 3)
    r1 = np.corrcoef([rankdata(row) for row in x_base])
    r2 = np.corrcoef([rankdata(row) for row in x_fouled])
    assert float(np.max(np.abs(r1 - r2))) < 1e-12

    ac1 = taucore.detrended_vdw_ac1(np.cumsum(rng.normal(size=128)) + np.linspace(0, 25, 128))
    assert 0.3 < ac1 <= 1.0


def test_dyadic_concordance_and_triad_scan_equivalence() -> None:
    rng = np.random.default_rng(99)
    n_feat, n_samp = 36, 300  # non-multiple of 64 to verify tail_mask accuracy!
    feats = (rng.random((n_feat, n_samp)) < 0.5).astype(np.uint8)
    u1_b = np.array([0] * 150 + [1] * 150, dtype=np.uint8)
    u2_b = np.array([0] * 75 + [1] * 75 + [0] * 75 + [1] * 75, dtype=np.uint8)
    p = rng.permutation(n_samp)
    feats[4] = u1_b[p]
    feats[17] = u2_b[p]
    y = (feats[4] ^ feats[17]).astype(np.uint8)
    # Collinear clone pair (8, 9) must be annihilated by S_dir
    feats[8] = np.where(rng.random(n_samp) < 0.3, y, feats[8]).astype(np.uint8)
    feats[9] = feats[8].copy()

    hits_py, n_py = taucore.scan_triads(feats, y, top_k=5, use_native=False)
    assert n_py == (n_feat * (n_feat - 1)) // 2
    assert (hits_py[0]["i"], hits_py[0]["j"]) == (4, 17)
    assert hits_py[0]["s_dir_bits"] > 0.95
    assert hits_py[0]["marginal_phi_i"] < 1e-9

    mat_py = taucore.dyadic_concordance_packed(feats[:10], use_native=False)
    assert mat_py.shape == (10, 10)
    assert abs(mat_py[8, 9] - 1.0) < 1e-12

    if taucore.get_backend_name() == "c11-native":
        hits_c, n_c = taucore.scan_triads(feats, y, top_k=5, use_native=True)
        mat_c = taucore.dyadic_concordance_packed(feats[:10], use_native=True)
        assert n_c == n_py
        assert (hits_c[0]["i"], hits_c[0]["j"]) == (4, 17)
        assert abs(hits_c[0]["s_dir_bits"] - hits_py[0]["s_dir_bits"]) < 1e-12
        assert float(np.max(np.abs(mat_c - mat_py))) < 1e-12


def test_cli_demo_runs() -> None:
    proc = subprocess.run(
        [sys.executable, "-m", "taucore.cli", "demo"],
        capture_output=True,
        text=True,
        check=True,
    )
    assert "TauSilicon" in proc.stdout
    assert "TauShield" in proc.stdout
    assert "TriadScan" in proc.stdout
    assert "Parseval-Walsh" in proc.stdout


def test_walsh_parseval_spectrometer_and_zero_rng_null_tower() -> None:
    # 1. Intact 320-tick XOR gate: 100% triadic energy, 0% dyadic, K12Y_int = +320^3
    u1 = np.tile([0, 0, 1, 1], 80).astype(np.uint8)
    u2 = np.tile([0, 1, 0, 1], 80).astype(np.uint8)
    v_xor = (u1 ^ u2).astype(np.uint8)

    sp_xor = taucore.walsh_parseval_spectrum(u1, u2, v_xor)
    assert sp_xor["parseval_exact_match"] is True
    assert sp_xor["triadic_share"] == 1.0
    assert sp_xor["dyadic_share"] == 0.0
    assert sp_xor["marginal_share"] == 0.0
    assert sp_xor["k12v_cumulant_int"] == 320 ** 3

    nt_xor = taucore.analytic_null_tower_2x2x2(u1, u2, v_xor)
    assert nt_xor["zero_rng"] is True
    # Theorem 8: z_perm^2 = (W - 1)^2 / (W - 2) on intact balanced XOR
    expected_z_sq = (319.0 ** 2) / 318.0
    assert abs((nt_xor["z_perm_triad"] ** 2) - expected_z_sq) < 1e-9
    assert nt_xor["p_wald_triad"] < 1e-50
    assert nt_xor["g2_triad_df1"] > 400.0 and nt_xor["g2_dyad_df3"] < 1e-9

    # 2. Sparse independent co-zeros (90% zeros, factorized): naive w12v > 0, but delta_indep = K12Y = 0!
    # Build exact factorized table M = 10, a1 = a2 = aY = 1 (W = 1000 ticks, 90% zeros per channel)
    rows = []
    for x1 in [0] * 9 + [1]:
        for x2 in [0] * 9 + [1]:
            for xy in [0] * 9 + [1]:
                rows.append((x1, x2, xy))
    arr = np.array(rows, dtype=np.uint8)
    sp_sparse = taucore.walsh_parseval_spectrum(arr[:, 0], arr[:, 1], arr[:, 2])
    assert sp_sparse["parseval_exact_match"] is True
    assert sp_sparse["w12v"] == (10 - 2) ** 3 == 512  # naive unadjusted parity fires falsely!
    assert sp_sparse["delta_indep_int"] == 0          # Theorem 6: exact zero!
    assert sp_sparse["k12v_cumulant_int"] == 0        # Theorem 7: exact zero!
    nt_sparse = taucore.analytic_null_tower_2x2x2(arr[:, 0], arr[:, 1], arr[:, 2])
    assert nt_sparse["z_perm_triad"] == 0.0
    assert nt_sparse["p_wald_triad"] == 1.0
    assert nt_sparse["g2_indep_df4"] < 1e-10 and nt_sparse["g2_triad_df1"] < 1e-10

    # 3. Collinear upstream clone (X1 = X2) with independent sparse target Y: K12Y_int == 0!
    clone_rows = []
    for x1 in [0] * 7 + [1] * 3:
        for xy in [0] * 8 + [1] * 2:
            clone_rows.append((x1, x1, xy))
    carr = np.array(clone_rows, dtype=np.uint8)
    sp_clone = taucore.walsh_parseval_spectrum(carr[:, 0], carr[:, 1], carr[:, 2])
    assert sp_clone["parseval_exact_match"] is True
    assert sp_clone["delta_indep_int"] != 0           # marginal-only residual is non-zero due to X1=X2
    assert sp_clone["k12v_cumulant_int"] == 0         # Theorem 7: connected Walsh-Ursell cumulant == 0!
    nt_clone = taucore.analytic_null_tower_2x2x2(carr[:, 0], carr[:, 1], carr[:, 2])
    assert nt_clone["z_perm_triad"] == 0.0
    assert nt_clone["g2_triad_df1"] < 1e-10 and nt_clone["g2_dyad_df3"] > 50.0
