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
