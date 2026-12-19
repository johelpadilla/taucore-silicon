"""
taucore.cli
Command-line interface (`taucore`) for instant 1-command verification and live demo
across all three open-source verticals (`TauSilicon`, `TauShield`, `TriadScan`).
"""

from __future__ import annotations

import argparse
import time

import numpy as np
from scipy.stats import rankdata

from . import (
    __version__,
    analytic_null_tower_2x2x2,
    compute_cancellation_telemetry,
    eval_rtl_320,
    get_backend_name,
    scan_triads,
    walsh_parseval_spectrum,
)


def cmd_demo() -> None:
    backend = get_backend_name()
    print("=" * 76)
    print(f"  TauCore v{__version__} — Open-Source & Patent-Free Bitwise Engine (Apache-2.0)")
    print(f"  Author: Johel Padilla-Villanueva, DrPH (ORCID: 0000-0002-5797-6931)")
    print(f"  Active POPCNT^3 Kernel Backend: {backend} | DOI: 10.5281/zenodo.24911042")
    print("=" * 76)

    # 1. Vertical 1: Combinatorial XOR Parity Gate Fault Detection (W = 320 bits)
    u1 = np.tile([0, 0, 1, 1], 80).astype(np.uint8)
    u2 = np.tile([0, 1, 0, 1], 80).astype(np.uint8)
    v_intact = (u1 ^ u2).astype(np.uint8)
    v_fault = u1.copy()

    r_ok = eval_rtl_320(u1, u2, v_intact)
    r_flt = eval_rtl_320(u1, u2, v_fault)
    sp_ok = walsh_parseval_spectrum(u1, u2, v_intact)
    nt_ok = analytic_null_tower_2x2x2(u1, u2, v_intact)
    print("\n[1] TauSilicon (40 B/ch RTL ALU Mirror on Balanced 2-Input XOR Gate):")
    print(
        f"    Intact Gate  -> Classical Dyadic Num = {r_ok['dyad_num_1v']:+d} (BLIND!), "
        f"Triadic Parity = {r_ok['triad_parity_num']:+d}"
    )
    print(
        f"    Severed U2   -> Classical Dyadic Num = {r_flt['dyad_num_1v']:+d}         , "
        f"Triadic Parity = {r_flt['triad_parity_num']:+d} (Instant Drop = 320!)"
    )
    print(
        f"    Parseval-Walsh Spectrometer -> Triadic Energy = {sp_ok['triadic_share'] * 100:.1f}%, "
        f"Dyadic = {sp_ok['dyadic_share'] * 100:.1f}% | Zero-RNG z_perm^(3) = {nt_ok['z_perm_triad']:+.2f} "
        f"(G2_triad = {nt_ok['g2_triad_df1']:.2f}, p = {nt_ok['p_g2_triad']:.2e})"
    )

    # 2. Vertical 2: Biofouling Invariance & Cancellation Telemetry
    rng = np.random.default_rng(42)
    x_clean = rng.normal(0, 1, size=(6, 256))
    x_shift = x_clean.copy()
    x_shift[1] = 0.85 * x_shift[0] + 0.3 * x_shift[1]
    x_shift[3] = -0.85 * x_shift[2] + 0.3 * x_shift[3]
    x_biofouled = np.exp(0.9 * x_shift) + 0.4 * (x_shift ** 3)

    c_base = np.corrcoef([rankdata(r) for r in x_clean])
    c_clean_s = np.corrcoef([rankdata(r) for r in x_shift])
    c_foul_s = np.corrcoef([rankdata(r) for r in x_biofouled])
    drift_err = float(np.max(np.abs(c_clean_s - c_foul_s)))
    tel = compute_cancellation_telemetry(c_foul_s, c_base)
    print("\n[2] TauShield (Zero-Calibration Sensor Biofouling & Cancellation):")
    print(f"    Exponential+Cubic Biofouling Rank Error = {drift_err:.8f} (Exact 0!)")
    print(
        f"    Net Signed Shift |Delta_bar| = {tel['signed_shift_abs']:.4f} vs Total D_E = "
        f"{tel['D_E']:.4f} (Cancellation kappa = {tel['kappa']:.3f})"
    )

    # 3. Vertical 3: Synthetic Lethality / Mixture Synergy Scan
    n_samples, n_features = 512, 256
    feats = (rng.random((n_features, n_samples)) < 0.5).astype(np.uint8)
    u1_b = np.array([0] * 256 + [1] * 256, dtype=np.uint8)
    u2_b = np.array([0] * 128 + [1] * 128 + [0] * 128 + [1] * 128, dtype=np.uint8)
    perm = rng.permutation(n_samples)
    feats[0] = u1_b[perm]
    feats[1] = u2_b[perm]
    y = (feats[0] ^ feats[1]).astype(np.uint8)
    feats[2] = np.where(rng.random(n_samples) < 0.25, y, feats[2]).astype(np.uint8)
    feats[3] = feats[2].copy()

    t0 = time.perf_counter()
    hits, n_eval = scan_triads(feats, y, top_k=3)
    dt = time.perf_counter() - t0
    top = hits[0]
    print(f"\n[3] TriadScan (64-Bit POPCNT^3 Synthetic-Lethality Scanner [{backend}]):")
    print(
        f"    Scanned {n_eval:,} candidate triads in {dt * 1000:.2f} ms "
        f"({(n_eval / max(dt, 1e-9)) / 1e6:.2f} million triads/s)"
    )
    print(
        f"    Top-1 Hit: pair ({top['i']}, {top['j']}) | S_dir = {top['s_dir_bits']:.4f} bits | "
        f"Marginal |phi| = ({top['marginal_phi_i']:.4f}, {top['marginal_phi_j']:.4f})"
    )
    print("=" * 76)


def main() -> None:
    parser = argparse.ArgumentParser(
        prog="taucore",
        description="TauCore Open-Source & Patent-Free 64-Bit POPCNT^3 Bitwise Engine CLI",
    )
    parser.add_argument("--version", action="version", version=f"taucore {__version__}")
    sub = parser.add_subparsers(dest="cmd")
    sub.add_parser("demo", help="Run instant 3-vertical live demonstration")
    sub.add_parser("backend", help="Print active POPCNT^3 execution backend")
    args = parser.parse_args()
    if args.cmd == "backend":
        print(get_backend_name())
    else:
        cmd_demo()


if __name__ == "__main__":
    main()
