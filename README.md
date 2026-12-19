# `taucore-silicon` (`import taucore`) — Open-Source & Patent-Free 64-Bit `POPCNT³` Contingency Engine

[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-0B2545.svg)](https://opensource.org/licenses/Apache-2.0)
[![Lean 4.14.0 & Pytest CI](https://github.com/johelpadilla/taucore-silicon/actions/workflows/ci_lean_and_pages.yml/badge.svg)](https://github.com/johelpadilla/taucore-silicon/actions/workflows/ci_lean_and_pages.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24911042.svg)](https://doi.org/10.5281/zenodo.24911042)
[![Lean 4.14.0](https://img.shields.io/badge/Lean_4.14.0-20_Theorems_%7C_0_sorry_%7C_#print_axioms-B6862C.svg)](lean/)
[![Live Interactive Studio](https://img.shields.io/badge/Live_Web_Studio-Air--Gapped_HTML5-1E8449.svg)](https://johelpadilla.github.io/taucore-silicon/)

**Author:** Johel Padilla-Villanueva, DrPH (`ORCID: 0000-0002-5797-6931`)  
Department of Environmental Health, Graduate School of Public Health, Medical Sciences Campus, University of Puerto Rico, San Juan, PR, USA (`joel.padilla2@upr.edu`)

> **Launch Interactive Browser Workbench (Zero Install):** [**johelpadilla.github.io/taucore-silicon**](https://johelpadilla.github.io/taucore-silicon/) (or open [`docs/index.html`](docs/index.html) offline)

`taucore` exposes the cycle-exact 64-bit `POPCNT³` bitwise higher-order contingency engine across three scientific and engineering verticals, backed by machine-checked **Lean 4.14.0** proofs (`0 sorry`) and real **Yosys 0.71** CMOS synthesis (`5,989` standard cells, `8,405.5 NAND2 GE`, `437.09 µm²`, `8.95 pJ/scan` at `7 nm` FinFET):

1. **`TauSilicon` (`eval_rtl_320`)** — Label-free Built-In Self-Repair (BISR) mirror (`5 × 64-bit` = `40 B/channel` SRAM, `0` FP32 units) that overcomes complete dyadic blindness on combinatorial parity/XOR gates and balanced excitatory–inhibitory faults ($\kappa = 1$).
2. **`TauShield` (`compute_cancellation_telemetry`, `detrended_vdw_ac1`, `dyadic_concordance_packed`)** — Calibration-free sensor-drift/biofouling immunity and exact edge-shift cancellation decomposition ($D_E = |\bar{\Delta}_E| + C_E$, $\kappa = C_E / D_E \in [0, 1]$).
3. **`TriadScan` (`scan_triads`)** — High-throughput 8-cell $2\times 2\times 2$ contingency reconstruction in registers with upstream collinear-clone annihilation ($S_{\mathrm{dir}}$) for zero-marginal-effect synthetic-lethality and mixture screening.

Cross-platform execution automatically uses the bundled ANSI C11 kernel when a local C compiler (`clang`/`gcc`/`cc`) is present, or falls back seamlessly with **zero bit discrepancy** to a vectorized NumPy 16-bit LUT `POPCNT` engine on Linux, macOS, and Windows.

---

## Installation

```bash
pip install taucore-silicon
```

Run the instant 3-vertical verification demo from the terminal:

```bash
taucore demo
```

---

## Quickstart

```python
import numpy as np
import taucore

# 1. Cycle-exact 320-tick RTL mirror on a balanced 2-input XOR gate
u1 = np.tile([0, 0, 1, 1], 80).astype(np.uint8)
u2 = np.tile([0, 1, 0, 1], 80).astype(np.uint8)
v_ok = (u1 ^ u2).astype(np.uint8)
v_severed = u1.copy()  # branch u2 stuck-at-0

print(taucore.eval_rtl_320(u1, u2, v_ok)["triad_parity_num"])       # +320 (dyadic = 0)
print(taucore.eval_rtl_320(u1, u2, v_severed)["triad_parity_num"])  #    0 (instant 320 drop)

# 2. High-throughput zero-marginal-effect triad scan with clone annihilation
rng = np.random.default_rng(7)
X = (rng.random((64, 512)) < 0.5).astype(np.uint8)
y = (X[3] ^ X[19]).astype(np.uint8)
hits, n_eval = taucore.scan_triads(X, y, top_k=3)
print(f"Evaluated {n_eval} triads; Top-1 pair = ({hits[0]['i']}, {hits[0]['j']}), S_dir = {hits[0]['s_dir_bits']:.3f} bits")

# 3. Floating-point-free Parseval-Walsh spectrometer & Zero-RNG analytic null tower
spec = taucore.walsh_parseval_spectrum(u1, u2, v_ok)
tower = taucore.analytic_null_tower_2x2x2(u1, u2, v_ok)
print(spec["triadic_share"], spec["k12v_cumulant_int"])     # 1.0 (100% pure triadic), +32768000
print(tower["z_perm_triad"], tower["p_g2_triad"])           # +17.89, < 1e-90 (0 ms, Zero-RNG)
```

---

## Machine-Checked Lean 4.14.0 Crosswalk (`0 sorry`, `#print axioms` CI Audited)

All formal proofs in [`lean/`](lean/) compile on pure **Lean 4.14.0** with zero external dependencies, zero `sorry`, and zero custom axioms:

| Formal Module & Theorem | Mathematical Guarantee | `taucore` Python / C11 API |
| :--- | :--- | :--- |
| `16_TauCoreSiliconBISR.lean` · `thm1`, `thm2` | Universal dyadic & 2-subset blindness on XOR/parity gates vs. strict bitwise XOR positivity | `eval_rtl_320` (`triad_parity_num`) |
| `16_TauCoreSiliconBISR.lean` · `thm3` | Signed-mean blindness under balanced E–I faults ($\kappa = 1$) vs. $D_E > 0$ | `compute_cancellation_telemetry` |
| `16_TauCoreSiliconBISR.lean` · `thm5`, `thm6` | Exact monotone biofouling invariance & orthogonal detrended ramp restoration | `detrended_vdw_ac1` |
| `16_TauCoreSiliconBISR.lean` · `thm7`, `thm8` | Cycle-exact 8-cell $2\times 2\times 2$ `POPCNT³` reconstruction & upstream clone annihilation | `eval_rtl_320`, `scan_triads` |
| `26_WalshParseval...lean` · `thm1`, `thm2` | Canonical 6-part Classical-Barrier & Constructive-Tau-Rescue non-vacuity certificates | `eval_rtl_320`, `compute_cancellation_telemetry` |
| `26_WalshParseval...lean` · `thm3`, `thm4`, `thm5` | Zero-extra-memory `POPCNT` $\leftrightarrow$ Walsh bijection & exact integer Parseval partition ($E_{\mathrm{marg}} + E_{\mathrm{dyad}} + E_{\mathrm{triad}} = 8\sum n^2 - W^2$) | `walsh_parseval_spectrum` |
| `26_WalshParseval...lean` · `thm6`, `thm7` | Exact co-zero sparsity & collinear-clone annihilation of connected Walsh–Ursell cumulant $K_{12Y}^{\mathrm{int}}$ (`0` FP32) | `walsh_parseval_spectrum` (`k12v_cumulant_int`) |
| `26_WalshParseval...lean` · `thm8`, `thm10` | Exact finite-window order-3 permutation variance duality ($z_{\mathrm{perm}}^{(3)}$), 3-tier `df: 7 = 3 + 3 + 1` $G^2$ null tower & *Summa* Tomus IV type guardrails | `analytic_null_tower_2x2x2` |

---

## Citation & Patent-Free Pledge

Released under **Apache License 2.0** with mandatory attribution (`NOTICE`) and an irrevocable royalty-free defensive prior-art pledge.

```bibtex
@software{padilla_villanueva_2026_taucore,
  author    = {Padilla-Villanueva, Johel},
  title     = {{Bitwise Higher-Order Contingency Hardware Overcomes the Parity and Balanced-Fault Impossibility Barriers in Label-Free Neuromorphic Self-Repair (TauCore Open Silicon \& C11 Suite v1.0.0)}},
  year      = {2026},
  publisher = {Zenodo},
  version   = {1.0.0},
  doi       = {10.5281/zenodo.24911042},
  url       = {https://doi.org/10.5281/zenodo.24911042}
}
```
