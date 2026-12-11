# `taucore-silicon` (`import taucore`) — Open-Source & Patent-Free 64-Bit `POPCNT³` Contingency Engine

[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-0B2545.svg)](https://opensource.org/licenses/Apache-2.0)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24911042.svg)](https://doi.org/10.5281/zenodo.24911042)
[![Lean 4.14.0](https://img.shields.io/badge/Lean_4.14.0-10_Theorems_%7C_0_sorry-B6862C.svg)](https://doi.org/10.5281/zenodo.24911042)

**Author:** Johel Padilla-Villanueva, DrPH (`ORCID: 0000-0002-5797-6931`)  
Department of Environmental Health, Graduate School of Public Health, Medical Sciences Campus, University of Puerto Rico, San Juan, PR, USA (`joel.padilla2@upr.edu`)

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
```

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
