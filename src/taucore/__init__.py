"""
taucore: Unified Bitwise-Ordinal Computing Engine (Apache-2.0, Patent-Free)
Author: Johel Padilla-Villanueva, DrPH (ORCID: 0000-0002-5797-6931)
DOI: 10.5281/zenodo.24911042

Provides a cross-platform, bit-exact 64-bit POPCNT^3 contingency engine across:
  1. Silicon Built-In Self-Repair (`eval_rtl_320`) — cycle-exact mirror of
     `taucore_bisr_compact64` (5,989 CMOS cells / 8.95 pJ at 7 nm FinFET).
  2. Calibration-Free Critical Telemetry & Cancellation Decomposition
     (`compute_cancellation_telemetry`, `detrended_vdw_ac1`, `dyadic_concordance_packed`).
  3. High-Throughput Synthetic-Lethality & Combinatorial Synergy Screening
     (`scan_triads`) with upstream collinear-clone annihilation (`S_dir`).

Automatically uses an optional compiled C11 shared library when available, or falls
back seamlessly to a bit-exact vectorized NumPy 16-bit LUT POPCNT kernel on any OS.
"""

from __future__ import annotations

import ctypes
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Dict, List, Optional, Tuple

import numpy as np
from scipy.stats import norm, rankdata

__version__ = "1.0.0"

# Precomputed 16-bit hardware-exact POPCNT lookup table (65,536 entries, 64 KiB)
_POPCNT_LUT16 = np.array([bin(i).count("1") for i in range(65536)], dtype=np.int32)


class RTLReadout(ctypes.Structure):
    _fields_ = [
        ("c1", ctypes.c_int32),
        ("c2", ctypes.c_int32),
        ("cv", ctypes.c_int32),
        ("c12", ctypes.c_int32),
        ("c1v", ctypes.c_int32),
        ("c2v", ctypes.c_int32),
        ("c12v", ctypes.c_int32),
        ("c_xor3", ctypes.c_int32),
        ("c_xor12", ctypes.c_int32),
        ("dyad_num_1v", ctypes.c_int32),
        ("dyad_num_2v", ctypes.c_int32),
        ("triad_parity_num", ctypes.c_int32),
        ("clone_flag", ctypes.c_int32),
        ("soma_silent_flag", ctypes.c_int32),
    ]


_LIB: Optional[ctypes.CDLL] = None
_LIB_TRIED: bool = False


def _bind_cdll(lib: ctypes.CDLL) -> ctypes.CDLL:
    u64_p = ctypes.POINTER(ctypes.c_uint64)
    u8_p = ctypes.POINTER(ctypes.c_uint8)
    f64_p = ctypes.POINTER(ctypes.c_double)
    i32_p = ctypes.POINTER(ctypes.c_int32)

    lib.taucore_eval_rtl_320.argtypes = [u64_p, u64_p, u64_p, ctypes.POINTER(RTLReadout)]
    lib.taucore_eval_rtl_320.restype = None

    lib.taucore_pack_bits.argtypes = [u8_p, ctypes.c_int32, u64_p]
    lib.taucore_pack_bits.restype = None

    lib.taucore_dyadic_concordance_packed.argtypes = [
        u64_p,
        ctypes.c_int32,
        ctypes.c_int32,
        ctypes.c_int32,
        f64_p,
    ]
    lib.taucore_dyadic_concordance_packed.restype = None

    lib.taucore_scan_triads_against_target.argtypes = [
        u64_p,
        u64_p,
        ctypes.c_int32,
        ctypes.c_int32,
        ctypes.c_int32,
        f64_p,
        i32_p,
        i32_p,
        f64_p,
        f64_p,
        ctypes.c_int32,
    ]
    lib.taucore_scan_triads_against_target.restype = ctypes.c_int64
    return lib


def compile_native_c11(force: bool = False) -> Optional[ctypes.CDLL]:
    """
    Optionally compiles the bundled ANSI C11 kernel (`c/taucore.c`) into a platform
    shared library inside the user's temporary cache directory if `cc`/`clang`/`gcc` exists.
    Returns the loaded `ctypes.CDLL`, or `None` if no C compiler is available.
    """
    global _LIB, _LIB_TRIED
    if _LIB is not None and not force:
        return _LIB

    c_src = Path(__file__).resolve().parent / "c" / "taucore.c"
    if not c_src.exists():
        return None

    ext = ".dylib" if sys.platform == "darwin" else (".dll" if os.name == "nt" else ".so")
    cache_dir = Path(tempfile.gettempdir()) / f"taucore_c11_v{__version__}_{sys.platform}"
    cache_dir.mkdir(parents=True, exist_ok=True)
    out_lib = cache_dir / f"libtaucore{ext}"

    if force or not out_lib.exists():
        cc = shutil.which("cc") or shutil.which("clang") or shutil.which("gcc")
        if cc is None:
            return None
        cmd = [cc, "-O3", "-std=c11", "-shared"]
        if os.name != "nt":
            cmd.append("-fPIC")
        cmd.extend([str(c_src), "-lm", "-o", str(out_lib)])
        try:
            proc = subprocess.run(cmd, capture_output=True, text=True, timeout=20)
            if proc.returncode != 0:
                return None
        except Exception:
            return None

    try:
        _LIB = _bind_cdll(ctypes.CDLL(str(out_lib)))
        _LIB_TRIED = True
        return _LIB
    except Exception:
        return None


def get_backend_name(auto_compile: bool = True) -> str:
    """Returns `'c11-native'` when the C11 shared library is active, else `'numpy-lut16'`."""
    lib = get_lib(auto_compile=auto_compile)
    return "c11-native" if lib is not None else "numpy-lut16"


def get_lib(auto_compile: bool = True) -> Optional[ctypes.CDLL]:
    global _LIB, _LIB_TRIED
    if _LIB is not None:
        return _LIB
    if _LIB_TRIED:
        return None
    _LIB_TRIED = True

    here = Path(__file__).resolve().parent
    for name in ("libtaucore.dylib", "libtaucore.so", "libtaucore.dll"):
        cand = here / name
        if cand.exists():
            try:
                _LIB = _bind_cdll(ctypes.CDLL(str(cand)))
                return _LIB
            except Exception:
                pass

    if auto_compile and os.environ.get("TAUCORE_DISABLE_C11", "0") != "1":
        return compile_native_c11(force=False)
    return None


def _popcnt_u64_vec(words: np.ndarray) -> np.ndarray:
    """Vectorized exact population count over arbitrary-shape uint64 arrays using 16-bit LUT."""
    u16 = np.ascontiguousarray(words, dtype=np.uint64).view(np.uint16)
    counts16 = _POPCNT_LUT16[u16]
    new_shape = words.shape + (4,)
    return counts16.reshape(new_shape).sum(axis=-1, dtype=np.int32)


def pack_binary_matrix(bits_2d: np.ndarray, use_native: bool = True) -> Tuple[np.ndarray, int]:
    """Packs `(n_channels, n_samples)` binary `{0, 1}` array into `uint64` words (LSB-first per 64-bit word)."""
    arr = np.ascontiguousarray(bits_2d != 0, dtype=np.uint8)
    if arr.ndim != 2:
        raise ValueError(f"Expected 2D binary array (n_channels, n_samples), got shape {arr.shape}")
    n_ch, n_samp = arr.shape
    n_words = (n_samp + 63) // 64
    if n_samp == 0:
        return np.zeros((n_ch, 0), dtype=np.uint64), 0

    lib = get_lib() if use_native else None
    if lib is not None:
        packed = np.zeros((n_ch, n_words), dtype=np.uint64)
        for i in range(n_ch):
            lib.taucore_pack_bits(
                arr[i].ctypes.data_as(ctypes.POINTER(ctypes.c_uint8)),
                ctypes.c_int32(n_samp),
                packed[i].ctypes.data_as(ctypes.POINTER(ctypes.c_uint64)),
            )
        return packed, n_samp

    pad = n_words * 64 - n_samp
    if pad > 0:
        arr_pad = np.pad(arr, ((0, 0), (0, pad)), mode="constant", constant_values=0)
    else:
        arr_pad = arr
    blocks = arr_pad.reshape(n_ch, n_words, 64).astype(np.uint64)
    shifts = np.arange(64, dtype=np.uint64)
    packed = np.bitwise_or.reduce(blocks << shifts, axis=-1)
    return np.ascontiguousarray(packed, dtype=np.uint64), n_samp


def eval_rtl_320(
    u1_bits: np.ndarray,
    u2_bits: np.ndarray,
    v_bits: np.ndarray,
    use_native: bool = True,
) -> Dict[str, int]:
    """
    Cycle-exact mirror of `taucore_contingency_alu` (`5 x 64-bit` words, `W = 320` ticks = 40 B/channel).
    Matches Theorem 7 of `16_TauCoreSiliconBISR.lean` with zero bit discrepancy.
    """
    b1 = np.asarray(u1_bits, dtype=np.uint8).ravel()
    b2 = np.asarray(u2_bits, dtype=np.uint8).ravel()
    bv = np.asarray(v_bits, dtype=np.uint8).ravel()
    if len(b1) < 320 or len(b2) < 320 or len(bv) < 320:
        raise ValueError("eval_rtl_320 requires at least 320 binary ticks per channel.")

    lib = get_lib() if use_native else None
    packed, _ = pack_binary_matrix(np.vstack([b1[:320], b2[:320], bv[:320]]), use_native=use_native)
    if lib is not None:
        out = RTLReadout()
        lib.taucore_eval_rtl_320(
            packed[0].ctypes.data_as(ctypes.POINTER(ctypes.c_uint64)),
            packed[1].ctypes.data_as(ctypes.POINTER(ctypes.c_uint64)),
            packed[2].ctypes.data_as(ctypes.POINTER(ctypes.c_uint64)),
            ctypes.byref(out),
        )
        return {f[0]: int(getattr(out, f[0])) for f in out._fields_}

    u1_w, u2_w, v_w = packed[0], packed[1], packed[2]
    a12 = u1_w & u2_w
    c1 = int(_popcnt_u64_vec(u1_w).sum())
    c2 = int(_popcnt_u64_vec(u2_w).sum())
    cv = int(_popcnt_u64_vec(v_w).sum())
    c12 = int(_popcnt_u64_vec(a12).sum())
    c1v = int(_popcnt_u64_vec(u1_w & v_w).sum())
    c2v = int(_popcnt_u64_vec(u2_w & v_w).sum())
    c12v = int(_popcnt_u64_vec(a12 & v_w).sum())
    cx3 = int(_popcnt_u64_vec(u1_w ^ u2_w ^ v_w).sum())
    cx12 = int(_popcnt_u64_vec(u1_w ^ u2_w).sum())

    return {
        "c1": c1,
        "c2": c2,
        "cv": cv,
        "c12": c12,
        "c1v": c1v,
        "c2v": c2v,
        "c12v": c12v,
        "c_xor3": cx3,
        "c_xor12": cx12,
        "dyad_num_1v": 320 * c1v - c1 * cv,
        "dyad_num_2v": 320 * c2v - c2 * cv,
        "triad_parity_num": 320 - 2 * cx3,
        "clone_flag": 1 if (cx12 <= 8 or cx12 >= 312) else 0,
        "soma_silent_flag": 1 if cv == 0 else 0,
    }


def dyadic_concordance_packed(
    bits_2d: np.ndarray,
    use_native: bool = True,
) -> np.ndarray:
    """
    Computes the exact pairwise binary Kendall tau_b / phi concordance matrix across
    `n_channels` binary streams of length `W` using 64-bit POPCNT:
      tau_b(u, v) = (W * POPCNT(X_u & X_v) - c_u * c_v) / sqrt(c_u * (W - c_u) * c_v * (W - c_v))
    """
    packed, n_samp = pack_binary_matrix(bits_2d, use_native=use_native)
    n_ch, n_words = packed.shape
    if n_samp == 0:
        return np.eye(n_ch, dtype=np.float64)

    lib = get_lib() if use_native else None
    if lib is not None:
        out = np.zeros((n_ch, n_ch), dtype=np.float64)
        lib.taucore_dyadic_concordance_packed(
            packed.ctypes.data_as(ctypes.POINTER(ctypes.c_uint64)),
            ctypes.c_int32(n_ch),
            ctypes.c_int32(n_words),
            ctypes.c_int32(n_samp),
            out.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        )
        return out

    tail_bits = n_samp & 63
    if tail_bits:
        tail_mask = np.uint64((1 << tail_bits) - 1)
        packed = packed.copy()
        packed[:, -1] &= tail_mask

    W = float(n_samp)
    counts = _popcnt_u64_vec(packed).sum(axis=-1).astype(np.float64)
    var_vec = counts * (W - counts)
    out = np.eye(n_ch, dtype=np.float64)
    for i in range(n_ch):
        if var_vec[i] <= 1e-12:
            continue
        inter = _popcnt_u64_vec(packed[i + 1 :] & packed[i]).sum(axis=-1).astype(np.float64)
        denom = np.sqrt(var_vec[i] * var_vec[i + 1 :])
        valid = denom > 1e-12
        tau_row = np.zeros(n_ch - i - 1, dtype=np.float64)
        tau_row[valid] = (W * inter[valid] - counts[i] * counts[i + 1 :][valid]) / denom[valid]
        out[i, i + 1 :] = tau_row
        out[i + 1 :, i] = tau_row
    return out


def compute_cancellation_telemetry(
    tau_cur: np.ndarray,
    tau_base: np.ndarray,
) -> Dict[str, float]:
    """Exact edge-shift cancellation decomposition: `D_E = |Delta_bar| + C_E`, `kappa = C_E / D_E`."""
    n = tau_cur.shape[0]
    iu = np.triu_indices(n, k=1)
    deltas = tau_cur[iu] - tau_base[iu]
    d_e = float(np.mean(np.abs(deltas)))
    signed_abs = float(np.abs(np.mean(deltas)))
    c_e = max(0.0, d_e - signed_abs)
    kappa = (c_e / d_e) if d_e > 1e-12 else 0.0
    tau_s = float(np.mean(tau_cur[iu]))
    return {
        "tau_s": tau_s,
        "D_E": d_e,
        "signed_shift_abs": signed_abs,
        "C_E": c_e,
        "kappa": kappa,
    }


def detrended_vdw_ac1(x: np.ndarray) -> float:
    """Global-rank van der Waerden lag-1 autocorrelation after orthogonal linear detrending."""
    arr = np.asarray(x, dtype=np.float64).ravel()
    w = len(arr)
    if w < 3:
        return 0.0
    t = np.arange(w, dtype=np.float64)
    t_c = t - t.mean()
    x_c = arr - np.mean(arr)
    denom_t = float(np.dot(t_c, t_c))
    if denom_t > 1e-12:
        slope = float(np.dot(t_c, x_c)) / denom_t
        res = x_c - slope * t_c
    else:
        res = x_c
    ranks = rankdata(res, method="average")
    z = norm.ppf(ranks / (w + 1.0))
    z0, z1 = z[:-1] - np.mean(z[:-1]), z[1:] - np.mean(z[1:])
    den = float(np.sqrt(np.dot(z0, z0) * np.dot(z1, z1)))
    return float(np.dot(z0, z1) / den) if den > 1e-12 else 0.0


def _xlog2x_vec(counts: np.ndarray, inv_w: float) -> np.ndarray:
    out = np.zeros(counts.shape, dtype=np.float64)
    pos = counts > 0
    p = counts[pos].astype(np.float64) * inv_w
    out[pos] = p * np.log2(p)
    return out


def scan_triads(
    features_bin: np.ndarray,
    target_bin: np.ndarray,
    top_k: int = 20,
    use_native: bool = True,
) -> Tuple[List[Dict[str, float | int]], int]:
    """
    Scans all `(M choose 2)` feature pairs `{i, j}` against `target_bin` using 64-bit POPCNT^3
    8-cell reconstruction (Theorem 7) and clone-annihilating directed synergy `S_dir` (Theorem 8).
    """
    feat_arr = np.asarray(features_bin, dtype=np.uint8)
    targ_arr = np.asarray(target_bin, dtype=np.uint8).ravel()
    if feat_arr.ndim != 2 or feat_arr.shape[1] != targ_arr.shape[0]:
        raise ValueError(
            f"Incompatible shapes: features_bin={feat_arr.shape}, target_bin={targ_arr.shape}"
        )

    lib = get_lib() if use_native else None
    packed_f, n_samp = pack_binary_matrix(feat_arr, use_native=use_native)
    packed_y, _ = pack_binary_matrix(targ_arr[None, :], use_native=use_native)
    n_feat, n_words = packed_f.shape
    top_k = max(1, int(top_k))

    if lib is not None:
        scores = np.full(top_k, -1.0, dtype=np.float64)
        idx_i = np.full(top_k, -1, dtype=np.int32)
        idx_j = np.full(top_k, -1, dtype=np.int32)
        marg_i = np.zeros(top_k, dtype=np.float64)
        marg_j = np.zeros(top_k, dtype=np.float64)

        n_eval = int(
            lib.taucore_scan_triads_against_target(
                packed_f.ctypes.data_as(ctypes.POINTER(ctypes.c_uint64)),
                packed_y[0].ctypes.data_as(ctypes.POINTER(ctypes.c_uint64)),
                ctypes.c_int32(n_feat),
                ctypes.c_int32(n_words),
                ctypes.c_int32(n_samp),
                scores.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
                idx_i.ctypes.data_as(ctypes.POINTER(ctypes.c_int32)),
                idx_j.ctypes.data_as(ctypes.POINTER(ctypes.c_int32)),
                marg_i.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
                marg_j.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
                ctypes.c_int32(top_k),
            )
        )
        hits: List[Dict[str, float | int]] = []
        for k in range(top_k):
            if idx_i[k] >= 0 and scores[k] >= 0.0:
                hits.append(
                    {
                        "rank": k + 1,
                        "i": int(idx_i[k]),
                        "j": int(idx_j[k]),
                        "s_dir_bits": float(scores[k]),
                        "marginal_phi_i": float(marg_i[k]),
                        "marginal_phi_j": float(marg_j[k]),
                    }
                )
        return hits, n_eval

    # Vectorized NumPy LUT-16 POPCNT^3 fallback (exact bit-for-bit match to taucore.c)
    tail_bits = n_samp & 63
    pf = packed_f.copy()
    py = packed_y[0].copy()
    if tail_bits:
        tail_mask = np.uint64((1 << tail_bits) - 1)
        pf[:, -1] &= tail_mask
        py[-1] &= tail_mask

    W = int(n_samp)
    inv_w = 1.0 / float(W)
    cy = int(_popcnt_u64_vec(py).sum())
    hy = float(-(_xlog2x_vec(np.array([cy, W - cy]), inv_w).sum()))

    c_feat = _popcnt_u64_vec(pf).sum(axis=-1).astype(np.int32)
    c_fy = _popcnt_u64_vec(pf & py[None, :]).sum(axis=-1).astype(np.int32)

    n10_f = c_feat - c_fy
    n01_f = cy - c_fy
    n00_f = W - c_feat - cy + c_fy
    h_feat = -(_xlog2x_vec(c_feat, inv_w) + _xlog2x_vec(W - c_feat, inv_w))
    h_fy = -(
        _xlog2x_vec(n00_f, inv_w)
        + _xlog2x_vec(n01_f, inv_w)
        + _xlog2x_vec(n10_f, inv_w)
        + _xlog2x_vec(c_fy, inv_w)
    )
    mi_fy = np.maximum(0.0, h_feat + hy - h_fy)

    denom_phi = np.sqrt(
        c_feat.astype(np.float64)
        * (W - c_feat).astype(np.float64)
        * float(cy)
        * float(W - cy)
    )
    phi_fy = np.where(
        denom_phi > 1e-12,
        np.abs((float(W) * c_fy.astype(np.float64) - c_feat.astype(np.float64) * float(cy)) / np.maximum(denom_phi, 1e-12)),
        0.0,
    )

    top_scores = np.full(top_k, -1.0, dtype=np.float64)
    top_i = np.full(top_k, -1, dtype=np.int32)
    top_j = np.full(top_k, -1, dtype=np.int32)
    top_mi = np.zeros(top_k, dtype=np.float64)
    top_mj = np.zeros(top_k, dtype=np.float64)
    evaluated = 0

    for i in range(n_feat - 1):
        a12 = pf[i + 1 :] & pf[i]
        c12 = _popcnt_u64_vec(a12).sum(axis=-1).astype(np.int32)
        c12y = _popcnt_u64_vec(a12 & py[None, :]).sum(axis=-1).astype(np.int32)
        m = n_feat - 1 - i
        evaluated += m

        ci = c_feat[i]
        c1y = c_fy[i]
        cj = c_feat[i + 1 :]
        c2y = c_fy[i + 1 :]

        n111 = c12y
        n110 = c12 - c12y
        n101 = c1y - c12y
        n011 = c2y - c12y
        n100 = ci - c12 - c1y + c12y
        n010 = cj - c12 - c2y + c12y
        n001 = cy - c1y - c2y + c12y
        n000 = W - ci - cj - cy + c12 + c1y + c2y - c12y

        m11 = c12
        m10 = ci - c12
        m01 = cj - c12
        m00 = W - ci - cj + c12

        h_u12 = -(
            _xlog2x_vec(m00, inv_w)
            + _xlog2x_vec(m01, inv_w)
            + _xlog2x_vec(m10, inv_w)
            + _xlog2x_vec(m11, inv_w)
        )
        mi12 = np.maximum(0.0, h_feat[i] + h_feat[i + 1 :] - h_u12)

        h_u12y = -(
            _xlog2x_vec(n000, inv_w)
            + _xlog2x_vec(n001, inv_w)
            + _xlog2x_vec(n010, inv_w)
            + _xlog2x_vec(n011, inv_w)
            + _xlog2x_vec(n100, inv_w)
            + _xlog2x_vec(n101, inv_w)
            + _xlog2x_vec(n110, inv_w)
            + _xlog2x_vec(n111, inv_w)
        )
        mi_joint = h_u12 + hy - h_u12y
        s_dir_vec = np.maximum(0.0, mi_joint - mi_fy[i] - mi_fy[i + 1 :] - mi12)

        min_top = top_scores[-1]
        cand_idx = np.flatnonzero(s_dir_vec > min_top)
        for offset in cand_idx:
            s_val = float(s_dir_vec[offset])
            if s_val <= top_scores[-1]:
                continue
            j_idx = i + 1 + int(offset)
            pos = top_k - 1
            while pos > 0 and s_val > top_scores[pos - 1]:
                top_scores[pos] = top_scores[pos - 1]
                top_i[pos] = top_i[pos - 1]
                top_j[pos] = top_j[pos - 1]
                top_mi[pos] = top_mi[pos - 1]
                top_mj[pos] = top_mj[pos - 1]
                pos -= 1
            top_scores[pos] = s_val
            top_i[pos] = i
            top_j[pos] = j_idx
            top_mi[pos] = phi_fy[i]
            top_mj[pos] = phi_fy[j_idx]

    hits = []
    for k in range(top_k):
        if top_i[k] >= 0 and top_scores[k] >= 0.0:
            hits.append(
                {
                    "rank": k + 1,
                    "i": int(top_i[k]),
                    "j": int(top_j[k]),
                    "s_dir_bits": float(top_scores[k]),
                    "marginal_phi_i": float(top_mi[k]),
                    "marginal_phi_j": float(top_mj[k]),
                }
            )
    return hits, evaluated


__all__ = [
    "__version__",
    "RTLReadout",
    "compile_native_c11",
    "get_backend_name",
    "pack_binary_matrix",
    "eval_rtl_320",
    "dyadic_concordance_packed",
    "compute_cancellation_telemetry",
    "detrended_vdw_ac1",
    "scan_triads",
]
