/*
 * taucore.h
 * Unified High-Speed C11 Bitwise-Ordinal Engine (`TauCore`)
 * Powers all 3 verticals from a single 64-bit POPCNT / POPCNT^3 kernel:
 *   1. Silicon BISR (`TauSilicon`): cycle-exact 320-tick shift-register fault localization
 *   2. Critical Infrastructure & ICU (`TauShield`): calibration-free cancellation & root-cause
 *   3. Genomics & Environmental Mixtures (`TriadScan`): million-triad/s clone-safe synergy scan
 *
 * Author: Johel Padilla-Villanueva, DrPH
 */

#ifndef TAUCORE_H
#define TAUCORE_H

#include <stdint.h>
#include <stddef.h>

#ifdef __cplusplus
extern "C" {
#endif

/* Exact RTL-matching 320-tick contingency readout */
typedef struct {
    int32_t c1;
    int32_t c2;
    int32_t cv;
    int32_t c12;
    int32_t c1v;
    int32_t c2v;
    int32_t c12v;
    int32_t c_xor3;
    int32_t c_xor12;
    int32_t dyad_num_1v;
    int32_t dyad_num_2v;
    int32_t triad_parity_num;
    int32_t clone_flag;
    int32_t soma_silent_flag;
} taucore_rtl_readout_t;

void taucore_eval_rtl_320(
    const uint64_t u1_words[5],
    const uint64_t u2_words[5],
    const uint64_t v_words[5],
    taucore_rtl_readout_t *out
);

/* Pack binary {0,1} array of length N into ceil(N/64) uint64_t words */
void taucore_pack_bits(
    const uint8_t *bits,
    int32_t n_samples,
    uint64_t *out_words
);

/* Batch dyadic Kendall/phi concordance matrix & cancellation decomposition */
void taucore_dyadic_concordance_packed(
    const uint64_t *packed_channels, /* [n_channels * n_words] */
    int32_t n_channels,
    int32_t n_words,
    int32_t n_samples,
    double *out_tau_matrix           /* [n_channels * n_channels] */
);

/* Ultra-fast exhaustive / candidate POPCNT^3 triadic synergy scanner with clone rejection:
 * Evaluates all pairs (i < j) predicting target y across n_features packed bitvectors,
 * computing exact 2x2x2 mutual-information synergy S_dir = max(0, I(U1,U2;Y) - I(U1;Y) - I(U2;Y) - I(U1;U2))
 * and exact parity contrast |W - 2*POPCNT(U1 ^ U2 ^ Y)| / W.
 */
int64_t taucore_scan_triads_against_target(
    const uint64_t *packed_features, /* [n_features * n_words] */
    const uint64_t *target_words,    /* [n_words] */
    int32_t n_features,
    int32_t n_words,
    int32_t n_samples,
    double *out_top_scores,          /* [top_k] */
    int32_t *out_top_i,              /* [top_k] */
    int32_t *out_top_j,              /* [top_k] */
    double *out_top_marg_i,          /* [top_k] */
    double *out_top_marg_j,          /* [top_k] */
    int32_t top_k
);

#ifdef __cplusplus
}
#endif

#endif /* TAUCORE_H */
