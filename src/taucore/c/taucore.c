/*
 * taucore.c
 * Native ARM64 / x86_64 C11 implementation of the Unified TauCore Bitwise Kernel.
 */

#include "taucore.h"
#include <math.h>
#include <string.h>

static inline int32_t popcnt64(uint64_t x) {
    return (int32_t)__builtin_popcountll(x);
}

void taucore_eval_rtl_320(
    const uint64_t u1_words[5],
    const uint64_t u2_words[5],
    const uint64_t v_words[5],
    taucore_rtl_readout_t *out
) {
    int32_t c1 = 0, c2 = 0, cv = 0;
    int32_t c12 = 0, c1v = 0, c2v = 0, c12v = 0;
    int32_t cx3 = 0, cx12 = 0;

    for (int w = 0; w < 5; ++w) {
        uint64_t u1 = u1_words[w];
        uint64_t u2 = u2_words[w];
        uint64_t v  = v_words[w];
        uint64_t a12 = u1 & u2;

        c1   += popcnt64(u1);
        c2   += popcnt64(u2);
        cv   += popcnt64(v);
        c12  += popcnt64(a12);
        c1v  += popcnt64(u1 & v);
        c2v  += popcnt64(u2 & v);
        c12v += popcnt64(a12 & v);
        cx3  += popcnt64(u1 ^ u2 ^ v);
        cx12 += popcnt64(u1 ^ u2);
    }

    out->c1 = c1;
    out->c2 = c2;
    out->cv = cv;
    out->c12 = c12;
    out->c1v = c1v;
    out->c2v = c2v;
    out->c12v = c12v;
    out->c_xor3 = cx3;
    out->c_xor12 = cx12;
    out->dyad_num_1v = 320 * c1v - c1 * cv;
    out->dyad_num_2v = 320 * c2v - c2 * cv;
    out->triad_parity_num = 320 - 2 * cx3;
    out->clone_flag = (cx12 <= 8 || cx12 >= 312) ? 1 : 0;
    out->soma_silent_flag = (cv == 0) ? 1 : 0;
}

void taucore_pack_bits(
    const uint8_t *bits,
    int32_t n_samples,
    uint64_t *out_words
) {
    int32_t n_words = (n_samples + 63) / 64;
    memset(out_words, 0, (size_t)n_words * sizeof(uint64_t));
    for (int32_t i = 0; i < n_samples; ++i) {
        if (bits[i]) {
            out_words[i >> 6] |= (1ULL << (i & 63));
        }
    }
}

void taucore_dyadic_concordance_packed(
    const uint64_t *packed_channels,
    int32_t n_channels,
    int32_t n_words,
    int32_t n_samples,
    double *out_tau_matrix
) {
    uint64_t tail_mask = (n_samples & 63) ? ((1ULL << (n_samples & 63)) - 1ULL) : ~0ULL;
    double W = (double)n_samples;

    int32_t counts[4096];
    for (int32_t i = 0; i < n_channels; ++i) {
        const uint64_t *pi = packed_channels + (size_t)i * (size_t)n_words;
        int32_t ci = 0;
        for (int32_t w = 0; w < n_words - 1; ++w) ci += popcnt64(pi[w]);
        ci += popcnt64(pi[n_words - 1] & tail_mask);
        counts[i] = ci;
        out_tau_matrix[i * n_channels + i] = 1.0;
    }

    for (int32_t i = 0; i < n_channels; ++i) {
        const uint64_t *pi = packed_channels + (size_t)i * (size_t)n_words;
        double ci = (double)counts[i];
        double vi = ci * (W - ci);
        for (int32_t j = i + 1; j < n_channels; ++j) {
            const uint64_t *pj = packed_channels + (size_t)j * (size_t)n_words;
            double cj = (double)counts[j];
            double vj = cj * (W - cj);
            double denom = sqrt(vi * vj);
            double tau = 0.0;
            if (denom > 1e-12) {
                int32_t cij = 0;
                for (int32_t w = 0; w < n_words - 1; ++w) cij += popcnt64(pi[w] & pj[w]);
                cij += popcnt64((pi[n_words - 1] & pj[n_words - 1]) & tail_mask);
                tau = (W * (double)cij - ci * cj) / denom;
            }
            out_tau_matrix[i * n_channels + j] = tau;
            out_tau_matrix[j * n_channels + i] = tau;
        }
    }
}

static inline double xlog2x(int32_t n, double invW) {
    if (n <= 0) return 0.0;
    double p = (double)n * invW;
    return p * log2(p);
}

static inline double bin_mi(int32_t n11, int32_t c1, int32_t c2, int32_t W, double invW) {
    int32_t n10 = c1 - n11;
    int32_t n01 = c2 - n11;
    int32_t n00 = W - c1 - c2 + n11;
    double h1 = -(xlog2x(c1, invW) + xlog2x(W - c1, invW));
    double h2 = -(xlog2x(c2, invW) + xlog2x(W - c2, invW));
    double h12 = -(xlog2x(n00, invW) + xlog2x(n01, invW) + xlog2x(n10, invW) + xlog2x(n11, invW));
    double mi = h1 + h2 - h12;
    return mi > 0.0 ? mi : 0.0;
}

int64_t taucore_scan_triads_against_target(
    const uint64_t *packed_features,
    const uint64_t *target_words,
    int32_t n_features,
    int32_t n_words,
    int32_t n_samples,
    double *out_top_scores,
    int32_t *out_top_i,
    int32_t *out_top_j,
    double *out_top_marg_i,
    double *out_top_marg_j,
    int32_t top_k
) {
    uint64_t tail_mask = (n_samples & 63) ? ((1ULL << (n_samples & 63)) - 1ULL) : ~0ULL;
    int32_t W = n_samples;
    double invW = 1.0 / (double)W;

    for (int32_t k = 0; k < top_k; ++k) {
        out_top_scores[k] = -1.0;
        out_top_i[k] = -1;
        out_top_j[k] = -1;
        out_top_marg_i[k] = 0.0;
        out_top_marg_j[k] = 0.0;
    }

    int32_t cy = 0;
    for (int32_t w = 0; w < n_words - 1; ++w) cy += popcnt64(target_words[w]);
    cy += popcnt64(target_words[n_words - 1] & tail_mask);
    double hy = -(xlog2x(cy, invW) + xlog2x(W - cy, invW));

    /* Precompute single-feature counts, target intersections, marginal phi & I(Ui; Y) */
    int32_t c_feat[8192];
    int32_t c_fy[8192];
    double mi_fy[8192];
    double phi_fy[8192];

    for (int32_t i = 0; i < n_features; ++i) {
        const uint64_t *pi = packed_features + (size_t)i * (size_t)n_words;
        int32_t ci = 0, ciy = 0;
        for (int32_t w = 0; w < n_words - 1; ++w) {
            ci  += popcnt64(pi[w]);
            ciy += popcnt64(pi[w] & target_words[w]);
        }
        uint64_t lw = pi[n_words - 1] & tail_mask;
        ci  += popcnt64(lw);
        ciy += popcnt64(lw & (target_words[n_words - 1] & tail_mask));

        c_feat[i] = ci;
        c_fy[i]   = ciy;
        mi_fy[i]  = bin_mi(ciy, ci, cy, W, invW);
        double denom = sqrt((double)ci * (double)(W - ci) * (double)cy * (double)(W - cy));
        phi_fy[i] = (denom > 1e-12) ? fabs(((double)W * (double)ciy - (double)ci * (double)cy) / denom) : 0.0;
    }

    int64_t evaluated = 0;
    double min_top = -1.0;

    for (int32_t i = 0; i < n_features; ++i) {
        const uint64_t *pi = packed_features + (size_t)i * (size_t)n_words;
        int32_t ci  = c_feat[i];
        int32_t c1y = c_fy[i];
        double mi1y = mi_fy[i];

        for (int32_t j = i + 1; j < n_features; ++j) {
            const uint64_t *pj = packed_features + (size_t)j * (size_t)n_words;
            int32_t cj  = c_feat[j];
            int32_t c2y = c_fy[j];

            int32_t c12 = 0, c12y = 0;
            for (int32_t w = 0; w < n_words - 1; ++w) {
                uint64_t a12 = pi[w] & pj[w];
                c12  += popcnt64(a12);
                c12y += popcnt64(a12 & target_words[w]);
            }
            uint64_t a12_last = (pi[n_words - 1] & pj[n_words - 1]) & tail_mask;
            c12  += popcnt64(a12_last);
            c12y += popcnt64(a12_last & target_words[n_words - 1]);
            evaluated++;

            /* Exact Theorem-7 8-cell reconstruction in registers (zero heap / zero arrays) */
            int32_t n111 = c12y;
            int32_t n110 = c12 - c12y;
            int32_t n101 = c1y - c12y;
            int32_t n011 = c2y - c12y;
            int32_t n100 = ci - c12 - c1y + c12y;
            int32_t n010 = cj - c12 - c2y + c12y;
            int32_t n001 = cy - c1y - c2y + c12y;
            int32_t n000 = W - ci - cj - cy + c12 + c1y + c2y - c12y;

            /* Upstream collinearity I(U1; U2) */
            double mi12 = bin_mi(c12, ci, cj, W, invW);

            /* Joint entropy H(U1, U2) and H(U1, U2, Y) */
            int32_t m11 = c12;
            int32_t m10 = ci - c12;
            int32_t m01 = cj - c12;
            int32_t m00 = W - ci - cj + c12;
            double h_u12 = -(xlog2x(m00, invW) + xlog2x(m01, invW) + xlog2x(m10, invW) + xlog2x(m11, invW));
            double h_u12y = -(
                xlog2x(n000, invW) + xlog2x(n001, invW) + xlog2x(n010, invW) + xlog2x(n011, invW) +
                xlog2x(n100, invW) + xlog2x(n101, invW) + xlog2x(n110, invW) + xlog2x(n111, invW)
            );

            double mi_joint = h_u12 + hy - h_u12y;
            /* Directed Synergy S_dir with clone annihilation penalty */
            double s_dir = mi_joint - mi1y - mi_fy[j] - mi12;
            if (s_dir < 0.0) s_dir = 0.0;

            if (s_dir > min_top) {
                /* Insert into sorted top_k list */
                int32_t pos = top_k - 1;
                while (pos > 0 && s_dir > out_top_scores[pos - 1]) {
                    out_top_scores[pos] = out_top_scores[pos - 1];
                    out_top_i[pos]      = out_top_i[pos - 1];
                    out_top_j[pos]      = out_top_j[pos - 1];
                    out_top_marg_i[pos] = out_top_marg_i[pos - 1];
                    out_top_marg_j[pos] = out_top_marg_j[pos - 1];
                    pos--;
                }
                out_top_scores[pos] = s_dir;
                out_top_i[pos]      = i;
                out_top_j[pos]      = j;
                out_top_marg_i[pos] = phi_fy[i];
                out_top_marg_j[pos] = phi_fy[j];
                min_top = out_top_scores[top_k - 1];
            }
        }
    }
    return evaluated;
}
