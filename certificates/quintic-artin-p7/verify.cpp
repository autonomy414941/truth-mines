// Independent exhaustive verifier for the finite-field F_7 reductions in
// Artin's conjecture for quintic forms in n >= 26 variables over Q_7:
//   1. Ternary cap (Dumke Lemma 8 at q = 7): every nonsingular-zero-free
//      3-variable tournament quintic over F_7 has at most 1 interior zero
//      in {1} x (F_7^\times)^2 (hence at most 4 projective zeros in P^2(F_7)).
//   2. Quaternary orbit classification & 5th-clique-zero check at q = 7:
//      across all 64 4-vertex tournaments (classified under S_4 into the 4
//      canonical shapes g_1..g_4) and all 6^6 = 46,656 non-zero edge tuples
//      per shape (318 orbits covering all 186,624 tuples), find all
//      nonsingular-zero-free 4-variable tournament quintics over F_7 (4 orbit
//      representatives, expanding under S_4 x (F_7^\times)^4 to 93,312 forms),
//      and verify that 0 of them admit a 5th clique zero x in F_7^4 \ {0} with
//      span{e_i, x} not contained in Z(g) for all i in {0, 1, 2, 3}.
//   3. Quinary emptiness at q = 7: across all 93,312 nonsingular-zero-free
//      4-variable tournament quintics over F_7, verify that 0 compatible
//      5-tuples of 4-variable boundary faces glue along the 10 shared
//      3-variable faces of a 5-simplex (hence 0 nonsingular-zero-free
//      5-variable tournament quintics exist over F_7).
//   4. Negative controls:
//      - `--stop-at-4vars-orbit 229`: runs orbit 229 over F_7 without Stage 3
//        5-variable elimination and detects 2 genuine 4-variable survivors
//        (exiting with status 1).
//      - `--prime 5`: runs the quaternary check on shape g_1, edges (1,...,1)
//        over F_5 and detects nonsingular-zero-free 4-variable quintic forms
//        (exiting with status 1).
//      - `--max-slices K` (with K < 6): truncates the F_7 bivariate slice
//        intersection to u_0 in {1..K} without full projective verification,
//        verifying that incomplete slice constraints leave candidate tuples
//        uneliminated (exiting with status 1).

#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstring>
#include <iostream>
#include <random>
#include <set>
#include <string>
#include <thread>
#include <vector>

using namespace std;

static int mod_pow_p(int a, int e, int p) {
    int r = 1;
    a = ((a % p) + p) % p;
    while (e > 0) {
        if (e & 1) r = (r * a) % p;
        a = (a * a) % p;
        e >>= 1;
    }
    return r;
}

static int inv_mod_p(int a, int p) {
    return mod_pow_p(a, p - 2, p);
}

static array<pair<int, int>, 6> shape_edges(int s) {
    if (s == 1) return {{{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}}};
    if (s == 2) return {{{0, 1}, {2, 0}, {0, 3}, {1, 2}, {1, 3}, {2, 3}}};
    if (s == 3) return {{{0, 1}, {0, 2}, {3, 0}, {1, 2}, {1, 3}, {2, 3}}};
    return             {{{1, 0}, {0, 2}, {3, 0}, {1, 2}, {1, 3}, {2, 3}}};
}

// Negative control 1: over F_5, verify that shape g_1 with unit edge
// coefficients ALREADY admits nonsingular-zero-free 4-variable quintic forms!
static int run_prime5_negative_control() {
    constexpr int P = 5;
    struct Face5 { int q[6]; };
    vector<Face5> faces;
    for (int q0 = 0; q0 < P; ++q0)
    for (int q1 = 0; q1 < P; ++q1)
    for (int q2 = 0; q2 < P; ++q2)
    for (int q3 = 0; q3 < P; ++q3)
    for (int q4 = 0; q4 < P; ++q4)
    for (int q5 = 0; q5 < P; ++q5) {
        bool has_ns = false;
        for (int v = 1; v < P && !has_ns; ++v) {
            int v2 = (v * v) % P, v3 = (v2 * v) % P;
            for (int w = 1; w < P; ++w) {
                int w2 = (w * w) % P;
                int Q = (q0 + q1 * v2 + q2 * w2 + q3 * v + q4 * w + q5 * v * w) % P;
                if ((v2 + w2 + v3 * w2 + v * w * Q) % P != 0) continue;
                int dQ0 = (2 * q0 + q3 * v + q4 * w) % P;
                int dQ1 = (2 * q1 * v + q3 + q5 * w) % P;
                int dQ2 = (2 * q2 * w + q4 + q5 * v) % P;
                int df0 = (3 * v2 + 3 * w2 + v * w * (Q + dQ0)) % P;
                int df1 = (2 * v + 3 * v2 * w2 + w * Q + v * w * dQ1) % P;
                int df2 = (2 * w + 2 * v3 * w + v * Q + v * w * dQ2) % P;
                if (df0 || df1 || df2) { has_ns = true; break; }
            }
        }
        if (!has_ns) faces.push_back({{q0, q1, q2, q3, q4, q5}});
    }

    auto edges = shape_edges(1);
    int f_idx[4][3] = {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}};
    long long survivors = 0;
    for (size_t i0 = 0; i0 < faces.size() && survivors == 0; ++i0)
    for (size_t i1 = 0; i1 < faces.size() && survivors == 0; ++i1)
    for (size_t i2 = 0; i2 < faces.size() && survivors == 0; ++i2)
    for (size_t i3 = 0; i3 < faces.size() && survivors == 0; ++i3) {
        const Face5* fs[4] = {&faces[i0], &faces[i1], &faces[i2], &faces[i3]};
        for (int a = 0; a < P && survivors == 0; ++a)
        for (int b = 0; b < P && survivors == 0; ++b)
        for (int c = 0; c < P && survivors == 0; ++c)
        for (int d = 0; d < P && survivors == 0; ++d) {
            bool has_ns = false;
            for (int x0 = 0; x0 < P && !has_ns; ++x0)
            for (int x1 = 0; x1 < P && !has_ns; ++x1)
            for (int x2 = 0; x2 < P && !has_ns; ++x2)
            for (int x3 = 0; x3 < P && !has_ns; ++x3) {
                if (!x0 && !x1 && !x2 && !x3) continue;
                int first = x0 ? x0 : (x1 ? x1 : (x2 ? x2 : x3));
                if (first != 1) continue;
                int x[4] = {x0, x1, x2, x3};
                int val = 0, der[4] = {0, 0, 0, 0};
                for (int e = 0; e < 6; ++e) {
                    int u = edges[e].first, v = edges[e].second;
                    int xu = x[u], xv = x[v];
                    int xu2 = (xu * xu) % P, xu3 = (xu2 * xu) % P, xv2 = (xv * xv) % P;
                    val = (val + xu3 * xv2) % P;
                    der[u] = (der[u] + 3 * xu2 * xv2) % P;
                    der[v] = (der[v] + 2 * xu3 * xv) % P;
                }
                for (int wf = 0; wf < 4; ++wf) {
                    int u = x[f_idx[wf][0]], v = x[f_idx[wf][1]], w = x[f_idx[wf][2]];
                    auto& q = fs[wf]->q;
                    int Q = (q[0]*u*u + q[1]*v*v + q[2]*w*w + q[3]*u*v + q[4]*u*w + q[5]*v*w) % P;
                    int dQ0 = (2*q[0]*u + q[3]*v + q[4]*w) % P;
                    int dQ1 = (2*q[1]*v + q[3]*u + q[5]*w) % P;
                    int dQ2 = (2*q[2]*w + q[4]*u + q[5]*v) % P;
                    val = (val + u * v * w * Q) % P;
                    der[f_idx[wf][0]] = (der[f_idx[wf][0]] + v*w*Q + u*v*w*dQ0) % P;
                    der[f_idx[wf][1]] = (der[f_idx[wf][1]] + u*w*Q + u*v*w*dQ1) % P;
                    der[f_idx[wf][2]] = (der[f_idx[wf][2]] + u*v*Q + u*v*w*dQ2) % P;
                }
                int L = (a*x0 + b*x1 + c*x2 + d*x3) % P;
                int P4 = (x0 * x1 % P) * (x2 * x3 % P) % P;
                val = (val + P4 * L) % P;
                if (val != 0) continue;
                der[0] = (der[0] + (x1*x2%P*x3%P)*L + P4*a) % P;
                der[1] = (der[1] + (x0*x2%P*x3%P)*L + P4*b) % P;
                der[2] = (der[2] + (x0*x1%P*x3%P)*L + P4*c) % P;
                der[3] = (der[3] + (x0*x1%P*x2%P)*L + P4*d) % P;
                if (der[0] || der[1] || der[2] || der[3]) has_ns = true;
            }
            if (!has_ns) survivors++;
        }
    }
    if (survivors > 0) {
        cout << "FAIL prime=5 quaternary_survivors_found=" << survivors
             << " (4-variable emptiness fails at p=5)" << endl;
        return 1;
    }
    cout << "UNEXPECTED: no p=5 survivors found" << endl;
    return 0;
}

namespace f7 {

constexpr int P = 7;
struct FaceQ { int q[6]; };

struct EdgeOrbit {
    int shape;
    array<int, 6> ec;
    int orbit_size;
    vector<array<int, 5>> stab;
};

static bool verify_ternary_lemma8(long long& t1_survivors, long long& t2_survivors, int& max_proj_zeros) {
    t1_survivors = 0;
    t2_survivors = 0;
    max_proj_zeros = 3;
    for (int tshape = 0; tshape < 2; ++tshape) {
        int d_02 = tshape;
        for (int c_02 = 1; c_02 < P; ++c_02)
        for (int c_12 = 1; c_12 < P; ++c_12)
        for (int q0 = 0; q0 < P; ++q0)
        for (int q1 = 0; q1 < P; ++q1)
        for (int q2 = 0; q2 < P; ++q2)
        for (int q01 = 0; q01 < P; ++q01)
        for (int q02 = 0; q02 < P; ++q02)
        for (int q12 = 0; q12 < P; ++q12) {
            bool has_ns = false;
            int interior_zeros = 0;
            for (int v = 1; v < P && !has_ns; ++v) {
                int v2 = (v * v) % P, v3 = (v2 * v) % P;
                for (int w = 1; w < P; ++w) {
                    int w2 = (w * w) % P, w3 = (w2 * w) % P;
                    int Q = (q0 + q1*v2 + q2*w2 + q01*v + q02*w + q12*v*w) % P;
                    int e1 = v2;
                    int e2 = (d_02 == 0) ? (c_02 * w2) : (c_02 * w3);
                    int e3 = c_12 * v3 * w2;
                    if ((e1 + e2 + e3 + v * w * Q) % P != 0) continue;
                    interior_zeros++;
                    int dQ0 = (2*q0 + q01*v + q02*w) % P;
                    int dQ1 = (2*q1*v + q01 + q12*w) % P;
                    int dQ2 = (2*q2*w + q02 + q12*v) % P;
                    int df0 = (3*v2 + ((d_02 == 0) ? 3*c_02*w2 : 2*c_02*w3) + v*w*(Q + dQ0)) % P;
                    int df1 = (2*v + 3*c_12*v2*w2 + w*Q + v*w*dQ1) % P;
                    int df2 = (((d_02 == 0) ? 2*c_02*w : 3*c_02*w2) + 2*c_12*v3*w + v*Q + v*w*dQ2) % P;
                    if (df0 || df1 || df2) { has_ns = true; break; }
                }
            }
            if (!has_ns) {
                if (tshape == 0) t1_survivors++;
                else t2_survivors++;
                int tot_z = 3 + interior_zeros;
                if (tot_z > max_proj_zeros) max_proj_zeros = tot_z;
            }
        }
    }
    return max_proj_zeros <= 4;
}

static vector<EdgeOrbit> get_all_edge_orbits(long long& total_tuples_covered) {
    vector<EdgeOrbit> all;
    total_tuples_covered = 0;
    for (int s = 1; s <= 4; ++s) {
        auto edges = shape_edges(s);
        vector<array<int, 4>> auto_perms;
        array<int, 4> perm = {0, 1, 2, 3};
        set<pair<int, int>> edge_set(edges.begin(), edges.end());
        do {
            bool ok = true;
            for (auto [u, v] : edges)
                if (!edge_set.count({perm[u], perm[v]})) { ok = false; break; }
            if (ok) auto_perms.push_back(perm);
        } while (next_permutation(perm.begin(), perm.end()));

        set<array<int, 6>> seen;
        for (int c0 = 1; c0 < P; ++c0)
        for (int c1 = 1; c1 < P; ++c1)
        for (int c2 = 1; c2 < P; ++c2)
        for (int c3 = 1; c3 < P; ++c3)
        for (int c4 = 1; c4 < P; ++c4)
        for (int c5 = 1; c5 < P; ++c5) {
            array<int, 6> cur = {c0, c1, c2, c3, c4, c5};
            if (seen.count(cur)) continue;
            set<array<int, 6>> orbit_elems;
            for (auto& ap : auto_perms) {
                array<int, 6> permed;
                for (int k = 0; k < 6; ++k) {
                    int u = ap[edges[k].first], v = ap[edges[k].second];
                    for (int j = 0; j < 6; ++j)
                        if (edges[j].first == u && edges[j].second == v) { permed[k] = cur[j]; break; }
                }
                for (int c = 1; c < P; ++c)
                for (int l0 = 1; l0 < P; ++l0)
                for (int l1 = 1; l1 < P; ++l1)
                for (int l2 = 1; l2 < P; ++l2)
                for (int l3 = 1; l3 < P; ++l3) {
                    int L[4] = {l0, l1, l2, l3};
                    array<int, 6> nxt;
                    for (int k = 0; k < 6; ++k) {
                        int u = edges[k].first, v = edges[k].second;
                        nxt[k] = (permed[k] * c % P * mod_pow_p(L[u], 3, P) % P * mod_pow_p(L[v], 2, P)) % P;
                    }
                    orbit_elems.insert(nxt);
                }
            }
            for (auto& el : orbit_elems) seen.insert(el);
            array<int, 6> best = *orbit_elems.begin();
            vector<array<int, 5>> stab;
            for (int c = 1; c < P; ++c)
            for (int l0 = 1; l0 < P; ++l0)
            for (int l2 = 1; l2 < P; ++l2)
            for (int l3 = 1; l3 < P; ++l3) {
                int L[4] = {l0, 1, l2, l3};
                bool fixes = true;
                for (int k = 0; k < 6; ++k) {
                    int u = edges[k].first, v = edges[k].second;
                    int val = (best[k] * c % P * mod_pow_p(L[u], 3, P) % P * mod_pow_p(L[v], 2, P)) % P;
                    if (val != best[k]) { fixes = false; break; }
                }
                if (fixes) stab.push_back({c, l0, 1, l2, l3});
            }
            total_tuples_covered += (long long)orbit_elems.size();
            all.push_back({s, best, (int)orbit_elems.size(), stab});
        }
    }
    return all;
}

static vector<FaceQ> get_surviving_faces(int d_uv, int c_uv, int d_uw, int c_uw, int d_vw, int c_vw) {
    vector<FaceQ> res;
    for (int q0 = 0; q0 < P; ++q0)
    for (int q1 = 0; q1 < P; ++q1)
    for (int q2 = 0; q2 < P; ++q2)
    for (int q01 = 0; q01 < P; ++q01)
    for (int q02 = 0; q02 < P; ++q02)
    for (int q12 = 0; q12 < P; ++q12) {
        bool has_ns = false;
        for (int v = 1; v < P && !has_ns; ++v) {
            int v2 = (v * v) % P, v3 = (v2 * v) % P;
            for (int w = 1; w < P; ++w) {
                int w2 = (w * w) % P, w3 = (w2 * w) % P;
                int Q = (q0 + q1*v2 + q2*w2 + q01*v + q02*w + q12*v*w) % P;
                int e1 = (d_uv == 0) ? (c_uv * v2) : (c_uv * v3);
                int e2 = (d_uw == 0) ? (c_uw * w2) : (c_uw * w3);
                int e3 = (d_vw == 0) ? (c_vw * v3 * w2) : (c_vw * w3 * v2);
                if ((e1 + e2 + e3 + v * w * Q) % P != 0) continue;
                int dQ0 = (2*q0 + q01*v + q02*w) % P;
                int dQ1 = (2*q1*v + q01 + q12*w) % P;
                int dQ2 = (2*q2*w + q02 + q12*v) % P;
                int df0 = (((d_uv == 0) ? 3*c_uv*v2 : 2*c_uv*v3) + ((d_uw == 0) ? 3*c_uw*w2 : 2*c_uw*w3) + v*w*(Q + dQ0)) % P;
                int df1 = (((d_uv == 0) ? 2*c_uv*v : 3*c_uv*v2) + ((d_vw == 0) ? 3*c_vw*v2*w2 : 2*c_vw*w3*v) + w*Q + v*w*dQ1) % P;
                int df2 = (((d_uw == 0) ? 2*c_uw*w : 3*c_uw*w2) + ((d_vw == 0) ? 2*c_vw*v3*w : 3*c_vw*w2*v2) + v*Q + v*w*dQ2) % P;
                if (df0 || df1 || df2) { has_ns = true; break; }
            }
        }
        if (!has_ns) res.push_back({{q0, q1, q2, q01, q02, q12}});
    }
    return res;
}

// Universal bivariate slice engine normalized to c00 = 1 via (lambda, mu) scaling!
// For each c00 in {1..6}, choose (lam, mu) in {1..6}^2 with lam^3 * mu^2 == c00 (mod 7):
//   c00 = 1: (1, 1), c00 = 2: (1, 3), c00 = 3: (6, 2),
//   c00 = 4: (1, 2), c00 = 5: (6, 3), c00 = 6: (6, 1).
// Then total normalized rows = 343 * 343 = 117,649 (6x reduction!).
struct UnivSliceEngine {
    int pts[36][2];
    uint8_t add7[14];
    uint8_t rhs_lut[36][7];
    uint16_t sid_lut[36][7][7][7];
    uint64_t plane_kill[36][7][6];
    uint8_t Poly0_v[343][36], Poly0_d[343][36];
    uint8_t Poly1_v[343][36], Poly1_d[343][36];
    uint8_t S_v[343][36], S_d2[343][36], S_d3[343][36];
    uint8_t Top_v[36], Top_d2[36], Top_d3[36];

    // Scaling tables indexed by c00 in 1..6:
    int lam_c[7], mu_c[7], eta_c[7];
    uint16_t scale_p0[7][343];
    uint16_t scale_p1[7][343];
    uint16_t scale_sc[7][343];
    uint16_t unscale_sid[7][343];

    // Memoization for normalized row_id = p0_norm * 343 + p1_norm in [0, 117649):
    vector<uint8_t> computed;
    vector<array<uint64_t, 6>> row_sc_mask;
    vector<int> row_sc_beg, row_sc_end;
    vector<uint16_t> active_scs;
    vector<uint8_t> active_cn, active_dn;
    vector<int> row_slot;
    vector<array<int, 344>> slot_sc_ofs;
    vector<uint16_t> all_sids;

    UnivSliceEngine() {
        for (int i = 0; i < 14; ++i) add7[i] = i % 7;

        int lam_tab[7] = {0, 1, 1, 6, 1, 6, 6};
        int mu_tab[7]  = {0, 1, 3, 2, 2, 3, 1};
        for (int c00 = 1; c00 <= 6; ++c00) {
            int lam = lam_tab[c00], mu = mu_tab[c00];
            int eta = inv_mod_p(c00, P);
            lam_c[c00] = lam; mu_c[c00] = mu; eta_c[c00] = eta;
            int lam2 = (lam * lam) % P, lam3 = (lam2 * lam) % P;
            int mu2 = (mu * mu) % P, mu3 = (mu2 * mu) % P;
            for (int p = 0; p < 343; ++p) {
                int a1 = p % 7, a2 = (p / 7) % 7, a3 = (p / 49) % 7;
                scale_p0[c00][p] = (eta * lam * a1 % P)
                                 + 7 * (eta * lam2 * a2 % P)
                                 + 49 * (eta * lam3 * a3 % P);
                scale_p1[c00][p] = (eta * mu * a1 % P)
                                 + 7 * (eta * mu2 * a2 % P)
                                 + 49 * (eta * mu3 * a3 % P);
                scale_sc[c00][p] = (eta * lam3 % P * mu % P * a1 % P)
                                 + 7 * (eta * lam % P * mu3 % P * a2 % P)
                                 + 49 * (eta * lam2 % P * mu2 % P * a3 % P);
                // Inverse of (A0' = eta*lam*mu*A0, C0' = eta*lam^2*mu*C0, D0' = eta*lam*mu^2*D0):
                int A0 = (lam2 * mu % P * a1) % P;
                int C0 = (lam * mu % P * a2) % P;
                int D0 = (lam2 * a3) % P;
                unscale_sid[c00][p] = A0 + 7 * C0 + 49 * D0;
            }
        }

        int idx = 0;
        for (int x2 = 1; x2 < P; ++x2)
        for (int x3 = 1; x3 < P; ++x3) {
            pts[idx][0] = x2;
            pts[idx][1] = x3;
            int ix2 = inv_mod_p(x2, P), ix3 = inv_mod_p(x3, P), ix23 = inv_mod_p(x2 * x3, P);
            for (int B = 0; B < 7; ++B) {
                int rhs = ((P - B) * ix23) % P;
                rhs_lut[idx][B] = rhs;
                for (int d2 = 0; d2 < 7; ++d2)
                for (int d3 = 0; d3 < 7; ++d3) {
                    int c0s = (((B * ix2 - d2 + 70) % P) * ix23) % P;
                    int d0s = (((B * ix3 - d3 + 70) % P) * ix23) % P;
                    int a0s = ((rhs - c0s * x2 - d0s * x3) % P + 70) % P;
                    sid_lut[idx][B][d2][d3] = a0s + 7 * c0s + 49 * d0s;
                }
            }
            for (int rhs = 0; rhs < 7; ++rhs) {
                for (int w = 0; w < 6; ++w) plane_kill[idx][rhs][w] = ~0ULL;
                plane_kill[idx][rhs][5] = (1ULL << 23) - 1;
                for (int id = 0; id < 343; ++id) {
                    int a0 = id % 7, c0 = (id / 7) % 7, d0 = (id / 49) % 7;
                    if ((a0 + c0 * x2 + d0 * x3) % P == rhs)
                        plane_kill[idx][rhs][id >> 6] &= ~(1ULL << (id & 63));
                }
            }
            int x2_2 = (x2 * x2) % P, x2_3 = (x2_2 * x2) % P, x3_2 = (x3 * x3) % P;
            Top_v[idx]  = (x2_3 * x3_2) % P;
            Top_d2[idx] = (3 * x2_2 * x3_2) % P;
            Top_d3[idx] = (2 * x2_3 * x3) % P;
            idx++;
        }
        for (int p = 0; p < 343; ++p) {
            int al = p % 7, be = (p / 7) % 7, ga = (p / 49) % 7;
            for (int t = 1; t < P; ++t) {
                int v = (al * t + be * t * t + ga * t * t * t) % P;
                int d = (al + 2 * be * t + 3 * ga * t * t) % P;
                for (int k = 0; k < 36; ++k) {
                    if (pts[k][0] == t) { Poly0_v[p][k] = v; Poly0_d[p][k] = d; }
                    if (pts[k][1] == t) { Poly1_v[p][k] = v; Poly1_d[p][k] = d; }
                }
            }
        }
        for (int sc = 0; sc < 343; ++sc) {
            int s1 = sc % 7, s2 = (sc / 7) % 7, s5 = (sc / 49) % 7;
            for (int k = 0; k < 36; ++k) {
                int x2 = pts[k][0], x3 = pts[k][1];
                int x2_2 = (x2 * x2) % P, x2_3 = (x2_2 * x2) % P;
                int x3_2 = (x3 * x3) % P, x3_3 = (x3_2 * x3) % P;
                S_v[sc][k]  = (s1 * x2_3 * x3 + s2 * x2 * x3_3 + s5 * x2_2 * x3_2) % P;
                S_d2[sc][k] = (3 * s1 * x2_2 * x3 + s2 * x3_3 + 2 * s5 * x2 * x3_2) % P;
                S_d3[sc][k] = (s1 * x2_3 + 3 * s2 * x2 * x3_2 + 2 * s5 * x2_2 * x3) % P;
            }
        }
        int N = 343 * 343;
        computed.assign(N, 0);
        row_sc_mask.resize(N);
        row_sc_beg.assign(N, 0);
        row_sc_end.assign(N, 0);
        row_slot.assign(N, -1);
        active_scs.reserve(400000);
        active_cn.reserve(400000);
        active_dn.reserve(400000);
        slot_sc_ofs.reserve(100000);
        all_sids.reserve(1000000);
    }

    inline bool has_norm_sc(int rid, int scn) const {
        return (row_sc_mask[rid][scn >> 6] >> (scn & 63)) & 1ULL;
    }

    int ensure_norm_row(int p0n, int p1n) {
        int rid = p0n * 343 + p1n;
        if (computed[rid]) return rid;
        computed[rid] = 1;
        row_sc_beg[rid] = active_scs.size();

        uint8_t base_v[36], base_d2[36], base_d3[36];
        const uint8_t* p0v = Poly0_v[p0n];
        const uint8_t* p0d = Poly0_d[p0n];
        const uint8_t* p1v = Poly1_v[p1n];
        const uint8_t* p1d = Poly1_d[p1n];
        for (int k = 0; k < 36; ++k) {
            base_v[k]  = (1 + p0v[k] + p1v[k] + Top_v[k]) % P;
            base_d2[k] = add7[p0d[k] + Top_d2[k]];
            base_d3[k] = add7[p1d[k] + Top_d3[k]];
        }

        array<uint64_t, 6> rmask = {0, 0, 0, 0, 0, 0};
        array<int, 344> local_ofs;
        int sids_before = all_sids.size();

        for (int sc = 0; sc < 343; ++sc) {
            local_ofs[sc] = all_sids.size();
            uint64_t w[6] = {~0ULL, ~0ULL, ~0ULL, ~0ULL, ~0ULL, (1ULL << 23) - 1};
            const uint8_t* sv = S_v[sc];
            const uint8_t* sd2 = S_d2[sc];
            const uint8_t* sd3 = S_d3[sc];
            for (int k = 0; k < 36; ++k) {
                int B  = add7[base_v[k]  + sv[k]];
                int d2 = add7[base_d2[k] + sd2[k]];
                int d3 = add7[base_d3[k] + sd3[k]];
                int sid = sid_lut[k][B][d2][d3];
                int sw = sid >> 6;
                uint64_t was = w[sw] & (1ULL << (sid & 63));
                const uint64_t* pk = plane_kill[k][rhs_lut[k][B]];
                w[0] &= pk[0]; w[1] &= pk[1]; w[2] &= pk[2];
                w[3] &= pk[3]; w[4] &= pk[4]; w[5] &= pk[5];
                w[sw] |= was;
                if (!(w[0] | w[1] | w[2] | w[3] | w[4] | w[5])) break;
            }
            if (w[0] | w[1] | w[2] | w[3] | w[4] | w[5]) {
                rmask[sc >> 6] |= (1ULL << (sc & 63));
                active_scs.push_back(sc);
                uint8_t cnm = 0, dnm = 0;
                for (int ww = 0; ww < 6; ++ww) {
                    uint64_t bits = w[ww];
                    while (bits) {
                        int b = __builtin_ctzll(bits);
                        int sid_n = (ww << 6) + b;
                        all_sids.push_back(sid_n);
                        cnm |= (uint8_t)(1U << ((sid_n / 7) % 7));
                        dnm |= (uint8_t)(1U << (sid_n / 49));
                        bits &= bits - 1;
                    }
                }
                active_cn.push_back(cnm);
                active_dn.push_back(dnm);
            }
        }
        local_ofs[343] = all_sids.size();
        row_sc_end[rid] = active_scs.size();
        row_sc_mask[rid] = rmask;
        if ((int)all_sids.size() > sids_before) {
            int slot = slot_sc_ofs.size();
            row_slot[rid] = slot;
            slot_sc_ofs.push_back(local_ofs);
        }
        return rid;
    }
};

static void get_slice_params(int shape, const array<int, 6>& ec, int u0,
                             int& tau, int& c00, int& e0_be, int& e0_ga, int& e1_be, int& e1_ga) {
    tau = inv_mod_p(ec[5], P);
    int u2 = (u0 * u0) % P, u3 = (u2 * u0) % P;
    c00 = (shape == 4) ? (tau * ec[0] * u3 % P) : (tau * ec[0] * u2 % P);
    e0_be = (tau * ec[3] * u3) % P;
    e0_ga = 0;
    if (shape == 2) e0_ga = (tau * ec[1]) % P;
    else            e0_be = (e0_be + tau * ec[1]) % P;
    e1_be = (tau * ec[4] * u3) % P;
    e1_ga = 0;
    if (shape == 3 || shape == 4) e1_ga = (tau * ec[2]) % P;
    else                          e1_be = (e1_be + tau * ec[2]) % P;
}

static int face_p_code(const FaceQ& f, int u0, int tau, int e_be, int e_ga) {
    int u2 = (u0 * u0) % P;
    int al = (tau * u0 * (f.q[0] + f.q[1] * u2 + f.q[3] * u0)) % P;
    int be = (e_be + tau * u0 * (f.q[4] + f.q[5] * u0)) % P;
    int ga = (e_ga + tau * u0 * f.q[2]) % P;
    return al + 7 * be + 49 * ga;
}

static bool check_full_zero_ns(int shape, const array<int, 6>& ec,
                               const FaceQ& f0, const FaceQ& f1, const FaceQ& f2, const FaceQ& f3,
                               int a, int b, int c, int d) {
    auto edges = shape_edges(shape);
    const FaceQ* fs[4] = {&f0, &f1, &f2, &f3};
    int f_idx[4][3] = {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}};
    for (int x0 = 0; x0 < P; ++x0)
    for (int x1 = 0; x1 < P; ++x1)
    for (int x2 = 0; x2 < P; ++x2)
    for (int x3 = 0; x3 < P; ++x3) {
        if (!x0 && !x1 && !x2 && !x3) continue;
        int first = x0 ? x0 : (x1 ? x1 : (x2 ? x2 : x3));
        if (first != 1) continue;
        int x[4] = {x0, x1, x2, x3};
        int val = 0, der[4] = {0, 0, 0, 0};
        for (int e = 0; e < 6; ++e) {
            int u = edges[e].first, v = edges[e].second;
            int xu = x[u], xv = x[v], xu2 = (xu * xu) % P, xu3 = (xu2 * xu) % P, xv2 = (xv * xv) % P;
            val = (val + ec[e] * xu3 * xv2) % P;
            der[u] = (der[u] + 3 * ec[e] * xu2 * xv2) % P;
            der[v] = (der[v] + 2 * ec[e] * xu3 * xv) % P;
        }
        for (int wf = 0; wf < 4; ++wf) {
            int i0 = f_idx[wf][0], i1 = f_idx[wf][1], i2 = f_idx[wf][2];
            int u = x[i0], v = x[i1], w = x[i2];
            auto& q = fs[wf]->q;
            int Q = (q[0]*u*u + q[1]*v*v + q[2]*w*w + q[3]*u*v + q[4]*u*w + q[5]*v*w) % P;
            int dQ0 = (2*q[0]*u + q[3]*v + q[4]*w) % P;
            int dQ1 = (2*q[1]*v + q[3]*u + q[5]*w) % P;
            int dQ2 = (2*q[2]*w + q[4]*u + q[5]*v) % P;
            val = (val + u * v * w * Q) % P;
            der[i0] = (der[i0] + v*w*Q + u*v*w*dQ0) % P;
            der[i1] = (der[i1] + u*w*Q + u*v*w*dQ1) % P;
            der[i2] = (der[i2] + u*v*Q + u*v*w*dQ2) % P;
        }
        int L = (a * x0 + b * x1 + c * x2 + d * x3) % P;
        int P4 = (x0 * x1 % P) * (x2 * x3 % P) % P;
        val = (val + P4 * L) % P;
        if (val != 0) continue;
        der[0] = (der[0] + (x1*x2%P*x3%P)*L + P4*a) % P;
        der[1] = (der[1] + (x0*x2%P*x3%P)*L + P4*b) % P;
        der[2] = (der[2] + (x0*x1%P*x3%P)*L + P4*c) % P;
        der[3] = (der[3] + (x0*x1%P*x2%P)*L + P4*d) % P;
        if (der[0] || der[1] || der[2] || der[3]) return false;
    }
    return true;
}

using Poly4 = array<uint8_t, 56>;
using Poly3 = array<uint8_t, 21>;
using Poly5 = array<uint8_t, 126>;

struct MonomialTables {
    array<array<int, 4>, 56> mon4{};
    int idx4[6][6][6][6]{};
    array<array<int, 3>, 21> mon3{};
    int drop4_to_3[4][21]{};
    array<array<int, 5>, 126> mon5{};
    int idx5[6][6][6][6][6]{};
    int drop5_to_4[5][56]{};

    MonomialTables() {
        memset(idx4, -1, sizeof(idx4));
        memset(idx5, -1, sizeof(idx5));
        int m4 = 0;
        for (int e0 = 0; e0 <= 5; ++e0)
        for (int e1 = 0; e1 <= 5 - e0; ++e1)
        for (int e2 = 0; e2 <= 5 - e0 - e1; ++e2) {
            int e3 = 5 - e0 - e1 - e2;
            mon4[m4] = {e0, e1, e2, e3};
            idx4[e0][e1][e2][e3] = m4++;
        }
        int m3 = 0;
        for (int a = 0; a <= 5; ++a)
        for (int b = 0; b <= 5 - a; ++b) {
            int c = 5 - a - b;
            mon3[m3++] = {a, b, c};
        }
        for (int r = 0; r < 4; ++r) {
            for (int i = 0; i < 21; ++i) {
                int e[4] = {0, 0, 0, 0};
                int pos = 0;
                for (int k = 0; k < 4; ++k) {
                    if (k != r) e[k] = mon3[i][pos++];
                }
                drop4_to_3[r][i] = idx4[e[0]][e[1]][e[2]][e[3]];
            }
        }
        int m5 = 0;
        for (int e0 = 0; e0 <= 5; ++e0)
        for (int e1 = 0; e1 <= 5 - e0; ++e1)
        for (int e2 = 0; e2 <= 5 - e0 - e1; ++e2)
        for (int e3 = 0; e3 <= 5 - e0 - e1 - e2; ++e3) {
            int e4 = 5 - e0 - e1 - e2 - e3;
            mon5[m5] = {e0, e1, e2, e3, e4};
            idx5[e0][e1][e2][e3][e4] = m5++;
        }
        for (int r = 0; r < 5; ++r) {
            for (int i = 0; i < 56; ++i) {
                int e[5] = {0, 0, 0, 0, 0};
                int pos = 0;
                for (int k = 0; k < 5; ++k) {
                    if (k != r) e[k] = mon4[i][pos++];
                }
                drop5_to_4[r][i] = idx5[e[0]][e[1]][e[2]][e[3]][e[4]];
            }
        }
    }
};

static bool verify_4vertex_tournament_shapes() {
    pair<int, int> pairs[6] = {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}};
    set<pair<int, int>> shapes[5];
    for (int s = 1; s <= 4; ++s) {
        auto ed = shape_edges(s);
        shapes[s].insert(ed.begin(), ed.end());
    }
    for (int mask = 0; mask < 64; ++mask) {
        vector<pair<int, int>> tourn;
        for (int e = 0; e < 6; ++e) {
            if ((mask >> e) & 1) tourn.push_back({pairs[e].second, pairs[e].first});
            else                 tourn.push_back(pairs[e]);
        }
        bool matched = false;
        array<int, 4> perm = {0, 1, 2, 3};
        do {
            set<pair<int, int>> img;
            for (auto [u, v] : tourn) img.insert({perm[u], perm[v]});
            for (int s = 1; s <= 4; ++s) {
                if (img == shapes[s]) { matched = true; break; }
            }
        } while (!matched && next_permutation(perm.begin(), perm.end()));
        if (!matched) return false;
    }
    return true;
}

static Poly4 build_poly4(const MonomialTables& mt, int shape, const array<int, 6>& ec,
                         const FaceQ& f0, const FaceQ& f1, const FaceQ& f2, const FaceQ& f3,
                         int a, int b, int c, int d) {
    Poly4 g{};
    auto add_term = [&](int e0, int e1, int e2, int e3, int val) {
        int idx = mt.idx4[e0][e1][e2][e3];
        g[idx] = (uint8_t)((g[idx] + val) % P);
    };
    auto edges = shape_edges(shape);
    for (int e = 0; e < 6; ++e) {
        int ex[4] = {0, 0, 0, 0};
        ex[edges[e].first] = 3;
        ex[edges[e].second] = 2;
        add_term(ex[0], ex[1], ex[2], ex[3], ec[e]);
    }
    const FaceQ* fs[4] = {&f0, &f1, &f2, &f3};
    int f_idx[4][3] = {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}};
    int q_exps[6][3] = {{3, 1, 1}, {1, 3, 1}, {1, 1, 3}, {2, 2, 1}, {2, 1, 2}, {1, 2, 2}};
    for (int wf = 0; wf < 4; ++wf) {
        for (int j = 0; j < 6; ++j) {
            int ex[4] = {0, 0, 0, 0};
            ex[f_idx[wf][0]] = q_exps[j][0];
            ex[f_idx[wf][1]] = q_exps[j][1];
            ex[f_idx[wf][2]] = q_exps[j][2];
            add_term(ex[0], ex[1], ex[2], ex[3], fs[wf]->q[j]);
        }
    }
    add_term(2, 1, 1, 1, a);
    add_term(1, 2, 1, 1, b);
    add_term(1, 1, 2, 1, c);
    add_term(1, 1, 1, 2, d);
    return g;
}

static int eval_poly4(const MonomialTables& mt, const Poly4& g, const int x[4]) {
    int xp[4][6];
    for (int i = 0; i < 4; ++i) {
        xp[i][0] = 1;
        for (int e = 1; e <= 5; ++e) xp[i][e] = (xp[i][e - 1] * x[i]) % P;
    }
    int val = 0;
    for (int m = 0; m < 56; ++m) {
        if (!g[m]) continue;
        const auto& ex = mt.mon4[m];
        int term = (g[m] * xp[0][ex[0]]) % P;
        term = (term * xp[1][ex[1]]) % P;
        term = (term * xp[2][ex[2]]) % P;
        term = (term * xp[3][ex[3]]) % P;
        val = (val + term) % P;
    }
    return val;
}

static bool verify_poly4_nonsingular_free(const MonomialTables& mt, const Poly4& g) {
    for (int x0 = 0; x0 < P; ++x0)
    for (int x1 = 0; x1 < P; ++x1)
    for (int x2 = 0; x2 < P; ++x2)
    for (int x3 = 0; x3 < P; ++x3) {
        if (!x0 && !x1 && !x2 && !x3) continue;
        int first = x0 ? x0 : (x1 ? x1 : (x2 ? x2 : x3));
        if (first != 1) continue;
        int x[4] = {x0, x1, x2, x3};
        int xp[4][6];
        for (int i = 0; i < 4; ++i) {
            xp[i][0] = 1;
            for (int e = 1; e <= 5; ++e) xp[i][e] = (xp[i][e - 1] * x[i]) % P;
        }
        int val = 0, der[4] = {0, 0, 0, 0};
        for (int m = 0; m < 56; ++m) {
            if (!g[m]) continue;
            const auto& ex = mt.mon4[m];
            int c = g[m];
            val = (val + c * xp[0][ex[0]] % P * xp[1][ex[1]] % P * xp[2][ex[2]] % P * xp[3][ex[3]]) % P;
            for (int k = 0; k < 4; ++k) {
                if (ex[k] == 0) continue;
                int dt = (c * ex[k]) % P;
                for (int j = 0; j < 4; ++j) {
                    dt = (dt * xp[j][j == k ? ex[j] - 1 : ex[j]]) % P;
                }
                der[k] = (der[k] + dt) % P;
            }
        }
        if (val == 0 && (der[0] || der[1] || der[2] || der[3])) return false;
    }
    return true;
}

static bool has_fifth_clique_zero(const MonomialTables& mt, const Poly4& g) {
    for (int x0 = 0; x0 < P; ++x0)
    for (int x1 = 0; x1 < P; ++x1)
    for (int x2 = 0; x2 < P; ++x2)
    for (int x3 = 0; x3 < P; ++x3) {
        if (!x0 && !x1 && !x2 && !x3) continue;
        int first = x0 ? x0 : (x1 ? x1 : (x2 ? x2 : x3));
        if (first != 1) continue;
        int x[4] = {x0, x1, x2, x3};
        if (eval_poly4(mt, g, x) != 0) continue;
        bool all_lines_nonvanishing = true;
        for (int i = 0; i < 4; ++i) {
            bool line_nonvanishing = false;
            for (int u = 0; u < P && !line_nonvanishing; ++u)
            for (int v = 0; v < P && !line_nonvanishing; ++v) {
                int y[4] = {(v * x[0]) % P, (v * x[1]) % P, (v * x[2]) % P, (v * x[3]) % P};
                y[i] = (y[i] + u) % P;
                if (eval_poly4(mt, g, y) != 0) line_nonvanishing = true;
            }
            if (!line_nonvanishing) { all_lines_nonvanishing = false; break; }
        }
        if (all_lines_nonvanishing) return true;
    }
    return false;
}

static Poly3 drop_var4(const MonomialTables& mt, const Poly4& g, int r) {
    Poly3 h{};
    for (int i = 0; i < 21; ++i) h[i] = g[mt.drop4_to_3[r][i]];
    return h;
}

static Poly4 drop_var5(const MonomialTables& mt, const Poly5& F, int r) {
    Poly4 g{};
    for (int i = 0; i < 56; ++i) g[i] = F[mt.drop5_to_4[r][i]];
    return g;
}

static Poly4 transform_poly4(const MonomialTables& mt, const Poly4& g,
                             const array<int, 4>& perm, const array<int, 4>& lam) {
    int lp[4][6];
    for (int i = 0; i < 4; ++i) {
        lp[i][0] = 1;
        for (int e = 1; e <= 5; ++e) lp[i][e] = (lp[i][e - 1] * lam[i]) % P;
    }
    Poly4 out{};
    for (int m = 0; m < 56; ++m) {
        if (!g[m]) continue;
        const auto& ex = mt.mon4[m];
        int ne[4] = {0, 0, 0, 0};
        int mult = g[m];
        for (int i = 0; i < 4; ++i) {
            ne[perm[i]] = ex[i];
            mult = (mult * lp[i][ex[i]]) % P;
        }
        int dst = mt.idx4[ne[0]][ne[1]][ne[2]][ne[3]];
        out[dst] = (uint8_t)((out[dst] + mult) % P);
    }
    return out;
}

static void find_compatible_5face_gluings(const MonomialTables& mt,
                                          const vector<Poly4>& pool,
                                          vector<array<int, 5>>& out_tuples) {
    out_tuples.clear();
    int n = (int)pool.size();
    vector<array<Poly3, 4>> drops(n);
    for (int i = 0; i < n; ++i) {
        for (int r = 0; r < 4; ++r) drops[i][r] = drop_var4(mt, pool[i], r);
    }

    vector<pair<Poly3, int>> by_d3(n);
    vector<pair<array<Poly3, 2>, int>> by_d23(n);
    vector<pair<array<Poly3, 3>, int>> by_d123(n);
    vector<pair<array<Poly3, 4>, int>> by_d0123(n);
    for (int i = 0; i < n; ++i) {
        by_d3[i] = {drops[i][3], i};
        by_d23[i] = {{drops[i][2], drops[i][3]}, i};
        by_d123[i] = {{drops[i][1], drops[i][2], drops[i][3]}, i};
        by_d0123[i] = {drops[i], i};
    }
    auto cmpKey = [](const auto& a, const auto& b) { return a.first < b.first; };
    sort(by_d3.begin(), by_d3.end(), cmpKey);
    sort(by_d23.begin(), by_d23.end(), cmpKey);
    sort(by_d123.begin(), by_d123.end(), cmpKey);
    sort(by_d0123.begin(), by_d0123.end(), cmpKey);

    for (int i4 = 0; i4 < n; ++i4) {
        const auto& g4 = drops[i4];
        auto [b3, e3] = equal_range(by_d3.begin(), by_d3.end(),
                                    pair<Poly3, int>{g4[3], -1}, cmpKey);
        for (auto it3 = b3; it3 != e3; ++it3) {
            int i3 = it3->second;
            const auto& g3 = drops[i3];
            array<Poly3, 2> k2 = {g3[2], g4[2]};
            auto [b2, e2] = equal_range(by_d23.begin(), by_d23.end(),
                                        pair<array<Poly3, 2>, int>{k2, -1}, cmpKey);
            for (auto it2 = b2; it2 != e2; ++it2) {
                int i2 = it2->second;
                const auto& g2 = drops[i2];
                array<Poly3, 3> k1 = {g2[1], g3[1], g4[1]};
                auto [b1, e1] = equal_range(by_d123.begin(), by_d123.end(),
                                            pair<array<Poly3, 3>, int>{k1, -1}, cmpKey);
                for (auto it1 = b1; it1 != e1; ++it1) {
                    int i1 = it1->second;
                    const auto& g1 = drops[i1];
                    array<Poly3, 4> k0 = {g1[0], g2[0], g3[0], g4[0]};
                    auto [b0, e0] = equal_range(by_d0123.begin(), by_d0123.end(),
                                                pair<array<Poly3, 4>, int>{k0, -1}, cmpKey);
                    for (auto it0 = b0; it0 != e0; ++it0) {
                        out_tuples.push_back({it0->second, i1, i2, i3, i4});
                    }
                }
            }
        }
    }
}

static bool verify_poly5_nonsingular_free(const MonomialTables& mt, const Poly5& F) {
    for (int x0 = 0; x0 < P; ++x0)
    for (int x1 = 0; x1 < P; ++x1)
    for (int x2 = 0; x2 < P; ++x2)
    for (int x3 = 0; x3 < P; ++x3)
    for (int x4 = 0; x4 < P; ++x4) {
        if (!x0 && !x1 && !x2 && !x3 && !x4) continue;
        int first = x0 ? x0 : (x1 ? x1 : (x2 ? x2 : (x3 ? x3 : x4)));
        if (first != 1) continue;
        int x[5] = {x0, x1, x2, x3, x4};
        int xp[5][6];
        for (int i = 0; i < 5; ++i) {
            xp[i][0] = 1;
            for (int e = 1; e <= 5; ++e) xp[i][e] = (xp[i][e - 1] * x[i]) % P;
        }
        int val = 0, der[5] = {0, 0, 0, 0, 0};
        for (int m = 0; m < 126; ++m) {
            if (!F[m]) continue;
            const auto& ex = mt.mon5[m];
            int c = F[m];
            val = (val + c * xp[0][ex[0]] % P * xp[1][ex[1]] % P * xp[2][ex[2]] % P * xp[3][ex[3]] % P * xp[4][ex[4]]) % P;
            for (int k = 0; k < 5; ++k) {
                if (ex[k] == 0) continue;
                int dt = (c * ex[k]) % P;
                for (int j = 0; j < 5; ++j) {
                    dt = (dt * xp[j][j == k ? ex[j] - 1 : ex[j]]) % P;
                }
                der[k] = (der[k] + dt) % P;
            }
        }
        if (val == 0 && (der[0] || der[1] || der[2] || der[3] || der[4])) return false;
    }
    return true;
}

static int run_f7_verification(int max_slices, int stop_at_4vars_orbit) {
    auto t0 = chrono::steady_clock::now();
    static MonomialTables mt;

    if (!verify_4vertex_tournament_shapes()) {
        cerr << "FAIL: 4-vertex tournament classification incomplete" << endl;
        return 1;
    }
    cout << "4-vertex tournament classification PASSED: 64/64 orientations covered by shapes g_1..g_4" << endl;

    long long t1_surv = 0, t2_surv = 0;
    int max_proj_z = 0;
    if (!verify_ternary_lemma8(t1_surv, t2_surv, max_proj_z)) {
        cerr << "FAIL: ternary Lemma 8 check failed (max_proj_zeros=" << max_proj_z << ")" << endl;
        return 1;
    }
    cout << "Lemma 8 ternary check PASSED: t1_survivors=" << t1_surv
         << " t2_survivors=" << t2_surv << " max_projective_zeros=" << max_proj_z << endl;

    long long total_tuples_covered = 0;
    auto orbits = get_all_edge_orbits(total_tuples_covered);
    if (total_tuples_covered != 4LL * 46656LL) {
        cerr << "FAIL: orbit partition covered " << total_tuples_covered
             << " != 186624 edge tuples" << endl;
        return 1;
    }
    cout << "Orbit partition PASSED: orbits=" << orbits.size()
         << " covered_tuples=" << total_tuples_covered << endl;

    static UnivSliceEngine eng;

    // Self-test 1: 500 random 4-variable forms vs bivariate slice evaluation
    // AND Self-test 2: 200 random (c00, p0, p1) rows verifying c00->1 scaling equivalence!
    mt19937 rng(42);
    for (int t = 0; t < 500; ++t) {
        auto& orb = orbits[rng() % orbits.size()];
        FaceQ f[4];
        for (int wf = 0; wf < 4; ++wf)
            for (int j = 0; j < 6; ++j) f[wf].q[j] = rng() % P;
        int a = rng() % P, b = rng() % P, c = rng() % P, d = rng() % P;
        int u0 = 1 + rng() % 6;
        int tau, c00, e0_be, e0_ga, e1_be, e1_ga;
        get_slice_params(orb.shape, orb.ec, u0, tau, c00, e0_be, e0_ga, e1_be, e1_ga);
        int p0 = face_p_code(f[0], u0, tau, e0_be, e0_ga);
        int p1 = face_p_code(f[1], u0, tau, e1_be, e1_ga);
        int s1 = (tau * (f[2].q[1] + u0 * f[3].q[1])) % P;
        int s2 = (tau * (f[2].q[2] + u0 * f[3].q[2])) % P;
        int s5 = (tau * (f[2].q[5] + u0 * f[3].q[5])) % P;
        int u2 = (u0 * u0) % P, u3 = (u2 * u0) % P;
        int A0 = (tau * (f[2].q[0] + u3 * f[3].q[0] + u0 * (a + b * u0))) % P;
        int C0 = (tau * (f[2].q[3] + u2 * f[3].q[3] + u0 * c)) % P;
        int D0 = (tau * (f[2].q[4] + u2 * f[3].q[4] + u0 * d)) % P;

        int x2 = 1 + rng() % 6, x3 = 1 + rng() % 6;
        int al0 = p0 % 7, be0 = (p0 / 7) % 7, ga0 = (p0 / 49) % 7;
        int al1 = p1 % 7, be1 = (p1 / 7) % 7, ga1 = (p1 / 49) % 7;
        int H = (c00 + al0*x2 + be0*x2*x2 + ga0*x2*x2*x2
               + al1*x3 + be1*x3*x3 + ga1*x3*x3*x3
               + s1*(x2*x2*x2%P)*x3 + s2*x2*(x3*x3*x3%P) + s5*x2*x2*x3*x3
               + (x2*x2*x2%P)*x3*x3 + x2*x3*(A0 + C0*x2 + D0*x3)) % P;
        auto edges = shape_edges(orb.shape);
        int x[4] = {1, u0, x2, x3};
        int g = 0;
        for (int e = 0; e < 6; ++e) {
            int u = edges[e].first, v = edges[e].second;
            g = (g + orb.ec[e] * mod_pow_p(x[u], 3, P) * mod_pow_p(x[v], 2, P)) % P;
        }
        int f_idx[4][3] = {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}};
        for (int wf = 0; wf < 4; ++wf) {
            int u = x[f_idx[wf][0]], v = x[f_idx[wf][1]], w = x[f_idx[wf][2]];
            auto& q = f[wf].q;
            int Q = (q[0]*u*u + q[1]*v*v + q[2]*w*w + q[3]*u*v + q[4]*u*w + q[5]*v*w) % P;
            g = (g + u * v * w * Q) % P;
        }
        g = (g + (u0 * x2 * x3 % P) * (a + b * u0 + c * x2 + d * x3)) % P;
        if ((tau * g) % P != H) {
            cerr << "FAIL: slice decomposition self-test mismatch at trial " << t << endl;
            return 1;
        }
    }
    for (int t = 0; t < 100; ++t) {
        int c00 = 1 + rng() % 6, p0 = rng() % 343, p1 = rng() % 343, sc = rng() % 343;
        int rid = eng.ensure_norm_row(eng.scale_p0[c00][p0], eng.scale_p1[c00][p1]);
        int sc_n = eng.scale_sc[c00][sc];
        set<int> got_sids;
        if (eng.row_slot[rid] != -1) {
            int sl = eng.row_slot[rid];
            for (int q = eng.slot_sc_ofs[sl][sc_n]; q < eng.slot_sc_ofs[sl][sc_n + 1]; ++q)
                got_sids.insert(eng.unscale_sid[c00][eng.all_sids[q]]);
        }
        int al0 = p0%7, be0 = (p0/7)%7, ga0 = (p0/49)%7;
        int al1 = p1%7, be1 = (p1/7)%7, ga1 = (p1/49)%7;
        int s1 = sc%7, s2 = (sc/7)%7, s5 = (sc/49)%7;
        set<int> direct_sids;
        for (int sid = 0; sid < 343; ++sid) {
            int A0 = sid%7, C0 = (sid/7)%7, D0 = (sid/49)%7;
            bool ns = false;
            for (int x2 = 1; x2 < P && !ns; ++x2)
            for (int x3 = 1; x3 < P && !ns; ++x3) {
                int x2_2=(x2*x2)%P, x2_3=(x2_2*x2)%P, x3_2=(x3*x3)%P, x3_3=(x3_2*x3)%P;
                int H = (c00 + al0*x2 + be0*x2_2 + ga0*x2_3 + al1*x3 + be1*x3_2 + ga1*x3_3
                       + s1*x2_3*x3 + s2*x2*x3_3 + s5*x2_2*x3_2 + x2_3*x3_2
                       + x2*x3*(A0 + C0*x2 + D0*x3)) % P;
                if (H != 0) continue;
                int d2 = (al0 + 2*be0*x2 + 3*ga0*x2_2 + 3*s1*x2_2*x3 + s2*x3_3 + 2*s5*x2*x3_2
                        + 3*x2_2*x3_2 + x3*(A0 + 2*C0*x2 + D0*x3)) % P;
                int d3 = (al1 + 2*be1*x3 + 3*ga1*x3_2 + s1*x2_3 + 3*s2*x2*x3_2 + 2*s5*x2_2*x3
                        + 2*x2_3*x3 + x2*(A0 + C0*x2 + 2*D0*x3)) % P;
                if (d2 || d3) ns = true;
            }
            if (!ns) direct_sids.insert(sid);
        }
        if (got_sids != direct_sids) {
            cerr << "FAIL: c00 scaling self-test mismatch at trial " << t << endl;
            return 1;
        }
    }
    cout << "Algebra & c00-scaling self-tests PASSED (500 + 100 exact checks)" << endl;

    static uint16_t sc_add_u0[343][343][7];
    for (int a = 0; a < 343; ++a) {
        int a1 = a % 7, a2 = (a / 7) % 7, a5 = (a / 49) % 7;
        for (int b = 0; b < 343; ++b) {
            int b1 = b % 7, b2 = (b / 7) % 7, b5 = (b / 49) % 7;
            for (int u0 = 1; u0 < 7; ++u0) {
                sc_add_u0[a][b][u0] = ((a1 + u0*b1) % 7) + 7*((a2 + u0*b2) % 7) + 49*((a5 + u0*b5) % 7);
            }
        }
    }

    static uint64_t patC_lut[7][7][128][7];
    memset(patC_lut, 0, sizeof(patC_lut));
    for (int c00 = 1; c00 <= 6; ++c00) {
        for (int u0 = 1; u0 <= 6; ++u0) {
            int iu0 = inv_mod_p(u0, P);
            for (int mask = 0; mask < 128; ++mask) {
                for (int a2 = 0; a2 < 7; ++a2) {
                    if (!(mask & (1 << a2))) continue;
                    int C0 = (eng.unscale_sid[c00][7 * a2] / 7) % 7;
                    for (int bC = 0; bC < 7; ++bC) {
                        int tc = ((C0 - bC + 7) * iu0) % 7;
                        patC_lut[c00][u0][mask][bC] |= (1ULL << (tc * 9));
                    }
                }
            }
        }
    }

    // Self-test 3: planted 5-variable gluing test verifying find_compatible_5face_gluings.
    {
        vector<Poly4> test_pool;
        vector<Poly5> planted(10);
        for (int t = 0; t < 10; ++t) {
            for (int m = 0; m < 126; ++m) planted[t][m] = (uint8_t)(rng() % P);
            for (int r = 0; r < 5; ++r) test_pool.push_back(drop_var5(mt, planted[t], r));
        }
        sort(test_pool.begin(), test_pool.end());
        test_pool.erase(unique(test_pool.begin(), test_pool.end()), test_pool.end());
        vector<array<int, 5>> test_gluings;
        find_compatible_5face_gluings(mt, test_pool, test_gluings);
        set<array<int, 5>> gluing_set(test_gluings.begin(), test_gluings.end());
        for (int t = 0; t < 10; ++t) {
            array<int, 5> exp_tup;
            for (int r = 0; r < 5; ++r) {
                Poly4 face = drop_var5(mt, planted[t], r);
                exp_tup[r] = (int)(lower_bound(test_pool.begin(), test_pool.end(), face) - test_pool.begin());
            }
            if (!gluing_set.count(exp_tup)) {
                cerr << "FAIL: planted 5-face gluing self-test missed planted tuple " << t << endl;
                return 1;
            }
        }
        cout << "Planted 5-face gluing self-test PASSED (10/10 planted 5-variable forms recovered)" << endl;
    }

    unsigned nthreads = (max_slices < 6 || stop_at_4vars_orbit >= 0)
        ? 1u
        : max(1u, min(8u, thread::hardware_concurrency()));

    // In multi-threaded full-scan mode, pre-populate all 343 * 343 = 117,649 normalized slice rows
    // once so `eng` is immutable across threads; in single-orbit/truncated control modes, compute
    // slice rows lazily on demand.
    if (nthreads > 1u) {
        for (int p0 = 0; p0 < 343; ++p0)
            for (int p1 = 0; p1 < 343; ++p1)
                eng.ensure_norm_row(p0, p1);
    }

    int inv2 = inv_mod_p(2, P);
    struct alignas(64) U1024 {
        uint64_t w[16];
    };
    atomic<size_t> next_oi{0};
    atomic<int> early_fail_orbit{-1};
    vector<long long> thr_survivors(nthreads, 0);
    vector<long long> thr_stage2(nthreads, 0);
    vector<long long> thr_slice_surv(nthreads, 0);
    vector<vector<pair<int, Poly4>>> thr_polys(nthreads);

    auto worker = [&](unsigned tid) {
        vector<U1024> vC(7 * 2401);
        long long loc_surv = 0, loc_st2 = 0, loc_sl6 = 0;
        vector<pair<int, Poly4>> loc_polys;

        while (true) {
            if (early_fail_orbit.load(memory_order_relaxed) != -1) break;
            size_t oi = next_oi.fetch_add(1, memory_order_relaxed);
            if (oi >= orbits.size()) break;
            if (stop_at_4vars_orbit >= 0 && (int)oi != stop_at_4vars_orbit) continue;

            const auto& orb = orbits[oi];
            int s = orb.shape;
            const auto& ec = orb.ec;
            int d01 = (s == 4) ? 1 : 0, d02 = (s == 2) ? 1 : 0, d03 = (s == 3 || s == 4) ? 1 : 0;
            auto F0_all = get_surviving_faces(d01, ec[0], d02, ec[1], 0, ec[3]);
            auto F1 = get_surviving_faces(d01, ec[0], d03, ec[2], 0, ec[4]);
            auto F2 = get_surviving_faces(d02, ec[1], d03, ec[2], 0, ec[5]);
            auto F3 = get_surviving_faces(0,   ec[3], 0,   ec[4], 0, ec[5]);

            vector<FaceQ> F0;
            if (orb.stab.size() <= 1) {
                F0 = F0_all;
            } else {
                set<array<int, 6>> seen_f0;
                for (auto& f : F0_all) {
                    array<int, 6> cur = {f.q[0], f.q[1], f.q[2], f.q[3], f.q[4], f.q[5]};
                    if (seen_f0.count(cur)) continue;
                    for (auto& st : orb.stab) {
                        int c = st[0], l0 = st[1], l2 = st[3];
                        int pref = (c * l0 % P * l2) % P;
                        array<int, 6> nxt = {
                            (pref * f.q[0] % P * l0 % P * l0) % P,
                            (pref * f.q[1]) % P,
                            (pref * f.q[2] % P * l2 % P * l2) % P,
                            (pref * f.q[3] % P * l0) % P,
                            (pref * f.q[4] % P * l0 % P * l2) % P,
                            (pref * f.q[5] % P * l2) % P
                        };
                        seen_f0.insert(nxt);
                    }
                    F0.push_back(f);
                }
            }

            int tau = inv_mod_p(ec[5], P);
            int c00_u[7], e0_be[7], e0_ga[7], e1_be[7], e1_ga[7];
            for (int u0 = 1; u0 <= 6; ++u0) {
                int t_dummy;
                get_slice_params(s, ec, u0, t_dummy, c00_u[u0], e0_be[u0], e0_ga[u0], e1_be[u0], e1_ga[u0]);
            }

            uint16_t inv_scale_sc[7][343];
            for (int u0 = 1; u0 <= max_slices; ++u0) {
                int c00 = c00_u[u0];
                for (int sc = 0; sc < 343; ++sc) inv_scale_sc[u0][eng.scale_sc[c00][sc]] = sc;
            }

            vector<array<int, 7>> r0_pn(F0.size()), r1_pn(F1.size());
            for (size_t i = 0; i < F0.size(); ++i)
                for (int u0 = 1; u0 <= max_slices; ++u0)
                    r0_pn[i][u0] = eng.scale_p0[c00_u[u0]][face_p_code(F0[i], u0, tau, e0_be[u0], e0_ga[u0])];
            for (size_t i = 0; i < F1.size(); ++i)
                for (int u0 = 1; u0 <= max_slices; ++u0)
                    r1_pn[i][u0] = eng.scale_p1[c00_u[u0]][face_p_code(F1[i], u0, tau, e1_be[u0], e1_ga[u0])];

            struct F2Desc { int q2c, t0, t3, t4; };
            struct F3Desc { int q3c, t0, t3, t4; };
            vector<F2Desc> D2(F2.size());
            vector<F3Desc> D3(F3.size());
            for (size_t i = 0; i < F2.size(); ++i) {
                int c1 = (tau * F2[i].q[1]) % P, c2 = (tau * F2[i].q[2]) % P, c5 = (tau * F2[i].q[5]) % P;
                D2[i] = {c1 + 7*c2 + 49*c5, (tau * F2[i].q[0]) % P, (tau * F2[i].q[3]) % P, (tau * F2[i].q[4]) % P};
            }
            for (size_t i = 0; i < F3.size(); ++i) {
                int c1 = (tau * F3[i].q[1]) % P, c2 = (tau * F3[i].q[2]) % P, c5 = (tau * F3[i].q[5]) % P;
                D3[i] = {c1 + 7*c2 + 49*c5, (tau * F3[i].q[0]) % P, (tau * F3[i].q[3]) % P, (tau * F3[i].q[4]) % P};
            }

            // Pack 5 twelve-bit indices c1..c5 into one 8-byte uint64_t; cold struct is 6 bytes!
            struct PairCold { uint16_t idxC6, r2, r3; };
            size_t npairs = D2.size() * D3.size();
            vector<uint64_t> phot;
            vector<PairCold> pcold;
            phot.reserve(npairs);
            pcold.reserve(npairs);
            for (size_t r2 = 0; r2 < D2.size(); ++r2) {
                const auto& d2 = D2[r2];
                for (size_t r3 = 0; r3 < D3.size(); ++r3) {
                    const auto& d3 = D3[r3];
                    uint16_t ic[7] = {0};
                    const uint16_t* scu = sc_add_u0[d2.q2c][d3.q3c];
                    for (int u0 = 1; u0 <= max_slices; ++u0) {
                        int u2 = (u0 * u0) % P;
                        ic[u0] = (uint16_t)(scu[u0] * 7 + (d2.t3 + u2 * d3.t3) % P);
                    }
                    uint64_t c1 = ic[1], c2 = ic[2];
                    uint64_t c3 = max_slices >= 3 ? ic[3] : ic[2];
                    uint64_t c4 = max_slices >= 4 ? ic[4] : ic[2];
                    uint64_t c5 = max_slices >= 5 ? ic[5] : ic[2];
                    phot.push_back(c1 | (c2 << 12) | (c3 << 24) | (c4 << 36) | (c5 << 48));
                    pcold.push_back({max_slices >= 6 ? ic[6] : ic[2], (uint16_t)r2, (uint16_t)r3});
                }
            }

            vector<int> rid_i1(7 * max((size_t)1, F1.size()), 0);

            for (size_t i0 = 0; i0 < F0.size(); ++i0) {
                if (early_fail_orbit.load(memory_order_relaxed) != -1) break;
                for (int u0 = 1; u0 <= max_slices; ++u0) {
                    int p0n = r0_pn[i0][u0];
                    for (size_t i1 = 0; i1 < F1.size(); ++i1) {
                        int p1n = r1_pn[i1][u0];
                        if (nthreads == 1u) eng.ensure_norm_row(p0n, p1n);
                        rid_i1[u0 * F1.size() + i1] = p0n * 343 + p1n;
                    }
                }

                // Process 144 i1 lanes at once (16 x 9 lanes in U1024, L2-resident, zero vD table)!
                for (size_t i1_base = 0; i1_base < F1.size(); i1_base += 144) {
                    size_t total_lanes = min((size_t)144, F1.size() - i1_base);
                    memset(vC.data(), 0, vC.size() * sizeof(U1024));

                    for (int u0 = 1; u0 <= max_slices; ++u0) {
                        int c00 = c00_u[u0];
                        const uint16_t* inv_sc = inv_scale_sc[u0];
                        const auto& patCu = patC_lut[c00][u0];
                        U1024* vCu = &vC[u0 * 2401];

                        for (size_t g = 0; g < total_lanes; ++g) {
                            size_t word = g / 9, lane = g % 9;
                            int rid = rid_i1[u0 * F1.size() + i1_base + g];
                            int beg_sc = eng.row_sc_beg[rid], end_sc = eng.row_sc_end[rid];
                            for (int p = beg_sc; p < end_sc; ++p) {
                                int sc = inv_sc[eng.active_scs[p]];
                                const uint64_t* pC = patCu[eng.active_cn[p]];
                                U1024* dstC = &vCu[sc * 7];
                                for (int b = 0; b < 7; ++b) {
                                    dstC[b].w[word] |= (pC[b] << lane);
                                }
                            }
                        }
                    }

                    const U1024* vC1 = &vC[1 * 2401];
                    const U1024* vC2 = &vC[2 * 2401];
                    const U1024* vC3 = &vC[(max_slices >= 3 ? 3 : 2) * 2401];
                    const U1024* vC4 = &vC[(max_slices >= 4 ? 4 : 2) * 2401];
                    const U1024* vC5 = &vC[(max_slices >= 5 ? 5 : 2) * 2401];
                    const U1024* vC6 = &vC[(max_slices >= 6 ? 6 : 2) * 2401];

                    for (size_t pi = 0; pi < npairs; ++pi) {
                        uint64_t pk = phot[pi];
                        const U1024& a1 = vC1[pk & 0xFFFU];
                        const U1024& a2 = vC2[(pk >> 12) & 0xFFFU];
                        const U1024& a3 = vC3[(pk >> 24) & 0xFFFU];
                        const U1024& a4 = vC4[(pk >> 36) & 0xFFFU];
                        const U1024& a5 = vC5[pk >> 48];
                        uint64_t m[16];
                        uint64_t any = 0;
                        for (int w = 0; w < 16; ++w) {
                            m[w] = a1.w[w] & a2.w[w] & a3.w[w] & a4.w[w] & a5.w[w];
                            any |= m[w];
                        }
                        if (!any) continue;

                        const auto& pc = pcold[pi];
                        const U1024& a6 = vC6[pc.idxC6];
                        int r2 = pc.r2, r3 = pc.r3;
                        const auto& d2 = D2[r2];
                        const auto& d3 = D3[r3];
                        const uint16_t* scu = sc_add_u0[d2.q2c][d3.q3c];

                        for (int word = 0; word < 16; ++word) {
                            uint64_t mc = m[word] & a6.w[word];
                            if (!mc) continue;
                            uint64_t lane_c = (mc | (mc >> 9) | (mc >> 18) | (mc >> 27) | (mc >> 36) | (mc >> 45) | (mc >> 54)) & 0x1FFULL;
                            while (lane_c) {
                                int lane = __builtin_ctzll(lane_c);
                                lane_c &= lane_c - 1;
                                size_t i1 = i1_base + word * 9 + lane;
                                loc_st2++;

                                int c00_1 = c00_u[1], c00_2 = c00_u[2];
                                int rid1 = rid_i1[1 * F1.size() + i1];
                                int rid2 = rid_i1[2 * F1.size() + i1];
                                int scn1 = eng.scale_sc[c00_1][scu[1]];
                                int scn2 = eng.scale_sc[c00_2][scu[2]];
                                int sl1 = eng.row_slot[rid1], sl2 = eng.row_slot[rid2];
                                int beg1 = eng.slot_sc_ofs[sl1][scn1], end1 = eng.slot_sc_ofs[sl1][scn1 + 1];
                                int beg2 = eng.slot_sc_ofs[sl2][scn2], end2 = eng.slot_sc_ofs[sl2][scn2 + 1];

                                int beg_u[7], end_u[7];
                                for (int u0 = 3; u0 <= max_slices; ++u0) {
                                    int ridu = rid_i1[u0 * F1.size() + i1];
                                    int scnu = eng.scale_sc[c00_u[u0]][scu[u0]];
                                    int slu = eng.row_slot[ridu];
                                    beg_u[u0] = eng.slot_sc_ofs[slu][scnu];
                                    end_u[u0] = eng.slot_sc_ofs[slu][scnu + 1];
                                }

                                for (int p_1 = beg1; p_1 < end1; ++p_1) {
                                    int sid1 = eng.unscale_sid[c00_1][eng.all_sids[p_1]];
                                    int A0_1 = sid1 % 7, C0_1 = (sid1 / 7) % 7, D0_1 = (sid1 / 49) % 7;
                                    int tc = (C0_1 - d2.t3 - d3.t3 + 14) % P;
                                    if (!((mc >> (tc * 9 + lane)) & 1ULL)) continue;
                                    int td = (D0_1 - d2.t4 - d3.t4 + 14) % P;
                                    int C0_2_exp = (d2.t3 + 4 * d3.t3 + 2 * tc) % P;
                                    int D0_2_exp = (d2.t4 + 4 * d3.t4 + 2 * td) % P;
                                    int s_ab1 = (A0_1 - d2.t0 - d3.t0 + 14) % P;

                                    for (int p_2 = beg2; p_2 < end2; ++p_2) {
                                        int sid2 = eng.unscale_sid[c00_2][eng.all_sids[p_2]];
                                        if ((sid2 / 7) % 7 != C0_2_exp) continue;
                                        if ((sid2 / 49) % 7 != D0_2_exp) continue;
                                        int A0_2 = sid2 % 7;
                                        int s_ab2 = (inv2 * (A0_2 - d2.t0 - d3.t0 + 14)) % P;
                                        int tb = (s_ab2 - s_ab1 + 7) % P;
                                        int ta = (s_ab1 - tb + 7) % P;

                                        bool all_ok = true;
                                        for (int u0 = 3; u0 <= max_slices; ++u0) {
                                            int u2 = (u0 * u0) % P, u3 = (u2 * u0) % P;
                                            int A0_u = (d2.t0 + u3 * d3.t0 + u0 * (ta + tb * u0)) % P;
                                            int C0_u = (d2.t3 + u2 * d3.t3 + u0 * tc) % P;
                                            int D0_u = (d2.t4 + u2 * d3.t4 + u0 * td) % P;
                                            uint16_t exp_unscaled = A0_u + 7 * C0_u + 49 * D0_u;
                                            int c00u = c00_u[u0];
                                            bool found = false;
                                            for (int q = beg_u[u0]; q < end_u[u0]; ++q) {
                                                if (eng.unscale_sid[c00u][eng.all_sids[q]] == exp_unscaled) {
                                                    found = true;
                                                    break;
                                                }
                                            }
                                            if (!found) { all_ok = false; break; }
                                        }
                                        if (all_ok) {
                                            loc_sl6++;
                                            if (max_slices < 6) {
                                                int expected = -1;
                                                early_fail_orbit.compare_exchange_strong(expected, (int)oi);
                                                return;
                                            }
                                            int a = (ec[5] * ta) % P;
                                            int b = (ec[5] * tb) % P;
                                            int c = (ec[5] * tc) % P;
                                            int d = (ec[5] * td) % P;
                                            if (check_full_zero_ns(s, ec, F0[i0], F1[i1], F2[r2], F3[r3], a, b, c, d)) {
                                                loc_surv++;
                                                loc_polys.push_back({(int)oi, build_poly4(mt, s, ec, F0[i0], F1[i1], F2[r2], F3[r3], a, b, c, d)});
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        thr_survivors[tid] = loc_surv;
        thr_stage2[tid] = loc_st2;
        thr_slice_surv[tid] = loc_sl6;
        thr_polys[tid] = std::move(loc_polys);
    };

    vector<thread> pool;
    for (unsigned t = 0; t < nthreads; ++t) pool.emplace_back(worker, t);
    for (auto& th : pool) th.join();

    if (early_fail_orbit.load() != -1) {
        cout << "FAIL max_slices=" << max_slices
             << " uneliminated_candidate_at_orbit=" << early_fail_orbit.load() << endl;
        return 1;
    }

    long long total_survivors = 0, total_stage2_quads = 0, total_slice_survivors = 0;
    vector<pair<int, Poly4>> surv_reps;
    for (unsigned t = 0; t < nthreads; ++t) {
        total_survivors += thr_survivors[t];
        total_stage2_quads += thr_stage2[t];
        total_slice_survivors += thr_slice_surv[t];
        for (auto& pr : thr_polys[t]) surv_reps.push_back(pr);
    }
    sort(surv_reps.begin(), surv_reps.end());

    for (const auto& [oi, g] : surv_reps) {
        if (!verify_poly4_nonsingular_free(mt, g)) {
            cerr << "FAIL: Poly4 monomial table reconstruction mismatch at orbit " << oi << endl;
            return 1;
        }
    }

    if (stop_at_4vars_orbit >= 0) {
        if (total_survivors != 0) {
            cout << "FAIL stop_at_4vars_orbit=" << stop_at_4vars_orbit
                 << " quaternary_survivors=" << total_survivors
                 << " (4-variable emptiness fails at p=7 without Stage 3 5-variable elimination)" << endl;
            return 1;
        }
        cout << "UNEXPECTED: zero 4-variable survivors at orbit " << stop_at_4vars_orbit << endl;
        return 0;
    }

    // Stage 2b: verify QuaternaryNoFifthCliqueZero7 on all surviving quaternary orbit representatives.
    long long fifth_clique_zeros = 0;
    for (const auto& [oi, g] : surv_reps) {
        if (has_fifth_clique_zero(mt, g)) {
            fifth_clique_zeros++;
        }
    }
    if (fifth_clique_zeros != 0) {
        cout << "FAIL prime=7 fifth_clique_zeros=" << fifth_clique_zeros << endl;
        return 1;
    }

    // Stage 3: expand the full S_4 x (F_7^\times)^4 monomial orbit S4 of all surviving quaternary forms.
    vector<Poly4> S4;
    S4.reserve(surv_reps.size() * 31104);
    {
        array<int, 4> perm = {0, 1, 2, 3};
        do {
            for (int l0 = 1; l0 < P; ++l0)
            for (int l1 = 1; l1 < P; ++l1)
            for (int l2 = 1; l2 < P; ++l2)
            for (int l3 = 1; l3 < P; ++l3) {
                array<int, 4> lam = {l0, l1, l2, l3};
                for (const auto& [oi, g] : surv_reps) {
                    S4.push_back(transform_poly4(mt, g, perm, lam));
                }
            }
        } while (next_permutation(perm.begin(), perm.end()));
    }
    sort(S4.begin(), S4.end());
    S4.erase(unique(S4.begin(), S4.end()), S4.end());

    // Explicitly confirm closure of S4 under overall scalar multiplication c in F_7^\times.
    for (const auto& g : S4) {
        for (int c = 2; c < P; ++c) {
            Poly4 cg{};
            for (int m = 0; m < 56; ++m) cg[m] = (uint8_t)((c * g[m]) % P);
            if (!binary_search(S4.begin(), S4.end(), cg)) {
                cerr << "FAIL: S4 not closed under scalar multiplication by " << c << endl;
                return 1;
            }
        }
    }

    // Check all compatible 5-tuples (G_0, G_1, G_2, G_3, G_4) in S4^5 gluing along all 10 shared 3-faces.
    vector<array<int, 5>> gluings;
    find_compatible_5face_gluings(mt, S4, gluings);

    long long quinary_survivors = 0;
    for (const auto& tup : gluings) {
        Poly5 baseF{};
        for (int r = 0; r < 5; ++r) {
            const Poly4& face = S4[tup[r]];
            for (int i = 0; i < 56; ++i) {
                baseF[mt.drop5_to_4[r][i]] = face[i];
            }
        }
        int idx_11111 = mt.idx5[1][1][1][1][1];
        for (int c11111 = 0; c11111 < P; ++c11111) {
            baseF[idx_11111] = (uint8_t)c11111;
            if (verify_poly5_nonsingular_free(mt, baseF)) {
                quinary_survivors++;
            }
        }
    }

    double dt = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    if (quinary_survivors != 0) {
        cout << "FAIL prime=7 quinary_survivors=" << quinary_survivors << endl;
        return 1;
    }
    cout << "PASS prime=7 orbits=" << orbits.size()
         << " covered_edge_tuples=" << total_tuples_covered
         << " stage2_quads=" << total_stage2_quads
         << " slice6_survivors=" << total_slice_survivors
         << " quaternary_orbit_survivors=" << total_survivors
         << " quaternary_full_orbit_forms=" << S4.size()
         << " fifth_clique_zeros=" << fifth_clique_zeros
         << " compatible_5face_gluings=" << gluings.size()
         << " quinary_survivors=" << quinary_survivors
         << " elapsed_s=" << dt << endl;
    return 0;
}

} // namespace f7

int main(int argc, char** argv) {
    int prime = 7;
    int max_slices = 6;
    int stop_at_4vars_orbit = -1;
    for (int i = 1; i < argc; ++i) {
        string arg = argv[i];
        if (arg == "--prime" && i + 1 < argc) {
            prime = stoi(argv[++i]);
        } else if (arg == "--max-slices" && i + 1 < argc) {
            max_slices = stoi(argv[++i]);
        } else if (arg == "--stop-at-4vars-orbit" && i + 1 < argc) {
            stop_at_4vars_orbit = stoi(argv[++i]);
        } else {
            cerr << "Unknown argument: " << arg << endl;
            return 2;
        }
    }
    if (prime == 5) {
        return run_prime5_negative_control();
    }
    if (prime != 7 || max_slices < 2 || max_slices > 6 || stop_at_4vars_orbit < -1 || stop_at_4vars_orbit >= 318) {
        cerr << "Unsupported parameters: prime=" << prime << " max_slices=" << max_slices
             << " stop_at_4vars_orbit=" << stop_at_4vars_orbit << endl;
        return 2;
    }
    return f7::run_f7_verification(max_slices, stop_at_4vars_orbit);
}
