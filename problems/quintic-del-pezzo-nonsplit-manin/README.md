# Manin-Peyre Conjecture for Non-Split (1, 1, 2) Smooth Quintic Del Pezzo Surfaces over Q

Status: open

## Target & External Benchmarks

Prove the full Manin-Peyre conjecture—including the exact Peyre Tamagawa leading constant `c(S_d) = (1/24) * tau_infty(S_d) * prod_p tau_p(S_d)` and `O_d(B * (log B)^2 * log log B)` error term—for **every** non-split `(1, 1, 2)` smooth quintic del Pezzo surface over `Q` (`forall d : Z, not (IsSquare d)`), realized in its canonical bidegree-`(2, 1)` anticanonical conic-bundle / `P^5` model

`S_d : y_0 (x_0 x_1 - d x_2^2) + y_1 x_2 (x_0 - x_1) = 0  subset  P^2_Q x P^1_Q`

(`rho(S_d) = 4`, blow-up of `P^2_Q` at `[1:0:0]`, `[0:1:0]`, and the `Q(sqrt(d))`-conjugate pair `[+-sqrt(d) : +-sqrt(d) : 1]`, accompanied by the `PGL_3(Q)` classification showing every general-position `(1, 1, 2)` four-point configuration in `P^2` transforms over `Q` to this normal form), counting rational points of biprojective anticanonical height `H(x) H(y) <= B` on the open complement `U_d` of all 10 geometric `(-1)`-curves:

- **Closest known results (confirmed open for all non-square `d != -1` as of Dec 2026 in Colpo-Derenthal-Hwang `arXiv:2612.22699`, §1.1, and Heath-Brown-Loughran `arXiv:2506.02829`, June 2025):**
  - R. de la Breteche (*Duke Math. J.* 113 (2002), 421-464), T. D. Browning (*New York J. Math.* 28 (2022), 1193-1229), C. Bernert & U. Derenthal (*Adv. Math.* 482 (2025), 110561; `arXiv:2505.06065`, May 2025): split `(1, 1, 1, 1)` surfaces only.
  - R. de la Breteche & E. Fouvry (*J. Reine Angew. Math.* 576 (2004), 63-122): non-split `(1, 1, 2)` **only for `d = -1` (`Q(i)`)**, relying on Gaussian-integer `Z[i]` unique factorization and unit finiteness.
  - D. R. Heath-Brown & D. Loughran (`arXiv:2506.02829`, June 2025): order-of-magnitude bounds `B (log B)^3 << N(U, B) << B (log B)^3` (Theorem 1.1) and half-cone asymptotic `N_1(U, B) ~ c_{S,1} B (log B)^3` for `H(x) <= H(y)` (Theorem 1.3), with the full Manin-Peyre asymptotic proved only for type `(4)` with Galois group `A_4` or `S_4` (`rho = 2`, Theorem 1.2). All non-split `(1, 1, 2)` surfaces with `d != -1` (all real quadratic fields `d > 1` and all imaginary quadratic fields `d < -1`, arbitrary class number) remain open.

## Proof Architecture (`TruthMines/QuinticDelPezzoManin/`)

1. **`Model.lean`**: `PGL_3(Q)` normal-form reduction for general-position `(1, 1, 2)` configurations in `P^2`; smooth bidegree-`(2, 1)` surface `S_d`, explicit verification that `U_d(Q) = {([x], [y]) in S_d(Q) : x_2 != 0 /\ y_0 != 0}` is the exact `Q`-point set of the complement of all 10 geometric `(-1)`-curves over `Qbar`, and exact Peyre constant definitions `alpha = 1/24`, `tauInfty d`, `tauAdic d p`, and `peyreConstant d`.
2. **`Torsor.lean`**: Pure `Z`-model `S_3`-symmetric universal torsor bijection (`s_i^2 - d u_0^2 w_i^2 = m_j m_k`, `w_j s_k + w_k s_j = m_i w_i` for `{i, j, k} = {0, 1, 2}`) working directly over `Z` without class-number-1 or unit-group hypotheses on `Q(sqrt(d))`; 3-chamber `S_3`-Weyl partition across the three `Q`-rational blow-downs `P_i = w_j w_k |m_i|`.
3. **`CuspTruncation.lean`**: Renormalized scale analysis `(B_{u_0}, B_{w_0}, B_{s_1}, B_{s_2})` and dyadic cusp truncation (`W = log B`, `T_2`), handling both imaginary (`d < 0`) and real quadratic Pell cusps (`d > 0`, `s_1 approx +-sqrt(d) u_0 w_1`) uniformly with `O_d(W^{-5/3} B (log B)^4)` error, and restricting `(w_1, w_2, |m_0|)` to the 5-vertex pyramid `Q = {2 x_i + 2 x_j - x_k <= 1}` of exact volume `vol(Q) = 1/24 = alpha(S_d)`.
4. **`LatticeSieve.lean`**: Mobius inversion removing coprimality conditions `(s_1; u_0 w_1) = (s_2; u_0 w_2) = (u_0 w_0; s_0) = 1`, large-Mobius divisor truncation (`T_1`), and 3D congruence-lattice volume approximation over `(u_0, s_1, s_2)`.
5. **`LocalDensities.lean` & `Asymptotic.lean`**: Exact birational Cremona Jacobian invariance proving each of the 3 Weyl chambers contributes `(1/3) tau_infty(S_d)`, exact `p`-adic Euler-factor matching against Heath-Brown-Loughran Lemma 2.12 (`f_M(p^j) = 2 + nu_d(p^j)` for every prime `p`, including `p = 2` and ramified/square primes `p | d`), partial summation over `(w_1, w_2, |m_0|)` on `Q`, and main theorem `manin_peyre_nonsplit_quintic_del_pezzo`.
