module

public import TruthMines.Results.FanSystemConicRigidity.ProjectiveConicRigidity
public import TruthMines.Results.FanSystemConicRigidity.FanKernelRigidity

/-!
# Sharp Geometric Rigidity of Fan's System `D_2^{(1)}(H)` and Projective Conic Rigidity

Root entry point for the `TruthMines.FanSystemConicRigidity` package.

Headline results:
- `projective_conic_rigidity` (`sumInSpan_iff_liesOnConic` in `ProjectiveConicRigidity.lean`):
  over any field `K` with `(2 : K) ≠ 0`, a 6-arc `w` in `PG(2, K)` lies on a nonzero conic if
  and only if `c_i + c_j ∈ span_K {w_i, w_j}` (`i ≠ j`) admits a nontrivial solution.
- `all_dim_cremona_linear_vanishing` (`cremona_linear_vanishing_of_sumInSpan` in
  `ProjectiveConicRigidity.lean`):
  for any `d ≥ 2`, the simplex-face sum-in-span equations force all non-simplex points' Cremona
  images `Y_m = (x_m)⁻¹` to satisfy the 3-term linear equations
  `(a_{k, 0} - a_{j, 0}) Y_0 + (a_{0, j} - a_{k, j}) Y_j - (a_{0, k} - a_{j, k}) Y_k = 0`.
- `fan_D21_sharp_conic_rigidity` (`fanKernelD21_nonzero_implies_liesOnConic` in
  `FanKernelRigidity.lean`):
  over any field `K` with `(2 : K) ≠ 0`, at `N = 6 = N_Fan - 1`, any 6-arc `v` in `PG(2, K)`
  with `ker D_2^{(1)}(v) ≠ {0}` lies on a nonzero conic.
- `fan_D21_char_three_exact_characterization` (`fanKernelD21_nonzero_iff_liesOnConic_char_three`
  in `FanKernelRigidity.lean`):
  over any field `K` of characteristic `3`, a 6-arc `v` in `PG(2, K)` has
  `ker D_2^{(1)}(v) ≠ {0}` if and only if `v` lies on a nonzero conic (with explicit Pullagurla
  witness on the moment curve in `fanKernelD21_nonzero_of_momentCurve_char_three`).
-/

@[expose] public section

namespace TruthMines.FanSystemConicRigidity

/-- Headline entry point: coordinate-free projective conic rigidity over any field `K` with
`(2 : K) ≠ 0`. -/
theorem projective_conic_rigidity {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {w : Fin 6 → Fin 3 → K} (hw : IsArc6 w) :
    HasNontrivialSumInSpan w ↔ LiesOnConic w :=
  sumInSpan_iff_liesOnConic h2 hw

/-- Headline entry point: all-dimension (`d ≥ 2`) Cremona linear vanishing law for the
higher-dimensional sum-in-span system. -/
theorem all_dim_cremona_linear_vanishing {K : Type*} [Field K] {d : ℕ}
    (a : Fin (d + 1) → Fin (d + 1) → K)
    (hdiag : ∀ i, a i i = 0)
    (hface : ∀ m, ∑ i : Fin (d + 1), a i m = 0)
    (x cr : Fin (d + 1) → K)
    (hx0 : x 0 = 1) (hxne : ∀ m, x m ≠ 0)
    (h0j : ∀ j : Fin (d + 1), j ≠ 0 →
      (∑ i ∈ (Finset.univ.erase 0).erase j, a i j) + cr j -
        x j * (∑ i ∈ (Finset.univ.erase 0).erase j, a i 0) = 0)
    (hjk : ∀ j k : Fin (d + 1), j ≠ 0 → k ≠ 0 → j ≠ k →
      x k * ((∑ i ∈ (Finset.univ.erase j).erase k, a i j) + cr j) -
        x j * ((∑ i ∈ (Finset.univ.erase j).erase k, a i k) + cr k) = 0)
    {j k : Fin (d + 1)} (hj0 : j ≠ 0) (hk0 : k ≠ 0) (hjk_ne : j ≠ k) :
    (a k 0 - a j 0) * (x 0)⁻¹ + (a 0 j - a k j) * (x j)⁻¹ -
      (a 0 k - a j k) * (x k)⁻¹ = 0 :=
  cremona_linear_vanishing_of_sumInSpan a hdiag hface x cr hx0 hxne h0j hjk hj0 hk0 hjk_ne

/-- Headline entry point: sharp geometric rigidity of Fan's system `D_2^{(1)}(H)` at
`N = 6 = N_Fan - 1` over any field `K` with `(2 : K) ≠ 0`. -/
theorem fan_D21_sharp_conic_rigidity {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {v : Fin 6 → Fin 3 → K} (hv : IsArc6 v) {x : Fin 6 → Fin 6 → K}
    (hker : InFanKernelD21 v x) (hxne : ∃ i j : Fin 6, x i j ≠ 0) :
    LiesOnConic v :=
  fanKernelD21_nonzero_implies_liesOnConic h2 hv hker hxne

/-- Headline entry point: exact characteristic-3 equivalence `ker D_2^{(1)}(v) ≠ {0} ↔ LiesOnConic v`
for any 6-arc `v` in `PG(2, K)` over any field `K` with `[CharP K 3]`. -/
theorem fan_D21_char_three_exact_characterization {K : Type*} [Field K] [CharP K 3]
    {v : Fin 6 → Fin 3 → K} (hv : IsArc6 v) :
    (∃ x : Fin 6 → Fin 6 → K, InFanKernelD21 v x ∧ ∃ i j : Fin 6, x i j ≠ 0) ↔
      LiesOnConic v :=
  fanKernelD21_nonzero_iff_liesOnConic_char_three hv

end TruthMines.FanSystemConicRigidity
