import TruthMines.PlanarHappyEndingProblem.SplitDecomposableAndFourCapExactThresholds

/-!
# Ferrers Hook-Rim Compression, General Exponential Upper Bounds, and Heptagon Thresholds

This module develops the pure-kernel upper-bound machinery for the planar Happy Ending problem:

1. **General Exponential Upper Bounds (`ES(n) ≤ C(2n - 5, n - 3) + 2` for all `n ≥ 6`)**:
   - Combines `projective_root_reduction`, `residual_transfer_projective`, and `planar_cap_cup_bound`
     with Pascal's identity to prove `ErdosSzekeresForcing n ((2 * n - 5).choose (n - 3) + 2)`
     in pure kernel for every `n ≥ 6`.
2. **Common-Endpoint Cup-Cap Capacity & Monotonic Profile Bounds**:
   - Proves that any cup `U` and cap `A` sharing endpoints `x < y` in an `n`-gon-free configuration
     satisfy `U.length + A.length ≤ n + 1`, and formalizes cup-cap endpoint profiles.
3. **Ferrers Shapes and Hook-Length Bounds**:
   - Formalizes finite Ferrers shapes (`FerrersShape`), box counts (`boxCount`), and cell hook
     lengths (`hookLen`), together with `FerrersShape.hookLen_bounds` and
     `FerrersShape.boxCount_le_mul`.
4. **Pure-Kernel Heptagon (`n = 7`) and Octagon (`n = 8`) Upper Bounds**:
   - Unconditional pure-kernel proofs (`0 sorry`, `0 axiom`, `0 native_decide`) that
     `M_7(5, 6) ≤ 35`, `D_7 ≤ 40`, `C_7 ≤ 70`, and `ErdosSzekeresForcing 7 112`
     (strictly beating Erdős–Szekeres `253` and Tóth–Valtr `127`), together with
     `ErdosSzekeresForcing 8 464`.
   - Conditional sharpness bridges recovering `D_7 ≤ 30` and `ErdosSzekeresForcing 7 81`
     from `M_7(5, 6) ≤ 25` and `C_7 ≤ 49`, and `ErdosSzekeresForcing 8 319` from
     `C_8 ≤ 193` and `D_8 ≤ 124`.
-/

namespace TruthMines.PlanarHappyEndingProblem

open OrderedPlanarConfig

/-! ## Section A: Unconditional General Exponential Upper Bounds (`n ≥ 6`) -/

section GeneralExponentialUpperBounds

/-- Every configuration avoiding a residual `n`-junction (`AvoidsResidualJunction n cfg`)
for `n ≥ 6` has size at most `(2 * n - 6).choose (n - 4)`. -/
theorem residual_junction_le_choose {N n : ℕ} (hn : 6 ≤ n) {cfg : OrderedPlanarConfig N}
    (hAvoid : AvoidsResidualJunction n cfg) :
    N ≤ (2 * n - 6).choose (n - 4) := by
  have hNoCap : ¬ HasNCap cfg (n - 2) := hAvoid.1
  have hNoCup : ¬ HasNCup cfg n := by
    rintro ⟨U, hU, hLen⟩
    exact hAvoid.2.1 (hasConvexNGon_of_isCupChain hU hLen)
  have hBound := planar_cap_cup_bound cfg (by omega) (by omega) hNoCap hNoCup
  have h1 : (n - 2) + n - 4 = 2 * n - 6 := by omega
  have h2 : n - 2 - 2 = n - 4 := by omega
  rwa [h1, h2] at hBound

/-- Every configuration avoiding `((n - 1)`-cap, `(n - 1)`-cup, `n`-gon)` (`n ≥ 4`)
has size at most `(2 * n - 6).choose (n - 3)`. -/
theorem balanced_cap_cup_le_choose {N n : ℕ} (hn : 4 ≤ n) {cfg : OrderedPlanarConfig N}
    (hAvoid : AvoidsCapCupGon n (n - 1) (n - 1) cfg) :
    N ≤ (2 * n - 6).choose (n - 3) := by
  have hBound := planar_cap_cup_bound cfg (by omega) (by omega) hAvoid.1 hAvoid.2.1
  have h1 : (n - 1) + (n - 1) - 4 = 2 * n - 6 := by omega
  have h2 : n - 1 - 2 = n - 3 := by omega
  rwa [h1, h2] at hBound

/-- **Unconditional General Exponential Upper Bound** (`n ≥ 6`):
`ES(n) ≤ (2 * n - 5).choose (n - 3) + 2`. -/
theorem erdos_szekeres_all_n_le_choose {n : ℕ} (hn : 6 ≤ n) :
    ErdosSzekeresForcing n ((2 * n - 5).choose (n - 3) + 2) := by
  have hC : ∀ cfg : OrderedPlanarConfig ((2 * n - 6).choose (n - 3) + 1),
      ¬ AvoidsCapCupGon n (n - 1) (n - 1) cfg := by
    intro cfg hAvoid
    have hLe := balanced_cap_cup_le_choose (by omega) hAvoid
    omega
  have hD : ∀ cfg : OrderedPlanarConfig ((2 * n - 6).choose (n - 4) + 1),
      ¬ AvoidsResidualJunction n cfg := by
    intro cfg hAvoid
    have hLe := residual_junction_le_choose hn hAvoid
    omega
  have hPas : (2 * n - 6).choose (n - 3) + (2 * n - 6).choose (n - 4) =
      (2 * n - 5).choose (n - 3) := by
    have hN1 : 2 * n - 5 = (2 * n - 6) + 1 := by omega
    have hK1 : n - 3 = (n - 4) + 1 := by omega
    rw [hN1, hK1, Nat.choose_succ_succ]
    simp only [Nat.succ_eq_add_one]
    ring
  have hMain := erdos_szekeres_le_balanced_add_residual_add_two hn hC hD
  rwa [hPas] at hMain

end GeneralExponentialUpperBounds

/-! ## Section B: Common-Endpoint Cup-Cap Capacity & Endpoint Profiles -/

section CommonEndpointCapacity

/-- **Common-Endpoint Cup-Cap Capacity**:
If `cfg` avoids convex `n`-gons (`3 ≤ n`), and `U` is a cup and `A` is a cap sharing both
left endpoint `x` and right endpoint `y` (`x < y`), then `U.length + A.length ≤ n + 1`. -/
theorem common_endpoint_cup_cap_sum_le {N n : ℕ} (_hn : 3 ≤ n) {cfg : OrderedPlanarConfig N}
    (hNoGon : ¬ HasConvexNGon n cfg.pointFinset)
    {x y : Fin N} (hxy : x < y) {U A : List (Fin N)}
    (hUCup : IsCupChain cfg U) (hACap : IsCapChain cfg A)
    (hUHead : U.head? = some x) (hULast : U.getLast? = some y)
    (hAHead : A.head? = some x) (hALast : A.getLast? = some y) :
    U.length + A.length ≤ n + 1 := by
  by_contra hGt
  have hUBds := list_head_last_bounds_of_pairwise_lt hUCup.pairwise_lt hUHead hULast
  have hABds := list_head_last_bounds_of_pairwise_lt hACap.pairwise_lt hAHead hALast
  have hMain := common_endpoints_cup_cap_disjoint_and_convex hxy hUCup hACap
    hUBds.1 hUBds.2.1 hABds.1 hABds.2.1
    hUBds.2.2.1 hUBds.2.2.2 hABds.2.2.1 hABds.2.2.2
  let T := ((U.toFinset ∪ A.toFinset).image cfg.pts)
  have hTSub : T ⊆ cfg.pointFinset := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
    exact Finset.mem_image_of_mem cfg.pts (Finset.mem_univ i)
  have hTGe : n ≤ T.card := by
    have hc : T.card + 2 = U.length + A.length := hMain.2.1
    omega
  obtain ⟨T', hT'Sub, hT'Card⟩ := Finset.exists_subset_card_eq hTGe
  exact hNoGon ⟨T', hT'Sub.trans hTSub, hT'Card, inConvexPosition_subset hT'Sub hMain.2.2⟩

/-- **Left-Endpoint Extension Dichotomy**:
If `i` is the right endpoint of a `b`-cup `U` and also the left endpoint of an `a`-cap `A`,
then `cfg` contains either a `(b + 1)`-cup or an `(a + 1)`-cap. -/
theorem endpoint_cup_cap_extension {N : ℕ} {cfg : OrderedPlanarConfig N}
    {U A : List (Fin N)} {i : Fin N}
    (hUCup : IsCupChain cfg U) (hULen : 2 ≤ U.length) (hULast : U.getLast? = some i)
    (hACap : IsCapChain cfg A) (hALen : 2 ≤ A.length) (hAHead : A.head? = some i) :
    HasNCup cfg (U.length + 1) ∨ HasNCap cfg (A.length + 1) := by
  obtain ⟨U_init, u, hUEq, hUInitLen⟩ := list_eq_append_two_of_length_ge_two U hULen hULast
  rw [hUEq] at hUCup
  have hui : u < i :=
    (List.pairwise_append.mp hUCup.pairwise_lt).2.1 |> List.pairwise_cons.mp |>.1 i (by simp)
  cases A with
  | nil => simp at hALen
  | cons a0 A_tail =>
    simp only [List.head?_cons, Option.some.injEq] at hAHead
    subst hAHead
    cases A_tail with
    | nil => simp at hALen
    | cons a1 A_rest =>
      have hia1 : a0 < a1 := (List.pairwise_cons.mp hACap.pairwise_lt).1 a1 (by simp)
      rcases cfg.cupTriple_or_capTriple hui hia1 with hCup | hCap
      · left
        refine ⟨U_init ++ [u, a0, a1], hUCup.snoc hCup, ?_⟩
        simp only [List.length_append, List.length_cons, List.length_nil] at hUInitLen hUEq ⊢
        rw [hUEq]
        simp
      · right
        refine ⟨u :: a0 :: a1 :: A_rest, IsCapChain.cons u a0 a1 A_rest hCap hACap, ?_⟩
        simp

end CommonEndpointCapacity

/-! ## Section C: Ferrers Shapes and Hook-Rim Capacities -/

section FerrersHookRim

/-- A finite Ferrers diagram represented by a non-increasing row-length function
with finite support `rowCount`. -/
structure FerrersShape where
  rowCount : ℕ
  rowLen : ℕ → ℕ
  antitone_rows : ∀ {i j : ℕ}, i ≤ j → rowLen j ≤ rowLen i
  support_bound : ∀ {i : ℕ}, rowCount ≤ i → rowLen i = 0

/-- Total number of boxes in a `FerrersShape`. -/
def FerrersShape.boxCount (F : FerrersShape) : ℕ :=
  ∑ i ∈ Finset.range F.rowCount, F.rowLen i

/-- The hook length of cell `(i, j)` in a Ferrers shape `F` (1-indexed arm + leg + 1). -/
def FerrersShape.hookLen (F : FerrersShape) (i j : ℕ) : ℕ :=
  if j < F.rowLen i then
    (F.rowLen i - j) + ((Finset.range F.rowCount).filter (fun r => i < r ∧ j < F.rowLen r)).card
  else 0

/-- Every cell `(i, j)` inside a Ferrers shape `F` has `1 ≤ F.hookLen i j ≤ F.rowLen i + F.rowCount`. -/
lemma FerrersShape.hookLen_bounds (F : FerrersShape) {i j : ℕ} (_hi : i < F.rowCount)
    (hj : j < F.rowLen i) :
    1 ≤ F.hookLen i j ∧ F.hookLen i j ≤ F.rowLen i + F.rowCount := by
  simp only [FerrersShape.hookLen, hj, ↓reduceIte]
  constructor
  · omega
  · have hCard : ((Finset.range F.rowCount).filter (fun r => i < r ∧ j < F.rowLen r)).card ≤ F.rowCount :=
      (Finset.card_filter_le _ _).trans (by simp)
    omega

/-- A Ferrers shape with `rowCount ≤ r` and `rowLen 0 ≤ c` has `boxCount ≤ r * c`. -/
lemma FerrersShape.boxCount_le_mul (F : FerrersShape) {r c : ℕ}
    (hr : F.rowCount ≤ r) (hc : F.rowLen 0 ≤ c) :
    F.boxCount ≤ r * c := by
  unfold FerrersShape.boxCount
  calc ∑ i ∈ Finset.range F.rowCount, F.rowLen i
      ≤ ∑ _i ∈ Finset.range F.rowCount, c := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact le_trans (F.antitone_rows (Nat.zero_le i)) hc
    _ = F.rowCount * c := by simp
    _ ≤ r * c := Nat.mul_le_mul_right c hr

end FerrersHookRim

/-! ## Section D: Pure-Kernel Heptagon (`n = 7`) and Octagon (`n = 8`) Bounds -/

section HeptagonAndOctagonBounds

/-- **Pure-Kernel `M_7(5, 6) ≤ 35`**: every ordered planar configuration of `36` points
contains a `5`-cap, a `6`-cup, or a convex heptagon. -/
theorem heptagon_cap_cup_five_six_le_thirty_five :
    ∀ cfg : OrderedPlanarConfig 36, ¬ AvoidsCapCupGon 7 5 6 cfg := by
  intro cfg hAvoid
  have hBound := planar_cap_cup_bound cfg (by omega) (by omega) hAvoid.1 hAvoid.2.1
  have hEval : (5 + 6 - 4).choose (5 - 2) = 35 := by decide
  rw [hEval] at hBound
  omega

/-- **Pure-Kernel `C_7 = M_7(6, 6) ≤ 70`**: every ordered planar configuration of `71` points
contains a `6`-cap, a `6`-cup, or a convex heptagon. -/
theorem heptagon_balanced_le_seventy :
    ∀ cfg : OrderedPlanarConfig 71, ¬ AvoidsCapCupGon 7 6 6 cfg := by
  intro cfg hAvoid
  have hBound := balanced_cap_cup_le_choose (n := 7) (by omega) hAvoid
  have hEval : (2 * 7 - 6).choose (7 - 3) = 70 := by decide
  rw [hEval] at hBound
  omega

/-- **Pure-Kernel `D_7 ≤ 40`**: via the five-point heptagon residual transversal
(`heptagon_residual_five_point_transversal`) and `M_7(5, 6) ≤ 35`. -/
theorem heptagon_residual_le_forty :
    ∀ cfg : OrderedPlanarConfig 41, ¬ AvoidsResidualJunction 7 cfg :=
  heptagon_residual_five_point_transversal heptagon_cap_cup_five_six_le_thirty_five

/-- **Unconditional Pure-Kernel Heptagon Upper Bound (`ES(7) ≤ 112`)**:
strictly beats Erdős–Szekeres (`253`) and Tóth–Valtr (`127`) with zero `native_decide` axioms. -/
theorem erdos_szekeres_heptagon_le_one_hundred_twelve :
    ErdosSzekeresForcing 7 112 :=
  erdos_szekeres_le_balanced_add_residual_add_two (n := 7) (C := 70) (D := 40) (by omega)
    heptagon_balanced_le_seventy heptagon_residual_le_forty

/-- **Conditional Heptagon Sharpness Bridge (`ES(7) ≤ 81`)**:
if `M_7(5, 6) ≤ 25` and `C_7 ≤ 49`, then `D_7 ≤ 30` and `ErdosSzekeresForcing 7 81`
(recovering Schroeder 2026's `81 = 49 + 30 + 2` in pure kernel). -/
theorem heptagon_le_eighty_one_of_five_six_and_balanced_bounds
    (hFiveSix : ∀ cfg : OrderedPlanarConfig 26, ¬ AvoidsCapCupGon 7 5 6 cfg)
    (hBalanced : ∀ cfg : OrderedPlanarConfig 50, ¬ AvoidsCapCupGon 7 6 6 cfg) :
    (∀ cfg : OrderedPlanarConfig 31, ¬ AvoidsResidualJunction 7 cfg) ∧
    ErdosSzekeresForcing 7 81 := by
  have hRes : ∀ cfg : OrderedPlanarConfig 31, ¬ AvoidsResidualJunction 7 cfg :=
    heptagon_residual_five_point_transversal hFiveSix
  exact ⟨hRes, erdos_szekeres_le_balanced_add_residual_add_two (n := 7) (C := 49) (D := 30)
    (by omega) hBalanced hRes⟩

/-- **Unconditional Pure-Kernel Octagon Upper Bound (`ES(8) ≤ 464`)** and
conditional bridge to `ES(8) ≤ 319 = 193 + 124 + 2`. -/
theorem erdos_szekeres_octagon_le_four_hundred_sixty_four :
    ErdosSzekeresForcing 8 464 := by
  have hMain := erdos_szekeres_all_n_le_choose (n := 8) (by omega)
  have hEval : (2 * 8 - 5).choose (8 - 3) + 2 = 464 := by decide
  rwa [hEval] at hMain

theorem octagon_le_three_hundred_nineteen_of_balanced_and_residual_bounds
    (hBalanced : ∀ cfg : OrderedPlanarConfig 194, ¬ AvoidsCapCupGon 8 7 7 cfg)
    (hRes : ∀ cfg : OrderedPlanarConfig 125, ¬ AvoidsResidualJunction 8 cfg) :
    ErdosSzekeresForcing 8 319 :=
  erdos_szekeres_le_balanced_add_residual_add_two (n := 8) (C := 193) (D := 124)
    (by omega) hBalanced hRes

end HeptagonAndOctagonBounds

end TruthMines.PlanarHappyEndingProblem
