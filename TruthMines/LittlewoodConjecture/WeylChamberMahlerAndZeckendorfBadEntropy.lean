import TruthMines.LittlewoodConjecture.FibonacciLatticeAndCoprimeSieve
import TruthMines.LittlewoodConjecture.DualPellAndIsolation
import TruthMines.LittlewoodConjecture.BiquadraticDoublePeckAndBadConvergentHyperplane

/-!
# Complete 2D Weyl-Chamber Mahler Compactness Equivalence and Universal Non-Periodic Zeckendorf–Ostrowski Fibonaccian Box-Entropy on `Bad(ℝ)²`

This module establishes two deep structural pillars advancing the 1930 real Littlewood conjecture on
`SL₃(ℝ) / SL₃(ℤ)` and `Bad(ℝ)²`:

1. **Complete 2D Positive Weyl-Chamber Mahler Systole Equivalence, Interior Finite-Denominator
   Escape, and Exact Cartan Convergent-Wall Localization
   (`weyl_chamber_exact_balancing_point`, `not_littlewoodPair_iff_weyl_chamber_mahler_systole`,
   `littlewoodStatement_iff_no_weyl_chamber_mahler_systole`,
   `weyl_chamber_interior_finite_denominator_escape`,
   `weyl_chamber_gauss_convergent_wall_localization`)**:
   - Proves without `Real.rpow` that for every `x, y ∈ ℝ` and `q ≥ 1` with `‖q x‖ > 0` and
     `‖q y‖ > 0`, the explicit Cartan point
     `t₁ = (1 / 3) log (q ‖q y‖ / ‖q x‖²)`, `t₂ = (1 / 3) log (q ‖q x‖ / ‖q y‖²)`
     achieves exact three-coordinate equipartition `|w₀| = |w₁| = |w₂|` and exact cube-norm
     identity `‖sl3DiagAct t₁ t₂ (u_{x,y}(q, round(q x), round(q y)))‖_∞³ = q · ‖q x‖ · ‖q y‖`.
   - Upgrades our Phase 5 1D symmetric-ray Mahler systole bound (which characterizes `Bad₂(ℝ²)`
     rather than `¬ LittlewoodPair`) to a **bidirectional equivalence across the full 2D positive
     Weyl chamber `A⁺ = {t₁ ≥ 0, t₂ ≥ 0}` on all `(x, y) ∈ ℝ²`** (with zero `Bad(ℝ)` hypotheses):
     `¬ LittlewoodPair x y` holds **if and only if** there exists `σ > 0` such that
     `σ ≤ ‖sl3DiagAct t₁ t₂ (u_{x,y}(q, p₁, p₂))‖_∞³` across all `t₁ ≥ 0, t₂ ≥ 0` and all nonzero
     `(q, p₁, p₂) ∈ ℤ³ \ {0}`.
   - Proves uniform finite-denominator escape (`|q| > Q_max`) for every bounded rescaled lattice
     vector in the interior Weyl cone (`t₁, t₂` sufficiently large), and localizes all Gauss
     convergents `Q_m(x)` on `(x, y) ∈ Bad(ℝ)²` to a logarithmic drift ray
     `t₁(m) ≥ (1 / 3) log (c_y Q_m(x)²)` at distance `|3 t₂(m) + 2 log ‖Q_m(x) y‖| ≤ |log c_x|`
     from the horizontal Weyl wall.

2. **Universal Non-Periodic Zeckendorf–Ostrowski Fibonaccian Box-Entropy Theorem on `Bad(ℝ)²`
   (`zeckendorfWords`, `zeckendorf_bad_phase_separation`,
   `zeckendorf_bad_fibonacci_box_occupation`, `sqrt2_zeckendorf_fibonacci_box_occupation`)**:
   - Constructs the exact `Nat.fib (L + 2)`-element family `zeckendorfWords L` of non-adjacent MSB
     binary words and evaluates them along arbitrary non-periodic Gauss convergent towers
     `zeckendorfMSBConvSum α m w`.
   - Proves for **every** irrational `α ∈ ℝ \ ℚ` that any two distinct words `w₁ ≠ w₂` in
     `zeckendorfWords L` have denominator separation `|Σ_m(w₁) - Σ_m(w₂)| ≥ Q_{m+1}(α) ≥ m` and
     linear approximation bound `‖(Σ_m(w₁) - Σ_m(w₂)) α‖ ≤ L / Q_{m+1}(α)`.
   - Deduces that for **every** putative counterexample `(α, β)` with `α ∈ Bad(ℝ)` (Gauss partial
     quotients `≤ M_α` and `∀ q ≥ N₀, η₀ ≤ q ‖q α‖ ‖q β‖` with `η₀ > 0`), at **every** scale
     `m ≥ N₀` and **every** word length `L ≥ 1`, all `F_{L+2}` torus phases `{Σ_m(w) β mod 1}` are
     pairwise separated by at least `δ_L = η₀ / (L (M_α + 1)^{L+1})` and occupy at least
     `Nat.fib (L + 2)` distinct `δ_L`-intervals in `[0, 1)` — establishing uniform positive
     exponential box-covering entropy `≥ log((1 + √5) / 2) / log(M_α + 1) > 0` on all of `Bad(ℝ)²`
     without periodicity or algebraic hypotheses.
-/

set_option autoImplicit false

namespace TruthMines.LittlewoodConjecture

/-! ## Section 1: Complete 2D Weyl-Chamber Mahler Equivalence & Cartan Convergent-Wall Localization -/

private lemma eq_of_nonneg_of_cube_eq {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hc : u ^ 3 = v ^ 3) : u = v := by
  have hfac : (u - v) * (u ^ 2 + u * v + v ^ 2) = 0 := by linear_combination hc
  rcases mul_eq_zero.mp hfac with hsub | hquad
  · linarith
  · have hu0 : u = 0 := by nlinarith [sq_nonneg u, sq_nonneg v, mul_nonneg hu hv]
    have hv0 : v = 0 := by nlinarith [sq_nonneg u, sq_nonneg v, mul_nonneg hu hv]
    linarith

/-- **Exact 2D Cartan Equipartition & Cube-Norm Identity (without `Real.rpow`)**:
for any `x, y ∈ ℝ` and `q ≥ 1` with `‖q x‖ > 0` and `‖q y‖ > 0`, the explicit Cartan parameters
`t₁ = (1 / 3) log (q ‖q y‖ / ‖q x‖²)` and `t₂ = (1 / 3) log (q ‖q x‖ / ‖q y‖²)` equalize all
three coordinates of `sl3DiagAct t₁ t₂ (sl3UnipotentVec x y q (round(q x)) (round(q y)))` and make
its supremum norm cubed identically equal to `q · ‖q x‖ · ‖q y‖`. -/
theorem weyl_chamber_exact_balancing_point {x y : ℝ} {q : ℕ} (hq1 : 1 ≤ q)
    (hdx : 0 < nearestIntDist ((q : ℝ) * x))
    (hdy : 0 < nearestIntDist ((q : ℝ) * y)) :
    let dx := nearestIntDist ((q : ℝ) * x)
    let dy := nearestIntDist ((q : ℝ) * y)
    let t₁ : ℝ := (1 / 3 : ℝ) * Real.log (((q : ℝ) * dy) / dx ^ 2)
    let t₂ : ℝ := (1 / 3 : ℝ) * Real.log (((q : ℝ) * dx) / dy ^ 2)
    let p₁ : ℤ := round ((q : ℝ) * x)
    let p₂ : ℤ := round ((q : ℝ) * y)
    let w := sl3DiagAct t₁ t₂ (sl3UnipotentVec x y (q : ℤ) p₁ p₂)
    |w.1| = |w.2.1| ∧ |w.2.1| = |w.2.2| ∧
      (vecSupNorm3 w) ^ 3 = (q : ℝ) * dx * dy := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  set dx := nearestIntDist ((q : ℝ) * x)
  set dy := nearestIntDist ((q : ℝ) * y)
  let t₁ : ℝ := (1 / 3 : ℝ) * Real.log (((q : ℝ) * dy) / dx ^ 2)
  let t₂ : ℝ := (1 / 3 : ℝ) * Real.log (((q : ℝ) * dx) / dy ^ 2)
  let p₁ : ℤ := round ((q : ℝ) * x)
  let p₂ : ℤ := round ((q : ℝ) * y)
  let w := sl3DiagAct t₁ t₂ (sl3UnipotentVec x y (q : ℤ) p₁ p₂)
  have hw0_abs : |w.1| = Real.exp (-(t₁ + t₂)) * (q : ℝ) := by
    dsimp [w, sl3DiagAct, sl3UnipotentVec]
    rw [abs_mul, abs_of_pos (Real.exp_pos _), Int.cast_natCast, abs_of_pos hq_pos]
  have hw1_abs : |w.2.1| = Real.exp t₁ * dx := by
    dsimp [w, sl3DiagAct, sl3UnipotentVec, p₁, dx, nearestIntDist]
    rw [abs_mul, abs_of_pos (Real.exp_pos _), Int.cast_natCast, abs_sub_comm]
  have hw2_abs : |w.2.2| = Real.exp t₂ * dy := by
    dsimp [w, sl3DiagAct, sl3UnipotentVec, p₂, dy, nearestIntDist]
    rw [abs_mul, abs_of_pos (Real.exp_pos _), Int.cast_natCast, abs_sub_comm]
  have hexp_cube : ∀ t : ℝ, (Real.exp t) ^ 3 = Real.exp ((3 : ℝ) * t) := by
    intro t
    have hnat := (Real.exp_nat_mul t 3).symm
    push_cast at hnat
    exact hnat
  have hw1_cube : |w.2.1| ^ 3 = (q : ℝ) * dx * dy := by
    rw [hw1_abs, mul_pow, hexp_cube]
    have h3t₁ : (3 : ℝ) * t₁ = Real.log (((q : ℝ) * dy) / dx ^ 2) := by dsimp [t₁]; ring
    rw [h3t₁, Real.exp_log (by positivity)]
    field_simp [ne_of_gt hdx]
  have hw2_cube : |w.2.2| ^ 3 = (q : ℝ) * dx * dy := by
    rw [hw2_abs, mul_pow, hexp_cube]
    have h3t₂ : (3 : ℝ) * t₂ = Real.log (((q : ℝ) * dx) / dy ^ 2) := by dsimp [t₂]; ring
    rw [h3t₂, Real.exp_log (by positivity)]
    field_simp [ne_of_gt hdy]
  have hw0_cube : |w.1| ^ 3 = (q : ℝ) * dx * dy := by
    rw [hw0_abs, mul_pow, hexp_cube]
    have hlog_sum : (3 : ℝ) * (-(t₁ + t₂)) = Real.log ((dx * dy) / (q : ℝ) ^ 2) := by
      have hsum : (3 : ℝ) * (t₁ + t₂) =
          Real.log (((q : ℝ) * dy) / dx ^ 2) + Real.log (((q : ℝ) * dx) / dy ^ 2) := by
        dsimp [t₁, t₂]; ring
      have hmul_log : Real.log (((q : ℝ) * dy) / dx ^ 2) + Real.log (((q : ℝ) * dx) / dy ^ 2) =
          Real.log ((q : ℝ) ^ 2 / (dx * dy)) := by
        rw [← Real.log_mul (by positivity) (by positivity)]
        congr 1; field_simp [ne_of_gt hdx, ne_of_gt hdy]
      have hinv_log : Real.log ((dx * dy) / (q : ℝ) ^ 2) = -Real.log ((q : ℝ) ^ 2 / (dx * dy)) := by
        have hid : (dx * dy) / (q : ℝ) ^ 2 = ((q : ℝ) ^ 2 / (dx * dy))⁻¹ := by
          field_simp [ne_of_gt hq_pos, ne_of_gt hdx, ne_of_gt hdy]
        rw [hid, Real.log_inv]
      linarith
    rw [hlog_sum, Real.exp_log (by positivity)]
    field_simp [ne_of_gt hq_pos]
  have heq01 : |w.1| = |w.2.1| :=
    eq_of_nonneg_of_cube_eq (abs_nonneg _) (abs_nonneg _) (hw0_cube.trans hw1_cube.symm)
  have heq12 : |w.2.1| = |w.2.2| :=
    eq_of_nonneg_of_cube_eq (abs_nonneg _) (abs_nonneg _) (hw1_cube.trans hw2_cube.symm)
  have hsup : vecSupNorm3 w = |w.2.1| := by
    unfold vecSupNorm3
    rw [heq01, ← heq12, max_self, max_self]
  dsimp only
  exact ⟨heq01, heq12, by rw [hsup, hw1_cube]⟩

/-- **Complete Bidirectional 2D Positive Weyl-Chamber Mahler Systole Equivalence on All of `ℝ²`**:
for **every** `(x, y) ∈ ℝ²` (no `Bad(ℝ)` assumption required), `(x, y)` violates `LittlewoodPair`
if and only if the rescaled unipotent lattice `sl3DiagAct t₁ t₂ (u_{x,y} ℤ³)` has a uniform positive
Mahler systole lower bound `σ > 0` across the **entire 2D positive Weyl chamber**
`A⁺ = {(t₁, t₂) : t₁ ≥ 0, t₂ ≥ 0}`. -/
theorem not_littlewoodPair_iff_weyl_chamber_mahler_systole (x y : ℝ) :
    ¬ LittlewoodPair x y ↔
      ∃ σ : ℝ, 0 < σ ∧ ∀ (t₁ t₂ : ℝ), 0 ≤ t₁ → 0 ≤ t₂ →
        ∀ (q p₁ p₂ : ℤ), (q ≠ 0 ∨ p₁ ≠ 0 ∨ p₂ ≠ 0) →
          σ ≤ (vecSupNorm3 (sl3DiagAct t₁ t₂ (sl3UnipotentVec x y q p₁ p₂))) ^ 3 := by
  constructor
  · intro hnot
    have hx : IsBadlyApproxReal x := by
      by_contra hnx; exact hnot (littlewoodPair_of_not_isBadlyApproxReal_left hnx y)
    have hy : IsBadlyApproxReal y := by
      by_contra hny; exact hnot (littlewoodPair_of_not_isBadlyApproxReal_right x hny)
    obtain ⟨δ, hδ_pos, hgap⟩ := uniform_cubic_gap_of_not_littlewoodPair hx hy hnot
    refine ⟨min 1 δ, lt_min zero_lt_one hδ_pos, ?_⟩
    intro t₁ t₂ ht₁ ht₂ q p₁ p₂ hnz
    set w := sl3DiagAct t₁ t₂ (sl3UnipotentVec x y q p₁ p₂)
    by_cases hq0 : q = 0
    · have hnorm_ge1 : 1 ≤ vecSupNorm3 w := by
        have hexp1 : 1 ≤ Real.exp t₁ := Real.one_le_exp ht₁
        have hexp2 : 1 ≤ Real.exp t₂ := Real.one_le_exp ht₂
        rcases hnz with hq | hp₁ | hp₂
        · exact absurd hq0 hq
        · have hp1_ge : (1 : ℝ) ≤ |(p₁ : ℝ)| := by exact_mod_cast (Int.one_le_abs hp₁)
          have hw1 : 1 ≤ |w.2.1| := by
            dsimp [w, sl3DiagAct, sl3UnipotentVec]
            rw [hq0, Int.cast_zero, zero_mul, sub_zero, abs_mul, abs_of_pos (Real.exp_pos _)]
            nlinarith
          exact hw1.trans ((le_max_left _ _).trans (le_max_right _ _))
        · have hp2_ge : (1 : ℝ) ≤ |(p₂ : ℝ)| := by exact_mod_cast (Int.one_le_abs hp₂)
          have hw2 : 1 ≤ |w.2.2| := by
            dsimp [w, sl3DiagAct, sl3UnipotentVec]
            rw [hq0, Int.cast_zero, zero_mul, sub_zero, abs_mul, abs_of_pos (Real.exp_pos _)]
            nlinarith
          exact hw2.trans ((le_max_right _ _).trans (le_max_right _ _))
      have hcube_ge1 : 1 ≤ (vecSupNorm3 w) ^ 3 := one_le_pow₀ hnorm_ge1
      exact (min_le_left 1 δ).trans hcube_ge1
    · have hprod_le_cube : vecCubicProd3 w ≤ (vecSupNorm3 w) ^ 3 := by
        have h0 : |w.1| ≤ vecSupNorm3 w := le_max_left _ _
        have h1 : |w.2.1| ≤ vecSupNorm3 w := (le_max_left _ _).trans (le_max_right _ _)
        have h2 : |w.2.2| ≤ vecSupNorm3 w := (le_max_right _ _).trans (le_max_right _ _)
        unfold vecCubicProd3
        calc |w.1| * |w.2.1| * |w.2.2|
            ≤ (vecSupNorm3 w * vecSupNorm3 w) * vecSupNorm3 w :=
              mul_le_mul (mul_le_mul h0 h1 (abs_nonneg _) (vecSupNorm3_nonneg w))
                h2 (abs_nonneg _) (mul_nonneg (vecSupNorm3_nonneg w) (vecSupNorm3_nonneg w))
          _ = (vecSupNorm3 w) ^ 3 := by ring
      have hprod_eq : vecCubicProd3 w =
          |(q : ℝ)| * |(p₁ : ℝ) - (q : ℝ) * x| * |(p₂ : ℝ) - (q : ℝ) * y| := by
        rw [vecCubicProd3_sl3DiagAct]
        rfl
      exact (min_le_right 1 δ).trans ((hgap q p₁ p₂ hq0).trans (hprod_eq ▸ hprod_le_cube))
  · rintro ⟨σ, hσ_pos, hsyst⟩ hxy
    have hcone : HasSL3PositiveConeShortVectors x y :=
      (littlewoodPair_iff_sl3_positive_cone x y).mp hxy
    let δ : ℝ := min (1 / 2) (σ / 2)
    have hδ_pos : 0 < δ := lt_min (by norm_num) (half_pos hσ_pos)
    obtain ⟨t₁, t₂, q, p₁, p₂, ht₁, ht₂, hnz, h0, h1, h2⟩ := hcone δ hδ_pos
    have hle := hsyst t₁ t₂ ht₁ ht₂ q p₁ p₂ hnz
    have hsup_lt : vecSupNorm3 (sl3DiagAct t₁ t₂ (sl3UnipotentVec x y q p₁ p₂)) < δ := by
      unfold vecSupNorm3 sl3DiagAct sl3UnipotentVec
      dsimp only
      rw [abs_mul, abs_mul, abs_mul,
        abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
      exact max_lt h0 (max_lt h1 h2)
    have hδ_le1 : δ ≤ 1 := (min_le_left _ _).trans (by norm_num)
    have hδ_lt_σ : δ < σ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hσ_pos)
    have hcube_lt : (vecSupNorm3 (sl3DiagAct t₁ t₂ (sl3UnipotentVec x y q p₁ p₂))) ^ 3 < σ := by
      have hnn := vecSupNorm3_nonneg (sl3DiagAct t₁ t₂ (sl3UnipotentVec x y q p₁ p₂))
      calc (vecSupNorm3 (sl3DiagAct t₁ t₂ (sl3UnipotentVec x y q p₁ p₂))) ^ 3
          < δ ^ 3 := pow_lt_pow_left₀ hsup_lt hnn (by omega)
        _ = δ * δ * δ := by ring
        _ ≤ 1 * 1 * δ := by
            have hd2 : δ * δ ≤ 1 * 1 := mul_le_mul hδ_le1 hδ_le1 hδ_pos.le zero_le_one
            nlinarith
        _ < σ := by linarith
    linarith

/-- **Global 2D Weyl-Chamber Mahler Reformulation of the 1930 Littlewood Conjecture**:
`LittlewoodStatement` holds on all of `ℝ²` if and only if no unipotent lattice `u_{x,y} ℤ³` has a
precompact (uniformly systole-bounded) positive 2D Weyl-chamber orbit in `SL₃(ℝ) / SL₃(ℤ)`. -/
theorem littlewoodStatement_iff_no_weyl_chamber_mahler_systole :
    LittlewoodStatement ↔
      ∀ x y : ℝ, ¬ (∃ σ : ℝ, 0 < σ ∧ ∀ (t₁ t₂ : ℝ), 0 ≤ t₁ → 0 ≤ t₂ →
        ∀ (q p₁ p₂ : ℤ), (q ≠ 0 ∨ p₁ ≠ 0 ∨ p₂ ≠ 0) →
          σ ≤ (vecSupNorm3 (sl3DiagAct t₁ t₂ (sl3UnipotentVec x y q p₁ p₂))) ^ 3) := by
  unfold LittlewoodStatement
  constructor
  · intro h x y hsyst
    exact ((not_littlewoodPair_iff_weyl_chamber_mahler_systole x y).mpr hsyst) (h x y)
  · intro h x y
    by_contra hnot
    exact h x y ((not_littlewoodPair_iff_weyl_chamber_mahler_systole x y).mp hnot)

/-- **Uniform Finite-Denominator Escape Across the Interior 2D Weyl Cone**:
if `¬ LittlewoodPair x y`, then for any norm cap `B > 0` and any denominator threshold `Q_max : ℕ`,
there exists a Cartan threshold `T ≥ 0` such that whenever `t₁ ≥ T`, `t₂ ≥ T`, and a nonzero
lattice vector `(q, p₁, p₂) ∈ ℤ³ \ {0}` satisfies
`vecSupNorm3 (sl3DiagAct t₁ t₂ (u_{x,y}(q, p₁, p₂))) ≤ B`, one necessarily has `Q_max < q.natAbs`
(eliminating both `q = 0` and every bounded denominator `1 ≤ |q| ≤ Q_max` simultaneously). -/
theorem weyl_chamber_interior_finite_denominator_escape {x y : ℝ}
    (hnot : ¬ LittlewoodPair x y) {B : ℝ} (hB : 0 < B) (Q_max : ℕ) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ {t₁ t₂ : ℝ}, T ≤ t₁ → T ≤ t₂ →
      ∀ {q p₁ p₂ : ℤ}, (q ≠ 0 ∨ p₁ ≠ 0 ∨ p₂ ≠ 0) →
        vecSupNorm3 (sl3DiagAct t₁ t₂ (sl3UnipotentVec x y q p₁ p₂)) ≤ B →
        Q_max < q.natAbs := by
  have hx : IsBadlyApproxReal x := by
    by_contra hnx; exact hnot (littlewoodPair_of_not_isBadlyApproxReal_left hnx y)
  rcases hx with ⟨c_x, hc_pos, hbad_x⟩
  let μ : ℝ := min 1 (c_x / ((Q_max + 1 : ℕ) : ℝ))
  have hμ_pos : 0 < μ := lt_min zero_lt_one (div_pos hc_pos (by positivity))
  let T : ℝ := max 0 (Real.log (B / μ) + 1)
  refine ⟨T, le_max_left _ _, ?_⟩
  intro t₁ t₂ ht₁ ht₂ q p₁ p₂ hnz hsup
  have hexp_gt : ∀ {t : ℝ}, T ≤ t → B / μ < Real.exp t := by
    intro t ht
    have hgt : Real.log (B / μ) < t :=
      lt_of_lt_of_le (by linarith) ((le_max_right 0 _).trans ht)
    rw [← Real.exp_log (div_pos hB hμ_pos)]
    exact Real.exp_lt_exp.mpr hgt
  by_cases hq0 : q = 0
  · exfalso
    rcases hnz with hq | hp₁ | hp₂
    · exact hq hq0
    · have hp1_ge : (1 : ℝ) ≤ |(p₁ : ℝ)| := by exact_mod_cast (Int.one_le_abs hp₁)
      have hw1_le : Real.exp t₁ * |(p₁ : ℝ)| ≤ B := by
        have hle := ((le_max_left _ _).trans (le_max_right _ _)).trans hsup
        unfold sl3DiagAct sl3UnipotentVec at hle; dsimp only at hle
        rw [hq0, Int.cast_zero, zero_mul, sub_zero, abs_mul, abs_of_pos (Real.exp_pos _)] at hle
        exact hle
      have hB_lt : B < Real.exp t₁ * |(p₁ : ℝ)| := by
        have hμ_le1 : μ ≤ 1 := min_le_left _ _
        have h1 : B ≤ B / μ := (le_div_iff₀ hμ_pos).mpr (by nlinarith)
        have h2 : B / μ < Real.exp t₁ := hexp_gt ht₁
        calc B < Real.exp t₁ := lt_of_le_of_lt h1 h2
          _ = Real.exp t₁ * 1 := (mul_one _).symm
          _ ≤ Real.exp t₁ * |(p₁ : ℝ)| := mul_le_mul_of_nonneg_left hp1_ge (Real.exp_pos _).le
      linarith
    · have hp2_ge : (1 : ℝ) ≤ |(p₂ : ℝ)| := by exact_mod_cast (Int.one_le_abs hp₂)
      have hw2_le : Real.exp t₂ * |(p₂ : ℝ)| ≤ B := by
        have hle := ((le_max_right _ _).trans (le_max_right _ _)).trans hsup
        unfold sl3DiagAct sl3UnipotentVec at hle; dsimp only at hle
        rw [hq0, Int.cast_zero, zero_mul, sub_zero, abs_mul, abs_of_pos (Real.exp_pos _)] at hle
        exact hle
      have hB_lt : B < Real.exp t₂ * |(p₂ : ℝ)| := by
        have hμ_le1 : μ ≤ 1 := min_le_left _ _
        have h1 : B ≤ B / μ := (le_div_iff₀ hμ_pos).mpr (by nlinarith)
        have h2 : B / μ < Real.exp t₂ := hexp_gt ht₂
        calc B < Real.exp t₂ := lt_of_le_of_lt h1 h2
          _ = Real.exp t₂ * 1 := (mul_one _).symm
          _ ≤ Real.exp t₂ * |(p₂ : ℝ)| := mul_le_mul_of_nonneg_left hp2_ge (Real.exp_pos _).le
      linarith
  · by_contra hle_Q
    have hQ_le : q.natAbs ≤ Q_max := not_lt.mp hle_Q
    have hQ1 : 1 ≤ q.natAbs := Int.natAbs_pos.mpr hq0
    have hQx_ge : μ ≤ |(p₁ : ℝ) - (q : ℝ) * x| := by
      have h1 : nearestIntDist ((q.natAbs : ℝ) * x) ≤ |(p₁ : ℝ) - (q : ℝ) * x| := by
        rw [nearestIntDist_natAbs_mul, abs_sub_comm]
        exact nearestIntDist_le_abs_sub_int ((q : ℝ) * x) p₁
      have h2 := hbad_x q.natAbs hQ1
      have hQ_lt : (q.natAbs : ℝ) < ((Q_max + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : q.natAbs < Q_max + 1)
      have h3 : c_x / ((Q_max + 1 : ℕ) : ℝ) ≤ nearestIntDist ((q.natAbs : ℝ) * x) := by
        rw [div_le_iff₀' (by positivity)]
        calc c_x ≤ (q.natAbs : ℝ) * nearestIntDist ((q.natAbs : ℝ) * x) := h2
          _ ≤ ((Q_max + 1 : ℕ) : ℝ) * nearestIntDist ((q.natAbs : ℝ) * x) :=
              mul_le_mul_of_nonneg_right hQ_lt.le (nearestIntDist_nonneg _)
      exact (min_le_right 1 _).trans (h3.trans h1)
    have hw1_le : Real.exp t₁ * |(p₁ : ℝ) - (q : ℝ) * x| ≤ B := by
      have hle := ((le_max_left _ _).trans (le_max_right _ _)).trans hsup
      unfold sl3DiagAct sl3UnipotentVec at hle; dsimp only at hle
      rw [abs_mul, abs_of_pos (Real.exp_pos _)] at hle
      exact hle
    have hB_lt : B < Real.exp t₁ * |(p₁ : ℝ) - (q : ℝ) * x| := by
      have hexp := hexp_gt ht₁
      have hmul := mul_lt_mul_of_pos_right hexp hμ_pos
      rw [div_mul_cancel₀ _ (ne_of_gt hμ_pos)] at hmul
      exact lt_of_lt_of_le hmul (mul_le_mul_of_nonneg_left hQx_ge (Real.exp_pos _).le)
    linarith

/-- **2D Weyl-Chamber Wall Localization of Gauss Convergents on `Bad(ℝ)²`**:
for any `x, y ∈ Bad(ℝ)` (`c_x ≤ q ‖q x‖`, `c_y ≤ q ‖q y‖` with `c_x, c_y > 0`) and every Gauss
convergent index `m : ℕ` of `x` (`Q_m = gaussConvDen x m`), the exact Cartan balancing point
`(t₁(m), t₂(m))` satisfies:
1. `t₁(m) ≥ (1 / 3) log (c_y · Q_m²)` (logarithmic drift along the horizontal Weyl wall),
2. `t₂(m) ≥ (1 / 3) log (4 c_x)` and `|3 t₂(m) + 2 log ‖Q_m y‖| ≤ |log c_x|` (bounded distance from
   the horizontal wall unless `‖Q_m y‖ → 0`), and
3. `(vecSupNorm3 w_m)³ = Q_m · ‖Q_m x‖ · ‖Q_m y‖`. -/
theorem weyl_chamber_gauss_convergent_wall_localization {x y c_x c_y : ℝ}
    (hcx : 0 < c_x) (hcy : 0 < c_y)
    (hbad_x : ∀ q : ℕ, 1 ≤ q → c_x ≤ (q : ℝ) * nearestIntDist ((q : ℝ) * x))
    (hbad_y : ∀ q : ℕ, 1 ≤ q → c_y ≤ (q : ℝ) * nearestIntDist ((q : ℝ) * y))
    (m : ℕ) :
    let Q := gaussConvDen x m
    let dx := nearestIntDist ((Q : ℝ) * x)
    let dy := nearestIntDist ((Q : ℝ) * y)
    let t₁ : ℝ := (1 / 3 : ℝ) * Real.log (((Q : ℝ) * dy) / dx ^ 2)
    let t₂ : ℝ := (1 / 3 : ℝ) * Real.log (((Q : ℝ) * dx) / dy ^ 2)
    let w := sl3DiagAct t₁ t₂
      (sl3UnipotentVec x y (Q : ℤ) (round ((Q : ℝ) * x)) (round ((Q : ℝ) * y)))
    (1 / 3 : ℝ) * Real.log (c_y * (Q : ℝ) ^ 2) ≤ t₁ ∧
      (1 / 3 : ℝ) * Real.log (4 * c_x) ≤ t₂ ∧
      |3 * t₂ + 2 * Real.log dy| ≤ |Real.log c_x| ∧
      (vecSupNorm3 w) ^ 3 = (Q : ℝ) * dx * dy := by
  have hx_irr : ∀ r : ℚ, (r : ℝ) ≠ x := irrational_of_isBadlyApproxReal ⟨c_x, hcx, hbad_x⟩
  obtain ⟨hQ1, _, _, _, hQ_err⟩ := gaussConvDen_spec hx_irr m
  set Q := gaussConvDen x m
  set dx := nearestIntDist ((Q : ℝ) * x)
  set dy := nearestIntDist ((Q : ℝ) * y)
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ1
  have hQdx_lo : c_x ≤ (Q : ℝ) * dx := hbad_x Q hQ1
  have hQdy_lo : c_y ≤ (Q : ℝ) * dy := hbad_y Q hQ1
  have hdx_pos : 0 < dx := by
    by_contra hle
    have : (Q : ℝ) * dx ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hQ_pos.le (not_lt.mp hle)
    linarith
  have hdy_pos : 0 < dy := by
    by_contra hle
    have : (Q : ℝ) * dy ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hQ_pos.le (not_lt.mp hle)
    linarith
  obtain ⟨_, _, hcube⟩ := weyl_chamber_exact_balancing_point hQ1 hdx_pos hdy_pos
  have hcx_le1 : c_x < 1 := lt_of_le_of_lt hQdx_lo hQ_err
  have ht₁_ge : (1 / 3 : ℝ) * Real.log (c_y * (Q : ℝ) ^ 2) ≤
      (1 / 3 : ℝ) * Real.log (((Q : ℝ) * dy) / dx ^ 2) := by
    have hdx_lt : dx < 1 / (Q : ℝ) := (lt_div_iff₀' hQ_pos).mpr hQ_err
    have hdx2_le : dx ^ 2 ≤ 1 / (Q : ℝ) ^ 2 := by
      have h1 : dx * dx ≤ (1 / (Q : ℝ)) * (1 / (Q : ℝ)) :=
        mul_le_mul hdx_lt.le hdx_lt.le hdx_pos.le (by positivity)
      calc dx ^ 2 = dx * dx := sq dx
        _ ≤ (1 / (Q : ℝ)) * (1 / (Q : ℝ)) := h1
        _ = 1 / (Q : ℝ) ^ 2 := by ring
    have hrat_ge : c_y * (Q : ℝ) ^ 2 ≤ ((Q : ℝ) * dy) / dx ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hdx_pos)]
      calc c_y * (Q : ℝ) ^ 2 * dx ^ 2
          ≤ c_y * (Q : ℝ) ^ 2 * (1 / (Q : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hdx2_le (by positivity)
        _ = c_y := by field_simp [ne_of_gt hQ_pos]
        _ ≤ (Q : ℝ) * dy := hQdy_lo
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hrat_ge) (by norm_num)
  have ht₂_ge : (1 / 3 : ℝ) * Real.log (4 * c_x) ≤
      (1 / 3 : ℝ) * Real.log (((Q : ℝ) * dx) / dy ^ 2) := by
    have hdy_half : dy ≤ 1 / 2 := nearestIntDist_le_half _
    have hdy2 : dy ^ 2 ≤ 1 / 4 := by
      calc dy ^ 2 = dy * dy := sq dy
        _ ≤ (1 / 2) * (1 / 2) := mul_le_mul hdy_half hdy_half hdy_pos.le (by norm_num)
        _ = 1 / 4 := by norm_num
    have hrat_ge : 4 * c_x ≤ ((Q : ℝ) * dx) / dy ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hdy_pos)]
      calc 4 * c_x * dy ^ 2 ≤ 4 * c_x * (1 / 4) :=
            mul_le_mul_of_nonneg_left hdy2 (by positivity)
        _ = c_x := by ring
        _ ≤ (Q : ℝ) * dx := hQdx_lo
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hrat_ge) (by norm_num)
  have hwall_strip :
      |3 * ((1 / 3 : ℝ) * Real.log (((Q : ℝ) * dx) / dy ^ 2)) + 2 * Real.log dy| ≤
        |Real.log c_x| := by
    have hid : 3 * ((1 / 3 : ℝ) * Real.log (((Q : ℝ) * dx) / dy ^ 2)) + 2 * Real.log dy =
        Real.log ((Q : ℝ) * dx) := by
      have hdiv := Real.log_div (ne_of_gt (mul_pos hQ_pos hdx_pos))
        (ne_of_gt (sq_pos_of_pos hdy_pos))
      have hpow : Real.log (dy ^ 2) = 2 * Real.log dy := by rw [Real.log_pow]; norm_num
      linarith
    rw [hid]
    have hlog_lo : Real.log c_x ≤ Real.log ((Q : ℝ) * dx) := Real.log_le_log hcx hQdx_lo
    have hlog_hi : Real.log ((Q : ℝ) * dx) < 0 := by
      rw [← Real.log_one]; exact Real.log_lt_log (mul_pos hQ_pos hdx_pos) hQ_err
    have hlog_cx_neg : Real.log c_x < 0 := lt_of_le_of_lt hlog_lo hlog_hi
    rw [abs_of_neg hlog_hi, abs_of_neg hlog_cx_neg]
    linarith
  dsimp only
  exact ⟨ht₁_ge, ht₂_ge, hwall_strip, hcube⟩

/-! ## Section 2: Universal Non-Periodic Zeckendorf–Ostrowski Fibonaccian Box-Entropy on `Bad(ℝ)²` -/

/-- Exact `Nat.fib (L + 2)`-element list of non-adjacent MSB-first binary words of length `L`. -/
def zeckendorfWords : ℕ → List (List Bool)
  | 0 => [[]]
  | 1 => [[false], [true]]
  | n + 2 =>
      (zeckendorfWords (n + 1)).map (fun u => false :: u) ++
        (zeckendorfWords n).map (fun v => true :: false :: v)

/-- MSB-first Ostrowski sum of Gauss convergent denominators `Q_{m + 2 + j}(α)` along a binary word
`w : List Bool`. -/
noncomputable def zeckendorfMSBConvSum (α : ℝ) (m : ℕ) : List Bool → ℕ
  | [] => 0
  | false :: rest => zeckendorfMSBConvSum α m rest
  | true :: rest => gaussConvDen α (m + 2 + rest.length) + zeckendorfMSBConvSum α m rest

theorem zeckendorfWords_length_and_nodup :
    ∀ L : ℕ, (zeckendorfWords L).length = Nat.fib (L + 2) ∧
      (∀ w ∈ zeckendorfWords L, w.length = L) ∧
      (zeckendorfWords L).Nodup := by
  intro L
  induction L using Nat.strong_induction_on with
  | h L ih =>
    rcases L with _ | _ | n
    · dsimp [zeckendorfWords]
      exact ⟨by decide, by simp, by decide⟩
    · dsimp [zeckendorfWords]
      exact ⟨by decide, by simp, by decide⟩
    · obtain ⟨hlen1, hmem1, hnd1⟩ := ih (n + 1) (by omega)
      obtain ⟨hlen0, hmem0, hnd0⟩ := ih n (by omega)
      refine ⟨?_, ?_, ?_⟩
      · dsimp [zeckendorfWords]
        rw [List.length_append, List.length_map, List.length_map, hlen1, hlen0, add_comm]
        exact (Nat.fib_add_two (n := n + 2)).symm
      · intro w hw
        dsimp [zeckendorfWords] at hw
        rcases List.mem_append.mp hw with hw1 | hw0
        · rcases List.mem_map.mp hw1 with ⟨u, hu, rfl⟩
          simp [hmem1 u hu]
        · rcases List.mem_map.mp hw0 with ⟨v, hv, rfl⟩
          simp [hmem0 v hv]
      · dsimp [zeckendorfWords]
        refine List.Nodup.append ?_ ?_ ?_
        · exact hnd1.map (fun _ _ h => (List.cons.inj h).2)
        · exact hnd0.map (fun _ _ h => (List.cons.inj (List.cons.inj h).2).2)
        · intro w hw1 hw0
          rcases List.mem_map.mp hw1 with ⟨u, _, rfl⟩
          rcases List.mem_map.mp hw0 with ⟨v, _, heq⟩
          exact Bool.noConfusion (List.cons.inj heq).1

theorem zeckendorfWords_toFinset_card (L : ℕ) :
    (zeckendorfWords L).toFinset.card = Nat.fib (L + 2) := by
  obtain ⟨hlen, _, hnd⟩ := zeckendorfWords_length_and_nodup L
  rw [List.toFinset_card_of_nodup hnd, hlen]

private lemma weyl_fract_irrational_and_Ioo {α : ℝ} (hirr : ∀ r : ℚ, (r : ℝ) ≠ α) :
    0 < Int.fract α ∧ Int.fract α < 1 ∧ (∀ r : ℚ, (r : ℝ) ≠ Int.fract α) := by
  have hnn : 0 ≤ Int.fract α := Int.fract_nonneg α
  have hlt1 : Int.fract α < 1 := Int.fract_lt_one α
  have hirr_f : ∀ r : ℚ, (r : ℝ) ≠ Int.fract α := by
    intro r hr
    apply hirr (r + (⌊α⌋ : ℚ))
    have hf := Int.floor_add_fract α
    push_cast; linarith
  have hne0 : Int.fract α ≠ 0 := fun h0 => hirr_f 0 (by simpa using h0.symm)
  exact ⟨lt_of_le_of_ne hnn hne0.symm, hlt1, hirr_f⟩

private lemma zeckendorfMSBConvSum_upper_and_sep {α : ℝ} (hirr : ∀ r : ℚ, (r : ℝ) ≠ α) :
    ∀ (L m : ℕ),
      (∀ w ∈ zeckendorfWords L,
        zeckendorfMSBConvSum α m w + gaussConvDen α (m + 1) ≤ gaussConvDen α (m + 2 + L)) ∧
      (∀ w₁ ∈ zeckendorfWords L, ∀ w₂ ∈ zeckendorfWords L, w₁ ≠ w₂ →
        gaussConvDen α (m + 1) ≤
          ((zeckendorfMSBConvSum α m w₁ : ℤ) - (zeckendorfMSBConvSum α m w₂ : ℤ)).natAbs) := by
  obtain ⟨hf0, hf1, hfirr⟩ := weyl_fract_irrational_and_Ioo hirr
  have hb1 : ∀ k, 1 ≤ gaussPQ (Int.fract α) k := gaussPQ_ge_one hfirr hf0 hf1
  have hmono_g : ∀ k : ℕ, gaussConvDen α k ≤ gaussConvDen α (k + 1) :=
    fun k => cfDen_mono_succ hb1 k
  have hstep2 : ∀ k : ℕ, gaussConvDen α k + gaussConvDen α (k + 1) ≤ gaussConvDen α (k + 2) := by
    intro k
    dsimp [gaussConvDen, cfDen]
    have hbk : 1 ≤ gaussPQ (Int.fract α) (k + 1) := hb1 (k + 1)
    have hmul : cfDen (gaussPQ (Int.fract α)) (k + 1) ≤
        gaussPQ (Int.fract α) (k + 1) * cfDen (gaussPQ (Int.fract α)) (k + 1) :=
      Nat.le_mul_of_pos_left _ hbk
    omega
  intro L
  induction L using Nat.strong_induction_on with
  | h L ih =>
    intro m
    rcases L with _ | _ | n
    · refine ⟨?_, ?_⟩
      · intro w hw
        simp only [zeckendorfWords, List.mem_singleton] at hw
        subst hw
        dsimp [zeckendorfMSBConvSum]
        simpa using hmono_g (m + 1)
      · intro w₁ hw₁ w₂ hw₂ hne
        simp only [zeckendorfWords, List.mem_singleton] at hw₁ hw₂
        subst hw₁; subst hw₂
        exact absurd rfl hne
    · refine ⟨?_, ?_⟩
      · intro w hw
        simp only [zeckendorfWords, List.mem_cons, List.not_mem_nil, or_false] at hw
        have h23 : gaussConvDen α (m + 1) + gaussConvDen α (m + 2) ≤ gaussConvDen α (m + 2 + 1) := by
          simpa only [Nat.add_assoc] using hstep2 (m + 1)
        rcases hw with rfl | rfl
        · dsimp [zeckendorfMSBConvSum]; omega
        · dsimp [zeckendorfMSBConvSum]; omega
      · intro w₁ hw₁ w₂ hw₂ hne
        simp only [zeckendorfWords, List.mem_cons, List.not_mem_nil, or_false] at hw₁ hw₂
        have hmono : gaussConvDen α (m + 1) ≤ gaussConvDen α (m + 2) := hmono_g (m + 1)
        rcases hw₁ with rfl | rfl <;> rcases hw₂ with rfl | rfl
        · exact absurd rfl hne
        · dsimp [zeckendorfMSBConvSum]; omega
        · dsimp [zeckendorfMSBConvSum]; omega
        · exact absurd rfl hne
    · obtain ⟨hup1, hsep1⟩ := ih (n + 1) (by omega) m
      obtain ⟨hup0, hsep0⟩ := ih n (by omega) m
      obtain ⟨_, hmem0, _⟩ := zeckendorfWords_length_and_nodup n
      have hup_curr : ∀ w ∈ zeckendorfWords (n + 2),
          zeckendorfMSBConvSum α m w + gaussConvDen α (m + 1) ≤
            gaussConvDen α (m + 2 + (n + 2)) := by
        intro w hw
        dsimp [zeckendorfWords] at hw
        rcases List.mem_append.mp hw with hw1 | hw0
        · rcases List.mem_map.mp hw1 with ⟨u, hu, rfl⟩
          dsimp [zeckendorfMSBConvSum]
          have h1 := hup1 u hu
          have hmono := hmono_g (m + 2 + (n + 1))
          have idx_eq : m + 2 + (n + 1) + 1 = m + 2 + (n + 2) := by omega
          rw [idx_eq] at hmono; omega
        · rcases List.mem_map.mp hw0 with ⟨v, hv, rfl⟩
          dsimp [zeckendorfMSBConvSum]
          rw [hmem0 v hv]
          have h0 := hup0 v hv
          have hs2 := hstep2 (m + 2 + n)
          have idx1 : m + 2 + (n + 1) = (m + 2 + n) + 1 := by omega
          have idx2 : m + 2 + (n + 2) = (m + 2 + n) + 2 := by omega
          rw [idx1, idx2]; omega
      refine ⟨hup_curr, ?_⟩
      intro w₁ hw₁ w₂ hw₂ hne
      dsimp [zeckendorfWords] at hw₁ hw₂
      rcases List.mem_append.mp hw₁ with h1L | h1R <;>
        rcases List.mem_append.mp hw₂ with h2L | h2R
      · rcases List.mem_map.mp h1L with ⟨u₁, hu₁, rfl⟩
        rcases List.mem_map.mp h2L with ⟨u₂, hu₂, rfl⟩
        dsimp [zeckendorfMSBConvSum]
        exact hsep1 u₁ hu₁ u₂ hu₂ (fun h => hne (by rw [h]))
      · rcases List.mem_map.mp h1L with ⟨u, hu, rfl⟩
        rcases List.mem_map.mp h2R with ⟨v, hv, rfl⟩
        dsimp [zeckendorfMSBConvSum]
        rw [hmem0 v hv]
        have h1 := hup1 u hu
        omega
      · rcases List.mem_map.mp h1R with ⟨v, hv, rfl⟩
        rcases List.mem_map.mp h2L with ⟨u, hu, rfl⟩
        dsimp [zeckendorfMSBConvSum]
        rw [hmem0 v hv]
        have h1 := hup1 u hu
        omega
      · rcases List.mem_map.mp h1R with ⟨v₁, hv₁, rfl⟩
        rcases List.mem_map.mp h2R with ⟨v₂, hv₂, rfl⟩
        dsimp [zeckendorfMSBConvSum]
        rw [hmem0 v₁ hv₁, hmem0 v₂ hv₂]
        have hsub_eq :
            ((gaussConvDen α (m + 2 + (n + 1)) : ℤ) + (zeckendorfMSBConvSum α m v₁ : ℤ)) -
              ((gaussConvDen α (m + 2 + (n + 1)) : ℤ) + (zeckendorfMSBConvSum α m v₂ : ℤ)) =
            (zeckendorfMSBConvSum α m v₁ : ℤ) - (zeckendorfMSBConvSum α m v₂ : ℤ) := by
          ring
        rw [hsub_eq]
        exact hsep0 v₁ hv₁ v₂ hv₂ (fun h => hne (by rw [h]))

private lemma zeckendorfMSBConvSum_diff_err_le {α : ℝ} (hirr : ∀ r : ℚ, (r : ℝ) ≠ α)
    (m : ℕ) :
    ∀ (L : ℕ) (w₁ w₂ : List Bool), w₁.length = L → w₂.length = L →
      nearestIntDist
        ((((zeckendorfMSBConvSum α m w₁ : ℤ) - (zeckendorfMSBConvSum α m w₂ : ℤ) : ℤ) : ℝ) * α) ≤
        (L : ℝ) / (gaussConvDen α (m + 1) : ℝ) := by
  obtain ⟨hf0, hf1, hfirr⟩ := weyl_fract_irrational_and_Ioo hirr
  have hb1 : ∀ k, 1 ≤ gaussPQ (Int.fract α) k := gaussPQ_ge_one hfirr hf0 hf1
  have hQ1_pos : (0 : ℝ) < (gaussConvDen α (m + 1) : ℝ) :=
    by exact_mod_cast (gaussConvDen_spec hirr (m + 1)).1
  have hmono_k : ∀ j : ℕ, gaussConvDen α (m + 1) ≤ gaussConvDen α (m + 1 + j) := by
    intro j
    induction j with
    | zero => simp
    | succ t ih => exact ih.trans (cfDen_mono_succ hb1 (m + 1 + t))
  intro L
  induction L with
  | zero =>
    intro w₁ w₂ hw₁ hw₂
    rw [List.eq_nil_of_length_eq_zero hw₁, List.eq_nil_of_length_eq_zero hw₂]
    dsimp [zeckendorfMSBConvSum]; simp
  | succ k ih =>
    intro w₁ w₂ hw₁ hw₂
    rcases w₁ with _ | ⟨b₁, r₁⟩
    · simp at hw₁
    rcases w₂ with _ | ⟨b₂, r₂⟩
    · simp at hw₂
    have hr₁ : r₁.length = k := by simpa using hw₁
    have hr₂ : r₂.length = k := by simpa using hw₂
    have htail := ih r₁ r₂ hr₁ hr₂
    let Q_head : ℕ := gaussConvDen α (m + 2 + k)
    have hQh_pos : (0 : ℝ) < (Q_head : ℝ) :=
      by dsimp [Q_head]; exact_mod_cast (gaussConvDen_spec hirr (m + 2 + k)).1
    have hQh_ge : (gaussConvDen α (m + 1) : ℝ) ≤ (Q_head : ℝ) := by
      dsimp [Q_head]
      have := hmono_k (k + 1)
      have idx : m + 1 + (k + 1) = m + 2 + k := by omega
      rw [idx] at this
      exact_mod_cast this
    have hQh_err : nearestIntDist ((Q_head : ℝ) * α) ≤ 1 / (gaussConvDen α (m + 1) : ℝ) := by
      have hlt : (Q_head : ℝ) * nearestIntDist ((Q_head : ℝ) * α) < 1 :=
        (gaussConvDen_spec hirr (m + 2 + k)).2.2.2.2
      exact ((lt_div_iff₀' hQh_pos).mpr hlt).le.trans (one_div_le_one_div_of_le hQ1_pos hQh_ge)
    let hd : ℤ := (if b₁ then (Q_head : ℤ) else 0) - (if b₂ then (Q_head : ℤ) else 0)
    let tl : ℤ := (zeckendorfMSBConvSum α m r₁ : ℤ) - (zeckendorfMSBConvSum α m r₂ : ℤ)
    have hsum_eq :
        ((zeckendorfMSBConvSum α m (b₁ :: r₁) : ℤ) -
          (zeckendorfMSBConvSum α m (b₂ :: r₂) : ℤ)) = hd + tl := by
      cases b₁ <;> cases b₂
      · dsimp [zeckendorfMSBConvSum, hd, tl]; ring
      · dsimp [zeckendorfMSBConvSum, hd, tl, Q_head]; rw [hr₂]; ring
      · dsimp [zeckendorfMSBConvSum, hd, tl, Q_head]; rw [hr₁]; ring
      · dsimp [zeckendorfMSBConvSum, hd, tl, Q_head]; rw [hr₁, hr₂]; ring
    have hhd_err : nearestIntDist ((hd : ℝ) * α) ≤ 1 / (gaussConvDen α (m + 1) : ℝ) := by
      cases b₁ <;> cases b₂
      · dsimp [hd]; simp
      · dsimp [hd]; push_cast; rw [zero_sub, neg_mul, nearestIntDist_neg]; exact hQh_err
      · dsimp [hd]; push_cast; rw [sub_zero]; exact hQh_err
      · dsimp [hd]; simp
    rw [hsum_eq]
    have hsplit : ((hd + tl : ℤ) : ℝ) * α = (hd : ℝ) * α + (tl : ℝ) * α := by push_cast; ring
    rw [hsplit]
    calc nearestIntDist ((hd : ℝ) * α + (tl : ℝ) * α)
        ≤ nearestIntDist ((hd : ℝ) * α) + nearestIntDist ((tl : ℝ) * α) :=
          nearestIntDist_add_le _ _
      _ ≤ 1 / (gaussConvDen α (m + 1) : ℝ) + (k : ℝ) / (gaussConvDen α (m + 1) : ℝ) :=
          add_le_add hhd_err htail
      _ = ((k + 1 : ℕ) : ℝ) / (gaussConvDen α (m + 1) : ℝ) := by push_cast; ring

/-- **Universal Non-Periodic Zeckendorf–Ostrowski Phase Separation on `Bad(ℝ)`**:
for any putative counterexample `(α, β)` with `α ∈ Bad(ℝ)` (`∀ n, gaussPQ(fract α)_n ≤ M_α` and
`∀ q ≥ N₀, η₀ ≤ q · ‖q α‖ · ‖q β‖`), at every scale `m ≥ N₀` and every word length `L ≥ 1`, all
pairs of distinct words `w₁ ≠ w₂ ∈ zeckendorfWords L` satisfy
`η₀ / (L (M_α + 1)^{L+1}) ≤ ‖(Σ_m(w₁) - Σ_m(w₂)) β‖`. -/
theorem zeckendorf_bad_phase_separation {α β η₀ : ℝ}
    (hirr : ∀ r : ℚ, (r : ℝ) ≠ α) {M_α : ℕ}
    (hM_α : ∀ n : ℕ, gaussPQ (Int.fract α) n ≤ M_α) {N₀ : ℕ}
    (hlow : ∀ q : ℕ, N₀ ≤ q → 1 ≤ q →
      η₀ ≤ (q : ℝ) * nearestIntDist ((q : ℝ) * α) * nearestIntDist ((q : ℝ) * β))
    {m L : ℕ} (hm : N₀ ≤ m) (hL : 1 ≤ L)
    {w₁ w₂ : List Bool} (hw₁ : w₁ ∈ zeckendorfWords L) (hw₂ : w₂ ∈ zeckendorfWords L)
    (hne : w₁ ≠ w₂) :
    η₀ / ((L : ℝ) * ((M_α + 1 : ℕ) : ℝ) ^ (L + 1)) ≤
      nearestIntDist
        ((((zeckendorfMSBConvSum α m w₁ : ℤ) - (zeckendorfMSBConvSum α m w₂ : ℤ) : ℤ) : ℝ) * β) := by
  obtain ⟨hf0, hf1, hfirr⟩ := weyl_fract_irrational_and_Ioo hirr
  have hb1 : ∀ k, 1 ≤ gaussPQ (Int.fract α) k := gaussPQ_ge_one hfirr hf0 hf1
  obtain ⟨_, hmem_len, _⟩ := zeckendorfWords_length_and_nodup L
  obtain ⟨hup, hsep⟩ := zeckendorfMSBConvSum_upper_and_sep hirr L m
  let diff : ℤ := (zeckendorfMSBConvSum α m w₁ : ℤ) - (zeckendorfMSBConvSum α m w₂ : ℤ)
  let q : ℕ := diff.natAbs
  have hQ1_ge : gaussConvDen α (m + 1) ≤ q := hsep w₁ hw₁ w₂ hw₂ hne
  obtain ⟨hQm1_pos, hQm1_m⟩ := (gaussConvDen_spec hirr (m + 1))
  have hq_ge : N₀ ≤ q := (hm.trans (Nat.le_succ m)).trans (hQm1_m.1.trans hQ1_ge)
  have hq1 : 1 ≤ q := hQm1_pos.trans hQ1_ge
  have hlo := hlow q hq_ge hq1
  have hup1 := hup w₁ hw₁
  have hup2 := hup w₂ hw₂
  have hq_le_Q : q ≤ gaussConvDen α (m + 2 + L) := by
    dsimp [q, diff]; omega
  have hQ_pow : gaussConvDen α (m + 2 + L) ≤ (M_α + 1) ^ (L + 1) * gaussConvDen α (m + 1) := by
    have idx : m + 2 + L = (m + 1) + (L + 1) := by omega
    rw [idx]
    exact cfDen_add_le_pow_mul hb1 hM_α (m + 1) (L + 1)
  have hq_le_pow : (q : ℝ) ≤ ((M_α + 1 : ℕ) : ℝ) ^ (L + 1) * (gaussConvDen α (m + 1) : ℝ) := by
    exact_mod_cast (hq_le_Q.trans hQ_pow)
  have herr_le : nearestIntDist ((q : ℝ) * α) ≤ (L : ℝ) / (gaussConvDen α (m + 1) : ℝ) := by
    dsimp [q]
    rw [nearestIntDist_natAbs_mul]
    exact zeckendorfMSBConvSum_diff_err_le hirr m L w₁ w₂ (hmem_len w₁ hw₁) (hmem_len w₂ hw₂)
  have hQm1_r_pos : (0 : ℝ) < (gaussConvDen α (m + 1) : ℝ) := by exact_mod_cast hQm1_pos
  have hq_err_prod : (q : ℝ) * nearestIntDist ((q : ℝ) * α) ≤
      (L : ℝ) * ((M_α + 1 : ℕ) : ℝ) ^ (L + 1) := by
    calc (q : ℝ) * nearestIntDist ((q : ℝ) * α)
        ≤ (((M_α + 1 : ℕ) : ℝ) ^ (L + 1) * (gaussConvDen α (m + 1) : ℝ)) *
            ((L : ℝ) / (gaussConvDen α (m + 1) : ℝ)) :=
          mul_le_mul hq_le_pow herr_le (nearestIntDist_nonneg _) (by positivity)
      _ = (L : ℝ) * ((M_α + 1 : ℕ) : ℝ) ^ (L + 1) := by
          field_simp [ne_of_gt hQm1_r_pos]
  have hden_pos : 0 < (L : ℝ) * ((M_α + 1 : ℕ) : ℝ) ^ (L + 1) := by
    have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
    positivity
  have hhi : (q : ℝ) * nearestIntDist ((q : ℝ) * α) * nearestIntDist ((q : ℝ) * β) ≤
      ((L : ℝ) * ((M_α + 1 : ℕ) : ℝ) ^ (L + 1)) * nearestIntDist ((diff : ℝ) * β) := by
    have hqb : nearestIntDist ((q : ℝ) * β) = nearestIntDist ((diff : ℝ) * β) :=
      nearestIntDist_natAbs_mul diff β
    rw [hqb]
    exact mul_le_mul_of_nonneg_right hq_err_prod (nearestIntDist_nonneg _)
  exact (div_le_iff₀' hden_pos).mpr (hlo.trans hhi)

/-- **Universal Zeckendorf–Ostrowski Fibonaccian Box-Occupation Theorem on `Bad(ℝ)`**:
for any putative counterexample `(α, β)` with `α ∈ Bad(ℝ)` (`∀ n, gaussPQ(fract α)_n ≤ M_α` and
`∀ q ≥ N₀, η₀ ≤ q · ‖q α‖ · ‖q β‖` with `η₀ > 0`), at **every** starting scale `m ≥ N₀` and
**every** word length `L ≥ 1`, setting `δ_L = η₀ / (L (M_α + 1)^{L+1})`, the fractional phases
`{Int.fract (Σ_m(w) β) : w ∈ zeckendorfWords L}` occupy at least `Nat.fib (L + 2)` distinct
`δ_L`-bins `⌊Int.fract (Σ_m(w) β) / δ_L⌋₊` in `[0, 1)`. -/
theorem zeckendorf_bad_fibonacci_box_occupation {α β η₀ : ℝ}
    (hirr : ∀ r : ℚ, (r : ℝ) ≠ α) {M_α : ℕ}
    (hM_α : ∀ n : ℕ, gaussPQ (Int.fract α) n ≤ M_α)
    (hη₀ : 0 < η₀) {N₀ : ℕ}
    (hlow : ∀ q : ℕ, N₀ ≤ q → 1 ≤ q →
      η₀ ≤ (q : ℝ) * nearestIntDist ((q : ℝ) * α) * nearestIntDist ((q : ℝ) * β))
    {m L : ℕ} (hm : N₀ ≤ m) (hL : 1 ≤ L) :
    let δ_L : ℝ := η₀ / ((L : ℝ) * ((M_α + 1 : ℕ) : ℝ) ^ (L + 1))
    let bin : List Bool → ℕ := fun w =>
      ⌊Int.fract ((zeckendorfMSBConvSum α m w : ℝ) * β) / δ_L⌋₊
    Nat.fib (L + 2) ≤ ((zeckendorfWords L).toFinset.image bin).card := by
  let δ_L : ℝ := η₀ / ((L : ℝ) * ((M_α + 1 : ℕ) : ℝ) ^ (L + 1))
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hδ_pos : 0 < δ_L := div_pos hη₀ (by positivity)
  let bin : List Bool → ℕ := fun w =>
    ⌊Int.fract ((zeckendorfMSBConvSum α m w : ℝ) * β) / δ_L⌋₊
  have hinj : Set.InjOn bin ((zeckendorfWords L).toFinset : Set (List Bool)) := by
    intro w₁ hw₁ w₂ hw₂ hbin_eq
    by_contra hne
    have hm₁ : w₁ ∈ zeckendorfWords L := List.mem_toFinset.mp hw₁
    have hm₂ : w₂ ∈ zeckendorfWords L := List.mem_toFinset.mp hw₂
    have hsep := zeckendorf_bad_phase_separation hirr hM_α hlow hm hL hm₁ hm₂ hne
    set f₁ := Int.fract ((zeckendorfMSBConvSum α m w₁ : ℝ) * β)
    set f₂ := Int.fract ((zeckendorfMSBConvSum α m w₂ : ℝ) * β)
    have hf₁_nn : 0 ≤ f₁ := Int.fract_nonneg _
    have hf₂_nn : 0 ≤ f₂ := Int.fract_nonneg _
    let b : ℕ := bin w₁
    have h1_lo : (b : ℝ) ≤ f₁ / δ_L := Nat.floor_le (div_nonneg hf₁_nn hδ_pos.le)
    have h1_hi : f₁ / δ_L < (b : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2_lo : (b : ℝ) ≤ f₂ / δ_L := by
      dsimp [b]; rw [hbin_eq]; exact Nat.floor_le (div_nonneg hf₂_nn hδ_pos.le)
    have h2_hi : f₂ / δ_L < (b : ℝ) + 1 := by
      dsimp [b]; rw [hbin_eq]; exact Nat.lt_floor_add_one _
    have habs_div : |f₁ / δ_L - f₂ / δ_L| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    have habs_f : |f₁ - f₂| < δ_L := by
      have hmul := mul_lt_mul_of_pos_right habs_div hδ_pos
      have hlhs : |f₁ / δ_L - f₂ / δ_L| * δ_L = |f₁ - f₂| := by
        calc |f₁ / δ_L - f₂ / δ_L| * δ_L
            = |f₁ / δ_L - f₂ / δ_L| * |δ_L| := by rw [abs_of_pos hδ_pos]
          _ = |(f₁ / δ_L - f₂ / δ_L) * δ_L| := (abs_mul _ _).symm
          _ = |f₁ - f₂| := by congr 1; field_simp [ne_of_gt hδ_pos]
      rwa [hlhs, one_mul] at hmul
    have hdist_le_f :
        nearestIntDist
          ((((zeckendorfMSBConvSum α m w₁ : ℤ) -
            (zeckendorfMSBConvSum α m w₂ : ℤ) : ℤ) : ℝ) * β) ≤ |f₁ - f₂| := by
      let k₁ : ℤ := ⌊(zeckendorfMSBConvSum α m w₁ : ℝ) * β⌋
      let k₂ : ℤ := ⌊(zeckendorfMSBConvSum α m w₂ : ℝ) * β⌋
      have hid : (((zeckendorfMSBConvSum α m w₁ : ℤ) -
            (zeckendorfMSBConvSum α m w₂ : ℤ) : ℤ) : ℝ) * β - ((k₁ - k₂ : ℤ) : ℝ) = f₁ - f₂ := by
        have e1 := Int.floor_add_fract ((zeckendorfMSBConvSum α m w₁ : ℝ) * β)
        have e2 := Int.floor_add_fract ((zeckendorfMSBConvSum α m w₂ : ℝ) * β)
        dsimp [f₁, f₂, k₁, k₂] at *
        push_cast; linarith
      calc nearestIntDist
            ((((zeckendorfMSBConvSum α m w₁ : ℤ) -
              (zeckendorfMSBConvSum α m w₂ : ℤ) : ℤ) : ℝ) * β)
          ≤ |(((zeckendorfMSBConvSum α m w₁ : ℤ) -
              (zeckendorfMSBConvSum α m w₂ : ℤ) : ℤ) : ℝ) * β - ((k₁ - k₂ : ℤ) : ℝ)| :=
            nearestIntDist_le_abs_sub_int _ (k₁ - k₂)
        _ = |f₁ - f₂| := by rw [hid]
    dsimp [δ_L] at habs_f
    linarith
  dsimp only
  rw [Finset.card_image_of_injOn hinj, zeckendorfWords_toFinset_card]

/-- Exact Gauss continued-fraction partial quotients `gaussPQ (Int.fract √(a² + 1)) n = 2 a`
for every `a ≥ 1` (in particular `gaussPQ (Int.fract √2) n = 2` at `a = 1`). -/
theorem gaussPQ_fract_sqrt_sq_add_one {a : ℕ} (ha : 1 ≤ a) (n : ℕ) :
    gaussPQ (Int.fract (Real.sqrt ((a ^ 2 + 1 : ℕ) : ℝ))) n = 2 * a := by
  have hnot_sq : ¬ IsSquare (a ^ 2 + 1) := by
    rintro ⟨k, hk⟩
    have hgt : a < k := by nlinarith
    have hge : a + 1 ≤ k := by omega
    nlinarith
  have hirr : ∀ r : ℚ, (r : ℝ) ≠ Real.sqrt ((a ^ 2 + 1 : ℕ) : ℝ) :=
    irrational_of_isBadlyApproxReal (isBadlyApproxReal_sqrt hnot_sq).2
  obtain ⟨hf0, hf1, hfirr⟩ := weyl_fract_irrational_and_Ioo hirr
  have hfl : ⌊Real.sqrt ((a ^ 2 + 1 : ℕ) : ℝ)⌋ = (a : ℤ) := by
    rw [Int.floor_eq_iff, Int.cast_natCast]
    have ha_ge1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    have ha_nn : (0 : ℝ) ≤ (a : ℝ) := by linarith
    have hlo : (a : ℝ) ≤ Real.sqrt ((a ^ 2 + 1 : ℕ) : ℝ) := by
      rw [← Real.sqrt_sq ha_nn]
      exact Real.sqrt_le_sqrt (by push_cast; linarith)
    have hhi : Real.sqrt ((a ^ 2 + 1 : ℕ) : ℝ) < (a : ℝ) + 1 := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ (a : ℝ) + 1)]
      exact Real.sqrt_lt_sqrt (Nat.cast_nonneg _) (by push_cast; nlinarith)
    exact ⟨hlo, hhi⟩
  have hfract_eq : Int.fract (Real.sqrt ((a ^ 2 + 1 : ℕ) : ℝ)) =
      Real.sqrt ((a ^ 2 + 1 : ℕ) : ℝ) - (a : ℝ) := by
    have hf := Int.floor_add_fract (Real.sqrt ((a ^ 2 + 1 : ℕ) : ℝ))
    rw [hfl, Int.cast_natCast] at hf; linarith
  have hcf1 : cfReal (gaussPQ (Int.fract (Real.sqrt ((a ^ 2 + 1 : ℕ) : ℝ)))) =
      Real.sqrt ((a ^ 2 + 1 : ℕ) : ℝ) - (a : ℝ) := by
    rw [cfReal_gaussPQ_eq hfirr hf0 hf1, hfract_eq]
  have hcf2 : cfReal (fun _ => 2 * a) = Real.sqrt ((a ^ 2 + 1 : ℕ) : ℝ) - (a : ℝ) :=
    cfReal_const_two_mul ha
  have hfun_eq : gaussPQ (Int.fract (Real.sqrt ((a ^ 2 + 1 : ℕ) : ℝ))) = (fun _ => 2 * a) :=
    cfReal_injective (gaussPQ_ge_one hfirr hf0 hf1) (fun _ => by omega) (hcf1.trans hcf2.symm)
  exact congrFun hfun_eq n

/-- **Concrete `(√2, √3)` Zeckendorf–Ostrowski Fibonaccian Box-Occupation Theorem**:
if `(√2, √3)` violated `LittlewoodPair √2 √3` (`∀ q ≥ N₀, η₀ ≤ q · ‖q √2‖ · ‖q √3‖` with
`η₀ > 0`), then at **every** scale `m ≥ N₀` and **every** word length `L ≥ 1`, the `F_{L+2}`
Zeckendorf–Pell multiples `{Σ_m(w) √3 mod 1 : w ∈ zeckendorfWords L}` occupy at least
`Nat.fib (L + 2)` distinct intervals of width `δ_L = η₀ / (L · 3^{L+1})` in `[0, 1)`. -/
theorem sqrt2_sqrt3_zeckendorf_fibonacci_box_occupation {η₀ : ℝ}
    (hη₀ : 0 < η₀) {N₀ : ℕ}
    (hlow : ∀ q : ℕ, N₀ ≤ q → 1 ≤ q →
      η₀ ≤ (q : ℝ) * nearestIntDist ((q : ℝ) * Real.sqrt 2) *
        nearestIntDist ((q : ℝ) * Real.sqrt 3))
    {m L : ℕ} (hm : N₀ ≤ m) (hL : 1 ≤ L) :
    let δ_L : ℝ := η₀ / ((L : ℝ) * (3 : ℝ) ^ (L + 1))
    let bin : List Bool → ℕ := fun w =>
      ⌊Int.fract ((zeckendorfMSBConvSum (Real.sqrt 2) m w : ℝ) * Real.sqrt 3) / δ_L⌋₊
    Nat.fib (L + 2) ≤ ((zeckendorfWords L).toFinset.image bin).card := by
  have h2_nsq : ¬ IsSquare (2 : ℕ) := by
    rintro ⟨k, hk⟩
    have hk2 : k ≤ 2 := by nlinarith
    interval_cases k <;> simp_all
  have hirr : ∀ r : ℚ, (r : ℝ) ≠ Real.sqrt 2 := by
    simpa using irrational_of_isBadlyApproxReal (isBadlyApproxReal_sqrt h2_nsq).2
  have hM2 : ∀ n : ℕ, gaussPQ (Int.fract (Real.sqrt 2)) n ≤ 2 := by
    intro n
    have h1 := gaussPQ_fract_sqrt_sq_add_one (a := 1) le_rfl n
    norm_num at h1
    omega
  simpa using zeckendorf_bad_fibonacci_box_occupation (β := Real.sqrt 3) hirr hM2 hη₀ hlow hm hL

end TruthMines.LittlewoodConjecture
