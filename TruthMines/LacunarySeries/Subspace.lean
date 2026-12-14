module

public import TruthMines.LacunarySeries.Places
public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Geometry.Escape
public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Projective.Spec
import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Projective.Descent
import TruthMines.Core.NumberTheory.Transcendence.Proofs.CurvePeriodSubspace

/-!
# A single linear form at one place

We apply the projective subspace theorem for curve periods. Replacing a
coordinate by a linear form at just one place and taking logarithms yields
a lower bound relative to that coordinate. The dimension enters the loss
only through the contributions from unmarked places.
-/

@[expose] public section
noncomputable section

namespace TruthMines.LacunarySeries

open TruthMines.Core.NumberTheory
open Arith Transcendence.CurvePeriods
open Filter Real
open scoped Classical Topology

variable {K : Type} [Field K] [NumberField K] {S : Marks K} {d : Type} [Fintype d]

theorem realize (v : Place K) :
    ∃ σ : K →+* closureAt v.base, ∀ x, ‖σ x‖ = v.abv x := by
  obtain ⟨τ, h⟩ := Descent.exists_realization v
  exact ⟨τ.comp (algebraMap K v.Completion), fun x => (h _).trans (v.norm_algebraMap x)⟩

theorem mem_coeffField {b : Option Nat.Primes} (σ : K →+* closureAt b) (x : K) :
    σ x ∈ coeffFieldAt PeriodComplex b := by
  have h : Transcendence.qbar ≤ PeriodComplex := fun z hz =>
    Transcendence.Curves.periodField.algebraMap_mem ⟨z, hz⟩
  apply Descent.coeffFieldAt_algebraicClosure h b
  exact mem_algebraicClosure_iff.mpr <|
    ((Algebra.IsIntegral.isIntegral (R := ℚ) x).map σ.toRatAlgHom).isAlgebraic

private theorem update_li {F : Type} [Field F] {a : d → F} {i : d} (h : a i ≠ 0) :
    LinearIndependent F ((1 : Matrix d d F).updateRow i a).row := by
  have e : ∑ k, a k • (1 : Matrix d d F) k = a := by
    ext j
    simp [Finset.sum_apply, Matrix.one_apply]
  have hd := Matrix.det_updateRow_sum (1 : Matrix d d F) i a
  rw [e, Matrix.det_one, smul_eq_mul, mul_one] at hd
  rwa [Matrix.linearIndependent_row_iff_isUnit, Matrix.isUnit_iff_isUnit_det, hd, isUnit_iff_ne_zero]

/-- At `w`, substitute `F` for coordinate `i`. -/
private def tests (w : S) (i : d) (F : (d → K) → ℝ) (v : S) (x : d → K) (j : d) :=
  if v = w ∧ j = i then F x else v.val.abv (x j)

private theorem tests_conclusion (hd : 2 ≤ Fintype.card d)
    (w : S) (σ : K →+* closureAt w.val.base) (hσ : ∀ x, ‖σ x‖ = w.val.abv x)
    (a : d → closureAt w.val.base) (ha : ∀ i, a i ∈ coeffFieldAt PeriodComplex w.val.base)
    (i : d) (hi : a i ≠ 0) :
    ProductConclusion S (tests w i (fun x => ‖∑ j, a j * σ (x j)‖)) := by
  choose τ hτ using fun v : S => realize v.val
  let ρ := Function.update τ w σ
  have hρ : ∀ (v : S) x, ‖ρ v x‖ = v.val.abv x := by
    intro v
    by_cases h : v = w
    · subst v
      simpa only [ρ, Function.update_self] using hσ
    · simpa only [ρ, Function.update_of_ne h] using hτ v
  let M : ∀ v : S, Matrix d d (closureAt v.val.base) :=
    Function.update (fun _ => 1) w ((1 : Matrix d d _).updateRow i a)
  have hM : ∀ v : S, LinearIndependent (closureAt v.val.base) (M v).row := by
    intro v
    by_cases h : v = w
    · subst v
      simpa only [M, Function.update_self] using update_li hi
    · simp [M, Function.update_of_ne h, Matrix.linearIndependent_row_iff_isUnit]
  have hE : ∀ v j k, M v j k ∈ coeffFieldAt PeriodComplex v.val.base := by
    intro v j k
    by_cases h : v = w
    · subst v
      simp only [M, Function.update_self]
      by_cases hj : j = i
      · subst j
        rw [Matrix.updateRow_self]
        exact ha k
      · rw [Matrix.updateRow_ne hj, Matrix.one_apply]
        split <;> simp
    · simp only [M, Function.update_of_ne h, Matrix.one_apply]
      split <;> simp
  have hproj := ProjectiveTheorem.assembled K S d hd ρ hρ M hM hE
  have he : (fun v x j => ‖(M v).mulVec (fun k => ρ v (x k)) j‖) =
      tests w i (fun x => ‖∑ j, a j * σ (x j)‖) := by
    funext v x j
    by_cases h : v = w
    · subst v
      by_cases hj : j = i
      · subst j
        simp [M, ρ, tests, Matrix.mulVec, dotProduct]
      · simp [M, ρ, tests, Matrix.mulVec, dotProduct,
          Matrix.one_apply, hj, hσ]
    · simp [M, tests, hρ, h]
  rwa [he] at hproj

private theorem log_tests (w : S) (i : d) {x : d → K} (hx : x ≠ 0) (hxj : ∀ j, x j ≠ 0)
    (F : (d → K) → ℝ) (hF : 0 ≤ F x) (h : 0 < normalizedProduct (tests w i F) x) :
    0 < F x ∧
    log (normalizedProduct (tests w i F) x) =
      w.val.weight * log (F x) - vector S (x i) w +
      ∑ j, ∑ v, vector S (x j) v -
      Fintype.card d * ∑ v : S, v.val.weight * log (supNormAt v.val x) := by
  unfold normalizedProduct at *
  have hm := Finset.prod_ne_zero_iff.mp h.ne'
  have hf : 0 < F x := by
    refine hF.lt_of_ne fun he => ?_
    have hw := Finset.prod_ne_zero_iff.mp (hm w (Finset.mem_univ _)) i (Finset.mem_univ _)
    exact hw (by simp [tests, ← he, zero_rpow w.val.weight_pos.ne'])
  refine ⟨hf, ?_⟩
  let e := w.val.weight * log (F x) - vector S (x i) w
  have he (v : S) (j : d) :
      log ((tests w i F v x j / supNormAt v.val x) ^ v.val.weight) =
      (if v = w then if j = i then e else 0 else 0) + vector S (x j) v -
      v.val.weight * log (supNormAt v.val x) := by
    have hp : 0 < tests w i F v x j := by
      unfold tests
      split
      · exact hf
      · exact v.val.abv.pos (hxj j)
    have hq := supNormAt_pos v.val hx
    rw [log_rpow (div_pos hp hq), log_div hp.ne' hq.ne', mul_sub]
    by_cases hv : v = w
    · subst v
      by_cases hj : j = i
      · subst j
        simp [tests, e]
      · simp [tests, hj, vector]
    · simp [tests, hv, vector]
  rw [log_prod hm]
  simp_rw [fun v => log_prod (Finset.prod_ne_zero_iff.mp (hm v (Finset.mem_univ v))), he,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  rw [← Finset.mul_sum, Finset.sum_comm (f := fun v j => vector S (x j) v)]
  simp [e]

private theorem large_dimension {l : Filter ℕ} {x : ℕ → d → K} (hx : Escapes K x l)
    (hd : 2 ≤ Fintype.card d)
    (w : S) (σ : K →+* closureAt w.val.base) (hσ : ∀ x, ‖σ x‖ = w.val.abv x)
    (a : d → closureAt w.val.base) (ha : ∀ i, a i ∈ coeffFieldAt PeriodComplex w.val.base)
    (i : d) (hi : a i ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in l, 0 < ‖∑ j, a j * σ (x n j)‖ ∧
      ∀ c u : d → K, (∀ j, x n j = c j * u j) → (∀ j, Supported S (u j)) →
      vector S (x n i) w ≤ w.val.weight * log ‖∑ j, a j * σ (x n j)‖ +
        (Fintype.card d + 1 : ℝ) * (∑ j, height (c j)) + ε * projHt (x n) := by
  have : Nonempty d := ⟨i⟩
  let F : (d → K) → ℝ := fun z => ‖∑ j, a j * σ (z j)‖
  obtain ⟨U, hU, h⟩ := tests_conclusion hd w σ hσ a ha i hi ε hε
  filter_upwards [hx.avoids U hU, hx.eventually_ne, eventually_all.mpr hx.coord] with n hn hn' hj
  have hlo : exp (-(Fintype.card d + ε) * projHt (x n)) ≤
      normalizedProduct (tests w i F) (x n) := by
    by_contra! hlt
    obtain ⟨W, hw, hw'⟩ := h (x n) hn' hlt
    exact hn W hw hw'
  obtain ⟨hf, he⟩ := log_tests w i hn' hj F (norm_nonneg _) ((exp_pos _).trans_le hlo)
  have hl := log_le_log (exp_pos _) hlo
  rw [log_exp, he] at hl
  refine ⟨hf, fun c u hc hu => ?_⟩
  have heach : ∑ j, ∑ v, vector S (x n j) v ≤ ∑ j, height (c j) := by
    refine Finset.sum_le_sum fun j _ => ?_
    have hne : c j ≠ 0 := left_ne_zero_of_mul (hc j ▸ hj j : c j * u j ≠ 0)
    rw [hc, vector_mul S hne (hu j).ne]
    simp only [Pi.add_apply, Finset.sum_add_distrib, (hu j).sum, add_zero]
    exact sum_vector_le_height S _
  have hout := mul_le_mul_of_nonneg_left (projHt_outside hn' hc hu)
    (Nat.cast_nonneg (α := ℝ) (Fintype.card d))
  unfold F at hl
  linarith only [hl, heach, hout]

/-- Along a sequence escaping all fixed proper subspaces, a nonzero
linear form has essentially the size of every coordinate it uses,
up to the explicit cost of the factors `c` and an arbitrary loss `δ`. -/
theorem one_form {l : Filter ℕ} {x : ℕ → d → K} (hx : Escapes K x l)
    {t : ℕ → ℝ} (ht : Tendsto t l atTop)
    {B : ℝ} (hB : 0 < B) (hHt : ∀ᶠ n in l, projHt (x n) ≤ B * t n)
    (w : S) (σ : K →+* closureAt w.val.base) (hσ : ∀ x, ‖σ x‖ = w.val.abv x)
    (a : d → closureAt w.val.base) (ha : ∀ i, a i ∈ coeffFieldAt PeriodComplex w.val.base)
    (i : d) (hi : a i ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in l, 0 < ‖∑ j, a j * σ (x n j)‖ ∧
      ∀ c u : d → K, (∀ j, x n j = c j * u j) → (∀ j, Supported S (u j)) →
      vector S (x n i) w ≤ w.val.weight * log ‖∑ j, a j * σ (x n j)‖ +
        (Fintype.card d + 1 : ℝ) * (∑ j, height (c j)) + δ * t n := by
  by_cases hd : 2 ≤ Fintype.card d
  · have he := div_pos hδ hB
    filter_upwards [large_dimension hx hd w σ hσ a ha i hi he, hHt] with n hn h
    refine ⟨hn.1, fun c u hc hu => (hn.2 c u hc hu).trans (add_le_add_right ?_ _)⟩
    exact (mul_le_mul_of_nonneg_left h he.le).trans_eq (by field_simp)
  have : Subsingleton d := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  filter_upwards [hx.coord i, ht.eventually (eventually_ge_atTop
    (-(w.val.weight * log ‖a i‖) / δ))] with n hn ht'
  rw [Finset.sum_eq_single i (fun j _ h => (h (Subsingleton.elim j i)).elim)
    (fun h => (h (Finset.mem_univ _)).elim), norm_mul, hσ]
  have hi' := norm_pos_iff.mpr hi
  have hn' := w.val.abv.pos hn
  refine ⟨mul_pos hi' hn', fun c u _ _ => ?_⟩
  rw [log_mul hi'.ne' hn'.ne', vector]
  have hh : 0 ≤ (Fintype.card d + 1 : ℝ) * (∑ j, height (c j)) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => height_nonneg _)
  linarith only [(div_le_iff₀' hδ).mp ht', hh]

end TruthMines.LacunarySeries
