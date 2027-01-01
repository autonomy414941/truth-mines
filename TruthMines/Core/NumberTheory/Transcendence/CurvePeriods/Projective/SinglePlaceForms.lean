module

public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Geometry.MarkedHeights
public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Geometry.Escape
public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Projective.Spec
import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Projective.Descent
import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Geometry.Greedy
import TruthMines.Core.NumberTheory.Transcendence.Proofs.CurvePeriodSubspace

/-!
# A basis of linear forms at one place

We apply the projective subspace theorem for curve periods to simultaneous
changes of basis, counting the cost of each shared factor once. Replacing a
coordinate by a linear form at just one place and taking logarithms yields
a lower bound relative to that coordinate. The dimension enters the loss
only through the contributions from unmarked places.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.SinglePlaceForms

open TruthMines.Core.NumberTheory
open Arith Transcendence.CurvePeriods
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.MarkedHeights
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
  let b := Pi.basisFun F d
  have hb : b.repr a i ≠ 0 := by simpa [b] using h
  have hli := Tests.update_li b hb
  have he : ((1 : Matrix d d F).updateRow i a).row = Function.update (b : d → d → F) i a := by
    funext j k
    by_cases hj : j = i
    · subst j
      simp [Matrix.row_apply, Matrix.updateRow_self]
    · simp [Matrix.row_apply, Matrix.updateRow_ne hj, Function.update_of_ne hj,
        b, Pi.basisFun_apply, Pi.single_apply, Matrix.one_apply, eq_comm]
  rw [he]
  exact hli

/-- At `w`, replace all the coordinate tests at once. -/
private def tests (w : S) (F : (d → K) → d → ℝ) (v : S) (x : d → K) (j : d) :=
  if v = w then F x j else v.val.abv (x j)

private theorem tests_conclusion (hd : 2 ≤ Fintype.card d)
    (w : S) (σ : K →+* closureAt w.val.base) (hσ : ∀ x, ‖σ x‖ = w.val.abv x)
    (A : d → d → closureAt w.val.base) (hA : ∀ i j, A i j ∈ coeffFieldAt PeriodComplex w.val.base)
    (hi : LinearIndependent (closureAt w.val.base) A) :
    ProductConclusion S (tests w (fun x i => ‖∑ j, A i j * σ (x j)‖)) := by
  choose τ hτ using fun v : S => realize v.val
  let ρ := Function.update τ w σ
  have hρ : ∀ (v : S) x, ‖ρ v x‖ = v.val.abv x := by
    intro v
    by_cases h : v = w
    · subst v
      simpa only [ρ, Function.update_self] using hσ
    · simpa only [ρ, Function.update_of_ne h] using hτ v
  let M : ∀ v : S, Matrix d d (closureAt v.val.base) :=
    Function.update (fun _ => 1) w (Matrix.of A)
  have hM : ∀ v : S, LinearIndependent (closureAt v.val.base) (M v).row := by
    intro v
    by_cases h : v = w
    · subst v
      simp only [M, Function.update_self]
      exact hi
    · simp [M, Function.update_of_ne h, Matrix.linearIndependent_row_iff_isUnit]
  have hE : ∀ v j k, M v j k ∈ coeffFieldAt PeriodComplex v.val.base := by
    intro v j k
    by_cases h : v = w
    · subst v
      simpa only [M, Function.update_self, Matrix.of_apply] using hA j k
    · simp only [M, Function.update_of_ne h, Matrix.one_apply]
      split <;> simp
  have hproj := ProjectiveTheorem.assembled K S d hd ρ hρ M hM hE
  have he : (fun v x j => ‖(M v).mulVec (fun k => ρ v (x k)) j‖) =
      tests w (fun x i => ‖∑ j, A i j * σ (x j)‖) := by
    funext v x j
    by_cases h : v = w
    · subst v
      simp [M, ρ, tests, Matrix.mulVec, dotProduct]
    · simp [M, tests, hρ, h]
  rwa [he] at hproj

private theorem log_tests (w : S) {x : d → K} (hx : x ≠ 0) (hxj : ∀ j, x j ≠ 0)
    (F : (d → K) → d → ℝ) (hF : ∀ j, 0 ≤ F x j) (h : 0 < normalizedProduct (tests w F) x) :
    (∀ j, 0 < F x j) ∧
    log (normalizedProduct (tests w F) x) =
      (∑ j, (w.val.weight * log (F x j) - vector S (x j) w)) +
      ∑ j, ∑ v, vector S (x j) v -
      Fintype.card d * ∑ v : S, v.val.weight * log (supNormAt v.val x) := by
  unfold normalizedProduct at *
  have hm := Finset.prod_ne_zero_iff.mp h.ne'
  have hf (j : d) : 0 < F x j := by
    refine (hF j).lt_of_ne fun he => ?_
    have hw := Finset.prod_ne_zero_iff.mp (hm w (Finset.mem_univ _)) j (Finset.mem_univ _)
    exact hw (by simp [tests, ← he, zero_rpow w.val.weight_pos.ne'])
  refine ⟨hf, ?_⟩
  let e (j : d) := w.val.weight * log (F x j) - vector S (x j) w
  have he (v : S) (j : d) :
      log ((tests w F v x j / supNormAt v.val x) ^ v.val.weight) =
      (if v = w then e j else 0) + vector S (x j) v -
      v.val.weight * log (supNormAt v.val x) := by
    have hp : 0 < tests w F v x j := by
      unfold tests
      split
      · exact hf j
      · exact v.val.abv.pos (hxj j)
    have hq := supNormAt_pos v.val hx
    rw [log_rpow (div_pos hp hq), log_div hp.ne' hq.ne', mul_sub]
    by_cases hv : v = w
    · subst v
      simp [tests, e]
    · simp [tests, hv, vector, localSize]
  rw [log_prod hm]
  simp_rw [fun v => log_prod (Finset.prod_ne_zero_iff.mp (hm v (Finset.mem_univ v))), he,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  rw [← Finset.mul_sum, Finset.sum_comm (f := fun v j => vector S (x j) v),
    Finset.sum_comm (f := fun v j => if v = w then e j else 0)]
  simp [e, Finset.sum_sub_distrib]

/-- Joint logarithmic gain at a single place, retaining the exact
projective contribution from unmarked places. -/
theorem matrix_log (hd : 2 ≤ Fintype.card d) {l : Filter ℕ} {x : ℕ → d → K} (hx : Escapes K x l)
    {t : ℕ → ℝ}
    {B : ℝ} (hB : 0 < B) (hHt : ∀ᶠ n in l, projHt (x n) ≤ B * t n)
    (w : S) (σ : K →+* closureAt w.val.base) (hσ : ∀ x, ‖σ x‖ = w.val.abv x)
    (A : d → d → closureAt w.val.base) (hA : ∀ i j, A i j ∈ coeffFieldAt PeriodComplex w.val.base)
    (hi : LinearIndependent (closureAt w.val.base) A) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in l, (∀ i, 0 < ‖∑ j, A i j * σ (x n j)‖) ∧
      -(δ * t n) ≤
        (∑ i, (w.val.weight * log ‖∑ j, A i j * σ (x n j)‖ - vector S (x n i) w +
          ∑ v, vector S (x n i) v)) +
          Fintype.card d * (projHt (x n) -
            ∑ v : S, v.val.weight * log (supNormAt v.val (x n))) := by
  have : Nonempty d := Fintype.card_pos_iff.mp (by omega)
  let F : (d → K) → d → ℝ := fun z i => ‖∑ j, A i j * σ (z j)‖
  have hε := div_pos hδ hB
  obtain ⟨U, hU, h⟩ := tests_conclusion hd w σ hσ A hA hi _ hε
  filter_upwards [hx.avoids U hU, hx.eventually_ne, eventually_all.mpr hx.coord, hHt]
    with n hn hn' hj ht'
  have hlo : exp (-(Fintype.card d + δ / B) * projHt (x n)) ≤
      normalizedProduct (tests w F) (x n) := by
    by_contra! hlt
    obtain ⟨W, hw, hw'⟩ := h (x n) hn' hlt
    exact hn W hw hw'
  obtain ⟨hf, he⟩ := log_tests w hn' hj F (fun _ => norm_nonneg _) ((exp_pos _).trans_le hlo)
  have hl := log_le_log (exp_pos _) hlo
  rw [log_exp, he, Finset.sum_sub_distrib] at hl
  have hloss : δ / B * projHt (x n) ≤ δ * t n :=
    (mul_le_mul_of_nonneg_left ht' hε.le).trans_eq (by field_simp)
  refine ⟨hf, ?_⟩
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib]
  unfold F at hl
  linarith only [hl,hloss]

/-- Joint logarithmic gain at a single place. The projective contribution
outside the marked set is charged to the distinct factors indexed by `ι`. -/
theorem matrix_forms [Nonempty d] {l : Filter ℕ} {x : ℕ → d → K} (hx : Escapes K x l)
    {t : ℕ → ℝ} (ht : Tendsto t l atTop)
    {B : ℝ} (hB : 0 < B) (hHt : ∀ᶠ n in l, projHt (x n) ≤ B * t n)
    (w : S) (σ : K →+* closureAt w.val.base) (hσ : ∀ x, ‖σ x‖ = w.val.abv x)
    (A : d → d → closureAt w.val.base) (hA : ∀ i j, A i j ∈ coeffFieldAt PeriodComplex w.val.base)
    (hi : LinearIndependent (closureAt w.val.base) A) {δ : ℝ} (hδ : 0 < δ)
    (ι : Type) [Fintype ι] (a : d → ι) :
    ∀ᶠ n in l, (∀ i, 0 < ‖∑ j, A i j * σ (x n j)‖) ∧
      ∀ (c : ι → K) (u : d → K), (∀ j, x n j = c (a j) * u j) → (∀ j, Supported S (u j)) →
      (∑ j, vector S (x n j) w) - (∑ i, w.val.weight * log ‖∑ j, A i j * σ (x n j)‖) ≤
        (∑ j, height (c (a j))) + Fintype.card d * (∑ k, height (c k)) + δ * t n := by
  by_cases hd : 2 ≤ Fintype.card d
  case neg =>
    have : Subsingleton d := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    let i := Classical.arbitrary d
    let : Unique d := ⟨⟨i⟩,fun _ => Subsingleton.elim _ _⟩
    have hne : A i i ≠ 0 := by
      intro he
      apply hi.ne_zero i
      funext j
      rw [Subsingleton.elim j i]
      exact he
    filter_upwards [hx.coord i, ht.eventually (eventually_ge_atTop
      (-(w.val.weight * log ‖A i i‖) / δ))] with n hn ht'
    have hne' := norm_pos_iff.mpr hne
    have hn' := w.val.abv.pos hn
    simp only [Fintype.sum_unique, show (default : d) = i from rfl, norm_mul, hσ]
    refine ⟨fun j => ?_, fun c u _ _ => ?_⟩
    · rw [Subsingleton.elim j i]
      exact mul_pos hne' hn'
    rw [log_mul hne'.ne' hn'.ne', vector, localSize]
    have hh : 0 ≤ (Fintype.card d : ℝ) * (∑ k, height (c k)) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => height_nonneg _)
    linarith only [(div_le_iff₀' hδ).mp ht', hh, height_nonneg (c (a i))]
  filter_upwards [matrix_log hd hx hB hHt w σ hσ A hA hi hδ, hx.eventually_ne,
    eventually_all.mpr hx.coord] with n hh hn' hj
  obtain ⟨hf,hl⟩ := hh
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib] at hl
  refine ⟨hf, fun c u hc hu => ?_⟩
  have heach : ∑ j, ∑ v, vector S (x n j) v ≤ ∑ j, height (c (a j)) := by
    refine Finset.sum_le_sum fun j _ => ?_
    have hne : c (a j) ≠ 0 := left_ne_zero_of_mul (hc j ▸ hj j : c (a j) * u j ≠ 0)
    rw [hc, vector_mul S hne (hu j).ne]
    simp only [Pi.add_apply, Finset.sum_add_distrib, (hu j).sum, add_zero]
    exact sum_vector_le_height S _
  have hout := mul_le_mul_of_nonneg_left (projHt_outside_factors hn' a hc hu)
    (Nat.cast_nonneg (α := ℝ) (Fintype.card d))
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
  have : Nonempty d := ⟨i⟩
  let A := ((1 : Matrix d d _).updateRow i a).row
  have hA (j k) : A j k ∈ coeffFieldAt PeriodComplex w.val.base := by
    by_cases hj : j = i
    · subst j
      simpa [A] using ha k
    · simp only [A, Matrix.row_apply, Matrix.updateRow_ne hj, Matrix.one_apply]
      split <;> simp
  filter_upwards [matrix_forms hx ht hB hHt w σ hσ A hA (update_li hi) hδ d id]
    with n hn
  refine ⟨by simpa [A] using hn.1 i, fun c u hc hu => ?_⟩
  have h := hn.2 c u hc hu
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i] at h
  · simp only [id_eq, A, Matrix.row_apply, Matrix.updateRow_self] at h
    linarith only [h]
  · intro j _ hj
    simp [A, Matrix.updateRow_ne hj, Matrix.one_apply, hσ, vector, localSize]
  · simp

end TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.SinglePlaceForms
