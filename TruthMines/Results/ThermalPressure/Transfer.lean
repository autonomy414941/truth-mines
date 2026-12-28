module

public import TruthMines.Results.ThermalPressure.Entropy
public import TruthMines.Results.ThermalPressure.Data

/-!
# Thermal weights under local errors and changes of time separation
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.ThermalPressure

open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open scoped InnerProductSpace ComplexConjugate

/-!
## Measuring a portion of the spectral transitions
-/

section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (T : ThermalTransfer H) {p : ℕ}

/-- Retain an arbitrary family of ordered spectral transitions. -/
def portion (p : ℕ) (P : T.Index × T.Index → Prop) [DecidablePred P]
    (A : H →L[ℂ] H) : ℝ :=
  ∑' ij, if P ij then T.weight p 0 0 A ij else 0

variable (P : T.Index × T.Index → Prop) [DecidablePred P]

theorem portion_sum (hp : 0 < p) (A : H →L[ℂ] H) :
    HasSum (fun ij => if P ij then T.weight p 0 0 A ij else 0) (portion T p P A) := by
  refine Summable.hasSum (Summable.of_nonneg_of_le (fun ij => ?_) (fun ij => ?_)
    (thermalSq_weights T hp A).summable)
  · split
    · exact T.weight_nonneg hp 0 0 A ij
    · exact le_rfl
  · split
    · exact le_rfl
    · exact T.weight_nonneg hp 0 0 A ij

theorem portion_nonneg (hp : 0 < p) (A : H →L[ℂ] H) : 0 ≤ portion T p P A := by
  unfold portion
  refine tsum_nonneg fun i => ?_
  split
  · exact T.weight_nonneg hp 0 0 A i
  · exact le_rfl

theorem portion_le (hp : 0 < p) (A : H →L[ℂ] H) :
    portion T p P A ≤ thermalSq T p A := by
  refine hasSum_le (fun i => ?_) (portion_sum T P hp A) (thermalSq_weights T hp A)
  split
  · exact le_rfl
  · exact T.weight_nonneg hp 0 0 A i

theorem portion_mono {Q : T.Index × T.Index → Prop} [DecidablePred Q]
    (h : ∀ i, P i → Q i) (hp : 0 < p) (A : H →L[ℂ] H) :
    portion T p P A ≤ portion T p Q A := by
  refine hasSum_le (fun i => ?_) (portion_sum T P hp A) (portion_sum T Q hp A)
  by_cases hi : P i
  · simp only [ite_eq_left hi, ite_eq_left (h i hi), le_refl]
  rw [ite_eq_right hi]
  split
  · exact T.weight_nonneg hp 0 0 A i
  · exact le_rfl

theorem portion_add (hp : 0 < p) (A B : H →L[ℂ] H) {u : ℝ} (hu : 0 < u) :
    portion T p P (A+B) ≤ (1+u) * portion T p P A + (1+u⁻¹) * thermalSq T p B := by
  refine hasSum_le (fun ij => ?_) (portion_sum T P hp _)
    (((portion_sum T P hp A).mul_left (1+u)).add ((thermalSq_weights T hp B).mul_left (1+u⁻¹)))
  split
  · simp only [ThermalTransfer.weight, mul_zero, add_zero, Nat.sub_zero, pow_zero, mul_one,
      add_apply, inner_add_right]
    rw [mul_left_comm (1+u), mul_left_comm (1+u⁻¹), ← mul_add]
    exact mul_le_mul_of_nonneg_left (triangle_sq _ _ hu) (T.mass_nonneg hp _)
  rw [mul_zero, zero_add]
  exact mul_nonneg (by positivity) (T.weight_nonneg hp 0 0 B ij)

theorem portion_scale (hp : 0 < p) (c : ℂ) (A : H →L[ℂ] H) :
    portion T p P (c • A) = ‖c‖^2 * portion T p P A := by
  refine (portion_sum T P hp _).unique
    (((portion_sum T P hp A).mul_left (‖c‖^2)).congr_fun fun ij => ?_)
  split
  · simp only [ThermalTransfer.weight, smul_apply, inner_smul_right, norm_mul]
    ring
  rw [mul_zero]

theorem thermalSq_scale (hp : 0 < p) (c : ℂ) (A : H →L[ℂ] H) :
    thermalSq T p (c • A) = ‖c‖^2 * thermalSq T p A := by
  refine (thermalSq_sum T hp _).unique
    (((thermalSq_sum T hp A).mul_left (‖c‖^2)).congr_fun fun i => ?_)
  simp only [smul_apply, norm_smul]
  ring

end

/-!
## Controlling band and total mass after a transfer step
-/

section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (T : ThermalTransfer H) {p : ℕ}

/-- Absolute value of an entry. The first index is the source. -/
def entry (A : H →L[ℂ] H) (z : T.Index × T.Index) : ℝ :=
  ‖⟪T.basis z.2, A (T.basis z.1)⟫_ℂ‖

theorem entry_nonneg (A : H →L[ℂ] H) (z : T.Index × T.Index) :
    0 ≤ entry T A z := norm_nonneg _

theorem entry_star (A : H →L[ℂ] H) (z : T.Index × T.Index) :
    entry T (star A) z.swap = entry T A z := by
  simp only [entry, Prod.fst_swap, Prod.snd_swap, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]
  exact norm_inner_symm _ _

theorem weight_eq (p : ℕ) (A : H →L[ℂ] H) (z : T.Index × T.Index) :
    T.weight p 0 0 A z = T.value z.1 ^ p / T.Z p * entry T A z ^ 2 := by
  simp only [ThermalTransfer.weight, entry, mul_zero, add_zero, Nat.sub_zero, pow_zero, mul_one]

theorem shift_entry {A B : H →L[ℂ] H} (h : A * T.op = T.op * B) (z : T.Index × T.Index) :
    T.value z.1 * entry T A z = T.value z.2 * entry T B z := by
  have he := congrArg (fun F : H →L[ℂ] H => ‖⟪T.basis z.2, F (T.basis z.1)⟫_ℂ‖) h
  simp only [mul_apply_eq_comp, T.eigen, map_smul, inner_smul_right,
    ← T.positive.inner_left_eq_inner_right (T.basis z.2) (B (T.basis z.1)),
    inner_smul_left, Complex.conj_ofReal, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (T.nonneg _)] at he
  exact he

theorem shift_star {A B : H →L[ℂ] H} (h : A * T.op = T.op * B) :
    star B * T.op = T.op * star A := by
  have hs : star T.op = T.op := T.positive.isSelfAdjoint
  have e := congrArg star h.symm
  rw [star_mul T.op B, star_mul A T.op, hs] at e
  exact e

theorem shift_portion (hp : 0 < p) {A B : H →L[ℂ] H} (h : A * T.op = T.op * B)
    (P : T.Index × T.Index → Prop) [DecidablePred P] {q : ℝ}
    (hq : ∀ z, P z → T.value z.2 ≤ q * T.value z.1) :
    portion T p P A ≤ q^2 * portion T p P B := by
  refine hasSum_le (fun z => ?_) (portion_sum T P hp _)
    ((portion_sum T P hp B).mul_left (q^2))
  split
  next hz =>
    rw [weight_eq, weight_eq]
    rcases (T.nonneg z.1).eq_or_lt with hi|hi
    · simp only [← hi, zero_pow hp.ne', zero_div, zero_mul, mul_zero, le_refl]
    have h1 : entry T A z ≤ q * entry T B z := by
      apply le_of_mul_le_mul_left _ hi
      rw [shift_entry T h, ← mul_assoc, mul_comm (T.value z.1)]
      exact mul_le_mul_of_nonneg_right (hq z hz) (entry_nonneg T B _)
    rw [mul_left_comm (q^2), ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (entry_nonneg T A _) h1 _)
      (T.mass_nonneg hp _)
  rw [mul_zero]

private lemma tail_algebra {a b c x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c)
    (he : a*x = b*y) (hp : 2 ≤ p) :
    a^p * x^2 ≤ c^2 * (a^p * y^2) + c⁻¹^(p-2) * (b^p * y^2) := by
  have hpow : a^p * x^2 = a^(p-2) * (b*y)^2 := by
    rw [← he, mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hp]
  rw [hpow]
  rcases le_total b (c*a) with h|h
  · apply le_add_of_le_of_nonneg _ (by positivity)
    rw [mul_pow]
    apply (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb h 2) (sq_nonneg y))
      (pow_nonneg ha (p-2))).trans_eq
    rw [mul_pow, ← mul_assoc, mul_left_comm _ (c^2), ← pow_add, Nat.sub_add_cancel hp]
    ring
  apply le_add_of_nonneg_of_le (by positivity)
  have h1 : a ≤ c⁻¹*b := by rwa [le_inv_mul_iff₀ hc]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha h1 (p-2)) (sq_nonneg _)).trans_eq ?_
  rw [mul_pow, mul_pow, mul_assoc, ← mul_assoc (b ^ (p-2)), ← pow_add, Nat.sub_add_cancel hp]

/-- An operator transported in the other direction may amplify the high
ratios. Their contribution to its squared norm is exponentially small
in the period, with a cost involving only the transported test. -/
theorem shift_bound (hp : 2 ≤ p) {A B : H →L[ℂ] H} (h : A * T.op = T.op * B)
    {c : ℝ} (hc : 0 < c) :
    thermalSq T p A ≤ c^2 * thermalSq T p B + c⁻¹^(p-2) * ‖B‖^2 := by
  have hp' : 0 < p := by omega
  have hz := T.pos p hp'
  have hr := (Equiv.prodComm T.Index T.Index).hasSum_iff.mpr (thermalSq_weights T hp' (star B))
  have hh : thermalSq T p A ≤ c^2 * thermalSq T p B + c⁻¹^(p-2) * thermalSq T p (star B) := by
    refine hasSum_le (fun z => ?_) (thermalSq_weights T hp' _)
      (((thermalSq_weights T hp' B).mul_left (c^2)).add (hr.mul_left (c⁻¹^(p-2))))
    simp only [Function.comp_apply, Equiv.prodComm_apply, weight_eq, entry_star, Prod.fst_swap]
    have h1 := tail_algebra (T.nonneg _) (T.nonneg _) hc (shift_entry T h z) hp
    field_simp
    apply h1.trans_eq
    rw [one_div]
    ring
  apply hh.trans
  have hb := thermalSq_le T hp' (star B)
  rw [norm_star] at hb
  exact add_le_add_right (mul_le_mul_of_nonneg_left hb (by positivity)) _

end

/-!
## Localizing the fluctuation in a transfer-ratio interval
-/

section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (T : ThermalTransfer H) {p : ℕ}

variable (r q : ℝ)

/-- The low-ratio tail. It includes transitions with zero target value. -/
def below (p : ℕ) (r : ℝ) (A : H →L[ℂ] H) : ℝ :=
  portion T p (fun z => T.value z.2 < r * T.value z.1) A

theorem interval_sum (hp : 0 < p) (A : H →L[ℂ] H) :
    HasSum (fun z : T.Index × T.Index => if r * T.value z.1 ≤ T.value z.2 ∧
      T.value z.2 ≤ q * T.value z.1 then T.weight p 0 0 A z else 0)
      (intervalMass T p r q A) :=
  portion_sum T _ hp A

private theorem weight_one_le (hp : 1 < p) (A : H →L[ℂ] H) (z : T.Index × T.Index)
    (h : q * T.value z.1 ≤ T.value z.2) :
    q * T.weight p 0 0 A z ≤ T.weight p 0 1 A z := by
  have hz := T.pos p (by omega)
  simp only [ThermalTransfer.weight, zero_add, mul_zero, add_zero, pow_zero, pow_one,
    Nat.sub_zero, mul_one]
  apply le_of_mul_le_mul_right _ hz
  field_simp
  have hh := mul_le_mul_of_nonneg_left h (pow_nonneg (T.nonneg z.1) (p-1))
  have he : T.value z.1 ^ p = T.value z.1 ^ (p-1) * T.value z.1 := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ p)]
  rw [he]
  linarith [mul_le_mul_of_nonneg_right hh
    (sq_nonneg ‖⟪T.basis z.2, A (T.basis z.1)⟫_ℂ‖)]

/-- The adjacent-time fluctuation forces mass away from ratio one.
Only transitions below r remain to be estimated. -/
theorem interval_lower (hp : 1 < p) (hq : q ≤ 1) (A : H →L[ℂ] H) (hn : ‖A‖ ≤ 1) :
    thermalSq T p A - (T.pair p 0 1 A).re ≤
      1 - q + intervalMass T p r q A + below T p r A := by
  have hp' : 0 < p := by omega
  have h0 := thermalSq_weights T hp' A
  have h1 := (T.lehmann (p := p) (w := 0) (n := 1) (by omega) A).1
  have h2 := interval_sum T r q hp' A
  have h3 := portion_sum T (fun z => T.value z.2 < r * T.value z.1) hp' A
  have ht : q * thermalSq T p A ≤ (T.pair p 0 1 A).re +
      intervalMass T p r q A + below T p r A := by
    refine hasSum_le (fun z => ?_) (h0.mul_left q) ((h1.add h2).add h3)
    have h : (0:ℝ) ≤ T.weight p 0 0 A z := T.weight_nonneg hp' 0 0 A z
    have h' : (0:ℝ) ≤ T.weight p 0 1 A z := T.weight_nonneg hp' 0 1 A z
    have hq' := mul_le_mul_of_nonneg_right hq h
    rcases lt_or_ge (T.value z.2) (r * T.value z.1) with hl|hl
    · rw [ite_eq_left hl, ite_eq_right (not_and_of_not_left _ hl.not_ge)]
      linarith
    rw [ite_eq_right hl.not_gt]
    by_cases hu : T.value z.2 ≤ q * T.value z.1
    · rw [ite_eq_left (And.intro hl hu)]
      linarith
    rw [ite_eq_right (not_and_of_not_right _ hu), add_zero, add_zero]
    exact weight_one_le T q hp A z (le_of_not_ge hu)
  have hh := (thermalSq_le T hp' A).trans (pow_le_one₀ (norm_nonneg A) hn)
  linarith [mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hh)]

end

/-!
## Charging a family of uniformly bounded forward images
-/

section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (T : ThermalTransfer H) {p : ℕ}

variable {Z : Type*} {t m : ℕ} {M r η : ℝ}

private theorem contraction {B : H →L[ℂ] H} (hm : 0 < M) (hb : ‖B‖ ≤ M) :
    ‖(↑(M⁻¹) : ℂ) • star B‖ ≤ 1 := by
  rw [norm_smul, norm_star, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    inv_mul_le_iff₀ hm, mul_one]
  exact hb

private theorem normalize (hp : 0 < p) (hm : 0 < M) (B : H →L[ℂ] H) (r η : ℝ) :
    let C := (↑(M⁻¹) : ℂ) • star B
    band T p r C - 2 * reverseMass T p C - M⁻¹^2 * η =
      M⁻¹^2 * (band T p r (star B) - 2 * thermalSq T p B - η) := by
  let P (z : T.Index × T.Index) := r * T.value z.1 ≤ T.value z.2
  change portion T p P ((↑(M⁻¹) : ℂ) • star B) -
      2 * thermalSq T p (star ((↑(M⁻¹) : ℂ) • star B)) - _ =
    M⁻¹^2 * (portion T p P (star B) - 2 * thermalSq T p B - η)
  rw [portion_scale T _ hp, star_smul, star_star, thermalSq_scale T hp,
    norm_star, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  ring

omit [CompleteSpace H] in
private theorem scale_commute (A B : H →L[ℂ] H) (h : Commute A B) (a b : ℂ) :
    Commute (a • A) (b • B) := by
  rw [Commute, SemiconjBy, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
    mul_smul_comm, h.eq, smul_comm]

/-- Apply the entropy estimate to the adjoints of bounded forward images. -/
theorem bounded_cost (ht : 0 < t) (hp : t < 2*m) (hr : 0 ≤ r) (he : 0 ≤ η)
    (hm : 0 < M) (W : Z → H →L[ℂ] H) (hw : ∀ z, ‖W z‖ ≤ M) (s : Finset Z)
    (hc : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      Commute (star (W i)) (star (W j)) ∧ Commute (star (W i)) (W j)) :
    r^(2*m) * (∑ z ∈ s, (band T (2*m) r (star (W z)) - 2 * thermalSq T (2*m) (W z) - η)) *
      (M⁻¹^2 * η * M⁻¹^2) ≤ 2048 * thermalCost T t (2*m) := by
  let A := fun z => (↑(M⁻¹) : ℂ) • star (W z)
  have ha : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      Commute (A i) (A j) ∧ Commute (A i) (star (A j)) := by
    intro i hi j hj hij
    obtain ⟨ha,hb⟩ := hc i hi j hj hij
    unfold A
    rw [star_smul, star_star]
    exact ⟨scale_commute _ _ ha _ _, scale_commute _ _ hb _ _⟩
  have h := band_cost T ht hp hr (mul_nonneg (sq_nonneg M⁻¹) he) A
    (fun z => contraction hm (hw z)) s ha
  simp only [A, normalize T (ht.trans hp) hm, ← Finset.mul_sum] at h
  apply le_of_eq_of_le _ h
  ring

end

/-!
## The change in spectral weights under one approximate step
-/

section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (T : ThermalTransfer H) {p : ℕ}

variable {F D Z : H →L[ℂ] H} {ε u : ℝ}

/-- A better approximation of the inverse transfer can cost arbitrarily
much in operator norm. That norm does not enter this inequality. -/
theorem step_band (hp : 0 < p) (h : D * T.op = T.op * Z)
    (hz : thermalSq T p (star (Z-F)) ≤ ε) (P : T.Index × T.Index → Prop)
    [DecidablePred P] {q : ℝ} (hq : ∀ z, P z → T.value z.2 ≤ q * T.value z.1) (hu : 0 < u) :
    portion T p P (star F) ≤ (1+u)*q^2 * portion T p P (star D) + (1+u⁻¹)*ε := by
  have he : star F = star Z + -(star (Z-F)) := by
    rw [star_sub]
    abel
  rw [he, mul_assoc]
  apply (portion_add T P hp _ _ hu).trans
  rw [thermalSq_neg T hp]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (shift_portion T hp (shift_star T h) P hq) (by positivity))
    (mul_le_mul_of_nonneg_left hz (by positivity))

/-- Only the regularized operator Z is needed in the last term. -/
theorem step_total (hp : 2 ≤ p) (h : D * T.op = T.op * Z)
    (hz : thermalSq T p (Z-F) ≤ ε) {M : ℝ} (hm : ‖Z‖ ≤ M) (hu : 0 < u) :
    thermalSq T p D ≤ (1+u)^3 * thermalSq T p F +
      ((1+u)^2*(1+u⁻¹)*ε + (1+u)⁻¹^(p-2)*M^2) := by
  have h0 : 0 < p := by omega
  have he := thermalSq_add T h0 F (Z-F) hu
  rw [show F + (Z-F) = Z by abel] at he
  apply (shift_bound T hp h (show 0 < 1+u by positivity)).trans
  have ht := mul_le_mul_of_nonneg_left
    (he.trans (add_le_add_right (mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ 1+u⁻¹)) _))
    (sq_nonneg (1+u))
  exact (add_le_add ht (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg Z) hm 2) (by positivity))).trans_eq (by ring)

theorem step_below (hp : 0 < p) (h : D * T.op = T.op * Z)
    (hz : thermalSq T p (star (Z-F)) ≤ ε) {M : ℝ} (hm : ‖D‖ ≤ M) (r : ℝ) :
    below T p r (star F) ≤ 2*r^2 * M^2 + 2*ε := by
  let P (z : T.Index × T.Index) := T.value z.2 < r * T.value z.1
  have hq (z) (hz' : P z) : T.value z.2 ≤ r * T.value z.1 := le_of_lt hz'
  have hm' : portion T p P (star D) ≤ M^2 := by
    apply (portion_le T P hp _).trans
    apply (thermalSq_le T hp _).trans
    rw [norm_star]
    exact pow_le_pow_left₀ (norm_nonneg D) hm 2
  have ht := step_band T hp h hz P hq one_pos
  rw [inv_one, one_add_one_eq_two] at ht
  exact ht.trans (add_le_add_left (mul_le_mul_of_nonneg_left hm' (by positivity)) _)

end

/-!
## A transfer band from two delayed moments
-/

section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (T : ThermalTransfer H) {p : ℕ}

private theorem ratio_difference {x r q : ℝ} (hx : 0 ≤ x) (hr : 0 ≤ r) (hq : 0 ≤ q)
    (h : q ≤ 1) (n k : ℕ) :
    x^n - x^(n+k) ≤ (r^n + (1-q^k)) + if r ≤ x ∧ x ≤ q then 1 else 0 := by
  have hq' := pow_le_one₀ hq h (n := k)
  have hr' := pow_nonneg hr n
  have hx' := pow_nonneg hx (n+k)
  by_cases hb : r ≤ x ∧ x ≤ q
  · rw [ite_eq_left hb]
    linarith [pow_le_one₀ hx (hb.2.trans h) (n := n)]
  rw [ite_eq_right hb, add_zero, pow_add]
  rcases le_total x r with hl|hl
  · rw [← pow_add]
    linarith [pow_le_pow_left₀ hx hl n]
  have hu := lt_of_not_ge fun hxq => hb ⟨hl,hxq⟩
  rcases le_total x 1 with h1|h1
  · have hp := mul_le_mul (pow_le_one₀ hx h1 (n := n))
      (sub_le_sub_left (pow_le_pow_left₀ hq hu.le k) 1)
      (sub_nonneg.mpr (pow_le_one₀ hx h1)) zero_le_one
    linarith
  linarith [mul_le_mul_of_nonneg_left (one_le_pow₀ (n := k) h1) (pow_nonneg hx n)]

private theorem delay_weight (A : H →L[ℂ] H) (z : T.Index × T.Index) {n : ℕ}
    (hn : n < p) :
    T.weight p 0 n A z = (T.value z.2 / T.value z.1)^n * T.weight p 0 0 A z := by
  simp only [ThermalTransfer.weight, mul_zero, zero_add, Nat.sub_zero, pow_zero, mul_one]
  rcases (T.nonneg z.1).eq_or_lt with hz|hz
  · simp only [← hz, zero_pow (by omega : p-n ≠ 0), zero_pow (by omega : p ≠ 0),
      zero_mul, zero_div, mul_zero]
  rw [show T.value z.1^p = T.value z.1^(p-n)*T.value z.1^n by
    rw [← pow_add, Nat.sub_add_cancel hn.le]]
  have hp := T.pos p (by omega)
  rw [div_pow]
  field_simp

/-- Positive spectral weight above r is necessary to sustain a delayed
difference. Ratios greater than one are allowed and contribute with a
favorable sign. -/
theorem delayed_difference {n k : ℕ} (hn : n+k < p) {r q : ℝ}
    (hr : 0 ≤ r) (hq : 0 ≤ q) (h : q ≤ 1) (A : H →L[ℂ] H) (ha : ‖A‖ ≤ 1) :
    (T.pair p 0 n A).re - (T.pair p 0 (n+k) A).re ≤
      (r^n + (1-q^k)) + intervalMass T p r q A := by
  have hp : 0 < p := by omega
  have hb : thermalSq T p A ≤ 1 :=
    (thermalSq_le T hp A).trans (pow_le_one₀ (norm_nonneg A) ha)
  have h0 : 0 ≤ r^n + (1-q^k) :=
    add_nonneg (pow_nonneg hr n) (sub_nonneg.mpr (pow_le_one₀ hq h))
  refine le_trans ?_ (add_le_add_left ((mul_le_mul_of_nonneg_left hb h0).trans_eq (mul_one _)) _)
  refine hasSum_le (fun z => ?_)
    (((T.lehmann (p := p) (w := 0) (n := n) (by omega) A).1).sub
      (T.lehmann (p := p) (w := 0) (n := n+k) (by omega) A).1)
    (((thermalSq_weights T hp A).mul_left (r^n + (1-q^k))).add (interval_sum T r q hp A))
  rw [delay_weight T A z (by omega : n < p), delay_weight T A z hn, ← sub_mul]
  have hw : (0 : ℝ) ≤ T.weight p 0 0 A z := T.weight_nonneg hp _ _ _ z
  rcases (T.nonneg z.1).eq_or_lt with hz|hz
  · have he : T.weight p 0 0 A z = 0 := by
      rw [weight_eq, ← hz, zero_pow hp.ne', zero_div, zero_mul]
    simp [he]
  have hx := div_nonneg (T.nonneg z.2) hz.le
  have hh := mul_le_mul_of_nonneg_right (ratio_difference hx hr hq h n k) hw
  simpa only [add_mul, ite_mul, one_mul, zero_mul, le_div_iff₀ hz, div_le_iff₀ hz] using hh

end

end TruthMines.ThermalPressure
