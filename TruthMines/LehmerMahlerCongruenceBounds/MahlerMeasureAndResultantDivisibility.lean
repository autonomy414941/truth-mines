import Mathlib.Analysis.Complex.AbsMax
import Mathlib.NumberTheory.MahlerMeasure
import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-!
# Canonical Mahler Measure, Maximum-Modulus Growth, and Modulo-`m` Resultant Divisibility

This module develops the foundational pure-kernel Lean 4 bridge between Mathlib's canonical
complex Mahler measure `Polynomial.mahlerMeasure` (`Mathlib.Analysis.Polynomial.MahlerMeasure` and
`Mathlib.NumberTheory.MahlerMeasure`) and Mathlib's Sylvester resultant `Polynomial.resultant`
(`Mathlib.RingTheory.Polynomial.Resultant.Basic`) for congruence-constrained Lehmer problems.

## Main definitions
* `intMahlerMeasure`: the canonical Mahler measure `(P.map (Int.castRingHom ℂ)).mahlerMeasure`
  of an integer polynomial `P : ℤ[X]`.
* `IsReciprocalIntPoly`, `HasNoCyclotomicFactor`, `IsLehmerCandidate`: monic, irreducible,
  reciprocal, non-cyclotomic integer polynomials of positive even degree.
* `InSingleResidueClass`, `InAlternatingResidueClass`: the congruence classes `𝒫_{m, r}` and
  `𝒫_{m, a, b}` studied by Borwein–Dobrowolski–Mossinghoff (2007) and Jha–Thangadurai
  (`arXiv:2610.33631v1`, October 2026).

## Main results
* `IsLehmerCandidate.one_lt_intMahlerMeasure`: Kronecker's strict gap `1 < intMahlerMeasure P`
  for every `IsLehmerCandidate P`.
* `eval_norm_le_unitCircle_sup_mul_max_pow`: maximum-modulus polynomial growth bound
  `‖H.eval α‖ ≤ B * (max 1 ‖α‖) ^ h` from the unit-circle supremum `sup_{‖z‖=1} ‖H(z)‖ ≤ B`.
* `abs_resultant_le_sup_pow_mul_intMahlerMeasure_pow`: canonical resultant–Mahler measure
  inequality `|Res(P, H)| ≤ B ^ (deg P) * M(P) ^ h`.
* `pow_dvd_resultant_of_mod_mul`: Sylvester resultant divisibility `m ^ (deg P) ∣ Res(P, H)`
  under `H ≡ M * P (mod m)` with `deg M + deg P ≤ h`.
* `resultant_ne_zero_of_cyclotomic_roots`: nonvanishing `Res(P, H) ≠ 0` whenever all complex
  roots of `H` are roots of unity.
-/

set_option autoImplicit false

namespace TruthMines.LehmerMahlerCongruenceBounds

open Polynomial

/-- The canonical complex Mahler measure of an integer polynomial `P : ℤ[X]`. -/
noncomputable def intMahlerMeasure (P : ℤ[X]) : ℝ :=
  (P.map (Int.castRingHom ℂ)).mahlerMeasure

/-- `P : ℤ[X]` is reciprocal if its coefficients satisfy `coeff j = coeff (natDegree - j)`
for all `0 ≤ j ≤ natDegree`. -/
def IsReciprocalIntPoly (P : ℤ[X]) : Prop :=
  ∀ j : ℕ, j ≤ P.natDegree → P.coeff j = P.coeff (P.natDegree - j)

/-- `P : ℤ[X]` has no cyclotomic factor over `ℤ`. -/
def HasNoCyclotomicFactor (P : ℤ[X]) : Prop :=
  ∀ n : ℕ, 0 < n → ¬ cyclotomic n ℤ ∣ P

/-- A monic, irreducible, reciprocal, non-cyclotomic integer polynomial of even degree `d ≥ 2`. -/
structure IsLehmerCandidate (P : ℤ[X]) : Prop where
  monic : P.Monic
  irreducible : Irreducible P
  reciprocal : IsReciprocalIntPoly P
  noCyclotomic : HasNoCyclotomicFactor P
  evenDeg : Even P.natDegree
  twoLeDeg : 1 + 1 ≤ P.natDegree

/-- Single interior-coefficient congruence class `𝒫_{m, r}`: all interior coefficients `coeff j`
(`1 ≤ j < deg P`) are congruent to `r` modulo `m`. -/
def InSingleResidueClass (m r : ℤ) (P : ℤ[X]) : Prop :=
  IsLehmerCandidate P ∧
    ∀ j : ℕ, 1 ≤ j → j < P.natDegree → m ∣ (P.coeff j - r)

/-- Two-class alternating interior-coefficient congruence class `𝒫_{m, a, b}`: odd-indexed
interior coefficients are `≡ a (mod m)` and even-indexed interior coefficients are `≡ b (mod m)`. -/
def InAlternatingResidueClass (m a b : ℤ) (P : ℤ[X]) : Prop :=
  IsLehmerCandidate P ∧
    (∀ j : ℕ, 1 ≤ j → j < P.natDegree → Odd j → m ∣ (P.coeff j - a)) ∧
    (∀ j : ℕ, 1 ≤ j → j < P.natDegree → Even j → m ∣ (P.coeff j - b))

namespace IsLehmerCandidate

lemma ne_zero {P : ℤ[X]} (hP : IsLehmerCandidate P) : P ≠ 0 :=
  hP.monic.ne_zero

lemma coeff_zero_eq_one {P : ℤ[X]} (hP : IsLehmerCandidate P) : P.coeff 0 = 1 := by
  have hrec := hP.reciprocal 0 (Nat.zero_le _)
  simpa [Nat.sub_zero, Polynomial.coeff_natDegree, hP.monic.leadingCoeff] using hrec

lemma not_X_dvd {P : ℤ[X]} (hP : IsLehmerCandidate P) : ¬ (X : ℤ[X]) ∣ P := by
  rw [X_dvd_iff, hP.coeff_zero_eq_one]
  exact one_ne_zero

lemma degree_ne_zero {P : ℤ[X]} (hP : IsLehmerCandidate P) : P.degree ≠ 0 := by
  intro hdeg
  have hnd : P.natDegree = 0 := natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq hdeg)
  have := hP.twoLeDeg
  omega

/-- Kronecker's theorem gives `1 < M(P)` for every `IsLehmerCandidate P`. -/
theorem one_lt_intMahlerMeasure {P : ℤ[X]} (hP : IsLehmerCandidate P) :
    1 < intMahlerMeasure P := by
  have hle : 1 ≤ intMahlerMeasure P :=
    Polynomial.one_le_mahlerMeasure_of_ne_zero hP.ne_zero
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact hlt
  · exfalso
    obtain ⟨n, hn, hdvd⟩ :=
      Polynomial.cyclotomic_dvd_of_mahlerMeasure_eq_one heq.symm hP.not_X_dvd hP.degree_ne_zero
    exact hP.noCyclotomic n hn hdvd

lemma intMahlerMeasure_pos {P : ℤ[X]} (hP : IsLehmerCandidate P) :
    0 < intMahlerMeasure P :=
  zero_lt_one.trans hP.one_lt_intMahlerMeasure

end IsLehmerCandidate

lemma intMahlerMeasure_mul (P Q : ℤ[X]) :
    intMahlerMeasure (P * Q) = intMahlerMeasure P * intMahlerMeasure Q := by
  simp [intMahlerMeasure, Polynomial.map_mul, Polynomial.mahlerMeasure_mul]

lemma intMahlerMeasure_eq_prod_roots_of_monic {P : ℤ[X]} (hP : P.Monic) :
    intMahlerMeasure P =
      (((P.map (Int.castRingHom ℂ)).roots).map (fun a : ℂ ↦ max 1 ‖a‖)).prod := by
  have hPmap : (P.map (Int.castRingHom ℂ)).Monic := hP.map (Int.castRingHom ℂ)
  rw [intMahlerMeasure, Polynomial.mahlerMeasure_eq_leadingCoeff_mul_prod_roots,
    hPmap.leadingCoeff, norm_one, one_mul]

/-! ## Maximum-modulus polynomial growth bound -/

/-- By the complex maximum modulus principle on the open unit disk, a complex polynomial bounded
by `B` on the unit circle `‖z‖ = 1` is bounded by `B` throughout the closed unit disk `‖α‖ ≤ 1`. -/
lemma eval_norm_le_of_norm_le_one (H : ℂ[X]) {B : ℝ}
    (hsup : ∀ z : ℂ, ‖z‖ = 1 → ‖H.eval z‖ ≤ B) {α : ℂ} (hα : ‖α‖ ≤ 1) :
    ‖H.eval α‖ ≤ B := by
  refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := Metric.ball (0 : ℂ) 1)
    Metric.isBounded_ball H.differentiable.diffContOnCl ?_ ?_
  · rw [frontier_ball (0 : ℂ) one_ne_zero]
    intro z hz
    exact hsup z (by simpa [Metric.mem_sphere] using hz)
  · rw [closure_ball (0 : ℂ) one_ne_zero]
    simpa [Metric.mem_closedBall] using hα

/-- Degree-`h` reciprocal reversal `∑_{i=0}^h coeff i · X^{h - i}` of a complex polynomial. -/
noncomputable def reversedComplexPoly (H : ℂ[X]) (h : ℕ) : ℂ[X] :=
  ∑ i ∈ Finset.range (h + 1), C (H.coeff i) * X ^ (h - i)

lemma eval_reversedComplexPoly_eq {H : ℂ[X]} {h : ℕ} (hdeg : H.natDegree ≤ h)
    {z : ℂ} (hz : z ≠ 0) :
    (reversedComplexPoly H h).eval z = z ^ h * H.eval z⁻¹ := by
  rw [reversedComplexPoly, Polynomial.eval_finsetSum]
  conv_rhs => rw [H.as_sum_range' (h + 1) (Nat.lt_succ_of_le hdeg)]
  rw [Polynomial.eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hile : i ≤ h := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  simp only [eval_mul, eval_C, eval_pow, eval_X, eval_monomial]
  have hpow : z ^ h * (z⁻¹) ^ i = z ^ (h - i) := by
    have hsplit : z ^ h = z ^ (h - i) * z ^ i := by
      rw [← pow_add, Nat.sub_add_cancel hile]
    rw [hsplit, mul_assoc, ← mul_pow, mul_inv_cancel₀ hz, one_pow, mul_one]
  calc
    H.coeff i * z ^ (h - i) = H.coeff i * (z ^ h * (z⁻¹) ^ i) := by rw [hpow]
    _ = z ^ h * (H.coeff i * (z⁻¹) ^ i) := by ring

/-- **Maximum-modulus polynomial growth bound**: if `H : ℂ[X]` has degree at most `h` and
satisfies `‖H(z)‖ ≤ B` on the unit circle `‖z‖ = 1`, then `‖H(α)‖ ≤ B * (max 1 ‖α‖) ^ h`
for every `α ∈ ℂ`. -/
theorem eval_norm_le_unitCircle_sup_mul_max_pow (H : ℂ[X]) {h : ℕ} (hdeg : H.natDegree ≤ h)
    {B : ℝ} (hsup : ∀ z : ℂ, ‖z‖ = 1 → ‖H.eval z‖ ≤ B) (α : ℂ) :
    ‖H.eval α‖ ≤ B * (max 1 ‖α‖) ^ h := by
  rcases le_or_gt ‖α‖ 1 with hle | hgt
  · have hmax : max 1 ‖α‖ = 1 := max_eq_left hle
    rw [hmax, one_pow, mul_one]
    exact eval_norm_le_of_norm_le_one H hsup hle
  · have hαpos : 0 < ‖α‖ := zero_lt_one.trans hgt
    have hαne : α ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt hαpos)
    have hinv_le : ‖α⁻¹‖ ≤ 1 := by
      rw [norm_inv]
      exact inv_le_one_of_one_le₀ (le_of_lt hgt)
    have hrev_sup : ∀ z : ℂ, ‖z‖ = 1 → ‖(reversedComplexPoly H h).eval z‖ ≤ B := by
      intro z hz
      have hzne : z ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at hz
        exact zero_ne_one hz
      rw [eval_reversedComplexPoly_eq hdeg hzne, norm_mul, norm_pow, hz, one_pow, one_mul]
      exact hsup z⁻¹ (by simp [hz])
    have hrev_bound : ‖(reversedComplexPoly H h).eval α⁻¹‖ ≤ B :=
      eval_norm_le_of_norm_le_one (reversedComplexPoly H h) hrev_sup hinv_le
    have hid : H.eval α = α ^ h * (reversedComplexPoly H h).eval α⁻¹ := by
      rw [eval_reversedComplexPoly_eq hdeg (inv_ne_zero hαne), inv_inv, ← mul_assoc,
        ← mul_pow, mul_inv_cancel₀ hαne, one_pow, one_mul]
    have hmax : max 1 ‖α‖ = ‖α‖ := max_eq_right (le_of_lt hgt)
    rw [hid, norm_mul, norm_pow, hmax, mul_comm]
    exact mul_le_mul_of_nonneg_right hrev_bound (pow_nonneg (le_of_lt hαpos) h)

/-! ## Canonical resultant–Mahler measure inequality -/

private lemma multiset_prod_le_pow_mul_pow {α : Type*} (s : Multiset α) (f g : α → ℝ) (B : ℝ)
    (h : ℕ) (hB : 0 ≤ B) (hf : ∀ x ∈ s, 0 ≤ f x) (hg : ∀ x ∈ s, 0 ≤ g x)
    (hle : ∀ x ∈ s, f x ≤ B * (g x) ^ h) :
    (s.map f).prod ≤ B ^ s.card * ((s.map g).prod) ^ h := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    have hfa : 0 ≤ f a := hf a (Multiset.mem_cons_self a t)
    have hga : 0 ≤ g a := hg a (Multiset.mem_cons_self a t)
    have hft : ∀ x ∈ t, 0 ≤ f x := fun x hx ↦ hf x (Multiset.mem_cons_of_mem hx)
    have hgt : ∀ x ∈ t, 0 ≤ g x := fun x hx ↦ hg x (Multiset.mem_cons_of_mem hx)
    have hlet : ∀ x ∈ t, f x ≤ B * (g x) ^ h := fun x hx ↦ hle x (Multiset.mem_cons_of_mem hx)
    have ht_nonneg : 0 ≤ (t.map f).prod :=
      Multiset.prod_nonneg (by intro y hy; rcases Multiset.mem_map.mp hy with ⟨x, hx, rfl⟩; exact hft x hx)
    have hgt_nonneg : 0 ≤ (t.map g).prod :=
      Multiset.prod_nonneg (by intro y hy; rcases Multiset.mem_map.mp hy with ⟨x, hx, rfl⟩; exact hgt x hx)
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    calc
      f a * (t.map f).prod
          ≤ (B * (g a) ^ h) * (B ^ t.card * ((t.map g).prod) ^ h) := by
            exact mul_le_mul (hle a (Multiset.mem_cons_self a t)) (ih hft hgt hlet)
              ht_nonneg (mul_nonneg hB (pow_nonneg hga h))
      _ = B ^ (t.card + 1) * (g a * (t.map g).prod) ^ h := by
            rw [pow_succ, mul_pow]
            ring

lemma complex_resultant_eq_prod_eval_of_monic (P H : ℤ[X]) (h : ℕ)
    (hP : P.Monic) (hH : H.natDegree ≤ h) :
    ((P.resultant H P.natDegree h : ℤ) : ℂ) =
      (((P.map (Int.castRingHom ℂ)).roots).map (H.map (Int.castRingHom ℂ)).eval).prod := by
  let φ := Int.castRingHom ℂ
  have hPmap : (P.map φ).Monic := hP.map φ
  have hdegP : (P.map φ).natDegree = P.natDegree := hP.natDegree_map φ
  have hdegH : (H.map φ).natDegree ≤ h := natDegree_map_le.trans hH
  have hres := Polynomial.resultant_eq_prod_eval (P.map φ) (H.map φ) h hdegH
    (IsAlgClosed.splits (P.map φ))
  rw [hPmap.leadingCoeff, one_pow, one_mul, hdegP] at hres
  rw [← hres, Polynomial.resultant_map_map]
  rfl

private lemma complex_norm_multiset_prod (s : Multiset ℂ) :
    ‖s.prod‖ = (s.map (fun z : ℂ ↦ ‖z‖)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih => simp [ih]

/-- **Canonical Resultant–Mahler Measure Inequality** (Borwein–Dobrowolski–Mossinghoff 2007;
Jha–Thangadurai `arXiv:2610.33631v1`, Lemma 2.2): for monic `P : ℤ[X]` and any `H : ℤ[X]` with
`H.natDegree ≤ h` and unit-circle supremum at most `B`,
`|(P.resultant H P.natDegree h : ℝ)| ≤ B ^ P.natDegree * (intMahlerMeasure P) ^ h`. -/
theorem abs_resultant_le_sup_pow_mul_intMahlerMeasure_pow (P H : ℤ[X]) (h : ℕ) {B : ℝ}
    (hP : P.Monic) (hH : H.natDegree ≤ h) (hB : 0 ≤ B)
    (hsup : ∀ z : ℂ, ‖z‖ = 1 → ‖(H.map (Int.castRingHom ℂ)).eval z‖ ≤ B) :
    |(P.resultant H P.natDegree h : ℝ)| ≤ B ^ P.natDegree * (intMahlerMeasure P) ^ h := by
  let φ := Int.castRingHom ℂ
  have hresC := complex_resultant_eq_prod_eval_of_monic P H h hP hH
  have hnorm : |(P.resultant H P.natDegree h : ℝ)| =
      ‖(((P.map φ).roots).map (H.map φ).eval).prod‖ := by
    have : ‖((P.resultant H P.natDegree h : ℤ) : ℂ)‖ = |(P.resultant H P.natDegree h : ℝ)| := by
      simp
    rw [← this, hresC]
  rw [hnorm, complex_norm_multiset_prod, Multiset.map_map,
    intMahlerMeasure_eq_prod_roots_of_monic hP]
  have hcard : ((P.map φ).roots).card = P.natDegree := by
    rw [← (IsAlgClosed.splits (P.map φ)).natDegree_eq_card_roots, hP.natDegree_map φ]
  rw [← hcard]
  refine multiset_prod_le_pow_mul_pow ((P.map φ).roots)
    (fun α : ℂ ↦ ‖(H.map φ).eval α‖) (fun α : ℂ ↦ max 1 ‖α‖) B h hB
    (fun α _ ↦ norm_nonneg _) (fun α _ ↦ zero_le_one.trans (le_max_left 1 ‖α‖)) ?_
  intro α _
  exact eval_norm_le_unitCircle_sup_mul_max_pow (H.map φ) (natDegree_map_le.trans hH) hsup α

/-- Multi-auxiliary resultant inequality: multiplying two auxiliary polynomials `H₁, H₂` of degrees
at most `h₁, h₂` allows joint phase cancellation on the unit circle `‖z‖ = 1`. -/
theorem abs_mul_resultant_le_sup_pow_mul_intMahlerMeasure_pow (P H₁ H₂ : ℤ[X]) (h₁ h₂ : ℕ)
    {B : ℝ} (hP : P.Monic) (hH₁ : H₁.natDegree ≤ h₁) (hH₂ : H₂.natDegree ≤ h₂) (hB : 0 ≤ B)
    (hsup : ∀ z : ℂ, ‖z‖ = 1 →
      ‖(H₁.map (Int.castRingHom ℂ)).eval z * (H₂.map (Int.castRingHom ℂ)).eval z‖ ≤ B) :
    |(P.resultant H₁ P.natDegree h₁ : ℝ)| * |(P.resultant H₂ P.natDegree h₂ : ℝ)| ≤
      B ^ P.natDegree * (intMahlerMeasure P) ^ (h₁ + h₂) := by
  let φ := Int.castRingHom ℂ
  have hHmul : (H₁ * H₂).natDegree ≤ h₁ + h₂ :=
    natDegree_mul_le.trans (Nat.add_le_add hH₁ hH₂)
  have hres_mul : ((P.resultant (H₁ * H₂) P.natDegree (h₁ + h₂) : ℤ) : ℂ) =
      ((P.resultant H₁ P.natDegree h₁ : ℤ) : ℂ) * ((P.resultant H₂ P.natDegree h₂ : ℤ) : ℂ) := by
    rw [complex_resultant_eq_prod_eval_of_monic P (H₁ * H₂) (h₁ + h₂) hP hHmul,
      complex_resultant_eq_prod_eval_of_monic P H₁ h₁ hP hH₁,
      complex_resultant_eq_prod_eval_of_monic P H₂ h₂ hP hH₂, ← Multiset.prod_map_mul]
    congr 1
    refine Multiset.map_congr rfl fun α _ ↦ ?_
    simp [Polynomial.map_mul]
  have habs_eq : |(P.resultant H₁ P.natDegree h₁ : ℝ)| * |(P.resultant H₂ P.natDegree h₂ : ℝ)| =
      |(P.resultant (H₁ * H₂) P.natDegree (h₁ + h₂) : ℝ)| := by
    have hZ : P.resultant (H₁ * H₂) P.natDegree (h₁ + h₂) =
        P.resultant H₁ P.natDegree h₁ * P.resultant H₂ P.natDegree h₂ := by
      exact_mod_cast hres_mul
    rw [hZ, Int.cast_mul, abs_mul]
  rw [habs_eq]
  refine abs_resultant_le_sup_pow_mul_intMahlerMeasure_pow P (H₁ * H₂) (h₁ + h₂) hP hHmul hB ?_
  intro z hz
  simpa [Polynomial.map_mul] using hsup z hz

/-! ## Modulo-`m` Sylvester resultant divisibility and root-of-unity coprimality -/

/-- If `H = C m * Q + P * M` in `ℤ[X]` with `M.natDegree + P.natDegree ≤ h`, then
`m ^ P.natDegree` divides `P.resultant H P.natDegree h`. -/
theorem pow_dvd_resultant_of_mod_mul (P H M Q : ℤ[X]) (m : ℤ) (h : ℕ)
    (hdeg : M.natDegree + P.natDegree ≤ h) (hmod : H = C m * Q + P * M) :
    m ^ P.natDegree ∣ P.resultant H P.natDegree h := by
  rw [hmod, Polynomial.resultant_add_mul_right P (C m * Q) M P.natDegree h hdeg le_rfl,
    Polynomial.resultant_C_mul_right]
  exact dvd_mul_right (m ^ P.natDegree) _

/-- Lower bound `m ^ (deg P) ≤ |Res(P, H)|` from nonzero `m ^ (deg P)`-divisible resultant. -/
theorem pow_le_abs_resultant_of_dvd {P H : ℤ[X]} {m : ℤ} {h : ℕ}
    (hm : 0 < m) (hdvd : m ^ P.natDegree ∣ P.resultant H P.natDegree h)
    (hne : P.resultant H P.natDegree h ≠ 0) :
    (m : ℝ) ^ P.natDegree ≤ |(P.resultant H P.natDegree h : ℝ)| := by
  rcases hdvd with ⟨k, hk⟩
  have hkne : k ≠ 0 := by
    intro hk0
    apply hne
    simp [hk, hk0]
  have hkabs : (1 : ℝ) ≤ |(k : ℝ)| := by
    have : (1 : ℤ) ≤ |k| := Int.one_le_abs hkne
    exact_mod_cast this
  have hmpow : 0 ≤ (m : ℝ) ^ P.natDegree := pow_nonneg (by exact_mod_cast hm.le) _
  rw [hk, Int.cast_mul, Int.cast_pow, abs_mul, abs_of_nonneg hmpow]
  exact le_mul_of_one_le_right hmpow hkabs

/-- If `P` is a Lehmer candidate and every complex root of `H` is a root of unity, then
`P.resultant H P.natDegree h ≠ 0`. -/
theorem resultant_ne_zero_of_cyclotomic_roots {P H : ℤ[X]} {h : ℕ}
    (hP : IsLehmerCandidate P) (hH : H.natDegree ≤ h)
    (hroots : ∀ z : ℂ, (H.map (Int.castRingHom ℂ)).eval z = 0 → ∃ N : ℕ, 0 < N ∧ z ^ N = 1) :
    P.resultant H P.natDegree h ≠ 0 := by
  intro hzero
  let φC := Int.castRingHom ℂ
  let φQ := Int.castRingHom ℚ
  have hprod : ((((P.map φC).roots).map (H.map φC).eval).prod : ℂ) = 0 := by
    rw [← complex_resultant_eq_prod_eval_of_monic P H h hP.monic hH, hzero, Int.cast_zero]
  rw [Multiset.prod_eq_zero_iff] at hprod
  rcases Multiset.mem_map.mp hprod with ⟨α, hαroot, hHα⟩
  obtain ⟨N, hNpos, hαpow⟩ := hroots α hHα
  have hPα : (P.map φC).eval α = 0 := (mem_roots (hP.monic.map φC).ne_zero).mp hαroot
  have hPQ_irred : Irreducible (P.map φQ) :=
    (Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map hP.monic).mp hP.irreducible
  have hdvdQ : P.map φQ ∣ (X ^ N - 1 : ℚ[X]) := by
    by_contra hndvd
    have hcopQ : IsCoprime (P.map φQ) (X ^ N - 1 : ℚ[X]) :=
      hPQ_irred.coprime_iff_not_dvd.mpr hndvd
    rcases hcopQ with ⟨A, B, hAB⟩
    have hABC := congrArg (fun F : ℚ[X] ↦ (F.map (algebraMap ℚ ℂ)).eval α) hAB
    have hmapP : (P.map φQ).map (algebraMap ℚ ℂ) = P.map φC := by
      rw [Polynomial.map_map]
      congr 1
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_one, hmapP, eval_add, eval_mul, eval_sub, eval_pow,
      eval_X, eval_one, hPα, hαpow, sub_self, mul_zero, add_zero] at hABC
    exact zero_ne_one hABC
  have hdvdC : P.map φC ∣ (X ^ N - 1 : ℂ[X]) := by
    rcases hdvdQ with ⟨R, hR⟩
    refine ⟨R.map (algebraMap ℚ ℂ), ?_⟩
    have hRC := congrArg (Polynomial.map (algebraMap ℚ ℂ)) hR
    have hmapP : (P.map φQ).map (algebraMap ℚ ℂ) = P.map φC := by
      rw [Polynomial.map_map]
      congr 1
    simpa [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_one, hmapP] using hRC
  have hall_one : ∀ β ∈ (P.map φC).roots, max 1 ‖β‖ = 1 := by
    intro β hβ
    have hPβ : (P.map φC).eval β = 0 := (mem_roots (hP.monic.map φC).ne_zero).mp hβ
    rcases hdvdC with ⟨S, hS⟩
    have hβN : β ^ N = 1 := by
      have := congrArg (Polynomial.eval β) hS
      simp only [eval_sub, eval_pow, eval_X, eval_one, eval_mul, hPβ, zero_mul] at this
      exact sub_eq_zero.mp this
    have hnormN : ‖β‖ ^ N = 1 := by
      rw [← norm_pow, hβN, norm_one]
    have hnorm1 : ‖β‖ = 1 := by
      by_contra hne1
      rcases lt_or_gt_of_ne hne1 with hlt | hgt
      · have hpowlt : ‖β‖ ^ N < 1 ^ N := pow_lt_pow_left₀ hlt (norm_nonneg β) hNpos.ne'
        rw [one_pow, hnormN] at hpowlt
        exact lt_irrefl _ hpowlt
      · have hpowgt : 1 ^ N < ‖β‖ ^ N := pow_lt_pow_left₀ hgt zero_le_one hNpos.ne'
        rw [one_pow, hnormN] at hpowgt
        exact lt_irrefl _ hpowgt
    simp [hnorm1]
  have hM1 : intMahlerMeasure P = 1 := by
    rw [intMahlerMeasure_eq_prod_roots_of_monic hP.monic]
    refine Multiset.prod_eq_one ?_
    intro y hy
    rcases Multiset.mem_map.mp hy with ⟨β, hβ, rfl⟩
    exact hall_one β hβ
  exact (ne_of_gt hP.one_lt_intMahlerMeasure) hM1

end TruthMines.LehmerMahlerCongruenceBounds
