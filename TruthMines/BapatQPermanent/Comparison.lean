import TruthMines.BapatQPermanent.Endpoint
import TruthMines.BapatQPermanent.EdgeExpansion

/-!
# A finite comparison from the first two coefficients

For a positive semidefinite matrix, expansion of the pair factors
`1 + t * sign₁ * sign₂` has nonnegative aggregate coefficients. Keeping
degrees zero and one gives a bound for differences across an interval.
-/

noncomputable section

namespace TruthMines.BapatQPermanent

open EdgeExpansion
open TruthMines.CholletBipartiteCorrelations

variable {n : ℕ}

private abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)

def edges (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => p.1 < p.2

private def compareRows (p : Fin n × Fin n) (σ : Perm n) : ℝ :=
  (orientation (σ p.1) (σ p.2)).re

theorem orient_symm (i j : Fin n) : orientation i j = -orientation j i := by
  unfold orientation
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h, h.not_gt]
  · simp
  · simp [h, h.not_gt]

private theorem pair_sum (σ τ : Perm n) :
    2 * (∑ p ∈ edges n, compareRows p (σ * τ) * compareRows p τ) =
      (n : ℝ) * (n - 1) - 4 * inversions σ := by
  let g (i j : Fin n) := orientation (σ (τ i)) (σ (τ j)) * orientation (τ i) (τ j)
  have he : ∑ i, ∑ j, g i j = (n : ℂ) * (n - 1) - 4 * inversions σ := by
    rw [← orientation_sum]
    refine Fintype.sum_equiv τ _ _ fun i => ?_
    exact Fintype.sum_equiv τ _ _ fun j => rfl
  have hs : (∑ i, ∑ j, g i j) = 2 * (∑ i, ∑ j, if i < j then g i j else 0) := by
    rw [two_mul]
    conv_rhs =>
      rhs
      rw [Finset.sum_comm]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, h.not_gt]
    · simp [g, orientation]
    · simp only [h, h.not_gt, ite_false, ite_true, zero_add]
      unfold g
      rw [orient_symm (σ (τ i)), orient_symm (τ i), neg_mul_neg]
  rw [hs] at he
  have him (i j : Fin n) : (orientation i j).im = 0 := by
    unfold orientation
    split_ifs <;> simp
  simpa [g, edges, Finset.sum_filter, Fintype.sum_prod_type, compareRows,
    Complex.mul_re, him, apply_ite] using congrArg Complex.re he

private theorem cmp_sign (p : Fin n × Fin n) (hp : p ∈ edges n) (σ : Perm n) :
    compareRows p σ = 1 ∨ compareRows p σ = -1 := by
  have h : p.1 < p.2 := (Finset.mem_filter.mp hp).2
  rcases (σ.injective.ne h.ne).lt_or_gt with hs | hs <;>
    simp [compareRows, orientation, hs, hs.not_gt]

private theorem edge_count (n : ℕ) :
    2 * ((edges n).card : ℝ) = (n : ℝ) * (n - 1) := by
  have h : (∑ p ∈ edges n, compareRows p (1 * 1) * compareRows p 1) =
      ((edges n).card : ℝ) := by
    calc
      _ = ∑ _ ∈ edges n, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun p hp => ?_
        rcases cmp_sign p hp 1 with h | h <;> simp [h]
      _ = _ := by simp
  have hi : inversions (1 : Perm n) = 0 := by
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    split
    · next h => exact (h.1.not_gt h.2).elim
    · rfl
  simpa only [h, hi, Nat.cast_zero, mul_zero, sub_zero] using pair_sum (1 : Perm n) 1

private theorem pair_product (σ τ : Perm n) {a t : ℝ} (hat : a * (1 + t) = 1) :
    a ^ (edges n).card * ∏ p ∈ edges n, (1 + t * (compareRows p (σ * τ) * compareRows p τ)) =
      (a * (1 - t)) ^ inversions σ := by
  let z := fun p => compareRows p (σ * τ) * compareRows p τ
  let d := (edges n).filter fun p => z p = -1
  have hz (p) (hp : p ∈ edges n) : z p = 1 ∨ z p = -1 := by
    unfold z
    rcases cmp_sign p hp (σ * τ) with h | h <;>
      rcases cmp_sign p hp τ with k | k <;> simp [h, k]
  have hs : (∑ p ∈ edges n, z p) = ((edges n).card : ℝ) - 2 * d.card := by
    have he : (∑ p ∈ edges n, z p) =
        ∑ p ∈ edges n, ((1 : ℝ) - 2 * (if z p = -1 then 1 else 0)) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      rcases hz p hp with h | h <;> norm_num [h]
    rw [he, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_filter]
    simp [d]
  have hc : d.card = inversions σ := by
    have ps := pair_sum σ τ
    change 2 * (∑ p ∈ edges n, z p) = _ at ps
    rw [hs] at ps
    have : (d.card : ℝ) = inversions σ := by linarith [edge_count n]
    exact_mod_cast this
  rw [← hc, ← Finset.prod_const, ← Finset.prod_mul_distrib, ← Finset.prod_const]
  unfold d
  rw [Finset.prod_filter]
  refine Finset.prod_congr rfl fun p hp => ?_
  change a * (1 + t * z p) = _
  rcases hz p hp with hp' | hp' <;> norm_num [hp', hat, sub_eq_add_neg]

def realQPermanent (A : Matrix (Fin n) (Fin n) ℝ) (q : ℝ) : ℝ :=
  ∑ σ : Equiv.Perm (Fin n), q ^ inversions σ * ∏ i, A (σ i) i

def signedSum (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ σ : Equiv.Perm (Fin n), ((n : ℝ) * (n - 1) - 4 * inversions σ) *
    ∏ i, A (σ i) i

/-- The contribution beyond the first two terms increases as q decreases,
provided the coefficient of the first-degree term increases. -/
theorem compare_qPermanent {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    {a b t u : ℝ} (ha : 0 ≤ a) (hu : 0 ≤ u) (hut : u ≤ t) (hat : a * (1 + t) = 1)
    (hbu : b * (1 + u) = 1) (hab : b ^ (edges n).card * u ≤ a ^ (edges n).card * t) :
    realQPermanent A (b * (1 - u)) -
        b ^ (edges n).card * (realQPermanent A 1 + u / 2 * signedSum A) ≤
      realQPermanent A (a * (1 - t)) -
        a ^ (edges n).card * (realQPermanent A 1 + t / 2 * signedSum A) := by
  let K := Matrix.of fun π τ : Perm n => ∏ i, A (π i) (τ i)
  have hK : K.PosSemidef := schur_psd hA Finset.univ
  have hk (σ τ : Perm n) : K (σ * τ) τ = ∏ i, A (σ i) i :=
    Equiv.prod_comp τ (fun i => A (σ i) i)
  have hl (t : ℝ) (τ : Perm n) : (∑ π, K π τ * (1 + t *
      ∑ e ∈ edges n, compareRows e π * compareRows e τ)) =
      realQPermanent A 1 + t / 2 * signedSum A := by
    unfold realQPermanent signedSum
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Fintype.sum_equiv (Equiv.mulRight τ).symm _ _ ?_
    intro π
    obtain ⟨σ, rfl⟩ := (Equiv.mulRight τ).surjective π
    rw [Equiv.symm_apply_apply]
    change K (σ * τ) τ * (1 + t * ∑ e ∈ edges n,
      compareRows e (σ * τ) * compareRows e τ) = _
    rw [hk, ← pair_sum σ τ, one_pow]
    ring
  have hr (a t : ℝ) (hat : a * (1 + t) = 1) (τ : Perm n) : a ^ (edges n).card * (∑ π, K π τ *
      ∏ e ∈ edges n, (1 + t * (compareRows e π * compareRows e τ))) =
      realQPermanent A (a * (1 - t)) := by
    unfold realQPermanent
    rw [Finset.mul_sum]
    symm
    refine Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun σ => ?_
    change _ = _ * (K (σ * τ) τ * ∏ e ∈ edges n, (1 + t *
      (compareRows e (σ * τ) * compareRows e τ)))
    rw [hk, ← pair_product σ τ hat]
    ring
  have he (a t : ℝ) (heq : a * (1 + t) = 1) :
      a ^ (edges n).card * (full K compareRows (edges n) (fun _ => 1) t -
        linear K compareRows (edges n) (fun _ => 1) t) =
        (Fintype.card (Perm n) : ℝ) * (realQPermanent A (a * (1 - t)) -
        a ^ (edges n).card * (realQPermanent A 1 + t / 2 * signedSum A)) := by
    simp only [full, linear, mul_one]
    rw [Finset.sum_comm, Finset.sum_comm (f := fun π τ =>
      K π τ * (1 + t * ∑ e ∈ edges n, compareRows e π * compareRows e τ))]
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    simp only [mul_sub, hl t, hr a t heq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h := tail_mono hK compareRows hu hut (pow_nonneg ha (edges n).card)
    hab (edges n) (fun _ => 1)
  rw [he b u hbu, he a t hat] at h
  exact le_of_mul_le_mul_left h (by positivity)

section Fischer

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
    (v : Fin n → κ → ℂ) {A : Matrix (Fin n) (Fin n) ℝ}

theorem signedSum_gram (hg : ∀ i j, gram (v i) (v j) = (A i j : ℂ)) :
    signedSum A = fischerNormSq (signedForm v) := by
  apply Complex.ofReal_injective
  rw [signed_inner]
  unfold signedSum
  simp only [hg]
  push_cast
  rfl

theorem realQPermanent_one_gram (hg : ∀ i j, gram (v i) (v j) = (A i j : ℂ)) :
    realQPermanent A 1 = fischerNormSq (productForm v) := by
  apply Complex.ofReal_injective
  rw [← fischerInner_self, productForm, fischerInner_prod_linForm]
  simp [realQPermanent, Matrix.permanent, hg]

end Fischer

private theorem power_loss {a b t u : ℝ} (m : ℕ) (hb : 0 ≤ b) (hu : 0 ≤ u)
    (hut : u ≤ t) (ht : t ≤ 1) (hat : a * (1 + t) = 1)
    (hbu : b * (1 + u) = 1) :
    b ^ m - a ^ m ≤ (m : ℝ) * (t - u) * b ^ m := by
  have h0 : 0 ≤ t := hu.trans hut
  have h1 : 0 ≤ 1 + -(t - u) := by linarith
  have h2 : b * (1 + -(t - u)) ≤ a := by
    apply le_of_mul_le_mul_right _ (show 0 < 1 + t by positivity)
    rw [hat]
    linarith only [hbu, mul_nonneg (mul_nonneg hb h0) (sub_nonneg.mpr hut)]
  have h3 := pow_le_pow_left₀ (mul_nonneg hb h1) h2 m
  rw [mul_pow] at h3
  have h4 := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(t - u) by linarith) m
  linarith only [h3, mul_le_mul_of_nonneg_left h4 (pow_nonneg hb m)]

private theorem gain {a b t u p s : ℝ} (m : ℕ)
    (hb : 0 < b) (hu : 0 ≤ u) (hut : u < t) (ht : t ≤ 1)
    (hat : a * (1 + t) = 1) (hbu : b * (1 + u) = 1)
    (hp : 0 ≤ p) (hs : 0 ≤ s) (hgap : 2 * m * p < (1 - m * t) * s) :
    b ^ m * u ≤ a ^ m * t ∧
      b ^ m * (p + u / 2 * s) < a ^ m * (p + t / 2 * s) := by
  let d := (t - u) * b ^ m
  have hd : 0 < d := mul_pos (sub_pos.mpr hut) (pow_pos hb m)
  have hc := power_loss m hb.le hu hut.le ht hat hbu
  rw [mul_assoc] at hc
  have he : d * (1 - m * t) ≤ a ^ m * t - b ^ m * u := by
    have h := mul_le_mul_of_nonneg_right hc (hu.trans hut.le)
    dsimp [d]
    linarith only [h]
  have h₁ : 0 < 1 - (m : ℝ) * t := by
    by_contra! hn
    exact (not_lt.mpr ((mul_nonpos_of_nonpos_of_nonneg hn hs).trans
      (mul_nonneg (by positivity) hp))) hgap
  have h₂ := (mul_pos hd h₁).trans_le he
  refine ⟨(sub_pos.mp h₂).le, ?_⟩
  have h₃ := mul_lt_mul_of_pos_left hgap hd
  have h₄ := mul_le_mul_of_nonneg_right he hs
  have h₅ := mul_le_mul_of_nonneg_right hc hp
  change (b ^ m - a ^ m) * p ≤ (m : ℝ) * d * p at h₅
  linarith only [h₃, h₄, h₅]

/-- A quantitative interval of strict decrease from the signed endpoint mass.
The two statistics in the hypotheses are independent of the parameter. -/
theorem strictAntiOn_of_mass {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    {l : ℝ} (hl : 0 ≤ l) (hp : 0 ≤ realQPermanent A 1) (hs : 0 ≤ signedSum A)
    (hgap : 2 * ((edges n).card : ℝ) * realQPermanent A 1 <
      (1 - (edges n).card * ((1 - l) / (1 + l))) * signedSum A) :
    StrictAntiOn (realQPermanent A) (Set.Icc l 1) := by
  intro x hx y hy hxy
  have hx' : 0 < 1 + x := by linarith [hx.1]
  have hy' : 0 < 1 + y := by linarith [hy.1]
  let a := (1 + x) / 2
  let b := (1 + y) / 2
  let t := (1 - x) / (1 + x)
  let u := (1 - y) / (1 + y)
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr hy.2) hy'.le
  have hut : u < t := (div_lt_div_iff₀ hy' hx').mpr (by linarith)
  have ht : t ≤ 1 := (div_le_iff₀ hx').mpr (by linarith [hx.1])
  have hl' : 0 < 1 + l := by positivity
  have htl : t ≤ (1 - l) / (1 + l) :=
    (div_le_div_iff₀ hx' hl').mpr (by linarith [hx.1])
  have hgap' := hgap.trans_le (mul_le_mul_of_nonneg_right
    (sub_le_sub (le_refl (1 : ℝ)) (mul_le_mul_of_nonneg_left htl (Nat.cast_nonneg _))) hs)
  have hat : a * (1 + t) = 1 := by unfold a t; field_simp; ring
  have hbu : b * (1 + u) = 1 := by unfold b u; field_simp; ring
  have hax : a * (1 - t) = x := by unfold a t; field_simp; ring
  have hby : b * (1 - u) = y := by unfold b u; field_simp; ring
  have h := gain (edges n).card (show 0 < b by unfold b; positivity) hu hut ht hat hbu hp hs hgap'
  have he := compare_qPermanent hA (show 0 ≤ a by unfold a; positivity) hu hut.le hat hbu h.1
  rw [hax, hby] at he
  simpa only [sub_add_cancel] using add_lt_add_of_le_of_lt he h.2

/-- The same two coefficients give a lower bound for the value relative
to the permanent. The argument uses only Bernoulli's inequality. -/
theorem endpoint_lower {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    {k : ℕ} (hk : (edges n).card = k + 1)
    (hp : 0 ≤ realQPermanent A 1) (hs : 0 ≤ signedSum A)
    {δ : ℝ} (hd : 0 ≤ δ) (hd' : δ < 1) :
    (1 - k * δ) * ((1 - δ) * realQPermanent A 1 + δ / 2 * signedSum A) ≤
      realQPermanent A (1 - 2 * δ) := by
  have hpos := sub_pos.mpr hd'
  let t := δ / (1 - δ)
  have ht : 0 ≤ t := div_nonneg hd hpos.le
  have h₁ : (1 - δ) * (1 + t) = 1 := by unfold t; field_simp; ring
  have h₂ : (1 - δ) * (1 - t) = 1 - 2 * δ := by unfold t; field_simp; ring
  have h := compare_qPermanent (A := A) hA hpos.le (u := 0) (b := 1) le_rfl ht h₁
    (by norm_num) (by rw [mul_zero]; exact mul_nonneg (by positivity) ht)
  rw [hk, h₂] at h
  simp only [sub_zero, mul_one, one_pow, zero_div, zero_mul, add_zero, one_mul, sub_self,
    sub_nonneg] at h
  have hb : 1 - k * δ ≤ (1 - δ) ^ k := by
    simpa [sub_eq_add_neg] using one_add_mul_le_pow (show (-2 : ℝ) ≤ -δ by linarith) k
  refine le_trans (mul_le_mul_of_nonneg_right hb
    (add_nonneg (mul_nonneg hpos.le hp) (mul_nonneg (by positivity) hs))) ?_
  refine le_trans (le_of_eq ?_) h
  rw [pow_succ, mul_assoc]
  congr 1
  have e : (1 - δ) * t = δ := by linarith
  linear_combination -signedSum A / 2 * e

/-- A 0.1 percent margin gives strict decrease on the whole closed interval. -/
theorem order_272_comparison {A : Matrix (Fin 272) (Fin 272) ℝ} (hA : A.PosSemidef)
    (hp : 0 < realQPermanent A 1)
    (hs : 1001 / 1000 * (272 * 271) * realQPermanent A 1 ≤ signedSum A) :
    StrictAntiOn (realQPermanent A) (Set.Icc (24999999 / 25000000) 1) ∧
      10000001 / 10000000 * realQPermanent A 1 < realQPermanent A (24999999 / 25000000) := by
  have hc : ((edges 272).card : ℝ) = 36856 := by
    suffices ∀ m : ℝ, 2 * m = (↑(272 : ℕ) : ℝ) * (↑(272 : ℕ) - 1) →
        m = 36856 from this _ (edge_count 272)
    intro m h
    norm_num at h
    linarith
  have hs' := le_trans (by positivity) hs
  constructor
  · refine strictAntiOn_of_mass hA (by norm_num) hp.le hs' ?_
    rw [hc]
    linarith only [hp, hs]
  · have hk : (edges 272).card = 36855 + 1 := by
      norm_num
      exact_mod_cast hc
    have h := endpoint_lower hA hk hp.le hs' (δ := 1 / 50000000) (by norm_num) (by norm_num)
    rw [show (1 - 2 * (1 / 50000000) : ℝ) = 24999999 / 25000000 by norm_num] at h
    push_cast at h
    linarith only [h, hp, hs]

end TruthMines.BapatQPermanent
