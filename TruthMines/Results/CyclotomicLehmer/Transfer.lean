module

public import TruthMines.Results.CyclotomicLehmer.Lifts
public import TruthMines.Core.NumberTheory.TotallyPadic.Local

/-!
# A coefficient congruence controls a whole row of distances

The two embeddings need agree only up to the displayed congruence
on integral elements. Dividing by a largest coefficient removes
any restriction on denominators.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.CyclotomicLehmer

open Core.NumberTheory.TotallyPadic Core.NumberTheory.Arith Polynomial Finset
open scoped Classical
attribute [local instance] primes_fact

variable {p : Nat.Primes} {x y : A}

structure Match (F : Subfield A) (σ τ : Place p) (k : ℕ) (u : ℝ) : Prop where
  lower : 1 / (p.val:ℝ) ≤ u
  isometry : ∀ a ∈ F, ‖τ a‖ = ‖σ a‖
  approx : ∀ a ∈ F, ‖σ a‖ ≤ 1 → ‖τ a - (σ a)^(p.val^k)‖ ≤ u

variable {F : Subfield A} {σ τ : Place p} {k : ℕ} {u : ℝ} {ι : Type*} {s : Finset ι}

private lemma integral_sum (h : Match F σ τ k u) (c : ι → A) (a : ι → Local.Qpbar p.val)
    (hc : ∀ i ∈ s, c i ∈ F) (hb : ∀ i ∈ s, ‖σ (c i)‖ ≤ 1)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ 1) (he : ∑ i ∈ s, σ (c i) * a i = 0) :
    ‖∑ i ∈ s, τ (c i) * (a i)^(p.val^k)‖ ≤ u := by
  let d := fun i ↦ σ (c i) * a i
  have hd (i) (hi : i ∈ s) : ‖d i‖ ≤ 1 := by
    rw [show d i = _ from rfl,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (ha i hi)).trans (hb i hi)
  have he' : ∑ i ∈ s, d i = 0 := he
  have H := linear_iterate k (s := s) (fun _ ↦ 1) d zero_le_one
    (fun _ _ ↦ one_mem _) (fun _ _ ↦ norm_one.le) hd (by simpa only [one_mul] using he')
  simp only [one_mul] at H
  have hu : 0 ≤ u := (by positivity : 0 ≤ 1 / (p.val:ℝ)).trans h.lower
  let b := ∑ i ∈ s, d i ^ (p.val^k)
  have herr : ‖(∑ i ∈ s, τ (c i) * (a i)^(p.val^k)) - b‖ ≤ u := by
    rw [show b = _ from rfl,← Finset.sum_sub_distrib]
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hu
    intro i hi
    dsimp [d]
    rw [mul_pow,← sub_mul,norm_mul,norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) (ha i hi))).trans (h.approx _ (hc i hi) (hb i hi))
  exact le_trans (by rw [sub_add_cancel] : ‖∑ i ∈ s, τ (c i) * (a i)^(p.val^k)‖ ≤
      ‖((∑ i ∈ s, τ (c i) * (a i)^(p.val^k)) - b) + b‖)
    (((PadicAlgCl.isNonarchimedean p.val) _ _).trans (max_le herr (H.trans h.lower)))

private lemma projective_sum (h : Match F σ τ k u) (c : ι → A) (a : ι → Local.Qpbar p.val)
    {B : ℝ} (hB : 0 ≤ B) (hc : ∀ i ∈ s, c i ∈ F) (hb : ∀ i ∈ s, ‖τ (c i)‖ ≤ B)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ 1) (he : ∑ i ∈ s, σ (c i) * a i = 0) :
    ‖∑ i ∈ s, τ (c i) * (a i)^(p.val^k)‖ ≤ B * u := by
  have hu : 0 ≤ u := (by positivity : 0 ≤ 1 / (p.val:ℝ)).trans h.lower
  by_cases hz : ∀ i ∈ s, σ (c i) = 0
  · have hh (i) (hi : i ∈ s) : τ (c i) = 0 := by
      rw [(map_eq_zero_iff σ σ.injective).mp (hz i hi),map_zero]
    rw [sum_eq_zero (fun i hi ↦ by rw [hh i hi,zero_mul]),norm_zero]
    exact mul_nonneg hB hu
  push Not at hz
  obtain ⟨i,hi,hci⟩ := hz
  obtain ⟨j,hj,hmax⟩ := s.exists_max_image (fun l ↦ ‖σ (c l)‖) ⟨i,hi⟩
  have hjp := (norm_pos_iff.mpr hci).trans_le (hmax i hi)
  have H := integral_sum h (s := s) (fun l ↦ c l / c j) a
    (fun l hl ↦ F.div_mem (hc l hl) (hc j hj))
    (fun l hl ↦ by rw [map_div₀,norm_div]; exact (div_le_one hjp).mpr (hmax l hl)) ha
    (by simp_rw [map_div₀,div_mul_eq_mul_div]; rw [← Finset.sum_div,he,zero_div])
  simp_rw [map_div₀,div_mul_eq_mul_div] at H
  rw [← Finset.sum_div,norm_div] at H
  have hτ : 0 < ‖τ (c j)‖ := by rwa [h.isometry _ (hc j hj)]
  exact ((div_le_iff₀ hτ).mp H).trans (by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hb j hj) hu)


private lemma eval_bound (h : Match F σ τ k u) (P : F[X]) (z : Local.Qpbar p.val)
    {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ i, ‖τ (P.coeff i)‖ ≤ B)
    (hz : (P.map (σ.comp F.subtype)).eval z = 0) :
    ‖(P.map (τ.comp F.subtype)).eval (z^(p.val^k))‖ ≤
      B * u * (max 1 ‖z‖ ^ P.natDegree)^(p.val^k) := by
  obtain ⟨t,ht,ht'⟩ := scale_powers z P.natDegree
  rw [eval_eq_sum_range,natDegree_map] at hz ⊢
  simp only [coeff_map,RingHom.comp_apply,Subfield.coe_subtype] at hz ⊢
  have H := projective_sum h (s := range (P.natDegree+1))
    (fun i ↦ P.coeff i) (fun i ↦ z ^ i * t) hB
    (fun _ _ ↦ Subtype.property _) (fun i _ ↦ hb i)
    (fun i hi ↦ ht' i (Nat.le_of_lt_succ (mem_range.mp hi)))
    (by simp_rw [← mul_assoc]; rw [← sum_mul,hz,zero_mul])
  simp_rw [mul_pow,pow_right_comm z _ (p.val^k),← mul_assoc] at H
  rw [← sum_mul,norm_mul,norm_pow,ht,inv_pow,← div_eq_mul_inv] at H
  exact (div_le_iff₀ (by positivity)).mp H

private lemma split_map (F : Subfield A) (σ : Place p) (x : A) :
    (minpoly F x).map (σ.comp F.subtype) =
      ∏ z ∈ orbit F x, (X - C (σ z)) := by
  change (minpoly F x).map (σ.comp (algebraMap F A)) = _
  rw [← Polynomial.map_map,split_orbit,Polynomial.map_prod]
  simp

/-- The gain is on the product, even at ramified roots. -/
theorem Match.row (h : Match F σ τ k u) (hy : y ∈ orbit F x) :
    ∏ z ∈ orbit F x, chord ((σ y)^(p.val^k)) (τ z) ≤ u := by
  have hz : ((minpoly F x).map (σ.comp F.subtype)).eval (σ y) = 0 := by
    rw [split_map]
    simp only [eval_prod,eval_sub,eval_X,eval_C]
    exact prod_eq_zero hy (sub_self _)
  have hc (i : ℕ) : ‖τ ((minpoly F x).coeff i)‖ ≤ ∏ z ∈ orbit F x, max 1 ‖τ z‖ := by
    have H := coeff_le (orbit F x) τ i
    rw [← split_map,coeff_map] at H
    exact H
  have H := eval_bound h (minpoly F x) _ (prod_nonneg fun _ _ ↦ by positivity) hc hz
  rw [split_map] at H
  simp only [eval_prod,eval_sub,eval_X,eval_C,norm_prod] at H
  simp only [chord,prod_div_distrib,prod_mul_distrib,prod_const,card_orbit,degreeOver]
  have hmax : max 1 ‖σ y ^ (p.val^k)‖ = max 1 ‖σ y‖ ^ (p.val^k) := by
    rw [norm_pow]
    rcases le_total ‖σ y‖ 1 with h|h
    · rw [max_eq_left h,max_eq_left (pow_le_one₀ (norm_nonneg _) h),one_pow]
    · rw [max_eq_right h,max_eq_right (one_le_pow₀ h)]
  rw [hmax,pow_right_comm (max 1 ‖σ y‖),div_le_iff₀ (by positivity)]
  exact H.trans_eq (by ring)

end TruthMines.Results.CyclotomicLehmer
