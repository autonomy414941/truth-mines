module

public import TruthMines.Core.InformationTheory.FiniteEntropy

/-!
# Scaling a positive rectangular matrix to uniform marginals

Minimize total mass over nonnegative row and column multipliers,
each with product one. A matrix with entries at least one suffices
here. The initial sublevel set fits in a compact box. At a minimum
balancing any two rows cannot improve the objective, so the row
sums are equal. The column argument is identical.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Sandglass

open Finset Filter Real
open scoped Classical

namespace Scaling

variable {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]

def Feasible (x : A → ℝ) : Prop := (∀ a, 0 ≤ x a) ∧ ∏ a, x a = 1

omit [Nonempty A] in
theorem feasible_one : Feasible (fun _ : A ↦ 1) := ⟨fun _ ↦ zero_le_one,by simp⟩

omit [Nonempty A] in
theorem Feasible.pos {x : A → ℝ} (h : Feasible x) (a : A) : 0 < x a :=
  lt_of_le_of_ne (h.1 a) (Ne.symm (prod_ne_zero_iff.mp
    (show ∏ i, x i ≠ 0 by rw [h.2]; norm_num) a (mem_univ _)))

theorem Feasible.one_le_sum {x : A → ℝ} (h : Feasible x) : 1 ≤ ∑ a, x a := by
  have hh := sum_le_sum (s := univ) (fun a _ ↦ log_le_sub_one_of_pos (h.pos a))
  rw [← Real.log_prod (fun a _ ↦ (h.pos a).ne'),h.2,log_one,sum_sub_distrib] at hh
  have hc : (1:ℝ) ≤ Fintype.card A := by exact_mod_cast Fintype.card_pos (α := A)
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one] at hh
  exact hc.trans (sub_nonneg.mp hh)

def total (K : A → B → ℝ) (x : A → ℝ) (y : B → ℝ) := ∑ a, ∑ b, x a * y b * K a b

omit [Nonempty A] [Nonempty B] in
theorem flip (K : A → B → ℝ) (x : A → ℝ) (y : B → ℝ) :
    total K x y = total (fun b a ↦ K a b) y x := by
  unfold total
  rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by rw [mul_comm (x _)]

omit [Nonempty A] in
private theorem cap_row {K : A → B → ℝ} (hk : ∀ a b, 1 ≤ K a b)
    {x : A → ℝ} {y : B → ℝ} (hx : Feasible x) (hy : Feasible y) (a : A) :
    x a ≤ total K x y := by
  calc
    _ ≤ x a * ∑ b, y b := le_mul_of_one_le_right (hx.1 a) hy.one_le_sum
    _ = ∑ b, x a * y b := mul_sum ..
    _ ≤ ∑ b, x a * y b * K a b := sum_le_sum fun b _ ↦
      le_mul_of_one_le_right (mul_nonneg (hx.1 a) (hy.1 b)) (hk a b)
    _ ≤ total K x y := single_le_sum (f := fun c ↦ ∑ b, x c * y b * K c b)
      (fun c _ ↦ sum_nonneg fun b _ ↦ mul_nonneg (mul_nonneg (hx.1 c) (hy.1 b))
        (zero_le_one.trans (hk c b))) (mem_univ a)

private theorem minimum (K : A → B → ℝ) (hk : ∀ a b, 1 ≤ K a b) :
    ∃ (x : A → ℝ) (y : B → ℝ), Feasible x ∧ Feasible y ∧
      ∀ x' y', Feasible x' → Feasible y' → total K x y ≤ total K x' y' := by
  let T := total K (fun _ ↦ 1) (fun _ ↦ 1)
  let box : Set ((A → ℝ) × (B → ℝ)) :=
    Set.Icc (0,0) (fun _ ↦ T,fun _ ↦ T)
  let s := box ∩ {z | (∏ a, z.1 a) = 1 ∧ (∏ b, z.2 b) = 1}
  have hs : IsCompact s := by
    refine isCompact_Icc.inter_right (IsClosed.inter ?_ ?_)
    · exact isClosed_eq (continuous_finsetProd _ fun _ _ ↦ (continuous_apply _).comp
        continuous_fst) continuous_const
    · exact isClosed_eq (continuous_finsetProd _ fun _ _ ↦ (continuous_apply _).comp
        continuous_snd) continuous_const
  have fit (x : A → ℝ) (y : B → ℝ) (hx : Feasible x) (hy : Feasible y)
      (ht : total K x y ≤ T) : (x,y) ∈ s := by
    refine ⟨⟨⟨hx.1,hy.1⟩,⟨fun a ↦ (cap_row hk hx hy a).trans ht,?_⟩⟩,hx.2,hy.2⟩
    rw [flip] at ht
    exact fun b ↦ (cap_row (fun b a ↦ hk a b) hy hx b).trans ht
  have h₀ := fit _ _ feasible_one feasible_one le_rfl
  have hc : Continuous (fun z : (A → ℝ) × (B → ℝ) ↦ total K z.1 z.2) := by
    unfold total
    fun_prop
  obtain ⟨⟨x,y⟩,hz,hm⟩ := hs.exists_isMinOn ⟨_,h₀⟩ hc.continuousOn
  refine ⟨x,y,⟨hz.1.1.1,hz.2.1⟩,⟨hz.1.1.2,hz.2.2⟩,?_⟩
  intro x' y' hx' hy'
  rcases le_total (total K x' y') T with ht | ht
  · exact hm (fit x' y' hx' hy' ht)
  · exact (show total K x y ≤ T from hm h₀).trans ht

omit [Nonempty A] in
private theorem balanced (r : A → ℝ) (hr : ∀ a, 0 < r a)
    (h : ∀ z, Feasible z → (∑ a, r a) ≤ ∑ a, z a * r a) (i j : A) :
    r i = r j := by
  by_cases hij : i = j
  · rw [hij]
  have hi := hr i
  have hj := hr j
  let t := (r i + r j) / (2 * r i)
  have ht : 0 < t := by unfold t; positivity
  let z := fun a ↦ (if i = a then t else 1) * (if j = a then t⁻¹ else 1)
  have hz : Feasible z := by
    constructor
    · intro a
      unfold z
      split_ifs <;> positivity
    · unfold z
      rw [prod_mul_distrib,prod_ite_eq,prod_ite_eq]
      simp [ht.ne']
  have he (a : A) : z a * r a = r a + (if i = a then (t-1)*r a else 0) +
      (if j = a then (t⁻¹-1)*r a else 0) := by
    unfold z
    by_cases h₁ : i = a
    · subst a
      simp only [ite_true,Ne.symm hij,ite_false]
      ring
    · by_cases h₂ : j = a
      · subst a
        simp only [ite_true,hij,ite_false]
        ring
      · simp [h₁,h₂]
  have hh := h z hz
  simp_rw [he] at hh
  rw [sum_add_distrib,sum_add_distrib,sum_ite_eq,sum_ite_eq,ite_eq_left (mem_univ i),
    ite_eq_left (mem_univ j)] at hh
  have hm : r i + r j ≤ t*r i + r j/t := by rw [div_eq_mul_inv]; linarith
  unfold t at hm
  field_simp at hm
  nlinarith only [hm,sq_nonneg (r i-r j)]

private theorem rows {K : A → B → ℝ} (hk : ∀ a b, 1 ≤ K a b)
    {x : A → ℝ} {y : B → ℝ} (hx : Feasible x) (hy : Feasible y)
    (hm : ∀ x', Feasible x' → total K x y ≤ total K x' y) (a : A) :
    (∑ b, x a * y b * K a b) = total K x y / Fintype.card A := by
  let r := fun i ↦ ∑ b, x i * y b * K i b
  have hr (i : A) : 0 < r i :=
    sum_pos (fun b _ ↦ mul_pos (mul_pos (hx.pos i) (hy.pos b))
      (zero_lt_one.trans_le (hk i b))) univ_nonempty
  have hh (z : A → ℝ) (hz : Feasible z) : (∑ i, r i) ≤ ∑ i, z i * r i := by
    let x' := fun i ↦ z i * x i
    have hx' : Feasible x' :=
      ⟨fun i ↦ mul_nonneg (hz.1 i) (hx.1 i),by simp [x',prod_mul_distrib,hz.2,hx.2]⟩
    refine (hm x' hx').trans_eq ?_
    simp only [total,x',r,mul_sum,mul_assoc]
  have he : total K x y = ∑ _ : A, r a :=
    sum_congr rfl fun i _ ↦ balanced r hr hh i a
  rw [he,sum_const,card_univ,nsmul_eq_mul,mul_div_cancel_left₀ _ (by positivity)]

/-- Positive row and column factors making the scaled matrix a
coupling of the two uniform laws, even when the sizes differ. -/
theorem exists_scaling (K : A → B → ℝ) (hk : ∀ a b, 1 ≤ K a b) :
    ∃ (x : A → ℝ) (y : B → ℝ), (∀ a, 0 < x a) ∧ (∀ b, 0 < y b) ∧
      (∀ a, (∑ b, x a * y b * K a b) = (Fintype.card A : ℝ)⁻¹) ∧
      (∀ b, (∑ a, x a * y b * K a b) = (Fintype.card B : ℝ)⁻¹) := by
  obtain ⟨x,y,hx,hy,hm⟩ := minimum K hk
  have ht : 0 < total K x y :=
    (hx.pos (Classical.arbitrary A)).trans_le (cap_row hk hx hy _)
  refine ⟨fun a ↦ x a / total K x y,y,fun a ↦ div_pos (hx.pos _) ht,hy.pos,?_,?_⟩
  · intro a
    simp_rw [div_mul_eq_mul_div]
    simp only [div_eq_mul_inv,← sum_mul]
    rw [rows hk hx hy (fun x' hx' ↦ hm x' y hx' hy) a]
    field_simp
  · intro b
    have hs (y' : B → ℝ) (hy' : Feasible y') :
        total (fun b a ↦ K a b) y x ≤ total (fun b a ↦ K a b) y' x := by
      rw [← flip K x y,← flip K x y']
      exact hm x y' hx hy'
    have hh := rows (fun b a ↦ hk a b) hy hx hs b
    rw [← flip K x y] at hh
    simp_rw [div_mul_eq_mul_div]
    simp only [div_eq_mul_inv,← sum_mul]
    simp_rw [mul_comm (y b)] at hh
    rw [hh]
    field_simp

end Scaling

end TruthMines.Sandglass
