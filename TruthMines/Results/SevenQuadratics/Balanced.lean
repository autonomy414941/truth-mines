module

public import TruthMines.Results.SevenQuadratics.Inversion

/-! A balanced indicator has small residue sums after every lower cutoff. -/

@[expose] public section

open Finset
open scoped Classical
noncomputable section

namespace TruthMines.Results.SevenQuadratics

variable {X q : ℕ} [NeZero X] [NeZero q] {A : Finset ℤ} {δ : ℝ}

def ind (A : Finset ℤ) (x : ℤ) : ℂ := if x ∈ A then 1 else 0
def avg (A : Finset ℤ) (X : ℕ) (_ : ℤ) : ℂ := ((A.card : ℝ) / X : ℝ)
def bal (A : Finset ℤ) (X : ℕ) (x : ℤ) : ℂ := ind A x - avg A X x

lemma ind_norm (A : Finset ℤ) (x : ℤ) : ‖ind A x‖ ≤ 1 := by unfold ind; split <;> simp

lemma avg_le (hA : A ⊆ interval X) : (A.card : ℝ)/X ≤ 1 := by
  rw [div_le_one (qpos X)]
  exact_mod_cast (card_le_card hA).trans_eq (card_interval X)

lemma avg_norm (hA : A ⊆ interval X) (x : ℤ) : ‖avg A X x‖ ≤ 1 := by
  rw [avg,norm_ofReal_of_nonneg (by positivity)]
  exact avg_le hA

lemma bal_real (A : Finset ℤ) (X : ℕ) (x : ℤ) :
    bal A X x = (((if x ∈ A then 1 else 0 : ℝ) - (A.card : ℝ) / X : ℝ) : ℂ) := by
  by_cases hx : x ∈ A <;> simp [bal,ind,avg,hx]

lemma bal_norm (hA : A ⊆ interval X) (x : ℤ) : ‖bal A X x‖ ≤ 1 := by
  rw [bal_real,Complex.norm_real,Real.norm_eq_abs,abs_le]
  have h := avg_le hA
  have hn : 0 ≤ (A.card : ℝ) / X := by positivity
  split_ifs <;> constructor <;> linarith

omit [NeZero X] [NeZero q] in
lemma residue_trivial {f : ℤ → ℂ} (hf : ∀ x ∈ interval X, ‖f x‖ ≤ 1)
    (t : ℤ) (v : ZMod q) : ‖residue X f t v‖ ≤ X := by
  rw [residue]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _x ∈ interval X, (1:ℝ) := by
      apply sum_le_sum
      intro x hx
      split_ifs
      · exact hf x hx
      · simp
    _ = _ := by simp

omit [NeZero X] in
lemma residue_bal (h : UniformAP A X (δ/2)) (t : ℤ) (v : ZMod q) :
    ‖residue X (bal A X) t v‖ ≤ δ * X := by
  let F := fun s : ℤ ↦ ∑ x ∈ interval X with x ≤ s ∧ x ≡ (v.val:ℤ) [ZMOD q], bal A X x
  have hb (s : ℤ) : ‖F s‖ ≤ δ/2 * X := by
    unfold F
    simp only [bal_real,← Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs]
    exact h q (NeZero.pos _) v.val s
  have he : residue X (bal A X) t v = F X - F (t-1) := by
    simp only [F,residue,sum_filter,← sum_sub_distrib]
    apply sum_congr rfl
    intro x hx
    have hc : x ≡ (v.val:ℤ) [ZMOD q] ↔ (x:ZMod q) = v := by
      rw [← ZMod.intCast_eq_intCast_iff,Int.cast_natCast,ZMod.natCast_zmod_val]
    have hx' := (mem_Icc.mp hx).2
    simp only [hc,hx',true_and]
    by_cases hxt : t ≤ x
    · simp [hxt,show ¬x ≤ t-1 by omega]
    simp [hxt,show x ≤ t-1 by omega]
  rw [he]
  refine (norm_sub_le _ _).trans ?_
  linarith [hb X,hb (t-1)]

omit [NeZero X] in
lemma cancels_bal {f : I → ℤ → ℂ} {g h : ℤ → ℂ}
    (hu : UniformAP A X (δ/2)) (hb : BoxInputs X f g h)
    (he : (∃ i, f i = bal A X) ∨ g = bal A X ∨ h = bal A X) :
    Cancels X f g h δ := by
  intro q hq t p
  let F := fun i ↦ ‖residue X (f i) (t.1 i) (p.1 i)‖
  have hn (i : I) : 0 ≤ F i := norm_nonneg _
  have hf (i : I) : F i ≤ X := residue_trivial (hb.fst i) _ _
  have hg := residue_trivial hb.snd t.2.1 p.2.1
  have hh := residue_trivial hb.thd t.2.2 p.2.2
  have hp (s : Finset I) : ∏ i ∈ s, F i ≤ (X:ℝ)^#s := by
    rw [← prod_const]
    exact prod_le_prod₀ (fun i _ ↦ hn i) (fun i _ ↦ hf i)
  have hp5 : ∏ i, F i ≤ (X:ℝ)^5 := by simpa [I] using hp univ
  rw [weight,norm_mul,norm_mul,norm_prod]
  rcases he with ⟨i,hi⟩|rfl|rfl
  · have hi' : F i ≤ δ * X := by unfold F; rw [hi]; exact residue_bal hu _ _
    have hp4 : ∏ j ∈ univ.erase i, F j ≤ (X:ℝ)^4 := by
      simpa [I,card_erase_of_mem] using hp (univ.erase i)
    have h5 : ∏ i, F i ≤ δ * X * (X:ℝ)^4 := by
      rw [← mul_prod_erase _ _ (mem_univ i)]
      exact mul_le_mul hi' hp4 (prod_nonneg fun j _ ↦ hn j) ((hn i).trans hi')
    refine (mul_le_mul (mul_le_mul h5 hg (norm_nonneg _) ((prod_nonneg fun i _ ↦ hn i).trans h5))
      hh (norm_nonneg _) ?_).trans (le_of_eq (by ring))
    exact mul_nonneg ((prod_nonneg fun i _ ↦ hn i).trans h5) (Nat.cast_nonneg _)
  · refine (mul_le_mul (mul_le_mul hp5 (residue_bal hu t.2.1 p.2.1)
      (norm_nonneg _) (by positivity)) hh (norm_nonneg _) ?_).trans (le_of_eq (by ring))
    exact mul_nonneg (by positivity) ((norm_nonneg _).trans (residue_bal hu t.2.1 p.2.1))
  · exact (mul_le_mul (mul_le_mul hp5 hg (norm_nonneg _) (by positivity))
      (residue_bal hu t.2.2 p.2.2) (norm_nonneg _) (by positivity)).trans (le_of_eq (by ring))

end TruthMines.Results.SevenQuadratics
