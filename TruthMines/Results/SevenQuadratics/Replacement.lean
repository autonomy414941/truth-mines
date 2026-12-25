module

public import TruthMines.Results.SevenQuadratics.Balanced

/-! Replace the seven indicator functions by constants one at a time. -/

@[expose] public section

open Finset
open scoped Classical
noncomputable section

namespace TruthMines.Results.SevenQuadratics

variable {X : ℕ} {A : Finset ℤ} {Q : Form} {n : ℤ}

lemma weighted_ind (Q : Form) (hA : A ⊆ interval X) (n : ℤ) :
    weighted Q X (fun _ ↦ ind A) (ind A) (ind A) n = (reps Q A n : ℂ) := by
  have he (p : Pts ℤ) : weight (fun _ ↦ ind A) (ind A) (ind A) p =
      if p ∈ box A then 1 else 0 := by
    simp only [weight,ind,prod_boole,mem_univ,forall_const,mem_box]
    split_ifs <;> simp <;> tauto
  have hs : box A ⊆ box (interval X) := by
    intro p hp
    obtain ⟨hx,hy,hz⟩ := mem_box.mp hp
    exact mem_box.mpr ⟨fun i ↦ hA (hx i),hA hy,hA hz⟩
  simp only [weighted,he,sum_boole,reps]
  congr 2
  ext p
  simp only [mem_filter]
  exact ⟨fun h ↦ ⟨h.2,h.1.2⟩,fun h ↦ ⟨⟨hs h.1,h.2⟩,h.1⟩⟩

lemma weighted_avg (Q : Form) (X : ℕ) (A : Finset ℤ) (n : ℤ) :
    weighted Q X (fun _ ↦ avg A X) (avg A X) (avg A X) n =
      (((A.card : ℝ) / X)^7 * reps Q (interval X) n : ℝ) := by
  simp only [weighted,weight,avg,prod_const,card_univ,show Fintype.card I = 5 by rfl,
    sum_const,nsmul_eq_mul,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_natCast,reps]
  ring

def varying (A : Finset ℤ) (X : ℕ) (s : Finset I) (i : I) :=
  if i ∈ s then ind A else avg A X

lemma change_one (s : Finset I) (i : I) (hi : i ∉ s) (Q : Form) (X : ℕ)
    (A : Finset ℤ) (n : ℤ) :
    weighted Q X (varying A X (insert i s)) (ind A) (ind A) n -
    weighted Q X (varying A X s) (ind A) (ind A) n =
    weighted Q X (fun j ↦ if j = i then bal A X else varying A X s j) (ind A) (ind A) n := by
  unfold weighted
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro p _
  have hx : (∏ j ∈ univ.erase i, varying A X (insert i s) j (p.1 j)) =
      (∏ j ∈ univ.erase i, varying A X s j (p.1 j)) := by
    exact prod_congr rfl fun j hj ↦ by simp [varying,(mem_erase.mp hj).1]
  have hy : (∏ j ∈ univ.erase i,
      (if j = i then bal A X else varying A X s j) (p.1 j)) =
      (∏ j ∈ univ.erase i, varying A X s j (p.1 j)) := by
    exact prod_congr rfl fun j hj ↦ by simp [(mem_erase.mp hj).1]
  simp only [weight,← mul_prod_erase univ _ (mem_univ i),hx,hy,ite_true,bal]
  simp [varying,hi,sub_mul]

def SingleError (Q : Form) (X : ℕ) (A : Finset ℤ) (n : ℤ) (E : ℝ) :=
  ∀ (f : I → ℤ → ℂ) (g h : ℤ → ℂ), BoxInputs X f g h →
    ((∃ i, f i = bal A X) ∨ g = bal A X ∨ h = bal A X) → ‖weighted Q X f g h n‖ ≤ E

variable [NeZero X] {E : ℝ}

lemma replace_first (hA : A ⊆ interval X) (h : SingleError Q X A n E) (s : Finset I) :
    dist (weighted Q X (varying A X s) (ind A) (ind A) n)
      (weighted Q X (fun _ ↦ avg A X) (ind A) (ind A) n) ≤ (#s:ℝ) * E := by
  induction s using Finset.induction_on with
  | empty =>
    have he : varying A X ∅ = fun _ ↦ avg A X := by funext i; simp [varying]
    simp [he]
  | insert i s hi ih =>
    refine (dist_triangle _ (weighted Q X (varying A X s) (ind A) (ind A) n) _).trans ?_
    rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm _ E]
    apply add_le_add _ ih
    rw [dist_eq_norm,change_one s i hi]
    apply h
    · refine ⟨?_,fun x _ ↦ ind_norm _ _,fun x _ ↦ ind_norm _ _⟩
      intro j x _
      dsimp [varying]
      split_ifs
      · exact bal_norm hA _
      · exact ind_norm _ _
      · exact avg_norm hA _
    · exact Or.inl ⟨i,by simp⟩

lemma replace_last (hA : A ⊆ interval X) (h : SingleError Q X A n E) :
    dist (weighted Q X (fun _ ↦ avg A X) (ind A) (ind A) n)
      (weighted Q X (fun _ ↦ avg A X) (avg A X) (avg A X) n) ≤ E + E := by
  let f := fun _ : I ↦ avg A X
  refine (dist_triangle _ (weighted Q X f (avg A X) (ind A) n) _).trans ?_
  rw [dist_eq_norm,dist_eq_norm]
  have hy : weighted Q X f (ind A) (ind A) n - weighted Q X f (avg A X) (ind A) n =
      weighted Q X f (bal A X) (ind A) n := by
    simp only [weighted,← sum_sub_distrib,weight,bal,mul_sub,sub_mul]
  have hz : weighted Q X f (avg A X) (ind A) n - weighted Q X f (avg A X) (avg A X) n =
      weighted Q X f (avg A X) (bal A X) n := by
    simp only [weighted,← sum_sub_distrib,weight,bal,mul_sub]
  rw [hy,hz]
  exact add_le_add
    (h _ _ _ ⟨fun _ _ _ ↦ avg_norm hA _,fun _ _ ↦ bal_norm hA _,fun _ _ ↦ ind_norm _ _⟩
      (Or.inr (Or.inl rfl)))
    (h _ _ _ ⟨fun _ _ _ ↦ avg_norm hA _,fun _ _ ↦ avg_norm hA _,fun _ _ ↦ bal_norm hA _⟩
      (Or.inr (Or.inr rfl)))

lemma replace_all (hA : A ⊆ interval X) (h : SingleError Q X A n E) :
    |(reps Q A n : ℝ) - ((A.card : ℝ) / X) ^ 7 * reps Q (interval X) n| ≤ 7 * E := by
  have he := (dist_triangle _ _ _).trans
    (add_le_add (replace_first hA h univ) (replace_last hA h))
  have hs : varying A X univ = fun _ ↦ ind A := by funext i; simp [varying]
  rw [hs,weighted_ind Q hA,weighted_avg,dist_eq_norm,card_univ,
    show Fintype.card I = 5 by rfl,← Complex.ofReal_natCast,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs] at he
  exact he.trans (le_of_eq (by push_cast; ring))

end TruthMines.Results.SevenQuadratics
