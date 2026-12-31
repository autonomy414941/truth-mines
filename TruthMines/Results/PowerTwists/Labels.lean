module

public import TruthMines.Results.PowerTwists.Statement
public import TruthMines.Results.PowerTwists.Classes
public import TruthMines.Core.NumberTheory.PowerFree.BinaryForms
public import TruthMines.Core.NumberTheory.PowerFree.IntegerBoxes

/-!
# Signed and absolute twist labels
-/

@[expose] public section

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree TruthMines.Core.NumberTheory.PowerFree.BinaryForms
open scoped Classical Topology

noncomputable section

namespace PowerTwists

open TruthMines.Core.NumberTheory.PowerFree.IntegerBoxes (box mem_box)

def labels (F : ℤ[X]) (m : ℕ) (D : ℝ) := (twists F m D).image Int.natAbs

def represents (F : ℤ[X]) (m d : ℕ) (p : Point) :=
  prim p ∧ Related m |(ratPoly F).eval (ratio p)| d

variable {F : ℤ[X]} {m d : ℕ} {D : ℝ}

lemma mem_labels : d ∈ labels F m D ↔ (d:ℝ) ≤ D ∧ Free m d ∧ ∃ p, represents F m d p := by
  unfold labels twists
  simp only [mem_image,mem_filter,mem_box,RingHom.ext_int (algebraMap ℤ ℚ) (Int.castRingHom ℚ)]
  constructor
  · rintro ⟨z,⟨h,hf,x,y,hy,he⟩,rfl⟩
    refine ⟨by simpa only [Nat.cast_natAbs,Int.cast_abs] using h,hf,
      reprPt x,prim_repr x,|y|,abs_pos.mpr hy,?_⟩
    rw [ratio_repr,ratPoly,← he,abs_mul,abs_pow,Nat.cast_natAbs,Int.cast_abs]
  rintro ⟨h,hf,p,_,y,hy,he⟩
  let x := ratio p
  let u := (ratPoly F).eval x
  rcases le_total 0 u with ha|ha
  · refine ⟨d,⟨by simpa using h,by simpa using hf,x,y,hy.ne',?_⟩,by simp⟩
    rw [Int.cast_natCast,← he,abs_of_nonneg ha]
    rfl
  refine ⟨-(d:ℤ),⟨by simpa using h,by simpa using hf,x,y,hy.ne',?_⟩,by simp⟩
  rw [Int.cast_neg,Int.cast_natCast,neg_mul,← he,abs_of_nonpos ha,neg_neg]
  rfl

lemma size_compare (F : ℤ[X]) (m : ℕ) (D : ℝ) :
    #(labels F m D) ≤ #(twists F m D) ∧ #(twists F m D) ≤ 2 * #(labels F m D) := by
  refine ⟨card_image_le,?_⟩
  apply card_le_mul_card_image
  intro n _
  apply le_trans (b := #({(n:ℤ),-(n:ℤ)} : Finset ℤ))
  · apply card_le_card
    intro z hz
    obtain ⟨_,rfl⟩ := mem_filter.mp hz
    simp only [mem_insert,mem_singleton,Int.natCast_natAbs]
    rcases le_total 0 z with h|h
    · exact Or.inl (abs_of_nonneg h).symm
    right; rw [abs_of_nonpos h,neg_neg]
  exact card_insert_le .. |>.trans (by simp)

theorem scale_labels {G : ℤ[X]} {n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (h : ∀ x : ℚ, ∃ z : ℚ, Related m |(ratPoly G).eval z| (n*|(ratPoly F).eval x|)) :
    #(labels F m D) ≤ #(labels G m (n*D)) := by
  have hh (d : ℕ) (hd : d ∈ labels F m D) : ∃ t ∈ labels G m (n*D), Related m (↑(n*d)) t := by
    obtain ⟨hb,hf,p,_,hr⟩ := mem_labels.mp hd
    have hp := Nat.pos_of_ne_zero (free_ne_zero hf)
    obtain ⟨t,y,ht,hy,he⟩ := factor_out hm (show n*d ≠ 0 by positivity)
    have hu := related_nat hy he
    obtain ⟨z,hz⟩ := h (ratio p)
    refine ⟨t,mem_labels.mpr ⟨?_,ht,reprPt z,prim_repr _,?_⟩,hu⟩
    · have hle : t ≤ n*d := Nat.le_of_dvd (by positivity) ⟨_,he⟩
      exact (Nat.cast_le.mpr hle).trans (by rw [Nat.cast_mul]; gcongr)
    rw [ratio_repr]
    refine hz.trans ?_
    rw [Nat.cast_mul] at hu
    exact (hr.mul n).trans hu
  choose! g hg hr using hh
  apply card_le_card_of_injOn g hg
  intro d hd e he hx
  have ht := hr d hd
  rw [hx] at ht
  have hu := ht.trans (hr e he).symm
  obtain ⟨t,ht,hte⟩ := hu
  rw [Nat.cast_mul,Nat.cast_mul,mul_assoc] at hte
  exact unique_label (mem_labels.mp hd).2.1 (mem_labels.mp he).2.1
    ⟨t,ht,mul_left_cancel₀ (by positivity : (n:ℚ) ≠ 0) hte⟩

end PowerTwists
