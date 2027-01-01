module

public import Mathlib.Data.List.Rotate
public import Mathlib.Data.List.Count
import Mathlib.Tactic

/-! # The balanced diameter used by finite Hilbert--Schmidt ring reflection

A marked cyclic word of positive even length admits a diameter whose two
open semicircles each contain at most half the marked sites, and at least
one contains strictly fewer than half. The endpoint sites are not counted.
-/

@[expose] public section
set_option autoImplicit false

namespace TruthMines.Results.YangMills4DMassGap.EvenRing

variable {α : Type*}

private theorem split_even_word (l : List α) {h : ℕ} (hh : 0 < h)
    (hl : l.length = 2*h) :
    ∃ x a y b, l = (x :: a) ++ (y :: b) ∧ a.length+1 = h ∧ b.length+1 = h := by
  have hp : (l.take h).length = h := by simp; omega
  have hq : (l.drop h).length = h := by simp; omega
  have he := List.take_append_drop h l
  generalize hpa : l.take h = p at hp he
  generalize hqa : l.drop h = q at hq he
  cases p with
  | nil => simp at hp; omega
  | cons x a =>
    cases q with
    | nil => simp at hq; omega
    | cons y b => exact ⟨x,a,y,b,he.symm,by simpa using hp,by simpa using hq⟩

private def halfCount (mark : α → Bool) (h : ℕ) (l : List α) : ℕ :=
  (l.take h).countP mark

private theorem halfCount_split (mark : α → Bool) {h : ℕ}
    (x y : α) (a b : List α) (ha : a.length+1=h) :
    halfCount mark h ((x::a)++(y::b)) = a.countP mark + if mark x then 1 else 0 := by
  have he : (x::a).length = h := by simpa using ha
  unfold halfCount
  rw [List.take_append_of_le_length he.ge, List.take_of_length_le he.le]
  cases hx : mark x <;> simp [hx, Nat.add_comm]

private theorem halfCount_cross (mark : α → Bool) {h : ℕ}
    (x y : α) (a b : List α) (ha : a.length+1=h) :
    halfCount mark h (((x::a)++(y::b)).rotate 1) =
      a.countP mark + if mark y then 1 else 0 := by
  have he : (a++[y]).length = h := by simpa using ha
  have hs : ((x::a)++(y::b)).rotate 1 = (a++[y])++(b++[x]) := by
    simp [List.append_assoc]
  unfold halfCount
  rw [hs, List.take_append_of_le_length he.ge, List.take_of_length_le he.le]
  simp

private theorem halfCount_antipode (mark : α → Bool) {h : ℕ}
    (l : List α) (hh : 0<h) (hl : l.length=2*h) :
    halfCount mark h l + halfCount mark h (l.rotate h) = l.countP mark := by
  obtain ⟨x,a,y,b,rfl,ha,hb⟩ := split_even_word l hh hl
  have he : (x::a).length=h := by simpa using ha
  rw [← he, List.rotate_append_length_eq, he, halfCount_split mark x y a b ha,
      halfCount_split mark y x b a hb]
  cases hx : mark x <;> cases hy : mark y <;> simp [hx,hy] <;> omega

/-- The balanced cut in the actual cyclic order of a marked even word.
The two displayed list tails are precisely the open semicircles. -/
theorem exists_balanced_diameter (mark : α → Bool) (l : List α)
    {h : ℕ} (hh : 0<h) (hl : l.length=2*h) (hr : 0<l.countP mark) :
    ∃ j x a y b, l.rotate j = (x::a)++(y::b) ∧
      a.length+1=h ∧ b.length+1=h ∧
      2*a.countP mark≤l.countP mark ∧
      2*b.countP mark≤l.countP mark ∧
      (2*a.countP mark<l.countP mark ∨ 2*b.countP mark<l.countP mark) := by
  by_contra! hnone
  let r := l.countP mark
  let F (j : ℕ) := halfCount mark h (l.rotate j)
  have hcnt (j : ℕ) : (l.rotate j).countP mark=r :=
    (List.rotate_perm l j).countP_eq mark
  have hanti (j : ℕ) : F j+F (j+h)=r := by
    simpa only [F, List.rotate_rotate,hcnt] using
      halfCount_antipode mark (l.rotate j) hh (by simpa using hl)
  have hstep (j : ℕ) : F (j+1)≤F j+1 ∧ F j≤F(j+1)+1 := by
    obtain ⟨x,a,y,b,he,ha,hb⟩ :=
      split_even_word (l.rotate j) hh (by simpa using hl)
    have h₁ : F j = a.countP mark + if mark x then 1 else 0 := by
      rw [F, he, halfCount_split mark x y a b ha]
    have h₂ : F (j+1) = a.countP mark + if mark y then 1 else 0 := by
      rw [F, ← List.rotate_rotate,he,halfCount_cross mark x y a b ha]
    cases hx:mark x <;> cases hy:mark y <;> simp [hx,hy] at h₁ h₂ <;> omega
  -- A crossing from strictly below half to at least half must cut a marked
  -- right endpoint and an unmarked left endpoint.
  have hcross (j : ℕ) (hj : 2*F j<r) (hj' : r≤2*F(j+1)) : False := by
    obtain ⟨x,a,y,b,he,ha,hb⟩ :=
      split_even_word (l.rotate j) hh (by simpa using hl)
    have h₁ : F j = a.countP mark + if mark x then 1 else 0 := by
      rw [F,he,halfCount_split mark x y a b ha]
    have h₂ : F (j+1) = a.countP mark + if mark y then 1 else 0 := by
      rw [F,← List.rotate_rotate,he,halfCount_cross mark x y a b ha]
    have hc := hcnt j
    rw [he,List.countP_append] at hc
    have hx : mark x=false := by
      cases hx:mark x <;> cases hy:mark y <;> simp [hx,hy] at h₁ h₂ ⊢ <;> omega
    have hy : mark y=true := by
      cases hy:mark y <;> simp [hx,hy] at h₁ h₂ ⊢ <;> omega
    simp [hx,hy] at hc h₁ h₂
    exact hnone j x a y b he ha hb (by omega) (by omega) (Or.inl (by omega))
  have hnolow (j : ℕ) : ¬2*F j<r := by
    intro hj
    have hall (k : ℕ) : 2*F (j+k)<r := by
      induction k with
      | zero => simpa using hj
      | succ k ih =>
        by_contra! hk
        exact hcross (j+k) ih (by simpa [Nat.add_assoc] using hk)
    have ha := hall h
    have hsum := hanti j
    omega
  have hbal (j : ℕ) : 2*F j=r := by
    have h₁ := hnolow j
    have h₂ := hnolow (j+h)
    have h₃ := hanti j
    omega
  obtain ⟨x,hx,hmark⟩ := List.countP_pos_iff.mp hr
  obtain ⟨pre,post,hdecomp⟩ := List.mem_iff_append.mp hx
  have hrot : l.rotate pre.length=x::(post++pre) := by
    rw [hdecomp,List.rotate_append_length_eq]; rfl
  obtain ⟨x',a,y,b,he,ha,hb⟩ :=
    split_even_word (l.rotate pre.length) hh (by simpa using hl)
  have hxx : x'=x := by
    rw [hrot] at he
    exact (List.cons.inj he).1.symm
  subst x'
  have h₁ := hbal pre.length
  have h₂ := hbal (pre.length+1)
  have hcnt' := hcnt pre.length
  rw [F,he,halfCount_split mark x y a b ha] at h₁
  rw [F,← List.rotate_rotate,he,halfCount_cross mark x y a b ha] at h₂
  rw [he,List.countP_append] at hcnt'
  have hy : mark y=true := by
    cases hy:mark y <;> simp [hmark,hy] at h₁ h₂ ⊢ <;> omega
  simp [hmark,hy] at h₁ h₂ hcnt'
  exact hnone pre.length x a y b he ha hb (by omega) (by omega) (Or.inl (by omega))

end TruthMines.Results.YangMills4DMassGap.EvenRing
