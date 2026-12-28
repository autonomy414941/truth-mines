module

public import TruthMines.Results.WilsonSlabOverlap.Joint

@[expose] public section

noncomputable section

namespace TruthMines.Results.WilsonSlabOverlap

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory

/-- Majority of three signs. -/
def majority (a b c : Bool) : Bool := (a && b) || (a && c) || (b && c)

theorem majority_two (g : ℕ → Bool) :
    ∃ i j : ℕ, i < j ∧ j ≤ 2 ∧ g i = majority (g 0) (g 1) (g 2) ∧
      g j = majority (g 0) (g 1) (g 2) := by
  generalize ha : g 0 = a
  generalize hb : g 1 = b
  generalize hc : g 2 = c
  cases a <;> cases b <;> cases c <;>
    first
    | exact ⟨0,1,by decide,by decide,ha,hb⟩
    | exact ⟨0,2,by decide,by decide,ha,hc⟩
    | exact ⟨1,2,by decide,by decide,hb,hc⟩

def jump (g : ℕ → ℕ → Bool) (x y : ℕ) :=
  g x y ≠ g (x+1) y ∨ g x y ≠ g x (y+1)

theorem along (f : ℕ → Bool) {a b : ℕ} (hab : a ≤ b)
    (h : ∀ i, a ≤ i → i < b → f i = f (i+1)) : f a = f b := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    exact (ih fun i hi h' => h i hi (by omega)).trans (h _ hk (by omega))

/-- Walk down or up to a horizontal row, then to the other column, then
to the destination. All sampled edges have positive orientation. -/
theorem across (g : ℕ → ℕ → Bool) {a b l u : ℕ} (r : ℕ) (hab : a ≤ b)
    (hr : l ≤ r ∧ r ≤ u) (ha : l ≤ a ∧ a ≤ u) (hb : l ≤ b-64 ∧ b-64 ≤ u)
    (h : g a a ≠ g b (b-64)) :
    ∃ x y : ℕ, a ≤ x ∧ x ≤ b ∧ l ≤ y ∧ y ≤ u ∧
      (y = r ∨ x = a ∨ x = b) ∧ jump g x y := by
  by_contra! hn
  have col (x) (hx : x = a ∨ x = b) (i j) (hi : l ≤ i ∧ i ≤ u) (hj : l ≤ j ∧ j ≤ u) :
      g x i = g x j := by
    have hh (s t) (hs : l ≤ s) (ht : t ≤ u) (hst : s ≤ t) : g x s = g x t := by
      refine along (g x) hst fun k hk hk' => ?_
      exact of_not_not fun he =>
        hn x k (by omega) (by omega) (by omega) (by omega) (Or.inr hx) (Or.inr he)
    rcases le_total i j with h'|h'
    · exact hh i j hi.1 hj.2 h'
    · exact (hh j i hj.1 hi.2 h').symm
  have row : g a r = g b r := by
    refine along (fun i => g i r) hab fun k hk hk' => ?_
    exact of_not_not fun he => hn k r hk hk'.le hr.1 hr.2 (Or.inl rfl) (Or.inl he)
  exact h ((col a (Or.inl rfl) a r ha hr).trans
    (row.trans (col b (Or.inr rfl) r (b-64) hr hb)))

abbrev Mark := Fin 97 × Fin 33

def apart (p q : Mark) : Prop :=
  p.1.val + 16 ≤ q.1.val ∨ q.1.val + 16 ≤ p.1.val ∨
    p.2.val + 16 ≤ q.2.val ∨ q.2.val + 16 ≤ p.2.val

abbrev Split := {p : Mark × Mark // apart p.1 p.2}

def diagonal (g : ℕ → ℕ → Bool) (x : ℕ) := majority (g x 0) (g (x+16) 16) (g (x+32) 32)

/-- The two supporting pairs give disjoint paths, one via row zero and
one via row 32. There is a disagreement on each path. -/
theorem two_paths (g : ℕ → ℕ → Bool) (h : diagonal g 0 ≠ diagonal g 64) :
    ∃ p : Split, jump g p.1.1.1 p.1.1.2 ∧ jump g p.1.2.1 p.1.2.2 := by
  have choose (x : ℕ) : ∃ i j : ℕ, i < j ∧ j ≤ 2 ∧
      g (x+16*i) (16*i) = diagonal g x ∧ g (x+16*j) (16*j) = diagonal g x :=
    majority_two fun k => g (x+16*k) (16*k)
  obtain ⟨i,j,hij,hj,hi,hj'⟩ := choose 0
  obtain ⟨k,l,hkl,hl,hk,hl'⟩ := choose 64
  simp only [zero_add] at hi hj'
  obtain ⟨x,y,hx,hx',hy,hy',hs,hg⟩ := across g (a:=16*i) (b:=64+16*k)
    (l:=0) (u:=16) 0 (by omega) (by omega) (by omega) (by omega) (by
      rw [Nat.add_sub_cancel_left,hi,hk]; exact h)
  obtain ⟨z,w,hz,hz',hw,hw',ht,hg'⟩ := across g (a:=16*j) (b:=64+16*l)
    (l:=16) (u:=32) 32 (by omega) (by omega) (by omega) (by omega) (by
      rw [Nat.add_sub_cancel_left,hj',hl']; exact h)
  let a : Mark := (⟨x,by omega⟩,⟨y,by omega⟩)
  let b : Mark := (⟨z,by omega⟩,⟨w,by omega⟩)
  exact ⟨⟨(a,b),by simp only [apart,a,b]; omega⟩,hg,hg'⟩

end TruthMines.Results.WilsonSlabOverlap
