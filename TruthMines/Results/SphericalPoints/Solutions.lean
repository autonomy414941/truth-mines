module

public import TruthMines.Results.SphericalPoints.Stabilizer
public import TruthMines.Results.SphericalPoints.Radius

/-!
# Primitive positive integral solutions and lifts up to a height
-/

@[expose] public section

noncomputable section

open Finset

namespace SphericalPoints

variable {s : Signature} {e : Equation} {x : Slot → ℤ} {X B : ℝ}

def realVec (x : Slot → ℤ) (i : Slot) : ℝ := x i

structure Solution (s : Signature) (e : Equation) (B : ℝ) (x : Slot → ℤ) : Prop where
  pos : ∀ i, 0 < x i
  primitive : Primitive s e x
  relation : Relation s e.A x
  bound : height s e (realVec x) ≤ B

lemma Solution.upper (h : Solution s e B x) (i : Slot) : (x i : ℝ) ≤ B := by
  have hx : 1 ≤ (x i : ℝ) := by exact_mod_cast Int.add_one_le_of_lt (h.pos i)
  apply le_trans _ ((term_le _ _ _ i).trans h.bound)
  rw [term, realVec, abs_of_pos (zero_lt_one.trans_le hx)]
  exact (le_self_pow₀ hx (s.ppos i).ne').trans
    (le_mul_of_one_le_left (by positivity) (e.lower i))

def solutions (s : Signature) (e : Equation) (B : ℝ) : Finset (Slot → ℤ) := by
  classical
  exact (Fintype.piFinset fun _ : Slot => Icc 1 ⌊B⌋).filter (Solution s e B)

lemma mem_solutions : x ∈ solutions s e B ↔ Solution s e B x := by
  classical
  rw [solutions, mem_filter, and_iff_right_of_imp]
  exact fun h => Fintype.mem_piFinset.mpr fun i =>
    mem_Icc.mpr ⟨h.pos i,Int.le_floor.mpr (h.upper i)⟩

def window (R : ℝ) : Finset ℤ := Icc ⌈-R⌉ ⌊R⌋

lemma mem_window {R : ℝ} {a : ℤ} : a ∈ window R ↔ |(a : ℝ)| ≤ R := by
  rw [window, mem_Icc, Int.ceil_le, Int.le_floor, abs_le]

namespace Small

variable (f : Small s e) {u : ℤ × ℤ}

def points (X : ℝ) : Finset (ℤ × ℤ) := by
  classical
  let I := window (radius s e * X)
  exact (I ×ˢ I).filter fun u => ∃ x ∈ solutions s e (X^s.m), Lift f.val u x

lemma mem_points (hX : 0 < X) :
    u ∈ f.points X ↔ ∃ x ∈ solutions s e (X^s.m), Lift f.val u x := by
  classical
  rw [points, mem_filter, and_iff_right_of_imp]
  rintro ⟨x,hx,hu⟩
  have hh := (mem_solutions.mp hx).bound
  have he : coords s (f.val.over ℝ) (liftVec ℝ u) = realVec x := funext hu.real
  rw [← he] at hh
  rw [mem_product, mem_window, mem_window]
  exact f.inside hX hh

def fiber (X : ℝ) (x : Slot → ℤ) : Finset (ℤ × ℤ) := by
  classical
  exact (f.points X).filter fun u => Lift f.val u x

lemma mem_fiber (hX : 0 < X) (hx : x ∈ solutions s e (X^s.m)) :
    u ∈ f.fiber X x ↔ Lift f.val u x := by
  classical
  rw [fiber, mem_filter, and_iff_right_of_imp]
  exact fun h => (f.mem_points hX).mpr ⟨x,hx,h⟩

end Small

end SphericalPoints
