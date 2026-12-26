module

public import TruthMines.Results.IdealOscillation.Marker

/-!
# An ideal with two independent copies of the marker

The parity at a boundary point may require membership in one of
the two marker ideals. The mixed scalar term prevents parity
requirements when both scalar exponents are positive.
-/

@[expose] public section

namespace TruthMines.Results.IdealOscillation

open Core.Combinatorics

inductive Slot
  | u | v | a | b
  deriving DecidableEq

open Slot

instance : Fintype Slot := ⟨{u,v,a,b},fun i => by cases i <;> decide⟩

abbrev Scalars := Slot → ℕ
abbrev Tags (W : Type) := W ⊕ W
abbrev Vars (W : Type) := Tags W ⊕ Slot
abbrev Exp (W : Type) := Vars W → ℕ

def coord (i j s t : ℕ) : Scalars
  | u => i
  | v => j
  | a => s
  | b => t

def quota (k : ℕ) (x : Scalars) :=
  4*k ≤ x u + x v ∧ 2*k ≤ x a + x b ∧ k ≤ x u + x a ∧ k ≤ x v + x a

def needA (k : ℕ) (x : Scalars) :=
  x u + x v = 4*k ∧ x b = 0 ∧ x u % 2 ≠ 0

def needB (k : ℕ) (x : Scalars) :=
  x u + x v = 4*k ∧ x a = 0 ∧ x u % 2 ≠ k % 2

variable {W : Type}

def point (x y : W → ℕ) (s : Scalars) : Exp W := Sum.elim (Sum.elim x y) s

variable [Fintype W] [DecidableEq W] (J : Marker W)

def tagA := {z : Tags W → ℕ | left z ∈ family J.D}
def tagB := {z : Tags W → ℕ | right z ∈ family J.D}

theorem tagA_up : Upper (tagA J) :=
  fun _ h _ he => Up.mono J.up h (fun i => he (.inl i))

theorem tagB_up : Upper (tagB J) :=
  fun _ h _ he => Up.mono J.up h (fun i => he (.inr i))

def Rule (k : ℕ) (x : Exp W) :=
  quota k (right x) ∧ (needA k (right x) → left x ∈ tagA J) ∧
    (needB k (right x) → left x ∈ tagB J)

def ideal : Set (Exp W) := {x | Rule J 1 x}

theorem rule_zero (x : Exp W) : Rule J 0 x := by
  unfold Rule quota needA needB
  refine ⟨by omega, fun h => ?_, fun h => ?_⟩ <;> omega

theorem rule_add {m k : ℕ} {x y : Exp W} (hx : Rule J m x) (hy : Rule J k y) :
    Rule J (m+k) (x+y) := by
  obtain ⟨h,h₁,h₂⟩ := hx
  obtain ⟨g,g₁,g₂⟩ := hy
  unfold quota at h g
  have he : right (x+y) = right x + right y := rfl
  have hl : left x ≤ left (x+y) := fun i => Nat.le_add_right _ _
  have hr : left y ≤ left (x+y) := fun i => Nat.le_add_left _ _
  unfold Rule
  rw [he]
  refine ⟨by simp only [quota,Pi.add_apply]; omega, fun ha => ?_, fun hb => ?_⟩
  · have hor : needA m (right x) ∨ needA k (right y) := by
      simp only [needA, Pi.add_apply] at ha ⊢
      omega
    exact hor.elim (fun t => tagA_up J _ (h₁ t) _ hl) (fun t => tagA_up J _ (g₁ t) _ hr)
  have hor : needB m (right x) ∨ needB k (right y) := by
    simp only [needB, Pi.add_apply] at hb ⊢
    omega
  exact hor.elim (fun t => tagB_up J _ (h₂ t) _ hl) (fun t => tagB_up J _ (g₂ t) _ hr)

theorem ideal_ok : (ideal J).Nonempty ∧ 0 ∉ ideal J ∧ Upper (ideal J) := by
  refine ⟨⟨point 0 0 (coord 2 2 1 1),?_⟩, ?_, fun x hx y hle => ?_⟩
  · simp [ideal,Rule,quota,needA,needB,right,point,coord]
  · simp [ideal,Rule,quota,right]
  have h : Rule J (1+0) (x+(y-x)) := rule_add J hx (rule_zero J _)
  have he : x + (y-x) = y := funext fun i => Nat.add_sub_of_le (hle i)
  rwa [he] at h

end TruthMines.Results.IdealOscillation
