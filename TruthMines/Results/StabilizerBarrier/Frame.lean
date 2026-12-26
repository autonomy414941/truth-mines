module

public import TruthMines.Results.StabilizerBarrier.Statement
import Mathlib.Tactic.Linarith

/-!
# Pauli involutions and their signed eigenspaces
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.StabilizerBarrier

open Finset
open scoped InnerProductSpace Classical ComplexConjugate

variable {Ω : Type} [Fintype Ω] {l m : ℕ}

namespace Frame

variable (F : Frame Ω l)

theorem twice (a : Label l) (v : Vec Ω) : F.W a (F.W a v) = v :=
  congrArg (fun A : Op Ω => A v) (F.involution a)

theorem isometry (a : Label l) (v w : Vec Ω) :
    ⟪F.W a v, F.W a w⟫_ℂ = ⟪v,w⟫_ℂ := by
  rw [F.symmetric a, F.twice]

theorem norm_word (a : Label l) (v : Vec Ω) : ‖F.W a v‖ = ‖v‖ := by
  have h := congrArg RCLike.re (F.isometry a v v)
  rw [inner_self_eq_norm_sq, inner_self_eq_norm_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

def definite (a : Label l) (v : Vec Ω) := F.W a v = v ∨ F.W a v = -v

def signed (v : Vec Ω) (a : Label l) : Op Ω :=
  if F.W a v = v then F.W a else -F.W a

theorem signed_cases (v : Vec Ω) (a : Label l) :
    F.signed v a = F.W a ∨ F.signed v a = -F.W a := by
  unfold signed
  split <;> simp

theorem sign_self {a : Label l} {v : Vec Ω} (h : F.definite a v) :
    F.signed v a v = v := by
  unfold signed
  split
  · assumption
  · rename_i h'
    simp [h.resolve_left h']

theorem signed_symm (v : Vec Ω) (a : Label l) : (F.signed v a).IsSymmetric := by
  rcases F.signed_cases v a with h|h
  · rw [h]; exact F.symmetric _
  · rw [h]
    intro x y
    simp [F.symmetric a x y]

theorem signed_sq (v : Vec Ω) (a : Label l) (w : Vec Ω) :
    F.signed v a (F.signed v a w) = w := by
  rcases F.signed_cases v a with h|h <;> simp [h, F.twice]

theorem norm_signed (v : Vec Ω) (a : Label l) (w : Vec Ω) :
    ‖F.signed v a w‖ = ‖w‖ := by
  rcases F.signed_cases v a with h|h <;> simp [h, F.norm_word]

theorem signed_comm {a b : Label l} (v : Vec Ω) (h : Commute (F.W a) (F.W b)) :
    Commute (F.signed v a) (F.signed v b) := by
  rcases F.signed_cases v a with ha|ha <;> rcases F.signed_cases v b with hb|hb <;>
    rw [ha,hb]
  · exact h
  · exact h.neg_right
  · exact h.neg_left
  · exact h.neg_left.neg_right

theorem anti {a b : Label l} (h : ¬Commute (F.W a) (F.W b)) (v : Vec Ω) :
    F.W a (F.W b v) = - F.W b (F.W a v) :=
  congrArg (fun A : Op Ω => A v) ((F.signs a b).resolve_left h)

theorem anti_zero {a b : Label l} (h : ¬Commute (F.W a) (F.W b))
    {u : Vec Ω} (hu : F.definite a u) : ⟪u,F.W b u⟫_ℂ = 0 := by
  have e := F.isometry a u (F.W b u)
  rw [F.anti h] at e
  have e' : -⟪u,F.W b u⟫_ℂ = ⟪u,F.W b u⟫_ℂ := by
    rcases hu with hu|hu <;> simpa [hu] using e
  exact neg_eq_self.mp e'

theorem comm_of_definite {a b : Label l} {u : Vec Ω} (hu : u ≠ 0)
    (ha : F.definite a u) (hb : F.definite b u) :
    Commute (F.W a) (F.W b) := by
  by_contra h
  have hz := F.anti_zero h ha
  rcases hb with hb|hb <;> simp [hb,hu] at hz

def Compatible (T : Finset (Label l)) :=
  ∀ a ∈ T, ∀ b ∈ T, Commute (F.W a) (F.W b)

def fixed (v : Vec Ω) (T : Finset (Label l)) : Submodule ℂ (Vec Ω) where
  carrier := {x | ∀ a ∈ T, F.signed v a x = x}
  zero_mem' _ _ := map_zero _
  add_mem' hx hy a ha := by rw [map_add, hx a ha, hy a ha]
  smul_mem' r _ hx a ha := by rw [map_smul, hx a ha]

@[simp] theorem mem_fixed (v : Vec Ω) (T : Finset (Label l)) (x : Vec Ω) :
    x ∈ F.fixed v T ↔ ∀ a ∈ T, F.signed v a x = x := Iff.rfl

theorem fixed_definite {x v : Vec Ω} {a : Label l} (h : F.signed v a x = x) :
    F.definite a x := by
  rcases F.signed_cases v a with ha|ha
  · exact Or.inl (ha ▸ h)
  · right
    rw [ha,LinearMap.neg_apply] at h
    exact neg_eq_iff_eq_neg.mp h

end Frame

end TruthMines.Results.StabilizerBarrier
