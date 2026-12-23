module

public import TruthMines.SevenMonodromy.Coordinates

/-!
# Rational irreducibility of the common monodromy

Use the first three cones to extract a nonzero vector on the third
real-multiplication line. Two reflections generate every rational
vector there. The remaining two pairs follow by projection.
-/

@[expose] public section


namespace TruthMines.SevenMonodromy

open Matrix
open scoped Matrix


noncomputable section

/-- Stability under the first three cone generators. -/
structure Stable (W : Submodule ℚ Six) : Prop where
  a₀ : ∀ x ∈ W, action local0 x ∈ W
  a₁ : ∀ x ∈ W, action local1 x ∈ W
  a₂ : ∀ x ∈ W, action local2 x ∈ W

namespace Stable

variable {W : Submodule ℚ Six} (h : Stable W)

include h

theorem project {v : Six} (vW : v ∈ W) : P v ∈ W := W.add_mem vW (h.a₀ v vW)

theorem first {v : Six} (vW : v ∈ W) : R v ∈ W := W.sub_mem vW (h.a₁ v vW)

theorem second {v : Six} (vW : v ∈ W) : S v ∈ W := W.sub_mem vW (h.a₂ v vW)

theorem on_axis (hW : W ≠ ⊥) : ∃ x y, (x ≠ 0 ∨ y ≠ 0) ∧ axis x y ∈ W := by
  by_contra! bad
  have hz {v : Six} (hv : v ∈ W) : P v = 0 := by
    have hp := h.project hv
    rw [projection] at hp ⊢
    have z (x y : ℚ) (hxy : axis x y ∈ W) : x = 0 ∧ y = 0 := by
      by_contra! hh
      by_cases hx : x = 0
      · exact bad x y (Or.inr (hh hx)) hxy
      · exact bad x y (Or.inl hx) hxy
    obtain ⟨e,f⟩ := z _ _ hp
    rw [e, f]
    funext i
    fin_cases i <;> rfl
  apply hW
  apply eq_bot_iff.mpr
  intro v hv
  have h₀ := hz hv
  have h₁ := hz (h.first hv)
  have h₂ := hz (h.second hv)
  rw [projection] at h₀ h₁ h₂
  rw [reflect₁] at h₁
  rw [reflect₂] at h₂
  have ha := congrFun h₀ 4
  have hb := congrFun h₀ 5
  have hc := congrFun h₁ 4
  have hd := congrFun h₁ 5
  have he := congrFun h₂ 4
  have hf := congrFun h₂ 5
  simp [axis, head] at ha hb hc hd he hf
  change v = 0
  funext i
  fin_cases i <;> simp <;> linarith only [ha,hb,hc,hd,he,hf]

theorem full_axis (hW : W ≠ ⊥) (a b : ℚ) : axis a b ∈ W := by
  obtain ⟨x,y,hxy,hv⟩ := h.on_axis hW
  have hp : axis (x-y) (x+6*y) ∈ W := by
    have hr := h.project (h.first hv)
    simpa [projection, reflect₁, axis, head] using hr
  let d := x^2 + 5*x*y + y^2
  have hd : d ≠ 0 := norm_ne_zero x y hxy
  let r := (a*(x+6*y) - b*(x-y))/d
  let s := (b*x - a*y)/d
  have e : axis a b = r • axis x y + s • axis (x-y) (x+6*y) := by
    funext i
    fin_cases i <;> simp [axis, r, s] <;> field_simp <;> unfold d <;> ring
  rw [e]
  exact W.add_mem (W.smul_mem r hv) (W.smul_mem s hp)

theorem full_head (hW : W ≠ ⊥) (a b : ℚ) : head a b ∈ W := by
  simpa [reflect₁, axis] using h.first (h.full_axis hW a b)

theorem full_middle (hW : W ≠ ⊥) (a b : ℚ) : middle a b ∈ W := by
  let x := (-23*a-5*b)/21
  let y := (5*a+2*b)/21
  have e : middle a b = S (axis x y) - head (-x-4*y) (4*x+19*y) := by
    rw [reflect₂]
    funext i
    fin_cases i <;> simp [middle, axis, head, x, y] <;> ring
  rw [e]
  exact W.sub_mem (h.second (h.full_axis hW x y))
    (h.full_head hW (-x-4*y) (4*x+19*y))

theorem irreducible : W = ⊥ ∨ W = ⊤ := by
  by_cases hW : W = ⊥
  · exact Or.inl hW
  right
  apply eq_top_iff.mpr
  intro v _
  have e : v = head (v 0) (v 1) + middle (v 2) (v 3) + axis (v 4) (v 5) := by
    funext i
    fin_cases i <;> simp [head, middle, axis]
  rw [e]
  exact W.add_mem (W.add_mem (h.full_head hW _ _) (h.full_middle hW _ _)) (h.full_axis hW _ _)

end Stable

end

end TruthMines.SevenMonodromy
