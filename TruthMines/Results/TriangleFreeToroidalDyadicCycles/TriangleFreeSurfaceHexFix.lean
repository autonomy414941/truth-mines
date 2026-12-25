module

public import TruthMines.Results.TriangleFreeToroidalDyadicCycles.TriangleFreeSurfaceHexMotion

/-!
# Nontranslation motions cannot stabilize a dart

For rotations through 60, 120, and 180 degrees, the residue calculations
reduce their conjugacy classes to rotations about a face, vertex, or edge.
Inverse motions cover the remaining two nontrivial phases.
-/

@[expose] public section

namespace TruthMines.Results.TriangleFreeToroidalDyadicCycles

namespace HexMotionGenerators

variable {Γ : Type*} [Group Γ] (M : HexMotionGenerators Γ)

theorem rotor_conj_motion (p : ℤ × ℤ) (k l : ℕ) :
    M.r ^ k * M.motion p l * (M.r ^ k)⁻¹ = M.motion ((hexRotationPow k).vec p) l := by
  change _ = M.shift ((hexRotationPow k).vec p) * M.r ^ l
  rw [← M.rotate_pow_shift]
  dsimp [motion]
  group

theorem vertex_square_motion : M.n ^ (2 : ℕ) = M.motion (-1, 1) 2 := by
  rw [pow_two, M.vertex_motion, M.motion_mul, M.motion_mod]
  rfl

end HexMotionGenerators

def DartFixedFree {D : Type*} (f : Equiv.Perm D) : Prop := ∀ d, f d ≠ d

private theorem DartFixedFree.conj {D : Type*} {f : Equiv.Perm D} (hf : DartFixedFree f)
    (g : Equiv.Perm D) : DartFixedFree (g * f * g⁻¹) := by
  intro d h
  apply hf (g⁻¹ d)
  apply g.injective
  simpa [Equiv.Perm.mul_apply] using h

private theorem DartFixedFree.inv {D : Type*} {f : Equiv.Perm D} (hf : DartFixedFree f) :
    DartFixedFree f⁻¹ := by
  intro d h
  apply hf d
  simpa using (congrArg f h).symm

structure HexFreeDartAction (D : Type*) extends HexMotionGenerators (Equiv.Perm D) where
  face_free (k : ℕ) : 0 < k → k < 6 → DartFixedFree (r ^ k)
  edge_free : DartFixedFree s
  vertex_free (k : ℕ) : 0 < k → k < 3 → DartFixedFree ((s * r) ^ k)

namespace HexFreeDartAction

variable {D : Type*} (A : HexFreeDartAction D)

private theorem shift_class_free (p q : ℤ × ℤ) (k : ℕ)
    (h : DartFixedFree (A.toHexMotionGenerators.motion p k)) :
    DartFixedFree (A.toHexMotionGenerators.motion (p + (q - (hexRotationPow k).vec q)) k) := by
  rw [← A.toHexMotionGenerators.shift_motion_conj]
  exact h.conj _

private theorem motion_free_one (p : ℤ × ℤ) :
    DartFixedFree (A.toHexMotionGenerators.motion p 1) := by
  obtain ⟨q, hq⟩ := hex_centers_phase_one p
  have h0 : DartFixedFree (A.toHexMotionGenerators.motion 0 1) := by
    rw [A.toHexMotionGenerators.motion_point_zero]
    exact A.face_free 1 (by decide) (by decide)
  rw [hq, ← zero_add (q - (hexRotationPow 1).vec q)]
  exact A.shift_class_free 0 q 1 h0

private theorem motion_free_two (p : ℤ × ℤ) :
    DartFixedFree (A.toHexMotionGenerators.motion p 2) := by
  let M := A.toHexMotionGenerators
  have hv : DartFixedFree (M.n ^ (2 : ℕ)) := A.vertex_free 2 (by decide) (by decide)
  have hV₂ : DartFixedFree (M.motion (-1, 1) 2) := M.vertex_square_motion ▸ hv
  have hV₁ : DartFixedFree (M.motion (0, 1) 2) := by
    have h := hV₂.conj (M.r ^ (1 : ℕ))
    rw [M.rotor_conj_motion] at h
    exact h
  have h0 : DartFixedFree (M.motion 0 2) := by
    rw [M.motion_point_zero]
    exact A.face_free 2 (by decide) (by decide)
  obtain ⟨q, hh⟩ := hex_centers_phase_two p
  rcases hh with hh | hh | hh
  · rw [hh]
    exact A.shift_class_free 0 q 2 h0
  · rw [hh]
    exact A.shift_class_free (0, 1) q 2 hV₁
  · rw [hh]
    exact A.shift_class_free (-1, 1) q 2 hV₂

private theorem motion_free_three (p : ℤ × ℤ) :
    DartFixedFree (A.toHexMotionGenerators.motion p 3) := by
  let M := A.toHexMotionGenerators
  have h0 : DartFixedFree (M.motion 0 3) := by
    rw [M.motion_point_zero]
    exact A.face_free 3 (by decide) (by decide)
  have h01 : DartFixedFree (M.motion (0, 1) 3) := M.reverse_motion ▸ A.edge_free
  have h10 : DartFixedFree (M.motion (1, 0) 3) := by
    have h := h01.conj (M.r ^ (1 : ℕ))
    rw [M.rotor_conj_motion] at h
    exact h
  have h1n : DartFixedFree (M.motion (1, -1) 3) := by
    have h := h01.conj (M.r ^ (2 : ℕ))
    rw [M.rotor_conj_motion] at h
    exact h
  obtain ⟨q, hh⟩ := hex_centers_phase_three p
  rcases hh with hh | hh | hh | hh
  · rw [hh]
    exact A.shift_class_free 0 q 3 h0
  · rw [hh]
    exact A.shift_class_free (0, 1) q 3 h01
  · rw [hh]
    exact A.shift_class_free (1, 0) q 3 h10
  · rw [hh]
    exact A.shift_class_free (1, -1) q 3 h1n

theorem motion_free_of_phase (p : ℤ × ℤ) (k : ℕ) (hlo : 0 < k) (hhi : k < 6) :
    DartFixedFree (A.toHexMotionGenerators.motion p k) := by
  let M := A.toHexMotionGenerators
  have hk : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact A.motion_free_one p
  · exact A.motion_free_two p
  · exact A.motion_free_three p
  · have h := A.motion_free_two (-((hexRotationPow (6 - 4)).vec p))
    change DartFixedFree (M.motion (-((hexRotationPow (6 - 4)).vec p)) (6 - 4)) at h
    rw [← M.motion_inv p 4 (by decide)] at h
    simpa using h.inv
  · have h := A.motion_free_one (-((hexRotationPow (6 - 5)).vec p))
    change DartFixedFree (M.motion (-((hexRotationPow (6 - 5)).vec p)) (6 - 5)) at h
    rw [← M.motion_inv p 5 (by decide)] at h
    simpa using h.inv

end HexFreeDartAction
end TruthMines.Results.TriangleFreeToroidalDyadicCycles
