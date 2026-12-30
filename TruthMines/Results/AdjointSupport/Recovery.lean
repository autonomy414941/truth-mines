module

public import TruthMines.Results.AdjointSupport.Statement

/-! Orthogonal recovery and trace along a graph. -/

public section

namespace TruthMines.Results.AdjointSupport

open LinearMap Submodule

variable {k T Z Y E : Type*} [Field k]
  [AddCommGroup T] [Module k T] [AddCommGroup Z] [Module k Z]
  [AddCommGroup Y] [Module k Y] [AddCommGroup E] [Module k E]

namespace Comparison

variable (D : Comparison k T Z Y E)

/-- A lifted class vanishes on the exceptional space exactly when
its original class vanishes on the center. -/
theorem restrict_zero (x : T) : D.r (D.lift x) = 0 ↔ D.f x = 0 := by
  constructor
  · intro hr
    let w := D.proj (D.lift x)
    have hw : D.pull w = D.lift x := D.split _ hr
    have hf : D.f w = 0 := by
      apply D.detected
      rw [← D.square, hw, hr, map_zero]
    have hx : D.a • w = x := D.linj ((D.scaling w hf).trans hw)
    rw [← hx, map_smul, hf, smul_zero]
  · intro hf
    have hs : D.a • D.r (D.lift x) = 0 := by
      rw [← map_smul, ← map_smul, D.scaling x hf, D.square, hf, map_zero]
    exact (smul_eq_zero.mp hs).resolve_left D.nonzero

/-- Only the primitives need to be tested against the center. -/
theorem test_zero (x : T) :
    (∀ z, D.Q (D.proj (D.test z)) x = 0) ↔ D.f x = 0 := by
  rw [← D.restrict_zero x]
  constructor
  · intro hz
    apply D.freg.2
    intro y
    have hy : y ∈ D.p.range ⊔ D.L := by rw [D.bundle]; exact Submodule.mem_top
    obtain ⟨_, ⟨z, rfl⟩, l, hl, rfl⟩ := Submodule.mem_sup.mp hy
    rw [map_add, LinearMap.add_apply, ← D.adjoint, hz z, zero_add]
    exact LinearMap.BilinForm.mem_orthogonal_iff.mp (D.primitive x) l hl
  · intro hr z
    rw [D.adjoint, hr, map_zero]

variable {X : Type*} [AddCommGroup X] [Module k X] [FiniteDimensional k X]

/-- An adjoint pair may precede the restriction. No surjectivity of
the map to the center is required. -/
theorem trace_image (B : LinearMap.BilinForm k X) (hn : B.Nondegenerate) (hr : B.IsRefl)
    (l : X →ₗ[k] T) (b : T →ₗ[k] X) (hadj : ∀ t x, B (b t) x = D.Q t (l x)) :
    (b.comp (D.proj.comp D.test)).range = B.orthogonal (D.f.comp l).ker := by
  have h : B.orthogonal (b.comp (D.proj.comp D.test)).range = (D.f.comp l).ker := by
    ext x
    rw [LinearMap.BilinForm.mem_orthogonal_iff, LinearMap.mem_ker, LinearMap.comp_apply,
      ← D.test_zero (l x)]
    constructor
    · intro hx z
      rw [← hadj]
      exact hx _ ⟨z, rfl⟩
    · rintro hx _ ⟨z, rfl⟩
      exact (hadj _ _).trans (hx z)
  rw [← h, LinearMap.BilinForm.orthogonal_orthogonal hn hr]

theorem projected [FiniteDimensional k T] :
    (D.proj.comp D.test).range = D.Q.orthogonal D.f.ker :=
  D.trace_image D.Q D.qreg D.qrefl LinearMap.id LinearMap.id (fun _ _ => rfl)

end Comparison

end TruthMines.Results.AdjointSupport
