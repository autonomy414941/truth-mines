module

public import TruthMines.SpinResonance.Gram
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearMap

@[expose] public noncomputable section

namespace TruthMines.SpinResonance
open scoped RealInnerProductSpace
variable {F J : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable {H : F →ₗ[ℝ] F}

/-- A conserved orthogonal projection. Complex Hilbert spaces may be
regarded as real ones with the real part of the Hermitian pairing. -/
structure Bit (H : F →ₗ[ℝ] F) where
  P : F →ₗ[ℝ] F
  self : ∀ u v, ⟪P u, v⟫ = ⟪u, P v⟫
  twice : ∀ u, P (P u) = P u
  conserved : ∀ u, P (H u) = H (P u)

def Compatible (b : J → Bit H) := ∀ i j u, (b i).P ((b j).P u) = (b j).P ((b i).P u)

/-- The reference sector is distinguished from x by the joint labels.
For centered bits it suffices that only the vacuum has all labels zero. -/
def Detected (b : J → Bit H) (x : F) :=
  ∀ v, (∀ i, (b i).P v = 0) → ⟪v,x⟫ = 0

def SymmetricOp (H : F →ₗ[ℝ] F) := ∀ x y, ⟪H x,y⟫ = ⟪x,H y⟫

namespace Bit

variable (b : Bit H)

theorem diag (u : F) : ⟪u,b.P u⟫ = ‖b.P u‖^2 := by
  rw [← real_inner_self_eq_norm_sq, b.self, b.twice]

theorem distance (u : F) : ‖u - b.P u‖^2 = ‖u‖^2 - ‖b.P u‖^2 := by
  rw [norm_sub_sq_real, b.diag]
  ring

theorem contract (u : F) : ‖b.P u‖ ≤ ‖u‖ := by
  nlinarith [b.distance u, sq_nonneg ‖u - b.P u‖, norm_nonneg u]

def trivial (H : F →ₗ[ℝ] F) : Bit H where
  P := LinearMap.id
  self _ _ := rfl
  twice _ := rfl
  conserved _ := rfl

def complement : Bit H where
  P := LinearMap.id - b.P
  self u v := by simp [inner_sub_left, inner_sub_right, b.self]
  twice u := by simp [b.twice]
  conserved u := by simp [b.conserved]

def meet (a : Bit H) (h : ∀ u, b.P (a.P u) = a.P (b.P u)) : Bit H where
  P := b.P.comp a.P
  self u v := by simp only [LinearMap.comp_apply, b.self, a.self, h]
  twice u := by
    simp only [LinearMap.comp_apply]
    rw [← h (a.P u), a.twice, b.twice]
  conserved u := by simp [a.conserved, b.conserved]

/-- Reflection in the orthogonal complement of this sector. -/
def reflection : F →ₗ[ℝ] F := LinearMap.id - (2 : ℝ) • b.P

theorem reflection_norm (x : F) : ‖b.reflection x‖ = ‖x‖ := by
  have h : ‖x - (2:ℝ) • b.P x‖^2 = ‖x‖^2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, b.diag, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

def test (hH : SymmetricOp H) : Probe H where
  B := (innerₗ F).comp b.reflection
  bound u v := by
    change |⟪b.reflection u,v⟫| ≤ _
    exact (abs_real_inner_le_norm _ _).trans_eq (by rw [b.reflection_norm])
  symm u v := by
    change ⟪u - (2:ℝ) • b.P u,v⟫ = ⟪v - (2:ℝ) • b.P v,u⟫
    rw [inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left, b.self,
      real_inner_comm v u, real_inner_comm u (b.P v)]
  commute u v := by
    change ⟪H u - (2:ℝ) • b.P (H u),v⟫ = ⟪u - (2:ℝ) • b.P u,H v⟫
    rw [b.conserved, ← map_smul, ← map_sub, hH]

theorem test_diag (hH : SymmetricOp H) (u : F) :
    (b.test hH).B u u = ‖u‖^2 - 2*‖b.P u‖^2 := by
  change ⟪u - (2:ℝ) • b.P u,u⟫ = _
  rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, b.self, b.diag]

end Bit

end TruthMines.SpinResonance
