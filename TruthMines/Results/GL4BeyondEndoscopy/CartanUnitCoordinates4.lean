-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.CartanIdentification4

/-! # Native Cartan-group membership through the actual polynomial algebra

An invertible block multiplication matrix is a point of the frozen Cartan
subgroup. Combined with the regular evaluation similarity this identifies
all conjugated polynomial centralizer units. -/

@[expose] public noncomputable section
set_option autoImplicit false

open Matrix Polynomial Set
open scoped Classical Matrix Polynomial BigOperators

namespace TruthMines.Results.GL4BeyondEndoscopy

local notation "M4" => Matrix (Fin 4) (Fin 4) ℝ
local notation "V4" => Fin 4 → ℝ

theorem splitBlock_mem4 (g : RealGL4) (u : V4) (hg : g.val = Matrix.diagonal u) : g ∈ splitTorus4 := by
  have hdet : (∏ i : Fin 4, u i) ≠ 0 := by rw [← Matrix.det_diagonal,← hg]; exact g.det_ne_zero
  have hu (i : Fin 4) : u i ≠ 0 := by
    intro hi
    exact hdet (Finset.prod_eq_zero (Finset.mem_univ i) hi)
  exact ⟨fun i => Units.mk0 (u i) (hu i),Units.ext hg.symm⟩

theorem mixedBlock_mem4 (g : RealGL4) (a b : ℝ) (z : ℂ) (hg : g.val = mixedMat4 a b z) :
    g ∈ mixedTorus4 := by
  have hdet : a*b*‖z‖^2 ≠ 0 := by rw [← det_mixedMat4,← hg]; exact g.det_ne_zero
  have ha : a ≠ 0 := fun h => hdet (by simp [h])
  have hb : b ≠ 0 := fun h => hdet (by simp [h])
  have hz : z ≠ 0 := fun h => hdet (by simp [h])
  exact ⟨(Units.mk0 a ha,Units.mk0 b hb,Units.mk0 z hz),Units.ext hg.symm⟩

theorem ellipticBlock_mem4 (g : RealGL4) (z w : ℂ) (hg : g.val = ellipticMat4 z w) :
    g ∈ ellipticTorus4 := by
  have hdet : ‖z‖^2*‖w‖^2 ≠ 0 := by rw [← det_ellipticMat4,← hg]; exact g.det_ne_zero
  have hz : z ≠ 0 := fun h => hdet (by simp [h])
  have hw : w ≠ 0 := fun h => hdet (by simp [h])
  exact ⟨(Units.mk0 z hz,Units.mk0 w hw),Units.ext hg.symm⟩

/-- Every conjugated polynomial centralizer unit is in the actual split
Cartan, not just an algebraic extension of it. -/
theorem splitCartan_contains_conjugated4 (a : Fin 4 → ℝˣ) (d : V4) (S : RealGL4)
    (hS : S.val*companionMatrix4 d = (splitTorusHom4 a).val*S.val)
    (A : RealGL4) (hA : Commute A.val (companionMatrix4 d)) : S*A*S⁻¹ ∈ splitTorus4 := by
  have hp := cartan_polynomial_conjugation4 d S (splitTorusHom4 a) A hS hA
  exact splitBlock_mem4 _ _ (hp.trans (splitCartan_eval4 (fun i => (a i:ℝ)) (fun i => A.val i 0)).symm)

/-- Full mixed Cartan membership of conjugated native centralizer units. -/
theorem mixedCartan_contains_conjugated4 (a b : ℝˣ) (z : ℂˣ) (d : V4) (S : RealGL4)
    (hS : S.val*companionMatrix4 d = (mixedTorusHom4 (a,b,z)).val*S.val)
    (A : RealGL4) (hA : Commute A.val (companionMatrix4 d)) : S*A*S⁻¹ ∈ mixedTorus4 := by
  let u := mixedEvaluation4 (a : ℝ) (b : ℝ) (z : ℂ) *ᵥ fun i => A.val i 0
  have hp := cartan_polynomial_conjugation4 d S (mixedTorusHom4 (a,b,z)) A hS hA
  exact mixedBlock_mem4 _ (u 0) (u 1) ⟨u 2,u 3⟩
    (hp.trans (mixedCartan_eval4 (a : ℝ) (b : ℝ) (z : ℂ) (fun i => A.val i 0)).symm)

/-- Full elliptic Cartan membership of conjugated native centralizer units. -/
theorem ellipticCartan_contains_conjugated4 (z w : ℂˣ) (d : V4) (S : RealGL4)
    (hS : S.val*companionMatrix4 d = (ellipticTorusHom4 (z,w)).val*S.val)
    (A : RealGL4) (hA : Commute A.val (companionMatrix4 d)) : S*A*S⁻¹ ∈ ellipticTorus4 := by
  let u := ellipticEvaluation4 (z : ℂ) (w : ℂ) *ᵥ fun i => A.val i 0
  have hp := cartan_polynomial_conjugation4 d S (ellipticTorusHom4 (z,w)) A hS hA
  exact ellipticBlock_mem4 _ ⟨u 0,u 1⟩ ⟨u 2,u 3⟩
    (hp.trans (ellipticCartan_eval4 (z : ℂ) (w : ℂ) (fun i => A.val i 0)).symm)

/-- These three native group ranges are commutative, as real group
multiplication rather than just coordinate multiplication. -/
theorem splitTorus_comm4 (u v : splitTorus4) : u*v = v*u := by
  rcases u with ⟨_,a,rfl⟩
  rcases v with ⟨_,b,rfl⟩
  exact Subtype.ext (by simp only [Subgroup.coe_mul,← map_mul,mul_comm])

theorem mixedTorus_comm4 (u v : mixedTorus4) : u*v = v*u := by
  rcases u with ⟨_,a,rfl⟩
  rcases v with ⟨_,b,rfl⟩
  exact Subtype.ext (by simp only [Subgroup.coe_mul,← map_mul,mul_comm])

theorem ellipticTorus_comm4 (u v : ellipticTorus4) : u*v = v*u := by
  rcases u with ⟨_,a,rfl⟩
  rcases v with ⟨_,b,rfl⟩
  exact Subtype.ext (by simp only [Subgroup.coe_mul,← map_mul,mul_comm])

end TruthMines.Results.GL4BeyondEndoscopy
