/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Analysis.EllipticRegularity.Schauder.SphereProductSchauder

/-! # The intrinsic uniform term in the compact Schauder estimate -/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open Set Filter
open scoped NNReal ContDiff Topology BoundedContinuousFunction

namespace TruthMines.Core.Analysis.EllipticRegularity.Schauder

open TruthMines.Core.Analysis.HolderSpaces

variable {i j m : ℕ} {α : ℝ≥0} {k : ℝ}
local notation "P" => AngularAmbient i j

namespace SphereProductHolder

variable {χ : SphereProductCutoff i j k}

/-- Supremum norm of the actual function on the compact product of
spheres, not the supremum over the ambient extension. -/
def intrinsicUniformNorm (u : SphereProductHolder χ m α) : ℝ :=
  sSup (Set.range fun z : sphereProduct (i:=i) (j:=j) k=>‖u.val z.val‖)

private theorem sphere_nonempty (hk : 0<k) : Nonempty (sphereProduct (i:=i) (j:=j) k) :=
  ⟨⟨angularCircle i j k⁻¹ 1 (0,0),angularCircle_mem_sphereProduct hk _⟩⟩

theorem norm_apply_le_intrinsicUniformNorm (u : SphereProductHolder χ m α)
    (z : sphereProduct (i:=i) (j:=j) k) : ‖u.val z.val‖≤ intrinsicUniformNorm u := by
  apply le_csSup
  · exact ⟨‖u.val‖,fun w ⟨x,hx⟩=>hx ▸ u.val.norm_apply_le x.val⟩
  · exact mem_range_self z

theorem intrinsicUniformNorm_nonneg (hk : 0<k) (u : SphereProductHolder χ m α) :
    0≤ intrinsicUniformNorm u := by
  obtain ⟨z⟩ := sphere_nonempty (i:=i) (j:=j) hk
  exact (norm_nonneg _).trans (norm_apply_le_intrinsicUniformNorm u z)

theorem intrinsicUniformNorm_le (hk : 0<k) (u : SphereProductHolder χ m α)
    (M : ℝ) (hM : ∀ z : sphereProduct (i:=i) (j:=j) k,‖u.val z.val‖≤M) :
    intrinsicUniformNorm u≤M := by
  let : Nonempty (sphereProduct (i:=i) (j:=j) k) := sphere_nonempty hk
  apply csSup_le (range_nonempty _)
  intro x ⟨z,hz⟩
  rw [← hz]
  exact hM z

theorem intrinsicUniformNorm_le_ambient (hk : 0<k) (u : SphereProductHolder χ m α) :
    intrinsicUniformNorm u≤u.val.uniformNorm :=
  intrinsicUniformNorm_le hk u _ (fun z=>u.val.norm_apply_le_uniformNorm z.val)

theorem exists_ambientUniform_le (hk : 0<k) (hα : α≤1)
    (χ : SphereProductCutoff i j k) :
    ∃ C : ℝ,0≤C ∧ ∀ u : SphereProductHolder χ m α,
      u.val.uniformNorm≤ C*intrinsicUniformNorm u := by
  let b : BoundedHolder P ℝ 0 α :=
    BoundedHolder.ofFun χ.toFun (hasBoundedHolder_of_compactSupport hα χ.smooth χ.compact)
  have hb (z : P) : b z=χ.toFun z := congrFun (BoundedHolder.coe_ofFun _ _) z
  refine ⟨‖b‖,norm_nonneg _,?_⟩
  intro u
  apply (BoundedContinuousFunction.norm_le (mul_nonneg (norm_nonneg _) (intrinsicUniformNorm_nonneg hk u))).2
  intro z
  rw [← BoundedHolder.iteratedFDeriv_eq_jet]
  change ‖iteratedFDeriv ℝ 0 (u.val:P→ℝ) z‖≤_
  rw [norm_iteratedFDeriv_zero,radial_formula u z,norm_mul,← hb]
  by_cases hz : z∈tsupport χ.toFun
  · exact mul_le_mul (b.norm_apply_le z)
      (norm_apply_le_intrinsicUniformNorm u ⟨sphereRadialProjection k z,sphereRadialProjection_mem hk (χ.nonzero hz)⟩)
      (norm_nonneg _) (norm_nonneg _)
  · rw [hb,χ.zero_off hz,norm_zero,zero_mul]
    exact mul_nonneg (norm_nonneg _) (intrinsicUniformNorm_nonneg hk u)

/-- The scalar Schauder estimate on the actual product of two round
spheres of radii 1/k and 1, for arbitrary admissible dimensions and
arbitrary real shifts. The lower term is the true intrinsic supremum
over the sphere product. No restriction to zonal functions. -/
theorem exists_intrinsicSphereProductSchauder (m : ℕ) (α : ℝ≥0)
    (hα : 0<α) (hα₁ : α<1) (hk : 0<k) (χ : SphereProductCutoff i j k) (ν : ℝ) :
    ∃ C : ℝ,0<C ∧ ∀ u : SphereProductHolder χ (m+2) α,
      ‖u‖≤C*(‖laplaceCLM hk hα₁.le χ ν u‖+intrinsicUniformNorm u) := by
  obtain ⟨D,hD,h⟩ := exists_sphereProductSchauder m α hα hα₁ hk χ ν
  obtain ⟨A,hA,hA'⟩ := exists_ambientUniform_le (m:=m+2) hk hα₁.le χ
  refine ⟨D*(1+A),by positivity,?_⟩
  intro u
  refine (h u).trans ((mul_le_mul_of_nonneg_left (add_le_add le_rfl (hA' u)) hD.le).trans ?_)
  calc
    _ ≤ D*((1+A)*‖laplaceCLM hk hα₁.le χ ν u‖+(1+A)*intrinsicUniformNorm u) :=
      mul_le_mul_of_nonneg_left (add_le_add (by nlinarith [norm_nonneg (laplaceCLM hk hα₁.le χ ν u)])
        (mul_le_mul_of_nonneg_right (by linarith) (intrinsicUniformNorm_nonneg hk u))) hD.le
    _ = _ := by ring

end SphereProductHolder

end TruthMines.Core.Analysis.EllipticRegularity.Schauder
end
