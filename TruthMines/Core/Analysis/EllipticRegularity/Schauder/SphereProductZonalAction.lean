/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Analysis.EllipticRegularity.Schauder.SphereProductZonal
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! # The genuine orthogonal invariant zonal subspace

The latitude condition defining zonal functions is equivalent to
invariance under the actual independent orthogonal actions on the
transverse factors. Reflections carry any two points with the same
latitude into one another, including at a pole.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set InnerProductSpace
open scoped NNReal RealInnerProductSpace

namespace TruthMines.Core.Analysis.EllipticRegularity.Schauder

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
local notation "Z" => ZonalSpace V

def rotateTransverse (R : V≃ₗᵢ[ℝ] V) (z : Z) : Z :=
  WithLp.toLp 2 (z.fst,R z.snd)

theorem rotateTransverse_norm (R : V≃ₗᵢ[ℝ] V) (z : Z) :
    ‖rotateTransverse R z‖=‖z‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [WithLp.prod_norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2]
  simp [rotateTransverse]

theorem rotateTransverse_cos (R : V≃ₗᵢ[ℝ] V) (z : Z) :
    zonalCos (rotateTransverse R z)=zonalCos z := by
  rw [zonalCos,rotateTransverse_norm,zonalCos]
  rfl

private theorem rotateTransverse_transitive {z w : Z} (hn : ‖z‖=‖w‖) (h0 : ‖z‖≠0)
    (hcos : zonalCos z=zonalCos w) :
    ∃ R : V≃ₗᵢ[ℝ] V,rotateTransverse R z=w := by
  have hfst : z.fst=w.fst := by
    simpa only [zonalCos,← hn,div_left_inj' h0] using hcos
  have hsq : ‖z.snd‖^2=‖w.snd‖^2 := by
    have h := congrArg (fun t : ℝ=>t^2) hn
    rw [WithLp.prod_norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2,hfst] at h
    linarith
  have hs := (sq_eq_sq₀ (norm_nonneg z.snd) (norm_nonneg w.snd)).mp hsq
  let R := ((ℝ ∙ (z.snd-w.snd))ᗮ).reflection
  refine ⟨R,?_⟩
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ V).injective
  exact Prod.ext hfst (Submodule.reflection_sub hs)

variable {i j m : ℕ} {k : ℝ} {α : ℝ≥0}
local notation "P" => AngularAmbient i j
local notation "S" => sphereProduct (i:=i) (j:=j) k
local notation "Vx" => ZonalRadialSpace i
local notation "Vy" => ZonalRadialSpace j

/-- Actual independent transverse orthogonal action on the sphere product. -/
def rotateSphereProduct (R : Vx≃ₗᵢ[ℝ] Vx) (T : Vy≃ₗᵢ[ℝ] Vy) (z : S) : S := by
  refine ⟨WithLp.toLp 2 (rotateTransverse R z.val.fst,rotateTransverse T z.val.snd),?_⟩
  constructor
  · exact (congrArg (fun t : ℝ=>k^2*t^2) (rotateTransverse_norm R z.val.fst)).trans z.property.1
  · exact (congrArg (fun t : ℝ=>t^2) (rotateTransverse_norm T z.val.snd)).trans z.property.2

namespace SphereProductHolder

/-- The actual O(i+1) × O(j+1)-invariant subspace, with no exclusion of
axis points, equals the latitude submodule used in the conjugacy. -/
theorem zonalSubmodule_iff_transverseInvariant (hk : 0<k) (χ : SphereProductCutoff i j k)
    (u : SphereProductHolder χ m α) :
    u∈zonalSubmodule χ m α ↔
      ∀ (R : Vx≃ₗᵢ[ℝ] Vx) (T : Vy≃ₗᵢ[ℝ] Vy) (z : S),
        u.val (rotateSphereProduct R T z).val=u.val z.val := by
  constructor
  · intro h R T z
    exact h _ _ (rotateTransverse_cos R z.val.fst) (rotateTransverse_cos T z.val.snd)
  · intro h z w hz hw
    have hzn := sphereProduct_norms hk z.property
    have hwn := sphereProduct_norms hk w.property
    obtain ⟨R,hR⟩ := rotateTransverse_transitive (hzn.1.trans hwn.1.symm)
      (hzn.1.trans_ne (inv_ne_zero hk.ne')) hz
    obtain ⟨T,hT⟩ := rotateTransverse_transitive (hzn.2.trans hwn.2.symm)
      (hzn.2.trans_ne one_ne_zero) hw
    have he : rotateSphereProduct R T z=w := by
      apply Subtype.ext
      apply (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).injective
      exact Prod.ext hR hT
    simpa only [he] using (h R T z).symm

end SphereProductHolder

end TruthMines.Core.Analysis.EllipticRegularity.Schauder
end
