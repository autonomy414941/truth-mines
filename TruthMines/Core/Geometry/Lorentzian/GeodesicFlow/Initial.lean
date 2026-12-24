module

public import TruthMines.Core.Geometry.Lorentzian.GeodesicExponential.Intrinsic
public import TruthMines.Core.Geometry.Lorentzian.GeodesicExponential.AffineParameter
import Mathlib.Tactic.FieldSimp

/-! # Local affine geodesic with arbitrary initial velocity

The existing normal exponential ball realizes every sufficiently
small native tangent vector. A positive affine rescaling transports
one of these curves to the prescribed (arbitrary) tangent vector.
-/

@[expose] public noncomputable section
open Set Metric Bundle Filter
open scoped Topology Manifold ContDiff
namespace TruthMines.Core.Geometry.Lorentzian.GeodesicFlow
open GeodesicExponential
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)
variable (D : CovariantDerivative 𝓘(ℝ,E) E (TangentSpace 𝓘(ℝ,E) : M → Type _))
variable (hreg : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)

/-- The actual tangent lift of a manifold curve. -/
def tangentLift (γ : ℝ → M) (t : ℝ) : TangentBundle I₀ M :=
  TotalSpace.mk' E (γ t) (curveVelocity (I := I₀) γ t)

include hreg

/-- Every native initial vector, without a speed bound, is realized
by a true affine geodesic on some open interval about zero. -/
theorem exists_initial_geodesic (u : TangentBundle I₀ M) :
    ∃ r > (0:ℝ), ∃ γ : ℝ → M,
      IsGeodesicOn D γ (Ioo (-r) r) ∧ tangentLift γ 0 = u := by
  rcases u with ⟨p,v⟩
  change E at v
  obtain ⟨e,r,rp,src,_,_,_,_,realize⟩ := geodesic_exp_radial_ball D hreg p
  let a : ℝ := r / (2* (‖(v : E)‖+1))
  have ap : 0 < a := div_pos rp (by positivity)
  have an : a*‖(v : E)‖ < r := by
    have h : a*(2*(‖(v : E)‖+1)) = r := div_mul_cancel₀ _ (by positivity)
    nlinarith [mul_nonneg ap.le (norm_nonneg (v : E))]
  have inn : a • (v : E) ∈ e.source := by
    rw [src, mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos ap]
    exact an
  obtain ⟨γ,geo,hp,hv,_,_⟩ := realize _ inn
  let φ : ℝ → ℝ := fun s => a⁻¹*s+0
  have maps : MapsTo φ (Ioo (-(2*a)) (2*a)) (Ioo (-2:ℝ) 2) := by
    have invp : 0 < a⁻¹ := inv_pos.mpr ap
    have cancel : a⁻¹*a = 1 := inv_mul_cancel₀ ap.ne'
    intro t ht
    constructor
    · have h := mul_lt_mul_of_pos_left ht.1 invp
      dsimp [φ]
      rw [show a⁻¹*(-(2*a)) = -2 by linear_combination (-2)*cancel] at h
      linarith
    · have h := mul_lt_mul_of_pos_left ht.2 invp
      dsimp [φ]
      rw [show a⁻¹*(2*a) = 2 by linear_combination 2*cancel] at h
      linarith
  refine ⟨2*a,by positivity,γ ∘ φ,geo.affine_comp isOpen_Ioo isOpen_Ioo _ _ maps,?_⟩
  have hγ := (geo.1.contMDiffAt (isOpen_Ioo.mem_nhds (show (0:ℝ) ∈ Ioo (-2:ℝ) 2 by norm_num))).mdifferentiableAt (by simp)
  have hγ' : MDifferentiableAt 𝓘(ℝ,ℝ) I₀ γ (a⁻¹*0+0) := by simpa using hγ
  have h := curveVelocity_affine_comp (a := a⁻¹) (b := 0) (t := 0) hγ'
  rw [show a⁻¹ * 0 + 0 = (0:ℝ) by simp] at h
  change (curveVelocity (I := I₀) (γ ∘ φ) 0 : E) = a⁻¹ • (curveVelocity (I := I₀) γ 0 : E) at h
  rw [hv,smul_smul,inv_mul_cancel₀ ap.ne',one_smul] at h
  refine TotalSpace.ext (by simpa [tangentLift,φ,Function.comp_def] using hp) ?_
  exact heq_of_eq h

end TruthMines.Core.Geometry.Lorentzian.GeodesicFlow
