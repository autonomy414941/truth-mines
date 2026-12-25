module

public import TruthMines.Core.Geometry.Lorentzian.GeodesicFlow.Maximal
import Mathlib.Tactic.FieldSimp

/-! # Exact scaling law for the entire maximal phase flow

Affine reparameterization and the maximality of the true manifold
flow give the scaling law on all maximal time domains, including
negative slopes and zero slope. No uniform local time restriction
is introduced.
-/

@[expose] public noncomputable section
open Set Filter Bundle
open scoped Topology Manifold ContDiff
namespace TruthMines.Core.Geometry.Lorentzian.GeodesicFlow
open GeodesicExponential
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "I₁" => 𝓘(ℝ,E × E)
local notation "TM" => TangentBundle 𝓘(ℝ,E) M
attribute [local instance] tangentProductCharts tangentProductManifold tangentProductT2
variable (D : CovariantDerivative 𝓘(ℝ,E) E (TangentSpace 𝓘(ℝ,E) : M → Type _))
variable (hreg : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)

/-- Actual scalar multiplication in a fiber of the native tangent
bundle, preserving its base point. -/
def scaleVector (a : ℝ) (u : TM) : TM :=
  TotalSpace.mk' E u.1 (a • u.2)

omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem scaleVector_mul (a b : ℝ) (u : TM) :
    scaleVector a (scaleVector b u) = scaleVector (a*b) u := by
  rcases u with ⟨p,v⟩
  refine TotalSpace.ext rfl ?_
  exact heq_of_eq (smul_smul a b v)

omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem scaleVector_one (u : TM) : scaleVector 1 u = u := by
  rcases u with ⟨p,v⟩
  refine TotalSpace.ext rfl ?_
  exact heq_of_eq (one_smul ℝ v)

/-- Rescaling forward on the entire corresponding inverse image of
the original maximal interval. -/
theorem rescale_forward (a : ℝ) (u : TM) {t : ℝ}
    (ht : a*t ∈ geodesicTimeDomain D hreg u) :
    t ∈ geodesicTimeDomain D hreg (scaleVector a u) ∧
      (maximalGeodesicFlow D hreg).flow t (scaleVector a u) =
        scaleVector a ((maximalGeodesicFlow D hreg).flow (a*t) u) := by
  let J := geodesicTimeDomain D hreg u
  let γ := maximalGeodesic D hreg u
  let φ : ℝ → ℝ := fun s => a*s+0
  let K := φ ⁻¹' J
  let η := γ ∘ φ
  have oJ := geodesicTimeDomain_open D hreg u
  have oK : IsOpen K := oJ.preimage ((continuous_const.mul continuous_id).add continuous_const)
  have ordJ := geodesicTimeDomain_interval D hreg u
  have ordK : K.OrdConnected := by
    by_cases ap : 0 ≤ a
    · exact ordJ.preimage_mono (fun x y h => by dsimp [φ]; linarith [mul_le_mul_of_nonneg_left h ap])
    · have an : a ≤ 0 := le_of_lt (lt_of_not_ge ap)
      exact ordJ.preimage_anti (fun x y h => by dsimp [φ]; linarith [mul_le_mul_of_nonpos_left h an])
  have hz : 0 ∈ K := by
    change a*0+0 ∈ J
    simpa using geodesicTimeDomain_zero D hreg u
  have geo := (maximalGeodesic_spec D hreg u).1
  have newGeo : IsGeodesicOn D η K :=
    geo.affine_comp oJ oK a 0 (fun _ h => h)
  have lift_eq (s : ℝ) (hs : s ∈ K) :
      tangentLift (E := E) η s =
        scaleVector a ((maximalGeodesicFlow D hreg).flow (a*s) u) := by
    have hs' : a*s ∈ J := by
      change a*s+0 ∈ J at hs
      simpa using hs
    have hh : MDifferentiableAt 𝓘(ℝ,ℝ) I₀ γ (a*s+0) :=
      (geo.1.contMDiffAt (oJ.mem_nhds (show a*s+0 ∈ J by simpa using hs'))).mdifferentiableAt (by simp)
    have rate := curveVelocity_affine_comp (a := a) (b := 0) (t := s) hh
    rw [show a*s+0 = a*s by simp] at rate
    have eq : tangentLift (E := E) η s = scaleVector a (tangentLift (E := E) γ (a*s)) := by
      refine TotalSpace.ext (by simp [tangentLift,scaleVector,η,φ,Function.comp_def]) ?_
      exact heq_of_eq rate
    rw [eq,(maximalGeodesic_spec D hreg u).2 hs']
  have init : tangentLift (E := E) η 0 = scaleVector a u := by
    rw [lift_eq 0 hz,mul_zero,(maximalGeodesicFlow D hreg).initial]
  obtain ⟨dom,val⟩ := (maximalGeodesicFlow D hreg).maximal oK ordK hz init
    (tangentLift_integral D newGeo oK)
  have ht' : t ∈ K := by
    change a*t+0 ∈ J
    simpa using ht
  exact ⟨dom ht',(val ht').trans (lift_eq t ht')⟩

/-- Full affine rescaling law for the actual maximal phase flow:
membership of either corresponding maximal time domain is
equivalent, and the phase values coincide whenever defined. -/
theorem rescale_domain (a : ℝ) (u : TM) (t : ℝ) :
    (t ∈ geodesicTimeDomain D hreg (scaleVector a u) ↔
      a*t ∈ geodesicTimeDomain D hreg u) ∧
    (t ∈ geodesicTimeDomain D hreg (scaleVector a u) →
      (maximalGeodesicFlow D hreg).flow t (scaleVector a u) =
        scaleVector a ((maximalGeodesicFlow D hreg).flow (a*t) u)) := by
  have reverse (ht : t ∈ geodesicTimeDomain D hreg (scaleVector a u)) :
      a*t ∈ geodesicTimeDomain D hreg u := by
    by_cases az : a = 0
    · simpa [az] using geodesicTimeDomain_zero D hreg u
    · have e : a⁻¹*(a*t) = t := by rw [←mul_assoc,inv_mul_cancel₀ az,one_mul]
      have back := (rescale_forward D hreg a⁻¹ (scaleVector a u) (t := a*t)
        (show a⁻¹*(a*t) ∈ geodesicTimeDomain D hreg (scaleVector a u) by rwa [e])).1
      rwa [scaleVector_mul,inv_mul_cancel₀ az,scaleVector_one] at back
  exact ⟨⟨reverse,fun ht => (rescale_forward D hreg a u ht).1⟩,
    fun ht => (rescale_forward D hreg a u (reverse ht)).2⟩

/-- A scalar multiple of the initial tangent vector gives exactly
the corresponding reparameterized maximal base geodesic. -/
theorem maximalGeodesic_rescale (a : ℝ) (u : TM) {t : ℝ}
    (ht : a*t ∈ geodesicTimeDomain D hreg u) :
    maximalGeodesic D hreg (scaleVector a u) t =
      maximalGeodesic D hreg u (a*t) := by
  have eq := congrArg (fun w : TM => w.1) (rescale_forward D hreg a u ht).2
  exact eq

/-- The zero section consists entirely of complete equilibria of the
true phase flow. -/
theorem zero_phase_fixed (p : M) (t : ℝ) :
    t ∈ geodesicTimeDomain D hreg (TotalSpace.mk' E p (0 : TangentSpace I₀ p)) ∧
      (maximalGeodesicFlow D hreg).flow t (TotalSpace.mk' E p (0 : TangentSpace I₀ p)) =
        TotalSpace.mk' E p (0 : TangentSpace I₀ p) := by
  let u : TM := TotalSpace.mk' E p (0 : TangentSpace I₀ p)
  have ht : 0*t ∈ geodesicTimeDomain D hreg u := by
    simpa using geodesicTimeDomain_zero D hreg u
  have f := rescale_forward D hreg 0 u ht
  have eq : scaleVector 0 u = u := TotalSpace.ext rfl
    (heq_of_eq (zero_smul ℝ (0 : TangentSpace I₀ p)))
  rwa [eq,zero_mul,(maximalGeodesicFlow D hreg).initial,eq] at f

end TruthMines.Core.Geometry.Lorentzian.GeodesicFlow
