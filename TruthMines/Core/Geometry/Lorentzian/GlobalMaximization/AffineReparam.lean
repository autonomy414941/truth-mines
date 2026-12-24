module

public import TruthMines.Core.Geometry.Lorentzian.GlobalMaximization.Junction
public import TruthMines.Core.Geometry.Lorentzian.GeodesicExponential.AffineParameter
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Positive affine changes of the genuine geodesic parameter

The actual tangent velocity scales by the affine slope. The native
geodesic equation transforms quadratically in that slope and therefore
holds for the reparametrized curve. A positive slope also preserves
causality and, by change of variables, the exact proper-time integral.
-/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff
namespace TruthMines.Core.Geometry.Lorentzian
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)
variable {G : LorentzianMetric 𝓘(ℝ,E) M} {T : TimeOrientation G}
variable {D : CovariantDerivative 𝓘(ℝ,E) E (TangentSpace 𝓘(ℝ,E) : M → Type _)}

namespace SmoothCurvePiece
variable {p q : M} (c : SmoothCurvePiece 𝓘(ℝ,E) p q)

/-- Positive affine reparameterization of the original smooth piece. -/
def affineReparam (a b : ℝ) (ap : 0 < a) : SmoothCurvePiece I₀ p q where
  start := (c.start-b)/a
  finish := (c.finish-b)/a
  ordered := (div_lt_div_iff_of_pos_right ap).2 (sub_lt_sub_right c.ordered b)
  curve := c.curve ∘ fun s : ℝ => a*s+b
  start_eq := by
    change c.curve (a*((c.start-b)/a)+b) = p
    rw [show a*((c.start-b)/a)+b = c.start by field_simp; ring,c.start_eq]
  finish_eq := by
    change c.curve (a*((c.finish-b)/a)+b) = q
    rw [show a*((c.finish-b)/a)+b = c.finish by field_simp; ring,c.finish_eq]
  smooth := by
    intro t ht
    have i : a*t+b ∈ Icc c.start c.finish := by
      constructor
      · have h := (div_le_iff₀ ap).1 ht.1
        linarith
      · have h := (le_div_iff₀ ap).1 ht.2
        linarith
    have sm : ContDiff ℝ ∞ (fun s : ℝ => a*s+b) :=
      (contDiff_const.mul contDiff_id).add contDiff_const
    exact (c.smooth _ i).comp t sm.contDiffAt.contMDiffAt

omit [CompleteSpace E] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem affineReparam_maps (a b : ℝ) (ap : 0 < a) :
    MapsTo (fun t : ℝ => a*t+b)
      (Icc (c.affineReparam a b ap).start (c.affineReparam a b ap).finish)
      (Icc c.start c.finish) := by
  intro t ht
  constructor
  · have h := (div_le_iff₀ ap).1 ht.1
    linarith
  · have h := (le_div_iff₀ ap).1 ht.2
    linarith

omit [CompleteSpace E] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem affineReparam_velocity (a b : ℝ) (ap : 0 < a)
    {t : ℝ} (ht : t ∈ Icc (c.affineReparam a b ap).start (c.affineReparam a b ap).finish) :
    (curveVelocity (I := I₀) (c.affineReparam a b ap).curve t : E) =
      a • (curveVelocity (I := I₀) c.curve (a*t+b) : E) :=
  curveVelocity_affine_comp ((c.smooth _ (c.affineReparam_maps a b ap ht)).mdifferentiableAt (by simp))

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem affineReparam_causal (hc : c.IsFutureCausal T) (a b : ℝ) (ap : 0 < a) :
    (c.affineReparam a b ap).IsFutureCausal T := by
  intro t ht
  have h := hc _ (c.affineReparam_maps a b ap ht)
  change G.FutureCausalAt (T.field (c.curve (a*t+b)))
    (curveVelocity (I := I₀) (c.affineReparam a b ap).curve t) ∧ _
  rw [c.affineReparam_velocity a b ap ht]
  exact ⟨⟨by simpa only [map_smul,smul_apply,smul_eq_mul] using
      mul_nonpos_of_nonneg_of_nonpos ap.le (mul_nonpos_of_nonneg_of_nonpos ap.le h.1.1),
    by simpa only [map_smul,smul_eq_mul] using
      mul_nonpos_of_nonneg_of_nonpos ap.le h.1.2⟩,
    smul_ne_zero ap.ne' h.2⟩

theorem affineReparam_geodesic (hg : c.IsAffineGeodesic D) (a b : ℝ) (ap : 0 < a) :
    (c.affineReparam a b ap).IsAffineGeodesic D := by
  obtain ⟨l,r,hl,hr,geo⟩ := hg
  refine ⟨(l-b)/a,(r-b)/a,(div_lt_div_iff_of_pos_right ap).2 (sub_lt_sub_right hl b),
    (div_lt_div_iff_of_pos_right ap).2 (sub_lt_sub_right hr b),?_⟩
  apply geo.affine_comp isOpen_Ioo isOpen_Ioo a b
  intro t ht
  constructor
  · have h := (div_lt_iff₀ ap).1 ht.1
    linarith
  · have h := (lt_div_iff₀ ap).1 ht.2
    linarith

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
/-- Exact change of variables in the genuine proper-time integral. -/
theorem affineReparam_properTime (a b : ℝ) (ap : 0 < a) :
    (c.affineReparam a b ap).properTime G = c.properTime G := by
  let l := (c.start-b)/a
  let r := (c.finish-b)/a
  have lr : l ≤ r := (c.affineReparam a b ap).ordered.le
  have len : ∀ t ∈ Icc l r, (c.affineReparam a b ap).properTimeSpeed G t =
      a*c.properTimeSpeed G (a*t+b) := by
    intro t ht
    unfold properTimeSpeed
    change Real.sqrt (-G.form (c.curve (a*t+b))
      (curveVelocity (I := I₀) (c.affineReparam a b ap).curve t)
      (curveVelocity (I := I₀) (c.affineReparam a b ap).curve t)) = _
    rw [c.affineReparam_velocity a b ap ht]
    simp only [map_smul,smul_apply,smul_eq_mul]
    rw [show -(a*(a*G.form (c.curve (a*t+b))
        (curveVelocity (I := I₀) c.curve (a*t+b)) (curveVelocity (I := I₀) c.curve (a*t+b)))) =
        a^2*(-G.form (c.curve (a*t+b)) (curveVelocity (I := I₀) c.curve (a*t+b))
          (curveVelocity (I := I₀) c.curve (a*t+b))) by ring,
      Real.sqrt_mul (sq_nonneg a),Real.sqrt_sq_eq_abs,abs_of_pos ap]
  change (∫ t in l..r, (c.affineReparam a b ap).properTimeSpeed G t) = _
  calc
    _ = ∫ t in l..r, a*c.properTimeSpeed G (a*t+b) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le lr] at ht
      exact len t ht
    _ = ∫ t in a*l+b..a*r+b, c.properTimeSpeed G t := by
      rw [intervalIntegral.integral_const_mul]
      exact intervalIntegral.smul_integral_comp_mul_add (c.properTimeSpeed G) a b
    _ = _ := by
      rw [show a*l+b = c.start by dsimp [l]; field_simp; ring,
        show a*r+b = c.finish by dsimp [r]; field_simp; ring]
      rfl

end SmoothCurvePiece
end TruthMines.Core.Geometry.Lorentzian
