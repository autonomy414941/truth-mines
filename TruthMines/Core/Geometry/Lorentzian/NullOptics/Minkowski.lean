module

public import TruthMines.Core.Geometry.Lorentzian.NullOptics.Raychaudhuri
public import TruthMines.Core.Geometry.Lorentzian.FlatModelConnection
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic.Module
import Mathlib.Tactic.FinCases

/-! # A sharp flat-spacetime optical congruence
The incoming congruence here is regular on the negative half-space
`t+z<0`, while its expansion is `2/(t+z)`. This realizes the focusing
rate in the actual Minkowski metric and flat connection, not just an
abstract scalar solution.
-/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Bundle
open scoped Manifold ContDiff Topology
namespace TruthMines.Core.Geometry.Lorentzian.NullOptics.Minkowski
abbrev Spacetime := ℝ × (Fin 3 → ℝ)
local notation "J" => 𝓘(ℝ,Spacetime)
local notation "D" => AtlasConnection.chosenFlat (E := Spacetime) (M := Spacetime)

def timeCoordinate : Spacetime →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (Fin 3 → ℝ)
def spatialCoordinate (i : Fin 3) : Spacetime →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ ℝ (Fin 3 → ℝ))
def nullCoordinate : Spacetime →L[ℝ] ℝ := timeCoordinate + spatialCoordinate 0
def spatialBasis (i : Fin 3) : Spacetime := (0, fun j => if i = j then 1 else 0)
def centralVelocity : Spacetime := (1/2, fun j => if j = 0 then 1/2 else 0)
def conjugateDirection : Spacetime := (1, fun j => if j = 0 then -1 else 0)
def screenSlope (i : Fin 3) (p : Spacetime) : ℝ := spatialCoordinate i p * (nullCoordinate p)⁻¹
def screenSlopeDerivative (i : Fin 3) (p : Spacetime) : Spacetime →L[ℝ] ℝ :=
  (nullCoordinate p)⁻¹ • (spatialCoordinate i - screenSlope i p • nullCoordinate)
def screenDirection (i : Fin 3) (p : Spacetime) : Spacetime := screenSlope i p • conjugateDirection + spatialBasis i

/-- An incoming family of future affine null rays. -/
def generator (p : Spacetime) : Spacetime :=
  centralVelocity + (((screenSlope 1 p)^2 / 2) • conjugateDirection + screenSlope 1 p • spatialBasis 1) + (((screenSlope 2 p)^2 / 2) • conjugateDirection + screenSlope 2 p • spatialBasis 2)

private theorem f_deriv (i : Fin 3) (p : Spacetime) (hr : nullCoordinate p ≠ 0) :
    HasFDerivAt (screenSlope i) (screenSlopeDerivative i p) p := by
  have hi := (hasFDerivAt_inv hr).comp p nullCoordinate.hasFDerivAt
  have hh := (spatialCoordinate i).hasFDerivAt.mul hi
  apply hh.congr_fderiv
  apply ContinuousLinearMap.ext
  intro v
  simp [screenSlopeDerivative, screenSlope, ContinuousLinearMap.comp_apply, smul_eq_mul]
  field_simp
  ring

private theorem summand_deriv (i : Fin 3) (p : Spacetime) (hr : nullCoordinate p ≠ 0) :
    HasFDerivAt (fun q => ((screenSlope i q)^2 / 2) • conjugateDirection + screenSlope i q • spatialBasis i)
      ((screenSlopeDerivative i p).smulRight (screenDirection i p)) p := by
  have hf := f_deriv i p hr
  have hpow := (hf.pow 2).const_smul (1 / 2 : ℝ)
  have hsum := (hpow.smul_const conjugateDirection).add (hf.smul_const (spatialBasis i))
  have hh := hsum.congr_fderiv (show _ = (screenSlopeDerivative i p).smulRight (screenDirection i p) by
    apply ContinuousLinearMap.ext
    intro v
    simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one, screenDirection, smul_add, smul_smul, smul_eq_mul]
    module)
  convert hh using 1
  funext q; simp only [Pi.add_apply, Pi.smul_apply]
  congr 2; ring

private theorem generator_deriv (p : Spacetime) (hr : nullCoordinate p ≠ 0) :
    HasFDerivAt generator ((screenSlopeDerivative 1 p).smulRight (screenDirection 1 p) +
      (screenSlopeDerivative 2 p).smulRight (screenDirection 2 p)) p := by
  have h := (summand_deriv 1 p hr).const_add centralVelocity
  exact h.add (summand_deriv 2 p hr)

private theorem generator_smooth (p : Spacetime) (hr : nullCoordinate p ≠ 0) :
    ContDiffAt ℝ ∞ generator p := by
  have hf (i : Fin 3) : ContDiffAt ℝ ∞ (screenSlope i) p :=
    (spatialCoordinate i).contDiff.contDiffAt.mul (nullCoordinate.contDiff.contDiffAt.inv hr)
  have h (i : Fin 3) : ContDiffAt ℝ ∞ (fun q => ((screenSlope i q)^2 / 2) • conjugateDirection + screenSlope i q • spatialBasis i) p :=
    (((hf i).pow 2).div_const 2).smul contDiffAt_const |>.add ((hf i).smul contDiffAt_const)
  exact (contDiffAt_const.add (h 1)).add (h 2)

private theorem r_gen (p : Spacetime) : nullCoordinate (generator p) = 1 := by
  simp [nullCoordinate, timeCoordinate, spatialCoordinate, generator, conjugateDirection, spatialBasis, centralVelocity, smul_eq_mul]
  ring

private theorem transverse_gen (p : Spacetime) :
    spatialCoordinate 1 (generator p) = screenSlope 1 p ∧ spatialCoordinate 2 (generator p) = screenSlope 2 p := by
  norm_num [generator, spatialCoordinate, spatialBasis, centralVelocity, conjugateDirection, smul_eq_mul]

private theorem F_gen (p : Spacetime) : screenSlopeDerivative 1 p (generator p) = 0 ∧ screenSlopeDerivative 2 p (generator p) = 0 := by
  simp [screenSlopeDerivative, r_gen, transverse_gen, smul_eq_mul]

private theorem F_P (p : Spacetime) :
    screenSlopeDerivative 1 p (screenDirection 1 p) = (nullCoordinate p)⁻¹ ∧ screenSlopeDerivative 2 p (screenDirection 2 p) = (nullCoordinate p)⁻¹ := by
  norm_num [screenDirection, screenSlopeDerivative, nullCoordinate, timeCoordinate, spatialCoordinate, spatialBasis, conjugateDirection, smul_eq_mul]

private theorem generator_expansion (p : Spacetime) (hr : nullCoordinate p ≠ 0) :
    expansion D generator p = 2 / nullCoordinate p := by
  unfold expansion
  rw [AtlasConnection.chosenFlat_model_eq_fderiv (Y := generator) p, (generator_deriv p hr).fderiv]
  change LinearMap.trace ℝ Spacetime (((screenSlopeDerivative 1 p).smulRight (screenDirection 1 p) +
      (screenSlopeDerivative 2 p).smulRight (screenDirection 2 p)).toLinearMap) = _
  have h : (((screenSlopeDerivative 1 p).smulRight (screenDirection 1 p) +
      (screenSlopeDerivative 2 p).smulRight (screenDirection 2 p)).toLinearMap) =
      (screenSlopeDerivative 1 p).toLinearMap.smulRight (screenDirection 1 p) + (screenSlopeDerivative 2 p).toLinearMap.smulRight (screenDirection 2 p) := by
    apply LinearMap.ext
    intro v
    simp
  rw [h, map_add, LinearMap.trace_smulRight, LinearMap.trace_smulRight]
  change screenSlopeDerivative 1 p (screenDirection 1 p) + screenSlopeDerivative 2 p (screenDirection 2 p) = _
  rw [(F_P p).1, (F_P p).2]
  ring

private theorem generator_null (g : LorentzianMetric J Spacetime)
    (eval : ∀ p u v : Spacetime, g.form p u v = -u.1 * v.1 + ∑ j, u.2 j * v.2 j) (p : Spacetime) :
    g.form p (generator p) (generator p) = 0 := by
  rw [eval]
  simp [generator, spatialBasis, conjugateDirection, centralVelocity, Fin.sum_univ_three, smul_eq_mul]
  ring

private theorem paired_P (g : LorentzianMetric J Spacetime)
    (eval : ∀ p u v : Spacetime, g.form p u v = -u.1 * v.1 + ∑ j, u.2 j * v.2 j)
    (p u : Spacetime) : g.form p u (screenDirection 1 p) = spatialCoordinate 1 u - screenSlope 1 p * nullCoordinate u ∧
      g.form p u (screenDirection 2 p) = spatialCoordinate 2 u - screenSlope 2 p * nullCoordinate u := by
  constructor <;> rw [eval] <;>
    simp [screenDirection, spatialBasis, conjugateDirection, timeCoordinate, spatialCoordinate, nullCoordinate, Fin.sum_univ_three, smul_eq_mul] <;> ring

/-- The actual flat model realizes all geometric hypotheses of the null
Raychaudhuri equation with strictly negative expansion throughout an
open region and the exact classical inverse affine dependence. -/
theorem incoming_congruence :
    ∃ g : LorentzianMetric J Spacetime,
      (∀ p u v : Spacetime, g.form p u v = -u.1 * v.1 + ∑ j, u.2 j * v.2 j) ∧
      Module.finrank ℝ Spacetime = 4 ∧ IsOpen {p : Spacetime | nullCoordinate p < 0} ∧
      g.toPseudoRiemannianMetric.Compatible D ∧
      ContMDiffOn J (𝓘(ℝ,Spacetime)).tangent ∞ (fun p => (⟨p, generator p⟩ : TangentBundle J Spacetime)) {p : Spacetime | nullCoordinate p < 0} ∧
      (∀ p : Spacetime, nullCoordinate p < 0 → generator p ≠ 0 ∧
        g.form p (generator p) (generator p) = 0 ∧
        D generator p (generator p) = 0 ∧
        expansion D generator p = 2 / nullCoordinate p ∧
        CurvatureOperator.ricciTensor D AtlasConnection.chosenFlat_model_contMDiffOn
          AtlasConnection.chosenFlat_torsion p (generator p) (generator p) = 0) ∧
      IsIrrotationalOn g D generator {p : Spacetime | nullCoordinate p < 0} := by
  obtain ⟨g,eval,_⟩ := MinkowskiWitness.flat_slice_pairing 3
  refine ⟨g,eval, ?_, isOpen_lt nullCoordinate.continuous continuous_const,
    AtlasConnection.chosenFlat_model_compatible_constant _ ?_, ?_, ?_, ?_⟩
  · norm_num [Spacetime, Module.finrank_prod, Module.finrank_fin_fun]
  · intro p q; apply ContinuousLinearMap.ext; intro u; apply ContinuousLinearMap.ext; intro v
    exact (eval p u v).trans (eval q u v).symm
  · intro p hp
    exact (contMDiffAt_vectorSpace_iff_contDiffAt.mpr (generator_smooth p hp.ne)).contMDiffWithinAt
  · intro p hp
    refine ⟨?_, generator_null g eval p, ?_, generator_expansion p hp.ne, ?_⟩
    · intro h
      have h1 := r_gen p
      rw [h, map_zero] at h1
      norm_num at h1
    · rw [AtlasConnection.chosenFlat_model_eq_fderiv (Y := generator) p, (generator_deriv p hp.ne).fderiv]
      change (screenSlopeDerivative 1 p (generator p) • screenDirection 1 p + screenSlopeDerivative 2 p (generator p) • screenDirection 2 p) = 0
      rw [(F_gen p).1, (F_gen p).2, zero_smul, zero_smul, add_zero]
    · rw [AtlasConnection.chosenFlat_model_ricci_zero]
      simp
  · intro p hp u v _ _
    rw [AtlasConnection.chosenFlat_model_eq_fderiv (Y := generator) p, (generator_deriv p hp.ne).fderiv]
    change g.form p u (screenSlopeDerivative 1 p v • screenDirection 1 p + screenSlopeDerivative 2 p v • screenDirection 2 p) =
      g.form p v (screenSlopeDerivative 1 p u • screenDirection 1 p + screenSlopeDerivative 2 p u • screenDirection 2 p)
    simp [map_add, map_smul, (paired_P g eval p u).1, (paired_P g eval p u).2,
      (paired_P g eval p v).1, (paired_P g eval p v).2, screenSlopeDerivative, smul_eq_mul]
    ring

/-- The central affine ray in the incoming congruence runs over the entire
negative half-line and its expansion is exactly 2/s. Hence intervals can
approach the comparison bound arbitrarily closely. -/
theorem central_affine_ray (s : ℝ) (hs : s < 0) :
    nullCoordinate (s • centralVelocity) = s ∧ HasDerivAt (fun t : ℝ => t • centralVelocity) (generator (s • centralVelocity)) s ∧
    expansion D generator (s • centralVelocity) = 2 / s := by
  have rc : nullCoordinate centralVelocity = 1 := by norm_num [nullCoordinate, timeCoordinate, spatialCoordinate, centralVelocity]
  have hrc : nullCoordinate (s • centralVelocity) = s := by simp [map_smul, rc]
  have hK : generator (s • centralVelocity) = centralVelocity := by
    simp [generator, screenSlope, spatialCoordinate, centralVelocity, smul_eq_mul]
  refine ⟨hrc, ?_, ?_⟩
  · rw [hK]
    simpa using (hasDerivAt_id s).smul_const centralVelocity
  · rw [generator_expansion _ (by rw [hrc]; exact hs.ne), hrc]

/-- Apply the intrinsic focusing theorem to an actual contracting central
ray of the flat null congruence. Every closed interval in the regular
negative half-line satisfies the theorem's geometric hypotheses. -/
theorem central_ray_focusing_calibration {a b : ℝ} (hab : a ≤ b) (hb : b < 0) :
    b - a < -(2 / expansion D generator (a • centralVelocity)) := by
  obtain ⟨g, _, hdim, hU, hc, hK, hfield, hw⟩ := incoming_congruence
  let U := {p : Spacetime | nullCoordinate p < 0}
  let γ : ℝ → Spacetime := fun s => s • centralVelocity
  have hγ : MapsTo γ (Icc a b) U := by
    intro s hs
    have hs0 := lt_of_le_of_lt hs.2 hb
    change nullCoordinate (s • centralVelocity) < 0
    rw [(central_affine_ray s hs0).1]
    exact hs0
  have hvel : ∀ s ∈ Icc a b, HasMFDerivWithinAt 𝓘(ℝ,ℝ) J γ (Icc a b) s
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (generator (γ s))) := by
    intro s hs
    have H : HasDerivAt γ (generator (γ s)) s :=
      (central_affine_ray s (hs.2.trans_lt hb)).2.1
    have H' := H.hasFDerivAt.hasMFDerivAt
    exact H'.hasMFDerivWithinAt
  have ha : expansion D generator (γ a) < 0 := by
    rw [(central_affine_ray a (hab.trans_lt hb)).2.2]
    exact div_neg_of_pos_of_neg (by norm_num) (hab.trans_lt hb)
  refine null_focusing_time_lt g hdim D AtlasConnection.chosenFlat_model_contMDiffOn
    AtlasConnection.chosenFlat_torsion hc generator hU hK
    (fun p hp => (hfield p hp).1) (fun p hp => (hfield p hp).2.1)
    (fun p hp => (hfield p hp).2.2.1) hw hab γ hγ hvel ?_ ha
  intro s hs
  rw [(hfield (γ s) (hγ hs)).2.2.2.2]

end TruthMines.Core.Geometry.Lorentzian.NullOptics.Minkowski
