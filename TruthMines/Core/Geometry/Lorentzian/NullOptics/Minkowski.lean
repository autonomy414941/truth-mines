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
abbrev V := ℝ × (Fin 3 → ℝ)
local notation "J" => 𝓘(ℝ,V)
local notation "D" => AtlasConnection.chosenFlat (E := V) (M := V)

def time : V →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (Fin 3 → ℝ)
def spatial (i : Fin 3) : V →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ ℝ (Fin 3 → ℝ))
def r : V →L[ℝ] ℝ := time + spatial 0
def e (i : Fin 3) : V := (0, fun j => if i = j then 1 else 0)
def c : V := (1/2, fun j => if j = 0 then 1/2 else 0)
def l : V := (1, fun j => if j = 0 then -1 else 0)
def f (i : Fin 3) (p : V) : ℝ := spatial i p * (r p)⁻¹
def F (i : Fin 3) (p : V) : V →L[ℝ] ℝ :=
  (r p)⁻¹ • (spatial i - f i p • r)
def P (i : Fin 3) (p : V) : V := f i p • l + e i

/-- An incoming family of future affine null rays. -/
def generator (p : V) : V :=
  c + (((f 1 p)^2 / 2) • l + f 1 p • e 1) + (((f 2 p)^2 / 2) • l + f 2 p • e 2)

private theorem f_deriv (i : Fin 3) (p : V) (hr : r p ≠ 0) :
    HasFDerivAt (f i) (F i p) p := by
  have hi := (hasFDerivAt_inv hr).comp p r.hasFDerivAt
  have hh := (spatial i).hasFDerivAt.mul hi
  apply hh.congr_fderiv
  apply ContinuousLinearMap.ext
  intro v
  simp [F, f, ContinuousLinearMap.comp_apply, smul_eq_mul]
  field_simp
  ring

private theorem summand_deriv (i : Fin 3) (p : V) (hr : r p ≠ 0) :
    HasFDerivAt (fun q => ((f i q)^2 / 2) • l + f i q • e i)
      ((F i p).smulRight (P i p)) p := by
  have hf := f_deriv i p hr
  have hpow := (hf.pow 2).const_smul (1 / 2 : ℝ)
  have hsum := (hpow.smul_const l).add (hf.smul_const (e i))
  have hh := hsum.congr_fderiv (show _ = (F i p).smulRight (P i p) by
    apply ContinuousLinearMap.ext
    intro v
    simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one, P, smul_add, smul_smul, smul_eq_mul]
    module)
  convert hh using 1
  funext q; simp only [Pi.add_apply, Pi.smul_apply]
  congr 2; ring

private theorem generator_deriv (p : V) (hr : r p ≠ 0) :
    HasFDerivAt generator ((F 1 p).smulRight (P 1 p) +
      (F 2 p).smulRight (P 2 p)) p := by
  have h := (summand_deriv 1 p hr).const_add c
  exact h.add (summand_deriv 2 p hr)

private theorem generator_smooth (p : V) (hr : r p ≠ 0) :
    ContDiffAt ℝ ∞ generator p := by
  have hf (i : Fin 3) : ContDiffAt ℝ ∞ (f i) p :=
    (spatial i).contDiff.contDiffAt.mul (r.contDiff.contDiffAt.inv hr)
  have h (i : Fin 3) : ContDiffAt ℝ ∞ (fun q => ((f i q)^2 / 2) • l + f i q • e i) p :=
    (((hf i).pow 2).div_const 2).smul contDiffAt_const |>.add ((hf i).smul contDiffAt_const)
  exact (contDiffAt_const.add (h 1)).add (h 2)

private theorem r_gen (p : V) : r (generator p) = 1 := by
  simp [r, time, spatial, generator, l, e, c, smul_eq_mul]
  ring

private theorem transverse_gen (p : V) :
    spatial 1 (generator p) = f 1 p ∧ spatial 2 (generator p) = f 2 p := by
  norm_num [generator, spatial, e, c, l, smul_eq_mul]

private theorem F_gen (p : V) : F 1 p (generator p) = 0 ∧ F 2 p (generator p) = 0 := by
  simp [F, r_gen, transverse_gen, smul_eq_mul]

private theorem F_P (p : V) :
    F 1 p (P 1 p) = (r p)⁻¹ ∧ F 2 p (P 2 p) = (r p)⁻¹ := by
  norm_num [P, F, r, time, spatial, e, l, smul_eq_mul]

private theorem generator_expansion (p : V) (hr : r p ≠ 0) :
    expansion D generator p = 2 / r p := by
  unfold expansion
  rw [AtlasConnection.chosenFlat_model_eq_fderiv (Y := generator) p, (generator_deriv p hr).fderiv]
  change LinearMap.trace ℝ V (((F 1 p).smulRight (P 1 p) +
      (F 2 p).smulRight (P 2 p)).toLinearMap) = _
  have h : (((F 1 p).smulRight (P 1 p) +
      (F 2 p).smulRight (P 2 p)).toLinearMap) =
      (F 1 p).toLinearMap.smulRight (P 1 p) + (F 2 p).toLinearMap.smulRight (P 2 p) := by
    apply LinearMap.ext
    intro v
    simp
  rw [h, map_add, LinearMap.trace_smulRight, LinearMap.trace_smulRight]
  change F 1 p (P 1 p) + F 2 p (P 2 p) = _
  rw [(F_P p).1, (F_P p).2]
  ring

private theorem generator_null (g : LorentzianMetric J V)
    (eval : ∀ p u v : V, g.form p u v = -u.1 * v.1 + ∑ j, u.2 j * v.2 j) (p : V) :
    g.form p (generator p) (generator p) = 0 := by
  rw [eval]
  simp [generator, e, l, c, Fin.sum_univ_three, smul_eq_mul]
  ring

private theorem paired_P (g : LorentzianMetric J V)
    (eval : ∀ p u v : V, g.form p u v = -u.1 * v.1 + ∑ j, u.2 j * v.2 j)
    (p u : V) : g.form p u (P 1 p) = spatial 1 u - f 1 p * r u ∧
      g.form p u (P 2 p) = spatial 2 u - f 2 p * r u := by
  constructor <;> rw [eval] <;>
    simp [P, e, l, time, spatial, r, Fin.sum_univ_three, smul_eq_mul] <;> ring

/-- The actual flat model realizes all geometric hypotheses of the null
Raychaudhuri equation with strictly negative expansion throughout an
open region and the exact classical inverse affine dependence. -/
theorem incoming_congruence :
    ∃ g : LorentzianMetric J V,
      g.toPseudoRiemannianMetric.Compatible D ∧
      ContMDiffOn J (𝓘(ℝ,V)).tangent ∞ (fun p => (⟨p, generator p⟩ : TangentBundle J V)) {p : V | r p < 0} ∧
      (∀ p : V, r p < 0 → generator p ≠ 0 ∧
        g.form p (generator p) (generator p) = 0 ∧
        D generator p (generator p) = 0 ∧
        expansion D generator p = 2 / r p ∧
        CurvatureOperator.ricciTensor D AtlasConnection.chosenFlat_model_contMDiffOn
          AtlasConnection.chosenFlat_torsion p (generator p) (generator p) = 0) ∧
      IsIrrotationalOn g D generator {p : V | r p < 0} := by
  obtain ⟨g,eval,_⟩ := MinkowskiWitness.flat_slice_pairing 3
  refine ⟨g, AtlasConnection.chosenFlat_model_compatible_constant _ ?_, ?_, ?_, ?_⟩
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
      change (F 1 p (generator p) • P 1 p + F 2 p (generator p) • P 2 p) = 0
      rw [(F_gen p).1, (F_gen p).2, zero_smul, zero_smul, add_zero]
    · rw [AtlasConnection.chosenFlat_model_ricci_zero]
      simp
  · intro p hp u v _ _
    rw [AtlasConnection.chosenFlat_model_eq_fderiv (Y := generator) p, (generator_deriv p hp.ne).fderiv]
    change g.form p u (F 1 p v • P 1 p + F 2 p v • P 2 p) =
      g.form p v (F 1 p u • P 1 p + F 2 p u • P 2 p)
    simp [map_add, map_smul, (paired_P g eval p u).1, (paired_P g eval p u).2,
      (paired_P g eval p v).1, (paired_P g eval p v).2, F, smul_eq_mul]
    ring

/-- The central affine ray in the incoming congruence runs over the entire
negative half-line and its expansion is exactly 2/s. Hence intervals can
approach the comparison bound arbitrarily closely. -/
theorem central_affine_ray (s : ℝ) (hs : s < 0) :
    r (s • c) = s ∧ HasDerivAt (fun t : ℝ => t • c) (generator (s • c)) s ∧
    expansion D generator (s • c) = 2 / s := by
  have rc : r c = 1 := by norm_num [r, time, spatial, c]
  have hrc : r (s • c) = s := by simp [map_smul, rc]
  have hK : generator (s • c) = c := by
    simp [generator, f, spatial, c, smul_eq_mul]
  refine ⟨hrc, ?_, ?_⟩
  · rw [hK]
    simpa using (hasDerivAt_id s).smul_const c
  · rw [generator_expansion _ (by rw [hrc]; exact hs.ne), hrc]

end TruthMines.Core.Geometry.Lorentzian.NullOptics.Minkowski
