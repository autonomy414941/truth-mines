module

public import TruthMines.ThermalPressure.Plaquette
public import TruthMines.ThermalPressure.Turn

/-!
# Spatial half weights on arbitrary collections of faces
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.ThermalPressure

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory
open MeasureTheory WilsonTransfer SU2WilsonBessel WilsonWeakCoupling CompactHarmonic WilsonThermal
open scoped ENNReal InnerProductSpace ComplexConjugate

variable {L : ℕ} [NeZero L]

abbrev Obs (L : ℕ) [NeZero L] := SliceObs (cube L) 2

theorem observable_apply (F : Obs L) (v : State L) :
    ⇑(F.M v).1 =ᵐ[law L] (fun U => F.1 U * v.1 U) :=
  physicalSliceMultiplier_apply_ae F.1 F.2 v

theorem observable_bound (F : Obs L) {B : ℝ} (hb : 0 ≤ B) (hf : ∀ U, ‖F.1 U‖ ≤ B) :
    ‖F.M‖ ≤ B := by
  refine ContinuousLinearMap.opNorm_le_bound _ hb fun v => ?_
  rw [← Real.norm_of_nonneg hb, ← norm_smul]
  change ‖(F.M v).1‖ ≤ ‖B • v.1‖
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [observable_apply F v, Lp.coeFn_smul B v.1] with U hu hv
  rw [hu, hv, Pi.smul_apply, norm_smul, norm_mul, Real.norm_of_nonneg hb]
  exact mul_le_mul_of_nonneg_right (hf U) (norm_nonneg _)

theorem observable_commute (F G : Obs L) : Commute F.M G.M := by
  have he : F * G = G * F := by
    apply Subtype.ext
    exact mul_comm F.1 G.1
  rw [Commute, SemiconjBy, ← SliceObs.M_mul, ← SliceObs.M_mul, he]

theorem loop_bound (f : Face L) : ‖(loop f).M‖ ≤ 1 := by
  apply observable_bound _ zero_le_one
  intro U
  let a := plaquetteHolonomy (sliceLift U) f.1
  change ‖(halfTrace a : ℂ)‖ ≤ 1
  rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
  have h := chord_sq a 1
  rw [inv_one, mul_one] at h
  constructor
  · nlinarith [chord_nonneg a 1, chord_le_two a 1]
  nlinarith [sq_nonneg (chord a 1)]

theorem loop_star (f : Face L) : star (loop f).M = (loop f).M := by
  rw [← SliceObs.M_star]
  congr 1
  apply Subtype.ext
  ext U : 1
  exact Complex.conj_ofReal _

theorem face_gauge (f : Face L) (g : Gauge L) (U : Slice L) :
    faceDefect (sliceGauge g U) f = faceDefect U f := by
  exact congrArg (fun z : ℂ => 1 - z.re) ((loop f).2 g U)

/-- The diagonal weight on any chosen collection of spatial plaquettes. -/
def wall (s : Finset (Face L)) (β : ℝ) : Obs L := by
  refine ⟨⟨fun U => (Real.exp (-(β * (∑ f ∈ s, faceDefect U f) / 2)) : ℂ), ?_⟩, ?_⟩
  · refine Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      (((continuous_const.mul (continuous_finsetSum _ fun f _ => ?_)).div_const _).neg))
    exact continuous_const.sub (continuous_halfTrace.comp
      ((continuous_plaquetteHolonomy f.1).comp continuous_sliceLift))
  · intro g U
    simp only [ContinuousMap.coe_mk, face_gauge]

theorem wall_eq (β : ℝ) : (wall (L := L) Finset.univ β).1 = sliceWeight β := by
  ext U : 1
  simp only [wall, ContinuousMap.coe_mk, sliceWeight_apply, spatial_sum]

theorem wall_add (s : Finset (Face L)) (β γ : ℝ) :
    (wall s β).M * (wall s γ).M = (wall s (β+γ)).M := by
  rw [← SliceObs.M_mul]
  congr 1
  apply Subtype.ext
  ext U : 1
  change (wall s β).1 U * (wall s γ).1 U = _
  simp only [wall, ContinuousMap.coe_mk, ← Complex.ofReal_mul, ← Real.exp_add]
  congr 2
  ring

@[simp] theorem wall_zero (s : Finset (Face L)) : (wall s 0).M = 1 := by
  rw [← SliceObs.M_one (S := cube L) (N := 2)]
  congr 1
  apply Subtype.ext
  ext U : 1
  change (wall s 0).1 U = 1
  simp [wall]

theorem wall_union {s t : Finset (Face L)} (h : Disjoint s t) (β : ℝ) :
    (wall (s ∪ t) β).M = (wall s β).M * (wall t β).M := by
  rw [← SliceObs.M_mul]
  congr 1
  apply Subtype.ext
  ext U : 1
  change _ = (wall s β).1 U * (wall t β).1 U
  simp only [wall, ContinuousMap.coe_mk, ← Complex.ofReal_mul, ← Real.exp_add,
    Finset.sum_union h]
  congr 2
  ring

theorem wall_star (s : Finset (Face L)) (β : ℝ) :
    star (wall s β).M = (wall s β).M := by
  rw [← SliceObs.M_star]
  congr 1
  apply Subtype.ext
  ext U : 1
  exact Complex.conj_ofReal _

end TruthMines.ThermalPressure
