module

public import TruthMines.Results.FourierCritical.Pulses
public import TruthMines.Core.Analysis.TransportDual.Fourier.Mesh
public import TruthMines.Results.SlicingSharpness.Cloud

/-!
# Separated copies of the unit ball at dyadic radii
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open TruthMines.Core.Analysis.SlicedTransport.DyadicLayers
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.FourierCritical

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.SlicingSharpness
open TruthMines.FourierTransport

namespace Examples

open TruthMines.Core.Analysis.FourierTransport.Sharp

variable {d : ℕ} [NeZero d] {i j : ℕ}

def shift (i : ℕ) (x : Space d) := radius i • (x + axis d 5)

def unshift (i : ℕ) (x : Space d) := (radius i)⁻¹ • x - axis d 5

@[fun_prop] lemma measurable_shift (i : ℕ) : Measurable (shift (d := d) i) := by
  unfold shift
  fun_prop

@[fun_prop] lemma measurable_unshift (i : ℕ) : Measurable (unshift (d := d) i) := by
  unfold unshift
  fun_prop

lemma undo (i : ℕ) (x : Space d) : unshift i (shift i x) = x := by
  rw [unshift,shift,inv_smul_smul₀ (radius_pos' i).ne',add_sub_cancel_right]

lemma redo (i : ℕ) (x : Space d) : shift i (unshift i x) = x := by
  rw [shift,unshift,sub_add_cancel,smul_inv_smul₀ (radius_pos' i).ne']

def move (i : ℕ) (P : Law d) : Law d where
  μ := P.μ.map (shift i)
  prob := ⟨by rw [Measure.map_apply (measurable_shift i) MeasurableSet.univ,preimage_univ,measure_univ]⟩
  region := unshift i ⁻¹' P.region
  meas := P.meas.preimage (measurable_unshift i)
  full := by
    apply (ae_map_iff (measurable_shift i).aemeasurable (P.meas.preimage (measurable_unshift i))).mpr
    filter_upwards [P.full] with x hx
    simpa only [undo] using hx

lemma moved {P : Law d} {x : Space d} (hx : x ∈ (move i P).region) :
    ∃ y ∈ P.region, x = shift i y :=
  ⟨unshift i x,hx,(redo i x).symm⟩

lemma annulus {P : Law d} (h : ∀ x ∈ P.region, ‖x‖ ≤ 1) {x : Space d}
    (hx : x ∈ (move i P).region) : 4 * radius i ≤ ‖x‖ ∧ ‖x‖ ≤ 6 * radius i := by
  obtain ⟨y,hy,rfl⟩ := moved hx
  have ha := norm_add_le y (axis d 5)
  have hb := norm_sub_le (y + axis d 5) y
  rw [add_sub_cancel_left] at hb
  rw [norm_axis,abs_of_pos (by norm_num)] at ha hb
  rw [shift,norm_smul,Real.norm_of_nonneg (radius_pos' i).le,mul_comm (radius i)]
  exact ⟨mul_le_mul_of_nonneg_right (by linarith [h y hy]) (radius_pos' i).le,
    mul_le_mul_of_nonneg_right (by linarith [h y hy]) (radius_pos' i).le⟩

lemma moved_inside {P : Law d} (i : ℕ) (h : ∀ x ∈ P.region, ‖x‖ ≤ 1) :
    Inside (move i P).μ (6 * radius i) :=
  (move i P).full.mono fun _ hx => (annulus h hx).2

lemma moved_char (P : Law d) (i : ℕ) (ξ : Space d) :
    charFun (move i P).μ ξ =
      charFun P.μ (radius i • ξ) * Complex.exp (↑⟪axis d 5,radius i • ξ⟫ * Complex.I) := by
  rw [← charFun_map_add_const,← charFun_map_smul,Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

lemma moved_error (U : Pair d) (i : ℕ) (ξ : Space d) :
    ‖charFun (move i U.l).μ ξ - charFun (move i U.r).μ ξ‖ = ‖U.diff (radius i • ξ)‖ := by
  rw [moved_char,moved_char,← sub_mul,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one]
  rfl

end Examples

end TruthMines.FourierCritical
