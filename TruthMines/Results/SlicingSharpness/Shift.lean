module

public import TruthMines.Results.SlicingSharpness.Contrast

/-!
# Converting an axial displacement into transverse translation after projection
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.SlicingSharpness

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace

variable {d : ℕ} [NeZero d] (V : Submodule ℝ (Space d)) (g : Orth d)

def tilt := ‖V.starProjection (back g (e0 d))‖

lemma tilt_nn : 0 ≤ tilt V g := norm_nonneg _

@[fun_prop] lemma tilt_cont : Continuous (tilt V) := by unfold tilt; fun_prop

lemma lateral_add (R : ℝ) (u v : Space d) :
    lateral R (u+v) = lateral R u + lateral R v := by
  unfold lateral axis
  rw [coord_add]
  module

lemma translate {R h : ℝ} (hR : 0 < R) (hh : 0 < h) (hr : 0 < tilt V g) :
    ∃ v : Space d, ‖v‖ = h/R/tilt V g ∧
      project V g (lateral R v) = project V g (axis d h) := by
  let c := V.starProjection (back g (e0 d))
  have hc : c ∈ V := (V.orthogonalProjectionOnto _).property
  have he : coord (turn g c) = tilt V g ^ 2 := by
    have H := Submodule.starProjection_inner_eq_zero (back g (e0 d)) c hc
    rw [inner_sub_left] at H
    rw [coord,← (back g).inner_map_map,back_turn,sub_eq_zero.mp H,real_inner_self_eq_norm_sq]
    rfl
  let a := -(h/R)/(tilt V g)^2
  have ha : a * tilt V g ^ 2 = -(h/R) := div_mul_cancel₀ _ (by positivity)
  have hc' : coord (a • turn g c) = -(h/R) := by
    rw [coord,real_inner_smul_right]
    change a * coord (turn g c) = _
    rw [he,ha]
  refine ⟨a • turn g c,?_,?_⟩
  · rw [norm_smul,LinearIsometryEquiv.norm_map,Real.norm_eq_abs]
    change |-(h/R)/tilt V g^2| * tilt V g = _
    rw [abs_div,abs_neg,abs_of_pos (by positivity),abs_of_pos (by positivity)]
    field_simp
  rw [lateral,hc',axis,smul_sub,smul_smul R (-(h/R)),mul_neg,mul_div_cancel₀ _ hR.ne',
    neg_smul,sub_neg_eq_add,project,map_add,map_add,map_smul,map_smul,map_smul,back_turn,
    map_smul,Submodule.starProjection_orthogonal_apply_eq_zero hc,smul_zero,smul_zero,zero_add]
  rfl

variable (p : Probe d) {R h B : ℝ}

lemma contrast_shift (hR : 0 < R) (hh : 0 < h) (hr : 0 < tilt V g) (k : ℕ)
    (hb : ∀ x, |contrast V p g R h k x| ≤ B) (x : Space d) :
    |contrast V p g R h (k+1) x| ≤ (d+1:ℝ) * (h/R/tilt V g) * B := by
  obtain ⟨v,hv,he⟩ := translate V g hR hh hr
  have hi := noise_shift (fun z => contrast V p g R h k (x + lateral R z))
    ((contrast_cont V p g R h k).comp (by fun_prop)) (fun _ => hb _) v
  have hs (z : Space d) :
      contrast V p g R h k (x + lateral R (z+v)) =
        contrast V p g R h k (x + axis d h + lateral R z) := by
    apply contrast_eq
    rw [lateral_add]
    simp only [project,map_add] at he ⊢
    rw [he]
    abel
  simp only [hs,hv] at hi
  rw [contrast_succ,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith

end TruthMines.SlicingSharpness
