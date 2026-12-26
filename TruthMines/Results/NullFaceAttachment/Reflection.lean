module

public import TruthMines.Results.NullFaceAttachment.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Time reflection controls the inverse even at boundary points -/

@[expose] public noncomputable section

open Set Metric Filter MeasureTheory Function
open scoped ContDiff Topology
open TruthMines.Results.WeakNullPatchEnergy

namespace TruthMines.Results.NullFaceAttachment

open Chart Optical
attribute [local instance] Chart.formSpace Chart.formGroup

lemma from_diagonal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : E →L[ℝ] E →L[ℝ] ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hs : ∀ x y, B x y = B y x) (hb : ∀ x, |B x x| ≤ C * ‖x‖^2) :
    ‖B‖ ≤ 3*C := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro X hX
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro Z hZ
  rw [Real.norm_eq_abs,abs_le]
  have h1 := abs_le.mp (hb X)
  have h2 := abs_le.mp (hb Z)
  rw [hX] at h1
  rw [hZ] at h2
  have h3 : |B (X+Z) (X+Z)| ≤ C * (2:ℝ)^2 :=
    (hb _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      ((norm_add_le _ _).trans (by rw [hX,hZ]; norm_num)) _) hC)
  simp only [map_add,add_apply,hs Z X,abs_le] at h3
  constructor <;> linarith only [h1,h2,h3]

lemma eval_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℝ) (V W : E) :
    |B V W| ≤ ‖B‖ * ‖V‖ * ‖W‖ :=
  ((B V).le_opNorm W).trans (mul_le_mul_of_nonneg_right (B.le_opNorm V) (norm_nonneg _))

def reflectT (V : Event) : Event := (-V.1,V.2)

lemma reflect_norm (V : Event) : ‖reflectT V‖ = ‖V‖ := by
  simp [reflectT, Prod.norm_def]

lemma reflect_eq (V : Event) : reflectT V = V - (2*V.1) • axis 1 := by
  ext <;> simp [reflectT,axis]
  ring

namespace Target

variable {m : Event → Form} {C : ℝ} (h : Target m C) {y : Event}
include h

lemma major (hc : 0 < C) (hy : y ∈ ball (0:Event) 1) : ‖m y‖ ≤ 3*C := by
  apply from_diagonal hc.le (h.symm y)
  intro Z
  have hv : Z.1^2 ≤ ‖Z‖^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_v Z) _
  have hx := pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le Z) 2
  apply abs_le.mpr
  constructor
  · apply le_of_mul_le_mul_left _ hc
    linarith only [h.spatial _ hy Z,mul_le_mul_of_nonneg_left hv (sq_nonneg C),sq_nonneg ‖Z‖]
  · apply le_of_mul_le_mul_left _ hc
    linarith only [h.cone _ hy Z,mul_le_mul_of_nonneg_left hx (sq_nonneg C),sq_nonneg Z.1]

lemma reflect (hy : y ∈ ball (0:Event) 1) (V : Event) :
    ‖V‖^2 ≤ C * m y V (reflectT V) := by
  let W := V - V.1 • axis 1
  have he : W = (0,V.2) := by ext <;> simp [W,axis]
  have hw : ‖W‖ = ‖V.2‖ := by rw [he,Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)]
  have hs := h.spatial y hy W
  rw [hw,show W.1 = 0 by rw [he],zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at hs
  have ha : C * m y (axis 1) (axis 1) ≤ -1 := by simpa [axis] using h.cone y hy (axis 1)
  have h1 : ‖V‖^2 ≤ V.1^2 + ‖V.2‖^2 := by
    rw [Prod.norm_def,Real.norm_eq_abs]
    rcases le_total |V.1| ‖V.2‖ with h'|h'
    · rw [max_eq_right h'];linarith [sq_nonneg V.1]
    · rw [max_eq_left h',sq_abs];linarith [sq_nonneg ‖V.2‖]
  rw [reflect_eq]
  simp only [W,map_sub,map_smul,sub_apply,smul_apply,smul_eq_mul,h.symm y (axis 1) V] at hs ⊢
  linarith only [hs,h1,mul_le_mul_of_nonneg_left ha (sq_nonneg V.1)]

lemma lower (hc : 0 < C) (hy : y ∈ ball (0:Event) 1) (V : Event) :
    ‖V‖ ≤ C * ‖m y V‖ := by
  by_cases hz : V = 0
  · simp [hz]
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hz)
  have he : m y V (reflectT V) ≤ ‖m y V‖ * ‖V‖ := by
    have hi := (m y V).le_opNorm (reflectT V)
    rw [Real.norm_eq_abs,reflect_norm] at hi
    exact (le_abs_self _).trans hi
  linarith only [h.reflect hy V,mul_le_mul_of_nonneg_left he hc.le]

end Target

namespace Overlap

variable {g : Optical} {Y : Chart} {m : Event → Form} {C : ℝ}
  (d : Overlap g Y m) {p : Event}
include d

lemma reflected (htgt : Target m C) (hp : p ∈ Y.source) (Z : Event) (h : g.metric p Z Z = 0) :
    ‖J Y p Z‖^2 ≤ -2*C*dt Y p Z*g.metric p (vertical Y p) Z := by
  have ht := htgt.reflect (d.target (Y.map_source hp)) (J Y p Z)
  rw [reflect_eq,map_sub,map_smul,smul_eq_mul,
    htgt.symm _ _ (axis 1),← d.J_vertical hp,← d.isometry _ hp,
    ← d.isometry _ hp,h] at ht
  unfold dt
  linarith only [ht]

lemma sign (hc : 0 < C) (ho : OpticalBounds g C) (htgt : Target m C)
    (hp : p ∈ Y.source) : 0 < dt Y p U * (vertical Y p).1 := by
  have ha := (one_div_pos.mpr hc).trans_le (ho.lapse _ (d.source hp)).1
  have hn : J Y p U ≠ 0 := by
    intro hz
    have h := d.isometry _ hp (g.L p) U
    rw [metric_U,hz,map_zero] at h
    change -2*g.a p*1 = 0 at h
    linarith
  have hh := d.reflected htgt hp U (metric_UU _ _)
  rw [metric_U] at hh
  have he := (sq_pos_of_pos (norm_pos_iff.mpr hn)).trans_le hh
  exact pos_of_mul_pos_right (show 0 < (4*C*g.a p)*(dt Y p U * (vertical Y p).1)
    by linarith only [he]) (by positivity)

end Overlap

end TruthMines.Results.NullFaceAttachment
