module

public import TruthMines.Results.NullFaceAttachment.Basic
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Uniform Jacobian bounds from the two metrics, allowing unbounded boosts -/

@[expose] public noncomputable section

open Set Metric Filter MeasureTheory Function
open scoped ContDiff Topology
open TruthMines.Results.WeakNullPatchEnergy

namespace TruthMines.Results.NullFaceAttachment

open Chart Optical
attribute [local instance] Chart.formSpace Chart.formGroup

def form (B : Form) : LinearMap.BilinForm ℝ Event :=
  LinearMap.mk₂ ℝ (fun X Z => B X Z)
    (by intros;simp) (by intros;simp) (by intros;simp) (by intros;simp)

def gram (B : Form) := (LinearMap.BilinForm.toMatrix (Module.finBasis ℝ Event) (form B)).det

lemma gram_cont : Continuous gram := by
  unfold gram
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i j
  simp only [LinearMap.BilinForm.toMatrix_apply]
  exact (continuous_id.clm_apply continuous_const).clm_apply continuous_const

lemma gram_nonzero {B : Form} {K : ℝ} (h : ∀ V, ‖V‖ ≤ K * ‖B V‖) : gram B ≠ 0 := by
  apply (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero _).mp
  apply LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft
  intro V hv
  have he : B V = 0 := ContinuousLinearMap.ext fun X => hv X
  have hh := h V
  rw [he,norm_zero,mul_zero] at hh
  exact norm_eq_zero.mp (le_antisymm hh (norm_nonneg _))

def pull (B : Form) (A : Event →L[ℝ] Event) : Form :=
  (ContinuousLinearMap.compL ℝ Event Event ℝ).flip A |>.comp (B.comp A)

lemma gram_pull (B : Form) (A : Event →L[ℝ] Event) :
    gram (pull B A) = A.det ^ 2 * gram B := by
  have he : form (pull B A) = (form B).comp A.toLinearMap A.toLinearMap := by
    exact LinearMap.ext fun _ => LinearMap.ext fun _ => rfl
  unfold gram
  rw [he,LinearMap.BilinForm.toMatrix_comp (Module.finBasis ℝ Event),Matrix.det_mul,Matrix.det_mul,
    Matrix.det_transpose,LinearMap.det_toMatrix]
  change A.det * _ * A.det = _
  ring

def window (K : ℝ) : Set Form := {B | ‖B‖ ≤ K ∧ ∀ V, ‖V‖ ≤ K * ‖B V‖}

lemma window_compact (K : ℝ) : IsCompact (window K) := by
  have he : window K = closedBall (0:Form) K ∩
      ⋂ V : Event, {B : Form | ‖V‖ ≤ K * ‖B V‖} := by ext; simp [window]
  rw [he]
  apply (isCompact_closedBall _ _).inter_right
  exact isClosed_iInter fun V => isClosed_le continuous_const
    (continuous_const.mul (continuous_id.clm_apply continuous_const).norm)

lemma gram_bound (K : ℝ) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ B ∈ window K, |gram B| ≤ L ∧ |gram B|⁻¹ ≤ L := by
  obtain ⟨b,hb⟩ := (window_compact K).exists_bound_of_continuousOn gram_cont.continuousOn
  have hi : ContinuousOn (fun B => (gram B)⁻¹) (window K) :=
    gram_cont.continuousOn.inv₀ fun _ h => gram_nonzero h.2
  obtain ⟨c,hc⟩ := (window_compact K).exists_bound_of_continuousOn hi
  refine ⟨max 1 (max b c),le_max_left _ _,fun B h => ?_⟩
  constructor
  · exact (show |gram B| ≤ b from hb B h).trans
      ((le_max_left _ c).trans (le_max_right _ _))
  · rw [← abs_inv]
    exact (show |(gram B)⁻¹| ≤ c from hc B h).trans
      ((le_max_right b _).trans (le_max_right _ _))

lemma jacobian_bound (K : ℝ) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ (B : Form) (A : Event →L[ℝ] Event),
      B ∈ window K → pull B A ∈ window K → 1/L ≤ |A.det| ∧ |A.det| ≤ L := by
  obtain ⟨L,hL,hh⟩ := gram_bound K
  have hL' := zero_lt_one.trans_le hL
  refine ⟨L,hL,fun B A hB hA => ?_⟩
  have h1 := hh _ hB
  have h2 := hh _ hA
  rw [gram_pull,abs_mul,abs_pow] at h2
  have hp := abs_pos.mpr (gram_nonzero hB.2)
  have hp' := abs_pos.mpr (gram_nonzero hA.2)
  rw [gram_pull,abs_mul,abs_pow] at hp'
  have hs := (inv_le_iff_one_le_mul₀ hp).mp h1.2
  have ht := (inv_le_iff_one_le_mul₀ hp').mp h2.2
  constructor
  · rw [div_le_iff₀ hL']
    have hu := mul_le_mul_of_nonneg_left h1.1 (show 0 ≤ |A.det|^2*L by positivity)
    nlinarith only [ht,hu,show 0 ≤ |A.det| * L by positivity]
  · have hu := mul_le_mul_of_nonneg_left hs (sq_nonneg |A.det|)
    nlinarith only [hu,mul_le_mul_of_nonneg_right h2.1 hL'.le,hL']

end TruthMines.Results.NullFaceAttachment
