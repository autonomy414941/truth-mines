module

public import TruthMines.Results.NullFaceAttachment.Test
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Weak derivatives in the target chart determine the original-side energy -/

@[expose] public noncomputable section

open Set Metric Filter MeasureTheory Function
open scoped ContDiff Topology
open TruthMines.Results.WeakNullPatchEnergy

namespace TruthMines.Results.NullFaceAttachment

open Chart Optical
attribute [local instance] Chart.formSpace Chart.formGroup

namespace Weak

section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {m : E → F} {A : Set E} {d : E → F}

lemma unique (ha : IsOpen A) (h : ∀ p ∈ A, ContDiffAt ℝ ∞ m p)
    (hD : LocallyIntegrableOn d A) (V : E)
    (ht : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ A →
      (∫ y, φ y • d y) = -(∫ y, fderiv ℝ φ y V • m y)) :
    ∀ᵐ y, y ∈ A → d y = fderiv ℝ m y V := by
  have hc := local_differential ha h V
  have he := ha.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hD.sub hc)
  simp only [Pi.sub_apply,sub_eq_zero] at he
  apply he
  intro φ hφ hs hA
  simp only [smul_sub]
  rw [integral_sub (integrable_test hD hφ.continuous hs hA)
    (integrable_test hc hφ.continuous hs hA),ht _ hφ hs hA,identity ha h hφ hs hA,sub_self]

end

variable {m : Event → Form} {A : Set Event} {D : Event → Event →L[ℝ] Form}

lemma metric_energy (ha : IsOpen A) (h : ∀ p ∈ A, ContDiffAt ℝ ∞ m p)
    (hd : IntegrableOn D A) (hq : IntegrableOn (fun y => ‖D y‖ ^ 2) A)
    (ht : ∀ φ : Event → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ A →
      ∀ V, (∫ y, φ y • D y V) = -(∫ y, fderiv ℝ φ y V • m y)) :
    IntegrableOn (fun y => ‖fderiv ℝ m y‖ ^ 2) A := by
  have : (volume : Measure Event).IsAddHaarMeasure := event_haar
  let b := Module.finBasis ℝ Event
  have he : ∀ᵐ y, ∀ i, y ∈ A → D y (b i) = fderiv ℝ m y (b i) :=
    ae_all_iff.mpr fun i => unique ha h
      (IntegrableOn.locallyIntegrableOn
        ((ContinuousLinearMap.apply ℝ Form (b i)).integrable_comp hd)) (b i)
      (fun φ hφ hs hA => ht φ hφ hs hA _)
  apply Integrable.congr hq
  apply (ae_restrict_iff' ha.measurableSet).mpr
  filter_upwards [he] with y hy ha'
  have hm : (D y).toLinearMap = (fderiv ℝ m y).toLinearMap := b.ext fun i => hy i ha'
  have hj : D y = fderiv ℝ m y :=
    ContinuousLinearMap.ext fun V => DFunLike.congr_fun hm V
  rw [hj]

end Weak

lemma weakNear.one_sided {Y : Chart} {m : Event → Form} (hw : weakNear m)
    (h : ∀ p ∈ Y.target, ContDiffAt ℝ ∞ m p) : oneSided Y m := by
  obtain ⟨r,D,hr,_,hD,ht⟩ := hw
  have : IsFiniteMeasure (volume.restrict (ball (0:Event) r)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hi : IntegrableOn D (ball 0 r) := hD.integrable (by norm_num)
  have hp : IntegrableOn (fun y => ‖D y‖^2) (ball 0 r) :=
    MemLp.integrable_norm_pow (p := 2) (by norm_num; exact hD) (by norm_num)
  exact ⟨r,hr,Weak.metric_energy (Y.open_target.inter isOpen_ball) (fun _ h' => h _ h'.1)
    (hi.mono_set inter_subset_right) (hp.mono_set inter_subset_right)
    (fun φ hφ hs ha => ht φ hφ hs (ha.trans inter_subset_right))⟩

end TruthMines.Results.NullFaceAttachment
