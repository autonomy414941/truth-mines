module

public import TruthMines.Results.NullFaceAttachment.Family
public import TruthMines.Results.NullFaceAttachment.Lower
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Regularity of a mixed inverse on the original side -/

@[expose] public noncomputable section

open Set Metric Filter MeasureTheory Function
open scoped ContDiff Topology
open TruthMines.Results.WeakNullPatchEnergy

namespace TruthMines.Results.NullFaceAttachment

open Chart

namespace Crossing

variable {g : Optical} {Y : Chart} {m : Event → Form} (d : Crossing g Y m) {p : Event}
include d

lemma mixed_iso (hp : p ∈ Y.source) :
    ∃ A : Event ≃L[ℝ] Event, HasFDerivAt (mixed Y) (A : Event →L[ℝ] Event) p := by
  let L := fderiv ℝ (mixed Y) p
  have hi : Injective L.toLinearMap := d.mixed_inj hp
  let A := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hi))
  exact ⟨A,((d.mixed_diff hp).differentiableAt (by simp)).hasFDerivAt⟩

lemma mixed_local : IsLocalHomeomorphOn (mixed Y) Y.source := by
  intro p hp
  obtain ⟨A,hA⟩ := d.mixed_iso hp
  exact ⟨_,(d.mixed_diff hp).mem_toOpenPartialHomeomorph_source hA (by simp),rfl⟩

/-- Differentiate a mixed lift without introducing a preferred global branch. -/
lemma mixed_velocity {q : ℝ → Event} {I : Set ℝ} {t : ℝ} {V : Event}
    (hs : q t ∈ Y.source) (hc : ContinuousWithinAt q I t)
    (hd : HasDerivWithinAt (mixed Y ∘ q) V I t) :
    ∃ Z, HasDerivWithinAt q Z I t ∧ (Z.1,Z.2.1,dt Y (q t) Z) = V := by
  obtain ⟨e,he,hh⟩ := d.mixed_local (q t) hs
  obtain ⟨A,hA⟩ := d.mixed_iso hs
  have hi : HasFDerivAt e.symm (A.symm : Event →L[ℝ] Event) (mixed Y (q t)) := by
    rw [hh]
    apply e.hasFDerivAt_symm (e.map_source he)
    rw [e.left_inv he,← hh]
    exact hA
  refine ⟨A.symm V,?_,?_⟩
  · apply (hi.comp_hasDerivWithinAt t hd).congr_of_eventuallyEq
    · filter_upwards [hc.eventually (e.open_source.eventually_mem he)] with s hs'
      exact (show q s = e.symm (mixed Y (q s)) by rw [hh,e.left_inv hs'])
    rw [comp_apply,comp_apply,hh,e.left_inv he]
  · rw [← d.mixed_deriv hs,hA.fderiv]
    exact A.apply_symm_apply V

lemma mixed_smooth {F : Event → Event} (hc : ContinuousAt F p)
    (hs : F p ∈ Y.source) (he : ∀ᶠ z in 𝓝 p, mixed Y (F z) = z) :
    ContDiffAt ℝ ∞ F p := by
  obtain ⟨A,hA⟩ := d.mixed_iso hs
  have hf := d.mixed_diff hs
  let e : Chart := hf.toOpenPartialHomeomorph _ hA (by simp)
  have ha : F p ∈ e.source := hf.mem_toOpenPartialHomeomorph_source hA (by simp)
  have hi := hf.to_localInverse hA (by simp)
  rw [he.self_of_nhds] at hi
  refine hi.congr_of_eventuallyEq ?_
  filter_upwards [hc.eventually (e.open_source.eventually_mem ha),he] with q hq hq'
  change F q = e.symm q
  exact (e.left_inv hq).symm.trans (congrArg e.symm hq')

end Crossing

/-- Squared displacement in mixed variables, avoiding Euclidean identifications. -/
def action (a b : Event) : ℝ :=
  (b.1-a.1)^2 + ‖b.2.1-a.2.1‖^2 + (b.2.2-a.2.2)^2

lemma action_nn (a b : Event) : 0 ≤ action a b := by unfold action; positivity

lemma action_symm (a b : Event) : action a b = action b a := by
  unfold action
  rw [norm_sub_rev]
  ring

lemma action_bound (a b : Event) : action a b ≤ 3 * ‖b - a‖ ^ 2 := by
  have h1 := pow_le_pow_left₀ (abs_nonneg _) (abs_v (b-a)) 2
  have h2 := pow_le_pow_left₀ (norm_nonneg _) (norm_x (b-a)) 2
  have h3 := pow_le_pow_left₀ (abs_nonneg _) (abs_u (b-a)) 2
  rw [sq_abs] at h1 h3
  simp only [Prod.fst_sub,Prod.snd_sub] at h1 h2 h3
  unfold action
  linarith only [h1,h2,h3]

lemma action_cont (a : Event) : Continuous (action a) := by
  unfold action
  fun_prop

end TruthMines.Results.NullFaceAttachment
