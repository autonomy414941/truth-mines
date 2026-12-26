module

public import TruthMines.Results.WeakNullPatchEnergy.Statement.Metric
public import TruthMines.Results.WeakNullPatchEnergy.Flux
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Transfer from the actual metric to its Levi-Civita connection and back -/

@[expose] public noncomputable section

open MeasureTheory Set Function Metric Filter
open scoped ContDiff Topology

namespace TruthMines.Results.WeakNullPatchEnergy

namespace Chart

attribute [local instance] formSpace formGroup

variable {g : Optical} {Y : Chart} {K : ℝ} {m : Event → Form} {p : Event}

lemma Attached.surjective (hY : Attached Y) (hp : p ∈ slab) : Surjective (J Y p) := by
  have h0 : (Y ∘ Y.symm) =ᶠ[𝓝 (Y p)] id :=
    Y.eventually_right_inverse (Y.map_source (hY.source hp))
  have h1 := h0.fderiv_eq (𝕜 := ℝ)
  have hy : DifferentiableAt ℝ Y (Y.symm (Y p)) := by
    rw [Y.left_inv (hY.source hp)]
    exact (hY.smooth _ hp).differentiableAt (by simp)
  rw [fderiv_comp _ hy ((hY.inverse _ hp).differentiableAt (by simp)), fderiv_id,
    Y.left_inv (hY.source hp)] at h1
  exact fun V => ⟨fderiv ℝ Y.symm (Y p) V, DFunLike.congr_fun h1 V⟩

/-- Transformed connection with the two input slots still in the original chart. -/
def transferred (g : Optical) (Y : Chart) (p X Z : Event) :=
  J Y p (g.Γ p X Z) - fderiv ℝ (J Y) p X Z

lemma Representation.pull (h : Representation g Y K m) (hp : p ∈ slab) (X Z : Event) :
    g.metric p X Z = m (Y p) (J Y p X) (J Y p Z) :=
  (h.isometry p hp).self_of_nhds X Z

lemma Representation.transfer (h : Representation g Y K m) (hY : Attached Y)
    (hp : p ∈ slab) (X Z W : Event) :
    g.dg p X Z W = fderiv ℝ m (Y p) (J Y p X) (J Y p Z) (J Y p W) +
      m (Y p) (fderiv ℝ (J Y) p X Z) (J Y p W) +
      m (Y p) (fderiv ℝ (J Y) p X W) (J Y p Z) := by
  have he : (fun q => g.metric q Z W) =ᶠ[𝓝 p]
      fun q => m (Y q) (J Y q Z) (J Y q W) :=
    (h.isometry p hp).mono (fun _ he => he Z W)
  have hj := ((hY.J_smooth hp).differentiableAt (by simp)).hasFDerivAt
  have ha (Z : Event) := hj.clm_apply (hasFDerivAt_const Z p)
  have hm := ((h.smooth p hp).differentiableAt (by simp)).hasFDerivAt.comp p
    ((hY.smooth p hp).differentiableAt (by simp)).hasFDerivAt
  have hd := ((hm.clm_apply (ha Z)).clm_apply (ha W)).fderiv
  unfold Optical.dg
  rw [he.fderiv_eq]
  refine (DFunLike.congr_fun hd X).trans ?_
  simp [J]
  rw [h.symm (Y p) (fderiv ℝ Y p Z)]
  ring

/-- The actual metric derivative in the new chart. The derivative of the
transition is allowed to be arbitrarily large as the face is approached. -/
lemma Representation.metric_derivative (h : Representation g Y K m) (hY : Attached Y)
    (hp : p ∈ slab) (hg : g.RegularAt p) (X Z W : Event) :
    fderiv ℝ m (Y p) (J Y p X) (J Y p Z) (J Y p W) =
      m (Y p) (transferred g Y p X Z) (J Y p W) +
      m (Y p) (transferred g Y p X W) (J Y p Z) := by
  have hs : (fun q => g.metric q Z W) =ᶠ[𝓝 p] fun q => g.metric q W Z := by
    filter_upwards [h.isometry _ hp] with q hq
    rw [hq,hq,h.symm]
  have hd : g.dg p X Z W = g.dg p X W Z :=
    DFunLike.congr_fun (hs.fderiv_eq (𝕜 := ℝ)) X
  have h1 := hg.koszul X Z W
  have h2 := hg.koszul X W Z
  rw [h.pull hp] at h1 h2
  simp only [transferred,map_sub,sub_apply]
  linarith only [h1,h2,hd,h.transfer hY hp X Z W]

lemma transferred_symm (hY : Attached Y) (hp : p ∈ slab)
    (hg : g.RegularAt p) (X Z : Event) :
    transferred g Y p X Z = transferred g Y p Z X := by
  have hs : fderiv ℝ (J Y) p X Z = fderiv ℝ (J Y) p Z X :=
    (hY.smooth _ hp).isSymmSndFDerivAt (by simp) X Z
  rw [transferred,transferred,hs,hg.torsion]

lemma Representation.target_koszul (h : Representation g Y K m) (hY : Attached Y)
    (hp : p ∈ slab) (hg : g.RegularAt p) (X Z W : Event) :
    2 * m (Y p) (transferred g Y p X Z) (J Y p W) =
      fderiv ℝ m (Y p) (J Y p X) (J Y p Z) (J Y p W) +
      fderiv ℝ m (Y p) (J Y p Z) (J Y p X) (J Y p W) -
      fderiv ℝ m (Y p) (J Y p W) (J Y p X) (J Y p Z) := by
  simp only [h.metric_derivative hY hp hg]
  rw [transferred_symm hY hp hg Z X, transferred_symm hY hp hg W X,
    transferred_symm hY hp hg W Z]
  ring

end Chart

end TruthMines.Results.WeakNullPatchEnergy
