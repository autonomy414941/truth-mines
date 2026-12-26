module

public import TruthMines.Results.NullFaceAttachment.LightCone
public import TruthMines.Results.WeakNullPatchEnergy.Flux
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Linear change of volume and tensor components -/

@[expose] public noncomputable section

open Set Metric Filter MeasureTheory Function
open scoped ContDiff Topology
open TruthMines.Results.WeakNullPatchEnergy

namespace TruthMines.Results.NullFaceAttachment

open scoped Manifold
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.AsymptoticallyKasnerInextendibility
open TruthMines.Results.BlackHoleCauchyHorizonInextendibility

local notation "I₄" => 𝓘(ℝ, Vec4)
local notation "Iₑ" => 𝓘(ℝ, Event)

namespace Atlas

open Chart
attribute [local instance] Chart.formSpace Chart.formGroup

variable {k : Event ≃L[ℝ] Vec4} {A : Set Event} {b : Sym2Field4}

lemma transfer {f : Vec4 → ℝ} (hA : IsOpen A)
    (h : MemLp f 2 (volume.restrict (k '' A))) :
    MemLp (f ∘ k) 2 (volume.restrict A) := by
  have : (volume : Measure Event).IsAddHaarMeasure := event_haar
  have := k.isAddHaarMeasure_map volume
  have he := Measure.isAddLeftInvariant_eq_smul (volume.map k) volume
  apply MemLp.comp_of_map _ k.continuous.measurable.aemeasurable
  have hm := (k.isOpenMap A hA).measurableSet
  rw [← show k ⁻¹' (k '' A) = A from k.injective.preimage_image A,
    ← Measure.restrict_map k.continuous.measurable hm,he,Measure.restrict_smul]
  exact h.smul_measure_nnreal

lemma sum_basis (x : Vec4) : ∑ i, x i • basisVec4 i = x := by
  ext j
  simp [basisVec4_apply]

def entry (b : Sym2Field4) (i j a : Fin 4) (z : Vec4) : ℝ :=
  fderiv ℝ (fun x => b x i j) z (basisVec4 a)

/-- The derivative in product coordinates is a finite linear combination
of ordinary partial derivatives in the atlas chart. -/
lemma components_diff {p : Event}
    (h : ∀ i j, ContDiffAt ℝ ∞ (fun z => b z i j) (k p)) :
    fderiv ℝ (components k b) p = ∑ i, ∑ j, ∑ a, entry b i j a (k p) •
      (coeff k a).smulRight (mono k i j) := by
  have hd (i j : Fin 4) := (((h i j).differentiableAt (by simp)).hasFDerivAt.comp p
    k.hasFDerivAt).smul_const (mono k i j)
  have hm := (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    HasFDerivAt.fun_sum (u := Finset.univ) fun j _ => hd i j).fderiv
  apply hm.trans
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  apply ContinuousLinearMap.ext
  intro V
  simp only [ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.comp_apply,
    sum_apply,smul_apply]
  let L := fderiv ℝ (fun x => b x i j) (k p)
  have he : L (k V) = ∑ a, k V a * L (basisVec4 a) := by
    simpa only [map_sum,map_smul,smul_eq_mul] using (congrArg L (sum_basis (k V))).symm
  change L (k V) • mono k i j = ∑ a, L (basisVec4 a) • (k V a • mono k i j)
  rw [he,Finset.sum_smul]
  exact Finset.sum_congr rfl fun _ _ => by rw [smul_smul,mul_comm]

lemma combine {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Fin 4 → Fin 4 → Fin 4 → Event → ℝ)
    (v : Fin 4 → Fin 4 → Fin 4 → F) (hf : ∀ i j a, MemLp (f i j a) 2 (volume.restrict A)) :
    MemLp (fun p => ∑ i, ∑ j, ∑ a, f i j a p • v i j a) 2 (volume.restrict A) := by
  have hm (i j a : Fin 4) : MemLp (fun p => f i j a p • v i j a) 2 (volume.restrict A) :=
    (ContinuousLinearMap.toSpanSingleton ℝ (v i j a)).comp_memLp' (hf i j a)
  exact memLp_finsetSum Finset.univ fun i _ => memLp_finsetSum Finset.univ fun j _ =>
    memLp_finsetSum Finset.univ fun a _ => hm i j a

lemma components_mem (hA : IsOpen A)
    (h : ∀ z ∈ k '' A, ∀ i j, ContDiffAt ℝ ∞ (fun x => b x i j) z)
    (hd : ∀ i j a, MemLp (entry b i j a) 2 (volume.restrict (k '' A))) :
    MemLp (fderiv ℝ (components k b)) 2 (volume.restrict A) := by
  have hm := combine (fun i j a => entry b i j a ∘ k)
    (fun i j a => (coeff k a).smulRight (mono k i j)) (fun i j a => transfer hA (hd i j a))
  apply hm.ae_eq
  rw [EventuallyEq,ae_restrict_iff' hA.measurableSet]
  filter_upwards with p hp
  exact (components_diff (k := k) (b := b) (h _ (mem_image_of_mem k hp))).symm

end Atlas

end TruthMines.Results.NullFaceAttachment
