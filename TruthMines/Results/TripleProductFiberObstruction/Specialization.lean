/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductFiberObstruction.ClosedOrbit
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# From the Plancherel comparison to singular parameter values

The approximants are arbitrary and need not have the symmetry of the limit.
For each compact test separately use an almost everywhere convergent
subsequence and uniqueness of the scalar limit. Continuity of the resulting
coefficient then forces the identity on the whole ordered parameter space.
-/

noncomputable section

namespace TruthMines.Results.TripleProductFiberObstruction

open MeasureTheory Filter
open scoped Topology

variable {Y : Type} [MeasurableSpace Y] {μ : Measure Label} {ν : Measure Y}

private lemma observe_ae {v : Sections μ ν} {h : C(Label, ℂ)} (ho : Observation v h) :
    ∃ test : Side → Multiplicity ν →L[ℂ] ℂ, ∀ᵐ p ∂μ, h p = test p.2 (v p) := by
  obtain ⟨u,test,hu,he⟩ := ho
  obtain ⟨l,hl,hv⟩ := (tendstoInMeasure_of_tendsto_Lp hu).exists_seq_tendsto_ae
  refine ⟨test, ?_⟩
  filter_upwards [he,hv] with p hp hvp
  exact tendsto_nhds_unique (hp.comp hl.tendsto_atTop)
    (((test p.2).continuous.tendsto _).comp hvp)

private lemma rotate_continuous (a : Circle) : Continuous (rotate a) :=
  (continuous_const.mul continuous_fst).prodMk continuous_snd

private lemma coefficient_rotate (hμ : ae μ = ae reference) {v : Sections μ ν}
    (hv : Stable v) {h : C(Label, ℂ)} (ho : Observation v h) (a : Circle) :
    h ∘ rotate a = h := by
  have : Measure.IsHaarMeasure reference := by
    unfold reference
    infer_instance
  apply Measure.eq_of_ae_eq (μ := reference) _ (h.continuous.comp (rotate_continuous a)) h.continuous
  rw [← hμ]
  obtain ⟨test, he⟩ := observe_ae ho
  filter_upwards [he,ae_rotate hμ a he,hv a] with p hp ha hu
  rw [Function.comp_apply, ha, hp, hu]
  rfl

public theorem coefficient_eq (hμ : ae μ = ae reference) {v : Sections μ ν}
    (hv : Stable v) {h : C(Label, ℂ)} (ho : Observation v h) (x y : Circle) (s : Side) :
    h (y,s) = h (x,s) := by
  have hc := congrFun (coefficient_rotate hμ hv ho (y/x)) (x,s)
  simpa [rotate] using hc

public theorem information_eq (D : InducingData) (x y : Circle) (s : Side) :
    info D (y,s) = info D (x,s) := by
  simpa [rotate] using info_rotate D (y/x) (x,s)

public lemma null_of_finite_fibers {μ : Measure Label} (hμ : ae μ = ae reference)
    {S : Set Label} (hf : ∀ s : Side, {y | (y,s) ∈ S}.Finite)
    (A : Set Label) (hA : MeasurableSet A) (hAS : A ⊆ S) : μ A = 0 := by
  let : Nontrivial Circle := ⟨1, -1, fun h => by
    have := congrArg (fun x : Circle => (x : ℂ)) h
    norm_num at this⟩
  apply Measure.ae_le_iff_absolutelyContinuous.mp hμ.le
  unfold reference
  rw [Measure.prod_apply_symm hA]
  have h0 (s : Side) : Measure.haar ((fun x => (x,s)) ⁻¹' A) = 0 :=
    measure_mono_null (fun _ hy => hAS hy) ((hf s).measure_zero _)
  simp [h0]

end TruthMines.Results.TripleProductFiberObstruction
