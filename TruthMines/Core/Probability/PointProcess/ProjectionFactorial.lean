/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.PointProcess.ProjectionLaw
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Logic.Equiv.Fintype

/-! # Label invariance and literal factorial moment measures

An unordered finite point configuration has a factorial measure obtained
by summing the coordinate measures over all injective selections of
labels. This identifies the determinant marginal with the actual sum of
distinct-coordinate measures, including the empty order and orders
beyond the rank.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory Complex
open scoped BigOperators ENNReal
namespace TruthMines.Core.Probability.ProjectionKernel
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {r m k : ℕ}

theorem law_relabel [SigmaFinite μ] (f : Fin r→X→ℂ) (hf : ∀ i,Measurable (f i))
    (σ : Equiv.Perm (Fin r)) :
    MeasurePreserving (fun z : Fin r→X=> z∘σ) (law μ f) (law μ f) := by
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin r=>X) σ.symm
  have he : (fun z : Fin r→X=>z∘σ)=e := by
    funext z i
    change z (σ i)=e z i
    symm
    simpa only [Equiv.symm_apply_apply] using
      (MeasurableEquiv.piCongrLeft_apply_apply (β:=fun _=>X) σ.symm z (σ i))
  have hp : MeasurePreserving e (Measure.pi (fun _ : Fin r=>μ)) (Measure.pi (fun _ : Fin r=>μ)) :=
    measurePreserving_piCongrLeft (fun _ : Fin r=>μ) σ.symm
  let d : (Fin r→X)→ℝ≥0∞ := fun z=>ENNReal.ofReal ((correlationDeterminant (featureKernel f) z).re/r.factorial)
  have hd : Measurable d := ENNReal.measurable_ofReal.comp ((Complex.measurable_re.comp (measurable_featureDet f hf)).div_const _)
  have hD (z : Fin r→X) : d (e z)=d z := by
    unfold d
    rw [← he]
    congr 1
    rw [correlationDeterminant_reindex σ]
  rw [he]
  refine ⟨e.measurable,Measure.ext (fun s hs=>?_)⟩
  rw [Measure.map_apply e.measurable hs,law,withDensity_apply _ (e.measurable hs),withDensity_apply _ hs]
  have hL := hp.setLIntegral_comp_preimage hs hd
  simpa only [d,hD] using hL

/-- Expected sum of all ordered distinct-coordinate counting measures.
Each embedding of k labels into r selects one coordinate tuple. -/
def factorialMeasure (P : Measure (Fin r→X)) (k : ℕ) : Measure (Fin k→X) :=
  ∑ e : Fin k ↪ Fin r,Measure.map (fun z : Fin r→X=>z∘e) P

theorem factorialMeasure_zero_of_rank_lt (P : Measure (Fin r→X)) (h : r<k) :
    factorialMeasure P k=0 := by
  haveI : IsEmpty (Fin k ↪ Fin r) := ⟨fun e=>by
    have hle := Fintype.card_le_of_injective e e.injective
    simp only [Fintype.card_fin] at hle
    omega⟩
  simp [factorialMeasure]

theorem law_factorialMeasure [SigmaFinite μ] (f : Fin (m+k)→X→ℂ) (hf : ∀ i,Measurable (f i)) :
    factorialMeasure (law μ f) k=
      ((m+k).descFactorial k:ℝ≥0∞) • Measure.map
        (fun z : Fin (m+k)→X=>z∘Fin.natAdd m) (law μ f) := by
  have ht : Measurable (fun z : Fin (m+k)→X=>z∘Fin.natAdd m) :=
    Measurable.of_eval (fun i=>measurable_pi_apply (Fin.natAdd m i))
  have he (e : Fin k ↪ Fin (m+k)) :
      Measure.map (fun z : Fin (m+k)→X=>z∘e) (law μ f)=
        Measure.map (fun z : Fin (m+k)→X=>z∘Fin.natAdd m) (law μ f) := by
    obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair (Fin.natAdd m) e (Fin.natAdd_injective k m) e.injective
    have hcomp : (fun z : Fin (m+k)→X=>z∘e)=(fun z=>z∘Fin.natAdd m)∘(fun z=>z∘σ) := by
      funext z i
      exact congrArg z (hσ i).symm
    rw [hcomp,← Measure.map_map ht (law_relabel (μ:=μ) f hf σ).measurable,(law_relabel (μ:=μ) f hf σ).map_eq]
  simp_rw [factorialMeasure,he]
  rw [sum_const,card_univ,Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fin,Nat.cast_smul_eq_nsmul]

end TruthMines.Core.Probability.ProjectionKernel
