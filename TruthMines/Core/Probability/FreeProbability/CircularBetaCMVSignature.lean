/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.FiniteCMVBijection
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! # Borel recovery of the finite CMV parameters

The full analytic endpoint moment sequence is a continuous injective
coding of the actual admissible finite complex Verblunsky parameter
space. The Lusin–Souslin inverse gives a measurable parameter recovery
map independently of any choices of spectral eigenbases.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open Matrix Complex Real Set MeasureTheory
open scoped Matrix
namespace TruthMines.Core.Probability.GaussianSpectral.FiniteOPUC

/-- The actual analytic matrix endpoint moments, with the usual first
coordinate distinguished. -/
def endpointMoments {n : ℕ} (U : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) : ℕ→ℂ :=
  fun k=>(U^k) 0 0

@[fun_prop] theorem continuous_endpointMoments (n : ℕ) :
    Continuous (endpointMoments (n:=n)) := by
  unfold endpointMoments
  apply continuous_pi
  intro k
  fun_prop

@[fun_prop] theorem continuous_cmvBlock (n parity : ℕ) :
    Continuous (fun α : Fin n→ℂ=>cmvBlock α parity) := by
  apply continuous_matrix
  intro i j
  unfold cmvBlock
  split_ifs <;> (try unfold cmvRho) <;> fun_prop

@[fun_prop] theorem continuous_cmvMatrix (n : ℕ) :
    Continuous (cmvMatrix (n:=n)) := by
  unfold cmvMatrix
  exact (continuous_cmvBlock n 0).matrix_mul (continuous_cmvBlock n 1)

/-- The standard Borel coefficient space with all interior parameters
in the disk and terminal circle parameter. -/
abbrev CMVParameterSpace (n : ℕ) := {α : Fin (n+1)→ℂ // AdmissibleCMV α}

theorem measurableSet_admissibleCMV (n : ℕ) :
    MeasurableSet {α : Fin (n+1)→ℂ | AdmissibleCMV α} := by
  let S (i : Fin (n+1)) : Set (Fin (n+1)→ℂ) :=
    if i.val+1<n+1 then {α | Complex.normSq (α i)<1} else {α | Complex.normSq (α i)=1}
  have hS (i : Fin (n+1)) : MeasurableSet (S i) := by
    unfold S
    split_ifs
    · exact (isOpen_lt (by fun_prop : Continuous fun α : Fin (n+1)→ℂ=>Complex.normSq (α i)) continuous_const).measurableSet
    · exact (isClosed_eq (by fun_prop : Continuous fun α : Fin (n+1)→ℂ=>Complex.normSq (α i)) continuous_const).measurableSet
  have he : {α : Fin (n+1)→ℂ | AdmissibleCMV α}=⋂ i,S i := by
    ext α
    simp only [Set.mem_setOf_eq,Set.mem_iInter]
    constructor
    · intro h i
      unfold S
      split_ifs with hi
      · exact h.interior i hi
      · exact h.terminal i (by omega)
    · intro h
      constructor
      · intro i hi
        have hv:=h i
        unfold S at hv
        rw [if_pos hi] at hv
        exact hv
      · intro i hi
        have hv:=h i
        unfold S at hv
        rw [if_neg (show ¬(i.val+1<n+1) by omega)] at hv
        exact hv
  rw [he]
  exact MeasurableSet.iInter hS

instance cmvParameterSpace_nonempty (n : ℕ) : Nonempty (CMVParameterSpace n) := by
  let a : Fin (n+1)→ℂ := fun i=>if i=Fin.last n then 1 else 0
  refine ⟨a,?_,?_⟩
  · intro i hi
    have hne : i≠Fin.last n := by intro h;subst i;exact (Nat.lt_irrefl _) hi
    simp [a,hne]
  · intro i hi
    have he : i=Fin.last n := Fin.ext (by change i.val=n;omega)
    simp [a,he]

/-- The full moment sequence is injective on the admissible domain. -/
theorem endpointMoments_cmv_injOn (n : ℕ) :
    Set.InjOn (fun α : Fin (n+1)→ℂ=>endpointMoments (cmvMatrix α))
      {α | AdmissibleCMV α} := by
  intro a ha b hb h
  obtain ⟨d,_,_,_,hd⟩ := finite_verblunsky_inverse a ha
  obtain ⟨e,_,_,_,he⟩ := finite_verblunsky_inverse b hb
  have hm (k : ℕ) : (∑ i,(d.w i:ℂ)*d.z i^k)=∑ i,(e.w i:ℂ)*e.z i^k := by
    rw [← cmv_endpoint_moment d,← cmv_endpoint_moment e,hd,he]
    exact congrFun h k
  rw [← hd,← he]
  exact verblunsky_eq_of_atomicMeasure_eq d e (atomicMeasure_eq_of_moments_eq d e hm)

def parameterSignature {n : ℕ} (α : CMVParameterSpace n) : ℕ→ℂ :=
  endpointMoments (cmvMatrix α.val)

theorem parameterSignature_embedding (n : ℕ) :
    MeasurableEmbedding (parameterSignature (n:=n)) :=
  ContinuousOn.measurableEmbedding (measurableSet_admissibleCMV n)
    (((continuous_endpointMoments n).comp (continuous_cmvMatrix (n+1))).continuousOn)
    (endpointMoments_cmv_injOn n)

/-- Canonical Borel inverse on the actual admissible moment image;
off the image it takes a fixed admissible value. -/
def recoverParameters {n : ℕ} (s : ℕ→ℂ) : CMVParameterSpace n :=
  (parameterSignature_embedding n).invFun s

@[fun_prop] theorem measurable_recoverParameters (n : ℕ) :
    Measurable (recoverParameters (n:=n)) :=
  (parameterSignature_embedding n).measurable_invFun

theorem recoverParameters_signature {n : ℕ} (α : CMVParameterSpace n) :
    recoverParameters (parameterSignature α)=α :=
  (parameterSignature_embedding n).leftInverse_invFun α

theorem recoverParameters_atomic {n : ℕ} (d : CircleData (n+1)) :
    (recoverParameters (n:=n) (fun k=>∑ i,(d.w i:ℂ)*d.z i^k)).val=verblunsky d := by
  let a : CMVParameterSpace n := ⟨verblunsky d,verblunsky_admissible d⟩
  have h : parameterSignature a=(fun k=>∑ i,(d.w i:ℂ)*d.z i^k) := by
    funext k
    exact cmv_endpoint_moment d k
  rw [← h,recoverParameters_signature]

end TruthMines.Core.Probability.GaussianSpectral.FiniteOPUC
