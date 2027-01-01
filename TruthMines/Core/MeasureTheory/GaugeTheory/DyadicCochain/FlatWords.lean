/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.DyadicCochain.PhysicalHessian

/-!
# Literal flat linearization of the ordered periodic words

At the identity the first derivative is the signed sum of the link
tangents. Cyclicity of trace turns the second Wilson derivative into
the squared Hilbert--Schmidt length of that signed sum for
skew-adjoint tangents. The blocked penalty is likewise exactly the
square of the weighted first derivative.
-/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace TruthMines.Core.MeasureTheory.GaugeTheory.NonflatPath

open BalancedCell
open TruthMines.Core.LinearAlgebra

variable {J : Type*} [Fintype J] [DecidableEq J]

def tangentSum : List (Factor J)→Mat J
  | []=>0
  | .fixed _::l=>tangentSum l
  | .generator X::l=>X+tangentSum l

theorem tangentSum_append (l r : List (Factor J)) :
    tangentSum (l++r)=tangentSum l+tangentSum r := by
  induction l with
  | nil=>simp [tangentSum]
  | cons a l ih=>cases a <;> simp [tangentSum,ih,add_assoc]

theorem zeroJet_flat_first (l : List (Factor J)) :
    (zeroJet (flatPath l)).first=tangentSum l := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    cases a with
    | fixed u=>simp [flatPath,zeroJet,tangentSum,ih]
    | generator X=>simp [flatPath,zeroJet,tangentSum,zeroJet_flat_val,ih]

theorem zeroJet_flat_second_trace (l : List (Factor J)) :
    (zeroJet (flatPath l)).second.trace=(tangentSum l*tangentSum l).trace := by
  induction l with
  | nil=>simp [zeroJet,flatPath,tangentSum]
  | cons a l ih=>
    cases a with
    | fixed u=>simpa [flatPath,zeroJet,tangentSum] using ih
    | generator X=>
      simp only [flatPath,zeroJet,tangentSum,zeroJet_flat_val,zeroJet_flat_first,mul_one,
        Matrix.trace_add,Matrix.trace_smul,ih,add_mul,mul_add]
      rw [Matrix.trace_mul_comm (tangentSum l) X]
      rw [Complex.real_smul]
      norm_num
      ring

theorem meanFlat_first {I : Type*} [Fintype I] (w : I→ℝ) (l : I→List (Factor J)) :
    (meanZeroJet w (fun i=>flatPath (l i))).first=∑ i,w i • tangentSum (l i) := by
  simp only [meanZeroJet,zeroJet_flat_first]

variable (K : Fin 4→ℕ) [∀ i,NeZero (K i)]

def signedOccurrence {A : Type*} [AddGroup A] (f : FineLink K→A)
    (c : Site4D K) (p : Occurrence) : A :=
  if p.2.2 then f (physicalEdge K c p) else -f (physicalEdge K c p)

def signedWord {A : Type*} [AddGroup A] (f : FineLink K→A)
    (c : Site4D K) (l : List Occurrence) : A :=
  (l.map (signedOccurrence K f c)).sum

omit [∀ (i : Fin 4), NeZero (K i)] in
theorem tangentSum_wordFactors (U : FineLink K→unitary (Mat J))
    (X : FineLink K→Mat J) (c : Site4D K) (l : List Occurrence) :
    tangentSum (wordFactors K U X c l)=signedWord K X c l := by
  induction l with
  | nil=>rfl
  | cons p l ih=>
    change tangentSum (occurrenceFactors K U X c p++wordFactors K U X c l)=_
    rw [tangentSum_append,ih]
    cases h : p.2.2 <;> simp [occurrenceFactors,tangentSum,signedWord,signedOccurrence,h]

omit [Fintype J] [DecidableEq J] [∀ (i : Fin 4), NeZero (K i)] in
theorem signedWord_skew (X : FineLink K→Mat J)
    (hX : ∀ e,X e∈skewAdjoint (Mat J)) (c : Site4D K) (l : List Occurrence) :
    signedWord K X c l ∈ skewAdjoint (Mat J) := by
  induction l with
  | nil=>simp [signedWord]
  | cons p l ih=>
    change signedOccurrence K X c p+signedWord K X c l ∈ _
    apply add_mem _ ih
    unfold signedOccurrence
    split
    · exact hX _
    · exact neg_mem (hX _)

omit [∀ (i : Fin 4), NeZero (K i)] in
theorem flat_word_wilson (X : FineLink K→Mat J)
    (hX : ∀ e,X e∈skewAdjoint (Mat J)) (c : Site4D K) (l : List Occurrence) :
    wilsonPathHessian (wordFactors K (fun _=>1) X c l)=
      hsLength (signedWord K X c l)^2 := by
  rw [← flat_wordFactors K (fun _=>1) X c l,wilsonPathHessian,
    zeroJet_flat_second_trace,tangentSum_wordFactors,hsLength_sq,hsNormSq_eq_trace_re]
  have h := skewAdjoint.mem_iff.mp (signedWord_skew K X hX c l)
  change (signedWord K X c l)ᴴ=-(signedWord K X c l) at h
  rw [h,neg_mul,Matrix.trace_neg,Complex.neg_re]

omit [∀ (i : Fin 4), NeZero (K i)] in
theorem flat_word_blocking (X : FineLink K→Mat J) (c : Site4D K) (μ : Axis) :
    chordalPathHessian pathProbability
      (fun p : BlockPath=>wordFactors K (fun _=>1) X c (blockingWord p.1 p.2 μ)) 1 =
      32*hsLength (∑ p : BlockPath,pathProbability p •
        signedWord K X c (blockingWord p.1 p.2 μ))^2 := by
  let l := fun p : BlockPath=>wordFactors K (fun _=>1) X c (blockingWord p.1 p.2 μ)
  have hf : (fun p=>flatPath (l p))=l := by
    funext p
    exact flat_wordFactors K (fun _=>1) X c _
  have hv := meanFlat_val pathProbability l pathProbability_sum
  rw [hf] at hv
  unfold chordalPathHessian
  change 32*(hsLength (meanZeroJet pathProbability l).first^2+
    (((meanZeroJet pathProbability l).val-1)ᴴ*
      (meanZeroJet pathProbability l).second).trace.re)=_
  rw [hv,sub_self,Matrix.conjTranspose_zero,zero_mul,Matrix.trace_zero,Complex.zero_re,add_zero]
  have hh := meanFlat_first pathProbability l
  rw [hf] at hh
  rw [hh]
  have ee (p : BlockPath) : tangentSum (l p)=signedWord K X c (blockingWord p.1 p.2 μ) :=
    tangentSum_wordFactors K (fun _=>1) X c _
  simp_rw [ee]

def scalarWilsonForm (f : FineLink K→ℂ) : ℝ :=
  ∑ c : Site4D K,∑ r : PlaquetteRow,
    Complex.normSq (signedWord K f c (plaquetteRowWord r))

def scalarBlockingForm (f : FineLink K→ℂ) : ℝ :=
  ∑ c : Site4D K,∑ μ : Axis,
    32*Complex.normSq (∑ p : BlockPath,(pathProbability p:ℂ)*
      signedWord K f c (blockingWord p.1 p.2 μ))

def scalarFlatForm (f : FineLink K→ℂ) : ℝ :=
  scalarWilsonForm K f+scalarBlockingForm K f

omit [Fintype J] [DecidableEq J] [∀ (i : Fin 4), NeZero (K i)] in
theorem signedWord_entry (X : FineLink K→Mat J)
    (c : Site4D K) (l : List Occurrence) (i j : J) :
    signedWord K X c l i j=signedWord K (fun e=>X e i j) c l := by
  induction l with
  | nil=>rfl
  | cons p l ih=>
    change (signedOccurrence K X c p+signedWord K X c l) i j =
      signedOccurrence K (fun e=>X e i j) c p+signedWord K (fun e=>X e i j) c l
    simp only [Matrix.add_apply,ih,signedOccurrence]
    split <;> rfl

private theorem sum_swap4 {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (F : A→B→C→D→ℝ) :
    (∑ a,∑ b,∑ c,∑ d,F a b c d)=∑ c,∑ d,∑ a,∑ b,F a b c d := by
  calc
    _ = ∑ p : A×B,∑ q : C×D,F p.1 p.2 q.1 q.2 := by simp [Fintype.sum_prod_type]
    _ = ∑ q : C×D,∑ p : A×B,F p.1 p.2 q.1 q.2 := Finset.sum_comm
    _ = _ := by simp [Fintype.sum_prod_type]

theorem periodicFlatHessian_entries (X : FineLink K→Mat J)
    (hX : ∀ e,X e∈skewAdjoint (Mat J)) :
    periodicFlatHessian K X=∑ i : J,∑ j : J,scalarFlatForm K (fun e=>X e i j) := by
  have hW (c : Site4D K) (r : PlaquetteRow) :
      hsLength (signedWord K X c (plaquetteRowWord r))^2 =
        ∑ i : J,∑ j : J,Complex.normSq (signedWord K (fun e=>X e i j) c (plaquetteRowWord r)) := by
    rw [hsLength_sq,hsNormSq]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [Complex.normSq_eq_norm_sq,signedWord_entry K X]
  have hentry (c : Site4D K) (μ : Axis) (i j : J) :
      (∑ p : BlockPath,pathProbability p •
        signedWord K X c (blockingWord p.1 p.2 μ)) i j =
        ∑ p : BlockPath,(pathProbability p:ℂ)*
          signedWord K (fun e=>X e i j) c (blockingWord p.1 p.2 μ) := by
    rw [Matrix.sum_apply]
    apply Finset.sum_congr rfl
    intro p _
    rw [Matrix.smul_apply,signedWord_entry K X,Complex.real_smul]
  have hB (c : Site4D K) (μ : Axis) :
      hsLength (∑ p : BlockPath,pathProbability p •
        signedWord K X c (blockingWord p.1 p.2 μ))^2 =
        ∑ i : J,∑ j : J,Complex.normSq (∑ p : BlockPath,(pathProbability p:ℂ)*
          signedWord K (fun e=>X e i j) c (blockingWord p.1 p.2 μ)) := by
    rw [hsLength_sq,hsNormSq]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hentry,Complex.normSq_eq_norm_sq]
  unfold periodicFlatHessian periodicHessian periodicWilsonHessian periodicBlockingHessian
  simp_rw [flat_word_wilson K X hX,flat_word_blocking K X,hW,hB,Finset.mul_sum]
  unfold scalarFlatForm scalarWilsonForm scalarBlockingForm
  simp_rw [Finset.sum_add_distrib]
  rw [sum_swap4 (fun c r i j=>Complex.normSq (signedWord K (fun e=>X e i j) c (plaquetteRowWord r))),
    sum_swap4 (fun c μ i j=>32*Complex.normSq (∑ p : BlockPath,(pathProbability p:ℂ)*
      signedWord K (fun e=>X e i j) c (blockingWord p.1 p.2 μ)))]

end TruthMines.Core.MeasureTheory.GaugeTheory.NonflatPath
