/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten.HaarMarginalMoments

/-! # Alternating words and limits of their trace moments

Every centered cyclic word of positive even length has the exact
matrix trace representation and converges to zero, both in expected
trace and almost surely.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped BigOperators Matrix Topology ENNReal Matrix.Norms.Frobenius
open Matrix Finset Equiv MeasureTheory Filter Set
namespace TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten
open TraceContraction

variable {Ω : Type*} [MeasurableSpace Ω]
variable {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {U : ∀ n : ℕ, Ω→UN (n+1)}

/-- A deterministic limit of expected trace and of the trace along almost
every realization of the Haar sequence. -/
def HaarMomentLimit (μ : Measure Ω) (U : ∀ n : ℕ, Ω→UN (n+1))
    (F : ∀ n : ℕ, UN (n+1)→ℂ) (l : ℂ) : Prop :=
  Tendsto (fun n : ℕ => ∫ g : UN (n+1), F n g ∂unHaar (n+1)) atTop (𝓝 l) ∧
  ∀ᵐ ω ∂μ, Tendsto (fun n => F n (U n ω)) atTop (𝓝 l)

theorem HaarMomentLimit.const (a : ℕ→ℂ) (l : ℂ) (h : Tendsto a atTop (𝓝 l)) :
    HaarMomentLimit μ U (fun n _ => a n) l := by
  constructor
  · simpa only [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] using h
  · exact ae_of_all _ fun _ => h

theorem HaarMomentLimit.add {F G : ∀ n : ℕ, UN (n+1)→ℂ} {l m : ℂ}
    (hF : HaarMomentLimit μ U F l) (hG : HaarMomentLimit μ U G m)
    (hf : ∀ n, Continuous (F n)) (hg : ∀ n, Continuous (G n)) :
    HaarMomentLimit μ U (fun n g => F n g+G n g) (l+m) := by
  constructor
  · have he (n : ℕ) : (∫ g, F n g+G n g ∂unHaar (n+1))=
        (∫ g, F n g ∂unHaar (n+1))+(∫ g, G n g ∂unHaar (n+1)) :=
      integral_add ((hf n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        ((hg n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    simp_rw [he]
    exact hF.1.add hG.1
  · filter_upwards [hF.2,hG.2] with ω hω iω
    exact hω.add iω

theorem HaarMomentLimit.scale {F : ∀ n : ℕ, UN (n+1)→ℂ} {a : ℕ→ℂ} {l c : ℂ}
    (hF : HaarMomentLimit μ U F l) (ha : Tendsto a atTop (𝓝 c)) :
    HaarMomentLimit μ U (fun n g => a n*F n g) (c*l) := by
  constructor
  · simp_rw [integral_const_mul]
    exact ha.mul hF.1
  · filter_upwards [hF.2] with ω hω
    exact ha.mul hω

theorem HaarMomentLimit.sub {F G : ∀ n : ℕ, UN (n+1)→ℂ} {l m : ℂ}
    (hF : HaarMomentLimit μ U F l) (hG : HaarMomentLimit μ U G m)
    (hf : ∀ n, Continuous (F n)) (hg : ∀ n, Continuous (G n)) :
    HaarMomentLimit μ U (fun n g => F n g-G n g) (l-m) := by
  constructor
  · have he (n : ℕ) : (∫ g, F n g-G n g ∂unHaar (n+1))=
        (∫ g, F n g ∂unHaar (n+1))-(∫ g, G n g ∂unHaar (n+1)) :=
      integral_sub ((hf n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        ((hg n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    simp_rw [he]
    exact hF.1.sub hG.1
  · filter_upwards [hF.2,hG.2] with ω hω iω
    exact hω.sub iω

theorem continuous_list_sum {α : Type*} {n : ℕ} (w : List α) (F : α→UN (n+1)→ℂ)
    (hF : ∀ a∈w, Continuous (F a)) :
    Continuous (fun g => (w.map fun a => F a g).sum) := by
  induction w with
  | nil => exact continuous_const
  | cons a w ih =>
    have h := hF a (List.mem_cons_self)
    have hw := ih (fun b hb => hF b (List.mem_cons_of_mem _ hb))
    exact h.add hw

theorem exists_haarMomentLimit_list_sum {α : Type*}
    (w : List α) (F : α→∀ n : ℕ, UN (n+1)→ℂ)
    (hC : ∀ a∈w, ∀ n, Continuous (F a n))
    (hL : ∀ a∈w, ∃ l, HaarMomentLimit μ U (F a) l) :
    ∃ l, HaarMomentLimit μ U (fun n g => (w.map fun a => F a n g).sum) l := by
  induction w with
  | nil => exact ⟨0,HaarMomentLimit.const (fun _ => 0) 0 tendsto_const_nhds⟩
  | cons a w ih =>
    obtain ⟨l,hl⟩ := hL a (List.mem_cons_self)
    obtain ⟨m,hm⟩ := ih (fun b hb => hC b (List.mem_cons_of_mem _ hb))
      (fun b hb => hL b (List.mem_cons_of_mem _ hb))
    exact ⟨l+m,hl.add hm (hC a (List.mem_cons_self))
      (fun n => continuous_list_sum w (fun b => F b n)
        (fun b hb => hC b (List.mem_cons_of_mem _ hb) n))⟩

variable {S T : StarSubalgebra ℂ MatrixSequence}

/-- The ordinary alternating pair of blocks. All block elements are
deterministic sequences in their own marginal star-subalgebras. -/
def evaluatePair (p : S×T) (n : ℕ) (g : UN (n+1)) : RankMatrix n :=
  p.1.val n*g.val*p.2.val n*g.valᴴ

def evaluateCenteredPair (p : S×T) (n : ℕ) (g : UN (n+1)) : RankMatrix n :=
  centerMatrix (p.1.val n)*g.val*centerMatrix (p.2.val n)*g.valᴴ

def pairWordMatrix (w : List (S×T)) (n : ℕ) (g : UN (n+1)) : RankMatrix n :=
  (w.map fun p => evaluatePair p n g).prod

def pairWordMoment (w : List (S×T)) (n : ℕ) (g : UN (n+1)) : ℂ :=
  matrixMean (pairWordMatrix w n g)

def centeredWordMoment (w : List (S×T)) (n : ℕ) (g : UN (n+1)) : ℂ :=
  matrixMean (w.map fun p => evaluateCenteredPair p n g).prod

theorem continuous_conjBlock_adjoint (n : ℕ) :
    Continuous (fun g : UN (n+1) => g.valᴴ) := by
  apply continuous_matrix
  intro i j
  exact continuous_star.comp ((continuous_apply i).comp ((continuous_apply j).comp continuous_subtype_val))

theorem continuous_evaluatePair (p : S×T) (n : ℕ) :
    Continuous (evaluatePair p n) :=
  ((continuous_const.mul continuous_subtype_val).mul continuous_const).mul
    (continuous_conjBlock_adjoint n)

theorem continuous_evaluateCenteredPair (p : S×T) (n : ℕ) :
    Continuous (evaluateCenteredPair p n) :=
  ((continuous_const.mul continuous_subtype_val).mul continuous_const).mul
    (continuous_conjBlock_adjoint n)

theorem continuous_matrixMean (n : ℕ) :
    Continuous (matrixMean (n:=n)) := by
  unfold matrixMean Matrix.trace
  exact continuous_const.mul (continuous_finsetSum _ (fun i _ =>
    (continuous_apply i).comp (continuous_apply i)))

theorem continuous_pairWordMatrix (w : List (S×T)) (n : ℕ) :
    Continuous (pairWordMatrix w n) := by
  induction w with
  | nil => exact continuous_const
  | cons p w ih => exact (continuous_evaluatePair p n).mul ih

theorem continuous_pairWordMoment (w : List (S×T)) (n : ℕ) :
    Continuous (pairWordMoment w n) :=
  (continuous_matrixMean n).comp (continuous_pairWordMatrix w n)

theorem continuous_centeredWordMoment (w : List (S×T)) (n : ℕ) :
    Continuous (centeredWordMoment w n) := by
  apply (continuous_matrixMean n).comp
  induction w with
  | nil => exact continuous_const
  | cons p w ih => exact (continuous_evaluateCenteredPair p n).mul ih

/-- A nonempty centered pair word is a genuine cyclic trace of its ordinary
ordered product, not an auxiliary trace approximation. -/
theorem centeredWordMoment_contraction (w : List (S×T)) (hw : w≠[]) (n : ℕ) (g : UN (n+1)) :
    centeredWordMoment w n g =
      normalizedMixedTrace (fun t : Fin w.length => centerMatrix ((w.get t).1.val n))
        (fun t : Fin w.length => centerMatrix ((w.get t).2.val n)) g.val (finRotate w.length) := by
  have hlen : 0<w.length := List.length_pos_iff.mpr hw
  have hh {k : ℕ} (hk : 0<k) (M : Fin k→RankMatrix n) :
      permTrace M (finRotate k)=(List.ofFn M).prod.trace := by
    cases k with
    | zero => omega
    | succ k => exact permTrace_finRotate k M
  unfold normalizedMixedTrace mixedPermTrace centeredWordMoment matrixMean
  rw [hh hlen]
  have he : (List.ofFn (fun t : Fin w.length => evaluateCenteredPair (w.get t) n g)) =
      w.map (fun p => evaluateCenteredPair p n g) := by
    change List.ofFn ((fun p => evaluateCenteredPair p n g) ∘ w.get)=_
    rw [← List.map_ofFn,List.ofFn_get]
  change _=(((n+1:ℕ):ℂ))⁻¹*(List.ofFn (fun t : Fin w.length => evaluateCenteredPair (w.get t) n g)).prod.trace
  rw [he]

theorem centeredWordMoment_limit (hU : HaarMarginals μ U) (hS : HasMarginalMoments S)
    (hT : HasMarginalMoments T) (w : List (S×T)) (hw : w≠[]) :
    HaarMomentLimit μ U (centeredWordMoment w) 0 := by
  let A (t : Fin w.length) := (w.get t).1
  let B (t : Fin w.length) := (w.get t).2
  obtain ⟨C,hC,h⟩ := eventually_centerMatrix_family_bound hS hT A B
  have hh := centered_normalizedMixedTrace_converges μ U hU w.length
    (fun n t => centerMatrix ((A t).val n)) (fun n t => centerMatrix ((B t).val n))
    (finRotate w.length) (fun _ _ => centerMatrix_trace _) (fun _ _ => centerMatrix_trace _) C hC h
  unfold HaarMomentLimit
  simp_rw [centeredWordMoment_contraction w hw]
  exact hh

end TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten
