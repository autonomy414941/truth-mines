/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten.HaarWordReduction

/-! # Almost-sure asymptotic freeness of deterministic Haar rotations

For deterministic marginal star-algebras with limiting normalized trace
moments, rotation of the second family by a Haar unitary has the classical
joint free limit. No uniform operator-norm bound or independence between
ranks is assumed. This is the deterministic Haar rotation theorem of
Mingo–Speicher, *Free Probability and Random Matrices* (2017), Ch. 4,
Theorem 9. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped BigOperators Matrix Topology
open Matrix Finset Equiv MeasureTheory Filter
namespace TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {U : ∀ n : ℕ, Ω→UN (n+1)}
variable {S T : StarSubalgebra ℂ MatrixSequence}

private theorem singleton_unit_limit (hS : HasMarginalMoments S) (hT : HasMarginalMoments T)
    (p : S×T) (hp : p.1=1 ∨ p.2=1) :
    ∃ l, HaarMomentLimit μ U (pairWordMoment [p]) l := by
  rcases hp with h|h
  · obtain ⟨l,hl⟩ := hT p.2
    have he : pairWordMoment [p]=(fun n _ => matrixMean (p.2.val n)) := by
      funext n g
      have hp' : p=(1,p.2) := Prod.ext h rfl
      rw [hp',pairWordMoment_singleRight]
    rw [he]
    exact ⟨l,HaarMomentLimit.const _ l hl⟩
  · obtain ⟨l,hl⟩ := hS p.1
    have he : pairWordMoment [p]=(fun n _ => matrixMean (p.1.val n)) := by
      funext n g
      have hp' : p=(p.1,1) := Prod.ext rfl h
      rw [hp',pairWordMoment_singleLeft]
    rw [he]
    exact ⟨l,HaarMomentLimit.const _ l hl⟩

private theorem unit_word_limit (hS : HasMarginalMoments S) (hT : HasMarginalMoments T)
    (w : List (S×T)) (hw : ContainsUnitPair w)
    (ih : ∀ v : List (S×T), v.length<w.length →
      ∃ l, HaarMomentLimit μ U (pairWordMoment v) l) :
    ∃ l, HaarMomentLimit μ U (pairWordMoment w) l := by
  by_cases h : 1<w.length
  · obtain ⟨v,hv,he⟩ := reduce_unit_word w hw h
    have e : pairWordMoment w=pairWordMoment v := funext fun n => funext fun g => he n g
    rw [e]
    exact ih v hv
  · cases w with
    | nil => simp [ContainsUnitPair] at hw
    | cons p w =>
      have hle : (p::w).length ≤ 1 := Nat.le_of_not_gt h
      rw [List.length_cons] at hle
      have hn : w=[] := List.length_eq_zero_iff.mp (by omega)
      subst w
      obtain ⟨q,hq,hunit⟩ := hw
      have e : q=p := List.mem_singleton.mp hq
      subst q
      exact singleton_unit_limit hS hT p hunit

private def weightedMoment (r : ExpansionTerm S T) (n : ℕ) (g : UN (n+1)) : ℂ :=
  dropWeight r.2 n * pairWordMoment r.1 n g

private theorem continuous_weightedMoment (r : ExpansionTerm S T) (n : ℕ) :
    Continuous (weightedMoment r n) :=
  continuous_const.mul (continuous_pairWordMoment r.1 n)

/-- Joint trace moments exist, both in expectation and almost surely, for
every ordered word in the two separately convergent marginal algebras. -/
theorem pairWordMoment_limit (hU : HaarMarginals μ U) (hS : HasMarginalMoments S)
    (hT : HasMarginalMoments T) (w : List (S×T)) :
    ∃ l, HaarMomentLimit μ U (pairWordMoment w) l := by
  suffices H : ∀ k : ℕ, ∀ w : List (S×T), w.length=k →
      ∃ l, HaarMomentLimit μ U (pairWordMoment w) l from H w.length w rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro w hlen
    by_cases hw : w=[]
    · subst w
      have he : pairWordMoment (S:=S) (T:=T) []=(fun _ _ => 1) := by
        funext n g
        exact pairWordMoment_empty n g
      rw [he]
      exact ⟨1,HaarMomentLimit.const _ 1 tendsto_const_nhds⟩
    · have hc := centeredWordMoment_limit hU hS hT w hw
      have hp (r : ExpansionTerm S T) (hr : r∈properTerms w) :
          ∃ l, HaarMomentLimit μ U (weightedMoment r) l := by
        have hrl := properTerms_length w r hr
        obtain ⟨l,hl⟩ := unit_word_limit hS hT r.1 (properTerms_containsUnit w r hr)
          (fun v hv => ih v.length (by omega) v rfl)
        obtain ⟨a,ha⟩ := dropWeight_limit hS hT r.2
        exact ⟨a*l,hl.scale ha⟩
      obtain ⟨z,hz⟩ := exists_haarMomentLimit_list_sum (properTerms w) weightedMoment
        (fun r _ => continuous_weightedMoment r) hp
      have hh := hc.sub hz (continuous_centeredWordMoment w)
        (fun n => continuous_list_sum (f := fun r => weightedMoment r n) (properTerms w)
          (fun r _ => continuous_weightedMoment r n))
      have he : pairWordMoment w=(fun n g => centeredWordMoment w n g -
          ((properTerms w).map fun r => weightedMoment r n g).sum) := by
        funext n g
        rw [centeredWordMoment_expand]
        unfold weightedMoment
        abel
      rw [he]
      exact ⟨0-z,hh⟩

/-- The unrotated left and right marginal means are unchanged by Haar
rotation (also pointwise, before taking the limit). -/
theorem marginalWordMoment_limits (hS : HasMarginalMoments S) (hT : HasMarginalMoments T)
    (a : S) (b : T) :
    (∃ l, Tendsto (fun n => matrixMean (a.val n)) atTop (𝓝 l) ∧
      HaarMomentLimit μ U (pairWordMoment (T:=T) [(a,1)]) l) ∧
    (∃ l, Tendsto (fun n => matrixMean (b.val n)) atTop (𝓝 l) ∧
      HaarMomentLimit μ U (pairWordMoment (S:=S) [(1,b)]) l) := by
  obtain ⟨l,hl⟩ := hS a
  obtain ⟨m,hm⟩ := hT b
  constructor
  · refine ⟨l,hl,?_⟩
    have e : pairWordMoment (T:=T) [(a,1)]=(fun n _ => matrixMean (a.val n)) :=
      funext fun n => funext fun g => pairWordMoment_singleLeft a n g
    rw [e]
    exact HaarMomentLimit.const _ l hl
  · refine ⟨m,hm,?_⟩
    have e : pairWordMoment (S:=S) [(1,b)]=(fun n _ => matrixMean (b.val n)) :=
      funext fun n => funext fun g => pairWordMoment_singleRight b n g
    rw [e]
    exact HaarMomentLimit.const _ m hm

/-- Actual matrix for a block from either of the two algebras. -/
def mixedBlock (x : S⊕T) (n : ℕ) (g : UN (n+1)) : RankMatrix n :=
  Sum.elim (fun a : S => a.val n) (fun b : T => g.val*b.val n*g.valᴴ) x

def blockPair (x : S⊕T) : S×T :=
  Sum.elim (fun a => (a,1)) (fun b => (1,b)) x

def mixedWordMoment (w : List (S⊕T)) (n : ℕ) (g : UN (n+1)) : ℂ :=
  matrixMean (w.map fun x => mixedBlock x n g).prod

theorem mixedWordMoment_eq_pair (w : List (S⊕T)) (n : ℕ) (g : UN (n+1)) :
    mixedWordMoment w n g=pairWordMoment (w.map blockPair) n g := by
  unfold mixedWordMoment pairWordMoment pairWordMatrix
  rw [List.map_map]
  congr 2
  apply List.map_congr_left
  intro x _
  cases x with
  | inl a => exact (evaluatePair_unit_right a n g).symm
  | inr b => exact (evaluatePair_unit_left b n g).symm

theorem mixedWordMoment_limit (hU : HaarMarginals μ U) (hS : HasMarginalMoments S)
    (hT : HasMarginalMoments T) (w : List (S⊕T)) :
    ∃ l, HaarMomentLimit μ U (mixedWordMoment w) l := by
  have e : mixedWordMoment w=pairWordMoment (w.map blockPair) :=
    funext fun n => funext fun g => mixedWordMoment_eq_pair w n g
  rw [e]
  exact pairWordMoment_limit hU hS hT _

private def originalBlocks (w : List (S×T)) : List (S⊕T) :=
  w.flatMap fun p => [Sum.inl p.1,Sum.inr p.2]

private theorem droppedChoices_nonempty (p : S×T) (c : (S×T)×List (S⊕T))
    (hc : c∈droppedChoices p) : c.2≠[] := by
  simp only [droppedChoices,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with h|h|h <;> rw [h] <;> simp

private theorem properTerms_drops_nonempty (w : List (S×T)) (r : ExpansionTerm S T)
    (hr : r∈properTerms w) : r.2≠[] := by
  induction w generalizing r with
  | nil => simp [properTerms] at hr
  | cons p w ih =>
    rw [properTerms,List.mem_append] at hr
    rcases hr with hr|hr
    · obtain ⟨r',hr',he⟩ := List.mem_map.mp hr
      rw [← he]
      exact ih r' hr'
    · obtain ⟨c,hc,hr'⟩ := List.mem_flatMap.mp hr
      obtain ⟨r',_,he⟩ := List.mem_map.mp hr'
      rw [← he,prependTerm]
      intro hh
      apply droppedChoices_nonempty p c hc
      have hh' := congrArg List.length hh
      rw [List.length_append,List.length_nil] at hh'
      exact List.length_eq_zero_iff.mp (by omega)

private theorem choices_drops_mem (p : S×T) (c : (S×T)×List (S⊕T))
    (hc : c∈(p,[])::droppedChoices p) (x : S⊕T) (hx : x∈c.2) :
    x∈[Sum.inl p.1,Sum.inr p.2] := by
  simp only [droppedChoices,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with h|h|h|h <;> rw [h] at hx <;> simp_all

private theorem centeredTerms_drops_mem (w : List (S×T)) (r : ExpansionTerm S T)
    (hr : r∈centeredTerms w) (x : S⊕T) (hx : x∈r.2) : x∈originalBlocks w := by
  induction w generalizing r with
  | nil =>
    simp only [centeredTerms,List.mem_singleton] at hr
    rw [hr] at hx
    simp at hx
  | cons p w ih =>
    rw [centeredTerms,List.mem_flatMap] at hr
    obtain ⟨c,hc,hr'⟩ := hr
    obtain ⟨r',hr',he⟩ := List.mem_map.mp hr'
    rw [← he,prependTerm,List.mem_append] at hx
    rw [originalBlocks,List.flatMap_cons,List.mem_append]
    exact hx.elim (fun h => Or.inl (choices_drops_mem p c hc x h))
      (fun h => Or.inr (ih r' hr' h))

private theorem properTerms_drops_mem (w : List (S×T)) (r : ExpansionTerm S T)
    (hr : r∈properTerms w) (x : S⊕T) (hx : x∈r.2) : x∈originalBlocks w := by
  apply centeredTerms_drops_mem w r _ x hx
  rw [centeredTerms_eq]
  exact List.mem_cons_of_mem _ hr

private theorem dropWeight_limit_zero (hS : HasMarginalMoments S) (hT : HasMarginalMoments T)
    (d : List (S⊕T)) (hn : d≠[])
    (hc : ∀ x∈d, Tendsto (blockMean x) atTop (𝓝 0)) :
    Tendsto (dropWeight d) atTop (𝓝 0) := by
  cases d with
  | nil => contradiction
  | cons x d =>
    obtain ⟨z,hz⟩ := dropWeight_limit hS hT d
    have he := (hc x List.mem_cons_self).neg.mul hz
    change Tendsto (fun n => -blockMean x n * dropWeight d n) atTop (𝓝 0)
    simpa only [neg_zero,zero_mul] using he

private theorem haarMomentLimit_list_sum_zero {α : Type*} (w : List α)
    (F : α→∀ n : ℕ, UN (n+1)→ℂ)
    (hC : ∀ a∈w, ∀ n, Continuous (F a n))
    (hL : ∀ a∈w, HaarMomentLimit μ U (F a) 0) :
    HaarMomentLimit μ U (fun n g => (w.map fun a => F a n g).sum) 0 := by
  induction w with
  | nil => exact HaarMomentLimit.const (fun _ => 0) 0 tendsto_const_nhds
  | cons a w ih =>
    have h := (hL a List.mem_cons_self).add
      (ih (fun b hb => hC b (List.mem_cons_of_mem _ hb))
        (fun b hb => hL b (List.mem_cons_of_mem _ hb)))
      (hC a List.mem_cons_self)
      (fun n => continuous_list_sum (f := fun b => F b n) w
        (fun b hb => hC b (List.mem_cons_of_mem _ hb) n))
    simpa only [zero_add,List.map_cons,List.sum_cons] using h

/-- The tracial freeness criterion: every nonempty cyclically alternating
word of blocks with zero limiting marginal means has limiting trace zero,
in expectation and almost surely. -/
theorem alternating_centered_limit (hU : HaarMarginals μ U) (hS : HasMarginalMoments S)
    (hT : HasMarginalMoments T) (w : List (S×T)) (hw : w≠[])
    (hA : ∀ p∈w, Tendsto (fun n => matrixMean (p.1.val n)) atTop (𝓝 0))
    (hB : ∀ p∈w, Tendsto (fun n => matrixMean (p.2.val n)) atTop (𝓝 0)) :
    HaarMomentLimit μ U (pairWordMoment w) 0 := by
  have hc := centeredWordMoment_limit hU hS hT w hw
  have hzero (x : S⊕T) (hx : x∈originalBlocks w) : Tendsto (blockMean x) atTop (𝓝 0) := by
    obtain ⟨p,hp,hx⟩ := List.mem_flatMap.mp hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with hx|hx
    · rw [hx]; exact hA p hp
    · rw [hx]; exact hB p hp
  have hp (r : ExpansionTerm S T) (hr : r∈properTerms w) :
      HaarMomentLimit μ U (weightedMoment r) 0 := by
    obtain ⟨l,hl⟩ := pairWordMoment_limit hU hS hT r.1
    have hz := dropWeight_limit_zero hS hT r.2 (properTerms_drops_nonempty w r hr)
      (fun x hx => hzero x (properTerms_drops_mem w r hr x hx))
    change HaarMomentLimit μ U (fun n g => dropWeight r.2 n * pairWordMoment r.1 n g) 0
    simpa only [zero_mul] using hl.scale hz
  have hz := haarMomentLimit_list_sum_zero (properTerms w) weightedMoment
    (fun r _ => continuous_weightedMoment r) hp
  have hh := hc.sub hz (continuous_centeredWordMoment w)
    (fun n => continuous_list_sum (f := fun r => weightedMoment r n) (properTerms w)
      (fun r _ => continuous_weightedMoment r n))
  have he : pairWordMoment w=(fun n g => centeredWordMoment w n g -
      ((properTerms w).map fun r => weightedMoment r n g).sum) := by
    funext n g
    rw [centeredWordMoment_expand]
    unfold weightedMoment
    abel
  rw [he]
  simpa only [sub_zero] using hh

/-- Joint convergence of *all* words in any countable pair of deterministic
generating families, on one common set of Haar realizations of measure one.
Choosing generators and their adjoints gives simultaneous joint star-moments. -/
theorem haar_rotation_joint_moments {ι κ : Type*} [Countable ι] [Countable κ]
    (hU : HaarMarginals μ U) (hS : HasMarginalMoments S) (hT : HasMarginalMoments T)
    (A : ι→S) (B : κ→T) :
    ∃ L : List (ι⊕κ)→ℂ,
      (∀ w, Tendsto (fun n => ∫ g : UN (n+1),
        mixedWordMoment (w.map (Sum.map A B)) n g ∂unHaar (n+1)) atTop (𝓝 (L w))) ∧
      ∀ᵐ ω ∂μ, ∀ w, Tendsto (fun n => mixedWordMoment (w.map (Sum.map A B)) n (U n ω))
        atTop (𝓝 (L w)) := by
  choose L hL using fun w : List (ι⊕κ) => mixedWordMoment_limit hU hS hT (w.map (Sum.map A B))
  exact ⟨L,fun w => (hL w).1,ae_all_iff.mpr (fun w => (hL w).2)⟩

/-- The classical deterministic Haar-rotation theorem, with its joint
moment limit, unchanged marginals and the full cyclic centered tracial
freeness criterion. These refer to the original matrix product and its
ordinary normalized trace. -/
theorem haar_rotation_asymptotic_freeness (hU : HaarMarginals μ U)
    (hS : HasMarginalMoments S) (hT : HasMarginalMoments T) :
    (∀ w : List (S⊕T), ∃ l, HaarMomentLimit μ U (mixedWordMoment w) l) ∧
    (∀ a : S, ∀ b : T,
      (∃ l, Tendsto (fun n => matrixMean (a.val n)) atTop (𝓝 l) ∧
        HaarMomentLimit μ U (pairWordMoment (T:=T) [(a,1)]) l) ∧
      (∃ l, Tendsto (fun n => matrixMean (b.val n)) atTop (𝓝 l) ∧
        HaarMomentLimit μ U (pairWordMoment (S:=S) [(1,b)]) l)) ∧
    (∀ w : List (S×T), w≠[] →
      (∀ p∈w, Tendsto (fun n => matrixMean (p.1.val n)) atTop (𝓝 0)) →
      (∀ p∈w, Tendsto (fun n => matrixMean (p.2.val n)) atTop (𝓝 0)) →
      HaarMomentLimit μ U (pairWordMoment w) 0) :=
  ⟨mixedWordMoment_limit hU hS hT,marginalWordMoment_limits hS hT,
    alternating_centered_limit hU hS hT⟩

end TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten
