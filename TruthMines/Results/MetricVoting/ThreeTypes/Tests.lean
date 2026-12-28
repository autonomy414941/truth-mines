module

public import TruthMines.Results.MetricVoting.ThreeTypes.Ballots
import TruthMines.Results.MetricVoting.Four.Alternatives
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The finite tests and a separating vector -/

@[expose] public section

noncomputable section

namespace TruthMines.MetricVoting.ThreeTypes

open Finset
open scoped Classical

variable {C : Type} [Fintype C] {a : Vec} {L : ℝ}

def expect (p : Lottery C) (f : C → ℝ) : ℝ := ∑ j, p.prob j * f j

namespace Ballots

variable (B : Ballots C)

def single (a : Vec) (i j : C) : ℝ := ∑ v, a v * mark (B.P v i < B.P v j)

def pair (a : Vec) (d : I) (j : C) : ℝ :=
  ∑ v, a v * mark (v ≠ d ∧ outPair (B.slot j) d)

def second (a : Vec) (d : I) (i j : C) : ℝ := ∑ v, a v * mark (B.reaches v d i j)

/-- Singleton tests for leaders and nonleaders, a long pair test for each
omitted leader d, and a two-term test for each nonleader anchor in K. -/
structure Pass (a : Vec) (L : ℝ) (p : Lottery C) : Prop where
  leaders : ∀ i, expect p (B.single a (B.X i)) ≤ L*(1-a i)
  tail : ∀ i : B.Tail, expect p (B.single a i) ≤ L
  pairs : ∀ d, expect p (B.pair a d) ≤ L*a d
  anchors : ∀ d (i : B.Tail), ¬outPair (B.σ i) d →
    expect p (B.single a i) + expect p (B.second a d i) ≤ L*(1+a d)

abbrev Row := I ⊕ I ⊕ B.Tail ⊕ (I × B.Tail)

def test (a : Vec) (L : ℝ) : B.Row → C → ℝ
  | .inl i, j => B.single a (B.X i) j - L*(1-a i)
  | .inr (.inl d), j => B.pair a d j - L*a d
  | .inr (.inr (.inl i)), j => B.single a i j - L
  | .inr (.inr (.inr (d,i))), j => B.single a i j + B.second a d i j - L*(1+a d)

def active : B.Row → Prop
  | .inr (.inr (.inr (d,i))) => ¬outPair (B.σ i) d
  | _ => True

private theorem from_rows (p : Lottery C)
    (hp : ∀ i, B.active i → expect p (B.test a L i) ≤ 0) :
    B.Pass a L p := by
  constructor
  · intro i
    have e := hp (.inl i) trivial
    simpa [expect,test,mul_sub,sum_sub_distrib,← sum_mul,p.total,sub_nonpos] using e
  · intro i
    have e := hp (.inr (.inr (.inl i))) trivial
    simpa [expect,test,mul_sub,sum_sub_distrib,← sum_mul,p.total,sub_nonpos] using e
  · intro d
    have e := hp (.inr (.inl d)) trivial
    simpa [expect,test,mul_sub,sum_sub_distrib,← sum_mul,p.total,sub_nonpos] using e
  intro d i h
  have e := hp (.inr (.inr (.inr (d,i)))) h
  simpa [expect,test,mul_sub,sum_sub_distrib,← sum_mul,p.total,sub_nonpos,mul_add,
    sum_add_distrib] using e

theorem separate (h : ¬∃ p, B.Pass a L p) :
    ∃ w : B.Row → ℝ, (∀ i, 0 ≤ w i) ∧ (∀ i, ¬B.active i → w i = 0) ∧
      ∀ j, 0 < ∑ i, w i * B.test a L i j := by
  let U := univ.filter B.active
  have hf : ¬∃ p : Lottery C, ∀ i ∈ U, ∑ j, p.prob j * B.test a L i j ≤ 0 := by
    rintro ⟨p,hp⟩
    exact h ⟨p,B.from_rows p (fun i hi => hp i (mem_filter.mpr ⟨mem_univ _,hi⟩))⟩
  obtain ⟨s,w,hs,_,hw,hcol⟩ := Four.sparse_alternative (B.test a L) U hf
  let W (i : B.Row) := if i ∈ s then w i else 0
  refine ⟨W,fun i => ?_,fun i hi => ?_,fun j => ?_⟩
  · unfold W
    split
    · exact (hw i ‹_›).le
    exact le_rfl
  · have hn : i ∉ s := fun he => hi (mem_filter.mp (hs he)).2
    simp [W,hn]
  simpa [W,ite_mul,← sum_filter] using hcol j

end Ballots

end TruthMines.MetricVoting.ThreeTypes

end
