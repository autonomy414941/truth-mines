/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten.HaarCenteringExpansion

/-! # Cyclic word reduction at an inserted unit

A unit in one factor joins its two neighboring blocks from the same
marginal algebra. The operation reduces the number of pairs, and the
single-pair case is just the corresponding marginal trace.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped BigOperators Matrix Topology
open Matrix Finset Equiv MeasureTheory Filter
namespace TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten

variable {S T : StarSubalgebra ℂ MatrixSequence}

theorem pairWordMoment_append_comm (v w : List (S×T)) (n : ℕ) (g : UN (n+1)) :
    pairWordMoment (v++w) n g=pairWordMoment (w++v) n g := by
  simp only [pairWordMoment,pairWordMatrix,List.map_append,List.prod_append]
  exact matrixMean_mul_comm _ _

theorem evaluatePair_unit_right (a : S) (n : ℕ) (g : UN (n+1)) :
    evaluatePair (T:=T) (a,1) n g=a.val n := by
  have h : g.val*g.valᴴ=1 := Matrix.mem_unitaryGroup_iff.mp g.prop
  change a.val n*g.val*1*g.valᴴ=_
  rw [mul_one,Matrix.mul_assoc,h,mul_one]

theorem evaluatePair_unit_left (b : T) (n : ℕ) (g : UN (n+1)) :
    evaluatePair (S:=S) (1,b) n g=g.val*b.val n*g.valᴴ := by
  change (1:RankMatrix n)*g.val*b.val n*g.valᴴ=_
  rw [one_mul]

theorem pairWordMoment_mergeLeft (a a' : S) (b : T) (w : List (S×T))
    (n : ℕ) (g : UN (n+1)) :
    pairWordMoment ((a,1)::(a',b)::w) n g=pairWordMoment ((a*a',b)::w) n g := by
  have h : evaluatePair (T:=T) (a,1) n g*evaluatePair (a',b) n g=
      evaluatePair (a*a',b) n g := by
    rw [evaluatePair_unit_right]
    change a.val n*(a'.val n*g.val*b.val n*g.valᴴ)=(a.val n*a'.val n)*g.val*b.val n*g.valᴴ
    simp [Matrix.mul_assoc]
  simp only [pairWordMoment,pairWordMatrix,List.map_cons,List.prod_cons,
    ← Matrix.mul_assoc,h]

theorem pairWordMoment_mergeRight (a : S) (b b' : T) (w : List (S×T))
    (n : ℕ) (g : UN (n+1)) :
    pairWordMoment ((a,b)::(1,b')::w) n g=pairWordMoment ((a,b*b')::w) n g := by
  have h : g.valᴴ*g.val=1 := Matrix.mem_unitaryGroup_iff'.mp g.prop
  have he : evaluatePair (a,b) n g*evaluatePair (S:=S) (1,b') n g=
      evaluatePair (a,b*b') n g := by
    rw [evaluatePair_unit_left]
    change (a.val n*g.val*b.val n*g.valᴴ)*(g.val*b'.val n*g.valᴴ)=
      a.val n*g.val*(b.val n*b'.val n)*g.valᴴ
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc g.valᴴ g.val (b'.val n*g.valᴴ),h,one_mul]
  simp only [pairWordMoment,pairWordMatrix,List.map_cons,List.prod_cons,
    ← Matrix.mul_assoc,he]

theorem pairWordMoment_singleLeft (a : S) (n : ℕ) (g : UN (n+1)) :
    pairWordMoment (T:=T) [(a,1)] n g=matrixMean (a.val n) := by
  simp [pairWordMoment,pairWordMatrix,evaluatePair_unit_right]

theorem pairWordMoment_singleRight (b : T) (n : ℕ) (g : UN (n+1)) :
    pairWordMoment (S:=S) [(1,b)] n g=matrixMean (b.val n) := by
  simp only [pairWordMoment,pairWordMatrix,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one,evaluatePair_unit_left]
  have h : g.valᴴ*g.val=1 := Matrix.mem_unitaryGroup_iff'.mp g.prop
  rw [matrixMean_mul_comm (g.val*b.val n) g.valᴴ,← Matrix.mul_assoc,h,one_mul]

theorem pairWordMoment_empty (n : ℕ) (g : UN (n+1)) :
    pairWordMoment (S:=S) (T:=T) [] n g=1 := by
  simp [pairWordMoment,pairWordMatrix,matrixMean_one]

/-- Any cyclic word of at least two pairs with an inserted unit has an
exactly equal trace evaluation of strictly shorter length at every rank. -/
theorem reduce_unit_word (w : List (S×T)) (hw : ContainsUnitPair w)
    (hl : 1<w.length) :
    ∃ w' : List (S×T), w'.length<w.length ∧ ∀ n g,
      pairWordMoment w n g=pairWordMoment w' n g := by
  obtain ⟨p,hp,hunit⟩ := hw
  obtain ⟨pre,post,he⟩ := List.append_of_mem hp
  let r := post++pre
  have hrLen : r.length+1=w.length := by
    rw [he]
    simp [r]
    omega
  have hrne : r≠[] := by
    intro hh
    rw [hh,List.length_nil] at hrLen
    omega
  have hrot (n : ℕ) (g : UN (n+1)) : pairWordMoment w n g=pairWordMoment (p::r) n g := by
    rw [he,pairWordMoment_append_comm pre (p::post)]
    rfl
  rcases hunit with hA|hB
  · let q := r.getLast hrne
    let rs := r.dropLast
    have hre : rs++[q]=r := by
      simpa [q,rs,List.concat_eq_append] using List.dropLast_concat_getLast hrne
    have hLen : rs.length+1=r.length := by
      rw [← hre]
      simp
    refine ⟨(q.1,q.2*p.2)::rs,by simp; omega,?_⟩
    intro n g
    calc
      _ = pairWordMoment (p::r) n g := hrot n g
      _ = pairWordMoment (r++[p]) n g := pairWordMoment_append_comm [p] r n g
      _ = pairWordMoment (rs++[q,p]) n g := by rw [← hre,List.append_assoc]; rfl
      _ = pairWordMoment (q::p::rs) n g := pairWordMoment_append_comm rs [q,p] n g
      _ = _ := by
        have hp' : p=(1,p.2) := Prod.ext hA rfl
        rw [hp',pairWordMoment_mergeRight]
  · obtain ⟨q,qs,hr⟩ := List.exists_cons_of_ne_nil hrne
    have hLen : qs.length+1=r.length := by rw [hr]; rfl
    refine ⟨(p.1*q.1,q.2)::qs,by simp; omega,?_⟩
    intro n g
    rw [hrot,hr]
    have hp' : p=(p.1,1) := Prod.ext rfl hB
    rw [hp',pairWordMoment_mergeLeft]

end TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten
