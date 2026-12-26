/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten.HaarAsymptoticFreeness

/-! # Non-cyclic alternating freeness

For odd alternating words the first and last blocks are in the same
algebra. They can be multiplied by cyclicity, and centering that merged
block reduces the remaining odd word by two blocks. This proves the
ordinary (not just cyclically alternating) freeness criterion. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped BigOperators Matrix Topology
open Matrix Finset Equiv MeasureTheory Filter
namespace TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {U : ∀ n : ℕ, Ω→UN (n+1)}
variable {S T : StarSubalgebra ℂ MatrixSequence}

private theorem marginal_subScalar {R : StarSubalgebra ℂ MatrixSequence} (a : R) (c : ℂ)
    (ha : Tendsto (fun n => matrixMean (a.val n)) atTop (𝓝 c)) :
    Tendsto (fun n => matrixMean ((a-c • (1:R)).val n)) atTop (𝓝 0) := by
  have he (n : ℕ) : matrixMean ((a-c • (1:R)).val n)=matrixMean (a.val n)-c := by
    change matrixMean (a.val n-c • (1:RankMatrix n))=_
    rw [sub_eq_add_neg,matrixMean_add,← neg_smul,matrixMean_smul,matrixMean_one,mul_one,
      sub_eq_add_neg]
  simp_rw [he]
  have hconst : Tendsto (fun _ : ℕ => c) atTop (𝓝 c) := tendsto_const_nhds
  simpa only [sub_self] using ha.sub hconst

private theorem evaluatePair_splitLeft (a : S) (b : T) (c : ℂ) (n : ℕ) (g : UN (n+1)) :
    evaluatePair (a,b) n g = evaluatePair (a-c • 1,b) n g +
      c • evaluatePair (S:=S) (1,b) n g := by
  have he : a.val n=(a-c • (1:S)).val n+c • (1:RankMatrix n) := by
    change a.val n=(a.val n-c • (1:RankMatrix n))+c • (1:RankMatrix n)
    rw [sub_add_cancel]
  calc
    _ = ((a-c • (1:S)).val n+c • (1:RankMatrix n))*g.val*b.val n*g.valᴴ :=
      congrArg (fun x => x*g.val*b.val n*g.valᴴ) he
    _ = _ := by
      simp only [evaluatePair,add_mul,Matrix.smul_mul]
      rfl

private theorem evaluatePair_splitRight (a : S) (b : T) (c : ℂ) (n : ℕ) (g : UN (n+1)) :
    evaluatePair (a,b) n g = evaluatePair (a,b-c • 1) n g +
      c • evaluatePair (T:=T) (a,1) n g := by
  have he : b.val n=(b-c • (1:T)).val n+c • (1:RankMatrix n) := by
    change b.val n=(b.val n-c • (1:RankMatrix n))+c • (1:RankMatrix n)
    rw [sub_add_cancel]
  calc
    _ = a.val n*g.val*((b-c • (1:T)).val n+c • (1:RankMatrix n))*g.valᴴ :=
      congrArg (fun x => a.val n*g.val*x*g.valᴴ) he
    _ = _ := by
      simp only [evaluatePair,mul_add,add_mul,Matrix.mul_smul,Matrix.smul_mul]
      rfl

private theorem pairWordMoment_splitLeft (a : S) (b : T) (c : ℂ) (w : List (S×T))
    (n : ℕ) (g : UN (n+1)) :
    pairWordMoment ((a,b)::w) n g =
      pairWordMoment ((a-c • 1,b)::w) n g+c*pairWordMoment ((1,b)::w) n g := by
  simp only [pairWordMoment,pairWordMatrix,List.map_cons,List.prod_cons]
  rw [evaluatePair_splitLeft a b c,add_mul,Matrix.smul_mul,matrixMean_add,matrixMean_smul]

private theorem pairWordMoment_splitRight (a : S) (b : T) (c : ℂ) (w : List (S×T))
    (n : ℕ) (g : UN (n+1)) :
    pairWordMoment (w++[(a,b)]) n g =
      pairWordMoment (w++[(a,b-c • 1)]) n g+c*pairWordMoment (w++[(a,1)]) n g := by
  simp only [pairWordMoment,pairWordMatrix,List.map_append,List.prod_append,List.map_cons,
    List.map_nil,List.prod_cons,List.prod_nil,mul_one]
  rw [evaluatePair_splitRight a b c,mul_add,Matrix.mul_smul,matrixMean_add,matrixMean_smul]

/-- All odd alternating words have zero limiting moment if their blocks
have zero limiting marginal means. This, together with the even criterion,
is the usual definition of asymptotic freeness for a pair of algebras. -/
theorem odd_alternating_limits (hU : HaarMarginals μ U) (hS : HasMarginalMoments S)
    (hT : HasMarginalMoments T) (w : List (S×T))
    (hA : ∀ p∈w, Tendsto (fun n => matrixMean (p.1.val n)) atTop (𝓝 0))
    (hB : ∀ p∈w, Tendsto (fun n => matrixMean (p.2.val n)) atTop (𝓝 0)) :
    (∀ a : S, Tendsto (fun n => matrixMean (a.val n)) atTop (𝓝 0) →
      HaarMomentLimit μ U (pairWordMoment (w++[(a,1)])) 0) ∧
    (∀ b : T, Tendsto (fun n => matrixMean (b.val n)) atTop (𝓝 0) →
      HaarMomentLimit μ U (pairWordMoment ((1,b)::w)) 0) := by
  suffices H : ∀ k : ℕ, ∀ w : List (S×T), w.length=k →
      (∀ p∈w, Tendsto (fun n => matrixMean (p.1.val n)) atTop (𝓝 0)) →
      (∀ p∈w, Tendsto (fun n => matrixMean (p.2.val n)) atTop (𝓝 0)) →
      (∀ a : S, Tendsto (fun n => matrixMean (a.val n)) atTop (𝓝 0) →
        HaarMomentLimit μ U (pairWordMoment (w++[(a,1)])) 0) ∧
      (∀ b : T, Tendsto (fun n => matrixMean (b.val n)) atTop (𝓝 0) →
        HaarMomentLimit μ U (pairWordMoment ((1,b)::w)) 0) from H w.length w rfl hA hB
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro w hw hA hB
    by_cases hn : w=[]
    · subst w
      constructor
      · intro a ha
        have he : pairWordMoment (T:=T) [(a,1)]=(fun n _ => matrixMean (a.val n)) :=
          funext fun n => funext fun g => pairWordMoment_singleLeft a n g
        change HaarMomentLimit μ U (pairWordMoment (T:=T) [(a,1)]) 0
        rw [he]
        exact HaarMomentLimit.const _ 0 ha
      · intro b hb
        have he : pairWordMoment (S:=S) [(1,b)]=(fun n _ => matrixMean (b.val n)) :=
          funext fun n => funext fun g => pairWordMoment_singleRight b n g
        rw [he]
        exact HaarMomentLimit.const _ 0 hb
    · constructor
      · intro a ha
        obtain ⟨p,v,rfl⟩ := List.exists_cons_of_ne_nil hn
        obtain ⟨c,hc⟩ := hS (a*p.1)
        let z := a*p.1-c • (1:S)
        have hz := marginal_subScalar (a*p.1) c hc
        have hL (q : S×T) (hq : q∈(z,p.2)::v) :
            Tendsto (fun n => matrixMean (q.1.val n)) atTop (𝓝 0) := by
          rcases List.mem_cons.mp hq with e|e
          · rw [e]; exact hz
          · exact hA q (List.mem_cons_of_mem _ e)
        have hR (q : S×T) (hq : q∈(z,p.2)::v) :
            Tendsto (fun n => matrixMean (q.2.val n)) atTop (𝓝 0) := by
          rcases List.mem_cons.mp hq with e|e
          · rw [e]; exact hB p List.mem_cons_self
          · exact hB q (List.mem_cons_of_mem _ e)
        have heven := alternating_centered_limit hU hS hT ((z,p.2)::v) (by simp) hL hR
        have hodd := (ih v.length (by simp at hw; omega) v rfl
          (fun q hq => hA q (List.mem_cons_of_mem _ hq))
          (fun q hq => hB q (List.mem_cons_of_mem _ hq))).2 p.2 (hB p List.mem_cons_self)
        have hscale := hodd.scale (tendsto_const_nhds (x:=c) (f:=atTop))
        have hsum := heven.add hscale (continuous_pairWordMoment _)
          (fun n => continuous_const.mul (continuous_pairWordMoment ((1,p.2)::v) n))
        have he : pairWordMoment ((p::v)++[(a,1)])=
            (fun n g => pairWordMoment ((z,p.2)::v) n g+
              c*pairWordMoment ((1,p.2)::v) n g) := by
          funext n g
          rw [pairWordMoment_append_comm (p::v) [(a,1)]]
          rcases p with ⟨s,t⟩
          rw [show [(a,1)]++(s,t)::v=(a,1)::(s,t)::v from rfl,
            pairWordMoment_mergeLeft,pairWordMoment_splitLeft (a*s) t c v]
        rw [he]
        simpa only [mul_zero,add_zero] using hsum
      · intro b hb
        let p := w.getLast hn
        let v := w.dropLast
        have hv : v++[p]=w := by simpa [v,p,List.concat_eq_append] using List.dropLast_concat_getLast hn
        have hvlen : v.length+1=k := by rw [← hv] at hw; simpa using hw
        have hp : p∈w := by rw [← hv]; exact List.mem_append_right _ List.mem_cons_self
        have hvA (q : S×T) (hq : q∈v) :
            Tendsto (fun n => matrixMean (q.1.val n)) atTop (𝓝 0) :=
          hA q (by rw [← hv]; exact List.mem_append_left _ hq)
        have hvB (q : S×T) (hq : q∈v) :
            Tendsto (fun n => matrixMean (q.2.val n)) atTop (𝓝 0) :=
          hB q (by rw [← hv]; exact List.mem_append_left _ hq)
        obtain ⟨c,hc⟩ := hT (p.2*b)
        let z := p.2*b-c • (1:T)
        have hz := marginal_subScalar (p.2*b) c hc
        have hL (q : S×T) (hq : q∈v++[(p.1,z)]) :
            Tendsto (fun n => matrixMean (q.1.val n)) atTop (𝓝 0) := by
          rcases List.mem_append.mp hq with h|h
          · exact hvA q h
          · rw [List.mem_singleton.mp h]; exact hA p hp
        have hR (q : S×T) (hq : q∈v++[(p.1,z)]) :
            Tendsto (fun n => matrixMean (q.2.val n)) atTop (𝓝 0) := by
          rcases List.mem_append.mp hq with h|h
          · exact hvB q h
          · rw [List.mem_singleton.mp h]; exact hz
        have heven := alternating_centered_limit hU hS hT (v++[(p.1,z)]) (by simp) hL hR
        have hodd := (ih v.length (by omega) v rfl hvA hvB).1 p.1 (hA p hp)
        have hscale := hodd.scale (tendsto_const_nhds (x:=c) (f:=atTop))
        have hsum := heven.add hscale (continuous_pairWordMoment _)
          (fun n => continuous_const.mul (continuous_pairWordMoment (v++[(p.1,1)]) n))
        have he : pairWordMoment ((1,b)::w)=
            (fun n g => pairWordMoment (v++[(p.1,z)]) n g+
              c*pairWordMoment (v++[(p.1,1)]) n g) := by
          funext n g
          calc
            _ = pairWordMoment ([(1,b)]++w) n g := rfl
            _ = pairWordMoment (w++[(1,b)]) n g := pairWordMoment_append_comm _ _ n g
            _ = pairWordMoment (v++[p,(1,b)]) n g := by rw [← hv,List.append_assoc]; rfl
            _ = pairWordMoment (p::(1,b)::v) n g := pairWordMoment_append_comm _ _ n g
            _ = pairWordMoment ((p.1,p.2*b)::v) n g := by
              cases p with
              | mk a t => exact pairWordMoment_mergeRight a t b v n g
            _ = pairWordMoment (v++[(p.1,p.2*b)]) n g :=
              pairWordMoment_append_comm [(p.1,p.2*b)] v n g
            _ = _ := pairWordMoment_splitRight p.1 (p.2*b) c v n g
        rw [he]
        simpa only [mul_zero,add_zero] using hsum

end TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten
