module

public import TruthMines.Core.Complexity.SubexponentialSAT.InterpNode

/-! Construct the actual truncated reciprocal-series divisor at one
interpolation node, and multiply all other nodes' values at zero. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters

open Finset FiniteStackTM2.Structured BoundedLanguage.Expression ModularPolynomial
open scoped Polynomial BigOperators Classical

noncomputable def nodeDivisorPrefix (p Q J : ℕ) (t : Fin Q) (i : ℕ) : Polynomial (ZMod p) :=
  ∏ k∈prefixSlots Q i,if k=t then 1 else (Polynomial.X+Polynomial.C (modularNode p Q t-modularNode p Q k))^J

noncomputable def nodeOutsidePrefix (p Q J : ℕ) (t : Fin Q) (i : ℕ) : ZMod p :=
  ∏ k∈prefixSlots Q i,if k=t then 1 else (-modularNode p Q k)^J

theorem nodeDivisorPrefix_full {p Q J : ℕ} [Fact p.Prime] (t : Fin Q) :
    nodeDivisorPrefix p Q J t Q=Polynomial.taylor (modularNode p Q t) (otherNodes (modularNode p Q) J t) := by
  unfold nodeDivisorPrefix otherNodes
  have htaylor (S : Finset (Fin Q)) :
      Polynomial.taylor (modularNode p Q t) (∏ k∈S,(Polynomial.X-Polynomial.C (modularNode p Q k))^J)=
        ∏ k∈S,Polynomial.taylor (modularNode p Q t) ((Polynomial.X-Polynomial.C (modularNode p Q k))^J) := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert k S hk ih => rw [prod_insert hk,prod_insert hk,Polynomial.taylor_mul,ih]
  rw [prefixSlots_full,htaylor]
  have he : (univ.erase t : Finset (Fin Q))=univ.filter (fun k => k≠t) := by ext k; simp
  rw [he,prod_filter]
  apply prod_congr rfl
  intro k _
  by_cases hk : k=t
  · simp [hk]
  · simp [hk,Polynomial.taylor_pow,Polynomial.taylor_X,Polynomial.taylor_C,sub_eq_add_neg,add_assoc]

theorem nodeOutsidePrefix_full {p Q J : ℕ} (t : Fin Q) :
    nodeOutsidePrefix p Q J t Q=∏ k∈univ.erase t,(-modularNode p Q k)^J := by
  unfold nodeOutsidePrefix
  rw [prefixSlots_full]
  have he : (univ.erase t : Finset (Fin Q))=univ.filter (fun k => k≠t) := by ext k; simp
  rw [he,prod_filter]
  apply prod_congr rfl
  intro k _
  by_cases hk : k=t <;> simp [hk]

def divisorStep (t k : ℕ) : Stmt Scalar Buffer :=
  if k=t then .skip else .seq (nodePrepare t k) repeatCompute

def divisorStepCost (t k J : ℕ) : ℕ := nodePrepareCost t k J+repeatCost J+1

structure DivisorFrame (M N : Registers Scalar Buffer) : Prop where
  scalar : ∀ s,s≠interpShift→s≠interpNeg→s≠constIndex→s≠constRem→s≠interpOutside→s≠interpRepeat→s≠interpRem→
    (∀ j : Fin 12,mulRoles j≠s)→N.scalar s=M.scalar s
  array : ∀ a,a≠interpDivisor→a≠interpLinear→a≠interpScratch→N.array a=M.array a

theorem divisorStep_run {p Q J B : ℕ} [Fact p.Prime] (hQ : Q<p) (t k : Fin Q)
    (P : Polynomial (ZMod p)) (z : ZMod p) (M : Registers Scalar Buffer) (h : DivisorState p J B P z M) :
    let L := if k=t then 1 else (Polynomial.X+Polynomial.C (modularNode p Q t-modularNode p Q k))^J
    let w := if k=t then 1 else (-modularNode p Q k)^J
    ∃ N u,u≤divisorStepCost t.val k.val J ∧ Run B (divisorStep t.val k.val) M N u ∧
      DivisorState p J B (P*L) (z*w) N ∧ DivisorFrame M N := by
  dsimp only
  by_cases hk : k=t
  · subst k
    refine ⟨M,1,by unfold divisorStepCost; omega,by simpa [divisorStep] using Run.skip (B:=B) M,?_,
      ⟨fun _ _ _ _ _ _ _ _ _ => rfl,fun _ _ _ _ => rfl⟩⟩
    simpa using h
  · obtain ⟨V,u,hu,hV,hVD,hVL,hVN,hVF⟩ := nodePrepare_run hQ t k P z M h
    obtain ⟨N,v,hv,hN,hND,hNF⟩ := repeatCompute_run _ _ _ _ V hVD hVL hVN
    have hk' : k.val≠t.val := fun he => hk (Fin.ext he)
    refine ⟨N,u+v,by unfold divisorStepCost; omega,by simpa [divisorStep,hk'] using Run.seq hV hN,?_,?_⟩
    · simpa only [ite_eq_right hk] using hND
    · refine ⟨?_,fun a h1 h2 h3 => (hNF.array a h1 h3).trans (hVF.array a h2)⟩
      intro s h1 h2 h3 h4 h5 h6 h7 h8
      exact (hNF.scalar s h5 h6 h7 h8).trans (hVF.scalar s h1 h2 h3 h4)

def divisorLoop (Q t : ℕ) : Stmt Scalar Buffer := unroll Q (fun k => divisorStep t k.val)

noncomputable def divisorLoopCost (Q t J : ℕ) : ℕ :=
  ((univ : Finset (Fin Q)).sup fun k => divisorStepCost t k.val J)*Q+1

theorem divisorLoop_run {p Q J B : ℕ} [Fact p.Prime] (hQ : Q<p) (t : Fin Q)
    (M : Registers Scalar Buffer) (h : DivisorState p J B 1 1 M) :
    ∃ N u,u≤divisorLoopCost Q t.val J ∧ Run B (divisorLoop Q t.val) M N u ∧
      DivisorState p J B (nodeDivisorPrefix p Q J t Q) (nodeOutsidePrefix p Q J t Q) N ∧ DivisorFrame M N := by
  let cost := (univ : Finset (Fin Q)).sup (fun k => divisorStepCost t.val k.val J)
  let I (i : ℕ) (N : Registers Scalar Buffer) : Prop :=
    DivisorState p J B (nodeDivisorPrefix p Q J t i) (nodeOutsidePrefix p Q J t i) N ∧ DivisorFrame M N
  have hStart : I 0 M := ⟨by simpa [nodeDivisorPrefix,nodeOutsidePrefix,prefixSlots_zero] using h,
    ⟨fun _ _ _ _ _ _ _ _ _ => rfl,fun _ _ _ _ => rfl⟩⟩
  have hStep (k : Fin Q) (V : Registers Scalar Buffer) (_hV : BoundedLanguage.Bounded B V) (hVI : I k.val V) :
      ∃ N u,u≤cost ∧ Run B (divisorStep t.val k.val) V N u ∧ BoundedLanguage.Bounded B N ∧ I (k.val+1) N := by
    obtain ⟨N,u,hu,hN,hND,hNF⟩ := divisorStep_run hQ t k _ _ V hVI.1
    refine ⟨N,u,hu.trans (le_sup (f:=fun k => divisorStepCost t.val k.val J) (mem_univ k)),hN,hND.base.bounded,?_⟩
    refine ⟨?_,⟨fun s h1 h2 h3 h4 h5 h6 h7 h8 => (hNF.scalar s h1 h2 h3 h4 h5 h6 h7 h8).trans
      (hVI.2.scalar s h1 h2 h3 h4 h5 h6 h7 h8),fun a h1 h2 h3 => (hNF.array a h1 h2 h3).trans (hVI.2.array a h1 h2 h3)⟩⟩
    have hP : nodeDivisorPrefix p Q J t (k.val+1)=nodeDivisorPrefix p Q J t k.val*
        (if k=t then 1 else (Polynomial.X+Polynomial.C (modularNode p Q t-modularNode p Q k))^J) := by
      unfold nodeDivisorPrefix
      exact prefixProduct_succ k.isLt _
    have hZ : nodeOutsidePrefix p Q J t (k.val+1)=nodeOutsidePrefix p Q J t k.val*(if k=t then 1 else (-modularNode p Q k)^J) := by
      unfold nodeOutsidePrefix
      rw [prefixSlots_succ k.isLt,prod_insert (by simp [prefixSlots]),mul_comm]
    rw [hP,hZ]
    exact hND
  obtain ⟨N,u,hu,hN,_,hNI⟩ := unroll_run Q (fun k => divisorStep t.val k.val) B cost I hStep M h.base.bounded hStart
  exact ⟨N,u,hu,hN,hNI⟩

def divisorCompute (Q t : ℕ) : Stmt Scalar Buffer :=
  .seq (constantFill interpDivisor one) (.seq (.set interpOutside (.reg one)) (divisorLoop Q t))

noncomputable def divisorCost (Q t J : ℕ) : ℕ :=
  constantCost one J+2+divisorLoopCost Q t J

theorem divisorCompute_run {p Q J B : ℕ} [Fact p.Prime] (hQ : Q<p) (t : Fin Q)
    (M : Registers Scalar Buffer) (h : InterpBase p J B M) (hD : (M.array interpDivisor).length=J)
    (hS : ReadyBuffer p J M interpScratch) (hL : ReadyBuffer p J M interpLinear) :
    ∃ N u,u≤divisorCost Q t.val J ∧ Run B (divisorCompute Q t.val) M N u ∧
      DivisorState p J B (Polynomial.taylor (modularNode p Q t) (otherNodes (modularNode p Q) J t))
        (∏ k∈univ.erase t,(-modularNode p Q k)^J) N ∧ DivisorFrame M N := by
  have hOneVal : (1 : ZMod p).val=1 := by
    have hp := (Fact.out : p.Prime).one_lt
    simp [ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt hp]
  obtain ⟨V,u,hu,hV,hVb,hVF,hVP⟩ := constantFill_run interpDivisor one (1 : ZMod p) M h.bounded h.length h.one'
    (h.one'.trans hOneVal.symm) hD (by decide) (by decide)
  have hVB := h.reframe hVb (InterpFrame.ofFill hVF)
  let W := V.setScalar interpOutside 1
  have hW : Run B (.set interpOutside (.reg one : Expr Scalar Buffer)) V W 2 := by
    simpa only [W,Expr.eval,Expr.slots,hVB.one'] using Run.set V interpOutside (.reg one : Expr Scalar Buffer) (hVb.scalar one)
  have hWB := hVB.reframe (hW.bounded hVb) (InterpFrame.set _ (by decide) (by decide) (by decide))
  have hStart : DivisorState p J B 1 1 W := ⟨hWB,by change Coeffs J (1 : Polynomial (ZMod p)) (V.array interpDivisor); simpa using hVP,
    by simp [W,hOneVal],hS.reframe (hVF.array _ (by decide)),hL.reframe (hVF.array _ (by decide))⟩
  obtain ⟨N,v,hv,hN,hND,hNF⟩ := divisorLoop_run hQ t W hStart
  refine ⟨N,u+(2+v),by unfold divisorCost; omega,Run.seq hV (Run.seq hW hN),?_,?_⟩
  · simpa only [nodeDivisorPrefix_full,nodeOutsidePrefix_full] using hND
  · refine ⟨?_,fun a h1 h2 h3 => (hNF.array a h1 h2 h3).trans (hVF.array a h1)⟩
    intro s h1 h2 h3 h4 h5 h6 h7 h8
    rw [hNF.scalar s h1 h2 h3 h4 h5 h6 h7 h8]
    exact (Registers.scalar_set_ne _ h5 _).trans (hVF.scalar s h3 h4)

end TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters
