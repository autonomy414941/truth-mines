module

public import TruthMines.Core.Complexity.SubexponentialSAT.LeafJetTableStep

/-! Compute every order at every node of the actual Hasse table, in
the order required by interpolation. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters

open Finset Sparsification FiniteStackTM2.Structured BoundedLanguage.Expression ModularPolynomial
open scoped Classical

theorem JetInput.reframe {d k Q g b R p J B : ℕ} {C : Context d k Q g b} {M N : Registers Scalar Buffer}
    (h : JetInput C R p J B M) (hN : BoundedLanguage.Bounded B N) (hf : BaseFrame M N) (ha : N.array=M.array) :
    JetInput C R p J B N :=
  ⟨h.base.reframe hN hf,by simpa [ha] using h.counts,by simpa [ha] using h.assignmentLength,
    by simpa [ha] using h.assignmentBits,fun a h' => (h.work a h').reframe (congrFun ha a),h.boundCopies,h.boundModes,h.boundWord⟩

def jetRowSetup : List (Scalar×Expr Scalar Buffer) := [(jetDegree,.constant 0),(jetRem,.reg polyLength)]

def jetRowLoop (Q g R t E : ℕ) : Stmt Scalar Buffer :=
  BoundedLanguage.Expression.forRange jetDegree jetRem one (jetTableStep Q g R t E)

def jetRow (Q g R t E : ℕ) : Stmt Scalar Buffer := .seq (setMany jetRowSetup) (jetRowLoop Q g R t E)

noncomputable def jetRowCost {d k Q g b : ℕ} (C : Context d k Q g b) (R : ℕ) (t : Fin Q) (J : ℕ) : ℕ :=
  setManyCost jetRowSetup+(((univ : Finset (Fin J)).sup (fun j => jetTableStepCost C R t J j.val))+9)*J+1

structure JetRowFrame (M N : Registers Scalar Buffer) : Prop where
  scalar : ∀ s,109<s.val→N.scalar s=M.scalar s
  array : ∀ a,a≠support→a∉jetWritten→a≠jets→N.array a=M.array a

theorem jetRow_run {d k Q g b R p J B : ℕ} [Fact p.Prime] (C : Context d k Q g b) (t : Fin Q)
    (M : Registers Scalar Buffer) (h : JetInput C R p J B M)
    (hT : FilledPrefix (jetTableValue C R p J) (t.val*J) (M.array jets)) :
    ∃ N u,u≤jetRowCost C R t J ∧ Run B (jetRow Q g R t.val (exceptionalModes (Fin g) Q R).card) M N u ∧
      JetInput C R p J B N ∧ FilledPrefix (jetTableValue C R p J) ((t.val+1)*J) (N.array jets) ∧ JetRowFrame M N := by
  let E := (exceptionalModes (Fin g) Q R).card
  let cost := (univ : Finset (Fin J)).sup (fun j => jetTableStepCost C R t J j.val)
  let V := (M.setScalar jetDegree 0).setScalar jetRem J
  have hG : setManyGood B jetRowSetup M := by
    change 0≤B ∧ (M.setScalar jetDegree 0).scalar polyLength≤B ∧ True
    rw [Registers.scalar_set_ne _ (by decide : polyLength≠jetDegree)]
    exact ⟨Nat.zero_le _,h.base.bounded.scalar _,trivial⟩
  have hV : Run B (setMany jetRowSetup) M V (setManyCost jetRowSetup) := by
    simpa only [V,jetRowSetup,setManyState,Expr.eval,Registers.scalar_set_ne _ (by decide : polyLength≠jetDegree),h.base.length] using
      setMany_run jetRowSetup M B hG
  have hVb := hV.bounded h.base.bounded
  have hVI := h.reframe hVb ((baseSet 0 (by decide : jetDegree∉baseScalars)).trans (baseSet J (by decide : jetRem∉baseScalars))) rfl
  have hVD : V.scalar jetDegree=0 := by simp [V,Registers.scalar_set_ne _ (by decide : jetDegree≠jetRem)]
  have hVR : V.scalar jetRem=J := by simp [V]
  let P (j : ℕ) (N : Registers Scalar Buffer) : Prop :=
    JetInput C R p J B N ∧ FilledPrefix (jetTableValue C R p J) (t.val*J+j) (N.array jets) ∧ JetRowFrame M N
  have hStart : P 0 V := by
    refine ⟨hVI,?_,⟨?_,fun _ _ _ _ => rfl⟩⟩
    · change FilledPrefix (jetTableValue C R p J) (t.val*J+0) (M.array jets)
      simpa using hT
    · intro s hs
      have h1 : s≠jetDegree := fun he => (show ¬109<jetDegree.val by decide) (he ▸ hs)
      have h2 : s≠jetRem := fun he => (show ¬109<jetRem.val by decide) (he ▸ hs)
      simp [V,Registers.scalar_set_ne _ h1,Registers.scalar_set_ne _ h2]
  have hJB : J≤B := h.base.length ▸ h.base.bounded.scalar polyLength
  have hStep : ∀ j<J,∀ W : Registers Scalar Buffer,
      W.scalar jetDegree=j → W.scalar jetRem=J-j → W.scalar one=1 →
      BoundedLanguage.Bounded B W → P j W →
      ∃ N u,u≤cost ∧ Run B (jetTableStep Q g R t.val E) W N u ∧
        N.scalar jetDegree=j ∧ N.scalar jetRem=J-j ∧ N.scalar one=1 ∧
        P (j+1) ((N.setScalar jetDegree (j+1)).setScalar jetRem (J-(j+1))) := by
    intro j hj W hWj hWr _ _ hWP
    let j' : Fin J := ⟨j,hj⟩
    obtain ⟨N,u,hu,hN,hNI,hNT,hNd,hNF⟩ := jetTableStep_run C t j' W hWP.1 hWj hWP.2.1
    let X := (N.setScalar jetDegree (j+1)).setScalar jetRem (J-(j+1))
    have hXb : BoundedLanguage.Bounded B X := (hNI.base.bounded.setScalar jetDegree (j+1) (by omega)).setScalar jetRem (J-(j+1)) (by omega)
    have hXI := hNI.reframe hXb ((baseSet (j+1) (by decide : jetDegree∉baseScalars)).trans (baseSet (J-(j+1)) (by decide : jetRem∉baseScalars))) rfl
    have hSup : jetTableStepCost C R t J j'.val≤cost := by
      dsimp only [cost]
      exact Finset.le_sup (f:=fun i : Fin J => jetTableStepCost C R t J i.val) (mem_univ j')
    have hu' : u≤cost := le_trans hu hSup
    refine ⟨N,u,hu',hN,hNd,(hNF.scalar jetRem (by decide)).trans hWr,hNI.base.one',⟨hXI,?_,?_⟩⟩
    · change FilledPrefix (jetTableValue C R p J) (t.val*J+(j+1)) (N.array jets)
      simpa only [LabelExpression.tableIndex, j',Nat.add_assoc] using hNT
    · refine ⟨?_,fun a h1 h2 h3 => (hNF.array a h1 h2 h3).trans (hWP.2.2.array a h1 h2 h3)⟩
      intro s hs
      have h1 : s≠jetDegree := fun he => (show ¬109<jetDegree.val by decide) (he ▸ hs)
      have h2 : s≠jetRem := fun he => (show ¬109<jetRem.val by decide) (he ▸ hs)
      change X.scalar s=M.scalar s
      dsimp only [X]
      rw [Registers.scalar_set_ne _ h2,Registers.scalar_set_ne _ h1,hNF.scalar s (by omega)]
      exact hWP.2.2.scalar s hs
  obtain ⟨N,u,hu,hN,_,_,_,hNP⟩ := forRange_run jetDegree jetRem one (by decide) (by decide) (by decide)
    (jetTableStep Q g R t.val E) B J cost hJB P hStep V 0 (Nat.zero_le _) hVD (by simpa using hVR) hVI.base.one' hVb hStart
  refine ⟨N,setManyCost jetRowSetup+u,by unfold jetRowCost; dsimp only [cost] at hu; simp only [Nat.sub_zero] at hu; omega,Run.seq hV hN,hNP.1,?_,hNP.2.2⟩
  simpa [Nat.succ_mul] using hNP.2.1

def jetTable (Q g R E : ℕ) : Stmt Scalar Buffer :=
  unroll Q (fun t => jetRow Q g R t.val E)

noncomputable def jetTableCost {d k Q g b : ℕ} (C : Context d k Q g b) (R J : ℕ) : ℕ :=
  ((univ : Finset (Fin Q)).sup (fun t => jetRowCost C R t J))*Q+1

theorem jetTable_run {d k Q g b R p J B : ℕ} [Fact p.Prime] (C : Context d k Q g b)
    (M : Registers Scalar Buffer) (h : JetInput C R p J B M) (hT : (M.array jets).length=Q*J) :
    ∃ N u,u≤jetTableCost C R J ∧ Run B (jetTable Q g R (exceptionalModes (Fin g) Q R).card) M N u ∧
      JetInput C R p J B N ∧ ArraySpec (jetTableValue C R p J) (N.array jets) ∧ JetRowFrame M N := by
  let E := (exceptionalModes (Fin g) Q R).card
  let cost := (univ : Finset (Fin Q)).sup (fun t => jetRowCost C R t J)
  let P (i : ℕ) (N : Registers Scalar Buffer) : Prop :=
    JetInput C R p J B N ∧ FilledPrefix (jetTableValue C R p J) (i*J) (N.array jets) ∧ JetRowFrame M N
  have hStart : P 0 M := ⟨h,⟨hT,fun i hi => by simp at hi⟩,⟨fun _ _ => rfl,fun _ _ _ _ => rfl⟩⟩
  have hStep (t : Fin Q) (V : Registers Scalar Buffer) (_hV : BoundedLanguage.Bounded B V) (hP : P t.val V) :
      ∃ N u,u≤cost ∧ Run B (jetRow Q g R t.val E) V N u ∧ BoundedLanguage.Bounded B N ∧ P (t.val+1) N := by
    obtain ⟨N,u,hu,hN,hNI,hNT,hNF⟩ := jetRow_run C t V hP.1 hP.2.1
    exact ⟨N,u,hu.trans (le_sup (f:=fun t => jetRowCost C R t J) (mem_univ t)),hN,hNI.base.bounded,
      ⟨hNI,hNT,⟨fun s hs => (hNF.scalar s hs).trans (hP.2.2.scalar s hs),
        fun a h1 h2 h3 => (hNF.array a h1 h2 h3).trans (hP.2.2.array a h1 h2 h3)⟩⟩⟩
  obtain ⟨N,u,hu,hN,_,hNP⟩ := unroll_run Q (fun t => jetRow Q g R t.val E) B cost P hStep M h.base.bounded hStart
  exact ⟨N,u,hu,hN,hNP.1,⟨hNP.2.1.length,fun i => hNP.2.1.value i i.isLt⟩,hNP.2.2⟩

end TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters
