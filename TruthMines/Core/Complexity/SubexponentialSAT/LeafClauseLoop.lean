module

public import TruthMines.Core.Complexity.SubexponentialSAT.LeafClauseStep

/-! Full rectangular clause product and its exact scale exponent. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters

open Finset Sparsification FiniteStackTM2.Structured BoundedLanguage.Expression RegisterBinary ModularPolynomial
open scoped BigOperators Polynomial Classical

def prefixSlots (K i : ℕ) : Finset (Fin K) := univ.filter (fun w : Fin K => w.val < i)

theorem prefixSlots_zero (K : ℕ) : prefixSlots K 0=∅ := by ext w; simp [prefixSlots]
theorem prefixSlots_full (K : ℕ) : prefixSlots K K=univ := by ext w; simp [prefixSlots]
theorem prefixSlots_succ {K i : ℕ} (hi : i<K) :
    prefixSlots K (i+1)=insert ⟨i,hi⟩ (prefixSlots K i) := by
  ext w
  simp only [prefixSlots,mem_filter,mem_univ,true_and,mem_insert]
  constructor
  · intro h
    by_cases he : w.val=i
    · exact Or.inl (Fin.ext he)
    · exact Or.inr (by omega)
  · rintro (rfl|h)
    · exact Nat.lt_succ_self _
    · omega

theorem prefixProduct_succ {K i : ℕ} (hi : i<K) {p : ℕ} (f : Fin K→Polynomial (ZMod p)) :
    (∏ w∈prefixSlots K (i+1),f w)=(∏ w∈prefixSlots K i,f w)*f ⟨i,hi⟩ := by
  rw [prefixSlots_succ hi,prod_insert (by simp [prefixSlots]),mul_comm]

theorem prefixCount_succ {K i : ℕ} (hi : i<K) (q : Fin K→Prop) [DecidablePred q] :
    ((prefixSlots K (i+1)).filter q).card=((prefixSlots K i).filter q).card+
      (if q ⟨i,hi⟩ then 1 else 0) := by
  rw [prefixSlots_succ hi,filter_insert]
  split
  · rw [card_insert_of_notMem]
    simp [prefixSlots]
  · simp

noncomputable def clausePrefix {d k Q g b R : ℕ} {C : Context d k Q g b} (G : GroupContext C R)
    (p : ℕ) (c : Fin ((clauseBase (2*d))^k)) (i : ℕ) : Polynomial (ZMod p) :=
  ∏ w∈prefixSlots ((clauseBase (2*d))^k*(2*d)) i,
    rectLiteralFactor C.hd C.G C.hw ((localScale (α:=Fin g) (Q:=Q) R : ℕ) : ZMod p) (G.shift p) c w

noncomputable def clausePower {d k Q g b R : ℕ} {C : Context d k Q g b} (_G : GroupContext C R)
    (p : ℕ) (c : Fin ((clauseBase (2*d))^k)) (i : ℕ) : ZMod p :=
  ((localScale (α:=Fin g) (Q:=Q) R : ℕ) : ZMod p)^
    ((prefixSlots ((clauseBase (2*d))^k*(2*d)) i).filter (inClause C.hd C.G c)).card

theorem clausePower_succ {d k Q g b R p i : ℕ} {C : Context d k Q g b} (G : GroupContext C R)
    (c : Fin ((clauseBase (2*d))^k)) (h : i<(clauseBase (2*d))^k*(2*d)) :
    clausePower G p c (i+1)=
      if inClause C.hd C.G c ⟨i,h⟩ then clausePower G p c i*((localScale (α:=Fin g) (Q:=Q) R : ℕ) : ZMod p)
      else clausePower G p c i := by
  unfold clausePower
  rw [prefixCount_succ h]
  by_cases hi : inClause C.hd C.G c ⟨i,h⟩ <;> simp [hi,pow_succ]

structure ClauseLoopFrame (M N : Registers Scalar Buffer) : Prop where
  scalar : ∀ s,s≠slot→s≠slotRem→s≠selected→s≠scalePower→s∉LiteralPolynomialMachine.changed literalRoles→
    (∀ j : Fin 12,mulRoles j≠s)→N.scalar s=M.scalar s
  array : ∀ a,a≠shifted→a≠literal→a≠clauseProduct→a≠polyScratch→N.array a=M.array a

def clauseLoop (Q g R t E : ℕ) : Stmt Scalar Buffer :=
  BoundedLanguage.Expression.forRange slot slotRem one (clauseStep Q g R t E)

theorem clauseLoop_run {d k Q g b R p J B : ℕ} [Fact p.Prime] (C : Context d k Q g b)
    (G : GroupContext C R) (c : Fin ((clauseBase (2*d))^k)) (M : Registers Scalar Buffer)
    (h : ClauseState C G p J B c 1 1 M) (hI : M.scalar slot=0)
    (hR : M.scalar slotRem=(clauseBase (2*d))^k*(2*d)) :
    let K := (clauseBase (2*d))^k*(2*d)
    let E := (exceptionalModes (Fin g) Q R).card
    ∃ N u,u≤(clauseStepCost Q g R G.t.val E K J+9)*K+1 ∧
      Run B (clauseLoop Q g R G.t.val E) M N u ∧
      ClauseState C G p J B c (clausePrefix G p c K) (clausePower G p c K) N ∧
      ClauseLoopFrame M N := by
  dsimp only
  let K := (clauseBase (2*d))^k*(2*d)
  let E := (exceptionalModes (Fin g) Q R).card
  let I (i : ℕ) (N : Registers Scalar Buffer) : Prop :=
    ClauseState C G p J B c (clausePrefix G p c i) (clausePower G p c i) N ∧ ClauseLoopFrame M N
  have hKB : K≤B := by simpa only [K,←hR] using h.input.bounded.scalar slotRem
  have hStart : I 0 M := by
    refine ⟨?_,⟨fun _ _ _ _ _ _ _ => rfl,fun _ _ _ _ _ => rfl⟩⟩
    simpa [clausePrefix,clausePower,prefixSlots_zero] using h
  have hBody : ∀ i < K,∀ V : Registers Scalar Buffer,
      V.scalar slot=i → V.scalar slotRem=K-i → V.scalar one=1 →
      BoundedLanguage.Bounded B V → I i V →
      ∃ N u,u≤clauseStepCost Q g R G.t.val E K J ∧
        Run B (clauseStep Q g R G.t.val E) V N u ∧
        N.scalar slot=i ∧ N.scalar slotRem=K-i ∧ N.scalar one=1 ∧
        I (i+1) ((N.setScalar slot (i+1)).setScalar slotRem (K-(i+1))) := by
    intro i hi V hVi hVr _ _ hVI
    obtain ⟨N,u,hu,hN,hC,hNS,hNR,hF⟩ := clause_step_run C G c _ _ V ⟨i,hi⟩ hVI.1 hVi
    have hC' : ClauseState C G p J B c (clausePrefix G p c (i+1)) (clausePower G p c (i+1)) N := by
      rw [clausePower_succ G c hi]
      unfold clausePrefix
      rw [prefixProduct_succ hi]
      exact hC
    let W := (N.setScalar slot (i+1)).setScalar slotRem (K-(i+1))
    have hWI := hC'.input.reframe ((hC'.input.bounded.setScalar slot _ (by omega)).setScalar slotRem _ (by omega))
      ((static_set (i+1) (by decide : slot∉sourceScalars)).trans (static_set (K-(i+1)) (by decide)))
    refine ⟨N,u,hu,hN,hNS.trans hVi,hNR.trans hVr,hC'.input.one',⟨?_,?_⟩⟩
    · refine ⟨hWI,?_,hC'.acc,?_,fun a ha => (hC'.scratch a ha).reframe rfl⟩
      · simpa [W,Registers.scalar_set_ne _ (by decide : clause≠slot),Registers.scalar_set_ne _ (by decide : clause≠slotRem)] using hC'.clause'
      · simpa [W,Registers.scalar_set_ne _ (by decide : scalePower≠slot),Registers.scalar_set_ne _ (by decide : scalePower≠slotRem)] using hC'.power
    · refine ⟨?_,fun a h1 h2 h3 h4 => (hF.array a h1 h2 h3 h4).trans (hVI.2.array a h1 h2 h3 h4)⟩
      intro s hs hr h1 h2 h3 h4
      change W.scalar s=M.scalar s
      dsimp only [W]
      rw [Registers.scalar_set_ne _ hr,Registers.scalar_set_ne _ hs,hF.scalar s h1 h2 h3 h4]
      exact hVI.2.scalar s hs hr h1 h2 h3 h4
  obtain ⟨N,u,hu,hN,_,_,_,hNI⟩ := forRange_run slot slotRem one (by decide) (by decide) (by decide)
    (clauseStep Q g R G.t.val E) B K (clauseStepCost Q g R G.t.val E K J) hKB I hBody M 0 (Nat.zero_le _)
    hI (by simpa using hR) h.input.one' h.input.bounded hStart
  exact ⟨N,u,hu,hN,hNI⟩

end TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters
