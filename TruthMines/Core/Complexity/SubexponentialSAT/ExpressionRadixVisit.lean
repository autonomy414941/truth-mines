module

public import TruthMines.Core.Complexity.SubexponentialSAT.RadixVisit
public import TruthMines.Core.Complexity.SubexponentialSAT.ExpressionProgramFrames

/-! Exact radix enumeration with compound-expression and ordinary
bounded-instruction payloads in the same logical register file. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.RadixMachine

open FiniteStackTM2.Structured BoundedLanguage BoundedLanguage.Expression

variable {S A : Type} [DecidableEq S] [DecidableEq A]

def visitExpr (r : Roles S) (a : A) (len : S) (hne : len≠r 1) (body : Stmt S A) : Stmt S A :=
  .whileNonzero (r 4) (.seq body (.primitive (next r a len hne)))

theorem Ready.afterExprBody {r : Roles S} {a : A} {len : S} {B q D R : ℕ} {xs : List ℕ}
    {M N : Registers S A} {body : Stmt S A} {t : ℕ}
    (h : Ready r a len B q D R xs M) (he : Run B body M N t) (hN : Bounded B N)
    (hs : ∀ i : Fin 9, ¬body.writesScalar (r i)) (hl : ¬body.writesScalar len)
    (ha : ¬body.writesArray a) : Ready r a len B q D R xs N :=
  ⟨⟨hN,(he.array_preserved a ha).trans h.data.digits,
    (he.scalar_preserved _ (hs 2)).trans h.data.free,(he.scalar_preserved _ (hs 4)).trans h.data.done,
    (he.scalar_preserved _ (hs 5)).trans h.data.radix,(he.scalar_preserved _ (hs 6)).trans h.data.one,
    h.data.valid,h.data.capacity⟩,h.length,(he.scalar_preserved len hl).trans h.length_reg,h.weight⟩

theorem visitExpr_run (r : Roles S) (a : A) (len : S) (hne : ∀ i : Fin 9,r i≠len)
    (B q D R cost : ℕ) (hq : 1<q) (hDB : D≤B)
    (body : Stmt S A) (P : List (List ℕ)→Registers S A→Prop)
    (hroles : ∀ i : Fin 9, ¬body.writesScalar (r i)) (hlen : ¬body.writesScalar len)
    (ha : ¬body.writesArray a)
    (hstable : ∀ hist M N, SamePayload r a M N → Bounded B N → P hist M → P hist N)
    (hbody : ∀ hist xs M, Ready r a len B q D R xs M → P hist M →
      ∃ N t, t≤cost ∧ Run B body M N t ∧ Bounded B N ∧ P (xs::hist) N)
    {xs : List ℕ} {l : List (List ℕ)} (ht : RadixTrace q R xs l)
    (hist : List (List ℕ)) (M : Registers S A) (hM : Ready r a len B q D R xs M) (hP : P hist M) :
    ∃ N t, t≤(cost+13*D+5)*l.length+1 ∧
      Run B (visitExpr r a len (hne 1).symm body) M N t ∧
      Bounded B N ∧ P (l.reverse++hist) N := by
  induction ht generalizing hist M with
  | @last xs hs =>
    obtain ⟨U,n,hn,h₁,hUb,hU⟩ := hbody hist xs M hM hP
    have hMU := hM.afterExprBody h₁ hUb hroles hlen ha
    obtain ⟨N,m,hm,h₂,hN⟩ := next_exec r a len hne U B q D R hq hDB xs hMU.length hMU.length_reg hMU.weight hMU.data
    rw [hs] at hN
    have hrun : 0<M.scalar (r 4) := by simp [hM.data.done]
    have hstop : N.scalar (r 4)=0 := hN.done
    refine ⟨N,1+(n+m)+1,by simp; omega,Run.whileTrue hrun
      (Run.seq h₁ (Run.primitive h₂ hN.bounded)) (Run.whileFalse hstop),hN.bounded,?_⟩
    simpa using hstable (xs::hist) U N (next_samePayload h₂) hN.bounded hU
  | @next xs ys f tail hs ht ih =>
    obtain ⟨U,n,hn,h₁,hUb,hU⟩ := hbody hist xs M hM hP
    have hMU := hM.afterExprBody h₁ hUb hroles hlen ha
    obtain ⟨V,m,hm,h₂,hV⟩ := next_exec r a len hne U B q D R hq hDB xs hMU.length hMU.length_reg hMU.weight hMU.data
    rw [hs] at hV
    have hh := radixSuccessor_correct q hq xs hMU.data.valid (R-radixWeight xs)
    rw [hs,Nat.add_sub_of_le hMU.weight] at hh
    obtain ⟨_,hl,hw,_,_⟩ := hh
    have he : f=R-radixWeight ys := by omega
    have hpayload := next_samePayload h₂
    have hReady : Ready r a len B q D R ys V := by
      refine ⟨?_,hl.trans hMU.length,(hpayload.1 len hne).trans hMU.length_reg,by omega⟩
      simpa [he] using hV
    obtain ⟨N,t,htb,h₃,hNb,hN⟩ := ih (xs::hist) V hReady (hstable _ _ _ hpayload hV.bounded hU)
    have hrun : 0<M.scalar (r 4) := by simp [hM.data.done]
    refine ⟨N,1+(n+m)+t,?_,Run.whileTrue hrun
      (Run.seq h₁ (Run.primitive h₂ hV.bounded)) h₃,hNb,?_⟩
    · rw [List.length_cons,Nat.mul_succ]; omega
    · simpa [List.reverse_cons,List.append_assoc] using hN

theorem visitExpr_all (r : Roles S) (a : A) (len : S) (hne : ∀ i : Fin 9,r i≠len)
    (B q D R cost : ℕ) (hq : 1<q) (hDB : D≤B)
    (body : Stmt S A) (P : List (List ℕ)→Registers S A→Prop)
    (hroles : ∀ i : Fin 9, ¬body.writesScalar (r i)) (hlen : ¬body.writesScalar len)
    (ha : ¬body.writesArray a)
    (hstable : ∀ hist M N, SamePayload r a M N → Bounded B N → P hist M → P hist N)
    (hbody : ∀ hist xs M, Ready r a len B q D R xs M → P hist M →
      ∃ N t, t≤cost ∧ Run B body M N t ∧ Bounded B N ∧ P (xs::hist) N)
    (M : Registers S A) (hM : Ready r a len B q D R (List.replicate D 0) M) (hP : P [] M) :
    ∃ (N : Registers S A) (l : List (List ℕ)) (t : ℕ), l.Nodup ∧ l.toFinset=validRadixWords q D R ∧
      t≤(cost+13*D+5)*(validRadixWords q D R).card+1 ∧
      Run B (visitExpr r a len (hne 1).symm body) M N t ∧ Bounded B N ∧ P l.reverse N := by
  obtain ⟨l,ht,hnd,hset,hl⟩ := exists_complete_radixTrace q D R hq
  obtain ⟨N,t,htb,he,hN,hPN⟩ := visitExpr_run r a len hne B q D R cost hq hDB body P hroles hlen ha
    hstable hbody ht [] M hM hP
  exact ⟨N,l,t,hnd,hset,by rwa [hl] at htb,he,hN,by simpa using hPN⟩

end TruthMines.Core.Complexity.SubexponentialSAT.RadixMachine
