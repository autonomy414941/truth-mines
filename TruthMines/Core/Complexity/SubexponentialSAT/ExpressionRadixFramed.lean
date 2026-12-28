module

public import TruthMines.Core.Complexity.SubexponentialSAT.ExpressionRadixVisit

/-! The semantic-frame version of the same complete radix traversal.
The payload proof itself retains the actual cursor state; no
syntactic over-approximation of its write set is needed. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.RadixMachine

open Finset FiniteStackTM2.Structured BoundedLanguage BoundedLanguage.Expression

variable {S A : Type} [DecidableEq S] [DecidableEq A]

theorem visitExpr_run_framed (r : Roles S) (a : A) (len : S) (hne : ∀ i : Fin 9,r i≠len)
    (B q D R cost : ℕ) (hq : 1<q) (hDB : D≤B)
    (body : Stmt S A) (P : List (List ℕ)→Registers S A→Prop)
    (hstable : ∀ hist M N, SamePayload r a M N → Bounded B N → P hist M → P hist N)
    (hbody : ∀ hist xs M, Ready r a len B q D R xs M → P hist M →
      ∃ N t, t≤cost ∧ Run B body M N t ∧ Ready r a len B q D R xs N ∧ P (xs::hist) N)
    {xs : List ℕ} {l : List (List ℕ)} (ht : RadixTrace q R xs l)
    (hist : List (List ℕ)) (M : Registers S A) (hM : Ready r a len B q D R xs M) (hP : P hist M) :
    ∃ N t, t≤(cost+13*D+5)*l.length+1 ∧
      Run B (visitExpr r a len (hne 1).symm body) M N t ∧
      Bounded B N ∧ P (l.reverse++hist) N := by
  induction ht generalizing hist M with
  | @last xs hs =>
    obtain ⟨U,n,hn,h₁,hMU,hU⟩ := hbody hist xs M hM hP
    obtain ⟨N,m,hm,h₂,hN⟩ := next_exec r a len hne U B q D R hq hDB xs hMU.length hMU.length_reg hMU.weight hMU.data
    rw [hs] at hN
    have hrun : 0<M.scalar (r 4) := by simp [hM.data.done]
    have hstop : N.scalar (r 4)=0 := hN.done
    refine ⟨N,1+(n+m)+1,by simp; omega,Run.whileTrue hrun
      (Run.seq h₁ (Run.primitive h₂ hN.bounded)) (Run.whileFalse hstop),hN.bounded,?_⟩
    simpa using hstable (xs::hist) U N (next_samePayload h₂) hN.bounded hU
  | @next xs ys f tail hs ht ih =>
    obtain ⟨U,n,hn,h₁,hMU,hU⟩ := hbody hist xs M hM hP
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

theorem visitExpr_all_framed (r : Roles S) (a : A) (len : S) (hne : ∀ i : Fin 9,r i≠len)
    (B q D R cost : ℕ) (hq : 1<q) (hDB : D≤B)
    (body : Stmt S A) (P : List (List ℕ)→Registers S A→Prop)
    (hstable : ∀ hist M N, SamePayload r a M N → Bounded B N → P hist M → P hist N)
    (hbody : ∀ hist xs M, Ready r a len B q D R xs M → P hist M →
      ∃ N t, t≤cost ∧ Run B body M N t ∧ Ready r a len B q D R xs N ∧ P (xs::hist) N)
    (M : Registers S A) (hM : Ready r a len B q D R (List.replicate D 0) M) (hP : P [] M) :
    ∃ (N : Registers S A) (l : List (List ℕ)) (t : ℕ), l.Nodup ∧ l.toFinset=validRadixWords q D R ∧
      t≤(cost+13*D+5)*(validRadixWords q D R).card+1 ∧
      Run B (visitExpr r a len (hne 1).symm body) M N t ∧ Bounded B N ∧ P l.reverse N := by
  obtain ⟨l,ht,hnd,hset,hl⟩ := exists_complete_radixTrace q D R hq
  obtain ⟨N,t,htb,he,hN,hPN⟩ := visitExpr_run_framed r a len hne B q D R cost hq hDB body P
    hstable hbody ht [] M hM hP
  exact ⟨N,l,t,hnd,hset,by rwa [hl] at htb,he,hN,by simpa using hPN⟩

end TruthMines.Core.Complexity.SubexponentialSAT.RadixMachine
