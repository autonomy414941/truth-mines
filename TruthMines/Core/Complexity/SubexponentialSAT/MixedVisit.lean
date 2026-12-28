module

public import TruthMines.Core.Complexity.SubexponentialSAT.MixedMachine
public import TruthMines.Core.Complexity.SubexponentialSAT.RegisterVisit

/-! Bounded-weight replay with a mixed register/arithmetic payload.
The visit count is precisely bounded by the sparse masks. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.MixedMachine

open FiniteStackTM2.Structured RegisterCarry

variable {S A : Type} [DecidableEq S] [DecidableEq A]

def visit (r : Roles S) (a : A) (len : S) (hne : len ≠ r 1) (body : Program S A) : Program S A :=
  .whileNonzero (r 4) (.seq body (.register (nextMask r a len hne)))

theorem visit_exec (r : Roles S) (a : A) (len : S) (hne : ∀ i,r i ≠ len)
    (D R B U : ℕ) (body : Program S A) (P : List (List Bool) → Registers S A → Prop)
    (hstable : ∀ h M N,SamePayload r a M N → P h M → P h N)
    (hbody : ∀ h xs M,ReadyMask r a len D R xs M → P h M →
      ∃ N t,t≤U ∧ Run B body M N t ∧ ReadyMask r a len D R xs N ∧ P (xs::h) N)
    {xs : List Bool} {l : List (List Bool)} (ht : SparseTrace R xs l)
    (hist : List (List Bool)) (M : Registers S A)
    (hM : ReadyMask r a len D R xs M) (hP : P hist M) :
    ∃ N t,t≤(U+120*(D+4)*(D+1)+1)*l.length+1 ∧
      Run B (visit r a len (Ne.symm (hne 1)) body) M N t ∧ P (l.reverse++hist) N := by
  induction ht generalizing hist M with
  | @last xs hs =>
    obtain ⟨V,n,hn,h₁,hMV,hV⟩ := hbody hist xs M hM hP
    obtain ⟨N,m,hm,h₂,hpayload,hN⟩ := nextMask_exec r a len hne D R xs V hMV
    rw [hs] at hN
    refine ⟨N,1+(n+m)+1,?_,Run.whileTrue (by rw [hM.running]; decide)
      (Run.seq h₁ (Run.register h₂)) (Run.whileFalse hN),?_⟩
    · simp only [List.length_singleton,Nat.mul_one]
      omega
    · simpa using hstable (xs::hist) V N hpayload hV
  | @next xs ys k tail hs ht ih =>
    obtain ⟨U',n,hn,h₁,hMU,hU⟩ := hbody hist xs M hM hP
    obtain ⟨V,m,hm,h₂,hpayload,hV⟩ := nextMask_exec r a len hne D R xs U' hMU
    rw [hs] at hV
    obtain ⟨N,t,htb,h₃,hN⟩ := ih (xs::hist) V hV (hstable _ _ _ hpayload hU)
    refine ⟨N,1+(n+m)+t,?_,Run.whileTrue (by rw [hM.running]; decide)
      (Run.seq h₁ (Run.register h₂)) h₃,?_⟩
    · rw [List.length_cons,Nat.mul_succ]
      omega
    · simpa [List.reverse_cons,List.append_assoc] using hN

theorem visit_all_masks (r : Roles S) (a : A) (len : S) (hne : ∀ i,r i ≠ len)
    (D R B U : ℕ) (body : Program S A) (P : List (List Bool) → Registers S A → Prop)
    (hstable : ∀ h M N,SamePayload r a M N → P h M → P h N)
    (hbody : ∀ h xs M,ReadyMask r a len D R xs M → P h M →
      ∃ N t,t≤U ∧ Run B body M N t ∧ ReadyMask r a len D R xs N ∧ P (xs::h) N)
    (M : Registers S A) (hM : ReadyMask r a len D R (List.replicate D false) M) (hP : P [] M) :
    ∃ (N : Registers S A) (l : List (List Bool)) (t : ℕ),l.Nodup ∧ l.toFinset=validWords D R ∧
      t≤(U+120*(D+4)*(D+1)+1)*(replayMasks D R).card+1 ∧
      Run B (visit r a len (Ne.symm (hne 1)) body) M N t ∧ P l.reverse N := by
  obtain ⟨l,ht,hnd,hset,hcnt⟩ := exists_complete_sparseTrace D R
  obtain ⟨N,t,htb,he,hN⟩ := MixedMachine.visit_exec r a len hne D R B U body P hstable hbody ht [] M hM hP
  exact ⟨N,l,t,hnd,hset,htb.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hcnt) _),
    he,by simpa using hN⟩

end TruthMines.Core.Complexity.SubexponentialSAT.MixedMachine
