module

public import TruthMines.Core.Complexity.SubexponentialSAT.RegisterCarry

/-! Compose the bounded-weight carry with any actual register program
that acts on the current mask and preserves the enumeration controls.
The proof visits each valid mask exactly once, with overhead linear in
the number of valid words and polynomial in their length. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.RegisterCarry

open FiniteStackTM2.Structured

variable {S A : Type} [DecidableEq S] [DecidableEq A]

/-- The length is stored outside the five mutable scan roles. -/
def prepare (r : Roles S) (len : S) (hne : len ≠ r 1) : RegCmd S A :=
  .seq (.clear (r 0)) (.seq (.copy len (r 1) hne)
    (.seq (.clear (r 3)) (.clear (r 4))))

def nextMask (r : Roles S) (a : A) (len : S) (hne : len ≠ r 1) : RegCmd S A :=
  .seq (prepare r len hne) (scan r a)

def visit (r : Roles S) (a : A) (len : S) (hne : len ≠ r 1) (body : RegCmd S A) : RegCmd S A :=
  .whileNonzero (r 4) (.seq body (nextMask r a len hne))

/-- The private enumeration controls, separate from the payload
program and its invariant. -/
structure ReadyMask (r : Roles S) (a : A) (len : S) (D R : ℕ)
    (xs : List Bool) (M : Registers S A) : Prop where
  length_word : xs.length = D
  bounded_weight : xs.count true ≤ R
  array_bits : M.array a = xs.map Bool.toNat
  length_reg : M.scalar len = D
  index_bound : M.scalar (r 0) ≤ D
  remaining_zero : M.scalar (r 1) = 0
  free_capacity : M.scalar (r 2) = R-xs.count true
  cell_bound : M.scalar (r 3) ≤ 1
  running : M.scalar (r 4) = 1

def SamePayload (r : Roles S) (a : A) (M N : Registers S A) : Prop :=
  (∀ q : S, (∀ i, r i ≠ q) → N.scalar q = M.scalar q) ∧
  (∀ b : A, a ≠ b → N.array b = M.array b)

omit [DecidableEq S] [DecidableEq A] in
theorem nextMask_not_writesScalar (r : Roles S) (a : A) (len q : S)
    (hne : len ≠ r 1) (hq : ∀ i, r i ≠ q) :
    ¬(nextMask r a len hne).writesScalar q := by
  simp [nextMask,prepare,RegCmd.writesScalar,hq,scan_not_writesScalar r a q hq]

omit [DecidableEq S] [DecidableEq A] in
theorem nextMask_not_writesArray (r : Roles S) (a b : A) (len : S)
    (hne : len ≠ r 1) (h : a ≠ b) : ¬(nextMask r a len hne).writesArray b := by
  simp [nextMask,prepare,RegCmd.writesArray,scan_not_writesArray r a b h]

theorem nextMask_samePayload {r : Roles S} {a : A} {len : S} {hne : len ≠ r 1}
    {M N : Registers S A} {t : ℕ} (h : RegExec (nextMask r a len hne) M N t) :
    SamePayload r a M N :=
  ⟨fun q hq => h.scalar_preserved q (nextMask_not_writesScalar r a len q hne hq),
    fun b hb => h.array_preserved b (nextMask_not_writesArray r a b len hne hb)⟩

omit [DecidableEq A] in
private theorem role_set_ne (M : Registers S A) (r : Roles S) {i j : Fin 5}
    (h : i ≠ j) (v : ℕ) : (M.setScalar (r j) v).scalar (r i) = M.scalar (r i) :=
  Registers.scalar_set_ne _ (role_ne r h) _

attribute [local simp] role_set_ne

private theorem prepare_exec (r : Roles S) (a : A) (len : S)
    (hne : ∀ i, r i ≠ len) (D R : ℕ) (xs : List Bool) (M : Registers S A)
    (h : ReadyMask r a len D R xs M) :
    ∃ N t, t ≤ 10*(D+3) ∧ RegExec (prepare r len (Ne.symm (hne 1))) M N t ∧
      N.array a = xs.map Bool.toNat ∧ N.scalar (r 0) = 0 ∧ N.scalar (r 1) = D ∧
      N.scalar (r 2) = R-xs.count true ∧ N.scalar (r 3) = 0 ∧ N.scalar (r 4) = 0 := by
  let M₁ := M.setScalar (r 0) 0
  have h₁ := RegExec.clear M (r 0)
  have h₂ := RegExec.copy M₁ len (r 1) (Ne.symm (hne 1))
  have h2src : M₁.scalar len = D := by
    rw [Registers.scalar_set_ne _ (Ne.symm (hne 0)),h.length_reg]
  have h2dst : M₁.scalar (r 1) = 0 := by simp [M₁,h.remaining_zero]
  rw [h2src,h2dst] at h₂
  let M₂ := M₁.setScalar (r 1) D
  let M₃ := M₂.setScalar (r 3) 0
  let N := M₃.setScalar (r 4) 0
  have h₃ := RegExec.clear M₂ (r 3)
  have h3c : M₂.scalar (r 3) = M.scalar (r 3) := by simp [M₂,M₁]
  rw [h3c] at h₃
  have h₄ := RegExec.clear M₃ (r 4)
  have h4c : M₃.scalar (r 4) = 1 := by simp [M₃,M₂,M₁,h.running]
  rw [h4c] at h₄
  have hh := RegExec.seq h₁ (RegExec.seq h₂ (RegExec.seq h₃ h₄))
  have hi := h.index_bound
  have hc := h.cell_bound
  refine ⟨N,_,by omega,hh,?_ ,?_ ,?_ ,?_ ,?_ ,?_⟩
  · simp [N,M₃,M₂,M₁,h.array_bits]
  · simp [N,M₃,M₂,M₁]
  · simp [N,M₃,M₂,M₁]
  · simp [N,M₃,M₂,M₁,h.free_capacity]
  · simp [N,M₃,M₂,M₁]
  · simp [N]

/-- Quantitative next-mask routine; on exhaustion, the success marker
is zero, and otherwise the next state is a valid ready mask. -/
theorem nextMask_exec (r : Roles S) (a : A) (len : S)
    (hne : ∀ i, r i ≠ len) (D R : ℕ) (xs : List Bool) (M : Registers S A)
    (h : ReadyMask r a len D R xs M) :
    ∃ N t, t ≤ 120*(D+4)*(D+1) ∧
      RegExec (nextMask r a len (Ne.symm (hne 1))) M N t ∧
      SamePayload r a M N ∧
      match sparseSuccessor (R-xs.count true) xs with
      | none => N.scalar (r 4) = 0
      | some (ys,_) => ReadyMask r a len D R ys N := by
  obtain ⟨P,n,hn,h₁,hAp,hip,hrp,hfp,hcp,hzp⟩ := prepare_exec r a len hne D R xs M h
  obtain ⟨N,m,hm,h₂,hAn,hrn,hfn,hzn,hin,hcn⟩ := scan_exec r a P [] xs D
    (by simp [h.length_word]) (by simpa using hAp) (by simpa using hip)
    (hrp.trans h.length_word.symm) (by omega) hzp
  rw [hfp] at hAn hfn hzn
  have hh : RegExec (nextMask r a len (Ne.symm (hne 1))) M N (n+m) := RegExec.seq h₁ h₂
  have hf := nextMask_samePayload hh
  rw [h.length_word] at hm
  refine ⟨N,n+m,?_,hh,hf,?_⟩
  · have hnb : n ≤ 19*(D+4)*(D+1) :=
      hn.trans ((by omega : 10*(D+3) ≤ 19*(D+4)).trans (Nat.le_mul_of_pos_right _ (by omega)))
    calc
      _ ≤ 19*(D+4)*(D+1)+101*(D+4)*(D+1) := Nat.add_le_add hnb hm
      _ = _ := by ring
  · cases he : sparseSuccessor (R-xs.count true) xs with
    | none => simpa [carryResult,he] using hzn
    | some pair =>
      rcases pair with ⟨ys,k⟩
      obtain ⟨hl,hc,_⟩ := sparseSuccessor_count he
      rw [Nat.add_sub_of_le h.bounded_weight] at hc
      refine ⟨hl.trans h.length_word,by omega,?_ ,?_ ,hin,hrn,?_ ,hcn,?_⟩
      · simpa [carryResult,he] using hAn
      · exact (hf.1 len hne).trans h.length_reg
      · have hh : N.scalar (r 2) = k := by simpa [carryResult,he] using hfn
        omega
      · simpa [carryResult,he] using hzn

/-- Executing a disjoint payload program leaves the mask and all
enumeration controls untouched. -/
theorem ReadyMask.afterBody {r : Roles S} {a : A} {len : S} {D R : ℕ}
    {xs : List Bool} {M N : Registers S A} {body : RegCmd S A} {t : ℕ}
    (h : ReadyMask r a len D R xs M) (hb : RegExec body M N t)
    (hroles : ∀ i, ¬body.writesScalar (r i)) (hlen : ¬body.writesScalar len)
    (ha : ¬body.writesArray a) : ReadyMask r a len D R xs N := by
  have hs (i : Fin 5) := hb.scalar_preserved (r i) (hroles i)
  exact ⟨h.length_word,h.bounded_weight,(hb.array_preserved a ha).trans h.array_bits,
    (hb.scalar_preserved len hlen).trans h.length_reg,(hs 0).symm ▸ h.index_bound,
    (hs 1).trans h.remaining_zero,(hs 2).trans h.free_capacity,
    (hs 3).symm ▸ h.cell_bound,(hs 4).trans h.running⟩

/-- A genuine register execution visits the entire sparse trace. An
arbitrary payload invariant may remember the masks already processed
(in reverse order); its stability requirement is only under changes
of the private enumeration controls. -/
theorem visit_exec (r : Roles S) (a : A) (len : S) (hne : ∀ i, r i ≠ len)
    (D R B : ℕ) (body : RegCmd S A) (P : List (List Bool) → Registers S A → Prop)
    (hroles : ∀ i, ¬body.writesScalar (r i)) (hlen : ¬body.writesScalar len)
    (ha : ¬body.writesArray a)
    (hstable : ∀ h M N, SamePayload r a M N → P h M → P h N)
    (hbody : ∀ h xs M, ReadyMask r a len D R xs M → P h M →
      ∃ N t, t ≤ B ∧ RegExec body M N t ∧ P (xs::h) N)
    {xs : List Bool} {l : List (List Bool)} (ht : SparseTrace R xs l)
    (hist : List (List Bool)) (M : Registers S A)
    (hM : ReadyMask r a len D R xs M) (hP : P hist M) :
    ∃ N t, t ≤ (B+120*(D+4)*(D+1)+1)*l.length+1 ∧
      RegExec (visit r a len (Ne.symm (hne 1)) body) M N t ∧
      P (l.reverse++hist) N := by
  induction ht generalizing hist M with
  | @last xs hs =>
    obtain ⟨U,n,hn,h₁,hU⟩ := hbody hist xs M hM hP
    have hMU := hM.afterBody h₁ hroles hlen ha
    obtain ⟨N,m,hm,h₂,hpayload,hN⟩ := nextMask_exec r a len hne D R xs U hMU
    rw [hs] at hN
    refine ⟨N,1+(n+m)+1,?_ ,RegExec.whileTrue (by rw [hM.running]; decide)
      (RegExec.seq h₁ h₂) (RegExec.whileFalse hN),?_⟩
    · simp only [List.length_singleton,Nat.mul_one]
      omega
    · simpa using hstable (xs::hist) U N hpayload hU
  | @next xs ys k tail hs ht ih =>
    obtain ⟨U,n,hn,h₁,hU⟩ := hbody hist xs M hM hP
    have hMU := hM.afterBody h₁ hroles hlen ha
    obtain ⟨V,m,hm,h₂,hpayload,hV⟩ := nextMask_exec r a len hne D R xs U hMU
    rw [hs] at hV
    obtain ⟨N,t,htb,h₃,hN⟩ := ih (xs::hist) V hV (hstable _ _ _ hpayload hU)
    refine ⟨N,1+(n+m)+t,?_ ,RegExec.whileTrue (by rw [hM.running]; decide)
      (RegExec.seq h₁ h₂) h₃,?_⟩
    · rw [List.length_cons,Nat.mul_succ]
      omega
    · simpa [List.reverse_cons,List.append_assoc] using hN

/-- Complete bounded-weight enumeration from the all-zero mask. The
bound counts valid masks, rather than all binary words of length D. -/
theorem visit_all_masks (r : Roles S) (a : A) (len : S) (hne : ∀ i, r i ≠ len)
    (D R B : ℕ) (body : RegCmd S A) (P : List (List Bool) → Registers S A → Prop)
    (hroles : ∀ i, ¬body.writesScalar (r i)) (hlen : ¬body.writesScalar len)
    (ha : ¬body.writesArray a)
    (hstable : ∀ h M N, SamePayload r a M N → P h M → P h N)
    (hbody : ∀ h xs M, ReadyMask r a len D R xs M → P h M →
      ∃ N t, t ≤ B ∧ RegExec body M N t ∧ P (xs::h) N)
    (M : Registers S A) (hM : ReadyMask r a len D R (List.replicate D false) M)
    (hP : P [] M) :
    ∃ (N : Registers S A) (l : List (List Bool)) (t : ℕ), l.Nodup ∧ l.toFinset = validWords D R ∧
      t ≤ (B+120*(D+4)*(D+1)+1)*(replayMasks D R).card+1 ∧
      RegExec (visit r a len (Ne.symm (hne 1)) body) M N t ∧ P l.reverse N := by
  obtain ⟨l,ht,hnd,hset,hcnt⟩ := exists_complete_sparseTrace D R
  obtain ⟨N,t,htb,he,hN⟩ := visit_exec r a len hne D R B body P hroles hlen ha
    hstable hbody ht [] M hM hP
  exact ⟨N,l,t,hnd,hset,htb.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hcnt) _),
    he,by simpa using hN⟩

end TruthMines.Core.Complexity.SubexponentialSAT.RegisterCarry
