module

public import TruthMines.Core.Complexity.SubexponentialSAT.BoundedLoops
public import Mathlib.Data.Nat.Prime.Defs

/-! Actual trial division for the bounded prime search. The cutoff is
linear in the number of variables, so its quadratic elementary cost
is absorbed in the overall polynomial prefactor. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.TrialPrime

open FiniteStackTM2.Structured BoundedLanguage RegisterBinary

def noDivisor (p n : ℕ) : Prop := ∀ i : Fin n,p%(i.val+2)≠0
instance (p n : ℕ) : Decidable (noDivisor p n) := by unfold noDivisor; infer_instance

theorem noDivisor_zero (p : ℕ) : noDivisor p 0 := fun i => Fin.elim0 i

theorem noDivisor_succ (p n : ℕ) :
    noDivisor p (n+1) ↔ noDivisor p n ∧ p%(n+2)≠0 := by
  constructor
  · intro h
    exact ⟨fun i => h ⟨i.val,by omega⟩,h ⟨n,by omega⟩⟩
  · rintro ⟨h,hn⟩ i
    by_cases hi : i.val < n
    · exact h ⟨i.val,hi⟩
    · have he : i.val=n := by omega
      simpa [he] using hn

theorem prime_iff_noDivisor (p : ℕ) (hp : 2≤p) : p.Prime ↔ noDivisor p (p-2) := by
  rw [Nat.prime_def_lt']
  constructor
  · rintro ⟨_,h⟩ i
    intro he
    exact h (i.val+2) (by omega) (by have := i.isLt; omega) (Nat.dvd_iff_mod_eq_zero.mpr he)
  · intro h
    refine ⟨hp,?_⟩
    intro d hd hdp hdvd
    have hi : d-2 < p-2 := by omega
    have he := h ⟨d-2,hi⟩
    exact (by simpa [Nat.sub_add_cancel hd] using he : p%d≠0) (Nat.dvd_iff_mod_eq_zero.mp hdvd)

variable {S A : Type} [DecidableEq S] [DecidableEq A]

abbrev Roles (S : Type) := Fin 8 ↪ S
-- index, remaining, one, candidate p, two, trial divisor, remainder, flag

omit [DecidableEq S] in
theorem ne (r : Roles S) {i j : Fin 8} (h : i≠j) : r i≠r j := fun he => h (r.injective he)

omit [DecidableEq A] in
private theorem set_ne (r : Roles S) (M : Registers S A) {i j : Fin 8} (h : i≠j) (v : ℕ) :
    (M.setScalar (r j) v).scalar (r i)=M.scalar (r i) := Registers.scalar_set_ne _ (ne r h) _
attribute [local simp] set_ne

def step (r : Roles S) : BoundedLanguage.Cmd S A :=
  .seq (.assign .add (r 5) (r 0) (r 4)) (.seq (.assign .mod (r 6) (r 3) (r 5))
    (.ifNonzero (r 6) .skip (.const (r 7) 0)))

structure Data (r : Roles S) (M : Registers S A) (B p i : ℕ) : Prop where
  bounded : Bounded B M
  prime : M.scalar (r 3)=p
  one : M.scalar (r 2)=1
  two : M.scalar (r 4)=2
  flag : M.scalar (r 7)=(if noDivisor p i then 1 else 0)

omit [DecidableEq S] [DecidableEq A] in
theorem step_writesScalar (r : Roles S) (x : S) (h5 : r 5≠x) (h6 : r 6≠x) (h7 : r 7≠x) :
    ¬(step (A:=A) r).writesScalar x := by simp [step,BoundedLanguage.Cmd.writesScalar,h5,h6,h7]

omit [DecidableEq S] [DecidableEq A] in
theorem step_writesArray (r : Roles S) (a : A) : ¬(step (A:=A) r).writesArray a := by
  simp [step,BoundedLanguage.Cmd.writesArray]

theorem step_exec (r : Roles S) (M : Registers S A) (B p i : ℕ) (hi : i < p-2)
    (hI : M.scalar (r 0)=i) (h : Data r M B p i) :
    ∃ N,BoundedLanguage.Exec B (step r) M N 4 ∧ Data r N B p (i+1) := by
  let P := M.setScalar (r 5) (i+2)
  let Q := P.setScalar (r 6) (p%(i+2))
  have hpB : p≤B := h.prime ▸ h.bounded.scalar (r 3)
  have hP : Bounded B P := h.bounded.setScalar _ _ (by omega)
  have hQ : Bounded B Q := hP.setScalar _ _ ((Nat.mod_le _ _).trans hpB)
  have h₁ : BoundedLanguage.Exec B (.assign .add (r 5) (r 0) (r 4)) M P 1 := by
    simpa [P,Op.eval,hI,h.two] using BoundedLanguage.Exec.assign M .add (r 5) (r 0) (r 4) h.bounded
  have h₂ : BoundedLanguage.Exec B (.assign .mod (r 6) (r 3) (r 5)) P Q 1 := by
    simpa [P,Q,Op.eval,h.prime] using BoundedLanguage.Exec.assign P .mod (r 6) (r 3) (r 5) hP
  by_cases he : p%(i+2)=0
  · let N := Q.setScalar (r 7) 0
    have h₃ : BoundedLanguage.Exec B (.ifNonzero (r 6) .skip (.const (r 7) 0)) Q N 2 :=
      BoundedLanguage.Exec.ifFalse (by simp [Q,he]) (BoundedLanguage.Exec.const Q (r 7) 0 hQ (by omega))
    exact ⟨N,BoundedLanguage.Exec.seq h₁ (BoundedLanguage.Exec.seq h₂ h₃),
      ⟨hQ.setScalar _ _ (by omega),by simp [N,Q,P,h.prime],by simp [N,Q,P,h.one],
        by simp [N,Q,P,h.two],by simp [N,noDivisor_succ,he]⟩⟩
  · have h₃ : BoundedLanguage.Exec B (.ifNonzero (r 6) .skip (.const (r 7) 0)) Q Q 2 :=
      BoundedLanguage.Exec.ifTrue (by simp [Q]; omega) (BoundedLanguage.Exec.skip Q)
    exact ⟨Q,BoundedLanguage.Exec.seq h₁ (BoundedLanguage.Exec.seq h₂ h₃),
      ⟨hQ,by simp [Q,P,h.prime],by simp [Q,P,h.one],by simp [Q,P,h.two],
        by simp [Q,P,h.flag,noDivisor_succ,he]⟩⟩

def loop (r : Roles S) : BoundedLanguage.Cmd S A := BoundedLanguage.forRange (r 0) (r 1) (r 2) (step r)

theorem loop_exec (r : Roles S) (M : Registers S A) (B p : ℕ) (hI : M.scalar (r 0)=0)
    (hR : M.scalar (r 1)=p-2) (h : Data r M B p 0) (hp : 2≤p) :
    ∃ N t,t≤7*(p-2)+1 ∧ BoundedLanguage.Exec B (loop r) M N t ∧ Data r N B p (p-2) ∧
      N.scalar (r 7)=(if p.Prime then 1 else 0) := by
  let I (i : ℕ) (N : Registers S A) := Data r N B p i
  have hpB : p≤B := h.prime ▸ h.bounded.scalar (r 3)
  have hbody : ∀ i < p-2,∀ M : Registers S A,M.scalar (r 0)=i→M.scalar (r 1)=p-2-i→
      M.scalar (r 2)=1→Bounded B M→I i M→
      ∃ N t,t≤4 ∧ BoundedLanguage.Exec B (step r) M N t ∧ Bounded B N ∧
        I (i+1) ((N.setScalar (r 0) (i+1)).setScalar (r 1) (p-2-(i+1))) := by
    intro i hi M hi' _ _ _ hM
    obtain ⟨N,hN,hDat⟩ := step_exec r M B p i hi hi' hM
    have hU := (hDat.bounded.setScalar (r 0) (i+1) (by omega)).setScalar (r 1) (p-2-(i+1)) (by omega)
    exact ⟨N,4,le_rfl,hN,hDat.bounded,⟨hU,by simp [hDat.prime],by simp [hDat.one],
      by simp [hDat.two],by simp [hDat.flag]⟩⟩
  have hframe (i : Fin 8) (h5 : i≠5) (h6 : i≠6) (h7 : i≠7) : ¬(step (A:=A) r).writesScalar (r i) :=
    step_writesScalar r _ (ne r h5.symm) (ne r h6.symm) (ne r h7.symm)
  obtain ⟨N,t,ht,hN,_,_,_,_,hD⟩ := BoundedLanguage.forRange_exec (r 0) (r 1) (r 2)
    (ne r (by decide)) (ne r (by decide)) (ne r (by decide)) (step r) B (p-2) 4 (by omega) I
    (hframe 0 (by decide) (by decide) (by decide)) (hframe 1 (by decide) (by decide) (by decide))
    (hframe 2 (by decide) (by decide) (by decide)) hbody M 0 (by omega) hI (by simpa) h.one h.bounded h
  exact ⟨N,t,by simpa using ht,hN,hD,by simpa [← prime_iff_noDivisor p hp] using hD.flag⟩

end TruthMines.Core.Complexity.SubexponentialSAT.TrialPrime
