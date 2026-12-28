module

public import TruthMines.Core.Complexity.SubexponentialSAT.RegisterClauseBuild

/-! Composition theorem for the actual clause constructor with an
arbitrary verified membership test. Reused for input clauses and
for petals; neither is treated as a unit-time oracle. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.RegisterClauseBuild

open FiniteStackTM2.Structured Finset

variable {S A : Type} [DecidableEq S] [DecidableEq A]

omit [DecidableEq A] in
private theorem set_ne' (r : Roles S) (M : Registers S A) {i j : Fin 8} (h : i ≠ j) (v : ℕ) :
    (M.setScalar (r j) v).scalar (r i) = M.scalar (r i) := Registers.scalar_set_ne _ (ne r h) _
attribute [local simp] set_ne'

structure BuildData (r : Roles S) (M : Registers S A) (B m : ℕ)
    (c : Finset (Fin m)) (i : ℕ) : Prop where
  bound : ∀ j, M.scalar (r j) ≤ B
  idx_pos : (0 < i)
  base : M.scalar (r 2)=clauseBase m
  code : M.scalar (r 3)=positionalValue (clauseBase m) (scanDigits (clauseMember c) (i-1))
  power : M.scalar (r 4)=(clauseBase m)^(scanDigits (clauseMember c) (i-1)).length
  zero : M.scalar (r 6)=0

def build (r : Roles S) (member : RegCmd S A) : RegCmd S A :=
  forRange (r 0) (r 1) (.seq member (appendIf r))

theorem build_exec (r : Roles S) (member : RegCmd S A) (m k B C : ℕ)
    (c : Finset (Fin m)) (hc : c.card ≤ k)
    (hB : (clauseBase m)^k ≤ B) (hmB : m+2≤B)
    (Q : Registers S A → Prop)
    (hQ : ∀ M j v, Q M → Q (M.setScalar (r j) v))
    (hframe : ∀ j : Fin 8, j.val<7 → ¬member.writesScalar (r j))
    (hmember : ∀ i < m+1, ∀ M : Registers S A, BuildData r M B m c i →
      M.scalar (r 0)=i → M.scalar (r 1)=m+1-i → Q M →
      ∃ N t, t ≤ C ∧ RegExec member M N t ∧ Q N ∧
        N.scalar (r 7)=(clauseMember c (i-1)).toNat)
    (M : Registers S A) (h : BuildData r M B m c 1)
    (hi : M.scalar (r 0)=1) (hr : M.scalar (r 1)=m) (hQM : Q M) :
    ∃ N t, t ≤ (C+101*(B+3)*(B+3)+3)*m+1 ∧ RegExec (build r member) M N t ∧
      BuildData r N B m c (m+1) ∧ Q N ∧ N.scalar (r 3)=clauseCode k c := by
  let b := clauseBase m
  let D := fun (i : ℕ) (M : Registers S A) => BuildData r M B m c i ∧ Q M
  have hstep : ∀ i < m+1, ∀ M : Registers S A,
      M.scalar (r 0)=i → M.scalar (r 1)=m+1-i → D i M →
      ∃ N t, t ≤ C+101*(B+3)*(B+3) ∧ RegExec (.seq member (appendIf r)) M N t ∧
        D (i+1) ((N.setScalar (r 0) (i+1)).setScalar (r 1) (m+1-(i+1))) := by
    intro i hi' M hi hr hD
    obtain ⟨h,hQM⟩ := hD
    obtain ⟨P,t,ht,h₁,hQP,hmem⟩ := hmember i hi' M h hi hr hQM
    have hF (j : Fin 8) (hj : j.val<7) := h₁.scalar_preserved (r j) (hframe j hj)
    have hP0 := (hF 0 (by decide)).trans hi
    have hP2 := (hF 2 (by decide)).trans h.base
    have hP3 := (hF 3 (by decide)).trans h.code
    have hP4 := (hF 4 (by decide)).trans h.power
    have hP6 := (hF 6 (by decide)).trans h.zero
    have hpB : ∀ j : Fin 8, P.scalar (r j) ≤ B := by
      intro j
      by_cases hj : j.val<7
      · rw [hF j hj]; exact h.bound j
      · have he : j=7 := Fin.ext (by have := j.isLt; omega)
        subst j
        rw [hmem]
        cases clauseMember c (i-1) <;> simp; omega
    let ds := scanDigits (clauseMember c) (i-1)
    let ds' := scanDigits (clauseMember c) i
    have hie : i-1+1=i := by have := h.idx_pos; omega
    have hsucc : ds'=ds++(if clauseMember c (i-1) then [i] else []) := by
      simpa only [ds,ds',hie] using scanDigits_succ (clauseMember c) (i-1)
    have hpowBound : b^ds'.length≤B := by
      have hl := ((scanDigits_length_mono (clauseMember c) (show i≤m by omega)).trans_eq
        (scanDigits_clause_length c)).trans hc
      exact (Nat.pow_le_pow_right (by simp [b,clauseBase]) hl).trans hB
    have hcodeBound : positionalValue b ds'<B := (scanDigits_value_bound c hc (by omega : i≤m)).trans_le hB
    have happendCode (hp : 0<P.scalar (r 7)) :
        P.scalar (r 4)*P.scalar (r 0)+P.scalar (r 3) = positionalValue b ds' := by
      have hp' : clauseMember c (i-1)=true := by
        rw [hmem] at hp
        cases hh : clauseMember c (i-1) <;> simp_all
      rw [hP4,hP0,hP3,hsucc]
      simp [hp',positionalValue_append,positionalValue,ds,b,add_comm]
    have happendPower (hp : 0<P.scalar (r 7)) :
        P.scalar (r 4)*P.scalar (r 2)=b^ds'.length := by
      have hp' : clauseMember c (i-1)=true := by
        rw [hmem] at hp
        cases hh : clauseMember c (i-1) <;> simp_all
      rw [hP4,hP2,hsucc]
      simp [hp',pow_succ,ds,b]
    obtain ⟨u,hu,h₂⟩ := appendIf_exec r B P hpB hP6
      (fun hp => (happendCode hp).trans_le hcodeBound.le)
      (fun hp => (happendPower hp).trans_le hpowBound)
    let N := appendIfState r P
    let U := (N.setScalar (r 0) (i+1)).setScalar (r 1) (m+1-(i+1))
    have hU (j : Fin 8) (h0 : j≠0) (h1 : j≠1) :
        U.scalar (r j)=N.scalar (r j) := by simp [U,h0,h1]
    have hNcode : N.scalar (r 3)=positionalValue b ds' := by
      by_cases hp : 0<P.scalar (r 7)
      · simpa [N,appendIfState,hp,appendState] using happendCode hp
      · have he : clauseMember c (i-1)=false := by
          rw [hmem] at hp
          cases hh : clauseMember c (i-1) <;> simp_all
        simp [N,appendIfState,hp,hP3,hsucc,he,ds,b]
    have hNpow : N.scalar (r 4)=b^ds'.length := by
      by_cases hp : 0<P.scalar (r 7)
      · simpa [N,appendIfState,hp,appendState] using happendPower hp
      · have he : clauseMember c (i-1)=false := by
          rw [hmem] at hp
          cases hh : clauseMember c (i-1) <;> simp_all
        simp [N,appendIfState,hp,hP4,hsucc,he,ds,b]
    have hNbase : N.scalar (r 2)=b := by
      by_cases hp : 0<P.scalar (r 7) <;> simp [N,appendIfState,hp,appendState,hP2,b]
    have hNzero : N.scalar (r 6)=0 := by
      by_cases hp : 0<P.scalar (r 7) <;> simp [N,appendIfState,hp,appendState,hP6]
    have hNbound : ∀ j : Fin 8, N.scalar (r j) ≤ B := by
      intro j
      by_cases hp : 0<P.scalar (r 7)
      · by_cases h3 : j=3
        · subst j; exact hNcode.trans_le hcodeBound.le
        by_cases h4 : j=4
        · subst j; exact hNpow.trans_le hpowBound
        by_cases h5 : j=5
        · subst j
          simpa [N,appendIfState,hp,appendState] using (happendPower hp).trans_le hpowBound
        simpa [N,appendIfState,hp,appendState,h3,h4,h5] using hpB j
      · simpa [N,appendIfState,hp] using hpB j
    have hQN : Q N := by
      by_cases hp : 0<P.scalar (r 7)
      · simp only [N,appendIfState,ite_eq_left hp,appendState]
        exact hQ _ _ _ (hQ _ _ _ (hQ _ _ _ (hQ _ _ _ hQP)))
      · simpa [N,appendIfState,hp] using hQP
    refine ⟨N,t+u,by omega,RegExec.seq h₁ h₂,?_,hQ _ _ _ (hQ _ _ _ hQN)⟩
    constructor
    · intro j
      by_cases h0 : j=0
      · subst j; simp; omega
      by_cases h1 : j=1
      · subst j; simp; omega
      rw [hU j h0 h1]; exact hNbound j
    · omega
    · exact (hU 2 (by decide) (by decide)).trans hNbase
    · simpa [ds',b] using hNcode
    · simpa [ds',b] using hNpow
    · exact (hU 6 (by decide) (by decide)).trans hNzero
  have h0 : ¬(.seq member (appendIf r) : RegCmd S A).writesScalar (r 0) := by
    rw [RegCmd.writesScalar]
    exact not_or.mpr ⟨hframe 0 (by decide),appendIf_writesScalar r _ (ne r (by decide))
      (ne r (by decide)) (ne r (by decide)) (ne r (by decide))⟩
  have h1 : ¬(.seq member (appendIf r) : RegCmd S A).writesScalar (r 1) := by
    rw [RegCmd.writesScalar]
    exact not_or.mpr ⟨hframe 1 (by decide),appendIf_writesScalar r _ (ne r (by decide))
      (ne r (by decide)) (ne r (by decide)) (ne r (by decide))⟩
  obtain ⟨N,t,ht,hN,_,_,hD⟩ := forRange_exec (r 0) (r 1) (ne r (by decide))
    (.seq member (appendIf r)) (m+1) _ D h0 h1 hstep M 1 (by omega) hi (by simpa) ⟨h,hQM⟩
  exact ⟨N,t,by simpa using ht,hN,hD.1,hD.2,by simpa [← clauseCode_scan (k := k) c] using hD.1.code⟩

end TruthMines.Core.Complexity.SubexponentialSAT.RegisterClauseBuild
