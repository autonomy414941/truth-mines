module

public import TruthMines.Core.Complexity.SubexponentialSAT.PrimeCandidate

/-! The complete finite prime test. The accepted flag is exactly the
existence of a nonzero residue among the tested prime moduli. The
prime cutoff is a runtime scalar, bounded linearly later in the leaf. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters

open Finset Sparsification FiniteStackTM2.Structured BoundedLanguage.Expression RegisterBinary
open scoped Classical

def primeLimit : Scalar := 144

def firstCandidate (Q : ℕ) : ℕ := max 2 (Q+1)

def seenBefore (Q i z : ℕ) : Prop := ∃ p,firstCandidate Q≤p ∧ p < i ∧ candidateWitness p z

theorem seenBefore_first (Q z : ℕ) : ¬seenBefore Q (firstCandidate Q) z := by
  rintro ⟨p,h₁,h₂,_⟩
  omega

theorem seenBefore_succ {Q i z : ℕ} (hi : firstCandidate Q ≤ i) :
    seenBefore Q (i+1) z ↔ seenBefore Q i z ∨ candidateWitness i z := by
  constructor
  · rintro ⟨p,h₁,h₂,h₃⟩
    by_cases hp : p < i
    · exact Or.inl ⟨p,h₁,hp,h₃⟩
    · have he : p=i := by omega
      exact Or.inr (he ▸ h₃)
  · rintro (⟨p,h₁,h₂,h₃⟩|h)
    · exact ⟨p,h₁,by omega,h₃⟩
    · exact ⟨i,hi,by omega,h⟩

theorem seenBefore_end (Q P z : ℕ) :
    seenBefore Q (P+1) z ↔ ∃ p∈primeModuli Q P,¬p∣z := by
  constructor
  · rintro ⟨p,h₁,h₂,h₃⟩
    have hQ : Q<p := by unfold firstCandidate at h₁; omega
    exact ⟨p,mem_filter.mpr ⟨mem_Icc.mpr ⟨h₃.1.pos,by omega⟩,h₃.1,hQ⟩,h₃.2⟩
  · rintro ⟨p,hp,hz⟩
    obtain ⟨hpP,hPrime,hQ⟩ := mem_filter.mp hp
    exact ⟨p,by unfold firstCandidate; exact max_le hPrime.two_le hQ,by have := (mem_Icc.mp hpP).2; omega,hPrime,hz⟩

def primeScanSetup (Q : ℕ) : List (Scalar×Expr Scalar Buffer) :=
  [(modulus,.constant (firstCandidate Q)),
    (primeRemaining,.binary .sub (.binary .add (.reg primeLimit) (.constant 1)) (.reg modulus)),
    (primeFound,.constant 0)]

def primeScan (Q g R E D : ℕ) : Stmt Scalar Buffer :=
  .seq (setMany (primeScanSetup Q))
    (BoundedLanguage.Expression.forRange modulus primeRemaining one (primeCandidate Q g R E D))

noncomputable def primeBodyBound {d k Q g b : ℕ} (C : Context d k Q g b) (R P J : ℕ) : ℕ :=
  (range (P+1)).sup fun p => primeCandidateCost C R p J

noncomputable def primeScanCost {d k Q g b : ℕ} (C : Context d k Q g b) (R P J : ℕ) : ℕ :=
  setManyCost (primeScanSetup Q)+(primeBodyBound C R P J+9)*(P+1-firstCandidate Q)+1

theorem primeScan_run {d k Q g b R P J B : ℕ} (C : Context d k Q g b)
    (M : Registers Scalar Buffer) (h : RawLeafData C R J B M) (hP : M.scalar primeLimit=P)
    (hB : (P+1)^2≤B) (hFirst : firstCandidate Q≤P+1) (hJ : 0<J)
    (hdeg : Fintype.card (LiteralIndex C.G)*(2*R)<Q*J) :
    let E := (exceptionalModes (Fin g) Q R).card
    let D := localScale (α:=Fin g) (Q:=Q) R
    ∃ N u,u≤primeScanCost C R P J ∧ Run B (primeScan Q g R E D) M N u ∧
      RawLeafData C R J B N ∧ RawLeafFrame M N ∧
      N.scalar primeFound=(if ∃ p∈primeModuli Q P,¬p∣scaledLeafCount C R then 1 else 0) := by
  let first := firstCandidate Q
  let z := scaledLeafCount C R
  let V := ((M.setScalar modulus first).setScalar primeRemaining (P+1-first)).setScalar primeFound 0
  have hPB : P+1≤B := by nlinarith
  have hG : setManyGood B (primeScanSetup Q) M := by
    change first≤B ∧ (((M.setScalar modulus first).scalar primeLimit≤B ∧ 1≤B ∧
      (M.setScalar modulus first).scalar primeLimit+1≤B) ∧ (M.setScalar modulus first).scalar modulus≤B ∧
      (M.setScalar modulus first).scalar primeLimit+1-(M.setScalar modulus first).scalar modulus≤B) ∧ 0≤B ∧ True
    rw [Registers.scalar_set_ne _ (by decide : primeLimit≠modulus),Registers.scalar_set_same,hP]
    exact ⟨by omega,⟨⟨by omega,by omega,hPB⟩,by omega,by omega⟩,Nat.zero_le _,trivial⟩
  have hV : Run B (setMany (primeScanSetup Q)) M V (setManyCost (primeScanSetup Q)) := by
    simpa only [V,primeScanSetup,setManyState,Expr.eval,Op.eval,Registers.scalar_set_ne _ (by decide : primeLimit≠modulus),
      Registers.scalar_set_same,hP,first] using setMany_run (primeScanSetup Q) M B hG
  have hVF := ((rawSet (M:=M) first (by decide : modulus∉rawScalars)).trans (rawSet (P+1-first) (by decide : primeRemaining∉rawScalars))).trans
    (rawSet 0 (by decide : primeFound∉rawScalars))
  have hVD := h.reframe (hV.bounded h.bounded) hVF
  have hVI : V.scalar modulus=first := by
    simp [V,Registers.scalar_set_ne _ (by decide : modulus≠primeRemaining),Registers.scalar_set_ne _ (by decide : modulus≠primeFound)]
  have hVR : V.scalar primeRemaining=P+1-first := by simp [V,Registers.scalar_set_ne _ (by decide : primeRemaining≠primeFound)]
  have hVFound : V.scalar primeFound=0 := by simp [V]
  let I (i : ℕ) (N : Registers Scalar Buffer) : Prop :=
    first ≤ i ∧ RawLeafData C R J B N ∧ RawLeafFrame M N ∧ N.scalar primeFound=(if seenBefore Q i z then 1 else 0)
  have hStart : I first V := ⟨le_rfl,hVD,hVF,by simp [first,hVFound,seenBefore_first]⟩
  have hBody : ∀ i<P+1,∀ W : Registers Scalar Buffer,W.scalar modulus=i→W.scalar primeRemaining=P+1-i→
      W.scalar one=1→BoundedLanguage.Bounded B W→I i W→
      ∃ N u,u≤primeBodyBound C R P J ∧ Run B (primeCandidate Q g R (exceptionalModes (Fin g) Q R).card
        (localScale (α:=Fin g) (Q:=Q) R)) W N u ∧ N.scalar modulus=i ∧ N.scalar primeRemaining=P+1-i ∧
        N.scalar one=1 ∧ I (i+1) ((N.setScalar modulus (i+1)).setScalar primeRemaining (P+1-(i+1))) := by
    intro i hi W hWi hWr _ _ hWI
    let o := if seenBefore Q i z then true else false
    have ho : W.scalar primeFound=o.toNat := by
      rw [hWI.2.2.2]
      dsimp only [o]
      split <;> rfl
    have hFirstI : firstCandidate Q ≤ i := hWI.1
    have h2 : 2 ≤ i := by unfold firstCandidate at hFirstI; omega
    have hQi : Q < i := by unfold firstCandidate at hFirstI; omega
    have hBi : (i+1)^2≤B := by
      exact (Nat.pow_le_pow_left (by omega : i+1≤P+1) 2).trans hB
    obtain ⟨N,u,hu,hN,hND⟩ := primeCandidate_run C W hWI.2.1 hWi hBi hQi h2 hJ hdeg o ho
    let U := (N.setScalar modulus (i+1)).setScalar primeRemaining (P+1-(i+1))
    have hUb : BoundedLanguage.Bounded B U := (hND.raw.bounded.setScalar modulus _ (by omega)).setScalar primeRemaining _ (by omega)
    have hUF : RawLeafFrame N U := (rawSet _ (by decide : modulus∉rawScalars)).trans (rawSet _ (by decide : primeRemaining∉rawScalars))
    refine ⟨N,u,hu.trans (le_sup (f:=fun p => primeCandidateCost C R p J) (mem_range.mpr hi)),hN,
      hND.candidate,hND.remaining.trans hWr,hND.raw.one',⟨by omega,hND.raw.reframe hUb hUF,
      hWI.2.2.1.trans (hND.frame.trans hUF),?_⟩⟩
    change U.scalar primeFound=_
    dsimp only [U]
    rw [Registers.scalar_set_ne _ (by decide : primeFound≠primeRemaining),Registers.scalar_set_ne _ (by decide : primeFound≠modulus),
      hND.found,seenBefore_succ hFirstI]
    dsimp only [o,z]
    by_cases ha : candidateWitness i (scaledLeafCount C R) <;> by_cases hb : seenBefore Q i (scaledLeafCount C R) <;> simp [ha,hb]
  obtain ⟨N,u,hu,hN,_,_,_,hNI⟩ := forRange_run modulus primeRemaining one (by decide) (by decide) (by decide)
    (primeCandidate Q g R (exceptionalModes (Fin g) Q R).card (localScale (α:=Fin g) (Q:=Q) R)) B (P+1)
    (primeBodyBound C R P J) hPB I hBody V first hFirst hVI hVR hVD.one' hVD.bounded hStart
  exact ⟨N,setManyCost (primeScanSetup Q)+u,by unfold primeScanCost; dsimp only [first] at hu; omega,
    Run.seq hV hN,hNI.2.1,hNI.2.2.1,by rw [hNI.2.2.2,seenBefore_end]; by_cases hh : ∃ p∈primeModuli Q P,¬p∣scaledLeafCount C R <;> simp [z,hh]⟩

end TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters
