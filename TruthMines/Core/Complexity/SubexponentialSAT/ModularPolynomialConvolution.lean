module

public import TruthMines.Core.Complexity.SubexponentialSAT.ModularPolynomialPointwise

/-! The actual inner Cauchy-product sum of two coefficient arrays.
Only reduced residues are accumulated, and neither source is
overwritten. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.ModularPolynomial.Convolution

open FiniteStackTM2.Structured BoundedLanguage ModularRegister RegisterBinary Polynomial

variable {S A : Type} [DecidableEq S] [DecidableEq A]
variable {p : ℕ} [Fact p.Prime]

abbrev Roles (S : Type) := Fin 12 ↪ S

omit [DecidableEq S] in
theorem ne (r : Roles S) {i j : Fin 12} (h : i≠j) : r i≠r j := fun he => h (r.injective he)

omit [DecidableEq A] in
private theorem set_ne (r : Roles S) (M : Registers S A) {i j : Fin 12} (h : i≠j) (v : ℕ) :
    (M.setScalar (r j) v).scalar (r i)=M.scalar (r i) := Registers.scalar_set_ne _ (ne r h) _
attribute [local simp] set_ne

-- j, inner i, inner rem, one, modulus, partner, source L, source R, scratch, product, accumulator, outer rem
def dotStep (r : Roles S) (left right : A) : BoundedLanguage.Cmd S A :=
  .seq (.assign .sub (r 5) (r 0) (r 1))
    (.seq (.get left (r 1) (r 6) (ne r (by decide)))
      (.seq (.get right (r 5) (r 7) (ne r (by decide)))
        (.seq (modBinary .mul (r 9) (r 8) (r 6) (r 7) (r 4))
          (modBinary .add (r 10) (r 8) (r 10) (r 9) (r 4)))))

noncomputable def dotPrefix (P Q : Polynomial (ZMod p)) (j i : ℕ) : ZMod p :=
  ∑ l∈Finset.range i,P.coeff l * Q.coeff (j-l)

omit [Fact p.Prime] in
theorem dotPrefix_succ (P Q : Polynomial (ZMod p)) (j i : ℕ) :
    dotPrefix P Q j (i+1)=dotPrefix P Q j i+P.coeff i*Q.coeff (j-i) := by
  simp [dotPrefix,Finset.sum_range_succ]

structure DotData (r : Roles S) (left right : A) (M : Registers S A) (B J j i : ℕ)
    (P Q : Polynomial (ZMod p)) : Prop where
  bounded : Bounded B M
  leftCoeffs : Coeffs J P (M.array left)
  rightCoeffs : Coeffs J Q (M.array right)
  target : M.scalar (r 0)=j
  modulus : M.scalar (r 4)=p
  one : M.scalar (r 3)=1
  accumulator : M.scalar (r 10)=(dotPrefix P Q j i).val

omit [DecidableEq S] [DecidableEq A] in
theorem dotStep_writesScalar (r : Roles S) (left right : A) (x : S)
    (h5 : r 5≠x) (h6 : r 6≠x) (h7 : r 7≠x) (h8 : r 8≠x) (h9 : r 9≠x) (h10 : r 10≠x) :
    ¬(dotStep r left right).writesScalar x := by
  simp [dotStep,BoundedLanguage.Cmd.writesScalar,h5,h6,h7,
    modBinary_writesScalar _ _ _ _ _ _ _ h9 h8,modBinary_writesScalar _ _ _ _ _ _ _ h10 h8]

omit [DecidableEq S] [DecidableEq A] in
theorem dotStep_writesArray (r : Roles S) (left right a : A) :
    ¬(dotStep r left right).writesArray a := by
  simp [dotStep,BoundedLanguage.Cmd.writesArray,modBinary_writesArray]

theorem dotStep_exec (r : Roles S) (left right : A) (B J j i : ℕ)
    (hB : (p+1)^2≤B) (hJ : J≤B) (hj : j<J) (hi : i≤j)
    (P Q : Polynomial (ZMod p)) (M : Registers S A) (hI : M.scalar (r 1)=i)
    (h : DotData r left right M B J j i P Q) :
    ∃ N t,t≤9 ∧ BoundedLanguage.Exec B (dotStep r left right) M N t ∧
      DotData r left right N B J j (i+1) P Q := by
  let U := M.setScalar (r 5) (j-i)
  let V := U.setScalar (r 6) (P.coeff i).val
  let W := V.setScalar (r 7) (Q.coeff (j-i)).val
  have hU : Bounded B U := h.bounded.setScalar _ _ (by omega)
  have h₁ : BoundedLanguage.Exec B (.assign .sub (r 5) (r 0) (r 1)) M U 1 := by
    simpa [U,Op.eval,h.target,hI] using BoundedLanguage.Exec.assign M .sub (r 5) (r 0) (r 1) h.bounded
  obtain ⟨h₂,hV⟩ := readCoeff_exec U left (r 1) (r 6) (ne r (by decide)) B J i P hU h.leftCoeffs
    (by omega) (by simp [U,hI])
  obtain ⟨h₃,hW⟩ := readCoeff_exec V right (r 5) (r 7) (ne r (by decide)) B J (j-i) Q hV h.rightCoeffs
    (by omega) (by simp [V,U])
  obtain ⟨X,t,ht,h₄,hX,hprod⟩ := modBinary_exec .mul (r 9) (r 8) (r 6) (r 7) (r 4) W
    (ne r (by decide)) (ne r (by decide)) B hB hW (P.coeff i) (Q.coeff (j-i))
    (by simp [W,V,U]) (by simp [W]) (by simp [W,V,U,h.modulus])
  have hs (k : Fin 12) (h8 : k≠8) (h9 : k≠9) : X.scalar (r k)=W.scalar (r k) :=
    h₄.scalar_preserved _ (modBinary_writesScalar _ _ _ _ _ _ _ (ne r h9.symm) (ne r h8.symm))
  have hf : X.scalar (r 10)=(dotPrefix P Q j i).val := by
    rw [hs 10 (by decide) (by decide)]; simp [W,V,U,h.accumulator]
  have hp : X.scalar (r 4)=p := by rw [hs 4 (by decide) (by decide)]; simp [W,V,U,h.modulus]
  obtain ⟨N,u,hu,h₅,hN,hacc⟩ := modBinary_exec .add (r 10) (r 8) (r 10) (r 9) (r 4) X
    (ne r (by decide)) (ne r (by decide)) B hB hX (dotPrefix P Q j i) (P.coeff i*Q.coeff (j-i)) hf hprod hp
  have hn (k : Fin 12) (h8 : k≠8) (h10 : k≠10) : N.scalar (r k)=X.scalar (r k) :=
    h₅.scalar_preserved _ (modBinary_writesScalar _ _ _ _ _ _ _ (ne r h10.symm) (ne r h8.symm))
  have ha (a : A) : N.array a=M.array a :=
    (h₅.array_preserved a (modBinary_writesArray _ _ _ _ _ _ _)).trans
      (h₄.array_preserved a (modBinary_writesArray _ _ _ _ _ _ _))
  refine ⟨N,1+(1+(1+(t+u))),by omega,BoundedLanguage.Exec.seq h₁ (BoundedLanguage.Exec.seq h₂
    (BoundedLanguage.Exec.seq h₃ (BoundedLanguage.Exec.seq h₄ h₅))),⟨hN,?_,?_,?_,?_,?_,?_⟩⟩
  · simpa [ha] using h.leftCoeffs
  · simpa [ha] using h.rightCoeffs
  · rw [hn 0 (by decide) (by decide),hs 0 (by decide) (by decide)]; simp [W,V,U,h.target]
  · rw [hn 4 (by decide) (by decide)]; exact hp
  · rw [hn 3 (by decide) (by decide),hs 3 (by decide) (by decide)]; simp [W,V,U,h.one]
  · simpa [ModOp.eval,dotPrefix_succ] using hacc

def dotLoop (r : Roles S) (left right : A) : BoundedLanguage.Cmd S A :=
  BoundedLanguage.forRange (r 1) (r 2) (r 3) (dotStep r left right)

omit [DecidableEq S] [DecidableEq A] in
theorem dotLoop_writesScalar (r : Roles S) (left right : A) (x : S)
    (h1 : r 1≠x) (h2 : r 2≠x) (h5 : r 5≠x) (h6 : r 6≠x) (h7 : r 7≠x)
    (h8 : r 8≠x) (h9 : r 9≠x) (h10 : r 10≠x) :
    ¬(dotLoop r left right).writesScalar x := by
  simp [dotLoop,BoundedLanguage.forRange,BoundedLanguage.Cmd.writesScalar,h1,h2,
    dotStep_writesScalar r left right x h5 h6 h7 h8 h9 h10]

omit [DecidableEq S] [DecidableEq A] in
theorem dotLoop_writesArray (r : Roles S) (left right a : A) :
    ¬(dotLoop r left right).writesArray a := by
  simp [dotLoop,BoundedLanguage.forRange,BoundedLanguage.Cmd.writesArray,dotStep_writesArray]

theorem dotLoop_exec (r : Roles S) (left right : A) (B J j : ℕ) (hB : (p+1)^2≤B)
    (hJ : J≤B) (hj : j<J) (P Q : Polynomial (ZMod p)) (M : Registers S A)
    (hI : M.scalar (r 1)=0) (hR : M.scalar (r 2)=j+1)
    (h : DotData r left right M B J j 0 P Q) :
    ∃ N t,t≤12*(j+1)+1 ∧ BoundedLanguage.Exec B (dotLoop r left right) M N t ∧
      DotData r left right N B J j (j+1) P Q := by
  let I (i : ℕ) (N : Registers S A) := DotData r left right N B J j i P Q
  have hbody : ∀ i<j+1,∀ M : Registers S A,M.scalar (r 1)=i → M.scalar (r 2)=j+1-i →
      M.scalar (r 3)=1 → Bounded B M → I i M →
      ∃ N t,t≤9 ∧ BoundedLanguage.Exec B (dotStep r left right) M N t ∧ Bounded B N ∧
        I (i+1) ((N.setScalar (r 1) (i+1)).setScalar (r 2) (j+1-(i+1))) := by
    intro i hi M hi' hr ho hb hd
    obtain ⟨N,t,ht,hN,hdat⟩ := dotStep_exec r left right B J j i hB hJ hj (by omega) P Q M hi' hd
    let U := (N.setScalar (r 1) (i+1)).setScalar (r 2) (j+1-(i+1))
    have hU : Bounded B U := (hdat.bounded.setScalar _ _ (by omega)).setScalar _ _ (by omega)
    exact ⟨N,t,ht,hN,hdat.bounded,⟨hU,hdat.leftCoeffs,hdat.rightCoeffs,by simp [hdat.target],
      by simp [hdat.modulus],by simp [hdat.one],by simp [hdat.accumulator]⟩⟩
  have hframe (i : Fin 12) (h5 : i≠5) (h6 : i≠6) (h7 : i≠7) (h8 : i≠8) (h9 : i≠9) (h10 : i≠10) :
      ¬(dotStep r left right).writesScalar (r i) :=
    dotStep_writesScalar r left right _ (ne r h5.symm) (ne r h6.symm) (ne r h7.symm)
      (ne r h8.symm) (ne r h9.symm) (ne r h10.symm)
  obtain ⟨N,t,ht,hN,_,_,_,_,hD⟩ := BoundedLanguage.forRange_exec (r 1) (r 2) (r 3)
    (ne r (by decide)) (ne r (by decide)) (ne r (by decide)) (dotStep r left right)
    B (j+1) 9 (by omega) I
    (hframe 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (hframe 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (hframe 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    hbody M 0 (by omega) hI (by simpa) h.one h.bounded h
  exact ⟨N,t,by simpa using ht,hN,hD⟩

end TruthMines.Core.Complexity.SubexponentialSAT.ModularPolynomial.Convolution
