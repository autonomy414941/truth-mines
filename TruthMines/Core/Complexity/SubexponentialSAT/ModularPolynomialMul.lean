module

public import TruthMines.Core.Complexity.SubexponentialSAT.ModularPolynomialConvolution

/-! Complete actual truncated Cauchy product. The quadratic number of
coefficient-pair operations is polynomial in the interpolation order
and applies at every prime modulus. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.ModularPolynomial.Convolution

open FiniteStackTM2.Structured BoundedLanguage RegisterBinary Polynomial

variable {S A : Type} [DecidableEq S] [DecidableEq A]
variable {p : ℕ} [Fact p.Prime]

omit [DecidableEq A] in
private theorem set_ne (r : Roles S) (M : Registers S A) {i j : Fin 12} (h : i≠j) (v : ℕ) :
    (M.setScalar (r j) v).scalar (r i)=M.scalar (r i) := Registers.scalar_set_ne _ (ne r h) _
attribute [local simp] set_ne

def prepareDot (r : Roles S) : BoundedLanguage.Cmd S A :=
  .seq (.const (r 1) 0) (.seq (.assign .add (r 2) (r 0) (r 3)) (.const (r 10) 0))

def mulStep (r : Roles S) (left right dst : A) : BoundedLanguage.Cmd S A :=
  .seq (prepareDot r) (.seq (dotLoop r left right) (.put dst (r 0) (r 10) (ne r (by decide))))

structure MulData (r : Roles S) (left right dst : A) (M : Registers S A) (B J j : ℕ)
    (P Q : Polynomial (ZMod p)) : Prop where
  bounded : Bounded B M
  leftCoeffs : Coeffs J P (M.array left)
  rightCoeffs : Coeffs J Q (M.array right)
  outPrefix : Prefix J j (P*Q) (M.array dst)
  modulus : M.scalar (r 4)=p
  one : M.scalar (r 3)=1

omit [DecidableEq S] [DecidableEq A] in
theorem mulStep_writesScalar (r : Roles S) (left right dst : A) (x : S)
    (h1 : r 1≠x) (h2 : r 2≠x) (h5 : r 5≠x) (h6 : r 6≠x) (h7 : r 7≠x)
    (h8 : r 8≠x) (h9 : r 9≠x) (h10 : r 10≠x) :
    ¬(mulStep r left right dst).writesScalar x := by
  simp [mulStep,prepareDot,BoundedLanguage.Cmd.writesScalar,h1,h2,h10,
    dotLoop_writesScalar r left right _ h1 h2 h5 h6 h7 h8 h9 h10]

omit [DecidableEq S] [DecidableEq A] in
theorem mulStep_writesArray (r : Roles S) (left right dst a : A) (h : dst≠a) :
    ¬(mulStep r left right dst).writesArray a := by
  simp [mulStep,prepareDot,BoundedLanguage.Cmd.writesArray,dotLoop_writesArray,h]

theorem mulStep_exec (r : Roles S) (left right dst : A) (hdl : dst≠left) (hdr : dst≠right)
    (B J j : ℕ) (hB : (p+1)^2≤B) (hJ : J≤B) (hj : j<J)
    (P Q : Polynomial (ZMod p)) (M : Registers S A) (hI : M.scalar (r 0)=j)
    (h : MulData r left right dst M B J j P Q) :
    ∃ N t,t≤12*J+5 ∧ BoundedLanguage.Exec B (mulStep r left right dst) M N t ∧
      MulData r left right dst N B J (j+1) P Q := by
  let U := M.setScalar (r 1) 0
  let V := U.setScalar (r 2) (j+1)
  let W := V.setScalar (r 10) 0
  have hU : Bounded B U := h.bounded.setScalar _ _ (by omega)
  have hV : Bounded B V := hU.setScalar _ _ (by omega)
  have hW : Bounded B W := hV.setScalar _ _ (by omega)
  have h₁ := BoundedLanguage.Exec.const M (r 1) 0 h.bounded (by omega)
  have h₂ : BoundedLanguage.Exec B (.assign .add (r 2) (r 0) (r 3)) U V 1 := by
    simpa [U,V,Op.eval,hI,h.one] using BoundedLanguage.Exec.assign U .add (r 2) (r 0) (r 3) hU
  have h₃ := BoundedLanguage.Exec.const V (r 10) 0 hV (by omega)
  have hD : DotData r left right W B J j 0 P Q :=
    ⟨hW,h.leftCoeffs,h.rightCoeffs,by simp [W,V,U,hI],by simp [W,V,U,h.modulus],
      by simp [W,V,U,h.one],by simp [W,dotPrefix]⟩
  obtain ⟨X,t,ht,h₄,hX⟩ := dotLoop_exec r left right B J j hB hJ hj P Q W (by simp [W,V,U])
    (by simp [W,V]) hD
  have ha (a : A) : X.array a=M.array a := h₄.array_preserved a (dotLoop_writesArray r left right a)
  have hacc : X.scalar (r 10)=((P*Q).coeff j).val := by
    rw [hX.accumulator,coeff_mul_range]
    rfl
  let N := X.setArray dst ((M.array dst).set j ((P*Q).coeff j).val)
  have hj' : X.scalar (r 0)<(X.array dst).length := by rw [hX.target,ha,h.outPrefix.length]; exact hj
  have h₅ : BoundedLanguage.Exec B (.put dst (r 0) (r 10) (ne r (by decide))) X N 1 := by
    simpa [N,hX.target,ha,hacc] using BoundedLanguage.Exec.put X dst (r 0) (r 10) (ne r (by decide)) hX.bounded hj'
  have hN : Bounded B N := by
    simpa [N,ha,hacc] using hX.bounded.setCell dst j (X.scalar (r 10)) (hX.bounded.scalar (r 10))
  refine ⟨N,3+(t+1),by omega,BoundedLanguage.Exec.seq
    (BoundedLanguage.Exec.seq h₁ (BoundedLanguage.Exec.seq h₂ h₃)) (BoundedLanguage.Exec.seq h₄ h₅),
    ⟨hN,?_,?_,?_,hX.modulus,hX.one⟩⟩
  · simpa [N,Registers.array_set_ne _ hdl.symm,ha] using h.leftCoeffs
  · simpa [N,Registers.array_set_ne _ hdr.symm,ha] using h.rightCoeffs
  · simpa [N] using h.outPrefix.extend hj

def mulLoop (r : Roles S) (left right dst : A) : BoundedLanguage.Cmd S A :=
  BoundedLanguage.forRange (r 0) (r 11) (r 3) (mulStep r left right dst)

theorem mulLoop_exec (r : Roles S) (left right dst : A) (hdl : dst≠left) (hdr : dst≠right)
    (B J : ℕ) (hB : (p+1)^2≤B) (hJ : J≤B)
    (P Q : Polynomial (ZMod p)) (M : Registers S A) (hI : M.scalar (r 0)=0) (hR : M.scalar (r 11)=J)
    (h : MulData r left right dst M B J 0 P Q) :
    ∃ N t,t≤(12*J+8)*J+1 ∧ BoundedLanguage.Exec B (mulLoop r left right dst) M N t ∧
      MulData r left right dst N B J J P Q := by
  let I (j : ℕ) (N : Registers S A) := MulData r left right dst N B J j P Q
  have hbody : ∀ j<J,∀ M : Registers S A,M.scalar (r 0)=j → M.scalar (r 11)=J-j →
      M.scalar (r 3)=1 → Bounded B M → I j M →
      ∃ N t,t≤12*J+5 ∧ BoundedLanguage.Exec B (mulStep r left right dst) M N t ∧ Bounded B N ∧
        I (j+1) ((N.setScalar (r 0) (j+1)).setScalar (r 11) (J-(j+1))) := by
    intro j hj M hj' hr ho hb hd
    obtain ⟨N,t,ht,hN,hdat⟩ := mulStep_exec r left right dst hdl hdr B J j hB hJ hj P Q M hj' hd
    let U := (N.setScalar (r 0) (j+1)).setScalar (r 11) (J-(j+1))
    have hU : Bounded B U := (hdat.bounded.setScalar _ _ (by omega)).setScalar _ _ (by omega)
    exact ⟨N,t,ht,hN,hdat.bounded,⟨hU,hdat.leftCoeffs,hdat.rightCoeffs,hdat.outPrefix,
      by simp [hdat.modulus],by simp [hdat.one]⟩⟩
  have hframe (i : Fin 12) (h1 : i≠1) (h2 : i≠2) (h5 : i≠5) (h6 : i≠6) (h7 : i≠7) (h8 : i≠8) (h9 : i≠9) (h10 : i≠10) :
      ¬(mulStep r left right dst).writesScalar (r i) :=
    mulStep_writesScalar r left right dst _ (ne r h1.symm) (ne r h2.symm) (ne r h5.symm) (ne r h6.symm)
      (ne r h7.symm) (ne r h8.symm) (ne r h9.symm) (ne r h10.symm)
  obtain ⟨N,t,ht,hN,_,_,_,_,hD⟩ := BoundedLanguage.forRange_exec (r 0) (r 11) (r 3)
    (ne r (by decide)) (ne r (by decide)) (ne r (by decide)) (mulStep r left right dst)
    B J (12*J+5) hJ I
    (hframe 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (hframe 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (hframe 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    hbody M 0 (by omega) hI (by simpa) h.one h.bounded h
  exact ⟨N,t,by simpa using ht,hN,hD⟩

end TruthMines.Core.Complexity.SubexponentialSAT.ModularPolynomial.Convolution
