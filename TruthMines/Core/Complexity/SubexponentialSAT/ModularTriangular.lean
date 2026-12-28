module

public import TruthMines.Core.Complexity.SubexponentialSAT.ModularTriangularData

/-! Actual row-by-row division modulo a prime. A single previously
computed inverse is reused, and the coefficient array is updated in
place while both input arrays are kept unchanged. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.ModularPolynomial.Triangular

open FiniteStackTM2.Structured BoundedLanguage RegisterBinary ModularRegister Polynomial Convolution

variable {S A : Type} [DecidableEq S] [DecidableEq A]
variable {p : ℕ} [Fact p.Prime]

omit [DecidableEq A] in
private theorem set_ne (r : Convolution.Roles S) (M : Registers S A) {i j : Fin 12} (h : i≠j) (v : ℕ) :
    (M.setScalar (r j) v).scalar (r i)=M.scalar (r i) := Registers.scalar_set_ne _ (ne r h) _
attribute [local simp] set_ne

def row (r : Convolution.Roles S) (divisor target out : A) (inv : S) : BoundedLanguage.Cmd S A :=
  .seq (prepareDot r) (.seq (dotLoop r out divisor)
    (.seq (.get target (r 0) (r 6) (ne r (by decide)))
      (.seq (modBinary .sub (r 7) (r 8) (r 6) (r 10) (r 4))
        (.seq (modBinary .mul (r 9) (r 8) (r 7) inv (r 4))
          (.put out (r 0) (r 9) (ne r (by decide)))))))

structure Data (r : Convolution.Roles S) (divisor target out : A) (inv : S) (M : Registers S A)
    (B J j : ℕ) (P D : Polynomial (ZMod p)) : Prop where
  bounded : Bounded B M
  divisorCoeffs : Coeffs J P (M.array divisor)
  targetCoeffs : Coeffs J D (M.array target)
  outCoeffs : Coeffs J (partialPoly P D J j) (M.array out)
  modulus : M.scalar (r 4)=p
  one : M.scalar (r 3)=1
  inverse : M.scalar inv=((P.coeff 0)⁻¹).val

omit [DecidableEq S] [DecidableEq A] in
theorem row_writesScalar (r : Convolution.Roles S) (divisor target out : A) (inv x : S)
    (h1 : r 1≠x) (h2 : r 2≠x) (h5 : r 5≠x) (h6 : r 6≠x) (h7 : r 7≠x)
    (h8 : r 8≠x) (h9 : r 9≠x) (h10 : r 10≠x) : ¬(row r divisor target out inv).writesScalar x := by
  simp [row,prepareDot,BoundedLanguage.Cmd.writesScalar,h1,h2,h6,h10,
    dotLoop_writesScalar r out divisor x h1 h2 h5 h6 h7 h8 h9 h10,
    modBinary_writesScalar _ _ _ _ _ _ _ h7 h8,modBinary_writesScalar _ _ _ _ _ _ _ h9 h8]

omit [DecidableEq S] [DecidableEq A] in
theorem row_writesArray (r : Convolution.Roles S) (divisor target out a : A) (inv : S) (ha : out≠a) :
    ¬(row r divisor target out inv).writesArray a := by
  simp [row,prepareDot,BoundedLanguage.Cmd.writesArray,dotLoop_writesArray,modBinary_writesArray,ha]

theorem row_exec (r : Convolution.Roles S) (divisor target out : A) (inv : S)
    (hd : out≠divisor) (ht : out≠target) (hv : ∀ i : Fin 12,r i≠inv)
    (B J j : ℕ) (hB : (p+1)^2≤B) (hJ : J≤B) (hj : j < J)
    (P D : Polynomial (ZMod p)) (M : Registers S A) (hI : M.scalar (r 0)=j)
    (h : Data r divisor target out inv M B J j P D) :
    ∃ N t,t≤12*J+12 ∧ BoundedLanguage.Exec B (row r divisor target out inv) M N t ∧
      Data r divisor target out inv N B J (j+1) P D := by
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
  have hD : DotData r out divisor W B J j 0 (partialPoly P D J j) P :=
    ⟨hW,h.outCoeffs,h.divisorCoeffs,by simp [W,V,U,hI],by simp [W,V,U,h.modulus],
      by simp [W,V,U,h.one],by simp [W,dotPrefix]⟩
  obtain ⟨X,t,hxt,h₄,hX⟩ := dotLoop_exec r out divisor B J j hB hJ hj (partialPoly P D J j) P
    W (by simp [W,V,U]) (by simp [W,V]) hD
  have ha (a : A) : X.array a=M.array a := h₄.array_preserved a (dotLoop_writesArray r out divisor a)
  have hXi : X.scalar inv=((P.coeff 0)⁻¹).val := by
    rw [h₄.scalar_preserved _ (dotLoop_writesScalar _ _ _ _ (hv 1) (hv 2) (hv 5) (hv 6)
      (hv 7) (hv 8) (hv 9) (hv 10))]
    simp [W,V,U,Registers.scalar_set_ne _ (hv 1).symm,Registers.scalar_set_ne _ (hv 2).symm,
      Registers.scalar_set_ne _ (hv 10).symm,h.inverse]
  let Y := X.setScalar (r 6) (D.coeff j).val
  have hTc : Coeffs J D (X.array target) := by rw [ha]; exact h.targetCoeffs
  obtain ⟨h₅,hY⟩ := readCoeff_exec X target (r 0) (r 6) (ne r (by decide)) B J j D
    hX.bounded hTc hj hX.target
  let u := dotPrefix (partialPoly P D J j) P j (j+1)
  obtain ⟨Z,s,hs,h₆,hZ,hout⟩ := modBinary_exec .sub (r 7) (r 8) (r 6) (r 10) (r 4) Y
    (ne r (by decide)) (ne r (by decide)) B hB hY (D.coeff j) u
    (by simp [Y]) (by simp [Y,u,hX.accumulator]) (by simp [Y,hX.modulus])
  have hz (i : Fin 12) (h7 : i≠7) (h8 : i≠8) : Z.scalar (r i)=Y.scalar (r i) :=
    h₆.scalar_preserved _ (modBinary_writesScalar _ _ _ _ _ _ _ (ne r h7.symm) (ne r h8.symm))
  have hZi : Z.scalar inv=((P.coeff 0)⁻¹).val := by
    rw [h₆.scalar_preserved _ (modBinary_writesScalar _ _ _ _ _ _ _ (hv 7) (hv 8))]
    simp [Y,Registers.scalar_set_ne _ (hv 6).symm,hXi]
  have hZp : Z.scalar (r 4)=p := by rw [hz 4 (by decide) (by decide)]; simp [Y,hX.modulus]
  obtain ⟨O,v,hvCost,h₇,hO,hProd⟩ := modBinary_exec .mul (r 9) (r 8) (r 7) inv (r 4) Z
    (hv 8).symm (ne r (by decide)) B hB hZ (D.coeff j-u) ((P.coeff 0)⁻¹)
    (by simpa [ModOp.eval] using hout) hZi hZp
  have ho (i : Fin 12) (h9 : i≠9) (h8 : i≠8) : O.scalar (r i)=Z.scalar (r i) :=
    h₇.scalar_preserved _ (modBinary_writesScalar _ _ _ _ _ _ _ (ne r h9.symm) (ne r h8.symm))
  have hOa (a : A) : O.array a=M.array a :=
    (h₇.array_preserved a (modBinary_writesArray _ _ _ _ _ _ _)).trans
      ((h₆.array_preserved a (modBinary_writesArray _ _ _ _ _ _ _)).trans (ha a))
  have hOj : O.scalar (r 0)=j := by rw [ho 0 (by decide) (by decide),hz 0 (by decide) (by decide)]; simp [Y,hX.target]
  have hOv : O.scalar (r 9)=((partialPoly P D J (j+1)).coeff j).val := by
    rw [partialPoly_next P D hj]
    simpa [ModOp.eval,u] using hProd
  let N := O.setArray out ((M.array out).set j ((partialPoly P D J (j+1)).coeff j).val)
  have hj' : O.scalar (r 0) < (O.array out).length := by rw [hOj,hOa,h.outCoeffs.length]; exact hj
  have h₈ : BoundedLanguage.Exec B (.put out (r 0) (r 9) (ne r (by decide))) O N 1 := by
    simpa [N,hOj,hOa,hOv] using BoundedLanguage.Exec.put O out (r 0) (r 9) (ne r (by decide)) hO hj'
  have hN : Bounded B N := by
    simpa [N,hOa,hOv] using hO.setCell out j (O.scalar (r 9)) (hO.scalar (r 9))
  refine ⟨N,3+(t+(1+(s+(v+1)))),by omega,
    BoundedLanguage.Exec.seq (BoundedLanguage.Exec.seq h₁ (BoundedLanguage.Exec.seq h₂ h₃))
      (BoundedLanguage.Exec.seq h₄ (BoundedLanguage.Exec.seq h₅
        (BoundedLanguage.Exec.seq h₆ (BoundedLanguage.Exec.seq h₇ h₈)))),⟨hN,?_,?_,?_,?_,?_,?_⟩⟩
  · simpa [N,Registers.array_set_ne _ hd.symm,hOa] using h.divisorCoeffs
  · simpa [N,Registers.array_set_ne _ ht.symm,hOa] using h.targetCoeffs
  · simpa [N] using coeffs_update P D hj h.outCoeffs
  · change O.scalar (r 4)=p
    rw [ho 4 (by decide) (by decide),hZp]
  · change O.scalar (r 3)=1
    rw [ho 3 (by decide) (by decide),hz 3 (by decide) (by decide)]
    simp [Y,hX.one]
  · change O.scalar inv=((P.coeff 0)⁻¹).val
    exact (h₇.scalar_preserved _ (modBinary_writesScalar _ _ _ _ _ _ _ (hv 9) (hv 8))).trans hZi

def loop (r : Convolution.Roles S) (divisor target out : A) (inv : S) : BoundedLanguage.Cmd S A :=
  BoundedLanguage.forRange (r 0) (r 11) (r 3) (row r divisor target out inv)

theorem loop_exec (r : Convolution.Roles S) (divisor target out : A) (inv : S)
    (hd : out≠divisor) (ht : out≠target) (hv : ∀ i : Fin 12,r i≠inv)
    (B J : ℕ) (hB : (p+1)^2≤B) (hJ : J≤B)
    (P D : Polynomial (ZMod p)) (M : Registers S A)
    (hI : M.scalar (r 0)=0) (hRem : M.scalar (r 11)=J)
    (h : Data r divisor target out inv M B J 0 P D) :
    ∃ N t,t≤(12*J+15)*J+1 ∧ BoundedLanguage.Exec B (loop r divisor target out inv) M N t ∧
      Data r divisor target out inv N B J J P D := by
  let I (j : ℕ) (N : Registers S A) := Data r divisor target out inv N B J j P D
  have hbody : ∀ j < J,∀ M : Registers S A,M.scalar (r 0)=j → M.scalar (r 11)=J-j →
      M.scalar (r 3)=1 → Bounded B M → I j M →
      ∃ N t,t≤12*J+12 ∧ BoundedLanguage.Exec B (row r divisor target out inv) M N t ∧ Bounded B N ∧
        I (j+1) ((N.setScalar (r 0) (j+1)).setScalar (r 11) (J-(j+1))) := by
    intro j hj M hj' hr ho hb hDat
    obtain ⟨N,t,ht',hN,hdat⟩ := row_exec r divisor target out inv hd ht hv B J j hB hJ hj P D M hj' hDat
    have hU := (hdat.bounded.setScalar (r 0) (j+1) (by omega)).setScalar (r 11) (J-(j+1)) (by omega)
    exact ⟨N,t,ht',hN,hdat.bounded,⟨hU,hdat.divisorCoeffs,hdat.targetCoeffs,hdat.outCoeffs,
      by simp [hdat.modulus],by simp [hdat.one],
      by simp [Registers.scalar_set_ne _ (hv 0).symm,Registers.scalar_set_ne _ (hv 11).symm,hdat.inverse]⟩⟩
  have hframe (i : Fin 12) (h1 : i≠1) (h2 : i≠2) (h5 : i≠5) (h6 : i≠6) (h7 : i≠7) (h8 : i≠8)
      (h9 : i≠9) (h10 : i≠10) : ¬(row r divisor target out inv).writesScalar (r i) :=
    row_writesScalar r divisor target out inv _ (ne r h1.symm) (ne r h2.symm) (ne r h5.symm) (ne r h6.symm)
      (ne r h7.symm) (ne r h8.symm) (ne r h9.symm) (ne r h10.symm)
  obtain ⟨N,t,ht',hN,_,_,_,_,hD⟩ := BoundedLanguage.forRange_exec (r 0) (r 11) (r 3)
    (ne r (by decide)) (ne r (by decide)) (ne r (by decide)) (row r divisor target out inv)
    B J (12*J+12) hJ I
    (hframe 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (hframe 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (hframe 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    hbody M 0 (by omega) hI (by simpa) h.one h.bounded h
  exact ⟨N,t,by simpa [Nat.add_assoc] using ht',hN,hD⟩

end TruthMines.Core.Complexity.SubexponentialSAT.ModularPolynomial.Triangular
