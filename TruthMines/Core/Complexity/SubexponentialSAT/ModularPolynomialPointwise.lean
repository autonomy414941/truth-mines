module

public import TruthMines.Core.Complexity.SubexponentialSAT.ModularPolynomial

/-! Exact addition/subtraction of truncated polynomial coefficient
arrays. The sources are retained and every destination cell is
overwritten once. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.ModularPolynomial.Pointwise

open FiniteStackTM2.Structured BoundedLanguage ModularRegister Polynomial

variable {S A : Type} [DecidableEq S] [DecidableEq A]
variable {p : ℕ} [Fact p.Prime]

abbrev Roles (S : Type) := Fin 8 ↪ S

omit [DecidableEq S] in
theorem ne (r : Roles S) {i j : Fin 8} (h : i≠j) : r i≠r j := fun he => h (r.injective he)

omit [DecidableEq A] in
private theorem set_ne (r : Roles S) (M : Registers S A) {i j : Fin 8} (h : i≠j) (v : ℕ) :
    (M.setScalar (r j) v).scalar (r i)=M.scalar (r i) := Registers.scalar_set_ne _ (ne r h) _
attribute [local simp] set_ne

def pointOp (sub : Bool) : ModOp := if sub then .sub else .add

noncomputable def pointPoly (sub : Bool) (P Q : Polynomial (ZMod p)) : Polynomial (ZMod p) :=
  if sub then P-Q else P+Q

omit [Fact p.Prime] in
theorem pointPoly_coeff (sub : Bool) (P Q : Polynomial (ZMod p)) (i : ℕ) :
    (pointPoly sub P Q).coeff i=(pointOp sub).eval (P.coeff i) (Q.coeff i) := by
  cases sub <;> simp [pointPoly,pointOp,ModOp.eval]

-- coefficient index, countdown, one, modulus, two source values, temp, output
def step (r : Roles S) (left right dst : A) (sub : Bool) : BoundedLanguage.Cmd S A :=
  .seq (.get left (r 0) (r 4) (ne r (by decide)))
    (.seq (.get right (r 0) (r 5) (ne r (by decide)))
      (.seq (modBinary (pointOp sub) (r 7) (r 6) (r 4) (r 5) (r 3))
        (.put dst (r 0) (r 7) (ne r (by decide)))))

structure Data (r : Roles S) (left right dst : A) (M : Registers S A)
    (B J i : ℕ) (P Q : Polynomial (ZMod p)) (sub : Bool) : Prop where
  bounded : Bounded B M
  leftCoeffs : Coeffs J P (M.array left)
  rightCoeffs : Coeffs J Q (M.array right)
  outPrefix : Prefix J i (pointPoly sub P Q) (M.array dst)
  modulus : M.scalar (r 3)=p
  one : M.scalar (r 2)=1

omit [DecidableEq S] [DecidableEq A] in
theorem step_writesScalar (r : Roles S) (left right dst : A) (sub : Bool) (x : S)
    (h4 : r 4≠x) (h5 : r 5≠x) (h6 : r 6≠x) (h7 : r 7≠x) :
    ¬(step r left right dst sub).writesScalar x := by
  simp [step,BoundedLanguage.Cmd.writesScalar,h4,h5,modBinary_writesScalar _ _ _ _ _ _ _ h7 h6]

omit [DecidableEq S] [DecidableEq A] in
theorem step_writesArray (r : Roles S) (left right dst a : A) (sub : Bool) (h : dst≠a) :
    ¬(step r left right dst sub).writesArray a := by
  simp [step,BoundedLanguage.Cmd.writesArray,modBinary_writesArray,h]

theorem step_exec (r : Roles S) (left right dst : A) (hdl : dst≠left) (hdr : dst≠right)
    (B J i : ℕ) (hB : (p+1)^2≤B) (hi : i<J) (P Q : Polynomial (ZMod p)) (sub : Bool)
    (M : Registers S A) (hI : M.scalar (r 0)=i) (h : Data r left right dst M B J i P Q sub) :
    ∃ N t, t≤6 ∧ BoundedLanguage.Exec B (step r left right dst sub) M N t ∧
      Data r left right dst N B J (i+1) P Q sub := by
  let N₁ := M.setScalar (r 4) (P.coeff i).val
  let N₂ := N₁.setScalar (r 5) (Q.coeff i).val
  obtain ⟨h₁,hN₁⟩ := readCoeff_exec M left (r 0) (r 4) (ne r (by decide)) B J i P h.bounded h.leftCoeffs hi hI
  obtain ⟨h₂,hN₂⟩ := readCoeff_exec N₁ right (r 0) (r 5) (ne r (by decide)) B J i Q hN₁ h.rightCoeffs hi
    (by simp [N₁,hI])
  obtain ⟨V,t,ht,h₃,hV,hout⟩ := modBinary_exec (pointOp sub) (r 7) (r 6) (r 4) (r 5) (r 3) N₂
    (ne r (by decide)) (ne r (by decide)) B hB hN₂ (P.coeff i) (Q.coeff i)
    (by simp [N₂,N₁]) (by simp [N₂]) (by simp [N₂,N₁,h.modulus])
  have hVI : V.scalar (r 0)=i := by
    rw [h₃.scalar_preserved _ (modBinary_writesScalar _ _ _ _ _ _ _ (ne r (by decide)) (ne r (by decide)))]
    simp [N₂,N₁,hI]
  have ha (a : A) : V.array a=M.array a := h₃.array_preserved a (modBinary_writesArray _ _ _ _ _ _ _)
  have hv (j : Fin 8) (h7 : j≠7) (h6 : j≠6) : V.scalar (r j)=N₂.scalar (r j) :=
    h₃.scalar_preserved _ (modBinary_writesScalar _ _ _ _ _ _ _ (ne r h7.symm) (ne r h6.symm))
  let N := V.setArray dst ((M.array dst).set i ((pointPoly sub P Q).coeff i).val)
  have hidx : V.scalar (r 0)<(V.array dst).length := by rw [hVI,ha,h.outPrefix.length]; exact hi
  have h₄ : BoundedLanguage.Exec B (.put dst (r 0) (r 7) (ne r (by decide))) V N 1 := by
    simpa [N,hVI,ha,hout,pointPoly_coeff] using BoundedLanguage.Exec.put V dst (r 0) (r 7) (ne r (by decide)) hV hidx
  have hN : Bounded B N := by
    have he := hV.setCell dst i (V.scalar (r 7)) (hV.scalar (r 7))
    simpa [N,ha,hout,pointPoly_coeff] using he
  refine ⟨N,1+(1+(t+1)),by omega,BoundedLanguage.Exec.seq h₁
    (BoundedLanguage.Exec.seq h₂ (BoundedLanguage.Exec.seq h₃ h₄)),⟨hN,?_,?_,?_,?_,?_⟩⟩
  · simpa [N,Registers.array_set_ne _ hdl.symm,ha] using h.leftCoeffs
  · simpa [N,Registers.array_set_ne _ hdr.symm,ha] using h.rightCoeffs
  · simpa [N] using h.outPrefix.extend hi
  · change V.scalar (r 3)=p; rw [hv 3 (by decide) (by decide)]; simp [N₂,N₁,h.modulus]
  · change V.scalar (r 2)=1; rw [hv 2 (by decide) (by decide)]; simp [N₂,N₁,h.one]

def loop (r : Roles S) (left right dst : A) (sub : Bool) : BoundedLanguage.Cmd S A :=
  BoundedLanguage.forRange (r 0) (r 1) (r 2) (step r left right dst sub)

theorem loop_exec (r : Roles S) (left right dst : A) (hdl : dst≠left) (hdr : dst≠right)
    (B J : ℕ) (hB : (p+1)^2≤B) (hJ : J≤B) (P Q : Polynomial (ZMod p)) (sub : Bool)
    (M : Registers S A) (hI : M.scalar (r 0)=0) (hR : M.scalar (r 1)=J)
    (h : Data r left right dst M B J 0 P Q sub) :
    ∃ N t, t≤9*J+1 ∧ BoundedLanguage.Exec B (loop r left right dst sub) M N t ∧
      Data r left right dst N B J J P Q sub := by
  let I (i : ℕ) (N : Registers S A) := Data r left right dst N B J i P Q sub
  have hbody : ∀ i<J,∀ M : Registers S A,M.scalar (r 0)=i → M.scalar (r 1)=J-i →
      M.scalar (r 2)=1 → Bounded B M → I i M →
      ∃ N t,t≤6 ∧ BoundedLanguage.Exec B (step r left right dst sub) M N t ∧ Bounded B N ∧
        I (i+1) ((N.setScalar (r 0) (i+1)).setScalar (r 1) (J-(i+1))) := by
    intro i hi M hi' hr ho hb hd
    obtain ⟨N,t,ht,hN,hdat⟩ := step_exec r left right dst hdl hdr B J i hB hi P Q sub M hi' hd
    let U := (N.setScalar (r 0) (i+1)).setScalar (r 1) (J-(i+1))
    have hU : Bounded B U := (hdat.bounded.setScalar _ _ (by omega)).setScalar _ _ (by omega)
    exact ⟨N,t,ht,hN,hdat.bounded,⟨hU,hdat.leftCoeffs,hdat.rightCoeffs,hdat.outPrefix,
      by simp [hdat.modulus],by simp [hdat.one]⟩⟩
  have hframe (i : Fin 8) (h4 : i≠4) (h5 : i≠5) (h6 : i≠6) (h7 : i≠7) :
      ¬(step r left right dst sub).writesScalar (r i) := step_writesScalar r left right dst sub _
      (ne r h4.symm) (ne r h5.symm) (ne r h6.symm) (ne r h7.symm)
  obtain ⟨N,t,ht,hN,_,_,_,_,hD⟩ := BoundedLanguage.forRange_exec (r 0) (r 1) (r 2)
    (ne r (by decide)) (ne r (by decide)) (ne r (by decide)) (step r left right dst sub)
    B J 6 hJ I (hframe 0 (by decide) (by decide) (by decide) (by decide))
    (hframe 1 (by decide) (by decide) (by decide) (by decide))
    (hframe 2 (by decide) (by decide) (by decide) (by decide)) hbody M 0 (by omega) hI (by simpa)
    h.one h.bounded h
  exact ⟨N,t,by simpa using ht,hN,hD⟩

end TruthMines.Core.Complexity.SubexponentialSAT.ModularPolynomial.Pointwise
