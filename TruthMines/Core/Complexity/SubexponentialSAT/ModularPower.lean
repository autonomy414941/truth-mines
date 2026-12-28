module

public import TruthMines.Core.Complexity.SubexponentialSAT.ModularRegister
public import TruthMines.Core.Complexity.SubexponentialSAT.BoundedLoops
public import Mathlib.FieldTheory.Finite.Basic

/-! Bounded prime-field powering and the exact elementary inverse
formula. The exponent is a genuine bounded natural register. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.ModularRegister.Power

open FiniteStackTM2.Structured BoundedLanguage RegisterBinary

variable {S A : Type} [DecidableEq S] [DecidableEq A]
variable {p : ℕ} [Fact p.Prime]

abbrev Roles (S : Type) := Fin 7 ↪ S

omit [DecidableEq S] in
theorem ne (r : Roles S) {i j : Fin 7} (h : i≠j) : r i≠r j := fun he => h (r.injective he)

omit [DecidableEq A] in
private theorem set_ne (r : Roles S) (M : Registers S A) {i j : Fin 7} (h : i≠j) (v : ℕ) :
    (M.setScalar (r j) v).scalar (r i)=M.scalar (r i) := Registers.scalar_set_ne _ (ne r h) _
attribute [local simp] set_ne

-- index, remaining exponent, one, input base, modulus, accumulator, scratch
def step (r : Roles S) : BoundedLanguage.Cmd S A :=
  modBinary .mul (r 5) (r 6) (r 5) (r 3) (r 4)

def loop (r : Roles S) : BoundedLanguage.Cmd S A :=
  BoundedLanguage.forRange (r 0) (r 1) (r 2) (step r)

structure Data (r : Roles S) (M : Registers S A) (B i : ℕ) (x : ZMod p) : Prop where
  bounded : Bounded B M
  one : M.scalar (r 2)=1
  base : M.scalar (r 3)=x.val
  modulus : M.scalar (r 4)=p
  accumulator : M.scalar (r 5)=(x^i).val

omit [DecidableEq S] [DecidableEq A] in
theorem loop_writesScalar (r : Roles S) (x : S) (h0 : r 0≠x) (h1 : r 1≠x) (h5 : r 5≠x) (h6 : r 6≠x) :
    ¬(loop r : BoundedLanguage.Cmd S A).writesScalar x := by
  simp [loop,BoundedLanguage.forRange,BoundedLanguage.Cmd.writesScalar,step,h0,h1,
    modBinary_writesScalar _ _ _ _ _ _ _ h5 h6]

omit [DecidableEq S] [DecidableEq A] in
theorem loop_writesArray (r : Roles S) (a : A) : ¬(loop r : BoundedLanguage.Cmd S A).writesArray a := by
  simp [loop,BoundedLanguage.forRange,BoundedLanguage.Cmd.writesArray,step,modBinary_writesArray]

theorem loop_exec (r : Roles S) (B e : ℕ) (hB : (p+1)^2≤B) (he : e≤B)
    (x : ZMod p) (M : Registers S A) (hI : M.scalar (r 0)=0) (hR : M.scalar (r 1)=e)
    (h : Data r M B 0 x) :
    ∃ N t,t≤6*e+1 ∧ BoundedLanguage.Exec B (loop r) M N t ∧ Data r N B e x := by
  let I (i : ℕ) (N : Registers S A) := Data r N B i x
  have hbody : ∀ i<e,∀ M : Registers S A,M.scalar (r 0)=i → M.scalar (r 1)=e-i →
      M.scalar (r 2)=1 → Bounded B M → I i M →
      ∃ N t,t≤3 ∧ BoundedLanguage.Exec B (step r) M N t ∧ Bounded B N ∧
        I (i+1) ((N.setScalar (r 0) (i+1)).setScalar (r 1) (e-(i+1))) := by
    intro i hi M hi' hr ho hb hd
    obtain ⟨N,t,ht,hN,hNb,hacc⟩ := modBinary_exec .mul (r 5) (r 6) (r 5) (r 3) (r 4) M
      (ne r (by decide)) (ne r (by decide)) B hB hb (x^i) x hd.accumulator hd.base hd.modulus
    have hf (j : Fin 7) (h5 : j≠5) (h6 : j≠6) : N.scalar (r j)=M.scalar (r j) :=
      hN.scalar_preserved _ (modBinary_writesScalar _ _ _ _ _ _ _ (ne r h5.symm) (ne r h6.symm))
    let U := (N.setScalar (r 0) (i+1)).setScalar (r 1) (e-(i+1))
    have hU : Bounded B U := (hNb.setScalar _ _ (by omega)).setScalar _ _ (by omega)
    refine ⟨N,t,ht,hN,hNb,⟨hU,?_,?_,?_,?_⟩⟩
    · simpa [U,hf 2 (by decide) (by decide)] using hd.one
    · simpa [U,hf 3 (by decide) (by decide)] using hd.base
    · simpa [U,hf 4 (by decide) (by decide)] using hd.modulus
    · simpa [U,ModOp.eval,pow_succ] using hacc
  have hframe (i : Fin 7) (h5 : i≠5) (h6 : i≠6) :
      ¬(step r : BoundedLanguage.Cmd S A).writesScalar (r i) :=
    modBinary_writesScalar _ _ _ _ _ _ _ (ne r h5.symm) (ne r h6.symm)
  obtain ⟨N,t,ht,hN,_,_,_,_,hD⟩ := BoundedLanguage.forRange_exec (r 0) (r 1) (r 2)
    (ne r (by decide)) (ne r (by decide)) (ne r (by decide)) (step r)
    B e 3 he I (hframe 0 (by decide) (by decide)) (hframe 1 (by decide) (by decide))
    (hframe 2 (by decide) (by decide)) hbody M 0 (by omega) hI (by simpa) h.one h.bounded h
  exact ⟨N,t,by simpa using ht,hN,hD⟩

theorem inverse_eq_pow (x : ZMod p) (hx : x≠0) : x^(p-2)=x⁻¹ := by
  have hp : 2≤p := (Fact.out : p.Prime).two_le
  apply mul_right_cancel₀ hx
  rw [← pow_succ,show p-2+1=p-1 by omega,ZMod.pow_card_sub_one_eq_one hx,inv_mul_cancel₀ hx]

/-- Actual modular inverse from a positive-prime modulus and nonzero
input residue, with ordinary repeated multiplication. -/
theorem inverse_loop_exec (r : Roles S) (B : ℕ) (hB : (p+1)^2≤B)
    (x : ZMod p) (hx : x≠0) (M : Registers S A) (hI : M.scalar (r 0)=0)
    (hR : M.scalar (r 1)=p-2) (h : Data r M B 0 x) :
    ∃ N t,t≤6*(p-2)+1 ∧ BoundedLanguage.Exec B (loop r) M N t ∧ Bounded B N ∧
      N.scalar (r 5)=(x⁻¹).val := by
  obtain ⟨N,t,ht,hN,hD⟩ := loop_exec r B (p-2) hB (by nlinarith [Nat.sub_le p 2]) x M hI hR h
  exact ⟨N,t,ht,hN,hD.bounded,by rw [hD.accumulator,inverse_eq_pow x hx]⟩

end TruthMines.Core.Complexity.SubexponentialSAT.ModularRegister.Power
