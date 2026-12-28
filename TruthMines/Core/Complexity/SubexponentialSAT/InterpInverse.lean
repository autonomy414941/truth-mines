module

public import TruthMines.Core.Complexity.SubexponentialSAT.InterpTarget

/-! Compute the nonzero constant term's inverse by the already
verified prime-field powering program. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters

open FiniteStackTM2.Structured BoundedLanguage.Expression RegisterBinary ModularPolynomial ModularRegister
open scoped Polynomial

def powerRoles : Power.Roles Scalar := ⟨![116,117,one,118,modulus,interpInverse,119],by decide⟩

def inverseSetup : List (Scalar×Expr Scalar Buffer) :=
  [(powerRoles 0,.constant 0),(powerRoles 1,.binary .sub (.reg modulus) (.constant 2)),
    (powerRoles 3,.lookup interpDivisor (.constant 0)),(powerRoles 5,.reg one)]
def inverseCompute : Stmt Scalar Buffer := .seq (setMany inverseSetup) (.primitive (Power.loop powerRoles))
def inverseCost (p : ℕ) : ℕ := setManyCost inverseSetup+6*(p-2)+1

structure InverseFrame (M N : Registers Scalar Buffer) : Prop where
  scalar : ∀ s,s≠powerRoles 0→s≠powerRoles 1→s≠powerRoles 3→s≠powerRoles 5→s≠powerRoles 6→N.scalar s=M.scalar s
  array : N.array=M.array

theorem inverseCompute_run {p J B : ℕ} [Fact p.Prime] (P : Polynomial (ZMod p)) (M : Registers Scalar Buffer)
    (h : InterpBase p J B M) (hP : P.coeff 0≠0) (hJ : 0<J) (hD : Coeffs J P (M.array interpDivisor)) :
    ∃ N u,u ≤ inverseCost p ∧ Run B inverseCompute M N u ∧ BoundedLanguage.Bounded B N ∧ InverseFrame M N ∧
      N.scalar interpInverse=((P.coeff 0)⁻¹).val := by
  let V := (((M.setScalar (powerRoles 0) 0).setScalar (powerRoles 1) (p-2)).setScalar (powerRoles 3) (P.coeff 0).val).setScalar (powerRoles 5) 1
  have hp := (Fact.out : p.Prime).two_le
  have h2 : 2≤B := by have := h.boundTwice; omega
  have hV0 : (Expr.lookup interpDivisor (.constant 0) : Expr Scalar Buffer).eval M=(P.coeff 0).val := hD.coeff 0 hJ hJ
  have hLook : (Expr.lookup interpDivisor (.constant 0) : Expr Scalar Buffer).Good B M := by
    refine ⟨Nat.zero_le _,by change 0<(M.array interpDivisor).length; rw [hD.length]; exact hJ,?_⟩
    rw [hV0]
    exact (ZMod.val_lt _).le.trans (by have := h.boundTwice; omega)
  have hG : setManyGood B inverseSetup M := by
    change 0≤B ∧ ((M.setScalar (powerRoles 0) 0).scalar modulus≤B ∧ 2≤B ∧ (M.setScalar (powerRoles 0) 0).scalar modulus-2≤B) ∧
      (Expr.lookup interpDivisor (.constant 0) : Expr Scalar Buffer).Good B
        ((M.setScalar (powerRoles 0) 0).setScalar (powerRoles 1) ((M.setScalar (powerRoles 0) 0).scalar modulus-2)) ∧
      (((M.setScalar (powerRoles 0) 0).setScalar (powerRoles 1) ((M.setScalar (powerRoles 0) 0).scalar modulus-2)).setScalar
        (powerRoles 3) ((M.array interpDivisor)[0]?.getD 0)).scalar one≤B ∧ True
    rw [Registers.scalar_set_ne _ (by decide : modulus≠powerRoles 0),Registers.scalar_set_ne _ (by decide : one≠powerRoles 3),
      Registers.scalar_set_ne _ (by decide : one≠powerRoles 1),Registers.scalar_set_ne _ (by decide : one≠powerRoles 0)]
    exact ⟨Nat.zero_le _,⟨h.bounded.scalar _,h2,(Nat.sub_le _ _).trans (h.bounded.scalar _)⟩,hLook,h.bounded.scalar _,trivial⟩
  have hV : Run B (setMany inverseSetup) M V (setManyCost inverseSetup) := by
    have he : (((M.setScalar (powerRoles 0) 0).setScalar (powerRoles 1) (p-2)).array interpDivisor)[0]?.getD 0=(P.coeff 0).val := hV0
    simpa only [V,inverseSetup,setManyState,Expr.eval,Op.eval,Registers.scalar_set_ne _ (by decide : modulus≠powerRoles 0),
      Registers.scalar_set_ne _ (by decide : one≠powerRoles 3),Registers.scalar_set_ne _ (by decide : one≠powerRoles 1),
      Registers.scalar_set_ne _ (by decide : one≠powerRoles 0),h.prime,h.one',he] using setMany_run inverseSetup M B hG
  have hVb := hV.bounded h.bounded
  have hVF (s : Scalar) (h1 : s≠powerRoles 0) (h2 : s≠powerRoles 1) (h3 : s≠powerRoles 3) (h4 : s≠powerRoles 5) :
      V.scalar s=M.scalar s := by
    simp [V,Registers.scalar_set_ne _ h1,Registers.scalar_set_ne _ h2,Registers.scalar_set_ne _ h3,Registers.scalar_set_ne _ h4]
  have hVI : V.scalar (powerRoles 0)=0 := by simp [V,Registers.scalar_set_ne _ (by decide : powerRoles 0≠powerRoles 1),
    Registers.scalar_set_ne _ (by decide : powerRoles 0≠powerRoles 3),Registers.scalar_set_ne _ (by decide : powerRoles 0≠powerRoles 5)]
  have hVR : V.scalar (powerRoles 1)=p-2 := by simp [V,Registers.scalar_set_ne _ (by decide : powerRoles 1≠powerRoles 3),
    Registers.scalar_set_ne _ (by decide : powerRoles 1≠powerRoles 5)]
  have hVO : V.scalar (powerRoles 2)=1 := (hVF _ (by decide) (by decide) (by decide) (by decide)).trans h.one'
  have hVP : V.scalar (powerRoles 4)=p := (hVF _ (by decide) (by decide) (by decide) (by decide)).trans h.prime
  have hVX : V.scalar (powerRoles 3)=(P.coeff 0).val := by simp [V,Registers.scalar_set_ne _ (by decide : powerRoles 3≠powerRoles 5)]
  have hVA : V.scalar (powerRoles 5)=((P.coeff 0)^0).val := by simp [V,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt (Fact.out : p.Prime).one_lt]
  obtain ⟨N,u,hu,hN,hNb,hNI⟩ := Power.inverse_loop_exec powerRoles B h.boundSquare (P.coeff 0) hP V hVI hVR
    ⟨hVb,hVO,hVX,hVP,hVA⟩
  refine ⟨N,setManyCost inverseSetup+u,by unfold inverseCost; omega,Run.seq hV (Run.primitive hN hNb),hNb,
    ⟨?_,funext fun a => hN.array_preserved a (Power.loop_writesArray _ _)⟩,hNI⟩
  intro s h1 h2 h3 h4 h5
  exact (hN.scalar_preserved s (Power.loop_writesScalar _ _ h1.symm h2.symm h4.symm h5.symm)).trans (hVF s h1 h2 h3 h4)

theorem InterpFrame.ofInverse {M N : Registers Scalar Buffer} (hf : InverseFrame M N) : InterpFrame M N :=
  ⟨hf.scalar modulus (by decide) (by decide) (by decide) (by decide) (by decide),
    hf.scalar polyLength (by decide) (by decide) (by decide) (by decide) (by decide),
    hf.scalar one (by decide) (by decide) (by decide) (by decide) (by decide)⟩

end TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters
