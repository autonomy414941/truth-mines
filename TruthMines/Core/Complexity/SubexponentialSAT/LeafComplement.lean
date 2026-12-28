module

public import TruthMines.Core.Complexity.SubexponentialSAT.LeafPolynomialConst

/-! The constant-complement polynomial transformation, using the
current accumulated scale as a genuine runtime input. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters

open FiniteStackTM2.Structured BoundedLanguage.Expression RegisterBinary ModularPolynomial
open scoped Polynomial

def affineIndex : Scalar := 24
def affineRem : Scalar := 25
def affineFlag : Scalar := 26
def complementRoles (src : Scalar) : Affine.Roles Scalar := ⟨affineIndex,affineRem,one,modulus,src,affineFlag⟩

def complementSetup : List (Scalar×Expr Scalar Buffer) :=
  [(affineIndex,.constant 0),(affineRem,.reg polyLength),(affineFlag,.reg one)]

def complement (src : Scalar) (a dst : Buffer) : Stmt Scalar Buffer :=
  .seq (setMany complementSetup) (Affine.loop (complementRoles src) a dst)

def complementCost (src : Scalar) (a : Buffer) (J : ℕ) : ℕ :=
  setManyCost complementSetup+((Affine.expr (complementRoles src) a).slots+11)*J+1

theorem complement_run {p J B : ℕ} [Fact p.Prime] (src : Scalar) (a dst : Buffer)
    (z : ZMod p) (P : Polynomial (ZMod p)) (M : Registers Scalar Buffer) (hM : BoundedLanguage.Bounded B M)
    (hLen : M.scalar polyLength=J) (hOne : M.scalar one=1) (hP : M.scalar modulus=p)
    (hZ : M.scalar src=z.val) (hB : 2*p≤B) (hA : Coeffs J P (M.array a)) (hDst : (M.array dst).length=J)
    (hne : a≠dst) (hi : src≠affineIndex) (hr : src≠affineRem) (hf : src≠affineFlag) :
    ∃ N u,u≤complementCost src a J ∧ Run B (complement src a dst) M N u ∧
      BoundedLanguage.Bounded B N ∧
      (∀ s,s≠affineIndex→s≠affineRem→s≠affineFlag→N.scalar s=M.scalar s) ∧
      (∀ b,b≠dst→N.array b=M.array b) ∧ Coeffs J (Polynomial.C z-P) (N.array dst) := by
  let V := ((M.setScalar affineIndex 0).setScalar affineRem J).setScalar affineFlag 1
  have hSetup : setManyGood B complementSetup M := by
    change 0≤B ∧ (M.setScalar affineIndex 0).scalar polyLength≤B ∧
      ((M.setScalar affineIndex 0).setScalar affineRem ((M.setScalar affineIndex 0).scalar polyLength)).scalar one≤B ∧ True
    rw [Registers.scalar_set_ne _ (by decide : polyLength≠affineIndex),
      Registers.scalar_set_ne _ (by decide : one≠affineRem),Registers.scalar_set_ne _ (by decide : one≠affineIndex)]
    exact ⟨Nat.zero_le _,hM.scalar _,hM.scalar _,trivial⟩
  have hV1 : Run B (setMany complementSetup) M V (setManyCost complementSetup) := by
    simpa only [V,complementSetup,setManyState,Expr.eval,Registers.scalar_set_ne _ (by decide : polyLength≠affineIndex),
      Registers.scalar_set_ne _ (by decide : one≠affineRem),Registers.scalar_set_ne _ (by decide : one≠affineIndex),hLen,hOne] using
      setMany_run complementSetup M B hSetup
  have hV := hV1.bounded hM
  have hF (s : Scalar) (h1 : s≠affineIndex) (h2 : s≠affineRem) (h3 : s≠affineFlag) : V.scalar s=M.scalar s := by
    simp [V,Registers.scalar_set_ne _ h1,Registers.scalar_set_ne _ h2,Registers.scalar_set_ne _ h3]
  have hVI : V.scalar affineIndex=0 := by simp [V,Registers.scalar_set_ne _ (by decide : affineIndex≠affineRem),
    Registers.scalar_set_ne _ (by decide : affineIndex≠affineFlag)]
  have hVR : V.scalar affineRem=J := by simp [V,Registers.scalar_set_ne _ (by decide : affineRem≠affineFlag)]
  have hVF : V.scalar affineFlag=true.toNat := by simp [V]
  obtain ⟨N,u,hu,hN,hNb,hNF,hC⟩ := Affine.loop_run (complementRoles src) a dst z P true V B hV hB hVI hVR
    ((hF one (by decide) (by decide) (by decide)).trans hOne)
    ((hF modulus (by decide) (by decide) (by decide)).trans hP) ((hF src hi hr hf).trans hZ) hVF hA hDst hne
    (by change affineIndex≠affineRem; decide)
    (by change affineIndex≠one; decide) (by change affineRem≠one; decide)
    (by change modulus≠affineIndex ∧ modulus≠affineRem; decide) ⟨hi,hr⟩
    (by change affineFlag≠affineIndex ∧ affineFlag≠affineRem; decide)
  refine ⟨N,setManyCost complementSetup+u,by unfold complementCost; omega,Run.seq hV1 hN,hNb,?_,?_,?_⟩
  · exact fun s h1 h2 h3 => (hNF.scalar s h1 h2).trans (hF s h1 h2 h3)
  · exact fun b hb => hNF.array b hb
  · simpa [Affine.polynomial] using hC

theorem complement_source {M N : Registers Scalar Buffer} {dst : Buffer}
    (hs : ∀ s,s≠affineIndex→s≠affineRem→s≠affineFlag→N.scalar s=M.scalar s)
    (ha : ∀ b,b≠dst→N.array b=M.array b) (hd : ∀ a∈sourceArrays,a≠dst) : StaticFrame M N := by
  refine ⟨?_,fun a h => ha a (hd a h)⟩
  intro s h
  apply hs
  all_goals
    simp only [sourceScalars,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

end TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters
