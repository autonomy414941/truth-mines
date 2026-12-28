module

public import TruthMines.Core.Complexity.SubexponentialSAT.InterpDivisor

/-! Copy the actual Hasse jet row for the chosen interpolation node
into the truncated linear-system right-hand side. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters

open Finset Sparsification FiniteStackTM2.Structured BoundedLanguage.Expression RegisterBinary ModularPolynomial LabelExpression
open scoped Polynomial

noncomputable def targetPolynomial {d k Q g b : ℕ} (C : Context d k Q g b) (R p J : ℕ) [Fact p.Prime] (t : Fin Q) : Polynomial (ZMod p) :=
  jetPolynomial J (fun j => ringSeparatedJet (S:=ZMod p) (familyIncidences C.G) C.L R t j.val)

def targetAddress (t : ℕ) : Expr Scalar Buffer :=
  .binary .add (.binary .mul (.constant t) (.reg polyLength)) (.reg constIndex)

def targetRead (t : ℕ) : Expr Scalar Buffer := .lookup jets (targetAddress t)
def targetLoad (t : ℕ) : Stmt Scalar Buffer :=
  .seq (setMany constantSetup) (fillRange constIndex constRem one interpTarget (targetRead t))

def targetLoadCost (t J : ℕ) : ℕ := setManyCost constantSetup+((targetRead t).slots+11)*J+1

theorem targetLoad_run {d k Q g b R p J B : ℕ} [Fact p.Prime] (C : Context d k Q g b) (t : Fin Q)
    (M : Registers Scalar Buffer) (h : InterpBase p J B M) (hQ : Q≤B)
    (hJets : ArraySpec (jetTableValue C R p J) (M.array jets)) (hDst : (M.array interpTarget).length=J) :
    ∃ N u,u≤targetLoadCost t.val J ∧ Run B (targetLoad t.val) M N u ∧ BoundedLanguage.Bounded B N ∧
      FillFrame constIndex constRem interpTarget M N ∧ Coeffs J (targetPolynomial C R p J t) (N.array interpTarget) := by
  let V := (M.setScalar constIndex 0).setScalar constRem J
  have hG : setManyGood B constantSetup M := by
    change 0≤B ∧ (M.setScalar constIndex 0).scalar polyLength≤B ∧ True
    rw [Registers.scalar_set_ne _ (by decide : polyLength≠constIndex)]
    exact ⟨Nat.zero_le _,h.bounded.scalar _,trivial⟩
  have hV : Run B (setMany constantSetup) M V (setManyCost constantSetup) := by
    simpa only [V,constantSetup,setManyState,Expr.eval,Registers.scalar_set_ne _ (by decide : polyLength≠constIndex),h.length] using
      setMany_run constantSetup M B hG
  have hVb := hV.bounded h.bounded
  have hVF (s : Scalar) (h1 : s≠constIndex) (h2 : s≠constRem) : V.scalar s=M.scalar s := by
    simp [V,Registers.scalar_set_ne _ h1,Registers.scalar_set_ne _ h2]
  have hVI : V.scalar constIndex=0 := by simp [V,Registers.scalar_set_ne _ (by decide : constIndex≠constRem)]
  have hVR : V.scalar constRem=J := by simp [V]
  obtain ⟨N,u,hu,hN,hNb,hNF,hNA⟩ := fillRange_run constIndex constRem one interpTarget (by decide) (by decide) (by decide)
    (targetRead t.val) B (fun j : Fin J => ((targetPolynomial C R p J t).coeff j.val).val) V hVb hVI hVR
    ((hVF one (by decide) (by decide)).trans h.one') hDst (by
      intro j W hW hf hI _ _
      have hWL := (hf.scalar polyLength (by decide) (by decide)).trans ((hVF polyLength (by decide) (by decide)).trans h.length)
      have hWT : ArraySpec (jetTableValue C R p J) (W.array jets) := by rw [hf.array jets (by decide)]; exact hJets
      have hLen := hW.length jets
      rw [hWT.length] at hLen
      have hAddr : (targetAddress t.val).eval W=(tableIndex t j).val := by simp [targetAddress,Expr.eval,Op.eval,hWL,hI,tableIndex]
      have hGood : (targetAddress t.val).Good B W := by
        refine ⟨⟨t.isLt.le.trans hQ,hW.scalar _,?_⟩,hW.scalar _,?_⟩
        · change t.val*W.scalar polyLength≤B
          rw [hWL]
          exact (Nat.mul_le_mul_right _ t.isLt.le).trans hLen
        · change (targetAddress t.val).eval W≤B
          rw [hAddr]; exact (tableIndex t j).isLt.le.trans hLen
      obtain ⟨hg,hv⟩ := lookup_expr W B jets (targetAddress t.val) hW hWT (tableIndex t j) hAddr hGood
      refine ⟨hg,?_⟩
      rw [show (targetRead t.val).eval W=_ from hv,jetTableValue_index]
      unfold targetPolynomial
      rw [jetPolynomial_coeff])
  exact ⟨N,setManyCost constantSetup+u,by unfold targetLoadCost; omega,Run.seq hV hN,hNb,
    ⟨fun s h1 h2 => (hNF.scalar s h1 h2).trans (hVF s h1 h2),fun a ha => hNF.array a ha⟩,ArraySpec.coeffs hNA⟩

end TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters
