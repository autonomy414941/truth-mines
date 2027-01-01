/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.RationalChowCharacter
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.RationalChowQuotient

/-! # The Chern character on ordinary rational Chow groups in each dimension

The tensor and short-exact identities hold on each ℚ ⊗ CH_p itself.
Evaluation and inclusion of one degree are scalar-extended separately; no
identification of a tensor product with an infinite product is needed. -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.ZariskiHKR.DenseModuleSite
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization.Relative
open ProjectiveSpace TensorChangeBase
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}} (s : X ⟶ Spec (.of K))
  [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

local notation "QCH(" s ")" => (@ChowPush.RationalChowGroup _ (noetherianOverField s) (CycleDimensionFunction.ofField s))

def rationalChowEval (p : ℤ) : TensorProduct ℤ ℚ (fieldChowFamily s) →ₗ[ℚ] QCH(s) p :=
  let u : fieldChowFamily s →+ fieldChow s p := Pi.evalAddMonoidHom _ p
  ChowPush.ratMap u

def rationalChowSingle (p : ℤ) : QCH(s) p →ₗ[ℚ] TensorProduct ℤ ℚ (fieldChowFamily s) :=
  letI := noetherianOverField s
  ChowPush.ratMap (Graded.single s p)

omit [IsSeparated s] in
theorem rationalChowEval_single (p : ℤ) (a : QCH(s) p) :
    rationalChowEval s p (rationalChowSingle s p a) = a := by
  have := noetherianOverField s
  induction a using TensorProduct.inductionOn with
  | tmul q a =>
    change TensorProduct.tmul ℤ q ((Graded.single s p a) p) = _
    rw [show (Graded.single s p a) p = a from Pi.single_eq_same p a]
  | add a b ha hb => simp only [map_add,ha,hb]

theorem chowCharacterAt_evaluate (E : X.Modules) (r : ℕ) (h : HasLocalFrames E r) (i : ℕ) (p : ℤ)
    (x : TensorProduct ℤ ℚ (fieldChowFamily s)) :
    chowCharacterAt s E r h i p (rationalChowEval s p x) =
      rationalChowEval s (p-(i:ℤ)) (chowCharacterComponent s E r h i x) := by
  induction x using TensorProduct.inductionOn with
  | tmul q z =>
    simp only [chowCharacterAt,chowCharacterComponent,LinearMap.smul_apply,map_smul]
    change _ • TensorProduct.tmul ℤ q (chowNewtonAt s E r h i p (z p)) =
      _ • TensorProduct.tmul ℤ q (chowNewton s E r h i z (p-(i:ℤ)))
    rw [chowNewtonAt_evaluate]
  | add a b ha hb => simp only [map_add,ha,hb]

omit [IsSeparated s] in
private theorem transport_eval (v : TensorProduct ℤ ℚ (fieldChowFamily s))
    {a b : ℤ} (w : a=b) :
    cast (congrArg (QCH(s)) w) (rationalChowEval s a v) = rationalChowEval s b v := by
  subst b; rfl

theorem chowCharacterAt_zero (E : X.Modules) (r : ℕ) (h : HasLocalFrames E r) (p : ℤ) (x : QCH(s) p) :
    cast (congrArg (QCH(s)) (show p-((0:ℕ):ℤ)=p by simp)) (chowCharacterAt s E r h 0 p x) = r • x := by
  let z := rationalChowSingle s p x
  have hz : rationalChowEval s p z = x := rationalChowEval_single s p x
  rw [← hz,chowCharacterAt_evaluate,transport_eval s _ (show p-((0:ℕ):ℤ)=p by simp),chowCharacterComponent_zero]
  change rationalChowEval s p (r • z) = _
  exact map_nsmul _ _ _

theorem chowCharacterAt_line {L : X.Modules} (h : HasLocalFrames L 1) (i : ℕ) (p : ℤ) (x : QCH(s) p) :
    letI := noetherianOverField s
    let c : AddMonoid.End (fieldChowFamily s) := Graded.cap s ((hasLocalFrames_one L).mp h)
    let v : Module.End ℚ (TensorProduct ℤ ℚ (fieldChowFamily s)) := ChowPush.ratMap c
    chowCharacterAt s L 1 h i p x = (i.factorial : ℚ)⁻¹ •
      rationalChowEval s (p-i) ((v^i) (rationalChowSingle s p x)) := by
  have := noetherianOverField s
  dsimp only
  conv_lhs => rw [← rationalChowEval_single s p x,chowCharacterAt_evaluate,chowCharacterComponent_line]
  simpa only [LinearMap.smul_apply] using (rationalChowEval s (p-i)).map_smul ((i.factorial : ℚ)⁻¹) _

theorem chowCharacterAt_shortExact (S : ShortComplex X.Modules) (hs : S.ShortExact) (k b : ℕ)
    (hk : HasLocalFrames S.X₁ k) (he : HasLocalFrames S.X₂ (b+k)) (hf : HasLocalFrames S.X₃ b)
    (i : ℕ) (p : ℤ) :
    chowCharacterAt s S.X₂ (b+k) he i p = chowCharacterAt s S.X₁ k hk i p + chowCharacterAt s S.X₃ b hf i p := by
  apply LinearMap.ext
  intro x
  rw [← rationalChowEval_single s p x]
  simp only [LinearMap.add_apply,chowCharacterAt_evaluate,chowCharacterComponent_shortExact s S hs k b hk he hf,map_add]

/-- The degree-i tensor formula for the Chern character in its ordinary
homogeneous Chow group; no smoothness or flag on the base is assumed. -/
theorem chowCharacterAt_tensor (E F : X.Modules) {r n : ℕ} (he : HasLocalFrames E r) (hf : HasLocalFrames F n)
    (i : ℕ) (p : ℤ) (a : QCH(s) p) :
    chowCharacterAt s (sheafTensor X.sheaf E F) (r*n) (he.tensor hf) i p a =
      ∑ b ∈ (Finset.antidiagonal i).attach,
        cast (congrArg (QCH(s))
          (show (p-(b.val.2:ℤ))-(b.val.1:ℤ)=p-(i:ℤ) by
            have := Finset.mem_antidiagonal.mp b.property; omega))
          (chowCharacterAt s E r he b.val.1 (p-(b.val.2:ℤ))
            (chowCharacterAt s F n hf b.val.2 p a)) := by
  let v := rationalChowSingle s p a
  have hv : rationalChowEval s p v = a := rationalChowEval_single s p a
  let D := Finset.antidiagonal i
  let op (b : ℕ×ℕ) := (chowCharacterComponent s E r he b.1) * (chowCharacterComponent s F n hf b.2)
  have h := congrArg (PowerSeries.coeff i) (totalChowCharacter_tensor s E F he hf)
  rw [PowerSeries.coeff_mul] at h
  simp only [totalChowCharacter_coeff] at h
  change chowCharacterComponent s (sheafTensor X.sheaf E F) (r*n) (he.tensor hf) i = ∑ b ∈ D,op b at h
  rw [← hv,chowCharacterAt_evaluate,h,LinearMap.sum_apply,map_sum]
  rw [← Finset.sum_attach D (fun b ↦ rationalChowEval s (p-i) (op b v))]
  apply Finset.sum_congr rfl
  intro b _
  rw [chowCharacterAt_evaluate,chowCharacterAt_evaluate,transport_eval]
  · rfl
  · have hb := Finset.mem_antidiagonal.mp b.property
    omega

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization.Relative
