/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Geometry.EtaleMotives.RationalChowCharacter

/-! # The Chern character on ordinary rational Chow groups in each dimension

The tensor and short-exact identities hold on each ℚ ⊗ CH_p itself.
Evaluation and inclusion of one degree are scalar-extended separately; no
identification of a tensor product with an infinite product is needed. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.Geometry.EtaleMotives.Projectivization.Relative
open ProjectiveSpace TensorChangeBase
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}} (s : X ⟶ Spec (.of K))
  [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

abbrev rationalChow (p : ℤ) := TensorProduct ℤ ℚ (fieldChow s p)

def rationalChowEval (p : ℤ) : TensorProduct ℤ ℚ (fieldChowFamily s) →ₗ[ℚ] rationalChow s p :=
  let u : fieldChowFamily s →+ fieldChow s p := Pi.evalAddMonoidHom _ p
  u.toIntLinearMap.baseChange ℚ

def rationalChowSingle (p : ℤ) : rationalChow s p →ₗ[ℚ] TensorProduct ℤ ℚ (fieldChowFamily s) :=
  letI := noetherianOverField s
  (Graded.single s p).toIntLinearMap.baseChange ℚ

omit [IsSeparated s] in
theorem rationalChowEval_single (p : ℤ) (a : rationalChow s p) :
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
    cast (congrArg (rationalChow s) w) (rationalChowEval s a v) = rationalChowEval s b v := by
  subst b; rfl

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
    (i : ℕ) (p : ℤ) (a : rationalChow s p) :
    chowCharacterAt s (actual E F) (r*n) (he.tensor hf) i p a =
      ∑ b ∈ (Finset.antidiagonal i).attach,
        cast (congrArg (rationalChow s)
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
  change chowCharacterComponent s (actual E F) (r*n) (he.tensor hf) i = ∑ b ∈ D,op b at h
  rw [← hv,chowCharacterAt_evaluate,h,LinearMap.sum_apply,map_sum]
  rw [← Finset.sum_attach D (fun b ↦ rationalChowEval s (p-i) (op b v))]
  apply Finset.sum_congr rfl
  intro b _
  rw [chowCharacterAt_evaluate,chowCharacterAt_evaluate,transport_eval]
  · rfl
  · have hb := Finset.mem_antidiagonal.mp b.property
    omega

end TruthMines.Core.Geometry.EtaleMotives.Projectivization.Relative
