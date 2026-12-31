module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.AtiyahTensorExtensions
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.AtiyahPrincipalSymbol

/-! # The left action in the true first principal-parts module
The underlying right module splits, but multiplication on the left
has an off-diagonal Kähler differential term. This is the essential
distinction for classifying first-order operators.
-/
@[expose] public noncomputable section
open CategoryTheory
open scoped TensorProduct ChangeOfRings
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah
open DiagonalDegreeOne SignedBar
universe u
variable {k : Type u} [CommRing k] (A : CommAlgCat.{u} k)
attribute [local instance] rightJetAlgebra rightJetModule rightJetDistrib rightJetSMul
  envelopeJetAlg envelopeJetComm groundJetComm groundEnvelopeJetTower groundRightJetTower
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

abbrev leftJetCoefficient (M : ModuleCat.{u} A) :=
  (ModuleCat.restrictScalars (Algebra.TensorProduct.includeLeft : A →ₐ[k] Envelope k A).toRingHom).obj
    (jetCoefficient A M)

/-- Coefficient of the conormal summand in the canonical *right* splitting. -/
def rightJetCotangent : principalParts k A →ₗ[A] Ω[A⁄k] := (rightJetSplitting A).r.hom

theorem rightJetCotangent_conormal (v : Ω[A⁄k]) :
    rightJetCotangent A (rightConormal A v) = v :=
  ConcreteCategory.congr_hom (rightJetSplitting A).f_r v

theorem rightJetCotangent_one : rightJetCotangent A 1 = 0 := by
  have h := ConcreteCategory.congr_hom (rightJetSplitting A).s_r (1 : A)
  change rightJetCotangent A (rightSection A 1) = 0 at h
  exact (congrArg (rightJetCotangent A) (map_one (rightJetEntry A)).symm).trans h

/-- Multiplication by any jet on a conormal element acts by the reduction
of that jet, a consequence of the genuine enveloping-linear conormal. -/
theorem mul_rightConormal (j : principalParts k A) (v : Ω[A⁄k]) :
    j * rightConormal A v = rightConormal A ((rightReduction A j) • v) := by
  obtain ⟨t,rfl⟩ := Ideal.Quotient.mk_surjective j
  have h := (conormalInclusion k A).hom.map_smul t
    (show symmCoefficient k A (ModuleCat.of A Ω[A⁄k]) from v)
  exact h.symm

def leftJetEntry : A →ₐ[k] principalParts k A :=
  (Ideal.Quotient.mkₐ k ((KaehlerDifferential.ideal k A)^2)).comp Algebra.TensorProduct.includeLeft

theorem leftJet_mul (a : A) (j : principalParts k A) :
    leftJetEntry A a * j = a • j + rightConormal A (rightReduction A j • KaehlerDifferential.D k A a) := by
  rw [← mul_rightConormal, mul_comm j]
  have h : leftJetEntry A a - rightJetEntry A a = rightConormal A (KaehlerDifferential.D k A a) := by
    change _ = conormalInclusion k A (KaehlerDifferential.D k A a)
    rw [conormalInclusion_D, map_sub]
    rfl
  change leftJetEntry A a * j = rightJetEntry A a * j + _ * j
  rw [← h, sub_mul]
  abel

/-- Coordinates on principal parts used only as additive/right-linear
maps: the differential term below prevents a false left splitting. -/
def jetCotangentCoord (M : ModuleCat.{u} A) :
    principalParts k A ⊗[A] M →ₗ[A] Ω[A⁄k] ⊗[A] M := (rightJetCotangent A).rTensor M

def jetValueCoord (M : ModuleCat.{u} A) :
    principalParts k A ⊗[A] M →ₗ[A] M :=
  (TensorProduct.lid A M).toLinearMap.comp ((rightReduction A).rTensor M)

theorem left_action_value (M : ModuleCat.{u} A) (a : A) (t : leftJetCoefficient A M) :
    jetValueCoord A M (a • t : leftJetCoefficient A M) = a • jetValueCoord A M t := by
  let l := (Algebra.TensorProduct.includeLeft : A →ₐ[k] Envelope k A)
  have h := (coefficientReduction A M).hom.map_smul (l a) (show jetCoefficient A M from t)
  change jetValueCoord A M _ = multiplication k A (a ⊗ₜ[k] (1:A)) • _ at h
  have hμ : multiplication k A (a ⊗ₜ[k] (1:A)) = a := by
    change Algebra.TensorProduct.lmul' k (a ⊗ₜ[k] (1:A)) = a
    rw [Algebra.TensorProduct.lmul'_apply_tmul, mul_one]
  rw [hμ] at h
  exact h

theorem left_action_cotangent (M : ModuleCat.{u} A) (a : A) (t : leftJetCoefficient A M) :
    jetCotangentCoord A M (a • t : leftJetCoefficient A M) =
      a • jetCotangentCoord A M t + KaehlerDifferential.D k A a ⊗ₜ[A] jetValueCoord A M t := by
  induction (show principalParts k A ⊗[A] M from t) using TensorProduct.inductionOn with
  | add x y hx hy => simp only [smul_add, map_add, TensorProduct.tmul_add, hx, hy]; abel
  | tmul j m =>
    change (rightJetCotangent A (leftJetEntry A a * j)) ⊗ₜ[A] m =
      a • ((rightJetCotangent A j) ⊗ₜ[A] m) + KaehlerDifferential.D k A a ⊗ₜ[A] ((rightReduction A j) • m)
    rw [leftJet_mul, map_add, map_smul, rightJetCotangent_conormal, TensorProduct.add_tmul]
    exact congrArg₂ (· + ·) (TensorProduct.smul_tmul' a _ _).symm (TensorProduct.smul_tmul _ _ _)

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah
