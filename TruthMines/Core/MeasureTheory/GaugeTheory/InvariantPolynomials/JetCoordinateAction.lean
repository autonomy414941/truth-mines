module

public import TruthMines.Core.MeasureTheory.GaugeTheory.InvariantPolynomials.CoordinateSecondJet
public import TruthMines.Core.MeasureTheory.GaugeTheory.InvariantPolynomials.GaugeJetKernel
public import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Tactic.Module

/-! # Coordinate covariance of connection and logarithmic gauge jets

The same second-jet chain rule acts on the first connection jet and
on the logarithm of an identity-valued second gauge jet. The two
actions intertwine the inhomogeneous gauge transformation.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.InvariantPolynomials

variable {I L : Type*} [Fintype I] [LieRing L] [LieAlgebra ℝ L]

open Module

variable {M : Type*} [AddCommGroup M] [Module ℝ M]

 /-- Interpret the first coordinate coefficients of a jet as its
actual linear Taylor coefficient, by the standard-basis equivalence. -/
def jetLinearCoefficient (f : I → M) : (I → ℝ) →ₗ[ℝ] M :=
  (Pi.basisFun ℝ I).constr ℝ f

/-- Interpret the second coordinate coefficients of a jet as its
actual bilinear Taylor coefficient. -/
def jetBilinearCoefficient (f : I → I → M) :
    (I → ℝ) →ₗ[ℝ] (I → ℝ) →ₗ[ℝ] M :=
  jetLinearCoefficient (fun i => jetLinearCoefficient (f i))

@[simp] private theorem lin_basis (f : I → M) (i : I) :
    jetLinearCoefficient f (Pi.basisFun ℝ I i) = f i := Basis.constr_basis _ _ _ _

@[simp] private theorem bil_basis (f : I → I → M) (i j : I) :
    jetBilinearCoefficient f (Pi.basisFun ℝ I i) (Pi.basisFun ℝ I j) = f i j := by simp [jetBilinearCoefficient]

private theorem lin_eq (f : I → M) (B : (I → ℝ) →ₗ[ℝ] M)
    (h : ∀ i, f i = B (Pi.basisFun ℝ I i)) : jetLinearCoefficient f = B :=
  (Pi.basisFun ℝ I).constr_eq ℝ h

private theorem bil_eq (f : I → I → M) (B : (I → ℝ) →ₗ[ℝ] (I → ℝ) →ₗ[ℝ] M)
    (h : ∀ i j, f i j = B (Pi.basisFun ℝ I i) (Pi.basisFun ℝ I j)) : jetBilinearCoefficient f = B := by
  apply (Pi.basisFun ℝ I).ext
  intro i
  apply (Pi.basisFun ℝ I).ext
  intro j
  simp only [bil_basis, h]

private theorem lin_apply (f : I → M) (x : (I → ℝ)) : jetLinearCoefficient f x = ∑ a, x a • f a := by
  classical
  rw [jetLinearCoefficient, Basis.constr_apply, Finsupp.sum_fintype]
  · simp_rw [Pi.basisFun_repr]
  · intro a
    simp

private theorem bil_apply (f : I → I → M) (x y : (I → ℝ)) :
    jetBilinearCoefficient f x y = ∑ a, ∑ c, (x a * y c) • f a c := by
  simp only [jetBilinearCoefficient, lin_apply, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum, smul_smul]

theorem jetBilinearCoefficient_symmetric (f : I → I → M) (hf : ∀ i j, f i j = f j i)
    (x y : (I → ℝ)) : jetBilinearCoefficient f x y = jetBilinearCoefficient f y x := by
  have e : jetBilinearCoefficient f = (jetBilinearCoefficient f).flip := by
    apply bil_eq
    intro i j
    simp [hf i j]
  exact congrArg (fun B : (I → ℝ) →ₗ[ℝ] (I → ℝ) →ₗ[ℝ] M => B x y) e

/-- Pullback of a first connection jet by an invertible second
coordinate jet. Uses the genuine chain rule on its linear and bilinear
Taylor coefficients. -/
def coordinateJetPullback (q : CoordinateSecondJet (I → ℝ))
    (J : ConnectionFirstJet I L) : ConnectionFirstJet I L where
  A i := jetLinearCoefficient J.A (q.linear (Pi.basisFun ℝ I i))
  D i j := jetBilinearCoefficient J.D (q.linear (Pi.basisFun ℝ I i)) (q.linear (Pi.basisFun ℝ I j)) +
    jetLinearCoefficient J.A (q.hessian (Pi.basisFun ℝ I i) (Pi.basisFun ℝ I j))

/-- The chain rule action is exactly the coordinate-array action used
in the curvature formula. Invertibility is built into the parameter. -/
theorem coordinateJetPullback_eq (q : CoordinateSecondJet (I → ℝ))
    (J : ConnectionFirstJet I L) :
    coordinateJetPullback q J =
      coordinatePullbackFirstJet (fun a i => q.linear (Pi.basisFun ℝ I i) a)
        (fun a i j => q.hessian (Pi.basisFun ℝ I i) (Pi.basisFun ℝ I j) a) J := by
  apply ConnectionFirstJet.ext
  · funext i
    exact lin_apply _ _
  · funext i j
    simp only [coordinateJetPullback,coordinatePullbackFirstJet,bil_apply,lin_apply]

private theorem lin_pullback (q : CoordinateSecondJet ((I → ℝ))) (J : ConnectionFirstJet I L) :
    jetLinearCoefficient (coordinateJetPullback q J).A = (jetLinearCoefficient J.A).comp q.linear.toLinearMap :=
  lin_eq _ _ (fun _ => rfl)

private theorem bil_pullback (q : CoordinateSecondJet ((I → ℝ))) (J : ConnectionFirstJet I L) :
    jetBilinearCoefficient (coordinateJetPullback q J).D =
      (jetBilinearCoefficient J.D).compl₁₂ q.linear.toLinearMap q.linear.toLinearMap +
        q.hessian.compr₂ₛₗ (jetLinearCoefficient J.A) :=
  bil_eq _ _ (fun _ _ => rfl)

theorem coordinateJetPullback_one (J : ConnectionFirstJet I L) :
    coordinateJetPullback 1 J = J := by
  apply ConnectionFirstJet.ext
  · funext i
    simp [coordinateJetPullback]
  · funext i j
    simp [coordinateJetPullback]

theorem coordinateJetPullback_mul (q p : CoordinateSecondJet ((I → ℝ)))
    (J : ConnectionFirstJet I L) :
    coordinateJetPullback (q * p) J = coordinateJetPullback q (coordinateJetPullback p J) := by
  apply ConnectionFirstJet.ext
  · funext i
    change jetLinearCoefficient J.A (p.linear (q.linear (Pi.basisFun ℝ I i))) =
      jetLinearCoefficient (coordinateJetPullback p J).A (q.linear (Pi.basisFun ℝ I i))
    rw [lin_pullback]
    rfl
  · funext i j
    change jetBilinearCoefficient J.D ((q*p).linear (Pi.basisFun ℝ I i)) ((q*p).linear (Pi.basisFun ℝ I j)) +
        jetLinearCoefficient J.A ((q*p).hessian (Pi.basisFun ℝ I i) (Pi.basisFun ℝ I j)) =
      jetBilinearCoefficient (coordinateJetPullback p J).D (q.linear (Pi.basisFun ℝ I i)) (q.linear (Pi.basisFun ℝ I j)) +
        jetLinearCoefficient (coordinateJetPullback p J).A (q.hessian (Pi.basisFun ℝ I i) (Pi.basisFun ℝ I j))
    simp only [CoordinateSecondJet.mul_linear, CoordinateSecondJet.mul_hessian,
      lin_pullback,bil_pullback,LinearMap.add_apply,LinearMap.compl₁₂_apply,
      LinearMap.compr₂ₛₗ_apply,LinearMap.comp_apply,LinearEquiv.coe_coe,map_add]
    abel

instance : MulAction (CoordinateSecondJet (I → ℝ)) (ConnectionFirstJet I L) where
  smul := coordinateJetPullback
  one_smul := coordinateJetPullback_one
  mul_smul := coordinateJetPullback_mul

/-- The pullback of an identity-valued logarithmic gauge jet. The
second Taylor coefficient remains symmetric. -/
def coordinateGaugePullback (q : CoordinateSecondJet (I → ℝ))
    (u : IdentityGaugeSecondJet I L) : IdentityGaugeSecondJet I L where
  first := (coordinateJetPullback q (⟨u.first,u.second⟩ : ConnectionFirstJet I L)).A
  second := (coordinateJetPullback q (⟨u.first,u.second⟩ : ConnectionFirstJet I L)).D
  symmetric i j := by
    change jetBilinearCoefficient u.second (q.linear (Pi.basisFun ℝ I i)) (q.linear (Pi.basisFun ℝ I j)) +
        jetLinearCoefficient u.first (q.hessian (Pi.basisFun ℝ I i) (Pi.basisFun ℝ I j)) =
      jetBilinearCoefficient u.second (q.linear (Pi.basisFun ℝ I j)) (q.linear (Pi.basisFun ℝ I i)) +
        jetLinearCoefficient u.first (q.hessian (Pi.basisFun ℝ I j) (Pi.basisFun ℝ I i))
    rw [jetBilinearCoefficient_symmetric _ u.symmetric (q.linear (Pi.basisFun ℝ I i)) (q.linear (Pi.basisFun ℝ I j)),
      q.symmetric (Pi.basisFun ℝ I i) (Pi.basisFun ℝ I j)]

private def underlying (u : IdentityGaugeSecondJet I L) : ConnectionFirstJet I L :=
  ⟨u.first,u.second⟩

omit [Fintype I] [LieRing L] [LieAlgebra ℝ L] in
private theorem underlying_inj : Function.Injective (underlying (I:=I) (L:=L)) :=
  fun _ _ h => IdentityGaugeSecondJet.ext
    (congrArg ConnectionFirstJet.A h) (congrArg ConnectionFirstJet.D h)

private theorem underlying_pullback (q : CoordinateSecondJet ((I → ℝ))) (u : IdentityGaugeSecondJet I L) :
    underlying (coordinateGaugePullback q u) = coordinateJetPullback q (underlying u) := rfl

@[simp] theorem coordinateGaugePullback_one (u : IdentityGaugeSecondJet I L) :
    coordinateGaugePullback 1 u = u := underlying_inj (coordinateJetPullback_one (underlying u))

theorem coordinateGaugePullback_mul (q p : CoordinateSecondJet ((I → ℝ))) (u : IdentityGaugeSecondJet I L) :
    coordinateGaugePullback (q*p) u = coordinateGaugePullback q (coordinateGaugePullback p u) := by
  apply underlying_inj
  simp only [underlying_pullback,coordinateJetPullback_mul]

private def bracketBilinear (F G : (I → ℝ) →ₗ[ℝ] L) : (I → ℝ) →ₗ[ℝ] (I → ℝ) →ₗ[ℝ] L :=
  LinearMap.mk₂ ℝ (fun x y => ⁅F x,G y⁆)
    (fun x x' y => by rw [map_add,add_lie])
    (fun c x y => by rw [map_smul,smul_lie])
    (fun x y y' => by rw [map_add,lie_add])
    (fun c x y => by rw [map_smul,lie_smul])

private theorem lin_gaugeAct (u : IdentityGaugeSecondJet I L) (J : ConnectionFirstJet I L) :
    jetLinearCoefficient (gaugeFirstJetAct u J).A = jetLinearCoefficient J.A - jetLinearCoefficient u.first :=
  lin_eq _ _ (fun _ => by simp [gaugeFirstJetAct])

private theorem bil_gaugeAct (u : IdentityGaugeSecondJet I L) (J : ConnectionFirstJet I L) :
    jetBilinearCoefficient (gaugeFirstJetAct u J).D = jetBilinearCoefficient J.D + bracketBilinear (jetLinearCoefficient u.first) (jetLinearCoefficient J.A) -
      (1/2 : ℝ) • bracketBilinear (jetLinearCoefficient u.first) (jetLinearCoefficient u.first) - jetBilinearCoefficient u.second :=
  bil_eq _ _ (fun _ _ => by simp [gaugeFirstJetAct,bracketBilinear])

private theorem lin_gaugePullback (q : CoordinateSecondJet ((I → ℝ))) (u : IdentityGaugeSecondJet I L) :
    jetLinearCoefficient (coordinateGaugePullback q u).first = (jetLinearCoefficient u.first).comp q.linear.toLinearMap :=
  lin_pullback q (underlying u)

private theorem bil_gaugePullback (q : CoordinateSecondJet ((I → ℝ))) (u : IdentityGaugeSecondJet I L) :
    jetBilinearCoefficient (coordinateGaugePullback q u).second =
      (jetBilinearCoefficient u.second).compl₁₂ q.linear.toLinearMap q.linear.toLinearMap +
        q.hessian.compr₂ₛₗ (jetLinearCoefficient u.first) :=
  bil_pullback q (underlying u)

/-- Compatibility of the coordinate and gauge transformations, with
both the Hessian and bracket corrections retained. -/
theorem coordinateJetPullback_gaugeFirstJetAct (q : CoordinateSecondJet ((I → ℝ)))
    (u : IdentityGaugeSecondJet I L) (J : ConnectionFirstJet I L) :
    coordinateJetPullback q (gaugeFirstJetAct u J) =
      gaugeFirstJetAct (coordinateGaugePullback q u) (coordinateJetPullback q J) := by
  apply ConnectionFirstJet.ext
  · funext i
    change jetLinearCoefficient (gaugeFirstJetAct u J).A (q.linear (Pi.basisFun ℝ I i)) =
      jetLinearCoefficient J.A (q.linear (Pi.basisFun ℝ I i)) - jetLinearCoefficient u.first (q.linear (Pi.basisFun ℝ I i))
    rw [lin_gaugeAct]
    rfl
  · funext i j
    change jetBilinearCoefficient (gaugeFirstJetAct u J).D (q.linear (Pi.basisFun ℝ I i)) (q.linear (Pi.basisFun ℝ I j)) +
        jetLinearCoefficient (gaugeFirstJetAct u J).A (q.hessian (Pi.basisFun ℝ I i) (Pi.basisFun ℝ I j)) =
      jetBilinearCoefficient J.D (q.linear (Pi.basisFun ℝ I i)) (q.linear (Pi.basisFun ℝ I j)) +
        jetLinearCoefficient J.A (q.hessian (Pi.basisFun ℝ I i) (Pi.basisFun ℝ I j)) +
        ⁅jetLinearCoefficient u.first (q.linear (Pi.basisFun ℝ I i)), jetLinearCoefficient J.A (q.linear (Pi.basisFun ℝ I j))⁆ -
        (1/2 : ℝ) • ⁅jetLinearCoefficient u.first (q.linear (Pi.basisFun ℝ I i)),jetLinearCoefficient u.first (q.linear (Pi.basisFun ℝ I j))⁆ -
        (jetBilinearCoefficient u.second (q.linear (Pi.basisFun ℝ I i)) (q.linear (Pi.basisFun ℝ I j)) +
          jetLinearCoefficient u.first (q.hessian (Pi.basisFun ℝ I i) (Pi.basisFun ℝ I j)))
    simp only [bil_gaugeAct,lin_gaugeAct,LinearMap.add_apply,LinearMap.sub_apply,
      LinearMap.smul_apply,bracketBilinear,LinearMap.mk₂_apply]
    abel

/-- Pullback by a coordinate two-jet acts by automorphisms on the full
identity-valued second gauge-jet group, not only on curvature values. -/
def coordinateGaugeAut (q : CoordinateSecondJet ((I → ℝ))) : MulAut (IdentityGaugeSecondJet I L) where
  toFun := coordinateGaugePullback q
  invFun := coordinateGaugePullback q⁻¹
  left_inv u := by rw [← coordinateGaugePullback_mul, inv_mul_cancel, coordinateGaugePullback_one]
  right_inv u := by rw [← coordinateGaugePullback_mul, mul_inv_cancel, coordinateGaugePullback_one]
  map_mul' v u := by
    let J : ConnectionFirstJet I L := ⟨fun _ => 0,fun _ _ => 0⟩
    apply IdentityGaugeSecondJet.gaugeFirstJetAct_injective (coordinateJetPullback q J)
    change gaugeFirstJetAct (coordinateGaugePullback q (gaugeSecondJetCompose v u)) (coordinateJetPullback q J) =
      gaugeFirstJetAct (gaugeSecondJetCompose (coordinateGaugePullback q v) (coordinateGaugePullback q u))
        (coordinateJetPullback q J)
    rw [← coordinateJetPullback_gaugeFirstJetAct,
      gaugeFirstJetAct_compose,coordinateJetPullback_gaugeFirstJetAct,
      coordinateJetPullback_gaugeFirstJetAct,gaugeFirstJetAct_compose]

/-- The true coordinate second-jet action homomorphism to gauge-kernel
automorphisms, used to form the prolongation semidirect product. -/
def coordinateGaugeAction : CoordinateSecondJet ((I → ℝ)) →* MulAut (IdentityGaugeSecondJet I L) where
  toFun := coordinateGaugeAut
  map_one' := by apply MulEquiv.ext; intro u; exact coordinateGaugePullback_one u
  map_mul' q p := by apply MulEquiv.ext; intro u; exact coordinateGaugePullback_mul q p u

end TruthMines.Core.MeasureTheory.GaugeTheory.InvariantPolynomials
