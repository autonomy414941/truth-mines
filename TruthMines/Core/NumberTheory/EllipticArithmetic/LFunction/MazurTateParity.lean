module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction.MazurTateFricke
public import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Fricke parity in the augmentation filtration

Inversion acts on the j-th graded augmentation layer by (-1)^j.
Multiplication by a group element acts trivially on that layer. For a
weight-two Mazur–Tate element, the integral Fricke functional equation
therefore forces descent by one step when its sign is wrong for that
layer and 2 is invertible. This is the augmentation argument in Ota,
*On the rank-part of the Mazur–Tate refined conjecture for higher weight
modular forms*, §7.2; no identification with a Selmer rank is assumed.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.MazurTate

open IntegralFricke OrdinarySymbolMeasure

section GroupRing

variable (R G : Type*) [CommRing R] [CommGroup G]

local notation "𝔄" => MonoidAlgebra R G

/-- The usual augmentation, obtained from the trivial monoid homomorphism. -/
def augmentationHom : 𝔄 →ₐ[R] R := MonoidAlgebra.lift R R G 1

/-- The usual augmentation ideal in the native group ring. -/
def augmentationIdeal : Ideal 𝔄 := RingHom.ker (augmentationHom R G).toRingHom

local notation "𝔪" => augmentationIdeal R G
local notation "ι" => MonoidAlgebra.mapDomainAlgHom R R (invMonoidHom : G →* G)

@[simp] theorem augmentationHom_of (g : G) : augmentationHom R G (MonoidAlgebra.of R G g) = 1 := by
  simp [augmentationHom]

private theorem inverse_of (g : G) :
    ι (MonoidAlgebra.of R G g) = MonoidAlgebra.of R G g⁻¹ := by
  change MonoidAlgebra.mapDomain (fun t : G ↦ t⁻¹) (MonoidAlgebra.single g (1 : R)) = _
  exact MonoidAlgebra.mapDomain_single

@[simp] theorem augmentationHom_inverse (x : 𝔄) : augmentationHom R G (ι x) = augmentationHom R G x := by
  refine MonoidAlgebra.induction_on (motive := fun t ↦
    augmentationHom R G (ι t) = augmentationHom R G t) x ?_ ?_ ?_
  · intro g
    rw [inverse_of, augmentationHom_of, augmentationHom_of]
  · intro a b ha hb
    simp only [map_add, ha, hb]
  · intro a b hb
    simp only [map_smul, hb]

theorem basis_sub_one_mem_augmentation (g : G) : MonoidAlgebra.of R G g - 1 ∈ 𝔪 := by
  change augmentationHom R G (MonoidAlgebra.of R G g - 1) = 0
  rw [map_sub, augmentationHom_of, map_one, sub_self]

private theorem inverse_add_sub_aug_mem_sq (x : 𝔄) :
    ι x + x - (2 : 𝔄) * algebraMap R 𝔄 (augmentationHom R G x) ∈ 𝔪 ^ 2 := by
  refine MonoidAlgebra.induction_on (motive := fun t ↦
    ι t + t - (2 : 𝔄) * algebraMap R 𝔄 (augmentationHom R G t) ∈ 𝔪 ^ 2) x ?_ ?_ ?_
  · intro g
    rw [inverse_of, augmentationHom_of, map_one, mul_one]
    let b : 𝔄 := MonoidAlgebra.of R G g
    let c : 𝔄 := MonoidAlgebra.of R G g⁻¹
    have hcb : c * b = 1 := by
      change MonoidAlgebra.of R G g⁻¹ * MonoidAlgebra.of R G g = 1
      rw [← map_mul, inv_mul_cancel, map_one]
    change c + b - 2 ∈ 𝔪 ^ 2
    have h : c * (b - 1)^2 = c + b - 2 := by
      linear_combination (b - 2) * hcb
    rw [← h]
    exact (𝔪 ^ 2).mul_mem_left _ (Ideal.pow_mem_pow (basis_sub_one_mem_augmentation R G g) 2)
  · intro a b ha hb
    simp only [map_add]
    convert (𝔪 ^ 2).add_mem ha hb using 1
    ring
  · intro a b hb
    simp only [Algebra.smul_def, map_mul, AlgHom.commutes, Algebra.algebraMap_self_apply]
    convert (𝔪 ^ 2).mul_mem_left (algebraMap R 𝔄 a) hb using 1
    ring

private theorem inverse_add_mem_sq {x : 𝔄} (hx : x ∈ 𝔪) : ι x + x ∈ 𝔪 ^ 2 := by
  change augmentationHom R G x = 0 at hx
  simpa only [hx, map_zero, mul_zero, sub_zero] using inverse_add_sub_aug_mem_sq R G x

/-- Inversion is multiplication by (-1)^j on the j-th augmentation layer. -/
theorem inverse_sub_sign_mem_augmentation_succ (j : ℕ) {x : 𝔄} (hx : x ∈ 𝔪 ^ j) :
    ι x - (-1 : 𝔄)^j * x ∈ 𝔪 ^ (j+1) := by
  induction j generalizing x with
  | zero =>
    change ι x - (-1 : 𝔄)^0 * x ∈ 𝔪 ^ 1
    rw [pow_zero, one_mul, pow_one]
    change augmentationHom R G (ι x - x) = 0
    rw [map_sub, augmentationHom_inverse, sub_self]
  | succ j ih =>
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      have hb' : ι b ∈ 𝔪 := by
        change augmentationHom R G b = 0 at hb
        change augmentationHom R G (ι b) = 0
        simpa only [augmentationHom_inverse] using hb
      have h₁ : (ι a - (-1 : 𝔄)^j * a) * ι b ∈ 𝔪 ^ (j+1+1) := by
        rw [pow_succ]
        exact Ideal.mul_mem_mul (ih ha) hb'
      have h₂ : ((-1 : 𝔄)^j * a) * (ι b + b) ∈ 𝔪 ^ (j+1+1) := by
        change _ ∈ 𝔪 ^ (j+2)
        rw [pow_add]
        exact Ideal.mul_mem_mul ((𝔪 ^ j).mul_mem_left _ ha) (inverse_add_mem_sq R G hb)
      simp only [map_mul, pow_succ (-1 : 𝔄)]
      convert (𝔪 ^ (j+1+1)).add_mem h₁ h₂ using 1
      ring
    · intro a b ha hb
      simp only [map_add]
      convert (𝔪 ^ (j+1+1)).add_mem ha hb using 1
      ring

private theorem inverse_mem_augmentation_pow (j : ℕ) {x : 𝔄} (hx : x ∈ 𝔪 ^ j) : ι x ∈ 𝔪 ^ j := by
  have hd : ι x - (-1 : 𝔄)^j*x ∈ 𝔪 ^ j :=
    Ideal.pow_le_pow_right (Nat.le_succ j) (inverse_sub_sign_mem_augmentation_succ R G j hx)
  convert (𝔪 ^ j).add_mem hd ((𝔪 ^ j).mul_mem_left ((-1 : 𝔄)^j) hx) using 1
  ring

/-- The same congruence holds after multiplication by any basis unit:
the unit acts trivially on the graded augmentation layer. -/
theorem basis_mul_inverse_sub_sign_mem_augmentation_succ (g : G) (j : ℕ)
    {x : 𝔄} (hx : x ∈ 𝔪 ^ j) :
    MonoidAlgebra.of R G g * ι x - (-1 : 𝔄)^j*x ∈ 𝔪 ^ (j+1) := by
  have hd : (MonoidAlgebra.of R G g - 1) * ι x ∈ 𝔪 ^ (j+1) := by
    rw [mul_comm, pow_succ]
    exact Ideal.mul_mem_mul (inverse_mem_augmentation_pow R G j hx)
      (basis_sub_one_mem_augmentation R G g)
  convert (𝔪 ^ (j+1)).add_mem hd (inverse_sub_sign_mem_augmentation_succ R G j hx) using 1
  ring

private theorem mem_augmentation_succ_of_opposite_sign (g : G) (j : ℕ)
    (h2 : IsUnit (2 : R)) {x : 𝔄} (hx : x ∈ 𝔪 ^ j)
    (hs : MonoidAlgebra.of R G g * ι x = -((-1 : 𝔄)^j*x)) : x ∈ 𝔪 ^ (j+1) := by
  have hd := basis_mul_inverse_sub_sign_mem_augmentation_succ R G g j hx
  rw [hs] at hd
  have h2' : IsUnit (2 : 𝔄) := by simpa only [map_ofNat] using h2.map (algebraMap R 𝔄)
  have hu : IsUnit ((-(2 : 𝔄)) * (-1 : 𝔄)^j) :=
    h2'.neg.mul ((isUnit_one (M := 𝔄)).neg.pow j)
  refine ((𝔪 ^ (j+1)).unit_mul_mem_iff_mem hu).mp ?_
  convert hd using 1
  ring

variable {G} {H : Type*} [CommGroup H]

private theorem mapDomain_inverse_commutes (q : G →* H) (x : 𝔄) :
    MonoidAlgebra.mapDomainRingHom R q (ι x) =
    MonoidAlgebra.mapDomainAlgHom R R (invMonoidHom : H →* H)
      (MonoidAlgebra.mapDomainRingHom R q x) := by
  have h : q.comp (invMonoidHom : G →* G) = (invMonoidHom : H →* H).comp q := by
    ext u
    exact map_inv q u
  have he := congrArg (fun f : G →* H ↦ MonoidAlgebra.mapDomainRingHom R f) h
  rw [MonoidAlgebra.mapDomainRingHom_comp, MonoidAlgebra.mapDomainRingHom_comp] at he
  simpa only [RingHom.comp_apply, MonoidAlgebra.mapDomainRingHom_apply,
    MonoidAlgebra.mapDomainAlgHom_apply] using congrFun (congrArg DFunLike.coe he) x

private theorem mapDomain_opposite_sign (q : G →* H) (g : G) (j : ℕ) {x : 𝔄}
    (hs : MonoidAlgebra.of R G g * ι x = -((-1 : 𝔄)^j * x)) :
    MonoidAlgebra.of R H (q g) * MonoidAlgebra.mapDomainAlgHom R R (invMonoidHom : H →* H)
        (MonoidAlgebra.mapDomainRingHom R q x) =
      -((-1 : MonoidAlgebra R H)^j * MonoidAlgebra.mapDomainRingHom R q x) := by
  have h := congrArg (MonoidAlgebra.mapDomainRingHom R q) hs
  simp only [map_mul, map_neg, map_pow, map_one] at h
  rw [mapDomain_inverse_commutes] at h
  simpa only [MonoidAlgebra.of_apply, MonoidAlgebra.mapDomainRingHom_apply,
    MonoidAlgebra.mapDomain_single] using h

end GroupRing

variable (R : Type*) [CommRing R]


private theorem thetaAtConductor_smul (N m : ℕ) [NeZero m] (a : R)
    (φ : WeightTwoSymbols (Gamma0Projective N) →ₗ[ℤ] R) :
    thetaAtConductor R N m (a • φ) = a • thetaAtConductor R N m φ := by
  ext u
  simp only [thetaAtConductor_coeff, MonoidAlgebra.coeff_smul_apply, symbolAt, LinearMap.smul_apply]

/-- The wrong-sign augmentation layer of a Fricke eigensymbol
vanishes after any group quotient, in particular on the cyclotomic
p-primary quotient. The filtration hypothesis is on the image itself. -/
theorem map_thetaAtConductor_mem_augmentation_succ_of_fricke (N m j : ℕ) [NeZero N] [NeZero m]
    (hNm : Nat.Coprime N m) (h2 : IsUnit (2 : R)) {H : Type*} [CommGroup H] (q : (ZMod m)ˣ →* H)
    (φ : WeightTwoSymbols (Gamma0Projective N) →ₗ[ℤ] R)
    (he : φ.comp (weightTwoFricke N) = (-1 : R)^j • φ)
    (hx : MonoidAlgebra.mapDomainRingHom R q (thetaAtConductor R N m φ) ∈ (augmentationIdeal R H)^j) :
    MonoidAlgebra.mapDomainRingHom R q (thetaAtConductor R N m φ) ∈ (augmentationIdeal R H)^(j+1) := by
  refine mem_augmentation_succ_of_opposite_sign R H (q (negLevelUnit N m hNm)⁻¹) j h2 hx ?_
  apply mapDomain_opposite_sign R q (negLevelUnit N m hNm)⁻¹ j
  have h := thetaAtConductor_fricke R N m hNm φ
  rw [he, thetaAtConductor_smul, Algebra.smul_def, map_pow, map_neg, map_one] at h
  simpa only [neg_neg, MonoidAlgebra.of_apply, MonoidAlgebra.mapDomainAlgHom_apply,
    invertTheta, MonoidAlgebra.mapDomainRingHom_apply] using (congrArg Neg.neg h).symm

/-- A Fricke eigensymbol of sign (-1)^j has the opposite theta sign
on the j-th augmentation layer. When 2 is invertible, membership in
the j-th power then implies membership in the next power. -/
theorem thetaAtConductor_mem_augmentation_succ_of_fricke (N m j : ℕ) [NeZero N] [NeZero m]
    (hNm : Nat.Coprime N m) (h2 : IsUnit (2 : R))
    (φ : WeightTwoSymbols (Gamma0Projective N) →ₗ[ℤ] R)
    (he : φ.comp (weightTwoFricke N) = (-1 : R)^j • φ)
    (hx : thetaAtConductor R N m φ ∈ (augmentationIdeal R (ZMod m)ˣ)^j) :
    thetaAtConductor R N m φ ∈ (augmentationIdeal R (ZMod m)ˣ)^(j+1) := by
  simpa only [MonoidAlgebra.mapDomainRingHom_id, RingHom.id_apply] using
    map_thetaAtConductor_mem_augmentation_succ_of_fricke R N m j hNm h2
      (.id (ZMod m)ˣ) φ he (by simpa only [MonoidAlgebra.mapDomainRingHom_id, RingHom.id_apply] using hx)

variable (p : ℕ) [Fact p.Prime]

omit [Fact p.Prime] in
private theorem theta_smul (N n : ℕ) (a : R) (φ : WeightTwoSymbols (Gamma0Projective N) →ₗ[ℤ] R) :
    theta p R N n (a • φ) = a • theta p R N n φ := by
  ext u
  simp only [theta_coeff, MonoidAlgebra.coeff_smul_apply, symbolAt, LinearMap.smul_apply]

omit [Fact p.Prime] in
private theorem stabilizedTheta_smul (N n : ℕ) (α : Rˣ) (a : R)
    (φ : WeightTwoSymbols (Gamma0Projective N) →ₗ[ℤ] R) :
    stabilizedTheta p R N n (a • φ) α = a • stabilizedTheta p R N n φ α := by
  ext u
  simp only [stabilizedTheta_coeff_reduce, theta_smul, MonoidAlgebra.coeff_smul_apply, smul_eq_mul]
  ring

/-- Wrong-sign vanishing on every positive layer of the stabilized
family, also after taking any abelian quotient of the finite group. -/
theorem map_stabilizedTheta_mem_augmentation_succ_of_fricke (N n j : ℕ) [NeZero N]
    (hNp : Nat.Coprime N p) (h2 : IsUnit (2 : R)) {H : Type*} [CommGroup H]
    (q : CycUnits p (n+1) →* H)
    (φ : WeightTwoSymbols (Gamma0Projective N) →ₗ[ℤ] R) (α : Rˣ)
    (he : φ.comp (weightTwoFricke N) = (-1 : R)^j • φ)
    (hx : MonoidAlgebra.mapDomainRingHom R q (stabilizedTheta p R N n φ α) ∈ (augmentationIdeal R H)^j) :
    MonoidAlgebra.mapDomainRingHom R q (stabilizedTheta p R N n φ α) ∈ (augmentationIdeal R H)^(j+1) := by
  refine mem_augmentation_succ_of_opposite_sign R H
    (q (negLevelUnit N (p^(n+1)) (hNp.pow_right _))⁻¹) j h2 hx ?_
  apply mapDomain_opposite_sign R q (negLevelUnit N (p^(n+1)) (hNp.pow_right _))⁻¹ j
  have h := stabilizedTheta_fricke R p N n hNp φ α
  rw [he, stabilizedTheta_smul, Algebra.smul_def, map_pow, map_neg, map_one] at h
  simpa only [neg_neg, MonoidAlgebra.of_apply, MonoidAlgebra.mapDomainAlgHom_apply,
    invertTheta, MonoidAlgebra.mapDomainRingHom_apply] using (congrArg Neg.neg h).symm

/-- The same wrong-sign vanishing holds on every finite layer of
the stabilized Mazur–Tate family. -/
theorem stabilizedTheta_mem_augmentation_succ_of_fricke (N n j : ℕ) [NeZero N]
    (hNp : Nat.Coprime N p) (h2 : IsUnit (2 : R))
    (φ : WeightTwoSymbols (Gamma0Projective N) →ₗ[ℤ] R) (α : Rˣ)
    (he : φ.comp (weightTwoFricke N) = (-1 : R)^j • φ)
    (hx : stabilizedTheta p R N n φ α ∈ (augmentationIdeal R (CycUnits p (n+1)))^j) :
    stabilizedTheta p R N n φ α ∈ (augmentationIdeal R (CycUnits p (n+1)))^(j+1) := by
  simpa only [MonoidAlgebra.mapDomainRingHom_id, RingHom.id_apply] using
    map_stabilizedTheta_mem_augmentation_succ_of_fricke R p N n j hNp h2
      (.id (CycUnits p (n+1))) φ α he
      (by simpa only [MonoidAlgebra.mapDomainRingHom_id, RingHom.id_apply] using hx)

end TruthMines.Core.NumberTheory.EllipticArithmetic.MazurTate
