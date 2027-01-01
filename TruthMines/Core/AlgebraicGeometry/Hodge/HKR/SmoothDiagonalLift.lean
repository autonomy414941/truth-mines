module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.CovectorBaseChange
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.RelativeHochschild
public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.RingTheory.Nakayama

/-!
# A single projective diagonal generator module for a smooth algebra

The actual conormal module of multiplication is the module of Kähler
differentials. Its projectivity gives a lift to the diagonal ideal.
Nakayama's determinant trick finds one principal open containing the
whole diagonal on which the lifted generators generate that ideal.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct
open TensorProduct

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild

universe u

variable (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]

/-- The single projective generator module of the prospective diagonal
Koszul resolution. The left copy of the algebra acts on its envelope. -/
abbrev diagonalGenerators := Envelope R A ⊗[A] Ω[A⁄R]

section Lift

variable [Algebra.FormallySmooth R A]

/-- The projective conormal module lifts along the quotient from the ideal. -/
theorem exists_diagonalLiftSection :
    ∃ l : Ω[A⁄R] →ₗ[A] KaehlerDifferential.ideal R A,
      ((KaehlerDifferential.fromIdeal R A).restrictScalars A).comp l = LinearMap.id :=
  Module.projective_lifting_property ((KaehlerDifferential.fromIdeal R A).restrictScalars A)
    LinearMap.id (KaehlerDifferential.fromIdeal_surjective R A)

/-- A section on the diagonal algebra side. -/
def diagonalLiftSection : Ω[A⁄R] →ₗ[A] KaehlerDifferential.ideal R A :=
  (exists_diagonalLiftSection R A).choose

@[simp] theorem fromIdeal_diagonalLiftSection (w : Ω[A⁄R]) :
    KaehlerDifferential.fromIdeal R A (diagonalLiftSection R A w) = w :=
  LinearMap.congr_fun (exists_diagonalLiftSection R A).choose_spec w

/-- The diagonal covector obtained by extending the lift over the envelope. -/
def diagonalLift : diagonalGenerators R A →ₗ[Envelope R A] Envelope R A :=
  (Algebra.TensorProduct.lmul'' A :
    (Envelope R A ⊗[A] Envelope R A) →ₐ[Envelope R A] Envelope R A).toLinearMap.comp
      (AlgebraTensorModule.lTensor _ _ (((KaehlerDifferential.ideal R A).subtype.restrictScalars A).comp
        (diagonalLiftSection R A)))

@[simp] theorem diagonalLift_tmul (z : Envelope R A) (w : Ω[A⁄R]) :
    diagonalLift R A (z ⊗ₜ[A] w) =
      (diagonalLiftSection R A w : Envelope R A) * z := by
  change (Algebra.TensorProduct.lmul'' A :
      Envelope R A ⊗[A] Envelope R A →ₐ[Envelope R A] Envelope R A)
        (AlgebraTensorModule.lTensor (Envelope R A) (Envelope R A)
          (((KaehlerDifferential.ideal R A).subtype.restrictScalars A).comp (diagonalLiftSection R A))
          (z ⊗ₜ[A] w)) = _
  rw [AlgebraTensorModule.lTensor_tmul]
  exact mul_comm _ _

theorem diagonalLift_range_le :
    LinearMap.range (diagonalLift R A) ≤ KaehlerDifferential.ideal R A := by
  rintro _ ⟨z, rfl⟩
  induction z using TensorProduct.inductionOn with
  | tmul b w =>
    rw [diagonalLift_tmul, mul_comm]
    exact Ideal.mul_mem_left _ b (diagonalLiftSection R A w).2
  | add a b ha hb => rw [map_add]; exact Ideal.add_mem _ ha hb

/-- These generators already generate the diagonal ideal modulo its square. -/
theorem diagonalIdeal_le_lift_range_sup_square :
    KaehlerDifferential.ideal R A ≤
      (LinearMap.range (diagonalLift R A) ⊔
        (KaehlerDifferential.ideal R A • KaehlerDifferential.ideal R A)) := by
  intro x hx
  let I := KaehlerDifferential.ideal R A
  let xI : I := ⟨x, hx⟩
  let c := KaehlerDifferential.fromIdeal R A xI
  let y := diagonalLiftSection R A c
  have hq : KaehlerDifferential.fromIdeal R A (xI - y) = 0 := by
    rw [map_sub, fromIdeal_diagonalLiftSection]; exact sub_self _
  have hy : (y : Envelope R A) ∈ LinearMap.range (diagonalLift R A) :=
    ⟨1 ⊗ₜ[A] c, by rw [diagonalLift_tmul, mul_one]⟩
  have hxy : x - (y : Envelope R A) ∈ I • I := by
    rw [Ideal.smul_eq_mul, ← pow_two]
    exact (I.toCotangent_eq_zero (xI - y)).mp hq
  exact Submodule.mem_sup.mpr ⟨_, hy, _, hxy, by rw [add_sub_cancel]⟩

/-- There is a denominator which is one modulo the diagonal ideal and
annihilates the failure of these generators to generate that ideal. -/
theorem exists_diagonalLift_denominator [Algebra.EssFiniteType R A] :
    ∃ s : Envelope R A, s - 1 ∈ KaehlerDifferential.ideal R A ∧
      ∀ x ∈ KaehlerDifferential.ideal R A, s * x ∈ LinearMap.range (diagonalLift R A) := by
  let I := KaehlerDifferential.ideal R A
  let J := LinearMap.range (diagonalLift R A)
  obtain ⟨s, hs, hsq⟩ :=
    Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
      (I := I) (N := J) (N' := I) (P := I) (KaehlerDifferential.ideal_fg R A) le_rfl
      (diagonalIdeal_le_lift_range_sup_square R A)
  exact ⟨s, hs, fun x hx => hsq (Submodule.smul_mem_pointwise_smul x s I hx)⟩

end Lift

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild
