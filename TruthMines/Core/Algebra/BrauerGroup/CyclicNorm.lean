/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Algebra.BrauerGroup.RelativeCohomology
public import TruthMines.Core.Algebra.CentralSimple.CyclicPresentation

/-!
# The cyclic algebra theorem and the field-norm quotient

For a finite cyclic Galois extension, the native relative Brauer
group is the quotient of ground-field units by genuine field norms.
The map is the class of the actual single-generator cyclic algebra;
the corresponding norm condition characterizes matrix splitting.
-/

@[expose] public noncomputable section

open CategoryTheory groupCohomology
open TruthMines.Core.Algebra.CentralSimple.CrossedProduct

namespace TruthMines.Core.Algebra.BrauerGroup

universe u
variable {K L : Type u} [Field K] [Field L] [Algebra K L]
  [FiniteDimensional K L] [IsGalois K L]
local instance cyclicNormFintype : Fintype Gal(L/K) := Fintype.ofFinite _
local instance cyclicNormDecidableEq : DecidableEq Gal(L/K) := Classical.decEq _
variable (σ : Gal(L/K)) (hσ : ∀ g : Gal(L/K), g ∈ Subgroup.zpowers σ)

/-- The genuine cyclic algebra class in the relative Brauer group. -/
def cyclicRelativeClass (a : Kˣ) : relativeBrauerGroup K L :=
  crossedRelativeClass (cyclicFactorSet σ hσ a)

/-- Two cyclic algebras have the same relative Brauer class precisely
when their parameters differ by the norm of a field unit. -/
theorem cyclicRelativeClass_eq_iff (a b : Kˣ) :
    cyclicRelativeClass σ hσ a = cyclicRelativeClass σ hσ b ↔
      ∃ l : Lˣ, a = normUnitHom K L l * b := by
  constructor
  · intro h
    have hh := (crossedRelativeClass_eq_iff _ _).1 h
    obtain ⟨e,he⟩ := exists_algEquiv_of_H2_eq _ _ hh
    exact cyclicNorm_of_markedAlgEquiv σ hσ a b e he
  · rintro ⟨l,hl⟩
    obtain ⟨e,he⟩ := cyclicAlgEquiv_of_norm σ hσ a b l hl
    exact (crossedRelativeClass_eq_iff _ _).2 (H2_eq_of_algEquiv _ _ e he)

theorem cyclicRelativeClass_mul (a b : Kˣ) :
    cyclicRelativeClass σ hσ (a*b) =
      cyclicRelativeClass σ hσ a * cyclicRelativeClass σ hσ b := by
  unfold cyclicRelativeClass
  rw [cyclicFactorSet_mul,crossedRelativeClass_add]

theorem cyclicRelativeClass_one : cyclicRelativeClass σ hσ (1 : Kˣ) = 1 := by
  have h := cyclicRelativeClass_mul σ hσ (1 : Kˣ) 1
  rw [one_mul] at h
  exact (mul_left_cancel ((mul_one _).trans h)).symm

/-- Multiplication of parameters realizes the native Brauer group law. -/
def cyclicClassHom : Kˣ →* relativeBrauerGroup K L where
  toFun := cyclicRelativeClass σ hσ
  map_one' := cyclicRelativeClass_one σ hσ
  map_mul' := cyclicRelativeClass_mul σ hσ

theorem cyclicClassHom_surjective :
    Function.Surjective (cyclicClassHom σ hσ) := by
  intro x
  obtain ⟨y,hy⟩ := relativeBrauerMap_surjective x
  obtain ⟨t,ht⟩ := factorSet_surjective (K := K) (L := L) y
  rw [← ht,relativeBrauerMap_π] at hy
  obtain ⟨a,e,he⟩ := exists_cyclicPresentation σ hσ t
  refine ⟨a,?_⟩
  exact ((crossedRelativeClass_eq_iff _ _).2 (H2_eq_of_algEquiv _ _ e he)).trans hy

theorem cyclicClassHom_ker :
    (cyclicClassHom σ hσ).ker = (normUnitHom K L).range := by
  ext a
  change cyclicRelativeClass σ hσ a = 1 ↔ ∃ l : Lˣ, normUnitHom K L l = a
  rw [← cyclicRelativeClass_one σ hσ,cyclicRelativeClass_eq_iff]
  simp only [mul_one]
  exact ⟨fun ⟨l,hl⟩ => ⟨l,hl.symm⟩,fun ⟨l,hl⟩ => ⟨l,hl.symm⟩⟩

/-- Knapp, *Advanced Algebra*, Chapter III §6, Corollary 3.34:
the finite cyclic relative Brauer group is the quotient of the
multiplicative ground field by the image of the field norm. -/
def cyclicNormQuotientEquiv :
    (Kˣ ⧸ (normUnitHom K L).range) ≃* relativeBrauerGroup K L :=
  (QuotientGroup.quotientMulEquivOfEq (cyclicClassHom_ker σ hσ).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective
      (cyclicClassHom σ hσ) (cyclicClassHom_surjective σ hσ))

/-- The isomorphism maps each parameter to its actual cyclic algebra. -/
@[simp] theorem cyclicNormQuotientEquiv_mk (a : Kˣ) :
    cyclicNormQuotientEquiv σ hσ (QuotientGroup.mk a) = cyclicRelativeClass σ hσ a := by
  rw [cyclicNormQuotientEquiv,MulEquiv.trans_apply,QuotientGroup.quotientMulEquivOfEq_mk]
  rfl

/-- The genuine cyclic algebra is a split matrix algebra if and only
if its defining parameter is a field norm. -/
theorem cyclicAlgebra_split_iff_norm (a : Kˣ) :
    (∃ n : ℕ, n ≠ 0 ∧ Nonempty (algebra (cyclicFactorSet σ hσ a) ≃ₐ[K]
      Matrix (Fin n) (Fin n) K)) ↔ ∃ l : Lˣ, normUnitHom K L l = a := by
  change (∃ n : ℕ, n ≠ 0 ∧ Nonempty (crossedCSA (cyclicFactorSet σ hσ a) ≃ₐ[K]
    Matrix (Fin n) (Fin n) K)) ↔ _
  rw [← brauerClass_eq_one_iff_split (crossedCSA (cyclicFactorSet σ hσ a))]
  have h : (Quotient.mk _ (crossedCSA (cyclicFactorSet σ hσ a)) :
      _root_.BrauerGroup.{u,u} K) = 1 ↔ cyclicRelativeClass σ hσ a = 1 :=
    ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
  rw [h,← cyclicRelativeClass_one σ hσ,cyclicRelativeClass_eq_iff]
  simp only [mul_one]
  exact ⟨fun ⟨l,hl⟩ => ⟨l,hl.symm⟩,fun ⟨l,hl⟩ => ⟨l,hl.symm⟩⟩

/-- A split cyclic algebra has matrix size exactly the degree of its
Galois extension, as in the classical cyclic-algebra theorem. -/
theorem cyclicAlgebra_matrix_iff_norm (a : Kˣ) :
    Nonempty (algebra (cyclicFactorSet σ hσ a) ≃ₐ[K]
      Matrix (Fin (Module.finrank K L)) (Fin (Module.finrank K L)) K) ↔
      ∃ l : Lˣ, normUnitHom K L l = a := by
  rw [← cyclicAlgebra_split_iff_norm σ hσ]
  constructor
  · intro h
    exact ⟨_,ne_of_gt (Module.finrank_pos (R := K) (M := L)),h⟩
  · rintro ⟨n,hn,⟨e⟩⟩
    have hd := e.toLinearEquiv.finrank_eq
    rw [finrank_algebra,Module.finrank_matrix,Fintype.card_fin,Module.finrank_self,mul_one] at hd
    have heq : Module.finrank K L = n := by
      apply Nat.pow_left_injective (n := 2) (by decide)
      simpa [pow_two] using hd
    subst n
    exact ⟨e⟩

include σ hσ in
/-- The exponent of the relative group of a cyclic extension divides
the degree: a base-field unit has norm its degree power. -/
theorem cyclicRelativeGroup_pow_degree (x : relativeBrauerGroup K L) :
    x ^ Module.finrank K L = 1 := by
  obtain ⟨a,rfl⟩ := cyclicClassHom_surjective σ hσ x
  rw [← map_pow]
  have h : a ^ Module.finrank K L ∈ (normUnitHom K L).range := by
    refine ⟨Units.map (algebraMap K L).toMonoidHom a,?_⟩
    apply Units.ext
    change Algebra.norm K (algebraMap K L (a:K)) = (a:K)^Module.finrank K L
    exact Algebra.norm_algebraMap (a:K)
  rw [← cyclicClassHom_ker σ hσ] at h
  exact h

end TruthMines.Core.Algebra.BrauerGroup
