/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.GenericBranchMultiplicity

/-! # Checking branch homology at its own generic local ring
The generic branch image injects into the local ring. Every local element
can be cleared by a denominator, so generic exactness there implies finite
length of the corresponding cycles modulo boundaries on the entire curve. -/

@[expose] public noncomputable section
open Module LinearMap Function
open scoped Classical
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.CurveBranch
open PeriodicIndex ChowPush
universe u
variable {R : Type u} [CommRing R] (P : minimalPrimes R)
attribute [local instance] minimalPrime_instance
local notation "S" => Localization.AtPrime P.val

theorem localKer_eq : (LocalizedModule.mkLinearMap P.val.primeCompl R).ker =
    (Algebra.linearMap R S).ker := by
  ext r
  rw [LocalizedModule.mem_ker_mkLinearMap_iff]
  change (∃ s ∈ P.val.primeCompl, s * r = 0) ↔ algebraMap R S r = 0
  rw [IsLocalization.map_eq_zero_iff P.val.primeCompl S]
  exact ⟨fun ⟨c,hc,h⟩ ↦ ⟨⟨c,hc⟩,h⟩,fun ⟨c,h⟩ ↦ ⟨c,c.2,h⟩⟩

/-- The actual embedding of the branch image into its generic local ring. -/
def intoLocal : lattice R P →ₗ[R] S :=
  (LocalizedModule.mkLinearMap P.val.primeCompl R).ker.liftQ
    (Algebra.linearMap R S) (localKer_eq P).le

theorem intoLocal_injective : Injective (intoLocal P) :=
  ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ (localKer_eq P).ge)

@[simp] theorem intoLocal_component (x : R) :
    intoLocal P (component R P x) = algebraMap R S x := rfl

theorem intoLocal_denominator (z : S) :
    ∃ (x : lattice R P) (s : P.val.primeCompl), s • z = intoLocal P x := by
  obtain ⟨⟨r,s⟩,h⟩ := IsLocalizedModule.surj P.val.primeCompl (Algebra.linearMap R S) z
  exact ⟨component R P r,s,h⟩

variable [IsNoetherianRing R] [Ring.KrullDimLE 1 R] (a b : R)
local notation "B" => latticeModule (ModuleCat.of R R) P

/-- Generic exactness, in a single parity, suffices even when the product
of the two operators has only been shown zero on the branch lattice. -/
theorem finite_relative_of_exact_local
    (h : ∀ z : S, algebraMap R S b * z = 0 →
      ∃ y : S, algebraMap R S a * y = z) :
    IsFiniteLength R (RelativeQuotient (scalarOp a B).range (scalarOp b B).ker) := by
  apply finiteLength_of_genericZero
  intro q x
  obtain ⟨z,rfl⟩ := ((scalarOp a B).range.comap (scalarOp b B).ker.subtype).mkQ_surjective x
  by_cases e : q = P
  · subst q
    have hz : algebraMap R S b * intoLocal P z.val = 0 := by
      have he := congrArg (intoLocal P) (show b • z.val = 0 from z.property)
      rw [map_smul,map_zero] at he
      simpa only [Algebra.smul_def] using he
    obtain ⟨y,hy⟩ := h (intoLocal P z.val) hz
    obtain ⟨v,s,hv⟩ := intoLocal_denominator P y
    refine ⟨s,s.2,?_⟩
    rw [← map_smul]
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    refine ⟨v,(intoLocal_injective P) ?_⟩
    change intoLocal P (a • v) = intoLocal P (s.val • z.val)
    rw [map_smul,map_smul,← hv,Algebra.smul_def,Submonoid.smul_def,Algebra.smul_def,Algebra.smul_def]
    rw [mul_left_comm,hy]
  · obtain ⟨c,hc,hz⟩ := exists_generic_annihilator R q P e
    refine ⟨c,hc,?_⟩
    rw [← map_smul]
    have ez : c • z = 0 := Subtype.ext (hz z.val)
    rw [ez,map_zero]

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.CurveBranch
