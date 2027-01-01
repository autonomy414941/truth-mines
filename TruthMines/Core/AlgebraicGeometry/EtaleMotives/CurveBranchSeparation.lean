/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.DivisorAssociativity

/-! # Separating the generic branches of a curve module
The diagonal map to the images in the localizations at the minimal primes is
an isomorphism up to finite-length kernel and cokernel.  Nilpotent structure
at generic points is retained. -/

@[expose] public noncomputable section
open Function Module LinearMap
open scoped Classical
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.CurveBranch
universe u v
variable {R : Type u} [CommRing R] [IsNoetherianRing R]
variable (M : Type v) [AddCommGroup M] [Module R M]

/-- A coherent module on a curve which vanishes at each generic point has finite
length.  The hypothesis is expressed by clearing a denominator separately for
each element. -/
theorem finiteLength_of_genericZero [Ring.KrullDimLE 1 R] [Module.Finite R M]
    (h : ∀ (P : minimalPrimes R) (m : M), ∃ c ∉ P.1, c • m = 0) :
    IsFiniteLength R M := by
  revert h
  induction ‹Module.Finite R M› using
      IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime R with
  | subsingleton N =>
    intro _
    exact length_ne_top_iff.mp (by simp)
  | quotient N p e =>
    intro H
    have hp : p.asIdeal ∉ minimalPrimes R := by
      intro hp
      obtain ⟨c,hc,he⟩ := H ⟨p.asIdeal,hp⟩ (e.symm 1)
      apply hc
      exact Ideal.Quotient.eq_zero_iff_mem.mp (by simpa [Algebra.smul_def] using congrArg e he)
    let hm := ((Ring.krullDimLE_one_iff.mp inferInstance) p.asIdeal p.isPrime).resolve_left hp
    have : IsSimpleModule R (R ⧸ p.asIdeal) :=
      isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp hm)
    apply IsFiniteLength.of_injective _ e.injective
    exact length_ne_top_iff.mp (by rw [length_eq_one R (R ⧸ p.asIdeal)]; simp)
  | exact A B C f g hf hg he hA hC =>
    intro H
    have HA := hA fun p x ↦ by
      obtain ⟨c,hc,hx⟩ := H p (f x)
      exact ⟨c,hc,hf (by simpa using hx)⟩
    have HC := hC fun p x ↦ by
      obtain ⟨b,rfl⟩ := hg x
      obtain ⟨c,hc,hb⟩ := H p b
      exact ⟨c,hc,by simpa using congrArg g hb⟩
    apply length_ne_top_iff.mp
    rw [length_eq_add_of_exact f g hf hg he]
    exact WithTop.add_ne_top.mpr ⟨length_ne_top_iff.mpr HA,length_ne_top_iff.mpr HC⟩

variable (P : minimalPrimes R)
local instance minimalPrime_instance (p : minimalPrimes R) : p.val.IsPrime := p.property.isPrime

/-- The lattice given by the image in the actual generic localization, written
as its isomorphic quotient to avoid any choice of representative. -/
abbrev lattice := M ⧸ (LocalizedModule.mkLinearMap P.1.primeCompl M).ker

abbrev component : M →ₗ[R] lattice M P :=
  (LocalizedModule.mkLinearMap P.1.primeCompl M).ker.mkQ

/-- Diagonal map into the product of its generic branch lattices. -/
def diagonal : M →ₗ[R] ∀ p : minimalPrimes R, lattice M p :=
  LinearMap.pi (component M)

omit [IsNoetherianRing R] in
theorem exists_generic_annihilator (p q : minimalPrimes R) (hpq : p ≠ q) :
    ∃ c ∉ p.1, ∀ z : lattice M q, c • z = 0 := by
  have nh : ¬ q.1 ≤ p.1 := by
    intro h
    exact hpq (Subtype.ext ((p.2.2 ⟨q.2.isPrime,bot_le⟩ h).antisymm h))
  obtain ⟨s,hs,hn⟩ := IsConcreteLE.not_le_iff_exists.mp nh
  let S := Localization.AtPrime q.1
  have H : algebraMap R S s ∈ (⊥ : Ideal S).radical := by
    rw [← (show (⊥ : Ideal R).map (algebraMap R S) = (⊥ : Ideal S) from Ideal.map_bot), IsLocalization.AtPrime.radical_map_of_mem_minimalPrimes S q.1 ⊥ q.2]
    exact Ideal.mem_map_of_mem _ hs
  obtain ⟨n,hpow⟩ := H
  have hz : algebraMap R S (s^n) = 0 := by simpa only [map_pow,Ideal.mem_bot] using hpow
  obtain ⟨t,ht⟩ := (IsLocalization.map_eq_zero_iff q.1.primeCompl S _).mp hz
  refine ⟨s^n,fun h ↦ hn (p.2.isPrime.mem_of_pow_mem _ h),?_⟩
  intro z
  obtain ⟨m,rfl⟩ := Submodule.mkQ_surjective _ z
  rw [← map_smul]
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  apply LocalizedModule.mem_ker_mkLinearMap_iff.mpr
  exact ⟨t,t.2,by rw [smul_smul,ht,zero_smul]⟩

/-- A separator which acts by zero on *all* branches other than a fixed one,
while staying a unit in its generic local ring. -/
theorem simultaneous_annihilator (p : minimalPrimes R) :
    ∃ c ∉ p.1, ∀ q : minimalPrimes R, q ≠ p → ∀ z : lattice M q, c • z = 0 := by
  classical
  let _ := (minimalPrimes.finite_of_isNoetherianRing R).fintype
  suffices ∀ T : Finset (minimalPrimes R), p ∉ T →
      ∃ c ∉ p.1, ∀ q ∈ T, ∀ z : lattice M q, c • z = 0 by
    obtain ⟨c,hc,h⟩ := this (Finset.univ.erase p) (Finset.notMem_erase p _)
    exact ⟨c,hc,fun q hn ↦ h q (by simp [hn])⟩
  intro T
  induction T using Finset.induction with
  | empty => exact fun _ ↦ ⟨1,p.2.isPrime.one_notMem,by simp⟩
  | insert q T _ ih =>
    intro h
    have hpq : p ≠ q := by aesop
    obtain ⟨x,hx,hxz⟩ := exists_generic_annihilator M p q hpq
    obtain ⟨y,hy,hyz⟩ := ih (by aesop)
    refine ⟨x*y,p.2.isPrime.mul_notMem hx hy,?_⟩
    intro w hw z
    rcases Finset.mem_insert.mp hw with rfl|hw
    · exact (mul_smul x y z).trans (hxz _)
    · rw [mul_smul,hyz w hw,smul_zero]

variable [Ring.KrullDimLE 1 R] [Module.Finite R M]

theorem kernel_finite : IsFiniteLength R (diagonal (R := R) M).ker := by
  apply finiteLength_of_genericZero
  intro p x
  have h : component M p x.val = 0 := congrFun x.2 p
  have hk : x.val ∈ (LocalizedModule.mkLinearMap p.1.primeCompl M).ker :=
    (Submodule.Quotient.mk_eq_zero _).mp h
  obtain ⟨c,hc,ht⟩ := LocalizedModule.mem_ker_mkLinearMap_iff.mp hk
  exact ⟨c,hc,Subtype.ext ht⟩

theorem cokernel_finite : IsFiniteLength R ((∀ p : minimalPrimes R, lattice M p) ⧸ (diagonal (R := R) M).range) := by
  classical
  let _ := (minimalPrimes.finite_of_isNoetherianRing R).fintype
  apply finiteLength_of_genericZero
  intro p z
  obtain ⟨v,rfl⟩ := (diagonal (R := R) M).range.mkQ_surjective z
  obtain ⟨c,hc,h⟩ := simultaneous_annihilator M p
  obtain ⟨m,hm⟩ := Submodule.mkQ_surjective _ (v p)
  refine ⟨c,hc,?_⟩
  rw [← map_smul]
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  refine ⟨c • m,?_⟩
  ext q : 1
  change component M q (c • m) = c • v q
  rw [map_smul]
  by_cases hq : q = p
  · subst q
    exact congrArg (c • ·) hm
  · rw [h q hq,h q hq]

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.CurveBranch
