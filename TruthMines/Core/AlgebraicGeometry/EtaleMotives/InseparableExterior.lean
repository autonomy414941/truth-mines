/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FundamentalExterior
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.RingTheory.LocalRing.Length
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Multiplicity in a purely inseparable self-product
The affine product of a finite purely inseparable field extension with
itself has its full degree as local thickness, rather than multiplicity
one. The argument includes arbitrary finite purely inseparable towers. -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module IsLocalRing
open scoped TensorProduct Classical
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
universe u
variable (k L : Type u) [Field k] [Field L] [Algebra k L] [IsPurelyInseparable k L]

private theorem tensor_unit_iff (x : L ⊗[k] L) :
    IsUnit x ↔ Algebra.TensorProduct.lmul'' k x ≠ 0 := by
  let μ : (L ⊗[k] L) →ₐ[L] L := Algebra.TensorProduct.lmul'' k
  constructor
  · exact fun h ↦ (h.map μ).ne_zero
  · intro hx
    obtain ⟨n,hn,c,hc⟩ := IsPurelyInseparable.exists_pow_mem_range_tensorProduct x
    have eq : c = μ x ^ n := by simpa only [AlgHom.commutes,map_pow,Algebra.algebraMap_self_apply] using congrArg μ hc
    have hu : IsUnit c := isUnit_iff_ne_zero.mpr (eq ▸ pow_ne_zero n hx)
    exact (isUnit_pow_iff hn.ne').mp (hc ▸ hu.map (algebraMap L (L ⊗[k] L)))

private theorem tensor_local : IsLocalRing (L ⊗[k] L) := by
  apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
  intro x
  rw [tensor_unit_iff k L,tensor_unit_iff k L,map_sub,map_one]
  by_cases hz : Algebra.TensorProduct.lmul'' k x = 0
  · simp [hz]
  · exact Or.inl hz

/-- Length of the actual tensor ring over itself, not its dimension as
a vector space taken as an alternative definition of multiplicity. -/
theorem purelyInseparable_selfTensor_length [FiniteDimensional k L] :
    length (L ⊗[k] L) (L ⊗[k] L) = Module.finrank k L := by
  let B := L ⊗[k] L
  let : IsLocalRing B := tensor_local k L
  let μ : B →ₐ[L] L := Algebra.TensorProduct.lmul'' k
  have hm (b : B) : b ∈ maximalIdeal B ↔ μ b = 0 := by
    change (¬ IsUnit b) ↔ μ b = 0
    rw [tensor_unit_iff k L,not_not]
  have hsur : Function.Surjective (algebraMap (ResidueField L) (ResidueField B)) := by
    intro z
    obtain ⟨x,rfl⟩ := residue_surjective z
    refine ⟨residue L (μ x), ?_⟩
    change residue B (algebraMap L B (μ x)) = residue B x
    apply sub_eq_zero.mp
    rw [← map_sub,IsLocalRing.residue_eq_zero_iff]
    apply (hm _).mpr
    simp [μ]
  have he := Module.length_eq_of_surjective (M := ResidueField B) hsur
  have hκ : length (ResidueField L) (ResidueField B) = 1 := he.trans (by simp)
  have h := IsLocalRing.length_restrictScalars L B B
  rw [hκ,mul_one,Module.length_eq_finrank] at h
  rw [← h,Module.finrank_baseChange]

private theorem mem_tensor_prime (p : PrimeSpectrum (L ⊗[k] L)) (x : L ⊗[k] L) :
    x ∈ p.asIdeal ↔ Algebra.TensorProduct.lmul'' k x = 0 := by
  let μ : (L ⊗[k] L) →ₐ[L] L := Algebra.TensorProduct.lmul'' k
  constructor
  · intro hx
    by_contra hn
    exact p.isPrime.ne_top (p.asIdeal.eq_top_of_isUnit_mem hx ((tensor_unit_iff k L x).mpr hn))
  · intro hx
    obtain ⟨n,hn,c,hc⟩ := IsPurelyInseparable.exists_pow_mem_range_tensorProduct x
    have hzero : c = 0 := by
      change μ x = 0 at hx
      have h := congrArg μ hc
      simpa only [AlgHom.commutes,map_pow,Algebra.algebraMap_self_apply,hx,zero_pow hn.ne'] using h
    apply p.isPrime.mem_of_pow_mem (n := n)
    rw [← hc,hzero,map_zero]
    exact p.asIdeal.zero_mem

/-- This affine self-product has a single point, even if its coordinate
ring has nonzero nilpotents. -/
theorem purelyInseparable_selfTensor_subsingleton : Subsingleton (PrimeSpectrum (L ⊗[k] L)) := by
  constructor
  intro p q
  apply PrimeSpectrum.ext
  ext x
  exact (mem_tensor_prime k L p x).trans (mem_tensor_prime k L q x).symm

/-- At every (necessarily unique) actual scheme point of the product, the
generic multiplicity is the extension degree. In particular in degree p
the coefficient is p, not one. -/
theorem purelyInseparable_selfProduct_multiplicity [FiniteDimensional k L]
    (z : (pullback (Spec.map (CommRingCat.ofHom (algebraMap k L))) (Spec.map (CommRingCat.ofHom (algebraMap k L))) : Scheme.{u})) :
    genericMultiplicity _ z = finrank k L := by
  let B := L ⊗[k] L
  let e := pullbackSpecIso k L L
  let p : PrimeSpectrum B := e.hom z
  have hp : p.asIdeal.primeCompl ≤ IsUnit.submonoid B := by
    intro x hx
    apply (tensor_unit_iff k L x).mpr
    exact fun h ↦ hx ((mem_tensor_prime k L p x).mpr h)
  let a := IsLocalization.atUnits B p.asIdeal.primeCompl (S := Localization.AtPrime p.asIdeal) hp
  have h₁ := length_of_ringEquiv (asIso (e.hom.stalkMap z)).commRingCatIsoToRingEquiv
  have h₂ := length_of_ringEquiv (Spec.stalkIso (CommRingCat.of B) p).commRingCatIsoToRingEquiv
  have h₃ := length_of_ringEquiv a.toRingEquiv
  have h := h₁.symm.trans (h₂.trans (h₃.symm.trans (purelyInseparable_selfTensor_length k L)))
  simpa only [genericMultiplicity, ENat.toNat_natCast] using congrArg ENat.toNat h

/-- Geometric exterior-cycle coefficient, not merely a computation in the
affine coordinate algebra. -/
theorem purelyInseparable_selfProduct_exterior [FiniteDimensional k L]
    [_root_.AlgebraicGeometry.IsNoetherian (pullback (Spec.map (CommRingCat.ofHom (algebraMap k L))) (Spec.map (CommRingCat.ofHom (algebraMap k L))))]
    (z : (pullback (Spec.map (CommRingCat.ofHom (algebraMap k L))) (Spec.map (CommRingCat.ofHom (algebraMap k L))) : Scheme.{u})) :
    let f := Spec.map (CommRingCat.ofHom (algebraMap k L))
    exteriorCycle f f (fundamentalCycle (Spec (.of L))) (fundamentalCycle (Spec (.of L))) z = (finrank k L : ℤ) := by
  let f := Spec.map (CommRingCat.ofHom (algebraMap k L))
  let T := pullback f f
  have hm := purelyInseparable_selfProduct_multiplicity k L z
  have hg : z ∈ genericPoints T := by
    apply generic_of_stalk_length_finite
    intro ht
    change (length (T.presheaf.stalk z) (T.presheaf.stalk z)).toNat = _ at hm
    rw [ht] at hm
    exact (Module.finrank_pos (R := k) (M := L)).ne' hm.symm
  dsimp only
  rw [exteriorCycle_fundamental_pair,fundamentalCycle_apply,ite_eq_left hg,hm]

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
