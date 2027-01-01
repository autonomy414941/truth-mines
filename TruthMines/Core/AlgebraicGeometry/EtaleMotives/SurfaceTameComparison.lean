/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.HeightOneTameSymbol
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.LocalTameIndex

/-! # Comparison of the periodic intersection index with the actual tame symbol
The quotient ring on which the periodic complex is defined need not be reduced.
At a height-one point of a normal surface no choice of parameter survives. -/

@[expose] public noncomputable section
open Function Module IsLocalRing
open scoped Classical
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.CurveBranch
open PeriodicIndex
universe u v w
variable {A : Type u} [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A] [IsLocalRing A]
variable {F : Type w} [Field F] [Algebra A F] [IsFractionRing A F]
variable {R : Type v} [CommRing R] [IsNoetherianRing R] [Ring.KrullDimLE 1 R]
variable (g : A →+* R) (hg : Surjective g) (P : minimalPrimes R)
attribute [local instance] minimalPrime_instance
local instance cpPrime : (Ideal.comap g P.val).IsPrime := P.property.isPrime.comap g
local notation "C" => Ideal.comap g (Subtype.val P)
local notation "T" => Localization.AtPrime C
local notation "B" => latticeModule (ModuleCat.of R R) P

abbrev quotientComponentPrime : PrimeSpectrum A := ⟨C,inferInstance⟩
local notation "ξ" => quotientComponentPrime g P
variable (hp : (Ideal.comap g P.val).height = 1) (hd : ringKrullDim A = 2)

private theorem residue_comparison
    (hord : ∀ r : A, Ring.ord (R ⧸ P.val) (Ideal.Quotient.mk _ (g r)) =
      Ring.ord (A ⧸ C) (Ideal.Quotient.mk _ r)) (u : Tˣ) :
    branchResidueOrder P (ambientBranchResidue P g (u:T)) =
      DivisorTame.residueOrder ξ hp hd (Units.map (residue T).toMonoidHom u) := by
  let p := C
  obtain ⟨⟨a,b⟩,he⟩ := IsLocalization.surj p.primeCompl (u:T)
  dsimp at he
  have eb : algebraMap A T a = algebraMap A T (b:A)*(u:T) := (mul_comm _ _).trans he |>.symm
  have hb := (IsLocalization.AtPrime.isUnit_to_map_iff T p (b:A)).mpr b.prop
  have ha := (IsLocalization.AtPrime.isUnit_to_map_iff T p a).mp (eb ▸ hb.mul u.isUnit)
  rw [branchResidueOrder_of_presentation P g (u:T) u.isUnit a (b:A) ha b.prop eb,
    DivisorTame.residueOrder_of_presentation ξ hp hd u a (b:A) ha b.prop eb,hord,hord]

include hg in
/-- For a genuine surjective principal quotient at a height-one component, the
branch index is the negative of the order of the signed tame symbol. The
quotient order comparison is automatic for the canonical quotient. -/
theorem branchIndex_eq_neg_tame (a b : A) (ha : a ≠ 0) (hb : b ≠ 0)
    (hk : RingHom.ker g = Ideal.span {a*b})
    (hord : ∀ r : A, Ring.ord (R ⧸ P.val) (Ideal.Quotient.mk _ (g r)) =
      Ring.ord (A ⧸ C) (Ideal.Quotient.mk _ r))
    (h : ∀ z : B, (g a*g b) • z = 0)
    (hf : ∀ k, IsFiniteLength R ((scalarComplex (g a) (g b) B h).homology k)) :
    herbrand (g a) (g b) B h = -DivisorTame.contribution ξ hp hd
      (DivisorTame.regularFunction (K := F) a ha) (DivisorTame.regularFunction b hb) := by
  letI := DivisorTame.discreteValuationRing ξ hp
  have ha' : algebraMap A T a ≠ 0 :=
    (map_ne_zero_iff _ (IsLocalization.injective T (Ideal.primeCompl_le_nonZeroDivisors C))).mpr ha
  have hb' : algebraMap A T b ≠ 0 :=
    (map_ne_zero_iff _ (IsLocalization.injective T (Ideal.primeCompl_le_nonZeroDivisors C))).mpr hb
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible T
  obtain ⟨i,u,ea⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha' hπ
  obtain ⟨j,v,eb⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb' hπ
  have hab : a*b ∈ C := by
    have H : g (a*b) = 0 := by
      rw [←RingHom.mem_ker,hk]; exact Ideal.subset_span (Set.mem_singleton _)
    change g (a*b) ∈ P.val
    rw [H]; exact P.val.zero_mem
  have hn : 0 < i+j := by
    by_contra! hh
    have ei : i = 0 := by omega
    have ej : j = 0 := by omega
    rw [ei,pow_zero,mul_one] at ea
    rw [ej,pow_zero,mul_one] at eb
    have un : IsUnit (algebraMap A T (a*b)) := by rw [map_mul,ea,eb]; exact (u*v).isUnit
    exact ((IsLocalization.AtPrime.isUnit_to_map_iff T C (a*b)).mp un) hab
  rw [herbrand_localParameter P g hg a b π (u:T) (v:T) i j hn hk
    (mem_nonZeroDivisors_iff_ne_zero.mpr hπ.ne_zero) u.isUnit v.isUnit ea eb h hf,
    Ring.ord_of_irreducible hπ,
    DivisorTame.contribution_on_uniformizerPowers (F := F) ξ hp hd a b ha hb π hπ u v i j ea eb,
    residue_comparison g P hp hd hord u,residue_comparison g P hp hd hord v]
  simp

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.CurveBranch
