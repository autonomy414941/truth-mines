/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.SingularTameBoundary
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.TameSymbolLocalization

/-! # Actual branches over a divisor before and after localization -/
@[expose] public noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.SingularTame
universe u
variable {A B S T : Type u} [CommRing A] [CommRing B] [CommRing S] [CommRing T]
  [Algebra A B] [Algebra A S] [Algebra B T] [Algebra S T]
variable (M : Submonoid A) [IsLocalization M S]
  [IsLocalization (Algebra.algebraMapSubmonoid B M) T]

/-- Localizing the base simply relabels the actual branches of a divisor. -/
def localizationBranchEquiv (fac : ∀ a : A, algebraMap B T (algebraMap A B a) =
    algebraMap S T (algebraMap A S a)) (p : PrimeSpectrum S) :
    p.asIdeal.primesOver T ≃ (p.comap (algebraMap A S)).asIdeal.primesOver B := by
  classical
  have square (r : Ideal T) : (r.under B).under A = (r.under S).under A := by
    ext a
    change algebraMap B T (algebraMap A B a) ∈ r ↔ algebraMap S T (algebraMap A S a) ∈ r
    rw [fac]
  let c (q : p.asIdeal.primesOver T) : (p.comap (algebraMap A S)).asIdeal.primesOver B :=
    ⟨q.val.under B, q.property.1.comap _, ⟨by
      change p.asIdeal.under A = (q.val.under B).under A
      rw [square, ← (Ideal.primesOver.liesOver p.asIdeal q).over]⟩⟩
  apply Equiv.ofBijective c
  constructor
  · intro q r h
    apply Subtype.ext
    apply (IsLocalization.orderEmbedding (Algebra.algebraMapSubmonoid B M) T).injective
    exact congrArg Subtype.val h
  · intro q
    let N := Algebra.algebraMapSubmonoid B M
    have hdis : Disjoint (N : Set B) q.val := by
      apply Set.disjoint_left.mpr
      rintro _ ⟨a,ha,rfl⟩ hq
      have H : a ∈ (p.comap (algebraMap A S)).asIdeal := by
        rw [(Ideal.primesOver.liesOver (p.comap (algebraMap A S)).asIdeal q).over]
        exact hq
      exact Set.disjoint_left.mp ((IsLocalization.primeSpectrumOrderIso M S p).property) ha H
    let r := q.val.map (algebraMap B T)
    have hr : r.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint N T _ q.property.1 hdis
    have eu : r.under B = q.val := IsLocalization.under_map_of_isPrime_disjoint N T q.property.1 hdis
    have ep : p.asIdeal = r.under S := by
      apply (IsLocalization.orderEmbedding M S).injective
      change p.asIdeal.under A = (r.under S).under A
      rw [← square,eu]
      exact (Ideal.primesOver.liesOver (p.comap (algebraMap A S)).asIdeal q).over
    exact ⟨⟨r,hr,⟨ep⟩⟩,Subtype.ext eu⟩

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.SingularTame
