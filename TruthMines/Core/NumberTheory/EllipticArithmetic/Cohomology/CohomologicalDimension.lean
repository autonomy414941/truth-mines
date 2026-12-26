/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.CohomologicalDimensionFinite
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.PrimaryTorsionVanishing
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.NativeCoinducedAcyclic

/-!
# The cohomological dimension criterion

The actual native coinduced resolution gives dimension shifting for
prime-torsion discrete coefficients. Together with finite action
reduction, primary torsion devissage, and open-subgroup Shapiro, this
identifies the p-cohomological dimension bound by testing the single
degree n+1 with constant Z/p coefficients on all open subgroups.
-/

@[expose] public noncomputable section

open CategoryTheory HomologicalComplex
open TruthMines.Core.NumberTheory.EllipticArithmetic
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology

set_option backward.isDefEq.respectTransparency false

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G]

/-- Standard p-cohomological dimension bound for discrete primary
torsion modules, phrased in the actual continuous cohomology. -/
def HasPCohomologicalDimensionLE (p : ℕ) (G : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (n : ℕ) : Prop :=
  ∀ (A : Rep.{0,0,0} ℤ G),
    (∀ a : A, IsLocallyConstant (fun g : G => A.ρ g a)) →
    (∀ a : A, ∃ r : ℕ, (p^r) • a = 0) →
    ∀ q : ℕ, n < q → Subsingleton (continuousCohomology q (discreteTopRep A))

private theorem primeTorsion_shift (p d : ℕ)
    (h : ∀ (A : Rep.{0,0,0} ℤ G),
      (∀ a : A, IsLocallyConstant (fun g : G => A.ρ g a)) →
      (∀ a : A, p • a = 0) →
      Subsingleton (continuousCohomology (d+1) (discreteTopRep A)))
    (A : Rep.{0,0,0} ℤ G)
    (hA : ∀ a : A, IsLocallyConstant (fun g : G => A.ρ g a))
    (ht : ∀ a : A, p • a = 0) :
    Subsingleton (continuousCohomology (d+2) (discreteTopRep A)) := by
  let B := nativeCoinducedRep A
  letI : Module ℤ (B : Type) := B.hV2
  let f : A ⟶ B := nativeCoinducedUnit A
  let W := f.hom.range.toSubmodule
  have hW (g : G) : W ≤ W.comap (B.ρ g) := by
    rintro _ ⟨a,rfl⟩
    exact ⟨A.ρ g a, Rep.hom_comm_apply f g a⟩
  let Q := B.quotient W hW
  let S : ShortComplex (Rep.{0,0,0} ℤ G) :=
    ShortComplex.mk f (B.mkQ W hW) (by
      apply Rep.hom_ext
      apply DFunLike.ext
      intro a
      exact (Submodule.Quotient.mk_eq_zero W).2 ⟨a,rfl⟩)
  have hS : S.ShortExact := by
    refine ShortComplex.ShortExact.mk'
      ((forget₂ (Rep ℤ G) (ModuleCat ℤ)).reflects_exact_of_faithful S ?_) ?_ ?_
    · apply (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2
      intro b
      exact (Submodule.Quotient.mk_eq_zero W).trans Iff.rfl
    · apply (Rep.mono_iff_injective _).2
      intro a b hab
      exact congrArg (fun x : B => x (1 : G)) hab
    · exact (Rep.epi_iff_surjective _).2 W.mkQ_surjective
  have hB := nativeCoinducedOrbit_locallyConstant A hA
  have hQ (q : Q) : IsLocallyConstant (fun g : G => Q.ρ g q) := by
    obtain ⟨b,rfl⟩ := W.mkQ_surjective q
    exact (hB b).comp W.mkQ
  have htB (b : B) : p • b = 0 := by
    apply ContinuousMap.ext
    intro g
    exact ht (b g)
  have htQ (q : Q) : p • q = 0 := by
    obtain ⟨b,rfl⟩ := W.mkQ_surjective q
    rw [← map_nsmul,htB,map_zero]
  have hzero := h Q hQ htQ
  have hBzero := nativeCoinducedH_succ_subsingleton A (d+1)
  have he := (nativeContinuousLongExact hS hB (d+1)).2.2
  have hz (x : continuousCohomology (d+2) (discreteTopRep A)) : x = 0 := by
    obtain ⟨y,hy⟩ := (he x).1 (hBzero.elim _ _)
    rw [hzero.elim y 0,map_zero] at hy
    exact hy.symm
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

variable (p : ℕ) [Fact p.Prime]

/-- Vanishing with all prime-torsion discrete coefficients in one positive
degree implies the standard upper bound on p-cohomological dimension. -/
theorem hasPCohomologicalDimensionLE_of_primeTorsion (n : ℕ)
    (h : ∀ (A : Rep.{0,0,0} ℤ G),
      (∀ a : A, IsLocallyConstant (fun g : G => A.ρ g a)) →
      (∀ a : A, p • a = 0) →
      Subsingleton (continuousCohomology (n+1) (discreteTopRep A))) :
    HasPCohomologicalDimensionLE p G n := by
  have hv (j : ℕ) : ∀ (A : Rep.{0,0,0} ℤ G),
      (∀ a : A, IsLocallyConstant (fun g : G => A.ρ g a)) →
      (∀ a : A, p • a = 0) →
      Subsingleton (continuousCohomology (n+j+1) (discreteTopRep A)) := by
    induction j with
    | zero => simpa using h
    | succ j ih =>
      intro A hA ht
      exact primeTorsion_shift p (n+j) ih A hA ht
  intro A hA ht q hq
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_lt hq
  rw [hk]
  simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
    primaryCohomology_succ_subsingleton p (n+k)
      (fun B hB hLC => hv k B hLC hB) A hA ht

/-- The classical test for p-cohomological dimension: it suffices to test
constant Z/p coefficients in degree n+1 on every open subgroup.
The converse uses actual open-subgroup coinduction and Shapiro. -/
theorem hasPCohomologicalDimensionLE_iff_openSubgroups (n : ℕ) :
    HasPCohomologicalDimensionLE p G n ↔
      ∀ S : OpenSubgroup G, Subsingleton (continuousCohomology (n+1)
        (discreteTopRep (Rep.trivial ℤ S (ZMod p)))) := by
  constructor
  · intro h S
    let A := Rep.trivial ℤ S (ZMod p)
    let B := openCoinduced S A
    have hA (a : A) : IsLocallyConstant (fun g : S => A.ρ g a) :=
      IsLocallyConstant.const a
    have hB := openCoinduced_orbit_locallyConstant S A hA
    have ht (b : B) : ∃ r : ℕ, (p^r) • b = 0 := by
      refine ⟨1,?_⟩
      rw [pow_one]
      apply Subtype.ext
      funext g
      change p • b.val g = 0
      exact ZModModule.char_nsmul_eq_zero p (b.val g)
    have hz := h B hB ht (n+1) (Nat.lt_succ_self _)
    let e := continuousShapiroEquiv S A (n+1)
    exact ⟨fun x y => e.symm.injective (hz.elim _ _)⟩
  · intro h
    apply hasPCohomologicalDimensionLE_of_primeTorsion p n
    exact primeTorsion_vanish_of_finite p n
      (fun A _ hA ht => finitePrimeTorsion_vanish_of_openSubgroups p n h A hA ht)

end TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
