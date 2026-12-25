/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.FilteredHomology
public import Mathlib.Algebra.DirectSum.Module

/-! A locally finite split family of cochain subcomplexes induces the
canonical direct-sum decomposition of its actual module homology. -/

@[expose] public noncomputable section

open CategoryTheory HomologicalComplex
open scoped DirectSum

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology

universe u
variable {k I : Type u} [CommRing k] [DecidableEq I]
variable (C : I → CochainComplex (ModuleCat.{u} k) ℕ)
  (D : CochainComplex (ModuleCat.{u} k) ℕ)
  (p : ∀ i, C i ⟶ D) (r : ∀ i, D ⟶ C i)

def locallyFiniteHomologyMap (n : ℕ) :
    (⨁ i, ((C i).homology n : Type u)) →ₗ[k] D.homology n :=
  DirectSum.toModule k I _ (fun i => (homologyMap (p i) n).hom)

variable (hself : ∀ i, p i ≫ r i = 𝟙 _)
  (horth : ∀ i j, i ≠ j → p i ≫ r j = 0)
  (hfinite : ∀ n (x : D.X n), ∃ s : Finset I, ∑ i ∈ s, (p i).f n ((r i).f n x) = x)

include hself horth in
theorem locallyFiniteHomologyMap_proj (n : ℕ) (j : I)
    (x : ⨁ i, ((C i).homology n : Type u)) :
    homologyMap (r j) n (locallyFiniteHomologyMap C D p n x) = x j := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of i y =>
    change homologyMap (r j) n (locallyFiniteHomologyMap C D p n
      (DirectSum.lof k I _ i y)) = _
    rw [locallyFiniteHomologyMap, DirectSum.toModule_lof]
    change homologyMap (r j) n (homologyMap (p i) n y) = _
    rw [← ConcreteCategory.comp_apply, ← homologyMap_comp]
    by_cases h : i = j
    · subst h
      rw [hself, homologyMap_id]
      simp
    · rw [horth _ _ h, homologyMap_zero]
      change 0 = (DFinsupp.single i y : Π₀ i, ((C i).homology n : Type u)) j
      rw [DFinsupp.single_eq_of_ne (Ne.symm h)]
  | add x y hx hy => simp [map_add, hx, hy]

include hself horth in
theorem locallyFiniteHomologyMap_injective (n : ℕ) :
    Function.Injective (locallyFiniteHomologyMap C D p n) := by
  intro x y h
  ext j
  rw [← locallyFiniteHomologyMap_proj C D p r hself horth n j x,
    ← locallyFiniteHomologyMap_proj C D p r hself horth n j y, h]

include hfinite in
theorem locallyFiniteHomologyMap_surjective (n : ℕ) :
    Function.Surjective (locallyFiniteHomologyMap C D p n) := by
  intro x
  obtain ⟨z,rfl⟩ := (ModuleCat.epi_iff_surjective (D.homologyπ n)).1 inferInstance x
  obtain ⟨s,hs⟩ := hfinite n (D.iCycles n z)
  let z' (i : I) := cyclesMap (r i) n z
  let w := ∑ i ∈ s, cyclesMap (p i) n (z' i)
  have hw : w = z := by
    apply (ModuleCat.mono_iff_injective (D.iCycles n)).1 inferInstance
    unfold w
    rw [map_sum]
    convert hs using 1
    apply Finset.sum_congr rfl
    intro i hi
    have hp := congrArg (fun f : (C i).cycles n ⟶ D.X n => f (z' i)) (cyclesMap_i (p i) n)
    have hr := congrArg (fun f : D.cycles n ⟶ (C i).X n => f z) (cyclesMap_i (r i) n)
    simp only [ConcreteCategory.comp_apply] at hp hr
    exact hp.trans (congrArg ((p i).f n) hr)
  refine ⟨∑ i ∈ s, DirectSum.lof k I _ i ((C i).homologyπ n (z' i)), ?_⟩
  rw [map_sum, ← hw]
  unfold w
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [locallyFiniteHomologyMap, DirectSum.toModule_lof]
  change homologyMap (p i) n ((C i).homologyπ n (z' i)) = _
  rw [← ConcreteCategory.comp_apply, homologyπ_naturality, ConcreteCategory.comp_apply]

/-- The comparison is the sum of the actual inclusion maps on homology. -/
def locallyFiniteHomologyEquiv (n : ℕ) :
    (⨁ i, ((C i).homology n : Type u)) ≃ₗ[k] D.homology n :=
  LinearEquiv.ofBijective (locallyFiniteHomologyMap C D p n)
    ⟨locallyFiniteHomologyMap_injective C D p r hself horth n,
      locallyFiniteHomologyMap_surjective C D p r hfinite n⟩

end TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
