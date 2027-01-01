/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.GenericBranchHomology

/-! # Prime avoidance without changing a given generic branch
A scalar invertible at one generic point can be altered off this branch
so as to be invertible at every generic point. It acts *identically* on
the entire generic branch lattice, not merely on its reduced quotient. -/

@[expose] public noncomputable section
open Module Function
open scoped Classical
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.CurveBranch
universe u
variable {R : Type u} [CommRing R] (p : minimalPrimes R)
attribute [local instance] minimalPrime_instance

theorem local_eq_zero_of_kills_branch {c : R} (h : ∀ z : lattice R p, c • z = 0) :
    algebraMap R (Localization.AtPrime p.val) c = 0 := by
  have e := congrArg (intoLocal p) (h (component R p 1))
  rw [←map_smul,intoLocal_component,map_zero,smul_eq_mul,mul_one] at e
  exact e

theorem mem_of_kills_branch {c : R} (h : ∀ z : lattice R p, c • z = 0) : c ∈ p.val := by
  by_contra hn
  have hu := (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime p.val) p.val c).mpr hn
  rw [local_eq_zero_of_kills_branch p h] at hu
  exact not_isUnit_zero hu

variable [IsNoetherianRing R]

/-- No assumption on the field of constants or the number of other generic
components. The residue on the chosen component is preserved as well. -/
theorem lift_generic_parameter (c : R) (hc : c ∉ p.val) :
    ∃ d : R, (∀ q ∈ minimalPrimes R, d ∉ q) ∧
      (∀ z : lattice R p, d • z = c • z) ∧
      Ideal.Quotient.mk p.val d = Ideal.Quotient.mk p.val c := by
  classical
  let _ := (minimalPrimes.finite_of_isNoetherianRing R).fintype
  choose sep hsep hkill using
    fun q : minimalPrimes R ↦ simultaneous_annihilator R q
  let E (q : minimalPrimes R) : R := if c ∈ q.val then sep q else 0
  have kill (q : minimalPrimes R) (z : lattice R p) : E q • z = 0 := by
    by_cases hq : c ∈ q.val
    · have ne : p ≠ q := by rintro rfl; exact hc hq
      simpa [E,hq] using hkill q p ne z
    · simp [E,hq]
  have hmem (q k : minimalPrimes R) (hne : k ≠ q) : E k ∈ q.val := by
    by_cases hc' : c ∈ k.val
    · simpa [E,hc'] using mem_of_kills_branch q (hkill k q hne.symm)
    · simp [E,hc']
  have heval (q : minimalPrimes R) :
      Ideal.Quotient.mk q.val (∑ k, E k) = Ideal.Quotient.mk q.val (E q) := by
    rw [map_sum]
    apply Finset.sum_eq_single q
    · intro k _ hne
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (hmem q k hne)
    · simp
  refine ⟨c + ∑ k, E k,?_,?_,?_⟩
  · intro Q hQ
    let q : minimalPrimes R := ⟨Q,hQ⟩
    change _ ∉ q.val
    rw [← Ideal.Quotient.eq_zero_iff_mem,map_add,heval]
    by_cases hx : c ∈ q.val
    · rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx,zero_add]
      simpa [E,hx,Ideal.Quotient.eq_zero_iff_mem] using hsep q
    · simpa [E,hx,Ideal.Quotient.eq_zero_iff_mem] using hx
  · intro z
    rw [add_smul,Finset.sum_smul,Finset.sum_eq_zero (fun k _ ↦ kill k z),add_zero]
  · simp [map_add,heval,E,hc]

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.CurveBranch
