/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Algebra.BrauerGroup.IndexCharacterization
public import Mathlib.GroupTheory.Sylow

/-!
# Prime-to-p splitting fields

The fixed field of a Sylow subgroup of the Galois group of a
finite Galois splitting field has degree prime to p, and the upper
extension has p-power degree.
-/

@[expose] public noncomputable section

open IntermediateField TruthMines.Core.Algebra.CentralSimple

namespace TruthMines.Core.Algebra.BrauerGroup

universe u
variable {K L : Type u} [Field K] [Field L] [Algebra K L]
  [FiniteDimensional K L] [IsGalois K L]

private theorem exists_sylow_intermediateField (p : ℕ) [Fact p.Prime] :
    ∃ E : IntermediateField K L, ¬ p ∣ Module.finrank K E ∧
      ∃ a : ℕ, Module.finrank E L = p^a := by
  let P : Sylow p Gal(L/K) := Classical.choice inferInstance
  let E := fixedField (P : Subgroup Gal(L/K))
  have hd : Module.finrank K E = (P : Subgroup Gal(L/K)).index := by
    rw [finrank_eq_fixingSubgroup_index,fixingSubgroup_fixedField]
  obtain ⟨a,ha⟩ := P.isPGroup'.exists_card_eq
  exact ⟨E,hd.symm ▸ P.not_dvd_index,a,(finrank_fixedField_eq_card _).trans ha⟩

omit [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L] in
/-- Gille–Szamuely Lemma 4.5.14: if p does not divide the period,
the actual Brauer class splits over a finite separable extension of
degree prime to p. This is the genuine Sylow fixed-field argument. -/
theorem brauerGroup_exists_primeToSplittingDegree (x : _root_.BrauerGroup.{u,u} K)
    (p : ℕ) (hp : p.Prime) (hnot : ¬ p ∣ orderOf x) :
    ∃ n, IsSeparableSplittingDegree x n ∧ ¬ p ∣ n := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨A,hA⟩ := Quotient.exists_rep x
  obtain ⟨L,hL,hG,n,hn,⟨e⟩⟩ := centralSimple_exists_finiteGalois_splittingField K A
  let : FiniteDimensional K L := hL
  let : IsGalois K L := hG
  have hs : brauerBaseChange (K := K) (L := L) x = 1 := by
    rw [← hA]
    exact (brauerBaseChange_eq_one_iff_split A).2 ⟨n,hn,⟨e⟩⟩
  obtain ⟨E,hpE,a,ha⟩ := exists_sylow_intermediateField (K := K) (L := L) p
  let r : relativeBrauerGroup K L := ⟨x,hs⟩
  let y := relativeBrauerRestriction (E := E) r
  have h1 : y ^ orderOf x = 1 := by
    apply Subtype.ext
    change (brauerBaseChange (K := K) (L := E) x) ^ orderOf x = 1
    rw [← map_pow,pow_orderOf_eq_one,map_one]
  have h2 : y ^ p^a = 1 := by
    rw [← ha]
    exact relativeBrauer_pow_finrank y
  have hy : y = 1 := orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes
    (hp.coprime_pow_of_not_dvd hnot) (orderOf_dvd_of_pow_eq_one h1) (orderOf_dvd_of_pow_eq_one h2))
  have hxE : brauerBaseChange (K := K) (L := E) x = 1 := congrArg Subtype.val hy
  exact ⟨Module.finrank K E,⟨E,inferInstance,inferInstance,inferInstance,inferInstance,rfl,hxE⟩,hpE⟩

omit [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L] in
/-- Brauer, Gille–Szamuely Proposition 4.5.13: the period of an
actual Brauer class and the index of its central division
representative have exactly the same prime factors. -/
theorem brauerIndex_prime_dvd_iff (x : _root_.BrauerGroup.{u,u} K) {p : ℕ} (hp : p.Prime) :
    p ∣ brauerIndex x ↔ p ∣ orderOf x := by
  constructor
  · intro h
    by_contra hnot
    obtain ⟨n,hs,hn⟩ := brauerGroup_exists_primeToSplittingDegree x p hp hnot
    exact hn (h.trans (brauerIndex_dvd_splitDegree x hs))
  · intro h
    exact h.trans (brauerPeriod_dvd_index x)

end TruthMines.Core.Algebra.BrauerGroup
