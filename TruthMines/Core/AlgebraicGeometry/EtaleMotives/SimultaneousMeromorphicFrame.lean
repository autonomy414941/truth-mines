/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.DivisorialFrameApproximation

/-! # Weak approximation of meromorphic frames at codimension-one centres
A single rational scalar agrees, up to a local unit, with any finitely
many independently prescribed rational frames at distinct divisors of
an affine integral scheme. Ordinary singular local rings, not DVRs, are used. -/

@[expose] public noncomputable section
open Set IsLocalRing
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
universe u v
variable {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]
variable {K : Type v} [Field K] [Algebra R K] [IsFractionRing R K]

private abbrev localA (K : Type v) [Field K] [Algebra R K] [IsFractionRing R K] (p : PrimeSpectrum R) :=
  Localization.subalgebra.ofField K p.asIdeal.primeCompl p.asIdeal.primeCompl_le_nonZeroDivisors
local instance (p : PrimeSpectrum R) : IsLocalRing
    (Localization.subalgebra.ofField K p.asIdeal.primeCompl p.asIdeal.primeCompl_le_nonZeroDivisors) :=
  IsLocalization.AtPrime.isLocalRing _ p.asIdeal

private def maximalFibre (K : Type v) [Field K] [Algebra R K] [IsFractionRing R K] (p : PrimeSpectrum R) :
    Submodule R K :=
  ((maximalIdeal (localA K p)).restrictScalars R).map (localA K p).val.toLinearMap

private theorem unit_plus_fibre (p : PrimeSpectrum R) {x t : K}
    (hx : isLocalFractionUnit p x) (ht : t ∈ maximalFibre K p) : isLocalFractionUnit p (x+t) := by
  obtain ⟨v,rfl⟩ := hx
  obtain ⟨y,hy,rfl⟩ := ht
  have hy' : y ∈ maximalIdeal (localA K p) := hy
  have hu : IsUnit (v.val+y) := by
    by_contra h
    have hh : v.val+y ∈ maximalIdeal (localA K p) := h
    have hm : v.val ∈ maximalIdeal (localA K p) := by simpa using (maximalIdeal (localA K p)).sub_mem hh hy'
    exact hm v.isUnit
  exact ⟨hu.unit,by simp⟩

private theorem clearing_cross_term {p q : PrimeSpectrum R} (hp : p.asIdeal.height = 1)
    (hq : q.asIdeal.height = 1) (hne : p ≠ q) (t : K) :
    ∃ a : R, a ∉ p.asIdeal ∧ algebraMap R K a * t ∈ maximalFibre K q := by
  have hnot : ¬ q.asIdeal ≤ p.asIdeal := by
    intro he
    have hh := Ideal.height_strict_mono_of_isPrime (lt_of_le_of_ne he (fun e ↦ hne (PrimeSpectrum.ext e.symm)))
    rw [hp,hq] at hh
    exact (lt_irrefl _) hh
  obtain ⟨c,hcq,hcp⟩ := Set.not_subset.mp hnot
  obtain ⟨n,hn⟩ := clearFraction_at_heightOne q hq c hcq t
  refine ⟨c^(n+1),fun hh ↦ hcp (p.isPrime.mem_of_pow_mem _ hh),?_⟩
  let B := localA K q
  have hm := (IsLocalization.AtPrime.to_map_mem_maximal_iff B q.asIdeal c).mpr hcq
  let b : B := ⟨algebraMap R K (c^n)*t,hn⟩
  refine ⟨b*algebraMap R B c,(maximalIdeal B).mul_mem_left b hm,?_⟩
  change (algebraMap R K (c^n)*t)*algebraMap R K c = algebraMap R K (c^(n+1))*t
  rw [pow_succ,map_mul]; ring

private theorem localUnit_algebraMap (p : PrimeSpectrum R) {c : R} (hc : c ∉ p.asIdeal) :
    isLocalFractionUnit p (algebraMap R K c) := by
  have hu := (IsLocalization.AtPrime.isUnit_to_map_iff (localA K p) p.asIdeal c).mpr hc
  exact ⟨hu.unit,congrArg Subtype.val hu.unit_spec⟩

private theorem meromorphicFrame_term (P : Finset (PrimeSpectrum R))
    (hp : ∀ p ∈ P, p.asIdeal.height = 1) (g : P → Kˣ) (i : P) :
    ∃ x : K, isLocalFractionUnit i.val (x/(g i : K)) ∧
      ∀ j : P, j ≠ i → x / (g j : K) ∈ maximalFibre K j.val := by
  classical
  let J := {j : P // j ≠ i}
  have h (j : J) := clearing_cross_term (hp _ i.prop) (hp _ j.val.prop)
    (fun e ↦ j.prop (Subtype.ext e.symm)) ((g i : K) / (g j.val : K))
  choose a ha hmem using h
  let b : R := ∏ j : J, a j
  have hb : b ∉ i.val.asIdeal := fun hh ↦ by
    obtain ⟨j,_,hj⟩ := i.val.isPrime.prod_mem_iff.mp hh
    exact ha j hj
  refine ⟨algebraMap R K b * (g i : K),?_,?_⟩
  · simpa using localUnit_algebraMap (K := K) i.val hb
  · intro j hj
    let l : J := ⟨j,hj⟩
    let d := ∏ k ∈ Finset.univ.erase l, a k
    have he : b = d*a l := (Finset.prod_erase_mul _ _ (Finset.mem_univ l)).symm
    have hm := (maximalFibre K j.val).smul_mem d (hmem l)
    rw [Algebra.smul_def] at hm
    change algebraMap R K d * (algebraMap R K (a l) * ((g i : K)/(g j : K))) ∈ maximalFibre K j.val at hm
    rw [he,map_mul]
    convert hm using 1 <;> ring

/-- Weak approximation for the actual unit groups at a finite family of
incomparable height-one local rings, including nonnormal one-dimensional rings.
Each prescribed rational frame can be matched independently, up to a local unit. -/
theorem exists_common_meromorphic_frame (P : Finset (PrimeSpectrum R))
    (hp : ∀ p ∈ P, p.asIdeal.height = 1) (g : P → Kˣ) :
    ∃ x : Kˣ, ∀ p : P, isLocalFractionUnit p.val ((x : K) / (g p : K)) := by
  classical
  by_cases he : Nonempty P
  · choose a ha hc using meromorphicFrame_term (K := K) P hp g
    let x : K := ∑ j : P, a j
    have hfor (p : P) : isLocalFractionUnit p.val (x / (g p : K)) := by
      have hx : x = a p + ∑ j ∈ Finset.univ.erase p, a j :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ p)).symm
      rw [hx,add_div,div_eq_mul_inv (∑ j ∈ Finset.univ.erase p, a j),Finset.sum_mul]
      apply unit_plus_fibre p.val (ha p)
      exact (maximalFibre K p.val).sum_mem (fun j hj ↦ by simpa only [div_eq_mul_inv] using hc j p (Finset.ne_of_mem_erase hj).symm)
    obtain ⟨p⟩ := he
    have hn : x ≠ 0 := by
      intro hz
      obtain ⟨u,hu⟩ := hfor p
      rw [hz,zero_div] at hu
      exact u.ne_zero (Subtype.ext hu)
    exact ⟨Units.mk0 x hn,hfor⟩
  · exact ⟨1,fun p ↦ (he ⟨p⟩).elim⟩

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
