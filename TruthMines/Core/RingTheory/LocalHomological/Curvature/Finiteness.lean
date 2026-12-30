module

public import TruthMines.Core.RingTheory.LocalHomological.Curvature.SpectrumBound
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Set.Card

@[expose] public noncomputable section

namespace TruthMines.Core.RingTheory.LocalHomological.Curvature

open TruthMines.Core.RingTheory.LocalHomological
open scoped ENNReal

universe u

/-- Every finite list of distinct finite positive realized curvatures
has length at most the ring-only bound. Sorting gives exactly the
strict order required by the descending-positive-mean proof. -/
theorem finiteSubset_bound {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (G : MaximalGenerators R) (t : Finset ℝ≥0∞)
    (ht : (t:Set ℝ≥0∞) ⊆ curvatureSpectrum R \ ({0,⊤}:Set ℝ≥0∞)) :
    t.card≤curvatureBound G := by
  classical
  by_cases hem : t.Nonempty
  · have hrep (r : ℝ≥0∞) (hr : r∈t) : ∃ M : RatedModule R, M.r=r.toReal := by
      have h := ht hr
      have hr0 : r≠0 := by
        intro he
        exact h.2 (by simp [he])
      have hrt : r≠⊤ := by
        intro he
        exact h.2 (by simp [he])
      exact RatedModule.exists_of_mem h.1 hr0 hrt
    obtain ⟨r₀,hr₀⟩ := hem
    let default := Classical.choose (hrep r₀ hr₀)
    let rep := fun r : ℝ≥0∞ => if h:r∈t then Classical.choose (hrep r h) else default
    have hrep' (r : ℝ≥0∞) (hr : r∈t) : (rep r).r=r.toReal := by
      dsimp [rep]
      rw [dite_eq_left hr]
      exact Classical.choose_spec (hrep r hr)
    let ms := t.sort.map rep
    have hs : ms.Pairwise (fun M N => M.r < N.r) := by
      dsimp [ms]
      rw [List.pairwise_map]
      apply (t.sortedLT_sort.pairwise).imp_of_mem
      intro a b ha hb hab
      have ha' := (Finset.mem_sort (·≤·)).mp ha
      have hb' := (Finset.mem_sort (·≤·)).mp hb
      rw [hrep' a ha',hrep' b hb']
      have hat : a≠⊤ := fun he => (ht ha').2 (by simp [he])
      have hbt : b≠⊤ := fun he => (ht hb').2 (by simp [he])
      exact (ENNReal.toReal_lt_toReal hat hbt).2 hab
    have h := count_rates G ms hs
    simpa [ms,Finset.length_sort] using h
  · have ht0 : t.card=0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hem)
    simp [ht0]

/-- The exact curvature set of arbitrary finite modules is finite.
The bound for its finite positive part holds without any separate
assumption that the rates are uniformly bounded. -/
theorem finiteCurvatureSpectrum :
  ∀ (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R],
    (curvatureSpectrum R).Finite := by
  intro R _ _ _
  classical
  let G := maximalGenerators R
  let s := curvatureSpectrum R
  by_contra hs
  have hI : s.Infinite := hs
  have hsmall : ({0,⊤}:Set ℝ≥0∞).Finite := by simp
  obtain ⟨t,ht,htc⟩ := (hI.sdiff hsmall).exists_subset_card_eq (curvatureBound G+1)
  have h := finiteSubset_bound G t ht
  omega

end TruthMines.Core.RingTheory.LocalHomological.Curvature
