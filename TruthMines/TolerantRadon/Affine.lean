module

public import TruthMines.Core.Combinatorics.AntipodalShattering
public import TruthMines.Core.Geometry.TolerantPartition
public import Mathlib.Analysis.Convex.Radon
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.LocallyConvex.Separation

/-!
# A finite guarantee for tolerant Radon partitions

Radon's theorem bounds the size of every set shattered by the family of disjoint-hull
dichotomies. Strong separation extends a failed coloring of any surviving points
to such a dichotomy on the entire labeled configuration.
-/

@[expose] public section

namespace TruthMines.TolerantRadon

open Finset
open scoped symmDiff

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}

/-- Hull of the points with the given labels. Different labels can coincide in space. -/
def pointHull (P : ι → Fin d → ℝ) (s : Finset ι) : Set (Fin d → ℝ) :=
  convexHull ℝ (P '' (s : Set ι))

/-- Bipartitions whose two convex hulls are disjoint. -/
noncomputable def separableFamily (P : ι → Fin d → ℝ) : Finset (Finset ι) := by
  classical
  exact univ.filter (fun s => Disjoint (pointHull P s) (pointHull P sᶜ))

private theorem mem_separableFamily (P : ι → Fin d → ℝ) (s : Finset ι) :
    s ∈ separableFamily P ↔ Disjoint (pointHull P s) (pointHull P sᶜ) := by
  classical
  simp [separableFamily]

private theorem card_le_of_shatters (P : ι → Fin d → ℝ) (s : Finset ι)
    (h : (separableFamily P).Shatters s) : s.card ≤ d + 1 := by
  classical
  let f : s → Fin d → ℝ := fun i => P i.val
  suffices hi : AffineIndependent ℝ f by
    have hc := hi.card_le_finrank_succ
    have hd := Submodule.finrank_le (vectorSpan ℝ (Set.range f))
    simp at hc hd
    omega
  by_contra hdep
  obtain ⟨I, x, hx, hy⟩ := Convex.radon_partition hdep
  let t := s.filter (fun i => ∃ hi : i ∈ s, (⟨i, hi⟩ : s) ∈ I)
  obtain ⟨u, hu, he⟩ := h (filter_subset _ _ : t ⊆ s)
  have mem_u (i : s) : i.val ∈ u ↔ i ∈ I := by
    have H := Finset.ext_iff.mp he i.val
    simpa [t, i.property] using H
  apply (((Set.disjoint_left).mp ((mem_separableFamily P u).mp hu)) (a := x))
  · apply convexHull_mono (𝕜 := ℝ) _ hx
    rintro _ ⟨i, hi, rfl⟩
    exact ⟨i.val, (mem_u i).mpr hi, rfl⟩
  · apply convexHull_mono (𝕜 := ℝ) _ hy
    rintro _ ⟨i, hi, rfl⟩
    exact ⟨i.val, mem_compl.mpr (fun H => hi ((mem_u i).mp H)), rfl⟩

/-- Cover's bound for separable bipartitions of arbitrary labeled affine points. -/
theorem card_separable_le (P : ι → Fin d → ℝ) (a : ι) :
    (separableFamily P).card ≤ 2 * binomialVolume (Fintype.card ι - 1) d := by
  apply card_antipodal_le _ a _ _ (card_le_of_shatters P)
  intro u hu
  rw [mem_separableFamily, compl_compl]
  exact ((mem_separableFamily P u).mp hu).symm

private theorem extend_separation (P : ι → Fin d → ℝ) (z D : Finset ι)
    (h : Disjoint (pointHull P (z \ D)) (pointHull P (zᶜ \ D))) :
    ∃ u ∈ separableFamily P, u ∆ z ⊆ D := by
  classical
  have compactHull (s : Finset ι) : IsCompact (pointHull P s) :=
    ((s.finite_toSet.image P).isCompact_convexHull ℝ)
  obtain ⟨f, b, c, hleft, hbc, hright⟩ := geometric_hahn_banach_compact_closed
    (convex_convexHull ..) (compactHull _) (convex_convexHull ..) (compactHull _).isClosed h
  let u := univ.filter (fun i => f (P i) < b)
  have hu (i : ι) : i ∈ u ↔ f (P i) < b := by simp [u]
  have hmem (s : Finset ι) (i : ι) (hi : i ∈ s) : P i ∈ pointHull P s :=
    subset_convexHull ℝ _ ⟨i, hi, rfl⟩
  refine ⟨u, (mem_separableFamily P u).mpr ?_, ?_⟩
  · have hl : pointHull P u ⊆ {x | f x < b} := by
      apply convexHull_min _ (convex_halfSpace_lt f.toLinearMap.isLinear b)
      rintro _ ⟨i, hi, rfl⟩
      exact (hu i).mp hi
    have hr : pointHull P uᶜ ⊆ {x | b ≤ f x} := by
      apply convexHull_min _ (convex_halfSpace_ge f.toLinearMap.isLinear b)
      rintro _ ⟨i, hi, rfl⟩
      exact le_of_not_gt (fun H => (mem_compl.mp hi) ((hu i).mpr H))
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact (show f x < b from hl hx).not_ge (show b ≤ f x from hr hy)
  · intro i hi
    by_contra hD
    rcases mem_symmDiff.mp hi with ⟨hpos, hneg⟩ | ⟨hpos, hneg⟩
    · have H := hright _ (hmem _ i (mem_sdiff.mpr ⟨mem_compl.mpr hneg, hD⟩))
      exact ((hu i).mp hpos).not_ge (hbc.trans H).le
    · exact hneg ((hu i).mpr (hleft _ (hmem _ i (mem_sdiff.mpr ⟨hpos, hD⟩))))

/-- Under the binomial volume inequality, a single coloring survives every deletion
of at most `t` labels. This also applies to configurations with repeated points. -/
theorem exists_tolerant_radon_partition (P : ι → Fin d → ℝ) (t : ℕ)
    (h : 2 * binomialVolume (Fintype.card ι - 1) d * binomialVolume (Fintype.card ι) t <
      2 ^ Fintype.card ι) :
    ∃ z : Finset ι, ∀ D : Finset ι, D.card ≤ t →
      (pointHull P (z \ D) ∩ pointHull P (zᶜ \ D)).Nonempty := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl he =>
    simp [binomialVolume] at h
    rcases h with h | h <;> simpa using h 0 (Nat.zero_le _)
  | inr hn =>
    obtain ⟨z, hz⟩ := exists_far_signs (separableFamily P) t
      ((Nat.mul_le_mul_right _ (card_separable_le P hn.some)).trans_lt h)
    refine ⟨z, fun D hD => ?_⟩
    by_contra hfail
    obtain ⟨u, hu, hsub⟩ := extend_separation P z D
      (Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hfail))
    exact (hz u hu).not_ge ((card_le_card hsub).trans hD)

open TolerantTverberg

/-- The finite counting bound in the library's exact tolerant Tverberg number. -/
theorem tolerantRadonThreshold_le {n d t : ℕ}
    (h : 2 * binomialVolume (n - 1) d * binomialVolume n t < 2 ^ n) :
    tolerantTverbergThreshold d 2 t ≤ (n : ENat) := by
  classical
  apply tolerantTverbergThreshold_le_of_forall
  intro pts hn
  have hc : Fintype.card pts = n := (Fintype.card_coe _).trans hn
  obtain ⟨z, hz⟩ := exists_tolerant_radon_partition (fun i : pts => i.val) t (by simpa [hc] using h)
  let color (p : Fin d → ℝ) : Fin 2 := if ∃ i ∈ z, (i : Fin d → ℝ) = p then 0 else 1
  have hcolor (i : pts) : color i.val = if i ∈ z then 0 else 1 := by simp [color]
  refine ⟨color, fun deleted _ hD => ?_⟩
  let D := univ.filter (fun i : pts => i.val ∈ deleted)
  have hsize : D.card ≤ deleted.card := by
    apply card_le_card_of_injOn Subtype.val
    · intro i hi
      exact (mem_filter.mp hi).2
    · exact Subtype.val_injective.injOn
  obtain ⟨x, hx, hy⟩ := hz D (hsize.trans hD)
  refine ⟨x, Set.mem_iInter.mpr fun j => ?_⟩
  fin_cases j
  · apply convexHull_mono (𝕜 := ℝ) _ hx
    rintro _ ⟨i, hi, rfl⟩
    obtain ⟨hpos, hkeep⟩ := mem_sdiff.mp hi
    exact mem_filter.mpr ⟨i.property, fun hd => hkeep (by simpa [D] using hd),
      by simp [hcolor, hpos]⟩
  · apply convexHull_mono (𝕜 := ℝ) _ hy
    rintro _ ⟨i, hi, rfl⟩
    obtain ⟨hneg, hkeep⟩ := mem_sdiff.mp hi
    exact mem_filter.mpr ⟨i.property, fun hd => hkeep (by simpa [D] using hd),
      by simp [hcolor, mem_compl.mp hneg]⟩

end TruthMines.TolerantRadon
