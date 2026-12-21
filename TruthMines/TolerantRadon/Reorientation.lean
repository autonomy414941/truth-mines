module

public import TruthMines.Core.Combinatorics.AntipodalShattering
public import Mathlib.Combinatorics.Matroid.Circuit
public import Mathlib.Data.ENat.Lattice

/-!
# Neighborly reorientations of uniform oriented matroids

We use the circuit–cocircuit definition of an orientation of a Mathlib matroid:
choose one signature on each circuit and cocircuit, orthogonal on every overlapping pair.
An antipodal shattering bound counts all reorientations with a monochromatic circuit.
-/

@[expose] public section

namespace TruthMines.TolerantRadon

open Finset
open scoped symmDiff

variable {n r : ℕ}

/-- An orientation specified by a dual pair of signatures. Each positive part represents
the two opposite signed circuits (respectively cocircuits) on its support. -/
structure Orientation (M : Matroid (Fin n)) where
  circuitPlus (C : Finset (Fin n)) : M.IsCircuit (C : Set (Fin n)) →
    {p : Finset (Fin n) // p ⊆ C}
  cocircuitPlus (K : Finset (Fin n)) : M.IsCocircuit (K : Set (Fin n)) →
    {p : Finset (Fin n) // p ⊆ K}
  orthogonal : ∀ C hC K hK, (C ∩ K).Nonempty →
    (∃ i ∈ C ∩ K, i ∈ (circuitPlus C hC).val ↔ i ∈ (cocircuitPlus K hK).val) ∧
    (∃ i ∈ C ∩ K, ¬ (i ∈ (circuitPlus C hC).val ↔ i ∈ (cocircuitPlus K hK).val))

/-- The bases of the rank-`r` uniform matroid are exactly the `r`-subsets. -/
def IsUniformOfRank (M : Matroid (Fin n)) (r : ℕ) : Prop :=
  ∀ B : Finset (Fin n), M.IsBase (B : Set (Fin n)) ↔ B.card = r

variable {M : Matroid (Fin n)}

/-- After reversing the signs in `z`, each signed circuit has at least `k+1`
elements of each sign. On a circuit, the new positive signs are the mismatches
between `z` and the original positive part. -/
def IsNeighborlyAfter (O : Orientation M) (k : ℕ) (z : Finset (Fin n)) : Prop :=
  ∀ C hC, let diff := (O.circuitPlus C hC).val ∆ z
          k < (C ∩ diff).card ∧ k < (C \ diff).card

private def Monochrome (O : Orientation M) (z : Finset (Fin n)) : Prop :=
  ∃ C hC, (∀ i ∈ C, i ∈ z ↔ i ∈ (O.circuitPlus C hC).val) ∨
           (∀ i ∈ C, i ∈ z ↔ i ∉ (O.circuitPlus C hC).val)

private noncomputable def monochromeFamily (O : Orientation M) : Finset (Finset (Fin n)) := by
  classical
  exact univ.filter (Monochrome O)

private theorem mem_monochromeFamily (O : Orientation M) (z : Finset (Fin n)) :
    z ∈ monochromeFamily O ↔ Monochrome O z := by classical simp [monochromeFamily]

private theorem monochrome_compl {O : Orientation M} {z : Finset (Fin n)} :
    Monochrome O z → Monochrome O zᶜ := by
  rintro ⟨C, hC, h | h⟩
  · exact ⟨C, hC, Or.inr fun i hi => mem_compl.trans (not_congr (h i hi))⟩
  · refine ⟨C, hC, Or.inl fun i hi => ?_⟩
    simp [h i hi]

private theorem base_of_insert_compl (hu : IsUniformOfRank M r) {K : Finset (Fin n)}
    (hK : Kᶜ.card + 1 = r) {i : Fin n} (hi : i ∈ K) :
    M.IsBase (insert i Kᶜ : Finset (Fin n)) := by
  apply (hu _).mpr
  rwa [card_insert_of_notMem (by simpa using hi)]

/-- A set whose complement has `r-1` elements is a minimal transversal of the bases. -/
private theorem cocircuit_of_card_compl (hu : IsUniformOfRank M r) {K : Finset (Fin n)}
    (hK : Kᶜ.card + 1 = r) : M.IsCocircuit (K : Set (Fin n)) := by
  classical
  apply Matroid.isCocircuit_iff_minimal.mpr
  constructor
  · intro B hB
    by_contra h
    have hsub : B.toFinset ⊆ Kᶜ := by
      intro i hi
      exact mem_compl.mpr (fun hiK => h ⟨i, hiK, Set.mem_toFinset.mp hi⟩)
    have hc := card_le_card hsub
    have hb : B.toFinset.card = r := (hu _).mp (by simpa using hB)
    omega
  · intro Y hY hsub i hi
    obtain ⟨j, hj, hjB⟩ := hY _ (base_of_insert_compl hu hK hi)
    rcases mem_insert.mp hjB with rfl | hj'
    · exact hj
    · exact False.elim (mem_compl.mp hj' (hsub hj))

private theorem circuit_meets (hu : IsUniformOfRank M r) {K C : Finset (Fin n)}
    (hK : Kᶜ.card + 1 = r) (hpos : K.Nonempty) (hC : M.IsCircuit (C : Set (Fin n))) :
    (C ∩ K).Nonempty := by
  obtain ⟨i, hi⟩ := hpos
  by_contra h
  apply hC.not_indep
  apply (base_of_insert_compl hu hK hi).indep.subset
  intro j hj
  exact mem_insert_of_mem (mem_compl.mpr (fun hjK => h ⟨j, mem_inter.mpr ⟨hj, hjK⟩⟩))

private theorem card_le_of_monochrome_shatters (O : Orientation M) (hu : IsUniformOfRank M r)
    (hr : 0 < r) (hrn : r < n) (s : Finset (Fin n))
    (hs : (monochromeFamily O).Shatters s) : s.card ≤ n - r := by
  classical
  by_contra! h
  obtain ⟨K, hKs, hKc⟩ := exists_subset_card_eq (show n - r + 1 ≤ s.card by omega)
  have hk : Kᶜ.card + 1 = r := by rw [card_compl, Fintype.card_fin, hKc]; omega
  have hK := cocircuit_of_card_compl hu hk
  let p := O.cocircuitPlus K hK
  obtain ⟨z, hz, he⟩ := hs (p.property.trans hKs)
  have hmatch (i : Fin n) (hi : i ∈ K) : i ∈ z ↔ i ∈ p.val := by
    simpa [hKs hi] using Finset.ext_iff.mp he i
  obtain ⟨C, hC, hsign⟩ := (mem_monochromeFamily _ _).mp hz
  have hmeet := circuit_meets hu hk (card_pos.mp (by omega)) hC
  obtain ⟨⟨i, hi, hagree⟩, ⟨j, hj, hdiff⟩⟩ := O.orthogonal C hC K hK hmeet
  rcases hsign with hall | hnone
  · exact hdiff ((hall j (mem_inter.mp hj).1).symm.trans (hmatch j (mem_inter.mp hj).2))
  · have H := (hmatch i (mem_inter.mp hi).2).trans hagree.symm
    have H' := hnone i (mem_inter.mp hi).1
    tauto

private theorem neighborly_of_far (O : Orientation M) (t : ℕ) (z : Finset (Fin n))
    (hz : ∀ u ∈ monochromeFamily O, t < (u ∆ z).card) : IsNeighborlyAfter O t z := by
  intro C hC
  let p := (O.circuitPlus C hC).val
  let D := p ∆ z
  have flip (e : Finset (Fin n)) (he : Monochrome O (e ∆ z)) : t < e.card := by
    simpa only [symmDiff_symmDiff_cancel_right] using
      hz _ ((mem_monochromeFamily _ _).mpr he)
  constructor
  · apply flip (C ∩ D)
    refine ⟨C, hC, Or.inl fun i hi => ?_⟩
    simp only [D, mem_symmDiff, mem_inter, hi, true_and]
    change ((_ ∧ _) ∨ _) ↔ i ∈ p
    tauto
  · apply flip (C \ D)
    refine ⟨C, hC, Or.inr fun i hi => ?_⟩
    simp only [D, mem_symmDiff, mem_sdiff, hi, true_and]
    change ((_ ∧ _) ∨ _) ↔ i ∉ p
    tauto

/-- Every uniform rank-`r` oriented matroid on `n` elements admits a `t`-neighborly
reorientation under the binomial volume bound, without a realizability assumption. -/
theorem exists_neighborly_reorientation (O : Orientation M) (hu : IsUniformOfRank M r)
    (hr : 0 < r) (hrn : r < n) (t : ℕ)
    (h : 2 * binomialVolume (n - 1) (n - r - 1) * binomialVolume n t < 2 ^ n) :
    ∃ z, IsNeighborlyAfter O t z := by
  have hc := card_antipodal_le (monochromeFamily O) (⟨0, by omega⟩ : Fin n) (n - r - 1)
    (fun u hu => (mem_monochromeFamily _ _).mpr (monochrome_compl ((mem_monochromeFamily _ _).mp hu)))
    (fun s hs => (card_le_of_monochrome_shatters O hu hr hrn s hs).trans (by omega))
  simp only [Fintype.card_fin] at hc
  obtain ⟨z, hz⟩ := exists_far_signs (monochromeFamily O) t (by
    simpa only [Fintype.card_fin] using (Nat.mul_le_mul_right _ hc).trans_lt h)
  exact ⟨z, neighborly_of_far O t z hz⟩

/-- The generalized McMullen number: the supremum of the sizes at which every uniform
oriented matroid of rank `r` admits a `k`-neighborly reorientation. -/
noncomputable def neighborlyCapacity (r k : ℕ) : ENat :=
  sSup {v | ∃ n : ℕ, v = (n : ENat) ∧ r ≤ n ∧ ∀ M : Matroid (Fin n),
    IsUniformOfRank M r → ∀ O : Orientation M, ∃ z, IsNeighborlyAfter O k z}

/-- The finite counting bound for the generalized McMullen number. -/
theorem le_neighborlyCapacity (hr : 0 < r) (hrn : r < n) (k : ℕ)
    (h : 2 * binomialVolume (n - 1) (n - r - 1) * binomialVolume n k < 2 ^ n) :
    (n : ENat) ≤ neighborlyCapacity r k :=
  le_sSup ⟨n, rfl, hrn.le, fun _ hu O => exists_neighborly_reorientation O hu hr hrn k h⟩

/-- For positive rank, arbitrarily large uniform oriented matroids always admit an
acyclic reorientation. Indeed their monochromatic-circuit family cannot shatter the cube. -/
theorem neighborlyCapacity_zero (hr : 0 < r) : neighborlyCapacity r 0 = ⊤ := by
  classical
  apply ENat.eq_top_iff_forall_ge.mpr
  intro m
  let n := max r m + 1
  have hrn : r < n := by dsimp [n]; omega
  have hmn : m ≤ n := by dsimp [n]; omega
  refine (ENat.natCast_le_natCast.mpr hmn).trans (le_sSup ⟨n, rfl, hrn.le, ?_⟩)
  intro M hu O
  have hproper : monochromeFamily O ≠ univ := by
    intro h
    have hs : (monochromeFamily O).Shatters univ := shatters_univ.mpr h
    have hc := card_le_of_monochrome_shatters O hu hr hrn univ hs
    simp only [card_univ, Fintype.card_fin] at hc
    omega
  obtain ⟨z, hz⟩ : ∃ z, z ∉ monochromeFamily O := by
    by_contra! h
    exact hproper (eq_univ_of_forall h)
  refine ⟨z, neighborly_of_far O 0 z (fun u hu => ?_)⟩
  exact card_pos.mpr (nonempty_iff_ne_empty.mpr (fun he =>
    hz ((Finset.symmDiff_eq_empty.mp he) ▸ hu)))

end TruthMines.TolerantRadon
