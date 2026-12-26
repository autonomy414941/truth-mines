module

public import TruthMines.Results.MaximumDualVC.Closure
public import Mathlib.Combinatorics.SetFamily.Shatter

/-!
# Maximum classes from vectors

A shattered set has to select all its columns, since it must realize a
single negative at any prescribed column. Conversely, closing the sets of
size at most $d$ produces distinct rows, giving equality in Sauer–Shelah.
-/

@[expose] public section

namespace TruthMines.Results.MaximumDualVC

open Finset

variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℚ V]
variable (v : Fin n → V) (d : ℕ) (O : Finset (Fin n))

/-- Keep the bits in $O$ and reverse the others. -/
def orient (R : Finset (Fin n)) : Finset (Fin n) :=
  univ.filter fun i => (i ∈ R ↔ i ∈ O)

@[simp] theorem mem_orient (R : Finset (Fin n)) (i : Fin n) :
    i ∈ orient O R ↔ (i ∈ R ↔ i ∈ O) := by
  simp [orient]

theorem orient_injective : Function.Injective (orient O) := by
  intro X Y he
  ext i
  have h := Finset.ext_iff.mp he i
  by_cases ho : i ∈ O
  · simpa [ho] using h
  · exact not_iff_not.mp (by simpa [ho] using h)

/-- All closed rows with at most $d$ selected columns, in the chosen orientation. -/
noncomputable def vectorClass : Finset (Finset (Fin n)) :=
  (rows v d).image (orient O)

variable {v d O} {G : Finset (Fin n)}

private theorem realize (h : (vectorClass v d O).Shatters G) (P : Fin n → Prop) :
    ∃ R ∈ rows v d, ∀ i ∈ G, i ∈ R ↔ P i := by
  classical
  obtain ⟨_, hr, he⟩ := h (filter_subset (fun i => (P i ↔ i ∈ O)) G)
  obtain ⟨R, hR, rfl⟩ := mem_image.mp hr
  refine ⟨R, hR, fun i hi => ?_⟩
  have h' := Finset.ext_iff.mp he i
  by_cases ho : i ∈ O <;> by_cases hp : P i <;> simpa [ho, hp, hi] using h'

private theorem shattered_selects_all (h : (vectorClass v d O).Shatters G) :
    select v d G = G := by
  refine Subset.antisymm (select_subset ..) ?_
  intro i hi
  obtain ⟨R, hr, hw⟩ := realize h (fun j => j ≠ i)
  by_contra hn
  have hc : i ∈ close v d (G.erase i) := by
    rw [mem_close, insert_erase hi]
    exact .inr hn
  have hsub : G.erase i ⊆ R := fun j hj =>
    (hw j (mem_erase.mp hj).2).mpr (mem_erase.mp hj).1
  have hin := close_mono v d hsub hc
  rw [((mem_rows ..).mp hr).1] at hin
  exact (hw i hi).mp hin rfl

theorem shattered_card_le (h : (vectorClass v d O).Shatters G) : G.card ≤ d := by
  obtain ⟨R, hr, hw⟩ := realize h (fun _ => True)
  have hsub : G ⊆ R := fun i hi => (hw i hi).mpr trivial
  have hle := select_card_mono v d hsub
  rw [shattered_selects_all h] at hle
  exact hle.trans ((mem_rows ..).mp hr).2

variable (n d) in
private def smallSets : Finset (Finset (Fin n)) :=
  (Iic d).biUnion fun k => powersetCard k univ

private theorem mem_small : G ∈ smallSets n d ↔ G.card ≤ d := by
  simp [smallSets]

private theorem small_card : (smallSets n d).card = ∑ k ∈ Iic d, n.choose k := by
  have hd : (↑(Iic d) : Set ℕ).PairwiseDisjoint
      (fun k => powersetCard k (univ : Finset (Fin n))) := by
    intro i _ j _ hne
    exact disjoint_left.mpr fun _ hi hj =>
      hne ((mem_powersetCard_univ.mp hi).symm.trans (mem_powersetCard_univ.mp hj))
  rw [smallSets, card_biUnion hd]
  simp [card_powersetCard]

variable (v d O)

private theorem small_le : (smallSets n d).card ≤ (vectorClass v d O).card := by
  refine card_le_card_of_injOn (fun G => orient O (close v d G)) ?_ ?_
  · intro G hG
    exact mem_image.mpr ⟨_, close_mem_rows v d G (mem_small.mp hG), rfl⟩
  · intro G hG H hH he
    have h := congrArg (select v d) (orient_injective O he)
    rwa [select_close, select_close, select_of_small v d _ (mem_small.mp hG),
      select_of_small v d _ (mem_small.mp hH)] at h

private theorem shatterer_eq : (vectorClass v d O).shatterer = smallSets n d := by
  refine eq_of_subset_of_card_le ?_ ((small_le v d O).trans (card_le_card_shatterer _))
  exact fun _ h => mem_small.mpr (shattered_card_le (mem_shatterer.mp h))

/-- The vector construction attains the full Sauer–Shelah count. -/
theorem vectorClass_card : (vectorClass v d O).card = ∑ k ∈ Iic d, n.choose k := by
  rw [← small_card]
  refine le_antisymm ?_ (small_le v d O)
  rw [← shatterer_eq v d O]
  exact card_le_card_shatterer _

theorem vectorClass_vcDim (hd : d ≤ n) : (vectorClass v d O).vcDim = d := by
  obtain ⟨G, _, hG⟩ := exists_subset_card_eq
    (show d ≤ (univ : Finset (Fin n)).card by simpa)
  apply le_antisymm (Finset.sup_le fun _ h => shattered_card_le (mem_shatterer.mp h))
  have hs : G ∈ (vectorClass v d O).shatterer := by
    rw [shatterer_eq, mem_small]
    exact hG.le
  exact hG.ge.trans (mem_shatterer.mp hs).card_le_vcDim

end TruthMines.Results.MaximumDualVC
