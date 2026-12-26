module

public import TruthMines.Results.AmpleObstruction.Binary
public import Mathlib.Data.Fintype.BigOperators

/-!
# Passing between masks and finite sets

Pajor's inequality applied to the complement gives the reverse cardinal
bound when every shattered mask has a cube.
-/

@[expose] public section

namespace TruthMines.Results.AmpleObstruction

open Finset

variable {X : Type} [Fintype X] [DecidableEq X]

def mask (s : Finset X) : Row X := fun i => decide (i ∈ s)
def supp (x : Row X) : Finset X := univ.filter (fun i => x i = true)

omit [Fintype X] in
@[simp] theorem mask_true (s : Finset X) (i : X) : mask s i = true ↔ i ∈ s := by
  simp [mask]

omit [DecidableEq X] in
@[simp] theorem mem_supp (x : Row X) (i : X) : i ∈ supp x ↔ x i = true := by
  simp [supp]

@[simp] theorem mask_supp (x : Row X) : mask (supp x) = x := by
  funext i
  simp [mask]

@[simp] theorem supp_mask (s : Finset X) : supp (mask s) = s := by
  ext i
  simp

open scoped Classical in
noncomputable def family (C : Family X) : Finset (Finset X) :=
  univ.filter (fun s => mask s ∈ C)

@[simp] theorem mem_family {C : Family X} {s : Finset X} : s ∈ family C ↔ mask s ∈ C := by
  classical
  simp [family]

@[simp] theorem family_compl (C : Family X) : family Cᶜ = (family C)ᶜ := by
  ext
  simp

theorem sh_mask {C : Family X} {s : Finset X} :
    (family C).Shatters s ↔ Sh C (mask s) := by
  constructor
  · intro h y
    obtain ⟨t, ht, he⟩ := h (show s ∩ supp y ⊆ s from inter_subset_left)
    refine ⟨mask t, mem_family.mp ht, ?_⟩
    intro i hi
    have hh := Finset.ext_iff.mp he i
    have hs := (mask_true _ _).mp hi
    apply Bool.eq_iff_iff.mpr
    simpa [hs] using hh
  · intro h t ht
    obtain ⟨x, hx, he⟩ := h (mask t)
    refine ⟨supp x, mem_family.mpr (by simpa using hx), ?_⟩
    ext i
    by_cases hi : i ∈ s
    · simp [hi, he i ((mask_true _ _).mpr hi)]
    · simp [hi, show i ∉ t from fun h' => hi (ht h')]

@[simp] theorem sh_supp {C : Family X} {s : Row X} :
    supp s ∈ (family C).shatterer ↔ Sh C s := by
  rw [mem_shatterer, sh_mask, mask_supp]

theorem Ample.card (C : Family X) (h : Ample C) :
    (family C).card = (family C).shatterer.card := by
  have hn : (family Cᶜ).shatterer.card ≤ (family C).shattererᶜ.card := by
    refine card_le_card_of_injOn (fun s => sᶜ) ?_ ?_
    · intro s hs
      apply mem_compl.mpr
      intro ht
      have ha := sh_mask.mp (mem_shatterer.mp ht)
      rcases h (mask sᶜ) with ⟨x, hx⟩ | ⟨x, hx⟩
      · obtain ⟨y, hy, he⟩ := sh_mask.mp (mem_shatterer.mp hs) x
        apply hy
        apply hx
        intro i hi
        exact (he i (by simpa [mask] using hi)).symm
      · exact hx.not_sh ha
    · intro s _ t _ he
      simpa using congrArg (fun u : Finset X => uᶜ) he
  have h₀ := (card_le_card_shatterer _).trans hn
  rw [family_compl, card_compl, card_compl] at h₀
  have h₁ := Finset.card_le_univ (family C).shatterer
  exact le_antisymm (card_le_card_shatterer _) (by omega)

/-- A separating map on all shattered masks is automatically onto. -/
theorem onto_of_separating {C : Family X} (f : Row X → Row X)
    (hf : ∀ s, Sh C s → f s ∈ C)
    (hi : ∀ s t, Sh C s → Sh C t → f s = f t → s = t)
    (z : Row X) (hz : z ∈ C) : ∃ s, Sh C s ∧ f s = z := by
  let g := fun s : Finset X => supp (f (mask s))
  have hm : Set.MapsTo g (family C).shatterer (family C) := by
    intro s hs
    apply mem_family.mpr
    simp only [g, mask_supp]
    exact hf _ (sh_mask.mp (mem_shatterer.mp hs))
  have hinj : Set.InjOn g (family C).shatterer := by
    intro s hs t ht he
    have hst := congrArg mask he
    simp only [g, mask_supp] at hst
    have hu := hi _ _ (sh_mask.mp (mem_shatterer.mp hs)) (sh_mask.mp (mem_shatterer.mp ht)) hst
    simpa using congrArg supp hu
  obtain ⟨s, hs, he⟩ := surjOn_of_injOn_of_card_le g hm hinj (card_le_card_shatterer (family C))
    (show supp z ∈ family C from mem_family.mpr (by simpa using hz))
  exact ⟨mask s, sh_mask.mp (mem_shatterer.mp hs), by simpa [g] using congrArg mask he⟩

end TruthMines.Results.AmpleObstruction
