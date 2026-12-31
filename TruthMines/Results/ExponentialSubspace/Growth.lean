module

public import TruthMines.Results.ExponentialSubspace.Moments
import TruthMines.Core.Analysis.PolynomialGrowth

/-! # Enlarging the frequency set with arbitrarily small relative dimension cost -/

@[expose] public section
noncomputable section

namespace TruthMines.ExponentialSubspace

open Filter Module Finset

/-- Sums with multiplicity at most D per generator. Distinct presentations
are allowed to give the same frequency. -/
def grid (s : Finset ℂ) (D : ℕ) : Finset ℂ :=
  univ.image fun k : s → Fin (D+1) => ∑ z, (k z).val • z.val

lemma zero_mem_grid (s : Finset ℂ) (D : ℕ) : (0 : ℂ) ∈ grid s D :=
  mem_image.mpr ⟨fun _ => 0, mem_univ _, by simp⟩

lemma grid_card_le (s : Finset ℂ) (D : ℕ) : (grid s D).card ≤ (D+1)^s.card := by
  refine card_image_le.trans ?_
  simp

lemma grid_add (s : Finset ℂ) (D : ℕ) (a : ℂ) (ha : a ∈ s) (x : ℂ) (hx : x ∈ grid s D) :
    a + x ∈ grid s (D+1) := by
  classical
  obtain ⟨k, _, rfl⟩ := mem_image.mp hx
  let i : s := ⟨a,ha⟩
  let k' (z : s) : Fin (D+1+1) := ⟨(if z = i then 1 else 0) + (k z).val, by
    have := (k z).isLt
    split <;> omega⟩
  exact mem_image.mpr ⟨k', mem_univ _, by
    simp [k', add_smul, sum_add_distrib, ite_smul, i]⟩

lemma exists_grid (s : Finset ℂ) {u v : ℕ} (h : u < v) :
    ∃ D, u * finrank ℚ (space (grid s (D+1))) < v * finrank ℚ (space (grid s D)) := by
  let a := fun n => finrank ℚ (space (grid s n))
  have ha (n : ℕ) : 0 < a n := space_rank_pos (zero_mem_grid s n)
  have hb (n : ℕ) : a n ≤ (n + 1)^s.card :=
    (space_rank_le _).trans (grid_card_le s n)
  have huv : (u : ℝ) < v := by exact_mod_cast h
  obtain ⟨D,hD⟩ := TruthMines.Core.Analysis.exists_slow_step
    (g := fun n => (a n : ℝ)) (fun n => by exact_mod_cast ha n)
    (d := s.card) (fun n => by exact_mod_cast hb n)
    (C := (v : ℝ)) (δ := (v : ℝ) - u) (by positivity) (sub_pos.mpr huv) 1
  have he : (u : ℝ) * a (D+1) < (v : ℝ) * a D := by nlinarith only [hD]
  exact ⟨D, by exact_mod_cast he⟩

end TruthMines.ExponentialSubspace
