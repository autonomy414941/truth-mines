module

public import TruthMines.Results.ExponentialSubspace.Moments
import Mathlib.Analysis.SpecificLimits.Normed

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

/-- A positive sequence with a polynomial upper bound has an arbitrarily small
relative growth step. -/
lemma small_step (r : ℕ → ℕ) (k u v : ℕ) (hu : u < v)
    (h0 : 0 < r 0) (h : ∀ n, r n ≤ (n+1)^k) :
    ∃ n, u * r (n+1) < v * r n := by
  by_cases hz : u = 0
  · exact ⟨0, by simpa [hz] using Nat.mul_pos (Nat.zero_lt_of_lt hu) h0⟩
  have hp : (0 : ℝ) < u := by exact_mod_cast Nat.pos_of_ne_zero hz
  let a := (v : ℝ) / u
  have ha : 1 < a := (one_lt_div hp).mpr (by exact_mod_cast hu)
  have he := (tendsto_pow_const_div_const_pow_of_one_lt k ha).eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 / a from by positivity))
  obtain ⟨n, hn⟩ := ((tendsto_add_atTop_nat 1).eventually he).exists
  change ((↑(n+1) : ℝ) ^ k / a^(n+1)) < 1 / a at hn
  rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul, pow_succ] at hn
  have hn' := lt_of_mul_lt_mul_right hn (by positivity : 0 ≤ a)
  by_contra! h'
  suffices hh : ∀ m : ℕ, a^m ≤ (r m : ℝ) from
    hn'.not_ge ((hh n).trans (by exact_mod_cast h n))
  intro m
  induction m with
  | zero => rw [pow_zero]; exact_mod_cast h0
  | succ m ih =>
    rw [pow_succ', show a = (v : ℝ) / u from rfl, div_mul_eq_mul_div, div_le_iff₀ hp, mul_comm _ (u : ℝ)]
    exact (mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg v)).trans (by exact_mod_cast h' m)

lemma exists_grid (s : Finset ℂ) {u v : ℕ} (h : u < v) :
    ∃ D, u * finrank ℚ (space (grid s (D+1))) < v * finrank ℚ (space (grid s D)) :=
  small_step (fun n => finrank ℚ (space (grid s n))) s.card u v h
    (space_rank_pos (zero_mem_grid s 0))
    (fun n => (space_rank_le _).trans (grid_card_le s n))

end TruthMines.ExponentialSubspace
