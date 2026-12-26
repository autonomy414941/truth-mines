module

public import TruthMines.Results.MahlerPeriods.SparseMonomials
import TruthMines.Results.MahlerPeriods.SeparatedSum
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Lattice.Fold

/-!
# An eventual lower bound for integer polynomials

Choose a monomial of maximal degree, put its occurrences far apart,
and scale by the corresponding power of b. The same scale works for
every sufficiently long truncation of every variable.
-/

public section
noncomputable section

namespace TruthMines.MahlerPeriods.Gaps

open Finset Filter

variable {I : Type} [Fintype I] {A : I → Set ℕ} {q b : ℕ}

theorem eventual_bound (hq : 1 < q) (hb : 1 < b)
    (hi : ∀ i, (A i).Infinite) (ha : Pairwise fun i j => Disjoint (A i) (A j))
    {t : Finset (I →₀ ℕ)} (ht : t.Nonempty) (c : (I →₀ ℕ) → ℤ)
    (hc : ∀ m ∈ t, c m ≠ 0) :
    ∃ S : ℕ, ∀ᶠ H : ℕ in atTop, 1 / 2 ≤ ‖(b : ℂ) ^ S *
      (∑ l ∈ t, (c l : ℂ) * (l.prod fun i n => partialSum q b (A i) H ^ n))‖ := by
  classical
  let B (l : I →₀ ℕ) := bound (Fintype.card (Occ l))
  let N := 4 * (∑ l ∈ t, (c l).natAbs * B l)
  have hr : N < b ^ (q ^ N) := (Nat.lt_pow_self hq).trans (Nat.lt_pow_self hb)
  have hp : 0 < q ^ N := Nat.pow_pos (by omega)
  obtain ⟨m, hm, hmax⟩ := t.exists_max_image (fun l => Fintype.card (Occ l)) ht
  let D := Fintype.card (Occ m) + 1
  obtain ⟨n, hn, hs⟩ := exists_spaced (fun j : Occ m => A j.1) (fun j => hi j.1) N D
  let S := exponent q n
  refine ⟨S, ?_⟩
  filter_upwards [eventually_gt_atTop (univ.sup n)] with H hH
  let d (l : I →₀ ℕ) := multiplicity q (choices A H l) S
  have hd : d m ≠ 0 := by
    refine card_ne_zero.mpr ⟨n, mem_filter.mpr ⟨mem_choices.mpr ?_, rfl⟩⟩
    exact fun j => ⟨(le_sup (mem_univ j)).trans_lt hH, hn j⟩
  have hmatch (l) (hl : l ∈ t) (f : Occ l → ℕ) (hf : f ∈ choices A H l)
      (h₁ : exponent q f < S + q ^ N) (h₂ : S < exponent q f + q ^ N) :
      exponent q f = S ∧ l = m :=
    isolate_label hq ha (Nat.lt_succ_self _) (hmax l hl) hn hs hf h₁ h₂
  have hz : ∀ l ∈ t, l ≠ m → d l = 0 := by
    intro l hl hne
    refine card_eq_zero.mpr (eq_empty_of_forall_notMem ?_)
    intro f hf
    obtain ⟨hf, he⟩ := mem_filter.mp hf
    exact hne (hmatch l hl f hf (by omega) (by omega)).2
  rw [mul_sum]
  simp_rw [mul_left_comm ((b : ℂ) ^ S) (Int.cast _)]
  apply separated_sum hb hm (hc m hm) hd (multiplicity_le hq _ _) hz hr
  intro l hl
  rw [expand]
  apply scale_block hb hq hp
  intro f hf
  by_cases h₁ : exponent q f < S + q ^ N
  · by_cases h₂ : S < exponent q f + q ^ N
    · exact Or.inr (Or.inl (hmatch l hl f hf h₁ h₂).1)
    · exact Or.inl (le_of_not_gt h₂)
  · exact Or.inr (Or.inr (le_of_not_gt h₁))

end TruthMines.MahlerPeriods.Gaps
