/-
Adapted from Danil Pokulevskii, E160Upper/HashCover.lean (Apache-2.0).
Source revision and changes are documented in NOTICE.md.
-/
module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic

/-!
# Shared hitting lists and local centre isolation

The two elementary probability estimates of the thin-shell construction
are proved by counting finite tuples. Hash outputs separate a distinguished
centre only from its *local* competitors, never from all centres globally.
-/

@[expose] public section

namespace TruthMines.Results.ProgressionColors

open Finset Real

variable {ι α Z C : Type*}

/-- A common list escaping each of the prescribed small exceptional sets. -/
theorem exists_escapes [Fintype α] [Nonempty α]
    (S : Finset ι) (D : ι → Finset α) (ℓ : ℕ) (ρ : ℝ)
    (hD : ∀ i ∈ S, ((D i).card : ℝ) ≤ ρ * Fintype.card α)
    (hℓ : (S.card : ℝ) * ρ ^ ℓ < 1) :
    ∃ f : Fin ℓ → α, ∀ i ∈ S, ∃ j, f j ∉ D i := by
  classical
  let misses (i : ι) := Fintype.piFinset (fun _ : Fin ℓ => D i)
  by_contra! h
  have hc : (univ : Finset (Fin ℓ → α)) ⊆ S.biUnion misses := by
    intro f _
    obtain ⟨i, hi, hall⟩ := h f
    exact mem_biUnion.mpr ⟨i, hi, Fintype.mem_piFinset.mpr hall⟩
  have hcount := (card_le_card hc).trans card_biUnion_le
  simp only [card_univ, Fintype.card_fun, Fintype.card_fin, misses,
    Fintype.card_piFinset_const] at hcount
  have hp : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  refine lt_irrefl ((Fintype.card α : ℝ) ^ ℓ) ?_
  calc
    (Fintype.card α : ℝ) ^ ℓ ≤ ∑ i ∈ S, ((D i).card : ℝ) ^ ℓ := by exact_mod_cast hcount
    _ ≤ ∑ _i ∈ S, (ρ * Fintype.card α) ^ ℓ :=
      sum_le_sum (fun i hi => pow_le_pow_left₀ (by positivity) (hD i hi) ℓ)
    _ = S.card * ρ ^ ℓ * (Fintype.card α : ℝ) ^ ℓ := by
      rw [sum_const, nsmul_eq_mul, mul_pow, mul_assoc]
    _ < _ := by simpa using mul_lt_mul_of_pos_right hℓ (pow_pos hp ℓ)

/-- A list of length ℓ meeting every set of size at least 1/32 of the blocks.
The indexing finset can contain tests at every scale together. -/
theorem exists_hitting_list [Fintype α] [Nonempty α]
    (S : Finset ι) (A : ι → Finset α) (ℓ : ℕ)
    (hA : ∀ i ∈ S, Fintype.card α ≤ 32 * (A i).card)
    (hℓ : (S.card : ℝ) * exp (-(ℓ : ℝ) / 32) < 1) :
    ∃ f : Fin ℓ → α, ∀ i ∈ S, ∃ j, f j ∈ A i := by
  classical
  let D (i : ι) := univ \ A i
  have hD (i) (hi : i ∈ S) : ((D i).card : ℝ) ≤ exp (-1/32) * Fintype.card α := by
    have hc : 32 * (D i).card ≤ 31 * Fintype.card α := by
      rw [show (D i).card = Fintype.card α - (A i).card by
        simp [D, card_sdiff_of_subset (subset_univ (A i))]]
      have := hA i hi
      omega
    have hc' : 32 * ((D i).card : ℝ) ≤ 31 * Fintype.card α := by exact_mod_cast hc
    exact le_trans (show ((D i).card : ℝ) ≤ (-1/32+1) * Fintype.card α by linarith)
      (mul_le_mul_of_nonneg_right (add_one_le_exp _) (by positivity))
  have hl' : (S.card : ℝ) * exp (-1/32) ^ ℓ < 1 := by
    rw [← exp_nat_mul, show (ℓ : ℝ) * (-1/32) = -(ℓ : ℝ) / 32 by ring]
    exact hℓ
  simpa only [D, mem_sdiff, mem_univ, true_and, not_not] using
    exists_escapes S D ℓ (exp (-1/32)) hD hl'

/-- Among maps to an alphabet of size M the maps colliding on distinct
inputs have proportion at most 1/M. Record an extra symbol at the first
input: both the original function and that symbol can then be read back. -/
theorem hash_collision_count [Fintype C] [DecidableEq C]
    (M : ℕ) (x y : C) (hxy : x ≠ y) :
    ((univ : Finset (C → Fin M)).filter (fun f => f x = f y)).card * M ≤
      (M ^ Fintype.card C) := by
  classical
  let replace (p : (C → Fin M) × Fin M) (z : C) : Fin M :=
    if z = x then p.2 else p.1 z
  let bad := (univ : Finset (C → Fin M)).filter (fun f => f x = f y)
  have hh : (bad ×ˢ (univ : Finset (Fin M))).card ≤
      (univ : Finset (C → Fin M)).card := by
    refine card_le_card_of_injOn replace (fun _ _ => mem_univ _) ?_
    intro p hp q hq he
    have hp' : p.1 x = p.1 y := (mem_filter.mp (mem_product.mp hp).1).2
    have hq' : q.1 x = q.1 y := (mem_filter.mp (mem_product.mp hq).1).2
    have hze (z : C) (hz : z ≠ x) : p.1 z = q.1 z := by
      simpa only [replace, ite_eq_right hz] using congrFun he z
    apply Prod.ext
    · funext z
      by_cases hz : z = x
      · rw [hz, hp', hq', hze y hxy.symm]
      · exact hze z hz
    · simpa only [replace, ite_eq_left rfl] using congrFun he x
  simpa only [bad, card_product, card_univ, Fintype.card_fin, Fintype.card_fun] using hh

/-- F hash functions suffice for all vertices of S at fixed scale, family
and block. Only neighbours of the first vertex, not all centres, matter. -/
theorem exists_hashes [Fintype C]
    (S : Finset Z) (A : Z → Finset C) (near : Z → C) (B F : ℕ)
    (hB : 0 < B) (hA : ∀ z ∈ S, (A z).card ≤ B) (hF : S.card < 2 ^ F) :
    ∃ f : Fin F → C → Fin (2*B), ∀ z ∈ S, ∃ i, ∀ y ∈ A z,
      f i y = f i (near z) → y = near z := by
  classical
  let : NeZero (2 * B) := ⟨by omega⟩
  let bad (z : Z) (y : C) := (univ : Finset (C → Fin (2*B))).filter
    (fun f => f y = f (near z))
  let D (z : Z) := ((A z).erase (near z)).biUnion (bad z)
  have hD (z : Z) (hz : z ∈ S) :
      ((D z).card : ℝ) ≤ 1/2 * Fintype.card (C → Fin (2*B)) := by
    let W := (2*B) ^ Fintype.card C
    have hc (y) (hy : y ∈ (A z).erase (near z)) :
        (bad z y).card * (2*B) ≤ W :=
      hash_collision_count _ y (near z) (mem_erase.mp hy).1
    have hmul : (D z).card * (2*B) ≤ B * W := by
      calc
        (D z).card * (2*B) ≤ (∑ y ∈ (A z).erase (near z), (bad z y).card) * (2*B) :=
          Nat.mul_le_mul_right _ card_biUnion_le
        _ ≤ ((A z).erase (near z)).card * W := by
          rw [sum_mul]
          simpa only [sum_const, smul_eq_mul] using sum_le_sum hc
        _ ≤ B * W := Nat.mul_le_mul_right _ (card_erase_le.trans (hA z hz))
    have hh : 2 * (D z).card ≤ W := by
      apply le_of_mul_le_mul_left _ hB
      exact le_trans (le_of_eq (by ring)) hmul
    rw [Fintype.card_fun, Fintype.card_fin]
    have hr : 2 * ((D z).card : ℝ) ≤ (W : ℝ) := by exact_mod_cast hh
    change ((D z).card : ℝ) ≤ 1/2 * (W : ℝ)
    linarith
  have hl : (S.card : ℝ) * (1/2 : ℝ) ^ F < 1 := by
    rw [div_pow, one_pow, ← div_eq_mul_one_div, div_lt_one (by positivity)]
    exact_mod_cast hF
  obtain ⟨f, hf⟩ := exists_escapes S D F (1/2) hD hl
  refine ⟨f, fun z hz => ?_⟩
  obtain ⟨i, hi⟩ := hf z hz
  refine ⟨i, fun y hy he => ?_⟩
  by_contra hne
  exact hi (mem_biUnion.mpr ⟨y, mem_erase.mpr ⟨hne,hy⟩, mem_filter.mpr ⟨mem_univ _, he⟩⟩)

end TruthMines.Results.ProgressionColors
