module

public import TruthMines.Results.MahlerPeriods.Isolated
public import TruthMines.Results.MahlerPeriods.SparseSeries
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Finsupp.Basic

/-!
# Disjoint sets of digits identify the monomial

Give each occurrence of a variable a separate label. On distributing
a product of finite sums, each term consists of one exponent for
each such label. At an isolated exponent the matching of labels must
respect the variable, because only one set can contain a given index.
-/

@[expose] public section
noncomputable section

namespace TruthMines.MahlerPeriods.Gaps

open Finset
open scoped Classical

variable {I : Type} [Fintype I] {A : I → Set ℕ} {m l : I →₀ ℕ} {q b H N D : ℕ}

abbrev Occ (m : I →₀ ℕ) := Σ i, Fin (m i)

def choices (A : I → Set ℕ) (H : ℕ) (m : I →₀ ℕ) : Finset (Occ m → ℕ) :=
  Fintype.piFinset fun j => positions (A j.1) H

theorem mem_choices {f : Occ m → ℕ} :
    f ∈ choices A H m ↔ ∀ j, f j < H ∧ f j ∈ A j.1 := by
  simp only [choices, Fintype.mem_piFinset, mem_positions]

theorem expand (A : I → Set ℕ) (q b H : ℕ) (m : I →₀ ℕ) :
    (m.prod fun i n => partialSum q b (A i) H ^ n) =
      ∑ f ∈ choices A H m, (b : ℂ)⁻¹ ^ exponent q f := by
  have he : (m.prod fun i n => partialSum q b (A i) H ^ n) =
      ∏ j : Occ m, partialSum q b (A j.1) H := by
    rw [Finsupp.prod_fintype _ _ (by simp), Fintype.prod_sigma]
    simp
  rw [he]
  simp only [partialSum, prod_univ_sum, prod_pow_eq_pow_sum, choices, exponent]

private theorem label_count (m : I →₀ ℕ) (i : I) :
    (∑ j : Occ m, if j.1 = i then 1 else 0 : ℕ) = m i := by
  rw [Fintype.sum_sigma, sum_eq_single_of_mem i (mem_univ i)]
  · simp
  · intro j _ hj
    simp [hj]

private theorem identify (ha : Pairwise fun i j => Disjoint (A i) (A j))
    {n : Occ m → ℕ} (hn : ∀ j, n j ∈ A j.1)
    {f : Occ l → ℕ} (hf : ∀ j, f j ∈ A j.1)
    (e : Occ m ≃ Occ l) (he : ∀ j, f (e j) = n j) : l = m := by
  have h (j : Occ m) : (e j).1 = j.1 := by
    by_contra hij
    exact Set.disjoint_left.mp (ha hij) (hf (e j)) ((he j).symm ▸ hn j)
  ext i
  rw [← label_count l i, ← label_count m i,
    ← e.sum_comp (fun j => if j.1 = i then (1 : ℕ) else 0)]
  simp only [h]

theorem isolate_label (hq : 1 < q) (ha : Pairwise fun i j => Disjoint (A i) (A j))
    (hc : Fintype.card (Occ m) < D) (hl : Fintype.card (Occ l) ≤ Fintype.card (Occ m))
    {n : Occ m → ℕ} (hn : ∀ j, n j ∈ A j.1) (hs : Spaced N D n)
    {f : Occ l → ℕ} (hf : f ∈ choices A H l)
    (h₁ : exponent q f < exponent q n + q ^ N)
    (h₂ : exponent q n < exponent q f + q ^ N) :
    exponent q f = exponent q n ∧ l = m := by
  obtain ⟨he, e, h⟩ := isolate hq hc hl hs f h₁ h₂
  exact ⟨he, identify ha hn (fun j => (mem_choices.mp hf j).2) e h⟩

end TruthMines.MahlerPeriods.Gaps
