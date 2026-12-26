module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Labels on incidences

There are p² points and p² blocks. Each point has p incidences with blocks.
Label each incidence independently with a member of R. If a set of points
fails to see all labels in any one block, there is a choice of one avoided
label per block. We count maps avoiding these labels on the set.
-/

@[expose] public section

namespace TruthMines.Results.ExtremalCover

open Finset

def factor (m : ℕ) := 2 * m * (m - 1) + 1

private theorem growth (k n : ℕ) : (n + 1) * k ^ n ≤ (k + 1) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ = (n + 1) * k ^ n * k + k ^ (n + 1) := by
        rw [Nat.add_mul, Nat.one_mul, pow_succ k, Nat.mul_assoc]
      _ ≤ (k + 1) ^ (n + 1) * k + (k + 1) ^ (n + 1) :=
        Nat.add_le_add (Nat.mul_le_mul_right _ ih) (Nat.pow_le_pow_left (Nat.le_succ _) _)
      _ = _ := by rw [← Nat.mul_succ, ← pow_succ]

private theorem saving {m : ℕ} (hm : 0 < m) :
    2 * m * (m - 1) ^ factor m < m ^ factor m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  cases k with
  | zero => decide
  | succ k =>
    let t := 2 * (k + 2) * (k + 1)
    change 2 * (k + 2) * (k + 1) ^ (t + 1) < (k + 2) ^ (t + 1)
    rw [pow_succ', ← Nat.mul_assoc]
    exact (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self t)
      (Nat.pow_pos (Nat.succ_pos k))).trans_le (growth (k+1) t)

variable {P A R : Type} [Fintype P] [Fintype A] [Fintype R]
  [DecidableEq P] [DecidableEq A] [DecidableEq R]

private def avoid (line : P × A → P) (b : Finset P × (P → R)) :
    Finset (P × A → R) :=
  Fintype.piFinset fun i =>
    if i.1 ∈ b.1 then univ.erase (b.2 (line i)) else univ

private theorem card_avoid (line : P × A → P) (b : Finset P × (P → R)) :
    (avoid line b).card =
      (Fintype.card R - 1) ^ (b.1.card * Fintype.card A) *
        Fintype.card R ^ ((Fintype.card P - b.1.card) * Fintype.card A) := by
  unfold avoid
  rw [Fintype.card_piFinset, ← univ_product_univ, prod_product,
    ← prod_filter_mul_prod_filter_not univ (fun x => x ∈ b.1)]
  have he : univ.filter (fun x => x ∉ b.1) = b.1ᶜ := by ext; simp
  rw [prod_eq_pow_card (b := (Fintype.card R - 1) ^ Fintype.card A)
        (fun x hx => by simp [(mem_filter.mp hx).2]),
      prod_eq_pow_card (b := Fintype.card R ^ Fintype.card A)
        (fun x hx => by simp [(mem_filter.mp hx).2]),
      he, card_compl, filter_mem_eq_inter, univ_inter, ← pow_mul, ← pow_mul,
      Nat.mul_comm (Fintype.card A), Nat.mul_comm (Fintype.card A)]

private theorem count_lt {m n p : ℕ} (hm : 0 < m) (hn : 0 < n) (h : n = p * p)
    (hp : factor m ≤ p) :
    (2 ^ n * m ^ n) * ((m - 1) ^ (factor m * p * p) *
      m ^ ((n - factor m * p) * p)) < m ^ (n * p) := by
  have hle : factor m * p ≤ n := h ▸ Nat.mul_le_mul_right p hp
  have hh : factor m * n + (n - factor m * p) * p = n * p := by
    rw [show factor m * n = factor m * p * p by rw [Nat.mul_assoc, ← h],
      ← Nat.add_mul, Nat.add_sub_of_le hle]
  rw [← mul_pow, Nat.mul_assoc (factor m) p, ← h, pow_mul _ (factor m),
    ← Nat.mul_assoc, ← mul_pow]
  exact (Nat.mul_lt_mul_of_pos_right
    (Nat.pow_lt_pow_left (saving hm) hn.ne')
    (Nat.pow_pos hm)).trans_eq (by rw [← pow_mul, ← pow_add, hh])

/-- Every set of at least `factor |R| * p` points sees all labels together
in one block. The map from incidences to blocks is arbitrary. -/
theorem exists_labels [Nonempty R] (line : P × A → P)
    (h : Fintype.card P = Fintype.card A * Fintype.card A)
    (hp : factor (Fintype.card R) ≤ Fintype.card A) :
    ∃ f : P × A → R, ∀ s : Finset P, factor (Fintype.card R) * Fintype.card A ≤ s.card →
      ∃ l, ∀ r, ∃ x ∈ s, ∃ a, line (x,a) = l ∧ f (x,a) = r := by
  let m := Fintype.card R
  let n := Fintype.card P
  let p := Fintype.card A
  have hp' : 0 < p := (Nat.succ_pos _).trans_le hp
  have hn : 0 < n := (Nat.mul_pos hp' hp').trans_eq h.symm
  let B := univ.filter fun b : Finset P × (P → R) => b.1.card = factor m * p
  let bad := B.biUnion (avoid line)
  have size : bad.card < (univ : Finset (P × A → R)).card := by
    have hc : B.card ≤ 2 ^ n * m ^ n := by
      apply (card_filter_le _ _).trans
      rw [card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_finset]
    rw [card_univ, Fintype.card_fun, Fintype.card_prod]
    apply card_biUnion_le.trans_lt
    rw [sum_const_nat (m := (m-1) ^ (factor m * p * p) * m ^ ((n-factor m * p) * p))
      (fun b hb => by rw [card_avoid, (mem_filter.mp hb).2])]
    exact (Nat.mul_le_mul_right _ hc).trans_lt (count_lt Fintype.card_pos hn h hp)
  obtain ⟨f, -, hf⟩ := exists_mem_notMem_of_card_lt_card size
  refine ⟨f, fun s hs => ?_⟩
  obtain ⟨t, hts, ht⟩ := exists_subset_card_eq hs
  by_contra! hmiss
  choose b hb using hmiss
  apply hf
  refine mem_biUnion.mpr ⟨(t,b), mem_filter.mpr ⟨mem_univ _, ht⟩, ?_⟩
  apply Fintype.mem_piFinset.mpr
  rintro ⟨x,a⟩
  by_cases hx : x ∈ t
  · simpa [hx] using hb (line (x,a)) x (hts hx) a rfl
  · simp [hx]

end TruthMines.Results.ExtremalCover
