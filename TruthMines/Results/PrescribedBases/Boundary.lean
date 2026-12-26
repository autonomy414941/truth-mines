module

public import TruthMines.Results.PrescribedBases.Grid

/-! # Discarding incomplete buckets and a margin at each boundary -/

@[expose] public section

open Finset TruthMines.Results.FixedOrderBases TruthMines.Results.CyclicTripleBasis
open scoped Classical

namespace TruthMines.Results.PrescribedBases

variable {q b w C : ℕ} [NeZero q]

def Interior (P : ZMod q → Prop) (b w j : ℕ) :=
  ∃ r : ZMod q, FullBucket P b r ∧ r.val * b + w ≤ j ∧ j + w < r.val * b + b

omit [NeZero q] in
private lemma boundary_budget {m : ℕ} (hb : 8 * C * w ≤ b)
    (hq : 4 * C * b ≤ q) (hm : 4 * C * b * m ≤ q) (hbq : b ≤ q) :
    C * ((m + 1) * b + ((q / b + 1) * w + (q / b + 1) * w)) ≤ q := by
  have ha : (q / b + 1) * b ≤ 2 * q := by
    rw [add_mul, one_mul]
    have := Nat.div_mul_le_self q b
    omega
  have hd := (Nat.mul_le_mul_left (q / b + 1) hb).trans ha
  have he : 4 * (C * ((m + 1) * b + ((q / b + 1) * w + (q / b + 1) * w))) ≤ 4 * q := by
    calc
      _ = 4 * C * b * m + 4 * C * b + (q / b + 1) * (8 * C * w) := by ring
      _ ≤ q + q + 2 * q := Nat.add_le_add (Nat.add_le_add hm hq) hd
      _ = _ := by ring
  omega

theorem interior_cells (P : ZMod q → Prop) (hb₀ : 0 < b) (hb : 8 * C * w ≤ b)
    (hq : 4 * C * b ≤ q) (hbq : b ≤ q)
    (hm : 4 * C * b * (univ.filter fun s => ¬P s).card ≤ q) :
    ∃ H : Finset ℕ, C * H.card ≤ q ∧ ∀ j < q, j ∉ H → Interior P b w j := by
  let F := univ.filter fun s => ¬P s
  let f (z : Option F × Fin b) :=
    (z.1.elim (q / b) fun a => a.val.val / b) * b + z.2.val
  let U := Fin (q / b + 1) × Fin w
  let g (z : U) := z.1.val * b + z.2.val
  let d (z : U) := z.1.val * b + b - (z.2.val + 1)
  let H := outputs f ∪ (outputs g ∪ outputs d)
  refine ⟨H, ?_, ?_⟩
  · apply le_trans _ (boundary_budget hb hq hm hbq)
    apply Nat.mul_le_mul_left
    apply (card_union_le _ _).trans
    apply Nat.add_le_add
    · simpa only [Fintype.card_prod, Fintype.card_option, Fintype.card_fin,
        Fintype.card_coe] using card_outputs_le f
    · apply (card_union_le _ _).trans
      simpa only [U, Fintype.card_prod, Fintype.card_fin] using
        Nat.add_le_add (card_outputs_le g) (card_outputs_le d)
  intro j hj h
  have h₁ (x) : f x ≠ j := fun he => h (mem_union_left _ (mem_outputs.mpr ⟨x, he⟩))
  have h₂ (x) : g x ≠ j := fun he =>
    h (mem_union_right _ (mem_union_left _ (mem_outputs.mpr ⟨x, he⟩)))
  have h₃ (x) : d x ≠ j := fun he =>
    h (mem_union_right _ (mem_union_right _ (mem_outputs.mpr ⟨x, he⟩)))
  let r : ZMod q := ↑(j / b)
  have he : r.val = j / b := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt ((Nat.div_le_self _ _).trans_lt hj)]
  let i : Fin b := ⟨j % b, Nat.mod_lt _ hb₀⟩
  let u : Fin (q / b + 1) := ⟨j / b, Nat.lt_succ_of_le (Nat.div_le_div_right hj.le)⟩
  have hde : j / b * b + i.val = j := Nat.div_add_mod' _ _
  have hx : j / b * b + b ≤ q := by
    by_contra! hlt
    have hh : q / b < j / b + 1 := (Nat.div_lt_iff_lt_mul hb₀).mpr (by rwa [Nat.succ_mul])
    have ht : q / b = j / b := le_antisymm (by omega) (Nat.div_le_div_right hj.le)
    exact h₁ (none,i) (by simp only [f, Option.elim, ht, hde])
  refine ⟨r, ⟨by rwa [he], ?_⟩, ?_, ?_⟩
  · intro l
    by_contra hn
    let x : F := ⟨base b r + l.val, mem_filter.mpr ⟨mem_univ _, hn⟩⟩
    have hv : x.val.val = j / b * b + l.val := by
      rw [← he]
      exact cell_val (P := fun _ => True) ⟨by rwa [he], fun _ => trivial⟩ l
    apply h₁ (some x,i)
    simp only [f, Option.elim, hv]
    rw [Nat.mul_comm (j / b), Nat.mul_add_div hb₀, Nat.div_eq_of_lt l.isLt, add_zero, hde]
  · rw [he]
    by_contra! h'
    exact h₂ (u,⟨i.val, by omega⟩) hde
  · rw [he]
    by_contra! h'
    have hi := i.isLt
    exact h₃ (u,⟨b - (i.val + 1), by omega⟩) (by simp only [d, u]; omega)

end TruthMines.Results.PrescribedBases
