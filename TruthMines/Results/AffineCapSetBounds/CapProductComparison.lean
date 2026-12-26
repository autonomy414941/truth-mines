module

public import TruthMines.Results.AffineCapSetBounds.CapSectionRecurrence

/-!
# Strict improvement over the product closure in every dimension from 21 on

We compare with arbitrary direct products of the entries through dimension 22
from the table ending in `NoncentralSubstitutionRecords`. There is no restriction
on repetitions or on the number of factors. For each of the six residue classes,
the proposed sizes satisfy the same positive second-order recurrence. This
reduces all product inequalities to a finite check on the initial terms.

Starting at dimension 23, each additional 22 dimensions guarantee another
factor of 257/250 over those products. The comparison is specific to the table.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.AffineCapSetBounds.Simultaneous

/-- Entries in order of dimension. The unit in dimension zero is for the empty product. -/
def benchmark (n : ℕ) : ℕ :=
  [1, 2, 4, 9, 20, 45, 112, 236, 512, 1104, 2432, 5744, 12928, 27200, 59904,
   129088, 294400, 664832, 1490944, 3137024, 6905856, 15051776, 34068736].getD n 0

/-- Sizes at dimensions `21 + r + 6 * k` for `r < 6`. Residue index 4 uses
the entire cap from the same construction whose section is used at index 3. -/
def term (r k : ℕ) : ℕ :=
  match r with
  | 0 => (sizes 32579584 15171584 k).2
  | 1 => (sizes 628736 294400 (k + 1)).2
  | 2 => (sizes 12160 5744 (k + 2)).2
  | 3 => (sizes 236 112 (k + 3)).2
  | 4 => (sizes 236 112 (k + 3)).1
  | _ => (sizes 1104 512 (k + 3)).2

lemma hasCap_term (r : Fin 6) (k : ℕ) : HasCap (21 + r.val + 6 * k) (term r.val k) := by
  fin_cases r
  · exact (triple_section.iterate k).slice
  · have e : 21 + 1 + 6 * k = 16 + 6 * (k + 1) := by omega
    change HasCap (21 + 1 + 6 * k) _
    rw [e]
    exact (double_section.iterate (k + 1)).slice
  · have e : 21 + 2 + 6 * k = 11 + 6 * (k + 2) := by omega
    change HasCap (21 + 2 + 6 * k) _
    rw [e]
    exact (single_section.iterate (k + 2)).slice
  · have e : 21 + 3 + 6 * k = 6 + 6 * (k + 3) := by omega
    change HasCap (21 + 3 + 6 * k) _
    rw [e]
    exact (calderbank_section.iterate (k + 3)).slice
  · have e : 21 + 4 + 6 * k = 6 + 6 * (k + 3) + 1 := by omega
    change HasCap (21 + 4 + 6 * k) _
    rw [e]
    exact (calderbank_section.iterate (k + 3)).whole
  · have e : 21 + 5 + 6 * k = 8 + 6 * (k + 3) := by omega
    change HasCap (21 + 5 + 6 * k) _
    rw [e]
    exact (holden_section.iterate (k + 3)).slice

lemma term_recurrence (r k : ℕ) :
    term r (k + 2) = 112 * term r (k + 1) + 384 * term r k := by
  have shift (j : ℕ) : k + 2 + j = k + j + 2 := by omega
  have shift' (j : ℕ) : k + 1 + j = k + j + 1 := by omega
  unfold term
  split
  · rw [sizes_recurrence]
  · rw [shift 1, shift' 1, sizes_recurrence]
  · rw [shift 2, shift' 2, sizes_recurrence]
  · rw [shift 3, shift' 3, sizes_recurrence]
  · rw [shift 3, shift' 3, sizes_recurrence]
  · rw [shift 3, shift' 3, sizes_recurrence]

def bound (n : ℕ) : ℕ :=
  if n < 21 then benchmark n else term ((n - 21) % 6) ((n - 21) / 6)

theorem hasCap_bound {n : ℕ} (hn : 21 ≤ n) : HasCap n (bound n) := by
  rw [bound, ite_eq_right (by omega)]
  have h := hasCap_term ⟨(n - 21) % 6, by omega⟩ ((n - 21) / 6)
  have e : 21 + (n - 21) % 6 + 6 * ((n - 21) / 6) = n := by omega
  exact Eq.mp (congrArg (fun d => HasCap d _) e) h

lemma bound_recurrence {n : ℕ} (hn : 21 ≤ n) :
    bound (n + 12) = 112 * bound (n + 6) + 384 * bound n := by
  simp only [bound, ite_eq_right (show ¬ n < 21 by omega), ite_eq_right (show ¬ n + 6 < 21 by omega),
    ite_eq_right (show ¬ n + 12 < 21 by omega)]
  rw [show (n + 12 - 21) % 6 = (n - 21) % 6 by omega,
      show (n + 6 - 21) % 6 = (n - 21) % 6 by omega,
      show (n + 12 - 21) / 6 = (n - 21) / 6 + 2 by omega,
      show (n + 6 - 21) / 6 = (n - 21) / 6 + 1 by omega, term_recurrence]

theorem first_bounds :
    (List.range 12).map (fun i => bound (21 + i)) =
      [15171584, 34250752, 76666880, 171950080, 361791488, 796459008,
       1770782720, 3949133824, 8841986048, 19830931456, 41725263872, 91855257600] := by
  decide +kernel

theorem cap_21 : HasCap 21 15171584 := triple_section.slice

theorem cap_22 : HasCap 22 34250752 := double_section.step.slice

/-- Two other starting sections give further improvements in dimensions 32 and 37. -/
theorem cap_32 : HasCap 32 91884617728 ∧ bound 32 < 91884617728 :=
  ⟨quadruple_section.step.slice, by decide +kernel⟩

theorem cap_37 : HasCap 37 4813098057728 ∧ bound 37 < 4813098057728 :=
  ⟨quintuple_section.step.slice, by decide +kernel⟩

/-- Test a proposed exponential lower bound on two consecutive periods, then
propagate it using the characteristic inequality. -/
private theorem grow {start p q : ℕ} (hstart : 21 ≤ start) (hq : 0 < q)
    (hstep : p ^ 12 ≤ 112 * q ^ 6 * p ^ 6 + 384 * q ^ 12)
    (check : ∀ i : Fin 12, p ^ (start + i.val) < q ^ (start + i.val) * bound (start + i.val))
    {n : ℕ} (hn : start ≤ n) : p ^ n < q ^ n * bound n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n < start + 12
    · have h := check ⟨n - start, by omega⟩
      simpa only [Nat.add_sub_of_le hn] using h
    obtain ⟨j, hj, rfl⟩ : ∃ j, start ≤ j ∧ n = j + 12 := ⟨n - 12, by omega, by omega⟩
    have h₀ := ih j (by omega) hj
    have h₆ := ih (j + 6) (by omega) (by omega)
    calc
      _ = p ^ 12 * p ^ j := by rw [pow_add, Nat.mul_comm]
      _ ≤ (112 * q ^ 6 * p ^ 6 + 384 * q ^ 12) * p ^ j :=
        Nat.mul_le_mul_right _ hstep
      _ = (112 * q ^ 6) * p ^ (j + 6) + (384 * q ^ 12) * p ^ j := by
        rw [Nat.add_mul, pow_add, Nat.mul_assoc (112 * _), Nat.mul_comm (p ^ 6)]
      _ < (112 * q ^ 6) * (q ^ (j + 6) * bound (j + 6)) +
          (384 * q ^ 12) * (q ^ j * bound j) :=
        Nat.add_lt_add (Nat.mul_lt_mul_of_pos_left h₆ (Nat.mul_pos (by decide) (Nat.pow_pos hq)))
          (Nat.mul_lt_mul_of_pos_left h₀ (Nat.mul_pos (by decide) (Nat.pow_pos hq)))
      _ = _ := by rw [bound_recurrence (show 21 ≤ j by omega)]; ring

/-- Two explicit growth estimates independent of the comparison tables. -/
theorem bound_growth {n : ℕ} (hn : 135 ≤ n) : 441 ^ n < 200 ^ n * bound n :=
  grow (by decide) (by decide) (by decide) (by decide +kernel) hn

theorem bound_growth_stronger {n : ℕ} (hn : 159 ≤ n) : 5513 ^ n < 2500 ^ n * bound n :=
  grow (by decide) (by decide) (by decide) (by decide +kernel) hn

theorem bound_before_threshold :
    200 ^ 134 * bound 134 < 441 ^ 134 ∧ 2500 ^ 158 * bound 158 < 5513 ^ 158 := by
  decide +kernel

/-- For a split into two positive dimensions, compare with the product of our
own sizes. The gain for a nontrivial split already holds at total dimension 21. -/
private def comparison (m n : ℕ) : Prop :=
  bound m * bound n ≤ bound (m + n) ∧
  (21 ≤ m + n → 257 * (bound m * bound n) < 250 * bound (m + n))

private theorem initial_comparison : ∀ i j : Fin 32, comparison (i.val + 1) (j.val + 1) := by
  unfold comparison
  decide +kernel

/-- Beyond the initial rectangle, both sides satisfy the same recurrence in
either variable. It is enough to extend in one variable and then transpose. -/
private theorem propagate {m : ℕ}
    (init : ∀ n : ℕ, 0 < n → n ≤ 32 → comparison m n) (n : ℕ) (hn : 0 < n) :
    comparison m n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n ≤ 32
    · exact init n hn h
    obtain ⟨j, hj, rfl⟩ : ∃ j, 21 ≤ j ∧ n = j + 12 := ⟨n - 12, by omega, by omega⟩
    have h₀ := (ih j (by omega) (by omega)).2 (by omega)
    have h₆ := (ih (j + 6) (by omega) (by omega)).2 (by omega)
    unfold comparison
    rw [← Nat.add_assoc, bound_recurrence hj, bound_recurrence (show 21 ≤ m + j by omega),
      Nat.add_assoc _ j 6, Nat.mul_add (bound m), Nat.mul_left_comm (bound m) 112,
      Nat.mul_left_comm (bound m) 384]
    omega

private theorem transpose {m n : ℕ} (h : comparison m n) : comparison n m := by
  unfold comparison at *
  rwa [Nat.mul_comm (bound n), Nat.add_comm n]

/-- Every nontrivial split of a dimension at least 21 loses a factor greater
than 257/250, even when *both* factors use the new construction. -/
theorem bound_supermultiplicative {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    bound m * bound n ≤ bound (m + n) ∧
    (21 ≤ m + n → 257 * (bound m * bound n) < 250 * bound (m + n)) := by
  apply propagate _ n hn
  intro j hj hj'
  apply transpose
  apply propagate _ m hm
  intro i hi hi'
  have h := initial_comparison ⟨j - 1, by omega⟩ ⟨i - 1, by omega⟩
  simpa only [Nat.sub_add_cancel hj, Nat.sub_add_cancel hi] using h

/-- A single old entry has a smaller gain at 21 and 22 than any genuine split. -/
private theorem append_comparison (i : Fin 22) (n : ℕ) :
    benchmark (i.val + 1) * bound n ≤ bound (i.val + 1 + n) ∧
    (21 ≤ i.val + 1 + n → benchmark (i.val + 1) * bound n < bound (i.val + 1 + n)) ∧
    (23 ≤ i.val + 1 + n →
      257 * (benchmark (i.val + 1) * bound n) < 250 * bound (i.val + 1 + n)) := by
  have single : ∀ j : Fin 22, benchmark (j.val + 1) ≤ bound (j.val + 1) ∧
      (21 ≤ j.val + 1 → benchmark (j.val + 1) < bound (j.val + 1)) := by decide +kernel
  cases n with
  | zero =>
    rw [show bound 0 = 1 by rfl, Nat.mul_one, Nat.add_zero]
    exact ⟨(single i).1, (single i).2, by omega⟩
  | succ n =>
    have h := Nat.mul_le_mul_right (bound (n + 1)) (single i).1
    have cmp := bound_supermultiplicative (m := i.val + 1) (n := n + 1) (by omega) (by omega)
    refine ⟨h.trans cmp.1, ?_, fun hn =>
      lt_of_le_of_lt (Nat.mul_le_mul_left 257 h) (cmp.2 (by omega))⟩
    intro hn
    have := cmp.2 hn
    omega

/-- The direct product of any list of entries from a dimension table. -/
def tableProduct (t : Fin 22 → ℕ) (dims : List (Fin 22)) : ℕ := (dims.map t).prod

def productSize (dims : List (Fin 22)) : ℕ :=
  tableProduct (fun i => benchmark (i.val + 1)) dims

def productDim (dims : List (Fin 22)) : ℕ :=
  (dims.map fun i => i.val + 1).sum

theorem product_comparison (dims : List (Fin 22)) :
    productSize dims ≤ bound (productDim dims) ∧
    (21 ≤ productDim dims → productSize dims < bound (productDim dims)) := by
  induction dims with
  | nil => exact ⟨by decide, by decide⟩
  | cons i dims ih =>
    change benchmark (i.val + 1) * productSize dims ≤ bound (i.val + 1 + productDim dims) ∧
      (21 ≤ i.val + 1 + productDim dims →
        benchmark (i.val + 1) * productSize dims < bound (i.val + 1 + productDim dims))
    have h := Nat.mul_le_mul_left (benchmark (i.val + 1)) ih.1
    have cmp := append_comparison i (productDim dims)
    exact ⟨h.trans cmp.1, fun hn => lt_of_le_of_lt h (cmp.2.1 hn)⟩

private lemma gap_step {x y z c k : ℕ}
    (h : 257 ^ k * x < 250 ^ k * y) (cmp : 257 * (c * y) < 250 * z) :
    257 ^ (k + 1) * (c * x) < 250 ^ (k + 1) * z := by
  calc
    _ = (257 * c) * (257 ^ k * x) := by rw [pow_succ]; ac_rfl
    _ ≤ (257 * c) * (250 ^ k * y) := Nat.mul_le_mul_left _ h.le
    _ = 250 ^ k * (257 * (c * y)) := by ac_rfl
    _ < 250 ^ k * (250 * z) := Nat.mul_lt_mul_of_pos_left cmp (Nat.pow_pos (by decide))
    _ = _ := by rw [pow_succ, Nat.mul_assoc]

/-- Remove one factor at a time. Each costs at most 22 dimensions, so there
are at least `k + 1` steps with a multiplicative gain when `23 + 22*k ≤ n`. -/
theorem product_gap (dims : List (Fin 22)) (k : ℕ) (hn : 23 + 22 * k ≤ productDim dims) :
    257 ^ (k + 1) * productSize dims < 250 ^ (k + 1) * bound (productDim dims) := by
  induction k generalizing dims with
  | zero =>
    cases dims with
    | nil => simp [productDim] at hn
    | cons i dims =>
      change 23 + 22 * 0 ≤ i.val + 1 + productDim dims at hn
      have h := Nat.mul_le_mul_left 257
        (Nat.mul_le_mul_left (benchmark (i.val + 1)) (product_comparison dims).1)
      exact lt_of_le_of_lt h ((append_comparison i (productDim dims)).2.2 (by omega))
  | succ k ih =>
    cases dims with
    | nil => simp [productDim] at hn
    | cons i dims =>
      change 23 + 22 * (k + 1) ≤ i.val + 1 + productDim dims at hn
      have h := ih dims (by omega)
      have cmp := (append_comparison i (productDim dims)).2.2 (by omega)
      change 257 ^ (k + 1 + 1) * (benchmark (i.val + 1) * productSize dims) <
        250 ^ (k + 1 + 1) * bound (i.val + 1 + productDim dims)
      exact gap_step h cmp

/-- In every dimension from 21 onward a single cap strictly beats *all*
products from the benchmark table in that dimension. The index `i : Fin 22`
represents dimension `i.val + 1`. -/
theorem beats_product_closure {n : ℕ} (hn : 21 ≤ n) :
    ∃ S : Finset (TernarySpace n), IsCapSet S ∧ S.card = bound n ∧
      ∀ dims : List (Fin 22), productDim dims = n →
        productSize dims < S.card ∧
        ∀ k : ℕ, 23 + 22 * k ≤ n → 257 ^ (k + 1) * productSize dims < 250 ^ (k + 1) * S.card := by
  obtain ⟨S, hS, hcard⟩ := hasCap_bound hn
  refine ⟨S, hS, hcard, fun dims hdim => ?_⟩
  rw [hcard, ← hdim]
  exact ⟨(product_comparison dims).2 (hdim.symm ▸ hn), product_gap dims⟩

end TruthMines.Results.AffineCapSetBounds.Simultaneous
