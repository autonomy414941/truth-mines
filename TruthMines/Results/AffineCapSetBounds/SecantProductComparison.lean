module

public import TruthMines.Results.AffineCapSetBounds.CapProductComparison

/-!
# Comparison with the larger secant-extension candidates

We take the numerical sizes of the secant-extension and ovoid constructions
as a second benchmark. The proof needs only the numbers, so it is independent
of their geometric verification. We improve on every direct product of these
entries in dimensions 23, 24, 26, 27, 29 and many more. The exact starting
point for uninterrupted improvement by `bound` is dimension 135.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.AffineCapSetBounds.Simultaneous

/-- Replace the entries at dimension 12 and dimensions 14 through 22 by the
larger numerical targets from secant extensions and ovoids. -/
def secantTable (i : Fin 22) : ℕ :=
  [2, 4, 9, 20, 45, 112, 236, 512, 1104, 2432, 5744, 13048, 27200, 60704, 129792,
    296192, 671552, 1520272, 3261440, 7073216, 15698944, 35840000][i.val]'(by simp)

/-- Entry `i` at step `n` stores the product bound at dimension `n-i`, with
zero padding below dimension zero. Only the last 22 entries are needed. -/
def window (t : Fin 22 → ℕ) : ℕ → ℕ → ℕ
  | 0, i => if i = 0 then 1 else 0
  | n + 1, 0 => ((List.finRange 22).map fun i => t i * window t n i.val).foldr max 0
  | n + 1, i + 1 => window t n i

private lemma shift (t : Fin 22 → ℕ) (n i : ℕ) : window t (n + i) i = window t n 0 := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Nat.add_succ, window, ih]

private lemma le_fold_max {x : ℕ} {l : List ℕ} (h : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at h
  | cons y l ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact (ih h).trans (Nat.le_max_right _ _)

theorem product_le_window (t : Fin 22 → ℕ) (dims : List (Fin 22)) :
    tableProduct t dims ≤ window t (productDim dims) 0 := by
  induction dims with
  | nil => exact Nat.le_refl 1
  | cons i dims ih =>
    change t i * tableProduct t dims ≤ window t (i.val + 1 + productDim dims) 0
    rw [show i.val + 1 + productDim dims = productDim dims + i.val + 1 by omega, window]
    apply (Nat.mul_le_mul_left (t i) ih).trans
    apply le_fold_max
    exact List.mem_map.mpr ⟨i, List.mem_finRange i, by rw [shift]⟩

private lemma fold_max_mem {l : List ℕ} (h : 0 < l.foldr max 0) : l.foldr max 0 ∈ l := by
  induction l with
  | nil => simp at h
  | cons x l ih =>
    rw [List.foldr_cons] at h ⊢
    rcases le_total (l.foldr max 0) x with hle | hle
    · rw [max_eq_left hle]
      exact List.mem_cons_self
    · rw [max_eq_right hle] at h ⊢
      exact List.mem_cons_of_mem _ (ih h)

/-- Every positive entry in the window is attained. Keeping the offset `i` in
the statement handles the zero padding without truncated subtraction. -/
private lemma attained (t : Fin 22 → ℕ) (n i : ℕ) (h : 0 < window t n i) :
    ∃ dims : List (Fin 22), productDim dims + i = n ∧ tableProduct t dims = window t n i := by
  induction n generalizing i with
  | zero =>
    cases i with
    | zero => exact ⟨[], rfl, rfl⟩
    | succ i => simp [window] at h
  | succ n ih =>
    cases i with
    | succ i =>
      rw [window] at h ⊢
      obtain ⟨ds, hd, he⟩ := ih i h
      exact ⟨ds, by omega, he⟩
    | zero =>
      rw [window] at h ⊢
      obtain ⟨j, _, hj⟩ := List.mem_map.mp (fold_max_mem h)
      rw [← hj] at h ⊢
      obtain ⟨ds, hd, he⟩ := ih j.val (Nat.pos_of_mul_pos_left h)
      refine ⟨j :: ds, ?_, ?_⟩
      · change j.val + 1 + productDim ds + 0 = n + 1
        omega
      · exact congrArg (t j * ·) he

private lemma rate (dims : List (Fin 22)) :
    2500 ^ productDim dims * tableProduct secantTable dims ≤ 5513 ^ productDim dims := by
  have one : ∀ i : Fin 22, 2500 ^ (i.val + 1) * secantTable i ≤ 5513 ^ (i.val + 1) := by
    decide +kernel
  induction dims with
  | nil => exact Nat.le_refl 1
  | cons i dims ih =>
    change 2500 ^ (i.val + 1 + productDim dims) * (secantTable i * tableProduct secantTable dims)
      ≤ 5513 ^ (i.val + 1 + productDim dims)
    rw [pow_add 2500, pow_add 5513, Nat.mul_mul_mul_comm]
    exact Nat.mul_le_mul (one i) ih

/-- Dimensions below the final threshold where we also obtain a strict gain. -/
def earlyGains : List ℕ :=
  [23, 24, 26, 27, 29, 41, 42, 45, 47, 48, 53, 59, 60, 64, 65, 66, 69, 71, 72, 77, 78,
    81, 82, 83, 84, 85, 87, 89, 90, 93, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106,
    107, 108, 109, 111, 113, 114, 115, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126,
    127, 128, 129, 130, 131, 132, 133]

private theorem finite_gains : ∀ i : Fin 159, 0 < window secantTable i.val 0 ∧
    (window secantTable i.val 0 < bound i.val ↔ i.val ∈ earlyGains ∨ 135 ≤ i.val) := by
  decide +kernel

/-- Each row gives the dimension, the maximum product of the comparison
entries, and the cardinality of the new cap. -/
theorem first_gains :
    ([23, 24, 26, 27, 29] : List ℕ).map (fun n => (n, window secantTable n 0, bound n)) =
      [(23, 75213824, 76666880), (24, 170270464, 171950080), (26, 792200192, 796459008),
       (27, 1758281728, 1770782720), (29, 8762410496, 8841986048)] := by
  decide +kernel

/-- Explicit factorizations attaining the maxima in `first_gains`. Each index
encodes a dimension one larger than its value. -/
theorem first_maximizers :
    ([[16, 5], [17, 5], [19, 5], [20, 5], [16, 11]] : List (List (Fin 22))).map
      (fun ds => (productDim ds, tableProduct secantTable ds)) =
    ([23, 24, 26, 27, 29] : List ℕ).map (fun n => (n, window secantTable n 0)) := by
  decide +kernel

/-- The dynamic program computes the exact maximum at these dimensions. -/
theorem product_max {n : ℕ} (hn : n < 159) :
    ∃ ds : List (Fin 22), productDim ds = n ∧ tableProduct secantTable ds = window secantTable n 0 ∧
      ∀ dims : List (Fin 22), productDim dims = n →
        tableProduct secantTable dims ≤ tableProduct secantTable ds := by
  obtain ⟨ds, hd, he⟩ := attained secantTable n 0 (finite_gains ⟨n, hn⟩).1
  refine ⟨ds, hd, he, fun dims hdim => ?_⟩
  rw [he, ← hdim]
  exact product_le_window secantTable dims

/-- Exact classification for the entire second table, allowing repeated
factors in any order. -/
theorem secant_product_iff (n : ℕ) :
    (∀ dims : List (Fin 22), productDim dims = n → tableProduct secantTable dims < bound n) ↔
      n ∈ earlyGains ∨ 135 ≤ n := by
  by_cases small : n < 159
  · obtain ⟨hpos, hiff⟩ := finite_gains ⟨n, small⟩
    constructor
    · intro h
      obtain ⟨ds, hd, he⟩ := attained secantTable n 0 hpos
      exact hiff.mp (he ▸ h ds hd)
    · intro h dims hdim
      have le := product_le_window secantTable dims
      rw [hdim] at le
      exact lt_of_le_of_lt le (hiff.mpr h)
  · refine iff_of_true ?_ (Or.inr (by omega))
    intro dims hdim
    have le := rate dims
    rw [hdim] at le
    exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt le (bound_growth_stronger (by omega)))

theorem beats_secant_products {n : ℕ} (h : n ∈ earlyGains ∨ 135 ≤ n) :
    ∃ S : Finset (TernarySpace n), IsCapSet S ∧ S.card = bound n ∧
      ∀ dims : List (Fin 22), productDim dims = n → tableProduct secantTable dims < S.card := by
  have hn : 21 ≤ n := by
    have low : ∀ i : Fin 21, i.val ∉ earlyGains := by decide +kernel
    by_contra! hlt
    exact low ⟨n, hlt⟩ (h.resolve_right (by omega))
  obtain ⟨S, hS, hcard⟩ := hasCap_bound hn
  refine ⟨S, hS, hcard, ?_⟩
  rw [hcard]
  exact (secant_product_iff n).mpr h

/-- Five 18-dimensional factors and two 22-dimensional factors still beat the
sequence at dimension 134. The uninterrupted range cannot start earlier. -/
theorem last_exception :
    ∃ dims : List (Fin 22), productDim dims = 134 ∧ bound 134 < tableProduct secantTable dims :=
  ⟨[17, 17, 17, 17, 17, 21, 21], by decide +kernel⟩

end TruthMines.Results.AffineCapSetBounds.Simultaneous
