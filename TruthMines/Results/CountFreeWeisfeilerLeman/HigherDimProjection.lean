module

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Factorial.Basic
public import TruthMines.Results.CountFreeWeisfeilerLeman.BooleanTwoRefinement
public import TruthMines.Results.CountFreeWeisfeilerLeman.Defs

/-!
# Higher-Dimensional Coordinate Projection and Count-Free `d`-WL Stabilization (`d ≥ 3`)

Adapts the higher-dimensional coordinate-projection framework from the September 2026 preprint of
Simon Döring and Daniel Neuen (*The Classical Weisfeiler-Leman Algorithm Stabilizes in `O(n)`
Rounds*, `arXiv:2609.17364`, Theorem 2.3 and Section 6, Claims 6.6–6.7, which treated counting WL
only) to count-free Boolean-multiplicative `d`-tuple refinement sequences (`d ≥ 3`) over an
`n`-element universe (`n ≥ 2`). Combining duplicate-deleted `2`-dimensional coordinate slicing with
our game-free `15 * n ^ 2 / Nat.log 2 n` Boolean `2`-refinement bound (`BooleanTwoRefinement.lean`)
yields explicit non-asymptotic round stabilization bounds for `(d + 1)`-atomic-augmented count-free
`d`-WL (`cfwlColor`) for all `d ≥ 3`:

1. **Uniform All-`n` Bound (`d ≥ 3`, `n ≥ 2`)** (using the unrestricted prefix-set bound
   `|S_rep| ≤ n ^ (d - 2)`):
   Stabilizes within at most `18 * n ^ d / Nat.log 2 n` rounds.
2. **Factorial-Divided Bound (`d ≥ 3`, `n ≥ max 2 (d - 2)`)** (using the elementary binomial-sum
   upper bound `m! * ∑_{j=1}^m n.choose j ≤ 2 * n ^ m` for `1 ≤ m ≤ n` at `m = d - 2 ≤ n`):
   Stabilizes within at most `3 * n ^ (d - 2) + 30 * n ^ d / ((d - 2).factorial * Nat.log 2 n)`
   rounds (`= O(n^d / ((d - 2)! · log n) + n^{d-2})`, which for each fixed `d ≥ 3` is
   `O(n^d / log n) = o(n^d)`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.CountFreeWeisfeilerLeman

/-! ## Elementary Pure-`ℕ` Binomial-Sum Upper Bound `m! * ∑_{j=1}^m C(n, j) ≤ 2 * n ^ m` (`1 ≤ m ≤ n`) -/

section BinomialSum

private lemma add_one_pow_ge (k : ℕ) :
    ∀ {m : ℕ}, 1 ≤ m → k ^ m + m * k ^ (m - 1) ≤ (k + 1) ^ m
  | 0, hm => by omega
  | 1, _ => by simp
  | m + 2, _ => by
    have ih := add_one_pow_ge k (m := m + 1) (by omega)
    have hmul : (k ^ (m + 1) + (m + 1) * k ^ m) * (k + 1) ≤ (k + 1) ^ (m + 2) := by
      simpa [pow_succ] using Nat.mul_le_mul_right (k + 1) ih
    have hexp :
        k ^ (m + 2) + (m + 2) * k ^ (m + 1) ≤ (k ^ (m + 1) + (m + 1) * k ^ m) * (k + 1) := by
      calc k ^ (m + 2) + (m + 2) * k ^ (m + 1)
        _ = k ^ (m + 1) * k + k ^ (m + 1) + (m + 1) * (k ^ m * k) := by
            simp [pow_succ, Nat.add_mul]
            omega
        _ ≤ k ^ (m + 1) * k + k ^ (m + 1) + (m + 1) * (k ^ m * k) + (m + 1) * k ^ m :=
            Nat.le_add_right _ _
        _ = (k ^ (m + 1) + (m + 1) * k ^ m) * (k + 1) := by
            simp [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]
            omega
    simpa using le_trans hexp hmul

private lemma two_mul_succ_mul_pow_le {m k : ℕ} (hm : 1 ≤ m) (hmk : m ≤ k) :
    2 * (m + 1) * k ^ m ≤ (k + 1) ^ (m + 1) := by
  by_cases heq : k = m
  · subst heq
    have h1 := add_one_pow_ge k hm
    have h2 : 2 * k ^ k ≤ (k + 1) ^ k := by
      have hkpow : k * k ^ (k - 1) = k ^ k := by
        cases k with
        | zero => omega
        | succ k₀ => simp [pow_succ, Nat.mul_comm]
      rw [hkpow] at h1
      omega
    calc 2 * (k + 1) * k ^ k
      _ = (k + 1) * (2 * k ^ k) := by
          rw [Nat.mul_comm 2 (k + 1), Nat.mul_assoc]
      _ ≤ (k + 1) * (k + 1) ^ k := Nat.mul_le_mul_left (k + 1) h2
      _ = (k + 1) ^ (k + 1) := by rw [pow_succ, Nat.mul_comm]
  · have hmk1 : m + 1 ≤ k := by omega
    have h1 := add_one_pow_ge k (m := m + 1) (by omega)
    simp only [Nat.add_sub_cancel] at h1
    have h2 : 2 * (m + 1) * k ^ m ≤ k ^ (m + 1) + (m + 1) * k ^ m := by
      have hkp : k ^ (m + 1) = k * k ^ m := by rw [pow_succ, Nat.mul_comm]
      rw [hkp, ← Nat.add_mul]
      exact Nat.mul_le_mul_right (k ^ m) (by omega)
    exact le_trans h2 h1

private lemma factorial_mul_two_pow_le :
    ∀ {m : ℕ}, 1 ≤ m → ∀ {n : ℕ}, m ≤ n → n ≤ 2 * m → m.factorial * 2 ^ n ≤ 2 * n ^ m
  | 0, hm, _, _, _ => by omega
  | 1, _, n, hmn, hn2 => by
    have : n = 1 ∨ n = 2 := by omega
    rcases this with rfl | rfl <;> decide
  | m + 2, _, n, hmn, hn2 => by
    let m1 := m + 1
    have hm1 : 1 ≤ m1 := by dsimp [m1]; omega
    have hstep_le : ∀ k : ℕ, m1 ≤ k → k ≤ 2 * m1 →
        (m1 + 1).factorial * 2 ^ (k + 1) ≤ 2 * (k + 1) ^ (m1 + 1) := by
      intro k hmk hk2
      have ih := factorial_mul_two_pow_le hm1 hmk hk2
      calc (m1 + 1).factorial * 2 ^ (k + 1)
        _ = ((m1 + 1) * m1.factorial) * (2 ^ k * 2) := by rw [Nat.factorial_succ, pow_succ]
        _ = (2 * (m1 + 1)) * (m1.factorial * 2 ^ k) := by
            simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        _ ≤ (2 * (m1 + 1)) * (2 * k ^ m1) := Nat.mul_le_mul_left _ ih
        _ = 2 * (2 * (m1 + 1) * k ^ m1) := by
            simp only [Nat.mul_assoc, Nat.mul_left_comm]
        _ ≤ 2 * (k + 1) ^ (m1 + 1) :=
            Nat.mul_le_mul_left 2 (two_mul_succ_mul_pow_le hm1 hmk)
    by_cases htop : n = 2 * (m1 + 1)
    · subst htop
      have hmid : (m1 + 1).factorial * 2 ^ (m1 + 1) ≤ 2 * (m1 + 1) ^ (m1 + 1) :=
        hstep_le m1 le_rfl (by omega)
      calc (m1 + 1).factorial * 2 ^ (2 * (m1 + 1))
        _ = (m1 + 1).factorial * (2 ^ (m1 + 1) * 2 ^ (m1 + 1)) := by
            rw [Nat.two_mul, pow_add]
        _ = ((m1 + 1).factorial * 2 ^ (m1 + 1)) * 2 ^ (m1 + 1) := by
            rw [Nat.mul_assoc]
        _ ≤ (2 * (m1 + 1) ^ (m1 + 1)) * 2 ^ (m1 + 1) :=
            Nat.mul_le_mul_right _ hmid
        _ = 2 * (2 * (m1 + 1)) ^ (m1 + 1) := by
            rw [Nat.mul_pow 2 (m1 + 1) (m1 + 1)]
            simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    · cases n with
      | zero => omega
      | succ k =>
        exact hstep_le k (by dsimp [m1] at hmn ⊢; omega) (by dsimp [m1] at hn2 htop ⊢; omega)

private lemma two_pow_sub_mul_factorial_le (n : ℕ) :
    ∀ (m : ℕ) {j : ℕ}, j ≤ m → 2 * m ≤ n →
      2 ^ (m - j) * m.factorial ≤ j.factorial * n ^ (m - j)
  | 0, j, hjm, _ => by
    have : j = 0 := by omega
    subst this; simp
  | m + 1, j, hjm, h2m => by
    by_cases hjeq : j = m + 1
    · subst hjeq; simp
    · have hjle : j ≤ m := by omega
      have ih := two_pow_sub_mul_factorial_le n m hjle (by omega)
      have hsub : m + 1 - j = (m - j) + 1 := by omega
      rw [hsub, pow_succ, pow_succ, Nat.factorial_succ]
      calc (2 ^ (m - j) * 2) * ((m + 1) * m.factorial)
        _ = (2 * (m + 1)) * (2 ^ (m - j) * m.factorial) := by
            simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        _ ≤ n * (j.factorial * n ^ (m - j)) := Nat.mul_le_mul h2m ih
        _ = j.factorial * (n ^ (m - j) * n) := by
            simp only [Nat.mul_assoc, Nat.mul_comm]

private lemma sum_Icc_two_pow_le :
    ∀ m : ℕ, (Finset.Icc 1 m).sum (fun j => 2 ^ j) ≤ 2 * 2 ^ m
  | 0 => by simp
  | m + 1 => by
    rw [Finset.sum_Icc_succ_top (by omega)]
    have ih := sum_Icc_two_pow_le m
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ, Nat.mul_comm]
    omega

/-- For all `1 ≤ m ≤ n`, `m! * ∑_{j=1}^m C(n, j) ≤ 2 * n ^ m` (improving the constant factor `5` in
Lemma A.1 of Döring & Neuen, `arXiv:2609.17364`, to `2`). -/
lemma factorial_mul_sum_choose_le {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    m.factorial * (Finset.Icc 1 m).sum (fun j => n.choose j) ≤ 2 * n ^ m := by
  by_cases h2m : n ≤ 2 * m
  · have hsub : Finset.Icc 1 m ⊆ Finset.range (n + 1) := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      rw [Finset.mem_range]
      omega
    have hsum_le : (Finset.Icc 1 m).sum (fun j => n.choose j) ≤ 2 ^ n := by
      calc (Finset.Icc 1 m).sum (fun j => n.choose j)
        _ ≤ (Finset.range (n + 1)).sum (fun j => n.choose j) :=
            Finset.sum_le_sum_of_subset hsub
        _ = 2 ^ n := Nat.sum_range_choose n
    calc m.factorial * (Finset.Icc 1 m).sum (fun j => n.choose j)
      _ ≤ m.factorial * 2 ^ n := Nat.mul_le_mul_left _ hsum_le
      _ ≤ 2 * n ^ m := factorial_mul_two_pow_le hm hmn h2m
  · have h2m' : 2 * m ≤ n := by omega
    have hterm : ∀ j ∈ Finset.Icc 1 m,
        2 ^ m * (m.factorial * n.choose j) ≤ 2 ^ j * n ^ m := by
      intro j hj
      have hjm : j ≤ m := (Finset.mem_Icc.mp hj).2
      have h1 := two_pow_sub_mul_factorial_le n m hjm h2m'
      have h2 : j.factorial * n.choose j ≤ n ^ j := by
        rw [← Nat.descFactorial_eq_factorial_mul_choose]
        exact Nat.descFactorial_le_pow n j
      have h3 : 2 ^ (m - j) * m.factorial * n.choose j ≤ n ^ m := by
        calc 2 ^ (m - j) * m.factorial * n.choose j
          _ ≤ (j.factorial * n ^ (m - j)) * n.choose j := Nat.mul_le_mul_right _ h1
          _ = n ^ (m - j) * (j.factorial * n.choose j) := by
              simp only [Nat.mul_left_comm, Nat.mul_comm]
          _ ≤ n ^ (m - j) * n ^ j := Nat.mul_le_mul_left _ h2
          _ = n ^ m := by rw [← pow_add]; congr 1; omega
      calc 2 ^ m * (m.factorial * n.choose j)
        _ = (2 ^ j * 2 ^ (m - j)) * (m.factorial * n.choose j) := by
            rw [← pow_add]; congr 2; omega
        _ = 2 ^ j * (2 ^ (m - j) * m.factorial * n.choose j) := by
            simp only [Nat.mul_assoc]
        _ ≤ 2 ^ j * n ^ m := Nat.mul_le_mul_left _ h3
    have hsum_scaled :
        2 ^ m * (m.factorial * (Finset.Icc 1 m).sum (fun j => n.choose j)) ≤
          2 ^ m * (2 * n ^ m) := by
      calc 2 ^ m * (m.factorial * (Finset.Icc 1 m).sum (fun j => n.choose j))
        _ = (Finset.Icc 1 m).sum (fun j => 2 ^ m * (m.factorial * n.choose j)) := by
            rw [Finset.mul_sum, Finset.mul_sum]
        _ ≤ (Finset.Icc 1 m).sum (fun j => 2 ^ j * n ^ m) := Finset.sum_le_sum hterm
        _ = ((Finset.Icc 1 m).sum (fun j => 2 ^ j)) * n ^ m := (Finset.sum_mul ..).symm
        _ ≤ (2 * 2 ^ m) * n ^ m := Nat.mul_le_mul_right _ (sum_Icc_two_pow_le m)
        _ = 2 ^ m * (2 * n ^ m) := by
            simp only [Nat.mul_assoc, Nat.mul_comm]
    exact Nat.le_of_mul_le_mul_left hsum_scaled (Nat.two_pow_pos m)

end BinomialSum

/-! ## Stuttering-Removal Compression for `2`-Refinement Slices -/

section SliceCompression

/-- If a pair-coloring sequence `ψ 0, ..., ψ m` over a finite set `V` (`2 ≤ |V|`) is
equality-compatible, converse-equivalent, and satisfies `IsBooleanMultStep` at every step
`0 ≤ t < m`, then any strictly increasing list `l` of strict-split indices `t < m` has length
`l.length ≤ 15 * |V| ^ 2 / Nat.log 2 |V|`. -/
lemma split_steps_le_boolean_two_refinement {V : Type} [Fintype V]
    {m : ℕ} {C : Fin (m + 1) → Type}
    (ψ : (s : Fin (m + 1)) → V × V → C s)
    (heqC : ∀ s : Fin (m + 1), IsEqualityCompatible2 (ψ s))
    (hconv : ∀ s : Fin (m + 1), IsConverseEquiv2 (ψ s))
    (hbool : ∀ t : ℕ, (ht : t + 1 ≤ m) →
      IsBooleanMultStep (ψ ⟨t, by omega⟩) (ψ ⟨t + 1, by omega⟩))
    (l : List ℕ)
    (hpw : l.Pairwise (· < ·))
    (hlt : ∀ t ∈ l, t < m)
    (hsplit : ∀ t ∈ l, ∃ (ht : t + 1 ≤ m) (p q : V × V),
      ψ ⟨t, by omega⟩ p = ψ ⟨t, by omega⟩ q ∧
      ψ ⟨t + 1, by omega⟩ p ≠ ψ ⟨t + 1, by omega⟩ q)
    (hn : 2 ≤ Fintype.card V) :
    l.length ≤ 15 * (Fintype.card V) ^ 2 / Nat.log 2 (Fintype.card V) := by
  have href_le : ∀ a b : ℕ, (hb : b ≤ m) → (hab : a ≤ b) →
      PairRefines (ψ ⟨b, by omega⟩) (ψ ⟨a, by omega⟩) := by
    intro a b
    induction b with
    | zero =>
      intro hb hab
      have ha : a = 0 := by omega
      subst ha
      exact fun _ _ h => h
    | succ b ih =>
      intro hb hab
      by_cases hab' : a ≤ b
      · exact fun p q h => ih (by omega) hab' p q ((hbool b hb).1 p q h)
      · have ha : a = b + 1 := by omega
        subst ha
        exact fun _ _ h => h
  let K := l.length
  let idx : Fin (K + 1) → Fin (m + 1) := fun s =>
    Nat.casesOn s.1
      (fun _ => ⟨0, by omega⟩)
      (fun j hj =>
        have hjl : j < l.length := by dsimp [K] at hj; omega
        have hlj : l[j]'hjl < m := hlt _ (List.getElem_mem hjl)
        ⟨l[j]'hjl + 1, by omega⟩)
      s.2
  have hidx_le : ∀ (j : ℕ) (hj : j < l.length),
      (idx ⟨j, by dsimp [K]; omega⟩).1 ≤ l[j]'hj := by
    intro j hj
    cases j with
    | zero =>
      dsimp [idx]
      exact Nat.zero_le _
    | succ j₀ =>
      dsimp [idx]
      have hlt_j : l[j₀]'(by omega) < l[j₀ + 1]'hj :=
        (List.pairwise_iff_getElem.mp hpw) j₀ (j₀ + 1) (by omega) hj (Nat.lt_succ_self j₀)
      omega
  let ψ' : (s : Fin (K + 1)) → V × V → C (idx s) := fun s => ψ (idx s)
  have hseq' : IsBooleanTwoRefinementSeq ψ' := by
    refine
      { eqCompat := fun s => heqC (idx s)
        converse := fun s => hconv (idx s)
        strictStep := ?_
        boolStep := ?_ }
    · intro j hj
      have hjl : j < l.length := by dsimp [K] at hj; omega
      have hlj_lt : l[j]'hjl < m := hlt _ (List.getElem_mem hjl)
      have hle_a := hidx_le j hjl
      have hidx_succ : idx ⟨j + 1, by omega⟩ = ⟨l[j]'hjl + 1, by omega⟩ := rfl
      have hidx_cur : idx ⟨j, by omega⟩ = ⟨(idx ⟨j, by omega⟩).1, (idx ⟨j, by omega⟩).2⟩ :=
        Fin.ext rfl
      refine ⟨?_, ?_⟩
      · intro p q h
        dsimp [ψ'] at h ⊢
        rw [hidx_succ] at h
        exact href_le (idx ⟨j, by omega⟩).1 (l[j]'hjl + 1) (by omega) (by omega) p q h
      · rcases hsplit _ (List.getElem_mem hjl) with ⟨_, p, q, hsame, hdiff⟩
        refine ⟨p, q, ?_, ?_⟩
        · dsimp [ψ']
          exact href_le (idx ⟨j, by omega⟩).1 (l[j]'hjl) (by omega) hle_a p q hsame
        · dsimp [ψ']
          rw [hidx_succ]
          exact hdiff
    · intro j hj
      have hjl : j < l.length := by dsimp [K] at hj; omega
      have hlj_lt : l[j]'hjl < m := hlt _ (List.getElem_mem hjl)
      have hle_a := hidx_le j hjl
      have hidx_succ : idx ⟨j + 1, by omega⟩ = ⟨l[j]'hjl + 1, by omega⟩ := rfl
      refine ⟨?_, ?_⟩
      · intro p q h
        dsimp [ψ'] at h ⊢
        rw [hidx_succ] at h
        exact href_le (idx ⟨j, by omega⟩).1 (l[j]'hjl + 1) (by omega) (by omega) p q h
      · intro u v u' v' w heq
        dsimp [ψ'] at heq ⊢
        rw [hidx_succ] at heq
        rcases (hbool (l[j]'hjl) (by omega)).2 u v u' v' w heq with ⟨w', hw1, hw2⟩
        exact ⟨w',
          href_le (idx ⟨j, by omega⟩).1 (l[j]'hjl) (by omega) hle_a (u, w) (u', w') hw1,
          href_le (idx ⟨j, by omega⟩).1 (l[j]'hjl) (by omega) hle_a (w, v) (w', v') hw2⟩
  exact boolean_two_refinement_length_le ψ' hseq' hn

end SliceCompression

/-! ## Coordinate Slicing `Fin p → V` to `Fin (p + 2) → V` (following Döring & Neuen, §6) -/

section TupleSlicing

/-- Append two trailing elements `(x, y)` to a `p`-tuple `b : Fin p → V`. -/
def snoc2 {V : Type} {p : ℕ} (b : Fin p → V) (x y : V) : Fin (p + 2) → V :=
  Fin.snoc (Fin.snoc b x) y

/-- Second-to-last coordinate index `p` in `Fin (p + 2)`. -/
def coordL (p : ℕ) : Fin (p + 2) := (Fin.last p).castSucc

/-- Last coordinate index `p + 1` in `Fin (p + 2)`. -/
def coordR (p : ℕ) : Fin (p + 2) := Fin.last (p + 1)

@[simp]
lemma snoc2_coordL {V : Type} {p : ℕ} (b : Fin p → V) (x y : V) :
    snoc2 b x y (coordL p) = x := by
  simp [snoc2, coordL]

@[simp]
lemma snoc2_coordR {V : Type} {p : ℕ} (b : Fin p → V) (x y : V) :
    snoc2 b x y (coordR p) = y := by
  simp [snoc2, coordR]

@[simp]
lemma snoc2_castSucc2 {V : Type} {p : ℕ} (b : Fin p → V) (x y : V) (i : Fin p) :
    snoc2 b x y i.castSucc.castSucc = b i := by
  simp [snoc2]

lemma snoc2_decompose {V : Type} {p : ℕ} (u : Fin (p + 2) → V) :
    snoc2 (Fin.init (Fin.init u)) (u (coordL p)) (u (coordR p)) = u := by
  dsimp [snoc2, coordL, coordR]
  have h1 : Fin.snoc (Fin.init (Fin.init u)) (u (Fin.last p).castSucc) = Fin.init u := by
    simpa [Fin.init] using Fin.snoc_init_self (Fin.init u)
  rw [h1]
  exact Fin.snoc_init_self u

lemma update_snoc2_coordR {V : Type} {p : ℕ} (b : Fin p → V) (x y w : V) :
    Function.update (snoc2 b x y) (coordR p) w = snoc2 b x w := by
  funext k
  refine Fin.lastCases ?_ (fun j => ?_) k
  · simp [snoc2, coordR]
  · have hne : j.castSucc ≠ coordR p := Fin.castSucc_ne_last j
    rw [Function.update_of_ne hne]
    simp [snoc2]

lemma update_snoc2_coordL {V : Type} {p : ℕ} (b : Fin p → V) (x y w : V) :
    Function.update (snoc2 b x y) (coordL p) w = snoc2 b w y := by
  funext k
  refine Fin.lastCases ?_ (fun j => ?_) k
  · have hne : Fin.last (p + 1) ≠ coordL p := (Fin.castSucc_ne_last (Fin.last p)).symm
    rw [Function.update_of_ne hne]
    simp [snoc2]
  · refine Fin.lastCases ?_ (fun i => ?_) j
    · change Function.update (snoc2 b x y) (coordL p) w (coordL p) = snoc2 b w y (coordL p)
      simp
    · have hne : i.castSucc.castSucc ≠ coordL p := by
        dsimp [coordL]
        intro h
        exact Fin.castSucc_ne_last i (Fin.castSucc_inj.mp h)
      rw [Function.update_of_ne hne]
      simp [snoc2]

/-- Map on `Fin (p + 2)` that swaps the last two coordinates `coordL p` and `coordR p`. -/
def swapLastTwo (p : ℕ) : Fin (p + 2) → Fin (p + 2) :=
  Fin.lastCases (coordL p) (Fin.lastCases (coordR p) (fun i => i.castSucc.castSucc))

lemma snoc2_comp_swapLastTwo {V : Type} {p : ℕ} (b : Fin p → V) (x y : V) :
    (snoc2 b x y) ∘ swapLastTwo p = snoc2 b y x := by
  funext k
  refine Fin.lastCases ?_ (fun j => ?_) k
  · simp [swapLastTwo, snoc2, coordL, coordR]
  · refine Fin.lastCases ?_ (fun i => ?_) j
    · simp [swapLastTwo, snoc2, coordL, coordR]
    · simp [swapLastTwo, snoc2, coordL, coordR]

/-- Lift a map `τ : Fin p → Fin p` on prefix coordinates to `Fin (p + 2) → Fin (p + 2)`, fixing
the last two coordinates. -/
def liftPrefixMap {p : ℕ} (τ : Fin p → Fin p) : Fin (p + 2) → Fin (p + 2) :=
  Fin.lastCases (coordR p) (Fin.lastCases (coordL p) (fun i => (τ i).castSucc.castSucc))

lemma snoc2_comp_liftPrefixMap {V : Type} {p : ℕ} (b : Fin p → V) (τ : Fin p → Fin p) (x y : V) :
    (snoc2 b x y) ∘ liftPrefixMap τ = snoc2 (b ∘ τ) x y := by
  funext k
  refine Fin.lastCases ?_ (fun j => ?_) k
  · simp [liftPrefixMap, snoc2, coordL, coordR]
  · refine Fin.lastCases ?_ (fun i => ?_) j
    · simp [liftPrefixMap, snoc2, coordL, coordR]
    · simp [liftPrefixMap, snoc2, coordL, coordR]

/-- Canonical `(q + 3)`-extension of a `(q + 1)`-tuple `b` repeating its last entry twice. -/
def extTuple {V : Type} {q : ℕ} (b : Fin (q + 1) → V) : Fin (q + 3) → V :=
  snoc2 b (b (Fin.last q)) (b (Fin.last q))

/-- Coordinate map projecting the last two coordinates onto `(Fin.last q).castSucc.castSucc`. -/
def projExtMap (q : ℕ) : Fin (q + 3) → Fin (q + 3) :=
  Fin.lastCases (Fin.last q).castSucc.castSucc
    (Fin.lastCases (Fin.last q).castSucc.castSucc (fun i => i.castSucc.castSucc))

lemma snoc2_comp_projExtMap {V : Type} {q : ℕ} (b : Fin (q + 1) → V) (x y : V) :
    (snoc2 b x y) ∘ projExtMap q = extTuple b := by
  funext k
  refine Fin.lastCases ?_ (fun j => ?_) k
  · simp [projExtMap, extTuple, snoc2]
  · refine Fin.lastCases ?_ (fun i => ?_) j
    · simp [projExtMap, extTuple, snoc2]
    · simp [projExtMap, extTuple, snoc2]

/-- Coordinate map copying `coordR (q + 1)` onto `coordL (q + 1)`. -/
def dupRightMap (q : ℕ) : Fin (q + 3) → Fin (q + 3) :=
  Fin.lastCases (coordR (q + 1))
    (Fin.lastCases (coordR (q + 1)) (fun i => i.castSucc.castSucc))

lemma snoc2_comp_dupRightMap {V : Type} {q : ℕ} (b : Fin (q + 1) → V) (x y : V) :
    (snoc2 b x y) ∘ dupRightMap q = snoc2 b y y := by
  funext k
  refine Fin.lastCases ?_ (fun j => ?_) k
  · simp [dupRightMap, snoc2, coordR]
  · refine Fin.lastCases ?_ (fun i => ?_) j
    · simp [dupRightMap, snoc2, coordR]
    · simp [dupRightMap, snoc2, coordR]

end TupleSlicing

/-! ## Extendable Boolean `(q + 3)`-Refinement Sequence Bounds (after Döring & Neuen, Theorem 2.3) -/

section AbstractHigherDim

/-- Count-free Boolean-multiplicative analogue of the extendable, shufflable `(p + 2)`-tuple
refinement sequences of Döring & Neuen (`arXiv:2609.17364`, Section 4 and Theorem 2.3). -/
structure IsExtendableBooleanSeq {V : Type} {p m : ℕ} {C : Fin (m + 1) → Type}
    (χ : (s : Fin (m + 1)) → (Fin (p + 2) → V) → C s) : Prop where
  eqCompat : ∀ (s : Fin (m + 1)) (u v : Fin (p + 2) → V) (i j : Fin (p + 2)),
    χ s u = χ s v → u i = u j → v i = v j
  shufflable : ∀ (s : Fin (m + 1)) (u v : Fin (p + 2) → V) (σ : Fin (p + 2) → Fin (p + 2)),
    χ s u = χ s v → χ s (u ∘ σ) = χ s (v ∘ σ)
  strictStep : ∀ t : ℕ, (ht : t + 1 ≤ m) →
    (∀ u v : Fin (p + 2) → V,
      χ ⟨t + 1, by omega⟩ u = χ ⟨t + 1, by omega⟩ v → χ ⟨t, by omega⟩ u = χ ⟨t, by omega⟩ v) ∧
    (∃ u v : Fin (p + 2) → V,
      χ ⟨t, by omega⟩ u = χ ⟨t, by omega⟩ v ∧ χ ⟨t + 1, by omega⟩ u ≠ χ ⟨t + 1, by omega⟩ v)
  sliceBool : ∀ (b : Fin p → V) (t : ℕ) (ht : t + 1 ≤ m),
    IsBooleanMultStep
      (fun xy : V × V => χ ⟨t, by omega⟩ (snoc2 b xy.1 xy.2))
      (fun xy : V × V => χ ⟨t + 1, by omega⟩ (snoc2 b xy.1 xy.2))
  extendable : ∀ (t : ℕ) (ht : t + 1 ≤ m) (b b' : Fin p → V) (x x' y : V),
    χ ⟨t + 1, by omega⟩ (snoc2 b x x) = χ ⟨t + 1, by omega⟩ (snoc2 b' x' x') →
      ∃ y' : V, χ ⟨t, by omega⟩ (snoc2 b x y) = χ ⟨t, by omega⟩ (snoc2 b' x' y')

open Classical in
private lemma factor_split_count_le {α : Type} [Fintype α] [Nonempty α]
    {m : ℕ} {C : Fin (m + 1) → Type}
    (f : (s : Fin (m + 1)) → α → C s)
    (href : ∀ t : ℕ, (ht : t + 1 ≤ m) → ∀ x y : α,
      f ⟨t + 1, by omega⟩ x = f ⟨t + 1, by omega⟩ y → f ⟨t, by omega⟩ x = f ⟨t, by omega⟩ y) :
    ((List.range m).filter (fun t =>
      if ht : t + 1 ≤ m then
        decide (∃ x y : α,
          f ⟨t, by omega⟩ x = f ⟨t, by omega⟩ y ∧
          f ⟨t + 1, by omega⟩ x ≠ f ⟨t + 1, by omega⟩ y)
      else false)).length ≤ Fintype.card α - 1 := by
  classical
  let isSp : ℕ → Bool := fun t =>
    if ht : t + 1 ≤ m then
      decide (∃ x y : α,
        f ⟨t, by omega⟩ x = f ⟨t, by omega⟩ y ∧
        f ⟨t + 1, by omega⟩ x ≠ f ⟨t + 1, by omega⟩ y)
    else false
  have hmono : ∀ (t : ℕ) (ht : t + 1 ≤ m),
      ((Finset.univ : Finset α).image (f ⟨t, by omega⟩)).card ≤
        ((Finset.univ : Finset α).image (f ⟨t + 1, by omega⟩)).card := by
    intro t ht
    rcases ‹Nonempty α› with ⟨a₀⟩
    let s1 : Fin (m + 1) := ⟨t + 1, by omega⟩
    let π : C s1 → C ⟨t, by omega⟩ := fun b =>
      if h : ∃ x : α, f s1 x = b then f ⟨t, by omega⟩ h.choose else f ⟨t, by omega⟩ a₀
    have hsub : (Finset.univ : Finset α).image (f ⟨t, by omega⟩) ⊆
        ((Finset.univ : Finset α).image (f s1)).image π := by
      intro c hc
      rcases Finset.mem_image.mp hc with ⟨x, _, rfl⟩
      refine Finset.mem_image.mpr ⟨f s1 x, Finset.mem_image_of_mem _ (Finset.mem_univ x), ?_⟩
      have hex : ∃ y : α, f s1 y = f s1 x := ⟨x, rfl⟩
      dsimp [π]; rw [dite_eq_left_of_eq_true (eq_true hex)]
      exact href t ht hex.choose x hex.choose_spec
    exact le_trans (Finset.card_le_card hsub) Finset.card_image_le
  have hstrict : ∀ (t : ℕ) (ht : t + 1 ≤ m) {x₁ x₂ : α},
      f ⟨t, by omega⟩ x₁ = f ⟨t, by omega⟩ x₂ →
      f ⟨t + 1, by omega⟩ x₁ ≠ f ⟨t + 1, by omega⟩ x₂ →
      ((Finset.univ : Finset α).image (f ⟨t, by omega⟩)).card <
        ((Finset.univ : Finset α).image (f ⟨t + 1, by omega⟩)).card := by
    intro t ht x₁ x₂ heq hne
    let s1 : Fin (m + 1) := ⟨t + 1, by omega⟩
    let π : C s1 → C ⟨t, by omega⟩ := fun b =>
      if h : ∃ x : α, f s1 x = b then f ⟨t, by omega⟩ h.choose else f ⟨t, by omega⟩ x₁
    let S := ((Finset.univ : Finset α).image (f s1)).erase (f s1 x₂)
    have hsub : (Finset.univ : Finset α).image (f ⟨t, by omega⟩) ⊆ S.image π := by
      intro c hc
      rcases Finset.mem_image.mp hc with ⟨x, _, rfl⟩
      by_cases hx2 : f s1 x = f s1 x₂
      · refine Finset.mem_image.mpr ⟨f s1 x₁,
          Finset.mem_erase.mpr ⟨hne, Finset.mem_image_of_mem _ (Finset.mem_univ x₁)⟩, ?_⟩
        have hex : ∃ y : α, f s1 y = f s1 x₁ := ⟨x₁, rfl⟩
        dsimp [π]; rw [dite_eq_left_of_eq_true (eq_true hex)]
        rw [href t ht hex.choose x₁ hex.choose_spec, heq, ← href t ht x x₂ hx2]
      · refine Finset.mem_image.mpr ⟨f s1 x,
          Finset.mem_erase.mpr ⟨hx2, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩, ?_⟩
        have hex : ∃ y : α, f s1 y = f s1 x := ⟨x, rfl⟩
        dsimp [π]; rw [dite_eq_left_of_eq_true (eq_true hex)]
        exact href t ht hex.choose x hex.choose_spec
    have hS_lt : S.card < ((Finset.univ : Finset α).image (f s1)).card :=
      Finset.card_erase_lt_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ x₂))
    exact lt_of_le_of_lt (le_trans (Finset.card_le_card hsub) Finset.card_image_le) hS_lt
  have hstep : ∀ N : ℕ, (hN : N ≤ m) →
      ((List.range N).filter isSp).length +
        ((Finset.univ : Finset α).image (f ⟨0, by omega⟩)).card ≤
        ((Finset.univ : Finset α).image (f ⟨N, by omega⟩)).card := by
    intro N
    induction N with
    | zero => intro _; simp
    | succ N ih =>
      intro hN
      have hprev := ih (by omega)
      have hmN := hmono N hN
      rw [List.range_succ, List.filter_append]
      by_cases hsp : isSp N = true
      · have hsp' := hsp
        dsimp [isSp] at hsp'
        rw [dite_eq_left_of_eq_true (eq_true hN), decide_eq_true_iff] at hsp'
        rcases hsp' with ⟨x₁, x₂, heq, hne⟩
        have hlt := hstrict N hN heq hne
        simp only [List.filter_cons_of_pos hsp, List.filter_nil, List.length_append,
          List.length_singleton]
        omega
      · simp only [List.filter_cons_of_neg hsp, List.filter_nil, List.append_nil]
        omega
  have hm := hstep m le_rfl
  rcases ‹Nonempty α› with ⟨a₀⟩
  have h0_pos : 1 ≤ ((Finset.univ : Finset α).image (f ⟨0, by omega⟩)).card :=
    Finset.card_pos.mpr ⟨f ⟨0, by omega⟩ a₀, Finset.mem_image_of_mem _ (Finset.mem_univ a₀)⟩
  have hm_le : ((Finset.univ : Finset α).image (f ⟨m, by omega⟩)).card ≤ Fintype.card α := by
    calc ((Finset.univ : Finset α).image (f ⟨m, by omega⟩)).card
      _ ≤ (Finset.univ : Finset α).card := Finset.card_image_le
      _ = Fintype.card α := Finset.card_univ
  change ((List.range m).filter isSp).length ≤ Fintype.card α - 1
  omega

/-- Count-free adaptation of the higher-dimensional coordinate-projection reduction of Döring &
Neuen (`arXiv:2609.17364`, Theorem 2.3 and Section 6, Claims 6.6–6.7) over a finite set `V`
(`2 ≤ |V|`): constructs a duplicate-deleted representative family
`S_rep : Finset (Fin (q + 1) → V)` with `S_rep.card ≤ ∑_{j=1}^{q+1} C(|V|, j)` and bounds
`m ≤ 3 * |V| ^ (q + 1) + S_rep.card * (15 * |V| ^ 2 / Nat.log 2 |V|)` via
`split_steps_le_boolean_two_refinement`. -/
private lemma extendable_seq_master_bound {V : Type} [Fintype V]
    {q m : ℕ} {C : Fin (m + 1) → Type}
    (χ : (s : Fin (m + 1)) → (Fin (q + 3) → V) → C s)
    (hseq : IsExtendableBooleanSeq (p := q + 1) χ)
    (hn : 2 ≤ Fintype.card V) :
    ∃ S_rep : Finset (Fin (q + 1) → V),
      S_rep.card ≤ (Finset.Icc 1 (q + 1)).sum (fun j => (Fintype.card V).choose j) ∧
      m ≤ 3 * (Fintype.card V) ^ (q + 1) +
        S_rep.card * (15 * (Fintype.card V) ^ 2 / Nat.log 2 (Fintype.card V)) := by
  classical
  have hV_ne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  -- Construct `S_rep` from nonempty subsets of `V` of size `≤ q + 1`
  let ℱ : Finset (Finset V) :=
    (Finset.univ : Finset V).powerset.filter (fun A => 1 ≤ A.card ∧ A.card ≤ q + 1)
  let rep : (A : {A // A ∈ ℱ}) → (Fin (q + 1) → V) := fun ⟨A, hA⟩ =>
    have hAne : A.Nonempty := Finset.card_pos.mp (Finset.mem_filter.mp hA).2.1
    let l := A.toList
    fun i => if h : i.1 < l.length then l[i.1]'h else hAne.choose
  let S_rep : Finset (Fin (q + 1) → V) := ℱ.attach.image rep
  have hS_card_sum :
      S_rep.card ≤ (Finset.Icc 1 (q + 1)).sum (fun j => (Fintype.card V).choose j) := by
    have hℱ_sub :
        ℱ ⊆ (Finset.Icc 1 (q + 1)).biUnion
          (fun j => Finset.powersetCard j (Finset.univ : Finset V)) := by
      intro A hA
      rcases (Finset.mem_filter.mp hA).2 with ⟨h1, h2⟩
      exact Finset.mem_biUnion.mpr ⟨A.card, Finset.mem_Icc.mpr ⟨h1, h2⟩,
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ A, rfl⟩⟩
    calc S_rep.card
      _ ≤ ℱ.attach.card := Finset.card_image_le
      _ = ℱ.card := Finset.card_attach
      _ ≤ ((Finset.Icc 1 (q + 1)).biUnion
            (fun j => Finset.powersetCard j (Finset.univ : Finset V))).card :=
          Finset.card_le_card hℱ_sub
      _ ≤ (Finset.Icc 1 (q + 1)).sum
            (fun j => (Finset.powersetCard j (Finset.univ : Finset V)).card) :=
          Finset.card_biUnion_le
      _ = (Finset.Icc 1 (q + 1)).sum (fun j => (Fintype.card V).choose j) := by
          simp [Finset.card_powersetCard]
  -- Every `b : Fin (q + 1) → V` is mutually shufflable with some `b' ∈ S_rep`
  have hex_rep : ∀ b : Fin (q + 1) → V, ∃ b' ∈ S_rep,
      (∃ τ₁ : Fin (q + 1) → Fin (q + 1), b' = b ∘ τ₁) ∧
      (∃ τ₂ : Fin (q + 1) → Fin (q + 1), b = b' ∘ τ₂) := by
    intro b
    let A : Finset V := Finset.univ.image b
    have hA_ne : A.Nonempty := ⟨b 0, Finset.mem_image_of_mem b (Finset.mem_univ 0)⟩
    have hA_le : A.card ≤ q + 1 := by
      calc A.card
        _ ≤ (Finset.univ : Finset (Fin (q + 1))).card := Finset.card_image_le
        _ = q + 1 := by simp
    have hA_mem : A ∈ ℱ :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ A),
        ⟨hA_ne.card_pos, hA_le⟩⟩
    let b' := rep ⟨A, hA_mem⟩
    have hb'_mem : b' ∈ S_rep :=
      Finset.mem_image_of_mem rep (Finset.mem_attach ℱ ⟨A, hA_mem⟩)
    have hb'_in_A : ∀ i : Fin (q + 1), b' i ∈ A := by
      intro i
      dsimp [b', rep]
      by_cases hi : i.1 < A.toList.length
      · rw [dite_eq_left_of_eq_true (eq_true hi)]
        exact Finset.mem_toList.mp (List.getElem_mem hi)
      · rw [dite_eq_right_of_eq_false (eq_false hi)]
        exact (Finset.card_pos.mp (Finset.mem_filter.mp hA_mem).2.1).choose_spec
    have hA_in_b' : ∀ x ∈ A, ∃ i : Fin (q + 1), b' i = x := by
      intro x hx
      have hxl : x ∈ A.toList := Finset.mem_toList.mpr hx
      rcases List.mem_iff_getElem.mp hxl with ⟨idx, hidx, hval⟩
      have hlen : A.toList.length = A.card := Finset.length_toList A
      have hidx_lt : idx < q + 1 := by omega
      refine ⟨⟨idx, hidx_lt⟩, ?_⟩
      dsimp [b', rep]
      rw [dite_eq_left_of_eq_true (eq_true hidx)]
      exact hval
    refine ⟨b', hb'_mem, ?_, ?_⟩
    · have hex1 : ∀ i : Fin (q + 1), ∃ j : Fin (q + 1), b j = b' i := by
        intro i
        rcases Finset.mem_image.mp (hb'_in_A i) with ⟨j, _, hj⟩
        exact ⟨j, hj⟩
      refine ⟨fun i => (hex1 i).choose, ?_⟩
      funext i
      exact ((hex1 i).choose_spec).symm
    · have hex2 : ∀ k : Fin (q + 1), ∃ i : Fin (q + 1), b' i = b k :=
        fun k => hA_in_b' (b k) (Finset.mem_image_of_mem b (Finset.mem_univ k))
      refine ⟨fun k => (hex2 k).choose, ?_⟩
      funext k
      exact ((hex2 k).choose_spec).symm
  -- Claim 1 (positive witness form): `extTuple` equality at `r + 2` implies slice witness at `r`
  have hclaim1 : ∀ (r : ℕ) (hr : r + 2 ≤ m) (b b' : Fin (q + 1) → V),
      χ ⟨r + 2, by omega⟩ (extTuple b) = χ ⟨r + 2, by omega⟩ (extTuple b') →
      ∀ w₁ w₂ : V, ∃ w₁' w₂' : V,
        χ ⟨r, by omega⟩ (snoc2 b w₁ w₂) = χ ⟨r, by omega⟩ (snoc2 b' w₁' w₂') := by
    intro r hr b b' hext w₁ w₂
    rcases hseq.extendable (r + 1) hr b b' (b (Fin.last q)) (b' (Fin.last q)) w₁ hext with
      ⟨w₁', hw₁'⟩
    have hdup := hseq.shufflable ⟨r + 1, by omega⟩ _ _ (dupRightMap q) hw₁'
    rw [snoc2_comp_dupRightMap, snoc2_comp_dupRightMap] at hdup
    rcases hseq.extendable r (by omega) b b' w₁ w₁' w₂ hdup with ⟨w₂', hw₂'⟩
    exact ⟨w₁', w₂', hw₂'⟩
  -- Each 2D slice `ψ_b` satisfies equality-compatibility, converse-equivalence, and `IsBooleanMultStep`
  let slice (b : Fin (q + 1) → V) (s : Fin (m + 1)) : V × V → C s :=
    fun xy => χ s (snoc2 b xy.1 xy.2)
  have hslice_eq : ∀ (b : Fin (q + 1) → V) (s : Fin (m + 1)),
      IsEqualityCompatible2 (slice b s) := by
    intro b s u x y h
    have heq := hseq.eqCompat s (snoc2 b u u) (snoc2 b x y) (coordL (q + 1)) (coordR (q + 1)) h
    simpa using heq
  have hslice_conv : ∀ (b : Fin (q + 1) → V) (s : Fin (m + 1)),
      IsConverseEquiv2 (slice b s) := by
    intro b s u v x y h
    have hsh := hseq.shufflable s (snoc2 b u v) (snoc2 b x y) (swapLastTwo (q + 1)) h
    simpa [slice, snoc2_comp_swapLastTwo] using hsh
  -- Indicators for `bar` splits and `slice b` splits
  let χbar (s : Fin (m + 1)) : (Fin (q + 1) → V) → C s := fun b => χ s (extTuple b)
  let isBarSplit : ℕ → Bool := fun s =>
    if hs : s + 1 ≤ m then
      decide (∃ b b' : Fin (q + 1) → V,
        χbar ⟨s, by omega⟩ b = χbar ⟨s, by omega⟩ b' ∧
        χbar ⟨s + 1, by omega⟩ b ≠ χbar ⟨s + 1, by omega⟩ b')
    else false
  let isSliceSplit (b : Fin (q + 1) → V) : ℕ → Bool := fun t =>
    if ht : t + 1 ≤ m then
      decide (∃ p1 p2 : V × V,
        slice b ⟨t, by omega⟩ p1 = slice b ⟨t, by omega⟩ p2 ∧
        slice b ⟨t + 1, by omega⟩ p1 ≠ slice b ⟨t + 1, by omega⟩ p2)
    else false
  -- Bound `isBarSplit` count by `|V| ^ (q + 1) - 1`
  have hbar_count :
      ((List.range m).filter isBarSplit).length ≤ (Fintype.card V) ^ (q + 1) - 1 := by
    have href_bar : ∀ t : ℕ, (ht : t + 1 ≤ m) → ∀ b₁ b₂ : Fin (q + 1) → V,
        χbar ⟨t + 1, by omega⟩ b₁ = χbar ⟨t + 1, by omega⟩ b₂ →
        χbar ⟨t, by omega⟩ b₁ = χbar ⟨t, by omega⟩ b₂ :=
      fun t ht b₁ b₂ h => (hseq.strictStep t ht).1 _ _ h
    have hle := @factor_split_count_le (Fin (q + 1) → V) _
      ⟨fun _ => Classical.choice hV_ne⟩ m C χbar href_bar
    simpa [isBarSplit, Fintype.card_pi] using hle
  -- Bound each `isSliceSplit b` count by `15 * |V| ^ 2 / Nat.log 2 |V|`
  have hslice_count : ∀ b : Fin (q + 1) → V,
      ((List.range m).filter (isSliceSplit b)).length ≤
        15 * (Fintype.card V) ^ 2 / Nat.log 2 (Fintype.card V) := by
    intro b
    refine split_steps_le_boolean_two_refinement (slice b)
      (hslice_eq b) (hslice_conv b) (hseq.sliceBool b)
      ((List.range m).filter (isSliceSplit b))
      (List.Pairwise.filter _ List.pairwise_lt_range)
      (fun t ht => List.mem_range.mp (List.mem_filter.mp ht).1)
      (fun t ht => ?_) hn
    have hsp := (List.mem_filter.mp ht).2
    have htm : t < m := List.mem_range.mp (List.mem_filter.mp ht).1
    have ht1 : t + 1 ≤ m := by omega
    dsimp [isSliceSplit] at hsp
    rw [dite_eq_left_of_eq_true (eq_true ht1), decide_eq_true_iff] at hsp
    rcases hsp with ⟨p1, p2, h1, h2⟩
    exact ⟨ht1, p1, p2, h1, h2⟩
  -- Cover `Finset.range m` by `Cover_bar ∪ S_rep.biUnion ...`
  let S_bar : Finset ℕ := ((List.range m).filter isBarSplit).toFinset
  let Cover_bar : Finset ℕ :=
    ({m - 2, m - 1} : Finset ℕ) ∪ S_bar.biUnion (fun s => ({s - 2, s - 1, s} : Finset ℕ))
  let Cover_slices : Finset ℕ :=
    S_rep.biUnion (fun b => ((List.range m).filter (isSliceSplit b)).toFinset)
  have hcover : Finset.range m ⊆ Cover_bar ∪ Cover_slices := by
    intro t ht
    have htm : t < m := Finset.mem_range.mp ht
    by_cases ht3 : m < t + 3
    · have : t = m - 2 ∨ t = m - 1 := by omega
      rcases this with rfl | rfl <;> exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp))
    · have ht3' : t + 3 ≤ m := by omega
      by_cases hex_sl : ∃ b : Fin (q + 1) → V, isSliceSplit b t = true
      · rcases hex_sl with ⟨b, hb_sp⟩
        rcases hex_rep b with ⟨b', hb'_mem, ⟨τ₁, hτ₁⟩, ⟨τ₂, hτ₂⟩⟩
        have ht1 : t + 1 ≤ m := by omega
        dsimp [isSliceSplit] at hb_sp
        rw [dite_eq_left_of_eq_true (eq_true ht1), decide_eq_true_iff] at hb_sp
        rcases hb_sp with ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩, hsame, hdiff⟩
        have hsame' : slice b' ⟨t, by omega⟩ (x₁, y₁) = slice b' ⟨t, by omega⟩ (x₂, y₂) := by
          have hsh := hseq.shufflable ⟨t, by omega⟩ _ _ (liftPrefixMap τ₁) hsame
          simpa [slice, snoc2_comp_liftPrefixMap, ← hτ₁] using hsh
        have hdiff' : slice b' ⟨t + 1, by omega⟩ (x₁, y₁) ≠
            slice b' ⟨t + 1, by omega⟩ (x₂, y₂) := by
          intro heq'
          have hsh := hseq.shufflable ⟨t + 1, by omega⟩ _ _ (liftPrefixMap τ₂) heq'
          rw [snoc2_comp_liftPrefixMap, snoc2_comp_liftPrefixMap, ← hτ₂] at hsh
          exact hdiff hsh
        have hb'_sp : isSliceSplit b' t = true := by
          dsimp [isSliceSplit]
          rw [dite_eq_left_of_eq_true (eq_true ht1), decide_eq_true_iff]
          exact ⟨(x₁, y₁), (x₂, y₂), hsame', hdiff'⟩
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨b', hb'_mem, ?_⟩)
        exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_range.mpr htm, hb'_sp⟩)
      · -- No slice splits at `t → t + 1`; hence `χbar` splits between `t` and `t + 3`
        rcases (hseq.strictStep t (by omega)).2 with ⟨u, u', h_ut, h_ut1⟩
        let b := Fin.init (Fin.init u)
        let w₁ := u (coordL (q + 1))
        let w₂ := u (coordR (q + 1))
        let b' := Fin.init (Fin.init u')
        let w₁' := u' (coordL (q + 1))
        let w₂' := u' (coordR (q + 1))
        have hu_eq : snoc2 b w₁ w₂ = u := snoc2_decompose u
        have hu'_eq : snoc2 b' w₁' w₂' = u' := snoc2_decompose u'
        have hbar_same : χbar ⟨t, by omega⟩ b = χbar ⟨t, by omega⟩ b' := by
          have h1 : χ ⟨t, by omega⟩ (snoc2 b w₁ w₂) = χ ⟨t, by omega⟩ (snoc2 b' w₁' w₂') := by
            rw [hu_eq, hu'_eq]; exact h_ut
          have hsh := hseq.shufflable ⟨t, by omega⟩ _ _ (projExtMap q) h1
          simpa [χbar, snoc2_comp_projExtMap] using hsh
        have hbar_diff3 : χbar ⟨t + 3, by omega⟩ b ≠ χbar ⟨t + 3, by omega⟩ b' := by
          intro hbar3
          rcases hclaim1 (t + 1) ht3' b b' hbar3 w₁ w₂ with ⟨z₁', z₂', hz⟩
          have hzt : χ ⟨t, by omega⟩ (snoc2 b' z₁' z₂') = χ ⟨t, by omega⟩ (snoc2 b' w₁' w₂') := by
            have hprev := (hseq.strictStep t (by omega)).1 _ _ hz.symm
            have h_ut' : χ ⟨t, by omega⟩ (snoc2 b w₁ w₂) = χ ⟨t, by omega⟩ (snoc2 b' w₁' w₂') := by
              rw [hu_eq, hu'_eq]; exact h_ut
            exact hprev.trans h_ut'
          have hno_b' : isSliceSplit b' t = false := by
            cases hval : isSliceSplit b' t
            · rfl
            · exact False.elim (hex_sl ⟨b', hval⟩)
          dsimp [isSliceSplit] at hno_b'
          rw [dite_eq_left_of_eq_true (eq_true (by omega : t + 1 ≤ m)), decide_eq_false_iff_not] at hno_b'
          have hz1 : χ ⟨t + 1, by omega⟩ (snoc2 b' z₁' z₂') =
              χ ⟨t + 1, by omega⟩ (snoc2 b' w₁' w₂') := by
            by_contra hne_z
            exact hno_b' ⟨(z₁', z₂'), (w₁', w₂'), hzt, hne_z⟩
          have hcontra : χ ⟨t + 1, by omega⟩ u = χ ⟨t + 1, by omega⟩ u' := by
            rw [← hu_eq, ← hu'_eq]
            exact hz.trans hz1
          exact h_ut1 hcontra
        -- Therefore `χbar` splits at `t`, `t + 1`, or `t + 2`
        have hex_bar :
            isBarSplit t = true ∨ isBarSplit (t + 1) = true ∨ isBarSplit (t + 2) = true := by
          by_contra hnone
          push Not at hnone
          have hnot0 : isBarSplit t = false := Bool.eq_false_iff.mpr hnone.1
          have hnot1 : isBarSplit (t + 1) = false := Bool.eq_false_iff.mpr hnone.2.1
          have hnot2 : isBarSplit (t + 2) = false := Bool.eq_false_iff.mpr hnone.2.2
          have hstep_eq : ∀ s : ℕ, (hs : s + 1 ≤ m) → isBarSplit s = false →
              χbar ⟨s, by omega⟩ b = χbar ⟨s, by omega⟩ b' →
              χbar ⟨s + 1, by omega⟩ b = χbar ⟨s + 1, by omega⟩ b' := by
            intro s hs hsf heq_s
            dsimp [isBarSplit] at hsf
            rw [dite_eq_left_of_eq_true (eq_true hs), decide_eq_false_iff_not] at hsf
            by_contra hne_s
            exact hsf ⟨b, b', heq_s, hne_s⟩
          have h1 := hstep_eq t (by omega) hnot0 hbar_same
          have h2 := hstep_eq (t + 1) (by omega) hnot1 h1
          have h3 := hstep_eq (t + 2) ht3' hnot2 h2
          exact hbar_diff3 h3
        have hmem_bar : ∀ s : ℕ, s < m → isBarSplit s = true → s ∈ S_bar :=
          fun s hsm hs => List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_range.mpr hsm, hs⟩)
        refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
        rcases hex_bar with hs0 | hs1 | hs2
        · exact Finset.mem_biUnion.mpr ⟨t, hmem_bar t htm hs0, by simp⟩
        · exact Finset.mem_biUnion.mpr ⟨t + 1, hmem_bar (t + 1) (by omega) hs1, by simp⟩
        · refine Finset.mem_biUnion.mpr ⟨t + 2, hmem_bar (t + 2) (by omega) hs2, ?_⟩
          simp
  -- Cardinality bound on `Cover_bar` and `Cover_slices`
  have hpow_pos : 1 ≤ (Fintype.card V) ^ (q + 1) :=
    Nat.one_le_pow (q + 1) (Fintype.card V) (by omega)
  have hCover_bar_card : Cover_bar.card ≤ 3 * (Fintype.card V) ^ (q + 1) := by
    have hc1 : ({m - 2, m - 1} : Finset ℕ).card ≤ 2 :=
      le_trans (Finset.card_insert_le _ _) (by simp)
    have hSbar_le : S_bar.card ≤ (Fintype.card V) ^ (q + 1) - 1 :=
      le_trans (List.toFinset_card_le _) hbar_count
    have hc2 : (S_bar.biUnion (fun s => ({s - 2, s - 1, s} : Finset ℕ))).card ≤ 3 * S_bar.card := by
      calc (S_bar.biUnion (fun s => ({s - 2, s - 1, s} : Finset ℕ))).card
        _ ≤ S_bar.sum (fun s => ({s - 2, s - 1, s} : Finset ℕ).card) := Finset.card_biUnion_le
        _ ≤ S_bar.sum (fun _ => 3) := Finset.sum_le_sum (fun _ _ =>
            le_trans (Finset.card_insert_le _ _)
              (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (by simp))))
        _ = 3 * S_bar.card := by simp [Nat.mul_comm]
    calc Cover_bar.card
      _ ≤ ({m - 2, m - 1} : Finset ℕ).card +
            (S_bar.biUnion (fun s => ({s - 2, s - 1, s} : Finset ℕ))).card :=
          Finset.card_union_le _ _
      _ ≤ 2 + 3 * S_bar.card := Nat.add_le_add hc1 hc2
      _ ≤ 2 + 3 * ((Fintype.card V) ^ (q + 1) - 1) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left 3 hSbar_le) 2
      _ ≤ 3 * (Fintype.card V) ^ (q + 1) :=
          (fun (k : ℕ) (_ : 1 ≤ k) => (by omega : 2 + 3 * (k - 1) ≤ 3 * k)) _ hpow_pos
  have hCover_slices_card :
      Cover_slices.card ≤
        S_rep.card * (15 * (Fintype.card V) ^ 2 / Nat.log 2 (Fintype.card V)) := by
    calc Cover_slices.card
      _ ≤ S_rep.sum (fun b => ((List.range m).filter (isSliceSplit b)).toFinset.card) :=
          Finset.card_biUnion_le
      _ ≤ S_rep.sum (fun _ => 15 * (Fintype.card V) ^ 2 / Nat.log 2 (Fintype.card V)) :=
          Finset.sum_le_sum (fun b _ => le_trans (List.toFinset_card_le _) (hslice_count b))
      _ = S_rep.card * (15 * (Fintype.card V) ^ 2 / Nat.log 2 (Fintype.card V)) := by simp
  refine ⟨S_rep, hS_card_sum, ?_⟩
  calc m
    _ = (Finset.range m).card := (Finset.card_range m).symm
    _ ≤ (Cover_bar ∪ Cover_slices).card := Finset.card_le_card hcover
    _ ≤ Cover_bar.card + Cover_slices.card := Finset.card_union_le _ _
    _ ≤ 3 * (Fintype.card V) ^ (q + 1) +
          S_rep.card * (15 * (Fintype.card V) ^ 2 / Nat.log 2 (Fintype.card V)) :=
        Nat.add_le_add hCover_bar_card hCover_slices_card

/-- Uniform all-`n` length bound `m ≤ 18 * n ^ (q + 3) / Nat.log 2 n` (`n = |V| ≥ 2`) for any
extendable Boolean `(q + 3)`-refinement sequence (`d = q + 3 ≥ 3`). -/
theorem extendable_boolean_seq_length_le_uniform {V : Type} [Fintype V]
    {q m : ℕ} {C : Fin (m + 1) → Type}
    (χ : (s : Fin (m + 1)) → (Fin (q + 3) → V) → C s)
    (hseq : IsExtendableBooleanSeq (p := q + 1) χ)
    (hn : 2 ≤ Fintype.card V) :
    m ≤ 18 * (Fintype.card V) ^ (q + 3) / Nat.log 2 (Fintype.card V) := by
  let n := Fintype.card V
  let L := Nat.log 2 n
  have hL_pos : 0 < L := Nat.log_pos (by decide : 1 < 2) hn
  rcases extendable_seq_master_bound χ hseq hn with ⟨S_rep, _, hm_le⟩
  have hS_univ : S_rep.card ≤ n ^ (q + 1) := by
    calc S_rep.card
      _ ≤ Fintype.card (Fin (q + 1) → V) := Finset.card_le_univ S_rep
      _ = n ^ (q + 1) := by simp [n, Fintype.card_pi]
  rw [Nat.le_div_iff_mul_le hL_pos]
  have hL_le_n2 : L ≤ n ^ 2 := by
    have hL_le_n : L ≤ n :=
      le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.pow_log_le_self 2 (by dsimp [n]; omega))
    have hn_le_n2 : n ≤ n ^ 2 := by
      rw [sq]
      exact Nat.le_mul_of_pos_right n (by dsimp [n]; omega)
    exact le_trans hL_le_n hn_le_n2
  have hterm1 : 3 * n ^ (q + 1) * L ≤ 3 * n ^ (q + 3) := by
    calc 3 * n ^ (q + 1) * L
      _ ≤ 3 * n ^ (q + 1) * n ^ 2 := Nat.mul_le_mul_left _ hL_le_n2
      _ = 3 * (n ^ (q + 1) * n ^ 2) := by rw [Nat.mul_assoc]
      _ = 3 * n ^ (q + 3) := by rw [← pow_add]
  have hterm2 : S_rep.card * (15 * n ^ 2 / L) * L ≤ 15 * n ^ (q + 3) := by
    calc S_rep.card * (15 * n ^ 2 / L) * L
      _ = S_rep.card * ((15 * n ^ 2 / L) * L) := by rw [Nat.mul_assoc]
      _ ≤ S_rep.card * (15 * n ^ 2) := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
      _ ≤ n ^ (q + 1) * (15 * n ^ 2) := Nat.mul_le_mul_right _ hS_univ
      _ = 15 * (n ^ (q + 1) * n ^ 2) := by
          simp only [Nat.mul_assoc, Nat.mul_comm]
      _ = 15 * n ^ (q + 3) := by rw [← pow_add]
  calc m * L
    _ ≤ (3 * n ^ (q + 1) + S_rep.card * (15 * n ^ 2 / L)) * L :=
        Nat.mul_le_mul_right L hm_le
    _ = 3 * n ^ (q + 1) * L + S_rep.card * (15 * n ^ 2 / L) * L := Nat.add_mul ..
    _ ≤ 3 * n ^ (q + 3) + 15 * n ^ (q + 3) := Nat.add_le_add hterm1 hterm2
    _ = 18 * n ^ (q + 3) := by rw [← Nat.add_mul]

/-- Factorial-divided length bound
`m ≤ 3 * n ^ (q + 1) + 30 * n ^ (q + 3) / ((q + 1)! * Nat.log 2 n)` (`q + 1 ≤ n`, `2 ≤ n`)
for any extendable Boolean `(q + 3)`-refinement sequence. -/
theorem extendable_boolean_seq_length_le_factorial {V : Type} [Fintype V]
    {q m : ℕ} {C : Fin (m + 1) → Type}
    (χ : (s : Fin (m + 1)) → (Fin (q + 3) → V) → C s)
    (hseq : IsExtendableBooleanSeq (p := q + 1) χ)
    (hn : 2 ≤ Fintype.card V)
    (hqn : q + 1 ≤ Fintype.card V) :
    m ≤ 3 * (Fintype.card V) ^ (q + 1) +
      30 * (Fintype.card V) ^ (q + 3) / ((q + 1).factorial * Nat.log 2 (Fintype.card V)) := by
  let n := Fintype.card V
  let L := Nat.log 2 n
  have hL_pos : 0 < L := Nat.log_pos (by decide : 1 < 2) hn
  have hfact_pos : 0 < (q + 1).factorial := Nat.factorial_pos (q + 1)
  rcases extendable_seq_master_bound χ hseq hn with ⟨S_rep, hS_sum, hm_le⟩
  have hfact_S : (q + 1).factorial * S_rep.card ≤ 2 * n ^ (q + 1) := by
    calc (q + 1).factorial * S_rep.card
      _ ≤ (q + 1).factorial * (Finset.Icc 1 (q + 1)).sum (fun j => n.choose j) :=
          Nat.mul_le_mul_left _ hS_sum
      _ ≤ 2 * n ^ (q + 1) := factorial_mul_sum_choose_le (by omega) hqn
  have hsecond :
      S_rep.card * (15 * n ^ 2 / L) ≤ 30 * n ^ (q + 3) / ((q + 1).factorial * L) := by
    rw [Nat.le_div_iff_mul_le (Nat.mul_pos hfact_pos hL_pos)]
    calc S_rep.card * (15 * n ^ 2 / L) * ((q + 1).factorial * L)
      _ = ((q + 1).factorial * S_rep.card) * ((15 * n ^ 2 / L) * L) := by
          simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      _ ≤ (2 * n ^ (q + 1)) * (15 * n ^ 2) :=
          Nat.mul_le_mul hfact_S (Nat.div_mul_le_self _ _)
      _ = 30 * (n ^ (q + 1) * n ^ 2) := by
          calc (2 * n ^ (q + 1)) * (15 * n ^ 2)
            _ = (2 * 15) * (n ^ (q + 1) * n ^ 2) := by
                simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
            _ = 30 * (n ^ (q + 1) * n ^ 2) := rfl
      _ = 30 * n ^ (q + 3) := by rw [← pow_add]
  exact le_trans hm_le (Nat.add_le_add_left hsecond _)

end AbstractHigherDim

/-! ## Verification of Count-Free `d`-WL (`cfwlColor`) and Stabilization (`d ≥ 3`) -/

section WLInstantiation

/-- `cfwlBase` projects an augmented round-`r` count-free WL color back to its round-`0` atomic
type. -/
def cfwlBase {σ : RelSignature} {d : ℕ} : {r : ℕ} → CFWLColor σ d r → AtomicType σ d
  | 0, c => c
  | _ + 1, c => cfwlBase c.1

@[simp]
lemma cfwlBase_cfwlColor {σ : RelSignature} {V : Type} [Fintype V] [DecidableEq V]
    (A : RelStructure σ V) (d r : ℕ) (v : Fin d → V) :
    cfwlBase (cfwlColor A d r v) = atomicTypeOf A v := by
  induction r with
  | zero => rfl
  | succ _ ih => exact ih

lemma atomicTypeOf_eqCompat {σ : RelSignature} {V : Type} [DecidableEq V]
    (A : RelStructure σ V) {m : ℕ} {u v : Fin m → V}
    (h : atomicTypeOf A u = atomicTypeOf A v) (i j : Fin m) (hij : u i = u j) :
    v i = v j := by
  have h1 : (atomicTypeOf A u).1 i j = (atomicTypeOf A v).1 i j := by rw [h]
  dsimp [atomicTypeOf] at h1
  have ht : decide (u i = u j) = true := decide_eq_true hij
  rw [ht] at h1
  exact of_decide_eq_true h1.symm

lemma atomicTypeOf_shufflable {σ : RelSignature} {V : Type} [DecidableEq V]
    (A : RelStructure σ V) {m m' : ℕ} {u v : Fin m → V} (τ : Fin m' → Fin m)
    (h : atomicTypeOf A u = atomicTypeOf A v) :
    atomicTypeOf A (u ∘ τ) = atomicTypeOf A (v ∘ τ) := by
  have h1 : (atomicTypeOf A u).1 = (atomicTypeOf A v).1 := congrArg Prod.fst h
  have h2 : (atomicTypeOf A u).2 = (atomicTypeOf A v).2 := congrArg Prod.snd h
  apply Prod.ext
  · funext i j
    exact congrFun (congrFun h1 (τ i)) (τ j)
  · funext R args
    exact congrFun (congrFun h2 R) (τ ∘ args)

private lemma not_injective_exists_unused {d : ℕ} {σ_map : Fin d → Fin d}
    (hnot : ¬ Function.Injective σ_map) :
    ∃ j₀ : Fin d, ∀ m : Fin d, σ_map m ≠ j₀ := by
  by_contra hall
  push Not at hall
  have himg : (Finset.univ : Finset (Fin d)).image σ_map = Finset.univ := by
    ext j
    simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    exact hall j
  have hcard : ((Finset.univ : Finset (Fin d)).image σ_map).card =
      (Finset.univ : Finset (Fin d)).card := by rw [himg]
  have hinj := Finset.injOn_of_card_image_eq hcard
  exact hnot (fun a b hab => hinj (Finset.mem_univ a) (Finset.mem_univ b) hab)

private lemma update_comp_of_injective {V : Type} {d : ℕ} (u : Fin d → V)
    {σ_map : Fin d → Fin d} (hinj : Function.Injective σ_map) (i : Fin d) (w : V) :
    Function.update (u ∘ σ_map) i w = (Function.update u (σ_map i) w) ∘ σ_map := by
  funext m
  by_cases hmi : m = i
  · subst hmi; simp
  · have hne : σ_map m ≠ σ_map i := fun h => hmi (hinj h)
    simp [Function.update_of_ne hmi, Function.update_of_ne hne]

private lemma update_comp_of_unused {V : Type} {d : ℕ} (u : Fin d → V)
    (σ_map : Fin d → Fin d) {j₀ : Fin d} (hunused : ∀ m : Fin d, σ_map m ≠ j₀)
    (i : Fin d) (w : V) :
    Function.update (u ∘ σ_map) i w =
      (Function.update u j₀ w) ∘ (Function.update σ_map i j₀) := by
  funext m
  by_cases hmi : m = i
  · subst hmi; simp
  · simp [Function.update_of_ne hmi, Function.update_of_ne (hunused m)]

private def liftSnocMap {d : ℕ} (σ_map : Fin d → Fin d) : Fin (d + 1) → Fin (d + 1) :=
  Fin.lastCases (Fin.last d) (fun i => (σ_map i).castSucc)

private lemma snoc_comp_liftSnocMap {V : Type} {d : ℕ} (u : Fin d → V)
    (σ_map : Fin d → Fin d) (w : V) :
    (Fin.snoc u w) ∘ liftSnocMap σ_map = Fin.snoc (u ∘ σ_map) w := by
  funext k
  refine Fin.lastCases ?_ (fun i => ?_) k <;> simp [liftSnocMap]

lemma cfwlColor_refines {σ : RelSignature} {V : Type} [Fintype V] [DecidableEq V]
    (A : RelStructure σ V) (d r : ℕ) {u v : Fin d → V}
    (h : cfwlColor A d (r + 1) u = cfwlColor A d (r + 1) v) :
    cfwlColor A d r u = cfwlColor A d r v :=
  congrArg Prod.fst h

lemma cfwlColor_eqCompat {σ : RelSignature} {V : Type} [Fintype V] [DecidableEq V]
    (A : RelStructure σ V) (d r : ℕ) (u v : Fin d → V) (i j : Fin d)
    (h : cfwlColor A d r u = cfwlColor A d r v) (hij : u i = u j) :
    v i = v j := by
  have h0 : atomicTypeOf A u = atomicTypeOf A v := by
    rw [← cfwlBase_cfwlColor A d r u, ← cfwlBase_cfwlColor A d r v, h]
  exact atomicTypeOf_eqCompat A h0 i j hij

lemma cfwlColor_shufflable {σ : RelSignature} {V : Type} [Fintype V] [DecidableEq V]
    (A : RelStructure σ V) (d : ℕ) :
    ∀ (r : ℕ) (u v : Fin d → V) (σ_map : Fin d → Fin d),
      cfwlColor A d r u = cfwlColor A d r v →
        cfwlColor A d r (u ∘ σ_map) = cfwlColor A d r (v ∘ σ_map)
  | 0, u, v, σ_map, h => atomicTypeOf_shufflable A σ_map h
  | r + 1, u, v, σ_map, h => by
    have h1 : cfwlColor A d r (u ∘ σ_map) = cfwlColor A d r (v ∘ σ_map) :=
      cfwlColor_shufflable A d r u v σ_map (congrArg Prod.fst h)
    have hset :
        Finset.univ.image (fun w : V =>
            (atomicTypeOf A (Fin.snoc u w), fun i : Fin d => cfwlColor A d r (Function.update u i w))) =
          Finset.univ.image (fun w : V =>
            (atomicTypeOf A (Fin.snoc v w), fun i : Fin d => cfwlColor A d r (Function.update v i w))) :=
      congrArg Prod.snd h
    have htrans : ∀ (u₁ u₂ : Fin d → V),
        Finset.univ.image (fun w : V =>
            (atomicTypeOf A (Fin.snoc u₁ w), fun i : Fin d => cfwlColor A d r (Function.update u₁ i w))) ⊆
          Finset.univ.image (fun w : V =>
            (atomicTypeOf A (Fin.snoc u₂ w), fun i : Fin d => cfwlColor A d r (Function.update u₂ i w))) →
        Finset.univ.image (fun w : V =>
            (atomicTypeOf A (Fin.snoc (u₁ ∘ σ_map) w),
              fun i : Fin d => cfwlColor A d r (Function.update (u₁ ∘ σ_map) i w))) ⊆
          Finset.univ.image (fun w : V =>
            (atomicTypeOf A (Fin.snoc (u₂ ∘ σ_map) w),
              fun i : Fin d => cfwlColor A d r (Function.update (u₂ ∘ σ_map) i w))) := by
      intro u₁ u₂ hsub x hx
      rcases Finset.mem_image.mp hx with ⟨w, _, rfl⟩
      have hmem := hsub (Finset.mem_image_of_mem _ (Finset.mem_univ w))
      rcases Finset.mem_image.mp hmem with ⟨w', _, hw'⟩
      have hatom : atomicTypeOf A (Fin.snoc u₂ w') = atomicTypeOf A (Fin.snoc u₁ w) :=
        congrArg Prod.fst hw'
      have hupd : ∀ j : Fin d,
          cfwlColor A d r (Function.update u₂ j w') = cfwlColor A d r (Function.update u₁ j w) :=
        fun j => congrFun (congrArg Prod.snd hw') j
      refine Finset.mem_image.mpr ⟨w', Finset.mem_univ w', ?_⟩
      apply Prod.ext
      · dsimp only
        rw [← snoc_comp_liftSnocMap u₂ σ_map w', ← snoc_comp_liftSnocMap u₁ σ_map w]
        exact atomicTypeOf_shufflable A (liftSnocMap σ_map) hatom
      · dsimp only
        funext i
        by_cases hinj : Function.Injective σ_map
        · rw [update_comp_of_injective u₂ hinj i w', update_comp_of_injective u₁ hinj i w]
          exact cfwlColor_shufflable A d r _ _ σ_map (hupd (σ_map i))
        · rcases not_injective_exists_unused hinj with ⟨j₀, hj₀⟩
          rw [update_comp_of_unused u₂ σ_map hj₀ i w', update_comp_of_unused u₁ σ_map hj₀ i w]
          exact cfwlColor_shufflable A d r _ _ (Function.update σ_map i j₀) (hupd j₀)
    apply Prod.ext h1
    exact Finset.Subset.antisymm
      (htrans u v (Finset.subset_of_eq hset))
      (htrans v u (Finset.subset_of_eq hset.symm))

lemma cfwlColor_sliceBool {σ : RelSignature} {V : Type} [Fintype V] [DecidableEq V]
    (A : RelStructure σ V) {p : ℕ} (b : Fin p → V) (r : ℕ) :
    IsBooleanMultStep
      (fun xy : V × V => cfwlColor A (p + 2) r (snoc2 b xy.1 xy.2))
      (fun xy : V × V => cfwlColor A (p + 2) (r + 1) (snoc2 b xy.1 xy.2)) := by
  refine ⟨fun _ _ h => congrArg Prod.fst h, ?_⟩
  intro u v u' v' w heq
  have hset :
      Finset.univ.image (fun w_0 : V =>
          (atomicTypeOf A (Fin.snoc (snoc2 b u v) w_0),
            fun i : Fin (p + 2) => cfwlColor A (p + 2) r (Function.update (snoc2 b u v) i w_0))) =
        Finset.univ.image (fun w' : V =>
          (atomicTypeOf A (Fin.snoc (snoc2 b u' v') w'),
            fun i : Fin (p + 2) => cfwlColor A (p + 2) r (Function.update (snoc2 b u' v') i w'))) :=
    congrArg Prod.snd heq
  have hmem :
      (atomicTypeOf A (Fin.snoc (snoc2 b u v) w),
        fun i : Fin (p + 2) => cfwlColor A (p + 2) r (Function.update (snoc2 b u v) i w)) ∈
        Finset.univ.image (fun w' : V =>
          (atomicTypeOf A (Fin.snoc (snoc2 b u' v') w'),
            fun i : Fin (p + 2) => cfwlColor A (p + 2) r (Function.update (snoc2 b u' v') i w'))) := by
    rw [← hset]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ w)
  rcases Finset.mem_image.mp hmem with ⟨w', _, hw'⟩
  have hfn := congrArg Prod.snd hw'
  refine ⟨w', ?_, ?_⟩
  · have hR := (congrFun hfn (coordR p)).symm
    simpa [update_snoc2_coordR] using hR
  · have hL := (congrFun hfn (coordL p)).symm
    simpa [update_snoc2_coordL] using hL

lemma cfwlColor_extendable {σ : RelSignature} {V : Type} [Fintype V] [DecidableEq V]
    (A : RelStructure σ V) {p : ℕ} (r : ℕ) (b b' : Fin p → V) (x x' y : V)
    (h : cfwlColor A (p + 2) (r + 1) (snoc2 b x x) =
         cfwlColor A (p + 2) (r + 1) (snoc2 b' x' x')) :
    ∃ y' : V,
      cfwlColor A (p + 2) r (snoc2 b x y) = cfwlColor A (p + 2) r (snoc2 b' x' y') := by
  have hset :
      Finset.univ.image (fun y_0 : V =>
          (atomicTypeOf A (Fin.snoc (snoc2 b x x) y_0),
            fun i : Fin (p + 2) => cfwlColor A (p + 2) r (Function.update (snoc2 b x x) i y_0))) =
        Finset.univ.image (fun y' : V =>
          (atomicTypeOf A (Fin.snoc (snoc2 b' x' x') y'),
            fun i : Fin (p + 2) => cfwlColor A (p + 2) r (Function.update (snoc2 b' x' x') i y'))) :=
    congrArg Prod.snd h
  have hmem :
      (atomicTypeOf A (Fin.snoc (snoc2 b x x) y),
        fun i : Fin (p + 2) => cfwlColor A (p + 2) r (Function.update (snoc2 b x x) i y)) ∈
        Finset.univ.image (fun y' : V =>
          (atomicTypeOf A (Fin.snoc (snoc2 b' x' x') y'),
            fun i : Fin (p + 2) => cfwlColor A (p + 2) r (Function.update (snoc2 b' x' x') i y'))) := by
    rw [← hset]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ y)
  rcases Finset.mem_image.mp hmem with ⟨y', _, hy'⟩
  refine ⟨y', ?_⟩
  have hR := (congrFun (congrArg Prod.snd hy') (coordR p)).symm
  simpa [update_snoc2_coordR] using hR

/-- Once augmented count-free `d`-WL stabilizes at round `r`, it remains stabilized at `r + 1`. -/
lemma cfwlStabilizesAt_succ {σ : RelSignature} {V : Type} [Fintype V] [DecidableEq V]
    (A : RelStructure σ V) (d r : ℕ) (hstab : CFWLStabilizesAt A d r) :
    CFWLStabilizesAt A d (r + 1) := by
  intro u v huv
  have hset := congrArg Prod.snd huv
  have htrans : ∀ (u₁ u₂ : Fin d → V),
      Finset.univ.image (fun w : V =>
          (atomicTypeOf A (Fin.snoc u₁ w), fun i : Fin d => cfwlColor A d r (Function.update u₁ i w))) ⊆
        Finset.univ.image (fun w : V =>
          (atomicTypeOf A (Fin.snoc u₂ w), fun i : Fin d => cfwlColor A d r (Function.update u₂ i w))) →
      Finset.univ.image (fun w : V =>
          (atomicTypeOf A (Fin.snoc u₁ w),
            fun i : Fin d => cfwlColor A d (r + 1) (Function.update u₁ i w))) ⊆
        Finset.univ.image (fun w : V =>
          (atomicTypeOf A (Fin.snoc u₂ w),
            fun i : Fin d => cfwlColor A d (r + 1) (Function.update u₂ i w))) := by
    intro u₁ u₂ hsub x hx
    rcases Finset.mem_image.mp hx with ⟨w, _, rfl⟩
    rcases Finset.mem_image.mp (hsub (Finset.mem_image_of_mem _ (Finset.mem_univ w))) with
      ⟨w', _, hw'⟩
    refine Finset.mem_image.mpr ⟨w', Finset.mem_univ w', ?_⟩
    refine Prod.ext (by simpa using congrArg Prod.fst hw') ?_
    dsimp only
    funext i
    exact hstab _ _ (congrFun (congrArg Prod.snd hw') i)
  exact Prod.ext huv (Finset.Subset.antisymm
    (htrans u v (Finset.subset_of_eq hset))
    (htrans v u (Finset.subset_of_eq hset.symm)))

lemma cfwlStabilizesAt_mono {σ : RelSignature} {V : Type} [Fintype V] [DecidableEq V]
    (A : RelStructure σ V) (d : ℕ) {r₁ r₂ : ℕ} (hle : r₁ ≤ r₂)
    (hstab : CFWLStabilizesAt A d r₁) :
    CFWLStabilizesAt A d r₂ := by
  induction r₂ with
  | zero =>
    have : r₁ = 0 := by omega
    subst this; exact hstab
  | succ r₂ ih =>
    by_cases hle' : r₁ ≤ r₂
    · exact cfwlStabilizesAt_succ A d r₂ (ih hle')
    · have : r₁ = r₂ + 1 := by omega
      subst this; exact hstab

private lemma cfwl_isExtendableSeq_if_not_stab
    {σ : RelSignature} {V : Type} [Fintype V] [DecidableEq V]
    (A : RelStructure σ V) (p B : ℕ)
    (hnot : ∀ r ≤ B, ¬ CFWLStabilizesAt A (p + 2) r) :
    IsExtendableBooleanSeq (p := p) (m := B + 1)
      (C := fun s => CFWLColor σ (p + 2) s.1)
      (fun s => cfwlColor A (p + 2) s.1) := by
  refine
    { eqCompat := fun s u v i j h hij => cfwlColor_eqCompat A (p + 2) s.1 u v i j h hij
      shufflable := fun s u v σ_map h => cfwlColor_shufflable A (p + 2) s.1 u v σ_map h
      strictStep := fun t ht => ?_
      sliceBool := fun b t _ => cfwlColor_sliceBool A b t
      extendable := fun t _ b b' x x' y h => cfwlColor_extendable A t b b' x x' y h }
  refine ⟨fun u v h => cfwlColor_refines A (p + 2) t h, ?_⟩
  have hns := hnot t (by omega)
  dsimp [CFWLStabilizesAt] at hns
  push Not at hns
  exact hns

/-- **Uniform Count-Free `d`-WL Stabilization Bound (`d ≥ 3`, `n ≥ 2`)**:
For `d ≥ 3` and `n = |V| ≥ 2`, `(d + 1)`-atomic-augmented count-free `d`-WL stabilizes within at
most `18 * n ^ d / Nat.log 2 n` rounds. -/
theorem cfwl_stabilizes_uniform {σ : RelSignature} {V : Type} [Fintype V] [DecidableEq V]
    (A : RelStructure σ V) {d : ℕ} (hd : 3 ≤ d) (hn : 2 ≤ Fintype.card V) :
    CFWLStabilizesAt A d (18 * (Fintype.card V) ^ d / Nat.log 2 (Fintype.card V)) := by
  rcases Nat.exists_eq_add_of_le' hd with ⟨q, rfl⟩
  let B := 18 * (Fintype.card V) ^ (q + 3) / Nat.log 2 (Fintype.card V)
  by_contra hnotB
  have hnot_all : ∀ r ≤ B, ¬ CFWLStabilizesAt A (q + 3) r :=
    fun r hr hstab => hnotB (cfwlStabilizesAt_mono A (q + 3) hr hstab)
  have hseq := cfwl_isExtendableSeq_if_not_stab A (q + 1) B hnot_all
  have hle : B + 1 ≤ B := extendable_boolean_seq_length_le_uniform _ hseq hn
  omega

/-- **Factorial-Divided Count-Free `d`-WL Stabilization Bound (`d ≥ 3`, `n ≥ max 2 (d - 2)`)**:
For `d ≥ 3` and `n = |V| ≥ max 2 (d - 2)`, `(d + 1)`-atomic-augmented count-free `d`-WL stabilizes
within at most `3 * n ^ (d - 2) + 30 * n ^ d / ((d - 2)! * Nat.log 2 n)` rounds. -/
theorem cfwl_stabilizes_factorial {σ : RelSignature} {V : Type} [Fintype V] [DecidableEq V]
    (A : RelStructure σ V) {d : ℕ} (hd : 3 ≤ d) (hn : 2 ≤ Fintype.card V)
    (hdn : d - 2 ≤ Fintype.card V) :
    CFWLStabilizesAt A d
      (3 * (Fintype.card V) ^ (d - 2) +
        30 * (Fintype.card V) ^ d / ((d - 2).factorial * Nat.log 2 (Fintype.card V))) := by
  rcases Nat.exists_eq_add_of_le' hd with ⟨q, rfl⟩
  have hsub : q + 3 - 2 = q + 1 := by omega
  rw [hsub] at hdn ⊢
  let B := 3 * (Fintype.card V) ^ (q + 1) +
    30 * (Fintype.card V) ^ (q + 3) / ((q + 1).factorial * Nat.log 2 (Fintype.card V))
  by_contra hnotB
  have hnot_all : ∀ r ≤ B, ¬ CFWLStabilizesAt A (q + 3) r :=
    fun r hr hstab => hnotB (cfwlStabilizesAt_mono A (q + 3) hr hstab)
  have hseq := cfwl_isExtendableSeq_if_not_stab A (q + 1) B hnot_all
  have hle : B + 1 ≤ B := extendable_boolean_seq_length_le_factorial _ hseq hn hdn
  omega

end WLInstantiation
end TruthMines.Results.CountFreeWeisfeilerLeman
