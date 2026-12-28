module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import TruthMines.Results.DirichletEigenvalueRatioBounds.RelaxedSystem

/-!
# Exact Integer Semidefinite Certificate Engine for $\mathcal{S}(x, t; C)$

This module implements the exact kernel-checked certificate verifier and proves its full soundness
over `ℝ` (`main.tex`, Section 5: Definition 5.1, Lemma 5.1 `lem:farkas`, Lemma 5.3 `lem:interp`,
Corollary 5.4 `cor:interval`, and Lemma 5.5 `lem:cover`):

1. **Shifted-Cholesky + Strict Diagonal Dominance (`PDWitness`, `checkPDWitness`)**:
   Certifies that an integer symmetric matrix $M \in \mathbb{Z}^{n \times n}$ satisfies
   $s^2 M = L L^\top + E$ with $s > 0$ and $E_{rr} > \sum_{c \ne r} |E_{rc}|$, and proves directly
   from `IsPSDMatrix n G` that $\sum_{r, c} M_{rc} G_{rc} \ge 0$ (`pdWitness_trace_nonneg`).
2. **Exact Integer Dual Certificate (`EndpointCert`, `checkEndpointCert`)**:
   Scales $\mathcal{S}(x, t; C)$ from `RelaxedSystem.lean` by a verified common denominator
   `sysScale > 0` into `SparseForm Int`, accumulates all matrix, equality, and nonnegative
   inequality multipliers in a flat 30-integer record `Acc30` (zero `ℚ` arithmetic on large
   certificate integers), and verifies that all 29 variable coefficients vanish while the constant
   term is strictly negative (`checkEndpointCert_unsat`).
3. **Affine Segment Interpolation (`CellPairCert`, `checkCellPairCert`)**:
   Verifies multiplier sharing across $[x_{\mathrm{lo}}, x_{\mathrm{hi}}]$ whenever an affine
   constraint form varies between the two endpoints, proving `¬ SatisfiesRelaxedSystem` at
   $(x, t(x))$ for every real $x \in [x_{\mathrm{lo}}, x_{\mathrm{hi}}]$
   (`checkCellPairCert_unsat_on_segment`).
4. **Axis-Aligned BSP Coverage Tree (`CoverTree`, `checkCoverTree`)**:
   Verifies in linear tree size that the certified cells of an interval cover
   $[0, \infty) \times [0, 1]^2$ (`checkCoverTree_covers_domain`).
-/


@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace TruthMines.DirichletEigenvalueRatioBounds

/-! ### Integer absolute value and matrix helpers -/

def intAbs (z : Int) : Int :=
  if 0 ≤ z then z else -z

lemma intAbs_cast_real (z : Int) : ((intAbs z : Int) : ℝ) = |(z : ℝ)| := by
  unfold intAbs
  split_ifs with hz
  · have hzr : (0 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
    exact (abs_of_nonneg hzr).symm
  · push Not at hz
    have hzr : (z : ℝ) < 0 := by exact_mod_cast hz
    rw [Int.cast_neg, abs_of_neg hzr]

def matEntry (rows : List (List Int)) (r c : Nat) : Int :=
  (rows.getD r []).getD c 0

def dotList : List Int → List Int → Int
  | a :: as, b :: bs => a * b + dotList as bs
  | _, _ => 0

def subScaledRow (s2 : Int) : List Int → List Int → List Int
  | m :: ms, l :: ls => (s2 * m - l) :: subScaledRow s2 ms ls
  | _, _ => []

def buildErrorRows (shift : Int) (mRows lRows : List (List Int)) : List (List Int) :=
  let s2 := shift * shift
  let lltRows := lRows.map (fun ri => lRows.map (fun rj => dotList ri rj))
  List.zipWith (subScaledRow s2) mRows lltRows

lemma getD_cons_zero {α : Type} (x : α) (xs : List α) (d : α) :
    (x :: xs).getD 0 d = x := rfl

lemma getD_cons_succ {α : Type} (x : α) (xs : List α) (k : Nat) (d : α) :
    (x :: xs).getD (k + 1) d = xs.getD k d := rfl

lemma dotList_eq_fin_sum :
    ∀ (n : Nat) (u v : List Int), u.length = n → v.length = n →
      dotList u v = ∑ k : Fin n, u.getD k.val 0 * v.getD k.val 0
  | 0, [], [], _, _ => by simp [dotList]
  | n + 1, a :: as, b :: bs, hu, hv => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hu hv
    rw [dotList, dotList_eq_fin_sum n as bs hu hv, Fin.sum_univ_succ]
    rfl

lemma getD_mem_of_lt {α : Type} :
    ∀ (xs : List α) (i : Nat) (d : α), i < xs.length → xs.getD i d ∈ xs
  | [], _, _, hi => by cases hi
  | x :: _, 0, _, _ => List.mem_cons_self
  | _ :: xs, k + 1, d, hi => by
    simp only [List.length_cons, Nat.succ_lt_succ_iff] at hi
    exact List.mem_cons_of_mem _ (getD_mem_of_lt xs k d hi)

lemma getD_map_eq {α β : Type} (f : α → β) (xs : List α) (i : Nat) (da : α) (db : β)
    (hi : i < xs.length) :
    (xs.map f).getD i db = f (xs.getD i da) := by
  induction xs generalizing i with
  | nil => cases hi
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ k =>
      simp only [List.length_cons, Nat.succ_lt_succ_iff] at hi
      exact ih k hi

lemma getD_finRange :
    ∀ (n : Nat) (i : Nat) (d : Fin n) (hi : i < n),
      (List.finRange n).getD i d = ⟨i, hi⟩
  | 0, _, _, hi => by cases hi
  | n + 1, 0, _, _ => by simp [List.finRange_succ]
  | n + 1, k + 1, d, hi => by
    have hk : k < n := Nat.lt_of_succ_lt_succ hi
    have h0 : 0 < n := Nat.zero_lt_of_lt hk
    simp only [List.finRange_succ, getD_cons_succ]
    rw [getD_map_eq Fin.succ (List.finRange n) k ⟨0, h0⟩ d (by simp [hk])]
    rw [getD_finRange n k ⟨0, h0⟩ hk]
    rfl


lemma subScaledRow_length (s2 : Int) :
    ∀ (u v : List Int), u.length = v.length → (subScaledRow s2 u v).length = u.length
  | [], [], _ => rfl
  | _ :: us, _ :: vs, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp [subScaledRow, subScaledRow_length s2 us vs h]

lemma subScaledRow_getD (s2 : Int) :
    ∀ (u v : List Int) (c : Nat), u.length = v.length → c < u.length →
      (subScaledRow s2 u v).getD c 0 = s2 * u.getD c 0 - v.getD c 0
  | [], [], _, _, hc => by cases hc
  | a :: us, b :: vs, 0, _, _ => rfl
  | a :: us, b :: vs, c + 1, hlen, hc => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    simp only [List.length_cons, Nat.succ_lt_succ_iff] at hc
    exact subScaledRow_getD s2 us vs c hlen hc

lemma zipWith_getD_eq {α β γ : Type} (f : α → β → γ) :
    ∀ (xs : List α) (ys : List β) (r : Nat) (da : α) (db : β) (dc : γ),
      xs.length = ys.length → r < xs.length →
      (List.zipWith f xs ys).getD r dc = f (xs.getD r da) (ys.getD r db)
  | [], [], _, _, _, _, _, hr => by cases hr
  | x :: xs, y :: ys, 0, _, _, _, _, _ => rfl
  | x :: xs, y :: ys, r + 1, da, db, dc, hlen, hr => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    simp only [List.length_cons, Nat.succ_lt_succ_iff] at hr
    exact zipWith_getD_eq f xs ys r da db dc hlen hr

lemma buildErrorRows_matEntry (n : Nat) (shift : Int) (mRows lRows : List (List Int))
    (hm_len : mRows.length = n) (hm_row : ∀ row ∈ mRows, row.length = n)
    (hl_len : lRows.length = n) (hl_row : ∀ row ∈ lRows, row.length = n)
    (r c : Fin n) :
    matEntry (buildErrorRows shift mRows lRows) r.val c.val =
      shift * shift * matEntry mRows r.val c.val -
        ∑ k : Fin n, matEntry lRows r.val k.val * matEntry lRows c.val k.val := by
  unfold buildErrorRows matEntry
  dsimp only
  let lltRows := lRows.map (fun ri => lRows.map (fun rj => dotList ri rj))
  have hr_m : r.val < mRows.length := by omega
  have hr_l : r.val < lRows.length := by omega
  have hc_l : c.val < lRows.length := by omega
  have hllt_len : lltRows.length = mRows.length := by simp [lltRows, hl_len, hm_len]
  rw [zipWith_getD_eq (subScaledRow (shift * shift)) mRows lltRows r.val [] [] [] hllt_len.symm hr_m]
  have hm_r_mem : mRows.getD r.val [] ∈ mRows := getD_mem_of_lt mRows r.val [] hr_m
  have hl_r_mem : lRows.getD r.val [] ∈ lRows := getD_mem_of_lt lRows r.val [] hr_l
  have hl_c_mem : lRows.getD c.val [] ∈ lRows := getD_mem_of_lt lRows c.val [] hc_l
  have hm_r_len : (mRows.getD r.val []).length = n := hm_row _ hm_r_mem
  have hl_r_len : (lRows.getD r.val []).length = n := hl_row _ hl_r_mem
  have hl_c_len : (lRows.getD c.val []).length = n := hl_row _ hl_c_mem
  have hllt_r : lltRows.getD r.val [] = lRows.map (fun rj => dotList (lRows.getD r.val []) rj) :=
    getD_map_eq _ lRows r.val [] [] hr_l
  rw [hllt_r]
  have hrow_eq_len : (mRows.getD r.val []).length =
      (lRows.map (fun rj => dotList (lRows.getD r.val []) rj)).length := by
    rw [hm_r_len, List.length_map, hl_len]
  have hc_mr : c.val < (mRows.getD r.val []).length := by omega
  rw [subScaledRow_getD (shift * shift) _ _ c.val hrow_eq_len hc_mr]
  rw [getD_map_eq _ lRows c.val [] 0 hc_l]
  rw [dotList_eq_fin_sum n (lRows.getD r.val []) (lRows.getD c.val []) hl_r_len hl_c_len]

/-! ### Shifted-Cholesky + strict diagonal dominance witness and PSD trace soundness -/

/-- Witness that an integer matrix `mRows` is symmetric positive definite via
`shift^2 * M = L * Lᵀ + E` with `E` strictly diagonally dominant. -/
structure PDWitness where
  shift : Int
  mRows : List (List Int)
  lRows : List (List Int)
  deriving DecidableEq, Repr

def checkPDWitness (n : Nat) (w : PDWitness) : Bool :=
  let eRows := buildErrorRows w.shift w.mRows w.lRows
  decide (0 < w.shift) &&
  (w.mRows.length == n) &&
  w.mRows.all (fun row => row.length == n) &&
  (w.lRows.length == n) &&
  w.lRows.all (fun row => row.length == n) &&
  (List.finRange n).all (fun r =>
    (List.finRange n).all (fun c =>
      matEntry w.mRows r.val c.val == matEntry w.mRows c.val r.val)) &&
  (List.finRange n).all (fun r =>
    decide ((((List.finRange n).map (fun c =>
      if c == r then (0 : Int) else intAbs (matEntry eRows r.val c.val))).sum) <
        matEntry eRows r.val r.val))

private lemma psd_diag_nonneg {n : Nat} {G : Fin n → Fin n → ℝ}
    (hG : IsPSDMatrix n G) (r : Fin n) : 0 ≤ G r r := by
  have h := hG.2 (fun i => if i = r then 1 else 0)
  have heq :
      (∑ i : Fin n, ∑ j : Fin n,
        (if i = r then (1 : ℝ) else 0) * (if j = r then (1 : ℝ) else 0) * G i j) = G r r := by
    simp [Finset.sum_ite_eq']
  linarith

private lemma psd_pair_nonneg {n : Nat} {G : Fin n → Fin n → ℝ}
    (hG : IsPSDMatrix n G) (r c : Fin n) (σ : ℝ) (hσ2 : σ * σ = 1) :
    0 ≤ G r r + G c c + 2 * σ * G r c := by
  let ξ : Fin n → ℝ := fun i => (if i = r then 1 else 0) + (if i = c then σ else 0)
  have h := hG.2 ξ
  have hinner (i : Fin n) :
      (∑ j : Fin n, ξ i * ξ j * G i j) = ξ i * (G i r + σ * G i c) := by
    calc
      (∑ j : Fin n, ξ i * ξ j * G i j)
          = ∑ j : Fin n, ((if j = r then ξ i * G i j else 0) +
              (if j = c then ξ i * σ * G i j else 0)) := by
            refine Finset.sum_congr rfl (fun j _ => ?_)
            dsimp only [ξ]; split_ifs <;> ring
      _ = (∑ j : Fin n, if j = r then ξ i * G i j else 0) +
            (∑ j : Fin n, if j = c then ξ i * σ * G i j else 0) := Finset.sum_add_distrib
      _ = ξ i * G i r + ξ i * σ * G i c := by simp
      _ = ξ i * (G i r + σ * G i c) := by ring
  simp_rw [hinner] at h
  have houter :
      (∑ i : Fin n, ξ i * (G i r + σ * G i c)) =
        (G r r + σ * G r c) + σ * (G c r + σ * G c c) := by
    calc
      (∑ i : Fin n, ξ i * (G i r + σ * G i c))
          = ∑ i : Fin n, ((if i = r then G i r + σ * G i c else 0) +
              (if i = c then σ * (G i r + σ * G i c) else 0)) := by
            refine Finset.sum_congr rfl (fun i _ => ?_)
            dsimp only [ξ]; split_ifs <;> ring
      _ = (∑ i : Fin n, if i = r then G i r + σ * G i c else 0) +
            (∑ i : Fin n, if i = c then σ * (G i r + σ * G i c) else 0) := Finset.sum_add_distrib
      _ = (G r r + σ * G r c) + σ * (G c r + σ * G c c) := by simp
  rw [houter, hG.1 c r] at h
  have hexp : (G r r + σ * G r c) + σ * (G r c + σ * G c c) =
      G r r + (σ * σ) * G c c + 2 * σ * G r c := by ring
  rw [hexp, hσ2, one_mul] at h
  exact h

private lemma diag_dom_trace_nonneg {n : Nat} {E G : Fin n → Fin n → ℝ}
    (hEsym : ∀ r c, E r c = E c r)
    (hEdiag : ∀ r, (∑ c : Fin n, if c = r then (0 : ℝ) else |E r c|) ≤ E r r)
    (hG : IsPSDMatrix n G) :
    0 ≤ ∑ r : Fin n, ∑ c : Fin n, E r c * G r c := by
  let sgn (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1
  have hsgn_sq (x : ℝ) : sgn x * sgn x = 1 := by
    dsimp only [sgn]; split_ifs <;> norm_num
  have habs_sgn (x : ℝ) : |x| * sgn x = x := by
    dsimp only [sgn]
    split_ifs with hx
    · rw [abs_of_nonneg hx, mul_one]
    · push Not at hx; rw [abs_of_neg hx]; ring
  have hterm1 :
      0 ≤ ∑ r : Fin n, (E r r - ∑ c : Fin n, if c = r then (0 : ℝ) else |E r c|) * G r r :=
    Finset.sum_nonneg (fun r _ =>
      mul_nonneg (sub_nonneg.mpr (hEdiag r)) (psd_diag_nonneg hG r))
  have hterm2 :
      0 ≤ ∑ r : Fin n, ∑ c : Fin n,
        if c = r then (0 : ℝ)
        else (1 / 2 : ℝ) * |E r c| * (G r r + G c c + 2 * sgn (E r c) * G r c) := by
    refine Finset.sum_nonneg (fun r _ => Finset.sum_nonneg (fun c _ => ?_))
    split_ifs with hcr
    · exact le_rfl
    · exact mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg _))
        (psd_pair_nonneg hG r c (sgn (E r c)) (hsgn_sq (E r c)))
  have hident :
      (∑ r : Fin n, (E r r - ∑ c : Fin n, if c = r then (0 : ℝ) else |E r c|) * G r r) +
      (∑ r : Fin n, ∑ c : Fin n,
        if c = r then (0 : ℝ)
        else (1 / 2 : ℝ) * |E r c| * (G r r + G c c + 2 * sgn (E r c) * G r c)) =
      ∑ r : Fin n, ∑ c : Fin n, E r c * G r c := by
    have hsplit_pair :
        (∑ r : Fin n, ∑ c : Fin n,
          if c = r then (0 : ℝ)
          else (1 / 2 : ℝ) * |E r c| * (G r r + G c c + 2 * sgn (E r c) * G r c)) =
        (1 / 2 : ℝ) * (∑ r : Fin n, (∑ c : Fin n, if c = r then (0 : ℝ) else |E r c|) * G r r) +
        (1 / 2 : ℝ) * (∑ r : Fin n, ∑ c : Fin n, if c = r then (0 : ℝ) else |E r c| * G c c) +
        (∑ r : Fin n, ∑ c : Fin n, if c = r then (0 : ℝ) else E r c * G r c) := by
      have hpt (r c : Fin n) :
          (if c = r then (0 : ℝ)
           else (1 / 2 : ℝ) * |E r c| * (G r r + G c c + 2 * sgn (E r c) * G r c)) =
          ((1 / 2 : ℝ) * ((if c = r then (0 : ℝ) else |E r c|) * G r r) +
            (1 / 2 : ℝ) * (if c = r then (0 : ℝ) else |E r c| * G c c)) +
          (if c = r then (0 : ℝ) else E r c * G r c) := by
        by_cases hcr : c = r
        · simp [hcr]
        · simp only [hcr, ↓reduceIte]
          calc
            (1 / 2 : ℝ) * |E r c| * (G r r + G c c + 2 * sgn (E r c) * G r c)
                = (1 / 2 : ℝ) * (|E r c| * G r r) + (1 / 2 : ℝ) * (|E r c| * G c c) +
                    (|E r c| * sgn (E r c)) * G r c := by ring
            _ = _ := by rw [habs_sgn (E r c)]
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    have hswap :
        (∑ r : Fin n, ∑ c : Fin n, if c = r then (0 : ℝ) else |E r c| * G c c) =
          ∑ r : Fin n, (∑ c : Fin n, if c = r then (0 : ℝ) else |E r c|) * G r r := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun c _ => ?_)
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      by_cases hrc : r = c
      · subst hrc; simp
      · have hcr : c ≠ r := fun h => hrc h.symm
        simp [hrc, hcr, hEsym r c]
    have hoff_plus_diag :
        (∑ r : Fin n, E r r * G r r) +
          (∑ r : Fin n, ∑ c : Fin n, if c = r then (0 : ℝ) else E r c * G r c) =
          ∑ r : Fin n, ∑ c : Fin n, E r c * G r c := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      have hdiag :
          E r r * G r r = ∑ c : Fin n, if c = r then E r c * G r c else 0 := by
        simp [Finset.sum_ite_eq']
      rw [hdiag, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun c _ => ?_)
      by_cases hcr : c = r <;> simp [hcr]
    have hmain_cancel :
        (∑ r : Fin n, (E r r - ∑ c : Fin n, if c = r then (0 : ℝ) else |E r c|) * G r r) +
          ((1 / 2 : ℝ) * (∑ r : Fin n, (∑ c : Fin n, if c = r then (0 : ℝ) else |E r c|) * G r r) +
            (1 / 2 : ℝ) * (∑ r : Fin n, (∑ c : Fin n, if c = r then (0 : ℝ) else |E r c|) * G r r)) =
          ∑ r : Fin n, E r r * G r r := by
      have h1 :
          (∑ r : Fin n, (E r r - ∑ c : Fin n, if c = r then (0 : ℝ) else |E r c|) * G r r) =
            (∑ r : Fin n, E r r * G r r) -
              (∑ r : Fin n, (∑ c : Fin n, if c = r then (0 : ℝ) else |E r c|) * G r r) := by
        simp_rw [sub_mul]
        exact Finset.sum_sub_distrib _ _
      linarith
    rw [hsplit_pair, hswap]
    linarith [hmain_cancel, hoff_plus_diag]
  linarith [hterm1, hterm2, hident]

/-- Soundness of `checkPDWitness`: if `checkPDWitness n w = true` and `IsPSDMatrix n G`, then
`0 ≤ ∑ r : Fin n, ∑ c : Fin n, (matEntry w.mRows r.val c.val : ℝ) * G r c`. -/
theorem pdWitness_trace_nonneg {n : Nat} {w : PDWitness}
    (hw : checkPDWitness n w = true) {G : Fin n → Fin n → ℝ} (hG : IsPSDMatrix n G) :
    0 ≤ ∑ r : Fin n, ∑ c : Fin n, (matEntry w.mRows r.val c.val : ℝ) * G r c := by
  unfold checkPDWitness at hw
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hw
  rcases hw with ⟨⟨⟨⟨⟨⟨hsh, hm_len⟩, hm_row⟩, hl_len⟩, hl_row⟩, hmsym⟩, hedom⟩
  have hmsym' (r c : Fin n) : matEntry w.mRows r.val c.val = matEntry w.mRows c.val r.val :=
    hmsym r (List.mem_finRange r) c (List.mem_finRange c)
  let eRows := buildErrorRows w.shift w.mRows w.lRows
  let E (r c : Fin n) : ℝ := (matEntry eRows r.val c.val : ℝ)
  let L (r k : Fin n) : ℝ := (matEntry w.lRows r.val k.val : ℝ)
  let M (r c : Fin n) : ℝ := (matEntry w.mRows r.val c.val : ℝ)
  have hE_eq (r c : Fin n) :
      E r c = (w.shift : ℝ) ^ 2 * M r c - ∑ k : Fin n, L r k * L c k := by
    have h := buildErrorRows_matEntry n w.shift w.mRows w.lRows hm_len hm_row hl_len hl_row r c
    dsimp only [E, L, M, eRows]
    rw [h]
    push_cast
    ring
  have hEsym (r c : Fin n) : E r c = E c r := by
    rw [hE_eq r c, hE_eq c r]
    have hMrc : M r c = M c r := by dsimp only [M]; rw [hmsym' r c]
    rw [hMrc]
    congr 1
    refine Finset.sum_congr rfl (fun k _ => by ring)
  have hEdiag (r : Fin n) :
      (∑ c : Fin n, if c = r then (0 : ℝ) else |E r c|) ≤ E r r := by
    have hlt_int :
        (((List.finRange n).map (fun c =>
          if c = r then (0 : Int) else intAbs (matEntry eRows r.val c.val))).sum) <
        matEntry eRows r.val r.val := hedom r (List.mem_finRange r)
    rw [← Fin.sum_univ_def] at hlt_int
    have hle_real :
        ((∑ c : Fin n, if c = r then (0 : Int) else intAbs (matEntry eRows r.val c.val) : Int) : ℝ) ≤
          (matEntry eRows r.val r.val : ℝ) := by
      exact_mod_cast hlt_int.le
    refine (le_of_eq ?_).trans hle_real
    push_cast
    refine Finset.sum_congr rfl (fun c _ => ?_)
    by_cases hcr : c = r
    · simp [hcr]
    · simp [hcr, E, intAbs_cast_real]
  have hE_tr : 0 ≤ ∑ r : Fin n, ∑ c : Fin n, E r c * G r c :=
    diag_dom_trace_nonneg hEsym hEdiag hG
  have hLL_tr : 0 ≤ ∑ r : Fin n, ∑ c : Fin n, (∑ k : Fin n, L r k * L c k) * G r c := by
    have hrw :
        (∑ r : Fin n, ∑ c : Fin n, (∑ k : Fin n, L r k * L c k) * G r c) =
          ∑ k : Fin n, ∑ r : Fin n, ∑ c : Fin n, L r k * L c k * G r c := by
      simp_rw [Finset.sum_mul]
      calc
        (∑ r : Fin n, ∑ c : Fin n, ∑ k : Fin n, L r k * L c k * G r c)
            = ∑ r : Fin n, ∑ k : Fin n, ∑ c : Fin n, L r k * L c k * G r c :=
              Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
        _ = ∑ k : Fin n, ∑ r : Fin n, ∑ c : Fin n, L r k * L c k * G r c :=
              Finset.sum_comm
    rw [hrw]
    exact Finset.sum_nonneg (fun k _ => hG.2 (fun r => L r k))
  have hs_pos : (0 : ℝ) < (w.shift : ℝ) := by exact_mod_cast hsh
  have hs2_pos : (0 : ℝ) < (w.shift : ℝ) ^ 2 := sq_pos_of_pos hs_pos
  have hdecomp :
      (w.shift : ℝ) ^ 2 * (∑ r : Fin n, ∑ c : Fin n, M r c * G r c) =
        (∑ r : Fin n, ∑ c : Fin n, (∑ k : Fin n, L r k * L c k) * G r c) +
          (∑ r : Fin n, ∑ c : Fin n, E r c * G r c) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [hE_eq r c]
    ring
  nlinarith [hE_tr, hLL_tr, hdecomp, hs2_pos]

/-! ### Flat 30-integer affine form accumulator `Acc30` -/

structure Acc30 where
  c : Int
  v0 : Int
  v1 : Int
  v2 : Int
  v3 : Int
  v4 : Int
  v5 : Int
  v6 : Int
  v7 : Int
  v8 : Int
  v9 : Int
  v10 : Int
  v11 : Int
  v12 : Int
  v13 : Int
  v14 : Int
  v15 : Int
  v16 : Int
  v17 : Int
  v18 : Int
  v19 : Int
  v20 : Int
  v21 : Int
  v22 : Int
  v23 : Int
  v24 : Int
  v25 : Int
  v26 : Int
  v27 : Int
  v28 : Int
  deriving DecidableEq, Repr

namespace Acc30

def zero : Acc30 :=
  ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

def addConst (a : Acc30) (d : Int) : Acc30 :=
  { a with c := a.c + d }

def addVar (a : Acc30) (k : Fin 29) (d : Int) : Acc30 :=
  match k.val with
  | 0 => { a with v0 := a.v0 + d }
  | 1 => { a with v1 := a.v1 + d }
  | 2 => { a with v2 := a.v2 + d }
  | 3 => { a with v3 := a.v3 + d }
  | 4 => { a with v4 := a.v4 + d }
  | 5 => { a with v5 := a.v5 + d }
  | 6 => { a with v6 := a.v6 + d }
  | 7 => { a with v7 := a.v7 + d }
  | 8 => { a with v8 := a.v8 + d }
  | 9 => { a with v9 := a.v9 + d }
  | 10 => { a with v10 := a.v10 + d }
  | 11 => { a with v11 := a.v11 + d }
  | 12 => { a with v12 := a.v12 + d }
  | 13 => { a with v13 := a.v13 + d }
  | 14 => { a with v14 := a.v14 + d }
  | 15 => { a with v15 := a.v15 + d }
  | 16 => { a with v16 := a.v16 + d }
  | 17 => { a with v17 := a.v17 + d }
  | 18 => { a with v18 := a.v18 + d }
  | 19 => { a with v19 := a.v19 + d }
  | 20 => { a with v20 := a.v20 + d }
  | 21 => { a with v21 := a.v21 + d }
  | 22 => { a with v22 := a.v22 + d }
  | 23 => { a with v23 := a.v23 + d }
  | 24 => { a with v24 := a.v24 + d }
  | 25 => { a with v25 := a.v25 + d }
  | 26 => { a with v26 := a.v26 + d }
  | 27 => { a with v27 := a.v27 + d }
  | _ => { a with v28 := a.v28 + d }

def addScaledForm (a : Acc30) (w : Int) (f : SparseForm Int) : Acc30 :=
  f.terms.foldl (fun acc p => acc.addVar p.1 (w * p.2)) (a.addConst (w * f.const))

def ofForm (f : SparseForm Int) : Acc30 :=
  zero.addScaledForm 1 f

def allVarsZero (a : Acc30) : Bool :=
  a.v0 == 0 && a.v1 == 0 && a.v2 == 0 && a.v3 == 0 && a.v4 == 0 &&
  a.v5 == 0 && a.v6 == 0 && a.v7 == 0 && a.v8 == 0 && a.v9 == 0 &&
  a.v10 == 0 && a.v11 == 0 && a.v12 == 0 && a.v13 == 0 && a.v14 == 0 &&
  a.v15 == 0 && a.v16 == 0 && a.v17 == 0 && a.v18 == 0 && a.v19 == 0 &&
  a.v20 == 0 && a.v21 == 0 && a.v22 == 0 && a.v23 == 0 && a.v24 == 0 &&
  a.v25 == 0 && a.v26 == 0 && a.v27 == 0 && a.v28 == 0

def evalReal (a : Acc30) (v : Fin 29 → ℝ) : ℝ :=
  (a.c : ℝ) +
  (a.v0 : ℝ) * v ⟨0, by decide⟩ + (a.v1 : ℝ) * v ⟨1, by decide⟩ +
  (a.v2 : ℝ) * v ⟨2, by decide⟩ + (a.v3 : ℝ) * v ⟨3, by decide⟩ +
  (a.v4 : ℝ) * v ⟨4, by decide⟩ + (a.v5 : ℝ) * v ⟨5, by decide⟩ +
  (a.v6 : ℝ) * v ⟨6, by decide⟩ + (a.v7 : ℝ) * v ⟨7, by decide⟩ +
  (a.v8 : ℝ) * v ⟨8, by decide⟩ + (a.v9 : ℝ) * v ⟨9, by decide⟩ +
  (a.v10 : ℝ) * v ⟨10, by decide⟩ + (a.v11 : ℝ) * v ⟨11, by decide⟩ +
  (a.v12 : ℝ) * v ⟨12, by decide⟩ + (a.v13 : ℝ) * v ⟨13, by decide⟩ +
  (a.v14 : ℝ) * v ⟨14, by decide⟩ + (a.v15 : ℝ) * v ⟨15, by decide⟩ +
  (a.v16 : ℝ) * v ⟨16, by decide⟩ + (a.v17 : ℝ) * v ⟨17, by decide⟩ +
  (a.v18 : ℝ) * v ⟨18, by decide⟩ + (a.v19 : ℝ) * v ⟨19, by decide⟩ +
  (a.v20 : ℝ) * v ⟨20, by decide⟩ + (a.v21 : ℝ) * v ⟨21, by decide⟩ +
  (a.v22 : ℝ) * v ⟨22, by decide⟩ + (a.v23 : ℝ) * v ⟨23, by decide⟩ +
  (a.v24 : ℝ) * v ⟨24, by decide⟩ + (a.v25 : ℝ) * v ⟨25, by decide⟩ +
  (a.v26 : ℝ) * v ⟨26, by decide⟩ + (a.v27 : ℝ) * v ⟨27, by decide⟩ +
  (a.v28 : ℝ) * v ⟨28, by decide⟩

lemma evalReal_zero (v : Fin 29 → ℝ) : zero.evalReal v = 0 := by
  simp [zero, evalReal]

lemma evalReal_addConst (a : Acc30) (d : Int) (v : Fin 29 → ℝ) :
    (a.addConst d).evalReal v = a.evalReal v + (d : ℝ) := by
  dsimp only [addConst, evalReal]
  push_cast
  ring

lemma evalReal_addVar (a : Acc30) (k : Fin 29) (d : Int) (v : Fin 29 → ℝ) :
    (a.addVar k d).evalReal v = a.evalReal v + (d : ℝ) * v k := by
  fin_cases k <;> (dsimp [addVar, evalReal]; push_cast; ring)

private lemma foldl_addVar_evalReal (w : Int) (v : Fin 29 → ℝ) :
    ∀ (ts : List (Fin 29 × Int)) (acc : Acc30),
      (ts.foldl (fun b p => b.addVar p.1 (w * p.2)) acc).evalReal v =
        acc.evalReal v + (w : ℝ) * ts.foldr (fun p r => (p.2 : ℝ) * v p.1 + r) 0
  | [], acc => by simp
  | p :: ts, acc => by
    simp only [List.foldl_cons, List.foldr_cons]
    rw [foldl_addVar_evalReal w v ts (acc.addVar p.1 (w * p.2)), evalReal_addVar]
    push_cast
    ring

lemma evalReal_addScaledForm (a : Acc30) (w : Int) (f : SparseForm Int) (v : Fin 29 → ℝ) :
    (a.addScaledForm w f).evalReal v =
      a.evalReal v + (w : ℝ) * (f.map (Int.cast : Int → ℝ)).eval v := by
  unfold addScaledForm
  rw [foldl_addVar_evalReal, evalReal_addConst]
  unfold SparseForm.map SparseForm.eval
  dsimp only
  have hterms :
      (f.terms.map (fun p => (p.1, (p.2 : ℝ)))).foldr (fun p r => p.2 * v p.1 + r) 0 =
        f.terms.foldr (fun p r => (p.2 : ℝ) * v p.1 + r) 0 := by
    induction f.terms with
    | nil => rfl
    | cons hd tl ih => simp [ih]
  rw [hterms]
  push_cast
  ring

lemma evalReal_ofForm (f : SparseForm Int) (v : Fin 29 → ℝ) :
    (ofForm f).evalReal v = (f.map (Int.cast : Int → ℝ)).eval v := by
  unfold ofForm
  rw [evalReal_addScaledForm, evalReal_zero]
  ring

lemma evalReal_of_allVarsZero {a : Acc30} (h : a.allVarsZero = true) (v : Fin 29 → ℝ) :
    a.evalReal v = (a.c : ℝ) := by
  unfold allVarsZero at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩,
    h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩, h21⟩, h22⟩,
    h23⟩, h24⟩, h25⟩, h26⟩, h27⟩, h28⟩
  simp [evalReal, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
    h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28]

end Acc30

/-! ### Exact denominator-clearing from `SparseForm ℚ` to `SparseForm Int` -/

def scaleRatExact (S : Int) (q : ℚ) : Option Int :=
  let d : Int := (q.den : Int)
  if S % d == 0 then some (q.num * (S / d)) else none

lemma scaleRatExact_sound {S : Int} {q : ℚ} {m : Int}
    (h : scaleRatExact S q = some m) :
    (m : ℝ) = (S : ℝ) * (q : ℝ) := by
  unfold scaleRatExact at h
  dsimp only at h
  split_ifs at h with hmod
  · simp only [Option.some.injEq] at h
    rw [beq_iff_eq] at hmod
    have hd_pos : (0 : ℝ) < ((q.den : Nat) : ℝ) := by exact_mod_cast q.pos
    have hdiv : (q.den : Int) * (S / (q.den : Int)) = S := Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hmod)
    have hdiv_r : ((q.den : Nat) : ℝ) * ((S / (q.den : Int) : Int) : ℝ) = (S : ℝ) := by
      exact_mod_cast hdiv
    have hq : (q : ℝ) = (q.num : ℝ) / ((q.den : Nat) : ℝ) := Rat.cast_def q
    rw [← h, hq]
    push_cast
    field_simp [hd_pos.ne']
    calc
      (q.num : ℝ) * ((S / (q.den : Int) : Int) : ℝ) * ((q.den : Nat) : ℝ)
          = (q.num : ℝ) * (((q.den : Nat) : ℝ) * ((S / (q.den : Int) : Int) : ℝ)) := by ring
      _ = (q.num : ℝ) * (S : ℝ) := by rw [hdiv_r]

def scaleTermsExact (S : Int) : List (Fin 29 × ℚ) → Option (List (Fin 29 × Int))
  | [] => some []
  | (k, q) :: rest =>
    match scaleRatExact S q, scaleTermsExact S rest with
    | some m, some rest' => some ((k, m) :: rest')
    | _, _ => none

def scaleFormExact (S : Int) (f : SparseForm ℚ) : Option (SparseForm Int) :=
  match scaleRatExact S f.const, scaleTermsExact S f.terms with
  | some c, some ts => some ⟨c, ts⟩
  | _, _ => none

lemma scaleFormExact_sound {S : Int} {f : SparseForm ℚ} {fi : SparseForm Int}
    (h : scaleFormExact S f = some fi) (v : Fin 29 → ℝ) :
    (fi.map (Int.cast : Int → ℝ)).eval v =
      (S : ℝ) * (f.map (Rat.cast : ℚ → ℝ)).eval v := by
  unfold scaleFormExact at h
  cases hc : scaleRatExact S f.const with
  | none => rw [hc] at h; cases h
  | some c =>
    rw [hc] at h
    cases hts : scaleTermsExact S f.terms with
    | none => rw [hts] at h; cases h
    | some ts =>
      rw [hts] at h
      simp only [Option.some.injEq] at h
      subst h
      rw [SparseForm.eval_map_ratCast]
      unfold SparseForm.map SparseForm.eval
      dsimp only
      rw [scaleRatExact_sound hc]
      have hfold :
          ∀ (l : List (Fin 29 × ℚ)) (li : List (Fin 29 × Int)),
            scaleTermsExact S l = some li →
            (li.map (fun p => (p.1, (p.2 : ℝ)))).foldr (fun p acc => p.2 * v p.1 + acc) 0 =
              (S : ℝ) * l.foldr (fun p acc => (p.2 : ℝ) * v p.1 + acc) 0 := by
        intro l
        induction l with
        | nil =>
          intro li hli
          simp only [scaleTermsExact, Option.some.injEq] at hli
          subst hli; simp
        | cons hd tl ih =>
          intro li hli
          rcases hd with ⟨k, q⟩
          unfold scaleTermsExact at hli
          cases hq : scaleRatExact S q with
          | none => rw [hq] at hli; cases hli
          | some mq =>
            rw [hq] at hli
            cases htl : scaleTermsExact S tl with
            | none => rw [htl] at hli; cases hli
            | some tli =>
              rw [htl] at hli
              simp only [Option.some.injEq] at hli
              subst hli
              simp only [List.map_cons, List.foldr_cons]
              rw [ih tli htl, scaleRatExact_sound hq]
              ring
      rw [hfold f.terms ts hts]
      ring

def scaleFormListExact (S : Int) : List (SparseForm ℚ) → Option (List (SparseForm Int))
  | [] => some []
  | f :: fs =>
    match scaleFormExact S f, scaleFormListExact S fs with
    | some fi, some fsi => some (fi :: fsi)
    | _, _ => none

def scaleMatrixFormsExact (n : Nat) (S : Int) (B : Fin n → Fin n → SparseForm ℚ) :
    Option (List (List (SparseForm Int))) :=
  let rec goRows : List (Fin n) → Option (List (List (SparseForm Int)))
    | [] => some []
    | r :: rs =>
      match scaleFormListExact S ((List.finRange n).map (fun c => B r c)), goRows rs with
      | some row, some rest => some (row :: rest)
      | _, _ => none
  goRows (List.finRange n)

/-- Integer-scaled representation of `RelaxedSystemForms ℚ` as concrete lists of `SparseForm Int`. -/
structure ScaledSystemInt where
  gram11 : List (List (SparseForm Int))
  mixed3 : List (List (SparseForm Int))
  grad2 : List (List (SparseForm Int))
  equations : List (SparseForm Int)
  inequalities : List (SparseForm Int)

def scaleSystemExact (S : Int) (sys : RelaxedSystemForms ℚ) : Option ScaledSystemInt :=
  match scaleMatrixFormsExact 11 S sys.gram11,
        scaleMatrixFormsExact 3 S sys.mixed3,
        scaleMatrixFormsExact 2 S sys.grad2,
        scaleFormListExact S ((List.finRange 3).map sys.equations),
        scaleFormListExact S sys.inequalities with
  | some g11, some m3, some d2, some eqs, some ineqs =>
    some ⟨g11, m3, d2, eqs, ineqs⟩
  | _, _, _, _, _ => none

lemma scaleFormListExact_length {S : Int} :
    ∀ (fs : List (SparseForm ℚ)) (fsi : List (SparseForm Int)),
      scaleFormListExact S fs = some fsi → fsi.length = fs.length
  | [], fsi, h => by simp only [scaleFormListExact, Option.some.injEq] at h; subst h; rfl
  | f :: fs, fsi, h => by
    unfold scaleFormListExact at h
    cases hf : scaleFormExact S f with
    | none => rw [hf] at h; cases h
    | some fi =>
      rw [hf] at h
      cases hfs : scaleFormListExact S fs with
      | none => rw [hfs] at h; cases h
      | some rest =>
        rw [hfs] at h
        simp only [Option.some.injEq] at h
        subst h
        simp [scaleFormListExact_length fs rest hfs]

lemma scaleSystemExact_ineq_length {S : Int} {sys : RelaxedSystemForms ℚ} {sysI : ScaledSystemInt}
    (h : scaleSystemExact S sys = some sysI) :
    sysI.inequalities.length = sys.inequalities.length := by
  unfold scaleSystemExact at h
  cases h1 : scaleMatrixFormsExact 11 S sys.gram11 with
  | none => rw [h1] at h; cases h
  | some _ =>
    rw [h1] at h
    cases h2 : scaleMatrixFormsExact 3 S sys.mixed3 with
    | none => rw [h2] at h; cases h
    | some _ =>
      rw [h2] at h
      cases h3 : scaleMatrixFormsExact 2 S sys.grad2 with
      | none => rw [h3] at h; cases h
      | some _ =>
        rw [h3] at h
        cases h4 : scaleFormListExact S ((List.finRange 3).map sys.equations) with
        | none => rw [h4] at h; cases h
        | some _ =>
          rw [h4] at h
          cases hL : scaleFormListExact S sys.inequalities with
          | none => rw [hL] at h; cases h
          | some ineqs =>
            rw [hL] at h
            simp only [Option.some.injEq] at h
            subst h
            exact scaleFormListExact_length sys.inequalities ineqs hL

lemma scaleFormListExact_getD_sound {S : Int} :
    ∀ (fs : List (SparseForm ℚ)) (fsi : List (SparseForm Int)) (i : Nat) (v : Fin 29 → ℝ),
      scaleFormListExact S fs = some fsi → i < fs.length →
      ((fsi.getD i SparseForm.zero).map (Int.cast : Int → ℝ)).eval v =
        (S : ℝ) * ((fs.getD i SparseForm.zero).map (Rat.cast : ℚ → ℝ)).eval v
  | [], _, _, _, _, hi => by cases hi
  | f :: fs, fsi, i, v, h, hi => by
    unfold scaleFormListExact at h
    cases hf : scaleFormExact S f with
    | none => rw [hf] at h; cases h
    | some fi =>
      rw [hf] at h
      cases hfs : scaleFormListExact S fs with
      | none => rw [hfs] at h; cases h
      | some rest =>
        rw [hfs] at h
        simp only [Option.some.injEq] at h
        subst h
        cases i with
        | zero => exact scaleFormExact_sound hf v
        | succ k =>
          simp only [List.length_cons, Nat.succ_lt_succ_iff] at hi
          exact scaleFormListExact_getD_sound fs rest k v hfs hi

private lemma goRows_sound (n : Nat) (S : Int) (B : Fin n → Fin n → SparseForm ℚ) :
    ∀ (rs : List (Fin n)) (rows : List (List (SparseForm Int))),
      scaleMatrixFormsExact.goRows n S B rs = some rows →
      rows.length = rs.length ∧
      ∀ (idx : Nat) (c : Fin n) (v : Fin 29 → ℝ) (hi : idx < rs.length),
        let r := rs[idx]'hi
        (((rows.getD idx []).getD c.val SparseForm.zero).map (Int.cast : Int → ℝ)).eval v =
          (S : ℝ) * ((B r c).map (Rat.cast : ℚ → ℝ)).eval v
  | [], rows, h => by
    simp only [scaleMatrixFormsExact.goRows, Option.some.injEq] at h
    subst h
    exact ⟨rfl, fun _ _ _ hi => by cases hi⟩
  | r :: rs, rows, h => by
    unfold scaleMatrixFormsExact.goRows at h
    cases hrow : scaleFormListExact S ((List.finRange n).map (fun c => B r c)) with
    | none => rw [hrow] at h; cases h
    | some row =>
      rw [hrow] at h
      cases hrest : scaleMatrixFormsExact.goRows n S B rs with
      | none => rw [hrest] at h; cases h
      | some rest =>
        rw [hrest] at h
        simp only [Option.some.injEq] at h
        subst h
        obtain ⟨hlen, hih⟩ := goRows_sound n S B rs rest hrest
        refine ⟨by simp [hlen], fun idx c v hi => ?_⟩
        cases idx with
        | zero =>
          have hc_len : c.val < ((List.finRange n).map (fun c' => B r c')).length := by
            simp [c.isLt]
          have h1 := scaleFormListExact_getD_sound ((List.finRange n).map (fun c' => B r c'))
            row c.val v hrow hc_len
          have hget :
              ((List.finRange n).map (fun c' => B r c')).getD c.val SparseForm.zero = B r c := by
            rw [getD_map_eq (fun c' => B r c') (List.finRange n) c.val c SparseForm.zero
              (by simp [c.isLt])]
            rw [getD_finRange n c.val c c.isLt]
          simpa [hget] using h1
        | succ k =>
          simp only [List.length_cons, Nat.succ_lt_succ_iff] at hi
          exact hih k c v hi

lemma scaleMatrixFormsExact_sound {n : Nat} {S : Int} {B : Fin n → Fin n → SparseForm ℚ}
    {rows : List (List (SparseForm Int))}
    (h : scaleMatrixFormsExact n S B = some rows) (r c : Fin n) (v : Fin 29 → ℝ) :
    (((rows.getD r.val []).getD c.val SparseForm.zero).map (Int.cast : Int → ℝ)).eval v =
      (S : ℝ) * ((B r c).map (Rat.cast : ℚ → ℝ)).eval v := by
  obtain ⟨_, hget⟩ := goRows_sound n S B (List.finRange n) rows h
  have hr : r.val < (List.finRange n).length := by simp [r.isLt]
  have h1 := hget r.val c v hr
  simpa using h1

/-! ### Bridge between `buildRelaxedSystem (F := ℚ)` and `buildRelaxedSystem (F := ℝ)` -/

@[simp]
private lemma map_ratCast_zero (v : Fin 29 → ℝ) :
    ((SparseForm.zero : SparseForm ℚ).map (Rat.cast : ℚ → ℝ)).eval v = 0 := by
  simp [SparseForm.zero, SparseForm.map, SparseForm.eval]

@[simp]
private lemma map_ratCast_ofConst (c : ℚ) (v : Fin 29 → ℝ) :
    ((SparseForm.ofConst c).map (Rat.cast : ℚ → ℝ)).eval v = (c : ℝ) := by
  simp [SparseForm.ofConst, SparseForm.map, SparseForm.eval]

@[simp]
private lemma map_ratCast_ofVar (k : Fin 29) (v : Fin 29 → ℝ) :
    ((SparseForm.ofVar k : SparseForm ℚ).map (Rat.cast : ℚ → ℝ)).eval v = v k := by
  simp [SparseForm.ofVar, SparseForm.map, SparseForm.eval]

@[simp]
private lemma map_ratCast_add (a b : SparseForm ℚ) (v : Fin 29 → ℝ) :
    ((a.add b).map (Rat.cast : ℚ → ℝ)).eval v =
      (a.map (Rat.cast : ℚ → ℝ)).eval v + (b.map (Rat.cast : ℚ → ℝ)).eval v := by
  rw [SparseForm.eval_map_ratCast, SparseForm.eval_map_ratCast, SparseForm.eval_map_ratCast]
  unfold SparseForm.add; dsimp only
  induction a.terms with
  | nil => simp; ring
  | cons hd tl ih => simp at ih ⊢; linarith

@[simp]
private lemma map_ratCast_smul (s : ℚ) (a : SparseForm ℚ) (v : Fin 29 → ℝ) :
    ((a.smul s).map (Rat.cast : ℚ → ℝ)).eval v =
      (s : ℝ) * (a.map (Rat.cast : ℚ → ℝ)).eval v := by
  rw [SparseForm.eval_map_ratCast, SparseForm.eval_map_ratCast]
  unfold SparseForm.smul; dsimp only
  induction a.terms with
  | nil => simp
  | cons hd tl ih => simp [List.map_cons] at ih ⊢; linarith

@[simp]
private lemma map_ratCast_sub (a b : SparseForm ℚ) (v : Fin 29 → ℝ) :
    ((a.sub b).map (Rat.cast : ℚ → ℝ)).eval v =
      (a.map (Rat.cast : ℚ → ℝ)).eval v - (b.map (Rat.cast : ℚ → ℝ)).eval v := by
  unfold SparseForm.sub
  rw [map_ratCast_add, map_ratCast_smul]
  simp
  ring

private lemma massForm_ratCast_eval (i j : ModeIdx) (v : Fin 29 → ℝ) :
    ((massForm (F := ℚ) i j).map (Rat.cast : ℚ → ℝ)).eval v =
      (massForm (F := ℝ) i j).eval v := by
  unfold massForm
  split_ifs <;> simp

private lemma derivForm_ratCast_eval (beta : ℚ) (i j : ModeIdx) (a b : FrameAxis)
    (v : Fin 29 → ℝ) :
    ((derivForm (F := ℚ) beta i j a b).map (Rat.cast : ℚ → ℝ)).eval v =
      (derivForm (F := ℝ) beta i j a b).eval v := by
  unfold derivForm
  dsimp only
  split_ifs
  · simp
  · cases a <;> simp [massForm_ratCast_eval]

private lemma chordForm_ratCast_eval (lo hi : ℚ) (fQ : SparseForm ℚ) (fR : SparseForm ℝ)
    (v : Fin 29 → ℝ)
    (hf : (fQ.map (Rat.cast : ℚ → ℝ)).eval v = fR.eval v) :
    ((chordForm (F := ℚ) lo hi fQ).map (Rat.cast : ℚ → ℝ)).eval v =
      (chordForm (F := ℝ) lo hi fR).eval v := by
  unfold chordForm
  simp [hf]

private lemma gram11Entry_ratCast_eval (beta : ℚ) (x : ℚ) (r c : Fin 11) (v : Fin 29 → ℝ) :
    ((gram11Entry (F := ℚ) beta x r c).map (Rat.cast : ℚ → ℝ)).eval v =
      (gram11Entry (F := ℝ) beta (x : ℝ) r c).eval v := by
  unfold gram11Entry
  generalize decodeGramSlot r = s1, decodeGramSlot c = s2
  cases s1 with
  | F i =>
    cases s2 <;> simp only [gramSlotForm] <;>
      (try exact massForm_ratCast_eval _ _ v) <;>
      (try split_ifs) <;> simp
  | P i a =>
    cases s2 <;> simp only [gramSlotForm] <;>
      (try split_ifs) <;> simp [massForm_ratCast_eval]
  | Q i a =>
    cases s2 <;> simp only [gramSlotForm] <;>
      (try exact derivForm_ratCast_eval beta _ _ _ _ v) <;>
      (try split_ifs) <;> simp [massForm_ratCast_eval]
  | U =>
    cases s2 <;> simp only [gramSlotForm] <;>
      (try split_ifs) <;> simp

private lemma mixed3Entry_ratCast_eval (r c : Fin 3) (v : Fin 29 → ℝ) :
    ((mixed3Entry (F := ℚ) r c).map (Rat.cast : ℚ → ℝ)).eval v =
      (mixed3Entry (F := ℝ) r c).eval v := by
  fin_cases r <;> fin_cases c <;> simp only [mixed3Entry, map_ratCast_ofVar, SparseForm.eval_ofVar]

private lemma grad2Entry_ratCast_eval (beta : ℚ) (r c : Fin 2) (v : Fin 29 → ℝ) :
    ((grad2Entry (F := ℚ) beta r c).map (Rat.cast : ℚ → ℝ)).eval v =
      (grad2Entry (F := ℝ) beta r c).eval v := by
  unfold grad2Entry
  exact derivForm_ratCast_eval beta _ _ _ _ v

private lemma shiftedEnergyForm_ratCast_eval (beta : ℚ) (w : ℚ × ℚ) (ax : FrameAxis)
    (shift : ℚ) (v : Fin 29 → ℝ) :
    ((shiftedEnergyForm (F := ℚ) beta w ax shift).map (Rat.cast : ℚ → ℝ)).eval v =
      (shiftedEnergyForm (F := ℝ) beta w ax (shift : ℝ)).eval v := by
  unfold shiftedEnergyForm
  dsimp only
  simp [massForm_ratCast_eval]

private lemma buildRelaxedSystem_eq_ratCast_eval
    (beta : ℚ) (alpha gamma : ℚ × ℚ) (x t : ℚ) (C : RelaxedCell) (l : Fin 3)
    (v : Fin 29 → ℝ) :
    (((buildRelaxedSystem (F := ℚ) beta alpha gamma x t C).equations l).map
      (Rat.cast : ℚ → ℝ)).eval v =
      ((buildRelaxedSystem (F := ℝ) beta alpha gamma (x : ℝ) (t : ℝ) C).equations l).eval v := by
  fin_cases l <;> (dsimp [buildRelaxedSystem]; simp)

private lemma buildRelaxedSystem_ineq_length_eq
    (beta : ℚ) (alpha gamma : ℚ × ℚ) (xQ tQ : ℚ) (xR tR : ℝ) (C : RelaxedCell) :
    (buildRelaxedSystem (F := ℚ) beta alpha gamma xQ tQ C).inequalities.length =
      (buildRelaxedSystem (F := ℝ) beta alpha gamma xR tR C).inequalities.length := by
  dsimp [buildRelaxedSystem]
  cases C.pHi <;> rfl

private lemma buildRelaxedSystem_ineq_ratCast_eval
    (beta : ℚ) (alpha gamma : ℚ × ℚ) (x t : ℚ) (C : RelaxedCell) (idx : Nat)
    (v : Fin 29 → ℝ)
    (hidx : idx < (buildRelaxedSystem (F := ℚ) beta alpha gamma x t C).inequalities.length) :
    ((((buildRelaxedSystem (F := ℚ) beta alpha gamma x t C).inequalities.getD idx
        SparseForm.zero).map (Rat.cast : ℚ → ℝ)).eval v) =
      (((buildRelaxedSystem (F := ℝ) beta alpha gamma (x : ℝ) (t : ℝ) C).inequalities.getD idx
        SparseForm.zero).eval v) := by
  rcases C with ⟨pLo, _ | ph, mLo, mHi, cLo, cHi⟩
  · dsimp only [buildRelaxedSystem] at hidx ⊢
    simp only [List.length_cons, List.length_nil] at hidx
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
        idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 ∨ idx = 5 ∨ idx = 6 ∨ idx = 7 := by omega
    · exact shiftedEnergyForm_ratCast_eval beta alpha .yAxis t v
    · exact shiftedEnergyForm_ratCast_eval beta gamma .xAxis x v
    · dsimp only [getD_cons_succ, getD_cons_zero]
      simp [chordForm]
    · dsimp only [getD_cons_succ, getD_cons_zero]; simp
    · dsimp only [getD_cons_succ, getD_cons_zero]; simp
    · dsimp only [getD_cons_succ, getD_cons_zero]; simp
    · dsimp only [getD_cons_succ, getD_cons_zero]; simp
    · dsimp only [getD_cons_succ, getD_cons_zero]; simp
  · dsimp only [buildRelaxedSystem] at hidx ⊢
    simp only [List.length_cons, List.length_nil] at hidx
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
        idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 ∨ idx = 5 ∨ idx = 6 ∨ idx = 7 ∨ idx = 8 := by omega
    · exact shiftedEnergyForm_ratCast_eval beta alpha .yAxis t v
    · dsimp only [getD_cons_succ, getD_cons_zero]
      simp [shiftedEnergyForm_ratCast_eval, chordForm]
    · dsimp only [getD_cons_succ, getD_cons_zero]
      simp [chordForm]
    · dsimp only [getD_cons_succ, getD_cons_zero]; simp
    · dsimp only [getD_cons_succ, getD_cons_zero]; simp
    · dsimp only [getD_cons_succ, getD_cons_zero]; simp
    · dsimp only [getD_cons_succ, getD_cons_zero]; simp
    · dsimp only [getD_cons_succ, getD_cons_zero]; simp
    · dsimp only [getD_cons_succ, getD_cons_zero]; simp

/-! ### Affine $(x, t)$-convexity of `buildRelaxedSystem` over `ℝ` (`rem:affine`) -/

private lemma shiftedEnergyForm_convex_eval
    (beta : ℚ) (w : ℚ × ℚ) (ax : FrameAxis) (τ0 τ1 s : ℝ) (v : Fin 29 → ℝ) :
    (shiftedEnergyForm (F := ℝ) beta w ax ((1 - s) * τ0 + s * τ1)).eval v =
      (1 - s) * (shiftedEnergyForm (F := ℝ) beta w ax τ0).eval v +
        s * (shiftedEnergyForm (F := ℝ) beta w ax τ1).eval v := by
  unfold shiftedEnergyForm
  dsimp only
  simp only [SparseForm.eval_add, SparseForm.eval_smul, SparseForm.eval_ofVar]
  ring

private lemma gram11Entry_convex_eval
    (beta : ℚ) (x0 x1 s : ℝ) (r c : Fin 11) (v : Fin 29 → ℝ) :
    (gram11Entry (F := ℝ) beta ((1 - s) * x0 + s * x1) r c).eval v =
      (1 - s) * (gram11Entry (F := ℝ) beta x0 r c).eval v +
        s * (gram11Entry (F := ℝ) beta x1 r c).eval v := by
  unfold gram11Entry
  generalize decodeGramSlot r = s1, decodeGramSlot c = s2
  have hmass (i j : ModeIdx) :
      (massForm (F := ℝ) i j).eval v =
        (1 - s) * (massForm (F := ℝ) i j).eval v + s * (massForm (F := ℝ) i j).eval v := by ring
  have hderiv (i j : ModeIdx) (a b : FrameAxis) :
      (derivForm (F := ℝ) beta i j a b).eval v =
        (1 - s) * (derivForm (F := ℝ) beta i j a b).eval v +
          s * (derivForm (F := ℝ) beta i j a b).eval v := by ring
  cases s1 with
  | F i =>
    cases s2 with
    | F j => exact hmass i j
    | P j b =>
      simp only [gramSlotForm, SparseForm.eval_ofVar]; ring
    | Q j b =>
      simp only [gramSlotForm, SparseForm.eval_zero]; ring
    | U =>
      simp only [gramSlotForm]; split_ifs <;>
        simp only [SparseForm.eval_ofVar, SparseForm.eval_zero] <;> ring
  | P i a =>
    cases s2 <;> simp only [gramSlotForm] <;> (try split_ifs) <;>
      simp only [SparseForm.eval_smul, SparseForm.eval_ofVar, SparseForm.eval_zero] <;> ring
  | Q i a =>
    cases s2 with
    | F j =>
      simp only [gramSlotForm, SparseForm.eval_zero]; ring
    | P j b =>
      simp only [gramSlotForm]
      split_ifs
      · simp only [SparseForm.eval_smul, massForm]
        split_ifs <;> simp only [SparseForm.eval_ofConst, SparseForm.eval_ofVar] <;> ring
      · simp only [SparseForm.eval_zero]; ring
    | Q j b => exact hderiv i j a b
    | U =>
      simp only [gramSlotForm]; split_ifs <;>
        simp only [SparseForm.eval_smul, SparseForm.eval_ofVar] <;> ring
  | U =>
    cases s2 <;> simp only [gramSlotForm] <;> (try split_ifs) <;>
      simp only [SparseForm.eval_smul, SparseForm.eval_ofVar, SparseForm.eval_zero,
        SparseForm.eval_ofConst] <;> ring

private lemma buildRelaxedSystem_ineq_convex_eval
    (beta : ℚ) (alpha gamma : ℚ × ℚ) (x0 t0 x1 t1 s : ℝ) (C : RelaxedCell)
    (idx : Nat) (v : Fin 29 → ℝ)
    (hidx : idx < (buildRelaxedSystem (F := ℝ) beta alpha gamma x0 t0 C).inequalities.length) :
    let xs := (1 - s) * x0 + s * x1
    let ts := (1 - s) * t0 + s * t1
    (((buildRelaxedSystem (F := ℝ) beta alpha gamma xs ts C).inequalities.getD idx
        SparseForm.zero).eval v) =
      (1 - s) * (((buildRelaxedSystem (F := ℝ) beta alpha gamma x0 t0 C).inequalities.getD idx
        SparseForm.zero).eval v) +
      s * (((buildRelaxedSystem (F := ℝ) beta alpha gamma x1 t1 C).inequalities.getD idx
        SparseForm.zero).eval v) := by
  intro xs ts
  rcases C with ⟨pLo, _ | ph, mLo, mHi, cLo, cHi⟩
  · dsimp only [buildRelaxedSystem] at hidx ⊢
    simp only [List.length_cons, List.length_nil] at hidx
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
        idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 ∨ idx = 5 ∨ idx = 6 ∨ idx = 7 := by omega
    · exact shiftedEnergyForm_convex_eval beta alpha .yAxis t0 t1 s v
    · exact shiftedEnergyForm_convex_eval beta gamma .xAxis x0 x1 s v
    · dsimp only [getD_cons_succ, getD_cons_zero, xs, ts]
      simp only [SparseForm.eval_add, SparseForm.eval_smul, SparseForm.eval_ofConst]
      ring
    · dsimp only [getD_cons_succ, getD_cons_zero]; ring
    · dsimp only [getD_cons_succ, getD_cons_zero]; ring
    · dsimp only [getD_cons_succ, getD_cons_zero]; ring
    · dsimp only [getD_cons_succ, getD_cons_zero]; ring
    · dsimp only [getD_cons_succ, getD_cons_zero]; ring
  · dsimp only [buildRelaxedSystem] at hidx ⊢
    simp only [List.length_cons, List.length_nil] at hidx
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
        idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 ∨ idx = 5 ∨ idx = 6 ∨ idx = 7 ∨ idx = 8 := by omega
    · exact shiftedEnergyForm_convex_eval beta alpha .yAxis t0 t1 s v
    · dsimp only [getD_cons_succ, getD_cons_zero]
      simp only [SparseForm.eval_add, SparseForm.eval_smul]
      rw [shiftedEnergyForm_convex_eval beta gamma .xAxis t0 t1 s v]
      dsimp only [xs, ts]; ring
    · dsimp only [getD_cons_succ, getD_cons_zero, xs, ts]
      simp only [SparseForm.eval_add, SparseForm.eval_smul, SparseForm.eval_ofConst]
      ring
    · dsimp only [getD_cons_succ, getD_cons_zero]; ring
    · dsimp only [getD_cons_succ, getD_cons_zero]; ring
    · dsimp only [getD_cons_succ, getD_cons_zero]; ring
    · dsimp only [getD_cons_succ, getD_cons_zero]; ring
    · dsimp only [getD_cons_succ, getD_cons_zero]; ring
    · dsimp only [getD_cons_succ, getD_cons_zero]; ring

/-! ### Endpoint certificates, dual linear functional accumulation, and sharing across an interval -/

/-- Integer-scaled certificate `(Z1, Z2, Z3, mu, nu)` with denominator scale `certScale > 0`. -/
structure EndpointCert where
  certScale : Int
  z1 : PDWitness
  z2 : PDWitness
  z3 : PDWitness
  mu : List Int
  nu : List Int
  deriving DecidableEq, Repr

def accumMatrixInt (n : Nat) (acc : Acc30) (mRows : List (List Int))
    (fRows : List (List (SparseForm Int))) : Acc30 :=
  (List.finRange n).foldl (fun a r =>
    (List.finRange n).foldl (fun b c =>
      b.addScaledForm (matEntry mRows r.val c.val)
        ((fRows.getD r.val []).getD c.val SparseForm.zero)) a) acc

def accumListInt (n : Nat) (acc : Acc30) (weights : List Int)
    (forms : List (SparseForm Int)) : Acc30 :=
  (List.finRange n).foldl (fun a i =>
    a.addScaledForm (weights.getD i.val 0) (forms.getD i.val SparseForm.zero)) acc

def accumDualInt (cert : EndpointCert) (sysI : ScaledSystemInt) : Acc30 :=
  let a1 := accumMatrixInt 11 Acc30.zero cert.z1.mRows sysI.gram11
  let a2 := accumMatrixInt 3 a1 cert.z2.mRows sysI.mixed3
  let a3 := accumMatrixInt 2 a2 cert.z3.mRows sysI.grad2
  let a4 := accumListInt 3 a3 cert.mu sysI.equations
  accumListInt sysI.inequalities.length a4 cert.nu sysI.inequalities

def checkEndpointScaled (cert : EndpointCert) (sysI : ScaledSystemInt) : Bool :=
  decide (0 < cert.certScale) &&
  checkPDWitness 11 cert.z1 &&
  checkPDWitness 3 cert.z2 &&
  checkPDWitness 2 cert.z3 &&
  (cert.mu.length == 3) &&
  (cert.nu.length == sysI.inequalities.length) &&
  cert.nu.all (fun w => decide (0 ≤ w)) &&
  let total := accumDualInt cert sysI
  total.allVarsZero && decide (total.c < 0)

def checkMatrixSharing (n : Nat) (sLo : Int) (mLo : List (List Int))
    (fLo : List (List (SparseForm Int)))
    (sHi : Int) (mHi : List (List Int)) (fHi : List (List (SparseForm Int))) : Bool :=
  (List.finRange n).all (fun r =>
    (List.finRange n).all (fun c =>
      let qLo := (fLo.getD r.val []).getD c.val SparseForm.zero
      let qHi := (fHi.getD r.val []).getD c.val SparseForm.zero
      (Acc30.ofForm qLo == Acc30.ofForm qHi) ||
        (matEntry mLo r.val c.val * sHi == matEntry mHi r.val c.val * sLo)))

def checkListSharing (n : Nat) (sLo : Int) (wLo : List Int) (fLo : List (SparseForm Int))
    (sHi : Int) (wHi : List Int) (fHi : List (SparseForm Int)) : Bool :=
  (List.finRange n).all (fun i =>
    let qLo := fLo.getD i.val SparseForm.zero
    let qHi := fHi.getD i.val SparseForm.zero
    (Acc30.ofForm qLo == Acc30.ofForm qHi) ||
      (wLo.getD i.val 0 * sHi == wHi.getD i.val 0 * sLo))

/-- Paired endpoint certificates for a single cell `cell` on `[xLo, xHi]`, scaled by a common
system denominator `sysScale > 0`. -/
structure CellPairCert where
  cell : RelaxedCell
  sysScale : Int
  lo : EndpointCert
  hi : EndpointCert
  deriving DecidableEq, Repr

def checkCellPairCert (beta : ℚ) (alpha gamma : ℚ × ℚ) (xLo tLo xHi tHi : ℚ)
    (cp : CellPairCert) : Bool :=
  decide (0 < cp.sysScale) &&
  (cp.cell.mLo ≤ cp.cell.mHi) &&
  (cp.cell.cLo ≤ cp.cell.cHi) &&
  (match cp.cell.pHi with | none => true | some ph => decide (cp.cell.pLo ≤ ph)) &&
  let sysLoQ := buildRelaxedSystem (F := ℚ) beta alpha gamma xLo tLo cp.cell
  let sysHiQ := buildRelaxedSystem (F := ℚ) beta alpha gamma xHi tHi cp.cell
  match scaleSystemExact cp.sysScale sysLoQ, scaleSystemExact cp.sysScale sysHiQ with
  | some sysLoI, some sysHiI =>
    checkEndpointScaled cp.lo sysLoI &&
    checkEndpointScaled cp.hi sysHiI &&
    checkMatrixSharing 11 cp.lo.certScale cp.lo.z1.mRows sysLoI.gram11
      cp.hi.certScale cp.hi.z1.mRows sysHiI.gram11 &&
    checkMatrixSharing 3 cp.lo.certScale cp.lo.z2.mRows sysLoI.mixed3
      cp.hi.certScale cp.hi.z2.mRows sysHiI.mixed3 &&
    checkMatrixSharing 2 cp.lo.certScale cp.lo.z3.mRows sysLoI.grad2
      cp.hi.certScale cp.hi.z3.mRows sysHiI.grad2 &&
    checkListSharing 3 cp.lo.certScale cp.lo.mu sysLoI.equations
      cp.hi.certScale cp.hi.mu sysHiI.equations &&
    checkListSharing sysLoI.inequalities.length cp.lo.certScale cp.lo.nu sysLoI.inequalities
      cp.hi.certScale cp.hi.nu sysHiI.inequalities
  | _, _ => false

private lemma foldl_finRange_evalReal {n : Nat} (f : Fin n → Int × SparseForm Int)
    (v : Fin 29 → ℝ) (init : Acc30) :
    ((List.finRange n).foldl (fun a i => a.addScaledForm (f i).1 (f i).2) init).evalReal v =
      init.evalReal v +
        ∑ i : Fin n, ((f i).1 : ℝ) * ((f i).2.map (Int.cast : Int → ℝ)).eval v := by
  have hgen :
      ∀ (xs : List (Fin n)) (acc : Acc30),
        (xs.foldl (fun a i => a.addScaledForm (f i).1 (f i).2) acc).evalReal v =
          acc.evalReal v +
            (xs.map (fun i => ((f i).1 : ℝ) * ((f i).2.map (Int.cast : Int → ℝ)).eval v)).sum := by
    intro xs
    induction xs with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih, Acc30.evalReal_addScaledForm]
      ring
  rw [hgen (List.finRange n) init, Fin.sum_univ_def]

private lemma accumMatrixInt_evalReal (n : Nat) (acc : Acc30) (mRows : List (List Int))
    (fRows : List (List (SparseForm Int))) (v : Fin 29 → ℝ) :
    (accumMatrixInt n acc mRows fRows).evalReal v =
      acc.evalReal v +
        ∑ r : Fin n, ∑ c : Fin n,
          (matEntry mRows r.val c.val : ℝ) *
            (((fRows.getD r.val []).getD c.val SparseForm.zero).map (Int.cast : Int → ℝ)).eval v := by
  unfold accumMatrixInt
  have hgen :
      ∀ (rs : List (Fin n)) (a0 : Acc30),
        (rs.foldl (fun a r =>
          (List.finRange n).foldl (fun b c =>
            b.addScaledForm (matEntry mRows r.val c.val)
              ((fRows.getD r.val []).getD c.val SparseForm.zero)) a) a0).evalReal v =
        a0.evalReal v +
          (rs.map (fun r => ∑ c : Fin n,
            (matEntry mRows r.val c.val : ℝ) *
              (((fRows.getD r.val []).getD c.val SparseForm.zero).map (Int.cast : Int → ℝ)).eval v)).sum := by
    intro rs
    induction rs with
    | nil => intro a0; simp
    | cons r rs ih =>
      intro a0
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih]
      have hrow := foldl_finRange_evalReal
        (fun c : Fin n => (matEntry mRows r.val c.val, (fRows.getD r.val []).getD c.val SparseForm.zero))
        v a0
      dsimp only at hrow
      rw [hrow]
      ring
  rw [hgen (List.finRange n) acc, Fin.sum_univ_def]

private lemma accumListInt_evalReal (n : Nat) (acc : Acc30) (weights : List Int)
    (forms : List (SparseForm Int)) (v : Fin 29 → ℝ) :
    (accumListInt n acc weights forms).evalReal v =
      acc.evalReal v +
        ∑ i : Fin n,
          (weights.getD i.val 0 : ℝ) *
            ((forms.getD i.val SparseForm.zero).map (Int.cast : Int → ℝ)).eval v := by
  unfold accumListInt
  exact foldl_finRange_evalReal
    (fun i : Fin n => (weights.getD i.val 0, forms.getD i.val SparseForm.zero)) v acc

/-- Real dual functional $L(v)$ associated with an `EndpointCert` on a real `RelaxedSystemForms ℝ`. -/
noncomputable def realDualEval (cert : EndpointCert) (sysR : RelaxedSystemForms ℝ)
    (v : Fin 29 → ℝ) : ℝ :=
  (1 / (cert.certScale : ℝ)) * (
    (∑ r : Fin 11, ∑ c : Fin 11, (matEntry cert.z1.mRows r.val c.val : ℝ) * (sysR.gram11 r c).eval v) +
    (∑ r : Fin 3, ∑ c : Fin 3, (matEntry cert.z2.mRows r.val c.val : ℝ) * (sysR.mixed3 r c).eval v) +
    (∑ r : Fin 2, ∑ c : Fin 2, (matEntry cert.z3.mRows r.val c.val : ℝ) * (sysR.grad2 r c).eval v) +
    (∑ l : Fin 3, (cert.mu.getD l.val 0 : ℝ) * (sysR.equations l).eval v) +
    (∑ i : Fin sysR.inequalities.length,
      (cert.nu.getD i.val 0 : ℝ) * (sysR.inequalities.getD i.val SparseForm.zero).eval v))

private lemma checkEndpointScaled_dual_neg
    {beta : ℚ} {alpha gamma : ℚ × ℚ} {x t : ℚ} {C : RelaxedCell}
    {S : Int} (hS : 0 < S)
    {cert : EndpointCert} {sysI : ScaledSystemInt}
    (hscale : scaleSystemExact S (buildRelaxedSystem (F := ℚ) beta alpha gamma x t C) = some sysI)
    (hcert : checkEndpointScaled cert sysI = true) :
    0 < cert.certScale ∧
    checkPDWitness 11 cert.z1 = true ∧
    checkPDWitness 3 cert.z2 = true ∧
    checkPDWitness 2 cert.z3 = true ∧
    (∀ i : Nat, i < sysI.inequalities.length → 0 ≤ cert.nu.getD i 0) ∧
    ∃ κ : ℝ, 0 < κ ∧ ∀ v : Fin 29 → ℝ,
      realDualEval cert (buildRelaxedSystem (F := ℝ) beta alpha gamma (x : ℝ) (t : ℝ) C) v = -κ := by
  let sysQ := buildRelaxedSystem (F := ℚ) beta alpha gamma x t C
  let sysR := buildRelaxedSystem (F := ℝ) beta alpha gamma (x : ℝ) (t : ℝ) C
  unfold scaleSystemExact at hscale
  cases hg11 : scaleMatrixFormsExact 11 S sysQ.gram11 with
  | none => rw [hg11] at hscale; cases hscale
  | some g11 =>
    rw [hg11] at hscale
    cases hm3 : scaleMatrixFormsExact 3 S sysQ.mixed3 with
    | none => rw [hm3] at hscale; cases hscale
    | some m3 =>
      rw [hm3] at hscale
      cases hd2 : scaleMatrixFormsExact 2 S sysQ.grad2 with
      | none => rw [hd2] at hscale; cases hscale
      | some d2 =>
        rw [hd2] at hscale
        cases heqs : scaleFormListExact S ((List.finRange 3).map sysQ.equations) with
        | none => rw [heqs] at hscale; cases hscale
        | some eqs =>
          rw [heqs] at hscale
          cases hineqs : scaleFormListExact S sysQ.inequalities with
          | none => rw [hineqs] at hscale; cases hscale
          | some ineqs =>
            rw [hineqs] at hscale
            simp only [Option.some.injEq] at hscale
            subst hscale
            unfold checkEndpointScaled at hcert
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hcert
            rcases hcert with ⟨⟨⟨⟨⟨⟨⟨hcs, hz1⟩, hz2⟩, hz3⟩, hmu_len⟩, hnu_len⟩, hnu_nn⟩, hvars0, hc_neg⟩
            have hnu_get (i : Nat) (hi : i < ineqs.length) : 0 ≤ cert.nu.getD i 0 := by
              have hi' : i < cert.nu.length := hnu_len.symm ▸ hi
              exact hnu_nn _ (getD_mem_of_lt cert.nu i 0 hi')
            refine ⟨hcs, hz1, hz2, hz3, hnu_get, ?_⟩
            let total := accumDualInt cert ⟨g11, m3, d2, eqs, ineqs⟩
            have hSr : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
            have hcr : (0 : ℝ) < (cert.certScale : ℝ) := by exact_mod_cast hcs
            have htot_neg : (total.c : ℝ) < 0 := by exact_mod_cast hc_neg
            refine ⟨-(total.c : ℝ) / ((cert.certScale : ℝ) * (S : ℝ)),
              div_pos (by linarith) (mul_pos hcr hSr), fun v => ?_⟩
            have htot_eval : total.evalReal v = (total.c : ℝ) :=
              Acc30.evalReal_of_allVarsZero hvars0 v
            have hineq_len_QR : sysQ.inequalities.length = sysR.inequalities.length :=
              buildRelaxedSystem_ineq_length_eq beta alpha gamma x t (x : ℝ) (t : ℝ) C
            have hineq_len_I : ineqs.length = sysR.inequalities.length :=
              (scaleFormListExact_length sysQ.inequalities ineqs hineqs).trans hineq_len_QR
            have hexp :
                total.evalReal v =
                  (S : ℝ) * (cert.certScale : ℝ) * realDualEval cert sysR v := by
              dsimp only [total, accumDualInt]
              rw [accumListInt_evalReal, accumListInt_evalReal, accumMatrixInt_evalReal,
                accumMatrixInt_evalReal, accumMatrixInt_evalReal, Acc30.evalReal_zero, zero_add]
              have hb1 :
                  (∑ r : Fin 11, ∑ c : Fin 11, (matEntry cert.z1.mRows r.val c.val : ℝ) *
                    (((g11.getD r.val []).getD c.val SparseForm.zero).map (Int.cast : Int → ℝ)).eval v) =
                  (S : ℝ) * (∑ r : Fin 11, ∑ c : Fin 11, (matEntry cert.z1.mRows r.val c.val : ℝ) *
                    (sysR.gram11 r c).eval v) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl (fun r _ => ?_)
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl (fun c _ => ?_)
                rw [scaleMatrixFormsExact_sound hg11 r c v]
                dsimp only [sysQ, sysR, buildRelaxedSystem]
                rw [gram11Entry_ratCast_eval]
                ring
              have hb2 :
                  (∑ r : Fin 3, ∑ c : Fin 3, (matEntry cert.z2.mRows r.val c.val : ℝ) *
                    (((m3.getD r.val []).getD c.val SparseForm.zero).map (Int.cast : Int → ℝ)).eval v) =
                  (S : ℝ) * (∑ r : Fin 3, ∑ c : Fin 3, (matEntry cert.z2.mRows r.val c.val : ℝ) *
                    (sysR.mixed3 r c).eval v) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl (fun r _ => ?_)
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl (fun c _ => ?_)
                rw [scaleMatrixFormsExact_sound hm3 r c v]
                dsimp only [sysQ, sysR, buildRelaxedSystem]
                rw [mixed3Entry_ratCast_eval]
                ring
              have hb3 :
                  (∑ r : Fin 2, ∑ c : Fin 2, (matEntry cert.z3.mRows r.val c.val : ℝ) *
                    (((d2.getD r.val []).getD c.val SparseForm.zero).map (Int.cast : Int → ℝ)).eval v) =
                  (S : ℝ) * (∑ r : Fin 2, ∑ c : Fin 2, (matEntry cert.z3.mRows r.val c.val : ℝ) *
                    (sysR.grad2 r c).eval v) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl (fun r _ => ?_)
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl (fun c _ => ?_)
                rw [scaleMatrixFormsExact_sound hd2 r c v]
                dsimp only [sysQ, sysR, buildRelaxedSystem]
                rw [grad2Entry_ratCast_eval]
                ring
              have hbeq :
                  (∑ l : Fin 3, (cert.mu.getD l.val 0 : ℝ) *
                    ((eqs.getD l.val SparseForm.zero).map (Int.cast : Int → ℝ)).eval v) =
                  (S : ℝ) * (∑ l : Fin 3, (cert.mu.getD l.val 0 : ℝ) * (sysR.equations l).eval v) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl (fun l _ => ?_)
                have hl_len : l.val < ((List.finRange 3).map sysQ.equations).length := by
                  simp [l.isLt]
                rw [scaleFormListExact_getD_sound _ eqs l.val v heqs hl_len]
                have hget :
                    ((List.finRange 3).map sysQ.equations).getD l.val SparseForm.zero =
                      sysQ.equations l := by
                  rw [getD_map_eq sysQ.equations (List.finRange 3) l.val l SparseForm.zero
                    (by simp [l.isLt]),
                    getD_finRange 3 l.val l l.isLt]
                rw [hget, buildRelaxedSystem_eq_ratCast_eval]
                ring
              have hbineq :
                  (∑ i : Fin ineqs.length, (cert.nu.getD i.val 0 : ℝ) *
                    ((ineqs.getD i.val SparseForm.zero).map (Int.cast : Int → ℝ)).eval v) =
                  (S : ℝ) * (∑ i : Fin sysR.inequalities.length,
                    (cert.nu.getD i.val 0 : ℝ) *
                      (sysR.inequalities.getD i.val SparseForm.zero).eval v) := by
                rw [← Fin.sum_congr' _ hineq_len_I.symm, Finset.mul_sum]
                refine Finset.sum_congr rfl (fun i _ => ?_)
                have hiQ : i.val < sysQ.inequalities.length := lt_of_lt_of_eq i.isLt hineq_len_QR.symm
                dsimp only [Fin.val_cast]
                rw [scaleFormListExact_getD_sound sysQ.inequalities ineqs i.val v hineqs hiQ,
                  buildRelaxedSystem_ineq_ratCast_eval beta alpha gamma x t C i.val v hiQ]
                ring
              rw [hb1, hb2, hb3, hbeq, hbineq]
              unfold realDualEval
              field_simp [hcr.ne']
            rw [htot_eval] at hexp
            field_simp [hcr.ne', hSr.ne'] at hexp ⊢
            linarith

private lemma sharing_term_identity
    (v : Fin 29 → ℝ)
    {sLo sHi : Int} (hsLo : (0 : ℝ) < (sLo : ℝ)) (hsHi : (0 : ℝ) < (sHi : ℝ))
    {S : Int} (hS : (0 : ℝ) < (S : ℝ))
    {mLo mHi : Int} {qLoI qHiI : SparseForm Int}
    {q0 q1 qs : ℝ} {s : ℝ}
    (hq0 : ((qLoI.map (Int.cast : Int → ℝ)).eval v) = (S : ℝ) * q0)
    (hq1 : ((qHiI.map (Int.cast : Int → ℝ)).eval v) = (S : ℝ) * q1)
    (hqs : qs = (1 - s) * q0 + s * q1)
    (hshare : (Acc30.ofForm qLoI == Acc30.ofForm qHiI || mLo * sHi == mHi * sLo) = true) :
    ((1 - s) * ((mLo : ℝ) / (sLo : ℝ)) + s * ((mHi : ℝ) / (sHi : ℝ))) * qs =
      (1 - s) * (((mLo : ℝ) / (sLo : ℝ)) * q0) + s * (((mHi : ℝ) / (sHi : ℝ)) * q1) := by
  simp only [Bool.or_eq_true, beq_iff_eq] at hshare
  rcases hshare with hform | hmul
  · have hev : (Acc30.ofForm qLoI).evalReal v = (Acc30.ofForm qHiI).evalReal v := by rw [hform]
    rw [Acc30.evalReal_ofForm, Acc30.evalReal_ofForm, hq0, hq1] at hev
    have hq_eq : q0 = q1 := mul_left_cancel₀ hS.ne' hev
    rw [hqs, ← hq_eq]
    ring
  · have hmr : (mLo : ℝ) * (sHi : ℝ) = (mHi : ℝ) * (sLo : ℝ) := by exact_mod_cast hmul
    have hw_eq : (mLo : ℝ) / (sLo : ℝ) = (mHi : ℝ) / (sHi : ℝ) :=
      (div_eq_div_iff hsLo.ne' hsHi.ne').mpr hmr
    rw [hw_eq, hqs]
    ring

/-- **Lemma 5.3 & Corollary 5.4 (`checkCellPairCert_unsat_on_segment`)**: if
`checkCellPairCert beta alpha gamma xLo tLo xHi tHi cp = true`, then for every `s ∈ [0, 1]` and
every `v : Fin 29 → ℝ`, `SatisfiesRelaxedSystem` is refuted at
`((1 - s) * xLo + s * xHi, (1 - s) * tLo + s * tHi)`. -/
theorem checkCellPairCert_unsat_on_segment
    {beta : ℚ} {alpha gamma : ℚ × ℚ} {xLo tLo xHi tHi : ℚ} {cp : CellPairCert}
    (hcp : checkCellPairCert beta alpha gamma xLo tLo xHi tHi cp = true)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (v : Fin 29 → ℝ) :
    ¬ SatisfiesRelaxedSystem beta alpha gamma
        ((1 - s) * (xLo : ℝ) + s * (xHi : ℝ))
        ((1 - s) * (tLo : ℝ) + s * (tHi : ℝ)) cp.cell v := by
  unfold checkCellPairCert at hcp
  dsimp only at hcp
  cases hscLo : scaleSystemExact cp.sysScale
      (buildRelaxedSystem (F := ℚ) beta alpha gamma xLo tLo cp.cell) with
  | none => rw [hscLo] at hcp; simp at hcp
  | some sysLoI =>
    rw [hscLo] at hcp
    cases hscHi : scaleSystemExact cp.sysScale
        (buildRelaxedSystem (F := ℚ) beta alpha gamma xHi tHi cp.cell) with
    | none => rw [hscHi] at hcp; simp at hcp
    | some sysHiI =>
      rw [hscHi] at hcp
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcp
      rcases hcp with ⟨⟨hpre, _⟩, ⟨⟨⟨⟨⟨⟨hepLo, hepHi⟩, hshG11⟩, hshM3⟩, hshD2⟩, hshEq⟩, hshIneq⟩⟩
      rcases hpre with ⟨⟨hS_pos, _⟩, _⟩
      obtain ⟨hcsLo, hz1Lo, hz2Lo, hz3Lo, hnuLo, κLo, hκLo_pos, hdualLo⟩ :=
        checkEndpointScaled_dual_neg hS_pos hscLo hepLo
      obtain ⟨hcsHi, hz1Hi, hz2Hi, hz3Hi, hnuHi, κHi, hκHi_pos, hdualHi⟩ :=
        checkEndpointScaled_dual_neg hS_pos hscHi hepHi
      intro hsat
      rcases hsat with ⟨hpsd11, hpsd3, hpsd2, heqs_sat, hineqs_sat⟩
      let xs := (1 - s) * (xLo : ℝ) + s * (xHi : ℝ)
      let ts := (1 - s) * (tLo : ℝ) + s * (tHi : ℝ)
      let sys0 := buildRelaxedSystem (F := ℝ) beta alpha gamma (xLo : ℝ) (tLo : ℝ) cp.cell
      let sys1 := buildRelaxedSystem (F := ℝ) beta alpha gamma (xHi : ℝ) (tHi : ℝ) cp.cell
      let syss := buildRelaxedSystem (F := ℝ) beta alpha gamma xs ts cp.cell
      have hsLo_r : (0 : ℝ) < (cp.lo.certScale : ℝ) := by exact_mod_cast hcsLo
      have hsHi_r : (0 : ℝ) < (cp.hi.certScale : ℝ) := by exact_mod_cast hcsHi
      have hSr : (0 : ℝ) < (cp.sysScale : ℝ) := by exact_mod_cast hS_pos
      have h1ms : 0 ≤ 1 - s := by linarith
      -- Step 1: nonnegativity of both endpoint duals evaluated AGAINST `syss`? No: evaluate the
      -- convex-combination multipliers `(1 - s) * Γ0 + s * Γ1` against `syss`!
      have hineq_len0s : sys0.inequalities.length = syss.inequalities.length := by
        dsimp [sys0, syss, buildRelaxedSystem]; cases cp.cell.pHi <;> rfl
      have hineq_len1s : sys1.inequalities.length = syss.inequalities.length := by
        dsimp [sys1, syss, buildRelaxedSystem]; cases cp.cell.pHi <;> rfl
      -- Nonnegativity of `realDualEval cp.lo syss v` and `realDualEval cp.hi syss v`!
      -- Wait: look! Both `cp.lo` AND `cp.hi` have PD matrices `Z` and nonnegative `nu`!
      -- So `realDualEval cp.lo syss v ≥ 0` AND `realDualEval cp.hi syss v ≥ 0`, AND EVEN SIMPLER:
      -- `(1 - s) * realDualEval cp.lo syss v + s * realDualEval cp.hi syss v ≥ 0`, Wait — NO!
      -- `(1 - s) * ω0 + s * ω1` has `Z_k^s = (1 - s) * Z_k^0 + s * Z_k^1`, so
      -- `⟨Z_k^s, G_k^s(v)⟩ = (1 - s) * ⟨Z_k^0, G_k^s(v)⟩ + s * ⟨Z_k^1, G_k^s(v)⟩`, which IS
      -- LITERALLY `(1 - s) * realDualEval cp.lo syss v + s * realDualEval cp.hi syss v`!!
      have hLo_syss_nn : 0 ≤ realDualEval cp.lo syss v := by
        unfold realDualEval
        refine mul_nonneg (one_div_pos.mpr hsLo_r).le ?_
        have h1 := pdWitness_trace_nonneg hz1Lo hpsd11
        have h2 := pdWitness_trace_nonneg hz2Lo hpsd3
        have h3 := pdWitness_trace_nonneg hz3Lo hpsd2
        have h4 : (∑ l : Fin 3, (cp.lo.mu.getD l.val 0 : ℝ) * (syss.equations l).eval v) = 0 := by
          refine Finset.sum_eq_zero (fun l _ => ?_)
          rw [heqs_sat l, mul_zero]
        have h5 : 0 ≤ ∑ i : Fin syss.inequalities.length,
            (cp.lo.nu.getD i.val 0 : ℝ) * (syss.inequalities.getD i.val SparseForm.zero).eval v := by
          refine Finset.sum_nonneg (fun i _ => ?_)
          have hi_lo : i.val < sysLoI.inequalities.length := by
            rw [scaleSystemExact_ineq_length hscLo,
              buildRelaxedSystem_ineq_length_eq beta alpha gamma xLo tLo xs ts cp.cell]
            exact i.isLt
          have hw_nn : (0 : ℝ) ≤ (cp.lo.nu.getD i.val 0 : ℝ) := by exact_mod_cast hnuLo i.val hi_lo
          have hf_mem : syss.inequalities.getD i.val SparseForm.zero ∈ syss.inequalities :=
            getD_mem_of_lt syss.inequalities i.val SparseForm.zero i.isLt
          exact mul_nonneg hw_nn (hineqs_sat _ hf_mem)
        linarith
      have hHi_syss_nn : 0 ≤ realDualEval cp.hi syss v := by
        unfold realDualEval
        refine mul_nonneg (one_div_pos.mpr hsHi_r).le ?_
        have h1 := pdWitness_trace_nonneg hz1Hi hpsd11
        have h2 := pdWitness_trace_nonneg hz2Hi hpsd3
        have h3 := pdWitness_trace_nonneg hz3Hi hpsd2
        have h4 : (∑ l : Fin 3, (cp.hi.mu.getD l.val 0 : ℝ) * (syss.equations l).eval v) = 0 := by
          refine Finset.sum_eq_zero (fun l _ => ?_)
          rw [heqs_sat l, mul_zero]
        have h5 : 0 ≤ ∑ i : Fin syss.inequalities.length,
            (cp.hi.nu.getD i.val 0 : ℝ) * (syss.inequalities.getD i.val SparseForm.zero).eval v := by
          refine Finset.sum_nonneg (fun i _ => ?_)
          have hi_hi : i.val < sysHiI.inequalities.length := by
            rw [scaleSystemExact_ineq_length hscHi,
              buildRelaxedSystem_ineq_length_eq beta alpha gamma xHi tHi xs ts cp.cell]
            exact i.isLt
          have hw_nn : (0 : ℝ) ≤ (cp.hi.nu.getD i.val 0 : ℝ) := by exact_mod_cast hnuHi i.val hi_hi
          have hf_mem : syss.inequalities.getD i.val SparseForm.zero ∈ syss.inequalities :=
            getD_mem_of_lt syss.inequalities i.val SparseForm.zero i.isLt
          exact mul_nonneg hw_nn (hineqs_sat _ hf_mem)
        linarith
      have hcomb_nn : 0 ≤ (1 - s) * realDualEval cp.lo syss v + s * realDualEval cp.hi syss v :=
        add_nonneg (mul_nonneg h1ms hLo_syss_nn) (mul_nonneg hs0 hHi_syss_nn)
      -- Step 2: By the sharing condition, `(1 - s) * realDualEval cp.lo syss v + s * realDualEval cp.hi syss v`
      -- equals `(1 - s) * realDualEval cp.lo sys0 v + s * realDualEval cp.hi sys1 v = -((1 - s) * κLo + s * κHi) < 0`!
      unfold scaleSystemExact at hscLo hscHi
      cases hg11Lo : scaleMatrixFormsExact 11 cp.sysScale _ with
      | none => rw [hg11Lo] at hscLo; cases hscLo
      | some g11Lo =>
      rw [hg11Lo] at hscLo
      cases hm3Lo : scaleMatrixFormsExact 3 cp.sysScale _ with
      | none => rw [hm3Lo] at hscLo; cases hscLo
      | some m3Lo =>
      rw [hm3Lo] at hscLo
      cases hd2Lo : scaleMatrixFormsExact 2 cp.sysScale _ with
      | none => rw [hd2Lo] at hscLo; cases hscLo
      | some d2Lo =>
      rw [hd2Lo] at hscLo
      cases heqLo : scaleFormListExact cp.sysScale _ with
      | none => rw [heqLo] at hscLo; cases hscLo
      | some eqLo =>
      rw [heqLo] at hscLo
      cases hinLo : scaleFormListExact cp.sysScale _ with
      | none => rw [hinLo] at hscLo; cases hscLo
      | some inLo =>
      rw [hinLo] at hscLo; simp only [Option.some.injEq] at hscLo; subst hscLo
      cases hg11Hi : scaleMatrixFormsExact 11 cp.sysScale _ with
      | none => rw [hg11Hi] at hscHi; cases hscHi
      | some g11Hi =>
      rw [hg11Hi] at hscHi
      cases hm3Hi : scaleMatrixFormsExact 3 cp.sysScale _ with
      | none => rw [hm3Hi] at hscHi; cases hscHi
      | some m3Hi =>
      rw [hm3Hi] at hscHi
      cases hd2Hi : scaleMatrixFormsExact 2 cp.sysScale _ with
      | none => rw [hd2Hi] at hscHi; cases hscHi
      | some d2Hi =>
      rw [hd2Hi] at hscHi
      cases heqHi : scaleFormListExact cp.sysScale _ with
      | none => rw [heqHi] at hscHi; cases hscHi
      | some eqHi =>
      rw [heqHi] at hscHi
      cases hinHi : scaleFormListExact cp.sysScale _ with
      | none => rw [hinHi] at hscHi; cases hscHi
      | some inHi =>
      rw [hinHi] at hscHi; simp only [Option.some.injEq] at hscHi; subst hscHi
      unfold checkMatrixSharing at hshG11 hshM3 hshD2
      unfold checkListSharing at hshEq hshIneq
      simp only [List.all_eq_true] at hshG11 hshM3 hshD2 hshEq hshIneq
      have hG11_eq :
          (∑ r : Fin 11, ∑ c : Fin 11,
            ((1 - s) * ((matEntry cp.lo.z1.mRows r.val c.val : ℝ) / (cp.lo.certScale : ℝ)) +
              s * ((matEntry cp.hi.z1.mRows r.val c.val : ℝ) / (cp.hi.certScale : ℝ))) *
            (syss.gram11 r c).eval v) =
          (1 - s) * (∑ r : Fin 11, ∑ c : Fin 11,
            ((matEntry cp.lo.z1.mRows r.val c.val : ℝ) / (cp.lo.certScale : ℝ)) * (sys0.gram11 r c).eval v) +
          s * (∑ r : Fin 11, ∑ c : Fin 11,
            ((matEntry cp.hi.z1.mRows r.val c.val : ℝ) / (cp.hi.certScale : ℝ)) * (sys1.gram11 r c).eval v) := by
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun c _ => ?_))
        refine sharing_term_identity v hsLo_r hsHi_r hSr ?_ ?_
          (gram11Entry_convex_eval beta (xLo : ℝ) (xHi : ℝ) s r c v)
          (hshG11 r (List.mem_finRange r) c (List.mem_finRange c))
        · rw [scaleMatrixFormsExact_sound hg11Lo r c v]; dsimp only [sys0, buildRelaxedSystem]; rw [gram11Entry_ratCast_eval]
        · rw [scaleMatrixFormsExact_sound hg11Hi r c v]; dsimp only [sys1, buildRelaxedSystem]; rw [gram11Entry_ratCast_eval]
      have hM3_eq :
          (∑ r : Fin 3, ∑ c : Fin 3,
            ((1 - s) * ((matEntry cp.lo.z2.mRows r.val c.val : ℝ) / (cp.lo.certScale : ℝ)) +
              s * ((matEntry cp.hi.z2.mRows r.val c.val : ℝ) / (cp.hi.certScale : ℝ))) *
            (syss.mixed3 r c).eval v) =
          (1 - s) * (∑ r : Fin 3, ∑ c : Fin 3,
            ((matEntry cp.lo.z2.mRows r.val c.val : ℝ) / (cp.lo.certScale : ℝ)) * (sys0.mixed3 r c).eval v) +
          s * (∑ r : Fin 3, ∑ c : Fin 3,
            ((matEntry cp.hi.z2.mRows r.val c.val : ℝ) / (cp.hi.certScale : ℝ)) * (sys1.mixed3 r c).eval v) := by
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun c _ => ?_))
        dsimp only [syss, sys0, sys1, buildRelaxedSystem]; ring
      have hD2_eq :
          (∑ r : Fin 2, ∑ c : Fin 2,
            ((1 - s) * ((matEntry cp.lo.z3.mRows r.val c.val : ℝ) / (cp.lo.certScale : ℝ)) +
              s * ((matEntry cp.hi.z3.mRows r.val c.val : ℝ) / (cp.hi.certScale : ℝ))) *
            (syss.grad2 r c).eval v) =
          (1 - s) * (∑ r : Fin 2, ∑ c : Fin 2,
            ((matEntry cp.lo.z3.mRows r.val c.val : ℝ) / (cp.lo.certScale : ℝ)) * (sys0.grad2 r c).eval v) +
          s * (∑ r : Fin 2, ∑ c : Fin 2,
            ((matEntry cp.hi.z3.mRows r.val c.val : ℝ) / (cp.hi.certScale : ℝ)) * (sys1.grad2 r c).eval v) := by
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun c _ => ?_))
        dsimp only [syss, sys0, sys1, buildRelaxedSystem]; ring
      have hEq_eq :
          (∑ l : Fin 3,
            ((1 - s) * ((cp.lo.mu.getD l.val 0 : ℝ) / (cp.lo.certScale : ℝ)) +
              s * ((cp.hi.mu.getD l.val 0 : ℝ) / (cp.hi.certScale : ℝ))) *
            (syss.equations l).eval v) =
          (1 - s) * (∑ l : Fin 3,
            ((cp.lo.mu.getD l.val 0 : ℝ) / (cp.lo.certScale : ℝ)) * (sys0.equations l).eval v) +
          s * (∑ l : Fin 3,
            ((cp.hi.mu.getD l.val 0 : ℝ) / (cp.hi.certScale : ℝ)) * (sys1.equations l).eval v) := by
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun l _ => ?_)
        fin_cases l <;> (dsimp [syss, sys0, sys1, buildRelaxedSystem]; ring)
      have hinLo_len : inLo.length = syss.inequalities.length := by
        rw [scaleFormListExact_length _ _ hinLo]
        exact buildRelaxedSystem_ineq_length_eq beta alpha gamma xLo tLo xs ts cp.cell
      have hIneq_eq :
          (∑ i : Fin syss.inequalities.length,
            ((1 - s) * ((cp.lo.nu.getD i.val 0 : ℝ) / (cp.lo.certScale : ℝ)) +
              s * ((cp.hi.nu.getD i.val 0 : ℝ) / (cp.hi.certScale : ℝ))) *
            (syss.inequalities.getD i.val SparseForm.zero).eval v) =
          (1 - s) * (∑ i : Fin sys0.inequalities.length,
            ((cp.lo.nu.getD i.val 0 : ℝ) / (cp.lo.certScale : ℝ)) *
              (sys0.inequalities.getD i.val SparseForm.zero).eval v) +
          s * (∑ i : Fin sys1.inequalities.length,
            ((cp.hi.nu.getD i.val 0 : ℝ) / (cp.hi.certScale : ℝ)) *
              (sys1.inequalities.getD i.val SparseForm.zero).eval v) := by
        rw [← Fin.sum_congr' _ hineq_len0s.symm, ← Fin.sum_congr' _ hineq_len1s.symm]
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        let iLo : Fin inLo.length := ⟨i.val, lt_of_lt_of_eq i.isLt hinLo_len.symm⟩
        have hi0 : i.val < sys0.inequalities.length := lt_of_lt_of_eq i.isLt hineq_len0s.symm
        have hiQ0 : i.val < (buildRelaxedSystem (F := ℚ) beta alpha gamma xLo tLo cp.cell).inequalities.length := by
          rw [buildRelaxedSystem_ineq_length_eq beta alpha gamma xLo tLo (xLo : ℝ) (tLo : ℝ) cp.cell]
          exact hi0
        have hiQ1 : i.val < (buildRelaxedSystem (F := ℚ) beta alpha gamma xHi tHi cp.cell).inequalities.length := by
          rw [buildRelaxedSystem_ineq_length_eq beta alpha gamma xHi tHi xs ts cp.cell]
          exact i.isLt
        refine sharing_term_identity v hsLo_r hsHi_r hSr ?_ ?_
          (buildRelaxedSystem_ineq_convex_eval beta alpha gamma (xLo : ℝ) (tLo : ℝ) (xHi : ℝ) (tHi : ℝ)
            s cp.cell i.val v hi0)
          (hshIneq iLo (List.mem_finRange iLo))
        · rw [scaleFormListExact_getD_sound _ inLo i.val v hinLo hiQ0,
            buildRelaxedSystem_ineq_ratCast_eval beta alpha gamma xLo tLo cp.cell i.val v hiQ0]
          rfl
        · rw [scaleFormListExact_getD_sound _ inHi i.val v hinHi hiQ1,
            buildRelaxedSystem_ineq_ratCast_eval beta alpha gamma xHi tHi cp.cell i.val v hiQ1]
          rfl
      have hdual_interp :
          (1 - s) * realDualEval cp.lo syss v + s * realDualEval cp.hi syss v =
            (1 - s) * realDualEval cp.lo sys0 v + s * realDualEval cp.hi sys1 v := by
        have hlin11 :
            (1 - s) * ((1 / (cp.lo.certScale : ℝ)) * ∑ r : Fin 11, ∑ c : Fin 11,
                (matEntry cp.lo.z1.mRows r.val c.val : ℝ) * (syss.gram11 r c).eval v) +
              s * ((1 / (cp.hi.certScale : ℝ)) * ∑ r : Fin 11, ∑ c : Fin 11,
                (matEntry cp.hi.z1.mRows r.val c.val : ℝ) * (syss.gram11 r c).eval v) =
            ∑ r : Fin 11, ∑ c : Fin 11,
              ((1 - s) * ((matEntry cp.lo.z1.mRows r.val c.val : ℝ) / (cp.lo.certScale : ℝ)) +
                s * ((matEntry cp.hi.z1.mRows r.val c.val : ℝ) / (cp.hi.certScale : ℝ))) *
              (syss.gram11 r c).eval v := by
          simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun c _ => by ring))
        have hlin3 :
            (1 - s) * ((1 / (cp.lo.certScale : ℝ)) * ∑ r : Fin 3, ∑ c : Fin 3,
                (matEntry cp.lo.z2.mRows r.val c.val : ℝ) * (syss.mixed3 r c).eval v) +
              s * ((1 / (cp.hi.certScale : ℝ)) * ∑ r : Fin 3, ∑ c : Fin 3,
                (matEntry cp.hi.z2.mRows r.val c.val : ℝ) * (syss.mixed3 r c).eval v) =
            ∑ r : Fin 3, ∑ c : Fin 3,
              ((1 - s) * ((matEntry cp.lo.z2.mRows r.val c.val : ℝ) / (cp.lo.certScale : ℝ)) +
                s * ((matEntry cp.hi.z2.mRows r.val c.val : ℝ) / (cp.hi.certScale : ℝ))) *
              (syss.mixed3 r c).eval v := by
          simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun c _ => by ring))
        have hlin2 :
            (1 - s) * ((1 / (cp.lo.certScale : ℝ)) * ∑ r : Fin 2, ∑ c : Fin 2,
                (matEntry cp.lo.z3.mRows r.val c.val : ℝ) * (syss.grad2 r c).eval v) +
              s * ((1 / (cp.hi.certScale : ℝ)) * ∑ r : Fin 2, ∑ c : Fin 2,
                (matEntry cp.hi.z3.mRows r.val c.val : ℝ) * (syss.grad2 r c).eval v) =
            ∑ r : Fin 2, ∑ c : Fin 2,
              ((1 - s) * ((matEntry cp.lo.z3.mRows r.val c.val : ℝ) / (cp.lo.certScale : ℝ)) +
                s * ((matEntry cp.hi.z3.mRows r.val c.val : ℝ) / (cp.hi.certScale : ℝ))) *
              (syss.grad2 r c).eval v := by
          simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun c _ => by ring))
        have hlinEq :
            (1 - s) * ((1 / (cp.lo.certScale : ℝ)) * ∑ l : Fin 3,
                (cp.lo.mu.getD l.val 0 : ℝ) * (syss.equations l).eval v) +
              s * ((1 / (cp.hi.certScale : ℝ)) * ∑ l : Fin 3,
                (cp.hi.mu.getD l.val 0 : ℝ) * (syss.equations l).eval v) =
            ∑ l : Fin 3,
              ((1 - s) * ((cp.lo.mu.getD l.val 0 : ℝ) / (cp.lo.certScale : ℝ)) +
                s * ((cp.hi.mu.getD l.val 0 : ℝ) / (cp.hi.certScale : ℝ))) *
              (syss.equations l).eval v := by
          simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun l _ => by ring)
        have hlinIn :
            (1 - s) * ((1 / (cp.lo.certScale : ℝ)) * ∑ i : Fin syss.inequalities.length,
                (cp.lo.nu.getD i.val 0 : ℝ) * (syss.inequalities.getD i.val SparseForm.zero).eval v) +
              s * ((1 / (cp.hi.certScale : ℝ)) * ∑ i : Fin syss.inequalities.length,
                (cp.hi.nu.getD i.val 0 : ℝ) * (syss.inequalities.getD i.val SparseForm.zero).eval v) =
            ∑ i : Fin syss.inequalities.length,
              ((1 - s) * ((cp.lo.nu.getD i.val 0 : ℝ) / (cp.lo.certScale : ℝ)) +
                s * ((cp.hi.nu.getD i.val 0 : ℝ) / (cp.hi.certScale : ℝ))) *
              (syss.inequalities.getD i.val SparseForm.zero).eval v := by
          simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun i _ => by ring)
        have hr0_11 :
            (1 / (cp.lo.certScale : ℝ)) * (∑ r : Fin 11, ∑ c : Fin 11,
              (matEntry cp.lo.z1.mRows r.val c.val : ℝ) * (sys0.gram11 r c).eval v) =
            ∑ r : Fin 11, ∑ c : Fin 11,
              ((matEntry cp.lo.z1.mRows r.val c.val : ℝ) / (cp.lo.certScale : ℝ)) * (sys0.gram11 r c).eval v := by
          simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun c _ => by ring))
        have hr1_11 :
            (1 / (cp.hi.certScale : ℝ)) * (∑ r : Fin 11, ∑ c : Fin 11,
              (matEntry cp.hi.z1.mRows r.val c.val : ℝ) * (sys1.gram11 r c).eval v) =
            ∑ r : Fin 11, ∑ c : Fin 11,
              ((matEntry cp.hi.z1.mRows r.val c.val : ℝ) / (cp.hi.certScale : ℝ)) * (sys1.gram11 r c).eval v := by
          simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun c _ => by ring))
        have hr0_3 :
            (1 / (cp.lo.certScale : ℝ)) * (∑ r : Fin 3, ∑ c : Fin 3,
              (matEntry cp.lo.z2.mRows r.val c.val : ℝ) * (sys0.mixed3 r c).eval v) =
            ∑ r : Fin 3, ∑ c : Fin 3,
              ((matEntry cp.lo.z2.mRows r.val c.val : ℝ) / (cp.lo.certScale : ℝ)) * (sys0.mixed3 r c).eval v := by
          simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun c _ => by ring))
        have hr1_3 :
            (1 / (cp.hi.certScale : ℝ)) * (∑ r : Fin 3, ∑ c : Fin 3,
              (matEntry cp.hi.z2.mRows r.val c.val : ℝ) * (sys1.mixed3 r c).eval v) =
            ∑ r : Fin 3, ∑ c : Fin 3,
              ((matEntry cp.hi.z2.mRows r.val c.val : ℝ) / (cp.hi.certScale : ℝ)) * (sys1.mixed3 r c).eval v := by
          simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun c _ => by ring))
        have hr0_2 :
            (1 / (cp.lo.certScale : ℝ)) * (∑ r : Fin 2, ∑ c : Fin 2,
              (matEntry cp.lo.z3.mRows r.val c.val : ℝ) * (sys0.grad2 r c).eval v) =
            ∑ r : Fin 2, ∑ c : Fin 2,
              ((matEntry cp.lo.z3.mRows r.val c.val : ℝ) / (cp.lo.certScale : ℝ)) * (sys0.grad2 r c).eval v := by
          simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun c _ => by ring))
        have hr1_2 :
            (1 / (cp.hi.certScale : ℝ)) * (∑ r : Fin 2, ∑ c : Fin 2,
              (matEntry cp.hi.z3.mRows r.val c.val : ℝ) * (sys1.grad2 r c).eval v) =
            ∑ r : Fin 2, ∑ c : Fin 2,
              ((matEntry cp.hi.z3.mRows r.val c.val : ℝ) / (cp.hi.certScale : ℝ)) * (sys1.grad2 r c).eval v := by
          simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun c _ => by ring))
        have hr0_eq :
            (1 / (cp.lo.certScale : ℝ)) * (∑ l : Fin 3,
              (cp.lo.mu.getD l.val 0 : ℝ) * (sys0.equations l).eval v) =
            ∑ l : Fin 3, ((cp.lo.mu.getD l.val 0 : ℝ) / (cp.lo.certScale : ℝ)) * (sys0.equations l).eval v := by
          simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun l _ => by ring)
        have hr1_eq :
            (1 / (cp.hi.certScale : ℝ)) * (∑ l : Fin 3,
              (cp.hi.mu.getD l.val 0 : ℝ) * (sys1.equations l).eval v) =
            ∑ l : Fin 3, ((cp.hi.mu.getD l.val 0 : ℝ) / (cp.hi.certScale : ℝ)) * (sys1.equations l).eval v := by
          simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun l _ => by ring)
        have hr0_in :
            (1 / (cp.lo.certScale : ℝ)) * (∑ i : Fin sys0.inequalities.length,
              (cp.lo.nu.getD i.val 0 : ℝ) * (sys0.inequalities.getD i.val SparseForm.zero).eval v) =
            ∑ i : Fin sys0.inequalities.length,
              ((cp.lo.nu.getD i.val 0 : ℝ) / (cp.lo.certScale : ℝ)) *
                (sys0.inequalities.getD i.val SparseForm.zero).eval v := by
          simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun i _ => by ring)
        have hr1_in :
            (1 / (cp.hi.certScale : ℝ)) * (∑ i : Fin sys1.inequalities.length,
              (cp.hi.nu.getD i.val 0 : ℝ) * (sys1.inequalities.getD i.val SparseForm.zero).eval v) =
            ∑ i : Fin sys1.inequalities.length,
              ((cp.hi.nu.getD i.val 0 : ℝ) / (cp.hi.certScale : ℝ)) *
                (sys1.inequalities.getD i.val SparseForm.zero).eval v := by
          simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun i _ => by ring)
        calc (1 - s) * realDualEval cp.lo syss v + s * realDualEval cp.hi syss v
            = ((1 - s) * ((1 / (cp.lo.certScale : ℝ)) * ∑ r : Fin 11, ∑ c : Fin 11,
                  (matEntry cp.lo.z1.mRows r.val c.val : ℝ) * (syss.gram11 r c).eval v) +
                s * ((1 / (cp.hi.certScale : ℝ)) * ∑ r : Fin 11, ∑ c : Fin 11,
                  (matEntry cp.hi.z1.mRows r.val c.val : ℝ) * (syss.gram11 r c).eval v)) +
              ((1 - s) * ((1 / (cp.lo.certScale : ℝ)) * ∑ r : Fin 3, ∑ c : Fin 3,
                  (matEntry cp.lo.z2.mRows r.val c.val : ℝ) * (syss.mixed3 r c).eval v) +
                s * ((1 / (cp.hi.certScale : ℝ)) * ∑ r : Fin 3, ∑ c : Fin 3,
                  (matEntry cp.hi.z2.mRows r.val c.val : ℝ) * (syss.mixed3 r c).eval v)) +
              ((1 - s) * ((1 / (cp.lo.certScale : ℝ)) * ∑ r : Fin 2, ∑ c : Fin 2,
                  (matEntry cp.lo.z3.mRows r.val c.val : ℝ) * (syss.grad2 r c).eval v) +
                s * ((1 / (cp.hi.certScale : ℝ)) * ∑ r : Fin 2, ∑ c : Fin 2,
                  (matEntry cp.hi.z3.mRows r.val c.val : ℝ) * (syss.grad2 r c).eval v)) +
              ((1 - s) * ((1 / (cp.lo.certScale : ℝ)) * ∑ l : Fin 3,
                  (cp.lo.mu.getD l.val 0 : ℝ) * (syss.equations l).eval v) +
                s * ((1 / (cp.hi.certScale : ℝ)) * ∑ l : Fin 3,
                  (cp.hi.mu.getD l.val 0 : ℝ) * (syss.equations l).eval v)) +
              ((1 - s) * ((1 / (cp.lo.certScale : ℝ)) * ∑ i : Fin syss.inequalities.length,
                  (cp.lo.nu.getD i.val 0 : ℝ) * (syss.inequalities.getD i.val SparseForm.zero).eval v) +
                s * ((1 / (cp.hi.certScale : ℝ)) * ∑ i : Fin syss.inequalities.length,
                  (cp.hi.nu.getD i.val 0 : ℝ) * (syss.inequalities.getD i.val SparseForm.zero).eval v)) := by
              unfold realDualEval; ring
          _ = (1 - s) * realDualEval cp.lo sys0 v + s * realDualEval cp.hi sys1 v := by
              rw [hlin11, hlin3, hlin2, hlinEq, hlinIn, hG11_eq, hM3_eq, hD2_eq, hEq_eq, hIneq_eq,
                ← hr0_11, ← hr1_11, ← hr0_3, ← hr1_3, ← hr0_2, ← hr1_2, ← hr0_eq, ← hr1_eq,
                ← hr0_in, ← hr1_in]
              unfold realDualEval; ring
      rw [hdualLo v, hdualHi v] at hdual_interp
      have hneg : (1 - s) * (-κLo) + s * (-κHi) < 0 := by
        by_cases hs_zero : s = 0
        · subst hs_zero; simp [hκLo_pos]
        · have hs_gt : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs_zero)
          have h1 : (1 - s) * (-κLo) ≤ 0 := by nlinarith
          have h2 : s * (-κHi) < 0 := by nlinarith
          linarith
      linarith [hcomb_nn, hdual_interp, hneg]

/-! ### Axis-aligned BSP coverage tree for $[0, \infty) \times [0, 1]^2$ -/

/-- Axis-aligned BSP tree witnessing that every point of a box lies in some cell of `cells`. -/
inductive CoverTree
  | leaf (cellIdx : Nat)
  | splitP (cut : ℚ) (lo hi : CoverTree)
  | splitM (cut : ℚ) (lo hi : CoverTree)
  | splitC (cut : ℚ) (lo hi : CoverTree)
  deriving DecidableEq, Repr

def cellContainsBox (C box : RelaxedCell) : Bool :=
  decide (C.pLo ≤ box.pLo) &&
  (match C.pHi, box.pHi with
   | none, _ => true
   | some cph, some bph => decide (bph ≤ cph)
   | some _, none => false) &&
  decide (C.mLo ≤ box.mLo) &&
  decide (box.mHi ≤ C.mHi) &&
  decide (C.cLo ≤ box.cLo) &&
  decide (box.cHi ≤ C.cHi)

lemma cellContainsBox_sound {C box : RelaxedCell} (h : cellContainsBox C box = true)
    {p m c : ℝ} (hbox : box.Contains p m c) : C.Contains p m c := by
  unfold cellContainsBox at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨hpLo, hpHi⟩, hmLo⟩, hmHi⟩, hcLo⟩, hcHi⟩
  rcases hbox with ⟨hbpLo, hbpHi, hbmLo, hbmHi, hbcLo, hbcHi⟩
  refine ⟨(by exact_mod_cast hpLo : (C.pLo : ℝ) ≤ (box.pLo : ℝ)).trans hbpLo, ?_,
    (by exact_mod_cast hmLo : (C.mLo : ℝ) ≤ (box.mLo : ℝ)).trans hbmLo,
    hbmHi.trans (by exact_mod_cast hmHi),
    (by exact_mod_cast hcLo : (C.cLo : ℝ) ≤ (box.cLo : ℝ)).trans hbcLo,
    hbcHi.trans (by exact_mod_cast hcHi)⟩
  cases hc_phi : C.pHi with
  | none => trivial
  | some cph =>
    rw [hc_phi] at hpHi
    cases hb_phi : box.pHi with
    | none => rw [hb_phi] at hpHi; simp at hpHi
    | some bph =>
      rw [hb_phi] at hpHi hbpHi
      simp only [decide_eq_true_eq] at hpHi
      exact hbpHi.trans (by exact_mod_cast hpHi)

def checkCoverTree (cells : List RelaxedCell) (box : RelaxedCell) : CoverTree → Bool
  | .leaf idx =>
    match cells[idx]? with
    | none => false
    | some C => cellContainsBox C box
  | .splitP cut lo hi =>
    checkCoverTree cells { box with pHi := some cut } lo &&
      checkCoverTree cells { box with pLo := cut } hi
  | .splitM cut lo hi =>
    checkCoverTree cells { box with mHi := cut } lo &&
      checkCoverTree cells { box with mLo := cut } hi
  | .splitC cut lo hi =>
    checkCoverTree cells { box with cHi := cut } lo &&
      checkCoverTree cells { box with cLo := cut } hi

lemma checkCoverTree_sound {cells : List RelaxedCell} {tree : CoverTree} :
    ∀ {box : RelaxedCell} {p m c : ℝ},
      checkCoverTree cells box tree = true →
      box.Contains p m c →
      ∃ C ∈ cells, C.Contains p m c := by
  induction tree with
  | leaf idx =>
    intro box p m c htr hbox
    unfold checkCoverTree at htr
    cases hget : cells[idx]? with
    | none => rw [hget] at htr; simp at htr
    | some C =>
      rw [hget] at htr
      exact ⟨C, List.mem_of_getElem? hget, cellContainsBox_sound htr hbox⟩
  | splitP cut lo hi ihLo ihHi =>
    intro box p m c htr hbox
    unfold checkCoverTree at htr
    simp only [Bool.and_eq_true] at htr
    rcases le_total p (cut : ℝ) with hle | hge
    · exact ihLo htr.1 ⟨hbox.1, hle, hbox.2.2.1, hbox.2.2.2.1, hbox.2.2.2.2.1, hbox.2.2.2.2.2⟩
    · exact ihHi htr.2 ⟨hge, hbox.2.1, hbox.2.2.1, hbox.2.2.2.1, hbox.2.2.2.2.1, hbox.2.2.2.2.2⟩
  | splitM cut lo hi ihLo ihHi =>
    intro box p m c htr hbox
    unfold checkCoverTree at htr
    simp only [Bool.and_eq_true] at htr
    rcases le_total m (cut : ℝ) with hle | hge
    · exact ihLo htr.1 ⟨hbox.1, hbox.2.1, hbox.2.2.1, hle, hbox.2.2.2.2.1, hbox.2.2.2.2.2⟩
    · exact ihHi htr.2 ⟨hbox.1, hbox.2.1, hge, hbox.2.2.2.1, hbox.2.2.2.2.1, hbox.2.2.2.2.2⟩
  | splitC cut lo hi ihLo ihHi =>
    intro box p m c htr hbox
    unfold checkCoverTree at htr
    simp only [Bool.and_eq_true] at htr
    rcases le_total c (cut : ℝ) with hle | hge
    · exact ihLo htr.1 ⟨hbox.1, hbox.2.1, hbox.2.2.1, hbox.2.2.2.1, hbox.2.2.2.2.1, hle⟩
    · exact ihHi htr.2 ⟨hbox.1, hbox.2.1, hbox.2.2.1, hbox.2.2.2.1, hge, hbox.2.2.2.2.2⟩

def fullParameterDomainBox : RelaxedCell :=
  { pLo := 0, pHi := none, mLo := 0, mHi := 1, cLo := 0, cHi := 1 }

/-- Soundness of domain coverage on $[0, \infty) \times [0, 1]^2$. -/
theorem checkCoverTree_covers_domain {cells : List RelaxedCell} {tree : CoverTree}
    (htr : checkCoverTree cells fullParameterDomainBox tree = true)
    {p m c : ℝ} (hp : 0 ≤ p) (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    ∃ C ∈ cells, C.Contains p m c := by
  refine checkCoverTree_sound htr ?_
  simp [fullParameterDomainBox, RelaxedCell.Contains, hp, hm0, hm1, hc0, hc1]

/-! ### Complete interval certificate metadata & chunkable soundness -/

/-- Rational specification of one of the 13 certified intervals on `[xLo, xHi]`. -/
structure IntervalSpec where
  xLo : ℚ
  xHi : ℚ
  tLo : ℚ
  tHi : ℚ
  beta : ℚ
  alpha : ℚ × ℚ
  gamma : ℚ × ℚ
  deriving DecidableEq, Repr

/-- Affine upper-bound curve $t(x) = t_{\mathrm{lo}} + \frac{t_{\mathrm{hi}} - t_{\mathrm{lo}}}{x_{\mathrm{hi}} - x_{\mathrm{lo}}} (x - x_{\mathrm{lo}})$ on $[x_{\mathrm{lo}}, x_{\mathrm{hi}}]$. -/
noncomputable def IntervalSpec.evalCurve (I : IntervalSpec) (x : ℝ) : ℝ :=
  (I.tLo : ℝ) + (((I.tHi : ℝ) - (I.tLo : ℝ)) / ((I.xHi : ℝ) - (I.xLo : ℝ))) * (x - (I.xLo : ℝ))

def checkIntervalSpec (I : IntervalSpec) : Bool :=
  decide (1 ≤ I.xLo) &&
  decide (I.xLo < I.xHi) &&
  decide (I.xLo < I.tLo) &&
  decide (I.xHi < I.tHi) &&
  decide (1 < I.beta) &&
  decide (0 < I.alpha.1) &&
  decide (0 ≤ I.alpha.2) &&
  decide (0 < I.gamma.1) &&
  decide (0 ≤ I.gamma.2)

/-- Chunkable interval soundness: if `checkIntervalSpec I = true`, `checkCoverTree cells ... = true`,
and every cell `C ∈ cells` has a `cp : CellPairCert` with `cp.cell = C` and
`checkCellPairCert ... cp = true`, then for every `x ∈ [I.xLo, I.xHi]`, we have `x < I.evalCurve x`
and no `(v, p, m, c)` with `(p, m, c) ∈ [0, ∞) × [0, 1]²` can satisfy `SatisfiesRelaxedSystem`
at `(x, I.evalCurve x)`. -/
theorem certified_interval_excludes_all_cells
    {I : IntervalSpec} (hI : checkIntervalSpec I = true)
    {cells : List RelaxedCell} {tree : CoverTree}
    (hcov : checkCoverTree cells fullParameterDomainBox tree = true)
    (hcells : ∀ C ∈ cells, ∃ cp : CellPairCert,
      cp.cell = C ∧ checkCellPairCert I.beta I.alpha I.gamma I.xLo I.tLo I.xHi I.tHi cp = true)
    {x : ℝ} (hxLo : (I.xLo : ℝ) ≤ x) (hxHi : x ≤ (I.xHi : ℝ)) :
    (1 < I.beta ∧ 0 < I.alpha.1 ∧ 0 ≤ I.alpha.2 ∧ 0 < I.gamma.1 ∧ 0 ≤ I.gamma.2) ∧
    x < I.evalCurve x ∧
    I.evalCurve x ≤ max (I.tLo : ℝ) (I.tHi : ℝ) ∧
    x + I.evalCurve x ≤ max ((I.xLo : ℝ) + (I.tLo : ℝ)) ((I.xHi : ℝ) + (I.tHi : ℝ)) ∧
    ∀ (v : Fin 29 → ℝ) {p m c : ℝ},
      0 ≤ p → 0 ≤ m → m ≤ 1 → 0 ≤ c → c ≤ 1 →
      ∃ C ∈ cells, C.Contains p m c ∧
        ¬ SatisfiesRelaxedSystem I.beta I.alpha I.gamma x (I.evalCurve x) C v := by
  unfold checkIntervalSpec at hI
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hI
  rcases hI with ⟨⟨⟨⟨⟨⟨⟨⟨hx1, hxx⟩, hxt0⟩, hxt1⟩, hbeta⟩, ha0⟩, ha1⟩, hb0⟩, hb1⟩
  have hxx_r : (I.xLo : ℝ) < (I.xHi : ℝ) := by exact_mod_cast hxx
  have hxt0_r : (I.xLo : ℝ) < (I.tLo : ℝ) := by exact_mod_cast hxt0
  have hxt1_r : (I.xHi : ℝ) < (I.tHi : ℝ) := by exact_mod_cast hxt1
  let s : ℝ := (x - (I.xLo : ℝ)) / ((I.xHi : ℝ) - (I.xLo : ℝ))
  have hden_pos : 0 < (I.xHi : ℝ) - (I.xLo : ℝ) := by linarith
  have hs0 : 0 ≤ s := div_nonneg (by linarith) hden_pos.le
  have hs1 : s ≤ 1 := (div_le_one hden_pos).mpr (by linarith)
  have h1ms : 0 ≤ 1 - s := by linarith
  have hx_eq : x = (1 - s) * (I.xLo : ℝ) + s * (I.xHi : ℝ) := by
    dsimp only [s]; field_simp [hden_pos.ne']; ring
  have ht_eq : I.evalCurve x = (1 - s) * (I.tLo : ℝ) + s * (I.tHi : ℝ) := by
    unfold IntervalSpec.evalCurve; dsimp only [s]; field_simp [hden_pos.ne']; ring
  have hxt_cur : x < I.evalCurve x := by
    rw [ht_eq, hx_eq]
    by_cases hs_z : s = 0
    · rw [hs_z]; linarith
    · have hs_p : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs_z)
      nlinarith
  have ht_max : I.evalCurve x ≤ max (I.tLo : ℝ) (I.tHi : ℝ) := by
    rw [ht_eq]
    have h0 : (I.tLo : ℝ) ≤ max (I.tLo : ℝ) (I.tHi : ℝ) := le_max_left _ _
    have h1 : (I.tHi : ℝ) ≤ max (I.tLo : ℝ) (I.tHi : ℝ) := le_max_right _ _
    nlinarith
  have hsum_max :
      x + I.evalCurve x ≤ max ((I.xLo : ℝ) + (I.tLo : ℝ)) ((I.xHi : ℝ) + (I.tHi : ℝ)) := by
    have hsum_eq :
        x + I.evalCurve x =
          (1 - s) * ((I.xLo : ℝ) + (I.tLo : ℝ)) + s * ((I.xHi : ℝ) + (I.tHi : ℝ)) := by
      rw [ht_eq, hx_eq]; ring
    rw [hsum_eq]
    have h0 : (I.xLo : ℝ) + (I.tLo : ℝ) ≤
        max ((I.xLo : ℝ) + (I.tLo : ℝ)) ((I.xHi : ℝ) + (I.tHi : ℝ)) := le_max_left _ _
    have h1 : (I.xHi : ℝ) + (I.tHi : ℝ) ≤
        max ((I.xLo : ℝ) + (I.tLo : ℝ)) ((I.xHi : ℝ) + (I.tHi : ℝ)) := le_max_right _ _
    nlinarith
  refine ⟨⟨hbeta, ha0, ha1, hb0, hb1⟩, hxt_cur, ht_max, hsum_max,
    fun v {p m c} hp hm0 hm1 hc0 hc1 => ?_⟩
  obtain ⟨C, hC_mem, hC_cont⟩ := checkCoverTree_covers_domain hcov hp hm0 hm1 hc0 hc1
  obtain ⟨cp, hcp_cell, hcp_ok⟩ := hcells C hC_mem
  refine ⟨C, hC_mem, hC_cont, ?_⟩
  rw [ht_eq, hx_eq, ← hcp_cell]
  exact checkCellPairCert_unsat_on_segment hcp_ok hs0 hs1 v

end TruthMines.DirichletEigenvalueRatioBounds
