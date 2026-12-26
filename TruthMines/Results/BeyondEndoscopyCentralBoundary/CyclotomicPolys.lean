/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.BeyondEndoscopyCentralBoundary.RationalFormula

/-!
# Computable Cyclotomic Clearing, Molien Reciprocity, and Explicit Low-Degree Formulas

Develops a kernel-computable `List ℤ` polynomial engine and uses the partial-fraction trace
formulas from `RationalFormula.lean` to establish:
1. Universal cyclotomic denominator clearing `(univDenomList k)(X) * R_{k, a}(X) = (modeNumList k a)(X)`
   across all `k ≥ 1`, `a ≥ 0`, and `‖X‖ < 1`;
2. Exact Molien reciprocity for `modeNumList k 0` (`∀ k ≥ 3`);
3. Closed rational zeta factorizations of `localCentralFactor k X t` for the solvable degrees
   `k ∈ {1, 2, 3, 4}`;
4. Exact reduced polynomial numerators and uniform `ball 0 (5 / 4)` geometric bounds for all radial
   modes at the threshold degrees `k = 5` and `k = 6`, together with Shioda's octavic core `k = 8`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.BeyondEndoscopyCentralBoundary

open Complex Metric Set Filter Topology
open scoped BigOperators Classical

/-! ## Section 1: Kernel-computable `List ℤ` polynomial algebra -/

/-- `n`-th coefficient of a `List ℤ` polynomial (`0` out of bounds). -/
def coeffList : List ℤ → ℕ → ℤ
  | [], _ => 0
  | c :: _, 0 => c
  | _ :: cs, n + 1 => coeffList cs n

/-- Horner evaluation of a `List ℤ` polynomial at `z ∈ ℂ`. -/
noncomputable def evalList : List ℤ → ℂ → ℂ
  | [], _ => 0
  | c :: cs, z => (c : ℂ) + z * evalList cs z

def addList : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => (a + b) :: addList as bs

def negList (p : List ℤ) : List ℤ :=
  p.map (-·)

def subList (p q : List ℤ) : List ℤ :=
  addList p (negList q)

def scaleList (c : ℤ) (p : List ℤ) : List ℤ :=
  p.map (c * ·)

def mulList : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | c :: cs, q =>
    if c = 0 then 0 :: mulList cs q else addList (scaleList c q) (0 :: mulList cs q)

def shiftList : ℕ → List ℤ → List ℤ
  | 0, p => p
  | s + 1, p => 0 :: shiftList s p

def oneSubPowList (d : ℕ) : List ℤ :=
  addList [1] (shiftList d [-1])

def geomStepList (step : ℕ) : ℕ → List ℤ
  | 0 => []
  | count + 1 => addList [1] (shiftList step (geomStepList step count))

def trimList : List ℤ → List ℤ
  | [] => []
  | c :: cs =>
    match trimList cs with
    | [] => if c = 0 then [] else [c]
    | t => c :: t

def avgListAux (step : ℕ) : ℕ → List ℤ → List ℤ
  | _, [] => []
  | 0, c :: cs => c :: avgListAux step step cs
  | s + 1, _ :: cs => avgListAux step s cs

def avgList (m : ℕ) (p : List ℤ) : List ℤ :=
  match m with
  | 0 => []
  | step + 1 => avgListAux step 0 p

/-- Expand `P(Z)` into `P(X^2)` as a `List ℤ` in `X`. -/
def expandSqList : List ℤ → List ℤ
  | [] => []
  | c :: cs => c :: 0 :: expandSqList cs

/-- Single-pass `p`-linear multiplication by `(1 - z^d)` avoiding WHNF duplication of `p`. -/
def mulOneSubPow (d : ℕ) (p : List ℤ) : List ℤ :=
  mulList p (oneSubPowList d)

/-- Single-pass `p`-linear multiplication by `∑_{c=0}^{count-1} z^{step * c}` avoiding WHNF duplication of `p`. -/
def mulGeomStep (step count : ℕ) (p : List ℤ) : List ℤ :=
  mulList p (geomStepList step count)

lemma coeffList_eq_zero_of_le : ∀ (p : List ℤ) {n : ℕ}, p.length ≤ n → coeffList p n = 0
  | [], _, _ => rfl
  | _ :: _, 0, h => absurd h (Nat.not_le_of_gt (Nat.succ_pos _))
  | _ :: cs, _ + 1, h => coeffList_eq_zero_of_le cs (Nat.le_of_succ_le_succ h)

lemma evalList_zero (p : List ℤ) : evalList p 0 = (coeffList p 0 : ℂ) := by
  cases p <;> simp [evalList, coeffList]

lemma differentiable_evalList : ∀ (p : List ℤ), Differentiable ℂ (evalList p)
  | [] => differentiable_const 0
  | c :: cs => (differentiable_const (c : ℂ)).add (differentiable_id.mul (differentiable_evalList cs))

lemma evalList_addList : ∀ (p q : List ℤ) (z : ℂ),
    evalList (addList p q) z = evalList p z + evalList q z
  | [], q, z => by simp [addList, evalList]
  | c :: cs, [], z => by simp [addList, evalList]
  | a :: as, b :: bs, z => by
    simp only [addList, evalList, Int.cast_add, evalList_addList as bs z]
    ring

lemma evalList_negList : ∀ (p : List ℤ) (z : ℂ),
    evalList (negList p) z = -evalList p z
  | [], _ => by simp [negList, evalList]
  | c :: cs, z => by
    have hrec := evalList_negList cs z
    simp only [negList, List.map_cons, evalList, Int.cast_neg] at hrec ⊢
    rw [hrec]; ring

lemma evalList_subList (p q : List ℤ) (z : ℂ) :
    evalList (subList p q) z = evalList p z - evalList q z := by
  rw [subList, evalList_addList, evalList_negList, sub_eq_add_neg]

lemma evalList_scaleList : ∀ (c : ℤ) (p : List ℤ) (z : ℂ),
    evalList (scaleList c p) z = (c : ℂ) * evalList p z
  | _, [], _ => by simp [scaleList, evalList]
  | c, a :: as, z => by
    have hrec := evalList_scaleList c as z
    simp only [scaleList, List.map_cons, evalList, Int.cast_mul] at hrec ⊢
    rw [hrec]; ring

lemma evalList_mulList : ∀ (p q : List ℤ) (z : ℂ),
    evalList (mulList p q) z = evalList p z * evalList q z
  | [], _, _ => by simp [mulList, evalList]
  | c :: cs, q, z => by
    dsimp [mulList]
    by_cases hc : c = 0
    · simp only [hc, ↓reduceIte, evalList, Int.cast_zero, zero_add, evalList_mulList cs q z]
      ring
    · simp only [hc, ↓reduceIte, evalList_addList, evalList_scaleList, evalList, Int.cast_zero,
        zero_add, evalList_mulList cs q z]
      ring

lemma evalList_shiftList : ∀ (s : ℕ) (p : List ℤ) (z : ℂ),
    evalList (shiftList s p) z = z ^ s * evalList p z
  | 0, p, z => by simp [shiftList]
  | s + 1, p, z => by
    simp only [shiftList, evalList, Int.cast_zero, zero_add, evalList_shiftList s p z, pow_succ']
    ring

lemma evalList_mulOneSubPow (d : ℕ) (p : List ℤ) (z : ℂ) :
    evalList (mulOneSubPow d p) z = evalList (oneSubPowList d) z * evalList p z := by
  rw [mulOneSubPow, evalList_mulList, mul_comm]

lemma evalList_mulGeomStep (step count : ℕ) (p : List ℤ) (z : ℂ) :
    evalList (mulGeomStep step count p) z = evalList (geomStepList step count) z * evalList p z := by
  rw [mulGeomStep, evalList_mulList, mul_comm]

lemma evalList_oneSubPowList (d : ℕ) (z : ℂ) :
    evalList (oneSubPowList d) z = 1 - z ^ d := by
  simp only [oneSubPowList, evalList_addList, evalList_shiftList, evalList]
  push_cast; ring

lemma mul_evalList_geomStepList (step : ℕ) : ∀ (count : ℕ) (z : ℂ),
    (1 - z ^ step) * evalList (geomStepList step count) z = 1 - z ^ (step * count)
  | 0, z => by simp [geomStepList, evalList]
  | count + 1, z => by
    simp only [geomStepList, evalList_addList, evalList_shiftList, evalList,
      Int.cast_one, mul_zero, add_zero]
    have ih := mul_evalList_geomStepList step count z
    calc (1 - z ^ step) * (1 + z ^ step * evalList (geomStepList step count) z)
        = (1 - z ^ step) + z ^ step * ((1 - z ^ step) * evalList (geomStepList step count) z) := by
          ring
      _ = (1 - z ^ step) + z ^ step * (1 - z ^ (step * count)) := by rw [ih]
      _ = 1 - z ^ step * z ^ (step * count) := by ring
      _ = 1 - z ^ (step * (count + 1)) := by rw [← pow_add, add_comm step, Nat.mul_succ]

lemma evalList_trimList : ∀ (p : List ℤ) (z : ℂ),
    evalList (trimList p) z = evalList p z
  | [], _ => rfl
  | c :: cs, z => by
    dsimp [trimList]
    have ih := evalList_trimList cs z
    cases h : trimList cs with
    | nil =>
      rw [h] at ih
      by_cases hc : c = 0
      · subst hc; simp [evalList, ← ih]
      · simp [hc, evalList, ← ih]
    | cons a as =>
      rw [h] at ih
      simp only [evalList] at ih ⊢
      rw [ih]

lemma evalList_expandSqList : ∀ (p : List ℤ) (z : ℂ),
    evalList (expandSqList p) z = evalList p (z ^ 2)
  | [], _ => rfl
  | c :: cs, z => by
    simp only [expandSqList, evalList, Int.cast_zero, zero_add, evalList_expandSqList cs z]
    ring

lemma evalList_eq_sum_range : ∀ (p : List ℤ) (z : ℂ),
    evalList p z = ∑ n ∈ Finset.range p.length, (coeffList p n : ℂ) * z ^ n
  | [], _ => by simp [evalList]
  | c :: cs, z => by
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [evalList, coeffList, pow_zero, mul_one, evalList_eq_sum_range cs z, Finset.mul_sum]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun n _ => by rw [pow_succ']; ring

lemma evalList_map_range : ∀ (f : ℕ → ℤ) (N : ℕ) (z : ℂ),
    evalList ((List.range N).map f) z = ∑ q ∈ Finset.range N, (f q : ℂ) * z ^ q
  | _, 0, _ => by simp [evalList]
  | f, N + 1, z => by
    rw [List.range_succ, List.map_append, List.map_singleton]
    have happ : ∀ (a : List ℤ) (b : ℤ),
        evalList (a ++ [b]) z = evalList a z + (b : ℂ) * z ^ a.length := by
      intro a b
      induction a with
      | nil => simp [evalList]
      | cons x xs ih =>
        simp only [List.cons_append, evalList, ih, List.length_cons, pow_succ']
        ring
    rw [happ, List.length_map, List.length_range, evalList_map_range f N z, Finset.sum_range_succ]

private lemma coeffList_avgListAux (step : ℕ) : ∀ (p : List ℤ) (s q : ℕ),
    coeffList (avgListAux step s p) q = coeffList p (s + (step + 1) * q)
  | [], _, _ => by simp [avgListAux, coeffList]
  | _ :: _, 0, 0 => by simp [avgListAux, coeffList]
  | _ :: cs, 0, q + 1 => by
    have hidx : 0 + (step + 1) * (q + 1) = (step + (step + 1) * q) + 1 := by ring
    rw [hidx]
    simpa [avgListAux, coeffList] using coeffList_avgListAux step cs step q
  | _ :: cs, s + 1, q => by
    have hidx : (s + 1) + (step + 1) * q = (s + (step + 1) * q) + 1 := by ring
    rw [hidx]
    simpa [avgListAux, coeffList] using coeffList_avgListAux step cs s q

private lemma length_avgListAux_le (step : ℕ) : ∀ (p : List ℤ) (s : ℕ),
    (avgListAux step s p).length ≤ p.length
  | [], _ => le_rfl
  | _ :: cs, 0 => Nat.succ_le_succ (length_avgListAux_le step cs step)
  | _ :: cs, s + 1 => (length_avgListAux_le step cs s).trans (Nat.le_succ _)

lemma evalList_avgList_eq_map_range {m : ℕ} (hm : 1 ≤ m) (p : List ℤ) (z : ℂ) :
    evalList (avgList m p) z =
      evalList ((List.range p.length).map fun q => coeffList p (m * q)) z := by
  obtain ⟨step, rfl⟩ : ∃ step, m = step + 1 := ⟨m - 1, by omega⟩
  rw [evalList_eq_sum_range, evalList_map_range]
  have hcoeff : ∀ q, coeffList (avgList (step + 1) p) q = coeffList p ((step + 1) * q) := by
    intro q
    simpa [avgList] using coeffList_avgListAux step p 0 q
  have hlen : (avgList (step + 1) p).length ≤ p.length := by
    simpa [avgList] using length_avgListAux_le step p 0
  simp_rw [← hcoeff]
  refine Finset.sum_subset (Finset.range_mono hlen) fun q _ hnot => ?_
  rw [Finset.mem_range, not_lt] at hnot
  rw [coeffList_eq_zero_of_le _ hnot]; simp

/-- Root-average evaluation of a `List ℤ` polynomial over `u^m = Z`. -/
theorem evalList_avgList {m : ℕ} (hm : 1 ≤ m) {Z : ℂ} (hZ : Z ≠ 0) (p : List ℤ) :
    (m : ℂ)⁻¹ * (∑ j : Fin m, evalList p (rootOf m Z j)) =
      evalList (avgList m p) Z := by
  simp_rw [evalList_eq_sum_range p]
  rw [Finset.sum_comm, Finset.mul_sum]
  have hterm (r : ℕ) :
      (m : ℂ)⁻¹ * (∑ j : Fin m, (coeffList p r : ℂ) * (rootOf m Z j) ^ r) =
        if m ∣ r then (coeffList p r : ℂ) * Z ^ (r / m) else 0 := by
    rw [← Finset.mul_sum, ← mul_assoc, mul_comm ((m : ℂ)⁻¹) (coeffList p r : ℂ), mul_assoc,
      avg_rootOf_pow hm hZ r]
    split_ifs <;> ring
  simp_rw [hterm]
  rw [evalList_avgList_eq_map_range hm, evalList_map_range, ← Finset.sum_filter]
  have hsplit : ∑ q ∈ Finset.range p.length, (coeffList p (m * q) : ℂ) * Z ^ q =
      ∑ q ∈ (Finset.range p.length).filter (fun q => m * q < p.length),
        (coeffList p (m * q) : ℂ) * Z ^ q := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun q hq hnot => ?_
    simp only [Finset.mem_filter, hq, true_and, not_lt] at hnot
    rw [coeffList_eq_zero_of_le p hnot]; simp
  rw [hsplit]
  refine Finset.sum_bij (fun r _ => r / m) ?_ ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_range] at hr ⊢
    obtain ⟨hr_lt, q, rfl⟩ := hr
    rw [Nat.mul_div_cancel_left q (by omega)]
    have hmq : 1 * q ≤ m * q := Nat.mul_le_mul_right q hm
    exact ⟨by omega, hr_lt⟩
  · intro r₁ hr₁ r₂ hr₂ heq
    obtain ⟨_, q₁, rfl⟩ := Finset.mem_filter.mp hr₁
    obtain ⟨_, q₂, rfl⟩ := Finset.mem_filter.mp hr₂
    rw [Nat.mul_div_cancel_left q₁ (by omega), Nat.mul_div_cancel_left q₂ (by omega)] at heq
    rw [heq]
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_range] at hq
    refine ⟨m * q, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq.2, ⟨q, rfl⟩⟩,
      Nat.mul_div_cancel_left q (by omega)⟩
  · intro r hr
    obtain ⟨_, q, rfl⟩ := Finset.mem_filter.mp hr
    rw [Nat.mul_div_cancel_left q (by omega)]

/-! ## Section 2: Universal Cyclotomic Denominator Clearing and Molien Reciprocity -/

lemma norm_evalList_avgList_shift_le {m : ℕ} (hm : 1 ≤ m) (p : List ℤ) (s : ℕ)
    {Z : ℂ} {R : ℝ} (hR : 1 ≤ R) (hZ : ‖Z‖ ≤ R) :
    ‖evalList (avgList m (shiftList s p)) Z‖ ≤
      ((p.map fun c : ℤ => (c.natAbs : ℝ)).sum) * R ^ (s / m + p.length) := by
  have hR0 : 0 ≤ R := by linarith
  have hcoeff_shift : ∀ (k : ℕ) (q : List ℤ) (r : ℕ),
      coeffList (shiftList k q) r = if r < k then 0 else coeffList q (r - k) := by
    intro k
    induction k with
    | zero => intro q r; simp [shiftList]
    | succ k ih =>
      intro q r
      cases r with
      | zero => simp [shiftList, coeffList]
      | succ r =>
        simp only [shiftList, coeffList, ih q r, Nat.succ_lt_succ_iff, Nat.succ_sub_succ_eq_sub]
  have hlen_shift : (shiftList s p).length = s + p.length := by
    induction s with
    | zero => simp [shiftList]
    | succ s ih => simp [shiftList, ih, Nat.succ_add]
  rw [evalList_avgList_eq_map_range hm, evalList_map_range]
  refine (norm_sum_le _ _).trans ?_
  have hsplit : ∑ q ∈ Finset.range (shiftList s p).length,
        ‖(coeffList (shiftList s p) (m * q) : ℂ) * Z ^ q‖ =
      ∑ q ∈ (Finset.range (shiftList s p).length).filter
          (fun q => s ≤ m * q ∧ m * q < s + p.length),
        ‖(coeffList (shiftList s p) (m * q) : ℂ) * Z ^ q‖ := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun q hq hnot => ?_
    simp only [Finset.mem_filter, hq, true_and, not_and_or, not_le, not_lt] at hnot
    rcases hnot with hlt | hge
    · rw [hcoeff_shift]; simp [hlt]
    · rw [← hlen_shift] at hge
      rw [coeffList_eq_zero_of_le _ hge]; simp
  rw [hsplit]
  set S_flt := (Finset.range (shiftList s p).length).filter
    (fun q => s ≤ m * q ∧ m * q < s + p.length)
  calc ∑ q ∈ S_flt, ‖(coeffList (shiftList s p) (m * q) : ℂ) * Z ^ q‖
      ≤ ∑ q ∈ S_flt, (|(coeffList p (m * q - s) : ℝ)| * R ^ (s / m + p.length)) := by
        refine Finset.sum_le_sum fun q hq => ?_
        have hq_cond := (Finset.mem_filter.mp hq).2
        have hnot_lt : ¬ (m * q < s) := not_lt.mpr hq_cond.1
        rw [hcoeff_shift]; simp only [hnot_lt, ↓reduceIte, norm_mul, norm_pow, Complex.norm_intCast]
        have hq_le : q ≤ s / m + p.length := by
          have h1 : m * q ≤ m * (s / m + p.length) := by
            rw [Nat.mul_add]
            have hdiv : s < m * (s / m) + m := by
              have hmod := Nat.div_add_mod s m
              have hlt : s % m < m := Nat.mod_lt s (by omega)
              omega
            rcases eq_or_ne p.length 0 with h0 | hpos
            · omega
            · have hp1 : 1 ≤ p.length := Nat.one_le_iff_ne_zero.mpr hpos
              have hsub : p.length - 1 ≤ m * (p.length - 1) :=
                Nat.le_mul_of_pos_left (p.length - 1) (by omega)
              have hmul_pred : m * (p.length - 1) + m = m * p.length := by
                rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hp1]
              omega
          exact Nat.le_of_mul_le_mul_left h1 (by omega)
        exact mul_le_mul_of_nonneg_left
          ((pow_le_pow_left₀ (norm_nonneg Z) hZ q).trans (pow_le_pow_right₀ hR hq_le))
          (abs_nonneg _)
    _ = (∑ q ∈ S_flt, |(coeffList p (m * q - s) : ℝ)|) * R ^ (s / m + p.length) := by
        rw [← Finset.sum_mul]
    _ ≤ (∑ idx ∈ Finset.range p.length, |(coeffList p idx : ℝ)|) * R ^ (s / m + p.length) := by
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hR0 _)
        have hinj : ∀ q₁ ∈ S_flt, ∀ q₂ ∈ S_flt, m * q₁ - s = m * q₂ - s → q₁ = q₂ := by
          intro q₁ hq₁ q₂ hq₂ heq
          have h1 := (Finset.mem_filter.mp hq₁).2.1
          have h2 := (Finset.mem_filter.mp hq₂).2.1
          have hm_eq : m * q₁ = m * q₂ := by omega
          exact Nat.eq_of_mul_eq_mul_left (by omega) hm_eq
        have himg_sub : S_flt.image (fun q => m * q - s) ⊆ Finset.range p.length := by
          intro idx hidx
          rw [Finset.mem_image] at hidx
          obtain ⟨q, hq, rfl⟩ := hidx
          have hcond := (Finset.mem_filter.mp hq).2
          rw [Finset.mem_range]; omega
        rw [← Finset.sum_image (f := fun idx => |(coeffList p idx : ℝ)|) hinj]
        exact Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ => abs_nonneg _
    _ = ((p.map fun c : ℤ => (c.natAbs : ℝ)).sum) * R ^ (s / m + p.length) := by
        congr 1
        clear * -
        induction p with
        | nil => simp
        | cons c cs ih =>
          rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons,
            add_comm (∑ _ ∈ _, _)]
          refine congrArg₂ (· + ·) ?_ ?_
          · simp only [coeffList]
            rw [← Int.cast_abs, Int.abs_eq_natAbs]
            exact Int.cast_natCast c.natAbs
          · simpa only [coeffList] using ih

/-- Parity step `e = 1` (`k` even) or `2` (`k` odd). -/
def parityStep (k : ℕ) : ℕ :=
  if k % 2 == 0 then 1 else 2

/-- Exponents `(d_1, ..., d_N)` of the universal cyclotomic denominator `∏ (1 - X^{d_r})`. -/
def univDenomExponents (k : ℕ) : List ℕ :=
  ((List.range k).map fun j => parityStep k * (j + 1)) ++
    ((List.range (k / 2)).map fun j => parityStep k * (j + 1))

/-- Total degree `∑ d_r` of `univDenomList k`. -/
def univDenomDeg (k : ℕ) : ℕ :=
  (univDenomExponents k).sum

/-- Universal GCD-free cyclotomic denominator polynomial `∏_{d ∈ univDenomExponents k} (1 - X^d)`. -/
def univDenomList (k : ℕ) : List ℤ :=
  (univDenomExponents k).foldr mulOneSubPow [1]

/-- Cleared `a`-independent branch numerator polynomial in `ζ` at negative-weight index `i₀`. -/
def baseBranchPoly (k i₀ : ℕ) : List ℤ :=
  let e := parityStep k
  let m := k - 2 * i₀
  let qm := (e * m) / 2
  let step1 : ℕ → List ℤ → List ℤ := fun j acc =>
    let s := j + 1
    if s ≤ k - i₀ then mulGeomStep (2 * s) qm acc
    else mulOneSubPow (m * (e * s)) acc
  let step2 : ℕ → List ℤ → List ℤ := fun j acc =>
    let s := j + 1
    if s ≤ i₀ then negList (shiftList (2 * s) (mulGeomStep (2 * s) qm acc))
    else mulOneSubPow (m * (e * s)) acc
  (List.range (k / 2)).foldr step2 ((List.range k).foldr step1 (oneSubPowList 2))

/-- Universal cleared numerator polynomial `P_{k, a}(X)` satisfying
`(univDenomList k)(X) * R_{k, a}(X) = (modeNumList k a)(X)` for all `k ≥ 1, a ≥ 0, ‖X‖ < 1`. -/
def modeNumList (k a : ℕ) : List ℤ :=
  ((List.range k).filter fun i₀ => decide (2 * i₀ < k)).foldr
    (fun i₀ acc => addList (avgList (k - 2 * i₀) (shiftList (2 * a) (baseBranchPoly k i₀))) acc) []

lemma mem_univDenomExponents_pos {k d : ℕ} (hd : d ∈ univDenomExponents k) : 1 ≤ d := by
  have he : 1 ≤ parityStep k := by unfold parityStep; split <;> omega
  simp only [univDenomExponents, List.mem_append, List.mem_map, List.mem_range] at hd
  rcases hd with ⟨j, _, rfl⟩ | ⟨j, _, rfl⟩
  · exact Nat.mul_pos he (Nat.succ_pos j)
  · exact Nat.mul_pos he (Nat.succ_pos j)

lemma evalList_foldr_mulOp {α : Type*} (L : List α) (op : α → List ℤ → List ℤ) (g : α → ℂ)
    (init : List ℤ) (z : ℂ)
    (hop : ∀ x acc, evalList (op x acc) z = g x * evalList acc z) :
    evalList (L.foldr op init) z = (L.map g).prod * evalList init z := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldr_cons, hop, ih, List.map_cons, List.prod_cons, mul_assoc]

lemma list_prod_map_range {M : Type*} [CommMonoid M] (N : ℕ) (g : ℕ → M) :
    ((List.range N).map g).prod = ∏ j ∈ Finset.range N, g j := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton, ih, Finset.prod_range_succ]

lemma evalList_univDenomList (k : ℕ) (X : ℂ) :
    evalList (univDenomList k) X =
      ((univDenomExponents k).map fun d => (1 : ℂ) - X ^ d).prod := by
  unfold univDenomList
  rw [evalList_foldr_mulOp _ _ (fun d => (1 : ℂ) - X ^ d) [1] X
    (fun d acc => by rw [evalList_mulOneSubPow, evalList_oneSubPowList])]
  simp [evalList]

lemma evalList_univDenomList_zero (k : ℕ) :
    evalList (univDenomList k) 0 = 1 := by
  rw [evalList_univDenomList]
  have h1 : ((univDenomExponents k).map fun d => (1 : ℂ) - (0 : ℂ) ^ d) =
      (univDenomExponents k).map fun _ => (1 : ℂ) := by
    refine List.map_congr_left fun d hd => ?_
    have hd1 := mem_univDenomExponents_pos hd
    rw [zero_pow (by omega), sub_zero]
  rw [h1]
  induction (univDenomExponents k) with
  | nil => simp
  | cons _ xs ih => rw [List.map_cons, List.prod_cons, one_mul, ih]

lemma evalList_univDenomList_ne_zero (k : ℕ) {X : ℂ} (hX : ‖X‖ < 1) :
    evalList (univDenomList k) X ≠ 0 := by
  rw [evalList_univDenomList]
  have hmem : ∀ y ∈ (univDenomExponents k).map (fun d => (1 : ℂ) - X ^ d), y ≠ 0 := by
    intro y hy
    rw [List.mem_map] at hy
    obtain ⟨d, hd, rfl⟩ := hy
    have hd1 := mem_univDenomExponents_pos hd
    intro h0
    have h1 : X ^ d = 1 := by linear_combination -h0
    have hn1 : ‖X ^ d‖ = 1 := by rw [h1, norm_one]
    rw [norm_pow] at hn1
    have hlt : ‖X‖ ^ d < 1 := pow_lt_one₀ (norm_nonneg X) hX (by omega)
    linarith
  exact List.prod_ne_zero (fun h0 => hmem 0 h0 rfl)

lemma evalList_univDenomList_inv (k : ℕ) {X : ℂ} (hX : X ≠ 0) :
    evalList (univDenomList k) (X⁻¹) =
      (-1 : ℂ) ^ (univDenomExponents k).length * (X ^ univDenomDeg k)⁻¹ *
        evalList (univDenomList k) X := by
  rw [evalList_univDenomList, evalList_univDenomList]
  unfold univDenomDeg
  induction (univDenomExponents k) with
  | nil => simp
  | cons d ds ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, List.sum_cons, ih]
    rw [pow_succ', pow_add, mul_inv, inv_pow]
    have hXd : X ^ d ≠ 0 := pow_ne_zero d hX
    have hfac : (1 : ℂ) - (X ^ d)⁻¹ = (-1 : ℂ) * (X ^ d)⁻¹ * (1 - X ^ d) := by
      calc (1 : ℂ) - (X ^ d)⁻¹ = X ^ d * (X ^ d)⁻¹ - (X ^ d)⁻¹ := by
            rw [mul_inv_cancel₀ hXd]
        _ = (-1 : ℂ) * (X ^ d)⁻¹ * (1 - X ^ d) := by ring
    rw [hfac]
    ring

private lemma evalList_baseBranchPoly_eq {k : ℕ} (i₀ : Fin (k + 1)) (hi₀ : 2 * i₀.val < k)
    {Z ζ : ℂ} (hζ0 : ζ ≠ 0) (hζ_pow : ζ ^ (k - 2 * i₀.val) = Z)
    (hζ_ne1 : ∀ d : ℕ, 1 ≤ d → ζ ^ (2 * d) ≠ 1) :
    evalList (baseBranchPoly k i₀.val) ζ =
      evalList (univDenomList k) Z * (1 - ζ ^ 2) /
        ∏ i ∈ Finset.univ.erase i₀,
          (1 - ζ ^ (2 * ((i.val : ℤ) - (i₀.val : ℤ)))) := by
  set e : ℕ := parityStep k
  set m : ℕ := k - 2 * i₀.val
  set qm : ℕ := (e * m) / 2
  have h2qm : 2 * qm = e * m := by
    dsimp [qm, e, m, parityStep]
    by_cases hev : k % 2 == 0
    · simp only [hev, ↓reduceIte, one_mul]
      have hk_ev : k % 2 = 0 := of_decide_eq_true hev
      omega
    · simp only [hev, Bool.false_eq_true, ↓reduceIte]
      omega
  have hden_ne : ∏ i ∈ Finset.univ.erase i₀,
      (1 - ζ ^ (2 * ((i.val : ℤ) - (i₀.val : ℤ)))) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i hi
    have hne_i : i.val ≠ i₀.val := fun h => (Finset.ne_of_mem_erase hi) (Fin.ext h)
    intro h0
    have h1 : ζ ^ (2 * ((i.val : ℤ) - (i₀.val : ℤ))) = 1 := by linear_combination -h0
    rcases lt_or_gt_of_ne hne_i with hlt | hgt
    · have hexp : 2 * ((i.val : ℤ) - (i₀.val : ℤ)) = -((2 * (i₀.val - i.val) : ℕ) : ℤ) := by omega
      rw [hexp, zpow_neg, zpow_natCast, inv_eq_one] at h1
      exact hζ_ne1 (i₀.val - i.val) (by omega) h1
    · have hexp : 2 * ((i.val : ℤ) - (i₀.val : ℤ)) = ((2 * (i.val - i₀.val) : ℕ) : ℤ) := by omega
      rw [hexp, zpow_natCast] at h1
      exact hζ_ne1 (i.val - i₀.val) (by omega) h1
  rw [eq_div_iff hden_ne]
  have her_split : Finset.univ.erase i₀ =
      ((Finset.univ : Finset (Fin (k + 1))).filter (fun i => i₀.val < i.val)) ∪
        ((Finset.univ : Finset (Fin (k + 1))).filter (fun i => i.val < i₀.val)) := by
    ext i
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_filter,
      true_and]
    exact ⟨fun h => lt_or_gt_of_ne (fun hv => h (Fin.ext hv)) |>.symm,
      fun h => by rcases h with h | h <;> (intro he; subst he; omega)⟩
  have her_disj : Disjoint
      ((Finset.univ : Finset (Fin (k + 1))).filter (fun i => i₀.val < i.val))
      ((Finset.univ : Finset (Fin (k + 1))).filter (fun i => i.val < i₀.val)) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    have l1 := (Finset.mem_filter.mp h1).2
    have l2 := (Finset.mem_filter.mp h2).2
    omega
  rw [her_split, Finset.prod_union her_disj]
  have hgt_prod : ∏ i ∈ Finset.univ.filter (fun i : Fin (k + 1) => i₀.val < i.val),
        (1 - ζ ^ (2 * ((i.val : ℤ) - (i₀.val : ℤ)))) =
      ∏ j ∈ Finset.range (k - i₀.val), (1 - ζ ^ (2 * (j + 1))) := by
    symm
    refine Finset.prod_bij (fun j hj => ⟨i₀.val + (j + 1), by rw [Finset.mem_range] at hj; omega⟩)
      ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · intro j₁ _ j₂ _ h; have := congrArg Fin.val h; dsimp at this; omega
    · intro i hi
      have hlt : i₀.val < i.val := (Finset.mem_filter.mp hi).2
      have hle : i.val ≤ k := Nat.lt_succ_iff.mp i.isLt
      refine ⟨i.val - i₀.val - 1, Finset.mem_range.mpr (by omega), ?_⟩
      ext; dsimp; omega
    · intro j _
      dsimp
      have hexp : 2 * (((i₀.val : ℤ) + ((j : ℤ) + 1)) - (i₀.val : ℤ)) =
          ((2 * (j + 1) : ℕ) : ℤ) := by push_cast; ring
      rw [hexp, zpow_natCast]
  have hlt_prod : ∏ i ∈ Finset.univ.filter (fun i : Fin (k + 1) => i.val < i₀.val),
        (1 - ζ ^ (2 * ((i.val : ℤ) - (i₀.val : ℤ)))) =
      ∏ j ∈ Finset.range i₀.val, (1 - ζ ^ (-(2 * ((j : ℤ) + 1)))) := by
    symm
    refine Finset.prod_bij (fun j hj => ⟨i₀.val - (j + 1), by
        have := i₀.isLt; rw [Finset.mem_range] at hj; omega⟩) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_range] at hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · intro j₁ hj₁ j₂ hj₂ h
      rw [Finset.mem_range] at hj₁ hj₂
      have := congrArg Fin.val h; dsimp at this; omega
    · intro i hi
      have hlt : i.val < i₀.val := (Finset.mem_filter.mp hi).2
      refine ⟨i₀.val - i.val - 1, Finset.mem_range.mpr (by omega), ?_⟩
      ext; dsimp; omega
    · intro j hj
      rw [Finset.mem_range] at hj
      dsimp
      have hexp : 2 * (((i₀.val - (j + 1) : ℕ) : ℤ) - (i₀.val : ℤ)) =
          -(2 * ((j : ℤ) + 1)) := by omega
      rw [hexp]
  rw [hgt_prod, hlt_prod]
  unfold baseBranchPoly
  let g1 : ℕ → ℂ := fun j =>
    if j + 1 ≤ k - i₀.val then evalList (geomStepList (2 * (j + 1)) qm) ζ
    else 1 - ζ ^ (m * (e * (j + 1)))
  let g2 : ℕ → ℂ := fun j =>
    if j + 1 ≤ i₀.val then -(ζ ^ (2 * (j + 1)) * evalList (geomStepList (2 * (j + 1)) qm) ζ)
    else 1 - ζ ^ (m * (e * (j + 1)))
  rw [evalList_foldr_mulOp (List.range (k / 2)) _ g2 _ ζ (fun j acc => by
    dsimp [g2]
    split_ifs
    · rw [evalList_negList, evalList_shiftList, evalList_mulGeomStep]; ring
    · rw [evalList_mulOneSubPow, evalList_oneSubPowList])]
  rw [evalList_foldr_mulOp (List.range k) _ g1 _ ζ (fun j acc => by
    dsimp [g1]
    split_ifs
    · rw [evalList_mulGeomStep]
    · rw [evalList_mulOneSubPow, evalList_oneSubPowList])]
  rw [evalList_oneSubPowList, list_prod_map_range, list_prod_map_range]
  have hp1 : (∏ j ∈ Finset.range k, g1 j) *
      (∏ j ∈ Finset.range (k - i₀.val), (1 - ζ ^ (2 * (j + 1)))) =
      ∏ j ∈ Finset.range k, (1 - Z ^ (e * (j + 1))) := by
    have hle_k : k - i₀.val ≤ k := Nat.sub_le k i₀.val
    rw [← Finset.prod_range_mul_prod_Ico _ hle_k, mul_right_comm, ← Finset.prod_mul_distrib]
    have hlow : ∏ j ∈ Finset.range (k - i₀.val), (g1 j * (1 - ζ ^ (2 * (j + 1)))) =
        ∏ j ∈ Finset.range (k - i₀.val), (1 - Z ^ (e * (j + 1))) := by
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      have hcond : j + 1 ≤ k - i₀.val := by omega
      simp only [g1, hcond, ↓reduceIte]
      rw [mul_comm, mul_evalList_geomStepList]
      have hex : 2 * (j + 1) * qm = m * (e * (j + 1)) := by
        calc 2 * (j + 1) * qm = (2 * qm) * (j + 1) := by ring
          _ = (e * m) * (j + 1) := by rw [h2qm]
          _ = m * (e * (j + 1)) := by ring
      rw [hex, pow_mul, hζ_pow]
    have hhigh : ∏ j ∈ Finset.Ico (k - i₀.val) k, g1 j =
        ∏ j ∈ Finset.Ico (k - i₀.val) k, (1 - Z ^ (e * (j + 1))) := by
      refine Finset.prod_congr rfl fun j hj => ?_
      have hj_ge := (Finset.mem_Ico.mp hj).1
      have hcond : ¬ (j + 1 ≤ k - i₀.val) := by omega
      simp only [g1, hcond, ↓reduceIte, pow_mul, hζ_pow]
    rw [hlow, hhigh, Finset.prod_range_mul_prod_Ico _ hle_k]
  have hp2 : (∏ j ∈ Finset.range (k / 2), g2 j) *
      (∏ j ∈ Finset.range i₀.val, (1 - ζ ^ (-(2 * ((j : ℤ) + 1))))) =
      ∏ j ∈ Finset.range (k / 2), (1 - Z ^ (e * (j + 1))) := by
    have hi₀_half : i₀.val ≤ k / 2 := by omega
    rw [← Finset.prod_range_mul_prod_Ico _ hi₀_half, mul_right_comm, ← Finset.prod_mul_distrib]
    have hlow : ∏ j ∈ Finset.range i₀.val, (g2 j * (1 - ζ ^ (-(2 * ((j : ℤ) + 1))))) =
        ∏ j ∈ Finset.range i₀.val, (1 - Z ^ (e * (j + 1))) := by
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      have hcond : j + 1 ≤ i₀.val := by omega
      simp only [g2, hcond, ↓reduceIte]
      have hneg_pow : (1 - ζ ^ (-(2 * ((j : ℤ) + 1)))) * (-ζ ^ (2 * (j + 1))) =
          1 - ζ ^ (2 * (j + 1)) := by
        have hcast : -(2 * ((j : ℤ) + 1)) = -((2 * (j + 1) : ℕ) : ℤ) := by push_cast; ring
        rw [hcast, zpow_neg, zpow_natCast]
        have hne : ζ ^ (2 * (j + 1)) ≠ 0 := pow_ne_zero _ hζ0
        calc (1 - (ζ ^ (2 * (j + 1)))⁻¹) * (-ζ ^ (2 * (j + 1)))
            = (ζ ^ (2 * (j + 1)))⁻¹ * ζ ^ (2 * (j + 1)) - ζ ^ (2 * (j + 1)) := by ring
          _ = 1 - ζ ^ (2 * (j + 1)) := by rw [inv_mul_cancel₀ hne]
      calc (-(ζ ^ (2 * (j + 1)) * evalList (geomStepList (2 * (j + 1)) qm) ζ)) *
              (1 - ζ ^ (-(2 * ((j : ℤ) + 1))))
          = ((1 - ζ ^ (-(2 * ((j : ℤ) + 1)))) * (-ζ ^ (2 * (j + 1)))) *
              evalList (geomStepList (2 * (j + 1)) qm) ζ := by ring
        _ = (1 - ζ ^ (2 * (j + 1))) * evalList (geomStepList (2 * (j + 1)) qm) ζ := by
              rw [hneg_pow]
        _ = 1 - ζ ^ (2 * (j + 1) * qm) := mul_evalList_geomStepList _ _ _
        _ = 1 - Z ^ (e * (j + 1)) := by
              have hex : 2 * (j + 1) * qm = m * (e * (j + 1)) := by
                calc 2 * (j + 1) * qm = (2 * qm) * (j + 1) := by ring
                  _ = (e * m) * (j + 1) := by rw [h2qm]
                  _ = m * (e * (j + 1)) := by ring
              rw [hex, pow_mul, hζ_pow]
    have hhigh : ∏ j ∈ Finset.Ico i₀.val (k / 2), g2 j =
        ∏ j ∈ Finset.Ico i₀.val (k / 2), (1 - Z ^ (e * (j + 1))) := by
      refine Finset.prod_congr rfl fun j hj => ?_
      have hj_ge := (Finset.mem_Ico.mp hj).1
      have hcond : ¬ (j + 1 ≤ i₀.val) := by omega
      simp only [g2, hcond, ↓reduceIte, pow_mul, hζ_pow]
    rw [hlow, hhigh, Finset.prod_range_mul_prod_Ico _ hi₀_half]
  have huden : evalList (univDenomList k) Z =
      (∏ j ∈ Finset.range k, (1 - Z ^ (e * (j + 1)))) *
        (∏ j ∈ Finset.range (k / 2), (1 - Z ^ (e * (j + 1)))) := by
    rw [evalList_univDenomList]
    unfold univDenomExponents
    rw [List.map_append, List.prod_append, List.map_map, List.map_map]
    dsimp [Function.comp_def, e]
    rw [list_prod_map_range, list_prod_map_range]
  rw [huden]
  linear_combination (1 - ζ ^ 2) *
    ((∏ j ∈ Finset.range (k / 2), (1 - Z ^ (e * (j + 1)))) * hp1 +
      (∏ j ∈ Finset.range (k - i₀.val), (1 - ζ ^ (2 * (j + 1)))) *
        (∏ j ∈ Finset.range k, g1 j) * hp2)

private lemma evalList_foldr_addList {α : Type*} (L : List α) (f : α → List ℤ) (z : ℂ) :
    evalList (L.foldr (fun x acc => addList (f x) acc) []) z =
      (L.map fun x => evalList (f x) z).sum := by
  induction L with
  | nil => simp [evalList]
  | cons x xs ih =>
    simp only [List.foldr_cons, evalList_addList, ih, List.map_cons, List.sum_cons]

private lemma list_sum_filter_range_negWeight (k : ℕ) (g : ℕ → ℂ) :
    (((List.range k).filter fun i₀ => decide (2 * i₀ < k)).map g).sum =
      ∑ i₀ ∈ negWeightIndices k, g i₀.val := by
  have hgen : ∀ N : ℕ,
      (((List.range N).filter fun i₀ => decide (2 * i₀ < k)).map g).sum =
        ∑ i₀ ∈ (Finset.range N).filter (fun i₀ => 2 * i₀ < k), g i₀ := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [List.range_succ, List.filter_append, List.map_append, List.sum_append, ih,
        Finset.range_add_one, Finset.filter_insert]
      by_cases hlt : 2 * N < k
      · simp only [List.filter_cons, hlt, decide_true, List.filter_nil, List.map_cons,
          List.map_nil, List.sum_cons, List.sum_nil, add_zero, ↓reduceIte]
        rw [Finset.sum_insert (by simp), add_comm]
      · simp [hlt]
  rw [hgen k]
  refine Finset.sum_bij (fun i₀ hi₀ => ⟨i₀, by
      have := (Finset.mem_filter.mp hi₀).1; rw [Finset.mem_range] at this; omega⟩) ?_ ?_ ?_ ?_
  · intro i₀ hi₀
    have hlt := (Finset.mem_filter.mp hi₀).2
    simp [negWeightIndices, hlt]
  · intro a _ b _ h; exact congrArg Fin.val h
  · intro i₀ hi₀
    have hlt : 2 * i₀.val < k := (Finset.mem_filter.mp hi₀).2
    exact ⟨i₀.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hlt⟩, by ext; rfl⟩
  · intro _ _; rfl

/-- **Universal Cyclotomic Clearing Theorem** (`∀ k ≥ 1`, `∀ a : ℕ`, `∀ ‖X‖ < 1`):
`(univDenomList k)(X) * hankelModeSeries k a X = (modeNumList k a)(X)`. -/
theorem evalList_univDenomList_mul_hankelModeSeries {k : ℕ} (hk : 1 ≤ k) (a : ℕ) {X : ℂ}
    (hX : ‖X‖ < 1) :
    evalList (univDenomList k) X * hankelModeSeries k a X =
      evalList (modeNumList k a) X := by
  have h_nonzero : ∀ Y : ℂ, Y ≠ 0 → ‖Y‖ < 1 →
      evalList (univDenomList k) Y * hankelModeSeries k a Y =
        evalList (modeNumList k a) Y := by
    intro Y hY0 hY1
    unfold modeNumList
    rw [evalList_foldr_addList, list_sum_filter_range_negWeight,
      hankelModeSeries_eq_partialFraction hk a hY0 hY1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i₀ hi₀ => ?_
    have hi₀_lt : 2 * i₀.val < k := (Finset.mem_filter.mp hi₀).2
    have hm : 1 ≤ k - 2 * i₀.val := by omega
    rw [← evalList_avgList hm hY0, ← mul_assoc,
      mul_comm (evalList (univDenomList k) Y) (((k - 2 * i₀.val : ℕ) : ℂ)⁻¹), mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₀ _ => ?_
    rw [evalList_shiftList]
    have hζ0 : rootOf (k - 2 * i₀.val) Y j₀ ≠ 0 := rootOf_ne_zero _ Y j₀
    have hζ_pow : (rootOf (k - 2 * i₀.val) Y j₀) ^ (k - 2 * i₀.val) = Y :=
      rootOf_pow hm hY0 j₀
    have hζ_lt1 : ‖rootOf (k - 2 * i₀.val) Y j₀‖ < 1 :=
      norm_rootOf_lt_one hm hY0 hY1 j₀
    have hζ_ne1 : ∀ d : ℕ, 1 ≤ d → (rootOf (k - 2 * i₀.val) Y j₀) ^ (2 * d) ≠ 1 := by
      intro d hd h1
      have hn1 : ‖(rootOf (k - 2 * i₀.val) Y j₀) ^ (2 * d)‖ = 1 := by rw [h1, norm_one]
      rw [norm_pow] at hn1
      have : ‖rootOf (k - 2 * i₀.val) Y j₀‖ ^ (2 * d) < 1 :=
        pow_lt_one₀ (norm_nonneg _) hζ_lt1 (by omega)
      linarith
    rw [evalList_baseBranchPoly_eq i₀ hi₀_lt hζ0 hζ_pow hζ_ne1]
    ring
  rcases ne_or_eq X 0 with hX0 | rfl
  · exact h_nonzero X hX0 hX
  · let seq : ℕ → ℂ := fun n => (((n : ℝ) + 2 : ℝ) : ℂ)⁻¹
    have hseq_ne : ∀ n : ℕ, seq n ≠ 0 := fun n =>
      inv_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))
    have hseq_lt : ∀ n : ℕ, ‖seq n‖ < 1 := by
      intro n
      dsimp [seq]
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact inv_lt_one_of_one_lt₀ (by linarith)
    have hseq_lim : Tendsto seq atTop (𝓝 (0 : ℂ)) := by
      have hreal : Tendsto (fun n : ℕ => ((n : ℝ) + 2)⁻¹) atTop (𝓝 (0 : ℝ)) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      exact ((Complex.continuous_ofReal.tendsto 0).comp hreal).congr fun n => by simp [seq]
    have hL_cont : ContinuousAt (fun Y => evalList (univDenomList k) Y * hankelModeSeries k a Y) 0 :=
      (differentiable_evalList _).continuous.continuousAt.mul
        (analyticAt_hankelModeSeries k a (by simp)).continuousAt
    have hR_cont : ContinuousAt (evalList (modeNumList k a)) 0 :=
      (differentiable_evalList _).continuous.continuousAt
    exact tendsto_nhds_unique (hL_cont.tendsto.comp hseq_lim)
      ((hR_cont.tendsto.comp hseq_lim).congr'
        (Eventually.of_forall fun n => (h_nonzero (seq n) (hseq_ne n) (hseq_lt n)).symm))

lemma evalList_modeNumList_zero {k : ℕ} (hk : 1 ≤ k) (a : ℕ) :
    evalList (modeNumList k a) 0 = if a = 0 then 1 else 0 := by
  rw [← evalList_univDenomList_mul_hankelModeSeries hk a (by simp),
    evalList_univDenomList_zero, one_mul, hankelModeSeries_zero_arg]

/-- **Molien Reciprocity for `modeNumList k 0`** (`∀ k ≥ 3`, `0 < ‖X‖ < 1`). -/
theorem evalList_modeNumList_zero_inv {k : ℕ} (hk : 3 ≤ k) {X : ℂ}
    (hX0 : X ≠ 0) (hX1 : ‖X‖ < 1) :
    evalList (modeNumList k 0) (X⁻¹) =
      (-1 : ℂ) ^ ((univDenomExponents k).length + k) *
        (X ^ (univDenomDeg k - (k + 1)))⁻¹ *
        evalList (modeNumList k 0) X := by
  have hdeg_ge : k + 1 ≤ univDenomDeg k := by
    unfold univDenomDeg univDenomExponents
    rw [List.sum_append]
    have he : 1 ≤ parityStep k := by unfold parityStep; split <;> omega
    have h1 : k + 1 ≤ ((List.range k).map fun j => parityStep k * (j + 1)).sum := by
      have hge : ∀ j : ℕ, j + 1 ≤ parityStep k * (j + 1) := fun j =>
        by simpa using Nat.mul_le_mul_right (j + 1) he
      have hsum_range : ∀ N : ℕ, N * (N + 1) / 2 ≤
          ((List.range N).map fun j => parityStep k * (j + 1)).sum := by
        intro N
        induction N with
        | zero => simp
        | succ N ih =>
          rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
            List.sum_singleton]
          have hstep : (N + 1) * (N + 2) / 2 ≤ N * (N + 1) / 2 + (N + 1) := by
            have : (N + 1) * (N + 2) = N * (N + 1) + 2 * (N + 1) := by ring
            omega
          exact hstep.trans (Nat.add_le_add ih (hge N))
      refine (?_ : k + 1 ≤ k * (k + 1) / 2).trans (hsum_range k)
      have : 2 * (k + 1) ≤ k * (k + 1) := Nat.mul_le_mul_right (k + 1) (by omega)
      omega
    exact h1.trans (Nat.le_add_right _ _)
  unfold modeNumList
  simp only [shiftList]
  rw [evalList_foldr_addList, list_sum_filter_range_negWeight]
  have hbranch : ∀ i₀ ∈ negWeightIndices k,
      evalList (avgList (k - 2 * i₀.val) (baseBranchPoly k i₀.val)) (X⁻¹) =
        evalList (univDenomList k) (X⁻¹) * (-1 : ℂ) ^ (k + 1) * X ^ (k + 1) *
          (((k - 2 * i₀.val : ℕ) : ℂ)⁻¹ *
            ∑ j₀ : Fin (k - 2 * i₀.val),
              ((rootOf (k - 2 * i₀.val) X j₀) ^ (-2 : ℤ) *
                (1 - (rootOf (k - 2 * i₀.val) X j₀) ^ 2)) /
                ∏ i ∈ Finset.univ.erase i₀,
                  (1 - (rootOf (k - 2 * i₀.val) X j₀) ^ (2 * ((i.val : ℤ) - (i₀.val : ℤ))))) := by
    intro i₀ hi₀
    have hi₀_lt : 2 * i₀.val < k := (Finset.mem_filter.mp hi₀).2
    set m : ℕ := k - 2 * i₀.val
    have hm : 1 ≤ m := by omega
    rw [← evalList_avgList hm (inv_ne_zero hX0)]
    have hbij_roots : ∑ j : Fin m, evalList (baseBranchPoly k i₀.val) (rootOf m (X⁻¹) j) =
        ∑ j₀ : Fin m, evalList (baseBranchPoly k i₀.val) ((rootOf m X j₀)⁻¹) := by
      symm
      have hmem_inv : ∀ j₀ : Fin m,
          (rootOf m X j₀)⁻¹ ∈ (Finset.univ : Finset (Fin m)).image (rootOf m (X⁻¹)) := by
        intro j₀
        have hp_zero : ((Polynomial.X ^ m - Polynomial.C (X⁻¹) : Polynomial ℂ)).eval
            ((rootOf m X j₀)⁻¹) = 0 := by
          simp [inv_pow, rootOf_pow hm hX0 j₀]
        rw [poly_X_pow_sub_C_eq_prod_rootOf hm (inv_ne_zero hX0), Polynomial.eval_prod,
          Finset.prod_eq_zero_iff] at hp_zero
        obtain ⟨j, _, hj0⟩ := hp_zero
        simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hj0
        exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj0.symm⟩
      rw [← Finset.sum_image (f := evalList (baseBranchPoly k i₀.val))
        (fun j₁ _ j₂ _ h => rootOf_injective hm (X⁻¹) h)]
      rw [← Finset.sum_image (f := evalList (baseBranchPoly k i₀.val))
        (fun j₁ _ j₂ _ h => rootOf_injective hm X (inv_injective h))]
      congr 1
      apply Finset.eq_of_subset_of_card_le
      · intro z hz
        rw [Finset.mem_image] at hz
        obtain ⟨j₀, _, rfl⟩ := hz
        exact hmem_inv j₀
      · rw [Finset.card_image_of_injective _ (rootOf_injective hm (X⁻¹)),
          Finset.card_image_of_injective _ (fun j₁ j₂ h => rootOf_injective hm X (inv_injective h))]
    rw [hbij_roots]
    have hterm : ∀ j₀ : Fin m,
        evalList (baseBranchPoly k i₀.val) ((rootOf m X j₀)⁻¹) =
          evalList (univDenomList k) (X⁻¹) * (-1 : ℂ) ^ (k + 1) * X ^ (k + 1) *
            (((rootOf m X j₀) ^ (-2 : ℤ) * (1 - (rootOf m X j₀) ^ 2)) /
              ∏ i ∈ Finset.univ.erase i₀,
                (1 - (rootOf m X j₀) ^ (2 * ((i.val : ℤ) - (i₀.val : ℤ))))) := by
      intro j₀
      set ζ : ℂ := rootOf m X j₀
      have hζ0 : ζ ≠ 0 := rootOf_ne_zero m X j₀
      have hζ_pow : ζ ^ m = X := rootOf_pow hm hX0 j₀
      have hζ_lt1 : ‖ζ‖ < 1 := norm_rootOf_lt_one hm hX0 hX1 j₀
      have hη_ne1 : ∀ d : ℕ, 1 ≤ d → (ζ⁻¹) ^ (2 * d) ≠ 1 := by
        intro d hd h1
        rw [inv_pow, inv_eq_one] at h1
        have hn1 : ‖ζ ^ (2 * d)‖ = 1 := by rw [h1, norm_one]
        rw [norm_pow] at hn1
        have : ‖ζ‖ ^ (2 * d) < 1 := pow_lt_one₀ (norm_nonneg _) hζ_lt1 (by omega)
        linarith
      rw [evalList_baseBranchPoly_eq i₀ hi₀_lt (inv_ne_zero hζ0)
        (by rw [inv_pow, hζ_pow]) hη_ne1]
      have hnum_inv : (1 : ℂ) - (ζ⁻¹) ^ 2 = -ζ ^ (-2 : ℤ) * (1 - ζ ^ 2) := by
        have h2 : ζ ^ (-2 : ℤ) = (ζ ^ 2)⁻¹ := by
          have : (-2 : ℤ) = -((2 : ℕ) : ℤ) := rfl
          rw [this, zpow_neg, zpow_natCast]
        rw [h2, inv_pow]
        have hz2 : ζ ^ 2 ≠ 0 := pow_ne_zero 2 hζ0
        calc (1 : ℂ) - (ζ ^ 2)⁻¹ = (ζ ^ 2)⁻¹ * ζ ^ 2 - (ζ ^ 2)⁻¹ := by
              rw [inv_mul_cancel₀ hz2]
          _ = -(ζ ^ 2)⁻¹ * (1 - ζ ^ 2) := by ring
      have hden_inv : ∏ i ∈ Finset.univ.erase i₀,
            (1 - (ζ⁻¹) ^ (2 * ((i.val : ℤ) - (i₀.val : ℤ)))) =
          (-1 : ℂ) ^ k * (X ^ (k + 1))⁻¹ *
            ∏ i ∈ Finset.univ.erase i₀,
              (1 - ζ ^ (2 * ((i.val : ℤ) - (i₀.val : ℤ)))) := by
        have hfac : ∀ i ∈ (Finset.univ.erase i₀ : Finset (Fin (k + 1))),
            (1 - (ζ⁻¹) ^ (2 * ((i.val : ℤ) - (i₀.val : ℤ)))) =
              ((-1 : ℂ) * ζ ^ (-2 * ((i.val : ℤ) - (i₀.val : ℤ)))) *
                (1 - ζ ^ (2 * ((i.val : ℤ) - (i₀.val : ℤ)))) := by
          intro i _
          rw [inv_zpow, ← zpow_neg]
          have hne : ζ ^ (2 * ((i.val : ℤ) - (i₀.val : ℤ))) ≠ 0 := zpow_ne_zero _ hζ0
          have hneg_eq : -(2 * ((i.val : ℤ) - (i₀.val : ℤ))) =
              -2 * ((i.val : ℤ) - (i₀.val : ℤ)) := by ring
          rw [hneg_eq]
          have hmul1 : ζ ^ (-2 * ((i.val : ℤ) - (i₀.val : ℤ))) *
              ζ ^ (2 * ((i.val : ℤ) - (i₀.val : ℤ))) = 1 := by
            rw [← zpow_add₀ hζ0]; simp
          linear_combination -hmul1
        rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
        have hcard_er : ((Finset.univ : Finset (Fin (k + 1))).erase i₀).card = k := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin]; omega
        rw [Finset.prod_const, hcard_er]
        have hzpow_prod : ∏ i ∈ (Finset.univ : Finset (Fin (k + 1))).erase i₀,
              ζ ^ (-2 * ((i.val : ℤ) - (i₀.val : ℤ))) = (X ^ (k + 1))⁻¹ := by
          have hsum_zpow : ∀ (S : Finset (Fin (k + 1))),
              ∏ i ∈ S, ζ ^ (-2 * ((i.val : ℤ) - (i₀.val : ℤ))) =
                ζ ^ (∑ i ∈ S, (-2 * ((i.val : ℤ) - (i₀.val : ℤ)))) := by
            intro S
            induction S using Finset.cons_induction with
            | empty => simp
            | cons a S ha ih => rw [Finset.prod_cons, Finset.sum_cons, ih, zpow_add₀ hζ0]
          rw [hsum_zpow]
          have htot : ∑ i ∈ (Finset.univ : Finset (Fin (k + 1))).erase i₀,
                (-2 * ((i.val : ℤ) - (i₀.val : ℤ))) = -(((k + 1) * m : ℕ) : ℤ) := by
            have hadd := Finset.add_sum_erase (Finset.univ : Finset (Fin (k + 1)))
              (fun i => -2 * ((i.val : ℤ) - (i₀.val : ℤ))) (Finset.mem_univ i₀)
            simp only [sub_self, mul_zero, zero_add] at hadd
            rw [hadd, Fin.sum_univ_eq_sum_range (fun j => -2 * ((j : ℤ) - (i₀.val : ℤ))) (k + 1)]
            have hrng : ∀ N : ℕ, 2 * (∑ j ∈ Finset.range N, (j : ℤ)) =
                (N : ℤ) * ((N : ℤ) - 1) := by
              intro N
              induction N with
              | zero => simp
              | succ N ih =>
                rw [Finset.sum_range_succ, mul_add, ih]
                push_cast; ring
            have hlin : ∑ j ∈ Finset.range (k + 1), (-2 * ((j : ℤ) - (i₀.val : ℤ))) =
                -(2 * (∑ j ∈ Finset.range (k + 1), (j : ℤ))) +
                  ∑ _j ∈ Finset.range (k + 1), (2 * (i₀.val : ℤ)) := by
              rw [← neg_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ => by ring
            rw [hlin, hrng (k + 1), Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            have hm_cast : ((m : ℕ) : ℤ) = (k : ℤ) - 2 * (i₀.val : ℤ) := by
              dsimp [m]; omega
            push_cast [hm_cast]; ring
          rw [htot, zpow_neg, zpow_natCast, mul_comm (k + 1) m, pow_mul, hζ_pow]
        rw [hzpow_prod]
      rw [hnum_inv, hden_inv]
      set D_er : ℂ := ∏ i ∈ Finset.univ.erase i₀, (1 - ζ ^ (2 * ((i.val : ℤ) - (i₀.val : ℤ))))
      set U_inv : ℂ := evalList (univDenomList k) X⁻¹
      set Z_num : ℂ := ζ ^ (-2 : ℤ) * (1 - ζ ^ 2)
      set MK : ℂ := (-1 : ℂ) ^ k
      set XK : ℂ := X ^ (k + 1)
      have hm1_succ : (-1 : ℂ) ^ (k + 1) = (-1 : ℂ) * MK := pow_succ' (-1 : ℂ) k
      have hm1_sq : MK * MK = 1 := by
        dsimp [MK]; rw [← mul_pow]; norm_num
      have hMK_inv : MK⁻¹ = MK := inv_eq_of_mul_eq_one_right hm1_sq
      have hnegZ : -ζ ^ (-2 : ℤ) * (1 - ζ ^ 2) = -Z_num := by dsimp [Z_num]; ring
      rw [hm1_succ, hnegZ]
      simp only [div_eq_mul_inv, mul_inv, inv_inv, hMK_inv]
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    ring
  rw [Finset.sum_congr rfl hbranch, ← Finset.mul_sum,
    reciprocity_partialFraction_eq_neg_hankelModeSeries hk hX0 hX1,
    evalList_univDenomList_inv k hX0]
  have hclear := evalList_univDenomList_mul_hankelModeSeries (by omega : 1 ≤ k) 0 hX1
  have hpow_sub : (X ^ univDenomDeg k)⁻¹ * X ^ (k + 1) = (X ^ (univDenomDeg k - (k + 1)))⁻¹ := by
    have hsplit_deg : univDenomDeg k = (univDenomDeg k - (k + 1)) + (k + 1) := by omega
    nth_rw 1 [hsplit_deg]
    rw [pow_add, mul_inv, mul_assoc, inv_mul_cancel₀ (pow_ne_zero (k + 1) hX0), mul_one]
  have hsign : (-1 : ℂ) ^ (univDenomExponents k).length * (-1 : ℂ) ^ (k + 1) * (-1 : ℂ) =
      (-1 : ℂ) ^ ((univDenomExponents k).length + k) := by
    rw [pow_add, pow_succ']; ring
  calc (-1 : ℂ) ^ (univDenomExponents k).length * (X ^ univDenomDeg k)⁻¹ *
          evalList (univDenomList k) X * (-1 : ℂ) ^ (k + 1) * X ^ (k + 1) *
          (-hankelModeSeries k 0 X)
      = ((-1 : ℂ) ^ (univDenomExponents k).length * (-1 : ℂ) ^ (k + 1) * (-1 : ℂ)) *
          ((X ^ univDenomDeg k)⁻¹ * X ^ (k + 1)) *
          (evalList (univDenomList k) X * hankelModeSeries k 0 X) := by ring
    _ = (-1 : ℂ) ^ ((univDenomExponents k).length + k) *
          (X ^ (univDenomDeg k - (k + 1)))⁻¹ * evalList (modeNumList k 0) X := by
          rw [hsign, hpow_sub, hclear]

/-! ## Section 3: Linear Mode Recurrences, Solvable Zeta Ratios (`1 ≤ k ≤ 4`), and `k = 5, 6, 8` -/

/-- Two entire `List ℤ` polynomials agreeing on `ball (0 : ℂ) 1` agree everywhere on `ℂ`. -/
lemma evalList_eq_of_eqOn_unitBall (p q : List ℤ)
    (h : ∀ X : ℂ, ‖X‖ < 1 → evalList p X = evalList q X) :
    ∀ X : ℂ, evalList p X = evalList q X := by
  have hp : AnalyticOnNhd ℂ (evalList p) Set.univ := fun z _ =>
    (differentiable_evalList p).differentiableOn.analyticAt Filter.univ_mem
  have hq : AnalyticOnNhd ℂ (evalList q) Set.univ := fun z _ =>
    (differentiable_evalList q).differentiableOn.analyticAt Filter.univ_mem
  have hev : evalList p =ᶠ[𝓝 (0 : ℂ)] evalList q := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with X hX
    rw [mem_ball, dist_zero_right] at hX
    exact h X hX
  exact fun X => hp.eqOn_of_preconnected_of_eventuallyEq hq isPreconnected_univ (Set.mem_univ 0) hev
    (Set.mem_univ X)

/-- General linear recurrence in the radial mode index `a` for `hankelModeSeries k a X` induced by a
polynomial annihilating `ζ²` across all negative-weight roots `ζ^{k - 2 i₀} = X`. -/
theorem hankelModeSeries_linear_rel {k L : ℕ} (hk : 1 ≤ k) (c : Fin (L + 1) → ℂ → ℂ)
    (hc_cont : ∀ r : Fin (L + 1), ContinuousAt (c r) 0)
    (hvanish : ∀ (Y : ℂ) (i₀ : Fin (k + 1)), 2 * i₀.val < k →
      ∀ ζ : ℂ, ζ ^ (k - 2 * i₀.val) = Y →
        ∑ r : Fin (L + 1), c r Y * (ζ ^ 2) ^ r.val = 0)
    (a : ℕ) {X : ℂ} (hX : ‖X‖ < 1) :
    ∑ r : Fin (L + 1), c r X * hankelModeSeries k (a + r.val) X = 0 := by
  have h_nz : ∀ Y : ℂ, Y ≠ 0 → ‖Y‖ < 1 →
      ∑ r : Fin (L + 1), c r Y * hankelModeSeries k (a + r.val) Y = 0 := by
    intro Y hY0 hY1
    simp_rw [hankelModeSeries_eq_partialFraction hk _ hY0 hY1, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i₀ hi₀ => ?_
    have hi₀_lt : 2 * i₀.val < k := (Finset.mem_filter.mp hi₀).2
    have hm : 1 ≤ k - 2 * i₀.val := by omega
    simp_rw [← mul_assoc, mul_comm (c _ Y) (((k - 2 * i₀.val : ℕ) : ℂ)⁻¹), mul_assoc,
      ← Finset.mul_sum]
    suffices h0 : ∑ j₀ : Fin (k - 2 * i₀.val),
        ∑ r : Fin (L + 1),
          c r Y * (((rootOf (k - 2 * i₀.val) Y j₀) ^ (2 * (a + r.val)) *
            (1 - (rootOf (k - 2 * i₀.val) Y j₀) ^ 2)) /
            ∏ i ∈ Finset.univ.erase i₀,
              (1 - (rootOf (k - 2 * i₀.val) Y j₀) ^ (2 * ((i.val : ℤ) - (i₀.val : ℤ))))) = 0 by
      have hswap : ∑ r : Fin (L + 1),
          c r Y * ∑ j₀ : Fin (k - 2 * i₀.val),
            (((rootOf (k - 2 * i₀.val) Y j₀) ^ (2 * (a + r.val)) *
              (1 - (rootOf (k - 2 * i₀.val) Y j₀) ^ 2)) /
              ∏ i ∈ Finset.univ.erase i₀,
                (1 - (rootOf (k - 2 * i₀.val) Y j₀) ^ (2 * ((i.val : ℤ) - (i₀.val : ℤ))))) = 0 := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact h0
      rw [hswap, mul_zero]
    refine Finset.sum_eq_zero fun j₀ _ => ?_
    set ζ : ℂ := rootOf (k - 2 * i₀.val) Y j₀
    have hζ_pow : ζ ^ (k - 2 * i₀.val) = Y := rootOf_pow hm hY0 j₀
    have hrew : ∀ r : Fin (L + 1),
        c r Y * ((ζ ^ (2 * (a + r.val)) * (1 - ζ ^ 2)) /
          ∏ i ∈ Finset.univ.erase i₀, (1 - ζ ^ (2 * ((i.val : ℤ) - (i₀.val : ℤ))))) =
        (c r Y * (ζ ^ 2) ^ r.val) *
          ((ζ ^ (2 * a) * (1 - ζ ^ 2)) /
            ∏ i ∈ Finset.univ.erase i₀, (1 - ζ ^ (2 * ((i.val : ℤ) - (i₀.val : ℤ))))) := by
      intro r
      have hp : ζ ^ (2 * (a + r.val)) = ζ ^ (2 * a) * (ζ ^ 2) ^ r.val := by
        rw [← pow_mul, ← pow_add, Nat.mul_add]
      rw [hp]; ring
    simp_rw [hrew, ← Finset.sum_mul, hvanish Y i₀ hi₀_lt ζ hζ_pow, zero_mul]
  rcases ne_or_eq X 0 with hX0 | rfl
  · exact h_nz X hX0 hX
  · let seq : ℕ → ℂ := fun n => (((n : ℝ) + 2 : ℝ) : ℂ)⁻¹
    have hseq_ne : ∀ n : ℕ, seq n ≠ 0 := fun n =>
      inv_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))
    have hseq_lt : ∀ n : ℕ, ‖seq n‖ < 1 := by
      intro n; dsimp [seq]
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact inv_lt_one_of_one_lt₀ (by linarith)
    have hseq_lim : Tendsto seq atTop (𝓝 (0 : ℂ)) := by
      have hreal : Tendsto (fun n : ℕ => ((n : ℝ) + 2)⁻¹) atTop (𝓝 (0 : ℝ)) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      exact ((Complex.continuous_ofReal.tendsto 0).comp hreal).congr fun n => by simp [seq]
    have hcont : ContinuousAt
        (fun Y => ∑ r : Fin (L + 1), c r Y * hankelModeSeries k (a + r.val) Y) 0 := by
      have : ∀ S : Finset (Fin (L + 1)),
          ContinuousAt (fun Y => ∑ r ∈ S, c r Y * hankelModeSeries k (a + r.val) Y) 0 := by
        intro S
        induction S using Finset.cons_induction with
        | empty => simpa using continuousAt_const
        | cons r S hr ih =>
          simp_rw [Finset.sum_cons]
          exact ((hc_cont r).mul (analyticAt_hankelModeSeries k (a + r.val) (by simp)).continuousAt).add ih
      exact this Finset.univ
    exact tendsto_nhds_unique (hcont.tendsto.comp hseq_lim)
      (tendsto_const_nhds.congr'
        (Eventually.of_forall fun n => (h_nz (seq n) (hseq_ne n) (hseq_lt n)).symm))

/-- Fast `O(N)` multiplication by `∏_{d ∈ exps} (1 - z^d)`. -/
def mulOneSubPowList (exps : List ℕ) (p : List ℤ) : List ℤ :=
  exps.foldr mulOneSubPow p

lemma evalList_mulOneSubPowList (exps : List ℕ) (p : List ℤ) (z : ℂ) :
    evalList (mulOneSubPowList exps p) z =
      (exps.map fun d => (1 : ℂ) - z ^ d).prod * evalList p z := by
  unfold mulOneSubPowList
  exact evalList_foldr_mulOp exps mulOneSubPow (fun d => (1 : ℂ) - z ^ d) p z
    (fun d acc => by rw [evalList_mulOneSubPow, evalList_oneSubPowList])

private lemma one_sub_pow_ne_zero {d : ℕ} (hd : 1 ≤ d) {X : ℂ} (hX : ‖X‖ < 1) :
    1 - X ^ d ≠ 0 := by
  intro h0
  have h1 : X ^ d = 1 := by linear_combination -h0
  have hn1 : ‖X ^ d‖ = 1 := by rw [h1, norm_one]
  rw [norm_pow] at hn1
  have : ‖X‖ ^ d < 1 := pow_lt_one₀ (norm_nonneg X) hX (by omega)
  linarith

private lemma prod_one_sub_pow_ne_zero {exps : List ℕ} (hexps : ∀ d ∈ exps, 1 ≤ d)
    {X : ℂ} (hX : ‖X‖ < 1) :
    (exps.map fun d => (1 : ℂ) - X ^ d).prod ≠ 0 := by
  induction exps with
  | nil => simp
  | cons d ds ih =>
    simp only [List.map_cons, List.prod_cons]
    exact mul_ne_zero (one_sub_pow_ne_zero (hexps d List.mem_cons_self) hX)
      (ih fun d' hd' => hexps d' (List.mem_cons_of_mem d hd'))

/-- Initial radial modes `R_{k, a}(X)` from fast `O(N)` `rfl` polynomial certificates. -/
private lemma hankelModeSeries_of_exps_eq {k a : ℕ} (hk : 1 ≤ k) (D P : List ℤ) (exps : List ℕ)
    (hexps : ∀ d ∈ exps, 1 ≤ d)
    (hDE : trimList (mulOneSubPowList exps D) = trimList (univDenomList k))
    (hEP : trimList (mulOneSubPowList exps P) = trimList (modeNumList k a))
    {X : ℂ} (hX : ‖X‖ < 1) :
    evalList D X * hankelModeSeries k a X = evalList P X := by
  apply mul_left_cancel₀ (prod_one_sub_pow_ne_zero hexps hX)
  have h1 : (exps.map fun d => (1 : ℂ) - X ^ d).prod * (evalList D X * hankelModeSeries k a X) =
      evalList (univDenomList k) X * hankelModeSeries k a X := by
    rw [← mul_assoc, ← evalList_mulOneSubPowList, ← evalList_trimList (mulOneSubPowList exps D),
      hDE, evalList_trimList]
  have h2 : (exps.map fun d => (1 : ℂ) - X ^ d).prod * evalList P X =
      evalList (modeNumList k a) X := by
    rw [← evalList_mulOneSubPowList, ← evalList_trimList (mulOneSubPowList exps P),
      hEP, evalList_trimList]
  rw [h1, h2]
  exact evalList_univDenomList_mul_hankelModeSeries hk a hX

/-! ### Solvable regime `k = 1, 2, 3, 4` and classical `a = 0` invariant series -/

theorem hankelModeSeries_one (a : ℕ) {X : ℂ} (hX : ‖X‖ < 1) :
    hankelModeSeries 1 a X = X ^ (2 * a) := by
  induction a with
  | zero =>
    have h := hankelModeSeries_of_exps_eq (k := 1) (a := 0) (by omega)
      [1] [1] [2] (by decide) rfl rfl hX
    simpa [evalList] using h
  | succ a ih =>
    have hrel := hankelModeSeries_linear_rel (k := 1) (L := 1) (by omega)
      (fun r Y => if r.val = 0 then -Y ^ 2 else 1)
      (fun r => by
        by_cases hr : r.val = 0
        · simp only [hr, ↓reduceIte]; exact (continuous_id.pow 2).neg.continuousAt
        · simp only [hr, ↓reduceIte]; exact continuousAt_const)
      (fun Y i₀ hi₀ ζ hζ => by
        have hi0 : i₀.val = 0 := by omega
        rw [hi0] at hζ; simp only [Nat.mul_zero, Nat.sub_zero, pow_one] at hζ
        rw [Fin.sum_univ_two]; simp [hζ])
      a hX
    rw [Fin.sum_univ_two] at hrel
    simp only [Fin.val_zero, ↓reduceIte, add_zero, Fin.val_one, one_ne_zero, one_mul] at hrel
    have hstep : hankelModeSeries 1 (a + 1) X = X ^ 2 * hankelModeSeries 1 a X := by
      linear_combination hrel
    rw [hstep, ih, ← pow_add]
    congr 1; omega

theorem localCentralFactor_one {X t : ℂ} (hX : ‖X‖ < 1) (ht : ‖t‖ < 1) :
    localCentralFactor 1 X t = (1 - X ^ 2 * t)⁻¹ := by
  unfold localCentralFactor
  have hrew : (fun a : ℕ => hankelModeSeries 1 a X * t ^ a) =
      fun a : ℕ => (X ^ 2 * t) ^ a := by
    ext a; rw [hankelModeSeries_one a hX, mul_pow, ← pow_mul]
  rw [hrew]
  have hnorm : ‖X ^ 2 * t‖ < 1 := by
    rw [norm_mul, norm_pow]
    have hX2 : ‖X‖ ^ 2 ≤ 1 := (pow_lt_one₀ (norm_nonneg X) hX (by omega)).le
    calc ‖X‖ ^ 2 * ‖t‖ ≤ 1 * ‖t‖ := mul_le_mul_of_nonneg_right hX2 (norm_nonneg t)
      _ < 1 := by linarith
  exact tsum_geometric_of_norm_lt_one hnorm

theorem hankelModeSeries_two (a : ℕ) {X : ℂ} (hX : ‖X‖ < 1) :
    (1 - X ^ 2) * hankelModeSeries 2 a X = X ^ a := by
  induction a with
  | zero =>
    have h := hankelModeSeries_of_exps_eq (k := 2) (a := 0) (by omega)
      (oneSubPowList 2) [1] [1, 1] (by decide) rfl rfl hX
    simpa [evalList_oneSubPowList, evalList] using h
  | succ a ih =>
    have hrel := hankelModeSeries_linear_rel (k := 2) (L := 1) (by omega)
      (fun r Y => if r.val = 0 then -Y else 1)
      (fun r => by
        by_cases hr : r.val = 0
        · simp only [hr, ↓reduceIte]; exact continuous_id.neg.continuousAt
        · simp only [hr, ↓reduceIte]; exact continuousAt_const)
      (fun Y i₀ hi₀ ζ hζ => by
        have hi0 : i₀.val = 0 := by omega
        rw [hi0] at hζ; simp only [Nat.mul_zero, Nat.sub_zero] at hζ
        rw [Fin.sum_univ_two]; simp [hζ])
      a hX
    rw [Fin.sum_univ_two] at hrel
    simp only [Fin.val_zero, ↓reduceIte, add_zero, Fin.val_one, one_ne_zero, one_mul] at hrel
    have hstep : hankelModeSeries 2 (a + 1) X = X * hankelModeSeries 2 a X := by
      linear_combination hrel
    rw [hstep, ← mul_assoc, mul_comm (1 - X ^ 2) X, mul_assoc, ih, pow_succ']

theorem localCentralFactor_two {X t : ℂ} (hX : ‖X‖ < 1) (ht : ‖t‖ < 1) :
    localCentralFactor 2 X t = ((1 - X ^ 2) * (1 - X * t))⁻¹ := by
  have h1 : (1 - X ^ 2) * localCentralFactor 2 X t = (1 - X * t)⁻¹ := by
    unfold localCentralFactor
    rw [← tsum_mul_left]
    have hrew : (fun a : ℕ => (1 - X ^ 2) * (hankelModeSeries 2 a X * t ^ a)) =
        fun a : ℕ => (X * t) ^ a := by
      ext a
      rw [← mul_assoc, hankelModeSeries_two a hX, mul_pow]
    rw [hrew]
    refine tsum_geometric_of_norm_lt_one ?_
    rw [norm_mul]
    calc ‖X‖ * ‖t‖ ≤ 1 * ‖t‖ := mul_le_mul_of_nonneg_right hX.le (norm_nonneg t)
      _ < 1 := by linarith
  have hne : 1 - X ^ 2 ≠ 0 := one_sub_pow_ne_zero (by omega) hX
  rw [mul_inv, ← h1, inv_mul_cancel_left₀ hne]

/-- Telescoping identity for convergent power series `F(t) = ∑' a, r_a t^a`. -/
private lemma tsum_shift_mul (r : ℕ → ℂ) (t : ℂ) (m : ℕ) :
    t ^ m * (∑' a : ℕ, r a * t ^ a) =
      (∑' a : ℕ, r a * t ^ (a + m)) := by
  rw [← tsum_mul_left]
  congr 1; ext a; rw [pow_add]; ring

theorem hankelModeSeries_three_zero {X : ℂ} (hX : ‖X‖ < 1) :
    (1 - X ^ 4) * hankelModeSeries 3 0 X = 1 := by
  have h := hankelModeSeries_of_exps_eq (k := 3) (a := 0) (by omega)
    (oneSubPowList 4) [1] [2, 2, 6] (by decide) rfl rfl hX
  simpa [evalList_oneSubPowList, evalList] using h

theorem localCentralFactor_three {X t : ℂ} (hX : ‖X‖ < 1) (ht : ‖t‖ < 1) :
    localCentralFactor 3 X t =
      (1 + X ^ 4 * t ^ 3) / ((1 - X ^ 4) * (1 - X ^ 2 * t) * (1 - X ^ 2 * t ^ 3)) := by
  have h0 : (1 - X ^ 4) * hankelModeSeries 3 0 X = 1 := hankelModeSeries_three_zero hX
  have h1 : (1 - X ^ 4) * hankelModeSeries 3 1 X = X ^ 2 := by
    have h := hankelModeSeries_of_exps_eq (k := 3) (a := 1) (by omega)
      (oneSubPowList 4) [0, 0, 1] [2, 2, 6] (by decide) rfl rfl hX
    simp only [evalList_oneSubPowList, evalList] at h
    linear_combination h
  have h2 : (1 - X ^ 4) * hankelModeSeries 3 2 X = X ^ 4 := by
    have h := hankelModeSeries_of_exps_eq (k := 3) (a := 2) (by omega)
      (oneSubPowList 4) [0, 0, 0, 0, 1] [2, 2, 6] (by decide) rfl rfl hX
    simp only [evalList_oneSubPowList, evalList] at h
    linear_combination h
  have h3 : (1 - X ^ 4) * hankelModeSeries 3 3 X = X ^ 2 + X ^ 4 + X ^ 6 := by
    have h := hankelModeSeries_of_exps_eq (k := 3) (a := 3) (by omega)
      (oneSubPowList 4) [0, 0, 1, 0, 1, 0, 1] [2, 2, 6] (by decide) rfl rfl hX
    simp only [evalList_oneSubPowList, evalList] at h
    linear_combination h
  have hrec : ∀ a : ℕ,
      hankelModeSeries 3 (a + 4) X - X ^ 2 * hankelModeSeries 3 (a + 3) X -
        X ^ 2 * hankelModeSeries 3 (a + 1) X + X ^ 4 * hankelModeSeries 3 a X = 0 := by
    intro a
    let c : Fin 5 → ℂ → ℂ := fun r Y =>
      match r.val with
      | 0 => Y ^ 4
      | 1 => -Y ^ 2
      | 2 => 0
      | 3 => -Y ^ 2
      | _ => 1
    have hrel := hankelModeSeries_linear_rel (k := 3) (L := 4) (by omega) c
      (fun r => by
        fin_cases r <;> dsimp [c]
        · exact (continuous_id.pow 4).continuousAt
        · exact (continuous_id.pow 2).neg.continuousAt
        · exact continuousAt_const
        · exact (continuous_id.pow 2).neg.continuousAt
        · exact continuousAt_const)
      (fun Y i₀ hi₀ ζ hζ => by
        simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, c]
        have hor : i₀.val = 0 ∨ i₀.val = 1 := by omega
        rcases hor with hi | hi
        · rw [hi] at hζ; simp only [Nat.mul_zero, Nat.sub_zero] at hζ
          have hu : ζ ^ 6 = Y ^ 2 := by
            calc ζ ^ 6 = (ζ ^ 3) ^ 2 := by ring
              _ = Y ^ 2 := by rw [hζ]
          linear_combination (ζ ^ 2 - Y ^ 2) * hu
        · rw [hi] at hζ; norm_num at hζ
          subst hζ; ring)
      a hX
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, c,
      add_zero, zero_mul] at hrel
    linear_combination hrel
  have hs := summable_localCentralFactor 3 hX ht
  set r : ℕ → ℂ := fun a => hankelModeSeries 3 a X
  have hsp4 := hs.sum_add_tsum_nat_add 4
  have hsp3 := hs.sum_add_tsum_nat_add 3
  have hsp1 := hs.sum_add_tsum_nat_add 1
  have ht1 : X ^ 2 * t * localCentralFactor 3 X t =
      X ^ 2 * (∑ a ∈ Finset.range 3, r a * t ^ (a + 1)) +
        X ^ 2 * ∑' a : ℕ, r (a + 3) * t ^ (a + 4) := by
    unfold localCentralFactor
    rw [← hsp3, mul_add, Finset.mul_sum, ← tsum_mul_left]
    congr 1
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by rw [pow_succ]; ring
    · rw [← tsum_mul_left]; congr 1; ext a; rw [pow_succ]; ring
  have ht3 : X ^ 2 * t ^ 3 * localCentralFactor 3 X t =
      X ^ 2 * (∑ a ∈ Finset.range 1, r a * t ^ (a + 3)) +
        X ^ 2 * ∑' a : ℕ, r (a + 1) * t ^ (a + 4) := by
    unfold localCentralFactor
    rw [← hsp1, mul_add, Finset.mul_sum, ← tsum_mul_left]
    congr 1
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by rw [pow_add]; ring
    · rw [← tsum_mul_left]; congr 1; ext a; rw [pow_add]; ring
  have ht4 : X ^ 4 * t ^ 4 * localCentralFactor 3 X t =
      X ^ 4 * ∑' a : ℕ, r a * t ^ (a + 4) := by
    unfold localCentralFactor
    rw [mul_assoc (X ^ 4), tsum_shift_mul r t 4]
  have hC : localCentralFactor 3 X t =
      (∑ a ∈ Finset.range 4, r a * t ^ a) + ∑' a : ℕ, r (a + 4) * t ^ (a + 4) := by
    unfold localCentralFactor; exact hsp4.symm
  have htail_zero :
      (∑' a : ℕ, r (a + 4) * t ^ (a + 4)) -
        X ^ 2 * (∑' a : ℕ, r (a + 3) * t ^ (a + 4)) -
        X ^ 2 * (∑' a : ℕ, r (a + 1) * t ^ (a + 4)) +
        X ^ 4 * (∑' a : ℕ, r a * t ^ (a + 4)) = 0 := by
    have hs4 : Summable (fun a : ℕ => r (a + 4) * t ^ (a + 4)) :=
      (summable_nat_add_iff 4).mpr hs
    have hs3 : Summable (fun a : ℕ => X ^ 2 * (r (a + 3) * t ^ (a + 4))) := by
      have h' : Summable (fun a : ℕ => (X ^ 2 * t) * (r (a + 3) * t ^ (a + 3))) :=
        ((summable_nat_add_iff 3).mpr hs).mul_left (X ^ 2 * t)
      exact h'.congr fun a => by rw [pow_succ]; ring
    have hs1 : Summable (fun a : ℕ => X ^ 2 * (r (a + 1) * t ^ (a + 4))) := by
      have h' : Summable (fun a : ℕ => (X ^ 2 * t ^ 3) * (r (a + 1) * t ^ (a + 1))) :=
        ((summable_nat_add_iff 1).mpr hs).mul_left (X ^ 2 * t ^ 3)
      exact h'.congr fun a => by rw [pow_add]; ring
    have hs0 : Summable (fun a : ℕ => X ^ 4 * (r a * t ^ (a + 4))) := by
      have h' : Summable (fun a : ℕ => (X ^ 4 * t ^ 4) * (r a * t ^ a)) :=
        hs.mul_left (X ^ 4 * t ^ 4)
      exact h'.congr fun a => by rw [pow_add]; ring
    rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left,
      ← hs4.tsum_sub hs3, ← (hs4.sub hs3).tsum_sub hs1, ← ((hs4.sub hs3).sub hs1).tsum_add hs0]
    convert tsum_zero with a
    have hr := hrec a
    dsimp [r]
    linear_combination t ^ (a + 4) * hr
  have htel : (1 - X ^ 4) * ((1 - X ^ 2 * t) * (1 - X ^ 2 * t ^ 3) * localCentralFactor 3 X t) =
      1 + X ^ 4 * t ^ 3 := by
    have hlin : (1 - X ^ 2 * t) * (1 - X ^ 2 * t ^ 3) * localCentralFactor 3 X t =
        localCentralFactor 3 X t - X ^ 2 * t * localCentralFactor 3 X t -
          X ^ 2 * t ^ 3 * localCentralFactor 3 X t +
          X ^ 4 * t ^ 4 * localCentralFactor 3 X t := by ring
    rw [hlin]
    have hcomb : localCentralFactor 3 X t - X ^ 2 * t * localCentralFactor 3 X t -
          X ^ 2 * t ^ 3 * localCentralFactor 3 X t +
          X ^ 4 * t ^ 4 * localCentralFactor 3 X t =
        (∑ a ∈ Finset.range 4, r a * t ^ a) -
          X ^ 2 * (∑ a ∈ Finset.range 3, r a * t ^ (a + 1)) -
          X ^ 2 * (∑ a ∈ Finset.range 1, r a * t ^ (a + 3)) := by
      linear_combination hC - ht1 - ht3 + ht4 + htail_zero
    rw [hcomb]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one, pow_one]
    dsimp [r]
    linear_combination h0 + t * h1 - X ^ 2 * t * h0 + t ^ 2 * h2 - X ^ 2 * t ^ 2 * h1 +
      t ^ 3 * h3 - X ^ 2 * t ^ 3 * h2 - X ^ 2 * t ^ 3 * h0
  have hden_ne : (1 - X ^ 4) * (1 - X ^ 2 * t) * (1 - X ^ 2 * t ^ 3) ≠ 0 := by
    have hX4 : 1 - X ^ 4 ≠ 0 := one_sub_pow_ne_zero (by omega) hX
    have hXt1 : 1 - X ^ 2 * t ≠ 0 := by
      intro h; have h' : X ^ 2 * t = 1 := by linear_combination -h
      have hn : ‖X ^ 2 * t‖ = 1 := by rw [h', norm_one]
      rw [norm_mul, norm_pow] at hn
      have : ‖X‖ ^ 2 * ‖t‖ < 1 :=
        (mul_le_mul_of_nonneg_right (pow_lt_one₀ (norm_nonneg X) hX (by omega)).le
          (norm_nonneg t)).trans_lt (by linarith)
      linarith
    have hXt3 : 1 - X ^ 2 * t ^ 3 ≠ 0 := by
      intro h; have h' : X ^ 2 * t ^ 3 = 1 := by linear_combination -h
      have hn : ‖X ^ 2 * t ^ 3‖ = 1 := by rw [h', norm_one]
      rw [norm_mul, norm_pow, norm_pow] at hn
      have ht3_lt : ‖t‖ ^ 3 < 1 := pow_lt_one₀ (norm_nonneg t) ht (by omega)
      have : ‖X‖ ^ 2 * ‖t‖ ^ 3 < 1 :=
        (mul_le_mul_of_nonneg_right (pow_lt_one₀ (norm_nonneg X) hX (by omega)).le
          (by positivity)).trans_lt (by linarith)
      linarith
    exact mul_ne_zero (mul_ne_zero hX4 hXt1) hXt3
  rw [eq_div_iff hden_ne]
  linear_combination htel

theorem hankelModeSeries_four_zero {X : ℂ} (hX : ‖X‖ < 1) :
    (1 - X ^ 2) * (1 - X ^ 3) * hankelModeSeries 4 0 X = 1 := by
  let D4 : List ℤ := mulOneSubPowList [2, 3] [1]
  have h := hankelModeSeries_of_exps_eq (k := 4) (a := 0) (by omega)
    D4 [1] [1, 1, 2, 4] (by decide) rfl rfl hX
  simpa [D4, evalList_mulOneSubPowList, evalList] using h

theorem localCentralFactor_four {X t : ℂ} (hX : ‖X‖ < 1) (ht : ‖t‖ < 1) :
    localCentralFactor 4 X t =
      (1 - X * t + X ^ 2 * t ^ 2) /
        ((1 - X ^ 2) * (1 - X ^ 3) * (1 - X * t) * (1 - X * t ^ 2)) := by
  let D4 : List ℤ := mulOneSubPowList [2, 3] [1]
  have h0 : (1 - X ^ 2) * (1 - X ^ 3) * hankelModeSeries 4 0 X = 1 :=
    hankelModeSeries_four_zero hX
  have h1 : (1 - X ^ 2) * (1 - X ^ 3) * hankelModeSeries 4 1 X = 0 := by
    have h := hankelModeSeries_of_exps_eq (k := 4) (a := 1) (by omega)
      D4 [] [1, 1, 2, 4] (by decide) rfl rfl hX
    simpa [D4, evalList_mulOneSubPowList, evalList] using h
  have h2 : (1 - X ^ 2) * (1 - X ^ 3) * hankelModeSeries 4 2 X = X + X ^ 2 := by
    have h := hankelModeSeries_of_exps_eq (k := 4) (a := 2) (by omega)
      D4 [0, 1, 1] [1, 1, 2, 4] (by decide) rfl rfl hX
    simp only [D4, evalList_mulOneSubPowList, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, evalList] at h
    linear_combination h
  have hrec : ∀ a : ℕ,
      hankelModeSeries 4 (a + 3) X - X * hankelModeSeries 4 (a + 2) X -
        X * hankelModeSeries 4 (a + 1) X + X ^ 2 * hankelModeSeries 4 a X = 0 := by
    intro a
    let c : Fin 4 → ℂ → ℂ := fun r Y =>
      match r.val with
      | 0 => Y ^ 2
      | 1 => -Y
      | 2 => -Y
      | _ => 1
    have hrel := hankelModeSeries_linear_rel (k := 4) (L := 3) (by omega) c
      (fun r => by
        fin_cases r <;> dsimp [c]
        · exact (continuous_id.pow 2).continuousAt
        · exact continuous_id.neg.continuousAt
        · exact continuous_id.neg.continuousAt
        · exact continuousAt_const)
      (fun Y i₀ hi₀ ζ hζ => by
        simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, c]
        have hor : i₀.val = 0 ∨ i₀.val = 1 := by omega
        rcases hor with hi | hi
        · rw [hi] at hζ; simp only [Nat.mul_zero, Nat.sub_zero] at hζ
          linear_combination (ζ ^ 2 - Y) * hζ
        · rw [hi] at hζ; norm_num at hζ
          subst hζ; ring)
      a hX
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, c,
      add_zero] at hrel
    linear_combination hrel
  have hs := summable_localCentralFactor 4 hX ht
  set r : ℕ → ℂ := fun a => hankelModeSeries 4 a X
  have hsp3 := hs.sum_add_tsum_nat_add 3
  have hsp2 := hs.sum_add_tsum_nat_add 2
  have hsp1 := hs.sum_add_tsum_nat_add 1
  have ht1 : X * t * localCentralFactor 4 X t =
      X * (∑ a ∈ Finset.range 2, r a * t ^ (a + 1)) +
        X * ∑' a : ℕ, r (a + 2) * t ^ (a + 3) := by
    unfold localCentralFactor
    rw [← hsp2, mul_add, Finset.mul_sum, ← tsum_mul_left]
    congr 1
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by rw [pow_succ]; ring
    · rw [← tsum_mul_left]; congr 1; ext a; rw [pow_succ]; ring
  have ht2 : X * t ^ 2 * localCentralFactor 4 X t =
      X * (∑ a ∈ Finset.range 1, r a * t ^ (a + 2)) +
        X * ∑' a : ℕ, r (a + 1) * t ^ (a + 3) := by
    unfold localCentralFactor
    rw [← hsp1, mul_add, Finset.mul_sum, ← tsum_mul_left]
    congr 1
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by rw [pow_add]; ring
    · rw [← tsum_mul_left]; congr 1; ext a; rw [pow_add]; ring
  have ht3 : X ^ 2 * t ^ 3 * localCentralFactor 4 X t =
      X ^ 2 * ∑' a : ℕ, r a * t ^ (a + 3) := by
    unfold localCentralFactor
    rw [mul_assoc (X ^ 2), tsum_shift_mul r t 3]
  have hC : localCentralFactor 4 X t =
      (∑ a ∈ Finset.range 3, r a * t ^ a) + ∑' a : ℕ, r (a + 3) * t ^ (a + 3) := by
    unfold localCentralFactor; exact hsp3.symm
  have htail_zero :
      (∑' a : ℕ, r (a + 3) * t ^ (a + 3)) -
        X * (∑' a : ℕ, r (a + 2) * t ^ (a + 3)) -
        X * (∑' a : ℕ, r (a + 1) * t ^ (a + 3)) +
        X ^ 2 * (∑' a : ℕ, r a * t ^ (a + 3)) = 0 := by
    have hs3' : Summable (fun a : ℕ => r (a + 3) * t ^ (a + 3)) :=
      (summable_nat_add_iff 3).mpr hs
    have hs2' : Summable (fun a : ℕ => X * (r (a + 2) * t ^ (a + 3))) := by
      have h' : Summable (fun a : ℕ => (X * t) * (r (a + 2) * t ^ (a + 2))) :=
        ((summable_nat_add_iff 2).mpr hs).mul_left (X * t)
      exact h'.congr fun a => by rw [pow_succ]; ring
    have hs1' : Summable (fun a : ℕ => X * (r (a + 1) * t ^ (a + 3))) := by
      have h' : Summable (fun a : ℕ => (X * t ^ 2) * (r (a + 1) * t ^ (a + 1))) :=
        ((summable_nat_add_iff 1).mpr hs).mul_left (X * t ^ 2)
      exact h'.congr fun a => by rw [pow_add]; ring
    have hs0' : Summable (fun a : ℕ => X ^ 2 * (r a * t ^ (a + 3))) := by
      have h' : Summable (fun a : ℕ => (X ^ 2 * t ^ 3) * (r a * t ^ a)) :=
        hs.mul_left (X ^ 2 * t ^ 3)
      exact h'.congr fun a => by rw [pow_add]; ring
    rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left,
      ← hs3'.tsum_sub hs2', ← (hs3'.sub hs2').tsum_sub hs1',
      ← ((hs3'.sub hs2').sub hs1').tsum_add hs0']
    convert tsum_zero with a
    have hr := hrec a
    dsimp [r]
    linear_combination t ^ (a + 3) * hr
  have htel : (1 - X ^ 2) * (1 - X ^ 3) *
      ((1 - X * t) * (1 - X * t ^ 2) * localCentralFactor 4 X t) =
      1 - X * t + X ^ 2 * t ^ 2 := by
    have hlin : (1 - X * t) * (1 - X * t ^ 2) * localCentralFactor 4 X t =
        localCentralFactor 4 X t - X * t * localCentralFactor 4 X t -
          X * t ^ 2 * localCentralFactor 4 X t +
          X ^ 2 * t ^ 3 * localCentralFactor 4 X t := by ring
    rw [hlin]
    have hcomb : localCentralFactor 4 X t - X * t * localCentralFactor 4 X t -
          X * t ^ 2 * localCentralFactor 4 X t +
          X ^ 2 * t ^ 3 * localCentralFactor 4 X t =
        (∑ a ∈ Finset.range 3, r a * t ^ a) -
          X * (∑ a ∈ Finset.range 2, r a * t ^ (a + 1)) -
          X * (∑ a ∈ Finset.range 1, r a * t ^ (a + 2)) := by
      linear_combination hC - ht1 - ht2 + ht3 + htail_zero
    rw [hcomb]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one, pow_one]
    dsimp [r]
    linear_combination h0 + t * h1 - X * t * h0 + t ^ 2 * h2 - X * t ^ 2 * h1 - X * t ^ 2 * h0
  have hden_ne : (1 - X ^ 2) * (1 - X ^ 3) * (1 - X * t) * (1 - X * t ^ 2) ≠ 0 := by
    have hX2 : 1 - X ^ 2 ≠ 0 := one_sub_pow_ne_zero (by omega) hX
    have hX3 : 1 - X ^ 3 ≠ 0 := one_sub_pow_ne_zero (by omega) hX
    have hXt1 : 1 - X * t ≠ 0 := by
      intro h; have h' : X * t = 1 := by linear_combination -h
      have hn : ‖X * t‖ = 1 := by rw [h', norm_one]
      rw [norm_mul] at hn
      have : ‖X‖ * ‖t‖ < 1 :=
        (mul_le_mul_of_nonneg_right hX.le (norm_nonneg t)).trans_lt (by linarith)
      linarith
    have hXt2 : 1 - X * t ^ 2 ≠ 0 := by
      intro h; have h' : X * t ^ 2 = 1 := by linear_combination -h
      have hn : ‖X * t ^ 2‖ = 1 := by rw [h', norm_one]
      rw [norm_mul, norm_pow] at hn
      have ht2_lt : ‖t‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg t) ht (by omega)
      have : ‖X‖ * ‖t‖ ^ 2 < 1 :=
        (mul_le_mul_of_nonneg_right hX.le (by positivity)).trans_lt (by linarith)
      linarith
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hX2 hX3) hXt1) hXt2
  rw [eq_div_iff hden_ne]
  linear_combination htel

/-! ### Threshold degrees `k = 5, 6`, Sylvester/Shioda `a = 0` series, and uniform disk bounds -/

/-- Reduced denominator `D₅(Z) = (1 - Z²)(1 - Z³)(1 - Z⁴)` in `Z = X²`. -/
def D5List : List ℤ :=
  mulOneSubPowList [2, 3, 4] [1]

/-- Reduced denominator `D₆(Z) = (1 + Z)(1 - Z²)(1 - Z³)(1 - Z⁴)(1 - Z⁵)` in `Z = X`. -/
def D6List : List ℤ :=
  mulOneSubPowList [2, 3, 4, 5] [1, 1]

/-- Reduced denominator `D₈(X) = ∏_{s=2}^7 (1 - X^s)`. -/
def D8List : List ℤ :=
  mulOneSubPowList [2, 3, 4, 5, 6, 7] [1]

/-- Shioda's octavic numerator `P₈(X) = 1 + X⁸ + X⁹ + X¹⁰ + X¹⁸`. -/
def P8List : List ℤ :=
  [1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1]

/-- Reduced mode numerator polynomials `P_{5, a}(Z)` in `Z = X²` for all `a : ℕ`. -/
def P5List : ℕ → List ℤ
  | 0 => [1, 0, 0, -1, 0, 0, 1]
  | 1 => [0, 1, 0, 1, 0, 1]
  | 2 => [0, 0, 2, 1, 2]
  | 3 => [0, 1, 1, 3, 1, 1]
  | 4 => [0, 0, 2, 2, 4, 2, 1, -1, -1]
  | 5 => [0, 1, 1, 3, 3, 4, 1, 0, -1, -1]
  | 6 => [0, 0, 2, 3, 5, 3, 3, 0, -1, -1, -1]
  | 7 => [0, 0, 1, 4, 4, 6, 3, 2, -1, -2, -1, -1]
  | 8 => [0, 0, 1, 2, 6, 6, 6, 2, 0, -2, -2, -1, -1]
  | a + 9 =>
    subList
      (addList (shiftList 1 (P5List (a + 8)))
        (addList (shiftList 1 (P5List (a + 6)))
          (addList (shiftList 1 (P5List (a + 4))) (shiftList 3 (P5List a)))))
      (addList (shiftList 2 (P5List (a + 5)))
        (addList (shiftList 2 (P5List (a + 3))) (shiftList 2 (P5List (a + 1)))))

/-- Reduced mode numerator polynomials `P_{6, a}(Z)` in `Z = X` for all `a : ℕ`. -/
def P6List : ℕ → List ℤ
  | 0 => [1, 1, 0, -1, -1, -1, 0, 1, 1]
  | 1 => [0, 0, 0, 1, 1, 1]
  | 2 => [0, 0, 1, 1, 1, 1, 1]
  | 3 => [0, 1, 1, 1, 1, 1, 1, 1]
  | 4 => [0, 0, 1, 2, 3, 2, 1]
  | 5 => [0, 0, 0, 1, 2, 4, 4, 3, 1, -1, -2, -1]
  | a + 6 =>
    subList
      (addList (shiftList 1 (P6List (a + 5)))
        (addList (shiftList 1 (P6List (a + 4)))
          (addList (shiftList 1 (P6List (a + 3))) (shiftList 3 (P6List a)))))
      (addList (shiftList 2 (P6List (a + 3)))
        (addList (shiftList 2 (P6List (a + 2))) (shiftList 2 (P6List (a + 1)))))

lemma evalList_P6List_six (Z : ℂ) :
    evalList (P6List 6) Z =
      evalList [0, 0, 1, 2, 3, 3, 3, 2, 1, 0, 0, -1, -1] Z := by
  have h : trimList (P6List 6) = [0, 0, 1, 2, 3, 3, 3, 2, 1, 0, 0, -1, -1] := rfl
  rw [← evalList_trimList (P6List 6), h]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
theorem hankelModeSeries_eight_shioda {X : ℂ} (hX : ‖X‖ < 1) :
    evalList D8List X * hankelModeSeries 8 0 X = evalList P8List X :=
  hankelModeSeries_of_exps_eq (k := 8) (a := 0) (by omega)
    D8List P8List [1, 1, 2, 3, 4, 8] (by decide) rfl rfl hX

private lemma evalList_D5List_base {a : ℕ} (P : List ℤ)
    (hEP : trimList (mulOneSubPowList [2, 2, 4, 10] (expandSqList P)) = trimList (modeNumList 5 a))
    {X : ℂ} (hX : ‖X‖ < 1) :
    evalList D5List (X ^ 2) * hankelModeSeries 5 a X = evalList P (X ^ 2) := by
  simpa [evalList_expandSqList] using hankelModeSeries_of_exps_eq (k := 5) (a := a)
    (by omega) (expandSqList D5List) (expandSqList P) [2, 2, 4, 10] (by decide) rfl hEP hX

set_option maxRecDepth 2048 in
private lemma evalList_D5List_init_0 {X : ℂ} (hX : ‖X‖ < 1) :
    evalList D5List (X ^ 2) * hankelModeSeries 5 0 X = evalList (P5List 0) (X ^ 2) :=
  evalList_D5List_base (P5List 0) rfl hX

set_option maxRecDepth 2048 in
private lemma evalList_D5List_init_1 {X : ℂ} (hX : ‖X‖ < 1) :
    evalList D5List (X ^ 2) * hankelModeSeries 5 1 X = evalList (P5List 1) (X ^ 2) :=
  evalList_D5List_base (P5List 1) rfl hX

set_option maxRecDepth 2048 in
private lemma evalList_D5List_init_2 {X : ℂ} (hX : ‖X‖ < 1) :
    evalList D5List (X ^ 2) * hankelModeSeries 5 2 X = evalList (P5List 2) (X ^ 2) :=
  evalList_D5List_base (P5List 2) rfl hX

set_option maxRecDepth 2048 in
private lemma evalList_D5List_init_3 {X : ℂ} (hX : ‖X‖ < 1) :
    evalList D5List (X ^ 2) * hankelModeSeries 5 3 X = evalList (P5List 3) (X ^ 2) :=
  evalList_D5List_base (P5List 3) rfl hX

set_option maxRecDepth 2048 in
private lemma evalList_D5List_init_4 {X : ℂ} (hX : ‖X‖ < 1) :
    evalList D5List (X ^ 2) * hankelModeSeries 5 4 X = evalList (P5List 4) (X ^ 2) :=
  evalList_D5List_base (P5List 4) rfl hX

set_option maxRecDepth 2048 in
private lemma evalList_D5List_init_5 {X : ℂ} (hX : ‖X‖ < 1) :
    evalList D5List (X ^ 2) * hankelModeSeries 5 5 X = evalList (P5List 5) (X ^ 2) :=
  evalList_D5List_base (P5List 5) rfl hX

set_option maxRecDepth 2048 in
private lemma evalList_D5List_init_6 {X : ℂ} (hX : ‖X‖ < 1) :
    evalList D5List (X ^ 2) * hankelModeSeries 5 6 X = evalList (P5List 6) (X ^ 2) :=
  evalList_D5List_base (P5List 6) rfl hX

set_option maxRecDepth 2048 in
private lemma evalList_D5List_init_7 {X : ℂ} (hX : ‖X‖ < 1) :
    evalList D5List (X ^ 2) * hankelModeSeries 5 7 X = evalList (P5List 7) (X ^ 2) :=
  evalList_D5List_base (P5List 7) rfl hX

set_option maxRecDepth 2048 in
private lemma evalList_D5List_init_8 {X : ℂ} (hX : ‖X‖ < 1) :
    evalList D5List (X ^ 2) * hankelModeSeries 5 8 X = evalList (P5List 8) (X ^ 2) :=
  evalList_D5List_base (P5List 8) rfl hX

/-- Exact reduced polynomial clearing `D₅(X²) * R_{5, a}(X) = P_{5, a}(X²)` for all `a : ℕ` on `‖X‖ < 1`. -/
theorem evalList_D5List_mul_hankelModeSeries (a : ℕ) {X : ℂ} (hX : ‖X‖ < 1) :
    evalList D5List (X ^ 2) * hankelModeSeries 5 a X = evalList (P5List a) (X ^ 2) := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    match a with
    | 0 => exact evalList_D5List_init_0 hX
    | 1 => exact evalList_D5List_init_1 hX
    | 2 => exact evalList_D5List_init_2 hX
    | 3 => exact evalList_D5List_init_3 hX
    | 4 => exact evalList_D5List_init_4 hX
    | 5 => exact evalList_D5List_init_5 hX
    | 6 => exact evalList_D5List_init_6 hX
    | 7 => exact evalList_D5List_init_7 hX
    | 8 => exact evalList_D5List_init_8 hX
    | b + 9 =>
      let c : Fin 10 → ℂ → ℂ := fun r Y =>
        let Z := Y ^ 2
        match r.val with
        | 0 => -Z ^ 3
        | 1 => Z ^ 2
        | 2 => 0
        | 3 => Z ^ 2
        | 4 => -Z
        | 5 => Z ^ 2
        | 6 => -Z
        | 7 => 0
        | 8 => -Z
        | _ => 1
      have hcont_c : ∀ r : Fin 10, ContinuousAt (c r) 0 := by
        intro r
        fin_cases r <;> dsimp [c]
        · exact ((continuous_id.pow 2).pow 3).neg.continuousAt
        · exact ((continuous_id.pow 2).pow 2).continuousAt
        · exact continuousAt_const
        · exact ((continuous_id.pow 2).pow 2).continuousAt
        · exact (continuous_id.pow 2).neg.continuousAt
        · exact ((continuous_id.pow 2).pow 2).continuousAt
        · exact (continuous_id.pow 2).neg.continuousAt
        · exact continuousAt_const
        · exact (continuous_id.pow 2).neg.continuousAt
        · exact continuousAt_const
      have hrel := hankelModeSeries_linear_rel (k := 5) (L := 9) (by omega) c hcont_c
        (fun Y i₀ hi₀ ζ hζ => by
          simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, c]
          have hor : i₀.val = 0 ∨ i₀.val = 1 ∨ i₀.val = 2 := by omega
          rcases hor with hi | hi | hi
          · rw [hi] at hζ; simp only [Nat.mul_zero, Nat.sub_zero] at hζ
            have hu : (ζ ^ 2) ^ 5 = Y ^ 2 := by rw [← pow_mul, mul_comm 2 5, pow_mul, hζ]
            linear_combination (ζ ^ 2 - Y ^ 2) * ((ζ ^ 2) ^ 3 - Y ^ 2) * hu
          · rw [hi] at hζ; norm_num at hζ
            have hu : (ζ ^ 2) ^ 3 = Y ^ 2 := by rw [← pow_mul, mul_comm 2 3, pow_mul, hζ]
            linear_combination (ζ ^ 2 - Y ^ 2) * ((ζ ^ 2) ^ 5 - Y ^ 2) * hu
          · rw [hi] at hζ; norm_num at hζ
            subst hζ; ring)
        b hX
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, c,
        add_zero, zero_mul] at hrel
      have ih0 := ih b (by omega)
      have ih1 := ih (b + 1) (by omega)
      have ih3 := ih (b + 3) (by omega)
      have ih4 := ih (b + 4) (by omega)
      have ih5 := ih (b + 5) (by omega)
      have ih6 := ih (b + 6) (by omega)
      have ih8 := ih (b + 8) (by omega)
      simp only [P5List, evalList_subList, evalList_addList, evalList_shiftList]
      linear_combination evalList D5List (X ^ 2) * hrel +
        (X ^ 2) ^ 1 * ih8 + (X ^ 2) ^ 1 * ih6 - (X ^ 2) ^ 2 * ih5 +
        (X ^ 2) ^ 1 * ih4 - (X ^ 2) ^ 2 * ih3 - (X ^ 2) ^ 2 * ih1 + (X ^ 2) ^ 3 * ih0

/-- Exact reduced polynomial clearing `D₆(X) * R_{6, a}(X) = P_{6, a}(X)` for all `a : ℕ` on `‖X‖ < 1`. -/
theorem evalList_D6List_mul_hankelModeSeries (a : ℕ) {X : ℂ} (hX : ‖X‖ < 1) :
    evalList D6List X * hankelModeSeries 6 a X = evalList (P6List a) X := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    match a with
    | 0 => exact hankelModeSeries_of_exps_eq (k := 6) (a := 0) (by omega) D6List (P6List 0) [1, 1, 1, 3, 6] (by decide) rfl rfl hX
    | 1 => exact hankelModeSeries_of_exps_eq (k := 6) (a := 1) (by omega) D6List (P6List 1) [1, 1, 1, 3, 6] (by decide) rfl rfl hX
    | 2 => exact hankelModeSeries_of_exps_eq (k := 6) (a := 2) (by omega) D6List (P6List 2) [1, 1, 1, 3, 6] (by decide) rfl rfl hX
    | 3 => exact hankelModeSeries_of_exps_eq (k := 6) (a := 3) (by omega) D6List (P6List 3) [1, 1, 1, 3, 6] (by decide) rfl rfl hX
    | 4 => exact hankelModeSeries_of_exps_eq (k := 6) (a := 4) (by omega) D6List (P6List 4) [1, 1, 1, 3, 6] (by decide) rfl rfl hX
    | 5 => exact hankelModeSeries_of_exps_eq (k := 6) (a := 5) (by omega) D6List (P6List 5) [1, 1, 1, 3, 6] (by decide) rfl rfl hX
    | b + 6 =>
      let c : Fin 7 → ℂ → ℂ := fun r Y =>
        match r.val with
        | 0 => -Y ^ 3
        | 1 => Y ^ 2
        | 2 => Y ^ 2
        | 3 => Y ^ 2 - Y
        | 4 => -Y
        | 5 => -Y
        | _ => 1
      have hcont_c : ∀ r : Fin 7, ContinuousAt (c r) 0 := by
        intro r
        fin_cases r <;> dsimp [c]
        · exact (continuous_id.pow 3).neg.continuousAt
        · exact (continuous_id.pow 2).continuousAt
        · exact (continuous_id.pow 2).continuousAt
        · exact ((continuous_id.pow 2).sub continuous_id).continuousAt
        · exact continuous_id.neg.continuousAt
        · exact continuous_id.neg.continuousAt
        · exact continuousAt_const
      have hrel := hankelModeSeries_linear_rel (k := 6) (L := 6) (by omega) c hcont_c
        (fun Y i₀ hi₀ ζ hζ => by
          simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, c]
          have hor : i₀.val = 0 ∨ i₀.val = 1 ∨ i₀.val = 2 := by omega
          rcases hor with hi | hi | hi
          · rw [hi] at hζ; simp only [Nat.mul_zero, Nat.sub_zero] at hζ
            have hu : (ζ ^ 2) ^ 3 = Y := by rw [← pow_mul, hζ]
            linear_combination (ζ ^ 2 - Y) * ((ζ ^ 2) ^ 2 - Y) * hu
          · rw [hi] at hζ; norm_num at hζ
            have hu : (ζ ^ 2) ^ 2 = Y := by rw [← pow_mul, hζ]
            linear_combination (ζ ^ 2 - Y) * ((ζ ^ 2) ^ 3 - Y) * hu
          · rw [hi] at hζ; norm_num at hζ
            linear_combination ((ζ ^ 2) ^ 2 - Y) * ((ζ ^ 2) ^ 3 - Y) * hζ)
        b hX
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, c,
        add_zero] at hrel
      have ih0 := ih b (by omega)
      have ih1 := ih (b + 1) (by omega)
      have ih2 := ih (b + 2) (by omega)
      have ih3 := ih (b + 3) (by omega)
      have ih4 := ih (b + 4) (by omega)
      have ih5 := ih (b + 5) (by omega)
      simp only [P6List, evalList_subList, evalList_addList, evalList_shiftList]
      linear_combination evalList D6List X * hrel +
        X ^ 1 * ih5 + X ^ 1 * ih4 + (X ^ 1 - X ^ 2) * ih3 -
        X ^ 2 * ih2 - X ^ 2 * ih1 + X ^ 3 * ih0

theorem hankelModeSeries_five_sylvester {X : ℂ} (hX : ‖X‖ < 1) :
    (1 - X ^ 4) * (1 - X ^ 8) * (1 - X ^ 12) * hankelModeSeries 5 0 X = 1 + X ^ 18 := by
  have h := evalList_D5List_mul_hankelModeSeries 0 hX
  simp only [D5List, P5List, evalList_mulOneSubPowList, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, evalList] at h
  norm_num at h
  linear_combination (1 + X ^ 6) * h

theorem hankelModeSeries_six_sylvester {X : ℂ} (hX : ‖X‖ < 1) :
    (1 - X ^ 2) * (1 - X ^ 4) * (1 - X ^ 6) * (1 - X ^ 10) * hankelModeSeries 6 0 X =
      1 + X ^ 15 := by
  have h := evalList_D6List_mul_hankelModeSeries 0 hX
  simp only [D6List, P6List, evalList_mulOneSubPowList, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, evalList] at h
  norm_num at h
  linear_combination (1 - X + X ^ 2) * (1 + X ^ 5) * h

private lemma exists_norm_evalList_modeNumList_le {k : ℕ} (_hk : 1 ≤ k) {R : ℝ} (hR : 1 ≤ R) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ (a : ℕ) {X : ℂ}, ‖X‖ ≤ R →
      ‖evalList (modeNumList k a) X‖ ≤ M * (R ^ 2) ^ a := by
  let idxs : List ℕ := (List.range k).filter fun i₀ => decide (2 * i₀ < k)
  let boundOf : ℕ → ℝ := fun i₀ =>
    ((baseBranchPoly k i₀).map fun c : ℤ => (c.natAbs : ℝ)).sum *
      R ^ (baseBranchPoly k i₀).length
  refine ⟨1 + (idxs.map boundOf).sum, ?_, fun a X hX => ?_⟩
  · have hsum_nn : 0 ≤ (idxs.map boundOf).sum := by
      refine List.sum_nonneg ?_
      intro y hy
      rw [List.mem_map] at hy
      obtain ⟨i₀, _, rfl⟩ := hy
      dsimp [boundOf]
      refine mul_nonneg (List.sum_nonneg ?_) (pow_nonneg (by linarith) _)
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨c, _, rfl⟩ := hx
      positivity
    linarith
  · unfold modeNumList
    have hfold : ∀ L : List ℕ, (∀ i₀ ∈ L, 2 * i₀ < k) →
        ‖evalList (L.foldr (fun i₀ acc =>
          addList (avgList (k - 2 * i₀) (shiftList (2 * a) (baseBranchPoly k i₀))) acc) []) X‖ ≤
        (L.map boundOf).sum * (R ^ 2) ^ a := by
      intro L
      induction L with
      | nil => intro _; simp [evalList]
      | cons i₀ L ih =>
        intro hL
        have hi₀ : 2 * i₀ < k := hL i₀ List.mem_cons_self
        have hm : 1 ≤ k - 2 * i₀ := by omega
        simp only [List.foldr_cons, evalList_addList, List.map_cons, List.sum_cons, add_mul]
        refine (norm_add_le _ _).trans
          (add_le_add ?_ (ih fun j hj => hL j (List.mem_cons_of_mem i₀ hj)))
        have hb := norm_evalList_avgList_shift_le hm (baseBranchPoly k i₀) (2 * a) hR hX
        have hdiv : (2 * a) / (k - 2 * i₀) ≤ 2 * a := Nat.div_le_self (2 * a) _
        have hpow : R ^ ((2 * a) / (k - 2 * i₀) + (baseBranchPoly k i₀).length) ≤
            R ^ (baseBranchPoly k i₀).length * (R ^ 2) ^ a := by
          calc R ^ ((2 * a) / (k - 2 * i₀) + (baseBranchPoly k i₀).length)
              ≤ R ^ (2 * a + (baseBranchPoly k i₀).length) :=
                pow_le_pow_right₀ hR (Nat.add_le_add_right hdiv _)
            _ = R ^ (baseBranchPoly k i₀).length * (R ^ 2) ^ a := by
                rw [pow_add, pow_mul]; ring
        refine hb.trans ?_
        dsimp [boundOf]
        calc ((baseBranchPoly k i₀).map fun c : ℤ => (c.natAbs : ℝ)).sum *
                R ^ ((2 * a) / (k - 2 * i₀) + (baseBranchPoly k i₀).length)
            ≤ ((baseBranchPoly k i₀).map fun c : ℤ => (c.natAbs : ℝ)).sum *
                (R ^ (baseBranchPoly k i₀).length * (R ^ 2) ^ a) := by
              refine mul_le_mul_of_nonneg_left hpow (List.sum_nonneg ?_)
              intro x hx; rw [List.mem_map] at hx; obtain ⟨c, _, rfl⟩ := hx; positivity
          _ = boundOf i₀ * (R ^ 2) ^ a := by dsimp [boundOf]; ring
    refine (hfold idxs ?_).trans ?_
    · intro i₀ hi₀
      simp only [idxs, List.mem_filter, decide_eq_true_eq] at hi₀
      exact hi₀.2
    · have : (0 : ℝ) ≤ (R ^ 2) ^ a := by positivity
      nlinarith

/-- Uniform geometric bound `‖P_{5, a}(Z)‖ ≤ C₅ * (3 / 2)^a` across all `a : ℕ` on `‖Z‖ ≤ 9 / 8`. -/
theorem exists_norm_evalList_P5List_le :
    ∃ C₅ : ℝ, 0 < C₅ ∧ ∀ (a : ℕ) {Z : ℂ}, ‖Z‖ ≤ 9 / 8 →
      ‖evalList (P5List a) Z‖ ≤ C₅ * (3 / 2 : ℝ) ^ a := by
  obtain ⟨M, hM1, hM⟩ := exists_norm_evalList_modeNumList_le (k := 5) (by omega)
    (R := 17 / 16) (by norm_num)
  refine ⟨32768 * M, by linarith, fun a Z hZ => ?_⟩
  let E5_Z : List ℤ := mulOneSubPowList [1, 1, 2, 5] [1]
  have hpoly_all : ∀ W : ℂ,
      evalList E5_Z (W ^ 2) * evalList (P5List a) (W ^ 2) = evalList (modeNumList 5 a) W := by
    have h_eq : ∀ W : ℂ, ‖W‖ < 1 →
        evalList (mulList (expandSqList E5_Z) (expandSqList (P5List a))) W =
          evalList (modeNumList 5 a) W := by
      intro W hW
      rw [evalList_mulList, evalList_expandSqList, evalList_expandSqList,
        ← evalList_D5List_mul_hankelModeSeries a hW, ← mul_assoc]
      have hED : trimList (mulOneSubPowList [2, 2, 4, 10] (expandSqList D5List)) =
          trimList (univDenomList 5) := rfl
      have hE_sq : evalList E5_Z (W ^ 2) =
          ([2, 2, 4, 10].map fun d : ℕ => (1 : ℂ) - W ^ d).prod := by
        simp only [E5_Z, evalList_mulOneSubPowList, List.map_cons, List.map_nil, List.prod_cons,
          List.prod_nil, evalList]
        ring
      have h1 : evalList E5_Z (W ^ 2) * evalList D5List (W ^ 2) =
          evalList (univDenomList 5) W := by
        rw [hE_sq, ← evalList_expandSqList D5List W, ← evalList_mulOneSubPowList,
          ← evalList_trimList (mulOneSubPowList _ _), hED, evalList_trimList]
      rw [h1]
      exact evalList_univDenomList_mul_hankelModeSeries (by omega) a hW
    intro W
    have hall := evalList_eq_of_eqOn_unitBall _ _ h_eq W
    simpa [evalList_mulList, evalList_expandSqList] using hall
  refine Complex.norm_le_of_forall_mem_frontier_norm_le
    (U := closedBall (0 : ℂ) (9 / 8)) isBounded_closedBall
    (differentiable_evalList (P5List a)).differentiableOn.diffContOnCl ?_
    (by simpa [mem_closedBall, dist_zero_right] using hZ)
  rw [frontier_closedBall (0 : ℂ) (by norm_num : (9 / 8 : ℝ) ≠ 0)]
  intro z hz
  have hz_norm : ‖z‖ = 9 / 8 := by simpa [mem_sphere, dist_zero_right] using hz
  have hz0 : z ≠ 0 := by intro h0; subst h0; norm_num at hz_norm
  let w : ℂ := rootOf 2 z ⟨0, by omega⟩
  have hw2 : w ^ 2 = z := rootOf_pow (by omega) hz0 ⟨0, by omega⟩
  have hw_le : ‖w‖ ≤ 17 / 16 := by
    by_contra! hgt
    have : (17 / 16 : ℝ) ^ 2 < ‖w‖ ^ 2 := pow_lt_pow_left₀ hgt (by norm_num) (by omega)
    rw [← norm_pow, hw2, hz_norm] at this
    norm_num at this
  have hid := hpoly_all w
  rw [hw2] at hid
  have hE_lb : (1 / 32768 : ℝ) ≤ ‖evalList E5_Z z‖ := by
    simp only [E5_Z, evalList_mulOneSubPowList, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, evalList, Int.cast_one, mul_zero, add_zero, mul_one, pow_one, norm_mul]
    have lb_pow : ∀ d : ℕ, 1 ≤ d → (1 / 8 : ℝ) ≤ ‖(1 : ℂ) - z ^ d‖ := by
      intro d hd
      have h1 := norm_sub_norm_le (z ^ d) (1 : ℂ)
      rw [norm_sub_rev] at h1
      have hzd : (9 / 8 : ℝ) ≤ ‖z ^ d‖ := by
        rw [norm_pow, hz_norm]
        calc (9 / 8 : ℝ) = (9 / 8 : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (9 / 8 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hd
      rw [norm_one] at h1
      linarith
    have l1 : (1 / 8 : ℝ) ≤ ‖(1 : ℂ) - z‖ := by simpa using lb_pow 1 (by omega)
    have l2 := lb_pow 2 (by omega)
    have l5 := lb_pow 5 (by omega)
    calc (1 / 32768 : ℝ) ≤ (1 / 8) * ((1 / 8) * ((1 / 8) * (1 / 8))) := by norm_num
      _ ≤ ‖1 - z‖ * (‖1 - z‖ * (‖1 - z ^ 2‖ * ‖1 - z ^ 5‖)) := by
          refine mul_le_mul l1 (mul_le_mul l1 (mul_le_mul l2 l5 (by positivity) (by positivity))
            (by positivity) (by positivity)) (by positivity) (by positivity)
  have hMw : ‖evalList (modeNumList 5 a) w‖ ≤ M * (3 / 2 : ℝ) ^ a := by
    refine (hM a hw_le).trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
    exact pow_le_pow_left₀ (by norm_num) (by norm_num : ((17 / 16 : ℝ) ^ 2) ≤ 3 / 2) a
  have hprod_norm : (1 / 32768 : ℝ) * ‖evalList (P5List a) z‖ ≤ M * (3 / 2 : ℝ) ^ a := by
    calc (1 / 32768 : ℝ) * ‖evalList (P5List a) z‖
        ≤ ‖evalList E5_Z z‖ * ‖evalList (P5List a) z‖ :=
          mul_le_mul_of_nonneg_right hE_lb (norm_nonneg _)
      _ = ‖evalList (modeNumList 5 a) w‖ := by rw [← norm_mul, hid]
      _ ≤ M * (3 / 2 : ℝ) ^ a := hMw
  linarith

/-- Uniform geometric bound `‖P_{6, a}(Z)‖ ≤ C₆ * (3 / 2)^a` across all `a : ℕ` on `‖Z‖ ≤ 9 / 8`. -/
theorem exists_norm_evalList_P6List_le :
    ∃ C₆ : ℝ, 0 < C₆ ∧ ∀ (a : ℕ) {Z : ℂ}, ‖Z‖ ≤ 9 / 8 →
      ‖evalList (P6List a) Z‖ ≤ C₆ * (3 / 2 : ℝ) ^ a := by
  obtain ⟨M, hM1, hM⟩ := exists_norm_evalList_modeNumList_le (k := 6) (by omega)
    (R := 9 / 8) (by norm_num)
  refine ⟨32768 * M, by linarith, fun a Z hZ => ?_⟩
  let E6_X : List ℤ := mulOneSubPowList [1, 1, 1, 3, 6] [1]
  have hpoly_all : ∀ W : ℂ,
      evalList E6_X W * evalList (P6List a) W = evalList (modeNumList 6 a) W := by
    have h_eq : ∀ W : ℂ, ‖W‖ < 1 →
        evalList (mulList E6_X (P6List a)) W = evalList (modeNumList 6 a) W := by
      intro W hW
      rw [evalList_mulList, ← evalList_D6List_mul_hankelModeSeries a hW, ← mul_assoc]
      have hED : trimList (mulOneSubPowList [1, 1, 1, 3, 6] D6List) =
          trimList (univDenomList 6) := rfl
      have h1 : evalList E6_X W * evalList D6List W = evalList (univDenomList 6) W := by
        have hEx : evalList E6_X W = ([1, 1, 1, 3, 6].map fun d : ℕ => (1 : ℂ) - W ^ d).prod := by
          simp [E6_X, evalList_mulOneSubPowList, evalList]
        rw [hEx, ← evalList_mulOneSubPowList, ← evalList_trimList (mulOneSubPowList _ _),
          hED, evalList_trimList]
      rw [h1]
      exact evalList_univDenomList_mul_hankelModeSeries (by omega) a hW
    intro W
    have hall := evalList_eq_of_eqOn_unitBall _ _ h_eq W
    simpa [evalList_mulList] using hall
  refine Complex.norm_le_of_forall_mem_frontier_norm_le
    (U := closedBall (0 : ℂ) (9 / 8)) isBounded_closedBall
    (differentiable_evalList (P6List a)).differentiableOn.diffContOnCl ?_
    (by simpa [mem_closedBall, dist_zero_right] using hZ)
  rw [frontier_closedBall (0 : ℂ) (by norm_num : (9 / 8 : ℝ) ≠ 0)]
  intro z hz
  have hz_norm : ‖z‖ = 9 / 8 := by simpa [mem_sphere, dist_zero_right] using hz
  have hE_lb : (1 / 32768 : ℝ) ≤ ‖evalList E6_X z‖ := by
    simp only [E6_X, evalList_mulOneSubPowList, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, evalList, Int.cast_one, mul_zero, add_zero, mul_one, pow_one, norm_mul]
    have lb_pow : ∀ d : ℕ, 1 ≤ d → (1 / 8 : ℝ) ≤ ‖(1 : ℂ) - z ^ d‖ := by
      intro d hd
      have h1 := norm_sub_norm_le (z ^ d) (1 : ℂ)
      rw [norm_sub_rev] at h1
      have hzd : (9 / 8 : ℝ) ≤ ‖z ^ d‖ := by
        rw [norm_pow, hz_norm]
        calc (9 / 8 : ℝ) = (9 / 8 : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (9 / 8 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hd
      rw [norm_one] at h1
      linarith
    have l1 : (1 / 8 : ℝ) ≤ ‖(1 : ℂ) - z‖ := by simpa using lb_pow 1 (by omega)
    have l3 := lb_pow 3 (by omega)
    have l6 := lb_pow 6 (by omega)
    calc (1 / 32768 : ℝ) = (1 / 8) * ((1 / 8) * ((1 / 8) * ((1 / 8) * (1 / 8)))) := by norm_num
      _ ≤ ‖1 - z‖ * (‖1 - z‖ * (‖1 - z‖ * (‖1 - z ^ 3‖ * ‖1 - z ^ 6‖))) := by
          refine mul_le_mul l1 (mul_le_mul l1 (mul_le_mul l1
            (mul_le_mul l3 l6 (by positivity) (by positivity))
            (by positivity) (by positivity)) (by positivity) (by positivity))
            (by positivity) (by positivity)
  have hMz : ‖evalList (modeNumList 6 a) z‖ ≤ M * (3 / 2 : ℝ) ^ a := by
    refine (hM a (by linarith)).trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
    exact pow_le_pow_left₀ (by norm_num) (by norm_num : ((9 / 8 : ℝ) ^ 2) ≤ 3 / 2) a
  have hprod_norm : (1 / 32768 : ℝ) * ‖evalList (P6List a) z‖ ≤ M * (3 / 2 : ℝ) ^ a := by
    calc (1 / 32768 : ℝ) * ‖evalList (P6List a) z‖
        ≤ ‖evalList E6_X z‖ * ‖evalList (P6List a) z‖ :=
          mul_le_mul_of_nonneg_right hE_lb (norm_nonneg _)
      _ = ‖evalList (modeNumList 6 a) z‖ := by rw [← norm_mul, hpoly_all z]
      _ ≤ M * (3 / 2 : ℝ) ^ a := hMz
  linarith

end TruthMines.Results.BeyondEndoscopyCentralBoundary
