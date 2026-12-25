module

public import TruthMines.Results.ValiantMatrixRigidity.SuperlogRigidityRecordAndBarrier

/-!
# Supercritical Ternary Walsh–Hadamard Quadratic-Logarithmic Rigidity via Row-Pruned Shell Projection

This module resolves `WalshHadamardSupercriticalTernaryQuadraticRigidity` in the affirmative and
establishes new world-record quadratic-logarithmic matrix rigidity lower bounds for the
`2 ^ n × 2 ^ n` Walsh–Hadamard transform `H_n` over `𝔽₃ = ZMod 3` both below and strictly above the
signed-column phase-transition collapse threshold `δ_* = (2 - √3) / 3 ≈ 0.089316`:

1. **Row-Pruned Phase Encoding and Degree-`w` Walsh–Fourier Shell Projection**:
   Whereas Alman's unprojected `phaseEncode` probe (`arXiv:2608.06592`) places all `Bernoulli(3 / 4) ^ k`
   Fourier weight on the full cube and collapses to `r < (log₃ 2) n` at `δ_* = (2 - √3) / 3`
   (`signed_column_phase_method_collapses_at_critical_threshold`), we combine:
   * **Good-row pruning (`goodRows`, `goodRowEncode`)**: restricts the unit `𝔽₃` phase encoding of
     `L a_α` to `G = {x : 3 * rowMismatchCount H_n L x ≤ 2 ^ n}` (dependent only on `(H_n, L)` and
     independent of `α`, preserving `|{q_α}| ≤ 3 ^ r`), simultaneously guaranteeing
     `|G| ≥ (1 - 3 δ) 2 ^ n` and conditional row-corruption mean `s̄_G ≤ δ < 1 / 3`; and
   * **Degree-`w` Walsh–Fourier shell probes (`weightShell`, `shellProbeVec`)**: projects the target
     probe onto the exact Hamming-weight-`w` character shell (`1 ≤ w ≤ k`, `4 * w ≤ 3 * k`),
     eliminating the `t = 0` diagonal overlap completely and replacing `(3 / 4) ^ (2 m (k - t))`
     with `min(2 ^ t - 1, k.choose w) ^ (2 m)`.

2. **Calculus-Free Endpoint & Conditional Jensen Signal Bound and Shannon-Mode Asymptotic Engine**:
   Via the exact polynomial factorization
   `(1 - s - v)³ (1 - 3 s + 3 v) - (1 - s)³ (1 - 3 s) = 6 v (1 - s)(s - v)(1 - s - v) + v³(2 - 3 v)`
   for `0 ≤ v ≤ s ≤ 1 / 3` and a same-sign two-factor Bernoulli inequality around `s̄_G`, we prove
   row-wise signal survival without calculus or `Real.rpow`, and pair it with an elementary
   Shannon-mode binomial lower bound (`shannon_mode_choose_ge`) and balanced even moment
   `m = (n - 2 k - 1) / 2` (where the Grassmannian shell-overlap sum is strictly `< 1`).

3. **Main Supercritical and Improved World-Record Rigidity Theorems over `𝔽₃`**:
   * `walshHadamard_ternary_quadratic_rigidity_below_supercritical_threshold`:
     for **every** `δ ∈ (0, (2 * √3 - 3) / 3)` (extending `(2 - √3) / 3 ≈ 0.089316` by an exact
     factor of `√3` to `(2 * √3 - 3) / 3 ≈ 0.154701`), there exist `c > 0` and `N_min : ℕ` such
     that `δ * 2 ^ (2 * n) < R_{H_n}^{𝔽₃}(⌊c * n²⌋)` for all `n ≥ N_min`.
   * `walshHadamard_ternary_rigidity_5pct_div_24`:
     `2 ^ (2 * n) / 20 < R_{H_n}^{𝔽₃}(n² / 24)` for all `n ≥ 876` (improving `n² / 32` at `5%`).
   * `walshHadamard_ternary_rigidity_8pct_div_36` and
     `walshHadamard_ternary_rigidity_8pct_div_135_from_120`:
     `(2 * 2 ^ (2 * n)) / 25 < R_{H_n}^{𝔽₃}(n² / 36)` for all `n ≥ 588` and `R_{H_n}^{𝔽₃}(n² / 135)`
     for all `n ≥ 120` (improving `n² / 135` for `n ≥ 527` by `3.75×` in rank and `4.39×` in `N_min`).
   * `walshHadamard_ternary_rigidity_10pct_div_48` and `walshHadamard_ternary_rigidity_10pct_div_60`:
     `2 ^ (2 * n) / 10 < R_{H_n}^{𝔽₃}(n² / 48)` for all `n ≥ 1056` and `R_{H_n}^{𝔽₃}(n² / 60)` for
     all `n ≥ 456` (strictly supercritical `10% > (2 - √3) / 3`, exceeding Alman's `1%`-error
     `⌊n² / 80⌋` rank at `10×` higher corruption).
   * `walshHadamard_ternary_rigidity_12p5pct_div_80`:
     `2 ^ (2 * n) / 8 < R_{H_n}^{𝔽₃}(n² / 80)` for all `n ≥ 2600` (matching Alman's `⌊n² / 80⌋`
     target rank at `12.5%` corruption).
   * `walshHadamard_ternary_rigidity_15pct_div_600`:
     `(3 * 2 ^ (2 * n)) / 20 < R_{H_n}^{𝔽₃}(n² / 600)` for all `n ≥ 9724` (`15%` corruption).
-/

set_option autoImplicit false

open scoped BigOperators Matrix

@[expose] public section

namespace TruthMines.Results.ValiantMatrixRigidity

@[local ext]
private theorem complex_ext_shell {z w : ℂ} (hre : z.re = w.re) (him : z.im = w.im) : z = w :=
  Complex.ext hre him

private theorem complex_finset_sum_re_shell {α : Type*} (S : Finset α) (f : α → ℂ) :
    (∑ a ∈ S, f a).re = ∑ a ∈ S, (f a).re := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha]; simp [ih]

private theorem complex_finset_sum_im_shell {α : Type*} (S : Finset α) (f : α → ℂ) :
    (∑ a ∈ S, f a).im = ∑ a ∈ S, (f a).im := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha]; simp [ih]

private theorem cConj_finset_sum {α : Type*} (S : Finset α) (f : α → ℂ) :
    cConj (∑ a ∈ S, f a) = ∑ a ∈ S, cConj (f a) := by
  classical
  induction S using Finset.induction_on with
  | empty => ext <;> simp [cConj]
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, cConj_add, ih]

/-! ## Section 1: Row-Error Decomposition and Good-Row Phase Pruning -/

/-- Number of differing entries in row `x` between `H` and `L`. -/
def rowMismatchCount {n : ℕ} (H L : Matrix (BoolCube n) (BoolCube n) (ZMod 3))
    (x : BoolCube n) : ℕ :=
  ((Finset.univ : Finset (BoolCube n)).filter (fun y => H x y ≠ L x y)).card

/-- Columns `y` in row `x` where `L x y = 0`. -/
def zeroErrCols {n : ℕ} (L : Matrix (BoolCube n) (BoolCube n) (ZMod 3))
    (x : BoolCube n) : Finset (BoolCube n) :=
  (Finset.univ : Finset (BoolCube n)).filter (fun y => L x y = 0)

/-- Columns `y` in row `x` where `L x y = -H x y` (sign-flip errors). -/
def flipErrCols {n : ℕ} (H L : Matrix (BoolCube n) (BoolCube n) (ZMod 3))
    (x : BoolCube n) : Finset (BoolCube n) :=
  (Finset.univ : Finset (BoolCube n)).filter (fun y => L x y = -H x y)

/-- Columns `y` in row `x` where `L x y = H x y` (uncorrupted entries). -/
def matchCols {n : ℕ} (H L : Matrix (BoolCube n) (BoolCube n) (ZMod 3))
    (x : BoolCube n) : Finset (BoolCube n) :=
  (Finset.univ : Finset (BoolCube n)).filter (fun y => L x y = H x y)

private theorem zmod3_trichotomy : ∀ a : ZMod 3, a = 0 ∨ a = 1 ∨ a = 2 := by
  decide

private theorem walshHadamard_zmod3_eq_one_or_two (n : ℕ) (x y : BoolCube n) :
    walshHadamard (ZMod 3) n x y = 1 ∨ walshHadamard (ZMod 3) n x y = 2 := by
  unfold walshHadamard
  simp only [Matrix.of_apply]
  rcases Nat.even_or_odd (hammingOverlap x y) with ⟨r, hr⟩ | ⟨r, hr⟩
  · left
    rw [hr]
    exact Even.neg_one_pow ⟨r, rfl⟩
  · right
    rw [hr, Odd.neg_one_pow ⟨r, rfl⟩]
    decide

theorem row_cols_partition_cards {n : ℕ}
    (L : Matrix (BoolCube n) (BoolCube n) (ZMod 3)) (x : BoolCube n) :
    let H := walshHadamard (ZMod 3) n
    (zeroErrCols L x).card + (flipErrCols H L x).card = rowMismatchCount H L x ∧
    (zeroErrCols L x).card + (flipErrCols H L x).card + (matchCols H L x).card = 2 ^ n := by
  intro H
  have hdisj_zf : Disjoint (zeroErrCols L x) (flipErrCols H L x) := by
    rw [Finset.disjoint_left]
    intro y hz hf
    have hz' : L x y = 0 := (Finset.mem_filter.mp hz).2
    have hf' : L x y = -H x y := (Finset.mem_filter.mp hf).2
    have hHy : H x y = 1 ∨ H x y = 2 := walshHadamard_zmod3_eq_one_or_two n x y
    rcases hHy with h1 | h2
    · rw [hz', h1] at hf'; revert hf'; decide
    · rw [hz', h2] at hf'; revert hf'; decide
  have hunion_mis :
      zeroErrCols L x ∪ flipErrCols H L x =
        (Finset.univ : Finset (BoolCube n)).filter (fun y => H x y ≠ L x y) := by
    ext y
    simp only [zeroErrCols, flipErrCols, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and]
    have hHy : H x y = 1 ∨ H x y = 2 := walshHadamard_zmod3_eq_one_or_two n x y
    rcases hHy with hH | hH <;>
      rcases zmod3_trichotomy (L x y) with hL | hL | hL <;>
      rw [hH, hL] <;> decide
  have hcard_mis :
      (zeroErrCols L x).card + (flipErrCols H L x).card = rowMismatchCount H L x := by
    unfold rowMismatchCount
    rw [← hunion_mis, Finset.card_union_of_disjoint hdisj_zf]
  have hdisj_mm :
      Disjoint ((Finset.univ : Finset (BoolCube n)).filter (fun y => H x y ≠ L x y))
        (matchCols H L x) := by
    rw [Finset.disjoint_left]
    intro y hne heq
    exact (Finset.mem_filter.mp hne).2 (Finset.mem_filter.mp heq).2.symm
  have hunion_all :
      ((Finset.univ : Finset (BoolCube n)).filter (fun y => H x y ≠ L x y)) ∪ matchCols H L x =
        Finset.univ := by
    ext y
    simp only [matchCols, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h : H x y = L x y
    · exact iff_of_true (Or.inr h.symm) trivial
    · exact iff_of_true (Or.inl h) trivial
  refine ⟨hcard_mis, ?_⟩
  rw [hcard_mis]
  unfold rowMismatchCount
  rw [← Finset.card_union_of_disjoint hdisj_mm, hunion_all, Finset.card_univ, card_boolCube]

theorem sum_rowMismatchCount_eq_matrixMismatchCard {n : ℕ}
    (H L : Matrix (BoolCube n) (BoolCube n) (ZMod 3)) :
    ∑ x : BoolCube n, rowMismatchCount H L x = matrixMismatchCard H L := by
  unfold rowMismatchCount matrixMismatchCard
  have hprod :
      ((Finset.univ : Finset (BoolCube n × BoolCube n)).filter
          (fun pair => H pair.1 pair.2 ≠ L pair.1 pair.2)) =
        (Finset.univ : Finset (BoolCube n)).biUnion (fun x =>
          ((Finset.univ : Finset (BoolCube n)).filter (fun y => H x y ≠ L x y)).image
            (fun y => (x, y))) := by
    ext ⟨x, y⟩
    simp
  rw [hprod, Finset.card_biUnion]
  · refine Finset.sum_congr rfl ?_
    intro x _
    rw [Finset.card_image_of_injective _ (fun _ _ hEq => congrArg Prod.snd hEq)]
  · intro x₁ _ x₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro pair hp₁ hp₂
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp₁
    obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp hp₂
    exact hne (congrArg Prod.fst hEq).symm

/-- Good rows of `(H, L)` having row corruption fraction at most `1 / 3`
(`3 * rowMismatchCount H L x ≤ 2 ^ n`). -/
def goodRows {n : ℕ} (H L : Matrix (BoolCube n) (BoolCube n) (ZMod 3)) :
    Finset (BoolCube n) :=
  (Finset.univ : Finset (BoolCube n)).filter (fun x => 3 * rowMismatchCount H L x ≤ 2 ^ n)

/-- Markov and conditional-mean bounds on `goodRows H L` whenever total matrix corruption is at
most `δ * 2 ^ (2 * n)` with `δ < 1 / 3`:
1. `(1 - 3 * δ) * 2 ^ n ≤ (goodRows H L).card` (hence `(goodRows H L).Nonempty`), and
2. `∑ x ∈ goodRows H L, rowMismatchCount H L x ≤ δ * (goodRows H L).card * 2 ^ n`. -/
theorem goodRows_card_and_sum_bounds {n : ℕ}
    (H L : Matrix (BoolCube n) (BoolCube n) (ZMod 3))
    {δ : ℝ} (hδ_lt : δ < 1 / 3)
    (hmis : (matrixMismatchCard H L : ℝ) ≤ δ * (2 : ℝ) ^ (2 * n)) :
    (1 - 3 * δ) * (2 : ℝ) ^ n ≤ ((goodRows H L).card : ℝ) ∧
    (goodRows H L).Nonempty ∧
    (∑ x ∈ goodRows H L, (rowMismatchCount H L x : ℝ)) ≤
      δ * ((goodRows H L).card : ℝ) * (2 : ℝ) ^ n := by
  classical
  let G := goodRows H L
  let B := (Finset.univ : Finset (BoolCube n)) \ G
  let N : ℝ := (2 : ℝ) ^ n
  have hN_pos : 0 < N := by dsimp [N]; positivity
  have hN_sq : N * N = (2 : ℝ) ^ (2 * n) := by
    dsimp [N]
    rw [← pow_add, two_mul]
  have hG_sub : G ⊆ Finset.univ := Finset.subset_univ _
  have hunion : (Finset.univ : Finset (BoolCube n)) = G ∪ B := by
    ext x
    simp only [B, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]
    exact iff_of_true trivial (em (x ∈ G))
  have hdisj : Disjoint G B := Finset.disjoint_sdiff
  have hcard_sum : (G.card : ℝ) + (B.card : ℝ) = N := by
    have hnat : G.card + B.card = 2 ^ n := by
      rw [← Finset.card_union_of_disjoint hdisj, ← hunion, Finset.card_univ, card_boolCube]
    dsimp [N]
    exact_mod_cast hnat
  have hB_lower : (B.card : ℝ) * N ≤ 3 * ∑ x ∈ B, (rowMismatchCount H L x : ℝ) := by
    have hper : ∀ x ∈ B, N ≤ 3 * (rowMismatchCount H L x : ℝ) := by
      intro x hx
      have hnotG : x ∉ G := (Finset.mem_sdiff.mp hx).2
      have hgt : 2 ^ n < 3 * rowMismatchCount H L x := by
        dsimp [G, goodRows] at hnotG
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnotG
        exact hnotG
      have hle_nat : 2 ^ n ≤ 3 * rowMismatchCount H L x := hgt.le
      dsimp [N]
      exact_mod_cast hle_nat
    calc
      (B.card : ℝ) * N = ∑ _x ∈ B, N := by simp
      _ ≤ ∑ x ∈ B, 3 * (rowMismatchCount H L x : ℝ) := Finset.sum_le_sum hper
      _ = 3 * ∑ x ∈ B, (rowMismatchCount H L x : ℝ) := (Finset.mul_sum _ _ _).symm
  have htotal_sum :
      (∑ x ∈ G, (rowMismatchCount H L x : ℝ)) + (∑ x ∈ B, (rowMismatchCount H L x : ℝ)) ≤
        δ * (N * N) := by
    rw [← Finset.sum_union hdisj, ← hunion, hN_sq]
    have hcast :
        (∑ x : BoolCube n, (rowMismatchCount H L x : ℝ)) = (matrixMismatchCard H L : ℝ) := by
      exact_mod_cast sum_rowMismatchCount_eq_matrixMismatchCard H L
    linarith
  have hG_nn : (0 : ℝ) ≤ ∑ x ∈ G, (rowMismatchCount H L x : ℝ) :=
    Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  have hB_card_nn : (0 : ℝ) ≤ (B.card : ℝ) := Nat.cast_nonneg _
  have hB_card_le : (B.card : ℝ) * N ≤ 3 * δ * (N * N) := by
    nlinarith only [hB_lower, htotal_sum, hG_nn]
  have hG_card_ge : (1 - 3 * δ) * N ≤ (G.card : ℝ) := by
    have hB_le_3δN : (B.card : ℝ) ≤ 3 * δ * N := by
      nlinarith only [hB_card_le, hN_pos]
    linarith
  have hG_ne : G.Nonempty := by
    apply Finset.card_pos.mp
    have hpos_real : (0 : ℝ) < (G.card : ℝ) := by
      have : 0 < 1 - 3 * δ := by linarith
      exact lt_of_lt_of_le (mul_pos this hN_pos) hG_card_ge
    exact_mod_cast hpos_real
  have hG_sum_le : (∑ x ∈ G, (rowMismatchCount H L x : ℝ)) ≤ δ * (G.card : ℝ) * N := by
    have h3δ_le_one : 3 * δ ≤ 1 := by linarith
    have hB_δ_le : 3 * δ * ((B.card : ℝ) * N) ≤ (B.card : ℝ) * N :=
      mul_le_of_le_one_left (mul_nonneg hB_card_nn hN_pos.le) h3δ_le_one
    have hδ_split :
        3 * δ * (N * N) = 3 * δ * (G.card : ℝ) * N + 3 * δ * ((B.card : ℝ) * N) := by
      rw [← hcard_sum]
      ring
    have h3tot :
        3 * (∑ x ∈ G, (rowMismatchCount H L x : ℝ)) +
          3 * (∑ x ∈ B, (rowMismatchCount H L x : ℝ)) ≤ 3 * δ * (N * N) := by
      linarith [htotal_sum]
    have h3G : 3 * (∑ x ∈ G, (rowMismatchCount H L x : ℝ)) ≤ 3 * δ * (G.card : ℝ) * N := by
      linarith [h3tot, hB_lower, hB_δ_le, hδ_split]
    linarith
  exact ⟨hG_card_ge, hG_ne, hG_sum_le⟩

/-- Unit `𝔽₃` phase encoding restricted to a nonempty row subset `G ⊆ BoolCube n`. -/
noncomputable def goodRowEncode {n : ℕ} (G : Finset (BoolCube n))
    (v : BoolCube n → ZMod 3) : BoolCube n → ℂ :=
  fun x => if x ∈ G then ⟨1 / Real.sqrt (G.card : ℝ), 0⟩ * ternaryPhase (v x) else 0

theorem cNormSqVec_goodRowEncode {n : ℕ} {G : Finset (BoolCube n)} (hG : G.Nonempty)
    (v : BoolCube n → ZMod 3) :
    cNormSqVec (goodRowEncode G v) = 1 := by
  have hG_pos : (0 : ℝ) < (G.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hG)
  have hsq_scale : cSq (⟨1 / Real.sqrt (G.card : ℝ), 0⟩ : ℂ) = 1 / (G.card : ℝ) := by
    unfold cSq
    dsimp
    have hsqrt_sq : Real.sqrt (G.card : ℝ) * Real.sqrt (G.card : ℝ) = (G.card : ℝ) :=
      Real.mul_self_sqrt hG_pos.le
    have hsqrt_ne : Real.sqrt (G.card : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hG_pos)
    field_simp [hsqrt_ne]
    linarith
  unfold cNormSqVec goodRowEncode
  have hterm : ∀ x : BoolCube n,
      cSq (if x ∈ G then ⟨1 / Real.sqrt (G.card : ℝ), 0⟩ * ternaryPhase (v x) else 0) =
        if x ∈ G then 1 / (G.card : ℝ) else 0 := by
    intro x
    by_cases hx : x ∈ G
    · simp only [hx, ↓reduceIte, cSq_mul, hsq_scale, cSq_ternaryPhase, mul_one]
    · simp [hx, cSq]
  simp_rw [hterm]
  rw [← Finset.sum_filter]
  have hflt : (Finset.univ : Finset (BoolCube n)).filter (fun x => x ∈ G) = G := by
    ext x; simp
  rw [hflt, Finset.sum_const, nsmul_eq_mul]
  field_simp [ne_of_gt hG_pos]

theorem card_image_goodRowEncode_probe_le {n k r : ℕ}
    (G : Finset (BoolCube n))
    {L : Matrix (BoolCube n) (BoolCube n) (ZMod 3)} (hr : L.rank ≤ r) :
    ∀ [DecidableEq (BoolCube n → ℂ)],
      ((probeDomain n k).image
        (fun α => goodRowEncode G (L.mulVec (probeVec α.1 α.2)))).card ≤ 3 ^ r := by
  intro _
  have hcomp :
      (probeDomain n k).image (fun α => goodRowEncode G (L.mulVec (probeVec α.1 α.2))) =
        ((probeDomain n k).image (fun α => L.mulVec (probeVec α.1 α.2))).image (goodRowEncode G) := by
    rw [Finset.image_image]
    rfl
  rw [hcomp]
  have hfirst := Finset.card_image_le
    (s := (probeDomain n k).image (fun α => L.mulVec (probeVec α.1 α.2))) (f := goodRowEncode G)
  have hsecond := card_image_mulVec_le_pow L hr (probeDomain n k)
    (fun α => probeVec α.1 α.2)
  rw [ZMod.card 3] at hsecond
  exact le_trans hfirst hsecond

/-! ## Section 2: Degree-`w` Walsh–Fourier Shell Probes and Calculus-Free Signal Lower Bound -/

/-- Exact Hamming-weight-`w` shell `{u : BoolCube k | hammingWeight u = w}`. -/
def weightShell (k w : ℕ) : Finset (BoolCube k) :=
  (Finset.univ : Finset (BoolCube k)).filter (fun u => hammingWeight u = w)

theorem card_weightShell (k w : ℕ) :
    (weightShell k w).card = k.choose w := by
  have hbij :
      (weightShell k w).card = ((Finset.univ : Finset (Fin k)).powersetCard w).card := by
    refine Finset.card_bij (fun u _ => boolSupport u) ?hmem ?hinj ?hsurj
    · intro u hu
      have hw : (boolSupport u).card = w := (Finset.mem_filter.mp hu).2
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hw⟩
    · intro u₁ _ u₂ _ hEq
      funext j
      have hmem : (j ∈ boolSupport u₁) ↔ (j ∈ boolSupport u₂) := by rw [hEq]
      simp only [boolSupport, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      cases hu₁ : u₁ j <;> cases hu₂ : u₂ j
      · rfl
      · exfalso; rw [hu₁, hu₂] at hmem; simp at hmem
      · exfalso; rw [hu₁, hu₂] at hmem; simp at hmem
      · rfl
    · intro S hS
      obtain ⟨_, hScard⟩ := Finset.mem_powersetCard.mp hS
      let u : BoolCube k := fun j => decide (j ∈ S)
      have hsupp : boolSupport u = S := by
        ext j
        simp [boolSupport, u]
      refine ⟨u, ?_, hsupp⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by unfold hammingWeight; rw [hsupp, hScard]⟩
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Unit-modulus Fourier phase factor for mode `u : BoolCube k` and column signs `eps : BoolCube k`. -/
def shellUnitPhase {k : ℕ} (eps u : BoolCube k) : ℂ :=
  ∏ j : Fin k,
    if u j then ⟨0, realBoolSign (eps j)⟩
    else ⟨-1, 0⟩

theorem cSq_shellUnitPhase {k : ℕ} (eps u : BoolCube k) :
    cSq (shellUnitPhase eps u) = 1 := by
  unfold shellUnitPhase
  rw [cSq_prod]
  have hfac : ∀ j : Fin k,
      cSq (if u j then (⟨0, realBoolSign (eps j)⟩ : ℂ) else ⟨-1, 0⟩) = 1 := by
    intro j
    cases u j
    · simp [cSq]
    · simp [cSq, realBoolSign_mul_self]
  simp_rw [hfac, Finset.prod_const_one]

/-- Degree-`w` Walsh–Fourier shell target probe vector in `ℂ^{BoolCube n}`. -/
noncomputable def shellProbeVec {n k : ℕ} (w : ℕ)
    (ys : Fin k → BoolCube n) (eps : BoolCube k) : BoolCube n → ℂ :=
  fun x =>
    ∑ u ∈ weightShell k w,
      shellUnitPhase eps u * walshCharComplex (tupleSpanVec ys u) x

theorem cInner_shellProbeVec_re_le {n k : ℕ} (w : ℕ)
    {q_vec : BoolCube n → ℂ} (hq : cNormSqVec q_vec = 1)
    (ys : Fin k → BoolCube n) (eps : BoolCube k) :
    (cInner q_vec (shellProbeVec w ys eps)).re ≤ (k.choose w : ℝ) := by
  have hlin :
      cInner q_vec (shellProbeVec w ys eps) =
        ∑ u ∈ weightShell k w,
          cInner q_vec (fun x => shellUnitPhase eps u * walshCharComplex (tupleSpanVec ys u) x) := by
    unfold cInner shellProbeVec
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [hlin, complex_finset_sum_re_shell]
  have hper : ∀ u ∈ weightShell k w,
      (cInner q_vec (fun x => shellUnitPhase eps u * walshCharComplex (tupleSpanVec ys u) x)).re ≤ 1 := by
    intro u _
    let v_u : BoolCube n → ℂ :=
      fun x => shellUnitPhase eps u * walshCharComplex (tupleSpanVec ys u) x
    have hv_norm : cNormSqVec v_u = 1 := by
      have hself := congrArg Complex.re (cInner_walshCharComplex (tupleSpanVec ys u) (tupleSpanVec ys u))
      rw [cInner_self] at hself
      simp only [↓reduceIte, Complex.one_re] at hself
      unfold cNormSqVec v_u
      simp_rw [cSq_mul, cSq_shellUnitPhase, one_mul]
      exact hself
    have hcs := cInner_re_sq_le q_vec v_u
    rw [hq, hv_norm, mul_one] at hcs
    nlinarith only [hcs, sq_nonneg ((cInner q_vec v_u).re - 1)]
  calc
    ∑ u ∈ weightShell k w,
        (cInner q_vec (fun x => shellUnitPhase eps u * walshCharComplex (tupleSpanVec ys u) x)).re
      ≤ ∑ _u ∈ weightShell k w, (1 : ℝ) := Finset.sum_le_sum hper
    _ = (k.choose w : ℝ) := by simp [card_weightShell]

private theorem sum_bool_conj_ternaryPhase_false (a : ZMod 3) :
    (∑ b : Bool, cConj (ternaryPhase (ternarySign b * a)) * (⟨-1, 0⟩ : ℂ)) =
      if a = 0 then ⟨-2, 0⟩ else ⟨1, 0⟩ := by
  have hne_one : (1 : ZMod 3) ≠ 0 := by decide
  have hne_two : (2 : ZMod 3) ≠ 0 := by decide
  rw [Fintype.sum_bool]
  rcases zmod3_trichotomy a with rfl | rfl | rfl
  · simp only [mul_zero, ternaryPhase_zero, ↓reduceIte]
    ext <;> norm_num [cConj]
  · simp only [ternarySign, Bool.false_eq_true, ↓reduceIte, mul_one,
      show -(1 : ZMod 3) = 2 by decide, ternaryPhase_one, ternaryPhase_two, hne_one]
    ext <;> (simp only [cConj, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]; ring)
  · simp only [ternarySign, Bool.false_eq_true, ↓reduceIte,
      show (1 : ZMod 3) * 2 = 2 by decide, show -(1 : ZMod 3) * 2 = 1 by decide,
      ternaryPhase_one, ternaryPhase_two, hne_two]
    ext <;> (simp only [cConj, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]; ring)

private theorem sum_bool_conj_ternaryPhase_true (a : ZMod 3) (m : ℕ) :
    (∑ b : Bool,
        cConj (ternaryPhase (ternarySign b * a)) *
          (⟨0, realBoolSign b * ((-1 : ℝ) ^ m)⟩ : ℂ)) =
      if a = 0 then 0
      else if a = (-1 : ZMod 3) ^ m then ⟨Real.sqrt 3, 0⟩
      else ⟨-Real.sqrt 3, 0⟩ := by
  have hne_one : (1 : ZMod 3) ≠ 0 := by decide
  have hne_two : (2 : ZMod 3) ≠ 0 := by decide
  rw [Fintype.sum_bool]
  rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · have hz : (-1 : ZMod 3) ^ (r + r) = 1 := Even.neg_one_pow ⟨r, rfl⟩
    have hr : (-1 : ℝ) ^ (r + r) = 1 := Even.neg_one_pow ⟨r, rfl⟩
    rw [hz, hr]
    rcases zmod3_trichotomy a with rfl | rfl | rfl
    · simp only [mul_zero, ternaryPhase_zero, ↓reduceIte]
      ext <;> simp [cConj, realBoolSign]
    · simp only [ternarySign, realBoolSign, Bool.false_eq_true, ↓reduceIte, mul_one,
        show -(1 : ZMod 3) = 2 by decide, ternaryPhase_one, ternaryPhase_two, hne_one]
      ext <;> (simp only [cConj, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]; ring)
    · have h21 : (2 : ZMod 3) ≠ 1 := by decide
      simp only [ternarySign, realBoolSign, Bool.false_eq_true, ↓reduceIte, mul_one,
        show (1 : ZMod 3) * 2 = 2 by decide, show -(1 : ZMod 3) * 2 = 1 by decide,
        ternaryPhase_one, ternaryPhase_two, hne_two, h21]
      ext <;> (simp only [cConj, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]; ring)
  · have hz : (-1 : ZMod 3) ^ (2 * r + 1) = 2 := by
      rw [Odd.neg_one_pow ⟨r, rfl⟩]
      decide
    have hr : (-1 : ℝ) ^ (2 * r + 1) = -1 := Odd.neg_one_pow ⟨r, rfl⟩
    rw [hz, hr]
    rcases zmod3_trichotomy a with rfl | rfl | rfl
    · simp only [mul_zero, ternaryPhase_zero, ↓reduceIte]
      ext <;> simp [cConj, realBoolSign]
    · have h12 : (1 : ZMod 3) ≠ 2 := by decide
      simp only [ternarySign, realBoolSign, Bool.false_eq_true, ↓reduceIte, mul_one,
        show -(1 : ZMod 3) = 2 by decide, ternaryPhase_one, ternaryPhase_two, hne_one, h12]
      ext <;> (simp only [cConj, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]; ring)
    · simp only [ternarySign, realBoolSign, Bool.false_eq_true, ↓reduceIte,
        show (1 : ZMod 3) * 2 = 2 by decide, show -(1 : ZMod 3) * 2 = 1 by decide,
        ternaryPhase_one, ternaryPhase_two, hne_two]
      ext <;> (simp only [cConj, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]; ring)

/-- Exact degree-`4` algebraic factorization comparing arbitrary mixed `(u, v)` row corruptions
(`u = s - v`, `0 ≤ v ≤ s ≤ 1 / 3`) against worst-case all-zero row corruptions (`v = 0`). -/
theorem cubic_linear_endpoint_le {s v : ℝ} (hv : 0 ≤ v) (hvs : v ≤ s) (hs : s ≤ 1 / 3) :
    (1 - s) ^ (3 : ℕ) * (1 - 3 * s) ≤ (1 - s - v) ^ (3 : ℕ) * (1 - 3 * s + 3 * v) := by
  have hid :
      (1 - s - v) ^ (3 : ℕ) * (1 - 3 * s + 3 * v) - (1 - s) ^ (3 : ℕ) * (1 - 3 * s) =
        6 * v * (1 - s) * (s - v) * (1 - s - v) + (v ^ (3 : ℕ)) * (2 - 3 * v) := by
    ring
  have h1 : 0 ≤ 6 * v * (1 - s) * (s - v) * (1 - s - v) := by
    have : 0 ≤ 1 - s := by linarith
    have : 0 ≤ s - v := by linarith
    have : 0 ≤ 1 - s - v := by linarith
    positivity
  have h2 : 0 ≤ (v ^ (3 : ℕ)) * (2 - 3 * v) := by
    have : 0 ≤ 2 - 3 * v := by linarith
    positivity
  linarith

/-- Row-wise shell polynomial comparison: whenever `w ≤ k`, `4 * w ≤ 3 * k`, `0 ≤ u`, `0 ≤ v`,
and `u + v ≤ 1 / 3`, mixed `(u, v)` errors dominate all-zero errors `(u + v, 0)`:
`(1 - (u + v)) ^ w * (1 - 3 * (u + v)) ^ (k - w) ≤ (1 - u - 2 * v) ^ w * (1 - 3 * u) ^ (k - w)`. -/
theorem shell_row_polynomial_ge {k w : ℕ} (hwk : w ≤ k) (h4w : 4 * w ≤ 3 * k)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v ≤ 1 / 3) :
    (1 - (u + v)) ^ w * (1 - 3 * (u + v)) ^ (k - w) ≤
      (1 - u - 2 * v) ^ w * (1 - 3 * u) ^ (k - w) := by
  let s := u + v
  have hvs : v ≤ s := by dsimp [s]; linarith
  have hs : s ≤ 1 / 3 := huv
  have hrew_a : 1 - u - 2 * v = 1 - s - v := by dsimp [s]; ring
  have hrew_b : 1 - 3 * u = 1 - 3 * s + 3 * v := by dsimp [s]; ring
  rw [hrew_a, hrew_b]
  change (1 - s) ^ w * (1 - 3 * s) ^ (k - w) ≤ (1 - s - v) ^ w * (1 - 3 * s + 3 * v) ^ (k - w)
  have hbase_nn_l : 0 ≤ (1 - s) ^ (3 : ℕ) * (1 - 3 * s) := by
    have : 0 ≤ 1 - s := by linarith
    have : 0 ≤ 1 - 3 * s := by linarith
    positivity
  have hpow_w :
      ((1 - s) ^ (3 : ℕ) * (1 - 3 * s)) ^ w ≤
        ((1 - s - v) ^ (3 : ℕ) * (1 - 3 * s + 3 * v)) ^ w :=
    pow_le_pow_left₀ hbase_nn_l (cubic_linear_endpoint_le hv hvs hs) w
  have hw_le_3kw : w ≤ 3 * (k - w) := by omega
  have hextra :
      (1 - 3 * s) ^ (3 * (k - w) - w) ≤ (1 - 3 * s + 3 * v) ^ (3 * (k - w) - w) :=
    pow_le_pow_left₀ (by linarith) (by linarith) (3 * (k - w) - w)
  have hcube_le :
      ((1 - s) ^ w * (1 - 3 * s) ^ (k - w)) ^ (3 : ℕ) ≤
        ((1 - s - v) ^ w * (1 - 3 * s + 3 * v) ^ (k - w)) ^ (3 : ℕ) := by
    have hlhs :
        ((1 - s) ^ (3 : ℕ) * (1 - 3 * s)) ^ w * (1 - 3 * s) ^ (3 * (k - w) - w) =
          ((1 - s) ^ w * (1 - 3 * s) ^ (k - w)) ^ (3 : ℕ) := by
      rw [mul_pow, ← pow_mul, mul_comm 3 w, mul_assoc, ← pow_add, Nat.add_sub_of_le hw_le_3kw,
        mul_pow, ← pow_mul, ← pow_mul, mul_comm (k - w) 3]
    have hrhs :
        ((1 - s - v) ^ (3 : ℕ) * (1 - 3 * s + 3 * v)) ^ w *
            (1 - 3 * s + 3 * v) ^ (3 * (k - w) - w) =
          ((1 - s - v) ^ w * (1 - 3 * s + 3 * v) ^ (k - w)) ^ (3 : ℕ) := by
      rw [mul_pow, ← pow_mul, mul_comm 3 w, mul_assoc, ← pow_add, Nat.add_sub_of_le hw_le_3kw,
        mul_pow, ← pow_mul, ← pow_mul, mul_comm (k - w) 3]
    rw [← hlhs, ← hrhs]
    have hnn_3s : 0 ≤ (1 - 3 * s) ^ (3 * (k - w) - w) := pow_nonneg (by linarith) _
    have hnn_rv : 0 ≤ ((1 - s - v) ^ (3 : ℕ) * (1 - 3 * s + 3 * v)) ^ w :=
      le_trans (pow_nonneg hbase_nn_l w) hpow_w
    exact mul_le_mul hpow_w hextra hnn_3s hnn_rv
  have hrhs_nn : 0 ≤ (1 - s - v) ^ w * (1 - 3 * s + 3 * v) ^ (k - w) := by
    have : 0 ≤ 1 - s - v := by linarith
    have : 0 ≤ 1 - 3 * s + 3 * v := by linarith
    positivity
  by_contra hgt
  push Not at hgt
  have : ((1 - s - v) ^ w * (1 - 3 * s + 3 * v) ^ (k - w)) ^ (3 : ℕ) <
      ((1 - s) ^ w * (1 - 3 * s) ^ (k - w)) ^ (3 : ℕ) :=
    pow_lt_pow_left₀ hgt hrhs_nn (by norm_num)
  linarith

private theorem one_add_mul_le_pow {x : ℝ} (hx : -1 ≤ x) :
    ∀ a : ℕ, 1 + (a : ℝ) * x ≤ (1 + x) ^ a
  | 0 => by simp
  | a + 1 => by
      have ih := one_add_mul_le_pow hx a
      have h1x : 0 ≤ 1 + x := by linarith
      have hmul := mul_le_mul_of_nonneg_right ih h1x
      rw [pow_succ, Nat.cast_add, Nat.cast_one]
      have hsq : 0 ≤ (a : ℝ) * (x ^ (2 : ℕ)) := mul_nonneg (Nat.cast_nonneg a) (sq_nonneg x)
      nlinarith only [hmul, hsq]

private theorem same_sign_one_add_pow_mul_ge (a : ℕ) :
    ∀ (b : ℕ) {x y : ℝ},
      -1 ≤ x → -1 ≤ y → 0 ≤ x * y →
      1 + (a : ℝ) * x + (b : ℝ) * y ≤ (1 + x) ^ a * (1 + y) ^ b
  | 0, x, _, hx, _, _ => by
      simpa using one_add_mul_le_pow hx a
  | b + 1, x, y, hx, hy, hxy => by
      have ih := same_sign_one_add_pow_mul_ge a b hx hy hxy
      have h1y : 0 ≤ 1 + y := by linarith
      have hmul := mul_le_mul_of_nonneg_right ih h1y
      rw [pow_succ, ← mul_assoc, Nat.cast_add, Nat.cast_one]
      have haxy : 0 ≤ (a : ℝ) * (x * y) := mul_nonneg (Nat.cast_nonneg a) hxy
      have hby2 : 0 ≤ (b : ℝ) * (y ^ (2 : ℕ)) := mul_nonneg (Nat.cast_nonneg b) (sq_nonneg y)
      nlinarith only [hmul, haxy, hby2]

/-- Calculus-free conditional Jensen bound on `goodRows`: for any nonempty finite set `G`,
any `s : α → ℝ` with `∀ x ∈ G, 0 ≤ s x ∧ s x ≤ 1 / 3`, and any `δ < 1 / 3` satisfying
`∑ x ∈ G, s x ≤ δ * G.card`, we have
`G.card * (1 - δ) ^ w * (1 - 3 * δ) ^ (k - w) ≤ ∑ x ∈ G, (1 - s x) ^ w * (1 - 3 * s x) ^ (k - w)`. -/
theorem goodRows_shell_jensen_ge {α : Type*} {G : Finset α} (hG : G.Nonempty)
    (w k : ℕ) {s : α → ℝ}
    (hs_range : ∀ x ∈ G, 0 ≤ s x ∧ s x ≤ 1 / 3)
    {δ : ℝ} (hδ_lt : δ < 1 / 3)
    (hmean_le : ∑ x ∈ G, s x ≤ δ * (G.card : ℝ)) :
    (G.card : ℝ) * ((1 - δ) ^ w * (1 - 3 * δ) ^ (k - w)) ≤
      ∑ x ∈ G, (1 - s x) ^ w * (1 - 3 * s x) ^ (k - w) := by
  have hG_pos : (0 : ℝ) < (G.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hG)
  let s_bar : ℝ := (∑ x ∈ G, s x) / (G.card : ℝ)
  have hs_bar_nn : 0 ≤ s_bar :=
    div_nonneg (Finset.sum_nonneg (fun x hx => (hs_range x hx).1)) hG_pos.le
  have hs_bar_le_δ : s_bar ≤ δ := (div_le_iff₀ hG_pos).mpr hmean_le
  have hs_bar_lt : s_bar < 1 / 3 := lt_of_le_of_lt hs_bar_le_δ hδ_lt
  have h1_pos : 0 < 1 - s_bar := by linarith
  have h3_pos : 0 < 1 - 3 * s_bar := by linarith
  have hbase_pos : 0 < (1 - s_bar) ^ w * (1 - 3 * s_bar) ^ (k - w) := by positivity
  have hper : ∀ x ∈ G,
      ((1 - s_bar) ^ w * (1 - 3 * s_bar) ^ (k - w)) *
        (1 + ((w : ℝ) / (1 - s_bar) + 3 * ((k - w : ℕ) : ℝ) / (1 - 3 * s_bar)) * (s_bar - s x)) ≤
      (1 - s x) ^ w * (1 - 3 * s x) ^ (k - w) := by
    intro x hx
    have hsx_le : s x ≤ 1 / 3 := (hs_range x hx).2
    let dx := (s_bar - s x) / (1 - s_bar)
    let dy := 3 * (s_bar - s x) / (1 - 3 * s_bar)
    have h1dx : 1 + dx = (1 - s x) / (1 - s_bar) := by
      dsimp [dx]
      field_simp [ne_of_gt h1_pos]
      ring
    have h1dy : 1 + dy = (1 - 3 * s x) / (1 - 3 * s_bar) := by
      dsimp [dy]
      field_simp [ne_of_gt h3_pos]
      ring
    have hdx_ge : -1 ≤ dx := by
      have hnn : 0 ≤ 1 + dx := by
        rw [h1dx]
        exact div_nonneg (by linarith) h1_pos.le
      linarith
    have hdy_ge : -1 ≤ dy := by
      have hnn : 0 ≤ 1 + dy := by
        rw [h1dy]
        exact div_nonneg (by linarith) h3_pos.le
      linarith
    have hdxy : 0 ≤ dx * dy := by
      dsimp [dx, dy]
      rw [div_mul_div_comm]
      exact div_nonneg
        (by nlinarith only [sq_nonneg (s_bar - s x)])
        (mul_nonneg h1_pos.le h3_pos.le)
    have hbern := same_sign_one_add_pow_mul_ge w (k - w) hdx_ge hdy_ge hdxy
    rw [h1dx, h1dy, div_pow, div_pow, div_mul_div_comm] at hbern
    have hmul := (le_div_iff₀ hbase_pos).mp hbern
    refine le_trans ?_ hmul
    apply le_of_eq
    dsimp [dx, dy]
    ring
  have hsum_zero : ∑ x ∈ G, (s_bar - s x) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    dsimp [s_bar]
    rw [mul_div_cancel₀ _ (ne_of_gt hG_pos), sub_self]
  have hsum_ge :
      (G.card : ℝ) * ((1 - s_bar) ^ w * (1 - 3 * s_bar) ^ (k - w)) ≤
        ∑ x ∈ G, (1 - s x) ^ w * (1 - 3 * s x) ^ (k - w) := by
    calc
      (G.card : ℝ) * ((1 - s_bar) ^ w * (1 - 3 * s_bar) ^ (k - w))
        = ∑ x ∈ G,
            ((1 - s_bar) ^ w * (1 - 3 * s_bar) ^ (k - w)) *
              (1 + ((w : ℝ) / (1 - s_bar) + 3 * ((k - w : ℕ) : ℝ) / (1 - 3 * s_bar)) *
                (s_bar - s x)) := by
            simp_rw [mul_add, mul_one, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
              ← mul_assoc, ← Finset.mul_sum, hsum_zero, mul_zero, add_zero]
      _ ≤ ∑ x ∈ G, (1 - s x) ^ w * (1 - 3 * s x) ^ (k - w) := Finset.sum_le_sum hper
  have hmono :
      (1 - δ) ^ w * (1 - 3 * δ) ^ (k - w) ≤ (1 - s_bar) ^ w * (1 - 3 * s_bar) ^ (k - w) :=
    mul_le_mul
      (pow_le_pow_left₀ (by linarith) (by linarith) w)
      (pow_le_pow_left₀ (by linarith) (by linarith) (k - w))
      (pow_nonneg (by linarith) _)
      (pow_nonneg (by linarith) _)
  exact le_trans (mul_le_mul_of_nonneg_left hmono hG_pos.le) hsum_ge

/-- **Supercritical Shell Signal Survival Theorem**:
For `w ≤ k`, `k ≤ n`, `4 * w ≤ 3 * k`, any `δ < 1 / 3` with
`(matrixMismatchCard (walshHadamard (ZMod 3) n) L : ℝ) ≤ δ * 2 ^ (2 * n)`, and any `γ ≥ 0` with
`γ ^ 2 ≤ 1 - 3 * δ`, whenever the per-mode signal bound is non-negative, the expected real inner
product between `q α = goodRowEncode (goodRows H L) (L a_α)` and `p α = shellProbeVec w α.1 α.2`
over `probeDomain n k` is at least
`k.choose w * (γ * (√3 / 2) ^ w * (1 / 2) ^ (k - w) * (1 - δ) ^ w * (1 - 3 * δ) ^ (k - w) - 2 ^ k / 2 ^ n)`. -/
theorem shell_probe_signal_real_expectation_ge {n k w : ℕ}
    (hwk : w ≤ k) (hkn : k ≤ n) (h4w : 4 * w ≤ 3 * k)
    (L : Matrix (BoolCube n) (BoolCube n) (ZMod 3))
    {δ γ : ℝ} (hδ_lt : δ < 1 / 3)
    (hmis : (matrixMismatchCard (walshHadamard (ZMod 3) n) L : ℝ) ≤ δ * (2 : ℝ) ^ (2 * n))
    (hγ_nn : 0 ≤ γ) (hγ_sq : γ ^ (2 : ℕ) ≤ 1 - 3 * δ)
    (hsig0_nn :
      0 ≤ γ * ((Real.sqrt 3 / 2) ^ w * ((1 : ℝ) / 2) ^ (k - w) *
            (1 - δ) ^ w * (1 - 3 * δ) ^ (k - w)) - (2 : ℝ) ^ k / (2 : ℝ) ^ n) :
    let H := walshHadamard (ZMod 3) n
    let G := goodRows H L
    let p : (Fin k → BoolCube n) × BoolCube k → (BoolCube n → ℂ) :=
      fun α => shellProbeVec w α.1 α.2
    let q : (Fin k → BoolCube n) × BoolCube k → (BoolCube n → ℂ) :=
      fun α => goodRowEncode G (L.mulVec (probeVec α.1 α.2))
    (k.choose w : ℝ) *
        (γ * ((Real.sqrt 3 / 2) ^ w * ((1 : ℝ) / 2) ^ (k - w) *
          (1 - δ) ^ w * (1 - 3 * δ) ^ (k - w)) - (2 : ℝ) ^ k / (2 : ℝ) ^ n) ≤
      (∑ α ∈ probeDomain n k, (cInner (q α) (p α)).re) / ((probeDomain n k).card : ℝ) := by
  intro H G p q
  let _ := hγ_nn
  classical
  obtain ⟨hG_card_ge, hG_ne, hG_sum_le⟩ := goodRows_card_and_sum_bounds H L hδ_lt hmis
  let N : ℝ := (2 : ℝ) ^ n
  have hN_pos : 0 < N := by dsimp [N]; positivity
  have hG_pos : 0 < (G.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hG_ne)
  have hsqrtN_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
  have hsqrtG_pos : 0 < Real.sqrt (G.card : ℝ) := Real.sqrt_pos.mpr hG_pos
  let scale : ℝ := 1 / (Real.sqrt (G.card : ℝ) * Real.sqrt N)
  have hscale_pos : 0 < scale := by dsimp [scale]; positivity
  have hγ_le_ratio : γ ≤ (G.card : ℝ) * scale := by
    have hsq_le : (γ * Real.sqrt N) ^ (2 : ℕ) ≤ (Real.sqrt (G.card : ℝ)) ^ (2 : ℕ) := by
      rw [mul_pow, Real.sq_sqrt hN_pos.le, Real.sq_sqrt hG_pos.le]
      exact le_trans (mul_le_mul_of_nonneg_right hγ_sq hN_pos.le) hG_card_ge
    have hle_sqrt : γ * Real.sqrt N ≤ Real.sqrt (G.card : ℝ) := by
      by_contra hgt
      push Not at hgt
      have : (Real.sqrt (G.card : ℝ)) ^ (2 : ℕ) < (γ * Real.sqrt N) ^ (2 : ℕ) :=
        pow_lt_pow_left₀ hgt hsqrtG_pos.le (by norm_num)
      linarith
    have hsqrtG_sq : Real.sqrt (G.card : ℝ) * Real.sqrt (G.card : ℝ) = (G.card : ℝ) :=
      Real.mul_self_sqrt hG_pos.le
    dsimp [scale]
    rw [mul_one_div, le_div_iff₀ (mul_pos hsqrtG_pos hsqrtN_pos)]
    calc
      γ * (Real.sqrt (G.card : ℝ) * Real.sqrt N)
        = Real.sqrt (G.card : ℝ) * (γ * Real.sqrt N) := by ring
      _ ≤ Real.sqrt (G.card : ℝ) * Real.sqrt (G.card : ℝ) :=
          mul_le_mul_of_nonneg_left hle_sqrt hsqrtG_pos.le
      _ = (G.card : ℝ) := hsqrtG_sq
  let z : (Fin k → BoolCube n) → BoolCube k → ℝ :=
    fun ys eps => (cInner (q (ys, eps)) (p (ys, eps))).re
  have hz_le_choose : ∀ (ys : Fin k → BoolCube n) (eps : BoolCube k),
      z ys eps ≤ (k.choose w : ℝ) :=
    fun ys eps => cInner_shellProbeVec_re_le w (cNormSqVec_goodRowEncode hG_ne _) ys eps
  -- Pointwise inner product formula for `z ys eps`:
  have hz_formula : ∀ (ys : Fin k → BoolCube n) (eps : BoolCube k),
      z ys eps =
        scale * ∑ x ∈ G, ∑ u ∈ weightShell k w,
          (∏ j : Fin k,
            cConj (ternaryPhase (ternarySign (eps j) * L x (ys j))) *
              (if u j then (⟨0, realBoolSign (eps j) * ((-1 : ℝ) ^ hammingOverlap x (ys j))⟩ : ℂ)
               else ⟨-1, 0⟩)).re := by
    intro ys eps
    dsimp [z, q, p]
    unfold cInner goodRowEncode shellProbeVec walshCharComplex
    have hrow : ∀ x : BoolCube n,
        cConj (if x ∈ G then ⟨1 / Real.sqrt (G.card : ℝ), 0⟩ *
            ternaryPhase (L.mulVec (probeVec ys eps) x) else 0) *
          (∑ u ∈ weightShell k w,
            shellUnitPhase eps u *
              ⟨((-1 : ℝ) ^ hammingOverlap x (tupleSpanVec ys u)) / Real.sqrt N, 0⟩) =
        if x ∈ G then
          ⟨scale, 0⟩ * ∑ u ∈ weightShell k w,
            ∏ j : Fin k,
              cConj (ternaryPhase (ternarySign (eps j) * L x (ys j))) *
                (if u j then
                  (⟨0, realBoolSign (eps j) * ((-1 : ℝ) ^ hammingOverlap x (ys j))⟩ : ℂ)
                 else ⟨-1, 0⟩)
        else 0 := by
      intro x
      by_cases hx : x ∈ G
      · simp only [hx, ↓reduceIte]
        rw [cConj_mul, mulVec_probeVec, ternaryPhase_sum, cConj_prod]
        have hc_scale : cConj (⟨1 / Real.sqrt (G.card : ℝ), 0⟩ : ℂ) =
            (⟨1 / Real.sqrt (G.card : ℝ), 0⟩ : ℂ) := by
          ext <;> simp [cConj]
        rw [hc_scale, mul_assoc]
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro u _
        unfold shellUnitPhase
        have hreal_prod : ∀ (S : Finset (Fin k)) (g : Fin k → ℝ),
            (∏ j ∈ S, (⟨g j, 0⟩ : ℂ)) = ⟨∏ j ∈ S, g j, 0⟩ := by
          intro S g
          induction S using Finset.induction_on with
          | empty => rfl
          | @insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, ih]; ext <;> simp
        have hov_prod :
            (⟨(-1 : ℝ) ^ hammingOverlap x (tupleSpanVec ys u), 0⟩ : ℂ) =
              ∏ j : Fin k,
                (⟨if u j then (-1 : ℝ) ^ hammingOverlap x (ys j) else 1, 0⟩ : ℂ) := by
          rw [neg_one_pow_hammingOverlap_tupleSpanVec x ys u, hreal_prod]
        have hsplit_scale :
            (⟨((-1 : ℝ) ^ hammingOverlap x (tupleSpanVec ys u)) / Real.sqrt N, 0⟩ : ℂ) =
              ⟨1 / Real.sqrt N, 0⟩ * ⟨(-1 : ℝ) ^ hammingOverlap x (tupleSpanVec ys u), 0⟩ := by
          ext <;> simp [div_eq_inv_mul]
        have hmul_scales :
            (⟨1 / Real.sqrt (G.card : ℝ), 0⟩ : ℂ) * ⟨1 / Real.sqrt N, 0⟩ = ⟨scale, 0⟩ := by
          dsimp [scale]
          ext
          · simp only [Complex.mul_re, mul_zero, sub_zero]
            field_simp [ne_of_gt hsqrtG_pos, ne_of_gt hsqrtN_pos]
          · simp
        rw [hsplit_scale, hov_prod]
        have hcombine :
            (∏ j : Fin k, cConj (ternaryPhase (ternarySign (eps j) * L x (ys j)))) *
              ((∏ j : Fin k, if u j then (⟨0, realBoolSign (eps j)⟩ : ℂ) else ⟨-1, 0⟩) *
                (∏ j : Fin k,
                  (⟨if u j then (-1 : ℝ) ^ hammingOverlap x (ys j) else 1, 0⟩ : ℂ))) =
            ∏ j : Fin k,
              cConj (ternaryPhase (ternarySign (eps j) * L x (ys j))) *
                (if u j then
                  (⟨0, realBoolSign (eps j) * ((-1 : ℝ) ^ hammingOverlap x (ys j))⟩ : ℂ)
                 else ⟨-1, 0⟩) := by
          rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl ?_
          intro j _
          cases u j
          · simp only [Bool.false_eq_true, ↓reduceIte]
            congr 1
            ext <;> simp
          · simp only [↓reduceIte]
            congr 1
            ext <;> simp
        calc
          (⟨1 / Real.sqrt (G.card : ℝ), 0⟩ : ℂ) *
              ((∏ j : Fin k, cConj (ternaryPhase (ternarySign (eps j) * L x (ys j)))) *
                ((∏ j : Fin k, if u j then (⟨0, realBoolSign (eps j)⟩ : ℂ) else ⟨-1, 0⟩) *
                  (⟨1 / Real.sqrt N, 0⟩ *
                    ∏ j : Fin k,
                      (⟨if u j then (-1 : ℝ) ^ hammingOverlap x (ys j) else 1, 0⟩ : ℂ))))
            = (⟨1 / Real.sqrt (G.card : ℝ), 0⟩ * ⟨1 / Real.sqrt N, 0⟩) *
                ((∏ j : Fin k, cConj (ternaryPhase (ternarySign (eps j) * L x (ys j)))) *
                  ((∏ j : Fin k, if u j then (⟨0, realBoolSign (eps j)⟩ : ℂ) else ⟨-1, 0⟩) *
                    (∏ j : Fin k,
                      (⟨if u j then (-1 : ℝ) ^ hammingOverlap x (ys j) else 1, 0⟩ : ℂ)))) := by
                ring
          _ = ⟨scale, 0⟩ *
                ∏ j : Fin k,
                  cConj (ternaryPhase (ternarySign (eps j) * L x (ys j))) *
                    (if u j then
                      (⟨0, realBoolSign (eps j) * ((-1 : ℝ) ^ hammingOverlap x (ys j))⟩ : ℂ)
                     else ⟨-1, 0⟩) := by
                rw [hmul_scales, hcombine]
      · have hc0 : cConj (0 : ℂ) = 0 := by ext <;> simp [cConj]
        simp [hx, hc0]
    have hsum_c :
        (∑ x : BoolCube n,
            cConj (if x ∈ G then ⟨1 / Real.sqrt (G.card : ℝ), 0⟩ *
                ternaryPhase (L.mulVec (probeVec ys eps) x) else 0) *
              (∑ u ∈ weightShell k w,
                shellUnitPhase eps u *
                  ⟨((-1 : ℝ) ^ hammingOverlap x (tupleSpanVec ys u)) / Real.sqrt N, 0⟩)) =
          ⟨scale, 0⟩ * ∑ x ∈ G, ∑ u ∈ weightShell k w,
            ∏ j : Fin k,
              cConj (ternaryPhase (ternarySign (eps j) * L x (ys j))) *
                (if u j then
                  (⟨0, realBoolSign (eps j) * ((-1 : ℝ) ^ hammingOverlap x (ys j))⟩ : ℂ)
                 else ⟨-1, 0⟩) := by
      simp_rw [hrow]
      rw [← Finset.sum_filter]
      have hflt : (Finset.univ : Finset (BoolCube n)).filter (fun x => x ∈ G) = G := by
        ext x; simp
      rw [hflt, ← Finset.mul_sum]
    dsimp [N] at hsum_c
    rw [hsum_c]
    have hre_sc : ∀ w_c : ℂ, ((⟨scale, 0⟩ : ℂ) * w_c).re = scale * w_c.re := fun _ => by simp
    rw [hre_sc, complex_finset_sum_re_shell]
    congr 1
    refine Finset.sum_congr rfl (fun _ _ => complex_finset_sum_re_shell _ _)
  -- Evaluate the full sum over ALL `(ys, eps)` by swapping `(x ∈ G, u ∈ weightShell k w)` outside:
  have hfull_sum :
      (k.choose w : ℝ) *
        (γ * ((Real.sqrt 3 / 2) ^ w * ((1 : ℝ) / 2) ^ (k - w) *
          (1 - δ) ^ w * (1 - 3 * δ) ^ (k - w))) * ((2 * N) ^ k) ≤
        ∑ ys : Fin k → BoolCube n, ∑ eps : BoolCube k, z ys eps := by
    simp_rw [hz_formula]
    have hpull_sc :
        ∑ ys : Fin k → BoolCube n, ∑ eps : BoolCube k,
            scale * ∑ x ∈ G, ∑ u ∈ weightShell k w,
              (∏ j : Fin k,
                cConj (ternaryPhase (ternarySign (eps j) * L x (ys j))) *
                  (if u j then
                    (⟨0, realBoolSign (eps j) * ((-1 : ℝ) ^ hammingOverlap x (ys j))⟩ : ℂ)
                   else ⟨-1, 0⟩)).re =
          scale * ∑ x ∈ G, ∑ u ∈ weightShell k w,
            (∑ ys : Fin k → BoolCube n, ∑ eps : BoolCube k,
              ∏ j : Fin k,
                cConj (ternaryPhase (ternarySign (eps j) * L x (ys j))) *
                  (if u j then
                    (⟨0, realBoolSign (eps j) * ((-1 : ℝ) ^ hammingOverlap x (ys j))⟩ : ℂ)
                   else ⟨-1, 0⟩)).re := by
      simp_rw [← Finset.mul_sum]
      congr 1
      have h1 :
          (∑ ys : Fin k → BoolCube n, ∑ eps : BoolCube k, ∑ x ∈ G, ∑ u ∈ weightShell k w,
              (∏ j : Fin k,
                cConj (ternaryPhase (ternarySign (eps j) * L x (ys j))) *
                  (if u j then
                    (⟨0, realBoolSign (eps j) * ((-1 : ℝ) ^ hammingOverlap x (ys j))⟩ : ℂ)
                   else ⟨-1, 0⟩)).re) =
            ∑ x ∈ G, ∑ u ∈ weightShell k w, ∑ ys : Fin k → BoolCube n, ∑ eps : BoolCube k,
              (∏ j : Fin k,
                cConj (ternaryPhase (ternarySign (eps j) * L x (ys j))) *
                  (if u j then
                    (⟨0, realBoolSign (eps j) * ((-1 : ℝ) ^ hammingOverlap x (ys j))⟩ : ℂ)
                   else ⟨-1, 0⟩)).re := by
        calc
          _ = ∑ ys : Fin k → BoolCube n, ∑ x ∈ G, ∑ eps : BoolCube k, ∑ u ∈ weightShell k w, _ :=
              Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
          _ = ∑ x ∈ G, ∑ ys : Fin k → BoolCube n, ∑ eps : BoolCube k, ∑ u ∈ weightShell k w, _ :=
              Finset.sum_comm
          _ = ∑ x ∈ G, ∑ ys : Fin k → BoolCube n, ∑ u ∈ weightShell k w, ∑ eps : BoolCube k, _ :=
              Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => Finset.sum_comm))
          _ = ∑ x ∈ G, ∑ u ∈ weightShell k w, ∑ ys : Fin k → BoolCube n, ∑ eps : BoolCube k, _ :=
              Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      rw [h1]
      refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun u _ => ?_))
      simp_rw [← complex_finset_sum_re_shell]
    rw [hpull_sc]
    -- Evaluate each `(x ∈ G, u ∈ weightShell k w)` inner sum:
    have hmode_eval : ∀ x ∈ G, ∀ u ∈ weightShell k w,
        ((2 * N) ^ k) *
          ((Real.sqrt 3 / 2) ^ w * ((1 : ℝ) / 2) ^ (k - w) *
            ((1 - (rowMismatchCount H L x : ℝ) / N) ^ w *
              (1 - 3 * ((rowMismatchCount H L x : ℝ) / N)) ^ (k - w))) ≤
        (∑ ys : Fin k → BoolCube n, ∑ eps : BoolCube k,
          ∏ j : Fin k,
            cConj (ternaryPhase (ternarySign (eps j) * L x (ys j))) *
              (if u j then
                (⟨0, realBoolSign (eps j) * ((-1 : ℝ) ^ hammingOverlap x (ys j))⟩ : ℂ)
               else ⟨-1, 0⟩)).re := by
      intro x hxG u huW
      have hu_wt : hammingWeight u = w := (Finset.mem_filter.mp huW).2
      have hfactor_prod :
          (∑ ys : Fin k → BoolCube n, ∑ eps : BoolCube k,
            ∏ j : Fin k,
              cConj (ternaryPhase (ternarySign (eps j) * L x (ys j))) *
                (if u j then
                  (⟨0, realBoolSign (eps j) * ((-1 : ℝ) ^ hammingOverlap x (ys j))⟩ : ℂ)
                 else ⟨-1, 0⟩)) =
          ∏ j : Fin k,
            (∑ y : BoolCube n, ∑ b : Bool,
              cConj (ternaryPhase (ternarySign b * L x y)) *
                (if u j then
                  (⟨0, realBoolSign b * ((-1 : ℝ) ^ hammingOverlap x y)⟩ : ℂ)
                 else ⟨-1, 0⟩)) := by
        have hstep : ∀ ys : Fin k → BoolCube n,
            (∑ eps : BoolCube k,
              ∏ j : Fin k,
                cConj (ternaryPhase (ternarySign (eps j) * L x (ys j))) *
                  (if u j then
                    (⟨0, realBoolSign (eps j) * ((-1 : ℝ) ^ hammingOverlap x (ys j))⟩ : ℂ)
                   else ⟨-1, 0⟩)) =
            ∏ j : Fin k, ∑ b : Bool,
              cConj (ternaryPhase (ternarySign b * L x (ys j))) *
                (if u j then
                  (⟨0, realBoolSign b * ((-1 : ℝ) ^ hammingOverlap x (ys j))⟩ : ℂ)
                 else ⟨-1, 0⟩) := by
          intro ys
          exact (Fintype.prod_sum (fun (j : Fin k) (b : Bool) =>
            cConj (ternaryPhase (ternarySign b * L x (ys j))) *
              (if u j then
                (⟨0, realBoolSign b * ((-1 : ℝ) ^ hammingOverlap x (ys j))⟩ : ℂ)
               else ⟨-1, 0⟩))).symm
        simp_rw [hstep]
        exact (Fintype.prod_sum (fun (j : Fin k) (y : BoolCube n) =>
          ∑ b : Bool,
            cConj (ternaryPhase (ternarySign b * L x y)) *
              (if u j then
                (⟨0, realBoolSign b * ((-1 : ℝ) ^ hammingOverlap x y)⟩ : ℂ)
               else ⟨-1, 0⟩))).symm
      rw [hfactor_prod]
      obtain ⟨hpart_mis, hpart_all⟩ := row_cols_partition_cards L x
      let u_x : ℝ := ((zeroErrCols L x).card : ℝ) / N
      let v_x : ℝ := ((flipErrCols H L x).card : ℝ) / N
      let m_x : ℝ := ((matchCols H L x).card : ℝ) / N
      have hux_nn : 0 ≤ u_x := by dsimp [u_x]; positivity
      have hvx_nn : 0 ≤ v_x := by dsimp [v_x]; positivity
      have huv_eq : u_x + v_x = (rowMismatchCount H L x : ℝ) / N := by
        dsimp [u_x, v_x]
        rw [← add_div]
        congr 1
        exact_mod_cast hpart_mis
      have huvm_eq : u_x + v_x + m_x = 1 := by
        dsimp [u_x, v_x, m_x]
        rw [← add_div, ← add_div, div_eq_one_iff_eq (ne_of_gt hN_pos)]
        dsimp [N]
        exact_mod_cast hpart_all
      have huv_le : u_x + v_x ≤ 1 / 3 := by
        rw [huv_eq, div_le_iff₀ hN_pos]
        have h3le : 3 * rowMismatchCount H L x ≤ 2 ^ n := (Finset.mem_filter.mp hxG).2
        have h3r : 3 * (rowMismatchCount H L x : ℝ) ≤ N := by
          dsimp [N]; exact_mod_cast h3le
        linarith
      -- Single-coordinate sum when `u j = false`:
      have hsum_false :
          (∑ y : BoolCube n, ∑ b : Bool,
              cConj (ternaryPhase (ternarySign b * L x y)) * (⟨-1, 0⟩ : ℂ)) =
            ⟨(2 * N) * ((1 : ℝ) / 2) * (1 - 3 * u_x), 0⟩ := by
        simp_rw [sum_bool_conj_ternaryPhase_false]
        let Z0 := zeroErrCols L x
        let Zc := (Finset.univ : Finset (BoolCube n)) \ Z0
        have hu_Z : (Finset.univ : Finset (BoolCube n)) = Z0 ∪ Zc := by
          ext y
          simp only [Zc, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]
          exact iff_of_true trivial (em (y ∈ Z0))
        have hd_Z : Disjoint Z0 Zc := Finset.disjoint_sdiff
        have hZc_card : (Zc.card : ℝ) = N - (Z0.card : ℝ) := by
          have hnat : Z0.card + Zc.card = 2 ^ n := by
            rw [← Finset.card_union_of_disjoint hd_Z, ← hu_Z, Finset.card_univ, card_boolCube]
          have hcast : (Z0.card : ℝ) + (Zc.card : ℝ) = N := by dsimp [N]; exact_mod_cast hnat
          linarith
        conv_lhs => rw [hu_Z]
        rw [Finset.sum_union hd_Z]
        have hs1 : (∑ y ∈ Z0, if L x y = 0 then (⟨-2, 0⟩ : ℂ) else ⟨1, 0⟩) =
            (Z0.card : ℂ) * ⟨-2, 0⟩ := by
          have h1 : ∀ y ∈ Z0,
              (if L x y = 0 then (⟨-2, 0⟩ : ℂ) else ⟨1, 0⟩) = ⟨-2, 0⟩ := by
            intro y hy
            simp [(Finset.mem_filter.mp hy).2]
          rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
        have hs2 : (∑ y ∈ Zc, if L x y = 0 then (⟨-2, 0⟩ : ℂ) else ⟨1, 0⟩) =
            (Zc.card : ℂ) * ⟨1, 0⟩ := by
          have h2 : ∀ y ∈ Zc,
              (if L x y = 0 then (⟨-2, 0⟩ : ℂ) else ⟨1, 0⟩) = ⟨1, 0⟩ := by
            intro y hy
            have hnot : y ∉ Z0 := (Finset.mem_sdiff.mp hy).2
            have hne : L x y ≠ 0 := fun h0 => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ y, h0⟩)
            simp [hne]
          rw [Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul]
        rw [hs1, hs2]
        ext
        · simp only [Complex.add_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
            mul_zero, sub_zero]
          have hZ0_eq : (Z0.card : ℝ) = N * u_x := by
            dsimp [Z0, u_x]
            exact (mul_div_cancel₀ _ (ne_of_gt hN_pos)).symm
          rw [hZc_card, hZ0_eq]
          ring
        · simp
      -- Single-coordinate sum when `u j = true`:
      have hsum_true :
          (∑ y : BoolCube n, ∑ b : Bool,
              cConj (ternaryPhase (ternarySign b * L x y)) *
                (⟨0, realBoolSign b * ((-1 : ℝ) ^ hammingOverlap x y)⟩ : ℂ)) =
            ⟨(2 * N) * (Real.sqrt 3 / 2) * (1 - u_x - 2 * v_x), 0⟩ := by
        simp_rw [sum_bool_conj_ternaryPhase_true]
        let Z0 := zeroErrCols L x
        let Zf := flipErrCols H L x
        let Zm := matchCols H L x
        have hd_0f : Disjoint Z0 Zf := by
          rw [Finset.disjoint_left]
          intro y h0 hf
          have h0' : L x y = 0 := (Finset.mem_filter.mp h0).2
          have hf' : L x y = -H x y := (Finset.mem_filter.mp hf).2
          have hHy : H x y = 1 ∨ H x y = 2 := walshHadamard_zmod3_eq_one_or_two n x y
          rcases hHy with h1 | h2
          · rw [h0', h1] at hf'; revert hf'; decide
          · rw [h0', h2] at hf'; revert hf'; decide
        have hd_0fm : Disjoint (Z0 ∪ Zf) Zm := by
          rw [Finset.disjoint_left]
          intro y h0f hm
          have hm' : L x y = H x y := (Finset.mem_filter.mp hm).2
          have hHy : H x y = 1 ∨ H x y = 2 := walshHadamard_zmod3_eq_one_or_two n x y
          rcases Finset.mem_union.mp h0f with h0 | hf
          · have h0' : L x y = 0 := (Finset.mem_filter.mp h0).2
            rcases hHy with h1 | h2
            · rw [h0', h1] at hm'; revert hm'; decide
            · rw [h0', h2] at hm'; revert hm'; decide
          · have hf' : L x y = -H x y := (Finset.mem_filter.mp hf).2
            rcases hHy with h1 | h2
            · rw [hm', h1] at hf'; revert hf'; decide
            · rw [hm', h2] at hf'; revert hf'; decide
        have hu_all : (Finset.univ : Finset (BoolCube n)) = (Z0 ∪ Zf) ∪ Zm := by
          ext y
          simp only [Z0, Zf, Zm, zeroErrCols, flipErrCols, matchCols, Finset.mem_union,
            Finset.mem_filter, Finset.mem_univ, true_and]
          have hHy : H x y = 1 ∨ H x y = 2 := walshHadamard_zmod3_eq_one_or_two n x y
          rcases hHy with hH | hH <;>
            rcases zmod3_trichotomy (L x y) with hL | hL | hL <;>
            rw [hH, hL] <;> decide
        conv_lhs => rw [hu_all]
        rw [Finset.sum_union hd_0fm, Finset.sum_union hd_0f]
        have hs0 :
            (∑ y ∈ Z0,
              if L x y = 0 then (0 : ℂ)
              else if L x y = (-1 : ZMod 3) ^ hammingOverlap x y then ⟨Real.sqrt 3, 0⟩
              else ⟨-Real.sqrt 3, 0⟩) = 0 := by
          refine Finset.sum_eq_zero (fun y hy => ?_)
          simp [(Finset.mem_filter.mp hy).2]
        have hsf :
            (∑ y ∈ Zf,
              if L x y = 0 then (0 : ℂ)
              else if L x y = (-1 : ZMod 3) ^ hammingOverlap x y then ⟨Real.sqrt 3, 0⟩
              else ⟨-Real.sqrt 3, 0⟩) = (Zf.card : ℂ) * ⟨-Real.sqrt 3, 0⟩ := by
          have hf_item : ∀ y ∈ Zf,
              (if L x y = 0 then (0 : ℂ)
               else if L x y = (-1 : ZMod 3) ^ hammingOverlap x y then ⟨Real.sqrt 3, 0⟩
               else ⟨-Real.sqrt 3, 0⟩) = ⟨-Real.sqrt 3, 0⟩ := by
            intro y hy
            have hf' : L x y = -H x y := (Finset.mem_filter.mp hy).2
            have hH_def : H x y = (-1 : ZMod 3) ^ hammingOverlap x y := rfl
            have hHy : H x y = 1 ∨ H x y = 2 := walshHadamard_zmod3_eq_one_or_two n x y
            rw [← hH_def]
            rcases hHy with h1 | h2
            · have ha : -(1 : ZMod 3) ≠ 0 := by decide
              have hb : -(1 : ZMod 3) ≠ 1 := by decide
              simp [hf', h1, ha, hb]
            · have ha : -(2 : ZMod 3) ≠ 0 := by decide
              have hb : -(2 : ZMod 3) ≠ 2 := by decide
              simp [hf', h2, ha, hb]
          rw [Finset.sum_congr rfl hf_item, Finset.sum_const, nsmul_eq_mul]
        have hsm :
            (∑ y ∈ Zm,
              if L x y = 0 then (0 : ℂ)
              else if L x y = (-1 : ZMod 3) ^ hammingOverlap x y then ⟨Real.sqrt 3, 0⟩
              else ⟨-Real.sqrt 3, 0⟩) = (Zm.card : ℂ) * ⟨Real.sqrt 3, 0⟩ := by
          have hm_item : ∀ y ∈ Zm,
              (if L x y = 0 then (0 : ℂ)
               else if L x y = (-1 : ZMod 3) ^ hammingOverlap x y then ⟨Real.sqrt 3, 0⟩
               else ⟨-Real.sqrt 3, 0⟩) = ⟨Real.sqrt 3, 0⟩ := by
            intro y hy
            have hm' : L x y = H x y := (Finset.mem_filter.mp hy).2
            have hH_def : H x y = (-1 : ZMod 3) ^ hammingOverlap x y := rfl
            have hHy : H x y = 1 ∨ H x y = 2 := walshHadamard_zmod3_eq_one_or_two n x y
            rw [← hH_def]
            rcases hHy with h1 | h2
            · have ha : (1 : ZMod 3) ≠ 0 := by decide
              simp [hm', h1, ha]
            · have ha : (2 : ZMod 3) ≠ 0 := by decide
              simp [hm', h2, ha]
          rw [Finset.sum_congr rfl hm_item, Finset.sum_const, nsmul_eq_mul]
        rw [hs0, hsf, hsm]
        ext
        · simp only [zero_add, Complex.add_re, Complex.mul_re, Complex.natCast_re,
            Complex.natCast_im, mul_zero, sub_zero]
          have hm_card_eq : (Zm.card : ℝ) - (Zf.card : ℝ) = N * (1 - u_x - 2 * v_x) := by
            have h2 : (Zf.card : ℝ) = N * v_x := by
              dsimp [Zf, v_x]; exact (mul_div_cancel₀ _ (ne_of_gt hN_pos)).symm
            have h3 : (Zm.card : ℝ) = N * m_x := by
              dsimp [Zm, m_x]; exact (mul_div_cancel₀ _ (ne_of_gt hN_pos)).symm
            rw [h2, h3]
            nlinarith only [huvm_eq, hN_pos]
          have hlin_sqrt :
              (Zf.card : ℝ) * -Real.sqrt 3 + (Zm.card : ℝ) * Real.sqrt 3 =
                Real.sqrt 3 * ((Zm.card : ℝ) - (Zf.card : ℝ)) := by ring
          rw [hlin_sqrt, hm_card_eq]
          ring
        · simp
      have hcoord_ite : ∀ j : Fin k,
          (∑ y : BoolCube n, ∑ b : Bool,
              cConj (ternaryPhase (ternarySign b * L x y)) *
                (if u j then
                  (⟨0, realBoolSign b * ((-1 : ℝ) ^ hammingOverlap x y)⟩ : ℂ)
                 else ⟨-1, 0⟩)) =
            if u j then ⟨(2 * N) * (Real.sqrt 3 / 2) * (1 - u_x - 2 * v_x), 0⟩
            else ⟨(2 * N) * ((1 : ℝ) / 2) * (1 - 3 * u_x), 0⟩ := by
        intro j
        cases u j
        · simpa using hsum_false
        · simpa using hsum_true
      simp_rw [hcoord_ite]
      rw [Finset.prod_ite]
      have htrue_card : ((Finset.univ : Finset (Fin k)).filter (fun j => u j = true)).card = w :=
        hu_wt
      have hfalse_card :
          ((Finset.univ : Finset (Fin k)).filter (fun j => ¬(u j = true))).card = k - w := by
        let St := (Finset.univ : Finset (Fin k)).filter (fun j => u j = true)
        let Sf := (Finset.univ : Finset (Fin k)).filter (fun j => ¬(u j = true))
        have hu_S : St ∪ Sf = (Finset.univ : Finset (Fin k)) := by
          ext j
          simp only [St, Sf, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          exact iff_of_true (em (u j = true)) trivial
        have hd_S : Disjoint St Sf := by
          rw [Finset.disjoint_left]
          intro j ht hf
          exact (Finset.mem_filter.mp hf).2 (Finset.mem_filter.mp ht).2
        have hc := Finset.card_union_of_disjoint hd_S
        rw [hu_S, Finset.card_univ, Fintype.card_fin] at hc
        dsimp [St, Sf] at hc
        rw [htrue_card] at hc
        omega
      simp only [Finset.prod_const, htrue_card, hfalse_card]
      have hpow_re_mul : ∀ (a b : ℕ) (r₁ r₂ : ℝ),
          (((⟨r₁, 0⟩ : ℂ) ^ a) * ((⟨r₂, 0⟩ : ℂ) ^ b)).re = (r₁ ^ a) * (r₂ ^ b) := by
        have hp : ∀ (t : ℕ) (r : ℝ), ((⟨r, 0⟩ : ℂ) ^ t) = ⟨r ^ t, 0⟩ := by
          intro t r
          induction t with
          | zero => ext <;> simp
          | succ t' ih => rw [pow_succ, ih, pow_succ]; ext <;> simp
        intro a b r₁ r₂
        rw [hp a r₁, hp b r₂]
        simp
      rw [hpow_re_mul]
      have h2Nk : ((2 * N) ^ w) * ((2 * N) ^ (k - w)) = (2 * N) ^ k := by
        rw [← pow_add, Nat.add_sub_of_le hwk]
      have hpoly := shell_row_polynomial_ge hwk h4w hux_nn hvx_nn huv_le
      rw [huv_eq] at hpoly
      have hfac_eq :
          (((2 * N) * (Real.sqrt 3 / 2) * (1 - u_x - 2 * v_x)) ^ w) *
              (((2 * N) * ((1 : ℝ) / 2) * (1 - 3 * u_x)) ^ (k - w)) =
            ((2 * N) ^ k) * ((Real.sqrt 3 / 2) ^ w * ((1 : ℝ) / 2) ^ (k - w)) *
              ((1 - u_x - 2 * v_x) ^ w * (1 - 3 * u_x) ^ (k - w)) := by
        rw [mul_pow ((2 * N) * (Real.sqrt 3 / 2)) (1 - u_x - 2 * v_x) w,
          mul_pow (2 * N) (Real.sqrt 3 / 2) w,
          mul_pow ((2 * N) * ((1 : ℝ) / 2)) (1 - 3 * u_x) (k - w),
          mul_pow (2 * N) ((1 : ℝ) / 2) (k - w)]
        calc
          ((2 * N) ^ w * (Real.sqrt 3 / 2) ^ w * (1 - u_x - 2 * v_x) ^ w) *
              ((2 * N) ^ (k - w) * (1 / 2) ^ (k - w) * (1 - 3 * u_x) ^ (k - w))
            = (((2 * N) ^ w) * ((2 * N) ^ (k - w))) *
                ((Real.sqrt 3 / 2) ^ w * (1 / 2) ^ (k - w)) *
                ((1 - u_x - 2 * v_x) ^ w * (1 - 3 * u_x) ^ (k - w)) := by ring
          _ = ((2 * N) ^ k) * ((Real.sqrt 3 / 2) ^ w * ((1 : ℝ) / 2) ^ (k - w)) *
                ((1 - u_x - 2 * v_x) ^ w * (1 - 3 * u_x) ^ (k - w)) := by rw [h2Nk]
      rw [hfac_eq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left hpoly (by positivity)
    -- Sum over `u ∈ weightShell k w` and `x ∈ G`, then apply conditional Jensen:
    have hs_range : ∀ x ∈ G,
        0 ≤ (rowMismatchCount H L x : ℝ) / N ∧ (rowMismatchCount H L x : ℝ) / N ≤ 1 / 3 := by
      intro x hxG
      refine ⟨div_nonneg (Nat.cast_nonneg _) hN_pos.le, ?_⟩
      rw [div_le_iff₀ hN_pos]
      have h3le : 3 * rowMismatchCount H L x ≤ 2 ^ n := (Finset.mem_filter.mp hxG).2
      have h3r : 3 * (rowMismatchCount H L x : ℝ) ≤ N := by dsimp [N]; exact_mod_cast h3le
      linarith
    have hs_mean_le : ∑ x ∈ G, ((rowMismatchCount H L x : ℝ) / N) ≤ δ * (G.card : ℝ) := by
      rw [← Finset.sum_div, div_le_iff₀ hN_pos]
      exact hG_sum_le
    have hjensen := goodRows_shell_jensen_ge hG_ne w k hs_range hδ_lt hs_mean_le
    have hsum_modes :
        scale * ∑ x ∈ G, ∑ _u ∈ weightShell k w,
            ((2 * N) ^ k) *
              ((Real.sqrt 3 / 2) ^ w * ((1 : ℝ) / 2) ^ (k - w) *
                ((1 - (rowMismatchCount H L x : ℝ) / N) ^ w *
                  (1 - 3 * ((rowMismatchCount H L x : ℝ) / N)) ^ (k - w))) ≤
          scale * ∑ x ∈ G, ∑ u ∈ weightShell k w,
            (∑ ys : Fin k → BoolCube n, ∑ eps : BoolCube k,
              ∏ j : Fin k,
                cConj (ternaryPhase (ternarySign (eps j) * L x (ys j))) *
                  (if u j then
                    (⟨0, realBoolSign (eps j) * ((-1 : ℝ) ^ hammingOverlap x (ys j))⟩ : ℂ)
                   else ⟨-1, 0⟩)).re :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum (fun x hx => Finset.sum_le_sum (fun u hu => hmode_eval x hx u hu)))
        hscale_pos.le
    refine le_trans ?_ hsum_modes
    simp only [Finset.sum_const, card_weightShell, nsmul_eq_mul]
    have hpull_const :
        scale * ∑ x ∈ G,
            (k.choose w : ℝ) *
              (((2 * N) ^ k) *
                ((Real.sqrt 3 / 2) ^ w * ((1 : ℝ) / 2) ^ (k - w) *
                  ((1 - (rowMismatchCount H L x : ℝ) / N) ^ w *
                    (1 - 3 * ((rowMismatchCount H L x : ℝ) / N)) ^ (k - w)))) =
          scale * ((k.choose w : ℝ) * ((2 * N) ^ k) *
            ((Real.sqrt 3 / 2) ^ w * ((1 : ℝ) / 2) ^ (k - w))) *
            ∑ x ∈ G, ((1 - (rowMismatchCount H L x : ℝ) / N) ^ w *
              (1 - 3 * ((rowMismatchCount H L x : ℝ) / N)) ^ (k - w)) := by
      have hpull_in :
          ∑ x ∈ G,
              (k.choose w : ℝ) *
                (((2 * N) ^ k) *
                  ((Real.sqrt 3 / 2) ^ w * ((1 : ℝ) / 2) ^ (k - w) *
                    ((1 - (rowMismatchCount H L x : ℝ) / N) ^ w *
                      (1 - 3 * ((rowMismatchCount H L x : ℝ) / N)) ^ (k - w)))) =
            ((k.choose w : ℝ) * ((2 * N) ^ k) *
              ((Real.sqrt 3 / 2) ^ w * ((1 : ℝ) / 2) ^ (k - w))) *
              ∑ x ∈ G, ((1 - (rowMismatchCount H L x : ℝ) / N) ^ w *
                (1 - 3 * ((rowMismatchCount H L x : ℝ) / N)) ^ (k - w)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun _ _ => by ring)
      rw [hpull_in]
      ring
    rw [hpull_const]
    have h1_nn : 0 ≤ 1 - δ := by linarith
    have h3_nn : 0 ≤ 1 - 3 * δ := by linarith
    calc
      (k.choose w : ℝ) *
          (γ * ((Real.sqrt 3 / 2) ^ w * ((1 : ℝ) / 2) ^ (k - w) *
            (1 - δ) ^ w * (1 - 3 * δ) ^ (k - w))) * ((2 * N) ^ k)
        ≤ (k.choose w : ℝ) *
            (((G.card : ℝ) * scale) * ((Real.sqrt 3 / 2) ^ w * ((1 : ℝ) / 2) ^ (k - w) *
              (1 - δ) ^ w * (1 - 3 * δ) ^ (k - w))) * ((2 * N) ^ k) := by
          have hc_nn : 0 ≤ (k.choose w : ℝ) *
              ((Real.sqrt 3 / 2) ^ w * ((1 : ℝ) / 2) ^ (k - w) *
                (1 - δ) ^ w * (1 - 3 * δ) ^ (k - w)) * ((2 * N) ^ k) := by positivity
          nlinarith only [hγ_le_ratio, hc_nn]
      _ = scale * ((k.choose w : ℝ) * ((2 * N) ^ k) *
            ((Real.sqrt 3 / 2) ^ w * ((1 : ℝ) / 2) ^ (k - w))) *
            ((G.card : ℝ) * ((1 - δ) ^ w * (1 - 3 * δ) ^ (k - w))) := by ring
      _ ≤ scale * ((k.choose w : ℝ) * ((2 * N) ^ k) *
            ((Real.sqrt 3 / 2) ^ w * ((1 : ℝ) / 2) ^ (k - w))) *
            ∑ x ∈ G, ((1 - (rowMismatchCount H L x : ℝ) / N) ^ w *
              (1 - 3 * ((rowMismatchCount H L x : ℝ) / N)) ^ (k - w)) :=
          mul_le_mul_of_nonneg_left hjensen (by positivity)
  -- Subtract `Comp = univ \ indepCubeTuples n k`:
  let Ind := indepCubeTuples n k
  let Comp := (Finset.univ : Finset (Fin k → BoolCube n)) \ Ind
  have hInd_sub : Ind ⊆ Finset.univ := Finset.subset_univ _
  have hsplit_tuples :
      ∑ ys : Fin k → BoolCube n, ∑ eps : BoolCube k, z ys eps =
        (∑ α ∈ probeDomain n k, z α.1 α.2) +
          ∑ ys ∈ Comp, ∑ eps : BoolCube k, z ys eps := by
    have hu : (Finset.univ : Finset (Fin k → BoolCube n)) = Ind ∪ Comp := by
      ext ys
      simp only [Comp, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]
      exact iff_of_true trivial (em (ys ∈ Ind))
    have hd : Disjoint Ind Comp := Finset.disjoint_sdiff
    conv_lhs => rw [hu]
    rw [Finset.sum_union hd]
    congr 1
    unfold probeDomain
    rw [Finset.sum_product]
  have hcomp_le :
      ∑ ys ∈ Comp, ∑ eps : BoolCube k, z ys eps ≤
        (Comp.card : ℝ) * (2 : ℝ) ^ k * (k.choose w : ℝ) := by
    calc
      ∑ ys ∈ Comp, ∑ eps : BoolCube k, z ys eps
        ≤ ∑ _ys ∈ Comp, ∑ _eps : BoolCube k, (k.choose w : ℝ) :=
          Finset.sum_le_sum (fun ys _ => Finset.sum_le_sum (fun eps _ => hz_le_choose ys eps))
      _ = (Comp.card : ℝ) * (2 : ℝ) ^ k * (k.choose w : ℝ) := by
          simp [mul_assoc]
  have hComp_card_le : (Comp.card : ℝ) ≤ ((2 : ℝ) ^ k / N) * (N ^ k) := by
    have hcc : Comp.card = (Finset.univ : Finset (Fin k → BoolCube n)).card - Ind.card := by
      dsimp [Comp]
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hInd_sub, Finset.card_univ]
    have hle_card' : Ind.card ≤ (Finset.univ : Finset (Fin k → BoolCube n)).card :=
      Finset.card_le_card hInd_sub
    have huniv_card : ((Finset.univ : Finset (Fin k → BoolCube n)).card : ℝ) = N ^ k := by
      rw [Finset.card_univ, Fintype.card_pi_const, card_boolCube]
      simp [N]
    rw [hcc, Nat.cast_sub hle_card', huniv_card]
    exact nonIndep_tuples_card_le n k
  have hΩ_card : ((probeDomain n k).card : ℝ) = (Ind.card : ℝ) * (2 : ℝ) ^ k := by
    exact_mod_cast card_probeDomain n k
  have hInd_pos : (0 : ℝ) < Ind.card :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (indepCubeTuples_nonempty hkn))
  have hInd_le_Nk : (Ind.card : ℝ) ≤ N ^ k := by
    have hle := Finset.card_le_card hInd_sub
    have huniv : ((Finset.univ : Finset (Fin k → BoolCube n)).card : ℝ) = N ^ k := by simp [N]
    rw [← huniv]
    exact_mod_cast hle
  have hpow_k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hΩ_pos : (0 : ℝ) < (probeDomain n k).card := by rw [hΩ_card]; positivity
  rw [le_div_iff₀ hΩ_pos, hΩ_card]
  let S0 : ℝ :=
    γ * ((Real.sqrt 3 / 2) ^ w * ((1 : ℝ) / 2) ^ (k - w) *
      (1 - δ) ^ w * (1 - 3 * δ) ^ (k - w))
  change ((k.choose w : ℝ) * (S0 - (2 : ℝ) ^ k / N)) * ((Ind.card : ℝ) * (2 : ℝ) ^ k) ≤
    ∑ α ∈ probeDomain n k, z α.1 α.2
  have hmul_pow : (2 * N) ^ k = (2 : ℝ) ^ k * N ^ k := mul_pow 2 N k
  have hstep_one : (S0 - (2 : ℝ) ^ k / N) * N ^ k ≤ S0 * N ^ k - (Comp.card : ℝ) := by
    nlinarith only [hComp_card_le]
  have hstep_two : (S0 - (2 : ℝ) ^ k / N) * (Ind.card : ℝ) ≤ (S0 - (2 : ℝ) ^ k / N) * N ^ k :=
    mul_le_mul_of_nonneg_left hInd_le_Nk hsig0_nn
  have hchoose_nn : (0 : ℝ) ≤ (k.choose w : ℝ) := Nat.cast_nonneg _
  calc
    ((k.choose w : ℝ) * (S0 - (2 : ℝ) ^ k / N)) * ((Ind.card : ℝ) * (2 : ℝ) ^ k)
      = (k.choose w : ℝ) * (((S0 - (2 : ℝ) ^ k / N) * (Ind.card : ℝ)) * (2 : ℝ) ^ k) := by ring
    _ ≤ (k.choose w : ℝ) * ((S0 * N ^ k - (Comp.card : ℝ)) * (2 : ℝ) ^ k) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (le_trans hstep_two hstep_one) hpow_k_pos.le) hchoose_nn
    _ = (k.choose w : ℝ) * S0 * ((2 * N) ^ k) -
          (Comp.card : ℝ) * (2 : ℝ) ^ k * (k.choose w : ℝ) := by
        rw [hmul_pow]; ring
    _ ≤ (∑ ys : Fin k → BoolCube n, ∑ eps : BoolCube k, z ys eps) -
          (∑ ys ∈ Comp, ∑ eps : BoolCube k, z ys eps) :=
        sub_le_sub hfull_sum hcomp_le
    _ = ∑ α ∈ probeDomain n k, z α.1 α.2 := by linarith [hsplit_tuples]

/-! ## Section 3: Grassmannian Shell-Overlap Bound and Master Shell Even-Moment Criterion -/

/-- Exact Plancherel inner product between two degree-`w` Walsh–Fourier shell probe vectors. -/
theorem cInner_shellProbeVec_eq {n k : ℕ} (w : ℕ)
    (ys zs : Fin k → BoolCube n) (eps eps' : BoolCube k) :
    cInner (shellProbeVec w ys eps) (shellProbeVec w zs eps') =
      ∑ u ∈ weightShell k w, ∑ v ∈ weightShell k w,
        if tupleSpanVec ys u = tupleSpanVec zs v then
          cConj (shellUnitPhase eps u) * shellUnitPhase eps' v
        else 0 := by
  unfold cInner shellProbeVec
  simp_rw [cConj_finset_sum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro u _
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro v _
  have hfactor :
      (∑ x : BoolCube n,
          cConj (shellUnitPhase eps u * walshCharComplex (tupleSpanVec ys u) x) *
            (shellUnitPhase eps' v * walshCharComplex (tupleSpanVec zs v) x)) =
        (cConj (shellUnitPhase eps u) * shellUnitPhase eps' v) *
          cInner (walshCharComplex (tupleSpanVec ys u)) (walshCharComplex (tupleSpanVec zs v)) := by
    unfold cInner
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro x _
    rw [cConj_mul]
    ring
  rw [hfactor, cInner_walshCharComplex]
  split_ifs <;> ring

private theorem hammingWeight_cubeZero (k : ℕ) : hammingWeight (cubeZero k) = 0 := by
  unfold hammingWeight boolSupport cubeZero
  simp

/-- **Shell Intersection-Fiber Inner-Product Bound**:
Whenever `1 ≤ w`, `ys, zs ∈ indepCubeTuples n k`, and
`(tupleSpanFinset ys ∩ tupleSpanFinset zs).card ≤ 2 ^ t`,
`cSq ⟨shellProbeVec w ys eps, shellProbeVec w zs eps'⟩ ≤ (min (2 ^ t - 1) (k.choose w)) ^ 2`.
In particular, at `t = 0` (`|span(ys) ∩ span(zs)| = 1`), the inner product is identically zero. -/
theorem cSq_cInner_shellProbeVec_le_of_inter_card {n k w t : ℕ}
    (hw_pos : 1 ≤ w)
    {ys zs : Fin k → BoolCube n}
    (hys : ys ∈ indepCubeTuples n k) (hzs : zs ∈ indepCubeTuples n k)
    (eps eps' : BoolCube k)
    (hcard : (tupleSpanFinset ys ∩ tupleSpanFinset zs).card ≤ 2 ^ t) :
    cSq (cInner (shellProbeVec w ys eps) (shellProbeVec w zs eps')) ≤
      (((min (2 ^ t - 1) (k.choose w) : ℕ) : ℝ) ^ (2 : ℕ)) := by
  classical
  let W := tupleSpanFinset ys ∩ tupleSpanFinset zs
  have hW_sub : IsXorSubspace W :=
    isXorSubspace_inter (isXorSubspace_tupleSpanFinset ys) (isXorSubspace_tupleSpanFinset zs)
  have hinj_y : Function.Injective (tupleSpanVec ys) :=
    (mem_indepCubeTuples_iff_injective ys).mp hys
  have hinj_z : Function.Injective (tupleSpanVec zs) :=
    (mem_indepCubeTuples_iff_injective zs).mp hzs
  let D_y : Finset (BoolCube k) := (weightShell k w).filter (fun u => tupleSpanVec ys u ∈ W)
  let D_z : Finset (BoolCube k) := (weightShell k w).filter (fun v => tupleSpanVec zs v ∈ W)
  have hDy_min : D_y.card ≤ min (2 ^ t - 1) (k.choose w) := by
    refine le_min ?_ ?_
    · have himg : D_y.image (tupleSpanVec ys) ⊆ W.erase (cubeZero n) := by
        intro z hz
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
        obtain ⟨hu_sh, hu_W⟩ := Finset.mem_filter.mp hu
        have hu_wt : hammingWeight u = w := (Finset.mem_filter.mp hu_sh).2
        have hu_ne : u ≠ cubeZero k := by
          intro hEq
          rw [hEq, hammingWeight_cubeZero] at hu_wt
          omega
        have hvec_ne : tupleSpanVec ys u ≠ cubeZero n := by
          intro hEq
          rw [← tupleSpanVec_zero ys] at hEq
          exact hu_ne (hinj_y hEq)
        exact Finset.mem_erase.mpr ⟨hvec_ne, hu_W⟩
      rw [← Finset.card_image_of_injective D_y hinj_y]
      calc
        (D_y.image (tupleSpanVec ys)).card ≤ (W.erase (cubeZero n)).card :=
          Finset.card_le_card himg
        _ = W.card - 1 := Finset.card_erase_of_mem hW_sub.1
        _ ≤ 2 ^ t - 1 := Nat.sub_le_sub_right hcard 1
    · rw [← card_weightShell k w]
      exact Finset.card_le_card (Finset.filter_subset _ _)
  have hDz_min : D_z.card ≤ min (2 ^ t - 1) (k.choose w) := by
    refine le_min ?_ ?_
    · have himg : D_z.image (tupleSpanVec zs) ⊆ W.erase (cubeZero n) := by
        intro z hz
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hz
        obtain ⟨hv_sh, hv_W⟩ := Finset.mem_filter.mp hv
        have hv_wt : hammingWeight v = w := (Finset.mem_filter.mp hv_sh).2
        have hv_ne : v ≠ cubeZero k := by
          intro hEq
          rw [hEq, hammingWeight_cubeZero] at hv_wt
          omega
        have hvec_ne : tupleSpanVec zs v ≠ cubeZero n := by
          intro hEq
          rw [← tupleSpanVec_zero zs] at hEq
          exact hv_ne (hinj_z hEq)
        exact Finset.mem_erase.mpr ⟨hvec_ne, hv_W⟩
      rw [← Finset.card_image_of_injective D_z hinj_z]
      calc
        (D_z.image (tupleSpanVec zs)).card ≤ (W.erase (cubeZero n)).card :=
          Finset.card_le_card himg
        _ = W.card - 1 := Finset.card_erase_of_mem hW_sub.1
        _ ≤ 2 ^ t - 1 := Nat.sub_le_sub_right hcard 1
    · rw [← card_weightShell k w]
      exact Finset.card_le_card (Finset.filter_subset _ _)
  let F_y : BoolCube n → ℂ := fun z =>
    if z ∈ W then
      ∑ u ∈ (weightShell k w).filter (fun u => tupleSpanVec ys u = z), shellUnitPhase eps u
    else 0
  let F_z : BoolCube n → ℂ := fun z =>
    if z ∈ W then
      ∑ v ∈ (weightShell k w).filter (fun v => tupleSpanVec zs v = z), shellUnitPhase eps' v
    else 0
  have hIP_eq : cInner (shellProbeVec w ys eps) (shellProbeVec w zs eps') = cInner F_y F_z := by
    rw [cInner_shellProbeVec_eq]
    unfold cInner
    have hFy_conj : ∀ z : BoolCube n,
        cConj (F_y z) * F_z z =
          if z ∈ W then
            ∑ u ∈ (weightShell k w).filter (fun u => tupleSpanVec ys u = z),
              ∑ v ∈ (weightShell k w).filter (fun v => tupleSpanVec zs v = z),
                cConj (shellUnitPhase eps u) * shellUnitPhase eps' v
          else 0 := by
      intro z
      dsimp [F_y, F_z]
      by_cases hz : z ∈ W
      · simp only [hz, ↓reduceIte, cConj_finset_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun _ _ => Finset.mul_sum _ _ _)
      · simp [hz]
    simp_rw [hFy_conj]
    rw [← Finset.sum_filter]
    have hfw : (Finset.univ : Finset (BoolCube n)).filter (fun z => z ∈ W) = W := by
      ext z; simp
    rw [hfw]
    symm
    have hswap :
        (∑ u ∈ weightShell k w,
            ∑ z ∈ W,
              if tupleSpanVec ys u = z then
                ∑ v ∈ (weightShell k w).filter (fun v => tupleSpanVec zs v = z),
                  cConj (shellUnitPhase eps u) * shellUnitPhase eps' v
              else 0) =
          ∑ z ∈ W,
            ∑ u ∈ (weightShell k w).filter (fun u => tupleSpanVec ys u = z),
              ∑ v ∈ (weightShell k w).filter (fun v => tupleSpanVec zs v = z),
                cConj (shellUnitPhase eps u) * shellUnitPhase eps' v := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun z _ => (Finset.sum_filter _ _).symm)
    rw [← hswap]
    refine Finset.sum_congr rfl ?_
    intro u _
    by_cases huW : tupleSpanVec ys u ∈ W
    · rw [Finset.sum_ite_eq W (tupleSpanVec ys u)]
      simp only [huW, ↓reduceIte, Finset.sum_filter]
      refine Finset.sum_congr rfl ?_
      intro v _
      by_cases hEq : tupleSpanVec zs v = tupleSpanVec ys u
      · simp [hEq]
      · have hne : tupleSpanVec ys u ≠ tupleSpanVec zs v := fun h => hEq h.symm
        simp only [hEq, hne, ↓reduceIte]
    · have hzero_rhs :
          (∑ z ∈ W,
              if tupleSpanVec ys u = z then
                ∑ v ∈ (weightShell k w).filter (fun v => tupleSpanVec zs v = z),
                  cConj (shellUnitPhase eps u) * shellUnitPhase eps' v
              else 0) = 0 := by
        refine Finset.sum_eq_zero (fun z hz => ?_)
        have hne : tupleSpanVec ys u ≠ z := fun h => huW (h ▸ hz)
        simp [hne]
      rw [hzero_rhs]
      symm
      refine Finset.sum_eq_zero (fun v _ => ?_)
      have hne : tupleSpanVec ys u ≠ tupleSpanVec zs v := by
        intro hEq
        apply huW
        exact Finset.mem_inter.mpr
          ⟨Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩,
           Finset.mem_image.mpr ⟨v, Finset.mem_univ v, hEq.symm⟩⟩
      simp only [hne, ↓reduceIte]
  have hnorm_Fy : cNormSqVec F_y = (D_y.card : ℝ) := by
    unfold cNormSqVec
    have hterm : ∀ z : BoolCube n,
        cSq (F_y z) =
          if z ∈ W then
            ∑ _u ∈ (weightShell k w).filter (fun u => tupleSpanVec ys u = z), (1 : ℝ)
          else 0 := by
      intro z
      dsimp [F_y]
      by_cases hz : z ∈ W
      · simp only [hz, ↓reduceIte]
        have hsub : ((weightShell k w).filter (fun u => tupleSpanVec ys u = z)).card ≤ 1 := by
          rw [Finset.card_le_one]
          intro u₁ hu₁ u₂ hu₂
          exact hinj_y ((Finset.mem_filter.mp hu₁).2.trans (Finset.mem_filter.mp hu₂).2.symm)
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hsub with h0 | h1
        · rw [Finset.card_eq_zero.mp h0]; unfold cSq; simp
        · obtain ⟨u₀, hu₀⟩ := Finset.card_eq_one.mp h1
          rw [hu₀, Finset.sum_singleton, Finset.sum_singleton, cSq_shellUnitPhase]
      · simp [hz, cSq]
    simp_rw [hterm]
    rw [← Finset.sum_filter]
    have hfw : (Finset.univ : Finset (BoolCube n)).filter (fun z => z ∈ W) = W := by ext z; simp
    rw [hfw]
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    dsimp [D_y]
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [Finset.sum_ite_eq W (tupleSpanVec ys u)]
    by_cases hu : tupleSpanVec ys u ∈ W <;> simp [hu]
  have hnorm_Fz : cNormSqVec F_z = (D_z.card : ℝ) := by
    unfold cNormSqVec
    have hterm : ∀ z : BoolCube n,
        cSq (F_z z) =
          if z ∈ W then
            ∑ _v ∈ (weightShell k w).filter (fun v => tupleSpanVec zs v = z), (1 : ℝ)
          else 0 := by
      intro z
      dsimp [F_z]
      by_cases hz : z ∈ W
      · simp only [hz, ↓reduceIte]
        have hsub : ((weightShell k w).filter (fun v => tupleSpanVec zs v = z)).card ≤ 1 := by
          rw [Finset.card_le_one]
          intro v₁ hv₁ v₂ hv₂
          exact hinj_z ((Finset.mem_filter.mp hv₁).2.trans (Finset.mem_filter.mp hv₂).2.symm)
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hsub with h0 | h1
        · rw [Finset.card_eq_zero.mp h0]; unfold cSq; simp
        · obtain ⟨v₀, hv₀⟩ := Finset.card_eq_one.mp h1
          rw [hv₀, Finset.sum_singleton, Finset.sum_singleton, cSq_shellUnitPhase]
      · simp [hz, cSq]
    simp_rw [hterm]
    rw [← Finset.sum_filter]
    have hfw : (Finset.univ : Finset (BoolCube n)).filter (fun z => z ∈ W) = W := by ext z; simp
    rw [hfw]
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    dsimp [D_z]
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [Finset.sum_ite_eq W (tupleSpanVec zs v)]
    by_cases hv : tupleSpanVec zs v ∈ W <;> simp [hv]
  rw [hIP_eq]
  have hDy_r : (D_y.card : ℝ) ≤ ((min (2 ^ t - 1) (k.choose w) : ℕ) : ℝ) := by
    exact_mod_cast hDy_min
  have hDz_r : (D_z.card : ℝ) ≤ ((min (2 ^ t - 1) (k.choose w) : ℕ) : ℝ) := by
    exact_mod_cast hDz_min
  calc
    cSq (cInner F_y F_z) ≤ cNormSqVec F_y * cNormSqVec F_z := cInner_cauchy_schwarz F_y F_z
    _ = (D_y.card : ℝ) * (D_z.card : ℝ) := by rw [hnorm_Fy, hnorm_Fz]
    _ ≤ ((min (2 ^ t - 1) (k.choose w) : ℕ) : ℝ) *
          ((min (2 ^ t - 1) (k.choose w) : ℕ) : ℝ) :=
        mul_le_mul hDy_r hDz_r (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    _ = (((min (2 ^ t - 1) (k.choose w) : ℕ) : ℝ) ^ (2 : ℕ)) := (sq _).symm

/-- **Grassmannian Shell Even-Moment Overlap Bound**:
For `1 ≤ w`, `2 * k ≤ n`, `1 ≤ m`, and `α ∈ probeDomain n k`,
`𝔼_{β ∈ probeDomain n k} [(cSq ⟨shellProbeVec w α, shellProbeVec w β⟩) ^ m] ≤
∑ t ∈ Finset.Ico 1 (k + 1), (1 / 2) ^ ((n - 2 * k) * t) * (min (2 ^ t - 1) (k.choose w)) ^ (2 * m)`. -/
theorem shell_probe_overlap_even_moment_sum_le {n k w m : ℕ}
    (hw_pos : 1 ≤ w) (h2kn : 2 * k ≤ n) (hm_pos : 1 ≤ m)
    {α : (Fin k → BoolCube n) × BoolCube k} (hα : α ∈ probeDomain n k) :
    let p : (Fin k → BoolCube n) × BoolCube k → (BoolCube n → ℂ) :=
      fun γ => shellProbeVec w γ.1 γ.2
    (∑ β ∈ probeDomain n k, (cSq (cInner (p α) (p β))) ^ m) / ((probeDomain n k).card : ℝ) ≤
      ∑ t ∈ Finset.Ico 1 (k + 1),
        ((1 / 2 : ℝ) ^ ((n - 2 * k) * t)) *
          (((min (2 ^ t - 1) (k.choose w) : ℕ) : ℝ) ^ (2 * m)) := by
  intro p
  classical
  have hkn : k ≤ n := by omega
  have hys : α.1 ∈ indepCubeTuples n k := (Finset.mem_product.mp hα).1
  let Ind := indepCubeTuples n k
  have hInd_pos : (0 : ℝ) < Ind.card :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (indepCubeTuples_nonempty hkn))
  have hΩ_card : ((probeDomain n k).card : ℝ) = (Ind.card : ℝ) * (2 : ℝ) ^ k := by
    exact_mod_cast card_probeDomain n k
  have hpow_k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  let Fiber : ℕ → Finset (Fin k → BoolCube n) :=
    fun t => Ind.filter (fun zs => (tupleSpanFinset α.1 ∩ tupleSpanFinset zs).card = 2 ^ t)
  have hcover_Ind : Ind = (Finset.range (k + 1)).biUnion Fiber := by
    ext zs
    simp only [Finset.mem_biUnion, Finset.mem_range, Fiber, Finset.mem_filter]
    constructor
    · intro hzs
      let W := tupleSpanFinset α.1 ∩ tupleSpanFinset zs
      have hW_sub : IsXorSubspace W :=
        isXorSubspace_inter (isXorSubspace_tupleSpanFinset α.1) (isXorSubspace_tupleSpanFinset zs)
      have hW_ne : W.Nonempty := ⟨cubeZero n, hW_sub.1⟩
      have hW_le : W.card ≤ 2 ^ k := by
        have hys_card : (tupleSpanFinset α.1).card = 2 ^ k := (Finset.mem_filter.mp hys).2
        rw [← hys_card]
        exact Finset.card_le_card Finset.inter_subset_left
      obtain ⟨t, _, hEq⟩ := exists_card_eq_two_pow_of_threeXorClosed hW_ne
        (isThreeXorClosed_of_isXorSubspace hW_sub)
      have htk : t < k + 1 := by
        rw [hEq] at hW_le
        have : t ≤ k := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hW_le
        omega
      exact ⟨t, htk, hzs, hEq⟩
    · rintro ⟨_, _, hzs, _⟩
      exact hzs
  have hdisj_Fiber : (Finset.range (k + 1) : Set ℕ).PairwiseDisjoint Fiber := by
    intro t₁ _ t₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro zs h₁ h₂
    have heq : 2 ^ t₁ = 2 ^ t₂ :=
      (Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2
    exact hne (Nat.pow_right_injective (by norm_num : 2 ≤ 2) heq)
  rw [hΩ_card]
  unfold probeDomain
  rw [Finset.sum_product]
  have hsum_split :
      ∑ zs ∈ Ind, ∑ eps' : BoolCube k, (cSq (cInner (p α) (p (zs, eps')))) ^ m =
        ∑ t ∈ Finset.range (k + 1),
          ∑ zs ∈ Fiber t, ∑ eps' : BoolCube k, (cSq (cInner (p α) (p (zs, eps')))) ^ m := by
    conv_lhs => rw [hcover_Ind]
    exact Finset.sum_biUnion hdisj_Fiber
  rw [hsum_split, Finset.sum_div]
  have hbound_range :
      ∑ t ∈ Finset.range (k + 1),
          (∑ zs ∈ Fiber t, ∑ eps' : BoolCube k, (cSq (cInner (p α) (p (zs, eps')))) ^ m) /
            ((Ind.card : ℝ) * (2 : ℝ) ^ k) ≤
        ∑ t ∈ Finset.range (k + 1),
          ((1 / 2 : ℝ) ^ ((n - 2 * k) * t)) *
            (((min (2 ^ t - 1) (k.choose w) : ℕ) : ℝ) ^ (2 * m)) := by
    refine Finset.sum_le_sum ?_
    intro t ht
    have htk : t ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    have hterm_le : ∀ zs ∈ Fiber t, ∀ eps' : BoolCube k,
        (cSq (cInner (p α) (p (zs, eps')))) ^ m ≤
          (((min (2 ^ t - 1) (k.choose w) : ℕ) : ℝ) ^ (2 * m)) := by
      intro zs hzs eps'
      obtain ⟨hzs_ind, hcard_eq⟩ := Finset.mem_filter.mp hzs
      have hbase := cSq_cInner_shellProbeVec_le_of_inter_card hw_pos hys hzs_ind α.2 eps'
        (le_of_eq hcard_eq)
      have hpow := pow_le_pow_left₀ (cSq_nonneg _) hbase m
      rwa [← pow_mul] at hpow
    have hFiber_card : ((Fiber t).card : ℝ) ≤
        ((1 / 2 : ℝ) ^ ((n - 2 * k) * t)) * (Ind.card : ℝ) := by
      have hsub : Fiber t ⊆ Ind.filter
          (fun zs => 2 ^ t ≤ (tupleSpanFinset α.1 ∩ tupleSpanFinset zs).card) := by
        intro zs hzs
        obtain ⟨hzs_ind, hEq⟩ := Finset.mem_filter.mp hzs
        exact Finset.mem_filter.mpr ⟨hzs_ind, le_of_eq hEq.symm⟩
      exact le_trans (by exact_mod_cast Finset.card_le_card hsub)
        (grassmann_intersection_tail_le htk h2kn hys)
    calc
      (∑ zs ∈ Fiber t, ∑ eps' : BoolCube k, (cSq (cInner (p α) (p (zs, eps')))) ^ m) /
          ((Ind.card : ℝ) * (2 : ℝ) ^ k)
        ≤ (∑ _zs ∈ Fiber t, ∑ _eps' : BoolCube k,
            (((min (2 ^ t - 1) (k.choose w) : ℕ) : ℝ) ^ (2 * m))) /
            ((Ind.card : ℝ) * (2 : ℝ) ^ k) :=
          div_le_div_of_nonneg_right
            (Finset.sum_le_sum (fun zs hzs => Finset.sum_le_sum (fun eps' _ => hterm_le zs hzs eps')))
            (mul_nonneg hInd_pos.le hpow_k_pos.le)
      _ = (((Fiber t).card : ℝ) / (Ind.card : ℝ)) *
            (((min (2 ^ t - 1) (k.choose w) : ℕ) : ℝ) ^ (2 * m)) := by
          have hsum_const : ∀ (γ : Type) (S : Finset γ) (c : ℝ),
              (∑ _x ∈ S, c) = (S.card : ℝ) * c := by
            intro γ S c
            rw [Finset.sum_const, nsmul_eq_mul]
          rw [hsum_const (Fin k → BoolCube n) (Fiber t), hsum_const (BoolCube k) Finset.univ,
            Finset.card_univ, card_boolCube, Nat.cast_pow, Nat.cast_ofNat]
          have hcancel : ∀ a b c d : ℝ, d ≠ 0 → (a * (d * c)) / (b * d) = (a / b) * c :=
            fun a b c d hd => by field_simp [hd]
          exact hcancel _ _ _ _ (ne_of_gt hpow_k_pos)
      _ ≤ ((1 / 2 : ℝ) ^ ((n - 2 * k) * t)) *
            (((min (2 ^ t - 1) (k.choose w) : ℕ) : ℝ) ^ (2 * m)) :=
          mul_le_mul_of_nonneg_right ((div_le_iff₀ hInd_pos).mpr hFiber_card) (by positivity)
  refine le_trans hbound_range (le_of_eq ?_)
  rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos k)]
  have h2m_ne : 2 * m ≠ 0 := by omega
  simp [zero_pow h2m_ne]

/-- At any balanced moment `2 * m + 1 ≤ g`, the Grassmannian shell-overlap sum is strictly `< 1`. -/
theorem shell_overlap_sum_lt_one (k w g m : ℕ) (h2mg : 2 * m + 1 ≤ g) :
    ∑ t ∈ Finset.Ico 1 (k + 1),
      ((1 / 2 : ℝ) ^ (g * t)) * (((min (2 ^ t - 1) (k.choose w) : ℕ) : ℝ) ^ (2 * m)) < 1 := by
  have hper : ∀ t ∈ Finset.Ico 1 (k + 1),
      ((1 / 2 : ℝ) ^ (g * t)) * (((min (2 ^ t - 1) (k.choose w) : ℕ) : ℝ) ^ (2 * m)) ≤
        ((1 / 2 : ℝ) ^ t) := by
    intro t ht
    have ht_pos : 1 ≤ t := (Finset.mem_Ico.mp ht).1
    have hmin_le : ((min (2 ^ t - 1) (k.choose w) : ℕ) : ℝ) ≤ (2 : ℝ) ^ t := by
      have hnat : min (2 ^ t - 1) (k.choose w) ≤ 2 ^ t :=
        le_trans (min_le_left _ _) (Nat.sub_le _ _)
      exact_mod_cast hnat
    have hpow_le : (((min (2 ^ t - 1) (k.choose w) : ℕ) : ℝ) ^ (2 * m)) ≤ (2 : ℝ) ^ (2 * m * t) := by
      calc
        (((min (2 ^ t - 1) (k.choose w) : ℕ) : ℝ) ^ (2 * m))
          ≤ ((2 : ℝ) ^ t) ^ (2 * m) := pow_le_pow_left₀ (Nat.cast_nonneg _) hmin_le (2 * m)
        _ = (2 : ℝ) ^ (2 * m * t) := by rw [← pow_mul, mul_comm t (2 * m)]
    have hg_split : g * t = (g - 2 * m) * t + 2 * m * t := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : 2 * m ≤ g)]
    have hexp_ge : t ≤ (g - 2 * m) * t := by
      have : 1 ≤ g - 2 * m := by omega
      nlinarith only [this, ht_pos]
    calc
      ((1 / 2 : ℝ) ^ (g * t)) * (((min (2 ^ t - 1) (k.choose w) : ℕ) : ℝ) ^ (2 * m))
        ≤ ((1 / 2 : ℝ) ^ (g * t)) * ((2 : ℝ) ^ (2 * m * t)) :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = ((1 / 2 : ℝ) ^ ((g - 2 * m) * t)) := by
          rw [hg_split, pow_add, one_div_pow, one_div_pow]
          have h2pos : (2 : ℝ) ^ (2 * m * t) ≠ 0 := by positivity
          field_simp [h2pos]
      _ ≤ ((1 / 2 : ℝ) ^ t) := pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp_ge
  have hgeom_eq : ∀ len : ℕ,
      ∑ t ∈ Finset.Ico 1 (len + 1), ((1 / 2 : ℝ) ^ t) = 1 - ((1 / 2 : ℝ) ^ len) := by
    intro len
    induction len with
    | zero => simp
    | succ len' ih =>
        rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ len' + 1), ih, pow_succ]
        ring
  have hhalf_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
  calc
    ∑ t ∈ Finset.Ico 1 (k + 1),
        ((1 / 2 : ℝ) ^ (g * t)) * (((min (2 ^ t - 1) (k.choose w) : ℕ) : ℝ) ^ (2 * m))
      ≤ ∑ t ∈ Finset.Ico 1 (k + 1), ((1 / 2 : ℝ) ^ t) := Finset.sum_le_sum hper
    _ = 1 - ((1 / 2 : ℝ) ^ k) := hgeom_eq k
    _ < 1 := by linarith

/-- **Master Shell Even-Moment Contradiction Criterion for Walsh–Hadamard Ternary Rigidity**:
Given `1 ≤ w ≤ k`, `4 * w ≤ 3 * k`, `2 * k ≤ n`, `1 ≤ m`, any `δ < 1 / 3` with
`(s_err : ℝ) ≤ δ * 2 ^ (2 * n)`, any `γ ≥ 0` with `γ ^ 2 ≤ 1 - 3 * δ`, and any `sig ≥ 0` bounded
above by the degree-`w` shell signal expectation, if
`3 ^ r * ∑_{t = 1}^k (1 / 2) ^ ((n - 2 * k) * t) * (min (2 ^ t - 1) (k.choose w)) ^ (2 * m) < sig ^ (4 * m)`,
then `s_err < matrixRigidity (walshHadamard (ZMod 3) n) r`. -/
theorem lt_walshHadamard_ternary_rigidity_of_shell_even_moment
    {n k w m r s_err : ℕ}
    (hw_pos : 1 ≤ w) (hwk : w ≤ k) (h4w : 4 * w ≤ 3 * k) (h2kn : 2 * k ≤ n) (hm_pos : 1 ≤ m)
    {δ γ sig : ℝ}
    (hδ_lt : δ < 1 / 3)
    (hs_err : (s_err : ℝ) ≤ δ * (2 : ℝ) ^ (2 * n))
    (hγ_nn : 0 ≤ γ) (hγ_sq : γ ^ (2 : ℕ) ≤ 1 - 3 * δ)
    (hsig_nn : 0 ≤ sig)
    (hsig_le :
      sig ≤ (k.choose w : ℝ) *
        (γ * ((Real.sqrt 3 / 2) ^ w * ((1 : ℝ) / 2) ^ (k - w) *
          (1 - δ) ^ w * (1 - 3 * δ) ^ (k - w)) - (2 : ℝ) ^ k / (2 : ℝ) ^ n))
    (hstrict :
      ((3 : ℝ) ^ r) *
        (∑ t ∈ Finset.Ico 1 (k + 1),
          ((1 / 2 : ℝ) ^ ((n - 2 * k) * t)) *
            (((min (2 ^ t - 1) (k.choose w) : ℕ) : ℝ) ^ (2 * m))) <
        sig ^ (4 * m)) :
    s_err < matrixRigidity (walshHadamard (ZMod 3) n) r := by
  classical
  rw [lt_matrixRigidity_iff]
  intro L hr
  by_contra hnot_lt
  have hmis_le : matrixMismatchCard (walshHadamard (ZMod 3) n) L ≤ s_err :=
    Nat.le_of_not_lt hnot_lt
  have hkn : k ≤ n := by omega
  let H := walshHadamard (ZMod 3) n
  have hmis_real : (matrixMismatchCard H L : ℝ) ≤ δ * (2 : ℝ) ^ (2 * n) :=
    le_trans (by exact_mod_cast hmis_le) hs_err
  obtain ⟨_, hG_ne, _⟩ := goodRows_card_and_sum_bounds H L hδ_lt hmis_real
  have hchoose_pos : (0 : ℝ) < (k.choose w : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hwk)
  have hsig0_nn :
      0 ≤ γ * ((Real.sqrt 3 / 2) ^ w * ((1 : ℝ) / 2) ^ (k - w) *
            (1 - δ) ^ w * (1 - 3 * δ) ^ (k - w)) - (2 : ℝ) ^ k / (2 : ℝ) ^ n := by
    have hmul_nn :
        0 ≤ (k.choose w : ℝ) *
          (γ * ((Real.sqrt 3 / 2) ^ w * ((1 : ℝ) / 2) ^ (k - w) *
            (1 - δ) ^ w * (1 - 3 * δ) ^ (k - w)) - (2 : ℝ) ^ k / (2 : ℝ) ^ n) :=
      le_trans hsig_nn hsig_le
    nlinarith only [hmul_nn, hchoose_pos]
  let G := goodRows H L
  let p : (Fin k → BoolCube n) × BoolCube k → (BoolCube n → ℂ) :=
    fun α => shellProbeVec w α.1 α.2
  let q : (Fin k → BoolCube n) × BoolCube k → (BoolCube n → ℂ) :=
    fun α => goodRowEncode G (L.mulVec (probeVec α.1 α.2))
  have hsig_exp :
      sig ≤ (∑ α ∈ probeDomain n k, (cInner (q α) (p α)).re) / ((probeDomain n k).card : ℝ) :=
    le_trans hsig_le
      (shell_probe_signal_real_expectation_ge hwk hkn h4w L hδ_lt hmis_real hγ_nn hγ_sq hsig0_nn)
  have hΩ_ne : (probeDomain n k).Nonempty := probeDomain_nonempty hkn
  have hΩ_pos : (0 : ℝ) < (probeDomain n k).card :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr hΩ_ne)
  have hfew := fewOutputs_even_moment_bound (probeDomain n k) hΩ_ne p q
    (fun α _ => cNormSqVec_goodRowEncode hG_ne _)
    (M := 3 ^ r) (card_image_goodRowEncode_probe_le G hr)
    m hsig_nn hsig_exp
  let Bsum := ∑ t ∈ Finset.Ico 1 (k + 1),
    ((1 / 2 : ℝ) ^ ((n - 2 * k) * t)) *
      (((min (2 ^ t - 1) (k.choose w) : ℕ) : ℝ) ^ (2 * m))
  have hov_double :
      (∑ α ∈ probeDomain n k, ∑ β ∈ probeDomain n k, (cSq (cInner (p α) (p β))) ^ m) /
          (((probeDomain n k).card : ℝ) ^ (2 : ℕ)) ≤ Bsum := by
    have hper_α : ∀ α ∈ probeDomain n k,
        ∑ β ∈ probeDomain n k, (cSq (cInner (p α) (p β))) ^ m ≤
          Bsum * ((probeDomain n k).card : ℝ) := by
      intro α hα
      have hov := shell_probe_overlap_even_moment_sum_le hw_pos h2kn hm_pos hα
      rwa [div_le_iff₀ hΩ_pos] at hov
    rw [div_le_iff₀ (by positivity)]
    calc
      ∑ α ∈ probeDomain n k, ∑ β ∈ probeDomain n k, (cSq (cInner (p α) (p β))) ^ m
        ≤ ∑ _α ∈ probeDomain n k, Bsum * ((probeDomain n k).card : ℝ) :=
          Finset.sum_le_sum hper_α
      _ = Bsum * (((probeDomain n k).card : ℝ) ^ (2 : ℕ)) := by
          simp only [Finset.sum_const, nsmul_eq_mul]
          ring
  have hcast3 : ((3 ^ r : ℕ) : ℝ) = (3 : ℝ) ^ r := by rw [Nat.cast_pow, Nat.cast_ofNat]
  rw [hcast3] at hfew
  have hcomb : sig ^ (4 * m) ≤ ((3 : ℝ) ^ r) * Bsum :=
    le_trans hfew (mul_le_mul_of_nonneg_left hov_double (by positivity))
  linarith

/-! ## Section 4: Shannon-Mode Binomial Lower Bound and Uniform Asymptotic Shell Certificate -/

private theorem succ_mul_choose_succ_eq :
    ∀ (K j : ℕ), j < K → (j + 1) * K.choose (j + 1) = (K - j) * K.choose j
  | 0, _, hj => absurd hj (Nat.not_lt_zero _)
  | K + 1, 0, _ => by simp
  | K + 1, j + 1, hj => by
      have hjK : j < K := Nat.lt_of_succ_lt_succ hj
      have ih1 := succ_mul_choose_succ_eq K j hjK
      have hsub : K + 1 - (j + 1) = K - j := Nat.succ_sub_succ K j
      rw [hsub]
      by_cases hj1 : j + 1 < K
      · have ih2 := succ_mul_choose_succ_eq K (j + 1) hj1
        rw [Nat.choose_succ_succ K (j + 1), Nat.choose_succ_succ K j, mul_add, mul_add, ih2, ← ih1]
        zify [hjK.le, hj1.le]
        ring
      · have hEq : j + 1 = K := by omega
        subst hEq
        rw [Nat.choose_self, Nat.choose_succ_self_right]
        have hsub1 : j + 1 - j = 1 := by omega
        rw [hsub1]
        ring

/-- **Elementary Shannon-Mode Binomial Lower Bound**:
For any `w0 ≤ k0` and any block count `s : ℕ`, the central binomial term `j = s * w0` maximizes
`((s * k0).choose j) * w0 ^ j * (k0 - w0) ^ (s * k0 - j)` over all `0 ≤ j ≤ s * k0`, yielding
`k0 ^ (s * k0) ≤ (s * k0 + 1) * ((s * k0).choose (s * w0)) * w0 ^ (s * w0) * (k0 - w0) ^ (s * (k0 - w0))`
in pure `ℕ` arithmetic without Stirling's approximation. -/
theorem shannon_mode_choose_ge {k0 w0 : ℕ} (hw : w0 ≤ k0) (s : ℕ) :
    k0 ^ (s * k0) ≤
      (s * k0 + 1) * ((s * k0).choose (s * w0)) *
        (w0 ^ (s * w0)) * ((k0 - w0) ^ (s * (k0 - w0))) := by
  let K := s * k0
  let W := s * w0
  have hWK : W ≤ K := Nat.mul_le_mul_left s hw
  have hK_sub_W : K - W = s * (k0 - w0) := (Nat.mul_sub_left_distrib s k0 w0).symm
  let term : ℕ → ℕ := fun j => K.choose j * (w0 ^ j) * ((k0 - w0) ^ (K - j))
  -- Step ratios below and above the mode `W = s * w0`:
  have hstep_up : ∀ j : ℕ, j < W → term j ≤ term (j + 1) := by
    intro j hjW
    have hjK : j < K := lt_of_lt_of_le hjW hWK
    have hK_sub : K - j = (K - (j + 1)) + 1 := by omega
    let C := K.choose j * (w0 ^ j) * ((k0 - w0) ^ (K - (j + 1)))
    have h_lhs : (j + 1) * term j = ((j + 1) * (k0 - w0)) * C := by
      dsimp [term, C]
      rw [hK_sub, pow_succ']
      ring
    have h_rhs : (j + 1) * term (j + 1) = ((K - j) * w0) * C := by
      dsimp [term, C]
      calc
        (j + 1) * (K.choose (j + 1) * w0 ^ (j + 1) * (k0 - w0) ^ (K - (j + 1)))
          = ((j + 1) * K.choose (j + 1)) * w0 ^ (j + 1) * (k0 - w0) ^ (K - (j + 1)) := by ring
        _ = ((K - j) * K.choose j) * w0 ^ (j + 1) * (k0 - w0) ^ (K - (j + 1)) := by
            rw [succ_mul_choose_succ_eq K j hjK]
        _ = ((K - j) * w0) * (K.choose j * w0 ^ j * (k0 - w0) ^ (K - (j + 1))) := by
            rw [pow_succ]; ring
    have hcoef : (j + 1) * (k0 - w0) ≤ (K - j) * w0 := by
      have hj1 : j + 1 ≤ s * w0 := hjW
      have hKj : s * (k0 - w0) ≤ K - j := by
        rw [← hK_sub_W]
        omega
      calc
        (j + 1) * (k0 - w0) ≤ (s * w0) * (k0 - w0) := Nat.mul_le_mul_right _ hj1
        _ = (s * (k0 - w0)) * w0 := by ring
        _ ≤ (K - j) * w0 := Nat.mul_le_mul_right _ hKj
    have hmul : (j + 1) * term j ≤ (j + 1) * term (j + 1) := by
      rw [h_lhs, h_rhs]
      exact Nat.mul_le_mul_right C hcoef
    exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos j)
  have hstep_down : ∀ j : ℕ, W ≤ j → j < K → term (j + 1) ≤ term j := by
    intro j hWj hjK
    have hK_sub : K - j = (K - (j + 1)) + 1 := by omega
    let C := K.choose j * (w0 ^ j) * ((k0 - w0) ^ (K - (j + 1)))
    have h_lhs : (j + 1) * term (j + 1) = ((K - j) * w0) * C := by
      dsimp [term, C]
      calc
        (j + 1) * (K.choose (j + 1) * w0 ^ (j + 1) * (k0 - w0) ^ (K - (j + 1)))
          = ((j + 1) * K.choose (j + 1)) * w0 ^ (j + 1) * (k0 - w0) ^ (K - (j + 1)) := by ring
        _ = ((K - j) * K.choose j) * w0 ^ (j + 1) * (k0 - w0) ^ (K - (j + 1)) := by
            rw [succ_mul_choose_succ_eq K j hjK]
        _ = ((K - j) * w0) * (K.choose j * w0 ^ j * (k0 - w0) ^ (K - (j + 1))) := by
            rw [pow_succ]; ring
    have h_rhs : (j + 1) * term j = ((j + 1) * (k0 - w0)) * C := by
      dsimp [term, C]
      rw [hK_sub, pow_succ']
      ring
    have hcoef : (K - j) * w0 ≤ (j + 1) * (k0 - w0) := by
      have hKj : K - j ≤ s * (k0 - w0) := by
        rw [← hK_sub_W]
        omega
      have hj1 : s * w0 ≤ j + 1 := le_trans hWj (Nat.le_succ j)
      calc
        (K - j) * w0 ≤ (s * (k0 - w0)) * w0 := Nat.mul_le_mul_right _ hKj
        _ = (s * w0) * (k0 - w0) := by ring
        _ ≤ (j + 1) * (k0 - w0) := Nat.mul_le_mul_right _ hj1
    have hmul : (j + 1) * term (j + 1) ≤ (j + 1) * term j := by
      rw [h_lhs, h_rhs]
      exact Nat.mul_le_mul_right C hcoef
    exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos j)
  have hle_left : ∀ d : ℕ, d ≤ W → term (W - d) ≤ term W := by
    intro d hd
    induction d with
    | zero => simp
    | succ d' ih =>
        have hd'_lt : d' < W := Nat.lt_of_succ_le hd
        have hsub_eq : W - d' = (W - (d' + 1)) + 1 := by omega
        have hup := hstep_up (W - (d' + 1)) (by omega)
        rw [← hsub_eq] at hup
        exact le_trans hup (ih hd'_lt.le)
  have hle_right : ∀ d : ℕ, W + d ≤ K → term (W + d) ≤ term W := by
    intro d hd
    induction d with
    | zero => simp
    | succ d' ih =>
        have hWd'_lt : W + d' < K := by omega
        have hdn := hstep_down (W + d') (Nat.le_add_right W d') hWd'_lt
        exact le_trans hdn (ih hWd'_lt.le)
  have hall_le : ∀ j ∈ Finset.range (K + 1), term j ≤ term W := by
    intro j hj
    have hjK : j ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    by_cases hjW : j ≤ W
    · have hEq : W - (W - j) = j := Nat.sub_sub_self hjW
      rw [← hEq]
      exact hle_left (W - j) (Nat.sub_le W j)
    · have hWj : W ≤ j := by omega
      have hEq : W + (j - W) = j := Nat.add_sub_of_le hWj
      rw [← hEq]
      exact hle_right (j - W) (by omega)
  have hbinom : k0 ^ K = ∑ j ∈ Finset.range (K + 1), term j := by
    have hadd : w0 + (k0 - w0) = k0 := Nat.add_sub_of_le hw
    conv_lhs => rw [← hadd, add_pow]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    dsimp [term]
    ring
  calc
    k0 ^ (s * k0) = ∑ j ∈ Finset.range (K + 1), term j := hbinom
    _ ≤ ∑ _j ∈ Finset.range (K + 1), term W := Finset.sum_le_sum hall_le
    _ = (K + 1) * term W := by simp
    _ = (s * k0 + 1) * ((s * k0).choose (s * w0)) *
          (w0 ^ (s * w0)) * ((k0 - w0) ^ (s * (k0 - w0))) := by
        dsimp [term, K, W]
        rw [hK_sub_W]
        ring

private theorem poly_prefactor_sq_le_pow {k0 s_min : ℕ} (hs_pos : 1 ≤ s_min)
    {D U : ℝ} (hD_pos : 0 < D)
    (hstep_U : (((s_min + 1 : ℕ) : ℝ) / (s_min : ℝ)) ^ (2 : ℕ) ≤ U)
    (hbase_U : (((s_min * k0 + 1 : ℕ) : ℝ) / D) ^ (2 : ℕ) ≤ U ^ s_min) :
    ∀ s : ℕ, s_min ≤ s → ((((s * k0 + 1 : ℕ) : ℝ) / D) ^ (2 : ℕ)) ≤ U ^ s := by
  have hsm_pos : (0 : ℝ) < (s_min : ℝ) := Nat.cast_pos.mpr hs_pos
  intro s hs
  induction hs with
  | refl => exact hbase_U
  | @step s' hs' ih =>
      have hlin_nat : s_min * ((s' + 1) * k0 + 1) ≤ (s_min + 1) * (s' * k0 + 1) := by
        have hmk : s_min * k0 ≤ s' * k0 := Nat.mul_le_mul_right k0 hs'
        nlinarith only [hmk]
      have hlin_real :
          (((s' + 1) * k0 + 1 : ℕ) : ℝ) ≤
            (((s_min + 1 : ℕ) : ℝ) / (s_min : ℝ)) * (((s' * k0 + 1 : ℕ) : ℝ)) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hsm_pos, mul_comm]
        exact_mod_cast hlin_nat
      have hdiv_le :
          ((((s' + 1) * k0 + 1 : ℕ) : ℝ) / D) ≤
            (((s_min + 1 : ℕ) : ℝ) / (s_min : ℝ)) * ((((s' * k0 + 1 : ℕ) : ℝ) / D)) := by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right hlin_real hD_pos.le
      have hsq_le :
          ((((s' + 1) * k0 + 1 : ℕ) : ℝ) / D) ^ (2 : ℕ) ≤
            ((((s_min + 1 : ℕ) : ℝ) / (s_min : ℝ)) ^ (2 : ℕ)) *
              (((((s' * k0 + 1 : ℕ) : ℝ) / D)) ^ (2 : ℕ)) := by
        calc
          ((((s' + 1) * k0 + 1 : ℕ) : ℝ) / D) ^ (2 : ℕ)
            ≤ ((((s_min + 1 : ℕ) : ℝ) / (s_min : ℝ)) *
                ((((s' * k0 + 1 : ℕ) : ℝ) / D))) ^ (2 : ℕ) :=
              pow_le_pow_left₀ (by positivity) hdiv_le 2
          _ = _ := mul_pow _ _ 2
      have hpow_U : U ^ (s' + 1) = U * (U ^ s') := by rw [pow_succ]; ring
      rw [hpow_U]
      have hU_nn : 0 ≤ U := le_trans (sq_nonneg _) hstep_U
      exact le_trans hsq_le (mul_le_mul hstep_U ih (sq_nonneg _) hU_nn)

/-- **Master Uniform Asymptotic Shell Certificate**:
Given a shell block `(k0, w0)` (`1 ≤ w0 < k0`, `4 * w0 ≤ 3 * k0`), parameters
`(δ, γ, θ_0, μ_0, c_sig, U)`, and integers `(a, b, s_min, g_min)` satisfying the rational/real
base certificates, for every `n, s, r, s_err` with `s_min ≤ s`, `g_min ≤ n - 2 * (s * k0)`, and
`a * r ≤ b * (s * (n - 2 * (s * k0) - 2))`, we have
`s_err < matrixRigidity (walshHadamard (ZMod 3) n) r`. -/
theorem lt_rigidity_of_shell_asymptotic_cert
    {δ γ θ_0 μ_0 c_sig U : ℝ}
    {k0 w0 a b s_min g_min : ℕ}
    (hw0_pos : 1 ≤ w0) (hw0_lt : w0 < k0) (h4w0 : 4 * w0 ≤ 3 * k0)
    (ha_pos : 1 ≤ a) (hs_min_pos : 1 ≤ s_min) (hg_min_ge : 3 ≤ g_min)
    (hδ_lt : δ < 1 / 3)
    (hγ_pos : 0 < γ) (hγ_sq : γ ^ (2 : ℕ) ≤ 1 - 3 * δ)
    (hθ0_pos : 0 < θ_0)
    (hθ0_le :
      θ_0 ≤ (Real.sqrt 3 / 2) ^ w0 * ((1 : ℝ) / 2) ^ (k0 - w0) *
        (1 - δ) ^ w0 * (1 - 3 * δ) ^ (k0 - w0))
    (h2θ0_ge_one : 1 ≤ (2 : ℝ) ^ k0 * θ_0)
    (hμ0_eq :
      μ_0 = (((k0 ^ k0 : ℕ) : ℝ) / (((w0 ^ w0) * ((k0 - w0) ^ (k0 - w0)) : ℕ) : ℝ)) * θ_0)
    (hcs_pos : 0 < c_sig)
    (hsig_tail : (1 / (γ * ((2 : ℝ) ^ k0 * θ_0))) * ((1 / 2 : ℝ) ^ g_min) ≤ 1 - c_sig)
    (hbase_cert : ((3 : ℝ) ^ b) * (U ^ a) ≤ μ_0 ^ (2 * a))
    (hstep_U : (((s_min + 1 : ℕ) : ℝ) / (s_min : ℝ)) ^ (2 : ℕ) ≤ U)
    (hpoly_U : (((s_min * k0 + 1 : ℕ) : ℝ) / (c_sig * γ)) ^ (2 : ℕ) ≤ U ^ s_min)
    {n s r s_err : ℕ}
    (hs_ge : s_min ≤ s)
    (h2kn : 2 * (s * k0) ≤ n)
    (hg_ge : g_min ≤ n - 2 * (s * k0))
    (hr_quad : a * r ≤ b * (s * (n - 2 * (s * k0) - 2)))
    (hs_err : (s_err : ℝ) ≤ δ * (2 : ℝ) ^ (2 * n)) :
    s_err < matrixRigidity (walshHadamard (ZMod 3) n) r := by
  let k := s * k0
  let w := s * w0
  let g := n - 2 * k
  let m := (g - 1) / 2
  have hs_pos : 1 ≤ s := le_trans hs_min_pos hs_ge
  have hk0_pos : 1 ≤ k0 := by omega
  have hw_pos : 1 ≤ w := by dsimp [w]; nlinarith only [hs_pos, hw0_pos]
  have hwk : w ≤ k := Nat.mul_le_mul_left s hw0_lt.le
  have h4w : 4 * w ≤ 3 * k := by dsimp [w, k]; nlinarith only [h4w0]
  have hg_ge3 : 3 ≤ g := le_trans hg_min_ge hg_ge
  have hm_pos : 1 ≤ m := by dsimp [m]; omega
  have h2mg : 2 * m + 1 ≤ g := by dsimp [m]; omega
  have h4m_ge : 2 * (g - 2) ≤ 4 * m := by dsimp [m]; omega
  -- Step 1: Lower-bound `((s * k0).choose (s * w0) : ℝ) * θ_0 ^ s ≥ μ_0 ^ s / (s * k0 + 1)`:
  have hw0_denom_pos : 0 < (w0 ^ w0) * ((k0 - w0) ^ (k0 - w0)) :=
    Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
  have hchoose_μ :
      (μ_0 ^ s) / ((s * k0 + 1 : ℕ) : ℝ) ≤ ((k.choose w : ℕ) : ℝ) * (θ_0 ^ s) := by
    have hshan := shannon_mode_choose_ge hw0_lt.le s
    have hshan_r :
        ((k0 ^ (s * k0) : ℕ) : ℝ) ≤
          ((s * k0 + 1 : ℕ) : ℝ) * ((k.choose w : ℕ) : ℝ) *
            (((w0 ^ (s * w0)) * ((k0 - w0) ^ (s * (k0 - w0))) : ℕ) : ℝ) := by
      have hmul_assoc :
          (s * k0 + 1) * ((s * k0).choose (s * w0)) *
              (w0 ^ (s * w0)) * ((k0 - w0) ^ (s * (k0 - w0))) =
            (s * k0 + 1) * ((s * k0).choose (s * w0)) *
              ((w0 ^ (s * w0)) * ((k0 - w0) ^ (s * (k0 - w0)))) := by ring
      rw [hmul_assoc] at hshan
      exact_mod_cast hshan
    have hpow_ent_num : (((k0 ^ k0 : ℕ) : ℝ) ^ s) = ((k0 ^ (s * k0) : ℕ) : ℝ) := by
      push_cast
      rw [← pow_mul, mul_comm k0 s]
    have hpow_ent_den :
        ((((w0 ^ w0) * ((k0 - w0) ^ (k0 - w0)) : ℕ) : ℝ) ^ s) =
          (((w0 ^ (s * w0)) * ((k0 - w0) ^ (s * (k0 - w0))) : ℕ) : ℝ) := by
      push_cast
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm w0 s, mul_comm (k0 - w0) s]
    have hden_s_pos : (0 : ℝ) < ((((w0 ^ w0) * ((k0 - w0) ^ (k0 - w0)) : ℕ) : ℝ) ^ s) :=
      pow_pos (Nat.cast_pos.mpr hw0_denom_pos) s
    have hsk_pos : (0 : ℝ) < ((s * k0 + 1 : ℕ) : ℝ) := by positivity
    rw [hμ0_eq, mul_pow, div_pow, hpow_ent_num, hpow_ent_den, div_le_iff₀ hsk_pos]
    have hdiv_le :
        ((k0 ^ (s * k0) : ℕ) : ℝ) /
            (((w0 ^ (s * w0)) * ((k0 - w0) ^ (s * (k0 - w0))) : ℕ) : ℝ) ≤
          ((s * k0 + 1 : ℕ) : ℝ) * ((k.choose w : ℕ) : ℝ) := by
      rw [ ← hpow_ent_den] at hshan_r ⊢
      rw [div_le_iff₀ hden_s_pos]
      exact hshan_r
    calc
      (((k0 ^ (s * k0) : ℕ) : ℝ) /
          (((w0 ^ (s * w0)) * ((k0 - w0) ^ (s * (k0 - w0))) : ℕ) : ℝ)) * (θ_0 ^ s)
        ≤ (((s * k0 + 1 : ℕ) : ℝ) * ((k.choose w : ℕ) : ℝ)) * (θ_0 ^ s) :=
          mul_le_mul_of_nonneg_right hdiv_le (pow_nonneg hθ0_pos.le s)
      _ = (((k.choose w : ℕ) : ℝ) * (θ_0 ^ s)) * ((s * k0 + 1 : ℕ) : ℝ) := by ring
  -- Step 2: Lower-bound the shell signal by `sig := (c_sig * γ / (s * k0 + 1)) * μ_0 ^ s`:
  let sig : ℝ := ((c_sig * γ) / ((s * k0 + 1 : ℕ) : ℝ)) * (μ_0 ^ s)
  have hμ0_pos : 0 < μ_0 := by
    rw [hμ0_eq]
    have hk0_pow_pos : (0 : ℝ) < ((k0 ^ k0 : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.pow_pos (by omega))
    have hden_pos : (0 : ℝ) < (((w0 ^ w0) * ((k0 - w0) ^ (k0 - w0)) : ℕ) : ℝ) :=
      Nat.cast_pos.mpr hw0_denom_pos
    positivity
  have hsig_pos : 0 < sig := by dsimp [sig]; positivity
  have hsig_le_exp :
      sig ≤ (k.choose w : ℝ) *
        (γ * ((Real.sqrt 3 / 2) ^ w * ((1 : ℝ) / 2) ^ (k - w) *
          (1 - δ) ^ w * (1 - 3 * δ) ^ (k - w)) - (2 : ℝ) ^ k / (2 : ℝ) ^ n) := by
    have hn_eq : n = g + 2 * k := by dsimp [g]; omega
    have hratio_eq :
        ((2 : ℝ) ^ k / (2 : ℝ) ^ n) / (γ * (θ_0 ^ s)) =
          (1 / γ) * ((1 / ((2 : ℝ) ^ k0 * θ_0)) ^ s) * ((1 / 2 : ℝ) ^ g) := by
      rw [hn_eq, pow_add (2 : ℝ) g (2 * k), two_mul k, pow_add (2 : ℝ) k k]
      have h2k_eq : (2 : ℝ) ^ k = ((2 : ℝ) ^ k0) ^ s := by
        dsimp [k]; rw [← pow_mul, mul_comm k0 s]
      rw [h2k_eq, one_div_pow, one_div_pow, mul_pow]
      have hγ_ne : γ ≠ 0 := ne_of_gt hγ_pos
      have h2g_ne : (2 : ℝ) ^ g ≠ 0 := by positivity
      have h2ks_ne : ((2 : ℝ) ^ k0) ^ s ≠ 0 := by positivity
      have hθs_ne : θ_0 ^ s ≠ 0 := pow_ne_zero s (ne_of_gt hθ0_pos)
      field_simp [hγ_ne, h2g_ne, h2ks_ne, hθs_ne]
    have hinv_le1 : 1 / ((2 : ℝ) ^ k0 * θ_0) ≤ 1 :=
      (div_le_one (lt_of_lt_of_le zero_lt_one h2θ0_ge_one)).mpr h2θ0_ge_one
    have hpow_s_le : (1 / ((2 : ℝ) ^ k0 * θ_0)) ^ s ≤ (1 / ((2 : ℝ) ^ k0 * θ_0)) ^ (1 : ℕ) :=
      pow_le_pow_of_le_one (by positivity) hinv_le1 hs_pos
    rw [pow_one] at hpow_s_le
    have hpow_g_le : ((1 / 2 : ℝ) ^ g) ≤ ((1 / 2 : ℝ) ^ g_min) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hg_ge
    have htail_bound : ((2 : ℝ) ^ k / (2 : ℝ) ^ n) / (γ * (θ_0 ^ s)) ≤ 1 - c_sig := by
      rw [hratio_eq]
      calc
        (1 / γ) * ((1 / ((2 : ℝ) ^ k0 * θ_0)) ^ s) * ((1 / 2 : ℝ) ^ g)
          ≤ (1 / γ) * (1 / ((2 : ℝ) ^ k0 * θ_0)) * ((1 / 2 : ℝ) ^ g_min) := by
            have hm1 := mul_le_mul hpow_s_le hpow_g_le (by positivity) (by positivity)
            have hm2 := mul_le_mul_of_nonneg_left hm1 (show 0 ≤ 1 / γ by positivity)
            linarith
        _ = (1 / (γ * ((2 : ℝ) ^ k0 * θ_0))) * ((1 / 2 : ℝ) ^ g_min) := by
            rw [one_div_mul_one_div]
        _ ≤ 1 - c_sig := hsig_tail
    have hγθs_pos : 0 < γ * (θ_0 ^ s) := mul_pos hγ_pos (pow_pos hθ0_pos s)
    rw [div_le_iff₀ hγθs_pos] at htail_bound
    have hsub_ge : c_sig * (γ * (θ_0 ^ s)) ≤ γ * (θ_0 ^ s) - (2 : ℝ) ^ k / (2 : ℝ) ^ n := by
      linarith
    have hθs_le_full :
        θ_0 ^ s ≤ (Real.sqrt 3 / 2) ^ w * ((1 : ℝ) / 2) ^ (k - w) *
          (1 - δ) ^ w * (1 - 3 * δ) ^ (k - w) := by
      have hkw : k - w = s * (k0 - w0) := (Nat.mul_sub_left_distrib s k0 w0).symm
      calc
        θ_0 ^ s ≤ ((Real.sqrt 3 / 2) ^ w0 * ((1 : ℝ) / 2) ^ (k0 - w0) *
            (1 - δ) ^ w0 * (1 - 3 * δ) ^ (k0 - w0)) ^ s :=
          pow_le_pow_left₀ hθ0_pos.le hθ0_le s
        _ = (Real.sqrt 3 / 2) ^ w * ((1 : ℝ) / 2) ^ (k - w) *
              (1 - δ) ^ w * (1 - 3 * δ) ^ (k - w) := by
          dsimp [w]
          rw [hkw, mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
            mul_comm w0 s, mul_comm (k0 - w0) s]
    calc
      sig = (c_sig * γ) * ((μ_0 ^ s) / ((s * k0 + 1 : ℕ) : ℝ)) := by dsimp [sig]; ring
      _ ≤ (c_sig * γ) * (((k.choose w : ℕ) : ℝ) * (θ_0 ^ s)) :=
          mul_le_mul_of_nonneg_left hchoose_μ (by positivity)
      _ = ((k.choose w : ℕ) : ℝ) * (c_sig * (γ * (θ_0 ^ s))) := by ring
      _ ≤ ((k.choose w : ℕ) : ℝ) * (γ * (θ_0 ^ s) - (2 : ℝ) ^ k / (2 : ℝ) ^ n) :=
          mul_le_mul_of_nonneg_left hsub_ge (Nat.cast_nonneg _)
      _ ≤ ((k.choose w : ℕ) : ℝ) *
            (γ * ((Real.sqrt 3 / 2) ^ w * ((1 : ℝ) / 2) ^ (k - w) *
              (1 - δ) ^ w * (1 - 3 * δ) ^ (k - w)) - (2 : ℝ) ^ k / (2 : ℝ) ^ n) := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          have := mul_le_mul_of_nonneg_left hθs_le_full hγ_pos.le
          linarith
  -- Step 3: Deduce `1 ≤ sig` and `(3 : ℝ) ^ r ≤ sig ^ (4 * m)`:
  have hpoly_s :
      ((((s * k0 + 1 : ℕ) : ℝ) / (c_sig * γ)) ^ (2 : ℕ)) ≤ U ^ s :=
    poly_prefactor_sq_le_pow hs_min_pos (mul_pos hcs_pos hγ_pos) hstep_U hpoly_U s hs_ge
  have hU_pos : 0 < U := by
    have hsm_pos : (0 : ℝ) < (s_min : ℝ) := Nat.cast_pos.mpr hs_min_pos
    have : 0 < (((s_min + 1 : ℕ) : ℝ) / (s_min : ℝ)) ^ (2 : ℕ) := by positivity
    linarith
  have hU_le_μ2 : U ^ a ≤ μ_0 ^ (2 * a) := by
    have h3b_ge1 : (1 : ℝ) ≤ (3 : ℝ) ^ b := one_le_pow₀ (by norm_num)
    calc
      U ^ a = 1 * (U ^ a) := (one_mul _).symm
      _ ≤ ((3 : ℝ) ^ b) * (U ^ a) := mul_le_mul_of_nonneg_right h3b_ge1 (pow_nonneg hU_pos.le a)
      _ ≤ μ_0 ^ (2 * a) := hbase_cert
  have hone_le_sig : 1 ≤ sig := by
    have hpow2a :
        ((((s * k0 + 1 : ℕ) : ℝ) / (c_sig * γ)) ^ (2 * a)) ≤ (μ_0 ^ s) ^ (2 * a) := by
      calc
        ((((s * k0 + 1 : ℕ) : ℝ) / (c_sig * γ)) ^ (2 * a))
          = (((((s * k0 + 1 : ℕ) : ℝ) / (c_sig * γ)) ^ (2 : ℕ)) ^ a) := pow_mul _ 2 a
        _ ≤ (U ^ s) ^ a := pow_le_pow_left₀ (sq_nonneg _) hpoly_s a
        _ = (U ^ a) ^ s := by rw [← pow_mul, mul_comm s a, pow_mul]
        _ ≤ (μ_0 ^ (2 * a)) ^ s := pow_le_pow_left₀ (pow_nonneg hU_pos.le a) hU_le_μ2 s
        _ = (μ_0 ^ s) ^ (2 * a) := by rw [← pow_mul, mul_comm (2 * a) s, pow_mul]
    have h2a_ne : 2 * a ≠ 0 := by omega
    have hle_base : (((s * k0 + 1 : ℕ) : ℝ) / (c_sig * γ)) ≤ μ_0 ^ s := by
      by_contra hgt
      push Not at hgt
      have : (μ_0 ^ s) ^ (2 * a) <
          ((((s * k0 + 1 : ℕ) : ℝ) / (c_sig * γ)) ^ (2 * a)) :=
        pow_lt_pow_left₀ hgt (pow_nonneg hμ0_pos.le s) h2a_ne
      linarith
    have hcsγ_pos : 0 < c_sig * γ := mul_pos hcs_pos hγ_pos
    have hsk_pos : (0 : ℝ) < ((s * k0 + 1 : ℕ) : ℝ) := by positivity
    rw [div_le_iff₀ hcsγ_pos] at hle_base
    dsimp [sig]
    rw [div_mul_eq_mul_div, one_le_div hsk_pos]
    linarith
  have h3r_le_sig4m : ((3 : ℝ) ^ r) ≤ sig ^ (4 * m) := by
    suffices hpow_a : ((3 : ℝ) ^ r) ^ a ≤ (sig ^ (4 * m)) ^ a by
      by_contra hgt
      push Not at hgt
      have ha_ne : a ≠ 0 := by omega
      have : (sig ^ (4 * m)) ^ a < ((3 : ℝ) ^ r) ^ a :=
        pow_lt_pow_left₀ hgt (pow_nonneg hsig_pos.le (4 * m)) ha_ne
      linarith
    have hsig_mono : sig ^ (2 * (g - 2)) ≤ sig ^ (4 * m) :=
      pow_le_pow_right₀ hone_le_sig h4m_ge
    have hsig_2a :
        ((3 : ℝ) ^ b) ^ s ≤ (sig ^ (2 : ℕ)) ^ a := by
      have hcsγ_pos : 0 < c_sig * γ := mul_pos hcs_pos hγ_pos
      have hsk_pos : (0 : ℝ) < ((s * k0 + 1 : ℕ) : ℝ) := by positivity
      have hinv_cancel :
          (((c_sig * γ) / ((s * k0 + 1 : ℕ) : ℝ)) ^ (2 * a)) *
            (((((s * k0 + 1 : ℕ) : ℝ) / (c_sig * γ)) ^ (2 : ℕ)) ^ a) = 1 := by
        rw [← pow_mul, div_pow, div_pow]
        have h1 : (c_sig * γ) ^ (2 * a) ≠ 0 := pow_ne_zero _ (ne_of_gt hcsγ_pos)
        have h2 : (((s * k0 + 1 : ℕ) : ℝ) ^ (2 * a)) ≠ 0 := pow_ne_zero _ (ne_of_gt hsk_pos)
        field_simp [h1, h2]
      have hUs_ge :
          1 ≤ (((c_sig * γ) / ((s * k0 + 1 : ℕ) : ℝ)) ^ (2 * a)) * ((U ^ s) ^ a) := by
        rw [← hinv_cancel]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (sq_nonneg _) hpoly_s a) (by positivity)
      have hbase_s :
          (((3 : ℝ) ^ b) ^ s) * ((U ^ s) ^ a) ≤ (μ_0 ^ s) ^ (2 * a) := by
        calc
          (((3 : ℝ) ^ b) ^ s) * ((U ^ s) ^ a)
            = (((3 : ℝ) ^ b) * (U ^ a)) ^ s := by
                rw [mul_pow, ← pow_mul U s a, mul_comm s a, pow_mul U a s]
          _ ≤ (μ_0 ^ (2 * a)) ^ s := pow_le_pow_left₀ (by positivity) hbase_cert s
          _ = (μ_0 ^ s) ^ (2 * a) := by rw [← pow_mul, mul_comm (2 * a) s, pow_mul]
      calc
        ((3 : ℝ) ^ b) ^ s
          ≤ (((3 : ℝ) ^ b) ^ s) *
              ((((c_sig * γ) / ((s * k0 + 1 : ℕ) : ℝ)) ^ (2 * a)) * ((U ^ s) ^ a)) :=
            le_mul_of_one_le_right (by positivity) hUs_ge
        _ = (((c_sig * γ) / ((s * k0 + 1 : ℕ) : ℝ)) ^ (2 * a)) *
              ((((3 : ℝ) ^ b) ^ s) * ((U ^ s) ^ a)) := by ring
        _ ≤ (((c_sig * γ) / ((s * k0 + 1 : ℕ) : ℝ)) ^ (2 * a)) * ((μ_0 ^ s) ^ (2 * a)) :=
            mul_le_mul_of_nonneg_left hbase_s (by positivity)
        _ = (sig ^ (2 : ℕ)) ^ a := by
            dsimp [sig]
            rw [← mul_pow, pow_mul]
    calc
      ((3 : ℝ) ^ r) ^ a = (3 : ℝ) ^ (a * r) := by rw [← pow_mul, mul_comm r a]
      _ ≤ (3 : ℝ) ^ (b * (s * (g - 2))) := pow_le_pow_right₀ (by norm_num) hr_quad
      _ = (((3 : ℝ) ^ b) ^ s) ^ (g - 2) := by
          rw [← mul_assoc b s (g - 2), pow_mul (3 : ℝ) (b * s) (g - 2), pow_mul (3 : ℝ) b s]
      _ ≤ ((sig ^ (2 : ℕ)) ^ a) ^ (g - 2) :=
          pow_le_pow_left₀ (by positivity) hsig_2a (g - 2)
      _ = (sig ^ (2 * (g - 2))) ^ a := by
          simp only [← pow_mul]
          congr 1
          ring
      _ ≤ (sig ^ (4 * m)) ^ a :=
          pow_le_pow_left₀ (pow_nonneg hsig_pos.le _) hsig_mono a
  -- Step 4: Combine `(3 : ℝ) ^ r ≤ sig ^ (4 * m)` with `shell_overlap_sum_lt_one` (`< 1`):
  have hov_lt_one := shell_overlap_sum_lt_one k w g m h2mg
  have hstrict :
      ((3 : ℝ) ^ r) *
        (∑ t ∈ Finset.Ico 1 (k + 1),
          ((1 / 2 : ℝ) ^ (g * t)) * (((min (2 ^ t - 1) (k.choose w) : ℕ) : ℝ) ^ (2 * m))) <
        sig ^ (4 * m) := by
    calc
      ((3 : ℝ) ^ r) *
          (∑ t ∈ Finset.Ico 1 (k + 1),
            ((1 / 2 : ℝ) ^ (g * t)) * (((min (2 ^ t - 1) (k.choose w) : ℕ) : ℝ) ^ (2 * m)))
        < ((3 : ℝ) ^ r) * 1 := mul_lt_mul_of_pos_left hov_lt_one (by positivity)
      _ = (3 : ℝ) ^ r := mul_one _
      _ ≤ sig ^ (4 * m) := h3r_le_sig4m
  exact lt_walshHadamard_ternary_rigidity_of_shell_even_moment hw_pos hwk h4w h2kn hm_pos
    hδ_lt hs_err hγ_pos.le hγ_sq hsig_pos.le hsig_le_exp hstrict

/-! ## Section 5: Concrete Supercritical and Improved Subcritical World-Record Bounds -/

private theorem nat_div_cast_le_real_shell {a b : ℕ} (hb : 0 < b) :
    ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  rw [le_div_iff₀ (Nat.cast_pos.mpr hb)]
  exact_mod_cast Nat.div_mul_le_self a b

private theorem sqrt_three_div_two_sq :
    (Real.sqrt 3 / 2) ^ (2 : ℕ) = (3 : ℝ) / 4 := by
  rw [div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private theorem sqrt_three_div_two_pow_eight :
    (Real.sqrt 3 / 2) ^ (8 : ℕ) = ((3 : ℝ) / 4) ^ (4 : ℕ) := by
  have h8 : (Real.sqrt 3 / 2) ^ (8 : ℕ) = ((Real.sqrt 3 / 2) ^ (2 : ℕ)) ^ (4 : ℕ) := by ring
  rw [h8, sqrt_three_div_two_sq]

private theorem base_cert_of_nat (b a un ud mn md : ℕ)
    (hud : 0 < ud) (hmd : 0 < md)
    (hnat : (3 ^ b) * (un ^ a) * (md ^ (2 * a)) ≤ (mn ^ (2 * a)) * (ud ^ a)) :
    ((3 : ℝ) ^ b) * (((un : ℝ) / (ud : ℝ)) ^ a) ≤ (((mn : ℝ) / (md : ℝ)) ^ (2 * a)) := by
  have hudr : (0 : ℝ) < (ud : ℝ) ^ a := pow_pos (Nat.cast_pos.mpr hud) a
  have hmdr : (0 : ℝ) < (md : ℝ) ^ (2 * a) := pow_pos (Nat.cast_pos.mpr hmd) (2 * a)
  rw [div_pow, div_pow, mul_div_assoc', div_le_div_iff₀ hudr hmdr]
  have hcast :
      ((((3 ^ b) * (un ^ a)) * (md ^ (2 * a)) : ℕ) : ℝ) ≤
        ((((mn ^ (2 * a)) * (ud ^ a)) : ℕ) : ℝ) := by
    exact_mod_cast hnat
  push_cast at hcast
  linarith

private theorem poly_cert_of_nat (num den un ud s_min : ℕ)
    (hden : 0 < den) (hud : 0 < ud)
    (hnat : (num ^ (2 : ℕ)) * (ud ^ s_min) ≤ (un ^ s_min) * (den ^ (2 : ℕ))) :
    (((num : ℝ) / (den : ℝ)) ^ (2 : ℕ)) ≤ (((un : ℝ) / (ud : ℝ)) ^ s_min) := by
  have hdenr : (0 : ℝ) < (den : ℝ) ^ (2 : ℕ) := pow_pos (Nat.cast_pos.mpr hden) 2
  have hudr : (0 : ℝ) < (ud : ℝ) ^ s_min := pow_pos (Nat.cast_pos.mpr hud) s_min
  rw [div_pow, div_pow, div_le_div_iff₀ hdenr hudr]
  have hcast :
      ((((num ^ (2 : ℕ)) * (ud ^ s_min)) : ℕ) : ℝ) ≤
        ((((un ^ s_min) * (den ^ (2 : ℕ))) : ℕ) : ℝ) := by
    exact_mod_cast hnat
  push_cast at hcast
  linarith

/-- **Improved World-Record Rigidity at `5%` Corruption (`⌊n² / 24⌋` for All `n ≥ 876`)**:
For **all** `n ≥ 876`,
`2 ^ (2 * n) / 20 < matrixRigidity (walshHadamard (ZMod 3) n) (n ^ 2 / 24)`
(improving the unprojected signed-column record `⌊n² / 32⌋`). -/
theorem walshHadamard_ternary_rigidity_5pct_div_24 {n : ℕ} (hn : 876 ≤ n) :
    2 ^ (2 * n) / 20 < matrixRigidity (walshHadamard (ZMod 3) n) ((n ^ 2) / 24) := by
  have hs_err : ((2 ^ (2 * n) / 20 : ℕ) : ℝ) ≤ ((1 : ℝ) / 20) * (2 : ℝ) ^ (2 * n) := by
    have hdiv := nat_div_cast_le_real_shell (a := 2 ^ (2 * n)) (b := 20) (by omega)
    push_cast at hdiv; linarith
  let s := (n + 6) / 12
  refine lt_rigidity_of_shell_asymptotic_cert
    (δ := (1 : ℝ) / 20) (γ := (9 : ℝ) / 10)
    (θ_0 := (18411 : ℝ) / 64000) (μ_0 := (497097 : ℝ) / 256000)
    (c_sig := (15 : ℝ) / 16) (U := (7 : ℝ) / 6)
    (k0 := 3) (w0 := 2) (a := 15) (b := 16) (s_min := 73) (g_min := 3)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [sqrt_three_div_two_sq]; norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (base_cert_of_nat 16 15 7 6 497097 256000 (by omega) (by omega) (by decide +kernel))
    (by norm_num)
    (by
      have hrew : (((73 * 3 + 1 : ℕ) : ℝ) / (((15 : ℝ) / 16) * ((9 : ℝ) / 10))) =
          ((35200 : ℕ) : ℝ) / ((135 : ℕ) : ℝ) := by norm_num
      rw [hrew]
      exact poly_cert_of_nat 35200 135 7 6 73 (by omega) (by omega) (by decide +kernel))
    (s := s) (by dsimp [s]; omega) (by dsimp [s]; omega) (by dsimp [s]; omega) ?_ hs_err
  have hsub1 : 2 * (s * 3) ≤ n := by dsimp [s]; omega
  have hsub2 : 2 ≤ n - 2 * (s * 3) := by dsimp [s]; omega
  have hdiv_r : 24 * ((n ^ 2) / 24) ≤ n ^ 2 := Nat.mul_div_le (n ^ 2) 24
  zify [hsub1, hsub2] at hdiv_r ⊢
  have hz_a : (n : ℤ) - 5 ≤ 12 * (s : ℤ) := by dsimp [s]; omega
  have hz_b : 12 * (s : ℤ) ≤ (n : ℤ) + 6 := by dsimp [s]; omega
  have hz_c : (876 : ℤ) ≤ (n : ℤ) := by omega
  nlinarith only [hdiv_r, hz_a, hz_b, hz_c]

/-- **Improved World-Record Rigidity at `8%` Corruption (`⌊n² / 36⌋` for All `n ≥ 588`)**:
For **all** `n ≥ 588`,
`(2 * 2 ^ (2 * n)) / 25 < matrixRigidity (walshHadamard (ZMod 3) n) (n ^ 2 / 36)`
(`3.75×` higher target rank than the unprojected signed-column record `⌊n² / 135⌋`). -/
theorem walshHadamard_ternary_rigidity_8pct_div_36 {n : ℕ} (hn : 588 ≤ n) :
    (2 * 2 ^ (2 * n)) / 25 < matrixRigidity (walshHadamard (ZMod 3) n) ((n ^ 2) / 36) := by
  have hs_err : (((2 * 2 ^ (2 * n)) / 25 : ℕ) : ℝ) ≤ ((2 : ℝ) / 25) * (2 : ℝ) ^ (2 * n) := by
    have hdiv := nat_div_cast_le_real_shell (a := 2 * 2 ^ (2 * n)) (b := 25) (by omega)
    push_cast at hdiv; linarith
  let s := (n + 6) / 12
  refine lt_rigidity_of_shell_asymptotic_cert
    (δ := (2 : ℝ) / 25) (γ := (43 : ℝ) / 50)
    (θ_0 := (30153 : ℝ) / 125000) (μ_0 := (814131 : ℝ) / 500000)
    (c_sig := (15 : ℝ) / 16) (U := (26 : ℝ) / 21)
    (k0 := 3) (w0 := 2) (a := 13) (b := 9) (s_min := 49) (g_min := 4)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [sqrt_three_div_two_sq]; norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (base_cert_of_nat 9 13 26 21 814131 500000 (by omega) (by omega) (by decide +kernel))
    (by norm_num)
    (by
      have hrew : (((49 * 3 + 1 : ℕ) : ℝ) / (((15 : ℝ) / 16) * ((43 : ℝ) / 50))) =
          ((118400 : ℕ) : ℝ) / ((645 : ℕ) : ℝ) := by norm_num
      rw [hrew]
      exact poly_cert_of_nat 118400 645 26 21 49 (by omega) (by omega) (by decide +kernel))
    (s := s) (by dsimp [s]; omega) (by dsimp [s]; omega) (by dsimp [s]; omega) ?_ hs_err
  have hsub1 : 2 * (s * 3) ≤ n := by dsimp [s]; omega
  have hsub2 : 2 ≤ n - 2 * (s * 3) := by dsimp [s]; omega
  have hdiv_r : 36 * ((n ^ 2) / 36) ≤ n ^ 2 := Nat.mul_div_le (n ^ 2) 36
  zify [hsub1, hsub2] at hdiv_r ⊢
  have hz_a : (n : ℤ) - 5 ≤ 12 * (s : ℤ) := by dsimp [s]; omega
  have hz_b : 12 * (s : ℤ) ≤ (n : ℤ) + 6 := by dsimp [s]; omega
  have hz_c : (588 : ℤ) ≤ (n : ℤ) := by omega
  nlinarith only [hdiv_r, hz_a, hz_b, hz_c]

/-- **Improved Low-Dimension Rigidity at `8%` Corruption (`⌊n² / 135⌋` for All `n ≥ 120`)**:
For **all** `n ≥ 120`,
`(2 * 2 ^ (2 * n)) / 25 < matrixRigidity (walshHadamard (ZMod 3) n) (n ^ 2 / 135)`
(lowering the minimum dimension threshold from `n ≥ 527` down to `n ≥ 120`). -/
theorem walshHadamard_ternary_rigidity_8pct_div_135_from_120 {n : ℕ} (hn : 120 ≤ n) :
    (2 * 2 ^ (2 * n)) / 25 < matrixRigidity (walshHadamard (ZMod 3) n) ((n ^ 2) / 135) := by
  have hs_err : (((2 * 2 ^ (2 * n)) / 25 : ℕ) : ℝ) ≤ ((2 : ℝ) / 25) * (2 : ℝ) ^ (2 * n) := by
    have hdiv := nat_div_cast_le_real_shell (a := 2 * 2 ^ (2 * n)) (b := 25) (by omega)
    push_cast at hdiv; linarith
  let s := (n + 6) / 12
  refine lt_rigidity_of_shell_asymptotic_cert
    (δ := (2 : ℝ) / 25) (γ := (43 : ℝ) / 50)
    (θ_0 := (30153 : ℝ) / 125000) (μ_0 := (814131 : ℝ) / 500000)
    (c_sig := (15 : ℝ) / 16) (U := (17 : ℝ) / 8)
    (k0 := 3) (w0 := 2) (a := 5) (b := 1) (s_min := 10) (g_min := 4)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [sqrt_three_div_two_sq]; norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (base_cert_of_nat 1 5 17 8 814131 500000 (by omega) (by omega) (by decide +kernel))
    (by norm_num)
    (by
      have hrew : (((10 * 3 + 1 : ℕ) : ℝ) / (((15 : ℝ) / 16) * ((43 : ℝ) / 50))) =
          ((24800 : ℕ) : ℝ) / ((645 : ℕ) : ℝ) := by norm_num
      rw [hrew]
      exact poly_cert_of_nat 24800 645 17 8 10 (by omega) (by omega) (by decide +kernel))
    (s := s) (by dsimp [s]; omega) (by dsimp [s]; omega) (by dsimp [s]; omega) ?_ hs_err
  have hsub1 : 2 * (s * 3) ≤ n := by dsimp [s]; omega
  have hsub2 : 2 ≤ n - 2 * (s * 3) := by dsimp [s]; omega
  have hdiv_r : 135 * ((n ^ 2) / 135) ≤ n ^ 2 := Nat.mul_div_le (n ^ 2) 135
  zify [hsub1, hsub2] at hdiv_r ⊢
  have hz_a : (n : ℤ) - 5 ≤ 12 * (s : ℤ) := by dsimp [s]; omega
  have hz_b : 12 * (s : ℤ) ≤ (n : ℤ) + 6 := by dsimp [s]; omega
  have hz_c : (120 : ℤ) ≤ (n : ℤ) := by omega
  nlinarith only [hdiv_r, hz_a, hz_b, hz_c]

/-- **Supercritical World-Record Rigidity at `10%` Corruption (`⌊n² / 48⌋` for All `n ≥ 1056`)**:
For **all** `n ≥ 1056`, at `10% = 1 / 10` corruption (strictly above the signed-column phase
transition `δ_* = (2 - √3) / 3 ≈ 8.93%`),
`2 ^ (2 * n) / 10 < matrixRigidity (walshHadamard (ZMod 3) n) (n ^ 2 / 48)`
(exceeding Alman's August 2026 `1%`-corruption target rank `⌊n² / 80⌋` at `10×` higher corruption
and nearly `2×` lower dimension threshold). -/
theorem walshHadamard_ternary_rigidity_10pct_div_48 {n : ℕ} (hn : 1056 ≤ n) :
    2 ^ (2 * n) / 10 < matrixRigidity (walshHadamard (ZMod 3) n) ((n ^ 2) / 48) := by
  have hs_err : ((2 ^ (2 * n) / 10 : ℕ) : ℝ) ≤ ((1 : ℝ) / 10) * (2 : ℝ) ^ (2 * n) := by
    have hdiv := nat_div_cast_le_real_shell (a := 2 ^ (2 * n)) (b := 10) (by omega)
    push_cast at hdiv; linarith
  let s := (n + 6) / 12
  refine lt_rigidity_of_shell_asymptotic_cert
    (δ := (1 : ℝ) / 10) (γ := (83 : ℝ) / 100)
    (θ_0 := (1701 : ℝ) / 8000) (μ_0 := (45927 : ℝ) / 32000)
    (c_sig := (15 : ℝ) / 16) (U := (8 : ℝ) / 7)
    (k0 := 3) (w0 := 2) (a := 15) (b := 8) (s_min := 88) (g_min := 4)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [sqrt_three_div_two_sq]; norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (base_cert_of_nat 8 15 8 7 45927 32000 (by omega) (by omega) (by decide +kernel))
    (by norm_num)
    (by
      have hrew : (((88 * 3 + 1 : ℕ) : ℝ) / (((15 : ℝ) / 16) * ((83 : ℝ) / 100))) =
          ((424000 : ℕ) : ℝ) / ((1245 : ℕ) : ℝ) := by norm_num
      rw [hrew]
      exact poly_cert_of_nat 424000 1245 8 7 88 (by omega) (by omega) (by decide +kernel))
    (s := s) (by dsimp [s]; omega) (by dsimp [s]; omega) (by dsimp [s]; omega) ?_ hs_err
  have hsub1 : 2 * (s * 3) ≤ n := by dsimp [s]; omega
  have hsub2 : 2 ≤ n - 2 * (s * 3) := by dsimp [s]; omega
  have hdiv_r : 48 * ((n ^ 2) / 48) ≤ n ^ 2 := Nat.mul_div_le (n ^ 2) 48
  zify [hsub1, hsub2] at hdiv_r ⊢
  have hz_a : (n : ℤ) - 5 ≤ 12 * (s : ℤ) := by dsimp [s]; omega
  have hz_b : 12 * (s : ℤ) ≤ (n : ℤ) + 6 := by dsimp [s]; omega
  have hz_c : (1056 : ℤ) ≤ (n : ℤ) := by omega
  nlinarith only [hdiv_r, hz_a, hz_b, hz_c]

/-- **Supercritical Low-Dimension Rigidity at `10%` Corruption (`⌊n² / 60⌋` for All `n ≥ 456`)**:
For **all** `n ≥ 456`,
`2 ^ (2 * n) / 10 < matrixRigidity (walshHadamard (ZMod 3) n) (n ^ 2 / 60)`. -/
theorem walshHadamard_ternary_rigidity_10pct_div_60 {n : ℕ} (hn : 456 ≤ n) :
    2 ^ (2 * n) / 10 < matrixRigidity (walshHadamard (ZMod 3) n) ((n ^ 2) / 60) := by
  have hs_err : ((2 ^ (2 * n) / 10 : ℕ) : ℝ) ≤ ((1 : ℝ) / 10) * (2 : ℝ) ^ (2 * n) := by
    have hdiv := nat_div_cast_le_real_shell (a := 2 ^ (2 * n)) (b := 10) (by omega)
    push_cast at hdiv; linarith
  let s := (n + 6) / 12
  refine lt_rigidity_of_shell_asymptotic_cert
    (δ := (1 : ℝ) / 10) (γ := (83 : ℝ) / 100)
    (θ_0 := (1701 : ℝ) / 8000) (μ_0 := (45927 : ℝ) / 32000)
    (c_sig := (15 : ℝ) / 16) (U := (43 : ℝ) / 33)
    (k0 := 3) (w0 := 2) (a := 12) (b := 5) (s_min := 38) (g_min := 4)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [sqrt_three_div_two_sq]; norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (base_cert_of_nat 5 12 43 33 45927 32000 (by omega) (by omega) (by decide +kernel))
    (by norm_num)
    (by
      have hrew : (((38 * 3 + 1 : ℕ) : ℝ) / (((15 : ℝ) / 16) * ((83 : ℝ) / 100))) =
          ((184000 : ℕ) : ℝ) / ((1245 : ℕ) : ℝ) := by norm_num
      rw [hrew]
      exact poly_cert_of_nat 184000 1245 43 33 38 (by omega) (by omega) (by decide +kernel))
    (s := s) (by dsimp [s]; omega) (by dsimp [s]; omega) (by dsimp [s]; omega) ?_ hs_err
  have hsub1 : 2 * (s * 3) ≤ n := by dsimp [s]; omega
  have hsub2 : 2 ≤ n - 2 * (s * 3) := by dsimp [s]; omega
  have hdiv_r : 60 * ((n ^ 2) / 60) ≤ n ^ 2 := Nat.mul_div_le (n ^ 2) 60
  zify [hsub1, hsub2] at hdiv_r ⊢
  have hz_a : (n : ℤ) - 5 ≤ 12 * (s : ℤ) := by dsimp [s]; omega
  have hz_b : 12 * (s : ℤ) ≤ (n : ℤ) + 6 := by dsimp [s]; omega
  have hz_c : (456 : ℤ) ≤ (n : ℤ) := by omega
  nlinarith only [hdiv_r, hz_a, hz_b, hz_c]

/-- **Supercritical World-Record Rigidity at `12.5%` Corruption (`⌊n² / 80⌋` for All `n ≥ 2600`)**:
For **all** `n ≥ 2600`, at `12.5% = 1 / 8` corruption,
`2 ^ (2 * n) / 8 < matrixRigidity (walshHadamard (ZMod 3) n) (n ^ 2 / 80)`
(matching Alman's August 2026 `⌊n² / 80⌋` target rank at `12.5×` higher corruption fraction). -/
theorem walshHadamard_ternary_rigidity_12p5pct_div_80 {n : ℕ} (hn : 2600 ≤ n) :
    2 ^ (2 * n) / 8 < matrixRigidity (walshHadamard (ZMod 3) n) ((n ^ 2) / 80) := by
  have hs_err : ((2 ^ (2 * n) / 8 : ℕ) : ℝ) ≤ ((1 : ℝ) / 8) * (2 : ℝ) ^ (2 * n) := by
    have hdiv := nat_div_cast_le_real_shell (a := 2 ^ (2 * n)) (b := 8) (by omega)
    push_cast at hdiv; linarith
  let s := (n + 22) / 44
  refine lt_rigidity_of_shell_asymptotic_cert
    (δ := (1 : ℝ) / 8) (γ := (79 : ℝ) / 100)
    (θ_0 := (58368610125 : ℝ) / 17592186044416)
    (μ_0 := (616786876518736279125 : ℝ) / 295147905179352825856)
    (c_sig := (15 : ℝ) / 16) (U := (9 : ℝ) / 7)
    (k0 := 11) (w0 := 8) (a := 9) (b := 10) (s_min := 54) (g_min := 3)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [sqrt_three_div_two_pow_eight]; norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (base_cert_of_nat 10 9 9 7 616786876518736279125 295147905179352825856
      (by omega) (by omega) (by decide +kernel))
    (by norm_num)
    (by
      have hrew : (((54 * 11 + 1 : ℕ) : ℝ) / (((15 : ℝ) / 16) * ((79 : ℝ) / 100))) =
          ((952000 : ℕ) : ℝ) / ((1185 : ℕ) : ℝ) := by norm_num
      rw [hrew]
      exact poly_cert_of_nat 952000 1185 9 7 54 (by omega) (by omega) (by decide +kernel))
    (s := s) (by dsimp [s]; omega) (by dsimp [s]; omega) (by dsimp [s]; omega) ?_ hs_err
  have hsub1 : 2 * (s * 11) ≤ n := by dsimp [s]; omega
  have hsub2 : 2 ≤ n - 2 * (s * 11) := by dsimp [s]; omega
  have hdiv_r : 80 * ((n ^ 2) / 80) ≤ n ^ 2 := Nat.mul_div_le (n ^ 2) 80
  zify [hsub1, hsub2] at hdiv_r ⊢
  have hz_a : (n : ℤ) - 21 ≤ 44 * (s : ℤ) := by dsimp [s]; omega
  have hz_b : 44 * (s : ℤ) ≤ (n : ℤ) + 22 := by dsimp [s]; omega
  have hz_c : (2600 : ℤ) ≤ (n : ℤ) := by omega
  nlinarith only [hdiv_r, hz_a, hz_b, hz_c]

/-- **Supercritical World-Record Rigidity at `15%` Corruption (`⌊n² / 600⌋` for All `n ≥ 9724`)**:
For **all** `n ≥ 9724`, at `15% = 3 / 20` corruption (right below the supercritical shell
threshold `(2 * √3 - 3) / 3 ≈ 15.47%`),
`(3 * 2 ^ (2 * n)) / 20 < matrixRigidity (walshHadamard (ZMod 3) n) (n ^ 2 / 600)`. -/
theorem walshHadamard_ternary_rigidity_15pct_div_600 {n : ℕ} (hn : 9724 ≤ n) :
    (3 * 2 ^ (2 * n)) / 20 < matrixRigidity (walshHadamard (ZMod 3) n) ((n ^ 2) / 600) := by
  have hs_err : (((3 * 2 ^ (2 * n)) / 20 : ℕ) : ℝ) ≤ ((3 : ℝ) / 20) * (2 : ℝ) ^ (2 * n) := by
    have hdiv := nat_div_cast_le_real_shell (a := 3 * 2 ^ (2 * n)) (b := 20) (by omega)
    push_cast at hdiv; linarith
  let s := (n + 22) / 44
  refine lt_rigidity_of_shell_asymptotic_cert
    (δ := (3 : ℝ) / 20) (γ := (37 : ℝ) / 50)
    (θ_0 := (752063385471651 : ℝ) / 419430400000000000)
    (μ_0 := (7947128182010415295938843 : ℝ) / 7036874417766400000000000)
    (c_sig := (15 : ℝ) / 16) (U := (14 : ℝ) / 13)
    (k0 := 11) (w0 := 8) (a := 13) (b := 2) (s_min := 221) (g_min := 3)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [sqrt_three_div_two_pow_eight]; norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (base_cert_of_nat 2 13 14 13 7947128182010415295938843 7036874417766400000000000
      (by omega) (by omega) (by decide +kernel))
    (by norm_num)
    (by
      have hrew : (((221 * 11 + 1 : ℕ) : ℝ) / (((15 : ℝ) / 16) * ((37 : ℝ) / 50))) =
          ((1945600 : ℕ) : ℝ) / ((555 : ℕ) : ℝ) := by norm_num
      rw [hrew]
      exact poly_cert_of_nat 1945600 555 14 13 221 (by omega) (by omega) (by decide +kernel))
    (s := s) (by dsimp [s]; omega) (by dsimp [s]; omega) (by dsimp [s]; omega) ?_ hs_err
  have hsub1 : 2 * (s * 11) ≤ n := by dsimp [s]; omega
  have hsub2 : 2 ≤ n - 2 * (s * 11) := by dsimp [s]; omega
  have hdiv_r : 600 * ((n ^ 2) / 600) ≤ n ^ 2 := Nat.mul_div_le (n ^ 2) 600
  zify [hsub1, hsub2] at hdiv_r ⊢
  have hz_a : (n : ℤ) - 21 ≤ 44 * (s : ℤ) := by dsimp [s]; omega
  have hz_b : 44 * (s : ℤ) ≤ (n : ℤ) + 22 := by dsimp [s]; omega
  have hz_c : (9724 : ℤ) ≤ (n : ℤ) := by omega
  nlinarith only [hdiv_r, hz_a, hz_b, hz_c]

/-! ## Section 6: Quadratic-Logarithmic Rigidity Across All `δ ∈ (0, (2 * √3 - 3) / 3)` -/

private theorem bernoulli_pow_gt_shell {B M : ℝ} (hB : 1 < B) :
    ∃ e : ℕ, 1 ≤ e ∧ M < B ^ e := by
  have hη : 0 < B - 1 := by linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (max 1 ((M - 1) / (B - 1)))
  have hk_ge_one : 1 ≤ k := by
    have : (1 : ℝ) < (k : ℝ) := lt_of_le_of_lt (le_max_left _ _) hk
    have : 1 < k := by exact_mod_cast this
    omega
  have hbern : ∀ m : ℕ, 1 + (m : ℝ) * (B - 1) ≤ B ^ m := by
    intro m
    simpa using one_add_mul_le_pow (by linarith : -1 ≤ B - 1) m
  refine ⟨k, hk_ge_one, ?_⟩
  have hdiv_lt : (M - 1) / (B - 1) < (k : ℝ) := lt_of_le_of_lt (le_max_right _ _) hk
  rw [div_lt_iff₀ hη] at hdiv_lt
  linarith [hbern k]

private theorem choose_three_mul_six {s : ℕ} (hs : 3 ≤ s) :
    6 * s.choose 3 = s * (s - 1) * (s - 2) := by
  have h1 : 1 * s.choose 1 = s := by simp
  have h2 : 2 * s.choose 2 = (s - 1) * s.choose 1 :=
    succ_mul_choose_succ_eq s 1 (by omega)
  have h3 : 3 * s.choose 3 = (s - 2) * s.choose 2 :=
    succ_mul_choose_succ_eq s 2 (by omega)
  calc
    6 * s.choose 3 = 2 * (3 * s.choose 3) := by ring
    _ = (s - 2) * (2 * s.choose 2) := by rw [h3]; ring
    _ = (s - 2) * ((s - 1) * s) := by rw [h2]; simp
    _ = s * (s - 1) * (s - 2) := by ring

private theorem choose_two_mul_two {s : ℕ} (hs : 2 ≤ s) :
    2 * s.choose 2 = s * (s - 1) := by
  have h2 : 2 * s.choose 2 = (s - 1) * s.choose 1 :=
    succ_mul_choose_succ_eq s 1 (by omega)
  rw [h2]
  simp [mul_comm]

private theorem choose_term_le_one_add_pow {η : ℝ} (hη : 0 ≤ η) (s j : ℕ) (hjs : j ≤ s) :
    ((s.choose j : ℕ) : ℝ) * (η ^ j) ≤ (1 + η) ^ s := by
  have hbinom : (η + 1) ^ s = ∑ i ∈ Finset.range (s + 1), η ^ i * 1 ^ (s - i) * (s.choose i : ℝ) :=
    add_pow η 1 s
  have hmem : j ∈ Finset.range (s + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hjs)
  have hnn : ∀ i ∈ Finset.range (s + 1), (0 : ℝ) ≤ η ^ i * 1 ^ (s - i) * (s.choose i : ℝ) :=
    fun _ _ => by positivity
  have hsingle := Finset.single_le_sum hnn hmem
  rw [add_comm 1 η, hbinom]
  simpa [mul_comm] using hsingle

/-- Elementary binomial-mode existence lemma: for every `δ ∈ (0, (2 * √3 - 3) / 3)`, setting
`A = √3 * (1 - δ)` and `B = 1 - 3 * δ`, we have `A + B > 2` and `A < 3 * B`, so for sufficiently
large `k0 = 4 * h0` there exists `1 ≤ w0 ≤ 3 * h0` (`4 * w0 ≤ 3 * k0`, `w0 < k0`) with
`1 < k0.choose w0 * (A / 2) ^ w0 * (B / 2) ^ (k0 - w0)`. -/
theorem exists_supercritical_shell_block {δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_lt : δ < (2 * Real.sqrt 3 - 3) / 3) :
    ∃ k0 w0 : ℕ,
      1 ≤ w0 ∧ w0 < k0 ∧ 4 * w0 ≤ 3 * k0 ∧
      1 < ((k0.choose w0 : ℕ) : ℝ) *
        ((Real.sqrt 3 / 2) ^ w0 * ((1 : ℝ) / 2) ^ (k0 - w0) *
          (1 - δ) ^ w0 * (1 - 3 * δ) ^ (k0 - w0)) := by
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt3_lt_two : Real.sqrt 3 < 2 := by
    by_contra hge; push Not at hge
    nlinarith only [hsq3, hge]
  have hδ_lt_third : δ < 1 / 3 := by linarith
  let A : ℝ := Real.sqrt 3 * (1 - δ)
  let B : ℝ := 1 - 3 * δ
  have hA_pos : 0 < A := by dsimp [A]; nlinarith only [hsqrt3_pos, hδ_lt_third]
  have hB_pos : 0 < B := by dsimp [B]; linarith
  have hB_lt_one : B < 1 := by dsimp [B]; linarith
  have hAB_gt_two : 2 < A + B := by
    have hid :
        (Real.sqrt 3 + 3) * ((2 * Real.sqrt 3 - 3) / 3) = Real.sqrt 3 - 1 := by
      nlinarith only [hsq3]
    have hmul : (Real.sqrt 3 + 3) * δ < Real.sqrt 3 - 1 := by
      rw [← hid]
      exact mul_lt_mul_of_pos_left hδ_lt (by linarith)
    dsimp [A, B]
    linarith
  have hA_lt_3B : A < 3 * B := by
    have h14_gt : 8 * Real.sqrt 3 < 14 := by
      by_contra hge; push Not at hge
      nlinarith only [hsq3, hge]
    have hid :
        (9 - Real.sqrt 3) * ((2 * Real.sqrt 3 - 3) / 3) = 7 * Real.sqrt 3 - 11 := by
      nlinarith only [hsq3]
    have hmul : (9 - Real.sqrt 3) * δ < 3 - Real.sqrt 3 := by
      calc
        (9 - Real.sqrt 3) * δ < (9 - Real.sqrt 3) * ((2 * Real.sqrt 3 - 3) / 3) :=
          mul_lt_mul_of_pos_left hδ_lt (by linarith)
        _ = 7 * Real.sqrt 3 - 11 := hid
        _ < 3 - Real.sqrt 3 := by linarith
    dsimp [A, B]
    linarith
  -- Pick `h0 ≥ 2` such that `((A + B) / 2) ^ (4 * h0) > 4 * h0 + 1`:
  let q : ℝ := ((A + B) / 2) ^ (4 : ℕ)
  have hq_gt_one : 1 < q := by
    dsimp [q]
    exact one_lt_pow₀ (by linarith) (by norm_num)
  let η : ℝ := q - 1
  have hη_pos : 0 < η := by dsimp [η]; linarith
  obtain ⟨h0, hh0_gt⟩ := exists_nat_gt (max 2 (20 / (η ^ (2 : ℕ)) + 2))
  have hh0_ge2 : 2 ≤ h0 := by
    have : (2 : ℝ) < (h0 : ℝ) := lt_of_le_of_lt (le_max_left _ _) hh0_gt
    have : 2 < h0 := by exact_mod_cast this
    omega
  have hsum_gt : ((4 * h0 + 1 : ℕ) : ℝ) < ((A + B) / 2) ^ (4 * h0) := by
    have hq_pow : ((A + B) / 2) ^ (4 * h0) = (1 + η) ^ h0 := by
      rw [pow_mul]
      dsimp [η, q]
      ring_nf
    rw [hq_pow]
    have hch2 := choose_term_le_one_add_pow hη_pos.le h0 2 hh0_ge2
    have h2ch : (2 : ℝ) * ((h0.choose 2 : ℕ) : ℝ) = (h0 : ℝ) * ((h0 : ℝ) - 1) := by
      have hnat := choose_two_mul_two hh0_ge2
      have h1 : 1 ≤ h0 := by omega
      have hcast : ((2 * h0.choose 2 : ℕ) : ℝ) = ((h0 * (h0 - 1) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_sub h1, Nat.cast_one] at hcast
      exact hcast
    have hh0_large : 20 / (η ^ (2 : ℕ)) + 2 < (h0 : ℝ) :=
      lt_of_le_of_lt (le_max_right _ _) hh0_gt
    have hh0_sub_gt : 20 / (η ^ (2 : ℕ)) < (h0 : ℝ) - 1 := by linarith
    have hmul_η2 : 20 < ((h0 : ℝ) - 1) * (η ^ (2 : ℕ)) :=
      (div_lt_iff₀ (pow_pos hη_pos 2)).mp hh0_sub_gt
    have hh0_r_ge2 : (2 : ℝ) ≤ (h0 : ℝ) := by exact_mod_cast hh0_ge2
    have hh0_pos : (0 : ℝ) < (h0 : ℝ) := by linarith [hh0_r_ge2]
    have hquad_gt : ((4 * h0 + 1 : ℕ) : ℝ) < ((h0.choose 2 : ℕ) : ℝ) * (η ^ (2 : ℕ)) := by
      push_cast
      have hprod : (h0 : ℝ) * 20 < (h0 : ℝ) * (((h0 : ℝ) - 1) * (η ^ (2 : ℕ))) :=
        mul_lt_mul_of_pos_left hmul_η2 hh0_pos
      nlinarith only [hprod, h2ch, hh0_r_ge2]
    exact lt_of_lt_of_le hquad_gt hch2
  -- Define `term j := (4 * h0).choose j * (A / 2) ^ j * (B / 2) ^ (4 * h0 - j)`:
  let K := 4 * h0
  let term : ℕ → ℝ :=
    fun j => ((K.choose j : ℕ) : ℝ) * ((A / 2) ^ j) * ((B / 2) ^ (K - j))
  have hbinom_sum : ∑ j ∈ Finset.range (K + 1), term j = ((A + B) / 2) ^ K := by
    have hsplit : (A + B) / 2 = A / 2 + B / 2 := by ring
    rw [hsplit, add_pow]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    dsimp [term]
    ring
  -- Show `term (j + 1) ≤ term j` for all `3 * h0 ≤ j < 4 * h0`:
  have htail_step : ∀ j : ℕ, 3 * h0 ≤ j → j < K → term (j + 1) ≤ term j := by
    intro j hj3 hjK
    have hK_sub : K - j = (K - (j + 1)) + 1 := by omega
    have hch_id :
        ((j + 1 : ℕ) : ℝ) * ((K.choose (j + 1) : ℕ) : ℝ) =
          ((K - j : ℕ) : ℝ) * ((K.choose j : ℕ) : ℝ) := by
      exact_mod_cast succ_mul_choose_succ_eq K j hjK
    let C : ℝ := ((K.choose j : ℕ) : ℝ) * ((A / 2) ^ j) * ((B / 2) ^ (K - (j + 1)))
    have hC_nn : 0 ≤ C := by dsimp [C]; positivity
    have h_lhs : ((j + 1 : ℕ) : ℝ) * term (j + 1) = (((K - j : ℕ) : ℝ) * (A / 2)) * C := by
      dsimp [term, C]
      calc
        ((j + 1 : ℕ) : ℝ) * (((K.choose (j + 1) : ℕ) : ℝ) * (A / 2) ^ (j + 1) *
            (B / 2) ^ (K - (j + 1)))
          = (((j + 1 : ℕ) : ℝ) * ((K.choose (j + 1) : ℕ) : ℝ)) * (A / 2) ^ (j + 1) *
              (B / 2) ^ (K - (j + 1)) := by ring
        _ = (((K - j : ℕ) : ℝ) * ((K.choose j : ℕ) : ℝ)) * (A / 2) ^ (j + 1) *
              (B / 2) ^ (K - (j + 1)) := by rw [hch_id]
        _ = (((K - j : ℕ) : ℝ) * (A / 2)) *
              (((K.choose j : ℕ) : ℝ) * (A / 2) ^ j * (B / 2) ^ (K - (j + 1))) := by
            rw [pow_succ]; ring
    have h_rhs : ((j + 1 : ℕ) : ℝ) * term j = (((j + 1 : ℕ) : ℝ) * (B / 2)) * C := by
      dsimp [term, C]
      rw [hK_sub, pow_succ']
      ring
    have h3Kj : 3 * ((K - j : ℕ) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by
      have hnat : 3 * (K - j) ≤ j + 1 := by dsimp [K]; omega
      exact_mod_cast hnat
    have hcoef_le : ((K - j : ℕ) : ℝ) * (A / 2) ≤ ((j + 1 : ℕ) : ℝ) * (B / 2) := by
      have hKj_nn : (0 : ℝ) ≤ ((K - j : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith only [h3Kj, hA_lt_3B, hKj_nn, hB_pos]
    have hmul : ((j + 1 : ℕ) : ℝ) * term (j + 1) ≤ ((j + 1 : ℕ) : ℝ) * term j := by
      rw [h_lhs, h_rhs]
      exact mul_le_mul_of_nonneg_right hcoef_le hC_nn
    have hj1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
    nlinarith only [hmul, hj1_pos]
  have htail_le : ∀ d : ℕ, 3 * h0 + d ≤ K → term (3 * h0 + d) ≤ term (3 * h0) := by
    intro d hd
    induction d with
    | zero => simp
    | succ d' ih =>
        have hlt : 3 * h0 + d' < K := by omega
        exact le_trans (htail_step (3 * h0 + d') (Nat.le_add_right _ _) hlt) (ih hlt.le)
  -- Choose `w0 ∈ Finset.Ico 1 (3 * h0 + 1)` maximizing `term`:
  let S_cand := Finset.Ico 1 (3 * h0 + 1)
  have h3h_mem : 3 * h0 ∈ S_cand := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  obtain ⟨w0, hw0_mem, hw0_max⟩ := Finset.exists_max_image S_cand term ⟨3 * h0, h3h_mem⟩
  obtain ⟨hw0_ge1, hw0_lt_succ⟩ := Finset.mem_Ico.mp hw0_mem
  have hw0_le_3h : w0 ≤ 3 * h0 := Nat.lt_succ_iff.mp hw0_lt_succ
  have hterm0_le1 : term 0 ≤ 1 := by
    dsimp [term]
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul]
    exact pow_le_one₀ (by positivity) (by linarith)
  have hterm_w0_gt1 : 1 < term w0 := by
    by_contra hle1
    push Not at hle1
    have hall_le1 : ∀ j ∈ Finset.range (K + 1), term j ≤ 1 := by
      intro j hj
      have hjK : j ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      by_cases hj0 : j = 0
      · subst hj0; exact hterm0_le1
      · by_cases hj3 : j ≤ 3 * h0
        · have hjS : j ∈ S_cand := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
          exact le_trans (hw0_max j hjS) hle1
        · have h3le : 3 * h0 ≤ j := by omega
          have hEq : 3 * h0 + (j - 3 * h0) = j := Nat.add_sub_of_le h3le
          have h1 := htail_le (j - 3 * h0) (by omega)
          rw [hEq] at h1
          exact le_trans h1 (le_trans (hw0_max (3 * h0) h3h_mem) hle1)
    have hsum_le : ∑ j ∈ Finset.range (K + 1), term j ≤ ((K + 1 : ℕ) : ℝ) := by
      calc
        ∑ j ∈ Finset.range (K + 1), term j ≤ ∑ _j ∈ Finset.range (K + 1), (1 : ℝ) :=
          Finset.sum_le_sum hall_le1
        _ = ((K + 1 : ℕ) : ℝ) := by simp
    rw [hbinom_sum] at hsum_le
    dsimp [K] at hsum_le
    linarith
  refine ⟨K, w0, hw0_ge1, by dsimp [K]; omega, by dsimp [K]; omega, ?_⟩
  have hterm_rew :
      term w0 =
        ((K.choose w0 : ℕ) : ℝ) *
          ((Real.sqrt 3 / 2) ^ w0 * ((1 : ℝ) / 2) ^ (K - w0) *
            (1 - δ) ^ w0 * (1 - 3 * δ) ^ (K - w0)) := by
    dsimp [term, A, B]
    have hA2 : (Real.sqrt 3 * (1 - δ) / 2) ^ w0 =
        (Real.sqrt 3 / 2) ^ w0 * (1 - δ) ^ w0 := by
      rw [← mul_pow]
      congr 1; ring
    have hB2 : ((1 - 3 * δ) / 2) ^ (K - w0) =
        ((1 : ℝ) / 2) ^ (K - w0) * (1 - 3 * δ) ^ (K - w0) := by
      rw [← mul_pow]
      congr 1; ring
    rw [hA2, hB2]
    ring
  rwa [← hterm_rew]

/-- **Supercritical Quadratic-Logarithmic Walsh–Hadamard Rigidity Theorem over `𝔽₃`**:
For **every** error fraction `δ ∈ (0, (2 * √3 - 3) / 3)` (extending quadratic-logarithmic rigidity
strictly past the signed-column phase transition `δ_* = (2 - √3) / 3 ≈ 0.089316` by an exact
factor of `√3` up to `(2 * √3 - 3) / 3 ≈ 0.154701`), there exist `c > 0` and `N_min : ℕ` such that
for all `n ≥ N_min`,
`δ * (2 : ℝ) ^ (2 * n) < (matrixRigidity (walshHadamard (ZMod 3) n) ⌊c * (n : ℝ) ^ 2⌋₊ : ℝ)`. -/
theorem walshHadamard_ternary_quadratic_rigidity_below_supercritical_threshold
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < (2 * Real.sqrt 3 - 3) / 3) :
    ∃ (c : ℝ) (N_min : ℕ), 0 < c ∧
      ∀ n : ℕ, N_min ≤ n →
        δ * (2 : ℝ) ^ (2 * n) <
          (matrixRigidity (walshHadamard (ZMod 3) n) (Nat.floor (c * ((n : ℝ) ^ (2 : ℕ)))) : ℝ) := by
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hsqrt3_lt_two : Real.sqrt 3 < 2 := by
    by_contra hge; push Not at hge
    nlinarith only [hsq3, hge]
  have hδ_lt_third : δ < 1 / 3 := by linarith
  obtain ⟨k0, w0, hw0_pos, hw0_lt, h4w0, hblock_gt1⟩ :=
    exists_supercritical_shell_block hδ_pos hδ_lt
  let θ_0 : ℝ :=
    (Real.sqrt 3 / 2) ^ w0 * ((1 : ℝ) / 2) ^ (k0 - w0) *
      (1 - δ) ^ w0 * (1 - 3 * δ) ^ (k0 - w0)
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h1δ_pos : 0 < 1 - δ := by linarith
  have h3δ_pos : 0 < 1 - 3 * δ := by linarith
  have hθ0_pos : 0 < θ_0 := by dsimp [θ_0]; positivity
  -- `k0.choose w0 ≤ 2 ^ k0`, so `1 < k0.choose w0 * θ_0 ≤ 2 ^ k0 * θ_0`:
  have hchoose_le_2k0 : k0.choose w0 ≤ 2 ^ k0 := by
    have hsum : ∑ j ∈ Finset.range (k0 + 1), k0.choose j = 2 ^ k0 := Nat.sum_range_choose k0
    rw [← hsum]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hw0_lt.le))
  have h2θ0_ge_one : 1 ≤ (2 : ℝ) ^ k0 * θ_0 := by
    have hcast : ((k0.choose w0 : ℕ) : ℝ) ≤ (2 : ℝ) ^ k0 := by exact_mod_cast hchoose_le_2k0
    have hle := mul_le_mul_of_nonneg_right hcast hθ0_pos.le
    linarith [hblock_gt1]
  -- `k0.choose w0 * w0 ^ w0 * (k0 - w0) ^ (k0 - w0) ≤ k0 ^ k0`, so `1 < μ_0`:
  let μ_0 : ℝ :=
    (((k0 ^ k0 : ℕ) : ℝ) / (((w0 ^ w0) * ((k0 - w0) ^ (k0 - w0)) : ℕ) : ℝ)) * θ_0
  have hμ0_gt_one : 1 < μ_0 := by
    have hw_den_pos : 0 < (w0 ^ w0) * ((k0 - w0) ^ (k0 - w0)) :=
      Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
    have hsingle_nat :
        (k0.choose w0) * ((w0 ^ w0) * ((k0 - w0) ^ (k0 - w0))) ≤ k0 ^ k0 := by
      have hadd : w0 + (k0 - w0) = k0 := Nat.add_sub_of_le hw0_lt.le
      have hbinom := add_pow w0 (k0 - w0) k0
      rw [hadd] at hbinom
      rw [hbinom]
      have hmem : w0 ∈ Finset.range (k0 + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le hw0_lt.le)
      have hle :
          w0 ^ w0 * (k0 - w0) ^ (k0 - w0) * k0.choose w0 ≤
            ∑ j ∈ Finset.range (k0 + 1), w0 ^ j * (k0 - w0) ^ (k0 - j) * k0.choose j :=
        Finset.single_le_sum
          (f := fun j => w0 ^ j * (k0 - w0) ^ (k0 - j) * k0.choose j)
          (fun _ _ => Nat.zero_le _) hmem
      linarith [show (k0.choose w0) * ((w0 ^ w0) * ((k0 - w0) ^ (k0 - w0))) =
        w0 ^ w0 * (k0 - w0) ^ (k0 - w0) * k0.choose w0 by ring]
    have hdiv_ge :
        ((k0.choose w0 : ℕ) : ℝ) ≤
          (((k0 ^ k0 : ℕ) : ℝ) / (((w0 ^ w0) * ((k0 - w0) ^ (k0 - w0)) : ℕ) : ℝ)) := by
      rw [le_div_iff₀ (Nat.cast_pos.mpr hw_den_pos)]
      exact_mod_cast hsingle_nat
    exact lt_of_lt_of_le hblock_gt1 (mul_le_mul_of_nonneg_right hdiv_ge hθ0_pos.le)
  have hμ0_sq_gt_one : 1 < μ_0 ^ (2 : ℕ) :=
    one_lt_pow₀ hμ0_gt_one (by norm_num)
  let U : ℝ := (1 + μ_0 ^ (2 : ℕ)) / 2
  have hU_gt_one : 1 < U := by dsimp [U]; linarith
  have hU_lt_μ2 : U < μ_0 ^ (2 : ℕ) := by dsimp [U]; linarith
  have hratio_gt_one : 1 < (μ_0 ^ (2 : ℕ)) / U :=
    (one_lt_div (by linarith)).mpr hU_lt_μ2
  obtain ⟨a, ha_pos, ha_gt⟩ := bernoulli_pow_gt_shell (B := (μ_0 ^ (2 : ℕ)) / U) (M := 3) hratio_gt_one
  have hbase_cert : ((3 : ℝ) ^ (1 : ℕ)) * (U ^ a) ≤ μ_0 ^ (2 * a) := by
    rw [div_pow, ← pow_mul] at ha_gt
    rw [pow_one]
    exact ((lt_div_iff₀ (pow_pos (by linarith) a)).mp ha_gt).le
  let γ : ℝ := 1 - 3 * δ
  have hγ_pos : 0 < γ := h3δ_pos
  have hγ_le_one : γ ≤ 1 := by dsimp [γ]; linarith
  have hγ_sq : γ ^ (2 : ℕ) ≤ 1 - 3 * δ := by
    change γ ^ (2 : ℕ) ≤ γ
    nlinarith only [hγ_pos, hγ_le_one]
  let c_sig : ℝ := (1 : ℝ) / 2
  obtain ⟨g0, _, hg0_gt⟩ := bernoulli_pow_gt_shell (B := 2)
    (M := 2 / (γ * ((2 : ℝ) ^ k0 * θ_0))) (by norm_num)
  let g_min : ℕ := max 3 g0
  have hg_min_ge3 : 3 ≤ g_min := le_max_left 3 g0
  have hsig_tail : (1 / (γ * ((2 : ℝ) ^ k0 * θ_0))) * ((1 / 2 : ℝ) ^ g_min) ≤ 1 - c_sig := by
    have h2g_ge : (2 : ℝ) ^ g0 ≤ (2 : ℝ) ^ g_min :=
      pow_le_pow_right₀ (by norm_num) (le_max_right 3 g0)
    have h2g_gt : 2 / (γ * ((2 : ℝ) ^ k0 * θ_0)) < (2 : ℝ) ^ g_min :=
      lt_of_lt_of_le hg0_gt h2g_ge
    have hdenom_pos : 0 < γ * ((2 : ℝ) ^ k0 * θ_0) :=
      mul_pos hγ_pos (lt_of_lt_of_le zero_lt_one h2θ0_ge_one)
    have h2g_pos : 0 < (2 : ℝ) ^ g_min := by positivity
    rw [div_lt_iff₀ hdenom_pos] at h2g_gt
    dsimp [c_sig]
    rw [one_div_pow, mul_one_div, div_le_iff₀ h2g_pos]
    have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [h1, div_le_iff₀ hdenom_pos]
    linarith [h2g_gt]
  -- Choose `s_min ≥ 4` satisfying both `((s_min + 1) / s_min) ^ 2 ≤ U` and
  -- `((s_min * k0 + 1) / (c_sig * γ)) ^ 2 ≤ U ^ s_min`:
  let η_U : ℝ := U - 1
  have hηU_pos : 0 < η_U := by dsimp [η_U]; linarith
  let D : ℝ := c_sig * γ
  have hD_pos : 0 < D := mul_pos (by dsimp [c_sig]; norm_num) hγ_pos
  obtain ⟨s_min, hs_min_gt⟩ := exists_nat_gt
    (max 4 (max (3 / η_U) (24 * ((((k0 + 1 : ℕ) : ℝ) / D) ^ (2 : ℕ)) / (η_U ^ (3 : ℕ)) + 4)))
  have hs_min_ge4 : 4 ≤ s_min := by
    have : (4 : ℝ) < (s_min : ℝ) := lt_of_le_of_lt (le_max_left _ _) hs_min_gt
    have : 4 < s_min := by exact_mod_cast this
    omega
  have hs_min_pos : 1 ≤ s_min := by omega
  have hstep_U : (((s_min + 1 : ℕ) : ℝ) / (s_min : ℝ)) ^ (2 : ℕ) ≤ U := by
    have hsm_gt : 3 / η_U < (s_min : ℝ) :=
      lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hs_min_gt
    have hsm_pos : (0 : ℝ) < (s_min : ℝ) := Nat.cast_pos.mpr hs_min_pos
    have h3_lt : 3 < (s_min : ℝ) * η_U := (div_lt_iff₀ hηU_pos).mp hsm_gt
    have hsm_ge1 : (1 : ℝ) ≤ (s_min : ℝ) := by exact_mod_cast hs_min_pos
    rw [div_pow, div_le_iff₀ (pow_pos hsm_pos 2)]
    push_cast
    dsimp [η_U] at h3_lt
    nlinarith only [h3_lt, hsm_ge1]
  have hpoly_U : (((s_min * k0 + 1 : ℕ) : ℝ) / (c_sig * γ)) ^ (2 : ℕ) ≤ U ^ s_min := by
    change (((s_min * k0 + 1 : ℕ) : ℝ) / D) ^ (2 : ℕ) ≤ U ^ s_min
    have hU_eq : U = 1 + η_U := by dsimp [η_U]; ring
    rw [hU_eq]
    have hch3 := choose_term_le_one_add_pow hηU_pos.le s_min 3 (by omega)
    have h6ch3 :
        (6 : ℝ) * ((s_min.choose 3 : ℕ) : ℝ) =
          (s_min : ℝ) * ((s_min : ℝ) - 1) * ((s_min : ℝ) - 2) := by
      have hnat := choose_three_mul_six (s := s_min) (by omega)
      have h1 : 1 ≤ s_min := by omega
      have h2 : 2 ≤ s_min := by omega
      have hcast : ((6 * s_min.choose 3 : ℕ) : ℝ) = ((s_min * (s_min - 1) * (s_min - 2) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h1,
        Nat.cast_sub h2] at hcast
      simpa using hcast
    have hsm_ge4_r : (4 : ℝ) ≤ (s_min : ℝ) := by exact_mod_cast hs_min_ge4
    have hch3_ge : ((s_min : ℝ) ^ (3 : ℕ)) / 24 ≤ ((s_min.choose 3 : ℕ) : ℝ) := by
      have h1 : (s_min : ℝ) / 2 ≤ (s_min : ℝ) - 1 := by linarith
      have h2 : (s_min : ℝ) / 2 ≤ (s_min : ℝ) - 2 := by linarith
      have hm1 : (s_min : ℝ) * ((s_min : ℝ) / 2) ≤ (s_min : ℝ) * ((s_min : ℝ) - 1) :=
        mul_le_mul_of_nonneg_left h1 (by linarith)
      have hm2 :
          ((s_min : ℝ) * ((s_min : ℝ) / 2)) * ((s_min : ℝ) / 2) ≤
            ((s_min : ℝ) * ((s_min : ℝ) - 1)) * ((s_min : ℝ) - 2) :=
        mul_le_mul hm1 h2 (by linarith) (by nlinarith only [hsm_ge4_r])
      nlinarith only [hm2, h6ch3]
    have hsm_large :
        24 * ((((k0 + 1 : ℕ) : ℝ) / D) ^ (2 : ℕ)) / (η_U ^ (3 : ℕ)) < (s_min : ℝ) := by
      have := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hs_min_gt
      linarith
    have hmul_η3 :
        24 * ((((k0 + 1 : ℕ) : ℝ) / D) ^ (2 : ℕ)) < (s_min : ℝ) * (η_U ^ (3 : ℕ)) :=
      (div_lt_iff₀ (pow_pos hηU_pos 3)).mp hsm_large
    have hnum_le : (((s_min * k0 + 1 : ℕ) : ℝ) / D) ≤ (s_min : ℝ) * (((k0 + 1 : ℕ) : ℝ) / D) := by
      rw [← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ hD_pos.le
      push_cast
      nlinarith only [hsm_ge4_r]
    calc
      (((s_min * k0 + 1 : ℕ) : ℝ) / D) ^ (2 : ℕ)
        ≤ ((s_min : ℝ) * (((k0 + 1 : ℕ) : ℝ) / D)) ^ (2 : ℕ) :=
          pow_le_pow_left₀ (by positivity) hnum_le 2
      _ = ((s_min : ℝ) ^ (2 : ℕ)) * ((((k0 + 1 : ℕ) : ℝ) / D) ^ (2 : ℕ)) := mul_pow _ _ 2
      _ ≤ (((s_min : ℝ) ^ (3 : ℕ)) / 24) * (η_U ^ (3 : ℕ)) := by
          have hsm2_pos : 0 < (s_min : ℝ) ^ (2 : ℕ) := by positivity
          have hm := mul_lt_mul_of_pos_left hmul_η3 hsm2_pos
          nlinarith only [hm]
      _ ≤ ((s_min.choose 3 : ℕ) : ℝ) * (η_U ^ (3 : ℕ)) :=
          mul_le_mul_of_nonneg_right hch3_ge (by positivity)
      _ ≤ (1 + η_U) ^ s_min := hch3
  -- Set `c = 1 / (16 * k0 * a)` and `N_min = 4 * k0 * s_min + 4 * g_min + 24 * k0 + 32`:
  let c : ℝ := 1 / ((16 * k0 * a : ℕ) : ℝ)
  have hk0_pos : 1 ≤ k0 := by omega
  have hc_pos : 0 < c := by
    dsimp [c]
    have : 0 < 16 * k0 * a := Nat.mul_pos (Nat.mul_pos (by omega) hk0_pos) ha_pos
    exact one_div_pos.mpr (Nat.cast_pos.mpr this)
  let N_min : ℕ := 4 * k0 * s_min + 4 * g_min + 24 * k0 + 32
  refine ⟨c, N_min, hc_pos, ?_⟩
  intro n hn
  let s : ℕ := (n + 2 * k0) / (4 * k0)
  let r : ℕ := Nat.floor (c * ((n : ℝ) ^ (2 : ℕ)))
  let s_err : ℕ := Nat.floor (δ * (2 : ℝ) ^ (2 * n))
  have hs_err_le : (s_err : ℝ) ≤ δ * (2 : ℝ) ^ (2 * n) :=
    Nat.floor_le (by positivity)
  have h4k0_pos : 0 < 4 * k0 := by omega
  have hs_div_lo : n - 2 * k0 + 1 ≤ 4 * k0 * s := by
    have hmod : (n + 2 * k0) % (4 * k0) < 4 * k0 := Nat.mod_lt _ h4k0_pos
    have hdm := Nat.mod_add_div (n + 2 * k0) (4 * k0)
    dsimp [s] at hmod hdm ⊢
    omega
  have hs_div_hi : 4 * k0 * s ≤ n + 2 * k0 := by
    dsimp [s]
    exact Nat.mul_div_le (n + 2 * k0) (4 * k0)
  have hs_ge : s_min ≤ s := by
    have : 4 * k0 * s_min < 4 * k0 * s := by dsimp [N_min] at hn; omega
    exact le_of_lt ((Nat.mul_lt_mul_left h4k0_pos).mp this)
  have h2kn : 2 * (s * k0) ≤ n := by
    have : 4 * (s * k0) ≤ n + 2 * k0 := by linarith
    dsimp [N_min] at hn
    omega
  have hg_ge : g_min ≤ n - 2 * (s * k0) := by
    have : 4 * (s * k0) ≤ n + 2 * k0 := by linarith
    dsimp [N_min] at hn
    omega
  have hr_quad : a * r ≤ 1 * (s * (n - 2 * (s * k0) - 2)) := by
    have hr_real : (r : ℝ) ≤ c * ((n : ℝ) ^ (2 : ℕ)) :=
      Nat.floor_le (mul_nonneg hc_pos.le (sq_nonneg _))
    have h16_pos : (0 : ℝ) < ((16 * k0 * a : ℕ) : ℝ) := by
      have : 0 < 16 * k0 * a := Nat.mul_pos (Nat.mul_pos (by omega) hk0_pos) ha_pos
      exact Nat.cast_pos.mpr this
    have har_le_n2 : 16 * k0 * (a * r) ≤ n ^ (2 : ℕ) := by
      have hmul_r : (((16 * k0 * a : ℕ) : ℝ) * (r : ℝ)) ≤ (n : ℝ) ^ (2 : ℕ) := by
        dsimp [c] at hr_real
        have hm := mul_le_mul_of_nonneg_left hr_real h16_pos.le
        have hcancel :
            ((16 * k0 * a : ℕ) : ℝ) * ((1 / ((16 * k0 * a : ℕ) : ℝ)) * ((n : ℝ) ^ (2 : ℕ))) =
              (n : ℝ) ^ (2 : ℕ) := by
          field_simp [ne_of_gt h16_pos]
        linarith
      have hcast_nat : (((16 * k0 * (a * r) : ℕ) : ℝ)) ≤ ((n ^ (2 : ℕ) : ℕ) : ℝ) := by
        push_cast at hmul_r ⊢
        linarith
      exact_mod_cast hcast_nat
    have hsub1 : 2 * (s * k0) ≤ n := h2kn
    have hsub2 : 2 ≤ n - 2 * (s * k0) := le_trans (by omega : 2 ≤ g_min) hg_ge
    -- Show `n ^ 2 ≤ 16 * k0 * (s * (n - 2 * (s * k0) - 2))`:
    have hn2_le : n ^ (2 : ℕ) ≤ 16 * k0 * (s * (n - 2 * (s * k0) - 2)) := by
      have h2k_le_n : 2 * k0 ≤ n := by dsimp [N_min] at hn; omega
      have hn_ge_k_nat : 24 * k0 + 32 ≤ n := by dsimp [N_min] at hn; omega
      have hn_ge_k : 24 * (k0 : ℤ) + 32 ≤ (n : ℤ) := by exact_mod_cast hn_ge_k_nat
      zify [hsub1, hsub2, h2k_le_n] at hs_div_lo hs_div_hi ⊢
      let X : ℤ := 4 * (k0 : ℤ) * (s : ℤ)
      have hX_lo : (n : ℤ) - 2 * (k0 : ℤ) + 1 ≤ X := hs_div_lo
      have hX_hi : X ≤ (n : ℤ) + 2 * (k0 : ℤ) := hs_div_hi
      have hk0_z : (1 : ℤ) ≤ (k0 : ℤ) := by exact_mod_cast hk0_pos
      have hprod_eq :
          16 * (k0 : ℤ) * ((s : ℤ) * ((n : ℤ) - 2 * ((s : ℤ) * (k0 : ℤ)) - 2)) =
            2 * X * (2 * (n : ℤ) - X - 4) := by
        dsimp [X]; ring
      rw [hprod_eq]
      -- `2 * X * (2 * n - X - 4) - n ^ 2 = n ^ 2 - 8 * X - 2 * (X - n) ^ 2`:
      have hsq_bound : (X - (n : ℤ)) ^ (2 : ℕ) ≤ (2 * (k0 : ℤ)) ^ (2 : ℕ) := by
        nlinarith only [hX_lo, hX_hi]
      nlinarith only [hsq_bound, hX_hi, hn_ge_k, hk0_z]
    have h16_le : 16 * k0 * (a * r) ≤ 16 * k0 * (1 * (s * (n - 2 * (s * k0) - 2))) := by
      rw [one_mul]
      exact le_trans har_le_n2 hn2_le
    exact Nat.le_of_mul_le_mul_left h16_le (by omega : 0 < 16 * k0)
  have hlt_nat :
      s_err < matrixRigidity (walshHadamard (ZMod 3) n) r :=
    lt_rigidity_of_shell_asymptotic_cert hw0_pos hw0_lt h4w0 ha_pos hs_min_pos hg_min_ge3
      hδ_lt_third hγ_pos hγ_sq hθ0_pos (le_refl θ_0) h2θ0_ge_one rfl
      (by dsimp [c_sig]; norm_num) hsig_tail hbase_cert hstep_U hpoly_U
      hs_ge h2kn hg_ge hr_quad hs_err_le
  have hlt_add1 : δ * (2 : ℝ) ^ (2 * n) < (s_err : ℝ) + 1 := Nat.lt_floor_add_one _
  have hle_rig : (s_err : ℝ) + 1 ≤ (matrixRigidity (walshHadamard (ZMod 3) n) r : ℝ) := by
    exact_mod_cast Nat.add_one_le_iff.mpr hlt_nat
  exact lt_of_lt_of_le hlt_add1 hle_rig

end TruthMines.Results.ValiantMatrixRigidity
