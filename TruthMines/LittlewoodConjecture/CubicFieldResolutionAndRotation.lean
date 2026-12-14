import TruthMines.LittlewoodConjecture.ContinuedFractionBadCharacterizationAndPrimalPell

/-!
# Unconditional Cubic Number-Field Littlewood Resolution (`(∛2, ∛4)` & `ℚ(∛(m³ + 1))`) via Trigonometry-Free `SO(2, ℝ)` Rotation Crossing

This module establishes the unconditional resolution in `TruthMines.LittlewoodConjecture` of
`LittlewoodPair α β` across `ℚ`-linearly independent pairs where **both** `α` and `β` are explicit
algebraic irrationals (Cassels–Swinnerton-Dyer 1955 / Peck 1961 pure cubic regime), proved entirely
from first principles without complex numbers, trigonometric functions, or ergodic theory:

1. **Trigonometry-Free Aperiodic `SO(2, ℝ)` Linear-Form Crossing Theorem
   (`exists_so2Iter_linear_form_lt`)**:
   - Proves via finite `Fin M × Fin M` box-quantization pigeonhole, exact `SO(2, ℝ)` geometric-sum
     inversion `(I - P) ∑_{t=0}^{K-1} P^t w = w - P^K w` (`det(I - P) = (1 - a)² + b² > 0`), and
     bounded discrete step crossing that for every aperiodic planar rotation `(c, s)` (`c² + s² = 1`,
     `∀ k ≥ 1, so2Iter c s k ≠ (1, 0)`), every linear form `γ₁ x + γ₂ y` takes values `< δ` in
     absolute value infinitely often along the orbit.

2. **Exact Real Cube Roots & `ℚ`-Linear Independence of `{1, ∛(m³ + 1), ∛(m³ + 1)²}`
   (`realCubeRoot_pos_and_pow_three`, `cubic_rat_linear_independent`,
   `cbrt_succ_cube_rat_linear_independent`)**:
   - Constructs `realCubeRoot d` (`0 < θ`, `θ³ = d`) via intermediate-value theorem and proves that
     `{1, θ, θ²}` are linearly independent over `ℚ` whenever `d` is not a rational cube, holding
     unconditionally for every `d = m³ + 1` (`m ≥ 1`, including `d = 2`).

3. **Unconditional Resolution of `LittlewoodPair` on Every Pure Cubic Field `ℚ(∛(m³ + 1))` and
   Concrete Resolution of `(∛2, ∛4)` (`littlewoodPair_cbrt_succ_cube`,
   `littlewoodPair_pure_cubic_field`, `littlewoodPair_cbrt2_cbrt4`,
   `littlewoodPair_rat_cbrt2_field`)**:
   - Combines the norm-`1` shrinking unit `ε = θ - m ∈ (0, 1)` (`ε · R² = 1`,
     `R = √(θ² + m θ + m²)`), exact Galois-conjugate `SO(2, ℝ)` decomposition, algebraic
     aperiodicity (`0 < ε^k < 1` has no integer value), Cramer elimination across arbitrary bases in
     `ℚ(θ)`, and universal multiplicative dual transference (`littlewoodPair_iff_dualLittlewoodPair`)
     to prove `LittlewoodPair α β` unconditionally for **every** `α, β ∈ ℚ(∛(m³ + 1))` (`m ≥ 1`),
     and in particular for `(∛2, ∛4)` and all `(α, β) ∈ ℚ(∛2)²`.
-/

namespace TruthMines.LittlewoodConjecture

/-! ## Section 1: Trigonometry-Free Aperiodic `SO(2, ℝ)` Linear-Form Crossing Theorem -/

/-- Planar multiplication `(x₁, y₁) * (x₂, y₂) = (x₁ x₂ - y₁ y₂, x₁ y₂ + y₁ x₂)` on `ℝ × ℝ`. -/
def so2Mul (p q : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 * q.1 - p.2 * q.2, p.1 * q.2 + p.2 * q.1)

/-- `n`-th power `(c, s)^n` of an `SO(2, ℝ)` rotation starting at `(1, 0)`. -/
def so2Iter (c s : ℝ) : ℕ → ℝ × ℝ
  | 0 => (1, 0)
  | n + 1 => so2Mul (c, s) (so2Iter c s n)

private lemma so2Mul_assoc (p q r : ℝ × ℝ) :
    so2Mul (so2Mul p q) r = so2Mul p (so2Mul q r) := by
  ext <;> dsimp [so2Mul] <;> ring

private lemma so2Mul_comm (p q : ℝ × ℝ) :
    so2Mul p q = so2Mul q p := by
  ext <;> dsimp [so2Mul] <;> ring

private lemma so2Mul_one_left (p : ℝ × ℝ) :
    so2Mul (1, 0) p = p := by
  ext <;> dsimp [so2Mul] <;> ring

private lemma so2Mul_norm_sq (p q : ℝ × ℝ) :
    (so2Mul p q).1 ^ 2 + (so2Mul p q).2 ^ 2 =
      (p.1 ^ 2 + p.2 ^ 2) * (q.1 ^ 2 + q.2 ^ 2) := by
  dsimp [so2Mul]; ring

private lemma so2Mul_sub_norm_sq (u p q : ℝ × ℝ) :
    ((so2Mul u p).1 - (so2Mul u q).1) ^ 2 + ((so2Mul u p).2 - (so2Mul u q).2) ^ 2 =
      (u.1 ^ 2 + u.2 ^ 2) * ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) := by
  dsimp [so2Mul]; ring

theorem so2Iter_norm_sq {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (n : ℕ) :
    (so2Iter c s n).1 ^ 2 + (so2Iter c s n).2 ^ 2 = 1 := by
  induction n with
  | zero => dsimp [so2Iter]; norm_num
  | succ m ih =>
      dsimp [so2Iter]
      rw [so2Mul_norm_sq, hcs, ih, one_mul]

theorem so2Iter_abs_le_one {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (n : ℕ) :
    |(so2Iter c s n).1| ≤ 1 ∧ |(so2Iter c s n).2| ≤ 1 := by
  have hn := so2Iter_norm_sq hcs n
  have hx : (so2Iter c s n).1 ^ 2 ≤ 1 ^ 2 := by nlinarith [sq_nonneg (so2Iter c s n).2]
  have hy : (so2Iter c s n).2 ^ 2 ≤ 1 ^ 2 := by nlinarith [sq_nonneg (so2Iter c s n).1]
  exact ⟨abs_le.mpr (abs_le_of_sq_le_sq' hx zero_le_one),
    abs_le.mpr (abs_le_of_sq_le_sq' hy zero_le_one)⟩

private lemma so2Iter_add (c s : ℝ) (m n : ℕ) :
    so2Iter c s (m + n) = so2Mul (so2Iter c s m) (so2Iter c s n) := by
  induction m with
  | zero => dsimp [so2Iter]; simp [so2Mul_one_left]
  | succ t ih =>
      rw [Nat.succ_add]
      dsimp [so2Iter]
      rw [ih, so2Mul_assoc]

private lemma so2Iter_mul (c s : ℝ) (k m : ℕ) :
    so2Iter c s (k * m) = so2Iter (so2Iter c s k).1 (so2Iter c s k).2 m := by
  induction m with
  | zero => rfl
  | succ t ih =>
      rw [Nat.mul_succ, add_comm (k * t) k, so2Iter_add]
      dsimp [so2Iter]
      rw [← ih]

/-- Quantizes `x ∈ [-1, 1]` into `Fin M` (`M ≥ 1`) with bin width `2 / M`. -/
private noncomputable def unitIntervalBin {M : ℕ} (hM : 1 ≤ M) (x : ℝ) : Fin M :=
  ⟨min (M - 1) ⌊((x + 1) / 2) * (M : ℝ)⌋₊, by omega⟩

private lemma unitIntervalBin_close {M : ℕ} (hM : 1 ≤ M) {x₁ x₂ : ℝ}
    (hx₁ : |x₁| ≤ 1) (hx₂ : |x₂| ≤ 1)
    (heq : unitIntervalBin hM x₁ = unitIntervalBin hM x₂) :
    |x₁ - x₂| ≤ 2 / (M : ℝ) := by
  let b : ℕ := (unitIntervalBin hM x₁).val
  have hb₂ : (unitIntervalBin hM x₂).val = b := by rw [← heq]
  have hbounds : ∀ x : ℝ, |x| ≤ 1 → (unitIntervalBin hM x).val = b →
      (b : ℝ) ≤ ((x + 1) / 2) * (M : ℝ) ∧ ((x + 1) / 2) * (M : ℝ) ≤ (b : ℝ) + 1 := by
    intro x hx hval
    have hx_lo : -1 ≤ x := (abs_le.mp hx).1
    have hx_hi : x ≤ 1 := (abs_le.mp hx).2
    have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    have hy_nn : 0 ≤ ((x + 1) / 2) * (M : ℝ) :=
      mul_nonneg (by linarith) hM_nn
    have hy_hi : ((x + 1) / 2) * (M : ℝ) ≤ (M : ℝ) := by
      have : (x + 1) / 2 ≤ 1 := by linarith
      nlinarith
    dsimp [unitIntervalBin] at hval
    rcases le_or_gt ⌊((x + 1) / 2) * (M : ℝ)⌋₊ (M - 1) with hle | hgt
    · have hb_eq : ⌊((x + 1) / 2) * (M : ℝ)⌋₊ = b := by
        rw [min_eq_right hle] at hval; exact hval
      rw [← hb_eq]
      refine ⟨Nat.floor_le hy_nn, le_of_lt ?_⟩
      simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (((x + 1) / 2) * (M : ℝ))
    · have hb_eq : M - 1 = b := by
        rw [min_eq_left (le_of_lt hgt)] at hval; exact hval
      rw [← hb_eq]
      have hcast : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
        rw [Nat.cast_sub hM]; simp
      rw [hcast]
      have hfloor_ge : (M : ℝ) ≤ (⌊((x + 1) / 2) * (M : ℝ)⌋₊ : ℝ) := by
        exact_mod_cast (show M ≤ ⌊((x + 1) / 2) * (M : ℝ)⌋₊ by omega)
      have hfloor_le : (⌊((x + 1) / 2) * (M : ℝ)⌋₊ : ℝ) ≤ ((x + 1) / 2) * (M : ℝ) :=
        Nat.floor_le hy_nn
      exact ⟨by linarith, by linarith⟩
  rcases hbounds x₁ hx₁ rfl with ⟨h1_lo, h1_hi⟩
  rcases hbounds x₂ hx₂ hb₂ with ⟨h2_lo, h2_hi⟩
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hmul_abs : |(x₁ - x₂) * (M : ℝ)| ≤ 2 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  rw [abs_mul, abs_of_pos hM_pos] at hmul_abs
  exact (le_div_iff₀ hM_pos).mpr hmul_abs

/-- Uniform geometric-series bound on `∑_{t=0}^{K-1} (a, b)^{m₀ + t}` for `(a, b) ∈ S¹ \ {(1, 0)}`. -/
private lemma so2Iter_sum_abs_le {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1)
    (hne : (a, b) ≠ (1, 0)) (γ₁ γ₂ : ℝ) (m₀ K : ℕ) :
    let d_sq : ℝ := (1 - a) ^ 2 + b ^ 2
    0 < d_sq ∧
    |∑ t ∈ Finset.range K,
        (γ₁ * (so2Iter a b (m₀ + t)).1 + γ₂ * (so2Iter a b (m₀ + t)).2)| ≤
      6 * (|γ₁| + |γ₂|) / d_sq := by
  let d_sq : ℝ := (1 - a) ^ 2 + b ^ 2
  have hd_pos : 0 < d_sq := by
    by_contra hnot
    have hd_le : d_sq ≤ 0 := le_of_not_gt hnot
    have h1 : (1 - a) ^ 2 = 0 := by nlinarith [sq_nonneg (1 - a), sq_nonneg b]
    have h2 : b ^ 2 = 0 := by nlinarith [sq_nonneg (1 - a), sq_nonneg b]
    exact hne (Prod.ext (by nlinarith) (by nlinarith))
  refine ⟨hd_pos, ?_⟩
  let Sx : ℝ := ∑ t ∈ Finset.range K, (so2Iter a b (m₀ + t)).1
  let Sy : ℝ := ∑ t ∈ Finset.range K, (so2Iter a b (m₀ + t)).2
  have hstep_x : ∀ t : ℕ,
      (1 - a) * (so2Iter a b (m₀ + t)).1 + b * (so2Iter a b (m₀ + t)).2 =
        (so2Iter a b (m₀ + t)).1 - (so2Iter a b (m₀ + (t + 1))).1 := by
    intro t
    rw [show m₀ + (t + 1) = (m₀ + t) + 1 by omega]
    dsimp [so2Iter, so2Mul]; ring
  have hstep_y : ∀ t : ℕ,
      -b * (so2Iter a b (m₀ + t)).1 + (1 - a) * (so2Iter a b (m₀ + t)).2 =
        (so2Iter a b (m₀ + t)).2 - (so2Iter a b (m₀ + (t + 1))).2 := by
    intro t
    rw [show m₀ + (t + 1) = (m₀ + t) + 1 by omega]
    dsimp [so2Iter, so2Mul]; ring
  let Δx : ℝ := (so2Iter a b m₀).1 - (so2Iter a b (m₀ + K)).1
  let Δy : ℝ := (so2Iter a b m₀).2 - (so2Iter a b (m₀ + K)).2
  have htel_x : (1 - a) * Sx + b * Sy = Δx := by
    have hsum :
        ∑ t ∈ Finset.range K,
            ((1 - a) * (so2Iter a b (m₀ + t)).1 + b * (so2Iter a b (m₀ + t)).2) =
          (1 - a) * Sx + b * Sy := by
      dsimp [Sx, Sy]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [← hsum, Finset.sum_congr rfl (fun t _ => hstep_x t)]
    simpa [Δx, add_zero] using
      (Finset.sum_range_sub' (fun t => (so2Iter a b (m₀ + t)).1) K)
  have htel_y : -b * Sx + (1 - a) * Sy = Δy := by
    have hsum :
        ∑ t ∈ Finset.range K,
            (-b * (so2Iter a b (m₀ + t)).1 + (1 - a) * (so2Iter a b (m₀ + t)).2) =
          -b * Sx + (1 - a) * Sy := by
      dsimp [Sx, Sy]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [← hsum, Finset.sum_congr rfl (fun t _ => hstep_y t)]
    simpa [Δy, add_zero] using
      (Finset.sum_range_sub' (fun t => (so2Iter a b (m₀ + t)).2) K)
  have hSx_eq : d_sq * Sx = (1 - a) * Δx - b * Δy := by
    dsimp [d_sq]; linear_combination (1 - a) * htel_x - b * htel_y
  have hSy_eq : d_sq * Sy = b * Δx + (1 - a) * Δy := by
    dsimp [d_sq]; linear_combination b * htel_x + (1 - a) * htel_y
  have ha_abs : |a| ≤ 1 := by
    have : a ^ 2 ≤ 1 ^ 2 := by nlinarith [sq_nonneg b]
    exact abs_le.mpr (abs_le_of_sq_le_sq' this zero_le_one)
  have hb_abs : |b| ≤ 1 := by
    have : b ^ 2 ≤ 1 ^ 2 := by nlinarith [sq_nonneg a]
    exact abs_le.mpr (abs_le_of_sq_le_sq' this zero_le_one)
  have h1a_abs : |1 - a| ≤ 2 :=
    abs_le.mpr ⟨by linarith [(abs_le.mp ha_abs).2], by linarith [(abs_le.mp ha_abs).1]⟩
  have hΔx_abs : |Δx| ≤ 2 := by
    dsimp [Δx]
    have h0 := (so2Iter_abs_le_one hab m₀).1
    have hK := (so2Iter_abs_le_one hab (m₀ + K)).1
    exact abs_le.mpr ⟨by linarith [(abs_le.mp h0).1, (abs_le.mp hK).2],
      by linarith [(abs_le.mp h0).2, (abs_le.mp hK).1]⟩
  have hΔy_abs : |Δy| ≤ 2 := by
    dsimp [Δy]
    have h0 := (so2Iter_abs_le_one hab m₀).2
    have hK := (so2Iter_abs_le_one hab (m₀ + K)).2
    exact abs_le.mpr ⟨by linarith [(abs_le.mp h0).1, (abs_le.mp hK).2],
      by linarith [(abs_le.mp h0).2, (abs_le.mp hK).1]⟩
  have hSx_le : d_sq * |Sx| ≤ 6 := by
    have h1 : |d_sq * Sx| = d_sq * |Sx| := by rw [abs_mul, abs_of_pos hd_pos]
    rw [← h1, hSx_eq]
    calc |(1 - a) * Δx - b * Δy|
        ≤ |(1 - a) * Δx| + |b * Δy| := abs_sub _ _
      _ = |1 - a| * |Δx| + |b| * |Δy| := by rw [abs_mul, abs_mul]
      _ ≤ 2 * 2 + 1 * 2 :=
          add_le_add (mul_le_mul h1a_abs hΔx_abs (abs_nonneg _) (by norm_num))
            (mul_le_mul hb_abs hΔy_abs (abs_nonneg _) (by norm_num))
      _ = 6 := by norm_num
  have hSy_le : d_sq * |Sy| ≤ 6 := by
    have h1 : |d_sq * Sy| = d_sq * |Sy| := by rw [abs_mul, abs_of_pos hd_pos]
    rw [← h1, hSy_eq]
    calc |b * Δx + (1 - a) * Δy|
        ≤ |b * Δx| + |(1 - a) * Δy| := abs_add_le _ _
      _ = |b| * |Δx| + |1 - a| * |Δy| := by rw [abs_mul, abs_mul]
      _ ≤ 1 * 2 + 2 * 2 :=
          add_le_add (mul_le_mul hb_abs hΔx_abs (abs_nonneg _) (by norm_num))
            (mul_le_mul h1a_abs hΔy_abs (abs_nonneg _) (by norm_num))
      _ = 6 := by norm_num
  have hlin_sum :
      ∑ t ∈ Finset.range K,
          (γ₁ * (so2Iter a b (m₀ + t)).1 + γ₂ * (so2Iter a b (m₀ + t)).2) =
        γ₁ * Sx + γ₂ * Sy := by
    dsimp [Sx, Sy]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hlin_sum, le_div_iff₀ hd_pos]
  calc |γ₁ * Sx + γ₂ * Sy| * d_sq
      ≤ (|γ₁| * |Sx| + |γ₂| * |Sy|) * d_sq := by
        have htri : |γ₁ * Sx + γ₂ * Sy| ≤ |γ₁| * |Sx| + |γ₂| * |Sy| := by
          calc |γ₁ * Sx + γ₂ * Sy| ≤ |γ₁ * Sx| + |γ₂ * Sy| := abs_add_le _ _
            _ = |γ₁| * |Sx| + |γ₂| * |Sy| := by rw [abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_right htri (le_of_lt hd_pos)
    _ = |γ₁| * (d_sq * |Sx|) + |γ₂| * (d_sq * |Sy|) := by ring
    _ ≤ |γ₁| * 6 + |γ₂| * 6 :=
        add_le_add (mul_le_mul_of_nonneg_left hSx_le (abs_nonneg _))
          (mul_le_mul_of_nonneg_left hSy_le (abs_nonneg _))
    _ = 6 * (|γ₁| + |γ₂|) := by ring

/-- **Trigonometry-Free Aperiodic `SO(2, ℝ)` Linear-Form Crossing Theorem**:
if `c² + s² = 1` and `(c, s)^k ≠ (1, 0)` for all `k ≥ 1`, then every linear form `γ₁ x + γ₂ y`
takes values `< δ` in absolute value at arbitrarily large iterates `n ≥ N`. -/
theorem exists_so2Iter_linear_form_lt {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1)
    (haper : ∀ k : ℕ, 1 ≤ k → so2Iter c s k ≠ (1, 0))
    (γ₁ γ₂ : ℝ) {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ |γ₁ * (so2Iter c s n).1 + γ₂ * (so2Iter c s n).2| < δ := by
  classical
  let G : ℝ := |γ₁| + |γ₂| + 1
  have hG_pos : 0 < G := by dsimp [G]; positivity
  obtain ⟨M, hM_gt⟩ := exists_nat_gt (4 * G / δ)
  have hM1 : 1 ≤ M := by
    have hpos : (0 : ℝ) < (M : ℝ) := lt_trans (div_pos (by positivity) hδ) hM_gt
    have : 0 < M := by exact_mod_cast hpos
    omega
  let Φ : Fin (M * M + 1) → Fin M × Fin M := fun idx =>
    (unitIntervalBin hM1 (so2Iter c s idx.val).1,
     unitIntervalBin hM1 (so2Iter c s idx.val).2)
  have hcard : Fintype.card (Fin M × Fin M) < Fintype.card (Fin (M * M + 1)) := by
    simp [Fintype.card_prod, Fintype.card_fin]
  obtain ⟨idx₁, idx₂, hne_idx, hΦ_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt Φ hcard
  obtain ⟨i, j, hij_lt, hbin_eq⟩ :
      ∃ i j : ℕ, i < j ∧
        unitIntervalBin hM1 (so2Iter c s i).1 = unitIntervalBin hM1 (so2Iter c s j).1 ∧
        unitIntervalBin hM1 (so2Iter c s i).2 = unitIntervalBin hM1 (so2Iter c s j).2 := by
    rcases lt_trichotomy idx₁.val idx₂.val with hlt | heq | hgt
    · exact ⟨idx₁.val, idx₂.val, hlt, congrArg Prod.fst hΦ_eq, congrArg Prod.snd hΦ_eq⟩
    · exact False.elim (hne_idx (Fin.ext heq))
    · exact ⟨idx₂.val, idx₁.val, hgt,
        (congrArg Prod.fst hΦ_eq).symm, (congrArg Prod.snd hΦ_eq).symm⟩
  let k : ℕ := j - i
  have hk1 : 1 ≤ k := by omega
  let a : ℝ := (so2Iter c s k).1
  let b : ℝ := (so2Iter c s k).2
  have hab : a ^ 2 + b ^ 2 = 1 := so2Iter_norm_sq hcs k
  have hab_ne : (a, b) ≠ (1, 0) := haper k hk1
  have hstep_sq : (a - 1) ^ 2 + b ^ 2 ≤ 8 / (M : ℝ) ^ 2 := by
    have hj_eq : j = i + k := by omega
    have hiter_j : so2Iter c s j = so2Mul (so2Iter c s i) (a, b) := by
      rw [hj_eq, add_comm i k, so2Iter_add, so2Mul_comm]
    have hnorm_i : (so2Iter c s i).1 ^ 2 + (so2Iter c s i).2 ^ 2 = 1 := so2Iter_norm_sq hcs i
    have hiso := so2Mul_sub_norm_sq (so2Iter c s i) (a, b) (1, 0)
    rw [so2Mul_comm (so2Iter c s i) (1, 0), so2Mul_one_left, hnorm_i, one_mul, ← hiter_j] at hiso
    dsimp at hiso
    rw [sub_zero] at hiso
    have hdx : |(so2Iter c s j).1 - (so2Iter c s i).1| ≤ 2 / (M : ℝ) := by
      rw [abs_sub_comm]
      exact unitIntervalBin_close hM1 (so2Iter_abs_le_one hcs i).1
        (so2Iter_abs_le_one hcs j).1 hbin_eq.1
    have hdy : |(so2Iter c s j).2 - (so2Iter c s i).2| ≤ 2 / (M : ℝ) := by
      rw [abs_sub_comm]
      exact unitIntervalBin_close hM1 (so2Iter_abs_le_one hcs i).2
        (so2Iter_abs_le_one hcs j).2 hbin_eq.2
    have hdx2 : ((so2Iter c s j).1 - (so2Iter c s i).1) ^ 2 ≤ (2 / (M : ℝ)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdx 2
    have hdy2 : ((so2Iter c s j).2 - (so2Iter c s i).2) ^ 2 ≤ (2 / (M : ℝ)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdy 2
    rw [← hiso]
    calc ((so2Iter c s j).1 - (so2Iter c s i).1) ^ 2 +
          ((so2Iter c s j).2 - (so2Iter c s i).2) ^ 2
        ≤ (2 / (M : ℝ)) ^ 2 + (2 / (M : ℝ)) ^ 2 := add_le_add hdx2 hdy2
      _ = 8 / (M : ℝ) ^ 2 := by ring
  let f : ℕ → ℝ := fun m => γ₁ * (so2Iter a b m).1 + γ₂ * (so2Iter a b m).2
  have hf_step : ∀ m : ℕ, |f (m + 1) - f m| < δ := by
    intro m
    have hnorm_m : (so2Iter a b m).1 ^ 2 + (so2Iter a b m).2 ^ 2 = 1 := so2Iter_norm_sq hab m
    have hsub_m :
        ((so2Iter a b (m + 1)).1 - (so2Iter a b m).1) ^ 2 +
          ((so2Iter a b (m + 1)).2 - (so2Iter a b m).2) ^ 2 = (a - 1) ^ 2 + b ^ 2 := by
      have h1 : so2Iter a b (m + 1) = so2Mul (so2Iter a b m) (a, b) := by
        dsimp [so2Iter]; exact so2Mul_comm (a, b) _
      have h0 : so2Iter a b m = so2Mul (so2Iter a b m) (1, 0) := by
        rw [so2Mul_comm, so2Mul_one_left]
      have hiso := so2Mul_sub_norm_sq (so2Iter a b m) (a, b) (1, 0)
      rw [← h1, ← h0, hnorm_m, one_mul] at hiso
      dsimp at hiso
      rw [sub_zero] at hiso
      exact hiso
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
    have h3_sq : (a - 1) ^ 2 + b ^ 2 < (3 / (M : ℝ)) ^ 2 := by
      have h89 : 8 / (M : ℝ) ^ 2 < (3 / (M : ℝ)) ^ 2 := by
        have : (3 / (M : ℝ)) ^ 2 = 9 / (M : ℝ) ^ 2 := by ring
        rw [this]
        exact div_lt_div_of_pos_right (by norm_num) (sq_pos_of_pos hM_pos)
      exact lt_of_le_of_lt hstep_sq h89
    have hx_le : |(so2Iter a b (m + 1)).1 - (so2Iter a b m).1| ≤ 3 / (M : ℝ) := by
      have hsq : ((so2Iter a b (m + 1)).1 - (so2Iter a b m).1) ^ 2 ≤ (3 / (M : ℝ)) ^ 2 := by
        nlinarith [sq_nonneg ((so2Iter a b (m + 1)).2 - (so2Iter a b m).2)]
      exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (by positivity))
    have hy_le : |(so2Iter a b (m + 1)).2 - (so2Iter a b m).2| ≤ 3 / (M : ℝ) := by
      have hsq : ((so2Iter a b (m + 1)).2 - (so2Iter a b m).2) ^ 2 ≤ (3 / (M : ℝ)) ^ 2 := by
        nlinarith [sq_nonneg ((so2Iter a b (m + 1)).1 - (so2Iter a b m).1)]
      exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (by positivity))
    have hdiff_eq :
        f (m + 1) - f m =
          γ₁ * ((so2Iter a b (m + 1)).1 - (so2Iter a b m).1) +
            γ₂ * ((so2Iter a b (m + 1)).2 - (so2Iter a b m).2) := by
      dsimp [f]; ring
    have h4G_lt : 4 * G / (M : ℝ) < δ := (div_lt_iff₀ hM_pos).mpr
      (by have := (div_lt_iff₀ hδ).mp hM_gt; linarith)
    calc |f (m + 1) - f m|
        ≤ |γ₁ * ((so2Iter a b (m + 1)).1 - (so2Iter a b m).1)| +
            |γ₂ * ((so2Iter a b (m + 1)).2 - (so2Iter a b m).2)| := by
          rw [hdiff_eq]; exact abs_add_le _ _
      _ = |γ₁| * |(so2Iter a b (m + 1)).1 - (so2Iter a b m).1| +
            |γ₂| * |(so2Iter a b (m + 1)).2 - (so2Iter a b m).2| := by
          rw [abs_mul, abs_mul]
      _ ≤ |γ₁| * (3 / (M : ℝ)) + |γ₂| * (3 / (M : ℝ)) :=
          add_le_add (mul_le_mul_of_nonneg_left hx_le (abs_nonneg _))
            (mul_le_mul_of_nonneg_left hy_le (abs_nonneg _))
      _ = (3 * (|γ₁| + |γ₂|)) / (M : ℝ) := by ring
      _ < (4 * G) / (M : ℝ) := by
          refine div_lt_div_of_pos_right ?_ hM_pos
          dsimp [G]; linarith [abs_nonneg γ₁, abs_nonneg γ₂]
      _ < δ := h4G_lt
  let B₀ : ℝ := 6 * (|γ₁| + |γ₂|) / ((1 - a) ^ 2 + b ^ 2)
  have hsum_bound : ∀ m₀ K : ℕ, |∑ t ∈ Finset.range K, f (m₀ + t)| ≤ B₀ :=
    fun m₀ K => (so2Iter_sum_abs_le hab hab_ne γ₁ γ₂ m₀ K).2
  have hex_lt_δ : ∃ t : ℕ, f (N + t) < δ := by
    by_contra hnot
    have hge : ∀ t : ℕ, δ ≤ f (N + t) := fun t => le_of_not_gt (fun h => hnot ⟨t, h⟩)
    obtain ⟨K, hK_gt⟩ := exists_nat_gt (B₀ / δ)
    have hsum_ge : (K : ℝ) * δ ≤ ∑ t ∈ Finset.range K, f (N + t) := by
      calc (K : ℝ) * δ = ∑ _t ∈ Finset.range K, δ := by simp [Finset.sum_const]
        _ ≤ ∑ t ∈ Finset.range K, f (N + t) := Finset.sum_le_sum (fun t _ => hge t)
    have hsum_le : ∑ t ∈ Finset.range K, f (N + t) ≤ B₀ :=
      (abs_le.mp (hsum_bound N K)).2
    have hKδ_gt : B₀ < (K : ℝ) * δ := (div_lt_iff₀ hδ).mp hK_gt
    linarith
  rcases hex_lt_δ with ⟨t₁, ht₁⟩
  let m₁ : ℕ := N + t₁
  have hm₁_ge : N ≤ m₁ := Nat.le_add_right N t₁
  by_cases hgt_neg : -δ < f m₁
  · refine ⟨k * m₁, le_trans hm₁_ge (Nat.le_mul_of_pos_left m₁ hk1), ?_⟩
    rw [so2Iter_mul]
    exact abs_lt.mpr ⟨hgt_neg, ht₁⟩
  · have hm₁_le : f m₁ ≤ -δ := le_of_not_gt hgt_neg
    have hex_gt_neg : ∃ t : ℕ, -δ < f (m₁ + t) := by
      by_contra hnot
      have hle : ∀ t : ℕ, f (m₁ + t) ≤ -δ := fun t => le_of_not_gt (fun h => hnot ⟨t, h⟩)
      obtain ⟨K, hK_gt⟩ := exists_nat_gt (B₀ / δ)
      have hsum_le : ∑ t ∈ Finset.range K, f (m₁ + t) ≤ -((K : ℝ) * δ) := by
        calc ∑ t ∈ Finset.range K, f (m₁ + t)
            ≤ ∑ _t ∈ Finset.range K, (-δ) := Finset.sum_le_sum (fun t _ => hle t)
          _ = -((K : ℝ) * δ) := by simp [Finset.sum_const]
      have hsum_ge : -B₀ ≤ ∑ t ∈ Finset.range K, f (m₁ + t) :=
        (abs_le.mp (hsum_bound m₁ K)).1
      have hKδ_gt : B₀ < (K : ℝ) * δ := (div_lt_iff₀ hδ).mp hK_gt
      linarith
    let t₂ : ℕ := Nat.find hex_gt_neg
    have ht₂_gt : -δ < f (m₁ + t₂) := Nat.find_spec hex_gt_neg
    have ht₂_pos : 1 ≤ t₂ := by
      by_contra h0
      have : t₂ = 0 := by omega
      rw [this, add_zero] at ht₂_gt
      linarith
    have hprev_le : f (m₁ + (t₂ - 1)) ≤ -δ :=
      le_of_not_gt (Nat.find_min hex_gt_neg (show t₂ - 1 < t₂ by omega))
    have hidx : m₁ + t₂ = (m₁ + (t₂ - 1)) + 1 := by omega
    have hstep_t₂ : |f (m₁ + t₂) - f (m₁ + (t₂ - 1))| < δ := by
      rw [hidx]; exact hf_step (m₁ + (t₂ - 1))
    have ht₂_lt : f (m₁ + t₂) < δ := by
      have hhi := (abs_lt.mp hstep_t₂).2
      linarith
    refine ⟨k * (m₁ + t₂),
      le_trans (le_trans hm₁_ge (Nat.le_add_right m₁ t₂)) (Nat.le_mul_of_pos_left _ hk1), ?_⟩
    rw [so2Iter_mul]
    exact abs_lt.mpr ⟨ht₂_gt, ht₂_lt⟩

/-! ## Section 2: Real Cube Roots & `ℚ`-Linear Independence of `{1, ∛(m³ + 1), ∛(m³ + 1)²}` -/

private lemma exists_realCubeRoot {d : ℕ} (hd : 1 ≤ d) :
    ∃ θ : ℝ, 0 < θ ∧ θ ^ 3 = (d : ℝ) := by
  have hcont : ContinuousOn (fun x : ℝ => x ^ 3) (Set.Icc 0 (d : ℝ)) :=
    (continuous_pow 3).continuousOn
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_sq : (d : ℝ) ≤ (d : ℝ) ^ 2 := by
    simpa [sq] using le_mul_of_one_le_right (Nat.cast_nonneg d) hd_ge1
  have hd_le_pow : (d : ℝ) ≤ (d : ℝ) ^ 3 := by
    rw [pow_succ]; exact le_trans hd_sq (le_mul_of_one_le_right (sq_nonneg _) hd_ge1)
  have hmem : (d : ℝ) ∈ Set.Icc ((0 : ℝ) ^ 3) ((d : ℝ) ^ 3) :=
    ⟨by simp, hd_le_pow⟩
  obtain ⟨θ, hθ_Icc, hθ_pow⟩ := intermediate_value_Icc (Nat.cast_nonneg d) hcont hmem
  have hθ_pos : 0 < θ := by
    rcases eq_or_lt_of_le hθ_Icc.1 with rfl | hlt
    · norm_num at hθ_pow; linarith
    · exact hlt
  exact ⟨θ, hθ_pos, hθ_pow⟩

/-- The unique positive real cube root `∛d` (`d ≥ 1`). -/
noncomputable def realCubeRoot (d : ℕ) : ℝ :=
  open Classical in
  if hd : 1 ≤ d then Classical.choose (exists_realCubeRoot hd) else 0

theorem realCubeRoot_pos_and_pow_three {d : ℕ} (hd : 1 ≤ d) :
    0 < realCubeRoot d ∧ (realCubeRoot d) ^ 3 = (d : ℝ) := by
  dsimp [realCubeRoot]
  simp only [hd, ↓reduceDIte]
  exact Classical.choose_spec (exists_realCubeRoot hd)

/-- General `ℚ`-linear independence criterion for `{1, θ, θ²}` when `θ³ = d` has no rational root. -/
theorem cubic_rat_linear_independent {d : ℚ} {θ : ℝ}
    (hθ : θ ^ 3 = (d : ℝ)) (hnorat : ∀ r : ℚ, r ^ 3 ≠ d)
    (c₀ c₁ c₂ : ℚ)
    (hrel : (c₀ : ℝ) + (c₁ : ℝ) * θ + (c₂ : ℝ) * θ ^ 2 = 0) :
    c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 := by
  by_cases hc₂ : c₂ = 0
  · subst hc₂
    by_cases hc₁ : c₁ = 0
    · subst hc₁
      have hc₀ : (c₀ : ℝ) = 0 := by simpa using hrel
      exact ⟨by exact_mod_cast hc₀, rfl, rfl⟩
    · exfalso
      have hc₁_ne : (c₁ : ℝ) ≠ 0 := by exact_mod_cast hc₁
      have hθ_eq : θ = ((-c₀ / c₁ : ℚ) : ℝ) := by
        rw [Rat.cast_zero, zero_mul, add_zero] at hrel
        rw [Rat.cast_div, Rat.cast_neg, eq_div_iff hc₁_ne]
        linarith
      have hpow : (((-c₀ / c₁ : ℚ) : ℝ)) ^ 3 = (d : ℝ) := by
        rw [← hθ_eq, hθ]
      exact hnorat (-c₀ / c₁) (by exact_mod_cast hpow)
  · exfalso
    let u : ℚ := c₁ / c₂
    let v : ℚ := c₀ / c₂
    have hc₂_ne : (c₂ : ℝ) ≠ 0 := by exact_mod_cast hc₂
    have hmonic : θ ^ 2 + (u : ℝ) * θ + (v : ℝ) = 0 := by
      dsimp [u, v]; push_cast
      field_simp [hc₂_ne]
      linarith
    have hlin : ((u ^ 2 - v : ℚ) : ℝ) * θ = ((d - u * v : ℚ) : ℝ) := by
      push_cast
      linear_combination hθ - (θ - (u : ℝ)) * hmonic
    by_cases huv : u ^ 2 - v = 0
    · have hv_eq : v = u ^ 2 := by linarith
      have hd_uv : ((d - u * v : ℚ) : ℝ) = 0 := by
        rw [huv, Rat.cast_zero, zero_mul] at hlin
        exact hlin.symm
      have hd_rat : d - u * v = 0 := by exact_mod_cast hd_uv
      have hu3 : u ^ 3 = d := by rw [hv_eq] at hd_rat; linarith
      exact hnorat u hu3
    · have huv_ne : ((u ^ 2 - v : ℚ) : ℝ) ≠ 0 := by exact_mod_cast huv
      have hθ_eq : θ = (((d - u * v) / (u ^ 2 - v) : ℚ) : ℝ) := by
        rw [Rat.cast_div, eq_div_iff huv_ne]
        linarith
      have hpow : ((((d - u * v) / (u ^ 2 - v) : ℚ) : ℝ)) ^ 3 = (d : ℝ) := by
        rw [← hθ_eq, hθ]
      exact hnorat ((d - u * v) / (u ^ 2 - v)) (by exact_mod_cast hpow)

private lemma not_rat_cube_succ_cube {m : ℕ} (hm : 1 ≤ m) (r : ℚ) :
    r ^ 3 ≠ ((m ^ 3 + 1 : ℕ) : ℚ) := by
  intro heq
  have hr_eq : (r.num : ℚ) / (r.den : ℚ) = r := Rat.num_div_den r
  rw [← hr_eq, div_pow] at heq
  have hden_ne : ((r.den : ℚ) ^ 3) ≠ 0 := pow_ne_zero 3 (by exact_mod_cast r.den_nz)
  have hmul_q : (r.num : ℚ) ^ 3 = ((m ^ 3 + 1 : ℕ) : ℚ) * (r.den : ℚ) ^ 3 :=
    (div_eq_iff hden_ne).mp heq
  have hmul_z : r.num ^ 3 = ((m ^ 3 + 1 : ℕ) : ℤ) * (r.den : ℤ) ^ 3 := by
    exact_mod_cast hmul_q
  have hmul_nat : r.num.natAbs ^ 3 = (m ^ 3 + 1) * r.den ^ 3 := by
    have habs := congrArg Int.natAbs hmul_z
    rw [Int.natAbs_pow, Int.natAbs_mul, Int.natAbs_pow,
      Int.natAbs_natCast, Int.natAbs_natCast] at habs
    exact habs
  have hcop3 : Nat.Coprime (r.num.natAbs ^ 3) (r.den ^ 3) :=
    r.reduced.pow 3 3
  have hdvd : r.den ^ 3 ∣ r.num.natAbs ^ 3 := ⟨m ^ 3 + 1, by rw [hmul_nat, mul_comm]⟩
  have hden3_eq1 : r.den ^ 3 = 1 :=
    Nat.dvd_one.mp (Nat.dvd_gcd hdvd (dvd_refl _) |>.trans (by rw [hcop3.gcd_eq_one]))
  let k : ℕ := r.num.natAbs
  have hk3 : k ^ 3 = m ^ 3 + 1 := by dsimp [k]; rw [hmul_nat, hden3_eq1, mul_one]
  by_cases hle : k ≤ m
  · have : k ^ 3 ≤ m ^ 3 := Nat.pow_le_pow_left hle 3
    omega
  · have hge : m + 1 ≤ k := by omega
    have hpow : (m + 1) ^ 3 ≤ k ^ 3 := Nat.pow_le_pow_left hge 3
    have hgt : m ^ 3 + 1 < (m + 1) ^ 3 := by nlinarith
    omega

/-- **`ℚ`-Linear Independence of `{1, ∛(m³ + 1), ∛(m³ + 1)²}`** for all `m ≥ 1`. -/
theorem cbrt_succ_cube_rat_linear_independent {m : ℕ} (hm : 1 ≤ m)
    (c₀ c₁ c₂ : ℚ)
    (hrel : (c₀ : ℝ) + (c₁ : ℝ) * realCubeRoot (m ^ 3 + 1) +
      (c₂ : ℝ) * (realCubeRoot (m ^ 3 + 1)) ^ 2 = 0) :
    c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 := by
  have hd1 : 1 ≤ m ^ 3 + 1 := by omega
  have hpow := (realCubeRoot_pos_and_pow_three hd1).2
  exact cubic_rat_linear_independent (d := ((m ^ 3 + 1 : ℕ) : ℚ))
    (by simpa using hpow) (not_rat_cube_succ_cube hm) c₀ c₁ c₂ hrel

/-! ## Section 3: Unconditional Littlewood Resolution on `ℚ(∛(m³ + 1))` & `(∛2, ∛4)` -/

/-- Integer coordinates `(a_n, u_n, v_n) ∈ ℤ³` of `(θ - m)^n = a_n + u_n θ + v_n θ²`
where `θ³ = m³ + 1`. -/
def cubicUnitCoords (m : ℕ) : ℕ → ℤ × ℤ × ℤ
  | 0 => (1, 0, 0)
  | n + 1 =>
      let p := cubicUnitCoords m n
      (-(m : ℤ) * p.1 + ((m ^ 3 + 1 : ℕ) : ℤ) * p.2.2,
       p.1 - (m : ℤ) * p.2.1,
       p.2.1 - (m : ℤ) * p.2.2)

private noncomputable def cubicEps (m : ℕ) : ℝ :=
  realCubeRoot (m ^ 3 + 1) - (m : ℝ)

private noncomputable def cubicRadius (m : ℕ) : ℝ :=
  let θ := realCubeRoot (m ^ 3 + 1)
  Real.sqrt (θ ^ 2 + (m : ℝ) * θ + (m : ℝ) ^ 2)

private noncomputable def cubicCos (m : ℕ) : ℝ :=
  -(realCubeRoot (m ^ 3 + 1) + 2 * (m : ℝ)) / (2 * cubicRadius m)

private noncomputable def cubicSin (m : ℕ) : ℝ :=
  (Real.sqrt 3 * realCubeRoot (m ^ 3 + 1)) / (2 * cubicRadius m)

private lemma cubicUnitCoords_galois_decomp {m : ℕ} (hm : 1 ≤ m) :
    0 < cubicEps m ∧
    cubicEps m < 1 ∧
    1 < cubicRadius m ∧
    cubicEps m * (cubicRadius m) ^ 2 = 1 ∧
    (cubicCos m) ^ 2 + (cubicSin m) ^ 2 = 1 ∧
    (∀ n : ℕ,
      let θ := realCubeRoot (m ^ 3 + 1)
      let p := cubicUnitCoords m n
      (p.1 : ℝ) + (p.2.1 : ℝ) * θ + (p.2.2 : ℝ) * θ ^ 2 = (cubicEps m) ^ n ∧
      3 * θ * (p.2.1 : ℝ) =
        (cubicEps m) ^ n +
          (cubicRadius m) ^ n *
            (-(so2Iter (cubicCos m) (cubicSin m) n).1 +
              Real.sqrt 3 * (so2Iter (cubicCos m) (cubicSin m) n).2) ∧
      3 * θ ^ 2 * (p.2.2 : ℝ) =
        (cubicEps m) ^ n +
          (cubicRadius m) ^ n *
            (-(so2Iter (cubicCos m) (cubicSin m) n).1 -
              Real.sqrt 3 * (so2Iter (cubicCos m) (cubicSin m) n).2)) := by
  have hd1 : 1 ≤ m ^ 3 + 1 := by omega
  let θ : ℝ := realCubeRoot (m ^ 3 + 1)
  have hθ_pos : 0 < θ := (realCubeRoot_pos_and_pow_three hd1).1
  have hθ_pow : θ ^ 3 = (m : ℝ) ^ 3 + 1 := by
    have h := (realCubeRoot_pos_and_pow_three hd1).2
    dsimp [θ] at h ⊢
    rw [h]; push_cast; ring
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hθ_gt_m : (m : ℝ) < θ := by
    by_contra hnot
    have hle : θ ≤ (m : ℝ) := le_of_not_gt hnot
    have : θ ^ 3 ≤ (m : ℝ) ^ 3 := pow_le_pow_left₀ (le_of_lt hθ_pos) hle 3
    linarith
  have hθ_lt_m1 : θ < (m : ℝ) + 1 := by
    by_contra hnot
    have hge : (m : ℝ) + 1 ≤ θ := le_of_not_gt hnot
    have hpow : ((m : ℝ) + 1) ^ 3 ≤ θ ^ 3 := pow_le_pow_left₀ (by positivity) hge 3
    nlinarith
  have hε_pos : 0 < cubicEps m := by dsimp [cubicEps]; change 0 < θ - (m : ℝ); linarith
  have hε_lt1 : cubicEps m < 1 := by dsimp [cubicEps]; change θ - (m : ℝ) < 1; linarith
  have hquad_gt1 : 3 < θ ^ 2 + (m : ℝ) * θ + (m : ℝ) ^ 2 := by nlinarith
  have hR_sq : (cubicRadius m) ^ 2 = θ ^ 2 + (m : ℝ) * θ + (m : ℝ) ^ 2 := by
    dsimp [cubicRadius]; exact Real.sq_sqrt (by linarith)
  have hR_gt1 : 1 < cubicRadius m := by
    have hnn : 0 ≤ cubicRadius m := by dsimp [cubicRadius]; exact Real.sqrt_nonneg _
    nlinarith
  have hεR2 : cubicEps m * (cubicRadius m) ^ 2 = 1 := by
    rw [hR_sq]; dsimp [cubicEps]; change (θ - (m : ℝ)) * _ = 1; linear_combination hθ_pow
  have hR_ne : cubicRadius m ≠ 0 := by linarith
  have hs3_sq : Real.sqrt 3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have hcs : (cubicCos m) ^ 2 + (cubicSin m) ^ 2 = 1 := by
    dsimp [cubicCos, cubicSin]
    change (-(θ + 2 * (m : ℝ)) / (2 * cubicRadius m)) ^ 2 +
      (Real.sqrt 3 * θ / (2 * cubicRadius m)) ^ 2 = 1
    have h2R_ne : 2 * cubicRadius m ≠ 0 := by linarith
    field_simp [h2R_ne]
    linear_combination θ ^ 2 * hs3_sq - 4 * hR_sq
  have hmain : ∀ n : ℕ,
      let p := cubicUnitCoords m n
      (p.1 : ℝ) + (p.2.1 : ℝ) * θ + (p.2.2 : ℝ) * θ ^ 2 = (cubicEps m) ^ n ∧
      (p.1 : ℝ) - (1 / 2) * θ * (p.2.1 : ℝ) - (1 / 2) * θ ^ 2 * (p.2.2 : ℝ) =
        (cubicRadius m) ^ n * (so2Iter (cubicCos m) (cubicSin m) n).1 ∧
      (Real.sqrt 3 / 2) * (θ * (p.2.1 : ℝ) - θ ^ 2 * (p.2.2 : ℝ)) =
        (cubicRadius m) ^ n * (so2Iter (cubicCos m) (cubicSin m) n).2 := by
    intro n
    induction n with
    | zero =>
        dsimp [cubicUnitCoords, so2Iter]
        refine ⟨by ring, by ring, by ring⟩
    | succ k ih =>
        rcases ih with ⟨h1, hRe, hIm⟩
        have hRc : cubicRadius m * cubicCos m = -(θ + 2 * (m : ℝ)) / 2 := by
          dsimp [cubicCos]; change cubicRadius m * (-(θ + 2 * (m : ℝ)) / (2 * cubicRadius m)) = _
          field_simp [hR_ne]
        have hRs : cubicRadius m * cubicSin m = (Real.sqrt 3 * θ) / 2 := by
          dsimp [cubicSin]; change cubicRadius m * (Real.sqrt 3 * θ / (2 * cubicRadius m)) = _
          field_simp [hR_ne]
        dsimp [cubicUnitCoords, so2Iter, so2Mul]
        push_cast
        refine ⟨?_, ?_, ?_⟩
        · have hε_def : cubicEps m = θ - (m : ℝ) := rfl
          rw [pow_succ (cubicEps m) k, ← h1, hε_def]
          linear_combination -((cubicUnitCoords m k).2.2 : ℝ) * hθ_pow
        · have hrhs :
              (cubicRadius m) ^ (k + 1) *
                  (cubicCos m * (so2Iter (cubicCos m) (cubicSin m) k).1 -
                    cubicSin m * (so2Iter (cubicCos m) (cubicSin m) k).2) =
                (cubicRadius m * cubicCos m) *
                  ((cubicRadius m) ^ k * (so2Iter (cubicCos m) (cubicSin m) k).1) -
                  (cubicRadius m * cubicSin m) *
                    ((cubicRadius m) ^ k * (so2Iter (cubicCos m) (cubicSin m) k).2) := by
            rw [pow_succ]; ring
          rw [hrhs, hRc, hRs, ← hRe, ← hIm]
          linear_combination
            (1 / 4) * θ * (θ * ((cubicUnitCoords m k).2.1 : ℝ) -
              θ ^ 2 * ((cubicUnitCoords m k).2.2 : ℝ)) * hs3_sq -
            ((cubicUnitCoords m k).2.2 : ℝ) * hθ_pow
        · have hrhs :
              (cubicRadius m) ^ (k + 1) *
                  (cubicCos m * (so2Iter (cubicCos m) (cubicSin m) k).2 +
                    cubicSin m * (so2Iter (cubicCos m) (cubicSin m) k).1) =
                (cubicRadius m * cubicSin m) *
                  ((cubicRadius m) ^ k * (so2Iter (cubicCos m) (cubicSin m) k).1) +
                  (cubicRadius m * cubicCos m) *
                    ((cubicRadius m) ^ k * (so2Iter (cubicCos m) (cubicSin m) k).2) := by
            rw [pow_succ]; ring
          rw [hrhs, hRc, hRs, ← hRe, ← hIm]
          ring
  refine ⟨hε_pos, hε_lt1, hR_gt1, hεR2, hcs, fun n => ?_⟩
  rcases hmain n with ⟨h1, hRe, hIm⟩
  change ((cubicUnitCoords m n).1 : ℝ) + ((cubicUnitCoords m n).2.1 : ℝ) * θ +
      ((cubicUnitCoords m n).2.2 : ℝ) * θ ^ 2 = (cubicEps m) ^ n ∧
    3 * θ * ((cubicUnitCoords m n).2.1 : ℝ) = _ ∧
    3 * θ ^ 2 * ((cubicUnitCoords m n).2.2 : ℝ) = _
  have hmul_s3 :
      (3 / 2) * (θ * ((cubicUnitCoords m n).2.1 : ℝ) -
        θ ^ 2 * ((cubicUnitCoords m n).2.2 : ℝ)) =
        Real.sqrt 3 * ((cubicRadius m) ^ n * (so2Iter (cubicCos m) (cubicSin m) n).2) := by
    have h := congrArg (Real.sqrt 3 * ·) hIm
    linear_combination h -
      (1 / 2) * (θ * ((cubicUnitCoords m n).2.1 : ℝ) -
        θ ^ 2 * ((cubicUnitCoords m n).2.2 : ℝ)) * hs3_sq
  exact ⟨h1, by linarith, by linarith⟩

private lemma cubic_rotation_aperiodic {m : ℕ} (hm : 1 ≤ m) :
    ∀ k : ℕ, 1 ≤ k → so2Iter (cubicCos m) (cubicSin m) k ≠ (1, 0) := by
  rcases cubicUnitCoords_galois_decomp hm with ⟨hε_pos, hε_lt1, _, _, _, hcoords⟩
  have hθ_pos : 0 < realCubeRoot (m ^ 3 + 1) :=
    (realCubeRoot_pos_and_pow_three (by omega : 1 ≤ m ^ 3 + 1)).1
  intro k hk1 heq10
  rcases hcoords k with ⟨hpow_k, hu_k, hv_k⟩
  rw [heq10] at hu_k hv_k
  dsimp at hu_k hv_k
  have hdiff_uv :
      3 * realCubeRoot (m ^ 3 + 1) *
        (((cubicUnitCoords m k).2.1 : ℝ) -
          realCubeRoot (m ^ 3 + 1) * ((cubicUnitCoords m k).2.2 : ℝ)) = 0 := by
    linarith
  have huv_rel :
      ((0 : ℚ) : ℝ) + (((cubicUnitCoords m k).2.1 : ℚ) : ℝ) * realCubeRoot (m ^ 3 + 1) +
        ((-(cubicUnitCoords m k).2.2 : ℚ) : ℝ) * (realCubeRoot (m ^ 3 + 1)) ^ 2 = 0 := by
    have h3θ_ne : 3 * realCubeRoot (m ^ 3 + 1) ≠ 0 := by linarith
    have h0 := (mul_eq_zero.mp hdiff_uv).resolve_left h3θ_ne
    push_cast; linarith
  rcases cbrt_succ_cube_rat_linear_independent hm 0
    ((cubicUnitCoords m k).2.1 : ℚ) (-(cubicUnitCoords m k).2.2 : ℚ) huv_rel with
    ⟨_, hu0_q, hv0_q⟩
  have hu0 : (cubicUnitCoords m k).2.1 = 0 := by exact_mod_cast hu0_q
  have hv0 : (cubicUnitCoords m k).2.2 = 0 := by
    have : -(cubicUnitCoords m k).2.2 = 0 := by exact_mod_cast hv0_q
    omega
  rw [hu0, hv0] at hpow_k
  simp at hpow_k
  have hεk_pos : 0 < (cubicEps m) ^ k := pow_pos hε_pos k
  have hεk_lt1 : (cubicEps m) ^ k < 1 := pow_lt_one₀ (le_of_lt hε_pos) hε_lt1 (by omega)
  have ha_pos : (0 : ℤ) < (cubicUnitCoords m k).1 := by
    have : (0 : ℝ) < ((cubicUnitCoords m k).1 : ℝ) := by linarith
    exact_mod_cast this
  have ha_lt1 : (cubicUnitCoords m k).1 < (1 : ℤ) := by
    have : ((cubicUnitCoords m k).1 : ℝ) < (1 : ℝ) := by linarith
    exact_mod_cast this
  omega

private lemma cubic_cramer_V_formula {θ : ℝ} (hθ : θ ≠ 0)
    (p₁ p₂ u v εn Rn cx sy : ℝ)
    (hu : 3 * θ * u = εn + Rn * (-cx + Real.sqrt 3 * sy))
    (hv : 3 * θ ^ 2 * v = εn + Rn * (-cx - Real.sqrt 3 * sy)) :
    -p₂ * u + p₁ * v =
      εn * (-p₂ / (3 * θ) + p₁ / (3 * θ ^ 2)) +
        Rn * ((-(-p₂ / (3 * θ) + p₁ / (3 * θ ^ 2))) * cx +
          ((-p₂ / (3 * θ) - p₁ / (3 * θ ^ 2)) * Real.sqrt 3) * sy) := by
  have h3θ : 3 * θ ≠ 0 := mul_ne_zero (by norm_num) hθ
  have h3θ2 : 3 * θ ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hθ)
  have hu' : u = (εn + Rn * (-cx + Real.sqrt 3 * sy)) / (3 * θ) :=
    (eq_div_iff h3θ).mpr (by linarith)
  have hv' : v = (εn + Rn * (-cx - Real.sqrt 3 * sy)) / (3 * θ ^ 2) :=
    (eq_div_iff h3θ2).mpr (by linarith)
  rw [hu', hv']
  field_simp [hθ]
  ring

private lemma cubic_final_product_eq {CU CV0 Δabs Rn δ₀ : ℝ}
    (hCU : CU ≠ 0) (hΔ : Δabs ≠ 0) (hR : Rn ≠ 0) :
    ((CU * Rn) * (CV0 + (δ₀ / (2 * CU * Δabs)) * Rn)) * (Δabs / Rn ^ 2) =
      (CU * CV0 * Δabs) / Rn + δ₀ / 2 := by
  field_simp [hCU, hΔ, hR]

private lemma cubic_term1_lt_half {X Rn δ₀ : ℝ}
    (hX : 0 < X) (hδ : 0 < δ₀) (hR : 0 < Rn) (h : (4 * X) / δ₀ < Rn) :
    X / Rn < δ₀ / 2 := by
  have h1 : 4 * X < Rn * δ₀ := (div_lt_iff₀ hδ).mp h
  rw [div_lt_div_iff₀ hR (by norm_num : (0 : ℝ) < 2)]
  linarith

/-- Second half of the single-step Cramer estimate: upper bounds `|U|`, `|V|` and closes `< δ₀`. -/
private lemma cubic_cramer_upper_product
    {θ εn Rn cx sy δ₀ : ℝ} (hθ_pos : 0 < θ) (hδ₀ : 0 < δ₀)
    (hεn_pos : 0 < εn) (hεn_le1 : εn ≤ 1)
    (hRn_ge1 : 1 ≤ Rn) (hεn_eq : εn = 1 / Rn ^ 2)
    (hcx_abs : |cx| ≤ 1) (hsy_abs : |sy| ≤ 1)
    (p₁ p₂ q₁ q₂ a_n u_n v_n : ℤ) (N₀ : ℕ)
    (hΔ_abs_pos : (0 : ℝ) < |((p₁ * q₂ - p₂ * q₁ : ℤ) : ℝ)|)
    (hu_n_eq : 3 * θ * (u_n : ℝ) = εn + Rn * (-cx + Real.sqrt 3 * sy))
    (hv_n_eq : 3 * θ ^ 2 * (v_n : ℝ) = εn + Rn * (-cx - Real.sqrt 3 * sy))
    (hRn_gt2 :
      (4 * (((|(q₂ : ℝ)| + |(q₁ : ℝ)| + 1) * (2 / θ + 2 / θ ^ 2 + 1)) *
        (|(p₂ : ℝ)| / (3 * θ) + |(p₁ : ℝ)| / (3 * θ ^ 2) + 1) *
        |((p₁ * q₂ - p₂ * q₁ : ℤ) : ℝ)|)) / δ₀ < Rn)
    (hrot_lt :
      |(-(-(p₂ : ℝ) / (3 * θ) + (p₁ : ℝ) / (3 * θ ^ 2))) * cx +
        ((-(p₂ : ℝ) / (3 * θ) - (p₁ : ℝ) / (3 * θ ^ 2)) * Real.sqrt 3) * sy| <
        δ₀ / (2 * ((|(q₂ : ℝ)| + |(q₁ : ℝ)| + 1) * (2 / θ + 2 / θ ^ 2 + 1)) *
          |((p₁ * q₂ - p₂ * q₁ : ℤ) : ℝ)|))
    (hlin_cramer :
      (((q₂ * u_n - q₁ * v_n : ℤ) : ℝ) * ((p₁ : ℝ) * θ + (p₂ : ℝ) * θ ^ 2) +
        ((-p₂ * u_n + p₁ * v_n : ℤ) : ℝ) * ((q₁ : ℝ) * θ + (q₂ : ℝ) * θ ^ 2) -
        ((-(p₁ * q₂ - p₂ * q₁) * a_n : ℤ) : ℝ)) =
        ((p₁ * q₂ - p₂ * q₁ : ℤ) : ℝ) * εn)
    (hnat_ge_N₀ : N₀ ≤ max (q₂ * u_n - q₁ * v_n).natAbs (-p₂ * u_n + p₁ * v_n).natAbs)
    (hUV_ne : q₂ * u_n - q₁ * v_n ≠ 0 ∨ -p₂ * u_n + p₁ * v_n ≠ 0) :
    ∃ U V : ℤ,
      N₀ ≤ max U.natAbs V.natAbs ∧
      (U ≠ 0 ∨ V ≠ 0) ∧
      max |(U : ℝ)| 1 * max |(V : ℝ)| 1 *
        nearestIntDist
          ((U : ℝ) * ((p₁ : ℝ) * θ + (p₂ : ℝ) * θ ^ 2) +
            (V : ℝ) * ((q₁ : ℝ) * θ + (q₂ : ℝ) * θ ^ 2)) < δ₀ := by
  have hRn_pos : 0 < Rn := lt_of_lt_of_le one_pos hRn_ge1
  have hs3_le2 : Real.sqrt 3 ≤ 2 := by
    have : Real.sqrt 3 ^ 2 ≤ (2 : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 3]
  have hu_upper : |(u_n : ℝ)| ≤ (2 / θ) * Rn := by
    have hrot3 : |-cx + Real.sqrt 3 * sy| ≤ 3 := by
      calc |-cx + Real.sqrt 3 * sy| ≤ |-cx| + |Real.sqrt 3 * sy| := abs_add_le _ _
        _ = |cx| + Real.sqrt 3 * |sy| := by
            rw [abs_neg, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 3)]
        _ ≤ 1 + 2 * 1 :=
            add_le_add hcx_abs (mul_le_mul hs3_le2 hsy_abs (abs_nonneg _) (by norm_num))
        _ = 3 := by norm_num
    have h3θu : 3 * θ * |(u_n : ℝ)| ≤ 4 * Rn := by
      have h1 : |3 * θ * (u_n : ℝ)| = 3 * θ * |(u_n : ℝ)| := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < 3 * θ)]
      rw [← h1, hu_n_eq]
      calc |εn + Rn * (-cx + Real.sqrt 3 * sy)|
          ≤ |εn| + |Rn * (-cx + Real.sqrt 3 * sy)| := abs_add_le _ _
        _ = εn + Rn * |-cx + Real.sqrt 3 * sy| := by
            rw [abs_of_pos hεn_pos, abs_mul, abs_of_pos hRn_pos]
        _ ≤ 1 + Rn * 3 := add_le_add hεn_le1 (mul_le_mul_of_nonneg_left hrot3 (le_of_lt hRn_pos))
        _ ≤ 4 * Rn := by linarith
    have hdiv : |(u_n : ℝ)| ≤ (4 * Rn) / (3 * θ) :=
      (le_div_iff₀ (by positivity : 0 < 3 * θ)).mpr (by linarith)
    have h46 : (4 * Rn) / (3 * θ) ≤ (2 / θ) * Rn := by
      have hθ_ne : θ ≠ 0 := ne_of_gt hθ_pos
      rw [div_le_iff₀ (by positivity : 0 < 3 * θ)]
      have : (2 / θ) * Rn * (3 * θ) = 6 * Rn := by field_simp [hθ_ne]; ring
      rw [this]; linarith
    exact le_trans hdiv h46
  have hv_upper : |(v_n : ℝ)| ≤ (2 / θ ^ 2) * Rn := by
    have hrot3 : |-cx - Real.sqrt 3 * sy| ≤ 3 := by
      calc |-cx - Real.sqrt 3 * sy| ≤ |-cx| + |Real.sqrt 3 * sy| := abs_sub _ _
        _ = |cx| + Real.sqrt 3 * |sy| := by
            rw [abs_neg, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 3)]
        _ ≤ 1 + 2 * 1 :=
            add_le_add hcx_abs (mul_le_mul hs3_le2 hsy_abs (abs_nonneg _) (by norm_num))
        _ = 3 := by norm_num
    have h3θv : 3 * θ ^ 2 * |(v_n : ℝ)| ≤ 4 * Rn := by
      have h1 : |3 * θ ^ 2 * (v_n : ℝ)| = 3 * θ ^ 2 * |(v_n : ℝ)| := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < 3 * θ ^ 2)]
      rw [← h1, hv_n_eq]
      calc |εn + Rn * (-cx - Real.sqrt 3 * sy)|
          ≤ |εn| + |Rn * (-cx - Real.sqrt 3 * sy)| := abs_add_le _ _
        _ = εn + Rn * |-cx - Real.sqrt 3 * sy| := by
            rw [abs_of_pos hεn_pos, abs_mul, abs_of_pos hRn_pos]
        _ ≤ 1 + Rn * 3 := add_le_add hεn_le1 (mul_le_mul_of_nonneg_left hrot3 (le_of_lt hRn_pos))
        _ ≤ 4 * Rn := by linarith
    have hdiv : |(v_n : ℝ)| ≤ (4 * Rn) / (3 * θ ^ 2) :=
      (le_div_iff₀ (by positivity : 0 < 3 * θ ^ 2)).mpr (by linarith)
    have h46 : (4 * Rn) / (3 * θ ^ 2) ≤ (2 / θ ^ 2) * Rn := by
      have hθ_ne : θ ≠ 0 := ne_of_gt hθ_pos
      rw [div_le_iff₀ (by positivity : 0 < 3 * θ ^ 2)]
      have : (2 / θ ^ 2) * Rn * (3 * θ ^ 2) = 6 * Rn := by field_simp [hθ_ne]; ring
      rw [this]; linarith
    exact le_trans hdiv h46
  let U : ℤ := q₂ * u_n - q₁ * v_n
  let V : ℤ := -p₂ * u_n + p₁ * v_n
  let Δ : ℤ := p₁ * q₂ - p₂ * q₁
  let M_int : ℤ := -Δ * a_n
  let C_U : ℝ := (|(q₂ : ℝ)| + |(q₁ : ℝ)| + 1) * (2 / θ + 2 / θ ^ 2 + 1)
  let C_V0 : ℝ := |(p₂ : ℝ)| / (3 * θ) + |(p₁ : ℝ)| / (3 * θ ^ 2) + 1
  let δ_rot : ℝ := δ₀ / (2 * C_U * |(Δ : ℝ)|)
  have hCU_pos : 0 < C_U := by dsimp [C_U]; positivity
  have hCV0_pos : 0 < C_V0 := by dsimp [C_V0]; positivity
  have hδ_rot_pos : 0 < δ_rot := by dsimp [δ_rot]; positivity
  have hmaxU_le : max |(U : ℝ)| 1 ≤ C_U * Rn := by
    have hU_abs : |(U : ℝ)| ≤ (|(q₂ : ℝ)| + |(q₁ : ℝ)|) * (2 / θ + 2 / θ ^ 2) * Rn := by
      dsimp [U]; push_cast
      have h1 : |(u_n : ℝ)| ≤ (2 / θ + 2 / θ ^ 2) * Rn := by
        have : 0 ≤ (2 / θ ^ 2) * Rn := by positivity
        have : (2 / θ + 2 / θ ^ 2) * Rn = (2 / θ) * Rn + (2 / θ ^ 2) * Rn := by ring
        linarith
      have h2 : |(v_n : ℝ)| ≤ (2 / θ + 2 / θ ^ 2) * Rn := by
        have : 0 ≤ (2 / θ) * Rn := by positivity
        have : (2 / θ + 2 / θ ^ 2) * Rn = (2 / θ) * Rn + (2 / θ ^ 2) * Rn := by ring
        linarith
      calc |(q₂ : ℝ) * (u_n : ℝ) - (q₁ : ℝ) * (v_n : ℝ)|
          ≤ |(q₂ : ℝ) * (u_n : ℝ)| + |(q₁ : ℝ) * (v_n : ℝ)| := abs_sub _ _
        _ = |(q₂ : ℝ)| * |(u_n : ℝ)| + |(q₁ : ℝ)| * |(v_n : ℝ)| := by rw [abs_mul, abs_mul]
        _ ≤ |(q₂ : ℝ)| * ((2 / θ + 2 / θ ^ 2) * Rn) +
              |(q₁ : ℝ)| * ((2 / θ + 2 / θ ^ 2) * Rn) :=
            add_le_add (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
              (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
        _ = (|(q₂ : ℝ)| + |(q₁ : ℝ)|) * (2 / θ + 2 / θ ^ 2) * Rn := by ring
    have hid :
        C_U * Rn - ((|(q₂ : ℝ)| + |(q₁ : ℝ)|) * (2 / θ + 2 / θ ^ 2) * Rn + 1) =
          (|(q₂ : ℝ)| + |(q₁ : ℝ)|) * Rn + (2 / θ + 2 / θ ^ 2) * Rn + (Rn - 1) := by
      dsimp [C_U]; ring
    have h1 : 0 ≤ (|(q₂ : ℝ)| + |(q₁ : ℝ)|) * Rn := by positivity
    have h2 : 0 ≤ (2 / θ + 2 / θ ^ 2) * Rn := by positivity
    have h3 : 0 ≤ (|(q₂ : ℝ)| + |(q₁ : ℝ)|) * (2 / θ + 2 / θ ^ 2) * Rn := by positivity
    exact max_le (by linarith) (by linarith)
  have hmaxV_le : max |(V : ℝ)| 1 ≤ C_V0 + δ_rot * Rn := by
    have hV_formula :=
      cubic_cramer_V_formula (ne_of_gt hθ_pos) (p₁ : ℝ) (p₂ : ℝ) (u_n : ℝ) (v_n : ℝ)
        εn Rn cx sy hu_n_eq hv_n_eq
    have hV_cast : (V : ℝ) = -(p₂ : ℝ) * (u_n : ℝ) + (p₁ : ℝ) * (v_n : ℝ) := by
      dsimp [V]; push_cast; ring
    have hV_abs : |(V : ℝ)| ≤ C_V0 + δ_rot * Rn := by
      rw [hV_cast, hV_formula]
      have h1 : |εn * (-(p₂ : ℝ) / (3 * θ) + (p₁ : ℝ) / (3 * θ ^ 2))| ≤ C_V0 := by
        rw [abs_mul, abs_of_pos hεn_pos]
        have htri :
            |-(p₂ : ℝ) / (3 * θ) + (p₁ : ℝ) / (3 * θ ^ 2)| ≤
              |(p₂ : ℝ)| / (3 * θ) + |(p₁ : ℝ)| / (3 * θ ^ 2) := by
          calc |-(p₂ : ℝ) / (3 * θ) + (p₁ : ℝ) / (3 * θ ^ 2)|
              ≤ |-(p₂ : ℝ) / (3 * θ)| + |(p₁ : ℝ) / (3 * θ ^ 2)| := abs_add_le _ _
            _ = |(p₂ : ℝ)| / (3 * θ) + |(p₁ : ℝ)| / (3 * θ ^ 2) := by
                rw [abs_div, abs_neg, abs_div, abs_of_pos (by positivity : 0 < 3 * θ),
                  abs_of_pos (by positivity : 0 < 3 * θ ^ 2)]
        have hmul1 :
            εn * |-(p₂ : ℝ) / (3 * θ) + (p₁ : ℝ) / (3 * θ ^ 2)| ≤
              1 * (|(p₂ : ℝ)| / (3 * θ) + |(p₁ : ℝ)| / (3 * θ ^ 2)) :=
          mul_le_mul hεn_le1 htri (abs_nonneg _) zero_le_one
        dsimp [C_V0]; linarith
      have h2 :
          |Rn * ((-(-(p₂ : ℝ) / (3 * θ) + (p₁ : ℝ) / (3 * θ ^ 2))) * cx +
            ((-(p₂ : ℝ) / (3 * θ) - (p₁ : ℝ) / (3 * θ ^ 2)) * Real.sqrt 3) * sy)| ≤
            δ_rot * Rn := by
        rw [abs_mul, abs_of_pos hRn_pos, mul_comm]
        exact mul_le_mul_of_nonneg_right (le_of_lt hrot_lt) (le_of_lt hRn_pos)
      exact le_trans (abs_add_le _ _) (add_le_add h1 h2)
    have h1_le : (1 : ℝ) ≤ C_V0 + δ_rot * Rn := by
      dsimp [C_V0]
      have : 0 ≤ |(p₂ : ℝ)| / (3 * θ) + |(p₁ : ℝ)| / (3 * θ ^ 2) + δ_rot * Rn := by positivity
      linarith
    exact max_le hV_abs h1_le
  refine ⟨U, V, hnat_ge_N₀, hUV_ne, ?_⟩
  have hdist_le :
      nearestIntDist
          ((U : ℝ) * ((p₁ : ℝ) * θ + (p₂ : ℝ) * θ ^ 2) +
            (V : ℝ) * ((q₁ : ℝ) * θ + (q₂ : ℝ) * θ ^ 2)) ≤
        |(Δ : ℝ)| / Rn ^ 2 := by
    calc nearestIntDist
          ((U : ℝ) * ((p₁ : ℝ) * θ + (p₂ : ℝ) * θ ^ 2) +
            (V : ℝ) * ((q₁ : ℝ) * θ + (q₂ : ℝ) * θ ^ 2))
        ≤ |(U : ℝ) * ((p₁ : ℝ) * θ + (p₂ : ℝ) * θ ^ 2) +
            (V : ℝ) * ((q₁ : ℝ) * θ + (q₂ : ℝ) * θ ^ 2) - (M_int : ℝ)| :=
          nearestIntDist_le_abs_sub_int _ M_int
      _ = |(Δ : ℝ) * εn| := by rw [hlin_cramer]
      _ = |(Δ : ℝ)| * (1 / Rn ^ 2) := by rw [abs_mul, abs_of_pos hεn_pos, hεn_eq]
      _ = |(Δ : ℝ)| / Rn ^ 2 := mul_one_div _ _
  have hterm1_lt : (C_U * C_V0 * |(Δ : ℝ)|) / Rn < δ₀ / 2 :=
    cubic_term1_lt_half (mul_pos (mul_pos hCU_pos hCV0_pos) hΔ_abs_pos) hδ₀ hRn_pos hRn_gt2
  calc max |(U : ℝ)| 1 * max |(V : ℝ)| 1 *
        nearestIntDist
          ((U : ℝ) * ((p₁ : ℝ) * θ + (p₂ : ℝ) * θ ^ 2) +
            (V : ℝ) * ((q₁ : ℝ) * θ + (q₂ : ℝ) * θ ^ 2))
      ≤ ((C_U * Rn) * (C_V0 + δ_rot * Rn)) * (|(Δ : ℝ)| / Rn ^ 2) := by
        have hprod_max :
            max |(U : ℝ)| 1 * max |(V : ℝ)| 1 ≤ (C_U * Rn) * (C_V0 + δ_rot * Rn) :=
          mul_le_mul hmaxU_le hmaxV_le (by positivity) (by positivity)
        exact mul_le_mul hprod_max hdist_le (nearestIntDist_nonneg _) (by positivity)
    _ = (C_U * C_V0 * |(Δ : ℝ)|) / Rn + δ₀ / 2 :=
        cubic_final_product_eq (ne_of_gt hCU_pos) (ne_of_gt hΔ_abs_pos) (ne_of_gt hRn_pos)
    _ < δ₀ / 2 + δ₀ / 2 := by linarith
    _ = δ₀ := add_halves δ₀


/-- Growth and dual-error estimate for a single Cramer-eliminated cubic unit iterate `(a_n, u_n, v_n)`. -/
private lemma cubic_cramer_witness_at_step
    {θ εn Rn cx sy δ₀ : ℝ} (hθ_pos : 0 < θ) (hδ₀ : 0 < δ₀)
    (hεn_pos : 0 < εn) (hεn_le1 : εn ≤ 1)
    (hRn_ge1 : 1 ≤ Rn) (hεn_eq : εn = 1 / Rn ^ 2)
    (hcx_sy_sq : cx ^ 2 + sy ^ 2 = 1) (hcx_abs : |cx| ≤ 1) (hsy_abs : |sy| ≤ 1)
    (p₁ p₂ q₁ q₂ a_n u_n v_n : ℤ) (N₀ : ℕ)
    (hΔ_ne : p₁ * q₂ - p₂ * q₁ ≠ 0)
    (hpow_n : (a_n : ℝ) + (u_n : ℝ) * θ + (v_n : ℝ) * θ ^ 2 = εn)
    (hu_n_eq : 3 * θ * (u_n : ℝ) = εn + Rn * (-cx + Real.sqrt 3 * sy))
    (hv_n_eq : 3 * θ ^ 2 * (v_n : ℝ) = εn + Rn * (-cx - Real.sqrt 3 * sy))
    (hRn_gt1 :
      1 + (3 * θ + 3 * θ ^ 2) *
        (|(p₁ : ℝ)| + |(p₂ : ℝ)| + |(q₁ : ℝ)| + |(q₂ : ℝ)| + 1) * ((N₀ : ℝ) + 1) < Rn)
    (hRn_gt2 :
      (4 * (((|(q₂ : ℝ)| + |(q₁ : ℝ)| + 1) * (2 / θ + 2 / θ ^ 2 + 1)) *
        (|(p₂ : ℝ)| / (3 * θ) + |(p₁ : ℝ)| / (3 * θ ^ 2) + 1) *
        |((p₁ * q₂ - p₂ * q₁ : ℤ) : ℝ)|)) / δ₀ < Rn)
    (hrot_lt :
      |(-(-(p₂ : ℝ) / (3 * θ) + (p₁ : ℝ) / (3 * θ ^ 2))) * cx +
        ((-(p₂ : ℝ) / (3 * θ) - (p₁ : ℝ) / (3 * θ ^ 2)) * Real.sqrt 3) * sy| <
        δ₀ / (2 * ((|(q₂ : ℝ)| + |(q₁ : ℝ)| + 1) * (2 / θ + 2 / θ ^ 2 + 1)) *
          |((p₁ * q₂ - p₂ * q₁ : ℤ) : ℝ)|)) :
    ∃ U V : ℤ,
      N₀ ≤ max U.natAbs V.natAbs ∧
      (U ≠ 0 ∨ V ≠ 0) ∧
      max |(U : ℝ)| 1 * max |(V : ℝ)| 1 *
        nearestIntDist
          ((U : ℝ) * ((p₁ : ℝ) * θ + (p₂ : ℝ) * θ ^ 2) +
            (V : ℝ) * ((q₁ : ℝ) * θ + (q₂ : ℝ) * θ ^ 2)) < δ₀ := by
  have hRn_pos : 0 < Rn := lt_of_lt_of_le one_pos hRn_ge1
  let Δ : ℤ := p₁ * q₂ - p₂ * q₁
  have hΔ_ge1_r : (1 : ℝ) ≤ |(Δ : ℝ)| := by
    have : (1 : ℤ) ≤ |Δ| := Int.one_le_abs hΔ_ne
    have hcast : ((1 : ℤ) : ℝ) ≤ ((|Δ| : ℤ) : ℝ) := by exact_mod_cast this
    simpa [Int.cast_abs] using hcast
  have hΔ_abs_pos : (0 : ℝ) < |(Δ : ℝ)| := lt_of_lt_of_le one_pos hΔ_ge1_r
  let U : ℤ := q₂ * u_n - q₁ * v_n
  let V : ℤ := -p₂ * u_n + p₁ * v_n
  let M_int : ℤ := -Δ * a_n
  have hlin_cramer :
      (U : ℝ) * ((p₁ : ℝ) * θ + (p₂ : ℝ) * θ ^ 2) +
        (V : ℝ) * ((q₁ : ℝ) * θ + (q₂ : ℝ) * θ ^ 2) - (M_int : ℝ) =
        (Δ : ℝ) * εn := by
    dsimp [U, V, M_int, Δ]; push_cast
    linear_combination ((p₁ : ℝ) * (q₂ : ℝ) - (p₂ : ℝ) * (q₁ : ℝ)) * hpow_n
  have hUV_ne : U ≠ 0 ∨ V ≠ 0 := by
    by_contra hboth
    have hU0 : U = 0 := not_ne_iff.mp (fun h => hboth (Or.inl h))
    have hV0 : V = 0 := not_ne_iff.mp (fun h => hboth (Or.inr h))
    have hΔu : Δ * u_n = p₁ * U + q₁ * V := by dsimp [Δ, U, V]; ring
    have hΔv : Δ * v_n = p₂ * U + q₂ * V := by dsimp [Δ, U, V]; ring
    rw [hU0, hV0, mul_zero, mul_zero, add_zero] at hΔu hΔv
    have hu0 : u_n = 0 := (mul_eq_zero.mp hΔu).resolve_left hΔ_ne
    have hv0 : v_n = 0 := (mul_eq_zero.mp hΔv).resolve_left hΔ_ne
    rw [hu0, hv0] at hpow_n; simp at hpow_n
    have hεn_lt1 : εn < 1 := by
      rcases eq_or_lt_of_le hεn_le1 with rfl | hlt
      · exfalso
        have : Rn ^ 2 = 1 := by
          have h := hεn_eq.symm
          rw [div_eq_one_iff_eq (ne_of_gt (sq_pos_of_pos hRn_pos))] at h
          exact h.symm
        have hRn1 : Rn = 1 := by nlinarith
        have hpos_extra : 0 < (3 * θ + 3 * θ ^ 2) * (|(p₁ : ℝ)| + |(p₂ : ℝ)| + |(q₁ : ℝ)| + |(q₂ : ℝ)| + 1) * ((N₀ : ℝ) + 1) := by positivity
        have : (1 : ℝ) < Rn := by linarith
        linarith
      · exact hlt
    have hpos : (0 : ℤ) < a_n := by exact_mod_cast (show (0 : ℝ) < (a_n : ℝ) by linarith)
    have hlt1 : a_n < (1 : ℤ) := by exact_mod_cast (show (a_n : ℝ) < (1 : ℝ) by linarith)
    omega
  have huv_growth : ((N₀ : ℝ) + 1) ≤ max |(U : ℝ)| |(V : ℝ)| := by
    by_contra hnot_ge
    have hmax_lt : max |(U : ℝ)| |(V : ℝ)| < (N₀ : ℝ) + 1 := lt_of_not_ge hnot_ge
    have hU_lt : |(U : ℝ)| ≤ (N₀ : ℝ) + 1 := le_of_lt (lt_of_le_of_lt (le_max_left _ _) hmax_lt)
    have hV_lt : |(V : ℝ)| ≤ (N₀ : ℝ) + 1 := le_of_lt (lt_of_le_of_lt (le_max_right _ _) hmax_lt)
    let P_sum : ℝ := |(p₁ : ℝ)| + |(p₂ : ℝ)| + |(q₁ : ℝ)| + |(q₂ : ℝ)| + 1
    have hΔu_r : (Δ : ℝ) * (u_n : ℝ) = (p₁ : ℝ) * (U : ℝ) + (q₁ : ℝ) * (V : ℝ) := by
      dsimp [Δ, U, V]; push_cast; ring
    have hΔv_r : (Δ : ℝ) * (v_n : ℝ) = (p₂ : ℝ) * (U : ℝ) + (q₂ : ℝ) * (V : ℝ) := by
      dsimp [Δ, U, V]; push_cast; ring
    have hu_le_P : |(u_n : ℝ)| ≤ P_sum * ((N₀ : ℝ) + 1) := by
      have h1 : |(Δ : ℝ)| * |(u_n : ℝ)| ≤ P_sum * ((N₀ : ℝ) + 1) := by
        rw [← abs_mul, hΔu_r]
        calc |(p₁ : ℝ) * (U : ℝ) + (q₁ : ℝ) * (V : ℝ)|
            ≤ |(p₁ : ℝ) * (U : ℝ)| + |(q₁ : ℝ) * (V : ℝ)| := abs_add_le _ _
          _ = |(p₁ : ℝ)| * |(U : ℝ)| + |(q₁ : ℝ)| * |(V : ℝ)| := by rw [abs_mul, abs_mul]
          _ ≤ |(p₁ : ℝ)| * ((N₀ : ℝ) + 1) + |(q₁ : ℝ)| * ((N₀ : ℝ) + 1) :=
              add_le_add (mul_le_mul_of_nonneg_left hU_lt (abs_nonneg _))
                (mul_le_mul_of_nonneg_left hV_lt (abs_nonneg _))
          _ = (|(p₁ : ℝ)| + |(q₁ : ℝ)|) * ((N₀ : ℝ) + 1) := by ring
          _ ≤ P_sum * ((N₀ : ℝ) + 1) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              dsimp [P_sum]; linarith [abs_nonneg (p₂ : ℝ), abs_nonneg (q₂ : ℝ)]
      exact le_trans (le_mul_of_one_le_left (abs_nonneg _) hΔ_ge1_r) h1
    have hv_le_P : |(v_n : ℝ)| ≤ P_sum * ((N₀ : ℝ) + 1) := by
      have h1 : |(Δ : ℝ)| * |(v_n : ℝ)| ≤ P_sum * ((N₀ : ℝ) + 1) := by
        rw [← abs_mul, hΔv_r]
        calc |(p₂ : ℝ) * (U : ℝ) + (q₂ : ℝ) * (V : ℝ)|
            ≤ |(p₂ : ℝ) * (U : ℝ)| + |(q₂ : ℝ) * (V : ℝ)| := abs_add_le _ _
          _ = |(p₂ : ℝ)| * |(U : ℝ)| + |(q₂ : ℝ)| * |(V : ℝ)| := by rw [abs_mul, abs_mul]
          _ ≤ |(p₂ : ℝ)| * ((N₀ : ℝ) + 1) + |(q₂ : ℝ)| * ((N₀ : ℝ) + 1) :=
              add_le_add (mul_le_mul_of_nonneg_left hU_lt (abs_nonneg _))
                (mul_le_mul_of_nonneg_left hV_lt (abs_nonneg _))
          _ = (|(p₂ : ℝ)| + |(q₂ : ℝ)|) * ((N₀ : ℝ) + 1) := by ring
          _ ≤ P_sum * ((N₀ : ℝ) + 1) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              dsimp [P_sum]; linarith [abs_nonneg (p₁ : ℝ), abs_nonneg (q₁ : ℝ)]
      exact le_trans (le_mul_of_one_le_left (abs_nonneg _) hΔ_ge1_r) h1
    have hrot_ge1 : 1 ≤ |-cx + Real.sqrt 3 * sy| ∨ 1 ≤ |-cx - Real.sqrt 3 * sy| := by
      by_contra hboth_lt
      have h1 : |-cx + Real.sqrt 3 * sy| < 1 := lt_of_not_ge (fun h => hboth_lt (Or.inl h))
      have h2 : |-cx - Real.sqrt 3 * sy| < 1 := lt_of_not_ge (fun h => hboth_lt (Or.inr h))
      have hs1 : (-cx + Real.sqrt 3 * sy) ^ 2 < 1 := by
        simpa [sq, sq_abs] using mul_self_lt_mul_self (abs_nonneg _) h1
      have hs2 : (-cx - Real.sqrt 3 * sy) ^ 2 < 1 := by
        simpa [sq, sq_abs] using mul_self_lt_mul_self (abs_nonneg _) h2
      have hsum_sq :
          (-cx + Real.sqrt 3 * sy) ^ 2 + (-cx - Real.sqrt 3 * sy) ^ 2 =
            2 * (cx ^ 2 + sy ^ 2) + 4 * sy ^ 2 := by
        have hs3 : Real.sqrt 3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
        linear_combination 2 * sy ^ 2 * hs3
      linarith [sq_nonneg sy]
    rcases hrot_ge1 with hA1 | hB1
    · have h1 : Rn ≤ |Rn * (-cx + Real.sqrt 3 * sy)| := by
        rw [abs_mul, abs_of_pos hRn_pos]; exact le_mul_of_one_le_right (le_of_lt hRn_pos) hA1
      have h2 : |Rn * (-cx + Real.sqrt 3 * sy)| ≤ 3 * θ * |(u_n : ℝ)| + 1 := by
        rw [show Rn * (-cx + Real.sqrt 3 * sy) = 3 * θ * (u_n : ℝ) - εn by linarith]
        calc |3 * θ * (u_n : ℝ) - εn| ≤ |3 * θ * (u_n : ℝ)| + |εn| := abs_sub _ _
          _ = 3 * θ * |(u_n : ℝ)| + εn := by
              rw [abs_mul, abs_of_pos (by positivity), abs_of_pos hεn_pos]
          _ ≤ 3 * θ * |(u_n : ℝ)| + 1 := by linarith
      have h3 : 3 * θ * |(u_n : ℝ)| ≤ (3 * θ + 3 * θ ^ 2) * P_sum * ((N₀ : ℝ) + 1) := by
        have hle1 : 3 * θ * |(u_n : ℝ)| ≤ 3 * θ * (P_sum * ((N₀ : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hu_le_P (by positivity)
        have hextra : 0 ≤ 3 * θ ^ 2 * (P_sum * ((N₀ : ℝ) + 1)) := by positivity
        have hassoc : (3 * θ + 3 * θ ^ 2) * (P_sum * ((N₀ : ℝ) + 1)) =
            (3 * θ + 3 * θ ^ 2) * P_sum * ((N₀ : ℝ) + 1) := by ring
        linarith
      dsimp [P_sum] at h3; linarith
    · have h1 : Rn ≤ |Rn * (-cx - Real.sqrt 3 * sy)| := by
        rw [abs_mul, abs_of_pos hRn_pos]; exact le_mul_of_one_le_right (le_of_lt hRn_pos) hB1
      have h2 : |Rn * (-cx - Real.sqrt 3 * sy)| ≤ 3 * θ ^ 2 * |(v_n : ℝ)| + 1 := by
        rw [show Rn * (-cx - Real.sqrt 3 * sy) = 3 * θ ^ 2 * (v_n : ℝ) - εn by linarith]
        calc |3 * θ ^ 2 * (v_n : ℝ) - εn| ≤ |3 * θ ^ 2 * (v_n : ℝ)| + |εn| := abs_sub _ _
          _ = 3 * θ ^ 2 * |(v_n : ℝ)| + εn := by
              rw [abs_mul, abs_of_pos (by positivity), abs_of_pos hεn_pos]
          _ ≤ 3 * θ ^ 2 * |(v_n : ℝ)| + 1 := by linarith
      have h3 : 3 * θ ^ 2 * |(v_n : ℝ)| ≤ (3 * θ + 3 * θ ^ 2) * P_sum * ((N₀ : ℝ) + 1) := by
        have hle1 : 3 * θ ^ 2 * |(v_n : ℝ)| ≤ 3 * θ ^ 2 * (P_sum * ((N₀ : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hv_le_P (by positivity)
        have hextra : 0 ≤ 3 * θ * (P_sum * ((N₀ : ℝ) + 1)) := by positivity
        have hassoc : (3 * θ + 3 * θ ^ 2) * (P_sum * ((N₀ : ℝ) + 1)) =
            (3 * θ + 3 * θ ^ 2) * P_sum * ((N₀ : ℝ) + 1) := by ring
        linarith
      dsimp [P_sum] at h3; linarith
  have hnat_ge_N₀ : N₀ ≤ max U.natAbs V.natAbs := by
    have hmax_cast : max |(U : ℝ)| |(V : ℝ)| = ((max U.natAbs V.natAbs : ℕ) : ℝ) := by
      have h1 : |(U : ℝ)| = (U.natAbs : ℝ) := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      have h2 : |(V : ℝ)| = (V.natAbs : ℝ) := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      rw [h1, h2, Nat.cast_max]
    rw [hmax_cast] at huv_growth
    exact le_of_lt (by exact_mod_cast (show (N₀ : ℝ) < ((max U.natAbs V.natAbs : ℕ) : ℝ) by linarith))
  exact cubic_cramer_upper_product hθ_pos hδ₀ hεn_pos hεn_le1 hRn_ge1 hεn_eq
    hcx_abs hsy_abs p₁ p₂ q₁ q₂ a_n u_n v_n N₀ hΔ_abs_pos hu_n_eq hv_n_eq
    hRn_gt2 hrot_lt hlin_cramer hnat_ge_N₀ hUV_ne


/-- Dual Littlewood resolution on any `ℤ`-linearly independent pair `(p₁ θ + p₂ θ², q₁ θ + q₂ θ²)`. -/
private lemma dualLittlewoodPair_int_cubic_basis {m : ℕ} (hm : 1 ≤ m)
    (p₁ p₂ q₁ q₂ : ℤ) (hΔ_ne : p₁ * q₂ - p₂ * q₁ ≠ 0) :
    DualLittlewoodPair
      ((p₁ : ℝ) * realCubeRoot (m ^ 3 + 1) + (p₂ : ℝ) * (realCubeRoot (m ^ 3 + 1)) ^ 2)
      ((q₁ : ℝ) * realCubeRoot (m ^ 3 + 1) + (q₂ : ℝ) * (realCubeRoot (m ^ 3 + 1)) ^ 2) := by
  intro δ₀ hδ₀ N₀
  rcases cubicUnitCoords_galois_decomp hm with
    ⟨hε_pos, hε_lt1, hR_gt1, hεR2, hcs, hcoords⟩
  have haper := cubic_rotation_aperiodic hm
  let θ : ℝ := realCubeRoot (m ^ 3 + 1)
  have hθ_pos : 0 < θ := (realCubeRoot_pos_and_pow_three (by omega : 1 ≤ m ^ 3 + 1)).1
  have hΔ_abs_pos : (0 : ℝ) < |((p₁ * q₂ - p₂ * q₁ : ℤ) : ℝ)| :=
    abs_pos.mpr (by exact_mod_cast hΔ_ne)
  let C_U : ℝ := (|(q₂ : ℝ)| + |(q₁ : ℝ)| + 1) * (2 / θ + 2 / θ ^ 2 + 1)
  let C_V0 : ℝ := |(p₂ : ℝ)| / (3 * θ) + |(p₁ : ℝ)| / (3 * θ ^ 2) + 1
  have hCU_pos : 0 < C_U := by dsimp [C_U]; positivity
  let δ_rot : ℝ := δ₀ / (2 * C_U * |((p₁ * q₂ - p₂ * q₁ : ℤ) : ℝ)|)
  have hδ_rot_pos : 0 < δ_rot := by dsimp [δ_rot]; positivity
  let target₁ : ℝ :=
    1 + (3 * θ + 3 * θ ^ 2) *
      (|(p₁ : ℝ)| + |(p₂ : ℝ)| + |(q₁ : ℝ)| + |(q₂ : ℝ)| + 1) * ((N₀ : ℝ) + 1)
  let target₂ : ℝ := (4 * (C_U * C_V0 * |((p₁ * q₂ - p₂ * q₁ : ℤ) : ℝ)|)) / δ₀
  have hR_sub_pos : 0 < cubicRadius m - 1 := by linarith
  obtain ⟨K₁, hK₁_gt⟩ := exists_nat_gt (max target₁ target₂ / (cubicRadius m - 1))
  obtain ⟨n, hn_ge, hrot_lt⟩ :=
    exists_so2Iter_linear_form_lt hcs haper
      (-(-(p₂ : ℝ) / (3 * θ) + (p₁ : ℝ) / (3 * θ ^ 2)))
      ((-(p₂ : ℝ) / (3 * θ) - (p₁ : ℝ) / (3 * θ ^ 2)) * Real.sqrt 3)
      hδ_rot_pos (max K₁ 1)
  have hn_pos : 1 ≤ n := le_trans (le_max_right K₁ 1) hn_ge
  have hn_ge_K₁ : K₁ ≤ n := le_trans (le_max_left K₁ 1) hn_ge
  have hRn_gt : max target₁ target₂ < (cubicRadius m) ^ n := by
    have hbern : 1 + (n : ℝ) * (cubicRadius m - 1) ≤ (cubicRadius m) ^ n :=
      one_add_mul_sub_le_pow (by linarith : (-1 : ℝ) ≤ cubicRadius m) n
    have hK_le_n : (K₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge_K₁
    have hmul_gt : max target₁ target₂ < (K₁ : ℝ) * (cubicRadius m - 1) :=
      (div_lt_iff₀ hR_sub_pos).mp hK₁_gt
    have hmul_le : (K₁ : ℝ) * (cubicRadius m - 1) ≤ (n : ℝ) * (cubicRadius m - 1) :=
      mul_le_mul_of_nonneg_right hK_le_n (le_of_lt hR_sub_pos)
    linarith
  have hRn_ge1 : (1 : ℝ) ≤ (cubicRadius m) ^ n := one_le_pow₀ (le_of_lt hR_gt1)
  have hRn_pos : 0 < (cubicRadius m) ^ n := lt_of_lt_of_le one_pos hRn_ge1
  have hεn_eq : (cubicEps m) ^ n = 1 / ((cubicRadius m) ^ n) ^ 2 := by
    have h1 : (cubicEps m) ^ n * ((cubicRadius m) ^ n) ^ 2 = 1 := by
      calc (cubicEps m) ^ n * ((cubicRadius m) ^ n) ^ 2
          = (cubicEps m) ^ n * ((cubicRadius m) ^ 2) ^ n := by
            rw [← pow_mul, mul_comm n 2, pow_mul]
        _ = (cubicEps m * (cubicRadius m) ^ 2) ^ n := (mul_pow _ _ _).symm
        _ = 1 := by rw [hεR2, one_pow]
    exact (eq_div_iff (ne_of_gt (sq_pos_of_pos hRn_pos))).mpr h1
  rcases hcoords n with ⟨hpow_n, hu_n_eq, hv_n_eq⟩
  exact cubic_cramer_witness_at_step hθ_pos hδ₀ (pow_pos hε_pos n)
    (le_of_lt (pow_lt_one₀ (le_of_lt hε_pos) hε_lt1 (by omega))) hRn_ge1 hεn_eq
    (so2Iter_norm_sq hcs n) (so2Iter_abs_le_one hcs n).1 (so2Iter_abs_le_one hcs n).2
    p₁ p₂ q₁ q₂ (cubicUnitCoords m n).1 (cubicUnitCoords m n).2.1 (cubicUnitCoords m n).2.2
    N₀ hΔ_ne hpow_n hu_n_eq hv_n_eq
    (lt_of_le_of_lt (le_max_left _ _) hRn_gt)
    (lt_of_le_of_lt (le_max_right _ _) hRn_gt)
    hrot_lt

/-- **Unconditional Resolution of `LittlewoodPair α β` Across Every Pure Cubic Field `ℚ(∛(m³ + 1))`**
(`m ≥ 1`): for **all** `α, β ∈ ℚ(∛(m³ + 1))`, `liminf_{q → ∞} q ‖q α‖ ‖q β‖ = 0` holds unconditionally. -/
theorem littlewoodPair_pure_cubic_field {m : ℕ} (hm : 1 ≤ m)
    (r₀ r₁ r₂ s₀ s₁ s₂ : ℚ) :
    let θ := realCubeRoot (m ^ 3 + 1)
    LittlewoodPair
      ((r₀ : ℝ) + (r₁ : ℝ) * θ + (r₂ : ℝ) * θ ^ 2)
      ((s₀ : ℝ) + (s₁ : ℝ) * θ + (s₂ : ℝ) * θ ^ 2) := by
  let θ : ℝ := realCubeRoot (m ^ 3 + 1)
  change LittlewoodPair
    ((r₀ : ℝ) + (r₁ : ℝ) * θ + (r₂ : ℝ) * θ ^ 2)
    ((s₀ : ℝ) + (s₁ : ℝ) * θ + (s₂ : ℝ) * θ ^ 2)
  by_cases hdet_q : r₁ * s₂ - r₂ * s₁ = 0
  · by_cases hs : s₁ = 0 ∧ s₂ = 0
    · have hdep :
          ((0 : ℚ) : ℝ) * ((r₀ : ℝ) + (r₁ : ℝ) * θ + (r₂ : ℝ) * θ ^ 2) +
            ((1 : ℚ) : ℝ) * ((s₀ : ℝ) + (s₁ : ℝ) * θ + (s₂ : ℝ) * θ ^ 2) +
            ((-s₀ : ℚ) : ℝ) = 0 := by
        rw [hs.1, hs.2]; push_cast; ring
      exact littlewoodPair_of_rat_linear_dependent (Or.inr one_ne_zero) hdep
    · obtain ⟨a, b, hab_ne, hcomb⟩ :
          ∃ a b : ℚ, (a ≠ 0 ∨ b ≠ 0) ∧
            a * r₁ + b * s₁ = 0 ∧ a * r₂ + b * s₂ = 0 := by
        by_cases hs₁ : s₁ ≠ 0
        · refine ⟨s₁, -r₁, Or.inl hs₁, by ring, ?_⟩
          linarith [hdet_q]
        · have hs₁0 : s₁ = 0 := not_ne_iff.mp hs₁
          have hs₂ : s₂ ≠ 0 := fun h0 => hs ⟨hs₁0, h0⟩
          refine ⟨s₂, -r₂, Or.inl hs₂, ?_, by ring⟩
          rw [hs₁0] at hdet_q ⊢; linarith
      have hdep :
          (a : ℝ) * ((r₀ : ℝ) + (r₁ : ℝ) * θ + (r₂ : ℝ) * θ ^ 2) +
            (b : ℝ) * ((s₀ : ℝ) + (s₁ : ℝ) * θ + (s₂ : ℝ) * θ ^ 2) +
            ((-(a * r₀ + b * s₀) : ℚ) : ℝ) = 0 := by
        have h1 : (a : ℝ) * (r₁ : ℝ) + (b : ℝ) * (s₁ : ℝ) = 0 := by exact_mod_cast hcomb.1
        have h2 : (a : ℝ) * (r₂ : ℝ) + (b : ℝ) * (s₂ : ℝ) = 0 := by exact_mod_cast hcomb.2
        push_cast
        linear_combination θ * h1 + θ ^ 2 * h2
      exact littlewoodPair_of_rat_linear_dependent hab_ne hdep
  · let D : ℕ := r₁.den * r₂.den * s₁.den * s₂.den
    have hD_ne_q : (D : ℚ) ≠ 0 := by
      dsimp [D]; push_cast
      exact mul_ne_zero
        (mul_ne_zero (mul_ne_zero (by exact_mod_cast r₁.den_nz) (by exact_mod_cast r₂.den_nz))
          (by exact_mod_cast s₁.den_nz))
        (by exact_mod_cast s₂.den_nz)
    let p₁ : ℤ := r₁.num * (r₂.den : ℤ) * (s₁.den : ℤ) * (s₂.den : ℤ)
    let p₂ : ℤ := r₂.num * (r₁.den : ℤ) * (s₁.den : ℤ) * (s₂.den : ℤ)
    let q₁ : ℤ := s₁.num * (r₁.den : ℤ) * (r₂.den : ℤ) * (s₂.den : ℤ)
    let q₂ : ℤ := s₂.num * (r₁.den : ℤ) * (r₂.den : ℤ) * (s₁.den : ℤ)
    have hp₁_q : (p₁ : ℚ) = r₁ * (D : ℚ) := by
      rw [← Rat.num_div_den r₁]; dsimp [p₁, D]; push_cast
      field_simp [show (r₁.den : ℚ) ≠ 0 by exact_mod_cast r₁.den_nz]
    have hp₂_q : (p₂ : ℚ) = r₂ * (D : ℚ) := by
      rw [← Rat.num_div_den r₂]; dsimp [p₂, D]; push_cast
      field_simp [show (r₂.den : ℚ) ≠ 0 by exact_mod_cast r₂.den_nz]
    have hq₁_q : (q₁ : ℚ) = s₁ * (D : ℚ) := by
      rw [← Rat.num_div_den s₁]; dsimp [q₁, D]; push_cast
      field_simp [show (s₁.den : ℚ) ≠ 0 by exact_mod_cast s₁.den_nz]
    have hq₂_q : (q₂ : ℚ) = s₂ * (D : ℚ) := by
      rw [← Rat.num_div_den s₂]; dsimp [q₂, D]; push_cast
      field_simp [show (s₂.den : ℚ) ≠ 0 by exact_mod_cast s₂.den_nz]
    have hΔ_ne : p₁ * q₂ - p₂ * q₁ ≠ 0 := by
      intro h0
      have h0_q : ((p₁ * q₂ - p₂ * q₁ : ℤ) : ℚ) = 0 := by exact_mod_cast h0
      have hmul : (r₁ * s₂ - r₂ * s₁) * (D : ℚ) ^ 2 = 0 := by
        push_cast at h0_q
        rw [hp₁_q, hp₂_q, hq₁_q, hq₂_q] at h0_q
        linarith
      exact hdet_q ((mul_eq_zero.mp hmul).resolve_right (pow_ne_zero 2 hD_ne_q))
    have hα_aff :
        (r₀ : ℝ) + (r₁ : ℝ) * θ + (r₂ : ℝ) * θ ^ 2 =
          ((1 / (D : ℚ) : ℚ) : ℝ) * ((p₁ : ℝ) * θ + (p₂ : ℝ) * θ ^ 2) + (r₀ : ℝ) := by
      have hp₁_r : (p₁ : ℝ) = (r₁ : ℝ) * (D : ℝ) := by exact_mod_cast hp₁_q
      have hp₂_r : (p₂ : ℝ) = (r₂ : ℝ) * (D : ℝ) := by exact_mod_cast hp₂_q
      have hD_ne_r : (D : ℝ) ≠ 0 := by exact_mod_cast hD_ne_q
      rw [hp₁_r, hp₂_r]; push_cast; field_simp [hD_ne_r]; ring
    have hβ_aff :
        (s₀ : ℝ) + (s₁ : ℝ) * θ + (s₂ : ℝ) * θ ^ 2 =
          ((1 / (D : ℚ) : ℚ) : ℝ) * ((q₁ : ℝ) * θ + (q₂ : ℝ) * θ ^ 2) + (s₀ : ℝ) := by
      have hq₁_r : (q₁ : ℝ) = (s₁ : ℝ) * (D : ℝ) := by exact_mod_cast hq₁_q
      have hq₂_r : (q₂ : ℝ) = (s₂ : ℝ) * (D : ℝ) := by exact_mod_cast hq₂_q
      have hD_ne_r : (D : ℝ) ≠ 0 := by exact_mod_cast hD_ne_q
      rw [hq₁_r, hq₂_r]; push_cast; field_simp [hD_ne_r]; ring
    rw [hα_aff, hβ_aff]
    refine (littlewoodPair_rat_affine_iff (one_div_ne_zero hD_ne_q)
      (one_div_ne_zero hD_ne_q) r₀ s₀).mpr ?_
    rw [littlewoodPair_iff_dualLittlewoodPair]
    exact dualLittlewoodPair_int_cubic_basis hm p₁ p₂ q₁ q₂ hΔ_ne

/-- **Unconditional Littlewood Resolution for `(∛(m³ + 1), ∛(m³ + 1)²)` (`m ≥ 1`)**:
`{1, ∛(m³ + 1), ∛(m³ + 1)²}` are linearly independent over `ℚ` and satisfy `LittlewoodPair`. -/
theorem littlewoodPair_cbrt_succ_cube {m : ℕ} (hm : 1 ≤ m) :
    let θ := realCubeRoot (m ^ 3 + 1)
    (∀ c₀ c₁ c₂ : ℚ,
      (c₀ : ℝ) + (c₁ : ℝ) * θ + (c₂ : ℝ) * θ ^ 2 = 0 →
        c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0) ∧
    LittlewoodPair θ (θ ^ 2) := by
  refine ⟨cbrt_succ_cube_rat_linear_independent hm, ?_⟩
  have h := littlewoodPair_pure_cubic_field hm 0 1 0 0 0 1
  simpa using h

theorem realCubeRoot_two_sq_eq_realCubeRoot_four :
    (realCubeRoot 2) ^ 2 = realCubeRoot 4 := by
  have h2 := realCubeRoot_pos_and_pow_three (d := 2) (by norm_num)
  have h4 := realCubeRoot_pos_and_pow_three (d := 4) (by norm_num)
  let x : ℝ := (realCubeRoot 2) ^ 2
  let y : ℝ := realCubeRoot 4
  have hpow_eq : x ^ 3 = y ^ 3 := by
    have h2_pow : (realCubeRoot 2) ^ 3 = (2 : ℝ) := by simpa using h2.2
    have h4_pow : (realCubeRoot 4) ^ 3 = (4 : ℝ) := by simpa using h4.2
    dsimp [x, y]
    calc ((realCubeRoot 2) ^ 2) ^ 3 = ((realCubeRoot 2) ^ 3) ^ 2 := by ring
      _ = (2 : ℝ) ^ 2 := by rw [h2_pow]
      _ = (4 : ℝ) := by norm_num
      _ = (realCubeRoot 4) ^ 3 := h4_pow.symm
  have hfac : (x - y) * (x ^ 2 + x * y + y ^ 2) = 0 := by linear_combination hpow_eq
  have hx_pos : 0 < x := sq_pos_of_pos h2.1
  have hy_pos : 0 < y := h4.1
  have hquad_pos : 0 < x ^ 2 + x * y + y ^ 2 := by positivity
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right (ne_of_gt hquad_pos))

/-- **Unconditional Littlewood Resolution for `(∛2, ∛4)`**:
`{1, ∛2, ∛4}` are linearly independent over `ℚ` and `liminf_{q → ∞} q ‖q ∛2‖ ‖q ∛4‖ = 0`. -/
theorem littlewoodPair_cbrt2_cbrt4 :
    (∀ c₀ c₁ c₂ : ℚ,
      (c₀ : ℝ) + (c₁ : ℝ) * realCubeRoot 2 + (c₂ : ℝ) * realCubeRoot 4 = 0 →
        c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0) ∧
    LittlewoodPair (realCubeRoot 2) (realCubeRoot 4) := by
  rw [← realCubeRoot_two_sq_eq_realCubeRoot_four]
  simpa using littlewoodPair_cbrt_succ_cube (m := 1) le_rfl

/-- **Unconditional Littlewood Resolution Across the Entire Cubic Field `ℚ(∛2)`**:
every pair `(α, β) ∈ ℚ(∛2) × ℚ(∛2)` satisfies `LittlewoodPair α β`. -/
theorem littlewoodPair_rat_cbrt2_field (r₀ r₁ r₂ s₀ s₁ s₂ : ℚ) :
    LittlewoodPair
      ((r₀ : ℝ) + (r₁ : ℝ) * realCubeRoot 2 + (r₂ : ℝ) * realCubeRoot 4)
      ((s₀ : ℝ) + (s₁ : ℝ) * realCubeRoot 2 + (s₂ : ℝ) * realCubeRoot 4) := by
  rw [← realCubeRoot_two_sq_eq_realCubeRoot_four]
  simpa using littlewoodPair_pure_cubic_field (m := 1) le_rfl r₀ r₁ r₂ s₀ s₁ s₂

end TruthMines.LittlewoodConjecture
