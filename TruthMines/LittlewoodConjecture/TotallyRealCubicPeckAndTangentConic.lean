import TruthMines.LittlewoodConjecture.CubicFieldResolutionAndRotation

/-!
# Totally Real Cyclic Cubic Quantitative Peck `O(1 / log q)` Resolution & Biquadratic Tangent-Conic Square-Norm Collapse

This module advances the number-field and Diophantine geometry program in
`TruthMines.LittlewoodConjecture` along two tightly coupled directions:

1. **Unconditional Quantitative Peck `O(1 / log q)` Resolution Across All Shanks Totally Real
   Cyclic Cubic Fields `ℚ(θ_a)` (`X³ - a X² - (a + 3) X - 1 = 0`, `a ≥ -1`)**:
   - Whereas `CubicFieldResolutionAndRotation` resolved complex-cubic fields (`r₁ = 1, r₂ = 1`,
     unit rank `1`) via aperiodic `SO(2, ℝ)` rotation, totally real cubic fields (`r₁ = 3, r₂ = 0`,
     unit rank `2`) have three purely real embeddings and no rotational conjugate pair.
   - For every integer `a ≥ -1`, we construct the primary root `θ₁ = shanksRoot1 a > 1` of
     Shanks' simplest cubic polynomial `f_a(X) = X³ - a X² - (a + 3) X - 1` along with its
     explicit polynomial Galois conjugates `θ₂ = θ₁² - (a + 1) θ₁ - 2 = -1 / (θ₁ + 1) ∈ (-1/2, 0)`
     and `θ₃ = -θ₁² + a θ₁ + (a + 2) = -(θ₁ + 1) / θ₁ ∈ (-2, -1)` inside `ℤ[θ₁]`.
   - Proves `ℚ`-irreducibility and `ℚ`-linear independence of `{1, θ₁, θ₁²}` for **every** `a ∈ ℤ`
     via 2-adic parity, and proves logarithmic independence `(θ₁ + 1)^p ≠ θ₁^q` (`(p, q) ≠ (0, 0)`)
     via conjugate-magnitude reversal at `θ₂`.
   - Combining homogeneous rank-2 Dirichlet unit balancing `ε = η^{2P} ζ^{2Q}` with the explicit
     Hilbert-90 / Galois-difference multiplier `ν = ±(σ²(A) - σ(A))` (which cancels the leading
     `ε₁^{-1/2}` term in `q α - p₁` **identically**), proves Peck's (1961) quantitative logarithmic
     bound unconditionally for **every** pair `(α, β) ∈ ℚ(θ_a)²`:
     `∃ C > 0, ∀ N : ℕ, ∃ q ≥ max N 2, (q : ℝ) * ‖q α‖ * ‖q β‖ ≤ C / log q`,
     resolving `LittlewoodPair α β` unconditionally across all `(α, β) ∈ ℚ(θ_a)²` (including the
     minimal-discriminant `Δ = 49` field `ℚ(2 cos(2π/7))` at `a = -1` and `Δ = 81` field
     `ℚ(2 cos(2π/9))` at `a = 0`).

2. **Biquadratic Tangent-Conic Square-Norm Collapse, 3-Adic `D = 1` Obstruction for `(√2, √3)`,
   and Minimal `D = 5` Anti-Correlated Split-Pell Pencil**:
   - Proves that on the quadratic tangent-conic locus `m² = (a r² + b s²)(u₀² + v₀²)`, the
     irreducible degree-4 biquadratic norm collapses to an exact integer square:
     `biquadraticNorm a b (r u₀) (s v₀) m = (b s² u₀² - a r² v₀²)²`,
     and on the discriminant-`D` conic pair `a r² + b s² = D w²`, `u₀² + v₀² = D z²` (`m = D w z`)
     equals `D² ((w u₀)² - a (r z)²)² = D² (b (s z)² - (w v₀)²)²`.
   - Proves the sub-square-root conic sufficiency theorem for `LittlewoodPair (√a) (√b)` and
     `LittlewoodPair (√2) (√3)`, establishes the 3-adic Hasse–Minkowski obstruction eliminating the
     `D = 1` conic `2 r² + 3 s² = w²`, and identifies the unit slice of the minimal `D = 5` conic
     for `(√2, √3)` with the anti-correlated primal split-Pell pencil `(p₁² - 2 q²) + (p₂² - 3 q²) = 0`.
-/

set_option autoImplicit false

namespace TruthMines.LittlewoodConjecture

/-! ## Section 1: Elementary Logarithmic-Ratio Inequality & 1D Homogeneous Dirichlet Balancing -/

/-- Calculus-free ratio proximity from `Real.log_le_sub_one_of_pos`:
for `w > 0` and `0 ≤ δ ≤ 1 / 2`, `|log w| ≤ δ` implies `|w - 1| ≤ 2 δ`. -/
theorem abs_sub_one_le_two_mul_of_abs_log_le {w δ : ℝ}
    (hw : 0 < w) (hδ : δ ≤ 1 / 2) (hlog : |Real.log w| ≤ δ) :
    |w - 1| ≤ 2 * δ := by
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans hlog
  have hlog_bounds : -δ ≤ Real.log w ∧ Real.log w ≤ δ := abs_le.mp hlog
  have h_lower : 1 - 2 * δ ≤ w := by
    have h1 : Real.log w ≤ w - 1 := Real.log_le_sub_one_of_pos hw
    linarith
  have h_upper : w ≤ 1 + 2 * δ := by
    have hinv_pos : 0 < w⁻¹ := inv_pos.mpr hw
    have h2 : Real.log w⁻¹ ≤ w⁻¹ - 1 := Real.log_le_sub_one_of_pos hinv_pos
    rw [Real.log_inv] at h2
    have h3 : 1 - δ ≤ w⁻¹ := by linarith
    have h1mδ : 0 < 1 - δ := by linarith
    have hw_le : w ≤ 1 / (1 - δ) := by
      rw [le_div_iff₀ h1mδ]
      have hmul : w * (1 - δ) ≤ w * w⁻¹ :=
        mul_le_mul_of_nonneg_left h3 (le_of_lt hw)
      rwa [mul_inv_cancel₀ (ne_of_gt hw)] at hmul
    have hfrac : 1 / (1 - δ) ≤ 1 + 2 * δ := by
      rw [div_le_iff₀ h1mδ]
      nlinarith
    exact hw_le.trans hfrac
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Homogeneous 1D Dirichlet linear-difference lemma on `{1, …, H}`:
for any `u > 0`, `v > 0`, and integer scale `H ≥ 1`, there exist `P, Q : ℕ` with `1 ≤ P ≤ H`,
`Q v ≤ P u + v`, and `|Q v - P u| < v / H`. -/
theorem exists_dirichlet_pos_linear_diff_lt {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    {H : ℕ} (hH : 1 ≤ H) :
    ∃ P Q : ℕ, 1 ≤ P ∧ P ≤ H ∧ (Q : ℝ) * v ≤ (P : ℝ) * u + v ∧
      |(Q : ℝ) * v - (P : ℝ) * u| < v / (H : ℝ) := by
  let α : ℝ := u / v
  have hα_pos : 0 < α := div_pos hu hv
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  let frac : ℕ → ℝ := fun k => (k : ℝ) * α - (⌊(k : ℝ) * α⌋₊ : ℝ)
  have hfrac_mem : ∀ k : ℕ, 0 ≤ frac k ∧ frac k < 1 := by
    intro k
    have hk0 : 0 ≤ (k : ℝ) * α := mul_nonneg (Nat.cast_nonneg k) (le_of_lt hα_pos)
    exact ⟨sub_nonneg.mpr (Nat.floor_le hk0),
      sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one _)⟩
  let bin : Fin (H + 1) → Fin H := fun i =>
    ⟨min (H - 1) ⌊(H : ℝ) * frac i.1⌋₊, by omega⟩
  have hcard : Fintype.card (Fin H) < Fintype.card (Fin (H + 1)) := by
    simp
  obtain ⟨i, j, hij, hbin⟩ := Fintype.exists_ne_map_eq_of_card_lt bin hcard
  have hbin_val : min (H - 1) ⌊(H : ℝ) * frac i.1⌋₊ =
      min (H - 1) ⌊(H : ℝ) * frac j.1⌋₊ := congrArg Fin.val hbin
  have hfloor_lt : ∀ k : ℕ, ⌊(H : ℝ) * frac k⌋₊ ≤ H - 1 := by
    intro k
    have hlt : (H : ℝ) * frac k < (H : ℝ) := by
      calc (H : ℝ) * frac k < (H : ℝ) * 1 :=
            mul_lt_mul_of_pos_left (hfrac_mem k).2 hH_pos
        _ = (H : ℝ) := mul_one _
    have hnat_lt : ⌊(H : ℝ) * frac k⌋₊ < H :=
      (Nat.floor_lt (mul_nonneg (le_of_lt hH_pos) (hfrac_mem k).1)).mpr hlt
    omega
  rw [Nat.min_eq_right (hfloor_lt i.1), Nat.min_eq_right (hfloor_lt j.1)] at hbin_val
  have hfrac_diff : |frac j.1 - frac i.1| < 1 / (H : ℝ) := by
    let b : ℕ := ⌊(H : ℝ) * frac i.1⌋₊
    have hi_lo : (b : ℝ) ≤ (H : ℝ) * frac i.1 :=
      Nat.floor_le (mul_nonneg (le_of_lt hH_pos) (hfrac_mem i.1).1)
    have hi_hi : (H : ℝ) * frac i.1 < (b : ℝ) + 1 := Nat.lt_floor_add_one _
    have hj_lo : (b : ℝ) ≤ (H : ℝ) * frac j.1 := by
      dsimp [b]; rw [hbin_val]
      exact Nat.floor_le (mul_nonneg (le_of_lt hH_pos) (hfrac_mem j.1).1)
    have hj_hi : (H : ℝ) * frac j.1 < (b : ℝ) + 1 := by
      dsimp [b]; rw [hbin_val]; exact Nat.lt_floor_add_one _
    have habs_H : |(H : ℝ) * (frac j.1 - frac i.1)| < 1 :=
      abs_lt.mpr ⟨by linarith, by linarith⟩
    rw [abs_mul, abs_of_pos hH_pos] at habs_H
    exact (lt_div_iff₀' hH_pos).mpr habs_H
  wlog hlt_ij : i.1 < j.1 generalizing i j
  · have hji : j.1 < i.1 := lt_of_le_of_ne (not_lt.mp hlt_ij) (Fin.val_ne_of_ne hij.symm)
    refine this j i hij.symm hbin.symm hbin_val.symm ?_ hji
    rwa [abs_sub_comm]
  · let P : ℕ := j.1 - i.1
    have hP1 : 1 ≤ P := by omega
    have hPH : P ≤ H := by omega
    have hmono : ⌊(i.1 : ℝ) * α⌋₊ ≤ ⌊(j.1 : ℝ) * α⌋₊ := by
      apply Nat.floor_mono
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (le_of_lt hlt_ij)) (le_of_lt hα_pos)
    let Q : ℕ := ⌊(j.1 : ℝ) * α⌋₊ - ⌊(i.1 : ℝ) * α⌋₊
    refine ⟨P, Q, hP1, hPH, ?_, ?_⟩
    · have hdiff_eq : (P : ℝ) * α - (Q : ℝ) = frac j.1 - frac i.1 := by
        dsimp [P, Q, frac]
        rw [Nat.cast_sub (le_of_lt hlt_ij), Nat.cast_sub hmono]
        ring
      have hQα : (Q : ℝ) ≤ (P : ℝ) * α + 1 := by
        have h1 := (abs_lt.mp hfrac_diff).1
        have h1H : 1 / (H : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hH) (le_of_lt hH_pos)
        linarith
      have hmul := mul_le_mul_of_nonneg_right hQα (le_of_lt hv)
      have heq : ((P : ℝ) * α + 1) * v = (P : ℝ) * u + v := by
        dsimp [α]; field_simp [ne_of_gt hv]
      linarith
    · have hdiff_eq : (Q : ℝ) - (P : ℝ) * α = -(frac j.1 - frac i.1) := by
        dsimp [P, Q, frac]
        rw [Nat.cast_sub (le_of_lt hlt_ij), Nat.cast_sub hmono]
        ring
      have hmul : |(Q : ℝ) - (P : ℝ) * α| * v < (1 / (H : ℝ)) * v :=
        mul_lt_mul_of_pos_right (by rw [hdiff_eq, abs_neg]; exact hfrac_diff) hv
      have hlhs : |(Q : ℝ) - (P : ℝ) * α| * v = |(Q : ℝ) * v - (P : ℝ) * u| := by
        calc |(Q : ℝ) - (P : ℝ) * α| * v
            = |(Q : ℝ) - (P : ℝ) * α| * |v| := by rw [abs_of_pos hv]
          _ = |((Q : ℝ) - (P : ℝ) * α) * v| := (abs_mul _ _).symm
          _ = |(Q : ℝ) * v - (P : ℝ) * u| := by
              congr 1; dsimp [α]; field_simp [ne_of_gt hv]
      rw [hlhs, one_div_mul_eq_div] at hmul
      exact hmul

/-- Under `ℚ`-linear independence of `u, v > 0`, choosing a sufficiently large Dirichlet scale
`H ≥ H_min` forces the exponent `P` in `exists_dirichlet_pos_linear_diff_lt` above any prescribed
threshold `M : ℕ`. -/
theorem exists_dirichlet_pos_linear_diff_lt_large {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hind : ∀ p q : ℕ, 1 ≤ p → (p : ℝ) * u ≠ (q : ℝ) * v)
    (M H_min : ℕ) :
    ∃ H P Q : ℕ, max H_min 1 ≤ H ∧ M ≤ P ∧ P ≤ H ∧
      (Q : ℝ) * v ≤ (P : ℝ) * u + v ∧
      |(Q : ℝ) * v - (P : ℝ) * u| < v / (H : ℝ) := by
  by_cases hM : M ≤ 1
  · let H : ℕ := max H_min 1
    have hH1 : 1 ≤ H := le_max_right H_min 1
    obtain ⟨P, Q, hP1, hPH, hQ, hdiff⟩ := exists_dirichlet_pos_linear_diff_lt hu hv hH1
    exact ⟨H, P, Q, le_rfl, hM.trans hP1, hPH, hQ, hdiff⟩
  · have hM2 : 2 ≤ M := by omega
    let Q_cap : ℕ := ⌊(M : ℝ) * (u / v)⌋₊ + 2
    let S : Finset (ℕ × ℕ) := (Finset.Icc 1 (M - 1)) ×ˢ (Finset.Icc 0 Q_cap)
    have hS_ne : S.Nonempty := ⟨(1, 0), Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩⟩⟩
    let μ : ℝ := S.inf' hS_ne (fun pq => |(pq.2 : ℝ) * v - (pq.1 : ℝ) * u|)
    have hμ_pos : 0 < μ := by
      rw [Finset.lt_inf'_iff]
      intro pq hpq
      have hp1 : 1 ≤ pq.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp hpq).1).1
      exact abs_pos.mpr (sub_ne_zero.mpr (hind pq.1 pq.2 hp1).symm)
    let H : ℕ := max (max H_min 1) (⌊v / μ⌋₊ + 1)
    have hH_ge : max H_min 1 ≤ H := le_max_left _ _
    have hH1 : 1 ≤ H := (le_max_right H_min 1).trans hH_ge
    have hvH_lt : v / (H : ℝ) < μ := by
      have hH_gt : v / μ < (H : ℝ) :=
        (Nat.lt_floor_add_one (v / μ)).trans_le (by exact_mod_cast (le_max_right (max H_min 1) _))
      have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
      rw [div_lt_iff₀ hH_pos]
      have hmul := mul_lt_mul_of_pos_left hH_gt hμ_pos
      rwa [mul_div_cancel₀ _ (ne_of_gt hμ_pos)] at hmul
    obtain ⟨P, Q, hP1, hPH, hQ, hdiff⟩ := exists_dirichlet_pos_linear_diff_lt hu hv hH1
    have hMP : M ≤ P := by
      by_contra hlt
      have hPM : P ≤ M - 1 := by omega
      have hQ_le : Q ≤ Q_cap := by
        have hQv : (Q : ℝ) * v ≤ (M : ℝ) * u + v := by
          have hPM_r : (P : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : P ≤ M)
          nlinarith
        have hQ_div : (Q : ℝ) ≤ (M : ℝ) * (u / v) + 1 := by
          rw [← mul_le_mul_iff_left₀ hv]
          have heq : ((M : ℝ) * (u / v) + 1) * v = (M : ℝ) * u + v := by
            field_simp [ne_of_gt hv]
          linarith
        have hfloor : (M : ℝ) * (u / v) < (⌊(M : ℝ) * (u / v)⌋₊ : ℝ) + 1 :=
          Nat.lt_floor_add_one _
        have hQ_lt : (Q : ℝ) < (Q_cap : ℝ) := by
          dsimp [Q_cap]; push_cast; linarith
        exact le_of_lt (by exact_mod_cast hQ_lt)
      have hmem : (P, Q) ∈ S := Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨hP1, hPM⟩, Finset.mem_Icc.mpr ⟨Nat.zero_le Q, hQ_le⟩⟩
      have hle : μ ≤ |(Q : ℝ) * v - (P : ℝ) * u| :=
        Finset.inf'_le (fun pq : ℕ × ℕ => |(pq.2 : ℝ) * v - (pq.1 : ℝ) * u|) hmem
      linarith
    exact ⟨H, P, Q, hH_ge, hMP, hPH, hQ, hdiff⟩

/-! ## Section 2: Shanks Simplest Totally Real Cyclic Cubic Fields `ℚ(θ_a)` & Peck's `O(1 / log q)` Theorem -/

/-- Shanks' simplest cubic polynomial `f_a(x) = x³ - a x² - (a + 3) x - 1` (`a ∈ ℤ`). -/
def shanksCubicPoly (a : ℤ) (x : ℝ) : ℝ :=
  x ^ 3 - (a : ℝ) * x ^ 2 - ((a : ℝ) + 3) * x - 1

private lemma exists_shanksRoot1 {a : ℤ} (ha : -1 ≤ a) :
    ∃ θ : ℝ, 1 < θ ∧ shanksCubicPoly a θ = 0 := by
  let B : ℝ := (a : ℝ) + 3
  have ha_r : (-1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have h1B : (1 : ℝ) ≤ B := by dsimp [B]; linarith
  have hf1 : shanksCubicPoly a 1 ≤ 0 := by
    unfold shanksCubicPoly; linarith
  have hfB : 0 ≤ shanksCubicPoly a B := by
    unfold shanksCubicPoly; dsimp [B]; nlinarith
  have hcont : ContinuousOn (shanksCubicPoly a) (Set.Icc 1 B) := by
    unfold shanksCubicPoly
    fun_prop
  have h0_mem : (0 : ℝ) ∈ shanksCubicPoly a '' Set.Icc 1 B :=
    intermediate_value_Icc h1B hcont ⟨hf1, hfB⟩
  rcases h0_mem with ⟨θ, ⟨h1θ, _⟩, hθ0⟩
  have hne1 : θ ≠ 1 := by
    intro h
    rw [h] at hθ0
    unfold shanksCubicPoly at hθ0
    linarith
  exact ⟨θ, lt_of_le_of_ne h1θ hne1.symm, hθ0⟩

/-- Primary real root `θ₁ > 1` of `x³ - a x² - (a + 3) x - 1 = 0` for `a ≥ -1` (`0` if `a < -1`). -/
noncomputable def shanksRoot1 (a : ℤ) : ℝ :=
  if ha : -1 ≤ a then Classical.choose (exists_shanksRoot1 ha) else 0

theorem shanksRoot1_gt_one_and_poly {a : ℤ} (ha : -1 ≤ a) :
    1 < shanksRoot1 a ∧ shanksCubicPoly a (shanksRoot1 a) = 0 := by
  unfold shanksRoot1
  simp only [ha, ↓reduceDIte]
  exact Classical.choose_spec (exists_shanksRoot1 ha)

/-- Second real Galois conjugate `θ₂ = θ₁² - (a + 1) θ₁ - 2 = -1 / (θ₁ + 1) ∈ (-1/2, 0)`. -/
noncomputable def shanksRoot2 (a : ℤ) : ℝ :=
  (shanksRoot1 a) ^ 2 - ((a : ℝ) + 1) * shanksRoot1 a - 2

/-- Third real Galois conjugate `θ₃ = -θ₁² + a θ₁ + (a + 2) = -(θ₁ + 1) / θ₁ ∈ (-2, -1)`. -/
noncomputable def shanksRoot3 (a : ℤ) : ℝ :=
  -(shanksRoot1 a) ^ 2 + (a : ℝ) * shanksRoot1 a + ((a : ℝ) + 2)

theorem shanksRoot2_eq_neg_inv {a : ℤ} (ha : -1 ≤ a) :
    shanksRoot2 a = -1 / (shanksRoot1 a + 1) := by
  obtain ⟨h1, hpoly⟩ := shanksRoot1_gt_one_and_poly ha
  unfold shanksCubicPoly at hpoly
  have hpos : shanksRoot1 a + 1 ≠ 0 := by linarith
  rw [eq_div_iff hpos]
  unfold shanksRoot2
  linear_combination hpoly

theorem shanksRoot3_eq_neg_div {a : ℤ} (ha : -1 ≤ a) :
    shanksRoot3 a = -(shanksRoot1 a + 1) / shanksRoot1 a := by
  obtain ⟨h1, hpoly⟩ := shanksRoot1_gt_one_and_poly ha
  unfold shanksCubicPoly at hpoly
  have hpos : shanksRoot1 a ≠ 0 := by linarith
  rw [eq_div_iff hpos]
  unfold shanksRoot3
  linear_combination -hpoly

theorem shanksRoots_poly_and_prod {a : ℤ} (ha : -1 ≤ a) :
    shanksCubicPoly a (shanksRoot2 a) = 0 ∧
      shanksCubicPoly a (shanksRoot3 a) = 0 ∧
      shanksRoot1 a * shanksRoot2 a * shanksRoot3 a = 1 := by
  obtain ⟨h1, hpoly⟩ := shanksRoot1_gt_one_and_poly ha
  have hr2 := shanksRoot2_eq_neg_inv ha
  have hr3 := shanksRoot3_eq_neg_div ha
  have hθ0 : shanksRoot1 a ≠ 0 := by linarith
  have hθ1 : shanksRoot1 a + 1 ≠ 0 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [hr2]; unfold shanksCubicPoly at hpoly ⊢
    field_simp [hθ1]
    linear_combination -hpoly
  · rw [hr3]; unfold shanksCubicPoly at hpoly ⊢
    field_simp [hθ0]
    linear_combination hpoly
  · rw [hr2, hr3]
    field_simp [hθ0, hθ1]

theorem shanksRoot2_bounds {a : ℤ} (ha : -1 ≤ a) :
    -1 / 2 < shanksRoot2 a ∧ shanksRoot2 a < 0 ∧
      1 / 2 < shanksRoot2 a + 1 ∧ shanksRoot2 a + 1 < 1 := by
  have h1 : 1 < shanksRoot1 a := (shanksRoot1_gt_one_and_poly ha).1
  have hr2 := shanksRoot2_eq_neg_inv ha
  have hden : 2 < shanksRoot1 a + 1 := by linarith
  have hpos : 0 < shanksRoot1 a + 1 := by linarith
  rw [hr2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) hpos]; linarith
  · exact div_neg_of_neg_of_pos (by norm_num) hpos
  · have : -1 / (shanksRoot1 a + 1) + 1 = shanksRoot1 a / (shanksRoot1 a + 1) := by
      field_simp [ne_of_gt hpos]; ring
    rw [this, div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) hpos]; linarith
  · linarith [div_neg_of_neg_of_pos (by norm_num : (-1 : ℝ) < 0) hpos]

/-- Evaluation of an integer triple `(c₀, c₁, c₂) ∈ ℤ³` as `c₀ + c₁ x + c₂ x²` at `x ∈ ℝ`. -/
def evalShanks (x : ℝ) (c : ℤ × ℤ × ℤ) : ℝ :=
  (c.1 : ℝ) + (c.2.1 : ℝ) * x + (c.2.2 : ℝ) * x ^ 2

/-- Multiplication on `ℤ[θ_a] ≃ ℤ³` modulo `θ³ = a θ² + (a + 3) θ + 1`. -/
def shanksIntMul (a : ℤ) (c d : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  let e₃ : ℤ := c.2.1 * d.2.2 + c.2.2 * d.2.1
  let e₄ : ℤ := c.2.2 * d.2.2
  (c.1 * d.1 + e₃ + a * e₄,
   c.1 * d.2.1 + c.2.1 * d.1 + (a + 3) * e₃ + (1 + a * (a + 3)) * e₄,
   c.1 * d.2.2 + c.2.1 * d.2.1 + c.2.2 * d.1 + a * e₃ + (a ^ 2 + a + 3) * e₄)

/-- Natural-number power in `ℤ[θ_a] ≃ ℤ³`. -/
def shanksIntPow (a : ℤ) (c : ℤ × ℤ × ℤ) : ℕ → ℤ × ℤ × ℤ
  | 0 => (1, 0, 0)
  | n + 1 => shanksIntMul a (shanksIntPow a c n) c

/-- Componentwise subtraction on `ℤ³`. -/
def shanksIntSub (c d : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (c.1 - d.1, c.2.1 - d.2.1, c.2.2 - d.2.2)

/-- Componentwise negation on `ℤ³`. -/
def shanksIntNeg (c : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (-c.1, -c.2.1, -c.2.2)

/-- Order-3 cyclic Galois endomorphism `σ : θ ↦ θ² - (a + 1) θ - 2` on `ℤ[θ_a] ≃ ℤ³`. -/
def shanksSigma (a : ℤ) (c : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  let s₁ : ℤ × ℤ × ℤ := (-2, -(a + 1), 1)
  let s₂ : ℤ × ℤ × ℤ := shanksIntMul a s₁ s₁
  (c.1 + c.2.1 * s₁.1 + c.2.2 * s₂.1,
   c.2.1 * s₁.2.1 + c.2.2 * s₂.2.1,
   c.2.1 * s₁.2.2 + c.2.2 * s₂.2.2)

/-- Exact integer field trace `Tr_{ℚ(θ_a)/ℚ}(c₀ + c₁ θ + c₂ θ²) = 3 c₀ + a c₁ + (a² + 2a + 6) c₂`. -/
def shanksTrace (a : ℤ) (c : ℤ × ℤ × ℤ) : ℤ :=
  3 * c.1 + a * c.2.1 + (a ^ 2 + 2 * a + 6) * c.2.2

theorem evalShanks_shanksIntMul {a : ℤ} {x : ℝ} (hx : shanksCubicPoly a x = 0)
    (c d : ℤ × ℤ × ℤ) :
    evalShanks x (shanksIntMul a c d) = evalShanks x c * evalShanks x d := by
  unfold evalShanks shanksIntMul shanksCubicPoly at *
  dsimp only
  push_cast
  linear_combination
    -(((c.2.1 : ℝ) * (d.2.2 : ℝ) + (c.2.2 : ℝ) * (d.2.1 : ℝ)) +
      (c.2.2 : ℝ) * (d.2.2 : ℝ) * (x + (a : ℝ))) * hx

theorem evalShanks_shanksIntPow {a : ℤ} {x : ℝ} (hx : shanksCubicPoly a x = 0)
    (c : ℤ × ℤ × ℤ) (n : ℕ) :
    evalShanks x (shanksIntPow a c n) = (evalShanks x c) ^ n := by
  induction n with
  | zero =>
    unfold shanksIntPow evalShanks
    simp
  | succ k ih =>
    rw [shanksIntPow, evalShanks_shanksIntMul hx, ih, pow_succ]

theorem evalShanks_shanksIntSub (x : ℝ) (c d : ℤ × ℤ × ℤ) :
    evalShanks x (shanksIntSub c d) = evalShanks x c - evalShanks x d := by
  unfold evalShanks shanksIntSub
  push_cast; ring

theorem evalShanks_shanksIntNeg (x : ℝ) (c : ℤ × ℤ × ℤ) :
    evalShanks x (shanksIntNeg c) = -evalShanks x c := by
  unfold evalShanks shanksIntNeg
  push_cast; ring

theorem evalShanks_shanksSigma {a : ℤ} {x : ℝ} (hx : shanksCubicPoly a x = 0)
    (c : ℤ × ℤ × ℤ) :
    evalShanks x (shanksSigma a c) = evalShanks (x ^ 2 - ((a : ℝ) + 1) * x - 2) c := by
  have hs₂ := evalShanks_shanksIntMul hx (-2, -(a + 1), 1) (-2, -(a + 1), 1)
  have hs₁ : evalShanks x (-2, -(a + 1), 1) = x ^ 2 - ((a : ℝ) + 1) * x - 2 := by
    unfold evalShanks; push_cast; ring
  rw [hs₁] at hs₂
  have hlin : evalShanks x (shanksSigma a c) =
      (c.1 : ℝ) + (c.2.1 : ℝ) * evalShanks x (-2, -(a + 1), 1) +
        (c.2.2 : ℝ) * evalShanks x (shanksIntMul a (-2, -(a + 1), 1) (-2, -(a + 1), 1)) := by
    unfold shanksSigma evalShanks
    dsimp only
    push_cast; ring
  rw [hlin, hs₁, hs₂]
  unfold evalShanks
  ring

theorem evalShanks_shanksSigma_perm {a : ℤ} (ha : -1 ≤ a) (c : ℤ × ℤ × ℤ) :
    evalShanks (shanksRoot1 a) (shanksSigma a c) = evalShanks (shanksRoot2 a) c ∧
      evalShanks (shanksRoot2 a) (shanksSigma a c) = evalShanks (shanksRoot3 a) c ∧
      evalShanks (shanksRoot3 a) (shanksSigma a c) = evalShanks (shanksRoot1 a) c := by
  obtain ⟨h1, hp1⟩ := shanksRoot1_gt_one_and_poly ha
  obtain ⟨hp2, hp3, _⟩ := shanksRoots_poly_and_prod ha
  have hr2 := shanksRoot2_eq_neg_inv ha
  have hr3 := shanksRoot3_eq_neg_div ha
  have hθ0 : shanksRoot1 a ≠ 0 := by linarith
  have hθ1 : shanksRoot1 a + 1 ≠ 0 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [evalShanks_shanksSigma hp1]; rfl
  · rw [evalShanks_shanksSigma hp2]
    congr 1
    have hmul1 : (shanksRoot2 a + 1) * ((shanksRoot2 a) ^ 2 - ((a : ℝ) + 1) * shanksRoot2 a - 2) =
        -1 := by
      unfold shanksCubicPoly at hp2; linear_combination hp2
    have hmul2 : (shanksRoot2 a + 1) * shanksRoot3 a = -1 := by
      rw [hr2, hr3]; field_simp [hθ0, hθ1]; ring
    have h2pos : shanksRoot2 a + 1 ≠ 0 := by
      linarith [(shanksRoot2_bounds ha).2.2.1]
    exact mul_left_cancel₀ h2pos (hmul1.trans hmul2.symm)
  · rw [evalShanks_shanksSigma hp3]
    congr 1
    have hmul1 : (shanksRoot3 a + 1) * ((shanksRoot3 a) ^ 2 - ((a : ℝ) + 1) * shanksRoot3 a - 2) =
        -1 := by
      unfold shanksCubicPoly at hp3; linear_combination hp3
    have hmul2 : (shanksRoot3 a + 1) * shanksRoot1 a = -1 := by
      rw [hr3]; field_simp [hθ0]; ring
    have h3ne : shanksRoot3 a + 1 ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hmul2; norm_num at hmul2
    exact mul_left_cancel₀ h3ne (hmul1.trans hmul2.symm)

theorem shanksTrace_eq_sum_conjugates {a : ℤ} (ha : -1 ≤ a) (c : ℤ × ℤ × ℤ) :
    (shanksTrace a c : ℝ) =
      evalShanks (shanksRoot1 a) c + evalShanks (shanksRoot2 a) c +
        evalShanks (shanksRoot3 a) c := by
  have hp1 := (shanksRoot1_gt_one_and_poly ha).2
  unfold shanksCubicPoly at hp1
  unfold shanksTrace evalShanks shanksRoot2 shanksRoot3
  push_cast
  linear_combination
    -2 * (c.2.2 : ℝ) * (shanksRoot1 a - (a : ℝ) - 1) * hp1

/-- General `ℚ`-linear independence of `{1, θ, θ²}` for any monic cubic `θ³ + A θ² + B θ + C = 0`
over `ℚ` that has no rational root. -/
theorem monic_cubic_rat_linear_independent {A B C : ℚ} {θ : ℝ}
    (hθ : θ ^ 3 + (A : ℝ) * θ ^ 2 + (B : ℝ) * θ + (C : ℝ) = 0)
    (hnorat : ∀ r : ℚ, r ^ 3 + A * r ^ 2 + B * r + C ≠ 0)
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
      rw [hθ_eq] at hθ
      exact hnorat (-c₀ / c₁) (by exact_mod_cast hθ)
  · exfalso
    let u : ℚ := c₁ / c₂
    let v : ℚ := c₀ / c₂
    have hc₂_ne : (c₂ : ℝ) ≠ 0 := by exact_mod_cast hc₂
    have hmonic : θ ^ 2 + (u : ℝ) * θ + (v : ℝ) = 0 := by
      dsimp [u, v]; push_cast
      field_simp [hc₂_ne]
      linarith
    let D₁ : ℚ := B - v - u * (A - u)
    let D₀ : ℚ := C - v * (A - u)
    have hlin : (D₁ : ℝ) * θ + (D₀ : ℝ) = 0 := by
      dsimp [D₁, D₀]; push_cast
      linear_combination hθ - (θ + ((A : ℝ) - (u : ℝ))) * hmonic
    by_cases hD₁ : D₁ = 0
    · have hD₀_r : (D₀ : ℝ) = 0 := by rw [hD₁, Rat.cast_zero, zero_mul, zero_add] at hlin; exact hlin
      have hD₀ : D₀ = 0 := by exact_mod_cast hD₀_r
      have hroot : (u - A) ^ 3 + A * (u - A) ^ 2 + B * (u - A) + C = 0 := by
        calc (u - A) ^ 3 + A * (u - A) ^ 2 + B * (u - A) + C
            = (u - A) * D₁ + D₀ := by dsimp [D₁, D₀]; ring
          _ = 0 := by rw [hD₁, hD₀]; ring
      exact hnorat (u - A) hroot
    · have hD₁_ne : (D₁ : ℝ) ≠ 0 := by exact_mod_cast hD₁
      have hθ_eq : θ = ((-D₀ / D₁ : ℚ) : ℝ) := by
        rw [Rat.cast_div, Rat.cast_neg, eq_div_iff hD₁_ne]
        linarith
      rw [hθ_eq] at hθ
      exact hnorat (-D₀ / D₁) (by exact_mod_cast hθ)

private lemma shanks_no_rat_root (a : ℤ) (r : ℚ) :
    r ^ 3 + (-a : ℚ) * r ^ 2 + (-(a + 3) : ℚ) * r + (-1 : ℚ) ≠ 0 := by
  intro heq
  have hr_eq : (r.num : ℚ) / (r.den : ℚ) = r := Rat.num_div_den r
  rw [← hr_eq] at heq
  have hden_ne : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_nz
  have hden3_ne : (r.den : ℚ) ^ 3 ≠ 0 := pow_ne_zero 3 hden_ne
  have hmul_q : (r.num : ℚ) ^ 3 - (a : ℚ) * (r.num : ℚ) ^ 2 * (r.den : ℚ) -
      ((a : ℚ) + 3) * (r.num : ℚ) * (r.den : ℚ) ^ 2 - (r.den : ℚ) ^ 3 = 0 := by
    have h := congrArg (fun z : ℚ => z * (r.den : ℚ) ^ 3) heq
    field_simp [hden_ne] at h
    linarith
  let p : ℤ := r.num
  let q : ℤ := (r.den : ℤ)
  have hmul_z : p ^ 3 - a * p ^ 2 * q - (a + 3) * p * q ^ 2 - q ^ 3 = 0 := by
    dsimp [p, q]
    exact_mod_cast hmul_q
  rcases Int.emod_two_eq_zero_or_one p with hp | hp <;>
    rcases Int.emod_two_eq_zero_or_one q with hq | hq
  · have hdvd_p : 2 ∣ r.num.natAbs := by
      obtain ⟨k, hk⟩ : ∃ k : ℤ, p = 2 * k := Int.dvd_of_emod_eq_zero hp
      refine ⟨k.natAbs, ?_⟩
      have habs := congrArg Int.natAbs hk
      simpa [p, Int.natAbs_mul] using habs
    have hdvd_q : 2 ∣ r.den := by
      obtain ⟨l, hl⟩ : ∃ l : ℤ, q = 2 * l := Int.dvd_of_emod_eq_zero hq
      refine ⟨l.natAbs, ?_⟩
      have habs := congrArg Int.natAbs hl
      simpa [q, Int.natAbs_mul] using habs
    have h21 : 2 ∣ 1 := by
      rw [← r.reduced.gcd_eq_one]
      exact Nat.dvd_gcd hdvd_p hdvd_q
    omega
  · obtain ⟨k, hk⟩ : ∃ k : ℤ, p = 2 * k := Int.dvd_of_emod_eq_zero hp
    obtain ⟨l, hl⟩ : ∃ l : ℤ, q = 2 * l + 1 := ⟨q / 2, by omega⟩
    have hmod : (p ^ 3 - a * p ^ 2 * q - (a + 3) * p * q ^ 2 - q ^ 3) % 2 = 1 := by
      rw [hk, hl]
      have : ((2 * k) ^ 3 - a * (2 * k) ^ 2 * (2 * l + 1) -
          (a + 3) * (2 * k) * (2 * l + 1) ^ 2 - (2 * l + 1) ^ 3) =
          1 + 2 * (4 * k ^ 3 - 2 * a * k ^ 2 * (2 * l + 1) -
            (a + 3) * k * (2 * l + 1) ^ 2 - 4 * l ^ 3 - 6 * l ^ 2 - 3 * l - 1) := by ring
      rw [this]; omega
    rw [hmul_z] at hmod; omega
  · obtain ⟨k, hk⟩ : ∃ k : ℤ, p = 2 * k + 1 := ⟨p / 2, by omega⟩
    obtain ⟨l, hl⟩ : ∃ l : ℤ, q = 2 * l := Int.dvd_of_emod_eq_zero hq
    have hmod : (p ^ 3 - a * p ^ 2 * q - (a + 3) * p * q ^ 2 - q ^ 3) % 2 = 1 := by
      rw [hk, hl]
      have : ((2 * k + 1) ^ 3 - a * (2 * k + 1) ^ 2 * (2 * l) -
          (a + 3) * (2 * k + 1) * (2 * l) ^ 2 - (2 * l) ^ 3) =
          1 + 2 * (4 * k ^ 3 + 6 * k ^ 2 + 3 * k - a * l * (2 * k + 1) ^ 2 -
            2 * (a + 3) * (2 * k + 1) * l ^ 2 - 4 * l ^ 3) := by ring
      rw [this]; omega
    rw [hmul_z] at hmod; omega
  · obtain ⟨k, hk⟩ : ∃ k : ℤ, p = 2 * k + 1 := ⟨p / 2, by omega⟩
    obtain ⟨l, hl⟩ : ∃ l : ℤ, q = 2 * l + 1 := ⟨q / 2, by omega⟩
    have hmod : (p ^ 3 - a * p ^ 2 * q - (a + 3) * p * q ^ 2 - q ^ 3) % 2 = 1 := by
      rw [hk, hl]
      have : ((2 * k + 1) ^ 3 - a * (2 * k + 1) ^ 2 * (2 * l + 1) -
          (a + 3) * (2 * k + 1) * (2 * l + 1) ^ 2 - (2 * l + 1) ^ 3) =
          1 + 2 * (4 * k ^ 3 + 6 * k ^ 2 + 3 * k -
            a * (2 * k ^ 2 + 2 * k) * (2 * l + 1) - a * l -
            (a + 3) * k * (2 * l + 1) ^ 2 - (a + 3) * (2 * l ^ 2 + 2 * l) -
            4 * l ^ 3 - 6 * l ^ 2 - 3 * l - a - 2) := by ring
      rw [this]; omega
    rw [hmul_z] at hmod; omega

/-- **`ℚ`-Linear Independence of `{1, θ_a, θ_a²}`** across every Shanks simplest cubic field
(`a ≥ -1`). -/
theorem shanks_rat_linear_independent {a : ℤ} (ha : -1 ≤ a)
    (c₀ c₁ c₂ : ℚ)
    (hrel : (c₀ : ℝ) + (c₁ : ℝ) * shanksRoot1 a + (c₂ : ℝ) * (shanksRoot1 a) ^ 2 = 0) :
    c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 := by
  have hp1 := (shanksRoot1_gt_one_and_poly ha).2
  unfold shanksCubicPoly at hp1
  refine monic_cubic_rat_linear_independent (A := (-a : ℚ)) (B := (-(a + 3) : ℚ)) (C := (-1 : ℚ))
    ?_ (shanks_no_rat_root a) c₀ c₁ c₂ hrel
  push_cast; linarith

theorem evalShanks_injective {a : ℤ} (ha : -1 ≤ a) {c d : ℤ × ℤ × ℤ}
    (h : evalShanks (shanksRoot1 a) c = evalShanks (shanksRoot1 a) d) : c = d := by
  rcases c with ⟨c₀, c₁, c₂⟩
  rcases d with ⟨d₀, d₁, d₂⟩
  have hrel : (((c₀ - d₀ : ℤ) : ℚ) : ℝ) +
      (((c₁ - d₁ : ℤ) : ℚ) : ℝ) * shanksRoot1 a +
      (((c₂ - d₂ : ℤ) : ℚ) : ℝ) * (shanksRoot1 a) ^ 2 = 0 := by
    unfold evalShanks at h
    dsimp only at h
    push_cast; linarith
  obtain ⟨h0, h1, h2⟩ := shanks_rat_linear_independent ha
    ((c₀ - d₀ : ℤ) : ℚ) ((c₁ - d₁ : ℤ) : ℚ) ((c₂ - d₂ : ℤ) : ℚ) hrel
  have hz0 : c₀ = d₀ := sub_eq_zero.mp (by exact_mod_cast h0)
  have hz1 : c₁ = d₁ := sub_eq_zero.mp (by exact_mod_cast h1)
  have hz2 : c₂ = d₂ := sub_eq_zero.mp (by exact_mod_cast h2)
  rw [hz0, hz1, hz2]

private lemma log_inj_on_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hlog : Real.log x = Real.log y) : x = y := by
  rcases lt_trichotomy x y with hlt | heq | hgt
  · exfalso; exact ne_of_lt (Real.log_lt_log hx hlt) hlog
  · exact heq
  · exfalso; exact ne_of_gt (Real.log_lt_log hy hgt) hlog

/-- Multiplicative independence of `θ₁ + 1` and `θ₁` across every Shanks cubic field (`a ≥ -1`),
proved via conjugate-magnitude reversal at `θ₂ ∈ (-1/2, 0)`. -/
theorem shanks_pow_add_one_ne_pow {a : ℤ} (ha : -1 ≤ a) {p q : ℕ} (hp : 1 ≤ p) :
    (shanksRoot1 a + 1) ^ p ≠ (shanksRoot1 a) ^ q := by
  intro heq
  obtain ⟨h1, hp1⟩ := shanksRoot1_gt_one_and_poly ha
  obtain ⟨hp2, _, _⟩ := shanksRoots_poly_and_prod ha
  have hlt_pq : p < q := by
    by_contra hge
    have hqp : q ≤ p := not_lt.mp hge
    have hpow_le : (shanksRoot1 a) ^ q ≤ (shanksRoot1 a) ^ p :=
      pow_le_pow_right₀ (le_of_lt h1) hqp
    have hpow_lt : (shanksRoot1 a) ^ p < (shanksRoot1 a + 1) ^ p :=
      pow_lt_pow_left₀ (by linarith) (by linarith) (by omega)
    linarith
  have heval1_lhs : evalShanks (shanksRoot1 a) (shanksIntPow a (1, 1, 0) p) =
      (shanksRoot1 a + 1) ^ p := by
    rw [evalShanks_shanksIntPow hp1]
    unfold evalShanks; push_cast; ring_nf
  have heval1_rhs : evalShanks (shanksRoot1 a) (shanksIntPow a (0, 1, 0) q) =
      (shanksRoot1 a) ^ q := by
    rw [evalShanks_shanksIntPow hp1]
    unfold evalShanks; push_cast; ring_nf
  have htriple_eq : shanksIntPow a (1, 1, 0) p = shanksIntPow a (0, 1, 0) q :=
    evalShanks_injective ha (heval1_lhs.trans (heq.trans heval1_rhs.symm))
  have heval2 := congrArg (evalShanks (shanksRoot2 a)) htriple_eq
  rw [evalShanks_shanksIntPow hp2, evalShanks_shanksIntPow hp2] at heval2
  have h2_lhs : evalShanks (shanksRoot2 a) (1, 1, 0) = shanksRoot2 a + 1 := by
    unfold evalShanks; push_cast; ring
  have h2_rhs : evalShanks (shanksRoot2 a) (0, 1, 0) = shanksRoot2 a := by
    unfold evalShanks; push_cast; ring
  rw [h2_lhs, h2_rhs] at heval2
  obtain ⟨h2_lo, h2_hi, h2p1_lo, _⟩ := shanksRoot2_bounds ha
  have habs_eq : |shanksRoot2 a + 1| ^ p = |shanksRoot2 a| ^ q := by
    rw [← abs_pow, ← abs_pow, heval2]
  have habs2_pos : 0 < |shanksRoot2 a| := abs_pos.mpr (by linarith)
  have habs2_lt : |shanksRoot2 a| < 1 / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have habs2_le1 : |shanksRoot2 a| ≤ 1 := by linarith
  have habs_p1 : |shanksRoot2 a + 1| = shanksRoot2 a + 1 := abs_of_pos (by linarith)
  rw [habs_p1] at habs_eq
  have hq_le_p : |shanksRoot2 a| ^ q ≤ |shanksRoot2 a| ^ p :=
    pow_le_pow_of_le_one (le_of_lt habs2_pos) habs2_le1 (le_of_lt hlt_pq)
  have hp_lt : |shanksRoot2 a| ^ p < (shanksRoot2 a + 1) ^ p :=
    pow_lt_pow_left₀ (by linarith) (le_of_lt habs2_pos) (by omega)
  linarith

/-- Logarithmic slopes `u_log = 2(2 log(θ₁ + 1) - log θ₁)` and `v_log = 2(log θ₁ + log(θ₁ + 1))`
for positive-signature unit balancing in `ℤ[θ_a]ˣ`. -/
noncomputable def shanksLogU (a : ℤ) : ℝ :=
  2 * (2 * Real.log (shanksRoot1 a + 1) - Real.log (shanksRoot1 a))

noncomputable def shanksLogV (a : ℤ) : ℝ :=
  2 * (Real.log (shanksRoot1 a) + Real.log (shanksRoot1 a + 1))

theorem shanksLogUV_pos_and_indep {a : ℤ} (ha : -1 ≤ a) :
    0 < shanksLogU a ∧ 0 < shanksLogV a ∧
      (∀ P Q : ℕ, 1 ≤ P → (P : ℝ) * shanksLogU a ≠ (Q : ℝ) * shanksLogV a) := by
  have h1 : 1 < shanksRoot1 a := (shanksRoot1_gt_one_and_poly ha).1
  have hlog1 : 0 < Real.log (shanksRoot1 a) := Real.log_pos h1
  have hlog2 : Real.log (shanksRoot1 a) < Real.log (shanksRoot1 a + 1) :=
    Real.log_lt_log (by linarith) (by linarith)
  refine ⟨by unfold shanksLogU; linarith, by unfold shanksLogV; linarith, ?_⟩
  intro P Q hP heq
  unfold shanksLogU shanksLogV at heq
  have hlin : ((2 * P : ℕ) : ℝ) * Real.log (shanksRoot1 a + 1) =
      ((P + Q : ℕ) : ℝ) * Real.log (shanksRoot1 a) +
        (Q : ℝ) * Real.log (shanksRoot1 a + 1) := by
    push_cast; linarith
  have hPQ_pos : 0 < ((P + Q : ℕ) : ℝ) * Real.log (shanksRoot1 a) :=
    mul_pos (by exact_mod_cast (by omega : 0 < P + Q)) hlog1
  have hgt : (Q : ℝ) * Real.log (shanksRoot1 a + 1) <
      ((2 * P : ℕ) : ℝ) * Real.log (shanksRoot1 a + 1) := by linarith
  have hQ_lt : Q < 2 * P := by
    have hlt_r : (Q : ℝ) < ((2 * P : ℕ) : ℝ) :=
      lt_of_mul_lt_mul_right hgt (le_of_lt (hlog1.trans hlog2))
    exact_mod_cast hlt_r
  let p : ℕ := 2 * P - Q
  let q : ℕ := P + Q
  have hp1 : 1 ≤ p := by omega
  have hlog_eq : Real.log ((shanksRoot1 a + 1) ^ p) = Real.log ((shanksRoot1 a) ^ q) := by
    rw [Real.log_pow, Real.log_pow]
    dsimp [p, q]
    rw [Nat.cast_sub (le_of_lt hQ_lt)]
    linarith
  have hpow_eq : (shanksRoot1 a + 1) ^ p = (shanksRoot1 a) ^ q :=
    log_inj_on_pos (pow_pos (by linarith) p) (pow_pos (by linarith) q) hlog_eq
  exact shanks_pow_add_one_ne_pow ha hp1 hpow_eq

/-- Positive-signature rank-2 unit `ε(P, Q) = (θ²)^P · ((-σ²(θ))²)^Q` in `ℤ[θ_a]ˣ`. -/
def shanksPosUnit (a : ℤ) (P Q : ℕ) : ℤ × ℤ × ℤ :=
  let η_sq : ℤ × ℤ × ℤ := shanksIntMul a (0, 1, 0) (0, 1, 0)
  let ζ_sq : ℤ × ℤ × ℤ := shanksIntMul a (a + 2, a, -1) (a + 2, a, -1)
  shanksIntMul a (shanksIntPow a η_sq P) (shanksIntPow a ζ_sq Q)

theorem shanksPosUnit_conjugates {a : ℤ} (ha : -1 ≤ a) (P Q : ℕ) :
    let ε := shanksPosUnit a P Q
    let θ₁ := shanksRoot1 a
    let θ₂ := shanksRoot2 a
    let θ₃ := shanksRoot3 a
    evalShanks θ₁ ε = (θ₁ ^ 2) ^ P * (θ₃ ^ 2) ^ Q ∧
      evalShanks θ₂ ε = (θ₂ ^ 2) ^ P * (θ₁ ^ 2) ^ Q ∧
      evalShanks θ₃ ε = (θ₃ ^ 2) ^ P * (θ₂ ^ 2) ^ Q ∧
      0 < evalShanks θ₁ ε ∧ 0 < evalShanks θ₂ ε ∧ 0 < evalShanks θ₃ ε ∧
      evalShanks θ₁ ε * evalShanks θ₂ ε * evalShanks θ₃ ε = 1 := by
  obtain ⟨h1, hp1⟩ := shanksRoot1_gt_one_and_poly ha
  obtain ⟨hp2, hp3, hprod⟩ := shanksRoots_poly_and_prod ha
  have hr2 := shanksRoot2_eq_neg_inv ha
  have hr3 := shanksRoot3_eq_neg_div ha
  have hθ0 : shanksRoot1 a ≠ 0 := by linarith
  have hθ1 : shanksRoot1 a + 1 ≠ 0 := by linarith
  have hζ1 : evalShanks (shanksRoot1 a) (a + 2, a, -1) = shanksRoot3 a := by
    unfold evalShanks shanksRoot3; push_cast; ring
  have hζ2 : evalShanks (shanksRoot2 a) (a + 2, a, -1) = shanksRoot1 a := by
    have hmul1 : (shanksRoot2 a) * (evalShanks (shanksRoot2 a) (a + 2, a, -1)) =
        -(shanksRoot2 a + 1) := by
      unfold evalShanks; unfold shanksCubicPoly at hp2; push_cast
      linear_combination -hp2
    have hmul2 : (shanksRoot2 a) * (shanksRoot1 a) = -(shanksRoot2 a + 1) := by
      rw [hr2]; field_simp [hθ1]; ring
    have h2ne : shanksRoot2 a ≠ 0 := ne_of_lt (shanksRoot2_bounds ha).2.1
    exact mul_left_cancel₀ h2ne (hmul1.trans hmul2.symm)
  have hζ3 : evalShanks (shanksRoot3 a) (a + 2, a, -1) = shanksRoot2 a := by
    have hmul1 : (shanksRoot3 a) * (evalShanks (shanksRoot3 a) (a + 2, a, -1)) =
        -(shanksRoot3 a + 1) := by
      unfold evalShanks; unfold shanksCubicPoly at hp3; push_cast
      linear_combination -hp3
    have hmul2 : (shanksRoot3 a) * (shanksRoot2 a) = -(shanksRoot3 a + 1) := by
      rw [hr2, hr3]; field_simp [hθ0, hθ1]; ring
    have h3ne : shanksRoot3 a ≠ 0 := by
      rw [hr3]; exact div_ne_zero (by linarith) hθ0
    exact mul_left_cancel₀ h3ne (hmul1.trans hmul2.symm)
  have hη : ∀ x : ℝ, evalShanks x (0, 1, 0) = x := by
    intro x; unfold evalShanks; push_cast; ring
  have he1 : evalShanks (shanksRoot1 a) (shanksPosUnit a P Q) =
      ((shanksRoot1 a) ^ 2) ^ P * ((shanksRoot3 a) ^ 2) ^ Q := by
    unfold shanksPosUnit
    rw [evalShanks_shanksIntMul hp1, evalShanks_shanksIntPow hp1, evalShanks_shanksIntPow hp1,
      evalShanks_shanksIntMul hp1, evalShanks_shanksIntMul hp1, hη, hζ1]
    ring
  have he2 : evalShanks (shanksRoot2 a) (shanksPosUnit a P Q) =
      ((shanksRoot2 a) ^ 2) ^ P * ((shanksRoot1 a) ^ 2) ^ Q := by
    unfold shanksPosUnit
    rw [evalShanks_shanksIntMul hp2, evalShanks_shanksIntPow hp2, evalShanks_shanksIntPow hp2,
      evalShanks_shanksIntMul hp2, evalShanks_shanksIntMul hp2, hη, hζ2]
    ring
  have he3 : evalShanks (shanksRoot3 a) (shanksPosUnit a P Q) =
      ((shanksRoot3 a) ^ 2) ^ P * ((shanksRoot2 a) ^ 2) ^ Q := by
    unfold shanksPosUnit
    rw [evalShanks_shanksIntMul hp3, evalShanks_shanksIntPow hp3, evalShanks_shanksIntPow hp3,
      evalShanks_shanksIntMul hp3, evalShanks_shanksIntMul hp3, hη, hζ3]
    ring
  have h2ne : shanksRoot2 a ≠ 0 := ne_of_lt (shanksRoot2_bounds ha).2.1
  have h3ne : shanksRoot3 a ≠ 0 := by rw [hr3]; exact div_ne_zero (by linarith) hθ0
  have hpos1 : 0 < ((shanksRoot1 a) ^ 2) ^ P * ((shanksRoot3 a) ^ 2) ^ Q :=
    mul_pos (pow_pos (sq_pos_of_ne_zero hθ0) P) (pow_pos (sq_pos_of_ne_zero h3ne) Q)
  have hpos2 : 0 < ((shanksRoot2 a) ^ 2) ^ P * ((shanksRoot1 a) ^ 2) ^ Q :=
    mul_pos (pow_pos (sq_pos_of_ne_zero h2ne) P) (pow_pos (sq_pos_of_ne_zero hθ0) Q)
  have hpos3 : 0 < ((shanksRoot3 a) ^ 2) ^ P * ((shanksRoot2 a) ^ 2) ^ Q :=
    mul_pos (pow_pos (sq_pos_of_ne_zero h3ne) P) (pow_pos (sq_pos_of_ne_zero h2ne) Q)
  dsimp only
  refine ⟨he1, he2, he3, he1.symm ▸ hpos1, he2.symm ▸ hpos2, he3.symm ▸ hpos3, ?_⟩
  rw [he1, he2, he3]
  calc ((shanksRoot1 a) ^ 2) ^ P * ((shanksRoot3 a) ^ 2) ^ Q *
        (((shanksRoot2 a) ^ 2) ^ P * ((shanksRoot1 a) ^ 2) ^ Q) *
        (((shanksRoot3 a) ^ 2) ^ P * ((shanksRoot2 a) ^ 2) ^ Q)
      = ((shanksRoot1 a * shanksRoot2 a * shanksRoot3 a) ^ 2) ^ (P + Q) := by
          rw [pow_add]
          ring
    _ = 1 := by rw [hprod]; norm_num

private lemma bernoulli_pow_ge (δ : ℝ) (hδ : 0 ≤ δ) (n : ℕ) :
    1 + (n : ℝ) * δ ≤ (1 + δ) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have h1 : (1 + (k : ℝ) * δ) * (1 + δ) ≤ (1 + δ) ^ k * (1 + δ) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have h2 : 0 ≤ (k : ℝ) * δ ^ 2 := mul_nonneg (Nat.cast_nonneg k) (sq_nonneg δ)
    linarith

theorem shanksPosUnit_log_and_bounds {a : ℤ} (ha : -1 ≤ a) (P Q : ℕ) :
    let ε := shanksPosUnit a P Q
    let θ₁ := shanksRoot1 a
    (((θ₁ ^ 2) ^ P) ≤ evalShanks θ₁ ε) ∧
      Real.log (evalShanks θ₁ ε) =
        2 * (P : ℝ) * Real.log θ₁ +
          2 * (Q : ℝ) * (Real.log (θ₁ + 1) - Real.log θ₁) ∧
      Real.log (evalShanks (shanksRoot2 a) ε / evalShanks (shanksRoot3 a) ε) =
        (Q : ℝ) * shanksLogV a - (P : ℝ) * shanksLogU a := by
  have h1 : 1 < shanksRoot1 a := (shanksRoot1_gt_one_and_poly ha).1
  obtain ⟨he1, he2, he3, hpos1, hpos2, hpos3, _⟩ := shanksPosUnit_conjugates ha P Q
  have hr2 := shanksRoot2_eq_neg_inv ha
  have hr3 := shanksRoot3_eq_neg_div ha
  have hθ0 : 0 < shanksRoot1 a := by linarith
  have hθ1 : 0 < shanksRoot1 a + 1 := by linarith
  have hsq2 : (shanksRoot2 a) ^ 2 = (1 / (shanksRoot1 a + 1)) ^ 2 := by rw [hr2]; ring
  have hsq3 : (shanksRoot3 a) ^ 2 = ((shanksRoot1 a + 1) / shanksRoot1 a) ^ 2 := by rw [hr3]; ring
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [he1]
    have h3_ge1 : 1 ≤ (shanksRoot3 a) ^ 2 := by
      rw [hsq3]
      have hdiv : 1 ≤ (shanksRoot1 a + 1) / shanksRoot1 a :=
        ( one_le_div hθ0 ).mpr (by linarith)
      nlinarith
    exact le_mul_of_one_le_right (pow_nonneg (sq_nonneg _) P) (one_le_pow₀ h3_ge1)
  · rw [he1, hsq3, Real.log_mul (ne_of_gt (pow_pos (sq_pos_of_pos hθ0) P))
      (ne_of_gt (pow_pos (sq_pos_of_pos (div_pos hθ1 hθ0)) Q)),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow,
      Real.log_div (ne_of_gt hθ1) (ne_of_gt hθ0)]
    push_cast; ring
  · rw [Real.log_div (ne_of_gt hpos2) (ne_of_gt hpos3), he2, he3, hsq2, hsq3,
      Real.log_mul (ne_of_gt (pow_pos (sq_pos_of_pos (div_pos zero_lt_one hθ1)) P))
        (ne_of_gt (pow_pos (sq_pos_of_pos hθ0) Q)),
      Real.log_mul (ne_of_gt (pow_pos (sq_pos_of_pos (div_pos hθ1 hθ0)) P))
        (ne_of_gt (pow_pos (sq_pos_of_pos (div_pos zero_lt_one hθ1)) Q)),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow,
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow,
      Real.log_div one_ne_zero (ne_of_gt hθ1),
      Real.log_div (ne_of_gt hθ1) (ne_of_gt hθ0), Real.log_one]
    unfold shanksLogU shanksLogV
    push_cast; ring

theorem shanksPosUnit_balanced_decay {a : ℤ} (ha : -1 ≤ a) {P Q H : ℕ}
    (hH : 1 ≤ H) (hvH : shanksLogV a / (H : ℝ) ≤ 1 / 4)
    (hdiff : |(Q : ℝ) * shanksLogV a - (P : ℝ) * shanksLogU a| < shanksLogV a / (H : ℝ)) :
    let ε := shanksPosUnit a P Q
    let ε₁ := evalShanks (shanksRoot1 a) ε
    let ε₂ := evalShanks (shanksRoot2 a) ε
    let ε₃ := evalShanks (shanksRoot3 a) ε
    ε₃ ≤ 2 / Real.sqrt ε₁ ∧
      ε₂ ≤ 3 / Real.sqrt ε₁ ∧
      |ε₂ - ε₃| ≤ (4 * shanksLogV a) / (Real.sqrt ε₁ * (H : ℝ)) := by
  obtain ⟨_, _, _, hpos1, hpos2, hpos3, hprod⟩ := shanksPosUnit_conjugates ha P Q
  obtain ⟨_, _, hlog_ratio⟩ := shanksPosUnit_log_and_bounds ha P Q
  set ε₁ := evalShanks (shanksRoot1 a) (shanksPosUnit a P Q)
  set ε₂ := evalShanks (shanksRoot2 a) (shanksPosUnit a P Q)
  set ε₃ := evalShanks (shanksRoot3 a) (shanksPosUnit a P Q)
  let δ : ℝ := shanksLogV a / (H : ℝ)
  have hlog_le : |Real.log (ε₂ / ε₃)| ≤ δ := by
    rw [hlog_ratio]; exact le_of_lt hdiff
  have hrat_sub : |ε₂ / ε₃ - 1| ≤ 2 * δ :=
    abs_sub_one_le_two_mul_of_abs_log_le (div_pos hpos2 hpos3) (by dsimp [δ]; linarith) hlog_le
  have hrat_bounds : -2 * δ ≤ ε₂ / ε₃ - 1 ∧ ε₂ / ε₃ - 1 ≤ 2 * δ := by
    have h := abs_le.mp hrat_sub; exact ⟨by linarith, h.2⟩
  have hrat_lo : 1 / 2 ≤ ε₂ / ε₃ := by dsimp [δ] at hrat_bounds; linarith
  have hrat_hi : ε₂ / ε₃ ≤ 3 / 2 := by dsimp [δ] at hrat_bounds; linarith
  have hε₂_lo : (1 / 2) * ε₃ ≤ ε₂ := by
    have := mul_le_mul_of_nonneg_right hrat_lo (le_of_lt hpos3)
    rwa [div_mul_cancel₀ _ (ne_of_gt hpos3)] at this
  have hε₂_hi : ε₂ ≤ (3 / 2) * ε₃ := by
    have := mul_le_mul_of_nonneg_right hrat_hi (le_of_lt hpos3)
    rwa [div_mul_cancel₀ _ (ne_of_gt hpos3)] at this
  have hsqrt_pos : 0 < Real.sqrt ε₁ := Real.sqrt_pos.mpr hpos1
  have hε₃_bound : ε₃ ≤ 2 / Real.sqrt ε₁ := by
    have hprod_lo : (1 / 2) * ε₁ * ε₃ ^ 2 ≤ 1 := by
      have hmul : ε₁ * ((1 / 2) * ε₃) * ε₃ ≤ ε₁ * ε₂ * ε₃ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hε₂_lo (le_of_lt hpos1)) (le_of_lt hpos3)
      nlinarith
    have hsq_le : ε₃ ^ 2 ≤ (2 / Real.sqrt ε₁) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (le_of_lt hpos1)]
      rw [le_div_iff₀ hpos1]
      nlinarith
    exact (abs_le_of_sq_le_sq' hsq_le (le_of_lt (div_pos two_pos hsqrt_pos))).2
  have hε₂_bound : ε₂ ≤ 3 / Real.sqrt ε₁ := by
    calc ε₂ ≤ (3 / 2) * ε₃ := hε₂_hi
      _ ≤ (3 / 2) * (2 / Real.sqrt ε₁) := mul_le_mul_of_nonneg_left hε₃_bound (by norm_num)
      _ = 3 / Real.sqrt ε₁ := by ring
  have hdiff_bound : |ε₂ - ε₃| ≤ (4 * shanksLogV a) / (Real.sqrt ε₁ * (H : ℝ)) := by
    have hid : |ε₂ - ε₃| = ε₃ * |ε₂ / ε₃ - 1| := by
      calc |ε₂ - ε₃| = |(ε₂ / ε₃ - 1) * ε₃| := by
            congr 1; field_simp [ne_of_gt hpos3]
        _ = |ε₂ / ε₃ - 1| * |ε₃| := abs_mul _ _
        _ = ε₃ * |ε₂ / ε₃ - 1| := by rw [abs_of_pos hpos3, mul_comm]
    rw [hid]
    have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
    calc ε₃ * |ε₂ / ε₃ - 1|
        ≤ (2 / Real.sqrt ε₁) * (2 * δ) :=
          mul_le_mul hε₃_bound hrat_sub (abs_nonneg _) (div_pos two_pos hsqrt_pos).le
      _ = (4 * shanksLogV a) / (Real.sqrt ε₁ * (H : ℝ)) := by
          dsimp [δ]; field_simp [ne_of_gt hsqrt_pos, ne_of_gt hH_pos]; ring
  exact ⟨hε₃_bound, hε₂_bound, hdiff_bound⟩

/-- Explicit Galois-difference multiplier `σ²(A) - σ(A)` in `ℤ[θ_a]`, annihilating the leading
`ε₁^{-1/2}` conjugate term in `Tr(D ν ε) α - Tr(ν ε A)`. -/
def shanksGaloisDiff (a : ℤ) (A : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  shanksIntSub (shanksSigma a (shanksSigma a A)) (shanksSigma a A)

theorem shanksGaloisDiff_conjugates {a : ℤ} (ha : -1 ≤ a) (A : ℤ × ℤ × ℤ) :
    let ν₀ := shanksGaloisDiff a A
    let A₁ := evalShanks (shanksRoot1 a) A
    let A₂ := evalShanks (shanksRoot2 a) A
    let A₃ := evalShanks (shanksRoot3 a) A
    evalShanks (shanksRoot1 a) ν₀ = A₃ - A₂ ∧
      evalShanks (shanksRoot2 a) ν₀ = A₁ - A₃ ∧
      evalShanks (shanksRoot3 a) ν₀ = A₂ - A₁ := by
  obtain ⟨h12, h23, h31⟩ := evalShanks_shanksSigma_perm ha A
  obtain ⟨hs12, hs23, hs31⟩ := evalShanks_shanksSigma_perm ha (shanksSigma a A)
  dsimp only
  unfold shanksGaloisDiff
  rw [evalShanks_shanksIntSub, evalShanks_shanksIntSub, evalShanks_shanksIntSub,
    hs12, hs23, hs31, h12, h23, h31]
  exact ⟨rfl, rfl, rfl⟩

theorem shanks_galoisDiff_ne_zero_of_nonrat {a : ℤ} (ha : -1 ≤ a) (A : ℤ × ℤ × ℤ)
    (hnonrat : A.2.1 ≠ 0 ∨ A.2.2 ≠ 0) :
    evalShanks (shanksRoot3 a) A - evalShanks (shanksRoot2 a) A ≠ 0 := by
  intro heq
  rcases A with ⟨a₀, a₁, a₂⟩
  dsimp only at hnonrat
  have hfac : evalShanks (shanksRoot3 a) (a₀, a₁, a₂) -
      evalShanks (shanksRoot2 a) (a₀, a₁, a₂) =
      (shanksRoot3 a - shanksRoot2 a) *
        ((a₁ : ℝ) + (a₂ : ℝ) * (shanksRoot3 a + shanksRoot2 a)) := by
    unfold evalShanks; dsimp only; ring
  have h3_lt_neg1 : shanksRoot3 a < -1 := by
    have h1 : 1 < shanksRoot1 a := (shanksRoot1_gt_one_and_poly ha).1
    rw [shanksRoot3_eq_neg_div ha]
    rw [div_lt_iff₀ (by linarith)]
    linarith
  have h2_gt : -1 / 2 < shanksRoot2 a := (shanksRoot2_bounds ha).1
  have hdiff_ne : shanksRoot3 a - shanksRoot2 a ≠ 0 := by linarith
  rw [hfac] at heq
  have hlin0 : (a₁ : ℝ) + (a₂ : ℝ) * (shanksRoot3 a + shanksRoot2 a) = 0 :=
    (mul_eq_zero.mp heq).resolve_left hdiff_ne
  have hsum23 : shanksRoot3 a + shanksRoot2 a = (a : ℝ) - shanksRoot1 a := by
    unfold shanksRoot2 shanksRoot3; ring
  rw [hsum23] at hlin0
  have hrel : (((a₁ + a * a₂ : ℤ) : ℚ) : ℝ) +
      (((-a₂ : ℤ) : ℚ) : ℝ) * shanksRoot1 a +
      ((0 : ℚ) : ℝ) * (shanksRoot1 a) ^ 2 = 0 := by
    push_cast; linarith
  obtain ⟨h0, h1, _⟩ := shanks_rat_linear_independent ha
    ((a₁ + a * a₂ : ℤ) : ℚ) ((-a₂ : ℤ) : ℚ) 0 hrel
  have ha₂ : a₂ = 0 := by
    have : -a₂ = 0 := by exact_mod_cast h1
    omega
  have ha₁ : a₁ = 0 := by
    have hsum0 : a₁ + a * a₂ = 0 := by exact_mod_cast h0
    rw [ha₂, mul_zero, add_zero] at hsum0
    exact hsum0
  rcases hnonrat with hne1 | hne2
  · exact hne1 ha₁
  · exact hne2 ha₂

theorem shanks_trace_primal_error_identities {a : ℤ} (ha : -1 ≤ a)
    {D : ℕ} (hD : 1 ≤ D) (A B ε ν : ℤ × ℤ × ℤ)
    (hν_cancel : evalShanks (shanksRoot2 a) ν *
        (evalShanks (shanksRoot1 a) A - evalShanks (shanksRoot2 a) A) +
      evalShanks (shanksRoot3 a) ν *
        (evalShanks (shanksRoot1 a) A - evalShanks (shanksRoot3 a) A) = 0) :
    let q_Z : ℤ := (D : ℤ) * shanksTrace a (shanksIntMul a ν ε)
    let p₁ : ℤ := shanksTrace a (shanksIntMul a (shanksIntMul a ν ε) A)
    let p₂ : ℤ := shanksTrace a (shanksIntMul a (shanksIntMul a ν ε) B)
    let θ₁ := shanksRoot1 a
    let θ₂ := shanksRoot2 a
    let θ₃ := shanksRoot3 a
    (q_Z : ℝ) = (D : ℝ) *
        (evalShanks θ₁ ν * evalShanks θ₁ ε + evalShanks θ₂ ν * evalShanks θ₂ ε +
          evalShanks θ₃ ν * evalShanks θ₃ ε) ∧
      (q_Z : ℝ) * (evalShanks θ₁ A / (D : ℝ)) - (p₁ : ℝ) =
        evalShanks θ₂ ν * (evalShanks θ₁ A - evalShanks θ₂ A) *
          (evalShanks θ₂ ε - evalShanks θ₃ ε) ∧
      (q_Z : ℝ) * (evalShanks θ₁ B / (D : ℝ)) - (p₂ : ℝ) =
        evalShanks θ₂ ν * (evalShanks θ₁ B - evalShanks θ₂ B) * evalShanks θ₂ ε +
          evalShanks θ₃ ν * (evalShanks θ₁ B - evalShanks θ₃ B) * evalShanks θ₃ ε := by
  have hp1 := (shanksRoot1_gt_one_and_poly ha).2
  obtain ⟨hp2, hp3, _⟩ := shanksRoots_poly_and_prod ha
  have hD_ne : (D : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne'
  dsimp only
  have hq : (((D : ℤ) * shanksTrace a (shanksIntMul a ν ε) : ℤ) : ℝ) =
      (D : ℝ) * (evalShanks (shanksRoot1 a) ν * evalShanks (shanksRoot1 a) ε +
        evalShanks (shanksRoot2 a) ν * evalShanks (shanksRoot2 a) ε +
        evalShanks (shanksRoot3 a) ν * evalShanks (shanksRoot3 a) ε) := by
    rw [Int.cast_mul, Int.cast_natCast, shanksTrace_eq_sum_conjugates ha,
      evalShanks_shanksIntMul hp1, evalShanks_shanksIntMul hp2, evalShanks_shanksIntMul hp3]
  refine ⟨hq, ?_, ?_⟩
  · rw [hq, shanksTrace_eq_sum_conjugates ha,
      evalShanks_shanksIntMul hp1, evalShanks_shanksIntMul hp2, evalShanks_shanksIntMul hp3,
      evalShanks_shanksIntMul hp1, evalShanks_shanksIntMul hp2, evalShanks_shanksIntMul hp3]
    field_simp [hD_ne]
    linear_combination (evalShanks (shanksRoot3 a) ε) * hν_cancel
  · rw [hq, shanksTrace_eq_sum_conjugates ha,
      evalShanks_shanksIntMul hp1, evalShanks_shanksIntMul hp2, evalShanks_shanksIntMul hp3,
      evalShanks_shanksIntMul hp1, evalShanks_shanksIntMul hp2, evalShanks_shanksIntMul hp3]
    field_simp [hD_ne]
    ring

private lemma peck_product_cancel_bound {D_r ν₁ ε₁ H_r K_tot q_r d_α d_β C_α C_β : ℝ}
    (hD : 0 < D_r) (hν₁ : 0 < ν₁) (hε₁ : 0 < ε₁) (hH : 0 < H_r)
    (hq_le : q_r ≤ 2 * D_r * ν₁ * ε₁)
    (hlog_pos : 0 < Real.log q_r) (hlog_le : Real.log q_r ≤ K_tot * H_r)
    (hdα0 : 0 ≤ d_α) (hCα0 : 0 ≤ C_α) (hdα : d_α ≤ C_α / (Real.sqrt ε₁ * H_r))
    (hdβ0 : 0 ≤ d_β) (hCβ0 : 0 ≤ C_β) (hdβ : d_β ≤ C_β / Real.sqrt ε₁) :
    q_r * d_α * d_β ≤ (2 * D_r * ν₁ * C_α * C_β * K_tot + 1) / Real.log q_r := by
  have hsqrt_pos : 0 < Real.sqrt ε₁ := Real.sqrt_pos.mpr hε₁
  have hprod1 : q_r * d_α ≤ (2 * D_r * ν₁ * ε₁) * (C_α / (Real.sqrt ε₁ * H_r)) :=
    mul_le_mul hq_le hdα hdα0 (by positivity)
  have hprod2 : q_r * d_α * d_β ≤
      ((2 * D_r * ν₁ * ε₁) * (C_α / (Real.sqrt ε₁ * H_r))) * (C_β / Real.sqrt ε₁) :=
    mul_le_mul hprod1 hdβ hdβ0 (by positivity)
  have hcancel : ((2 * D_r * ν₁ * ε₁) * (C_α / (Real.sqrt ε₁ * H_r))) * (C_β / Real.sqrt ε₁) =
      (2 * D_r * ν₁ * C_α * C_β) / H_r := by
    field_simp [ne_of_gt hsqrt_pos, ne_of_gt hH]
    rw [Real.sq_sqrt (le_of_lt hε₁)]
    ring
  rw [hcancel] at hprod2
  have hH_inv : 1 / H_r ≤ K_tot / Real.log q_r := by
    rw [div_le_div_iff₀ hH hlog_pos]
    linarith
  have hC0 : 0 ≤ 2 * D_r * ν₁ * C_α * C_β := by positivity
  calc q_r * d_α * d_β
      ≤ (2 * D_r * ν₁ * C_α * C_β) / H_r := hprod2
    _ = (2 * D_r * ν₁ * C_α * C_β) * (1 / H_r) := div_eq_mul_one_div _ _
    _ ≤ (2 * D_r * ν₁ * C_α * C_β) * (K_tot / Real.log q_r) :=
        mul_le_mul_of_nonneg_left hH_inv hC0
    _ = (2 * D_r * ν₁ * C_α * C_β * K_tot) / Real.log q_r := by ring
    _ ≤ (2 * D_r * ν₁ * C_α * C_β * K_tot + 1) / Real.log q_r :=
        div_le_div_of_nonneg_right (by linarith) (le_of_lt hlog_pos)

private lemma shanks_log_q_upper_bound {u v P_r Q_r H_r L1 Ldiff C_lead ε₁ q_r : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hH1 : 1 ≤ H_r) (hPH : P_r ≤ H_r)
    (hQv : Q_r * v ≤ P_r * u + v) (hL1 : 0 < L1) (hLd : 0 < Ldiff)
    (hC_pos : 0 < C_lead) (hε_pos : 0 < ε₁) (hq_pos : 0 < q_r)
    (hq_hi : q_r ≤ C_lead * ε₁)
    (hlog_ε : Real.log ε₁ = 2 * P_r * L1 + 2 * Q_r * Ldiff) :
    Real.log q_r ≤
      (max 0 (Real.log C_lead) + (2 * L1 + 2 * ((u + v) / v) * Ldiff) + 1) * H_r := by
  have hPH_u : P_r * u + v ≤ (u + v) * H_r := by nlinarith
  have hQ_le : Q_r ≤ ((u + v) / v) * H_r := by
    rw [← mul_le_mul_iff_left₀ hv]
    have heq : ((u + v) / v * H_r) * v = (u + v) * H_r := by
      field_simp [ne_of_gt hv]
    rw [heq]
    exact hQv.trans hPH_u
  have hlog_ε_le : Real.log ε₁ ≤ (2 * L1 + 2 * ((u + v) / v) * Ldiff) * H_r := by
    rw [hlog_ε]
    have h1 : 2 * P_r * L1 ≤ 2 * H_r * L1 := by nlinarith
    have h2 : 2 * Q_r * Ldiff ≤ 2 * (((u + v) / v) * H_r) * Ldiff := by nlinarith
    linarith
  have hlog_q : Real.log q_r ≤ Real.log C_lead + Real.log ε₁ := by
    calc Real.log q_r ≤ Real.log (C_lead * ε₁) := Real.log_le_log hq_pos hq_hi
      _ = Real.log C_lead + Real.log ε₁ := Real.log_mul (ne_of_gt hC_pos) (ne_of_gt hε_pos)
  have hmax1 : Real.log C_lead ≤ max 0 (Real.log C_lead) := le_max_right _ _
  have hmax0 : 0 ≤ max (0 : ℝ) (Real.log C_lead) := le_max_left _ _
  have hmax_H : max (0 : ℝ) (Real.log C_lead) ≤ max 0 (Real.log C_lead) * H_r :=
    le_mul_of_one_le_right hmax0 hH1
  linarith

private lemma peck_scale_step_shanks {a : ℤ} (ha : -1 ≤ a)
    {D : ℕ} (hD : 1 ≤ D) (A B ν : ℤ × ℤ × ℤ)
    (hν₁_pos : 0 < evalShanks (shanksRoot1 a) ν)
    (hν_cancel : evalShanks (shanksRoot2 a) ν *
        (evalShanks (shanksRoot1 a) A - evalShanks (shanksRoot2 a) A) +
      evalShanks (shanksRoot3 a) ν *
        (evalShanks (shanksRoot1 a) A - evalShanks (shanksRoot3 a) A) = 0)
    (N : ℕ) :
    let θ₁ := shanksRoot1 a
    let A₁ := evalShanks θ₁ A
    let A₂ := evalShanks (shanksRoot2 a) A
    let B₁ := evalShanks θ₁ B
    let B₂ := evalShanks (shanksRoot2 a) B
    let B₃ := evalShanks (shanksRoot3 a) B
    let ν₁ := evalShanks θ₁ ν
    let ν₂ := evalShanks (shanksRoot2 a) ν
    let ν₃ := evalShanks (shanksRoot3 a) ν
    let K_log : ℝ := 2 * Real.log θ₁ +
      2 * ((shanksLogU a + shanksLogV a) / shanksLogV a) *
        (Real.log (θ₁ + 1) - Real.log θ₁)
    let K_tot : ℝ := max 0 (Real.log (2 * (D : ℝ) * ν₁)) + K_log + 1
    let C_α : ℝ := |ν₂ * (A₁ - A₂)| * (4 * shanksLogV a)
    let C_β : ℝ := (|ν₂ * (B₁ - B₂)| + |ν₃ * (B₁ - B₃)|) * 3
    let C : ℝ := 2 * (D : ℝ) * ν₁ * C_α * C_β * K_tot + 1
    ∃ q : ℕ, max N 2 ≤ q ∧
      (q : ℝ) * nearestIntDist ((q : ℝ) * (A₁ / (D : ℝ))) *
        nearestIntDist ((q : ℝ) * (B₁ / (D : ℝ))) ≤ C / Real.log (q : ℝ) := by
  have h1 : 1 < shanksRoot1 a := (shanksRoot1_gt_one_and_poly ha).1
  obtain ⟨hu_pos, hv_pos, hind⟩ := shanksLogUV_pos_and_indep ha
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  set ν₁ := evalShanks (shanksRoot1 a) ν
  set ν₂ := evalShanks (shanksRoot2 a) ν
  set ν₃ := evalShanks (shanksRoot3 a) ν
  set A₁ := evalShanks (shanksRoot1 a) A
  set A₂ := evalShanks (shanksRoot2 a) A
  set B₁ := evalShanks (shanksRoot1 a) B
  set B₂ := evalShanks (shanksRoot2 a) B
  set B₃ := evalShanks (shanksRoot3 a) B
  have hδ_θ_pos : 0 < (shanksRoot1 a) ^ 2 - 1 := by
    have : 1 * 1 < shanksRoot1 a * shanksRoot1 a := mul_lt_mul'' h1 h1 zero_le_one zero_le_one
    linarith
  obtain ⟨H, P, Q, hH_min, hMP, hPH, hQ_le, hdiff⟩ :=
    exists_dirichlet_pos_linear_diff_lt_large hu_pos hv_pos hind
      (⌊(1 + (6 * (|ν₂| + |ν₃|)) / ν₁ +
        (2 * ((max N 2 : ℕ) : ℝ)) / ((D : ℝ) * ν₁)) / ((shanksRoot1 a) ^ 2 - 1)⌋₊ + 1)
      (⌊4 * shanksLogV a⌋₊ + 1)
  have hH1 : 1 ≤ H := (le_max_right _ 1).trans hH_min
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hvH : shanksLogV a / (H : ℝ) ≤ 1 / 4 := by
    have hgt : 4 * shanksLogV a < (H : ℝ) :=
      (Nat.lt_floor_add_one (4 * shanksLogV a)).trans_le
        (by exact_mod_cast ((le_max_left _ 1).trans hH_min))
    rw [div_le_iff₀ hH_pos]; linarith
  set ε₁ := evalShanks (shanksRoot1 a) (shanksPosUnit a P Q)
  set ε₂ := evalShanks (shanksRoot2 a) (shanksPosUnit a P Q)
  set ε₃ := evalShanks (shanksRoot3 a) (shanksPosUnit a P Q)
  obtain ⟨_, _, _, hε₁_pos, hε₂_pos, hε₃_pos, _⟩ := shanksPosUnit_conjugates ha P Q
  obtain ⟨hε₁_pow, hlog_ε₁, _⟩ := shanksPosUnit_log_and_bounds ha P Q
  obtain ⟨hε₃_bd, hε₂_bd, hdiff_bd⟩ := shanksPosUnit_balanced_decay ha hH1 hvH hdiff
  have hε₁_gt_E : 1 + (6 * (|ν₂| + |ν₃|)) / ν₁ +
      (2 * ((max N 2 : ℕ) : ℝ)) / ((D : ℝ) * ν₁) < ε₁ := by
    let M₀ : ℕ := ⌊(1 + (6 * (|ν₂| + |ν₃|)) / ν₁ +
      (2 * ((max N 2 : ℕ) : ℝ)) / ((D : ℝ) * ν₁)) / ((shanksRoot1 a) ^ 2 - 1)⌋₊ + 1
    have hMP_r : (M₀ : ℝ) ≤ (P : ℝ) := Nat.cast_le.mpr hMP
    have hM_gt : (1 + (6 * (|ν₂| + |ν₃|)) / ν₁ +
        (2 * ((max N 2 : ℕ) : ℝ)) / ((D : ℝ) * ν₁)) / ((shanksRoot1 a) ^ 2 - 1) < (P : ℝ) := by
      have hfl := Nat.lt_floor_add_one ((1 + (6 * (|ν₂| + |ν₃|)) / ν₁ +
        (2 * ((max N 2 : ℕ) : ℝ)) / ((D : ℝ) * ν₁)) / ((shanksRoot1 a) ^ 2 - 1))
      have hM₀_eq : (M₀ : ℝ) = (⌊(1 + (6 * (|ν₂| + |ν₃|)) / ν₁ +
        (2 * ((max N 2 : ℕ) : ℝ)) / ((D : ℝ) * ν₁)) / ((shanksRoot1 a) ^ 2 - 1)⌋₊ : ℝ) + 1 := by
        dsimp [M₀]; push_cast; rfl
      linarith
    have hPδ := mul_lt_mul_of_pos_right hM_gt hδ_θ_pos
    rw [div_mul_cancel₀ _ (ne_of_gt hδ_θ_pos)] at hPδ
    have hbern := bernoulli_pow_ge ((shanksRoot1 a) ^ 2 - 1) hδ_θ_pos.le P
    rw [show 1 + ((shanksRoot1 a) ^ 2 - 1) = (shanksRoot1 a) ^ 2 by ring] at hbern
    linarith
  have hsqrt_ge1 : 1 ≤ Real.sqrt ε₁ := by
    have h1_le : 1 ≤ ε₁ := by
      have : 0 ≤ (6 * (|ν₂| + |ν₃|)) / ν₁ + (2 * ((max N 2 : ℕ) : ℝ)) / ((D : ℝ) * ν₁) := by
        positivity
      linarith
    simpa using Real.sqrt_le_sqrt h1_le
  have herr_tail : |ν₂ * ε₂ + ν₃ * ε₃| ≤ 3 * (|ν₂| + |ν₃|) := by
    have h2 : ε₂ ≤ 3 := hε₂_bd.trans (div_le_self (by norm_num) hsqrt_ge1)
    have h3 : ε₃ ≤ 3 := hε₃_bd.trans ((div_le_self (by norm_num) hsqrt_ge1).trans (by norm_num))
    calc |ν₂ * ε₂ + ν₃ * ε₃| ≤ |ν₂ * ε₂| + |ν₃ * ε₃| := abs_add_le _ _
      _ = |ν₂| * ε₂ + |ν₃| * ε₃ := by
          rw [abs_mul, abs_mul, abs_of_pos hε₂_pos, abs_of_pos hε₃_pos]
      _ ≤ |ν₂| * 3 + |ν₃| * 3 := by gcongr
      _ = 3 * (|ν₂| + |ν₃|) := by ring
  have htail_half : 3 * (|ν₂| + |ν₃|) ≤ (1 / 2) * ν₁ * ε₁ := by
    have h1_E : (6 * (|ν₂| + |ν₃|)) / ν₁ ≤ ε₁ := by
      have : 0 ≤ (2 * ((max N 2 : ℕ) : ℝ)) / ((D : ℝ) * ν₁) := by positivity
      linarith
    have hmul := mul_le_mul_of_nonneg_left h1_E hν₁_pos.le
    rw [mul_div_cancel₀ _ (ne_of_gt hν₁_pos)] at hmul
    linarith
  have hhalf_ge_N : ((max N 2 : ℕ) : ℝ) ≤ (1 / 2) * (D : ℝ) * ν₁ * ε₁ := by
    have h2_E : (2 * ((max N 2 : ℕ) : ℝ)) / ((D : ℝ) * ν₁) ≤ ε₁ := by
      have : 0 ≤ (6 * (|ν₂| + |ν₃|)) / ν₁ := by positivity
      linarith
    have hDν : 0 < (D : ℝ) * ν₁ := mul_pos hD_pos hν₁_pos
    have hmul := mul_le_mul_of_nonneg_left h2_E hDν.le
    rw [mul_div_cancel₀ _ (ne_of_gt hDν)] at hmul
    linarith
  obtain ⟨hq_eq, hp₁_eq, hp₂_eq⟩ :=
    shanks_trace_primal_error_identities ha hD A B (shanksPosUnit a P Q) ν hν_cancel
  set q_Z : ℤ := (D : ℤ) * shanksTrace a (shanksIntMul a ν (shanksPosUnit a P Q))
  set p₁ : ℤ := shanksTrace a (shanksIntMul a (shanksIntMul a ν (shanksPosUnit a P Q)) A)
  set p₂ : ℤ := shanksTrace a (shanksIntMul a (shanksIntMul a ν (shanksPosUnit a P Q)) B)
  have hνε_pos : 0 < ν₁ * ε₁ := mul_pos hν₁_pos hε₁_pos
  have hqZ_lo : ((max N 2 : ℕ) : ℝ) ≤ (q_Z : ℝ) := by
    have hsum_lo : (1 / 2) * ν₁ * ε₁ ≤ ν₁ * ε₁ + ν₂ * ε₂ + ν₃ * ε₃ := by
      linarith [(abs_le.mp herr_tail).1]
    have hmul := mul_le_mul_of_nonneg_left hsum_lo hD_pos.le
    rw [hq_eq]; linarith
  have hqZ_hi : (q_Z : ℝ) ≤ 2 * (D : ℝ) * ν₁ * ε₁ := by
    have hsum_hi : ν₁ * ε₁ + ν₂ * ε₂ + ν₃ * ε₃ ≤ 2 * ν₁ * ε₁ := by
      linarith [(abs_le.mp herr_tail).2]
    have hmul := mul_le_mul_of_nonneg_left hsum_hi hD_pos.le
    rw [hq_eq]; linarith
  have hqZ_nonneg : 0 ≤ q_Z := by
    have hr : (0 : ℝ) ≤ (q_Z : ℝ) := (Nat.cast_nonneg (max N 2)).trans hqZ_lo
    exact_mod_cast hr
  have hq_cast : (q_Z.toNat : ℝ) = (q_Z : ℝ) := by
    have hz : ((q_Z.toNat : ℤ) : ℝ) = (q_Z : ℝ) := by rw [Int.toNat_of_nonneg hqZ_nonneg]
    exact_mod_cast hz
  have hq_ge : max N 2 ≤ q_Z.toNat := by
    have hr : ((max N 2 : ℕ) : ℝ) ≤ (q_Z.toNat : ℝ) := hqZ_lo.trans_eq hq_cast.symm
    exact_mod_cast hr
  have hq_ge2 : (2 : ℝ) ≤ (q_Z.toNat : ℝ) :=
    by exact_mod_cast ((le_max_right N 2).trans hq_ge)
  have hlog_q_pos : 0 < Real.log (q_Z.toNat : ℝ) :=
    lt_of_lt_of_le (Real.log_pos one_lt_two) (Real.log_le_log two_pos hq_ge2)
  have hlog_q_le := shanks_log_q_upper_bound hu_pos hv_pos
    (by exact_mod_cast hH1 : (1 : ℝ) ≤ (H : ℝ)) (Nat.cast_le.mpr hPH) hQ_le
    (Real.log_pos h1) (sub_pos.mpr (Real.log_lt_log (by linarith) (by linarith)))
    (by positivity : 0 < 2 * (D : ℝ) * ν₁) hε₁_pos (by linarith : 0 < (q_Z.toNat : ℝ))
    (hq_cast ▸ hqZ_hi) hlog_ε₁
  have hd_α : nearestIntDist ((q_Z.toNat : ℝ) * (A₁ / (D : ℝ))) ≤
      (|ν₂ * (A₁ - A₂)| * (4 * shanksLogV a)) / (Real.sqrt ε₁ * (H : ℝ)) := by
    calc nearestIntDist ((q_Z.toNat : ℝ) * (A₁ / (D : ℝ)))
        ≤ |(q_Z.toNat : ℝ) * (A₁ / (D : ℝ)) - (p₁ : ℝ)| := nearestIntDist_le_abs_sub_int _ p₁
      _ = |ν₂ * (A₁ - A₂)| * |ε₂ - ε₃| := by rw [hq_cast, hp₁_eq, abs_mul]
      _ ≤ |ν₂ * (A₁ - A₂)| * ((4 * shanksLogV a) / (Real.sqrt ε₁ * (H : ℝ))) :=
          mul_le_mul_of_nonneg_left hdiff_bd (abs_nonneg _)
      _ = (|ν₂ * (A₁ - A₂)| * (4 * shanksLogV a)) / (Real.sqrt ε₁ * (H : ℝ)) := by ring
  have hd_β : nearestIntDist ((q_Z.toNat : ℝ) * (B₁ / (D : ℝ))) ≤
      ((|ν₂ * (B₁ - B₂)| + |ν₃ * (B₁ - B₃)|) * 3) / Real.sqrt ε₁ := by
    have hsqrt_pos : 0 < Real.sqrt ε₁ := Real.sqrt_pos.mpr hε₁_pos
    have h3_le3 : ε₃ ≤ 3 / Real.sqrt ε₁ :=
      hε₃_bd.trans (div_le_div_of_nonneg_right (by norm_num) hsqrt_pos.le)
    calc nearestIntDist ((q_Z.toNat : ℝ) * (B₁ / (D : ℝ)))
        ≤ |(q_Z.toNat : ℝ) * (B₁ / (D : ℝ)) - (p₂ : ℝ)| := nearestIntDist_le_abs_sub_int _ p₂
      _ = |ν₂ * (B₁ - B₂) * ε₂ + ν₃ * (B₁ - B₃) * ε₃| := by rw [hq_cast, hp₂_eq]
      _ ≤ |ν₂ * (B₁ - B₂) * ε₂| + |ν₃ * (B₁ - B₃) * ε₃| := abs_add_le _ _
      _ = |ν₂ * (B₁ - B₂)| * ε₂ + |ν₃ * (B₁ - B₃)| * ε₃ := by
          have h2p : 0 < ε₂ := hε₂_pos
          have h3p : 0 < ε₃ := hε₃_pos
          rw [abs_mul (ν₂ * (B₁ - B₂)) ε₂, abs_mul (ν₃ * (B₁ - B₃)) ε₃,
            abs_of_pos h2p, abs_of_pos h3p]
      _ ≤ |ν₂ * (B₁ - B₂)| * (3 / Real.sqrt ε₁) +
            |ν₃ * (B₁ - B₃)| * (3 / Real.sqrt ε₁) := by gcongr
      _ = ((|ν₂ * (B₁ - B₂)| + |ν₃ * (B₁ - B₃)|) * 3) / Real.sqrt ε₁ := by ring
  refine ⟨q_Z.toNat, hq_ge, ?_⟩
  exact peck_product_cancel_bound hD_pos hν₁_pos hε₁_pos hH_pos
    (hq_cast ▸ hqZ_hi) hlog_q_pos hlog_q_le
    (nearestIntDist_nonneg _) (by positivity) hd_α (nearestIntDist_nonneg _) (by positivity) hd_β

private lemma peck_logarithmic_bound_shanks_int {a : ℤ} (ha : -1 ≤ a)
    {D : ℕ} (hD : 1 ≤ D) (A B : ℤ × ℤ × ℤ) (hnonrat : A.2.1 ≠ 0 ∨ A.2.2 ≠ 0) :
    let α := evalShanks (shanksRoot1 a) A / (D : ℝ)
    let β := evalShanks (shanksRoot1 a) B / (D : ℝ)
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, ∃ q : ℕ,
      max N 2 ≤ q ∧
        (q : ℝ) * nearestIntDist ((q : ℝ) * α) * nearestIntDist ((q : ℝ) * β) ≤
          C / Real.log (q : ℝ) := by
  let ν₀ : ℤ × ℤ × ℤ := shanksGaloisDiff a A
  let ν : ℤ × ℤ × ℤ := if 0 < evalShanks (shanksRoot1 a) ν₀ then ν₀ else shanksIntNeg ν₀
  have hν_props : 0 < evalShanks (shanksRoot1 a) ν ∧
      evalShanks (shanksRoot2 a) ν *
        (evalShanks (shanksRoot1 a) A - evalShanks (shanksRoot2 a) A) +
      evalShanks (shanksRoot3 a) ν *
        (evalShanks (shanksRoot1 a) A - evalShanks (shanksRoot3 a) A) = 0 := by
    obtain ⟨hc1, hc2, hc3⟩ := shanksGaloisDiff_conjugates ha A
    have hne := shanks_galoisDiff_ne_zero_of_nonrat ha A hnonrat
    dsimp only [ν]
    split_ifs with hpos
    · exact ⟨hpos, by rw [hc2, hc3]; ring⟩
    · rw [evalShanks_shanksIntNeg, evalShanks_shanksIntNeg, evalShanks_shanksIntNeg,
        hc1, hc2, hc3]
      have hle : evalShanks (shanksRoot3 a) A - evalShanks (shanksRoot2 a) A ≤ 0 := by
        rw [← hc1]; exact not_lt.mp hpos
      have hlt := lt_of_le_of_ne hle hne
      exact ⟨by linarith, by ring⟩
  obtain ⟨hν₁_pos, hν_cancel⟩ := hν_props
  have h1 : 1 < shanksRoot1 a := (shanksRoot1_gt_one_and_poly ha).1
  obtain ⟨hu_pos, hv_pos, _⟩ := shanksLogUV_pos_and_indep ha
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  let θ₁ := shanksRoot1 a
  let A₁ := evalShanks θ₁ A
  let A₂ := evalShanks (shanksRoot2 a) A
  let B₁ := evalShanks θ₁ B
  let B₂ := evalShanks (shanksRoot2 a) B
  let B₃ := evalShanks (shanksRoot3 a) B
  let ν₁ := evalShanks θ₁ ν
  let ν₂ := evalShanks (shanksRoot2 a) ν
  let ν₃ := evalShanks (shanksRoot3 a) ν
  let K_log : ℝ := 2 * Real.log θ₁ +
    2 * ((shanksLogU a + shanksLogV a) / shanksLogV a) *
      (Real.log (θ₁ + 1) - Real.log θ₁)
  let K_tot : ℝ := max 0 (Real.log (2 * (D : ℝ) * ν₁)) + K_log + 1
  let C_α : ℝ := |ν₂ * (A₁ - A₂)| * (4 * shanksLogV a)
  let C_β : ℝ := (|ν₂ * (B₁ - B₂)| + |ν₃ * (B₁ - B₃)|) * 3
  let C : ℝ := 2 * (D : ℝ) * ν₁ * C_α * C_β * K_tot + 1
  have hK_log_pos : 0 < K_log := by
    have hlog1 : 0 < Real.log θ₁ := Real.log_pos h1
    have hlogd : 0 < Real.log (θ₁ + 1) - Real.log θ₁ :=
      sub_pos.mpr (Real.log_lt_log (by linarith) (by linarith))
    dsimp [K_log]; positivity
  have hK_tot_pos : 0 < K_tot := by
    have : 0 ≤ max (0 : ℝ) (Real.log (2 * (D : ℝ) * ν₁)) := le_max_left _ _
    dsimp [K_tot]; linarith
  have hC_pos : 0 < C := by
    have hCα0 : 0 ≤ C_α := by dsimp [C_α]; positivity
    have hCβ0 : 0 ≤ C_β := by dsimp [C_β]; positivity
    dsimp [C]; positivity
  refine ⟨C, hC_pos, fun N => peck_scale_step_shanks ha hD A B ν hν₁_pos hν_cancel N⟩

/-- **Unconditional Quantitative Peck `O(1 / log q)` Theorem Across All Shanks Simplest Totally
Real Cyclic Cubic Fields `ℚ(θ_a)` (`X³ - a X² - (a + 3) X - 1 = 0`, `a ≥ -1`)**:
for every pair `(α, β) ∈ ℚ(θ_a)²`, there exists a positive constant `C > 0` such that infinitely
many integer denominators `q ≥ 2` satisfy `q · ‖q α‖ · ‖q β‖ ≤ C / log q`. -/
theorem peck_logarithmic_bound_shanks_cubic_field {a : ℤ} (ha : -1 ≤ a)
    (r₀ r₁ r₂ s₀ s₁ s₂ : ℚ) :
    let θ := shanksRoot1 a
    let α := (r₀ : ℝ) + (r₁ : ℝ) * θ + (r₂ : ℝ) * θ ^ 2
    let β := (s₀ : ℝ) + (s₁ : ℝ) * θ + (s₂ : ℝ) * θ ^ 2
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, ∃ q : ℕ,
      max N 2 ≤ q ∧
        (q : ℝ) * nearestIntDist ((q : ℝ) * α) * nearestIntDist ((q : ℝ) * β) ≤
          C / Real.log (q : ℝ) := by
  dsimp only
  by_cases hr : r₁ = 0 ∧ r₂ = 0
  · refine ⟨1, zero_lt_one, ?_⟩
    intro N
    let q : ℕ := (max N 2) * r₀.den
    have hden_pos : 1 ≤ r₀.den := Nat.pos_of_ne_zero r₀.den_nz
    have hq_ge : max N 2 ≤ q := Nat.le_mul_of_pos_right _ hden_pos
    have hq_ge2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast ((le_max_right N 2).trans hq_ge)
    have hlog_pos : 0 < Real.log (q : ℝ) :=
      lt_of_lt_of_le (Real.log_pos one_lt_two) (Real.log_le_log two_pos hq_ge2)
    have hα_eq : (r₀ : ℝ) + (r₁ : ℝ) * shanksRoot1 a + (r₂ : ℝ) * (shanksRoot1 a) ^ 2 =
        (r₀ : ℝ) := by rw [hr.1, hr.2]; simp
    have hqα_int : (q : ℝ) * (r₀ : ℝ) = (((max N 2 : ℤ) * r₀.num : ℤ) : ℝ) := by
      have hr_rat : ((r₀.num : ℚ) / (r₀.den : ℚ)) = r₀ := Rat.num_div_den r₀
      have hr_real : (r₀.num : ℝ) / (r₀.den : ℝ) = (r₀ : ℝ) := by exact_mod_cast hr_rat
      have hden_ne : (r₀.den : ℝ) ≠ 0 := by exact_mod_cast r₀.den_nz
      dsimp [q]; push_cast
      rw [← hr_real]; field_simp [hden_ne]
    refine ⟨q, hq_ge, ?_⟩
    rw [hα_eq, hqα_int, nearestIntDist_intCast, mul_zero, zero_mul]
    exact div_nonneg zero_le_one hlog_pos.le
  · let D_r : ℕ := r₀.den * r₁.den * r₂.den
    let D_s : ℕ := s₀.den * s₁.den * s₂.den
    let D : ℕ := D_r * D_s
    have hDr_pos : 1 ≤ D_r :=
      Nat.mul_pos (Nat.mul_pos (Nat.pos_of_ne_zero r₀.den_nz) (Nat.pos_of_ne_zero r₁.den_nz))
        (Nat.pos_of_ne_zero r₂.den_nz)
    have hDs_pos : 1 ≤ D_s :=
      Nat.mul_pos (Nat.mul_pos (Nat.pos_of_ne_zero s₀.den_nz) (Nat.pos_of_ne_zero s₁.den_nz))
        (Nat.pos_of_ne_zero s₂.den_nz)
    have hD1 : 1 ≤ D := Nat.mul_pos hDr_pos hDs_pos
    let A : ℤ × ℤ × ℤ :=
      (r₀.num * (r₁.den : ℤ) * (r₂.den : ℤ) * (D_s : ℤ),
       r₁.num * (r₀.den : ℤ) * (r₂.den : ℤ) * (D_s : ℤ),
       r₂.num * (r₀.den : ℤ) * (r₁.den : ℤ) * (D_s : ℤ))
    let B : ℤ × ℤ × ℤ :=
      (s₀.num * (s₁.den : ℤ) * (s₂.den : ℤ) * (D_r : ℤ),
       s₁.num * (s₀.den : ℤ) * (s₂.den : ℤ) * (D_r : ℤ),
       s₂.num * (s₀.den : ℤ) * (s₁.den : ℤ) * (D_r : ℤ))
    have hnonrat : A.2.1 ≠ 0 ∨ A.2.2 ≠ 0 := by
      have hr12 : r₁ ≠ 0 ∨ r₂ ≠ 0 := by
        by_cases h1 : r₁ = 0
        · exact Or.inr (fun h2 => hr ⟨h1, h2⟩)
        · exact Or.inl h1
      have hDs_z : (D_s : ℤ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne'
      have hr0_z : (r₀.den : ℤ) ≠ 0 := by exact_mod_cast r₀.den_nz
      have hr1_z : (r₁.den : ℤ) ≠ 0 := by exact_mod_cast r₁.den_nz
      have hr2_z : (r₂.den : ℤ) ≠ 0 := by exact_mod_cast r₂.den_nz
      rcases hr12 with h1 | h2
      · left
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (Rat.num_ne_zero.mpr h1) hr0_z) hr2_z) hDs_z
      · right
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (Rat.num_ne_zero.mpr h2) hr0_z) hr1_z) hDs_z
    have hA_eval : evalShanks (shanksRoot1 a) A / (D : ℝ) =
        (r₀ : ℝ) + (r₁ : ℝ) * shanksRoot1 a + (r₂ : ℝ) * (shanksRoot1 a) ^ 2 := by
      have h0 : (r₀.num : ℝ) / (r₀.den : ℝ) = (r₀ : ℝ) := by exact_mod_cast Rat.num_div_den r₀
      have h1 : (r₁.num : ℝ) / (r₁.den : ℝ) = (r₁ : ℝ) := by exact_mod_cast Rat.num_div_den r₁
      have h2 : (r₂.num : ℝ) / (r₂.den : ℝ) = (r₂ : ℝ) := by exact_mod_cast Rat.num_div_den r₂
      have hd0 : (r₀.den : ℝ) ≠ 0 := by exact_mod_cast r₀.den_nz
      have hd1 : (r₁.den : ℝ) ≠ 0 := by exact_mod_cast r₁.den_nz
      have hd2 : (r₂.den : ℝ) ≠ 0 := by exact_mod_cast r₂.den_nz
      have hds : (D_s : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne'
      unfold evalShanks; dsimp [A, D, D_r]
      rw [← h0, ← h1, ← h2]
      push_cast; field_simp [hd0, hd1, hd2, hds]
    have hB_eval : evalShanks (shanksRoot1 a) B / (D : ℝ) =
        (s₀ : ℝ) + (s₁ : ℝ) * shanksRoot1 a + (s₂ : ℝ) * (shanksRoot1 a) ^ 2 := by
      have h0 : (s₀.num : ℝ) / (s₀.den : ℝ) = (s₀ : ℝ) := by exact_mod_cast Rat.num_div_den s₀
      have h1 : (s₁.num : ℝ) / (s₁.den : ℝ) = (s₁ : ℝ) := by exact_mod_cast Rat.num_div_den s₁
      have h2 : (s₂.num : ℝ) / (s₂.den : ℝ) = (s₂ : ℝ) := by exact_mod_cast Rat.num_div_den s₂
      have hd0 : (s₀.den : ℝ) ≠ 0 := by exact_mod_cast s₀.den_nz
      have hd1 : (s₁.den : ℝ) ≠ 0 := by exact_mod_cast s₁.den_nz
      have hd2 : (s₂.den : ℝ) ≠ 0 := by exact_mod_cast s₂.den_nz
      have hdr : (D_r : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne'
      unfold evalShanks; dsimp [B, D, D_s]
      rw [← h0, ← h1, ← h2]
      push_cast; field_simp [hd0, hd1, hd2, hdr]
    rw [← hA_eval, ← hB_eval]
    exact peck_logarithmic_bound_shanks_int ha hD1 A B hnonrat

/-- **Unconditional Resolution of `LittlewoodPair` Across Every Shanks Simplest Totally Real
Cyclic Cubic Field `ℚ(θ_a)` (`a ≥ -1`)**:
every pair `(α, β) ∈ ℚ(θ_a)²` satisfies `liminf_{q → ∞} q · ‖q α‖ · ‖q β‖ = 0`. -/
theorem littlewoodPair_shanks_cubic_field {a : ℤ} (ha : -1 ≤ a)
    (r₀ r₁ r₂ s₀ s₁ s₂ : ℚ) :
    let θ := shanksRoot1 a
    LittlewoodPair ((r₀ : ℝ) + (r₁ : ℝ) * θ + (r₂ : ℝ) * θ ^ 2)
      ((s₀ : ℝ) + (s₁ : ℝ) * θ + (s₂ : ℝ) * θ ^ 2) := by
  dsimp only
  obtain ⟨C, hC_pos, hpeck⟩ :=
    peck_logarithmic_bound_shanks_cubic_field ha r₀ r₁ r₂ s₀ s₁ s₂
  intro ε hε N
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let k : ℕ := ⌊C / (ε * Real.log 2)⌋₊ + 2
  obtain ⟨q, hq_ge, hq_bd⟩ := hpeck (max N (2 ^ k))
  have hN_le : N ≤ q := (le_max_left N (2 ^ k)).trans ((le_max_left _ 2).trans hq_ge)
  have hq1 : 1 ≤ q := (by omega : 1 ≤ 2).trans ((le_max_right _ 2).trans hq_ge)
  have h2k_le : 2 ^ k ≤ q := (le_max_right N (2 ^ k)).trans ((le_max_left _ 2).trans hq_ge)
  have h2k_r : (2 : ℝ) ^ k ≤ (q : ℝ) := by exact_mod_cast h2k_le
  have hlog_ge : (k : ℝ) * Real.log 2 ≤ Real.log (q : ℝ) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (pow_pos two_pos k) h2k_r
  have hk_gt : C / (ε * Real.log 2) < (k : ℝ) := by
    have hfl := Nat.lt_floor_add_one (C / (ε * Real.log 2))
    have hk_eq : (k : ℝ) = (⌊C / (ε * Real.log 2)⌋₊ : ℝ) + 2 := by dsimp [k]; push_cast; ring
    linarith
  have hC_lt : C < ε * Real.log (q : ℝ) := by
    have hmul := mul_lt_mul_of_pos_right hk_gt (mul_pos hε hlog2)
    rw [div_mul_cancel₀ _ (ne_of_gt (mul_pos hε hlog2))] at hmul
    nlinarith
  have hlog_q_pos : 0 < Real.log (q : ℝ) := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by dsimp [k]; positivity
    exact lt_of_lt_of_le (mul_pos hk_pos hlog2) hlog_ge
  refine ⟨q, hN_le, hq1, lt_of_le_of_lt hq_bd ((div_lt_iff₀ hlog_q_pos).mpr hC_lt)⟩

/-- Concrete resolution of `LittlewoodPair` across the minimal-discriminant (`Δ = 49`) totally
real cubic field `ℚ(2 cos(2π/7))` (`X³ + X² - 2 X - 1 = 0`, `a = -1`). -/
theorem littlewoodPair_minimal_totally_real_cubic_disc49 (r₀ r₁ r₂ s₀ s₁ s₂ : ℚ) :
    let θ := shanksRoot1 (-1)
    LittlewoodPair ((r₀ : ℝ) + (r₁ : ℝ) * θ + (r₂ : ℝ) * θ ^ 2)
      ((s₀ : ℝ) + (s₁ : ℝ) * θ + (s₂ : ℝ) * θ ^ 2) :=
  littlewoodPair_shanks_cubic_field le_rfl r₀ r₁ r₂ s₀ s₁ s₂

/-- Concrete resolution of `LittlewoodPair` across the cyclic totally real cubic field
`ℚ(2 cos(2π/9))` (`X³ - 3 X - 1 = 0`, `Δ = 81`, `a = 0`). -/
theorem littlewoodPair_totally_real_cubic_disc81 (r₀ r₁ r₂ s₀ s₁ s₂ : ℚ) :
    let θ := shanksRoot1 0
    LittlewoodPair ((r₀ : ℝ) + (r₁ : ℝ) * θ + (r₂ : ℝ) * θ ^ 2)
      ((s₀ : ℝ) + (s₁ : ℝ) * θ + (s₂ : ℝ) * θ ^ 2) :=
  littlewoodPair_shanks_cubic_field (by omega) r₀ r₁ r₂ s₀ s₁ s₂

/-! ## Section 3: Biquadratic Tangent-Conic Square-Norm Collapse, 3-Adic `D = 1` Obstruction & Minimal `D = 5` Pencil -/

/-- **Universal Tangent-Conic Square-Norm Collapse**:
whenever `m² = (a r² + b s²)(u₀² + v₀²)`, the irreducible degree-4 biquadratic norm
`F_{a,b}(r u₀, s v₀, m)` collapses to the exact integer square `(b s² u₀² - a r² v₀²)²`. -/
theorem biquadraticNorm_tangent_conic_eq_sq (a b : ℕ) (r s u₀ v₀ m : ℤ)
    (hconic : m ^ 2 = ((a : ℤ) * r ^ 2 + (b : ℤ) * s ^ 2) * (u₀ ^ 2 + v₀ ^ 2)) :
    biquadraticNorm a b (r * u₀) (s * v₀) m =
      ((b : ℤ) * s ^ 2 * u₀ ^ 2 - (a : ℤ) * r ^ 2 * v₀ ^ 2) ^ 2 := by
  unfold biquadraticNorm
  rw [hconic]
  ring

/-- **Discriminant-`D` Coupled Conic Identity**:
on the conic pair `a r² + b s² = D w²` and `u₀² + v₀² = D z²`, the tangent-conic square root
factors simultaneously as `D ((w u₀)² - a (r z)²) = D (b (s z)² - (w v₀)²)` and
`F_{a,b}(r u₀, s v₀, D w z) = D² ((w u₀)² - a (r z)²)²`. -/
theorem biquadraticNorm_disc_conic_eq_sq (a b : ℕ) (D r s w u₀ v₀ z : ℤ)
    (hc1 : (a : ℤ) * r ^ 2 + (b : ℤ) * s ^ 2 = D * w ^ 2)
    (hc2 : u₀ ^ 2 + v₀ ^ 2 = D * z ^ 2) :
    (b : ℤ) * s ^ 2 * u₀ ^ 2 - (a : ℤ) * r ^ 2 * v₀ ^ 2 =
        D * ((w * u₀) ^ 2 - (a : ℤ) * (r * z) ^ 2) ∧
      (b : ℤ) * s ^ 2 * u₀ ^ 2 - (a : ℤ) * r ^ 2 * v₀ ^ 2 =
        D * ((b : ℤ) * (s * z) ^ 2 - (w * v₀) ^ 2) ∧
      biquadraticNorm a b (r * u₀) (s * v₀) (D * w * z) =
        D ^ 2 * ((w * u₀) ^ 2 - (a : ℤ) * (r * z) ^ 2) ^ 2 := by
  have hd1 : (b : ℤ) * s ^ 2 * u₀ ^ 2 - (a : ℤ) * r ^ 2 * v₀ ^ 2 =
      D * ((w * u₀) ^ 2 - (a : ℤ) * (r * z) ^ 2) := by
    linear_combination u₀ ^ 2 * hc1 - (a : ℤ) * r ^ 2 * hc2
  have hd2 : (b : ℤ) * s ^ 2 * u₀ ^ 2 - (a : ℤ) * r ^ 2 * v₀ ^ 2 =
      D * ((b : ℤ) * (s * z) ^ 2 - (w * v₀) ^ 2) := by
    linear_combination (b : ℤ) * s ^ 2 * hc2 - v₀ ^ 2 * hc1
  refine ⟨hd1, hd2, ?_⟩
  have hm : (D * w * z) ^ 2 = ((a : ℤ) * r ^ 2 + (b : ℤ) * s ^ 2) * (u₀ ^ 2 + v₀ ^ 2) := by
    rw [hc1, hc2]; ring
  rw [biquadraticNorm_tangent_conic_eq_sq a b r s u₀ v₀ (D * w * z) hm, hd1]
  ring

/-- **Sub-Square-Root Discriminant-`D` Conic Sufficiency Criterion for `LittlewoodPair √a √b`**:
if the coupled conic system `a r² + b s² = D w²`, `u₀² + v₀² = D z²` admits arbitrarily large
positive solutions with `D ((w u₀)² - a (r z)²)² < ε w z`, then `LittlewoodPair √a √b` holds. -/
theorem littlewoodPair_sqrt_of_disc_tangent_conic {a b D : ℕ}
    (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (hD1 : 1 ≤ D)
    (hconic : ∀ ε : ℝ, 0 < ε → ∀ N : ℕ,
      ∃ r s w u₀ v₀ z : ℕ,
        1 ≤ r ∧ 1 ≤ s ∧ 1 ≤ w ∧ 1 ≤ u₀ ∧ 1 ≤ v₀ ∧ 1 ≤ z ∧
        N ≤ max (r * u₀) (s * v₀) ∧
        a * r ^ 2 + b * s ^ 2 = D * w ^ 2 ∧
        u₀ ^ 2 + v₀ ^ 2 = D * z ^ 2 ∧
        (D : ℝ) * (((w * u₀ : ℕ) : ℤ) ^ 2 - (a : ℤ) * ((r * z : ℕ) : ℤ) ^ 2 : ℝ) ^ 2 <
          ε * ((w * z : ℕ) : ℝ)) :
    LittlewoodPair (Real.sqrt (a : ℝ)) (Real.sqrt (b : ℝ)) := by
  refine littlewoodPair_sqrt_of_quartic_diophantine ha1 hb1 ?_
  intro ε hε N
  obtain ⟨r, s, w, u₀, v₀, z, hr1, hs1, hw1, hu1, hv1, hz1, hN, hc1, hc2, hlt⟩ :=
    hconic ε hε N
  refine ⟨r * u₀, s * v₀, D * w * z, Nat.mul_pos hr1 hu1, Nat.mul_pos hs1 hv1,
    Nat.mul_pos (Nat.mul_pos hD1 hw1) hz1, hN, ?_⟩
  have hc1_z : (a : ℤ) * (r : ℤ) ^ 2 + (b : ℤ) * (s : ℤ) ^ 2 = (D : ℤ) * (w : ℤ) ^ 2 := by
    exact_mod_cast hc1
  have hc2_z : (u₀ : ℤ) ^ 2 + (v₀ : ℤ) ^ 2 = (D : ℤ) * (z : ℤ) ^ 2 := by
    exact_mod_cast hc2
  have hnorm := (biquadraticNorm_disc_conic_eq_sq a b (D : ℤ) (r : ℤ) (s : ℤ) (w : ℤ)
    (u₀ : ℤ) (v₀ : ℤ) (z : ℤ) hc1_z hc2_z).2.2
  have hcast_eq : ((biquadraticNorm a b ((r * u₀ : ℕ) : ℤ) ((s * v₀ : ℕ) : ℤ)
      ((D * w * z : ℕ) : ℤ) : ℤ) : ℝ) =
      (D : ℝ) ^ 2 * (((w * u₀ : ℕ) : ℤ) ^ 2 - (a : ℤ) * ((r * z : ℕ) : ℤ) ^ 2 : ℝ) ^ 2 := by
    push_cast at hnorm ⊢
    exact_mod_cast hnorm
  rw [hcast_eq, abs_of_nonneg (by positivity)]
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hmul := mul_lt_mul_of_pos_left hlt hD_pos
  push_cast at hmul ⊢
  linarith

/-- Specialization of `littlewoodPair_sqrt_of_disc_tangent_conic` to `(√2, √3)` on the minimal
admissible discriminant-`5` conic pair `2 r² + 3 s² = 5 w²`, `u₀² + v₀² = 5 z²`. -/
theorem littlewoodPair_sqrt2_sqrt3_of_disc5_tangent_conic
    (hconic : ∀ ε : ℝ, 0 < ε → ∀ N : ℕ,
      ∃ r s w u₀ v₀ z : ℕ,
        1 ≤ r ∧ 1 ≤ s ∧ 1 ≤ w ∧ 1 ≤ u₀ ∧ 1 ≤ v₀ ∧ 1 ≤ z ∧
        N ≤ max (r * u₀) (s * v₀) ∧
        2 * r ^ 2 + 3 * s ^ 2 = 5 * w ^ 2 ∧
        u₀ ^ 2 + v₀ ^ 2 = 5 * z ^ 2 ∧
        (5 : ℝ) * (((w * u₀ : ℕ) : ℤ) ^ 2 - (2 : ℤ) * ((r * z : ℕ) : ℤ) ^ 2 : ℝ) ^ 2 <
          ε * ((w * z : ℕ) : ℝ)) :
    LittlewoodPair (Real.sqrt 2) (Real.sqrt 3) := by
  simpa using littlewoodPair_sqrt_of_disc_tangent_conic (a := 2) (b := 3) (D := 5)
    (by omega) (by omega) (by omega) hconic

private lemma dvd_three_of_two_sq_add_three_sq_eq_sq {r s w : ℤ}
    (h : 2 * r ^ 2 + 3 * s ^ 2 = w ^ 2) :
    ∃ r' s' w' : ℤ, r = 3 * r' ∧ s = 3 * s' ∧ w = 3 * w' ∧
      2 * r' ^ 2 + 3 * s' ^ 2 = w' ^ 2 := by
  let r' : ℤ := r / 3
  let w' : ℤ := w / 3
  have hr_div : r = 3 * r' + r % 3 := by dsimp [r']; omega
  have hw_div : w = 3 * w' + w % 3 := by dsimp [w']; omega
  have hr_rem : r % 3 = 0 ∧ w % 3 = 0 := by
    have hdiff0 : 2 * r ^ 2 + 3 * s ^ 2 - w ^ 2 = 0 := by linarith
    rcases (by omega : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2) with hr0 | hr1 | hr2 <;>
      rcases (by omega : w % 3 = 0 ∨ w % 3 = 1 ∨ w % 3 = 2) with hw0 | hw1 | hw2
    · exact ⟨hr0, hw0⟩
    · exfalso
      have hk : 2 * r ^ 2 + 3 * s ^ 2 - w ^ 2 =
          3 * (6 * r' ^ 2 + s ^ 2 - 3 * w' ^ 2 - 2 * w') - 1 := by
        rw [hr_div, hw_div, hr0, hw1]; ring
      omega
    · exfalso
      have hk : 2 * r ^ 2 + 3 * s ^ 2 - w ^ 2 =
          3 * (6 * r' ^ 2 + s ^ 2 - 3 * w' ^ 2 - 4 * w' - 1) - 1 := by
        rw [hr_div, hw_div, hr0, hw2]; ring
      omega
    · exfalso
      have hk : 2 * r ^ 2 + 3 * s ^ 2 - w ^ 2 =
          3 * (6 * r' ^ 2 + 4 * r' + s ^ 2 - 3 * w' ^ 2) + 2 := by
        rw [hr_div, hw_div, hr1, hw0]; ring
      omega
    · exfalso
      have hk : 2 * r ^ 2 + 3 * s ^ 2 - w ^ 2 =
          3 * (6 * r' ^ 2 + 4 * r' + s ^ 2 - 3 * w' ^ 2 - 2 * w') + 1 := by
        rw [hr_div, hw_div, hr1, hw1]; ring
      omega
    · exfalso
      have hk : 2 * r ^ 2 + 3 * s ^ 2 - w ^ 2 =
          3 * (6 * r' ^ 2 + 4 * r' + s ^ 2 - 3 * w' ^ 2 - 4 * w' - 1) + 1 := by
        rw [hr_div, hw_div, hr1, hw2]; ring
      omega
    · exfalso
      have hk : 2 * r ^ 2 + 3 * s ^ 2 - w ^ 2 =
          3 * (6 * r' ^ 2 + 8 * r' + 2 + s ^ 2 - 3 * w' ^ 2) + 2 := by
        rw [hr_div, hw_div, hr2, hw0]; ring
      omega
    · exfalso
      have hk : 2 * r ^ 2 + 3 * s ^ 2 - w ^ 2 =
          3 * (6 * r' ^ 2 + 8 * r' + 2 + s ^ 2 - 3 * w' ^ 2 - 2 * w') + 1 := by
        rw [hr_div, hw_div, hr2, hw1]; ring
      omega
    · exfalso
      have hk : 2 * r ^ 2 + 3 * s ^ 2 - w ^ 2 =
          3 * (6 * r' ^ 2 + 8 * r' + 1 + s ^ 2 - 3 * w' ^ 2 - 4 * w') + 1 := by
        rw [hr_div, hw_div, hr2, hw2]; ring
      omega
  have hr_eq : r = 3 * r' := by rw [hr_rem.1, add_zero] at hr_div; exact hr_div
  have hw_eq : w = 3 * w' := by rw [hr_rem.2, add_zero] at hw_div; exact hw_div
  have hs2_eq : s ^ 2 = 3 * (w' ^ 2 - 2 * r' ^ 2) := by
    have h1 := h
    rw [hr_eq, hw_eq] at h1
    have h2 : (3 : ℤ) * s ^ 2 = (3 : ℤ) * (3 * (w' ^ 2 - 2 * r' ^ 2)) := by
      linear_combination h1
    exact mul_left_cancel₀ (by norm_num : (3 : ℤ) ≠ 0) h2
  let s' : ℤ := s / 3
  have hs_div : s = 3 * s' + s % 3 := by dsimp [s']; omega
  have hs_rem : s % 3 = 0 := by
    rcases (by omega : s % 3 = 0 ∨ s % 3 = 1 ∨ s % 3 = 2) with hs0 | hs1 | hs2
    · exact hs0
    · exfalso
      have hk : s ^ 2 - 3 * (w' ^ 2 - 2 * r' ^ 2) =
          3 * (3 * s' ^ 2 + 2 * s' - w' ^ 2 + 2 * r' ^ 2) + 1 := by
        rw [hs_div, hs1]; ring
      omega
    · exfalso
      have hk : s ^ 2 - 3 * (w' ^ 2 - 2 * r' ^ 2) =
          3 * (3 * s' ^ 2 + 4 * s' + 1 - w' ^ 2 + 2 * r' ^ 2) + 1 := by
        rw [hs_div, hs2]; ring
      omega
  have hs_eq : s = 3 * s' := by rw [hs_rem, add_zero] at hs_div; exact hs_div
  refine ⟨r', s', w', hr_eq, hs_eq, hw_eq, ?_⟩
  rw [hr_eq, hs_eq, hw_eq] at h
  have h3 : (9 : ℤ) * (2 * r' ^ 2 + 3 * s' ^ 2) = (9 : ℤ) * w' ^ 2 := by
    linear_combination h
  exact mul_left_cancel₀ (by norm_num : (9 : ℤ) ≠ 0) h3

/-- **3-Adic Hasse–Minkowski Obstruction on the `D = 1` Tangent Conic for `(√2, √3)`**:
the equation `2 r² + 3 s² = w²` has no nontrivial integer solutions. -/
theorem two_sq_add_three_sq_eq_sq_iff_zero (r s w : ℤ) :
    2 * r ^ 2 + 3 * s ^ 2 = w ^ 2 ↔ r = 0 ∧ s = 0 ∧ w = 0 := by
  refine ⟨?_, fun ⟨hr, hs, hw⟩ => by rw [hr, hs, hw]; ring⟩
  suffices hdesc : ∀ n : ℕ, ∀ r s w : ℤ,
      r.natAbs + s.natAbs + w.natAbs ≤ n → 2 * r ^ 2 + 3 * s ^ 2 = w ^ 2 →
      r = 0 ∧ s = 0 ∧ w = 0 by
    exact hdesc (r.natAbs + s.natAbs + w.natAbs) r s w le_rfl
  intro n
  induction n with
  | zero =>
    intro r s w hsum _
    have hr0 : r.natAbs = 0 := by omega
    have hs0 : s.natAbs = 0 := by omega
    have hw0 : w.natAbs = 0 := by omega
    exact ⟨Int.natAbs_eq_zero.mp hr0, Int.natAbs_eq_zero.mp hs0, Int.natAbs_eq_zero.mp hw0⟩
  | succ k ih =>
    intro r s w hsum heq
    by_cases hzero : r.natAbs + s.natAbs + w.natAbs = 0
    · exact ih r s w (by omega) heq
    · obtain ⟨r', s', w', hr, hs, hw, heq'⟩ := dvd_three_of_two_sq_add_three_sq_eq_sq heq
      have habs : r.natAbs + s.natAbs + w.natAbs =
          3 * (r'.natAbs + s'.natAbs + w'.natAbs) := by
        have h1 : r.natAbs = 3 * r'.natAbs := by
          rw [hr, Int.natAbs_mul]; rfl
        have h2 : s.natAbs = 3 * s'.natAbs := by
          rw [hs, Int.natAbs_mul]; rfl
        have h3 : w.natAbs = 3 * w'.natAbs := by
          rw [hw, Int.natAbs_mul]; rfl
        omega
      obtain ⟨hr'0, hs'0, hw'0⟩ := ih r' s' w' (by omega) heq'
      rw [hr, hs, hw, hr'0, hs'0, hw'0]
      exact ⟨by ring, by ring, by ring⟩

/-- **Minimal `D = 5` Unit-Slice Anti-Correlated Primal Split-Pell Equivalence for `(√2, √3)`**:
on `u₀² + v₀² = 5 z²` (`(r, s, w) = (1, 1, 1)` on `2 r² + 3 s² = 5 w²`), the primal Pell errors
`u₀² - 2 z²` and `v₀² - 3 z²` are exact opposites, their primal split-Pell product equals
`-(u₀² - 2 z²)²`, and the dual quartic norm equals `25 (u₀² - 2 z²)²` (witnessed at `(58, 71, 41)`
with `F_{2,3}(58, 71, 205) = 100`). -/
theorem disc5_unit_slice_anticorrelated_pell (u₀ v₀ z : ℤ)
    (hc : u₀ ^ 2 + v₀ ^ 2 = 5 * z ^ 2) :
    (u₀ ^ 2 - 2 * z ^ 2) + (v₀ ^ 2 - 3 * z ^ 2) = 0 ∧
      (u₀ ^ 2 - 2 * z ^ 2) * (v₀ ^ 2 - 3 * z ^ 2) = -(u₀ ^ 2 - 2 * z ^ 2) ^ 2 ∧
      biquadraticNorm 2 3 u₀ v₀ (5 * z) = 25 * (u₀ ^ 2 - 2 * z ^ 2) ^ 2 := by
  have hsum : (u₀ ^ 2 - 2 * z ^ 2) + (v₀ ^ 2 - 3 * z ^ 2) = 0 := by linarith
  have hopp : v₀ ^ 2 - 3 * z ^ 2 = -(u₀ ^ 2 - 2 * z ^ 2) := by linarith
  refine ⟨hsum, by rw [hopp]; ring, ?_⟩
  have hdisc := (biquadraticNorm_disc_conic_eq_sq 2 3 5 1 1 1 u₀ v₀ z (by norm_num) hc).2.2
  simpa [mul_one, one_mul] using hdisc

theorem disc5_sqrt2_sqrt3_witness_205 :
    (58 : ℤ) ^ 2 + 71 ^ 2 = 5 * 41 ^ 2 ∧
      ((58 : ℤ) ^ 2 - 2 * 41 ^ 2) * (71 ^ 2 - 3 * 41 ^ 2) = -4 ∧
      biquadraticNorm 2 3 58 71 205 = 100 := by
  unfold biquadraticNorm
  norm_num

end TruthMines.LittlewoodConjecture
