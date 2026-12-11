import TruthMines.InscribedSquareRoughOverLipschitz.SymplecticMeasurePreservationAndMainTheorem

/-!
# Sharp Lipschitz Thresholds and Non-Lipschitz Upper-Branch Witnesses

This module establishes the sharpness of the one-sided lower-branch Lipschitz bound
`L < √(1 + κ²) - κ` for opposite-arc `(2, 2)` corner transport and constructs an explicit
non-Lipschitz upper-branch witness separating one-sided rough-over-Lipschitz opposite-arc
placement from two-sided Lipschitz hypotheses (note that ordinary square existence without
opposite-arc placement on `cuspUpperBranch f` is already covered by Asano–Ike Corollary 1.8,
`arXiv:2609.11598v3`):

1. **Non-Lipschitz Upper-Branch Opposite-Arc Witness (`cuspUpperBranch`)**: For any `L`-Lipschitz
   lower branch `f ≥ 0` on `[0, 1]` with `L < √2 - 1` and `f 0 = f 1 = 0`, the upper branch
   `g(x) = f(x) + √x (1 - x)` is continuous on `[0, 1]` with `g > f` on `(0, 1)`, fails to be
   `M`-Lipschitz for every `M : ℝ≥0` due to its infinite vertical slope at `x = 0⁺`, and yet
   inscribes a nondegenerate positively oriented Euclidean square with base side on
   `OpenGraphArc 0 1 f` and opposite top side on `OpenGraphArc 0 1 (cuspUpperBranch f)`.
2. **Exact Critical-Slope Injectivity Breakdown (`criticalTwoPeakTent`)**: At the exact
   critical Lipschitz constant `L = √(1 + κ²) - κ`, the two-peak tent function
   `criticalTwoPeakTent κ` is globally `L`-Lipschitz, yet `sourceCornerMap κ (criticalTwoPeakTent κ)`
   fails to be globally injective, pinpointing the exact breakdown of bi-Lipschitz corner transport.
3. **Critical Single-Graph Three-Vertex Witness**: The single Lipschitz graph
   `y = (1 + √2) |x|` (whose slope `1 + √2 = (√2 - 1)⁻¹` is the Greene–Lobb critical slope for
   squares) already contains three vertices `(1, 1 + √2)`, `(2, 2(1 + √2))`, and `(-√2, 2 + √2)` of
   a nondegenerate positively oriented Euclidean square.
-/

noncomputable section

open scoped NNReal

namespace TruthMines.InscribedSquareRoughOverLipschitz

/-! ## Non-Lipschitz Upper-Branch Witness -/

/-- Upper branch with an infinite-slope square-root cusp at `x = 0⁺`:
`cuspUpperBranch f x = f x + √x * (1 - x)`. -/
def cuspUpperBranch (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  f x + Real.sqrt x * (1 - x)

theorem continuousOn_cuspUpperBranch {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1)) :
    ContinuousOn (cuspUpperBranch f) (Set.Icc 0 1) := by
  refine hf.add ?_
  exact (Real.continuous_sqrt.continuousOn).mul (continuousOn_const.sub continuousOn_id)

theorem cuspUpperBranch_endpoints {f : ℝ → ℝ} (hf0 : f 0 = 0) (hf1 : f 1 = 0) :
    cuspUpperBranch f 0 = 0 ∧ cuspUpperBranch f 1 = 0 := by
  constructor
  · simp [cuspUpperBranch, hf0]
  · simp [cuspUpperBranch, hf1]

theorem cuspUpperBranch_gt {f : ℝ → ℝ} {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    f x < cuspUpperBranch f x := by
  have hsqrt : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx.1
  have h1mx : 0 < 1 - x := sub_pos.mpr hx.2
  have hprod : 0 < Real.sqrt x * (1 - x) := mul_pos hsqrt h1mx
  dsimp [cuspUpperBranch]
  linarith

/-- The zero-base cusp upper branch `x ↦ √x * (1 - x)` is not `M`-Lipschitz on `[0, 1]` for any
`M : ℝ≥0`. -/
theorem not_lipschitzOnWith_cuspUpperBranch_zero (M : ℝ≥0) :
    ¬ LipschitzOnWith M (cuspUpperBranch (fun _ => 0)) (Set.Icc 0 1) := by
  intro hM
  set C : ℝ := (M : ℝ) + 1
  have hC_pos : 0 < C := by
    have hM_nn : 0 ≤ (M : ℝ) := NNReal.coe_nonneg M
    dsimp [C]
    linarith
  set x : ℝ := min (1 / 2 : ℝ) (1 / (4 * C ^ 2))
  have hx_pos : 0 < x := by
    refine lt_min (by norm_num) ?_
    positivity
  have hx_le_half : x ≤ 1 / 2 := min_le_left _ _
  have hx_le_bound : x ≤ 1 / (4 * C ^ 2) := min_le_right _ _
  have hx_mem : x ∈ Set.Icc 0 1 := ⟨le_of_lt hx_pos, by linarith⟩
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 1 := ⟨le_refl 0, zero_le_one⟩
  have hdist := hM.dist_le_mul x hx_mem 0 h0_mem
  have h0_val : cuspUpperBranch (fun _ => 0) 0 = 0 := by simp [cuspUpperBranch]
  have hx_val : cuspUpperBranch (fun _ => 0) x = Real.sqrt x * (1 - x) := by
    simp [cuspUpperBranch]
  have hx_nonneg : 0 ≤ Real.sqrt x * (1 - x) := by
    refine mul_nonneg (Real.sqrt_nonneg x) ?_
    linarith
  rw [Real.dist_eq, Real.dist_eq, h0_val, hx_val, sub_zero, sub_zero,
    abs_of_nonneg hx_nonneg, abs_of_pos hx_pos] at hdist
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  have hsqrt_sq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt (le_of_lt hx_pos)
  have hsqrt_le : Real.sqrt x ≤ 1 / (2 * C) := by
    have hsq_eq : (1 / (2 * C)) ^ 2 = 1 / (4 * C ^ 2) := by ring
    calc
      Real.sqrt x ≤ Real.sqrt (1 / (4 * C ^ 2)) := Real.sqrt_le_sqrt hx_le_bound
      _ = Real.sqrt ((1 / (2 * C)) ^ 2) := by rw [hsq_eq]
      _ = 1 / (2 * C) := Real.sqrt_sq (by positivity)
  have h1mx_ge : (1 / 2 : ℝ) ≤ 1 - x := by linarith
  have hmul_C : C * Real.sqrt x ≤ 1 / 2 := by
    have h1 : C * Real.sqrt x ≤ C * (1 / (2 * C)) :=
      mul_le_mul_of_nonneg_left hsqrt_le (le_of_lt hC_pos)
    have h2 : C * (1 / (2 * C)) = 1 / 2 := by
      field_simp [ne_of_gt hC_pos]
    linarith
  have hgt : (M : ℝ) * Real.sqrt x < 1 - x := by
    have hM_lt_C : (M : ℝ) < C := by
      dsimp [C]
      linarith
    have hM_mul : (M : ℝ) * Real.sqrt x < C * Real.sqrt x :=
      mul_lt_mul_of_pos_right hM_lt_C hsqrt_pos
    linarith
  have hmul_lt : (M : ℝ) * x < Real.sqrt x * (1 - x) := by
    calc
      (M : ℝ) * x = (M : ℝ) * (Real.sqrt x * Real.sqrt x) := by rw [hsqrt_sq]
      _ = Real.sqrt x * ((M : ℝ) * Real.sqrt x) := by ring
      _ < Real.sqrt x * (1 - x) := mul_lt_mul_of_pos_left hgt hsqrt_pos
  linarith

/-- More generally, for any `L`-Lipschitz lower branch `f` on `[0, 1]`, `cuspUpperBranch f` fails
to be `M`-Lipschitz on `[0, 1]` for every `M : ℝ≥0`. -/
theorem not_lipschitzOnWith_cuspUpperBranch {L : ℝ≥0} {f : ℝ → ℝ}
    (hf : LipschitzOnWith L f (Set.Icc 0 1)) (M : ℝ≥0) :
    ¬ LipschitzOnWith M (cuspUpperBranch f) (Set.Icc 0 1) := by
  intro hM
  apply not_lipschitzOnWith_cuspUpperBranch_zero (M + L)
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  have h1 := hM.dist_le_mul x hx y hy
  have h2 := hf.dist_le_mul x hx y hy
  have hdiff :
      cuspUpperBranch (fun _ => 0) x - cuspUpperBranch (fun _ => 0) y =
        (cuspUpperBranch f x - cuspUpperBranch f y) - (f x - f y) := by
    simp [cuspUpperBranch]
    ring
  rw [Real.dist_eq, hdiff]
  have htri :
      |(cuspUpperBranch f x - cuspUpperBranch f y) - (f x - f y)| ≤
        |cuspUpperBranch f x - cuspUpperBranch f y| + |f x - f y| := by
    calc
      |(cuspUpperBranch f x - cuspUpperBranch f y) - (f x - f y)|
          = |(cuspUpperBranch f x - cuspUpperBranch f y) + (-(f x - f y))| := by ring_nf
      _ ≤ |cuspUpperBranch f x - cuspUpperBranch f y| + |-(f x - f y)| := abs_add_le _ _
      _ = |cuspUpperBranch f x - cuspUpperBranch f y| + |f x - f y| := by rw [abs_neg]
  rw [Real.dist_eq] at h1 h2
  have hcoe : ((M + L : ℝ≥0) : ℝ) = (M : ℝ) + (L : ℝ) := NNReal.coe_add M L
  rw [hcoe]
  linarith

/-- **Non-Lipschitz Square Peg Witness**: Every `L`-Lipschitz lower branch `f ≥ 0` on `[0, 1]`
with `L < √2 - 1` and `f 0 = f 1 = 0`, paired with the non-Lipschitz upper branch
`cuspUpperBranch f`, yields a two-graph Jordan curve inscribing a nondegenerate positively
oriented Euclidean square. -/
theorem cuspUpperBranch_inscribes_square {L : ℝ≥0} {f : ℝ → ℝ}
    (hf_lip : LipschitzOnWith L f (Set.Icc 0 1))
    (hL_lt : (L : ℝ) < Real.sqrt 2 - 1)
    (hf0 : f 0 = 0) (hf1 : f 1 = 0)
    (hf_nonneg : ∀ x ∈ Set.Icc 0 1, 0 ≤ f x) :
    ∃ pBase pRight pTop pLeft : ℝ × ℝ,
      pBase ∈ OpenGraphArc 0 1 f ∧
      pRight ∈ OpenGraphArc 0 1 f ∧
      pTop ∈ OpenGraphArc 0 1 (cuspUpperBranch f) ∧
      pLeft ∈ OpenGraphArc 0 1 (cuspUpperBranch f) ∧
      pBase ∈ TwoGraphJordanCurve 0 1 f (cuspUpperBranch f) ∧
      pRight ∈ TwoGraphJordanCurve 0 1 f (cuspUpperBranch f) ∧
      pTop ∈ TwoGraphJordanCurve 0 1 f (cuspUpperBranch f) ∧
      pLeft ∈ TwoGraphJordanCurve 0 1 f (cuspUpperBranch f) ∧
      IsNondegeneratePositiveSquare pBase pRight pTop pLeft := by
  have hcont : ContinuousOn (cuspUpperBranch f) (Set.Icc 0 1) :=
    continuousOn_cuspUpperBranch hf_lip.continuousOn
  rcases cuspUpperBranch_endpoints hf0 hf1 with ⟨hg0, hg1⟩
  exact rough_over_lipschitz_inscribes_square zero_lt_one hf_lip hL_lt hf0 hf1 hf_nonneg
    hcont hg0 hg1 (fun _ hx => cuspUpperBranch_gt hx)

/-! ## Exact Critical-Slope Injectivity Breakdown -/

/-- Two-peak tent function with exact critical slope `s = √(1 + κ²) - κ` on `[0, 4]`:
peaks of height `s` at `x = 1` and `x = 3`, vanishing at `x = 0, 2, 4` and outside `[0, 4]`. -/
def criticalTwoPeakTent (κ : ℝ) (x : ℝ) : ℝ :=
  (Real.sqrt (1 + κ ^ 2) - κ) * max 0 (1 - |(|x - 2| - 1)|)

theorem criticalSlope_pos {κ : ℝ} (hκ : 0 < κ) :
    0 < Real.sqrt (1 + κ ^ 2) - κ := by
  have hsq : κ ^ 2 < 1 + κ ^ 2 := by linarith
  have hsqrt_gt : κ < Real.sqrt (1 + κ ^ 2) := by
    calc
      κ = Real.sqrt (κ ^ 2) := (Real.sqrt_sq (le_of_lt hκ)).symm
      _ < Real.sqrt (1 + κ ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg κ) hsq
  linarith

theorem criticalSlope_quadratic {κ : ℝ} (hκ : 0 < κ) :
    2 * κ * (Real.sqrt (1 + κ ^ 2) - κ) + (Real.sqrt (1 + κ ^ 2) - κ) ^ 2 = 1 := by
  set s : ℝ := Real.sqrt (1 + κ ^ 2) - κ
  have hs_add : s + κ = Real.sqrt (1 + κ ^ 2) := by
    dsimp [s]
    ring
  have hsq_nonneg : 0 ≤ 1 + κ ^ 2 := by positivity
  have hsq : (s + κ) ^ 2 = 1 + κ ^ 2 := by
    rw [hs_add, Real.sq_sqrt hsq_nonneg]
  linarith

/-- `criticalTwoPeakTent κ` is globally `L`-Lipschitz with `L = √(1 + κ²) - κ`. -/
theorem lipschitzWith_criticalTwoPeakTent {κ : ℝ} (hκ : 0 < κ) :
    LipschitzWith (⟨Real.sqrt (1 + κ ^ 2) - κ, le_of_lt (criticalSlope_pos hκ)⟩ : ℝ≥0)
      (criticalTwoPeakTent κ) := by
  set s : ℝ := Real.sqrt (1 + κ ^ 2) - κ
  have hs_nonneg : 0 ≤ s := le_of_lt (criticalSlope_pos hκ)
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  dsimp [criticalTwoPeakTent]
  rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg hs_nonneg]
  exact mul_le_mul_of_nonneg_left (by
  set ax : ℝ := |x - 2|
  set ay : ℝ := |y - 2|
  set bx : ℝ := |ax - 1|
  set by_ : ℝ := |ay - 1|
  have h1 : |ax - ay| ≤ |x - y| := by
    have heq : x - y = (x - 2) - (y - 2) := by ring
    rw [heq]
    exact abs_abs_sub_abs_le_abs_sub (x - 2) (y - 2)
  have h2 : |bx - by_| ≤ |ax - ay| := by
    have heq : ax - ay = (ax - 1) - (ay - 1) := by ring
    rw [heq]
    exact abs_abs_sub_abs_le_abs_sub (ax - 1) (ay - 1)
  have h3 : |max 0 (1 - bx) - max 0 (1 - by_)| ≤ |(1 - bx) - (1 - by_)| := by
    rcases le_total 0 (1 - bx) with hbx | hbx <;> rcases le_total 0 (1 - by_) with hby | hby
    · rw [max_eq_right hbx, max_eq_right hby]
    · rw [max_eq_right hbx, max_eq_left hby, sub_zero, abs_of_nonneg hbx,
        abs_of_nonneg (by linarith)]
      linarith
    · rw [max_eq_left hbx, max_eq_right hby, zero_sub, abs_neg, abs_of_nonneg hby,
        abs_of_nonpos (by linarith)]
      linarith
    · rw [max_eq_left hbx, max_eq_left hby, sub_self, abs_zero]
      exact abs_nonneg _
  have h4 : |(1 - bx) - (1 - by_)| = |bx - by_| := by
    have heq : (1 - bx) - (1 - by_) = -(bx - by_) := by ring
    rw [heq, abs_neg]
  linarith) hs_nonneg

/-- **Critical-Threshold Breakdown of Global Corner-Map Injectivity**: At the exact critical
Lipschitz constant `L = √(1 + κ²) - κ`, `sourceCornerMap κ (criticalTwoPeakTent κ)` fails to be
globally injective: the distinct pairs `(1, 2)` and `(1 + κ / (κ + s), 3)` map to the exact same
planar point. -/
theorem sourceCornerMap_not_injective_at_critical_threshold {κ : ℝ} (hκ : 0 < κ) :
    ∃ p₁ p₂ : ℝ × ℝ, p₁ ≠ p₂ ∧
      sourceCornerMap κ (criticalTwoPeakTent κ) p₁ =
        sourceCornerMap κ (criticalTwoPeakTent κ) p₂ := by
  set s : ℝ := Real.sqrt (1 + κ ^ 2) - κ
  have hs_pos : 0 < s := criticalSlope_pos hκ
  have hks_pos : 0 < κ + s := add_pos hκ hs_pos
  set δ : ℝ := κ / (κ + s)
  have hδ_pos : 0 < δ := div_pos hκ hks_pos
  have hδ_lt_one : δ < 1 := (div_lt_one hks_pos).mpr (by linarith)
  refine ⟨(1, 2), (1 + δ, 3), ?_, ?_⟩
  · intro heq
    have hsnd := congrArg Prod.snd heq
    dsimp at hsnd
    linarith
  · have ht1 : criticalTwoPeakTent κ 1 = s := by
      norm_num [criticalTwoPeakTent, s]
    have ht2 : criticalTwoPeakTent κ (1 + δ) = s * (1 - δ) := by
      have h1 : |1 + δ - 2| = 1 - δ := by
        rw [abs_of_nonpos (by linarith)]
        ring
      have h2 : |(1 - δ) - 1| = δ := by
        rw [sub_sub_cancel_left, abs_neg, abs_of_pos hδ_pos]
      have h3 : 0 ≤ 1 - δ := by linarith
      dsimp [criticalTwoPeakTent]
      rw [h1, h2, max_eq_right h3]
    have hu1 : criticalTwoPeakTent κ 2 = 0 := by
      simp [criticalTwoPeakTent]
    have hu2 : criticalTwoPeakTent κ 3 = s := by
      have h1 : |(3 : ℝ) - 2| = 1 := by norm_num
      simp [criticalTwoPeakTent, s, h1]
    have hδ_eq : δ * (κ + s) = κ := div_mul_cancel₀ κ (ne_of_gt hks_pos)
    have hquad : 2 * κ * s + s ^ 2 = 1 := criticalSlope_quadratic hκ
    dsimp [sourceCornerMap]
    rw [ht1, ht2, hu1, hu2]
    ext <;> dsimp
    · have hdiff :
          (1 + δ - κ * (s - s * (1 - δ))) - (1 - κ * (0 - s)) =
            δ * (1 - κ * s) - κ * s := by ring
      have hzero : δ * (1 - κ * s) - κ * s = 0 := by
        calc
          δ * (1 - κ * s) - κ * s
              = (δ * (κ + s) * (1 - κ * s) - κ * s * (κ + s)) / (κ + s) := by
            field_simp [ne_of_gt hks_pos]
          _ = (κ * (1 - κ * s) - κ * s * (κ + s)) / (κ + s) := by rw [hδ_eq]
          _ = (κ * (1 - (2 * κ * s + s ^ 2))) / (κ + s) := by ring
          _ = 0 := by rw [hquad]; ring
      linarith
    · have hdiff :
          (s * (1 - δ) + κ * (3 - (1 + δ))) - (s + κ * (2 - 1)) =
            κ - δ * (κ + s) := by ring
      rw [hδ_eq, sub_self] at hdiff
      linarith

/-! ## Critical Single-Graph Three-Vertex Square Witness -/

/-- At the Greene–Lobb critical slope `1 + √2 = (√2 - 1)⁻¹`, the single Lipschitz graph
`y = (1 + √2) |x|` already contains three vertices `(1, 1 + √2)`, `(2, 2(1 + √2))`, and
`(-√2, 2 + √2)` of a nondegenerate positively oriented Euclidean square. -/
theorem critical_single_graph_admits_three_square_vertices :
    ∃ pBase pRight pTop pLeft : ℝ × ℝ,
      pBase.2 = (1 + Real.sqrt 2) * |pBase.1| ∧
      pRight.2 = (1 + Real.sqrt 2) * |pRight.1| ∧
      pLeft.2 = (1 + Real.sqrt 2) * |pLeft.1| ∧
      IsNondegeneratePositiveSquare pBase pRight pTop pLeft := by
  set m : ℝ := 1 + Real.sqrt 2
  set pBase : ℝ × ℝ := (1, m)
  set pRight : ℝ × ℝ := (2, 2 * m)
  set pTop : ℝ × ℝ := (1 - Real.sqrt 2, 3 + 2 * Real.sqrt 2)
  set pLeft : ℝ × ℝ := (-Real.sqrt 2, 2 + Real.sqrt 2)
  refine ⟨pBase, pRight, pTop, pLeft, ?_, ?_, ?_, ?_⟩
  · simp [pBase, m]
  · simp [pRight, m]; ring
  · have hsqrt_pos : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    dsimp [pLeft, m]
    rw [abs_neg, abs_of_nonneg hsqrt_pos]
    nlinarith [hsq]
  · refine ⟨one_pos, ?_, ?_, ?_, ?_, ?_⟩
    · intro heq
      have hfst := congrArg Prod.fst heq
      dsimp [pBase, pRight] at hfst
      linarith
    · dsimp [pBase, pRight, pLeft, m]; ring
    · dsimp [pBase, pRight, pLeft, m]; ring
    · dsimp [pBase, pRight, pTop, m]; ring
    · dsimp [pBase, pRight, pTop, m]; ring

end TruthMines.InscribedSquareRoughOverLipschitz

end
