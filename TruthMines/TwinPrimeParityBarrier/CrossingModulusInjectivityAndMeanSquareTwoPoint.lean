module

public import TruthMines.TwinPrimeParityBarrier.TopBandMaynardIIAndWeightedDispersion

/-!
# Exact Two-Point Mean-Square Identity (Exponent Halving `23 → 23/2`), Crossing-Collar Modulus Injectivity, and Smooth-Part Divisor Bounds

This module establishes four unconditional structural advances on top of
`TopBandMaynardIIAndWeightedDispersion.lean`:

1. **Exact Two-Point Mean-Square Identity (`positiveShiftBoxFourthMoment_eq_twoPointSqSum`) &
   Halving of the Required Two-Point Log-Saving Exponent (`(1 + log N)^{-23} → (1 + log N)^{-23/2}`)**:
   In `TwoPointProgressionShiftAndSliceDuality.lean`, `positiveShiftBoxFourthMoment` was bounded via
   `L^∞`–`L^1` (`|S|^2 ≤ (2 ΔV / e) |S|`) by `positiveShiftTwoPointAbsSum`, which doubled the
   required logarithmic saving exponent on 2-point constant-shift `+ 2 * h` progression correlations
   to `23`. Here we define the pure 2-point progression mean-square `positiveShiftTwoPointSqSum` and
   prove the **exact algebraic identity** (`=`, zero error, zero 4-point terms)
   `positiveShiftBoxFourthMoment X₁ X₂ Y₁ Y₂ e = positiveShiftTwoPointSqSum X₁ X₂ Y₁ Y₂ e` for every
   odd `e`. Defining the global box-and-modulus weighted 2-point mean-square
   `weightedLongInnerTwoPointSqSum z E₀ N`, we prove:
   - `weightedLongInnerTwoPointSqSum_le_two_mul_twoPointSum` (strict logical weakening of
     `weightedLongInnerTwoPointSum`);
   - `eventually_subBV_typeIIBoxSum_le_of_weightedTwoPointSq` (unconditional Type-II off-diagonal
     dispersion bound directly in terms of `weightedLongInnerTwoPointSqSum`, without even needing an
     intermediate `positiveShiftRandomWalkDiag` split); and
   - `weightedLongInnerTwoPointSqSum_le_of_pointwise_twoPoint` +
     `eventually_weightedLongInnerTwoPointSqSum_le_of_expHalf23`, proving that relative 2-point
     saving `η₂(N) ≤ C_pt / (1 + log N)^{23/2}` (in particular `(1 + log N)^{-12}`, **cutting the
     exponent 23 in half**) drives the entire Type-II off-diagonal error below `ε₀ W`.

2. **Exact Injectivity of the Crossing-Collar Product Modulus `(d, q) ↦ d * q`
   (`maxPrimeFac_mul_prime_of_lt`, `regimeIICrossingPairs_mul_injective`)**:
   Every `(d, q) ∈ regimeIICrossingPairs z E₀` satisfies `maxPrimeFac (d * q) = q` and
   `(d * q) / maxPrimeFac (d * q) = d`, so the product modulus map `(d, q) ↦ d * q` is **1-to-1**
   onto `regimeIICrossingModuli z E₀ ⊆ Finset.Ioo E₀ (E₀ * z)`. Consequently, every short modulus
   `M = d * q < N^{37/100}` appears with **multiplicity 1** (zero multiplicity inflation), yielding
   unconditional harmonic and inverse-totient bounds `∑ 1/(d*q) ≤ 1 + log(E₀ * z)` and
   `∑ 1/φ(d*q) ≤ (1 + log(E₀ * z))^2`.

3. **Total-Smooth-Part Grouping & Divisor-Bounded Regime-II Weights (`N^{o(1)}` vs. `O(N^{0.10})`)**:
   Proves `oddHyperbolaRegimeII_eq_neg_regimeI_of_smoothPart_gt`,
   `abs_oddHyperbolaRegimeII_le_divisors_card_smoothPart` (`|oddHyperbolaRegimeII z E₀ k| ≤
   τ(smoothPart z k)` for all odd `k` and `1 ≤ E₀`), and `crossingCollarRoughPartSlice_eq_sum_smoothPart_gt`
   for `k ∈ {1, 2, 3}`.

4. **Upgraded Master Theorem & Half-Exponent `(1 + log N)^{-23/2}` Corollary**:
   `twinPrimeConjecture_of_twoPointMeanSquare_topBandMaynardII_and_roughPartSlices` and
   `twinPrimeConjecture_of_expHalf23_twoPoint_topBandMaynardII_and_roughPartSlices`.
-/

@[expose] public section

namespace TruthMines.TwinPrimeParityBarrier

open scoped BigOperators

/-! ### Part 1: Exact Two-Point Mean-Square Identity & Exponent-Halving Dispersion -/

/-- **Pure Two-Point Constant-Shift `+ 2 * h` Progression Mean-Square**:
Sums the squares of the 2-point constant-shift `+ 2 * h` arithmetic-progression correlations
`∑_{m ∈ dividedOutLinearizedProg e x h Y₁ Y₂} λ(m) * λ(m + 2 * h)` across positive shifts
`1 ≤ h ≤ (X₂ - X₁) / e` and `x ∈ (X₁, X₂ - h * e]` coprime to `e`. -/
noncomputable def positiveShiftTwoPointSqSum (X₁ X₂ Y₁ Y₂ e : ℕ) : ℝ :=
  2 * ∑ h ∈ Finset.Icc 1 ((X₂ - X₁) / e),
    ∑ x ∈ (Finset.Ioc X₁ (X₂ - h * e)).filter (fun x => Nat.Coprime x e),
      (∑ m ∈ dividedOutLinearizedProg e x h Y₁ Y₂,
        (liouvilleSign m : ℝ) * (liouvilleSign (m + 2 * h) : ℝ)) ^ 2

theorem positiveShiftTwoPointSqSum_nonneg (X₁ X₂ Y₁ Y₂ e : ℕ) :
    0 ≤ positiveShiftTwoPointSqSum X₁ X₂ Y₁ Y₂ e :=
  mul_nonneg zero_le_two
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- **Exact Algebraic Identity `positiveShiftBoxFourthMoment = positiveShiftTwoPointSqSum`**:
For every odd modulus `e` (`e % 2 = 1`) and arbitrary interval endpoints `X₁ X₂ Y₁ Y₂ : ℕ`, the
residue-averaged Type-II fourth moment equals the pure 2-point constant-shift `+ 2 * h` progression
mean-square identically (zero approximation error and zero 4-point correlations). -/
theorem positiveShiftBoxFourthMoment_eq_twoPointSqSum
    (X₁ X₂ Y₁ Y₂ : ℕ) {e : ℕ} (hodd : e % 2 = 1) :
    positiveShiftBoxFourthMoment X₁ X₂ Y₁ Y₂ e =
      positiveShiftTwoPointSqSum X₁ X₂ Y₁ Y₂ e := by
  have he : 1 ≤ e := by omega
  unfold positiveShiftBoxFourthMoment positiveShiftTwoPointSqSum
  congr 1
  refine Finset.sum_congr rfl fun h _ => ?_
  let X_set := Finset.Ioc X₁ (X₂ - h * e)
  have hcop_eq :
      (∑ x ∈ X_set,
        (∑ y ∈ (Finset.Ioc Y₁ Y₂).filter (fun y => e ∣ (x * y + 2)),
          (liouvilleSign ((x * y + 2) / e) : ℝ) *
            (liouvilleSign ((x * y + 2) / e + h * y) : ℝ)) ^ 2) =
      ∑ x ∈ X_set.filter (fun x => Nat.Coprime x e),
        (∑ y ∈ (Finset.Ioc Y₁ Y₂).filter (fun y => e ∣ (x * y + 2)),
          (liouvilleSign ((x * y + 2) / e) : ℝ) *
            (liouvilleSign ((x * y + 2) / e + h * y) : ℝ)) ^ 2 := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ X_set) fun x hx hnot => ?_
    have hnot_cop : ¬ Nat.Coprime x e := fun hc =>
      hnot (Finset.mem_filter.mpr ⟨hx, hc⟩)
    have hempty : (Finset.Ioc Y₁ Y₂).filter (fun y => e ∣ (x * y + 2)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro y _ hdvd
      exact hnot_cop (coprime_of_odd_of_dvd_mul_add_two hodd hdvd).1
    simp [hempty]
  rw [hcop_eq]
  refine Finset.sum_congr rfl fun x hx => ?_
  rcases Finset.mem_filter.mp hx with ⟨hx_ioc, _⟩
  have hx1 : 1 ≤ x := by have := (Finset.mem_Ioc.mp hx_ioc).1; omega
  rw [sum_dividedOut_liouville_eq_constShift_prog he hx1 h Y₁ Y₂]
  set S := ∑ m ∈ dividedOutLinearizedProg e x h Y₁ Y₂,
    (liouvilleSign m : ℝ) * (liouvilleSign (m + 2 * h) : ℝ)
  have hsign_sq : ((liouvilleSign x : ℝ) * (liouvilleSign (x + h * e) : ℝ)) ^ 2 = 1 := by
    rw [mul_pow, liouvilleSign_cast_sq, liouvilleSign_cast_sq, one_mul]
  rw [mul_pow, hsign_sq, one_mul]

/-- `positiveShiftTwoPointSqSum` is bounded by `(2 * (Y₂ - Y₁) / e) * positiveShiftTwoPointAbsSum`. -/
theorem positiveShiftTwoPointSqSum_le_twoPointAbsSum
    {X₁ X₂ Y₁ Y₂ e : ℕ} (hodd : e % 2 = 1) (heY : e ≤ Y₂ - Y₁) :
    positiveShiftTwoPointSqSum X₁ X₂ Y₁ Y₂ e ≤
      (2 * ((Y₂ - Y₁ : ℕ) : ℝ) / (e : ℝ)) * positiveShiftTwoPointAbsSum X₁ X₂ Y₁ Y₂ e := by
  rw [← positiveShiftBoxFourthMoment_eq_twoPointSqSum X₁ X₂ Y₁ Y₂ hodd]
  exact positiveShiftBoxFourthMoment_le_twoPointAbsSum hodd heY

/-- Quadratic saving transfer: if every 2-point constant-shift `+ 2 * h` progression sum satisfies
`|∑_{m ∈ P} λ(m) * λ(m + 2 * h)| ≤ η₂ * ((Y₂ - Y₁) / e)`, then `positiveShiftTwoPointSqSum` saves
`η₂ ^ 2` (`≤ 2 * η₂^2 * (ΔX)^2 * (ΔY)^2 / e^3`). -/
theorem positiveShiftTwoPointSqSum_le_of_pointwise
    {X₁ X₂ Y₁ Y₂ e : ℕ} (he : 1 ≤ e) {η₂ : ℝ}
    (hpt : ∀ h ∈ Finset.Icc 1 ((X₂ - X₁) / e),
      ∀ x ∈ (Finset.Ioc X₁ (X₂ - h * e)).filter (fun x => Nat.Coprime x e),
        |∑ m ∈ dividedOutLinearizedProg e x h Y₁ Y₂,
          (liouvilleSign m : ℝ) * (liouvilleSign (m + 2 * h) : ℝ)| ≤
          η₂ * (((Y₂ - Y₁ : ℕ) : ℝ) / (e : ℝ))) :
    positiveShiftTwoPointSqSum X₁ X₂ Y₁ Y₂ e ≤
      2 * η₂ ^ 2 *
        ((((X₂ - X₁ : ℕ) : ℝ) ^ 2 * ((Y₂ - Y₁ : ℕ) : ℝ) ^ 2) / (e : ℝ) ^ 3) := by
  have he_pos : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr he
  unfold positiveShiftTwoPointSqSum
  let B := (η₂ * (((Y₂ - Y₁ : ℕ) : ℝ) / (e : ℝ))) ^ 2
  have hB_nn : 0 ≤ B := sq_nonneg _
  have hinner : ∀ h ∈ Finset.Icc 1 ((X₂ - X₁) / e),
      (∑ x ∈ (Finset.Ioc X₁ (X₂ - h * e)).filter (fun x => Nat.Coprime x e),
        (∑ m ∈ dividedOutLinearizedProg e x h Y₁ Y₂,
          (liouvilleSign m : ℝ) * (liouvilleSign (m + 2 * h) : ℝ)) ^ 2) ≤
        ((X₂ - X₁ : ℕ) : ℝ) * B := by
    intro h hh
    calc
      _ ≤ ∑ _x ∈ (Finset.Ioc X₁ (X₂ - h * e)).filter (fun x => Nat.Coprime x e), B := by
            refine Finset.sum_le_sum fun x hx => ?_
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hpt h hh x hx) 2
      _ = (((Finset.Ioc X₁ (X₂ - h * e)).filter (fun x => Nat.Coprime x e)).card : ℝ) * B := by
            simp
      _ ≤ ((X₂ - X₁ : ℕ) : ℝ) * B := by
            refine mul_le_mul_of_nonneg_right ?_ hB_nn
            have hc1 : ((Finset.Ioc X₁ (X₂ - h * e)).filter (fun x => Nat.Coprime x e)).card ≤
                (Finset.Ioc X₁ (X₂ - h * e)).card := Finset.card_filter_le _ _
            have hc2 : (Finset.Ioc X₁ (X₂ - h * e)).card ≤ X₂ - X₁ := by
              rw [Nat.card_Ioc]; omega
            exact Nat.cast_le.mpr (hc1.trans hc2)
  have hsum_h :
      (∑ h ∈ Finset.Icc 1 ((X₂ - X₁) / e),
        ∑ x ∈ (Finset.Ioc X₁ (X₂ - h * e)).filter (fun x => Nat.Coprime x e),
          (∑ m ∈ dividedOutLinearizedProg e x h Y₁ Y₂,
            (liouvilleSign m : ℝ) * (liouvilleSign (m + 2 * h) : ℝ)) ^ 2) ≤
        (((X₂ - X₁) / e : ℕ) : ℝ) * (((X₂ - X₁ : ℕ) : ℝ) * B) := by
    calc
      _ ≤ ∑ _h ∈ Finset.Icc 1 ((X₂ - X₁) / e), (((X₂ - X₁ : ℕ) : ℝ) * B) :=
            Finset.sum_le_sum hinner
      _ = (((X₂ - X₁) / e : ℕ) : ℝ) * (((X₂ - X₁ : ℕ) : ℝ) * B) := by
            simp [Nat.card_Icc]
  have hdiv_r : (((X₂ - X₁) / e : ℕ) : ℝ) ≤ ((X₂ - X₁ : ℕ) : ℝ) / (e : ℝ) := by
    rw [le_div_iff₀ he_pos]
    exact_mod_cast Nat.div_mul_le_self (X₂ - X₁) e
  calc
    2 * ∑ h ∈ Finset.Icc 1 ((X₂ - X₁) / e),
        ∑ x ∈ (Finset.Ioc X₁ (X₂ - h * e)).filter (fun x => Nat.Coprime x e),
          (∑ m ∈ dividedOutLinearizedProg e x h Y₁ Y₂,
            (liouvilleSign m : ℝ) * (liouvilleSign (m + 2 * h) : ℝ)) ^ 2
        ≤ 2 * ((((X₂ - X₁) / e : ℕ) : ℝ) * (((X₂ - X₁ : ℕ) : ℝ) * B)) :=
          mul_le_mul_of_nonneg_left hsum_h zero_le_two
    _ ≤ 2 * ((((X₂ - X₁ : ℕ) : ℝ) / (e : ℝ)) * (((X₂ - X₁ : ℕ) : ℝ) * B)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hdiv_r (mul_nonneg (Nat.cast_nonneg _) hB_nn))
            zero_le_two
    _ = 2 * η₂ ^ 2 *
          ((((X₂ - X₁ : ℕ) : ℝ) ^ 2 * ((Y₂ - Y₁ : ℕ) : ℝ) ^ 2) / (e : ℝ) ^ 3) := by
          dsimp [B]; field_simp [he_pos.ne']

/-- **Global Box-and-Modulus Weighted Two-Point Mean-Square (`weightedLongInnerTwoPointSqSum`)**:
Sums `(e^2 / (ΔU_b * ΔV_b)) * positiveShiftTwoPointSqSum(b, e)` across all long-inner-sum boxes
`b ∈ subBVLongInnerFineBoxes N` (`U₂ ≤ V₂`) and odd `< z`-smooth squarefree moduli
`e ∈ smoothShortOddModuli z E₀`. -/
noncomputable def weightedLongInnerTwoPointSqSum (z E₀ N : ℕ) : ℝ :=
  ∑ b ∈ subBVLongInnerFineBoxes N,
    ∑ e ∈ smoothShortOddModuli z E₀,
      ((e : ℝ) ^ 2 /
        (((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
          ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ))) *
        positiveShiftTwoPointSqSum
          (concreteU₁ N b) (concreteU₂ N b) (concreteV₁ N b) (concreteV₂ N b) e

theorem weightedLongInnerTwoPointSqSum_nonneg (z E₀ N : ℕ) :
    0 ≤ weightedLongInnerTwoPointSqSum z E₀ N :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (by positivity) (positiveShiftTwoPointSqSum_nonneg _ _ _ _ _)

/-- **Strict Weakening Over `weightedLongInnerTwoPointSum`**:
Whenever every active box in `subBVLongInnerFineBoxes N` has width `E₀ ≤ V₂ - V₁` (which holds
eventually for `E₀ = R_scale (10/100) N` by `eventually_subBVFineBoxes_fine`),
`weightedLongInnerTwoPointSqSum z E₀ N ≤ 2 * weightedLongInnerTwoPointSum z E₀ N`. -/
theorem weightedLongInnerTwoPointSqSum_le_two_mul_twoPointSum
    {z E₀ N : ℕ}
    (hw : ∀ b ∈ subBVLongInnerFineBoxes N, E₀ ≤ concreteV₂ N b - concreteV₁ N b) :
    weightedLongInnerTwoPointSqSum z E₀ N ≤ 2 * weightedLongInnerTwoPointSum z E₀ N := by
  unfold weightedLongInnerTwoPointSqSum weightedLongInnerTwoPointSum
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun b hb => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun e he => ?_
  have hodd : e % 2 = 1 := odd_of_mem_smoothShortOddModuli he
  have he1 : 1 ≤ e := by omega
  have he_le_E₀ : e ≤ E₀ := by
    have hsub := smoothShortOddModuli_subset_shortOddModuli z E₀ he
    unfold shortOddModuli at hsub
    exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hsub).1).2
  have heV : e ≤ concreteV₂ N b - concreteV₁ N b := he_le_E₀.trans (hw b hb)
  have hV_pos : (0 : ℝ) < ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (he1.trans heV))
  have he_pos : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr he1
  have hsq_le := positiveShiftTwoPointSqSum_le_twoPointAbsSum
    (X₁ := concreteU₁ N b) (X₂ := concreteU₂ N b) hodd heV
  calc
    ((e : ℝ) ^ 2 /
        (((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
          ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ))) *
        positiveShiftTwoPointSqSum
          (concreteU₁ N b) (concreteU₂ N b) (concreteV₁ N b) (concreteV₂ N b) e
        ≤ ((e : ℝ) ^ 2 /
            (((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
              ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ))) *
            ((2 * ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) / (e : ℝ)) *
              positiveShiftTwoPointAbsSum
                (concreteU₁ N b) (concreteU₂ N b) (concreteV₁ N b) (concreteV₂ N b) e) :=
          mul_le_mul_of_nonneg_left hsq_le (by positivity)
    _ = 2 * (((e : ℝ) / ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ)) *
          positiveShiftTwoPointAbsSum
            (concreteU₁ N b) (concreteU₂ N b) (concreteV₁ N b) (concreteV₂ N b) e) := by
          field_simp [he_pos.ne', hV_pos.ne']

/-- **Unconditional Trivial Scale Calibration of `weightedLongInnerTwoPointSqSum`**:
Eventually for all `N`, `weightedLongInnerTwoPointSqSum ≤ 8 * N * (1 + log N)^2`. -/
theorem eventually_weightedLongInnerTwoPointSqSum_le_trivial :
    ∀ᶠ N : ℕ in Filter.atTop,
      let z := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
      let E₀ := R_scale (10 / 100) N
      weightedLongInnerTwoPointSqSum z E₀ N ≤ 8 * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 2 := by
  filter_upwards [eventually_subBVFineBoxes_fine,
    eventually_weightedLongInnerTwoPointSum_le_trivial] with N hfine htriv
  dsimp only at htriv ⊢
  have hw : ∀ b ∈ subBVLongInnerFineBoxes N,
      R_scale (10 / 100) N ≤ concreteV₂ N b - concreteV₁ N b := by
    intro b hb
    have hb_all : b ∈ subBVFineBoxes N := (Finset.mem_filter.mp hb).1
    exact (hfine b hb_all).2.2.2.2.2.2.2.2.2.1
  have hle := weightedLongInnerTwoPointSqSum_le_two_mul_twoPointSum
    (z := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊) hw
  linarith

/-- **Quadratic Saving Transfer to `weightedLongInnerTwoPointSqSum`**:
If every 2-point constant-shift `+ 2 * h` progression sum across `b ∈ subBVLongInnerFineBoxes N`
and `e ∈ smoothShortOddModuli z E₀` has relative saving `η₂`, then
`weightedLongInnerTwoPointSqSum z E₀ N ≤ 2 * η₂^2 * (∑_{b ∈ subBVFineBoxes N} ΔU_b * ΔV_b) * (1 + log E₀)`. -/
theorem weightedLongInnerTwoPointSqSum_le_of_pointwise_twoPoint
    {z E₀ N : ℕ} (hE₀ : 1 ≤ E₀) {η₂ : ℝ}
    (hpt : ∀ b ∈ subBVLongInnerFineBoxes N, ∀ e ∈ smoothShortOddModuli z E₀,
      ∀ h ∈ Finset.Icc 1 ((concreteU₂ N b - concreteU₁ N b) / e),
      ∀ x ∈ (Finset.Ioc (concreteU₁ N b) (concreteU₂ N b - h * e)).filter
          (fun x => Nat.Coprime x e),
        |∑ m ∈ dividedOutLinearizedProg e x h (concreteV₁ N b) (concreteV₂ N b),
          (liouvilleSign m : ℝ) * (liouvilleSign (m + 2 * h) : ℝ)| ≤
          η₂ * (((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) / (e : ℝ))) :
    weightedLongInnerTwoPointSqSum z E₀ N ≤
      2 * η₂ ^ 2 *
        (∑ b ∈ subBVFineBoxes N,
          ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
            ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) *
        (1 + Real.log (E₀ : ℝ)) := by
  unfold weightedLongInnerTwoPointSqSum
  have hsub_e : smoothShortOddModuli z E₀ ⊆ Finset.Icc 1 E₀ := by
    intro e he
    have hs := smoothShortOddModuli_subset_shortOddModuli z E₀ he
    unfold shortOddModuli at hs
    exact (Finset.mem_filter.mp hs).1
  have hharm : (∑ e ∈ smoothShortOddModuli z E₀, (1 : ℝ) / (e : ℝ)) ≤
      1 + Real.log (E₀ : ℝ) := by
    calc
      (∑ e ∈ smoothShortOddModuli z E₀, (1 : ℝ) / (e : ℝ))
          ≤ ∑ e ∈ Finset.Icc 1 E₀, (1 : ℝ) / (e : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_e fun _ _ _ => by positivity
      _ ≤ 1 + Real.log (E₀ : ℝ) := harmonicSum_Icc_le_one_add_log hE₀
  have hbox_le : ∀ b ∈ subBVLongInnerFineBoxes N,
      (∑ e ∈ smoothShortOddModuli z E₀,
        ((e : ℝ) ^ 2 /
          (((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
            ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ))) *
          positiveShiftTwoPointSqSum
            (concreteU₁ N b) (concreteU₂ N b) (concreteV₁ N b) (concreteV₂ N b) e) ≤
      2 * η₂ ^ 2 *
        (((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
          ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) *
        (1 + Real.log (E₀ : ℝ)) := by
    intro b hb
    let dU := ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ)
    let dV := ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)
    by_cases hdUV : dU * dV = 0
    · have hzero : ∀ e ∈ smoothShortOddModuli z E₀,
          ((e : ℝ) ^ 2 / (dU * dV)) *
            positiveShiftTwoPointSqSum
              (concreteU₁ N b) (concreteU₂ N b) (concreteV₁ N b) (concreteV₂ N b) e = 0 := by
        intro e _
        rw [hdUV, div_zero, zero_mul]
      change (∑ e ∈ smoothShortOddModuli z E₀,
        ((e : ℝ) ^ 2 / (dU * dV)) *
          positiveShiftTwoPointSqSum
            (concreteU₁ N b) (concreteU₂ N b) (concreteV₁ N b) (concreteV₂ N b) e) ≤
        2 * η₂ ^ 2 * (dU * dV) * (1 + Real.log (E₀ : ℝ))
      rw [Finset.sum_eq_zero hzero, hdUV, mul_zero, zero_mul]
    · have hdU_pos : 0 < dU := by
        rcases eq_or_lt_of_le (show (0 : ℝ) ≤ dU from Nat.cast_nonneg _) with h0 | hp
        · exfalso; apply hdUV; rw [← h0, zero_mul]
        · exact hp
      have hdV_pos : 0 < dV := by
        rcases eq_or_lt_of_le (show (0 : ℝ) ≤ dV from Nat.cast_nonneg _) with h0 | hp
        · exfalso; apply hdUV; rw [← h0, mul_zero]
        · exact hp
      calc
        (∑ e ∈ smoothShortOddModuli z E₀,
            ((e : ℝ) ^ 2 / (dU * dV)) *
              positiveShiftTwoPointSqSum
                (concreteU₁ N b) (concreteU₂ N b) (concreteV₁ N b) (concreteV₂ N b) e)
            ≤ ∑ e ∈ smoothShortOddModuli z E₀,
                ((e : ℝ) ^ 2 / (dU * dV)) *
                  (2 * η₂ ^ 2 * ((dU ^ 2 * dV ^ 2) / (e : ℝ) ^ 3)) := by
              refine Finset.sum_le_sum fun e he => ?_
              have hodd : e % 2 = 1 := odd_of_mem_smoothShortOddModuli he
              have he1 : 1 ≤ e := by omega
              exact mul_le_mul_of_nonneg_left
                (positiveShiftTwoPointSqSum_le_of_pointwise he1 (hpt b hb e he))
                (by positivity)
        _ = (2 * η₂ ^ 2 * (dU * dV)) * (∑ e ∈ smoothShortOddModuli z E₀, (1 : ℝ) / (e : ℝ)) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun e he => ?_
              have hodd : e % 2 = 1 := odd_of_mem_smoothShortOddModuli he
              have he_pos : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr (by omega)
              field_simp [he_pos.ne', hdU_pos.ne', hdV_pos.ne']
        _ ≤ 2 * η₂ ^ 2 * (dU * dV) * (1 + Real.log (E₀ : ℝ)) :=
              mul_le_mul_of_nonneg_left hharm (by positivity)
  calc
    (∑ b ∈ subBVLongInnerFineBoxes N,
        ∑ e ∈ smoothShortOddModuli z E₀,
          ((e : ℝ) ^ 2 /
            (((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
              ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ))) *
            positiveShiftTwoPointSqSum
              (concreteU₁ N b) (concreteU₂ N b) (concreteV₁ N b) (concreteV₂ N b) e)
        ≤ ∑ b ∈ subBVLongInnerFineBoxes N,
            2 * η₂ ^ 2 *
              (((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
                ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) *
              (1 + Real.log (E₀ : ℝ)) :=
          Finset.sum_le_sum hbox_le
    _ ≤ ∑ b ∈ subBVFineBoxes N,
          2 * η₂ ^ 2 *
            (((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
              ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) *
            (1 + Real.log (E₀ : ℝ)) := by
          have h1log_nn : (0 : ℝ) ≤ 1 + Real.log (E₀ : ℝ) :=
            add_nonneg zero_le_one (Real.log_nonneg (Nat.one_le_cast.mpr hE₀))
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => by positivity
    _ = 2 * η₂ ^ 2 *
          (∑ b ∈ subBVFineBoxes N,
            ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
              ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) *
          (1 + Real.log (E₀ : ℝ)) := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]

/-- **Exponent-Halving Bound (`(1 + log N)^{-23/2}` Two-Point Saving → `(1 + log N)^{-21}` Weighted Mean-Square)**:
If the 2-point constant-shift `+ 2 * h` progression saving satisfies
`0 ≤ η₂ N ≤ C_pt / (1 + log N) ^ (23 / 2 : ℝ)`, then its square satisfies
`2 * (η₂ N)^2 * (∑_{b ∈ subBVFineBoxes N} ΔU_b * ΔV_b) * (1 + log E₀) ≤
  (2 * C_pt^2) * N / (1 + log N)^21` eventually. -/
theorem eventually_weightedTwoPointSq_bound_of_expHalf23
    {C_pt : ℝ} (η₂ : ℕ → ℝ)
    (hη_nn : ∀ᶠ N : ℕ in Filter.atTop, 0 ≤ η₂ N)
    (hη_hi : ∀ᶠ N : ℕ in Filter.atTop,
      η₂ N ≤ C_pt / (1 + Real.log (N : ℝ)) ^ (23 / 2 : ℝ)) :
    ∀ᶠ N : ℕ in Filter.atTop,
      let E₀ := R_scale (10 / 100) N
      2 * (η₂ N) ^ 2 *
        (∑ b ∈ subBVFineBoxes N,
          ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
            ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) *
        (1 + Real.log (E₀ : ℝ)) ≤
      (2 * C_pt ^ 2) * (N : ℝ) / (1 + Real.log (N : ℝ)) ^ 21 := by
  filter_upwards [Filter.eventually_ge_atTop 2, hη_nn, hη_hi,
    eventually_subBVFineBoxes_mass] with N hN2 hnn hhi hmass
  dsimp only
  set E₀ := R_scale (10 / 100) N
  set L := 1 + Real.log (N : ℝ)
  have hN1_r : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hL_pos : (0 : ℝ) < L := by dsimp [L]; linarith [Real.log_nonneg hN1_r]
  have hE₀1 : 1 ≤ E₀ := one_le_R_scale (10 / 100) N
  have h1logE_nn : (0 : ℝ) ≤ 1 + Real.log (E₀ : ℝ) :=
    add_nonneg zero_le_one (Real.log_nonneg (Nat.one_le_cast.mpr hE₀1))
  have h1logE_le_L : 1 + Real.log (E₀ : ℝ) ≤ L := by
    have hE₀_le_N : (E₀ : ℝ) ≤ (N : ℝ) := by
      unfold E₀ R_scale
      have hfl : ((⌊(N : ℝ) ^ (10 / 100 : ℝ)⌋₊ : ℕ) : ℝ) ≤ (N : ℝ) :=
        (Nat.floor_le (by positivity)).trans
          ((Real.rpow_le_rpow_of_exponent_le hN1_r (by norm_num)).trans_eq (Real.rpow_one _))
      push_cast; exact max_le hN1_r hfl
    have := Real.log_le_log (Nat.cast_pos.mpr hE₀1) hE₀_le_N
    dsimp [L]; linarith
  have hm1 :
      (∑ b ∈ subBVFineBoxes N,
        ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
          ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) ≤ (N : ℝ) * L := by
    have h1 : (1 : ℝ) * (N : ℝ) * L ^ 1 = (N : ℝ) * L := by ring
    dsimp [L] at h1
    linarith only [hmass, h1]
  have hsq_η : (η₂ N) ^ 2 ≤ C_pt ^ 2 / L ^ 23 := by
    have hrpow_sq : (L ^ (23 / 2 : ℝ)) ^ 2 = L ^ 23 := by
      rw [← Real.rpow_natCast (L ^ (23 / 2 : ℝ)) 2, ← Real.rpow_mul hL_pos.le]
      norm_num
    calc
      (η₂ N) ^ 2 ≤ (C_pt / L ^ (23 / 2 : ℝ)) ^ 2 := pow_le_pow_left₀ hnn hhi 2
      _ = C_pt ^ 2 / (L ^ (23 / 2 : ℝ)) ^ 2 := div_pow _ _ 2
      _ = C_pt ^ 2 / L ^ 23 := by rw [hrpow_sq]
  have harea_log :
      (∑ b ∈ subBVFineBoxes N,
        ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
          ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) *
        (1 + Real.log (E₀ : ℝ)) ≤ (N : ℝ) * L ^ 2 := by
    calc
      _ ≤ ((N : ℝ) * L) * L := mul_le_mul hm1 h1logE_le_L h1logE_nn (by positivity)
      _ = (N : ℝ) * L ^ 2 := by ring
  calc
    2 * (η₂ N) ^ 2 *
        (∑ b ∈ subBVFineBoxes N,
          ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
            ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) *
        (1 + Real.log (E₀ : ℝ))
        = 2 * (η₂ N) ^ 2 *
            ((∑ b ∈ subBVFineBoxes N,
              ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
                ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) *
              (1 + Real.log (E₀ : ℝ))) := by ring
    _ ≤ 2 * (C_pt ^ 2 / L ^ 23) * ((N : ℝ) * L ^ 2) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hsq_η zero_le_two)
            harea_log (mul_nonneg (Finset.sum_nonneg fun _ _ => by positivity) h1logE_nn)
            (by positivity)
    _ = (2 * C_pt ^ 2) * (N : ℝ) / L ^ 21 := by
          have : L ^ 23 = L ^ 21 * L ^ 2 := by ring
          rw [this]; field_simp [hL_pos.ne']

/-- Opaque local 2-point mean-square ratio on box `b'` and modulus `e`. -/
private noncomputable def subBVLocalTwoPtSqRatio (N b' e : ℕ) : ℝ :=
  ((e : ℝ) ^ 3 *
    positiveShiftTwoPointSqSum
      (concreteU₁ N b') (concreteU₂ N b') (concreteV₁ N b') (concreteV₂ N b') e) /
    (((concreteU₂ N b' - concreteU₁ N b' : ℕ) : ℝ) ^ 2 *
      ((concreteV₂ N b' - concreteV₁ N b' : ℕ) : ℝ) ^ 2)

private lemma subBVLocalTwoPtSqRatio_nonneg (N b' e : ℕ) :
    0 ≤ subBVLocalTwoPtSqRatio N b' e := by
  unfold subBVLocalTwoPtSqRatio
  exact div_nonneg (mul_nonneg (by positivity) (positiveShiftTwoPointSqSum_nonneg _ _ _ _ _))
    (by positivity)

/-- Opaque local fourth-moment ratio on arbitrary box `b ∈ subBVFineBoxes N` and modulus `e`. -/
private noncomputable def subBVLocalFourthSqRatio (N b e : ℕ) : ℝ :=
  (if concreteU₂ N b ≤ concreteV₂ N b then subBVLocalTwoPtSqRatio N b e else 0) +
  (if concreteV₂ N b ≤ concreteU₂ N b then subBVLocalTwoPtSqRatio N (swapBoxIdx b) e else 0) +
  1 / (1 + Real.log (N : ℝ)) ^ 59

private lemma eventually_subBV_localFourthSqRatio_perBox :
    ∀ᶠ N : ℕ in Filter.atTop,
      let z := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
      let E₀ := R_scale (10 / 100) N
      (∀ b ∈ subBVFineBoxes N, ∀ e ∈ smoothShortOddModuli z E₀,
        0 ≤ subBVLocalFourthSqRatio N b e) ∧
      (∀ b ∈ subBVFineBoxes N, ∀ e ∈ smoothShortOddModuli z E₀,
        (∑ a ∈ unitResiduesMod e,
          fourthMomentProgressionOffDiag
            (residueFiber (Finset.Ioc (concreteU₁ N b) (concreteU₂ N b)) e a)
            (residueFiber (Finset.Ioc (concreteV₁ N b) (concreteV₂ N b)) e (partnerModTwo e a))) ≤
        subBVLocalFourthSqRatio N b e *
          (((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) ^ 2 *
            ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) ^ 2) / (e : ℝ) ^ 3) := by
  filter_upwards [Filter.eventually_ge_atTop 3,
    eventually_subBVFineBoxes_fine,
    eventually_four_mul_R_scale_10_mul_log59_le_min_subBV_width,
    eventually_fineSubdivExp_le_subBVCutoffExp]
    with N hN3 hfine h4E_min hsub_le
  dsimp only
  set z := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
  set E₀ := R_scale (10 / 100) N
  set L := 1 + Real.log (N : ℝ)
  have hN1_r : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hL_pos : (0 : ℝ) < L := by dsimp [L]; linarith [Real.log_nonneg hN1_r]
  have hsq_nn : ∀ b' e, 0 ≤ subBVLocalTwoPtSqRatio N b' e := subBVLocalTwoPtSqRatio_nonneg N
  refine ⟨?_, ?_⟩
  · intro b _ e _
    unfold subBVLocalFourthSqRatio
    have h1 : 0 ≤ if concreteU₂ N b ≤ concreteV₂ N b then subBVLocalTwoPtSqRatio N b e else 0 := by
      split_ifs <;> [exact hsq_nn b e; exact le_rfl]
    have h2 : 0 ≤ if concreteV₂ N b ≤ concreteU₂ N b then
        subBVLocalTwoPtSqRatio N (swapBoxIdx b) e else 0 := by
      split_ifs <;> [exact hsq_nn (swapBoxIdx b) e; exact le_rfl]
    have h3 : (0 : ℝ) ≤ 1 / (1 + Real.log (N : ℝ)) ^ 59 := by dsimp [L] at hL_pos; positivity
    linarith
  · intro b hb e he
    have hodd : e % 2 = 1 := odd_of_mem_smoothShortOddModuli he
    have he1 : 1 ≤ e := by omega
    have he_pos : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr he1
    have he_le_E₀ : e ≤ E₀ := by
      have hsub := smoothShortOddModuli_subset_shortOddModuli z E₀ he
      unfold shortOddModuli at hsub
      exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hsub).1).2
    rcases hfine b hb with ⟨hU1_1, _, _, _, hV1_1, _, _, _, _, hEV, _, _⟩
    have hb_sw : swapBoxIdx b ∈ subBVFineBoxes N := swapBoxIdx_mem_subBVFineBoxes hb
    have hEU : E₀ ≤ concreteU₂ N b - concreteU₁ N b := by
      have hsw_EV := (hfine (swapBoxIdx b) hb_sw).2.2.2.2.2.2.2.2.2.1
      rwa [concreteV₂_swapBoxIdx, concreteV₁_swapBoxIdx] at hsw_EV
    have heU : e ≤ concreteU₂ N b - concreteU₁ N b := he_le_E₀.trans hEU
    have heV : e ≤ concreteV₂ N b - concreteV₁ N b := he_le_E₀.trans hEV
    have hdU_pos : (0 : ℝ) < ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (he1.trans heU))
    have hdV_pos : (0 : ℝ) < ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (he1.trans heV))
    let η_base :=
      (if concreteU₂ N b ≤ concreteV₂ N b then subBVLocalTwoPtSqRatio N b e else 0) +
      (if concreteV₂ N b ≤ concreteU₂ N b then subBVLocalTwoPtSqRatio N (swapBoxIdx b) e else 0)
    have hstep1 :
        (∑ a ∈ unitResiduesMod e,
          fourthMomentProgressionOffDiag
            (residueFiber (Finset.Ioc (concreteU₁ N b) (concreteU₂ N b)) e a)
            (residueFiber (Finset.Ioc (concreteV₁ N b) (concreteV₂ N b)) e (partnerModTwo e a))) ≤
        (η_base + (4 * (e : ℝ)) / ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) *
          (((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) ^ 2 *
            ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) ^ 2) / (e : ℝ) ^ 3 := by
      refine residueAvg_le_of_longInnerSide_positiveShift hodd hU1_1 hV1_1 heU heV ⟨?_, ?_⟩
      · intro hUV
        rw [positiveShiftBoxFourthMoment_eq_twoPointSqSum _ _ _ _ hodd]
        have hex : subBVLocalTwoPtSqRatio N b e *
            ((((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) ^ 2 *
              ((concreteV₂ N b - concreteV₁ N b : ℕ) ^ 2)) / (e : ℝ) ^ 3) =
            positiveShiftTwoPointSqSum
              (concreteU₁ N b) (concreteU₂ N b) (concreteV₁ N b) (concreteV₂ N b) e := by
          unfold subBVLocalTwoPtSqRatio
          field_simp [he_pos.ne', hdU_pos.ne', hdV_pos.ne']
        have hη_ge : subBVLocalTwoPtSqRatio N b e ≤ η_base := by
          dsimp [η_base]
          simp only [hUV, ↓reduceIte]
          have : 0 ≤ if concreteV₂ N b ≤ concreteU₂ N b then
              subBVLocalTwoPtSqRatio N (swapBoxIdx b) e else 0 := by
            split_ifs <;> [exact hsq_nn _ _; exact le_rfl]
          linarith
        calc
          positiveShiftTwoPointSqSum
              (concreteU₁ N b) (concreteU₂ N b) (concreteV₁ N b) (concreteV₂ N b) e
              = subBVLocalTwoPtSqRatio N b e *
                  ((((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) ^ 2 *
                    ((concreteV₂ N b - concreteV₁ N b : ℕ) ^ 2)) / (e : ℝ) ^ 3) := hex.symm
          _ ≤ η_base *
                ((((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) ^ 2 *
                  ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) ^ 2) / (e : ℝ) ^ 3) := by
                exact mul_le_mul_of_nonneg_right hη_ge (by positivity)
          _ = η_base *
                (((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) ^ 2 *
                  ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) ^ 2) / (e : ℝ) ^ 3 :=
                (mul_div_assoc _ _ _).symm
      · intro hVU
        rw [positiveShiftBoxFourthMoment_eq_twoPointSqSum _ _ _ _ hodd]
        have hex : subBVLocalTwoPtSqRatio N (swapBoxIdx b) e *
            ((((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) ^ 2 *
              ((concreteU₂ N b - concreteU₁ N b : ℕ) ^ 2)) / (e : ℝ) ^ 3) =
            positiveShiftTwoPointSqSum
              (concreteV₁ N b) (concreteV₂ N b) (concreteU₁ N b) (concreteU₂ N b) e := by
          unfold subBVLocalTwoPtSqRatio
          rw [concreteU₁_swapBoxIdx, concreteU₂_swapBoxIdx,
            concreteV₁_swapBoxIdx, concreteV₂_swapBoxIdx]
          field_simp [he_pos.ne', hdU_pos.ne', hdV_pos.ne']
        have hη_ge : subBVLocalTwoPtSqRatio N (swapBoxIdx b) e ≤ η_base := by
          dsimp [η_base]
          simp only [hVU, ↓reduceIte]
          have : 0 ≤ if concreteU₂ N b ≤ concreteV₂ N b then
              subBVLocalTwoPtSqRatio N b e else 0 := by
            split_ifs <;> [exact hsq_nn _ _; exact le_rfl]
          linarith
        calc
          positiveShiftTwoPointSqSum
              (concreteV₁ N b) (concreteV₂ N b) (concreteU₁ N b) (concreteU₂ N b) e
              = subBVLocalTwoPtSqRatio N (swapBoxIdx b) e *
                  ((((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) ^ 2 *
                    ((concreteU₂ N b - concreteU₁ N b : ℕ) ^ 2)) / (e : ℝ) ^ 3) := hex.symm
          _ ≤ η_base *
                ((((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) ^ 2 *
                  ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) ^ 2) / (e : ℝ) ^ 3) := by
                exact mul_le_mul_of_nonneg_right hη_ge (by positivity)
          _ = η_base *
                (((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) ^ 2 *
                  ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) ^ 2) / (e : ℝ) ^ 3 :=
                (mul_div_assoc _ _ _).symm
    -- Bound `(4 * e) / (V₂ - V₁) ≤ 1 / L^59`:
    rcases mem_subBVFineBoxes_unpack hb with
      ⟨ℓ_u, i_u, ℓ_v, i_v, hb_eq, _, _, hℓv_mem, _, _, _⟩
    have hℓv_lo : subBVCutoffExp N ≤ ℓ_v := (Finset.mem_Icc.mp hℓv_mem).1
    have hV_width : concreteV₂ N b - concreteV₁ N b = 2 ^ (ℓ_v - fineSubdivExp N) := by
      unfold concreteV₂ concreteV₁
      rw [hb_eq, decodeBoxIdx_encodeBoxIdx]
      exact dyadSubHi_sub_dyadSubLo _ _ _
    have hmin_le : 2 ^ (subBVCutoffExp N - fineSubdivExp N) ≤
        concreteV₂ N b - concreteV₁ N b := by
      rw [hV_width]
      exact Nat.pow_le_pow_right (by norm_num) (Nat.sub_le_sub_right hℓv_lo _)
    have h4e_le : 4 * (e : ℝ) * L ^ 59 ≤ ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) := by
      have he_r : (e : ℝ) ≤ (E₀ : ℝ) := Nat.cast_le.mpr he_le_E₀
      calc
        4 * (e : ℝ) * L ^ 59 ≤ 4 * (E₀ : ℝ) * L ^ 59 := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he_r (by norm_num))
            (by positivity)
        _ ≤ ((2 ^ (subBVCutoffExp N - fineSubdivExp N) : ℕ) : ℝ) := by
          simpa [E₀, L] using h4E_min
        _ ≤ ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) := Nat.cast_le.mpr hmin_le
    have hratio_le : (4 * (e : ℝ)) / ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) ≤ 1 / L ^ 59 := by
      rw [div_le_div_iff₀ hdV_pos (pow_pos hL_pos 59), one_mul]
      exact h4e_le
    have hmass_nn : (0 : ℝ) ≤ (((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) ^ 2 *
        ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) ^ 2) / (e : ℝ) ^ 3 := by positivity
    calc
      (∑ a ∈ unitResiduesMod e,
        fourthMomentProgressionOffDiag
          (residueFiber (Finset.Ioc (concreteU₁ N b) (concreteU₂ N b)) e a)
          (residueFiber (Finset.Ioc (concreteV₁ N b) (concreteV₂ N b)) e (partnerModTwo e a)))
          ≤ (η_base + (4 * (e : ℝ)) / ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) *
              ((((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) ^ 2 *
                ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) ^ 2) / (e : ℝ) ^ 3) := by
            simpa only [mul_div_assoc] using hstep1
      _ ≤ subBVLocalFourthSqRatio N b e *
            ((((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) ^ 2 *
              ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) ^ 2) / (e : ℝ) ^ 3) := by
            refine mul_le_mul_of_nonneg_right ?_ hmass_nn
            unfold subBVLocalFourthSqRatio
            dsimp [η_base, L] at hratio_le ⊢
            linarith only [hratio_le]
      _ = subBVLocalFourthSqRatio N b e *
            (((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) ^ 2 *
              ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) ^ 2) / (e : ℝ) ^ 3 :=
            (mul_div_assoc _ _ _).symm

/-- **Unconditional Sub-BV Type-II Dispersion Bound Directly in Terms of `weightedLongInnerTwoPointSqSum`**:
Without any unproved analytic hypothesis on `liouvilleSign` (and with zero 4-point correlations and
zero `L^∞`–`L^1` loss), eventually for all `N`, `|vaughanTypeIISmoothBoxFiberSum|` is bounded by its
Type-II diagonal plus
`4 * N^{3/4} * (1 + log N)^3 * (2 * weightedLongInnerTwoPointSqSum + N / (1 + log N)^21)^{1/4}`. -/
theorem eventually_subBV_typeIIBoxSum_le_of_weightedTwoPointSq :
    ∀ᶠ N : ℕ in Filter.atTop,
      let z := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
      let E₀ := R_scale (10 / 100) N
      let L := 1 + Real.log (N : ℝ)
      |vaughanTypeIISmoothBoxFiberSum z E₀ (subBVCutoff N) (subBVCutoff N) (subBVFineBoxes N)
        (concreteU₁ N) (concreteU₂ N) (concreteV₁ N) (concreteV₂ N)| ≤
        (∑ b ∈ subBVFineBoxes N,
          4 * Real.sqrt (E₀ : ℝ) * ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) *
            Real.sqrt ((concreteU₂ N b : ℝ) * (1 + Real.log (concreteU₂ N b : ℝ)) ^ 3)) +
        4 * Real.sqrt (N : ℝ) * Real.sqrt (Real.sqrt (N : ℝ)) * L ^ 3 *
          Real.sqrt (Real.sqrt
            (2 * weightedLongInnerTwoPointSqSum z E₀ N + (N : ℝ) / L ^ 21)) := by
  filter_upwards [Filter.eventually_ge_atTop 3,
    eventually_subBV_localFourthSqRatio_perBox,
    eventually_subBVFineBoxes_tiling,
    eventually_subBVFineBoxes_mass,
    eventually_subBVFineBoxes_fine]
    with N hN3 ⟨hη_nn, havg_loc⟩ ⟨hbox_sub, hbox_disj⟩ hmass hfine
  dsimp only
  set z := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
  set E₀ := R_scale (10 / 100) N
  set L := 1 + Real.log (N : ℝ)
  have hN1 : 1 ≤ N := by omega
  have hN1_r : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN1
  have hE₀1 : 1 ≤ E₀ := one_le_R_scale (10 / 100) N
  have hL_ge1 : (1 : ℝ) ≤ L := by dsimp [L]; linarith [Real.log_nonneg hN1_r]
  have hL_pos : (0 : ℝ) < L := lt_of_lt_of_le zero_lt_one hL_ge1
  have h1logE_le_L : 1 + Real.log (E₀ : ℝ) ≤ L := by
    have hE₀_le_N : (E₀ : ℝ) ≤ (N : ℝ) := by
      unfold E₀ R_scale
      have hfl : ((⌊(N : ℝ) ^ (10 / 100 : ℝ)⌋₊ : ℕ) : ℝ) ≤ (N : ℝ) :=
        (Nat.floor_le (by positivity)).trans
          ((Real.rpow_le_rpow_of_exponent_le hN1_r (by norm_num)).trans_eq (Real.rpow_one _))
      push_cast; exact max_le hN1_r hfl
    have := Real.log_le_log (Nat.cast_pos.mpr hE₀1) hE₀_le_N
    dsimp [L]; linarith
  have hsq_nn : ∀ b' e, 0 ≤ subBVLocalTwoPtSqRatio N b' e := subBVLocalTwoPtSqRatio_nonneg N
  have hbox_cond : ∀ b ∈ subBVFineBoxes N,
      1 ≤ concreteU₂ N b ∧ 2 ≤ concreteV₂ N b ∧
        concreteV₁ N b ≤ concreteV₂ N b ∧ E₀ ≤ concreteV₂ N b - concreteV₁ N b := by
    intro b hb
    rcases hfine b hb with ⟨h1, h12, _, _, _, hV2, hV12, _, _, hEV, _, _⟩
    exact ⟨h1.trans h12, hV2, hV12, hEV⟩
  have hmain_disp := abs_vaughanTypeIISmoothBoxFiberSum_le_of_weightedFourthMoment
    (subBVFineBoxes N) (z := z) (E₀ := E₀) (U₀ := subBVCutoff N) (V₀ := subBVCutoff N)
    (D := z) (N := N) hN1 hE₀1 (concreteU₁ N) (concreteU₂ N) (concreteV₁ N) (concreteV₂ N)
    hbox_sub hbox_disj hbox_cond (subBVLocalFourthSqRatio N) hη_nn havg_loc
  have hsum_η_le :
      (∑ b ∈ subBVFineBoxes N, ∑ e ∈ smoothShortOddModuli z E₀,
        subBVLocalFourthSqRatio N b e *
          ((((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
            ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) / (e : ℝ))) ≤
        2 * weightedLongInnerTwoPointSqSum z E₀ N + (N : ℝ) / L ^ 21 := by
    let B_long := subBVLongInnerFineBoxes N
    let B_rev := (subBVFineBoxes N).filter fun b => concreteV₂ N b ≤ concreteU₂ N b
    let term (b' : ℕ) : ℝ :=
      ∑ e ∈ smoothShortOddModuli z E₀,
        subBVLocalTwoPtSqRatio N b' e *
          ((((concreteU₂ N b' - concreteU₁ N b' : ℕ) : ℝ) *
            ((concreteV₂ N b' - concreteV₁ N b' : ℕ) : ℝ)) / (e : ℝ))
    have hterm_nn : ∀ b', 0 ≤ term b' := fun b' =>
      Finset.sum_nonneg fun e _ => mul_nonneg (hsq_nn b' e) (by positivity)
    have hsplit_sum :
        (∑ b ∈ subBVFineBoxes N, ∑ e ∈ smoothShortOddModuli z E₀,
          subBVLocalFourthSqRatio N b e *
            ((((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
              ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) / (e : ℝ))) =
        (∑ b ∈ B_long, term b) +
        (∑ b ∈ B_rev, term (swapBoxIdx b)) +
        (1 / L ^ 59) *
          (∑ b ∈ subBVFineBoxes N, ∑ e ∈ smoothShortOddModuli z E₀,
            ((((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
              ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) / (e : ℝ))) := by
      have hbox_pt : ∀ b ∈ subBVFineBoxes N,
          (∑ e ∈ smoothShortOddModuli z E₀,
            subBVLocalFourthSqRatio N b e *
              ((((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
                ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) / (e : ℝ))) =
          (if concreteU₂ N b ≤ concreteV₂ N b then term b else 0) +
          (if concreteV₂ N b ≤ concreteU₂ N b then term (swapBoxIdx b) else 0) +
          (1 / L ^ 59) *
            (∑ e ∈ smoothShortOddModuli z E₀,
              ((((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
                ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) / (e : ℝ))) := by
        intro b _
        unfold subBVLocalFourthSqRatio
        have hL_eq : 1 + Real.log (N : ℝ) = L := rfl
        rw [hL_eq]
        simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
        have hleft :
            (∑ e ∈ smoothShortOddModuli z E₀,
              (if concreteU₂ N b ≤ concreteV₂ N b then subBVLocalTwoPtSqRatio N b e else 0) *
                ((((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
                  ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) / (e : ℝ))) =
            if concreteU₂ N b ≤ concreteV₂ N b then term b else 0 := by
          by_cases hUV : concreteU₂ N b ≤ concreteV₂ N b <;> simp [hUV, term]
        have hmid :
            (∑ e ∈ smoothShortOddModuli z E₀,
              (if concreteV₂ N b ≤ concreteU₂ N b then
                  subBVLocalTwoPtSqRatio N (swapBoxIdx b) e else 0) *
                ((((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
                  ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) / (e : ℝ))) =
            if concreteV₂ N b ≤ concreteU₂ N b then term (swapBoxIdx b) else 0 := by
          by_cases hVU : concreteV₂ N b ≤ concreteU₂ N b
          · simp only [hVU, ↓reduceIte, term,
              concreteU₁_swapBoxIdx, concreteU₂_swapBoxIdx,
              concreteV₁_swapBoxIdx, concreteV₂_swapBoxIdx]
            refine Finset.sum_congr rfl fun e _ => ?_
            ring
          · simp [hVU]
        rw [hleft, hmid]
      rw [Finset.sum_congr rfl hbox_pt, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum]
      have hB_long_eq :
          (∑ b ∈ subBVFineBoxes N,
            if concreteU₂ N b ≤ concreteV₂ N b then term b else 0) =
          ∑ b ∈ B_long, term b := by
        rw [← Finset.sum_filter]; rfl
      have hB_rev_eq :
          (∑ b ∈ subBVFineBoxes N,
            if concreteV₂ N b ≤ concreteU₂ N b then term (swapBoxIdx b) else 0) =
          ∑ b ∈ B_rev, term (swapBoxIdx b) := by
        rw [← Finset.sum_filter]
      rw [hB_long_eq, hB_rev_eq]
    have hrev_le : (∑ b ∈ B_rev, term (swapBoxIdx b)) ≤ ∑ b' ∈ B_long, term b' := by
      have hinj : Set.InjOn swapBoxIdx (B_rev : Set ℕ) := by
        intro b₁ hb₁ b₂ hb₂ heq
        have hb₁_all : b₁ ∈ subBVFineBoxes N := (Finset.mem_filter.mp hb₁).1
        have hb₂_all : b₂ ∈ subBVFineBoxes N := (Finset.mem_filter.mp hb₂).1
        have := congrArg swapBoxIdx heq
        rwa [swapBoxIdx_invol_of_mem_subBVFineBoxes hb₁_all,
          swapBoxIdx_invol_of_mem_subBVFineBoxes hb₂_all] at this
      have himg_sub : B_rev.image swapBoxIdx ⊆ B_long := by
        intro b' hb'
        rcases Finset.mem_image.mp hb' with ⟨b, hb, rfl⟩
        rcases Finset.mem_filter.mp hb with ⟨hb_all, hVU⟩
        refine Finset.mem_filter.mpr ⟨swapBoxIdx_mem_subBVFineBoxes hb_all, ?_⟩
        rwa [concreteU₂_swapBoxIdx, concreteV₂_swapBoxIdx]
      rw [← Finset.sum_image hinj]
      exact Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun b' _ _ => hterm_nn b'
    have hlong_eq : (∑ b ∈ B_long, term b) = weightedLongInnerTwoPointSqSum z E₀ N := by
      unfold weightedLongInnerTwoPointSqSum
      refine Finset.sum_congr rfl fun b hb => ?_
      have hb_all : b ∈ subBVFineBoxes N := (Finset.mem_filter.mp hb).1
      rcases hfine b hb_all with ⟨_, _, _, _, _, _, _, _, _, hEV, _, _⟩
      have hb_sw := swapBoxIdx_mem_subBVFineBoxes hb_all
      have hEU : E₀ ≤ concreteU₂ N b - concreteU₁ N b := by
        have hsw_EV := (hfine (swapBoxIdx b) hb_sw).2.2.2.2.2.2.2.2.2.1
        rwa [concreteV₂_swapBoxIdx, concreteV₁_swapBoxIdx] at hsw_EV
      have hdU_pos : (0 : ℝ) < ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (hE₀1.trans hEU))
      have hdV_pos : (0 : ℝ) < ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (hE₀1.trans hEV))
      dsimp [term]
      refine Finset.sum_congr rfl fun e he => ?_
      have hodd : e % 2 = 1 := odd_of_mem_smoothShortOddModuli he
      have he_pos : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr (by omega)
      unfold subBVLocalTwoPtSqRatio
      field_simp [he_pos.ne', hdU_pos.ne', hdV_pos.ne']
    have htail_le :
        (1 / L ^ 59) *
          (∑ b ∈ subBVFineBoxes N, ∑ e ∈ smoothShortOddModuli z E₀,
            ((((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
              ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) / (e : ℝ))) ≤
        (N : ℝ) / L ^ 21 := by
      have hsub_e : smoothShortOddModuli z E₀ ⊆ Finset.Icc 1 E₀ := by
        intro e he
        have hs := smoothShortOddModuli_subset_shortOddModuli z E₀ he
        unfold shortOddModuli at hs
        exact (Finset.mem_filter.mp hs).1
      have hharm : (∑ e ∈ smoothShortOddModuli z E₀, (1 : ℝ) / (e : ℝ)) ≤ L := by
        calc
          (∑ e ∈ smoothShortOddModuli z E₀, (1 : ℝ) / (e : ℝ))
              ≤ ∑ e ∈ Finset.Icc 1 E₀, (1 : ℝ) / (e : ℝ) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub_e fun _ _ _ => by positivity
          _ ≤ 1 + Real.log (E₀ : ℝ) := harmonicSum_Icc_le_one_add_log hE₀1
          _ ≤ L := h1logE_le_L
      have hm1 :
          (∑ b ∈ subBVFineBoxes N,
            ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
              ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) ≤ (N : ℝ) * L := by
        have h1 : (1 : ℝ) * (N : ℝ) * L ^ 1 = (N : ℝ) * L := by ring
        dsimp [L] at h1
        linarith only [hmass, h1]
      have harea_harm :
          (∑ b ∈ subBVFineBoxes N, ∑ e ∈ smoothShortOddModuli z E₀,
            ((((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
              ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) / (e : ℝ))) ≤ (N : ℝ) * L ^ 2 := by
        calc
          _ = (∑ b ∈ subBVFineBoxes N,
                ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
                  ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) *
              (∑ e ∈ smoothShortOddModuli z E₀, (1 : ℝ) / (e : ℝ)) := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun b _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun e _ => ?_
                ring
          _ ≤ ((N : ℝ) * L) * L :=
                mul_le_mul hm1 hharm (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
          _ = (N : ℝ) * L ^ 2 := by ring
      have hpow_le : L ^ 21 ≤ L ^ 57 := pow_le_pow_right₀ hL_ge1 (by decide)
      calc
        (1 / L ^ 59) * _ ≤ (1 / L ^ 59) * ((N : ℝ) * L ^ 2) :=
              mul_le_mul_of_nonneg_left harea_harm (by positivity)
        _ = (N : ℝ) / L ^ 57 := by
              have : L ^ 59 = L ^ 57 * L ^ 2 := by ring
              rw [this]; field_simp [hL_pos.ne']
        _ ≤ (N : ℝ) / L ^ 21 :=
              div_le_div_of_nonneg_left (Nat.cast_nonneg N) (pow_pos hL_pos 21) hpow_le
    linarith only [hsplit_sum, hrev_le, hlong_eq, htail_le]
  have hm1 :
      (∑ b ∈ subBVFineBoxes N,
        ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
          ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) ≤ (N : ℝ) * L := by
    have h1 : (1 : ℝ) * (N : ℝ) * L ^ 1 = (N : ℝ) * L := by ring
    dsimp [L] at h1
    linarith only [hmass, h1]
  have h1logE_nn : (0 : ℝ) ≤ 1 + Real.log (E₀ : ℝ) :=
    add_nonneg zero_le_one (Real.log_nonneg (Nat.one_le_cast.mpr hE₀1))
  have hfourth_area :
      Real.sqrt (Real.sqrt
        ((∑ b ∈ subBVFineBoxes N,
          ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
            ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) *
          (1 + Real.log (E₀ : ℝ)))) ≤
      Real.sqrt (Real.sqrt (N : ℝ)) * Real.sqrt L := by
    have hprod_le :
        (∑ b ∈ subBVFineBoxes N,
          ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
            ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) *
          (1 + Real.log (E₀ : ℝ)) ≤ (N : ℝ) * L ^ 2 := by
      calc _ ≤ ((N : ℝ) * L) * L :=
            mul_le_mul hm1 h1logE_le_L h1logE_nn (by positivity)
        _ = (N : ℝ) * L ^ 2 := by ring
    calc
      Real.sqrt (Real.sqrt _) ≤ Real.sqrt (Real.sqrt ((N : ℝ) * L ^ 2)) :=
        Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hprod_le)
      _ = Real.sqrt (Real.sqrt (N : ℝ) * L) := by
        rw [Real.sqrt_mul (Nat.cast_nonneg N), Real.sqrt_sq hL_pos.le]
      _ = Real.sqrt (Real.sqrt (N : ℝ)) * Real.sqrt L :=
        Real.sqrt_mul (Real.sqrt_nonneg _) _
  have hoff_simp :
      4 * Real.sqrt (N : ℝ) * L ^ 2 *
          Real.sqrt (1 + Real.log (E₀ : ℝ)) *
          Real.sqrt (Real.sqrt
            ((∑ b ∈ subBVFineBoxes N,
              ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
                ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) *
              (1 + Real.log (E₀ : ℝ)))) *
          Real.sqrt (Real.sqrt
            (∑ b ∈ subBVFineBoxes N, ∑ e ∈ smoothShortOddModuli z E₀,
              subBVLocalFourthSqRatio N b e *
                ((((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
                  ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) / (e : ℝ)))) ≤
      4 * Real.sqrt (N : ℝ) * Real.sqrt (Real.sqrt (N : ℝ)) * L ^ 3 *
        Real.sqrt (Real.sqrt
          (2 * weightedLongInnerTwoPointSqSum z E₀ N + (N : ℝ) / L ^ 21)) := by
    have hsE : Real.sqrt (1 + Real.log (E₀ : ℝ)) ≤ Real.sqrt L := Real.sqrt_le_sqrt h1logE_le_L
    have hsη := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hsum_η_le)
    have hsqL : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL_pos.le
    have hpref :
        4 * Real.sqrt (N : ℝ) * L ^ 2 * Real.sqrt (1 + Real.log (E₀ : ℝ)) *
            Real.sqrt (Real.sqrt
              ((∑ b ∈ subBVFineBoxes N,
                ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
                  ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) *
                (1 + Real.log (E₀ : ℝ)))) ≤
        4 * Real.sqrt (N : ℝ) * Real.sqrt (Real.sqrt (N : ℝ)) * L ^ 3 := by
      calc
        _ ≤ 4 * Real.sqrt (N : ℝ) * L ^ 2 * Real.sqrt L *
              (Real.sqrt (Real.sqrt (N : ℝ)) * Real.sqrt L) := by
          refine mul_le_mul
            (mul_le_mul_of_nonneg_left hsE (by positivity))
            hfourth_area (Real.sqrt_nonneg _) (by positivity)
        _ = 4 * Real.sqrt (N : ℝ) * Real.sqrt (Real.sqrt (N : ℝ)) *
              (L ^ 2 * (Real.sqrt L * Real.sqrt L)) := by ring
        _ = 4 * Real.sqrt (N : ℝ) * Real.sqrt (Real.sqrt (N : ℝ)) * L ^ 3 := by
          rw [hsqL]; ring
    exact mul_le_mul hpref hsη (Real.sqrt_nonneg _) (by positivity)
  linarith only [hmain_disp, hoff_simp]

/-! ### Part 2: Exact Injectivity of the Crossing-Collar Product Modulus `(d, q) ↦ d * q` -/

/-- **Unique Recovery of Crossing Prime & Prefix Factor from `d * q` (`maxPrimeFac (d * q) = q`)**:
Whenever `1 ≤ d`, `q` is prime, and `maxPrimeFac d < q`, the greatest prime factor of `d * q` is
`q` itself and `(d * q) / maxPrimeFac (d * q) = d`. -/
theorem maxPrimeFac_mul_prime_of_lt
    {d q : ℕ} (hd : 1 ≤ d) (hq : Nat.Prime q) (hlt : maxPrimeFac d < q) :
    maxPrimeFac (d * q) = q ∧ (d * q) / maxPrimeFac (d * q) = d := by
  have hdq : 1 ≤ d * q := Nat.mul_pos hd hq.pos
  have hge : q ≤ maxPrimeFac (d * q) :=
    le_maxPrimeFac_of_prime_dvd hdq hq (dvd_mul_left q d)
  have hle : maxPrimeFac (d * q) ≤ q := by
    rw [maxPrimeFac_le_iff hdq]
    intro p hp hpdq
    rcases hp.dvd_mul.mp hpdq with hpd | hpq
    · exact (le_maxPrimeFac_of_prime_dvd hd hp hpd).trans hlt.le
    · have heq := ((Nat.dvd_prime hq).mp hpq).resolve_left hp.ne_one
      omega
  have heq : maxPrimeFac (d * q) = q := le_antisymm hle hge
  refine ⟨heq, ?_⟩
  rw [heq]
  exact Nat.mul_div_cancel d hq.pos

/-- **Exact 1-to-1 Injectivity of `(d, q) ↦ d * q` on `regimeIICrossingPairs z E₀`**:
No short modulus `M = d * q` appears more than once in `regimeIICrossingPairs z E₀`. -/
theorem regimeIICrossingPairs_mul_injective (z E₀ : ℕ) :
    Set.InjOn (fun dq : ℕ × ℕ => dq.1 * dq.2) (regimeIICrossingPairs z E₀ : Set (ℕ × ℕ)) := by
  intro ⟨d₁, q₁⟩ h₁ ⟨d₂, q₂⟩ h₂ hmul
  dsimp at hmul
  have hb₁ := mem_regimeIICrossingPairs_modulus_bounds (Finset.mem_coe.mp h₁)
  have hb₂ := mem_regimeIICrossingPairs_modulus_bounds (Finset.mem_coe.mp h₂)
  rcases maxPrimeFac_mul_prime_of_lt hb₁.1 hb₁.2.2.2.1 hb₁.2.2.2.2.2.1 with ⟨hq₁, hd₁⟩
  rcases maxPrimeFac_mul_prime_of_lt hb₂.1 hb₂.2.2.2.1 hb₂.2.2.2.2.2.1 with ⟨hq₂, hd₂⟩
  have hq_eq : q₁ = q₂ := by rw [← hq₁, hmul, hq₂]
  have hd_eq : d₁ = d₂ := by rw [← hd₁, hmul, hd₂]
  exact Prod.ext hd_eq hq_eq

/-- Set of distinct short Crossing-Collar moduli `M = d * q ∈ (E₀, E₀ * z)`. -/
noncomputable def regimeIICrossingModuli (z E₀ : ℕ) : Finset ℕ :=
  (regimeIICrossingPairs z E₀).image (fun dq => dq.1 * dq.2)

theorem card_regimeIICrossingModuli_eq (z E₀ : ℕ) :
    (regimeIICrossingModuli z E₀).card = (regimeIICrossingPairs z E₀).card :=
  Finset.card_image_of_injOn (regimeIICrossingPairs_mul_injective z E₀)

theorem regimeIICrossingModuli_subset_Ioo (z E₀ : ℕ) :
    regimeIICrossingModuli z E₀ ⊆ Finset.Ioo E₀ (E₀ * z) := by
  intro M hM
  rcases Finset.mem_image.mp hM with ⟨⟨d, q⟩, hdq, rfl⟩
  have hb := mem_regimeIICrossingPairs_modulus_bounds hdq
  exact Finset.mem_Ioo.mpr ⟨hb.2.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.2⟩

/-- **Unconditional Single-Modulus Harmonic Bound Across All Regime-II Crossing Pairs**:
Because `(d, q) ↦ d * q` is injective onto `regimeIICrossingModuli z E₀ ⊆ (E₀, E₀ * z)`,
`∑_{(d, q) ∈ regimeIICrossingPairs z E₀} 1 / (d * q) ≤ 1 + log (E₀ * z)` with zero multiplicity loss. -/
theorem sum_regimeIICrossingPairs_inv_modulus_le
    {z E₀ : ℕ} (hz : 1 ≤ z) (hE₀ : 1 ≤ E₀) :
    (∑ dq ∈ regimeIICrossingPairs z E₀, (1 : ℝ) / ((dq.1 * dq.2 : ℕ) : ℝ)) ≤
      1 + Real.log ((E₀ * z : ℕ) : ℝ) := by
  have hinj := regimeIICrossingPairs_mul_injective z E₀
  have hsub : regimeIICrossingModuli z E₀ ⊆ Finset.Icc 1 (E₀ * z) := by
    intro M hM
    rcases Finset.mem_Ioo.mp (regimeIICrossingModuli_subset_Ioo z E₀ hM) with ⟨hlo, hhi⟩
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  calc
    (∑ dq ∈ regimeIICrossingPairs z E₀, (1 : ℝ) / ((dq.1 * dq.2 : ℕ) : ℝ))
        = ∑ M ∈ regimeIICrossingModuli z E₀, (1 : ℝ) / (M : ℝ) := by
          unfold regimeIICrossingModuli
          exact (Finset.sum_image (f := fun M : ℕ => (1 : ℝ) / (M : ℝ)) hinj).symm
    _ ≤ ∑ M ∈ Finset.Icc 1 (E₀ * z), (1 : ℝ) / (M : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ ≤ 1 + Real.log ((E₀ * z : ℕ) : ℝ) :=
          harmonicSum_Icc_le_one_add_log (Nat.mul_pos hE₀ hz)

/-- **Unconditional Single-Modulus Inverse-Totient Bound Across All Regime-II Crossing Pairs**:
`∑_{(d, q) ∈ regimeIICrossingPairs z E₀} 1 / φ(d * q) ≤ (1 + log (E₀ * z))^2`. -/
theorem sum_regimeIICrossingPairs_inv_totient_le
    {z E₀ : ℕ} (hz : 1 ≤ z) (hE₀ : 1 ≤ E₀) :
    (∑ dq ∈ regimeIICrossingPairs z E₀, (1 : ℝ) / ((dq.1 * dq.2).totient : ℝ)) ≤
      (1 + Real.log ((E₀ * z : ℕ) : ℝ)) ^ 2 := by
  have hinj := regimeIICrossingPairs_mul_injective z E₀
  have hsub : regimeIICrossingModuli z E₀ ⊆ Finset.Icc 1 (E₀ * z) := by
    intro M hM
    rcases Finset.mem_Ioo.mp (regimeIICrossingModuli_subset_Ioo z E₀ hM) with ⟨hlo, hhi⟩
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  calc
    (∑ dq ∈ regimeIICrossingPairs z E₀, (1 : ℝ) / ((dq.1 * dq.2).totient : ℝ))
        = ∑ M ∈ regimeIICrossingModuli z E₀, (1 : ℝ) / (M.totient : ℝ) := by
          unfold regimeIICrossingModuli
          exact (Finset.sum_image (f := fun M : ℕ => (1 : ℝ) / (M.totient : ℝ)) hinj).symm
    _ ≤ ∑ M ∈ Finset.Icc 1 (E₀ * z), (1 : ℝ) / (M.totient : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ ≤ (1 + Real.log ((E₀ * z : ℕ) : ℝ)) ^ 2 :=
          sum_Icc_inv_totient_le (Nat.mul_pos hE₀ hz)

/-! ### Part 3: Smooth-Part Negated Regime-I Identity & Divisor-Bounded Regime-II Weights -/

private lemma prime_dvd_list_prod_mem' {p : ℕ} (hp : Nat.Prime p) :
    ∀ {L : List ℕ}, p ∣ L.prod → ∃ a ∈ L, p ∣ a
  | [], hdvd => absurd hdvd hp.not_dvd_one
  | a :: t, hdvd => by
    rw [List.prod_cons] at hdvd
    rcases hp.dvd_mul.mp hdvd with hpa | hpt
    · exact ⟨a, List.mem_cons_self, hpa⟩
    · rcases prime_dvd_list_prod_mem' hp hpt with ⟨b, hb, hpb⟩
      exact ⟨b, List.mem_cons_of_mem a hb, hpb⟩

/-- Every `< z`-smooth divisor of `k ≠ 0` divides `smoothPart z k`. -/
theorem dvd_smoothPart_of_smooth_dvd
    {z k e : ℕ} (hk : k ≠ 0) (hed : e ∣ k) (hsm : ∀ p : ℕ, Nat.Prime p → p ∣ e → p < z) :
    e ∣ smoothPart z k := by
  have hcop : Nat.Coprime e (roughPart z k) := by
    refine Nat.coprime_of_dvd' fun p hp hpe hpr => ?_
    have hp_lt : p < z := hsm p hp hpe
    unfold roughPart at hpr
    rcases prime_dvd_list_prod_mem' hp hpr with ⟨a, ha_mem, hpa⟩
    rcases List.mem_filter.mp ha_mem with ⟨ha_fac, ha_ge⟩
    have ha_pr : Nat.Prime a := Nat.prime_of_mem_primeFactorsList ha_fac
    have heq_pa : p = a := ((ha_pr.dvd_iff_eq hp.ne_one).mp hpa).symm
    have hz_le_a : z ≤ a := by simpa using ha_ge
    omega
  rw [← smoothPart_mul_roughPart z hk] at hed
  exact hcop.dvd_of_dvd_mul_right hed

/-- **Smooth-Part Divisor Bound on `hyperbolaRegimeI` (`|hyperbolaRegimeI z E₀ k| ≤ τ(smoothPart z k)`)**:
For every nonzero `k : ℕ`, `|(hyperbolaRegimeI z E₀ k : ℝ)| ≤ ((smoothPart z k).divisors.card : ℝ)`. -/
theorem abs_hyperbolaRegimeI_le_divisors_card_smoothPart
    (z E₀ : ℕ) {k : ℕ} (hk : k ≠ 0) :
    |(hyperbolaRegimeI z E₀ k : ℝ)| ≤ ((smoothPart z k).divisors.card : ℝ) := by
  classical
  have hsm_ne : smoothPart z k ≠ 0 := by
    intro h0
    have := smoothPart_mul_roughPart z hk
    rw [h0, zero_mul] at this
    exact hk this.symm
  unfold hyperbolaRegimeI
  push_cast
  have hsub : (smoothSqfreeDivisors z k).filter (fun e => e ≤ E₀) ⊆ (smoothPart z k).divisors := by
    intro e he
    rcases Finset.mem_filter.mp he with ⟨he_sm, _⟩
    unfold smoothSqfreeDivisors at he_sm
    rcases Finset.mem_filter.mp he_sm with ⟨he_div, _, hlt_z⟩
    exact Nat.mem_divisors.mpr
      ⟨dvd_smoothPart_of_smooth_dvd hk (Nat.dvd_of_mem_divisors he_div) hlt_z, hsm_ne⟩
  calc
    |∑ e ∈ (smoothSqfreeDivisors z k).filter (fun e => e ≤ E₀), (liouvilleSign (k / e) : ℝ)|
        ≤ ∑ e ∈ (smoothSqfreeDivisors z k).filter (fun e => e ≤ E₀),
            |(liouvilleSign (k / e) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _e ∈ (smoothSqfreeDivisors z k).filter (fun e => e ≤ E₀), (1 : ℝ) := by
          refine Finset.sum_le_sum fun e _ => ?_
          have hsq := liouvilleSign_cast_sq (k / e)
          nlinarith [abs_nonneg (liouvilleSign (k / e) : ℝ), sq_abs (liouvilleSign (k / e) : ℝ)]
    _ = (((smoothSqfreeDivisors z k).filter (fun e => e ≤ E₀)).card : ℝ) := by simp
    _ ≤ ((smoothPart z k).divisors.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hsub)

/-- **Exact Negated Regime-I Formula for `oddHyperbolaRegimeII` Above Cutoff (`E₀ < smoothPart z k`)**:
For odd `k` (`k % 2 = 1`) with `1 ≤ E₀ < smoothPart z k`,
`oddHyperbolaRegimeII z E₀ k = - hyperbolaRegimeI z E₀ k`. -/
theorem oddHyperbolaRegimeII_eq_neg_regimeI_of_smoothPart_gt
    {z E₀ k : ℕ} (hk_odd : k % 2 = 1) (hE₀ : 1 ≤ E₀) (hgt : E₀ < smoothPart z k) :
    oddHyperbolaRegimeII z E₀ k = -hyperbolaRegimeI z E₀ k := by
  have hk1 : 1 ≤ k := by omega
  have hk_ne : k ≠ 0 := by omega
  have hsm_gt1 : 1 < smoothPart z k := lt_of_le_of_lt hE₀ hgt
  rcases Nat.exists_prime_and_dvd (by omega : smoothPart z k ≠ 1) with ⟨p, hp_pr, hp_dvd_sm⟩
  have hp_lt_z : p < z := by
    unfold smoothPart at hp_dvd_sm
    rcases prime_dvd_list_prod_mem' hp_pr hp_dvd_sm with ⟨a, ha_mem, hpa⟩
    rcases List.mem_filter.mp ha_mem with ⟨ha_fac, ha_lt⟩
    have ha_pr : Nat.Prime a := Nat.prime_of_mem_primeFactorsList ha_fac
    have heq_pa : p = a := ((ha_pr.dvd_iff_eq hp_pr.ne_one).mp hpa).symm
    have ha_lt_z : a < z := by simpa using ha_lt
    omega
  have hp_dvd_k : p ∣ k := by
    rw [← smoothPart_mul_roughPart z hk_ne]
    exact dvd_mul_of_dvd_left hp_dvd_sm (roughPart z k)
  have hnot_rough : ¬ IsRough z k := fun hr => not_le_of_gt hp_lt_z (hr p hp_pr hp_dvd_k)
  rw [(oddSieveWeight_smoothShortOddModuli_eq_hyperbolaRegimeI_of_odd z E₀ hk1 hk_odd).2,
    hyperbolaRegimeII_eq_neg_regimeI_of_not_isRough z E₀ hk1 hnot_rough]

/-- **Sub-Polynomial Divisor Cap on `oddHyperbolaRegimeII` (`|oddHyperbolaRegimeII z E₀ k| ≤ τ(smoothPart z k)`)**:
For every odd `k` (`k % 2 = 1`) and `1 ≤ E₀`, `|(oddHyperbolaRegimeII z E₀ k : ℝ)| ≤
((smoothPart z k).divisors.card : ℝ)` (sharpening `1 + E₀ = O(N^{0.10})` to `τ(smoothPart z k) = N^{o(1)}`). -/
theorem abs_oddHyperbolaRegimeII_le_divisors_card_smoothPart
    {z E₀ k : ℕ} (hk_odd : k % 2 = 1) (hE₀ : 1 ≤ E₀) :
    |(oddHyperbolaRegimeII z E₀ k : ℝ)| ≤ ((smoothPart z k).divisors.card : ℝ) := by
  have hk_ne : k ≠ 0 := by omega
  by_cases hle : smoothPart z k ≤ E₀
  · rw [oddHyperbolaRegimeII_eq_zero_of_smoothPart_le hk_ne hle]
    simp only [Int.cast_zero, abs_zero]
    exact Nat.cast_nonneg _
  · have hgt : E₀ < smoothPart z k := not_le.mp hle
    rw [oddHyperbolaRegimeII_eq_neg_regimeI_of_smoothPart_gt hk_odd hE₀ hgt]
    push_cast
    rw [abs_neg]
    exact abs_hyperbolaRegimeI_le_divisors_card_smoothPart z E₀ hk_ne

/-- **Total-Smooth-Part Grouping Identity for `crossingCollarRoughPartSlice k` (`1 ≤ k`)**:
For every `1 ≤ k`, `2 ≤ z`, and `1 ≤ E₀`, `crossingCollarRoughPartSlice k z E₀ D N` collapses
identically onto primes `p ∈ (D, N]` with `roughOmega z (p + 2) = k` and `E₀ < smoothPart z (p + 2)`. -/
theorem crossingCollarRoughPartSlice_eq_sum_smoothPart_gt
    {k z E₀ D : ℕ} (hk : 1 ≤ k) (hz : 2 ≤ z) (hE₀ : 1 ≤ E₀) (N : ℕ) :
    crossingCollarRoughPartSlice k z E₀ D N =
      ∑ p ∈ (Finset.Ioc D N).filter
          (fun p => Nat.Prime p ∧ roughOmega z (p + 2) = k ∧ E₀ < smoothPart z (p + 2)),
        (oddHyperbolaRegimeII z E₀ (p + 2) : ℝ) := by
  classical
  let P_k := (Finset.Ioc D N).filter (fun p => Nat.Prime p ∧ roughOmega z (p + 2) = k)
  have hcast_pairs : ∀ k₀ : ℕ, 1 ≤ k₀ →
      (oddHyperbolaRegimeII z E₀ k₀ : ℝ) =
        ∑ dq ∈ regimeIICrossingPairs z E₀,
          if dq.1 * dq.2 ∣ k₀ then
            (collarSiftedLiouville (regimeIIPrefixCutoff E₀ dq.1) dq.2
              (k₀ / (dq.1 * dq.2)) : ℝ)
          else 0 := by
    intro k₀ hk₀
    rw [oddHyperbolaRegimeII_eq_crossingCollar_buchstab z hE₀ hk₀]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ⟨d, q⟩ hdq => ?_
    dsimp
    rcases mem_regimeIICrossingPairs_modulus_bounds hdq with
      ⟨hd1, _, _, hq_pr, _, _, _, _, hsq_dq, _⟩
    have hd_sq : Squarefree d := hsq_dq.squarefree_of_dvd (dvd_mul_right d q)
    by_cases hdvd : d * q ∣ k₀
    · set m := k₀ / (d * q)
      have hmul_m : (d * q) * m = k₀ := Nat.mul_div_cancel' hdvd
      have hm_ne : m ≠ 0 := by intro hm0; rw [hm0, mul_zero] at hmul_m; omega
      have hr_iff :
          (∀ r ∈ oddPrimesIoo (regimeIIPrefixCutoff E₀ d) q, ¬ (r ∣ k₀)) ↔
            (∀ r ∈ oddPrimesIoo (regimeIIPrefixCutoff E₀ d) q, ¬ (r ∣ m)) := by
        constructor
        · intro h r hr hrm
          exact h r hr (hmul_m ▸ dvd_mul_of_dvd_right hrm (d * q))
        · intro h r hr hrk
          rw [← hmul_m] at hrk
          rcases Finset.mem_filter.mp hr with ⟨hr_Ioo, hr_pr, _⟩
          rcases Finset.mem_Ioo.mp hr_Ioo with ⟨hP_lt_r, _⟩
          have hmp_lt_r : maxPrimeFac d < r := (max_lt_iff.mp hP_lt_r).1
          have hcop_rd : Nat.Coprime r d :=
            hr_pr.coprime_iff_not_dvd.mpr fun hrd =>
              not_le_of_gt hmp_lt_r (le_maxPrimeFac_of_prime_dvd hd1 hr_pr hrd)
          have hcop_rq : Nat.Coprime r q :=
            hr_pr.coprime_iff_not_dvd.mpr fun hrq => by
              have := ((Nat.dvd_prime hq_pr).mp hrq).resolve_left hr_pr.ne_one
              omega
          exact h r hr ((hcop_rd.mul_right hcop_rq).dvd_of_dvd_mul_left hrk)
      have hsign :
          -(liouvilleSign k₀ : ℝ) * (ArithmeticFunction.moebius d : ℝ) =
            (liouvilleSign m : ℝ) := by
        have h1 : k₀ = d * (q * m) := by rw [← hmul_m, mul_assoc]
        have hqm_pos : 1 ≤ q * m := Nat.mul_pos hq_pr.pos (Nat.pos_of_ne_zero hm_ne)
        have hmul_id := moebius_mul_liouvilleSign_mul_eq hd1 hqm_pos
        rw [← h1, show (if Squarefree d then (1 : ℤ) else 0) = 1 by simp [hd_sq],
          one_mul, liouvilleSign_prime_mul hq_pr hm_ne] at hmul_id
        have hcast :
            (ArithmeticFunction.moebius d : ℝ) * (liouvilleSign k₀ : ℝ) =
              -(liouvilleSign m : ℝ) := by
          exact_mod_cast hmul_id
        linarith only [hcast]
      rw [collarSiftedLiouville_of_ne_zero hm_ne]
      split_ifs <;> first | exact hsign | tauto | (push_cast; ring)
    · simp [hdvd]
  have hfull :
      crossingCollarRoughPartSlice k z E₀ D N =
        ∑ p ∈ P_k, (oddHyperbolaRegimeII z E₀ (p + 2) : ℝ) := by
    have hrhs :
        (∑ p ∈ P_k, (oddHyperbolaRegimeII z E₀ (p + 2) : ℝ)) =
          ∑ dq ∈ regimeIICrossingPairs z E₀,
            ∑ p ∈ P_k,
              if dq.1 * dq.2 ∣ (p + 2) then
                (-1 : ℝ) ^ k *
                  (collarSiftedLiouville (regimeIIPrefixCutoff E₀ dq.1) dq.2
                    (smoothPart z ((p + 2) / (dq.1 * dq.2))) : ℝ)
              else 0 := by
      have hpt : ∀ p ∈ P_k,
          (oddHyperbolaRegimeII z E₀ (p + 2) : ℝ) =
            ∑ dq ∈ regimeIICrossingPairs z E₀,
              if dq.1 * dq.2 ∣ (p + 2) then
                (-1 : ℝ) ^ k *
                  (collarSiftedLiouville (regimeIIPrefixCutoff E₀ dq.1) dq.2
                    (smoothPart z ((p + 2) / (dq.1 * dq.2))) : ℝ)
              else 0 := by
        intro p hp
        have hω : roughOmega z (p + 2) = k := (Finset.mem_filter.mp hp).2.2
        rw [hcast_pairs (p + 2) (by omega)]
        refine Finset.sum_congr rfl fun dq hdq => ?_
        by_cases hdvd : dq.1 * dq.2 ∣ (p + 2)
        · simp only [hdvd, ↓reduceIte]
          have hqz : dq.2 < z := (mem_regimeIICrossingPairs_modulus_bounds hdq).2.2.2.2.2.2.1
          have hmul : (dq.1 * dq.2) * ((p + 2) / (dq.1 * dq.2)) = p + 2 :=
            Nat.mul_div_cancel' hdvd
          have hm_ne : (p + 2) / (dq.1 * dq.2) ≠ 0 := by
            intro h0; rw [h0, mul_zero] at hmul; omega
          have hω_div : roughOmega z ((p + 2) / (dq.1 * dq.2)) = k :=
            (roughOmega_div_eq_of_mem_regimeIICrossingPairs hdq (by omega) hdvd).trans hω
          have hfac := collarSiftedLiouville_eq_smoothPart_mul_sign
            (P := regimeIIPrefixCutoff E₀ dq.1) hqz hm_ne
          rw [hω_div] at hfac
          exact_mod_cast hfac
        · simp [hdvd]
      rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
    rw [hrhs]
    unfold crossingCollarRoughPartSlice
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun dq hdq => ?_
    rw [Finset.mul_sum, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext p
    simp only [P_k, Finset.mem_filter]
    constructor
    · rintro ⟨hp_ioc, hp_pr, hdvd, _, hω_div⟩
      have hω_p : roughOmega z (p + 2) = k :=
        (roughOmega_div_eq_of_mem_regimeIICrossingPairs hdq (by omega) hdvd).symm.trans hω_div
      exact ⟨⟨hp_ioc, hp_pr, hω_p⟩, hdvd⟩
    · rintro ⟨⟨hp_ioc, hp_pr, hω_p⟩, hdvd⟩
      have hω_div : roughOmega z ((p + 2) / (dq.1 * dq.2)) = k :=
        (roughOmega_div_eq_of_mem_regimeIICrossingPairs hdq (by omega) hdvd).trans hω_p
      have hmul : (dq.1 * dq.2) * ((p + 2) / (dq.1 * dq.2)) = p + 2 := Nat.mul_div_cancel' hdvd
      have hm_ne : (p + 2) / (dq.1 * dq.2) ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hmul; omega
      have hm_ge2 : 2 ≤ (p + 2) / (dq.1 * dq.2) := by
        have hz_pow : z ^ 1 ≤ z ^ k := Nat.pow_le_pow_right (by omega : 0 < z) hk
        have hrough_le : roughPart z ((p + 2) / (dq.1 * dq.2)) ≤ (p + 2) / (dq.1 * dq.2) := by
          have hsm := smoothPart_mul_roughPart z hm_ne
          have hs1 : 1 ≤ smoothPart z ((p + 2) / (dq.1 * dq.2)) := by
            by_contra hs0
            have : smoothPart z ((p + 2) / (dq.1 * dq.2)) = 0 := by omega
            rw [this, zero_mul] at hsm; exact hm_ne hsm.symm
          calc
            roughPart z ((p + 2) / (dq.1 * dq.2))
                = 1 * roughPart z ((p + 2) / (dq.1 * dq.2)) := (one_mul _).symm
            _ ≤ smoothPart z ((p + 2) / (dq.1 * dq.2)) *
                  roughPart z ((p + 2) / (dq.1 * dq.2)) := Nat.mul_le_mul_right _ hs1
            _ = (p + 2) / (dq.1 * dq.2) := hsm
        have hpow_le := pow_roughOmega_le_roughPart z ((p + 2) / (dq.1 * dq.2))
        rw [hω_div] at hpow_le
        have : 2 ≤ z ^ 1 := by simpa using hz
        exact this.trans (hz_pow.trans (hpow_le.trans hrough_le))
      have hdq_pos : 1 ≤ dq.1 * dq.2 := by
        rcases mem_regimeIICrossingPairs_modulus_bounds hdq with ⟨hd1, _, _, hq_pr, _⟩
        exact Nat.mul_pos hd1 hq_pr.pos
      have hlt : dq.1 * dq.2 < p + 2 := by
        calc
          dq.1 * dq.2 = (dq.1 * dq.2) * 1 := (mul_one _).symm
          _ < (dq.1 * dq.2) * ((p + 2) / (dq.1 * dq.2)) :=
              Nat.mul_lt_mul_of_pos_left (by omega) hdq_pos
          _ = p + 2 := hmul
      exact ⟨hp_ioc, hp_pr, hdvd, hlt, hω_div⟩
  rw [hfull]
  -- Drop primes with `smoothPart z (p + 2) ≤ E₀` via `oddHyperbolaRegimeII_eq_zero_of_smoothPart_le`:
  have hsub_filt :
      (Finset.Ioc D N).filter
          (fun p => Nat.Prime p ∧ roughOmega z (p + 2) = k ∧ E₀ < smoothPart z (p + 2)) ⊆
        P_k := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hp_ioc, hp_pr, hω, _⟩
    exact Finset.mem_filter.mpr ⟨hp_ioc, hp_pr, hω⟩
  symm
  refine Finset.sum_subset hsub_filt fun p hp hnot => ?_
  rcases Finset.mem_filter.mp hp with ⟨hp_ioc, hp_pr, hω⟩
  have hle : smoothPart z (p + 2) ≤ E₀ := by
    by_contra hgt
    exact hnot (Finset.mem_filter.mpr ⟨hp_ioc, hp_pr, hω, not_le.mp hgt⟩)
  rw [oddHyperbolaRegimeII_eq_zero_of_smoothPart_le (by omega) hle, Int.cast_zero]

/-! ### Part 4: Upgraded Master Theorem (`weightedLongInnerTwoPointSqSum`) & Half-Exponent `(1 + log N)^{-23/2}` Corollary -/

/-- **Upgraded Master Reduction for `TwinPrimeConjecture` ($H_1 = 2$) via Pure Two-Point Mean-Square Dispersion**:
Strictly weakens the Type-II hypothesis of `twinPrimeConjecture_of_weightedTwoPoint_topBandMaynardII_and_roughPartSlices`
from `weightedLongInnerTwoPointSum ≤ C_avg * N / (1 + log N)^21` to the exact 2-point progression
mean-square `weightedLongInnerTwoPointSqSum ≤ C_ms * N / (1 + log N)^21` (with zero 4-point
correlations and zero `L^∞`–`L^1` loss). -/
theorem twinPrimeConjecture_of_twoPointMeanSquare_topBandMaynardII_and_roughPartSlices
    {C₂ C_BV C_ms θ_switch ε : ℝ} (J : ℕ)
    (hC₂ : 0 < C₂) (hCBV : 0 ≤ C_BV) (hCms : 0 ≤ C_ms)
    (hθ : 54 / 100 ≤ θ_switch - ε) (hε_hi : ε ≤ 1 / 1000)
    (M_BV : ℕ → ℕ → ℝ)
    (hM_nn : ∀ X d : ℕ, 0 ≤ M_BV X d)
    (hM_ap : ∀ X A d r : ℕ, 1 ≤ d →
      ∀ K ∈ Finset.Ioc A X,
        |∑ k ∈ apIoc A K d r, (liouvilleSign k : ℝ)| ≤ M_BV X d)
    (hbv_liouville : ∀ᶠ X : ℕ in Filter.atTop,
      (∑ d ∈ (Finset.Icc 1 X).filter (fun d => d ^ 3 ≤ X), M_BV X d) ≤
        C_BV * (X : ℝ) / (Real.log (X : ℝ)) ^ 4)
    (D_switch : ℕ → ℕ) (lamPlus : ℕ → ℕ → ℝ)
    (E_disc E_switch_main E_switch_rem : ℕ → ℝ)
    (hrem_nn : ∀ᶠ N : ℕ in Filter.atTop, 0 ≤ E_switch_rem N)
    (hfreq : ∃ᶠ N : ℕ in Filter.atTop,
      (N : ℝ) ^ (θ_switch - ε) ≤ (D_switch N : ℝ) ∧
      (D_switch N : ℝ) ≤ (N : ℝ) ^ θ_switch ∧
      IsOddWellFactorableSum J (D_switch N : ℝ) (lamPlus N) ∧
      (∀ n : ℕ, 1 ≤ n →
        0 ≤ ∑ d ∈ Finset.Icc 1 (D_switch N), if d ∣ n then lamPlus N d else 0) ∧
      (∀ p : ℕ, Nat.Prime p → ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ < p →
        1 ≤ ∑ d ∈ Finset.Icc 1 (D_switch N), if d ∣ p then lamPlus N d else 0) ∧
      ((pascadiBuchstabDensity (27 / 100) - 4 * ε) * twinSieveScale C₂ N - E_disc N) ≤
        ((siftedTwinCandidates ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N).card : ℝ) ∧
      (∑ d ∈ Finset.Icc 1 (D_switch N),
        lamPlus N d *
          ∑ b ∈ triprimeTopBandBoxes ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
              ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N,
            triprimeShortPrimeMainTerm ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N b d) ≤
        (2 / (θ_switch - ε)) *
          (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)) *
          twinSieveScale C₂ N + E_switch_main N ∧
      (∀ lam : ℕ → ℝ, IsOddWellFactorable ((N : ℝ) ^ θ_switch) lam →
        |∑ d ∈ Finset.Icc 1 ⌊(N : ℝ) ^ θ_switch⌋₊,
          lam d *
            ∑ b ∈ triprimeTopBandBoxes ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
                ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N,
              triprimeShortPrimeDiscrepancy ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N b d| ≤
          E_switch_rem N) ∧
      weightedLongInnerTwoPointSqSum ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (10 / 100) N) N ≤
        C_ms * (N : ℝ) / (1 + Real.log (N : ℝ)) ^ 21 ∧
      (crossingCollarRoughPartSlice 0 ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (10 / 100) N)
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N +
        crossingCollarRoughPartSlice 1 ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (10 / 100) N)
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N +
        crossingCollarRoughPartSlice 2 ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (10 / 100) N)
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N +
        crossingCollarRoughPartSlice 3 ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (10 / 100) N)
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N +
        E_disc N + 2 * (E_switch_main N + (J : ℝ) * E_switch_rem N)) ≤
        (1 / 500 : ℝ) * twinSieveScale C₂ N) :
    TwinPrimeConjecture := by
  let Dfn : ℕ → ℕ := fun N => ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
  have hev_D2 : ∀ᶠ N : ℕ in Filter.atTop, 2 ≤ Dfn N := by
    have hrpow : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (27 / 100 : ℝ))
        Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 27 / 100)).comp tendsto_natCast_atTop_atTop
    filter_upwards [hrpow.eventually_ge_atTop 2] with N hN
    exact Nat.le_floor hN
  have hev_pp := oddRoughNonPrimeVonMangoldtSum_eventually_lt_twinSieveScale
    (C₂ := C₂) (ε := (1 / 2000 : ℝ)) hC₂ (by norm_num) Dfn Dfn (hev_D2.mono fun _ h => by omega)
  have hev_typeI := vaughanTypeIOddSmoothSum_eventually_lt_of_levelThird_liouville_bv
    (C₂ := C₂) (C_BV := C_BV) (ε₀ := (1 / 2000 : ℝ))
    hC₂ hCBV (by norm_num) M_BV hM_nn hM_ap hbv_liouville
  have hev_tri_unc := eventually_triprimeShortPrimeUncovered_card_lt
    (C₂ := C₂) (ε₀ := (1 / 4000 : ℝ)) hC₂ (by norm_num)
  have hev_tri_sub := eventually_triprimeSubTopBoxes_triples_card_lt
    (C₂ := C₂) (ε₀ := (1 / 4000 : ℝ)) hC₂ (by norm_num) Dfn Dfn
  have hev_m1 := eventually_crossingCollarMOnePrimeSum_lt
    (C₂ := C₂) (ε₀ := (1 / 2000 : ℝ)) hC₂ (by norm_num)
  have hev_np := eventually_abs_crossingCollarNonPrimeVonMangoldtSum_lt
    (C₂ := C₂) (ε₀ := (1 / 2000 : ℝ)) hC₂ (by norm_num)
  have hev_slices := eventually_subBV_shiftedPrimeSum_eq_roughPartSlices
  have hCd : (0 : ℝ) ≤ (2 : ℝ) ^ 19 := pow_nonneg zero_le_two 19
  have hCl : (0 : ℝ) ≤ 3 * (3 : ℝ) ^ 18 :=
    mul_nonneg zero_le_three (pow_nonneg zero_le_three 18)
  have hCunc : (0 : ℝ) ≤ 4 * (3 : ℝ) ^ 18 :=
    mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (pow_nonneg zero_le_three 18)
  have hbox_mass_zero : ∀ᶠ N : ℕ in Filter.atTop,
      (∑ b ∈ subBVFineBoxes N,
        ((concreteU₂ N b - 0 : ℕ) : ℝ) * ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) ≤
        ((2 : ℝ) ^ 19 * 1) * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ (1 + 2 * 9) := by
    filter_upwards [Filter.eventually_ge_atTop 1, eventually_subBVFineBoxes_mass,
      eventually_subBVFineBoxes_fine] with N hN1 hmassN hfineN
    have h1log_nn : 0 ≤ 1 + Real.log (N : ℝ) :=
      add_nonneg zero_le_one (Real.log_nonneg (Nat.one_le_cast.mpr hN1))
    calc
      (∑ b ∈ subBVFineBoxes N,
        ((concreteU₂ N b - 0 : ℕ) : ℝ) * ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ))
          ≤ ∑ b ∈ subBVFineBoxes N, ((2 : ℝ) ^ 19 * (1 + Real.log (N : ℝ)) ^ (2 * 9)) *
              (((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
                ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) := by
            refine Finset.sum_le_sum fun b hb => ?_
            rcases hfineN b hb with ⟨_, _, _, _, _, _, _, _, _, _, hdy, _⟩
            simp only [Nat.sub_zero]
            calc (concreteU₂ N b : ℝ) * ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)
                ≤ ((2 : ℝ) ^ 19 * (1 + Real.log (N : ℝ)) ^ (2 * 9) *
                    ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ)) *
                    ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) :=
                  mul_le_mul_of_nonneg_right hdy (Nat.cast_nonneg _)
              _ = ((2 : ℝ) ^ 19 * (1 + Real.log (N : ℝ)) ^ (2 * 9)) *
                    (((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
                      ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) := by ring
      _ = ((2 : ℝ) ^ 19 * (1 + Real.log (N : ℝ)) ^ (2 * 9)) *
            ∑ b ∈ subBVFineBoxes N,
              ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
                ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ ((2 : ℝ) ^ 19 * (1 + Real.log (N : ℝ)) ^ (2 * 9)) *
            ((1 : ℝ) * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 1) :=
          mul_le_mul_of_nonneg_left hmassN (mul_nonneg hCd (pow_nonneg h1log_nn _))
      _ = ((2 : ℝ) ^ 19 * 1) * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ (1 + 2 * 9) := by
          rw [pow_add]; ring
  have hbox_u_zero : ∀ᶠ N : ℕ in Filter.atTop,
      ∀ b ∈ subBVFineBoxes N,
        concreteU₂ N b ≤ N ∧
        (1 / 4 : ℝ) * (N : ℝ) ^ (14 / 100 : ℝ) ≤ (concreteU₂ N b : ℝ) ∧
        (concreteU₂ N b : ℝ) ≤ (1 : ℝ) * ((concreteU₂ N b - 0 : ℕ) : ℝ) :=
    eventually_subBVFineBoxes_fine.mono fun _ hfine b hb => by
      rcases hfine b hb with ⟨_, _, hUleN, hUlo, _, _, _, _, _, _, _, _⟩
      exact ⟨hUleN, hUlo, by simp⟩
  have hbox_fine_strip : ∀ᶠ N : ℕ in Filter.atTop,
      ∀ b ∈ subBVFineBoxes N,
        1 ≤ concreteU₁ N b ∧ concreteU₁ N b ≤ concreteU₂ N b ∧ concreteU₂ N b ≤ N ∧
        1 ≤ concreteV₁ N b ∧ 2 ≤ concreteV₂ N b ∧ concreteV₁ N b ≤ concreteV₂ N b ∧
        concreteV₂ N b ≤ N ∧ 2 ≤ (concreteU₁ N b + 1) * (concreteV₁ N b + 1) ∧
        R_scale (10 / 100) N ≤ concreteV₂ N b - concreteV₁ N b ∧
        (concreteU₂ N b : ℝ) ≤
          (2 : ℝ) ^ 19 * (1 + Real.log (N : ℝ)) ^ (2 * 9) *
            ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) ∧
        Real.log (((concreteU₂ N b * concreteV₂ N b : ℕ) : ℝ) /
            (((concreteU₁ N b + 1) * (concreteV₁ N b + 1) : ℕ) : ℝ)) /
          (Real.log (((concreteU₁ N b + 1) * (concreteV₁ N b + 1) : ℕ) : ℝ)) ^ 2 ≤
          (3 * (3 : ℝ) ^ 18) / (1 + Real.log (N : ℝ)) ^ (1 + 9 + 7) :=
    eventually_subBVFineBoxes_fine.mono fun _ hfine b hb => by
      rcases hfine b hb with ⟨h1, h2, h3, _, h4, h5, h6, h7, h8, h9, h10, h11⟩
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  have hU₀_geom : ∀ᶠ N : ℕ in Filter.atTop,
      1 ≤ subBVCutoff N ∧ subBVCutoff N ≤ N ∧ 1 ≤ subBVCutoff N ∧
        (1 / 4 : ℝ) * (N : ℝ) ^ (14 / 100 : ℝ) ≤ (subBVCutoff N : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 2, eventually_subBVCutoff_UV₀]
      with N hN2 ⟨h1, hUD, hV1, _, _, hlo⟩
    have hDN : Dfn N ≤ N := by
      dsimp [Dfn]
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr (by omega : 1 ≤ N)
      exact Nat.floor_le_of_le
        ((Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)).trans_eq (Real.rpow_one _))
    exact ⟨h1, hUD.trans hDN, hV1, hlo⟩
  have hev_diag := unnormalizedVaughan_diagonal_eventually_lt_twinSieveScale
    hC₂ (mul_nonneg hCd zero_le_one) zero_le_one (by norm_num : (0 : ℝ) < 1 / 4)
    (by norm_num : (0 : ℝ) ≤ 10 / 100) (by norm_num : (10 / 100 : ℝ) < 14 / 100)
    (by norm_num : (0 : ℝ) < 1 / 2000)
    (1 + 2 * 9) subBVFineBoxes (fun _ _ => 0) concreteU₂ concreteV₁ concreteV₂
    hbox_mass_zero hbox_u_zero
  have hev_logDisc := vaughanTypeIILogDiscSum_eventually_lt_twinSieveScale
    hC₂ zero_le_one hCd hCl (by norm_num : (0 : ℝ) ≤ 10 / 100) (by norm_num : (10 / 100 : ℝ) ≤ 1)
    (by norm_num : (0 : ℝ) < 1 / 2000)
    1 9 Dfn subBVCutoff subBVCutoff subBVFineBoxes
    concreteU₁ concreteU₂ concreteV₁ concreteV₂ eventually_subBVFineBoxes_mass hbox_fine_strip
  have hev_unc := vaughanTypeIIUncoveredSum_eventually_lt_twinSieveScale
    hC₂ hCunc (by norm_num : (0 : ℝ) < 1 / 4)
    (by norm_num : (0 : ℝ) ≤ 10 / 100) (by norm_num : (10 / 100 : ℝ) < 14 / 100)
    (by norm_num : (10 / 100 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) < 1 / 2000)
    Dfn Dfn subBVCutoff subBVCutoff subBVFineBoxes
    concreteU₁ concreteU₂ concreteV₁ concreteV₂ concreteW₁ concreteW₂
    hU₀_geom eventually_subBVFineBoxes_cover
  have hev_wdisp := eventually_subBV_typeIIBoxSum_le_of_weightedTwoPointSq
  have hev_wbud := eventually_weightedTwoPointBudget_lt
    (C₂ := C₂) (C_avg := C_ms) (ε₀ := (1 / 2000 : ℝ)) hC₂ hCms (by norm_num)
  have hnet_pos : (13 / 1000 : ℝ) <
      pascadiBuchstabDensity (27 / 100) -
        (4 / (θ_switch - ε)) *
          (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)) :=
    pascadiQuarterRoughNetBudget_unsplit54_gt_pos hθ
  refine twinPrimeConjecture_of_macroScale_quarterRough_liouville
    (β := 27 / 100) (c₀ := 2 / 1000) (C₂ := C₂)
    (by norm_num) (by norm_num) hC₂ ?_
  have hev_all : ∀ᶠ N : ℕ in Filter.atTop,
      2 ≤ N ∧ 0 ≤ E_switch_rem N ∧ 2 ≤ Dfn N ∧
      (1 ≤ subBVCutoff N ∧ subBVCutoff N ≤ Dfn N ∧ 1 ≤ subBVCutoff N) ∧
      ((∀ b ∈ subBVFineBoxes N,
          typeIIBox (concreteU₁ N) (concreteU₂ N) (concreteV₁ N) (concreteV₂ N) b ⊆
            typeIIHyperbolaSet (subBVCutoff N) (subBVCutoff N) (Dfn N) N) ∧
        (subBVFineBoxes N : Set ℕ).PairwiseDisjoint
          (typeIIBox (concreteU₁ N) (concreteU₂ N) (concreteV₁ N) (concreteV₂ N))) ∧
      |oddRoughNonPrimeVonMangoldtSum (Dfn N) (Dfn N) N| <
        (1 / 2000 : ℝ) * twinSieveScale C₂ N ∧
      |vaughanTypeIOddSmoothSum (Dfn N) (R_scale (10 / 100) N)
        (subBVCutoff N) (subBVCutoff N) (Dfn N) N| <
        (1 / 2000 : ℝ) * twinSieveScale C₂ N ∧
      ((triprimeShortPrimeUncovered (Dfn N) (Dfn N) N).card : ℝ) <
        (1 / 4000 : ℝ) * twinSieveScale C₂ N ∧
      (((triprimeSubTopBoxes (Dfn N) (Dfn N) N).biUnion
          (triprimeShortPrimeBoxTriples (Dfn N) N)).card : ℝ) <
        (1 / 4000 : ℝ) * twinSieveScale C₂ N ∧
      crossingCollarMOnePrimeSum (Dfn N) (R_scale (10 / 100) N) (Dfn N) N <
        (1 / 2000 : ℝ) * twinSieveScale C₂ N ∧
      |crossingCollarNonPrimeVonMangoldtSum (Dfn N) (R_scale (10 / 100) N) (Dfn N) N| <
        (1 / 2000 : ℝ) * twinSieveScale C₂ N ∧
      crossingCollarShiftedPrimeSum (Dfn N) (R_scale (10 / 100) N) (Dfn N) N =
        crossingCollarRoughPartSlice 0 (Dfn N) (R_scale (10 / 100) N) (Dfn N) N +
          crossingCollarRoughPartSlice 1 (Dfn N) (R_scale (10 / 100) N) (Dfn N) N +
          crossingCollarRoughPartSlice 2 (Dfn N) (R_scale (10 / 100) N) (Dfn N) N +
          crossingCollarRoughPartSlice 3 (Dfn N) (R_scale (10 / 100) N) (Dfn N) N ∧
      (∑ b ∈ subBVFineBoxes N,
        4 * Real.sqrt ((R_scale (10 / 100) N : ℕ) : ℝ) *
          ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) *
          Real.sqrt ((concreteU₂ N b : ℝ) * (1 + Real.log (concreteU₂ N b : ℝ)) ^ 3)) <
        (1 / 2000 : ℝ) * twinSieveScale C₂ N ∧
      |vaughanTypeIILogDiscSum (Dfn N) (R_scale (10 / 100) N)
        (subBVCutoff N) (subBVCutoff N) (subBVFineBoxes N)
        (concreteU₁ N) (concreteU₂ N) (concreteV₁ N) (concreteV₂ N)| <
        (1 / 2000 : ℝ) * twinSieveScale C₂ N ∧
      |vaughanTypeIIUncoveredSum (Dfn N) (R_scale (10 / 100) N)
        (subBVCutoff N) (subBVCutoff N) (Dfn N) N (subBVFineBoxes N)
        (concreteU₁ N) (concreteU₂ N) (concreteV₁ N) (concreteV₂ N)| <
        (1 / 2000 : ℝ) * twinSieveScale C₂ N ∧
      |vaughanTypeIISmoothBoxFiberSum (Dfn N) (R_scale (10 / 100) N)
        (subBVCutoff N) (subBVCutoff N) (subBVFineBoxes N)
        (concreteU₁ N) (concreteU₂ N) (concreteV₁ N) (concreteV₂ N)| ≤
        (∑ b ∈ subBVFineBoxes N,
          4 * Real.sqrt ((R_scale (10 / 100) N : ℕ) : ℝ) *
            ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) *
            Real.sqrt ((concreteU₂ N b : ℝ) * (1 + Real.log (concreteU₂ N b : ℝ)) ^ 3)) +
        4 * Real.sqrt (N : ℝ) * Real.sqrt (Real.sqrt (N : ℝ)) *
          (1 + Real.log (N : ℝ)) ^ 3 *
          Real.sqrt (Real.sqrt
            (2 * weightedLongInnerTwoPointSqSum (Dfn N) (R_scale (10 / 100) N) N +
              (N : ℝ) / (1 + Real.log (N : ℝ)) ^ 21)) ∧
      4 * Real.sqrt (N : ℝ) * Real.sqrt (Real.sqrt (N : ℝ)) *
          (1 + Real.log (N : ℝ)) ^ 3 *
          Real.sqrt (Real.sqrt
            (4 * (C_ms * (N : ℝ) / (1 + Real.log (N : ℝ)) ^ 21) +
              2 * (N : ℝ) / (1 + Real.log (N : ℝ)) ^ 21)) <
        (1 / 2000 : ℝ) * twinSieveScale C₂ N := by
    filter_upwards [Filter.eventually_ge_atTop 2, hrem_nn, hev_D2,
      eventually_subBVCutoff_UV₀, eventually_subBVFineBoxes_tiling,
      hev_pp, hev_typeI, hev_tri_unc, hev_tri_sub, hev_m1, hev_np, hev_slices,
      hev_diag, hev_logDisc, hev_unc, hev_wdisp, hev_wbud]
      with N hN2 hErem_nn hD2_N ⟨hU₀1, hU₀D, hV₀1, _⟩ htil
        hpp_lt htypeI_lt htri_unc_lt htri_sub_lt hm1_lt hnp_lt hslice_eq
        hdiag_lt hlog_lt hunc_lt hwdisp_le hwbud_lt
    exact ⟨hN2, hErem_nn, hD2_N, ⟨hU₀1, hU₀D, hV₀1⟩, htil,
      hpp_lt, htypeI_lt, htri_unc_lt, htri_sub_lt, hm1_lt.2, hnp_lt, hslice_eq,
      by simpa using hdiag_lt, hlog_lt, hunc_lt, hwdisp_le, hwbud_lt⟩
  refine (hfreq.and_eventually hev_all).mono ?_
  intro N ⟨⟨hDs_lo, hDs_hi, hwf_sum, hlam_nn, hlam_pr, hcand_hi, hsw_main, hbfi, hw2sq, hbud⟩,
    ⟨hN2, hErem_nn, hD2_N, ⟨hU₀1, hU₀D, hV₀1⟩, ⟨hbox_sub, hbox_disj⟩,
      hpp_lt, htypeI_lt, htri_unc_lt, htri_sub_lt, hm1_lt, hnp_lt, hslice_eq,
      hdiag_lt, hlog_lt, hunc_lt, hwdisp_le, hwbud_lt⟩⟩
  have hN1_r : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hDs_ge1_r : (1 : ℝ) ≤ (D_switch N : ℝ) :=
    (Real.one_le_rpow hN1_r (by linarith : 0 ≤ θ_switch - ε)).trans hDs_lo
  have hDs1 : 1 ≤ D_switch N := Nat.one_le_cast.mp hDs_ge1_r
  have hDs_le_fl : D_switch N ≤ ⌊(N : ℝ) ^ θ_switch⌋₊ := Nat.le_floor hDs_hi
  have hwf_lift : IsOddWellFactorableSum J ((N : ℝ) ^ θ_switch) (lamPlus N) :=
    hwf_sum.mono hDs_ge1_r hDs_hi
  have hrem_eq :
      (∑ d ∈ Finset.Icc 1 (D_switch N),
        lamPlus N d *
          ∑ b ∈ triprimeTopBandBoxes (Dfn N) (Dfn N) N,
            triprimeShortPrimeDiscrepancy (Dfn N) N b d) =
      (∑ d ∈ Finset.Icc 1 ⌊(N : ℝ) ^ θ_switch⌋₊,
        lamPlus N d *
          ∑ b ∈ triprimeTopBandBoxes (Dfn N) (Dfn N) N,
            triprimeShortPrimeDiscrepancy (Dfn N) N b d) := by
    refine Finset.sum_subset
      (Finset.Icc_subset_Icc_right hDs_le_fl) fun d hd hnot => ?_
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hgt_nat : D_switch N < d := by
      by_contra hle
      exact hnot (Finset.mem_Icc.mpr ⟨hd1, not_lt.mp hle⟩)
    have hzero : lamPlus N d = 0 := hwf_sum.support_zero d (Or.inr (Nat.cast_lt.mpr hgt_nat))
    rw [hzero, zero_mul]
  have hrem_hi :
      (∑ d ∈ Finset.Icc 1 (D_switch N),
        lamPlus N d *
          ∑ b ∈ triprimeTopBandBoxes (Dfn N) (Dfn N) N,
            triprimeShortPrimeDiscrepancy (Dfn N) N b d) ≤
        (J : ℝ) * E_switch_rem N := by
    rw [hrem_eq]
    exact (le_abs_self _).trans
      (abs_sum_of_isOddWellFactorableSum hErem_nn _ _ hbfi hwf_lift)
  have hT_dec := siftedTriprimeShifts_card_le_topBandMain_add_discrepancy
    (z := Dfn N) (D := Dfn N) (N := N) (by omega : 1 ≤ Dfn N) hDs1 (lamPlus N) hlam_nn hlam_pr
  have hT_hi :
      ((siftedTriprimeShifts (Dfn N) (Dfn N) N).card : ℝ) ≤
        (1 / 2000 : ℝ) * twinSieveScale C₂ N +
          (2 / (θ_switch - ε)) *
            (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)) *
            twinSieveScale C₂ N +
          E_switch_main N + (J : ℝ) * E_switch_rem N := by
    dsimp [Dfn] at htri_unc_lt htri_sub_lt hsw_main hrem_hi hT_dec ⊢
    linarith only [hT_dec, htri_unc_lt, htri_sub_lt, hsw_main, hrem_hi]
  have htypeII_box_hi :
      vaughanTypeIISmoothBoxFiberSum (Dfn N) (R_scale (10 / 100) N)
        (subBVCutoff N) (subBVCutoff N) (subBVFineBoxes N)
        (concreteU₁ N) (concreteU₂ N) (concreteV₁ N) (concreteV₂ N) ≤
        (1 / 1000 : ℝ) * twinSieveScale C₂ N := by
    have hL_nn : (0 : ℝ) ≤ 1 + Real.log (N : ℝ) :=
      add_nonneg zero_le_one (Real.log_nonneg hN1_r)
    have hCms_nn : (0 : ℝ) ≤ C_ms * (N : ℝ) / (1 + Real.log (N : ℝ)) ^ 21 := by positivity
    have hN_div_nn : (0 : ℝ) ≤ (N : ℝ) / (1 + Real.log (N : ℝ)) ^ 21 := by positivity
    have hmono_w :
        4 * Real.sqrt (N : ℝ) * Real.sqrt (Real.sqrt (N : ℝ)) *
            (1 + Real.log (N : ℝ)) ^ 3 *
            Real.sqrt (Real.sqrt
              (2 * weightedLongInnerTwoPointSqSum (Dfn N) (R_scale (10 / 100) N) N +
                (N : ℝ) / (1 + Real.log (N : ℝ)) ^ 21)) ≤
        4 * Real.sqrt (N : ℝ) * Real.sqrt (Real.sqrt (N : ℝ)) *
            (1 + Real.log (N : ℝ)) ^ 3 *
            Real.sqrt (Real.sqrt
              (4 * (C_ms * (N : ℝ) / (1 + Real.log (N : ℝ)) ^ 21) +
                2 * (N : ℝ) / (1 + Real.log (N : ℝ)) ^ 21)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine Real.sqrt_le_sqrt (Real.sqrt_le_sqrt ?_)
      dsimp [Dfn] at hw2sq ⊢
      have : 2 * (N : ℝ) / (1 + Real.log (N : ℝ)) ^ 21 =
          (N : ℝ) / (1 + Real.log (N : ℝ)) ^ 21 + (N : ℝ) / (1 + Real.log (N : ℝ)) ^ 21 := by ring
      linarith only [hw2sq, hCms_nn, hN_div_nn, this]
    have h1 := (le_abs_self _).trans hwdisp_le
    dsimp [Dfn] at h1 hmono_w hdiag_lt hwbud_lt ⊢
    linarith only [h1, hmono_w, hdiag_lt, hwbud_lt]
  have hexact := sum_siftedTwinCandidates_liouville_exact_vaughan_hyperbola
    (Dfn N) (R_scale (10 / 100) N) (subBVCutoff N) (subBVCutoff N) (Dfn N) N
    hD2_N hU₀1 hU₀D hV₀1 (subBVFineBoxes N)
    (concreteU₁ N) (concreteU₂ N) (concreteV₁ N) (concreteV₂ N) hbox_sub hbox_disj
  have hcollar := oddRegimeIIVonMangoldtSum_eq_crossingCollarRegimeIISum
    (Dfn N) (Dfn N) N (one_le_R_scale (10 / 100) N)
  have hregII_split := crossingCollarRegimeIISum_eq_shiftedPrimes_add_mOne_add_nonPrime
    (Dfn N) N (one_le_R_scale (10 / 100) N) (by omega : 1 ≤ Dfn N)
  have hregII_hi :
      crossingCollarRegimeIISum (Dfn N) (R_scale (10 / 100) N) (Dfn N) N +
        E_disc N + 2 * (E_switch_main N + (J : ℝ) * E_switch_rem N) ≤
      (3 / 1000 : ℝ) * twinSieveScale C₂ N := by
    rw [hregII_split]
    dsimp [Dfn] at hslice_eq hm1_lt hnp_lt hbud ⊢
    rw [hslice_eq]
    have hnp_hi := (le_abs_self _).trans hnp_lt.le
    linarith only [hbud, hm1_lt, hnp_hi]
  have htypeI_hi : vaughanTypeIOddSmoothSum (Dfn N) (R_scale (10 / 100) N)
      (subBVCutoff N) (subBVCutoff N) (Dfn N) N ≤ (1 / 2000 : ℝ) * twinSieveScale C₂ N :=
    (le_abs_self _).trans htypeI_lt.le
  have hlog_hi := (le_abs_self _).trans hlog_lt.le
  have hunc_hi := (le_abs_self _).trans hunc_lt.le
  have hpp_lo := (abs_lt.mp hpp_lt).1
  have hcast_sum :
      ((∑ p ∈ siftedTwinCandidates (Dfn N) (Dfn N) N, liouvilleSign (p + 2) : ℤ) : ℝ) =
        ∑ p ∈ siftedTwinCandidates (Dfn N) (Dfn N) N, (liouvilleSign (p + 2) : ℝ) := by
    push_cast; rfl
  have hliouv_upper :
      ((∑ p ∈ siftedTwinCandidates (Dfn N) (Dfn N) N, liouvilleSign (p + 2) : ℤ) : ℝ) +
          E_disc N + 2 * (E_switch_main N + (J : ℝ) * E_switch_rem N) ≤
        (6 / 1000 : ℝ) * twinSieveScale C₂ N := by
    rw [hcast_sum, hexact, hcollar]
    dsimp [Dfn] at htypeI_hi htypeII_box_hi hlog_hi hunc_hi hpp_lo hregII_hi ⊢
    linarith only [htypeI_hi, htypeII_box_hi, hlog_hi, hunc_hi, hpp_lo, hregII_hi]
  have hW_nn : 0 ≤ twinSieveScale C₂ N := by
    unfold twinSieveScale
    exact div_nonneg (by positivity) (sq_nonneg _)
  have h2T : 2 * ((siftedTriprimeShifts (Dfn N) (Dfn N) N).card : ℝ) ≤
      (1 / 1000 : ℝ) * twinSieveScale C₂ N +
        (4 / (θ_switch - ε)) *
          (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)) *
          twinSieveScale C₂ N +
        2 * (E_switch_main N + (J : ℝ) * E_switch_rem N) := by
    have hrew :
        2 * ((2 / (θ_switch - ε)) *
          (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)) *
          twinSieveScale C₂ N) =
        (4 / (θ_switch - ε)) *
          (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)) *
          twinSieveScale C₂ N := by ring
    dsimp [Dfn] at hT_hi ⊢
    linarith only [hT_hi, hrew]
  have hnet_eps : (9 / 1000 : ℝ) ≤
      (pascadiBuchstabDensity (27 / 100) - 4 * ε) -
        (4 / (θ_switch - ε)) *
          (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)) := by
    linarith only [hnet_pos, hε_hi]
  have hmargin_W : (9 / 1000 : ℝ) * twinSieveScale C₂ N ≤
      ((pascadiBuchstabDensity (27 / 100) - 4 * ε) -
        (4 / (θ_switch - ε)) *
          (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100))) *
        twinSieveScale C₂ N :=
    mul_le_mul_of_nonneg_right hnet_eps hW_nn
  dsimp [Dfn] at hcand_hi h2T hliouv_upper ⊢
  linarith only [hcand_hi, h2T, hliouv_upper, hmargin_W]

/-- **Half-Exponent `(1 + log N)^{-23/2}` Two-Point Constant-Shift Progression Corollary**:
Because `positiveShiftBoxFourthMoment = positiveShiftTwoPointSqSum` avoids `L^∞`–`L^1` inflation,
relative saving `η₂ N ≤ C_pt / (1 + log N) ^ (23 / 2 : ℝ)` (cutting the per-progression sufficient
exponent `23` in half while producing the same `O(N / (1 + log N)^21)` weighted mean-square bound
and `O(N / (1 + log N)^{9/4})` fourth-root Type-II off-diagonal bound) on 2-point constant-shift
`+ 2 * h` arithmetic-progression correlations suffices for the Type-II dispersion budget of
`TwinPrimeConjecture` (see
`twinPrimeConjecture_of_splitWellFactorable_expHalf23_twoPoint_and_roughPartSlices` in
`BilinearR1R2CollapseAndLiteratureSieveBridge.lean` for the `IsOddSplitWellFactorable J` +
box-adaptive Maynard-II split upgrade). -/
theorem twinPrimeConjecture_of_expHalf23_twoPoint_topBandMaynardII_and_roughPartSlices
    {C₂ C_BV C_pt θ_switch ε : ℝ} (J : ℕ)
    (hC₂ : 0 < C₂) (hCBV : 0 ≤ C_BV)
    (hθ : 54 / 100 ≤ θ_switch - ε) (hε_hi : ε ≤ 1 / 1000)
    (M_BV : ℕ → ℕ → ℝ)
    (hM_nn : ∀ X d : ℕ, 0 ≤ M_BV X d)
    (hM_ap : ∀ X A d r : ℕ, 1 ≤ d →
      ∀ K ∈ Finset.Ioc A X,
        |∑ k ∈ apIoc A K d r, (liouvilleSign k : ℝ)| ≤ M_BV X d)
    (hbv_liouville : ∀ᶠ X : ℕ in Filter.atTop,
      (∑ d ∈ (Finset.Icc 1 X).filter (fun d => d ^ 3 ≤ X), M_BV X d) ≤
        C_BV * (X : ℝ) / (Real.log (X : ℝ)) ^ 4)
    (η₂ : ℕ → ℝ)
    (hη_nn : ∀ᶠ N : ℕ in Filter.atTop, 0 ≤ η₂ N)
    (hη_hi : ∀ᶠ N : ℕ in Filter.atTop,
      η₂ N ≤ C_pt / (1 + Real.log (N : ℝ)) ^ (23 / 2 : ℝ))
    (D_switch : ℕ → ℕ) (lamPlus : ℕ → ℕ → ℝ)
    (E_disc E_switch_main E_switch_rem : ℕ → ℝ)
    (hrem_nn : ∀ᶠ N : ℕ in Filter.atTop, 0 ≤ E_switch_rem N)
    (hfreq : ∃ᶠ N : ℕ in Filter.atTop,
      (N : ℝ) ^ (θ_switch - ε) ≤ (D_switch N : ℝ) ∧
      (D_switch N : ℝ) ≤ (N : ℝ) ^ θ_switch ∧
      IsOddWellFactorableSum J (D_switch N : ℝ) (lamPlus N) ∧
      (∀ n : ℕ, 1 ≤ n →
        0 ≤ ∑ d ∈ Finset.Icc 1 (D_switch N), if d ∣ n then lamPlus N d else 0) ∧
      (∀ p : ℕ, Nat.Prime p → ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ < p →
        1 ≤ ∑ d ∈ Finset.Icc 1 (D_switch N), if d ∣ p then lamPlus N d else 0) ∧
      ((pascadiBuchstabDensity (27 / 100) - 4 * ε) * twinSieveScale C₂ N - E_disc N) ≤
        ((siftedTwinCandidates ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N).card : ℝ) ∧
      (∑ d ∈ Finset.Icc 1 (D_switch N),
        lamPlus N d *
          ∑ b ∈ triprimeTopBandBoxes ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
              ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N,
            triprimeShortPrimeMainTerm ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N b d) ≤
        (2 / (θ_switch - ε)) *
          (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)) *
          twinSieveScale C₂ N + E_switch_main N ∧
      (∀ lam : ℕ → ℝ, IsOddWellFactorable ((N : ℝ) ^ θ_switch) lam →
        |∑ d ∈ Finset.Icc 1 ⌊(N : ℝ) ^ θ_switch⌋₊,
          lam d *
            ∑ b ∈ triprimeTopBandBoxes ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
                ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N,
              triprimeShortPrimeDiscrepancy ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N b d| ≤
          E_switch_rem N) ∧
      (∀ b ∈ subBVLongInnerFineBoxes N,
        ∀ e ∈ smoothShortOddModuli ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (10 / 100) N),
        ∀ h ∈ Finset.Icc 1 ((concreteU₂ N b - concreteU₁ N b) / e),
        ∀ x ∈ (Finset.Ioc (concreteU₁ N b) (concreteU₂ N b - h * e)).filter
            (fun x => Nat.Coprime x e),
          |∑ m ∈ dividedOutLinearizedProg e x h (concreteV₁ N b) (concreteV₂ N b),
            (liouvilleSign m : ℝ) * (liouvilleSign (m + 2 * h) : ℝ)| ≤
            η₂ N * (((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) / (e : ℝ))) ∧
      (crossingCollarRoughPartSlice 0 ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (10 / 100) N)
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N +
        crossingCollarRoughPartSlice 1 ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (10 / 100) N)
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N +
        crossingCollarRoughPartSlice 2 ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (10 / 100) N)
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N +
        crossingCollarRoughPartSlice 3 ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (10 / 100) N)
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N +
        E_disc N + 2 * (E_switch_main N + (J : ℝ) * E_switch_rem N)) ≤
        (1 / 500 : ℝ) * twinSieveScale C₂ N) :
    TwinPrimeConjecture := by
  have hev_sq := eventually_weightedTwoPointSq_bound_of_expHalf23 (C_pt := C_pt) η₂ hη_nn hη_hi
  refine twinPrimeConjecture_of_twoPointMeanSquare_topBandMaynardII_and_roughPartSlices
    (C_ms := 2 * C_pt ^ 2) J hC₂ hCBV (by positivity) hθ hε_hi
    M_BV hM_nn hM_ap hbv_liouville D_switch lamPlus E_disc E_switch_main E_switch_rem hrem_nn ?_
  refine (hfreq.and_eventually hev_sq).mono ?_
  rintro N ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, hpt, h10⟩, hsq_hi⟩
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, ?_, h10⟩
  exact (weightedLongInnerTwoPointSqSum_le_of_pointwise_twoPoint
    (one_le_R_scale (10 / 100) N) hpt).trans hsq_hi

end TruthMines.TwinPrimeParityBarrier
