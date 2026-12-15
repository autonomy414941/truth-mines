module

public import TruthMines.TwinPrimeParityBarrier.ShortPrimeTriprimeMaynardIIBridge

/-!
# Two-Point Constant-Shift Progression Reduction and Exact 4-Slice Regime-I / Regime-II Duality

This module eliminates **4-point Liouville correlations** (`positiveShiftQuadOffDiag`) completely
from the top-level master reduction to `TwinPrimeConjecture` ($H_1 = 2$), reducing Type-II
off-diagonal dispersion directly to **2-point constant-shift `+ 2 * h` Liouville correlations**
along arithmetic progressions (the exact arity of Matomäki–Radziwiłł–Tao `arXiv:1503.05121`
along progressions of step `q = x * (x + h * e)`), while also proving the exact finite-sum
duality between the four Regime-II `roughOmega` slices `R₀, R₁, R₂, R₃` and the corresponding
Regime-I short-modulus slices:

1. **Divided-Out-`e` Constant-Shift `+ 2 * h` Linearized Progression Collapse
   (`dividedOutProgMap_add_two_mul_eq`, `dividedOutProgMap_eq_affine_ap`,
   `card_dividedOutLinearizedProg`, `sum_dividedOut_liouville_eq_constShift_prog`)**:
   Whenever `1 ≤ e` and `e ∣ (x * y + 2)`,
   `(x + h * e) * ((x * y + 2) / e) = x * ((x * y + 2) / e + h * y) + 2 * h`.
   By complete multiplicativity of `liouvilleSign`, the divided-out-`e` variable-slope 2-point sum
   `∑_{y ∈ (Y₁, Y₂], e ∣ x * y + 2} λ((x * y + 2) / e) * λ((x * y + 2) / e + h * y)` collapses with
   zero error into `λ(x) * λ(x + h * e) * ∑_{m ∈ dividedOutLinearizedProg e x h Y₁ Y₂} λ(m) * λ(m + 2 * h)`,
   where `dividedOutLinearizedProg e x h Y₁ Y₂` is an arithmetic progression of step
   `x * (x + h * e)` and cardinality equal to the residue fiber.

2. **Direct `L^∞`–`L¹` Bridge from 2-Point Shift-Averaged Absolute Correlations to
   `positiveShiftBoxFourthMoment` and `positiveShiftQuadOffDiag`
   (`positiveShiftTwoPointAbsSum_le_trivial`, `positiveShiftBoxFourthMoment_le_twoPointAbsSum`,
   `positiveShiftQuadOffDiag_le_twoPointAbsSum`)**:
   Certifies the exact trivial scale `positiveShiftTwoPointAbsSum ≤ 2 * (ΔX)^2 * (ΔY) / e^2` and
   proves unconditionally for odd `e ≤ Y₂ - Y₁` that
   `positiveShiftQuadOffDiag ≤ positiveShiftBoxFourthMoment ≤ (2 * ΔY / e) * positiveShiftTwoPointAbsSum`,
   so a `(1 + log N)^{-23}` relative 2-point saving transfers **linearly** (with zero squaring loss)
   into the `(1 + log N)^{-23}` fourth-moment dispersion budget.

3. **Exact Finite-Sum Regime-I / Regime-II `roughOmega` Slice Duality (`k = 0, 1, 2, 3`)
   (`roughOmega_div_eq_of_mem_regimeIICrossingPairs`, `crossingCollarRoughPartSlice_zero_duality`,
   `crossingCollarRoughPartSlice_one_duality`, `crossingCollarRoughPartSlice_two_duality`,
   `crossingCollarRoughPartSlice_three_duality`)**:
   Proves unconditionally for `2 ≤ z`, `1 ≤ E₀`, `z ≤ D` (`2 ≤ D`) that:
   - `R₀ + RegI₀ + M₁ = 0`,
   - `R₁ + RegI₁ = -((twinPrimesInWindow D N).card : ℝ)`,
   - `R₂ + RegI₂ = ((siftedSemiprimeShifts z D N).card : ℝ)`,
   - `R₃ + RegI₃ = -((siftedTriprimeShifts z D N).card : ℝ)`.

4. **Upgraded Two-Point Master Reduction (`twinPrimeConjecture_of_twoPointProgShift_shortPrimeMaynardII_and_roughPartSlices`)**:
   Assembles the 2-point constant-shift `+ 2 * h` progression reduction at exponent `23`, the
   short-prime Maynard II `q₁ × (q₂ * q₃)` switched-triprime sieve (`q₁ < N^{2/5}`), the 4-slice
   Regime-II identity `R₀ + R₁ + R₂ + R₃`, and level-`X^{1/3}` 1-point Bombieri–Vinogradov into a
   4-point-free top-level reduction to `TwinPrimeConjecture` ($H_1 = 2$).
-/

@[expose] public section

namespace TruthMines.TwinPrimeParityBarrier

open scoped BigOperators

/-! ### Part 1: Divided-Out-`e` Constant-Shift `+ 2 * h` Linearized Progression Collapse -/

/-- Divided-out-`e` progression linearization map `y ↦ x * ((x * y + 2) / e + h * y)`. -/
def dividedOutProgMap (e x h y : ℕ) : ℕ :=
  x * ((x * y + 2) / e + h * y)

/-- Divided-out-`e` linearized arithmetic progression image of `{y ∈ (Y₁, Y₂] | e ∣ x * y + 2}`. -/
def dividedOutLinearizedProg (e x h Y₁ Y₂ : ℕ) : Finset ℕ :=
  ((Finset.Ioc Y₁ Y₂).filter (fun y => e ∣ (x * y + 2))).image (dividedOutProgMap e x h)

/-- **Exact Divided-Out-`e` Constant-Shift Identity**:
Whenever `1 ≤ e` and `e ∣ (x * y + 2)`,
`(x + h * e) * ((x * y + 2) / e) = dividedOutProgMap e x h y + 2 * h`. -/
theorem dividedOutProgMap_add_two_mul_eq
    {e x h y : ℕ} (he : 1 ≤ e) (hdvd : e ∣ (x * y + 2)) :
    (x + h * e) * ((x * y + 2) / e) = dividedOutProgMap e x h y + 2 * h := by
  unfold dividedOutProgMap
  have hmul : e * ((x * y + 2) / e) = x * y + 2 := Nat.mul_div_cancel' hdvd
  apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < e)
  calc
    e * ((x + h * e) * ((x * y + 2) / e))
        = (x + h * e) * (e * ((x * y + 2) / e)) := by ring
    _ = (x + h * e) * (x * y + 2) := by rw [hmul]
    _ = x * (x * y + 2) + e * (x * h * y + 2 * h) := by ring
    _ = x * (e * ((x * y + 2) / e)) + e * (x * h * y + 2 * h) := by rw [hmul]
    _ = e * (x * ((x * y + 2) / e + h * y) + 2 * h) := by ring

/-- **Explicit Arithmetic-Progression Parameterization of `dividedOutProgMap`**:
For `1 ≤ e`, `Nat.Coprime x e`, `b = partnerModTwo e (x % e)`, and
`c₂ = fiberLinearIntercept e (x + h * e) (x % e)`, every fiber element `y = e * k + b` maps to
`(x * (x + h * e)) * k + x * c₂` (common difference `q = x * (x + h * e)`). -/
theorem dividedOutProgMap_eq_affine_ap
    {e x : ℕ} (he : 1 ≤ e) (hcop : Nat.Coprime x e) (h k : ℕ) :
    let a := x % e
    let b := partnerModTwo e a
    let c₂ := fiberLinearIntercept e (x + h * e) a
    dividedOutProgMap e x h (e * k + b) = (x * (x + h * e)) * k + x * c₂ := by
  dsimp only
  unfold dividedOutProgMap
  have hdet := (positiveShiftLinearForm_det_eq_neg_two_mul he hcop h).2.1 k
  rw [hdet.2]
  ring

/-- `dividedOutProgMap e x h` is injective on `{y : ℕ | e ∣ (x * y + 2)}` when `1 ≤ e` and `1 ≤ x`. -/
theorem injOn_dividedOutProgMap
    {e x : ℕ} (_ : 1 ≤ e) (hx : 1 ≤ x) (h : ℕ) :
    Set.InjOn (dividedOutProgMap e x h) {y : ℕ | e ∣ (x * y + 2)} := by
  intro y₁ hy₁ y₂ hy₂ heq
  unfold dividedOutProgMap at heq
  have hinner : (x * y₁ + 2) / e + h * y₁ = (x * y₂ + 2) / e + h * y₂ :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < x) heq
  have hm₁ : e * ((x * y₁ + 2) / e) = x * y₁ + 2 := Nat.mul_div_cancel' hy₁
  have hm₂ : e * ((x * y₂ + 2) / e) = x * y₂ + 2 := Nat.mul_div_cancel' hy₂
  have hmul_e : (x + e * h) * y₁ + 2 = (x + e * h) * y₂ + 2 := by
    have h1 := congrArg (fun t => e * t) hinner
    simp only [Nat.mul_add, hm₁, hm₂] at h1
    linarith
  have hprod : (x + e * h) * y₁ = (x + e * h) * y₂ := by omega
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < x + e * h) hprod

/-- Exact cardinality preservation of `dividedOutLinearizedProg`. -/
theorem card_dividedOutLinearizedProg
    {e x : ℕ} (he : 1 ≤ e) (hx : 1 ≤ x) (h Y₁ Y₂ : ℕ) :
    (dividedOutLinearizedProg e x h Y₁ Y₂).card =
      ((Finset.Ioc Y₁ Y₂).filter (fun y => e ∣ (x * y + 2))).card := by
  unfold dividedOutLinearizedProg
  refine Finset.card_image_of_injOn ?_
  intro y₁ hy₁ y₂ hy₂ heq
  exact injOn_dividedOutProgMap he hx h
    (Finset.mem_filter.mp hy₁).2 (Finset.mem_filter.mp hy₂).2 heq

/-- Pointwise divided-out-`e` two-point Liouville shift linearization. -/
theorem dividedOut_liouville_pair_eq_constShift
    {e x h y : ℕ} (he : 1 ≤ e) (hx : 1 ≤ x) (hdvd : e ∣ (x * y + 2)) :
    liouvilleSign ((x * y + 2) / e) * liouvilleSign ((x * y + 2) / e + h * y) =
      liouvilleSign x * liouvilleSign (x + h * e) *
        liouvilleSign (dividedOutProgMap e x h y) *
        liouvilleSign (dividedOutProgMap e x h y + 2 * h) := by
  set A := (x * y + 2) / e
  set B := A + h * y
  have hmA : e * A = x * y + 2 := Nat.mul_div_cancel' hdvd
  have hA_ne : A ≠ 0 := by intro h0; rw [h0, mul_zero] at hmA; omega
  have hA_pos : 1 ≤ A := Nat.pos_of_ne_zero hA_ne
  have hB_ne : B ≠ 0 := by dsimp [B]; omega
  have hx_ne : x ≠ 0 := by omega
  have hxh_ne : x + h * e ≠ 0 := by omega
  have hshift := dividedOutProgMap_add_two_mul_eq (h := h) he hdvd
  have hmul₁ : liouvilleSign ((x + h * e) * A) = liouvilleSign (x + h * e) * liouvilleSign A :=
    liouvilleSign_mul hxh_ne hA_ne
  have hmul₂ : liouvilleSign (dividedOutProgMap e x h y) = liouvilleSign x * liouvilleSign B :=
    liouvilleSign_mul hx_ne hB_ne
  rw [← hshift, hmul₁, hmul₂]
  have hsq_x : liouvilleSign x * liouvilleSign x = 1 := liouvilleSign_sq x
  have hsq_xh : liouvilleSign (x + h * e) * liouvilleSign (x + h * e) = 1 :=
    liouvilleSign_sq (x + h * e)
  calc
    liouvilleSign A * liouvilleSign B
        = (liouvilleSign x * liouvilleSign x) *
            (liouvilleSign (x + h * e) * liouvilleSign (x + h * e)) *
            (liouvilleSign A * liouvilleSign B) := by
          rw [hsq_x, hsq_xh]; ring
    _ = liouvilleSign x * liouvilleSign (x + h * e) *
          (liouvilleSign x * liouvilleSign B) *
          (liouvilleSign (x + h * e) * liouvilleSign A) := by ring

/-- **Zero-Error Collapse of Divided-Out-`e` Variable-Slope Correlations to Constant-Shift `+ 2 * h`
Arithmetic-Progression Correlations**:
For `1 ≤ e` and `1 ≤ x`,
`∑_{y ∈ (Y₁, Y₂], e ∣ x * y + 2} λ((x * y + 2) / e) * λ((x * y + 2) / e + h * y) =
  λ(x) * λ(x + h * e) * ∑_{m ∈ dividedOutLinearizedProg e x h Y₁ Y₂} λ(m) * λ(m + 2 * h)`. -/
theorem sum_dividedOut_liouville_eq_constShift_prog
    {e x : ℕ} (he : 1 ≤ e) (hx : 1 ≤ x) (h Y₁ Y₂ : ℕ) :
    (∑ y ∈ (Finset.Ioc Y₁ Y₂).filter (fun y => e ∣ (x * y + 2)),
      (liouvilleSign ((x * y + 2) / e) : ℝ) *
        (liouvilleSign ((x * y + 2) / e + h * y) : ℝ)) =
      (liouvilleSign x : ℝ) * (liouvilleSign (x + h * e) : ℝ) *
        ∑ m ∈ dividedOutLinearizedProg e x h Y₁ Y₂,
          (liouvilleSign m : ℝ) * (liouvilleSign (m + 2 * h) : ℝ) := by
  unfold dividedOutLinearizedProg
  have hinj :
      Set.InjOn (dividedOutProgMap e x h)
        (((Finset.Ioc Y₁ Y₂).filter (fun y => e ∣ (x * y + 2)) : Finset ℕ) : Set ℕ) := by
    intro y₁ hy₁ y₂ hy₂ heq
    exact injOn_dividedOutProgMap he hx h
      (Finset.mem_filter.mp hy₁).2 (Finset.mem_filter.mp hy₂).2 heq
  rw [Finset.sum_image hinj, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy => ?_
  have hdvd : e ∣ (x * y + 2) := (Finset.mem_filter.mp hy).2
  have hpt := dividedOut_liouville_pair_eq_constShift (h := h) he hx hdvd
  have hcast :
      (liouvilleSign ((x * y + 2) / e) : ℝ) *
          (liouvilleSign ((x * y + 2) / e + h * y) : ℝ) =
        (liouvilleSign x : ℝ) * (liouvilleSign (x + h * e) : ℝ) *
          (liouvilleSign (dividedOutProgMap e x h y) : ℝ) *
          (liouvilleSign (dividedOutProgMap e x h y + 2 * h) : ℝ) := by
    exact_mod_cast hpt
  rw [hcast]
  ring

/-! ### Part 2: Direct `L^∞`–`L¹` Bridge from 2-Point Constant-Shift Progression Sums to Fourth-Moment Dispersion -/

/-- **Shift-and-Slope Averaged 2-Point Constant-Shift `+ 2 * h` Progression Absolute Correlation**:
`2 * ∑_{h = 1}^{(X₂ - X₁)/e} ∑_{x ∈ (X₁, X₂ - h * e], gcd(x, e) = 1} |∑_{m ∈ P(e, x, h, Y₁, Y₂)} λ(m) * λ(m + 2 * h)|`.
Unlike `positiveShiftQuadOffDiag` (which is a 4-point correlation), every summand here is an
ordinary **2-point constant-shift `+ 2 * h` Liouville correlation** along an arithmetic progression
of step `x * (x + h * e)` (the progression-sparse analogue of Matomäki–Radziwiłł–Tao
`arXiv:1503.05121`, Theorem 1.1). -/
noncomputable def positiveShiftTwoPointAbsSum (X₁ X₂ Y₁ Y₂ e : ℕ) : ℝ :=
  2 * ∑ h ∈ Finset.Icc 1 ((X₂ - X₁) / e),
    ∑ x ∈ (Finset.Ioc X₁ (X₂ - h * e)).filter (fun x => Nat.Coprime x e),
      |∑ m ∈ dividedOutLinearizedProg e x h Y₁ Y₂,
        (liouvilleSign m : ℝ) * (liouvilleSign (m + 2 * h) : ℝ)|

theorem positiveShiftTwoPointAbsSum_nonneg (X₁ X₂ Y₁ Y₂ e : ℕ) :
    0 ≤ positiveShiftTwoPointAbsSum X₁ X₂ Y₁ Y₂ e :=
  mul_nonneg zero_le_two
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)

/-- Fiber cardinality bound `|((Ioc Y₁ Y₂).filter (e ∣ x * · + 2))| ≤ 2 * (Y₂ - Y₁) / e` for
`1 ≤ e`, `Nat.Coprime x e`, and `e ≤ Y₂ - Y₁`. -/
private theorem card_dvd_mul_add_two_le
    {e x Y₁ Y₂ : ℕ} (he : 1 ≤ e) (hcop : Nat.Coprime x e) (heY : e ≤ Y₂ - Y₁) :
    (((Finset.Ioc Y₁ Y₂).filter (fun y => e ∣ (x * y + 2))).card : ℝ) ≤
      2 * ((Y₂ - Y₁ : ℕ) : ℝ) / (e : ℝ) := by
  have he_pos : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr he
  set a := x % e
  have hcop_a : Nat.Coprime a e := by
    rw [Nat.Coprime]
    let g := Nat.gcd a e
    have hga : g ∣ a := Nat.gcd_dvd_left a e
    have hge : g ∣ e := Nat.gcd_dvd_right a e
    have hgx : g ∣ x := by
      rw [← Nat.div_add_mod x e]
      exact dvd_add (dvd_mul_of_dvd_left hge (x / e)) hga
    have hg1 : g ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd hgx hge
    exact Nat.eq_one_of_dvd_one hg1
  have hfilt_eq :
      (Finset.Ioc Y₁ Y₂).filter (fun y => e ∣ (x * y + 2)) =
        residueFiber (Finset.Ioc Y₁ Y₂) e (partnerModTwo e a) := by
    ext y
    simp only [residueFiber, Finset.mem_filter]
    refine and_congr_right fun _ => ?_
    exact dvd_mul_add_two_iff_partnerModTwo y he hcop_a (Nat.mod_mod x e).symm
  rw [hfilt_eq]
  have hb_lt : partnerModTwo e a < e := partnerModTwo_lt he hcop_a
  have hcb := (card_residueFiber_Ioc_bounds Y₁ Y₂ he hb_lt).2
  have hcb_r : ((residueFiber (Finset.Ioc Y₁ Y₂) e (partnerModTwo e a)).card : ℝ) ≤
      (((Y₂ - Y₁) / e : ℕ) : ℝ) + 1 := by exact_mod_cast hcb
  have hdiv_r : (((Y₂ - Y₁) / e : ℕ) : ℝ) ≤ ((Y₂ - Y₁ : ℕ) : ℝ) / (e : ℝ) := by
    rw [le_div_iff₀ he_pos]
    exact_mod_cast Nat.div_mul_le_self (Y₂ - Y₁) e
  have h1_r : (1 : ℝ) ≤ ((Y₂ - Y₁ : ℕ) : ℝ) / (e : ℝ) := by
    rw [le_div_iff₀ he_pos, one_mul]
    exact Nat.cast_le.mpr heY
  linarith [show 2 * ((Y₂ - Y₁ : ℕ) : ℝ) / (e : ℝ) =
    ((Y₂ - Y₁ : ℕ) : ℝ) / (e : ℝ) + ((Y₂ - Y₁ : ℕ) : ℝ) / (e : ℝ) by ring]

/-- Pointwise `L^∞` bound on each 2-point constant-shift progression correlation:
`|∑_{m ∈ P} λ(m) * λ(m + 2 * h)| ≤ 2 * (Y₂ - Y₁) / e`. -/
theorem abs_sum_dividedOutLinearizedProg_le
    {e x : ℕ} (he : 1 ≤ e) (hx : 1 ≤ x) (hcop : Nat.Coprime x e)
    {Y₁ Y₂ : ℕ} (heY : e ≤ Y₂ - Y₁) (h : ℕ) :
    |∑ m ∈ dividedOutLinearizedProg e x h Y₁ Y₂,
      (liouvilleSign m : ℝ) * (liouvilleSign (m + 2 * h) : ℝ)| ≤
      2 * ((Y₂ - Y₁ : ℕ) : ℝ) / (e : ℝ) := by
  calc
    |∑ m ∈ dividedOutLinearizedProg e x h Y₁ Y₂,
        (liouvilleSign m : ℝ) * (liouvilleSign (m + 2 * h) : ℝ)|
        ≤ ∑ m ∈ dividedOutLinearizedProg e x h Y₁ Y₂,
            |(liouvilleSign m : ℝ) * (liouvilleSign (m + 2 * h) : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ = ∑ _m ∈ dividedOutLinearizedProg e x h Y₁ Y₂, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [abs_mul]
          have h1 : |(liouvilleSign m : ℝ)| = 1 := by
            have hsq := liouvilleSign_cast_sq m
            nlinarith [abs_nonneg (liouvilleSign m : ℝ), sq_abs (liouvilleSign m : ℝ)]
          have h2 : |(liouvilleSign (m + 2 * h) : ℝ)| = 1 := by
            have hsq := liouvilleSign_cast_sq (m + 2 * h)
            nlinarith [abs_nonneg (liouvilleSign (m + 2 * h) : ℝ),
              sq_abs (liouvilleSign (m + 2 * h) : ℝ)]
          rw [h1, h2, one_mul]
    _ = ((dividedOutLinearizedProg e x h Y₁ Y₂).card : ℝ) := by simp
    _ = (((Finset.Ioc Y₁ Y₂).filter (fun y => e ∣ (x * y + 2))).card : ℝ) := by
          rw [card_dividedOutLinearizedProg he hx h Y₁ Y₂]
    _ ≤ 2 * ((Y₂ - Y₁ : ℕ) : ℝ) / (e : ℝ) := card_dvd_mul_add_two_le he hcop heY

/-- **Unconditional Trivial Scale Calibration (`O((ΔX)^2 * ΔY / e^2)`)**:
Certifies that `((X₂ - X₁)^2 * (Y₂ - Y₁)) / e^2` is the exact trivial scale of
`positiveShiftTwoPointAbsSum` whenever `1 ≤ e` and `e ≤ Y₂ - Y₁`. -/
theorem positiveShiftTwoPointAbsSum_le_trivial
    {X₁ X₂ Y₁ Y₂ e : ℕ} (he : 1 ≤ e) (heY : e ≤ Y₂ - Y₁) :
    positiveShiftTwoPointAbsSum X₁ X₂ Y₁ Y₂ e ≤
      4 * (((X₂ - X₁ : ℕ) : ℝ) ^ 2 * ((Y₂ - Y₁ : ℕ) : ℝ)) / (e : ℝ) ^ 2 := by
  have he_pos : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr he
  unfold positiveShiftTwoPointAbsSum
  have hinner : ∀ h ∈ Finset.Icc 1 ((X₂ - X₁) / e),
      (∑ x ∈ (Finset.Ioc X₁ (X₂ - h * e)).filter (fun x => Nat.Coprime x e),
        |∑ m ∈ dividedOutLinearizedProg e x h Y₁ Y₂,
          (liouvilleSign m : ℝ) * (liouvilleSign (m + 2 * h) : ℝ)|) ≤
        ((X₂ - X₁ : ℕ) : ℝ) * (2 * ((Y₂ - Y₁ : ℕ) : ℝ) / (e : ℝ)) := by
    intro h _
    calc
      (∑ x ∈ (Finset.Ioc X₁ (X₂ - h * e)).filter (fun x => Nat.Coprime x e),
          |∑ m ∈ dividedOutLinearizedProg e x h Y₁ Y₂,
            (liouvilleSign m : ℝ) * (liouvilleSign (m + 2 * h) : ℝ)|)
          ≤ ∑ _x ∈ (Finset.Ioc X₁ (X₂ - h * e)).filter (fun x => Nat.Coprime x e),
              (2 * ((Y₂ - Y₁ : ℕ) : ℝ) / (e : ℝ)) := by
            refine Finset.sum_le_sum fun x hx => ?_
            rcases Finset.mem_filter.mp hx with ⟨hx_ioc, hcop⟩
            have hx1 : 1 ≤ x := by have := (Finset.mem_Ioc.mp hx_ioc).1; omega
            exact abs_sum_dividedOutLinearizedProg_le he hx1 hcop heY h
      _ = (((Finset.Ioc X₁ (X₂ - h * e)).filter (fun x => Nat.Coprime x e)).card : ℝ) *
            (2 * ((Y₂ - Y₁ : ℕ) : ℝ) / (e : ℝ)) := by simp
      _ ≤ ((X₂ - X₁ : ℕ) : ℝ) * (2 * ((Y₂ - Y₁ : ℕ) : ℝ) / (e : ℝ)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hc1 : ((Finset.Ioc X₁ (X₂ - h * e)).filter (fun x => Nat.Coprime x e)).card ≤
                (Finset.Ioc X₁ (X₂ - h * e)).card := Finset.card_filter_le _ _
            have hc2 : (Finset.Ioc X₁ (X₂ - h * e)).card ≤ X₂ - X₁ := by
              rw [Nat.card_Ioc]; omega
            exact Nat.cast_le.mpr (hc1.trans hc2)
  have hsum_h :
      (∑ h ∈ Finset.Icc 1 ((X₂ - X₁) / e),
        ∑ x ∈ (Finset.Ioc X₁ (X₂ - h * e)).filter (fun x => Nat.Coprime x e),
          |∑ m ∈ dividedOutLinearizedProg e x h Y₁ Y₂,
            (liouvilleSign m : ℝ) * (liouvilleSign (m + 2 * h) : ℝ)|) ≤
        (((X₂ - X₁) / e : ℕ) : ℝ) *
          (((X₂ - X₁ : ℕ) : ℝ) * (2 * ((Y₂ - Y₁ : ℕ) : ℝ) / (e : ℝ))) := by
    calc
      _ ≤ ∑ _h ∈ Finset.Icc 1 ((X₂ - X₁) / e),
            (((X₂ - X₁ : ℕ) : ℝ) * (2 * ((Y₂ - Y₁ : ℕ) : ℝ) / (e : ℝ))) :=
          Finset.sum_le_sum hinner
      _ = (((X₂ - X₁) / e : ℕ) : ℝ) *
            (((X₂ - X₁ : ℕ) : ℝ) * (2 * ((Y₂ - Y₁ : ℕ) : ℝ) / (e : ℝ))) := by
          simp [Nat.card_Icc]
  have hdiv_r : (((X₂ - X₁) / e : ℕ) : ℝ) ≤ ((X₂ - X₁ : ℕ) : ℝ) / (e : ℝ) := by
    rw [le_div_iff₀ he_pos]
    exact_mod_cast Nat.div_mul_le_self (X₂ - X₁) e
  calc
    2 * ∑ h ∈ Finset.Icc 1 ((X₂ - X₁) / e),
        ∑ x ∈ (Finset.Ioc X₁ (X₂ - h * e)).filter (fun x => Nat.Coprime x e),
          |∑ m ∈ dividedOutLinearizedProg e x h Y₁ Y₂,
            (liouvilleSign m : ℝ) * (liouvilleSign (m + 2 * h) : ℝ)|
        ≤ 2 * ((((X₂ - X₁) / e : ℕ) : ℝ) *
            (((X₂ - X₁ : ℕ) : ℝ) * (2 * ((Y₂ - Y₁ : ℕ) : ℝ) / (e : ℝ)))) :=
          mul_le_mul_of_nonneg_left hsum_h zero_le_two
    _ ≤ 2 * ((((X₂ - X₁ : ℕ) : ℝ) / (e : ℝ)) *
          (((X₂ - X₁ : ℕ) : ℝ) * (2 * ((Y₂ - Y₁ : ℕ) : ℝ) / (e : ℝ)))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hdiv_r (by positivity)) zero_le_two
    _ = 4 * (((X₂ - X₁ : ℕ) : ℝ) ^ 2 * ((Y₂ - Y₁ : ℕ) : ℝ)) / (e : ℝ) ^ 2 := by
          field_simp [he_pos.ne']; ring

/-- **Direct `L^∞`–`L¹` Reduction from `positiveShiftBoxFourthMoment` to 2-Point Constant-Shift
Progression Correlations**:
For odd `e` (`e % 2 = 1`) with `e ≤ Y₂ - Y₁`,
`positiveShiftBoxFourthMoment X₁ X₂ Y₁ Y₂ e ≤
  (2 * (Y₂ - Y₁) / e) * positiveShiftTwoPointAbsSum X₁ X₂ Y₁ Y₂ e`. -/
theorem positiveShiftBoxFourthMoment_le_twoPointAbsSum
    {X₁ X₂ Y₁ Y₂ e : ℕ} (hodd : e % 2 = 1) (heY : e ≤ Y₂ - Y₁) :
    positiveShiftBoxFourthMoment X₁ X₂ Y₁ Y₂ e ≤
      (2 * ((Y₂ - Y₁ : ℕ) : ℝ) / (e : ℝ)) * positiveShiftTwoPointAbsSum X₁ X₂ Y₁ Y₂ e := by
  have he : 1 ≤ e := by omega
  unfold positiveShiftBoxFourthMoment positiveShiftTwoPointAbsSum
  rw [← mul_assoc, mul_comm (2 * ((Y₂ - Y₁ : ℕ) : ℝ) / (e : ℝ)) 2, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun h _ => ?_
  -- Restrict `x ∈ Ioc X₁ (X₂ - h * e)` to `Nat.Coprime x e`:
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
  rw [hcop_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun x hx => ?_
  rcases Finset.mem_filter.mp hx with ⟨hx_ioc, hcop⟩
  have hx1 : 1 ≤ x := by have := (Finset.mem_Ioc.mp hx_ioc).1; omega
  rw [sum_dividedOut_liouville_eq_constShift_prog he hx1 h Y₁ Y₂]
  set S := ∑ m ∈ dividedOutLinearizedProg e x h Y₁ Y₂,
    (liouvilleSign m : ℝ) * (liouvilleSign (m + 2 * h) : ℝ)
  have hsign_sq : ((liouvilleSign x : ℝ) * (liouvilleSign (x + h * e) : ℝ)) ^ 2 = 1 := by
    rw [mul_pow, liouvilleSign_cast_sq, liouvilleSign_cast_sq, one_mul]
  have hsq_eq : ((liouvilleSign x : ℝ) * (liouvilleSign (x + h * e) : ℝ) * S) ^ 2 = |S| * |S| := by
    rw [mul_pow, hsign_sq, one_mul, ← sq_abs, sq]
  rw [hsq_eq]
  exact mul_le_mul_of_nonneg_right
    (abs_sum_dividedOutLinearizedProg_le he hx1 hcop heY h) (abs_nonneg S)

/-- **Elimination of 4-Point Correlations (`positiveShiftQuadOffDiag ≤ (2 ΔY / e) * positiveShiftTwoPointAbsSum`)**:
Since `0 ≤ positiveShiftRandomWalkDiag`, bounding the 2-point constant-shift progression sum
`positiveShiftTwoPointAbsSum` directly dominates `positiveShiftQuadOffDiag`. -/
theorem positiveShiftQuadOffDiag_le_twoPointAbsSum
    {X₁ X₂ Y₁ Y₂ e : ℕ} (hodd : e % 2 = 1) (heY : e ≤ Y₂ - Y₁) :
    positiveShiftQuadOffDiag X₁ X₂ Y₁ Y₂ e ≤
      (2 * ((Y₂ - Y₁ : ℕ) : ℝ) / (e : ℝ)) * positiveShiftTwoPointAbsSum X₁ X₂ Y₁ Y₂ e := by
  have hsplit := positiveShiftBoxFourthMoment_eq_diag_add_quadOffDiag X₁ X₂ Y₁ Y₂ hodd
  have hdiag_nn : 0 ≤ positiveShiftRandomWalkDiag X₁ X₂ Y₁ Y₂ e :=
    mul_nonneg zero_le_two
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
  have hbox := positiveShiftBoxFourthMoment_le_twoPointAbsSum
    (X₁ := X₁) (X₂ := X₂) hodd heY
  linarith

/-! ### Part 3: Exact Finite-Sum Regime-I / Regime-II `roughOmega` Slice Duality (`k = 0, 1, 2, 3`) -/

/-- Exact additivity of `roughOmega z` on nonzero naturals. -/
theorem roughOmega_mul (z : ℕ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    roughOmega z (a * b) = roughOmega z a + roughOmega z b := by
  unfold roughOmega
  have hperm := (Nat.perm_primeFactorsList_mul ha hb).filter (fun p => decide (z ≤ p))
  rw [hperm.length_eq, List.filter_append, List.length_append]

/-- Any nonzero natural whose prime factors are all `< z` has `roughOmega z a = 0`. -/
private theorem roughOmega_eq_zero_of_lt_z
    {z a : ℕ} (hall : ∀ p : ℕ, p.Prime → p ∣ a → p < z) :
    roughOmega z a = 0 := by
  unfold roughOmega
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro p hp
  have hp_pr : p.Prime := Nat.prime_of_mem_primeFactorsList hp
  have hp_dvd : p ∣ a := Nat.dvd_of_mem_primeFactorsList hp
  have hlt : p < z := hall p hp_pr hp_dvd
  simp [show ¬ (z ≤ p) by omega]

/-- Whenever `IsRough z m`, every prime factor of `m` is `≥ z`, so `roughOmega z m = bigOmega m`. -/
theorem roughOmega_eq_bigOmega_of_isRough {z m : ℕ} (hr : IsRough z m) :
    roughOmega z m = bigOmega m := by
  unfold roughOmega bigOmega
  have hfilt : m.primeFactorsList.filter (fun p => decide (z ≤ p)) = m.primeFactorsList := by
    rw [List.filter_eq_self]
    intro p hp
    have hp_pr : p.Prime := Nat.prime_of_mem_primeFactorsList hp
    have hp_dvd : p ∣ m := Nat.dvd_of_mem_primeFactorsList hp
    simp [hr p hp_pr hp_dvd]
  rw [hfilt]

/-- **Invariance of `roughOmega z` Under Division by Any Crossing-Collar Modulus `(d, q)`**:
For `dq ∈ regimeIICrossingPairs z E₀` dividing `k₀ ≠ 0`, since all prime factors of `dq.1 * dq.2`
are strictly `< z`, `roughOmega z (k₀ / (dq.1 * dq.2)) = roughOmega z k₀`. -/
theorem roughOmega_div_eq_of_mem_regimeIICrossingPairs
    {z E₀ k₀ : ℕ} {dq : ℕ × ℕ}
    (hdq : dq ∈ regimeIICrossingPairs z E₀) (hk₀ : k₀ ≠ 0) (hdvd : dq.1 * dq.2 ∣ k₀) :
    roughOmega z (k₀ / (dq.1 * dq.2)) = roughOmega z k₀ := by
  rcases dq with ⟨d, q⟩
  rcases mem_regimeIICrossingPairs_modulus_bounds hdq with
    ⟨hd1, _, _, hq_pr, _, hmp, hqz, _⟩
  have hdq_ne : d * q ≠ 0 := Nat.mul_ne_zero (by omega) hq_pr.ne_zero
  have hmul : (d * q) * (k₀ / (d * q)) = k₀ := Nat.mul_div_cancel' hdvd
  have hm_ne : k₀ / (d * q) ≠ 0 := by intro h0; rw [h0, mul_zero] at hmul; exact hk₀ hmul.symm
  have hdq_zero : roughOmega z (d * q) = 0 := by
    refine roughOmega_eq_zero_of_lt_z fun p hp hpdq => ?_
    rcases hp.dvd_mul.mp hpdq with hpd | hpq
    · exact lt_of_le_of_lt (le_maxPrimeFac_of_prime_dvd hd1 hp hpd) (lt_trans hmp hqz)
    · have heq := ((Nat.dvd_prime hq_pr).mp hpq).resolve_left hp.ne_one
      omega
  calc
    roughOmega z (k₀ / (d * q))
        = roughOmega z (d * q) + roughOmega z (k₀ / (d * q)) := by rw [hdq_zero, zero_add]
    _ = roughOmega z ((d * q) * (k₀ / (d * q))) := (roughOmega_mul z hdq_ne hm_ne).symm
    _ = roughOmega z k₀ := by rw [hmul]

/-- **The `k`-th Rough-Part Multiplicity Slice `RegI_k` of Short-Modulus `hyperbolaRegimeI`**:
Sums `(hyperbolaRegimeI z E₀ (p + 2) : ℝ)` across primes `p ∈ (D, N]` with
`roughOmega z (p + 2) = k`. Note that summing `RegI_k` over all `k` recovers the unrestricted
short-modulus Regime-I prime sum (where the `roughOmega` constraint disappears completely so
Vaughan's identity applies). -/
noncomputable def regimeIShiftedPrimeSlice (k z E₀ D N : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Ioc D N).filter (fun p => Nat.Prime p ∧ roughOmega z (p + 2) = k),
    (hyperbolaRegimeI z E₀ (p + 2) : ℝ)

/-- Pointwise evaluation of `(oddHyperbolaRegimeII z E₀ k₀ : ℝ)` via `collarSiftedLiouville`. -/
private theorem oddHyperbolaRegimeII_cast_eq_sum_crossingPairs
    {z E₀ k₀ : ℕ} (hE₀ : 1 ≤ E₀) (hk₀ : 1 ≤ k₀) :
    (oddHyperbolaRegimeII z E₀ k₀ : ℝ) =
      ∑ dq ∈ regimeIICrossingPairs z E₀,
        if dq.1 * dq.2 ∣ k₀ then
          (collarSiftedLiouville (regimeIIPrefixCutoff E₀ dq.1) dq.2
            (k₀ / (dq.1 * dq.2)) : ℝ)
        else 0 := by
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
        rcases Finset.mem_Ioo.mp hr_Ioo with ⟨hP_lt_r, hr_lt_q⟩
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

/-- For `1 ≤ k`, `2 ≤ z`, and `1 ≤ E₀`, `crossingCollarRoughPartSlice k z E₀ D N` equals
`∑_{p ∈ (D, N] prime, roughOmega z (p + 2) = k} (oddHyperbolaRegimeII z E₀ (p + 2) : ℝ)`. -/
private theorem crossingCollarRoughPartSlice_eq_sum_oddHyperbolaRegimeII
    {k z E₀ D : ℕ} (hk : 1 ≤ k) (hz : 2 ≤ z) (hE₀ : 1 ≤ E₀) (N : ℕ) :
    crossingCollarRoughPartSlice k z E₀ D N =
      ∑ p ∈ (Finset.Ioc D N).filter (fun p => Nat.Prime p ∧ roughOmega z (p + 2) = k),
        (oddHyperbolaRegimeII z E₀ (p + 2) : ℝ) := by
  classical
  let P_k := (Finset.Ioc D N).filter (fun p => Nat.Prime p ∧ roughOmega z (p + 2) = k)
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
      rw [oddHyperbolaRegimeII_cast_eq_sum_crossingPairs hE₀ (by omega : 1 ≤ p + 2)]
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

open Classical in
/-- For any odd prime `p > D ≥ 2`, `(hyperbolaRegimeI z E₀ (p + 2) : ℝ) +
(oddHyperbolaRegimeII z E₀ (p + 2) : ℝ) = if IsRough z (p + 2) then (liouvilleSign (p + 2) : ℝ) else 0`. -/
private theorem hyperbolaRegimeI_add_oddRegimeII_of_oddPrime
    {z E₀ p : ℕ} (hp_pr : Nat.Prime p) (hp_gt2 : 2 < p) :
    (hyperbolaRegimeI z E₀ (p + 2) : ℝ) + (oddHyperbolaRegimeII z E₀ (p + 2) : ℝ) =
      if IsRough z (p + 2) then (liouvilleSign (p + 2) : ℝ) else 0 := by
  have hp_odd : p % 2 = 1 := by
    rcases hp_pr.eq_two_or_odd with rfl | hodd
    · omega
    · exact hodd
  have hk_odd : (p + 2) % 2 = 1 := by omega
  have h1 := rough_liouvilleSign_eq_hyperbolaRegimeI_add_regimeII z E₀ (by omega : 1 ≤ p + 2)
  have h2 := (oddSieveWeight_smoothShortOddModuli_eq_hyperbolaRegimeI_of_odd z E₀
    (by omega : 1 ≤ p + 2) hk_odd).2
  rw [← h2] at h1
  have hcast :
      ((if IsRough z (p + 2) then liouvilleSign (p + 2) else 0 : ℤ) : ℝ) =
        (hyperbolaRegimeI z E₀ (p + 2) : ℝ) + (oddHyperbolaRegimeII z E₀ (p + 2) : ℝ) := by
    exact_mod_cast h1
  rw [← hcast]
  by_cases hr : IsRough z (p + 2) <;> simp [hr]

/-- **Exact `k = 0` Slice Duality (`R₀ + RegI₀ + M₁ = 0`)**:
For every `z : ℕ`, `1 ≤ E₀`, and `2 ≤ D`, the `z`-smooth shifted-prime slice `R₀`, the
short-modulus slice `RegI₀`, and `crossingCollarMOnePrimeSum` sum identically to `0`. -/
theorem crossingCollarRoughPartSlice_zero_duality
    (z : ℕ) {E₀ D : ℕ} (hE₀ : 1 ≤ E₀) (hD : 2 ≤ D) (N : ℕ) :
    crossingCollarRoughPartSlice 0 z E₀ D N +
      regimeIShiftedPrimeSlice 0 z E₀ D N +
      crossingCollarMOnePrimeSum z E₀ D N = 0 := by
  classical
  let P_0 := (Finset.Ioc D N).filter (fun p => Nat.Prime p ∧ roughOmega z (p + 2) = 0)
  -- First show `R₀ + M₁ = ∑_{p ∈ P_0} (oddHyperbolaRegimeII z E₀ (p + 2) : ℝ)`:
  have hR0_M1 :
      crossingCollarRoughPartSlice 0 z E₀ D N + crossingCollarMOnePrimeSum z E₀ D N =
        ∑ p ∈ P_0, (oddHyperbolaRegimeII z E₀ (p + 2) : ℝ) := by
    have hrhs :
        (∑ p ∈ P_0, (oddHyperbolaRegimeII z E₀ (p + 2) : ℝ)) =
          ∑ dq ∈ regimeIICrossingPairs z E₀,
            ∑ p ∈ P_0.filter (fun p => dq.1 * dq.2 ∣ (p + 2)),
              (collarSiftedLiouville (regimeIIPrefixCutoff E₀ dq.1) dq.2
                ((p + 2) / (dq.1 * dq.2)) : ℝ) := by
      have hpt : ∀ p ∈ P_0,
          (oddHyperbolaRegimeII z E₀ (p + 2) : ℝ) =
            ∑ dq ∈ regimeIICrossingPairs z E₀,
              if dq.1 * dq.2 ∣ (p + 2) then
                (collarSiftedLiouville (regimeIIPrefixCutoff E₀ dq.1) dq.2
                  ((p + 2) / (dq.1 * dq.2)) : ℝ)
              else 0 := by
        intro p _
        exact oddHyperbolaRegimeII_cast_eq_sum_crossingPairs hE₀ (by omega)
      rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
      refine Finset.sum_congr rfl fun dq _ => ?_
      rw [← Finset.sum_filter]
    rw [hrhs]
    unfold crossingCollarRoughPartSlice crossingCollarMOnePrimeSum
    simp only [pow_zero, one_mul]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun dq hdq => ?_
    -- Split `P_0.filter (dq ∣ p + 2)` into `dq < p + 2` and `¬ (dq < p + 2)` (`dq = p + 2`):
    let S_dq := P_0.filter (fun p => dq.1 * dq.2 ∣ (p + 2))
    let f_dq : ℕ → ℝ := fun p =>
      (collarSiftedLiouville (regimeIIPrefixCutoff E₀ dq.1) dq.2
        ((p + 2) / (dq.1 * dq.2)) : ℝ)
    have hsplit := (Finset.sum_filter_add_sum_filter_not S_dq
      (fun p => dq.1 * dq.2 < p + 2) f_dq).symm
    change _ + _ = ∑ p ∈ S_dq, f_dq p
    rw [hsplit]
    congr 1
    · have hset :
          (Finset.Ioc D N).filter
              (fun p => Nat.Prime p ∧ dq.1 * dq.2 ∣ (p + 2) ∧ dq.1 * dq.2 < p + 2 ∧
                roughOmega z ((p + 2) / (dq.1 * dq.2)) = 0) =
            S_dq.filter (fun p => dq.1 * dq.2 < p + 2) := by
        ext p
        simp only [S_dq, P_0, Finset.mem_filter]
        constructor
        · rintro ⟨hp_ioc, hp_pr, hdvd, hlt, hω_div⟩
          have hω_p := (roughOmega_div_eq_of_mem_regimeIICrossingPairs hdq (by omega) hdvd).symm.trans hω_div
          exact ⟨⟨⟨hp_ioc, hp_pr, hω_p⟩, hdvd⟩, hlt⟩
        · rintro ⟨⟨⟨hp_ioc, hp_pr, hω_p⟩, hdvd⟩, hlt⟩
          have hω_div := (roughOmega_div_eq_of_mem_regimeIICrossingPairs hdq (by omega) hdvd).trans hω_p
          exact ⟨hp_ioc, hp_pr, hdvd, hlt, hω_div⟩
      rw [hset]
      refine Finset.sum_congr rfl fun p hp => ?_
      rcases Finset.mem_filter.mp hp with ⟨hS, _⟩
      rcases Finset.mem_filter.mp hS with ⟨hP, hdvd⟩
      have hω_p : roughOmega z (p + 2) = 0 := (Finset.mem_filter.mp hP).2.2
      have hqz : dq.2 < z := (mem_regimeIICrossingPairs_modulus_bounds hdq).2.2.2.2.2.2.1
      have hmul : (dq.1 * dq.2) * ((p + 2) / (dq.1 * dq.2)) = p + 2 := Nat.mul_div_cancel' hdvd
      have hm_ne : (p + 2) / (dq.1 * dq.2) ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hmul; omega
      have hω_div : roughOmega z ((p + 2) / (dq.1 * dq.2)) = 0 :=
        (roughOmega_div_eq_of_mem_regimeIICrossingPairs hdq (by omega) hdvd).trans hω_p
      have hfac := collarSiftedLiouville_eq_smoothPart_mul_sign
        (P := regimeIIPrefixCutoff E₀ dq.1) hqz hm_ne
      rw [hω_div, pow_zero, one_mul] at hfac
      dsimp [f_dq]
      exact_mod_cast hfac.symm
    · -- Match the `m = 1` term (`dq.1 * dq.2 = p + 2`):
      by_cases hmem : dq.1 * dq.2 - 2 ∈ (Finset.Ioc D N).filter Nat.Prime
      · simp only [hmem, ↓reduceIte]
        set p₀ := dq.1 * dq.2 - 2
        rcases Finset.mem_filter.mp hmem with ⟨hp₀_ioc, hp₀_pr⟩
        have hp₀_gt2 : 2 < p₀ := lt_of_le_of_lt hD (Finset.mem_Ioc.mp hp₀_ioc).1
        have hdq_eq : dq.1 * dq.2 = p₀ + 2 := by dsimp [p₀]; omega
        have hdq_pos : 0 < dq.1 * dq.2 := by omega
        have hω₀ : roughOmega z (p₀ + 2) = 0 := by
          have h1 := roughOmega_div_eq_of_mem_regimeIICrossingPairs hdq (by omega : p₀ + 2 ≠ 0)
            (by rw [hdq_eq])
          have hdiv1 : (p₀ + 2) / (dq.1 * dq.2) = 1 := by
            rw [← hdq_eq]; exact Nat.div_self hdq_pos
          rw [hdiv1] at h1
          have hω_one : roughOmega z 1 = 0 := by unfold roughOmega; simp
          exact h1.symm.trans hω_one
        have hsingle : S_dq.filter (fun p => ¬ dq.1 * dq.2 < p + 2) = {p₀} := by
          ext p
          simp only [S_dq, P_0, Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨⟨_, hdvd⟩, hnot_lt⟩
            have hle : dq.1 * dq.2 ≤ p + 2 := Nat.le_of_dvd (by omega) hdvd
            omega
          · rintro rfl
            exact ⟨⟨⟨hp₀_ioc, hp₀_pr, hω₀⟩, by rw [hdq_eq]⟩, by omega⟩
        rw [hsingle, Finset.sum_singleton]
        dsimp [f_dq]
        rw [← hdq_eq, Nat.div_self hdq_pos, collarSiftedLiouville_one]
        norm_num
      · simp only [hmem, ↓reduceIte]
        have hempty : S_dq.filter (fun p => ¬ dq.1 * dq.2 < p + 2) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro p hp hnot_lt
          rcases Finset.mem_filter.mp hp with ⟨hP, hdvd⟩
          rcases Finset.mem_filter.mp hP with ⟨hp_ioc, hp_pr, _⟩
          have hle : dq.1 * dq.2 ≤ p + 2 := Nat.le_of_dvd (by omega) hdvd
          have heq : dq.1 * dq.2 - 2 = p := by omega
          exact hmem (heq ▸ Finset.mem_filter.mpr ⟨hp_ioc, hp_pr⟩)
        rw [hempty, Finset.sum_empty]
  have hrearr :
      crossingCollarRoughPartSlice 0 z E₀ D N +
          regimeIShiftedPrimeSlice 0 z E₀ D N +
          crossingCollarMOnePrimeSum z E₀ D N =
        regimeIShiftedPrimeSlice 0 z E₀ D N +
          (crossingCollarRoughPartSlice 0 z E₀ D N + crossingCollarMOnePrimeSum z E₀ D N) := by ring
  rw [hrearr, hR0_M1]
  unfold regimeIShiftedPrimeSlice
  change (∑ p ∈ P_0, _) + (∑ p ∈ P_0, _) = 0
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun p hp => ?_
  rcases Finset.mem_filter.mp hp with ⟨hp_ioc, hp_pr, hω0⟩
  have hp_gt2 : 2 < p := lt_of_le_of_lt hD (Finset.mem_Ioc.mp hp_ioc).1
  rw [hyperbolaRegimeI_add_oddRegimeII_of_oddPrime hp_pr hp_gt2]
  have hnot_rough : ¬ IsRough z (p + 2) := by
    intro hr
    have hbig : bigOmega (p + 2) = 0 := (roughOmega_eq_bigOmega_of_isRough hr).symm.trans hω0
    have hpos : 1 ≤ bigOmega (p + 2) := bigOmega_pos_of_two_le (by omega)
    omega
  simp [hnot_rough]

/-- **Exact `k = 1` Slice Duality (`R₁ + RegI₁ = -|twinPrimesInWindow D N|`)**:
For `2 ≤ z`, `1 ≤ E₀`, and `z ≤ D`, `crossingCollarRoughPartSlice 1` and `regimeIShiftedPrimeSlice 1`
sum identically to `-((twinPrimesInWindow D N).card : ℝ)`. -/
theorem crossingCollarRoughPartSlice_one_duality
    {z E₀ D : ℕ} (hz : 2 ≤ z) (hE₀ : 1 ≤ E₀) (hD : z ≤ D) (N : ℕ) :
    crossingCollarRoughPartSlice 1 z E₀ D N +
      regimeIShiftedPrimeSlice 1 z E₀ D N =
      -((twinPrimesInWindow D N).card : ℝ) := by
  classical
  have hD2 : 2 ≤ D := le_trans hz hD
  rw [crossingCollarRoughPartSlice_eq_sum_oddHyperbolaRegimeII (by decide) hz hE₀ N,
    add_comm]
  unfold regimeIShiftedPrimeSlice
  let P_1 := (Finset.Ioc D N).filter (fun p => Nat.Prime p ∧ roughOmega z (p + 2) = 1)
  change (∑ p ∈ P_1, _) + (∑ p ∈ P_1, _) = _
  rw [← Finset.sum_add_distrib]
  have hpt : ∀ p ∈ P_1,
      (hyperbolaRegimeI z E₀ (p + 2) : ℝ) + (oddHyperbolaRegimeII z E₀ (p + 2) : ℝ) =
        if IsRough z (p + 2) then (-1 : ℝ) else 0 := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hp_ioc, hp_pr, hω1⟩
    have hp_gt2 : 2 < p := lt_of_le_of_lt hD2 (Finset.mem_Ioc.mp hp_ioc).1
    rw [hyperbolaRegimeI_add_oddRegimeII_of_oddPrime hp_pr hp_gt2]
    by_cases hr : IsRough z (p + 2)
    · simp only [hr, ↓reduceIte]
      have hbig : bigOmega (p + 2) = 1 := (roughOmega_eq_bigOmega_of_isRough hr).symm.trans hω1
      unfold liouvilleSign
      rw [hbig]; norm_num
    · simp [hr]
  rw [Finset.sum_congr rfl hpt, ← Finset.sum_filter]
  have hset : P_1.filter (fun p => IsRough z (p + 2)) = twinPrimesInWindow D N := by
    ext p
    simp only [P_1, twinPrimesInWindow, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hp_ioc, hp_pr, hω1⟩, hr⟩
      have hbig : bigOmega (p + 2) = 1 := (roughOmega_eq_bigOmega_of_isRough hr).symm.trans hω1
      have hp2_pr : Nat.Prime (p + 2) :=
        (natPrime_iff_bigOmega_eq_one (by omega : 2 ≤ p + 2)).mpr hbig
      exact ⟨hp_ioc, hp_pr, hp2_pr⟩
    · rintro ⟨hp_ioc, hp_pr, hp2_pr⟩
      have hp_gtD : D < p := (Finset.mem_Ioc.mp hp_ioc).1
      have hr : IsRough z (p + 2) := by
        intro q hq hqdvd
        have heq := ((Nat.dvd_prime hp2_pr).mp hqdvd).resolve_left hq.ne_one
        omega
      have hbig : bigOmega (p + 2) = 1 :=
        (natPrime_iff_bigOmega_eq_one (by omega : 2 ≤ p + 2)).mp hp2_pr
      have hω1 : roughOmega z (p + 2) = 1 := (roughOmega_eq_bigOmega_of_isRough hr).trans hbig
      exact ⟨⟨hp_ioc, hp_pr, hω1⟩, hr⟩
  rw [hset]
  simp

/-- **Exact `k = 2` Slice Duality (`R₂ + RegI₂ = +|siftedSemiprimeShifts z D N|`)**:
For `2 ≤ z`, `1 ≤ E₀`, and `2 ≤ D`, `crossingCollarRoughPartSlice 2` and `regimeIShiftedPrimeSlice 2`
sum identically to `((siftedSemiprimeShifts z D N).card : ℝ)`. -/
theorem crossingCollarRoughPartSlice_two_duality
    {z E₀ D : ℕ} (hz : 2 ≤ z) (hE₀ : 1 ≤ E₀) (hD : 2 ≤ D) (N : ℕ) :
    crossingCollarRoughPartSlice 2 z E₀ D N +
      regimeIShiftedPrimeSlice 2 z E₀ D N =
      ((siftedSemiprimeShifts z D N).card : ℝ) := by
  classical
  rw [crossingCollarRoughPartSlice_eq_sum_oddHyperbolaRegimeII (by decide) hz hE₀ N,
    add_comm]
  unfold regimeIShiftedPrimeSlice
  let P_2 := (Finset.Ioc D N).filter (fun p => Nat.Prime p ∧ roughOmega z (p + 2) = 2)
  change (∑ p ∈ P_2, _) + (∑ p ∈ P_2, _) = _
  rw [← Finset.sum_add_distrib]
  have hpt : ∀ p ∈ P_2,
      (hyperbolaRegimeI z E₀ (p + 2) : ℝ) + (oddHyperbolaRegimeII z E₀ (p + 2) : ℝ) =
        if IsRough z (p + 2) then (1 : ℝ) else 0 := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hp_ioc, hp_pr, hω2⟩
    have hp_gt2 : 2 < p := lt_of_le_of_lt hD (Finset.mem_Ioc.mp hp_ioc).1
    rw [hyperbolaRegimeI_add_oddRegimeII_of_oddPrime hp_pr hp_gt2]
    by_cases hr : IsRough z (p + 2)
    · simp only [hr, ↓reduceIte]
      have hbig : bigOmega (p + 2) = 2 := (roughOmega_eq_bigOmega_of_isRough hr).symm.trans hω2
      unfold liouvilleSign
      rw [hbig]; norm_num
    · simp [hr]
  rw [Finset.sum_congr rfl hpt, ← Finset.sum_filter]
  have hset : P_2.filter (fun p => IsRough z (p + 2)) = siftedSemiprimeShifts z D N := by
    ext p
    simp only [P_2, siftedSemiprimeShifts, siftedTwinCandidates, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hp_ioc, hp_pr, hω2⟩, hr⟩
      exact ⟨⟨hp_ioc, hp_pr, hr⟩, (roughOmega_eq_bigOmega_of_isRough hr).symm.trans hω2⟩
    · rintro ⟨⟨hp_ioc, hp_pr, hr⟩, hbig⟩
      exact ⟨⟨hp_ioc, hp_pr, (roughOmega_eq_bigOmega_of_isRough hr).trans hbig⟩, hr⟩
  rw [hset]
  simp

/-- **Exact `k = 3` Slice Duality (`R₃ + RegI₃ = -|siftedTriprimeShifts z D N|`)**:
For `2 ≤ z`, `1 ≤ E₀`, and `2 ≤ D`, `crossingCollarRoughPartSlice 3` and `regimeIShiftedPrimeSlice 3`
sum identically to `-((siftedTriprimeShifts z D N).card : ℝ)`. -/
theorem crossingCollarRoughPartSlice_three_duality
    {z E₀ D : ℕ} (hz : 2 ≤ z) (hE₀ : 1 ≤ E₀) (hD : 2 ≤ D) (N : ℕ) :
    crossingCollarRoughPartSlice 3 z E₀ D N +
      regimeIShiftedPrimeSlice 3 z E₀ D N =
      -((siftedTriprimeShifts z D N).card : ℝ) := by
  classical
  rw [crossingCollarRoughPartSlice_eq_sum_oddHyperbolaRegimeII (by decide) hz hE₀ N,
    add_comm]
  unfold regimeIShiftedPrimeSlice
  let P_3 := (Finset.Ioc D N).filter (fun p => Nat.Prime p ∧ roughOmega z (p + 2) = 3)
  change (∑ p ∈ P_3, _) + (∑ p ∈ P_3, _) = _
  rw [← Finset.sum_add_distrib]
  have hpt : ∀ p ∈ P_3,
      (hyperbolaRegimeI z E₀ (p + 2) : ℝ) + (oddHyperbolaRegimeII z E₀ (p + 2) : ℝ) =
        if IsRough z (p + 2) then (-1 : ℝ) else 0 := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hp_ioc, hp_pr, hω3⟩
    have hp_gt2 : 2 < p := lt_of_le_of_lt hD (Finset.mem_Ioc.mp hp_ioc).1
    rw [hyperbolaRegimeI_add_oddRegimeII_of_oddPrime hp_pr hp_gt2]
    by_cases hr : IsRough z (p + 2)
    · simp only [hr, ↓reduceIte]
      have hbig : bigOmega (p + 2) = 3 := (roughOmega_eq_bigOmega_of_isRough hr).symm.trans hω3
      unfold liouvilleSign
      rw [hbig]; norm_num
    · simp [hr]
  rw [Finset.sum_congr rfl hpt, ← Finset.sum_filter]
  have hset : P_3.filter (fun p => IsRough z (p + 2)) = siftedTriprimeShifts z D N := by
    ext p
    simp only [P_3, siftedTriprimeShifts, siftedTwinCandidates, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hp_ioc, hp_pr, hω3⟩, hr⟩
      exact ⟨⟨hp_ioc, hp_pr, hr⟩, (roughOmega_eq_bigOmega_of_isRough hr).symm.trans hω3⟩
    · rintro ⟨⟨hp_ioc, hp_pr, hr⟩, hbig⟩
      exact ⟨⟨hp_ioc, hp_pr, (roughOmega_eq_bigOmega_of_isRough hr).trans hbig⟩, hr⟩
  rw [hset]
  simp

/-! ### Part 4: Upgraded 4-Point-Free Master Reduction to `TwinPrimeConjecture` ($H_1 = 2$) -/

open Classical in
/-- **Four-Point-Free Master Reduction to `TwinPrimeConjecture` ($H_1 = 2$) via 2-Point
Constant-Shift `+ 2 * h` Arithmetic-Progression Correlations**:
Upgrades `twinPrimeConjecture_of_shortPrimeMaynardII_exp23_and_roughPartSlices` by replacing the
4-point correlation `positiveShiftQuadOffDiag` completely with the **2-point constant-shift `+ 2 * h`
progression absolute correlation** `positiveShiftTwoPointAbsSum` at the same subdivision-free
saving threshold `(1 + log N)^{-23}` (`positiveShiftTwoPointAbsSum ≤ η₂(N) * ((ΔU)^2 * ΔV) / e^2`
on long-inner-sum boxes `subBVLongInnerFineBoxes N` and odd smooth moduli `e ≤ N^{10/100}`). -/
theorem twinPrimeConjecture_of_twoPointProgShift_shortPrimeMaynardII_and_roughPartSlices
    {C₂ C_BV C_twoPt θ_switch ε : ℝ}
    (hC₂ : 0 < C₂) (hCBV : 0 ≤ C_BV) (hC2 : 0 ≤ C_twoPt)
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
    (D_switch : ℕ → ℕ) (lamPlus : ℕ → ℕ → ℝ)
    (E_disc E_switch_main E_switch_rem : ℕ → ℝ)
    (hη₂_nn : ∀ᶠ N : ℕ in Filter.atTop, 0 ≤ η₂ N)
    (hη₂_exp23 : ∀ᶠ N : ℕ in Filter.atTop,
      η₂ N ≤ C_twoPt / (1 + Real.log (N : ℝ)) ^ 23)
    (hfreq : ∃ᶠ N : ℕ in Filter.atTop,
      (N : ℝ) ^ (θ_switch - ε) ≤ (D_switch N : ℝ) ∧
      (D_switch N : ℝ) ≤ (N : ℝ) ^ θ_switch ∧
      IsOddWellFactorable (D_switch N : ℝ) (lamPlus N) ∧
      (∀ n : ℕ, 1 ≤ n →
        0 ≤ ∑ d ∈ Finset.Icc 1 (D_switch N), if d ∣ n then lamPlus N d else 0) ∧
      (∀ p : ℕ, Nat.Prime p → ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ < p →
        1 ≤ ∑ d ∈ Finset.Icc 1 (D_switch N), if d ∣ p then lamPlus N d else 0) ∧
      ((pascadiBuchstabDensity (27 / 100) - 4 * ε) * twinSieveScale C₂ N - E_disc N) ≤
        ((siftedTwinCandidates ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N).card : ℝ) ∧
      (∑ d ∈ Finset.Icc 1 (D_switch N),
        lamPlus N d *
          ∑ b ∈ triprimeShortPrimeBoxes ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N,
            triprimeShortPrimeMainTerm ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N b d) ≤
        (2 / (θ_switch - ε)) *
          (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)) *
          twinSieveScale C₂ N + E_switch_main N ∧
      (∀ lam : ℕ → ℝ, IsOddWellFactorable ((N : ℝ) ^ θ_switch) lam →
        |∑ d ∈ Finset.Icc 1 ⌊(N : ℝ) ^ θ_switch⌋₊,
          lam d *
            ∑ b ∈ triprimeShortPrimeBoxes ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N,
              triprimeShortPrimeDiscrepancy ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N b d| ≤
          E_switch_rem N) ∧
      (∀ b ∈ subBVLongInnerFineBoxes N,
        ∀ e ∈ smoothShortOddModuli ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (10 / 100) N),
          positiveShiftTwoPointAbsSum
            (concreteU₁ N b) (concreteU₂ N b) (concreteV₁ N b) (concreteV₂ N b) e ≤
            η₂ N *
              (((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) ^ 2 *
                ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) / (e : ℝ) ^ 2) ∧
      (crossingCollarRoughPartSlice 0 ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (10 / 100) N)
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N +
        crossingCollarRoughPartSlice 1 ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (10 / 100) N)
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N +
        crossingCollarRoughPartSlice 2 ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (10 / 100) N)
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N +
        crossingCollarRoughPartSlice 3 ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (10 / 100) N)
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N +
        E_disc N + 2 * (E_switch_main N + E_switch_rem N)) ≤
        (1 / 4000 : ℝ) * twinSieveScale C₂ N) :
    TwinPrimeConjecture := by
  let η_quad : ℕ → ℝ := fun N => 2 * η₂ N
  have hη_nn : ∀ᶠ N : ℕ in Filter.atTop, 0 ≤ η_quad N :=
    hη₂_nn.mono fun _ h => mul_nonneg zero_le_two h
  have hη_exp23 : ∀ᶠ N : ℕ in Filter.atTop,
      η_quad N ≤ (2 * C_twoPt) / (1 + Real.log (N : ℝ)) ^ 23 := by
    filter_upwards [hη₂_exp23] with N h
    dsimp [η_quad]
    calc
      2 * η₂ N ≤ 2 * (C_twoPt / (1 + Real.log (N : ℝ)) ^ 23) :=
        mul_le_mul_of_nonneg_left h zero_le_two
      _ = (2 * C_twoPt) / (1 + Real.log (N : ℝ)) ^ 23 := by ring
  have hfreq_quad := hfreq.and_eventually eventually_subBVFineBoxes_fine
  refine twinPrimeConjecture_of_shortPrimeMaynardII_exp23_and_roughPartSlices
    (C₂ := C₂) (C_BV := C_BV) (C_quad := 2 * C_twoPt) (θ_switch := θ_switch) (ε := ε)
    hC₂ hCBV (mul_nonneg zero_le_two hC2) hθ hε_hi
    M_BV hM_nn hM_ap hbv_liouville η_quad D_switch lamPlus
    E_disc E_switch_main E_switch_rem hη_nn hη_exp23 ?_
  refine hfreq_quad.mono fun N ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h2pt, h10⟩, hfine⟩ => ?_
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, ?_, h10⟩
  intro b hb e he
  have hb_all : b ∈ subBVFineBoxes N := (Finset.mem_filter.mp hb).1
  have hR_le_V : R_scale (10 / 100) N ≤ concreteV₂ N b - concreteV₁ N b :=
    (hfine b hb_all).2.2.2.2.2.2.2.2.2.1
  have hodd : e % 2 = 1 := odd_of_mem_smoothShortOddModuli he
  have he_sh := smoothShortOddModuli_subset_shortOddModuli _ _ he
  rcases Finset.mem_Icc.mp (Finset.mem_filter.mp he_sh).1 with ⟨he1, heE₀⟩
  have he_pos : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr he1
  have heY : e ≤ concreteV₂ N b - concreteV₁ N b := le_trans heE₀ hR_le_V
  calc
    positiveShiftQuadOffDiag
        (concreteU₁ N b) (concreteU₂ N b) (concreteV₁ N b) (concreteV₂ N b) e
        ≤ (2 * ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) / (e : ℝ)) *
            positiveShiftTwoPointAbsSum
              (concreteU₁ N b) (concreteU₂ N b) (concreteV₁ N b) (concreteV₂ N b) e :=
          positiveShiftQuadOffDiag_le_twoPointAbsSum hodd heY
    _ ≤ (2 * ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) / (e : ℝ)) *
          (η₂ N *
            (((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) ^ 2 *
              ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) / (e : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (h2pt b hb e he) (by positivity)
    _ = η_quad N *
          (((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) ^ 2 *
            ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) ^ 2) / (e : ℝ) ^ 3 := by
          dsimp [η_quad]
          field_simp [he_pos.ne']

end TruthMines.TwinPrimeParityBarrier
