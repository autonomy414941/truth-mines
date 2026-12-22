module

public import Mathlib.NumberTheory.DirichletCharacter.GaussSum
public import Mathlib.NumberTheory.LSeries.MellinEqDirichlet
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import TruthMines.SprungChromaticConjectures.Main
public import TruthMines.SupersingularPadicLTranscendence.PollackHalfLogIndependence

/-!
# General-Prime Amice–Vélu `o(log_p)` Growth, Mellin–Gauss Central Twists, and Co-Final
  Primitive Nonvanishing Across All Primes `p` and All Tame Characters `η : TameDelta p →* ℤ_[p]ˣ`

Provides the general-prime analytic and arithmetic bridge (`0 sorry`) supporting
`EllipticClassicalIndependence.lean`:

1. **`teichLift`, `IsLittleOLogGrowth`, and `isLittleOLogGrowth_normLogMatrix`**:
   general-prime Teichmüller section `teichLift p n : TameDelta p →* (ZMod (p ^ (sprungCExp p + n)))ˣ`,
   closure of `IsLittleOLogGrowth` under sums and bounded-series multiplication, and `o(log_p)`
   growth `(1 - r) |S_a(X)_{i,j}|_r → 0` as `r → 1⁻` via Mahler-radius iteration.
2. **`MellinBridge` and `sum_units_raw_prime_eq`**:
   holomorphic Mellin transform of cusp-form vertical modes, fundamental-theorem-of-calculus
   evaluation at `s = 1`, Dirichlet series identity on `{2 < Re s}`, and the prime-level
   Euler-factor trace `∑_{u ∈ (ℤ/pℤ)^×} raw_p(u) = (A - 2) raw_1(0)`.
3. **`GaussTwists`, `tameWildEquiv`, `tameComplexLift`, and `generalTameTable`**:
   general-prime unit decomposition `TameDelta p × ZMod (p^n) ≃ (ZMod (p^(sprungCExp p + n)))ˣ`,
   bijective classification of primitive Dirichlet characters with tame component `η`, Gauss-sum
   central-value formula, finite `ℤ`-module period span, and Hecke `T_p` distribution relation.
4. **General-Prime Co-Final Primitive Nonvanishing, Unified Central Interpolation, and `X = 0`
   Constant-Term Evaluation**:
   proves co-final primitive Fourier nonvanishing across all primes `p ≥ 2` and all tame characters
   `η`, establishes `V.1 ≠ 0 ∧ V.2 ≠ 0` at both `A ≠ 0` and `A = 0`, and evaluates
   `(constantCoeff V.1, constantCoeff V.2)` directly from levels `0` and `1` of the symbol table.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped Matrix PowerSeries BigOperators Topology Real
open Filter Set MeasureTheory Asymptotics PowerSeries IntermediateField WeierstrassCurve
open TruthMines.SprungChromaticConjectures

namespace TruthMines.SupersingularPadicLTranscendence

/-! ## Section 1: Wild Generator `1 + p^{c(p)}`, General-Prime `teichLift`, and `o(log_p)` Growth
    of `normLogMatrix` and `sprungLogMatrix` -/

section TeichLiftAndLittleOLogGrowth

lemma sprungCExp_pos (p : ℕ) : 1 ≤ sprungCExp p := by
  unfold sprungCExp
  split_ifs <;> omega

lemma wildGen_pow_congr_one (p m : ℕ) :
    ∃ k : ℕ, (1 + p ^ sprungCExp p) ^ (p ^ m) = 1 + k * p ^ (sprungCExp p + m) := by
  have hc : 1 ≤ sprungCExp p := sprungCExp_pos p
  induction m with
  | zero =>
    refine ⟨1, ?_⟩
    simp
  | succ m ih =>
    obtain ⟨k, hk⟩ := ih
    rw [pow_succ, pow_mul, hk, add_comm 1 (k * p ^ (sprungCExp p + m)), add_pow]
    rcases eq_or_ne p 0 with rfl | hp0
    · refine ⟨0, ?_⟩
      simp
    · have h0 : (0 : ℕ) ∈ Finset.range (p + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ p)
      rw [← Finset.add_sum_erase _ _ h0]
      simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_id]
      have hdvd : p ^ (sprungCExp p + (m + 1)) ∣
          ∑ i ∈ (Finset.range (p + 1)).erase 0,
            (k * p ^ (sprungCExp p + m)) ^ i * p.choose i := by
        refine Finset.dvd_sum fun i hi ↦ ?_
        have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
        rcases eq_or_ne i 1 with rfl | hi1
        · simp only [pow_one, Nat.choose_one_right]
          refine ⟨k, ?_⟩
          rw [show sprungCExp p + (m + 1) = (sprungCExp p + m) + 1 by omega, pow_succ]
          ring
        · have hi2 : 2 ≤ i := by omega
          have hexp : sprungCExp p + (m + 1) ≤ (sprungCExp p + m) * i := by
            calc sprungCExp p + (m + 1)
                ≤ (sprungCExp p + m) + (sprungCExp p + m) := by omega
              _ = (sprungCExp p + m) * 2 := by ring
              _ ≤ (sprungCExp p + m) * i := Nat.mul_le_mul_left _ hi2
          rw [mul_pow, ← pow_mul]
          exact dvd_mul_of_dvd_left
            (dvd_mul_of_dvd_right (pow_dvd_pow p hexp) (k ^ i)) _
      obtain ⟨q, hq⟩ := hdvd
      refine ⟨q, ?_⟩
      rw [hq]
      ring

lemma wildGen_zmod_pow_eq_one (p m : ℕ) :
    ((1 + p ^ sprungCExp p : ℕ) : ZMod (p ^ (sprungCExp p + m))) ^ (p ^ m) = 1 := by
  obtain ⟨k, hk⟩ := wildGen_pow_congr_one p m
  rw [← Nat.cast_pow, hk, Nat.cast_add, Nat.cast_one, Nat.cast_mul,
    ZMod.natCast_self, mul_zero, add_zero]

/-- For every prime `p`, wild level `n : ℕ`, embedding `ι : ℂ →+* ℂ_[p]`, and Dirichlet character
`χ : DirichletCharacter ℂ (p ^ (sprungCExp p + (n + 1)))`, `‖ι (χ (1 + p ^ sprungCExp p)) - 1‖ < 1`. -/
lemma wildGen_eval_norm_lt_one (p n : ℕ) [Fact p.Prime] (ι : ℂ →+* ℂ_[p])
    (χ : DirichletCharacter ℂ (p ^ (sprungCExp p + (n + 1)))) :
    ‖ι (χ ((1 + p ^ sprungCExp p : ℕ) : ZMod (p ^ (sprungCExp p + (n + 1))))) - 1‖ < 1 := by
  have hpow :
      (ι (χ ((1 + p ^ sprungCExp p : ℕ) : ZMod (p ^ (sprungCExp p + (n + 1)))))) ^
        (p ^ (n + 1)) = 1 := by
    rw [← map_pow, ← map_pow, wildGen_zmod_pow_eq_one, map_one, map_one]
  exact SignedReciprocity.root_small hpow

lemma zmod_pow_prime_pow_congr {p : ℕ} (n : ℕ) {a b : ℕ}
    (hab : (a : ZMod p) = (b : ZMod p)) :
    ((a : ZMod (p ^ (1 + n))) ^ (p ^ n)) = ((b : ZMod (p ^ (1 + n))) ^ (p ^ n)) := by
  induction n with
  | zero =>
    rw [Nat.add_zero, pow_one, pow_zero, pow_one, pow_one]
    exact hab
  | succ n ih =>
    have hcast : (((a : ℤ) ^ (p ^ n) - (b : ℤ) ^ (p ^ n) : ℤ) : ZMod (p ^ (1 + n))) = 0 := by
      push_cast
      exact sub_eq_zero.mpr ih
    obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hcast
    have hA : (a : ℤ) ^ (p ^ n) = (b : ℤ) ^ (p ^ n) + ((p ^ (1 + n) : ℕ) : ℤ) * t := by
      linarith
    have hpow : (((p ^ (1 + (n + 1)) : ℕ) : ℤ)) ∣
        ((a : ℤ) ^ (p ^ (n + 1)) - (b : ℤ) ^ (p ^ (n + 1))) := by
      rw [pow_succ, pow_mul, pow_mul, hA, add_comm ((b : ℤ) ^ (p ^ n)), add_pow]
      have h0 : (0 : ℕ) ∈ Finset.range (p + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ p)
      rw [← Finset.add_sum_erase _ _ h0]
      simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
        add_sub_cancel_left]
      refine Finset.dvd_sum fun i hi ↦ ?_
      have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
      rcases eq_or_ne i 1 with rfl | hi1
      · simp only [pow_one, Nat.choose_one_right]
        refine ⟨t * ((b : ℤ) ^ (p ^ n)) ^ (p - 1), ?_⟩
        push_cast
        rw [show 1 + (n + 1) = (1 + n) + 1 by omega, pow_succ]
        ring
      · have hi2 : 2 ≤ i := by omega
        have hexp : 1 + (n + 1) ≤ (1 + n) * i := by
          calc 1 + (n + 1) ≤ (1 + n) + (1 + n) := by omega
            _ = (1 + n) * 2 := by ring
            _ ≤ (1 + n) * i := Nat.mul_le_mul_left _ hi2
        rw [mul_pow]
        have hp_dvd : ((p ^ (1 + (n + 1)) : ℕ) : ℤ) ∣ (((p ^ (1 + n) : ℕ) : ℤ) ^ i) := by
          push_cast
          rw [← pow_mul]
          exact pow_dvd_pow (p : ℤ) hexp
        exact dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hp_dvd (t ^ i)) _) _
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hpow
    push_cast at hpow
    exact sub_eq_zero.mp hpow

def zmodUnitsCongr {a b : ℕ} (h : a = b) : (ZMod a)ˣ →* (ZMod b)ˣ := by
  subst h
  exact MonoidHom.id _

def teichLiftTwo (n : ℕ) : (ZMod 4)ˣ →* (ZMod (2 ^ (2 + n)))ˣ := by
  have h4 : ∀ u : (ZMod 4)ˣ, (u : ZMod 4) = 1 ∨ (u : ZMod 4) = -1 := by decide
  refine
    { toFun := fun δ ↦ if (δ : ZMod 4) = 1 then 1 else -1
      map_one' := by simp
      map_mul' := fun δ₁ δ₂ ↦ ?_ }
  rcases h4 δ₁ with h1 | h1 <;> rcases h4 δ₂ with h2 | h2
  · have hm : ((δ₁ * δ₂ : (ZMod 4)ˣ) : ZMod 4) = 1 := by rw [Units.val_mul, h1, h2, mul_one]
    simp [h1, h2, hm]
  · have hm : ((δ₁ * δ₂ : (ZMod 4)ˣ) : ZMod 4) = -1 := by rw [Units.val_mul, h1, h2]; decide
    have hne : (-1 : ZMod 4) ≠ 1 := by decide
    simp [h1, h2, hm, hne]
  · have hm : ((δ₁ * δ₂ : (ZMod 4)ˣ) : ZMod 4) = -1 := by rw [Units.val_mul, h1, h2]; decide
    have hne : (-1 : ZMod 4) ≠ 1 := by decide
    simp [h1, h2, hm, hne]
  · have hm : ((δ₁ * δ₂ : (ZMod 4)ˣ) : ZMod 4) = 1 := by rw [Units.val_mul, h1, h2]; decide
    have hne : (-1 : ZMod 4) ≠ 1 := by decide
    simp [h1, h2, hm, hne]

def teichLiftOdd (p n : ℕ) [Fact p.Prime] :
    (ZMod p)ˣ →* (ZMod (p ^ (1 + n)))ˣ :=
  let hp : p.Prime := Fact.out
  let fVal (δ : (ZMod p)ˣ) : ZMod (p ^ (1 + n)) :=
    ((δ : ZMod p).val : ZMod (p ^ (1 + n))) ^ (p ^ n)
  have hf_one : fVal 1 = 1 := by
    dsimp [fVal]
    rw [ZMod.val_one'' hp.one_lt.ne', Nat.cast_one, one_pow]
  have hf_mul : ∀ δ₁ δ₂ : (ZMod p)ˣ, fVal (δ₁ * δ₂) = fVal δ₁ * fVal δ₂ := by
    intro δ₁ δ₂
    dsimp [fVal]
    rw [← mul_pow, ← Nat.cast_mul]
    have hmod : (((δ₁ * δ₂ : (ZMod p)ˣ) : ZMod p).val : ZMod p) =
        ((((δ₁ : ZMod p).val * (δ₂ : ZMod p).val : ℕ)) : ZMod p) := by
      simp only [Nat.cast_mul, ZMod.natCast_zmod_val, Units.val_mul]
    exact zmod_pow_prime_pow_congr n hmod
  { toFun := fun δ ↦
      { val := fVal δ
        inv := fVal δ⁻¹
        val_inv := by rw [← hf_mul, mul_inv_cancel, hf_one]
        inv_val := by rw [← hf_mul, inv_mul_cancel, hf_one] }
    map_one' := by ext; exact hf_one
    map_mul' := fun δ₁ δ₂ ↦ by ext; exact hf_mul δ₁ δ₂ }

/-- Canonical multiplicative Teichmüller section
`teichLift p n : TameDelta p →* (ZMod (p ^ (sprungCExp p + n)))ˣ` splitting the mod-`p^{c(p)}`
projection at every prime `p` (`p = 2` and odd primes `p ≥ 3`). -/
def teichLift (p n : ℕ) [Fact p.Prime] :
    TameDelta p →* (ZMod (p ^ (sprungCExp p + n)))ˣ := by
  by_cases hp2 : p = 2
  · exact (zmodUnitsCongr (by simp [sprungCExp, hp2])).comp
      ((teichLiftTwo n).comp (zmodUnitsCongr (by simp [hp2])))
  · exact (zmodUnitsCongr (by simp [sprungCExp, hp2])).comp
      ((teichLiftOdd p n).comp (zmodUnitsCongr (by simp [hp2])))

/-- Amice–Vélu `o(log_p)` growth condition `(1 - r) |F|_r → 0` as `r → 1⁻` on
`OpenUnitDiscSeries ℂ_[p]`. -/
def IsLittleOLogGrowth {p : ℕ} [Fact p.Prime] (F : OpenUnitDiscSeries ℂ_[p]) : Prop :=
  Tendsto (fun r : ℝ ↦ (1 - r) * discNorm F r) (𝓝[<] (1 : ℝ)) (𝓝 0)

lemma IsLittleOLogGrowth.neg {p : ℕ} [Fact p.Prime] {F : OpenUnitDiscSeries ℂ_[p]}
    (hF : IsLittleOLogGrowth (p := p) F) :
    IsLittleOLogGrowth (p := p) (-F) := by
  unfold IsLittleOLogGrowth at hF ⊢
  simpa only [discNorm_neg] using hF

lemma IsLittleOLogGrowth.add {p : ℕ} [Fact p.Prime] {F G : OpenUnitDiscSeries ℂ_[p]}
    (hF : IsLittleOLogGrowth (p := p) F) (hG : IsLittleOLogGrowth (p := p) G) :
    IsLittleOLogGrowth (p := p) (F + G) := by
  have hmem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) :=
    mem_nhdsWithin.mpr ⟨Set.Ioi 0, isOpen_Ioi, zero_lt_one,
      fun r ⟨hr0, hr1⟩ ↦ ⟨hr0, hr1⟩⟩
  have hsum : Tendsto (fun r : ℝ ↦
      (1 - r) * discNorm F r + (1 - r) * discNorm G r) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    simpa using Tendsto.add hF hG
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum ?_ ?_
  · filter_upwards [hmem] with r ⟨hr0, hr1⟩
    exact mul_nonneg (sub_nonneg.mpr hr1.le) (discNorm_nonneg _ hr0 hr1)
  · filter_upwards [hmem] with r ⟨hr0, hr1⟩
    calc (1 - r) * discNorm (F + G) r
        ≤ (1 - r) * max (discNorm F r) (discNorm G r) :=
          mul_le_mul_of_nonneg_left (discNorm_add_le F G hr0 hr1) (sub_nonneg.mpr hr1.le)
      _ ≤ (1 - r) * (discNorm F r + discNorm G r) :=
          mul_le_mul_of_nonneg_left
            (max_le (le_add_of_nonneg_right (discNorm_nonneg G hr0 hr1))
              (le_add_of_nonneg_left (discNorm_nonneg F hr0 hr1)))
            (sub_nonneg.mpr hr1.le)
      _ = (1 - r) * discNorm F r + (1 - r) * discNorm G r := mul_add _ _ _

lemma IsLittleOLogGrowth.sub {p : ℕ} [Fact p.Prime] {F G : OpenUnitDiscSeries ℂ_[p]}
    (hF : IsLittleOLogGrowth (p := p) F) (hG : IsLittleOLogGrowth (p := p) G) :
    IsLittleOLogGrowth (p := p) (F - G) := by
  rw [sub_eq_add_neg]
  exact hF.add hG.neg

lemma IsLittleOLogGrowth.bounded_mul {p : ℕ} [Fact p.Prime]
    {B F : OpenUnitDiscSeries ℂ_[p]} (hB : IsBoundedPowerSeries ℂ_[p] B.1)
    (hF : IsLittleOLogGrowth (p := p) F) :
    IsLittleOLogGrowth (p := p) (B * F) := by
  obtain ⟨M, hM⟩ := hB
  let M₀ : ℝ := max M 0
  have hM₀ : 0 ≤ M₀ := le_max_right M 0
  have hmem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) :=
    mem_nhdsWithin.mpr ⟨Set.Ioi 0, isOpen_Ioi, zero_lt_one,
      fun r ⟨hr0, hr1⟩ ↦ ⟨hr0, hr1⟩⟩
  have hmul : Tendsto (fun r : ℝ ↦ M₀ * ((1 - r) * discNorm F r))
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    simpa using hF.const_mul M₀
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmul ?_ ?_
  · filter_upwards [hmem] with r ⟨hr0, hr1⟩
    exact mul_nonneg (sub_nonneg.mpr hr1.le) (discNorm_nonneg _ hr0 hr1)
  · filter_upwards [hmem] with r ⟨hr0, hr1⟩
    have hB_le : discNorm B r ≤ M₀ :=
      (discNorm_le_iff B hr0 hr1 hM₀).mpr fun n ↦ by
        calc ‖coeff n B.1‖ * r ^ n
            ≤ M₀ * 1 := mul_le_mul ((hM n).trans (le_max_left M 0))
              (pow_le_one₀ hr0.le hr1.le) (pow_nonneg hr0.le n) hM₀
          _ = M₀ := mul_one M₀
    calc (1 - r) * discNorm (B * F) r
        ≤ (1 - r) * (discNorm B r * discNorm F r) :=
          mul_le_mul_of_nonneg_left (discNorm_mul_le B F hr0 hr1) (sub_nonneg.mpr hr1.le)
      _ ≤ (1 - r) * (M₀ * discNorm F r) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hB_le (discNorm_nonneg F hr0 hr1))
            (sub_nonneg.mpr hr1.le)
      _ = M₀ * ((1 - r) * discNorm F r) := by ring

lemma IsLittleOLogGrowth.const_mul {p : ℕ} [Fact p.Prime] (c : ℂ_[p])
    {F : OpenUnitDiscSeries ℂ_[p]} (hF : IsLittleOLogGrowth (p := p) F) :
    IsLittleOLogGrowth (p := p) (discC c * F) := by
  refine hF.bounded_mul ⟨‖c‖, fun n ↦ ?_⟩
  change ‖coeff n (C c : ℂ_[p]⟦X⟧)‖ ≤ ‖c‖
  rw [coeff_C]
  split_ifs <;> simp

lemma mahlerRadius_mono {p : ℕ} (hp : p.Prime) :
    Monotone (mahlerRadius p) := by
  intro m₁ m₂ hle
  obtain ⟨hinv0, hinv_lt, hθ1⟩ := mahlerBaseTheta_bounds hp
  have hθ0 : 0 < mahlerBaseTheta p := hinv0.trans hinv_lt
  have hpow : ((p ^ m₁ : ℕ) : ℝ) ≤ ((p ^ m₂ : ℕ) : ℝ) := by
    exact_mod_cast Nat.pow_le_pow_right hp.pos hle
  have hpos1 : (0 : ℝ) < ((p ^ m₁ : ℕ) : ℝ) := by exact_mod_cast pow_pos hp.pos m₁
  unfold mahlerRadius
  exact Real.rpow_le_rpow_of_exponent_ge hθ0 hθ1.le (inv_anti₀ hpos1 hpow)

lemma iterate_mahler_normLogMatrix (p : ℕ) [Fact p.Prime] {a : ℤ} (ha : (p : ℤ) ∣ a) (m : ℕ) :
    let hp := (Fact.out : p.Prime)
    let hp_norm := padicComplex_norm_p p
    normLogMatrix ℂ_[p] p a hp hp_norm ha =
      colHnDisc (K := ℂ_[p]) p a m *
        (normLogMatrix ℂ_[p] p a hp hp_norm ha).map ((mahlerSubstDisc ℂ_[p] p)^[m]) *
        ((colConstMatrixInv ℂ_[p] p a) ^ m).map discC := by
  have hp : p.Prime := Fact.out
  let hp_norm := padicComplex_norm_p p
  have h1step :
      normLogMatrix ℂ_[p] p a hp hp_norm ha =
        colStepDisc (K := ℂ_[p]) p a 0 *
          (normLogMatrix ℂ_[p] p a hp hp_norm ha).map (mahlerSubstDisc ℂ_[p] p) *
          (colConstMatrixInv ℂ_[p] p a).map discC := by
    have hm := congrArg (fun M ↦ M * (colConstMatrixInv ℂ_[p] p a).map (discC (K := ℂ_[p])))
      (mahler_normLogMatrix (K := ℂ_[p]) hp hp_norm ha)
    rw [Matrix.mul_assoc (normLogMatrix ℂ_[p] p a hp hp_norm ha),
      ← matrix_map_discC_mul, colConstMatrix_mul_inv hp.ne_zero a,
      matrix_map_discC_one, Matrix.mul_one] at hm
    exact hm.symm
  have hcol_iter : ∀ k : ℕ,
      (colStepDisc (K := ℂ_[p]) p a 0).map ((mahlerSubstDisc ℂ_[p] p)^[k]) =
        colStepDisc (K := ℂ_[p]) p a k := by
    intro k
    induction k with
    | zero => refine Matrix.ext fun i j ↦ rfl
    | succ k ih =>
      have hcomp :
          (colStepDisc (K := ℂ_[p]) p a 0).map ((mahlerSubstDisc ℂ_[p] p)^[k + 1]) =
            ((colStepDisc (K := ℂ_[p]) p a 0).map ((mahlerSubstDisc ℂ_[p] p)^[k])).map
              (mahlerSubstDisc ℂ_[p] p) :=
        Matrix.ext fun i j ↦ by
          simp only [Matrix.map_apply, Function.iterate_succ_apply']
      rw [hcomp, ih, mahlerSubstDisc_colStepDisc]
  have hconst_iter : ∀ (k : ℕ) (M : Matrix (Fin 2) (Fin 2) ℂ_[p]),
      (M.map (discC (K := ℂ_[p]))).map ((mahlerSubstDisc ℂ_[p] p)^[k]) = M.map discC := by
    intro k M
    induction k with
    | zero => refine Matrix.ext fun i j ↦ rfl
    | succ k ih =>
      refine Matrix.ext fun i j ↦ ?_
      rw [Matrix.map_apply, Function.iterate_succ_apply']
      have hk := congrFun (congrFun ih i) j
      simp only [Matrix.map_apply] at hk ⊢
      rw [hk, mahlerSubstDisc_C]
  have hmul_iter : ∀ (k : ℕ) (A B : Matrix (Fin 2) (Fin 2) (OpenUnitDiscSeries ℂ_[p])),
      (A * B).map ((mahlerSubstDisc ℂ_[p] p)^[k]) =
        A.map ((mahlerSubstDisc ℂ_[p] p)^[k]) * B.map ((mahlerSubstDisc ℂ_[p] p)^[k]) := by
    intro k
    induction k with
    | zero => intro A B; refine Matrix.ext fun i j ↦ rfl
    | succ k ih =>
      intro A B
      have hmap : ∀ X : Matrix (Fin 2) (Fin 2) (OpenUnitDiscSeries ℂ_[p]),
          X.map ((mahlerSubstDisc ℂ_[p] p)^[k + 1]) =
            (X.map ((mahlerSubstDisc ℂ_[p] p)^[k])).map (mahlerSubstDisc ℂ_[p] p) :=
        fun X ↦ Matrix.ext fun i j ↦ by
          simp only [Matrix.map_apply, Function.iterate_succ_apply']
      rw [hmap (A * B), ih A B, matrix_map_ringHom_mul (mahlerSubstDisc ℂ_[p] p),
        ← hmap A, ← hmap B]
  induction m with
  | zero =>
    change normLogMatrix ℂ_[p] p a hp hp_norm ha =
      1 * (normLogMatrix ℂ_[p] p a hp hp_norm ha).map id * (1 : Matrix (Fin 2) (Fin 2) ℂ_[p]).map discC
    rw [matrix_map_discC_one, Matrix.one_mul, Matrix.mul_one]
    refine Matrix.ext fun i j ↦ rfl
  | succ m ih =>
    have hsub :
        (normLogMatrix ℂ_[p] p a hp hp_norm ha).map ((mahlerSubstDisc ℂ_[p] p)^[m]) =
          colStepDisc (K := ℂ_[p]) p a m *
            (normLogMatrix ℂ_[p] p a hp hp_norm ha).map ((mahlerSubstDisc ℂ_[p] p)^[m + 1]) *
            (colConstMatrixInv ℂ_[p] p a).map discC := by
      conv_lhs => rw [h1step]
      rw [hmul_iter m, hmul_iter m, hcol_iter m, hconst_iter m]
      congr 2
    calc normLogMatrix ℂ_[p] p a hp hp_norm ha
        = colHnDisc (K := ℂ_[p]) p a m *
            (normLogMatrix ℂ_[p] p a hp hp_norm ha).map ((mahlerSubstDisc ℂ_[p] p)^[m]) *
            ((colConstMatrixInv ℂ_[p] p a) ^ m).map discC := ih
      _ = (colHnDisc (K := ℂ_[p]) p a m * colStepDisc (K := ℂ_[p]) p a m) *
            (normLogMatrix ℂ_[p] p a hp hp_norm ha).map ((mahlerSubstDisc ℂ_[p] p)^[m + 1]) *
            ((colConstMatrixInv ℂ_[p] p a).map discC *
              ((colConstMatrixInv ℂ_[p] p a) ^ m).map discC) := by
          rw [hsub]; simp only [Matrix.mul_assoc]
      _ = colHnDisc (K := ℂ_[p]) p a (m + 1) *
            (normLogMatrix ℂ_[p] p a hp hp_norm ha).map ((mahlerSubstDisc ℂ_[p] p)^[m + 1]) *
            ((colConstMatrixInv ℂ_[p] p a) ^ (m + 1)).map discC := by
          rw [← matrix_map_discC_mul, ← pow_succ']; rfl

/-- Every entry of `normLogMatrix ℂ_[p] p a` satisfies Amice–Vélu `o(log_p)` growth
`(1 - r) |S_a(X)_{i,j}|_r → 0` as `r → 1⁻`. -/
theorem isLittleOLogGrowth_normLogMatrix (p : ℕ) [Fact p.Prime] {a : ℤ} (ha : (p : ℤ) ∣ a)
    (i j : Fin 2) :
    IsLittleOLogGrowth (p := p)
      (normLogMatrix ℂ_[p] p a (Fact.out : p.Prime) (padicComplex_norm_p p) ha i j) := by
  have hp : p.Prime := Fact.out
  let hp_norm := padicComplex_norm_p p
  let S := normLogMatrix ℂ_[p] p a hp hp_norm ha
  obtain ⟨hinv0, hinv_lt, hθ1⟩ := mahlerBaseTheta_bounds hp
  have hθ0 : 0 < mahlerBaseTheta p := hinv0.trans hinv_lt
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hinv_lt1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp_gt1
  let M₀ : ℝ := max (max (discNorm (S 0 0) (mahlerBaseTheta p))
      (discNorm (S 0 1) (mahlerBaseTheta p)))
    (max (discNorm (S 1 0) (mahlerBaseTheta p))
      (discNorm (S 1 1) (mahlerBaseTheta p)))
  have hM₀_nonneg : 0 ≤ M₀ :=
    (discNorm_nonneg (S 0 0) hθ0 hθ1).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hS_θ : ∀ k l : Fin 2, discNorm (S k l) (mahlerBaseTheta p) ≤ M₀ := by
    intro k l
    fin_cases k <;> fin_cases l
    · exact (le_max_left _ _).trans (le_max_left _ _)
    · exact (le_max_right _ _).trans (le_max_left _ _)
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  have hnorm_at_rad : ∀ m : ℕ,
      discNorm (S i j) (mahlerRadius p m) ≤ M₀ * (p : ℝ) ^ ((m + 1) / 2) := by
    intro m
    obtain ⟨hrm0, _, hrm1⟩ := mahlerRadius_bounds hp m
    have hiter := congrFun (congrFun (iterate_mahler_normLogMatrix p ha m) i) j
    change S i j = _ at hiter
    rw [hiter]
    simp only [Matrix.mul_apply]
    have hbound : 0 ≤ M₀ * (p : ℝ) ^ ((m + 1) / 2) :=
      mul_nonneg hM₀_nonneg (pow_nonneg hp_pos.le _)
    refine discNorm_sum_le _ _ hrm0 hrm1 hbound fun l _ ↦ ?_
    rw [Finset.sum_mul]
    refine discNorm_sum_le _ _ hrm0 hrm1 hbound fun k _ ↦ ?_
    rw [Matrix.map_apply, Matrix.map_apply]
    calc discNorm (colHnDisc p a m i k * ((mahlerSubstDisc ℂ_[p] p)^[m] (S k l)) *
            discC (((colConstMatrixInv ℂ_[p] p a) ^ m) l j)) (mahlerRadius p m)
        ≤ (discNorm (colHnDisc (K := ℂ_[p]) p a m i k) (mahlerRadius p m) *
            discNorm ((mahlerSubstDisc ℂ_[p] p)^[m] (S k l)) (mahlerRadius p m)) *
            discNorm (discC (((colConstMatrixInv ℂ_[p] p a) ^ m) l j)) (mahlerRadius p m) := by
          refine (discNorm_mul_le _ _ hrm0 hrm1).trans ?_
          exact mul_le_mul_of_nonneg_right (discNorm_mul_le _ _ hrm0 hrm1)
            (discNorm_nonneg _ hrm0 hrm1)
      _ ≤ (1 * M₀) * (p : ℝ) ^ ((m + 1) / 2) := by
          rw [discNorm_iterate_mahlerSubstDisc hp hp_norm (S k l) m, discNorm_C _ hrm0 hrm1]
          exact mul_le_mul
            (mul_le_mul (discNorm_colHnDisc_le_one p a m hrm0 hrm1 i k) (hS_θ k l)
              (discNorm_nonneg _ hθ0 hθ1) zero_le_one)
            (norm_colConstMatrixInv_pow_le hp hp_norm ha m l j)
            (norm_nonneg _) (mul_nonneg zero_le_one hM₀_nonneg)
      _ = M₀ * (p : ℝ) ^ ((m + 1) / 2) := by rw [one_mul]
  have hone_sub_rad : ∀ m : ℕ,
      1 - mahlerRadius p m ≤ ((1 - mahlerBaseTheta p) / mahlerBaseTheta p) * ((p : ℝ)⁻¹) ^ m := by
    intro m
    obtain ⟨hrm0, hθ_le_rm, hrm1⟩ := mahlerRadius_bounds hp m
    have hself := mahlerRadius_pow_self hp m
    have hgeom : 1 - mahlerBaseTheta p =
        (1 - mahlerRadius p m) * ∑ k ∈ Finset.range (p ^ m), (mahlerRadius p m) ^ k := by
      calc 1 - mahlerBaseTheta p
          = 1 - mahlerRadius p m ^ p ^ m := by rw [← hself]
        _ = (1 - mahlerRadius p m) * ∑ k ∈ Finset.range (p ^ m), (mahlerRadius p m) ^ k := by
            linear_combination geom_sum_mul (mahlerRadius p m) (p ^ m)
    have hsum_ge :
        ((p ^ m : ℕ) : ℝ) * mahlerBaseTheta p ≤
          ∑ k ∈ Finset.range (p ^ m), (mahlerRadius p m) ^ k := by
      calc ((p ^ m : ℕ) : ℝ) * mahlerBaseTheta p
          = ∑ _k ∈ Finset.range (p ^ m), mahlerBaseTheta p := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ k ∈ Finset.range (p ^ m), (mahlerRadius p m) ^ k := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            rw [← hself]
            exact pow_le_pow_of_le_one hrm0.le hrm1.le (Finset.mem_range.mp hk).le
    have hpm_pos : (0 : ℝ) < ((p ^ m : ℕ) : ℝ) := by exact_mod_cast pow_pos hp.pos m
    have hprod_le :
        (1 - mahlerRadius p m) * (((p ^ m : ℕ) : ℝ) * mahlerBaseTheta p) ≤
          1 - mahlerBaseTheta p := by
      rw [hgeom]
      exact mul_le_mul_of_nonneg_left hsum_ge (sub_nonneg.mpr hrm1.le)
    have hpos_den : 0 < mahlerBaseTheta p * ((p ^ m : ℕ) : ℝ) := mul_pos hθ0 hpm_pos
    rw [inv_pow, ← Nat.cast_pow, ← div_eq_mul_inv, div_div, le_div_iff₀ hpos_den]
    linarith
  have hrad_tend : Tendsto (mahlerRadius p) atTop (𝓝 (1 : ℝ)) := by
    have hexp0 : Tendsto (fun m : ℕ ↦ (((p ^ m : ℕ) : ℝ)⁻¹)) atTop (𝓝 0) := by
      have hcongr : (fun m : ℕ ↦ (((p ^ m : ℕ) : ℝ)⁻¹)) = fun m : ℕ ↦ ((p : ℝ)⁻¹) ^ m := by
        ext m; rw [Nat.cast_pow, inv_pow]
      rw [hcongr]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one hinv0.le hinv_lt1
    have hrpow : Tendsto (fun m : ℕ ↦ (mahlerBaseTheta p) ^ (((p ^ m : ℕ) : ℝ)⁻¹))
        atTop (𝓝 ((mahlerBaseTheta p) ^ (0 : ℝ))) :=
      (Real.continuousAt_const_rpow hθ0.ne').tendsto.comp hexp0
    rwa [Real.rpow_zero] at hrpow
  let C₂ : ℝ := ((1 - mahlerBaseTheta p) / mahlerBaseTheta p) * M₀ * (p : ℝ)
  have hC₂_nonneg : 0 ≤ C₂ := by
    dsimp [C₂]
    exact mul_nonneg (mul_nonneg (div_nonneg (sub_nonneg.mpr hθ1.le) hθ0.le) hM₀_nonneg) hp_pos.le
  unfold IsLittleOLogGrowth
  change Tendsto (fun r : ℝ ↦ (1 - r) * discNorm (S i j) r) (𝓝[<] (1 : ℝ)) (𝓝 0)
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hdecay : Tendsto (fun K : ℕ ↦ C₂ * ((p : ℝ)⁻¹) ^ K) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hinv0.le hinv_lt1).const_mul C₂
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hdecay.eventually (gt_mem_nhds hε))
  have hK_lt : C₂ * ((p : ℝ)⁻¹) ^ K < ε := hK K le_rfl
  obtain ⟨hr2K0, _, hr2K1⟩ := mahlerRadius_bounds hp (2 * K)
  refine ⟨1 - mahlerRadius p (2 * K), sub_pos.mpr hr2K1, fun r hr_lt hr_dist ↦ ?_⟩
  change r < 1 at hr_lt
  rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hr_lt), neg_sub] at hr_dist
  have hr_gt : mahlerRadius p (2 * K) < r := by linarith
  have hr0 : 0 < r := hr2K0.trans hr_gt
  have hex_M : ∃ M : ℕ, r < mahlerRadius p M :=
    (hrad_tend.eventually (lt_mem_nhds hr_lt)).exists
  classical
  let N := Nat.find hex_M
  have hN_spec : r < mahlerRadius p N := Nat.find_spec hex_M
  have hN_gt : 2 * K < N := by
    by_contra hle
    exact (hN_spec.trans_le (mahlerRadius_mono hp (Nat.not_lt.mp hle))).not_gt hr_gt
  obtain ⟨m, hNm⟩ : ∃ m : ℕ, N = m + 1 := ⟨N - 1, by omega⟩
  have hm_ge : 2 * K ≤ m := by omega
  have hrm_le : mahlerRadius p m ≤ r :=
    not_lt.mp (Nat.find_min hex_M (show m < N by omega))
  have hrm1_ge : r ≤ mahlerRadius p (m + 1) := (hNm ▸ hN_spec).le
  obtain ⟨_, _, hrm1_lt1⟩ := mahlerRadius_bounds hp (m + 1)
  have hnonneg : 0 ≤ (1 - r) * discNorm (S i j) r :=
    mul_nonneg (sub_nonneg.mpr hr_lt.le) (discNorm_nonneg (S i j) hr0 hr_lt)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  have hpow_comb :
      ((p : ℝ)⁻¹) ^ m * (p : ℝ) ^ ((m + 2) / 2) ≤ (p : ℝ) * ((p : ℝ)⁻¹) ^ (m / 2) := by
    have hpos1 : 0 < (p : ℝ) ^ m := pow_pos hp_pos m
    have hpos2 : 0 < (p : ℝ) ^ (m / 2) := pow_pos hp_pos (m / 2)
    refine le_of_mul_le_mul_right ?_ (mul_pos hpos1 hpos2)
    rw [inv_pow, inv_pow]
    have hl : ((p : ℝ) ^ m)⁻¹ * (p : ℝ) ^ ((m + 2) / 2) * ((p : ℝ) ^ m * (p : ℝ) ^ (m / 2)) =
        (p : ℝ) ^ ((m + 2) / 2 + m / 2) := by
      field_simp [hpos1.ne']; rw [← pow_add]
    have hr_eq : (p : ℝ) * ((p : ℝ) ^ (m / 2))⁻¹ * ((p : ℝ) ^ m * (p : ℝ) ^ (m / 2)) =
        (p : ℝ) ^ (1 + m) := by
      field_simp [hpos2.ne']; rw [pow_add, pow_one]
    rw [hl, hr_eq]
    exact pow_le_pow_right₀ hp_gt1.le (by omega)
  calc (1 - r) * discNorm (S i j) r
      ≤ (1 - mahlerRadius p m) * discNorm (S i j) (mahlerRadius p (m + 1)) :=
        mul_le_mul (by linarith) (discNorm_mono (S i j) hr0 hrm1_ge hrm1_lt1)
          (discNorm_nonneg (S i j) hr0 hr_lt) (by linarith)
    _ ≤ (((1 - mahlerBaseTheta p) / mahlerBaseTheta p) * ((p : ℝ)⁻¹) ^ m) *
          (M₀ * (p : ℝ) ^ ((m + 1 + 1) / 2)) :=
        mul_le_mul (hone_sub_rad m) (hnorm_at_rad (m + 1))
          (discNorm_nonneg _ (mahlerRadius_bounds hp (m + 1)).1 hrm1_lt1)
          (mul_nonneg (div_nonneg (sub_nonneg.mpr hθ1.le) hθ0.le) (pow_nonneg hinv0.le m))
    _ = (((1 - mahlerBaseTheta p) / mahlerBaseTheta p) * M₀) *
          (((p : ℝ)⁻¹) ^ m * (p : ℝ) ^ ((m + 2) / 2)) := by ring
    _ ≤ (((1 - mahlerBaseTheta p) / mahlerBaseTheta p) * M₀) *
          ((p : ℝ) * ((p : ℝ)⁻¹) ^ (m / 2)) :=
        mul_le_mul_of_nonneg_left hpow_comb
          (mul_nonneg (div_nonneg (sub_nonneg.mpr hθ1.le) hθ0.le) hM₀_nonneg)
    _ = C₂ * ((p : ℝ)⁻¹) ^ (m / 2) := by dsimp [C₂]; ring
    _ ≤ C₂ * ((p : ℝ)⁻¹) ^ K :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hinv0.le hinv_lt1.le (by omega))
          hC₂_nonneg
    _ < ε := hK_lt

lemma isLittleOLogGrowth_sprungLogMatrix (p : ℕ) [Fact p.Prime] {a : ℤ} (ha : (p : ℤ) ∣ a)
    (α β : ℂ_[p]) (i j : Fin 2) :
    IsLittleOLogGrowth (p := p)
      (sprungLogMatrix ℂ_[p] p a (Fact.out : p.Prime) (padicComplex_norm_p p) ha α β i j) := by
  unfold sprungLogMatrix
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply]
  refine IsLittleOLogGrowth.add ?_ ?_
  · rw [mul_comm]
    exact (isLittleOLogGrowth_normLogMatrix p ha i 0).const_mul _
  · rw [mul_comm]
    exact (isLittleOLogGrowth_normLogMatrix p ha i 1).const_mul _

/-- First component of `V : CuspSigned.SeriesPair p` (`CuspSigned.Bounded V`) embedded in
`TruthMines.SupersingularPadicLTranscendence.OpenUnitDiscSeries ℂ_[p]`. -/
def boundedPairFirstDisc {p : ℕ} [Fact p.Prime] {V : CuspSigned.SeriesPair p}
    (hB : CuspSigned.Bounded V) :
    TruthMines.SupersingularPadicLTranscendence.OpenUnitDiscSeries ℂ_[p] :=
  boundedToOpenDiscAlgHom ℂ_[p] ⟨V.1, let ⟨M, hM⟩ := hB; ⟨M, fun n ↦ (hM n).1⟩⟩

/-- Second component of `V : CuspSigned.SeriesPair p` (`CuspSigned.Bounded V`) embedded in
`TruthMines.SupersingularPadicLTranscendence.OpenUnitDiscSeries ℂ_[p]`. -/
def boundedPairSecondDisc {p : ℕ} [Fact p.Prime] {V : CuspSigned.SeriesPair p}
    (hB : CuspSigned.Bounded V) :
    TruthMines.SupersingularPadicLTranscendence.OpenUnitDiscSeries ℂ_[p] :=
  boundedToOpenDiscAlgHom ℂ_[p] ⟨V.2, let ⟨M, hM⟩ := hB; ⟨M, fun n ↦ (hM n).2⟩⟩

lemma isLittleOLogGrowth_bounded_vecMul_sprungLogMatrix (p : ℕ) [Fact p.Prime]
    {a : ℤ} (ha : (p : ℤ) ∣ a) {V : CuspSigned.SeriesPair p} (hB : CuspSigned.Bounded V)
    (α β : ℂ_[p]) (j : Fin 2) :
    IsLittleOLogGrowth (p := p)
      ((![boundedPairFirstDisc hB, boundedPairSecondDisc hB] ᵥ*
        TruthMines.SupersingularPadicLTranscendence.sprungLogMatrix ℂ_[p] p a
          (Fact.out : p.Prime) (padicComplex_norm_p p) ha α β) j) := by
  have hB1 : IsBoundedPowerSeries ℂ_[p] (boundedPairFirstDisc hB).1 :=
    let ⟨M, hM⟩ := hB; ⟨M, fun n ↦ (hM n).1⟩
  have hB2 : IsBoundedPowerSeries ℂ_[p] (boundedPairSecondDisc hB).1 :=
    let ⟨M, hM⟩ := hB; ⟨M, fun n ↦ (hM n).2⟩
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  exact ((isLittleOLogGrowth_sprungLogMatrix p ha α β 0 j).bounded_mul hB1).add
    ((isLittleOLogGrowth_sprungLogMatrix p ha α β 1 j).bounded_mul hB2)

end TeichLiftAndLittleOLogGrowth

/-! ## Section 2: General-Modulus Mellin–Dirichlet Bridge and Prime-Level Euler Trace -/

section MellinBridgeAndPrimeEulerTrace

open ZMod SplitSymbol FrickeInterpolation FrickeForms

namespace MellinBridge

variable {m : ℕ} [NeZero m] {a : ℕ → ℂ} {C x y κ : ℝ} {w e s : ℂ} {B u : ZMod m}

def major (C b : ℝ) (n : ℕ) : ℝ := C * ((↑(n + 1 : ℕ) : ℝ) * Real.exp (-b) ^ n)

lemma major_sum (C : ℝ) {b : ℝ} (hb : 0 < b) : Summable (major C b) := by
  have hr : ‖Real.exp (-b)‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]
    linarith
  have ha := summable_pow_mul_geometric_of_norm_lt_one 1 hr
  simp only [pow_one] at ha
  have hg := summable_geometric_of_norm_lt_one hr
  unfold major
  simpa [add_mul] using (ha.add hg).mul_left C

lemma mode_bound (ha : Coeff a C) (u : ZMod m) {b : ℝ} (hx : b ≤ x) (n : ℕ) :
    ‖mode a u n x‖ ≤ major C b n * Real.exp (-x) := by
  have ht : ‖(n : ℂ) + 1‖ = (↑(n + 1 : ℕ) : ℝ) := by
    simpa using Complex.norm_natCast (n + 1)
  rw [mode, norm_mul, ht, term_norm, pow_succ, major]
  have hc := ha.pos
  have hr := Real.exp_le_exp.mpr (neg_le_neg hx)
  rw [mul_assoc C, mul_assoc (↑(n + 1 : ℕ) : ℝ), mul_left_comm C]
  gcongr
  exact ha.low n

lemma local_mode (ha : Coeff a C) (u : ZMod m) :
    LocallyIntegrableOn (vertical a u) (Ioi 0) volume := by
  apply ContinuousOn.locallyIntegrableOn _ measurableSet_Ioi
  intro x hx
  have hx' : 0 < x := hx
  have hy : 0 < x / 2 := by linarith
  have he : x ∈ Ioi (x / 2) := mem_Ioi.mpr (by linarith)
  have hc : ContinuousOn (vertical a u) (Ioi (x / 2)) := by
    apply continuousOn_tsum (f := mode a u) _ (major_sum C hy)
    · intro n z hz
      have h : x / 2 < z := hz
      have h1 : Real.exp (-z) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      have hc := ha.pos
      refine le_trans (mode_bound ha u h.le n) (mul_le_of_le_one_right ?_ h1.le)
      unfold major
      positivity
    · intro n
      exact fun t _ ↦
        (show Continuous (mode a u n) by unfold mode term; fun_prop).continuousWithinAt
  exact (hc.continuousAt (isOpen_Ioi.mem_nhds he)).continuousWithinAt

lemma small_sum {f : ℕ → ℂ} {g : ℕ → ℝ} (hg : Summable g)
    (h : ∀ n, ‖f n‖ ≤ g n) : ‖∑' n, f n‖ ≤ ∑' n, g n := by
  have hf := (Summable.of_norm_bounded hg h).norm
  exact (norm_tsum_le_tsum_norm hf).trans (hf.tsum_le_tsum h hg)

lemma top (ha : Coeff a C) (u : ZMod m) :
    vertical a u =O[atTop] fun t ↦ Real.exp (-1 * t) := by
  refine isBigO_iff.mpr ⟨∑' n, major C 1 n, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  rw [neg_one_mul, Real.norm_of_nonneg (Real.exp_pos _).le, ← tsum_mul_right]
  exact small_sum ((major_sum C one_pos).mul_right _) (mode_bound ha u hx)

lemma reverse_limit (hk : 0 < κ) (m : ℕ) [NeZero m] :
    Tendsto (fun x : ℝ ↦ (κ / m) ^ 2 / x) (𝓝[>] 0) atTop := by
  have hm := NeZero.pos m
  simp only [div_eq_mul_inv]
  exact tendsto_inv_nhdsGT_zero.const_mul_atTop (by positivity)

lemma bot (ha : Coeff a C) (hk : 0 < κ) (h : VerticalEquation a κ w B)
    (hu : IsUnit u) : vertical a u =O[𝓝[>] 0] fun x ↦ x ^ (-(0 : ℝ)) := by
  have hc := (top ha (B * u⁻¹)).trans (isLittleO_exp_neg_mul_rpow_atTop one_pos (-2)).isBigO
  obtain ⟨K, hK⟩ := isBigO_iff.mp hc
  let b := κ / m
  have hm := NeZero.pos m
  have hb : 0 < b := by unfold b; positivity
  refine isBigO_iff.mpr ⟨‖w‖ * K / b ^ 2, ?_⟩
  filter_upwards [self_mem_nhdsWithin, (reverse_limit hk m).eventually hK] with x hx hd
  have hx' : 0 < x := hx
  have hz : 0 < b ^ 2 / x := by positivity
  rw [h u hu x hx', norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    neg_zero, Real.rpow_zero, norm_one, mul_one]
  refine (mul_le_mul_of_nonneg_left hd (by positivity)).trans ?_
  change ‖w‖ * (b ^ 2 / x ^ 2) * (K * ‖(b ^ 2 / x) ^ (-(2 : ℝ))‖) ≤ _
  rw [Real.rpow_neg hz.le, Real.rpow_two, Real.norm_of_nonneg (by positivity)]
  exact le_of_eq (by field_simp)

def additive (a : ℕ → ℂ) (u : ZMod m) (s : ℂ) : ℂ := mellin (vertical a u) s / Complex.Gamma s

lemma holomorphic (ha : Coeff a C) (hk : 0 < κ) (h : VerticalEquation a κ w B)
    (hu : IsUnit u) (hs : 0 < s.re) : DifferentiableAt ℂ (additive a u) s := by
  apply (mellin_differentiableAt_of_isBigO_rpow_exp one_pos
    (local_mode ha u) (top ha u) (bot ha hk h hu) hs).div _ (Complex.Gamma_ne_zero_of_re_pos hs)
  apply Complex.differentiableAt_Gamma
  rintro n rfl
  simp at hs
  exact (Nat.cast_nonneg n).not_gt hs

lemma vanish (ha : Coeff a C) (u : ZMod m) :
    Tendsto (fun x ↦ expansion a (Real.exp (-x)) u) atTop (𝓝 0) := by
  apply IsBigO.trans_tendsto _ Real.tendsto_exp_neg_atTop_nhds_zero
  refine isBigO_iff.mpr ⟨∑' n, major C 1 n, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← tsum_mul_right]
  change ‖∑' n, term a u n x‖ ≤ _
  apply small_sum ((major_sum C one_pos).mul_right _)
  intro n
  refine le_trans ?_ (mode_bound ha u hx n)
  have ht : ‖(n : ℂ) + 1‖ = (↑(n + 1 : ℕ) : ℝ) := by
    simpa using Complex.norm_natCast (n + 1)
  rw [mode, norm_mul, ht]
  apply le_mul_of_one_le_left (norm_nonneg _)
  exact_mod_cast Nat.succ_pos n

lemma central (ha : Coeff a C) (hk : 0 < κ) (h : VerticalEquation a κ w B)
    (hu : IsUnit u) : additive a u 1 = raw a κ w B u := by
  let F (x : ℝ) := if x = 0 then -raw a κ w B u else -expansion a (Real.exp (-x)) u
  have h0 : F 0 = -raw a κ w B u := ite_eq_left rfl
  have hm := NeZero.pos m
  have ht (x : ℝ) (hx : 0 < x) :
      F x = -expansion a (Real.exp (-x)) u := ite_eq_right hx.ne'
  have hc : ContinuousWithinAt F (Ici 0) 0 := by
    rw [← Set.Ioi_insert, continuousWithinAt_insert_self, ContinuousWithinAt, h0]
    have hv := ((vanish ha (B * u⁻¹)).comp (reverse_limit hk m)).const_mul w
    have hv' := hv.sub (tendsto_const_nhds (x := raw a κ w B u))
    rw [mul_zero, zero_sub] at hv'
    apply hv'.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : 0 < x := hx
    rw [ht _ hx', from_vertical ha hk h u hu x ((κ / m) ^ 2 / x) hx' (by positivity)
      (by field_simp), symbol]
    simp only [Function.comp_apply]
    ring
  have hd (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) : HasDerivAt F (vertical a u x) x := by
    have hd' := (series_deriv ha (mem_Ioi.mp hx) u).neg
    rw [neg_neg] at hd'
    apply hd'.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
    exact ht y hy
  have hv : Tendsto F atTop (𝓝 0) := by
    have hz := (vanish ha u).neg
    rw [neg_zero] at hz
    exact hz.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ (ht x hx).symm)
  have hi : IntegrableOn (vertical a u) (Ioi 0) volume := by
    simpa [MellinConvergent] using mellinConvergent_of_isBigO_rpow_exp one_pos
      (local_mode ha u) (top ha u) (bot ha hk h hu) (show 0 < (1 : ℂ).re by simp)
  simpa [additive, mellin, h0] using integral_Ioi_of_hasDerivAt_of_tendsto hc hd hi hv

def weight (a : ℕ → ℂ) (n : ℕ) : ℂ := ((n : ℂ) + 1) * a n

def amplitude (a : ℕ → ℂ) (u : ZMod m) (n : ℕ) : ℂ :=
  weight a n * stdAddChar (((n : ZMod m) + 1) * u)

lemma weighted_sum (ha : Coeff a C) (u : ZMod m) (hs : 2 < s.re) :
    Summable (fun n : ℕ ↦ ‖amplitude a u n‖ / (↑(n + 1 : ℕ) : ℝ) ^ s.re) := by
  have hm := Real.summable_one_div_nat_rpow.mpr (show 1 < s.re - 1 by linarith)
  apply Summable.of_nonneg_of_le (fun _ ↦ by positivity) _
    (((summable_nat_add_iff 1).mpr hm).mul_left C)
  intro n
  have ht : ‖(n : ℂ) + 1‖ = (↑(n + 1 : ℕ) : ℝ) := by
    simpa using Complex.norm_natCast (n + 1)
  have hn : 0 < (↑(n + 1 : ℕ) : ℝ) := by positivity
  rw [amplitude, weight, norm_mul, norm_mul, ht, char_norm, mul_one, Real.rpow_sub hn, Real.rpow_one]
  have he : 0 < (↑(n + 1 : ℕ) : ℝ) ^ s.re := by positivity
  field_simp
  exact ha.low n

lemma mode_sum (ha : Coeff a C) (u : ZMod m) (hx : 0 < x) :
    HasSum (fun n : ℕ ↦ amplitude a u n * ↑(Real.exp (-(↑(n + 1 : ℕ) : ℝ) * x)))
      (vertical a u x) := by
  have hb := Summable.of_norm_bounded ((major_sum C hx).mul_right _) (mode_bound ha u (le_refl x))
  apply hb.hasSum.congr_fun
  intro n
  rw [neg_mul, ← mul_neg, Real.exp_nat_mul, Complex.ofReal_pow, mode, term, amplitude, weight]
  ring

lemma dirichlet (ha : Coeff a C) (u : ZMod m) (hs : 2 < s.re) :
    HasSum (fun n : ℕ ↦ amplitude a u n / ((n : ℂ) + 1) ^ s) (additive a u s) := by
  have hs' : 0 < s.re := by linarith
  have hsum := hasSum_mellin (F := vertical a u) (fun _ ↦ Or.inr (by positivity)) hs'
    (fun _ h ↦ mode_sum ha u (mem_Ioi.mp h)) (weighted_sum ha u hs)
  apply (hsum.div_const (Complex.Gamma s)).congr_fun
  intro n
  push_cast
  rw [mul_div_assoc, mul_div_cancel_left₀ _ (Complex.Gamma_ne_zero_of_re_pos hs')]

end MellinBridge

/-- Prime-level Ramanujan sum over `(ZMod p)ˣ`:
`∑_{u ∈ (ZMod p)ˣ} e(k u / p) = (if p ∣ k then p else 0) - 1`. -/
lemma ramanujan_sum_prime_units (p k : ℕ) [Fact p.Prime] :
    (∑ u : (ZMod p)ˣ, stdAddChar ((k : ZMod p) * (u : ZMod p))) =
      (if p ∣ k then (p : ℂ) else 0) - 1 := by
  have h0 : (0 : ZMod p) ∈ (Finset.univ : Finset (ZMod p)) := Finset.mem_univ 0
  have hsplit :
      (∑ y : ZMod p, stdAddChar ((k : ZMod p) * y)) =
        1 + ∑ y ∈ (Finset.univ : Finset (ZMod p)).erase 0, stdAddChar ((k : ZMod p) * y) := by
    rw [← Finset.add_sum_erase _ _ h0, mul_zero, AddChar.map_zero_eq_one]
  have hbij :
      (∑ u : (ZMod p)ˣ, stdAddChar ((k : ZMod p) * (u : ZMod p))) =
        ∑ y ∈ (Finset.univ : Finset (ZMod p)).erase 0, stdAddChar ((k : ZMod p) * y) := by
    refine Finset.sum_bij (fun (u : (ZMod p)ˣ) _ ↦ (u : ZMod p))
      (fun u _ ↦ Finset.mem_erase.mpr ⟨Units.ne_zero u, Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Units.ext h)
      (fun y hy ↦ ⟨Units.mk0 y (Finset.mem_erase.mp hy).1, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  have hsplit' :
      (∑ y ∈ (Finset.univ : Finset (ZMod p)).erase 0, stdAddChar ((k : ZMod p) * y)) =
        (∑ y : ZMod p, stdAddChar ((k : ZMod p) * y)) - 1 := by
    linear_combination -hsplit
  rw [hbij, hsplit', char_sum]
  simp [ZMod.natCast_eq_zero_iff]

/-- **Prime-Level Euler-Factor Central Identity**:
for any Fricke eigenform `f : S2 N` (`p ∤ N`) satisfying `Hecke p A (coeffs f)`,
`∑_{u ∈ (ZMod p)ˣ} raw_p(u) = (A - 2) * raw_1(0)`. -/
theorem sum_units_raw_prime_eq {p N : ℕ} [Fact p.Prime] [NeZero N] {f : S2 N}
    {w : ℂ} {C : ℝ} {A : ℤ}
    (hf : Fricke f w) (ha : Coeff (coeffs f) C) (hN : ¬ p ∣ N)
    (hh : HeckeTrace.Hecke p A (coeffs f)) :
    (∑ u : (ZMod p)ˣ, raw (coeffs f) (kappa N) w (fricke N p) (u : ZMod p)) =
      ((A : ℂ) - 2) * raw (coeffs f) (kappa N) w (fricke N 1) (0 : ZMod 1) := by
  have hp : p.Prime := Fact.out
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hNp : IsUnit (-(N : ZMod p)) := by
    have h1 : IsUnit (-(N : ZMod (p ^ 1))) := fr_unit (p := p) hN 1
    rwa [pow_one] at h1
  have hv_p : VerticalEquation (m := p) (coeffs f) (kappa N) w (fricke N p) :=
    derived f hf hNp
  have hu1 : IsUnit (0 : ZMod 1) := by
    have : (0 : ZMod 1) = 1 := Subsingleton.elim _ _
    rw [this]; exact isUnit_one
  have hN1 : IsUnit (-(N : ZMod 1)) := by
    have : (-(N : ZMod 1)) = 1 := Subsingleton.elim _ _
    rw [this]; exact isUnit_one
  have hv_1 : VerticalEquation (m := 1) (coeffs f) (kappa N) w (fricke N 1) :=
    derived f hf hN1
  let L_p_sum : ℂ → ℂ := fun s ↦
    ∑ u : (ZMod p)ˣ, MellinBridge.additive (m := p) (coeffs f) (u : ZMod p) s
  let L_1 : ℂ → ℂ := MellinBridge.additive (m := 1) (coeffs f) (0 : ZMod 1)
  let L_1_mod : ℂ → ℂ := fun s ↦
    ((A : ℂ) * (p : ℂ) ^ (1 - s) - (p : ℂ) ^ (2 - 2 * s) - 1) * L_1 s
  have h_at_1_lhs :
      L_p_sum 1 = ∑ u : (ZMod p)ˣ, raw (coeffs f) (kappa N) w (fricke N p) (u : ZMod p) := by
    dsimp [L_p_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    exact MellinBridge.central ha (kappa_pos N) hv_p u.isUnit
  have h_at_1_rhs :
      L_1_mod 1 = ((A : ℂ) - 2) * raw (coeffs f) (kappa N) w (fricke N 1) (0 : ZMod 1) := by
    dsimp [L_1_mod, L_1]
    rw [MellinBridge.central ha (kappa_pos N) hv_1 hu1]
    have h1 : (1 : ℂ) - 1 = 0 := sub_self 1
    have h2 : (2 : ℂ) - 2 * 1 = 0 := by ring
    rw [h1, h2, Complex.cpow_zero]
    ring
  rw [← h_at_1_lhs, ← h_at_1_rhs]
  have hdiff_lhs : DifferentiableOn ℂ L_p_sum {s : ℂ | 0 < s.re} := by
    intro s hs
    exact (DifferentiableAt.fun_sum fun u _ ↦
      MellinBridge.holomorphic ha (kappa_pos N) hv_p u.isUnit hs).differentiableWithinAt
  have hdiff_rhs : DifferentiableOn ℂ L_1_mod {s : ℂ | 0 < s.re} := by
    intro s hs
    have hcp1 : DifferentiableAt ℂ (fun z : ℂ ↦ (p : ℂ) ^ (1 - z)) s :=
      ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).const_cpow (Or.inl hp_ne)
    have hcp2 : DifferentiableAt ℂ (fun z : ℂ ↦ (p : ℂ) ^ (2 - 2 * z)) s :=
      ((differentiableAt_const (2 : ℂ)).sub
        ((differentiableAt_const (2 : ℂ)).mul differentiableAt_id)).const_cpow (Or.inl hp_ne)
    have heul : DifferentiableAt ℂ
        (fun z : ℂ ↦ (A : ℂ) * (p : ℂ) ^ (1 - z) - (p : ℂ) ^ (2 - 2 * z) - 1) s :=
      (((differentiableAt_const (A : ℂ)).mul hcp1).sub hcp2).sub (differentiableAt_const 1)
    exact (heul.mul (MellinBridge.holomorphic ha (kappa_pos N) hv_1 hu1 hs)).differentiableWithinAt
  suffices heq : Set.EqOn L_p_sum L_1_mod {s : ℂ | 0 < s.re} from
    heq (show (0 : ℝ) < (1 : ℂ).re by simp)
  have ho : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hc : IsPreconnected {s : ℂ | 0 < s.re} := (convex_halfSpace_re_gt 0).isPreconnected
  apply (hdiff_lhs.analyticOnNhd ho).eqOn_of_preconnected_of_eventuallyEq
    (hdiff_rhs.analyticOnNhd ho) hc (show (3 : ℂ) ∈ {s : ℂ | 0 < s.re} by norm_num)
  have ht : IsOpen {s : ℂ | 2 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  filter_upwards [ht.mem_nhds (show (3 : ℂ) ∈ {s : ℂ | 2 < s.re} by norm_num)] with s hs
  change 2 < s.re at hs
  let b : ℕ → ℂ := fun k ↦ (k : ℂ) * HeckeTrace.pad (coeffs f) k
  have hb_succ : ∀ n : ℕ, MellinBridge.weight (coeffs f) n = b (n + 1) := by
    intro n; simp [b, MellinBridge.weight, HeckeTrace.pad]
  have hb_hecke : ∀ k : ℕ,
      b (p * k) = (A : ℂ) * b k - if p ∣ k then (p : ℂ) * b (k / p) else 0 := by
    intro k
    have hk := congrArg (fun z : ℂ ↦ (k : ℂ) * z) (hh k)
    have hl : (k : ℂ) * ((p : ℂ) * HeckeTrace.pad (coeffs f) (p * k)) = b (p * k) := by
      dsimp [b]; push_cast; ring
    change (k : ℂ) * ((p : ℂ) * HeckeTrace.pad (coeffs f) (p * k)) =
      (k : ℂ) * ((A : ℂ) * HeckeTrace.pad (coeffs f) k -
        if p ∣ k then HeckeTrace.pad (coeffs f) (k / p) else 0) at hk
    rw [hl, mul_sub] at hk
    rw [hk]
    congr 1
    · dsimp [b]; ring
    · by_cases hd : p ∣ k
      · obtain ⟨l, rfl⟩ := hd
        simp only [dvd_mul_right, ↓reduceIte, Nat.mul_div_cancel_left l hp.pos, b]
        push_cast; ring
      · simp [hd]
  have hsum_1 : HasSum (fun k : ℕ ↦ b k / (k : ℂ) ^ s) (L_1 s) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, b, Nat.cast_zero, zero_mul, zero_div, sub_zero]
    refine (MellinBridge.dirichlet ha (0 : ZMod 1) hs).congr_fun fun n ↦ ?_
    have h0 : stdAddChar (((n : ZMod 1) + 1) * (0 : ZMod 1)) = 1 := by
      rw [mul_zero, AddChar.map_zero_eq_one]
    rw [MellinBridge.amplitude, h0, mul_one, hb_succ n]
    dsimp [b]; push_cast; rfl
  have hsum_p :
      HasSum (fun k : ℕ ↦ ((if p ∣ k then (p : ℂ) else 0) - 1) * (b k / (k : ℂ) ^ s))
        (L_p_sum s) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, b, Nat.cast_zero, zero_mul, zero_div, mul_zero, sub_zero]
    have hfin := hasSum_sum (s := (Finset.univ : Finset (ZMod p)ˣ))
      (f := fun (u : (ZMod p)ˣ) (n : ℕ) ↦
        MellinBridge.amplitude (coeffs f) (u : ZMod p) n / ((n : ℂ) + 1) ^ s)
      (a := fun u : (ZMod p)ˣ ↦ MellinBridge.additive (coeffs f) (u : ZMod p) s)
      (fun u _ ↦ MellinBridge.dirichlet ha (u : ZMod p) hs)
    refine hfin.congr_fun fun n ↦ ?_
    have hcast : ((n : ZMod p) + 1) = ((n + 1 : ℕ) : ZMod p) := by push_cast; rfl
    symm
    calc ∑ u : (ZMod p)ˣ,
          MellinBridge.amplitude (coeffs f) (u : ZMod p) n / ((n : ℂ) + 1) ^ s
        = (∑ u : (ZMod p)ˣ, stdAddChar (((n + 1 : ℕ) : ZMod p) * (u : ZMod p))) *
            (b (n + 1) / ((n + 1 : ℕ) : ℂ) ^ s) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [MellinBridge.amplitude, hcast, hb_succ n]
          dsimp [b]; push_cast; ring
      _ = ((if p ∣ n + 1 then (p : ℂ) else 0) - 1) *
            (((n + 1 : ℕ) : ℂ) * HeckeTrace.pad (coeffs f) (n + 1) / ((n + 1 : ℕ) : ℂ) ^ s) := by
          rw [ramanujan_sum_prime_units p (n + 1)]
  have hcpow_mul : ∀ m : ℕ, ((p * m : ℕ) : ℂ) ^ s = (p : ℂ) ^ s * (m : ℂ) ^ s := by
    intro m
    have hcast : ((p * m : ℕ) : ℂ) = ((p : ℝ) : ℂ) * ((m : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg p) (Nat.cast_nonneg m)]
    push_cast; rfl
  have hps_ne : (p : ℂ) ^ s ≠ 0 := by
    intro h0
    have hn : ‖(p : ℂ) ^ s‖ = 0 := by rw [h0, norm_zero]
    rw [show (p : ℂ) = ((p : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast hp.pos)] at hn
    exact (Real.rpow_pos_of_pos (by exact_mod_cast hp.pos) s.re).ne' hn
  have hcp1_eq : (p : ℂ) / (p : ℂ) ^ s = (p : ℂ) ^ (1 - s) := by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ hp_ne, Complex.cpow_one, Complex.cpow_neg,
      div_eq_mul_inv]
  have hcp2_eq : ((p : ℂ) * (p : ℂ)) / ((p : ℂ) ^ s * (p : ℂ) ^ s) = (p : ℂ) ^ (2 - 2 * s) := by
    have h2s : (2 : ℂ) - 2 * s = (1 - s) + (1 - s) := by ring
    rw [h2s, Complex.cpow_add _ _ hp_ne, ← hcp1_eq, div_mul_div_comm]
  have hsum_div :
      HasSum (fun k : ℕ ↦ (if p ∣ k then (p : ℂ) else 0) * (b k / (k : ℂ) ^ s))
        (L_p_sum s + L_1 s) := by
    refine (hsum_p.add hsum_1).congr_fun fun k ↦ ?_
    ring
  rw [HeckeTrace.thin hp.pos (fun k hk ↦ by simp [hk])] at hsum_div
  have hsum_sub2 :
      HasSum (fun m : ℕ ↦
        (if p ∣ m then (p : ℂ) * ((p : ℂ) * b (m / p)) / (((p * m : ℕ) : ℂ) ^ s) else 0))
        ((p : ℂ) ^ (2 - 2 * s) * L_1 s) := by
    rw [HeckeTrace.thin hp.pos (fun m hm ↦ by simp [hm])]
    refine (hsum_1.mul_left ((p : ℂ) ^ (2 - 2 * s))).congr_fun fun l ↦ ?_
    rw [ite_eq_left (dvd_mul_right p l), Nat.mul_div_cancel_left l hp.pos,
      hcpow_mul (p * l), hcpow_mul l, ← hcp2_eq]
    ring
  have hsum_A :
      HasSum (fun m : ℕ ↦ (p : ℂ) * ((A : ℂ) * b m) / (((p * m : ℕ) : ℂ) ^ s))
        ((A : ℂ) * (p : ℂ) ^ (1 - s) * L_1 s) := by
    refine (hsum_1.mul_left ((A : ℂ) * (p : ℂ) ^ (1 - s))).congr_fun fun m ↦ ?_
    rw [hcpow_mul m, ← hcp1_eq]
    ring
  have hsum_rhs :
      HasSum (fun m : ℕ ↦ (p : ℂ) * (b (p * m) / ((p * m : ℕ) : ℂ) ^ s))
        (((A : ℂ) * (p : ℂ) ^ (1 - s) - (p : ℂ) ^ (2 - 2 * s)) * L_1 s) := by
    have hdiff := hsum_A.sub hsum_sub2
    rw [← sub_mul] at hdiff
    refine hdiff.congr_fun fun m ↦ ?_
    rw [hb_hecke m]
    by_cases hd : p ∣ m
    · simp only [hd, ↓reduceIte]; ring
    · simp only [hd, ↓reduceIte]; ring
  have hsum_div' :
      HasSum (fun m : ℕ ↦ (p : ℂ) * (b (p * m) / ((p * m : ℕ) : ℂ) ^ s))
        (L_p_sum s + L_1 s) :=
    hsum_div.congr_fun fun m ↦ by simp [dvd_mul_right]
  have heq_add := hsum_div'.unique hsum_rhs
  dsimp [L_1_mod]
  linear_combination heq_add

end MellinBridgeAndPrimeEulerTrace


/-! ## Section 3: General-Prime Unit Chart, Teichmüller–Wild Bijection, Gauss Twists, and
    General-Tame Modular Symbol Table -/

section GeneralPrimeGaussTwistsAndTable

open Finset AddChar ZMod SplitSymbol FrickeInterpolation FrickeForms MellinBridge

lemma general_binomial (p n : ℕ) [Fact p.Prime] :
    ∃ r : ℕ, (1 + p ^ sprungCExp p) ^ (p ^ n) = 1 + p ^ (sprungCExp p + n) * (1 + p * r) := by
  have hp : p.Prime := Fact.out
  induction n with
  | zero =>
    exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨r, hr⟩ := ih
    rw [pow_succ p n, pow_mul, hr]
    by_cases hp2 : p = 2
    · subst hp2
      simp only [sprungCExp, ↓reduceIte]
      refine ⟨r + 2 ^ n * (1 + 2 * r) ^ 2, ?_⟩
      rw [pow_add, pow_add, pow_succ 2 n]
      ring
    · have hp3 : 3 ≤ p := by have := hp.two_le; omega
      simp only [sprungCExp, hp2, ↓reduceIte]
      set A : ℕ := p ^ (1 + n) * (1 + p * r)
      rw [add_comm 1 A, add_pow]
      have h0 : (0 : ℕ) ∈ Finset.range (p + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ p)
      rw [← Finset.add_sum_erase _ _ h0]
      have h1 : (1 : ℕ) ∈ (Finset.range (p + 1)).erase 0 :=
        Finset.mem_erase.mpr ⟨by decide, Finset.mem_range.mpr (by omega)⟩
      rw [← Finset.add_sum_erase _ _ h1]
      simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, pow_one,
        Nat.choose_one_right, Nat.cast_id]
      have hdvd : p ^ (1 + (n + 1) + 1) ∣
          ∑ i ∈ ((Finset.range (p + 1)).erase 0).erase 1, A ^ i * p.choose i := by
        refine Finset.dvd_sum fun i hi ↦ ?_
        have hi1 : i ≠ 1 := (Finset.mem_erase.mp hi).1
        have hi0 : i ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        rcases eq_or_ne i 2 with rfl | hi2
        · have hch : p ∣ p.choose 2 := hp.dvd_choose_self (by decide) hp3
          have hA2 : p ^ (2 * (1 + n)) ∣ A ^ 2 := by
            dsimp [A]
            rw [mul_pow, ← pow_mul, mul_comm (1 + n) 2]
            exact dvd_mul_right _ _
          have hmul : p ^ (2 * (1 + n) + 1) ∣ A ^ 2 * p.choose 2 := by
            rw [pow_succ]
            exact mul_dvd_mul hA2 hch
          exact dvd_trans (pow_dvd_pow p (by omega)) hmul
        · have hi3 : 3 ≤ i := by omega
          have hexp : 1 + (n + 1) + 1 ≤ (1 + n) * i := by nlinarith
          dsimp [A]
          rw [mul_pow, ← pow_mul]
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow p hexp) _) _
      obtain ⟨q, hq⟩ := hdvd
      refine ⟨r + q, ?_⟩
      rw [hq]
      dsimp [A]
      rw [show 1 + (n + 1) + 1 = (1 + (n + 1)) + 1 by omega,
        show 1 + (n + 1) = (1 + n) + 1 by omega,
        pow_succ p ((1 + n) + 1), pow_succ p (1 + n)]
      ring

lemma general_canonical (p : ℕ) [Fact p.Prime] :
    Chart p (sprungCExp p) (1 + p ^ sprungCExp p) := by
  intro n
  have hp : p.Prime := Fact.out
  have h1 : (↑(1 + p ^ sprungCExp p) : ZMod (p ^ (sprungCExp p + n))) ^ (p ^ n) = 1 := by
    rw [← Nat.cast_pow, (general_binomial p n).choose_spec]
    simp
  apply IsPrimitiveRoot.iff_orderOf.mpr
  obtain ⟨k, hk, e⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one h1)
  by_cases he : k = n
  · rwa [he] at e
  have h0 := orderOf_dvd_iff_pow_eq_one.mp
    (show orderOf (↑(1 + p ^ sprungCExp p) : ZMod (p ^ (sprungCExp p + n))) ∣ p ^ k by rw [e])
  obtain ⟨r, hr⟩ := general_binomial p k
  rw [← Nat.cast_pow, hr, Nat.cast_add, Nat.cast_one, add_eq_left,
    ZMod.natCast_eq_zero_iff] at h0
  have h2 := dvd_trans (pow_dvd_pow p (show sprungCExp p + k + 1 ≤ sprungCExp p + n by omega)) h0
  rw [pow_succ, Nat.mul_dvd_mul_iff_left (pow_pos hp.pos _)] at h2
  have h3 := (Nat.dvd_add_left (dvd_mul_right p r)).mp h2
  exact False.elim (hp.not_dvd_one h3)

lemma tameMod_eq_pow_sprungCExp (p : ℕ) :
    (if p = 2 then 4 else p) = p ^ sprungCExp p := by
  by_cases hp2 : p = 2
  · subst hp2; rfl
  · simp [sprungCExp, hp2]

/-- Canonical mod-`p^{c(p)}` projection `(ZMod (p ^ (sprungCExp p + n)))ˣ →* TameDelta p`. -/
def tameProj (p n : ℕ) : (ZMod (p ^ (sprungCExp p + n)))ˣ →* TameDelta p :=
  (zmodUnitsCongr (tameMod_eq_pow_sprungCExp p).symm).comp
    (ZMod.unitsMap (pow_dvd_pow p (Nat.le_add_right (sprungCExp p) n)))

lemma zmod_pow_prime_pow_self (p n : ℕ) [Fact p.Prime] (x : ZMod p) :
    x ^ (p ^ n) = x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_mul, ih, ZMod.pow_card]

lemma zmodUnitsCongr_val {a b : ℕ} (h : a = b) (u : (ZMod a)ˣ) :
    ((zmodUnitsCongr h u : (ZMod b)ˣ) : ZMod b) = ZMod.cast (u : ZMod a) := by
  subst h
  simp [zmodUnitsCongr]

lemma zmodUnitsCongr_symm_apply {a b : ℕ} (h : a = b) (u : (ZMod a)ˣ) :
    zmodUnitsCongr h.symm (zmodUnitsCongr h u) = u := by
  subst h
  rfl

lemma zmodUnitsCongr_neg_one {a b : ℕ} (h : a = b) :
    zmodUnitsCongr h (-1) = -1 := by
  subst h
  rfl

lemma zmod_unitsMap_val {a b : ℕ} (h : a ∣ b) (w : (ZMod b)ˣ) :
    ((ZMod.unitsMap h w : (ZMod a)ˣ) : ZMod a) = ZMod.castHom h (ZMod a) (w : ZMod b) := rfl

lemma teichLift_two_apply (n : ℕ) [Fact (Nat.Prime 2)] (δ : TameDelta 2) :
    ((teichLift 2 n δ : (ZMod (2 ^ (sprungCExp 2 + n)))ˣ) :
        ZMod (2 ^ (sprungCExp 2 + n))) =
      ((teichLiftTwo n δ : (ZMod (2 ^ (2 + n)))ˣ) : ZMod (2 ^ (2 + n))) := by
  unfold teichLift
  rw [dite_eq_left rfl]
  rfl

lemma teichLift_odd_val {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (n : ℕ) (δ : TameDelta p) :
    let h1 : (if p = 2 then 4 else p) = p := ite_eq_right hp2
    ((teichLift p n δ : (ZMod (p ^ (sprungCExp p + n)))ˣ) :
        ZMod (p ^ (sprungCExp p + n))) =
      (((zmodUnitsCongr h1 δ : (ZMod p)ˣ) : ZMod p).val :
        ZMod (p ^ (sprungCExp p + n))) ^ (p ^ n) := by
  intro h1
  unfold teichLift
  rw [dite_eq_right hp2, MonoidHom.comp_apply, MonoidHom.comp_apply, zmodUnitsCongr_val]
  have hc : sprungCExp p = 1 := ite_eq_right hp2
  let u : (ZMod p)ˣ := zmodUnitsCongr h1 δ
  change ZMod.cast (((u : ZMod p).val : ZMod (p ^ (1 + n))) ^ (p ^ n)) =
    ((u : ZMod p).val : ZMod (p ^ (sprungCExp p + n))) ^ (p ^ n)
  have heq : p ^ (1 + n) = p ^ (sprungCExp p + n) := by rw [hc]
  revert heq
  rw [hc]
  intro _
  simp

lemma tameProj_teichLift (p n : ℕ) [Fact p.Prime] (δ : TameDelta p) :
    tameProj p n (teichLift p n δ) = δ := by
  by_cases hp2 : p = 2
  · subst hp2
    have h4 : ∀ u : (ZMod 4)ˣ, u = 1 ∨ u = -1 := by decide
    rcases h4 δ with rfl | rfl
    · simp
    · have hneg2 : teichLift 2 n (-1) = -1 := by
        unfold teichLift
        rw [dite_eq_left rfl, MonoidHom.comp_apply, MonoidHom.comp_apply]
        have hz1 : zmodUnitsCongr (rfl : (if 2 = 2 then 4 else 2) = 4) (-1 : TameDelta 2) =
            (-1 : (ZMod 4)ˣ) := rfl
        have h2 : teichLiftTwo n (-1) = -1 := by
          unfold teichLiftTwo
          change (if ((-1 : (ZMod 4)ˣ) : ZMod 4) = 1 then 1 else -1) = -1
          exact ite_eq_right (by decide)
        rw [hz1, h2, zmodUnitsCongr_neg_one]
      have hmap_neg :
          ZMod.unitsMap (pow_dvd_pow 2 (Nat.le_add_right (sprungCExp 2) n)) (-1) = -1 := by
        apply Units.ext
        rw [zmod_unitsMap_val, Units.val_neg, Units.val_one, map_neg, map_one,
          Units.val_neg, Units.val_one]
      rw [hneg2, tameProj, MonoidHom.comp_apply, hmap_neg, zmodUnitsCongr_neg_one]
  · apply Units.ext
    have hpow1 : p ^ sprungCExp p = p := by
      unfold sprungCExp
      rw [ite_eq_right hp2, pow_one]
    have h1 : (if p = 2 then 4 else p) = p := ite_eq_right hp2
    rw [tameProj, MonoidHom.comp_apply, zmodUnitsCongr_val, zmod_unitsMap_val,
      teichLift_odd_val hp2 n δ, map_pow, map_natCast]
    let k : ℕ := ((zmodUnitsCongr h1 δ : (ZMod p)ˣ) : ZMod p).val
    let d : ZMod (if p = 2 then 4 else p) :=
      ((δ : (ZMod (if p = 2 then 4 else p))ˣ) : ZMod (if p = 2 then 4 else p))
    have hk_eq : (k : ZMod p) = ZMod.cast d := by
      dsimp [k, d]
      rw [ZMod.natCast_zmod_val, zmodUnitsCongr_val]
    change ZMod.cast ((k : ZMod (p ^ sprungCExp p)) ^ (p ^ n)) = d
    clear_value k d
    clear δ
    revert d hk_eq
    rw [h1, hpow1]
    intro d hk_eq
    simp only [ZMod.cast_id', id_eq] at hk_eq ⊢
    rw [zmod_pow_prime_pow_self p n, hk_eq]

lemma tameProj_coord (p n : ℕ) [Fact p.Prime] (x : ZMod (p ^ n)) :
    tameProj p n (((general_canonical p).unit x).unit) = 1 := by
  unfold tameProj
  have hunit :
      ZMod.unitsMap (pow_dvd_pow p (Nat.le_add_right (sprungCExp p) n))
        (((general_canonical p).unit x).unit) = 1 := by
    apply Units.ext
    change reduce p (sprungCExp p) (Nat.zero_le n)
      (coord (1 + p ^ sprungCExp p) (sprungCExp p) x) = 1
    exact (general_canonical p).base x
  rw [MonoidHom.comp_apply, hunit, map_one]

/-- Direct-product map `(δ, x) ↦ teichLift p n δ * (1 + p^{c(p)})^x` into
`(ZMod (p ^ (sprungCExp p + n)))ˣ`. -/
def tameWildMul (p n : ℕ) [Fact p.Prime] (zx : TameDelta p × ZMod (p ^ n)) :
    (ZMod (p ^ (sprungCExp p + n)))ˣ :=
  teichLift p n zx.1 * ((general_canonical p).unit zx.2).unit

lemma tameWildMul_bijective (p n : ℕ) [Fact p.Prime] :
    Function.Bijective (tameWildMul p n) := by
  have hp : p.Prime := Fact.out
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, ?_⟩
  · rintro ⟨δ₁, x₁⟩ ⟨δ₂, x₂⟩ h
    have hproj := congrArg (tameProj p n) h
    simp only [tameWildMul, map_mul, tameProj_teichLift, tameProj_coord, mul_one] at hproj
    subst hproj
    have hwild : ((general_canonical p).unit x₁).unit = ((general_canonical p).unit x₂).unit :=
      mul_left_cancel h
    have hval : coord (1 + p ^ sprungCExp p) (sprungCExp p) x₁ =
        coord (1 + p ^ sprungCExp p) (sprungCExp p) x₂ :=
      congrArg Units.val hwild
    exact Prod.ext rfl ((general_canonical p).inj n hval)
  · have hc_pos : 1 ≤ sprungCExp p := sprungCExp_pos p
    rw [Fintype.card_prod, ZMod.card]
    conv_rhs => rw [ZMod.card_units_eq_totient, Nat.totient_prime_pow hp (by omega)]
    by_cases hp2 : p = 2
    · subst hp2
      have hcard4 : Fintype.card (TameDelta 2) = 2 := by decide
      rw [hcard4]
      simp only [sprungCExp, ↓reduceIte, show 2 + n - 1 = n + 1 by omega, pow_succ 2 n]
      ring
    · have h1 : (if p = 2 then 4 else p) = p := ite_eq_right hp2
      have hc : sprungCExp p = 1 := ite_eq_right hp2
      have hcard : Fintype.card (TameDelta p) = p - 1 := by
        have hEquiv : TameDelta p ≃ (ZMod p)ˣ :=
          { toFun := zmodUnitsCongr h1
            invFun := zmodUnitsCongr h1.symm
            left_inv := zmodUnitsCongr_symm_apply h1
            right_inv := zmodUnitsCongr_symm_apply h1.symm }
        rw [Fintype.card_congr hEquiv, ZMod.card_units_eq_totient, Nat.totient_prime hp]
      rw [hcard, hc, show 1 + n - 1 = n by omega]
      ring

/-- Canonical bijection `TameDelta p × ZMod (p ^ n) ≃ (ZMod (p ^ (sprungCExp p + n)))ˣ`. -/
def tameWildEquiv (p n : ℕ) [Fact p.Prime] :
    TameDelta p × ZMod (p ^ n) ≃ (ZMod (p ^ (sprungCExp p + n)))ˣ :=
  Equiv.ofBijective (tameWildMul p n) (tameWildMul_bijective p n)

lemma teichLift_neg_one (p n : ℕ) [Fact p.Prime] :
    teichLift p n (-1) = -1 := by
  have hp : p.Prime := Fact.out
  by_cases hp2 : p = 2
  · subst hp2
    apply Units.ext
    have h2 : teichLiftTwo n (-1) = -1 := by
      unfold teichLiftTwo
      change (if ((-1 : (ZMod 4)ˣ) : ZMod 4) = 1 then 1 else -1) = -1
      exact ite_eq_right (by decide)
    rw [teichLift_two_apply, h2]
    rfl
  · have hodd : Odd (p ^ n) := (hp.odd_of_ne_two hp2).pow
    have hc : sprungCExp p = 1 := ite_eq_right hp2
    have h1 : (if p = 2 then 4 else p) = p := ite_eq_right hp2
    apply Units.ext
    rw [teichLift_odd_val hp2 n (-1)]
    let u : (ZMod p)ˣ := zmodUnitsCongr h1 (-1)
    have hu_neg : (u : ZMod p) = -1 := by
      dsimp [u]
      rw [zmodUnitsCongr_neg_one h1, Units.val_neg, Units.val_one]
    change ((u : ZMod p).val : ZMod (p ^ (sprungCExp p + n))) ^ (p ^ n) =
      (-1 : ZMod (p ^ (sprungCExp p + n)))
    have hcong : p ^ (1 + n) = p ^ (sprungCExp p + n) := by rw [hc]
    revert hcong
    rw [hc]
    intro _
    have hpos : 1 ≤ p ^ (1 + n) := Nat.one_le_pow _ _ hp.pos
    have hmod : (((u : ZMod p).val : ℕ) : ZMod p) = ((p ^ (1 + n) - 1 : ℕ) : ZMod p) := by
      rw [ZMod.natCast_zmod_val, hu_neg, Nat.cast_sub hpos, Nat.cast_pow, ZMod.natCast_self,
        zero_pow (by omega), Nat.cast_one, zero_sub]
    rw [zmod_pow_prime_pow_congr n hmod, Nat.cast_sub hpos, ZMod.natCast_self,
      Nat.cast_one, zero_sub, hodd.neg_one_pow]

lemma teichLift_down (p n : ℕ) [Fact p.Prime] (δ : TameDelta p) :
    HeckeTrace.down p (sprungCExp p + n)
        (teichLift p (n + 1) δ : ZMod (p ^ (sprungCExp p + (n + 1)))) =
      (teichLift p n δ : ZMod (p ^ (sprungCExp p + n))) := by
  by_cases hp2 : p = 2
  · subst hp2
    have h4 : ∀ u : (ZMod 4)ˣ, u = 1 ∨ u = -1 := by decide
    rcases h4 δ with rfl | rfl
    · simp
    · rw [teichLift_neg_one, teichLift_neg_one, Units.val_neg, Units.val_neg,
        Units.val_one, Units.val_one, map_neg, map_one]
  · have hc : sprungCExp p = 1 := ite_eq_right hp2
    have h1 : (if p = 2 then 4 else p) = p := ite_eq_right hp2
    rw [teichLift_odd_val hp2 (n + 1) δ, teichLift_odd_val hp2 n δ]
    let u : (ZMod p)ˣ := zmodUnitsCongr h1 δ
    change HeckeTrace.down p (sprungCExp p + n)
        (((u : ZMod p).val : ZMod (p ^ (sprungCExp p + (n + 1)))) ^ (p ^ (n + 1))) =
      ((u : ZMod p).val : ZMod (p ^ (sprungCExp p + n))) ^ (p ^ n)
    rw [hc, map_pow, map_natCast, pow_succ', pow_mul, ← Nat.cast_pow]
    refine zmod_pow_prime_pow_congr n ?_
    rw [Nat.cast_pow, ZMod.natCast_zmod_val, ZMod.pow_card]

lemma exists_unique_complex_tame_val {p : ℕ} [Fact p.Prime] (ι : ℂ →+* ℂ_[p])
    (η : TameDelta p →* ℤ_[p]ˣ) (δ : TameDelta p) :
    ∃ z : ℂ, z ^ Fintype.card (TameDelta p) = 1 ∧
      ι z = SignedReciprocity.includeZ p (η δ : ℤ_[p]) := by
  let E : ℕ := Fintype.card (TameDelta p)
  have hE_pos : 0 < E := Fintype.card_pos
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (E : ℂ))
  have hprim_C : IsPrimitiveRoot ζ E := Complex.isPrimitiveRoot_exp E hE_pos.ne'
  have hprim_Cp : IsPrimitiveRoot (ι ζ) E := hprim_C.map_of_injective ι.injective
  have hpow : (SignedReciprocity.includeZ p (η δ : ℤ_[p])) ^ E = 1 := by
    have hδ : δ ^ E = 1 := pow_card_eq_one
    rw [← map_pow, ← Units.val_pow_eq_pow_val, ← map_pow η δ E, hδ, map_one,
      Units.val_one, map_one]
  obtain ⟨k, _, hk⟩ := hprim_Cp.eq_pow_of_pow_eq_one hpow
  refine ⟨ζ ^ k, ?_, ?_⟩
  · rw [← pow_mul, mul_comm, pow_mul, hprim_C.pow_eq_one, one_pow]
  · rwa [map_pow]

/-- Unique complex lift `η_ℂ : TameDelta p →* ℂˣ` of any `p`-adic tame character
`η : TameDelta p →* ℤ_[p]ˣ` along `ι : ℂ →+* ℂ_[p]`. -/
def tameComplexLift {p : ℕ} [Fact p.Prime] (ι : ℂ →+* ℂ_[p])
    (η : TameDelta p →* ℤ_[p]ˣ) : TameDelta p →* ℂˣ :=
  let fVal (δ : TameDelta p) : ℂ := (exists_unique_complex_tame_val ι η δ).choose
  have hf_iot : ∀ δ, ι (fVal δ) = SignedReciprocity.includeZ p (η δ : ℤ_[p]) :=
    fun δ ↦ (exists_unique_complex_tame_val ι η δ).choose_spec.2
  have hf_one : fVal 1 = 1 :=
    ι.injective (by rw [hf_iot 1, map_one, Units.val_one, map_one, map_one])
  have hf_mul : ∀ δ₁ δ₂, fVal (δ₁ * δ₂) = fVal δ₁ * fVal δ₂ := fun δ₁ δ₂ ↦
    ι.injective (by
      rw [hf_iot (δ₁ * δ₂), map_mul ι, hf_iot δ₁, hf_iot δ₂, map_mul η, Units.val_mul,
        map_mul (SignedReciprocity.includeZ p)])
  { toFun := fun δ ↦
      { val := fVal δ
        inv := fVal δ⁻¹
        val_inv := by rw [← hf_mul, mul_inv_cancel, hf_one]
        inv_val := by rw [← hf_mul, inv_mul_cancel, hf_one] }
    map_one' := Units.ext hf_one
    map_mul' := fun δ₁ δ₂ ↦ Units.ext (hf_mul δ₁ δ₂) }

@[simp]
lemma iota_tameComplexLift {p : ℕ} [Fact p.Prime] (ι : ℂ →+* ℂ_[p])
    (η : TameDelta p →* ℤ_[p]ˣ) (δ : TameDelta p) :
    ι ((tameComplexLift ι η δ : ℂˣ) : ℂ) = (((η δ : ℤ_[p]ˣ) : ℤ_[p]) : ℂ_[p]) :=
  (exists_unique_complex_tame_val ι η δ).choose_spec.2

lemma norm_tameComplexLift (p : ℕ) [Fact p.Prime] (η_ℂ : TameDelta p →* ℂˣ)
    (δ : TameDelta p) :
    ‖((η_ℂ δ : ℂˣ) : ℂ)‖ = 1 := by
  let E : ℕ := Fintype.card (TameDelta p)
  have hE : E ≠ 0 := Fintype.card_pos.ne'
  have hpow : (((η_ℂ δ : ℂˣ) : ℂ)) ^ E = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one, map_one, Units.val_one]
  apply (pow_left_inj₀ (norm_nonneg _) zero_le_one hE).mp
  rw [← norm_pow, hpow, norm_one, one_pow]

namespace GaussTwists

variable {m p n : ℕ} [NeZero m] [Fact p.Prime]

def tau (χ : DirichletCharacter ℂ m) : ℂ := gaussSum χ stdAddChar

lemma transform {χ : DirichletCharacter ℂ m} (h : χ.IsPrimitive) (y : ZMod m) :
    dft χ y = χ⁻¹ y * tau χ := by
  rw [tau, ← gaussSum_mulShift_of_isPrimitive stdAddChar h y]
  apply Finset.sum_congr rfl
  intro x _
  rw [AddChar.mulShift_apply, mul_comm y x]

lemma product {χ : DirichletCharacter ℂ m} (h : χ.IsPrimitive) :
    tau χ * tau χ⁻¹ = χ (-1) * (m : ℂ) := by
  rw [← recover χ (-1)]
  unfold tau
  rw [gaussSum, gaussSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [transform h, neg_one_mul, neg_neg, tau, gaussSum]
  ring

lemma tau_ne {χ : DirichletCharacter ℂ m} (h : χ.IsPrimitive) :
    tau χ ≠ 0 ∧ tau χ⁻¹ ≠ 0 := by
  have hn : χ (-1) ≠ 0 := (IsUnit.map χ isUnit_one.neg).ne_zero
  exact mul_ne_zero_iff.mp
    (by rw [product h]; exact mul_ne_zero hn (by exact_mod_cast NeZero.ne m))

def twist (a : ℕ → ℂ) (ψ : DirichletCharacter ℂ m) (s : ℂ) : ℂ :=
  (∑ u, ψ⁻¹ u * additive a u s) / tau ψ⁻¹

lemma analytic {a : ℕ → ℂ} {C κ : ℝ} {w s : ℂ} {B : ZMod m}
    (ha : Coeff a C) (hk : 0 < κ) (h : VerticalEquation a κ w B)
    (ψ : DirichletCharacter ℂ m) (hs : 0 < s.re) : DifferentiableAt ℂ (twist a ψ) s := by
  apply DifferentiableAt.div_const
  apply DifferentiableAt.fun_sum
  intro u _
  by_cases hu : IsUnit u
  · exact (holomorphic ha hk h hu hs).const_mul _
  · simp only [MulChar.map_nonunit ψ⁻¹ hu, zero_mul]
    exact differentiableAt_const _

lemma series {a : ℕ → ℂ} {C : ℝ} {s : ℂ} (ha : Coeff a C)
    {χ : DirichletCharacter ℂ m} (h : χ.IsPrimitive) (hs : 2 < s.re) :
    HasSum (fun i : ℕ ↦ χ⁻¹ (↑i + 1) * weight a i / ((i : ℂ) + 1) ^ s) (twist a χ⁻¹ s) := by
  rw [twist, inv_inv]
  have ht := hasSum_sum (s := Finset.univ)
    (f := fun u i ↦ χ u * (amplitude a u i / ((i : ℂ) + 1) ^ s))
    (a := fun u ↦ χ u * additive a u s)
    (fun u _ ↦ (dirichlet ha u hs).mul_left (χ u))
  apply (ht.div_const (tau χ)).congr_fun
  intro i
  have he : ∑ u, χ u * (amplitude a u i / ((i : ℂ) + 1) ^ s) =
      dft χ (↑i + 1) * (weight a i / ((i : ℂ) + 1) ^ s) := by
    rw [dft, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro u _
    rw [amplitude, mul_comm u (↑i + 1)]
    ring
  rw [he, transform h]
  have htau := (tau_ne h).1
  rw [mul_right_comm, mul_div_cancel_right₀ _ htau, mul_div_assoc]

def Continues (b : ℕ → ℂ) (L : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ L {s : ℂ | 0 < s.re} ∧
    ∀ s : ℂ, 2 < s.re → LSeriesHasSum b s (L s)

lemma Continues.unique {b : ℕ → ℂ} {L L' : ℂ → ℂ} (h : Continues b L) (h' : Continues b L') :
    Set.EqOn L L' {s : ℂ | 0 < s.re} := by
  have ho : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hc : IsPreconnected {s : ℂ | 0 < s.re} := (convex_halfSpace_re_gt 0).isPreconnected
  apply (h.1.analyticOnNhd ho).eqOn_of_preconnected_of_eventuallyEq (h'.1.analyticOnNhd ho)
    hc (show (3 : ℂ) ∈ {s : ℂ | 0 < s.re} by norm_num)
  have ht : IsOpen {s : ℂ | 2 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  filter_upwards [ht.mem_nhds (show (3 : ℂ) ∈ {s : ℂ | 2 < s.re} by norm_num)] with z hz
  exact HasSum.unique (h.2 z hz) (h'.2 z hz)

lemma dirichletChar_star_eq_inv (χ : DirichletCharacter ℂ m) (x : ZMod m) :
    star (χ x) = χ⁻¹ x := by
  by_cases hx : IsUnit x
  · let E : ℕ := Fintype.card (ZMod m)ˣ
    have hE : E ≠ 0 := Fintype.card_pos.ne'
    have hpow : (χ x) ^ E = 1 := by
      obtain ⟨u, rfl⟩ := hx
      have huE : u ^ E = 1 := pow_card_eq_one
      rw [← map_pow, ← Units.val_pow_eq_pow_val, huE, Units.val_one, map_one]
    have hnorm : ‖χ x‖ = 1 := by
      apply (pow_left_inj₀ (norm_nonneg _) zero_le_one hE).mp
      rw [← norm_pow, hpow, norm_one, one_pow]
    have hne : χ x ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hnorm; norm_num at hnorm
    apply mul_right_cancel₀ hne
    have hconj : star (χ x) * χ x = 1 := by
      change (starRingEnd ℂ) (χ x) * χ x = 1
      rw [Complex.conj_mul', hnorm, Complex.ofReal_one, one_pow]
    have hinv : χ⁻¹ x * χ x = 1 := by
      change (χ⁻¹ * χ) x = 1
      rw [inv_mul_cancel, MulChar.one_apply hx]
    exact hconj.trans hinv.symm
  · rw [MulChar.map_nonunit χ hx, MulChar.map_nonunit χ⁻¹ hx, star_zero]

theorem continuation {a : ℕ → ℂ} {C κ : ℝ} {w : ℂ} {B : ZMod m}
    (ha : Coeff a C) (hk : 0 < κ) (h : VerticalEquation a κ w B)
    {χ : DirichletCharacter ℂ m} (hχ : χ.IsPrimitive) {b : ℕ → ℂ}
    (hb : ∀ n, weight a n = b (n + 1)) :
    Continues (fun j ↦ star (χ j) * b j) (twist a χ⁻¹) := by
  refine ⟨fun s hs ↦ (analytic ha hk h _ hs).differentiableWithinAt, ?_⟩
  intro s hs
  suffices hh : HasSum (fun n ↦ LSeries.term (fun j ↦ star (χ j) * b j) s (n + 1))
      (twist a χ⁻¹ s) by
    rw [hasSum_nat_add_iff] at hh
    simpa [LSeriesHasSum] using hh
  apply (series ha hχ hs).congr_fun
  intro i
  rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero i), hb, dirichletChar_star_eq_inv]
  push_cast
  rfl

/-- General-prime specification of a Dirichlet character modulo `p^{c(p) + n}` by its tame
component `η_ℂ : TameDelta p →* ℂˣ` and wild additive frequency `v : ZMod (p^n)`. -/
def MatchesTame (p n : ℕ) [Fact p.Prime] (η_ℂ : TameDelta p →* ℂˣ) (v : ZMod (p ^ n))
    (χ : DirichletCharacter ℂ (p ^ (sprungCExp p + n))) : Prop :=
  (∀ δ : TameDelta p, χ (teichLift p n δ) = ((η_ℂ δ : ℂˣ) : ℂ)) ∧
    χ ((1 + p ^ sprungCExp p : ℕ) : ZMod (p ^ (sprungCExp p + n))) = stdAddChar v

lemma MatchesTame.at_tameWild {p n : ℕ} [Fact p.Prime] {η_ℂ : TameDelta p →* ℂˣ}
    {v : ZMod (p ^ n)} {χ : DirichletCharacter ℂ (p ^ (sprungCExp p + n))}
    (h : MatchesTame p n η_ℂ v χ) (δ : TameDelta p) (x : ZMod (p ^ n)) :
    χ ((tameWildEquiv p n (δ, x) : (ZMod (p ^ (sprungCExp p + n)))ˣ) :
        ZMod (p ^ (sprungCExp p + n))) =
      ((η_ℂ δ : ℂˣ) : ℂ) * stdAddChar (x * v) := by
  change χ ((teichLift p n δ : ZMod _) *
      coord (1 + p ^ sprungCExp p) (sprungCExp p) x) = _
  rw [map_mul, h.1 δ, coord, map_pow, h.2, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul,
    ZMod.natCast_zmod_val]

lemma MatchesTame.neg_one {p n : ℕ} [Fact p.Prime] {η_ℂ : TameDelta p →* ℂˣ}
    {v : ZMod (p ^ n)} {χ : DirichletCharacter ℂ (p ^ (sprungCExp p + n))}
    (h : MatchesTame p n η_ℂ v χ) :
    χ (-1) = ((η_ℂ (-1) : ℂˣ) : ℂ) := by
  have hneg : (-1 : ZMod (p ^ (sprungCExp p + n))) = (teichLift p n (-1) : ZMod _) := by
    rw [teichLift_neg_one, Units.val_neg, Units.val_one]
  rw [hneg, h.1 (-1)]

lemma exists_match_tame (p n : ℕ) [Fact p.Prime] (η_ℂ : TameDelta p →* ℂˣ)
    (v : ZMod (p ^ n)) :
    ∃ χ : DirichletCharacter ℂ (p ^ (sprungCExp p + n)), MatchesTame p n η_ℂ v χ := by
  classical
  let H := general_canonical p
  let eqv := tameWildEquiv p n
  let gHom : (ZMod (p ^ (sprungCExp p + n)))ˣ → ℂ := fun u ↦
    ((η_ℂ (eqv.symm u).1 : ℂˣ) : ℂ) * stdAddChar ((eqv.symm u).2 * v)
  have hg_pair : ∀ (δ : TameDelta p) (x : ZMod (p ^ n)),
      gHom (eqv (δ, x)) = ((η_ℂ δ : ℂˣ) : ℂ) * stdAddChar (x * v) := by
    intro δ x
    dsimp [gHom]
    rw [Equiv.symm_apply_apply]
  have heqv_mul : ∀ (δ₁ δ₂ : TameDelta p) (x₁ x₂ : ZMod (p ^ n)),
      eqv (δ₁, x₁) * eqv (δ₂, x₂) = eqv (δ₁ * δ₂, x₁ + x₂) := by
    intro δ₁ δ₂ x₁ x₂
    apply Units.ext
    change (((teichLift p n δ₁ : (ZMod _)ˣ) : ZMod (p ^ (sprungCExp p + n))) *
        coord (1 + p ^ sprungCExp p) (sprungCExp p) x₁) *
      (((teichLift p n δ₂ : (ZMod _)ˣ) : ZMod (p ^ (sprungCExp p + n))) *
        coord (1 + p ^ sprungCExp p) (sprungCExp p) x₂) =
      ((teichLift p n (δ₁ * δ₂) : (ZMod _)ˣ) : ZMod (p ^ (sprungCExp p + n))) *
        coord (1 + p ^ sprungCExp p) (sprungCExp p) (x₁ + x₂)
    rw [map_mul, Units.val_mul, H.mul x₁ x₂]
    ring
  have hg_one : gHom 1 = 1 := by
    have h1 : eqv (1, 0) = 1 := by
      apply Units.ext
      change ((teichLift p n 1 : (ZMod _)ˣ) : ZMod (p ^ (sprungCExp p + n))) *
        coord (1 + p ^ sprungCExp p) (sprungCExp p) 0 = 1
      simp [coord]
    rw [← h1, hg_pair, map_one, Units.val_one, zero_mul, AddChar.map_zero_eq_one, mul_one]
  have hg_mul : ∀ u₁ u₂ : (ZMod (p ^ (sprungCExp p + n)))ˣ,
      gHom (u₁ * u₂) = gHom u₁ * gHom u₂ := by
    intro u₁ u₂
    obtain ⟨⟨δ₁, x₁⟩, rfl⟩ := eqv.surjective u₁
    obtain ⟨⟨δ₂, x₂⟩, rfl⟩ := eqv.surjective u₂
    rw [heqv_mul, hg_pair, hg_pair, hg_pair, map_mul η_ℂ, Units.val_mul, add_mul,
      AddChar.map_add_eq_mul]
    ring
  let f : ZMod (p ^ (sprungCExp p + n)) → ℂ := fun x ↦
    if hx : IsUnit x then gHom hx.unit else 0
  have hf_unit : ∀ u : (ZMod (p ^ (sprungCExp p + n)))ˣ, f (u : ZMod _) = gHom u := by
    intro u
    dsimp [f]
    rw [dite_eq_left u.isUnit]
    congr 1
    exact Units.ext rfl
  have hf_nonunit : ∀ x : ZMod (p ^ (sprungCExp p + n)), ¬ IsUnit x → f x = 0 := by
    intro x hx; dsimp [f]; exact dite_eq_right hx
  have hf_one : f 1 = 1 := by
    simpa only [Units.val_one, hg_one] using hf_unit 1
  have hf_mul : ∀ x y : ZMod (p ^ (sprungCExp p + n)), f (x * y) = f x * f y := by
    intro x y
    by_cases hx : IsUnit x
    · by_cases hy : IsUnit y
      · obtain ⟨ux, rfl⟩ := hx
        obtain ⟨uy, rfl⟩ := hy
        rw [← Units.val_mul, hf_unit, hf_unit, hf_unit, hg_mul]
      · rw [hf_nonunit y hy, mul_zero,
          hf_nonunit _ (fun hxy ↦ hy (isUnit_of_mul_isUnit_right hxy))]
    · rw [hf_nonunit x hx, zero_mul,
        hf_nonunit _ (fun hxy ↦ hx (isUnit_of_mul_isUnit_left hxy))]
  let χ : DirichletCharacter ℂ (p ^ (sprungCExp p + n)) := ⟨⟨⟨f, hf_one⟩, hf_mul⟩, hf_nonunit⟩
  refine ⟨χ, ?_, ?_⟩
  · intro δ
    have heqv_δ : teichLift p n δ = eqv (δ, 0) := by
      apply Units.ext
      change ((teichLift p n δ : (ZMod _)ˣ) : ZMod (p ^ (sprungCExp p + n))) =
        ((teichLift p n δ : (ZMod _)ˣ) : ZMod (p ^ (sprungCExp p + n))) *
          coord (1 + p ^ sprungCExp p) (sprungCExp p) 0
      simp [coord]
    change f ((teichLift p n δ : (ZMod _)ˣ) : ZMod _) = _
    rw [heqv_δ, hf_unit, hg_pair, zero_mul, AddChar.map_zero_eq_one, mul_one]
  · have hg1 : ((eqv (1, 1) : (ZMod _)ˣ) : ZMod (p ^ (sprungCExp p + n))) =
        ((1 + p ^ sprungCExp p : ℕ) : ZMod (p ^ (sprungCExp p + n))) := by
      change ((teichLift p n 1 : (ZMod _)ˣ) : ZMod (p ^ (sprungCExp p + n))) *
        coord (1 + p ^ sprungCExp p) (sprungCExp p) (1 : ZMod (p ^ n)) = _
      have h1cast : (1 : ZMod (p ^ n)) = ((1 : ℕ) : ZMod (p ^ n)) := Nat.cast_one.symm
      rw [map_one, Units.val_one, one_mul, h1cast, H.pow n 1, pow_one]
    change f ((1 + p ^ sprungCExp p : ℕ) : ZMod _) = stdAddChar v
    rw [← hg1, hf_unit, hg_pair, map_one, Units.val_one, one_mul, one_mul]

lemma MatchesTame.primitive {p n : ℕ} [Fact p.Prime] {η_ℂ : TameDelta p →* ℂˣ}
    {v : ZMod (p ^ (n + 1))}
    {χ : DirichletCharacter ℂ (p ^ (sprungCExp p + (n + 1)))}
    (h : MatchesTame p (n + 1) η_ℂ v χ) (hv : IsUnit v) :
    χ.IsPrimitive := by
  have hp : p.Prime := Fact.out
  let c := sprungCExp p
  let g := 1 + p ^ c
  let H := general_canonical p
  obtain ⟨k, _, he⟩ := (Nat.dvd_prime_pow hp).mp χ.conductor_dvd_level
  by_cases ht : k = c + (n + 1)
  · exact he.trans (congrArg (fun i ↦ p ^ i) ht)
  have hd : p ^ (c + n) ∣ p ^ (c + (n + 1)) := pow_dvd_pow _ (by omega)
  have hw : χ.FactorsThrough (p ^ (c + n)) :=
    χ.factorsThrough_conductor.mono χ (by rw [he]; exact pow_dvd_pow _ (by omega)) hd
  have hker := (DirichletCharacter.factorsThrough_iff_ker_unitsMap hd).mp hw
  have hunit := (H (n + 1)).isUnit (pow_ne_zero _ hp.ne_zero)
  let u := (hunit.pow (p ^ n)).unit
  have hu : u ∈ (ZMod.unitsMap hd).ker := by
    rw [MonoidHom.mem_ker]
    apply Units.ext
    change ZMod.castHom hd (ZMod (p ^ (c + n))) ((g : ZMod (p ^ (c + (n + 1)))) ^ (p ^ n)) = 1
    rw [map_pow, map_natCast, (H n).pow_eq_one]
  have h1 : χ ((g : ZMod (p ^ (c + (n + 1)))) ^ (p ^ n)) = 1 :=
    congrArg Units.val (MonoidHom.mem_ker.mp (hker hu))
  rw [map_pow, h.2] at h1
  exact ((root_char v hv).pow_ne_one_of_pos_of_lt (pow_ne_zero _ hp.ne_zero)
    (pow_lt_pow_right₀ hp.one_lt (Nat.lt_succ_self n)) h1).elim

lemma all_primitive_tame {p n : ℕ} [Fact p.Prime] {η_ℂ : TameDelta p →* ℂˣ}
    {χ : DirichletCharacter ℂ (p ^ (sprungCExp p + (n + 1)))} (hχ : χ.IsPrimitive)
    (htame : ∀ δ : TameDelta p, χ (teichLift p (n + 1) δ) = ((η_ℂ δ : ℂˣ) : ℂ)) :
    ∃ v : ZMod (p ^ (n + 1)), IsUnit v ∧ MatchesTame p (n + 1) η_ℂ v χ := by
  have hp : p.Prime := Fact.out
  let c := sprungCExp p
  let g := 1 + p ^ c
  let H := general_canonical p
  have hr : χ (g : ZMod (p ^ (c + (n + 1)))) ^ (p ^ (n + 1)) = 1 := by
    rw [← map_pow, (H (n + 1)).pow_eq_one, map_one]
  obtain ⟨i, _, hi⟩ := (root_char (1 : ZMod (p ^ (n + 1))) isUnit_one).eq_pow_of_pow_eq_one hr
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one] at hi
  let v : ZMod (p ^ (n + 1)) := i
  have hm : MatchesTame p (n + 1) η_ℂ v χ := ⟨htame, hi.symm⟩
  refine ⟨v, ?_, hm⟩
  by_contra hv
  have hd : p ^ (c + n) ∣ p ^ (c + (n + 1)) := pow_dvd_pow _ (by omega)
  have hw : χ.FactorsThrough (p ^ (c + n)) := by
    rw [DirichletCharacter.factorsThrough_iff_ker_unitsMap hd]
    intro u hu
    obtain ⟨⟨δ, x⟩, rfl⟩ := (tameWildEquiv p (n + 1)).surjective u
    have hproj_u : tameProj p (n + 1) (tameWildEquiv p (n + 1) (δ, x)) = 1 := by
      have hfactor : tameProj p (n + 1) = (tameProj p n).comp (ZMod.unitsMap hd) := by
        ext w
        rw [MonoidHom.comp_apply, tameProj, tameProj, MonoidHom.comp_apply,
          MonoidHom.comp_apply, zmodUnitsCongr_val, zmodUnitsCongr_val]
        congr 1
        rw [zmod_unitsMap_val, zmod_unitsMap_val, zmod_unitsMap_val,
          ← RingHom.comp_apply, ZMod.castHom_comp]
      rw [hfactor, MonoidHom.comp_apply, MonoidHom.mem_ker.mp hu, map_one]
    have hδ1 : δ = 1 := by
      change tameProj p (n + 1) (teichLift p (n + 1) δ * (H.unit x).unit) = 1 at hproj_u
      rw [map_mul, tameProj_teichLift, tameProj_coord, mul_one] at hproj_u
      exact hproj_u
    subst hδ1
    have hk : reduce p c (Nat.le_succ n) (coord g c x) = 1 := by
      have hval := congrArg Units.val (MonoidHom.mem_ker.mp hu)
      change ZMod.castHom hd (ZMod (p ^ (c + n)))
        (((teichLift p (n + 1) 1 : (ZMod _)ˣ) : ZMod _) * coord g c x) = 1 at hval
      rw [map_one, Units.val_one, one_mul] at hval
      exact hval
    have h0 : coord g c (0 : ZMod (p ^ n)) = 1 := by simp [coord]
    rw [H.lower, ← h0] at hk
    have hl := H.inj n hk
    have hc_val : (x.val : ZMod (p ^ n)) = (0 : ZMod (p ^ (n + 1))).val := by simpa using hl
    rw [MonoidHom.mem_ker]
    apply Units.ext
    change χ ((tameWildEquiv p (n + 1) (1, x) : (ZMod _)ˣ) : ZMod _) = 1
    rw [hm.at_tameWild, map_one, Units.val_one, one_mul, lower_eq hc_val hv, zero_mul,
      AddChar.map_zero_eq_one]
  have hcon := χ.conductor_dvd_of_mem_conductorSet hw
  rw [hχ] at hcon
  exact (pow_lt_pow_right₀ hp.one_lt (show c + n < c + (n + 1) by omega)).not_ge
    (Nat.le_of_dvd (pow_pos hp.pos _) hcon)

end GaussTwists

/-- General-prime tame-projected modular symbol table
`F_η(n, x) = ∑_{δ ∈ Δ_p} η_ℂ(δ) · raw_{p^{c(p)+n}}(teichLift δ · (1 + p^{c(p)})^x)`. -/
def generalTameTable (p : ℕ) [Fact p.Prime] (a : ℕ → ℂ) (κ : ℝ) (w : ℂ)
    (η_ℂ : TameDelta p →* ℂˣ) (N : ℕ) : PeriodLift.Table p ℂ :=
  fun n x ↦ ∑ δ : TameDelta p,
    ((η_ℂ δ : ℂˣ) : ℂ) *
      raw a κ w (fricke N (p ^ (sprungCExp p + n)))
        ((teichLift p n δ : ZMod (p ^ (sprungCExp p + n))) *
          coord (1 + p ^ sprungCExp p) (sprungCExp p) x)

lemma sum_tameWild_units (p n : ℕ) [Fact p.Prime]
    (f : ZMod (p ^ (sprungCExp p + n)) → ℂ)
    (hf : ∀ z, ¬ IsUnit z → f z = 0) :
    (∑ z : ZMod (p ^ (sprungCExp p + n)), f z) =
      ∑ x : ZMod (p ^ n), ∑ δ : TameDelta p,
        f ((teichLift p n δ : ZMod (p ^ (sprungCExp p + n))) *
          coord (1 + p ^ sprungCExp p) (sprungCExp p) x) := by
  classical
  have hunits :
      (∑ z : ZMod (p ^ (sprungCExp p + n)), f z) =
        ∑ u : (ZMod (p ^ (sprungCExp p + n)))ˣ, f (u : ZMod _) := by
    let gU : (ZMod (p ^ (sprungCExp p + n)))ˣ → ZMod (p ^ (sprungCExp p + n)) :=
      fun u ↦ (u : ZMod _)
    rw [← Finset.sum_subset (Finset.subset_univ ((Finset.univ : Finset (ZMod _)ˣ).image gU))]
    · exact Finset.sum_image (f := f) (g := gU) (fun _ _ _ _ h ↦ Units.ext h)
    · intro z _ hz
      refine hf z fun hu ↦ hz ?_
      exact Finset.mem_image.mpr ⟨hu.unit, Finset.mem_univ _, IsUnit.unit_spec hu⟩
  rw [hunits, ← Equiv.sum_comp (tameWildEquiv p n), Fintype.sum_prod_type, Finset.sum_comm]
  rfl

lemma central_value_tame {p n : ℕ} [Fact p.Prime] {a : ℕ → ℂ} {C κ : ℝ} {w : ℂ}
    {η_ℂ : TameDelta p →* ℂˣ} {N : ℕ}
    (ha : Coeff a C) (hk : 0 < κ)
    (h : VerticalEquation a κ w (fricke N (p ^ (sprungCExp p + n))))
    {v : ZMod (p ^ n)} {χ : DirichletCharacter ℂ (p ^ (sprungCExp p + n))}
    (hχ : GaussTwists.MatchesTame p n η_ℂ v χ) (hprim : χ.IsPrimitive) :
    dft (generalTameTable p a κ w η_ℂ N n) v =
      GaussTwists.tau χ * GaussTwists.twist a χ⁻¹ 1 := by
  have hp : p.Prime := Fact.out
  let _ : NeZero (p ^ (sprungCExp p + n)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [GaussTwists.twist, inv_inv, mul_div_cancel₀ _ (GaussTwists.tau_ne hprim).1]
  rw [sum_tameWild_units p n (fun z ↦ χ z * additive a z 1)
    (fun z hz ↦ by rw [MulChar.map_nonunit _ hz, zero_mul])]
  unfold dft generalTameTable
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun δ _ ↦ ?_
  have hunit : IsUnit ((teichLift p n δ : ZMod (p ^ (sprungCExp p + n))) *
      coord (1 + p ^ sprungCExp p) (sprungCExp p) x) :=
    (teichLift p n δ).isUnit.mul ((general_canonical p).unit x)
  rw [central ha hk h hunit]
  have hχ_val := hχ.at_tameWild δ x
  change χ ((teichLift p n δ : ZMod _) * coord _ _ x) = _ at hχ_val
  rw [hχ_val]
  ring

lemma normalized_tame {p n : ℕ} [Fact p.Prime] {a : ℕ → ℂ} {C κ : ℝ} {w : ℂ}
    {η_ℂ : TameDelta p →* ℂˣ} {N : ℕ}
    (ha : Coeff a C) (hk : 0 < κ)
    (h : VerticalEquation a κ w (fricke N (p ^ (sprungCExp p + n))))
    {v : ZMod (p ^ n)} {χ : DirichletCharacter ℂ (p ^ (sprungCExp p + n))}
    (hχ : GaussTwists.MatchesTame p n η_ℂ v χ) (hprim : χ.IsPrimitive) (Ω : ℂ) :
    dft (generalTameTable p a κ w η_ℂ N n) v / (((η_ℂ (-1) : ℂˣ) : ℂ) * Ω) =
      ((↑(p ^ (sprungCExp p + n) : ℕ) : ℂ) / GaussTwists.tau χ⁻¹) *
        (GaussTwists.twist a χ⁻¹ 1 / Ω) := by
  have hp : p.Prime := Fact.out
  let _ : NeZero (p ^ (sprungCExp p + n)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have he_ne : ((η_ℂ (-1) : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
  have htau_inv := (GaussTwists.tau_ne hprim).2
  have hprod := GaussTwists.product hprim
  rw [hχ.neg_one] at hprod
  rw [central_value_tame ha hk h hχ hprim, (eq_div_iff htau_inv).mpr hprod]
  by_cases hΩ : Ω = 0
  · simp [hΩ]
  · field_simp [he_ne, hΩ]

lemma generalTameTable_finite_span {p N : ℕ} [Fact p.Prime] [NeZero N] {f : S2 N}
    {w : ℂ} {C : ℝ} (hf : Fricke f w) (ha : Coeff (coeffs f) C) (hN : ¬ p ∣ N)
    (η_ℂ : TameDelta p →* ℂˣ) :
    ∃ S : Set ℂ, S.Finite ∧
      ∀ n (x : ZMod (p ^ n)),
        generalTameTable p (coeffs f) (kappa N) w η_ℂ N n x ∈ Submodule.span ℤ S := by
  have hp : p.Prime := Fact.out
  obtain ⟨S₀, hS₀_fin, hb₀, hP₀⟩ := SymbolPeriods.period_span f ha (SymbolPeriods.offset f w)
  let S : Set ℂ :=
    ⋃ δ : TameDelta p, (fun s : ℂ ↦ ((η_ℂ δ : ℂˣ) : ℂ) * s) '' S₀
  have hS_fin : S.Finite := Set.finite_iUnion fun δ ↦ hS₀_fin.image _
  refine ⟨S, hS_fin, fun n x ↦ ?_⟩
  let _ : NeZero (p ^ (sprungCExp p + n)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  unfold generalTameTable
  refine Submodule.sum_mem _ fun δ _ ↦ ?_
  have hunit : IsUnit ((teichLift p n δ : ZMod (p ^ (sprungCExp p + n))) *
      coord (1 + p ^ sprungCExp p) (sprungCExp p) x) :=
    (teichLift p n δ).isUnit.mul ((general_canonical p).unit x)
  obtain ⟨γ, hγ⟩ := SymbolPeriods.representative hf ha (fr_unit hN _) hunit
  have hmem₀ : raw (coeffs f) (kappa N) w (fricke N (p ^ (sprungCExp p + n)))
      ((teichLift p n δ : ZMod (p ^ (sprungCExp p + n))) *
        coord (1 + p ^ sprungCExp p) (sprungCExp p) x) ∈ Submodule.span ℤ S₀ := by
    rw [hγ]
    exact Submodule.add_mem _ (hP₀ γ) hb₀
  let φ : ℂ →ₗ[ℤ] ℂ := LinearMap.mulLeft ℤ ((η_ℂ δ : ℂˣ) : ℂ)
  have hmap : φ (raw (coeffs f) (kappa N) w (fricke N (p ^ (sprungCExp p + n)))
      ((teichLift p n δ : ZMod (p ^ (sprungCExp p + n))) *
        coord (1 + p ^ sprungCExp p) (sprungCExp p) x)) ∈
      Submodule.map φ (Submodule.span ℤ S₀) :=
    Submodule.mem_map_of_mem hmem₀
  rw [LinearMap.map_span] at hmap
  exact Submodule.span_mono (Set.subset_iUnion_of_subset δ Subset.rfl) hmap

lemma generalTameTable_distribution {p N : ℕ} [Fact p.Prime] [NeZero N] {f : S2 N}
    {w : ℂ} {C : ℝ} {A : ℤ}
    (ha : Coeff (coeffs f) C) (hN : ¬ p ∣ N) (hh : HeckeTrace.Hecke p A (coeffs f))
    (η_ℂ : TameDelta p →* ℂˣ) :
    HeckeTrace.Distribution p (A : ℂ)
      (generalTameTable p (coeffs f) (kappa N) w η_ℂ N) := by
  intro n x
  let c := sprungCExp p
  let g := 1 + p ^ c
  let H := general_canonical p
  unfold generalTameTable
  rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun δ _ ↦ ?_
  rw [← Finset.mul_sum, mul_left_comm (A : ℂ) ((η_ℂ δ : ℂˣ) : ℂ), ← mul_sub]
  congr 1
  let f_lift : ZMod p → ZMod (p ^ (c + (n + 2))) := fun y ↦
    (teichLift p (n + 2) δ : ZMod _) * coord g c (HeckeTrace.up x y)
  have hf_inj : Function.Injective f_lift := by
    intro y₁ y₂ h
    have hmul : coord g c (HeckeTrace.up x y₁) = coord g c (HeckeTrace.up x y₂) :=
      (teichLift p (n + 2) δ).isUnit.mul_left_cancel h
    exact HeckeTrace.up_right x ((H.inj (n + 2)) hmul)
  have hf_down : ∀ y : ZMod p,
      HeckeTrace.down p (c + (n + 1)) (f_lift y) =
        (teichLift p (n + 1) δ : ZMod _) * coord g c x := by
    intro y
    dsimp [f_lift]
    rw [map_mul, teichLift_down p (n + 1) δ, HeckeTrace.chart_down H, HeckeTrace.down_up]
  have hspread := HeckeTrace.spread
    ((teichLift p (n + 1) δ : ZMod (p ^ (c + (n + 1)))) * coord g c x)
    f_lift hf_inj hf_down
    (fun u ↦ raw (coeffs f) (kappa N) w (fricke N (p ^ (c + (n + 2)))) u)
  have hunit1 : IsUnit ((teichLift p (n + 1) δ : ZMod (p ^ (c + (n + 1)))) * coord g c x) :=
    (teichLift p (n + 1) δ).isUnit.mul (H.unit x)
  have hdown0 :
      HeckeTrace.down p (c + n)
        ((teichLift p (n + 1) δ : ZMod (p ^ (c + (n + 1)))) * coord g c x) =
      (teichLift p n δ : ZMod (p ^ (c + n))) * coord g c (HeckeTrace.down p n x) := by
    rw [map_mul, teichLift_down p n δ, HeckeTrace.chart_down H]
  change (∑ y : ZMod p, raw (coeffs f) (kappa N) w (fricke N (p ^ (c + (n + 2)))) (f_lift y)) = _
  rw [hspread]
  have htr := HeckeTrace.raw_trace (w := w) ha (kappa_pos N) hh hN
    ((teichLift p (n + 1) δ : ZMod (p ^ (c + (n + 1)))) * coord g c x) hunit1
  have h1 : (c + n) + 1 + 1 = c + (n + 2) := by omega
  have h2 : (c + n) + 1 = c + (n + 1) := by omega
  dsimp only [c, g] at htr h1 h2 hdown0 ⊢
  rw [← hdown0]
  convert htr using 2

end GeneralPrimeGaussTwistsAndTable


/-! ## Section 4: General-Prime Co-Final Primitive Nonvanishing, Unified Central Interpolation,
    and `X = 0` Constant-Term Evaluation -/

section GeneralPrimeNonvanishingAndCentralInterpolation

open Finset AddChar ZMod SplitSymbol FrickeInterpolation FrickeForms
open MellinBridge GaussTwists

/-- Classical modularity of `W : WeierstrassCurve ℚ` at a level `N` coprime to `p`
(Wiles 1995; Breuil–Conrad–Diamond–Taylor 2001): existence of a weight-`2` Fricke eigenform
`f : CuspForm (CongruenceSubgroup.Gamma0 N) 2` (`¬ p ∣ N`) whose `q`-expansion agrees with
Mathlib's `W.LFunction`. -/
def HasModularFormAwayFrom (W : WeierstrassCurve ℚ) (p : ℕ) : Prop :=
  ∃ (N : ℕ) (_ : NeZero N), ¬ p ∣ N ∧
    ∃ (w : ℂ) (f : FrickeForms.S2 N),
      FrickeInterpolation.Sign w ∧
      FrickeForms.Fricke f w ∧
      ∀ j : ℕ, j ≠ 0 →
        PowerSeries.coeff j (UpperHalfPlane.qExpansion 1 f) = (W.LFunction j : ℂ)

/-- Holomorphic continuation of the twisted Hasse–Weil `L`-series
`∑_{j ≥ 1} χ̄(j) a_j(W) j^{-s}` of `W : WeierstrassCurve ℚ` to `{s : ℂ | 0 < s.re}`. -/
def ContinuesTwistedCurveL (W : WeierstrassCurve ℚ) {m : ℕ}
    (χ : DirichletCharacter ℂ m) (L_an : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ L_an {s : ℂ | 0 < s.re} ∧
    ∀ s : ℂ, 2 < s.re →
      LSeriesHasSum (fun j : ℕ ↦ star (χ j) * (W.LFunction j : ℂ)) s (L_an s)

/-- Compatibility of a Dirichlet character `χ : DirichletCharacter ℂ (p ^ (sprungCExp p + n))`
with a tame `p`-adic character `η : TameDelta p →* ℤ_[p]ˣ` via `teichLift p n` and
`ι : ℂ →+* ℂ_[p]`. -/
def HasTameComponent (p n : ℕ) [Fact p.Prime] (ι : ℂ →+* ℂ_[p])
    (η : TameDelta p →* ℤ_[p]ˣ)
    (χ : DirichletCharacter ℂ (p ^ (sprungCExp p + n))) : Prop :=
  ∀ δ : TameDelta p,
    ι (χ (teichLift p n δ)) = (((η δ : ℤ_[p]ˣ) : ℤ_[p]) : ℂ_[p])

lemma hasTameComponent_iff_eq_tameComplexLift {p n : ℕ} [Fact p.Prime]
    (ι : ℂ →+* ℂ_[p]) (η : TameDelta p →* ℤ_[p]ˣ)
    (χ : DirichletCharacter ℂ (p ^ (sprungCExp p + n))) :
    HasTameComponent p n ι η χ ↔
      ∀ δ : TameDelta p, χ (teichLift p n δ) = ((tameComplexLift ι η δ : ℂˣ) : ℂ) := by
  refine ⟨fun h δ ↦ ι.injective (by rw [h δ, iota_tameComplexLift]),
    fun h δ ↦ by rw [h δ, iota_tameComplexLift]⟩

/-- General-prime stationary-phase level data (extending `SplitSymbol.Level` from `p ∈ {2, 3}` to
every prime `p`). -/
structure GeneralLevel (p t m : ℕ) [Fact p.Prime] [NeZero m] where
  q : ℕ
  r_exp : ℕ
  qpos : 0 < q
  tpos : 0 < t
  fm : m = p ^ 5 * q * t
  m_pow : m = p ^ r_exp
  qp : (q : ZMod m) ^ 2 = 0
  nilp : IsNilpotent (p : ZMod m)

lemma GeneralLevel.rep_unit {p t m : ℕ} [Fact p.Prime] [NeZero m]
    (l : GeneralLevel p t m) (x : ZMod m) :
    IsUnit (rep p x) := by
  rw [rep, sq, mul_assoc]
  exact unipotent l.nilp _

lemma GeneralLevel.rep_sum {p t m : ℕ} [Fact p.Prime] [NeZero m]
    (l : GeneralLevel p t m) {x y z : ZMod m}
    (h : z * (rep p x + rep p y) = 0) : z * p = 0 := by
  have hp : p.Prime := Fact.out
  have h' : z * (2 + (p : ZMod m) ^ 2 * (x + y)) = 0 := by
    unfold rep at h
    linear_combination h
  by_cases hp2 : p = 2
  · apply (unipotent l.nilp (x + y)).mul_right_cancel
    rw [zero_mul, mul_assoc, show (p : ZMod m) * (1 + p * (x + y)) =
      2 + (p : ZMod m) ^ 2 * (x + y) by rw [hp2]; push_cast; ring]
    exact h'
  · have hcop2_p : Nat.Coprime 2 p :=
      Nat.prime_two.coprime_iff_not_dvd.mpr fun hdvd ↦
        hp2 ((hp.eq_one_or_self_of_dvd 2 hdvd).resolve_left (by decide)).symm
    have hcop2_m : Nat.Coprime 2 m := by
      rw [l.m_pow]
      exact hcop2_p.pow_right l.r_exp
    have hu2 : IsUnit (2 : ZMod m) := (ZMod.isUnit_iff_coprime 2 m).mpr hcop2_m
    have hu_sum : IsUnit (2 + (p : ZMod m) ^ 2 * (x + y)) := by
      have hfac : (2 : ZMod m) + (p : ZMod m) ^ 2 * (x + y) =
          (2 : ZMod m) * (1 + (p : ZMod m) * (((hu2.unit⁻¹ : (ZMod m)ˣ) : ZMod m) * p * (x + y))) := by
        have h2inv : (2 : ZMod m) * ((hu2.unit⁻¹ : (ZMod m)ˣ) : ZMod m) = 1 :=
          hu2.mul_val_inv
        calc (2 : ZMod m) + (p : ZMod m) ^ 2 * (x + y)
            = (2 : ZMod m) * 1 + ((2 : ZMod m) * ((hu2.unit⁻¹ : (ZMod m)ˣ) : ZMod m)) *
                ((p : ZMod m) ^ 2 * (x + y)) := by rw [mul_one, h2inv, one_mul]
          _ = _ := by ring
      rw [hfac]
      exact hu2.mul (unipotent l.nilp _)
    have hz : z = 0 := hu_sum.mul_right_cancel (by rwa [zero_mul])
    rw [hz, zero_mul]

def generalSlope {p t m : ℕ} [Fact p.Prime] [NeZero m]
    (l : GeneralLevel p t m) (a b x : ZMod m) : ZMod m :=
  (p : ZMod m) ^ 2 * l.q * (a - b * (rep p x)⁻¹ ^ 2)

lemma GeneralLevel.wave_step {p t m : ℕ} [Fact p.Prime] [NeZero m]
    (l : GeneralLevel p t m) (a b x y : ZMod m) :
    wave p a b (x + (l.q : ZMod m) * y) = wave p a b x + generalSlope l a b x * y := by
  have hr : rep p (x + (l.q : ZMod m) * y) = rep p x + (p : ZMod m) ^ 2 * (l.q : ZMod m) * y := by
    unfold rep; ring
  unfold wave generalSlope
  rw [hr, inv_displace (l.rep_unit x) (by rw [mul_pow, mul_pow, l.qp]; ring)]
  ring

lemma GeneralLevel.collide {p t m : ℕ} [Fact p.Prime] [NeZero m]
    (l : GeneralLevel p t m) {a b x y : ZMod m} (ha : IsUnit a)
    (hx : generalSlope l a b x = 0) (hy : generalSlope l a b y = 0) :
    (p : ZMod m) ^ 5 * l.q * (x - y) = 0 := by
  have hsl : ∀ w : ZMod m, generalSlope l a b w = 0 →
      (p : ZMod m) ^ 2 * l.q * (a * rep p w ^ 2 - b) = 0 := by
    intro w hw
    unfold generalSlope at hw
    have hu : (rep p w)⁻¹ ^ 2 * rep p w ^ 2 = 1 := by
      rw [← mul_pow, ZMod.inv_mul_of_unit _ (l.rep_unit w), one_pow]
    linear_combination rep p w ^ 2 * hw + ((p : ZMod m) ^ 2 * l.q * b) * hu
  have h : (p : ZMod m) ^ 4 * l.q * (x - y) * (rep p x + rep p y) = 0 := by
    apply ha.mul_left_cancel
    have h1 := hsl x hx
    have h2 := hsl y hy
    unfold rep at *
    linear_combination h1 - h2
  convert l.rep_sum h using 1
  ring

lemma GeneralLevel.support_bound {p t m : ℕ} [Fact p.Prime] [NeZero m]
    (l : GeneralLevel p t m) {a : ZMod m} (ha : IsUnit a) (b : ZMod m) :
    #{x : ZMod m | generalSlope l a b x = 0} ≤ p ^ 5 * l.q := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  let s := Finset.univ.filter fun x : ZMod m ↦ generalSlope l a b x = 0
  change #s ≤ _
  by_cases h : s.Nonempty
  · obtain ⟨y, hy⟩ := h
    have hq := l.qpos
    have hx (x : ZMod m) (hxs : x ∈ s) : t * ((x - y).val / t) = (x - y).val := by
      apply Nat.mul_div_cancel'
      apply Nat.dvd_of_mul_dvd_mul_left (show 0 < p ^ 5 * l.q by positivity)
      rw [← l.fm, ← ZMod.natCast_eq_zero_iff]
      push_cast
      rw [ZMod.natCast_zmod_val]
      exact l.collide ha (Finset.mem_filter.mp hxs).2 (Finset.mem_filter.mp hy).2
    rw [← Finset.card_range (p ^ 5 * l.q)]
    apply Finset.card_le_card_of_injOn fun x : ZMod m ↦ (x - y).val / t
    · intro x _
      rw [Finset.mem_coe, Finset.mem_range, Nat.div_lt_iff_lt_mul l.tpos, ← l.fm]
      exact (x - y).val_lt
    · intro x hxs z hzs he
      apply sub_left_inj.mp
      apply ZMod.val_injective m
      rw [← hx x hxs, ← hx z hzs]
      exact congrArg (fun z : ℕ ↦ t * z) he
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

lemma GeneralLevel.oscillation {p t m : ℕ} [Fact p.Prime] [NeZero m]
    (l : GeneralLevel p t m) {a : ZMod m} (ha : IsUnit a) (b : ZMod m) :
    ‖mean p (fun u ↦ stdAddChar (a * u + b * u⁻¹))‖ ≤ 1 / t := by
  have ht := l.tpos
  have hm := NeZero.pos m
  have he : (m : ℝ) = (p : ℝ) ^ 5 * l.q * t := by exact_mod_cast l.fm
  rw [mean, norm_div, Complex.norm_natCast, div_le_div_iff₀ (by positivity) (by positivity),
    one_mul, he]
  change ‖∑ x : ZMod m, stdAddChar (wave p a b x)‖ * t ≤ _
  rw [stationary _ (generalSlope l a b) (l.q : ZMod m) (l.wave_step a b)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  refine (norm_sum_le _ _).trans ?_
  simp only [char_norm, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast l.support_bound ha b

lemma GeneralLevel.dual_estimate {p T m : ℕ} [Fact p.Prime] [NeZero m]
    (l : GeneralLevel p (T ^ 32) m) {a : ℕ → ℂ} {C s : ℝ}
    (ha : Coeff a C) (ht : 1 ≤ T) (hs : 0 ≤ s) (hs' : s < 1) (B : ZMod m) :
    ‖test p (fun u ↦ expansion a s (B * u⁻¹))‖ ≤ dualError C T s := by
  have hdf : ∀ n : ℕ,
      ‖freq p a s (fun u : ZMod m ↦ B * u⁻¹) n‖ ≤ ‖a n‖ * s ^ n * (1 / (T : ℝ) ^ 32) := by
    intro n
    rw [freq, norm_mul]
    refine mul_le_mul (adjusted hs hs' _ _) ?_ (norm_nonneg _) (by positivity)
    have h1 := l.oscillation isUnit_one.neg (((n : ZMod m) + 1) * B)
    simpa only [neg_one_mul, mul_assoc, Nat.cast_pow] using h1
  have H := test_expansion ha hs hs' (fun u : ZMod m ↦ B * u⁻¹) p
  exact le_of_tendsto H.tendsto_sum_nat.norm
    (Filter.Eventually.of_forall fun _ ↦ dual_bound ha ht hs hs' hdf _)

lemma general_stdLevel (p d k m : ℕ) [Fact p.Prime] [NeZero m]
    (hm : m = SplitSymbol.scale p d k) :
    Nonempty (GeneralLevel p ((p ^ k) ^ 32) m) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  let q := p ^ (5 + d + 32 * k)
  refine ⟨⟨q, 10 + d + 64 * k, by dsimp [q]; positivity, by positivity, ?_, hm, ?_, ?_⟩⟩
  · dsimp [q]
    rw [hm, SplitSymbol.scale, ← pow_mul, ← pow_add, ← pow_add]
    congr 1; ring
  · rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
    dsimp [q]
    rw [hm, SplitSymbol.scale, ← pow_mul]
    exact pow_dvd_pow p (by omega)
  · refine ⟨10 + d + 64 * k, ?_⟩
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff, hm, SplitSymbol.scale]

lemma general_dimensions (p d k m : ℕ) [Fact p.Prime] (hm : m = SplitSymbol.scale p d k) :
    1 ≤ p ^ k ∧ m = p ^ 2 * width p d k ∧ (p ^ k) ^ 64 + 2 ≤ width p d k := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have ht : 0 < (p ^ k) ^ 64 := by positivity
  refine ⟨Nat.pow_pos (by omega), ?_, ?_⟩
  · rw [hm, SplitSymbol.scale, width, ← pow_add]
    congr 1; omega
  · have hh : 3 ≤ p ^ (8 + d) := by
      calc 3 ≤ 2 ^ 8 := by decide
        _ ≤ p ^ 8 := Nat.pow_le_pow_left hp2 8
        _ ≤ p ^ (8 + d) := Nat.pow_le_pow_right (by omega) (by omega)
    rw [width, pow_add, mul_comm 64 k, pow_mul]
    nlinarith

/-- Nontrivial-tame (`δ ≠ 1`) direct-series bound on `ZMod m` (`m = p^{c + n + 1} = p^2 * M`):
at most one index `l < M` satisfies `(l + 1) * teichLift δ ≡ 1 (mod M)`, that index obeys
`M ≤ (l + 1)^E` (`E = #(TameDelta p)`), and all higher indices `l ≥ M` lie in a single residue
class modulo `M` with `l ≥ T^64`. -/
lemma non_one_tame_direct_estimate {p n T M : ℕ} [Fact p.Prime]
    {a : ℕ → ℂ} {C r : ℝ} (ha : Coeff a C)
    (ht : 1 ≤ T) (hm : p ^ (sprungCExp p + (n + 1)) = p ^ 2 * M)
    (hM : T ^ 64 + 2 ≤ M) (hc_le : sprungCExp p ≤ 6 + n)
    (hr : 0 ≤ r) (hr' : r < 1)
    {δ : TameDelta p} (hδ : δ ≠ 1) :
    let m := p ^ (sprungCExp p + (n + 1))
    let E := Fintype.card (TameDelta p)
    let t_δ : ZMod m := ((teichLift p (n + 1) δ : (ZMod m)ˣ) : ZMod m)
    ‖test p (fun u : ZMod m ↦ expansion a r (t_δ * u))‖ ≤
      C / ((T : ℝ) ^ ((3 : ℝ) / (8 * (E : ℝ)))) + directError C T M r := by
  have hp : p.Prime := Fact.out
  let c := sprungCExp p
  let m := p ^ (c + (n + 1))
  have hm' : m = p ^ 2 * M := hm
  let _ : NeZero m := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hT64_pos : 1 ≤ T ^ 64 := one_le_pow₀ ht
  have hM_ge3 : 3 ≤ M := by omega
  have hM_pos : 0 < M := by omega
  let _ : NeZero M := ⟨hM_pos.ne'⟩
  have hn_pos : 1 ≤ n := by
    by_contra hn0
    have hn_eq : n = 0 := by omega
    by_cases hp2 : p = 2
    · have hm0 : 2 ^ (2 + 1) = 2 ^ 2 * M := by
        simpa [sprungCExp, hp2, hn_eq] using hm
      omega
    · have hm0 : p ^ (1 + 1) = p ^ 2 * M := by
        simpa [sprungCExp, hp2, hn_eq] using hm
      have hM1 : M = 1 := by
        have h1 : p ^ 2 * 1 = p ^ 2 * M := by simpa using hm0
        exact (Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) h1).symm
      omega
  let E : ℕ := Fintype.card (TameDelta p)
  have hE_ge2 : 2 ≤ E := by
    by_cases hp2 : p = 2
    · dsimp [E]
      subst hp2
      change 2 ≤ Fintype.card (ZMod 4)ˣ
      decide
    · have h1 : (if p = 2 then 4 else p) = p := ite_eq_right hp2
      have hEquiv : TameDelta p ≃ (ZMod p)ˣ :=
        { toFun := zmodUnitsCongr h1
          invFun := zmodUnitsCongr h1.symm
          left_inv := zmodUnitsCongr_symm_apply h1
          right_inv := zmodUnitsCongr_symm_apply h1.symm }
      have hcard : E = p - 1 := by
        dsimp [E]
        rw [Fintype.card_congr hEquiv, ZMod.card_units_eq_totient, Nat.totient_prime hp]
      have hp3 : 3 ≤ p := by have := hp.two_le; omega
      omega
  let u_unit : (ZMod m)ˣ := teichLift p (n + 1) δ
  let t_δ : ZMod m := (u_unit : ZMod m)
  have hdvd_Mm : M ∣ m := ⟨p ^ 2, by rw [hm', mul_comm]⟩
  let πM : ZMod m →+* ZMod M := ZMod.castHom hdvd_Mm (ZMod M)
  have hfreq_zero : ∀ l : ℕ, freq p a r (fun u : ZMod m ↦ t_δ * u) l ≠ 0 →
      (((l + 1 : ℕ) : ZMod M)) * πM t_δ = 1 := by
    intro l hne
    have hmul0 : (((l : ZMod m) + 1) * t_δ - 1) * (p : ZMod m) ^ 2 = 0 := by
      by_contra hnz
      apply hne
      unfold freq
      have hphase : ∀ u : ZMod m, -u + ((l : ZMod m) + 1) * (t_δ * u) =
          (((l : ZMod m) + 1) * t_δ - 1) * u := fun _ ↦ by ring
      simp only [hphase, first_vanish hnz, mul_zero]
    let z : ZMod m := ((l : ZMod m) + 1) * t_δ - 1
    have hz_dvd : m ∣ z.val * p ^ 2 := by
      rw [← ZMod.natCast_eq_zero_iff]
      push_cast
      rw [ZMod.natCast_zmod_val]
      exact hmul0
    have hM_dvd : M ∣ z.val := by
      have hz_dvd' : M * p ^ 2 ∣ z.val * p ^ 2 := by
        have h1 : p ^ 2 * M ∣ z.val * p ^ 2 := hm' ▸ hz_dvd
        rwa [mul_comm (p ^ 2) M] at h1
      exact (Nat.mul_dvd_mul_iff_right (pow_pos hp.pos 2)).mp hz_dvd'
    have hπz : πM z = 0 := by
      rw [← ZMod.natCast_zmod_val z, map_natCast, ZMod.natCast_eq_zero_iff]
      exact hM_dvd
    dsimp [z] at hπz
    have hcast : πM ((l : ZMod m) + 1) = ((l + 1 : ℕ) : ZMod M) := by
      push_cast; simp
    rw [map_sub, map_mul, map_one, hcast] at hπz
    exact sub_eq_zero.mp hπz
  have hl_ne_zero : ∀ l : ℕ, freq p a r (fun u : ZMod m ↦ t_δ * u) l ≠ 0 → l ≠ 0 := by
    intro l hne hl0
    subst hl0
    have h1 := hfreq_zero 0 hne
    simp only [Nat.zero_add, Nat.cast_one, one_mul] at h1
    have hpc_dvd_M : p ^ c ∣ M := by
      have hm_eq : p ^ 2 * p ^ (c + n - 1) = p ^ 2 * M := by
        rw [← pow_add, ← hm']
        dsimp [m]
        congr 1
        have : 1 ≤ c := sprungCExp_pos p
        omega
      have hM_eq : M = p ^ (c + n - 1) :=
        Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) hm_eq.symm
      rw [hM_eq]
      exact pow_dvd_pow p (by omega)
    have hred_c : ZMod.castHom (pow_dvd_pow p (Nat.le_add_right c (n + 1))) (ZMod (p ^ c)) t_δ = 1 := by
      have hcomp : ZMod.castHom (pow_dvd_pow p (Nat.le_add_right c (n + 1))) (ZMod (p ^ c)) t_δ =
          ZMod.castHom hpc_dvd_M (ZMod (p ^ c)) (πM t_δ) := by
        rw [← RingHom.comp_apply, ZMod.castHom_comp]
      rw [hcomp, h1, map_one]
    have hproj1 : tameProj p (n + 1) u_unit = 1 := by
      apply Units.ext
      rw [tameProj, MonoidHom.comp_apply, zmodUnitsCongr_val, zmod_unitsMap_val]
      change ZMod.cast (ZMod.castHom _ (ZMod (p ^ c)) t_δ) =
        (1 : ZMod (if p = 2 then 4 else p))
      rw [hred_c]
      have hmod := tameMod_eq_pow_sprungCExp p
      change ZMod.cast (1 : ZMod (p ^ sprungCExp p)) = (1 : ZMod (if p = 2 then 4 else p))
      rw [hmod, ZMod.cast_id', id_eq]
    rw [tameProj_teichLift] at hproj1
    exact hδ hproj1
  have hl_pow_ge : ∀ l : ℕ, freq p a r (fun u : ZMod m ↦ t_δ * u) l ≠ 0 → M ≤ (l + 1) ^ E := by
    intro l hne
    have hl0 := hl_ne_zero l hne
    have h1 := hfreq_zero l hne
    have huE : (πM t_δ) ^ E = 1 := by
      have htE : u_unit ^ E = 1 := by
        dsimp [u_unit]; rw [← map_pow, pow_card_eq_one, map_one]
      rw [← map_pow]
      have hvE : t_δ ^ E = 1 := by
        dsimp [t_δ]; rw [← Units.val_pow_eq_pow_val, htE, Units.val_one]
      rw [hvE, map_one]
    have hpow1 : (((l + 1 : ℕ) : ZMod M)) ^ E = 1 := by
      calc (((l + 1 : ℕ) : ZMod M)) ^ E
          = (((l + 1 : ℕ) : ZMod M)) ^ E * (πM t_δ) ^ E := by rw [huE, mul_one]
        _ = ((((l + 1 : ℕ) : ZMod M)) * πM t_δ) ^ E := (mul_pow _ _ E).symm
        _ = 1 := by rw [h1, one_pow]
    have hgt1 : 1 < (l + 1) ^ E :=
      one_lt_pow₀ (show 1 < l + 1 by omega) (by omega)
    have hdvd_sub : M ∣ (l + 1) ^ E - 1 := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hgt1.le, Nat.cast_pow, Nat.cast_one,
        hpow1, sub_self]
    exact (Nat.le_of_dvd (Nat.sub_pos_of_lt hgt1) hdvd_sub).trans (Nat.sub_le _ _)
  have hsingle_term_le : ∀ l : ℕ, freq p a r (fun u : ZMod m ↦ t_δ * u) l ≠ 0 →
      ‖freq p a r (fun u : ZMod m ↦ t_δ * u) l‖ ≤
        C / ((T : ℝ) ^ ((3 : ℝ) / (8 * (E : ℝ)))) := by
    intro l hne
    have hM_le_pow : (M : ℝ) ≤ ((l : ℝ) + 1) ^ E := by
      exact_mod_cast hl_pow_ge l hne
    have hT_le_M : (T : ℝ) ≤ (M : ℝ) := by
      have hT1 : T ≤ T ^ 64 := Nat.le_self_pow (by decide) _
      exact_mod_cast (hT1.trans (by omega : T ^ 64 ≤ M))
    have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one ht)
    have h8E_pos : (0 : ℝ) < 8 * (E : ℝ) := by
      have : (2 : ℝ) ≤ (E : ℝ) := by exact_mod_cast hE_ge2
      linarith
    have hgrow := ha.grow l
    have hpow8E : ‖a l‖ ^ (8 * E) * (T : ℝ) ^ 3 ≤ C ^ (8 * E) := by
      calc ‖a l‖ ^ (8 * E) * (T : ℝ) ^ 3
          ≤ ‖a l‖ ^ (8 * E) * (M : ℝ) ^ 3 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hT_pos.le hT_le_M 3)
              (pow_nonneg (norm_nonneg _) _)
        _ ≤ ‖a l‖ ^ (8 * E) * (((l : ℝ) + 1) ^ E) ^ 3 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg M) hM_le_pow 3)
              (pow_nonneg (norm_nonneg _) _)
        _ = (‖a l‖ ^ 8 * ((l : ℝ) + 1) ^ 3) ^ E := by
            rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm E 3]
        _ ≤ (C ^ 8) ^ E :=
            pow_le_pow_left₀ (mul_nonneg (pow_nonneg (norm_nonneg _) 8) (by positivity)) hgrow E
        _ = C ^ (8 * E) := (pow_mul C 8 E).symm
    have ha_le : ‖a l‖ ≤ C / ((T : ℝ) ^ ((3 : ℝ) / (8 * (E : ℝ)))) := by
      have hrpow_pos : 0 < (T : ℝ) ^ ((3 : ℝ) / (8 * (E : ℝ))) :=
        Real.rpow_pos_of_pos hT_pos _
      rw [le_div_iff₀ hrpow_pos,
        ← pow_le_pow_iff_left₀ (by positivity) ha.pos.le (show 8 * E ≠ 0 by omega),
        mul_pow]
      have hrpow_8E : (((T : ℝ) ^ ((3 : ℝ) / (8 * (E : ℝ))))) ^ (8 * E) = (T : ℝ) ^ 3 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hT_pos.le]
        have hcast8E : ((8 * E : ℕ) : ℝ) = 8 * (E : ℝ) := by push_cast; rfl
        rw [hcast8E, div_mul_cancel₀ _ h8E_pos.ne']
        exact Real.rpow_natCast (T : ℝ) 3
      rwa [hrpow_8E]
    calc ‖freq p a r (fun u : ZMod m ↦ t_δ * u) l‖
        ≤ ‖a l‖ * r ^ l := freq_size hr hr' p a _ l
      _ ≤ ‖a l‖ * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hr hr'.le) (norm_nonneg _)
      _ = ‖a l‖ := mul_one _
      _ ≤ C / ((T : ℝ) ^ ((3 : ℝ) / (8 * (E : ℝ)))) := ha_le
  have Hsum := test_expansion ha hr hr' (fun u : ZMod m ↦ t_δ * u) p
  refine le_of_tendsto Hsum.tendsto_sum_nat.norm (Filter.Eventually.of_forall fun N_sum ↦ ?_)
  classical
  let nz : ℕ → Prop := fun l ↦ freq p a r (fun u : ZMod m ↦ t_δ * u) l ≠ 0
  let S_all := (Finset.range N_sum).filter nz
  have hsum_eq :
      (∑ l ∈ Finset.range N_sum, freq p a r (fun u : ZMod m ↦ t_δ * u) l) =
        ∑ l ∈ S_all, freq p a r (fun u : ZMod m ↦ t_δ * u) l := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun l hl hnot ↦ ?_
    by_contra hne
    exact hnot (Finset.mem_filter.mpr ⟨hl, hne⟩)
  rw [hsum_eq, ← Finset.sum_filter_add_sum_filter_not S_all (fun l ↦ l < M)]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · let S_lo := S_all.filter (fun l ↦ l < M)
    have hcard_lo : S_lo.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun l₁ hl₁ l₂ hl₂ ↦ ?_
      have h1 := hfreq_zero l₁ (Finset.mem_filter.mp (Finset.mem_filter.mp hl₁).1).2
      have h2 := hfreq_zero l₂ (Finset.mem_filter.mp (Finset.mem_filter.mp hl₂).1).2
      have hlt₁ : l₁ < M := (Finset.mem_filter.mp hl₁).2
      have hlt₂ : l₂ < M := (Finset.mem_filter.mp hl₂).2
      have hu_unitM : IsUnit (πM t_δ) := u_unit.isUnit.map πM
      have hcast_eq : ((l₁ + 1 : ℕ) : ZMod M) = ((l₂ + 1 : ℕ) : ZMod M) :=
        hu_unitM.mul_right_cancel (h1.trans h2.symm)
      rcases le_total l₁ l₂ with hle | hle
      · have hdvd_diff : M ∣ (l₂ - l₁) := by
          rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hle]
          have hsub : ((l₂ + 1 : ℕ) : ZMod M) - ((l₁ + 1 : ℕ) : ZMod M) = 0 :=
            sub_eq_zero.mpr hcast_eq.symm
          push_cast at hsub ⊢
          linear_combination hsub
        by_contra hne_l
        have hpos_diff : 0 < l₂ - l₁ := by omega
        have hge_M : M ≤ l₂ - l₁ := Nat.le_of_dvd hpos_diff hdvd_diff
        omega
      · have hdvd_diff : M ∣ (l₁ - l₂) := by
          rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hle]
          have hsub : ((l₁ + 1 : ℕ) : ZMod M) - ((l₂ + 1 : ℕ) : ZMod M) = 0 :=
            sub_eq_zero.mpr hcast_eq
          push_cast at hsub ⊢
          linear_combination hsub
        by_contra hne_l
        have hpos_diff : 0 < l₁ - l₂ := by omega
        have hge_M : M ≤ l₁ - l₂ := Nat.le_of_dvd hpos_diff hdvd_diff
        omega
    have hB_nonneg : 0 ≤ C / ((T : ℝ) ^ ((3 : ℝ) / (8 * (E : ℝ)))) := by
      have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one ht)
      exact div_nonneg ha.pos.le (Real.rpow_pos_of_pos hT_pos _).le
    calc ‖∑ l ∈ S_lo, freq p a r (fun u : ZMod m ↦ t_δ * u) l‖
        ≤ ∑ l ∈ S_lo, ‖freq p a r (fun u : ZMod m ↦ t_δ * u) l‖ := norm_sum_le _ _
      _ ≤ ∑ _l ∈ S_lo, (C / ((T : ℝ) ^ ((3 : ℝ) / (8 * (E : ℝ))))) :=
          Finset.sum_le_sum fun l hl ↦
            hsingle_term_le l (Finset.mem_filter.mp (Finset.mem_filter.mp hl).1).2
      _ = (S_lo.card : ℝ) * (C / ((T : ℝ) ^ ((3 : ℝ) / (8 * (E : ℝ))))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 1 * (C / ((T : ℝ) ^ ((3 : ℝ) / (8 * (E : ℝ))))) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_lo) hB_nonneg
      _ = C / ((T : ℝ) ^ ((3 : ℝ) / (8 * (E : ℝ)))) := one_mul _
  · let S_hi := S_all.filter (fun l ↦ ¬ l < M)
    let q_fn : ℕ → ℕ := fun l ↦ (l - M) / M
    have hq_inj : Set.InjOn q_fn ↑S_hi := by
      intro l₁ hl₁ l₂ hl₂ hq_eq
      have h1 := hfreq_zero l₁ (Finset.mem_filter.mp (Finset.mem_filter.mp hl₁).1).2
      have h2 := hfreq_zero l₂ (Finset.mem_filter.mp (Finset.mem_filter.mp hl₂).1).2
      have hge₁ : M ≤ l₁ := Nat.not_lt.mp (Finset.mem_filter.mp hl₁).2
      have hge₂ : M ≤ l₂ := Nat.not_lt.mp (Finset.mem_filter.mp hl₂).2
      have hu_unitM : IsUnit (πM t_δ) := u_unit.isUnit.map πM
      have hcast_eq : ((l₁ + 1 : ℕ) : ZMod M) = ((l₂ + 1 : ℕ) : ZMod M) :=
        hu_unitM.mul_right_cancel (h1.trans h2.symm)
      rcases le_total l₁ l₂ with hle | hle
      · have hdvd_diff : M ∣ (l₂ - l₁) := by
          rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hle]
          have hsub : ((l₂ + 1 : ℕ) : ZMod M) - ((l₁ + 1 : ℕ) : ZMod M) = 0 :=
            sub_eq_zero.mpr hcast_eq.symm
          push_cast at hsub ⊢
          linear_combination hsub
        obtain ⟨k_d, hk_d⟩ := hdvd_diff
        have hl₁M : M ≤ l₁ := Nat.not_lt.mp (Finset.mem_filter.mp hl₁).2
        have hl₂M : M ≤ l₂ := Nat.not_lt.mp (Finset.mem_filter.mp hl₂).2
        have hsubM : l₂ - M = (l₁ - M) + M * k_d := by rw [← hk_d]; omega
        have hdiv : q_fn l₂ = q_fn l₁ + k_d := by
          dsimp [q_fn]
          rw [hsubM, mul_comm M k_d, Nat.add_mul_div_right _ _ hM_pos]
        have hk0 : k_d = 0 := by omega
        rw [hk0, mul_zero] at hk_d
        omega
      · have hdvd_diff : M ∣ (l₁ - l₂) := by
          rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hle]
          have hsub : ((l₁ + 1 : ℕ) : ZMod M) - ((l₂ + 1 : ℕ) : ZMod M) = 0 :=
            sub_eq_zero.mpr hcast_eq
          push_cast at hsub ⊢
          linear_combination hsub
        obtain ⟨k_d, hk_d⟩ := hdvd_diff
        have hl₁M : M ≤ l₁ := Nat.not_lt.mp (Finset.mem_filter.mp hl₁).2
        have hl₂M : M ≤ l₂ := Nat.not_lt.mp (Finset.mem_filter.mp hl₂).2
        have hsubM : l₁ - M = (l₂ - M) + M * k_d := by rw [← hk_d]; omega
        have hdiv : q_fn l₁ = q_fn l₂ + k_d := by
          dsimp [q_fn]
          rw [hsubM, mul_comm M k_d, Nat.add_mul_div_right _ _ hM_pos]
        have hk0 : k_d = 0 := by omega
        rw [hk0, mul_zero] at hk_d
        omega
    have hgeom_hi : ∑ l ∈ S_hi, r ^ l ≤ (1 - r ^ M)⁻¹ := by
      have hl_img := finite_geom (pow_nonneg hr M) (pow_lt_one₀ hr hr' hM_pos.ne') (S_hi.image q_fn)
      rw [Finset.sum_image hq_inj] at hl_img
      refine le_trans ?_ hl_img
      refine Finset.sum_le_sum fun l hl ↦ ?_
      rw [← pow_mul]
      refine pow_le_pow_of_le_one hr hr'.le ?_
      have hge : M ≤ l := Nat.not_lt.mp (Finset.mem_filter.mp hl).2
      have hmul_le : M * ((l - M) / M) ≤ l - M := Nat.mul_div_le (l - M) M
      dsimp [q_fn]
      omega
    calc ‖∑ l ∈ S_hi, freq p a r (fun u : ZMod m ↦ t_δ * u) l‖
        ≤ ∑ l ∈ S_hi, ‖freq p a r (fun u : ZMod m ↦ t_δ * u) l‖ := norm_sum_le _ _
      _ ≤ ∑ l ∈ S_hi, (C / (T : ℝ) ^ 24) * r ^ l := by
          refine Finset.sum_le_sum fun l hl ↦ ?_
          have hge : T ^ 64 ≤ l := by
            have hM_le : M ≤ l := Nat.not_lt.mp (Finset.mem_filter.mp hl).2
            omega
          exact (freq_size hr hr' p a _ l).trans
            (mul_le_mul_of_nonneg_right (ha.high (i := 64) ht hge (by decide)) (by positivity))
      _ = (C / (T : ℝ) ^ 24) * ∑ l ∈ S_hi, r ^ l := (Finset.mul_sum _ _ _).symm
      _ ≤ (C / (T : ℝ) ^ 24) * (1 - r ^ M)⁻¹ :=
          mul_le_mul_of_nonneg_left hgeom_hi (by have := ha.pos; positivity)
      _ = directError C T M r := rfl

theorem general_primitive_nonvanishing {p N : ℕ} [Fact p.Prime] [NeZero N]
    {f : S2 N} {w : ℂ} {C : ℝ}
    (hf : Fricke f w) (ha : Coeff (coeffs f) C) (hw : Sign w) (hN : ¬ p ∣ N)
    (η_ℂ : TameDelta p →* ℂˣ) (j : ℕ) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ n : ℕ, n = 9 + j + 64 * k →
      ∃ v : ZMod (p ^ (n + 1)), IsUnit v ∧
        dft (generalTameTable p (coeffs f) (kappa N) w η_ℂ N (n + 1)) v ≠ 0 := by
  have hp : p.Prime := Fact.out
  have hp_pos : 0 < p := hp.pos
  have hk_pos : 0 < kappa N := kappa_pos N
  let c := sprungCExp p
  let g := 1 + p ^ c
  let H := general_canonical p
  let d := c + j
  let E : ℕ := Fintype.card (TameDelta p)
  have hE_pos : 0 < E := Fintype.card_pos
  let α : ℝ := (3 : ℝ) / (8 * (E : ℝ))
  have hα_pos : 0 < α := by dsimp [α]; positivity
  let b_dep : ℝ := depth p d (kappa N)
  have hb_pos : 0 < b_dep := by dsimp [b_dep]; unfold depth; positivity
  let errTerm : ℕ → ℝ := fun k ↦
    C / (((p : ℝ) ^ k) ^ α) + 2 * C / ((p : ℝ) ^ k) ^ 2 +
      (C / ((p : ℝ) ^ k) ^ 2 + C * (1 + 1 / b_dep) / ((p : ℝ) ^ k))
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hT_tend : Tendsto (fun k : ℕ ↦ (p : ℝ) ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hp1
  have herr_tend : Tendsto (fun k : ℕ ↦ (E : ℝ) * errTerm k) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ C / (((p : ℝ) ^ k) ^ α)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop hα_pos).comp hT_tend)
    have h2 : Tendsto (fun k : ℕ ↦ 2 * C / ((p : ℝ) ^ k) ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((Filter.tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hT_tend)
    have h3 : Tendsto (fun k : ℕ ↦ C / ((p : ℝ) ^ k) ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((Filter.tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hT_tend)
    have h4 : Tendsto (fun k : ℕ ↦ C * (1 + 1 / b_dep) / ((p : ℝ) ^ k)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hT_tend
    have hsum : Tendsto errTerm atTop (𝓝 0) := by
      simpa [errTerm] using (h1.add h2).add (h3.add h4)
    simpa using hsum.const_mul (E : ℝ)
  obtain ⟨K, hK⟩ :=
    Filter.eventually_atTop.mp (herr_tend.eventually (gt_mem_nhds (Real.exp_pos (-1))))
  refine ⟨K, fun k hk n hn ↦ ?_⟩
  let m := p ^ (c + (n + 1))
  let _ : NeZero m := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hm_scale : m = SplitSymbol.scale p d k := by
    dsimp [m, d]; unfold SplitSymbol.scale; congr 1; omega
  obtain ⟨l⟩ := general_stdLevel p d k m hm_scale
  obtain ⟨hT, hm_M, hM⟩ := general_dimensions p d k m hm_scale
  let T := p ^ k
  let M := width p d k
  have hM_pos : 0 < M := by dsimp [M]; omega
  let r := firstRadius M T
  let s := otherRadius b_dep T
  have hr_ge : Real.exp (-1) ≤ r := first_large hM_pos hT
  have hr_pos : 0 < r := (Real.exp_pos (-1)).trans_le hr_ge
  have hr_lt : r < 1 := first_small hM_pos hT
  have hs_pos : 0 < s := Real.exp_pos _
  have hs_lt : s < 1 := other_small hb_pos hT
  let B : ZMod m := fricke N m
  let t_fn (δ : TameDelta p) : ZMod m := ((teichLift p (n + 1) δ : (ZMod m)ˣ) : ZMod m)
  let F_proj (u : ZMod m) : ℂ :=
    ∑ δ : TameDelta p, ((η_ℂ δ : ℂˣ) : ℂ) * symbol (coeffs f) r s w B (t_fn δ * u)
  have htest_sum :
      test p F_proj =
        ∑ δ : TameDelta p, ((η_ℂ δ : ℂˣ) : ℂ) *
          (test p (fun u : ZMod m ↦ expansion (coeffs f) r (t_fn δ * u)) +
            w * test p (fun u : ZMod m ↦
              expansion (coeffs f) s ((B * (((teichLift p (n + 1) δ)⁻¹ : (ZMod m)ˣ) : ZMod m)) * u⁻¹))) := by
    unfold test mean F_proj
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun δ _ ↦ ?_
    simp_rw [mul_left_comm (stdAddChar (-rep p _)) (((η_ℂ δ : ℂˣ) : ℂ))]
    rw [← Finset.mul_sum, mul_div_assoc]
    congr 1
    rw [← mul_div_assoc, ← add_div, Finset.mul_sum, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hinv_eq : B * (t_fn δ * rep p x)⁻¹ =
        (B * (((teichLift p (n + 1) δ)⁻¹ : (ZMod m)ˣ) : ZMod m)) * (rep p x)⁻¹ := by
      have hu_prod : IsUnit (t_fn δ * rep p x) :=
        (teichLift p (n + 1) δ).isUnit.mul (l.rep_unit x)
      have hmul1 : (t_fn δ * rep p x) *
          ((((teichLift p (n + 1) δ)⁻¹ : (ZMod m)ˣ) : ZMod m) * (rep p x)⁻¹) = 1 := by
        calc (t_fn δ * rep p x) *
              ((((teichLift p (n + 1) δ)⁻¹ : (ZMod m)ˣ) : ZMod m) * (rep p x)⁻¹)
            = (t_fn δ * (((teichLift p (n + 1) δ)⁻¹ : (ZMod m)ˣ) : ZMod m)) *
                (rep p x * (rep p x)⁻¹) := by ring
          _ = 1 * 1 := by
                rw [← Units.val_mul, mul_inv_cancel, Units.val_one,
                  ZMod.mul_inv_of_unit _ (l.rep_unit x)]
          _ = 1 := one_mul 1
      rw [ZMod.inv_eq_of_mul_eq_one m _ _ hmul1, ← mul_assoc]
    dsimp [symbol]
    rw [hinv_eq]
    ring
  have h1_mem : (1 : TameDelta p) ∈ (Finset.univ : Finset (TameDelta p)) := Finset.mem_univ 1
  have hterm_err_le : errTerm k ≥
      C / ((T : ℝ) ^ α) + directError C T M r + dualError C T s := by
    have hd_le := upper_direct ha.pos hT hM_pos
    have hdu_le := upper_dual ha.pos hT hb_pos
    have hT_cast : ((T : ℕ) : ℝ) = (p : ℝ) ^ k := by dsimp [T]; push_cast; rfl
    dsimp [errTerm]
    rw [← hT_cast]
    linarith
  have hCα_nonneg : 0 ≤ C / ((T : ℝ) ^ α) := by
    have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hT)
    exact div_nonneg ha.pos.le (Real.rpow_pos_of_pos hT_pos α).le
  have h1_bound :
      ‖((η_ℂ 1 : ℂˣ) : ℂ) *
          (test p (fun u : ZMod m ↦ expansion (coeffs f) r (t_fn 1 * u)) +
            w * test p (fun u : ZMod m ↦
              expansion (coeffs f) s ((B * (((teichLift p (n + 1) 1)⁻¹ : (ZMod m)ˣ) : ZMod m)) * u⁻¹))) -
        (r : ℂ)‖ ≤ errTerm k := by
    have ht1 : t_fn 1 = 1 := by dsimp [t_fn]; rw [map_one, Units.val_one]
    simp only [map_one, Units.val_one, one_mul, ht1, inv_one, mul_one]
    have hturn : (fun u : ZMod m ↦ expansion (coeffs f) r u) =
        fun u : ZMod m ↦ expansion (coeffs f) r (turn false u) := rfl
    have hdir1 := head_estimate ha hT hp.pos hm_M hM hr_pos.le hr_lt false
    simp only [turn, Bool.false_eq_true, ↓reduceIte] at hdir1
    have hdual1 := l.dual_estimate ha hT hs_pos.le hs_lt B
    have hw_dual1 :
        ‖w * test p (fun u : ZMod m ↦ expansion (coeffs f) s (B * u⁻¹))‖ ≤
          dualError C T s := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hw.one).trans hdual1
    rw [add_sub_right_comm]
    refine ((norm_add_le _ _).trans (add_le_add hdir1 hw_dual1)).trans ?_
    linarith [hterm_err_le, hCα_nonneg]
  have hother_bound : ∀ δ ∈ (Finset.univ : Finset (TameDelta p)).erase 1,
      ‖((η_ℂ δ : ℂˣ) : ℂ) *
          (test p (fun u : ZMod m ↦ expansion (coeffs f) r (t_fn δ * u)) +
            w * test p (fun u : ZMod m ↦
              expansion (coeffs f) s ((B * (((teichLift p (n + 1) δ)⁻¹ : (ZMod m)ˣ) : ZMod m)) * u⁻¹)))‖ ≤
        errTerm k := by
    intro δ hδ_mem
    have hδ_ne : δ ≠ 1 := (Finset.mem_erase.mp hδ_mem).1
    rw [norm_mul, norm_tameComplexLift p η_ℂ δ, one_mul]
    have hc_le : c ≤ 6 + n := by
      have : c ≤ 2 := by dsimp [c]; unfold sprungCExp; split_ifs <;> omega
      omega
    have hdir := non_one_tame_direct_estimate ha hT hm_M hM hc_le hr_pos.le hr_lt hδ_ne
    have hdual := l.dual_estimate ha hT hs_pos.le hs_lt
      (B * (((teichLift p (n + 1) δ)⁻¹ : (ZMod m)ˣ) : ZMod m))
    refine ((norm_add_le _ _).trans (add_le_add hdir ?_)).trans hterm_err_le
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hw.one).trans hdual
  have htest_diff_le : ‖test p F_proj - (r : ℂ)‖ ≤ (E : ℝ) * errTerm k := by
    rw [htest_sum, ← Finset.add_sum_erase _ _ h1_mem, add_sub_right_comm]
    have hsum_other :
        ‖∑ δ ∈ (Finset.univ : Finset (TameDelta p)).erase 1,
            ((η_ℂ δ : ℂˣ) : ℂ) *
              (test p (fun u : ZMod m ↦ expansion (coeffs f) r (t_fn δ * u)) +
                w * test p (fun u : ZMod m ↦
                  expansion (coeffs f) s
                    ((B * (((teichLift p (n + 1) δ)⁻¹ : (ZMod m)ˣ) : ZMod m)) * u⁻¹)))‖ ≤
          ((E - 1 : ℕ) : ℝ) * errTerm k := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hother_bound).trans_eq ?_)
      rw [Finset.sum_const, Finset.card_erase_of_mem h1_mem, Finset.card_univ, nsmul_eq_mul]
    refine ((norm_add_le _ _).trans (add_le_add h1_bound hsum_other)).trans ?_
    have hE1 : ((E - 1 : ℕ) : ℝ) = (E : ℝ) - 1 := by rw [Nat.cast_sub hE_pos, Nat.cast_one]
    rw [hE1]
    linarith
  have htest_ne : test p F_proj ≠ 0 := by
    intro h0
    rw [h0, zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos] at htest_diff_le
    have hlt := hK k hk
    linarith
  let D : ℕ := p ^ (7 + d + 64 * k)
  have hf_D : m = p * (p ^ 2 * D) := by
    rw [hm_scale, SplitSymbol.scale]
    dsimp [D]
    rw [← pow_add, ← pow_succ']
    congr 1; omega
  have hv_div : m / p = p ^ 2 * D := by rw [hf_D, Nat.mul_div_cancel_left _ hp.pos]
  have hd0 : (p : ZMod m) ^ 2 * (D : ZMod m) ≠ 0 := by
    rw [← Nat.cast_pow, ← Nat.cast_mul, ne_eq, ZMod.natCast_eq_zero_iff]
    have hD_pos : 0 < D := by dsimp [D]; positivity
    have hl : p ^ 2 * D < m := by
      rw [hf_D]
      exact lt_mul_of_one_lt_left (by positivity) hp.one_lt
    exact fun h' ↦ hl.not_ge (Nat.le_of_dvd (by positivity) h')
  obtain ⟨x₀, hx₀⟩ := distinct_on_fibre F_proj htest_ne (D : ZMod m) hd0
  let u₀ : ZMod m := rep p x₀
  have hu₀ : IsUnit u₀ := l.rep_unit x₀
  have hshift_eq : u₀ + ↑(m / p) = rep p (x₀ + (D : ZMod m)) := by
    dsimp [u₀]; rw [hv_div]; push_cast; unfold rep; ring
  have hproj_ne : F_proj (u₀ + ↑(m / p)) ≠ F_proj u₀ := by
    rwa [hshift_eq]
  have hsplit_B : Split (coeffs f) (kappa N) w B :=
    FrickeForms.split_cusp hf ha hN c (n + 1)
  let F_raw (u : ZMod m) : ℂ :=
    ∑ δ : TameDelta p, ((η_ℂ δ : ℂˣ) : ℂ) * raw (coeffs f) (kappa N) w B (t_fn δ * u)
  have hraw_eq_proj : ∀ (u : ZMod m), IsUnit u → F_raw u = F_proj u := by
    intro u hu
    dsimp [F_raw, F_proj, r, s, M, T, b_dep]
    have hsc := scales (κ := kappa N) hp.pos d k
    rw [← hm_scale] at hsc
    have hx1 : 0 < 1 / ((width p d k : ℝ) * ((p ^ k : ℕ) : ℝ) ^ 22) := by
      unfold width; positivity
    have hx2 : 0 < depth p d (kappa N) / ((p ^ k : ℕ) : ℝ) ^ 42 := by
      unfold depth; positivity
    refine Finset.sum_congr rfl fun δ _ ↦ ?_
    congr 1
    exact hsplit_B (t_fn δ * u) ((teichLift p (n + 1) δ).isUnit.mul hu) _ _ hx1 hx2 hsc
  obtain ⟨hv₀, hred_eq⟩ := changeby (sprungCExp_pos p) u₀ hu₀
  have hraw_ne : F_raw (u₀ + ↑(m / p)) ≠ F_raw u₀ := by
    rw [hraw_eq_proj _ hv₀, hraw_eq_proj _ hu₀]
    exact hproj_ne
  by_contra! hall_zero
  obtain ⟨⟨δ₁, y₁⟩, hy₁⟩ := (tameWildEquiv p (n + 1)).surjective hu₀.unit
  obtain ⟨⟨δ₂, y₂⟩, hy₂⟩ := (tameWildEquiv p (n + 1)).surjective hv₀.unit
  have hu₀_val : u₀ = t_fn δ₁ * coord g c y₁ :=
    (congrArg Units.val hy₁).symm
  have hv₀_val : u₀ + ↑(m / p) = t_fn δ₂ * coord g c y₂ :=
    (congrArg Units.val hy₂).symm
  have hunit_red : ZMod.unitsMap (pow_dvd_pow p (Nat.add_le_add_left (Nat.le_succ n) c)) hu₀.unit =
      ZMod.unitsMap (pow_dvd_pow p (Nat.add_le_add_left (Nat.le_succ n) c)) hv₀.unit :=
    Units.ext hred_eq
  have hδ_eq : δ₁ = δ₂ := by
    have hfactor : tameProj p (n + 1) =
        (tameProj p n).comp
          (ZMod.unitsMap (pow_dvd_pow p (Nat.add_le_add_left (Nat.le_succ n) c))) := by
      ext w
      rw [MonoidHom.comp_apply, tameProj, tameProj, MonoidHom.comp_apply,
        MonoidHom.comp_apply, zmodUnitsCongr_val, zmodUnitsCongr_val]
      congr 1
      rw [zmod_unitsMap_val, zmod_unitsMap_val, zmod_unitsMap_val,
        ← RingHom.comp_apply, ZMod.castHom_comp]
    have hp1_eq := congrArg (tameProj p (n + 1)) (hy₁.trans (by
      have := congrArg (tameProj p n) hunit_red
      exact rfl))
    have ht1 : tameProj p (n + 1) hu₀.unit = tameProj p (n + 1) hv₀.unit := by
      rw [hfactor, MonoidHom.comp_apply, MonoidHom.comp_apply, hunit_red]
    rw [← hy₁, ← hy₂] at ht1
    change tameProj p (n + 1) (teichLift p (n + 1) δ₁ * (H.unit y₁).unit) =
      tameProj p (n + 1) (teichLift p (n + 1) δ₂ * (H.unit y₂).unit) at ht1
    simpa only [map_mul, tameProj_teichLift, tameProj_coord, mul_one] using ht1
  subst hδ_eq
  have hy_lower : (y₁.val : ZMod (p ^ n)) = (y₂.val : ZMod (p ^ n)) := by
    have hr : reduce p c (Nat.le_succ n) u₀ =
        reduce p c (Nat.le_succ n) (u₀ + ↑(m / p)) := hred_eq
    rw [hv₀_val, hu₀_val] at hr
    change HeckeTrace.down p (c + n) (t_fn δ₁ * coord g c y₁) =
      HeckeTrace.down p (c + n) (t_fn δ₁ * coord g c y₂) at hr
    rw [map_mul, map_mul, teichLift_down p n δ₁] at hr
    have hcoord_eq : HeckeTrace.down p (c + n) (coord g c y₁) =
        HeckeTrace.down p (c + n) (coord g c y₂) :=
      (teichLift p n δ₁).isUnit.mul_left_cancel hr
    rw [HeckeTrace.chart_down H, HeckeTrace.chart_down H] at hcoord_eq
    have hd_eq : HeckeTrace.down p n y₁ = HeckeTrace.down p n y₂ := H.inj n hcoord_eq
    rwa [HeckeTrace.down_val, HeckeTrace.down_val] at hd_eq
  have hfib_eq : generalTameTable p (coeffs f) (kappa N) w η_ℂ N (n + 1) y₁ =
      generalTameTable p (coeffs f) (kappa N) w η_ℂ N (n + 1) y₂ :=
    fibre_const (generalTameTable p (coeffs f) (kappa N) w η_ℂ N (n + 1)) hall_zero hy_lower
  have hcov : ∀ (δ₀ : TameDelta p) (y : ZMod (p ^ (n + 1))),
      F_raw (t_fn δ₀ * coord g c y) =
        ((η_ℂ δ₀⁻¹ : ℂˣ) : ℂ) * generalTameTable p (coeffs f) (kappa N) w η_ℂ N (n + 1) y := by
    intro δ₀ y
    dsimp [F_raw, generalTameTable]
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulRight δ₀) _ _ fun δ ↦ ?_
    dsimp [Equiv.mulRight, t_fn]
    have hmul_t : ((teichLift p (n + 1) δ : (ZMod m)ˣ) : ZMod m) *
        (((teichLift p (n + 1) δ₀ : (ZMod m)ˣ) : ZMod m) * coord g c y) =
        ((teichLift p (n + 1) (δ * δ₀) : (ZMod m)ˣ) : ZMod m) * coord g c y := by
      rw [map_mul, Units.val_mul, mul_assoc]
    have hδ_cancel : δ₀⁻¹ * (δ * δ₀) = δ := by
      rw [mul_comm δ δ₀, inv_mul_cancel_left]
    have hmul_η : ((η_ℂ δ : ℂˣ) : ℂ) =
        ((η_ℂ δ₀⁻¹ : ℂˣ) : ℂ) * ((η_ℂ (δ * δ₀) : ℂˣ) : ℂ) := by
      rw [← Units.val_mul, ← map_mul η_ℂ, hδ_cancel]
    rw [hmul_t, hmul_η, mul_assoc]
    rfl
  apply hraw_ne
  rw [hv₀_val, hu₀_val, hcov δ₁ y₂, hcov δ₁ y₁, hfib_eq]

lemma trace_zero_both_nonzero {p : ℕ} [Fact p.Prime] {F : PeriodLift.Table p ℂ}
    {ι : ℂ →+* ℂ_[p]} {d : ℂ_[p]} (hd : d ≠ 0) {U : PeriodLift.Pair p}
    (hdata : PeriodLift.Data F ι d 0 U)
    (hfreq : ∀ j : ℕ, ∃ n : ℕ, (n + 1) % 2 = j % 2 ∧
      ∃ v : ZMod (p ^ (n + 1)), IsUnit v ∧ dft (F (n + 1)) v ≠ 0) :
    U.1 ≠ 0 ∧ U.2 ≠ 0 := by
  have hrow_even : U.2 = 0 → ∀ k : ℕ, BoundedKernel.row p (0 : BoundedKernel.O p) U (2 * k) = 0 := by
    intro hU2 k
    induction k with
    | zero => simp [BoundedKernel.row, SignedReciprocity.walk, hU2]
    | succ k ih =>
      rw [show 2 * (k + 1) = 2 * k + 2 by omega, BoundedKernel.row_step, ih]
      simp
  have hrow_odd : U.1 = 0 →
      ∀ k : ℕ, BoundedKernel.row p (0 : BoundedKernel.O p) U (2 * k + 1) = 0 := by
    intro hU1 k
    induction k with
    | zero => simp [BoundedKernel.row, SignedReciprocity.walk, hU1]
    | succ k ih =>
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, BoundedKernel.row_step, ih]
      simp
  constructor
  · intro hU1
    obtain ⟨n, hpar, v, hv, hne⟩ := hfreq 1
    have hodd : n + 1 = 2 * ((n + 1) / 2) + 1 := by omega
    have hr0 : BoundedKernel.row p (0 : BoundedKernel.O p) U (n + 1) = 0 := by
      rw [hodd]; exact hrow_odd hU1 _
    have hev := hdata n v hv
    rw [Int.cast_zero, hr0] at hev
    have hs := SignedReciprocity.root_small
      (((root_char v hv).map_of_injective ι.injective).pow_eq_one)
    have hzero : BoundedKernel.valueO (ι (stdAddChar v)) 0 = 0 :=
      map_zero (BoundedKernel.evaluateO _ hs)
    rw [hzero] at hev
    exact mul_ne_zero hd ((map_ne_zero ι).mpr hne) hev.symm
  · intro hU2
    obtain ⟨n, hpar, v, hv, hne⟩ := hfreq 0
    have heven : n + 1 = 2 * ((n + 1) / 2) := by omega
    have hr0 : BoundedKernel.row p (0 : BoundedKernel.O p) U (n + 1) = 0 := by
      rw [heven]; exact hrow_even hU2 _
    have hev := hdata n v hv
    rw [Int.cast_zero, hr0] at hev
    have hs := SignedReciprocity.root_small
      (((root_char v hv).map_of_injective ι.injective).pow_eq_one)
    have hzero : BoundedKernel.valueO (ι (stdAddChar v)) 0 = 0 :=
      map_zero (BoundedKernel.evaluateO _ hs)
    rw [hzero] at hev
    exact mul_ne_zero hd ((map_ne_zero ι).mpr hne) hev.symm

lemma generalTameTable_eq_cuspTable_of_two_or_three {p N : ℕ} [Fact p.Prime]
    (hp23 : p = 2 ∨ p = 3) (a : ℕ → ℂ) (κ : ℝ) (w : ℂ)
    (ι : ℂ →+* ℂ_[p]) (η : TameDelta p →* ℤ_[p]ˣ) :
    generalTameTable p a κ w (tameComplexLift ι η) N =
      PeriodLift.cuspTable p a κ w (WeierstrassSigned.tame η) N
        (1 + p ^ sprungCExp p) (sprungCExp p) := by
  have htame_eq : ((tameComplexLift ι η (-1) : ℂˣ) : ℂ) = WeierstrassSigned.tame η := by
    apply ι.injective
    rw [iota_tameComplexLift]
    unfold WeierstrassSigned.tame
    have hsq : η (-1) * η (-1) = 1 := by
      rw [← map_mul, neg_one_mul, neg_neg, map_one]
    have hval_sq : ((η (-1) : ℤ_[p]ˣ) : ℤ_[p]) * ((η (-1) : ℤ_[p]ˣ) : ℤ_[p]) = 1 := by
      rw [← Units.val_mul, hsq, Units.val_one]
    have hsub : (((η (-1) : ℤ_[p]ˣ) : ℤ_[p]) - 1) * (((η (-1) : ℤ_[p]ˣ) : ℤ_[p]) + 1) = 0 := by
      linear_combination hval_sq
    rcases mul_eq_zero.mp hsub with h1 | hneg1
    · have hu1 : η (-1) = 1 := Units.ext (sub_eq_zero.mp h1)
      rw [hu1, ite_eq_left rfl, Units.val_one, map_one]
      rfl
    · have huneg : ((η (-1) : ℤ_[p]ˣ) : ℤ_[p]) = -1 := eq_neg_of_add_eq_zero_left hneg1
      have hne1 : η (-1) ≠ 1 := by
        intro hEq
        have : (-1 : ℤ_[p]) = 1 := by rw [← huneg, hEq, Units.val_one]
        have h20 : (2 : ℤ_[p]) = 0 := by linear_combination -this
        exact (two_ne_zero : (2 : ℤ_[p]) ≠ 0) h20
      rw [ite_eq_right hne1, huneg, map_neg, map_one]
      change SignedReciprocity.includeZ p (-1) = -1
      rw [map_neg, map_one]
  funext n x
  unfold generalTameTable PeriodLift.cuspTable baseValues values parity
  have hne_neg : (-1 : TameDelta p) ≠ 1 := by
    rcases hp23 with rfl | rfl
    · exact (by decide : (-1 : TameDelta 2) ≠ 1)
    · exact (by decide : (-1 : TameDelta 3) ≠ 1)
  have huniv : (Finset.univ : Finset (TameDelta p)) = {1, -1} := by
    rcases hp23 with rfl | rfl
    · exact (by decide : (Finset.univ : Finset (TameDelta 2)) = {1, -1})
    · exact (by decide : (Finset.univ : Finset (TameDelta 3)) = {1, -1})
  rw [huniv, Finset.sum_pair hne_neg.symm, map_one, Units.val_one, one_mul,
    map_one (teichLift p n), Units.val_one, one_mul, teichLift_neg_one,
    Units.val_neg, Units.val_one, neg_one_mul, htame_eq]

/-- **Constant-Term (`X = 0`) Evaluation of `CuspSigned.Interpolation`**:
whenever `F : PeriodLift.Table p ℂ` lies in a finitely generated `ℤ`-submodule of `ℂ` and satisfies
`HeckeTrace.Distribution p (A : ℂ) F` (`(p : ℤ) ∣ A`), the unique bounded pair `V` satisfying
`CuspSigned.Interpolation F ι A V` has `X = 0` values
`(constantCoeff V.1, constantCoeff V.2) = (-ι (∑ x : ZMod (p ^ 1), F 1 x), -ι (F 0 0))`. -/
theorem constantCoeff_cuspSigned_interpolation
    {p : ℕ} [Fact p.Prime] {A : ℤ} (hA : (p : ℤ) ∣ A)
    {F : PeriodLift.Table p ℂ} {S : Set ℂ} (hS : S.Finite)
    (hF : ∀ n x, F n x ∈ Submodule.span ℤ S)
    (hdist : HeckeTrace.Distribution p (A : ℂ) F)
    (ι : ℂ →+* ℂ_[p]) {V : CuspSigned.SeriesPair p}
    (hV : CuspSigned.Interpolation F ι A V) :
    PowerSeries.constantCoeff V.1 = -ι (∑ x : ZMod (p ^ 1), F 1 x) ∧
    PowerSeries.constantCoeff V.2 = -ι (F 0 0) := by
  obtain ⟨k, t, b, hb, ht⟩ := PeriodLift.coordinates (ι := ι) hS hF hdist
  choose W hW using fun j ↦ SignedReciprocity.lift_exists (HeckeTrace.to_queue (hb j))
  let U_j : Fin k → PeriodLift.Pair p := fun j ↦ PeriodLift.extend (-W j)
  have hUj_eval : ∀ (j : Fin k) (n : ℕ) (v : ZMod (p ^ (n + 1))), IsUnit v →
      BoundedKernel.valueO (ι (stdAddChar v))
        (BoundedKernel.row p (A : BoundedKernel.O p) (U_j j) (n + 1)) =
      ∑ x, SignedReciprocity.includeZ p (b j (n + 1) x) * ι (stdAddChar (x * v)) := by
    intro j n v hv
    have hz := (root_char v hv).map_of_injective ι.injective
    have hs := SignedReciprocity.root_small hz.pow_eq_one
    dsimp [U_j]
    rw [PeriodLift.extend_row, PeriodLift.extend_eval, FrickeInterpolation.output_walk, neg_neg]
    obtain ⟨B_q, hBq⟩ := hW j (n + 1)
    have hv' := congrArg (SignedReciprocity.evaluate _ hs) hBq
    rw [map_sub, map_mul, SignedReciprocity.omega, map_sub, map_pow,
      SignedReciprocity.eval_x, map_one, hz.pow_eq_one, sub_self, zero_mul, sub_eq_zero] at hv'
    refine hv'.trans ?_
    change SignedReciprocity.evaluate _ hs (HeckeTrace.groupElement _) = _
    rw [HeckeTrace.groupElement, map_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [map_mul, SignedReciprocity.eval_C, map_pow, SignedReciprocity.eval_x,
      ← map_pow, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_zmod_val]
  obtain ⟨d, hd, u, hu⟩ := PeriodLift.rescale (fun j ↦ ι (t j))
  let U_sum : PeriodLift.Pair p := ∑ j : Fin k, BoundedKernel.mult (u j) (U_j j)
  have hU_data : PeriodLift.Data F ι d A U_sum := by
    intro n v hv
    have hz := (root_char v hv).map_of_injective ι.injective
    have hs := SignedReciprocity.root_small hz.pow_eq_one
    change BoundedKernel.evaluateO _ hs
      (BoundedKernel.row p (A : BoundedKernel.O p) U_sum (n + 1)) = _
    dsimp [U_sum]
    rw [PeriodLift.row_sum, map_sum]
    have he (j : Fin k) :
        BoundedKernel.evaluateO _ hs
          (BoundedKernel.row p (A : BoundedKernel.O p) (U_j j) (n + 1)) =
        ∑ x, SignedReciprocity.includeZ p (b j (n + 1) x) * ι (stdAddChar (x * v)) :=
      hUj_eval j n v hv
    simp only [map_mul, BoundedKernel.eval_CO, hu, he, dft, map_sum, ht,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hV_eq : V = CuspSigned.upPair d U_sum :=
    CuspSigned.unique hA hV ((CuspSigned.iff_data hd).mpr hU_data)
  have homega_zero : ∀ m : ℕ,
      PowerSeries.constantCoeff (SignedReciprocity.omega (R := ℤ_[p]) p m) = 0 := by
    intro m
    simp [SignedReciprocity.omega]
  have hgroup_zero : ∀ (m : ℕ) (g : ZMod (p ^ m) → ℤ_[p]),
      PowerSeries.constantCoeff (HeckeTrace.groupElement g) = ∑ x : ZMod (p ^ m), g x := by
    intro m g
    unfold HeckeTrace.groupElement
    rw [map_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp
  have hWj_1 : ∀ j : Fin k,
      PowerSeries.constantCoeff (W j).1 = ∑ x : ZMod (p ^ 1), b j 1 x := by
    intro j
    obtain ⟨Q, hQ⟩ := hW j 1
    have hc := congrArg PowerSeries.constantCoeff hQ
    rw [map_sub, map_mul, homega_zero 1, zero_mul, sub_eq_zero, hgroup_zero 1] at hc
    simpa [SignedReciprocity.walk] using hc
  have hWj_2 : ∀ j : Fin k,
      PowerSeries.constantCoeff (W j).2 = b j 0 0 := by
    intro j
    obtain ⟨Q, hQ⟩ := hW j 0
    have hc := congrArg PowerSeries.constantCoeff hQ
    rw [map_sub, map_mul, homega_zero 0, zero_mul, sub_eq_zero, hgroup_zero 0] at hc
    have huniv0 : (Finset.univ : Finset (ZMod (p ^ 0))) = {0} := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      have hlt1 : x.val < 1 := lt_of_lt_of_eq x.val_lt (pow_zero p)
      have h0val : (0 : ZMod (p ^ 0)).val = 0 := ZMod.val_zero
      exact ZMod.val_injective _ (by omega : x.val = (0 : ZMod (p ^ 0)).val)
    rw [huniv0, Finset.sum_singleton] at hc
    simpa [SignedReciprocity.walk] using hc
  have hUsum_fst :
      BoundedKernel.inc p (PowerSeries.constantCoeff U_sum.1) =
        -d * ι (∑ x : ZMod (p ^ 1), F 1 x) := by
    have hfst : U_sum.1 = ∑ j : Fin k, PowerSeries.C (u j) * (U_j j).1 := by
      dsimp [U_sum]
      induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
      | empty => rfl
      | @insert a s ha_mem ih =>
        rw [Finset.sum_insert ha_mem, Finset.sum_insert ha_mem, Prod.fst_add, ih]
        rfl
    rw [hfst, map_sum, map_sum]
    have hterm : ∀ j : Fin k,
        BoundedKernel.inc p (PowerSeries.constantCoeff (PowerSeries.C (u j) * (U_j j).1)) =
          -(d * ι (t j) * ∑ x : ZMod (p ^ 1), SignedReciprocity.includeZ p (b j 1 x)) := by
      intro j
      rw [map_mul, PowerSeries.constantCoeff_C, map_mul, hu j]
      dsimp [U_j, PeriodLift.extend]
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        map_neg, PowerSeries.coeff_zero_eq_constantCoeff_apply, hWj_1 j]
      change (d * ι (t j)) *
          BoundedKernel.inc p (BoundedKernel.ofZ p (-(∑ x : ZMod (p ^ 1), b j 1 x))) = _
      rw [map_neg, map_neg, map_sum, map_sum]
      change (d * ι (t j)) * -(∑ x : ZMod (p ^ 1), SignedReciprocity.includeZ p (b j 1 x)) = _
      ring
    simp only [hterm]
    calc (∑ j : Fin k, -(d * ι (t j) * ∑ x : ZMod (p ^ 1), SignedReciprocity.includeZ p (b j 1 x)))
        = ∑ j : Fin k, ∑ x : ZMod (p ^ 1), (-d) * (ι (t j) * SignedReciprocity.includeZ p (b j 1 x)) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun x _ ↦ by ring
      _ = ∑ x : ZMod (p ^ 1), ∑ j : Fin k, (-d) * (ι (t j) * SignedReciprocity.includeZ p (b j 1 x)) :=
          Finset.sum_comm
      _ = -d * ι (∑ x : ZMod (p ^ 1), F 1 x) := by
          rw [map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [ht 1 x, Finset.mul_sum]
  have hUsum_snd :
      BoundedKernel.inc p (PowerSeries.constantCoeff U_sum.2) = -d * ι (F 0 0) := by
    have hsnd : U_sum.2 = ∑ j : Fin k, PowerSeries.C (u j) * (U_j j).2 := by
      dsimp [U_sum]
      induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
      | empty => rfl
      | @insert a s ha_mem ih =>
        rw [Finset.sum_insert ha_mem, Finset.sum_insert ha_mem, Prod.snd_add, ih]
        rfl
    rw [hsnd, map_sum, map_sum]
    have hterm : ∀ j : Fin k,
        BoundedKernel.inc p (PowerSeries.constantCoeff (PowerSeries.C (u j) * (U_j j).2)) =
          -(d * ι (t j) * SignedReciprocity.includeZ p (b j 0 0)) := by
      intro j
      rw [map_mul, PowerSeries.constantCoeff_C, map_mul, hu j]
      dsimp [U_j, PeriodLift.extend]
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        map_neg, PowerSeries.coeff_zero_eq_constantCoeff_apply, hWj_2 j,
        map_neg, map_neg]
      change (d * ι (t j)) * -(SignedReciprocity.includeZ p (b j 0 0)) = _
      ring
    simp only [hterm, ht 0 0]
    rw [Finset.sum_neg_distrib, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hV_eq]
  constructor
  · change PowerSeries.constantCoeff (CuspSigned.lift d U_sum.1) = _
    unfold CuspSigned.lift
    rw [map_mul, PowerSeries.constantCoeff_C,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply (PowerSeries.map _ _),
      PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply, hUsum_fst]
    field_simp [hd]
  · change PowerSeries.constantCoeff (CuspSigned.lift d U_sum.2) = _
    unfold CuspSigned.lift
    rw [map_mul, PowerSeries.constantCoeff_C,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply (PowerSeries.map _ _),
      PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply, hUsum_snd]
    field_simp [hd]


/-- **Explicit-Form Bounded Central Interpolation with `X = 0` Constant-Term Formula**:
refines `general_central_interpolation` for a specific matching Fricke eigenform
`f : FrickeForms.S2 N` (`¬ p ∣ N`), exposing the exact `X = 0` evaluation of `(V.1, V.2)` in terms
of levels `0` and `1` of `generalTameTable`. -/
theorem general_central_interpolation_of_form
    {W : WeierstrassCurve ℚ} [W.IsElliptic] {p N : ℕ} [Fact p.Prime] [NeZero N]
    (hss : HasGoodSupersingularReductionAt W p) (hN : ¬ p ∣ N)
    {w : ℂ} {f : FrickeForms.S2 N}
    (hw : FrickeInterpolation.Sign w) (hf : FrickeForms.Fricke f w)
    (hm : ∀ j : ℕ, j ≠ 0 →
      PowerSeries.coeff j (UpperHalfPlane.qExpansion 1 f) = (W.LFunction j : ℂ))
    (η : TameDelta p →* ℤ_[p]ˣ) (ι : ℂ →+* ℂ_[p])
    {Ω : ℂ} (hΩ : Ω ≠ 0)
    {α β : ℂ_[p]} (hsum : α + β = (apTrace W p : ℂ_[p]))
    (hprod : α * β = (p : ℂ_[p])) (hdiff : α ≠ β) :
    ∃ (V : CuspSigned.SeriesPair p) (hB : CuspSigned.Bounded V),
      V.1 ≠ 0 ∧ V.2 ≠ 0 ∧
      PowerSeries.constantCoeff V.1 =
        -(ι (((tameComplexLift ι η (-1) : ℂˣ) : ℂ) * Ω))⁻¹ *
          ι (∑ x : ZMod (p ^ 1),
            generalTameTable p (coeffs f) (kappa N) w (tameComplexLift ι η) N 1 x) ∧
      PowerSeries.constantCoeff V.2 =
        -(ι (((tameComplexLift ι η (-1) : ℂˣ) : ℂ) * Ω))⁻¹ *
          ι (generalTameTable p (coeffs f) (kappa N) w (tameComplexLift ι η) N 0 0) ∧
      ∀ (n : ℕ) (χ : DirichletCharacter ℂ (p ^ (sprungCExp p + (n + 1)))),
        χ.IsPrimitive → HasTameComponent p (n + 1) ι η χ →
          (∃ L_an : ℂ → ℂ, ContinuesTwistedCurveL W χ L_an) ∧
          ∀ L_an : ℂ → ℂ, ContinuesTwistedCurveL W χ L_an →
            let hs := wildGen_eval_norm_lt_one p n ι χ
            ![TruthMines.SupersingularPadicLTranscendence.evalDiscHom hs (boundedPairFirstDisc hB),
                TruthMines.SupersingularPadicLTranscendence.evalDiscHom hs (boundedPairSecondDisc hB)] ᵥ*
              (TruthMines.SupersingularPadicLTranscendence.sprungLogMatrix ℂ_[p] p (apTrace W p)
                (Fact.out : p.Prime) (padicComplex_norm_p p) hss.2 α β).map
                (TruthMines.SupersingularPadicLTranscendence.evalDiscHom hs) =
            ![(α⁻¹) ^ (n + 1 + sprungCExp p) *
                ι ((((p ^ (sprungCExp p + (n + 1)) : ℕ) : ℂ) /
                  gaussSum χ⁻¹ ZMod.stdAddChar) * (L_an 1 / Ω)),
              (β⁻¹) ^ (n + 1 + sprungCExp p) *
                ι ((((p ^ (sprungCExp p + (n + 1)) : ℕ) : ℂ) /
                  gaussSum χ⁻¹ ZMod.stdAddChar) * (L_an 1 / Ω))] := by
  have hmatch : EulerBounds.Matches W f := fun j hj ↦ by
    rw [hm j hj, WeierstrassSigned.local_product W hj]
  have ha := hmatch.growth
  have hh := hmatch.at_good hss.1
  let η_ℂ := tameComplexLift ι η
  let F := generalTameTable p (coeffs f) (kappa N) w η_ℂ N
  obtain ⟨S, hS_fin, hF_span⟩ := generalTameTable_finite_span hf ha hN η_ℂ
  have hdist := generalTameTable_distribution (w := w) ha hN hh η_ℂ
  obtain ⟨d, hd, U, hU_data⟩ := PeriodLift.lift_table hS_fin hF_span hdist ι
  have hU_ne : U.1 ≠ 0 ∧ U.2 ≠ 0 := by
    by_cases hA0 : apTrace W p = 0
    · rw [hA0] at hU_data
      refine trace_zero_both_nonzero hd hU_data fun j ↦ ?_
      obtain ⟨K, hK⟩ := general_primitive_nonvanishing hf ha hw hN η_ℂ j
      obtain ⟨v, hv, hne⟩ := hK K le_rfl (9 + j + 64 * K) rfl
      exact ⟨9 + j + 64 * K, by omega, v, hv, hne⟩
    · have hp23 : p = 2 ∨ p = 3 := by
        rcases nonzero_supersingular_trace_classification W p hss hA0 with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact Or.inl h1
        · exact Or.inr h1
      have hSmall : FrickeInterpolation.Small p (sprungCExp p) := by
        rcases hp23 with rfl | rfl
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
      have hF_eq : F = PeriodLift.cuspTable p (coeffs f) (kappa N) w
          (WeierstrassSigned.tame η) N (1 + p ^ sprungCExp p) (sprungCExp p) :=
        generalTameTable_eq_cuspTable_of_two_or_three hp23 _ _ _ ι η
      dsimp [F] at hF_eq
      rw [hF_eq] at hU_data
      exact PeriodLift.all_pairs hSmall (general_canonical p) hf ha hw
        (WeierstrassSigned.tame_sign η) hN hss.2 hA0 hd hU_data
  let V_raw : CuspSigned.SeriesPair p := CuspSigned.upPair d U
  have hI_raw : CuspSigned.Interpolation F ι (apTrace W p) V_raw :=
    (CuspSigned.iff_data hd).mpr hU_data
  have hV_raw1 : V_raw.1 ≠ 0 := CuspSigned.lift_ne_zero hd hU_ne.1
  have hV_raw2 : V_raw.2 ≠ 0 := CuspSigned.lift_ne_zero hd hU_ne.2
  obtain ⟨hB_raw, hlog_raw⟩ :=
    (rigid_sprungLogMatrix_bounded_interpolation_iff hss.2 hsum hprod hdiff).mp hI_raw
  let e_C : ℂ := ((η_ℂ (-1) : ℂˣ) : ℂ)
  have he_ne : e_C ≠ 0 := Units.ne_zero _
  let s_scale : ℂ_[p] := (ι (e_C * Ω))⁻¹
  have hs_ne : s_scale ≠ 0 :=
    inv_ne_zero ((map_ne_zero ι).mpr (mul_ne_zero he_ne hΩ))
  let V : CuspSigned.SeriesPair p := (PowerSeries.C s_scale * V_raw.1, PowerSeries.C s_scale * V_raw.2)
  have hB : CuspSigned.Bounded V := by
    obtain ⟨M, hM⟩ := hB_raw
    refine ⟨‖s_scale‖ * M, fun i ↦ ?_⟩
    simp only [V, coeff_C_mul, norm_mul]
    exact ⟨mul_le_mul_of_nonneg_left (hM i).1 (norm_nonneg _),
      mul_le_mul_of_nonneg_left (hM i).2 (norm_nonneg _)⟩
  have hC_ne : (PowerSeries.C s_scale : ℂ_[p]⟦X⟧) ≠ 0 := fun hz ↦
    hs_ne (by simpa using congrArg (PowerSeries.coeff 0) hz)
  obtain ⟨hcc1, hcc2⟩ :=
    constantCoeff_cuspSigned_interpolation hss.2 hS_fin hF_span hdist ι hI_raw
  have hV_cc1 : PowerSeries.constantCoeff V.1 =
      -s_scale * ι (∑ x : ZMod (p ^ 1), F 1 x) := by
    dsimp [V]; rw [map_mul, PowerSeries.constantCoeff_C, hcc1]; ring
  have hV_cc2 : PowerSeries.constantCoeff V.2 = -s_scale * ι (F 0 0) := by
    dsimp [V]; rw [map_mul, PowerSeries.constantCoeff_C, hcc2]; ring
  refine ⟨V, hB, mul_ne_zero hC_ne hV_raw1, mul_ne_zero hC_ne hV_raw2, hV_cc1, hV_cc2, ?_⟩
  intro n χ hχ htame
  have hp : p.Prime := Fact.out
  let _ : NeZero (p ^ (sprungCExp p + (n + 1))) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have htame' := (hasTameComponent_iff_eq_tameComplexLift ι η χ).mp htame
  obtain ⟨v, hv, hmatch_χ⟩ := all_primitive_tame hχ htame'
  have hv_eq : VerticalEquation (coeffs f) (kappa N) w
      (fricke N (p ^ (sprungCExp p + (n + 1)))) :=
    derived f hf (fr_unit hN _)
  have hb_wt : ∀ k : ℕ, weight (coeffs f) k = (W.LFunction (k + 1) : ℂ) := by
    intro k
    rw [weight, coeffs, hm _ (Nat.succ_ne_zero k),
      mul_div_cancel₀ _ (by exact_mod_cast Nat.succ_ne_zero k)]
  have hcont : ContinuesTwistedCurveL W χ (twist (coeffs f) χ⁻¹) :=
    continuation ha (kappa_pos N) hv_eq hχ hb_wt
  refine ⟨⟨twist (coeffs f) χ⁻¹, hcont⟩, fun L_an hL_an ↦ ?_⟩
  have hL1_eq : twist (coeffs f) χ⁻¹ 1 = L_an 1 :=
    Continues.unique hcont hL_an (show (0 : ℝ) < (1 : ℂ).re by simp)
  have hnorm_eq :
      dft (F (n + 1)) v / (e_C * Ω) =
        ((((p ^ (sprungCExp p + (n + 1)) : ℕ) : ℂ) /
          gaussSum χ⁻¹ ZMod.stdAddChar) * (L_an 1 / Ω)) := by
    rw [← hL1_eq]
    exact normalized_tame ha (kappa_pos N) hv_eq hmatch_χ hχ Ω
  intro hs
  have hχg : χ ((1 + p ^ sprungCExp p : ℕ) : ZMod (p ^ (sprungCExp p + (n + 1)))) =
      stdAddChar v := hmatch_χ.2
  have hs_v : ‖ι (stdAddChar v) - 1‖ < 1 :=
    SignedReciprocity.root_small
      (((root_char v hv).map_of_injective ι.injective).pow_eq_one)
  have heval_eq : ∀ g : TruthMines.SupersingularPadicLTranscendence.OpenUnitDiscSeries ℂ_[p],
      TruthMines.SupersingularPadicLTranscendence.evalDiscHom hs g =
        TruthMines.SupersingularPadicLTranscendence.evalDiscHom hs_v g := by
    intro g
    change (∑' k : ℕ, coeff k g.1 * (ι (χ _) - 1) ^ k) =
      ∑' k : ℕ, coeff k g.1 * (ι (stdAddChar v) - 1) ^ k
    rw [hχg]
  have hV_disc1 : boundedPairFirstDisc hB =
      TruthMines.SupersingularPadicLTranscendence.discC s_scale * boundedPairFirstDisc hB_raw := by
    apply Subtype.ext; rfl
  have hV_disc2 : boundedPairSecondDisc hB =
      TruthMines.SupersingularPadicLTranscendence.discC s_scale * boundedPairSecondDisc hB_raw := by
    apply Subtype.ext; rfl
  have hpair_eval1 :
      TruthMines.SupersingularPadicLTranscendence.evalDiscHom hs_v (boundedPairFirstDisc hB_raw) =
        TruthMines.SprungChromaticConjectures.evalDiscHom hs_v (boundedFirstToDisc hB_raw) := rfl
  have hpair_eval2 :
      TruthMines.SupersingularPadicLTranscendence.evalDiscHom hs_v (boundedPairSecondDisc hB_raw) =
        TruthMines.SprungChromaticConjectures.evalDiscHom hs_v (boundedSecondToDisc hB_raw) := rfl
  have hHn_val : ∀ m : ℕ, ∀ r_i c_j : Fin 2,
      (TruthMines.SupersingularPadicLTranscendence.sprungHnDisc (K := ℂ_[p])
          p (apTrace W p) m r_i c_j).1 =
        (TruthMines.SprungChromaticConjectures.sprungHnDisc (K := ℂ_[p])
          p (apTrace W p) m r_i c_j).1 := by
    intro m
    induction m with
    | zero =>
      intro r_i c_j
      fin_cases r_i <;> fin_cases c_j <;> rfl
    | succ m ih =>
      intro r_i c_j
      have hstep : ∀ s_i t_j : Fin 2,
          (TruthMines.SupersingularPadicLTranscendence.sprungStepDisc (K := ℂ_[p])
              p (apTrace W p) m s_i t_j).1 =
            (TruthMines.SprungChromaticConjectures.sprungStepDisc (K := ℂ_[p])
              p (apTrace W p) m s_i t_j).1 := by
        intro s_i t_j
        fin_cases s_i <;> fin_cases t_j <;> rfl
      simp only [TruthMines.SupersingularPadicLTranscendence.sprungHnDisc,
        TruthMines.SprungChromaticConjectures.sprungHnDisc,
        Matrix.mul_apply, Fin.sum_univ_two]
      change (TruthMines.SupersingularPadicLTranscendence.sprungHnDisc (K := ℂ_[p])
          p (apTrace W p) m r_i 0).1 *
          (TruthMines.SupersingularPadicLTranscendence.sprungStepDisc (K := ℂ_[p])
          p (apTrace W p) m 0 c_j).1 +
          (TruthMines.SupersingularPadicLTranscendence.sprungHnDisc (K := ℂ_[p])
          p (apTrace W p) m r_i 1).1 *
          (TruthMines.SupersingularPadicLTranscendence.sprungStepDisc (K := ℂ_[p])
          p (apTrace W p) m 1 c_j).1 =
        (TruthMines.SprungChromaticConjectures.sprungHnDisc (K := ℂ_[p])
          p (apTrace W p) m r_i 0).1 *
          (TruthMines.SprungChromaticConjectures.sprungStepDisc (K := ℂ_[p])
          p (apTrace W p) m 0 c_j).1 +
          (TruthMines.SprungChromaticConjectures.sprungHnDisc (K := ℂ_[p])
          p (apTrace W p) m r_i 1).1 *
          (TruthMines.SprungChromaticConjectures.sprungStepDisc (K := ℂ_[p])
          p (apTrace W p) m 1 c_j).1
      rw [ih, ih, hstep, hstep]
  have hpow_v : (ι (stdAddChar v)) ^ (p ^ (n + 1)) = 1 :=
    ((root_char v hv).map_of_injective ι.injective).pow_eq_one
  have hmat_bridge :
      (TruthMines.SupersingularPadicLTranscendence.sprungLogMatrix ℂ_[p] p (apTrace W p)
          hp (padicComplex_norm_p p) hss.2 α β).map
          (TruthMines.SupersingularPadicLTranscendence.evalDiscHom hs_v) =
        (TruthMines.SprungChromaticConjectures.sprungLogMatrix ℂ_[p] p (apTrace W p)
          hp (padicComplex_norm_p p) hss.2 α β).map
          (TruthMines.SprungChromaticConjectures.evalDiscHom hs_v) := by
    let evS := TruthMines.SupersingularPadicLTranscendence.evalDiscHom hs_v
    let evC := TruthMines.SprungChromaticConjectures.evalDiscHom hs_v
    have hmap_mulS : ∀ M₁ M₂ : Matrix (Fin 2) (Fin 2)
        (TruthMines.SupersingularPadicLTranscendence.OpenUnitDiscSeries ℂ_[p]),
        (M₁ * M₂).map evS = M₁.map evS * M₂.map evS := fun M₁ M₂ ↦ by
      refine Matrix.ext fun i j ↦ ?_; simp [Matrix.mul_apply, Fin.sum_univ_two]
    have hmap_constS : ∀ M : Matrix (Fin 2) (Fin 2) ℂ_[p],
        (M.map (TruthMines.SupersingularPadicLTranscendence.discC (K := ℂ_[p]))).map evS = M := by
      intro M; refine Matrix.ext fun i j ↦ ?_
      simp [evS, TruthMines.SupersingularPadicLTranscendence.evalDiscHom_C]
    have hinter := congrArg (fun M ↦ M.map evS)
      (TruthMines.SupersingularPadicLTranscendence.sprungHn_mul_inv_eq_normLogApprox_mul_ytilde
        (K := ℂ_[p]) hp.ne_zero (apTrace W p) (n + 1))
    unfold TruthMines.SupersingularPadicLTranscendence.normLogApprox at hinter
    rw [hmap_mulS, hmap_mulS, hmap_mulS, hmap_constS, hmap_constS, hmap_constS] at hinter
    have hLHS :
        (TruthMines.SupersingularPadicLTranscendence.sprungLogMatrix ℂ_[p] p (apTrace W p)
            hp (padicComplex_norm_p p) hss.2 α β).map evS =
          (TruthMines.SupersingularPadicLTranscendence.sprungHnDisc (K := ℂ_[p])
              p (apTrace W p) (n + 1)).map evS *
            (TruthMines.SupersingularPadicLTranscendence.sprungConstMatrixInv ℂ_[p]
              p (apTrace W p)) ^ (n + 1) *
            ((TruthMines.SupersingularPadicLTranscendence.sprungConstMatrixInv ℂ_[p]
              p (apTrace W p)) ^ sprungCExp p * !![(1 : ℂ_[p]), 1; -α⁻¹, -β⁻¹]) := by
      unfold TruthMines.SupersingularPadicLTranscendence.sprungLogMatrix
      rw [hmap_mulS, hmap_constS,
        TruthMines.SupersingularPadicLTranscendence.evalDisc_normLogMatrix_of_pow_eq_one
          hp (padicComplex_norm_p p) hss.2 hpow_v hs_v]
      calc ((colHnDisc (K := ℂ_[p]) p (apTrace W p) (n + 1)).map evS *
              (colConstMatrixInv ℂ_[p] p (apTrace W p)) ^ (n + 1)) *
            (TruthMines.SupersingularPadicLTranscendence.sprungYtilde ℂ_[p] (apTrace W p) *
              (TruthMines.SupersingularPadicLTranscendence.sprungConstMatrixInv ℂ_[p]
                p (apTrace W p)) ^ sprungCExp p * !![(1 : ℂ_[p]), 1; -α⁻¹, -β⁻¹])
          = ((colHnDisc (K := ℂ_[p]) p (apTrace W p) (n + 1)).map evS *
              (colConstMatrixInv ℂ_[p] p (apTrace W p)) ^ (n + 1) *
              TruthMines.SupersingularPadicLTranscendence.sprungYtilde ℂ_[p] (apTrace W p)) *
            ((TruthMines.SupersingularPadicLTranscendence.sprungConstMatrixInv ℂ_[p]
                p (apTrace W p)) ^ sprungCExp p * !![(1 : ℂ_[p]), 1; -α⁻¹, -β⁻¹]) := by
              simp only [Matrix.mul_assoc]
        _ = _ := by rw [← hinter]
    have hRHS :
        (TruthMines.SprungChromaticConjectures.sprungLogMatrix ℂ_[p] p (apTrace W p)
            hp (padicComplex_norm_p p) hss.2 α β).map evC =
          (TruthMines.SprungChromaticConjectures.sprungHnDisc (K := ℂ_[p])
              p (apTrace W p) (n + 1)).map evC *
            (TruthMines.SprungChromaticConjectures.sprungConstMatrixInv ℂ_[p]
              p (apTrace W p)) ^ (n + 1) *
            ((TruthMines.SprungChromaticConjectures.sprungConstMatrixInv ℂ_[p]
              p (apTrace W p)) ^ sprungCExp p * !![(1 : ℂ_[p]), 1; -α⁻¹, -β⁻¹]) := by
      unfold TruthMines.SprungChromaticConjectures.sprungLogMatrix
        TruthMines.SprungChromaticConjectures.sprungHMatrix
      have hmap_constC : ∀ M : Matrix (Fin 2) (Fin 2) ℂ_[p],
          (M.map (TruthMines.SprungChromaticConjectures.discC (K := ℂ_[p]))).map evC = M := by
        intro M; refine Matrix.ext fun i j ↦ ?_; simp [evC]
      rw [TruthMines.SprungChromaticConjectures.matrix_map_ringHom_mul evC,
        TruthMines.SprungChromaticConjectures.matrix_map_ringHom_mul evC,
        hmap_constC, hmap_constC,
        TruthMines.SprungChromaticConjectures.evalDisc_sprungH0Matrix_of_pow_eq_one
          hp (padicComplex_norm_p p) hss.2 hpow_v hs_v]
      simp only [Matrix.mul_assoc]
      rfl
    have hHn_ev :
        (TruthMines.SupersingularPadicLTranscendence.sprungHnDisc (K := ℂ_[p])
            p (apTrace W p) (n + 1)).map evS =
          (TruthMines.SprungChromaticConjectures.sprungHnDisc (K := ℂ_[p])
            p (apTrace W p) (n + 1)).map evC := by
      refine Matrix.ext fun r_i c_j ↦ ?_
      change (∑' k : ℕ, coeff k (TruthMines.SupersingularPadicLTranscendence.sprungHnDisc
          (K := ℂ_[p]) p (apTrace W p) (n + 1) r_i c_j).1 * (ι (stdAddChar v) - 1) ^ k) =
        ∑' k : ℕ, coeff k (TruthMines.SprungChromaticConjectures.sprungHnDisc
          (K := ℂ_[p]) p (apTrace W p) (n + 1) r_i c_j).1 * (ι (stdAddChar v) - 1) ^ k
      rw [hHn_val (n + 1) r_i c_j]
    rw [hLHS, hRHS, hHn_ev]
    rfl
  have hraw_v := hlog_raw n v hv
  have hmap_eq :
      (TruthMines.SupersingularPadicLTranscendence.sprungLogMatrix ℂ_[p] p (apTrace W p)
          (Fact.out : p.Prime) (padicComplex_norm_p p) hss.2 α β).map
          (TruthMines.SupersingularPadicLTranscendence.evalDiscHom hs) =
        (TruthMines.SupersingularPadicLTranscendence.sprungLogMatrix ℂ_[p] p (apTrace W p)
          hp (padicComplex_norm_p p) hss.2 α β).map
          (TruthMines.SupersingularPadicLTranscendence.evalDiscHom hs_v) := by
    refine Matrix.ext fun r_i c_j ↦ heval_eq _
  have hev1 :
      TruthMines.SupersingularPadicLTranscendence.evalDiscHom hs (boundedPairFirstDisc hB) =
        s_scale * TruthMines.SprungChromaticConjectures.evalDiscHom hs_v
          (boundedFirstToDisc hB_raw) := by
    rw [heval_eq, hV_disc1, map_mul, TruthMines.SupersingularPadicLTranscendence.evalDiscHom_C,
      hpair_eval1]
  have hev2 :
      TruthMines.SupersingularPadicLTranscendence.evalDiscHom hs (boundedPairSecondDisc hB) =
        s_scale * TruthMines.SprungChromaticConjectures.evalDiscHom hs_v
          (boundedSecondToDisc hB_raw) := by
    rw [heval_eq, hV_disc2, map_mul, TruthMines.SupersingularPadicLTranscendence.evalDiscHom_C,
      hpair_eval2]
  rw [hev1, hev2, hmap_eq, hmat_bridge]
  have hsmul_vec :
      ![s_scale * TruthMines.SprungChromaticConjectures.evalDiscHom hs_v (boundedFirstToDisc hB_raw),
        s_scale * TruthMines.SprungChromaticConjectures.evalDiscHom hs_v (boundedSecondToDisc hB_raw)] =
      s_scale • ![TruthMines.SprungChromaticConjectures.evalDiscHom hs_v (boundedFirstToDisc hB_raw),
        TruthMines.SprungChromaticConjectures.evalDiscHom hs_v (boundedSecondToDisc hB_raw)] := by
    ext j; fin_cases j <;> rfl
  have hc_eq : TruthMines.SprungChromaticConjectures.sprungCExp p = sprungCExp p := rfl
  rw [hc_eq] at hraw_v
  rw [hsmul_vec, Matrix.smul_vecMul, hraw_v, ← hnorm_eq, map_div₀]
  ext j
  fin_cases j
  · change s_scale * ((α⁻¹) ^ (n + 1 + sprungCExp p) * ι (dft (F (n + 1)) v)) =
      (α⁻¹) ^ (n + 1 + sprungCExp p) * (ι (dft (F (n + 1)) v) / ι (e_C * Ω))
    dsimp [s_scale]
    rw [div_eq_mul_inv]
    ring
  · change s_scale * ((β⁻¹) ^ (n + 1 + sprungCExp p) * ι (dft (F (n + 1)) v)) =
      (β⁻¹) ^ (n + 1 + sprungCExp p) * (ι (dft (F (n + 1)) v) / ι (e_C * Ω))
    dsimp [s_scale]
    rw [div_eq_mul_inv]
    ring


/-- **Unified General-Prime Bounded Central Interpolation Theorem**:
for every prime `p`, every modular rational elliptic curve `W / ℚ` with good supersingular
reduction at `p`, every tame character `η : TameDelta p →* ℤ_[p]ˣ`, every embedding
`ι : ℂ →+* ℂ_[p]`, every nonzero period `Ω ∈ ℂ`, and distinct Frobenius roots `α, β ∈ ℂ_[p]`
(`α + β = apTrace W p`, `α * β = p`, `α ≠ β`), there exists a bounded pair `V : SeriesPair p`
with `V.1 ≠ 0` and `V.2 ≠ 0` whose rigid-analytic product with `sprungLogMatrix` interpolates all
primitive twisted Hasse–Weil central values with tame component `η`. -/
theorem general_central_interpolation
    {W : WeierstrassCurve ℚ} [W.IsElliptic] {p : ℕ} [Fact p.Prime]
    (hss : HasGoodSupersingularReductionAt W p)
    (hmod : HasModularFormAwayFrom W p)
    (η : TameDelta p →* ℤ_[p]ˣ) (ι : ℂ →+* ℂ_[p])
    {Ω : ℂ} (hΩ : Ω ≠ 0)
    {α β : ℂ_[p]} (hsum : α + β = (apTrace W p : ℂ_[p]))
    (hprod : α * β = (p : ℂ_[p])) (hdiff : α ≠ β) :
    ∃ (V : CuspSigned.SeriesPair p) (hB : CuspSigned.Bounded V),
      V.1 ≠ 0 ∧ V.2 ≠ 0 ∧
      ∀ (n : ℕ) (χ : DirichletCharacter ℂ (p ^ (sprungCExp p + (n + 1)))),
        χ.IsPrimitive → HasTameComponent p (n + 1) ι η χ →
          (∃ L_an : ℂ → ℂ, ContinuesTwistedCurveL W χ L_an) ∧
          ∀ L_an : ℂ → ℂ, ContinuesTwistedCurveL W χ L_an →
            let hs := wildGen_eval_norm_lt_one p n ι χ
            ![TruthMines.SupersingularPadicLTranscendence.evalDiscHom hs (boundedPairFirstDisc hB),
                TruthMines.SupersingularPadicLTranscendence.evalDiscHom hs (boundedPairSecondDisc hB)] ᵥ*
              (TruthMines.SupersingularPadicLTranscendence.sprungLogMatrix ℂ_[p] p (apTrace W p)
                (Fact.out : p.Prime) (padicComplex_norm_p p) hss.2 α β).map
                (TruthMines.SupersingularPadicLTranscendence.evalDiscHom hs) =
            ![(α⁻¹) ^ (n + 1 + sprungCExp p) *
                ι ((((p ^ (sprungCExp p + (n + 1)) : ℕ) : ℂ) /
                  gaussSum χ⁻¹ ZMod.stdAddChar) * (L_an 1 / Ω)),
              (β⁻¹) ^ (n + 1 + sprungCExp p) *
                ι ((((p ^ (sprungCExp p + (n + 1)) : ℕ) : ℂ) /
                  gaussSum χ⁻¹ ZMod.stdAddChar) * (L_an 1 / Ω))] := by
  obtain ⟨N, hNeZero, hN, w, f, hw, hf, hm⟩ := hmod
  let _ : NeZero N := hNeZero
  obtain ⟨V, hB, h1, h2, _, _, hinterp⟩ :=
    general_central_interpolation_of_form hss hN hw hf hm η ι hΩ hsum hprod hdiff
  exact ⟨V, hB, h1, h2, hinterp⟩

end GeneralPrimeNonvanishingAndCentralInterpolation

end TruthMines.SupersingularPadicLTranscendence

end
