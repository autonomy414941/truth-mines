module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Pairing
public import TruthMines.TwinPrimeParityBarrier.UncoveredBoundaryDischarge

/-!
# Concrete Power-of-2 Subdivided Dyadic Hyperbola Tiling for $H_1 = 2$

This module constructs an **explicit, parameter-free fine-box tiling**
`concreteFineBoxes N` of `typeIIHyperbolaSet (concreteCutoff N) (concreteCutoff N) ⌊N^{27/100}⌋₊ N`
at the certified exponent window `(θ_E, θ_{U₀}, θ_{V₀}, β) = (25/100, 265/1000, 265/1000, 27/100)`
and discharges **every geometric box hypothesis** (`hUV₀`, `hbox_tiling`, `hbox_cover`,
`hbox_mass`, `hbox_fine`, and `(concreteFineBoxes N).Nonempty`) **unconditionally** in Lean 4:

1. **Exact Power-of-2 Cutoffs & Subdivisions**:
   - `concreteCutoff N = 2 ^ ((265 * Nat.log 2 N) / 1000)` (`≍ N^{0.265}`), aligning both Vaughan
     cutoffs `U₀ N = V₀ N = concreteCutoff N` exactly with dyadic shell boundaries so zero
     straddling occurs at `U₀` or `V₀`.
   - `fineSubdivStep N = 2 ^ (18 * Nat.log 2 (Nat.log 2 N + 2))` (`≍ (log N)^{18}`), subdividing
     each dyadic shell `(2^ℓ, 2^{ℓ+1}]` (`ℓ ≥ r`) into `2^r` equal integer sub-intervals of exact
     width `2^{ℓ - r}`:
     - Polylogarithmic ratio bound `U₂ ≤ 2 * fineSubdivStep N * (U₂ - U₁) ≪ (1 + log N)^{18}`
       (`H_dyad = 9`);
     - Logarithmic oscillation `δ_log ≤ C_log / (1 + log N)^{18} ≤ C_log / (1 + log N)^{17}`
       (`A + H_dyad + 7 = 1 + 9 + 7 = 17`), resolving the constant-`C_dyad` vs. `δ_log → 0`
       tension without vacuity;
     - Fiber width `V₂ - V₁ = 2^{ℓ_v - r} ≥ concreteCutoff N / fineSubdivStep N ≥ R_scale 0.25 N`.
2. **Unconditional Nonemptiness (`eventually_concreteFineBoxes_nonempty`)** and **Box-Free Master
   Reduction (`twinPrimeConjecture_of_concrete_dyadic_vaughan_hyperbola`)**:
   Eliminates all quantified box-family parameters `(B, U₁, U₂, V₁, V₂, W₁, W₂)` from the final
   theorem for `TwinPrimeConjecture`.
-/

@[expose] public section

namespace TruthMines.TwinPrimeParityBarrier

/-! ### Part 1: Concrete Power-of-2 Subdivision & Cutoff Definitions -/

/-- Unit binary log-log exponent `Nat.log 2 (Nat.log 2 N + 2)`. -/
def fineSubdivUnitExp (N : ℕ) : ℕ :=
  Nat.log 2 (Nat.log 2 N + 2)

/-- Fine dyadic subdivision exponent `r(N) = 18 * Nat.log 2 (Nat.log 2 N + 2)`. -/
def fineSubdivExp (N : ℕ) : ℕ :=
  18 * fineSubdivUnitExp N

/-- Power-of-2 subdivision count `M(N) = 2^{r(N)} ≍ (log N)^{18}` per dyadic shell. -/
def fineSubdivStep (N : ℕ) : ℕ :=
  2 ^ fineSubdivExp N

/-- Power-of-2 Vaughan cutoff exponent `k₀(N) = ⌊0.265 * Nat.log 2 N⌋`. -/
def concreteCutoffExp (N : ℕ) : ℕ :=
  (265 * Nat.log 2 N) / 1000

/-- Power-of-2 Vaughan cutoff `U₀(N) = V₀(N) = 2^{k₀(N)} ≍ N^{265/1000}`. -/
def concreteCutoff (N : ℕ) : ℕ :=
  2 ^ concreteCutoffExp N

/-- Left endpoint `2^ℓ + i * 2^{ℓ - r}` of the `i`-th subdivided interval in shell `ℓ`. -/
def dyadSubLo (r ℓ i : ℕ) : ℕ :=
  2 ^ ℓ + i * 2 ^ (ℓ - r)

/-- Right endpoint `2^ℓ + (i + 1) * 2^{ℓ - r}` of the `i`-th subdivided interval in shell `ℓ`. -/
def dyadSubHi (r ℓ i : ℕ) : ℕ :=
  2 ^ ℓ + (i + 1) * 2 ^ (ℓ - r)

/-- Canonical `ℕ` encoding of a 2D subdivided cell `(ℓ_u, i_u, ℓ_v, i_v)`. -/
def encodeBoxIdx (ℓ_u i_u ℓ_v i_v : ℕ) : ℕ :=
  Nat.pair (Nat.pair ℓ_u i_u) (Nat.pair ℓ_v i_v)

/-- Canonical `ℕ` decoding of a 2D subdivided cell index `b`. -/
def decodeBoxIdx (b : ℕ) : (ℕ × ℕ) × (ℕ × ℕ) :=
  let p := Nat.unpair b
  (Nat.unpair p.1, Nat.unpair p.2)

@[simp]
theorem decodeBoxIdx_encodeBoxIdx (ℓ_u i_u ℓ_v i_v : ℕ) :
    decodeBoxIdx (encodeBoxIdx ℓ_u i_u ℓ_v i_v) = ((ℓ_u, i_u), (ℓ_v, i_v)) := by
  simp [encodeBoxIdx, decodeBoxIdx]

/-- Concrete box left `u`-endpoint `U₁(N, b)`. -/
def concreteU₁ (N b : ℕ) : ℕ :=
  let q := decodeBoxIdx b
  dyadSubLo (fineSubdivExp N) q.1.1 q.1.2

/-- Concrete box right `u`-endpoint `U₂(N, b)`. -/
def concreteU₂ (N b : ℕ) : ℕ :=
  let q := decodeBoxIdx b
  dyadSubHi (fineSubdivExp N) q.1.1 q.1.2

/-- Concrete box left `v`-endpoint `V₁(N, b)`. -/
def concreteV₁ (N b : ℕ) : ℕ :=
  let q := decodeBoxIdx b
  dyadSubLo (fineSubdivExp N) q.2.1 q.2.2

/-- Concrete box right `v`-endpoint `V₂(N, b)`. -/
def concreteV₂ (N b : ℕ) : ℕ :=
  let q := decodeBoxIdx b
  dyadSubHi (fineSubdivExp N) q.2.1 q.2.2

/-- Lower `v`-strip boundary `(N * M(N)^2) / ((M(N) + 1)^2 * u)` for uncovered upper-hyperbola pairs. -/
def concreteW₁ (N u : ℕ) : ℕ :=
  (N * fineSubdivStep N ^ 2) / ((fineSubdivStep N + 1) ^ 2 * u)

/-- Upper `v`-strip boundary `N / u` for uncovered upper-hyperbola pairs. -/
def concreteW₂ (N u : ℕ) : ℕ :=
  N / u

open Classical in
/-- **Explicit Concrete Fine-Box Family `concreteFineBoxes N`**:
Consists of all subdivided dyadic cells `(ℓ_u, i_u) × (ℓ_v, i_v)` above `concreteCutoffExp N`
that fit completely inside `typeIIHyperbolaSet (concreteCutoff N) (concreteCutoff N) ⌊N^{27/100}⌋₊ N`. -/
noncomputable def concreteFineBoxes (N : ℕ) : Finset ℕ :=
  let shells := Finset.Icc (concreteCutoffExp N) (Nat.log 2 N)
  let subs := Finset.range (fineSubdivStep N)
  let grid :=
    (shells.sigma fun _ => subs.sigma fun _ => shells.sigma fun _ => subs).image
      (fun x => encodeBoxIdx x.1 x.2.1 x.2.2.1 x.2.2.2)
  grid.filter fun b =>
    ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ < (concreteU₁ N b + 1) * (concreteV₁ N b + 1) ∧
      concreteU₂ N b * concreteV₂ N b ≤ N

/-! ### Part 2: 1D Power-of-2 Subdivided Dyadic Cell Algebra & Logarithm Bounds -/

theorem dyadSubLo_le_dyadSubHi (r ℓ i : ℕ) :
    dyadSubLo r ℓ i ≤ dyadSubHi r ℓ i := by
  unfold dyadSubLo dyadSubHi
  have : i * 2 ^ (ℓ - r) ≤ (i + 1) * 2 ^ (ℓ - r) :=
    Nat.mul_le_mul_right _ (by omega)
  omega

theorem dyadSubHi_sub_dyadSubLo (r ℓ i : ℕ) :
    dyadSubHi r ℓ i - dyadSubLo r ℓ i = 2 ^ (ℓ - r) := by
  unfold dyadSubLo dyadSubHi
  set s := 2 ^ (ℓ - r)
  have h : 2 ^ ℓ + (i + 1) * s = (2 ^ ℓ + i * s) + s := by ring
  rw [h, Nat.add_sub_cancel_left]

theorem one_le_dyadSubLo (r ℓ i : ℕ) :
    1 ≤ dyadSubLo r ℓ i := by
  unfold dyadSubLo
  have : 1 ≤ 2 ^ ℓ := Nat.one_le_two_pow
  omega

theorem two_le_dyadSubHi (r ℓ i : ℕ) :
    2 ≤ dyadSubHi r ℓ i := by
  unfold dyadSubHi
  have h1 : 1 ≤ 2 ^ ℓ := Nat.one_le_two_pow
  have h2 : 1 ≤ 2 ^ (ℓ - r) := Nat.one_le_two_pow
  have h3 : 1 ≤ (i + 1) * 2 ^ (ℓ - r) := by nlinarith
  omega

theorem dyadSubHi_le_two_pow_succ {r ℓ i : ℕ} (hr : r ≤ ℓ) (hi : i < 2 ^ r) :
    dyadSubHi r ℓ i ≤ 2 ^ (ℓ + 1) := by
  unfold dyadSubHi
  have hi1 : i + 1 ≤ 2 ^ r := by omega
  have hmul : (i + 1) * 2 ^ (ℓ - r) ≤ 2 ^ ℓ := by
    calc
      (i + 1) * 2 ^ (ℓ - r) ≤ 2 ^ r * 2 ^ (ℓ - r) := Nat.mul_le_mul_right _ hi1
      _ = 2 ^ (r + (ℓ - r)) := (Nat.pow_add 2 r (ℓ - r)).symm
      _ = 2 ^ ℓ := by congr 1; omega
  have htwo : 2 ^ (ℓ + 1) = 2 ^ ℓ + 2 ^ ℓ := by ring
  omega

theorem dyadSubHi_le_two_mul_step {r ℓ i : ℕ} (hr : r ≤ ℓ) (hi : i < 2 ^ r) :
    dyadSubHi r ℓ i ≤ 2 * 2 ^ r * (dyadSubHi r ℓ i - dyadSubLo r ℓ i) := by
  rw [dyadSubHi_sub_dyadSubLo]
  have hpow : 2 * 2 ^ r * 2 ^ (ℓ - r) = 2 ^ (ℓ + 1) := by
    calc
      2 * 2 ^ r * 2 ^ (ℓ - r) = 2 * (2 ^ r * 2 ^ (ℓ - r)) := by ring
      _ = 2 * 2 ^ (r + (ℓ - r)) := by rw [← Nat.pow_add]
      _ = 2 * 2 ^ ℓ := by congr 2; omega
      _ = 2 ^ (ℓ + 1) := by ring
  rw [hpow]
  exact dyadSubHi_le_two_pow_succ hr hi

theorem dyadSubHi_mul_two_pow_le {r ℓ i : ℕ} (hr : r ≤ ℓ) :
    dyadSubHi r ℓ i * 2 ^ r ≤ dyadSubLo r ℓ i * (2 ^ r + 1) := by
  unfold dyadSubLo dyadSubHi
  have hpow : 2 ^ (ℓ - r) * 2 ^ r = 2 ^ ℓ := by
    rw [← Nat.pow_add]
    congr 1; omega
  have h1 : (2 ^ ℓ + (i + 1) * 2 ^ (ℓ - r)) * 2 ^ r =
      (2 ^ ℓ + i * 2 ^ (ℓ - r)) * 2 ^ r + 2 ^ (ℓ - r) * 2 ^ r := by ring
  rw [h1, hpow]
  have h2 : (2 ^ ℓ + i * 2 ^ (ℓ - r)) * (2 ^ r + 1) =
      (2 ^ ℓ + i * 2 ^ (ℓ - r)) * 2 ^ r + (2 ^ ℓ + i * 2 ^ (ℓ - r)) := by ring
  rw [h2]
  omega

/-- Every `x ∈ Ioc (dyadSubLo r ℓ i) (dyadSubHi r ℓ i)` with `r ≤ ℓ` and `i < 2^r` uniquely
recovers `ℓ = Nat.log 2 (x - 1)` and `i = ((x - 1) - 2^ℓ) / 2^{ℓ - r}`. -/
theorem eq_log_and_div_of_mem_dyadSub {r ℓ i x : ℕ}
    (hr : r ≤ ℓ) (hi : i < 2 ^ r)
    (hx : x ∈ Finset.Ioc (dyadSubLo r ℓ i) (dyadSubHi r ℓ i)) :
    ℓ = Nat.log 2 (x - 1) ∧ i = ((x - 1) - 2 ^ ℓ) / 2 ^ (ℓ - r) := by
  rcases Finset.mem_Ioc.mp hx with ⟨hlo, hhi⟩
  have hhi2 : dyadSubHi r ℓ i ≤ 2 ^ (ℓ + 1) := dyadSubHi_le_two_pow_succ hr hi
  have hx_ge1 : 1 ≤ x := lt_of_le_of_lt (Nat.zero_le _) hlo
  have h2l_le : 2 ^ ℓ ≤ x - 1 := by
    unfold dyadSubLo at hlo
    omega
  have hx1_lt : x - 1 < 2 ^ (ℓ + 1) := by omega
  have hℓ_eq : ℓ = Nat.log 2 (x - 1) := by
    apply le_antisymm
    · exact Nat.le_log_of_pow_le (by norm_num) h2l_le
    · have hlt : Nat.log 2 (x - 1) < ℓ + 1 :=
        (Nat.log_lt_iff_lt_pow (by norm_num) (by omega : x - 1 ≠ 0)).mpr hx1_lt
      omega
  refine ⟨hℓ_eq, ?_⟩
  have hstep_pos : 0 < 2 ^ (ℓ - r) := Nat.pos_of_ne_zero (by positivity)
  have hsub_lo : i * 2 ^ (ℓ - r) ≤ (x - 1) - 2 ^ ℓ := by
    unfold dyadSubLo at hlo; omega
  have hsub_hi : (x - 1) - 2 ^ ℓ < (i + 1) * 2 ^ (ℓ - r) := by
    unfold dyadSubHi at hhi; omega
  apply le_antisymm
  · exact (Nat.le_div_iff_mul_le hstep_pos).mpr hsub_lo
  · have hlt : ((x - 1) - 2 ^ ℓ) / 2 ^ (ℓ - r) < i + 1 :=
      (Nat.div_lt_iff_lt_mul hstep_pos).mpr hsub_hi
    omega

/-- Conversely, every integer `x > 2^{k₀}` (with `r ≤ k₀`) and `x ≤ N` falls into the unique
subdivided dyadic cell `ℓ = Nat.log 2 (x - 1) ∈ Icc k₀ (Nat.log 2 N)`,
`i = ((x - 1) - 2^ℓ) / 2^{ℓ - r} < 2^r`, with `2^{k₀} ≤ dyadSubLo r ℓ i`. -/
theorem mem_dyadSub_of_gt_two_pow {r k₀ N x : ℕ}
    (hrk : r ≤ k₀) (hx_gt : 2 ^ k₀ < x) (hx_le : x ≤ N) :
    let ℓ := Nat.log 2 (x - 1)
    let i := ((x - 1) - 2 ^ ℓ) / 2 ^ (ℓ - r)
    ℓ ∈ Finset.Icc k₀ (Nat.log 2 N) ∧
      i < 2 ^ r ∧
      2 ^ k₀ ≤ dyadSubLo r ℓ i ∧
      x ∈ Finset.Ioc (dyadSubLo r ℓ i) (dyadSubHi r ℓ i) := by
  dsimp only
  set ℓ := Nat.log 2 (x - 1)
  set i := ((x - 1) - 2 ^ ℓ) / 2 ^ (ℓ - r)
  have hx1_ge : 2 ^ k₀ ≤ x - 1 := by omega
  have hx1_ne : x - 1 ≠ 0 := by
    have : 1 ≤ 2 ^ k₀ := Nat.one_le_two_pow
    omega
  have hkℓ : k₀ ≤ ℓ := Nat.le_log_of_pow_le (by norm_num) hx1_ge
  have hℓN : ℓ ≤ Nat.log 2 N := Nat.log_mono_right (by omega : x - 1 ≤ N)
  have hrℓ : r ≤ ℓ := hrk.trans hkℓ
  have h2l_le : 2 ^ ℓ ≤ x - 1 := Nat.pow_log_le_self 2 hx1_ne
  have hx1_lt : x - 1 < 2 ^ (ℓ + 1) := Nat.lt_pow_succ_log_self (by norm_num) (x - 1)
  have hstep_pos : 0 < 2 ^ (ℓ - r) := Nat.pos_of_ne_zero (by positivity)
  have hdiff_lt : (x - 1) - 2 ^ ℓ < 2 ^ r * 2 ^ (ℓ - r) := by
    have hpow : 2 ^ r * 2 ^ (ℓ - r) = 2 ^ ℓ := by
      rw [← Nat.pow_add]; congr 1; omega
    have htwo : 2 ^ (ℓ + 1) = 2 ^ ℓ + 2 ^ ℓ := by ring
    omega
  have hi_lt : i < 2 ^ r := (Nat.div_lt_iff_lt_mul hstep_pos).mpr hdiff_lt
  have hlo_ge : 2 ^ k₀ ≤ dyadSubLo r ℓ i := by
    unfold dyadSubLo
    have : 2 ^ k₀ ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by norm_num) hkℓ
    omega
  have himul_le : i * 2 ^ (ℓ - r) ≤ (x - 1) - 2 ^ ℓ := Nat.div_mul_le_self _ _
  have himul_gt : (x - 1) - 2 ^ ℓ < (i + 1) * 2 ^ (ℓ - r) := by
    have hlt_div : ((x - 1) - 2 ^ ℓ) / 2 ^ (ℓ - r) < i + 1 := by omega
    exact (Nat.div_lt_iff_lt_mul hstep_pos).mp hlt_div
  refine ⟨Finset.mem_Icc.mpr ⟨hkℓ, hℓN⟩, hi_lt, hlo_ge, Finset.mem_Ioc.mpr ⟨?_, ?_⟩⟩
  · unfold dyadSubLo; omega
  · unfold dyadSubHi; omega

/-- Elementary rational brackets `2 / 3 ≤ Real.log 2 ≤ 3 / 4` and `1 ≤ Real.log 4`. -/
theorem two_div_three_le_log_two : (2 / 3 : ℝ) ≤ Real.log 2 := by
  have h := half_log_one_add_div_one_sub_ge_cubic (w := (1 / 3 : ℝ)) (by norm_num) (by norm_num)
  have harg : ((1 + (1 / 3 : ℝ)) / (1 - (1 / 3 : ℝ))) = 2 := by norm_num
  rw [harg] at h
  linarith

theorem log_two_le_three_div_four : Real.log 2 ≤ (3 / 4 : ℝ) := by
  have h := log_le_half_sub_inv (t := (2 : ℝ)) (by norm_num)
  norm_num at h
  exact h

theorem one_le_log_four : (1 : ℝ) ≤ Real.log 4 := by
  have h4 : (4 : ℝ) = 2 * 2 := by norm_num
  rw [h4, Real.log_mul (by norm_num) (by norm_num)]
  linarith [two_div_three_le_log_two]

/-- Upper and lower polylogarithmic bounds on `fineSubdivStep N = 2^{18 * Nat.log 2 (Nat.log 2 N + 2)}`. -/
theorem fineSubdivStep_bounds {N : ℕ} (hN : 2 ≤ N) :
    (fineSubdivStep N : ℝ) ≤ (2 : ℝ) ^ 18 * (1 + Real.log (N : ℝ)) ^ 18 ∧
      (1 + Real.log (N : ℝ)) ^ 18 ≤ (3 : ℝ) ^ 18 * (fineSubdivStep N : ℝ) := by
  set L := Nat.log 2 N
  set m := L + 2
  set e := Nat.log 2 m
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
  have h2L_le : 2 ^ L ≤ N := Nat.pow_log_le_self 2 (by omega)
  have hN_lt_2L1 : N < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
  have hL_log : (L : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
    have h := Real.log_le_log (by positivity : (0 : ℝ) < ((2 ^ L : ℕ) : ℝ))
      (by exact_mod_cast h2L_le : ((2 ^ L : ℕ) : ℝ) ≤ (N : ℝ))
    simpa [Nat.cast_pow, Real.log_pow] using h
  have hlog_L1 : Real.log (N : ℝ) ≤ ((L + 1 : ℕ) : ℝ) * Real.log 2 := by
    have h := Real.log_le_log hN_pos
      (by exact_mod_cast hN_lt_2L1.le : (N : ℝ) ≤ ((2 ^ (L + 1) : ℕ) : ℝ))
    simpa [Nat.cast_pow, Real.log_pow] using h
  have h2e_le : 2 ^ e ≤ m := Nat.pow_log_le_self 2 (by omega)
  have hm_lt : m < 2 ^ (e + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
  have hstep_eq : (fineSubdivStep N : ℝ) = ((2 ^ e : ℕ) : ℝ) ^ 18 := by
    unfold fineSubdivStep fineSubdivExp fineSubdivUnitExp
    have hpow : (2 : ℕ) ^ (18 * e) = (2 ^ e) ^ 18 := by rw [mul_comm, Nat.pow_mul]
    exact_mod_cast hpow
  have h2e_upper : ((2 ^ e : ℕ) : ℝ) ≤ 2 * (1 + Real.log (N : ℝ)) := by
    have h1 : ((2 ^ e : ℕ) : ℝ) ≤ (L : ℝ) + 2 := by exact_mod_cast h2e_le
    have h2 : (L : ℝ) ≤ (3 / 2 : ℝ) * Real.log (N : ℝ) := by
      nlinarith [hL_log, two_div_three_le_log_two]
    linarith
  have h2e_lower : 1 + Real.log (N : ℝ) ≤ 3 * ((2 ^ e : ℕ) : ℝ) := by
    have h1 : (L : ℝ) + 2 < 2 * ((2 ^ e : ℕ) : ℝ) := by
      have : (m : ℝ) < ((2 ^ (e + 1) : ℕ) : ℝ) := by exact_mod_cast hm_lt
      have hpow : ((2 ^ (e + 1) : ℕ) : ℝ) = 2 * ((2 ^ e : ℕ) : ℝ) := by push_cast; ring
      have hm_eq : (m : ℝ) = (L : ℝ) + 2 := by dsimp [m]; push_cast; ring
      linarith
    have h2 : Real.log (N : ℝ) ≤ (3 / 4 : ℝ) * ((L : ℝ) + 1) := by
      have hcast : ((L + 1 : ℕ) : ℝ) = (L : ℝ) + 1 := by push_cast; ring
      rw [hcast] at hlog_L1
      nlinarith [hlog_L1, log_two_le_three_div_four]
    have hL_nn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
    linarith
  rw [hstep_eq]
  constructor
  · calc
      ((2 ^ e : ℕ) : ℝ) ^ 18 ≤ (2 * (1 + Real.log (N : ℝ))) ^ 18 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) h2e_upper 18
      _ = (2 : ℝ) ^ 18 * (1 + Real.log (N : ℝ)) ^ 18 := mul_pow _ _ _
  · calc
      (1 + Real.log (N : ℝ)) ^ 18 ≤ (3 * ((2 ^ e : ℕ) : ℝ)) ^ 18 :=
        pow_le_pow_left₀ (by linarith) h2e_lower 18
      _ = (3 : ℝ) ^ 18 * ((2 ^ e : ℕ) : ℝ) ^ 18 := mul_pow _ _ _

/-! ### Part 3: Unconditional Bounds on `concreteCutoff N` and `fineSubdivExp N` -/

/-- Exact power-law brackets `(1 / 4) * N^{265/1000} ≤ concreteCutoff N ≤ N^{265/1000}` for all `N ≥ 1`. -/
theorem concreteCutoff_bounds {N : ℕ} (hN : 1 ≤ N) :
    1 ≤ concreteCutoff N ∧
      (concreteCutoff N : ℝ) ≤ (N : ℝ) ^ (265 / 1000 : ℝ) ∧
      (1 / 4 : ℝ) * (N : ℝ) ^ (265 / 1000 : ℝ) ≤ (concreteCutoff N : ℝ) := by
  set L := Nat.log 2 N
  set k₀ := (265 * L) / 1000
  have h1 : 1 ≤ concreteCutoff N := Nat.one_le_two_pow
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have h2L_le : 2 ^ L ≤ N := Nat.pow_log_le_self 2 (by omega)
  have hN_lt_2L1 : N < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
  have hk_mul : 1000 * k₀ ≤ 265 * L := Nat.mul_div_le (265 * L) 1000
  have hk_gt : 265 * L < 1000 * (k₀ + 1) := by
    have hmod := Nat.div_add_mod (265 * L) 1000
    have hlt := Nat.mod_lt (265 * L) (by norm_num : 0 < 1000)
    change 265 * L < 1000 * ((265 * L) / 1000 + 1)
    omega
  have hlog2_pos : 0 < Real.log 2 := lt_of_lt_of_le (by norm_num) two_div_three_le_log_two
  have hcut_cast : (concreteCutoff N : ℝ) = (2 : ℝ) ^ k₀ := by
    unfold concreteCutoff concreteCutoffExp
    exact_mod_cast rfl
  have hcut_pos : 0 < (concreteCutoff N : ℝ) := by positivity
  refine ⟨h1, ?_, ?_⟩
  · have hL_log : (L : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
      have h := Real.log_le_log (by positivity : (0 : ℝ) < ((2 ^ L : ℕ) : ℝ))
        (by exact_mod_cast h2L_le : ((2 ^ L : ℕ) : ℝ) ≤ (N : ℝ))
      simpa [Nat.cast_pow, Real.log_pow] using h
    have hk_real : (k₀ : ℝ) ≤ (265 / 1000 : ℝ) * (L : ℝ) := by
      have : (1000 : ℝ) * (k₀ : ℝ) ≤ (265 : ℝ) * (L : ℝ) := by exact_mod_cast hk_mul
      linarith
    have hlog_le : Real.log (concreteCutoff N : ℝ) ≤ Real.log ((N : ℝ) ^ (265 / 1000 : ℝ)) := by
      rw [hcut_cast, Real.log_pow, Real.log_rpow hN_pos]
      nlinarith
    rw [← Real.exp_log hcut_pos, ← Real.exp_log (Real.rpow_pos_of_pos hN_pos _)]
    exact Real.exp_le_exp.mpr hlog_le
  · have hlog_L1 : Real.log (N : ℝ) ≤ ((L : ℝ) + 1) * Real.log 2 := by
      have h := Real.log_le_log hN_pos
        (by exact_mod_cast hN_lt_2L1.le : (N : ℝ) ≤ ((2 ^ (L + 1) : ℕ) : ℝ))
      have hcast : ((2 ^ (L + 1) : ℕ) : ℝ) = (2 : ℝ) ^ (L + 1) := by exact_mod_cast rfl
      rw [hcast, Real.log_pow] at h
      have hL1 : ((L + 1 : ℕ) : ℝ) = (L : ℝ) + 1 := by push_cast; ring
      rw [hL1] at h
      exact h
    have hk_real2 : (265 / 1000 : ℝ) * ((L : ℝ) + 1) ≤ (k₀ : ℝ) + 2 := by
      have : (265 : ℝ) * (L : ℝ) < (1000 : ℝ) * ((k₀ : ℝ) + 1) := by exact_mod_cast hk_gt
      linarith
    have h4cut : 4 * (concreteCutoff N : ℝ) = (2 : ℝ) ^ (k₀ + 2) := by
      rw [hcut_cast]; ring
    have hlog_le :
        Real.log ((N : ℝ) ^ (265 / 1000 : ℝ)) ≤ Real.log (4 * (concreteCutoff N : ℝ)) := by
      rw [Real.log_rpow hN_pos, h4cut, Real.log_pow]
      have hk2 : ((k₀ + 2 : ℕ) : ℝ) = (k₀ : ℝ) + 2 := by push_cast; ring
      rw [hk2]
      nlinarith
    have hrpow_le : (N : ℝ) ^ (265 / 1000 : ℝ) ≤ 4 * (concreteCutoff N : ℝ) := by
      rw [← Real.exp_log (Real.rpow_pos_of_pos hN_pos _),
        ← Real.exp_log (by positivity : 0 < 4 * (concreteCutoff N : ℝ))]
      exact Real.exp_le_exp.mpr hlog_le
    linarith

/-- Unconditional verification of `hUV₀` for `U₀ = V₀ = concreteCutoff`. -/
theorem eventually_concreteCutoff_UV₀ :
    ∀ᶠ N : ℕ in Filter.atTop,
      1 ≤ concreteCutoff N ∧
      concreteCutoff N ≤ ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ ∧
      1 ≤ concreteCutoff N ∧
      concreteCutoff N ≤ ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ ∧
      ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ < (concreteCutoff N + 1) * (concreteCutoff N + 1) ∧
      (1 / 4 : ℝ) * (N : ℝ) ^ (265 / 1000 : ℝ) ≤ (concreteCutoff N : ℝ) := by
  have hrpow : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (26 / 100 : ℝ))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 26 / 100)).comp tendsto_natCast_atTop_atTop
  filter_upwards [Filter.eventually_ge_atTop 2, hrpow.eventually_gt_atTop 16] with N hN2 hN26
  have hN1 : 1 ≤ N := by omega
  rcases concreteCutoff_bounds hN1 with ⟨hpos, hhi, hlo⟩
  have hN1_r : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hle_D : concreteCutoff N ≤ ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ := by
    refine Nat.le_floor ?_
    exact hhi.trans (Real.rpow_le_rpow_of_exponent_le hN1_r (by norm_num))
  have hgt_D : ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ < (concreteCutoff N + 1) * (concreteCutoff N + 1) := by
    have hfl : (⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ : ℝ) ≤ (N : ℝ) ^ (27 / 100 : ℝ) :=
      Nat.floor_le (Real.rpow_nonneg hN_pos.le _)
    have hsq : (1 / 16 : ℝ) * (N : ℝ) ^ (53 / 100 : ℝ) ≤ (concreteCutoff N : ℝ) ^ 2 := by
      have h1 : ((1 / 4 : ℝ) * (N : ℝ) ^ (265 / 1000 : ℝ)) ^ 2 ≤ (concreteCutoff N : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hlo 2
      have h2 : ((1 / 4 : ℝ) * (N : ℝ) ^ (265 / 1000 : ℝ)) ^ 2 =
          (1 / 16 : ℝ) * (N : ℝ) ^ (53 / 100 : ℝ) := by
        rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (265 / 1000 : ℝ)) 2,
          ← Real.rpow_mul hN_pos.le]
        norm_num
      linarith
    have hsplit : (N : ℝ) ^ (53 / 100 : ℝ) =
        (N : ℝ) ^ (27 / 100 : ℝ) * (N : ℝ) ^ (26 / 100 : ℝ) := by
      rw [← Real.rpow_add hN_pos]; congr 1; norm_num
    have hN27_pos : 0 < (N : ℝ) ^ (27 / 100 : ℝ) := Real.rpow_pos_of_pos hN_pos _
    have hgt_r : (N : ℝ) ^ (27 / 100 : ℝ) <
        (((concreteCutoff N + 1) * (concreteCutoff N + 1) : ℕ) : ℝ) := by
      have hcast : (((concreteCutoff N + 1) * (concreteCutoff N + 1) : ℕ) : ℝ) =
          ((concreteCutoff N : ℝ) + 1) ^ 2 := by push_cast; ring
      rw [hcast]
      have hstrict : (concreteCutoff N : ℝ) ^ 2 < ((concreteCutoff N : ℝ) + 1) ^ 2 := by
        have : (0 : ℝ) ≤ (concreteCutoff N : ℝ) := Nat.cast_nonneg _
        nlinarith
      have h16 : (N : ℝ) ^ (27 / 100 : ℝ) < (1 / 16 : ℝ) * (N : ℝ) ^ (53 / 100 : ℝ) := by
        rw [hsplit]
        nlinarith
      linarith
    exact_mod_cast (hfl.trans_lt hgt_r)
  exact ⟨hpos, hle_D, hpos, hle_D, hgt_D, hlo⟩

private theorem linear_70_add_1000_le_two_pow :
    ∀ k : ℕ, 70 * (k + 11) + 1000 ≤ 2 ^ (k + 11)
  | 0 => by decide
  | k + 1 => by
      have ih := linear_70_add_1000_le_two_pow k
      have hge : 2048 ≤ 2 ^ (k + 11) := by
        calc (2048 : ℕ) = 2 ^ 11 := by decide
          _ ≤ 2 ^ (k + 11) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hpow : 2 ^ (k + 1 + 11) = 2 ^ (k + 11) + 2 ^ (k + 11) := by ring
      omega

/-- Proof that `fineSubdivExp N ≤ concreteCutoffExp N` eventually (via `log N ≥ 2049`, avoiding
large integer exponentiation literals). -/
theorem eventually_fineSubdivExp_le_concreteCutoffExp :
    ∀ᶠ N : ℕ in Filter.atTop, fineSubdivExp N ≤ concreteCutoffExp N := by
  have hev_log : ∀ᶠ N : ℕ in Filter.atTop, (2049 : ℝ) ≤ Real.log (N : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 2049
  filter_upwards [Filter.eventually_ge_atTop 2, hev_log] with N hN2 hlogN
  unfold fineSubdivExp fineSubdivUnitExp concreteCutoffExp
  set L := Nat.log 2 N
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN_lt : N < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
  have hlog_le : Real.log (N : ℝ) ≤ ((L + 1 : ℕ) : ℝ) * Real.log 2 := by
    have h := Real.log_le_log hN_pos
      (by exact_mod_cast hN_lt.le : (N : ℝ) ≤ ((2 ^ (L + 1) : ℕ) : ℝ))
    simpa [Nat.cast_pow, Real.log_pow] using h
  have hL_real : (2048 : ℝ) ≤ (L : ℝ) := by
    have hcast : ((L + 1 : ℕ) : ℝ) = (L : ℝ) + 1 := by push_cast; ring
    rw [hcast] at hlog_le
    nlinarith [hlogN, hlog_le, log_two_le_three_div_four]
  have hL : 2048 ≤ L := by exact_mod_cast hL_real
  set e := Nat.log 2 (L + 2)
  have h2e : 2 ^ e ≤ L + 2 := Nat.pow_log_le_self 2 (by omega)
  by_cases he : e < 11
  · omega
  · have hexp := linear_70_add_1000_le_two_pow (e - 11)
    have hsub : e - 11 + 11 = e := by omega
    rw [hsub] at hexp
    omega

/-- Unconditional verification that every subdivided shell above `concreteCutoffExp N` has width
`2 ^ (concreteCutoffExp N - fineSubdivExp N) ≥ R_scale (25 / 100) N` eventually. -/
theorem eventually_R_scale_25_le_min_subdiv_width :
    ∀ᶠ N : ℕ in Filter.atTop,
      R_scale (25 / 100) N ≤ 2 ^ (concreteCutoffExp N - fineSubdivExp N) := by
  let η : ℝ := (15 / 1000 : ℝ) / 19
  have hη_pos : 0 < η := by dsimp [η]; norm_num
  have hrpow : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ η) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hη_pos).comp tendsto_natCast_atTop_atTop
  have hev_log1 : ∀ᶠ N : ℕ in Filter.atTop, (1 : ℝ) ≤ Real.log (N : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  filter_upwards [Filter.eventually_ge_atTop 3, hev_log1,
    eventually_fineSubdivExp_le_concreteCutoffExp,
    hrpow.eventually_gt_atTop (4 * (4 : ℝ) ^ 18 * (1 / η) ^ 18)]
    with N hN3 hlog1 hrk hNη
  have hN1 : 1 ≤ N := by omega
  have hN2 : 2 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  rcases concreteCutoff_bounds hN1 with ⟨_, _, hcut_lo⟩
  rcases fineSubdivStep_bounds hN2 with ⟨hstep_hi, _⟩
  have hpow_mul :
      ((2 ^ (concreteCutoffExp N - fineSubdivExp N) : ℕ) : ℝ) * (fineSubdivStep N : ℝ) =
        (concreteCutoff N : ℝ) := by
    unfold fineSubdivStep concreteCutoff
    have hnat :
        2 ^ (concreteCutoffExp N - fineSubdivExp N) * 2 ^ fineSubdivExp N =
          2 ^ concreteCutoffExp N := by
      rw [← Nat.pow_add]; congr 1; omega
    exact_mod_cast hnat
  have h1log_le : 1 + Real.log (N : ℝ) ≤ 2 * ((1 / η) * (N : ℝ) ^ η) := by
    have hexp := Real.add_one_le_exp (η * Real.log (N : ℝ))
    have hr : Real.exp (η * Real.log (N : ℝ)) = (N : ℝ) ^ η := by
      rw [Real.rpow_def_of_pos hN_pos, mul_comm]
    rw [hr] at hexp
    have hlog_le : Real.log (N : ℝ) ≤ (1 / η) * (N : ℝ) ^ η := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hη_pos]; linarith
    linarith
  have hstep_rpow :
      (fineSubdivStep N : ℝ) ≤ (4 : ℝ) ^ 18 * (1 / η) ^ 18 * (N : ℝ) ^ ((18 : ℝ) * η) := by
    have h18 : (1 + Real.log (N : ℝ)) ^ 18 ≤ (2 * ((1 / η) * (N : ℝ) ^ η)) ^ 18 :=
      pow_le_pow_left₀ (by linarith) h1log_le 18
    calc
      (fineSubdivStep N : ℝ) ≤ (2 : ℝ) ^ 18 * (2 * ((1 / η) * (N : ℝ) ^ η)) ^ 18 :=
        hstep_hi.trans (mul_le_mul_of_nonneg_left h18 (by positivity))
      _ = (4 : ℝ) ^ 18 * (1 / η) ^ 18 * ((N : ℝ) ^ η) ^ 18 := by
        rw [mul_pow, mul_pow]; ring
      _ = (4 : ℝ) ^ 18 * (1 / η) ^ 18 * (N : ℝ) ^ ((18 : ℝ) * η) := by
        rw [← Real.rpow_natCast ((N : ℝ) ^ η) 18, ← Real.rpow_mul hN_pos.le]
        congr 2; norm_num
  have hE_rpow : ((R_scale (25 / 100) N : ℕ) : ℝ) ≤ (N : ℝ) ^ (25 / 100 : ℝ) :=
    R_scale_cast_le_rpow (by norm_num) hN1
  have hsplit :
      (N : ℝ) ^ (265 / 1000 : ℝ) =
        (N : ℝ) ^ (25 / 100 : ℝ) * (N : ℝ) ^ ((18 : ℝ) * η) * (N : ℝ) ^ η := by
    rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
    congr 1; dsimp [η]; norm_num
  have hprod_le :
      ((R_scale (25 / 100) N : ℕ) : ℝ) * (fineSubdivStep N : ℝ) ≤ (concreteCutoff N : ℝ) := by
    calc
      ((R_scale (25 / 100) N : ℕ) : ℝ) * (fineSubdivStep N : ℝ)
          ≤ (N : ℝ) ^ (25 / 100 : ℝ) *
              ((4 : ℝ) ^ 18 * (1 / η) ^ 18 * (N : ℝ) ^ ((18 : ℝ) * η)) :=
            mul_le_mul hE_rpow hstep_rpow (Nat.cast_nonneg _) (by positivity)
      _ = ((N : ℝ) ^ (25 / 100 : ℝ) * (N : ℝ) ^ ((18 : ℝ) * η)) *
            ((4 : ℝ) ^ 18 * (1 / η) ^ 18) := by ring
      _ ≤ ((N : ℝ) ^ (25 / 100 : ℝ) * (N : ℝ) ^ ((18 : ℝ) * η)) *
            ((1 / 4 : ℝ) * (N : ℝ) ^ η) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          linarith
      _ = (1 / 4 : ℝ) * (N : ℝ) ^ (265 / 1000 : ℝ) := by rw [hsplit]; ring
      _ ≤ (concreteCutoff N : ℝ) := hcut_lo
  rw [← hpow_mul] at hprod_le
  have hstep_pos : (0 : ℝ) < (fineSubdivStep N : ℝ) := by
    unfold fineSubdivStep; positivity
  have hcast_le :
      ((R_scale (25 / 100) N : ℕ) : ℝ) ≤
        ((2 ^ (concreteCutoffExp N - fineSubdivExp N) : ℕ) : ℝ) :=
    le_of_mul_le_mul_right hprod_le hstep_pos
  exact_mod_cast hcast_le

/-! ### Part 4: Unconditional Tiling, Mass, Coverage, Nonemptiness & Fine-Box Proofs -/

open Classical in
theorem mem_concreteFineBoxes_unpack {N b : ℕ} (hb : b ∈ concreteFineBoxes N) :
    ∃ ℓ_u i_u ℓ_v i_v : ℕ,
      b = encodeBoxIdx ℓ_u i_u ℓ_v i_v ∧
      ℓ_u ∈ Finset.Icc (concreteCutoffExp N) (Nat.log 2 N) ∧
      i_u < fineSubdivStep N ∧
      ℓ_v ∈ Finset.Icc (concreteCutoffExp N) (Nat.log 2 N) ∧
      i_v < fineSubdivStep N ∧
      ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ < (concreteU₁ N b + 1) * (concreteV₁ N b + 1) ∧
      concreteU₂ N b * concreteV₂ N b ≤ N := by
  unfold concreteFineBoxes at hb
  rcases Finset.mem_filter.mp hb with ⟨hgrid, hlo, hhi⟩
  rcases Finset.mem_image.mp hgrid with ⟨⟨ℓ_u, i_u, ℓ_v, i_v⟩, hsig, hbeq⟩
  rcases Finset.mem_sigma.mp hsig with ⟨hℓu, hsig2⟩
  rcases Finset.mem_sigma.mp hsig2 with ⟨hiu, hsig3⟩
  rcases Finset.mem_sigma.mp hsig3 with ⟨hℓv, hiv⟩
  refine ⟨ℓ_u, i_u, ℓ_v, i_v, hbeq.symm, hℓu, Finset.mem_range.mp hiu,
    hℓv, Finset.mem_range.mp hiv, hlo, hhi⟩

open Classical in
/-- Unconditional verification of `hbox_tiling` (subset inclusion and pairwise disjointness)
for `concreteFineBoxes N`. -/
theorem eventually_concreteFineBoxes_tiling :
    ∀ᶠ N : ℕ in Filter.atTop,
      (∀ b ∈ concreteFineBoxes N,
        typeIIBox (concreteU₁ N) (concreteU₂ N) (concreteV₁ N) (concreteV₂ N) b ⊆
          typeIIHyperbolaSet (concreteCutoff N) (concreteCutoff N)
            ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N) ∧
      Set.PairwiseDisjoint (concreteFineBoxes N : Set ℕ)
        (typeIIBox (concreteU₁ N) (concreteU₂ N) (concreteV₁ N) (concreteV₂ N)) := by
  filter_upwards [eventually_fineSubdivExp_le_concreteCutoffExp] with N hrk
  constructor
  · intro b hb uv huv
    rcases mem_concreteFineBoxes_unpack hb with
      ⟨ℓ_u, i_u, ℓ_v, i_v, hbeq, hℓu, _, hℓv, _, hD_lt, hUV_le⟩
    unfold typeIIBox at huv
    rcases Finset.mem_product.mp huv with ⟨hu_mem, hv_mem⟩
    rcases Finset.mem_Ioc.mp hu_mem with ⟨hu_gt, hu_le⟩
    rcases Finset.mem_Ioc.mp hv_mem with ⟨hv_gt, hv_le⟩
    have hU₁_ge : concreteCutoff N ≤ concreteU₁ N b := by
      rw [hbeq]; unfold concreteU₁ dyadSubLo concreteCutoff
      simp only [decodeBoxIdx_encodeBoxIdx]
      have : 2 ^ concreteCutoffExp N ≤ 2 ^ ℓ_u :=
        Nat.pow_le_pow_right (by norm_num) (Finset.mem_Icc.mp hℓu).1
      omega
    have hV₁_ge : concreteCutoff N ≤ concreteV₁ N b := by
      rw [hbeq]; unfold concreteV₁ dyadSubLo concreteCutoff
      simp only [decodeBoxIdx_encodeBoxIdx]
      have : 2 ^ concreteCutoffExp N ≤ 2 ^ ℓ_v :=
        Nat.pow_le_pow_right (by norm_num) (Finset.mem_Icc.mp hℓv).1
      omega
    have hU₂_pos : 1 ≤ concreteU₂ N b := lt_of_le_of_lt (Nat.zero_le _) (hu_gt.trans_le hu_le)
    have hV₂_pos : 1 ≤ concreteV₂ N b := lt_of_le_of_lt (Nat.zero_le _) (hv_gt.trans_le hv_le)
    have hU₂_leN : concreteU₂ N b ≤ N := (Nat.le_mul_of_pos_right _ hV₂_pos).trans hUV_le
    have hV₂_leN : concreteV₂ N b ≤ N := (Nat.le_mul_of_pos_left _ hU₂_pos).trans hUV_le
    unfold typeIIHyperbolaSet
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_, ?_⟩
    · exact Finset.mem_Ioc.mpr ⟨lt_of_le_of_lt hU₁_ge hu_gt, hu_le.trans hU₂_leN⟩
    · exact Finset.mem_Ioc.mpr ⟨lt_of_le_of_lt hV₁_ge hv_gt, hv_le.trans hV₂_leN⟩
    · have : (concreteU₁ N b + 1) * (concreteV₁ N b + 1) ≤ uv.1 * uv.2 :=
        Nat.mul_le_mul hu_gt hv_gt
      omega
    · exact (Nat.mul_le_mul hu_le hv_le).trans hUV_le
  · intro b₁ hb₁ b₂ hb₂ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro uv huv₁ huv₂
    rcases mem_concreteFineBoxes_unpack hb₁ with
      ⟨ℓ_u₁, i_u₁, ℓ_v₁, i_v₁, hbeq₁, hℓu₁, hiu₁, hℓv₁, hiv₁, _, _⟩
    rcases mem_concreteFineBoxes_unpack hb₂ with
      ⟨ℓ_u₂, i_u₂, ℓ_v₂, i_v₂, hbeq₂, hℓu₂, hiu₂, hℓv₂, hiv₂, _, _⟩
    unfold typeIIBox at huv₁ huv₂
    rcases Finset.mem_product.mp huv₁ with ⟨hu₁, hv₁⟩
    rcases Finset.mem_product.mp huv₂ with ⟨hu₂, hv₂⟩
    rw [hbeq₁] at hu₁ hv₁
    rw [hbeq₂] at hu₂ hv₂
    unfold concreteU₁ concreteU₂ at hu₁ hu₂
    unfold concreteV₁ concreteV₂ at hv₁ hv₂
    rw [decodeBoxIdx_encodeBoxIdx] at hu₁ hv₁ hu₂ hv₂
    have hru₁ : fineSubdivExp N ≤ ℓ_u₁ := hrk.trans (Finset.mem_Icc.mp hℓu₁).1
    have hru₂ : fineSubdivExp N ≤ ℓ_u₂ := hrk.trans (Finset.mem_Icc.mp hℓu₂).1
    have hrv₁ : fineSubdivExp N ≤ ℓ_v₁ := hrk.trans (Finset.mem_Icc.mp hℓv₁).1
    have hrv₂ : fineSubdivExp N ≤ ℓ_v₂ := hrk.trans (Finset.mem_Icc.mp hℓv₂).1
    unfold fineSubdivStep at hiu₁ hiu₂ hiv₁ hiv₂
    have h1 := eq_log_and_div_of_mem_dyadSub hru₁ hiu₁ hu₁
    have h2 := eq_log_and_div_of_mem_dyadSub hru₂ hiu₂ hu₂
    have h3 := eq_log_and_div_of_mem_dyadSub hrv₁ hiv₁ hv₁
    have h4 := eq_log_and_div_of_mem_dyadSub hrv₂ hiv₂ hv₂
    have hlu : ℓ_u₁ = ℓ_u₂ := h1.1.trans h2.1.symm
    subst hlu
    have hiu : i_u₁ = i_u₂ := h1.2.trans h2.2.symm
    subst hiu
    have hlv : ℓ_v₁ = ℓ_v₂ := h3.1.trans h4.1.symm
    subst hlv
    have hiv : i_v₁ = i_v₂ := h3.2.trans h4.2.symm
    subst hiv
    exact hne (hbeq₁.trans hbeq₂.symm)

open Classical in
/-- Unconditional verification of `hbox_mass` (`A = 1, C_box = 1`) for `concreteFineBoxes N`. -/
theorem eventually_concreteFineBoxes_mass :
    ∀ᶠ N : ℕ in Filter.atTop,
      (∑ b ∈ concreteFineBoxes N,
        ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
          ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) ≤
        (1 : ℝ) * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 1 := by
  filter_upwards [Filter.eventually_ge_atTop 2, eventually_concreteFineBoxes_tiling]
    with N hN2 ⟨hsub, hdisj⟩
  have hN1 : 1 ≤ N := by omega
  have hcard_box : ∀ b ∈ concreteFineBoxes N,
      ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
        ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) =
        ((typeIIBox (concreteU₁ N) (concreteU₂ N) (concreteV₁ N) (concreteV₂ N) b).card : ℝ) := by
    intro b _
    unfold typeIIBox
    rw [Finset.card_product, Nat.card_Ioc, Nat.card_Ioc]
    push_cast; ring
  rw [Finset.sum_congr rfl hcard_box, ← Nat.cast_sum,
    ← Finset.card_biUnion hdisj]
  have hbi_sub :
      (concreteFineBoxes N).biUnion
        (typeIIBox (concreteU₁ N) (concreteU₂ N) (concreteV₁ N) (concreteV₂ N)) ⊆
        (((Finset.Icc 1 N).sigma (fun u => Finset.Icc 1 (N / u))).image
          (fun x => (x.1, x.2))) := by
    intro uv huv
    have hmem := (Finset.biUnion_subset.mpr hsub) huv
    unfold typeIIHyperbolaSet at hmem
    rcases Finset.mem_filter.mp hmem with ⟨hprod, _, hmul_le⟩
    rcases Finset.mem_product.mp hprod with ⟨hu, hv⟩
    rcases Finset.mem_Ioc.mp hu with ⟨hu_gt, hu_le⟩
    rcases Finset.mem_Ioc.mp hv with ⟨hv_gt, _⟩
    have hu1 : 1 ≤ uv.1 := by omega
    have hv1 : 1 ≤ uv.2 := by omega
    have hv_div : uv.2 ≤ N / uv.1 :=
      (Nat.le_div_iff_mul_le (by omega : 0 < uv.1)).mpr (by rw [mul_comm]; exact hmul_le)
    refine Finset.mem_image.mpr ⟨⟨uv.1, uv.2⟩, ?_, rfl⟩
    exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hu1, hu_le⟩, Finset.mem_Icc.mpr ⟨hv1, hv_div⟩⟩
  have hcard_le_nat :
      ((concreteFineBoxes N).biUnion
        (typeIIBox (concreteU₁ N) (concreteU₂ N) (concreteV₁ N) (concreteV₂ N))).card ≤
        ∑ u ∈ Finset.Icc 1 N, (N / u) := by
    calc
      ((concreteFineBoxes N).biUnion
        (typeIIBox (concreteU₁ N) (concreteU₂ N) (concreteV₁ N) (concreteV₂ N))).card
          ≤ (((Finset.Icc 1 N).sigma (fun u => Finset.Icc 1 (N / u))).image
              (fun x => (x.1, x.2))).card := Finset.card_le_card hbi_sub
      _ ≤ ((Finset.Icc 1 N).sigma (fun u => Finset.Icc 1 (N / u))).card := Finset.card_image_le
      _ = ∑ u ∈ Finset.Icc 1 N, (N / u) := by
            rw [Finset.card_sigma]
            refine Finset.sum_congr rfl fun u _ => ?_
            simp
  have hcast_le :
      (((concreteFineBoxes N).biUnion
        (typeIIBox (concreteU₁ N) (concreteU₂ N) (concreteV₁ N) (concreteV₂ N))).card : ℝ) ≤
        ∑ u ∈ Finset.Icc 1 N, ((N / u : ℕ) : ℝ) := by
    exact_mod_cast hcard_le_nat
  calc
    (((concreteFineBoxes N).biUnion
      (typeIIBox (concreteU₁ N) (concreteU₂ N) (concreteV₁ N) (concreteV₂ N))).card : ℝ)
        ≤ ∑ u ∈ Finset.Icc 1 N, (N : ℝ) * (1 / (u : ℝ)) := by
          refine hcast_le.trans (Finset.sum_le_sum fun u hu => ?_)
          have hu_pos : (0 : ℝ) < (u : ℝ) :=
            Nat.cast_pos.mpr (Finset.mem_Icc.mp hu).1
          rw [mul_one_div, le_div_iff₀ hu_pos]
          exact_mod_cast Nat.div_mul_le_self N u
    _ = (N : ℝ) * ∑ u ∈ Finset.Icc 1 N, (1 / (u : ℝ)) := (Finset.mul_sum _ _ _).symm
    _ ≤ (N : ℝ) * (1 + Real.log (N : ℝ)) :=
          mul_le_mul_of_nonneg_left (harmonicSum_Icc_le_one_add_log hN1) (Nat.cast_nonneg _)
    _ = (1 : ℝ) * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 1 := by ring

open Classical in
/-- Unconditional verification of `hbox_cover` (`C_unc = 4 * 3^18`) for `concreteFineBoxes N`. -/
theorem eventually_concreteFineBoxes_cover :
    ∀ᶠ N : ℕ in Filter.atTop,
      (∀ uv ∈ typeIIUncoveredSet (concreteCutoff N) (concreteCutoff N)
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N (concreteFineBoxes N)
          (concreteU₁ N) (concreteU₂ N) (concreteV₁ N) (concreteV₂ N),
        uv.1 ∈ Finset.Ioc (concreteCutoff N) (N / concreteCutoff N) ∧
          uv.2 ∈ Finset.Ioc (concreteW₁ N uv.1) (concreteW₂ N uv.1)) ∧
      (∀ u ∈ Finset.Ioc (concreteCutoff N) (N / concreteCutoff N),
        ((concreteW₂ N u - concreteW₁ N u : ℕ) : ℝ) ≤
          ((4 * (3 : ℝ) ^ 18) / (1 + Real.log (N : ℝ)) ^ 6) * ((N : ℝ) / (u : ℝ))) := by
  filter_upwards [Filter.eventually_ge_atTop 3,
    eventually_fineSubdivExp_le_concreteCutoffExp,
    eventually_concreteCutoff_UV₀] with N hN3 hrk ⟨hcut_pos, _, _, _, hD_lt, _⟩
  have hN2 : 2 ≤ N := by omega
  constructor
  · intro uv huv
    unfold typeIIUncoveredSet at huv
    rcases Finset.mem_sdiff.mp huv with ⟨hmem, hnot_bi⟩
    unfold typeIIHyperbolaSet at hmem
    rcases Finset.mem_filter.mp hmem with ⟨hprod, _, hmul_le⟩
    rcases Finset.mem_product.mp hprod with ⟨hu_mem, hv_mem⟩
    rcases Finset.mem_Ioc.mp hu_mem with ⟨hu_gt, hu_leN⟩
    rcases Finset.mem_Ioc.mp hv_mem with ⟨hv_gt, hv_leN⟩
    have hu_div : uv.1 ≤ N / concreteCutoff N := by
      rw [Nat.le_div_iff_mul_le hcut_pos]
      have : uv.1 * concreteCutoff N ≤ uv.1 * uv.2 := Nat.mul_le_mul_left _ (by omega)
      exact this.trans hmul_le
    have hv_div : uv.2 ≤ concreteW₂ N uv.1 := by
      unfold concreteW₂
      rw [Nat.le_div_iff_mul_le (by omega : 0 < uv.1)]
      rw [mul_comm]; exact hmul_le
    -- Locate the unique 2D subdivided dyadic cell containing `(uv.1, uv.2)`:
    have hcell_u := mem_dyadSub_of_gt_two_pow hrk hu_gt hu_leN
    have hcell_v := mem_dyadSub_of_gt_two_pow hrk hv_gt hv_leN
    set ℓ_u := Nat.log 2 (uv.1 - 1)
    set i_u := ((uv.1 - 1) - 2 ^ ℓ_u) / 2 ^ (ℓ_u - fineSubdivExp N)
    set ℓ_v := Nat.log 2 (uv.2 - 1)
    set i_v := ((uv.2 - 1) - 2 ^ ℓ_v) / 2 ^ (ℓ_v - fineSubdivExp N)
    rcases hcell_u with ⟨hℓu_mem, hiu_lt, hU₁_ge, hu_in⟩
    rcases hcell_v with ⟨hℓv_mem, hiv_lt, hV₁_ge, hv_in⟩
    let b := encodeBoxIdx ℓ_u i_u ℓ_v i_v
    have hb_not : b ∉ concreteFineBoxes N := by
      intro hb_in
      apply hnot_bi
      refine Finset.mem_biUnion.mpr ⟨b, hb_in, ?_⟩
      unfold typeIIBox concreteU₁ concreteU₂ concreteV₁ concreteV₂
      dsimp only [b]
      rw [decodeBoxIdx_encodeBoxIdx]
      exact Finset.mem_product.mpr ⟨hu_in, hv_in⟩
    have hN_lt_U₂V₂ : N < concreteU₂ N b * concreteV₂ N b := by
      by_contra hnot_lt
      have hle_UV : concreteU₂ N b * concreteV₂ N b ≤ N := not_lt.mp hnot_lt
      apply hb_not
      unfold concreteFineBoxes
      refine Finset.mem_filter.mpr ⟨?_, ?_, hle_UV⟩
      · refine Finset.mem_image.mpr ⟨⟨ℓ_u, i_u, ℓ_v, i_v⟩, ?_, rfl⟩
        unfold fineSubdivStep
        exact Finset.mem_sigma.mpr ⟨hℓu_mem, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hiu_lt,
          Finset.mem_sigma.mpr ⟨hℓv_mem, Finset.mem_range.mpr hiv_lt⟩⟩⟩
      · unfold concreteU₁ concreteV₁; dsimp only [b]; rw [decodeBoxIdx_encodeBoxIdx]
        unfold concreteCutoff at hD_lt
        have : (2 ^ concreteCutoffExp N + 1) * (2 ^ concreteCutoffExp N + 1) ≤
            (dyadSubLo (fineSubdivExp N) ℓ_u i_u + 1) *
              (dyadSubLo (fineSubdivExp N) ℓ_v i_v + 1) :=
          Nat.mul_le_mul (Nat.succ_le_succ hU₁_ge) (Nat.succ_le_succ hV₁_ge)
        exact lt_of_lt_of_le hD_lt this
    have hru : fineSubdivExp N ≤ ℓ_u := hrk.trans (Finset.mem_Icc.mp hℓu_mem).1
    have hrv : fineSubdivExp N ≤ ℓ_v := hrk.trans (Finset.mem_Icc.mp hℓv_mem).1
    have hU₂M : concreteU₂ N b * fineSubdivStep N < uv.1 * (fineSubdivStep N + 1) := by
      unfold concreteU₂ fineSubdivStep; dsimp only [b]; rw [decodeBoxIdx_encodeBoxIdx]
      have h1 := dyadSubHi_mul_two_pow_le (i := i_u) hru
      have h2 : dyadSubLo (fineSubdivExp N) ℓ_u i_u < uv.1 := (Finset.mem_Ioc.mp hu_in).1
      have hpos : 0 < 2 ^ fineSubdivExp N + 1 := by positivity
      exact lt_of_le_of_lt h1 (Nat.mul_lt_mul_of_pos_right h2 hpos)
    have hV₂M : concreteV₂ N b * fineSubdivStep N < uv.2 * (fineSubdivStep N + 1) := by
      unfold concreteV₂ fineSubdivStep; dsimp only [b]; rw [decodeBoxIdx_encodeBoxIdx]
      have h1 := dyadSubHi_mul_two_pow_le (i := i_v) hrv
      have h2 : dyadSubLo (fineSubdivExp N) ℓ_v i_v < uv.2 := (Finset.mem_Ioc.mp hv_in).1
      have hpos : 0 < 2 ^ fineSubdivExp N + 1 := by positivity
      exact lt_of_le_of_lt h1 (Nat.mul_lt_mul_of_pos_right h2 hpos)
    have hW₁_lt : concreteW₁ N uv.1 < uv.2 := by
      unfold concreteW₁
      have hden_pos : 0 < (fineSubdivStep N + 1) ^ 2 * uv.1 := by
        have : 0 < uv.1 := by omega
        positivity
      rw [Nat.div_lt_iff_lt_mul hden_pos]
      have hM_pos : 0 < fineSubdivStep N ^ 2 := by unfold fineSubdivStep; positivity
      have h1 : N * fineSubdivStep N ^ 2 <
          (concreteU₂ N b * fineSubdivStep N) * (concreteV₂ N b * fineSubdivStep N) := by
        calc
          N * fineSubdivStep N ^ 2 <
              (concreteU₂ N b * concreteV₂ N b) * fineSubdivStep N ^ 2 :=
            Nat.mul_lt_mul_of_pos_right hN_lt_U₂V₂ hM_pos
          _ = (concreteU₂ N b * fineSubdivStep N) * (concreteV₂ N b * fineSubdivStep N) := by ring
      have h2 : (concreteU₂ N b * fineSubdivStep N) * (concreteV₂ N b * fineSubdivStep N) <
          (uv.1 * (fineSubdivStep N + 1)) * (uv.2 * (fineSubdivStep N + 1)) :=
        Nat.mul_lt_mul'' hU₂M hV₂M
      calc
        N * fineSubdivStep N ^ 2 <
            (uv.1 * (fineSubdivStep N + 1)) * (uv.2 * (fineSubdivStep N + 1)) := h1.trans h2
        _ = uv.2 * ((fineSubdivStep N + 1) ^ 2 * uv.1) := by ring
    exact ⟨Finset.mem_Ioc.mpr ⟨hu_gt, hu_div⟩, Finset.mem_Ioc.mpr ⟨hW₁_lt, hv_div⟩⟩
  · intro u hu_mem
    rcases Finset.mem_Ioc.mp hu_mem with ⟨hu_gt, hu_div⟩
    have hu_pos : (0 : ℝ) < (u : ℝ) := by
      have : 0 < u := lt_of_le_of_lt (Nat.zero_le _) hu_gt
      exact_mod_cast this
    set M := fineSubdivStep N
    have hM_pos_nat : 1 ≤ M := Nat.one_le_two_pow
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos_nat
    have hM_le_cut : M ≤ concreteCutoff N :=
      Nat.pow_le_pow_right (by norm_num) hrk
    have hM_le_Nu : (M : ℝ) ≤ (N : ℝ) / (u : ℝ) := by
      rw [le_div_iff₀ hu_pos]
      have h1 : M * u ≤ concreteCutoff N * u := Nat.mul_le_mul_right u hM_le_cut
      have h2 : concreteCutoff N * u ≤ N := by
        rw [mul_comm]
        exact (Nat.le_div_iff_mul_le hcut_pos).mp hu_div
      exact_mod_cast (h1.trans h2)
    have h1_le_NuM : (1 : ℝ) ≤ (1 / (M : ℝ)) * ((N : ℝ) / (u : ℝ)) := by
      rw [one_div, inv_mul_eq_div, one_le_div hM_pos]
      exact hM_le_Nu
    have hW₂_le : (concreteW₂ N u : ℝ) ≤ (N : ℝ) / (u : ℝ) := by
      unfold concreteW₂
      rw [le_div_iff₀ hu_pos]
      exact_mod_cast Nat.div_mul_le_self N u
    have hW₁_ge :
        ((N : ℝ) * (M : ℝ) ^ 2) / (((M : ℝ) + 1) ^ 2 * (u : ℝ)) - 1 ≤
          (concreteW₁ N u : ℝ) := by
      unfold concreteW₁
      set num := N * M ^ 2
      set den := (M + 1) ^ 2 * u
      have hden_pos_nat : 0 < den := by
        dsimp [den]
        have : 0 < u := lt_of_le_of_lt (Nat.zero_le _) hu_gt
        positivity
      have hden_pos : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden_pos_nat
      have hlt_nat : num < (num / den + 1) * den := by
        have hmod := Nat.div_add_mod num den
        have hrem := Nat.mod_lt num hden_pos_nat
        have hrew : (num / den + 1) * den = den * (num / den) + den := by ring
        omega
      have hlt_r : (num : ℝ) ≤ (((num / den : ℕ) : ℝ) + 1) * (den : ℝ) := by
        have : (num : ℝ) < (((num / den + 1) * den : ℕ) : ℝ) := by exact_mod_cast hlt_nat
        push_cast at this
        linarith
      have hdiv_r : (num : ℝ) / (den : ℝ) ≤ ((num / den : ℕ) : ℝ) + 1 :=
        (div_le_iff₀ hden_pos).mpr hlt_r
      have hnum_eq : (num : ℝ) = (N : ℝ) * (M : ℝ) ^ 2 := by dsimp [num]; push_cast; ring
      have hden_eq : (den : ℝ) = ((M : ℝ) + 1) ^ 2 * (u : ℝ) := by dsimp [den]; push_cast; ring
      rw [← hnum_eq, ← hden_eq]
      linarith
    have hsub_le :
        ((concreteW₂ N u - concreteW₁ N u : ℕ) : ℝ) ≤
          (4 / (M : ℝ)) * ((N : ℝ) / (u : ℝ)) := by
      by_cases hle : concreteW₁ N u ≤ concreteW₂ N u
      · rw [Nat.cast_sub hle]
        have hrat :
            (N : ℝ) / (u : ℝ) - ((N : ℝ) * (M : ℝ) ^ 2) / (((M : ℝ) + 1) ^ 2 * (u : ℝ)) ≤
              (3 / (M : ℝ)) * ((N : ℝ) / (u : ℝ)) := by
          have h1 :
              (N : ℝ) / (u : ℝ) - ((N : ℝ) * (M : ℝ) ^ 2) / (((M : ℝ) + 1) ^ 2 * (u : ℝ)) =
                ((2 * (M : ℝ) + 1) / ((M : ℝ) + 1) ^ 2) * ((N : ℝ) / (u : ℝ)) := by
            have hMp : (M : ℝ) + 1 ≠ 0 := by positivity
            have hup : (u : ℝ) ≠ 0 := ne_of_gt hu_pos
            field_simp [hMp, hup]
            ring
          rw [h1]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [div_le_div_iff₀ (by positivity) hM_pos]
          have : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_pos_nat
          nlinarith
        have hdiff_le :
            (concreteW₂ N u : ℝ) - (concreteW₁ N u : ℝ) ≤
              ((N : ℝ) / (u : ℝ) -
                ((N : ℝ) * (M : ℝ) ^ 2) / (((M : ℝ) + 1) ^ 2 * (u : ℝ))) + 1 := by
          linarith [hW₂_le, hW₁_ge]
        have h4 :
            (3 / (M : ℝ)) * ((N : ℝ) / (u : ℝ)) + (1 / (M : ℝ)) * ((N : ℝ) / (u : ℝ)) =
              (4 / (M : ℝ)) * ((N : ℝ) / (u : ℝ)) := by ring
        linarith [hdiff_le, hrat, h1_le_NuM, h4]
      · have hzero : concreteW₂ N u - concreteW₁ N u = 0 :=
          Nat.sub_eq_zero_of_le (le_of_not_ge hle)
        rw [hzero, Nat.cast_zero]
        positivity
    rcases fineSubdivStep_bounds hN2 with ⟨_, hstep_lo⟩
    have h1log_ge1 : (1 : ℝ) ≤ 1 + Real.log (N : ℝ) := by
      have := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega) : (1 : ℝ) ≤ (N : ℝ))
      linarith
    have hpow6_le : (1 + Real.log (N : ℝ)) ^ 6 ≤ (1 + Real.log (N : ℝ)) ^ 18 :=
      pow_le_pow_right₀ h1log_ge1 (by omega)
    have hinv_M :
        4 / (M : ℝ) ≤ (4 * (3 : ℝ) ^ 18) / (1 + Real.log (N : ℝ)) ^ 6 := by
      rw [div_le_div_iff₀ hM_pos (by positivity)]
      have h1 : 4 * (1 + Real.log (N : ℝ)) ^ 6 ≤ 4 * (1 + Real.log (N : ℝ)) ^ 18 :=
        mul_le_mul_of_nonneg_left hpow6_le (by norm_num)
      have h2 : 4 * (1 + Real.log (N : ℝ)) ^ 18 ≤ 4 * ((3 : ℝ) ^ 18 * (M : ℝ)) :=
        mul_le_mul_of_nonneg_left hstep_lo (by norm_num)
      have h3 : 4 * ((3 : ℝ) ^ 18 * (M : ℝ)) = 4 * (3 : ℝ) ^ 18 * (M : ℝ) := by ring
      linarith
    exact hsub_le.trans (mul_le_mul_of_nonneg_right hinv_M (by positivity))

open Classical in
/-- **Unconditional Eventual Nonemptiness of `concreteFineBoxes N`**:
Eliminates any possibility of a vacuous `B N = ∅` instantiation. -/
theorem eventually_concreteFineBoxes_nonempty :
    ∀ᶠ N : ℕ in Filter.atTop, (concreteFineBoxes N).Nonempty := by
  let Dfn : ℕ → ℕ := fun N => ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
  have hgeom : ∀ᶠ N : ℕ in Filter.atTop,
      1 ≤ concreteCutoff N ∧
      Dfn N < (concreteCutoff N + 1) * (concreteCutoff N + 1) ∧
      (concreteCutoff N + 1) * (2 * concreteCutoff N + 2) ≤ N := by
    have hrpow : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (47 / 100 : ℝ))
        Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 47 / 100)).comp tendsto_natCast_atTop_atTop
    filter_upwards [Filter.eventually_ge_atTop 2, eventually_concreteCutoff_UV₀,
      hrpow.eventually_gt_atTop 16] with N hN2 ⟨h1, _, _, _, hD_lt, _⟩ hN47
    have hN1 : 1 ≤ N := by omega
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    rcases concreteCutoff_bounds hN1 with ⟨_, hcut_hi, _⟩
    have hle_N : (concreteCutoff N + 1) * (2 * concreteCutoff N + 2) ≤ N := by
      have h1_le : (1 : ℝ) ≤ (N : ℝ) ^ (265 / 1000 : ℝ) :=
        Real.one_le_rpow (by exact_mod_cast hN1) (by norm_num)
      have hcut1 : (concreteCutoff N : ℝ) + 1 ≤ 2 * (N : ℝ) ^ (265 / 1000 : ℝ) := by linarith
      have hprod_r :
          (((concreteCutoff N + 1) * (2 * concreteCutoff N + 2) : ℕ) : ℝ) ≤
            8 * (N : ℝ) ^ (53 / 100 : ℝ) := by
        have hcast : (((concreteCutoff N + 1) * (2 * concreteCutoff N + 2) : ℕ) : ℝ) =
            2 * ((concreteCutoff N : ℝ) + 1) ^ 2 := by push_cast; ring
        rw [hcast]
        have hsq : ((concreteCutoff N : ℝ) + 1) ^ 2 ≤ (2 * (N : ℝ) ^ (265 / 1000 : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hcut1 2
        have hsq_eq : (2 * (N : ℝ) ^ (265 / 1000 : ℝ)) ^ 2 =
            4 * (N : ℝ) ^ (53 / 100 : ℝ) := by
          rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (265 / 1000 : ℝ)) 2,
            ← Real.rpow_mul hN_pos.le]
          norm_num
        linarith
      have hsplit : (N : ℝ) = (N : ℝ) ^ (53 / 100 : ℝ) * (N : ℝ) ^ (47 / 100 : ℝ) := by
        conv_lhs => rw [← Real.rpow_one (N : ℝ)]
        rw [← Real.rpow_add hN_pos]; congr 1; norm_num
      have hN53_pos : 0 < (N : ℝ) ^ (53 / 100 : ℝ) := Real.rpow_pos_of_pos hN_pos _
      have hlt_N : 8 * (N : ℝ) ^ (53 / 100 : ℝ) < (N : ℝ) := by
        calc
          8 * (N : ℝ) ^ (53 / 100 : ℝ)
              < (N : ℝ) ^ (53 / 100 : ℝ) * (N : ℝ) ^ (47 / 100 : ℝ) := by nlinarith
          _ = (N : ℝ) := hsplit.symm
      exact_mod_cast (hprod_r.trans_lt hlt_N).le
    exact ⟨h1, hD_lt, hle_N⟩
  exact eventually_boxes_nonempty_of_strip_cover
    (C_unc := 4 * (3 : ℝ) ^ 18) Dfn Dfn concreteCutoff concreteCutoff
    concreteFineBoxes concreteU₁ concreteU₂ concreteV₁ concreteV₂ concreteW₁ concreteW₂
    hgeom eventually_concreteFineBoxes_cover

private theorem log_osc_le_three_div_step
    {U₁ U₂ V₁ V₂ M : ℕ}
    (hU₁ : 1 ≤ U₁) (hV₁ : 1 ≤ V₁) (hU₂ : 1 ≤ U₂) (hV₂ : 1 ≤ V₂) (hM : 1 ≤ M)
    (hUM : U₂ * M ≤ (U₁ + 1) * (M + 1))
    (hVM : V₂ * M ≤ (V₁ + 1) * (M + 1)) :
    Real.log (((U₂ * V₂ : ℕ) : ℝ) / (((U₁ + 1) * (V₁ + 1) : ℕ) : ℝ)) /
      (Real.log (((U₁ + 1) * (V₁ + 1) : ℕ) : ℝ)) ^ 2 ≤ 3 / (M : ℝ) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hUV_mul :
      (U₂ * V₂) * M ^ 2 ≤ ((U₁ + 1) * (V₁ + 1)) * (M + 1) ^ 2 := by
    calc
      (U₂ * V₂) * M ^ 2 = (U₂ * M) * (V₂ * M) := by ring
      _ ≤ ((U₁ + 1) * (M + 1)) * ((V₁ + 1) * (M + 1)) := Nat.mul_le_mul hUM hVM
      _ = ((U₁ + 1) * (V₁ + 1)) * (M + 1) ^ 2 := by ring
  set q : ℝ := (((U₂ * V₂ : ℕ) : ℝ) / (((U₁ + 1) * (V₁ + 1) : ℕ) : ℝ))
  have hden_pos : (0 : ℝ) < (((U₁ + 1) * (V₁ + 1) : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < (U₁ + 1) * (V₁ + 1) by positivity)
  have hnum_pos : (0 : ℝ) < ((U₂ * V₂ : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < U₂ * V₂ by nlinarith)
  have hq_pos : 0 < q := div_pos hnum_pos hden_pos
  have hq_le : q ≤ 1 + 3 / (M : ℝ) := by
    have h1 : q ≤ (((M : ℝ) + 1) ^ 2) / ((M : ℝ) ^ 2) := by
      dsimp [q]
      rw [div_le_div_iff₀ hden_pos (by positivity)]
      have hcast :
          (((U₂ * V₂) * M ^ 2 : ℕ) : ℝ) ≤
            ((((U₁ + 1) * (V₁ + 1)) * (M + 1) ^ 2 : ℕ) : ℝ) :=
        Nat.cast_le.mpr hUV_mul
      push_cast at hcast ⊢
      linarith
    have h2 : (((M : ℝ) + 1) ^ 2) / ((M : ℝ) ^ 2) ≤ 1 + 3 / (M : ℝ) := by
      have hM_ne : (M : ℝ) ≠ 0 := ne_of_gt hM_pos
      rw [show 1 + 3 / (M : ℝ) = ((M : ℝ) ^ 2 + 3 * (M : ℝ)) / ((M : ℝ) ^ 2) by
        field_simp [hM_ne]]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM
      nlinarith
    exact h1.trans h2
  have hlog_q_le : Real.log q ≤ 3 / (M : ℝ) :=
    (Real.log_le_sub_one_of_pos hq_pos).trans (by linarith)
  have hden_log_ge1 :
      (1 : ℝ) ≤ (Real.log (((U₁ + 1) * (V₁ + 1) : ℕ) : ℝ)) ^ 2 := by
    have h4_le : (4 : ℝ) ≤ (((U₁ + 1) * (V₁ + 1) : ℕ) : ℝ) := by
      exact_mod_cast (show 4 ≤ (U₁ + 1) * (V₁ + 1) by nlinarith)
    have hlog_ge1 : (1 : ℝ) ≤ Real.log (((U₁ + 1) * (V₁ + 1) : ℕ) : ℝ) :=
      one_le_log_four.trans (Real.log_le_log (by norm_num) h4_le)
    nlinarith
  by_cases hnn : 0 ≤ Real.log q
  · exact (div_le_self hnn hden_log_ge1).trans hlog_q_le
  · exact (div_nonpos_of_nonpos_of_nonneg (le_of_not_ge hnn) (by positivity)).trans
      (by positivity)

open Classical in
/-- Unconditional verification of all 12 fine-box conditions `hbox_fine` (`A = 1`, `H_dyad = 9`,
`C_dyad = 2^19`, `C_log = 3 * 3^18`, `c_box = 1/4`, `θ_U = 265/1000`, `θ_E = 25/100`)
for `concreteFineBoxes N`. -/
theorem eventually_concreteFineBoxes_fine :
    ∀ᶠ N : ℕ in Filter.atTop,
      ∀ b ∈ concreteFineBoxes N,
        1 ≤ concreteU₁ N b ∧
        concreteU₁ N b ≤ concreteU₂ N b ∧
        concreteU₂ N b ≤ N ∧
        (1 / 4 : ℝ) * (N : ℝ) ^ (265 / 1000 : ℝ) ≤ (concreteU₂ N b : ℝ) ∧
        1 ≤ concreteV₁ N b ∧
        2 ≤ concreteV₂ N b ∧
        concreteV₁ N b ≤ concreteV₂ N b ∧
        concreteV₂ N b ≤ N ∧
        2 ≤ (concreteU₁ N b + 1) * (concreteV₁ N b + 1) ∧
        R_scale (25 / 100) N ≤ concreteV₂ N b - concreteV₁ N b ∧
        (concreteU₂ N b : ℝ) ≤
          (2 : ℝ) ^ 19 * (1 + Real.log (N : ℝ)) ^ (2 * 9) *
            ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) ∧
        Real.log (((concreteU₂ N b * concreteV₂ N b : ℕ) : ℝ) /
            (((concreteU₁ N b + 1) * (concreteV₁ N b + 1) : ℕ) : ℝ)) /
          (Real.log (((concreteU₁ N b + 1) * (concreteV₁ N b + 1) : ℕ) : ℝ)) ^ 2 ≤
          (3 * (3 : ℝ) ^ 18) / (1 + Real.log (N : ℝ)) ^ (1 + 9 + 7) := by
  filter_upwards [Filter.eventually_ge_atTop 3,
    eventually_fineSubdivExp_le_concreteCutoffExp,
    eventually_R_scale_25_le_min_subdiv_width] with N hN3 hrk hR_min b hb
  have hN1 : 1 ≤ N := by omega
  have hN2 : 2 ≤ N := by omega
  rcases mem_concreteFineBoxes_unpack hb with
    ⟨ℓ_u, i_u, ℓ_v, i_v, hbeq, hℓu, hiu, hℓv, hiv, _, hUV_leN⟩
  have hk_lu : concreteCutoffExp N ≤ ℓ_u := (Finset.mem_Icc.mp hℓu).1
  have hk_lv : concreteCutoffExp N ≤ ℓ_v := (Finset.mem_Icc.mp hℓv).1
  have hru : fineSubdivExp N ≤ ℓ_u := hrk.trans hk_lu
  have hrv : fineSubdivExp N ≤ ℓ_v := hrk.trans hk_lv
  have hU₁_eq : concreteU₁ N b = dyadSubLo (fineSubdivExp N) ℓ_u i_u := by
    rw [hbeq]; unfold concreteU₁; rw [decodeBoxIdx_encodeBoxIdx]
  have hU₂_eq : concreteU₂ N b = dyadSubHi (fineSubdivExp N) ℓ_u i_u := by
    rw [hbeq]; unfold concreteU₂; rw [decodeBoxIdx_encodeBoxIdx]
  have hV₁_eq : concreteV₁ N b = dyadSubLo (fineSubdivExp N) ℓ_v i_v := by
    rw [hbeq]; unfold concreteV₁; rw [decodeBoxIdx_encodeBoxIdx]
  have hV₂_eq : concreteV₂ N b = dyadSubHi (fineSubdivExp N) ℓ_v i_v := by
    rw [hbeq]; unfold concreteV₂; rw [decodeBoxIdx_encodeBoxIdx]
  have hU₁_pos : 1 ≤ concreteU₁ N b := by rw [hU₁_eq]; exact one_le_dyadSubLo _ _ _
  have hU₁₂ : concreteU₁ N b ≤ concreteU₂ N b := by
    rw [hU₁_eq, hU₂_eq]; exact dyadSubLo_le_dyadSubHi _ _ _
  have hU₂_ge2 : 2 ≤ concreteU₂ N b := by rw [hU₂_eq]; exact two_le_dyadSubHi _ _ _
  have hV₁_pos : 1 ≤ concreteV₁ N b := by rw [hV₁_eq]; exact one_le_dyadSubLo _ _ _
  have hV₁₂ : concreteV₁ N b ≤ concreteV₂ N b := by
    rw [hV₁_eq, hV₂_eq]; exact dyadSubLo_le_dyadSubHi _ _ _
  have hV₂_ge2 : 2 ≤ concreteV₂ N b := by rw [hV₂_eq]; exact two_le_dyadSubHi _ _ _
  have hU₂_leN : concreteU₂ N b ≤ N := (Nat.le_mul_of_pos_right _ (lt_of_lt_of_le (by decide : 0 < 2) hV₂_ge2)).trans hUV_leN
  have hV₂_leN : concreteV₂ N b ≤ N := (Nat.le_mul_of_pos_left _ (lt_of_lt_of_le (by decide : 0 < 2) hU₂_ge2)).trans hUV_leN
  have hU₂_lo : (1 / 4 : ℝ) * (N : ℝ) ^ (265 / 1000 : ℝ) ≤ (concreteU₂ N b : ℝ) := by
    rcases concreteCutoff_bounds hN1 with ⟨_, _, hcut_lo⟩
    have hnat : concreteCutoff N ≤ concreteU₂ N b := by
      have h1 : concreteCutoff N ≤ concreteU₁ N b := by
        rw [hU₁_eq]; unfold dyadSubLo concreteCutoff
        have : 2 ^ concreteCutoffExp N ≤ 2 ^ ℓ_u := Nat.pow_le_pow_right (by norm_num) hk_lu
        omega
      exact h1.trans hU₁₂
    exact hcut_lo.trans (Nat.cast_le.mpr hnat)
  have hprod2 : 2 ≤ (concreteU₁ N b + 1) * (concreteV₁ N b + 1) := Nat.le_trans (by decide : 2 ≤ 2 * 2) (Nat.mul_le_mul (Nat.succ_le_succ hU₁_pos) (Nat.succ_le_succ hV₁_pos))
  have hR_le : R_scale (25 / 100) N ≤ concreteV₂ N b - concreteV₁ N b := by
    rw [hV₁_eq, hV₂_eq, dyadSubHi_sub_dyadSubLo]
    exact hR_min.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  rcases fineSubdivStep_bounds hN2 with ⟨hstep_hi, hstep_lo⟩
  have hdyad_bound :
      (concreteU₂ N b : ℝ) ≤
        (2 : ℝ) ^ 19 * (1 + Real.log (N : ℝ)) ^ (2 * 9) *
          ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) := by
    have hnat : concreteU₂ N b ≤
        2 * fineSubdivStep N * (concreteU₂ N b - concreteU₁ N b) := by
      rw [hU₁_eq, hU₂_eq]
      unfold fineSubdivStep at hiu ⊢
      exact dyadSubHi_le_two_mul_step hru hiu
    have hcast : (concreteU₂ N b : ℝ) ≤
        2 * (fineSubdivStep N : ℝ) * ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) := by
      have h1 : (concreteU₂ N b : ℝ) ≤
          ((2 * fineSubdivStep N * (concreteU₂ N b - concreteU₁ N b) : ℕ) : ℝ) :=
        Nat.cast_le.mpr hnat
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using h1
    have h2_19 : (2 : ℝ) * ((2 : ℝ) ^ 18 * (1 + Real.log (N : ℝ)) ^ 18) =
        (2 : ℝ) ^ 19 * (1 + Real.log (N : ℝ)) ^ (2 * 9) := by
      have hp : (2 : ℝ) * (2 : ℝ) ^ 18 = (2 : ℝ) ^ 19 := by
        calc (2 : ℝ) * (2 : ℝ) ^ 18 = (2 : ℝ) ^ 1 * (2 : ℝ) ^ 18 := by rw [pow_one]
          _ = (2 : ℝ) ^ (1 + 18) := (pow_add (2 : ℝ) 1 18).symm
      rw [← mul_assoc, hp]
    calc
      (concreteU₂ N b : ℝ) ≤
          (2 * ((2 : ℝ) ^ 18 * (1 + Real.log (N : ℝ)) ^ 18)) *
            ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) :=
        hcast.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hstep_hi zero_le_two) (Nat.cast_nonneg _))
      _ = (2 : ℝ) ^ 19 * (1 + Real.log (N : ℝ)) ^ (2 * 9) *
            ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) := by rw [h2_19]
  have hlog_osc :
      Real.log (((concreteU₂ N b * concreteV₂ N b : ℕ) : ℝ) /
          (((concreteU₁ N b + 1) * (concreteV₁ N b + 1) : ℕ) : ℝ)) /
        (Real.log (((concreteU₁ N b + 1) * (concreteV₁ N b + 1) : ℕ) : ℝ)) ^ 2 ≤
        (3 * (3 : ℝ) ^ 18) / (1 + Real.log (N : ℝ)) ^ (1 + 9 + 7) := by
    have hM_pos_nat : 1 ≤ fineSubdivStep N := Nat.one_le_two_pow
    have hM_pos : (0 : ℝ) < (fineSubdivStep N : ℝ) := Nat.cast_pos.mpr hM_pos_nat
    have hU_rat_nat :
        concreteU₂ N b * fineSubdivStep N ≤ (concreteU₁ N b + 1) * (fineSubdivStep N + 1) := by
      rw [hU₁_eq, hU₂_eq]
      have h1 : dyadSubHi (fineSubdivExp N) ℓ_u i_u * fineSubdivStep N ≤
          dyadSubLo (fineSubdivExp N) ℓ_u i_u * (fineSubdivStep N + 1) :=
        dyadSubHi_mul_two_pow_le (i := i_u) hru
      have h2 : dyadSubLo (fineSubdivExp N) ℓ_u i_u * (fineSubdivStep N + 1) ≤
          (dyadSubLo (fineSubdivExp N) ℓ_u i_u + 1) * (fineSubdivStep N + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      exact h1.trans h2
    have hV_rat_nat :
        concreteV₂ N b * fineSubdivStep N ≤ (concreteV₁ N b + 1) * (fineSubdivStep N + 1) := by
      rw [hV₁_eq, hV₂_eq]
      have h1 : dyadSubHi (fineSubdivExp N) ℓ_v i_v * fineSubdivStep N ≤
          dyadSubLo (fineSubdivExp N) ℓ_v i_v * (fineSubdivStep N + 1) :=
        dyadSubHi_mul_two_pow_le (i := i_v) hrv
      have h2 : dyadSubLo (fineSubdivExp N) ℓ_v i_v * (fineSubdivStep N + 1) ≤
          (dyadSubLo (fineSubdivExp N) ℓ_v i_v + 1) * (fineSubdivStep N + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      exact h1.trans h2
    have hquot_le_3M := log_osc_le_three_div_step
      hU₁_pos hV₁_pos (by omega) (by omega) hM_pos_nat hU_rat_nat hV_rat_nat
    have hlogN_nn : (0 : ℝ) ≤ Real.log (N : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hN1)
    have h1log_ge1 : (1 : ℝ) ≤ 1 + Real.log (N : ℝ) := le_add_of_nonneg_right hlogN_nn
    have h1log_pos : (0 : ℝ) < (1 + Real.log (N : ℝ)) ^ (1 + 9 + 7) :=
      pow_pos (lt_of_lt_of_le zero_lt_one h1log_ge1) _
    have hpow17_le : (1 + Real.log (N : ℝ)) ^ (1 + 9 + 7) ≤ (1 + Real.log (N : ℝ)) ^ 18 :=
      pow_le_pow_right₀ h1log_ge1 (by decide)
    have h3_nn : (0 : ℝ) ≤ 3 := zero_le_three
    have h3M_le :
        3 / (fineSubdivStep N : ℝ) ≤
          (3 * (3 : ℝ) ^ 18) / (1 + Real.log (N : ℝ)) ^ (1 + 9 + 7) := by
      rw [div_le_div_iff₀ hM_pos h1log_pos]
      have h1 : 3 * (1 + Real.log (N : ℝ)) ^ (1 + 9 + 7) ≤ 3 * (1 + Real.log (N : ℝ)) ^ 18 :=
        mul_le_mul_of_nonneg_left hpow17_le h3_nn
      have h2 : 3 * (1 + Real.log (N : ℝ)) ^ 18 ≤
          3 * ((3 : ℝ) ^ 18 * (fineSubdivStep N : ℝ)) :=
        mul_le_mul_of_nonneg_left hstep_lo h3_nn
      exact (h1.trans h2).trans_eq (mul_assoc (3 : ℝ) ((3 : ℝ) ^ 18) (fineSubdivStep N : ℝ)).symm
    exact hquot_le_3M.trans h3M_le
  exact ⟨hU₁_pos, hU₁₂, hU₂_leN, hU₂_lo, hV₁_pos, hV₂_ge2, hV₁₂, hV₂_leN,
    hprod2, hR_le, hdyad_bound, hlog_osc⟩

open Classical in
/-- **Concrete Box-Free Vaughan–Hyperbola Reduction to `TwinPrimeConjecture` ($H_1 = 2$)**:
Instantiates `twinPrimeConjecture_of_fully_discharged_vaughan_hyperbola` on the explicit,
unconditionally nonempty power-of-2 subdivided fine-box family `concreteFineBoxes N` at
`(θ_E, θ_{U₀}, θ_{V₀}, β) = (25/100, 265/1000, 265/1000, 27/100)` (`A = 1, H_dyad = 9`).
Contains **zero** quantified box-family parameters `(B, U₁, U₂, V₁, V₂, W₁, W₂)` and **zero**
geometric box hypotheses. -/
theorem twinPrimeConjecture_of_concrete_dyadic_vaughan_hyperbola
    {C₂ θ_switch ε : ℝ}
    (hC₂ : 0 < C₂)
    (hθ : 54 / 100 ≤ θ_switch - ε) (hε_hi : ε ≤ 1 / 1000)
    (η₄ : ℕ → ℝ) (z₀ : ℕ → ℕ) (lam : ℕ → ℕ → ℝ)
    (E_disc E_switch : ℕ → ℝ)
    (hfreq : ∃ᶠ N in Filter.atTop,
      0 ≤ η₄ N ∧ 1 ≤ z₀ N ∧ lam N 1 = 1 ∧
      ((pascadiBuchstabDensity (27 / 100) - 4 * ε) * twinSieveScale C₂ N - E_disc N) ≤
        ((siftedTwinCandidates ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N).card : ℝ) ∧
      ((z₀ N : ℝ) +
        ∑ d₁ ∈ Finset.Icc 1 (z₀ N), ∑ d₂ ∈ Finset.Icc 1 (z₀ N),
          lam N d₁ * lam N d₂ *
            (((orderedTriprimeTriples ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
              ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N).filter
              (fun t => Nat.lcm d₁ d₂ ∣ (t.1 * t.2.1 * t.2.2 - 2))).card : ℝ)) ≤
        (2 / (θ_switch - ε)) *
          (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)) *
          twinSieveScale C₂ N + E_switch N ∧
      (∀ j ∈ shortModulusFiberSet (concreteFineBoxes N) (R_scale (25 / 100) N),
        fourthMomentProgressionOffDiag
          (shortModulusUFiber (concreteU₁ N) (concreteU₂ N) j)
          (shortModulusVFiber (concreteV₁ N) (concreteV₂ N) j) ≤
          η₄ N * ((shortModulusUFiber (concreteU₁ N) (concreteU₂ N) j).card : ℝ) ^ 2 *
            ((shortModulusVFiber (concreteV₁ N) (concreteV₂ N) j).card : ℝ) ^ 2) ∧
      (2 * Real.sqrt ((2 : ℝ) ^ 19) * Real.sqrt (Real.sqrt (η₄ N)) *
        (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 10 *
        (1 + Real.log ((R_scale (25 / 100) N : ℕ) : ℝ)) *
        Real.sqrt ((1 + Real.log (N : ℝ)) ^ 3) +
        vaughanTypeIOddSmoothSum ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (25 / 100) N)
          (concreteCutoff N) (concreteCutoff N) ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N +
        oddRegimeIIVonMangoldtSum ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (25 / 100) N)
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N +
        E_disc N + 2 * E_switch N) ≤
        (1 / 1000 : ℝ) * twinSieveScale C₂ N) :
    TwinPrimeConjecture := by
  refine twinPrimeConjecture_of_fully_discharged_vaughan_hyperbola
    (C₂ := C₂) (C_box := 1) (C_dyad := (2 : ℝ) ^ 19) (C_log := 3 * (3 : ℝ) ^ 18)
    (C_unc := 4 * (3 : ℝ) ^ 18) (c_box := 1 / 4) (c_u0 := 1 / 4)
    (θ_E := 25 / 100) (θ_U := 265 / 1000) (θ_U₀ := 265 / 1000)
    (θ_switch := θ_switch) (ε := ε)
    hC₂ zero_le_one (pow_nonneg zero_le_two 19) (mul_nonneg zero_le_three (pow_nonneg zero_le_three 18)) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (pow_nonneg zero_le_three 18))
    (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hθ hε_hi 1 9
    concreteCutoff concreteCutoff concreteFineBoxes
    concreteU₁ concreteU₂ concreteV₁ concreteV₂ concreteW₁ concreteW₂
    η₄ z₀ lam E_disc E_switch
    eventually_concreteCutoff_UV₀
    eventually_concreteFineBoxes_tiling
    eventually_concreteFineBoxes_cover
    eventually_concreteFineBoxes_mass
    eventually_concreteFineBoxes_fine
    ?_
  refine hfreq.mono ?_
  rintro N ⟨h1, h2, h3, h4, h5, h6, hbud⟩
  refine ⟨h1, h2, h3, h4, h5, h6, ?_⟩
  simpa only [mul_one] using hbud

end TruthMines.TwinPrimeParityBarrier
