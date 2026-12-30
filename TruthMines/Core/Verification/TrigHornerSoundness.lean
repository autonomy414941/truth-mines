module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import TruthMines.Core.Verification.KernelFixedPoint

/-!
# Soundness of Kernel Fixed-Point Arithmetic and Trigonometric Horner Evaluation

Mathlib real-analytic soundness bridge for the zero-Mathlib kernel fixed-point primitives in
`TruthMines.Core.Verification.KernelFixedPoint`:

1. Real and integer semantics (`SInt.toReal`, `SInt.toInt`) and soundness of `SInt` arithmetic,
   rounding divisions (`sTdivNat`, `sFloorDiv`, `sCeilDiv`, `cdivNat`), and order/interval checks
   (`sEq`, `sGeNat`, `sLeNat`, `sLe`, `sLt`, `sInRange`).
2. Universal 1D Lagrange Taylor remainder (`taylorRem`, `hasDerivAt_taylorRem`,
   `abs_taylorRem_le_nonneg`, `abs_taylorRem_le`).
3. Periodic trigonometric derivative chain (`sinSeq`, `hasDerivAt_sinSeq`,
   `sin_add_nat_mul_pi_div_two`) and Taylor polynomial enclosures (`cosPoly10`, `sinPoly11`,
   `cosPoly16`).
4. Generic `2^31`-scale `Nat` Horner stage and error propagation (`horner_stage_bounds`,
   `horner_step_bound`).
5. Certified grid-parameterized soundness of `evalSinCosNat` (`evalSinCosNat_sound`) for any
   positive dyadic or rational grid `tGrid ≥ 1` with `t0Num ≤ 26213 * tGrid`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.Verification.KernelFixedPoint

noncomputable section

/-! ### `SInt` Real / Integer Semantics and Arithmetic Soundness -/

/-- Real value `(-1)^neg * mag` represented by `SInt`. -/
def SInt.toReal (a : SInt) : ℝ :=
  if a.neg then -(a.mag : ℝ) else (a.mag : ℝ)

/-- Exact integer value `(-1)^neg * mag` represented by `SInt`. -/
def SInt.toInt (a : SInt) : ℤ :=
  if a.neg then -(a.mag : ℤ) else (a.mag : ℤ)

@[simp] theorem cast_sInt_toInt (a : SInt) : ((a.toInt : ℤ) : ℝ) = a.toReal := by
  unfold SInt.toInt SInt.toReal
  cases a.neg <;> simp

@[simp] theorem sZero_toReal : sZero.toReal = 0 := by
  simp [sZero, SInt.toReal]

@[simp] theorem sOfNat_toReal (n : Nat) : (sOfNat n).toReal = (n : ℝ) := by
  simp [sOfNat, SInt.toReal]

@[simp] theorem sNegNat_toReal (n : Nat) : (sNegNat n).toReal = -(n : ℝ) := by
  simp [sNegNat, SInt.toReal]

theorem sSigned_toReal (pos : Bool) (n : Nat) :
    (sSigned pos n).toReal = if pos then (n : ℝ) else -(n : ℝ) := by
  cases pos <;> simp [sSigned, SInt.toReal]

@[simp] theorem sNeg_toReal (a : SInt) : (sNeg a).toReal = -a.toReal := by
  cases ha : a.neg <;> simp [sNeg, SInt.toReal, ha]

@[simp] theorem abs_sInt_toReal (a : SInt) : |a.toReal| = (a.mag : ℝ) := by
  unfold SInt.toReal
  cases a.neg <;> simp

theorem sDiffNat_toReal (pos neg : Nat) :
    (sDiffNat pos neg).toReal = (pos : ℝ) - (neg : ℝ) := by
  unfold sDiffNat SInt.toReal
  by_cases hle : neg ≤ pos
  · have hble : Nat.ble neg pos = true := Nat.ble_eq.mpr hle
    simp only [hble, ↓reduceIte, Bool.false_eq_true, nat_sub_def, Nat.cast_sub hle]
  · have hble : Nat.ble neg pos = false :=
      Bool.eq_false_iff.mpr (fun h => hle (Nat.ble_eq.mp h))
    have hle' : pos ≤ neg := Nat.le_of_not_le hle
    simp only [hble, Bool.false_eq_true, ↓reduceIte, nat_sub_def, Nat.cast_sub hle']
    ring

theorem sAdd_toReal (a b : SInt) : (sAdd a b).toReal = a.toReal + b.toReal := by
  rcases a with ⟨an, am⟩
  rcases b with ⟨bn, bm⟩
  unfold sAdd SInt.toReal
  cases an <;> cases bn
  · simp
  · by_cases hle : bm ≤ am
    · have hble : Nat.ble bm am = true := Nat.ble_eq.mpr hle
      simp only [bool_beq_def, nat_sub_def, hble]
      dsimp
      rw [Nat.cast_sub hle]
      ring
    · have hble : Nat.ble bm am = false :=
        Bool.eq_false_iff.mpr (fun h => hle (Nat.ble_eq.mp h))
      have hle' : am ≤ bm := Nat.le_of_not_le hle
      simp only [bool_beq_def, nat_sub_def, hble]
      dsimp
      rw [Nat.cast_sub hle']
      ring
  · by_cases hle : bm ≤ am
    · have hble : Nat.ble bm am = true := Nat.ble_eq.mpr hle
      simp only [bool_beq_def, nat_sub_def, hble]
      dsimp
      rw [Nat.cast_sub hle]
      ring
    · have hble : Nat.ble bm am = false :=
        Bool.eq_false_iff.mpr (fun h => hle (Nat.ble_eq.mp h))
      have hle' : am ≤ bm := Nat.le_of_not_le hle
      simp only [bool_beq_def, nat_sub_def, hble]
      dsimp
      rw [Nat.cast_sub hle']
      ring
  · simp
    ring

theorem sSub_toReal (a b : SInt) : (sSub a b).toReal = a.toReal - b.toReal := by
  unfold sSub
  rw [sAdd_toReal, sNeg_toReal]
  ring

theorem sMul_toReal (a b : SInt) : (sMul a b).toReal = a.toReal * b.toReal := by
  rcases a with ⟨an, am⟩
  rcases b with ⟨bn, bm⟩
  unfold sMul SInt.toReal
  cases an <;> cases bn <;> simp

theorem sMulNat_toReal (a : SInt) (n : Nat) : (sMulNat a n).toReal = a.toReal * (n : ℝ) := by
  rcases a with ⟨an, am⟩
  unfold sMulNat SInt.toReal
  cases an <;> simp

theorem sEq_sound {a b : SInt} (h : sEq a b = true) : a.toReal = b.toReal := by
  rcases a with ⟨an, am⟩
  rcases b with ⟨bn, bm⟩
  unfold sEq at h
  simp only [bool_beq_def, nat_beq_def, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨ha0, hb0⟩ | ⟨hn, hm⟩
  · subst ha0 hb0; simp [SInt.toReal]
  · subst hn hm; rfl

theorem sGeNat_sound {a : SInt} {target : Nat} (h : sGeNat a target = true) :
    (target : ℝ) ≤ a.toReal := by
  rcases a with ⟨an, am⟩
  unfold sGeNat at h
  cases an
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.ble_eq] at h
    unfold SInt.toReal; dsimp
    exact_mod_cast h
  · simp only [↓reduceIte, nat_beq_def, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨ht0, ha0⟩
    subst ht0 ha0
    simp [SInt.toReal]

theorem sLeNat_sound {a : SInt} {bound : Nat} (h : sLeNat a bound = true) :
    a.toReal ≤ (bound : ℝ) := by
  rcases a with ⟨an, am⟩
  unfold sLeNat at h
  unfold SInt.toReal
  cases an
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.ble_eq] at h
    dsimp; exact_mod_cast h
  · dsimp; linarith [Nat.cast_nonneg (α := ℝ) am, Nat.cast_nonneg (α := ℝ) bound]

theorem sLe_sound {a b : SInt} (h : sLe a b = true) : a.toReal ≤ b.toReal := by
  have hge := sGeNat_sound h
  rw [sSub_toReal] at hge
  norm_num at hge
  linarith

theorem sLt_sound {a b : SInt} (h : sLt a b = true) : a.toReal < b.toReal := by
  have hge := sGeNat_sound h
  rw [sSub_toReal] at hge
  norm_num at hge
  linarith

theorem sInRange_sound {lo hi x : SInt} (h : sInRange lo hi x = true) :
    lo.toReal ≤ x.toReal ∧ x.toReal ≤ hi.toReal := by
  unfold sInRange at h
  rw [Bool.and_eq_true] at h
  exact ⟨sLe_sound h.1, sLe_sound h.2⟩

theorem nat_div_sub_le_one (m b : Nat) (hb : 1 ≤ b) :
    0 ≤ (m : ℝ) / (b : ℝ) - ((m / b : Nat) : ℝ) ∧
      (m : ℝ) / (b : ℝ) - ((m / b : Nat) : ℝ) ≤ 1 := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have h1 : b * (m / b) ≤ m := Nat.mul_div_le m b
  have h2 : m ≤ b * (m / b + 1) := le_of_lt (Nat.lt_mul_div_succ m (by omega))
  have h1r : (b : ℝ) * ((m / b : Nat) : ℝ) ≤ (m : ℝ) := by exact_mod_cast h1
  have h2r : (m : ℝ) ≤ (b : ℝ) * (((m / b : Nat) : ℝ) + 1) := by exact_mod_cast h2
  constructor
  · rw [sub_nonneg, le_div_iff₀ hb_pos]; linarith
  · rw [sub_le_iff_le_add, div_le_iff₀ hb_pos]; linarith

theorem div_le_cdivNat (a b : Nat) (hb : 1 ≤ b) :
    (a : ℝ) / (b : ℝ) ≤ (cdivNat a b : ℝ) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  rw [div_le_iff₀ hb_pos]
  have hleR : (a : ℝ) ≤ (b : ℝ) * (cdivNat a b : ℝ) := by
    exact_mod_cast le_mul_cdivNat a b hb
  linarith

theorem abs_sTdivNat_sub_div_le (a : SInt) {b : Nat} (hb : 1 ≤ b) :
    |(sTdivNat a b).toReal - a.toReal / (b : ℝ)| ≤ 1 := by
  rcases a with ⟨an, am⟩
  unfold sTdivNat SInt.toReal
  have ⟨h0, h1⟩ := nat_div_sub_le_one am b hb
  cases an
  · simp only [Bool.false_eq_true, ↓reduceIte, nat_div_def]
    rw [abs_le]; constructor <;> linarith
  · simp only [↓reduceIte, nat_div_def, neg_div]
    rw [abs_le]; constructor <;> linarith

theorem sFloorDiv_toReal_le (a : SInt) {b : Nat} (hb : 1 ≤ b) :
    (sFloorDiv a b).toReal ≤ a.toReal / (b : ℝ) := by
  rcases a with ⟨an, am⟩
  unfold sFloorDiv SInt.toReal
  cases an
  · simp only [Bool.false_eq_true, ↓reduceIte, nat_div_def]
    linarith [(nat_div_sub_le_one am b hb).1]
  · simp only [↓reduceIte, neg_div]
    linarith [div_le_cdivNat am b hb]

theorem le_sCeilDiv_toReal (a : SInt) {b : Nat} (hb : 1 ≤ b) :
    a.toReal / (b : ℝ) ≤ (sCeilDiv a b).toReal := by
  rcases a with ⟨an, am⟩
  unfold sCeilDiv SInt.toReal
  cases an
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact div_le_cdivNat am b hb
  · simp only [↓reduceIte, nat_div_def, neg_div]
    linarith [(nat_div_sub_le_one am b hb).1]

/-! ### Universal 1D Lagrange Taylor Remainder -/

/-- `n`-th Taylor remainder `f 0 (x₀ + v) - ∑_{m < n} f m x₀ * v^m / m!`. -/
def taylorRem (f : Nat → ℝ → ℝ) (n : Nat) (x₀ v : ℝ) : ℝ :=
  f 0 (x₀ + v) - ∑ m ∈ Finset.range n, f m x₀ * v ^ m / (m.factorial : ℝ)

private theorem hasDerivAt_taylorPolyAux (g : Nat → ℝ) :
    ∀ (n : Nat) (v : ℝ),
      HasDerivAt
        (fun y : ℝ => ∑ m ∈ Finset.range n, g m * y ^ (m + 1) / ((m + 1).factorial : ℝ))
        (∑ m ∈ Finset.range n, g m * v ^ m / (m.factorial : ℝ)) v
  | 0, v => by
    have h0 :
        (fun y : ℝ => ∑ m ∈ Finset.range 0, g m * y ^ (m + 1) / ((m + 1).factorial : ℝ)) =
        (fun _ : ℝ => (0 : ℝ)) := by ext y; simp
    rw [h0, Finset.sum_range_zero]
    exact hasDerivAt_const v (0 : ℝ)
  | n + 1, v => by
    have ih := hasDerivAt_taylorPolyAux g n v
    have hpow := hasDerivAt_pow (n + 1) v
    rw [Nat.add_sub_cancel] at hpow
    have hterm_raw :
        HasDerivAt (fun y : ℝ => (g n * y ^ (n + 1)) / ((n + 1).factorial : ℝ))
          ((g n * (((n + 1 : Nat) : ℝ) * v ^ n)) / ((n + 1).factorial : ℝ)) v :=
      (hpow.const_mul (g n)).div_const ((n + 1).factorial : ℝ)
    have hderiv_eq :
        (g n * (((n + 1 : Nat) : ℝ) * v ^ n)) / ((n + 1).factorial : ℝ) =
          g n * v ^ n / (n.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
      have hn1 : ((n + 1 : Nat) : ℝ) ≠ 0 := by positivity
      have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      field_simp [hn1, hnf]
    rw [hderiv_eq] at hterm_raw
    have hsum := ih.add hterm_raw
    have hfun_eq :
        ((fun y : ℝ => ∑ m ∈ Finset.range n, g m * y ^ (m + 1) / ((m + 1).factorial : ℝ)) +
         (fun y : ℝ => g n * y ^ (n + 1) / ((n + 1).factorial : ℝ))) =
        (fun y : ℝ => ∑ m ∈ Finset.range (n + 1), g m * y ^ (m + 1) / ((m + 1).factorial : ℝ)) := by
      ext y; simp only [Pi.add_apply]; exact (Finset.sum_range_succ _ n).symm
    rw [hfun_eq, ← Finset.sum_range_succ (fun m => g m * v ^ m / (m.factorial : ℝ)) n] at hsum
    exact hsum

theorem hasDerivAt_taylorRem {f : Nat → ℝ → ℝ}
    (hf : ∀ k x, HasDerivAt (f k) (f (k + 1) x) x) (n : Nat) (x₀ v : ℝ) :
    HasDerivAt (taylorRem f (n + 1) x₀) (taylorRem (fun k => f (k + 1)) n x₀ v) v := by
  have hf0 : HasDerivAt (fun y : ℝ => f 0 (x₀ + y)) (f 1 (x₀ + v)) v := by
    have hshift := (hasDerivAt_const v x₀).add (hasDerivAt_id v)
    have hs_fn : ((fun _ : ℝ => x₀) + id) = (fun y : ℝ => x₀ + y) := rfl
    rw [hs_fn, zero_add] at hshift
    have hcomp := (hf 0 (x₀ + v)).comp v hshift
    have hc_fn : (f 0 ∘ fun y : ℝ => x₀ + y) = (fun y : ℝ => f 0 (x₀ + y)) := rfl
    rw [hc_fn, mul_one] at hcomp
    exact hcomp
  have hpoly :
      HasDerivAt
        (fun y : ℝ => ∑ m ∈ Finset.range (n + 1), f m x₀ * y ^ m / (m.factorial : ℝ))
        (∑ m ∈ Finset.range n, f (m + 1) x₀ * v ^ m / (m.factorial : ℝ)) v := by
    have h1 := (hasDerivAt_taylorPolyAux (fun m => f (m + 1) x₀) n v).add
      (hasDerivAt_const v (f 0 x₀))
    have hfun :
        ((fun y : ℝ => ∑ m ∈ Finset.range n, f (m + 1) x₀ * y ^ (m + 1) / ((m + 1).factorial : ℝ)) +
         (fun _ : ℝ => f 0 x₀)) =
        (fun y : ℝ => ∑ m ∈ Finset.range (n + 1), f m x₀ * y ^ m / (m.factorial : ℝ)) := by
      ext y; simp only [Pi.add_apply]
      rw [Finset.sum_range_succ' (fun m => f m x₀ * y ^ m / (m.factorial : ℝ)) n]; simp
    rw [hfun, add_zero] at h1
    exact h1
  have hsub := hf0.sub hpoly
  have htr_fn :
      ((fun y : ℝ => f 0 (x₀ + y)) -
       (fun y : ℝ => ∑ m ∈ Finset.range (n + 1), f m x₀ * y ^ m / (m.factorial : ℝ))) =
      taylorRem f (n + 1) x₀ := rfl
  rw [htr_fn] at hsub
  exact hsub

theorem taylorRem_zero (f : Nat → ℝ → ℝ) (n : Nat) (x₀ : ℝ) :
    taylorRem f (n + 1) x₀ 0 = 0 := by
  unfold taylorRem; rw [add_zero, Finset.sum_range_succ' _ n]; simp

theorem abs_taylorRem_le_nonneg :
    ∀ (n : Nat) {f : Nat → ℝ → ℝ},
      (∀ k x, HasDerivAt (f k) (f (k + 1) x) x) →
      ∀ {x₀ v M : ℝ}, 0 ≤ v → 0 ≤ M →
      (∀ u ∈ Set.Icc (0 : ℝ) v, |f n (x₀ + u)| ≤ M) →
      |taylorRem f n x₀ v| ≤ M * v ^ n / (n.factorial : ℝ)
  | 0, f, _, x₀, v, M, hv, _, hM => by
    have hv_mem : v ∈ Set.Icc (0 : ℝ) v := ⟨hv, le_rfl⟩
    simpa [taylorRem] using hM v hv_mem
  | n + 1, f, hf, x₀, v, M, hv, hM_nn, hM => by
    let f' : Nat → ℝ → ℝ := fun k => f (k + 1)
    have hf' : ∀ k x, HasDerivAt (f' k) (f' (k + 1) x) x := fun k x => hf (k + 1) x
    have hIH : ∀ u ∈ Set.Icc (0 : ℝ) v,
        |taylorRem f' n x₀ u| ≤ M * u ^ n / (n.factorial : ℝ) := by
      intro u hu
      refine abs_taylorRem_le_nonneg n hf' hu.1 hM_nn fun w hw => ?_
      exact hM w ⟨hw.1, hw.2.trans hu.2⟩
    let B : ℝ → ℝ := fun y => M * y ^ (n + 1) / ((n + 1).factorial : ℝ)
    have hB_deriv : ∀ y : ℝ, HasDerivAt B (M * y ^ n / (n.factorial : ℝ)) y := by
      intro y
      have hpow := hasDerivAt_pow (n + 1) y
      rw [Nat.add_sub_cancel] at hpow
      have hraw := (hpow.const_mul M).div_const ((n + 1).factorial : ℝ)
      have heq : (M * (((n + 1 : Nat) : ℝ) * y ^ n)) / ((n + 1).factorial : ℝ) =
          M * y ^ n / (n.factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
        have hn1 : ((n + 1 : Nat) : ℝ) ≠ 0 := by positivity
        have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
        field_simp [hn1, hnf]
      rwa [heq] at hraw
    have hUpper_deriv : ∀ y : ℝ,
        HasDerivAt (fun z => B z - taylorRem f (n + 1) x₀ z)
          (M * y ^ n / (n.factorial : ℝ) - taylorRem f' n x₀ y) y := by
      intro y
      have h := (hB_deriv y).sub (hasDerivAt_taylorRem hf n x₀ y)
      have hfn : (B - taylorRem f (n + 1) x₀) = (fun z => B z - taylorRem f (n + 1) x₀ z) := rfl
      rwa [hfn] at h
    have hLower_deriv : ∀ y : ℝ,
        HasDerivAt (fun z => B z + taylorRem f (n + 1) x₀ z)
          (M * y ^ n / (n.factorial : ℝ) + taylorRem f' n x₀ y) y := by
      intro y
      have h := (hB_deriv y).add (hasDerivAt_taylorRem hf n x₀ y)
      have hfn : (B + taylorRem f (n + 1) x₀) = (fun z => B z + taylorRem f (n + 1) x₀ z) := rfl
      rwa [hfn] at h
    have hUpper_diff : Differentiable ℝ (fun z => B z - taylorRem f (n + 1) x₀ z) :=
      fun y => (hUpper_deriv y).differentiableAt
    have hLower_diff : Differentiable ℝ (fun z => B z + taylorRem f (n + 1) x₀ z) :=
      fun y => (hLower_deriv y).differentiableAt
    have hUpper_mono : MonotoneOn (fun z => B z - taylorRem f (n + 1) x₀ z) (Set.Icc 0 v) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 v)
        hUpper_diff.continuous.continuousOn hUpper_diff.differentiableOn ?_
      intro y hy; rw [(hUpper_deriv y).deriv]
      have hb := (abs_le.mp (hIH y (interior_subset hy))).2
      linarith only [hb]
    have hLower_mono : MonotoneOn (fun z => B z + taylorRem f (n + 1) x₀ z) (Set.Icc 0 v) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 v)
        hLower_diff.continuous.continuousOn hLower_diff.differentiableOn ?_
      intro y hy; rw [(hLower_deriv y).deriv]
      have hb := (abs_le.mp (hIH y (interior_subset hy))).1
      linarith only [hb]
    have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) v := ⟨le_rfl, hv⟩
    have hv_mem : v ∈ Set.Icc (0 : ℝ) v := ⟨hv, le_rfl⟩
    have hU : B 0 - taylorRem f (n + 1) x₀ 0 ≤ B v - taylorRem f (n + 1) x₀ v :=
      hUpper_mono h0_mem hv_mem hv
    have hL : B 0 + taylorRem f (n + 1) x₀ 0 ≤ B v + taylorRem f (n + 1) x₀ v :=
      hLower_mono h0_mem hv_mem hv
    have hB0 : B 0 = 0 := by simp [B]
    rw [hB0, taylorRem_zero] at hU hL
    rw [abs_le]; exact ⟨by linarith only [hL], by linarith only [hU]⟩

theorem abs_taylorRem_le (n : Nat) {f : Nat → ℝ → ℝ}
    (hf : ∀ k x, HasDerivAt (f k) (f (k + 1) x) x)
    {x₀ v M : ℝ} (hM_nn : 0 ≤ M)
    (hM : ∀ x ∈ Set.Icc (min x₀ (x₀ + v)) (max x₀ (x₀ + v)), |f n x| ≤ M) :
    |taylorRem f n x₀ v| ≤ M * |v| ^ n / (n.factorial : ℝ) := by
  rcases le_or_gt 0 v with hv | hv
  · rw [abs_of_nonneg hv]
    refine abs_taylorRem_le_nonneg n hf hv hM_nn fun u hu => ?_
    refine hM (x₀ + u) ⟨?_, ?_⟩
    · exact (min_le_left _ _).trans (by linarith only [hu.1])
    · exact (by linarith only [hu.2] : x₀ + u ≤ x₀ + v).trans (le_max_right _ _)
  · let fNeg : Nat → ℝ → ℝ := fun k y => (-1 : ℝ) ^ k * f k (-y)
    have hfNeg : ∀ k y, HasDerivAt (fNeg k) (fNeg (k + 1) y) y := by
      intro k y
      have hcomp := (hf k (-y)).comp y (hasDerivAt_neg y)
      have hc_fn : (f k ∘ Neg.neg) = (fun z : ℝ => f k (-z)) := rfl
      rw [hc_fn] at hcomp
      have hmul := hcomp.const_mul ((-1 : ℝ) ^ k)
      have hval : (-1 : ℝ) ^ k * (f (k + 1) (-y) * (-1)) = fNeg (k + 1) y := by
        dsimp [fNeg]; rw [pow_succ]; ring
      rwa [hval] at hmul
    have hw : 0 ≤ -v := by linarith only [hv]
    have hbound := abs_taylorRem_le_nonneg n hfNeg (x₀ := -x₀) (v := -v) (M := M) hw hM_nn
      (fun u hu => by
        dsimp [fNeg]
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, neg_add_eq_sub, ← neg_sub,
          neg_neg]
        refine hM (x₀ - u) ⟨?_, ?_⟩
        · exact (min_le_right _ _).trans (by linarith only [hu.2])
        · exact (by linarith only [hu.1] : x₀ - u ≤ x₀).trans (le_max_left _ _))
    have hrem_eq : taylorRem fNeg n (-x₀) (-v) = taylorRem f n x₀ v := by
      unfold taylorRem; dsimp [fNeg]
      have h0 : (1 : ℝ) * f 0 (-(-x₀ + -v)) = f 0 (x₀ + v) := by ring_nf
      have hsum :
          (∑ m ∈ Finset.range n, ((-1 : ℝ) ^ m * f m (- -x₀)) * (-v) ^ m / (m.factorial : ℝ)) =
          (∑ m ∈ Finset.range n, f m x₀ * v ^ m / (m.factorial : ℝ)) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        have hterm : ((-1 : ℝ) ^ m * f m (- -x₀)) * (-v) ^ m = f m x₀ * v ^ m := by
          rw [neg_neg]
          calc ((-1 : ℝ) ^ m * f m x₀) * (-v) ^ m
            _ = f m x₀ * ((-1 : ℝ) ^ m * (-v) ^ m) := by ring
            _ = f m x₀ * ((-1 : ℝ) * (-v)) ^ m := by rw [← mul_pow]
            _ = f m x₀ * v ^ m := by rw [show (-1 : ℝ) * (-v) = v by ring]
        rw [hterm]
      rw [pow_zero] at *; linarith only [h0, hsum]
    rw [hrem_eq, ← abs_of_pos (neg_pos.mpr hv)] at hbound
    simpa [abs_neg] using hbound

/-! ### Trigonometric Derivative Chain and Taylor Polynomial Enclosures -/

/-- Periodic derivative chain of `Real.sin`: `sin, cos, -sin, -cos`. -/
def sinSeq (k : Nat) (x : ℝ) : ℝ :=
  match k % 4 with
  | 0 => Real.sin x
  | 1 => Real.cos x
  | 2 => -Real.sin x
  | _ => -Real.cos x

theorem sinSeq_mod_four (k : Nat) (x : ℝ) : sinSeq (k % 4) x = sinSeq k x := by
  unfold sinSeq; rw [Nat.mod_mod]

theorem sinSeq_mod_four_succ (k : Nat) (x : ℝ) : sinSeq (k % 4 + 1) x = sinSeq (k + 1) x := by
  unfold sinSeq; rw [show (k % 4 + 1) % 4 = (k + 1) % 4 by omega]

theorem hasDerivAt_sinSeq (k : Nat) (x : ℝ) :
    HasDerivAt (sinSeq k) (sinSeq (k + 1) x) x := by
  have hlt : k % 4 < 4 := Nat.mod_lt k (by norm_num)
  rcases h : k % 4 with _ | _ | _ | _ | m
  · have h1 : (k + 1) % 4 = 1 := by omega
    have hfn : sinSeq k = Real.sin := by ext y; unfold sinSeq; simp [h]
    have hval : sinSeq (k + 1) x = Real.cos x := by unfold sinSeq; simp [h1]
    rw [hfn, hval]; exact Real.hasDerivAt_sin x
  · have h1 : (k + 1) % 4 = 2 := by omega
    have hfn : sinSeq k = Real.cos := by ext y; unfold sinSeq; simp [h]
    have hval : sinSeq (k + 1) x = -Real.sin x := by unfold sinSeq; simp [h1]
    rw [hfn, hval]; exact Real.hasDerivAt_cos x
  · have h1 : (k + 1) % 4 = 3 := by omega
    have hfn : sinSeq k = -Real.sin := by ext y; unfold sinSeq; simp [h]
    have hval : sinSeq (k + 1) x = -Real.cos x := by unfold sinSeq; simp [h1]
    rw [hfn, hval]; exact (Real.hasDerivAt_sin x).neg
  · have h1 : (k + 1) % 4 = 0 := by omega
    have hfn : sinSeq k = -Real.cos := by ext y; unfold sinSeq; simp [h]
    have hval : sinSeq (k + 1) x = Real.sin x := by unfold sinSeq; simp [h1]
    rw [hfn, hval]; have hneg := (Real.hasDerivAt_cos x).neg; rw [neg_neg] at hneg; exact hneg
  · omega

theorem abs_sinSeq_le_one (k : Nat) (x : ℝ) : |sinSeq k x| ≤ 1 := by
  have hlt : k % 4 < 4 := Nat.mod_lt k (by norm_num)
  unfold sinSeq
  rcases h : k % 4 with _ | _ | _ | _ | m
  · exact Real.abs_sin_le_one x
  · exact Real.abs_cos_le_one x
  · simpa using Real.abs_sin_le_one x
  · simpa using Real.abs_cos_le_one x
  · omega

theorem sin_add_nat_mul_pi_div_two :
    ∀ (q : Nat) (y : ℝ),
      Real.sin (y + (q : ℝ) * (Real.pi / 2)) = sinSeq q y ∧
      Real.cos (y + (q : ℝ) * (Real.pi / 2)) = sinSeq (q + 1) y
  | 0, y => by simp [sinSeq]
  | q + 1, y => by
    rcases sin_add_nat_mul_pi_div_two q y with ⟨hsin, hcos⟩
    let w : ℝ := y + (q : ℝ) * (Real.pi / 2)
    have harg : y + ((q + 1 : Nat) : ℝ) * (Real.pi / 2) = w + Real.pi / 2 := by
      dsimp [w]; push_cast; ring
    have hs_step : Real.sin (w + Real.pi / 2) = Real.cos w := by
      rw [Real.sin_add w (Real.pi / 2), Real.sin_pi_div_two, Real.cos_pi_div_two]; ring
    have hc_step : Real.cos (w + Real.pi / 2) = -Real.sin w := by
      rw [Real.cos_add w (Real.pi / 2), Real.sin_pi_div_two, Real.cos_pi_div_two]; ring
    rw [harg, hs_step, hc_step]
    refine ⟨hcos, ?_⟩
    change -Real.sin (y + (q : ℝ) * (Real.pi / 2)) = sinSeq (q + 1 + 1) y
    rw [hsin]
    have hlt : q % 4 < 4 := Nat.mod_lt q (by norm_num)
    unfold sinSeq
    rcases h : q % 4 with _ | _ | _ | _ | m
    · simp [show (q + 1 + 1) % 4 = 2 by omega]
    · simp [show (q + 1 + 1) % 4 = 3 by omega]
    · simp [show (q + 1 + 1) % 4 = 0 by omega]
    · simp [show (q + 1 + 1) % 4 = 1 by omega]
    · omega

/-- Degree-10 Maclaurin polynomial of `Real.cos`. -/
def cosPoly10 (z : ℝ) : ℝ :=
  1 - z ^ 2 / 2 + z ^ 4 / 24 - z ^ 6 / 720 + z ^ 8 / 40320 - z ^ 10 / 3628800

/-- Degree-11 Maclaurin polynomial of `Real.sin`. -/
def sinPoly11 (z : ℝ) : ℝ :=
  z * (1 - z ^ 2 / 6 + z ^ 4 / 120 - z ^ 6 / 5040 + z ^ 8 / 362880 - z ^ 10 / 39916800)

/-- Degree-16 Maclaurin polynomial of `Real.cos`. -/
def cosPoly16 (z : ℝ) : ℝ :=
  1 - z ^ 2 / 2 + z ^ 4 / 24 - z ^ 6 / 720 + z ^ 8 / 40320 - z ^ 10 / 3628800 +
    z ^ 12 / 479001600 - z ^ 14 / 87178291200 + z ^ 16 / 20922789888000

theorem abs_cos_sub_cosPoly10_all (z : ℝ) :
    |Real.cos z - cosPoly10 z| ≤ z ^ 12 / 479001600 := by
  have h := abs_taylorRem_le 12 (f := fun k => sinSeq (k + 1))
    (fun k x => hasDerivAt_sinSeq (k + 1) x) (x₀ := 0) (v := z) (M := 1)
    zero_le_one (fun x _ => abs_sinSeq_le_one 13 x)
  have habs12 : |z| ^ 12 = z ^ 12 := by
    have : |z| ^ 12 = (|z| ^ 2) ^ 6 := by ring
    rw [this, sq_abs]; ring
  rw [habs12, one_mul] at h
  dsimp only [taylorRem] at h
  have hpoly : (∑ m ∈ Finset.range 12, sinSeq (m + 1) 0 * z ^ m / (m.factorial : ℝ)) =
      cosPoly10 z := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, sinSeq,
      Real.sin_zero, Real.cos_zero, Nat.factorial]
    unfold cosPoly10; norm_num; ring
  have hf0 : sinSeq 1 (0 + z) = Real.cos z := by simp [sinSeq]
  have hfac : (Nat.factorial 12 : ℝ) = 479001600 := by norm_num [Nat.factorial]
  rwa [hf0, hpoly, hfac] at h

theorem abs_sin_sub_sinPoly11_le {z : ℝ} (hz0 : 0 ≤ z) :
    |Real.sin z - sinPoly11 z| ≤ z ^ 13 / 6227020800 := by
  have h := abs_taylorRem_le 13 hasDerivAt_sinSeq (x₀ := 0) (v := z) (M := 1)
    zero_le_one (fun x _ => abs_sinSeq_le_one 13 x)
  rw [abs_of_nonneg hz0, one_mul] at h
  dsimp only [taylorRem] at h
  have hpoly : (∑ m ∈ Finset.range 13, sinSeq m 0 * z ^ m / (m.factorial : ℝ)) =
      sinPoly11 z := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, sinSeq,
      Real.sin_zero, Real.cos_zero, Nat.factorial]
    unfold sinPoly11; norm_num; ring
  have hf0 : sinSeq 0 (0 + z) = Real.sin z := by simp [sinSeq]
  have hfac : (Nat.factorial 13 : ℝ) = 6227020800 := by norm_num [Nat.factorial]
  rwa [hf0, hpoly, hfac] at h

theorem abs_cos_sub_cosPoly16_all (z : ℝ) :
    |Real.cos z - cosPoly16 z| ≤ z ^ 18 / 6402373705728000 := by
  have h := abs_taylorRem_le 18 (f := fun k => sinSeq (k + 1))
    (fun k x => hasDerivAt_sinSeq (k + 1) x) (x₀ := 0) (v := z) (M := 1)
    zero_le_one (fun x _ => abs_sinSeq_le_one 19 x)
  have habs18 : |z| ^ 18 = z ^ 18 := by
    have : |z| ^ 18 = (|z| ^ 2) ^ 9 := by ring
    rw [this, sq_abs]; ring
  rw [habs18, one_mul] at h
  dsimp only [taylorRem] at h
  have hpoly : (∑ m ∈ Finset.range 18, sinSeq (m + 1) 0 * z ^ m / (m.factorial : ℝ)) =
      cosPoly16 z := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, sinSeq,
      Real.sin_zero, Real.cos_zero, Nat.factorial]
    unfold cosPoly16; norm_num; ring
  have hf0 : sinSeq 1 (0 + z) = Real.cos z := by simp [sinSeq]
  have hfac : (Nat.factorial 18 : ℝ) = 6402373705728000 := by norm_num [Nat.factorial]
  rwa [hf0, hpoly, hfac] at h

theorem pi_half_hi_bounds :
    (PI_HALF_HI : ℝ) < (Real.pi / 2) * (B_HI : ℝ) ∧
    (Real.pi / 2) * (B_HI : ℝ) < (PI_HALF_HI : ℝ) + 1 := by
  have hgt := Real.pi_gt_d20
  have hlt := Real.pi_lt_d20
  unfold PI_HALF_HI B_HI
  constructor <;> linarith only [hgt, hlt]

/-! ### Fixed-Point `2^31`-Scale Horner Step and Stage Bounds -/

/-- One-step error propagation for an alternating `2^31`-scale `Nat` Horner stage
`next = B_LO - (u * c) / (d * B_LO)` against `CNext = B_LO - (U * C) / (d * B_LO)`. -/
theorem horner_step_bound {m : Nat} {u c next d den : Nat} {U C CNext dR : ℝ}
    (hnext : B_LO - (u * c) / den = next)
    (hCNext : (B_LO : ℝ) - (U * C) / (dR * (B_LO : ℝ)) = CNext)
    (hm : 1 ≤ m) (hd : m ≤ d) (hdR_eq : dR = (d : ℝ)) (hden : den = d * B_LO)
    (hu_le : u ≤ m * B_LO) (hc_le : c ≤ B_LO)
    (hUu : |U - (u : ℝ)| ≤ 1)
    (hC_bounds : 0 ≤ C ∧ C ≤ (B_LO : ℝ))
    (hcC : |(c : ℝ) - C| ≤ 2) :
    next ≤ B_LO ∧
    |(next : ℝ) - CNext| ≤ 1 + ((1 + 2 * (m : ℝ)) : ℝ) / dR := by
  subst hnext hCNext hdR_eq hden
  refine ⟨Nat.sub_le _ _, ?_⟩
  have hBpos : 0 < B_LO := by unfold B_LO; norm_num
  have hd_pos_nat : 0 < d := by omega
  have hdB_pos : 0 < d * B_LO := Nat.mul_pos hd_pos_nat hBpos
  have hno_underflow : (u * c) / (d * B_LO) ≤ B_LO := by
    have h1 : u * c ≤ (m * B_LO) * B_LO := Nat.mul_le_mul hu_le hc_le
    have h2 : (m * B_LO) * B_LO ≤ B_LO * (d * B_LO) := by
      have hmd : m * B_LO ≤ d * B_LO := Nat.mul_le_mul_right B_LO hd
      calc (m * B_LO) * B_LO = B_LO * (m * B_LO) := Nat.mul_comm _ _
        _ ≤ B_LO * (d * B_LO) := Nat.mul_le_mul_left B_LO hmd
    have hdiv := Nat.div_le_div_right (h1.trans h2) (c := d * B_LO)
    rwa [Nat.mul_div_cancel B_LO hdB_pos] at hdiv
  rw [Nat.cast_sub hno_underflow]
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos_nat
  have hBLO : (0 : ℝ) < (B_LO : ℝ) := by exact_mod_cast hBpos
  have hdBR : (0 : ℝ) < (d : ℝ) * (B_LO : ℝ) := mul_pos hd_pos hBLO
  have ⟨ht0, ht1⟩ := nat_div_sub_le_one (u * c) (d * B_LO) hdB_pos
  rw [Nat.cast_mul u c, Nat.cast_mul d B_LO] at ht0 ht1
  have hdiff_eq :
      ((B_LO : ℝ) - (((u * c) / (d * B_LO) : Nat) : ℝ)) -
        ((B_LO : ℝ) - (U * C) / ((d : ℝ) * (B_LO : ℝ))) =
      ((u : ℝ) * (c : ℝ) / ((d : ℝ) * (B_LO : ℝ)) - (((u * c) / (d * B_LO) : Nat) : ℝ)) +
      (U * C - (u : ℝ) * (c : ℝ)) / ((d : ℝ) * (B_LO : ℝ)) := by ring
  rw [hdiff_eq]
  have huR_le : (u : ℝ) ≤ (m : ℝ) * (B_LO : ℝ) := by exact_mod_cast hu_le
  have hC_abs : |C| = C := abs_of_nonneg hC_bounds.1
  have hu_abs : |(u : ℝ)| = (u : ℝ) := abs_of_nonneg (Nat.cast_nonneg u)
  have hprod_diff : |U * C - (u : ℝ) * (c : ℝ)| ≤ (1 + 2 * (m : ℝ)) * (B_LO : ℝ) := by
    have hsplit : U * C - (u : ℝ) * (c : ℝ) = (U - (u : ℝ)) * C + (u : ℝ) * (C - (c : ℝ)) := by ring
    rw [hsplit]
    calc |(U - (u : ℝ)) * C + (u : ℝ) * (C - (c : ℝ))|
      _ ≤ |(U - (u : ℝ)) * C| + |(u : ℝ) * (C - (c : ℝ))| := abs_add_le _ _
      _ = |U - (u : ℝ)| * |C| + |(u : ℝ)| * |C - (c : ℝ)| := by rw [abs_mul, abs_mul]
      _ ≤ 1 * (B_LO : ℝ) + ((m : ℝ) * (B_LO : ℝ)) * 2 := by
          rw [hC_abs, hu_abs, abs_sub_comm C (c : ℝ)]
          refine add_le_add (mul_le_mul hUu hC_bounds.2 hC_bounds.1 zero_le_one) ?_
          exact mul_le_mul huR_le hcC (abs_nonneg _) (by positivity)
      _ = (1 + 2 * (m : ℝ)) * (B_LO : ℝ) := by ring
  have hq : |(U * C - (u : ℝ) * (c : ℝ)) / ((d : ℝ) * (B_LO : ℝ))| ≤ (1 + 2 * (m : ℝ)) / (d : ℝ) := by
    rw [abs_div, abs_of_pos hdBR]
    have : (1 + 2 * (m : ℝ)) * (B_LO : ℝ) / ((d : ℝ) * (B_LO : ℝ)) = (1 + 2 * (m : ℝ)) / (d : ℝ) := by
      field_simp [hd_pos.ne', hBLO.ne']
    rw [← this]
    exact div_le_div_of_nonneg_right hprod_diff hdBR.le
  calc |((u : ℝ) * (c : ℝ) / ((d : ℝ) * (B_LO : ℝ)) - (((u * c) / (d * B_LO) : Nat) : ℝ)) +
          (U * C - (u : ℝ) * (c : ℝ)) / ((d : ℝ) * (B_LO : ℝ))|
    _ ≤ |(u : ℝ) * (c : ℝ) / ((d : ℝ) * (B_LO : ℝ)) - (((u * c) / (d * B_LO) : Nat) : ℝ)| +
          |(U * C - (u : ℝ) * (c : ℝ)) / ((d : ℝ) * (B_LO : ℝ))| := abs_add_le _ _
    _ ≤ 1 + (1 + 2 * (m : ℝ)) / (d : ℝ) := by
        rw [abs_of_nonneg ht0]; exact add_le_add ht1 hq

/-- Range invariant `0 ≤ CNext ≤ B_LO` for one real Horner stage `CNext = B_LO - U * C / (d * B_LO)`. -/
theorem horner_stage_bounds {m U C CNext d : ℝ}
    (hCNext : (B_LO : ℝ) - (U * C) / (d * (B_LO : ℝ)) = CNext)
    (hm0 : 0 < m) (hd : m ≤ d) (hB : 0 < (B_LO : ℝ))
    (hU0 : 0 ≤ U) (hU1 : U ≤ m * (B_LO : ℝ))
    (hC0 : 0 ≤ C) (hC1 : C ≤ (B_LO : ℝ)) :
    0 ≤ CNext ∧ CNext ≤ (B_LO : ℝ) := by
  subst hCNext
  have hd_pos : 0 < d := lt_of_lt_of_le hm0 hd
  have hdB : 0 < d * (B_LO : ℝ) := mul_pos hd_pos hB
  have hnn : 0 ≤ (U * C) / (d * (B_LO : ℝ)) := div_nonneg (mul_nonneg hU0 hC0) hdB.le
  have hub : (U * C) / (d * (B_LO : ℝ)) ≤ (B_LO : ℝ) := by
    rw [div_le_iff₀ hdB]
    have h1 : U * C ≤ (m * (B_LO : ℝ)) * (B_LO : ℝ) :=
      mul_le_mul hU1 hC1 hC0 (mul_pos hm0 hB).le
    have h2 : m * ((B_LO : ℝ) * (B_LO : ℝ)) ≤ d * ((B_LO : ℝ) * (B_LO : ℝ)) :=
      mul_le_mul_of_nonneg_right hd (by positivity)
    linarith only [h1, h2]
  exact ⟨by linarith only [hub], by linarith only [hnn]⟩

/-! ### Certified Soundness of `evalFromU` and `evalSinCosNat` -/

private theorem real_cos_horner_chain (z : ℝ) :
    ∃ (C4 C3 C2 C1 C0 : ℝ),
      (B_LO : ℝ) - ((B_LO : ℝ) * z ^ 2) / 90 = C4 ∧
      (B_LO : ℝ) - (((B_LO : ℝ) * z ^ 2) * C4) / ((56 : ℝ) * (B_LO : ℝ)) = C3 ∧
      (B_LO : ℝ) - (((B_LO : ℝ) * z ^ 2) * C3) / ((30 : ℝ) * (B_LO : ℝ)) = C2 ∧
      (B_LO : ℝ) - (((B_LO : ℝ) * z ^ 2) * C2) / ((12 : ℝ) * (B_LO : ℝ)) = C1 ∧
      (B_LO : ℝ) - (((B_LO : ℝ) * z ^ 2) * C1) / ((2 : ℝ) * (B_LO : ℝ)) = C0 ∧
      C0 = (B_LO : ℝ) * cosPoly10 z := by
  refine ⟨_, _, _, _, _, rfl, rfl, rfl, rfl, rfl, ?_⟩
  unfold B_LO cosPoly10; push_cast; ring

private theorem real_sin_horner_chain (yAbs : Nat) :
    let z : ℝ := (yAbs : ℝ) / (B_LO : ℝ)
    ∃ (S4 S3 S2 S1 S0 : ℝ),
      (B_LO : ℝ) - ((B_LO : ℝ) * z ^ 2) / 110 = S4 ∧
      (B_LO : ℝ) - (((B_LO : ℝ) * z ^ 2) * S4) / ((72 : ℝ) * (B_LO : ℝ)) = S3 ∧
      (B_LO : ℝ) - (((B_LO : ℝ) * z ^ 2) * S3) / ((42 : ℝ) * (B_LO : ℝ)) = S2 ∧
      (B_LO : ℝ) - (((B_LO : ℝ) * z ^ 2) * S2) / ((20 : ℝ) * (B_LO : ℝ)) = S1 ∧
      (B_LO : ℝ) - (((B_LO : ℝ) * z ^ 2) * S1) / ((6 : ℝ) * (B_LO : ℝ)) = S0 ∧
      ((yAbs : ℝ) * S0) / (B_LO : ℝ) = (B_LO : ℝ) * sinPoly11 z := by
  dsimp only; refine ⟨_, _, _, _, _, rfl, rfl, rfl, rfl, rfl, ?_⟩
  unfold B_LO sinPoly11; push_cast; ring

private theorem evalFromU_unpack (quad : Nat) (yNeg : Bool) {yAbs : Nat} (u : Nat)
    (hok : (evalFromU quad yNeg yAbs u).ok = true) :
    yAbs ≤ 1687000000 ∧
    ∃ (c4 c3 c2 c1 c0 s4 s3 s2 s1 s0 sVal : Nat),
      B_LO - u / 90 = c4 ∧
      B_LO - (u * c4) / 120259084288 = c3 ∧
      B_LO - (u * c3) / 64424509440 = c2 ∧
      B_LO - (u * c2) / 25769803776 = c1 ∧
      B_LO - (u * c1) / 4294967296 = c0 ∧
      B_LO - u / 110 = s4 ∧
      B_LO - (u * s4) / 154618822656 = s3 ∧
      B_LO - (u * s3) / 90194313216 = s2 ∧
      B_LO - (u * s2) / 42949672960 = s1 ∧
      B_LO - (u * s1) / 12884901888 = s0 ∧
      (yAbs * s0) / B_LO = sVal ∧
      evalFromU quad yNeg yAbs u =
        match quad with
        | 0 => ⟨true, yNeg, sVal, false, c0⟩
        | 1 => ⟨true, false, c0, !yNeg, sVal⟩
        | 2 => ⟨true, !yNeg, sVal, true, c0⟩
        | _ => ⟨true, true, c0, yNeg, sVal⟩ := by
  by_cases hy : yAbs ≤ 1687000000
  · have hy_ble : Nat.ble yAbs 1687000000 = true := Nat.ble_eq.mpr hy
    refine ⟨hy, _, _, _, _, _, _, _, _, _, _, _,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    unfold evalFromU
    simp only [hy_ble, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      nat_sub_def, nat_div_def, nat_mul_def]
    rcases quad with _ | _ | _ | _ <;> rfl
  · exfalso
    have hy_ble : Nat.ble yAbs 1687000000 = false :=
      Bool.eq_false_iff.mpr (fun h => hy (Nat.ble_eq.mp h))
    unfold evalFromU at hok; simp [hy_ble] at hok

private theorem evalSinCosNat_unpack (tGrid rHi t0Num : Nat)
    (hok : (evalSinCosNat tGrid rHi t0Num).ok = true) :
    ∃ (xHi q : Nat) (yNeg : Bool) (diffHi yAbs : Nat),
      (rHi * t0Num) / tGrid = xHi ∧
      (xHi + PI_FOURTH_HI) / PI_HALF_HI = q ∧
      q ≤ 7000 ∧
      (!(Nat.ble (q * PI_HALF_HI) xHi)) = yNeg ∧
      (if yNeg then q * PI_HALF_HI - xHi else xHi - q * PI_HALF_HI) = diffHi ∧
      diffHi / HI_TO_LO = yAbs ∧
      evalSinCosNat tGrid rHi t0Num = evalFromU (q % 4) yNeg yAbs ((yAbs * yAbs) / B_LO) := by
  let xHi : Nat := (rHi * t0Num) / tGrid
  let q : Nat := (xHi + PI_FOURTH_HI) / PI_HALF_HI
  have hdef : evalSinCosNat tGrid rHi t0Num = evalFromQ xHi q (q * PI_HALF_HI) := rfl
  rw [hdef] at hok ⊢
  by_cases hq : q ≤ 7000
  · clear hok
    have hq_ble : Nat.ble q 7000 = true := Nat.ble_eq.mpr hq
    refine ⟨xHi, q, _, _, _, rfl, rfl, hq, rfl, rfl, rfl, ?_⟩
    unfold evalFromQ
    simp only [hq_ble, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      nat_mod_def, nat_div_def, nat_mul_def, nat_sub_def]
  · exfalso
    have hq_ble : Nat.ble q 7000 = false :=
      Bool.eq_false_iff.mpr (fun h => hq (Nat.ble_eq.mp h))
    unfold evalFromQ at hok; simp [hq_ble] at hok

theorem evalFromU_quad_sound (quad : Nat) (yNeg : Bool) {yAbs : Nat}
    (hquad : quad < 4)
    (hok : (evalFromU quad yNeg yAbs ((yAbs * yAbs) / B_LO)).ok = true) :
    let sc := evalFromU quad yNeg yAbs ((yAbs * yAbs) / B_LO)
    let ySigned : ℝ := if yNeg then -((yAbs : ℝ) / (B_LO : ℝ)) else (yAbs : ℝ) / (B_LO : ℝ)
    sc.sinMag ≤ B_LO ∧
    sc.cosMag ≤ B_LO ∧
    |(sSigned (!sc.sinNeg) sc.sinMag).toReal - (B_LO : ℝ) * sinSeq quad ySigned| ≤ 3.8 ∧
    |(sSigned (!sc.cosNeg) sc.cosMag).toReal - (B_LO : ℝ) * sinSeq (quad + 1) ySigned| ≤ 3.8 := by
  dsimp only
  generalize hu : (yAbs * yAbs) / B_LO = u at hok ⊢
  rcases evalFromU_unpack quad yNeg u hok with
    ⟨hy, c4, c3, c2, c1, c0, s4, s3, s2, s1, s0, sVal,
     hc4, hc3, hc2, hc1, hc0, hs4, hs3, hs2, hs1, hs0, hsVal, heval⟩
  rw [heval]; clear heval
  have hBLO_val : (B_LO : ℝ) = 2147483648 := by unfold B_LO; norm_num
  have hBLO_pos : (0 : ℝ) < (B_LO : ℝ) := by rw [hBLO_val]; norm_num
  generalize hz_def : (yAbs : ℝ) / (B_LO : ℝ) = z
  have hyR : (yAbs : ℝ) ≤ 1687000000 := by exact_mod_cast hy
  have hz0 : 0 ≤ z := by rw [← hz_def]; exact div_nonneg (Nat.cast_nonneg _) hBLO_pos.le
  have hz_ub : z ≤ 4 / 5 := by rw [← hz_def, hBLO_val]; linarith only [hyR]
  have hz2_ub : z ^ 2 ≤ 16 / 25 := by nlinarith only [hz0, hz_ub]
  have hu_le : u ≤ 1 * B_LO := by
    rw [one_mul, ← hu]
    have hsq : yAbs * yAbs ≤ 1687000000 * 1687000000 := Nat.mul_le_mul hy hy
    exact (Nat.div_le_div_right hsq).trans (by unfold B_LO; norm_num)
  generalize hU_def : (B_LO : ℝ) * z ^ 2 = U
  have hU_eq : U = ((yAbs * yAbs : Nat) : ℝ) / (B_LO : ℝ) := by
    rw [← hU_def, ← hz_def]; push_cast; field_simp [hBLO_pos.ne']
  have ⟨hUu0, hUu1⟩ : 0 ≤ U - (u : ℝ) ∧ U - (u : ℝ) ≤ 1 := by
    rw [hU_eq, ← hu]; exact nat_div_sub_le_one (yAbs * yAbs) B_LO (by unfold B_LO; norm_num)
  have hUu_abs : |U - (u : ℝ)| ≤ 1 := by
    rw [abs_le]; exact ⟨by linarith only [hUu0, hUu1], by linarith only [hUu0, hUu1]⟩
  have hU0 : 0 ≤ U := by rw [← hU_def]; positivity
  have hU_le : U ≤ 1 * (B_LO : ℝ) := by rw [one_mul, ← hU_def]; nlinarith only [hz2_ub, hBLO_pos]
  rcases real_cos_horner_chain z with ⟨C4, C3, C2, C1, C0, hC4, hC3, hC2, hC1, hC0, hC0_poly⟩
  rw [hU_def] at hC4 hC3 hC2 hC1 hC0
  have hC4_b : 0 ≤ C4 ∧ C4 ≤ (B_LO : ℝ) := by
    rw [← hC4]; exact ⟨by linarith only [hU0, hU_le], by linarith only [hU0, hU_le]⟩
  have hC3_b := horner_stage_bounds hC3 zero_lt_one (by norm_num) hBLO_pos hU0 hU_le hC4_b.1 hC4_b.2
  have hC2_b := horner_stage_bounds hC2 zero_lt_one (by norm_num) hBLO_pos hU0 hU_le hC3_b.1 hC3_b.2
  have hC1_b := horner_stage_bounds hC1 zero_lt_one (by norm_num) hBLO_pos hU0 hU_le hC2_b.1 hC2_b.2
  have hc4_le : c4 ≤ B_LO := by rw [← hc4]; exact Nat.sub_le _ _
  have hc4_err : |(c4 : ℝ) - C4| ≤ 2 := by
    have hsub : u / 90 ≤ B_LO := (Nat.div_le_self u 90).trans (by simpa using hu_le)
    rw [← hc4, ← hC4, Nat.cast_sub hsub]
    have ⟨hd0, hd1⟩ := nat_div_sub_le_one u 90 (by norm_num)
    rw [abs_le]; exact ⟨by linarith only [hUu0, hUu1, hd0, hd1], by linarith only [hUu0, hUu1, hd0, hd1]⟩
  have hc3_step := horner_step_bound (m := 1) (d := 56) hc3 hC3 le_rfl (by norm_num) (by norm_num)
    (by unfold B_LO; norm_num) hu_le hc4_le hUu_abs hC4_b hc4_err
  have hc2_step := horner_step_bound (m := 1) (d := 30) hc2 hC2 le_rfl (by norm_num) (by norm_num)
    (by unfold B_LO; norm_num) hu_le hc3_step.1 hUu_abs hC3_b (hc3_step.2.trans (by norm_num))
  have hc1_step := horner_step_bound (m := 1) (d := 12) hc1 hC1 le_rfl (by norm_num) (by norm_num)
    (by unfold B_LO; norm_num) hu_le hc2_step.1 hUu_abs hC2_b (hc2_step.2.trans (by norm_num))
  have hc0_step := horner_step_bound (m := 1) (d := 2) hc0 hC0 le_rfl (by norm_num) (by norm_num)
    (by unfold B_LO; norm_num) hu_le hc1_step.1 hUu_abs hC1_b (hc1_step.2.trans (by norm_num))
  rcases real_sin_horner_chain yAbs with ⟨S4, S3, S2, S1, S0, hS4, hS3, hS2, hS1, hS0, hS0_poly⟩
  rw [hz_def, hU_def] at hS4 hS3 hS2 hS1 hS0
  rw [hz_def] at hS0_poly
  have hS4_b : 0 ≤ S4 ∧ S4 ≤ (B_LO : ℝ) := by
    rw [← hS4]; exact ⟨by linarith only [hU0, hU_le], by linarith only [hU0, hU_le]⟩
  have hS3_b := horner_stage_bounds hS3 zero_lt_one (by norm_num) hBLO_pos hU0 hU_le hS4_b.1 hS4_b.2
  have hS2_b := horner_stage_bounds hS2 zero_lt_one (by norm_num) hBLO_pos hU0 hU_le hS3_b.1 hS3_b.2
  have hS1_b := horner_stage_bounds hS1 zero_lt_one (by norm_num) hBLO_pos hU0 hU_le hS2_b.1 hS2_b.2
  have hs4_le : s4 ≤ B_LO := by rw [← hs4]; exact Nat.sub_le _ _
  have hs4_err : |(s4 : ℝ) - S4| ≤ 2 := by
    have hsub : u / 110 ≤ B_LO := (Nat.div_le_self u 110).trans (by simpa using hu_le)
    rw [← hs4, ← hS4, Nat.cast_sub hsub]
    have ⟨hd0, hd1⟩ := nat_div_sub_le_one u 110 (by norm_num)
    rw [abs_le]; exact ⟨by linarith only [hUu0, hUu1, hd0, hd1], by linarith only [hUu0, hUu1, hd0, hd1]⟩
  have hs3_step := horner_step_bound (m := 1) (d := 72) hs3 hS3 le_rfl (by norm_num) (by norm_num)
    (by unfold B_LO; norm_num) hu_le hs4_le hUu_abs hS4_b hs4_err
  have hs2_step := horner_step_bound (m := 1) (d := 42) hs2 hS2 le_rfl (by norm_num) (by norm_num)
    (by unfold B_LO; norm_num) hu_le hs3_step.1 hUu_abs hS3_b (hs3_step.2.trans (by norm_num))
  have hs1_step := horner_step_bound (m := 1) (d := 20) hs1 hS1 le_rfl (by norm_num) (by norm_num)
    (by unfold B_LO; norm_num) hu_le hs2_step.1 hUu_abs hS2_b (hs2_step.2.trans (by norm_num))
  have hs0_step := horner_step_bound (m := 1) (d := 6) hs0 hS0 le_rfl (by norm_num) (by norm_num)
    (by unfold B_LO; norm_num) hu_le hs1_step.1 hUu_abs hS1_b (hs1_step.2.trans (by norm_num))
  have hsVal_le : sVal ≤ B_LO := by
    rw [← hsVal]
    have hyB : yAbs ≤ B_LO := hy.trans (by unfold B_LO; norm_num)
    have hmul : yAbs * s0 ≤ B_LO * B_LO := Nat.mul_le_mul hyB hs0_step.1
    have hBpos : 0 < B_LO := by unfold B_LO; norm_num
    have hdiv := Nat.div_le_div_right hmul (c := B_LO)
    rwa [Nat.mul_div_cancel B_LO hBpos] at hdiv
  have hcos_tay : (B_LO : ℝ) * |Real.cos z - cosPoly10 z| ≤ 1 / 2 := by
    have ht := abs_cos_sub_cosPoly10_all z
    have hz12 : z ^ 12 ≤ (4 / 5 : ℝ) ^ 12 := pow_le_pow_left₀ hz0 hz_ub 12
    have hmul : (B_LO : ℝ) * |Real.cos z - cosPoly10 z| ≤
        (B_LO : ℝ) * ((4 / 5 : ℝ) ^ 12 / 479001600) :=
      mul_le_mul_of_nonneg_left (ht.trans (div_le_div_of_nonneg_right hz12 (by norm_num))) hBLO_pos.le
    rw [hBLO_val] at hmul ⊢; exact hmul.trans (by norm_num)
  have hsin_tay : (B_LO : ℝ) * |Real.sin z - sinPoly11 z| ≤ 1 / 10 := by
    have ht := abs_sin_sub_sinPoly11_le hz0
    have hz13 : z ^ 13 ≤ (4 / 5 : ℝ) ^ 13 := pow_le_pow_left₀ hz0 hz_ub 13
    have hmul : (B_LO : ℝ) * |Real.sin z - sinPoly11 z| ≤
        (B_LO : ℝ) * ((4 / 5 : ℝ) ^ 13 / 6227020800) :=
      mul_le_mul_of_nonneg_left (ht.trans (div_le_div_of_nonneg_right hz13 (by norm_num))) hBLO_pos.le
    rw [hBLO_val] at hmul ⊢; exact hmul.trans (by norm_num)
  have hc0_err : |(c0 : ℝ) - (B_LO : ℝ) * Real.cos z| ≤ 3.8 := by
    have hrewrite : (c0 : ℝ) - (B_LO : ℝ) * Real.cos z =
        ((c0 : ℝ) - C0) - (B_LO : ℝ) * (Real.cos z - cosPoly10 z) := by rw [hC0_poly]; ring
    calc |(c0 : ℝ) - (B_LO : ℝ) * Real.cos z|
      _ = |((c0 : ℝ) - C0) - (B_LO : ℝ) * (Real.cos z - cosPoly10 z)| := by rw [hrewrite]
      _ ≤ |(c0 : ℝ) - C0| + (B_LO : ℝ) * |Real.cos z - cosPoly10 z| := by
          refine (abs_sub _ _).trans ?_; rw [abs_mul, abs_of_pos hBLO_pos]
      _ ≤ (1 + (1 + 2 * (1 : Nat)) / 2) + 1 / 2 := add_le_add hc0_step.2 hcos_tay
      _ ≤ 3.8 := by norm_num
  have hsVal_err : |(sVal : ℝ) - (B_LO : ℝ) * Real.sin z| ≤ 3.8 := by
    have ⟨ht0, ht1⟩ := nat_div_sub_le_one (yAbs * s0) B_LO (by unfold B_LO; norm_num)
    rw [Nat.cast_mul, hsVal] at ht0 ht1
    have hsVal_div : |(sVal : ℝ) - ((yAbs : ℝ) * (s0 : ℝ)) / (B_LO : ℝ)| ≤ 1 := by
      rw [abs_le]; exact ⟨by linarith only [ht0, ht1], by linarith only [ht0, ht1]⟩
    have hsVal_horner : |(sVal : ℝ) - ((yAbs : ℝ) * S0) / (B_LO : ℝ)| ≤ 2.5 := by
      have hsplit : (sVal : ℝ) - ((yAbs : ℝ) * S0) / (B_LO : ℝ) =
          ((sVal : ℝ) - ((yAbs : ℝ) * (s0 : ℝ)) / (B_LO : ℝ)) + z * ((s0 : ℝ) - S0) := by
        rw [← hz_def, div_mul_eq_mul_div, mul_sub, sub_div]; ring
      rw [hsplit]
      calc |((sVal : ℝ) - ((yAbs : ℝ) * (s0 : ℝ)) / (B_LO : ℝ)) + z * ((s0 : ℝ) - S0)|
        _ ≤ |(sVal : ℝ) - ((yAbs : ℝ) * (s0 : ℝ)) / (B_LO : ℝ)| + |z * ((s0 : ℝ) - S0)| :=
            abs_add_le _ _
        _ ≤ 1 + (4 / 5) * (1 + (1 + 2 * (1 : Nat)) / 6) := by
            refine add_le_add hsVal_div ?_
            rw [abs_mul, abs_of_nonneg hz0]
            exact mul_le_mul hz_ub hs0_step.2 (abs_nonneg _) (by norm_num)
        _ ≤ 2.5 := by norm_num
    have hrewrite : (sVal : ℝ) - (B_LO : ℝ) * Real.sin z =
        ((sVal : ℝ) - ((yAbs : ℝ) * S0) / (B_LO : ℝ)) -
        (B_LO : ℝ) * (Real.sin z - sinPoly11 z) := by rw [hS0_poly]; ring
    calc |(sVal : ℝ) - (B_LO : ℝ) * Real.sin z|
      _ = |((sVal : ℝ) - ((yAbs : ℝ) * S0) / (B_LO : ℝ)) -
            (B_LO : ℝ) * (Real.sin z - sinPoly11 z)| := by rw [hrewrite]
      _ ≤ |(sVal : ℝ) - ((yAbs : ℝ) * S0) / (B_LO : ℝ)| +
            (B_LO : ℝ) * |Real.sin z - sinPoly11 z| := by
          refine (abs_sub _ _).trans ?_; rw [abs_mul, abs_of_pos hBLO_pos]
      _ ≤ 2.5 + 1 / 10 := add_le_add hsVal_horner hsin_tay
      _ ≤ 3.8 := by norm_num
  generalize hyS_def : (if yNeg = true then -z else z) = ySigned
  have hsin_yS : Real.sin ySigned = if yNeg then -Real.sin z else Real.sin z := by
    rw [← hyS_def]; cases yNeg <;> simp [Real.sin_neg]
  have hcos_yS : Real.cos ySigned = Real.cos z := by
    rw [← hyS_def]; cases yNeg <;> simp [Real.cos_neg]
  have hsVal_pos : |(sSigned (!yNeg) sVal).toReal - (B_LO : ℝ) * Real.sin ySigned| ≤ 3.8 := by
    rw [hsin_yS, sSigned_toReal]
    cases yNeg <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    · exact hsVal_err
    · rw [show -(sVal : ℝ) - (B_LO : ℝ) * (-Real.sin z) = -((sVal : ℝ) - (B_LO : ℝ) * Real.sin z) by ring,
        abs_neg]
      exact hsVal_err
  have hsVal_neg : |(sSigned yNeg sVal).toReal - (B_LO : ℝ) * (-Real.sin ySigned)| ≤ 3.8 := by
    rw [hsin_yS, sSigned_toReal]
    cases yNeg <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · rw [show -(sVal : ℝ) - (B_LO : ℝ) * (-Real.sin z) = -((sVal : ℝ) - (B_LO : ℝ) * Real.sin z) by ring,
        abs_neg]
      exact hsVal_err
    · rw [show (sVal : ℝ) - (B_LO : ℝ) * (-(-Real.sin z)) = (sVal : ℝ) - (B_LO : ℝ) * Real.sin z by ring]
      exact hsVal_err
  have hc0_pos : |(sSigned true c0).toReal - (B_LO : ℝ) * Real.cos ySigned| ≤ 3.8 := by
    rw [hcos_yS, sSigned_toReal]; simp only [↓reduceIte]; exact hc0_err
  have hc0_neg : |(sSigned false c0).toReal - (B_LO : ℝ) * (-Real.cos ySigned)| ≤ 3.8 := by
    rw [hcos_yS, sSigned_toReal]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [show -(c0 : ℝ) - (B_LO : ℝ) * (-Real.cos z) = -((c0 : ℝ) - (B_LO : ℝ) * Real.cos z) by ring,
      abs_neg]
    exact hc0_err
  have hc0_le := hc0_step.1
  rcases quad with _ | _ | _ | _ | m
  · simpa [sinSeq] using And.intro hsVal_le (And.intro hc0_le (And.intro hsVal_pos hc0_pos))
  · simpa [sinSeq, Bool.not_not] using
      And.intro hc0_le (And.intro hsVal_le (And.intro hc0_pos hsVal_neg))
  · simpa [sinSeq, Bool.not_not] using
      And.intro hsVal_le (And.intro hc0_le (And.intro hsVal_neg hc0_neg))
  · simpa [sinSeq] using And.intro hc0_le (And.intro hsVal_le (And.intro hc0_neg hsVal_pos))
  · exfalso; exact Nat.not_lt.mpr (Nat.le_add_left 4 m) hquad

/-- **Certified Soundness of `evalSinCosNat` for any grid `tGrid ≥ 1`**:
Whenever `(evalSinCosNat tGrid rHi t0Num).ok = true`, `t0Num ≤ 26213 * tGrid`, and
`rHi ≤ 2^48 * r ≤ rHi + 1`, the returned fixed-point `(sin, cos)` pair approximates
`(2^31 * sin(r * t0Num / tGrid), 2^31 * cos(r * t0Num / tGrid))` within `5`. -/
theorem evalSinCosNat_sound {tGrid rHi t0Num : Nat} {r : ℝ}
    (hgrid : 1 ≤ tGrid)
    (hr_lo : (rHi : ℝ) ≤ (B_HI : ℝ) * r)
    (hr_hi : (B_HI : ℝ) * r ≤ (rHi : ℝ) + 1)
    (ht0 : t0Num ≤ 26213 * tGrid)
    (hok : (evalSinCosNat tGrid rHi t0Num).ok = true) :
    let sc := evalSinCosNat tGrid rHi t0Num
    let θ : ℝ := r * ((t0Num : ℝ) / (tGrid : ℝ))
    sc.sinMag ≤ B_LO ∧
    sc.cosMag ≤ B_LO ∧
    |(sSigned (!sc.sinNeg) sc.sinMag).toReal - (B_LO : ℝ) * Real.sin θ| ≤ 5 ∧
    |(sSigned (!sc.cosNeg) sc.cosMag).toReal - (B_LO : ℝ) * Real.cos θ| ≤ 5 := by
  dsimp only
  rcases evalSinCosNat_unpack tGrid rHi t0Num hok with
    ⟨xHi, q, yNeg, diffHi, yAbs, hxHi, hq, hq_ok, hyNeg, hdiff, hyAbs, heval_sc⟩
  rw [heval_sc] at hok ⊢; clear heval_sc
  generalize hsc : evalFromU (q % 4) yNeg yAbs ((yAbs * yAbs) / B_LO) = sc at hok ⊢
  have hq4 : q % 4 < 4 := Nat.mod_lt q (by norm_num)
  have hcore := evalFromU_quad_sound (q % 4) yNeg hq4 (by rwa [hsc])
  dsimp only at hcore
  rw [hsc, sinSeq_mod_four, sinSeq_mod_four_succ] at hcore
  rcases hcore with ⟨hsinMag, hcosMag, hsin_core, hcos_core⟩
  generalize hz_def : (yAbs : ℝ) / (B_LO : ℝ) = z at hsin_core hcos_core
  generalize hyS_def : (if yNeg = true then -z else z) = ySigned at hsin_core hcos_core
  generalize hθ_def : r * ((t0Num : ℝ) / (tGrid : ℝ)) = θ
  let θApprox : ℝ := ySigned + (q : ℝ) * (Real.pi / 2)
  have hgrid_pos : (0 : ℝ) < (tGrid : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hBLO_pos : (0 : ℝ) < (B_LO : ℝ) := by unfold B_LO; positivity
  have hHI_pos : (0 : ℝ) < (HI_TO_LO : ℝ) := by unfold HI_TO_LO; positivity
  have hBHI_split : (B_HI : ℝ) = (HI_TO_LO : ℝ) * (B_LO : ℝ) := by
    unfold B_HI HI_TO_LO B_LO; norm_num
  have hxHi_err : 0 ≤ (B_HI : ℝ) * θ - (xHi : ℝ) ∧ (B_HI : ℝ) * θ - (xHi : ℝ) ≤ 26214 := by
    have ⟨hd0, hd1⟩ := nat_div_sub_le_one (rHi * t0Num) tGrid hgrid
    rw [Nat.cast_mul, hxHi] at hd0 hd1
    have ht0R : (t0Num : ℝ) / (tGrid : ℝ) ≤ 26213 := by
      rw [div_le_iff₀ hgrid_pos]
      have ht0_ub : (t0Num : ℝ) ≤ (26213 : ℝ) * (tGrid : ℝ) := by exact_mod_cast ht0
      linarith only [ht0_ub]
    have ht0_nn : 0 ≤ (t0Num : ℝ) / (tGrid : ℝ) := by positivity
    have hlo_mul :
        (rHi : ℝ) * ((t0Num : ℝ) / (tGrid : ℝ)) ≤ ((B_HI : ℝ) * r) * ((t0Num : ℝ) / (tGrid : ℝ)) :=
      mul_le_mul_of_nonneg_right hr_lo ht0_nn
    have hhi_mul :
        ((B_HI : ℝ) * r) * ((t0Num : ℝ) / (tGrid : ℝ)) ≤
          ((rHi : ℝ) + 1) * ((t0Num : ℝ) / (tGrid : ℝ)) :=
      mul_le_mul_of_nonneg_right hr_hi ht0_nn
    have hθ_eq : (B_HI : ℝ) * θ = ((B_HI : ℝ) * r) * ((t0Num : ℝ) / (tGrid : ℝ)) := by
      rw [← hθ_def]; ring
    have hdiv_eq : (rHi : ℝ) * (t0Num : ℝ) / (tGrid : ℝ) = (rHi : ℝ) * ((t0Num : ℝ) / (tGrid : ℝ)) := by
      ring
    constructor <;> linarith only [hd0, hd1, ht0R, hlo_mul, hhi_mul, hθ_eq, hdiv_eq]
  have ⟨hpi_lo, hpi_hi⟩ := pi_half_hi_bounds
  have hq_pi_err :
      0 ≤ (q : ℝ) * ((Real.pi / 2) * (B_HI : ℝ) - (PI_HALF_HI : ℝ)) ∧
      (q : ℝ) * ((Real.pi / 2) * (B_HI : ℝ) - (PI_HALF_HI : ℝ)) ≤ 7000 := by
    have hqR : (q : ℝ) ≤ 7000 := by exact_mod_cast hq_ok
    have hq_nn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
    constructor
    · exact mul_nonneg hq_nn (by linarith only [hpi_lo])
    · calc (q : ℝ) * ((Real.pi / 2) * (B_HI : ℝ) - (PI_HALF_HI : ℝ))
        _ ≤ (q : ℝ) * 1 := mul_le_mul_of_nonneg_left (by linarith only [hpi_hi]) hq_nn
        _ ≤ 7000 := by linarith only [hqR]
  have hdHi_err :
      |((xHi : ℝ) - (q : ℝ) * (PI_HALF_HI : ℝ)) - (HI_TO_LO : ℝ) * (B_LO : ℝ) * ySigned| ≤
        (HI_TO_LO : ℝ) := by
    have ⟨hy0, hy1⟩ := nat_div_sub_le_one diffHi HI_TO_LO (by unfold HI_TO_LO; norm_num)
    rw [hyAbs] at hy0 hy1
    have hz_mul : (B_LO : ℝ) * z = (yAbs : ℝ) := by
      rw [← hz_def]; exact mul_div_cancel₀ _ hBLO_pos.ne'
    by_cases hle : q * PI_HALF_HI ≤ xHi
    · have hyNeg_f : yNeg = false := by rw [← hyNeg, Nat.ble_eq.mpr hle]; rfl
      have hdiff_eq : (diffHi : ℝ) = (xHi : ℝ) - (q : ℝ) * (PI_HALF_HI : ℝ) := by
        rw [← hdiff, hyNeg_f]
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_sub hle, Nat.cast_mul]
      have hyS_eq : (B_LO : ℝ) * ySigned = (yAbs : ℝ) := by
        rw [← hyS_def, hyNeg_f]; simp only [Bool.false_eq_true, ↓reduceIte, hz_mul]
      rw [mul_assoc, hyS_eq]; rw [hdiff_eq] at hy0 hy1
      have hmul0 := mul_le_mul_of_nonneg_left hy0 hHI_pos.le
      have hmul1 := mul_le_mul_of_nonneg_left hy1 hHI_pos.le
      have hident : (HI_TO_LO : ℝ) * (((xHi : ℝ) - (q : ℝ) * (PI_HALF_HI : ℝ)) / (HI_TO_LO : ℝ) -
          (yAbs : ℝ)) =
          ((xHi : ℝ) - (q : ℝ) * (PI_HALF_HI : ℝ)) - (HI_TO_LO : ℝ) * (yAbs : ℝ) := by
        rw [mul_sub, mul_div_cancel₀ _ hHI_pos.ne']
      rw [hident, mul_zero] at hmul0; rw [hident, mul_one] at hmul1
      rw [abs_le]; constructor <;> linarith only [hmul0, hmul1]
    · have hle' : xHi ≤ q * PI_HALF_HI := Nat.le_of_not_le hle
      have hble_f : Nat.ble (q * PI_HALF_HI) xHi = false :=
        Bool.eq_false_iff.mpr (fun h => hle (Nat.ble_eq.mp h))
      have hyNeg_t : yNeg = true := by rw [← hyNeg, hble_f]; rfl
      have hdiff_eq : (diffHi : ℝ) = (q : ℝ) * (PI_HALF_HI : ℝ) - (xHi : ℝ) := by
        rw [← hdiff, hyNeg_t]; simp only [↓reduceIte, Nat.cast_sub hle', Nat.cast_mul]
      have hyS_eq : (B_LO : ℝ) * ySigned = -(yAbs : ℝ) := by
        rw [← hyS_def, hyNeg_t]; simp only [↓reduceIte, mul_neg, hz_mul]
      rw [mul_assoc, hyS_eq]; rw [hdiff_eq] at hy0 hy1
      have hmul0 := mul_le_mul_of_nonneg_left hy0 hHI_pos.le
      have hmul1 := mul_le_mul_of_nonneg_left hy1 hHI_pos.le
      have hident : (HI_TO_LO : ℝ) * (((q : ℝ) * (PI_HALF_HI : ℝ) - (xHi : ℝ)) / (HI_TO_LO : ℝ) -
          (yAbs : ℝ)) =
          ((q : ℝ) * (PI_HALF_HI : ℝ) - (xHi : ℝ)) - (HI_TO_LO : ℝ) * (yAbs : ℝ) := by
        rw [mul_sub, mul_div_cancel₀ _ hHI_pos.ne']
      rw [hident, mul_zero] at hmul0; rw [hident, mul_one] at hmul1
      rw [mul_neg, abs_le]; constructor <;> linarith only [hmul0, hmul1]
  have hangle_err : (B_LO : ℝ) * |θ - θApprox| ≤ 1.2 := by
    have hident : (B_HI : ℝ) * (θ - θApprox) =
        ((B_HI : ℝ) * θ - (xHi : ℝ)) -
        (q : ℝ) * ((Real.pi / 2) * (B_HI : ℝ) - (PI_HALF_HI : ℝ)) +
        (((xHi : ℝ) - (q : ℝ) * (PI_HALF_HI : ℝ)) - (HI_TO_LO : ℝ) * (B_LO : ℝ) * ySigned) := by
      dsimp only [θApprox]; rw [hBHI_split]; ring
    have hHI_val : (HI_TO_LO : ℝ) = 131072 := by unfold HI_TO_LO; norm_num
    have habs_BHI : |(B_HI : ℝ) * (θ - θApprox)| ≤ 157286 := by
      rw [hident, hHI_val]
      have hd := abs_le.mp hdHi_err; rw [hHI_val] at hd
      rw [abs_le]; constructor <;>
        linarith only [hxHi_err.1, hxHi_err.2, hq_pi_err.1, hq_pi_err.2, hd.1, hd.2]
    rw [hBHI_split, mul_assoc, abs_mul, abs_of_pos hHI_pos, hHI_val, abs_mul,
      abs_of_pos hBLO_pos] at habs_BHI
    linarith only [habs_BHI]
  rcases sin_add_nat_mul_pi_div_two q ySigned with ⟨hsin_q, hcos_q⟩
  have hsin_lip : |(B_LO : ℝ) * sinSeq q ySigned - (B_LO : ℝ) * Real.sin θ| ≤ 1.2 := by
    rw [← hsin_q, ← mul_sub, abs_mul, abs_of_pos hBLO_pos, abs_sub_comm]
    exact (mul_le_mul_of_nonneg_left (Real.abs_sin_sub_sin_le θ θApprox) hBLO_pos.le).trans
      hangle_err
  have hcos_lip : |(B_LO : ℝ) * sinSeq (q + 1) ySigned - (B_LO : ℝ) * Real.cos θ| ≤ 1.2 := by
    rw [← hcos_q, ← mul_sub, abs_mul, abs_of_pos hBLO_pos, abs_sub_comm]
    exact (mul_le_mul_of_nonneg_left (Real.abs_cos_sub_cos_le θ θApprox) hBLO_pos.le).trans
      hangle_err
  refine ⟨hsinMag, hcosMag, ?_, ?_⟩
  · calc |(sSigned (!sc.sinNeg) sc.sinMag).toReal - (B_LO : ℝ) * Real.sin θ|
      _ = |((sSigned (!sc.sinNeg) sc.sinMag).toReal - (B_LO : ℝ) * sinSeq q ySigned) +
            ((B_LO : ℝ) * sinSeq q ySigned - (B_LO : ℝ) * Real.sin θ)| := by ring_nf
      _ ≤ |(sSigned (!sc.sinNeg) sc.sinMag).toReal - (B_LO : ℝ) * sinSeq q ySigned| +
            |(B_LO : ℝ) * sinSeq q ySigned - (B_LO : ℝ) * Real.sin θ| := abs_add_le _ _
      _ ≤ 3.8 + 1.2 := add_le_add hsin_core hsin_lip
      _ = 5 := by norm_num
  · calc |(sSigned (!sc.cosNeg) sc.cosMag).toReal - (B_LO : ℝ) * Real.cos θ|
      _ = |((sSigned (!sc.cosNeg) sc.cosMag).toReal - (B_LO : ℝ) * sinSeq (q + 1) ySigned) +
            ((B_LO : ℝ) * sinSeq (q + 1) ySigned - (B_LO : ℝ) * Real.cos θ)| := by ring_nf
      _ ≤ |(sSigned (!sc.cosNeg) sc.cosMag).toReal - (B_LO : ℝ) * sinSeq (q + 1) ySigned| +
            |(B_LO : ℝ) * sinSeq (q + 1) ySigned - (B_LO : ℝ) * Real.cos θ| := abs_add_le _ _
      _ ≤ 3.8 + 1.2 := add_le_add hcos_core hcos_lip
      _ = 5 := by norm_num

end

end TruthMines.Core.Verification.KernelFixedPoint
