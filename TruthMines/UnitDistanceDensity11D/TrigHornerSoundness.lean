import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TruthMines.UnitDistanceDensity11D.SphericalProfiles
import TruthMines.UnitDistanceDensity11D.IntervalChecker

/-!
# Soundness of `SInt` Primitives, Fixed-Point `(sin, cos)` Horner Evaluation, and `(omega5, omega7)` Evaluators

Establishes self-contained pure-kernel soundness theorems for the fixed-point evaluators in
`IntervalChecker.lean`:

1. Normalization and real/integer semantics of `SInt`, `cdivNat`, `sEq`, `sGeNat`, and `sTdivNat`.
2. Universal 1D Lagrange Taylor remainder (`abs_taylorRem_le`) and range-reduced `2^31`-scale
   Horner trigonometric evaluator (`evalSinCosNat_sound`) at dyadic grid `T_GRID = 1024`.
3. Degree-10 polynomial approximations `omega5Poly10` and `omega7Poly10` with remainder bounds
   `y^12 / (65 * 12!)` and `y^12 / (221 * 12!)`, yielding uniform `2^31`-scale error bounds
   (`≤ 7` for `omega5`, `≤ 25` for `omega7`) for `evalOm5Om7Nat` across both `0 < y < 2` and `y ≥ 2`.
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity11D

noncomputable section

/-! ### Normalization Bridges and `SInt` / `cdivNat` Soundness -/

@[simp] theorem nat_add_def (a b : Nat) : Nat.add a b = a + b := rfl
@[simp] theorem nat_sub_def (a b : Nat) : Nat.sub a b = a - b := rfl
@[simp] theorem nat_mul_def (a b : Nat) : Nat.mul a b = a * b := rfl
@[simp] theorem nat_div_def (a b : Nat) : Nat.div a b = a / b := rfl
@[simp] theorem nat_mod_def (a b : Nat) : Nat.mod a b = a % b := rfl
@[simp] theorem bool_beq_def (a b : Bool) : Bool.beq a b = (a == b) := rfl
@[simp] theorem nat_beq_def (a b : Nat) : Nat.beq a b = (a == b) := rfl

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

theorem sSigned_toReal (pos : Bool) (n : Nat) :
    (sSigned pos n).toReal = if pos then (n : ℝ) else -(n : ℝ) := by
  cases pos <;> simp [sSigned, SInt.toReal]

@[simp] theorem sNeg_toReal (a : SInt) : (sNeg a).toReal = -a.toReal := by
  cases ha : a.neg <;> simp [sNeg, SInt.toReal, ha]

@[simp] theorem abs_sInt_toReal (a : SInt) : |a.toReal| = (a.mag : ℝ) := by
  unfold SInt.toReal
  cases a.neg <;> simp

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
  unfold cdivNat
  simp only [nat_div_def, nat_add_def, nat_sub_def]
  have hlt : a + (b - 1) < b * ((a + (b - 1)) / b + 1) := Nat.lt_mul_div_succ _ (by omega)
  rw [Nat.mul_add, Nat.mul_one] at hlt
  have hle : a ≤ b * ((a + (b - 1)) / b) := by omega
  have hleR : (a : ℝ) ≤ (b : ℝ) * (((a + (b - 1)) / b : Nat) : ℝ) := by exact_mod_cast hle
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

/-! ### Universal 1D Lagrange Taylor Remainder -/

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

/-! ### Trigonometric Derivative Chain and `evalSinCosNat_sound` -/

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

def cosPoly10 (z : ℝ) : ℝ :=
  1 - z ^ 2 / 2 + z ^ 4 / 24 - z ^ 6 / 720 + z ^ 8 / 40320 - z ^ 10 / 3628800

def sinPoly11 (z : ℝ) : ℝ :=
  z * (1 - z ^ 2 / 6 + z ^ 4 / 120 - z ^ 6 / 5040 + z ^ 8 / 362880 - z ^ 10 / 39916800)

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

theorem pi_half_hi_bounds :
    (PI_HALF_HI : ℝ) < (Real.pi / 2) * (B_HI : ℝ) ∧
    (Real.pi / 2) * (B_HI : ℝ) < (PI_HALF_HI : ℝ) + 1 := by
  have hgt := Real.pi_gt_d20
  have hlt := Real.pi_lt_d20
  unfold PI_HALF_HI B_HI
  constructor <;> linarith only [hgt, hlt]

private theorem horner_step_bound_gen {m : Nat} {u c next d den : Nat} {U C CNext dR : ℝ}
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

private theorem horner_stage_bounds_gen {m U C CNext d : ℝ}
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

private theorem evalSinCosNat_unpack (rHi t0Num : Nat)
    (hok : (evalSinCosNat rHi t0Num).ok = true) :
    ∃ (xHi q : Nat) (yNeg : Bool) (diffHi yAbs : Nat),
      (rHi * t0Num) / T_GRID = xHi ∧
      (xHi + PI_FOURTH_HI) / PI_HALF_HI = q ∧
      q ≤ 7000 ∧
      (!(Nat.ble (q * PI_HALF_HI) xHi)) = yNeg ∧
      (if yNeg then q * PI_HALF_HI - xHi else xHi - q * PI_HALF_HI) = diffHi ∧
      diffHi / HI_TO_LO = yAbs ∧
      evalSinCosNat rHi t0Num = evalFromU (q % 4) yNeg yAbs ((yAbs * yAbs) / B_LO) := by
  let xHi : Nat := (rHi * t0Num) / T_GRID
  let q : Nat := (xHi + PI_FOURTH_HI) / PI_HALF_HI
  have hdef : evalSinCosNat rHi t0Num = evalFromQ xHi q (q * PI_HALF_HI) := rfl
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
  have hC3_b := horner_stage_bounds_gen hC3 zero_lt_one (by norm_num) hBLO_pos hU0 hU_le hC4_b.1 hC4_b.2
  have hC2_b := horner_stage_bounds_gen hC2 zero_lt_one (by norm_num) hBLO_pos hU0 hU_le hC3_b.1 hC3_b.2
  have hC1_b := horner_stage_bounds_gen hC1 zero_lt_one (by norm_num) hBLO_pos hU0 hU_le hC2_b.1 hC2_b.2
  have hc4_le : c4 ≤ B_LO := by rw [← hc4]; exact Nat.sub_le _ _
  have hc4_err : |(c4 : ℝ) - C4| ≤ 2 := by
    have hsub : u / 90 ≤ B_LO := (Nat.div_le_self u 90).trans (by simpa using hu_le)
    rw [← hc4, ← hC4, Nat.cast_sub hsub]
    have ⟨hd0, hd1⟩ := nat_div_sub_le_one u 90 (by norm_num)
    rw [abs_le]; exact ⟨by linarith only [hUu0, hUu1, hd0, hd1], by linarith only [hUu0, hUu1, hd0, hd1]⟩
  have hc3_step := horner_step_bound_gen (m := 1) (d := 56) hc3 hC3 le_rfl (by norm_num) (by norm_num)
    (by unfold B_LO; norm_num) hu_le hc4_le hUu_abs hC4_b hc4_err
  have hc2_step := horner_step_bound_gen (m := 1) (d := 30) hc2 hC2 le_rfl (by norm_num) (by norm_num)
    (by unfold B_LO; norm_num) hu_le hc3_step.1 hUu_abs hC3_b (hc3_step.2.trans (by norm_num))
  have hc1_step := horner_step_bound_gen (m := 1) (d := 12) hc1 hC1 le_rfl (by norm_num) (by norm_num)
    (by unfold B_LO; norm_num) hu_le hc2_step.1 hUu_abs hC2_b (hc2_step.2.trans (by norm_num))
  have hc0_step := horner_step_bound_gen (m := 1) (d := 2) hc0 hC0 le_rfl (by norm_num) (by norm_num)
    (by unfold B_LO; norm_num) hu_le hc1_step.1 hUu_abs hC1_b (hc1_step.2.trans (by norm_num))
  rcases real_sin_horner_chain yAbs with ⟨S4, S3, S2, S1, S0, hS4, hS3, hS2, hS1, hS0, hS0_poly⟩
  rw [hz_def, hU_def] at hS4 hS3 hS2 hS1 hS0
  rw [hz_def] at hS0_poly
  have hS4_b : 0 ≤ S4 ∧ S4 ≤ (B_LO : ℝ) := by
    rw [← hS4]; exact ⟨by linarith only [hU0, hU_le], by linarith only [hU0, hU_le]⟩
  have hS3_b := horner_stage_bounds_gen hS3 zero_lt_one (by norm_num) hBLO_pos hU0 hU_le hS4_b.1 hS4_b.2
  have hS2_b := horner_stage_bounds_gen hS2 zero_lt_one (by norm_num) hBLO_pos hU0 hU_le hS3_b.1 hS3_b.2
  have hS1_b := horner_stage_bounds_gen hS1 zero_lt_one (by norm_num) hBLO_pos hU0 hU_le hS2_b.1 hS2_b.2
  have hs4_le : s4 ≤ B_LO := by rw [← hs4]; exact Nat.sub_le _ _
  have hs4_err : |(s4 : ℝ) - S4| ≤ 2 := by
    have hsub : u / 110 ≤ B_LO := (Nat.div_le_self u 110).trans (by simpa using hu_le)
    rw [← hs4, ← hS4, Nat.cast_sub hsub]
    have ⟨hd0, hd1⟩ := nat_div_sub_le_one u 110 (by norm_num)
    rw [abs_le]; exact ⟨by linarith only [hUu0, hUu1, hd0, hd1], by linarith only [hUu0, hUu1, hd0, hd1]⟩
  have hs3_step := horner_step_bound_gen (m := 1) (d := 72) hs3 hS3 le_rfl (by norm_num) (by norm_num)
    (by unfold B_LO; norm_num) hu_le hs4_le hUu_abs hS4_b hs4_err
  have hs2_step := horner_step_bound_gen (m := 1) (d := 42) hs2 hS2 le_rfl (by norm_num) (by norm_num)
    (by unfold B_LO; norm_num) hu_le hs3_step.1 hUu_abs hS3_b (hs3_step.2.trans (by norm_num))
  have hs1_step := horner_step_bound_gen (m := 1) (d := 20) hs1 hS1 le_rfl (by norm_num) (by norm_num)
    (by unfold B_LO; norm_num) hu_le hs2_step.1 hUu_abs hS2_b (hs2_step.2.trans (by norm_num))
  have hs0_step := horner_step_bound_gen (m := 1) (d := 6) hs0 hS0 le_rfl (by norm_num) (by norm_num)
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

/-- **Certified Soundness of `evalSinCosNat` at `T_GRID = 1024`**:
Whenever `(evalSinCosNat rHi t0Num).ok = true`, `t0Num ≤ T_TAIL_MAX_NUM` (`2048 * 1024`), and
`rHi ≤ 2^48 * r ≤ rHi + 1`, the returned fixed-point `(sin, cos)` pair approximates
`(2^31 * sin(r * t0Num / 1024), 2^31 * cos(r * t0Num / 1024))` within `5`. -/
theorem evalSinCosNat_sound {rHi t0Num : Nat} {r : ℝ}
    (hr_lo : (rHi : ℝ) ≤ (B_HI : ℝ) * r)
    (hr_hi : (B_HI : ℝ) * r ≤ (rHi : ℝ) + 1)
    (ht0 : t0Num ≤ T_TAIL_MAX_NUM)
    (hok : (evalSinCosNat rHi t0Num).ok = true) :
    let sc := evalSinCosNat rHi t0Num
    let θ : ℝ := r * ((t0Num : ℝ) / 1024)
    sc.sinMag ≤ B_LO ∧
    sc.cosMag ≤ B_LO ∧
    |(sSigned (!sc.sinNeg) sc.sinMag).toReal - (B_LO : ℝ) * Real.sin θ| ≤ 5 ∧
    |(sSigned (!sc.cosNeg) sc.cosMag).toReal - (B_LO : ℝ) * Real.cos θ| ≤ 5 := by
  dsimp only
  rcases evalSinCosNat_unpack rHi t0Num hok with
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
  generalize hθ_def : r * ((t0Num : ℝ) / 1024) = θ
  let θApprox : ℝ := ySigned + (q : ℝ) * (Real.pi / 2)
  have hBLO_pos : (0 : ℝ) < (B_LO : ℝ) := by unfold B_LO; positivity
  have hHI_pos : (0 : ℝ) < (HI_TO_LO : ℝ) := by unfold HI_TO_LO; positivity
  have hBHI_split : (B_HI : ℝ) = (HI_TO_LO : ℝ) * (B_LO : ℝ) := by
    unfold B_HI HI_TO_LO B_LO; norm_num
  have hxHi_err : 0 ≤ (B_HI : ℝ) * θ - (xHi : ℝ) ∧ (B_HI : ℝ) * θ - (xHi : ℝ) ≤ 2049 := by
    have hgrid : (T_GRID : ℝ) = 1024 := by unfold T_GRID; norm_num
    have ⟨hd0, hd1⟩ := nat_div_sub_le_one (rHi * t0Num) T_GRID (by unfold T_GRID; norm_num)
    rw [Nat.cast_mul, hgrid, hxHi] at hd0 hd1
    have ht0R : (t0Num : ℝ) / 1024 ≤ 2048 := by
      have ht0_ub : (t0Num : ℝ) ≤ 2097152 := by unfold T_TAIL_MAX_NUM at ht0; exact_mod_cast ht0
      linarith only [ht0_ub]
    have ht0_nn : 0 ≤ (t0Num : ℝ) / 1024 := by positivity
    have hlo_mul : (rHi : ℝ) * ((t0Num : ℝ) / 1024) ≤ ((B_HI : ℝ) * r) * ((t0Num : ℝ) / 1024) :=
      mul_le_mul_of_nonneg_right hr_lo ht0_nn
    have hhi_mul : ((B_HI : ℝ) * r) * ((t0Num : ℝ) / 1024) ≤ ((rHi : ℝ) + 1) * ((t0Num : ℝ) / 1024) :=
      mul_le_mul_of_nonneg_right hr_hi ht0_nn
    have hθ_eq : (B_HI : ℝ) * θ = ((B_HI : ℝ) * r) * ((t0Num : ℝ) / 1024) := by rw [← hθ_def]; ring
    have hdiv_eq : (rHi : ℝ) * (t0Num : ℝ) / 1024 = (rHi : ℝ) * ((t0Num : ℝ) / 1024) := by ring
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
    have habs_BHI : |(B_HI : ℝ) * (θ - θApprox)| ≤ 141505 := by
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

/-! ### Degree-10 Polynomial Enclosures and `evalOm5Om7Nat_sound` -/

def omega5Poly10 (y : ℝ) : ℝ :=
  1 - y ^ 2 / 10 + y ^ 4 / 280 - y ^ 6 / 15120 + y ^ 8 / 1330560 - y ^ 10 / 172972800

def omega7Poly10 (y : ℝ) : ℝ :=
  1 - y ^ 2 / 14 + y ^ 4 / 504 - y ^ 6 / 33264 + y ^ 8 / 3459456 - y ^ 10 / 518918400

private theorem hasDerivAt_poly_odd7 (c1 c3 c5 c7 c9 c11 c13 u : ℝ) :
    HasDerivAt
      (fun x : ℝ => c1 * x + c3 * x ^ 3 + c5 * x ^ 5 + c7 * x ^ 7 +
        c9 * x ^ 9 + c11 * x ^ 11 + c13 * x ^ 13)
      (c1 + 3 * c3 * u ^ 2 + 5 * c5 * u ^ 4 + 7 * c7 * u ^ 6 +
        9 * c9 * u ^ 8 + 11 * c11 * u ^ 10 + 13 * c13 * u ^ 12) u := by
  have h1 := (hasDerivAt_id' u).const_mul c1
  have h3 := (hasDerivAt_pow 3 u).const_mul c3
  have h5 := (hasDerivAt_pow 5 u).const_mul c5
  have h7 := (hasDerivAt_pow 7 u).const_mul c7
  have h9 := (hasDerivAt_pow 9 u).const_mul c9
  have h11 := (hasDerivAt_pow 11 u).const_mul c11
  have h13 := (hasDerivAt_pow 13 u).const_mul c13
  convert (((((h1.add h3).add h5).add h7).add h9).add h11).add h13 using 1
  push_cast; ring

private theorem hasDerivAt_poly_odd8 (c1 c3 c5 c7 c9 c11 c13 c15 u : ℝ) :
    HasDerivAt
      (fun x : ℝ => c1 * x + c3 * x ^ 3 + c5 * x ^ 5 + c7 * x ^ 7 +
        c9 * x ^ 9 + c11 * x ^ 11 + c13 * x ^ 13 + c15 * x ^ 15)
      (c1 + 3 * c3 * u ^ 2 + 5 * c5 * u ^ 4 + 7 * c7 * u ^ 6 +
        9 * c9 * u ^ 8 + 11 * c11 * u ^ 10 + 13 * c13 * u ^ 12 + 15 * c15 * u ^ 14) u := by
  have h7 := hasDerivAt_poly_odd7 c1 c3 c5 c7 c9 c11 c13 u
  have h15 := (hasDerivAt_pow 15 u).const_mul c15
  convert h7.add h15 using 1
  push_cast; ring

theorem abs_omega5_sub_omega5Poly10_le (y : ℝ) :
    |omega5 y - omega5Poly10 y| ≤ y ^ 12 / 31135104000 := by
  have hpoly_int :
      (3 / 4 : ℝ) * (∫ u in (-1 : ℝ)..1, (1 - u ^ 2) * cosPoly10 (y * u)) = omega5Poly10 y := by
    let F : ℝ → ℝ := fun u =>
      1 * u +
      (-(1 + y ^ 2 / 2) / 3) * u ^ 3 +
      ((y ^ 2 / 2 + y ^ 4 / 24) / 5) * u ^ 5 +
      (-(y ^ 4 / 24 + y ^ 6 / 720) / 7) * u ^ 7 +
      ((y ^ 6 / 720 + y ^ 8 / 40320) / 9) * u ^ 9 +
      (-(y ^ 8 / 40320 + y ^ 10 / 3628800) / 11) * u ^ 11 +
      ((y ^ 10 / 3628800) / 13) * u ^ 13
    have hd : ∀ u ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt F ((1 - u ^ 2) * cosPoly10 (y * u)) u := by
      intro u _
      convert hasDerivAt_poly_odd7 1 (-(1 + y ^ 2 / 2) / 3) ((y ^ 2 / 2 + y ^ 4 / 24) / 5)
        (-(y ^ 4 / 24 + y ^ 6 / 720) / 7) ((y ^ 6 / 720 + y ^ 8 / 40320) / 9)
        (-(y ^ 8 / 40320 + y ^ 10 / 3628800) / 11) ((y ^ 10 / 3628800) / 13) u using 1
      unfold cosPoly10; ring
    have hc : Continuous (fun u : ℝ => (1 - u ^ 2) * cosPoly10 (y * u)) := by
      unfold cosPoly10; continuity
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
    dsimp only [F]; unfold omega5Poly10; ring
  have hrem_int :
      (∫ u in (-1 : ℝ)..1, (1 - u ^ 2) * ((y * u) ^ 12 / 479001600)) =
        (4 / 3 : ℝ) * (y ^ 12 / 31135104000) := by
    let G : ℝ → ℝ := fun u =>
      (y ^ 12 / 479001600) * (u ^ 13 / 13 - u ^ 15 / 15)
    have hd : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt G ((1 - u ^ 2) * ((y * u) ^ 12 / 479001600)) u := by
      intro u _
      have h13 := (hasDerivAt_pow 13 u).div_const (13 : ℝ)
      have h15 := (hasDerivAt_pow 15 u).div_const (15 : ℝ)
      convert (h13.sub h15).const_mul (y ^ 12 / 479001600) using 1
      push_cast; ring
    have hc : Continuous (fun u : ℝ => (1 - u ^ 2) * ((y * u) ^ 12 / 479001600)) := by continuity
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
    dsimp only [G]; ring
  rw [omega5_eq_integral y, ← hpoly_int, ← mul_sub]
  have hc1 : Continuous (fun u : ℝ => (1 - u ^ 2) * Real.cos (y * u)) := by continuity
  have hc2 : Continuous (fun u : ℝ => (1 - u ^ 2) * cosPoly10 (y * u)) := by
    unfold cosPoly10; continuity
  have hc3 : Continuous (fun u : ℝ => (1 - u ^ 2) * ((y * u) ^ 12 / 479001600)) := by continuity
  rw [← intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
    abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4)]
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le
    (E := ℝ) (μ := MeasureTheory.volume)
    (f := fun u : ℝ => (1 - u ^ 2) * Real.cos (y * u) - (1 - u ^ 2) * cosPoly10 (y * u))
    (g := fun u : ℝ => (1 - u ^ 2) * ((y * u) ^ 12 / 479001600))
    (a := -1) (b := 1) (by norm_num) ?_ (hc3.intervalIntegrable _ _)
  · rw [Real.norm_eq_abs, hrem_int] at hnorm
    linarith only [hnorm]
  · refine Filter.Eventually.of_forall fun u hu => ?_
    have hu1 : -1 ≤ u ∧ u ≤ 1 := ⟨hu.1.le, hu.2⟩
    have hw_nn : 0 ≤ 1 - u ^ 2 := by nlinarith
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg hw_nn]
    exact mul_le_mul_of_nonneg_left (abs_cos_sub_cosPoly10_all (y * u)) hw_nn

theorem abs_omega7_sub_omega7Poly10_le (y : ℝ) :
    |omega7 y - omega7Poly10 y| ≤ y ^ 12 / 105859353600 := by
  have hpoly_int :
      (15 / 16 : ℝ) * (∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ 2 * cosPoly10 (y * u)) = omega7Poly10 y := by
    let a0 : ℝ := 1
    let a2 : ℝ := -y ^ 2 / 2
    let a4 : ℝ := y ^ 4 / 24
    let a6 : ℝ := -y ^ 6 / 720
    let a8 : ℝ := y ^ 8 / 40320
    let a10 : ℝ := -y ^ 10 / 3628800
    let F : ℝ → ℝ := fun u =>
      a0 * u +
      ((a2 - 2 * a0) / 3) * u ^ 3 +
      ((a4 - 2 * a2 + a0) / 5) * u ^ 5 +
      ((a6 - 2 * a4 + a2) / 7) * u ^ 7 +
      ((a8 - 2 * a6 + a4) / 9) * u ^ 9 +
      ((a10 - 2 * a8 + a6) / 11) * u ^ 11 +
      ((-2 * a10 + a8) / 13) * u ^ 13 +
      (a10 / 15) * u ^ 15
    have hd : ∀ u ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt F ((1 - u ^ 2) ^ 2 * cosPoly10 (y * u)) u := by
      intro u _
      convert hasDerivAt_poly_odd8 a0 ((a2 - 2 * a0) / 3) ((a4 - 2 * a2 + a0) / 5)
        ((a6 - 2 * a4 + a2) / 7) ((a8 - 2 * a6 + a4) / 9) ((a10 - 2 * a8 + a6) / 11)
        ((-2 * a10 + a8) / 13) (a10 / 15) u using 1
      dsimp only [a0, a2, a4, a6, a8, a10]; unfold cosPoly10; ring
    have hc : Continuous (fun u : ℝ => (1 - u ^ 2) ^ 2 * cosPoly10 (y * u)) := by
      unfold cosPoly10; continuity
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
    dsimp only [F, a0, a2, a4, a6, a8, a10]; unfold omega7Poly10; ring
  have hrem_int :
      (∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ 2 * ((y * u) ^ 12 / 479001600)) =
        (16 / 15 : ℝ) * (y ^ 12 / 105859353600) := by
    let G : ℝ → ℝ := fun u =>
      (y ^ 12 / 479001600) * (u ^ 13 / 13 - 2 * u ^ 15 / 15 + u ^ 17 / 17)
    have hd : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt G ((1 - u ^ 2) ^ 2 * ((y * u) ^ 12 / 479001600)) u := by
      intro u _
      have h13 := (hasDerivAt_pow 13 u).div_const (13 : ℝ)
      have h15 := ((hasDerivAt_pow 15 u).const_mul 2).div_const (15 : ℝ)
      have h17 := (hasDerivAt_pow 17 u).div_const (17 : ℝ)
      convert ((h13.sub h15).add h17).const_mul (y ^ 12 / 479001600) using 1
      push_cast; ring
    have hc : Continuous (fun u : ℝ => (1 - u ^ 2) ^ 2 * ((y * u) ^ 12 / 479001600)) := by continuity
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
    dsimp only [G]; ring
  rw [omega7_eq_integral y, ← hpoly_int, ← mul_sub]
  have hc1 : Continuous (fun u : ℝ => (1 - u ^ 2) ^ 2 * Real.cos (y * u)) := by continuity
  have hc2 : Continuous (fun u : ℝ => (1 - u ^ 2) ^ 2 * cosPoly10 (y * u)) := by
    unfold cosPoly10; continuity
  have hc3 : Continuous (fun u : ℝ => (1 - u ^ 2) ^ 2 * ((y * u) ^ 12 / 479001600)) := by continuity
  rw [← intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
    abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 15 / 16)]
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le
    (E := ℝ) (μ := MeasureTheory.volume)
    (f := fun u : ℝ => (1 - u ^ 2) ^ 2 * Real.cos (y * u) - (1 - u ^ 2) ^ 2 * cosPoly10 (y * u))
    (g := fun u : ℝ => (1 - u ^ 2) ^ 2 * ((y * u) ^ 12 / 479001600))
    (a := -1) (b := 1) (by norm_num) ?_ (hc3.intervalIntegrable _ _)
  · rw [Real.norm_eq_abs, hrem_int] at hnorm
    linarith only [hnorm]
  · refine Filter.Eventually.of_forall fun u _ => ?_
    have hw_nn : 0 ≤ (1 - u ^ 2) ^ 2 := sq_nonneg _
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg hw_nn]
    exact mul_le_mul_of_nonneg_left (abs_cos_sub_cosPoly10_all (y * u)) hw_nn

private theorem real_om5_horner_chain (y : ℝ) :
    ∃ (P4 P3 P2 P1 P0 : ℝ),
      (B_LO : ℝ) - ((B_LO : ℝ) * y ^ 2) / 130 = P4 ∧
      (B_LO : ℝ) - (((B_LO : ℝ) * y ^ 2) * P4) / ((88 : ℝ) * (B_LO : ℝ)) = P3 ∧
      (B_LO : ℝ) - (((B_LO : ℝ) * y ^ 2) * P3) / ((54 : ℝ) * (B_LO : ℝ)) = P2 ∧
      (B_LO : ℝ) - (((B_LO : ℝ) * y ^ 2) * P2) / ((28 : ℝ) * (B_LO : ℝ)) = P1 ∧
      (B_LO : ℝ) - (((B_LO : ℝ) * y ^ 2) * P1) / ((10 : ℝ) * (B_LO : ℝ)) = P0 ∧
      P0 = (B_LO : ℝ) * omega5Poly10 y := by
  refine ⟨_, _, _, _, _, rfl, rfl, rfl, rfl, rfl, ?_⟩
  unfold B_LO omega5Poly10; push_cast; ring

private theorem real_om7_horner_chain (y : ℝ) :
    ∃ (Q4 Q3 Q2 Q1 Q0 : ℝ),
      (B_LO : ℝ) - ((B_LO : ℝ) * y ^ 2) / 150 = Q4 ∧
      (B_LO : ℝ) - (((B_LO : ℝ) * y ^ 2) * Q4) / ((104 : ℝ) * (B_LO : ℝ)) = Q3 ∧
      (B_LO : ℝ) - (((B_LO : ℝ) * y ^ 2) * Q3) / ((66 : ℝ) * (B_LO : ℝ)) = Q2 ∧
      (B_LO : ℝ) - (((B_LO : ℝ) * y ^ 2) * Q2) / ((36 : ℝ) * (B_LO : ℝ)) = Q1 ∧
      (B_LO : ℝ) - (((B_LO : ℝ) * y ^ 2) * Q1) / ((14 : ℝ) * (B_LO : ℝ)) = Q0 ∧
      Q0 = (B_LO : ℝ) * omega7Poly10 y := by
  refine ⟨_, _, _, _, _, rfl, rfl, rfl, rfl, rfl, ?_⟩
  unfold B_LO omega7Poly10; push_cast; ring

theorem evalOm5Om7SmallFromU_sound {u : Nat} {y : ℝ}
    (hy0 : 0 ≤ y) (hy2 : y ≤ 2)
    (hu_le : u ≤ 4 * B_LO)
    (hUu : |(B_LO : ℝ) * y ^ 2 - (u : ℝ)| ≤ 1) :
    let (om5, om7) := evalOm5Om7SmallFromU u
    |om5.toReal - (B_LO : ℝ) * omega5 y| ≤ 290 ∧
    |om7.toReal - (B_LO : ℝ) * omega7 y| ≤ 90 := by
  dsimp only [evalOm5Om7SmallFromU]
  simp only [sOfNat_toReal, nat_sub_def, nat_div_def, nat_mul_def]
  have hBLO_val : (B_LO : ℝ) = 2147483648 := by unfold B_LO; norm_num
  have hBLO_pos : (0 : ℝ) < (B_LO : ℝ) := by rw [hBLO_val]; norm_num
  generalize hU_def : (B_LO : ℝ) * y ^ 2 = U at hUu
  have hy_sq : y ^ 2 ≤ 4 := by nlinarith
  have hU0 : 0 ≤ U := by rw [← hU_def]; positivity
  have hU_le : U ≤ 4 * (B_LO : ℝ) := by rw [← hU_def]; nlinarith
  -- omega5 Horner chain
  generalize hp4 : B_LO - u / 130 = p4
  generalize hp3 : B_LO - (u * p4) / 188978561024 = p3
  generalize hp2 : B_LO - (u * p3) / 115964116992 = p2
  generalize hp1 : B_LO - (u * p2) / 60129542144 = p1
  generalize hp0 : B_LO - (u * p1) / 21474836480 = p0
  rcases real_om5_horner_chain y with ⟨P4, P3, P2, P1, P0, hP4, hP3, hP2, hP1, hP0, hP0_poly⟩
  rw [hU_def] at hP4 hP3 hP2 hP1 hP0
  have hP4_b : 0 ≤ P4 ∧ P4 ≤ (B_LO : ℝ) := by
    rw [← hP4]; exact ⟨by linarith only [hU0, hU_le, hBLO_pos], by linarith only [hU0, hU_le]⟩
  have hP3_b := horner_stage_bounds_gen hP3 (by norm_num : (0 : ℝ) < 4) (by norm_num) hBLO_pos hU0 hU_le hP4_b.1 hP4_b.2
  have hP2_b := horner_stage_bounds_gen hP2 (by norm_num : (0 : ℝ) < 4) (by norm_num) hBLO_pos hU0 hU_le hP3_b.1 hP3_b.2
  have hP1_b := horner_stage_bounds_gen hP1 (by norm_num : (0 : ℝ) < 4) (by norm_num) hBLO_pos hU0 hU_le hP2_b.1 hP2_b.2
  have hp4_le : p4 ≤ B_LO := by rw [← hp4]; exact Nat.sub_le _ _
  have hp4_err : |(p4 : ℝ) - P4| ≤ 2 := by
    have hsub : u / 130 ≤ B_LO := by unfold B_LO at hu_le ⊢; omega
    rw [← hp4, ← hP4, Nat.cast_sub hsub]
    have ⟨hd0, hd1⟩ := nat_div_sub_le_one u 130 (by norm_num)
    have hUu' := abs_le.mp hUu
    rw [abs_le]; constructor <;> linarith only [hUu'.1, hUu'.2, hd0, hd1]
  have hp3_step := horner_step_bound_gen (m := 4) (d := 88) hp3 hP3 (by norm_num) (by norm_num)
    (by norm_num) (by unfold B_LO; norm_num) hu_le hp4_le hUu hP4_b hp4_err
  have hp2_step := horner_step_bound_gen (m := 4) (d := 54) hp2 hP2 (by norm_num) (by norm_num)
    (by norm_num) (by unfold B_LO; norm_num) hu_le hp3_step.1 hUu hP3_b (hp3_step.2.trans (by norm_num))
  have hp1_step := horner_step_bound_gen (m := 4) (d := 28) hp1 hP1 (by norm_num) (by norm_num)
    (by norm_num) (by unfold B_LO; norm_num) hu_le hp2_step.1 hUu hP2_b (hp2_step.2.trans (by norm_num))
  have hp0_step := horner_step_bound_gen (m := 4) (d := 10) hp0 hP0 (by norm_num) (by norm_num)
    (by norm_num) (by unfold B_LO; norm_num) hu_le hp1_step.1 hUu hP1_b (hp1_step.2.trans (by norm_num))
  -- omega7 Horner chain
  generalize hq4 : B_LO - u / 150 = q4
  generalize hq3 : B_LO - (u * q4) / 223338299392 = q3
  generalize hq2 : B_LO - (u * q3) / 141733920768 = q2
  generalize hq1 : B_LO - (u * q2) / 77309411328 = q1
  generalize hq0 : B_LO - (u * q1) / 30064771072 = q0
  rcases real_om7_horner_chain y with ⟨Q4, Q3, Q2, Q1, Q0, hQ4, hQ3, hQ2, hQ1, hQ0, hQ0_poly⟩
  rw [hU_def] at hQ4 hQ3 hQ2 hQ1 hQ0
  have hQ4_b : 0 ≤ Q4 ∧ Q4 ≤ (B_LO : ℝ) := by
    rw [← hQ4]; exact ⟨by linarith only [hU0, hU_le, hBLO_pos], by linarith only [hU0, hU_le]⟩
  have hQ3_b := horner_stage_bounds_gen hQ3 (by norm_num : (0 : ℝ) < 4) (by norm_num) hBLO_pos hU0 hU_le hQ4_b.1 hQ4_b.2
  have hQ2_b := horner_stage_bounds_gen hQ2 (by norm_num : (0 : ℝ) < 4) (by norm_num) hBLO_pos hU0 hU_le hQ3_b.1 hQ3_b.2
  have hQ1_b := horner_stage_bounds_gen hQ1 (by norm_num : (0 : ℝ) < 4) (by norm_num) hBLO_pos hU0 hU_le hQ2_b.1 hQ2_b.2
  have hq4_le : q4 ≤ B_LO := by rw [← hq4]; exact Nat.sub_le _ _
  have hq4_err : |(q4 : ℝ) - Q4| ≤ 2 := by
    have hsub : u / 150 ≤ B_LO := by unfold B_LO at hu_le ⊢; omega
    rw [← hq4, ← hQ4, Nat.cast_sub hsub]
    have ⟨hd0, hd1⟩ := nat_div_sub_le_one u 150 (by norm_num)
    have hUu' := abs_le.mp hUu
    rw [abs_le]; constructor <;> linarith only [hUu'.1, hUu'.2, hd0, hd1]
  have hq3_step := horner_step_bound_gen (m := 4) (d := 104) hq3 hQ3 (by norm_num) (by norm_num)
    (by norm_num) (by unfold B_LO; norm_num) hu_le hq4_le hUu hQ4_b hq4_err
  have hq2_step := horner_step_bound_gen (m := 4) (d := 66) hq2 hQ2 (by norm_num) (by norm_num)
    (by norm_num) (by unfold B_LO; norm_num) hu_le hq3_step.1 hUu hQ3_b (hq3_step.2.trans (by norm_num))
  have hq1_step := horner_step_bound_gen (m := 4) (d := 36) hq1 hQ1 (by norm_num) (by norm_num)
    (by norm_num) (by unfold B_LO; norm_num) hu_le hq2_step.1 hUu hQ2_b (hq2_step.2.trans (by norm_num))
  have hq0_step := horner_step_bound_gen (m := 4) (d := 14) hq0 hQ0 (by norm_num) (by norm_num)
    (by norm_num) (by unfold B_LO; norm_num) hu_le hq1_step.1 hUu hQ1_b (hq1_step.2.trans (by norm_num))
  have hy12 : y ^ 12 ≤ (2 : ℝ) ^ 12 := pow_le_pow_left₀ hy0 hy2 12
  have hom5_tay : (B_LO : ℝ) * |omega5 y - omega5Poly10 y| ≤ 283 := by
    have ht := abs_omega5_sub_omega5Poly10_le y
    have hmul : (B_LO : ℝ) * |omega5 y - omega5Poly10 y| ≤
        (B_LO : ℝ) * ((2 : ℝ) ^ 12 / 31135104000) :=
      mul_le_mul_of_nonneg_left (ht.trans (div_le_div_of_nonneg_right hy12 (by norm_num))) hBLO_pos.le
    rw [hBLO_val] at hmul ⊢; exact hmul.trans (by norm_num)
  have hom7_tay : (B_LO : ℝ) * |omega7 y - omega7Poly10 y| ≤ 84 := by
    have ht := abs_omega7_sub_omega7Poly10_le y
    have hmul : (B_LO : ℝ) * |omega7 y - omega7Poly10 y| ≤
        (B_LO : ℝ) * ((2 : ℝ) ^ 12 / 105859353600) :=
      mul_le_mul_of_nonneg_left (ht.trans (div_le_div_of_nonneg_right hy12 (by norm_num))) hBLO_pos.le
    rw [hBLO_val] at hmul ⊢; exact hmul.trans (by norm_num)
  refine ⟨?_, ?_⟩
  · have hrew : (p0 : ℝ) - (B_LO : ℝ) * omega5 y =
        ((p0 : ℝ) - P0) - (B_LO : ℝ) * (omega5 y - omega5Poly10 y) := by rw [hP0_poly]; ring
    calc |(p0 : ℝ) - (B_LO : ℝ) * omega5 y|
      _ = |((p0 : ℝ) - P0) - (B_LO : ℝ) * (omega5 y - omega5Poly10 y)| := by rw [hrew]
      _ ≤ |(p0 : ℝ) - P0| + (B_LO : ℝ) * |omega5 y - omega5Poly10 y| := by
          refine (abs_sub _ _).trans ?_; rw [abs_mul, abs_of_pos hBLO_pos]
      _ ≤ (1 + (1 + 2 * (4 : Nat)) / 10) + 283 := add_le_add hp0_step.2 hom5_tay
      _ ≤ 290 := by norm_num
  · have hrew : (q0 : ℝ) - (B_LO : ℝ) * omega7 y =
        ((q0 : ℝ) - Q0) - (B_LO : ℝ) * (omega7 y - omega7Poly10 y) := by rw [hQ0_poly]; ring
    calc |(q0 : ℝ) - (B_LO : ℝ) * omega7 y|
      _ = |((q0 : ℝ) - Q0) - (B_LO : ℝ) * (omega7 y - omega7Poly10 y)| := by rw [hrew]
      _ ≤ |(q0 : ℝ) - Q0| + (B_LO : ℝ) * |omega7 y - omega7Poly10 y| := by
          refine (abs_sub _ _).trans ?_; rw [abs_mul, abs_of_pos hBLO_pos]
      _ ≤ (1 + (1 + 2 * (4 : Nat)) / 14) + 84 := add_le_add hq0_step.2 hom7_tay
      _ ≤ 90 := by norm_num

/-- **Master Soundness of `evalOm5Om7Nat`**:
For any positive rational radius `r = rNum / rDen` with certified `2^48`-scale floor `rHi` and any
positive grid numerator `1 ≤ t0Num ≤ T_TAIL_MAX_NUM`, if `(evalOm5Om7Nat rNum rDen rHi t0Num).1 = true`,
then the returned pair approximates `(2^31 * omega5(r * t0Num / 1024), 2^31 * omega7(r * t0Num / 1024))`
within `(7, 25)`. -/
theorem evalOm5Om7Nat_sound {rNum rDen rHi t0Num : Nat}
    (hrNum : 1 ≤ rNum) (hrDen : 1 ≤ rDen)
    (hr_lo : rHi * rDen ≤ B_HI * rNum)
    (hr_hi : B_HI * rNum ≤ (rHi + 1) * rDen)
    (ht0_lo : 1 ≤ t0Num) (ht0_hi : t0Num ≤ T_TAIL_MAX_NUM) :
    let res := evalOm5Om7Nat rNum rDen rHi t0Num
    let y : ℝ := ((rNum : ℝ) / (rDen : ℝ)) * ((t0Num : ℝ) / 1024)
    res.1 = true →
    |(res.2.1).toReal - (B_LO : ℝ) * omega5 y| ≤ 290 ∧
    |(res.2.2).toReal - (B_LO : ℝ) * omega7 y| ≤ 90 := by
  dsimp only [evalOm5Om7Nat]
  simp only [nat_mul_def, nat_div_def, nat_sub_def]
  let n : Nat := rNum * t0Num
  let dy : Nat := T_GRID * rDen
  have hn_pos : 1 ≤ n := Nat.mul_pos hrNum ht0_lo
  have hdy_pos : 1 ≤ dy := Nat.mul_pos (by unfold T_GRID; norm_num) hrDen
  have hdyR_pos : (0 : ℝ) < (dy : ℝ) := by exact_mod_cast hdy_pos
  have hnR_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hy_eq : ((rNum : ℝ) / (rDen : ℝ)) * ((t0Num : ℝ) / 1024) = (n : ℝ) / (dy : ℝ) := by
    dsimp only [n, dy]; unfold T_GRID; push_cast; ring
  by_cases hge : 2 * dy ≤ n
  · -- Large argument branch: `y ≥ 2`
    have hble : Nat.ble (2 * (T_GRID * rDen)) (rNum * t0Num) = true := Nat.ble_eq.mpr hge
    simp only [hble, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    generalize hsc : evalSinCosNat rHi t0Num = sc
    by_cases hsc_ok : sc.ok = true
    · simp only [hsc_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      intro _
      have hrDenR_pos : (0 : ℝ) < (rDen : ℝ) := by exact_mod_cast hrDen
      have hr_loR : (rHi : ℝ) ≤ (B_HI : ℝ) * ((rNum : ℝ) / (rDen : ℝ)) := by
        rw [mul_div_assoc', le_div_iff₀ hrDenR_pos]; exact_mod_cast hr_lo
      have hr_hiR : (B_HI : ℝ) * ((rNum : ℝ) / (rDen : ℝ)) ≤ (rHi : ℝ) + 1 := by
        rw [mul_div_assoc', div_le_iff₀ hrDenR_pos]; exact_mod_cast hr_hi
      have htrig := evalSinCosNat_sound hr_loR hr_hiR ht0_hi (by rwa [hsc])
      dsimp only at htrig
      rw [hsc] at htrig
      rcases htrig with ⟨_, _, hsin_err, hcos_err⟩
      let y : ℝ := ((rNum : ℝ) / (rDen : ℝ)) * ((t0Num : ℝ) / 1024)
      let sR : ℝ := (sSigned (!sc.sinNeg) sc.sinMag).toReal
      let cR : ℝ := (sSigned (!sc.cosNeg) sc.cosMag).toReal
      have hy_ge2 : 2 ≤ y := by
        dsimp only [y]; rw [hy_eq, le_div_iff₀ hdyR_pos]; exact_mod_cast hge
      have hy_pos : 0 < y := by linarith
      have hBLO_pos : (0 : ℝ) < (B_LO : ℝ) := by unfold B_LO; positivity
      -- Bound for omega5:
      let inner5 : SInt := sAdd (sMulNat (sSigned (!sc.sinNeg) sc.sinMag) dy)
                                (sNeg (sMulNat (sSigned (!sc.cosNeg) sc.cosMag) n))
      have hn3_pos : 1 ≤ n * n * n := Nat.mul_pos (Nat.mul_pos hn_pos hn_pos) hn_pos
      have htdiv5 := abs_sTdivNat_sub_div_le (sMulNat inner5 (3 * (dy * dy))) hn3_pos
      have hexact5 :
          (sMulNat inner5 (3 * (dy * dy))).toReal / ((n * n * n : Nat) : ℝ) -
            (B_LO : ℝ) * omega5 y =
          (3 * (dy : ℝ) ^ 3 * (sR - (B_LO : ℝ) * Real.sin y) -
           3 * (dy : ℝ) ^ 2 * (n : ℝ) * (cR - (B_LO : ℝ) * Real.cos y)) / ((n : ℝ) ^ 3) := by
        dsimp only [inner5, sR, cR]
        rw [omega5_of_ne_zero hy_pos.ne']
        simp only [sMulNat_toReal, sAdd_toReal, sNeg_toReal, Nat.cast_mul, Nat.cast_ofNat]
        generalize Real.sin y = sinY
        generalize Real.cos y = cosY
        have hy_nd : y = (n : ℝ) / (dy : ℝ) := hy_eq
        rw [hy_nd]
        field_simp [hnR_pos.ne', hdyR_pos.ne']
        ring
      have hprop5 :
          |(3 * (dy : ℝ) ^ 3 * (sR - (B_LO : ℝ) * Real.sin y) -
            3 * (dy : ℝ) ^ 2 * (n : ℝ) * (cR - (B_LO : ℝ) * Real.cos y)) / ((n : ℝ) ^ 3)| ≤ 6 := by
        rw [abs_div, abs_of_pos (pow_pos hnR_pos 3), div_le_iff₀ (pow_pos hnR_pos 3)]
        have h1 : |3 * (dy : ℝ) ^ 3 * (sR - (B_LO : ℝ) * Real.sin y) -
            3 * (dy : ℝ) ^ 2 * (n : ℝ) * (cR - (B_LO : ℝ) * Real.cos y)| ≤
            15 * (dy : ℝ) ^ 3 + 15 * (dy : ℝ) ^ 2 * (n : ℝ) := by
          calc |3 * (dy : ℝ) ^ 3 * (sR - (B_LO : ℝ) * Real.sin y) -
                3 * (dy : ℝ) ^ 2 * (n : ℝ) * (cR - (B_LO : ℝ) * Real.cos y)|
            _ ≤ |3 * (dy : ℝ) ^ 3 * (sR - (B_LO : ℝ) * Real.sin y)| +
                |3 * (dy : ℝ) ^ 2 * (n : ℝ) * (cR - (B_LO : ℝ) * Real.cos y)| := abs_sub _ _
            _ = 3 * (dy : ℝ) ^ 3 * |sR - (B_LO : ℝ) * Real.sin y| +
                3 * (dy : ℝ) ^ 2 * (n : ℝ) * |cR - (B_LO : ℝ) * Real.cos y| := by
                rw [abs_mul, abs_of_pos (by positivity : 0 < 3 * (dy : ℝ) ^ 3),
                    abs_mul, abs_of_pos (by positivity : 0 < 3 * (dy : ℝ) ^ 2 * (n : ℝ))]
            _ ≤ 3 * (dy : ℝ) ^ 3 * 5 + 3 * (dy : ℝ) ^ 2 * (n : ℝ) * 5 :=
                add_le_add
                  (mul_le_mul_of_nonneg_left hsin_err (by positivity))
                  (mul_le_mul_of_nonneg_left hcos_err (by positivity))
            _ = 15 * (dy : ℝ) ^ 3 + 15 * (dy : ℝ) ^ 2 * (n : ℝ) := by ring
        have hgeR : 2 * (dy : ℝ) ≤ (n : ℝ) := by exact_mod_cast hge
        have h2 : 15 * (dy : ℝ) ^ 3 + 15 * (dy : ℝ) ^ 2 * (n : ℝ) ≤ 6 * (n : ℝ) ^ 3 := by
          have : 0 ≤ ((n : ℝ) - 2 * (dy : ℝ)) *
              (6 * (n : ℝ) ^ 2 + 12 * (n : ℝ) * (dy : ℝ) + 9 * (dy : ℝ) ^ 2) +
              3 * (dy : ℝ) ^ 2 * ((n : ℝ) - 2 * (dy : ℝ)) + 3 * (dy : ℝ) ^ 3 := by positivity
          nlinarith [sq_nonneg ((n : ℝ) - 2 * (dy : ℝ))]
        exact h1.trans h2
      -- Bound for omega7:
      have h3dy2_le : 3 * (dy * dy) ≤ n * n := by
        have h4 : 4 * (dy * dy) ≤ n * n := by
          calc 4 * (dy * dy) = (2 * dy) * (2 * dy) := by ring
            _ ≤ n * n := Nat.mul_le_mul hge hge
        omega
      let inner7 : SInt :=
        sAdd (sNeg (sMulNat (sSigned (!sc.sinNeg) sc.sinMag) (n * n - 3 * (dy * dy))))
             (sNeg (sMulNat (sSigned (!sc.cosNeg) sc.cosMag) (3 * (n * dy))))
      have hn5_pos : 1 ≤ n * n * n * (n * n) :=
        Nat.mul_pos hn3_pos (Nat.mul_pos hn_pos hn_pos)
      have htdiv7 := abs_sTdivNat_sub_div_le (sMulNat inner7 (15 * (dy * dy * dy))) hn5_pos
      have hexact7 :
          (sMulNat inner7 (15 * (dy * dy * dy))).toReal / ((n * n * n * (n * n) : Nat) : ℝ) -
            (B_LO : ℝ) * omega7 y =
          (15 * (dy : ℝ) ^ 3 * (-(((n : ℝ) ^ 2 - 3 * (dy : ℝ) ^ 2) * (sR - (B_LO : ℝ) * Real.sin y)) -
           3 * (n : ℝ) * (dy : ℝ) * (cR - (B_LO : ℝ) * Real.cos y))) / ((n : ℝ) ^ 5) := by
        dsimp only [inner7, sR, cR]
        rw [omega7_of_ne_zero hy_pos.ne']
        simp only [sMulNat_toReal, sAdd_toReal, sNeg_toReal, Nat.cast_sub h3dy2_le,
          Nat.cast_mul, Nat.cast_ofNat]
        generalize Real.sin y = sinY
        generalize Real.cos y = cosY
        have hy_nd : y = (n : ℝ) / (dy : ℝ) := hy_eq
        rw [hy_nd]
        field_simp [hnR_pos.ne', hdyR_pos.ne']
        ring
      have hprop7 :
          |(15 * (dy : ℝ) ^ 3 * (-(((n : ℝ) ^ 2 - 3 * (dy : ℝ) ^ 2) * (sR - (B_LO : ℝ) * Real.sin y)) -
            3 * (n : ℝ) * (dy : ℝ) * (cR - (B_LO : ℝ) * Real.cos y))) / ((n : ℝ) ^ 5)| ≤ 24 := by
        rw [abs_div, abs_of_pos (pow_pos hnR_pos 5), div_le_iff₀ (pow_pos hnR_pos 5)]
        have hgeR : 2 * (dy : ℝ) ≤ (n : ℝ) := by exact_mod_cast hge
        have hsub_nn : 0 ≤ (n : ℝ) ^ 2 - 3 * (dy : ℝ) ^ 2 := by nlinarith
        have h1 :
            |15 * (dy : ℝ) ^ 3 * (-(((n : ℝ) ^ 2 - 3 * (dy : ℝ) ^ 2) * (sR - (B_LO : ℝ) * Real.sin y)) -
              3 * (n : ℝ) * (dy : ℝ) * (cR - (B_LO : ℝ) * Real.cos y))| ≤
            75 * (dy : ℝ) ^ 3 * ((n : ℝ) ^ 2 - 3 * (dy : ℝ) ^ 2 + 3 * (n : ℝ) * (dy : ℝ)) := by
          rw [abs_mul, abs_of_pos (by positivity : 0 < 15 * (dy : ℝ) ^ 3)]
          have hinner :
              |-(((n : ℝ) ^ 2 - 3 * (dy : ℝ) ^ 2) * (sR - (B_LO : ℝ) * Real.sin y)) -
                3 * (n : ℝ) * (dy : ℝ) * (cR - (B_LO : ℝ) * Real.cos y)| ≤
              ((n : ℝ) ^ 2 - 3 * (dy : ℝ) ^ 2) * 5 + 3 * (n : ℝ) * (dy : ℝ) * 5 := by
            calc |-(((n : ℝ) ^ 2 - 3 * (dy : ℝ) ^ 2) * (sR - (B_LO : ℝ) * Real.sin y)) -
                  3 * (n : ℝ) * (dy : ℝ) * (cR - (B_LO : ℝ) * Real.cos y)|
              _ ≤ |-(((n : ℝ) ^ 2 - 3 * (dy : ℝ) ^ 2) * (sR - (B_LO : ℝ) * Real.sin y))| +
                  |3 * (n : ℝ) * (dy : ℝ) * (cR - (B_LO : ℝ) * Real.cos y)| := abs_sub _ _
              _ = ((n : ℝ) ^ 2 - 3 * (dy : ℝ) ^ 2) * |sR - (B_LO : ℝ) * Real.sin y| +
                  3 * (n : ℝ) * (dy : ℝ) * |cR - (B_LO : ℝ) * Real.cos y| := by
                  rw [abs_neg, abs_mul, abs_of_nonneg hsub_nn, abs_mul,
                    abs_of_pos (by positivity : 0 < 3 * (n : ℝ) * (dy : ℝ))]
              _ ≤ ((n : ℝ) ^ 2 - 3 * (dy : ℝ) ^ 2) * 5 + 3 * (n : ℝ) * (dy : ℝ) * 5 :=
                  add_le_add (mul_le_mul_of_nonneg_left hsin_err hsub_nn)
                    (mul_le_mul_of_nonneg_left hcos_err (by positivity))
          calc 15 * (dy : ℝ) ^ 3 *
                |-(((n : ℝ) ^ 2 - 3 * (dy : ℝ) ^ 2) * (sR - (B_LO : ℝ) * Real.sin y)) -
                  3 * (n : ℝ) * (dy : ℝ) * (cR - (B_LO : ℝ) * Real.cos y)|
            _ ≤ 15 * (dy : ℝ) ^ 3 *
                  (((n : ℝ) ^ 2 - 3 * (dy : ℝ) ^ 2) * 5 + 3 * (n : ℝ) * (dy : ℝ) * 5) :=
                mul_le_mul_of_nonneg_left hinner (by positivity)
            _ = 75 * (dy : ℝ) ^ 3 * ((n : ℝ) ^ 2 - 3 * (dy : ℝ) ^ 2 + 3 * (n : ℝ) * (dy : ℝ)) := by
                ring
        have h2 :
            75 * (dy : ℝ) ^ 3 * ((n : ℝ) ^ 2 - 3 * (dy : ℝ) ^ 2 + 3 * (n : ℝ) * (dy : ℝ)) ≤
              24 * (n : ℝ) ^ 5 := by
          -- Write `n = 2 * dy + k` with `k ≥ 0`: EVERY coefficient of `dy^a * k^b` in RHS - LHS is positive!
          let k : ℝ := (n : ℝ) - 2 * (dy : ℝ)
          have hk : 0 ≤ k := by dsimp [k]; linarith
          have hn_k : (n : ℝ) = 2 * (dy : ℝ) + k := by dsimp [k]; ring
          have hdiff_nn :
              0 ≤ 24 * (2 * (dy : ℝ) + k) ^ 5 -
                75 * (dy : ℝ) ^ 3 * ((2 * (dy : ℝ) + k) ^ 2 - 3 * (dy : ℝ) ^ 2 +
                  3 * (2 * (dy : ℝ) + k) * (dy : ℝ)) := by
            have hid :
                24 * (2 * (dy : ℝ) + k) ^ 5 -
                  75 * (dy : ℝ) ^ 3 * ((2 * (dy : ℝ) + k) ^ 2 - 3 * (dy : ℝ) ^ 2 +
                    3 * (2 * (dy : ℝ) + k) * (dy : ℝ)) =
                243 * (dy : ℝ) ^ 5 + 1395 * (dy : ℝ) ^ 4 * k + 1845 * (dy : ℝ) ^ 3 * k ^ 2 +
                  960 * (dy : ℝ) ^ 2 * k ^ 3 + 240 * (dy : ℝ) * k ^ 4 + 24 * k ^ 5 := by ring
            rw [hid]; positivity
          rw [hn_k]; linarith only [hdiff_nn]
        exact h1.trans h2
      refine ⟨?_, ?_⟩
      · calc |(sTdivNat (sMulNat inner5 (3 * (dy * dy))) (n * n * n)).toReal - (B_LO : ℝ) * omega5 y|
          _ ≤ |(sTdivNat (sMulNat inner5 (3 * (dy * dy))) (n * n * n)).toReal -
                (sMulNat inner5 (3 * (dy * dy))).toReal / ((n * n * n : Nat) : ℝ)| +
              |(sMulNat inner5 (3 * (dy * dy))).toReal / ((n * n * n : Nat) : ℝ) -
                (B_LO : ℝ) * omega5 y| := by
              simpa using abs_add_le
                ((sTdivNat (sMulNat inner5 (3 * (dy * dy))) (n * n * n)).toReal -
                  (sMulNat inner5 (3 * (dy * dy))).toReal / ((n * n * n : Nat) : ℝ))
                ((sMulNat inner5 (3 * (dy * dy))).toReal / ((n * n * n : Nat) : ℝ) -
                  (B_LO : ℝ) * omega5 y)
          _ ≤ 1 + 6 := by rw [hexact5]; exact add_le_add htdiv5 hprop5
          _ ≤ 290 := by norm_num
      · calc |(sTdivNat (sMulNat inner7 (15 * (dy * dy * dy))) (n * n * n * (n * n))).toReal -
                (B_LO : ℝ) * omega7 y|
          _ ≤ |(sTdivNat (sMulNat inner7 (15 * (dy * dy * dy))) (n * n * n * (n * n))).toReal -
                (sMulNat inner7 (15 * (dy * dy * dy))).toReal / ((n * n * n * (n * n) : Nat) : ℝ)| +
              |(sMulNat inner7 (15 * (dy * dy * dy))).toReal / ((n * n * n * (n * n) : Nat) : ℝ) -
                (B_LO : ℝ) * omega7 y| := by
              simpa using abs_add_le
                ((sTdivNat (sMulNat inner7 (15 * (dy * dy * dy))) (n * n * n * (n * n))).toReal -
                  (sMulNat inner7 (15 * (dy * dy * dy))).toReal / ((n * n * n * (n * n) : Nat) : ℝ))
                ((sMulNat inner7 (15 * (dy * dy * dy))).toReal / ((n * n * n * (n * n) : Nat) : ℝ) -
                  (B_LO : ℝ) * omega7 y)
          _ ≤ 1 + 24 := by rw [hexact7]; exact add_le_add htdiv7 hprop7
          _ ≤ 90 := by norm_num
    · have hsc_f : sc.ok = false := Bool.eq_false_iff.mpr hsc_ok
      simp [hsc_f]
  · -- Small argument branch: `0 < y < 2`
    have hble : Nat.ble (2 * (T_GRID * rDen)) (rNum * t0Num) = false :=
      Bool.eq_false_iff.mpr (fun h => hge (Nat.ble_eq.mp h))
    have hlt : n < 2 * dy := Nat.lt_of_not_le hge
    simp only [hble, Bool.not_false, ↓reduceIte]
    intro _
    let y : ℝ := ((rNum : ℝ) / (rDen : ℝ)) * ((t0Num : ℝ) / 1024)
    have hy0 : 0 ≤ y := by dsimp [y]; positivity
    have hy2 : y ≤ 2 := by
      dsimp [y]; rw [hy_eq, div_le_iff₀ hdyR_pos]
      have : (n : ℝ) ≤ 2 * (dy : ℝ) := by exact_mod_cast hlt.le
      linarith
    let u : Nat := (B_LO * (n * n)) / (dy * dy)
    have hu_le : u ≤ 4 * B_LO := by
      dsimp only [u]
      have hsq : n * n ≤ 4 * (dy * dy) := by
        calc n * n ≤ (2 * dy) * (2 * dy) := Nat.mul_le_mul hlt.le hlt.le
          _ = 4 * (dy * dy) := by ring
      have hmul : B_LO * (n * n) ≤ (4 * B_LO) * (dy * dy) := by
        calc B_LO * (n * n) ≤ B_LO * (4 * (dy * dy)) := Nat.mul_le_mul_left B_LO hsq
          _ = (4 * B_LO) * (dy * dy) := by ring
      have hdy2_pos : 0 < dy * dy := Nat.mul_pos hdy_pos hdy_pos
      have hdiv := Nat.div_le_div_right hmul (c := dy * dy)
      rwa [Nat.mul_div_cancel (4 * B_LO) hdy2_pos] at hdiv
    have hUu : |(B_LO : ℝ) * y ^ 2 - (u : ℝ)| ≤ 1 := by
      have hdy2_pos : 1 ≤ dy * dy := Nat.mul_pos hdy_pos hdy_pos
      have ⟨hd0, hd1⟩ := nat_div_sub_le_one (B_LO * (n * n)) (dy * dy) hdy2_pos
      have heq_U : (B_LO : ℝ) * y ^ 2 = ((B_LO * (n * n) : Nat) : ℝ) / ((dy * dy : Nat) : ℝ) := by
        dsimp [y]; rw [hy_eq]; push_cast; ring
      rw [heq_U]; dsimp only [u]
      rw [abs_le]; constructor <;> linarith only [hd0, hd1]
    exact evalOm5Om7SmallFromU_sound hy0 hy2 hu_le hUu


/-! ### `minNat` Lemmas, Degree-16 Polynomial Enclosures, and `evalOm9Om11Nat_sound` -/

theorem minNat_le_left (a b : Nat) : minNat a b ≤ a := by
  unfold minNat
  by_cases h : a ≤ b
  · simp [Nat.ble_eq.mpr h]
  · have hf : Nat.ble a b = false := Bool.eq_false_iff.mpr (fun hb => h (Nat.ble_eq.mp hb))
    simp [hf]; omega

theorem minNat_le_right (a b : Nat) : minNat a b ≤ b := by
  unfold minNat
  by_cases h : a ≤ b
  · simp [Nat.ble_eq.mpr h, h]
  · have hf : Nat.ble a b = false := Bool.eq_false_iff.mpr (fun hb => h (Nat.ble_eq.mp hb))
    simp [hf]

def cosPoly16 (z : ℝ) : ℝ :=
  1 - z ^ 2 / 2 + z ^ 4 / 24 - z ^ 6 / 720 + z ^ 8 / 40320 - z ^ 10 / 3628800 +
    z ^ 12 / 479001600 - z ^ 14 / 87178291200 + z ^ 16 / 20922789888000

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

def omega9Poly16 (y : ℝ) : ℝ :=
  1 - y ^ 2 / 18 + y ^ 4 / 792 - y ^ 6 / 61776 + y ^ 8 / 7413120 -
    y ^ 10 / 1260230400 + y ^ 12 / 287332531200 - y ^ 14 / 84475764172800 +
    y ^ 16 / 31087081215590400

def omega11Poly16 (y : ℝ) : ℝ :=
  1 - y ^ 2 / 22 + y ^ 4 / 1144 - y ^ 6 / 102960 + y ^ 8 / 14002560 -
    y ^ 10 / 2660486400 + y ^ 12 / 670442572800 - y ^ 14 / 215882508441600 +
    y ^ 16 / 86353003376640000

private theorem hasDerivAt_poly_odd13_terms
    (c1 c3 c5 c7 c9 c11 c13 c15 c17 c19 c21 c23 c25 u : ℝ) :
    HasDerivAt
      (fun x : ℝ => c1 * x + c3 * x ^ 3 + c5 * x ^ 5 + c7 * x ^ 7 +
        c9 * x ^ 9 + c11 * x ^ 11 + c13 * x ^ 13 + c15 * x ^ 15 +
        c17 * x ^ 17 + c19 * x ^ 19 + c21 * x ^ 21 + c23 * x ^ 23 + c25 * x ^ 25)
      (c1 + 3 * c3 * u ^ 2 + 5 * c5 * u ^ 4 + 7 * c7 * u ^ 6 +
        9 * c9 * u ^ 8 + 11 * c11 * u ^ 10 + 13 * c13 * u ^ 12 + 15 * c15 * u ^ 14 +
        17 * c17 * u ^ 16 + 19 * c19 * u ^ 18 + 21 * c21 * u ^ 20 +
        23 * c23 * u ^ 22 + 25 * c25 * u ^ 24) u := by
  have h8 := hasDerivAt_poly_odd8 c1 c3 c5 c7 c9 c11 c13 c15 u
  have h17 := (hasDerivAt_pow 17 u).const_mul c17
  have h19 := (hasDerivAt_pow 19 u).const_mul c19
  have h21 := (hasDerivAt_pow 21 u).const_mul c21
  have h23 := (hasDerivAt_pow 23 u).const_mul c23
  have h25 := (hasDerivAt_pow 25 u).const_mul c25
  convert ((((h8.add h17).add h19).add h21).add h23).add h25 using 1
  push_cast; ring

theorem abs_omega9_sub_omega9Poly16_le (y : ℝ) :
    |omega9 y - omega9Poly16 y| ≤ y ^ 18 / 13989186547015680000 := by
  have hpoly_int :
      (35 / 32 : ℝ) * (∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ 3 * cosPoly16 (y * u)) =
        omega9Poly16 y := by
    let a0 : ℝ := 1
    let a2 : ℝ := -y ^ 2 / 2
    let a4 : ℝ := y ^ 4 / 24
    let a6 : ℝ := -y ^ 6 / 720
    let a8 : ℝ := y ^ 8 / 40320
    let a10 : ℝ := -y ^ 10 / 3628800
    let a12 : ℝ := y ^ 12 / 479001600
    let a14 : ℝ := -y ^ 14 / 87178291200
    let a16 : ℝ := y ^ 16 / 20922789888000
    let c1 : ℝ := a0
    let c3 : ℝ := (a2 - 3 * a0) / 3
    let c5 : ℝ := (a4 - 3 * a2 + 3 * a0) / 5
    let c7 : ℝ := (a6 - 3 * a4 + 3 * a2 - a0) / 7
    let c9 : ℝ := (a8 - 3 * a6 + 3 * a4 - a2) / 9
    let c11 : ℝ := (a10 - 3 * a8 + 3 * a6 - a4) / 11
    let c13 : ℝ := (a12 - 3 * a10 + 3 * a8 - a6) / 13
    let c15 : ℝ := (a14 - 3 * a12 + 3 * a10 - a8) / 15
    let c17 : ℝ := (a16 - 3 * a14 + 3 * a12 - a10) / 17
    let c19 : ℝ := (-3 * a16 + 3 * a14 - a12) / 19
    let c21 : ℝ := (3 * a16 - a14) / 21
    let c23 : ℝ := (-a16) / 23
    let F : ℝ → ℝ := fun u =>
      c1 * u + c3 * u ^ 3 + c5 * u ^ 5 + c7 * u ^ 7 + c9 * u ^ 9 + c11 * u ^ 11 +
      c13 * u ^ 13 + c15 * u ^ 15 + c17 * u ^ 17 + c19 * u ^ 19 + c21 * u ^ 21 +
      c23 * u ^ 23 + 0 * u ^ 25
    have hd : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt F ((1 - u ^ 2) ^ 3 * cosPoly16 (y * u)) u := by
      intro u _
      convert hasDerivAt_poly_odd13_terms c1 c3 c5 c7 c9 c11 c13 c15 c17 c19 c21 c23 0 u using 1
      dsimp only [c1, c3, c5, c7, c9, c11, c13, c15, c17, c19, c21, c23,
        a0, a2, a4, a6, a8, a10, a12, a14, a16]
      unfold cosPoly16; ring
    have hc : Continuous (fun u : ℝ => (1 - u ^ 2) ^ 3 * cosPoly16 (y * u)) := by
      unfold cosPoly16; continuity
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
    dsimp only [F, c1, c3, c5, c7, c9, c11, c13, c15, c17, c19, c21, c23,
      a0, a2, a4, a6, a8, a10, a12, a14, a16]
    unfold omega9Poly16; ring
  have hrem_int :
      (∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ 3 * ((y * u) ^ 18 / 6402373705728000)) =
        (32 / 35 : ℝ) * (y ^ 18 / 13989186547015680000) := by
    let G : ℝ → ℝ := fun u =>
      (y ^ 18 / 6402373705728000) *
        (u ^ 19 / 19 - u ^ 21 / 7 + 3 * u ^ 23 / 23 - u ^ 25 / 25)
    have hd : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt G ((1 - u ^ 2) ^ 3 * ((y * u) ^ 18 / 6402373705728000)) u := by
      intro u _
      have h19 := (hasDerivAt_pow 19 u).div_const (19 : ℝ)
      have h21 := (hasDerivAt_pow 21 u).div_const (7 : ℝ)
      have h23 := ((hasDerivAt_pow 23 u).const_mul 3).div_const (23 : ℝ)
      have h25 := (hasDerivAt_pow 25 u).div_const (25 : ℝ)
      convert (((h19.sub h21).add h23).sub h25).const_mul (y ^ 18 / 6402373705728000) using 1
      push_cast; ring
    have hc : Continuous (fun u : ℝ =>
        (1 - u ^ 2) ^ 3 * ((y * u) ^ 18 / 6402373705728000)) := by continuity
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
    dsimp only [G]; ring
  rw [omega9_eq_integral y, ← hpoly_int, ← mul_sub]
  have hc1 : Continuous (fun u : ℝ => (1 - u ^ 2) ^ 3 * Real.cos (y * u)) := by continuity
  have hc2 : Continuous (fun u : ℝ => (1 - u ^ 2) ^ 3 * cosPoly16 (y * u)) := by
    unfold cosPoly16; continuity
  have hc3 : Continuous (fun u : ℝ =>
      (1 - u ^ 2) ^ 3 * ((y * u) ^ 18 / 6402373705728000)) := by continuity
  rw [← intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
    abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 35 / 32)]
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le
    (E := ℝ) (μ := MeasureTheory.volume)
    (f := fun u : ℝ => (1 - u ^ 2) ^ 3 * Real.cos (y * u) - (1 - u ^ 2) ^ 3 * cosPoly16 (y * u))
    (g := fun u : ℝ => (1 - u ^ 2) ^ 3 * ((y * u) ^ 18 / 6402373705728000))
    (a := -1) (b := 1) (by norm_num) ?_ (hc3.intervalIntegrable _ _)
  · rw [Real.norm_eq_abs, hrem_int] at hnorm
    linarith only [hnorm]
  · refine Filter.Eventually.of_forall fun u hu => ?_
    have hu1 : -1 ≤ u ∧ u ≤ 1 := ⟨hu.1.le, hu.2⟩
    have hw_nn : 0 ≤ (1 - u ^ 2) ^ 3 := pow_nonneg (by nlinarith) 3
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg hw_nn]
    exact mul_le_mul_of_nonneg_left (abs_cos_sub_cosPoly16_all (y * u)) hw_nn

theorem abs_omega11_sub_omega11Poly16_le (y : ℝ) :
    |omega11 y - omega11Poly16 y| ≤ y ^ 18 / 41967559641047040000 := by
  have hpoly_int :
      (315 / 256 : ℝ) * (∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ 4 * cosPoly16 (y * u)) =
        omega11Poly16 y := by
    let a0 : ℝ := 1
    let a2 : ℝ := -y ^ 2 / 2
    let a4 : ℝ := y ^ 4 / 24
    let a6 : ℝ := -y ^ 6 / 720
    let a8 : ℝ := y ^ 8 / 40320
    let a10 : ℝ := -y ^ 10 / 3628800
    let a12 : ℝ := y ^ 12 / 479001600
    let a14 : ℝ := -y ^ 14 / 87178291200
    let a16 : ℝ := y ^ 16 / 20922789888000
    let c1 : ℝ := a0
    let c3 : ℝ := (a2 - 4 * a0) / 3
    let c5 : ℝ := (a4 - 4 * a2 + 6 * a0) / 5
    let c7 : ℝ := (a6 - 4 * a4 + 6 * a2 - 4 * a0) / 7
    let c9 : ℝ := (a8 - 4 * a6 + 6 * a4 - 4 * a2 + a0) / 9
    let c11 : ℝ := (a10 - 4 * a8 + 6 * a6 - 4 * a4 + a2) / 11
    let c13 : ℝ := (a12 - 4 * a10 + 6 * a8 - 4 * a6 + a4) / 13
    let c15 : ℝ := (a14 - 4 * a12 + 6 * a10 - 4 * a8 + a6) / 15
    let c17 : ℝ := (a16 - 4 * a14 + 6 * a12 - 4 * a10 + a8) / 17
    let c19 : ℝ := (-4 * a16 + 6 * a14 - 4 * a12 + a10) / 19
    let c21 : ℝ := (6 * a16 - 4 * a14 + a12) / 21
    let c23 : ℝ := (-4 * a16 + a14) / 23
    let c25 : ℝ := a16 / 25
    let F : ℝ → ℝ := fun u =>
      c1 * u + c3 * u ^ 3 + c5 * u ^ 5 + c7 * u ^ 7 + c9 * u ^ 9 + c11 * u ^ 11 +
      c13 * u ^ 13 + c15 * u ^ 15 + c17 * u ^ 17 + c19 * u ^ 19 + c21 * u ^ 21 +
      c23 * u ^ 23 + c25 * u ^ 25
    have hd : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt F ((1 - u ^ 2) ^ 4 * cosPoly16 (y * u)) u := by
      intro u _
      convert hasDerivAt_poly_odd13_terms c1 c3 c5 c7 c9 c11 c13 c15 c17 c19 c21 c23 c25 u using 1
      dsimp only [c1, c3, c5, c7, c9, c11, c13, c15, c17, c19, c21, c23, c25,
        a0, a2, a4, a6, a8, a10, a12, a14, a16]
      unfold cosPoly16; ring
    have hc : Continuous (fun u : ℝ => (1 - u ^ 2) ^ 4 * cosPoly16 (y * u)) := by
      unfold cosPoly16; continuity
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
    dsimp only [F, c1, c3, c5, c7, c9, c11, c13, c15, c17, c19, c21, c23, c25,
      a0, a2, a4, a6, a8, a10, a12, a14, a16]
    unfold omega11Poly16; ring
  have hrem_int :
      (∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ 4 * ((y * u) ^ 18 / 6402373705728000)) =
        (256 / 315 : ℝ) * (y ^ 18 / 41967559641047040000) := by
    let G : ℝ → ℝ := fun u =>
      (y ^ 18 / 6402373705728000) *
        (u ^ 19 / 19 - 4 * u ^ 21 / 21 + 6 * u ^ 23 / 23 - 4 * u ^ 25 / 25 + u ^ 27 / 27)
    have hd : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt G ((1 - u ^ 2) ^ 4 * ((y * u) ^ 18 / 6402373705728000)) u := by
      intro u _
      have h19 := (hasDerivAt_pow 19 u).div_const (19 : ℝ)
      have h21 := ((hasDerivAt_pow 21 u).const_mul 4).div_const (21 : ℝ)
      have h23 := ((hasDerivAt_pow 23 u).const_mul 6).div_const (23 : ℝ)
      have h25 := ((hasDerivAt_pow 25 u).const_mul 4).div_const (25 : ℝ)
      have h27 := (hasDerivAt_pow 27 u).div_const (27 : ℝ)
      convert ((((h19.sub h21).add h23).sub h25).add h27).const_mul
        (y ^ 18 / 6402373705728000) using 1
      push_cast; ring
    have hc : Continuous (fun u : ℝ =>
        (1 - u ^ 2) ^ 4 * ((y * u) ^ 18 / 6402373705728000)) := by continuity
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
    dsimp only [G]; ring
  rw [omega11_eq_integral y, ← hpoly_int, ← mul_sub]
  have hc1 : Continuous (fun u : ℝ => (1 - u ^ 2) ^ 4 * Real.cos (y * u)) := by continuity
  have hc2 : Continuous (fun u : ℝ => (1 - u ^ 2) ^ 4 * cosPoly16 (y * u)) := by
    unfold cosPoly16; continuity
  have hc3 : Continuous (fun u : ℝ =>
      (1 - u ^ 2) ^ 4 * ((y * u) ^ 18 / 6402373705728000)) := by continuity
  rw [← intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
    abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 315 / 256)]
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le
    (E := ℝ) (μ := MeasureTheory.volume)
    (f := fun u : ℝ => (1 - u ^ 2) ^ 4 * Real.cos (y * u) - (1 - u ^ 2) ^ 4 * cosPoly16 (y * u))
    (g := fun u : ℝ => (1 - u ^ 2) ^ 4 * ((y * u) ^ 18 / 6402373705728000))
    (a := -1) (b := 1) (by norm_num) ?_ (hc3.intervalIntegrable _ _)
  · rw [Real.norm_eq_abs, hrem_int] at hnorm
    linarith only [hnorm]
  · refine Filter.Eventually.of_forall fun u _ => ?_
    have hw_nn : 0 ≤ (1 - u ^ 2) ^ 4 := by positivity
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg hw_nn]
    exact mul_le_mul_of_nonneg_left (abs_cos_sub_cosPoly16_all (y * u)) hw_nn

private theorem real_om9_horner_chain (y : ℝ) :
    ∃ (V7 V6 V5 V4 V3 V2 V1 V0 : ℝ),
      (B_LO : ℝ) - ((B_LO : ℝ) * y ^ 2) / 368 = V7 ∧
      (B_LO : ℝ) - (((B_LO : ℝ) * y ^ 2) * V7) / ((294 : ℝ) * (B_LO : ℝ)) = V6 ∧
      (B_LO : ℝ) - (((B_LO : ℝ) * y ^ 2) * V6) / ((228 : ℝ) * (B_LO : ℝ)) = V5 ∧
      (B_LO : ℝ) - (((B_LO : ℝ) * y ^ 2) * V5) / ((170 : ℝ) * (B_LO : ℝ)) = V4 ∧
      (B_LO : ℝ) - (((B_LO : ℝ) * y ^ 2) * V4) / ((120 : ℝ) * (B_LO : ℝ)) = V3 ∧
      (B_LO : ℝ) - (((B_LO : ℝ) * y ^ 2) * V3) / ((78 : ℝ) * (B_LO : ℝ)) = V2 ∧
      (B_LO : ℝ) - (((B_LO : ℝ) * y ^ 2) * V2) / ((44 : ℝ) * (B_LO : ℝ)) = V1 ∧
      (B_LO : ℝ) - (((B_LO : ℝ) * y ^ 2) * V1) / ((18 : ℝ) * (B_LO : ℝ)) = V0 ∧
      V0 = (B_LO : ℝ) * omega9Poly16 y := by
  refine ⟨_, _, _, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  unfold B_LO omega9Poly16; push_cast; ring

private theorem real_om11_horner_chain (y : ℝ) :
    ∃ (W7 W6 W5 W4 W3 W2 W1 W0 : ℝ),
      (B_LO : ℝ) - ((B_LO : ℝ) * y ^ 2) / 400 = W7 ∧
      (B_LO : ℝ) - (((B_LO : ℝ) * y ^ 2) * W7) / ((322 : ℝ) * (B_LO : ℝ)) = W6 ∧
      (B_LO : ℝ) - (((B_LO : ℝ) * y ^ 2) * W6) / ((252 : ℝ) * (B_LO : ℝ)) = W5 ∧
      (B_LO : ℝ) - (((B_LO : ℝ) * y ^ 2) * W5) / ((190 : ℝ) * (B_LO : ℝ)) = W4 ∧
      (B_LO : ℝ) - (((B_LO : ℝ) * y ^ 2) * W4) / ((136 : ℝ) * (B_LO : ℝ)) = W3 ∧
      (B_LO : ℝ) - (((B_LO : ℝ) * y ^ 2) * W3) / ((90 : ℝ) * (B_LO : ℝ)) = W2 ∧
      (B_LO : ℝ) - (((B_LO : ℝ) * y ^ 2) * W2) / ((52 : ℝ) * (B_LO : ℝ)) = W1 ∧
      (B_LO : ℝ) - (((B_LO : ℝ) * y ^ 2) * W1) / ((22 : ℝ) * (B_LO : ℝ)) = W0 ∧
      W0 = (B_LO : ℝ) * omega11Poly16 y := by
  refine ⟨_, _, _, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  unfold B_LO omega11Poly16; push_cast; ring

theorem evalOm9Om11SmallFromU_sound {u : Nat} {y : ℝ}
    (hy0 : 0 ≤ y) (hy4 : y ≤ 4)
    (hu_le : u ≤ 16 * B_LO)
    (hUu : |(B_LO : ℝ) * y ^ 2 - (u : ℝ)| ≤ 1) :
    let (om9, om11) := evalOm9Om11SmallFromU u
    |om9.toReal - (B_LO : ℝ) * omega9 y| ≤ 20 ∧
    |om11.toReal - (B_LO : ℝ) * omega11 y| ≤ 45 := by
  dsimp only [evalOm9Om11SmallFromU]
  simp only [sOfNat_toReal, nat_sub_def, nat_div_def, nat_mul_def]
  have hBLO_val : (B_LO : ℝ) = 2147483648 := by unfold B_LO; norm_num
  have hBLO_pos : (0 : ℝ) < (B_LO : ℝ) := by rw [hBLO_val]; norm_num
  generalize hU_def : (B_LO : ℝ) * y ^ 2 = U at hUu
  have hy_sq : y ^ 2 ≤ 16 := by nlinarith
  have hU0 : 0 ≤ U := by rw [← hU_def]; positivity
  have hU_le : U ≤ 16 * (B_LO : ℝ) := by rw [← hU_def]; nlinarith
  -- omega9 Horner chain
  generalize hv7 : B_LO - u / 368 = v7
  generalize hv6 : B_LO - (u * v7) / 631360192512 = v6
  generalize hv5 : B_LO - (u * v6) / 489626271744 = v5
  generalize hv4 : B_LO - (u * v5) / 365072220160 = v4
  generalize hv3 : B_LO - (u * v4) / 257698037760 = v3
  generalize hv2 : B_LO - (u * v3) / 167503724544 = v2
  generalize hv1 : B_LO - (u * v2) / 94489280512 = v1
  generalize hv0 : B_LO - (u * v1) / 38654705664 = v0
  rcases real_om9_horner_chain y with
    ⟨V7, V6, V5, V4, V3, V2, V1, V0, hV7, hV6, hV5, hV4, hV3, hV2, hV1, hV0, hV0_poly⟩
  rw [hU_def] at hV7 hV6 hV5 hV4 hV3 hV2 hV1 hV0
  have hV7_b : 0 ≤ V7 ∧ V7 ≤ (B_LO : ℝ) := by
    rw [← hV7]; exact ⟨by linarith only [hU0, hU_le, hBLO_pos], by linarith only [hU0, hU_le]⟩
  have hV6_b := horner_stage_bounds_gen hV6 (by norm_num : (0 : ℝ) < 16) (by norm_num) hBLO_pos hU0 hU_le hV7_b.1 hV7_b.2
  have hV5_b := horner_stage_bounds_gen hV5 (by norm_num : (0 : ℝ) < 16) (by norm_num) hBLO_pos hU0 hU_le hV6_b.1 hV6_b.2
  have hV4_b := horner_stage_bounds_gen hV4 (by norm_num : (0 : ℝ) < 16) (by norm_num) hBLO_pos hU0 hU_le hV5_b.1 hV5_b.2
  have hV3_b := horner_stage_bounds_gen hV3 (by norm_num : (0 : ℝ) < 16) (by norm_num) hBLO_pos hU0 hU_le hV4_b.1 hV4_b.2
  have hV2_b := horner_stage_bounds_gen hV2 (by norm_num : (0 : ℝ) < 16) (by norm_num) hBLO_pos hU0 hU_le hV3_b.1 hV3_b.2
  have hV1_b := horner_stage_bounds_gen hV1 (by norm_num : (0 : ℝ) < 16) (by norm_num) hBLO_pos hU0 hU_le hV2_b.1 hV2_b.2
  have hv7_le : v7 ≤ B_LO := by rw [← hv7]; exact Nat.sub_le _ _
  have hv7_err : |(v7 : ℝ) - V7| ≤ 2 := by
    have hsub : u / 368 ≤ B_LO := by unfold B_LO at hu_le ⊢; omega
    rw [← hv7, ← hV7, Nat.cast_sub hsub]
    have ⟨hd0, hd1⟩ := nat_div_sub_le_one u 368 (by norm_num)
    have hUu' := abs_le.mp hUu
    rw [abs_le]; constructor <;> linarith only [hUu'.1, hUu'.2, hd0, hd1]
  have hv6_step := horner_step_bound_gen (m := 16) (d := 294) hv6 hV6 (by norm_num) (by norm_num)
    (by norm_num) (by unfold B_LO; norm_num) hu_le hv7_le hUu hV7_b hv7_err
  have hv5_step := horner_step_bound_gen (m := 16) (d := 228) hv5 hV5 (by norm_num) (by norm_num)
    (by norm_num) (by unfold B_LO; norm_num) hu_le hv6_step.1 hUu hV6_b (hv6_step.2.trans (by norm_num))
  have hv4_step := horner_step_bound_gen (m := 16) (d := 170) hv4 hV4 (by norm_num) (by norm_num)
    (by norm_num) (by unfold B_LO; norm_num) hu_le hv5_step.1 hUu hV5_b (hv5_step.2.trans (by norm_num))
  have hv3_step := horner_step_bound_gen (m := 16) (d := 120) hv3 hV3 (by norm_num) (by norm_num)
    (by norm_num) (by unfold B_LO; norm_num) hu_le hv4_step.1 hUu hV4_b (hv4_step.2.trans (by norm_num))
  have hv2_step := horner_step_bound_gen (m := 16) (d := 78) hv2 hV2 (by norm_num) (by norm_num)
    (by norm_num) (by unfold B_LO; norm_num) hu_le hv3_step.1 hUu hV3_b (hv3_step.2.trans (by norm_num))
  have hv1_step := horner_step_bound_gen (m := 16) (d := 44) hv1 hV1 (by norm_num) (by norm_num)
    (by norm_num) (by unfold B_LO; norm_num) hu_le hv2_step.1 hUu hV2_b (hv2_step.2.trans (by norm_num))
  have hv0_step := horner_step_bound_gen (m := 16) (d := 18) hv0 hV0 (by norm_num) (by norm_num)
    (by norm_num) (by unfold B_LO; norm_num) hu_le hv1_step.1 hUu hV1_b (hv1_step.2.trans (by norm_num))
  -- omega11 Horner chain
  generalize hw7 : B_LO - u / 400 = w7
  generalize hw6 : B_LO - (u * w7) / 691489734656 = w6
  generalize hw5 : B_LO - (u * w6) / 541165879296 = w5
  generalize hw4 : B_LO - (u * w5) / 408021893120 = w4
  generalize hw3 : B_LO - (u * w4) / 292057776128 = w3
  generalize hw2 : B_LO - (u * w3) / 193273528320 = w2
  generalize hw1 : B_LO - (u * w2) / 111669149696 = w1
  generalize hw0 : B_LO - (u * w1) / 47244640256 = w0
  rcases real_om11_horner_chain y with
    ⟨W7, W6, W5, W4, W3, W2, W1, W0, hW7, hW6, hW5, hW4, hW3, hW2, hW1, hW0, hW0_poly⟩
  rw [hU_def] at hW7 hW6 hW5 hW4 hW3 hW2 hW1 hW0
  have hW7_b : 0 ≤ W7 ∧ W7 ≤ (B_LO : ℝ) := by
    rw [← hW7]; exact ⟨by linarith only [hU0, hU_le, hBLO_pos], by linarith only [hU0, hU_le]⟩
  have hW6_b := horner_stage_bounds_gen hW6 (by norm_num : (0 : ℝ) < 16) (by norm_num) hBLO_pos hU0 hU_le hW7_b.1 hW7_b.2
  have hW5_b := horner_stage_bounds_gen hW5 (by norm_num : (0 : ℝ) < 16) (by norm_num) hBLO_pos hU0 hU_le hW6_b.1 hW6_b.2
  have hW4_b := horner_stage_bounds_gen hW4 (by norm_num : (0 : ℝ) < 16) (by norm_num) hBLO_pos hU0 hU_le hW5_b.1 hW5_b.2
  have hW3_b := horner_stage_bounds_gen hW3 (by norm_num : (0 : ℝ) < 16) (by norm_num) hBLO_pos hU0 hU_le hW4_b.1 hW4_b.2
  have hW2_b := horner_stage_bounds_gen hW2 (by norm_num : (0 : ℝ) < 16) (by norm_num) hBLO_pos hU0 hU_le hW3_b.1 hW3_b.2
  have hW1_b := horner_stage_bounds_gen hW1 (by norm_num : (0 : ℝ) < 16) (by norm_num) hBLO_pos hU0 hU_le hW2_b.1 hW2_b.2
  have hw7_le : w7 ≤ B_LO := by rw [← hw7]; exact Nat.sub_le _ _
  have hw7_err : |(w7 : ℝ) - W7| ≤ 2 := by
    have hsub : u / 400 ≤ B_LO := by unfold B_LO at hu_le ⊢; omega
    rw [← hw7, ← hW7, Nat.cast_sub hsub]
    have ⟨hd0, hd1⟩ := nat_div_sub_le_one u 400 (by norm_num)
    have hUu' := abs_le.mp hUu
    rw [abs_le]; constructor <;> linarith only [hUu'.1, hUu'.2, hd0, hd1]
  have hw6_step := horner_step_bound_gen (m := 16) (d := 322) hw6 hW6 (by norm_num) (by norm_num)
    (by norm_num) (by unfold B_LO; norm_num) hu_le hw7_le hUu hW7_b hw7_err
  have hw5_step := horner_step_bound_gen (m := 16) (d := 252) hw5 hW5 (by norm_num) (by norm_num)
    (by norm_num) (by unfold B_LO; norm_num) hu_le hw6_step.1 hUu hW6_b (hw6_step.2.trans (by norm_num))
  have hw4_step := horner_step_bound_gen (m := 16) (d := 190) hw4 hW4 (by norm_num) (by norm_num)
    (by norm_num) (by unfold B_LO; norm_num) hu_le hw5_step.1 hUu hW5_b (hw5_step.2.trans (by norm_num))
  have hw3_step := horner_step_bound_gen (m := 16) (d := 136) hw3 hW3 (by norm_num) (by norm_num)
    (by norm_num) (by unfold B_LO; norm_num) hu_le hw4_step.1 hUu hW4_b (hw4_step.2.trans (by norm_num))
  have hw2_step := horner_step_bound_gen (m := 16) (d := 90) hw2 hW2 (by norm_num) (by norm_num)
    (by norm_num) (by unfold B_LO; norm_num) hu_le hw3_step.1 hUu hW3_b (hw3_step.2.trans (by norm_num))
  have hw1_step := horner_step_bound_gen (m := 16) (d := 52) hw1 hW1 (by norm_num) (by norm_num)
    (by norm_num) (by unfold B_LO; norm_num) hu_le hw2_step.1 hUu hW2_b (hw2_step.2.trans (by norm_num))
  have hw0_step := horner_step_bound_gen (m := 16) (d := 22) hw0 hW0 (by norm_num) (by norm_num)
    (by norm_num) (by unfold B_LO; norm_num) hu_le hw1_step.1 hUu hW1_b (hw1_step.2.trans (by norm_num))
  have hy18 : y ^ 18 ≤ (4 : ℝ) ^ 18 := pow_le_pow_left₀ hy0 hy4 18
  have hom9_tay : (B_LO : ℝ) * |omega9 y - omega9Poly16 y| ≤ 11 := by
    have ht := abs_omega9_sub_omega9Poly16_le y
    have hmul : (B_LO : ℝ) * |omega9 y - omega9Poly16 y| ≤
        (B_LO : ℝ) * ((4 : ℝ) ^ 18 / 13989186547015680000) :=
      mul_le_mul_of_nonneg_left (ht.trans (div_le_div_of_nonneg_right hy18 (by norm_num))) hBLO_pos.le
    rw [hBLO_val] at hmul ⊢; exact hmul.trans (by norm_num)
  have hom11_tay : (B_LO : ℝ) * |omega11 y - omega11Poly16 y| ≤ 4 := by
    have ht := abs_omega11_sub_omega11Poly16_le y
    have hmul : (B_LO : ℝ) * |omega11 y - omega11Poly16 y| ≤
        (B_LO : ℝ) * ((4 : ℝ) ^ 18 / 41967559641047040000) :=
      mul_le_mul_of_nonneg_left (ht.trans (div_le_div_of_nonneg_right hy18 (by norm_num))) hBLO_pos.le
    rw [hBLO_val] at hmul ⊢; exact hmul.trans (by norm_num)
  refine ⟨?_, ?_⟩
  · have hrew : (v0 : ℝ) - (B_LO : ℝ) * omega9 y =
        ((v0 : ℝ) - V0) - (B_LO : ℝ) * (omega9 y - omega9Poly16 y) := by rw [hV0_poly]; ring
    calc |(v0 : ℝ) - (B_LO : ℝ) * omega9 y|
      _ = |((v0 : ℝ) - V0) - (B_LO : ℝ) * (omega9 y - omega9Poly16 y)| := by rw [hrew]
      _ ≤ |(v0 : ℝ) - V0| + (B_LO : ℝ) * |omega9 y - omega9Poly16 y| := by
          refine (abs_sub _ _).trans ?_; rw [abs_mul, abs_of_pos hBLO_pos]
      _ ≤ (1 + (1 + 2 * (16 : Nat)) / 18) + 11 := add_le_add hv0_step.2 hom9_tay
      _ ≤ 20 := by norm_num
  · have hrew : (w0 : ℝ) - (B_LO : ℝ) * omega11 y =
        ((w0 : ℝ) - W0) - (B_LO : ℝ) * (omega11 y - omega11Poly16 y) := by rw [hW0_poly]; ring
    calc |(w0 : ℝ) - (B_LO : ℝ) * omega11 y|
      _ = |((w0 : ℝ) - W0) - (B_LO : ℝ) * (omega11 y - omega11Poly16 y)| := by rw [hrew]
      _ ≤ |(w0 : ℝ) - W0| + (B_LO : ℝ) * |omega11 y - omega11Poly16 y| := by
          refine (abs_sub _ _).trans ?_; rw [abs_mul, abs_of_pos hBLO_pos]
      _ ≤ (1 + (1 + 2 * (16 : Nat)) / 22) + 4 := add_le_add hw0_step.2 hom11_tay
      _ ≤ 45 := by norm_num

/-- **Master Soundness of `evalOm9Om11Nat`**:
For any positive rational radius `r = rNum / rDen` with certified `2^48`-scale floor `rHi` and any
positive grid numerator `1 ≤ t0Num ≤ T_TAIL_MAX_NUM`, if `(evalOm9Om11Nat rNum rDen rHi t0Num).1 = true`,
then the returned pair approximates `(2^31 * omega9(r * t0Num / 1024), 2^31 * omega11(r * t0Num / 1024))`
within `(20, 45)`. -/
theorem evalOm9Om11Nat_sound {rNum rDen rHi t0Num : Nat}
    (hrNum : 1 ≤ rNum) (hrDen : 1 ≤ rDen)
    (hr_lo : rHi * rDen ≤ B_HI * rNum)
    (hr_hi : B_HI * rNum ≤ (rHi + 1) * rDen)
    (ht0_lo : 1 ≤ t0Num) (ht0_hi : t0Num ≤ T_TAIL_MAX_NUM) :
    let res := evalOm9Om11Nat rNum rDen rHi t0Num
    let y : ℝ := ((rNum : ℝ) / (rDen : ℝ)) * ((t0Num : ℝ) / 1024)
    res.1 = true →
    |(res.2.1).toReal - (B_LO : ℝ) * omega9 y| ≤ 20 ∧
    |(res.2.2).toReal - (B_LO : ℝ) * omega11 y| ≤ 45 := by
  dsimp only [evalOm9Om11Nat]
  simp only [nat_mul_def, nat_div_def, nat_add_def]
  let n : Nat := rNum * t0Num
  let dy : Nat := T_GRID * rDen
  have hn_pos : 1 ≤ n := Nat.mul_pos hrNum ht0_lo
  have hdy_pos : 1 ≤ dy := Nat.mul_pos (by unfold T_GRID; norm_num) hrDen
  have hdyR_pos : (0 : ℝ) < (dy : ℝ) := by exact_mod_cast hdy_pos
  have hnR_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hy_eq : ((rNum : ℝ) / (rDen : ℝ)) * ((t0Num : ℝ) / 1024) = (n : ℝ) / (dy : ℝ) := by
    dsimp only [n, dy]; unfold T_GRID; push_cast; ring
  by_cases hge : 4 * dy ≤ n
  · -- Large argument branch: `y ≥ 4`
    have hble : Nat.ble (4 * (T_GRID * rDen)) (rNum * t0Num) = true := Nat.ble_eq.mpr hge
    simp only [hble, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    generalize hsc : evalSinCosNat rHi t0Num = sc
    by_cases hsc_ok : sc.ok = true
    · simp only [hsc_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      intro _
      have hrDenR_pos : (0 : ℝ) < (rDen : ℝ) := by exact_mod_cast hrDen
      have hr_loR : (rHi : ℝ) ≤ (B_HI : ℝ) * ((rNum : ℝ) / (rDen : ℝ)) := by
        rw [mul_div_assoc', le_div_iff₀ hrDenR_pos]; exact_mod_cast hr_lo
      have hr_hiR : (B_HI : ℝ) * ((rNum : ℝ) / (rDen : ℝ)) ≤ (rHi : ℝ) + 1 := by
        rw [mul_div_assoc', div_le_iff₀ hrDenR_pos]; exact_mod_cast hr_hi
      have htrig := evalSinCosNat_sound hr_loR hr_hiR ht0_hi (by rwa [hsc])
      dsimp only at htrig
      rw [hsc] at htrig
      rcases htrig with ⟨_, _, hsin_err, hcos_err⟩
      let y : ℝ := ((rNum : ℝ) / (rDen : ℝ)) * ((t0Num : ℝ) / 1024)
      let sVal : SInt := sSigned (!sc.sinNeg) sc.sinMag
      let cVal : SInt := sSigned (!sc.cosNeg) sc.cosMag
      let sR : ℝ := sVal.toReal
      let cR : ℝ := cVal.toReal
      have hy_ge4 : 4 ≤ y := by
        dsimp only [y]; rw [hy_eq, le_div_iff₀ hdyR_pos]; exact_mod_cast hge
      have hy_pos : 0 < y := by linarith
      have hgeR : 4 * (dy : ℝ) ≤ (n : ℝ) := by exact_mod_cast hge
      let dy2 : Nat := dy * dy
      let dy4 : Nat := dy2 * dy2
      let dy5 : Nat := dy4 * dy
      let n2 : Nat := n * n
      let n4 : Nat := n2 * n2
      let n7 : Nat := n4 * n2 * n
      let n9 : Nat := n7 * n2
      have hn2_pos : 1 ≤ n2 := Nat.mul_pos hn_pos hn_pos
      have hn4_pos : 1 ≤ n4 := Nat.mul_pos hn2_pos hn2_pos
      have hn7_pos : 1 ≤ n7 := Nat.mul_pos (Nat.mul_pos hn4_pos hn2_pos) hn_pos
      have hn9_pos : 1 ≤ n9 := Nat.mul_pos hn7_pos hn2_pos
      -- Bound for omega9:
      let p9Sin : SInt := sAdd (sOfNat (15 * dy2)) (sNeg (sOfNat (6 * n2)))
      let p9Cos : SInt := sAdd (sOfNat (15 * dy2)) (sNeg (sOfNat n2))
      let inner9 : SInt := sAdd (sMul (sMulNat sVal dy) p9Sin) (sNeg (sMul (sMulNat cVal n) p9Cos))
      have htdiv9 := abs_sTdivNat_sub_div_le (sMulNat inner9 (105 * dy4)) hn7_pos
      have hexact9 :
          (sMulNat inner9 (105 * dy4)).toReal / (n7 : ℝ) - (B_LO : ℝ) * omega9 y =
          (105 * (dy : ℝ) ^ 4 *
            ((dy : ℝ) * (15 * (dy : ℝ) ^ 2 - 6 * (n : ℝ) ^ 2) * (sR - (B_LO : ℝ) * Real.sin y) -
             (n : ℝ) * (15 * (dy : ℝ) ^ 2 - (n : ℝ) ^ 2) * (cR - (B_LO : ℝ) * Real.cos y))) /
            ((n : ℝ) ^ 7) := by
        dsimp only [inner9, p9Sin, p9Cos, sR, cR, dy2, dy4, n2, n4, n7]
        rw [omega9_of_ne_zero hy_pos.ne']
        simp only [sMulNat_toReal, sAdd_toReal, sNeg_toReal, sMul_toReal, sOfNat_toReal,
          Nat.cast_mul, Nat.cast_ofNat]
        generalize Real.sin y = sinY
        generalize Real.cos y = cosY
        have hy_nd : y = (n : ℝ) / (dy : ℝ) := hy_eq
        rw [hy_nd]
        field_simp [hnR_pos.ne', hdyR_pos.ne']
        ring
      have hprop9 :
          |(105 * (dy : ℝ) ^ 4 *
            ((dy : ℝ) * (15 * (dy : ℝ) ^ 2 - 6 * (n : ℝ) ^ 2) * (sR - (B_LO : ℝ) * Real.sin y) -
             (n : ℝ) * (15 * (dy : ℝ) ^ 2 - (n : ℝ) ^ 2) * (cR - (B_LO : ℝ) * Real.cos y))) /
            ((n : ℝ) ^ 7)| ≤ 19 := by
        rw [abs_div, abs_of_pos (pow_pos hnR_pos 7), div_le_iff₀ (pow_pos hnR_pos 7)]
        have h6n2 : 0 ≤ 6 * (n : ℝ) ^ 2 - 15 * (dy : ℝ) ^ 2 := by nlinarith only [hgeR, hdyR_pos]
        have hn2_15 : 0 ≤ (n : ℝ) ^ 2 - 15 * (dy : ℝ) ^ 2 := by nlinarith only [hgeR, hdyR_pos]
        have hp9s : |15 * (dy : ℝ) ^ 2 - 6 * (n : ℝ) ^ 2| = 6 * (n : ℝ) ^ 2 - 15 * (dy : ℝ) ^ 2 := by
          rw [abs_of_nonpos (by linarith only [h6n2])]; ring
        have hp9c : |15 * (dy : ℝ) ^ 2 - (n : ℝ) ^ 2| = (n : ℝ) ^ 2 - 15 * (dy : ℝ) ^ 2 := by
          rw [abs_of_nonpos (by linarith only [hn2_15])]; ring
        have h1 :
            |105 * (dy : ℝ) ^ 4 *
              ((dy : ℝ) * (15 * (dy : ℝ) ^ 2 - 6 * (n : ℝ) ^ 2) * (sR - (B_LO : ℝ) * Real.sin y) -
               (n : ℝ) * (15 * (dy : ℝ) ^ 2 - (n : ℝ) ^ 2) * (cR - (B_LO : ℝ) * Real.cos y))| ≤
            525 * (dy : ℝ) ^ 4 *
              ((dy : ℝ) * (6 * (n : ℝ) ^ 2 - 15 * (dy : ℝ) ^ 2) +
               (n : ℝ) * ((n : ℝ) ^ 2 - 15 * (dy : ℝ) ^ 2)) := by
          rw [abs_mul, abs_of_pos (by positivity : 0 < 105 * (dy : ℝ) ^ 4)]
          have hinner :
              |(dy : ℝ) * (15 * (dy : ℝ) ^ 2 - 6 * (n : ℝ) ^ 2) * (sR - (B_LO : ℝ) * Real.sin y) -
               (n : ℝ) * (15 * (dy : ℝ) ^ 2 - (n : ℝ) ^ 2) * (cR - (B_LO : ℝ) * Real.cos y)| ≤
              (dy : ℝ) * (6 * (n : ℝ) ^ 2 - 15 * (dy : ℝ) ^ 2) * 5 +
              (n : ℝ) * ((n : ℝ) ^ 2 - 15 * (dy : ℝ) ^ 2) * 5 := by
            refine (abs_sub _ _).trans (add_le_add ?_ ?_)
            · rw [abs_mul, abs_mul, abs_of_pos hdyR_pos, hp9s]
              exact mul_le_mul_of_nonneg_left hsin_err (mul_nonneg hdyR_pos.le h6n2)
            · rw [abs_mul, abs_mul, abs_of_pos hnR_pos, hp9c]
              exact mul_le_mul_of_nonneg_left hcos_err (mul_nonneg hnR_pos.le hn2_15)
          calc 105 * (dy : ℝ) ^ 4 * _
            _ ≤ 105 * (dy : ℝ) ^ 4 *
                  ((dy : ℝ) * (6 * (n : ℝ) ^ 2 - 15 * (dy : ℝ) ^ 2) * 5 +
                   (n : ℝ) * ((n : ℝ) ^ 2 - 15 * (dy : ℝ) ^ 2) * 5) :=
                mul_le_mul_of_nonneg_left hinner (by positivity)
            _ = _ := by ring
        have h2 :
            525 * (dy : ℝ) ^ 4 *
              ((dy : ℝ) * (6 * (n : ℝ) ^ 2 - 15 * (dy : ℝ) ^ 2) +
               (n : ℝ) * ((n : ℝ) ^ 2 - 15 * (dy : ℝ) ^ 2)) ≤
            19 * (n : ℝ) ^ 7 := by
          let k : ℝ := (n : ℝ) - 4 * (dy : ℝ)
          have hk : 0 ≤ k := by dsimp [k]; linarith
          have hn_k : (n : ℝ) = 4 * (dy : ℝ) + k := by dsimp [k]; ring
          have hdiff_nn :
              0 ≤ 19 * (4 * (dy : ℝ) + k) ^ 7 -
                525 * (dy : ℝ) ^ 4 *
                  ((dy : ℝ) * (6 * (4 * (dy : ℝ) + k) ^ 2 - 15 * (dy : ℝ) ^ 2) +
                   (4 * (dy : ℝ) + k) * ((4 * (dy : ℝ) + k) ^ 2 - 15 * (dy : ℝ) ^ 2)) := by
            have hid :
                19 * (4 * (dy : ℝ) + k) ^ 7 -
                  525 * (dy : ℝ) ^ 4 *
                    ((dy : ℝ) * (6 * (4 * (dy : ℝ) + k) ^ 2 - 15 * (dy : ℝ) ^ 2) +
                     (4 * (dy : ℝ) + k) * ((4 * (dy : ℝ) + k) ^ 2 - 15 * (dy : ℝ) ^ 2)) =
                266671 * (dy : ℝ) ^ 7 + 502243 * (dy : ℝ) ^ 6 * k +
                399126 * (dy : ℝ) ^ 5 * k ^ 2 + 169715 * (dy : ℝ) ^ 4 * k ^ 3 +
                42560 * (dy : ℝ) ^ 3 * k ^ 4 + 6384 * (dy : ℝ) ^ 2 * k ^ 5 +
                532 * (dy : ℝ) * k ^ 6 + 19 * k ^ 7 := by ring
            rw [hid]; positivity
          rw [hn_k]; linarith only [hdiff_nn]
        exact h1.trans h2
      -- Bound for omega11:
      let p11Sin : SInt := sAdd (sOfNat (105 * dy4 + n4)) (sNeg (sOfNat (45 * (n2 * dy2))))
      let p11Cos : SInt := sAdd (sOfNat (105 * dy2)) (sNeg (sOfNat (10 * n2)))
      let inner11 : SInt := sAdd (sMul sVal p11Sin) (sNeg (sMul (sMulNat cVal (n * dy)) p11Cos))
      have htdiv11 := abs_sTdivNat_sub_div_le (sMulNat inner11 (945 * dy5)) hn9_pos
      have hexact11 :
          (sMulNat inner11 (945 * dy5)).toReal / (n9 : ℝ) - (B_LO : ℝ) * omega11 y =
          (945 * (dy : ℝ) ^ 5 *
            ((105 * (dy : ℝ) ^ 4 + (n : ℝ) ^ 4 - 45 * (n : ℝ) ^ 2 * (dy : ℝ) ^ 2) *
              (sR - (B_LO : ℝ) * Real.sin y) -
             (n : ℝ) * (dy : ℝ) * (105 * (dy : ℝ) ^ 2 - 10 * (n : ℝ) ^ 2) *
              (cR - (B_LO : ℝ) * Real.cos y))) / ((n : ℝ) ^ 9) := by
        dsimp only [inner11, p11Sin, p11Cos, sR, cR, dy2, dy4, dy5, n2, n4, n7, n9]
        rw [omega11_of_ne_zero hy_pos.ne']
        simp only [sMulNat_toReal, sAdd_toReal, sNeg_toReal, sMul_toReal, sOfNat_toReal,
          Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
        generalize Real.sin y = sinY
        generalize Real.cos y = cosY
        have hy_nd : y = (n : ℝ) / (dy : ℝ) := hy_eq
        rw [hy_nd]
        field_simp [hnR_pos.ne', hdyR_pos.ne']
        ring
      have hprop11 :
          |(945 * (dy : ℝ) ^ 5 *
            ((105 * (dy : ℝ) ^ 4 + (n : ℝ) ^ 4 - 45 * (n : ℝ) ^ 2 * (dy : ℝ) ^ 2) *
              (sR - (B_LO : ℝ) * Real.sin y) -
             (n : ℝ) * (dy : ℝ) * (105 * (dy : ℝ) ^ 2 - 10 * (n : ℝ) ^ 2) *
              (cR - (B_LO : ℝ) * Real.cos y))) / ((n : ℝ) ^ 9)| ≤ 39 := by
        rw [abs_div, abs_of_pos (pow_pos hnR_pos 9), div_le_iff₀ (pow_pos hnR_pos 9)]
        have hp11s :
            |105 * (dy : ℝ) ^ 4 + (n : ℝ) ^ 4 - 45 * (n : ℝ) ^ 2 * (dy : ℝ) ^ 2| ≤
              105 * (dy : ℝ) ^ 4 + 45 * (n : ℝ) ^ 2 * (dy : ℝ) ^ 2 + (n : ℝ) ^ 4 := by
          rw [abs_le]
          have ha : 0 ≤ 105 * (dy : ℝ) ^ 4 + (n : ℝ) ^ 4 := by positivity
          have hb : 0 ≤ 45 * (n : ℝ) ^ 2 * (dy : ℝ) ^ 2 := by positivity
          constructor <;> linarith
        have h10n2 : 0 ≤ 10 * (n : ℝ) ^ 2 - 105 * (dy : ℝ) ^ 2 := by nlinarith only [hgeR, hdyR_pos]
        have hp11c :
            |105 * (dy : ℝ) ^ 2 - 10 * (n : ℝ) ^ 2| = 10 * (n : ℝ) ^ 2 - 105 * (dy : ℝ) ^ 2 := by
          rw [abs_of_nonpos (by linarith only [h10n2])]; ring
        have h1 :
            |945 * (dy : ℝ) ^ 5 *
              ((105 * (dy : ℝ) ^ 4 + (n : ℝ) ^ 4 - 45 * (n : ℝ) ^ 2 * (dy : ℝ) ^ 2) *
                (sR - (B_LO : ℝ) * Real.sin y) -
               (n : ℝ) * (dy : ℝ) * (105 * (dy : ℝ) ^ 2 - 10 * (n : ℝ) ^ 2) *
                (cR - (B_LO : ℝ) * Real.cos y))| ≤
            4725 * (dy : ℝ) ^ 5 *
              ((105 * (dy : ℝ) ^ 4 + 45 * (n : ℝ) ^ 2 * (dy : ℝ) ^ 2 + (n : ℝ) ^ 4) +
               (n : ℝ) * (dy : ℝ) * (10 * (n : ℝ) ^ 2 - 105 * (dy : ℝ) ^ 2)) := by
          rw [abs_mul, abs_of_pos (by positivity : 0 < 945 * (dy : ℝ) ^ 5)]
          have hinner :
              |(105 * (dy : ℝ) ^ 4 + (n : ℝ) ^ 4 - 45 * (n : ℝ) ^ 2 * (dy : ℝ) ^ 2) *
                (sR - (B_LO : ℝ) * Real.sin y) -
               (n : ℝ) * (dy : ℝ) * (105 * (dy : ℝ) ^ 2 - 10 * (n : ℝ) ^ 2) *
                (cR - (B_LO : ℝ) * Real.cos y)| ≤
              (105 * (dy : ℝ) ^ 4 + 45 * (n : ℝ) ^ 2 * (dy : ℝ) ^ 2 + (n : ℝ) ^ 4) * 5 +
              (n : ℝ) * (dy : ℝ) * (10 * (n : ℝ) ^ 2 - 105 * (dy : ℝ) ^ 2) * 5 := by
            refine (abs_sub _ _).trans (add_le_add ?_ ?_)
            · rw [abs_mul]
              exact mul_le_mul hp11s hsin_err (abs_nonneg _) (by positivity)
            · rw [abs_mul, abs_mul, abs_mul, abs_of_pos hnR_pos, abs_of_pos hdyR_pos, hp11c]
              exact mul_le_mul_of_nonneg_left hcos_err
                (mul_nonneg (mul_nonneg hnR_pos.le hdyR_pos.le) h10n2)
          calc 945 * (dy : ℝ) ^ 5 * _
            _ ≤ 945 * (dy : ℝ) ^ 5 *
                  ((105 * (dy : ℝ) ^ 4 + 45 * (n : ℝ) ^ 2 * (dy : ℝ) ^ 2 + (n : ℝ) ^ 4) * 5 +
                   (n : ℝ) * (dy : ℝ) * (10 * (n : ℝ) ^ 2 - 105 * (dy : ℝ) ^ 2) * 5) :=
                mul_le_mul_of_nonneg_left hinner (by positivity)
            _ = _ := by ring
        have h2 :
            4725 * (dy : ℝ) ^ 5 *
              ((105 * (dy : ℝ) ^ 4 + 45 * (n : ℝ) ^ 2 * (dy : ℝ) ^ 2 + (n : ℝ) ^ 4) +
               (n : ℝ) * (dy : ℝ) * (10 * (n : ℝ) ^ 2 - 105 * (dy : ℝ) ^ 2)) ≤
            39 * (n : ℝ) ^ 9 := by
          let k : ℝ := (n : ℝ) - 4 * (dy : ℝ)
          have hk : 0 ≤ k := by dsimp [k]; linarith
          have hn_k : (n : ℝ) = 4 * (dy : ℝ) + k := by dsimp [k]; ring
          have hdiff_nn :
              0 ≤ 39 * (4 * (dy : ℝ) + k) ^ 9 -
                4725 * (dy : ℝ) ^ 5 *
                  ((105 * (dy : ℝ) ^ 4 + 45 * (4 * (dy : ℝ) + k) ^ 2 * (dy : ℝ) ^ 2 +
                    (4 * (dy : ℝ) + k) ^ 4) +
                   (4 * (dy : ℝ) + k) * (dy : ℝ) *
                    (10 * (4 * (dy : ℝ) + k) ^ 2 - 105 * (dy : ℝ) ^ 2)) := by
            have hid :
                39 * (4 * (dy : ℝ) + k) ^ 9 -
                  4725 * (dy : ℝ) ^ 5 *
                    ((105 * (dy : ℝ) ^ 4 + 45 * (4 * (dy : ℝ) + k) ^ 2 * (dy : ℝ) ^ 2 +
                      (4 * (dy : ℝ) + k) ^ 4) +
                     (4 * (dy : ℝ) + k) * (dy : ℝ) *
                      (10 * (4 * (dy : ℝ) + k) ^ 2 - 105 * (dy : ℝ) ^ 2)) =
                4076391 * (dy : ℝ) ^ 9 + 18320661 * (dy : ℝ) ^ 8 * k +
                21769911 * (dy : ℝ) ^ 7 * k ^ 2 + 13295646 * (dy : ℝ) ^ 6 * k ^ 3 +
                5027211 * (dy : ℝ) ^ 5 * k ^ 4 + 1257984 * (dy : ℝ) ^ 4 * k ^ 5 +
                209664 * (dy : ℝ) ^ 3 * k ^ 6 + 22464 * (dy : ℝ) ^ 2 * k ^ 7 +
                1404 * (dy : ℝ) * k ^ 8 + 39 * k ^ 9 := by ring
            rw [hid]; positivity
          rw [hn_k]; linarith only [hdiff_nn]
        exact h1.trans h2
      refine ⟨?_, ?_⟩
      · calc |(sTdivNat (sMulNat inner9 (105 * dy4)) n7).toReal - (B_LO : ℝ) * omega9 y|
          _ ≤ |(sTdivNat (sMulNat inner9 (105 * dy4)) n7).toReal -
                (sMulNat inner9 (105 * dy4)).toReal / (n7 : ℝ)| +
              |(sMulNat inner9 (105 * dy4)).toReal / (n7 : ℝ) - (B_LO : ℝ) * omega9 y| := by
              simpa using abs_add_le
                ((sTdivNat (sMulNat inner9 (105 * dy4)) n7).toReal -
                  (sMulNat inner9 (105 * dy4)).toReal / (n7 : ℝ))
                ((sMulNat inner9 (105 * dy4)).toReal / (n7 : ℝ) - (B_LO : ℝ) * omega9 y)
          _ ≤ 1 + 19 := by rw [hexact9]; exact add_le_add htdiv9 hprop9
          _ = 20 := by norm_num
      · calc |(sTdivNat (sMulNat inner11 (945 * dy5)) n9).toReal - (B_LO : ℝ) * omega11 y|
          _ ≤ |(sTdivNat (sMulNat inner11 (945 * dy5)) n9).toReal -
                (sMulNat inner11 (945 * dy5)).toReal / (n9 : ℝ)| +
              |(sMulNat inner11 (945 * dy5)).toReal / (n9 : ℝ) - (B_LO : ℝ) * omega11 y| := by
              simpa using abs_add_le
                ((sTdivNat (sMulNat inner11 (945 * dy5)) n9).toReal -
                  (sMulNat inner11 (945 * dy5)).toReal / (n9 : ℝ))
                ((sMulNat inner11 (945 * dy5)).toReal / (n9 : ℝ) - (B_LO : ℝ) * omega11 y)
          _ ≤ 1 + 39 := by rw [hexact11]; exact add_le_add htdiv11 hprop11
          _ ≤ 45 := by norm_num
    · have hsc_f : sc.ok = false := Bool.eq_false_iff.mpr hsc_ok
      simp [hsc_f]
  · -- Small argument branch: `0 < y < 4`
    have hble : Nat.ble (4 * (T_GRID * rDen)) (rNum * t0Num) = false :=
      Bool.eq_false_iff.mpr (fun h => hge (Nat.ble_eq.mp h))
    have hlt : n < 4 * dy := Nat.lt_of_not_le hge
    simp only [hble, Bool.not_false, ↓reduceIte]
    intro _
    let y : ℝ := ((rNum : ℝ) / (rDen : ℝ)) * ((t0Num : ℝ) / 1024)
    have hy0 : 0 ≤ y := by dsimp [y]; positivity
    have hy4 : y ≤ 4 := by
      dsimp [y]; rw [hy_eq, div_le_iff₀ hdyR_pos]
      have : (n : ℝ) ≤ 4 * (dy : ℝ) := by exact_mod_cast hlt.le
      linarith
    let u : Nat := (B_LO * (n * n)) / (dy * dy)
    have hu_le : u ≤ 16 * B_LO := by
      dsimp only [u]
      have hsq : n * n ≤ 16 * (dy * dy) := by
        calc n * n ≤ (4 * dy) * (4 * dy) := Nat.mul_le_mul hlt.le hlt.le
          _ = 16 * (dy * dy) := by ring
      have hmul : B_LO * (n * n) ≤ (16 * B_LO) * (dy * dy) := by
        calc B_LO * (n * n) ≤ B_LO * (16 * (dy * dy)) := Nat.mul_le_mul_left B_LO hsq
          _ = (16 * B_LO) * (dy * dy) := by ring
      have hdy2_pos : 0 < dy * dy := Nat.mul_pos hdy_pos hdy_pos
      have hdiv := Nat.div_le_div_right hmul (c := dy * dy)
      rwa [Nat.mul_div_cancel (16 * B_LO) hdy2_pos] at hdiv
    have hUu : |(B_LO : ℝ) * y ^ 2 - (u : ℝ)| ≤ 1 := by
      have hdy2_pos : 1 ≤ dy * dy := Nat.mul_pos hdy_pos hdy_pos
      have ⟨hd0, hd1⟩ := nat_div_sub_le_one (B_LO * (n * n)) (dy * dy) hdy2_pos
      have heq_U : (B_LO : ℝ) * y ^ 2 = ((B_LO * (n * n) : Nat) : ℝ) / ((dy * dy : Nat) : ℝ) := by
        dsimp [y]; rw [hy_eq]; push_cast; ring
      rw [heq_U]; dsimp only [u]
      rw [abs_le]; constructor <;> linarith only [hd0, hd1]
    exact evalOm9Om11SmallFromU_sound hy0 hy4 hu_le hUu

end

end TruthMines.UnitDistanceDensity11D
