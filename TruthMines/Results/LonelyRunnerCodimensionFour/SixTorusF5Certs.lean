module

public import TruthMines.Results.LonelyRunnerCodimensionFour.CodimensionFourCollapse

set_option autoImplicit false

/-!
# Finite `ZMod 5` Shift-Scale Certificates for `2`-Subtori of `𝕋^6` Below `1 / 5`

Proves the `𝔽_5`-projective torsion structure theorem (`six_torus_below_fifth_generator_structure`)
for any proper no-free-coordinate `2`-dimensional subtorus `U ⊆ (ℝ/ℤ)^6` satisfying
`subtorusMaxLoneliness U < 1 / 5`:

1. `U` admits a saturated `2 × 6` integer generator matrix `u : Fin 2 → Fin 6 → ℤ` with an integer
   right inverse `R_u : Fin 6 → Fin 2 → ℤ` (`u · R_u = I_2`) such that
   `U = subtorusFromGenerators u`.
2. Every column of `u mod 5` is nonzero (ruling out `5`-divisible columns via the `5`-column
   `𝔽_5`-coloop codimension-`3` reduction, `lonely_runner_three_nat`, `lonely_runner_two_nat`,
   `exists_mod5_shift_scale_three_reals`, and the `b60` shift-scale pattern solver over `ZMod 5`).
3. Every pair of distinct columns `j₁ ≠ j₂` of `u mod 5` has nonzero `2 × 2` determinant in
   `ZMod 5`, so the `6` columns of `u mod 5` biject onto the `6` lines of `ℙ^1(𝔽_5)`.
-/

@[expose] public section

namespace TruthMines.LonelyRunnerCodimensionFour

open scoped BigOperators
open TruthMines.LonelyRunnerSpectralGap
open TruthMines.LonelyRunnerCodimensionThree
open Module

/-! ### Section 1: Elementary `ZMod 5` Good-Coset and `b60` Shift-Scale Helpers -/

private def isGoodNat6 (x : ℕ) : Bool :=
  Nat.ble 1 x && Nat.ble x 3

def isGoodZ5 (z : ZMod 5) : Bool :=
  decide (z = 1 ∨ z = 2 ∨ z = 3)

noncomputable def qMod5_6 (α : ℝ) : ZMod 5 :=
  (⌊5 * Int.fract α⌋ : ZMod 5)

lemma fifth_le_distInt_of_isGoodZ5 (α : ℝ) (z : ZMod 5)
    (hg : isGoodZ5 (z + qMod5_6 α) = true) :
    (1 : ℝ) / 5 ≤ distInt (α + (z.val : ℝ) / 5) := by
  let y : ℝ := Int.fract α
  have hy0 : 0 ≤ y := Int.fract_nonneg α
  have hy1 : y < 1 := Int.fract_lt_one α
  let qZ : ℤ := ⌊5 * y⌋
  let θ : ℝ := Int.fract (5 * y)
  have hθ0 : 0 ≤ θ := Int.fract_nonneg (5 * y)
  have hθ1 : θ < 1 := Int.fract_lt_one (5 * y)
  have h5y : (qZ : ℝ) + θ = 5 * y := Int.floor_add_fract (5 * y)
  have hα : (⌊α⌋ : ℝ) + y = α := Int.floor_add_fract α
  let M : ZMod 5 := z + qMod5_6 α
  have hM_eq : (((z.val : ℤ) + qZ : ℤ) : ZMod 5) = M := by
    dsimp [M, qMod5_6, qZ, y]; push_cast; rw [ZMod.natCast_zmod_val]
  have hdvd : (5 : ℤ) ∣ ((z.val : ℤ) + qZ - (M.val : ℤ)) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp
    have hcast : (((z.val : ℤ) + qZ - (M.val : ℤ) : ℤ) : ZMod 5) =
        (((z.val : ℤ) + qZ : ℤ) : ZMod 5) - (M.val : ZMod 5) := by push_cast; ring
    rw [hcast, hM_eq, ZMod.natCast_zmod_val, sub_self]
  rcases hdvd with ⟨c, hc⟩
  have hsum_int : (z.val : ℝ) + (qZ : ℝ) = 5 * (c : ℝ) + (M.val : ℝ) := by
    have hZ : (z.val : ℤ) + qZ = 5 * c + (M.val : ℤ) := by linarith
    exact_mod_cast hZ
  have hdecomp : α + (z.val : ℝ) / 5 =
      ((M.val : ℝ) + θ) / 5 + (((⌊α⌋ + c : ℤ)) : ℝ) := by
    push_cast
    have hy_div : y = ((qZ : ℝ) + θ) / 5 := by linarith
    calc
      α + (z.val : ℝ) / 5 = (⌊α⌋ : ℝ) + ((qZ : ℝ) + θ) / 5 + (z.val : ℝ) / 5 := by
        linarith [hα, hy_div]
      _ = (⌊α⌋ : ℝ) + (((z.val : ℝ) + (qZ : ℝ)) + θ) / 5 := by ring
      _ = ((M.val : ℝ) + θ) / 5 + ((⌊α⌋ : ℝ) + (c : ℝ)) := by rw [hsum_int]; ring
  rw [hdecomp, distInt_add_int]
  have hM123 : M = 1 ∨ M = 2 ∨ M = 3 := of_decide_eq_true hg
  have h1 : (1 : ZMod 5).val = 1 := rfl
  have h2 : (2 : ZMod 5).val = 2 := rfl
  have h3 : (3 : ZMod 5).val = 3 := rfl
  have hval_bounds : (1 : ℝ) ≤ (M.val : ℝ) ∧ (M.val : ℝ) ≤ 3 := by
    rcases hM123 with hM | hM | hM
    · rw [hM, h1]; norm_num
    · rw [hM, h2]; norm_num
    · rw [hM, h3]; norm_num
  set w : ℝ := ((M.val : ℝ) + θ) / 5
  have hw0 : 0 ≤ w := by dsimp [w]; linarith
  have hw1 : w < 1 := by dsimp [w]; linarith
  have hfl : ⌊w⌋ = 0 := Int.floor_eq_iff.mpr ⟨by simpa using hw0, by simpa using hw1⟩
  unfold distInt; rw [Int.fract, hfl]
  simp only [Int.cast_zero, sub_zero, le_min_iff]
  dsimp [w]; constructor <;> linarith

lemma fifth_le_distInt_zmod5_div5_6 {z : ZMod 5} (hz : z ≠ 0) :
    (1 : ℝ) / 5 ≤ distInt ((z.val : ℝ) / 5) := by
  have h01 : ∀ {x : ℝ}, 0 ≤ x → x < 1 → distInt x = min x (1 - x) := by
    intro x h0 h1
    have hfl : ⌊x⌋ = 0 := Int.floor_eq_iff.mpr ⟨by simpa using h0, by simpa using h1⟩
    unfold distInt; rw [Int.fract, hfl]; simp
  fin_cases z
  · exact False.elim (hz rfl)
  all_goals
    dsimp [ZMod.val]
    rw [h01 (by norm_num) (by norm_num)]
    norm_num

private lemma distInt_neg_shift_zmod5 (α : ℝ) (z : ZMod 5) :
    distInt ((-α) + (((-z).val : ℕ) : ℝ) / 5) = distInt (α + ((z.val : ℕ) : ℝ) / 5) := by
  let kZ : ℤ := ((z.val : ℤ) + ((-z).val : ℤ))
  have hdvd : (5 : ℤ) ∣ kZ := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd kZ 5).mp
    dsimp [kZ]; push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, add_neg_cancel]
  rcases hdvd with ⟨c, hc⟩
  have hsum : (z.val : ℝ) + ((-z).val : ℝ) = 5 * (c : ℝ) := by
    have hZ : (z.val : ℤ) + ((-z).val : ℤ) = 5 * c := hc
    exact_mod_cast hZ
  have hneg : (-α) + (((-z).val : ℕ) : ℝ) / 5 =
      -(α + ((z.val : ℕ) : ℝ) / 5) + (c : ℝ) := by
    linarith
  rw [hneg, distInt_add_int, distInt_neg]

private lemma distInt_mod5_nat_eq_zmod5_6 (x : ℝ) (m ℓ : ℕ) (r : ZMod 5) :
    distInt ((m : ℝ) * x + ((ℓ * r.val : ℕ) : ℝ) / 5) =
      distInt ((m : ℝ) * x + ((((ℓ : ZMod 5) * r).val : ℕ) : ℝ) / 5) := by
  let v1 : ℤ := ((ℓ * r.val : ℕ) : ℤ)
  let v2 : ℤ := ((((ℓ : ZMod 5) * r).val : ℕ) : ℤ)
  have hdvd : (5 : ℤ) ∣ (v1 - v2) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd (v1 - v2) 5).mp
    dsimp [v1, v2]; push_cast; simp
  rcases hdvd with ⟨c, hc⟩
  have hdiff : (m : ℝ) * x + ((ℓ * r.val : ℕ) : ℝ) / 5 =
      ((m : ℝ) * x + ((((ℓ : ZMod 5) * r).val : ℕ) : ℝ) / 5) + (c : ℝ) := by
    have hR : (v1 : ℝ) - (v2 : ℝ) = 5 * (c : ℝ) := by exact_mod_cast hc
    have hv1 : (v1 : ℝ) = ((ℓ * r.val : ℕ) : ℝ) := by dsimp [v1]; norm_cast
    have hv2 : (v2 : ℝ) = ((((ℓ : ZMod 5) * r).val : ℕ) : ℝ) := by dsimp [v2]; norm_cast
    rw [hv1, hv2] at hR; linarith
  rw [hdiff, distInt_add_int]

private noncomputable def b60 (α : ℝ) : ℕ :=
  (⌊60 * Int.fract α⌋).toNat

private lemma b60_lt_60 (α : ℝ) : b60 α < 60 := by
  have h0 : (0 : ℤ) ≤ ⌊60 * Int.fract α⌋ :=
    Int.floor_nonneg.mpr (by linarith [Int.fract_nonneg α])
  have h60 : ⌊60 * Int.fract α⌋ < 60 :=
    Int.floor_lt.mpr (by push_cast; linarith [Int.fract_lt_one α])
  dsimp [b60]; omega

private lemma qMod5_mul_eq_b60 (α : ℝ) {m : ℕ} (hm1 : 1 ≤ m) (hm4 : m ≤ 4) :
    qMod5_6 ((m : ℝ) * α) = ((((m * b60 α) / 12) % 5 : ℕ) : ZMod 5) := by
  let y : ℝ := Int.fract α
  have hα : (⌊α⌋ : ℝ) + y = α := Int.floor_add_fract α
  have hy_eq : (m : ℝ) * α = (m : ℝ) * y + (((m : ℤ) * ⌊α⌋ : ℤ) : ℝ) := by
    push_cast
    calc
      (m : ℝ) * α = (m : ℝ) * ((⌊α⌋ : ℝ) + y) := by rw [hα]
      _ = (m : ℝ) * y + (m : ℝ) * (⌊α⌋ : ℝ) := by ring
  have hfr_eq : Int.fract ((m : ℝ) * α) = Int.fract ((m : ℝ) * y) := by
    rw [hy_eq]; exact Int.fract_add_intCast ((m : ℝ) * y) ((m : ℤ) * ⌊α⌋)
  have hfl_split : ⌊5 * (m : ℝ) * y⌋ =
      5 * ⌊(m : ℝ) * y⌋ + ⌊5 * Int.fract ((m : ℝ) * y)⌋ := by
    have h1 : 5 * (m : ℝ) * y =
        (((5 * ⌊(m : ℝ) * y⌋ : ℤ)) : ℝ) + 5 * Int.fract ((m : ℝ) * y) := by
      push_cast; linarith [Int.floor_add_fract ((m : ℝ) * y)]
    rw [h1, Int.floor_intCast_add]
  have hq_cast : qMod5_6 ((m : ℝ) * α) = (⌊5 * (m : ℝ) * y⌋ : ZMod 5) := by
    dsimp [qMod5_6]; rw [hfr_eq, hfl_split]; push_cast
    have h50 : (5 : ZMod 5) = 0 := rfl
    rw [h50, zero_mul, zero_add]
  rw [hq_cast]
  have hb_nonneg : (0 : ℤ) ≤ ⌊60 * y⌋ :=
    Int.floor_nonneg.mpr (by linarith [Int.fract_nonneg α])
  have hb_cast : ((b60 α : ℕ) : ℤ) = ⌊60 * y⌋ := Int.toNat_of_nonneg hb_nonneg
  have hb_lo : ((b60 α : ℕ) : ℝ) ≤ 60 * y := by
    have := Int.floor_le (60 * y); rwa [← hb_cast] at this
  have hb_hi : 60 * y < ((b60 α : ℕ) : ℝ) + 1 := by
    have := Int.lt_floor_add_one (60 * y); rwa [← hb_cast] at this
  let dm : ℕ := 12 / m
  have hdm_mul : m * dm = 12 ∧ 0 < dm := by
    dsimp [dm]; interval_cases m <;> omega
  have hdiv_eq : (b60 α) / dm = (m * b60 α) / 12 := by
    have hlt := b60_lt_60 α
    dsimp [dm]
    interval_cases m <;> omega
  have hfl_dm : ⌊5 * (m : ℝ) * y⌋ = (((b60 α) / dm : ℕ) : ℤ) := by
    apply Int.floor_eq_iff.mpr
    have hdm_pos : (0 : ℝ) < (dm : ℝ) := Nat.cast_pos.mpr hdm_mul.2
    have h5my : 5 * (m : ℝ) * y = (60 * y) / (dm : ℝ) := by
      have hm_dm : (m : ℝ) * (dm : ℝ) = 12 := by exact_mod_cast hdm_mul.1
      rw [eq_div_iff (ne_of_gt hdm_pos)]
      calc
        5 * (m : ℝ) * y * (dm : ℝ) = 5 * ((m : ℝ) * (dm : ℝ)) * y := by ring
        _ = 60 * y := by rw [hm_dm]; ring
    rw [h5my]
    have hq_rem : b60 α = dm * (b60 α / dm) + b60 α % dm := (Nat.div_add_mod _ _).symm
    have hrem_lt : b60 α % dm + 1 ≤ dm := Nat.mod_lt _ hdm_mul.2
    have hqR : ((b60 α : ℕ) : ℝ) =
        (dm : ℝ) * (((b60 α / dm : ℕ)) : ℝ) + (((b60 α % dm : ℕ)) : ℝ) := by
      exact_mod_cast hq_rem
    have hremR : (((b60 α % dm : ℕ)) : ℝ) + 1 ≤ (dm : ℝ) := by exact_mod_cast hrem_lt
    have hrem0 : (0 : ℝ) ≤ (((b60 α % dm : ℕ)) : ℝ) := Nat.cast_nonneg _
    rw [Int.cast_natCast]
    constructor
    · rw [le_div_iff₀ hdm_pos]; linarith
    · rw [div_lt_iff₀ hdm_pos]; linarith
  rw [hfl_dm, hdiv_eq, Int.cast_natCast, ZMod.natCast_mod]

/-! ### Section 2: Finite `ZMod 5` Certificates and Real Solvers for `s_cnt ∈ {1, 2, 3}` -/


lemma zmod5_eq_zero_of_val {z : ZMod 5} (h : z.val = 0) : z = 0 := by
  fin_cases z
  · rfl
  all_goals dsimp [ZMod.val] at h; omega

private lemma mem_list5_val_6 (z : ZMod 5) : z.val ∈ ([0, 1, 2, 3, 4] : List ℕ) := by
  have hlt : z.val < 5 := ZMod.val_lt z
  interval_cases z.val <;> simp

lemma fin2_eq_6 (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

lemma fin3_eq_6 (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  fin_cases x <;> simp

private lemma neg_one_ne_one_z5 : (-1 : ZMod 5) ≠ 1 := by decide

private lemma isGoodZ5_iff_nat (z : ZMod 5) :
    isGoodZ5 z = isGoodNat6 z.val := by
  fin_cases z <;> decide

/-- **`s_cnt = 3` (`1 × 2`) Certificate**: `3 + 3 > 5` pigeonhole in `ZMod 5`. -/
private lemma zmod5_s3_1x2_bool :
    ([0, 1, 2, 3, 4].all fun r0 ↦ [0, 1, 2, 3, 4].all fun r1 ↦
      if r0 == 0 || r1 == 0 then true
      else [0, 1, 2, 3, 4].all fun q0 ↦ [0, 1, 2, 3, 4].all fun q1 ↦
        [0, 1, 2, 3, 4].all fun qr ↦
          [0, 1, 2, 3, 4].any fun y0 ↦ [0, 1, 2, 3, 4].any fun y1 ↦
            isGoodNat6 ((y0 + q0) % 5) && isGoodNat6 ((y1 + q1) % 5) &&
              isGoodNat6 ((r0 * y0 + r1 * y1 + qr) % 5)) = true := by
  decide

lemma exists_f5_shift_s3_2d (ψ : Fin 2 → ℝ) (β₀ : ℝ)
    (r : Fin 2 → ZMod 5) (hr : ∀ a : Fin 2, r a ≠ 0) :
    ∃ y : Fin 2 → ZMod 5,
      (∀ a : Fin 2, (1 : ℝ) / 5 ≤ distInt (ψ a + ((y a).val : ℝ) / 5)) ∧
      (1 : ℝ) / 5 ≤ distInt (β₀ + ((∑ a : Fin 2, r a * y a).val : ℝ) / 5) := by
  have h := zmod5_s3_1x2_bool
  rw [List.all_eq_true] at h; have h1 := h (r 0).val (mem_list5_val_6 _)
  rw [List.all_eq_true] at h1; have h2 := h1 (r 1).val (mem_list5_val_6 _)
  have hnz0 : ((r 0).val == 0) = false :=
    beq_false_of_ne fun h0 ↦ hr 0 (zmod5_eq_zero_of_val h0)
  have hnz1 : ((r 1).val == 0) = false :=
    beq_false_of_ne fun h0 ↦ hr 1 (zmod5_eq_zero_of_val h0)
  simp only [hnz0, hnz1, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at h2
  rw [List.all_eq_true] at h2; have h3 := h2 (qMod5_6 (ψ 0)).val (mem_list5_val_6 _)
  rw [List.all_eq_true] at h3; have h4 := h3 (qMod5_6 (ψ 1)).val (mem_list5_val_6 _)
  rw [List.all_eq_true] at h4; have h5 := h4 (qMod5_6 β₀).val (mem_list5_val_6 _)
  rw [List.any_eq_true] at h5
  rcases h5 with ⟨y0n, hy0_mem, hy0⟩
  rw [List.any_eq_true] at hy0
  rcases hy0 with ⟨y1n, hy1_mem, hy1⟩
  simp only [Bool.and_eq_true] at hy1
  let y0 : ZMod 5 := (y0n : ZMod 5)
  let y1 : ZMod 5 := (y1n : ZMod 5)
  have hconv1 : ∀ (yn : ℕ) (α : ℝ),
      isGoodNat6 ((yn + (qMod5_6 α).val) % 5) = true →
      isGoodZ5 ((yn : ZMod 5) + qMod5_6 α) = true := by
    intro yn α hg
    rw [isGoodZ5_iff_nat]
    have hc : (((yn + (qMod5_6 α).val : ℕ)) : ZMod 5) = (yn : ZMod 5) + qMod5_6 α := by
      push_cast; rw [ZMod.natCast_zmod_val]
    rwa [← hc, ZMod.val_natCast]
  have hconv2 :
      isGoodNat6 (((r 0).val * y0n + (r 1).val * y1n + (qMod5_6 β₀).val) % 5) = true →
      isGoodZ5 (r 0 * y0 + r 1 * y1 + qMod5_6 β₀) = true := by
    intro hg
    rw [isGoodZ5_iff_nat]
    have hc : ((((r 0).val * y0n + (r 1).val * y1n + (qMod5_6 β₀).val : ℕ)) : ZMod 5) =
        r 0 * y0 + r 1 * y1 + qMod5_6 β₀ := by
      dsimp [y0, y1]; push_cast; simp
    rwa [← hc, ZMod.val_natCast]
  refine ⟨![y0, y1], fun a ↦ ?_, ?_⟩
  · rcases fin2_eq_6 a with rfl | rfl
    · exact fifth_le_distInt_of_isGoodZ5 _ _ (hconv1 y0n (ψ 0) hy1.1.1)
    · exact fifth_le_distInt_of_isGoodZ5 _ _ (hconv1 y1n (ψ 1) hy1.1.2)
  · rw [Fin.sum_univ_two]
    exact fifth_le_distInt_of_isGoodZ5 _ _ (hconv2 hy1.2)

/-- **`s_cnt = 2` (`2 × 2`) Certificate**: every `2 × 2` matrix `R` over `ZMod 5` with no zero row
and no zero column admits `(y₀, y₁)` at `m = 1` for all `(q₀, q₁, q₂, q₃) ∈ (ZMod 5)^4`. -/
private def checkS2Box_6 (r00 r01 r10 r11 : ℕ) : Bool :=
  if (r00 == 0 && r01 == 0) || (r10 == 0 && r11 == 0) ||
     (r00 == 0 && r10 == 0) || (r01 == 0 && r11 == 0) then true
  else
    [0, 1, 2, 3, 4].all fun c0 ↦ [0, 1, 2, 3, 4].all fun c1 ↦
      [1, 2, 3].any fun u0 ↦ [1, 2, 3].any fun u1 ↦
        isGoodNat6 ((r00 * u0 + r01 * u1 + c0) % 5) &&
        isGoodNat6 ((r10 * u0 + r11 * u1 + c1) % 5)

private lemma zmod5_s2_box_bool :
    ([0, 1, 2, 3, 4].all fun r00 ↦ [0, 1, 2, 3, 4].all fun r01 ↦
     [0, 1, 2, 3, 4].all fun r10 ↦ [0, 1, 2, 3, 4].all fun r11 ↦
       checkS2Box_6 r00 r01 r10 r11) = true := by decide

lemma exists_f5_shift_s2_2d (ψ : Fin 2 → ℝ) (β : Fin 2 → ℝ)
    (R : Fin 2 → Fin 2 → ZMod 5)
    (hrow : ∀ i : Fin 2, ∃ a : Fin 2, R i a ≠ 0)
    (hcol : ∀ a : Fin 2, ∃ i : Fin 2, R i a ≠ 0) :
    ∃ y : Fin 2 → ZMod 5,
      (∀ a : Fin 2, (1 : ℝ) / 5 ≤ distInt (ψ a + ((y a).val : ℝ) / 5)) ∧
      (∀ i : Fin 2, (1 : ℝ) / 5 ≤ distInt (β i + ((∑ a : Fin 2, R i a * y a).val : ℝ) / 5)) := by
  have h0 := zmod5_s2_box_bool
  rw [List.all_eq_true] at h0; have h1 := h0 (R 0 0).val (mem_list5_val_6 _)
  rw [List.all_eq_true] at h1; have h2 := h1 (R 0 1).val (mem_list5_val_6 _)
  rw [List.all_eq_true] at h2; have h3 := h2 (R 1 0).val (mem_list5_val_6 _)
  rw [List.all_eq_true] at h3; have h4 := h3 (R 1 1).val (mem_list5_val_6 _)
  unfold checkS2Box_6 at h4
  have hcond : (((R 0 0).val == 0 && (R 0 1).val == 0) ||
      ((R 1 0).val == 0 && (R 1 1).val == 0) ||
      ((R 0 0).val == 0 && (R 1 0).val == 0) ||
      ((R 0 1).val == 0 && (R 1 1).val == 0)) = false := by
    rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · rw [Bool.and_eq_false_iff]
      rcases hrow 0 with ⟨a, ha⟩; rcases fin2_eq_6 a with rfl | rfl
      · exact Or.inl (beq_false_of_ne fun h ↦ ha (zmod5_eq_zero_of_val h))
      · exact Or.inr (beq_false_of_ne fun h ↦ ha (zmod5_eq_zero_of_val h))
    · rw [Bool.and_eq_false_iff]
      rcases hrow 1 with ⟨a, ha⟩; rcases fin2_eq_6 a with rfl | rfl
      · exact Or.inl (beq_false_of_ne fun h ↦ ha (zmod5_eq_zero_of_val h))
      · exact Or.inr (beq_false_of_ne fun h ↦ ha (zmod5_eq_zero_of_val h))
    · rw [Bool.and_eq_false_iff]
      rcases hcol 0 with ⟨i, hi⟩; rcases fin2_eq_6 i with rfl | rfl
      · exact Or.inl (beq_false_of_ne fun h ↦ hi (zmod5_eq_zero_of_val h))
      · exact Or.inr (beq_false_of_ne fun h ↦ hi (zmod5_eq_zero_of_val h))
    · rw [Bool.and_eq_false_iff]
      rcases hcol 1 with ⟨i, hi⟩; rcases fin2_eq_6 i with rfl | rfl
      · exact Or.inl (beq_false_of_ne fun h ↦ hi (zmod5_eq_zero_of_val h))
      · exact Or.inr (beq_false_of_ne fun h ↦ hi (zmod5_eq_zero_of_val h))
  simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h4
  let cZ : Fin 2 → ZMod 5 := fun i ↦
    qMod5_6 (β i) - R i 0 * qMod5_6 (ψ 0) - R i 1 * qMod5_6 (ψ 1)
  rw [List.all_eq_true] at h4; have h5 := h4 (cZ 0).val (mem_list5_val_6 _)
  rw [List.all_eq_true] at h5; have h6 := h5 (cZ 1).val (mem_list5_val_6 _)
  rw [List.any_eq_true] at h6
  rcases h6 with ⟨u0n, hu0_mem, hu0⟩
  rw [List.any_eq_true] at hu0
  rcases hu0 with ⟨u1n, hu1_mem, hgr⟩
  rw [Bool.and_eq_true] at hgr
  let y0 : ZMod 5 := (u0n : ZMod 5) - qMod5_6 (ψ 0)
  let y1 : ZMod 5 := (u1n : ZMod 5) - qMod5_6 (ψ 1)
  have hu_good : ∀ {un : ℕ}, un ∈ ([1, 2, 3] : List ℕ) → isGoodZ5 (un : ZMod 5) = true := by
    intro un hun
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hun
    rcases hun with rfl | rfl | rfl <;> decide
  have hrow_good : ∀ (i : Fin 2),
      isGoodNat6 (((R i 0).val * u0n + (R i 1).val * u1n + (cZ i).val) % 5) = true →
      isGoodZ5 (R i 0 * y0 + R i 1 * y1 + qMod5_6 (β i)) = true := by
    intro i hg
    rw [isGoodZ5_iff_nat]
    have hc : ((((R i 0).val * u0n + (R i 1).val * u1n + (cZ i).val : ℕ)) : ZMod 5) =
        R i 0 * y0 + R i 1 * y1 + qMod5_6 (β i) := by
      dsimp [y0, y1, cZ]; push_cast; simp; ring
    rwa [← hc, ZMod.val_natCast]
  refine ⟨![y0, y1], fun a ↦ ?_, fun i ↦ ?_⟩
  · rcases fin2_eq_6 a with rfl | rfl
    · apply fifth_le_distInt_of_isGoodZ5; dsimp [y0]; rw [sub_add_cancel]; exact hu_good hu0_mem
    · apply fifth_le_distInt_of_isGoodZ5; dsimp [y1]; rw [sub_add_cancel]; exact hu_good hu1_mem
  · rw [Fin.sum_univ_two]
    rcases fin2_eq_6 i with rfl | rfl
    · exact fifth_le_distInt_of_isGoodZ5 _ _ (hrow_good 0 hgr.1)
    · exact fifth_le_distInt_of_isGoodZ5 _ _ (hrow_good 1 hgr.2)

/-! #### `s_cnt = 1` (`3 × 2`) Grouped Pattern Solver and `5`-Column Basis Selector -/

private def subPats6 (q0 : ℕ) : List (ℕ × ℕ × ℕ) :=
  match q0 with
  | 0 => [(0, 0, 0), (0, 0, 1), (0, 1, 1), (1, 1, 2), (1, 2, 2), (1, 2, 3)]
  | 1 => [(2, 3, 4), (2, 3, 0), (2, 4, 0), (3, 4, 1), (3, 0, 1), (3, 0, 2)]
  | 2 => [(4, 1, 3), (4, 1, 4), (4, 2, 4), (0, 2, 0), (0, 3, 0), (0, 3, 1)]
  | 3 => [(1, 4, 2), (1, 4, 3), (1, 0, 3), (2, 0, 4), (2, 1, 4), (2, 1, 0)]
  | _ => [(3, 2, 1), (3, 2, 2), (3, 3, 2), (4, 3, 3), (4, 4, 3), (4, 4, 4)]

private lemma b60_subPat_mem {b : ℕ} (hb : b < 60) :
    (((2 * b) / 12) % 5, ((3 * b) / 12) % 5, ((4 * b) / 12) % 5) ∈ subPats6 ((b / 12) % 5) := by
  have hmem : b ∈ List.range 60 := List.mem_range.mpr hb
  have hall : ((List.range 60).all fun x ↦
      decide ((((2 * x) / 12) % 5, ((3 * x) / 12) % 5, ((4 * x) / 12) % 5) ∈
        subPats6 ((x / 12) % 5))) = true := by decide
  rw [List.all_eq_true] at hall
  exact of_decide_eq_true (hall b hmem)

private structure T5_6 (α : Type) where
  v0 : α
  v1 : α
  v2 : α
  v3 : α
  v4 : α

private def get5_6 {α : Type} (t : T5_6 α) (i : ℕ) : α :=
  match i with
  | 0 => t.v0
  | 1 => t.v1
  | 2 => t.v2
  | 3 => t.v3
  | _ => t.v4

private def mk5_6 {α : Type} (f : ℕ → α) : T5_6 α :=
  ⟨f 0, f 1, f 2, f 3, f 4⟩

private lemma get5_6_mk5_6 {α : Type} (f : ℕ → α) {i : ℕ} (hi : i < 5) :
    get5_6 (mk5_6 f) i = f i := by
  interval_cases i <;> rfl

private def solvOne3x2 (r00 r01 r10 r11 r20 r21 qg qb0 qb1 qb2 : ℕ) : Bool :=
  [0, 1, 2, 3, 4].any fun y0 ↦
    isGoodNat6 ((y0 + qg) % 5) &&
    [1, 2, 3, 4].any fun y1 ↦
      isGoodNat6 ((r00 * y0 + r01 * y1 + qb0) % 5) &&
      isGoodNat6 ((r10 * y0 + r11 * y1 + qb1) % 5) &&
      isGoodNat6 ((r20 * y0 + r21 * y1 + qb2) % 5)

private def checkM1_3x2 (r00 r01 r10 r11 r20 r21 : ℕ) : Bool :=
  [0, 1, 2, 3, 4].all fun qg ↦
    [0, 1, 2, 3, 4].all fun qb0 ↦
      [0, 1, 2, 3, 4].all fun qb1 ↦
        [0, 1, 2, 3, 4].all fun qb2 ↦
          solvOne3x2 r00 r01 r10 r11 r20 r21 qg qb0 qb1 qb2

private structure Leaf5_6 where
  allTrue : Bool
  anyTrue : Bool
  v : T5_6 Bool

private def mkLeaf6 (r00 r01 r10 r11 r20 r21 qg b0 b1 : ℕ) : Leaf5_6 :=
  let o0 := solvOne3x2 r00 r01 r10 r11 r20 r21 qg b0 b1 0
  let o1 := solvOne3x2 r00 r01 r10 r11 r20 r21 qg b0 b1 1
  let o2 := solvOne3x2 r00 r01 r10 r11 r20 r21 qg b0 b1 2
  let o3 := solvOne3x2 r00 r01 r10 r11 r20 r21 qg b0 b1 3
  let o4 := solvOne3x2 r00 r01 r10 r11 r20 r21 qg b0 b1 4
  Leaf5_6.mk (o0 && o1 && o2 && o3 && o4) (o0 || o1 || o2 || o3 || o4) ⟨o0, o1, o2, o3, o4⟩

private def checkTblG2 (tbl : T5_6 (T5_6 (T5_6 Leaf5_6))) : Bool :=
  let l5 := [0, 1, 2, 3, 4]
  l5.all fun qg0 ↦
    let tg := get5_6 tbl qg0; let sg := subPats6 qg0
    l5.all fun qb00 ↦
      let t0 := get5_6 tg qb00; let s0 := subPats6 qb00
      l5.all fun qb10 ↦
        let lf0 := get5_6 t0 qb10
        if lf0.allTrue then true else
        let s1 := subPats6 qb10
        sg.all fun pg ↦
          let mg1 := get5_6 tbl pg.1; let mg2 := get5_6 tbl pg.2.1; let mg3 := get5_6 tbl pg.2.2
          s0.all fun p0 ↦
            let m01 := get5_6 mg1 p0.1; let m02 := get5_6 mg2 p0.2.1; let m03 := get5_6 mg3 p0.2.2
            s1.all fun p1 ↦
              let lf1 := get5_6 m01 p1.1
              if lf1.allTrue then true else
              let lf2 := get5_6 m02 p1.2.1
              if lf2.allTrue then true else
              let lf3 := get5_6 m03 p1.2.2
              if lf3.allTrue then true else
              if !lf0.anyTrue && !lf1.anyTrue && !lf2.anyTrue && !lf3.anyTrue then false else
              l5.all fun qb20 ↦
                if get5_6 lf0.v qb20 then true else
                (subPats6 qb20).all fun p2 ↦
                  get5_6 lf1.v p2.1 || get5_6 lf2.v p2.2.1 || get5_6 lf3.v p2.2.2

private def checkR3x2G2 (r00 r01 r10 r11 r20 r21 : ℕ) : Bool :=
  checkTblG2 (mk5_6 fun qg ↦ mk5_6 fun b0 ↦ mk5_6 fun b1 ↦
    mkLeaf6 r00 r01 r10 r11 r20 r21 qg b0 b1)

abbrev Mat3x2Nat := (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)

private def m1List11 : List Mat3x2Nat :=
  [((0, 1), (1, 1), (2, 3)), ((0, 1), (1, 1), (2, 4)), ((0, 1), (1, 2), (2, 1)),
   ((0, 1), (1, 2), (2, 3)), ((0, 1), (2, 1), (2, 2)), ((0, 1), (2, 1), (2, 3)),
   ((1, 1), (1, 2), (2, 1)), ((1, 1), (1, 2), (2, 3)), ((1, 1), (1, 4), (2, 1)),
   ((1, 1), (2, 3), (2, 4)), ((2, 1), (2, 2), (2, 3))]

private def m4Chunk0 : List Mat3x2Nat :=
  [((1, 1), (1, 1), (2, 0)), ((0, 1), (2, 2), (2, 3)),
   ((0, 1), (1, 1), (1, 3)), ((1, 1), (1, 1), (1, 2))]

private def m4Chunk1 : List Mat3x2Nat :=
  [((0, 1), (2, 0), (2, 1)), ((0, 1), (1, 0), (2, 1)),
   ((1, 0), (1, 1), (1, 1)), ((1, 1), (1, 2), (2, 0))]

private def m4Chunk2 : List Mat3x2Nat :=
  [((2, 1), (2, 1), (2, 2)), ((1, 1), (2, 2), (2, 3)),
   ((0, 1), (1, 2), (1, 2)), ((1, 0), (1, 1), (1, 2))]

private def m4Chunk3 : List Mat3x2Nat :=
  [((1, 1), (1, 1), (2, 3)), ((0, 1), (1, 1), (1, 2)), ((1, 0), (2, 1), (2, 2)),
   ((0, 1), (1, 1), (1, 1)), ((0, 1), (2, 1), (2, 1))]

private def m4List17 : List Mat3x2Nat :=
  m4Chunk0 ++ m4Chunk1 ++ m4Chunk2 ++ m4Chunk3

private lemma m1List11_ok :
    (m1List11.all fun x ↦ checkM1_3x2 x.1.1 x.1.2 x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2) = true := by decide

private lemma m4Chunk0_ok :
    (m4Chunk0.all fun x ↦ checkR3x2G2 x.1.1 x.1.2 x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2) = true := by decide
private lemma m4Chunk1_ok :
    (m4Chunk1.all fun x ↦ checkR3x2G2 x.1.1 x.1.2 x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2) = true := by decide
private lemma m4Chunk2_ok :
    (m4Chunk2.all fun x ↦ checkR3x2G2 x.1.1 x.1.2 x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2) = true := by decide
private lemma m4Chunk3_ok :
    (m4Chunk3.all fun x ↦ checkR3x2G2 x.1.1 x.1.2 x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2) = true := by decide

private lemma m4List17_ok :
    (m4List17.all fun x ↦ checkR3x2G2 x.1.1 x.1.2 x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2) = true := by
  dsimp [m4List17]
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨m4Chunk0_ok, m4Chunk1_ok⟩, m4Chunk2_ok⟩, m4Chunk3_ok⟩

private lemma solv_of_solvOne3x2 (R : Fin 3 → Fin 2 → ZMod 5)
    (αg : ℝ) (αb : Fin 3 → ℝ)
    (hok : solvOne3x2 (R 0 0).val (R 0 1).val (R 1 0).val (R 1 1).val (R 2 0).val (R 2 1).val
      (qMod5_6 αg).val (qMod5_6 (αb 0)).val (qMod5_6 (αb 1)).val (qMod5_6 (αb 2)).val = true) :
    ∃ y0 y1 : ZMod 5,
      y1 ≠ 0 ∧
      (1 : ℝ) / 5 ≤ distInt (αg + (y0.val : ℝ) / 5) ∧
      ∀ i : Fin 3, (1 : ℝ) / 5 ≤ distInt (αb i + ((R i 0 * y0 + R i 1 * y1).val : ℝ) / 5) := by
  unfold solvOne3x2 at hok
  rw [List.any_eq_true] at hok
  rcases hok with ⟨y0n, hy0_mem, hok⟩
  rw [Bool.and_eq_true, List.any_eq_true] at hok
  rcases hok with ⟨hg_nat, y1n, hy1_mem, hrows_nat⟩
  simp only [Bool.and_eq_true] at hrows_nat
  rcases hrows_nat with ⟨⟨hr0_nat, hr1_nat⟩, hr2_nat⟩
  let y0 : ZMod 5 := (y0n : ZMod 5)
  let y1 : ZMod 5 := (y1n : ZMod 5)
  have hy0_lt : y0n < 5 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy0_mem; omega
  have hy1_bounds : 1 ≤ y1n ∧ y1n < 5 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy1_mem; omega
  have hy1_val : y1.val = y1n := ZMod.val_natCast_of_lt hy1_bounds.2
  have hy1_nz : y1 ≠ 0 := by
    intro h0; have := congrArg ZMod.val h0; rw [hy1_val] at this; dsimp [ZMod.val] at this; omega
  have hg_ok : isGoodZ5 (y0 + qMod5_6 αg) = true := by
    rw [isGoodZ5_iff_nat]
    have hval : (y0 + qMod5_6 αg).val = (y0n + (qMod5_6 αg).val) % 5 := by
      have hc : ((y0n + (qMod5_6 αg).val : ℕ) : ZMod 5) = y0 + qMod5_6 αg := by
        dsimp [y0]; push_cast; rw [ZMod.natCast_zmod_val]
      rw [← hc, ZMod.val_natCast]
    rwa [hval]
  have hrow_ok : ∀ i : Fin 3,
      isGoodNat6 (((R i 0).val * y0n + (R i 1).val * y1n + (qMod5_6 (αb i)).val) % 5) = true →
      isGoodZ5 (R i 0 * y0 + R i 1 * y1 + qMod5_6 (αb i)) = true := by
    intro i hi
    rw [isGoodZ5_iff_nat]
    have hval : (R i 0 * y0 + R i 1 * y1 + qMod5_6 (αb i)).val =
        ((R i 0).val * y0n + (R i 1).val * y1n + (qMod5_6 (αb i)).val) % 5 := by
      have hc : ((((R i 0).val * y0n + (R i 1).val * y1n + (qMod5_6 (αb i)).val : ℕ)) : ZMod 5) =
          R i 0 * y0 + R i 1 * y1 + qMod5_6 (αb i) := by
        dsimp [y0, y1]; push_cast; simp
      rw [← hc, ZMod.val_natCast]
    rwa [hval]
  refine ⟨y0, y1, hy1_nz, fifth_le_distInt_of_isGoodZ5 _ _ hg_ok, fun i ↦ ?_⟩
  rcases fin3_eq_6 i with rfl | rfl | rfl
  · exact fifth_le_distInt_of_isGoodZ5 _ _ (hrow_ok 0 hr0_nat)
  · exact fifth_le_distInt_of_isGoodZ5 _ _ (hrow_ok 1 hr1_nat)
  · exact fifth_le_distInt_of_isGoodZ5 _ _ (hrow_ok 2 hr2_nat)

def HasShiftScale3x2 (R : Fin 3 → Fin 2 → ZMod 5) : Prop :=
  ∀ (γ₀ : ℝ) (β : Fin 3 → ℝ),
    ∃ (m : ℕ) (y0 y1 : ZMod 5),
      1 ≤ m ∧ m ≤ 4 ∧ y1 ≠ 0 ∧
      (1 : ℝ) / 5 ≤ distInt ((m : ℝ) * γ₀ + (y0.val : ℝ) / 5) ∧
      ∀ i : Fin 3,
        (1 : ℝ) / 5 ≤ distInt ((m : ℝ) * β i + ((R i 0 * y0 + R i 1 * y1).val : ℝ) / 5)

private lemma hasShiftScale3x2_of_checkM1 (R : Fin 3 → Fin 2 → ZMod 5)
    (hok : checkM1_3x2 (R 0 0).val (R 0 1).val (R 1 0).val (R 1 1).val (R 2 0).val (R 2 1).val =
      true) : HasShiftScale3x2 R := by
  intro γ₀ β
  unfold checkM1_3x2 at hok
  rw [List.all_eq_true] at hok; have h1 := hok (qMod5_6 γ₀).val (mem_list5_val_6 _)
  rw [List.all_eq_true] at h1; have h2 := h1 (qMod5_6 (β 0)).val (mem_list5_val_6 _)
  rw [List.all_eq_true] at h2; have h3 := h2 (qMod5_6 (β 1)).val (mem_list5_val_6 _)
  rw [List.all_eq_true] at h3; have h4 := h3 (qMod5_6 (β 2)).val (mem_list5_val_6 _)
  rcases solv_of_solvOne3x2 R γ₀ β h4 with ⟨y0, y1, hy1, hg, hrows⟩
  refine ⟨1, y0, y1, le_rfl, by omega, hy1, ?_, fun i ↦ ?_⟩
  · simpa using hg
  · simpa using hrows i

private lemma checkTblG2_sound (tbl : T5_6 (T5_6 (T5_6 Leaf5_6)))
    (hok : checkTblG2 tbl = true)
    (bg : ℕ) (bb : Fin 3 → ℕ)
    (hbg : bg < 60) (hbb : ∀ i : Fin 3, bb i < 60) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ 4 ∧
      (let lf := get5_6 (get5_6 (get5_6 tbl (((m * bg) / 12) % 5))
        (((m * bb 0) / 12) % 5)) (((m * bb 1) / 12) % 5)
       lf.allTrue = true ∨ get5_6 lf.v (((m * bb 2) / 12) % 5) = true) := by
  have hmem5 : ∀ n : ℕ, n % 5 ∈ ([0, 1, 2, 3, 4] : List ℕ) := by
    intro n; have : n % 5 < 5 := Nat.mod_lt n (by omega); interval_cases (n % 5) <;> simp
  let qg : ℕ → ℕ := fun m ↦ ((m * bg) / 12) % 5
  let qb : Fin 3 → ℕ → ℕ := fun i m ↦ ((m * bb i) / 12) % 5
  unfold checkTblG2 at hok
  dsimp only at hok
  rw [List.all_eq_true] at hok
  have h1 := hok (qg 1) (hmem5 _)
  rw [List.all_eq_true] at h1
  have h2 := h1 (qb 0 1) (hmem5 _)
  rw [List.all_eq_true] at h2
  have h3 := h2 (qb 1 1) (hmem5 _)
  set lf0 := get5_6 (get5_6 (get5_6 tbl (qg 1)) (qb 0 1)) (qb 1 1)
  by_cases hall0 : lf0.allTrue = true
  · exact ⟨1, le_rfl, by omega, Or.inl (by simpa [lf0, qg, qb] using hall0)⟩
  · change (if lf0.allTrue then true else _) = true at h3
    simp only [hall0, Bool.false_eq_true, ↓reduceIte] at h3
    rw [List.all_eq_true] at h3
    have h4 := h3 (qg 2, qg 3, qg 4) (by simpa [qg] using b60_subPat_mem hbg)
    rw [List.all_eq_true] at h4
    have h5 := h4 (qb 0 2, qb 0 3, qb 0 4) (by simpa [qb] using b60_subPat_mem (hbb 0))
    rw [List.all_eq_true] at h5
    have h6 := h5 (qb 1 2, qb 1 3, qb 1 4) (by simpa [qb] using b60_subPat_mem (hbb 1))
    set lf1 := get5_6 (get5_6 (get5_6 tbl (qg 2)) (qb 0 2)) (qb 1 2)
    set lf2 := get5_6 (get5_6 (get5_6 tbl (qg 3)) (qb 0 3)) (qb 1 3)
    set lf3 := get5_6 (get5_6 (get5_6 tbl (qg 4)) (qb 0 4)) (qb 1 4)
    change (if lf1.allTrue then true else if lf2.allTrue then true else
      if lf3.allTrue then true else _) = true at h6
    by_cases hall1 : lf1.allTrue = true
    · exact ⟨2, by omega, by omega, Or.inl (by simpa [lf1, qg, qb] using hall1)⟩
    · simp only [hall1, Bool.false_eq_true, ↓reduceIte] at h6
      by_cases hall2 : lf2.allTrue = true
      · exact ⟨3, by omega, by omega, Or.inl (by simpa [lf2, qg, qb] using hall2)⟩
      · simp only [hall2, Bool.false_eq_true, ↓reduceIte] at h6
        by_cases hall3 : lf3.allTrue = true
        · exact ⟨4, by omega, by omega, Or.inl (by simpa [lf3, qg, qb] using hall3)⟩
        · simp only [hall3, Bool.false_eq_true, ↓reduceIte] at h6
          by_cases hany : (!lf0.anyTrue && !lf1.anyTrue && !lf2.anyTrue && !lf3.anyTrue) = true
          · simp only [hany, ↓reduceIte] at h6; cases h6
          · simp only [hany, Bool.false_eq_true, ↓reduceIte] at h6
            rw [List.all_eq_true] at h6
            have h7 := h6 (qb 2 1) (hmem5 _)
            by_cases hv1 : get5_6 lf0.v (qb 2 1) = true
            · exact ⟨1, le_rfl, by omega, Or.inr (by simpa [lf0, qg, qb] using hv1)⟩
            · simp only [hv1, Bool.false_eq_true, ↓reduceIte] at h7
              rw [List.all_eq_true] at h7
              have h8 := h7 (qb 2 2, qb 2 3, qb 2 4) (by simpa [qb] using b60_subPat_mem (hbb 2))
              dsimp only at h8
              simp only [Bool.or_eq_true] at h8
              rcases h8 with (hm2 | hm3) | hm4
              · exact ⟨2, by omega, by omega, Or.inr (by simpa [lf1, qg, qb] using hm2)⟩
              · exact ⟨3, by omega, by omega, Or.inr (by simpa [lf2, qg, qb] using hm3)⟩
              · exact ⟨4, by omega, by omega, Or.inr (by simpa [lf3, qg, qb] using hm4)⟩

private lemma get5_6_mk3 {α : Type} (f : ℕ → ℕ → ℕ → α) {a b c : ℕ}
    (ha : a < 5) (hb : b < 5) (hc : c < 5) :
    get5_6 (get5_6 (get5_6 (mk5_6 fun x ↦ mk5_6 fun y ↦ mk5_6 fun z ↦ f x y z) a) b) c =
      f a b c := by
  rw [get5_6_mk5_6 _ ha, get5_6_mk5_6 _ hb, get5_6_mk5_6 _ hc]

private lemma mkLeaf6_extract (f : ℕ → Bool) {k : ℕ} (hk : k < 5)
    (h : (Leaf5_6.mk (f 0 && f 1 && f 2 && f 3 && f 4)
            (f 0 || f 1 || f 2 || f 3 || f 4) ⟨f 0, f 1, f 2, f 3, f 4⟩).allTrue = true ∨
         get5_6 (Leaf5_6.mk (f 0 && f 1 && f 2 && f 3 && f 4)
            (f 0 || f 1 || f 2 || f 3 || f 4) ⟨f 0, f 1, f 2, f 3, f 4⟩).v k = true) :
    f k = true := by
  rcases h with hall | hv
  · dsimp only at hall; simp only [Bool.and_eq_true] at hall; interval_cases k <;> tauto
  · dsimp only at hv; interval_cases k <;> exact hv

private lemma hasShiftScale3x2_of_checkG2 (R : Fin 3 → Fin 2 → ZMod 5)
    (hok : checkR3x2G2 (R 0 0).val (R 0 1).val (R 1 0).val (R 1 1).val (R 2 0).val (R 2 1).val =
      true) : HasShiftScale3x2 R := by
  intro γ₀ β
  unfold checkR3x2G2 at hok
  rcases checkTblG2_sound _ hok (b60 γ₀) (fun i ↦ b60 (β i))
      (b60_lt_60 γ₀) (fun i ↦ b60_lt_60 (β i)) with ⟨m, hm1, hm4, hlf⟩
  have hlt5 : ∀ n : ℕ, n % 5 < 5 := fun n ↦ Nat.mod_lt n (by omega)
  dsimp only at hlf
  rw [get5_6_mk3 (mkLeaf6 (R 0 0).val (R 0 1).val (R 1 0).val (R 1 1).val (R 2 0).val (R 2 1).val)
    (hlt5 _) (hlt5 _) (hlt5 _)] at hlf
  have hsolv :
      solvOne3x2 (R 0 0).val (R 0 1).val (R 1 0).val (R 1 1).val (R 2 0).val (R 2 1).val
        (((m * b60 γ₀) / 12) % 5) (((m * b60 (β 0)) / 12) % 5)
        (((m * b60 (β 1)) / 12) % 5) (((m * b60 (β 2)) / 12) % 5) = true :=
    mkLeaf6_extract (solvOne3x2 (R 0 0).val (R 0 1).val (R 1 0).val (R 1 1).val (R 2 0).val (R 2 1).val
      (((m * b60 γ₀) / 12) % 5) (((m * b60 (β 0)) / 12) % 5) (((m * b60 (β 1)) / 12) % 5))
      (hlt5 _) hlf
  have hq_val : ∀ α : ℝ, (qMod5_6 ((m : ℝ) * α)).val = ((m * b60 α) / 12) % 5 := by
    intro α; rw [qMod5_mul_eq_b60 α hm1 hm4]; exact ZMod.val_natCast_of_lt (hlt5 _)
  rw [← hq_val γ₀, ← hq_val (β 0), ← hq_val (β 1), ← hq_val (β 2)] at hsolv
  rcases solv_of_solvOne3x2 R ((m : ℝ) * γ₀) (fun i ↦ (m : ℝ) * β i) hsolv with
    ⟨y0, y1, hy1, hg, hrows⟩
  exact ⟨m, y0, y1, hm1, hm4, hy1, hg, hrows⟩

lemma hasShiftScale3x2_of_sym (R R' : Fin 3 → Fin 2 → ZMod 5)
    (hR' : HasShiftScale3x2 R')
    (π : Equiv.Perm (Fin 3)) (ε : Fin 3 → ZMod 5) (s₀ c₁ : ZMod 5)
    (hε : ∀ i : Fin 3, ε i = 1 ∨ ε i = -1)
    (hs₀ : s₀ = 1 ∨ s₀ = -1) (hc₁ : c₁ ≠ 0)
    (h0 : ∀ i : Fin 3, R' i 0 = ε i * s₀ * R (π i) 0)
    (h1 : ∀ i : Fin 3, R' i 1 = ε i * c₁ * R (π i) 1) :
    HasShiftScale3x2 R := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  intro γ₀ β
  let γ'₀ : ℝ := if s₀ = 1 then γ₀ else -γ₀
  let β' : Fin 3 → ℝ := fun i ↦ if ε i = 1 then β (π i) else -β (π i)
  rcases hR' γ'₀ β' with ⟨m, y'0, y'1, hm1, hm4, hy'1, hg', hrows'⟩
  let y0 : ZMod 5 := s₀ * y'0
  let y1 : ZMod 5 := c₁ * y'1
  refine ⟨m, y0, y1, hm1, hm4, mul_ne_zero hc₁ hy'1, ?_, fun j ↦ ?_⟩
  · rcases hs₀ with hs | hs
    · dsimp [y0, γ'₀] at hg' ⊢; rw [hs] at hg' ⊢; simpa using hg'
    · dsimp [y0, γ'₀] at hg' ⊢
      rw [hs] at hg' ⊢
      simp only [neg_one_ne_one_z5, ↓reduceIte, neg_one_mul] at hg' ⊢
      have hm_neg : (m : ℝ) * (-γ₀) = -((m : ℝ) * γ₀) := by ring
      rw [hm_neg] at hg'
      rw [← distInt_neg_shift_zmod5 ((m : ℝ) * γ₀) (-y'0), neg_neg]
      exact hg'
  · let i : Fin 3 := π.symm j
    have hπi : π i = j := π.apply_symm_apply j
    have hi := hrows' i
    have hlin : R' i 0 * y'0 + R' i 1 * y'1 = ε i * (R j 0 * y0 + R j 1 * y1) := by
      rw [h0 i, h1 i, hπi]; dsimp [y0, y1]; ring
    rw [hlin] at hi
    rcases hε i with hε1 | hεm1
    · dsimp [β'] at hi; rw [hε1, hπi] at hi; simpa using hi
    · dsimp [β'] at hi
      rw [hεm1, hπi] at hi
      simp only [neg_one_ne_one_z5, ↓reduceIte, neg_one_mul] at hi
      have hm_neg : (m : ℝ) * (-β j) = -((m : ℝ) * β j) := by ring
      rw [hm_neg, distInt_neg_shift_zmod5] at hi
      exact hi

/-! #### Algebraic `HasShiftScale3x2` Cases (`two_z1`, `two_z0`, `three_prop`) -/

private lemma not_dvd_five_val_6 {z : ZMod 5} (hz : z ≠ 0) : ¬ 5 ∣ z.val := by
  fin_cases z
  · exact False.elim (hz rfl)
  all_goals dsimp [ZMod.val]; omega

private lemma zmod5_hit_good_nonzero_6 :
    ([0, 1, 2, 3, 4].all fun a ↦ if a == 0 then true else
      [0, 1, 2, 3, 4].all fun b ↦ [0, 1, 2, 3, 4].all fun q ↦
        [1, 2, 3, 4].any fun y ↦ isGoodNat6 ((b + a * y + q) % 5)) = true := by
  decide

private lemma exists_hit_good_nonzero_6 (a b q : ZMod 5) (ha : a ≠ 0) :
    ∃ y : ZMod 5, y ≠ 0 ∧ isGoodZ5 (b + a * y + q) = true := by
  have h := zmod5_hit_good_nonzero_6
  rw [List.all_eq_true] at h; have h1 := h a.val (mem_list5_val_6 _)
  have hnz : (a.val == 0) = false := beq_false_of_ne fun h0 ↦ ha (zmod5_eq_zero_of_val h0)
  simp only [hnz, Bool.false_eq_true, ↓reduceIte] at h1
  rw [List.all_eq_true] at h1; have h2 := h1 b.val (mem_list5_val_6 _)
  rw [List.all_eq_true] at h2; have h3 := h2 q.val (mem_list5_val_6 _)
  rw [List.any_eq_true] at h3
  rcases h3 with ⟨yn, hyn_mem, hg⟩
  have hyn_bounds : 1 ≤ yn ∧ yn < 5 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hyn_mem; omega
  let y : ZMod 5 := (yn : ZMod 5)
  have hy_nz : y ≠ 0 := by
    intro h0; have := congrArg ZMod.val h0
    dsimp [y] at this; rw [ZMod.val_natCast_of_lt hyn_bounds.2] at this
    dsimp [ZMod.val] at this; omega
  refine ⟨y, hy_nz, ?_⟩
  rw [isGoodZ5_iff_nat]
  have hc : (((b.val + a.val * yn + q.val : ℕ)) : ZMod 5) = b + a * y + q := by
    dsimp [y]; push_cast; simp
  rwa [← hc, ZMod.val_natCast]

private lemma zmod5_hit_two_good_6 :
    ([0, 1, 2, 3, 4].all fun a ↦ if a == 0 then true else
      [0, 1, 2, 3, 4].all fun c ↦ [0, 1, 2, 3, 4].all fun qg ↦ [0, 1, 2, 3, 4].all fun qb ↦
        [0, 1, 2, 3, 4].any fun y ↦
          isGoodNat6 ((y + qg) % 5) && isGoodNat6 ((a * y + c + qb) % 5)) = true := by
  decide

private lemma exists_hit_two_good_6 (a c qg qb : ZMod 5) (ha : a ≠ 0) :
    ∃ y : ZMod 5, isGoodZ5 (y + qg) = true ∧ isGoodZ5 (a * y + c + qb) = true := by
  have h := zmod5_hit_two_good_6
  rw [List.all_eq_true] at h; have h1 := h a.val (mem_list5_val_6 _)
  have hnz : (a.val == 0) = false := beq_false_of_ne fun h0 ↦ ha (zmod5_eq_zero_of_val h0)
  simp only [hnz, Bool.false_eq_true, ↓reduceIte] at h1
  rw [List.all_eq_true] at h1; have h2 := h1 c.val (mem_list5_val_6 _)
  rw [List.all_eq_true] at h2; have h3 := h2 qg.val (mem_list5_val_6 _)
  rw [List.all_eq_true] at h3; have h4 := h3 qb.val (mem_list5_val_6 _)
  rw [List.any_eq_true] at h4
  rcases h4 with ⟨yn, _, hy⟩
  rw [Bool.and_eq_true] at hy
  let y : ZMod 5 := (yn : ZMod 5)
  refine ⟨y, ?_, ?_⟩
  · rw [isGoodZ5_iff_nat]
    have hc : (((yn + qg.val : ℕ)) : ZMod 5) = y + qg := by
      dsimp [y]; push_cast; rw [ZMod.natCast_zmod_val]
    rw [← hc, ZMod.val_natCast]; exact hy.1
  · rw [isGoodZ5_iff_nat]
    have hc : (((a.val * yn + c.val + qb.val : ℕ)) : ZMod 5) = a * y + c + qb := by
      dsimp [y]; push_cast; simp
    rw [← hc, ZMod.val_natCast]; exact hy.2

private lemma zmod5_hit_good_and_sum_6 :
    ([0, 1, 2, 3, 4].all fun a ↦ [0, 1, 2, 3, 4].all fun b ↦
      if a == 0 || b == 0 then true else
      [0, 1, 2, 3, 4].all fun S ↦ [0, 1, 2, 3, 4].all fun qg ↦
        [0, 1, 2, 3, 4].any fun y0 ↦ isGoodNat6 ((y0 + qg) % 5) &&
          [1, 2, 3, 4].any fun y1 ↦ (a * y0 + b * y1) % 5 == S) = true := by
  decide

private lemma exists_hit_good_and_sum_6 (a b S qg : ZMod 5) (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ y0 y1 : ZMod 5, y1 ≠ 0 ∧ isGoodZ5 (y0 + qg) = true ∧ a * y0 + b * y1 = S := by
  have h := zmod5_hit_good_and_sum_6
  rw [List.all_eq_true] at h; have h1 := h a.val (mem_list5_val_6 _)
  rw [List.all_eq_true] at h1; have h2 := h1 b.val (mem_list5_val_6 _)
  have ha0 : (a.val == 0) = false := beq_false_of_ne fun h0 ↦ ha (zmod5_eq_zero_of_val h0)
  have hb0 : (b.val == 0) = false := beq_false_of_ne fun h0 ↦ hb (zmod5_eq_zero_of_val h0)
  simp only [ha0, hb0, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at h2
  rw [List.all_eq_true] at h2; have h3 := h2 S.val (mem_list5_val_6 _)
  rw [List.all_eq_true] at h3; have h4 := h3 qg.val (mem_list5_val_6 _)
  rw [List.any_eq_true] at h4
  rcases h4 with ⟨y0n, _, hy0⟩
  rw [Bool.and_eq_true, List.any_eq_true] at hy0
  rcases hy0 with ⟨hg, y1n, hy1_mem, hsum⟩
  have hy1_bounds : 1 ≤ y1n ∧ y1n < 5 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy1_mem; omega
  let y0 : ZMod 5 := (y0n : ZMod 5)
  let y1 : ZMod 5 := (y1n : ZMod 5)
  have hy1_nz : y1 ≠ 0 := by
    intro h0; have := congrArg ZMod.val h0
    dsimp [y1] at this; rw [ZMod.val_natCast_of_lt hy1_bounds.2] at this
    dsimp [ZMod.val] at this; omega
  refine ⟨y0, y1, hy1_nz, ?_, ?_⟩
  · rw [isGoodZ5_iff_nat]
    have hc : (((y0n + qg.val : ℕ)) : ZMod 5) = y0 + qg := by
      dsimp [y0]; push_cast; rw [ZMod.natCast_zmod_val]
    rwa [← hc, ZMod.val_natCast]
  · have hmod : (a.val * y0n + b.val * y1n) % 5 = S.val := eq_of_beq hsum
    have hc1 : (((a.val * y0n + b.val * y1n : ℕ)) : ZMod 5) = a * y0 + b * y1 := by
      dsimp [y0, y1]; push_cast; simp
    rw [← hc1, ← ZMod.natCast_mod, hmod, ZMod.natCast_zmod_val]

lemma hasShiftScale3x2_of_two_z1 (R : Fin 3 → Fin 2 → ZMod 5)
    (h01 : R 0 1 = 0) (h11 : R 1 1 = 0)
    (h00 : R 0 0 ≠ 0) (h10 : R 1 0 ≠ 0) (h21 : R 2 1 ≠ 0) :
    HasShiftScale3x2 R := by
  intro γ₀ β
  rcases exists_mod5_shift_scale_three_reals γ₀ (β 0) (β 1)
      (by omega : ¬ 5 ∣ 1) (not_dvd_five_val_6 h00) (not_dvd_five_val_6 h10) with
    ⟨m, ℓ, hm1, hm4, hℓ5, hdγ, hd0, hd1⟩
  let y0 : ZMod 5 := (ℓ : ZMod 5)
  rcases exists_hit_good_nonzero_6 (R 2 1) (R 2 0 * y0) (qMod5_6 ((m : ℝ) * β 2)) h21 with
    ⟨y1, hy1_nz, hg2⟩
  refine ⟨m, y0, y1, hm1, hm4, hy1_nz, ?_, fun i ↦ ?_⟩
  · have hval : y0.val = ℓ * 1 := by dsimp [y0]; rw [Nat.mul_one]; exact ZMod.val_natCast_of_lt hℓ5
    rw [hval]; exact hdγ
  · rcases fin3_eq_6 i with rfl | rfl | rfl
    · have hs : R 0 0 * y0 + R 0 1 * y1 = (ℓ : ZMod 5) * R 0 0 := by
        dsimp [y0]; rw [h01]; ring
      rw [hs, ← distInt_mod5_nat_eq_zmod5_6 (β 0) m ℓ (R 0 0)]; exact hd0
    · have hs : R 1 0 * y0 + R 1 1 * y1 = (ℓ : ZMod 5) * R 1 0 := by
        dsimp [y0]; rw [h11]; ring
      rw [hs, ← distInt_mod5_nat_eq_zmod5_6 (β 1) m ℓ (R 1 0)]; exact hd1
    · exact fifth_le_distInt_of_isGoodZ5 _ _ hg2

lemma hasShiftScale3x2_of_two_z0 (R : Fin 3 → Fin 2 → ZMod 5)
    (h00 : R 0 0 = 0) (h10 : R 1 0 = 0)
    (h01 : R 0 1 ≠ 0) (h11 : R 1 1 ≠ 0) (h20 : R 2 0 ≠ 0) :
    HasShiftScale3x2 R := by
  intro γ₀ β
  rcases exists_mod5_shift_scale_three_reals (β 0) (β 1) 0
      (not_dvd_five_val_6 h01) (not_dvd_five_val_6 h11) (by omega : ¬ 5 ∣ 1) with
    ⟨m, ℓ, hm1, hm4, hℓ5, hd0, hd1, hd_zero⟩
  let y1 : ZMod 5 := (ℓ : ZMod 5)
  have hy1_nz : y1 ≠ 0 := by
    intro h0
    have hℓ0 : ℓ = 0 := by
      have hv := congrArg ZMod.val h0
      dsimp [y1] at hv
      rw [ZMod.val_natCast_of_lt hℓ5] at hv
      exact hv
    rw [hℓ0] at hd_zero
    have hzR : (m : ℝ) * 0 + (((0 * 1 : ℕ) : ℝ) / 5) = 0 := by push_cast; ring
    rw [hzR] at hd_zero
    have hd00 : distInt 0 = 0 := by unfold distInt; simp
    rw [hd00] at hd_zero; linarith
  rcases exists_hit_two_good_6 (R 2 0) (R 2 1 * y1)
      (qMod5_6 ((m : ℝ) * γ₀)) (qMod5_6 ((m : ℝ) * β 2)) h20 with
    ⟨y0, hgg, hg2⟩
  refine ⟨m, y0, y1, hm1, hm4, hy1_nz, fifth_le_distInt_of_isGoodZ5 _ _ hgg, fun i ↦ ?_⟩
  rcases fin3_eq_6 i with rfl | rfl | rfl
  · have hs : R 0 0 * y0 + R 0 1 * y1 = (ℓ : ZMod 5) * R 0 1 := by
      dsimp [y1]; rw [h00]; ring
    rw [hs, ← distInt_mod5_nat_eq_zmod5_6 (β 0) m ℓ (R 0 1)]; exact hd0
  · have hs : R 1 0 * y0 + R 1 1 * y1 = (ℓ : ZMod 5) * R 1 1 := by
      dsimp [y1]; rw [h10]; ring
    rw [hs, ← distInt_mod5_nat_eq_zmod5_6 (β 1) m ℓ (R 1 1)]; exact hd1
  · exact fifth_le_distInt_of_isGoodZ5 _ _ hg2

lemma hasShiftScale3x2_of_three_prop (R : Fin 3 → Fin 2 → ZMod 5)
    (h00 : R 0 0 ≠ 0) (h01 : R 0 1 ≠ 0)
    (hp1 : R 1 0 * R 0 1 - R 1 1 * R 0 0 = 0)
    (hp2 : R 2 0 * R 0 1 - R 2 1 * R 0 0 = 0)
    (hnz1 : R 1 0 ≠ 0 ∨ R 1 1 ≠ 0) (hnz2 : R 2 0 ≠ 0 ∨ R 2 1 ≠ 0) :
    HasShiftScale3x2 R := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  intro γ₀ β
  let lam1 : ZMod 5 := R 1 0 * (R 0 0)⁻¹
  let lam2 : ZMod 5 := R 2 0 * (R 0 0)⁻¹
  have h10 : R 1 0 = lam1 * R 0 0 := by dsimp [lam1]; rw [mul_assoc, inv_mul_cancel₀ h00, mul_one]
  have h11 : R 1 1 = lam1 * R 0 1 := by
    have hmul : R 1 1 * R 0 0 = R 1 0 * R 0 1 := (sub_eq_zero.mp hp1).symm
    calc
      R 1 1 = (R 1 1 * R 0 0) * (R 0 0)⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ h00, mul_one]
      _ = (R 1 0 * R 0 1) * (R 0 0)⁻¹ := by rw [hmul]
      _ = lam1 * R 0 1 := by dsimp [lam1]; ring
  have h20 : R 2 0 = lam2 * R 0 0 := by dsimp [lam2]; rw [mul_assoc, inv_mul_cancel₀ h00, mul_one]
  have h21 : R 2 1 = lam2 * R 0 1 := by
    have hmul : R 2 1 * R 0 0 = R 2 0 * R 0 1 := (sub_eq_zero.mp hp2).symm
    calc
      R 2 1 = (R 2 1 * R 0 0) * (R 0 0)⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ h00, mul_one]
      _ = (R 2 0 * R 0 1) * (R 0 0)⁻¹ := by rw [hmul]
      _ = lam2 * R 0 1 := by dsimp [lam2]; ring
  have hlam1 : lam1 ≠ 0 := by
    intro h0; rw [h0, zero_mul] at h10 h11; tauto
  have hlam2 : lam2 ≠ 0 := by
    intro h0; rw [h0, zero_mul] at h20 h21; tauto
  rcases exists_mod5_shift_scale_three_reals (β 0) (β 1) (β 2)
      (by omega : ¬ 5 ∣ 1) (not_dvd_five_val_6 hlam1) (not_dvd_five_val_6 hlam2) with
    ⟨m, ℓ, hm1, hm4, hℓ5, hd0, hd1, hd2⟩
  let S : ZMod 5 := (ℓ : ZMod 5)
  rcases exists_hit_good_and_sum_6 (R 0 0) (R 0 1) S (qMod5_6 ((m : ℝ) * γ₀)) h00 h01 with
    ⟨y0, y1, hy1_nz, hgg, hsum⟩
  refine ⟨m, y0, y1, hm1, hm4, hy1_nz, fifth_le_distInt_of_isGoodZ5 _ _ hgg, fun i ↦ ?_⟩
  rcases fin3_eq_6 i with rfl | rfl | rfl
  · have hval : S.val = ℓ * 1 := by dsimp [S]; rw [Nat.mul_one]; exact ZMod.val_natCast_of_lt hℓ5
    rw [hsum, hval]; exact hd0
  · have hs : R 1 0 * y0 + R 1 1 * y1 = (ℓ : ZMod 5) * lam1 := by
      have : R 1 0 * y0 + R 1 1 * y1 = lam1 * (R 0 0 * y0 + R 0 1 * y1) := by
        rw [h10, h11]; ring
      rw [this, hsum]; dsimp [S]; ring
    rw [hs, ← distInt_mod5_nat_eq_zmod5_6 (β 1) m ℓ lam1]; exact hd1
  · have hs : R 2 0 * y0 + R 2 1 * y1 = (ℓ : ZMod 5) * lam2 := by
      have : R 2 0 * y0 + R 2 1 * y1 = lam2 * (R 0 0 * y0 + R 0 1 * y1) := by
        rw [h20, h21]; ring
      rw [this, hsum]; dsimp [S]; ring
    rw [hs, ← distInt_mod5_nat_eq_zmod5_6 (β 2) m ℓ lam2]; exact hd2

/-! #### Sorted Witness Certificate for `s_cnt = 1` (`5` Nonzero Mod-`5` Columns) -/

def half12Arr6 (i : ℕ) : ℕ × ℕ :=
  match i with
  | 0 => (0, 1) | 1 => (0, 2) | 2 => (1, 0) | 3 => (1, 1) | 4 => (1, 2) | 5 => (1, 3)
  | 6 => (1, 4) | 7 => (2, 0) | 8 => (2, 1) | 9 => (2, 2) | 10 => (2, 3) | _ => (2, 4)

def line6Arr6 (i : ℕ) : ℕ × ℕ :=
  match i with
  | 0 => (1, 0) | 1 => (0, 1) | 2 => (1, 1) | 3 => (1, 2) | 4 => (1, 3) | _ => (1, 4)

def basisPairArr6 (i : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  match i with
  | 0 => (0, 1, 2, 3, 4) | 1 => (0, 2, 1, 3, 4) | 2 => (0, 3, 1, 2, 4) | 3 => (0, 4, 1, 2, 3)
  | 4 => (1, 0, 2, 3, 4) | 5 => (1, 2, 0, 3, 4) | 6 => (1, 3, 0, 2, 4) | 7 => (1, 4, 0, 2, 3)
  | 8 => (2, 0, 1, 3, 4) | 9 => (2, 1, 0, 3, 4) | 10 => (2, 3, 0, 1, 4) | 11 => (2, 4, 0, 1, 3)
  | 12 => (3, 0, 1, 2, 4) | 13 => (3, 1, 0, 2, 4) | 14 => (3, 2, 0, 1, 4) | 15 => (3, 4, 0, 1, 2)
  | 16 => (4, 0, 1, 2, 3) | 17 => (4, 1, 0, 2, 3) | 18 => (4, 2, 0, 1, 3) | _ => (4, 3, 0, 1, 2)

def known28Arr6 (i : ℕ) : Mat3x2Nat :=
  match i with
  | 0 => ((0, 1), (1, 1), (2, 3)) | 1 => ((0, 1), (1, 1), (2, 4)) | 2 => ((0, 1), (1, 2), (2, 1))
  | 3 => ((0, 1), (1, 2), (2, 3)) | 4 => ((0, 1), (2, 1), (2, 2)) | 5 => ((0, 1), (2, 1), (2, 3))
  | 6 => ((1, 1), (1, 2), (2, 1)) | 7 => ((1, 1), (1, 2), (2, 3)) | 8 => ((1, 1), (1, 4), (2, 1))
  | 9 => ((1, 1), (2, 3), (2, 4)) | 10 => ((2, 1), (2, 2), (2, 3))
  | 11 => ((1, 1), (1, 1), (2, 0)) | 12 => ((0, 1), (2, 2), (2, 3)) | 13 => ((0, 1), (1, 1), (1, 3))
  | 14 => ((1, 1), (1, 1), (1, 2)) | 15 => ((0, 1), (2, 0), (2, 1)) | 16 => ((0, 1), (1, 0), (2, 1))
  | 17 => ((1, 0), (1, 1), (1, 1)) | 18 => ((1, 1), (1, 2), (2, 0)) | 19 => ((2, 1), (2, 1), (2, 2))
  | 20 => ((1, 1), (2, 2), (2, 3)) | 21 => ((0, 1), (1, 2), (1, 2)) | 22 => ((1, 0), (1, 1), (1, 2))
  | 23 => ((1, 1), (1, 1), (2, 3)) | 24 => ((0, 1), (1, 1), (1, 2)) | 25 => ((1, 0), (2, 1), (2, 2))
  | 26 => ((0, 1), (1, 1), (1, 1)) | _ => ((0, 1), (2, 1), (2, 1))

private lemma known28Arr6_mem {k : ℕ} (hk : k < 28) :
    known28Arr6 k ∈ m1List11 ∨ known28Arr6 k ∈ m4List17 := by
  interval_cases k <;> simp [known28Arr6, m1List11, m4List17, m4Chunk0, m4Chunk1, m4Chunk2, m4Chunk3]

lemma hasShiftScale3x2_of_known28 (R : Fin 3 → Fin 2 → ZMod 5) {k : ℕ} (hk : k < 28)
    (heq : (((R 0 0).val, (R 0 1).val), ((R 1 0).val, (R 1 1).val), ((R 2 0).val, (R 2 1).val)) =
      known28Arr6 k) : HasShiftScale3x2 R := by
  let t : Mat3x2Nat :=
    (((R 0 0).val, (R 0 1).val), ((R 1 0).val, (R 1 1).val), ((R 2 0).val, (R 2 1).val))
  rcases known28Arr6_mem hk with hm1 | hm4
  · have ht : t ∈ m1List11 := by dsimp [t]; rwa [heq]
    have h := m1List11_ok
    rw [List.all_eq_true] at h
    exact hasShiftScale3x2_of_checkM1 R (h t ht)
  · have ht : t ∈ m4List17 := by dsimp [t]; rwa [heq]
    have h := m4List17_ok
    rw [List.all_eq_true] at h
    exact hasShiftScale3x2_of_checkG2 R (h t ht)

def perm3Arr6 (p : ℕ) (r0 r1 r2 : ℕ × ℕ) : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) :=
  match p with
  | 0 => (r0, r1, r2) | 1 => (r0, r2, r1) | 2 => (r1, r0, r2)
  | 3 => (r1, r2, r0) | 4 => (r2, r0, r1) | _ => (r2, r1, r0)

def perm3Equiv6 (p : ℕ) : Equiv.Perm (Fin 3) :=
  match p with
  | 0 => Equiv.refl _
  | 1 => Equiv.swap 1 2
  | 2 => Equiv.swap 0 1
  | 3 => (Equiv.swap 1 2).trans (Equiv.swap 0 1)
  | 4 => (Equiv.swap 0 1).trans (Equiv.swap 1 2)
  | _ => Equiv.swap 0 2

lemma perm3Arr6_eq_equiv {p : ℕ} (hp : p < 6) (f : Fin 3 → ℕ × ℕ) :
    perm3Arr6 p (f 0) (f 1) (f 2) =
      (f (perm3Equiv6 p 0), f (perm3Equiv6 p 1), f (perm3Equiv6 p 2)) := by
  interval_cases p <;> rfl

def inv5Nat6 (x : ℕ) : ℕ :=
  match x % 5 with | 1 => 1 | 2 => 3 | 3 => 2 | 4 => 4 | _ => 0

def onLineNat6 (v l : ℕ × ℕ) : Bool :=
  (v.1 * l.2 + (5 - (v.2 * l.1) % 5)) % 5 == 0

def getColNat6 (c2 c3 c4 : ℕ × ℕ) (i : ℕ) : ℕ × ℕ :=
  match i with | 0 => (1, 0) | 1 => (0, 1) | 2 => c2 | 3 => c3 | _ => c4

def verifyWord6 (c2 c3 c4 l : ℕ × ℕ) (w : ℕ) : Bool :=
  let kind := w % 64
  if Nat.ble kind 5 then
    let i_star := w / 64
    Nat.ble i_star 4 &&
    let ln := line6Arr6 kind
    [0, 1, 2, 3, 4].all fun j ↦ j == i_star || onLineNat6 (getColNat6 c2 c3 c4 j) ln
  else
    let w1 := w / 64
    let b_idx := w1 % 32; let w2 := w1 / 32
    let p_idx := w2 % 8; let w3 := w2 / 8
    let emask := w3 % 8; let w4 := w3 / 8
    let s0 := if w4 % 2 == 0 then 1 else 4
    let c1 := (w4 / 2) + 1
    if !Nat.ble b_idx 19 || !Nat.ble p_idx 5 || !Nat.ble c1 4 then false
    else
      let (i0, i1, k0, k1, k2) := basisPairArr6 b_idx
      let u := getColNat6 c2 c3 c4 i0
      let v := getColNat6 c2 c3 c4 i1
      if onLineNat6 v l then false
      else
        let det := (u.1 * v.2 + (5 - (u.2 * v.1) % 5)) % 5
        if det == 0 then false
        else
          let idet := inv5Nat6 det
          let a00 := (v.2 * idet) % 5
          let a01 := ((5 - v.1 % 5) * idet) % 5
          let a10 := ((5 - u.2 % 5) * idet) % 5
          let a11 := (u.1 * idet) % 5
          let mulA (z : ℕ × ℕ) : ℕ × ℕ :=
            ((a00 * z.1 + a01 * z.2) % 5, (a10 * z.1 + a11 * z.2) % 5)
          let (p0, p1, p2) := perm3Arr6 p_idx
            (mulA (getColNat6 c2 c3 c4 k0))
            (mulA (getColNat6 c2 c3 c4 k1))
            (mulA (getColNat6 c2 c3 c4 k2))
          let e0 := if emask % 2 == 0 then 1 else 4
          let e1 := if (emask / 2) % 2 == 0 then 1 else 4
          let e2 := if (emask / 4) % 2 == 0 then 1 else 4
          let r0 := ((e0 * s0 * p0.1) % 5, (e0 * c1 * p0.2) % 5)
          let r1 := ((e1 * s0 * p1.1) % 5, (e1 * c1 * p1.2) % 5)
          let r2 := ((e2 * s0 * p2.1) % 5, (e2 * c1 * p2.2) % 5)
          if kind == 6 then
            r0.2 == 0 && r1.2 == 0 && r0.1 != 0 && r1.1 != 0 && r2.2 != 0
          else if kind == 7 then
            r0.1 == 0 && r1.1 == 0 && r0.2 != 0 && r1.2 != 0 && r2.1 != 0
          else if kind == 8 then
            r0.1 != 0 && r0.2 != 0 && (r1.1 != 0 || r1.2 != 0) && (r2.1 != 0 || r2.2 != 0) &&
              onLineNat6 r1 r0 && onLineNat6 r2 r0
          else if Nat.ble kind 36 then
            let tgt := known28Arr6 (kind - 9)
            r0.1 == tgt.1.1 && r0.2 == tgt.1.2 && r1.1 == tgt.2.1.1 &&
              r1.2 == tgt.2.1.2 && r2.1 == tgt.2.2.1 && r2.2 == tgt.2.2.2
          else false

def sortedTriples12 : List (ℕ × ℕ × ℕ) :=
  (List.range 12).flatMap fun i2 ↦
    (List.range 12).flatMap fun i3 ↦
      if i3 < i2 then [] else
      (List.range 12).flatMap fun i4 ↦
        if i4 < i3 then [] else [(i2, i3, i4)]

def walkTriples6 : List (ℕ × ℕ × ℕ) → List ℕ → Bool
  | [], [] => true
  | (i2, i3, i4) :: ts, p0 :: p1 :: ps =>
    let c2 := half12Arr6 i2; let c3 := half12Arr6 i3; let c4 := half12Arr6 i4
    verifyWord6 c2 c3 c4 (line6Arr6 0) (p0 % 0x100000) &&
    verifyWord6 c2 c3 c4 (line6Arr6 1) ((p0 / 0x100000) % 0x100000) &&
    verifyWord6 c2 c3 c4 (line6Arr6 2) (p0 / 0x10000000000) &&
    verifyWord6 c2 c3 c4 (line6Arr6 3) (p1 % 0x100000) &&
    verifyWord6 c2 c3 c4 (line6Arr6 4) ((p1 / 0x100000) % 0x100000) &&
    verifyWord6 c2 c3 c4 (line6Arr6 5) (p1 / 0x10000000000) &&
    walkTriples6 ts ps
  | _, _ => false

def s1Packed0 : List ℕ := [
  0x10000100001, 0x10000100001, 0x10000100001, 0x10000100001, 0x70010600007, 0x70000700007, 0x7000c800007, 0x70000700007,
  0x7000c800007, 0x70000700007, 0x7000c800007, 0x70000700007, 0x7000c800007, 0x70000700007, 0x70010600007, 0x70000700007,
  0x7000c800007, 0x70000700007, 0x7000c800007, 0x70000700007, 0x7000c800007, 0x70000700007, 0x7000c800007, 0x70000700007,
  0x10000100001, 0x10000100001, 0x70010600007, 0x70000700007, 0x7000c800007, 0x70000700007, 0x7000c800007, 0x70000700007,
  0x7000c800007, 0x70000700007, 0x7000c800007, 0x70000700007, 0x70010600007, 0x70000700007, 0x7000c800007, 0x70000700007,
  0x7000c800007, 0x70000700007, 0x7000c800007, 0x70000700007, 0x7000c800007, 0x70000700007, 0x18060190701806, 0x18060180601806,
  0xc6423da0dada0da, 0xda0dada0dada0da, 0x111901119c545e, 0x11190111901119, 0xd5119d51190145e, 0xd5119d5119d5119, 0xc20dac20dac20da, 0xde423c20dac20da,
  0x18060190701806, 0x18060180601806, 0x19c641e00019, 0x190001900019, 0x1a4249a0da9a0da, 0x9a0da9a0da9a0da, 0x820da820da820da, 0x2424820da820da,
  0xc4019de41ec4019, 0xc4019c4019c4019, 0x23de0a300023, 0x230002300023, 0x21dc09700021, 0x210002100021, 0x16dc0a000016, 0x160001600016,
  0xd0317d0317c5361, 0xd0317d0317d0317, 0x8231ecc094cc094, 0xcc094cc094cc094, 0x11f0011fd919f, 0x11f0011f0011f, 0xc03149a09e9a09e, 0x9a09e9a09e9a09e,
  0x99199f00009, 0x90000900009, 0xa4891f0000a, 0xa0000a0000a, 0x1ed69990001e, 0x1e0001e0001e, 0x1b56ddbe001b56, 0x1b5601b5601b56,
  0xc4816d00e0c4816, 0xc4816c4816c4816, 0x401d9401d951cd4, 0x401d9401d9401d9, 0xb919a20000b, 0xb0000b0000b, 0x1229c0d79c0d7, 0x9c0d79c0d79c0d7,
  0xc5009c0000c, 0xc0000c0000c, 0x460a4460a4460a4, 0x460a4460a45c414, 0xc401e02999c401e, 0xc401ec401ec401e, 0xc4821d00d7c4821, 0xc4821c4821c4821,
  0x941d9941d95dcd4, 0x941d9941d9941d9, 0x5e0a45e0a45e0a4, 0x5e0a4504145e0a4, 0xc400c5c09cc400c, 0xc400cc400cc400c, 0x900d7900d7900d7, 0xd8122900d7900d7,
  0xc400b499a2c400b, 0xc400bc400bc400b, 0xc4023c60a3c4023, 0xc4023c4023c4023, 0xc0094c0094c0094, 0x9a31ec0094c0094, 0xc400a9091fc400a, 0xc400ac400ac400a,
  0xc40094999fc4009, 0xc4009c4009c4009, 0x8209e8209e8209e, 0xcc3148209e8209e, 0xd811fd811f0119f, 0xd811fd811fd811f, 0x18060190701806, 0x18060180601806,
  0x18ddbd400018, 0x180001800018, 0x811198c0d48c0d4, 0x8c0d48c0d48c0d4, 0x800d4800d4800d4, 0x55119800d4800d4, 0xc4018d1bd4c4018, 0xc4018c4018c4018,
  0x24de0a400024, 0x240002400024, 0xddc09c0000d, 0xd0000d0000d, 0xe411a20000e, 0xe0000e0000e, 0xc99a2c99a2c99a2, 0xc99a2119e2c99a2,
  0x11b591a09e1a09e, 0x1a09e1a09e1a09e, 0x151199f00015, 0x150001500015, 0xc480e991e2c480e, 0xc480ec480ec480e, 0x209e0209e0209e, 0xd5b590209e0209e,
  0xc480dd00dcc480d, 0xc480dc480dc480d, 0xc4024c60a4c4024, 0xc4024c4024c4024, 0x10000100001, 0x10000100001, 0x70010600007, 0x70000700007,
  0x7000c800007, 0x70000700007, 0x7000c800007, 0x70000700007, 0x7000c800007, 0x70000700007, 0x7000c800007, 0x70000700007,
  0x70010600007, 0x70000700007, 0x7000c800007, 0x70000700007, 0x7000c800007, 0x70000700007, 0x7000c800007, 0x70000700007,
  0x7000c800007, 0x70000700007, 0x18060190701806, 0x18060180601806, 0xdd218cc9d4cc9d4, 0xcc9d4cc9d4cc9d4
]
def s1Packed1 : List ℕ := [
  0x111801118dcad4, 0x11180111801118, 0xd5118d511810ad4, 0xd5118d5118d5118, 0x9d4009d4009d4, 0x9218009d4009d4, 0x18060190701806, 0x18060180601806,
  0x4005950ad440059, 0x400594005940059, 0x800198c9d480019, 0x800198001980019, 0x44019409d444019, 0x440194401944019, 0x840599cad484059, 0x840598405984059,
  0x4401e019144401e, 0x4401e4401e4401e, 0x80816d50dd80816, 0x808168081680816, 0x44821dc09d44821, 0x448214482144821, 0x45b56dabdd45b56, 0x45b5645b5645b56,
  0x9c2d89c2d89d498, 0x9c2d89c2d89c2d8, 0x191b0191bcc99b, 0x191b0191b0191b, 0x59c984aad84aad8, 0x4aad84aad84aad8, 0x4400b8a19b4400b, 0x4400b4400b4400b,
  0x4400c950dd4400c, 0x4400c4400c4400c, 0x80023d699880023, 0x800238002380023, 0x45361ddbdd45361, 0x453614536145361, 0x80021d00dd80021, 0x800218002180021,
  0x401d8401d85d458, 0x401d8401d8401d8, 0x800099a29b80009, 0x800098000980009, 0x11a1b11a1bdca9b, 0x11a1b11a1b11a1b, 0x8000a900dd8000a, 0x8000a8000a8000a,
  0x969d8969d8969d8, 0x969d8969d899c58, 0x440230299844023, 0x440234402344023, 0x44016d909d44016, 0x440164401644016, 0x941d8941d899458, 0x941d8941d8941d8,
  0x429d8429d8429d8, 0x429d85dc58429d8, 0x4400a9c0dd4400a, 0x4400a4400a4400a, 0xdda1bdda1b10a9b, 0xdda1bdda1bdda1b, 0x440095629b44009, 0x440094400944009,
  0x8001ecd9148001e, 0x8001e8001e8001e, 0x482d8482d859498, 0x482d8482d8482d8, 0x8000c990dd8000c, 0x8000c8000c8000c, 0x8000b4619b8000b, 0x8000b8000b8000b,
  0x9ead89ead89ead8, 0x9dc989ead89ead8, 0xcd91bcd91b0099b, 0xcd91bcd91bcd91b, 0x18060190701806, 0x18060180601806, 0x400585d21840058, 0x400584005840058,
  0x800188111880018, 0x800188001880018, 0x440185511844018, 0x440184401844018, 0x840588921884058, 0x840588405884058, 0x400648191440064, 0x400644006440064,
  0x8080e8c9db8080e, 0x8080e8080e8080e, 0x4480d50a9b4480d, 0x4480d4480d4480d, 0x44015d629b44015, 0x440154401544015, 0x8002491a1480024, 0x800248002480024,
  0x400550a19b40055, 0x400554005540055, 0x8000d9cadb8000d, 0x8000d8000d8000d, 0x440245da1444024, 0x440244402444024, 0x4400e4099b4400e, 0x4400e4400e4400e,
  0x840644d91484064, 0x840648406484064, 0x400004000040, 0x400004000040, 0x6018c600006, 0x60000600006, 0x6018c600006, 0x60000600006,
  0x6018c600006, 0x60000600006, 0x6018c600006, 0x60000600006, 0x400004000040, 0x400004000040, 0x6018c600006, 0x60000600006,
  0x6018c600006, 0x60000600006, 0x6018c600006, 0x60000600006, 0x6018c600006, 0x60000600006, 0x1a001230001a, 0x1a0001a0001a,
  0x1fd909f0001f, 0x1f0001f0001f, 0x4081f1010a4081f, 0x4081f4081f4081f, 0xd5321d5321c0357, 0xd5321d5321d5321, 0x8060188600806, 0x8060080600806,
  0x12100121dc197, 0x1210012100121, 0xc03549a19e9a19e, 0x9a19e9a19e9a19e, 0x101099989f9989f, 0x9989f9989f9989f, 0x1011610116cc1a0, 0x101161011610116,
  0x8001a001248001a, 0x8001a8001a8001a, 0xc18a2c18a2c18a2, 0xc18a2c18a2d18e2, 0x8001fcc90a8001f, 0x8001f8001f8001f, 0x8060188600806, 0x8060080600806,
  0x918e2918e2918e2, 0x918e20090b918e2, 0x10d990df990df, 0x990df990df990df, 0x510a2510a2510a2, 0x510a2510a21010e, 0x468994689946899, 0x468994689940354,
  0x4001adc1244001a, 0x4001a4001a4001a, 0xc081fd10dfc081f, 0xc081fc081fc081f, 0x8060188600806, 0x8060080600806, 0x568995689956899, 0x568998035456899,
  0x590a2590a2590a2, 0x590a2cc10e590a2, 0x910df910df910df, 0xdc10d910df910df, 0x818e2818e2818e2, 0x818e2818e2dc90b, 0xc001adc123c001a, 0xc001ac001ac001a,
  0x8060188600806, 0x8060080600806, 0xcc116cc116101a0, 0xcc116cc116cc116, 0x8989f8989f8989f, 0xcc1098989f8989f
]
def s1Packed2 : List ℕ := [
  0x4619e4619e4619e, 0x3544619e4619e, 0xdc121dc12100197, 0xdc121dc121dc121, 0x400004000040, 0x400004000040, 0x6018c600006, 0x60000600006,
  0x6018c600006, 0x60000600006, 0x6018c600006, 0x60000600006, 0x6018c600006, 0x60000600006, 0xd6899d6899d6899, 0xd68990011ed6899,
  0x22d90a200022, 0x220002200022, 0x408221010c40822, 0x408224082240822, 0x9b1609b161cbe0, 0x9b1609b1609b16, 0x11b191a19e1a19e, 0x1a19e1a19e1a19e,
  0x98df1989f1989f, 0x1989f1989f1989f, 0x80022cc90c80022, 0x800228002280022, 0xc619ec619ec619e, 0x1b19c619ec619e, 0xc0822d10e2c0822, 0xc0822c0822c0822,
  0xc6899c6899c6899, 0xc6899c6899dc11e, 0x80184700008, 0x80000800008, 0x17dd06100017, 0x170001700017, 0x81a5fdd049dd049, 0xdd049dd049dd049,
  0xd121fd121fc125f, 0xd121fd121fd121f, 0x144611e00014, 0x140001400014, 0x11700117dd161, 0x1170011700117, 0x80184700008, 0x80000800008,
  0x20dd05600020, 0x200002000020, 0x89a1fdd04add04a, 0xdd04add04add04a, 0xd6095d6095d6095, 0xd6095d6095c2b5f, 0xd2093dc050dc050, 0xdc050dc050dc050,
  0x8911cc04fcc04f, 0xcc04fcc04fcc04f, 0x1bcc05b0001b, 0x1b0001b0001b, 0xf0090f0000f, 0xf0000f0000f, 0xa89d5e8565e856, 0x5e8565e8565e856,
  0x100e89300010, 0x100001000010, 0x960d5960d5960d5, 0x960d5960d5c135b, 0x41817c2b2241817, 0x418174181741817, 0xc88cfc88cfc88cf, 0xd6111c88cfc88cf,
  0x4101b5610c4101b, 0x4101b4101b4101b, 0x561955619556195, 0x56195d141b56195, 0x8a99d9a04b9a04b, 0x9a04b9a04b9a04b, 0x4100f9e04f4100f, 0x4100f4100f4100f,
  0x41010dc05241010, 0x410104101041010, 0x1a2951a2951a295, 0xda31f1a2951a295, 0x4ea164ea161a29d, 0x4ea164ea164ea16, 0x11c485100011, 0x110001100011,
  0xc821bc821bc025b, 0xc821bc821bc821b, 0x5a2d55a2d55a2d5, 0xcc31b5a2d55a2d5, 0xc1011c0891c1011, 0xc1011c1011c1011, 0x18060184601806, 0x18060180601806,
  0x8191681916d61dd, 0x819168191681916, 0x58cd84a3d84a3d8, 0x4a3d84a3d84a3d8, 0x5510b8e05b8e05b, 0x8e05b8e05b8e05b, 0x4d9214d921cc15d, 0x4d9214d9214d921,
  0xd6195d6195d6195, 0xd6195c2b1fd6195, 0xa99d5e9565e956, 0x5e9565e9565e956, 0xd588fd588fd588f, 0xd588f10110d588f, 0xdd8911905119051, 0x190511905119051,
  0x80184700008, 0x80000800008, 0x1d998610001d, 0x1d0001d0001d, 0x4a8dd9904c9904c, 0x9904c9904c9904c, 0x23229d8579d857, 0x9d8579d8579d857,
  0x129d05000012, 0x120001200012, 0x4d9174d9171ab62, 0x4d9174d9174d917, 0x80184700008, 0x80000800008, 0xc584dc584dc584d, 0xc584dc584dd18dc,
  0x80017d1a2280017, 0x800178001780017, 0x80014401e480014, 0x800148001480014, 0x800200984c80020, 0x800208002080020, 0x18490184901849, 0x1849018490011c,
  0x984e0984e0984e, 0x984e0984e822e2, 0x80184700008, 0x80000800008, 0xc185cc185cc185c, 0xc185cc185cd688d, 0xd9093d9093d9093, 0xd9093d88d0d9093,
  0x5611556115d2c9b, 0x561155611556115, 0x4e08e4e08e4e08e, 0x4e08e8a91d4e08e, 0x800110205280011, 0x800118001180011, 0x410114885341011, 0x410114101141011,
  0x4604e4604e4604e, 0x4604e4604e5611d, 0xd6089d6089d6089, 0xd1a1cd6089d6089, 0x8001b8a90c8001b, 0x8001b8001b8001b, 0x800104d85180010, 0x800108001080010,
  0x8000f4584f8000f, 0x8000f8000f8000f, 0x9208b9208b9208b, 0x5695d9208b9208b, 0x8a1558a1558a155, 0x8a1558a155da41b, 0x18060184601806, 0x18060180601806,
  0x81909819099abdb, 0x819098190981909, 0x8190e8c0db8c0db, 0x8c0db8c0db8c0db, 0x4d90d4d90d4025d, 0x4d90d4d90d4d90d, 0x468584685846858, 0x468584685855a18,
  0xce08ece08ece08e, 0xce08e81920ce08e, 0xa8500a8500a850, 0xa8500a850cc893, 0x800128d85280012, 0x800128001280012
]
def s1Packed3 : List ℕ := [
  0x8081d8a84a8081d, 0x8081d8081d8081d, 0x18600186001860, 0x186001860de896, 0x160cf160cf160cf, 0x10113160cf160cf, 0x4684b4684b4684b, 0x4684b4684b8929b,
  0x1208b1208b1208b, 0x4d91c1208b1208b, 0x5604d5604d5604d, 0x5604d5604d8db1d, 0x80184700008, 0x80000800008, 0x80184700008, 0x80000800008,
  0xdd055dd055dd055, 0xdd05501a5fdd055, 0x400149c1e440014, 0x400144001440014, 0x80184700008, 0x80000800008, 0x1984e1984e1984e, 0x1984e922e21984e,
  0x118491184911849, 0x11849dc11c11849, 0x400201984c40020, 0x400204002040020, 0xc1817d60a1c1817, 0xc1817c1817c1817, 0xc101bc809bc101b, 0xc101bc101bc101b,
  0x9d0d59d0d59d0d5, 0x9d0d50125b9d0d5, 0xc10101e853c1010, 0xc1010c1010c1010, 0x1a85d1a85d1a85d, 0x1a85d4e8961a85d, 0xc100fdd90fc100f, 0xc100fc100fc100f,
  0x18060184601806, 0x18060180601806, 0x568585685856858, 0x5685845a1856858, 0x9190d9190d8025d, 0x9190d9190d9190d, 0x880db880db880db, 0x5d90e880db880db,
  0x5d9095d90992bdb, 0x5d9095d9095d909, 0x80184700008, 0x80000800008, 0x5d04d5d04d5d04d, 0x5d04d983db5d04d, 0x5584b5584b5584b, 0x5584b8d2db5584b,
  0x4001d9984a4001d, 0x4001d4001d4001d, 0x9191c1a08b1a08b, 0x1a08b1a08b1a08b, 0xcc9131e08f1e08f, 0x1e08f1e08f1e08f, 0x408129e85240812, 0x408124081240812,
  0x118601186011860, 0x11860ce89611860, 0x198501985019850, 0x19850c88d319850, 0xc608ec608ec608e, 0xc608ec608e5d920, 0x80184700008, 0x80000800008,
  0xc00149a11ec0014, 0xc0014c0014c0014, 0xd504ad504ad504a, 0x99a1fd504ad504a, 0xc0020d5056c0020, 0xc0020c0020c0020, 0x80184700008, 0x80000800008,
  0xdc117dc11701161, 0xdc117dc117dc117, 0x18060184601806, 0x18060180601806, 0x91921919211015d, 0x919219192191921, 0x8605b8605b8605b, 0x8910b8605b8605b,
  0x5a3d85a3d85a3d8, 0x48cd85a3d85a3d8, 0x5d9165d9160a1dd, 0x5d9165d9165d916, 0x9191791917dab62, 0x919179191791917, 0xc081296050c0812, 0xc0812c0812c0812,
  0x9204c9204c9204c, 0x5a89d9204c9204c, 0x120511205112051, 0xcd8d11205112051, 0x8d8578d8578d857, 0xa3228d8578d857, 0xc081d8a861c081d, 0xc081dc081dc081d,
  0xc58cfc58cfc58cf, 0xc58cfc58cfcc910, 0x80184700008, 0x80000800008, 0x819568195681956, 0xd69dd8195681956, 0xa1950a1950a195, 0xa1950a195d2b1f,
  0x400004000040, 0x400004000040, 0x6018c600006, 0x60000600006, 0x6018c600006, 0x60000600006, 0x6018c600006, 0x60000600006,
  0x6018c600006, 0x60000600006, 0xd6898d6898d6898, 0xd689880123d6898, 0x11a5bdda9b11a5b, 0x11a5b11a5b11a5b, 0x9010a9010a501dd, 0x9010a9010a9010a,
  0x55321553211cbdd, 0x553215532155321, 0x801248012491a54, 0x801248012480124, 0x60db0e09b0e09b, 0xe09b0e09b0e09b, 0x4c90a4c90a8c19d, 0x4c90a4c90a4c90a,
  0x5c1245c12451a54, 0x5c1245c1245c124, 0xd2a5bd9adbd2a5b, 0xd2a5bd2a5bd2a5b, 0xc6898c6898c6898, 0xc6898c68985c123, 0x80184700008, 0x80000800008,
  0x1cdd04d0001c, 0x1c0001c0001c, 0xd584bd584bd584b, 0xd584b42ae2d584b, 0x1984a1984a1984a, 0x1984a119dc1984a, 0x19600196001960, 0x1960de99601960,
  0x13160d000013, 0x130001300013, 0x818131e85281813, 0x818138181381813, 0x4181c518604181c, 0x4181c4181c4181c, 0x410135985041013, 0x410134101341013,
  0xa88a0a88a0a88a, 0xa88a0a88acd95c, 0x80184700008, 0x80000800008, 0xd8d71986119861, 0x198611986119861, 0x8001c1904c8001c, 0x8001c8001c8001c,
  0xa8a11d8571d857, 0x1d8571d8571d857, 0xc28131d050c2813, 0xc2813c2813c2813, 0xc688bc688bc688b, 0xc688bc688b51a1c, 0x80184700008, 0x80000800008,
  0x19560195601956, 0xdd9e00195601956, 0xc181cd608dc181c, 0xc181cc181cc181c, 0x80184700008, 0x80000800008
]

lemma s1Cert0_ok :
    walkTriples6 (sortedTriples12.take 91) s1Packed0 = true := by decide
lemma s1Cert1_ok :
    walkTriples6 ((sortedTriples12.drop 91).take 91) s1Packed1 = true := by decide
lemma s1Cert2_ok :
    walkTriples6 ((sortedTriples12.drop 182).take 91) s1Packed2 = true := by decide
lemma s1Cert3_ok :
    walkTriples6 (sortedTriples12.drop 273) s1Packed3 = true := by decide

end TruthMines.LonelyRunnerCodimensionFour
