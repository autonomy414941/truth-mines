module

public import TruthMines.Results.RadoBoundedness.ArchimedeanColoring
public import TruthMines.Results.RadoBoundedness.PairDivisibility

/-!
# A finite coefficient-height sieve at eleven colours

For a primitive non-Rado equation `ax + by = cz`, the smallest coefficient
bounds the largest coefficient whenever every eleven-colouring has a solution.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.RadoBoundedness

/-- Upper bound on a weighted coordinate from one three-colour partition. -/
noncomputable def archWeightCap (a c : ℝ) : ℝ :=
  if a < c then Real.sqrt (a * c) else c ^ 2 / a

private theorem weight_cap {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (hne : a ≠ c) :
    ∃ col : ℕ → Fin 3, ∀ x z : ℕ, 0 < x → 0 < z → col x = col z →
      a * (x : ℝ) < c * z → a * x < archWeightCap a c * z := by
  by_cases h : a < c
  · let R := Real.sqrt (a * c) / a
    have hsq := Real.sq_sqrt (mul_nonneg ha.le hc.le)
    have hR : 1 < R := (one_lt_div ha).mpr (by
      apply (Real.lt_sqrt ha.le).mpr
      nlinarith [mul_pos ha (sub_pos.mpr h)])
    have hR2 : a * R ^ 2 = c := by
      dsimp only [R]
      field_simp
      nlinarith
    refine ⟨logCol 3 (by decide) R, fun x z hx hz hcol hlt => ?_⟩
    have hupper : (x : ℝ) < R ^ (3 - 1 : ℕ) * z := by
      apply (mul_lt_mul_iff_right₀ ha).mp
      simpa [← mul_assoc, hR2] using hlt
    have hs := mul_lt_mul_of_pos_left (step_ratio_lt hR hx hz hcol hupper) ha
    simpa [archWeightCap, h, R, ← mul_assoc, mul_div_cancel₀ _ ha.ne'] using hs
  · have hca : c < a := lt_of_le_of_ne (le_of_not_gt h) hne.symm
    let R := a / c
    have hR : 1 < R := (one_lt_div hc).mpr hca
    refine ⟨logCol 3 (by decide) R, fun x z hx hz hcol hlt => ?_⟩
    have hlower : R * (x : ℝ) < z := by
      apply (mul_lt_mul_iff_right₀ hc).mp
      simpa [R, ← mul_assoc, mul_div_cancel₀ _ hc.ne'] using hlt
    have hs := step_ratio_gt hR hz hx hcol.symm hlower
    dsimp only [R] at hs
    norm_num at hs
    field_simp at hs
    simp only [archWeightCap, h, ↓reduceIte]
    field_simp
    linarith

/-- Two three-colour logarithmic partitions exclude a solution when the two
weighted coordinate bounds sum to at most the right-hand coefficient. -/
theorem arch_weight_cap_sum_of_not_avoids_11 {a b c : ℤ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hac : a ≠ c) (hbc : b ≠ c) (hno : ¬ AvoidsThree a b (-c) 11) :
    (c : ℝ) < archWeightCap a c + archWeightCap b c := by
  by_contra! h
  obtain ⟨f, hf⟩ := weight_cap (Int.cast_pos.mpr ha) (Int.cast_pos.mpr hc)
    (by exact_mod_cast hac)
  obtain ⟨g, hg⟩ := weight_cap (Int.cast_pos.mpr hb) (Int.cast_pos.mpr hc)
    (by exact_mod_cast hbc)
  apply hno
  apply avoidsThree_mono (by decide : 9 ≤ 11)
  refine ⟨fun n => finProdFinEquiv (f n, g n), fun x y z hx hy hz hxy hyz heq => ?_⟩
  have hlin : (a : ℝ) * x + b * y = c * z := by
    exact_mod_cast (show a * (x : ℤ) + b * (y : ℤ) = c * (z : ℤ) by linarith)
  have hax : (0 : ℝ) < (a : ℝ) * x := mul_pos (Int.cast_pos.mpr ha) (Nat.cast_pos.mpr hx)
  have hby : (0 : ℝ) < (b : ℝ) * y := mul_pos (Int.cast_pos.mpr hb) (Nat.cast_pos.mpr hy)
  have h1 := hf x z hx hz (congrArg Prod.fst (finProdFinEquiv.injective (hxy.trans hyz)))
    (by linarith)
  have h2 := hg y z hy hz (congrArg Prod.snd (finProdFinEquiv.injective hyz)) (by linarith)
  linarith [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg z)]


/-- When the two large coefficients nearly cancel, the pair-product bound
gives the height exponent by squaring and cancelling the common height power. -/
private theorem near_height {H m s D T : ℝ} (hH : 0 < H) (_hm : 0 < m) (hs : 0 < s)
    (hD : 0 ≤ D) (hT : 0 ≤ T) (hcomp : H ≤ 4 * m)
    (hd : D ≤ 2 * Real.sqrt (s * H)) (ht : T ≤ 2 * Real.sqrt (s * H))
    (hpair : (m * H) ^ 20 ≤ s ^ 20 * T ^ 32 * D ^ 15) :
    H ^ 11 ≤ 40 ^ 11 * s ^ 29 := by
  let B := 2 * Real.sqrt (s * H)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hp : (H ^ 2) ^ 20 ≤ 4 ^ 20 * (s ^ 20 * B ^ 47) := calc
    (H ^ 2) ^ 20 ≤ (4 * m * H) ^ 20 := by
      gcongr
      nlinarith [mul_le_mul_of_nonneg_right hcomp hH.le]
    _ = 4 ^ 20 * (m * H) ^ 20 := by ring
    _ ≤ 4 ^ 20 * (s ^ 20 * T ^ 32 * D ^ 15) := by gcongr
    _ ≤ 4 ^ 20 * (s ^ 20 * B ^ 32 * B ^ 15) := by gcongr
    _ = _ := by ring
  have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ (H ^ 2) ^ 20) hp 2
  have hB2 : B ^ 2 = 4 * (s * H) := by
    dsimp only [B]
    nlinarith [Real.sq_sqrt (mul_nonneg hs.le hH.le)]
  have hrew : (4 ^ 20 * (s ^ 20 * B ^ 47)) ^ 2 =
      (2 : ℝ) ^ 174 * s ^ 87 * H ^ 47 := calc
    _ = 4 ^ 40 * s ^ 40 * (B ^ 2) ^ 47 := by ring
    _ = _ := by rw [hB2]; ring
  rw [hrew] at hpow
  have hc : H ^ 33 ≤ (2 : ℝ) ^ 174 * s ^ 87 := by
    apply (mul_le_mul_iff_left₀ (pow_pos hH 47)).mp
    convert hpow using 1; ring
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).mp
  calc (H ^ 11) ^ 3 = H ^ 33 := by ring
    _ ≤ (2 : ℝ) ^ 174 * s ^ 87 := hc
    _ ≤ (40 : ℝ) ^ 33 * s ^ 87 := by gcongr; norm_num
    _ = _ := by ring

private theorem sqrt_amgm {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    2 * Real.sqrt (x * y) ≤ x + y := by
  rw [Real.sqrt_mul hx]
  nlinarith [sq_nonneg (Real.sqrt x - Real.sqrt y), Real.sq_sqrt hx, Real.sq_sqrt hy]

/-- The real and integral separation conditions split the normalized triples
into a quadratic-height region and a near-cancellation region. -/
private theorem height_from_caps {a b c : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (hc : 1 ≤ c)
    (hac : a ≠ c) (hbc : b ≠ c) (hgap : a < c → 1 ≤ c - a) (hgap' : c < a → 1 ≤ a - c)
    (hcap : c < archWeightCap a c + archWeightCap b c)
    (hpair : (b * c) ^ 20 ≤ a ^ 20 * |a + b - c| ^ 32 * |b - c| ^ 15) :
    (max b c) ^ 11 ≤ 40 ^ 11 * (min a c) ^ 29 := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hc0 : 0 < c := by linarith
  have coarse {H s : ℝ} (hH : 0 ≤ H) (hs : 1 ≤ s) (hle : H ≤ 40 * s ^ 2) :
      H ^ 11 ≤ 40 ^ 11 * s ^ 29 := calc
    H ^ 11 ≤ (40 * s ^ 2) ^ 11 := by gcongr
    _ = 40 ^ 11 * s ^ 22 := by ring
    _ ≤ _ := by gcongr; decide
  rcases lt_or_gt_of_ne hac with h | h
  · rw [min_eq_left h.le]
    have hsac := Real.sq_sqrt (mul_nonneg ha0.le hc0.le)
    have hasqrt : a ≤ Real.sqrt (a * c) := (Real.le_sqrt ha0.le (by positivity)).mpr (by
      nlinarith [mul_nonneg ha0.le (sub_nonneg.mpr h.le)])
    rcases lt_or_gt_of_ne hbc with hbc | hbc
    · rw [max_eq_right hbc.le]
      simp only [archWeightCap, h, hbc, ↓reduceIte] at hcap
      have hsbc := Real.sq_sqrt (mul_nonneg hb0.le hc0.le)
      have hsle : Real.sqrt (a * c) ≤ Real.sqrt (b * c) := by gcongr
      have hcomp : c ≤ 4 * b := by
        have hpos : 0 < 2 * Real.sqrt (b * c) - c := by linarith
        have hplus : 0 < 2 * Real.sqrt (b * c) + c := by positivity
        apply (mul_le_mul_iff_left₀ hc0).mp
        nlinarith [mul_pos hpos hplus]
      have hd : c - b ≤ 2 * Real.sqrt (a * c) := by linarith [sqrt_amgm hb0.le hc0.le]
      apply near_height hc0 hb0 ha0 (abs_nonneg (b - c)) (abs_nonneg (a + b - c)) hcomp
      · rw [abs_of_nonpos (by linarith)]
        linarith
      · rw [abs_le]
        constructor <;> linarith
      · exact hpair
    · rw [max_eq_left hbc.le]
      simp only [archWeightCap, h, not_lt.mpr hbc.le, ↓reduceIte] at hcap
      have hp := mul_lt_mul_of_pos_right hcap hb0
      rw [add_mul, div_mul_cancel₀ _ hb0.ne'] at hp
      by_cases hnear : 4 * a < c
      · have hhalf : 2 * Real.sqrt (a * c) < c := by
          nlinarith [mul_pos hc0 (sub_pos.mpr hnear), Real.sqrt_nonneg (a * c)]
        have hcomp : b < 2 * c := by
          nlinarith [mul_lt_mul_of_pos_right hhalf hb0]
        have hsab := Real.sq_sqrt (mul_nonneg ha0.le hb0.le)
        have haSmall : 2 * a ≤ Real.sqrt (a * b) := (Real.le_sqrt (by linarith)
          (by positivity)).mpr (by nlinarith [mul_pos ha0 (show 0 < b - 4 * a by linarith)])
        have hroot : 2 * b * Real.sqrt (a * c) ≤ 3 * c * Real.sqrt (a * b) := by
          apply (sq_le_sq₀ (by positivity) (by positivity)).mp
          calc (2 * b * Real.sqrt (a * c)) ^ 2 = 4 * b * (b * (a * c)) := by
                rw [mul_pow, hsac]; ring
            _ ≤ 9 * c * (b * (a * c)) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
            _ = (3 * c * Real.sqrt (a * b)) ^ 2 := by rw [mul_pow, hsab]; ring
        have hd : 2 * (b - c) ≤ 3 * Real.sqrt (a * b) := by
          apply (mul_le_mul_iff_right₀ hc0).mp
          linarith
        apply near_height hb0 hc0 ha0 (abs_nonneg (b-c)) (abs_nonneg (a+b-c)) (by linarith)
        · rw [abs_of_nonneg (by linarith)]
          linarith [Real.sqrt_nonneg (a*b)]
        · rw [abs_of_nonneg (by linarith)]
          linarith
        · simpa [mul_comm c b] using hpair
      · apply coarse hb0.le ha
        have hamgm := mul_le_mul_of_nonneg_right (sqrt_amgm ha0.le hc0.le) hb0.le
        have hsep := mul_le_mul_of_nonneg_right (hgap h) hb0.le
        have hcub : c ^ 2 ≤ (4 * a) ^ 2 := by gcongr; linarith
        nlinarith
  · have hcb := h.trans_le hab
    rw [max_eq_left hcb.le, min_eq_right h.le]
    simp only [archWeightCap, not_lt.mpr h.le, not_lt.mpr hcb.le, ↓reduceIte] at hcap
    field_simp at hcap
    have hl : a < 2 * c := by
      nlinarith [mul_le_mul_of_nonneg_left hab (sq_nonneg c),
        mul_pos hb0 hc0]
    apply coarse hb0.le hc
    have hsep := mul_le_mul_of_nonneg_right (hgap' h) hb0.le
    have ham : a * c < 2 * c ^ 2 := by nlinarith [mul_lt_mul_of_pos_right hl hc0]
    nlinarith [mul_le_mul_of_nonneg_right hsep hc0.le, mul_lt_mul_of_pos_right ham hc0]


/-- In a primitive, non-Rado `ax + by = cz` with `0 < a ≤ b` and `0 < c`,
absence of an avoiding eleven-colouring forces `max(b,c) ≤ 40 min(a,c)^(29/11)`. -/
theorem coefficient_height_of_not_avoids_11 {a b c : ℤ}
    (ha : 0 < a) (hab : a ≤ b) (hc : 0 < c) (hNR : NonRadoThree a b (-c))
    (hgcd : Nat.gcd (Nat.gcd a.natAbs b.natAbs) c.natAbs = 1)
    (hno : ¬ AvoidsThree a b (-c) 11) :
    (max b c) ^ 11 ≤ 40 ^ 11 * (min a c) ^ 29 := by
  have hac : a ≠ c := by have := hNR.h₁₃; omega
  have hbc : b ≠ c := by have := hNR.h₂₃; omega
  have hcap := arch_weight_cap_sum_of_not_avoids_11 ha (ha.trans_le hab) hc hac hbc hno
  have hNR' := nonRadoThree_swap₂₃ (nonRadoThree_swap₁₂ hNR)
  have hgcd' : Nat.gcd (Nat.gcd b.natAbs (-c).natAbs) a.natAbs = 1 := by
    simpa [Nat.gcd_comm, Nat.gcd_left_comm, Nat.gcd_assoc] using hgcd
  have hd := pair_dvd_of_not_avoids_11 hNR' hgcd' (fun h =>
    hno (avoidsThree_swap₁₂ (avoidsThree_swap₂₃ h)))
  have hp : 0 < a.natAbs ^ 20 * (b + -c + a).natAbs ^ 32 * (b + -c).natAbs ^ 15 := by
    have h1 := Int.natAbs_pos.mpr hNR'.h₃
    have h2 := Int.natAbs_pos.mpr hNR'.h₁₂₃
    have h3 := Int.natAbs_pos.mpr hNR'.h₁₂
    positivity
  have hpair := Nat.le_of_dvd hp hd
  have hpair' := (Nat.cast_le (α := ℝ)).mpr hpair
  simp only [Nat.cast_pow, Nat.cast_mul, Nat.cast_natAbs, Int.cast_abs, Int.cast_add,
    Int.cast_neg, abs_neg, abs_of_pos (Int.cast_pos.mpr ha),
    abs_of_pos (Int.cast_pos.mpr (ha.trans_le hab)), abs_of_pos (Int.cast_pos.mpr hc)] at hpair'
  rw [show (b : ℝ) + -c + a = a + b - c by ring] at hpair'
  have hh := height_from_caps (a := (a : ℝ)) (b := (b : ℝ)) (c := (c : ℝ))
    (by exact_mod_cast (show 1 ≤ a by omega)) (by exact_mod_cast hab)
    (by exact_mod_cast (show 1 ≤ c by omega)) (by exact_mod_cast hac) (by exact_mod_cast hbc)
    (by exact_mod_cast (show a < c → 1 ≤ c - a by omega))
    (by exact_mod_cast (show c < a → 1 ≤ a - c by omega)) hcap (by simpa [sub_eq_add_neg] using hpair')
  exact_mod_cast hh

end TruthMines.RadoBoundedness
