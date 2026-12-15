import TruthMines.RealGrothendieckConstant.InnerWaveHermiteGaussSoundness

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 200000
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 20000

open scoped BigOperators Real
open MeasureTheory ProbabilityTheory

namespace TruthMines.RealGrothendieckConstant

noncomputable section

/-! ## 4. Biased Periodic Laurent Polynomials and Inner Wave Seed Soundness -/

/-- Signed integer coefficient at limb `idx` of a `+ 2^158`-biased `160`-bit word `u`. -/
def biasedLimbInner (u idx : ℕ) : ℤ :=
  (natLimb 160 u idx : ℤ) - (2 ^ 158 : ℤ)

/-- Complex `16π`-periodic Laurent evaluation of a `(2*m + 1)`-limb `+ 2^158`-biased `160`-bit
polynomial `u` scaled by `2^64`. -/
def evalLaurentInnerC (m u : ℕ) (y : ℝ) : ℂ :=
  ∑ idx ∈ Finset.range (2 * m + 1),
    ((biasedLimbInner u idx : ℝ) / (2 : ℝ) ^ 64 : ℂ) *
      Complex.exp (((((idx : ℤ) - (m : ℤ) : ℤ) : ℝ) / 8 * y : ℝ) * Complex.I)

/-- Unbiased `160`-bit two's-complement conversion: `u = (polyTwos + bias) &&& mask`. -/
def unbiasTwosInner (m polyTwos : ℕ) : ℕ :=
  (polyTwos + repLimbMaskStrict (2 * m + 1) 160 (1 <<< 158)) &&& ((1 <<< ((2 * m + 1) * 160)) - 1)

lemma norm_evalLaurentInnerC_le (m u : ℕ) (y : ℝ) :
    ‖evalLaurentInnerC m u y‖ ≤
      ∑ idx ∈ Finset.range (2 * m + 1), |(biasedLimbInner u idx : ℝ)| / (2 : ℝ) ^ 64 := by
  unfold evalLaurentInnerC
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun idx _ => ?_)
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_div, Complex.norm_real,
    Real.norm_eq_abs, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]

lemma evalLaurentInnerC_eq_evalExp (m u : ℕ) (y : ℝ) :
    evalLaurentInnerC m u y =
      evalExp16Pi
        (fun k : ℤ =>
          if -(m : ℤ) ≤ k ∧ k ≤ (m : ℤ) then
            (biasedLimbInner u (k + (m : ℤ)).toNat : ℝ) / (2 : ℝ) ^ 64
          else 0)
        m y := by
  unfold evalLaurentInnerC evalExp16Pi
  refine Finset.sum_bij (fun (idx : ℕ) _ => (idx : ℤ) - (m : ℤ))
    (fun idx hidx => by
      rw [Finset.mem_range] at hidx
      rw [Finset.mem_Icc]; omega_safe)
    (fun a _ b _ hab => by omega_safe)
    (fun k hk => by
      rw [Finset.mem_Icc] at hk
      refine ⟨(k + (m : ℤ)).toNat, ?_, ?_⟩
      · rw [Finset.mem_range]; omega_safe
      · omega_safe)
    (fun idx hidx => by
      rw [Finset.mem_range] at hidx
      have hcond : -(m : ℤ) ≤ (idx : ℤ) - (m : ℤ) ∧ (idx : ℤ) - (m : ℤ) ≤ (m : ℤ) := by omega_safe
      have hnat : ((idx : ℤ) - (m : ℤ) + (m : ℤ)).toNat = idx := by omega_safe
      simp only [hcond, and_self, ↓reduceIte, hnat]
      congr 2; push_cast; ring)

lemma measurable_evalLaurentInnerC (m u : ℕ) : Measurable (evalLaurentInnerC m u) := by
  have heq : evalLaurentInnerC m u =
      evalExp16Pi
        (fun k : ℤ =>
          if -(m : ℤ) ≤ k ∧ k ≤ (m : ℤ) then
            (biasedLimbInner u (k + (m : ℤ)).toNat : ℝ) / (2 : ℝ) ^ 64
          else 0) m := by
    ext y; exact evalLaurentInnerC_eq_evalExp m u y
  rw [heq]
  exact measurable_evalExp16Pi _ m

lemma hermiteComplexCoeff_evalLaurentInnerC (m u k : ℕ) :
    hermiteComplexCoeff (evalLaurentInnerC m u) k =
      (Complex.I ^ k) *
        ((∑ idx ∈ Finset.range (2 * m + 1),
          ((biasedLimbInner u idx : ℝ) / (2 : ℝ) ^ 64) *
            hermiteGaussMode ((((idx : ℤ) - (m : ℤ) : ℤ) : ℝ) / 8) k : ℝ) : ℂ) := by
  have heq : evalLaurentInnerC m u =
      evalExp16Pi
        (fun q : ℤ =>
          if -(m : ℤ) ≤ q ∧ q ≤ (m : ℤ) then
            (biasedLimbInner u (q + (m : ℤ)).toNat : ℝ) / (2 : ℝ) ^ 64
          else 0) m := by
    ext y; exact evalLaurentInnerC_eq_evalExp m u y
  rw [heq, hermiteComplexCoeff_evalExp16Pi]
  congr 2
  refine Finset.sum_bij (fun (q : ℤ) _ => (q + (m : ℤ)).toNat)
    (fun q hq => by rw [Finset.mem_Icc] at hq; rw [Finset.mem_range]; omega_safe)
    (fun a ha b hb hab => by rw [Finset.mem_Icc] at ha hb; omega_safe)
    (fun idx hidx => by
      rw [Finset.mem_range] at hidx
      refine ⟨(idx : ℤ) - (m : ℤ), ?_, by omega_safe⟩
      rw [Finset.mem_Icc]; omega_safe)
    (fun q hq => by
      rw [Finset.mem_Icc] at hq
      have hcond : -(m : ℤ) ≤ q ∧ q ≤ (m : ℤ) := hq
      have hsub : (((q + (m : ℤ)).toNat : ℤ) - (m : ℤ)) = q := by omega_safe
      simp only [hcond, and_self, ↓reduceIte, hsub])

lemma evalLaurentInnerC_sym_odd {m u : ℕ}
    (hsym : ∀ n ≤ m, biasedLimbInner u (m - n) = -biasedLimbInner u (m + n)) (y : ℝ) :
    evalLaurentInnerC m u y =
      Complex.I *
        ((∑ n ∈ Finset.Icc 1 m,
          (2 * (biasedLimbInner u (m + n) : ℝ) / (2 : ℝ) ^ 64) *
            Real.sin ((n : ℝ) * (y / 8)) : ℝ) : ℂ) := by
  unfold evalLaurentInnerC
  have hmid : biasedLimbInner u m = 0 := by
    have h := hsym 0 (Nat.zero_le m)
    simp only [Nat.sub_zero, Nat.add_zero] at h
    omega_safe
  have hsplit : Finset.range (2 * m + 1) =
      insert m ((Finset.Icc 1 m).image (fun n => m - n) ∪
        (Finset.Icc 1 m).image (fun n => m + n)) := by
    ext idx
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
      Finset.mem_Icc]
    constructor
    · intro hidx
      rcases lt_trichotomy idx m with hlt | rfl | hgt
      · exact Or.inr (Or.inl ⟨m - idx, ⟨by omega_safe, by omega_safe⟩, by omega_safe⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨idx - m, ⟨by omega_safe, by omega_safe⟩, by omega_safe⟩)
    · rintro (rfl | ⟨n, ⟨_, _⟩, rfl⟩ | ⟨n, ⟨_, _⟩, rfl⟩) <;> omega_safe
  rw [hsplit, Finset.sum_insert]
  · have hdisj : Disjoint ((Finset.Icc 1 m).image (fun n => m - n))
        ((Finset.Icc 1 m).image (fun n => m + n)) := by
      rw [Finset.disjoint_left]
      rintro _ h1 h2
      rcases Finset.mem_image.mp h1 with ⟨n1, hn1, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨n2, hn2, heq⟩
      rw [Finset.mem_Icc] at hn1 hn2
      omega_safe
    rw [Finset.sum_union hdisj, Finset.sum_image, Finset.sum_image]
    · rw [hmid, Int.cast_zero, Complex.ofReal_zero, zero_div, zero_mul, zero_add,
        ← Finset.sum_add_distrib, Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [Finset.mem_Icc] at hn
      rw [hsym n hn.2]
      have hm_sub : (((((m - n : ℕ) : ℤ) - (m : ℤ) : ℤ) : ℝ) / 8 * y) = -((n : ℝ) * (y / 8)) := by
        rw [Nat.cast_sub hn.2]; push_cast; ring
      have hm_add : (((((m + n : ℕ) : ℤ) - (m : ℤ) : ℤ) : ℝ) / 8 * y) = (n : ℝ) * (y / 8) := by
        push_cast; ring
      rw [hm_sub, hm_add]
      have hsin : Complex.exp (((n : ℝ) * (y / 8) : ℝ) * Complex.I) -
          Complex.exp ((-((n : ℝ) * (y / 8)) : ℝ) * Complex.I) =
          Complex.I * ((2 * Real.sin ((n : ℝ) * (y / 8)) : ℝ) : ℂ) := by
        rw [Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
        push_cast; ring
      have hmul := congrArg (((biasedLimbInner u (m + n) : ℝ) / (2 : ℝ) ^ 64 : ℂ) * ·) hsin
      push_cast at hmul ⊢
      linear_combination hmul
    · intro a ha b hb hab; dsimp only at hab; rw [Finset.mem_coe, Finset.mem_Icc] at ha hb; omega_safe
    · intro a ha b hb hab; dsimp only at hab; rw [Finset.mem_coe, Finset.mem_Icc] at ha hb; omega_safe
  · simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc]
    rintro (⟨n, hn, h⟩ | ⟨n, hn, h⟩) <;> omega_safe

lemma roundDivBiasedInner_sound (uLimb denom : ℕ) (hdenom : 0 < denom) (hu : uLimb < 2 ^ 159) :
    let res := roundDivBiased160 uLimb denom
    res.1 < 2 ^ 159 ∧
      ((res.1 : ℤ) - (2 ^ 158 : ℤ)) * (denom : ℤ) - ((uLimb : ℤ) - (2 ^ 158 : ℤ)) ≤ (res.2 : ℤ) ∧
      ((uLimb : ℤ) - (2 ^ 158 : ℤ)) - ((res.1 : ℤ) - (2 ^ 158 : ℤ)) * (denom : ℤ) ≤ (res.2 : ℤ) ∧
      res.2 ≤ denom / 2 := by
  have hhalf_lt : denom / 2 < denom := Nat.div_lt_self hdenom (by decide)
  have herr_half : ∀ a q : ℕ, q * denom ≤ a + denom / 2 → a + denom / 2 < q * denom + denom →
      a - q * denom ≤ denom / 2 ∧ q * denom - a ≤ denom / 2 := by
    intro a q h1 h2
    generalize q * denom = p at h1 h2 ⊢
    have h3 := Nat.div_add_mod denom 2
    have h4 := Nat.mod_lt denom (by decide : 0 < 2)
    exact ⟨Nat.sub_le_iff_le_add.mpr (by omega), Nat.sub_le_iff_le_add.mpr (by omega)⟩
  have hq_le_helper : ∀ m : ℕ, (m + denom / 2) / denom ≤ m := by
    intro m
    have hlt_mul : m + denom / 2 < (m + 1) * denom := by
      rw [Nat.add_one_mul]
      have hm_le : m ≤ m * denom := Nat.le_mul_of_pos_right m hdenom
      omega_safe
    exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hdenom).mpr hlt_mul)
  dsimp only
  unfold roundDivBiased160
  simp only [Nat.shiftLeft_eq, one_mul, withStrictNat_eq]
  by_cases hge : uLimb ≥ 2 ^ 158
  · rw [if_pos hge]
    dsimp only
    set mag := uLimb - 2 ^ 158
    set qMag := (mag + denom / 2) / denom
    have hq_le : qMag ≤ mag := hq_le_helper mag
    have h1 : 2 ^ 158 + qMag < 2 ^ 159 := by
      have h159 : (2 : ℕ) ^ 159 = 2 ^ 158 + 2 ^ 158 := by norm_num
      omega_safe
    have hdiv : qMag * denom ≤ mag + denom / 2 := Nat.div_mul_le_self _ denom
    have hlt : mag + denom / 2 < qMag * denom + denom := by
      have h1 := Nat.lt_mul_div_succ (mag + denom / 2) hdenom
      have h2 : denom * ((mag + denom / 2) / denom + 1) = qMag * denom + denom := by
        dsimp only [qMag]; ring
      rwa [h2] at h1
    have hcast : ((2 ^ 158 + qMag : ℕ) : ℤ) - (2 ^ 158 : ℤ) = (qMag : ℤ) := by push_cast; ring
    have hmcast : ((uLimb : ℤ) - (2 ^ 158 : ℤ)) = (mag : ℤ) := by
      dsimp only [mag]; rw [Nat.cast_sub hge]; push_cast; rfl
    by_cases hqm : mag ≥ qMag * denom
    · rw [if_pos hqm]
      refine ⟨h1, ?_, ?_, (herr_half mag qMag hdiv hlt).1⟩
      · rw [hcast, hmcast]
        have : (qMag : ℤ) * (denom : ℤ) ≤ (mag : ℤ) := by exact_mod_cast hqm
        have : (0 : ℤ) ≤ ((mag - qMag * denom : ℕ) : ℤ) := Nat.cast_nonneg _
        linarith
      · rw [hcast, hmcast, Nat.cast_sub hqm]; push_cast; exact le_rfl
    · rw [if_neg hqm]
      have hqm_le : mag ≤ qMag * denom := Nat.le_of_not_ge hqm
      refine ⟨h1, ?_, ?_, (herr_half mag qMag hdiv hlt).2⟩
      · rw [hcast, hmcast, Nat.cast_sub hqm_le]; push_cast; exact le_rfl
      · rw [hcast, hmcast]
        have : (mag : ℤ) ≤ (qMag : ℤ) * (denom : ℤ) := by exact_mod_cast hqm_le
        have : (0 : ℤ) ≤ ((qMag * denom - mag : ℕ) : ℤ) := Nat.cast_nonneg _
        linarith
  · rw [if_neg hge]
    dsimp only
    have hle158 : uLimb ≤ 2 ^ 158 := Nat.le_of_not_ge hge
    set mag := 2 ^ 158 - uLimb
    set qMag := (mag + denom / 2) / denom
    have hq_le : qMag ≤ mag := hq_le_helper mag
    have hq_le158 : qMag ≤ 2 ^ 158 := le_trans hq_le (Nat.sub_le _ _)
    have h1 : 2 ^ 158 - qMag < 2 ^ 159 :=
      lt_of_le_of_lt (Nat.sub_le _ _) (by norm_num)
    have hdiv : qMag * denom ≤ mag + denom / 2 := Nat.div_mul_le_self _ denom
    have hlt : mag + denom / 2 < qMag * denom + denom := by
      have h1 := Nat.lt_mul_div_succ (mag + denom / 2) hdenom
      have h2 : denom * ((mag + denom / 2) / denom + 1) = qMag * denom + denom := by
        dsimp only [qMag]; ring
      rwa [h2] at h1
    have hcast : ((2 ^ 158 - qMag : ℕ) : ℤ) - (2 ^ 158 : ℤ) = -(qMag : ℤ) := by
      rw [Nat.cast_sub hq_le158]; push_cast; ring
    have hmcast : ((uLimb : ℤ) - (2 ^ 158 : ℤ)) = -(mag : ℤ) := by
      have : (mag : ℤ) = (2 ^ 158 : ℤ) - (uLimb : ℤ) := by
        dsimp only [mag]; rw [Nat.cast_sub hle158]; push_cast; rfl
      linarith
    by_cases hqm : mag ≥ qMag * denom
    · rw [if_pos hqm]
      refine ⟨h1, ?_, ?_, (herr_half mag qMag hdiv hlt).1⟩
      · rw [hcast, hmcast, Nat.cast_sub hqm]; push_cast; linarith
      · rw [hcast, hmcast]
        have : (qMag : ℤ) * (denom : ℤ) ≤ (mag : ℤ) := by exact_mod_cast hqm
        have : (0 : ℤ) ≤ ((mag - qMag * denom : ℕ) : ℤ) := Nat.cast_nonneg _
        linarith
    · rw [if_neg hqm]
      have hqm_le : mag ≤ qMag * denom := Nat.le_of_not_ge hqm
      refine ⟨h1, ?_, ?_, (herr_half mag qMag hdiv hlt).2⟩
      · rw [hcast, hmcast]
        have : (mag : ℤ) ≤ (qMag : ℤ) * (denom : ℤ) := by exact_mod_cast hqm_le
        have : (0 : ℤ) ≤ ((qMag * denom - mag : ℕ) : ℤ) := Nat.cast_nonneg _
        linarith
      · rw [hcast, hmcast, Nat.cast_sub hqm_le]; push_cast; linarith

lemma roundWindowInner_sound (denom : ℕ) (hdenom : 0 < denom) :
    ∀ (d count u : ℕ), count ≤ 2 ^ d →
      (∀ i < count, natLimb 160 u i < 2 ^ 159) →
      let res := roundWindow160 denom ((1 <<< 160) - 1) d count u
      res.1 < 2 ^ (count * 160) ∧
      (∀ i < count, natLimb 160 res.1 i < 2 ^ 159) ∧
      (∀ i < count,
        (roundDivBiased160 (natLimb 160 u i) denom).1 = natLimb 160 res.1 i) ∧
      res.2 = ∑ i ∈ Finset.range count, (roundDivBiased160 (natLimb 160 u i) denom).2 := by
  have hm160 : (1 <<< 160) - 1 = 2 ^ 160 - 1 := by rw [Nat.shiftLeft_eq, one_mul]
  intro d
  induction d with
  | zero =>
      intro count u hcnt hlimbs
      dsimp only
      rcases count with _ | _ | count
      · simp [roundWindow160]
      · simp only [roundWindow160]
        have hu0 : u &&& ((1 <<< 160) - 1) = natLimb 160 u 0 := by
          rw [hm160, nat_and_two_pow_sub_one]; simp [natLimb]
        rw [hu0]
        have hrb := roundDivBiasedInner_sound (natLimb 160 u 0) denom hdenom (hlimbs 0 (by decide))
        dsimp only at hrb
        have hlt160 : (roundDivBiased160 (natLimb 160 u 0) denom).1 < 2 ^ (1 * 160) := by
          rw [one_mul]; exact lt_trans hrb.1 (by norm_num)
        refine ⟨hlt160, ?_, ?_, by simp [Finset.range_one]⟩
        · intro i hi
          rcases Nat.lt_one_iff.mp hi with rfl
          rw [natLimb, Nat.zero_mul, pow_zero, Nat.div_one,
              Nat.mod_eq_of_lt (by simpa [one_mul] using hlt160)]
          exact hrb.1
        · intro i hi
          rcases Nat.lt_one_iff.mp hi with rfl
          conv_rhs =>
            rw [natLimb, Nat.zero_mul, pow_zero, Nat.div_one,
                Nat.mod_eq_of_lt (by simpa [one_mul] using hlt160)]
      · omega_safe
  | succ d ih =>
      intro count u hcnt hlimbs
      dsimp only
      rcases count with _ | c
      · simp [roundWindow160]
      · simp only [roundWindow160]
        generalize hc_eq : c + 1 = count at hcnt hlimbs ⊢
        have hsh : (1 <<< d) = 2 ^ d := by rw [Nat.shiftLeft_eq, one_mul]
        by_cases hle : count ≤ 2 ^ d
        · rw [hsh, if_pos hle]
          exact ih count u hle hlimbs
        · have hgt : 2 ^ d < count := Nat.lt_of_not_le hle
          rw [hsh, if_neg hle]
          simp only [withStrictNat_eq]
          set half := 2 ^ d
          set halfBits := half * 160
          have hhb_mask : (1 <<< halfBits) - 1 = 2 ^ halfBits - 1 := by
            rw [Nat.shiftLeft_eq, one_mul]
          set uLo := u &&& ((1 <<< halfBits) - 1)
          set uHi := u >>> halfBits
          have huLo_eq : ∀ i < half, natLimb 160 uLo i = natLimb 160 u i := by
            intro i hi
            dsimp only [uLo, natLimb]
            rw [hhb_mask, nat_and_two_pow_sub_one]
            have hdvd : 2 ^ (i * 160 + 160) ∣ 2 ^ halfBits := by
              refine Nat.pow_dvd_pow 2 ?_; dsimp only [halfBits]; omega_safe
            rw [nat_div_mod_eq_mod_mul_div, ← pow_add, Nat.mod_mod_of_dvd _ hdvd,
              pow_add, ← nat_div_mod_eq_mod_mul_div]
          have huHi_eq : ∀ i, natLimb 160 uHi i = natLimb 160 u (half + i) := by
            intro i
            dsimp only [uHi, natLimb, halfBits]
            rw [nat_shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add]
            congr 2; ring
          have hlo_limbs : ∀ i < half, natLimb 160 uLo i < 2 ^ 159 := by
            intro i hi; rw [huLo_eq i hi]; exact hlimbs i (lt_trans hi hgt)
          have hhi_limbs : ∀ i < count - half, natLimb 160 uHi i < 2 ^ 159 := by
            intro i hi; rw [huHi_eq i]; exact hlimbs (half + i) (by omega_safe)
          have ihLo := ih half uLo le_rfl hlo_limbs
          dsimp only at ihLo
          rcases ihLo with ⟨hlo_lt, hlo_l, hlo_eq, hlo_rem⟩
          have ihHi := ih (count - half) uHi (by rw [pow_succ] at hcnt; omega_safe) hhi_limbs
          dsimp only at ihHi
          rcases ihHi with ⟨hhi_lt, hhi_l, hhi_eq, hhi_rem⟩
          set resLo := roundWindow160 denom ((1 <<< 160) - 1) d half uLo
          set resHi := roundWindow160 denom ((1 <<< 160) - 1) d (count - half) uHi
          rcases hresLo : resLo with ⟨outLo, errLo⟩
          rcases hresHi : resHi with ⟨outHi, errHi⟩
          rw [hresLo] at hlo_lt hlo_l hlo_eq hlo_rem
          rw [hresHi] at hhi_lt hhi_l hhi_eq hhi_rem
          dsimp only at hlo_lt hlo_l hlo_eq hlo_rem hhi_lt hhi_l hhi_eq hhi_rem ⊢
          have hmerged_lt : outLo + (outHi <<< halfBits) < 2 ^ (count * 160) := by
            rw [Nat.shiftLeft_eq]
            have hc : count * 160 = halfBits + (count - half) * 160 := by
              dsimp only [halfBits]; rw [← Nat.add_mul]; congr 1; omega_safe
            rw [hc, pow_add]
            nlinarith [hlo_lt, hhi_lt]
          have hmerged_limb : ∀ i < count,
              natLimb 160 (outLo + (outHi <<< halfBits)) i =
                if i < half then natLimb 160 outLo i else natLimb 160 outHi (i - half) := by
            intro i hi
            rw [Nat.shiftLeft_eq]
            by_cases hih : i < half
            · simp only [hih, ↓reduceIte]
              dsimp only [natLimb]
              have hhb : 2 ^ halfBits = 2 ^ (i * 160) * (2 ^ 160 * 2 ^ (halfBits - (i * 160 + 160))) := by
                rw [← pow_add, ← pow_add]; congr 1; dsimp only [halfBits]; omega_safe
              rw [hhb, show outHi * (2 ^ (i * 160) * (2 ^ 160 * 2 ^ (halfBits - (i * 160 + 160)))) =
                  2 ^ (i * 160) * ((outHi * 2 ^ (halfBits - (i * 160 + 160))) * 2 ^ 160) by ring,
                Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_right]
            · simp only [hih, ↓reduceIte]
              dsimp only [natLimb]
              have hi_eq : i * 160 = halfBits + (i - half) * 160 := by
                dsimp only [halfBits]; rw [← Nat.add_mul]; congr 1; omega_safe
              rw [hi_eq, pow_add, ← Nat.div_div_eq_div_mul,
                Nat.add_mul_div_right _ _ (by positivity),
                Nat.div_eq_of_lt hlo_lt, zero_add]
          refine ⟨hmerged_lt, ?_, ?_, ?_⟩
          · intro i hi
            rw [hmerged_limb i hi]
            split_ifs with hih
            · exact hlo_l i hih
            · exact hhi_l (i - half) (by omega_safe)
          · intro i hi
            rw [hmerged_limb i hi]
            split_ifs with hih
            · rw [← hlo_eq i hih, huLo_eq i hih]
            · rw [← hhi_eq (i - half) (by omega_safe), huHi_eq (i - half),
                  Nat.add_sub_of_le (Nat.le_of_not_lt hih)]
          · rw [hlo_rem, hhi_rem]
            have hrange : count = half + (count - half) := by omega_safe
            conv_rhs => rw [hrange, Finset.sum_range_add]
            congr 1
            · refine Finset.sum_congr rfl fun j hj => ?_
              rw [huLo_eq j (Finset.mem_range.mp hj)]
            · refine Finset.sum_congr rfl fun j _ => ?_
              rw [huHi_eq j]

  lemma sumAbsTwosInner_sound {α : Type} (m polyTwos : ℕ) (k : Bool → ℕ → α) :
      sumAbsTwos160CPS m polyTwos k =
        k (swarGuardOk (mkSwarSumSpec (2 * m + 1) 160 158 10) (unbiasTwosInner m polyTwos))
          (swarSumAbs (mkSwarSumSpec (2 * m + 1) 160 158 10) (unbiasTwosInner m polyTwos)) := by
    unfold sumAbsTwos160CPS swarSumAbsCPS swarGuardOk swarSumAbs unbiasTwosInner
    simp only [withStrictNat_eq, withStrictBool_eq, mkSwarSumSpecStrict_eq,
      swarAbsPackedStrict_eq, swarFoldDownStrict_eq]

  lemma sumAbsTwosInner_norm_le {m polyTwos : ℕ} (hm : 2 * m + 1 < 65536) (hm_pow : 2 * m + 1 ≤ 2 ^ 10)
      (hguard : swarGuardOk (mkSwarSumSpec (2 * m + 1) 160 158 10) (unbiasTwosInner m polyTwos) = true) :
      ∀ y : ℝ,
        ‖evalLaurentInnerC m (unbiasTwosInner m polyTwos) y‖ ≤
          (swarSumAbs (mkSwarSumSpec (2 * m + 1) 160 158 10) (unbiasTwosInner m polyTwos) : ℝ) / (2 : ℝ) ^ 64 := by
    intro y
    obtain ⟨_, hsum⟩ := swarSumAbs_sound (2 * m + 1) 160 158 10 (unbiasTwosInner m polyTwos)
      (by decide) hm hm_pow (by decide) (by decide) hguard
    refine (norm_evalLaurentInnerC_le m (unbiasTwosInner m polyTwos) y).trans ?_
    rw [← Finset.sum_div, hsum]
    gcongr
    push_cast
    refine Finset.sum_le_sum fun idx _ => ?_
    dsimp only [biasedLimbInner]
    rw [← Int.cast_abs, Int.abs_eq_natAbs]
    exact le_rfl

lemma le_ceil_div_mul (x d : ℕ) (hd : 0 < d) : x ≤ ((x + d - 1) / d) * d := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hpos : 0 < x := Nat.pos_of_ne_zero hx
    have h1 := Nat.lt_mul_div_succ (x + d - 1) hd
    have h2 : d * ((x + d - 1) / d + 1) = ((x + d - 1) / d) * d + d := by ring
    rw [h2] at h1
    omega

lemma sumAbsTwos160CPS_eta {α : Type} (m polyTwos : ℕ) (k : Bool → ℕ → α) :
    sumAbsTwos160CPS m polyTwos k =
      k (sumAbsTwos160CPS m polyTwos (fun g w => (g, w))).1
        (sumAbsTwos160CPS m polyTwos (fun g w => (g, w))).2 := by
  rw [sumAbsTwosInner_sound, sumAbsTwosInner_sound]

lemma addCenteredTwos160CPS_eta {α : Type} (fkeep mnt accTwos ntTwos : ℕ)
    (k : Bool → ℕ → α) :
    addCenteredTwos160CPS fkeep mnt accTwos ntTwos k =
      k (addCenteredTwos160CPS fkeep mnt accTwos ntTwos (fun g r => (g, r))).1
        (addCenteredTwos160CPS fkeep mnt accTwos ntTwos (fun g r => (g, r))).2 := by
  unfold addCenteredTwos160CPS
  simp only [withStrictNat_eq, withStrictBool_eq]

lemma convInnerSeedCPS_eta {α : Type} (aTwos ma bTwos mb mkeep extraDiv : ℕ)
    (k : Bool → ℕ → ℕ → ℕ → α) :
    convInnerSeedCPS aTwos ma bTwos mb mkeep extraDiv k =
      k (convInnerSeedCPS aTwos ma bTwos mb mkeep extraDiv (fun g o mO e => (g, o, mO, e))).1
        (convInnerSeedCPS aTwos ma bTwos mb mkeep extraDiv (fun g o mO e => (g, o, mO, e))).2.1
        (convInnerSeedCPS aTwos ma bTwos mb mkeep extraDiv (fun g o mO e => (g, o, mO, e))).2.2.1
        (convInnerSeedCPS aTwos ma bTwos mb mkeep extraDiv (fun g o mO e => (g, o, mO, e))).2.2.2 := by
  unfold convInnerSeedCPS swarSumAbsCPS
  simp only [withStrictNat_eq, withStrictBool_eq]
  split_ifs <;> rfl

lemma convInnerSeedCPS_mout (aTwos ma bTwos mb mkeep extraDiv : ℕ) :
    (convInnerSeedCPS aTwos ma bTwos mb mkeep extraDiv (fun g o mO e => (g, o, mO, e))).2.2.1 =
      if ma + mb ≤ mkeep then ma + mb else mkeep := by
  unfold convInnerSeedCPS swarSumAbsCPS
  simp only [withStrictNat_eq, withStrictBool_eq]
  split_ifs <;> rfl

lemma unbiasTwosInner_sub_bias_dvd (m lc xTwos : ℕ) (hle : 2 * m + 1 ≤ lc) (hl : 2 * m + 1 < 65536) :
    let l := 2 * m + 1
    let modC := 1 <<< (lc * 160)
    let maskC := modC - 1
    let bias := repLimbMaskStrict l 160 (1 <<< 158)
    let pOut := (unbiasTwosInner m xTwos + modC - bias) &&& maskC
    (((2 ^ (lc * 160) : ℕ) : ℤ)) ∣
      ((pOut : ℤ) - ∑ i ∈ Finset.range l, biasedLimbInner (unbiasTwosInner m xTwos) i * ((2 ^ 160 : ℕ) : ℤ) ^ i) := by
  intro l modC maskC bias pOut
  have hu_lt : unbiasTwosInner m xTwos < 2 ^ (l * 160) := by
    dsimp only [unbiasTwosInner, l]
    simp only [Nat.shiftLeft_eq, one_mul, nat_and_two_pow_sub_one]
    exact Nat.mod_lt _ (by positivity)
  have hpow_le : 2 ^ (l * 160) ≤ 2 ^ (lc * 160) :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right 160 hle)
  have hu_eq : (unbiasTwosInner m xTwos : ℤ) =
      ∑ i ∈ Finset.range l, (natLimb 160 (unbiasTwosInner m xTwos) i : ℤ) * ((2 ^ 160 : ℕ) : ℤ) ^ i := by
    exact_mod_cast nat_eq_sum_natLimb 160 l (unbiasTwosInner m xTwos) hu_lt
  have hbias_eq : bias = ∑ i ∈ Finset.range l, (2 ^ 158) * (2 ^ 160) ^ i := by
    dsimp only [bias]
    rw [repLimbMaskStrict_eq, show (1 <<< 158 : ℕ) = 2 ^ 158 from by decide]
    exact repLimbMask_eq_sum l 160 (2 ^ 158) hl (by decide)
  have hbias_lt : bias < 2 ^ (l * 160) := by
    rw [hbias_eq]
    exact sum_lt_pow_mul 160 l (fun _ => 2 ^ 158) (fun _ _ => by decide)
  have hsub_le : bias ≤ unbiasTwosInner m xTwos + 2 ^ (lc * 160) := by omega_safe
  have hp_eq : pOut = (unbiasTwosInner m xTwos + 2 ^ (lc * 160) - bias) % 2 ^ (lc * 160) := by
    dsimp only [pOut, maskC, modC]
    simp only [Nat.shiftLeft_eq, one_mul, nat_and_two_pow_sub_one]
  rw [hp_eq, Int.natCast_emod]
  have hcast_sub :
      ((unbiasTwosInner m xTwos + 2 ^ (lc * 160) - bias : ℕ) : ℤ) =
      (unbiasTwosInner m xTwos : ℤ) + ((2 ^ (lc * 160) : ℕ) : ℤ) - (bias : ℤ) := by omega_safe
  rw [hcast_sub]
  have hdiff_eq :
      (unbiasTwosInner m xTwos : ℤ) - (bias : ℤ) =
        ∑ i ∈ Finset.range l, biasedLimbInner (unbiasTwosInner m xTwos) i * ((2 ^ 160 : ℕ) : ℤ) ^ i := by
    rw [hu_eq, hbias_eq, Nat.cast_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [biasedLimbInner]; push_cast; ring
  rw [← hdiff_eq]
  have hmod_eq :
      (((unbiasTwosInner m xTwos : ℤ) + ((2 ^ (lc * 160) : ℕ) : ℤ) - (bias : ℤ)) %
        ((2 ^ (lc * 160) : ℕ) : ℤ)) =
      (((unbiasTwosInner m xTwos : ℤ) - (bias : ℤ)) % ((2 ^ (lc * 160) : ℕ) : ℤ)) := by
    rw [show (unbiasTwosInner m xTwos : ℤ) + ((2 ^ (lc * 160) : ℕ) : ℤ) - (bias : ℤ) =
        ((unbiasTwosInner m xTwos : ℤ) - (bias : ℤ)) + ((2 ^ (lc * 160) : ℕ) : ℤ) by ring,
      Int.add_emod_right]
  have hmeq : ((unbiasTwosInner m xTwos : ℤ) - (bias : ℤ)) ≡
      (((unbiasTwosInner m xTwos : ℤ) + ((2 ^ (lc * 160) : ℕ) : ℤ) - (bias : ℤ)) %
        ((2 ^ (lc * 160) : ℕ) : ℤ)) [ZMOD ((2 ^ (lc * 160) : ℕ) : ℤ)] := by
    rw [Int.ModEq, Int.emod_emod, hmod_eq]
  exact Int.modEq_iff_dvd.mp hmeq

lemma convInnerSeed_eval_bound (aTwos ma bTwos mb mkeep extraDiv : ℕ)
    (hma : 2 * ma + 1 < 32768) (hmb : 2 * mb + 1 < 32768) (hdiv : 0 < extraDiv)
    (hmc_pow : 2 * (if ma + mb ≤ mkeep then ma + mb else mkeep) + 1 ≤ 2 ^ 10)
    (hlo_pow : (ma + mb - (if ma + mb ≤ mkeep then ma + mb else mkeep)) ≤ 2 ^ 9)
    (hca_bd : ∀ k < (2 * ma + 1) + (2 * mb + 1) - 1,
      |∑ ij ∈ (Finset.range (2 * ma + 1) ×ˢ Finset.range (2 * mb + 1)).filter (fun ij => ij.1 + ij.2 = k),
        biasedLimbInner (unbiasTwosInner ma aTwos) ij.1 *
        biasedLimbInner (unbiasTwosInner mb bTwos) ij.2| < ((2 ^ 158 : ℕ) : ℤ)) :
    let res := convInnerSeedCPS aTwos ma bTwos mb mkeep extraDiv (fun g out _ err => (g, out, err))
    let mout := if ma + mb ≤ mkeep then ma + mb else mkeep
    res.1 = true →
    ∀ y : ℝ,
      ‖evalLaurentInnerC mout (unbiasTwosInner mout res.2.1) y -
        (evalLaurentInnerC ma (unbiasTwosInner ma aTwos) y *
          evalLaurentInnerC mb (unbiasTwosInner mb bTwos) y) / (extraDiv : ℂ)‖ ≤
        (res.2.2 : ℝ) / (2 : ℝ) ^ 64 := by
  intro res mout hg y
  set sf : ℕ := 1 <<< 64
  set la := 2 * ma + 1
  set lb := 2 * mb + 1
  set lc := la + lb - 1
  set mc := ma + mb
  set loIdx := mc - mout
  set winLen := 2 * mout + 1
  have hmout_le : mout ≤ mc := by dsimp only [mout, mc]; split_ifs <;> omega_safe
  have hlc_eq : lc = 2 * mc + 1 := by dsimp only [lc, la, lb, mc]; omega_safe
  have hlc_lt : lc < 65536 := by dsimp only [lc, la, lb]; omega_safe
  have hla_pos : 0 < la := by dsimp only [la]; omega_safe
  have hlb_pos : 0 < lb := by dsimp only [lb]; omega_safe
  have hsf_pos : 0 < sf := by dsimp only [sf]; decide
  have hdenom_pos : 0 < extraDiv * sf := Nat.mul_pos hdiv hsf_pos
  set modC := 1 <<< (lc * 160)
  set maskC := modC - 1
  set pa := (unbiasTwosInner ma aTwos + modC - repLimbMaskStrict la 160 (1 <<< 158)) &&& maskC
  set pb := (unbiasTwosInner mb bTwos + modC - repLimbMaskStrict lb 160 (1 <<< 158)) &&& maskC
  set uProd := (((pa * pb) &&& maskC) + repLimbMaskStrict lc 160 (1 <<< 158)) &&& maskC
  have hpa_dvd : (((2 ^ (lc * 160) : ℕ) : ℤ)) ∣
      ((pa : ℤ) - ∑ i ∈ Finset.range la,
        biasedLimbInner (unbiasTwosInner ma aTwos) i * ((2 ^ 160 : ℕ) : ℤ) ^ i) :=
    unbiasTwosInner_sub_bias_dvd ma lc aTwos (by dsimp only [lc, lb]; omega_safe) (by omega_safe)
  have hpb_dvd : (((2 ^ (lc * 160) : ℕ) : ℤ)) ∣
      ((pb : ℤ) - ∑ j ∈ Finset.range lb,
        biasedLimbInner (unbiasTwosInner mb bTwos) j * ((2 ^ 160 : ℕ) : ℤ) ^ j) :=
    unbiasTwosInner_sub_bias_dvd mb lc bTwos (by dsimp only [lc, la]; omega_safe) (by omega_safe)
  have huProd_limb : ∀ k < lc,
      biasedLimbInner uProd k =
        ∑ ij ∈ (Finset.range la ×ˢ Finset.range lb).filter (fun ij => ij.1 + ij.2 = k),
          biasedLimbInner (unbiasTwosInner ma aTwos) ij.1 *
          biasedLimbInner (unbiasTwosInner mb bTwos) ij.2 := by
    intro k hk
    have hmul := biasedRadixMul_limb_eq 160 158 la lb (by decide) hla_pos hlb_pos hlc_lt
      (by decide) pa pb
      (fun i => biasedLimbInner (unbiasTwosInner ma aTwos) i)
      (fun j => biasedLimbInner (unbiasTwosInner mb bTwos) j)
      hpa_dvd hpb_dvd hca_bd k hk
    dsimp only [uProd, maskC, modC]
    simp only [repLimbMaskStrict_eq, Nat.shiftLeft_eq, one_mul] at hmul ⊢
    exact hmul
  have hprod_eq :
      evalLaurentInnerC mc uProd y =
        (evalLaurentInnerC ma (unbiasTwosInner ma aTwos) y *
          evalLaurentInnerC mb (unbiasTwosInner mb bTwos) y) * ((2 : ℂ) ^ 64) := by
    unfold evalLaurentInnerC
    rw [Finset.sum_mul, Finset.sum_mul]
    have hprod_sum :
        (∑ i ∈ Finset.range la,
          (((biasedLimbInner (unbiasTwosInner ma aTwos) i : ℝ) / (2 : ℝ) ^ 64 : ℂ) *
            Complex.exp (((((i : ℤ) - (ma : ℤ) : ℤ) : ℝ) / 8 * y : ℝ) * Complex.I)) *
          (∑ j ∈ Finset.range lb,
            ((biasedLimbInner (unbiasTwosInner mb bTwos) j : ℝ) / (2 : ℝ) ^ 64 : ℂ) *
              Complex.exp (((((j : ℤ) - (mb : ℤ) : ℤ) : ℝ) / 8 * y : ℝ) * Complex.I)) *
          (2 : ℂ) ^ 64) =
        ∑ ij ∈ Finset.range la ×ˢ Finset.range lb,
          (((biasedLimbInner (unbiasTwosInner ma aTwos) ij.1 *
              biasedLimbInner (unbiasTwosInner mb bTwos) ij.2 : ℤ) : ℝ) / (2 : ℝ) ^ 64 : ℂ) *
            Complex.exp ((((((ij.1 + ij.2 : ℕ) : ℤ) - (mc : ℤ) : ℤ) : ℝ) / 8 * y : ℝ) * Complex.I) := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hexp :
          Complex.exp (((((i : ℤ) - (ma : ℤ) : ℤ) : ℝ) / 8 * y : ℝ) * Complex.I) *
            Complex.exp (((((j : ℤ) - (mb : ℤ) : ℤ) : ℝ) / 8 * y : ℝ) * Complex.I) =
          Complex.exp ((((((i + j : ℕ) : ℤ) - (mc : ℤ) : ℤ) : ℝ) / 8 * y : ℝ) * Complex.I) := by
        rw [← Complex.exp_add]
        congr 1
        have hmc_z : (mc : ℤ) = (ma : ℤ) + (mb : ℤ) := by dsimp only [mc]; push_cast; ring
        push_cast [hmc_z]; ring
      have h2p : (2 : ℂ) ^ 64 ≠ 0 := by norm_num
      rw [← hexp]
      push_cast
      field_simp [h2p]
    rw [hprod_sum, ← Finset.sum_fiberwise_of_maps_to (t := Finset.range lc)
      (g := fun ij : ℕ × ℕ => ij.1 + ij.2) (fun ij hij => by
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hij
        rw [Finset.mem_range]; dsimp only [lc, la, lb]; omega_safe)]
    rw [← hlc_eq]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [huProd_limb k hk]
    push_cast
    rw [Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ij hij => ?_
    rw [Finset.mem_filter] at hij; rw [← hij.2, Nat.cast_add]
  have hdiv_ne : (extraDiv : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hdiv.ne'
  have h2_64 : ((2 : ℂ) ^ 64) ≠ 0 := by norm_num
  rw [show (evalLaurentInnerC ma (unbiasTwosInner ma aTwos) y *
      evalLaurentInnerC mb (unbiasTwosInner mb bTwos) y) / (extraDiv : ℂ) =
      evalLaurentInnerC mc uProd y / ((extraDiv : ℂ) * (2 : ℂ) ^ 64) by
    rw [hprod_eq, mul_div_mul_right _ _ h2_64]]
  have huProd_limbs_lt : ∀ k < lc, natLimb 160 uProd k < 2 ^ 159 := by
    intro k hk
    have hk_bd := huProd_limb k hk
    have hlt := hca_bd k hk
    rw [← hk_bd, abs_lt] at hlt
    dsimp only [biasedLimbInner] at hlt
    omega_safe
  set uWin := (uProd >>> (loIdx * 160)) &&& ((1 <<< (winLen * 160)) - 1)
  have huWin_limbs : ∀ i < winLen, natLimb 160 uWin i < 2 ^ 159 := by
    intro i hi
    have heq : natLimb 160 uWin i = natLimb 160 uProd (loIdx + i) := by
      dsimp only [uWin, natLimb]
      rw [Nat.shiftLeft_eq, one_mul, nat_and_two_pow_sub_one, nat_div_mod_eq_mod_mul_div, ← pow_add,
        Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega_safe : i * 160 + 160 ≤ winLen * 160)),
        pow_add, ← nat_div_mod_eq_mod_mul_div, nat_shiftRight_eq_div_pow, Nat.div_div_eq_div_mul,
        ← pow_add]
      congr 2; ring
    rw [heq]; exact huProd_limbs_lt (loIdx + i) (by dsimp only [loIdx, winLen]; omega_safe)
  obtain ⟨hwin_lt, hwin_limbs, hwin_eq, hwin_rem⟩ :=
    roundWindowInner_sound (extraDiv * sf) hdenom_pos 10 winLen uWin hmc_pow huWin_limbs
  set rWin := roundWindow160 (extraDiv * sf) ((1 <<< 160) - 1) 10 winLen uWin
  have hunbias_rWin : unbiasTwosInner mout
      (((rWin.1 + (1 <<< (winLen * 160)) - repLimbMaskStrict winLen 160 (1 <<< 158)) &&&
        ((1 <<< (winLen * 160)) - 1))) = rWin.1 := by
    dsimp only [unbiasTwosInner]
    rw [show 2 * mout + 1 = winLen from rfl]
    simp only [repLimbMaskStrict_eq, Nat.shiftLeft_eq, one_mul, nat_and_two_pow_sub_one]
    have hbias_lt : repLimbMask winLen 160 (2 ^ 158) < 2 ^ (winLen * 160) := by
      rw [repLimbMask_eq_sum winLen 160 (2 ^ 158) (by dsimp only [winLen]; omega_safe) (by decide)]
      exact sum_lt_pow_mul 160 winLen (fun _ => 2 ^ 158) (fun _ _ => by decide)
    have hmod : (rWin.1 + 2 ^ (winLen * 160) - repLimbMask winLen 160 (2 ^ 158)) % 2 ^ (winLen * 160) +
        repLimbMask winLen 160 (2 ^ 158) ≡ rWin.1 [MOD 2 ^ (winLen * 160)] := by
      have hle : repLimbMask winLen 160 (2 ^ 158) ≤ rWin.1 + 2 ^ (winLen * 160) :=
        le_trans (le_of_lt hbias_lt) (Nat.le_add_left _ _)
      rw [Nat.ModEq, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.sub_add_cancel hle,
        Nat.add_mod_right, Nat.mod_eq_of_lt hwin_lt]
    rw [Nat.ModEq] at hmod
    rwa [Nat.mod_eq_of_lt hwin_lt] at hmod
  dsimp only [res] at hg ⊢
  simp only [convInnerSeedCPS, withStrictNat_eq, withStrictBool_eq, swarSumAbsCPS_eq,
    mkSwarSumSpecStrict_eq] at hg ⊢
  have hdenom_r : (0 : ℝ) < ((extraDiv * sf : ℕ) : ℝ) := by exact_mod_cast hdenom_pos
  have hsf_r : (sf : ℝ) = (2 : ℝ) ^ 64 := by dsimp only [sf]; norm_num [Nat.shiftLeft_eq]
  have hwin_err :
      (∑ i ∈ Finset.range winLen,
        |(biasedLimbInner rWin.1 i : ℝ) -
          (biasedLimbInner uProd (loIdx + i) : ℝ) / ((extraDiv * sf : ℕ) : ℝ)|) ≤
        (rWin.2 : ℝ) / ((extraDiv * sf : ℕ) : ℝ) := by
    rw [hwin_rem, Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [Finset.mem_range] at hi
    have hu_eq_i : natLimb 160 uWin i = natLimb 160 uProd (loIdx + i) := by
      dsimp only [uWin, natLimb]
      rw [Nat.shiftLeft_eq, one_mul, nat_and_two_pow_sub_one, nat_div_mod_eq_mod_mul_div, ← pow_add,
        Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega_safe : i * 160 + 160 ≤ winLen * 160)),
        pow_add, ← nat_div_mod_eq_mod_mul_div, nat_shiftRight_eq_div_pow, Nat.div_div_eq_div_mul,
        ← pow_add]
      congr 2; ring
    have hrb := roundDivBiasedInner_sound (natLimb 160 uProd (loIdx + i)) (extraDiv * sf)
      hdenom_pos (huProd_limbs_lt (loIdx + i) (by dsimp only [loIdx, winLen]; omega_safe))
    dsimp only at hrb
    rw [← hu_eq_i, hwin_eq i hi] at hrb
    rcases hrb with ⟨_, h1, h2, _⟩
    rw [hu_eq_i] at h1 h2
    have hd1 : ((biasedLimbInner rWin.1 i : ℝ) * ((extraDiv * sf : ℕ) : ℝ) -
        (biasedLimbInner uProd (loIdx + i) : ℝ)) ≤
        ((roundDivBiased160 (natLimb 160 uProd (loIdx + i)) (extraDiv * sf)).2 : ℝ) := by
      exact_mod_cast h1
    have hd2 : ((biasedLimbInner uProd (loIdx + i) : ℝ) -
        (biasedLimbInner rWin.1 i : ℝ) * ((extraDiv * sf : ℕ) : ℝ)) ≤
        ((roundDivBiased160 (natLimb 160 uProd (loIdx + i)) (extraDiv * sf)).2 : ℝ) := by
      exact_mod_cast h2
    refine (le_div_iff₀ hdenom_r).mpr ?_
    have habs_mul :
        |(biasedLimbInner rWin.1 i : ℝ) -
          (biasedLimbInner uProd (loIdx + i) : ℝ) / ((extraDiv * sf : ℕ) : ℝ)| *
          ((extraDiv * sf : ℕ) : ℝ) =
        |(biasedLimbInner rWin.1 i : ℝ) * ((extraDiv * sf : ℕ) : ℝ) -
          (biasedLimbInner uProd (loIdx + i) : ℝ)| := by
      calc _ = |((biasedLimbInner rWin.1 i : ℝ) -
                (biasedLimbInner uProd (loIdx + i) : ℝ) / ((extraDiv * sf : ℕ) : ℝ)) *
                ((extraDiv * sf : ℕ) : ℝ)| := by
              rw [abs_mul, abs_of_pos hdenom_r]
        _ = _ := by
              rw [sub_mul, div_mul_cancel₀ _ hdenom_r.ne']
    rw [← hu_eq_i] at hd1 hd2
    rw [habs_mul, abs_le]
    constructor <;> linarith
  by_cases hlo0 : (loIdx == 0) = true
  · rw [if_pos hlo0] at hg ⊢
    dsimp only at hg ⊢
    simp only [Bool.and_eq_true, Bool.true_and] at hg
    have hlo_z : loIdx = 0 := beq_iff_eq.mp hlo0
    have hm_eq : mout = mc := by dsimp only [loIdx] at hlo_z; omega_safe
    change ‖evalLaurentInnerC mout
      (unbiasTwosInner mout
        (((rWin.1 + (1 <<< (winLen * 160)) - repLimbMaskStrict winLen 160 (1 <<< 158)) &&&
          ((1 <<< (winLen * 160)) - 1)))) y - _‖ ≤ _
    rw [hunbias_rWin]
    have hsplit_zero :
        ‖evalLaurentInnerC mout rWin.1 y -
          evalLaurentInnerC mc uProd y / ((extraDiv : ℂ) * (2 : ℂ) ^ 64)‖ ≤
        (∑ i ∈ Finset.range winLen,
          |(biasedLimbInner rWin.1 i : ℝ) -
            (biasedLimbInner uProd (loIdx + i) : ℝ) / ((extraDiv * sf : ℕ) : ℝ)|) / (2 : ℝ) ^ 64 := by
      unfold evalLaurentInnerC
      rw [hm_eq, hlo_z]
      simp only [zero_add, winLen, hm_eq]
      rw [Finset.sum_div, ← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun i _ => ?_
      have heq_t :
          ((biasedLimbInner rWin.1 i : ℝ) / (2 : ℝ) ^ 64 : ℂ) *
            Complex.exp (((((i : ℤ) - (mc : ℤ) : ℤ) : ℝ) / 8 * y : ℝ) * Complex.I) -
          ((biasedLimbInner uProd i : ℝ) / (2 : ℝ) ^ 64 : ℂ) *
            Complex.exp (((((i : ℤ) - (mc : ℤ) : ℤ) : ℝ) / 8 * y : ℝ) * Complex.I) /
            ((extraDiv : ℂ) * (2 : ℂ) ^ 64) =
          (Complex.ofReal ((biasedLimbInner rWin.1 i : ℝ) -
            (biasedLimbInner uProd i : ℝ) / ((extraDiv * sf : ℕ) : ℝ)) / (2 : ℂ) ^ 64) *
            Complex.exp (((((i : ℤ) - (mc : ℤ) : ℤ) : ℝ) / 8 * y : ℝ) * Complex.I) := by
        push_cast [hsf_r]; ring
      rw [heq_t, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_div,
        Complex.norm_real, Real.norm_eq_abs, norm_pow, Complex.norm_ofNat]
    refine hsplit_zero.trans (div_le_div_of_nonneg_right (hwin_err.trans ?_) (by positivity))
    rw [div_le_iff₀ hdenom_r]
    have hnat : rWin.2 ≤ ((0 + rWin.2 + extraDiv * sf - 1) / (extraDiv * sf)) * (extraDiv * sf) := by
      simpa only [zero_add] using le_ceil_div_mul rWin.2 (extraDiv * sf) hdenom_pos
    exact_mod_cast hnat
  · rw [if_neg hlo0] at hg ⊢
    dsimp only at hg ⊢
    simp only [Bool.and_eq_true] at hg
    rcases hg with ⟨⟨⟨_, _⟩, _⟩, hg1, hg2⟩
    have hlo_lt : loIdx < 65536 := by dsimp only [loIdx]; omega_safe
    obtain ⟨_, hs1⟩ := swarSumAbs_sound loIdx 160 158 9
      (uProd &&& ((1 <<< (loIdx * 160)) - 1)) (by decide) hlo_lt hlo_pow (by decide) (by decide) hg1
    obtain ⟨_, hs2⟩ := swarSumAbs_sound loIdx 160 158 9
      (uProd >>> ((loIdx + winLen) * 160)) (by decide) hlo_lt hlo_pow (by decide) (by decide) hg2
    change ‖evalLaurentInnerC mout
      (unbiasTwosInner mout
        (((rWin.1 + (1 <<< (winLen * 160)) - repLimbMaskStrict winLen 160 (1 <<< 158)) &&&
          ((1 <<< (winLen * 160)) - 1)))) y - _‖ ≤ _
    rw [hunbias_rWin]
    have hmc_split : 2 * mc + 1 = (loIdx + winLen) + loIdx := by dsimp only [loIdx, winLen]; omega_safe
    set sLo := swarSumAbs (mkSwarSumSpec loIdx 160 158 9) (uProd &&& ((1 <<< (loIdx * 160)) - 1))
    set sHi := swarSumAbs (mkSwarSumSpec loIdx 160 158 9) (uProd >>> ((loIdx + winLen) * 160))
    have hsplit_all :
        ‖evalLaurentInnerC mout rWin.1 y -
          evalLaurentInnerC mc uProd y / ((extraDiv : ℂ) * (2 : ℂ) ^ 64)‖ ≤
        ((rWin.2 : ℝ) + (sLo : ℝ) + (sHi : ℝ)) /
          ((extraDiv * sf : ℕ) : ℝ) / (2 : ℝ) ^ 64 := by
      unfold evalLaurentInnerC
      conv_lhs =>
        rw [hmc_split,
          Finset.sum_range_add (n := loIdx + winLen) (m := loIdx),
          Finset.sum_range_add (n := loIdx) (m := winLen),
          add_div, add_div]
      have hterm_win :
          ‖(∑ i ∈ Finset.range winLen,
              ((biasedLimbInner rWin.1 i : ℝ) / (2 : ℝ) ^ 64 : ℂ) *
                Complex.exp (((((i : ℤ) - (mout : ℤ) : ℤ) : ℝ) / 8 * y : ℝ) * Complex.I)) -
            (∑ i ∈ Finset.range winLen,
              ((biasedLimbInner uProd (loIdx + i) : ℝ) / (2 : ℝ) ^ 64 : ℂ) *
                Complex.exp ((((((loIdx + i : ℕ) : ℤ) - (mc : ℤ) : ℤ) : ℝ) / 8 * y : ℝ) * Complex.I)) /
                ((extraDiv : ℂ) * (2 : ℂ) ^ 64)‖ ≤
          (rWin.2 : ℝ) / ((extraDiv * sf : ℕ) : ℝ) / (2 : ℝ) ^ 64 := by
        rw [Finset.sum_div, ← Finset.sum_sub_distrib]
        refine ((norm_sum_le _ _).trans ?_).trans (div_le_div_of_nonneg_right hwin_err (by positivity))
        rw [Finset.sum_div]
        refine Finset.sum_le_sum fun i _ => ?_
        have hsh : (((loIdx + i : ℕ) : ℤ) - (mc : ℤ) : ℤ) = (i : ℤ) - (mout : ℤ) := by
          dsimp only [loIdx]; omega_safe
        rw [hsh]
        have heq_t :
            ((biasedLimbInner rWin.1 i : ℝ) / (2 : ℝ) ^ 64 : ℂ) *
              Complex.exp (((((i : ℤ) - (mout : ℤ) : ℤ) : ℝ) / 8 * y : ℝ) * Complex.I) -
            ((biasedLimbInner uProd (loIdx + i) : ℝ) / (2 : ℝ) ^ 64 : ℂ) *
              Complex.exp (((((i : ℤ) - (mout : ℤ) : ℤ) : ℝ) / 8 * y : ℝ) * Complex.I) /
              ((extraDiv : ℂ) * (2 : ℂ) ^ 64) =
            (Complex.ofReal ((biasedLimbInner rWin.1 i : ℝ) -
              (biasedLimbInner uProd (loIdx + i) : ℝ) / ((extraDiv * sf : ℕ) : ℝ)) /
                (2 : ℂ) ^ 64) *
              Complex.exp (((((i : ℤ) - (mout : ℤ) : ℤ) : ℝ) / 8 * y : ℝ) * Complex.I) := by
          push_cast [hsf_r]; ring
        rw [heq_t, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_div,
          Complex.norm_real, Real.norm_eq_abs, norm_pow, Complex.norm_ofNat]
      have hterm_lo :
          ‖(∑ i ∈ Finset.range loIdx,
              ((biasedLimbInner uProd i : ℝ) / (2 : ℝ) ^ 64 : ℂ) *
                Complex.exp (((((i : ℤ) - (mc : ℤ) : ℤ) : ℝ) / 8 * y : ℝ) * Complex.I)) /
              ((extraDiv : ℂ) * (2 : ℂ) ^ 64)‖ ≤
          (sLo : ℝ) / ((extraDiv * sf : ℕ) : ℝ) / (2 : ℝ) ^ 64 := by
        rw [hs1, div_right_comm _ ((extraDiv * sf : ℕ) : ℝ) ((2 : ℝ) ^ 64), norm_div]
        have hnorm_den : ‖((extraDiv : ℂ) * (2 : ℂ) ^ 64)‖ = ((extraDiv * sf : ℕ) : ℝ) := by
          rw [norm_mul, Complex.norm_natCast, norm_pow, Complex.norm_ofNat]
          push_cast [hsf_r]; rfl
        rw [hnorm_den]
        refine div_le_div_of_nonneg_right ((norm_sum_le _ _).trans ?_) (by positivity)
        rw [Nat.cast_sum, Finset.sum_div]
        refine Finset.sum_le_sum fun i hi => ?_
        rw [Finset.mem_range] at hi
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_div, Complex.norm_real,
          Real.norm_eq_abs, norm_pow, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have hlimb : natLimb 160 (uProd &&& ((1 <<< (loIdx * 160)) - 1)) i = natLimb 160 uProd i := by
          dsimp only [natLimb]
          rw [Nat.shiftLeft_eq, one_mul, nat_and_two_pow_sub_one, nat_div_mod_eq_mod_mul_div, ← pow_add,
            Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega_safe : i * 160 + 160 ≤ loIdx * 160)),
            pow_add, ← nat_div_mod_eq_mod_mul_div]
        rw [hlimb]; dsimp only [biasedLimbInner]; rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact le_rfl
      have hterm_hi :
          ‖(∑ i ∈ Finset.range loIdx,
              ((biasedLimbInner uProd (loIdx + winLen + i) : ℝ) / (2 : ℝ) ^ 64 : ℂ) *
                Complex.exp ((((((loIdx + winLen + i : ℕ) : ℤ) - (mc : ℤ) : ℤ) : ℝ) / 8 * y : ℝ) * Complex.I)) /
              ((extraDiv : ℂ) * (2 : ℂ) ^ 64)‖ ≤
          (sHi : ℝ) / ((extraDiv * sf : ℕ) : ℝ) / (2 : ℝ) ^ 64 := by
        rw [hs2, div_right_comm _ ((extraDiv * sf : ℕ) : ℝ) ((2 : ℝ) ^ 64), norm_div]
        have hnorm_den : ‖((extraDiv : ℂ) * (2 : ℂ) ^ 64)‖ = ((extraDiv * sf : ℕ) : ℝ) := by
          rw [norm_mul, Complex.norm_natCast, norm_pow, Complex.norm_ofNat]
          push_cast [hsf_r]; rfl
        rw [hnorm_den]
        refine div_le_div_of_nonneg_right ((norm_sum_le _ _).trans ?_) (by positivity)
        rw [Nat.cast_sum, Finset.sum_div]
        refine Finset.sum_le_sum fun i hi => ?_
        rw [Finset.mem_range] at hi
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_div, Complex.norm_real,
          Real.norm_eq_abs, norm_pow, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have hlimb : natLimb 160 (uProd >>> ((loIdx + winLen) * 160)) i =
            natLimb 160 uProd (loIdx + winLen + i) := by
          dsimp only [natLimb]
          rw [nat_shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add]
          congr 2; ring
        rw [hlimb]; dsimp only [biasedLimbInner]; rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact le_rfl
      have hrearr :
          (∑ i ∈ Finset.range winLen,
              ((biasedLimbInner rWin.1 i : ℝ) / (2 : ℝ) ^ 64 : ℂ) *
                Complex.exp (((((i : ℤ) - (mout : ℤ) : ℤ) : ℝ) / 8 * y : ℝ) * Complex.I)) -
            ((∑ i ∈ Finset.range loIdx,
                ((biasedLimbInner uProd i : ℝ) / (2 : ℝ) ^ 64 : ℂ) *
                  Complex.exp (((((i : ℤ) - (mc : ℤ) : ℤ) : ℝ) / 8 * y : ℝ) * Complex.I)) /
                ((extraDiv : ℂ) * (2 : ℂ) ^ 64) +
              (∑ i ∈ Finset.range winLen,
                ((biasedLimbInner uProd (loIdx + i) : ℝ) / (2 : ℝ) ^ 64 : ℂ) *
                  Complex.exp ((((((loIdx + i : ℕ) : ℤ) - (mc : ℤ) : ℤ) : ℝ) / 8 * y : ℝ) * Complex.I)) /
                ((extraDiv : ℂ) * (2 : ℂ) ^ 64) +
              (∑ i ∈ Finset.range loIdx,
                ((biasedLimbInner uProd (loIdx + winLen + i) : ℝ) / (2 : ℝ) ^ 64 : ℂ) *
                  Complex.exp ((((((loIdx + winLen + i : ℕ) : ℤ) - (mc : ℤ) : ℤ) : ℝ) / 8 * y : ℝ) * Complex.I)) /
                ((extraDiv : ℂ) * (2 : ℂ) ^ 64)) =
          ((∑ i ∈ Finset.range winLen,
              ((biasedLimbInner rWin.1 i : ℝ) / (2 : ℝ) ^ 64 : ℂ) *
                Complex.exp (((((i : ℤ) - (mout : ℤ) : ℤ) : ℝ) / 8 * y : ℝ) * Complex.I)) -
            (∑ i ∈ Finset.range winLen,
              ((biasedLimbInner uProd (loIdx + i) : ℝ) / (2 : ℝ) ^ 64 : ℂ) *
                Complex.exp ((((((loIdx + i : ℕ) : ℤ) - (mc : ℤ) : ℤ) : ℝ) / 8 * y : ℝ) * Complex.I)) /
              ((extraDiv : ℂ) * (2 : ℂ) ^ 64)) -
          ((∑ i ∈ Finset.range loIdx,
              ((biasedLimbInner uProd i : ℝ) / (2 : ℝ) ^ 64 : ℂ) *
                Complex.exp (((((i : ℤ) - (mc : ℤ) : ℤ) : ℝ) / 8 * y : ℝ) * Complex.I)) /
              ((extraDiv : ℂ) * (2 : ℂ) ^ 64)) -
          ((∑ i ∈ Finset.range loIdx,
              ((biasedLimbInner uProd (loIdx + winLen + i) : ℝ) / (2 : ℝ) ^ 64 : ℂ) *
                Complex.exp ((((((loIdx + winLen + i : ℕ) : ℤ) - (mc : ℤ) : ℤ) : ℝ) / 8 * y : ℝ) * Complex.I)) /
              ((extraDiv : ℂ) * (2 : ℂ) ^ 64)) := by ring
      rw [hrearr]
      refine ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)).trans ?_
      have hsum_add :
          (rWin.2 : ℝ) / ((extraDiv * sf : ℕ) : ℝ) / (2 : ℝ) ^ 64 +
            (sLo : ℝ) / ((extraDiv * sf : ℕ) : ℝ) / (2 : ℝ) ^ 64 +
            (sHi : ℝ) / ((extraDiv * sf : ℕ) : ℝ) / (2 : ℝ) ^ 64 =
          ((rWin.2 : ℝ) + (sLo : ℝ) + (sHi : ℝ)) /
            ((extraDiv * sf : ℕ) : ℝ) / (2 : ℝ) ^ 64 := by ring
      rw [← hsum_add]
      exact add_le_add (add_le_add hterm_win hterm_lo) hterm_hi
    refine hsplit_all.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    rw [div_le_iff₀ hdenom_r]
    have hnat : (sLo + sHi) + rWin.2 ≤
        (((sLo + sHi) + rWin.2 + extraDiv * sf - 1) / (extraDiv * sf)) * (extraDiv * sf) :=
      le_ceil_div_mul ((sLo + sHi) + rWin.2) (extraDiv * sf) hdenom_pos
    have hnat' : rWin.2 + sLo + sHi ≤
        (((sLo + sHi) + rWin.2 + extraDiv * sf - 1) / (extraDiv * sf)) * (extraDiv * sf) := by
      omega_safe
    exact_mod_cast hnat'

lemma addCenteredTwosInner_eval (fkeep mnt accTwos ntTwos : ℕ) (hle : mnt ≤ fkeep)
    (hkeep_lt : 2 * fkeep + 1 < 65536) (hnt_lt : 2 * mnt + 1 < 65536)
    (res : Bool × ℕ)
    (hres : addCenteredTwos160CPS fkeep mnt accTwos ntTwos (fun g r => (g, r)) = res)
    (hsum_bd : ∀ i < 2 * mnt + 1,
      |biasedLimbInner (unbiasTwosInner fkeep accTwos) (fkeep - mnt + i) +
        biasedLimbInner (unbiasTwosInner mnt ntTwos) i| < ((2 ^ 158 : ℕ) : ℤ))
    (hacc_bd : ∀ idx < 2 * fkeep + 1, natLimb 160 (unbiasTwosInner fkeep accTwos) idx < 2 ^ 159) :
    ∀ y : ℝ,
      evalLaurentInnerC fkeep (unbiasTwosInner fkeep res.2) y =
        evalLaurentInnerC fkeep (unbiasTwosInner fkeep accTwos) y +
          evalLaurentInnerC mnt (unbiasTwosInner mnt ntTwos) y := by
  intro y
  set lnt := 2 * mnt + 1
  set lkeep := 2 * fkeep + 1
  set pad := fkeep - mnt
  have hacc_lt : unbiasTwosInner fkeep accTwos < 2 ^ (lkeep * 160) := by
    dsimp only [unbiasTwosInner, lkeep]
    simp only [Nat.shiftLeft_eq, one_mul, nat_and_two_pow_sub_one]
    exact Nat.mod_lt _ (by positivity)
  have hacc_eq :
      (unbiasTwosInner fkeep accTwos : ℤ) =
        ∑ idx ∈ Finset.range lkeep,
          (natLimb 160 (unbiasTwosInner fkeep accTwos) idx : ℤ) * ((2 ^ 160 : ℕ) : ℤ) ^ idx := by
    exact_mod_cast nat_eq_sum_natLimb 160 lkeep (unbiasTwosInner fkeep accTwos) hacc_lt
  have hnt_lt_pow : unbiasTwosInner mnt ntTwos < 2 ^ (lnt * 160) := by
    dsimp only [unbiasTwosInner, lnt]
    simp only [Nat.shiftLeft_eq, one_mul, nat_and_two_pow_sub_one]
    exact Nat.mod_lt _ (by positivity)
  have hlimb_res : ∀ idx < lkeep,
      biasedLimbInner (unbiasTwosInner fkeep res.2) idx =
        biasedLimbInner (unbiasTwosInner fkeep accTwos) idx +
          (if pad ≤ idx ∧ idx < pad + lnt then biasedLimbInner (unbiasTwosInner mnt ntTwos) (idx - pad) else 0) := by
    intro idx hidx
    set cVal : ℕ → ℕ := fun k =>
      (biasedLimbInner (unbiasTwosInner fkeep accTwos) k + (2 ^ 158 : ℤ) +
        (if pad ≤ k ∧ k < pad + lnt then biasedLimbInner (unbiasTwosInner mnt ntTwos) (k - pad) else 0)).toNat
    have hc_cast : ∀ k < lkeep, (cVal k : ℤ) =
        (natLimb 160 (unbiasTwosInner fkeep accTwos) k : ℤ) +
        (if pad ≤ k ∧ k < pad + lnt then biasedLimbInner (unbiasTwosInner mnt ntTwos) (k - pad) else 0) := by
      intro k hk
      dsimp only [cVal, biasedLimbInner]
      split_ifs with hk_in
      · have hs := (abs_lt.mp (hsum_bd (k - pad) (by dsimp only [lnt]; omega_safe))).1
        rw [show fkeep - mnt + (k - pad) = k from by dsimp only [pad]; omega_safe] at hs
        dsimp only [biasedLimbInner] at hs
        push_cast at hs
        rw [Int.toNat_of_nonneg (by linarith)]; ring
      · have h0 : (0 : ℤ) ≤ (natLimb 160 (unbiasTwosInner fkeep accTwos) k : ℤ) := Nat.cast_nonneg _
        rw [Int.toNat_of_nonneg (by linarith)]; ring
    have hc_lt : ∀ k < lkeep, cVal k < 2 ^ 160 := by
      intro k hk
      have hc := hc_cast k hk
      split_ifs at hc with hk_in
      · have hs := (abs_lt.mp (hsum_bd (k - pad) (by dsimp only [lnt]; omega_safe))).2
        rw [show fkeep - mnt + (k - pad) = k from by dsimp only [pad]; omega_safe] at hs
        dsimp only [biasedLimbInner] at hc hs
        exact Int.ofNat_lt.mp (by
          have hp : ((2 ^ 160 : ℕ) : ℤ) = 4 * (2 : ℤ) ^ 158 := by norm_num
          have hp2 : ((2 ^ 158 : ℕ) : ℤ) = (2 : ℤ) ^ 158 := by norm_num
          rw [hp2] at hs
          rw [hp]
          linarith)
      · rw [add_zero] at hc
        have hc' : cVal k = natLimb 160 (unbiasTwosInner fkeep accTwos) k :=
          Nat.cast_injective (R := ℤ) hc
        rw [hc']
        exact lt_trans (hacc_bd k hk) (by norm_num)
    set target := ∑ k ∈ Finset.range lkeep, cVal k * (2 ^ 160) ^ k
    set M := 2 ^ (lkeep * 160)
    have htarget_lt : target < 2 ^ (lkeep * 160) := sum_lt_pow_mul 160 lkeep cVal hc_lt
    have hu_res_lt : unbiasTwosInner fkeep res.2 < 2 ^ (lkeep * 160) := by
      dsimp only [unbiasTwosInner, lkeep]
      simp only [Nat.shiftLeft_eq, one_mul, nat_and_two_pow_sub_one]
      exact Nat.mod_lt _ (by positivity)
    have hmod_eq : (unbiasTwosInner fkeep res.2 : ℤ) ≡ (target : ℤ) [ZMOD ((2 ^ (lkeep * 160) : ℕ) : ℤ)] := by
      rw [← hres]
      simp only [addCenteredTwos160CPS, withStrictNat_eq, withStrictBool_eq]
      dsimp only [unbiasTwosInner]
      simp only [repLimbMaskStrict_eq, Nat.shiftLeft_eq, one_mul, nat_and_two_pow_sub_one]
      have hbias_nt : repLimbMask lnt 160 (2 ^ 158) =
          ∑ k ∈ Finset.range lnt, (2 ^ 158) * (2 ^ 160) ^ k :=
        repLimbMask_eq_sum lnt 160 (2 ^ 158) hnt_lt (by decide)
      have hnt_eq : (unbiasTwosInner mnt ntTwos : ℤ) =
          ∑ k ∈ Finset.range lnt, (natLimb 160 (unbiasTwosInner mnt ntTwos) k : ℤ) * ((2 ^ 160 : ℕ) : ℤ) ^ k := by
        exact_mod_cast nat_eq_sum_natLimb 160 lnt (unbiasTwosInner mnt ntTwos) hnt_lt_pow
      have htarget_z : (target : ℤ) =
          (unbiasTwosInner fkeep accTwos : ℤ) +
            ((unbiasTwosInner mnt ntTwos : ℤ) - (repLimbMask lnt 160 (2 ^ 158) : ℤ)) *
              ((2 ^ (pad * 160) : ℕ) : ℤ) := by
        dsimp only [target]
        rw [Nat.cast_sum]
        simp_rw [Nat.cast_mul]
        have h1 : (∑ k ∈ Finset.range lkeep, (cVal k : ℤ) * (((2 ^ 160) ^ k : ℕ) : ℤ)) =
            (∑ k ∈ Finset.range lkeep,
              (natLimb 160 (unbiasTwosInner fkeep accTwos) k : ℤ) * ((2 ^ 160 : ℕ) : ℤ) ^ k) +
            ∑ k ∈ Finset.range lkeep,
              (if pad ≤ k ∧ k < pad + lnt then biasedLimbInner (unbiasTwosInner mnt ntTwos) (k - pad) else 0) *
                ((2 ^ 160 : ℕ) : ℤ) ^ k := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [Finset.mem_range] at hk
          rw [Nat.cast_pow (2 ^ 160) k, hc_cast k hk]; ring
        rw [h1, ← hacc_eq]
        congr 1
        have hfilt :
            (∑ k ∈ Finset.range lkeep,
              (if pad ≤ k ∧ k < pad + lnt then biasedLimbInner (unbiasTwosInner mnt ntTwos) (k - pad) else 0) *
                ((2 ^ 160 : ℕ) : ℤ) ^ k) =
            ∑ i ∈ Finset.range lnt,
              biasedLimbInner (unbiasTwosInner mnt ntTwos) i * ((2 ^ 160 : ℕ) : ℤ) ^ (pad + i) := by
          rw [← Finset.sum_filter_of_ne (p := fun k => pad ≤ k ∧ k < pad + lnt)
            (fun k _ hk => by by_contra hnot; apply hk; simp [hnot])]
          refine Finset.sum_bij (fun k _ => k - pad)
            (fun k hk => by rw [Finset.mem_filter] at hk; rw [Finset.mem_range]; omega_safe)
            (fun a ha b hb hab => by rw [Finset.mem_filter] at ha hb; omega_safe)
            (fun i hi => ⟨pad + i, Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr (by rw [Finset.mem_range] at hi; dsimp only [lkeep, lnt, pad]; omega_safe),
                by rw [Finset.mem_range] at hi; omega_safe⟩, by omega_safe⟩)
            (fun k hk => by
              rw [Finset.mem_filter] at hk
              simp only [hk.2, and_self, ↓reduceIte, Nat.add_sub_cancel' hk.2.1])
        rw [hfilt, hnt_eq, hbias_nt, Nat.cast_sum, ← Finset.sum_sub_distrib, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [biasedLimbInner]
        have hpow_p : ((2 ^ (pad * 160) : ℕ) : ℤ) = ((2 ^ 160 : ℕ) : ℤ) ^ pad := by
          rw [mul_comm pad 160, pow_mul, Nat.cast_pow]
        rw [hpow_p, pow_add]; push_cast; ring
      set uAcc := unbiasTwosInner fkeep accTwos
      set uNt := unbiasTwosInner mnt ntTwos
      have hbias_nt_lt : repLimbMask lnt 160 (2 ^ 158) < 2 ^ (lnt * 160) := by
        rw [hbias_nt]
        exact sum_lt_pow_mul 160 lnt (fun _ => 2 ^ 158) (fun _ _ => by decide)
      have hpow_le_M : 2 ^ (lnt * 160) * 2 ^ (pad * 160) ≤ M := by
        rw [← pow_add, ← Nat.add_mul]
        refine Nat.pow_le_pow_right (by decide) ?_
        dsimp only [lnt, pad, lkeep]; omega_safe
      have hsub_le_acc : repLimbMask lnt 160 (2 ^ 158) * 2 ^ (pad * 160) ≤
          accTwos + uNt * 2 ^ (pad * 160) + M :=
        calc repLimbMask lnt 160 (2 ^ 158) * 2 ^ (pad * 160)
            ≤ 2 ^ (lnt * 160) * 2 ^ (pad * 160) := Nat.mul_le_mul_right _ (le_of_lt hbias_nt_lt)
          _ ≤ M := hpow_le_M
          _ ≤ accTwos + uNt * 2 ^ (pad * 160) + M := Nat.le_add_left _ _
      have hres_mod :
          ((((accTwos + uNt * 2 ^ (pad * 160) + M -
              repLimbMask lnt 160 (2 ^ 158) * 2 ^ (pad * 160)) % M +
              repLimbMask lkeep 160 (2 ^ 158)) % M : ℕ) : ℤ) ≡
            (target : ℤ) [ZMOD (M : ℤ)] := by
        rw [htarget_z]
        have huAcc_def : (uAcc : ℤ) ≡ (accTwos : ℤ) + (repLimbMask lkeep 160 (2 ^ 158) : ℤ) [ZMOD (M : ℤ)] := by
          dsimp only [uAcc, unbiasTwosInner]
          simp only [repLimbMaskStrict_eq, Nat.shiftLeft_eq, one_mul, nat_and_two_pow_sub_one, Int.natCast_emod]
          exact Int.mod_modEq _ _
        have h1 :
            ((((accTwos + uNt * 2 ^ (pad * 160) + M -
                repLimbMask lnt 160 (2 ^ 158) * 2 ^ (pad * 160)) % M +
                repLimbMask lkeep 160 (2 ^ 158)) % M : ℕ) : ℤ) ≡
              ((accTwos : ℤ) + (uNt : ℤ) * ((2 ^ (pad * 160) : ℕ) : ℤ) + (M : ℤ) -
                (repLimbMask lnt 160 (2 ^ 158) : ℤ) * ((2 ^ (pad * 160) : ℕ) : ℤ)) +
                (repLimbMask lkeep 160 (2 ^ 158) : ℤ) [ZMOD (M : ℤ)] := by
          rw [Int.natCast_emod, Nat.cast_add, Int.natCast_emod, Nat.cast_sub hsub_le_acc]
          push_cast
          exact (Int.mod_modEq _ _).trans ((Int.mod_modEq _ _).add_right _)
        refine h1.trans ?_
        have h2 :
            (uAcc : ℤ) + ((uNt : ℤ) - (repLimbMask lnt 160 (2 ^ 158) : ℤ)) *
              ((2 ^ (pad * 160) : ℕ) : ℤ) ≡
            ((accTwos : ℤ) + (repLimbMask lkeep 160 (2 ^ 158) : ℤ)) +
              ((uNt : ℤ) - (repLimbMask lnt 160 (2 ^ 158) : ℤ)) *
                ((2 ^ (pad * 160) : ℕ) : ℤ) [ZMOD (M : ℤ)] :=
          huAcc_def.add_right _
        refine Int.ModEq.trans ?_ h2.symm
        rw [Int.modEq_iff_dvd]
        exact ⟨-1, by ring⟩
      simpa [M, pad, uNt, unbiasTwosInner, repLimbMaskStrict_eq, Nat.shiftLeft_eq, one_mul,
        nat_and_two_pow_sub_one] using hres_mod
    have hu_res_eq : unbiasTwosInner fkeep res.2 = target := by
      have h1 : (unbiasTwosInner fkeep res.2 : ℤ) % (M : ℤ) = (target : ℤ) % (M : ℤ) := hmod_eq
      rw [Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast hu_res_lt),
          Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast htarget_lt)] at h1
      exact Int.ofNat.inj h1
    have hlimb_c : natLimb 160 (unbiasTwosInner fkeep res.2) idx = cVal idx := by
      rw [hu_res_eq]
      exact natLimb_sum_pow_eq 160 lkeep (by decide) cVal hc_lt idx hidx
    rw [biasedLimbInner, hlimb_c, hc_cast idx hidx]
    unfold biasedLimbInner
    ring
  unfold evalLaurentInnerC
  have h1 :
      (∑ idx ∈ Finset.range lkeep,
        ((biasedLimbInner (unbiasTwosInner fkeep res.2) idx : ℝ) / (2 : ℝ) ^ 64 : ℂ) *
          Complex.exp (((((idx : ℤ) - (fkeep : ℤ) : ℤ) : ℝ) / 8 * y : ℝ) * Complex.I)) =
      (∑ idx ∈ Finset.range lkeep,
        ((biasedLimbInner (unbiasTwosInner fkeep accTwos) idx : ℝ) / (2 : ℝ) ^ 64 : ℂ) *
          Complex.exp (((((idx : ℤ) - (fkeep : ℤ) : ℤ) : ℝ) / 8 * y : ℝ) * Complex.I)) +
      ∑ idx ∈ Finset.range lkeep,
        (((if pad ≤ idx ∧ idx < pad + lnt then
            biasedLimbInner (unbiasTwosInner mnt ntTwos) (idx - pad) else 0 : ℤ) : ℝ) / (2 : ℝ) ^ 64 : ℂ) *
          Complex.exp (((((idx : ℤ) - (fkeep : ℤ) : ℤ) : ℝ) / 8 * y : ℝ) * Complex.I) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun idx hidx => ?_
    rw [Finset.mem_range] at hidx
    rw [hlimb_res idx hidx]
    push_cast; ring
  rw [h1]
  congr 1
  rw [← Finset.sum_filter_of_ne (p := fun k => pad ≤ k ∧ k < pad + lnt)
    (fun k _ hk => by by_contra hnot; apply hk; simp [hnot])]
  refine Finset.sum_bij (fun k _ => k - pad)
    (fun k hk => by rw [Finset.mem_filter] at hk; rw [Finset.mem_range]; omega_safe)
    (fun a ha b hb hab => by rw [Finset.mem_filter] at ha hb; omega_safe)
    (fun i hi => ⟨pad + i, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by rw [Finset.mem_range] at hi; dsimp only [lkeep, lnt, pad]; omega_safe),
        by rw [Finset.mem_range] at hi; omega_safe⟩, by omega_safe⟩)
    (fun k hk => by
      rw [Finset.mem_filter] at hk
      simp only [hk.2, and_self, ↓reduceIte]
      have hidx_eq : ((k : ℤ) - (fkeep : ℤ)) = ((k - pad : ℕ) : ℤ) - (mnt : ℤ) := by
        rw [Nat.cast_sub hk.2.1]; dsimp only [pad]; rw [Nat.cast_sub hle]; ring
      rw [hidx_eq])

lemma cauchyBound_of_lOne (aTwos ma bTwos mb : ℕ)
    (ha_pow : 2 * ma + 1 ≤ 2 ^ 10) (hb_pow : 2 * mb + 1 ≤ 2 ^ 10)
    (ha_ok : swarGuardOk (mkSwarSumSpec (2 * ma + 1) 160 158 10) (unbiasTwosInner ma aTwos) = true)
    (hb_ok : swarGuardOk (mkSwarSumSpec (2 * mb + 1) 160 158 10) (unbiasTwosInner mb bTwos) = true)
    (hmul_lt :
      swarSumAbs (mkSwarSumSpec (2 * ma + 1) 160 158 10) (unbiasTwosInner ma aTwos) *
      swarSumAbs (mkSwarSumSpec (2 * mb + 1) 160 158 10) (unbiasTwosInner mb bTwos) < 2 ^ 158) :
    ∀ k < (2 * ma + 1) + (2 * mb + 1) - 1,
      |∑ ij ∈ (Finset.range (2 * ma + 1) ×ˢ Finset.range (2 * mb + 1)).filter (fun ij => ij.1 + ij.2 = k),
        biasedLimbInner (unbiasTwosInner ma aTwos) ij.1 *
        biasedLimbInner (unbiasTwosInner mb bTwos) ij.2| < ((2 ^ 158 : ℕ) : ℤ) := by
  intro k _
  obtain ⟨_, ha_sum⟩ := swarSumAbs_sound (2 * ma + 1) 160 158 10 (unbiasTwosInner ma aTwos)
    (by decide) (by omega_safe) ha_pow (by decide) (by decide) ha_ok
  obtain ⟨_, hb_sum⟩ := swarSumAbs_sound (2 * mb + 1) 160 158 10 (unbiasTwosInner mb bTwos)
    (by decide) (by omega_safe) hb_pow (by decide) (by decide) hb_ok
  refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ?_
  have hle_prod :
      (∑ ij ∈ (Finset.range (2 * ma + 1) ×ˢ Finset.range (2 * mb + 1)).filter (fun ij => ij.1 + ij.2 = k),
        |biasedLimbInner (unbiasTwosInner ma aTwos) ij.1 *
          biasedLimbInner (unbiasTwosInner mb bTwos) ij.2|) ≤
      (∑ i ∈ Finset.range (2 * ma + 1), |biasedLimbInner (unbiasTwosInner ma aTwos) i|) *
      (∑ j ∈ Finset.range (2 * mb + 1), |biasedLimbInner (unbiasTwosInner mb bTwos) j|) := by
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => abs_nonneg _)).trans_eq ?_
    refine Finset.sum_congr rfl fun ij _ => abs_mul _ _
  refine hle_prod.trans_lt ?_
  have ha_eq : (∑ i ∈ Finset.range (2 * ma + 1), |biasedLimbInner (unbiasTwosInner ma aTwos) i|) =
      (swarSumAbs (mkSwarSumSpec (2 * ma + 1) 160 158 10) (unbiasTwosInner ma aTwos) : ℤ) := by
    rw [ha_sum]; push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [biasedLimbInner]; rw [Int.abs_eq_natAbs]; norm_cast
  have hb_eq : (∑ j ∈ Finset.range (2 * mb + 1), |biasedLimbInner (unbiasTwosInner mb bTwos) j|) =
      (swarSumAbs (mkSwarSumSpec (2 * mb + 1) 160 158 10) (unbiasTwosInner mb bTwos) : ℤ) := by
    rw [hb_sum]; push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [biasedLimbInner]; rw [Int.abs_eq_natAbs]; norm_cast
  rw [ha_eq, hb_eq]
  exact_mod_cast hmul_lt

private def setAtIntList : List ℤ → ℕ → ℤ → List ℤ
  | [], _, _ => []
  | _ :: xs, 0, v => v :: xs
  | x :: xs, i + 1, v => x :: setAtIntList xs i v

def innerZSpec : List ℤ × ℕ :=
  let sfNat : ℕ := 1 <<< 64
  let sf : ℤ := (sfNat : ℤ)
  let ellNum : ℤ := 17234670337576735171
  let ellDen : ℕ := 20000000000000000000
  let modes : List (ℕ × ℤ × ℕ) := [
    (1,  2 * ellNum * 1225, ellDen * 256),
    (3, -2 * ellNum * 245,  ellDen * 768),
    (5,  2 * ellNum * 49,   ellDen * 1280),
    (7, -2 * ellNum * 5,    ellDen * 1792),
    (6,  -91762684324025364521, 50000000000000000000),
    (12,  2630271982013917217,  6250000000000000000),
    (18, -7544371695907842207,  50000000000000000000),
    (24,  1412826035912896311,  25000000000000000000),
    (30, -1900116405707627717,  100000000000000000000),
    (36,  106820616638860551,   25000000000000000000)
  ]
  modes.foldl (fun (arr, qErr) (m, num, den) =>
    let (q, rem) := roundDivSigned (num * sf) (512 * den)
    let arrA := setAtIntList arr (36 + m) q
    let arrB := setAtIntList arrA (36 - m) (-q)
    (arrB, if rem != 0 then qErr + 2 else qErr)) (List.replicate 73 (0 : ℤ), 0)

def innerZTwos : ℕ :=
  packIntListPow2 160 (1 <<< 158) innerZSpec.1

def innerZWOne : ℕ :=
  innerZSpec.1.foldl (fun acc x => acc + x.natAbs) 0

lemma innerSeedWave_eval (y : ℝ) :
    let uZ := unbiasTwosInner 36 innerZTwos
    ‖evalLaurentInnerC 36 uZ y - Complex.I * ((innerPeriodicWave y / 256 : ℝ) : ℂ)‖ ≤
      (innerZSpec.2 : ℝ) / (2 : ℝ) ^ 64 ∧
    ‖evalLaurentInnerC 36 uZ y‖ ≤ (innerZWOne : ℝ) / (2 : ℝ) ^ 64 := by
  intro uZ
  have hlim : ∀ idx < 73, biasedLimbInner uZ idx = innerZSpec.1.getD idx 0 := by
    intro idx hidx
    have : ∀ i < 73,
        biasedLimbInner (unbiasTwosInner 36 innerZTwos) i = innerZSpec.1.getD i 0 := by
      decide +kernel
    exact this idx hidx
  have hnorm_le : ‖evalLaurentInnerC 36 uZ y‖ ≤ (innerZWOne : ℝ) / (2 : ℝ) ^ 64 := by
    refine (norm_evalLaurentInnerC_le 36 uZ y).trans ?_
    rw [← Finset.sum_div, div_le_div_iff_of_pos_right (by positivity)]
    have h1 : ∀ idx ∈ Finset.range 73,
        |(biasedLimbInner uZ idx : ℝ)| = ((innerZSpec.1.getD idx 0).natAbs : ℝ) := by
      intro idx hidx
      rw [Finset.mem_range] at hidx
      rw [hlim idx hidx, ← Int.cast_abs, Int.abs_eq_natAbs]
      rfl
    rw [show 2 * 36 + 1 = 73 from rfl, Finset.sum_congr rfl h1, ← Nat.cast_sum]
    have hsum_nat : (∑ idx ∈ Finset.range 73, (innerZSpec.1.getD idx 0).natAbs) = innerZWOne := by
      decide +kernel
    rw [hsum_nat]
  refine ⟨?_, hnorm_le⟩
  have hsym : ∀ n ≤ 36, biasedLimbInner uZ (36 - n) = -biasedLimbInner uZ (36 + n) := by
    intro n hn
    rw [hlim (36 - n) (by omega_safe), hlim (36 + n) (by omega_safe)]
    have : ∀ m ≤ 36, innerZSpec.1.getD (36 - m) 0 = -innerZSpec.1.getD (36 + m) 0 := by
      decide +kernel
    exact this n hn
  rw [evalLaurentInnerC_sym_odd hsym y]
  have hmodes :
      (innerPeriodicWave y / 256 : ℝ) =
        (innerHarmonicAmp 0 / 256) * Real.sin ((1 : ℝ) * (y / 8)) +
        (innerHarmonicAmp 1 / 256) * Real.sin ((3 : ℝ) * (y / 8)) +
        (innerHarmonicAmp 2 / 256) * Real.sin ((5 : ℝ) * (y / 8)) +
        (innerHarmonicAmp 3 / 256) * Real.sin ((7 : ℝ) * (y / 8)) +
        (innerHarmonicAmp 4 / 256) * Real.sin ((6 : ℝ) * (y / 8)) +
        (innerHarmonicAmp 5 / 256) * Real.sin ((12 : ℝ) * (y / 8)) +
        (innerHarmonicAmp 6 / 256) * Real.sin ((18 : ℝ) * (y / 8)) +
        (innerHarmonicAmp 7 / 256) * Real.sin ((24 : ℝ) * (y / 8)) +
        (innerHarmonicAmp 8 / 256) * Real.sin ((30 : ℝ) * (y / 8)) +
        (innerHarmonicAmp 9 / 256) * Real.sin ((36 : ℝ) * (y / 8)) := by
    unfold innerPeriodicWave sinePolyDeriv
    simp only [pow_zero, mul_one, trigPhase, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add]
    simp only [show ∀ a : ℝ, a * (y / 8) = (a / 8) * y from fun a => by ring]
    norm_num [innerHarmonicFreq]
    ring
  rw [hmodes, ← mul_sub, norm_mul, Complex.norm_I, one_mul, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]
  let activeModes : Finset ℕ := {1, 3, 5, 7, 6, 12, 18, 24, 30, 36}
  let exactAmp : ℕ → ℝ := fun n =>
    if n = 1 then innerHarmonicAmp 0 / 256
    else if n = 3 then innerHarmonicAmp 1 / 256
    else if n = 5 then innerHarmonicAmp 2 / 256
    else if n = 7 then innerHarmonicAmp 3 / 256
    else if n = 6 then innerHarmonicAmp 4 / 256
    else if n = 12 then innerHarmonicAmp 5 / 256
    else if n = 18 then innerHarmonicAmp 6 / 256
    else if n = 24 then innerHarmonicAmp 7 / 256
    else if n = 30 then innerHarmonicAmp 8 / 256
    else innerHarmonicAmp 9 / 256
  have heval_sum :
      (∑ n ∈ Finset.Icc 1 36,
        (2 * (biasedLimbInner uZ (36 + n) : ℝ) / (2 : ℝ) ^ 64) * Real.sin ((n : ℝ) * (y / 8))) -
      ((innerHarmonicAmp 0 / 256) * Real.sin ((1 : ℝ) * (y / 8)) +
       (innerHarmonicAmp 1 / 256) * Real.sin ((3 : ℝ) * (y / 8)) +
       (innerHarmonicAmp 2 / 256) * Real.sin ((5 : ℝ) * (y / 8)) +
       (innerHarmonicAmp 3 / 256) * Real.sin ((7 : ℝ) * (y / 8)) +
       (innerHarmonicAmp 4 / 256) * Real.sin ((6 : ℝ) * (y / 8)) +
       (innerHarmonicAmp 5 / 256) * Real.sin ((12 : ℝ) * (y / 8)) +
       (innerHarmonicAmp 6 / 256) * Real.sin ((18 : ℝ) * (y / 8)) +
       (innerHarmonicAmp 7 / 256) * Real.sin ((24 : ℝ) * (y / 8)) +
       (innerHarmonicAmp 8 / 256) * Real.sin ((30 : ℝ) * (y / 8)) +
       (innerHarmonicAmp 9 / 256) * Real.sin ((36 : ℝ) * (y / 8))) =
      ∑ n ∈ activeModes,
        ((2 * (biasedLimbInner uZ (36 + n) : ℝ) / (2 : ℝ) ^ 64) - exactAmp n) *
          Real.sin ((n : ℝ) * (y / 8)) := by
    have hzero : ∀ n ∈ Finset.Icc 1 36, n ∉ activeModes → biasedLimbInner uZ (36 + n) = 0 := by
      intro n hn hnot
      rw [Finset.mem_Icc] at hn
      rw [hlim (36 + n) (by omega_safe)]
      have : ∀ m ∈ Finset.Icc 1 36, m ∉ ({1, 3, 5, 7, 6, 12, 18, 24, 30, 36} : Finset ℕ) →
          innerZSpec.1.getD (36 + m) 0 = 0 := by
        decide
      exact this n (Finset.mem_Icc.mpr hn) hnot
    rw [← Finset.sum_subset (s₁ := activeModes) (by decide)
      (fun n hn hnot => by simp [hzero n hn hnot])]
    dsimp only [activeModes, exactAmp]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      Nat.reduceEqDiff, or_self, not_false_eq_true, ↓reduceIte, Nat.cast_one, Nat.cast_ofNat]
    ring
  rw [heval_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ n ∈ activeModes,
      |((2 * (biasedLimbInner uZ (36 + n) : ℝ) / (2 : ℝ) ^ 64) - exactAmp n) *
        Real.sin ((n : ℝ) * (y / 8))| ≤ 1 / (2 : ℝ) ^ 64 := by
    intro n hn
    rw [abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans ?_
    have hval : biasedLimbInner uZ (36 + n) = innerZSpec.1.getD (36 + n) 0 :=
      hlim (36 + n) (by fin_cases hn <;> decide)
    rw [hval]
    fin_cases hn <;>
      dsimp only [exactAmp, innerHarmonicAmp, pengLinearCoeff, ramp8PiCoeff, pengInnerAmp] <;>
      norm_num [innerZSpec, setAtIntList, roundDivSigned]
  have h10 : (∑ _n ∈ activeModes, (1 : ℝ) / (2 : ℝ) ^ 64) = 10 / (2 : ℝ) ^ 64 := by
    simp [activeModes]
    norm_num
  have hq20 : (innerZSpec.2 : ℝ) = 20 := by
    have : innerZSpec.2 = 20 := by decide
    rw [this]; norm_num
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [h10, hq20]
  norm_num

def runInnerSqPure : ℕ → ℕ → ℕ → Bool → Bool × ℕ × ℕ
  | 0, eCur, errCur, gAcc => (gAcc, eCur, errCur)
  | rem + 1, eCur, errCur, gAcc =>
      let sfNat := 1 <<< 64
      sumAbsTwos160CPS 160 eCur fun gE w1Ec =>
      convInnerSeedCPS eCur 160 eCur 160 160 1 fun gSq eNext _ eSq =>
      let errNext := (errCur * (sfNat + w1Ec) + sfNat - 1) / sfNat + eSq
      runInnerSqPure rem eNext errNext (gAcc && gE && gSq && (w1Ec < (1 <<< 70)))

def runInnerTayPure : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool → Bool × ℕ × ℕ
  | 0, _, _, _, acc, errTe, sumErrT, gAcc =>
      runInnerSqPure 6 acc (errTe + 1000) (gAcc && decide (sumErrT + 185 ≤ errTe + 1000))
  | rem + 1, m, term, mTerm, acc, errT, sumErrT, gAcc =>
      let sfNat := 1 <<< 64
      let w1Z0 := innerZWOne
      let z0QErr := innerZSpec.2
      sumAbsTwos160CPS mTerm term fun gTW termW1 =>
      convInnerSeedCPS term mTerm innerZTwos 36 160 m fun gC nt mNt eS =>
      let errT' := (errT * w1Z0 + z0QErr * termW1 + z0QErr * errT + m * sfNat - 1) /
        (m * sfNat) + eS
      sumAbsTwos160CPS 160 acc fun gA w1A =>
      sumAbsTwos160CPS mNt nt fun gN w1N =>
      addCenteredTwos160CPS 160 mNt acc nt fun gAdd acc' =>
      let okStep := gTW && decide (termW1 * w1Z0 < 2 ^ 158) && gC &&
        gA && decide (w1A < 2 ^ 157) && gN && decide (w1N < 2 ^ 157) && gAdd
      runInnerTayPure rem (m + 1) nt mNt acc' errT' (sumErrT + errT') (gAcc && okStep)

def checkInnerSeedPure : Bool :=
  let sfNat := 1 <<< 64
  sumAbsTwos160CPS 36 innerZTwos fun gZ wZ =>
  addCenteredTwos160CPS 160 0 0 sfNat fun gZero accZero =>
  let res := runInnerTayPure 8 1 sfNat 0 accZero 0 0 (gZero && gZ && (wZ == innerZWOne))
  res.1 && (res.2.1 == innerSeedE1Twos321) && (res.2.2 == innerSeedErrE1)

theorem innerSeedPure_ok : checkInnerSeedPure = true := by
  decide +kernel

lemma runInnerSqPure_flag :
    ∀ (r eC errC : ℕ) (gS : Bool), (runInnerSqPure r eC errC gS).1 = true → gS = true
  | 0, _, _, gS, h => h
  | r + 1, eC, errC, gS, h => by
      simp only [runInnerSqPure] at h
      rw [sumAbsTwos160CPS_eta, convInnerSeedCPS_eta] at h
      have hsub := runInnerSqPure_flag r _ _ _ h
      simp only [Bool.and_eq_true] at hsub
      exact hsub.1.1.1

lemma runInnerTayPure_flag :
    ∀ (r m t mt a e se : ℕ) (g : Bool), (runInnerTayPure r m t mt a e se g).1 = true → g = true
  | 0, _, _, _, a, e, se, g, h => by
      simp only [runInnerTayPure] at h
      have hsub := runInnerSqPure_flag 6 a (e + 1000) _ h
      simp only [Bool.and_eq_true] at hsub
      exact hsub.1
  | r + 1, m, t, mt, a, e, se, g, h => by
      simp only [runInnerTayPure] at h
      rw [sumAbsTwos160CPS_eta, convInnerSeedCPS_eta, sumAbsTwos160CPS_eta,
        sumAbsTwos160CPS_eta, addCenteredTwos160CPS_eta] at h
      have hsub := runInnerTayPure_flag r (m + 1) _ _ _ _ _ _ h
      simp only [Bool.and_eq_true] at hsub
      exact hsub.1

lemma unbiasTwosInner_160_zero_facts :
    (∀ idx < 321, biasedLimbInner (unbiasTwosInner 160 0) idx = 0) ∧
    (∀ idx < 321, natLimb 160 (unbiasTwosInner 160 0) idx < 2 ^ 159) := by
  have hbias_eq := repLimbMask_eq_sum 321 160 (2 ^ 158) (by decide) (by decide)
  have hbias_lt : repLimbMask 321 160 (2 ^ 158) < 2 ^ (321 * 160) := by
    rw [hbias_eq]; exact sum_lt_pow_mul 160 321 (fun _ => 2 ^ 158) (fun _ _ => by decide)
  refine ⟨fun idx hidx => ?_, fun idx hidx => ?_⟩
  · dsimp only [unbiasTwosInner, biasedLimbInner]
    simp only [zero_add, repLimbMaskStrict_eq, Nat.shiftLeft_eq, one_mul, nat_and_two_pow_sub_one]
    rw [Nat.mod_eq_of_lt hbias_lt, hbias_eq,
      natLimb_sum_pow_eq 160 321 (by decide) (fun _ => 2 ^ 158) (fun _ _ => by decide) idx hidx]
    ring
  · dsimp only [unbiasTwosInner]
    simp only [zero_add, repLimbMaskStrict_eq, Nat.shiftLeft_eq, one_mul, nat_and_two_pow_sub_one]
    rw [Nat.mod_eq_of_lt hbias_lt, hbias_eq,
      natLimb_sum_pow_eq 160 321 (by decide) (fun _ => 2 ^ 158) (fun _ _ => by decide) idx hidx]
    decide

lemma runInnerSqPure_zero (eCur errCur : ℕ) (gAcc : Bool) :
    runInnerSqPure 0 eCur errCur gAcc = (gAcc, eCur, errCur) := rfl

lemma runInnerSqPure_succ (rem eCur errCur : ℕ) (gAcc : Bool) :
    runInnerSqPure (rem + 1) eCur errCur gAcc =
      (let sfNat := 1 <<< 64
       sumAbsTwos160CPS 160 eCur fun gE w1Ec =>
       convInnerSeedCPS eCur 160 eCur 160 160 1 fun gSq eNext _ eSq =>
       let errNext := (errCur * (sfNat + w1Ec) + sfNat - 1) / sfNat + eSq
       runInnerSqPure rem eNext errNext (gAcc && gE && gSq && (w1Ec < (1 <<< 70)))) := rfl

lemma runInnerTayPure_zero (m term mTerm acc errTe sumErrT : ℕ) (gAcc : Bool) :
    runInnerTayPure 0 m term mTerm acc errTe sumErrT gAcc =
      runInnerSqPure 6 acc (errTe + 1000) (gAcc && decide (sumErrT + 185 ≤ errTe + 1000)) := rfl

lemma runInnerTayPure_succ (rem m term mTerm acc errT sumErrT : ℕ) (gAcc : Bool) :
    runInnerTayPure (rem + 1) m term mTerm acc errT sumErrT gAcc =
      (let sfNat := 1 <<< 64
       let w1Z0 := innerZWOne
       let z0QErr := innerZSpec.2
       sumAbsTwos160CPS mTerm term fun gTW termW1 =>
       convInnerSeedCPS term mTerm innerZTwos 36 160 m fun gC nt mNt eS =>
       let errT' := (errT * w1Z0 + z0QErr * termW1 + z0QErr * errT + m * sfNat - 1) /
         (m * sfNat) + eS
       sumAbsTwos160CPS 160 acc fun gA w1A =>
       sumAbsTwos160CPS mNt nt fun gN w1N =>
       addCenteredTwos160CPS 160 mNt acc nt fun gAdd acc' =>
       let okStep := gTW && decide (termW1 * w1Z0 < 2 ^ 158) && gC &&
         gA && decide (w1A < 2 ^ 157) && gN && decide (w1N < 2 ^ 157) && gAdd
       runInnerTayPure rem (m + 1) nt mNt acc' errT' (sumErrT + errT') (gAcc && okStep)) := rfl

lemma biasedLimbInner_unbiasTwosInner_zero_sf :
    biasedLimbInner (unbiasTwosInner 0 (1 <<< 64)) 0 = 2 ^ 64 := by
  decide +kernel


end

end TruthMines.RealGrothendieckConstant
