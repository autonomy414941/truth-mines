import TruthMines.UnitDistanceDensity4D.IntervalSoundness
import TruthMines.UnitDistanceDensity2D.BesselKernels
import TruthMines.UnitDistanceDensity2D.CertificateOriginResonanceBand
import TruthMines.UnitDistanceDensity2D.CertificateMidOscillationBand
import TruthMines.UnitDistanceDensity2D.CertificatePreAsymptoticBand
import TruthMines.UnitDistanceDensity2D.CertificateFarAsymptoticBand

/-!
# Soundness of the Radial Bessel `J₀` Dyadic Chain and Asymptotic Tail Verifier for `X₃₁`

Connects the pure-kernel fixed-point checks in `ProfileChecker.lean`, `CertificateData.lean`,
and the four frequency-band certificates to real analysis over `ℝ`, proving
`∀ t : ℝ, 0 ≤ t → 0 ≤ radialExcess2D t`.
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity2D

open TruthMines.UnitDistanceDensity4D

noncomputable section

theorem besselJ_zero_2d_eq_4d (x : ℝ) :
    TruthMines.UnitDistanceDensity2D.besselJ 0 x =
      TruthMines.UnitDistanceDensity4D.besselJ 0 x := by
  unfold TruthMines.UnitDistanceDensity2D.besselJ TruthMines.UnitDistanceDensity4D.besselJ
  simp

def QQuad4.toReal144 (q : QQuad4) : ℝ :=
  ((q.a : ℝ) + (q.b : ℝ) * Real.sqrt 3 + (q.c : ℝ) * Real.sqrt 11 +
    (q.d : ℝ) * Real.sqrt 33) / 144

def radR2 (e : RadiusEntry2D) : ℝ :=
  (QQuad4.mk e.qa e.qb e.qc e.qd).toReal144

def radR (e : RadiusEntry2D) : ℝ :=
  Real.sqrt (radR2 e)

def radW (e : RadiusEntry2D) : ℝ :=
  if e.wNeg then -(e.wMag : ℝ) else (e.wMag : ℝ)

private lemma le_of_pow_four_le {a b : ℝ} (_ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 4 ≤ b ^ 4) :
    a ≤ b := by
  have h2 : a ^ 2 ≤ b ^ 2 := by nlinarith [sq_nonneg a, sq_nonneg b]
  nlinarith

private lemma checkQuadSqrt80_sound {m sLo : Nat} (h : checkQuadSqrt80 m sLo = true) :
    (sLo : ℝ) ≤ (SHIFT80_2D : ℝ) * Real.sqrt (m : ℝ) ∧
    (SHIFT80_2D : ℝ) * Real.sqrt (m : ℝ) ≤ (sLo : ℝ) + 1 := by
  unfold checkQuadSqrt80 at h
  simp only [Bool.and_eq_true, Nat.ble_eq, nat_mul_def, nat_add_def] at h
  have h1 : (sLo : ℝ) * (sLo : ℝ) ≤ (m : ℝ) * (SHIFT160_2D : ℝ) := by exact_mod_cast h.1
  have h2 : (m : ℝ) * (SHIFT160_2D : ℝ) + 1 ≤ ((sLo : ℝ) + 1) * ((sLo : ℝ) + 1) := by
    exact_mod_cast h.2
  have hsh : (SHIFT160_2D : ℝ) = (SHIFT80_2D : ℝ) ^ 2 := by
    unfold SHIFT160_2D SHIFT80_2D; norm_num
  have hsq : (m : ℝ) * (SHIFT160_2D : ℝ) = ((SHIFT80_2D : ℝ) * Real.sqrt (m : ℝ)) ^ 2 := by
    rw [hsh, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m), mul_comm]
  rw [hsq] at h1 h2
  have hnn : 0 ≤ (SHIFT80_2D : ℝ) * Real.sqrt (m : ℝ) := by unfold SHIFT80_2D; positivity
  have hs0 : 0 ≤ (sLo : ℝ) := Nat.cast_nonneg sLo
  constructor <;> nlinarith

private lemma quadBounds80_sound (qa qb qc qd : Int) (hq : checkAllQuadSqrts80 = true) :
    let lh := quadBounds80 qa qb qc qd
    (lh.1 : ℝ) ≤ 144 * (SHIFT80_2D : ℝ) * (QQuad4.mk qa qb qc qd).toReal144 ∧
    144 * (SHIFT80_2D : ℝ) * (QQuad4.mk qa qb qc qd).toReal144 ≤ (lh.2 : ℝ) := by
  unfold checkAllQuadSqrts80 at hq
  simp only [Bool.and_eq_true] at hq
  have h3 := checkQuadSqrt80_sound hq.1.1
  have h11 := checkQuadSqrt80_sound hq.1.2
  have h33 := checkQuadSqrt80_sound hq.2
  simp only [Nat.cast_ofNat] at h3 h11 h33
  have step (c : Int) (sLo : Nat) (p : Int × Int) {r X : ℝ}
      (hr0 : (sLo : ℝ) ≤ r) (hr1 : r ≤ (sLo : ℝ) + 1)
      (hX0 : (p.1 : ℝ) ≤ X) (hX1 : X ≤ (p.2 : ℝ)) :
      let q : Int × Int :=
        if decide (0 ≤ c) then (p.1 + c * Int.ofNat sLo, p.2 + c * Int.ofNat (Nat.add sLo 1))
        else (p.1 + c * Int.ofNat (Nat.add sLo 1), p.2 + c * Int.ofNat sLo)
      (q.1 : ℝ) ≤ X + (c : ℝ) * r ∧ X + (c : ℝ) * r ≤ (q.2 : ℝ) := by
    intro q
    by_cases hc : 0 ≤ c
    · have hcr : (0 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
      dsimp only [q]
      simp only [decide_eq_true hc, ↓reduceIte, nat_add_def, Int.ofNat_eq_natCast,
        Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_add, Nat.cast_one]
      push_cast
      exact ⟨by nlinarith, by nlinarith⟩
    · have hcr : (c : ℝ) ≤ 0 := by exact_mod_cast (Int.le_of_lt (Int.not_le.mp hc))
      dsimp only [q]
      simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte, nat_add_def, Int.ofNat_eq_natCast,
        Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_add, Nat.cast_one]
      push_cast
      exact ⟨by nlinarith, by nlinarith⟩
  unfold quadBounds80 QQuad4.toReal144
  dsimp only
  have hbase : 144 * (SHIFT80_2D : ℝ) *
      (((qa : ℝ) + (qb : ℝ) * Real.sqrt 3 + (qc : ℝ) * Real.sqrt 11 + (qd : ℝ) * Real.sqrt 33) / 144) =
      (qa : ℝ) * (SHIFT80_2D : ℝ) +
      (qb : ℝ) * ((SHIFT80_2D : ℝ) * Real.sqrt 3) +
      (qc : ℝ) * ((SHIFT80_2D : ℝ) * Real.sqrt 11) +
      (qd : ℝ) * ((SHIFT80_2D : ℝ) * Real.sqrt 33) := by ring
  rw [hbase]
  let p0 : Int × Int := (qa * Int.ofNat SHIFT80_2D, qa * Int.ofNat SHIFT80_2D)
  have hp0 : (p0.1 : ℝ) ≤ (qa : ℝ) * (SHIFT80_2D : ℝ) ∧
             (qa : ℝ) * (SHIFT80_2D : ℝ) ≤ (p0.2 : ℝ) := by simp [p0]
  have s1 := step qb SQRT3_LO80 p0 h3.1 h3.2 hp0.1 hp0.2
  have s2 := step qc SQRT11_LO80 _ h11.1 h11.2 s1.1 s1.2
  exact step qd SQRT33_LO80 _ h33.1 h33.2 s2.1 s2.2

structure RadiusSound2D (qExp : QQuad4) (wExp : Bool × Nat) (e : RadiusEntry2D) : Prop where
  q_eq : QQuad4.mk e.qa e.qb e.qc e.qd = qExp
  w_eq : (e.wNeg, e.wMag) = wExp
  r2_pos : 0 < radR2 e
  r_pos : 0 < radR e
  r2Lo64_le : (e.r2Lo64 : ℝ) ≤ (2 : ℝ) ^ 64 * radR2 e
  le_r2Lo64_1 : (2 : ℝ) ^ 64 * radR2 e ≤ (e.r2Lo64 : ℝ) + 1
  rHi_le : (e.rHi : ℝ) ≤ (B_HI : ℝ) * radR e
  le_rHi1 : (B_HI : ℝ) * radR e ≤ (e.rHi : ℝ) + 1
  tail_ge_four : 4 ≤ radR e * 4096
  w12_pos : 1 ≤ e.w12Lo
  w12_le_ub : e.w12Lo ≤ e.w12Ub
  w12_le : (e.w12Lo : ℝ) ≤ (2 : ℝ) ^ 20 * ((e.wMag : ℝ) / Real.sqrt (radR e))
  le_w12 : (2 : ℝ) ^ 20 * ((e.wMag : ℝ) / Real.sqrt (radR e)) ≤ (e.w12Ub : ℝ)
  w32_pos : 1 ≤ e.w32Lo
  w32_le_ub : e.w32Lo ≤ e.w32Ub
  w32_le : (e.w32Lo : ℝ) ≤ (2 : ℝ) ^ 24 * (2 * (e.wMag : ℝ) / (radR e * Real.sqrt (radR e)))
  le_w32 : (2 : ℝ) ^ 24 * (2 * (e.wMag : ℝ) / (radR e * Real.sqrt (radR e))) ≤ (e.w32Ub : ℝ)
  curvMax_ge : (e.wMag : ℝ) * (radR e) ^ 2 ≤ (e.curvMaxUb : ℝ)
  curvDec_ge : (2 : ℝ) ^ 18 * ((5 / 4 : ℝ) * (e.wMag : ℝ) * (radR e * Real.sqrt (radR e))) ≤
    (e.curvDecayUb : ℝ)

theorem checkRadiusEntry2D_sound {qExp : QQuad4} {wExp : Bool × Nat} {e : RadiusEntry2D}
    (hq80 : checkAllQuadSqrts80 = true)
    (h : checkRadiusEntry2D qExp wExp e = true) :
    RadiusSound2D qExp wExp e := by
  have hqb := quadBounds80_sound e.qa e.qb e.qc e.qd hq80
  unfold checkRadiusEntry2D at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨hmatchQ, hposOk⟩, hr2Ok⟩, hrHiOk⟩, hw12Ok⟩, hw32Ok⟩, hcurvMaxOk⟩, hcurvDecOk⟩
  simp only [decide_eq_true_eq, Nat.beq_eq] at hmatchQ
  rcases hmatchQ with ⟨⟨⟨⟨⟨hqa, hqb_eq⟩, hqc⟩, hqd⟩, hwneg⟩, hwmag⟩
  simp only [decide_eq_true_eq, Nat.ble_eq] at hposOk
  rcases hposOk with ⟨⟨⟨⟨hloI, hhiI⟩, hnum1⟩, _hnum_le⟩, _hw1⟩
  simp only [Nat.ble_eq, nat_mul_def, nat_add_def] at hr2Ok hrHiOk hw12Ok hw32Ok hcurvMaxOk hcurvDecOk
  rcases hr2Ok with ⟨hr2_lo, hr2_hi⟩
  rcases hrHiOk with ⟨⟨hrHi_lo, hrHi_hi⟩, htail4⟩
  rcases hw12Ok with ⟨⟨⟨hw12_1, hw12_ord⟩, hw12_lo⟩, hw12_hi⟩
  rcases hw32Ok with ⟨⟨⟨hw32_1, hw32_ord⟩, hw32_lo⟩, hw32_hi⟩
  have hq_eq : QQuad4.mk e.qa e.qb e.qc e.qd = qExp := by cases qExp; simp_all
  have hw_eq : (e.wNeg, e.wMag) = wExp := by
    rcases wExp with ⟨wn, wm⟩
    have hwn : e.wNeg = wn := by
      revert hwneg; unfold boolEqB; cases e.wNeg <;> cases wn <;> intro h <;> simp at h ⊢
    simp [hwn, hwmag]
  let numLo := (quadBounds80 e.qa e.qb e.qc e.qd).1.toNat
  let numHi := (quadBounds80 e.qa e.qb e.qc e.qd).2.toNat
  have hnumLo_R : (numLo : ℝ) ≤ 144 * (SHIFT80_2D : ℝ) * radR2 e := by
    have : ((quadBounds80 e.qa e.qb e.qc e.qd).1 : ℝ) = (numLo : ℝ) := by
      rw [← hloI, Int.ofNat_eq_natCast, Int.cast_natCast]
    unfold radR2; linarith [hqb.1]
  have hnumHi_R : 144 * (SHIFT80_2D : ℝ) * radR2 e ≤ (numHi : ℝ) := by
    have : ((quadBounds80 e.qa e.qb e.qc e.qd).2 : ℝ) = (numHi : ℝ) := by
      rw [← hhiI, Int.ofNat_eq_natCast, Int.cast_natCast]
    unfold radR2; linarith [hqb.2]
  have hsh80_val : (SHIFT80_2D : ℝ) = (2 : ℝ) ^ 80 := by unfold SHIFT80_2D; norm_num
  have hr2_pos : 0 < radR2 e := by
    have h1 : (1 : ℝ) ≤ (numLo : ℝ) := by exact_mod_cast hnum1
    rw [hsh80_val] at hnumLo_R; linarith
  have hr_pos : 0 < radR e := Real.sqrt_pos.mpr hr2_pos
  have hr_sq : (radR e) ^ 2 = radR2 e := Real.sq_sqrt hr2_pos.le
  have hr2Lo64_le : (e.r2Lo64 : ℝ) ≤ (2 : ℝ) ^ 64 * radR2 e := by
    have hr : (9437184 : ℝ) * (e.r2Lo64 : ℝ) ≤ (numLo : ℝ) := by exact_mod_cast hr2_lo
    rw [hsh80_val] at hnumLo_R; linarith
  have hle_r2Lo64_1 : (2 : ℝ) ^ 64 * radR2 e ≤ (e.r2Lo64 : ℝ) + 1 := by
    have hr : (numHi : ℝ) ≤ (9437184 : ℝ) * ((e.r2Lo64 : ℝ) + 1) := by exact_mod_cast hr2_hi
    rw [hsh80_val] at hnumHi_R; linarith
  have hBHI_val : (B_HI : ℝ) = (2 : ℝ) ^ 48 := by unfold B_HI; norm_num
  have hrHi_le : (e.rHi : ℝ) ≤ (B_HI : ℝ) * radR e := by
    have hr : 144 * ((e.rHi : ℝ) * (e.rHi : ℝ)) ≤ (numLo : ℝ) * 65536 := by exact_mod_cast hrHi_lo
    have hsq : 144 * (((B_HI : ℝ) * radR e) ^ 2) = 144 * (SHIFT80_2D : ℝ) * radR2 e * 65536 := by
      rw [mul_pow, hr_sq, hBHI_val, hsh80_val]; ring
    have hle2 : (e.rHi : ℝ) ^ 2 ≤ ((B_HI : ℝ) * radR e) ^ 2 := by nlinarith
    have hnn : 0 ≤ (B_HI : ℝ) * radR e := by positivity
    nlinarith [(by positivity : (0 : ℝ) ≤ e.rHi)]
  have hle_rHi1 : (B_HI : ℝ) * radR e ≤ (e.rHi : ℝ) + 1 := by
    have hr : (numHi : ℝ) * 65536 ≤ 144 * (((e.rHi : ℝ) + 1) * ((e.rHi : ℝ) + 1)) := by
      exact_mod_cast hrHi_hi
    have hsq : 144 * (((B_HI : ℝ) * radR e) ^ 2) = 144 * (SHIFT80_2D : ℝ) * radR2 e * 65536 := by
      rw [mul_pow, hr_sq, hBHI_val, hsh80_val]; ring
    have hle2 : ((B_HI : ℝ) * radR e) ^ 2 ≤ ((e.rHi : ℝ) + 1) ^ 2 := by nlinarith
    have hnn : 0 ≤ (e.rHi : ℝ) + 1 := by positivity
    nlinarith
  have htail_ge_four : 4 ≤ radR e * 4096 := by
    have htR : (B_HI : ℝ) ≤ 1024 * (e.rHi : ℝ) := by exact_mod_cast htail4
    rw [hBHI_val] at htR hrHi_le; linarith
  have hpow4_cast (n : Nat) : ((pow4Nat n : Nat) : ℝ) = (n : ℝ) ^ 4 := by
    unfold pow4Nat; rw [nat_mul_def, nat_mul_def]; push_cast; ring
  have hpow3_cast (n : Nat) : ((pow3Nat n : Nat) : ℝ) = (n : ℝ) ^ 3 := by
    unfold pow3Nat; rw [nat_mul_def, nat_mul_def]; push_cast; ring
  have hsqr_pow4 : (Real.sqrt (radR e)) ^ 4 = radR2 e := by
    have h1 : (Real.sqrt (radR e)) ^ 2 = radR e := Real.sq_sqrt hr_pos.le
    calc (Real.sqrt (radR e)) ^ 4 = ((Real.sqrt (radR e)) ^ 2) ^ 2 := by ring
      _ = (radR e) ^ 2 := by rw [h1]
      _ = radR2 e := hr_sq
  have hr32_pow4 : (radR e * Real.sqrt (radR e)) ^ 4 = (radR2 e) ^ 3 := by
    rw [mul_pow, hsqr_pow4]
    calc (radR e) ^ 4 * radR2 e = ((radR e) ^ 2) ^ 2 * radR2 e := by ring
      _ = (radR2 e) ^ 3 := by rw [hr_sq]; ring
  have hsh160_val : (SHIFT160_2D : ℝ) = (2 : ℝ) ^ 160 := by unfold SHIFT160_2D; norm_num
  have hconst32 : (2985984 : ℝ) * (SHIFT340_2D : ℝ) =
      ((2 : ℝ) ^ 24) ^ 4 * (2 : ℝ) ^ 4 * ((144 : ℝ) * (SHIFT80_2D : ℝ)) ^ 3 := by
    have h : 2985984 * SHIFT340_2D = (2 ^ 24) ^ 4 * 2 ^ 4 * (144 * SHIFT80_2D) ^ 3 := by decide
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using congrArg (Nat.cast (R := ℝ)) h
  have hconstDec : ((144 : ℝ) * (SHIFT80_2D : ℝ)) ^ 3 =
      (2985984 : ℝ) * (SHIFT176_2D : ℝ) * ((2 : ℝ) ^ 16) ^ 4 := by
    have h : (144 * SHIFT80_2D) ^ 3 = 2985984 * SHIFT176_2D * (2 ^ 16) ^ 4 := by decide
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using congrArg (Nat.cast (R := ℝ)) h
  have hw12_le : (e.w12Lo : ℝ) ≤ (2 : ℝ) ^ 20 * ((e.wMag : ℝ) / Real.sqrt (radR e)) := by
    refine le_of_pow_four_le (Nat.cast_nonneg _) (by positivity) ?_
    have hr : (e.w12Lo : ℝ) ^ 4 * (numHi : ℝ) ≤ 144 * (SHIFT160_2D : ℝ) * (e.wMag : ℝ) ^ 4 := by
      have : ((pow4Nat e.w12Lo * numHi : Nat) : ℝ) ≤
          ((144 * SHIFT160_2D * pow4Nat e.wMag : Nat) : ℝ) := by exact_mod_cast hw12_lo
      simpa only [Nat.cast_mul, hpow4_cast, Nat.cast_ofNat] using this
    rw [mul_pow, div_pow, hsqr_pow4, ← mul_div_assoc, le_div_iff₀ hr2_pos]
    have hm := mul_le_mul_of_nonneg_left hnumHi_R (pow_nonneg (Nat.cast_nonneg e.w12Lo) 4)
    rw [hsh80_val] at hm; rw [hsh160_val] at hr; linarith
  have hle_w12 : (2 : ℝ) ^ 20 * ((e.wMag : ℝ) / Real.sqrt (radR e)) ≤ (e.w12Ub : ℝ) := by
    refine le_of_pow_four_le (by positivity) (Nat.cast_nonneg _) ?_
    have hr : 144 * (SHIFT160_2D : ℝ) * (e.wMag : ℝ) ^ 4 ≤ (e.w12Ub : ℝ) ^ 4 * (numLo : ℝ) := by
      have : ((144 * SHIFT160_2D * pow4Nat e.wMag : Nat) : ℝ) ≤
          ((pow4Nat e.w12Ub * numLo : Nat) : ℝ) := by exact_mod_cast hw12_hi
      simpa only [Nat.cast_mul, hpow4_cast, Nat.cast_ofNat] using this
    rw [mul_pow, div_pow, hsqr_pow4, ← mul_div_assoc, div_le_iff₀ hr2_pos]
    have hm := mul_le_mul_of_nonneg_left hnumLo_R (pow_nonneg (Nat.cast_nonneg e.w12Ub) 4)
    rw [hsh80_val] at hm; rw [hsh160_val] at hr; linarith
  have hnumHi3 : ((144 : ℝ) * (SHIFT80_2D : ℝ)) ^ 3 * (radR2 e) ^ 3 ≤ (numHi : ℝ) ^ 3 := by
    calc ((144 : ℝ) * (SHIFT80_2D : ℝ)) ^ 3 * (radR2 e) ^ 3
      _ = (144 * (SHIFT80_2D : ℝ) * radR2 e) ^ 3 := by ring
      _ ≤ (numHi : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hnumHi_R 3
  have hnumLo3 : (numLo : ℝ) ^ 3 ≤ ((144 : ℝ) * (SHIFT80_2D : ℝ)) ^ 3 * (radR2 e) ^ 3 := by
    calc (numLo : ℝ) ^ 3
      _ ≤ (144 * (SHIFT80_2D : ℝ) * radR2 e) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hnumLo_R 3
      _ = ((144 : ℝ) * (SHIFT80_2D : ℝ)) ^ 3 * (radR2 e) ^ 3 := by ring
  have hr2_3_pos : 0 < (radR2 e) ^ 3 := pow_pos hr2_pos 3
  have h144sh_pos : 0 < ((144 : ℝ) * (SHIFT80_2D : ℝ)) ^ 3 := by unfold SHIFT80_2D; positivity
  have hw32_le : (e.w32Lo : ℝ) ≤
      (2 : ℝ) ^ 24 * (2 * (e.wMag : ℝ) / (radR e * Real.sqrt (radR e))) := by
    refine le_of_pow_four_le (Nat.cast_nonneg _) (by positivity) ?_
    have hr : (e.w32Lo : ℝ) ^ 4 * (numHi : ℝ) ^ 3 ≤
        2985984 * (SHIFT340_2D : ℝ) * (e.wMag : ℝ) ^ 4 := by
      have : ((pow4Nat e.w32Lo * pow3Nat numHi : Nat) : ℝ) ≤
          ((2985984 * SHIFT340_2D * pow4Nat e.wMag : Nat) : ℝ) := by exact_mod_cast hw32_lo
      simpa only [Nat.cast_mul, hpow4_cast, hpow3_cast, Nat.cast_ofNat] using this
    rw [mul_pow, div_pow, mul_pow, hr32_pow4, ← mul_div_assoc, le_div_iff₀ hr2_3_pos]
    have hm := (mul_le_mul_of_nonneg_left hnumHi3 (pow_nonneg (Nat.cast_nonneg e.w32Lo) 4)).trans hr
    rw [hconst32] at hm
    exact le_of_mul_le_mul_right (by linarith) h144sh_pos
  have hle_w32 : (2 : ℝ) ^ 24 * (2 * (e.wMag : ℝ) / (radR e * Real.sqrt (radR e))) ≤
      (e.w32Ub : ℝ) := by
    refine le_of_pow_four_le (by positivity) (Nat.cast_nonneg _) ?_
    have hr : 2985984 * (SHIFT340_2D : ℝ) * (e.wMag : ℝ) ^ 4 ≤
        (e.w32Ub : ℝ) ^ 4 * (numLo : ℝ) ^ 3 := by
      have : ((2985984 * SHIFT340_2D * pow4Nat e.wMag : Nat) : ℝ) ≤
          ((pow4Nat e.w32Ub * pow3Nat numLo : Nat) : ℝ) := by exact_mod_cast hw32_hi
      simpa only [Nat.cast_mul, hpow4_cast, hpow3_cast, Nat.cast_ofNat] using this
    rw [mul_pow, div_pow, mul_pow, hr32_pow4, ← mul_div_assoc, div_le_iff₀ hr2_3_pos]
    have hm := hr.trans (mul_le_mul_of_nonneg_left hnumLo3 (pow_nonneg (Nat.cast_nonneg e.w32Ub) 4))
    rw [hconst32] at hm
    exact le_of_mul_le_mul_right (by linarith) h144sh_pos
  have hcurvMax_ge : (e.wMag : ℝ) * (radR e) ^ 2 ≤ (e.curvMaxUb : ℝ) := by
    have hr : (e.wMag : ℝ) * (numHi : ℝ) ≤ 144 * (SHIFT80_2D : ℝ) * (e.curvMaxUb : ℝ) := by
      exact_mod_cast hcurvMaxOk
    have hm := mul_le_mul_of_nonneg_left hnumHi_R (Nat.cast_nonneg e.wMag)
    rw [hr_sq]; rw [hsh80_val] at hr hm; linarith
  have hcurvDec_ge : (2 : ℝ) ^ 18 * ((5 / 4 : ℝ) * (e.wMag : ℝ) * (radR e * Real.sqrt (radR e))) ≤
      (e.curvDecayUb : ℝ) := by
    refine le_of_pow_four_le (by positivity) (Nat.cast_nonneg _) ?_
    have hr : 625 * (e.wMag : ℝ) ^ 4 * (numHi : ℝ) ^ 3 ≤
        2985984 * (SHIFT176_2D : ℝ) * (e.curvDecayUb : ℝ) ^ 4 := by
      have : ((625 * pow4Nat e.wMag * pow3Nat numHi : Nat) : ℝ) ≤
          ((2985984 * SHIFT176_2D * pow4Nat e.curvDecayUb : Nat) : ℝ) := by exact_mod_cast hcurvDecOk
      simpa only [Nat.cast_mul, hpow4_cast, hpow3_cast, Nat.cast_ofNat] using this
    have hm := (mul_le_mul_of_nonneg_left hnumHi3 (by positivity : (0 : ℝ) ≤ 625 * (e.wMag : ℝ) ^ 4)).trans hr
    rw [hconstDec] at hm
    have hsh176_pos : 0 < (2985984 : ℝ) * (SHIFT176_2D : ℝ) := by unfold SHIFT176_2D; positivity
    rw [mul_pow, mul_pow, mul_pow, hr32_pow4]
    have hpow_eq : ((2 : ℝ) ^ 18) ^ 4 * (5 / 4 : ℝ) ^ 4 = 625 * ((2 : ℝ) ^ 16) ^ 4 := by norm_num
    refine le_of_mul_le_mul_left ?_ hsh176_pos
    calc (2985984 : ℝ) * (SHIFT176_2D : ℝ) *
            (((2 : ℝ) ^ 18) ^ 4 * ((5 / 4 : ℝ) ^ 4 * (e.wMag : ℝ) ^ 4 * (radR2 e) ^ 3))
      _ = 625 * (e.wMag : ℝ) ^ 4 *
            ((2985984 * (SHIFT176_2D : ℝ) * ((2 : ℝ) ^ 16) ^ 4) * (radR2 e) ^ 3) := by
          have : ((2 : ℝ) ^ 18) ^ 4 * (5 / 4 : ℝ) ^ 4 = 625 * ((2 : ℝ) ^ 16) ^ 4 := hpow_eq
          linear_combination ((2985984 : ℝ) * (SHIFT176_2D : ℝ) * (e.wMag : ℝ) ^ 4 * (radR2 e) ^ 3) * this
      _ ≤ 2985984 * (SHIFT176_2D : ℝ) * (e.curvDecayUb : ℝ) ^ 4 := hm
  exact ⟨hq_eq, hw_eq, hr2_pos, hr_pos, hr2Lo64_le, hle_r2Lo64_1, hrHi_le, hle_rHi1,
    htail_ge_four, hw12_1, hw12_ord, hw12_le, hle_w12, hw32_1, hw32_ord, hw32_le, hle_w32,
    hcurvMax_ge, hcurvDec_ge⟩

/-! ### Bessel `J₀` Analytic & Fixed-Point Evaluator Soundness -/

theorem besselJ0_eq_omega4_sub_j2 (x : ℝ) :
    TruthMines.UnitDistanceDensity4D.besselJ 0 x =
      omega4 x - TruthMines.UnitDistanceDensity4D.besselJ 2 x := by
  linarith [omega4_eq_besselJ_zero_add_two x]

theorem abs_besselJ0_le_three_halves_div_sqrt {x : ℝ} (hx : 4 ≤ x) :
    |TruthMines.UnitDistanceDensity4D.besselJ 0 x| ≤ (3 / 2 : ℝ) / Real.sqrt x := by
  have hx_pos : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  have hom := abs_omega4_le_two_div_x_sqrt hx
  have hj2 := abs_besselJ_two_le_inv_sqrt hx
  have hom' : 2 / (x * Real.sqrt x) ≤ (1 / 2 : ℝ) / Real.sqrt x := by
    rw [div_le_div_iff₀ (mul_pos hx_pos hsq_pos) hsq_pos]; nlinarith
  rw [besselJ0_eq_omega4_sub_j2, sub_eq_add_neg]
  calc |omega4 x + -TruthMines.UnitDistanceDensity4D.besselJ 2 x|
    _ ≤ |omega4 x| + |-TruthMines.UnitDistanceDensity4D.besselJ 2 x| := abs_add_le _ _
    _ = |omega4 x| + |TruthMines.UnitDistanceDensity4D.besselJ 2 x| := by rw [abs_neg]
    _ ≤ (1 / 2 : ℝ) / Real.sqrt x + 1 / Real.sqrt x := add_le_add (hom.trans hom') hj2
    _ = (3 / 2 : ℝ) / Real.sqrt x := by ring

def besselJ0Deriv2 (x : ℝ) : ℝ :=
  (TruthMines.UnitDistanceDensity4D.besselJ 2 x -
    TruthMines.UnitDistanceDensity4D.besselJ 0 x) / 2

theorem hasDerivAt_besselJ0_deriv1_4d (x : ℝ) :
    HasDerivAt (fun u => -TruthMines.UnitDistanceDensity4D.besselJ 1 u) (besselJ0Deriv2 x) x := by
  refine (hasDerivAt_besselJ_succ 0 x).neg.congr_deriv ?_
  unfold besselJ0Deriv2; ring

theorem abs_besselJ0Deriv2_le_one (x : ℝ) : |besselJ0Deriv2 x| ≤ 1 := by
  unfold besselJ0Deriv2
  have h0 := TruthMines.UnitDistanceDensity4D.abs_besselJ_le_one 0 x
  have h2 := TruthMines.UnitDistanceDensity4D.abs_besselJ_le_one 2 x
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hsub : |TruthMines.UnitDistanceDensity4D.besselJ 2 x -
      TruthMines.UnitDistanceDensity4D.besselJ 0 x| ≤ 2 := by
    calc |TruthMines.UnitDistanceDensity4D.besselJ 2 x -
            TruthMines.UnitDistanceDensity4D.besselJ 0 x|
      _ ≤ |TruthMines.UnitDistanceDensity4D.besselJ 2 x| +
            |TruthMines.UnitDistanceDensity4D.besselJ 0 x| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add h2 h0
      _ = 2 := by norm_num
  linarith

theorem abs_besselJ0Deriv2_le_decay {x : ℝ} (hx : 4 ≤ x) :
    |besselJ0Deriv2 x| ≤ (5 / 4 : ℝ) / Real.sqrt x := by
  unfold besselJ0Deriv2
  have h0 := abs_besselJ0_le_three_halves_div_sqrt hx
  have h2 := abs_besselJ_two_le_inv_sqrt hx
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hsub : |TruthMines.UnitDistanceDensity4D.besselJ 2 x -
      TruthMines.UnitDistanceDensity4D.besselJ 0 x| ≤ (5 / 2 : ℝ) / Real.sqrt x := by
    calc |TruthMines.UnitDistanceDensity4D.besselJ 2 x -
            TruthMines.UnitDistanceDensity4D.besselJ 0 x|
      _ ≤ |TruthMines.UnitDistanceDensity4D.besselJ 2 x| +
            |TruthMines.UnitDistanceDensity4D.besselJ 0 x| := abs_sub _ _
      _ ≤ 1 / Real.sqrt x + (3 / 2 : ℝ) / Real.sqrt x := add_le_add h2 h0
      _ = (5 / 2 : ℝ) / Real.sqrt x := by ring
  calc |TruthMines.UnitDistanceDensity4D.besselJ 2 x -
          TruthMines.UnitDistanceDensity4D.besselJ 0 x| / 2
    _ ≤ ((5 / 2 : ℝ) / Real.sqrt x) / 2 := div_le_div_of_nonneg_right hsub (by norm_num)
    _ = (5 / 4 : ℝ) / Real.sqrt x := by ring

theorem evalJ0SmallHi_sound {zLo : Nat} {x : ℝ} (hx : |x| ≤ 16)
    (hz_lo : (zLo : ℝ) ≤ (B_HI : ℝ) * (x ^ 2 / 4))
    (hz_hi : (B_HI : ℝ) * (x ^ 2 / 4) ≤ (zLo : ℝ) + 1) :
    (B_HI : ℝ) * TruthMines.UnitDistanceDensity4D.besselJ 0 x ≤ (evalJ0SmallHi zLo).toReal := by
  let z : ℝ := x ^ 2 / 4
  have hB1 : 1 ≤ B_HI := by unfold B_HI; norm_num
  have hB_pos : (0 : ℝ) < (B_HI : ℝ) := by unfold B_HI; positivity
  have hz0 : 0 ≤ z := by positivity
  have hz2_nn : 0 ≤ z ^ 2 := sq_nonneg z
  have hwLo : (((zLo * zLo) / B_HI : Nat) : ℝ) ≤ (B_HI : ℝ) * z ^ 2 := by
    have ⟨hd0, _⟩ := nat_div_sub_le_one (zLo * zLo) B_HI hB1
    rw [Nat.cast_mul] at hd0
    have hsq : (zLo : ℝ) * (zLo : ℝ) ≤ ((B_HI : ℝ) * z) * ((B_HI : ℝ) * z) :=
      mul_le_mul hz_lo hz_lo (Nat.cast_nonneg _) (by positivity)
    calc (((zLo * zLo) / B_HI : Nat) : ℝ)
      _ ≤ ((zLo : ℝ) * (zLo : ℝ)) / (B_HI : ℝ) := by linarith only [hd0]
      _ ≤ (((B_HI : ℝ) * z) * ((B_HI : ℝ) * z)) / (B_HI : ℝ) :=
          div_le_div_of_nonneg_right hsq hB_pos.le
      _ = (B_HI : ℝ) * z ^ 2 := by field_simp [hB_pos.ne']
  have hwHi : (B_HI : ℝ) * z ^ 2 ≤ (cdivNat ((zLo + 1) * (zLo + 1)) B_HI : ℝ) := by
    have hc := cdivNat_ge ((zLo + 1) * (zLo + 1)) (b := B_HI) hB1
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hc
    have hsq : ((B_HI : ℝ) * z) * ((B_HI : ℝ) * z) ≤ ((zLo : ℝ) + 1) * ((zLo : ℝ) + 1) :=
      mul_le_mul hz_hi hz_hi (by positivity) (by positivity)
    calc (B_HI : ℝ) * z ^ 2
      _ = (((B_HI : ℝ) * z) * ((B_HI : ℝ) * z)) / (B_HI : ℝ) := by field_simp [hB_pos.ne']
      _ ≤ (((zLo : ℝ) + 1) * ((zLo : ℝ) + 1)) / (B_HI : ℝ) :=
          div_le_div_of_nonneg_right hsq hB_pos.le
      _ ≤ _ := hc
  unfold evalJ0SmallHi
  simp only [nat_add_def, nat_div_def, nat_mul_def, sDiffNat_toReal, Nat.cast_add]
  have heHi := le_evalPosHornerHi 2 (cdivNat ((zLo + 1) * (zLo + 1)) B_HI) hz2_nn hwHi
    14 B_HI (accR := 1) zero_le_one (by simp)
  have hoLo := evalPosHornerLo_le 3 ((zLo * zLo) / B_HI) hwLo 14 B_HI (accR := 1) (by simp)
  have hodd : (((zLo * evalPosHornerLo 3 ((zLo * zLo) / B_HI) 14 B_HI) / B_HI : Nat) : ℝ) ≤
      (B_HI : ℝ) * (z * posHornerReal 3 (z ^ 2) 14 1) := by
    have ⟨hd0, _⟩ := nat_div_sub_le_one
      (zLo * evalPosHornerLo 3 ((zLo * zLo) / B_HI) 14 B_HI) B_HI hB1
    rw [Nat.cast_mul] at hd0
    have hmul : (zLo : ℝ) * (evalPosHornerLo 3 ((zLo * zLo) / B_HI) 14 B_HI : ℝ) ≤
        ((B_HI : ℝ) * z) * ((B_HI : ℝ) * posHornerReal 3 (z ^ 2) 14 1) :=
      mul_le_mul hz_lo hoLo (Nat.cast_nonneg _) (by positivity)
    calc (((zLo * evalPosHornerLo 3 ((zLo * zLo) / B_HI) 14 B_HI) / B_HI : Nat) : ℝ)
      _ ≤ ((zLo : ℝ) * (evalPosHornerLo 3 ((zLo * zLo) / B_HI) 14 B_HI : ℝ)) / (B_HI : ℝ) := by
          linarith only [hd0]
      _ ≤ (((B_HI : ℝ) * z) * ((B_HI : ℝ) * posHornerReal 3 (z ^ 2) 14 1)) / (B_HI : ℝ) :=
          div_le_div_of_nonneg_right hmul hB_pos.le
      _ = (B_HI : ℝ) * (z * posHornerReal 3 (z ^ 2) 14 1) := by field_simp [hB_pos.ne']
  have hser := posHornerReal_besselJ0_eq x
  have hrem : (B_HI : ℝ) * TruthMines.UnitDistanceDensity4D.besselJ 0 x -
      (B_HI : ℝ) * besselJ0Series 30 x ≤ (REM30_J0 : ℝ) := by
    have hz_le : x ^ 2 / 4 ≤ 64 := by
      have : x ^ 2 ≤ 256 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
      linarith
    have h1 := abs_besselJ_zero_sub_series_le 30 x
    have hpow : (x ^ 2 / 4) ^ 30 ≤ (64 : ℝ) ^ 30 := pow_le_pow_left₀ hz0 hz_le 30
    have hf_pos : (0 : ℝ) < ((Nat.factorial 30 : ℝ) ^ 2) := by positivity
    have hbnd : (B_HI : ℝ) * |TruthMines.UnitDistanceDensity4D.besselJ 0 x - besselJ0Series 30 x| ≤
        (REM30_J0 : ℝ) :=
      calc (B_HI : ℝ) * |TruthMines.UnitDistanceDensity4D.besselJ 0 x - besselJ0Series 30 x|
        _ ≤ (B_HI : ℝ) * ((64 : ℝ) ^ 30 / ((Nat.factorial 30 : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left (h1.trans (div_le_div_of_nonneg_right hpow hf_pos.le)) hB_pos.le
        _ ≤ (REM30_J0 : ℝ) := by unfold B_HI REM30_J0; norm_num [Nat.factorial]
    have hbnd' : |(B_HI : ℝ) * TruthMines.UnitDistanceDensity4D.besselJ 0 x -
        (B_HI : ℝ) * besselJ0Series 30 x| ≤ (REM30_J0 : ℝ) := by
      rw [← mul_sub, abs_mul, abs_of_pos hB_pos]; exact hbnd
    exact (abs_le.mp hbnd').2
  have hser_mul : (B_HI : ℝ) * besselJ0Series 30 x =
      (B_HI : ℝ) * posHornerReal 2 (z ^ 2) 14 1 -
        (B_HI : ℝ) * (z * posHornerReal 3 (z ^ 2) 14 1) := by rw [← hser]; ring
  linarith

private lemma sLeB_sound (a b : SInt) :
    (sLeB a b = true → a.toReal ≤ b.toReal) ∧ (sLeB a b = false → b.toReal ≤ a.toReal) := by
  rcases a with ⟨an, am⟩; rcases b with ⟨bn, bm⟩
  unfold sLeB SInt.toReal
  cases an <;> cases bn <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · constructor
    · intro h; exact_mod_cast Nat.ble_eq.mp h
    · intro h
      have hlt : bm < am := by
        by_contra hge
        exact Bool.noConfusion (h.symm.trans (Nat.ble_eq.mpr (Nat.le_of_not_lt hge)))
      exact_mod_cast hlt.le
  · constructor
    · intro h
      simp only [Bool.and_eq_true, Nat.beq_eq] at h
      rcases h with ⟨rfl, rfl⟩; push_cast; norm_num
    · intro _; linarith [(by positivity : (0 : ℝ) ≤ am), (by positivity : (0 : ℝ) ≤ bm)]
  · constructor
    · intro _; linarith [(by positivity : (0 : ℝ) ≤ am), (by positivity : (0 : ℝ) ≤ bm)]
    · intro h; exact False.elim (Bool.noConfusion h)
  · constructor
    · intro h
      have hba : (bm : ℝ) ≤ (am : ℝ) := by exact_mod_cast Nat.ble_eq.mp h
      linarith
    · intro h
      have hlt : am < bm := by
        by_contra hge
        exact Bool.noConfusion (h.symm.trans (Nat.ble_eq.mpr (Nat.le_of_not_lt hge)))
      have : (am : ℝ) ≤ (bm : ℝ) := by exact_mod_cast hlt.le
      linarith

private lemma sMin2D_le (a b : SInt) :
    (sMin2D a b).toReal ≤ a.toReal ∧ (sMin2D a b).toReal ≤ b.toReal := by
  unfold sMin2D
  by_cases h : sLeB a b = true
  · simp [h, (sLeB_sound a b).1 h]
  · have hf : sLeB a b = false := Bool.eq_false_iff.mpr h
    simp [hf, (sLeB_sound a b).2 hf]

private lemma le_sMax2D (a b : SInt) :
    a.toReal ≤ (sMax2D a b).toReal ∧ b.toReal ≤ (sMax2D a b).toReal := by
  unfold sMax2D
  by_cases h : sLeB a b = true
  · simp [h, (sLeB_sound a b).1 h]
  · have hf : sLeB a b = false := Bool.eq_false_iff.mpr h
    simp [hf, (sLeB_sound a b).2 hf]

theorem checkSqrt1024_sound {tNum1024 s24 : Nat} (h : checkSqrt1024 tNum1024 s24 = true) :
    (s24 : ℝ) ≤ (SHIFT28 : ℝ) * Real.sqrt ((tNum1024 : ℝ) / 1024) ∧
    (SHIFT28 : ℝ) * Real.sqrt ((tNum1024 : ℝ) / 1024) ≤ (s24 : ℝ) + 1 := by
  unfold checkSqrt1024 at h
  simp only [Bool.and_eq_true, Nat.ble_eq, nat_mul_def, nat_add_def] at h
  have h1 : (s24 : ℝ) * (s24 : ℝ) ≤ (SHIFT46_2D : ℝ) * (tNum1024 : ℝ) := by exact_mod_cast h.1
  have h2 : (SHIFT46_2D : ℝ) * (tNum1024 : ℝ) + 1 ≤ ((s24 : ℝ) + 1) * ((s24 : ℝ) + 1) := by
    exact_mod_cast h.2
  have hsq : (SHIFT46_2D : ℝ) * (tNum1024 : ℝ) =
      ((SHIFT28 : ℝ) * Real.sqrt ((tNum1024 : ℝ) / 1024)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (div_nonneg (Nat.cast_nonneg tNum1024) (by norm_num : (0 : ℝ) ≤ 1024))]
    unfold SHIFT46_2D SHIFT28; ring
  rw [hsq] at h1 h2
  have hnn : 0 ≤ (SHIFT28 : ℝ) * Real.sqrt ((tNum1024 : ℝ) / 1024) := by
    unfold SHIFT28; positivity
  constructor <;> nlinarith [(by positivity : (0 : ℝ) ≤ s24)]

private lemma inv_u_err_2d {xLo40 : Nat} {x : ℝ}
    (hx16 : 16 ≤ x) (hxMin : MIN_XLO40 ≤ xLo40)
    (hxLo : (xLo40 : ℝ) ≤ (1099511627776 : ℝ) * x)
    (hxDiff : (1099511627776 : ℝ) * x - (xLo40 : ℝ) ≤ 4097) :
    let u := B_LO_SHIFT40 / xLo40
    u ≤ B_LO ∧ |(u : ℝ) - (B_LO : ℝ) / x| ≤ 1 := by
  intro u
  have hx_pos : 0 < x := lt_of_lt_of_le (by norm_num) hx16
  have hxLo_pos_nat : 1 ≤ xLo40 := le_trans (by unfold MIN_XLO40; norm_num) hxMin
  have hxLo_pos : (0 : ℝ) < (xLo40 : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hu_le : u ≤ B_LO := by
    dsimp only [u]
    have hmul : B_LO_SHIFT40 ≤ B_LO * xLo40 :=
      le_trans (by unfold B_LO_SHIFT40 B_LO MIN_XLO40; norm_num) (Nat.mul_le_mul_left B_LO hxMin)
    have hdiv := Nat.div_le_div_right hmul (c := xLo40)
    rwa [Nat.mul_div_cancel _ hxLo_pos_nat] at hdiv
  refine ⟨hu_le, ?_⟩
  have ⟨hd0, hd1⟩ := nat_div_sub_le_one B_LO_SHIFT40 xLo40 hxLo_pos_nat
  have hshift_eq : (B_LO_SHIFT40 : ℝ) = (B_LO : ℝ) * 1099511627776 := by
    unfold B_LO_SHIFT40 B_LO; norm_num
  have htrue_le : (B_LO : ℝ) / x ≤ (B_LO_SHIFT40 : ℝ) / (xLo40 : ℝ) := by
    rw [hshift_eq]
    have : (B_LO : ℝ) / x = ((B_LO : ℝ) * 1099511627776) / (1099511627776 * x) := by
      field_simp [hx_pos.ne']
    rw [this]
    exact div_le_div_of_nonneg_left (by unfold B_LO; positivity) hxLo_pos hxLo
  have hgap : (B_LO_SHIFT40 : ℝ) / (xLo40 : ℝ) - (B_LO : ℝ) / x ≤ 1 := by
    have h1 : (B_LO_SHIFT40 : ℝ) / (xLo40 : ℝ) - (B_LO : ℝ) / x =
        (B_LO : ℝ) * (1099511627776 * x - (xLo40 : ℝ)) / ((xLo40 : ℝ) * x) := by
      rw [hshift_eq]; field_simp [hxLo_pos.ne', hx_pos.ne']
    rw [h1, div_le_one (mul_pos hxLo_pos hx_pos)]
    have hxMinR : (16492674416640 : ℝ) ≤ (xLo40 : ℝ) := by
      unfold MIN_XLO40 at hxMin; exact_mod_cast hxMin
    have hBLO_val : (B_LO : ℝ) = 2147483648 := by unfold B_LO; norm_num
    rw [hBLO_val]; nlinarith
  dsimp only [u]
  rw [abs_le]; constructor <;> linarith only [hd0, hd1, htrue_le, hgap]

private lemma nat_mul_div_blo_err_2d {A B : Nat} {α β eA eB : ℝ}
    (hA : A ≤ B_LO) (hB : B ≤ B_LO) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (heA : |(A : ℝ) - (B_LO : ℝ) * α| ≤ eA)
    (heB : |(B : ℝ) - (B_LO : ℝ) * β| ≤ eB) :
    (A * B) / B_LO ≤ B_LO ∧
    |(((A * B) / B_LO : Nat) : ℝ) - (B_LO : ℝ) * (α * β)| ≤ 1 + eA + eB := by
  have hBpos : 0 < B_LO := by unfold B_LO; norm_num
  have hBLO_pos : (0 : ℝ) < (B_LO : ℝ) := by exact_mod_cast hBpos
  have hle : (A * B) / B_LO ≤ B_LO := by
    have hdiv := Nat.div_le_div_right (Nat.mul_le_mul hA hB) (c := B_LO)
    rwa [Nat.mul_div_cancel B_LO hBpos] at hdiv
  refine ⟨hle, ?_⟩
  have ⟨hd0, hd1⟩ := nat_div_sub_le_one (A * B) B_LO hBpos
  rw [Nat.cast_mul] at hd0 hd1
  have hdiv_err : |(((A * B) / B_LO : Nat) : ℝ) - ((A : ℝ) * (B : ℝ)) / (B_LO : ℝ)| ≤ 1 := by
    rw [abs_le]; exact ⟨by linarith only [hd0, hd1], by linarith only [hd0, hd1]⟩
  have hA_div : (A : ℝ) / (B_LO : ℝ) ≤ 1 := by rw [div_le_one hBLO_pos]; exact_mod_cast hA
  have hA_div_nn : 0 ≤ (A : ℝ) / (B_LO : ℝ) := div_nonneg (Nat.cast_nonneg _) hBLO_pos.le
  have hsplit : (((A * B) / B_LO : Nat) : ℝ) - (B_LO : ℝ) * (α * β) =
      ((((A * B) / B_LO : Nat) : ℝ) - ((A : ℝ) * (B : ℝ)) / (B_LO : ℝ)) +
      (((A : ℝ) / (B_LO : ℝ)) * ((B : ℝ) - (B_LO : ℝ) * β) +
        β * ((A : ℝ) - (B_LO : ℝ) * α)) := by field_simp [hBLO_pos.ne']; ring
  rw [hsplit]
  calc |((((A * B) / B_LO : Nat) : ℝ) - ((A : ℝ) * (B : ℝ)) / (B_LO : ℝ)) +
          (((A : ℝ) / (B_LO : ℝ)) * ((B : ℝ) - (B_LO : ℝ) * β) +
            β * ((A : ℝ) - (B_LO : ℝ) * α))|
    _ ≤ |(((A * B) / B_LO : Nat) : ℝ) - ((A : ℝ) * (B : ℝ)) / (B_LO : ℝ)| +
          (|((A : ℝ) / (B_LO : ℝ)) * ((B : ℝ) - (B_LO : ℝ) * β)| +
            |β * ((A : ℝ) - (B_LO : ℝ) * α)|) :=
        (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
    _ = |(((A * B) / B_LO : Nat) : ℝ) - ((A : ℝ) * (B : ℝ)) / (B_LO : ℝ)| +
          (((A : ℝ) / (B_LO : ℝ)) * |(B : ℝ) - (B_LO : ℝ) * β| +
            β * |(A : ℝ) - (B_LO : ℝ) * α|) := by
        rw [abs_mul, abs_of_nonneg hA_div_nn, abs_mul, abs_of_nonneg hβ0]
    _ ≤ 1 + (1 * eB + 1 * eA) :=
        add_le_add hdiv_err
          (add_le_add (mul_le_mul hA_div heB (abs_nonneg _) zero_le_one)
            (mul_le_mul hβ1 heA (abs_nonneg _) zero_le_one))
    _ = 1 + eA + eB := by ring

private lemma nat_scale_div_err_2d {c d u : Nat} {α eu : ℝ} (hd : 1 ≤ d)
    (hu : |(u : ℝ) - (B_LO : ℝ) * α| ≤ eu) :
    |(((c * u) / d : Nat) : ℝ) - (B_LO : ℝ) * ((c : ℝ) / (d : ℝ) * α)| ≤
      1 + (c : ℝ) * eu / (d : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have ⟨h0, h1⟩ := nat_div_sub_le_one (c * u) d hd
  rw [Nat.cast_mul] at h0 h1
  have hdiv : |(((c * u) / d : Nat) : ℝ) - ((c : ℝ) * (u : ℝ)) / (d : ℝ)| ≤ 1 := by
    rw [abs_le]; exact ⟨by linarith only [h0, h1], by linarith only [h0, h1]⟩
  have hsplit : (((c * u) / d : Nat) : ℝ) - (B_LO : ℝ) * ((c : ℝ) / (d : ℝ) * α) =
      ((((c * u) / d : Nat) : ℝ) - ((c : ℝ) * (u : ℝ)) / (d : ℝ)) +
      ((c : ℝ) * ((u : ℝ) - (B_LO : ℝ) * α)) / (d : ℝ) := by field_simp [hd_pos.ne']; ring
  rw [hsplit]
  calc |((((c * u) / d : Nat) : ℝ) - ((c : ℝ) * (u : ℝ)) / (d : ℝ)) +
          ((c : ℝ) * ((u : ℝ) - (B_LO : ℝ) * α)) / (d : ℝ)|
    _ ≤ |(((c * u) / d : Nat) : ℝ) - ((c : ℝ) * (u : ℝ)) / (d : ℝ)| +
          |((c : ℝ) * ((u : ℝ) - (B_LO : ℝ) * α)) / (d : ℝ)| := abs_add_le _ _
    _ ≤ 1 + (c : ℝ) * eu / (d : ℝ) := by
        refine add_le_add hdiv ?_
        rw [abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg c), abs_of_pos hd_pos]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg c)) hd_pos.le

private lemma sint_bilinear_blo_err_2d {a scVal : SInt} {coeffVal trigVal eCoeff : ℝ}
    (hscMag : scVal.mag ≤ B_LO)
    (hscErr : |scVal.toReal - (B_LO : ℝ) * trigVal| ≤ 5)
    (haErr : |a.toReal - (B_LO : ℝ) * coeffVal| ≤ eCoeff)
    (hcoeff : |coeffVal| ≤ 2) :
    (B_LO : ℝ) * (coeffVal * trigVal) - (eCoeff + 11) ≤
      (sCeilDiv (sMul a scVal) B_LO).toReal ∧
    (sFloorDiv (sMul a scVal) B_LO).toReal ≤
      (B_LO : ℝ) * (coeffVal * trigVal) + (eCoeff + 11) := by
  have hB1 : 1 ≤ B_LO := by unfold B_LO; norm_num
  have hBLO_pos : (0 : ℝ) < (B_LO : ℝ) := by unfold B_LO; positivity
  have hsc_div : |scVal.toReal / (B_LO : ℝ)| ≤ 1 := by
    rw [abs_div, abs_sInt_toReal, abs_of_pos hBLO_pos, div_le_one hBLO_pos]
    exact_mod_cast hscMag
  have hcore : |(sMul a scVal).toReal / (B_LO : ℝ) - (B_LO : ℝ) * (coeffVal * trigVal)| ≤
      eCoeff + 10 := by
    rw [sMul_toReal]
    have hsplit : (a.toReal * scVal.toReal) / (B_LO : ℝ) - (B_LO : ℝ) * (coeffVal * trigVal) =
        (a.toReal - (B_LO : ℝ) * coeffVal) * (scVal.toReal / (B_LO : ℝ)) +
        coeffVal * (scVal.toReal - (B_LO : ℝ) * trigVal) := by field_simp [hBLO_pos.ne']; ring
    rw [hsplit]
    calc |(a.toReal - (B_LO : ℝ) * coeffVal) * (scVal.toReal / (B_LO : ℝ)) +
            coeffVal * (scVal.toReal - (B_LO : ℝ) * trigVal)|
      _ ≤ |(a.toReal - (B_LO : ℝ) * coeffVal) * (scVal.toReal / (B_LO : ℝ))| +
            |coeffVal * (scVal.toReal - (B_LO : ℝ) * trigVal)| := abs_add_le _ _
      _ = |a.toReal - (B_LO : ℝ) * coeffVal| * |scVal.toReal / (B_LO : ℝ)| +
            |coeffVal| * |scVal.toReal - (B_LO : ℝ) * trigVal| := by rw [abs_mul, abs_mul]
      _ ≤ eCoeff * 1 + 2 * 5 :=
          add_le_add (mul_le_mul haErr hsc_div (abs_nonneg _) ((abs_nonneg _).trans haErr))
            (mul_le_mul hcoeff hscErr (abs_nonneg _) (by norm_num))
      _ = eCoeff + 10 := by ring
  have hcl := (sCeilDiv_bounds (sMul a scVal) hB1).1
  have hfl := (sFloorDiv_bounds (sMul a scVal) hB1).1
  have hc := abs_le.mp hcore
  exact ⟨by linarith, by linarith⟩

private lemma hankel_coarse_2d {x : ℝ} (hx : 16 ≤ x) :
    |-hankelP1 x + hankelQ1 x| ≤ 2 ∧ |hankelP1 x + hankelQ1 x| ≤ 2 ∧
    |-hankelP2 x - hankelQ2 x| ≤ 2 ∧ |-hankelP2 x + hankelQ2 x| ≤ 2 := by
  have hx_pos : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have h1 : 0 ≤ 1 / x ∧ 1 / x ≤ 1 :=
    ⟨by positivity, div_le_one_of_le₀ (by linarith) hx_pos.le⟩
  have hk_le : ∀ k : Nat, 1 / x ^ k ≤ 1 := fun k => by
    rw [one_div, ← inv_pow]; exact pow_le_one₀ (by positivity) (by simpa using h1.2)
  have hk_nn : ∀ k : Nat, (0 : ℝ) ≤ 1 / x ^ k := fun _ => by positivity
  have hp1 : |hankelP1 x| ≤ 5 / 4 := by
    unfold hankelP1
    have e1 : 15 / (128 * x ^ 2) = (15 / 128 : ℝ) * (1 / x ^ 2) := by ring
    have e2 : 4725 / (32768 * x ^ 4) = (4725 / 32768 : ℝ) * (1 / x ^ 4) := by ring
    rw [e1, e2, abs_le]; constructor <;> linarith [hk_le 2, hk_le 4, hk_nn 2, hk_nn 4]
  have hq1 : |hankelQ1 x| ≤ 3 / 4 := by
    unfold hankelQ1
    have e1 : 3 / (8 * x) = (3 / 8 : ℝ) * (1 / x ^ 1) := by ring
    have e2 : 105 / (1024 * x ^ 3) = (105 / 1024 : ℝ) * (1 / x ^ 3) := by ring
    have e3 : 72765 / (262144 * x ^ 5) = (72765 / 262144 : ℝ) * (1 / x ^ 5) := by ring
    rw [e1, e2, e3, abs_le]
    constructor <;> linarith [hk_le 1, hk_le 3, hk_le 5, hk_nn 1, hk_nn 3, hk_nn 5]
  have hp2 : |hankelP2 x| ≤ 5 / 4 := by
    have hx4_inv : 1 / x ^ 4 ≤ 1 / 16 :=
      one_div_le_one_div_of_le (by norm_num)
        ((by norm_num : (16 : ℝ) ≤ 16 ^ 4).trans (pow_le_pow_left₀ (by norm_num) hx 4))
    unfold hankelP2
    have e1 : 105 / (128 * x ^ 2) = (105 / 128 : ℝ) * (1 / x ^ 2) := by ring
    have e2 : 10395 / (32768 * x ^ 4) = (10395 / 32768 : ℝ) * (1 / x ^ 4) := by ring
    rw [e1, e2, abs_le]; constructor <;> linarith [hk_le 2, hx4_inv, hk_nn 2, hk_nn 4]
  have hq2 : |hankelQ2 x| ≤ 3 / 4 := by
    have hx16_inv : 1 / x ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) hx
    have hx3 : 1 / x ^ 3 ≤ 1 := hk_le 3
    have hx5 : 1 / x ^ 5 ≤ 1 := hk_le 5
    unfold hankelQ2
    have e1 : 15 / (8 * x) = (15 / 8 : ℝ) * (1 / x) := by ring
    have e2 : 315 / (1024 * x ^ 3) = (315 / 1024 : ℝ) * (1 / x ^ 3) := by ring
    have e3 : 135135 / (262144 * x ^ 5) = (135135 / 262144 : ℝ) * (1 / x ^ 5) := by ring
    rw [e1, e2, e3, abs_le]
    constructor <;> linarith [h1.1, hk_nn 3, hk_nn 5]
  have p1a := abs_le.mp hp1; have q1a := abs_le.mp hq1
  have p2a := abs_le.mp hp2; have q2a := abs_le.mp hq2
  refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩,
    abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩

private lemma hankel_poly_err_2d {xLo40 : Nat} {x : ℝ}
    (hx16 : 16 ≤ x) (hxMin : MIN_XLO40 ≤ xLo40)
    (hxLo : (xLo40 : ℝ) ≤ (1099511627776 : ℝ) * x)
    (hxDiff : (1099511627776 : ℝ) * x - (xLo40 : ℝ) ≤ 4097) :
    |(evalHankelP1Q1 xLo40).1.toReal - (B_LO : ℝ) * hankelP1 x| ≤ 4 ∧
    |(evalHankelP1Q1 xLo40).2.toReal - (B_LO : ℝ) * hankelQ1 x| ≤ 7 ∧
    |(evalHankelP2Q2 xLo40).1.toReal - (B_LO : ℝ) * hankelP2 x| ≤ 7 ∧
    |(evalHankelP2Q2 xLo40).2.toReal - (B_LO : ℝ) * hankelQ2 x| ≤ 12 := by
  have hx_pos : 0 < x := lt_of_lt_of_le (by norm_num) hx16
  have hx1_0 : 0 ≤ 1 / x := by positivity
  have hx1_1 : 1 / x ≤ 1 := div_le_one_of_le₀ (by linarith) hx_pos.le
  have hpow_le : ∀ k : Nat, 1 / x ^ k ≤ 1 := fun k => by
    rw [one_div, ← inv_pow]; exact pow_le_one₀ (by positivity) (by simpa using hx1_1)
  have ⟨hu_le, hu_err⟩ := inv_u_err_2d hx16 hxMin hxLo hxDiff
  have hu_err' : |((B_LO_SHIFT40 / xLo40 : Nat) : ℝ) - (B_LO : ℝ) * (1 / x)| ≤ 1 := by
    rw [mul_one_div]; exact hu_err
  let u := B_LO_SHIFT40 / xLo40
  have ⟨hu2_le, hu2_err⟩ := nat_mul_div_blo_err_2d hu_le hu_le hx1_0 hx1_1 hu_err' hu_err'
  have h2_eq : (1 / x) * (1 / x) = 1 / x ^ 2 := by ring
  rw [h2_eq] at hu2_err
  let u2 := (u * u) / B_LO
  have ⟨_, hu3_err⟩ := nat_mul_div_blo_err_2d hu2_le hu_le hx1_0 hx1_1 hu2_err hu_err'
  have h3_eq : (1 / x ^ 2) * (1 / x) = 1 / x ^ 3 := by ring
  rw [h3_eq] at hu3_err
  let u3 := (u2 * u) / B_LO
  have ⟨hu4_le, hu4_err⟩ := nat_mul_div_blo_err_2d hu2_le hu2_le (by positivity) (hpow_le 2)
    hu2_err hu2_err
  have h4_eq : (1 / x ^ 2) * (1 / x ^ 2) = 1 / x ^ 4 := by ring
  rw [h4_eq] at hu4_err
  let u4 := (u2 * u2) / B_LO
  have ⟨_, hu5_err⟩ := nat_mul_div_blo_err_2d hu4_le hu_le hx1_0 hx1_1 hu4_err hu_err'
  have h5_eq : (1 / x ^ 4) * (1 / x) = 1 / x ^ 5 := by ring
  rw [h5_eq] at hu5_err
  let u5 := (u4 * u) / B_LO
  have t_15_128 := nat_scale_div_err_2d (c := 15) (d := 128) (by norm_num) hu2_err
  have t_4725 := nat_scale_div_err_2d (c := 4725) (d := 32768) (by norm_num) hu4_err
  have t_3_8 := nat_scale_div_err_2d (c := 3) (d := 8) (by norm_num) hu_err'
  have t_105_1024 := nat_scale_div_err_2d (c := 105) (d := 1024) (by norm_num) hu3_err
  have t_72765 := nat_scale_div_err_2d (c := 72765) (d := 262144) (by norm_num) hu5_err
  have t_105_128 := nat_scale_div_err_2d (c := 105) (d := 128) (by norm_num) hu2_err
  have t_10395 := nat_scale_div_err_2d (c := 10395) (d := 32768) (by norm_num) hu4_err
  have t_15_8 := nat_scale_div_err_2d (c := 15) (d := 8) (by norm_num) hu_err'
  have t_315 := nat_scale_div_err_2d (c := 315) (d := 1024) (by norm_num) hu3_err
  have t_135135 := nat_scale_div_err_2d (c := 135135) (d := 262144) (by norm_num) hu5_err
  unfold evalHankelP1Q1 evalHankelP2Q2
  simp only [nat_add_def, nat_div_def, nat_mul_def, sDiffNat_toReal, Nat.cast_add]
  change |((B_LO : ℝ) + (((15 * u2) / 128 : Nat) : ℝ) - (((4725 * u4) / 32768 : Nat) : ℝ)) -
      (B_LO : ℝ) * hankelP1 x| ≤ 4 ∧
    |((((3 * u) / 8 : Nat) : ℝ) + (((72765 * u5) / 262144 : Nat) : ℝ) -
        (((105 * u3) / 1024 : Nat) : ℝ)) - (B_LO : ℝ) * hankelQ1 x| ≤ 7 ∧
    |((B_LO : ℝ) + (((10395 * u4) / 32768 : Nat) : ℝ) - (((105 * u2) / 128 : Nat) : ℝ)) -
      (B_LO : ℝ) * hankelP2 x| ≤ 7 ∧
    |((((15 * u) / 8 : Nat) : ℝ) + (((315 * u3) / 1024 : Nat) : ℝ) -
        (((135135 * u5) / 262144 : Nat) : ℝ)) - (B_LO : ℝ) * hankelQ2 x| ≤ 12
  have hp1_eq : (B_LO : ℝ) * hankelP1 x =
      (B_LO : ℝ) + (B_LO : ℝ) * (((15 : Nat) : ℝ) / ((128 : Nat) : ℝ) * (1 / x ^ 2)) -
        (B_LO : ℝ) * (((4725 : Nat) : ℝ) / ((32768 : Nat) : ℝ) * (1 / x ^ 4)) := by
    unfold hankelP1; push_cast; ring
  have hq1_eq : (B_LO : ℝ) * hankelQ1 x =
      (B_LO : ℝ) * (((3 : Nat) : ℝ) / ((8 : Nat) : ℝ) * (1 / x)) -
        (B_LO : ℝ) * (((105 : Nat) : ℝ) / ((1024 : Nat) : ℝ) * (1 / x ^ 3)) +
        (B_LO : ℝ) * (((72765 : Nat) : ℝ) / ((262144 : Nat) : ℝ) * (1 / x ^ 5)) := by
    unfold hankelQ1; push_cast; ring
  have hp2_eq : (B_LO : ℝ) * hankelP2 x =
      (B_LO : ℝ) - (B_LO : ℝ) * (((105 : Nat) : ℝ) / ((128 : Nat) : ℝ) * (1 / x ^ 2)) +
        (B_LO : ℝ) * (((10395 : Nat) : ℝ) / ((32768 : Nat) : ℝ) * (1 / x ^ 4)) := by
    unfold hankelP2; push_cast; ring
  have hq2_eq : (B_LO : ℝ) * hankelQ2 x =
      (B_LO : ℝ) * (((15 : Nat) : ℝ) / ((8 : Nat) : ℝ) * (1 / x)) +
        (B_LO : ℝ) * (((315 : Nat) : ℝ) / ((1024 : Nat) : ℝ) * (1 / x ^ 3)) -
        (B_LO : ℝ) * (((135135 : Nat) : ℝ) / ((262144 : Nat) : ℝ) * (1 / x ^ 5)) := by
    unfold hankelQ2; push_cast; ring
  rw [hp1_eq, hq1_eq, hp2_eq, hq2_eq]
  have a1 := abs_le.mp t_15_128; have a2 := abs_le.mp t_4725
  have a3 := abs_le.mp t_3_8; have a4 := abs_le.mp t_105_1024; have a5 := abs_le.mp t_72765
  have a6 := abs_le.mp t_105_128; have a7 := abs_le.mp t_10395
  have a8 := abs_le.mp t_15_8; have a9 := abs_le.mp t_315; have a10 := abs_le.mp t_135135
  refine ⟨abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩⟩ <;>
    linarith

theorem evalRadius2DLb_sound {qExp : QQuad4} {wExp : Bool × Nat} {e : RadiusEntry2D}
    (hRS : RadiusSound2D qExp wExp e)
    {tNum1024 s24 : Nat}
    (ht1 : 1 ≤ tNum1024) (htUb : tNum1024 ≤ T_TAIL_1024) (hs1 : 1 ≤ s24)
    (hsq : checkSqrt1024 tNum1024 s24 = true)
    {ok : Bool} {term : SInt}
    (heval : evalRadius2DLb tNum1024 (tNum1024 * tNum1024) s24 e = (ok, term))
    (hok : ok = true) :
    term.toReal ≤
      radW e * TruthMines.UnitDistanceDensity4D.besselJ 0
        (radR e * ((tNum1024 : ℝ) / 1024)) := by
  subst hok
  let t : ℝ := (tNum1024 : ℝ) / 1024
  let x : ℝ := radR e * t
  have ht_pos : 0 < t := by dsimp [t]; exact div_pos (by exact_mod_cast (by omega : 0 < tNum1024)) (by norm_num)
  have hx_pos : 0 < x := mul_pos hRS.r_pos ht_pos
  have hr_sq : (radR e) ^ 2 = radR2 e := Real.sq_sqrt hRS.r2_pos.le
  unfold evalRadius2DLb at heval
  by_cases hsmall : Nat.ble (Nat.mul (Nat.add e.r2Lo64 1) (tNum1024 * tNum1024)) LIM_16_SQ_2D = true
  · -- Small-argument series branch (x <= 16)
    simp only [hsmall, ↓reduceIte] at heval
    have hx16_le : |x| ≤ 16 := by
      have hsR : ((e.r2Lo64 : ℝ) + 1) * ((tNum1024 : ℝ) * (tNum1024 : ℝ)) ≤ (LIM_16_SQ_2D : ℝ) := by
        have := Nat.ble_eq.mp hsmall; simp only [nat_mul_def, nat_add_def] at this; exact_mod_cast this
      have hlim : (LIM_16_SQ_2D : ℝ) = 256 * (2 : ℝ) ^ 84 := by unfold LIM_16_SQ_2D; norm_num
      have hx2 : x ^ 2 ≤ 256 := by
        dsimp [x, t]; rw [mul_pow, hr_sq, div_pow]
        have hm := mul_le_mul_of_nonneg_right hRS.le_r2Lo64_1 (by positivity : (0 : ℝ) ≤ (tNum1024 : ℝ) ^ 2)
        rw [hlim] at hsR; nlinarith
      rw [abs_of_pos hx_pos]; nlinarith
    let zLoA := (e.r2Lo64 * (tNum1024 * tNum1024)) / SHIFT38_2D
    let zHiA := ((e.r2Lo64 + 1) * (tNum1024 * tNum1024)) / SHIFT38_2D
    simp only [nat_mul_def, nat_add_def, nat_div_def] at heval
    change (if (!(Nat.ble zHiA (zLoA + 1))) = true then _ else _) = _ at heval
    by_cases hzgap : (!(Nat.ble zHiA (zLoA + 1))) = true
    · simp only [hzgap, ↓reduceIte] at heval
      injection heval with hf _; exact False.elim (Bool.noConfusion hf)
    · simp only [hzgap, Bool.false_eq_true, ↓reduceIte] at heval
      have hz_adj : zHiA ≤ zLoA + 1 := by
        revert hzgap; cases h : Nat.ble zHiA (zLoA + 1) <;> simp [Nat.ble_eq] at h ⊢; exact h
      have hsh1 : 1 ≤ SHIFT38_2D := by unfold SHIFT38_2D; norm_num
      have ⟨hdA0, _⟩ := nat_div_sub_le_one (e.r2Lo64 * (tNum1024 * tNum1024)) SHIFT38_2D hsh1
      have ⟨_, hdB1⟩ := nat_div_sub_le_one ((e.r2Lo64 + 1) * (tNum1024 * tNum1024)) SHIFT38_2D hsh1
      have hzx_eq : (B_HI : ℝ) * (x ^ 2 / 4) =
          ((2 : ℝ) ^ 64 * radR2 e) * ((tNum1024 : ℝ) * (tNum1024 : ℝ)) / (SHIFT38_2D : ℝ) := by
        dsimp [x, t]; rw [mul_pow, hr_sq]; unfold B_HI SHIFT38_2D; norm_num; ring
      have hz_lo : (zLoA : ℝ) ≤ (B_HI : ℝ) * (x ^ 2 / 4) := by
        have hm := mul_le_mul_of_nonneg_right hRS.r2Lo64_le
          (by positivity : (0 : ℝ) ≤ (tNum1024 : ℝ) * (tNum1024 : ℝ))
        have hsh_pos : (0 : ℝ) < (SHIFT38_2D : ℝ) := by unfold SHIFT38_2D; positivity
        rw [Nat.cast_mul, Nat.cast_mul] at hdA0
        have hd := div_le_div_of_nonneg_right hm hsh_pos.le
        dsimp [zLoA]; rw [hzx_eq]; linarith
      have hz_hi : (B_HI : ℝ) * (x ^ 2 / 4) ≤ (zHiA : ℝ) + 1 := by
        have hm := mul_le_mul_of_nonneg_right hRS.le_r2Lo64_1
          (by positivity : (0 : ℝ) ≤ (tNum1024 : ℝ) * (tNum1024 : ℝ))
        have hsh_pos : (0 : ℝ) < (SHIFT38_2D : ℝ) := by unfold SHIFT38_2D; positivity
        rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_mul] at hdB1
        have hd := div_le_div_of_nonneg_right hm hsh_pos.le
        dsimp [zHiA]; rw [hzx_eq]; linarith
      have hzHi_ge : (zLoA : ℝ) ≤ (zHiA : ℝ) := by
        exact_mod_cast (Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.le_succ _)))
      have hzHi_le : (zHiA : ℝ) ≤ (zLoA : ℝ) + 1 := by exact_mod_cast hz_adj
      have hB1 : 1 ≤ B_HI := by unfold B_HI; norm_num
      have hB_pos : (0 : ℝ) < (B_HI : ℝ) := by unfold B_HI; positivity
      cases hwn : e.wNeg
      · -- Positive weight
        simp only [hwn, Bool.not_false, ↓reduceIte] at heval
        injection heval with _ hterm; subst hterm
        have hj0_lb : (sMin2D (evalJ0SmallLo zLoA) (evalJ0SmallLo zHiA)).toReal ≤
            (B_HI : ℝ) * TruthMines.UnitDistanceDensity4D.besselJ 0 x := by
          rcases le_total ((B_HI : ℝ) * (x ^ 2 / 4)) ((zLoA : ℝ) + 1) with hcase | hcase
          · exact (sMin2D_le _ _).1.trans (evalJ0SmallLo_sound hx16_le hz_lo hcase)
          · have hlo2 : (zHiA : ℝ) ≤ (B_HI : ℝ) * (x ^ 2 / 4) := by linarith
            exact (sMin2D_le _ _).2.trans (evalJ0SmallLo_sound hx16_le hlo2 hz_hi)
        have hfl := (sFloorDiv_bounds
          (sMulNat (sMin2D (evalJ0SmallLo zLoA) (evalJ0SmallLo zHiA)) e.wMag) hB1).1
        rw [sMulNat_toReal] at hfl
        refine hfl.trans ?_
        rw [div_le_iff₀ hB_pos]; unfold radW; rw [hwn]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hm := mul_le_mul_of_nonneg_right hj0_lb (Nat.cast_nonneg e.wMag)
        linarith
      · -- Negative weight
        simp only [hwn, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval
        injection heval with _ hterm; subst hterm
        have hj0_ub : (B_HI : ℝ) * TruthMines.UnitDistanceDensity4D.besselJ 0 x ≤
            (sMax2D (evalJ0SmallHi zLoA) (evalJ0SmallHi zHiA)).toReal := by
          rcases le_total ((B_HI : ℝ) * (x ^ 2 / 4)) ((zLoA : ℝ) + 1) with hcase | hcase
          · exact (evalJ0SmallHi_sound hx16_le hz_lo hcase).trans (le_sMax2D _ _).1
          · have hlo2 : (zHiA : ℝ) ≤ (B_HI : ℝ) * (x ^ 2 / 4) := by linarith
            exact (evalJ0SmallHi_sound hx16_le hlo2 hz_hi).trans (le_sMax2D _ _).2
        have hfl := (sFloorDiv_bounds
          (sMulNat (sNeg (sMax2D (evalJ0SmallHi zLoA) (evalJ0SmallHi zHiA))) e.wMag) hB1).1
        rw [sMulNat_toReal, sNeg_toReal] at hfl
        refine hfl.trans ?_
        rw [div_le_iff₀ hB_pos]; unfold radW; rw [hwn]; simp only [↓reduceIte]
        have hm := mul_le_mul_of_nonneg_right hj0_ub (Nat.cast_nonneg e.wMag)
        linarith
  · -- Large-argument Hankel branch (x >= 16)
    have hsf : Nat.ble (Nat.mul (Nat.add e.r2Lo64 1) (tNum1024 * tNum1024)) LIM_16_SQ_2D = false :=
      Bool.eq_false_iff.mpr hsmall
    simp only [hsf, Bool.false_eq_true, ↓reduceIte] at heval
    by_cases hbig : Nat.ble LIM_16_SQ_2D (Nat.mul e.r2Lo64 (tNum1024 * tNum1024)) = true
    · simp only [hbig, ↓reduceIte] at heval
      have hx16 : 16 ≤ x := by
        have hbR : (LIM_16_SQ_2D : ℝ) ≤ (e.r2Lo64 : ℝ) * ((tNum1024 : ℝ) * (tNum1024 : ℝ)) := by
          have := Nat.ble_eq.mp hbig; simp only [nat_mul_def] at this; exact_mod_cast this
        have hlim : (LIM_16_SQ_2D : ℝ) = 256 * (2 : ℝ) ^ 84 := by unfold LIM_16_SQ_2D; norm_num
        have hx2 : 256 ≤ x ^ 2 := by
          dsimp [x, t]; rw [mul_pow, hr_sq, div_pow]
          have hm := mul_le_mul_of_nonneg_right hRS.r2Lo64_le
            (by positivity : (0 : ℝ) ≤ (tNum1024 : ℝ) * (tNum1024 : ℝ))
          rw [hlim] at hbR; nlinarith
        nlinarith [hx_pos]
      let sc : SinCosVal4 :=
        if Nat.ble tNum1024 T_SPLIT_1024 then
          evalSinCosNat4 (Nat.div e.rHi 4) tNum1024
        else if Nat.beq (Nat.mod tNum1024 4) 0 && Nat.ble tNum1024 T_TAIL_1024 then
          evalSinCosNat4 e.rHi (Nat.div tNum1024 4)
        else ⟨false, sZero, sZero⟩
      let xLo40 := Nat.div (Nat.mul e.rHi tNum1024) 262144
      change (if (!(Nat.ble MIN_XLO40 xLo40) || !sc.ok) = true then _ else _) = _ at heval
      by_cases hsub : (!(Nat.ble MIN_XLO40 xLo40) || !sc.ok) = true
      · simp only [hsub, ↓reduceIte] at heval
        injection heval with hf _; exact False.elim (Bool.noConfusion hf)
      · simp only [hsub, Bool.false_eq_true, ↓reduceIte] at heval
        have hsub' : MIN_XLO40 ≤ xLo40 ∧ sc.ok = true := by
          revert hsub
          cases h1 : Nat.ble MIN_XLO40 xLo40 <;> cases h2 : sc.ok <;> simp [Nat.ble_eq] at h1 ⊢
          exact h1
        have hsc_sound : sc.sinVal.mag ≤ B_LO ∧ sc.cosVal.mag ≤ B_LO ∧
            |sc.sinVal.toReal - (B_LO : ℝ) * Real.sin x| ≤ 5 ∧
            |sc.cosVal.toReal - (B_LO : ℝ) * Real.cos x| ≤ 5 := by
          dsimp only [sc] at hsub' ⊢
          by_cases hsp : Nat.ble tNum1024 T_SPLIT_1024 = true
          · simp only [hsp, ↓reduceIte] at hsub' ⊢
            have htSplit : tNum1024 ≤ T_TAIL_NUM := by
              have := Nat.ble_eq.mp hsp; unfold T_SPLIT_1024 T_TAIL_NUM at *; exact this
            have hq_lo : ((Nat.div e.rHi 4 : Nat) : ℝ) ≤ (B_HI : ℝ) * (radR e / 4) := by
              have h4 : 4 * (e.rHi / 4) ≤ e.rHi := Nat.mul_div_le e.rHi 4
              have h4R : 4 * ((e.rHi / 4 : Nat) : ℝ) ≤ (e.rHi : ℝ) := by exact_mod_cast h4
              simp only [nat_div_def]; linarith [hRS.rHi_le]
            have hq_hi : (B_HI : ℝ) * (radR e / 4) ≤ ((Nat.div e.rHi 4 : Nat) : ℝ) + 1 := by
              have h4 : e.rHi < 4 * (e.rHi / 4 + 1) := Nat.lt_mul_div_succ e.rHi (by norm_num)
              have h4' : e.rHi + 1 ≤ 4 * (e.rHi / 4 + 1) := by omega
              have h4R : (e.rHi : ℝ) + 1 ≤ 4 * (((e.rHi / 4 : Nat) : ℝ) + 1) := by exact_mod_cast h4'
              simp only [nat_div_def]; linarith [hRS.le_rHi1]
            have hs := evalSinCosNat4_sound htSplit hq_lo hq_hi hsub'.2
            have hph : (radR e / 4) * ((tNum1024 : ℝ) / 256) = x := by dsimp [x, t]; ring
            simpa only [hph] using hs
          · have hspf : Nat.ble tNum1024 T_SPLIT_1024 = false := Bool.eq_false_iff.mpr hsp
            simp only [hspf, Bool.false_eq_true, ↓reduceIte] at hsub' ⊢
            by_cases hmod : (Nat.beq (Nat.mod tNum1024 4) 0 && Nat.ble tNum1024 T_TAIL_1024) = true
            · simp only [hmod, ↓reduceIte] at hsub' ⊢
              simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, nat_mod_def] at hmod
              have ht256_ub : Nat.div tNum1024 4 ≤ T_TAIL_NUM := by
                simp only [nat_div_def]; unfold T_TAIL_1024 at hmod; unfold T_TAIL_NUM; omega
              have hs := evalSinCosNat4_sound ht256_ub hRS.rHi_le hRS.le_rHi1 hsub'.2
              have hdiv4 : ((Nat.div tNum1024 4 : Nat) : ℝ) = (tNum1024 : ℝ) / 4 := by
                simp only [nat_div_def]
                have hm4 : 4 * (tNum1024 / 4) = tNum1024 := by omega
                have hm4R : 4 * ((tNum1024 / 4 : Nat) : ℝ) = (tNum1024 : ℝ) := by exact_mod_cast hm4
                linarith
              have hph : radR e * (((Nat.div tNum1024 4 : Nat) : ℝ) / 256) = x := by
                rw [hdiv4]; dsimp [x, t]; ring
              simpa only [hph] using hs
            · have hmf : (Nat.beq (Nat.mod tNum1024 4) 0 && Nat.ble tNum1024 T_TAIL_1024) = false :=
                Bool.eq_false_iff.mpr hmod
              simp only [hmf, Bool.false_eq_true, ↓reduceIte] at hsub'
              exact False.elim hsub'.2
        rcases hsc_sound with ⟨hsinM, hcosM, hsinE, hcosE⟩
        have ⟨hd0, hd1⟩ := nat_div_sub_le_one (e.rHi * tNum1024) 262144 (by norm_num)
        rw [Nat.cast_mul] at hd0 hd1
        have htR_ub : (tNum1024 : ℝ) ≤ 4194304 := by unfold T_TAIL_1024 at htUb; exact_mod_cast htUb
        have hx_scale : 1099511627776 * x = (((B_HI : ℝ) * radR e) * (tNum1024 : ℝ)) / 262144 := by
          dsimp [x, t]; unfold B_HI; norm_num; ring
        have hxLo_def : (xLo40 : ℝ) = (((e.rHi * tNum1024) / 262144 : Nat) : ℝ) := rfl
        have hxLo_le : (xLo40 : ℝ) ≤ 1099511627776 * x := by
          have hm := mul_le_mul_of_nonneg_right hRS.rHi_le (Nat.cast_nonneg tNum1024)
          rw [hxLo_def, hx_scale]; linarith
        have hxLo_diff : 1099511627776 * x - (xLo40 : ℝ) ≤ 4097 := by
          have hm := mul_le_mul_of_nonneg_right hRS.le_rHi1 (Nat.cast_nonneg tNum1024)
          rw [hxLo_def, hx_scale]; linarith
        have hpoly := hankel_poly_err_2d hx16 hsub'.1 hxLo_le hxLo_diff
        rcases hankel_coarse_2d hx16 with ⟨hcA1, hcB1, hcA2, hcB2⟩
        rcases checkSqrt1024_sound hsq with ⟨hsq_lo, hsq_hi⟩
        have hsq_hi' : (SHIFT28 : ℝ) * Real.sqrt t ≤ ((Nat.add s24 1 : Nat) : ℝ) := by
          simp only [nat_add_def]; push_cast; exact hsq_hi
        have hden32_1 : 1 ≤ Nat.mul tNum1024 s24 := Nat.mul_le_mul ht1 hs1
        have hden32_lo : ((Nat.mul tNum1024 s24 : Nat) : ℝ) ≤ (2 : ℝ) ^ 38 * (t * Real.sqrt t) := by
          simp only [nat_mul_def]; push_cast
          have hm := mul_le_mul_of_nonneg_left hsq_lo (Nat.cast_nonneg tNum1024)
          have heq : (tNum1024 : ℝ) * ((SHIFT28 : ℝ) * Real.sqrt t) = (2 : ℝ) ^ 38 * (t * Real.sqrt t) := by
            dsimp [t]; unfold SHIFT28; norm_num; ring
          linarith
        have hden32_hi : (2 : ℝ) ^ 38 * (t * Real.sqrt t) ≤
            ((Nat.mul tNum1024 (Nat.add s24 1) : Nat) : ℝ) := by
          simp only [nat_mul_def, nat_add_def]; push_cast
          have hm := mul_le_mul_of_nonneg_left hsq_hi (Nat.cast_nonneg tNum1024)
          have heq : (tNum1024 : ℝ) * ((SHIFT28 : ℝ) * Real.sqrt t) = (2 : ℝ) ^ 38 * (t * Real.sqrt t) := by
            dsimp [t]; unfold SHIFT28; norm_num; ring
          linarith
        let pq1 := evalHankelP1Q1 xLo40
        let a1 := sSub pq1.2 pq1.1
        let b1 := sAdd pq1.1 pq1.2
        have ha1_err : |a1.toReal - (B_LO : ℝ) * (-hankelP1 x + hankelQ1 x)| ≤ 11 := by
          dsimp only [a1, pq1]; rw [sSub_toReal]
          have p1e := abs_le.mp hpoly.1; have q1e := abs_le.mp hpoly.2.1
          rw [abs_le]; constructor <;> linarith
        have hb1_err : |b1.toReal - (B_LO : ℝ) * (hankelP1 x + hankelQ1 x)| ≤ 11 := by
          dsimp only [b1, pq1]; rw [sAdd_toReal]
          have p1e := abs_le.mp hpoly.1; have q1e := abs_le.mp hpoly.2.1
          rw [abs_le]; constructor <;> linarith
        have ⟨hbilA1_hi, hbilA1_lo⟩ := sint_bilinear_blo_err_2d hcosM hcosE ha1_err hcA1
        have ⟨hbilB1_hi, hbilB1_lo⟩ := sint_bilinear_blo_err_2d hsinM hsinE hb1_err hcB1
        let pq2 := evalHankelP2Q2 xLo40
        let a2 := sNeg (sAdd pq2.1 pq2.2)
        let b2 := sSub pq2.2 pq2.1
        have ha2_err : |a2.toReal - (B_LO : ℝ) * (-hankelP2 x - hankelQ2 x)| ≤ 19 := by
          dsimp only [a2, pq2]; rw [sNeg_toReal, sAdd_toReal]
          have p2e := abs_le.mp hpoly.2.2.1; have q2e := abs_le.mp hpoly.2.2.2
          rw [abs_le]; constructor <;> linarith
        have hb2_err : |b2.toReal - (B_LO : ℝ) * (-hankelP2 x + hankelQ2 x)| ≤ 19 := by
          dsimp only [b2, pq2]; rw [sSub_toReal]
          have p2e := abs_le.mp hpoly.2.2.1; have q2e := abs_le.mp hpoly.2.2.2
          rw [abs_le]; constructor <;> linarith
        have ⟨hbilA2_hi, hbilA2_lo⟩ := sint_bilinear_blo_err_2d hcosM hcosE ha2_err hcA2
        have ⟨hbilB2_hi, hbilB2_lo⟩ := sint_bilinear_blo_err_2d hsinM hsinE hb2_err hcB2
        have hwkb1 := abs_le.mp (abs_sqrt_mul_besselJ_one_sub_hankelH1_le hx16)
        have hwkb2 := abs_le.mp (abs_sqrt_mul_besselJ_two_sub_hankelH2_le hx16)
        have hB1 : 1 ≤ B_HI := by unfold B_HI; norm_num
        have hBLO_val : (B_LO : ℝ) = 2147483648 := by unfold B_LO; norm_num
        have hBLO_pos : (0 : ℝ) < (B_LO : ℝ) := by rw [hBLO_val]; norm_num
        have hamp_eq : hankelAmp = (HANKEL_AMP_HI : ℝ) / (B_HI : ℝ) := by
          unfold hankelAmp HANKEL_AMP_HI B_HI; norm_num
        have hamp_val : (HANKEL_AMP_HI : ℝ) / (B_HI : ℝ) ≤ 5642 / 10000 := by
          unfold HANKEL_AMP_HI B_HI; norm_num
        have hamp_nn : 0 ≤ (HANKEL_AMP_HI : ℝ) / (B_HI : ℝ) := by unfold HANKEL_AMP_HI B_HI; positivity
        have hPAD1 : (PAD_H1_BLO : ℝ) = 350 := by unfold PAD_H1_BLO; norm_num
        have hPAD2 : (PAD_H2_BLO : ℝ) = 465 := by unfold PAD_H2_BLO; norm_num
        have hsqx : Real.sqrt x = Real.sqrt (radR e) * Real.sqrt t := Real.sqrt_mul hRS.r_pos.le t
        have hsqr_ne : Real.sqrt (radR e) ≠ 0 := (Real.sqrt_pos.mpr hRS.r_pos).ne'
        have hsqt_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht_pos).ne'
        have hsqx_ne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx_pos).ne'
        have hr_ne : radR e ≠ 0 := hRS.r_pos.ne'
        have ht_ne : t ≠ 0 := ht_pos.ne'
        have hom_split : omega4 x =
            (2 / (radR e * Real.sqrt (radR e))) * (1 / (t * Real.sqrt t)) *
              (Real.sqrt x * TruthMines.UnitDistanceDensity4D.besselJ 1 x) := by
          have hm1 := mul_omega4_eq_two_besselJ_one x
          have h1 : omega4 x = 2 * TruthMines.UnitDistanceDensity4D.besselJ 1 x / x := by
            rw [eq_div_iff hx_pos.ne']; linarith
          rw [h1, hsqx]; dsimp [x]; field_simp [hr_ne, ht_ne, hsqr_ne, hsqt_ne]
        have hj2_split : TruthMines.UnitDistanceDensity4D.besselJ 2 x =
            (1 / Real.sqrt (radR e)) * (1 / Real.sqrt t) *
              (Real.sqrt x * TruthMines.UnitDistanceDensity4D.besselJ 2 x) := by
          rw [hsqx]; field_simp [hsqr_ne, hsqt_ne]
        rw [besselJ0_eq_omega4_sub_j2]
        cases hwn : e.wNeg
        · -- e.wNeg = false (w = +wMag)
          simp only [hwn, Bool.not_false, ↓reduceIte] at heval
          injection heval with _ hterm; subst hterm
          rw [sAdd_toReal]; unfold radW; rw [hwn]; simp only [Bool.false_eq_true, ↓reduceIte]
          -- 1. omLb <= wMag * omega4 x
          let c1Lo := sAdd (sFloorDiv (sMul a1 sc.cosVal) B_LO) (sFloorDiv (sMul b1 sc.sinVal) B_LO)
          let h1Lo := sSub (sFloorDiv (sMulNat c1Lo HANKEL_AMP_HI) B_HI) (sOfNat PAD_H1_BLO)
          have hc1_le : c1Lo.toReal ≤ (B_LO : ℝ) * ((-hankelP1 x + hankelQ1 x) * Real.cos x +
              (hankelP1 x + hankelQ1 x) * Real.sin x) + 44 := by
            dsimp only [c1Lo]; rw [sAdd_toReal]; linarith
          have hh1_lb : h1Lo.toReal / (B_LO : ℝ) ≤
              Real.sqrt x * TruthMines.UnitDistanceDensity4D.besselJ 1 x := by
            have hfl := (sFloorDiv_bounds (sMulNat c1Lo HANKEL_AMP_HI) hB1).1
            rw [sMulNat_toReal] at hfl
            have hmd : c1Lo.toReal * (HANKEL_AMP_HI : ℝ) / (B_HI : ℝ) =
                c1Lo.toReal * ((HANKEL_AMP_HI : ℝ) / (B_HI : ℝ)) := by ring
            rw [hmd] at hfl
            have hhank : c1Lo.toReal * ((HANKEL_AMP_HI : ℝ) / (B_HI : ℝ)) ≤
                (B_LO : ℝ) * hankelH1 x + 44 * (5642 / 10000) := by
              unfold hankelH1; rw [hamp_eq]
              have hm1 := mul_le_mul_of_nonneg_right hc1_le hamp_nn
              have hm2 : 44 * ((HANKEL_AMP_HI : ℝ) / (B_HI : ℝ)) ≤ 44 * (5642 / 10000) :=
                mul_le_mul_of_nonneg_left hamp_val (by norm_num)
              linarith
            have hh1_tr : h1Lo.toReal =
                (sFloorDiv (sMulNat c1Lo HANKEL_AMP_HI) B_HI).toReal - 350 := by
              dsimp only [h1Lo]; rw [sSub_toReal, sOfNat_toReal, hPAD1]
            rw [div_le_iff₀ hBLO_pos]; rw [hBLO_val] at hhank ⊢; linarith
          have hom_sc := scaleDivLb_sound hden32_1 hRS.w32_le hRS.le_w32 hden32_lo hden32_hi hh1_lb
            (shift := 16384)
          have hom_eq_rhs : (((2 : ℝ) ^ 24 * (2 * (e.wMag : ℝ) / (radR e * Real.sqrt (radR e)))) *
              ((16384 : Nat) : ℝ) / ((2 : ℝ) ^ 38 * (t * Real.sqrt t))) *
              (Real.sqrt x * TruthMines.UnitDistanceDensity4D.besselJ 1 x) =
              (e.wMag : ℝ) * omega4 x := by
            push_cast; rw [hom_split]; field_simp [hr_ne, ht_ne, hsqr_ne, hsqt_ne]; ring
          rw [hom_eq_rhs] at hom_sc
          -- 2. j2Lb <= - wMag * besselJ 2 x
          let c2Hi := sAdd (sCeilDiv (sMul a2 sc.cosVal) B_LO) (sCeilDiv (sMul b2 sc.sinVal) B_LO)
          let h2Hi := sAdd (sCeilDiv (sMulNat c2Hi HANKEL_AMP_HI) B_HI) (sOfNat PAD_H2_BLO)
          have hc2_ge : (B_LO : ℝ) * ((-hankelP2 x - hankelQ2 x) * Real.cos x +
              (-hankelP2 x + hankelQ2 x) * Real.sin x) - 60 ≤ c2Hi.toReal := by
            dsimp only [c2Hi]; rw [sAdd_toReal]; linarith
          have hh2_ub : Real.sqrt x * TruthMines.UnitDistanceDensity4D.besselJ 2 x ≤
              h2Hi.toReal / (B_LO : ℝ) := by
            have hcl := (sCeilDiv_bounds (sMulNat c2Hi HANKEL_AMP_HI) hB1).1
            rw [sMulNat_toReal] at hcl
            have hmd : c2Hi.toReal * (HANKEL_AMP_HI : ℝ) / (B_HI : ℝ) =
                c2Hi.toReal * ((HANKEL_AMP_HI : ℝ) / (B_HI : ℝ)) := by ring
            rw [hmd] at hcl
            have hhank : (B_LO : ℝ) * hankelH2 x ≤
                c2Hi.toReal * ((HANKEL_AMP_HI : ℝ) / (B_HI : ℝ)) + 60 * (5642 / 10000) := by
              unfold hankelH2; rw [hamp_eq]
              have hm1 := mul_le_mul_of_nonneg_right hc2_ge hamp_nn
              have hm2 : 60 * ((HANKEL_AMP_HI : ℝ) / (B_HI : ℝ)) ≤ 60 * (5642 / 10000) :=
                mul_le_mul_of_nonneg_left hamp_val (by norm_num)
              linarith
            have hh2_tr : h2Hi.toReal =
                (sCeilDiv (sMulNat c2Hi HANKEL_AMP_HI) B_HI).toReal + 465 := by
              dsimp only [h2Hi]; rw [sAdd_toReal, sOfNat_toReal, hPAD2]
            rw [le_div_iff₀ hBLO_pos]; rw [hBLO_val] at hhank ⊢; linarith
          have hh2_neg : (sNeg h2Hi).toReal / (B_LO : ℝ) ≤
              -(Real.sqrt x * TruthMines.UnitDistanceDensity4D.besselJ 2 x) := by
            rw [sNeg_toReal, neg_div]; linarith
          have hj2_sc := scaleDivLb_sound hs1 hRS.w12_le hRS.le_w12 hsq_lo hsq_hi' hh2_neg
            (shift := 256)
          have hj2_eq_rhs : (((2 : ℝ) ^ 20 * ((e.wMag : ℝ) / Real.sqrt (radR e))) *
              ((256 : Nat) : ℝ) / ((SHIFT28 : ℝ) * Real.sqrt t)) *
              -(Real.sqrt x * TruthMines.UnitDistanceDensity4D.besselJ 2 x) =
              -(e.wMag : ℝ) * TruthMines.UnitDistanceDensity4D.besselJ 2 x := by
            push_cast; rw [hj2_split, hsqx]; unfold SHIFT28; field_simp [hsqr_ne, hsqt_ne]; ring
          dsimp only [t] at hj2_eq_rhs
          rw [hj2_eq_rhs] at hj2_sc
          change (scaleDivLb e.w32Lo e.w32Ub 16384 (Nat.mul tNum1024 s24)
              (Nat.mul tNum1024 (Nat.add s24 1)) h1Lo).toReal +
            (scaleDivLb e.w12Lo e.w12Ub 256 s24 (Nat.add s24 1) (sNeg h2Hi)).toReal ≤
            (e.wMag : ℝ) * (omega4 x - TruthMines.UnitDistanceDensity4D.besselJ 2 x)
          linarith
        · -- e.wNeg = true (w = -wMag)
          simp only [hwn, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval
          injection heval with _ hterm; subst hterm
          rw [sAdd_toReal]; unfold radW; rw [hwn]; simp only [↓reduceIte]
          -- 1. omLb <= - wMag * omega4 x
          let c1Hi := sAdd (sCeilDiv (sMul a1 sc.cosVal) B_LO) (sCeilDiv (sMul b1 sc.sinVal) B_LO)
          let h1Hi := sAdd (sCeilDiv (sMulNat c1Hi HANKEL_AMP_HI) B_HI) (sOfNat PAD_H1_BLO)
          have hc1_ge : (B_LO : ℝ) * ((-hankelP1 x + hankelQ1 x) * Real.cos x +
              (hankelP1 x + hankelQ1 x) * Real.sin x) - 44 ≤ c1Hi.toReal := by
            dsimp only [c1Hi]; rw [sAdd_toReal]; linarith
          have hh1_ub : Real.sqrt x * TruthMines.UnitDistanceDensity4D.besselJ 1 x ≤
              h1Hi.toReal / (B_LO : ℝ) := by
            have hcl := (sCeilDiv_bounds (sMulNat c1Hi HANKEL_AMP_HI) hB1).1
            rw [sMulNat_toReal] at hcl
            have hmd : c1Hi.toReal * (HANKEL_AMP_HI : ℝ) / (B_HI : ℝ) =
                c1Hi.toReal * ((HANKEL_AMP_HI : ℝ) / (B_HI : ℝ)) := by ring
            rw [hmd] at hcl
            have hhank : (B_LO : ℝ) * hankelH1 x ≤
                c1Hi.toReal * ((HANKEL_AMP_HI : ℝ) / (B_HI : ℝ)) + 44 * (5642 / 10000) := by
              unfold hankelH1; rw [hamp_eq]
              have hm1 := mul_le_mul_of_nonneg_right hc1_ge hamp_nn
              have hm2 : 44 * ((HANKEL_AMP_HI : ℝ) / (B_HI : ℝ)) ≤ 44 * (5642 / 10000) :=
                mul_le_mul_of_nonneg_left hamp_val (by norm_num)
              linarith
            have hh1_tr : h1Hi.toReal =
                (sCeilDiv (sMulNat c1Hi HANKEL_AMP_HI) B_HI).toReal + 350 := by
              dsimp only [h1Hi]; rw [sAdd_toReal, sOfNat_toReal, hPAD1]
            rw [le_div_iff₀ hBLO_pos]; rw [hBLO_val] at hhank ⊢; linarith
          have hh1_neg : (sNeg h1Hi).toReal / (B_LO : ℝ) ≤
              -(Real.sqrt x * TruthMines.UnitDistanceDensity4D.besselJ 1 x) := by
            rw [sNeg_toReal, neg_div]; linarith
          have hom_sc := scaleDivLb_sound hden32_1 hRS.w32_le hRS.le_w32 hden32_lo hden32_hi hh1_neg
            (shift := 16384)
          have hom_eq_rhs : (((2 : ℝ) ^ 24 * (2 * (e.wMag : ℝ) / (radR e * Real.sqrt (radR e)))) *
              ((16384 : Nat) : ℝ) / ((2 : ℝ) ^ 38 * (t * Real.sqrt t))) *
              -(Real.sqrt x * TruthMines.UnitDistanceDensity4D.besselJ 1 x) =
              -(e.wMag : ℝ) * omega4 x := by
            push_cast; rw [hom_split]; field_simp [hr_ne, ht_ne, hsqr_ne, hsqt_ne]; ring
          rw [hom_eq_rhs] at hom_sc
          -- 2. j2Lb <= + wMag * besselJ 2 x
          let c2Lo := sAdd (sFloorDiv (sMul a2 sc.cosVal) B_LO) (sFloorDiv (sMul b2 sc.sinVal) B_LO)
          let h2Lo := sSub (sFloorDiv (sMulNat c2Lo HANKEL_AMP_HI) B_HI) (sOfNat PAD_H2_BLO)
          have hc2_le : c2Lo.toReal ≤ (B_LO : ℝ) * ((-hankelP2 x - hankelQ2 x) * Real.cos x +
              (-hankelP2 x + hankelQ2 x) * Real.sin x) + 60 := by
            dsimp only [c2Lo]; rw [sAdd_toReal]; linarith
          have hh2_lb : h2Lo.toReal / (B_LO : ℝ) ≤
              Real.sqrt x * TruthMines.UnitDistanceDensity4D.besselJ 2 x := by
            have hfl := (sFloorDiv_bounds (sMulNat c2Lo HANKEL_AMP_HI) hB1).1
            rw [sMulNat_toReal] at hfl
            have hmd : c2Lo.toReal * (HANKEL_AMP_HI : ℝ) / (B_HI : ℝ) =
                c2Lo.toReal * ((HANKEL_AMP_HI : ℝ) / (B_HI : ℝ)) := by ring
            rw [hmd] at hfl
            have hhank : c2Lo.toReal * ((HANKEL_AMP_HI : ℝ) / (B_HI : ℝ)) ≤
                (B_LO : ℝ) * hankelH2 x + 60 * (5642 / 10000) := by
              unfold hankelH2; rw [hamp_eq]
              have hm1 := mul_le_mul_of_nonneg_right hc2_le hamp_nn
              have hm2 : 60 * ((HANKEL_AMP_HI : ℝ) / (B_HI : ℝ)) ≤ 60 * (5642 / 10000) :=
                mul_le_mul_of_nonneg_left hamp_val (by norm_num)
              linarith
            have hh2_tr : h2Lo.toReal =
                (sFloorDiv (sMulNat c2Lo HANKEL_AMP_HI) B_HI).toReal - 465 := by
              dsimp only [h2Lo]; rw [sSub_toReal, sOfNat_toReal, hPAD2]
            rw [div_le_iff₀ hBLO_pos]; rw [hBLO_val] at hhank ⊢; linarith
          have hj2_sc := scaleDivLb_sound hs1 hRS.w12_le hRS.le_w12 hsq_lo hsq_hi' hh2_lb
            (shift := 256)
          have hj2_eq_rhs : (((2 : ℝ) ^ 20 * ((e.wMag : ℝ) / Real.sqrt (radR e))) *
              ((256 : Nat) : ℝ) / ((SHIFT28 : ℝ) * Real.sqrt t)) *
              (Real.sqrt x * TruthMines.UnitDistanceDensity4D.besselJ 2 x) =
              (e.wMag : ℝ) * TruthMines.UnitDistanceDensity4D.besselJ 2 x := by
            push_cast; rw [hj2_split, hsqx]; unfold SHIFT28; field_simp [hsqr_ne, hsqt_ne]; ring
          dsimp only [t] at hj2_eq_rhs
          rw [hj2_eq_rhs] at hj2_sc
          change (scaleDivLb e.w32Lo e.w32Ub 16384 (Nat.mul tNum1024 s24)
              (Nat.mul tNum1024 (Nat.add s24 1)) (sNeg h1Hi)).toReal +
            (scaleDivLb e.w12Lo e.w12Ub 256 s24 (Nat.add s24 1) h2Lo).toReal ≤
            -(e.wMag : ℝ) * (omega4 x - TruthMines.UnitDistanceDensity4D.besselJ 2 x)
          linarith
    · have hbf : Nat.ble LIM_16_SQ_2D (Nat.mul e.r2Lo64 (tNum1024 * tNum1024)) = false :=
        Bool.eq_false_iff.mpr hbig
      simp only [hbf, Bool.false_eq_true, ↓reduceIte] at heval
      injection heval with hf _; exact False.elim (Bool.noConfusion hf)

/-! ### Endpoint, Curvature, Dyadic Chain, and Asymptotic Tail Soundness -/

def profile2DReal (c0Minus1 : Nat) (rads : List RadiusEntry2D) (t : ℝ) : ℝ :=
  (c0Minus1 : ℝ) +
    (rads.map fun e => radW e * TruthMines.UnitDistanceDensity4D.besselJ 0 (radR e * t)).sum

def profile2DDeriv1 (rads : List RadiusEntry2D) (t : ℝ) : ℝ :=
  (rads.map fun e =>
    radW e * radR e * (-TruthMines.UnitDistanceDensity4D.besselJ 1 (radR e * t))).sum

def profile2DDeriv2 (rads : List RadiusEntry2D) (t : ℝ) : ℝ :=
  (rads.map fun e => radW e * (radR e) ^ 2 * besselJ0Deriv2 (radR e * t)).sum

private lemma hasDerivAt_list_sum {α : Type} (xs : List α) (f f' : α → ℝ → ℝ) (t : ℝ)
    (hf : ∀ a ∈ xs, HasDerivAt (f a) (f' a t) t) :
    HasDerivAt (fun u => (xs.map fun a => f a u).sum) ((xs.map fun a => f' a t).sum) t := by
  induction xs with
  | nil => simpa using hasDerivAt_const t (0 : ℝ)
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (hf a List.mem_cons_self).add
      (ih fun b hb => hf b (List.mem_cons_of_mem a hb))

theorem hasDerivAt_profile2DReal (c0Minus1 : Nat) (rads : List RadiusEntry2D) (t : ℝ) :
    HasDerivAt (profile2DReal c0Minus1 rads) (profile2DDeriv1 rads t) t := by
  unfold profile2DReal profile2DDeriv1
  refine ((hasDerivAt_const t (c0Minus1 : ℝ)).add
    (hasDerivAt_list_sum rads
      (fun e u => radW e * TruthMines.UnitDistanceDensity4D.besselJ 0 (radR e * u))
      (fun e u => radW e * radR e * (-TruthMines.UnitDistanceDensity4D.besselJ 1 (radR e * u))) t
      fun e _ => ?_)).congr_deriv (by ring)
  have h1 := (hasDerivAt_besselJ_zero (radR e * t)).comp t
    ((hasDerivAt_id' t).const_mul (radR e))
  refine (h1.const_mul (radW e)).congr_deriv ?_
  ring

theorem hasDerivAt_profile2DDeriv1 (rads : List RadiusEntry2D) (t : ℝ) :
    HasDerivAt (profile2DDeriv1 rads) (profile2DDeriv2 rads t) t := by
  unfold profile2DDeriv1 profile2DDeriv2
  refine hasDerivAt_list_sum rads
    (fun e u => radW e * radR e * (-TruthMines.UnitDistanceDensity4D.besselJ 1 (radR e * u)))
    (fun e u => radW e * (radR e) ^ 2 * besselJ0Deriv2 (radR e * u)) t fun e _ => ?_
  have h1 := (hasDerivAt_besselJ0_deriv1_4d (radR e * t)).comp t
    ((hasDerivAt_id' t).const_mul (radR e))
  refine (h1.const_mul (radW e * radR e)).congr_deriv ?_
  ring

def RadiiListSound2D : Nat → List (Bool × Nat) → List RadiusEntry2D → Prop
  | _, [], [] => True
  | d, w :: ws, e :: es =>
    RadiusSound2D (listGetDflt ⟨0, 0, 0, 0⟩ x31DistTable d) w e ∧
    RadiiListSound2D (d + 1) ws es
  | _, _, _ => False

theorem checkAllRadii2D_sound (hq80 : checkAllQuadSqrts80 = true) :
    ∀ (d : Nat) (ws : List (Bool × Nat)) (es : List RadiusEntry2D),
      checkAllRadii2D d ws es = true → RadiiListSound2D d ws es
  | _, [], [], _ => trivial
  | _, [], _ :: _, h => Bool.noConfusion h
  | _, _ :: _, [], h => Bool.noConfusion h
  | d, w :: ws, e :: es, h => by
    unfold checkAllRadii2D at h
    simp only [Bool.and_eq_true, nat_add_def] at h
    exact ⟨checkRadiusEntry2D_sound hq80 h.1, checkAllRadii2D_sound hq80 (d + 1) ws es h.2⟩

def RadiusBound2D (e : RadiusEntry2D) : Prop :=
  ∃ q w, RadiusSound2D q w e

theorem radiiListSound2D_forall :
    ∀ (d : Nat) (ws : List (Bool × Nat)) (es : List RadiusEntry2D),
      RadiiListSound2D d ws es → ∀ e ∈ es, RadiusBound2D e
  | _, [], [], _, _, hm => nomatch hm
  | _, [], _ :: _, h, _, _ => False.elim h
  | _, _ :: _, [], h, _, _ => False.elim h
  | d, w :: ws, e0 :: es, ⟨h0, hrest⟩, e, hm => by
    rcases List.mem_cons.mp hm with rfl | hmem
    · exact ⟨_, _, h0⟩
    · exact radiiListSound2D_forall (d + 1) ws es hrest e hmem

private lemma sumAtZero2D_eq (es : List RadiusEntry2D) (acc : SInt) :
    (sumAtZero2D es acc).toReal =
      acc.toReal +
        (es.map fun e =>
          radW e * TruthMines.UnitDistanceDensity4D.besselJ 0 (radR e * 0)).sum := by
  induction es generalizing acc with
  | nil => simp [sumAtZero2D]
  | cons e rest ih =>
    simp only [sumAtZero2D, ih, sAdd_toReal, List.map_cons, List.sum_cons, mul_zero,
      TruthMines.UnitDistanceDensity4D.besselJ_zero_at_zero, mul_one]
    have hw : (SInt.mk e.wNeg e.wMag).toReal = radW e := rfl
    rw [hw]; ring

private lemma evalRadii2DLoop_sound {tNum1024 s24 : Nat}
    (ht1 : 1 ≤ tNum1024) (htUb : tNum1024 ≤ T_TAIL_1024) (hs1 : 1 ≤ s24)
    (hsq : checkSqrt1024 tNum1024 s24 = true) :
    ∀ (es : List RadiusEntry2D) (_hes : ∀ e ∈ es, RadiusBound2D e) (acc : SInt)
      {ok : Bool} {res : SInt},
      evalRadii2DLoop tNum1024 (tNum1024 * tNum1024) s24 es acc = (ok, res) →
      ok = true →
      res.toReal ≤ acc.toReal +
        (es.map fun e =>
          radW e * TruthMines.UnitDistanceDensity4D.besselJ 0
            (radR e * ((tNum1024 : ℝ) / 1024))).sum
  | [], _, acc, _, res, heval, _ => by
    simp only [evalRadii2DLoop, List.map_nil, List.sum_nil, add_zero] at heval ⊢
    injection heval with _ hres; subst hres; exact le_rfl
  | e :: rest, hes, acc, _, res, heval, hok => by
    subst hok
    unfold evalRadii2DLoop at heval
    rcases heq : evalRadius2DLb tNum1024 (tNum1024 * tNum1024) s24 e with ⟨okE, termE⟩
    simp only [heq] at heval
    cases okE
    · simp at heval
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval
      rcases hes e List.mem_cons_self with ⟨_, _, hRS⟩
      have hterm := evalRadius2DLb_sound hRS ht1 htUb hs1 hsq heq rfl
      rcases hacc' : sAdd acc termE with ⟨ng, mg⟩
      rw [strictNat_eq] at heval
      simp only [hacc'] at heval
      have hih := evalRadii2DLoop_sound ht1 htUb hs1 hsq rest
        (fun b hb => hes b (List.mem_cons_of_mem e hb)) ⟨ng, mg⟩ heval rfl
      have htr : (SInt.mk ng mg).toReal = acc.toReal + termE.toReal := by
        rw [← hacc', sAdd_toReal]
      simp only [List.map_cons, List.sum_cons]
      linarith

theorem evalProfile2DEndpointLb_sound {c0Minus1 : Nat} {rads : List RadiusEntry2D}
    (hrads : ∀ e ∈ rads, RadiusBound2D e)
    {tNum1024 s24 : Nat} {ok : Bool} {lb : SInt}
    (heval : evalProfile2DEndpointLb c0Minus1 rads tNum1024 s24 = (ok, lb))
    (hok : ok = true) :
    (tNum1024 = 0 ∧ s24 = 0 ∨
      1 ≤ tNum1024 ∧ tNum1024 ≤ T_TAIL_1024 ∧ 1 ≤ s24 ∧ checkSqrt1024 tNum1024 s24 = true) ∧
    lb.toReal ≤ profile2DReal c0Minus1 rads ((tNum1024 : ℝ) / 1024) := by
  subst hok
  unfold evalProfile2DEndpointLb at heval
  by_cases ht0 : Nat.beq tNum1024 0 = true
  · simp only [ht0, ↓reduceIte] at heval
    have ht_eq : tNum1024 = 0 := Nat.beq_eq.mp ht0
    by_cases hs0 : Nat.beq s24 0 = true
    · simp only [hs0, ↓reduceIte] at heval
      injection heval with _ hlb; subst hlb
      refine ⟨Or.inl ⟨ht_eq, Nat.beq_eq.mp hs0⟩, ?_⟩
      subst ht_eq; simp only [Nat.cast_zero, zero_div]
      rw [sumAtZero2D_eq, sOfNat_toReal]; exact le_rfl
    · have hsf : Nat.beq s24 0 = false := Bool.eq_false_iff.mpr hs0
      simp only [hsf, Bool.false_eq_true, ↓reduceIte] at heval
      injection heval with hf _; exact False.elim (Bool.noConfusion hf)
  · have htf : Nat.beq tNum1024 0 = false := Bool.eq_false_iff.mpr ht0
    simp only [htf, Bool.false_eq_true, ↓reduceIte] at heval
    by_cases hg : (Nat.ble 1 tNum1024 && Nat.ble tNum1024 T_TAIL_1024 &&
        Nat.ble 1 s24 && checkSqrt1024 tNum1024 s24) = true
    · simp only [hg, Bool.not_true, Bool.false_eq_true, ↓reduceIte, nat_mul_def] at heval
      have hg' := hg
      simp only [Bool.and_eq_true, Nat.ble_eq] at hg'
      rcases hg' with ⟨⟨⟨ht1, htUb⟩, hs1⟩, hsq⟩
      refine ⟨Or.inr ⟨ht1, htUb, hs1, hsq⟩, ?_⟩
      have hl := evalRadii2DLoop_sound ht1 htUb hs1 hsq rads hrads (sOfNat c0Minus1) heval rfl
      rw [sOfNat_toReal] at hl
      exact hl
    · have hgf : (Nat.ble 1 tNum1024 && Nat.ble tNum1024 T_TAIL_1024 &&
          Nat.ble 1 s24 && checkSqrt1024 tNum1024 s24) = false := Bool.eq_false_iff.mpr hg
      simp only [hgf, Bool.not_false, ↓reduceIte] at heval
      injection heval with hf _; exact False.elim (Bool.noConfusion hf)

private lemma sumCurvMax2D_bound :
    ∀ (es : List RadiusEntry2D) (_hes : ∀ e ∈ es, RadiusBound2D e) (acc : Nat) (s : ℝ),
      (acc : ℝ) + (es.map fun e => |radW e * (radR e) ^ 2 * besselJ0Deriv2 (radR e * s)|).sum ≤
        (sumCurvMax2D es acc : ℝ)
  | [], _, acc, _ => by simp [sumCurvMax2D]
  | e :: rest, hes, acc, s => by
    simp only [sumCurvMax2D, nat_add_def, List.map_cons, List.sum_cons]
    rcases hes e List.mem_cons_self with ⟨_, _, hRS⟩
    have hih := sumCurvMax2D_bound rest (fun b hb => hes b (List.mem_cons_of_mem e hb))
      (acc + e.curvMaxUb) s
    rw [Nat.cast_add] at hih
    have habsW : |radW e| = (e.wMag : ℝ) := by unfold radW; cases e.wNeg <;> simp
    have hterm : |radW e * (radR e) ^ 2 * besselJ0Deriv2 (radR e * s)| ≤ (e.curvMaxUb : ℝ) := by
      rw [abs_mul, abs_mul, habsW, abs_of_nonneg (sq_nonneg _)]
      calc (e.wMag : ℝ) * (radR e) ^ 2 * |besselJ0Deriv2 (radR e * s)|
        _ ≤ (e.wMag : ℝ) * (radR e) ^ 2 * 1 :=
            mul_le_mul_of_nonneg_left (abs_besselJ0Deriv2_le_one _) (by positivity)
        _ ≤ (e.curvMaxUb : ℝ) := by linarith [hRS.curvMax_ge]
    linarith

private lemma evalCurv2DLoop_bound {loNum1024 s24 : Nat}
    (hlo1 : 1 ≤ loNum1024) (hs1 : 1 ≤ s24)
    (hsq : checkSqrt1024 loNum1024 s24 = true) :
    ∀ (es : List RadiusEntry2D) (_hes : ∀ e ∈ es, RadiusBound2D e) (acc : Nat)
      {s : ℝ} (_hs : (loNum1024 : ℝ) / 1024 ≤ s),
      (acc : ℝ) + (es.map fun e => |radW e * (radR e) ^ 2 * besselJ0Deriv2 (radR e * s)|).sum ≤
        (evalCurv2DLoop (loNum1024 * loNum1024) s24 es acc : ℝ)
  | [], _, acc, _, _ => by simp [evalCurv2DLoop]
  | e :: rest, hes, acc, s, hs_ge => by
    unfold evalCurv2DLoop
    rw [strictNat_eq]
    simp only [nat_add_def, nat_mul_def, List.map_cons, List.sum_cons]
    rcases hes e List.mem_cons_self with ⟨_, _, hRS⟩
    let term : Nat :=
      if Nat.ble LIM_4_SQ_2D (e.r2Lo64 * (loNum1024 * loNum1024)) then
        let dec := cdivNat (e.curvDecayUb * 1024) s24
        if Nat.ble dec e.curvMaxUb then dec else e.curvMaxUb
      else e.curvMaxUb
    have hih := evalCurv2DLoop_bound hlo1 hs1 hsq rest
      (fun b hb => hes b (List.mem_cons_of_mem e hb)) (acc + term) hs_ge
    rw [Nat.cast_add] at hih
    have habsW : |radW e| = (e.wMag : ℝ) := by unfold radW; cases e.wNeg <;> simp
    have hmax_bnd : |radW e * (radR e) ^ 2 * besselJ0Deriv2 (radR e * s)| ≤ (e.curvMaxUb : ℝ) := by
      rw [abs_mul, abs_mul, habsW, abs_of_nonneg (sq_nonneg _)]
      calc (e.wMag : ℝ) * (radR e) ^ 2 * |besselJ0Deriv2 (radR e * s)|
        _ ≤ (e.wMag : ℝ) * (radR e) ^ 2 * 1 :=
            mul_le_mul_of_nonneg_left (abs_besselJ0Deriv2_le_one _) (by positivity)
        _ ≤ (e.curvMaxUb : ℝ) := by linarith [hRS.curvMax_ge]
    have hterm_bnd : |radW e * (radR e) ^ 2 * besselJ0Deriv2 (radR e * s)| ≤ (term : ℝ) := by
      dsimp only [term]
      by_cases h4 : Nat.ble LIM_4_SQ_2D (e.r2Lo64 * (loNum1024 * loNum1024)) = true
      · simp only [h4, ↓reduceIte]
        by_cases hcmp : Nat.ble (cdivNat (e.curvDecayUb * 1024) s24) e.curvMaxUb = true
        · simp only [hcmp, ↓reduceIte]
          have hlo_pos : (0 : ℝ) < (loNum1024 : ℝ) / 1024 :=
            div_pos (by exact_mod_cast (by omega : 0 < loNum1024)) (by norm_num)
          have hrlo4 : 4 ≤ radR e * ((loNum1024 : ℝ) / 1024) := by
            have h4R : (LIM_4_SQ_2D : ℝ) ≤ (e.r2Lo64 : ℝ) * ((loNum1024 : ℝ) * (loNum1024 : ℝ)) := by
              exact_mod_cast (Nat.ble_eq.mp h4)
            have hlim : (LIM_4_SQ_2D : ℝ) = 16 * (2 : ℝ) ^ 84 := by unfold LIM_4_SQ_2D; norm_num
            have hr_sq : (radR e) ^ 2 = radR2 e := Real.sq_sqrt hRS.r2_pos.le
            have hsq4 : 16 ≤ (radR e * ((loNum1024 : ℝ) / 1024)) ^ 2 := by
              rw [mul_pow, hr_sq, div_pow]
              have hm := mul_le_mul_of_nonneg_right hRS.r2Lo64_le
                (by positivity : (0 : ℝ) ≤ (loNum1024 : ℝ) * (loNum1024 : ℝ))
              rw [hlim] at h4R; nlinarith
            have hpos := mul_pos hRS.r_pos hlo_pos
            nlinarith
          have hrs_ge : radR e * ((loNum1024 : ℝ) / 1024) ≤ radR e * s :=
            mul_le_mul_of_nonneg_left hs_ge hRS.r_pos.le
          have hrs4 : 4 ≤ radR e * s := hrlo4.trans hrs_ge
          have hdec := abs_besselJ0Deriv2_le_decay hrs4
          have hsq_mono : Real.sqrt (radR e * ((loNum1024 : ℝ) / 1024)) ≤ Real.sqrt (radR e * s) :=
            Real.sqrt_le_sqrt hrs_ge
          have hsq_split : Real.sqrt (radR e * ((loNum1024 : ℝ) / 1024)) =
              Real.sqrt (radR e) * Real.sqrt ((loNum1024 : ℝ) / 1024) :=
            Real.sqrt_mul hRS.r_pos.le _
          rcases checkSqrt1024_sound hsq with ⟨hsq_lo, _⟩
          have hs24_pos : (0 : ℝ) < (s24 : ℝ) := by exact_mod_cast (by omega : 0 < s24)
          have hsqr_pos : 0 < Real.sqrt (radR e) := Real.sqrt_pos.mpr hRS.r_pos
          have hsqlo_pos : 0 < Real.sqrt ((loNum1024 : ℝ) / 1024) := Real.sqrt_pos.mpr hlo_pos
          have hcdiv := cdivNat_ge (e.curvDecayUb * 1024) (b := s24) hs1
          rw [Nat.cast_mul, Nat.cast_ofNat] at hcdiv
          rw [abs_mul, abs_mul, habsW, abs_of_nonneg (sq_nonneg _)]
          calc (e.wMag : ℝ) * (radR e) ^ 2 * |besselJ0Deriv2 (radR e * s)|
            _ ≤ (e.wMag : ℝ) * (radR e) ^ 2 * ((5 / 4 : ℝ) / Real.sqrt (radR e * s)) :=
                mul_le_mul_of_nonneg_left hdec (by positivity)
            _ ≤ (e.wMag : ℝ) * (radR e) ^ 2 *
                  ((5 / 4 : ℝ) / (Real.sqrt (radR e) * Real.sqrt ((loNum1024 : ℝ) / 1024))) := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                exact div_le_div_of_nonneg_left (by norm_num) (mul_pos hsqr_pos hsqlo_pos)
                  (hsq_split.symm.trans_le hsq_mono)
            _ = ((2 : ℝ) ^ 18 * ((5 / 4 : ℝ) * (e.wMag : ℝ) * (radR e * Real.sqrt (radR e)))) * 1024 /
                  ((SHIFT28 : ℝ) * Real.sqrt ((loNum1024 : ℝ) / 1024)) := by
                have hrr : (radR e) ^ 2 = radR e * (Real.sqrt (radR e)) ^ 2 := by
                  rw [Real.sq_sqrt hRS.r_pos.le]; ring
                unfold SHIFT28
                field_simp [hsqr_pos.ne', hsqlo_pos.ne']
                rw [hrr]; ring
            _ ≤ ((e.curvDecayUb : ℝ) * 1024) / (s24 : ℝ) := by
                refine div_le_div₀ (by positivity) ?_ hs24_pos hsq_lo
                exact mul_le_mul_of_nonneg_right hRS.curvDec_ge (by norm_num)
            _ ≤ (cdivNat (e.curvDecayUb * 1024) s24 : ℝ) := hcdiv
        · have hcf : Nat.ble (cdivNat (e.curvDecayUb * 1024) s24) e.curvMaxUb = false :=
            Bool.eq_false_iff.mpr hcmp
          simp only [hcf, Bool.false_eq_true, ↓reduceIte]; exact hmax_bnd
      · have h4f : Nat.ble LIM_4_SQ_2D (e.r2Lo64 * (loNum1024 * loNum1024)) = false :=
          Bool.eq_false_iff.mpr h4
        simp only [h4f, Bool.false_eq_true, ↓reduceIte]; exact hmax_bnd
    change (acc : ℝ) + (|radW e * radR e ^ 2 * besselJ0Deriv2 (radR e * s)| + _) ≤
      (evalCurv2DLoop (loNum1024 * loNum1024) s24 rest (acc + term) : ℝ)
    linarith

private lemma abs_list_sum_le {α : Type} (f : α → ℝ) (xs : List α) :
    |(xs.map f).sum| ≤ (xs.map fun a => |f a|).sum := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (abs_add_le _ _).trans (add_le_add le_rfl ih)

theorem evalProfile2DCurvUb_sound {rads : List RadiusEntry2D}
    (hrads : ∀ e ∈ rads, RadiusBound2D e)
    {loNum1024 s24 : Nat}
    (hvalid : loNum1024 = 0 ∧ s24 = 0 ∨
      1 ≤ loNum1024 ∧ loNum1024 ≤ T_TAIL_1024 ∧ 1 ≤ s24 ∧ checkSqrt1024 loNum1024 s24 = true)
    {s : ℝ} (hs : (loNum1024 : ℝ) / 1024 ≤ s) :
    |profile2DDeriv2 rads s| ≤ (evalProfile2DCurvUb rads loNum1024 s24 : ℝ) := by
  have hsum := abs_list_sum_le
    (fun e => radW e * (radR e) ^ 2 * besselJ0Deriv2 (radR e * s)) rads
  unfold profile2DDeriv2
  refine hsum.trans ?_
  unfold evalProfile2DCurvUb
  rcases hvalid with ⟨rfl, rfl⟩ | ⟨hlo1, _, hs1, hsq⟩
  · change _ ≤ (sumCurvMax2D rads 0 : ℝ)
    have h0 := sumCurvMax2D_bound rads hrads 0 s
    simpa using h0
  · have hb1 : Nat.beq loNum1024 0 = false :=
      Bool.eq_false_iff.mpr (fun h => by have := Nat.beq_eq.mp h; omega)
    have hb2 : Nat.beq s24 0 = false :=
      Bool.eq_false_iff.mpr (fun h => by have := Nat.beq_eq.mp h; omega)
    simp only [hb1, hb2, Bool.or_self, Bool.false_eq_true, ↓reduceIte, nat_mul_def]
    have h1 := evalCurv2DLoop_bound hlo1 hs1 hsq rads hrads 0 hs
    simpa using h1

private lemma checkProfile2DLoop_sound {c0Minus1 : Nat} {rads : List RadiusEntry2D}
    (hrads : ∀ e ∈ rads, RadiusBound2D e) {endNum : Nat} :
    ∀ (steps : List (Nat × Nat)) (curNum curS24 : Nat) (curLb : SInt),
      (curNum = 0 ∧ curS24 = 0 ∨
        1 ≤ curNum ∧ curNum ≤ T_TAIL_1024 ∧ 1 ≤ curS24 ∧ checkSqrt1024 curNum curS24 = true) →
      curLb.neg = false →
      curLb.toReal ≤ profile2DReal c0Minus1 rads ((curNum : ℝ) / 1024) →
      checkProfile2DLoop c0Minus1 rads curNum curS24 curLb endNum steps = true →
      ∀ t ∈ Set.Icc ((curNum : ℝ) / 1024) ((endNum : ℝ) / 1024),
        0 ≤ profile2DReal c0Minus1 rads t
  | [], curNum, _, curLb, _, hneg, hlb, hloop, t, ht => by
    unfold checkProfile2DLoop at hloop
    have heq : curNum = endNum := Nat.beq_eq.mp hloop
    subst heq
    have ht_eq : t = (curNum : ℝ) / 1024 := le_antisymm ht.2 ht.1
    subst ht_eq
    have hnn : 0 ≤ curLb.toReal := by unfold SInt.toReal; rw [hneg]; simp
    exact hnn.trans hlb
  | (nextNum, nextS24) :: rest, curNum, curS24, curLb, hcurV, hcurNeg, hcurLb, hloop, t, ht => by
    unfold checkProfile2DLoop at hloop
    by_cases hord : (Nat.ble (Nat.add curNum 1) nextNum && Nat.ble nextNum T_TAIL_1024) = true
    · simp only [hord, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hloop
      have hord' := hord
      simp only [Bool.and_eq_true, Nat.ble_eq, nat_add_def] at hord'
      rcases heqN : evalProfile2DEndpointLb c0Minus1 rads nextNum nextS24 with ⟨okNext, nextLb⟩
      simp only [heqN] at hloop
      by_cases hgn : (!okNext || curLb.neg || nextLb.neg) = true
      · simp only [hgn, ↓reduceIte] at hloop; exact False.elim (Bool.noConfusion hloop)
      · simp only [hgn, Bool.false_eq_true, ↓reduceIte] at hloop
        have hokN : okNext = true ∧ nextLb.neg = false := by
          revert hgn; cases okNext <;> cases nextLb.neg <;> simp [hcurNeg]
        rcases evalProfile2DEndpointLb_sound hrads heqN hokN.1 with ⟨hnextV, hnextLb⟩
        let curv := evalProfile2DCurvUb rads curNum curS24
        let w := Nat.sub nextNum curNum
        let err1 := Nat.add (cdivNat (Nat.mul curv (Nat.mul w w)) 8388608) 1
        change (if (!(Nat.ble err1 curLb.mag && Nat.ble err1 nextLb.mag)) = true then _ else _) = _ at hloop
        by_cases herr : (!(Nat.ble err1 curLb.mag && Nat.ble err1 nextLb.mag)) = true
        · simp only [herr, ↓reduceIte] at hloop; exact False.elim (Bool.noConfusion hloop)
        · simp only [herr, Bool.false_eq_true, ↓reduceIte] at hloop
          have herr' : err1 ≤ curLb.mag ∧ err1 ≤ nextLb.mag := by
            revert herr
            cases h1 : Nat.ble err1 curLb.mag <;> cases h2 : Nat.ble err1 nextLb.mag <;>
              simp [Nat.ble_eq] at h1 h2 ⊢
            exact ⟨h1, h2⟩
          rcases le_total t ((nextNum : ℝ) / 1024) with ht_left | ht_right
          · -- t in [curNum/1024, nextNum/1024]
            have hab : (curNum : ℝ) / 1024 ≤ (nextNum : ℝ) / 1024 := by
              have : (curNum : ℝ) ≤ (nextNum : ℝ) := by exact_mod_cast (by omega : curNum ≤ nextNum)
              linarith
            have hrolle := le_of_second_deriv_bound hab (Nat.cast_nonneg curv)
              (fun s _ => hasDerivAt_profile2DReal c0Minus1 rads s)
              (fun s _ => hasDerivAt_profile2DDeriv1 rads s)
              (fun s hs => evalProfile2DCurvUb_sound hrads hcurV (le_of_lt hs.1))
              ⟨ht.1, ht_left⟩
            have hw_eq : (nextNum : ℝ) / 1024 - (curNum : ℝ) / 1024 = (w : ℝ) / 1024 := by
              have hw_def : w = nextNum - curNum := rfl
              rw [hw_def, Nat.cast_sub (by omega : curNum ≤ nextNum)]; ring
            have hq_le : (curv : ℝ) * ((nextNum : ℝ) / 1024 - (curNum : ℝ) / 1024) ^ 2 / 8 ≤
                (err1 : ℝ) := by
              rw [hw_eq]
              have hc := cdivNat_ge (curv * (w * w)) (b := 8388608) (by norm_num)
              rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat] at hc
              have herr1_def : (err1 : ℝ) = (cdivNat (curv * (w * w)) 8388608 : ℝ) + 1 := by
                change ((cdivNat (curv * (w * w)) 8388608 + 1 : Nat) : ℝ) = _
                push_cast; rfl
              rw [herr1_def]
              have h1 : (curv : ℝ) * ((w : ℝ) / 1024) ^ 2 / 8 =
                  (curv : ℝ) * ((w : ℝ) * (w : ℝ)) / 8388608 := by ring
              linarith
            have hcur_tr : curLb.toReal = (curLb.mag : ℝ) := by unfold SInt.toReal; simp [hcurNeg]
            have hnext_tr : nextLb.toReal = (nextLb.mag : ℝ) := by unfold SInt.toReal; simp [hokN.2]
            have he1 : (err1 : ℝ) ≤ curLb.toReal := by rw [hcur_tr]; exact_mod_cast herr'.1
            have he2 : (err1 : ℝ) ≤ nextLb.toReal := by rw [hnext_tr]; exact_mod_cast herr'.2
            have hmin : (err1 : ℝ) ≤ min (profile2DReal c0Minus1 rads ((curNum : ℝ) / 1024))
                (profile2DReal c0Minus1 rads ((nextNum : ℝ) / 1024)) :=
              le_min (he1.trans hcurLb) (he2.trans hnextLb)
            linarith
          · -- t in [nextNum/1024, endNum/1024]
            exact checkProfile2DLoop_sound hrads rest nextNum nextS24 nextLb hnextV hokN.2
              hnextLb hloop t ⟨ht_right, ht.2⟩
    · have hof : (Nat.ble (Nat.add curNum 1) nextNum && Nat.ble nextNum T_TAIL_1024) = false :=
        Bool.eq_false_iff.mpr hord
      simp only [hof, Bool.not_false, ↓reduceIte] at hloop
      exact False.elim (Bool.noConfusion hloop)

theorem checkProfile2DChain_sound {c0Minus1 : Nat} {rads : List RadiusEntry2D}
    (hrads : ∀ e ∈ rads, RadiusBound2D e)
    {startNum startS24 endNum : Nat} {steps : List (Nat × Nat)}
    (hchain : checkProfile2DChain c0Minus1 rads startNum startS24 endNum steps = true) :
    ∀ t ∈ Set.Icc ((startNum : ℝ) / 1024) ((endNum : ℝ) / 1024),
      0 ≤ profile2DReal c0Minus1 rads t := by
  unfold checkProfile2DChain at hchain
  by_cases hord : (Nat.ble startNum endNum && Nat.ble endNum T_TAIL_1024) = true
  · simp only [hord, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchain
    rcases heq0 : evalProfile2DEndpointLb c0Minus1 rads startNum startS24 with ⟨ok0, startLb⟩
    simp only [heq0] at hchain
    by_cases hg0 : (!ok0 || startLb.neg) = true
    · simp only [hg0, ↓reduceIte] at hchain; exact False.elim (Bool.noConfusion hchain)
    · simp only [hg0, Bool.false_eq_true, ↓reduceIte] at hchain
      have hok0 : ok0 = true ∧ startLb.neg = false := by
        revert hg0; cases ok0 <;> cases startLb.neg <;> simp
      rcases evalProfile2DEndpointLb_sound hrads heq0 hok0.1 with ⟨hstartV, hstartLb⟩
      exact checkProfile2DLoop_sound hrads steps startNum startS24 startLb hstartV hok0.2
        hstartLb hchain
  · have hof : (Nat.ble startNum endNum && Nat.ble endNum T_TAIL_1024) = false :=
      Bool.eq_false_iff.mpr hord
    simp only [hof, Bool.not_false, ↓reduceIte] at hchain
    exact False.elim (Bool.noConfusion hchain)

private lemma sumW12Ub2D_tail_bound :
    ∀ (es : List RadiusEntry2D) (_hes : ∀ e ∈ es, RadiusBound2D e) {t : ℝ} (_ht : 4096 ≤ t),
      (es.map fun e =>
        |radW e * TruthMines.UnitDistanceDensity4D.besselJ 0 (radR e * t)|).sum ≤
      3 * (sumW12Ub2D es : ℝ) / 134217728
  | [], _, _, _ => by simp [sumW12Ub2D]
  | e :: rest, hes, t, ht => by
    simp only [sumW12Ub2D, nat_add_def, Nat.cast_add, List.map_cons, List.sum_cons]
    rcases hes e List.mem_cons_self with ⟨_, _, hRS⟩
    have hih := sumW12Ub2D_tail_bound rest (fun b hb => hes b (List.mem_cons_of_mem e hb)) ht
    have hrt4 : 4 ≤ radR e * t :=
      hRS.tail_ge_four.trans (mul_le_mul_of_nonneg_left ht hRS.r_pos.le)
    have hrt_ge : radR e * 4096 ≤ radR e * t := mul_le_mul_of_nonneg_left ht hRS.r_pos.le
    have hsq_ge : 64 * Real.sqrt (radR e) ≤ Real.sqrt (radR e * t) := by
      have h1 : 64 * Real.sqrt (radR e) = Real.sqrt (radR e * 4096) := by
        rw [Real.sqrt_mul hRS.r_pos.le 4096]
        have : Real.sqrt (4096 : ℝ) = 64 := by
          rw [show (4096 : ℝ) = 64 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [this]; ring
      rw [h1]; exact Real.sqrt_le_sqrt hrt_ge
    have hsqr_pos : 0 < Real.sqrt (radR e) := Real.sqrt_pos.mpr hRS.r_pos
    have habsW : |radW e| = (e.wMag : ℝ) := by unfold radW; cases e.wNeg <;> simp
    have hterm : |radW e * TruthMines.UnitDistanceDensity4D.besselJ 0 (radR e * t)| ≤
        3 * (e.w12Ub : ℝ) / 134217728 := by
      rw [abs_mul, habsW]
      have hb0 := abs_besselJ0_le_three_halves_div_sqrt hrt4
      calc (e.wMag : ℝ) * |TruthMines.UnitDistanceDensity4D.besselJ 0 (radR e * t)|
        _ ≤ (e.wMag : ℝ) * ((3 / 2 : ℝ) / Real.sqrt (radR e * t)) :=
            mul_le_mul_of_nonneg_left hb0 (Nat.cast_nonneg _)
        _ ≤ (e.wMag : ℝ) * ((3 / 2 : ℝ) / (64 * Real.sqrt (radR e))) := by
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hsq_ge
        _ = 3 * ((2 : ℝ) ^ 20 * ((e.wMag : ℝ) / Real.sqrt (radR e))) / 134217728 := by
            field_simp [hsqr_pos.ne']; ring
        _ ≤ 3 * (e.w12Ub : ℝ) / 134217728 := by linarith [hRS.le_w12]
    linarith

theorem checkProfile2DTail_sound {c0Minus1 : Nat} {rads : List RadiusEntry2D}
    (hrads : ∀ e ∈ rads, RadiusBound2D e)
    (htail : checkProfile2DTail c0Minus1 rads = true)
    {t : ℝ} (ht : 4096 ≤ t) :
    0 ≤ profile2DReal c0Minus1 rads t := by
  unfold checkProfile2DTail at htail
  simp only [Nat.ble_eq, nat_mul_def] at htail
  have htailR : 3 * (sumW12Ub2D rads : ℝ) ≤ 134217728 * (c0Minus1 : ℝ) := by exact_mod_cast htail
  have hsum := (abs_list_sum_le
    (fun e => radW e * TruthMines.UnitDistanceDensity4D.besselJ 0 (radR e * t)) rads).trans
    (sumW12Ub2D_tail_bound rads hrads ht)
  have hneg := (abs_le.mp hsum).1
  unfold profile2DReal
  linarith

/-! ### Assembling All Four Frequency Bands + Asymptotic Tail for `X₃₁` -/

def radialExcess2D (t : ℝ) : ℝ :=
  (x31C0MinusOneNum : ℝ) +
    ((List.range 35).map fun idx =>
      let w := listGetDflt (false, 0) x31RadialWeights35 idx
      let q := listGetDflt ⟨0, 0, 0, 0⟩ x31DistTable (idx + 1)
      (if w.1 then -(w.2 : ℝ) else (w.2 : ℝ)) *
        TruthMines.UnitDistanceDensity2D.besselJ 0 (Real.sqrt q.toReal144 * t)).sum

private lemma radiiList_map_eq (t : ℝ) :
    ∀ (k : Nat) (ws : List (Bool × Nat)) (es : List RadiusEntry2D),
      RadiiListSound2D (k + 1) ws es →
      (es.map fun e => radW e * TruthMines.UnitDistanceDensity4D.besselJ 0 (radR e * t)) =
      ((List.range es.length).map fun j =>
        let w := listGetDflt (false, 0) ws j
        let q := listGetDflt ⟨0, 0, 0, 0⟩ x31DistTable (k + j + 1)
        (if w.1 then -(w.2 : ℝ) else (w.2 : ℝ)) *
          TruthMines.UnitDistanceDensity2D.besselJ 0 (Real.sqrt q.toReal144 * t))
  | _, [], [], _ => rfl
  | _, [], _ :: _, h => False.elim h
  | _, _ :: _, [], h => False.elim h
  | k, w :: ws, e :: es, ⟨h0, hrest⟩ => by
    simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    · simp only [Nat.add_zero, listGetDflt]
      have hw : radW e = (if w.1 then -(w.2 : ℝ) else (w.2 : ℝ)) := by
        unfold radW; rw [← h0.w_eq]
      have hr : radR e = Real.sqrt (listGetDflt ⟨0, 0, 0, 0⟩ x31DistTable (k + 1)).toReal144 := by
        unfold radR radR2; rw [h0.q_eq]
      rw [hw, hr, besselJ_zero_2d_eq_4d]
      rfl
    · have hih := radiiList_map_eq t (k + 1) ws es (by simpa [Nat.add_assoc] using hrest)
      rw [hih]
      refine List.map_congr_left fun j _ => ?_
      dsimp [Function.comp]
      have hidx : k + 1 + j + 1 = k + (j + 1) + 1 := by omega
      rw [hidx]; rfl

private lemma listGetDflt_drop :
    ∀ (ws1 ws2 : List (Bool × Nat)) (j : Nat),
      j < ws1.length → listGetDflt (false, 0) (ws1 ++ ws2) j = listGetDflt (false, 0) ws1 j
  | [], _, _, h => nomatch h
  | _ :: _, _, 0, _ => rfl
  | _ :: rest, ws2, j + 1, h =>
    listGetDflt_drop rest ws2 j (Nat.lt_of_succ_lt_succ h)

theorem profile2DReal_x31_eq (t : ℝ) :
    profile2DReal x31C0MinusOneNum x31Radii2D t = radialExcess2D t := by
  have hrt := x31RadiiAndTail_valid
  simp only [Bool.and_eq_true] at hrt
  have hLS := checkAllRadii2D_sound hrt.1.1 1 x31RadialWeights35 x31Radii2D hrt.1.2
  have hmap := radiiList_map_eq t 0 x31RadialWeights35 x31Radii2D hLS
  have hlen : x31Radii2D.length = 35 := rfl
  unfold profile2DReal radialExcess2D
  rw [hmap, hlen]
  simp only [ zero_add ]

theorem radialExcess2D_nonneg (t : ℝ) (ht : 0 ≤ t) : 0 ≤ radialExcess2D t := by
  rw [← profile2DReal_x31_eq]
  have hrt := x31RadiiAndTail_valid
  simp only [Bool.and_eq_true] at hrt
  have hLS := checkAllRadii2D_sound hrt.1.1 1 x31RadialWeights35 x31Radii2D hrt.1.2
  have hrads : ∀ e ∈ x31Radii2D, RadiusBound2D e :=
    radiiListSound2D_forall 1 x31RadialWeights35 x31Radii2D hLS
  rcases le_total 4096 t with htail | hmain
  · exact checkProfile2DTail_sound hrads hrt.2 htail
  · -- Stitch the 32 sub-bands covering [0 / 1024, 4194304 / 1024] = [0, 4096]
    have stitch {a b c : Nat}
        (h1 : ∀ s ∈ Set.Icc ((a : ℝ) / 1024) ((b : ℝ) / 1024),
          0 ≤ profile2DReal x31C0MinusOneNum x31Radii2D s)
        (h2 : ∀ s ∈ Set.Icc ((b : ℝ) / 1024) ((c : ℝ) / 1024),
          0 ≤ profile2DReal x31C0MinusOneNum x31Radii2D s) :
        ∀ s ∈ Set.Icc ((a : ℝ) / 1024) ((c : ℝ) / 1024),
          0 ≤ profile2DReal x31C0MinusOneNum x31Radii2D s := fun s hs => by
      rcases le_total s ((b : ℝ) / 1024) with hsb | hbs
      · exact h1 s ⟨hs.1, hsb⟩
      · exact h2 s ⟨hbs, hs.2⟩
    have b1 :=
      stitch (checkProfile2DChain_sound hrads originResonance2DSteps1_valid) (
      stitch (checkProfile2DChain_sound hrads originResonance2DSteps2_valid) (
      stitch (checkProfile2DChain_sound hrads originResonance2DSteps3_valid) (
      stitch (checkProfile2DChain_sound hrads originResonance2DSteps4_valid) (
      stitch (checkProfile2DChain_sound hrads originResonance2DSteps5_valid) (
      stitch (checkProfile2DChain_sound hrads originResonance2DSteps6_valid) (
      stitch (checkProfile2DChain_sound hrads originResonance2DSteps7_valid)
             (checkProfile2DChain_sound hrads originResonance2DSteps8_valid)))))))
    have b2 :=
      stitch (checkProfile2DChain_sound hrads midOscillation2DSteps1_valid) (
      stitch (checkProfile2DChain_sound hrads midOscillation2DSteps2_valid) (
      stitch (checkProfile2DChain_sound hrads midOscillation2DSteps3_valid) (
      stitch (checkProfile2DChain_sound hrads midOscillation2DSteps4_valid) (
      stitch (checkProfile2DChain_sound hrads midOscillation2DSteps5_valid) (
      stitch (checkProfile2DChain_sound hrads midOscillation2DSteps6_valid) (
      stitch (checkProfile2DChain_sound hrads midOscillation2DSteps7_valid)
             (checkProfile2DChain_sound hrads midOscillation2DSteps8_valid)))))))
    have b3 :=
      stitch (checkProfile2DChain_sound hrads preAsymptotic2DSteps1_valid) (
      stitch (checkProfile2DChain_sound hrads preAsymptotic2DSteps2_valid) (
      stitch (checkProfile2DChain_sound hrads preAsymptotic2DSteps3_valid) (
      stitch (checkProfile2DChain_sound hrads preAsymptotic2DSteps4_valid) (
      stitch (checkProfile2DChain_sound hrads preAsymptotic2DSteps5_valid) (
      stitch (checkProfile2DChain_sound hrads preAsymptotic2DSteps6_valid) (
      stitch (checkProfile2DChain_sound hrads preAsymptotic2DSteps7_valid)
             (checkProfile2DChain_sound hrads preAsymptotic2DSteps8_valid)))))))
    have b4 :=
      stitch (checkProfile2DChain_sound hrads farAsymptotic2DSteps1_valid) (
      stitch (checkProfile2DChain_sound hrads farAsymptotic2DSteps2_valid) (
      stitch (checkProfile2DChain_sound hrads farAsymptotic2DSteps3_valid) (
      stitch (checkProfile2DChain_sound hrads farAsymptotic2DSteps4_valid) (
      stitch (checkProfile2DChain_sound hrads farAsymptotic2DSteps5_valid) (
      stitch (checkProfile2DChain_sound hrads farAsymptotic2DSteps6_valid) (
      stitch (checkProfile2DChain_sound hrads farAsymptotic2DSteps7_valid)
             (checkProfile2DChain_sound hrads farAsymptotic2DSteps8_valid)))))))
    have ball := stitch b1 (stitch b2 (stitch b3 b4))
    refine ball t ⟨?_, ?_⟩
    · simpa using ht
    · push_cast; linarith

end

end TruthMines.UnitDistanceDensity2D
