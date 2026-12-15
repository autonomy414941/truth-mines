import TruthMines.RealGrothendieckConstant.InnerWaveHermiteSeedSoundness

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

open scoped BigOperators Real
open MeasureTheory ProbabilityTheory

namespace TruthMines.RealGrothendieckConstant

noncomputable section

/-! ## 5. Fast Windowed Super-Channel Stage Engine Soundness -/

lemma natLimb_testBit_gen (w u i r : ℕ) (hr : r < w) :
    (natLimb w u i).testBit r = u.testBit (i * w + r) := by
  unfold natLimb
  rw [Nat.testBit_mod_two_pow]
  simp only [hr, decide_true, Bool.true_and, Nat.testBit_div_two_pow, add_comm]

private lemma testBit_sub_pow_two_self (d x : ℕ) (hx : 2 ^ d ≤ x) :
    (x - 2 ^ d).testBit d = !(x.testBit d) := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  have hxd : x / 2 ^ d = (x - 2 ^ d) / 2 ^ d + 1 := by
    conv_lhs => rw [← Nat.sub_add_cancel hx]
    exact Nat.add_div_right (x - 2 ^ d) (by positivity)
  rw [hxd]
  cases hmod : ((x - 2 ^ d) / 2 ^ d) % 2 with
  | zero => simp [Nat.add_mod, hmod]
  | succ k =>
      have hk : k = 0 := by omega_safe
      subst hk; simp [Nat.add_mod, hmod]

private lemma testBit_repLimbMask_rev (E w d b : ℕ) (hw : 0 < w) (hE : E ≤ 12) (hd : d ≤ E)
    (hb : b < 2 ^ (E + 1) * w) :
    (repLimbMaskStrict (1 <<< (E - d)) (2 * ((1 <<< d) * w))
      ((1 <<< ((1 <<< d) * w)) - 1)).testBit b =
      !(b / w).testBit d := by
  set numBlocks := 1 <<< (E - d)
  set halfLimbs := 1 <<< d
  set hbBits := halfLimbs * w
  set blockW := 2 * hbBits
  set mHalf := (1 <<< hbBits) - 1
  have hhalf_pos : 0 < halfLimbs := by
    dsimp only [halfLimbs]; rw [Nat.shiftLeft_eq, one_mul]; positivity
  have hhb_pos : 0 < hbBits := Nat.mul_pos hhalf_pos hw
  have hbw_pos : 0 < blockW := by dsimp only [blockW]; omega_safe
  have hcnt : numBlocks < 65536 := by
    dsimp only [numBlocks]; rw [Nat.shiftLeft_eq, one_mul]
    exact lt_of_le_of_lt (Nat.pow_le_pow_right (i := E - d) (j := 12) (by decide) (by omega_safe)) (by decide)
  have hm_lt : mHalf < 2 ^ blockW := by
    dsimp only [mHalf, blockW]; rw [Nat.shiftLeft_eq, one_mul]
    exact lt_of_le_of_lt (Nat.sub_le _ _) (Nat.pow_lt_pow_right (by decide) (by linarith [hhb_pos]))
  rw [repLimbMaskStrict_eq, repLimbMask_eq_sum numBlocks blockW mHalf hcnt hm_lt]
  conv_lhs => rw [← Nat.div_add_mod' b blockW]
  rw [sum_mul_pow_testBit blockW hbw_pos numBlocks _ (fun _ _ => hm_lt) (b / blockW) (b % blockW) (Nat.mod_lt b hbw_pos)]
  have hmul : numBlocks * blockW = 2 ^ (E + 1) * w := by
    dsimp only [numBlocks, blockW, hbBits, halfLimbs]
    rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul, one_mul]
    calc 2 ^ (E - d) * (2 * (2 ^ d * w))
        = (2 ^ (E - d) * 2 ^ d * 2) * w := by ring
      _ = 2 ^ (E - d + d + 1) * w := by rw [← pow_add, ← pow_succ]
      _ = 2 ^ (E + 1) * w := by congr 2; omega_safe
  have hdiv_lt : b / blockW < numBlocks := by
    rw [Nat.div_lt_iff_lt_mul hbw_pos]; linarith
  simp only [hdiv_lt, ↓reduceIte]
  have hm_tb : mHalf.testBit (b % blockW) = decide (b % blockW < hbBits) := by
    dsimp only [mHalf]; rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
  rw [hm_tb]
  have hw_rem : b % w < w := Nat.mod_lt b hw
  have hbw_eq : blockW = (2 * halfLimbs) * w := by dsimp only [blockW, hbBits]; ring
  have hdiv_mod : b % blockW = ((b / w) % (2 * halfLimbs)) * w + b % w := by
    have hhalf_pos' : 0 < 2 * halfLimbs := by
      dsimp only [halfLimbs]; rw [Nat.shiftLeft_eq, one_mul]; positivity
    have hbw : b = (b / w) * w + b % w := (Nat.div_add_mod' b w).symm
    have hdm := (Nat.div_add_mod (b / w) (2 * halfLimbs)).symm
    have hlt_mod : ((b / w) % (2 * halfLimbs)) * w + b % w < (2 * halfLimbs) * w := by
      have := Nat.mod_lt (b / w) hhalf_pos'; nlinarith
    conv_lhs => rw [hbw, hbw_eq, hdm]
    rw [show ((2 * halfLimbs) * ((b / w) / (2 * halfLimbs)) + (b / w) % (2 * halfLimbs)) * w + b % w =
        (((b / w) % (2 * halfLimbs)) * w + b % w) + ((b / w) / (2 * halfLimbs)) * ((2 * halfLimbs) * w) by ring,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt_mod]
  have hlt_iff : b % blockW < hbBits ↔ (b / w) % (2 * halfLimbs) < halfLimbs := by
    rw [hdiv_mod]; dsimp only [hbBits]
    constructor <;> intro h
    · by_contra hge
      have hle : halfLimbs ≤ (b / w) % (2 * halfLimbs) := Nat.le_of_not_lt hge
      exact absurd h (not_lt.mpr ((Nat.mul_le_mul_right w hle).trans (Nat.le_add_right _ _)))
    · calc ((b / w) % (2 * halfLimbs)) * w + b % w
          < ((b / w) % (2 * halfLimbs)) * w + w := Nat.add_lt_add_left hw_rem _
        _ = ((b / w) % (2 * halfLimbs) + 1) * w := by ring
        _ ≤ halfLimbs * w := Nat.mul_le_mul_right w h
  have htb_d : (b / w).testBit d = decide (halfLimbs ≤ (b / w) % (2 * halfLimbs)) := by
    rw [Nat.testBit_eq_decide_div_mod_eq, show 2 ^ d = halfLimbs from by
      dsimp only [halfLimbs]; rw [Nat.shiftLeft_eq, one_mul]]
    have hmod2 : (b / w) % (2 * halfLimbs) =
        ((b / w) / halfLimbs % 2) * halfLimbs + (b / w) % halfLimbs := by
      calc (b / w) % (2 * halfLimbs)
          = ((((b / w) / halfLimbs / 2 * 2 + (b / w) / halfLimbs % 2) * halfLimbs +
              (b / w) % halfLimbs)) % (2 * halfLimbs) := by
                congr 1; symm
                rw [Nat.div_add_mod' ((b / w) / halfLimbs) 2, Nat.div_add_mod' (b / w) halfLimbs]
        _ = (((b / w) / halfLimbs % 2) * halfLimbs + (b / w) % halfLimbs +
              ((b / w) / halfLimbs / 2) * (2 * halfLimbs)) % (2 * halfLimbs) := by ring_nf
        _ = ((b / w) / halfLimbs % 2) * halfLimbs + (b / w) % halfLimbs := by
              rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt]
              have hm1 : (b / w) / halfLimbs % 2 < 2 := Nat.mod_lt _ (by decide)
              have hm2 : (b / w) % halfLimbs < halfLimbs := Nat.mod_lt _ hhalf_pos
              nlinarith
    have hm1 : (b / w) / halfLimbs % 2 = 0 ∨ (b / w) / halfLimbs % 2 = 1 := by omega_safe
    have hm2 : (b / w) % halfLimbs < halfLimbs := Nat.mod_lt _ hhalf_pos
    rcases hm1 with h0 | h1
    · simp [hmod2, h0]; omega_safe
    · simp [hmod2, h1]
  by_cases hlt : b % blockW < hbBits
  · have hlt' : (b / w) % (2 * halfLimbs) < halfLimbs := hlt_iff.mp hlt
    have htb : (b / w).testBit d = false := by rw [htb_d]; simp; omega_safe
    simp [hlt, htb]
  · have hge' : halfLimbs ≤ (b / w) % (2 * halfLimbs) := by
      have := mt hlt_iff.mpr hlt; omega_safe
    have htb : (b / w).testBit d = true := by rw [htb_d]; simp [hge']
    simp [hlt, htb]

lemma revButterflyOne_sound (E w d u : ℕ) (hw : 0 < w) (hE : E ≤ 12) (hd : d ≤ E)
    (hu : u < 2 ^ (2 ^ (E + 1) * w)) :
    let hb := (1 <<< d) * w
    let comb := repLimbMaskStrict (1 <<< (E - d)) (2 * hb) ((1 <<< hb) - 1)
    let out := ((u &&& comb) <<< hb) + ((u >>> hb) &&& comb)
    out < 2 ^ (2 ^ (E + 1) * w) ∧
      ∀ b < 2 ^ (E + 1) * w,
        out.testBit b = u.testBit (((b / w) ^^^ (1 <<< d)) * w + b % w) := by
  intro hb comb out
  set N := 2 ^ (E + 1)
  have hpow : 1 <<< d = 2 ^ d := by rw [Nat.shiftLeft_eq, one_mul]
  have hhb_pos : 0 < hb := by dsimp only [hb]; rw [hpow]; positivity
  have hcomb_lt : comb < 2 ^ (N * w) := by
    dsimp only [comb]
    have hcnt : 1 <<< (E - d) < 65536 := by
      rw [Nat.shiftLeft_eq, one_mul]
      exact lt_of_le_of_lt (Nat.pow_le_pow_right (i := E - d) (j := 12) (by decide) (by omega_safe)) (by decide)
    have hval_lt : (1 <<< hb) - 1 < 2 ^ (2 * hb) := by
      rw [Nat.shiftLeft_eq, one_mul]
      exact lt_of_le_of_lt (Nat.sub_le _ _) (Nat.pow_lt_pow_right (by decide) (by linarith [hhb_pos]))
    rw [repLimbMaskStrict_eq, repLimbMask_eq_sum _ _ _ hcnt hval_lt]
    have hsum_lt := sum_lt_pow_mul (2 * hb) (1 <<< (E - d)) (fun _ => (1 <<< hb) - 1)
      (fun _ _ => hval_lt)
    have hmul : (1 <<< (E - d)) * (2 * hb) = N * w := by
      dsimp only [hb, N]; rw [Nat.shiftLeft_eq, hpow, one_mul]
      calc 2 ^ (E - d) * (2 * (2 ^ d * w))
          = (2 ^ (E - d) * 2 ^ d * 2) * w := by ring
        _ = 2 ^ (E - d + d + 1) * w := by rw [← pow_add, ← pow_succ]
        _ = 2 ^ (E + 1) * w := by congr 2; omega_safe
    simpa [hmul] using hsum_lt
  have hhigh_tb : ∀ q : ℕ, N - 2 ^ d ≤ q → q < N → q.testBit d = true := by
    intro q hq_ge hq_lt
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have h2 : (2 ^ (E + 1 - d) - 1) * 2 ^ d ≤ q := by
      rw [Nat.sub_mul, one_mul, ← pow_add, show E + 1 - d + d = E + 1 by omega_safe]
      exact hq_ge
    have h3 : q < 2 ^ (E + 1 - d) * 2 ^ d := by
      rw [← pow_add, show E + 1 - d + d = E + 1 by omega_safe]
      exact hq_lt
    have hq_div_ge := Nat.div_le_div_right h2 (c := 2 ^ d)
    rw [Nat.mul_div_cancel _ (by positivity)] at hq_div_ge
    have hq_div_lt : q / 2 ^ d < 2 ^ (E + 1 - d) := (Nat.div_lt_iff_lt_mul (by positivity)).mpr h3
    have hq_div : q / 2 ^ d = 2 ^ (E + 1 - d) - 1 := by omega_safe
    rw [hq_div]
    have heven : 2 ∣ 2 ^ (E + 1 - d) := by
      rw [show E + 1 - d = (E - d) + 1 by omega_safe, pow_succ]; exact dvd_mul_left 2 _
    obtain ⟨m, hm⟩ := heven
    have hm_pos : 1 ≤ m := by
      have : 1 ≤ 2 ^ (E + 1 - d) := Nat.one_le_pow _ _ (by decide); omega_safe
    rw [show 2 ^ (E + 1 - d) - 1 = 2 * (m - 1) + 1 by omega_safe, Nat.mul_add_mod]
    rfl
  have hdisj : ((u &&& comb) <<< hb) &&& ((u >>> hb) &&& comb) = 0 := by
    apply Nat.eq_of_testBit_eq
    intro b
    simp only [Nat.zero_testBit, Nat.testBit_and, Nat.testBit_shiftLeft]
    by_cases hlt : b < N * w
    · by_cases hge : hb ≤ b
      · have h1 := testBit_repLimbMask_rev E w d b hw hE hd hlt
        have h2 := testBit_repLimbMask_rev E w d (b - hb) hw hE hd (Nat.sub_lt_of_lt hlt)
        have hdiv : (b - hb) / w = b / w - 2 ^ d := by
          dsimp only [hb]; rw [hpow, mul_comm (2 ^ d) w, Nat.sub_mul_div]
        have hle : 2 ^ d ≤ b / w := by
          rw [Nat.le_div_iff_mul_le hw]; simpa [hb, hpow] using hge
        rw [h1, h2, hdiv, testBit_sub_pow_two_self d (b / w) hle]
        cases (b / w).testBit d <;> simp
      · simp [hge]
    · have hcomb_b : comb.testBit b = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hcomb_lt (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hlt)))
      simp [hcomb_b]
  have hout_eq : out = (((u &&& comb) <<< hb) ||| ((u >>> hb) &&& comb)) :=
    nat_add_eq_or_of_and_eq_zero hdisj
  have hbit_ge : ∀ b, N * w ≤ b → out.testBit b = false := by
    intro b hb_ge
    rw [hout_eq, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_and]
    have hcomb_b : comb.testBit b = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hcomb_lt (Nat.pow_le_pow_right (by decide) hb_ge))
    by_cases hge : hb ≤ b
    · by_cases hsub_lt : b - hb < N * w
      · have hcomb_sub := testBit_repLimbMask_rev E w d (b - hb) hw hE hd hsub_lt
        have hdiv_ge : N - 2 ^ d ≤ (b - hb) / w := by
          rw [Nat.le_div_iff_mul_le hw, Nat.sub_mul]
          dsimp only [hb] at hge ⊢; rw [← hpow]; omega_safe
        have hdiv_lt : (b - hb) / w < N := (Nat.div_lt_iff_lt_mul hw).mpr hsub_lt
        rw [hcomb_sub, hhigh_tb _ hdiv_ge hdiv_lt]
        simp [hge, hcomb_b]
      · have hcomb_sub : comb.testBit (b - hb) = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hcomb_lt (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hsub_lt)))
        simp [hge, hcomb_sub, hcomb_b]
    · simp [hge, hcomb_b]
  have hout_lt : out < 2 ^ (N * w) := by
    have hmask : out = out &&& (2 ^ (N * w) - 1) := by
      apply Nat.eq_of_testBit_eq
      intro b
      rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one]
      by_cases hlt : b < N * w
      · simp [hlt]
      · simp [hlt, hbit_ge b (Nat.le_of_not_lt hlt)]
    rw [hmask]
    exact lt_of_le_of_lt Nat.and_le_right (Nat.sub_lt (by positivity) (by decide))
  refine ⟨hout_lt, fun b hb_lt => ?_⟩
  rw [hout_eq, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_and,
    Nat.testBit_shiftRight]
  have hcomb_b := testBit_repLimbMask_rev E w d b hw hE hd hb_lt
  cases htb : (b / w).testBit d
  · have hxor : (b / w) ^^^ (1 <<< d) = b / w + (1 <<< d) := by
      rw [hpow, nat_xor_two_pow_eq_add htb]
    have hidx_eq : (((b / w) ^^^ (1 <<< d)) * w + b % w) = b + hb := by
      rw [hxor, Nat.add_mul]; have hdm := Nat.div_add_mod' b w; dsimp only [hb]; linarith
    rw [hidx_eq, hcomb_b, htb]
    simp only [Bool.not_false, Bool.and_true, decide_eq_true_eq]
    by_cases hge : hb ≤ b
    · have hcomb_sub := testBit_repLimbMask_rev E w d (b - hb) hw hE hd (Nat.sub_lt_of_lt hb_lt)
      have hdiv_sub : (b - hb) / w = b / w - 2 ^ d := by
        dsimp only [hb]; rw [hpow, mul_comm (2 ^ d) w, Nat.sub_mul_div]
      have hle : 2 ^ d ≤ b / w := by
        rw [Nat.le_div_iff_mul_le hw]; simpa [hb, hpow] using hge
      rw [hcomb_sub, hdiv_sub, testBit_sub_pow_two_self d (b / w) hle, htb]
      simp [hge, Nat.add_comm]
    · simp [hge, Nat.add_comm]
  · have hge_div : 2 ^ d ≤ b / w := by
      by_contra hlt
      have htb_f : (b / w).testBit d = false := Nat.testBit_lt_two_pow (by omega_safe)
      rw [htb_f] at htb; cases htb
    have hge : hb ≤ b := by
      dsimp only [hb]; rw [hpow]; exact (Nat.le_div_iff_mul_le hw).mp hge_div
    have htb_sub : (b / w - 2 ^ d).testBit d = false := by
      rw [testBit_sub_pow_two_self d (b / w) hge_div, htb]; rfl
    have hxor : (b / w) ^^^ (1 <<< d) = b / w - (1 <<< d) := by
      rw [hpow]
      have hadd := nat_xor_two_pow_eq_add htb_sub
      have hxc : ∀ (x y : ℕ), (x ^^^ y) ^^^ y = x := fun x y => by
        apply Nat.eq_of_testBit_eq; intro i
        rw [Nat.testBit_xor, Nat.testBit_xor]; cases x.testBit i <;> cases y.testBit i <;> rfl
      have h1 : ((b / w - 2 ^ d) ^^^ 2 ^ d) ^^^ 2 ^ d = (b / w - 2 ^ d + 2 ^ d) ^^^ 2 ^ d := by
        rw [hadd]
      rw [hxc, Nat.sub_add_cancel hge_div] at h1
      exact h1.symm
    have hidx_eq : (((b / w) ^^^ (1 <<< d)) * w + b % w) = b - hb := by
      rw [hxor, Nat.sub_mul]
      have hdm := Nat.div_add_mod' b w
      have hle_mul : (1 <<< d) * w ≤ (b / w) * w := by
        rw [hpow]; exact Nat.mul_le_mul_right w hge_div
      dsimp only [hb]
      omega_safe
    have hcomb_sub := testBit_repLimbMask_rev E w d (b - hb) hw hE hd (Nat.sub_lt_of_lt hb_lt)
    have hdiv_sub : (b - hb) / w = b / w - 2 ^ d := by
      dsimp only [hb]; rw [hpow, mul_comm (2 ^ d) w, Nat.sub_mul_div]
    rw [hidx_eq, hcomb_b, htb, hcomb_sub, hdiv_sub, htb_sub]
    simp [hge]

private lemma xor_two_pow_sub_one_eq_sub :
    ∀ (N x : ℕ), x < 2 ^ N → x ^^^ (2 ^ N - 1) = 2 ^ N - 1 - x := by
  intro N
  have hcomp : ∀ (M y b : ℕ), y < 2 ^ M → b < M →
      (2 ^ M - 1 - y).testBit b = !(y.testBit b) := by
    intro M
    induction M with
    | zero => intro _ b _ hb; omega_safe
    | succ M ih =>
        intro y b hy hbM
        have hpow_pos : 1 ≤ 2 ^ M := Nat.one_le_pow _ _ (by decide)
        have h2M : 2 ^ (M + 1) - 1 - y = 2 * (2 ^ M - 1 - y / 2) + (1 - y % 2) := by
          rw [pow_succ]; omega_safe
        cases b with
        | zero =>
            rw [h2M, Nat.testBit_zero, Nat.testBit_zero]
            have hm : y % 2 = 0 ∨ y % 2 = 1 := by omega_safe
            rcases hm with h0 | h1
            · simp [Nat.mul_add_mod, h0]
            · simp [Nat.mul_add_mod, h1]
        | succ b =>
            have hdiv : (2 ^ (M + 1) - 1 - y) / 2 = 2 ^ M - 1 - y / 2 := by omega_safe
            rw [Nat.testBit_succ, Nat.testBit_succ, hdiv]
            exact ih (y / 2) b (by rw [pow_succ] at hy; omega_safe) (by omega_safe)
  intro x hx
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hb : b < N
  · rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
    simp only [hb, decide_true, Bool.xor_true]
    exact (hcomp N x b hx hb).symm
  · have hge : N ≤ b := Nat.le_of_not_lt hb
    have h1 : x ^^^ (2 ^ N - 1) < 2 ^ b := by
      refine lt_of_lt_of_le (Nat.xor_lt_two_pow hx ?_) (Nat.pow_le_pow_right (by decide) hge)
      exact Nat.sub_lt (by positivity) Nat.one_pos
    have h2 : 2 ^ N - 1 - x < 2 ^ b :=
      lt_of_lt_of_le (by omega_safe) (Nat.pow_le_pow_right (by decide) hge)
    rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]

lemma applyRevInnerModes_eq (u i : ℕ) (hu : u < 2 ^ (512 * 160)) (hi : i < 512) :
    natLimb 160 (applyRev512_160 mkRev512Steps160 u) i = natLimb 160 u (511 - i) := by
  have hgo : ∀ (k v : ℕ), k ≤ 9 → v < 2 ^ (512 * 160) → ∀ j < 512,
      natLimb 160 (applyRev512_160 (mkRev512Steps160.go k) v) j =
        natLimb 160 v (j ^^^ (2 ^ k - 1)) := by
    intro k
    induction k with
    | zero =>
        intro v _ _ j _
        simp [mkRev512Steps160.go, applyRev512_160]
    | succ rem ih =>
        intro v hrem hv j hj
        have h512_eq : 2 ^ (8 + 1) * 160 = 512 * 160 := by decide
        have hstep := revButterflyOne_sound 8 160 rem v (by decide) (by decide) (by omega_safe)
          (by rw [h512_eq]; exact hv)
        have hdef : mkRev512Steps160.go (rem + 1) =
            (repLimbMaskStrict (1 <<< (8 - rem)) (2 * ((1 <<< rem) * 160))
              ((1 <<< ((1 <<< rem) * 160)) - 1), (1 <<< rem) * 160) ::
              mkRev512Steps160.go rem := by
          simp (config := { dsimp := false }) only [mkRev512Steps160.go, withStrictNat_eq]
        rw [hdef, applyRev512_160]
        simp (config := { dsimp := false }) only [withStrictNat_eq]
        have hstep1 := hstep.1
        rw [h512_eq] at hstep1
        rw [ih _ (by omega_safe) hstep1 j hj]
        apply Nat.eq_of_testBit_eq
        intro r
        by_cases hr : r < 160
        · rw [natLimb_testBit_gen 160 _ _ r hr, natLimb_testBit_gen 160 _ _ r hr]
          have hj_xor : j ^^^ (2 ^ rem - 1) < 512 :=
            Nat.xor_lt_two_pow (n := 9) hj
              (lt_of_le_of_lt (Nat.sub_le _ _) (Nat.pow_lt_pow_right (by decide) (by omega_safe)))
          have hstep2 := hstep.2 ((j ^^^ (2 ^ rem - 1)) * 160 + r) (by rw [h512_eq]; omega_safe)
          rw [hstep2]
          have hdiv : ((j ^^^ (2 ^ rem - 1)) * 160 + r) / 160 = j ^^^ (2 ^ rem - 1) := by omega_safe
          have hmod : ((j ^^^ (2 ^ rem - 1)) * 160 + r) % 160 = r := by omega_safe
          rw [hdiv, hmod, show 1 <<< rem = 2 ^ rem from by rw [Nat.shiftLeft_eq, one_mul]]
          have hxor_eq : (j ^^^ (2 ^ rem - 1)) ^^^ (2 ^ rem) = j ^^^ (2 ^ (rem + 1) - 1) := by
            rw [Nat.xor_assoc]
            congr 1
            have h1 : 2 ^ rem - 1 + 2 ^ rem = 2 ^ (rem + 1) - 1 := by rw [pow_succ]; omega_safe
            rw [← h1]
            exact nat_xor_two_pow_eq_add
              (Nat.testBit_lt_two_pow (Nat.sub_lt (by positivity) Nat.one_pos))
          rw [hxor_eq]
        · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (natLimb_lt 160 _ _) (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hr))),
            Nat.testBit_lt_two_pow (lt_of_lt_of_le (natLimb_lt 160 _ _) (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hr)))]
  rw [mkRev512Steps160, hgo 9 u (le_refl 9) hu i hi,
    xor_two_pow_sub_one_eq_sub 9 i (by simpa using hi)]
  rfl

lemma applyRevInnerHermite_eq (u i : ℕ) (hu : u < 2 ^ (1472 * 192)) (hi : i < 1472) :
    natLimb 192 (applyRev2048To1472_192 mkRev2048Steps192 u) i = natLimb 192 u (1471 - i) := by
  have hu2 : u < 2 ^ (2048 * 192) :=
    lt_of_lt_of_le hu (Nat.pow_le_pow_right (by decide) (by omega_safe))
  have hgo : ∀ (k v : ℕ), k ≤ 11 → v < 2 ^ (2048 * 192) → ∀ j < 1472,
      natLimb 192 (applyRev2048To1472_192 (mkRev2048Steps192.go k) v) j =
        natLimb 192 v ((j + 576) ^^^ (2 ^ k - 1)) := by
    intro k
    induction k with
    | zero =>
        intro v _ _ j _
        simp (config := { dsimp := false }) only [mkRev2048Steps192.go, applyRev2048To1472_192,
          Nat.pow_zero, Nat.sub_self, Nat.xor_zero]
        apply Nat.eq_of_testBit_eq
        intro r
        by_cases hr : r < 192
        · rw [natLimb_testBit_gen 192 _ _ r hr, natLimb_testBit_gen 192 _ _ r hr, Nat.testBit_shiftRight]
          exact congrArg v.testBit (by ring)
        · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (natLimb_lt 192 _ _) (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hr))),
            Nat.testBit_lt_two_pow (lt_of_lt_of_le (natLimb_lt 192 _ _) (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hr)))]
    | succ rem ih =>
        intro v hrem hv j hj
        have h2048_eq : 2 ^ (10 + 1) * 192 = 2048 * 192 := by decide
        have hstep := revButterflyOne_sound 10 192 rem v (by decide) (by decide) (by omega_safe)
          (by rw [h2048_eq]; exact hv)
        have hdef : mkRev2048Steps192.go (rem + 1) =
            (repLimbMaskStrict (1 <<< (10 - rem)) (2 * ((1 <<< rem) * 192))
              ((1 <<< ((1 <<< rem) * 192)) - 1), (1 <<< rem) * 192) ::
              mkRev2048Steps192.go rem := by
          simp (config := { dsimp := false }) only [mkRev2048Steps192.go, withStrictNat_eq]
        rw [hdef, applyRev2048To1472_192]
        simp (config := { dsimp := false }) only [withStrictNat_eq]
        have hstep1 := hstep.1
        rw [h2048_eq] at hstep1
        rw [ih _ (by omega_safe) hstep1 j hj]
        apply Nat.eq_of_testBit_eq
        intro r
        by_cases hr : r < 192
        · rw [natLimb_testBit_gen 192 _ _ r hr, natLimb_testBit_gen 192 _ _ r hr]
          have hj_xor : (j + 576) ^^^ (2 ^ rem - 1) < 2048 :=
            Nat.xor_lt_two_pow (n := 11) (by show j + 576 < 2 ^ 11; omega_safe)
              (lt_of_le_of_lt (Nat.sub_le _ _) (Nat.pow_lt_pow_right (by decide) (by omega_safe)))
          have hstep2 := hstep.2 (((j + 576) ^^^ (2 ^ rem - 1)) * 192 + r) (by rw [h2048_eq]; omega_safe)
          rw [hstep2]
          have hdiv : (((j + 576) ^^^ (2 ^ rem - 1)) * 192 + r) / 192 = (j + 576) ^^^ (2 ^ rem - 1) := by omega_safe
          have hmod : (((j + 576) ^^^ (2 ^ rem - 1)) * 192 + r) % 192 = r := by omega_safe
          rw [hdiv, hmod, show 1 <<< rem = 2 ^ rem from by rw [Nat.shiftLeft_eq, one_mul]]
          have hxor_eq : ((j + 576) ^^^ (2 ^ rem - 1)) ^^^ (2 ^ rem) = (j + 576) ^^^ (2 ^ (rem + 1) - 1) := by
            rw [Nat.xor_assoc]
            congr 1
            have h1 : 2 ^ rem - 1 + 2 ^ rem = 2 ^ (rem + 1) - 1 := by rw [pow_succ]; omega_safe
            rw [← h1]
            exact nat_xor_two_pow_eq_add
              (Nat.testBit_lt_two_pow (Nat.sub_lt (by positivity) Nat.one_pos))
          rw [hxor_eq]
        · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (natLimb_lt 192 _ _) (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hr))),
            Nat.testBit_lt_two_pow (lt_of_lt_of_le (natLimb_lt 192 _ _) (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hr)))]
  rw [mkRev2048Steps192, hgo 11 u (le_refl 11) hu2 i hi,
    xor_two_pow_sub_one_eq_sub 11 (i + 576) (by show i + 576 < 2 ^ 11; omega_safe)]
  congr 1; omega_safe

/-! ### 5b. Windowed 4-Stream `272`-Bit × `32`-Mode Super-Channel Soundness -/

@[simp] private lemma withStrictSwarSumSpec_eq {α : Type}
    (s : SwarSumSpec) (f : SwarSumSpec → α) :
    withStrictSwarSumSpec s f = f s := by
  rcases s with ⟨_, _, _, _, _, _⟩
  simp [withStrictSwarSumSpec, withStrictNat_eq, withStrictPairList_eq]

private lemma strictRevTriples_eq {α : Type} :
    ∀ (xs acc : List (ℕ × ℕ × ℕ)) (f : List (ℕ × ℕ × ℕ) → α),
      strictRevTriples xs acc f = f (xs.reverse ++ acc)
  | [], acc, f => by simp [strictRevTriples]
  | (a, b, c) :: xs, acc, f => by
      simp [strictRevTriples, withStrictNat_eq, strictRevTriples_eq xs ((a, b, c) :: acc) f,
        List.append_assoc]

@[simp] private lemma withStrictTripleList_eq {α : Type}
    (xs : List (ℕ × ℕ × ℕ)) (f : List (ℕ × ℕ × ℕ) → α) :
    withStrictTripleList xs f = f xs := by
  simp [withStrictTripleList, strictRevTriples_eq]

lemma strictRevSuperTilesCPS_eq {α : Type} :
    ∀ (ts acc : List SuperTile32_272) (k : List SuperTile32_272 → α),
      strictRevSuperTilesCPS ts acc k = k (ts.reverse ++ acc)
  | [], acc, k => by simp [strictRevSuperTilesCPS]
  | t :: ts, acc, k => by
      simp [strictRevSuperTilesCPS, strictRevSuperTilesCPS_eq ts (t :: acc) k, List.append_assoc]

private lemma revQuad_eq :
    ∀ (qs acc : List Quad272), revQuad272 qs acc = qs.reverse ++ acc
  | [], acc => by simp [revQuad272]
  | q :: qs, acc => by simp [revQuad272, revQuad_eq qs (q :: acc), List.append_assoc]

lemma dropStrict_eq_drop {α : Type} :
    ∀ (k : ℕ) (xs : List α), dropStrict k xs = xs.drop k
  | 0, xs => rfl
  | _ + 1, [] => rfl
  | k + 1, _ :: xs => dropStrict_eq_drop k xs

def lookupCarrierEven (idx : ℕ) : ℕ × ℕ :=
  if idx < 128 then innerGaussEvenSubharmonic68.getD idx (0, 0)
  else if idx < 256 then innerGaussEvenLowerCarrier68.getD (idx - 128) (0, 0)
  else if idx < 384 then innerGaussEvenMidCarrier68.getD (idx - 256) (0, 0)
  else innerGaussEvenUpperCarrier68.getD (idx - 384) (0, 0)

def lookupCarrierOdd (idx : ℕ) : ℕ × ℕ :=
  if idx < 128 then innerGaussOddSubharmonic68.getD idx (0, 0)
  else if idx < 256 then innerGaussOddLowerCarrier68.getD (idx - 128) (0, 0)
  else if idx < 384 then innerGaussOddMidCarrier68.getD (idx - 256) (0, 0)
  else innerGaussOddUpperCarrier68.getD (idx - 384) (0, 0)

private lemma innerGaussEvenUpper_len : innerGaussEvenUpperCarrier68.length = 127 := rfl
private lemma innerGaussOddUpper_len : innerGaussOddUpperCarrier68.length = 127 := rfl

attribute [local irreducible]
  innerGaussEvenSubharmonic68 innerGaussOddSubharmonic68
  innerGaussEvenLowerCarrier68 innerGaussOddLowerCarrier68
  innerGaussEvenMidCarrier68 innerGaussOddMidCarrier68
  innerGaussEvenUpperCarrier68 innerGaussOddUpperCarrier68

lemma lookupCarrier_certified :
    lookupCarrierEven 511 = (0, 0) ∧
    lookupCarrierOdd 511 = (0, 0) ∧
    ∀ idx < 511, gaussRowValid (idx + 1) (lookupCarrierEven idx) (lookupCarrierOdd idx) := by
  have hup_e : innerGaussEvenUpperCarrier68.length = 127 := innerGaussEvenUpper_len
  have hup_o : innerGaussOddUpperCarrier68.length = 127 := innerGaussOddUpper_len
  have h511_e : lookupCarrierEven 511 = (0, 0) := by
    unfold lookupCarrierEven
    simp (config := { dsimp := false }) only [show ¬(511 < 128) by decide, show ¬(511 < 256) by decide,
      show ¬(511 < 384) by decide, ↓reduceIte, show 511 - 384 = 127 by decide,
      List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega_safe : innerGaussEvenUpperCarrier68.length ≤ 127)]
    rfl
  have h511_o : lookupCarrierOdd 511 = (0, 0) := by
    unfold lookupCarrierOdd
    simp (config := { dsimp := false }) only [show ¬(511 < 128) by decide, show ¬(511 < 256) by decide,
      show ¬(511 < 384) by decide, ↓reduceIte, show 511 - 384 = 127 by decide,
      List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega_safe : innerGaussOddUpperCarrier68.length ≤ 127)]
    rfl
  refine ⟨h511_e, h511_o, fun idx hidx => ?_⟩
  unfold lookupCarrierEven lookupCarrierOdd
  by_cases h1 : idx < 128
  · simp only [h1, ↓reduceIte]
    have h := innerGaussSubharmonic_certified.2.2 idx h1
    rwa [Nat.add_comm 1 idx] at h
  · by_cases h2 : idx < 256
    · simp only [h1, h2, ↓reduceIte]
      have h := innerGaussLowerCarrier_certified.2.2 (idx - 128) (by omega_safe)
      rwa [show 129 + (idx - 128) = idx + 1 by omega_safe] at h
    · by_cases h3 : idx < 384
      · simp only [h1, h2, h3, ↓reduceIte]
        have h := innerGaussMidCarrier_certified.2.2 (idx - 256) (by omega_safe)
        rwa [show 257 + (idx - 256) = idx + 1 by omega_safe] at h
      · simp only [h1, h2, h3, ↓reduceIte]
        have h := innerGaussUpperCarrier_certified.2.2 (idx - 384) (by omega_safe)
        rwa [show 385 + (idx - 384) = idx + 1 by omega_safe] at h

/-- Generic zero-carry reversed Kronecker dot-product extractor:
for `N ≤ 2^E`, `E < w`, and `A i * B j < 2^(w - E)`, limb `N - 1` of
`(∑_{i < N} A(N - 1 - i) (2^w)^i) * (∑_{j < N} B(j) (2^w)^j)` equals `∑_{t < N} A(t) B(t)`. -/
lemma kroneckerRevDot_eq (N E w : ℕ) (hN : 0 < N) (hNE : N ≤ 2 ^ E) (hEw : E < w)
    (A B : ℕ → ℕ) (hAB : ∀ i < N, ∀ j < N, A i * B j < 2 ^ (w - E)) :
    natLimb w
      ((∑ i ∈ Finset.range N, A (N - 1 - i) * (2 ^ w) ^ i) *
        (∑ j ∈ Finset.range N, B j * (2 ^ w) ^ j)) (N - 1) =
    ∑ t ∈ Finset.range N, A t * B t := by
  have hw : 0 < w := lt_of_le_of_lt (Nat.zero_le E) hEw
  have hcauchy_z := sum_radix_mul_eq_cauchy ((2 ^ w : ℕ) : ℤ) N N
    (fun i => (A (N - 1 - i) : ℤ)) (fun j => (B j : ℤ)) hN hN
  have hcauchy :
      (∑ i ∈ Finset.range N, A (N - 1 - i) * (2 ^ w) ^ i) *
        (∑ j ∈ Finset.range N, B j * (2 ^ w) ^ j) =
      ∑ k ∈ Finset.range (N + N - 1),
        (∑ ij ∈ (Finset.range N ×ˢ Finset.range N).filter (fun ij => ij.1 + ij.2 = k),
          A (N - 1 - ij.1) * B ij.2) * (2 ^ w) ^ k := by
    exact_mod_cast hcauchy_z
  have hc_lt : ∀ k < N + N - 1,
      (∑ ij ∈ (Finset.range N ×ˢ Finset.range N).filter (fun ij => ij.1 + ij.2 = k),
        A (N - 1 - ij.1) * B ij.2) < 2 ^ w := by
    intro k hk
    set Sk := (Finset.range N ×ˢ Finset.range N).filter (fun ij => ij.1 + ij.2 = k)
    have hne : Sk.Nonempty := by
      by_cases hkN : k < N
      · refine ⟨(0, k), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, zero_add k⟩⟩
        · exact Finset.mem_range.mpr hN
        · exact Finset.mem_range.mpr hkN
      · refine ⟨(k - (N - 1), N - 1),
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, by omega_safe⟩⟩ <;>
          exact Finset.mem_range.mpr (by omega_safe)
    have hterm_lt : ∀ ij ∈ Sk, A (N - 1 - ij.1) * B ij.2 < 2 ^ (w - E) := by
      intro ij hij
      have hp := Finset.mem_product.mp (Finset.mem_filter.mp hij).1
      have h1 := Finset.mem_range.mp hp.1
      have h2 := Finset.mem_range.mp hp.2
      exact hAB (N - 1 - ij.1) (by omega_safe) ij.2 h2
    have hsum_lt : (∑ ij ∈ Sk, A (N - 1 - ij.1) * B ij.2) < ∑ _ ∈ Sk, 2 ^ (w - E) :=
      Finset.sum_lt_sum_of_nonempty hne hterm_lt
    rw [Finset.sum_const, smul_eq_mul] at hsum_lt
    have hcard : Sk.card ≤ N := by
      have hinj : Set.InjOn Prod.fst (Sk : Set (ℕ × ℕ)) := by
        intro a ha b hb hfst
        have ha2 := (Finset.mem_filter.mp ha).2
        have hb2 := (Finset.mem_filter.mp hb).2
        exact Prod.ext hfst (by omega_safe)
      have hmaps : Set.MapsTo Prod.fst (Sk : Set (ℕ × ℕ)) (Finset.range N : Set ℕ) := by
        intro ij hij
        exact (Finset.mem_product.mp (Finset.mem_filter.mp hij).1).1
      simpa using Finset.card_le_card_of_injOn Prod.fst hmaps hinj
    calc (∑ ij ∈ Sk, A (N - 1 - ij.1) * B ij.2)
        < Sk.card * 2 ^ (w - E) := hsum_lt
      _ ≤ 2 ^ E * 2 ^ (w - E) := Nat.mul_le_mul_right _ (hcard.trans hNE)
      _ = 2 ^ w := by rw [← pow_add, Nat.add_sub_of_le (le_of_lt hEw)]
  rw [hcauchy, natLimb_sum_pow_eq w (N + N - 1) hw _ hc_lt (N - 1) (by omega_safe)]
  refine Finset.sum_bij (fun (ij : ℕ × ℕ) _ => ij.2)
    (fun ij hij => (Finset.mem_product.mp (Finset.mem_filter.mp hij).1).2)
    (fun a ha b hb hsnd => by
      have ha2 := (Finset.mem_filter.mp ha).2
      have hb2 := (Finset.mem_filter.mp hb).2
      exact Prod.ext (by omega_safe) hsnd)
    (fun t ht => by
      have ht_lt := Finset.mem_range.mp ht
      refine ⟨(N - 1 - t, t), ?_, rfl⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega_safe), ht⟩, by omega_safe⟩)
    (fun ij hij => by
      have hsum := (Finset.mem_filter.mp hij).2
      have hsub : N - 1 - ij.1 = ij.2 := by omega_safe
      rw [hsub])

private def quadStreamNat (c : ℕ) : Quad272 → ℕ
  | .mk sA sB sC sD =>
      match c with
      | 0 => sA
      | 1 => sB
      | 2 => sC
      | _ => sD

private lemma comb_extract_quad_stream (pAl c : ℕ) (hc : c < 4) :
    ((pAl >>> (68 * c)) &&& repLimbMaskStrict 368 272 ((1 <<< 68) - 1)) =
      ∑ q' ∈ Finset.range 368, natLimb 68 pAl (4 * q' + c) * (2 ^ 272) ^ q' := by
  have hm68 : (1 <<< 68) - 1 = 2 ^ 68 - 1 := by decide
  rw [repLimbMaskStrict_eq, hm68, repLimbMask_eq_sum 368 272 (2 ^ 68 - 1) (by decide) (by decide)]
  set comb := ∑ i ∈ Finset.range 368, (2 ^ 68 - 1) * (2 ^ 272) ^ i
  have hlimb_lt : ∀ q' < 368, natLimb 68 pAl (4 * q' + c) < 2 ^ 272 :=
    fun q' _ => lt_of_lt_of_le (natLimb_lt 68 pAl _) (Nat.pow_le_pow_right (by decide) (by decide))
  apply Nat.eq_of_testBit_eq
  intro b
  rw [Nat.testBit_and, Nat.testBit_shiftRight]
  by_cases hb : b < 368 * 272
  · let q' := b / 272
    let r := b % 272
    have hq_lt : q' < 368 := (Nat.div_lt_iff_lt_mul (by decide)).mpr hb
    have hr_lt : r < 272 := Nat.mod_lt b (by decide)
    have hb_eq : b = q' * 272 + r := by
      dsimp only [q', r]; rw [Nat.mul_comm]; exact (Nat.div_add_mod b 272).symm
    rw [hb_eq,
      sum_mul_pow_testBit 272 (by decide) 368 _ (fun _ _ => by decide) q' r hr_lt,
      sum_mul_pow_testBit 272 (by decide) 368 _ hlimb_lt q' r hr_lt]
    simp only [hq_lt, ↓reduceIte, Nat.testBit_two_pow_sub_one]
    by_cases hr68 : r < 68
    · simp only [hr68, decide_true, Bool.and_true]
      rw [natLimb_testBit_gen 68 pAl (4 * q' + c) r hr68]
      congr 1; ring
    · simp only [hr68, decide_false, Bool.and_false]
      exact (Nat.testBit_lt_two_pow
        (lt_of_lt_of_le (natLimb_lt 68 pAl _)
          (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hr68)))).symm
  · have hge : 368 * 272 ≤ b := Nat.le_of_not_lt hb
    have hcomb_lt : comb < 2 ^ b :=
      lt_of_lt_of_le (sum_lt_pow_mul 272 368 _ (fun _ _ => by decide))
        (Nat.pow_le_pow_right (by decide) hge)
    have hrhs_lt : (∑ q' ∈ Finset.range 368, natLimb 68 pAl (4 * q' + c) * (2 ^ 272) ^ q') < 2 ^ b :=
      lt_of_lt_of_le (sum_lt_pow_mul 272 368 _ hlimb_lt)
        (Nat.pow_le_pow_right (by decide) hge)
    rw [Nat.testBit_lt_two_pow hcomb_lt, Bool.and_false, Nat.testBit_lt_two_pow hrhs_lt]

attribute [local irreducible] repLimbMaskStrict

lemma lookupGaussRow_zero_of_p_zero (rLo k : ℕ) :
    lookupGaussRowPacked (rLo, 0) k = 0 := by
  unfold lookupGaussRowPacked natLimb
  split_ifs <;> simp

private lemma lookupGaussRow_zero_of_ge (row : ℕ × ℕ) (h1 : row.1 ≤ 1472)
    (hp : row.2 < (2 ^ 68) ^ (1472 - row.1)) {k : ℕ} (hk : 1472 ≤ k) :
    lookupGaussRowPacked row k = 0 := by
  unfold lookupGaussRowPacked natLimb
  by_cases hlt : k < row.1
  · simp [hlt]
  · simp only [hlt, ↓reduceIte]
    have hle : 1472 - row.1 ≤ k - row.1 := by omega_safe
    have hp' : row.2 < 2 ^ ((k - row.1) * 68) := by
      rw [← pow_mul] at hp
      exact lt_of_lt_of_le hp (Nat.pow_le_pow_right (by decide) (by nlinarith))
    rw [Nat.div_eq_of_lt hp', Nat.zero_mod]

private lemma splitRow_quad_sound (qMin : ℕ) (hqMin : qMin ≤ 368) (row : ℕ × ℕ)
    (h1 : row.1 ≤ 1472) (hp : row.2 < (2 ^ 68) ^ (1472 - row.1))
    (hok : ((row.2 == 0) || decide (qMin ≤ (row.1 >>> 2))) = true) (c : ℕ) (hc : c < 4) :
    let comb := repLimbMaskStrict 368 272 ((1 <<< 68) - 1)
    let qOut := splitRow68ToQuad272Rel comb qMin row.1 row.2
    quadStreamNat c qOut =
      ∑ j ∈ Finset.range (368 - qMin),
        lookupGaussRowPacked row (4 * (qMin + j) + c) * (2 ^ 272) ^ j ∧
    quadStreamNat c qOut * (2 ^ 272) ^ qMin =
      ∑ q ∈ Finset.range 368, lookupGaussRowPacked row (4 * q + c) * (2 ^ 272) ^ q := by
  rcases row with ⟨rLo, p68⟩
  dsimp only
  unfold splitRow68ToQuad272Rel
  by_cases hpz : p68 = 0
  · subst hpz
    simp [lookupGaussRow_zero_of_p_zero, quadStreamNat]
    rcases c with _ | _ | _ | c <;> simp
  · have hp_beq : (p68 == 0) = false := beq_eq_false_iff_ne.mpr hpz
    simp only [hp_beq, Bool.false_or, decide_eq_true_eq] at hok
    simp only [hp_beq, Bool.false_eq_true, ↓reduceIte, withStrictNat_eq]
    have hqLo_eq : rLo >>> 2 = rLo / 4 := by
      rw [nat_shiftRight_eq_div_pow]; rfl
    have hrem_eq : rLo &&& 3 = rLo % 4 := by
      have : (3 : ℕ) = 2 ^ 2 - 1 := by decide
      rw [this, nat_and_two_pow_sub_one]; rfl
    set qLo := rLo / 4
    set rem4 := rLo % 4
    have hqMin_le : qMin ≤ qLo := by rwa [hqLo_eq] at hok
    have hqLo_le : qLo ≤ 368 := by dsimp only [qLo]; omega_safe
    set pAl := p68 <<< (68 * rem4)
    have hstream_raw :
        quadStreamNat c
          (.mk (((pAl &&& repLimbMaskStrict 368 272 ((1 <<< 68) - 1)) <<< (272 * (qLo - qMin))))
               ((((pAl >>> 68) &&& repLimbMaskStrict 368 272 ((1 <<< 68) - 1)) <<< (272 * (qLo - qMin))))
               ((((pAl >>> 136) &&& repLimbMaskStrict 368 272 ((1 <<< 68) - 1)) <<< (272 * (qLo - qMin))))
               ((((pAl >>> 204) &&& repLimbMaskStrict 368 272 ((1 <<< 68) - 1)) <<< (272 * (qLo - qMin))))) =
        (((pAl >>> (68 * c)) &&& repLimbMaskStrict 368 272 ((1 <<< 68) - 1)) <<< (272 * (qLo - qMin))) := by
      have hc_cases : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega_safe
      rcases hc_cases with rfl | rfl | rfl | rfl <;> simp [quadStreamNat]
    rw [hqLo_eq, hrem_eq]
    change quadStreamNat c _ = _ ∧ quadStreamNat c _ * _ = _
    rw [hstream_raw, comb_extract_quad_stream pAl c hc, Nat.shiftLeft_eq]
    have hpAl_limb : ∀ q' < 368,
        natLimb 68 pAl (4 * q' + c) = lookupGaussRowPacked (rLo, p68) (4 * (qLo + q') + c) := by
      intro q' _
      have hrLo_split : rLo = 4 * qLo + rem4 := by dsimp only [qLo, rem4]; omega_safe
      unfold lookupGaussRowPacked
      dsimp only
      by_cases hlt : 4 * (qLo + q') + c < rLo
      · simp only [hlt, ↓reduceIte]
        have hlt_rem : 4 * q' + c < rem4 := by omega_safe
        apply Nat.eq_of_testBit_eq
        intro r
        by_cases hr : r < 68
        · rw [natLimb_testBit_gen 68 pAl _ r hr]
          dsimp only [pAl]; rw [Nat.testBit_shiftLeft]
          have hbit_lt : (4 * q' + c) * 68 + r < 68 * rem4 := by nlinarith
          simp [Nat.not_le.mpr hbit_lt]
        · rw [Nat.testBit_lt_two_pow
            (lt_of_lt_of_le (natLimb_lt 68 pAl _) (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hr)))]
          simp
      · simp only [hlt, ↓reduceIte]
        have hge_rem : rem4 ≤ 4 * q' + c := by omega_safe
        apply Nat.eq_of_testBit_eq
        intro r
        by_cases hr : r < 68
        · rw [natLimb_testBit_gen 68 pAl _ r hr, natLimb_testBit_gen 68 p68 _ r hr]
          dsimp only [pAl]; rw [Nat.testBit_shiftLeft]
          have hge_bit : 68 * rem4 ≤ (4 * q' + c) * 68 + r := by nlinarith
          simp only [hge_bit, decide_true, Bool.true_and]
          congr 1; omega_safe
        · have h1' := lt_of_lt_of_le (natLimb_lt 68 pAl (4 * q' + c))
            (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hr))
          have h2' := lt_of_lt_of_le (natLimb_lt 68 p68 (4 * (qLo + q') + c - rLo))
            (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hr))
          rw [Nat.testBit_lt_two_pow h1', Nat.testBit_lt_two_pow h2']
    have htrunc :
        (∑ q' ∈ Finset.range 368, natLimb 68 pAl (4 * q' + c) * (2 ^ 272) ^ q') =
        ∑ q' ∈ Finset.range (368 - qLo),
          lookupGaussRowPacked (rLo, p68) (4 * (qLo + q') + c) * (2 ^ 272) ^ q' := by
      have hsplit368 : 368 = (368 - qLo) + qLo := by omega_safe
      conv_lhs => rw [hsplit368, Finset.sum_range_add]
      have hzero_hi :
          ∑ x ∈ Finset.range qLo,
            natLimb 68 pAl (4 * (368 - qLo + x) + c) * (2 ^ 272) ^ (368 - qLo + x) = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        have hx_lt := Finset.mem_range.mp hx
        rw [hpAl_limb (368 - qLo + x) (by omega_safe),
          lookupGaussRow_zero_of_ge (rLo, p68) h1 hp (by omega_safe), zero_mul]
      rw [hzero_hi, add_zero]
      refine Finset.sum_congr rfl fun q' hq' => ?_
      rw [hpAl_limb q' (lt_of_lt_of_le (Finset.mem_range.mp hq') (Nat.sub_le _ _))]
    have hrel_eq :
        (∑ q' ∈ Finset.range (368 - qLo),
          lookupGaussRowPacked (rLo, p68) (4 * (qLo + q') + c) * (2 ^ 272) ^ q') *
          2 ^ (272 * (qLo - qMin)) =
        ∑ j ∈ Finset.range (368 - qMin),
          lookupGaussRowPacked (rLo, p68) (4 * (qMin + j) + c) * (2 ^ 272) ^ j := by
      have hsplit_rel : 368 - qMin = (qLo - qMin) + (368 - qLo) := by omega_safe
      conv_rhs => rw [hsplit_rel, Finset.sum_range_add]
      have hzero_lo :
          ∑ j ∈ Finset.range (qLo - qMin),
            lookupGaussRowPacked (rLo, p68) (4 * (qMin + j) + c) * (2 ^ 272) ^ j = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hj_lt := Finset.mem_range.mp hj
        have hlt_rLo : 4 * (qMin + j) + c < rLo := by dsimp only [qLo] at hj_lt ⊢; omega_safe
        unfold lookupGaussRowPacked; simp [hlt_rLo]
      rw [hzero_lo, zero_add, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q' _ => ?_
      have hpow_mul : (2 ^ 272) ^ q' * 2 ^ (272 * (qLo - qMin)) = (2 ^ 272) ^ (qLo - qMin + q') := by
        rw [mul_comm 272 (qLo - qMin), pow_mul', ← pow_add, add_comm]
      have hidx : qMin + (qLo - qMin + q') = qLo + q' := by omega_safe
      rw [mul_assoc, hpow_mul, hidx]
    rw [htrunc, hrel_eq]
    refine ⟨rfl, ?_⟩
    have hsplit_full : 368 = qMin + (368 - qMin) := by omega_safe
    conv_rhs => rw [hsplit_full, Finset.sum_range_add]
    have hzero_pre :
        ∑ q ∈ Finset.range qMin, lookupGaussRowPacked (rLo, p68) (4 * q + c) * (2 ^ 272) ^ q = 0 := by
      refine Finset.sum_eq_zero fun q hq => ?_
      have hq_lt := Finset.mem_range.mp hq
      have hlt_rLo : 4 * q + c < rLo := by dsimp only [qLo] at hqMin_le; omega_safe
      unfold lookupGaussRowPacked; simp [hlt_rLo]
    rw [hzero_pre, zero_add, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc, ← pow_add, add_comm j qMin]

private lemma minQList_le :
    ∀ (k cur : ℕ) (xs : List (ℕ × ℕ)), cur ≤ 368 → minQList k cur xs ≤ 368
  | 0, cur, _, hcur => by
      unfold minQList; split_ifs <;> omega_safe
  | _ + 1, cur, [], hcur => by
      unfold minQList; split_ifs <;> omega_safe
  | k + 1, cur, (r, p) :: xs, hcur => by
      unfold minQList
      by_cases hp : p == 0
      · simp only [hp, ↓reduceIte]; exact minQList_le k cur xs hcur
      · simp only [hp, Bool.false_eq_true, ↓reduceIte]
        by_cases hlt : (r >>> 2) < cur
        · simp only [hlt, ↓reduceIte]; exact minQList_le k (r >>> 2) xs (by omega_safe)
        · simp only [hlt, ↓reduceIte]; exact minQList_le k cur xs hcur

private lemma findChLen_ge_two (mv : ℕ) : 2 ≤ findChLen272 mv := by
  have hb : ∀ (fuel lo hi : ℕ), 2 ≤ findChLen272.bsearch mv fuel lo hi := by
    intro fuel
    induction fuel with
    | zero => intro lo hi; simp [findChLen272.bsearch]
    | succ fuel ih =>
        intro lo hi
        unfold findChLen272.bsearch
        dsimp only
        split_ifs <;> first | omega_safe | exact ih _ _
  unfold findChLen272
  split_ifs <;> exact hb _ _ _

private lemma collectQuads_spec (comb qMin : ℕ) :
    ∀ (k : ℕ) (xs : List (ℕ × ℕ)) (mv sA sB sC sD : ℕ) (okQ : Bool) (qRev : List Quad272),
      let padded : List (ℕ × ℕ) := List.ofFn (fun (i : Fin k) => xs.getD i.1 (0, 0))
      let qsNew : List Quad272 :=
        padded.map (fun rp => splitRow68ToQuad272Rel comb qMin rp.1 rp.2)
      match collect32Quads comb qMin k xs mv sA sB sC sD okQ qRev with
      | .mk quads _ sA' sB' sC' sD' okQ' rem =>
          quads = qRev.reverse ++ qsNew ∧
          rem = xs.drop k ∧
          (okQ' = true →
            okQ = true ∧
            ∀ i < k,
              let rp := xs.getD i (0, 0)
              ((rp.2 == 0) || decide (qMin ≤ (rp.1 >>> 2))) = true) ∧
          sA' = sA + ∑ i ∈ Finset.range k, quadStreamNat 0 (qsNew.getD i (.mk 0 0 0 0)) ∧
          sB' = sB + ∑ i ∈ Finset.range k, quadStreamNat 1 (qsNew.getD i (.mk 0 0 0 0)) ∧
          sC' = sC + ∑ i ∈ Finset.range k, quadStreamNat 2 (qsNew.getD i (.mk 0 0 0 0)) ∧
          sD' = sD + ∑ i ∈ Finset.range k, quadStreamNat 3 (qsNew.getD i (.mk 0 0 0 0)) := by
  intro k
  induction k with
  | zero =>
      intro xs mv sA sB sC sD okQ qRev
      simp [collect32Quads, revQuad_eq]
  | succ k ih =>
      intro xs mv sA sB sC sD okQ qRev
      cases xs with
      | nil =>
          have hstep := ih [] mv sA sB sC sD okQ (.mk 0 0 0 0 :: qRev)
          dsimp only [collect32Quads]
          rcases hres : collect32Quads comb qMin k [] mv sA sB sC sD okQ (.mk 0 0 0 0 :: qRev) with
            ⟨quads, mvO, sAO, sBO, sCO, sDO, okQO, remO⟩
          rw [hres] at hstep
          rcases hstep with ⟨hq, hrem, hok_imp, hsA, hsB, hsC, hsD⟩
          have hz : splitRow68ToQuad272Rel comb qMin 0 0 = .mk 0 0 0 0 := rfl
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [hq, List.reverse_cons, List.append_assoc]
            congr 1
            simp [List.ofFn_succ, hz]
          · simpa using hrem
          · intro hokT
            obtain ⟨hok0, hall⟩ := hok_imp hokT
            refine ⟨hok0, fun i hi => ?_⟩
            simp
          · rw [hsA, Finset.sum_range_succ']; simp [List.ofFn_succ, hz, quadStreamNat]
          · rw [hsB, Finset.sum_range_succ']; simp [List.ofFn_succ, hz, quadStreamNat]
          · rw [hsC, Finset.sum_range_succ']; simp [List.ofFn_succ, hz, quadStreamNat]
          · rw [hsD, Finset.sum_range_succ']; simp [List.ofFn_succ, hz, quadStreamNat]
      | cons rp xs =>
          rcases rp with ⟨r, p⟩
          dsimp only [collect32Quads]
          rcases hsp : splitRow68ToQuad272Rel comb qMin r p with ⟨sa, sb, sc, sd⟩
          simp only [withStrictNat_eq, withStrictBool_eq]
          set okHere := (p == 0) || decide (qMin ≤ (r >>> 2))
          set mv' := if maxNat4 sa sb sc sd ≥ mv then maxNat4 sa sb sc sd else mv
          have hstep := ih xs mv' (sA + sa) (sB + sb) (sC + sc) (sD + sd)
            (okQ && okHere) (.mk sa sb sc sd :: qRev)
          rcases hres : collect32Quads comb qMin k xs mv' (sA + sa) (sB + sb) (sC + sc) (sD + sd)
              (okQ && okHere) (.mk sa sb sc sd :: qRev) with
            ⟨quads, mvO, sAO, sBO, sCO, sDO, okQO, remO⟩
          rw [hres] at hstep
          rcases hstep with ⟨hq, hrem, hok_imp, hsA, hsB, hsC, hsD⟩
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [hq, List.reverse_cons, List.append_assoc]
            congr 1
            simp [List.ofFn_succ, hsp]
          · simpa using hrem
          · intro hokT
            obtain ⟨hokAnd, hall⟩ := hok_imp hokT
            simp only [Bool.and_eq_true] at hokAnd
            refine ⟨hokAnd.1, fun i hi => ?_⟩
            rcases i with _ | i
            · dsimp only [okHere] at hokAnd; simpa using hokAnd.2
            · exact hall i (Nat.lt_of_succ_lt_succ hi)
          · rw [hsA, Finset.sum_range_succ']; simp [List.ofFn_succ, hsp, quadStreamNat, Nat.add_assoc, Nat.add_comm sa]
          · rw [hsB, Finset.sum_range_succ']; simp [List.ofFn_succ, hsp, quadStreamNat, Nat.add_assoc, Nat.add_comm sb]
          · rw [hsC, Finset.sum_range_succ']; simp [List.ofFn_succ, hsp, quadStreamNat, Nat.add_assoc, Nat.add_comm sc]
          · rw [hsD, Finset.sum_range_succ']; simp [List.ofFn_succ, hsp, quadStreamNat, Nat.add_assoc, Nat.add_comm sd]

private lemma packQuadTree_spec (chBits cap : ℕ) :
    ∀ (d : ℕ) (qs : List Quad272),
      2 ^ d ≤ qs.length →
      match packQuadTree chBits cap d qs with
      | .mk mA mB mC mD ok rem =>
          rem = qs.drop (2 ^ d) ∧
          (ok = true →
            (∀ t < 2 ^ d, ∀ c < 4, quadStreamNat c (qs.getD t (.mk 0 0 0 0)) < cap) ∧
            mA = ∑ t ∈ Finset.range (2 ^ d),
              quadStreamNat 0 (qs.getD t (.mk 0 0 0 0)) * (2 ^ chBits) ^ t ∧
            mB = ∑ t ∈ Finset.range (2 ^ d),
              quadStreamNat 1 (qs.getD t (.mk 0 0 0 0)) * (2 ^ chBits) ^ t ∧
            mC = ∑ t ∈ Finset.range (2 ^ d),
              quadStreamNat 2 (qs.getD t (.mk 0 0 0 0)) * (2 ^ chBits) ^ t ∧
            mD = ∑ t ∈ Finset.range (2 ^ d),
              quadStreamNat 3 (qs.getD t (.mk 0 0 0 0)) * (2 ^ chBits) ^ t) := by
  intro d
  induction d with
  | zero =>
      intro qs hlen
      cases qs with
      | nil => simp at hlen
      | cons q rest =>
          rcases q with ⟨a, b, c, dVal⟩
          simp only [packQuadTree, withStrictBool_eq, Nat.pow_zero, List.drop_succ_cons,
            List.drop_zero, Finset.range_one, Finset.sum_singleton, mul_one]
          refine ⟨trivial, fun hok => ?_⟩
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
          rcases hok with ⟨⟨⟨ha, hb⟩, hc⟩, hd⟩
          refine ⟨fun t ht cIdx hcIdx => ?_, ?_⟩
          · rcases Nat.lt_one_iff.mp ht with rfl
            have : cIdx = 0 ∨ cIdx = 1 ∨ cIdx = 2 ∨ cIdx = 3 := by omega_safe
            rcases this with rfl | rfl | rfl | rfl <;> simp [quadStreamNat, ha, hb, hc, hd]
          · simp [quadStreamNat]
  | succ d ih =>
      intro qs hlen
      have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
      dsimp only [packQuadTree]
      have h1 := ih qs (by omega_safe)
      rcases hp1 : packQuadTree chBits cap d qs with ⟨aLo, bLo, cLo, dLo, okLo, qsMid⟩
      rw [hp1] at h1
      have hmid_len : 2 ^ d ≤ qsMid.length := by rw [h1.1, List.length_drop]; omega_safe
      have h2 := ih qsMid hmid_len
      rcases hp2 : packQuadTree chBits cap d qsMid with ⟨aHi, bHi, cHi, dHi, okHi, qsOut⟩
      rw [hp2] at h2
      simp only [withStrictNat_eq, withStrictBool_eq]
      refine ⟨by rw [h2.1, h1.1, List.drop_drop, hpow], fun hok => ?_⟩
      simp only [Bool.and_eq_true] at hok
      obtain ⟨hcap1, hmA1, hmB1, hmC1, hmD1⟩ := h1.2 hok.1
      obtain ⟨hcap2, hmA2, hmB2, hmC2, hmD2⟩ := h2.2 hok.2
      have hget_mid : ∀ t < 2 ^ d,
          qsMid.getD t (.mk 0 0 0 0) = qs.getD (2 ^ d + t) (.mk 0 0 0 0) := by
        intro t ht
        rw [h1.1, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]
      have hsh_eq : ∀ x : ℕ, x <<< ((1 <<< d) * chBits) = x * (2 ^ chBits) ^ (2 ^ d) := by
        intro x
        rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul, mul_comm (2 ^ d) chBits, pow_mul]
      have hmerge_stream : ∀ cIdx : ℕ,
          (∑ t ∈ Finset.range (2 ^ d), quadStreamNat cIdx (qs.getD t (.mk 0 0 0 0)) * (2 ^ chBits) ^ t) +
            ((∑ t ∈ Finset.range (2 ^ d), quadStreamNat cIdx (qsMid.getD t (.mk 0 0 0 0)) * (2 ^ chBits) ^ t) <<<
              ((1 <<< d) * chBits)) =
          ∑ t ∈ Finset.range (2 ^ (d + 1)),
            quadStreamNat cIdx (qs.getD t (.mk 0 0 0 0)) * (2 ^ chBits) ^ t := by
        intro cIdx
        rw [hsh_eq, hpow, Finset.sum_range_add, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun t ht => ?_
        rw [hget_mid t (Finset.mem_range.mp ht), mul_assoc, ← pow_add, add_comm t (2 ^ d)]
      refine ⟨fun t ht cIdx hcIdx => ?_, ?_, ?_, ?_, ?_⟩
      · by_cases hlt : t < 2 ^ d
        · exact hcap1 t hlt cIdx hcIdx
        · have hsub : t - 2 ^ d < 2 ^ d := by omega_safe
          have h := hcap2 (t - 2 ^ d) hsub cIdx hcIdx
          rw [hget_mid (t - 2 ^ d) hsub, show 2 ^ d + (t - 2 ^ d) = t by omega_safe] at h
          exact h
      · rw [hmA1, hmA2]; exact hmerge_stream 0
      · rw [hmB1, hmB2]; exact hmerge_stream 1
      · rw [hmC1, hmC2]; exact hmerge_stream 2
      · rw [hmD1, hmD2]; exact hmerge_stream 3



def superGroupStream (c : ℕ) (g : SuperGroup32_272) : ℕ :=
  match c with
  | 0 => g.m0
  | 1 => g.m1
  | 2 => g.m2
  | _ => g.m3

def superGroupValid (lookupFn : ℕ → ℕ × ℕ) (base : ℕ) (grp : SuperGroup32_272) : Prop :=
  ∃ qMin chLen : ℕ,
    qMin ≤ 368 ∧
    2 ≤ chLen ∧
    qMin + chLen ≤ 369 ∧
    grp.shBits = qMin * 272 ∧
    grp.chBits = chLen * 272 ∧
    grp.topShift31 = 31 * grp.chBits ∧
    grp.chMask = 2 ^ grp.chBits - 1 ∧
    ∀ c < 4,
      ∃ B : ℕ → ℕ,
        (∀ t < 32, B t < 2 ^ ((chLen - 2) * 272 + 68)) ∧
        (∀ t < 32,
          B t * (2 ^ 272) ^ qMin =
            ∑ q ∈ Finset.range 368,
              lookupGaussRowPacked (lookupFn (base + t)) (4 * q + c) * (2 ^ 272) ^ q) ∧
        superGroupStream c grp = ∑ t ∈ Finset.range 32, B t * (2 ^ grp.chBits) ^ t

private lemma popGroup_sound (lookupFn : ℕ → ℕ × ℕ) (xs : List (ℕ × ℕ)) (base : ℕ)
    (hxs : ∀ t < 32, xs.getD t (0, 0) = lookupFn (base + t))
    (hrows : ∀ t < 32,
      let r := lookupFn (base + t)
      r.1 ≤ 1472 ∧ r.2 < (2 ^ 68) ^ (1472 - r.1))
    (accA accB accC accD : ℕ) :
    let comb := repLimbMaskStrict 368 272 ((1 <<< 68) - 1)
    match pop32ToGroup comb xs accA accB accC accD with
    | .mk grp okGrp nA nB nC nD rem =>
        rem = xs.drop 32 ∧
        (okGrp = true →
          superGroupValid lookupFn base grp ∧
          nA = accA + ∑ t ∈ Finset.range 32,
            ∑ q ∈ Finset.range 368,
              lookupGaussRowPacked (lookupFn (base + t)) (4 * q + 0) * (2 ^ 272) ^ q ∧
          nB = accB + ∑ t ∈ Finset.range 32,
            ∑ q ∈ Finset.range 368,
              lookupGaussRowPacked (lookupFn (base + t)) (4 * q + 1) * (2 ^ 272) ^ q ∧
          nC = accC + ∑ t ∈ Finset.range 32,
            ∑ q ∈ Finset.range 368,
              lookupGaussRowPacked (lookupFn (base + t)) (4 * q + 2) * (2 ^ 272) ^ q ∧
          nD = accD + ∑ t ∈ Finset.range 32,
            ∑ q ∈ Finset.range 368,
              lookupGaussRowPacked (lookupFn (base + t)) (4 * q + 3) * (2 ^ 272) ^ q) := by
  intro comb
  dsimp only [pop32ToGroup]
  simp (config := { dsimp := false }) only [withStrictNat_eq]
  set qMin := minQList 32 368 xs
  have hqMin : qMin ≤ 368 := minQList_le 32 368 xs (le_refl _)
  have hcol := collectQuads_spec comb qMin 32 xs 0 0 0 0 0 true []
  rcases hc : collect32Quads comb qMin 32 xs 0 0 0 0 0 true [] with
    ⟨quads, mv, sA, sB, sC, sD, okQ, rem⟩
  rw [hc] at hcol
  rcases hcol with ⟨hquads_eq, hrem_eq, hokQ_imp, hsA, hsB, hsC, hsD⟩
  simp only [List.reverse_nil, List.nil_append, zero_add] at hquads_eq hsA hsB hsC hsD
  set chLen := findChLen272 mv
  have hchLen_ge : 2 ≤ chLen := findChLen_ge_two mv
  set chBits := chLen * 272
  set cap := 1 <<< ((chLen - 2) * 272 + 68)
  have hq_len : 2 ^ 5 ≤ quads.length := by
    rw [hquads_eq, List.length_map, List.length_ofFn]; decide
  have hpack := packQuadTree_spec chBits cap 5 quads hq_len
  rcases hp : packQuadTree chBits cap 5 quads with ⟨m0, m1, m2, m3, okCap, _⟩
  rw [hp] at hpack
  simp (config := { dsimp := false }) only [withStrictBool_eq, withStrictNat_eq]
  refine ⟨hrem_eq, fun hokAll => ?_⟩
  simp (config := { dsimp := false }) only [Bool.and_eq_true, decide_eq_true_eq] at hokAll
  rcases hokAll with ⟨⟨hokQ, hokCap⟩, hqsum_le⟩
  obtain ⟨_, hq_rows⟩ := hokQ_imp hokQ
  obtain ⟨hcap_bd, hm0, hm1, hm2, hm3⟩ := hpack.2 hokCap
  have hquad_get : ∀ t < 32,
      quads.getD t (.mk 0 0 0 0) =
        splitRow68ToQuad272Rel comb qMin
          (lookupFn (base + t)).1 (lookupFn (base + t)).2 := by
    intro t ht
    rw [hquads_eq, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_ofFn]
    simp only [ht, ↓reduceDIte, Option.map_some, Option.getD_some, hxs t ht]
  have hsplit_t : ∀ t < 32, ∀ c < 4,
      quadStreamNat c (quads.getD t (.mk 0 0 0 0)) * (2 ^ 272) ^ qMin =
        ∑ q ∈ Finset.range 368,
          lookupGaussRowPacked (lookupFn (base + t)) (4 * q + c) * (2 ^ 272) ^ q := by
    intro t ht c hcIdx
    have hrv := hrows t ht
    have hok_t := hq_rows t ht
    rw [hxs t ht] at hok_t
    rw [hquad_get t ht]
    exact (splitRow_quad_sound qMin hqMin (lookupFn (base + t)) hrv.1 hrv.2 hok_t c hcIdx).2
  have hsh_pow : ∀ s : ℕ, (s <<< (qMin * 272)) = s * (2 ^ 272) ^ qMin := by
    intro s; rw [Nat.shiftLeft_eq, mul_comm qMin 272, pow_mul]
  have hcap_eq : cap = 2 ^ ((chLen - 2) * 272 + 68) := by
    dsimp only [cap]; rw [Nat.shiftLeft_eq, one_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨qMin, chLen, hqMin, hchLen_ge, hqsum_le, rfl, rfl, rfl,
      by simp [Nat.shiftLeft_eq], fun c hcIdx => ?_⟩
    refine ⟨fun t => quadStreamNat c (quads.getD t (.mk 0 0 0 0)),
      fun t ht => hcap_eq ▸ hcap_bd t (by simpa using ht) c hcIdx,
      fun t ht => hsplit_t t ht c hcIdx, ?_⟩
    have : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega_safe
    rcases this with rfl | rfl | rfl | rfl
    · simpa [superGroupStream] using hm0
    · simpa [superGroupStream] using hm1
    · simpa [superGroupStream] using hm2
    · simpa [superGroupStream] using hm3
  · rw [hsh_pow, hsA, Finset.sum_mul]
    refine congrArg (accA + ·) (Finset.sum_congr rfl fun t ht => ?_)
    rw [← hquads_eq]; exact hsplit_t t (Finset.mem_range.mp ht) 0 (by decide)
  · rw [hsh_pow, hsB, Finset.sum_mul]
    refine congrArg (accB + ·) (Finset.sum_congr rfl fun t ht => ?_)
    rw [← hquads_eq]; exact hsplit_t t (Finset.mem_range.mp ht) 1 (by decide)
  · rw [hsh_pow, hsC, Finset.sum_mul]
    refine congrArg (accC + ·) (Finset.sum_congr rfl fun t ht => ?_)
    rw [← hquads_eq]; exact hsplit_t t (Finset.mem_range.mp ht) 2 (by decide)
  · rw [hsh_pow, hsD, Finset.sum_mul]
    refine congrArg (accD + ·) (Finset.sum_congr rfl fun t ht => ?_)
    rw [← hquads_eq]; exact hsplit_t t (Finset.mem_range.mp ht) 3 (by decide)

attribute [local irreducible] pop32ToGroup

def superTileValid (b : ℕ) (tile : SuperTile32_272) : Prop :=
  superGroupValid lookupCarrierEven (32 * b) tile.ev ∧
  superGroupValid lookupCarrierOdd (32 * b) tile.od

def dummySuperTile : SuperTile32_272 :=
  { ev := ⟨0,0,0,0,0,0,0,0⟩, od := ⟨0,0,0,0,0,0,0,0⟩ }


lemma buildSuperTiles_chunk_sound :
    ∀ (cnt bBase : ℕ) (ges gos : List (ℕ × ℕ)) (okAcc : Bool)
      (se0 se1 se2 se3 so0 so1 so2 so3 : ℕ) (acc : List SuperTile32_272)
      {α : Type}
      (k : List SuperTile32_272 → Bool → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → α),
      (∀ i < 32 * cnt, ges.getD i (0, 0) = lookupCarrierEven (32 * bBase + i)) →
      (∀ i < 32 * cnt, gos.getD i (0, 0) = lookupCarrierOdd (32 * bBase + i)) →
      (okAcc = true →
        acc.length = bBase ∧
        (∀ b < bBase, superTileValid (bBase - 1 - b) (acc.getD b dummySuperTile)) ∧
        (∀ c < 4,
          (match c with | 0 => se0 | 1 => se1 | 2 => se2 | _ => se3) =
            ∑ idx ∈ Finset.range (32 * bBase),
              ∑ q ∈ Finset.range 368,
                lookupGaussRowPacked (lookupCarrierEven idx) (4 * q + c) * (2 ^ 272) ^ q) ∧
        (∀ c < 4,
          (match c with | 0 => so0 | 1 => so1 | 2 => so2 | _ => so3) =
            ∑ idx ∈ Finset.range (32 * bBase),
              ∑ q ∈ Finset.range 368,
                lookupGaussRowPacked (lookupCarrierOdd idx) (4 * q + c) * (2 ^ 272) ^ q)) →
      ∃ tilesOut okOut nse0 nse1 nse2 nse3 nso0 nso1 nso2 nso3,
        build4SuperTilesCPS (repLimbMaskStrict 368 272 ((1 <<< 68) - 1)) cnt
          ges gos okAcc se0 se1 se2 se3 so0 so1 so2 so3 acc k =
          k tilesOut okOut nse0 nse1 nse2 nse3 nso0 nso1 nso2 nso3 ∧
        (okOut = true →
          okAcc = true ∧
          tilesOut.length = bBase + cnt ∧
          (∀ b < bBase + cnt, superTileValid (bBase + cnt - 1 - b) (tilesOut.getD b dummySuperTile)) ∧
          (∀ c < 4,
            (match c with | 0 => nse0 | 1 => nse1 | 2 => nse2 | _ => nse3) =
              ∑ idx ∈ Finset.range (32 * (bBase + cnt)),
                ∑ q ∈ Finset.range 368,
                  lookupGaussRowPacked (lookupCarrierEven idx) (4 * q + c) * (2 ^ 272) ^ q) ∧
          (∀ c < 4,
            (match c with | 0 => nso0 | 1 => nso1 | 2 => nso2 | _ => nso3) =
              ∑ idx ∈ Finset.range (32 * (bBase + cnt)),
                ∑ q ∈ Finset.range 368,
                  lookupGaussRowPacked (lookupCarrierOdd idx) (4 * q + c) * (2 ^ 272) ^ q)) := by
  obtain ⟨h511_e, h511_o, hgauss_all⟩ := lookupCarrier_certified
  have he_valid : ∀ idx, (lookupCarrierEven idx).1 ≤ 1472 ∧
      (lookupCarrierEven idx).2 < (2 ^ 68) ^ (1472 - (lookupCarrierEven idx).1) := by
    intro idx
    by_cases hlt : idx < 511
    · have hv := hgauss_all idx hlt; exact ⟨hv.2.1, hv.2.2.2.2.1⟩
    · have hge : 127 ≤ idx - 384 := by omega_safe
      have hlen : innerGaussEvenUpperCarrier68.length = 127 := innerGaussEvenUpper_len
      have hget : lookupCarrierEven idx = (0, 0) := by
        unfold lookupCarrierEven
        simp (config := { dsimp := false }) only [show ¬(idx < 128) by omega_safe, show ¬(idx < 256) by omega_safe,
          show ¬(idx < 384) by omega_safe, ↓reduceIte, List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (by omega_safe : innerGaussEvenUpperCarrier68.length ≤ idx - 384)]
        rfl
      rw [hget]; exact ⟨by decide, Nat.pow_pos (by decide)⟩
  have ho_valid : ∀ idx, (lookupCarrierOdd idx).1 ≤ 1472 ∧
      (lookupCarrierOdd idx).2 < (2 ^ 68) ^ (1472 - (lookupCarrierOdd idx).1) := by
    intro idx
    by_cases hlt : idx < 511
    · have hv := hgauss_all idx hlt; exact ⟨hv.1 ▸ hv.2.1, hv.2.2.2.2.2.1⟩
    · have hge : 127 ≤ idx - 384 := by omega_safe
      have hlen : innerGaussOddUpperCarrier68.length = 127 := innerGaussOddUpper_len
      have hget : lookupCarrierOdd idx = (0, 0) := by
        unfold lookupCarrierOdd
        simp (config := { dsimp := false }) only [show ¬(idx < 128) by omega_safe, show ¬(idx < 256) by omega_safe,
          show ¬(idx < 384) by omega_safe, ↓reduceIte, List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (by omega_safe : innerGaussOddUpperCarrier68.length ≤ idx - 384)]
        rfl
      rw [hget]; exact ⟨by decide, Nat.pow_pos (by decide)⟩
  intro cnt
  induction cnt with
  | zero =>
      intro bBase ges gos okAcc se0 se1 se2 se3 so0 so1 so2 so3 acc α k _ _ hinv
      refine ⟨acc, okAcc, se0, se1, se2, se3, so0, so1, so2, so3, rfl, fun hok => ?_⟩
      obtain ⟨h1, h2, h3, h4⟩ := hinv hok
      simpa using ⟨hok, h1, h2, h3, h4⟩
  | succ cnt ih =>
      intro bBase ges gos okAcc se0 se1 se2 se3 so0 so1 so2 so3 acc α k hges hgos hinv
      dsimp only [build4SuperTilesCPS]
      have hpE := popGroup_sound lookupCarrierEven ges (32 * bBase)
        (fun t ht => hges t (by omega_safe)) (fun t _ => he_valid (32 * bBase + t)) se0 se1 se2 se3
      have hpO := popGroup_sound lookupCarrierOdd gos (32 * bBase)
        (fun t ht => hgos t (by omega_safe)) (fun t _ => ho_valid (32 * bBase + t)) so0 so1 so2 so3
      dsimp (config := { iota := false }) only at hpE hpO
      set comb := repLimbMaskStrict 368 272 ((1 <<< 68) - 1)
      generalize pop32ToGroup comb ges se0 se1 se2 se3 = resE at hpE ⊢
      rcases resE with ⟨grpE, okE, nse0, nse1, nse2, nse3, ges'⟩
      generalize pop32ToGroup comb gos so0 so1 so2 so3 = resO at hpO ⊢
      rcases resO with ⟨grpO, okO, nso0, nso1, nso2, nso3, gos'⟩
      dsimp only at hpE hpO
      simp (config := { dsimp := false }) only [withStrictBool_eq]
      have hges' : ∀ i < 32 * cnt, ges'.getD i (0, 0) = lookupCarrierEven (32 * (bBase + 1) + i) := by
        intro i hi
        rw [hpE.1, List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD,
          hges (32 + i) (by omega_safe)]
        exact congrArg lookupCarrierEven (by ring)
      have hgos' : ∀ i < 32 * cnt, gos'.getD i (0, 0) = lookupCarrierOdd (32 * (bBase + 1) + i) := by
        intro i hi
        rw [hpO.1, List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD,
          hgos (32 + i) (by omega_safe)]
        exact congrArg lookupCarrierOdd (by ring)
      have hnext_inv : (okAcc && okE && okO) = true →
          ({ ev := grpE, od := grpO } :: acc).length = bBase + 1 ∧
          (∀ b < bBase + 1, superTileValid (bBase + 1 - 1 - b)
            (({ ev := grpE, od := grpO } :: acc).getD b dummySuperTile)) ∧
          (∀ c < 4,
            (match c with | 0 => nse0 | 1 => nse1 | 2 => nse2 | _ => nse3) =
              ∑ idx ∈ Finset.range (32 * (bBase + 1)),
                ∑ q ∈ Finset.range 368,
                  lookupGaussRowPacked (lookupCarrierEven idx) (4 * q + c) * (2 ^ 272) ^ q) ∧
          (∀ c < 4,
            (match c with | 0 => nso0 | 1 => nso1 | 2 => nso2 | _ => nso3) =
              ∑ idx ∈ Finset.range (32 * (bBase + 1)),
                ∑ q ∈ Finset.range 368,
                  lookupGaussRowPacked (lookupCarrierOdd idx) (4 * q + c) * (2 ^ 272) ^ q) := by
        intro hok3
        simp only [Bool.and_eq_true] at hok3
        rcases hok3 with ⟨⟨hokA, hokE⟩, hokO⟩
        obtain ⟨hlenA, htilesA, hseA, hsoA⟩ := hinv hokA
        obtain ⟨hgE, hnse0, hnse1, hnse2, hnse3⟩ := hpE.2 hokE
        obtain ⟨hgO, hnso0, hnso1, hnso2, hnso3⟩ := hpO.2 hokO
        refine ⟨by simp [hlenA], fun b hb => ?_, fun c hc => ?_, fun c hc => ?_⟩
        · rcases b with _ | b
          · simp [superTileValid, hgE, hgO]
          · simp only [List.getD_cons_succ]
            have h := htilesA b (by omega_safe)
            have hidx : bBase + 1 - 1 - (b + 1) = bBase - 1 - b := by omega_safe
            rwa [hidx]
        · have hsplit : 32 * (bBase + 1) = 32 * bBase + 32 := by ring
          rw [hsplit, Finset.sum_range_add]
          have : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega_safe
          rcases this with rfl | rfl | rfl | rfl
          · show nse0 = _; rw [hnse0]; exact congrArg (· + _) (hseA 0 (by decide))
          · show nse1 = _; rw [hnse1]; exact congrArg (· + _) (hseA 1 (by decide))
          · show nse2 = _; rw [hnse2]; exact congrArg (· + _) (hseA 2 (by decide))
          · show nse3 = _; rw [hnse3]; exact congrArg (· + _) (hseA 3 (by decide))
        · have hsplit : 32 * (bBase + 1) = 32 * bBase + 32 := by ring
          rw [hsplit, Finset.sum_range_add]
          have : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega_safe
          rcases this with rfl | rfl | rfl | rfl
          · show nso0 = _; rw [hnso0]; exact congrArg (· + _) (hsoA 0 (by decide))
          · show nso1 = _; rw [hnso1]; exact congrArg (· + _) (hsoA 1 (by decide))
          · show nso2 = _; rw [hnso2]; exact congrArg (· + _) (hsoA 2 (by decide))
          · show nso3 = _; rw [hnso3]; exact congrArg (· + _) (hsoA 3 (by decide))
      obtain ⟨tilesOut, okOut, o0, o1, o2, o3, p0, p1, p2, p3, heq, hout⟩ :=
        ih (bBase + 1) ges' gos' (okAcc && okE && okO)
          nse0 nse1 nse2 nse3 nso0 nso1 nso2 nso3
          ({ ev := grpE, od := grpO } :: acc) k hges' hgos' hnext_inv
      refine ⟨tilesOut, okOut, o0, o1, o2, o3, p0, p1, p2, p3, heq, fun hokOut => ?_⟩
      obtain ⟨hok3, hlenO, htilesO, hseO, hsoO⟩ := hout hokOut
      simp only [Bool.and_eq_true] at hok3
      have hadd : bBase + 1 + cnt = bBase + (cnt + 1) := by omega_safe
      rw [hadd] at hlenO htilesO hseO hsoO
      exact ⟨hok3.1.1, hlenO, htilesO, hseO, hsoO⟩


end

end TruthMines.RealGrothendieckConstant
