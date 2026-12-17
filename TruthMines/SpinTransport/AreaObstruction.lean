import TruthMines.SpinTransport.AreaScales
import TruthMines.SpinTransport.Doubling

/-!
# The two simultaneous fluctuation bounds are impossible

The current overlaps the test by order b^30. With quiet short ramps and
a sufficiently slow large probe the dyadic pairing estimate would give
less than half that value. Here y controls the trade between the two
hypotheses and will be chosen only after passing to the signed moment.
-/

open Matrix Real
noncomputable section
namespace TruthMines.SpinTransport

def SlowProbe (n p m r h : ℕ) (b y : ℝ) :=
  ∀ j ≤ 10*r+2*h, size (step (generator n) (2^j) (probe n p m)) ≤
    2 * gain r * y * b^7 * √((2:ℝ)^j)

namespace AreaScale
variable {n p m l r h : ℕ} {b y : ℝ} (S : AreaScale n p m l r h b y)

include S

private lemma hit_test :
    b^30/2 ≤ pair (rate (generator n) (probe n p m)) (test n p m l) := by
  have hn := S.right
  refine le_trans ?_ (overlap (by omega) S.mpos S.ordered)
  rw [S.short, S.wide]
  have hb := S.one
  have he : b^16 ≤ b^28 := pow_le_pow_right₀ hb (by norm_num)
  have he' : 6*b^28 ≤ b^30 := by
    have hc : 6 ≤ b^2 :=
      (by linarith [S.big] : (6:ℝ) ≤ b).trans (le_self_pow₀ hb (by norm_num))
    exact (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ b^28)).trans_eq (by ring)
  linarith only [he, he']

private lemma initial {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    size (rate (generator n) (probe n p m)) * size (step (generator n) t (test n p m l)) ≤
      560 * gain r * b^29 := by
  have hb := S.one
  have hn := S.right
  have hl := S.lbig
  have hh : √((3*m:ℕ):ℝ) ≤ 2*b^7 := by
    apply sqrt_le_iff.mpr
    rw [Nat.cast_mul, S.wide, Nat.cast_ofNat]
    exact ⟨by positivity, by nlinarith [show 0 ≤ b^14 by positivity]⟩
  have hp : size (rate (generator n) (probe n p m)) ≤ 8*b^7 :=
    (box_rate_size Axis.z (by omega : p+3*m+3*m < n)).trans
      ((mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring))
  have ht' : t ≤ l := ht.2.le.trans (by exact_mod_cast (show 1 ≤ l by omega))
  have hq := S.step_small ht.1 ht' le_rfl (scale_short (by omega) S.ordered S.large S.short ht)
  have hq' : size (step (generator n) t (test n p m l)) ≤ 70*b^20 := by
    refine hq.trans ?_
    have he := mul_le_mul (pow_le_pow_right₀ hb (by norm_num : 16 ≤ 20)) ht.2.le ht.1.le
      (by positivity)
    linarith only [he]
  refine (mul_le_mul hp hq' (size_nn _) (by positivity)).trans ?_
  have hg : 1 ≤ gain r := by linarith [gain_large S.large]
  calc
    _ = 560 * 1 * b^27 := by ring
    _ ≤ _ := by gcongr; norm_num

private lemma endpoint (hs : SlowProbe n p m r h b y) :
    size (step (generator n) (2^(10*r+2*h)) (probe n p m)) * size (test n p m l) ≤
      8 * gain r * b^29 * 2^(10*r+2*h) := by
  have hb := S.one
  have hy := S.yone
  have hg : 0 ≤ gain r := by linarith [gain_large S.large]
  have hn := S.right
  have ho := S.ordered
  have hq : size (test n p m l) ≤ 4*b^27 := by
    refine (test_size S.mpos (by omega)).trans_eq ?_
    rw [S.wide, S.short, show b^14*b^8 = (b^11)^2 by ring, sqrt_sq (by positivity)]
    ring
  refine (mul_le_mul (hs _ le_rfl) hq (size_nn _) (by positivity)).trans_eq ?_
  rw [S.last_time, sqrt_sq (by positivity)]
  ring

theorem impossible (hq : ShortRamps n p m l r b y) (hs : SlowProbe n p m r h b y) : False := by
  have hb := S.one
  have hy := S.yone
  have hg : 0 ≤ gain r := by linarith [gain_large S.large]
  have hu : pair (rate (generator n) (probe n p m)) (test n p m l) ≤
      8*gain r*b^29 + (560*gain r*b^29 + ((10*r+2*h:ℕ):ℝ)*(140*gain r*b^29)) := by
    refine dyadic_bound (generator_adj n) _ _ (fun t ht => S.initial ht) ?_ (S.endpoint hs)
    intro j hj
    have hh := S.step_all hq hj.le
    refine (mul_le_mul_of_nonneg_right (hs j hj.le) (size_nn _)).trans ?_
    calc
      _ = (2 * gain r * b^7 * √((2:ℝ)^j)) *
          (size (step (generator n) (2^j) (test n p m l)) * y) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hh (by positivity :
          0 ≤ 2 * gain r * b^7 * √((2:ℝ)^j))).trans_eq (by
            rw [mul_mul_mul_comm, ← pow_two, Real.sq_sqrt (by positivity)]
            ring)
  have h₁ := S.hit_test.trans hu
  have hr : (100:ℝ) ≤ r := by exact_mod_cast S.large
  have h₂ : ((10*r+2*h:ℕ):ℝ) ≤ 11*r := by
    have ht := S.half
    exact_mod_cast (show 10*r+2*h ≤ 11*r by omega)
  have h₃ : 2*(8*gain r + (560*gain r + ((10*r+2*h:ℕ):ℝ)*(140*gain r))) < b := by
    linarith only [gain_mul S.large S.base, mul_le_mul_of_nonneg_right h₂ hg,
      mul_le_mul_of_nonneg_right hr hg, gain_large S.large]
  linarith only [h₁, mul_lt_mul_of_pos_right h₃ (by positivity : 0 < b^29)]

end AreaScale
end TruthMines.SpinTransport
