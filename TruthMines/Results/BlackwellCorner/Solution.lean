module

public import TruthMines.Results.BlackwellCorner.Statement
import TruthMines.Results.BlackwellCorner.Balance

/-!
# A uniform gain of order d to the power 3/2

For x = √d choose m = ⌈1/x⌉ poles. All bounds below concern operational
rates of actual feedback codes. The coefficient is expressed in nats.
-/

noncomputable section

namespace TruthMines.Results.BlackwellCorner

open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel.Corner Finset Filter Real TruthMines.BMC TruthMines.BMC.Corner TruthMines.BMC.Corner.Pairs
open scoped Classical

private def coefficient (x : ℝ) :=
  1 / (4 * (2+3*x) * (1+x)^3) - (2*negMulLog x + x)/8

private theorem product_gain {x m q p : ℝ} (hx : 0 < x)
    (hp : 0 < p) (hT : 1+p/4 ≤ 1+x)
    (h₁ : x^2/(1+x) ≤ p) (h₂ : x/(2+3*x) ≤ q) (h₃ : 1/(1+x) ≤ m/(m+1)) :
    (1+p/4)*(x^2*x*(1 / (4 * (2+3*x) * (1+x)^3))) ≤ p/4*q*(m/(m+1)) := by
  calc
    _ ≤ (1+x)*(x^2*x*(1 / (4 * (2+3*x) * (1+x)^3))) :=
      mul_le_mul_of_nonneg_right hT (by positivity)
    _ = x^2/(1+x)/4*(x/(2+3*x))*(1/(1+x)) := by field_simp
    _ ≤ _ := mul_le_mul (mul_le_mul (by linarith : x^2/(1+x)/4 ≤ p/4) h₂
      (by positivity) (by positivity)) h₃ (by positivity) (by
        have hq : 0 < q := lt_of_lt_of_le (by positivity) h₂
        positivity)

private theorem normalize {x m q p : ℝ} (hx : 0 < x) (hx' : x < 1)
    (hp : 0 < p) (hp' : p ≤ x^2)
    (hg : (1+p/4)*(x^2*x*(1 / (4 * (2+3*x) * (1+x)^3))) ≤ p/4*q*(m/(m+1)))
    (hs : binEntropy (x^2)/2 + p/4*q*(m/(m+1)) ≤ sent p m) :
    (1+p/4)*(binEntropy (x^2)/2 + x^2*x*coefficient x) ≤ sent p m := by
  have hh := entropy_small hx hx'
  have hn := binEntropy_nonneg (sq_nonneg x) (show x^2 ≤ 1 by nlinarith)
  have he := mul_le_mul hp' hh hn (sq_nonneg x)
  have h₀ : 0 ≤ p * (x^2 * (x * (2*negMulLog x + x))) :=
    mul_nonneg hp.le (mul_nonneg (sq_nonneg x) (hn.trans hh))
  unfold coefficient
  linarith

private theorem at_square {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1/8) :
    Rates (binEntropy (x^2)/2 + x^2*x*coefficient x) ((1-x^2)*log 2) 1 := by
  let n := ⌈1/x⌉₊
  let m := (n : ℝ)
  let q := 1/(2*m+1)
  let p := x^2/(1+q/4)
  have hn : 0 < n := Nat.ceil_pos.mpr (by positivity)
  have hm : 0 < m := Nat.cast_pos.mpr hn
  have hq : 0 < q := by unfold q; positivity
  have hp : 0 < p := by unfold p; positivity
  have hab : 1 ≤ m*x := (div_le_iff₀ hx).mp (Nat.le_ceil _)
  have hba : m*x < 1+x := by
    have hh : m < 1/x + 1 := Nat.ceil_lt_add_one (by positivity)
    have hc := mul_lt_mul_of_pos_right hh hx
    rwa [add_mul,div_mul_cancel₀ _ hx.ne',one_mul] at hc
  have hqu : q ≤ x := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hq' : x/(2+3*x) ≤ q := by
    unfold q
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hpm : x^2 = p*(1+q/4) := (div_mul_cancel₀ _ (by positivity)).symm
  have hpu : p ≤ x^2 := by nlinarith
  have hpx : x^2/(1+x) ≤ p := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  have hml : 1/(1+x) ≤ m/(m+1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hh : 1 ≤ (m+1)^2*p := by
    unfold p
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    have he := pow_le_pow_left₀ (show 0 ≤ 1+x by positivity)
      (show 1+x ≤ (m+1)*x by linarith) 2
    nlinarith
  have hd : x^2 < 1 := by nlinarith
  have hroom : (m+2) * 2 * p < 1 := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hpu (by positivity))
    nlinarith [mul_lt_mul_of_pos_right hba hx]
  have hc := strategy hp (hpu.trans_lt hd) hn hroom
  have hf := normalize hx (by linarith) hp hpu
    (product_gain hx hp (by nlinarith) hpx hq' hml) (extra_forward hp hd hm rfl hpm hh)
  have hr := extra_reverse hp (sq_pos_of_pos hx) rfl hm hpm
  have ht : 0 < 1+p/4 := by positivity
  have hv := (hc.mono hf hr le_rfl).scale (inv_pos.mpr ht)
  rw [inv_mul_cancel_left₀ ht.ne',inv_mul_cancel_left₀ ht.ne',inv_mul_cancel₀ ht.ne'] at hv
  exact hv

/-- At reverse rate 1−d in bits, a coefficient arbitrarily close to
1/8 in nats (1/(8 log 2) in bits) is achievable for all small d. -/
public theorem corner_lower : Claim.corner_lower := by
  intro c hc
  have he : ContinuousAt coefficient 0 := by unfold coefficient; fun_prop (disch := norm_num)
  have h₀ : c < coefficient 0 := by norm_num [coefficient]; linarith
  obtain ⟨η,hη,h⟩ := Metric.eventually_nhds_iff.mp (he.eventually (lt_mem_nhds h₀))
  refine ⟨(min η (1/8))^2,by positivity,?_⟩
  intro d hd hd'
  have hs := sqrt_pos.2 hd
  have hh := (sqrt_lt hd.le (by positivity : 0 ≤ min η (1/8))).2 hd'
  have hk := h (show dist (√d) 0 < η by
    rw [Real.dist_eq,sub_zero,abs_of_pos hs]; exact hh.trans_le (min_le_left _ _))
  have hr := at_square hs (hh.le.trans (min_le_right _ _))
  rw [sq_sqrt hd.le] at hr
  apply hr.mono _ le_rfl le_rfl
  linarith [mul_lt_mul_of_pos_left hk (mul_pos hd hs)]

end TruthMines.Results.BlackwellCorner
