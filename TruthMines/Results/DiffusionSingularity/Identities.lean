module

public import TruthMines.Results.DiffusionSingularity.Calculus

@[expose] public noncomputable section

namespace TruthMines.Results.DiffusionSingularity

open Form

/-- Required field for the constant normalized profile. -/
def base (d : ℝ) : R := a * (1 + C d*c - C d*(1+a)*b)
def drift (d : ℝ) : R := 0 - gap + C d*z*(c - C 2*(1+a)*b)
def loss (d : ℝ) : R := (1-a)*(1 + C d*c - C d*a*b)

lemma for_const (k d : ℝ) : (K k).residual d = C k*base d := by
  simp only [residual, time, lap, slope, der_sub, der_mul, der_K, der_A, val_add,
    val_mul, val_sub, val_K, val_A, c_zero, zero_mul, zero_add, base]
  ring

lemma for_Z (d : ℝ) : Z.residual d = z*base d + drift d := by
  simp only [residual, time, lap, slope, der_sub, der_mul, der_K, der_A, der_Z, der_SZ,
    val_add, val_mul, val_sub, val_K, val_A, val_Z, c_zero, c_one, zero_mul, zero_add,
    base, drift, gap]
  ext i
  simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.zero_apply, Pi.one_apply, c_apply]
  ring

lemma for_V (d : ℝ) : V.residual d = 0 - v*loss d := by
  simp only [residual, time, lap, slope, der_sub, der_mul, der_A, der_V, der_SV, val_add,
    val_mul, val_sub, val_K, val_A, val_V, c_zero, zero_mul, zero_add, loss]
  ring

lemma for_W (d : ℝ) : W.residual d = 0 := by
  simp only [residual, time, lap, slope, der_sub, der_mul, der_A, der_W, der_SW, val_add,
    val_mul, val_sub, val_K, val_A, val_W, c_zero, zero_mul, zero_add]
  ring

/-- The desired sum and diffusivity-weighted sum. They come from the
second space derivative and the time derivative of D^(1-α)(1-2Z). -/
def total : Form :=
  (K 1 - V*(K 1-Z))*(K 1-A+K 2*A*Z) -
    A*((K 1-Z)*(K 2-V*(K 1-Z)))*(K 1-A+K 2*(K 1+A)*Z) + K 8*W

def weighted : Form := K 1 + A - K 2*A*Z + K 8*W

lemma total_val : total.val = c*(1-a+C 2*a*z)-a*b*(1-a+C 2*(1+a)*z) + C 8*w := rfl
lemma weighted_val : weighted.val = 1+a-C 2*a*z+C 8*w := rfl

/-- This compatibility identity holds even with the three coordinates
independent. In particular it costs no degree to impose conservation. -/
theorem compatibility : total.time = weighted.lap := by
  simp only [total, weighted, time, lap, slope, der_mul, der_add, der_sub, der_K, der_A, der_Z, der_SZ, der_V, der_SV, der_W, der_SW,
    val_add, val_mul, val_sub, val_K, val_A, val_Z, val_V, val_W, c_zero, c_one,
    zero_add, add_zero, zero_mul, mul_zero, mul_one, sub_zero, zero_sub]
  ext i
  simp only [c, b, h, gap, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.one_apply, Pi.neg_apply, c_apply]
  ring

end TruthMines.Results.DiffusionSingularity
