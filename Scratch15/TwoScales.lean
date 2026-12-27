module

public import Scratch15.HeightMass

/-! Two probes use exactly the same finite Selmer group. The ratio detects
the rank even if the orders of the Sha kernels are not known to be bounded. -/
@[expose] public section

set_option autoImplicit false
noncomputable section

open Filter Topology Set
open TruthMines.Core.NumberTheory.EllipticArithmetic Selmer
open TruthMines.Results.BirchSwinnertonDyer
open scoped Classical

namespace Projection.Thermal

variable (F : IntermediateField ℚ ℂ) [NumberField F]
  (W : WeierstrassCurve F) [W.IsElliptic]
  {M : ℂ → ℂ} {m : ℕ}

def probe (M : ℂ → ℂ) (k : ℝ) (d : ℕ) : ℂ :=
  heightMass F W k d * M (1+u k d)

def test (M : ℂ → ℂ) (k : ℝ) : Prop :=
  Tendsto (probe F W M k ∘ Nat.factorial) atTop (𝓝 (omega F W:ℂ))

def reference (M : ℂ → ℂ) (m : ℕ) (k : ℝ) (d : ℕ) : ℂ :=
  ((theta W (k*d)/(k*d)^Module.finrank ℤ W.toAffine.Point : ℝ) : ℂ)^2 *
    Count.normed M m (1+u k d)

theorem normed_at {k : ℝ} (hk : 0 < k) (hm : MeromorphicAt M 1)
    (ho : meromorphicOrderAt M 1 = (m:ℤ)) :
    Tendsto (fun n : ℕ => Count.normed M m (1+u k n.factorial))
      atTop (𝓝 (meromorphicTrailingCoeffAt M 1)) :=
  (Count.normed_limit hm ho).comp (Germ.path.comp (u_zero hk))

theorem reference_limit {k : ℝ} (hk : 0 < k) (hm : MeromorphicAt M 1)
    (ho : meromorphicOrderAt M 1 = (m:ℤ)) :
    Tendsto (reference F W M m k ∘ Nat.factorial) atTop
      (𝓝 ((((tor F W:ℝ) / Real.sqrt (mordellWeilRegulator W) : ℝ):ℂ)^2 *
        meromorphicTrailingCoeffAt M 1)) :=
  ((Complex.continuous_ofReal.continuousAt.tendsto.comp
    ((theta_limit W).comp (level_top.const_mul_atTop hk))).pow 2).mul (normed_at hk hm ho)

theorem cross_aux (x y a b t d : ℂ) (m r : ℕ) :
    (x/d^r)^2*(a/(d⁻¹)^m) * (t*y^2*b) * (4:ℂ)^m =
    (y/(2*d)^r)^2*(b/((4*d)⁻¹)^m) * (t*x^2*a) * (4:ℂ)^r := by
  have hp : ((2:ℂ)^r)^2 = 4^r := by
    rw [← pow_mul,mul_comm,pow_mul];norm_num
  rw [div_pow,div_pow,mul_pow,mul_pow, hp]
  simp only [inv_pow, div_inv_eq_mul, mul_pow]
  field_simp

theorem cross (M : ℂ → ℂ) (m d : ℕ) :
    reference F W M m 1 d * probe F W M 2 d * 4^m =
      reference F W M m 2 d * probe F W M 1 d * 4^Module.finrank ℤ W.toAffine.Point := by
  let a := M (1+u 1 d)
  let b := M (1+u 2 d)
  let t := (torLevel F W d:ℂ) / Nat.card (pointSelmerN F W d)
  have h := cross_aux (theta W (1*d)) (theta W (2*d)) a b t d m
    (Module.finrank ℤ W.toAffine.Point)
  simp only [a,b,t,probe,reference,Count.normed,Pi.div_apply,Pi.pow_apply,add_sub_cancel_left,
    heightMass,u] at h ⊢
  push_cast at h ⊢
  norm_num at h ⊢
  convert h using 1 <;> ring

theorem rank_of_tests (hm : MeromorphicAt M 1) (ho : meromorphicOrderAt M 1 = (m:ℤ))
    (h1 : test F W M 1) (h2 : test F W M 2) :
    m = Module.finrank ℤ W.toAffine.Point := by
  have hc := hm.meromorphicTrailingCoeffAt_ne_zero (by rw [ho]; exact WithTop.coe_ne_top)
  have he := tendsto_nhds_unique_of_eventuallyEq
    (((reference_limit F W zero_lt_one hm ho).mul h2).mul_const ((4:ℂ)^m))
    (((reference_limit F W (show (0:ℝ) < 2 by norm_num) hm ho).mul h1).mul_const
      ((4:ℂ)^Module.finrank ℤ W.toAffine.Point))
    (Eventually.of_forall (fun n => cross F W M m (Nat.factorial n)))
  have ht := tor_pos F W
  have hr := mordellWeilRegulator_pos W
  have hw := omega_pos F W
  rw [mul_right_comm _ (omega F W:ℂ),mul_right_comm _ (omega F W:ℂ)] at he
  have h4 := mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2
    (Complex.ofReal_ne_zero.mpr (by positivity))) hc)
      (mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr hw.ne') he)
  apply (pow_right_strictMono₀ (by norm_num : (1:ℝ) < 4)).injective
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_pow,Complex.ofReal_ofNat] using h4

end Projection.Thermal
