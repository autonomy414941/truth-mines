module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonSpinFloor

/-!
# A finite upper bound for a restored Wilson face

Only absolute bounds on nontrivial deleted moments enter. The exterior
may be frustrated. The bound includes both terminal spins and the full
uniform error of the character expansion.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.DeletedSpin

open SU2WilsonBessel

def Positive (P : Probe) : Prop := ∀ f : Functions, (∀ g, 0 ≤ f g) → 0 ≤ P f

variable {b c : ℝ} {P : Probe}

theorem Positive.mass (hp : Positive P) : 0 ≤ P (character 0) := by
  rw [character_zero]
  exact hp 1 (fun _ => zero_le_one)

private def shortKernel (b : ℝ) (n : ℕ) : Functions :=
  ∑ j ∈ Finset.range n, coeff b j • character j

private theorem shortKernel_apply (hb : 0 ≤ b) (n : ℕ) (g : SUN 2) :
    shortKernel b n g =
      ∑ j ∈ Finset.range n,
        ((j+1 : ℕ) : ℝ) * wilsonNormalizedCoeff j b * spinCharacter j g := by
  simp only [shortKernel,ContinuousMap.sum_apply,ContinuousMap.smul_apply,character_apply,
    smul_eq_mul,coeff,wilsonNormalizedCoeff_eq_normalizedRatio _ hb]

theorem short_bound (hp : Positive P) (hb : 0 ≤ b) (hc : |c| ≤ 1) {n : ℕ}
    (hn : 2*b ≤ ((n+1 : ℕ) : ℝ)) :
    restore P b c ≤ (∑ j ∈ Finset.range n, term P b c j) +
      4 * wilsonSpinMajorant b n * P (character 0) := by
  let Z := wilsonNormalizedKernelContinuous b
  let W := shortKernel b n
  have he : P (shift c * W) = ∑ j ∈ Finset.range n, term P b c j := by
    simp only [W,shortKernel,Finset.mul_sum,mul_smul_comm,map_sum,map_smul,
      smul_eq_mul,term]
  have hk := hp ((4 * wilsonSpinMajorant b n) • character 0 - shift c * (Z-W)) (by
    intro g
    have hu : |shift c g| ≤ 2 := by
      change |halfTrace g - c| ≤ 2
      linarith only [abs_sub (halfTrace g) c,half_bound g,hc]
    have hv : |Z g - W g| ≤ 2 * wilsonSpinMajorant b n := by
      rw [show W g = _ from shortKernel_apply hb n g]
      change |(wilsonCharacterCoeff 0 b)⁻¹ * wilsonPlaquetteKernel b g - _| ≤ _
      rw [← div_eq_inv_mul]
      exact wilsonNormalizedCharacterExpansion_tail_bound hb n hn g
    have h := mul_le_mul hu hv (abs_nonneg _) (by norm_num)
    simp only [ContinuousMap.sub_apply,ContinuousMap.mul_apply,ContinuousMap.smul_apply,
      smul_eq_mul,character_zero,ContinuousMap.one_apply,mul_one]
    rw [← abs_mul] at h
    linarith only [h,le_abs_self (shift c g*(Z g-W g))])
  rw [map_sub,map_smul,smul_eq_mul,mul_sub,map_sub,he] at hk
  change P (shift c * Z) ≤ _
  linarith only [hk]

def innerWeight (b c : ℝ) (j : ℕ) :=
  (coeff b j + coeff b (j+2)) / 2 - c * coeff b (j+1)

def outerWeight (b c : ℝ) (k : ℕ) :=
  coeff b k / 2 - c * coeff b (k+1)

theorem collect (P : Probe) (b c : ℝ) (k : ℕ) :
    (∑ j ∈ Finset.range (k+2), term P b c j) =
      (normalizedRatio 1 b - c) * P (character 0) +
      (∑ j ∈ Finset.range k, innerWeight b c j * P (character (j+1))) +
      outerWeight b c k * P (character (k+1)) +
      coeff b (k+1) / 2 * P (character (k+2)) := by
  induction k with
  | zero =>
    rw [Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_zero,
      term_zero,term_succ _ _ _ 0]
    simp only [outerWeight, coeff_zero, coeff_one, Nat.zero_add]
    ring
  | succ k ih =>
    rw [Finset.sum_range_succ _ (k+2), ih, Finset.sum_range_succ _ k,term_succ _ _ _ (k+1)]
    unfold innerWeight outerWeight
    ring

def momentCap (b : ℝ) (j : ℕ) := ((j+1 : ℕ) : ℝ) * (normalizedRatio j (5*b))^4

def score (b c : ℝ) (k : ℕ) :=
  normalizedRatio 1 b - c +
    (∑ j ∈ Finset.range k, |innerWeight b c j| * momentCap b (j+1)) +
    |outerWeight b c k| * momentCap b (k+1) +
    coeff b (k+1) / 2 * momentCap b (k+2) + 4 * wilsonSpinMajorant b (k+2)

theorem restored_upper (hp : Positive P) (hb : 0 ≤ b) (hc : |c| ≤ 1)
    {k : ℕ} (hn : 2*b ≤ ((k+2+1 : ℕ) : ℝ)) (hs : score b c k ≤ 0)
    (hP : ∀ j, |P (character j)| ≤ momentCap b j * P (character 0)) :
    restore P b c ≤ 0 := by
  have hw (w : ℝ) (j : ℕ) :
      w * P (character j) ≤ |w| * momentCap b j * P (character 0) := by
    apply (le_abs_self _).trans
    rw [abs_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hP j) (abs_nonneg _)
  apply (short_bound hp hb hc hn).trans
  rw [collect]
  have hr := mul_nonpos_of_nonpos_of_nonneg hs hp.mass
  have ht := hw (coeff b (k+1) / 2) (k+2)
  rw [abs_of_nonneg (div_nonneg (coeff_nonneg hb _) (by norm_num))] at ht
  have hi := Finset.sum_le_sum (s := Finset.range k) fun j _ => hw (innerWeight b c j) (j+1)
  unfold score at hr
  rw [add_mul,add_mul,add_mul,add_mul,Finset.sum_mul] at hr
  linarith only [hi,hw (outerWeight b c k) (k+1),ht,hr]

end TruthMines.Core.MeasureTheory.GaugeTheory.DeletedSpin
