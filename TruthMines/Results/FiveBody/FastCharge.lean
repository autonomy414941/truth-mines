module

public import TruthMines.Results.FiveBody.FastPass
public import TruthMines.Results.FiveBody.Traversal

/-!
# Charging weak work to a single incoming slab

The work density can be restricted to any subset of the visit, such
as the intersection with the terminal binary energy interval. The
right-hand side only requires payment where the size is decreasing.
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

open Real

variable {a b L w ρ v C : ℝ} {y p : ℝ → Space} {p₀ : Space}

def incomingWeight (p : Space) (l : ℝ) : ℝ := 1 / (1 + (1 + ‖p‖)*l)^3

lemma fast_weight {P : Space} {l : ℝ} (hw : 1 ≤ w) (hL : 1 ≤ w*L)
    (hp : ‖P‖ ≤ 2*w) (hl : 0 ≤ l) (hu : l ≤ 3*L) :
    1/(10*w*L)^3 ≤ incomingWeight P l := by
  have hw' : 0 < w := by linarith
  have hl' : 0 ≤ L := by linarith
  apply one_div_le_one_div_of_le (by positivity)
  have he : (1 + ‖P‖)*l ≤ (3*w)*(3*L) := by gcongr; linarith
  gcongr
  linarith

lemma work_density_bound {P Y : Space} (hρ : 0 < ρ) (hv : 0 < v) (hp : ‖P‖ ≤ 2*w) :
    ‖ρ • P‖/‖Y‖^4/v^6 ≤ (2*ρ*w/v^6) * (1/‖Y‖^4) := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hρ]
  calc
    _ ≤ ρ*(2*w)/‖Y‖^4/v^6 := by gcongr
    _ = _ := by ring

lemma fast_work {f : ℝ → ENNReal} (hab : a ≤ b) (hw : 0 < w) (hρ : 0 < ρ)
    (hL : 0 < L) (hv : 0 < v) (_hC : 0 < C) (hwv : w ≤ C*v) (h₀ : ‖p₀‖ = w)
    (hy : ∀ t ∈ Icc a b, HasDerivAt y (ρ • p t) t)
    (hg : ∀ t ∈ Icc a b, L/(4*w) ≤ ‖y t‖)
    (hp : ∀ t ∈ Icc a b, ‖p t - p₀‖ ≤ w/2)
    (hf : ∀ t ∈ Icc a b, f t ≤ ENNReal.ofReal (‖ρ • p t‖/‖y t‖^4/v^6)) :
    (∫⁻ t in Icc a b, f t) ≤ ENNReal.ofReal (512000*π*C^6 * (1/(10*w*L)^3)) := by
  let G (t : ℝ) := (2*ρ*w/v^6)*(1/‖y t‖^4)
  have hc : ContinuousOn (fun t => ‖y t‖) (Icc a b) :=
    fun t ht => (hy t ht).continuousAt.norm.continuousWithinAt
  have hG : ContinuousOn G (Icc a b) := continuousOn_const.mul
    (continuousOn_const.div (hc.pow 4) (fun t ht =>
      pow_ne_zero _ (lt_of_lt_of_le (by positivity) (hg t ht)).ne'))
  refine le_trans (b := ∫⁻ t in Icc a b, ENNReal.ofReal (G t))
    (setLIntegral_mono' measurableSet_Icc (fun t ht => (hf t ht).trans (ENNReal.ofReal_le_ofReal
      (work_density_bound hρ hv (fast_momentum h₀ (hp t ht)).2)))) ?_
  rw [← ofReal_interval hab hG (fun _ _ => by unfold G; positivity)]
  apply ENNReal.ofReal_le_ofReal
  unfold G
  rw [intervalIntegral.integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (segment_work hab hw hρ hL h₀ hy hg hp)
    (show 0 ≤ 2*ρ*w/v^6 by positivity)).trans ?_
  field_simp
  have h := pow_le_pow_left₀ hw.le hwv 6
  rw [mul_pow] at h
  nlinarith only [h]

theorem fast_charge {S d l : ℝ → ℝ} {f g : ℝ → ENNReal} {c : ℝ}
    (hc : c ∈ Icc a b) (hw : 1 ≤ w) (hρ : 0 < ρ) (hL : 0 < L) (hK : 1 ≤ w*L)
    (hv : 0 < v) (_hC : 0 < C) (hwv : w ≤ C*v) (h₀ : ‖p₀‖ = w)
    (hy : ∀ t ∈ Icc a b, HasDerivAt y (ρ • p t) t)
    (hg : ∀ t ∈ Icc a b, L/(4*w) ≤ ‖y t‖)
    (hp : ∀ t ∈ Icc a b, ‖p t - p₀‖ ≤ w/2)
    (hl : ∀ t ∈ Icc a b, 0 ≤ l t ∧ l t ≤ 3*L)
    (hs : ∀ t ∈ Icc a b, HasDerivAt S (d t) t)
    (hd : ContinuousOn d (Icc a b)) (ha : S a = 2) (hsc : S c ≤ 1)
    (hwork : ∀ t ∈ Icc a b, f t ≤ ENNReal.ofReal (‖ρ • p t‖/‖y t‖^4/v^6))
    (hin : ∀ t ∈ Icc a b, 1 ≤ S t → d t < 0 →
      ENNReal.ofReal (incomingWeight (p t) (l t) * (-d t)) ≤ g t) :
    (∫⁻ t in Icc a b, f t) ≤ ENNReal.ofReal (512000*π*C^6) * ∫⁻ t in Icc a b, g t := by
  have hw' : 0 < w := by linarith
  refine (fast_work (hc.1.trans hc.2) hw' hρ hL hv _hC hwv h₀ hy hg hp hwork).trans ?_
  rw [ENNReal.ofReal_mul (by positivity)]
  apply mul_le_mul_right
  apply unit_slab_cost (by positivity) g hc hs hd ha hsc
  intro t ht hs' hd'
  exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (fast_weight hw hK (fast_momentum h₀ (hp t ht)).2 (hl t ht).1 (hl t ht).2)
      (neg_nonneg.mpr hd'.le))).trans (hin t ht hs' hd')

end TruthMines.FiveBody
