module

public import TruthMines.Results.NullFaceAttachment.Reflection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Size and nondegeneracy of the original metric without a chart derivative bound -/

@[expose] public noncomputable section

open Set Metric Filter MeasureTheory Function
open scoped ContDiff Topology
open TruthMines.Results.WeakNullPatchEnergy

namespace TruthMines.Results.NullFaceAttachment

open Chart Optical
attribute [local instance] Chart.formSpace Chart.formGroup

variable {g : Optical} {Y : Chart} {m : Event → Form} {p : Event}

namespace OpticalBounds

variable {C : ℝ} (h : OpticalBounds g C)
include h

lemma gamma_norm (hc : 0 < C) (hp : p ∈ interiorBox) : ‖g.γ p‖ ≤ 3*C := by
  apply from_diagonal hc.le (h.symm p hp)
  intro x
  have hn := nonneg_of_mul_nonneg_right ((sq_nonneg _).trans (h.angular _ hp x).1) hc
  rw [abs_of_nonneg hn]
  exact (h.angular _ hp x).2

lemma screen_le (hp : p ∈ interiorBox) (V : Event) :
    ‖g.screen p V‖ ≤ (1+C)*‖V‖ := by
  have hl := mul_le_mul (abs_v V) (h.shift _ hp) (norm_nonneg _) (norm_nonneg _)
  unfold screen
  apply (norm_sub_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs]
  linarith only [norm_x V,hl]

lemma norm_L (hc : 1 ≤ C) (hp : p ∈ interiorBox) : ‖g.L p‖ ≤ C :=
  (norm_iff _).mpr ⟨by simpa [L] using hc,h.shift _ hp,by simp [L];linarith⟩

lemma diag (hc : 0 < C) (hp : p ∈ interiorBox) (V : Event) :
    |g.metric p V V| ≤ (4*C+C*(1+C)^2)*‖V‖^2 := by
  have hi := h.angular _ hp (g.screen p V)
  have hn := nonneg_of_mul_nonneg_right ((sq_nonneg _).trans hi.1) hc
  have h1 := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (h.screen_le hp V) 2) hc.le
  have h2 : |V.2.2 * V.1 + V.1 * V.2.2| ≤ 2*‖V‖^2 := by
    rw [mul_comm V.1,← two_mul,abs_mul,abs_two,abs_mul,sq]
    gcongr
    · exact abs_u V
    · exact abs_v V
  unfold metric
  apply (abs_add_le _ _).trans
  have ha := (one_div_pos.mpr hc).trans_le (h.lapse _ hp).1
  rw [abs_of_nonneg hn,abs_mul,abs_mul,abs_neg,abs_two,abs_of_pos ha]
  have hb := mul_le_mul (mul_le_mul_of_nonneg_left (h.lapse _ hp).2
    (show (0:ℝ) ≤ 2 by norm_num)) h2 (abs_nonneg _) (by positivity)
  linarith only [hb,h1,hi.2]

lemma screen_control (hc : 0 < C) (hp : p ∈ interiorBox)
    {B : Form} (he : ∀ X W, B X W = g.metric p X W) (V : Event) :
    ‖g.screen p V‖ ≤ C * ‖B V‖ := by
  let w := g.screen p V
  have hw : B V (ang w) = g.γ p w w := by simp [he, metric, ang, screen, w]
  have hi := (B V).le_opNorm (ang w)
  rw [Real.norm_eq_abs,hw,norm_ang] at hi
  have h1 := (h.angular _ hp w).1.trans
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hi) hc.le)
  rcases (norm_nonneg w).eq_or_lt with hz|hz
  · change ‖w‖ ≤ _
    rw [← hz];positivity
  exact le_of_mul_le_mul_right (by change ‖w‖ * ‖w‖ ≤ _;linarith only [h1]) hz

lemma inverse (hc : 1 ≤ C) (hp : p ∈ interiorBox)
    {B : Form} (he : ∀ X W, B X W = g.metric p X W) (V : Event) :
    ‖V‖ ≤ (C+C*C)*‖B V‖ := by
  have hc' := zero_lt_one.trans_le hc
  have ha := (one_div_pos.mpr hc').trans_le (h.lapse _ hp).1
  have ha' : 1 ≤ C*g.a p := by
    rw [mul_comm]; exact (div_le_iff₀ hc').mp (h.lapse _ hp).1
  have hv := (B V).le_opNorm U
  rw [Real.norm_eq_abs,he,metric_U,abs_mul,abs_mul,abs_neg,abs_two,abs_of_pos ha,norm_U,mul_one] at hv
  have hu := ((B V).le_opNorm (g.L p)).trans
    (mul_le_mul_of_nonneg_left (h.norm_L hc hp) (norm_nonneg _))
  rw [Real.norm_eq_abs,he,metric_L,abs_mul,abs_mul,abs_neg,abs_two,abs_of_pos ha] at hu
  have hv' : |V.1| ≤ C*‖B V‖ := by
    linarith only [mul_le_mul_of_nonneg_right ha' (abs_nonneg V.1),
      mul_le_mul_of_nonneg_left hv hc'.le,abs_nonneg V.1]
  have hu' : |V.2.2| ≤ C*C*‖B V‖ := by
    linarith only [mul_le_mul_of_nonneg_right ha' (abs_nonneg V.2.2),
      mul_le_mul_of_nonneg_left hu hc'.le,abs_nonneg V.2.2]
  refine (norm_iff _).mpr ⟨hv'.trans ?_,?_,hu'.trans ?_⟩
  · rw [add_mul]; exact le_add_of_nonneg_right (by positivity)
  · have hh := norm_le_norm_sub_add V.2.1 (V.1 • g.b p)
    rw [norm_smul,Real.norm_eq_abs] at hh
    have hx := h.screen_control hc' hp he V
    unfold screen at hx
    linarith only [hh,hx,mul_le_mul hv' (h.shift _ hp) (norm_nonneg _) (by positivity)]
  · rw [add_mul]; exact le_add_of_nonneg_left (by positivity)

end OpticalBounds

end TruthMines.Results.NullFaceAttachment
