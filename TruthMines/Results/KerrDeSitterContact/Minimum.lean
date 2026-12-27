module

public import TruthMines.Results.KerrDeSitterContact.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

public noncomputable section
open Set Filter Topology

namespace TruthMines.Results.KerrDeSitterContact.Model

variable {k : Model} {r x : ℝ}

/-- If no timelike sphere exists, the rotation factor U cannot vanish
at a simple horizon. Compare D with a double zero on the inside. -/
private theorem end_ne (h : k.Shell) (same : ∀ r ∈ Ioo k.b k.c, ∃ x ∈ Ioo (-1) 1, 0 ≤ k.B r x)
    {z : ℝ} (hz : 0 < z) (hd : k.D z = 0) (hs : deriv k.D z ≠ 0)
    (hne : (𝓝[Ioo k.b k.c] z).NeBot) : k.U z ≠ 0 := by
  intro hu
  let C := (1 + k.ℓ*k.a^2) * (z^2 + k.a^2)^2
  have hl := h.cosmological
  have bound (r : ℝ) (hr : r ∈ Ioo k.b k.c) :
      k.D r * z^4 ≤ C * k.U r ^ 2 := by
    obtain ⟨x,hx,hb⟩ := same r hr
    have hD := h.positive r hr
    have e : (z^2 + k.a^2) * k.W x = z^2 + k.a^2*x^2 := by
      calc
        _ = z^2 + k.a^2*x^2 + k.a*(1-x^2)*k.U z := by unfold W U; ring
        _ = _ := by rw [hu]; ring
    have j : k.J x ≤ 1 + k.ℓ*k.a^2 := by
      have a := band hx
      have b : x^2 ≤ 1 := by linarith
      calc
        _ ≤ 1 * (1 + k.ℓ*k.a^2*x^2) := mul_le_mul_of_nonneg_right
          (by linarith [sq_nonneg x]) (by positivity)
        _ ≤ _ := by rw [one_mul]; exact add_le_add le_rfl (mul_le_of_le_one_right (by positivity) b)
    have b : k.D r * k.W x ^ 2 ≤ k.J x * k.U r ^ 2 := by
      unfold B R at hb
      rw [← mul_div_assoc, sub_nonneg, le_div_iff₀ hD, mul_comm] at hb
      exact hb
    calc
      _ ≤ k.D r * (z^2 + k.a^2*x^2)^2 := by
        rw [show z^4 = (z^2)^2 by ring]
        gcongr
        exact le_add_of_nonneg_right (by positivity)
      _ = (k.D r * k.W x ^ 2) * (z^2 + k.a^2)^2 := by rw [← e]; ring
      _ ≤ ((1 + k.ℓ * k.a^2) * k.U r ^ 2) * (z^2 + k.a^2)^2 :=
        mul_le_mul_of_nonneg_right (b.trans (mul_le_mul_of_nonneg_right j (sq_nonneg _))) (sq_nonneg _)
      _ = _ := by unfold C; ring
  let L := 𝓝[Ioo k.b k.c] z
  have hsub : L ≤ 𝓝[≠] z := nhdsWithin_mono _ (by
    intro r hr
    exact fun he => (h.positive r hr).ne (by rw [show r = z from he, hd]))
  have a := (((diffD k z).hasDerivAt.mul_const (z^4)).tendsto_slope.mono_left hsub).abs
  have b := ((((diffU k z).hasDerivAt.fun_pow 2).const_mul C).tendsto_slope.mono_left hsub).abs
  have le := le_of_tendsto_of_tendsto a b (by
    filter_upwards [show ∀ᶠ r in L, r ∈ Ioo k.b k.c from self_mem_nhdsWithin] with r hr
    have hD := h.positive r hr
    have hc : 0 ≤ C := by unfold C; positivity
    simp only [slope_def_field, hd, hu, zero_mul, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, abs_div]
    rw [abs_of_pos (mul_pos hD (pow_pos hz 4)), abs_of_nonneg (mul_nonneg hc (sq_nonneg _))]
    exact div_le_div_of_nonneg_right (bound r hr) (abs_nonneg _))
  simp only [hu, Nat.reduceSub, pow_one, mul_zero, zero_mul, abs_zero] at le
  exact (abs_pos.mpr (mul_ne_zero hs (pow_ne_zero 4 hz.ne'))).not_ge le

theorem Shell.center (h : k.Shell)
    (same : ∀ r ∈ Ioo k.b k.c, ∃ x ∈ Ioo (-1) 1, 0 ≤ k.B r x) :
    ∃ z ∈ Ioo k.b k.c, deriv k.R z = 0 ∧ IsMinOn k.R (Ioo k.b k.c) z := by
  have u (r : ℝ) (hr : r ∈ Ioo k.b k.c) : k.U r ≠ 0 := by
    obtain ⟨_, _, hb⟩ := same r hr
    exact h.nonvanish hr hb
  have ne (r : ℝ) (hr : r ∈ Icc k.b k.c) : k.U r ≠ 0 := by
    rcases eq_or_lt_of_le hr.1 with e | a
    · rw [← e]
      exact end_ne h same h.left h.inner h.simpleInner
        (by rw [nhdsWithin_Ioo_eq_nhdsGT h.order]; infer_instance)
    rcases eq_or_lt_of_le hr.2 with e | b
    · rw [e]
      exact end_ne h same (h.left.trans h.order) h.outer h.simpleOuter
        (by rw [nhdsWithin_Ioo_eq_nhdsLT h.order]; infer_instance)
    exact u r ⟨a,b⟩
  let f := fun r => k.D r / k.U r ^ 2
  have hc : ContinuousOn f (Icc k.b k.c) := by
    intro r hr
    exact ((diffD k r).continuousAt.div ((diffU k r).continuousAt.pow 2)
      (pow_ne_zero _ (ne r hr))).continuousWithinAt
  obtain ⟨z,hz,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr h.order.le) hc
  obtain ⟨w,hw⟩ := nonempty_Ioo.mpr h.order
  have hp : 0 < f z := lt_of_lt_of_le
    (div_pos (h.positive w hw) (sq_pos_of_ne_zero (u w hw))) (hmax (Ioo_subset_Icc_self hw))
  have hi : z ∈ Ioo k.b k.c := by
    refine ⟨hz.1.lt_of_ne ?_,hz.2.lt_of_ne ?_⟩
    · rintro rfl
      simp [f,h.inner] at hp
    · rintro rfl
      simp [f,h.outer] at hp
  have least : IsMinOn k.R (Ioo k.b k.c) z := by
    intro r hr
    have hm := hmax (Ioo_subset_Icc_self hr)
    change k.D r / k.U r ^ 2 ≤ k.D z / k.U z ^ 2 at hm
    rw [div_le_div_iff₀ (sq_pos_of_ne_zero (u r hr)) (sq_pos_of_ne_zero (u z hi))] at hm
    exact (div_le_div_iff₀ (h.positive z hi) (h.positive r hr)).2 (by linarith)
  exact ⟨z,hi,(least.isLocalMin (isOpen_Ioo.mem_nhds hi)).deriv_eq_zero,least⟩

end TruthMines.Results.KerrDeSitterContact.Model
