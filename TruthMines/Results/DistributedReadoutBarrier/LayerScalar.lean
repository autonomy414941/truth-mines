module
public import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Convert quadratic growth on the imaginary axis into a one-sided derivative estimate. -/

open scoped Matrix InnerProductSpace

namespace TruthMines.Results.DistributedReadoutBarrier.Layer
noncomputable section

open Complex Filter Topology Set

private theorem on_half_plane {g : ℂ → ℂ} {K M : ℝ}
    (hg : ∀ z : ℂ, 0 ≤ z.re → DifferentiableAt ℂ g z)
    (hb : ∀ z : ℂ, 0 ≤ z.re → ‖g z‖ ≤ K)
    (hi : ∀ t : ℝ, ‖g (t * I)‖ ≤ M) (x : ℝ) (hx : 0 ≤ x) : ‖g x‖ ≤ M := by
  have hd : DiffContOnCl ℂ g {z : ℂ | 0 < z.re} := by
    refine ⟨fun z hz => (hg z (le_of_lt hz)).differentiableWithinAt, ?_⟩
    rw [closure_setOfPred_lt_re]
    exact fun z hz => (hg z hz).continuousAt.continuousWithinAt
  refine PhragmenLindelof.right_half_plane_of_bounded_on_real hd ?_ ?_ hi hx
  · refine ⟨1, by norm_num, 0, Asymptotics.isBigO_iff.mpr ⟨K, ?_⟩⟩
    have he : ∀ᶠ z : ℂ in Bornology.cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 < z.re}, 0 < z.re :=
      (eventually_principal.mpr (fun _ h => h)).filter_mono inf_le_right
    filter_upwards [he] with z hz
    simpa using hb z hz.le
  · refine ⟨K, ?_⟩
    change ∀ᶠ y : ℝ in atTop, ‖g y‖ ≤ K
    filter_upwards [eventually_ge_atTop 0] with y hy
    exact hb y hy

private theorem boundary_deriv {g : ℂ → ℂ} {w : ℂ} (hd : HasDerivAt g w 0)
    (hb : ∀ x : ℝ, 0 ≤ x → (g x).re ≤ (g 0).re) : w.re ≤ 0 := by
  have h : HasDerivAt g w ((0:ℝ) : ℂ) := by simpa
  refine le_of_tendsto h.real_of_complex.tendsto_slope_zero_right ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hp : 0 < t := ht
  simp only [zero_add, ofReal_zero, smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hp.le) (sub_nonpos.mpr (hb t hp.le))

public theorem half_plane_slope {f : ℂ → ℂ} {m a K : ℝ} {v : ℂ} (ha : 0 ≤ a)
    (hd : Differentiable ℂ f) (h0 : (f 0).re = m) (h' : HasDerivAt f v 0)
    (hb : ∀ z : ℂ, 0 ≤ z.re → ‖f z‖ ≤ K)
    (hi : ∀ t : ℝ, ‖f (t * I)‖ ≤ m * (1 + a^2 * t^2)) :
    v.re ≤ 2*a*m := by
  let p := fun z : ℂ => 1 + (a:ℂ)*z
  have hnorm (z : ℂ) (hz : 0 ≤ z.re) : 1 ≤ ‖p z‖ := by
    refine le_trans ?_ (re_le_norm _)
    simpa [p] using mul_nonneg ha hz
  have hn (z : ℂ) (hz : 0 ≤ z.re) : p z ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one (hnorm z hz)))
  have hpd (z : ℂ) : HasDerivAt p a z := by
    simpa [p] using (((hasDerivAt_id' z).const_mul (a:ℂ)).const_add 1)
  let g := fun z : ℂ => f z / p z ^ 2
  have hg (z : ℂ) (hz : 0 ≤ z.re) : DifferentiableAt ℂ g z :=
    (hd z).div ((hpd z).differentiableAt.pow 2) (hn z hz)
  have hgb (z : ℂ) (hz : 0 ≤ z.re) : ‖g z‖ ≤ K := by
    dsimp [g]
    rw [norm_div, norm_pow]
    exact (div_le_self (norm_nonneg _) (one_le_pow₀ (hnorm z hz))).trans (hb z hz)
  have hgi (t : ℝ) : ‖g (t * I)‖ ≤ m := by
    have hp : ‖p (t*I)‖ ^ 2 = 1 + a^2 * t^2 := by
      simp [p, Complex.sq_norm, Complex.normSq_apply]
      ring
    dsimp [g]
    rw [norm_div, norm_pow, hp]
    exact (div_le_iff₀ (by positivity)).mpr (hi t)
  have hder : HasDerivAt g (v - f 0 * (2 * a)) 0 := by
    simpa [g, p, mul_assoc] using! h'.div ((hpd 0).pow 2) (hn 0 le_rfl)
  have hle := boundary_deriv hder (by
    intro x hx
    refine (re_le_norm _).trans ((on_half_plane hg hgb hgi x hx).trans ?_)
    simp [g, p, h0])
  simp only [sub_re, mul_re, mul_im, ofReal_re, ofReal_im, re_ofNat, im_ofNat, h0] at hle
  linarith

end
end TruthMines.Results.DistributedReadoutBarrier.Layer
