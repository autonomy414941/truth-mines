module
public import TruthMines.Results.MyersPerryRigidity.ComparisonRadial
import TruthMines.Results.FiveDimDegenerateHawkingRigidity.PullbackCurvature5
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Strict lower bounds for the time component and the desingularized radial norm. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity


open TruthMines.Core.Geometry.Lorentzian Filter Topology Matrix
namespace Comparison

variable {g : MetricField} {U : Set E} {x : E} {R ε a b : ℝ}

def ratio (a b : ℝ) (x : E) :=
  (r x+1)*(r x^2-a^2*b^2) / Ref.scale a b x

theorem ratio_pos (hab : a^2*b^2 < 1) (hx : 1 ≤ r x) : 0 < ratio a b x := by
  have h := zero_lt_one.trans_le hx
  have hs : 0 < r x^2-a^2*b^2 := by nlinarith
  have hω := Ref.omega_pos h a b
  unfold ratio Ref.scale
  positivity

theorem smooth_ratio (a b : ℝ) : ContDiffOn ℝ ∞ (ratio a b) {x | 0 < r x} := by
  refine ContDiffOn.div ?_ (Ref.smooth_scale a b) ?_
  · have hr := Ref.smooth_r
    fun_prop
  · intro y hy
    exact (mul_pos (pow_pos (show 0 < r y from hy) _) (Ref.omega_pos hy a b)).ne'

theorem factor_F (a b : ℝ) (hx : 0 < r x) :
    F (reference a b) x = (r x-1)*ratio a b x := by
  change form (reference a b x)⁻¹ (Ref.n x) (Ref.n x) = _
  rw [Ref.radial a b hx,ratio,Ref.scale,Ref.delta,Ref.mass]
  ring

theorem unit_n (hx : 0 < r x) : Ref.n x ⬝ᵥ Ref.n x = 1 := by
  simp only [dotProduct, Fin.sum_univ_five,Ref.n_time,zero_pow (by decide : 2 ≠ 0),zero_add,← pow_two]
  exact Ref.unit hx

theorem derivative_r (hx : 0 < r x) (X : E) :
    fderiv ℝ r x X = Ref.n x ⬝ᵥ X := by
  rw [Ref.directional,dotProduct_comm]
  simp only [Ref.D_r hx]
  rfl

theorem derivative_F (a b : ℝ) (hx : r x = 1) :
    fderiv ℝ (F (reference a b)) x (Ref.n x) = ratio a b x := by
  have hr : 0 < r x := by rw [hx]; norm_num
  have he : F (reference a b) =ᶠ[𝓝 x] fun y => (r y-1)*ratio a b y := by
    filter_upwards [Ref.open_domain.mem_nhds hr] with y hy
    exact factor_F a b hy
  have hd := Ref.diff hr Ref.smooth_r
  have hs := Ref.diff hr (smooth_ratio a b)
  rw [he.fderiv_eq (𝕜 := ℝ),fderiv_fun_mul (hd.sub_const (1:ℝ)) hs]
  simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul, hx,sub_self,
    zero_mul,zero_add]
  rw [fderiv_sub_const,derivative_r hr,unit_n hr,mul_one]

theorem positive_margin (hab : a^2*b^2 < 1) (R : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ slice R, δ < ratio a b x ∧
      δ < time (state (reference a b) x 0) := by
  let T := fun x => Ref.mass a b / Ref.omega a b x
  have ht : ContDiffOn ℝ ∞ T {x | 0 < r x} :=
    contDiffOn_const.div (Ref.smooth_omega a b) (fun _ hy => (Ref.omega_pos hy a b).ne')
  have ho : ∀ z ∈ slice R, ∀ᶠ p : E × ℝ in 𝓝 (z,0), p.2 < ratio a b p.1 ∧ p.2 < T p.1 := by
    intro z hz
    have hr := zero_lt_one.trans_le hz.2.1
    have hd : ContinuousAt (fun p : E × ℝ => ratio a b p.1) (z,0) :=
      ContinuousAt.comp (x := (z,(0:ℝ))) (f := Prod.fst) (g := ratio a b)
        ((smooth_ratio a b).continuousOn.continuousAt (Ref.open_domain.mem_nhds hr))
        continuous_fst.continuousAt
    have he : ContinuousAt (fun p : E × ℝ => T p.1) (z,0) :=
      ContinuousAt.comp (x := (z,(0:ℝ))) (f := Prod.fst) (g := T)
        (ht.continuousOn.continuousAt (Ref.open_domain.mem_nhds hr)) continuous_fst.continuousAt
    exact (continuous_snd.continuousAt.eventually_lt hd (ratio_pos hab hz.2.1)).and
      (continuous_snd.continuousAt.eventually_lt he
        (div_pos (by unfold Ref.mass; positivity) (Ref.omega_pos hr a b)))
  obtain ⟨δ,hδ,H⟩ := uniform (compact_slice R) (fun x d => d < ratio a b x ∧ d < T x) ho
  refine ⟨δ/2,half_pos hδ,fun x hx => ?_⟩
  obtain ⟨h₁,h₂⟩ := H x hx (δ/2) (by rw [Real.norm_eq_abs,abs_of_pos (half_pos hδ)]; linarith)
  exact ⟨h₁,lt_of_lt_of_eq h₂ (Ref.time_radial a b (zero_lt_one.trans_le hx.2.1)).symm⟩

/-- No total geodesy is needed to control the norm itself. Its boundary
value is fixed by the null-cylinder hypothesis. -/
theorem compact_normal (hab : a^2*b^2 < 1) (R : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ g U, StationaryVacuum g U → Close g (reference a b) R ε →
      ∀ x ∈ slice R, 0 < time (state g x 0) ∧
        (r x = 1 → 0 < fderiv ℝ (F g) x (Ref.n x)) ∧ (1 < r x → 0 < F g x) := by
  have h₀ := reference_stationaryVacuum a b
  obtain ⟨δ,hδ,hp⟩ := positive_margin hab R
  obtain ⟨l,hl,hL⟩ := uniform_value h₀ cd_time R hδ
  obtain ⟨d,hd,hD⟩ := uniform_rate h₀ cd_normSq R hδ
  obtain ⟨s,hs,hS⟩ := factored_error h₀ cd_normSq R hδ
  refine ⟨min l (min d s),lt_min hl (lt_min hd hs),fun g U h hc x hx => ?_⟩
  have hr := zero_lt_one.trans_le hx.2.1
  have hz : ‖(0:E)‖ ≤ 1 := by simp
  obtain ⟨hp₁,hp₂⟩ := hp x hx
  have hc' := restrict (min_le_right _ _) hc
  refine ⟨?_,fun he => ?_,fun he => ?_⟩
  · have hsmall := hL g U h (restrict (min_le_left _ _) hc) x hx _ hz
    linarith only [(abs_lt.mp hsmall).1,hp₂]
  · have hsmall := hD g U h (restrict (min_le_left _ _) hc') x hx (by linarith) _ hz
    rw [rate_eq h cd_normSq hx.2.1,rate_eq h₀ cd_normSq hx.2.1] at hsmall
    change |fderiv ℝ (F g) x (Ref.n x) - fderiv ℝ (F (reference a b)) x (Ref.n x)| < δ at hsmall
    rw [derivative_F a b he] at hsmall
    linarith only [(abs_lt.mp hsmall).1,hp₁]
  · have hy := ray_r hr zero_lt_one
    have hsmall := hS g U h (restrict (min_le_right _ _) hc') x hx he _ hz
      ((norm_boundary h hy).trans (norm_boundary h₀ hy).symm)
    change |F g x - F (reference a b) x| < _ at hsmall
    rw [factor_F a b hr] at hsmall
    linarith only [(abs_lt.mp hsmall).1,mul_lt_mul_of_pos_left hp₁ (sub_pos.mpr he)]

end Comparison

end TruthMines.Results.MyersPerryRigidity
