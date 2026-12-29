/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.StationaryPrehorizonClosure.HorizontalDisk
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Taylor-Flat Horizontal Disk Vanishing on Log-Polar Cylinders

Extends the weighted circle-flux monotonicity theorem
`TruthMines.Results.StationaryPrehorizonClosure.HorizontalDisk.Cylinder.weighted_flux_antitone`
from germs vanishing identically on a punctured neighborhood (`ZeroTail`) to solutions satisfying
rapid exponential decay as `t = log r → -∞` (`Cylinder.Flat`), as induced by infinite-order Fréchet
flatness at the center of a horizontal radial-lift disk.
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter MeasureTheory intervalIntegral
open scoped Topology RealInnerProductSpace

noncomputable section

namespace TruthMines.Results.StationaryKillingPrehorizonExclusion.HorizontalDisk

abbrev IsSkew {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  TruthMines.Results.StationaryPrehorizonClosure.HorizontalDisk.IsSkew (E := E)

abbrev Cylinder := TruthMines.Results.StationaryPrehorizonClosure.HorizontalDisk.Cylinder

namespace Cylinder

open TruthMines.Results.StationaryPrehorizonClosure.HorizontalDisk
open TruthMines.Results.StationaryPrehorizonClosure.HorizontalDisk.Cylinder

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable {w : Cylinder E F} {J : E →L[ℝ] E} {P T C B τ t θ : ℝ}

/-- Taylor flatness on the disk implies uniform exponential decay on circles for every nonnegative
exponent `s ≥ 0`. Only the angular derivative `J u_θ` enters alongside `u` and `z`. -/
def Flat (w : Cylinder E F) (J : E →L[ℝ] E) (P T : ℝ) : Prop :=
  ∀ s : ℝ, 0 ≤ s → ∃ M : ℝ, 0 ≤ M ∧ ∀ t ≤ T, ∀ θ ∈ Icc 0 P,
    ‖w.u t θ‖ ^ 2 + ‖J (w.uθ t θ)‖ ^ 2 + ‖w.z t θ‖ ^ 2 ≤ M * Real.exp (s * t)

private lemma circle_continuous {G : Type*} [TopologicalSpace G] {f : ℝ → ℝ → G}
    (hf : Continuous (Function.uncurry f)) (t : ℝ) : Continuous (f t) :=
  hf.comp (continuous_const.prodMk continuous_id)

private lemma continuous_flux (hw : w.Regular P) (J : E →L[ℝ] E) (τ B : ℝ) :
    Continuous (Function.uncurry (w.flux J τ B)) := by
  have hu := hw.cu
  have huθ := hw.cuθ
  have ha := hw.ca
  have hz := hw.cz
  unfold Function.uncurry at *
  unfold flux TruthMines.Results.StationaryPrehorizonClosure.HorizontalDisk.Cylinder.slope
  fun_prop

omit [InnerProductSpace ℝ F] in
private lemma slope_range (H : w.Controls J P T C B) (hτ : 2 * C ≤ τ) (ht : t ≤ T) :
    τ / 2 ≤ TruthMines.Results.StationaryPrehorizonClosure.HorizontalDisk.Cylinder.slope τ B t ∧
    TruthMines.Results.StationaryPrehorizonClosure.HorizontalDisk.Cylinder.slope τ B t ≤ τ ∧
    B * Real.exp t ≤ 1 / 2 := by
  have hc := H.const
  have hp : 0 ≤ τ := by linarith
  have hb : 0 ≤ B := by linarith [H.convexity]
  have h := (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht) hb).trans H.small
  exact ⟨by
    unfold TruthMines.Results.StationaryPrehorizonClosure.HorizontalDisk.Cylinder.slope
    nlinarith [mul_le_mul_of_nonneg_left h hp],
    mul_le_of_le_one_right hp (by linarith [mul_nonneg hb (Real.exp_pos t).le]), h⟩

omit [InnerProductSpace ℝ F] in
private lemma flux_upper (H : w.Controls J P T C B)
    (hτ : 2 * C ≤ τ) (ht : t ≤ T) (hθ : θ ∈ Icc 0 P) :
    w.flux J τ B t θ ≤ (1 + τ * C) *
      (‖w.u t θ‖ ^ 2 + ‖J (w.uθ t θ)‖ ^ 2 + ‖w.z t θ‖ ^ 2) := by
  have hs := slope_range H hτ ht
  have hτ0 : 0 ≤ τ := by linarith [H.const]
  have ha := H.coeff t ht θ hθ
  have hma := mul_le_mul hs.2.1 ha.2 (by linarith : 0 ≤ w.a t θ) hτ0
  have hi := sq_nonneg ‖w.u t θ - J (w.uθ t θ)‖
  rw [norm_sub_sq_real] at hi
  have hc := mul_nonneg hτ0 H.const
  have hu := sq_nonneg ‖w.u t θ‖
  have hv := sq_nonneg ‖J (w.uθ t θ)‖
  unfold flux
  linarith only [hu, hv, hi, mul_le_mul_of_nonneg_right hma hu, mul_nonneg hc hv,
    mul_nonneg hc (sq_nonneg ‖w.z t θ‖)]

/-- Mean circle flux is nonpositive for every Taylor-flat solution on `t ≤ T`. -/
theorem meanFlux_nonpos_of_flat (hw : w.Regular P) (hJ : IsSkew J)
    (H : w.Controls J P T C B) (hP : 0 < P) (hτ : 2 * C ≤ τ)
    (hflat : Flat w J P T) (ht : t ≤ T) :
    w.meanFlux J P τ B t ≤ 0 := by
  have hτ0 : 0 ≤ τ := by linarith [H.const]
  obtain ⟨M, hM0, hM⟩ := hflat (2 * τ + 1) (by linarith)
  have hC := H.const
  let K := P * ((1 + τ * C) * M)
  have hK : 0 ≤ K := by unfold K; positivity
  have hW : 0 < weight τ B t := Real.exp_pos _
  apply nonpos_of_mul_nonpos_right _ hW
  have hlim : Tendsto (fun x : ℝ => K * Real.exp τ * Real.exp x) atBot (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := K * Real.exp τ)).mul Real.tendsto_exp_atBot
  apply ge_of_tendsto hlim
  filter_upwards [eventually_le_atBot t] with x hx
  have hxT := hx.trans ht
  have hmono := weighted_flux_antitone hw hJ H hP hτ hxT ht hx
  apply hmono.trans
  have hmf : w.meanFlux J P τ B x ≤ K * Real.exp ((2 * τ + 1) * x) := by
    have hc := (circle_continuous (continuous_flux hw J τ B) x).intervalIntegrable
      (μ := volume) 0 P
    have hi : (∫ θ in (0 : ℝ)..P, w.flux J τ B x θ) ≤
        ∫ _ in (0 : ℝ)..P, (1 + τ * C) * (M * Real.exp ((2 * τ + 1) * x)) := by
      apply intervalIntegral.integral_mono_on hP.le hc intervalIntegrable_const
      intro θ hθ
      exact (flux_upper H hτ hxT hθ).trans
        (mul_le_mul_of_nonneg_left (hM x hxT θ hθ) (by positivity))
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hi
    exact hi.trans (le_of_eq (by unfold K; ring))
  refine (mul_le_mul_of_nonneg_left hmf (Real.exp_pos _).le).trans ?_
  rw [mul_left_comm, mul_assoc K, ← Real.exp_add, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ hK
  apply Real.exp_le_exp.mpr
  have hsm := (slope_range H hτ hxT).2.2
  linarith only [mul_le_mul_of_nonneg_left hsm hτ0]

/-- A Taylor-flat solution of the coupled horizontal Vekua and radial-lift inequalities vanishes
identically on the disk (`t ≤ T`, `θ ∈ [0, P]`). -/
theorem flat_solution_zero (hw : w.Regular P) (hJ : IsSkew J)
    (H : w.Controls J P T C B) (hP : 0 < P) (hflat : Flat w J P T) :
    ∀ t ≤ T, ∀ θ ∈ Icc 0 P, w.u t θ = 0 ∧ w.z t θ = 0 := by
  intro t ht
  have hC := H.const
  have hu0 : ∀ θ ∈ Icc 0 P, w.u t θ = 0 := by
    intro θ hθ
    by_contra hn
    let I : ℝ := ∫ y in (0 : ℝ)..P, ‖w.u t y‖ ^ 2
    have hc : Continuous (fun y => ‖w.u t y‖ ^ 2) := (circle_continuous hw.cu t).norm.pow 2
    have hi : 0 < I :=
      intervalIntegral.integral_pos hP hc.continuousOn (fun x _ => sq_nonneg _)
        ⟨θ, hθ, pow_pos (norm_pos_iff.mpr hn) 2⟩
    let A := w.meanFlux J P 0 B t
    obtain ⟨τ, hτ⟩ := exists_gt (max (2 * C) (-4 * A / I))
    have hτ1 := (le_max_left _ _).trans hτ.le
    have hτ2 := (div_lt_iff₀ hi).mp ((le_max_right _ _).trans_lt hτ)
    have hnon := meanFlux_nonpos_of_flat hw hJ H hP hτ1 hflat ht
    have ha := (circle_continuous (continuous_flux hw J 0 B) t).intervalIntegrable
      (μ := volume) 0 P
    have hb := hc.intervalIntegrable (μ := volume) 0 P
    have hu := (circle_continuous (continuous_flux hw J τ B) t).intervalIntegrable
      (μ := volume) 0 P
    have hle : A + τ / 4 * I ≤ w.meanFlux J P τ B t := by
      unfold A I meanFlux
      rw [← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add ha (hb.const_mul (τ / 4))]
      apply intervalIntegral.integral_mono_on hP.le (ha.add (hb.const_mul (τ / 4))) hu
      intro y hy
      have hsl := (slope_range H hτ1 ht).1
      have hp : τ / 4 ≤
          TruthMines.Results.StationaryPrehorizonClosure.HorizontalDisk.Cylinder.slope τ B t *
            w.a t y := by
        have h := mul_le_mul hsl (H.coeff t ht y hy).1
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by linarith)
        linarith
      have hsl0 :
          TruthMines.Results.StationaryPrehorizonClosure.HorizontalDisk.Cylinder.slope 0 B t = 0 := by
        simp [TruthMines.Results.StationaryPrehorizonClosure.HorizontalDisk.Cylinder.slope]
      simp only [flux, hsl0, zero_mul, add_zero]
      linarith only [mul_le_mul_of_nonneg_right hp (sq_nonneg ‖w.u t y‖)]
    linarith only [hle, hnon, hτ2]
  intro θ hθ
  refine ⟨hu0 θ hθ, ?_⟩
  by_contra hn
  have hnon := meanFlux_nonpos_of_flat hw hJ H hP (le_refl (2 * C)) hflat ht
  have hp : 0 < w.meanFlux J P (2 * C) B t := by
    apply intervalIntegral.integral_pos hP
      (circle_continuous (continuous_flux hw J (2 * C) B) t).continuousOn
    · intro y hy
      simp [flux, hu0 y (Ioc_subset_Icc_self hy)]
    · refine ⟨θ, hθ, ?_⟩
      simpa [flux, hu0 θ hθ] using pow_pos (norm_pos_iff.mpr hn) 2
  exact hp.not_ge hnon

end Cylinder
end TruthMines.Results.StationaryKillingPrehorizonExclusion.HorizontalDisk
