module

public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# The one-dimensional Prékopa–Leindler inequality

The monotone rearrangement between two strictly positive continuous
integrable densities is constructed from their cumulative integrals.
The integral inequality follows by applying weighted arithmetic-geometric
mean to the derivative of the interpolating transport. See Brascamp and
Lieb, *J. Funct. Anal.* 22 (1976), 366–389; Bobkov and Ledoux,
*Geom. Funct. Anal.* 10 (2000), equation (1.1).
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

namespace TruthMines.Core.Probability.LogConcavity

private def cumulative (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ u in Iic x, f u

private theorem cumulative_hasDerivAt {f : ℝ → ℝ} (hc : Continuous f)
    (hi : Integrable f) (x : ℝ) : HasDerivAt (cumulative f) (f x) x := by
  have hd := intervalIntegral.integral_hasDerivAt_right
    (hi.intervalIntegrable (a := (0 : ℝ)) (b := x))
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have he (y : ℝ) : cumulative f y =
      cumulative f 0 + ∫ u in (0 : ℝ)..y, f u := by
    have hh := intervalIntegral.integral_Iic_sub_Iic
      (hi.integrableOn (s := Iic (0 : ℝ))) (hi.integrableOn (s := Iic y))
    unfold cumulative
    linarith
  rw [show cumulative f = _ from funext he]
  exact hd.const_add _

private theorem cumulative_atBot (f : ℝ → ℝ) :
    Tendsto (cumulative f) atBot (𝓝 0) := by
  exact tendsto_integral_Iic_zero tendsto_id

private theorem cumulative_atTop {f : ℝ → ℝ} (hi : Integrable f) :
    Tendsto (cumulative f) atTop (𝓝 (∫ u, f u)) := by
  have hh (x : ℝ) : cumulative f x = (∫ u, f u) - ∫ u in Ioi x, f u := by
    have h := intervalIntegral.integral_Iic_add_Ioi
      (hi.integrableOn (s := Iic x)) (hi.integrableOn (s := Ioi x))
    unfold cumulative
    linarith
  rw [show cumulative f = _ from funext hh]
  simpa only [sub_zero, id_eq] using
    (tendsto_integral_Ioi_zero (f := f) (μ := volume) (b := id) tendsto_id).const_sub (∫ u, f u)

private theorem cumulative_strictMono {f : ℝ → ℝ} (hc : Continuous f)
    (hi : Integrable f) (hp : ∀ x, 0 < f x) : StrictMono (cumulative f) :=
  strictMono_of_deriv_pos fun x ↦ by
    rw [(cumulative_hasDerivAt hc hi x).deriv]
    exact hp x

private theorem cumulative_mem_unit {f : ℝ → ℝ} (hc : Continuous f)
    (hi : Integrable f) (hp : ∀ x, 0 < f x) (hm : ∫ u, f u = 1) (x : ℝ) :
    cumulative f x ∈ Ioo (0 : ℝ) 1 := by
  have hmono := cumulative_strictMono hc hi hp
  have hnonneg (y : ℝ) : 0 ≤ cumulative f y :=
    integral_nonneg fun u ↦ (hp u).le
  have hle (y : ℝ) : cumulative f y ≤ 1 := by
    have hh := intervalIntegral.integral_Iic_add_Ioi
      (hi.integrableOn (s := Iic y)) (hi.integrableOn (s := Ioi y))
    have hz : 0 ≤ ∫ u in Ioi y, f u := integral_nonneg fun u ↦ (hp u).le
    rw [hm] at hh
    unfold cumulative
    linarith
  exact ⟨(hnonneg (x - 1)).trans_lt (hmono (by linarith)),
    (hmono (show x < x + 1 by linarith)).trans_le (hle _)⟩

private theorem cumulative_surjOn_unit {f : ℝ → ℝ} (hc : Continuous f)
    (hi : Integrable f) (hm : ∫ u, f u = 1) :
    SurjOn (cumulative f) univ (Ioo (0 : ℝ) 1) := by
  intro y hy
  have hcont : Continuous (cumulative f) :=
    continuous_iff_continuousAt.mpr fun x ↦ (cumulative_hasDerivAt hc hi x).continuousAt
  have ht := cumulative_atTop hi
  rw [hm] at ht
  have h₁ : cumulative f ≤ᶠ[atBot] fun _ ↦ y :=
    (cumulative_atBot f).eventually (eventually_le_nhds hy.1)
  have h₂ : (fun _ ↦ y) ≤ᶠ[atTop] cumulative f :=
    ht.eventually (eventually_ge_nhds hy.2)
  obtain ⟨x, hx⟩ := intermediate_value_univ₂_eventually₂ hcont continuous_const h₁ h₂
  exact ⟨x, mem_univ x, hx⟩

/-- Increasing one-dimensional rearrangement of strictly positive continuous
probability densities, with its actual derivative. -/
theorem exists_monotone_density_transport {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hfi : Integrable f) (hgi : Integrable g)
    (hfp : ∀ x, 0 < f x) (hgp : ∀ x, 0 < g x)
    (hfm : ∫ u, f u = 1) (hgm : ∫ u, g u = 1) :
    ∃ T : ℝ → ℝ, StrictMono T ∧ Function.Surjective T ∧
      ∀ x, HasDerivAt T (f x / g (T x)) x := by
  have hex (x : ℝ) : ∃ y, cumulative g y = cumulative f x := by
    obtain ⟨y, _, hy⟩ := cumulative_surjOn_unit hg hgi hgm
      (cumulative_mem_unit hf hfi hfp hfm x)
    exact ⟨y, hy⟩
  choose T hT using hex
  have hFm := cumulative_strictMono hf hfi hfp
  have hGm := cumulative_strictMono hg hgi hgp
  have hm : StrictMono T := fun x y hxy ↦ hGm.lt_iff_lt.mp (by rw [hT, hT]; exact hFm hxy)
  have hs : Function.Surjective T := by
    intro y
    obtain ⟨x, _, hx⟩ := cumulative_surjOn_unit hf hfi hfm
      (cumulative_mem_unit hg hgi hgp hgm y)
    exact ⟨x, hGm.injective (by rw [hT, hx])⟩
  have hc := hm.monotone.continuous_of_surjective hs
  exact ⟨T, hm, hs, fun x ↦
    HasDerivAt.of_comp_left hc.continuousAt
      (cumulative_hasDerivAt hg hgi (T x)) (cumulative_hasDerivAt hf hfi x)
      (hgp (T x)).ne' (Eventually.of_forall hT)⟩

private theorem prekopaLeindler_one_normalized {f g h : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h)
    (hfi : Integrable f) (hgi : Integrable g) (hhi : Integrable h)
    (hfp : ∀ x, 0 < f x) (hgp : ∀ x, 0 < g x) (hhp : ∀ x, 0 ≤ h x)
    (hfm : ∫ x, f x = 1) (hgm : ∫ x, g x = 1)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : s + t = 1)
    (hinterp : ∀ x y, f x ^ s * g y ^ t ≤ h (s * x + t * y)) :
    1 ≤ ∫ x, h x := by
  obtain ⟨T, hTm, hTs, hTd⟩ :=
    exists_monotone_density_transport hf hg hfi hgi hfp hgp hfm hgm
  let S (x : ℝ) := s * x + t * T x
  have hSd (x : ℝ) : HasDerivAt S (s + t * (f x / g (T x))) x := by
    have hd := ((hasDerivAt_id x).const_mul s).add ((hTd x).const_mul t)
    rw [mul_one] at hd
    exact hd.congr_of_eventuallyEq (Eventually.of_forall (fun _ ↦ rfl))
  have hweighted (x : ℝ) : f x ≤ h (S x) * (s + t * (f x / g (T x))) := by
    have hpos : 0 < f x / g (T x) := div_pos (hfp x) (hgp _)
    have hamg := Real.geom_mean_le_arith_mean2_weighted hs.le ht.le
      (show (0 : ℝ) ≤ 1 by norm_num) hpos.le hst
    rw [Real.one_rpow, one_mul, mul_one] at hamg
    have heq : f x ^ s * g (T x) ^ t * (f x / g (T x)) ^ t = f x := by
      rw [Real.div_rpow (hfp x).le (hgp _).le]
      calc
        _ = f x ^ s * f x ^ t := by field_simp [ne_of_gt (Real.rpow_pos_of_pos (hgp _) _)]
        _ = f x := by rw [← Real.rpow_add (hfp x), hst, Real.rpow_one]
    calc
      f x = _ := heq.symm
      _ ≤ _ := mul_le_mul (hinterp x (T x)) hamg (Real.rpow_nonneg hpos.le _) (hhp _)
  let D (x : ℝ) := cumulative h (S x) - cumulative f x
  have hDd (x : ℝ) : HasDerivAt D
      (h (S x) * (s + t * (f x / g (T x))) - f x) x :=
    ((cumulative_hasDerivAt hh hhi (S x)).comp x (hSd x)).sub
      (cumulative_hasDerivAt hf hfi x)
  have hDm : Monotone D := monotone_of_deriv_nonneg
    (fun x ↦ (hDd x).differentiableAt) (fun x ↦ by rw [(hDd x).deriv]; exact sub_nonneg.mpr (hweighted x))
  have hSm : Monotone S := fun x y hxy ↦ add_le_add
    (mul_le_mul_of_nonneg_left hxy hs.le) (mul_le_mul_of_nonneg_left (hTm.monotone hxy) ht.le)
  have hStop : Tendsto S atTop atTop := (hSm.tendsto_atTop_atTop_iff).mpr (fun b ↦ by
    refine ⟨max 0 ((b - t * T 0) / s), ?_⟩
    have h1 := le_max_right (0 : ℝ) ((b - t * T 0) / s)
    have h2 := hTm.monotone (le_max_left (0 : ℝ) ((b - t * T 0) / s))
    have h3 := (div_le_iff₀ hs).mp h1
    have h4 := mul_le_mul_of_nonneg_left h2 ht.le
    dsimp [S]
    linarith)
  have hSbot : Tendsto S atBot atBot := (hSm.tendsto_atBot_atBot_iff).mpr (fun b ↦ by
    refine ⟨min 0 ((b - t * T 0) / s), ?_⟩
    have h1 := min_le_right (0 : ℝ) ((b - t * T 0) / s)
    have h2 := hTm.monotone (min_le_left (0 : ℝ) ((b - t * T 0) / s))
    have h3 := (le_div_iff₀ hs).mp h1
    have h4 := mul_le_mul_of_nonneg_left h2 ht.le
    dsimp [S]
    linarith)
  have hDbot : Tendsto D atBot (𝓝 0) := by
    simpa only [D, sub_zero, Function.comp_apply] using
      (((cumulative_atBot h).comp hSbot).sub (cumulative_atBot f))
  have hDtop : Tendsto D atTop (𝓝 ((∫ x, h x) - 1)) := by
    simpa only [D, hfm, Function.comp_apply] using
      (((cumulative_atTop hhi).comp hStop).sub (cumulative_atTop hfi))
  have hd0 : 0 ≤ D 0 := le_of_tendsto hDbot
    ((eventually_le_atBot 0).mono fun _ hx ↦ hDm hx)
  have hd1 : D 0 ≤ (∫ x, h x) - 1 := ge_of_tendsto hDtop
    ((eventually_ge_atTop 0).mono fun _ hx ↦ hDm hx)
  linarith

/-- The genuine one-dimensional Prékopa–Leindler inequality, for positive
continuous input densities and a nonnegative continuous majorant. No decay
hypothesis beyond integrability is required. For nonnegative continuous
integrable real-line inputs, specialize the general `prekopaLeindler`
theorem in Euclidean.lean to the real line. -/
theorem prekopaLeindler_real {f g h : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h)
    (hfi : Integrable f) (hgi : Integrable g) (hhi : Integrable h)
    (hfp : ∀ x, 0 < f x) (hgp : ∀ x, 0 < g x) (hhp : ∀ x, 0 ≤ h x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : s + t = 1)
    (hinterp : ∀ x y, f x ^ s * g y ^ t ≤ h (s * x + t * y)) :
    (∫ x, f x) ^ s * (∫ x, g x) ^ t ≤ ∫ x, h x := by
  let M := ∫ x, f x
  let N := ∫ x, g x
  let C := M ^ s * N ^ t
  have hMp : 0 < M :=
    integral_pos_of_integrable_nonneg_nonzero hf hfi (fun x ↦ (hfp x).le) (hfp 0).ne'
  have hNp : 0 < N :=
    integral_pos_of_integrable_nonneg_nonzero hg hgi (fun x ↦ (hgp x).le) (hgp 0).ne'
  have hCp : 0 < C := mul_pos (Real.rpow_pos_of_pos hMp _) (Real.rpow_pos_of_pos hNp _)
  have hn := prekopaLeindler_one_normalized
    (hf.div_const M) (hg.div_const N) (hh.div_const C)
    (hfi.div_const M) (hgi.div_const N) (hhi.div_const C)
    (fun x ↦ div_pos (hfp x) hMp) (fun x ↦ div_pos (hgp x) hNp)
    (fun x ↦ div_nonneg (hhp x) hCp.le)
    (by rw [integral_div, div_self hMp.ne'])
    (by rw [integral_div, div_self hNp.ne']) hs ht hst (by
      intro x y
      rw [Real.div_rpow (hfp x).le hMp.le, Real.div_rpow (hgp y).le hNp.le, div_mul_div_comm]
      exact div_le_div_of_nonneg_right (hinterp x y) hCp.le)
  rw [integral_div] at hn
  have := (le_div_iff₀ hCp).mp hn
  simpa only [one_mul, C, M, N] using this

end TruthMines.Core.Probability.LogConcavity
