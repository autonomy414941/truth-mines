module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Convex.Star
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Radial metric identity from the connection and normal chart

There is no positivity assumption on the bilinear metric. Metric compatibility
and the straight radial geodesics give constant radial energy. Differentiating
that energy identity, and using torsion-freeness, gives the mixed radial
pairing; this is the chart form of Gauss's lemma.
-/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric ContinuousLinearMap
open scoped ContDiff Topology
namespace TruthMines.Core.Geometry.Lorentzian.GeodesicExponential.GaussMetricAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "Form" => E →L[ℝ] E →L[ℝ] ℝ
local notation "Symbol" => E →L[ℝ] E →L[ℝ] E

private theorem radial_interval {U : Set E} (oU : IsOpen U) (zU : (0:E) ∈ U)
    (star : StarConvex ℝ 0 U) {v : E} (hv : v ∈ U) :
    ∃ lo hi : ℝ, lo < 0 ∧ 1 < hi ∧ ∀ t ∈ Ioo lo hi, t • v ∈ U := by
  have cont : Continuous (fun t : ℝ => t • v) := continuous_id.smul continuous_const
  have n0 : {t : ℝ | t • v ∈ U} ∈ 𝓝 0 :=
    cont.continuousAt.preimage_mem_nhds (by simpa using oU.mem_nhds zU)
  have n1 : {t : ℝ | t • v ∈ U} ∈ 𝓝 1 :=
    cont.continuousAt.preimage_mem_nhds (by simpa using oU.mem_nhds hv)
  obtain ⟨d0,h0,b0⟩ := Metric.mem_nhds_iff.mp n0
  obtain ⟨d1,h1,b1⟩ := Metric.mem_nhds_iff.mp n1
  refine ⟨-d0,1+d1,by linarith,by linarith,?_⟩
  intro t ht
  by_cases neg : t < 0
  · apply b0
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_neg neg]
    linarith [ht.1]
  by_cases one : t ≤ 1
  · exact star.smul_mem hv (le_of_not_gt neg) one
  · apply b1
    rw [mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr (lt_of_not_ge one))]
    linarith [ht.2]

/-- A smooth symmetric bilinear metric in normal coordinates has constant
radial pairing, provided the actual metric-compatible symmetric connection
symbol vanishes on the radial direction twice. This is independent of the
signature of the metric and is used below on the intrinsic chart metric. -/
theorem radial_pairing_star {B : E → Form} {Γ : E → Symbol} {U : Set E}
    (oU : IsOpen U) (b0 : (0:E) ∈ U) (star : StarConvex ℝ 0 U)
    (sm : ContDiffOn ℝ ∞ B U)
    (symB : ∀ y ∈ U, ∀ u w : E, B y u w = B y w u)
    (symΓ : ∀ y ∈ U, ∀ u w : E, Γ y u w = Γ y w u)
    (Γ0 : Γ 0 = 0)
    (rad : ∀ y ∈ U, Γ y y y = 0)
    (rate : ∀ y ∈ U, ∀ s u w : E,
      fderiv ℝ B y s u w = B y (Γ y u s) w + B y (Γ y w s) u) :
    ∀ v ∈ U, ∀ w : E, B v v w = B 0 v w := by
  have along_zero (v : E) (t : ℝ) (ht : t • v ∈ U) : Γ (t • v) v v = 0 := by
    by_cases h : t = 0
    · simp [h,Γ0]
    have a := rad (t • v) ht
    have a' : t • (t • Γ (t • v) v v) = 0 := by
      simpa only [map_smul,smul_apply] using a
    exact (smul_eq_zero.mp ((smul_eq_zero.mp a').resolve_left h)).resolve_left h
  have db (v : E) (t : ℝ) (ht : t • v ∈ U) :
      HasDerivAt (fun s : ℝ => B (s • v)) (fderiv ℝ B (t • v) v) t := by
    have hd := ((sm.contDiffAt (oU.mem_nhds ht)).differentiableAt (by simp)).hasFDerivAt
    simpa only [Function.comp_def,id_eq,one_smul] using hd.comp_hasDerivAt t ((hasDerivAt_id t).smul_const v)
  have energy (v : E) (hv : v ∈ U) : B v v v = B 0 v v := by
    obtain ⟨lo,hi,hlo,hhi,dom⟩ := radial_interval oU b0 star hv
    have deriv (t : ℝ) (ht : t ∈ Ioo lo hi) :
        HasDerivAt (fun s => B (s • v) v v) 0 t := by
      have eq := rate (t • v) (dom t ht) v v v
      rw [along_zero v t (dom t ht),map_zero,zero_apply,add_zero] at eq
      have h := ((db v t (dom t ht)).clm_apply (hasDerivAt_const t v)).clm_apply (hasDerivAt_const t v)
      simpa only [map_zero,zero_apply,add_zero,eq] using h
    have eq := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun t ht => (deriv t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (deriv t ht).deriv)
      (show (1:ℝ) ∈ Ioo lo hi from ⟨by linarith,hhi⟩)
      (show (0:ℝ) ∈ Ioo lo hi from ⟨hlo,by linarith⟩)
    simpa using eq
  have mixed (y : E) (hy : y ∈ U) (w : E) :
      B y y w + B y (Γ y y w) y = B 0 y w := by
    let c (s : ℝ) := y+s • w
    have dc : HasDerivAt c w 0 := by
      simpa [c] using ((hasDerivAt_id (0:ℝ)).smul_const w).const_add y
    have c0 : c 0 = y := by simp [c]
    have bc : ∀ᶠ s in 𝓝 (0:ℝ), c s ∈ U :=
      dc.continuousAt.preimage_mem_nhds (c0.symm ▸ oU.mem_nhds hy)
    have dB := ((sm.contDiffAt (oU.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
    have dBc : HasDerivAt (fun s => B (c s)) (fderiv ℝ B y w) 0 :=
      dB.comp_hasDerivAt_of_eq 0 dc c0.symm
    have a := (dBc.clm_apply dc).clm_apply dc
    have a' := ((hasDerivAt_const (0:ℝ) (B 0)).clm_apply dc).clm_apply dc
    have ev : (fun s => B (c s) (c s) (c s)) =ᶠ[𝓝 0] fun s => B 0 (c s) (c s) := by
      filter_upwards [bc] with s hs
      exact energy _ hs
    have eq := a.unique (a'.congr_of_eventuallyEq ev)
    simp only [c0,zero_apply,zero_add,add_apply] at eq
    rw [rate y hy w y y,symB y hy w y,symB 0 b0 w y] at eq
    linarith
  intro v hv w
  obtain ⟨lo,hi,hlo,hhi,dom⟩ := radial_interval oU b0 star hv
  have pair_rate (t : ℝ) (ht : t ∈ Ioo lo hi) :
      HasDerivAt (fun s => s * B (s • v) v w) (B 0 v w) t := by
    have tv := dom t ht
    have h := ((db v t tv).clm_apply (hasDerivAt_const t v)).clm_apply (hasDerivAt_const t w)
    have hd : HasDerivAt (fun s => B (s • v) v w)
        (B (t • v) (Γ (t • v) v w) v) t := by
      simp only [map_zero,add_zero] at h
      rw [rate (t • v) tv v v w,along_zero v t tv,map_zero,zero_apply,zero_add,
        symΓ (t • v) tv w v] at h
      exact h
    have hh := (hasDerivAt_id t).mul hd
    have eq : B (t • v) v w + t*B (t • v) (Γ (t • v) v w) v = B 0 v w := by
      by_cases tz : t = 0
      · simp [tz]
      have mm := mixed (t • v) tv w
      simp only [map_smul,smul_apply,smul_eq_mul] at mm
      apply mul_left_cancel₀ tz
      calc
        _ = t*B (t • v) v w + t*(t*B (t • v) (Γ (t • v) v w) v) := by ring
        _ = _ := by
          -- Both linearity corrections are already expanded by the metric and connection.
          linarith [mm]
    change HasDerivAt (id * fun s : ℝ => B (s • v) v w) (B 0 v w) t
    simpa [eq,add_comm] using hh
  have deriv (t : ℝ) (ht : t ∈ Ioo lo hi) :
      HasDerivAt (fun s => s * B (s • v) v w - s*B 0 v w) 0 t := by
    have hs := (hasDerivAt_id t).mul_const (B 0 v w)
    change HasDerivAt ((fun s : ℝ => s * B (s • v) v w) - fun s : ℝ => s * B 0 v w) 0 t
    simpa using (pair_rate t ht).sub hs
  have eq := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun t ht => (deriv t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (deriv t ht).deriv)
    (show (1:ℝ) ∈ Ioo lo hi from ⟨by linarith,hhi⟩)
    (show (0:ℝ) ∈ Ioo lo hi from ⟨hlo,by linarith⟩)
  simpa [sub_eq_zero] using eq


/-- The radial pairing on a normal coordinate ball is the star-domain theorem. -/
theorem radial_pairing {B : E → Form} {Γ : E → Symbol} {r : ℝ} (hr : 0 < r)
    (sm : ContDiffOn ℝ ∞ B (ball 0 r))
    (symB : ∀ y ∈ ball 0 r, ∀ u w : E, B y u w = B y w u)
    (symΓ : ∀ y ∈ ball 0 r, ∀ u w : E, Γ y u w = Γ y w u)
    (Γ0 : Γ 0 = 0)
    (rad : ∀ y ∈ ball 0 r, Γ y y y = 0)
    (rate : ∀ y ∈ ball 0 r, ∀ s u w : E,
      fderiv ℝ B y s u w = B y (Γ y u s) w + B y (Γ y w s) u) :
    ∀ v ∈ ball 0 r, ∀ w : E, B v v w = B 0 v w :=
  radial_pairing_star isOpen_ball (Metric.mem_ball_self hr)
    ((convex_ball (0:E) r).starConvex (Metric.mem_ball_self hr)) sm symB symΓ Γ0 rad rate

end TruthMines.Core.Geometry.Lorentzian.GeodesicExponential.GaussMetricAlgebra
