/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativePolarGeodesicEndpoint
import all TruthMines.Results.KerrDeSitterUniqueness.NativePolarGeodesicEstimates
import all TruthMines.Results.KerrDeSitterUniqueness.NativePolarGeodesicEndpoint
import all TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.AxisGraphFromGeodesic
import Mathlib.Tactic

/-! # Actual smooth signed graph at a polar endpoint

The incoming geodesic is not assumed to be minimizing. Its true
transverse inverse and the actual weighted momentum equation produce
the signed even graph by the existing regular-singular smoothness theorem.
-/

@[expose] public noncomputable section

open Set Filter Metric Function
open scoped ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative

namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison

local notation "Plane" => ℝ × ℝ

private theorem polar_even_deriv_zero {X : ℝ → ℝ} (hX : DifferentiableAt ℝ X 0)
    (hev : Function.Even X) : deriv X 0 = 0 := by
  have h : HasDerivAt (fun t : ℝ => X (-t)) (deriv X 0 * (-1)) 0 := by
    have dn : HasDerivAt (fun t : ℝ => -t) (-1) 0 := (hasDerivAt_id (0:ℝ)).neg
    exact hX.hasDerivAt.comp_of_eq 0 dn (by simp)
  have eq : (fun t => X (-t)) = X := funext hev
  rw [eq] at h
  linarith [h.unique hX.hasDerivAt]

/-- The incoming Euclidean arclength branch has an actual smooth even
transverse graph and odd tangential momentum, with zero longitudinal
slope and the genuine singular Euler--Lagrange equation. -/
theorem polarGeodesic_axis_graph {H : Plane → ℝ} {a b η c C B δ : ℝ}
    (h : PolarCollarBounds H a b η c C B) (hδ : 0 < δ)
    (hH : ContDiff ℝ ∞ H) (hev : ∀ x y : ℝ, H (x,-y) = H (x,y))
    {γ : ℝ → Plane} (geo : PolarUnitGeodesicOn H γ (Ioo 0 δ))
    (hin : ∀ t ∈ Ioo 0 δ, γ t ∈ Icc a b ×ˢ Ioo 0 η)
    (limY : Tendsto (fun t => (γ t).2) (𝓝[>] (0:ℝ)) (𝓝 0)) :
    ∃ (x₀ r : ℝ) (X U τ : ℝ → ℝ), x₀ ∈ Icc a b ∧ 0 < r ∧
      X 0 = x₀ ∧ U 0 = 0 ∧ deriv X 0 = 0 ∧
      ContDiffOn ℝ ∞ X (Ioo (-r) r) ∧ ContDiffOn ℝ ∞ U (Ioo (-r) r) ∧
      Function.Even X ∧ Function.Odd U ∧
      Tendsto (fun t => (γ t).1) (𝓝[>] (0:ℝ)) (𝓝 x₀) ∧
      Tendsto τ (𝓝[>] (0:ℝ)) (𝓝 0) ∧
      ∀ s ∈ Ioo 0 r, τ s ∈ Ioo 0 δ ∧ γ (τ s) = (X s,s) ∧
        U s = (deriv γ (τ s)).1 ∧ 0 < H (X s,s) ∧ |U s| < 1 ∧
        HasDerivAt X (graphSlope 1 (axisGraphJet X U s)) s ∧
        HasDerivAt (graphMomentum H X U) (s*graphSource 1 H (axisGraphJet X U s)) s := by
  obtain ⟨x₀,xmem,xlim,ends⟩ := polarGeodesic_axis_endpoint h hδ hH geo hin limY
  let x := fun t => (γ t).1
  let y := fun t => (γ t).2
  let dx := fun t => (deriv γ t).1
  let dy := fun t => (deriv γ t).2
  let P := fun t => polarGeodesicWeight H (γ t)*dx t
  have xd (t : ℝ)(ht : t ∈ Ioo 0 δ) : HasDerivAt x (dx t) t :=
    polar_hasDerivAt_fst ((geo.smooth t ht).differentiableAt (by simp)).hasDerivAt
  have yd (t : ℝ)(ht : t ∈ Ioo 0 δ) : HasDerivAt y (dy t) t :=
    polar_hasDerivAt_snd ((geo.smooth t ht).differentiableAt (by simp)).hasDerivAt
  have hpos (t : ℝ)(ht : t ∈ Ioo 0 δ) : 0 < y t := (hin t ht).2.1
  have hHpos (t : ℝ)(ht : t ∈ Ioo 0 δ) : 0 < H (γ t) :=
    h.c_pos.trans_le (h.lower _ ⟨(hin _ ht).1,Ioo_subset_Icc_self (hin _ ht).2⟩)
  have hspeed (t : ℝ)(ht : t ∈ Ioo 0 δ) : 0 < dy t :=
    (by norm_num : (0:ℝ)<1/2).trans_le (ends t ht).2.1
  let t₀ := δ/2
  have t₀mem : t₀ ∈ Ioo 0 δ := ⟨half_pos hδ,half_lt_self hδ⟩
  let r := y t₀
  have hr : 0 < r := hpos t₀ t₀mem
  let J := Ioo 0 r
  let τ := invFunOn y (Ioo 0 t₀)
  have inv := true_axis_transverse_inverse hδ t₀mem
    (fun t ht => (geo.smooth t ht).snd.contDiffWithinAt)
    hpos (fun t ht => by rw [(yd t ht).deriv]; exact hspeed t ht) limY
  dsimp only at inv
  have en (s : ℝ)(hs : s ∈ J) : τ s ∈ Ioo 0 δ := by
    have Q := inv.1 hs
    exact ⟨Q.1,Q.2.trans t₀mem.2⟩
  have yin (s : ℝ)(hs : s ∈ J) : y (τ s) = s := inv.2.1 hs
  have τs (s : ℝ)(hs : s ∈ J) : ContDiffAt ℝ ∞ τ s :=
    inv.2.2.1.contDiffAt (isOpen_Ioo.mem_nhds hs)
  have τd (s : ℝ)(hs : s ∈ J) : HasDerivAt τ (dy (τ s))⁻¹ s := by
    have D := inv.2.2.2.1 s hs
    rw [(yd _ (en s hs)).deriv] at D
    exact D
  have τlim : Tendsto τ (𝓝[>] (0:ℝ)) (𝓝 0) := inv.2.2.2.2
  have τright := endpoint_parameter_right hr (fun s hs=>(en s hs).1) τlim
  let X0 := fun s : ℝ => if s=0 then x₀ else x (τ s)
  let U0 := fun s : ℝ => if s=0 then 0 else dx (τ s)
  have Xeq (s : ℝ)(hs : s ∈ J) : X0 s = x (τ s) := by simp [X0,hs.1.ne']
  have Ueq (s : ℝ)(hs : s ∈ J) : U0 s = dx (τ s) := by simp [U0,hs.1.ne']
  have pair (s : ℝ)(hs : s ∈ J) : γ (τ s) = (X0 s,s) :=
    Prod.ext (Xeq s hs).symm (yin s hs)
  have hp (s : ℝ)(hs : s ∈ J) : 0 < H (X0 s,s) := by
    rw [← pair s hs]; exact hHpos _ (en s hs)
  have slope (s : ℝ)(hs : s ∈ J) : |U0 s| < 1 ∧
      Real.sqrt (1-(U0 s)^2) = dy (τ s) ∧
      dx (τ s)/dy (τ s)=U0 s / Real.sqrt (1-(U0 s)^2) := by
    rw [Ueq s hs]
    have eq : (1:ℝ)^2*(1^2*(dx (τ s))^2+(dy (τ s))^2)=1 := by
      simpa [dx,dy] using geo.unit _ (en s hs)
    have A := actual_graph_slope (μ:=1) (W:=1) (dx:=dx (τ s)) (dy:=dy (τ s))
      one_pos one_pos (hspeed _ (en s hs)) eq
    simpa using A
  have xjet (s : ℝ)(hs : s ∈ J) :
      HasDerivAt X0 (graphSlope 1 (axisGraphJet X0 U0 s)) s := by
    have E : X0 =ᶠ[𝓝 s] fun z => x (τ z) :=
      (show ∀ᶠ z in 𝓝 s, z∈J from isOpen_Ioo.mem_nhds hs).mono fun z hz=>Xeq z hz
    have T : HasDerivAt (fun z => x (τ z)) (dx (τ s)/dy (τ s)) s := by
      rw [div_eq_mul_inv]
      change HasDerivAt (x ∘ τ) _ s
      exact (xd _ (en s hs)).comp s (τd s hs)
    rw [(slope s hs).2.2] at T
    simpa [graphSlope,axisGraphJet] using T.congr_of_eventuallyEq E
  have uj (s : ℝ)(hs : s ∈ J) : DifferentiableAt ℝ U0 s := by
    have E : U0 =ᶠ[𝓝 s] fun z => dx (τ z) :=
      (show ∀ᶠ z in 𝓝 s,z∈J from isOpen_Ioo.mem_nhds hs).mono fun z hz=>Ueq z hz
    have dX : DifferentiableAt ℝ (fun z=>dx (τ z)) s :=
      (((geo.smooth _ (en s hs)).derivWithin (m:=∞) (by simp)).differentiableAt (by simp)).fst.comp s
        ((τs s hs).differentiableAt (by simp))
    exact dX.congr_of_eventuallyEq E
  have mom (s : ℝ)(hs : s ∈ J) :
      HasDerivAt (graphMomentum H X0 U0) (s*graphSource 1 H (axisGraphJet X0 U0 s)) s := by
    have E : graphMomentum H X0 U0 =ᶠ[𝓝 s] fun z => P (τ z) := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with z hz
      simp only [graphMomentum,P,polarGeodesicWeight,Ueq z hz,pair z hz]
    have pd := polarGeodesic_momentum hH geo (en s hs) (hpos _ (en s hs)) (hHpos _ (en s hs))
    have T : HasDerivAt (fun z=>P (τ z))
        (((γ (τ s)).2 * orbitD 0 H (γ (τ s))) * (dy (τ s))⁻¹) s := by
      change HasDerivAt (P ∘ τ) _ s
      exact pd.comp s (τd s hs)
    rw [pair s hs,←(slope s hs).2.1] at T
    convert T.congr_of_eventuallyEq E using 1
    simp [graphSource,axisGraphJet,div_eq_mul_inv,mul_assoc]
  have Xlim : Tendsto X0 (𝓝[>] (0:ℝ)) (𝓝 x₀) :=
    (xlim.comp τright).congr' ((show ∀ᶠ s in 𝓝[>] (0:ℝ), s∈Ioi 0 from self_mem_nhdsWithin).mono
      fun s hs=>by simp [X0,hs.ne',x])
  have Ulim : Tendsto U0 (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have L : Tendsto (fun s:ℝ=>(B/c)*s) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      have hc : Continuous (fun s:ℝ=>(B/c)*s) := continuous_const.mul continuous_id
      simpa using (hc.continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds
    apply polar_endpoint_small hr L
    intro s hs
    rw [Ueq s hs]
    have A : |dx (τ s)| ≤ B/c*y (τ s) := (ends _ (en s hs)).2.2.2
    rw [yin s hs] at A
    exact A
  have Xc := continuous_right_endpoint hr
    (fun s hs=>(xjet s hs).continuousAt.continuousWithinAt) Xlim (by simp [X0])
  have Uc := continuous_right_endpoint hr
    (fun s hs=>(uj s hs).continuousAt.continuousWithinAt) Ulim (by simp [U0])
  have positive (s : ℝ)(hs : s ∈ Ico 0 r) : 0 < H (X0 s,s) := by
    rcases eq_or_lt_of_le hs.1 with e|p
    · rw [←e]
      simp only [X0,ite_true]
      exact h.c_pos.trans_le (h.lower _ ⟨xmem,⟨le_rfl,h.eta_pos.le⟩⟩)
    · exact hp s ⟨p,hs.2⟩
  have small (s : ℝ)(hs : s ∈ Ico 0 r) : |U0 s| < 1 := by
    rcases eq_or_lt_of_le hs.1 with e|p
    · rw [←e]; simp [U0]
    · exact (slope s ⟨p,hs.2⟩).1
  let X := axisEvenGraph X0
  let U := axisOddMomentum U0
  have reg := reflected_axis_graph_smooth one_ne_zero hr hH hev Xc Uc (by simp [U0])
    positive small xjet uj mom
  have Xev : Function.Even X := by
    intro s; simp [X,axisEvenGraph,abs_neg]
  have Uodd : Function.Odd U := by
    intro s
    rcases lt_trichotomy s 0 with hs|hs|hs
    · simp [U,axisOddMomentum,neg_nonneg.mpr hs.le,not_le.mpr hs,abs_neg]
    · simp [hs,U,axisOddMomentum,U0]
    · simp [U,axisOddMomentum,not_le.mpr (neg_lt_zero.mpr hs),hs.le,abs_neg]
  have Xzero : X 0 = x₀ := by simp [X,axisEvenGraph,X0]
  have Uzero : U 0 = 0 := by simp [U,axisOddMomentum,U0]
  have Zd : deriv X 0 = 0 := polar_even_deriv_zero
    ((reg.1.contDiffAt (isOpen_Ioo.mem_nhds (show (0:ℝ)∈Ioo (-r) r from
      ⟨neg_lt_zero.mpr hr,hr⟩))).differentiableAt (by simp)) Xev
  refine ⟨x₀,r,X,U,τ,xmem,hr,Xzero,Uzero,Zd,reg.1,reg.2,Xev,Uodd,xlim,τlim,?_⟩
  intro s hs
  have xe : X =ᶠ[𝓝 s] X0 := by
    filter_upwards [eventually_gt_nhds hs.1] with z hz
    simp [X,axisEvenGraph,abs_of_pos hz]
  have ue : U =ᶠ[𝓝 s] U0 := by
    filter_upwards [eventually_gt_nhds hs.1] with z hz
    simp [U,axisOddMomentum,abs_of_pos hz,hz.le]
  have xeq := xe.eq_of_nhds
  have ueq := ue.eq_of_nhds
  refine ⟨en s hs,?_,ueq.trans (Ueq s hs),?_,?_,?_,?_⟩
  · simpa only [xeq] using pair s hs
  · simpa only [xeq] using hp s hs
  · simpa only [ueq] using (slope s hs).1
  · simpa only [axisGraphJet,xeq,ueq] using (xjet s hs).congr_of_eventuallyEq xe
  · have E : graphMomentum H X U =ᶠ[𝓝 s] graphMomentum H X0 U0 := by
      filter_upwards [xe,ue] with z xz uz
      simp only [graphMomentum,xz,uz]
    simpa only [axisGraphJet,xeq,ueq] using (mom s hs).congr_of_eventuallyEq E

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
