module

public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.TraceFlux
public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Statement.HorizonModel
public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.RouthianVariational
import Mathlib.Tactic

/-! # Recovering the horizon flux limit from first order rod data

Only the normal current has to vanish. In particular no tangential current
is set to zero at a rotation axis. The difference `du-dk`, rather than either
field alone, carries the cancellation of the logarithmic axis terms.
-/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Routhian

theorem HorizonFace.continuous_current (H : HorizonFace) {μ : ℝ} : Continuous (H.current μ) :=
  continuous_const.mul ((H.continuous_offset.mul H.continuous_axial).mul H.continuous_normal)

/-- Inward lapse derivative has opposite coordinate signs at the two ends.
Thus pointwise domination of both area-density profiles implies a nonnegative
single entropy. No sign on the twist is used in this elementary implication. -/
theorem horizonEntropy_nonneg_of_domination {μ c d : ℝ} (hy : c≤d) {L R : HorizonFace}
    (h : ∀y∈Set.Icc c d, 0≤L.offset y ∧ 0≤R.offset y ∧ 0≤L.axial y ∧ 0≤R.axial y ∧
      0≤L.lapseNormal y ∧ R.lapseNormal y≤0) :
    0≤horizonEntropy μ c d L R := by
  apply intervalIntegral.integral_nonneg hy
  intro y iy
  obtain ⟨dL,dR,vL,vR,nL,nR⟩ := h y iy
  unfold HorizonFace.current
  have wl : 0≤L.offset y*L.axial y*L.lapseNormal y := mul_nonneg (mul_nonneg dL vL) nL
  have wr : R.offset y*R.axial y*R.lapseNormal y≤0 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg dR vR) nR
  have w : 0≤2*μ⁻¹^2 := by positivity
  exact sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr w) wl).trans
    (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr w) wr))

private theorem expand_flux (U V Y dk du dY : (ℝ×ℝ)→ℝ) (i : Fin 2) (p : ℝ×ℝ)
    (hu : DifferentiableAt ℝ U p) (hv : DifferentiableAt ℝ V p) :
    let D:=directional (directions i)
    routhianVariationFlux U V Y dk du dY i p =
      2*(U p*V p*D dk p)-2*(dk p*V p*D U p)+2*(U p*(du p-dk p)*D V p)+
        U p*(dY p/V p^3)*D Y p := by
  dsimp only
  fin_cases i <;> simp only [routhianVariationFlux,dxConformal,dyConformal,
    directional_mul_real _ hu hv,div_eq_mul_inv] <;> norm_num [directions] <;> ring

private theorem bound_four {a b c d m t : ℝ} (a₀ : |a|≤m^3*t) (b₀ : |b|≤m^3*t)
    (c₀ : |c|≤m^3*t) (d₀ : |d|≤m^3*t) : |2*a-2*b+2*c+d|≤7*m^3*t := by
  have i:=abs_sub (2*a) (2*b)
  have j:=abs_add_le (2*a-2*b) (2*c)
  have k:=abs_add_le (2*a-2*b+2*c) d
  simp only [abs_mul,abs_of_pos (show (0:ℝ)<2 by norm_num)] at i j
  linarith

private theorem small_first {u v w M t : ℝ}
    (hu : |u|≤M*t) (hv : |v|≤M) (hw : |w|≤M) :
    |u*v*w|≤M^3*t := by
  have hM : 0 ≤ M := (abs_nonneg _).trans hv
  have hMt : 0 ≤ M*t := (abs_nonneg _).trans hu
  rw [abs_mul,abs_mul]
  calc
    _ ≤ (M*t)*M*M := by gcongr
    _ = _ := by ring

private theorem small_second {u v w M t : ℝ}
    (hu : |u|≤M) (hv : |v|≤M*t) (hw : |w|≤M) :
    |u*v*w|≤M^3*t := by rw [mul_comm u v]; exact small_first hv hu hw

private theorem small_third {u v w M t : ℝ}
    (hu : |u|≤M) (hv : |v|≤M) (hw : |w|≤M*t) :
    |u*v*w|≤M^3*t := by
  have e : u*v*w=w*u*v := by ring
  rw [e]; exact small_first hw hu hv

/-- The horizon data control U and the difference in logarithms of the
two horizon area densities. At the axes V, du-dk and the normal twist
derivative vanish linearly. The remaining bounds are on fields or their
ordinary derivatives, never on the current or its boundary integral. -/
theorem horizon_flux_zero_of_rod_bounds {a b c d μ M : ℝ} (hab : a<b) (hcd : c<d) (hm : 0≤M)
    (U V Y dk du dY : (ℝ×ℝ)→ℝ)
    (smooth : ∀ p∈Ioo a b ×ˢ Ioo c d, DifferentiableAt ℝ U p ∧ DifferentiableAt ℝ V p)
    (bulk : ∀ p∈Ioo a b ×ˢ Ioo c d, ∀i : Fin 2,
      let D:=directional (directions i)
      |U p|≤M ∧ |V p|≤M ∧ |dk p|≤M ∧ |du p-dk p|≤M ∧ |dY p/V p^3|≤M ∧
      |D dk p|≤M ∧ |D U p|≤M ∧ |D V p|≤M ∧ |D Y p|≤M)
    (horizon : ∀ p∈Ioo a b ×ˢ Ioo c d,
      let t:=min (p.1-a) (b-p.1); |U p|≤M*t ∧ |dk p|≤M*t)
    (axis : ∀ p∈Ioo a b ×ˢ Ioo c d,
      let t:=min (p.2-c) (d-p.2); |V p|≤M*t ∧ |du p-dk p|≤M*t ∧
       |directional (directions 1) Y p|≤M*t) :
    Tendsto (shrunkRectBoundaryFlux a b c d (conformalWeights μ)
      (routhianVariationFlux U V Y dk du dY)) (𝓝[>] 0) (𝓝 0) := by
  let J:=routhianVariationFlux U V Y dk du dY
  let W:=max (μ⁻¹^2) 1
  have wpos : 0≤W := (show (0:ℝ)≤1 by norm_num).trans (le_max_right _ _)
  have eq : shrunkRectBoundaryFlux a b c d (conformalWeights μ) J =
      shrunkRectBoundaryFlux a b c d (fun _ _ => 1) (fun i p => conformalWeights μ i p*J i p) := by
    funext δ; simp only [shrunkRectBoundaryFlux,one_mul]
  change Tendsto (shrunkRectBoundaryFlux a b c d (conformalWeights μ) J) _ _
  rw [eq]
  apply FourCurrent.normal_collar_flux_tendsto (K:=W*(7*M^3)) hab hcd (by positivity)
  · intro p ip
    obtain ⟨_,hV,_,hf,hy,hdk,hU',hV',hY'⟩:=bulk p ip 0
    obtain ⟨su,sk⟩:=horizon p ip
    have e:=bound_four (small_first su hV hdk) (small_first sk hV hU')
      (small_first su hf hV') (small_first su hy hY')
    rw [abs_mul]; change |μ⁻¹^2| * |routhianVariationFlux U V Y dk du dY 0 p|≤_
    rw [abs_of_nonneg (sq_nonneg _),expand_flux _ _ _ _ _ _ _ _ (smooth p ip).1 (smooth p ip).2]
    exact (mul_le_mul (le_max_left _ _) e (abs_nonneg _) wpos).trans_eq (by ring)
  · intro p ip
    obtain ⟨hU,hV,hk,hf,hy,hdk,hU',hV',hY'⟩:=bulk p ip 1
    obtain ⟨sv,sf,st⟩:=axis p ip
    have e:=bound_four (small_second hU sv hdk) (small_second hk sv hU')
      (small_second hU sf hV') (small_third hU hy st)
    rw [abs_mul]; change |(1:ℝ)| * |routhianVariationFlux U V Y dk du dY 1 p|≤_
    rw [abs_one,expand_flux _ _ _ _ _ _ _ _ (smooth p ip).1 (smooth p ip).2]
    exact (mul_le_mul (le_max_right _ _) e (abs_nonneg _) wpos).trans_eq (by ring)

private theorem triple_trace {u v w U V W M t : ℝ}
    (_hu : |u|≤M) (hv : |v|≤M) (hw : |w|≤M) (hU : |U|≤M) (hV : |V|≤M)
    (tu : |u-U|≤M*t) (tv : |v-V|≤M*t) (tw : |w-W|≤M*t) :
    |u*v*w-U*V*W|≤3*M^3*t := by
  have h1 := small_first tu hv hw; have h2 := small_second hU tv hw
  have h3 := small_third hU hV tw
  rw [show u*v*w-U*V*W=(u-U)*v*w+U*(v-V)*w+U*V*(w-W) by ring]
  exact (abs_add_le _ _).trans (by linarith [abs_add_le ((u-U)*v*w) (U*(v-V)*w)])

/-- The limit is computed from three physical traces on each horizon. -/
theorem horizon_flux_of_physical_traces {a b c d μ M : ℝ} (hab : a<b) (hcd : c<d) (hm : 0≤M)
    (U V Y dk du dY : (ℝ×ℝ)→ℝ)
    (smooth : ∀ p∈Ioo a b ×ˢ Ioo c d, DifferentiableAt ℝ U p ∧ DifferentiableAt ℝ V p)
    (bulk : ∀ p∈Ioo a b ×ˢ Ioo c d, ∀i : Fin 2,
      let D:=directional (directions i)
      |U p|≤M ∧ |V p|≤M ∧ |dk p|≤M ∧ |du p-dk p|≤M ∧ |dY p/V p^3|≤M ∧
      |D dk p|≤M ∧ |D U p|≤M ∧ |D V p|≤M ∧ |D Y p|≤M)
    (horizon : ∀ p∈Ioo a b ×ˢ Ioo c d, |U p|≤M*min (p.1-a) (b-p.1))
    (axis : ∀ p∈Ioo a b ×ˢ Ioo c d,
      let t:=min (p.2-c) (d-p.2); |V p|≤M*t ∧ |du p-dk p|≤M*t ∧
       |directional (directions 1) Y p|≤M*t)
    (P Q : HorizonFace) (T : HasHorizonTraces a b c d M dk V U P Q)
    (cont : ContinuousOn (fun p => conformalWeights μ 0 p *
      routhianVariationFlux U V Y dk du dY 0 p) (Ioo a b ×ˢ Ioo c d)) :
    Tendsto (shrunkRectBoundaryFlux a b c d (conformalWeights μ)
      (routhianVariationFlux U V Y dk du dY)) (𝓝[>] 0) (𝓝 (horizonEntropy μ c d P Q)) := by
  let J:=routhianVariationFlux U V Y dk du dY
  let W:=max (μ⁻¹^2) 1
  have wpos : 0≤W := (show (0:ℝ)≤1 by norm_num).trans (le_max_right _ _)
  have eq : shrunkRectBoundaryFlux a b c d (conformalWeights μ) J =
      shrunkRectBoundaryFlux a b c d (fun _ _ => 1) (fun i p => conformalWeights μ i p*J i p) := by
    funext t; simp only [shrunkRectBoundaryFlux,one_mul]
  change Tendsto (shrunkRectBoundaryFlux a b c d (conformalWeights μ) J) _ _
  rw [eq]
  apply rectFlux_tendsto_traces (C:=W*(12*M^3)) hab hcd (by positivity)
    P.continuous_current Q.continuous_current cont
  · intro p ip
    obtain ⟨_,hV,hk,hf,hy,hdk,hU',hV',hY'⟩ := bulk p ip 0
    have su := horizon p ip
    let H := if p.1≤(a+b)/2 then P else Q
    let t := min (p.1-a) (b-p.1)
    have ht : 0≤t := le_min (by linarith [ip.1.1]) (by linarith [ip.1.2])
    obtain ⟨hK,hA,_,tK,tA,tN⟩ := T p ip
    change |H.offset p.2| ≤ M at hK
    change |H.axial p.2| ≤ M at hA
    have hprod := triple_trace hk hV hU' hK hA tK tA tN
    have p1 := small_first su hV hdk; have p2 := small_first su hf hV'
    have p3 := small_first su hy hY'
    have hdiff : |routhianVariationFlux U V Y dk du dY 0 p +
        2*(H.offset p.2*H.axial p.2*H.lapseNormal p.2)| ≤12*M^3*t := by
      rw [expand_flux _ _ _ _ _ _ _ _ (smooth p ip).1 (smooth p ip).2]
      have a0:=abs_le.mp p1; have b0:=abs_le.mp p2; have c0:=abs_le.mp p3
      have d0:=abs_le.mp hprod
      apply abs_le.mpr; constructor <;> dsimp only [t] at * <;> linarith
    have side : sideValue a b (P.current μ) (Q.current μ) p = H.current μ p.2 := by
      dsimp [sideValue,H]; split <;> rfl
    rw [side,show conformalWeights μ 0 p*J 0 p-H.current μ p.2 =
      μ⁻¹^2*(J 0 p+2*(H.offset p.2*H.axial p.2*H.lapseNormal p.2)) by
      unfold HorizonFace.current;change μ⁻¹^2*_-_=_;ring,abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_mul (le_max_left _ _) hdiff (abs_nonneg _) wpos).trans_eq (by ring)
  · intro p ip
    obtain ⟨hU,hV,hk,hf,hy,hdk,hU',hV',hY'⟩:=bulk p ip 1
    obtain ⟨sv,sf,st⟩:=axis p ip
    have e:=bound_four (small_second hU sv hdk) (small_second hk sv hU')
      (small_second hU sf hV') (small_third hU hy st)
    rw [abs_mul]; change |(1:ℝ)| * |routhianVariationFlux U V Y dk du dY 1 p|≤_
    rw [abs_one,expand_flux _ _ _ _ _ _ _ _ (smooth p ip).1 (smooth p ip).2]
    have hle : (7:ℝ)*M^3 ≤ 12*M^3 := by nlinarith [pow_nonneg hm 3]
    have tpos := le_min (sub_nonneg.mpr ip.2.1.le) (sub_nonneg.mpr ip.2.2.le)
    exact (mul_le_mul (le_max_right _ _) e (abs_nonneg _) wpos).trans
      (by nlinarith [mul_nonneg wpos (mul_nonneg (sub_nonneg.mpr hle) tpos)])

end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Routhian
