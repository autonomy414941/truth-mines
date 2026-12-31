/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.RouthianTranslationDirect
import Mathlib.Tactic

/-! # Infinitesimal conformal covariance on the physical orbit plane

With the physical normal derivative retaining the modulus, the
infinitesimal conformal Lie transport of scalars, covectors,
divergence, and the scalar gradient inner product follows from
the actual two Cauchy–Riemann equations. No abstract gauge action
or invariant field equation is postulated.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

structure ConformalGauge where
  u : OrbitPlane→ℝ
  η : OrbitPlane→ℝ
  us : ContDiff ℝ ∞ u
  ηs : ContDiff ℝ ∞ η

variable (μ:ℝ)(G:ConformalGauge)

def GaugeCR (U:Set OrbitPlane):Prop:=
  ∀p∈U,d μ 0 G.u p=d μ 1 G.η p∧d μ 1 G.u p= -d μ 0 G.η p

def gaugeDilation : OrbitPlane→ℝ:=d μ 0 G.u

def gaugeDrift (f:OrbitPlane→ℝ)(p:OrbitPlane):ℝ:=
  G.u p*d μ 0 f p+G.η p*d μ 1 f p

def gaugeCovector (W:Fin 2→OrbitPlane→ℝ)(i:Fin 2)(p:OrbitPlane):ℝ:=
  gaugeDrift μ G (W i) p+d μ i G.u p*W 0 p+d μ i G.η p*W 1 p

theorem gaugeDrift_smoothAt {f:OrbitPlane→ℝ}{p:OrbitPlane}(hf:ContDiffAt ℝ ∞ f p):
    ContDiffAt ℝ ∞ (gaugeDrift μ G f) p:=
  (G.us.contDiffAt.mul (d_smoothAt μ 0 hf)).add (G.ηs.contDiffAt.mul (d_smoothAt μ 1 hf))

theorem gaugeDrift_smoothOn {U:Set OrbitPlane}(ho:IsOpen U){f:OrbitPlane→ℝ}
    (hf:ContDiffOn ℝ ∞ f U):ContDiffOn ℝ ∞ (gaugeDrift μ G f) U:=
  fun _ hp=>(gaugeDrift_smoothAt μ G (hf.contDiffAt (ho.mem_nhds hp))).contDiffWithinAt

theorem gaugeDrift_product {f g:OrbitPlane→ℝ}{p:OrbitPlane}
    (hf:DifferentiableAt ℝ f p)(hg:DifferentiableAt ℝ g p):
    gaugeDrift μ G (fun q=>f q*g q) p=gaugeDrift μ G f p*g p+f p*gaugeDrift μ G g p:=by
  unfold gaugeDrift
  rw [d_product μ 0 hf hg,d_product μ 1 hf hg]
  ring

theorem gaugeDrift_sum {f g:OrbitPlane→ℝ}{p:OrbitPlane}
    (hf:DifferentiableAt ℝ f p)(hg:DifferentiableAt ℝ g p):
    gaugeDrift μ G (fun q=>f q+g q) p=gaugeDrift μ G f p+gaugeDrift μ G g p:=by
  unfold gaugeDrift
  rw [d_sumTwo μ 0 hf hg,d_sumTwo μ 1 hf hg]
  ring

theorem gaugeDrift_scale (a:ℝ){f:OrbitPlane→ℝ}{p:OrbitPlane}
    (hf:DifferentiableAt ℝ f p):
    gaugeDrift μ G (fun q=>a*f q) p=a*gaugeDrift μ G f p:=by
  unfold gaugeDrift
  rw [d_scale μ 0 a hf,d_scale μ 1 a hf]
  ring

theorem gaugeDrift_local_eq {f g:OrbitPlane→ℝ}{p:OrbitPlane}(E:f=ᶠ[𝓝 p]g):
    gaugeDrift μ G f p=gaugeDrift μ G g p:=by
  unfold gaugeDrift
  rw [d_local_eq μ 0 E,d_local_eq μ 1 E]

theorem gaugeDrift_d_commute (i:Fin 2){f:OrbitPlane→ℝ}{p:OrbitPlane}
    (hf:ContDiffAt ℝ ∞ f p):
    d μ i (gaugeDrift μ G f) p=gaugeDrift μ G (d μ i f) p+
      d μ i G.u p*d μ 0 f p+d μ i G.η p*d μ 1 f p:=by
  have h0: DifferentiableAt ℝ (d μ 0 f) p:=(d_smoothAt μ 0 hf).differentiableAt (by simp)
  have h1: DifferentiableAt ℝ (d μ 1 f) p:=(d_smoothAt μ 1 hf).differentiableAt (by simp)
  have hu:=G.us.differentiable (by simp) p
  have hv:=G.ηs.differentiable (by simp) p
  unfold gaugeDrift
  rw [d_sumTwo μ i (f:=fun q=>G.u q*d μ 0 f q) (g:=fun q=>G.η q*d μ 1 f q)
    (hu.mul h0) (hv.mul h1),d_product μ i (f:=G.u) (g:=d μ 0 f) hu h0,
    d_product μ i (f:=G.η) (g:=d μ 1 f) hv h1,
    d_commute μ i 0 hf,d_commute μ i 1 hf]
  ring

theorem gaugeCovector_gradient (i:Fin 2){f:OrbitPlane→ℝ}{p:OrbitPlane}
    (hf:ContDiffAt ℝ ∞ f p):
    gaugeCovector μ G (fun j=>d μ j f) i p=d μ i (gaugeDrift μ G f) p:=
  (gaugeDrift_d_commute μ G i hf).symm

theorem gauge_harmonic {U:Set OrbitPlane}(ho:IsOpen U)(hcr:GaugeCR μ G U)
    {p:OrbitPlane}(hp:p∈U):
    laplacian μ G.u p=0∧laplacian μ G.η p=0:=by
  have E0:d μ 0 G.u=ᶠ[𝓝 p] d μ 1 G.η:=by
    filter_upwards [ho.mem_nhds hp] with q hq
    exact (hcr q hq).1
  have E1:d μ 1 G.u=ᶠ[𝓝 p] fun q=> -d μ 0 G.η q:=by
    filter_upwards [ho.mem_nhds hp] with q hq
    exact (hcr q hq).2
  have E2:d μ 0 G.η=ᶠ[𝓝 p] fun q=> -d μ 1 G.u q:=by
    filter_upwards [ho.mem_nhds hp] with q hq
    linarith [(hcr q hq).2]
  have E3:d μ 1 G.η=ᶠ[𝓝 p] d μ 0 G.u:=E0.symm
  unfold laplacian divergence
  simp only [Fin.sum_univ_two]
  constructor
  · rw [d_local_eq μ 0 E0,d_local_eq μ 1 E1,
      show (fun q=> -d μ 0 G.η q)=fun q=> -1*d μ 0 G.η q by funext q;ring,
      d_scale_nonzero μ 1 (by norm_num : (-1:ℝ)≠0),d_commute μ 0 1 G.ηs.contDiffAt]
    ring
  · rw [d_local_eq μ 0 E2,d_local_eq μ 1 E3,
      show (fun q=> -d μ 1 G.u q)=fun q=> -1*d μ 1 G.u q by funext q;ring,
      d_scale_nonzero μ 0 (by norm_num : (-1:ℝ)≠0),d_commute μ 0 1 G.us.contDiffAt]
    ring

theorem gauge_dilation_harmonic {U:Set OrbitPlane}(ho:IsOpen U)(hcr:GaugeCR μ G U)
    {p:OrbitPlane}(hp:p∈U):
    laplacian μ (gaugeDilation μ G) p=0:=by
  have E:laplacian μ G.u=ᶠ[𝓝 p] fun _=>0:=by
    filter_upwards [ho.mem_nhds hp] with q hq
    exact (gauge_harmonic μ G ho hcr hq).1
  unfold gaugeDilation
  rw [←d_laplacian_translation μ ho G.us.contDiffOn hp,d_local_eq μ 0 E]
  simp [d,directional_const]

theorem gaugeCovector_product {U:Set OrbitPlane}(ho:IsOpen U)
    {ρ:OrbitPlane→ℝ}{W:Fin 2→OrbitPlane→ℝ}
    (rs:ContDiffOn ℝ ∞ ρ U)(ws:∀i,ContDiffOn ℝ ∞ (W i) U)
    (i:Fin 2){p:OrbitPlane}(hp:p∈U):
    gaugeCovector μ G (fun j q=>ρ q*W j q) i p=
      gaugeDrift μ G ρ p*W i p+ρ p*gaugeCovector μ G W i p:=by
  unfold gaugeCovector
  rw [gaugeDrift_product μ G ((rs.contDiffAt (ho.mem_nhds hp)).differentiableAt (by simp))
      (((ws i).contDiffAt (ho.mem_nhds hp)).differentiableAt (by simp))]
  ring

theorem gaugeCovector_divergence {U:Set OrbitPlane}(ho:IsOpen U)(hcr:GaugeCR μ G U)
    {W:Fin 2→OrbitPlane→ℝ}(ws:∀i,ContDiffOn ℝ ∞ (W i) U){p:OrbitPlane}(hp:p∈U):
    divergence μ (gaugeCovector μ G W) p=gaugeDrift μ G (divergence μ W) p+
      2*gaugeDilation μ G p*divergence μ W p:=by
  have W0(i:Fin 2):ContDiffAt ℝ ∞ (W i) p:=(ws i).contDiffAt (ho.mem_nhds hp)
  have Wd(i:Fin 2):DifferentiableAt ℝ (W i) p:=(W0 i).differentiableAt (by simp)
  have D(i:Fin 2):d μ i (gaugeCovector μ G W i) p=
    gaugeDrift μ G (d μ i (W i)) p+
    d μ i G.u p*d μ 0 (W i) p+d μ i G.η p*d μ 1 (W i) p+
    d μ i (d μ i G.u) p*W 0 p+d μ i G.u p*d μ i (W 0) p+
    d μ i (d μ i G.η) p*W 1 p+d μ i G.η p*d μ i (W 1) p:=by
    have a:= (gaugeDrift_smoothAt μ G (W0 i)).differentiableAt (by simp)
    have b:DifferentiableAt ℝ (d μ i G.u) p:= (d_smoothAt μ i G.us.contDiffAt).differentiableAt (by simp)
    have c:DifferentiableAt ℝ (d μ i G.η) p:= (d_smoothAt μ i G.ηs.contDiffAt).differentiableAt (by simp)
    unfold gaugeCovector
    rw [d_sumTwo μ i (f:=fun q=>gaugeDrift μ G (W i) q+d μ i G.u q*W 0 q)
      (g:=fun q=>d μ i G.η q*W 1 q) (a.add (b.mul (Wd 0))) (c.mul (Wd 1)),
      d_sumTwo μ i (f:=gaugeDrift μ G (W i)) (g:=fun q=>d μ i G.u q*W 0 q) a (b.mul (Wd 0)),
      d_product μ i (f:=d μ i G.u) (g:=W 0) b (Wd 0),
      d_product μ i (f:=d μ i G.η) (g:=W 1) c (Wd 1),
      gaugeDrift_d_commute μ G i (W0 i)]
    ring
  have L:gaugeDrift μ G (divergence μ W) p=
      gaugeDrift μ G (d μ 0 (W 0)) p+gaugeDrift μ G (d μ 1 (W 1)) p:=by
    unfold divergence
    simp only [Fin.sum_univ_two]
    exact gaugeDrift_sum μ G ((d_smoothAt μ 0 (W0 0)).differentiableAt (by simp))
      ((d_smoothAt μ 1 (W0 1)).differentiableAt (by simp))
  have H:=gauge_harmonic μ G ho hcr hp
  unfold laplacian divergence at H
  simp only [Fin.sum_univ_two] at H
  rw [L]
  unfold divergence gaugeDilation
  simp only [Fin.sum_univ_two,D,(hcr p hp).1,(hcr p hp).2]
  linear_combination W 0 p*H.1+W 1 p*H.2

theorem gaugeDrift_laplacian {U:Set OrbitPlane}(ho:IsOpen U)(hcr:GaugeCR μ G U)
    {f:OrbitPlane→ℝ}(fs:ContDiffOn ℝ ∞ f U){p:OrbitPlane}(hp:p∈U):
    laplacian μ (gaugeDrift μ G f) p=gaugeDrift μ G (laplacian μ f) p+
      2*gaugeDilation μ G p*laplacian μ f p:=by
  have H:=gaugeCovector_divergence μ G ho hcr (W:=fun j=>d μ j f)
    (fun j=>d_smoothOn μ j ho fs) hp
  have E:laplacian μ (gaugeDrift μ G f) p=divergence μ (gaugeCovector μ G (fun j=>d μ j f)) p:=by
    unfold laplacian divergence
    apply Finset.sum_congr rfl
    intro i _
    apply d_local_eq μ i
    filter_upwards [ho.mem_nhds hp] with q hq
    exact (gaugeCovector_gradient μ G i (fs.contDiffAt (ho.mem_nhds hq))).symm
  rw [E]
  exact H

theorem gaugeCovector_dot {U:Set OrbitPlane}(hcr:GaugeCR μ G U)
    {W V:Fin 2→OrbitPlane→ℝ}{p:OrbitPlane}(hp:p∈U)
    (ws:∀i,DifferentiableAt ℝ (W i) p)(vs:∀i,DifferentiableAt ℝ (V i) p):
    (∑i,(gaugeCovector μ G W i p*V i p+W i p*gaugeCovector μ G V i p))=
    gaugeDrift μ G (fun q=>∑i,W i q*V i q) p+
      2*gaugeDilation μ G p*(∑i,W i p*V i p):=by
  simp only [Fin.sum_univ_two]
  rw [gaugeDrift_sum μ G (f:=fun q=>W 0 q*V 0 q) (g:=fun q=>W 1 q*V 1 q)
    ((ws 0).mul (vs 0)) ((ws 1).mul (vs 1)),
    gaugeDrift_product μ G (ws 0) (vs 0),gaugeDrift_product μ G (ws 1) (vs 1)]
  unfold gaugeCovector gaugeDilation
  rw [(hcr p hp).1,(hcr p hp).2]
  ring

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
