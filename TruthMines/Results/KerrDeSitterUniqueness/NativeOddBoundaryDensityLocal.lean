/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeOddBoundaryDensityComparison
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskGreenBounds
public import TruthMines.Results.KerrDeSitterUniqueness.NativeMicroscopicQPeriodizationGeometry
import Mathlib.Tactic

/-! The normalized boundary comparison needs only smooth reflected
local profiles. A symmetric smooth extension preserves all local
germs, including the normal derivative and the actual Laplacian. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric MeasureTheory Filter Function
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

private def reflectedFlatDisk (r:ℝ):Set OrbitPlane:=
  microscopicEuclidean ⁻¹' ball (0:E₂) r

private theorem reflectedFlatDisk_open (r:ℝ):IsOpen (reflectedFlatDisk r):=
  isOpen_ball.preimage microscopicEuclidean_smooth.continuous

private theorem reflectedFlatDisk_flip {r x y:ℝ}
    (h:(x,y)∈reflectedFlatDisk r):(-x,y)∈reflectedFlatDisk r:=by
  have H:‖microscopicEuclidean (-x,y)‖=‖microscopicEuclidean (x,y)‖:=by
    rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq,Fin.sum_univ_two,Fin.sum_univ_two]
    simp [microscopicEuclidean]
  change dist (microscopicEuclidean (-x,y)) 0<r
  change dist (microscopicEuclidean (x,y)) 0<r at h
  simpa only [dist_zero_right,H] using h

private theorem exists_signed_flat_disk_extension {f:OrbitPlane→ℝ}
    {s:ℝ}(hs:s*s=1)
    (hf:ContDiffOn ℝ ∞ f (reflectedFlatDisk 2))
    (hpar:∀x y,(x,y)∈reflectedFlatDisk 1→f (-x,y)=s*f (x,y)):
    ∃g:OrbitPlane→ℝ,ContDiff ℝ ∞ g ∧
      (∀x y,g (-x,y)=s*g (x,y)) ∧ EqOn g f (reflectedFlatDisk 1):=by
  have hflat:ContDiffOn ℝ ∞ (f∘euclideanPlane) (ball (0:E₂) 2):=
    hf.comp euclideanPlane.contDiff.contDiffOn (fun z hz=>by
      change microscopicEuclidean (euclideanPlane z)∈ball (0:E₂) 2
      rwa [microscopicEuclidean_leftInv])
  obtain ⟨w,ws,we,_⟩:=exists_smooth_disk_extension (by norm_num:0<(1:ℝ))
    (by norm_num: (1:ℝ)<2) hflat
  let v:=w∘microscopicEuclidean
  have vs:ContDiff ℝ ∞ v:=ws.comp microscopicEuclidean_smooth
  have ve:EqOn v f (reflectedFlatDisk 1):=by
    intro p hp
    simpa only [v,Function.comp_apply,microscopicEuclidean_plane] using
      we (ball_subset_closedBall hp)
  let g:OrbitPlane→ℝ:=fun p=>(v p+s*v (-p.1,p.2))/2
  have hflip:ContDiff ℝ ∞ (fun p:OrbitPlane=>(-p.1,p.2)):=
    contDiff_fst.neg.prodMk contDiff_snd
  refine ⟨g,(vs.add (contDiff_const.mul (vs.comp hflip))).div_const _,?_,?_⟩
  · intro x y
    dsimp [g]
    rw [neg_neg]
    nlinarith only [hs,show s^2*v (-x,y)=v (-x,y) by rw [pow_two,hs,one_mul]]
  · rintro ⟨x,y⟩ hp
    dsimp [g]
    rw [ve hp,ve (reflectedFlatDisk_flip hp),hpar x y hp]
    nlinarith only [hs,show s^2*f (x,y)=f (x,y) by rw [pow_two,hs,one_mul]]

private theorem orbD_eqOn_flat_disk {f g:OrbitPlane→ℝ}
    (h:EqOn f g (reflectedFlatDisk 1))(i:Fin 2):
    EqOn (orbD i f) (orbD i g) (reflectedFlatDisk 1):=by
  intro p hp
  have E:f=ᶠ[𝓝 p]g:=by
    filter_upwards [(reflectedFlatDisk_open 1).mem_nhds hp] with q hq
    exact h hq
  unfold orbD
  rw [E.fderiv_eq]

private theorem conformalLaplacian_eqOn_flat_disk {f g:OrbitPlane→ℝ}
    (h:EqOn f g (reflectedFlatDisk 1)):
    EqOn (conformalLaplacian 1 f) (conformalLaplacian 1 g) (reflectedFlatDisk 1):=by
  intro p hp
  change (1:ℝ)⁻¹^2*orbD 0 (orbD 0 f) p+orbD 1 (orbD 1 f) p=
    (1:ℝ)⁻¹^2*orbD 0 (orbD 0 g) p+orbD 1 (orbD 1 g) p
  rw [orbD_eqOn_flat_disk (orbD_eqOn_flat_disk h 0) 0 hp,
    orbD_eqOn_flat_disk (orbD_eqOn_flat_disk h 1) 1 hp]

/-- Conditional comparison with only local reflected smoothness and
parity. Neither the cubic source bound nor positivity of the
edge derivative is inferred from a window construction. -/
theorem oddDensity_boundary_normal_comparison_local_all_lp {M pExp:ℝ}(hM:0≤M)(hpExp:1<pExp):
    ∃ r>0,r≤1/8 ∧ ∀ (f V:OrbitPlane→ℝ),
      ContDiffOn ℝ ∞ f (microscopicEuclidean ⁻¹' ball (0:E₂) 2)→
      (∀x y,microscopicEuclidean (x,y)∈ball (0:E₂) 1→f (-x,y)= -f (x,y))→
      ContDiffOn ℝ ∞ V (microscopicEuclidean ⁻¹' ball (0:E₂) 2)→
      (∀x y,microscopicEuclidean (x,y)∈ball (0:E₂) 1→V (-x,y)=V (x,y))→
      (∀p,0<p.1→microscopicEuclidean p∈ball 0 1→0<f p)→
      (∀y,microscopicEuclidean (0,y)∈ball 0 1→0<orbD 0 f (0,y))→
      (∀p,0<p.1→microscopicEuclidean p∈ball 0 1→
        conformalLaplacian 1 f p= -(V p*f p))→
      (∀x∈ball (0:E₂) 1,0≤V (euclideanPlane x))→
      (∫ x in ball (0:E₂) 1,|V (euclideanPlane x)|^pExp)≤M→
      (∀p:OrbitPlane,0<p.1→microscopicEuclidean p∈closedBall (0:E₂) r→
        p.1*orbD 0 f (0,0)/512≤f p ∧ f p≤512*p.1*orbD 0 f (0,0)) ∧
      (∀y:ℝ,microscopicEuclidean (0,y)∈closedBall (0:E₂) r→
        orbD 0 f (0,0)/512≤orbD 0 f (0,y) ∧ orbD 0 f (0,y)≤512*orbD 0 f (0,0)):=by
  obtain ⟨r,hr,hr1,H⟩:=oddDensity_boundary_normal_comparison_all_lp hM hpExp
  refine ⟨r,hr,hr1,?_⟩
  intro f V fs fo Vs Ve hpos hedge hEq hV hMom
  obtain ⟨g,gs,go,ge⟩:=exists_signed_flat_disk_extension (by norm_num: (-1:ℝ)*(-1)=1)
    fs (fun x y hp=>by simpa using fo x y hp)
  obtain ⟨W,Ws,Wo,We⟩:=exists_signed_flat_disk_extension (by norm_num: (1:ℝ)*1=1)
    Vs (fun x y hp=>by simpa using Ve x y hp)
  have dEq:=orbD_eqOn_flat_disk ge 0
  have lEq:=conformalLaplacian_eqOn_flat_disk ge
  have hposg(p:OrbitPlane)(hp:0<p.1)(hb:microscopicEuclidean p∈ball 0 1):0<g p:=by
    rw [ge hb]; exact hpos p hp hb
  have hedgeg(y:ℝ)(hb:microscopicEuclidean (0,y)∈ball 0 1):0<orbD 0 g (0,y):=by
    rw [dEq hb]; exact hedge y hb
  have hEqg(p:OrbitPlane)(hp:0<p.1)(hb:microscopicEuclidean p∈ball 0 1):
      conformalLaplacian 1 g p= -(W p*g p):=by
    rw [lEq hb,ge hb,We hb]
    exact hEq p hp hb
  have hWe(x:E₂)(hx:x∈ball 0 1):W (euclideanPlane x)=V (euclideanPlane x):=
    We (show microscopicEuclidean (euclideanPlane x)∈ball 0 1 by rwa [microscopicEuclidean_leftInv])
  have hVg(x:E₂)(hx:x∈ball 0 1):0≤W (euclideanPlane x):=by rw [hWe x hx]; exact hV x hx
  have hMomg:(∫ x in ball (0:E₂) 1,|W (euclideanPlane x)|^pExp)≤M:=by
    have E:(∫ x in ball (0:E₂) 1,|W (euclideanPlane x)|^pExp)=
        ∫ x in ball (0:E₂) 1,|V (euclideanPlane x)|^pExp:=
      setIntegral_congr_fun measurableSet_ball (fun x hx=>by rw [hWe x hx])
    rwa [E]
  have K:=H g W gs (by simpa using go) Ws (by simpa using Wo) hposg hedgeg hEqg hVg hMomg
  have h0:(0,0)∈reflectedFlatDisk 1:=by
    apply mem_ball_zero_iff.mpr
    have E:=microscopicEuclidean_norm_le ((0,0):OrbitPlane)
    norm_num at E
    rw [E,norm_zero]
    norm_num
  refine ⟨?_,?_⟩
  · intro p hp hb
    have h1:p∈reflectedFlatDisk 1:=by
      change microscopicEuclidean p∈ball (0:E₂) 1
      exact mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hb).trans_lt (hr1.trans_lt (by norm_num)))
    have Kp:=K.1 p hp hb
    rwa [ge h1,dEq h0] at Kp
  · intro y hy
    have h1:(0,y)∈reflectedFlatDisk 1:=by
      change microscopicEuclidean (0,y)∈ball (0:E₂) 1
      exact mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hy).trans_lt (hr1.trans_lt (by norm_num)))
    have Ky:=K.2 y hy
    rwa [dEq h1,dEq h0] at Ky

/-- The original local cubic comparison, unchanged. -/
theorem oddDensity_boundary_normal_comparison_local_all {M:ℝ}(hM:0≤M):
    ∃ r>0,r≤1/8 ∧ ∀ (f V:OrbitPlane→ℝ),
      ContDiffOn ℝ ∞ f (microscopicEuclidean ⁻¹' ball (0:E₂) 2)→
      (∀x y,microscopicEuclidean (x,y)∈ball (0:E₂) 1→f (-x,y)= -f (x,y))→
      ContDiffOn ℝ ∞ V (microscopicEuclidean ⁻¹' ball (0:E₂) 2)→
      (∀x y,microscopicEuclidean (x,y)∈ball (0:E₂) 1→V (-x,y)=V (x,y))→
      (∀p,0<p.1→microscopicEuclidean p∈ball 0 1→0<f p)→
      (∀y,microscopicEuclidean (0,y)∈ball 0 1→0<orbD 0 f (0,y))→
      (∀p,0<p.1→microscopicEuclidean p∈ball 0 1→
        conformalLaplacian 1 f p= -(V p*f p))→
      (∀x∈ball (0:E₂) 1,0≤V (euclideanPlane x))→
      (∫ x in ball (0:E₂) 1,|V (euclideanPlane x)|^(3:ℝ))≤M→
      ∀p:OrbitPlane,0<p.1→microscopicEuclidean p∈closedBall (0:E₂) r→
      p.1*orbD 0 f (0,0)/512≤f p ∧ f p≤512*p.1*orbD 0 f (0,0):=by
  obtain ⟨r,hr,hr1,H⟩:=oddDensity_boundary_normal_comparison_local_all_lp (pExp:=3) hM (by norm_num)
  refine ⟨r,hr,hr1,?_⟩
  intro f V fs fo Vs Ve hpos hedge hEq hV hMom
  exact (H f V fs fo Vs Ve hpos hedge hEq hV hMom).1

/-- The original local normal-line comparison. -/
theorem oddDensity_boundary_normal_comparison_local {M:ℝ}(hM:0≤M):
    ∃ r>0,r≤1/8 ∧ ∀ (f V:OrbitPlane→ℝ),
      ContDiffOn ℝ ∞ f (microscopicEuclidean ⁻¹' ball (0:E₂) 2)→
      (∀x y,microscopicEuclidean (x,y)∈ball (0:E₂) 1→f (-x,y)= -f (x,y))→
      ContDiffOn ℝ ∞ V (microscopicEuclidean ⁻¹' ball (0:E₂) 2)→
      (∀x y,microscopicEuclidean (x,y)∈ball (0:E₂) 1→V (-x,y)=V (x,y))→
      (∀p,0<p.1→microscopicEuclidean p∈ball 0 1→0<f p)→
      (∀y,microscopicEuclidean (0,y)∈ball 0 1→0<orbD 0 f (0,y))→
      (∀p,0<p.1→microscopicEuclidean p∈ball 0 1→
        conformalLaplacian 1 f p= -(V p*f p))→
      (∀x∈ball (0:E₂) 1,0≤V (euclideanPlane x))→
      (∫ x in ball (0:E₂) 1,|V (euclideanPlane x)|^(3:ℝ))≤M→
      f (r,0)/(512*r)≤orbD 0 f (0,0) ∧ orbD 0 f (0,0)≤512*f (r,0)/r:=by
  obtain ⟨r,hr,hr1,H⟩:=oddDensity_boundary_normal_comparison_local_all hM
  refine ⟨r,hr,hr1,?_⟩
  intro f V fs fo Vs Ve hp he hEq hV hM
  have hb:microscopicEuclidean (r,0)∈closedBall (0:E₂) r:=by
    apply mem_closedBall_zero_iff.mpr
    simpa [abs_of_pos hr] using microscopicEuclidean_norm_le ((r,0):OrbitPlane)
  have K:=H f V fs fo Vs Ve hp he hEq hV hM (r,0) hr hb
  constructor
  · apply (div_le_iff₀ (by positivity:0<512*r)).2
    linarith only [K.2]
  · apply (le_div_iff₀ hr).2
    linarith only [K.1]

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
