/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskHarmonicAnalytic
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskHarmonicDiagonal
public import Mathlib.MeasureTheory.Measure.OpenPos

/-! # Local harmonic limits with their genuine L1 witnesses

For each increasing subsequence, discard a finite initial segment before
applying the actual local disk theorem. Record integrability as well
as area and straight-line convergence. Overlapping limits of the same
sequence agree pointwise by genuine L1 uniqueness and continuity.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Set Metric Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff

namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

/-- The local analytic harmonic limit of the actual subsequence,
including both integrability witnesses. -/
structure HarmonicDiskLimit (q:ℕ→Plane→ℝ)(r:ℝ)(f:ℕ→ℕ) where
  h : Plane→ℝ
  continuous : ContinuousOn h (closedBall 0 r)
  analytic : AnalyticOnNhd ℝ h (ball 0 r)
  harmonic : HarmonicOnNhd h (ball 0 r)
  areaIntegrable : ∀ n,IntegrableOn (fun x=>|q (f n) x-h x|) (ball 0 r)
  areaLimit : Tendsto (fun n=>∫x in ball (0:Plane) r,|q (f n) x-h x|) atTop (𝓝 0)
  lineIntegrable : ∀(e:Plane),‖e‖=1→∀ n,
    IntegrableOn (fun t:ℝ=>|q (f n) (t•e)-h (t•e)|) (Ioo (-r) r)
  lineLimit : ∀(e:Plane),‖e‖=1→
    Tendsto (fun n=>∫t in Ioo (-r) r,|q (f n) (t•e)-h (t•e)|) atTop (𝓝 0)

theorem disk_abs_integrable {u h:Plane→ℝ}{r:ℝ}
    (hu:ContinuousOn u (closedBall 0 r))(hh:ContinuousOn h (closedBall 0 r)):
    IntegrableOn (fun x=>|u x-h x|) (ball 0 r):=
  ((hu.sub hh).abs.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall

theorem disk_line_abs_integrable {u h:Plane→ℝ}{r:ℝ}
    (hu:ContinuousOn u (closedBall 0 r))(hh:ContinuousOn h (closedBall 0 r))
    (e:Plane)(he:‖e‖=1):
    IntegrableOn (fun t:ℝ=>|u (t•e)-h (t•e)|) (Ioo (-r) r):=by
  let l:ℝ→Plane:=fun t=>t•e
  have hl:Continuous l:=by fun_prop
  have hm:MapsTo l (Icc (-r) r) (closedBall 0 r):=by
    intro t ht
    rw [mem_closedBall,dist_zero_right]
    change ‖t•e‖≤r
    rw [norm_smul,Real.norm_eq_abs,he,mul_one]
    exact abs_le.mpr ht
  exact (((hu.comp hl.continuousOn hm).sub (hh.comp hl.continuousOn hm)).abs.integrableOn_compact
    isCompact_Icc).mono_set Ioo_subset_Icc_self

/-- The local disk limit may be taken on a further subsequence of
any specified increasing sequence, even when its native hypotheses
only hold eventually. -/
theorem exists_local_harmonic_disk_subsequence
    (q:ℕ→Plane→ℝ)
    (hlocal:∀R:ℝ,0<R→∃M:ℝ,0≤M∧∀ᶠ n in atTop,
      ContDiffOn ℝ ∞ (q n) (ball 0 (3*R))∧
      (∫y in ball (0:Plane) (2*R),|q n y|)≤M∧
      ∀y∈ball (0:Plane) (3*R),Laplacian.laplacian (q n) y≤0)
    (hsource:∀R:ℝ,0<R→Tendsto (fun n=>∫y in ball (0:Plane) (2*R),-Laplacian.laplacian (q n) y)
      atTop (𝓝 0))
    {r:ℝ}(hr:0<r)(f:ℕ→ℕ)(hf:StrictMono f):
    ∃g:ℕ→ℕ,StrictMono g∧Nonempty (HarmonicDiskLimit q r (f∘g)):=by
  let R:ℝ:=2*r
  have hR:0<R:=by dsimp [R];positivity
  have eqR:R/2=r:=by dsimp [R];ring
  obtain ⟨M,hM,hev⟩:=hlocal R hR
  obtain ⟨N,hN⟩:=eventually_atTop.1 (hf.tendsto_atTop.eventually hev)
  let shift:ℕ→ℕ:=fun n=>N+n
  have hs:StrictMono shift:=fun a b hab=>Nat.add_lt_add_left hab N
  let q':ℕ→Plane→ℝ:=fun n=>q (f (shift n))
  have Q(n:ℕ):ContDiffOn ℝ ∞ (q' n) (ball 0 (3*R))∧
      (∫y in ball (0:Plane) (2*R),|q' n y|)≤M∧
      ∀y∈ball (0:Plane) (3*R),Laplacian.laplacian (q' n) y≤0:=
    hN (shift n) (Nat.le_add_right N n)
  have src:Tendsto (fun n=>∫y in ball (0:Plane) (2*R),-Laplacian.laplacian (q' n) y)
      atTop (𝓝 0):=(hsource R hR).comp ((hf.comp hs).tendsto_atTop)
  obtain ⟨ψ,hψ,h,hc,ha,hh,hL,hLine⟩:=local_superharmonic_analytic_harmonic_limit
    hR hM (0:Plane) q' (fun n=>(Q n).1) (fun n=>(Q n).2.1) (fun n=>(Q n).2.2) src
  rw [eqR] at hc ha hh hL hLine
  let g:=shift∘ψ
  have integrableCont(n:ℕ):ContinuousOn (q ((f∘g) n)) (closedBall 0 r):=
    ((Q (ψ n)).1.continuousOn).mono (closedBall_subset_ball (by dsimp [R];linarith))
  refine ⟨g,hs.comp hψ,⟨⟨h,hc,ha,hh,?_,hL,?_,?_⟩⟩⟩
  · intro n
    exact disk_abs_integrable (integrableCont n) hc
  · intro e he n
    exact disk_line_abs_integrable (integrableCont n) hc e he
  · intro e he
    simpa only [zero_add,q',g,Function.comp_apply] using hLine e he

/-- Restrict a true L1 limit to a smaller measurable set. Only an
eventual integrability hypothesis is needed. -/
theorem l1_integral_tendsto_subset {A:Type*}[MeasurableSpace A]{μ:Measure A}
    {u:ℕ→A→ℝ}{h:A→ℝ}{s t:Set A}(hs:MeasurableSet s)(hst:s⊆t)
    (hi:∀ᶠ n in atTop,IntegrableOn (fun x=>|u n x-h x|) t μ)
    (hl:Tendsto (fun n=>∫x in t,|u n x-h x| ∂μ) atTop (𝓝 0)):
    Tendsto (fun n=>∫x in s,|u n x-h x| ∂μ) atTop (𝓝 0):=by
  apply squeeze_zero' (Eventually.of_forall fun n=>setIntegral_nonneg hs (fun _ _=>abs_nonneg _)) _ hl
  filter_upwards [hi] with n hn
  exact setIntegral_mono_set hn (Eventually.of_forall fun _=>abs_nonneg _) (Eventually.of_forall hst)

/-- Continuous local limits of the same sequence agree on its open
overlap, when both actual integrals of absolute errors vanish. -/
theorem harmonic_disk_overlap_eq {u:ℕ→Plane→ℝ}{h₁ h₂:Plane→ℝ}
    {r:ℝ}(H₁:ContinuousOn h₁ (closedBall 0 r))(H₂:ContinuousOn h₂ (closedBall 0 r))
    (h₁i:∀ᶠ n in atTop,IntegrableOn (fun x=>|u n x-h₁ x|) (ball 0 r))
    (h₂i:∀ᶠ n in atTop,IntegrableOn (fun x=>|u n x-h₂ x|) (ball 0 r))
    (h₁L:Tendsto (fun n=>∫x in ball (0:Plane) r,|u n x-h₁ x|) atTop (𝓝 0))
    (h₂L:Tendsto (fun n=>∫x in ball (0:Plane) r,|u n x-h₂ x|) atTop (𝓝 0)):
    EqOn h₁ h₂ (ball 0 r):=by
  let s:=ball (0:Plane) r
  let d:Plane→ℝ:=fun x=>|h₁ x-h₂ x|
  have di:IntegrableOn d s:=disk_abs_integrable H₁ H₂
  have ev:∀ᶠ n in atTop,(∫x in s,d x)≤
      (∫x in s,|u n x-h₁ x|)+(∫x in s,|u n x-h₂ x|):=by
    filter_upwards [h₁i,h₂i] with n hn hm
    have hle:=setIntegral_mono_on di (hn.add hm) measurableSet_ball (fun x _=>by
      change |h₁ x-h₂ x|≤|u n x-h₁ x|+|u n x-h₂ x|
      rw [abs_sub_comm (u n x) (h₁ x)]
      exact abs_sub_le (h₁ x) (u n x) (h₂ x))
    rw [←integral_add hn hm]
    exact hle
  have hlim:Tendsto (fun n=>(∫x in s,|u n x-h₁ x|)+(∫x in s,|u n x-h₂ x|)) atTop (𝓝 0):=by
    simpa only [add_zero] using h₁L.add h₂L
  have hn:0≤∫x in s,d x:=setIntegral_nonneg measurableSet_ball (fun _ _=>abs_nonneg _)
  have hz:(∫x in s,d x)=0:=le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds hlim ev) hn
  have ae:d=ᵐ[volume.restrict s] fun _=>0:=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _=>abs_nonneg _) di).mp hz
  have Eq:=Measure.eqOn_open_of_ae_eq ae isOpen_ball
    ((H₁.sub H₂).abs.mono ball_subset_closedBall) continuous_const.continuousOn
  intro x hx
  have H:|h₁ x-h₂ x|=0:=Eq hx
  exact sub_eq_zero.mp (abs_eq_zero.mp H)

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
