/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskWhitneyScaling
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.Mul

/-! # Uniform mean comparison for Whitney subdisks

Jensen's inequality for the genuine normalized area measure compares
each small disk mean with the common enclosing disk mean. A lower
bound on the radius ratio makes the estimate independent of scale.
-/
@[expose] public noncomputable section
set_option autoImplicit false
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff ENNReal NNReal
namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

/-- Exact mean-square estimate on a disk, for the genuine average. -/
theorem diskMean_sub_sq_le (u:Plane→ℝ)(c:Plane){r:ℝ}(hr:0<r)(m:ℝ)
    (hi:IntegrableOn u (ball c r))
    (hi₂:IntegrableOn (fun x=>(u x-m)^2) (ball c r)):
    (volume:Measure Plane).real (ball c r)*(diskMean u c r-m)^2≤
      ∫ x in ball c r,(u x-m)^2:=by
  let μ:Measure Plane:=volume.restrict (ball c r)
  let V:ℝ:=(volume:Measure Plane).real (ball c r)
  have hV:0<V:=by dsimp [V]; rw [plane_ball_real_volume c hr.le]; positivity
  have hμ:μ.real univ=V:=by simp [μ,V,measureReal_def]
  have hne:μ≠0:=by
    intro h
    rw [h] at hμ
    simp at hμ
    linarith
  let : IsFiniteMeasure μ:=isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  let : NeZero μ:=⟨hne⟩
  have hg:Integrable (fun x=>u x-m) μ:=hi.sub (integrable_const _)
  have hc : ConvexOn ℝ univ (fun x:ℝ=>x^2):=
    (show Even (2:ℕ) by decide).convexOn_pow
  have hj:=hc.map_average_le (continuous_pow 2).continuousOn isClosed_univ
    (Filter.Eventually.of_forall fun _=>mem_univ _) hg hi₂
  rw [average_eq,average_eq,smul_eq_mul,smul_eq_mul,hμ] at hj
  have hmean:V⁻¹*(∫ x,u x-m ∂μ)=diskMean u c r-m:=by
    rw [integral_sub hi (integrable_const _),integral_const,smul_eq_mul,hμ]
    unfold diskMean
    change V⁻¹*((∫ x in ball c r,u x)-V*m)=(∫ x in ball c r,u x)/V-m
    field_simp [hV.ne']
  rw [hmean] at hj
  have H:=mul_le_mul_of_nonneg_left hj hV.le
  rwa [←mul_assoc,mul_inv_cancel₀ hV.ne',one_mul] at H

def whitneySingleBound (E:ℝ):ℝ :=
  16*(diskMomentConstant 1*Real.sqrt 2*Real.sqrt E)/Real.sqrt Real.pi

theorem whitneySingleBound_nonneg (E:ℝ):0≤whitneySingleBound E:=by
  have h:=diskMomentConstant_pos 1
  unfold whitneySingleBound
  positivity

/-- Any disk with radius at least R/16 contained in the enclosing
disk has mean within a fixed multiple of sqrt of the true Dirichlet
energy on the triple enclosing disk. -/
theorem diskMean_subdisk_le {u:Plane→ℝ}{R r E:ℝ}(hR:0<R)(hr:R/16≤r)
    (c c':Plane)(hsub:ball c' r⊆ball c R)
    (hu:ContDiffOn ℝ ∞ u (ball c (4*R)))
    (hE:diskDirichletEnergy u c R≤E):
    |diskMean u c' r-diskMean u c R|≤whitneySingleBound E:=by
  have hrp:0<r:=(by positivity : 0<R/16).trans_le hr
  let K:=diskMomentConstant 1*Real.sqrt 2*Real.sqrt E
  have hK:0≤K:=by
    have h:=diskMomentConstant_pos 1
    dsimp [K]
    positivity
  have hM := diskMean_scaled_moment_two hR c hu
  have hE0:0≤E:=(diskDirichletEnergy_nonneg u c R).trans hE
  have hM' : (∫ x in ball c R,|u x-diskMean u c R|^2)≤R^2*K^2 := by
    refine hM.trans ?_
    have hD:=diskMomentConstant_pos 1
    dsimp [K]
    gcongr
  obtain ⟨v,hv,he,_⟩ := exists_smooth_disk_extension hR (show R<4*R by linarith) hu
  let m:=diskMean u c R
  have hveq:∀x∈ball c R,v x=u x:=fun x hx=>he (ball_subset_closedBall hx)
  have hi:IntegrableOn u (ball c' r):=
    (continuous_integrableOn_ball hv.continuous c' r).congr_fun
      (fun x hx=>hveq x (hsub hx)) measurableSet_ball
  have hvSq : Continuous (fun x=> (v x-m)^2):=(hv.continuous.sub continuous_const).pow 2
  have hi₂:IntegrableOn (fun x=>(u x-m)^2) (ball c' r):=
    (continuous_integrableOn_ball hvSq c' r).congr_fun
      (fun x hx=>by change (v x-m)^2=(u x-m)^2; rw [hveq x (hsub hx)]) measurableSet_ball
  have hiB:IntegrableOn (fun x=>(u x-m)^2) (ball c R):=
    (continuous_integrableOn_ball hvSq c R).congr_fun
      (fun x hx=>by change (v x-m)^2=(u x-m)^2; rw [hveq x hx]) measurableSet_ball
  have hmean := diskMean_sub_sq_le u c' hrp m hi hi₂
  have hmono:=setIntegral_mono_set hiB (Filter.Eventually.of_forall fun _=>sq_nonneg _)
    (Filter.Eventually.of_forall hsub)
  have htotal:(volume:Measure Plane).real (ball c' r)*(diskMean u c' r-m)^2≤R^2*K^2:=by
    refine hmean.trans (hmono.trans ?_)
    simpa [m,sq_abs] using hM'
  rw [plane_ball_real_volume c' hrp.le] at htotal
  let D:=diskMean u c' r-m
  have hs : (R/16)^2≤r^2:=by nlinarith [sq_nonneg (r-R/16),mul_nonneg (sub_nonneg.mpr hr) (show 0≤R/16 by positivity)]
  have hlow := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs Real.pi_pos.le) (sq_nonneg D)).trans htotal
  have hcancel : R^2*(Real.pi*D^2)≤R^2*(256*K^2):=by
    have h := mul_le_mul_of_nonneg_left hlow (show 0≤(256:ℝ) by norm_num)
    change 256*(Real.pi*(R/16)^2*D^2)≤256*(R^2*K^2) at h
    convert h using 1 <;> ring
  have hD : Real.pi*D^2≤256*K^2 :=
    le_of_mul_le_mul_left hcancel (sq_pos_of_pos hR)
  have hC:0≤whitneySingleBound E:=whitneySingleBound_nonneg E
  have hCsq : Real.pi*(whitneySingleBound E)^2=256*K^2:=by
    unfold whitneySingleBound K
    rw [div_pow,Real.sq_sqrt Real.pi_pos.le]
    field_simp [Real.pi_ne_zero]
    ring
  have hsq:D^2≤(whitneySingleBound E)^2 :=
    le_of_mul_le_mul_left (hD.trans_eq hCsq.symm) Real.pi_pos
  exact (sq_le_sq₀ (abs_nonneg D) hC).1 (by rwa [sq_abs])

/-- Two subdisks of the same comparable enclosing disk. -/
theorem diskMean_two_subdisks_le {u:Plane→ℝ}{R r₁ r₂ E:ℝ}(hR:0<R)
    (hr₁:R/16≤r₁)(hr₂:R/16≤r₂)(c c₁ c₂:Plane)
    (hsub₁:ball c₁ r₁⊆ball c R)(hsub₂:ball c₂ r₂⊆ball c R)
    (hu:ContDiffOn ℝ ∞ u (ball c (4*R)))(hE:diskDirichletEnergy u c R≤E):
    |diskMean u c₁ r₁-diskMean u c₂ r₂|≤2*whitneySingleBound E:=by
  calc
    _=|(diskMean u c₁ r₁-diskMean u c R)+(diskMean u c R-diskMean u c₂ r₂)|:=by ring_nf
    _≤|diskMean u c₁ r₁-diskMean u c R|+|diskMean u c R-diskMean u c₂ r₂|:=abs_add_le _ _
    _≤_:=by
      rw [abs_sub_comm (diskMean u c R)]
      linarith [diskMean_subdisk_le hR hr₁ c c₁ hsub₁ hu hE,
        diskMean_subdisk_le hR hr₂ c c₂ hsub₂ hu hE]

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
end
