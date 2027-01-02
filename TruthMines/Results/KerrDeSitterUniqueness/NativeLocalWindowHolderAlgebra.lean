/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativePhysicalWindowHolderData
public import TruthMines.Results.KerrDeSitterUniqueness.NativeUniformHolderPostcomposition
import all TruthMines.Results.KerrDeSitterUniqueness.NativeQuantitativeNormalDivision
import Mathlib.Tactic

/-! Local signed-window representatives: actual equality of the lower
jets, derivatives and the continuous normal quotient on a smaller
ball, and uniform composition on a fixed positive range. The quotient
is the original continuous factor, including on the normal axis, not
an arbitrary value at a coordinate zero. No physical equation is
assumed or deduced here. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function
open scoped Topology ContDiff NNReal
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

theorem LocalWindowHolderRep.congr {m:ℕ}{α:ℝ≥0}{u v:E₂→ℝ}{r N:ℝ}
    (H:LocalWindowHolderRep m α u r N)(he:EqOn u v (closedBall 0 r)):
    LocalWindowHolderRep m α v r N:=by
  obtain ⟨U,hU,hN⟩:=H
  exact ⟨U,hU.trans he,hN⟩

/-- The actual lower-order representative on the same closed ball.
The canonical lower-order norm estimate loses no differentiability
other than the stated inclusion. -/
theorem LocalWindowHolderRep.lower {m k:ℕ}{α:ℝ≥0}{u:E₂→ℝ}{r N:ℝ}
    (H:LocalWindowHolderRep m α u r N)(hk:k≤m)(hα:α≤1):
    LocalWindowHolderRep k α u r (2*N):=by
  obtain ⟨U,hU,hN⟩:=H
  let V:=BoundedHolder.lowerHolder U hk hα
  refine ⟨V,?_,(BoundedHolder.lowerHolder_norm_le U hk hα).trans (by gcongr)⟩
  intro x hx
  exact (BoundedHolder.lowerCLM_apply hk hα U x).trans (hU hx)

/-- The difference of the actual fields, with the ordinary triangle
bound on their representative norms. -/
theorem LocalWindowHolderRep.sub {m:ℕ}{α:ℝ≥0}{u v:E₂→ℝ}{r N M:ℝ}
    (H:LocalWindowHolderRep m α u r N)(G:LocalWindowHolderRep m α v r M):
    LocalWindowHolderRep m α (fun x=>u x-v x) r (N+M):=by
  obtain ⟨U,hU,hN⟩:=H
  obtain ⟨V,hV,hM⟩:=G
  refine ⟨U-V,?_,(norm_sub_le _ _).trans (add_le_add hN hM)⟩
  intro x hx
  change BoundedHolder.evalCLM (m:=m) (α:=α) x (U-V)=_
  simp only [map_sub,BoundedHolder.evalCLM_apply,hU hx,hV hx]

private theorem matched_partialDeriv {m:ℕ}{α:ℝ≥0}{u:E₂→ℝ}{r:ℝ}
    {U:BoundedHolder E₂ ℝ m α}(hU:EqOn U u (closedBall 0 r))(i:Fin 2)
    {x:E₂}(hx:x∈ball 0 r):partialDeriv i U x=partialDeriv i u x:=by
  have e:(U:E₂→ℝ)=ᶠ[𝓝 x]u:=by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    exact hU (ball_subset_closedBall hy)
  unfold partialDeriv
  rw [e.fderiv_eq]

/-- The actual directional derivative is matched strictly inside the
original ball. No differentiated equality across the boundary of
the original closed ball is asserted. -/
theorem LocalWindowHolderRep.partialDeriv {m:ℕ}{α:ℝ≥0}{u:E₂→ℝ}{r r' N:ℝ}
    (H:LocalWindowHolderRep (m+1) α u r N)(hr':r'<r)(i:Fin 2):
    LocalWindowHolderRep m α (TruthMines.Core.Analysis.EllipticRegularity.partialDeriv i u) r' N:=by
  obtain ⟨U,hU,hN⟩:=H
  let D:=BoundedHolder.directionalCLM (stdBasis i) (m:=m) (α:=α) (F:=ℝ)
  refine ⟨D U,?_,?_⟩
  · intro x hx
    rw [show D U x=TruthMines.Core.Analysis.EllipticRegularity.partialDeriv i U x from
      BoundedHolder.directionalCLM_apply _ _ _]
    exact matched_partialDeriv hU i (closedBall_subset_ball hr' hx)
  · calc
      ‖D U‖≤‖D‖*‖U‖:=D.le_opNorm _
      _≤‖stdBasis i‖*‖U‖:=mul_le_mul_of_nonneg_right
        (BoundedHolder.norm_directionalCLM_le _) (norm_nonneg _)
      _≤N:=by rw [norm_stdBasis,one_mul];exact hN

/-- The actual normal quotient has the lower-order representative
given by the genuine FTC average. At zero normal coordinate the
continuous original factor is recovered by approaching inside the
open matching ball in the actual normal direction. -/
theorem LocalWindowHolderRep.normalDerivativeQuotient {m:ℕ}{α:ℝ≥0}{u h:E₂→ℝ}{r r' N:ℝ}
    (H:LocalWindowHolderRep (m+2) α u r N)(hα:0<α)(hα₁:α≤1)
    (hr':r'<r)(i:Fin 2)(hh:ContinuousOn h (ball 0 r))
    (hf:∀x∈ball (0:E₂) r,TruthMines.Core.Analysis.EllipticRegularity.partialDeriv i u x=x i*h x):
    LocalWindowHolderRep m α h r' (2*N):=by
  obtain ⟨U,hU,hN⟩:=H
  let G:=normalDerivativeAverage i hα hα₁ U
  have hoff(x:E₂)(hx:x∈ball 0 r)(hxi:x i≠0):G x=h x:=by
    let y:=normalDivisionScale i 0 x
    have hy:y∈ball 0 r:=by
      have hy':y∈closedBall 0 (dist x 0):=
        normalDivisionScale_mem i 0 0 x (by simp) (mem_closedBall.mpr le_rfl)
      exact closedBall_subset_ball (mem_ball.mp hx) hy'
    have hyi:y i=0:=by
      change normalDivisionScale i 0 x i=0
      rw [normalDivisionScale_coord,ite_eq_left rfl]
      simp [divisionClamp]
    have E:=normalDerivativeAverage_factor i hα hα₁ U x
    change TruthMines.Core.Analysis.EllipticRegularity.partialDeriv i U x-
      TruthMines.Core.Analysis.EllipticRegularity.partialDeriv i U y=x i*G x at E
    rw [matched_partialDeriv hU i hx,matched_partialDeriv hU i hy,hf _ hx,hf _ hy,hyi,zero_mul,sub_zero] at E
    exact (mul_left_cancel₀ hxi E).symm
  have hall(x:E₂)(hx:x∈ball 0 r):G x=h x:=by
    by_cases hxi:x i=0
    · let γ:ℝ→E₂:=fun t=>x+t•stdBasis i
      have hγ:Continuous γ:=continuous_const.add (continuous_id.smul continuous_const)
      have hγ0:γ 0=x:=by simp [γ]
      have hT:Tendsto γ (𝓝 (0:ℝ)) (𝓝 x):=by
        rw [←hγ0]
        exact hγ.continuousAt.tendsto
      have he:(fun t=>G (γ t))=ᶠ[𝓝[≠] (0:ℝ)] (fun t=>h (γ t)):=by
        filter_upwards [nhdsWithin_le_nhds (hT.eventually (isOpen_ball.mem_nhds hx)),
          self_mem_nhdsWithin] with t ht ht0
        have hi:γ t i=t:=by simp [γ,stdBasis,hxi]
        apply hoff _ ht
        rw [hi];exact ht0
      exact tendsto_nhds_unique_of_eventuallyEq
        ((G.contDiff.continuous.continuousAt.tendsto.comp hT).mono_left nhdsWithin_le_nhds)
        (((hh.continuousAt (isOpen_ball.mem_nhds hx)).tendsto.comp hT).mono_left nhdsWithin_le_nhds) he
    · exact hoff x hx hxi
  exact ⟨G,fun x hx=>hall x (closedBall_subset_ball hr' hx),
    (normalDerivativeAverage_norm_le i hα hα₁ U).trans (by gcongr)⟩

/-- A positive logarithm has a uniform same-order representative on the
actual fixed range. The chosen extension is smooth on a neighborhood of
that range, not a global logarithm of an arbitrary representative. -/
theorem exists_localWindowHolderRep_log_uniform {m:ℕ}{α:ℝ≥0}
    (hm:0<m)(hα:α≤1){a b N:ℝ}(ha:0<a)(hN:0≤N):
    ∃C≥0,∀(q:E₂→ℝ)(r:ℝ),LocalWindowHolderRep m α q r N→
      (∀x∈closedBall 0 r,q x∈Icc a b)→
      LocalWindowHolderRep m α (fun x=>Real.log (q x)) r C:=by
  have hlog:ContDiffOn ℝ ∞ Real.log (Ioi 0):=
    contDiffOn_id.log (fun x hx=>(show 0<x from hx).ne')
  obtain ⟨C,hC,HC⟩:=exists_boundedHolder_smooth_postcomp_on_fixed_range_uniform
    (n:=2) hm hα (K:=Icc a b) isCompact_Icc isOpen_Ioi
    (fun x hx=>ha.trans_le hx.1) Real.log hlog hN
  refine ⟨C,hC,?_⟩
  intro q r H hq
  obtain ⟨U,hU,hUn⟩:=H
  obtain ⟨V,hV,hVn⟩:=HC U hUn (closedBall 0 r) (fun x hx=>by
    rw [hU hx];exact hq x hx)
  refine ⟨V,?_,hVn⟩
  intro x hx
  rw [hV hx,Function.comp_apply,hU hx]

/-- The actual regular lapse logarithm log(q)-v at the same order.
The uniform bound is chosen before both local fields and the radius. -/
theorem exists_localWindowHolderRep_logSub_uniform {m:ℕ}{α:ℝ≥0}
    (hm:0<m)(hα:α≤1){a b N M:ℝ}(ha:0<a)(hN:0≤N)(hM:0≤M):
    ∃C≥0,∀(q v:E₂→ℝ)(r:ℝ),LocalWindowHolderRep m α q r N→
      LocalWindowHolderRep m α v r M→(∀x∈closedBall 0 r,q x∈Icc a b)→
      LocalWindowHolderRep m α (fun x=>Real.log (q x)-v x) r C:=by
  obtain ⟨C,hC,HC⟩:=exists_localWindowHolderRep_log_uniform hm hα ha hN (b:=b)
  exact ⟨C+M,by positivity,fun q v r hq hv hpos=>(HC q r hq hpos).sub hv⟩

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
