/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerD0RegularLimitMoments
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerD0RegularLimitMoments
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerEscapingLocalInputs
import Mathlib.Tactic

/-! # Finite energy of the actual limiting regular fields

The centered squared moments of each closed half window imply ordinary
uncentered square and first-power integrability after adding its finite
anchor value. A finite cover by unit intervals then gives these
integrabilities on every compact half rectangle, including its null
angular edge. No edge regularity or uniform uncentered value bound is
asserted. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric Function
open scoped Topology ContDiff ENNReal
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

private theorem rectangle_integrable_of_unit {f:E₂→ℝ} {l u:ℝ}
    (h : ∀s:ℝ,IntegrableOn f (cornerPackedRect s (s+1) l u)) (a b:ℝ) :
    IntegrableOn f (cornerPackedRect a b l u) := by
  obtain ⟨n,hn⟩:=exists_nat_ge (b-a)
  have H (k:ℕ) : IntegrableOn f (cornerPackedRect a (a+(k:ℝ)+1) l u) := by
    induction k with
    | zero => simpa using h a
    | succ k ih =>
      have E:cornerPackedRect a (a+((k+1:ℕ):ℝ)+1) l u =
          cornerPackedRect a (a+(k:ℝ)+1) l u∪
            cornerPackedRect (a+(k:ℝ)+1) ((a+(k:ℝ)+1)+1) l u:=by
        ext z
        simp only [cornerPackedRect,Set.mem_ofPred_eq,Set.mem_union,Set.mem_Icc,Nat.cast_add,Nat.cast_one]
        constructor
        · rintro ⟨⟨ha,hb⟩,hy⟩
          rcases le_total (z 0) (a+(k:ℝ)+1) with hk|hk
          · exact Or.inl ⟨⟨ha,hk⟩,hy⟩
          · exact Or.inr ⟨⟨hk,by linarith⟩,hy⟩
        · rintro (⟨⟨ha,hb⟩,hy⟩|⟨⟨ha,hb⟩,hy⟩)
          · exact ⟨⟨ha,by linarith⟩,hy⟩
          · exact ⟨⟨by linarith [Nat.cast_nonneg (α:=ℝ) k],by linarith⟩,hy⟩
      rw [E]
      exact ih.union (h (a+(k:ℝ)+1))
  apply (H n).mono_set
  intro z hz
  change z 0∈Icc a b∧z 1∈Icc l u at hz
  change z 0∈Icc a (a+(n:ℝ)+1)∧z 1∈Icc l u
  exact ⟨⟨hz.1.1,by linarith [hz.1.2]⟩,hz.2⟩

private theorem unit_uncentered_integrabilities
    (f:E₂→ℝ) (hf:ContDiffOn ℝ 1 f (nativeCornerStrip 0 (Real.pi/2)))
    (s:ℝ)(upper:Bool)
    (hcenter:IntegrableOn (fun z=>(f z-f (cornerRegularWindowAnchor s))^2)
      (cornerRegularHalfWindow s upper))
    (hgrad:IntegrableOn (fun z=>‖fderiv ℝ f z‖^2) (cornerRegularHalfWindow s upper)) :
    let K:=cornerRegularHalfWindow s upper
    IntegrableOn (fun z=>(f z)^2) K∧
      IntegrableOn (fun z=>‖planarGradient f z‖^2) K∧
      IntegrableOn f K∧IntegrableOn (fun z=>‖planarGradient f z‖) K:=by
  intro K
  let U:=nativeCornerStrip 0 (Real.pi/2)
  let c:=cornerRegularWindowAnchor s
  have hU:IsOpen U:=nativeCornerStrip_open _ _
  have hK:IsCompact K:=cornerPackedRect_compact _ _ _ _
  have hμ:(volume:Measure E₂).restrict K=volume.restrict (K∩U):=
    cornerHalfWindow_restrict_interior s upper
  have hKU:MeasurableSet (K∩U):=hK.measurableSet.inter hU.measurableSet
  have hm:AEStronglyMeasurable f (volume.restrict K):=by
    rw [hμ]
    exact (hf.continuousOn.mono inter_subset_right).aestronglyMeasurable hKU
  have hmd:AEStronglyMeasurable (fun z=>‖fderiv ℝ f z‖) (volume.restrict K):=by
    rw [hμ]
    exact (((hf.continuousOn_fderiv_of_isOpen hU le_rfl).norm).mono inter_subset_right).aestronglyMeasurable hKU
  have hmsq:AEStronglyMeasurable (fun z=>(f z)^2) (volume.restrict K):=by
    rw [hμ]
    exact ((hf.continuousOn.pow 2).mono inter_subset_right).aestronglyMeasurable hKU
  have hconst:IntegrableOn (fun _:E₂=>(f c)^2) K:=integrableOn_const hK.measure_lt_top.ne
  have hDom:IntegrableOn (fun z=>2*((f z-f c)^2+(f c)^2)) K:=(hcenter.add hconst).const_mul 2
  have hsq:IntegrableOn (fun z=>(f z)^2) K:=hDom.mono' hmsq
    (Eventually.of_forall fun z=>by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]; nlinarith [sq_nonneg (f z-2*f c)])
  have hOne:IntegrableOn (fun _:E₂=>(1:ℝ)) K:=integrableOn_const hK.measure_lt_top.ne
  have hF:IntegrableOn f K:=(hOne.add hsq).mono' hm (Eventually.of_forall fun z=>by
    rw [Real.norm_eq_abs]
    change |f z|≤1+(f z)^2
    nlinarith only [sq_nonneg (|f z|-1),sq_abs (f z),abs_nonneg (f z)])
  have hG:IntegrableOn (fun z=>‖fderiv ℝ f z‖) K:=(hOne.add hgrad).mono' hmd
    (Eventually.of_forall fun z=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
      change ‖fderiv ℝ f z‖≤1+‖fderiv ℝ f z‖^2
      nlinarith only [sq_nonneg (‖fderiv ℝ f z‖-1),norm_nonneg (fderiv ℝ f z)])
  exact ⟨hsq,by simpa only [planarGradient_norm_fderiv] using hgrad,hF,
    by simpa only [planarGradient_norm_fderiv] using hG⟩

/-- The actual positive density and axial C¹ limit determine the other
regular field by the logarithmic density identity. Both limiting
regular fields and their actual gradients have ordinary L² and L¹
integrability on each compact closed half rectangle. -/
theorem nativeCornerD0Normalized_regular_limit_finite_energy
    {Λ r0 δ B d Mmax:ℝ}(hΛ:0<Λ)(hr:0<r0)(hry:r0≤Real.pi/2)
    (hrδ:r0≤δ)(hδ:0<δ)(hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hMmax:0≤Mmax)
    (left north:Bool)(S:ℕ→Space)(T:∀n,GlobalTwist (S n))(t:ℕ→ℝ)(ht:Tendsto t atTop atTop)
    (hclass:∀ᶠ n in atTop,(S n).Λ=Λ ∧ r0≤(S n).μ*Real.pi/2 ∧
      (∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist (S n) (T n) north p|≤B)∧
      nativePolarNormalization (S n) (T n) r0 δ B d≤Mmax)
    (v pLim:E₂→ℝ)
    (hv:ContDiffOn ℝ 1 v (nativeCornerStrip 0 (Real.pi/2)))
    (hp:ContDiffOn ℝ 1 pLim (nativeCornerStrip 0 (Real.pi/2)))
    (hpos:∀z∈nativeCornerStrip 0 (Real.pi/2),0<v z)
    (hlim:∀K:Set E₂,IsCompact K→K⊆nativeCornerStrip 0 (Real.pi/2)→
      TendstoUniformlyOn (fun n=>nativeCornerD0NormalizedDensity (S n) (T n) left north r0 (t n)) v atTop K∧
      TendstoUniformlyOn (fun n=>fderiv ℝ (nativeCornerD0NormalizedDensity (S n) (T n) left north r0 (t n))) (fderiv ℝ v) atTop K∧
      TendstoUniformlyOn (fun n=>nativeCornerD0NormalizedP (S n) (T n) left north r0 (t n)) pLim atTop K∧
      TendstoUniformlyOn (fun n=>fderiv ℝ (nativeCornerD0NormalizedP (S n) (T n) left north r0 (t n))) (fderiv ℝ pLim) atTop K)
    (a b:ℝ)(upper:Bool):
    let f:=if upper then pLim else fun z=>Real.log (v z)-pLim z
    let K:=cornerPackedRect a b (if upper then Real.pi/4 else 0) (if upper then Real.pi/2 else Real.pi/4)
    IntegrableOn (fun z=>(f z)^2) K∧
      IntegrableOn (fun z=>‖planarGradient f z‖^2) K∧
      IntegrableOn f K∧IntegrableOn (fun z=>‖planarGradient f z‖) K:=by
  intro f K
  obtain ⟨N,hN,H⟩:=nativeCornerD0Normalized_regular_limit_centered_moments
    hΛ hr hry hrδ hδ hδπ hB hd hMmax left north S T t ht hclass v pLim hv hp hpos hlim
  have hU:=nativeCornerStrip_open 0 (Real.pi/2)
  have hf:ContDiffOn ℝ 1 f (nativeCornerStrip 0 (Real.pi/2)):=by
    dsimp only [f]
    split_ifs
    · exact hp
    · intro z hz
      exact (((hv.contDiffAt (hU.mem_nhds hz)).log (hpos z hz).ne').sub
        (hp.contDiffAt (hU.mem_nhds hz))).contDiffWithinAt
  have U(s:ℝ): IntegrableOn (fun z=>(f z)^2) (cornerRegularHalfWindow s upper)∧
      IntegrableOn (fun z=>‖planarGradient f z‖^2) (cornerRegularHalfWindow s upper)∧
      IntegrableOn f (cornerRegularHalfWindow s upper)∧
      IntegrableOn (fun z=>‖planarGradient f z‖) (cornerRegularHalfWindow s upper):=
    unit_uncentered_integrabilities f hf s upper (H s upper).1 (H s upper).2.2.1
  exact ⟨rectangle_integrable_of_unit (fun s=>(U s).1) a b,
    rectangle_integrable_of_unit (fun s=>(U s).2.1) a b,
    rectangle_integrable_of_unit (fun s=>(U s).2.2.1) a b,
    rectangle_integrable_of_unit (fun s=>(U s).2.2.2) a b⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
