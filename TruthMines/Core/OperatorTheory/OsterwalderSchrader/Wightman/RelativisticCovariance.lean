module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.WickWard

/-!
# Poincare covariance of the genuine time-tube boundary

The proper boost orbit is integrated on the full Schwartz space.
Time-fixing orthogonal transformations continue from the real
chronological chart, and translation invariance follows directly
from the absolute relative-coordinate pairing. Lorentz decomposition
then gives the literal Wightman covariance field.
-/

public section

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory Complex
open scoped Topology SchwartzMap InnerProductSpace Interval

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.TimeTube

open Schwinger

local notation "S3" => EuclideanSpace ℝ (Fin 3)
local notation "E4" => Euclidean4

set_option backward.isDefEq.respectTransparency false in
private theorem boost_invariant_nonneg {F : TimeTubeFamily} {S : Family PUnit} {W : DistributionFamily}
    (h : EuclideanTrace F S) (hW : FourierLaplaceBoundary F W) (k : ℕ)
    (u : S3) (hu : inner ℝ u u=1) (t : ℝ) (ht : 0≤t) (f : Test (k+1)) :
    W (k+1) (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (boostOrbit (k+1) u hu t) f)=W (k+1) f := by
  let M := slotLinear (k+1) (boostGenerator u)
  let O := boostOrbit (k+1) u hu
  let T : Test (k+1)→L[ℂ]ℂ := W (k+1)
  have hI := linear_orbit_pairing T O M (boostOrbit_continuous (k+1) u hu)
    (boostOrbit_zero (k+1) u hu) (boostOrbit_deriv (k+1) u hu) f t ht
  have hz (s : ℝ) : T (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (O s) (linearFieldTest M f))=0 := by
    rw [←linearFieldTest_pull_commutes M (O s) (boostOrbit_commute (k+1) u hu s)]
    exact boost_ward h hW k u hu _
  apply sub_eq_zero.mp
  rw [←map_sub]
  change T (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (O t) f-f)=0
  exact hI.trans (by
    calc
      _ = ∫ s in (0:ℝ)..t,(0:ℂ) := intervalIntegral.integral_congr fun s _=>hz s
      _ = 0 := intervalIntegral.integral_zero)

/-- Every actual proper boost preserves the distribution family. -/
theorem boost_invariant {F : TimeTubeFamily} {S : Family PUnit} {W : DistributionFamily}
    (h : EuclideanTrace F S) (hW : FourierLaplaceBoundary F W) (k : ℕ)
    (u : S3) (hu : inner ℝ u u=1) (t : ℝ) (f : Test (k+1)) :
    W (k+1) (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (boostOrbit (k+1) u hu t) f)=W (k+1) f := by
  by_cases ht : 0≤t
  · exact boost_invariant_nonneg h hW k u hu t ht f
  · let g := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (boostOrbit (k+1) u hu t) f
    have hN := boost_invariant_nonneg h hW k u hu (-t) (by linarith) g
    have he : SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (boostOrbit (k+1) u hu (-t)) g=f := by
      ext x
      change f (boostOrbit (k+1) u hu t (boostOrbit (k+1) u hu (-t) x))=f x
      simpa only [neg_neg] using congrArg f (boostOrbit_inverse (k+1) u hu (-t) x)
    rw [he] at hN
    exact hN.symm

private def rotationHomeomorph (n : ℕ) (R : E4≃ₗᵢ[ℝ]E4) : AbsoluteTuple n≃ₜAbsoluteTuple n :=
  (ContinuousLinearEquiv.piCongrRight fun _ : Fin n=>R.toContinuousLinearEquiv).toHomeomorph

private theorem rotation_support (n : ℕ) (R : E4≃ₗᵢ[ℝ]E4) (f : Test n) :
    tsupport (rotateTest n R f:AbsoluteTuple n→ℂ)=
      rotationHomeomorph n R ⁻¹' tsupport (f:AbsoluteTuple n→ℂ) := by
  have he : (rotateTest n R f:AbsoluteTuple n→ℂ)=(f:AbsoluteTuple n→ℂ) ∘ rotationHomeomorph n R := by
    funext x
    rw [rotateTest_apply]
    rfl
  rw [he,tsupport_comp_eq_preimage]

private theorem rotation_compact (n : ℕ) (R : E4≃ₗᵢ[ℝ]E4) (f : Test n)
    (hf : IsCompact (tsupport (f:AbsoluteTuple n→ℂ))) :
    IsCompact (tsupport (rotateTest n R f:AbsoluteTuple n→ℂ)) := by
  rw [rotation_support]
  exact (rotationHomeomorph n R).isCompact_preimage.mpr hf

private theorem rotation_gap_bound {k : ℕ} (R : E4≃ₗᵢ[ℝ]E4) (hR : ∀ x,R x 0=x 0)
    (f : Test (k+1)) (M : ℝ)
    (hG : ∀ x∈tsupport (f:AbsoluteTuple (k+1)→ℂ), ∀ i, |(timeGaps x i).re|≤M) :
    ∀ x∈tsupport (rotateTest (k+1) R f:AbsoluteTuple (k+1)→ℂ), ∀ i, |(timeGaps x i).re|≤M := by
  intro x hx i
  rw [rotation_support] at hx
  have hb := hG _ hx i
  change |R (x i.succ) 0-R (x i.castSucc) 0|≤M at hb
  rw [hR,hR] at hb
  exact hb

private theorem chartTest_rotate (n : ℕ) (d r : ℝ) (hr : r≠0)
    (R : E4≃ₗᵢ[ℝ]E4) (hR : ∀ x,R x 0=x 0) (f : Test n) :
    rotateTest n R (wickChartTest n d r hr f)=wickChartTest n d r hr (rotateTest n R f) := by
  ext x
  rw [rotateTest_apply,wickChartTest_apply,wickChartTest_apply,rotateTest_apply]
  apply congrArg f
  apply (wickChart n d r hr).injective
  rw [Homeomorph.apply_symm_apply,wickChart_commute_rotation n d r hr R hR,Homeomorph.apply_symm_apply]

private theorem real_rotation_identity {F : TimeTubeFamily} {S : Family PUnit}
    (h : EuclideanTrace F S) (k : ℕ) (d M r : ℝ) (hd : 0<d) (hM : 0<M) (hr : r≠0)
    (hrs : (r:ℂ)∈wickStrip d M) (R : E4≃ₗᵢ[ℝ]E4)
    (hdet : R.toLinearEquiv.toLinearMap.det=1) (hR : ∀ x,R x 0=x 0) (f : Test (k+1))
    (hf : IsCompact (tsupport (f:AbsoluteTuple (k+1)→ℂ)))
    (hG : ∀ x∈tsupport (f:AbsoluteTuple (k+1)→ℂ), ∀ i, |(timeGaps x i).re|≤M) :
    wickPair F k d r (rotateTest (k+1) R f)-wickPair F k d r f=0 := by
  let b := rotateTest (k+1) R f
  let g := wickChartTest (k+1) d r hr f
  let g' := wickChartTest (k+1) d r hr b
  let q := g'-g
  have hb := rotation_compact (k+1) R f hf
  have hbG := rotation_gap_bound R hR f M hG
  have hg : IsCompact (tsupport (g:AbsoluteTuple (k+1)→ℂ)) := chartTest_compact _ _ _ _ _ hf
  have hg' : IsCompact (tsupport (g':AbsoluteTuple (k+1)→ℂ)) := chartTest_compact _ _ _ _ _ hb
  have hchron : ∀ y∈tsupport (g:AbsoluteTuple (k+1)→ℂ), timeGaps y∈positiveProductTube k :=
    chartTest_chronological _ _ _ _ hd hM hr hrs f hG
  have hchron' : ∀ y∈tsupport (g':AbsoluteTuple (k+1)→ℂ), timeGaps y∈positiveProductTube k :=
    chartTest_chronological _ _ _ _ hd hM hr hrs b hbG
  have hsup : tsupport (q:AbsoluteTuple (k+1)→ℂ)⊆
      tsupport (g':AbsoluteTuple (k+1)→ℂ)∪tsupport (g:AbsoluteTuple (k+1)→ℂ) := by
    apply closure_minimal _ ((isClosed_tsupport _).union (isClosed_tsupport _))
    intro x hx
    by_contra hn
    simp only [mem_union,not_or] at hn
    exact hx (by
      change g' x-g x=0
      rw [image_eq_zero_of_notMem_tsupport hn.1,image_eq_zero_of_notMem_tsupport hn.2,sub_zero])
  have hq : IsCompact (tsupport (q:AbsoluteTuple (k+1)→ℂ)) :=
    (hg'.union hg).of_isClosed_subset (isClosed_tsupport _) hsup
  have hc : ∀ y∈tsupport (q:AbsoluteTuple (k+1)→ℂ), timeGaps y∈positiveProductTube k := by
    intro y hy
    rcases hsup hy with hy|hy
    · exact hchron' y hy
    · exact hchron y hy
  have hrot := h.rotations (k+1) R hdet g hg (fun y hy=>chronological_injective (hchron y hy))
  rw [chartTest_rotate (k+1) d r hr R hR f] at hrot
  have hzero : S (k+1) (fun _=>PUnit.unit) q=0 := by
    change S (k+1) (fun _=>PUnit.unit) (g'-g)=0
    rw [map_sub]
    exact sub_eq_zero.mpr hrot
  have hZ : (∫ y,F.eval k (timeGaps y) (spaceGaps y)*q y)=0 := by
    rw [←h.chronological k q hq hc]
    exact hzero
  have hZ' := wickChart_integral_zero (k+1) d r hr _ hZ
  let P x := F.eval k (wickTimes d (r:ℂ) x) (spaceGaps x)
  have hI : (∫ x,P x*(b x-f x))=0 := by
    convert hZ' using 1
    apply integral_congr_ae
    filter_upwards with x
    rw [show timeGaps (wickChart (k+1) d r hr x)=wickTimes d (r:ℂ) x from
      funext fun i=>wickChart_timeGaps k d r hr x i,wickChart_spaceGaps]
    change P x*(b x-f x)=P x*(g' (wickChart (k+1) d r hr x)-g (wickChart (k+1) d r hr x))
    rw [wickChartTest_apply,wickChartTest_apply,Homeomorph.symm_apply_apply]
  have hbI : Integrable (fun x=>P x*b x) := wickPair_integrable F k d M hd hM b hb hbG r hrs
  have hfI : Integrable (fun x=>P x*f x) := wickPair_integrable F k d M hd hM f hf hG r hrs
  simp only [mul_sub] at hI
  rw [integral_sub hbI hfI] at hI
  exact hI

private theorem rotation_invariant_compact {F : TimeTubeFamily} {S : Family PUnit} {W : DistributionFamily}
    (h : EuclideanTrace F S) (hW : FourierLaplaceBoundary F W) (k : ℕ) (R : E4≃ₗᵢ[ℝ]E4)
    (hdet : R.toLinearEquiv.toLinearMap.det=1) (hR : ∀ x,R x 0=x 0) (f : Test (k+1))
    (hf : IsCompact (tsupport (f:AbsoluteTuple (k+1)→ℂ))) :
    W (k+1) (rotateTest (k+1) R f)=W (k+1) f := by
  obtain ⟨M,hM,hG⟩ := compact_gap_bound hf
  let b := rotateTest (k+1) R f
  have hb := rotation_compact (k+1) R f hf
  have hbG := rotation_gap_bound R hR f M hG
  have hZ (d : ℝ) (hd : 0<d) :
      absolutePair F k (fun _=>d) b-absolutePair F k (fun _=>d) f=0 := by
    have he := wickLine_identity hd hM
      ((wickPair_hol F k d M hd hM b hb hbG).sub (wickPair_hol F k d M hd hM f hf hG))
      (fun r hr hrs=>real_rotation_identity h k d M r hd hM hr hrs R hdet hR f hf hG)
    simpa only [Pi.sub_apply,wickPair_minusI] using he
  have hB := (hW.cutoff_limit k b).comp (cutoff_const_tendsto k)
  have hA := (hW.cutoff_limit k f).comp (cutoff_const_tendsto k)
  have he : ∀ᶠ d : ℝ in 𝓝[>] 0, absolutePair F k (fun _=>d) b-
      absolutePair F k (fun _=>d) f=0 := by
    filter_upwards [self_mem_nhdsWithin] with d hd
    exact hZ d hd
  exact sub_eq_zero.mp (tendsto_nhds_unique (hB.sub hA)
    ((tendsto_const_nhds (x:=(0:ℂ))).congr' (he.mono fun _ h=>h.symm)))

/-- Every spatial proper rotation preserves the full Schwartz boundary. -/
theorem spatial_rotation_invariant {F : TimeTubeFamily} {S : Family PUnit} {W : DistributionFamily}
    (h : EuclideanTrace F S) (hW : FourierLaplaceBoundary F W) (k : ℕ) (R : E4≃ₗᵢ[ℝ]E4)
    (hdet : R.toLinearEquiv.toLinearMap.det=1) (hR : ∀ x,R x 0=x 0) (f : Test (k+1)) :
    W (k+1) (rotateTest (k+1) R f)=W (k+1) f := by
  apply sub_eq_zero.mp
  exact continuous_zero_of_compact (k+1) (fun f=>W (k+1) (rotateTest (k+1) R f)-W (k+1) f)
    (((W (k+1)).continuous.comp (rotateTest (k+1) R).continuous).sub (W (k+1)).continuous)
    (fun f hf=>sub_eq_zero.mpr (rotation_invariant_compact h hW k R hdet hR f hf)) f

attribute [local instance] absolute_volume_haar

private theorem absolutePair_translate (F : TimeTubeFamily) (k : ℕ) (s : Fin k→ℝ)
    (a : E4) (f : Test (k+1)) :
    absolutePair F k s (translationTest (k+1) a f)=absolutePair F k s f := by
  let c : AbsoluteTuple (k+1) := fun _=>a
  let P (x : AbsoluteTuple (k+1)) := F.eval k (fun i=>(s i:ℂ)-I*timeGaps x i) (spaceGaps x)*f x
  have htime (x : AbsoluteTuple (k+1)) : timeGaps (x+c)=timeGaps x := by
    funext i
    simp only [timeGaps,Pi.add_apply,PiLp.add_apply,c]
    push_cast
    ring
  have hspace (x : AbsoluteTuple (k+1)) : spaceGaps (x+c)=spaceGaps x := by
    funext i
    ext j
    simp [spaceGaps,Pi.add_apply,PiLp.add_apply,c]
  have he : (fun x : AbsoluteTuple (k+1)=> F.eval k (fun i=>(s i:ℂ)-I*timeGaps x i)
      (spaceGaps x)*translationTest (k+1) a f x)=(fun x=>P (x+c)) := by
    funext x
    simp only [P,htime,hspace,translationTest_apply]
    rfl
  rw [absolutePair,he,integral_add_right_eq_self]
  rfl

theorem translation_invariant {F : TimeTubeFamily} {W : DistributionFamily}
    (hW : FourierLaplaceBoundary F W) (k : ℕ) (a : E4) (f : Test (k+1)) :
    W (k+1) (translationTest (k+1) a f)=W (k+1) f := by
  haveI := positiveCutoffs_neBot k
  exact tendsto_nhds_unique (hW.cutoff_limit k (translationTest (k+1) a f))
    ((hW.cutoff_limit k f).congr' (Eventually.of_forall fun s=>(absolutePair_translate F k s a f).symm))

private theorem lorentz_invariant {F : TimeTubeFamily} {S : Family PUnit} {W : DistributionFamily}
    (h : EuclideanTrace F S) (hW : FourierLaplaceBoundary F W) (k : ℕ) (L : Lorentz)
    (f : Test (k+1)) :
    W (k+1) (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (ContinuousLinearEquiv.piCongrRight fun _ : Fin (k+1)=>L.linear) f)=W (k+1) f := by
  obtain ⟨u,hu,t,R,hdet,hR,hL⟩ := L.decompose
  let g := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (boostOrbit (k+1) u hu t) f
  have he : SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (ContinuousLinearEquiv.piCongrRight fun _ : Fin (k+1)=>L.linear) f=rotateTest (k+1) R g := by
    ext x
    rw [rotateTest_apply]
    apply congrArg f
    funext i
    change L.linear (x i)=boostOrbit (k+1) u hu t (fun j=>R (x j)) i
    rw [boostOrbit_apply]
    exact hL (x i)
  rw [he,spatial_rotation_invariant h hW k R hdet hR,boost_invariant h hW k u hu t f]

/-- Exact Poincare covariance in the literal signature of
`Wightman.Axioms.covariance`. -/
theorem wick_poincare_covariance {F : TimeTubeFamily} {S : Family PUnit} {W : DistributionFamily}
    (h : EuclideanTrace F S) (hW : FourierLaplaceBoundary F W) :
    ∀ (g : Poincare) (n : ℕ) (f : Test n), W n (actTest g n f)=W n f := by
  intro g n f
  cases n with
  | zero =>
    rw [hW.normalized,hW.normalized,actTest_apply]
    congr 1
    funext i
    exact Fin.elim0 i
  | succ k =>
    let b := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (ContinuousLinearEquiv.piCongrRight fun _ : Fin (k+1)=>g.lorentz.inverse.linear) f
    have he : actTest g (k+1) f=translationTest (k+1) (-g.translation) b := by
      ext x
      rw [actTest_apply,translationTest_apply]
      apply congrArg f
      funext i
      simp [Poincare.inverse_apply,Lorentz.inverse,sub_eq_add_neg]
    rw [he,translation_invariant hW k,lorentz_invariant h hW k]

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.TimeTube
