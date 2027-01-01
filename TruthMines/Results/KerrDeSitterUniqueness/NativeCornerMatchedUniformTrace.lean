/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerSelectedAnnularDensity
public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerAnnularRangeTrace
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerMatchedEdgeCurrentRawData
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerAnnularSubcritical

/-! # Actual matched edge trace bound from the selected annular range -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory Function
open scoped Topology ContDiff ENNReal Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- True uniform trace bound. The endpoints are selected from their
actual source masses, not from an assumed uniform boundary density. -/
theorem nativeCornerMatchedEdge_uniform_trace {Λ r0 δ B d Mmax:ℝ}
    (hΛ:0<Λ)(hr:0<r0)(hry:r0≤Real.pi/2)(hrδ:r0≤δ)(hδ:0<δ)
    (hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hMmax:0≤Mmax):
    ∃tmin≥2,∃C≥0,∀(S:Space)(T:GlobalTwist S)(left north upper:Bool)(t:ℝ),
      tmin≤t → S.Λ=Λ → r0≤S.μ*Real.pi/2 →
      (∀north p,p∈relativeAxisCollar north δ → |nativeAxisNormalizedTwist S T north p|≤B) →
      nativePolarNormalization S T r0 δ B d≤Mmax →
      let R:=Real.pi/64
      let q:=nativeCornerMatchedEdgeQ S T left north upper r0 B t
      IntegrableOn (fun x:ℝ=>Real.exp (q (x•stdBasis 0))) (Ioo (-R) R)∧
      (∫x in Ioo (-R) R,Real.exp (q (x•stdBasis 0)))≤C:=by
  let R:=Real.pi/64
  have hR:0<R:=by dsimp [R];positivity
  have hRθ:2*R<Real.pi/2:=by dsimp [R];linarith [Real.pi_pos]
  obtain ⟨t0,ht0,b,hb,hbR,D,hD,H0⟩:=nativeCornerMatchedEdge_selected_annular_density hΛ hr hry hrδ hδ hδπ hB hd hMmax
  obtain ⟨t1,ht1,N,hN,H1⟩:=nativeCornerMatchedEdge_current_raw_data hΛ hr hry hrδ hδ hδπ hB hd hMmax
  let V:=volume.real (ball (0:E₂) (2*R))
  let C0:=D*V+2*D*(1+B)*(Real.sqrt N*Real.sqrt V)
  let C:=C0/(2*b)+1
  let tmin:=max t0 t1
  refine ⟨tmin,ht0.trans (le_max_left _ _),C,by dsimp [C,C0,V];positivity,?_⟩
  intro S T left north upper t ht hS hrx htw hM
  obtain ⟨s,hs,Hs⟩:=H0 S T left north upper t ((le_max_left _ _).trans ht) hS hrx htw hM
  obtain ⟨hSmooth,hReg,hT⟩:=H1 S T left north upper t ((le_max_right _ _).trans ht) hS hrx htw hM
  let m:=nativeCornerRetainedReference S T left north r0 t
  let U:=upperHalfAnnulusRange (s-b) (s+b)
  let p:=logCornerCurrentChart upper t
  let f:=if upper then logCornerMatchedP S T left north r0 m else logCornerMatchedA S left north r0 m
  let g:=fun z=>currentNorm (fun i=>orbD i f) (p z)^2
  let Traw:=fun z=>logCornerTwistSource S T left north r0 (p z)
  let K:=ball (0:E₂) (2*R)∩{z|0<z 1}
  change s∈Icc (5*R/4) (7*R/4) at hs
  change b≤R/4 at hbR
  have hRA:R≤s-b:=by linarith [hs.1]
  have hBR:s+b≤2*R:=by linarith [hs.2]
  have hAB:s-b<s+b:=by linarith
  have hsub:U⊆K:=fun _ hz=>⟨ball_subset_ball hBR hz.1.1,hz.2⟩
  have hgi:IntegrableOn g U∧(∫z in U,g z)≤N:=by
    change IntegrableOn g K∧_≤N at hReg
    exact ⟨hReg.1.mono_set hsub,(setIntegral_mono_set hReg.1 (Eventually.of_forall fun _=>sq_nonneg _)
      (Eventually.of_forall hsub)).trans hReg.2⟩
  have hTi:IntegrableOn Traw U∧(∫z in U,Traw z)≤N:=by
    change IntegrableOn Traw K∧_≤N at hT
    exact ⟨hT.1.mono_set hsub,(setIntegral_mono_set hT.1
      (Eventually.of_forall fun _=>logCornerTwistSource_nonneg S T left north r0 _)
      (Eventually.of_forall hsub)).trans hT.2⟩
  have hx:r0<S.μ*Real.pi:=by linarith [mul_pos S.μ_pos Real.pi_pos]
  have hy:r0<Real.pi:=by linarith [Real.pi_pos]
  have ht2:2≤t:=ht0.trans ((le_max_left _ _).trans ht)
  have htR:2*R≤t:=by dsimp [R];linarith [Real.pi_lt_four]
  have hbr:∀z∈relativeAxisCollar north r0,|nativeAxisNormalizedTwist S T north z|≤B:=by
    intro z hz
    apply htw north z
    cases north <;> simp [relativeAxisCollar,relativeAxisCollarLower,relativeAxisCollarUpper] at hz ⊢
    · exact ⟨hz.1,by linarith [hz.2.1],hz.2.2⟩
    · exact ⟨hz.1,hz.2.1,hz.2.2.trans hrδ⟩
  have hbB:∀z∈U,|logCornerB S T left north r0 (p z)|≤B:=by
    intro z hz
    have hnorm:‖z‖<2*R:=mem_ball_zero_iff.mp (hsub hz).1
    have h0:=abs_lt.mp ((microscopic_coordinate_abs_le z 0).trans_lt hnorm)
    have h1:=abs_lt.mp ((microscopic_coordinate_abs_le z 1).trans_lt hnorm)
    apply logCornerB_reflected_bound S T left north hr hx hy hB hbr
    · change 0≤t+z 0
      linarith
    · change cornerNormalOffset upper+cornerNormalSign upper*z 1∈Ioo (-(Real.pi/2)) (Real.pi/2)
      have hpos:0<z 1:=hz.2
      cases upper <;> simp [cornerNormalOffset,cornerNormalSign] <;> constructor <;> linarith [Real.pi_pos]
  have Htrace:=logCorner_conditional_annular_range_trace S T left north upper hr hx hy hR hRA hAB hBR hRθ m t htR
    hB hD hN hSmooth hbB (fun z hz=>(Hs z hz).1) (fun z hz=>(Hs z hz).2) hgi hTi
  let q:=nativeCornerMatchedEdgeQ S T left north upper r0 B t
  change IntegrableOn (fun x:ℝ=>Real.exp (q (x•stdBasis 0))) (Ioo (-R) R)∧
    (∫x in Ioo (-R) R,Real.exp (q (x•stdBasis 0)))≤C
  simp_rw [show ∀x:ℝ,q (x•stdBasis 0)=cornerRetainedOrbitW S T left north upper r0 B (t+x,cornerNormalOffset upper)-m
    from nativeCornerMatchedEdgeQ_trace_eq S T left north upper r0 B t]
  simpa only [C,C0,V,show s+b-(s-b)=2*b by ring] using Htrace

/-- The strict trace threshold can now be applied without an annular
moment hypothesis on the family. -/
theorem nativeCornerMatchedEdge_subcritical_actual_sequence {Λ r0 δ B d Mmax:ℝ}
    (hΛ:0<Λ)(hr:0<r0)(hry:r0≤Real.pi/2)(hrδ:r0≤δ)(hδ:0<δ)
    (hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hMmax:0≤Mmax):
    ∃tmin≥2,∀(S:ℕ→Space)(T:∀n,GlobalTwist (S n))(left north upper:Bool)(time:ℕ→ℝ),
      (∀ᶠ n in atTop,tmin≤time n∧(S n).Λ=Λ∧r0≤(S n).μ*Real.pi/2∧
        (∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist (S n) (T n) north p|≤B)∧
        nativePolarNormalization (S n) (T n) r0 δ B d≤Mmax) →
      let R:=Real.pi/64
      let σ:=fun n=>nativeCornerMatchedEdgeSigma (S n) (T n) left north upper r0 (time n)
      let Q:=fun n=>cornerMatchedEdgePull upper (time n) (logCornerQ (S n) left north r0)
      ∃r∈Ioo (0:ℝ) R,∃s>2,∃C≥0,∀ᶠ n in atTop,
        IntegrableOn (fun z=>Real.exp (s*σ n z)) (ball 0 r) ∧
        (∫z in ball 0 r,Real.exp (s*σ n z))≤C ∧
        MemLp (Q n) (ENNReal.ofReal (s/2)) (volume.restrict (ball 0 r)) ∧
        IntegrableOn (fun z=>Q n z^(s/2)) (ball 0 r) ∧
        (∫z in ball 0 r,Q n z^(s/2))≤C:=by
  obtain ⟨t0,ht0,A,hA,H0⟩:=nativeCornerMatchedEdge_uniform_trace hΛ hr hry hrδ hδ hδπ hB hd hMmax
  obtain ⟨t1,ht1,H1⟩:=nativeCornerMatchedEdge_subcritical hΛ hr hry hrδ hδ hδπ hB hd hMmax
  refine ⟨max t0 t1,ht0.trans (le_max_left _ _),?_⟩
  intro S T left north upper time hpar
  exact H1 S T left north upper time A
    (hpar.mono fun n hn=>⟨(le_max_right _ _).trans hn.1,hn.2⟩)
    (hpar.mono fun n hn=>H0 (S n) (T n) left north upper (time n)
      ((le_max_left _ _).trans hn.1) hn.2.1 hn.2.2.1 hn.2.2.2.1 hn.2.2.2.2)

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
