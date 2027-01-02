/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerEscapingTraceGeometry
public import TruthMines.Results.KerrDeSitterUniqueness.NativeRectangleThreeHalvesBound
public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerFixedBandGoodTrace
public import TruthMines.Core.Analysis.HolderSpaces.CompactExtension
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerEscapingCompactSmoothSign

/-! # Actual fixed corner rectangles anchored at the retained trace

The raw fields on the two overlapping edge patches are controlled
relative to the same interior density mean, assuming the explicit
three-halves gradient moment and positive-length good trace.
A second statement uses the already verified fixed-radius discard
theorem to supply that good trace from the actual band moments.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function MeasureTheory Metric
open scoped Topology ContDiff ENNReal
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

def cornerAnchorLower (upper : Bool) : ℝ := if upper then Real.pi/10 else 0

def cornerAnchorWidth (upper : Bool) : ℝ :=
  if upper then Real.pi/2-Real.pi/10 else Real.pi/3

def cornerAnchorEdge (upper : Bool) : ℝ := if upper then cornerAnchorWidth upper else 0

private theorem cornerAnchor_edge_mem (upper : Bool) :
    cornerAnchorEdge upper∈Icc 0 (cornerAnchorWidth upper) := by
  cases upper <;> simp [cornerAnchorEdge,cornerAnchorWidth] <;> linarith [Real.pi_pos]

private theorem cornerAnchor_edge_point (upper : Bool) (s : ℝ) :
    cornerProductChart (cornerAnchorLower upper) (s,cornerAnchorEdge upper)=
      microscopicEuclidean (s,cornerNormalOffset upper) := by
  have H := cornerProductChart_coords (cornerAnchorLower upper) (s,cornerAnchorEdge upper)
  ext i
  fin_cases i
  · exact H.1
  · change (cornerProductChart (cornerAnchorLower upper) (s,cornerAnchorEdge upper)) 1 =
      (microscopicEuclidean (s,cornerNormalOffset upper)) 1
    rw [H.2]
    cases upper <;> simp [cornerAnchorLower,cornerAnchorEdge,cornerAnchorWidth,cornerNormalOffset,microscopicEuclidean]

private theorem cornerAnchor_rect_in_patch (upper : Bool) (a b : ℝ) :
    cornerPackedRect a b (cornerAnchorLower upper) (cornerAnchorLower upper+cornerAnchorWidth upper)⊆
      if upper then nativeCornerStrip (Real.pi/12) (11*Real.pi/12)
        else nativeCornerStrip (-(5*Real.pi/12)) (5*Real.pi/12) := by
  intro z hz
  change z 0∈Icc a b ∧ z 1∈Icc (cornerAnchorLower upper) (cornerAnchorLower upper+cornerAnchorWidth upper) at hz
  cases upper <;> simp only [cornerAnchorLower, cornerAnchorWidth, Bool.false_eq_true, ite_false, ite_true] at hz ⊢
  · exact ⟨by linarith [hz.2.1,Real.pi_pos],by linarith [hz.2.2,Real.pi_pos]⟩
  · exact ⟨by linarith [hz.2.1,Real.pi_pos],by linarith [hz.2.2,Real.pi_pos]⟩

/-- Both actual angular patches contain the common Whitney reference
disc whenever the fixed time interval contains its translated radius. -/
theorem cornerAnchor_reference_disk_subset (upper : Bool) {a b : ℝ}
    (ha : a≤ -(Real.pi/512)) (hb : Real.pi/512≤b) :
    ball (microscopicEuclidean (0,Real.pi/8)) (Real.pi/512)⊆
      cornerPackedRect a b (cornerAnchorLower upper)
        (cornerAnchorLower upper+cornerAnchorWidth upper) := by
  intro z hz
  have hnorm : ‖z-microscopicEuclidean (0,Real.pi/8)‖<Real.pi/512 := by
    simpa [dist_eq_norm] using hz
  have h0 : |z 0|<Real.pi/512 := by
    have H := (microscopic_coordinate_abs_le (z-microscopicEuclidean (0,Real.pi/8)) 0).trans_lt hnorm
    simpa [microscopicEuclidean] using H
  have h1 : |z 1-Real.pi/8|<Real.pi/512 := by
    have H := (microscopic_coordinate_abs_le (z-microscopicEuclidean (0,Real.pi/8)) 1).trans_lt hnorm
    simpa [microscopicEuclidean] using H
  rw [abs_lt] at h0 h1
  refine ⟨⟨by linarith [h0.1],by linarith [h0.2]⟩,?_⟩
  cases upper <;> simp only [cornerAnchorLower,cornerAnchorWidth,Bool.false_eq_true,ite_false,ite_true]
  all_goals exact ⟨by linarith [h1.1,Real.pi_pos],by linarith [h1.2,Real.pi_pos]⟩

/-- The genuine packed axis/horizon rectangles have bounded value
three-halves moments relative to the actual shared density mean. -/
theorem nativeCorner_raw_rectangle_anchor (upper : Bool) {a b E Ctrace m0 : ℝ}
    (hab : a<b) (hE : 0≤E) (hC : 0≤Ctrace) (hm0 : 0<m0) :
    ∃ Kbound≥0, ∀ (S : Space) (T : GlobalTwist S) (left north : Bool)
        (r0 B t_ref : ℝ), 0<r0 → r0<S.μ*Real.pi → r0<Real.pi →
      0≤B → (∀p∈relativeAxisCollar north r0, |nativeAxisNormalizedTwist S T north p|≤B) →
      0<t_ref+a →
      let l := cornerAnchorLower upper
      let K := cornerPackedRect a b l (l+cornerAnchorWidth upper)
      let q := cornerNormalizedPull 1 t_ref (cornerRetainedOrbitW S T left north upper r0 B)
      let m := nativeCornerRetainedReference S T left north r0 t_ref
      IntegrableOn (fun z=>‖planarGradient q z‖^(3/2:ℝ)) K →
      (∫z in K,‖planarGradient q z‖^(3/2:ℝ))≤E →
      ∀ (good : Set ℝ), MeasurableSet good → good⊆Icc a b →
        m0≤volume.real good →
        (∀s∈good, |Real.log |orbD 1 (logCornerR S T left north r0)
          (t_ref+s,cornerNormalOffset upper)|-m|≤Ctrace) →
      IntegrableOn (fun z=>|q z-m|^(3/2:ℝ)) K ∧
        (∫z in K,|q z-m|^(3/2:ℝ))≤Kbound := by
  let ell := cornerAnchorWidth upper
  let l := cornerAnchorLower upper
  let e := cornerAnchorEdge upper
  have hell : 0<ell := by cases upper <;> dsimp [ell,cornerAnchorWidth] <;> linarith [Real.pi_pos]
  have he : e∈Icc 0 ell := cornerAnchor_edge_mem upper
  obtain ⟨Kbound,hKbound,H⟩ := NativeStrip.fixed_rectangle_threeHalves_bound_of_good_trace
    hab hell he (show 0≤2*E by positivity) hC hm0
  refine ⟨Kbound,hKbound,?_⟩
  intro S T left north r0 B t_ref hr hrx hry hB hb ht _ K q m hgi hgrad good hg hsub hsize hgood
  let D := if upper then nativeCornerStrip (Real.pi/12) (11*Real.pi/12)
    else nativeCornerStrip (-(5*Real.pi/12)) (5*Real.pi/12)
  let U := D∩{z:E₂|0<t_ref+z 0}
  let R := NativeStrip.rect a b ell
  let F := cornerProductChart l
  have hK : IsCompact K := cornerPackedRect_compact a b l (l+ell)
  have hD : IsOpen D := by cases upper <;> exact nativeCornerStrip_open _ _
  have hU : IsOpen U := hD.inter
    (isOpen_lt continuous_const (continuous_const.add (EuclideanSpace.proj (0:Fin 2)).continuous))
  have hKU : K⊆U := by
    intro z hz
    refine ⟨cornerAnchor_rect_in_patch upper a b hz,?_⟩
    have hz0 : a≤z 0 := hz.1.1
    exact show 0<t_ref+z 0 by linarith
  have hqs (z : E₂) (hz : z∈U) : ContDiffAt ℝ ∞ q z :=
    (cornerEscaping_smooth_sign_at S T left north upper hr hrx hry hB
      (show (0:ℝ)<1 by norm_num) hb hz.2.le hz.1).1
  obtain ⟨Q,hQ,_,eqQ⟩ := exists_compact_smooth_extension hK hU hKU hqs
  let u := Q∘F
  have hu : ContDiff ℝ ∞ u := hQ.comp (cornerProductChart_smooth l)
  have hder (i : Fin 2) (z : E₂) (hz:z∈K) :
      partialDeriv i Q z=partialDeriv i q z := by
    unfold partialDeriv
    rw [(eqQ z hz).fderiv_eq]
  have hI (i:Fin 2) : IntegrableOn (fun z=>|partialDeriv i Q z|^(3/2:ℝ)) K :=
    ((Real.continuous_rpow_const (q:=3/2) (by norm_num)).comp
      (partialDeriv_smooth hQ i).continuous.abs).continuousOn.integrableOn_compact hK
  have hcomp (i : Fin 2) : (∫p in R,|orbD i u p|^(3/2:ℝ))≤E := by
    have hpt (z : E₂) (hz:z∈K) : |partialDeriv i Q z|^(3/2:ℝ)≤
        ‖planarGradient q z‖^(3/2:ℝ) := by
      rw [hder i z hz]
      apply Real.rpow_le_rpow (abs_nonneg _) _ (by norm_num)
      simpa [planarGradient] using microscopic_coordinate_abs_le (planarGradient q z) i
    calc
      (∫p in R,|orbD i u p|^(3/2:ℝ))=
        ∫p in R,|partialDeriv i Q (F p)|^(3/2:ℝ) := by
          apply setIntegral_congr_fun (isCompact_Icc.prod isCompact_Icc).measurableSet
          intro p hp
          change |orbD i (Q∘cornerProductChart l) p|^(3/2:ℝ)=
            |partialDeriv i Q (cornerProductChart l p)|^(3/2:ℝ)
          rw [cornerProductChart_orbD l ((hQ.differentiable (by simp)) _) i]
      _ = ∫z in K,|partialDeriv i Q z|^(3/2:ℝ) :=
        (cornerPackedRect_integral (fun z=>|partialDeriv i Q z|^(3/2:ℝ)) a b l ell).symm
      _ ≤ _ := (setIntegral_mono_on (hI i) hgi hK.measurableSet hpt).trans hgrad
  have hgrad' : (∫p in R,|orbD 0 u p|^(3/2:ℝ))+
      (∫p in R,|orbD 1 u p|^(3/2:ℝ))≤2*E := by linarith [hcomp 0,hcomp 1]
  have htgood (s : ℝ) (hs:s∈good) : |u (s,e)-m|≤Ctrace := by
    have hsR : (s,e)∈R := ⟨hsub hs,he⟩
    have hz : F (s,e)∈K := by
      change (s,e)∈F⁻¹' K
      rw [cornerProductChart_preimage_rect]
      exact hsR
    change |Q (F (s,e))-m|≤Ctrace
    rw [(eqQ _ hz).eq_of_nhds,cornerAnchor_edge_point upper s]
    have Ht := nativeCornerRetainedNormalizedTrace_eq_pull S T left north upper
      (r0:=r0) (B:=B) (M:=1) (t:=t_ref) (s:=s) hr hrx hry (by linarith [(hsub hs).1])
    have Ht' : Real.log |orbD 1 (logCornerR S T left north r0)
        (t_ref+s,cornerNormalOffset upper)|-m=
        q (microscopicEuclidean (s,cornerNormalOffset upper))-m := by
      simpa [cornerRetainedNormalizedTrace,nativeCornerRetainedReference,div_one] using Ht
    rw [←Ht']
    exact hgood s hs
  obtain ⟨hInt,hbound⟩ := H u hu hgrad' m good hg hsub hsize htgood
  have hn (z : E₂) (hz:z∈K) : |Q z-m|^(3/2:ℝ)=|q z-m|^(3/2:ℝ) := by
    rw [(eqQ z hz).eq_of_nhds]
  have hInt' : IntegrableOn (fun z=>|Q z-m|^(3/2:ℝ)) K :=
    (cornerPackedRect_integrableOn (fun z=>|Q z-m|^(3/2:ℝ)) a b l ell).mpr hInt
  refine ⟨hInt'.congr_fun hn hK.measurableSet,?_⟩
  calc
    (∫z in K,|q z-m|^(3/2:ℝ))=∫z in K,|Q z-m|^(3/2:ℝ) :=
      (setIntegral_congr_fun hK.measurableSet hn).symm
    _=∫p in R,|u p-m|^(3/2:ℝ) :=
      cornerPackedRect_integral (fun z=>|Q z-m|^(3/2:ℝ)) a b l ell
    _≤_ := hbound

/-- The fixed actual band-moment discard theorem supplies the good
trace in the raw rectangle anchor estimate, without assuming any
additional trace information about the actual fields. -/
theorem nativeCorner_raw_rectangle_anchor_of_band_moments (upper : Bool)
    {a b B A Bmoment h₀ E : ℝ}
    (hab : a<b) (hB : 0≤B) (hA : 0≤A) (hBm : 0≤Bmoment)
    (hh₀ : 0<h₀) (hsmall : h₀<Real.pi/16) (hE : 0≤E) :
    ∃ Kbound≥0, ∀ (S : Space) (T : GlobalTwist S) (left north : Bool)
        (r0 t_ref : ℝ), 0<r0 → r0<S.μ*Real.pi → r0<Real.pi →
      Real.pi/2≤t_ref → (∀s∈Icc a b,Real.pi/2≤t_ref+s) →
      (∀p∈relativeAxisCollar north r0, |nativeAxisNormalizedTwist S T north p|≤B) →
      let K₀ := edgeThickBand a b h₀
      let f := cornerRetainedBandSource S T left north upper r0 B a b h₀ t_ref
      let g := cornerRetainedBandGradient S T left north upper r0 B a b h₀ t_ref
      IntegrableOn f K₀ → IntegrableOn g K₀ →
      IntegrableOn (fun z=>g z^(3/2:ℝ)) K₀ →
      (∫z in K₀,f z)≤A → (∫z in K₀,g z^(3/2:ℝ))≤Bmoment →
      let l := cornerAnchorLower upper
      let K := cornerPackedRect a b l (l+cornerAnchorWidth upper)
      let q := cornerNormalizedPull 1 t_ref (cornerRetainedOrbitW S T left north upper r0 B)
      let m := nativeCornerRetainedReference S T left north r0 t_ref
      IntegrableOn (fun z=>‖planarGradient q z‖^(3/2:ℝ)) K →
      (∫z in K,‖planarGradient q z‖^(3/2:ℝ))≤E →
      IntegrableOn (fun z=>|q z-m|^(3/2:ℝ)) K ∧
        (∫z in K,|q z-m|^(3/2:ℝ))≤Kbound := by
  obtain ⟨_,_,_,Ctrace,hC,Hgood⟩ := actualCorner_fixed_band_goodTrace
    hB hA hBm hab hh₀ hsmall
  obtain ⟨Kbound,hKb,H⟩ := nativeCorner_raw_rectangle_anchor upper hab hE hC
    (show 0<(b-a)/2 by linarith)
  refine ⟨Kbound,hKb,?_⟩
  intro S T left north r0 t_ref hr hrx hry htr hts hb _ _ _ hfI hgI hgP hF hG _ _ _ _ hgi hgrad
  have ht : 0<t_ref+a := by linarith [hts a (left_mem_Icc.mpr hab.le),Real.pi_pos]
  obtain ⟨good,hg,hsub,hsize,hgood⟩ := Hgood S T left north upper r0 t_ref hr hrx hry
    htr hts hb hfI hgI hgP hF hG
  exact H S T left north r0 B t_ref hr hrx hry hB hb ht hgi hgrad good hg hsub hsize hgood

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
