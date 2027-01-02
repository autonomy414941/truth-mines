module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.ArcSubdivision
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic

/-! # Compactness of the intrinsic collapsed area distance

The closed rectangle inherits an everywhere finite pseudometric from
the actual area length. In particular, every distance has an exact
arclength midpoint, rather than merely arbitrarily short approximate
piecewise-smooth paths. This remains true when an entire boundary edge
has zero length. -/
@[expose] public noncomputable section
open Set MeasureTheory
open scoped Interval ENNReal NNReal
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric

private theorem flatSpeed_bound (μ : ℝ) (v : OrbitPlane) :
    Real.sqrt ((μ*v.1)^2+v.2^2)≤(|μ|+1)*‖v‖ := by
  have A:0≤|μ*v.1| := abs_nonneg _
  have B:0≤|v.2| := abs_nonneg _
  have E:Real.sqrt ((μ*v.1)^2+v.2^2)≤|μ*v.1|+|v.2| := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨add_nonneg A B,?_⟩
    nlinarith only [mul_nonneg A B,sq_abs (μ*v.1),sq_abs v.2]
  calc _ ≤ |μ*v.1|+|v.2| := E
       _ ≤ |μ| * ‖v‖+‖v‖ := by
         rw [abs_mul]
         exact add_le_add (mul_le_mul_of_nonneg_left (norm_fst_le v) (abs_nonneg _)) (norm_snd_le v)
       _ = _ := by ring

private theorem segmentBound {μ : ℝ} {F : Fields} {D : Set OrbitPlane}
    (hD : Convex ℝ D) (hF : ContinuousOn (completionDensity F) D)
    {C : ℝ} (hC : 0≤C) (bound : ∀ p∈D, |completionDensity F p|≤C)
    {p q : OrbitPlane} (hp : p∈D) (hq : q∈D) :
    areaDistance μ F D p q ≤ ENNReal.ofReal ((C*(|μ|+1))*dist p q) := by
  let γ:=fun t:ℝ=>p+t•(q-p)
  have reg (t : ℝ) : ContDiffAt ℝ 1 γ t :=
    contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
  have image : MapsTo γ (Icc 0 1) D := by
    intro t ht
    have E : γ t=(1-t)•p+t•q := by dsimp [γ]; module
    rw [E]
    exact hD hp hq (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have d (t : ℝ) : HasDerivAt γ (q-p) t := by
    change HasDerivAt (fun t:ℝ=>p+t•(q-p)) (q-p) t
    simpa only [id_eq,one_smul] using ((hasDerivAt_id t).smul_const (q-p)).const_add p
  have ends : γ 0=p ∧ γ 1=q := by simp [γ]
  have L:=areaDistance_le (HasAreaChain.arc (μ:=μ) (F:=F) γ (fun t _=>reg t) image)
  rw [ends.1,ends.2,areaArcLength_eq_integral μ F hF (fun t _=>reg t) image] at L
  apply L.trans
  apply ENNReal.ofReal_le_ofReal
  have E : ∀ t∈Icc (0:ℝ) 1,
      areaSpeed μ F (γ t) (deriv γ t) ≤ (C*(|μ|+1))*dist p q := by
    intro t ht
    rw [(d t).deriv,areaSpeed,dist_eq_norm,norm_sub_rev]
    calc _ ≤ C*((|μ|+1)*‖q-p‖) := mul_le_mul (bound _ (image ht)) (flatSpeed_bound μ (q-p))
          (Real.sqrt_nonneg _) hC
         _ = _ := by ring
  have H:ContinuousOn (fun t=>areaSpeed μ F (γ t) (deriv γ t)) (Icc (0:ℝ) 1) := by
    have c:ContinuousOn γ (Icc (0:ℝ) 1):=fun t _=>(reg t).continuousAt.continuousWithinAt
    have D:∀ t∈Icc (0:ℝ) 1, areaSpeed μ F (γ t) (deriv γ t)=
        areaSpeed μ F (γ t) (q-p) := fun t _=>congrArg (areaSpeed μ F (γ t)) (d t).deriv
    rw [continuousOn_congr D]
    unfold areaSpeed
    exact (hF.comp c image).abs.mul continuousOn_const
  calc _ ≤ ∫ (_t:ℝ) in 0..1,(C*(|μ|+1))*dist p q := intervalIntegral.integral_mono_on zero_le_one
          (H.intervalIntegrable_of_Icc zero_le_one) (intervalIntegrable_const) E
       _ = _ := by simp

/-- The real version is safe on a compact convex orbit domain because
all of its extended distances are finite by the segment estimate. -/
def finiteAreaDistance (μ : ℝ) (F : Fields) (D : Set OrbitPlane) (p q : OrbitPlane) : ℝ :=
  (areaDistance μ F D p q).toReal

theorem exists_areaDistance_bound {μ : ℝ} {F : Fields} {D : Set OrbitPlane}
    (hD : Convex ℝ D) (hK : IsCompact D) (hF : ContinuousOn (completionDensity F) D) :
    ∃ C:ℝ≥0, ∀ p∈D, ∀ q∈D,
      areaDistance μ F D p q≤ENNReal.ofReal ((C:ℝ)*dist p q) := by
  by_cases hn:D.Nonempty
  · obtain ⟨p,hp,hmax⟩:=hK.exists_isMaxOn hn hF.abs
    let C:=|completionDensity F p|
    let B:ℝ≥0 := ⟨C*(|μ|+1),by dsimp [C]; positivity⟩
    exact ⟨B,fun x hx y hy=> segmentBound hD hF (abs_nonneg _) (fun z hz=>hmax hz) hx hy⟩
  · exact ⟨0,fun p hp=>False.elim (hn ⟨p,hp⟩)⟩

private theorem distance_finite_of_bound {μ : ℝ} {F : Fields} {D : Set OrbitPlane}
    {C : ℝ≥0}
    (hB : ∀ p∈D, ∀ q∈D, areaDistance μ F D p q≤ENNReal.ofReal ((C:ℝ)*dist p q))
    {p q : OrbitPlane} (hp : p∈D) (hq : q∈D) :
    areaDistance μ F D p q≠⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hB p hp q hq)

theorem continuous_finiteAreaDistance {μ : ℝ} {F : Fields} {D : Set OrbitPlane}
    (hD : Convex ℝ D) (hK : IsCompact D) (hF : ContinuousOn (completionDensity F) D)
    {p : OrbitPlane} (hp : p∈D) :
    ContinuousOn (finiteAreaDistance μ F D p) D := by
  obtain ⟨C,hB⟩:=exists_areaDistance_bound (μ:=μ) hD hK hF
  have N {p q : OrbitPlane} (hp : p∈D) (hq : q∈D) := distance_finite_of_bound hB hp hq
  apply (LipschitzOnWith.of_dist_le_mul (K:=C) (f:=finiteAreaDistance μ F D p) ?_).continuousOn
  intro x hx y hy
  have tri (x y : OrbitPlane) (hx : x∈D) (hy : y∈D) :
      finiteAreaDistance μ F D p x≤finiteAreaDistance μ F D p y+finiteAreaDistance μ F D y x := by
    unfold finiteAreaDistance
    have T:=ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨N hp hy,N hy hx⟩)
      (areaDistance_triangle μ F D p y x)
    rwa [ENNReal.toReal_add (N hp hy) (N hy hx)] at T
  have s : finiteAreaDistance μ F D y x=finiteAreaDistance μ F D x y := by
    unfold finiteAreaDistance
    rw [areaDistance_symm μ F D y x]
  have B : finiteAreaDistance μ F D x y≤(C:ℝ)*dist x y := by
    unfold finiteAreaDistance
    rw [←ENNReal.toReal_ofReal (show 0≤(C:ℝ)*dist x y by positivity)]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (hB x hx y hy)
  rw [Real.dist_eq]
  exact abs_le.mpr ⟨by linarith only [tri y x hy hx,B],by linarith only [tri x y hx hy,B,s]⟩

/-- Compactness realizes every distance subdivision, including one
at a collapsed-axis endpoint. The proof approximates the infimum by
actual finite chains and subdivides those exact arc lengths. -/
theorem exact_distance_split {μ : ℝ} {F : Fields} {D : Set OrbitPlane}
    (hD : Convex ℝ D) (hK : IsCompact D) (hF : ContinuousOn (completionDensity F) D)
    {p q : OrbitPlane} (hp : p∈D) (hq : q∈D) {s : ℝ}
    (hs : 0≤s) (hs' : s≤finiteAreaDistance μ F D p q) :
    ∃ x∈D, finiteAreaDistance μ F D p x=s ∧
      finiteAreaDistance μ F D x q=finiteAreaDistance μ F D p q-s := by
  let d:=finiteAreaDistance μ F D
  let r:=d p q
  obtain ⟨C,hB⟩:=exists_areaDistance_bound (μ:=μ) hD hK hF
  have N {p q : OrbitPlane} (hp : p∈D) (hq : q∈D) := distance_finite_of_bound hB hp hq
  have symmetry (a b : OrbitPlane) : d a b=d b a := by
    unfold d finiteAreaDistance;rw [areaDistance_symm μ F D a b]
  have triangle (a b c : OrbitPlane) (ha : a∈D) (hb : b∈D) (hc : c∈D) :
      d a c≤d a b+d b c := by
    unfold d finiteAreaDistance
    have T:=ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨N ha hb,N hb hc⟩)
      (areaDistance_triangle μ F D a b c)
    rwa [ENNReal.toReal_add (N ha hb) (N hb hc)] at T
  let f:=fun x=>max (d p x-s) (d q x-(r-s))
  have cf:ContinuousOn f D := by
    have L:ContinuousOn (fun x=>d p x-s) D := (continuous_finiteAreaDistance (μ:=μ) hD hK hF hp).sub continuousOn_const
    have R:ContinuousOn (fun x=>d q x-(r-s)) D := (continuous_finiteAreaDistance (μ:=μ) hD hK hF hq).sub continuousOn_const
    exact L.sup R
  obtain ⟨x,hx,hmin⟩:=hK.exists_isMinOn ⟨p,hp⟩ cf
  have Fε (ε : ℝ) (he : 0<ε) : f x≤ε := by
    have r0:0≤r := ENNReal.toReal_nonneg
    have LT : areaDistance μ F D p q<ENNReal.ofReal (r+ε) := by
      calc _ = ENNReal.ofReal r := (ENNReal.ofReal_toReal (N hp hq)).symm
           _ < _ := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (lt_add_of_pos_right _ he)
    obtain ⟨⟨l,h⟩,hl⟩ := iInf_lt_iff.mp LT
    have ln:=h.finite hF
    have hrl : r≤l.toReal := ENNReal.toReal_mono ln (areaDistance_le h)
    obtain ⟨z,hz,g1,g2⟩ := h.split hF ((ENNReal.ofReal_le_iff_le_toReal ln).2 (hs'.trans hrl))
    have B1 : d p z≤s := by
      unfold d finiteAreaDistance
      simpa only [ENNReal.toReal_ofReal hs] using ENNReal.toReal_mono ENNReal.ofReal_ne_top (areaDistance_le g1)
    have B2 : d z q≤l.toReal-s := by
      have hsub:=ENNReal.toReal_sub_of_le ((ENNReal.ofReal_le_iff_le_toReal ln).2 (hs'.trans hrl)) ln
      have hfinite:=g2.finite hF
      have hL:=ENNReal.toReal_mono hfinite (areaDistance_le g2)
      simpa only [d,finiteAreaDistance,hsub,ENNReal.toReal_ofReal hs] using hL
    have B3 : l.toReal<r+ε := by
      simpa only [ENNReal.toReal_ofReal (by positivity : 0≤r+ε)] using
        (ENNReal.toReal_lt_toReal ln ENNReal.ofReal_ne_top).2 hl
    apply (hmin hz).trans
    unfold f
    rw [symmetry q z]
    exact max_le (by linarith) (by linarith)
  have h0:f x≤0 := by
    by_contra! neg
    exact (not_le_of_gt (half_lt_self neg)) (Fε _ (half_pos neg))
  have a:d p x≤s := by unfold f at h0; linarith only [(le_max_left (d p x-s) (d q x-(r-s))).trans h0]
  have b:d x q≤r-s := by
    unfold f at h0
    have v:=(le_max_right (d p x-s) (d q x-(r-s))).trans h0
    rw [symmetry q x] at v; linarith
  have T:r≤d p x+d x q := triangle p x q hp hx hq
  exact ⟨x,hx,by linarith,by linarith⟩

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
