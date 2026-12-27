module

public import TruthMines.Results.SubextremalKerrHorizonGluing.RotatingPoleProfile
public import TruthMines.Results.SubextremalKerrHorizonGluing.RotatingAxialDivergence
public import TruthMines.Results.SubextremalKerrHorizonGluing.KerrAngularCovariance

/-!
# The actual globally compatible spin-two rotation metric

One stereographic chart has the simple rotating shape, and the
opposite chart uses its fourth-order polynomial numerator. The two
descriptions agree by the true Jacobian transition. The tensor is
smooth and positive at both poles, including the exact zero of the
opposite-pole angular amplitude.
-/
@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Optics.Rotation

open TruthMines.BlackHoleUniqueness Correction

lemma reflectedShape_pull {p : Pt2} (hp : normSq2 p≠0) (Q χ : ℝ) :
    reflectedShape ((normSq2 p)^2*Q) Q χ p =
      (normSq2 p)^2•pullAngular p (regularShape ((normSq2 p)^2*Q) χ) := by
  have hj := (stereoJac2D_orthog hp).1
  let N := normSq2 p
  funext i
  fin_cases i <;>
    simp [reflectedShape,regularShape,pullAngular,quarticCos,quarticSin,Pi.smul_apply,smul_eq_mul,
      stereoJac2D11,stereoJac2D12,N] <;>
    field_simp [hp] <;> unfold normSq2 <;> ring

lemma pullAngular_inverse {p : Pt2} (hp : normSq2 p≠0) (v : Fin 3→ℝ) :
    pullAngular p (pullAngular (stereoTransition2 p) v)=v := by
  have hs : normSq2 (stereoTransition2 p)≠0 := by
    rw [normSq2_stereoTransition2 hp]; positivity
  have h₁ : stereoJac2D11 (stereoTransition2 p)=p.2^2-p.1^2 := by
    unfold stereoJac2D11
    rw [normSq2_stereoTransition2 hp]
    unfold stereoTransition2
    dsimp only
    field_simp [hp]
  have h₂ : stereoJac2D12 (stereoTransition2 p)= -2*p.1*p.2 := by
    unfold stereoJac2D12
    rw [normSq2_stereoTransition2 hp]
    unfold stereoTransition2
    dsimp only
    field_simp [hp]
  funext i
  fin_cases i <;> simp [pullAngular,h₁,h₂] <;>
    unfold stereoJac2D11 stereoJac2D12 <;> field_simp [hp] <;> unfold normSq2 <;> ring

def poleSine (source c : Bool) (V : ℝ→ℝ) (a : ℝ) (p : Pt2) :=
  (1+poleSign source*latitude c p)^2*V (latitude c p)*a

def polePolynomial (c : Bool) (V : ℝ→ℝ) (a : ℝ) (p : Pt2) :=
  roundAreaWeight2 p*V (latitude c p)*a

def poleShape (source c : Bool) (V : ℝ→ℝ) (a χ : ℝ) (p : Pt2) : Fin 3→ℝ :=
  if c=source then regularShape (poleSine source c V a p) χ
  else reflectedShape (poleSine source c V a p) (polePolynomial c V a p) χ p

def poleMetric (source c : Bool) (V : ℝ→ℝ) (a χ : ℝ) (p : Pt2) : Fin 3→ℝ :=
  roundAreaWeight2 p•poleShape source c V a χ p

lemma opposite_sine {source c : Bool} (hc : c≠source) (V : ℝ→ℝ) (a : ℝ) (p : Pt2) :
    poleSine source c V a p=(normSq2 p)^2*polePolynomial c V a p := by
  cases source <;> cases c <;> simp_all [poleSine,polePolynomial,roundAreaWeight2,latitude,stereoY,poleSign,normSq2] <;>
    field_simp [one_add_normSq2_ne_zero p] <;> ring

lemma poleShape_det (source c : Bool) (V : ℝ→ℝ) (a χ : ℝ) (p : Pt2) :
    angularDet (poleShape source c V a χ p)=1 := by
  by_cases hc : c=source
  · rw [poleShape,if_pos hc,regularShape_eq]
    exact shape_det _ _
  · rw [poleShape,if_neg hc,opposite_sine hc]
    exact reflectedShape_det _ _ _

lemma poleShape_pos (source c : Bool) (V : ℝ→ℝ) (a χ : ℝ) (p : Pt2) :
    0<poleShape source c V a χ p 0 := by
  by_cases hc : c=source
  · rw [poleShape,if_pos hc,regularShape_eq]
    exact shape_pos _ _
  · rw [poleShape,if_neg hc,opposite_sine hc]
    exact reflectedShape_pos _ _ _

lemma latitude_transition {c : Bool} {p : Pt2} (hp : normSq2 p≠0) :
    latitude (!c) (stereoTransition2 p)=latitude c p :=
  (SmoothSphereFn.sphereOmega 2).transition_bool c hp

lemma poleMetric_other {source c : Bool} (hc : c≠source) {p : Pt2} (hp : normSq2 p≠0)
    (V : ℝ→ℝ) (a χ : ℝ) :
    poleMetric source c V a χ p=
      pullAngular p (poleMetric source source V a χ (stereoTransition2 p)) := by
  have hcs : (!c)=source := by cases c <;> cases source <;> simp_all
  have hlat := latitude_transition (c:=c) hp
  rw [hcs] at hlat
  have hW : poleSine source source V a (stereoTransition2 p)=poleSine source c V a p := by
    unfold poleSine
    rw [hlat]
  have hQ : roundAreaWeight2 p*(normSq2 p)^2=roundAreaWeight2 (stereoTransition2 p) := by
    have h := (stereoJac2D_orthog hp).2
    change roundAreaWeight2 (stereoTransition2 p)*(1/(normSq2 p)^2)=roundAreaWeight2 p at h
    exact ((div_eq_iff (pow_ne_zero 2 hp)).mp (by simpa [div_eq_mul_inv] using h)).symm
  rw [poleMetric,poleShape,if_neg hc,opposite_sine hc,reflectedShape_pull hp,
    poleMetric,poleShape,if_pos rfl,pullAngular_smul,hW,opposite_sine hc,smul_smul,hQ]

theorem poleMetric_transition (source : Bool) (V : ℝ→ℝ) (a χ : ℝ)
    {p : Pt2} (hp : normSq2 p≠0) :
    poleMetric source true V a χ p=pullAngular p (poleMetric source false V a χ (stereoTransition2 p)) := by
  cases source
  · exact poleMetric_other (by decide : true≠false) hp V a χ
  · have hq : normSq2 (stereoTransition2 p)≠0 := by
      rw [normSq2_stereoTransition2 hp]; positivity
    rw [poleMetric_other (by decide : false≠true) hq V a χ,stereoTransition2_involutive hp,pullAngular_inverse hp]

theorem poleMetric_smooth (source c : Bool) {V : ℝ→ℝ} (hV : ContDiff ℝ smoothOrder V)
    {a χ : ℝ→ℝ} (ha : ContDiff ℝ smoothOrder a) (hχ : ContDiff ℝ smoothOrder χ) (i : Fin 3) :
    ContDiff ℝ smoothOrder (fun q : ℝ×Pt2=>poleMetric source c V (a q.1) (χ q.1) q.2 i) := by
  have hlat := (latitude_smooth c).comp (contDiff_snd : ContDiff ℝ smoothOrder (Prod.snd : ℝ×Pt2→Pt2))
  have hr := contDiff_roundAreaWeight2.comp (contDiff_snd : ContDiff ℝ smoothOrder (Prod.snd : ℝ×Pt2→Pt2))
  have hA := ha.comp (contDiff_fst : ContDiff ℝ smoothOrder (Prod.fst : ℝ×Pt2→ℝ))
  have hC := hχ.comp (contDiff_fst : ContDiff ℝ smoothOrder (Prod.fst : ℝ×Pt2→ℝ))
  have hs : ContDiff ℝ smoothOrder (fun q : ℝ×Pt2=>poleSine source c V (a q.1) q.2) := by
    unfold poleSine
    exact (((contDiff_const.add (contDiff_const.mul hlat)).pow 2).mul (hV.comp hlat)).mul hA
  have hq : ContDiff ℝ smoothOrder (fun q : ℝ×Pt2=>polePolynomial c V (a q.1) q.2) := by
    unfold polePolynomial
    exact (hr.mul (hV.comp hlat)).mul hA
  have hsqrt : ContDiff ℝ smoothOrder
      (fun q : ℝ×Pt2=>Real.sqrt (1+(poleSine source c V (a q.1) q.2)^2)) :=
    (contDiff_const.add (hs.pow 2)).sqrt (fun _=>by positivity)
  by_cases hc : c=source
  · fin_cases i <;> simp only [poleMetric,poleShape,if_pos hc,Pi.smul_apply,smul_eq_mul,regularShape]
    · exact hr.mul (hsqrt.add (hs.mul hC.cos))
    · exact hr.mul (hs.mul hC.sin)
    · exact hr.mul (hsqrt.sub (hs.mul hC.cos))
  · have hQc : ContDiff ℝ smoothOrder (fun q : ℝ×Pt2=>quarticCos q.2) := by
      unfold quarticCos; fun_prop
    have hQs : ContDiff ℝ smoothOrder (fun q : ℝ×Pt2=>quarticSin q.2) := by
      unfold quarticSin; fun_prop
    fin_cases i <;> simp only [poleMetric,poleShape,if_neg hc,Pi.smul_apply,smul_eq_mul,reflectedShape]
    · exact hr.mul (hsqrt.add (hq.mul ((hQc.mul hC.cos).add (hQs.mul hC.sin))))
    · exact hr.mul (hq.mul ((hQs.mul hC.cos).sub (hQc.mul hC.sin)))
    · exact hr.mul (hsqrt.sub (hq.mul ((hQc.mul hC.cos).add (hQs.mul hC.sin))))

end TruthMines.SubextremalKerrHorizonGluing.Optics.Rotation
