module

public import TruthMines.Results.SubextremalKerrHorizonGluing.ParametricAlgebraicLapse
public import TruthMines.Results.SubextremalKerrHorizonGluing.AreaJunction

/-!
# Positive area junctions in smooth angular Sobolev families

The positive-slope junction is constructed in the actual smooth
parameter family of sphere fields: the endpoint values and collar
speeds may depend on angle and the external parameter. The scalar
time cutoffs and normalizing integral are common to all generators.
-/

@[expose] public section
noncomputable section

open Filter Set Topology MeasureTheory
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Collar

open Superposition AreaJunction TruthMines.BlackHoleUniqueness

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {P : Patch} {s : ℕ}
    {dL dR : Field X} {A B : Data X} {a b δ : ℝ}

def junctionCollar (a b δ : ℝ) (dL dR : Field X) : Field X :=
  fun x z=>leftCut a δ (z 1)*dL x z+rightCut b δ (z 1)*dR x z

def junctionSlope (a b δ : ℝ) (A B : Data X) (dL dR : Field X) : Data X :=
  fun x p=>(B x p-A x p-
    rayIntegral (fun _=>a) (junctionCollar a b δ dL dR) x (mkVec4 0 b p.1 p.2))/
    (∫ t in a..b,middleWeight (leftCut a δ) (rightCut b δ) t)

def junctionVelocity (a b δ : ℝ) (A B : Data X) (dL dR : Field X) : Field X :=
  fun x z=>junctionCollar a b δ dL dR x z+
    middleWeight (leftCut a δ) (rightCut b δ) (z 1)*junctionSlope a b δ A B dL dR x (angle z)

def junctionRadius (a b δ : ℝ) (A B : Data X) (dL dR : Field X) : Field X :=
  fun x z=>A x (angle z)+rayIntegral (fun _=>a) (junctionVelocity a b δ A B dL dR) x z

lemma junctionCollar_rep (hL : Rep P s dL) (hR : Rep P s dR) :
    Rep P s (junctionCollar a b δ dL dR) :=
  (((Rep.scalar (a:=fun q : X×ℝ=>leftCut a δ q.2) ((leftCut_smooth a δ).comp contDiff_snd)).mul hL).add
    ((Rep.scalar (a:=fun q : X×ℝ=>rightCut b δ q.2) ((rightCut_smooth b δ).comp contDiff_snd)).mul hR))

lemma junctionSlope_rep (ha : a∈Ioo P.lo P.hi) (hb : b∈Ioo P.lo P.hi)
    (hA : CutRep P.chart s A) (hB : CutRep P.chart s B)
    (hL : Rep P s dL) (hR : Rep P s dR) :
    CutRep P.chart s (junctionSlope a b δ A B dL dR) := by
  have hI := ((junctionCollar_rep (a:=a) (b:=b) (δ:=δ) hL hR).rayIntegral
    (a:=fun _=>a) contDiff_const ha).cut (a:=fun _=>b) contDiff_const hb
  apply ((hB.sub hA).sub hI).scale ((∫ t in a..b,middleWeight (leftCut a δ) (rightCut b δ) t)⁻¹) |>.congr
  intro x p
  unfold junctionSlope onCut
  ring

lemma junctionVelocity_rep (ha : a∈Ioo P.lo P.hi) (hb : b∈Ioo P.lo P.hi)
    (hA : CutRep P.chart s A) (hB : CutRep P.chart s B)
    (hL : Rep P s dL) (hR : Rep P s dR) :
    Rep P s (junctionVelocity a b δ A B dL dR) := by
  have hW : ContDiff ℝ ∞ (middleWeight (leftCut a δ) (rightCut b δ)) :=
    (contDiff_const.sub (leftCut_smooth a δ)).sub (rightCut_smooth b δ)
  exact (junctionCollar_rep hL hR).add
    ((Rep.scalar (a:=fun q : X×ℝ=>middleWeight (leftCut a δ) (rightCut b δ) q.2)
      (hW.comp contDiff_snd)).mul ((junctionSlope_rep ha hb hA hB hL hR).slab P rfl))

lemma junctionRadius_rep (ha : a∈Ioo P.lo P.hi) (hb : b∈Ioo P.lo P.hi)
    (hA : CutRep P.chart s A) (hB : CutRep P.chart s B)
    (hL : Rep P s dL) (hR : Rep P s dR) :
    Rep P s (junctionRadius a b δ A B dL dR) :=
  (hA.slab P rfl).add ((junctionVelocity_rep ha hb hA hB hL hR).rayIntegral contDiff_const ha)

lemma junctionRadius_fixed : Fixed (junctionRadius a b δ A B dL dR) :=
  fun x z=>by simp [junctionRadius,rayIntegral,angle]

lemma junction_model (x : X) (p : Pt2) (t : ℝ) :
    junctionRadius a b δ A B dL dR x (mkVec4 0 t p.1 p.2)=
      join a b (A x p) (B x p) (leftCut a δ) (rightCut b δ)
        (fun v=>dL x (mkVec4 0 v p.1 p.2)) (fun v=>dR x (mkVec4 0 v p.1 p.2)) t := by
  simp [junctionRadius,junctionVelocity,rayIntegral,junctionSlope,junctionCollar,
    AreaJunction.join,velocity,AreaJunction.slope,collarVelocity,angle]

lemma junction_left (x : X) (p : Pt2) :
    junctionRadius a b δ A B dL dR x (mkVec4 0 a p.1 p.2)=A x p := by
  simp [junctionRadius,rayIntegral,angle]

/-- The slope positivity is uniform in angle and nearby parameters.
A common cutoff width suffices whenever the endpoint area gap has
a positive uniform margin and the collar speeds are bounded. -/
theorem junction_slope_positive (ha : a∈Ioo P.lo P.hi) (hb : b∈Ioo P.lo P.hi) (hab : a<b)
    (hA : CutRep P.chart s A) (hB : CutRep P.chart s B)
    (hL : Rep P s dL) (hR : Rep P s dR)
    (hgap : CutLower P.chart (fun x p=>B x p-A x p))
    (hcL : ∀ᶠ x in 𝓝 0,∀ p,normSq2 p<4→Continuous (fun t=>dL x (mkVec4 0 t p.1 p.2)))
    (hcR : ∀ᶠ x in 𝓝 0,∀ p,normSq2 p<4→Continuous (fun t=>dR x (mkVec4 0 t p.1 p.2))) :
    ∃ δ>0,a+2*δ<b-2*δ ∧ CutLower P.chart (junctionSlope a b δ A B dL dR) := by
  obtain ⟨g,hg,hgap'⟩ := hgap
  obtain ⟨BL,hBL,hBL'⟩ := hL.uniform_abs (ha.1.trans ha.2)
  obtain ⟨BR,hBR,hBR'⟩ := hR.uniform_abs (ha.1.trans ha.2)
  let K := max BL BR
  have hK : 0<K := hBL.trans_le (le_max_left _ _)
  let δ := min ((b-a)/8) (g/(8*(K+1)))
  have hδ : 0<δ := lt_min (div_pos (sub_pos.mpr hab) (by norm_num)) (div_pos hg (by positivity))
  have hδ₁ : δ≤(b-a)/8 := min_le_left _ _
  have hδ₂ : δ≤g/(8*(K+1)) := min_le_right _ _
  have hsep : a+2*δ<b-2*δ := by linarith
  let Z := ∫ t in a..b,middleWeight (leftCut a δ) (rightCut b δ) t
  have hZ : 0<Z := cutMiddle_posIntegral hδ hsep
  refine ⟨δ,hδ,hsep,⟨g/(2*Z),div_pos hg (mul_pos (by norm_num) hZ),?_⟩⟩
  filter_upwards [hgap',hBL',hBR',hcL,hcR] with x hgapx hLx hRx hdL hdR p hp
  have hbound (t : ℝ) (ht : t∈Icc a b) : mkVec4 0 t p.1 p.2∈P.face :=
    ⟨⟨by simpa using ⟨ha.1.trans_le ht.1,ht.2.trans_lt hb.2⟩,by simpa [normSq2] using hp⟩,rfl⟩
  have hL' (t : ℝ) (ht : t∈Icc a b) : dL x (mkVec4 0 t p.1 p.2)≤K :=
    (le_abs_self _).trans ((hLx _ (hbound t ht)).trans (le_max_left _ _))
  have hR' (t : ℝ) (ht : t∈Icc a b) : dR x (mkVec4 0 t p.1 p.2)≤K :=
    (le_abs_self _).trans ((hRx _ (hbound t ht)).trans (le_max_right _ _))
  have hnum := cutCollar_integral_le hδ hK.le hsep.le (hdL p hp) (hdR p hp) hL' hR'
  have hδ₃ := (le_div_iff₀ (show 0<8*(K+1) by positivity)).mp hδ₂
  have hgap'' := hgapx p hp
  unfold junctionSlope
  change g/(2*Z)≤(B x p-A x p-rayIntegral (fun _=>a) (junctionCollar a b δ dL dR) x (mkVec4 0 b p.1 p.2))/Z
  rw [show g/(2*Z)=(g/2)/Z by ring]
  apply div_le_div_of_nonneg_right _ hZ.le
  simp only [rayIntegral,mkVec4_one,mkVec4_two,mkVec4_three,junctionCollar]
  change _≤B x p-A x p-(∫ t in a..b,collarVelocity (leftCut a δ) (rightCut b δ)
    (fun v=>dL x (mkVec4 0 v p.1 p.2)) (fun v=>dR x (mkVec4 0 v p.1 p.2)) t)
  nlinarith [mul_nonneg hδ.le hK.le]

theorem junction_velocity_lower (hδ : 0<δ) (hsep : a+2*δ≤b-2*δ)
    (hS : CutLower P.chart (junctionSlope a b δ A B dL dR))
    {d : ℝ} (hd : 0<d)
    (hL : ∀ᶠ x in 𝓝 0,∀ z∈P.face,0<leftCut a δ (z 1)→d≤dL x z)
    (hR : ∀ᶠ x in 𝓝 0,∀ z∈P.face,0<rightCut b δ (z 1)→d≤dR x z) :
    Lower P (junctionVelocity a b δ A B dL dR) := by
  obtain ⟨e,he,he'⟩ := hS
  let m := min d e
  have hm : 0<m := lt_min hd he
  refine ⟨m,hm,near_iff.mpr ?_⟩
  filter_upwards [hL,hR,he'] with x hL' hR' hE z hz
  let l := leftCut a δ (z 1)
  let r := rightCut b δ (z 1)
  let w := middleWeight (leftCut a δ) (rightCut b δ) (z 1)
  have hl : 0≤l := leftCut_nonneg _ _ _
  have hr : 0≤r := leftCut_nonneg _ _ _
  have hw : 0≤w := cutMiddle_nonneg hδ hsep
  have h₁ : l*m≤l*dL x z := by
    by_cases hp : 0<l
    · exact mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (hL' z hz hp)) hl
    · have heq : l=0 := le_antisymm (le_of_not_gt hp) hl
      rw [heq,zero_mul,zero_mul]
  have h₂ : r*m≤r*dR x z := by
    by_cases hp : 0<r
    · exact mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (hR' z hz hp)) hr
    · have heq : r=0 := le_antisymm (le_of_not_gt hp) hr
      rw [heq,zero_mul,zero_mul]
  have h₃ : w*m≤w*junctionSlope a b δ A B dL dR x (angle z) :=
    mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (hE (angle z) hz.1.2)) hw
  have ht : l+r+w=1 := by unfold l r w middleWeight; ring
  change m≤l*dL x z+r*dR x z+w*junctionSlope a b δ A B dL dR x (angle z)
  have htm : l*m+r*m+w*m=m := by calc
    _=(l+r+w)*m := by ring
    _=m := by rw [ht,one_mul]
  linarith

lemma junction_radius_time {x : X} {z : Vec4}
    (hd : DifferentiableAt ℝ (junctionRadius a b δ A B dL dR x) z)
    (hcL : Continuous (fun t=>dL x (mkVec4 0 t (z 2) (z 3))))
    (hcR : Continuous (fun t=>dR x (mkVec4 0 t (z 2) (z 3))))
    (hLf : Fixed dL) (hRf : Fixed dR) :
    pderiv4 1 (junctionRadius a b δ A B dL dR x) z=
      junctionVelocity a b δ A B dL dR x z := by
  apply pderiv4_eq_of_hasDerivAt hd
  have he : (fun t : ℝ=>junctionRadius a b δ A B dL dR x (z+t•basisVec4 1))=
      (fun t=>join a b (A x (angle z)) (B x (angle z)) (leftCut a δ) (rightCut b δ)
        (fun v=>dL x (mkVec4 0 v (z 2) (z 3))) (fun v=>dR x (mkVec4 0 v (z 2) (z 3))) (z 1+t)) := by
    funext t
    simp [junctionRadius,junctionVelocity,junctionSlope,junctionCollar,rayIntegral,angle,basisVec4_apply,
      AreaJunction.join,AreaJunction.slope,velocity,collarVelocity]
  rw [he]
  have hh := (join_derivative (a:=a) (b:=b) (A:=A x (angle z)) (B:=B x (angle z))
    (leftCut_smooth a δ).continuous (rightCut_smooth b δ).continuous hcL hcR (z 1+0)).comp 0
      ((hasDerivAt_id (0:ℝ)).const_add (z 1))
  have h₀ : dL x (mkVec4 0 (z 1) (z 2) (z 3))=dL x z := by rw [← projH4_eq_mkVec4,hLf]
  have h₁ : dR x (mkVec4 0 (z 1) (z 2) (z 3))=dR x z := by rw [← projH4_eq_mkVec4,hRf]
  simpa [velocity,collarVelocity,AreaJunction.slope,junctionVelocity,junctionCollar,junctionSlope,rayIntegral,
    angle,h₀,h₁,Function.comp_def] using hh

lemma junction_right (x : X) (p : Pt2) (hδ : 0<δ) (hsep : a+2*δ<b-2*δ)
    (hcL : Continuous (fun t=>dL x (mkVec4 0 t p.1 p.2)))
    (hcR : Continuous (fun t=>dR x (mkVec4 0 t p.1 p.2))) :
    junctionRadius a b δ A B dL dR x (mkVec4 0 b p.1 p.2)=B x p := by
  rw [junction_model]
  exact join_right (leftCut_smooth a δ).continuous (rightCut_smooth b δ).continuous hcL hcR
    (cutMiddle_posIntegral hδ hsep).ne'

end TruthMines.SubextremalKerrHorizonGluing.Collar
