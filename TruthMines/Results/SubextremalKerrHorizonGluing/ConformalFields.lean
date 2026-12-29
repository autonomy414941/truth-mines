module

public import TruthMines.Results.SubextremalKerrHorizonGluing.CollarExtension
public import TruthMines.Results.SubextremalKerrHorizonGluing.AngularShapeJunction
public import TruthMines.Results.SubextremalKerrHorizonGluing.JetUniqueness

/-!
# Joining the optical fields and separating their conformal part
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Collar

/-! ## Smoothly joining two exact overlapping vacuum optical seeds -/

section OpticalPasting

open Superposition Pulse Optics Rotation AreaJunction TruthMines.BlackHoleUniqueness
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {s : ℕ}

def upperClamp (a δ v : ℝ) := a+(v-a)*leftCut a δ v
def lowerClamp (a δ v : ℝ) := -upperClamp (-a) δ (-v)

lemma upperClamp_smooth (a δ : ℝ) : ContDiff ℝ ∞ (upperClamp a δ) :=
  contDiff_const.add ((contDiff_id.sub contDiff_const).mul (leftCut_smooth a δ))

lemma lowerClamp_smooth (a δ : ℝ) : ContDiff ℝ ∞ (lowerClamp a δ) :=
  (upperClamp_smooth (-a) δ).neg.comp contDiff_id.neg

lemma upperClamp_eq {a δ v : ℝ} (hδ : 0<δ) (h : v≤a+δ) : upperClamp a δ v=v := by
  rw [upperClamp,leftCut_one hδ h,mul_one]; ring

lemma lowerClamp_eq {a δ v : ℝ} (hδ : 0<δ) (h : a-δ≤v) : lowerClamp a δ v=v := by
  rw [lowerClamp,upperClamp_eq hδ (by linarith)]; ring

lemma upperClamp_range {a δ l u v : ℝ} (hδ : 0<δ) (hl : l<a) (hu : a+2*δ<u) (hv : l<v) :
    upperClamp a δ v∈Ioo l u := by
  by_cases h : v≤a+δ
  · rw [upperClamp_eq hδ h]
    exact ⟨hv,by linarith⟩
  · by_cases h' : a+2*δ≤v
    · rw [upperClamp,leftCut_zero hδ h',mul_zero,add_zero]
      exact ⟨hl,by linarith⟩
    · have h₀ := leftCut_nonneg a δ v
      have h₁ := leftCut_le_one a δ v
      unfold upperClamp
      have hV : 0≤v-a := by linarith
      have hB := mul_le_mul_of_nonneg_left h₁ hV
      exact ⟨by linarith [mul_nonneg hV h₀],by linarith⟩

lemma lowerClamp_range {a δ l u v : ℝ} (hδ : 0<δ) (hl : l<a-2*δ) (hu : a<u) (hv : v<u) :
    lowerClamp a δ v∈Ioo l u := by
  obtain ⟨h₁,h₂⟩ := upperClamp_range (a:=-a) (δ:=δ) (l:=-u) (u:=-l) (v:=-v)
    hδ (by linarith) (by linarith) (by linarith)
  exact ⟨by unfold lowerClamp; linarith,by unfold lowerClamp; linarith⟩

def pastedField (a δ : ℝ) (F G : Field X) : Field X :=
  blendAngular (leftCut a δ)
    (fun x z=>F x (generatorChange (upperClamp (a+2*δ) δ) z))
    (fun x z=>G x (generatorChange (lowerClamp a δ) z))

lemma pastedField_left {a δ : ℝ} (hδ : 0<δ) {F G : Field X} {x : X} {z : Vec4}
    (hz : z 1≤a+δ) : pastedField a δ F G x z=F x z := by
  unfold pastedField blendAngular
  rw [leftCut_one hδ hz]
  have he : generatorChange (upperClamp (a+2*δ) δ) z=z := by
    ext i; fin_cases i <;> simp [generatorChange,upperClamp_eq hδ (by linarith : z 1≤a+2*δ+δ)]
  simp only [he]
  ring

lemma pastedField_right {a δ : ℝ} (hδ : 0<δ) {F G : Field X} {x : X} {z : Vec4}
    (hz : a+2*δ≤z 1) : pastedField a δ F G x z=G x z := by
  unfold pastedField blendAngular
  rw [leftCut_zero hδ hz]
  have he : generatorChange (lowerClamp a δ) z=z := by
    ext i; fin_cases i <;> simp [generatorChange,lowerClamp_eq hδ (by linarith : a-δ≤z 1)]
  simp only [he]
  ring

lemma pastedField_middle {a δ : ℝ} (hδ : 0<δ) {F G : Field X} {x : X} {z : Vec4}
    (hz : a-δ≤z 1 ∧ z 1≤a+3*δ) (he : F x z=G x z) :
    pastedField a δ F G x z=F x z := by
  have e₀ : generatorChange (upperClamp (a+2*δ) δ) z=z := by
    ext i; fin_cases i <;> simp [generatorChange,upperClamp_eq hδ (by linarith [hz.2] : z 1≤a+2*δ+δ)]
  have e₁ : generatorChange (lowerClamp a δ) z=z := by
    ext i; fin_cases i <;> simp [generatorChange,lowerClamp_eq hδ hz.1]
  unfold pastedField blendAngular
  simp only [e₀,e₁,← he]
  ring

variable {P Q T : Patch} {a δ : ℝ} {F G : Field X}

lemma paste_upper_map (hδ : 0<δ) (hlo : P.lo=T.lo) (hl : P.lo<a+2*δ) (hh : a+4*δ<P.hi) :
    MapsTo (upperClamp (a+2*δ) δ) (Ioo T.lo T.hi) (Ioo P.lo P.hi) :=
  fun _ hv=>upperClamp_range hδ hl (by linarith) (hlo.symm ▸ hv.1)

lemma paste_lower_map (hδ : 0<δ) (hhi : Q.hi=T.hi) (hl : Q.lo<a-2*δ) (hh : a<Q.hi) :
    MapsTo (lowerClamp a δ) (Ioo T.lo T.hi) (Ioo Q.lo Q.hi) :=
  fun _ hv=>lowerClamp_range hδ hl hh (hhi.symm ▸ hv.2)

lemma pastedField_rep (hδ : 0<δ) (hp : P.chart=T.chart) (hq : Q.chart=T.chart)
    (hlo : P.lo=T.lo) (hhi : Q.hi=T.hi)
    (hl : P.lo<a+2*δ) (hh : a+4*δ<P.hi) (hl' : Q.lo<a-2*δ) (hh' : a<Q.hi)
    (hF : Rep P s F) (hG : Rep Q s G) :
    Rep T s (pastedField a δ F G) :=
  blendAngular_rep (leftCut_smooth a δ)
    (hF.timeCompose hp (upperClamp_smooth (a+2*δ) δ) (paste_upper_map hδ hlo hl hh))
    (hG.timeCompose hq (lowerClamp_smooth a δ) (paste_lower_map hδ hhi hl' hh'))

lemma pastedField_fixed (hF : Fixed F) (hG : Fixed G) : Fixed (pastedField a δ F G) := by
  apply blendAngular_fixed
  · intro x z
    change F x (generatorChange _ (projH4 z))=F x (generatorChange _ z)
    rw [generatorChange_proj,hF]
  · intro x z
    change G x (generatorChange _ (projH4 z))=G x (generatorChange _ z)
    rw [generatorChange_proj,hG]

end OpticalPasting

/-! ## Exact patching of the smooth optical vacuum characteristic data -/

section OpticalPiecePasting

open Superposition Pulse Optics AreaJunction TruthMines.BlackHoleUniqueness
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {P Q T : Patch} {s : ℕ} {Ω L M N Ω' L' M' N' : Field X} {a δ : ℝ}

structure OpticalPiece (P : Patch) (s : ℕ) (Ω L M N : Field X) : Prop where
  seed : Seed P s Ω L M N
  lapseFixed : Fixed Ω
  xxFixed : Fixed L
  xyFixed : Fixed M
  yyFixed : Fixed N
  ray : ∀ᶠ x in 𝓝 0,∀ z∈P.face,
    ricci4 (jetDoubleNullMetric4 (stage0JetData4 (Ω x) (L x) (M x) (N x))) z 1 1=0

lemma pastedField_agreement_left {F G : Field X} (hδ : 0<δ)
    (hl : P.lo=T.lo) (hLp : a+4*δ<P.hi) (hRq : Q.lo<a-2*δ) (hQhi : a+4*δ<Q.hi)
    {x : X} (h : ∀ z∈cylH4 Q.lo P.hi, z 1<Q.hi→z 1>P.lo→F x z=G x z) :
    EqOn (pastedField a δ F G x) (F x) (cylH4 T.lo (a+3*δ)) := by
  intro z hz
  by_cases htime : z 1≤a+δ
  · exact pastedField_left hδ htime
  · apply pastedField_middle hδ ⟨by linarith,hz.1.2.le⟩
    exact h z ⟨⟨by linarith,by linarith [hz.1.2]⟩,hz.2⟩
      (by linarith [hz.1.2]) (by simpa [hl] using hz.1.1)

lemma pastedField_agreement_right {F G : Field X} (hδ : 0<δ)
    (hh : Q.hi=T.hi) (hLp : a+4*δ<P.hi) (hRq : Q.lo<a-2*δ) (hPlo : P.lo<a-2*δ)
    {x : X} (h : ∀ z∈cylH4 Q.lo P.hi,z 1<Q.hi→z 1>P.lo→F x z=G x z) :
    EqOn (pastedField a δ F G x) (G x) (cylH4 (a-δ) T.hi) := by
  intro z hz
  by_cases htime : a+2*δ≤z 1
  · exact pastedField_right hδ htime
  · have he := h z ⟨⟨by linarith [hz.1.1],by linarith⟩,hz.2⟩
      (by simpa [hh] using hz.1.2) (by linarith [hz.1.1])
    exact (pastedField_middle hδ ⟨hz.1.1.le,by linarith⟩ he).trans he

theorem OpticalPiece.paste (hF : OpticalPiece P s Ω L M N) (hG : OpticalPiece Q s Ω' L' M' N')
    (hδ : 0<δ) (hpc : P.chart=T.chart) (hqc : Q.chart=T.chart)
    (hlo : P.lo=T.lo) (hhi : Q.hi=T.hi)
    (hPL : P.lo<a-2*δ) (hPH : a+4*δ<P.hi)
    (hQL : Q.lo<a-2*δ) (hQH : a+4*δ<Q.hi)
    (he : ∀ᶠ x in 𝓝 0,∀ z∈cylH4 Q.lo P.hi,z 1<Q.hi→z 1>P.lo→
      Ω x z=Ω' x z ∧ L x z=L' x z ∧ M x z=M' x z ∧ N x z=N' x z) :
    OpticalPiece T s (pastedField a δ Ω Ω') (pastedField a δ L L')
      (pastedField a δ M M') (pastedField a δ N N') := by
  have hm₁ := paste_upper_map (P:=P) (T:=T) hδ hlo (by linarith) hPH
  have hm₂ := paste_lower_map (Q:=Q) (T:=T) hδ hhi hQL (by linarith)
  have hχ (t : ℝ) : 0≤leftCut a δ t ∧ leftCut a δ t≤1 :=
    ⟨leftCut_nonneg _ _ _,leftCut_le_one _ _ _⟩
  have hrep {F G : Field X} (hF : Rep P s F) (hG : Rep Q s G) :
      Rep T s (pastedField a δ F G) :=
    pastedField_rep hδ hpc hqc hlo hhi (by linarith) hPH hQL (by linarith) hF hG
  have hlow {F G : Field X} (hF : Lower P F) (hG : Lower Q G) :
      Lower T (pastedField a δ F G) :=
    blendAngular_lower hχ (hF.timeCompose hm₁) (hG.timeCompose hm₂)
  have hdet : Lower T (area (pastedField a δ L L') (pastedField a δ M M') (pastedField a δ N N')) :=
    blendAngular_det_lower hχ (hF.seed.elliptic.timeCompose hm₁) (hG.seed.elliptic.timeCompose hm₂)
      (hF.seed.det.timeCompose hm₁) (hG.seed.det.timeCompose hm₂)
  have hseed : Seed T s (pastedField a δ Ω Ω') (pastedField a δ L L')
      (pastedField a δ M M') (pastedField a δ N N') :=
    ⟨Order.of_rep (hrep (hF.seed.lapse.rep s (by omega)) (hG.seed.lapse.rep s (by omega))) le_rfl (by omega),
      Order.of_rep (hrep (hF.seed.xx.rep s (by omega)) (hG.seed.xx.rep s (by omega))) le_rfl (by omega),
      Order.of_rep (hrep (hF.seed.xy.rep s (by omega)) (hG.seed.xy.rep s (by omega))) le_rfl (by omega),
      Order.of_rep (hrep (hF.seed.yy.rep s (by omega)) (hG.seed.yy.rep s (by omega))) le_rfl (by omega),
      hlow hF.seed.pos hG.seed.pos,hlow hF.seed.elliptic hG.seed.elliptic,hdet⟩
  refine ⟨hseed,pastedField_fixed hF.lapseFixed hG.lapseFixed,
    pastedField_fixed hF.xxFixed hG.xxFixed,pastedField_fixed hF.xyFixed hG.xyFixed,
    pastedField_fixed hF.yyFixed hG.yyFixed,?_⟩
  filter_upwards [he,hF.ray,hG.ray] with x hx hRayF hRayG z hz
  let A := stage0JetData4 (pastedField a δ Ω Ω' x) (pastedField a δ L L' x)
    (pastedField a δ M M' x) (pastedField a δ N N' x)
  let B := stage0JetData4 (Ω x) (L x) (M x) (N x)
  let C := stage0JetData4 (Ω' x) (L' x) (M' x) (N' x)
  have hLeft : JetDataEqOn4 (cylH4 T.lo (a+3*δ)) A B := by
    intro w hw
    exact ⟨pastedField_agreement_left hδ hlo hPH hQL hQH (fun z hz h₁ h₂=>(hx z hz h₁ h₂).1) hw,
      pastedField_agreement_left hδ hlo hPH hQL hQH (fun z hz h₁ h₂=>(hx z hz h₁ h₂).2.1) hw,
      pastedField_agreement_left hδ hlo hPH hQL hQH (fun z hz h₁ h₂=>(hx z hz h₁ h₂).2.2.1) hw,
      pastedField_agreement_left hδ hlo hPH hQL hQH (fun z hz h₁ h₂=>(hx z hz h₁ h₂).2.2.2) hw,
      rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have hRight : JetDataEqOn4 (cylH4 (a-δ) T.hi) A C := by
    intro w hw
    exact ⟨pastedField_agreement_right hδ hhi hPH hQL hPL (fun z hz h₁ h₂=>(hx z hz h₁ h₂).1) hw,
      pastedField_agreement_right hδ hhi hPH hQL hPL (fun z hz h₁ h₂=>(hx z hz h₁ h₂).2.1) hw,
      pastedField_agreement_right hδ hhi hPH hQL hPL (fun z hz h₁ h₂=>(hx z hz h₁ h₂).2.2.1) hw,
      pastedField_agreement_right hδ hhi hPH hQL hPL (fun z hz h₁ h₂=>(hx z hz h₁ h₂).2.2.2) hw,
      rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  change ricci4 (jetDoubleNullMetric4 A) z 1 1=0
  by_cases htime : z 1<a+3*δ
  · have hz' : z∈cylH4 T.lo (a+3*δ) := ⟨⟨hz.1.1.1,htime⟩,hz.1.2⟩
    have hEq := jetDoubleNullMetric4_eq_on_of_jetDataEqOn4 (fun _ hw=>projH4_mem_cylH4.mpr hw) hLeft
    rw [(ricci4_and_pderiv4_eq_on_open (isOpen_cylH4 _ _) hEq).1 z hz' 1 1]
    exact hRayF z ⟨⟨⟨by simpa [hlo] using hz.1.1.1,by linarith⟩,hz.1.2⟩,hz.2⟩
  · have hz' : z∈cylH4 (a-δ) T.hi := ⟨⟨by linarith,hz.1.1.2⟩,hz.1.2⟩
    have hEq := jetDoubleNullMetric4_eq_on_of_jetDataEqOn4 (fun _ hw=>projH4_mem_cylH4.mpr hw) hRight
    rw [(ricci4_and_pderiv4_eq_on_open (isOpen_cylH4 _ _) hEq).1 z hz' 1 1]
    exact hRayG z ⟨⟨⟨by linarith,by simpa [hhi] using hz.1.1.2⟩,hz.1.2⟩,hz.2⟩

end OpticalPiecePasting

/-! ## Round-density radius and shape of the actual optical metric -/

open Superposition Optics Polarization TruthMines.BlackHoleUniqueness
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {P : Patch} {s : ℕ}
    {Ω l m n f g : Field X}

lemma roundWeight_rep (P : Patch) : Rep (X:=X) P s (fun _=>roundWeight4) :=
  SphereWindow.coeff_rep P contDiff_roundAreaWeight2

lemma roundWeight_lower (P : Patch) : Lower (X:=X) P (fun _=>roundWeight4) :=
  ⟨4/25,by norm_num,near_iff.mpr (Eventually.of_forall fun _ z hz=>WindowPack.angular_weight_lower (angle z) hz.1.2)⟩

lemma lower_div_of_rep (hP : P.lo<P.hi) (hf : Lower P f) (hg : Rep P s g) (hgp : Lower P g) :
    Lower P (fun x z=>f x z/g x z) := by
  obtain ⟨a,ha,ha'⟩ := hf
  obtain ⟨B,hB,hB'⟩ := hg.uniform_abs hP
  have hB'' : ∀ᶠ q in P.near X,|g q.1 q.2|≤B := near_iff.mpr hB'
  refine ⟨a/B,div_pos ha hB,?_⟩
  filter_upwards [ha',hB'',hgp.pos] with q hq hBq hgq
  exact (div_le_div_of_nonneg_left ha.le hgq ((le_abs_self _).trans hBq)).trans
    (div_le_div_of_nonneg_right hq hgq.le)

def metricRadius (l m n : Field X) : Field X :=
  fun x=>metricConformalPhi (l x) (m x) (n x)

def metricShape (l m n F : Field X) : Field X :=
  fun x z=>F x z/(metricRadius l m n x z)^2

lemma metricRadius_rep (hP : P.lo<P.hi) (hl : Rep P s l) (hm : Rep P s m) (hn : Rep P s n)
    (hdet : Lower P (area l m n)) :
    Rep P s (metricRadius l m n) ∧ Lower P (metricRadius l m n) := by
  have hd : Rep P s (area l m n) := (hl.mul hn).sub hm.squared
  have hdet' := hdet
  obtain ⟨a,ha,he⟩ := hdet'
  have hs : Lower P (fun x z=>Real.sqrt (area l m n x z)) :=
    ⟨Real.sqrt a,Real.sqrt_pos.mpr ha,he.mono fun _ hq=>Real.sqrt_le_sqrt hq⟩
  have hw := roundWeight_rep (X:=X) (s:=s) P
  have hwp := roundWeight_lower (X:=X) P
  have hr := lower_div_of_rep hP hs hw hwp
  have hr' := hr
  obtain ⟨d,hdp,hd'⟩ := hr'
  exact ⟨(((hd.sqrt hdet).div hw hwp).sqrt hr),
    ⟨Real.sqrt d,Real.sqrt_pos.mpr hdp,hd'.mono fun q hq=>Real.sqrt_le_sqrt hq⟩⟩

lemma metricShape_rep (hP : P.lo<P.hi) (hl : Rep P s l) (hm : Rep P s m) (hn : Rep P s n)
    (hdet : Lower P (area l m n)) (hF : Rep P s f) :
    Rep P s (metricShape l m n f) :=
  hF.div (metricRadius_rep hP hl hm hn hdet).1.squared (metricRadius_rep hP hl hm hn hdet).2.sq

lemma metricRadius_fixed (hl : Fixed l) (hm : Fixed m) (hn : Fixed n) :
    Fixed (metricRadius l m n) := by
  intro x z
  simp [metricRadius,metricConformalPhi,hl x z,hm x z,hn x z]

lemma metricShape_fixed (hl : Fixed l) (hm : Fixed m) (hn : Fixed n) (hf : Fixed f) :
    Fixed (metricShape l m n f) := by
  intro x z
  simp [metricShape,hf x z,metricRadius_fixed hl hm hn x z]

lemma metricShape_reconstruct (x : X) (z : Vec4) (hdet : 0<area l m n x z) :
    (metricRadius l m n x z)^2*metricShape l m n f x z=f x z := by
  have hp : 0<metricRadius l m n x z := metricConformalPhi_pos hdet
  unfold metricShape
  field_simp [hp.ne']

lemma metricShape_det (x : X) (z : Vec4) (hdet : 0<area l m n x z) :
    area (metricShape l m n l) (metricShape l m n m) (metricShape l m n n) x z=(roundWeight4 z)^2 := by
  have hp : 0<metricRadius l m n x z := metricConformalPhi_pos hdet
  have he : (metricRadius l m n x z)^4=area l m n x z/(roundWeight4 z)^2 := by
    have hs := metricConformalPhi_sq (g22:=l x) (g23:=m x) (g33:=n x) (z:=z) hdet.le
    change (metricRadius l m n x z)^2=Real.sqrt (area l m n x z)/roundWeight4 z at hs
    rw [show (4:ℕ)=2*2 by decide,pow_mul,hs,div_pow,Real.sq_sqrt hdet.le]
  unfold area metricShape
  field_simp [hp.ne']
  have hw : roundWeight4 z≠0 := roundWeight4_ne_zero z
  field_simp [hw] at he
  simpa [area,mul_comm] using he.symm

lemma metricShape_lower (hP : P.lo<P.hi) (hl : Rep P s l) (hm : Rep P s m) (hn : Rep P s n)
    (hdet : Lower P (area l m n)) (hLp : Lower P l) :
    Lower P (metricShape l m n l) :=
  lower_div_of_rep hP hLp (metricRadius_rep hP hl hm hn hdet).1.squared
    (metricRadius_rep hP hl hm hn hdet).2.sq

lemma metricShape_det_lower (hdet : Lower P (area l m n)) :
    Lower P (area (metricShape l m n l) (metricShape l m n m) (metricShape l m n n)) := by
  apply (roundWeight_lower (X:=X) P).sq.congr
  filter_upwards [hdet.pos] with q hp
  exact (metricShape_det q.1 q.2 hp).symm

/-- Differentiation of a fixed round determinant along the generator. -/
lemma roundDet_time {L M N : Field X} (hL : Rep P s L) (hM : Rep P s M) (hN : Rep P s N)
    (hLf : Fixed L) (hMf : Fixed M) (hNf : Fixed N)
    (he : ∀ᶠ x in 𝓝 0,∀ z∈P.face,area L M N x z=(roundWeight4 z)^2) :
    ∀ᶠ x in 𝓝 0,∀ z∈P.face,
      N x z*pderiv4 1 (L x) z+L x z*pderiv4 1 (N x) z-2*M x z*pderiv4 1 (M x) z=0 := by
  filter_upwards [hL.smoothFixed (k:=1) (by omega) hLf,hM.smoothFixed (k:=1) (by omega) hMf,
    hN.smoothFixed (k:=1) (by omega) hNf,he] with x hLx hMx hNx hx z hz
  have hloc : area L M N x=ᶠ[𝓝 z] fun w=>(roundWeight4 w)^2 := by
    have hb : ∀ᶠ w in 𝓝 z,w∈cylH4 P.lo P.hi := (isOpen_cylH4 _ _).mem_nhds hz.1
    filter_upwards [hb] with w hw
    simpa only [area,hLf x w,hMf x w,hNf x w,roundWeight4_projH4] using hx (projH4 w) (Patch.project hw)
  have hL' := (hLx.contDiffAt ((isOpen_cylH4 _ _).mem_nhds hz.1)).differentiableAt one_ne_zero
  have hM' := (hMx.contDiffAt ((isOpen_cylH4 _ _).mem_nhds hz.1)).differentiableAt one_ne_zero
  have hN' := (hNx.contDiffAt ((isOpen_cylH4 _ _).mem_nhds hz.1)).differentiableAt one_ne_zero
  have h := pderiv4_eq_of_eventuallyEq hloc 1
  have hW : pderiv4 1 (fun w=>(roundWeight4 w)^2) z=0 :=
    by simpa only [pow_two,zero_mul,mul_zero,add_zero] using ((angular_weight z).mul (angular_weight z)).eq
  rw [hW] at h
  unfold area at h
  simp only [pow_two] at h
  rw [pderiv4_sub (hL'.fun_mul hN') (hM'.fun_mul hM'),pderiv4_mul hL' hN',pderiv4_mul hM' hM'] at h
  linear_combination h

end TruthMines.SubextremalKerrHorizonGluing.Collar
