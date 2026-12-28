module

public import TruthMines.Results.SubextremalKerrHorizonGluing.PairedRayJoin
public import TruthMines.Results.SubextremalKerrHorizonGluing.QuietGeometry
public import TruthMines.Results.SubextremalKerrHorizonGluing.StereoJetInvolution
public import TruthMines.Results.SubextremalKerrHorizonGluing.TerminalTensor
public import TruthMines.Results.SubextremalKerrHorizonGluing.TorsionRep

/-!
# Realizing central controls as optical histories
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Optics.Polarization

open Superposition Collar Rotation Correction Pulse TruthMines.BlackHoleUniqueness

/-! ## Extract the precise central optical bill and normalized torsion difference from actual histories -/

section ActualControlData

theorem physicalTorsion_turn {lo hi : ℝ} {J : DoubleNullJetData4}
    (hA : (opticalBase J).Chart (cylH4 lo hi))
    (hc : JetDataEqOn4 (cylH4 lo hi) J (halfTurnJetData4 J))
    {R : Vec4→ℝ} {z : Vec4} (hz : z∈cylH4 lo hi) (hR : R (halfTurnPolar4 z)=R z) :
    physicalTorsion J R (halfTurnPolar4 z)= -physicalTorsion J R z := by
  have hΩ : EqOn (opticalBase J).Ω (fun w=>(opticalBase J).Ω (halfTurnPolar4 w)) (cylH4 lo hi) :=
    fun w hw=>(hc w hw).1
  have hmap : MapsTo halfTurnPolar4 (cylH4 lo hi) (cylH4 lo hi) := fun _ hw=>halfTurnPolar4_mem_cylH4.mpr hw
  have hcd : ContDiffOn ℝ 3 halfTurnPolar4 (cylH4 lo hi) := contDiff_halfTurnPolar4.contDiffOn
  have hX := hA.logD_pullback hA hmap hcd hΩ hz 2
  have hY := hA.logD_pullback hA hmap hcd hΩ hz 3
  rw [jacobianMat4_halfTurnPolar4] at hX hY
  simp [Fin.sum_univ_four] at hX hY
  obtain ⟨e0,e1,e2,e3,e4,e5,_⟩:=hc z hz
  simp only [halfTurnJetData4] at e0 e1 e2 e3 e4 e5
  have hP : stage1P2 J z= -stage1P2 J (halfTurnPolar4 z) := by simp [stage1P2,e1,e2,e4,e5];ring
  have hQ : stage1P3 J z= -stage1P3 J (halfTurnPolar4 z) := by simp [stage1P3,e2,e3,e4,e5];ring
  apply Prod.ext
  · change (opticalBase J).torsion R 2 (stage1P2 J) (halfTurnPolar4 z)=
      -(opticalBase J).torsion R 2 (stage1P2 J) z
    rw [Base.torsion,Base.torsion,hR,hP,hX]
    simp only [opticalBase,e0]
    ring
  · change (opticalBase J).torsion R 3 (stage1P3 J) (halfTurnPolar4 z)=
      -(opticalBase J).torsion R 3 (stage1P3 J) z
    rw [Base.torsion,Base.torsion,hR,hQ,hY]
    simp only [opticalBase,e0]
    ring

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

def cutTorsion (J : X→Bool→DoubleNullJetData4) (a : X→ℝ) (c : Bool) (x : X) (p : Pt2) : Pt2 :=
  torsionPair (J x c) (rayPt p (a x))

def cutLogLapse (J : X→Bool→DoubleNullJetData4) (a : X→ℝ) (c : Bool) (x : X) (p : Pt2) : ℝ :=
  Real.log ((J x c).Ω₀ (rayPt p (a x)))

theorem cutTorsion_rep {J : X→Bool→DoubleNullJetData4} {l u : ℝ} {r k : ℕ}
    (hJ : ∀ c,History (⟨c,l,u⟩:Patch) (r+1) (fun x=>J x c)) (hk : 3≤k)
    (hE : ∀ᶠ x in 𝓝 0,∀ c,Einstein (⟨c,l,u⟩:Patch) k (J x c))
    {a : X→ℝ} (ha : ContDiff ℝ ∞ a) (ha0 : a 0∈Ioo l u) (c i : Bool) :
    CutRep c r (fun x p=>if i then (cutTorsion J a c x p).1 else (cutTorsion J a c x p).2) := by
  have hD : Rep (⟨c,l,u⟩:Patch) r (fun (_:X)=>density) :=
    Rep.scalar (a:=fun q:X×ℝ=>Real.exp q.2) (Real.contDiff_exp.comp contDiff_snd)
  exact (History.physicalTorsion_rep (hJ c) hk (hE.mono fun x hx=>hx c) hD i).cut ha ha0

theorem cutLogLapse_rep {J : X→Bool→DoubleNullJetData4} {l u : ℝ} {s : ℕ}
    (hJ : ∀ c,History (⟨c,l,u⟩:Patch) s (fun x=>J x c))
    {a : X→ℝ} (ha : ContDiff ℝ ∞ a) (ha0 : a 0∈Ioo l u) (c : Bool) :
    CutRep c s (cutLogLapse J a c) :=
  ((hJ c).coeff.lapse.log (hJ c).coeff.pos).cut ha ha0

theorem cutTorsion_stereo {J : X→Bool→DoubleNullJetData4} {l u : ℝ} {k : ℕ}
    (hk : 3≤k) {x : X} (hE : ∀ c,Einstein (⟨c,l,u⟩:Patch) k (J x c))
    (hJ : Correction.Compatible l u (J x)) {a : X→ℝ} (ha : a x∈Ioo l u)
    (c : Bool) {p : Pt2} (hp : 1/4<normSq2 p) (hq : normSq2 p<4) :
    cutTorsion J a c x p=covectorPull p (cutTorsion J a (!c) x (stereoTransition2 p)) := by
  let z:=rayPt p (a x)
  have hz : z∈annulusCylH4 l u (1/4) := ⟨rayPt_mem hq ha,by simpa [z,rayPt,normSq2] using hp⟩
  have h := physicalTorsion_stereo ((hE c).opticalChart hk) ((hE (!c)).opticalChart hk)
    (stereoCompatibility_both hJ.stereo c) (r:=density) (q:=density) hz (by simp [density,stereoTransition4])
  have hA : angle z=p := by ext <;> simp [z,rayPt,angle]
  rw [hA,show z=rayPt p (a x) from rfl,rayPt_stereo] at h
  exact h

theorem cutTorsion_odd {J : X→Bool→DoubleNullJetData4} {l u : ℝ} {k : ℕ}
    (hk : 3≤k) {x : X} (hE : ∀ c,Einstein (⟨c,l,u⟩:Patch) k (J x c))
    (hJ : Correction.Compatible l u (J x)) {a : X→ℝ} (ha : a x∈Ioo l u)
    (c : Bool) {p : Pt2} (hq : normSq2 p<4) :
    cutTorsion J a c x (halfTurn2 p)= -cutTorsion J a c x p := by
  have h := physicalTorsion_turn ((hE c).opticalChart hk) (hJ.turn c) (R:=density)
    (rayPt_mem hq ha) (by simp [density,halfTurnPolar4])
  rw [rayPt_turn] at h
  exact h

theorem cutLogLapse_stereo {J : X→Bool→DoubleNullJetData4} {l u : ℝ}
    {x : X} (hJ : Correction.Compatible l u (J x)) {a : X→ℝ} (ha : a x∈Ioo l u)
    (c : Bool) {p : Pt2} (hp : 1/4<normSq2 p) (hq : normSq2 p<4) :
    cutLogLapse J a c x p=cutLogLapse J a (!c) x (stereoTransition2 p) := by
  let z:=rayPt p (a x)
  have hz : z∈annulusCylH4 l u (1/4) := ⟨rayPt_mem hq ha,by simpa [z,rayPt,normSq2] using hp⟩
  have h := (stereoCompatibility_both hJ.stereo c z hz).1
  simp only [stereoPullbackJetData4] at h
  rw [show z=rayPt p (a x) from rfl,rayPt_stereo] at h
  exact congrArg Real.log h

theorem cutLogLapse_even {J : X→Bool→DoubleNullJetData4} {l u : ℝ}
    {x : X} (hJ : Correction.Compatible l u (J x)) {a : X→ℝ} (ha : a x∈Ioo l u)
    (c : Bool) {p : Pt2} (hq : normSq2 p<4) :
    cutLogLapse J a c x (halfTurn2 p)=cutLogLapse J a c x p := by
  have h := (hJ.turn c (rayPt p (a x)) (rayPt_mem hq ha)).1
  simp only [halfTurnJetData4,rayPt_turn] at h
  exact congrArg Real.log h.symm

end ActualControlData

/-! ## The exact central control theorem applied to the two true shift histories -/

section ControlFromHistories

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

def desiredTorsion (J K : X→Bool→DoubleNullJetData4) (c : Bool) (x : X) (p : Pt2) : Pt2 :=
  cutTorsion K (fun _=>14) c x p-cutTorsion J (fun _=>-1) c x p

def desiredBill (J K : X→Bool→DoubleNullJetData4) (c : Bool) (x : X) (p : Pt2) : ℝ :=
  cutLogLapse K (fun _=>14) c x p-cutLogLapse J (fun _=>-1) c x p-15/4

theorem exact_control_from_histories {J K : X→Bool→DoubleNullJetData4} {l u l' u' : ℝ} {r k : ℕ}
    (hJ : ∀ c,History (⟨c,l,u⟩:Patch) (r+1) (fun x=>J x c))
    (hK : ∀ c,History (⟨c,l',u'⟩:Patch) (r+1) (fun x=>K x c))
    (hk : 3≤k)
    (hJE : ∀ᶠ x in 𝓝 0,∀ c,Einstein (⟨c,l,u⟩:Patch) k (J x c))
    (hKE : ∀ᶠ x in 𝓝 0,∀ c,Einstein (⟨c,l',u'⟩:Patch) k (K x c))
    (hJC : ∀ᶠ x in 𝓝 0,Correction.Compatible l u (J x))
    (hKC : ∀ᶠ x in 𝓝 0,Correction.Compatible l' u' (K x))
    (h₀ : (-1:ℝ)∈Ioo l u) (h₁ : (14:ℝ)∈Ioo l' u') :
    ∃ (L M : ℝ) (P : WindowPack X (r+1) 14),0<L ∧
      (∀ i,(P.W i).EvenAmplitudes) ∧
      (∀ i,-1≤(P.W i).center-1/4 ∧ (P.W i).center+1/4≤14) ∧
      (∀ᶠ x in 𝓝 0,∀ b p,normSq2 p<4→P.opticalBill b x p=L+desiredBill J K b x p ∧ P.scalarPotential b x p=M) ∧
      ∀ (C : Bool→Data X), (∀ b,CutRep b (r+1) (C b))→(∀ b,CutLower b (C b))→
        (∀ᶠ x in 𝓝 0,∀ b p,normSq2 p≠0→C (!b) x (stereoTransition2 p)=C b x p)→
        ∀ᶠ x in 𝓝 0,∀ b p,normSq2 p<4→P.fullMoment (centerStart X) C b x (-1) 14 p=desiredTorsion J K b x p := by
  apply exact_central_control (desiredTorsion J K) (desiredBill J K)
  · intro b
    exact (cutTorsion_rep hK hk hKE contDiff_const h₁ b true).sub
      (cutTorsion_rep hJ hk hJE contDiff_const h₀ b true)
  · intro b
    exact (cutTorsion_rep hK hk hKE contDiff_const h₁ b false).sub
      (cutTorsion_rep hJ hk hJE contDiff_const h₀ b false)
  · intro b
    filter_upwards [hJE,hKE,hJC,hKC] with x h1 h2 h3 h4 p hp
    unfold desiredTorsion
    rw [cutTorsion_odd hk h1 h3 h₀ b hp,cutTorsion_odd hk h2 h4 h₁ b hp]
    simp [Prod.fst_sub,Prod.snd_sub]
    constructor <;> ring
  · filter_upwards [hJE,hKE,hJC,hKC] with x h1 h2 h3 h4 b p hp hq
    unfold desiredTorsion
    rw [cutTorsion_stereo hk h1 h3 h₀ b hq hp,cutTorsion_stereo hk h2 h4 h₁ b hq hp,covectorPull_sub]
  · intro b
    exact ((cutLogLapse_rep hK contDiff_const h₁ b).sub (cutLogLapse_rep hJ contDiff_const h₀ b)).sub (CutRep.const (15/4))
  · intro b
    filter_upwards [hJC,hKC] with x h1 h2 p hp
    unfold desiredBill
    rw [cutLogLapse_even h1 h₀ b hp,cutLogLapse_even h2 h₁ b hp]
  · filter_upwards [hJC,hKC] with x h1 h2 b p hp hq
    unfold desiredBill
    rw [←cutLogLapse_stereo h1 h₀ b hq hp,←cutLogLapse_stereo h2 h₁ b hq hp]

end ControlFromHistories

/-! ## The central window geometry and its exact optical endpoint values -/

section CentralRayPair

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {s n : ℕ}

namespace WindowPack

variable (P : WindowPack X s n)

def rays (C : Bool→Data X) (c : Bool) : RayFields X :=
  ⟨P.lapse (centerStart X) C c,fun _=>expRadius,fun i x z=>P.shape c x z i⟩

theorem rays_expanding {C : Bool→Data X} (hC : ∀ c,CutRep c s (C c))
    (hCp : ∀ c,CutLower c (C c)) (c : Bool) :
    (P.rays C c).Expanding (centerPatch c) s := by
  let T:=centerPatch c
  let F:=P.rays C c
  have hA : (-1:ℝ)∈Ioo T.lo T.hi := by norm_num [T,centerPatch]
  have hP : T.lo<T.hi := hA.1.trans hA.2
  have eφ : F.φ=quietRadius 1 := by
    funext x z
    change expRadius z=1*expRadius z
    rw [one_mul]
  have hφ : Rep T s F.φ := by rw [eφ]; exact quietRadius_rep (P:=T) (s:=s) (X:=X) 1
  have hφp : Lower T F.φ := by rw [eφ]; exact quietRadius_lower (P:=T) (X:=X) (σ:=1) zero_lt_one
  have hφv : Lower T (partialField 1 F.φ) := by
    rw [eφ]
    exact quietRadius_speed_lower (P:=T) (X:=X) (σ:=1) zero_lt_one
  have hS (i : Fin 3) : Rep T s (F.S i) := P.shape_rep T i
  have hSf (i : Fin 3) : Fixed (F.S i) := fun x z=>congrFun (P.shape_proj c x z) i
  have hD : ∀ᶠ x in 𝓝 0,∀ z∈T.face,area (F.S 0) (F.S 1) (F.S 2) x z=(roundWeight4 z)^2 :=
    Eventually.of_forall fun x z _=>P.shape_det c x z
  have hDp : Lower T (area (F.S 0) (F.S 1) (F.S 2)) :=
    (roundWeight_lower (X:=X) T).sq.congr (near_iff.mpr (hD.mono fun x hx z hz=>(hx z hz).symm))
  have hL : Lower T (F.S 0) := by
    apply (lower_div_of_rep hP (P.metricXX_lower T hP) hφ.squared hφp.sq).congr
    exact Eventually.of_forall fun q=>by
      change P.metricField c q.1 q.2 0/(expRadius q.2)^2=P.shape c q.1 q.2 0
      simp [metricField,←expRadius_sq,expRadius,ne_of_gt (Real.exp_pos _),mul_comm]
  refine ⟨P.lapse_rep T contDiff_const hA (hC c),hφ,hS 0,hS 1,hS 2,
    P.lapse_proj _ _ _,fun x z=>by simp [rays,expRadius],hSf 0,hSf 1,hSf 2,
    P.lapse_lower T contDiff_const hA (hCp c),hφp,hφv,hL,hDp,hD,?_⟩
  change ∀ᶠ x in 𝓝 0,∀ z∈T.face,ricci4 (jetDoubleNullMetric4
    (stage0JetData4 (P.lapse (fun _=>-1) C T.chart x)
      (fun w=>expRadius w^2*P.shape T.chart x w 0)
      (fun w=>expRadius w^2*P.shape T.chart x w 1)
      (fun w=>expRadius w^2*P.shape T.chart x w 2))) z 1 1=0
  simpa only [metricField,Pi.smul_apply,smul_eq_mul,←expRadius_sq] using
    P.ray T contDiff_const hA (hC c) (hCp c)

theorem rays_pair {C : Bool→Data X} (hC : ∀ c,CutRep c s (C c)) (hCp : ∀ c,CutLower c (C c))
    (hCS : ∀ᶠ x in 𝓝 0,∀ c p,normSq2 p≠0→C (!c) x (stereoTransition2 p)=C c x p)
    (hCE : ∀ᶠ x in 𝓝 0,∀ c p,normSq2 p<4→C c x (halfTurn2 p)=C c x p)
    (hW : ∀ i,(P.W i).EvenAmplitudes) :
    RayFields.Pair (P.rays C) (-2) 15 s := by
  refine ⟨P.rays_expanding hC hCp,?_,?_⟩
  · filter_upwards [hCS] with x hx c p hp h0 h1
    have he (t : ℝ) : angle (rayPt p t)=p := by ext <;> simp [rayPt,angle]
    refine ⟨fun t _=>?_,fun t _=>by simp [rays,expRadius,rayPt],fun t _=>?_⟩
    · have e:=P.lapse_stereo (centerStart X) C c x (z:=rayPt p t) (by simpa [he] using hp) (hx c)
      rw [rayPt_stereo] at e
      exact e.symm
    · have e:=P.shape_stereo c x (z:=rayPt p t) (by simpa [he] using hp)
      rw [he,rayPt_stereo] at e
      exact e
  · filter_upwards [hCE] with x hx c p hp
    refine ⟨fun t _=>?_,fun t _=>by simp [rays,expRadius,rayPt],fun t _=>?_⟩
    · unfold rays lapse rayIntegral
      simp only [angle,rayPt,mkVec4_one,mkVec4_two,mkVec4_three,Prod.mk.eta,hx c p hp]
      congr 2
      apply intervalIntegral.integral_congr
      intro u _
      have he:=P.expense_turn hW c x (rayPt p u)
      rw [rayPt_turn] at he
      exact he.symm
    · have e:=P.shape_turn hW c x (rayPt p t)
      rw [rayPt_turn] at e
      exact e.symm

lemma start_lapse (C : Bool→Data X) (c : Bool) (x : X) (p : Pt2) :
    P.lapse (centerStart X) C c x (rayPt p (-1))=C c x p := by
  simp [lapse,rayIntegral,centerStart,rayPt,angle]

lemma end_lapse (C : Bool→Data X) (c : Bool) (x : X) (p : Pt2)
    (hW : ∀ i,-1≤(P.W i).center-1/4 ∧ (P.W i).center+1/4≤14) :
    P.lapse (centerStart X) C c x (rayPt p 14)=C c x p*Real.exp (15/4+P.opticalBill c x p) := by
  unfold lapse rayIntegral centerStart
  simp only [rayPt,angle,mkVec4_one,mkVec4_two,mkVec4_three,Prod.mk.eta]
  rw [P.expense_integral c x p (fun i=>(hW i).1) (fun i=>(hW i).2)]
  norm_num

lemma quiet_shape (c : Bool) (x : X) {z : Vec4}
    (hW : ∀ i,-1≤(P.W i).center-1/4 ∧ (P.W i).center+1/4≤14)
    (hz : |z 1-(-1)|≤1/8 ∨ |z 1-14|≤1/8) :
    P.shape c x z=roundMetric (angle z) := by
  apply P.shape_round
  intro i
  rcases hz with h|h
  · have h' := abs_le.mp h
    have h0:= (hW i).1
    rw [abs_of_neg (by linarith)]
    linarith
  · have h' := abs_le.mp h
    have h0:=(hW i).2
    rw [abs_of_pos (by linarith)]
    linarith

end WindowPack

end CentralRayPair

/-! ## A central control whose physical endpoint lapses and shift difference agree exactly -/

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

structure CentralControl (J K : X→Bool→DoubleNullJetData4) (r : ℕ) (σ : ℝ) where
  L : ℝ
  positive : 0<L
  pack : WindowPack X (r+1) 14
  even : ∀ i,(pack.W i).EvenAmplitudes
  support : ∀ i,-1≤(pack.W i).center-1/4 ∧ (pack.W i).center+1/4≤14
  C : Bool→Data X
  represented : ∀ c,CutRep c (r+1) (C c)
  pos : ∀ c,CutLower c (C c)
  stereo : ∀ᶠ x in 𝓝 0,∀ c p,normSq2 p≠0→C (!c) x (stereoTransition2 p)=C c x p
  turn : ∀ᶠ x in 𝓝 0,∀ c p,normSq2 p<4→C c x (halfTurn2 p)=C c x p
  leftLapse : ∀ᶠ x in 𝓝 0,∀ c p,normSq2 p<4→
    σ*pack.lapse (centerStart X) C c x (rayPt p (-1))=Real.exp (-L)*(J x c).Ω₀ (rayPt p (-1))
  rightLapse : ∀ᶠ x in 𝓝 0,∀ c p,normSq2 p<4→
    σ*pack.lapse (centerStart X) C c x (rayPt p 14)=(K x c).Ω₀ (rayPt p 14)
  moment : ∀ᶠ x in 𝓝 0,∀ c p,normSq2 p<4→
    pack.fullMoment (centerStart X) C c x (-1) 14 p=desiredTorsion J K c x p

theorem exists_centralControl {J K : X→Bool→DoubleNullJetData4} {l u l' u' : ℝ} {r k : ℕ}
    (hJ : ∀ c,History (⟨c,l,u⟩:Patch) (r+1) (fun x=>J x c))
    (hK : ∀ c,History (⟨c,l',u'⟩:Patch) (r+1) (fun x=>K x c))
    (hk : 3≤k)
    (hJE : ∀ᶠ x in 𝓝 0,∀ c,Einstein (⟨c,l,u⟩:Patch) k (J x c))
    (hKE : ∀ᶠ x in 𝓝 0,∀ c,Einstein (⟨c,l',u'⟩:Patch) k (K x c))
    (hJC : ∀ᶠ x in 𝓝 0,Correction.Compatible l u (J x))
    (hKC : ∀ᶠ x in 𝓝 0,Correction.Compatible l' u' (K x))
    (h₀ : (-1:ℝ)∈Ioo l u) (h₁ : (14:ℝ)∈Ioo l' u') {σ : ℝ} (hσ : 0<σ) :
    Nonempty (CentralControl J K r σ) := by
  obtain ⟨L,M,P,hL,hW,hBound,hBill,hMoment⟩:=exact_control_from_histories hJ hK hk hJE hKE hJC hKC h₀ h₁
  let α:=Real.exp (-L)/σ
  have hα : 0<α := div_pos (Real.exp_pos _) hσ
  let A (c : Bool) (x : X) (p : Pt2) := α*(J x c).Ω₀ (rayPt p (-1))
  have hA (c : Bool) : CutRep c (r+1) (A c) :=
    ((hJ c).coeff.lapse.cut contDiff_const h₀).scale α
  have hAp (c : Bool) : CutLower c (A c) := by
    obtain ⟨d,hd,hE⟩:=(hJ c).coeff.pos.cut h₀
    exact ⟨α*d,mul_pos hα hd,hE.mono fun x hx p hp=>mul_le_mul_of_nonneg_left (hx p hp) hα.le⟩
  have hAS : ∀ᶠ x in 𝓝 0,∀ c p,normSq2 p<4→1/4<normSq2 p→A (!c) x (stereoTransition2 p)=A c x p := by
    filter_upwards [hJC] with x hx c p hp hq
    let z:=rayPt p (-1)
    have hz : z∈annulusCylH4 l u (1/4) := ⟨rayPt_mem hp h₀,by simpa [z,rayPt,normSq2] using hq⟩
    have he := (stereoCompatibility_both hx.stereo c z hz).1
    simp only [stereoPullbackJetData4] at he
    rw [show z=rayPt p (-1) from rfl,rayPt_stereo] at he
    exact congrArg (α*·) he.symm
  obtain ⟨C,hC,hEq,hCS⟩:=globalCutData A hA hAS
  have hCp (c : Bool) : CutLower c (C c) := by
    obtain ⟨d,hd,hE⟩:=hAp c
    refine ⟨d,hd,?_⟩
    filter_upwards [hEq,hE] with x hx hy p hp
    rw [hx c p hp]; exact hy p hp
  have hCE : ∀ᶠ x in 𝓝 0,∀ c p,normSq2 p<4→C c x (halfTurn2 p)=C c x p := by
    filter_upwards [hEq,hJC] with x hx hy c p hp
    have hp' : normSq2 (halfTurn2 p)<4 := by simpa [turned_norm] using hp
    rw [hx c p hp,hx c _ hp']
    have he := (hy.turn c (rayPt p (-1)) (rayPt_mem hp h₀)).1
    simp only [halfTurnJetData4,rayPt_turn] at he
    exact congrArg (α*·) he.symm
  have hCS' : ∀ᶠ x in 𝓝 (0:X),∀ c p,normSq2 p≠0→C (!c) x (stereoTransition2 p)=C c x p := Eventually.of_forall hCS
  refine ⟨⟨L,hL,P,hW,hBound,C,hC,hCp,hCS',hCE,?_,?_,hMoment C hC hCp hCS'⟩⟩
  · filter_upwards [hEq] with x hx c p hp
    rw [P.start_lapse,hx c p hp]
    unfold A α
    field_simp [hσ.ne']
  · filter_upwards [hEq,hBill,hJE,hKE] with x hx hy hF hG c p hp
    have hJp := (hF c).lapse _ (rayPt_mem hp h₀)
    have hKp := (hG c).lapse _ (rayPt_mem hp h₁)
    rw [P.end_lapse C c x p hBound,hx c p hp,(hy c p hp).1]
    unfold desiredBill cutLogLapse A α
    have he : (15/4:ℝ)+(L+(Real.log ((K x c).Ω₀ (rayPt p 14))-
        Real.log ((J x c).Ω₀ (rayPt p (-1)))-15/4))=
      L+Real.log ((K x c).Ω₀ (rayPt p 14))-Real.log ((J x c).Ω₀ (rayPt p (-1))) := by ring
    rw [he,Real.exp_sub,Real.exp_add,Real.exp_log hKp,Real.exp_log hJp,Real.exp_neg]
    field_simp [hσ.ne',hJp.ne',Real.exp_ne_zero L]

end TruthMines.SubextremalKerrHorizonGluing.Optics.Polarization
