module

public import TruthMines.Results.SubextremalKerrHorizonGluing.ControlFromHistories

/-! The central window geometry and its exact optical endpoint values. -/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Optics.Polarization

open Superposition Collar Rotation Correction Pulse TruthMines.BlackHoleUniqueness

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
    P.lapse_proj _ _ _,fun x z=>by simp [F,rays,expRadius],hSf 0,hSf 1,hSf 2,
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

end TruthMines.SubextremalKerrHorizonGluing.Optics.Polarization
