module

public import TruthMines.Results.SubextremalKerrHorizonGluing.CentralRayPair

/-! A central control whose physical endpoint lapses and shift difference agree exactly. -/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Optics.Polarization

open Superposition Collar Rotation Correction Pulse TruthMines.BlackHoleUniqueness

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
