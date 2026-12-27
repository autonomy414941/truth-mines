module
public import TruthMines.Results.SubextremalKerrHorizonGluing.FullRayFlow
public import TruthMines.Results.SubextremalKerrHorizonGluing.CentralGlobalCut

/-! Extract the precise central optical bill and normalized torsion difference from actual histories. -/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Optics.Polarization

open Superposition Collar Rotation Correction Pulse TruthMines.BlackHoleUniqueness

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

end TruthMines.SubextremalKerrHorizonGluing.Optics.Polarization
