module
public import TruthMines.Results.SubextremalKerrHorizonGluing.AffineIncomingCompatibility

/-! The entire true affine Kerr pulse history, solved from all nine propagated incoming fields. -/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Correction.EntranceSetup

open Superposition Collar OpticalFields Optics Polarization Rotation AreaJunction Pulse TruthMines.BlackHoleUniqueness

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {b : ℝ} {hb : |b|<1} {s : ℕ} {R : X→L[ℝ] Potentials (s+8)}
    {a : State X s→ℝ} {M₁ a₁ r₁ vK μ : ℝ}
variable (E : EntranceSetup (X:=X) b hb s R a M₁ a₁ r₁ vK)
variable (D : RayFields.Connectors E.native.rays E.tail (s+1) μ E.σ)
variable (C : CentralControl (E.leftHistory D) (E.rightHistory D) s E.σ)

def affineIncoming (c : Bool) : IncomingCut (State X s) :=
  IncomingCut.affineFrom (fun x=>E.fullHistory D C x c) a (unitKerrKappa b) 20

def affineHistory (x : State X s) (c : Bool) : DoubleNullJetData4 :=
  Collar.flow (affinePatch b c) (a x)
    ((E.affineIncoming D C c).initial (affineOptical b hb s R c).Ω
      ((affineOptical b hb s R c).G 0) ((affineOptical b hb s R c).G 1) ((affineOptical b hb s R c).G 2) x)

theorem affineIncoming_rep {k : ℕ} (hM : 0≤M₁) (ha₁ : |a₁|≤M₁) (hr₁ : kerrOuterHorizonRadius M₁ a₁<r₁)
    (hμ : 0<μ) (ha : ContDiff ℝ ∞ a) (ha0 : a 0=0) (hk : 3≤k) (hs : k+21≤s+1) (c : Bool) :
    (E.affineIncoming D C c).Represented c (s+1) := by
  have hF : History (⟨c,-4-D.δL/2,21⟩:Patch) (s+1) (fun x=>E.fullHistory D C x c) :=
    (E.fullHistory_spec D C hM ha₁ hr₁ hμ ha ha0 hk hs).1 c
  have ht : (20:ℝ)∈Ioo (-4-D.δL/2) 21 := ⟨by linarith [D.δLpos],by norm_num⟩
  exact IncomingCut.affineFrom_rep (X:=State X s) (P:=⟨c,-4-D.δL/2,21⟩) (s:=s+1)
    (J:=fun x=>E.fullHistory D C x c) (a:=a) (κ:=unitKerrKappa b) (t:=20) hF (by omega) ha ht

theorem affineIncoming_metric {k : ℕ} (hM : 0≤M₁) (ha₁ : |a₁|≤M₁) (hr₁ : kerrOuterHorizonRadius M₁ a₁<r₁)
    (hμ : 0<μ) (ha : ContDiff ℝ ∞ a) (ha0 : a 0=0) (hk : 3≤k) (hs : k+21≤s+1) :
    ∀ᶠ x in 𝓝 0,∀ c,∀ z∈(affinePatch b c).face,z 1=a x→
        (affineOptical b hb s R c).G 0 x z=(E.fullHistory D C x c).g22 (initSlice4 20 z) ∧
        (affineOptical b hb s R c).G 1 x z=(E.fullHistory D C x c).g23 (initSlice4 20 z) ∧
        (affineOptical b hb s R c).G 2 x z=(E.fullHistory D C x c).g33 (initSlice4 20 z) := by
  have hF := E.fullHistory_spec D C hM ha₁ hr₁ hμ ha ha0 hk hs
  have hP := E.fullOptical_pair D C hM ha₁ hr₁ ha ha0 hk hs
  filter_upwards [hF.2,E.neck_optical_same D C ha ha0] with x hx hN c z hz h1
  let w:=initSlice4 20 z
  have hw : w∈cylH4 (39/2) 21 := ⟨by norm_num [w,initSlice4_eq_mkVec4],
    by simpa [w,initSlice4_eq_mkVec4] using hz.1.2⟩
  have hMap : generatorChange (neckV (unitKerrKappa b) (a x)) w=z := by
    ext i;fin_cases i <;> simp [w,generatorChange,neckV,initSlice4_eq_mkVec4,h1,hz.2]
  have hO := (hN c w hw).2.1
  rw [hMap] at hO
  have hS := (hx.1 c).optical_same (hP.geo c) w
  exact ⟨(hO 0).symm.trans (congrFun hS.2 0).symm,
    (hO 1).symm.trans (congrFun hS.2 1).symm,(hO 2).symm.trans (congrFun hS.2 2).symm⟩

theorem affineIncoming_compatible {k : ℕ} (hM : 0≤M₁) (ha₁ : |a₁|≤M₁) (hr₁ : kerrOuterHorizonRadius M₁ a₁<r₁)
    (hμ : 0<μ) (ha : ContDiff ℝ ∞ a) (ha0 : a 0=0) (hk : 3≤k) (hs : k+21≤s+1) :
    ∀ᶠ x in 𝓝 0,IncomingCompatible (-1) (killingTime (unitKerrKappa b) (3/2))
      (fun c=>(E.affineIncoming D C c).initial (affineOptical b hb s R c).Ω
        ((affineOptical b hb s R c).G 0) ((affineOptical b hb s R c).G 1) ((affineOptical b hb s R c).G 2) x) (a x) := by
  have hF := (E.fullHistory_spec D C hM ha₁ hr₁ hμ ha ha0 hk hs).2
  have ht : (20:ℝ)∈Ioo (-4-D.δL/2) 21 := ⟨by linarith [D.δLpos],by norm_num⟩
  filter_upwards [hF,E.affineIncoming_metric D C hM ha₁ hr₁ hμ ha ha0 hk hs] with x hx hG
  exact IncomingCut.affineFrom_compatible (X:=State X s) (J:=E.fullHistory D C) (r:=k) (t:=20)
    (κ:=unitKerrKappa b) (l:=-4-D.δL/2) (u:=21) (l':=-1) (u':=killingTime (unitKerrKappa b) (3/2))
    (x:=x) (a:=a) (F:=affineOptical b hb s R) (by omega) (fun c=>(hx.1 c).toEinstein) hx.2 ht hG

theorem affineHistory_spec {k : ℕ} (hM : 0≤M₁) (ha₁ : |a₁|≤M₁) (hr₁ : kerrOuterHorizonRadius M₁ a₁<r₁)
    (hμ : 0<μ) (ha : ContDiff ℝ ∞ a) (ha0 : a 0=0) (hk : 3≤k) (hs : k+21≤s+1) :
    (∀ c,History (affinePatch b c) (s+1) (fun x=>E.affineHistory D C x c)) ∧
    ∀ᶠ x in 𝓝 0,(∀ c,Realizes (affinePatch b c) k (a x)
      ((E.affineIncoming D C c).initial (affineOptical b hb s R c).Ω ((affineOptical b hb s R c).G 0)
        ((affineOptical b hb s R c).G 1) ((affineOptical b hb s R c).G 2) x) (E.affineHistory D C x c)) ∧
      Correction.Compatible (-1) (killingTime (unitKerrKappa b) (3/2)) (E.affineHistory D C x) :=
  (affineOptical_pair b hb s R).realize (C:=E.affineIncoming D C) (r:=k) (a:=a)
    (E.affineIncoming_rep D C hM ha₁ hr₁ hμ ha ha0 hk hs) hk hs ha (affineTailCut_mem b s a true ha0)
    (E.affineIncoming_compatible D C hM ha₁ hr₁ hμ ha ha0 hk hs)

theorem affine_backward_shift {k : ℕ} (hM : 0≤M₁) (ha₁ : |a₁|≤M₁) (hr₁ : kerrOuterHorizonRadius M₁ a₁<r₁)
    (hμ : 0<μ) (ha : ContDiff ℝ ∞ a) (ha0 : a 0=0) (hk : 3≤k) (hs : k+21≤s+1) :
    ∀ᶠ x in 𝓝 0,∀ c,∀ z∈cylH4 (affinePatch b c).lo (affinePatch b c).hi,
      (E.affineHistory D C x c).b12 z=(backwardAffine b hb s R x c).b12 z ∧
      (E.affineHistory D C x c).b13 z=(backwardAffine b hb s R x c).b13 z := by
  have hF := E.affineHistory_spec D C hM ha₁ hr₁ hμ ha ha0 hk hs
  have hB := backwardAffine_spec b hb s R hk hs
  have hP := affineOptical_pair b hb s R
  have hκ : 0<unitKerrKappa b := unitKerrKappa_pos hb
  filter_upwards [hF.2,hB.2,E.full_shift_at_neck D C hM ha₁ hr₁ hμ ha ha0 hk hs,
    ha.continuous.continuousAt.eventually (isOpen_Ioo.mem_nhds (affineTailCut_mem b s a true ha0))] with x hF' hB' hT ha'
  intro c
  exact (hF'.1 c).toEinstein.shift_unique (hB'.1 c).toEinstein hk ha'
    (fun z hz=>(((hF'.1 c).optical_same (hP.geo c) z).trans ((hB'.1 c).optical_same (hP.geo c) z).symm).jet_tuple)
    (by
      intro z hz h1
      obtain ⟨e0,e1,_⟩:=(hF'.1 c).start z hz h1
      obtain ⟨g0,g1⟩:=hT c (angle z) hz.1.2
      have hZ : rayPt (angle z) (a x)=z := by ext i;fin_cases i <;> simp [rayPt,angle,hz.2,h1]
      rw [hZ] at g0 g1
      have e0' : (E.affineHistory D C x c).b12 z=(unitKerrKappa b)⁻¹*(E.fullHistory D C x c).b12 (rayPt (angle z) 20) := e0
      have e1' : (E.affineHistory D C x c).b13 z=(unitKerrKappa b)⁻¹*(E.fullHistory D C x c).b13 (rayPt (angle z) 20) := e1
      rw [e0',e1',g0,g1,←mul_assoc,inv_mul_cancel₀ hκ.ne',one_mul,←mul_assoc,inv_mul_cancel₀ hκ.ne',one_mul]
      exact ⟨rfl,rfl⟩)

end TruthMines.SubextremalKerrHorizonGluing.Correction.EntranceSetup
