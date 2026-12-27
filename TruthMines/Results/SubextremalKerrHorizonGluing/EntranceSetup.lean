module
public import TruthMines.Results.SubextremalKerrHorizonGluing.BackwardAffineBase
public import TruthMines.Results.SubextremalKerrHorizonGluing.AttachTail
public import TruthMines.Results.SubextremalKerrHorizonGluing.ShiftFromHistory
public import TruthMines.Results.SubextremalKerrHorizonGluing.NativeIncoming

/-! Actual optical geometry from the BL sphere to the moving affine Kerr cut. -/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Correction

open Superposition Collar OpticalFields Optics Polarization Rotation AreaJunction Pulse TruthMines.BlackHoleUniqueness

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable (b : ℝ) (hb : |b|<1) (s : ℕ) (R : X→L[ℝ] Potentials (s+8))
    (a : State X s→ℝ) (M₁ a₁ r₁ vK : ℝ)

structure EntranceSetup where
  native : NativeBL M₁ a₁ r₁ (-4) vK
  pack : WindowPack ℝ (s+1) 2
  ε : ℝ
  εpos : 0<ε
  even : ∀ i,(pack.W i).EvenAmplitudes
  support : ∀ i,(pack.W i).center=18 ∨ (pack.W i).center=19
  fixedTail : FixedTail pack b (unitKerrKappa b) ε (affineTailR b hb s R a) (affineTailP b hb s R a)
  σ : ℝ
  σpos : 0<σ
  μ₀ : ℝ
  μ₀pos : 0<μ₀
  connectors : ∀ μ>0, μ≤μ₀→Nonempty (RayFields.Connectors
    (native.rays (X:=State X s))
    (RayFields.tail pack b (unitKerrKappa b) ε (affineTailR b hb s R a) (affineTailP b hb s R a))
    (s+1) μ σ)

theorem exists_entranceSetup (hM : 0≤M₁) (ha₁ : |a₁|≤M₁)
    (hr₁ : kerrOuterHorizonRadius M₁ a₁<r₁) (ha : ContDiff ℝ ∞ a) (ha0 : a 0=0) :
    Nonempty (EntranceSetup b hb s R a M₁ a₁ r₁ vK) := by
  obtain ⟨B⟩ := exists_nativeBL hM ha₁ hr₁ (-4) vK
  obtain ⟨pack,ε,hε,he,hs,hTail⟩ := affineTail_exists b hb s R ha ha0
  obtain ⟨e,he',_,hF⟩ := B.exists_ray_pair (X:=State X s) (s:=s+1) hM ha₁ hr₁
  obtain ⟨f,hf,_,hG⟩ := RayFields.exists_tail_pair hTail (by omega)
    (affineTail_compatible b hb s R ha ha0) he (affineTail_even b hb s R ha ha0)
  obtain ⟨σ,hσ,μ₀,hμ₀,hD⟩ := RayFields.exists_connectors he' hf (by omega) hF hG
  exact ⟨⟨B,pack,ε,hε,he,hs,hTail,σ,hσ,μ₀,hμ₀,hD⟩⟩

namespace EntranceSetup

variable {b hb s R a M₁ a₁ r₁ vK}
variable (E : EntranceSetup (X:=X) b hb s R a M₁ a₁ r₁ vK)

def tail : Bool→RayFields (State X s) :=
  RayFields.tail E.pack b (unitKerrKappa b) E.ε (affineTailR b hb s R a) (affineTailP b hb s R a)

lemma tail_radius_fixed (c : Bool) : Fixed (E.tail c).φ :=
  fun x z=>by simp [tail,RayFields.tail,projectedTailRadius,projH4_idem]

lemma tail_shape_fixed (c : Bool) (i : Fin 3) : Fixed ((E.tail c).S i) :=
  fun x z=>by simp [tail,RayFields.tail,roundTailShape,sacAngular_proj]

theorem tail_pair (ha : ContDiff ℝ ∞ a) (ha0 : a 0=0) :
    OpticalFields.Pair (fun c=>OpticalFields.ofRay (E.tail c)) 17 21 (s+1) :=
  OpticalFields.tail_pair E.fixedTail (by omega)
    (affineTail_compatible b hb s R ha ha0) E.even (affineTail_even b hb s R ha ha0)

variable {μ : ℝ} (D : RayFields.Connectors E.native.rays E.tail (s+1) μ E.σ)

def rightIncoming (_E : EntranceSetup (X:=X) b hb s R a M₁ a₁ r₁ vK) (c : Bool) : IncomingCut (State X s) :=
  IncomingCut.shiftFromHistory (backwardAffine b hb s R) a (unitKerrKappa b) c

def rightHistory (x : State X s) (c : Bool) : DoubleNullJetData4 :=
  Collar.flow (⟨c,14-D.δR/2,21⟩:Patch) 20
    ((E.rightIncoming c).initial (D.rightOptical c).Ω
      ((D.rightOptical c).G 0) ((D.rightOptical c).G 1) ((D.rightOptical c).G 2) x)

theorem rightHistory_spec (ha : ContDiff ℝ ∞ a) (ha0 : a 0=0) {k : ℕ} (hk : 3≤k) (hs : k+21≤s+1) :
    (∀ c,History (⟨c,14-D.δR/2,21⟩:Patch) (s+1) (fun x=>E.rightHistory D x c)) ∧
    ∀ᶠ x in 𝓝 0,(∀ c,Realizes (⟨c,14-D.δR/2,21⟩:Patch) k 20
      ((E.rightIncoming c).initial (D.rightOptical c).Ω ((D.rightOptical c).G 0) ((D.rightOptical c).G 1)
        ((D.rightOptical c).G 2) x) (E.rightHistory D x c)) ∧
      Correction.Compatible (14-D.δR/2) 21 (E.rightHistory D x) := by
  have hB := backwardAffine_spec b hb s R hk hs
  have haA := affineTailCut_mem b s a true ha0
  have hRep : ∀ c,(E.rightIncoming c).Represented c (s+1) :=
    IncomingCut.shiftFromHistory_rep hB.1 (by omega) ha haA
  have hCompat : ∀ᶠ x in 𝓝 0,IncomingCompatible (14-D.δR/2) 21
      (fun c=>(E.rightIncoming c).initial (D.rightOptical c).Ω ((D.rightOptical c).G 0)
        ((D.rightOptical c).G 1) ((D.rightOptical c).G 2) x) 20 :=
    IncomingCut.shiftFromHistory_compat (X:=State X s) (J:=backwardAffine b hb s R)
      (a:=a) (μ:=unitKerrKappa b) (F:=D.rightOptical) (t:=fun _=>20) (hB.2.mono fun _ hx=>hx.2) ha haA
  exact (D.right_pair (E.tail_pair ha ha0) E.tail_radius_fixed E.tail_shape_fixed).realize
    hRep hk hs contDiff_const ⟨by linarith [D.δRpos],by norm_num⟩ hCompat

end EntranceSetup

end TruthMines.SubextremalKerrHorizonGluing.Correction
