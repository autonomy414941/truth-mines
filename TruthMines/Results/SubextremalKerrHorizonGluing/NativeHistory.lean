module
public import TruthMines.Results.SubextremalKerrHorizonGluing.NativeStationarity
public import TruthMines.Results.SubextremalKerrHorizonGluing.GeneratorCompatibility
public import TruthMines.Results.SubextremalKerrHorizonGluing.AffineHistoryBase
public import TruthMines.Results.SubextremalKerrHorizonGluing.HistoryExpGauge

/-! The genuine native Killing-time pulse family with exact Kerr zero-control background. -/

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

lemma neckV_native (κ : ℝ) : neckV κ (Real.exp (19*κ))=killingTime κ := by
  funext t
  unfold neckV killingTime
  rw [←Real.exp_add];congr 1;ring

lemma killingTime_maps {κ : ℝ} (hκ : 0<κ) :
    MapsTo (killingTime κ) (Ioo (1/2:ℝ) (3/2)) (Ioo (-1) (killingTime κ (3/2))) := by
  intro t ht
  refine ⟨by unfold killingTime; linarith [Real.exp_pos (κ*(t-1))],?_⟩
  unfold killingTime
  exact Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left (sub_lt_sub_right ht.2 1) hκ)

def nativeHistory (x : State X s) (c : Bool) : DoubleNullJetData4 :=
  generatorJet (killingTime (unitKerrKappa b)) (E.affineHistory D C x c)

theorem nativeHistory_spec {k : ℕ} (hM : 0≤M₁) (ha₁ : |a₁|≤M₁) (hr₁ : kerrOuterHorizonRadius M₁ a₁<r₁)
    (hμ : 0<μ) (ha : ContDiff ℝ ∞ a) (ha0 : a 0=0) (hk : 3≤k) (hs : k+21≤s+1) :
    (∀ c,History (Collar.center c) (s+1) (fun x=>E.nativeHistory D C x c)) ∧
    ∀ᶠ x in 𝓝 0,(∀ c,Einstein (Collar.center c) k (E.nativeHistory D C x c)) ∧
      Correction.Compatible (1/2) (3/2) (E.nativeHistory D C x) := by
  have hA:=E.affineHistory_spec D C hM ha₁ hr₁ hμ ha ha0 hk hs
  let κ:=unitKerrKappa b
  have hκ : 0<κ:=unitKerrKappa_pos hb
  have hMap : MapsTo (neckV κ (Real.exp (19*κ))) (Ioo (1/2:ℝ) (3/2)) (Ioo (-1) (killingTime κ (3/2))) := by
    rw [neckV_native];exact killingTime_maps hκ
  refine ⟨?_,?_⟩
  · intro c
    have h := (hA.1 c).generatorExp (Q:=Collar.center c) (κ:=κ) (lam:=Real.exp (19*κ)) (v:=0) (by omega) rfl hκ (Real.exp_pos _) hMap
    simpa only [neckV_native,nativeHistory,κ] using h
  · filter_upwards [hA.2] with x hx
    refine ⟨fun c=>?_,?_⟩
    · have h := (hx.1 c).toEinstein.expGauge (Q:=Collar.center c) (κ:=κ) (lam:=Real.exp (19*κ)) (μ:=1) (v:=0)
        hk hκ (Real.exp_pos _) zero_lt_one hMap
      simpa only [neckV_native,gaugeJet,scaleUJet_one,nativeHistory,κ] using h
    · change Compatible (1/2) (3/2) (fun c=>generatorJet (killingTime κ) (E.affineHistory D C x c))
      exact hx.2.generator (killingTime_maps hκ)

theorem nativeHistory_base (hM : 0≤M₁) (ha₁ : |a₁|≤M₁) (hr₁ : kerrOuterHorizonRadius M₁ a₁<r₁)
    (hμ : 0<μ) (ha : ContDiff ℝ ∞ a) (ha0 : a 0=0) (hs : 24≤s+1) (c : Bool) :
    JetDataEqOnStage5_4 strip (E.nativeHistory D C 0 c) (unitKerrVacJet b hb c) := by
  let κ:=unitKerrKappa b
  let f:=killingTime κ
  let J:=unitKerrVacJet b hb c
  let A:=E.affineHistory D C 0 c
  have hκ : 0<κ:=unitKerrKappa_pos hb
  have hBase:=E.affineHistory_base D C hM ha₁ hr₁ hμ ha ha0 hs c
  change JetDataEqOnStage5_4 strip (generatorJet f A) J
  intro z hz
  let w:=generatorChange f z
  let p : Pt2:=angle z
  have hw : w∈cylH4 (affinePatch b c).lo (affinePatch b c).hi := killingTime_map b hb c hz
  have hCut : affineCut w=slicePt4 p := by ext i;fin_cases i <;> simp [affineCut,w,generatorChange,p,angle,slicePt4]
  have hProj : boost κ (z 1-1) (slicePt4 p)=projH4 z := by
    ext i;fin_cases i <;> simp [boost_apply,slicePt4,p,angle]
  have hS := unitKerr_shift_cut_full b hb c (p:=p) hz.2 (t:=z 1-1) (by simpa using hz.1)
  obtain ⟨s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14⟩:=hS
  rw [hProj,←hCut] at s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14
  obtain ⟨j0,j1,j2,j3,j4,j5,j6,j7,j8,j9,j10,j11,j12,j13,j14,_⟩:=
    ((unitKerrVacJet_compat b hb).1 c).1 z (strip_subset hz)
  rw [j0] at s0
  rw [j1] at s1
  rw [j2] at s2
  rw [j3] at s3
  rw [j4] at s4
  rw [j5] at s5
  rw [j6] at s6
  rw [j7] at s7
  rw [j8] at s8
  rw [j9] at s9
  rw [j10] at s10
  rw [j11] at s11
  rw [j12] at s12
  rw [j13] at s13
  rw [j14] at s14
  have hf : deriv f (z 1)=κ*f (z 1) := (hasDerivAt_killingTime κ (z 1)).deriv
  have hE : Real.exp ((2*κ)*(z 1-1))=(f (z 1))^2 := by
    unfold f killingTime
    rw [pow_two,←Real.exp_add];congr 1;ring
  have hsqrt : Real.sqrt (κ*f (z 1))/Real.sqrt κ=Real.exp ((κ/2)*(z 1-1)) := by
    rw [Real.sqrt_mul hκ.le,mul_comm, mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr hκ).ne']
    have hh : f (z 1)=(Real.exp ((κ/2)*(z 1-1)))^2 := by
      unfold f killingTime
      rw [pow_two,←Real.exp_add];congr 1;ring
    rw [hh,Real.sqrt_sq (Real.exp_pos _).le]
  obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,_⟩:=hBase w hw
  change (generatorJet f A).Ω₀ z=J.Ω₀ z ∧ _
  change A.Ω₀ w=J.Ω₀ (affineCut w)/Real.sqrt κ at e0
  change A.g22 w=J.g22 (affineCut w) at e1
  change A.g23 w=J.g23 (affineCut w) at e2
  change A.g33 w=J.g33 (affineCut w) at e3
  change A.b12 w=J.b12 (affineCut w)/κ at e4
  change A.b13 w=J.b13 (affineCut w)/κ at e5
  change A.k22 w=w 1*J.k22 (affineCut w) at e6
  change A.k23 w=w 1*J.k23 (affineCut w) at e7
  change A.k33 w=w 1*J.k33 (affineCut w) at e8
  change A.w1 w=w 1*J.w1 (affineCut w) at e9
  change A.b22 w=w 1*J.b22 (affineCut w)/κ at e10
  change A.b23 w=w 1*J.b23 (affineCut w)/κ at e11
  change A.h22 w=(w 1)^2*J.h22 (affineCut w) at e12
  change A.h23 w=(w 1)^2*J.h23 (affineCut w) at e13
  change A.h33 w=(w 1)^2*J.h33 (affineCut w) at e14
  have hw1 : w 1=f (z 1) := by simp [w,generatorChange]
  simp only [generatorJet,show generatorChange f z=w from rfl,hf,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,hw1]
  change _=J.Ω₀ z ∧ _
  change J.Ω₀ z=Real.exp ((κ/2)*(z 1-1))*J.Ω₀ (affineCut w) at s0
  have he0 : Real.sqrt (κ*f (z 1))*(J.Ω₀ (affineCut w)/Real.sqrt κ)=J.Ω₀ z := by
    rw [s0]
    calc
      _=(Real.sqrt (κ*f (z 1))/Real.sqrt κ)*J.Ω₀ (affineCut w) := by ring
      _=_ := by rw [hsqrt]
  change J.g22 z=Real.exp (0*(z 1-1))*J.g22 (affineCut w) at s1
  change J.g23 z=Real.exp (0*(z 1-1))*J.g23 (affineCut w) at s2
  change J.g33 z=Real.exp (0*(z 1-1))*J.g33 (affineCut w) at s3
  change J.b12 z=f (z 1)*J.b12 (affineCut w) at s4
  change J.b13 z=f (z 1)*J.b13 (affineCut w) at s5
  change J.k22 z=f (z 1)*J.k22 (affineCut w) at s6
  change J.k23 z=f (z 1)*J.k23 (affineCut w) at s7
  change J.k33 z=f (z 1)*J.k33 (affineCut w) at s8
  change J.w1 z=f (z 1)*J.w1 (affineCut w) at s9
  change J.b22 z=Real.exp (2*κ*(z 1-1))*J.b22 (affineCut w) at s10
  change J.b23 z=Real.exp (2*κ*(z 1-1))*J.b23 (affineCut w) at s11
  change J.h22 z=Real.exp (2*κ*(z 1-1))*J.h22 (affineCut w) at s12
  change J.h23 z=Real.exp (2*κ*(z 1-1))*J.h23 (affineCut w) at s13
  change J.h33 z=Real.exp (2*κ*(z 1-1))*J.h33 (affineCut w) at s14
  refine ⟨he0,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    (first | rw [s1] | rw [s2] | rw [s3] | rw [s4] | rw [s5] | rw [s6] | rw [s7] | rw [s8] | rw [s9] | rw [s10] | rw [s11] | rw [s12] | rw [s13] | rw [s14]) <;>
    try simp only [hE,zero_mul,Real.exp_zero,one_mul] <;>
    field_simp [hκ.ne']

end TruthMines.SubextremalKerrHorizonGluing.Correction.EntranceSetup
