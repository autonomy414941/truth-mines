module
public import TruthMines.Results.SubextremalKerrHorizonGluing.NativeTerminalFit
public import TruthMines.Results.SubextremalKerrHorizonGluing.PhysicalGaugeAlgebra

/-! Normalize the exact terminal tensor to the canonical unit-mass Kerr cut. -/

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

def endNormal (b : ℝ) := Real.exp (-unitKerrKappa b/4)

lemma endNormal_pos (b : ℝ) : 0<endNormal b := Real.exp_pos _

def endHistory (x : State X s) (c : Bool) : DoubleNullJetData4 :=
  gaugeJet (endNormal b) (fun v=>v+1/4) (E.nativeHistory D C x c)

theorem endHistory_spec {r : ℕ} (hM : 0≤M₁) (ha₁ : |a₁|≤M₁) (hr₁ : kerrOuterHorizonRadius M₁ a₁<r₁)
    (hμ : 0<μ) (ha : ContDiff ℝ ∞ a) (ha0 : a 0=0) (hk : 3≤r) (hs : r+21≤s+1) :
    ∀ᶠ x in 𝓝 0,(∀ c,Einstein (⟨c,1/4,5/4⟩:Patch) r (E.endHistory D C x c)) ∧
      Compatible (1/4) (5/4) (E.endHistory D C x) := by
  filter_upwards [(E.nativeHistory_spec D C hM ha₁ hr₁ hμ ha ha0 hk hs).2] with x hx
  have hmap : MapsTo (fun v:ℝ=>v+1/4) (Ioo (1/4:ℝ) (5/4)) (Ioo (1/2:ℝ) (3/2)) := by
    intro v hv; exact ⟨by linarith [hv.1],by linarith [hv.2]⟩
  have hd : deriv (fun v:ℝ=>v+1/4)=fun _=>1:=funext fun v=>((hasDerivAt_id v).add_const _).deriv
  exact ⟨fun c=>(hx.1 c).smoothGauge hk (endNormal_pos b) (by fun_prop) (by rw [hd]; exact contDiff_const)
    (by rw [hd];intro v;norm_num) hmap,(hx.2.scaleU (endNormal b)).generator hmap⟩

lemma endNormal_sqrt (b : ℝ) : Real.sqrt (endNormal b)=Real.exp (-unitKerrKappa b/8) := by
  rw [endNormal,show Real.exp (-unitKerrKappa b/4)=(Real.exp (-unitKerrKappa b/8))^2 by
    rw [pow_two,←Real.exp_add];congr 1;ring,Real.sqrt_sq (Real.exp_pos _).le]

theorem endHistory_seed {x : State X s} (h : TerminalFit b hb (E.nativeHistory D C x)) (c : Bool)
    {z : Vec4} (hz : z∈cylH4 (7/8) (5/4)) :
    (E.endHistory D C x c).Ω₀ z=(unitKerrVacJet b hb c).Ω₀ z ∧
      (E.endHistory D C x c).g22 z=(unitKerrVacJet b hb c).g22 z ∧
      (E.endHistory D C x c).g23 z=(unitKerrVacJet b hb c).g23 z ∧
      (E.endHistory D C x c).g33 z=(unitKerrVacJet b hb c).g33 z := by
  let f (v : ℝ):=v+1/4
  let w:=generatorChange f z
  let J:=E.nativeHistory D C x c
  let A:=unitKerrVacJet b hb c
  have hw : w∈cylH4 (9/8) (3/2) := ⟨⟨by simp [w,f];linarith [hz.1.1],by simp [w,f];linarith [hz.1.2]⟩,
    by simpa [w,generatorChange] using hz.2⟩
  obtain ⟨e0,e1,e2,e3⟩:=h.seed c w hw
  have hd : deriv f (z 1)=1:=((hasDerivAt_id (z 1)).add_const _).deriv
  obtain ⟨g1,g2,g3⟩:=unitKerrVacJet_g_eq b hb c z
  obtain ⟨h1,h2,h3⟩:=unitKerrVacJet_g_eq b hb c w
  rw [show w 2=z 2 by simp [w,generatorChange],show w 3=z 3 by simp [w,generatorChange]] at h1 h2 h3
  refine ⟨?_,e1.trans (h1.trans g1.symm),e2.trans (h2.trans g2.symm),e3.trans (h3.trans g3.symm)⟩
  change Real.sqrt (deriv f (z 1))*(Real.sqrt (endNormal b)*J.Ω₀ w)=A.Ω₀ z
  rw [hd,e0,Real.sqrt_one,one_mul,endNormal_sqrt]
  unfold A
  rw [unitKerrVacJet_Ω₀_eq,unitKerrVacJet_Ω₀_eq]
  unfold kerrExpWeight
  rw [←Real.exp_add]
  congr 1
  simp only [w,generatorChange_one,f]
  ring

theorem endHistory_incoming {x : State X s} (h : TerminalFit b hb (E.nativeHistory D C x)) (c : Bool)
    {z : Vec4} (hz : (z 2)^2+(z 3)^2<4) (hz0 : z 0=0) (hz1 : z 1=1) :
    let J:=E.endHistory D C x c; let A:=unitKerrVacJet b hb c
    J.b12 z=A.b12 z ∧ J.b13 z=A.b13 z ∧ J.k22 z=A.k22 z ∧ J.k23 z=A.k23 z ∧ J.k33 z=A.k33 z ∧
    J.h22 z=A.h22 z+2*(J.w1 z-A.w1 z)*A.k22 z ∧
    J.h23 z=A.h23 z+2*(J.w1 z-A.w1 z)*A.k23 z ∧
    J.h33 z=A.h33 z+2*(J.w1 z-A.w1 z)*A.k33 z := by
  let f (v : ℝ):=v+1/4
  let w:=generatorChange f z
  let p:=angle z
  let J:=E.nativeHistory D C x c
  let A:=unitKerrVacJet b hb c
  let τ:=Real.exp (unitKerrKappa b*(1/4))
  let n:=endNormal b
  have hp : normSq2 p<4:=by simpa [p,angle,normSq2] using hz
  have hw : terminal p=w:=by ext i;fin_cases i<;>simp [terminal,p,angle,w,f,generatorChange,hz0,hz1]<;>norm_num
  have hZ : slicePt4 p=z:=by ext i;fin_cases i<;>simp [slicePt4,p,angle,hz0,hz1]
  have hW : boost (unitKerrKappa b) (1/4) (slicePt4 p)=w:=(right_cut _ _).trans hw
  have hS:=unitKerr_shift_cut_full b hb c hp (t:=1/4) (by norm_num)
  obtain ⟨_,_,_,_,b1,b2,k1,k2,k3,w1,_,_,h1,h2,h3⟩:=hS
  rw [hW,hZ] at b1 b2 k1 k2 k3 w1 h1 h2 h3
  have hn : n*τ=1 := by
    unfold n τ endNormal
    rw [←Real.exp_add,show -unitKerrKappa b/4+unitKerrKappa b*(1/4)=0 by ring,Real.exp_zero]
  have hτ : Real.exp (2*unitKerrKappa b*(1/4))=τ^2 := by
    unfold τ;rw [pow_two,←Real.exp_add];congr 1;ring
  change A.b12 w=τ*A.b12 z at b1
  change A.b13 w=τ*A.b13 z at b2
  change A.k22 w=τ*A.k22 z at k1
  change A.k23 w=τ*A.k23 z at k2
  change A.k33 w=τ*A.k33 z at k3
  change A.w1 w=τ*A.w1 z at w1
  rw [hτ] at h1 h2 h3
  change A.h22 w=τ^2*A.h22 z at h1
  change A.h23 w=τ^2*A.h23 z at h2
  change A.h33 w=τ^2*A.h33 z at h3
  obtain ⟨e1,e2⟩:=h.shift c p hp
  have f1:=h.first c p hp 0
  have f2:=h.first c p hp 1
  have f3:=h.first c p hp 2
  have g1:=h.second c p hp 0
  have g2:=h.second c p hp 1
  have g3:=h.second c p hp 2
  rw [hw] at e1 e2 f1 f2 f3 g1 g2 g3
  change J.b12 w=A.b12 w at e1
  change J.b13 w=A.b13 w at e2
  change J.k22 w=A.k22 w at f1
  change J.k23 w=A.k23 w at f2
  change J.k33 w=A.k33 w at f3
  change J.h22 w=A.h22 w+2*(J.w1 w-A.w1 w)*A.k22 w at g1
  change J.h23 w=A.h23 w+2*(J.w1 w-A.w1 w)*A.k23 w at g2
  change J.h33 w=A.h33 w+2*(J.w1 w-A.w1 w)*A.k33 w at g3
  have hd : deriv f (z 1)=1:=((hasDerivAt_id (z 1)).add_const _).deriv
  change (gaugeJet n f J).b12 z=A.b12 z ∧ (gaugeJet n f J).b13 z=A.b13 z ∧
    (gaugeJet n f J).k22 z=A.k22 z ∧ (gaugeJet n f J).k23 z=A.k23 z ∧ (gaugeJet n f J).k33 z=A.k33 z ∧
    (gaugeJet n f J).h22 z=A.h22 z+2*((gaugeJet n f J).w1 z-A.w1 z)*A.k22 z ∧
    (gaugeJet n f J).h23 z=A.h23 z+2*((gaugeJet n f J).w1 z-A.w1 z)*A.k23 z ∧
    (gaugeJet n f J).h33 z=A.h33 z+2*((gaugeJet n f J).w1 z-A.w1 z)*A.k33 z
  simp only [gaugeJet,generatorJet,scaleUJetData4,hd,show generatorChange f z=w from rfl,one_mul,e1,e2,f1,f2,f3,
    g1,g2,g3,b1,b2,k1,k2,k3,w1,h1,h2,h3,←mul_assoc,hn]
  have hτne : τ≠0 := (Real.exp_pos _).ne'
  have hn' : n=1/τ := (eq_div_iff hτne).mpr hn
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> try trivial
  all_goals rw [hn'] <;> field_simp [hτne] <;> ring

end TruthMines.SubextremalKerrHorizonGluing.Correction.EntranceSetup
