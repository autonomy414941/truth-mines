module

public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.FrameReduction
public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.MetricTubeKernel
public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.HorizonRoots
import Mathlib.Tactic

/-! # Vanishing of the two metric frame defects and both shifted curvatures

The rectangle carries genuine lapse, axial, twist and conformal potentials.
Their boosted connection and curvature solve the unshifted reduced vacuum
equations. No Dirac system or derivative restriction on the two defects
is an equation-of-motion hypothesis. The geometric boundary and proximity
assumptions remain explicit: this is not global black-hole classification. -/
@[expose] public section
noncomputable section
open Complex Filter Set
open scoped Topology
namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open Gauge FourCurrent

theorem curvature_tube {l M a rm rp rc x₀ x₁ y₀ y₁ N : ℝ}
    (hl : 0<l) (hm : 0≤rm) (mr : rm<rp) (cr : rp<rc) (ha : 0≤a)
    (rm0 : Radial.delta l M a rm=0) (rp0 : Radial.delta l M a rp=0) (rc0 : Radial.delta l M a rc=0)
    (xx : x₀<x₁) (yy : y₀<y₁) (hN : 0≤N) (b : OrbitFrame) (r u : ℝ×ℝ→ℝ)
    (domain : ∀p∈Ioo x₀ x₁ ×ˢ Ioo y₀ y₁, rp<r p ∧ r p<rc ∧ |u p|<1)
    (regular : ∀p∈Ioo x₀ x₁ ×ˢ Ioo y₀ y₁,
      let z:=equivRealProdCLM.symm p
      0<b.U z ∧ 0<b.V z ∧ b.Regular z ∧ b.Equations (3*l) z)
    (nearby : ∀p∈Ioo x₀ x₁ ×ˢ Ioo y₀ y₁,
      let z:=equivRealProdCLM.symm p; let n:=Real.sqrt (physicalEnergy l M a (r p) (u p))
      let ac:=chiralPair l M a (r p) (u p)
      |b.energy (3*l) z-n^2|≤4*(1/16384:ℝ)*n^2 ∧
      ‖b.L z-physicalL l M a (r p) (u p)‖≤(1/16384:ℝ)*n ∧
      ‖b.A z-ac.1‖≤(1/16384:ℝ)*n ∧ ‖b.C z-ac.2‖≤(1/16384:ℝ)*n ∧
      ‖b.B z-coulombConnection l M a (r p) (u p)‖≤(1/16384:ℝ)*n)
    (currentReg : ∀i, ContDiffOn ℝ 1 (flux (b.fields (3*l)).left (b.fields (3*l)).right i)
        (Ioo x₀ x₁ ×ˢ Ioo y₀ y₁))
    (edge : ∀p∈Ioo x₀ x₁ ×ˢ Ioo y₀ y₁,
      let z:=equivRealProdCLM.symm p; let t:=min (min (p.1-x₀) (x₁-p.1)) (min (p.2-y₀) (y₁-p.2))
      |b.weight z|≤N ∧ ‖b.P z‖≤N ∧ ‖b.Q z‖≤N ∧ ‖b.T z‖≤N*t ∧ ‖b.Udefect z‖≤N*t ∧
      t*‖b.A z‖≤N ∧ t*‖b.C z‖≤N) :
    ∀p∈Ioo x₀ x₁ ×ˢ Ioo y₀ y₁, let z:=equivRealProdCLM.symm p
      b.T z=0 ∧ b.Udefect z=0 ∧ b.Np z= -b.E z ∧ b.Nm z= -b.E z := by
  let Ω:=Ioo x₀ x₁ ×ˢ Ioo y₀ y₁
  obtain ⟨asq,mass,V⟩:=Radial.vieta_of_three_horizons mr cr rm0 rp0 rc0
  have jet (p) (i : p∈Ω) : Jet (b.fields (3*l)) (equivRealProdCLM.symm p) :=
    OrbitFrame.toJet (regular p i).2.2.1 (mul_pos (regular p i).1 (regular p i).2.1) (regular p i).2.2.2
  have van:=kerr_tube_kernel hl hm mr.le (hm.trans_lt mr) ha asq mass V xx yy hN
    (b.fields (3*l)) r u domain
    (fun p i=>Real.sqrt_pos.mpr (mul_pos (regular p i).1 (regular p i).2.1)) jet nearby currentReg edge
  have op : IsOpen Ω:=isOpen_Ioo.prod isOpen_Ioo
  intro p i
  let z:=equivRealProdCLM.symm p
  have n : ∀ᶠ q in 𝓝 z, equivRealProdCLM q∈Ω :=
    equivRealProdCLM.continuous.continuousAt (op.mem_nhds (by change equivRealProdCLM (equivRealProdCLM.symm p)∈Ω; rw [ContinuousLinearEquiv.apply_symm_apply]; exact i))
  have w : ∀ᶠ q in 𝓝 z, b.T q=0 ∧ b.Udefect q=0 := by
    filter_upwards [n] with q hq
    simpa only [ContinuousLinearEquiv.symm_apply_apply,OrbitFrame.fields] using van _ hq
  have e:=jet p i
  have pz := weyl_components_of_zero (g:=b.g z) (mp:=b.Mp z) (mm:=b.Mm z)
    (A:=b.A z) (C:=b.C z) (show b.g z≠0 by unfold OrbitFrame.g; exact_mod_cast (Real.exp_pos (2*b.a z)).ne')
    (w.mono fun _ hq=>hq.1) (w.mono fun _ hq=>hq.2) e.tp e.uq
  exact ⟨(van p i).1,(van p i).2,eq_neg_of_add_eq_zero_left pz.1,eq_neg_of_add_eq_zero_left pz.2⟩

end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
