/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeGraphProjection
import all TruthMines.Results.KerrDeSitterUniqueness.NativeLapseTubeFactorization
import Mathlib.Tactic

/-! # The actual regular marginal-horizon graph

The common characteristic flow and its true inverse projection
produce a smooth graph v(y,t). Its actual polar derivative is
P by the contact identity; its time derivative is the regular
Hamiltonian. All endpoints and initial data are those of the
native reflected horizon. -/

@[expose] public noncomputable section
open Set Filter Function MeasureTheory
open scoped ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Optical

namespace TruthMines.Results.KerrDeSitterUniqueness.RawCircular

def marginalHamiltonian (S:Space)(x:ℝ)(C:OrbitPlane→ℝ)(q:GraphCharState):ℝ:=
  q.1*marginalGraphG S x C q.1 q.2.1 q.2.2.1 q.2.2.2

theorem marginalHamiltonian_smooth (S:Space)(x:ℝ){C:OrbitPlane→ℝ}(Cs:ContDiff ℝ ∞ C):
    ContDiff ℝ ∞ (marginalHamiltonian S x C):=
  contDiff_fst.mul (marginalGraphG_smooth S x Cs)

theorem marginalHamiltonian_reflect (S:Space)(x:ℝ){C:OrbitPlane→ℝ}
    (C0:∀y r:ℝ,C (-y,r)=C (y,r))(Cπ:∀y r:ℝ,C (2*Real.pi-y,r)=C (y,r))
    {a:ℝ}(ha:a=0∨a=Real.pi)(q:GraphCharState):
    marginalHamiltonian S x C (graphCharReflect a q)=marginalHamiltonian S x C q := by
  unfold marginalHamiltonian graphCharReflect
  dsimp only
  rcases ha with h|h
  · subst a
    rw [mul_zero,zero_sub,(marginalGraphG_reflectY S x C0 Cπ q.1 q.2.1 q.2.2.1 q.2.2.2).1]
  · subst a
    rw [(marginalGraphG_reflectY S x C0 Cπ q.1 q.2.1 q.2.2.1 q.2.2.2).2]

/-- Data obtained by the genuine characteristic construction. In
particular the inverse is the actual projection inverse on the
whole polar strip, and extends smoothly across its endpoints. -/
structure MarginalHorizonGraph (S:Space)(x:ℝ)(d:ℝ→ℝ) where
  C : OrbitPlane→ℝ
  C_smooth : ContDiff ℝ ∞ C
  C_eq : ∀ y r,marginalLapseFactor S x (y,r)=marginalKappa S x+r^2*C (y,r)
  C_reflect0 : ∀ y r,C (-y,r)=C (y,r)
  C_reflectπ : ∀ y r,C (2*Real.pi-y,r)=C (y,r)
  ε : ℝ
  δ : ℝ
  X : OrbitPlane→GraphCharState
  I : OrbitPlane→OrbitPlane
  family : GraphCharacteristicFamily (marginalHamiltonian S x C) d X ε
  δ_pos : 0<δ
  δ_le : δ≤ε
  d_smooth : ContDiff ℝ ∞ d
  d_pos : ∀ s,0<d s
  d_reflect : ∀ a s,a=0∨a=Real.pi→d (2*a-s)=d s
  project_pos : ∀z∈graphProjectionClosed δ,0<orbitD 0 (graphCharY X) z∧
    0<graphCharV X z ∧ |z.2*graphCharV X z|<S.μ*Real.pi
  edge : ∀ t∈Ioo (-δ) δ,graphCharY X (0,t)=0∧graphCharY X (Real.pi,t)=Real.pi
  inverse_left : ∀w∈graphProjectionDomain δ,I (graphProjection X w)=w
  inverse_regular : ∀w∈graphProjectionDomain δ,ContDiffAt ℝ ∞ I (graphProjection X w)
  inverse_polar : ∀z∈Icc 0 Real.pi×ˢIoo (-δ) δ,
    I z∈graphProjectionDomain δ∧graphProjection X (I z)=z

theorem exists_marginalHorizonGraph (S:Space){x:ℝ}(hx:x=0∨x=Real.pi)
    {d:ℝ→ℝ}(ds:ContDiff ℝ ∞ d)(dp:∀s,0<d s)
    (dr:∀a s,a=0∨a=Real.pi→d (2*a-s)=d s):
    Nonempty (MarginalHorizonGraph S x d) := by
  obtain ⟨C,Cs,Ce,C0,Cπ⟩:=exists_marginalLapseQuadratic S hx
  let H:=marginalHamiltonian S x C
  have Hs:ContDiff ℝ ∞ H:=marginalHamiltonian_smooth S x Cs
  obtain ⟨ε,X,F⟩:=exists_graphCharacteristicFamily Hs ds
  obtain ⟨δ,d0,dε,pp⟩:=F.shrink_projection dp (mul_pos S.μ_pos Real.pi_pos)
  have edge(t:ℝ)(ht:t∈Ioo (-δ) δ):graphCharY X (0,t)=0∧graphCharY X (Real.pi,t)=Real.pi:=by
    have ht':t∈Ioo (-ε) ε:=⟨(neg_le_neg dε).trans_lt ht.1,ht.2.trans_le dε⟩
    have a0:(0:ℝ)∈Icc (-1) (Real.pi+1):=⟨by norm_num,by linarith [Real.pi_pos]⟩
    have aπ:Real.pi∈Icc (-1) (Real.pi+1):=⟨by linarith [Real.pi_pos],by linarith⟩
    exact ⟨(F.reflected_endpoint Hs ds a0 (marginalHamiltonian_reflect S x C0 Cπ (Or.inl rfl))
      (fun r=>dr 0 r (Or.inl rfl)) ht').1,
      (F.reflected_endpoint Hs ds aπ (marginalHamiltonian_reflect S x C0 Cπ (Or.inr rfl))
      (fun r=>dr Real.pi r (Or.inr rfl)) ht').1⟩
  obtain ⟨I,Il,Ir,Ip⟩:=F.projection_inverse dε (fun z hz=>(pp z hz).1) edge
  exact ⟨⟨C,Cs,Ce,C0,Cπ,ε,δ,X,I,F,d0,dε,ds,dp,dr,pp,edge,Il,Ir,Ip⟩⟩

/-- The actual stable-horizon null field gives the above graph,
with exactly the optimized trial's zero Jacobi residual. -/
theorem exists_nativeMarginalHorizonGraph (S:Space){x:ℝ}(hx:minimumHorizon S x)
    {c:ℝ}(hc:0≤c)(hn:horizonGraphIndex S x (nativeAreaTrial S x c)≤0):
    Nonempty (MarginalHorizonGraph S x (nativeAreaTrial S x c))∧
      ∀y∈Icc 0 Real.pi,graphJacobiResidual S x (nativeAreaTrial S x c) y=0 := by
  have ds:=nativeAreaTrial_smooth S x hc
  have eq:=le_antisymm hn (horizonGraphIndex_nonneg S hx ds)
  have dp(y:ℝ):0<nativeAreaTrial S x c y:=by
    unfold nativeAreaTrial
    exact mul_pos (Real.exp_pos _) (Real.sqrt_pos.2 (StableAreaTest.shape_pos hc _))
  exact ⟨exists_marginalHorizonGraph S hx.1 ds dp
    (fun a s ha=>nativeAreaTrial_reflect S x c a s ha),graphJacobi_null_residual S hx ds eq⟩

namespace MarginalHorizonGraph

variable {S:Space}{x:ℝ}{d:ℝ→ℝ}(F:MarginalHorizonGraph S x d)

def value (z:OrbitPlane):ℝ:=graphCharV F.X (F.I z)

theorem source_sub {w:OrbitPlane}(hw:w∈graphProjectionDomain F.δ):
    w∈graphCharSource F.ε:=⟨⟨by linarith [hw.1.1],by linarith [hw.1.2]⟩,
      (neg_le_neg F.δ_le).trans_lt hw.2.1,hw.2.2.trans_le F.δ_le⟩

theorem source_proj_closed {w:OrbitPlane}(hw:w∈graphProjectionDomain F.δ):
    w∈graphProjectionClosed F.δ:=⟨Ioo_subset_Icc_self hw.1,hw.2⟩

theorem value_regular {z:OrbitPlane}(hz:z∈Icc 0 Real.pi×ˢIoo (-F.δ) F.δ):
    ContDiffAt ℝ ∞ F.value z:=by
  obtain ⟨hw,e⟩:=F.inverse_polar z hz
  have R:=F.inverse_regular _ hw
  rw [e] at R
  exact (F.family.regular _ (F.source_sub hw)).snd.snd.fst.comp z R

theorem value_initial {y:ℝ}(hy:y∈Icc 0 Real.pi):F.value (y,0)=d y:=by
  have h0:(0:ℝ)∈Ioo (-F.δ) F.δ:=⟨neg_lt_zero.mpr F.δ_pos,F.δ_pos⟩
  have w:(y,0)∈graphProjectionDomain F.δ:=⟨⟨by linarith [hy.1],by linarith [hy.2]⟩,h0⟩
  have e:graphProjection F.X (y,0)=(y,0):=by
    unfold graphProjection graphCharY
    rw [F.family.initial y (F.source_sub w).1]
    rfl
  have E:=F.inverse_left (y,0) w
  rw [e] at E
  unfold value graphCharV
  rw [E,F.family.initial y (F.source_sub w).1]
  rfl

theorem value_pos_small {z:OrbitPlane}(hz:z∈Icc 0 Real.pi×ˢIoo (-F.δ) F.δ):
    0<F.value z ∧ |z.2*F.value z|<S.μ*Real.pi:=by
  obtain ⟨hw,e⟩:=F.inverse_polar z hz
  have w2:=congrArg (fun q:OrbitPlane=>q.2) e
  change (F.I z).2=z.2 at w2
  have P:=F.project_pos _ (F.source_proj_closed hw)
  exact ⟨P.2.1,w2 ▸ P.2.2⟩

theorem value_jet {w:OrbitPlane}(hw:w∈graphProjectionDomain F.δ)
    (hy:graphCharY F.X w∈Icc 0 Real.pi):
    orbitD 0 F.value (graphProjection F.X w)=graphCharP F.X w∧
      orbitD 1 F.value (graphProjection F.X w)=marginalHamiltonian S x F.C (F.X w) := by
  let X:=F.X
  let Ψ:=graphProjection X
  let Y:=graphCharY X
  let V:=graphCharV X
  let P:=graphCharP X
  let z:=Ψ w
  let v:=F.value
  let H:=marginalHamiltonian S x F.C
  have ww:w∈graphCharSource F.ε:=F.source_sub hw
  have rr:=F.family.regular w ww
  have ψR:ContDiffAt ℝ ∞ Ψ w:=rr.snd.fst.prodMk contDiffAt_snd
  have vz:z∈Icc 0 Real.pi×ˢIoo (-F.δ) F.δ:=⟨hy,hw.2⟩
  have vR:ContDiffAt ℝ ∞ v z:=F.value_regular vz
  have Oo:IsOpen (graphProjectionDomain F.δ):=isOpen_Ioo.prod isOpen_Ioo
  have e:(fun a=>v (Ψ a))=ᶠ[𝓝 w] V:=
    (show ∀ᶠ a in 𝓝 w,a∈graphProjectionDomain F.δ from Oo.mem_nhds hw).mono
      (fun a ha=>congrArg (graphCharV X) (F.inverse_left a ha))
  have E(i:OrbitSlot):orbitD i V w=directional (planeD i Ψ w) v z:=by
    calc orbitD i V w = orbitD i (fun a=>v (Ψ a)) w :=by unfold orbitD;rw [e.fderiv_eq]
      _ = _ := tube_scalar_chain (vR.differentiableAt (by simp)) (ψR.differentiableAt (by simp)) i
  have d0:planeD 0 Ψ w=(orbitD 0 Y w,0):=by
    unfold planeD
    change (orbitD 0 Y w,orbitD 0 Prod.snd w)=_
    unfold orbitD;rw [fderiv_snd];rfl
  have d1:planeD 1 Ψ w=(orbitD 1 Y w,1):=by
    unfold planeD
    change (orbitD 1 Y w,orbitD 1 Prod.snd w)=_
    unfold orbitD;rw [fderiv_snd];rfl
  have C:=F.family.contact_zero (marginalHamiltonian_smooth S x F.C_smooth)
    (show w∈Ioo (-1) (Real.pi+1)×ˢIoo (-F.ε) F.ε from
      ⟨⟨by linarith [hw.1.1],by linarith [hw.1.2]⟩,ww.2⟩) F.d_smooth
  have ay:0<orbitD 0 Y w:=(F.project_pos w (F.source_proj_closed hw)).1
  have E0:=E 0
  rw [d0,directional_components] at E0
  dsimp only at E0
  have Cs:orbitD 0 V w=P w*orbitD 0 Y w:=sub_eq_zero.mp C
  have Ps:orbitD 0 v z=P w:=by
    apply mul_left_cancel₀ ay.ne'
    rw [Cs] at E0
    simp only [zero_mul,add_zero] at E0
    linear_combination -E0
  have E1:=E 1
  rw [d1,directional_components] at E1
  dsimp only at E1
  rw [Ps] at E1
  have R:=F.family.component_rates ww
  have y1:orbitD 1 Y w= -graphCharPPartial H (X w):=
    (orbitD_time_section (rr.snd.fst.differentiableAt (by simp))).unique R.1
  have v1:orbitD 1 V w=H (X w)-P w*graphCharPPartial H (X w):=
    (orbitD_time_section (rr.snd.snd.fst.differentiableAt (by simp))).unique R.2.1
  rw [y1,v1] at E1
  exact ⟨Ps,by linarith only [E1]⟩

/-- The genuine graph PDE in the polar coordinate, not merely the
characteristic ODE. -/
theorem value_pde {z:OrbitPlane}(hz:z∈Icc 0 Real.pi×ˢIoo (-F.δ) F.δ):
    orbitD 1 F.value z=z.2*marginalGraphG S x F.C z.2 z.1 (F.value z) (orbitD 0 F.value z):=by
  obtain ⟨hw,e⟩:=F.inverse_polar z hz
  have wY:graphCharY F.X (F.I z)=z.1:=congrArg (fun q:OrbitPlane=>q.1) e
  have wT:=congrArg (fun q:OrbitPlane=>q.2) e
  change (F.I z).2=z.2 at wT
  have R:=F.value_jet hw (wY.symm ▸ hz.1)
  rw [e] at R
  rw [R.2,R.1]
  unfold marginalHamiltonian value graphCharY graphCharV graphCharP at *
  rw [F.family.time_eq _ (F.source_sub hw),wT,wY]

end MarginalHorizonGraph
end TruthMines.Results.KerrDeSitterUniqueness.RawCircular
