/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicDivergenceCommutator

/-!
# Exact radial-square splitting of the normalized wave operator

The coefficient in the radial-radial slot is normalized to one. The
radial column gives the vector field X; subtracting X⊗X leaves the
true tangential divergence form. Its square completion has only
the scalar half-divergence potential. The weighted conjugation below
retains the exact derivative of the radial phase.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

def cylRadialColumn (J:MetricField) (z:E) : E := fun i=>J z i 1

def cylOuter (X:E→E) (z:E) : Matrix I I ℝ :=
  fun i j=>X z i*X z j

def cylTangentialPrincipal (J:MetricField) (z:E) : Matrix I I ℝ :=
  J z-cylOuter (cylRadialColumn J) z

def cylSquarePotential (μ:E→ℝ) (X:E→E) (z:E) : ℝ :=
  cylDirection X (cylHalfDiv μ X) z+(cylHalfDiv μ X z)^2

lemma cylTangentialPrincipal_radial_zero {J:MetricField} {z:E}
    (hJ:(J z).IsSymm) (h11:J z 1 1=1) (i:I) :
    cylTangentialPrincipal J z i 1=0 ∧ cylTangentialPrincipal J z 1 i=0 := by
  have h: J z 1 i=J z i 1:=congrFun (congrFun hJ i) 1
  simp [cylTangentialPrincipal,cylOuter,cylRadialColumn,h11,h]

lemma cylTangentialPrincipal_symm {J:MetricField} {z:E} (hs:(J z).IsSymm) :
    (cylTangentialPrincipal J z).IsSymm := by
  unfold cylTangentialPrincipal
  change (J z-cylOuter (cylRadialColumn J) z)ᵀ=_
  rw [Matrix.transpose_sub,hs]
  congr 1
  ext i j
  simp [cylOuter,mul_comm]

theorem cylDivergence_radialSquare {U:Set E} (hU:IsOpen U)
    {μ:E→ℝ} (hμ:ContDiffOn ℝ ∞ μ U) (hpos:∀ z∈U,0<μ z)
    {J:MetricField} (hJ:∀ i j,ContDiffOn ℝ ∞ (fun z=>J z i j) U)
    {u:E→ℝ} (hu:ContDiffOn ℝ ∞ u U) {z:E} (hz:z∈U) :
    let X:=cylRadialColumn J
    let K:=cylTangentialPrincipal J
    cylDivergenceOperator μ J u z =
      cylSkewDerivative μ X (cylSkewDerivative μ X u) z+
      cylDivergenceOperator μ K u z-cylSquarePotential μ X z*u z := by
  intro X K
  have hX (i:I) : ContDiffOn ℝ ∞ (fun z=>X z i) U:=hJ i 1
  have hK (i j:I) : ContDiffOn ℝ ∞ (fun z=>K z i j) U :=
    (hJ i j).sub ((hX i).mul (hX j))
  have hXu:=cylDirection_smooth hU hX hu
  have hq : ContDiffOn ℝ ∞ (cylHalfDiv μ X) U :=
    contDiffOn_const.mul (cylDiv_smooth hU hμ hpos hX)
  let A:=fun y=>cylDirection X u y • X y
  have hA (i:I) : ContDiffOn ℝ ∞ (fun y=>A y i) U:=hXu.mul (hX i)
  have hf : ∀ y∈U,cylFlux J u y=A y+cylFlux K u y := by
    intro y hy
    funext i
    simp only [A,K,cylTangentialPrincipal,cylOuter,cylFlux,cylDirection,Pi.add_apply,
      Pi.smul_apply,smul_eq_mul,Matrix.sub_apply,sub_mul,Finset.sum_sub_distrib,Finset.sum_mul]
    have he:(∑ j:I,X y j*D j u y*X y i) =
        ∑ j:I,X y i*X y j*D j u y :=
      Finset.sum_congr rfl fun _ _=>by ring
    rw [he]
    ring
  unfold cylDivergenceOperator
  rw [cylDiv_congr hU hf hz,cylDiv_add hU hA (cylFlux_smooth hU hK hu) hz]
  rw [cylDiv_smul hU hX hXu hz]
  unfold cylSkewDerivative cylSquarePotential
  rw [cylDirection_add hU hXu (hq.mul hu) hz,cylDirection_mul hU hq hu hz]
  change cylDirection X u z*cylDiv μ X z+
    cylDirection X (cylDirection X u) z+cylDiv μ (cylFlux K u) z=_
  unfold cylHalfDiv
  ring

lemma cylSkewDerivative_product {U:Set E} (hU:IsOpen U) {μ:E→ℝ}
    {X:E→E} {w u:E→ℝ}
    (hw:ContDiffOn ℝ ∞ w U) (hu:ContDiffOn ℝ ∞ u U) {z:E} (hz:z∈U) :
    cylSkewDerivative μ X (fun y=>w y*u y) z=
      w z*cylSkewDerivative μ X u z+cylDirection X w z*u z := by
  unfold cylSkewDerivative
  rw [cylDirection_mul hU hw hu hz]
  ring

theorem cylSkewSquare_conjugation {U:Set E} (hU:IsOpen U)
    {μ:E→ℝ} (hμ:ContDiffOn ℝ ∞ μ U) (hpos:∀ z∈U,0<μ z)
    {X:E→E} (hX:∀ i,ContDiffOn ℝ ∞ (fun z=>X z i) U)
    {w a u:E→ℝ} (hw:ContDiffOn ℝ ∞ w U) (ha:ContDiffOn ℝ ∞ a U)
    (hu:ContDiffOn ℝ ∞ u U)
    (hphase:∀ y∈U,cylDirection X w y= -a y*w y)
    {z:E} (hz:z∈U) :
    cylSkewDerivative μ X (cylSkewDerivative μ X (fun y=>w y*u y)) z=
      w z*(cylSkewDerivative μ X (cylSkewDerivative μ X u) z-
        2*a z*cylSkewDerivative μ X u z+
        (a z^2-cylDirection X a z)*u z) := by
  let Dm:=cylSkewDerivative μ X
  have hq : ContDiffOn ℝ ∞ (cylHalfDiv μ X) U :=
    contDiffOn_const.mul (cylDiv_smooth hU hμ hpos hX)
  have hDu : ContDiffOn ℝ ∞ (Dm u) U :=
    (cylDirection_smooth hU hX hu).add (hq.mul hu)
  have he:∀ y∈U,Dm (fun v=>w v*u v) y=w y*(Dm u y-a y*u y) := by
    intro y hy
    change cylSkewDerivative μ X (fun v=>w v*u v) y=_
    rw [cylSkewDerivative_product hU hw hu hy,hphase y hy]
    ring
  have hD (f g:E→ℝ) (heq:∀ y∈U,f y=g y) : Dm f z=Dm g z := by
    unfold Dm cylSkewDerivative cylDirection
    have hpartial (i:I) : D i f z=D i g z := by
      apply D_congr_nhds _ i
      filter_upwards [hU.mem_nhds hz] with y hy
      exact heq y hy
    simp only [hpartial,heq z hz]
  change Dm (Dm (fun y=>w y*u y)) z=_
  rw [hD _ _ he]
  have hprod := cylSkewDerivative_product (μ:=μ) (X:=X) hU hw (hDu.sub (ha.mul hu)) hz
  change Dm (fun y=>w y*(Dm u y-a y*u y)) z= _ at hprod
  rw [hprod,hphase z hz]
  have hsub : Dm (fun y=>Dm u y-a y*u y) z=
      Dm (Dm u) z-Dm (fun y=>a y*u y) z := by
    change cylDirection X (fun y=>Dm u y-a y*u y) z+
      cylHalfDiv μ X z*(Dm u z-a z*u z)=
      cylDirection X (Dm u) z+cylHalfDiv μ X z*Dm u z-
      (cylDirection X (fun y=>a y*u y) z+cylHalfDiv μ X z*(a z*u z))
    rw [cylDirection_sub hU hDu (ha.mul hu) hz]
    ring
  have hp := cylSkewDerivative_product (μ:=μ) (X:=X) hU ha hu hz
  change Dm (fun y=>a y*u y) z=_ at hp
  change w z*Dm (fun y=>Dm u y-a y*u y) z+(-a z*w z)*(Dm u z-a z*u z)=_
  rw [hsub,hp]
  ring

end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
