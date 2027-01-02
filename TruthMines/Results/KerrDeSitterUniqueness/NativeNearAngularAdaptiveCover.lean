/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeNearAngularQuarterInputs
public import TruthMines.Results.KerrDeSitterUniqueness.NativeModulusFloor
import Mathlib.Tactic

/-! # Actual cover of the positive near-axis strip by admitted patches

The larger neighborhood required for the cutoff Newton comparison
forces a smaller evaluation radius. A fixed ordinary interior radius
can leave a gap next to the horizon. The adaptive radius below uses
the actual distance to both horizons and never falls below d/512
after quarter scaling. Only geometry is established. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

theorem staticRegularSection3_opNorm_le_one:‖staticRegularSection3‖≤1:=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    (fun z=>by rw [staticRegularSection3_norm,one_mul])

theorem staticRegularSection3_flatProjection_eq (z:E₂)(hz:0≤z 0):
    radialSignedFlatProjection 0 (staticRegularSection3 z)=z:=by
  rw [radialSignedFlatProjection3_eq,staticRegularSection3_radialPoint,abs_of_nonneg hz]
  exact microscopicEuclidean_leftInv z

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

def nearAngularInwardDistance (north:Bool)(p:OrbitPlane):ℝ:=
  if north then p.2 else Real.pi-p.2

def nearAngularHorizonDistance (S:Space)(right:Bool)(p:OrbitPlane):ℝ:=
  if right then S.μ*(Real.pi-p.1) else S.μ*p.1

theorem nearAngularCenter_distance_eq (north:Bool)(p:OrbitPlane):
    nearAngularCenter north (nearAngularInwardDistance north p)=p.2:=by
  cases north <;> simp [nearAngularCenter,nearAngularInwardDistance]

/-- Exact actual physical point at the center of the interior patch. -/
theorem nearAngularInterior_eval (S:Space)(north:Bool)(p:OrbitPlane)(R:ℝ):
    nearAngularOrbitMap S false false north (S.μ*p.1)
      (nearAngularInwardDistance north p) (R/4) (0:E₂)=p:=by
  unfold nearAngularOrbitMap
  rw [smul_zero,map_zero,unitPhysicalChart_coords,nearAngularCenter_distance_eq]
  simp only [Bool.false_eq_true,ite_false,Prod.fst_zero,Prod.snd_zero,add_zero]
  apply Prod.ext
  · field_simp [S.μ_pos.ne']
  · rfl

/-- Actual unit point in the three-dimensional lift, and exact
evaluation in the physical inward normal coordinate. -/
def nearAngularHorizonEval (S:Space)(right:Bool)(p:OrbitPlane)(r:ℝ):E₃ :=
  staticRegularSection3 (microscopicEuclidean (nearAngularHorizonDistance S right p/r,0))

theorem nearAngularHorizonEval_projection (S:Space)(right:Bool)(p:OrbitPlane){r:ℝ}
    (hr:0<r)(hs:0≤nearAngularHorizonDistance S right p):
    radialSignedFlatProjection 0 (nearAngularHorizonEval S right p r)=
      microscopicEuclidean (nearAngularHorizonDistance S right p/r,0):=
  staticRegularSection3_flatProjection_eq _ (div_nonneg hs hr.le)

theorem nearAngularHorizonEval_closedBall (S:Space)(right:Bool)(p:OrbitPlane){r:ℝ}
    (hr:0<r)(hs:0≤nearAngularHorizonDistance S right p)
    (hnear:nearAngularHorizonDistance S right p≤r/2):
    nearAngularHorizonEval S right p r∈closedBall 0 (1/2):=by
  have H:‖microscopicEuclidean (nearAngularHorizonDistance S right p/r,0)‖≤1/2:=by
    have G:=microscopicEuclidean_norm_le (nearAngularHorizonDistance S right p/r,0)
    rw [abs_zero,add_zero,abs_of_nonneg (div_nonneg hs hr.le)] at G
    exact G.trans ((div_le_iff₀ hr).2 (by linarith))
  rw [mem_closedBall,dist_zero_right,nearAngularHorizonEval,staticRegularSection3_norm]
  exact H

theorem nearAngularHorizon_eval (S:Space)(right north:Bool)(p:OrbitPlane){r:ℝ}
    (hr:0<r)(hs:0≤nearAngularHorizonDistance S right p):
    nearAngularOrbitMap S true right north 0 (nearAngularInwardDistance north p) r
      (radialSignedFlatProjection 0 (nearAngularHorizonEval S right p r))=p:=by
  rw [nearAngularHorizonEval_projection S right p hr hs]
  unfold nearAngularOrbitMap
  rw [map_smul,microscopicEuclidean_plane,unitPhysicalChart_coords,nearAngularCenter_distance_eq]
  have H:r*(nearAngularHorizonDistance S right p/r)=nearAngularHorizonDistance S right p:=by
    field_simp [hr.ne']
  apply Prod.ext
  · change (if right then Real.pi-(r*(nearAngularHorizonDistance S right p/r))/S.μ
      else (r*(nearAngularHorizonDistance S right p/r))/S.μ)=p.1
    rw [H]
    cases right <;> simp only [nearAngularHorizonDistance,Bool.false_eq_true,ite_false,ite_true]
    all_goals field_simp [S.μ_pos.ne']
    all_goals ring
  · change p.2+r*0=p.2
    ring

/-- Radius choice with no missing crossover interval. The physical
radius of the actual cutoff input is R/4. -/
theorem nearAngular_adaptive_cover (S:Space)(p:OrbitPlane)(north:Bool)
    (hp:p∈Icc 0 Real.pi×ˢIcc 0 Real.pi)
    (hd:0<nearAngularInwardDistance north p)
    (hdL:nearAngularInwardDistance north p≤S.μ*Real.pi):
    let d:=nearAngularInwardDistance north p
    (∃c R:ℝ,c=S.μ*p.1∧
      R=min (d/32) (min (c/2) ((S.μ*Real.pi-c)/2))∧
      0<R∧R≤d/8∧2*R≤c∧c+2*R≤S.μ*Real.pi∧
      d/(R/4)≤512∧nearAngularOrbitMap S false false north c d (R/4) (0:E₂)=p)
    ∨
    (∃right:Bool,∃R:ℝ,R=d/8∧0<R∧R<S.μ*Real.pi∧d/(R/4)≤512∧
      nearAngularHorizonEval S right p (R/4)∈closedBall 0 (1/2)∧
      nearAngularOrbitMap S true right north 0 d (R/4)
        (radialSignedFlatProjection 0 (nearAngularHorizonEval S right p (R/4)))=p):=by
  let d:=nearAngularInwardDistance north p
  let c:=S.μ*p.1
  let L:=S.μ*Real.pi
  have hc:0≤c:=mul_nonneg S.μ_pos.le hp.1.1
  have hcL:c≤L:=mul_le_mul_of_nonneg_left hp.1.2 S.μ_pos.le
  have Hright:nearAngularHorizonDistance S true p=L-c:=by
    change S.μ*(Real.pi-p.1)=S.μ*Real.pi-S.μ*p.1
    ring
  have Hleft:nearAngularHorizonDistance S false p=c:=rfl
  have hH(right:Bool)(h0:0≤nearAngularHorizonDistance S right p)
      (h1:nearAngularHorizonDistance S right p≤d/64):
      ∃R:ℝ,R=d/8∧0<R∧R<S.μ*Real.pi∧d/(R/4)≤512∧
        nearAngularHorizonEval S right p (R/4)∈closedBall 0 (1/2)∧
        nearAngularOrbitMap S true right north 0 d (R/4)
          (radialSignedFlatProjection 0 (nearAngularHorizonEval S right p (R/4)))=p:=by
    let R:=d/8
    have hr:0<R:=by dsimp[R,d];positivity
    have hr':0<R/4:=by positivity
    refine ⟨R,rfl,hr,?_,?_,?_,nearAngularHorizon_eval S right north p hr' h0⟩
    · unfold R d; linarith
    · apply (div_le_iff₀ hr').2
      unfold R; linarith [hd]
    · apply nearAngularHorizonEval_closedBall S right p hr' h0
      dsimp [R];linarith
  by_cases hleft:c≤d/64
  · exact Or.inr ⟨false,hH false (Hleft.symm ▸ hc) (Hleft.symm ▸ hleft)⟩
  by_cases hright:L-c≤d/64
  · exact Or.inr ⟨true,hH true (Hright.symm ▸ sub_nonneg.mpr hcL) (Hright.symm ▸ hright)⟩
  let R:=min (d/32) (min (c/2) ((L-c)/2))
  have hmin:d/128≤R:=by
    apply le_min (by linarith [hd])
    exact le_min (by linarith) (by linarith)
  have hR:0<R:=(by positivity : 0<d/128).trans_le hmin
  have hR8:R≤d/8:=(min_le_left _ _).trans (by linarith [hd])
  have hRc:R≤c/2:=(min_le_right _ _).trans (min_le_left _ _)
  have hRL:R≤(L-c)/2:=(min_le_right _ _).trans (min_le_right _ _)
  refine Or.inl ⟨c,R,rfl,rfl,hR,hR8,by linarith,by linarith,?_,nearAngularInterior_eval S north p R⟩
  exact (div_le_iff₀ (by positivity : 0<R/4)).2 (by linarith)

 /-- The physical modulus floor supplies a single positive angular
center cutoff for the entire actual fixed-spin class. No bound on
the upper modulus, energy or gradient is used. -/
theorem fixedSpin_nearAngular_adaptive_cover {Λ J dmax:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hdmax:0<dmax):
    ∃δ>0,δ≤dmax∧δ≤1/8∧∀(S:Space)(T:GlobalTwist S),S.Λ=Λ→T.J=J→
      ∀(p:OrbitPlane)(north:Bool),p∈Icc 0 Real.pi×ˢIcc 0 Real.pi→
        0<nearAngularInwardDistance north p→nearAngularInwardDistance north p≤δ→
      let d:=nearAngularInwardDistance north p
      (∃c R:ℝ,c=S.μ*p.1∧
        R=min (d/32) (min (c/2) ((S.μ*Real.pi-c)/2))∧
        0<R∧R≤d/8∧2*R≤c∧c+2*R≤S.μ*Real.pi∧
        d/(R/4)≤512∧nearAngularOrbitMap S false false north c d (R/4) (0:E₂)=p)
      ∨
      (∃right:Bool,∃R:ℝ,R=d/8∧0<R∧R<S.μ*Real.pi∧d/(R/4)≤512∧
        nearAngularHorizonEval S right p (R/4)∈closedBall 0 (1/2)∧
        nearAngularOrbitMap S true right north 0 d (R/4)
          (radialSignedFlatProjection 0 (nearAngularHorizonEval S right p (R/4)))=p):=by
  obtain ⟨ε,hε,H⟩:=fixedSpin_modulus_floor hΛ hJ
  let δ:=min dmax (min ε (1/8))
  have hδ:0<δ:=by dsimp [δ];positivity
  refine ⟨δ,hδ,min_le_left _ _,(min_le_right _ _).trans (min_le_right _ _),?_⟩
  intro S T hS hT p north hp hd hsmall
  have he:actualSpin S=T.J:=T.komar _ ⟨half_pos Real.pi_pos,half_lt_self Real.pi_pos⟩
  have hL:ε≤S.μ*Real.pi:=H S hS (he.trans hT)
  exact nearAngular_adaptive_cover S p north hp hd
    (hsmall.trans (((min_le_right _ _).trans (min_le_left _ _)).trans hL))

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
