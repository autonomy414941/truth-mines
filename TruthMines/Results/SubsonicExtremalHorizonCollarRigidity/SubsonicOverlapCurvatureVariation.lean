/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicOverlapGeneratorVariation

/-!
# The generator derivative of curvature in two actual normal charts

The true boosted curvature tensor transforms through the actual
parallel-frame intertwiner. Differentiating that identity on a
generator line with fixed angular Jacobian gives the same mixed
slot transformation for the ordinary generator derivative.
Unlike the single-chart helical identity this statement
compares the actual fields in two different charts.
-/
@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.CoordinateTensor
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open NormalChart4

/-- Differentiation of a fixed lower-slot pullback is a finite
linear operation. Keeping the slot index generic avoids expanding
the complete mixed-tensor coordinate basis during elaboration. -/
lemma lowerPull_hasDerivAt_const {ι κ:Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    (J:ι→ι→ℝ) {T:ℝ→ι→(κ→ι)→ℝ} {T':ι→(κ→ι)→ℝ} {t:ℝ}
    (k:ι) (l:κ→ι) (h:∀ j:κ→ι,HasDerivAt (fun s=>T s k j) (T' k j) t):
    HasDerivAt (fun s=>lowerPull J (T s) k l) (lowerPull J T' k l) t:=by
  unfold lowerPull
  exact HasDerivAt.fun_sum (u:=(univ:Finset (κ→ι))) (fun j _=>(h j).const_mul (lowerWeight J l j))

namespace PreparedRadialFrame
variable {S:HorizonShell4} {c d:NormalChart4 S} {g:MetricField}
    (P:PreparedRadialFrame c g) (Q:PreparedRadialFrame d g)

theorem generatorOverlap_curvature {Ω δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0) (s:ℝ)
    {U:Set E} (hU:IsOpen U) (hUP:U⊆P.V)
    (hm:MapsTo (c.helicalChartMap d Ω s) U Q.V)
    (hov:U⊆c.helicalOverlap d Ω s)
    (hframe:∀ z∈U,c.helicalJacobian d Ω s z*P.boost Γ z=
      Q.boost Γ (c.helicalChartMap d Ω s z)*c.helicalJacobian d Ω s z)
    {z:E} (hz:z∈U):
    (fun i j=>P.generatorCurvature Γ i j z)=
      frameTensor (c.helicalJacobian d Ω s z)
        (fun i j=>Q.generatorCurvature Γ i j (c.helicalChartMap d Ω s z)) :=by
  let F:=c.helicalChartMap d Ω s
  let J:=c.helicalJacobian d Ω s z
  let w:=F z
  let γ:=fun t:ℝ=>HorizonShell4.vTranslationFlow t z
  let T:=P.curv Γ
  let T':=Q.curv Γ
  have hstrip:∀ y∈U,c.helicalStripPoint y:=fun _ hy=>
    c.radialCylinder_is_helicalStrip P.pos_R P.W_sub (hUP hy).1
  have hT(y:E)(hy:y∈P.V)(a:I)(b:Fin 3→I):
      DifferentiableAt ℝ (fun x=>T x a b) y:=
    (((allGeneratorFlat_iff P.W_open).mp (P.curv_flat hg hΩ a b)).1.contDiffAt
      (P.W_open.mem_nhds hy.1)).differentiableAt (by simp)
  have hT'(y:E)(hy:y∈Q.V)(a:I)(b:Fin 3→I):
      DifferentiableAt ℝ (fun x=>T' x a b) y:=
    (((allGeneratorFlat_iff Q.W_open).mp (Q.curv_flat hg hΩ a b)).1.contDiffAt
      (Q.W_open.mem_nhds hy.1)).differentiableAt (by simp)
  have hrel(y:E)(hy:y∈U):
      vectorPush (fun a b=>c.helicalJacobian d Ω s y a b) (T y)=
      lowerPull (fun a b=>c.helicalJacobian d Ω s y a b) (T' (F y)):=by
    change vectorPush (fun a b=>c.helicalJacobian d Ω s y a b) (P.curv Γ y)=
      lowerPull (fun a b=>c.helicalJacobian d Ω s y a b) (Q.curv Γ (F y))
    rw [P.curv_eq hg hΩ y (hUP hy),Q.curv_eq hg hΩ _ (hm hy)]
    exact c.helical_affineFrameRiemann_intertwine d hg.toGaussianNullVacuumData4 s (hov hy)
      (P.boost_det hg y (hUP hy)) (Q.boost_det hg _ (hm hy))
      (c.helicalJacobian_det_ne_zero d hg.toGaussianNullVacuumData4 s (hov hy)) (hframe y hy)
  have hγ0:γ 0=z:=by simp [γ,HorizonShell4.vTranslationFlow_eq_add]
  have hγ:Continuous γ:=by
    simp only [γ,HorizonShell4.vTranslationFlow_eq_add]
    exact continuous_const.add (continuous_id.smul continuous_const)
  have hnear:∀ᶠ t in 𝓝 (0:ℝ),γ t∈U:=hγ.continuousAt (hU.mem_nhds (by rwa [hγ0]))
  have ha:angularProjectionCLM (e 0)=0:=by
    funext a;fin_cases a <;> simp [angularIndex,e]
  have hJA(t:ℝ)(ht:γ t∈U):c.helicalJacobian d Ω s (γ t)=J:=by
    apply c.helicalJacobian_angular_invariant d hg.toGaussianNullVacuumData4 s hU hov hstrip ht hz
    simp [γ,HorizonShell4.vTranslationFlow_eq_add,ha]
  have htime(t:ℝ):F (γ t)=HorizonShell4.vTranslationFlow t w:=by
    simp only [F,γ,w,NormalChart4.helicalChartMap,HorizonShell4.vTranslationFlow,
      proj4_embed4,embed4_zero_coord]
    congr 1
    ring
  have hd:vectorPush (fun a b=>J a b) (ordinaryGeneratorDerivative T z)=
    lowerPull (fun a b=>J a b) (ordinaryGeneratorDerivative T' w):=by
    funext a b
    have hL:=HasDerivAt.sum (u:=(univ:Finset I)) (fun i _=>
      (ordinaryGeneratorDerivative_hasDerivAt (hT z (hUP hz) i b)).const_mul (J a i))
    change HasDerivAt (fun t=>vectorPush (fun a b=>J a b) (T (γ t)) a b)
      (vectorPush (fun a b=>J a b) (ordinaryGeneratorDerivative T z) a b) 0 at hL
    have hR:HasDerivAt
        (fun t=>lowerPull (fun a b=>J a b) (T' (HorizonShell4.vTranslationFlow t w)) a b)
        (lowerPull (fun a b=>J a b) (ordinaryGeneratorDerivative T' w) a b) 0 :=
      lowerPull_hasDerivAt_const _ a b (fun j=>
        ordinaryGeneratorDerivative_hasDerivAt (hT' w (hm hz) a j))
    have he:(fun t=>vectorPush (fun a b=>J a b) (T (γ t)) a b)=ᶠ[𝓝 0]
      (fun t=>lowerPull (fun a b=>J a b) (T' (HorizonShell4.vTranslationFlow t w)) a b):=by
      filter_upwards [hnear] with t ht
      have hh:=hrel (γ t) ht
      rw [hJA t ht,htime t] at hh
      exact congrFun (congrFun hh a) b
    exact hL.unique (hR.congr_of_eventuallyEq he)
  have hJ:J.det≠0:=c.helicalJacobian_det_ne_zero d hg.toGaussianNullVacuumData4 s (hov hz)
  have h:=congrArg (vectorPush (fun a b=>J⁻¹ a b)) hd
  rw [←vectorPush_matrix_mul,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hJ),vectorPush_one] at h
  exact h

end PreparedRadialFrame
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
