/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Analysis.EllipticRegularity.Schauder.SphereProductZonalRestrict
public import TruthMines.Core.Analysis.EllipticRegularity.Schauder.AngularJetLimit

/-! # Genuine finite-regularity zonal operator conjugacy -/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

open Set Filter Function InnerProductSpace
open scoped NNReal ContDiff Topology Laplacian BoundedContinuousFunction

namespace TruthMines.Core.Analysis.EllipticRegularity.Schauder

open TruthMines.Core.Analysis.HolderSpaces

variable {i j m : ℕ} {α : ℝ≥0} {k : ℝ}
local notation "P" => AngularAmbient i j

theorem ambientAngular_germ (k ν : ℝ) {U V : P→ℝ} {z : P} (h : U=ᶠ[𝓝 z] V) :
    ambientAngular k ν U z=ambientAngular k ν V z := by
  simp only [ambientAngular,angularLapX,angularLapY,(h.iteratedFDeriv ℝ 2).eq_of_nhds,h.eq_of_nhds]

private theorem ambientAngular_tendsto_jets (k ν : ℝ)
    {u : ℕ→BoundedHolder P ℝ (m+2) α} {v : BoundedHolder P ℝ (m+2) α}
    (h : ∀ n,Tendsto (fun r=>(u r).val.1 n) atTop (𝓝 (v.val.1 n))) (z : P) :
    Tendsto (fun r=>ambientAngular k ν (u r) z) atTop (𝓝 (ambientAngular k ν v z)) := by
  let n : Fin (m+2+1) := ⟨2,by omega⟩
  have hjet (e : Fin 2→P) :
      Tendsto (fun r=>iteratedFDeriv ℝ 2 (u r : P→ℝ) z e) atTop
        (𝓝 (iteratedFDeriv ℝ 2 (v : P→ℝ) z e)) := by
    have hh := (continuous_eval_const z).continuousAt.tendsto.comp (h n)
    have hh' := (continuous_eval_const e).continuousAt.tendsto.comp hh
    change Tendsto (fun r=>(u r).val.1 n z e) atTop (𝓝 (v.val.1 n z e)) at hh'
    simpa only [← BoundedHolder.iteratedFDeriv_eq_jet] using hh'
  have hx := tendsto_finsetSum (s:=Finset.univ) (fun s _=>hjet (fun _=>angularLeftBasis i j s))
  have hy := tendsto_finsetSum (s:=Finset.univ) (fun s _=>hjet (fun _=>angularRightBasis i j s))
  exact ((hx.const_mul (k^2*‖z.fst‖^2)).add (hy.const_mul (‖z.snd‖^2))).sub
    ((BoundedHolder.tendsto_eval_from_zeroJet (h 0) z).const_mul ν)

namespace SphereProductHolder

variable (χ : SphereProductCutoff i j k)

theorem laplaceCLM_at_sphere (hk : 0<k) (hα : α≤1) (ν : ℝ)
    (u : SphereProductHolder χ (m+2) α) {z : P} (hz : z∈sphereProduct k) :
    (laplaceCLM hk hα χ ν u).val z=ambientAngular k ν u.val z := by
  rw [laplaceCLM_value,χ.one hz,one_mul,sphereRadialProjection_fixed hk hz]
  change BoundedHolder.evalCLM z (-shiftedLaplaceCLM ν hα u.val)=_
  rw [map_neg,BoundedHolder.evalCLM_apply,shiftedLaplaceCLM_apply,angularLap_sum]
  simp only [ambientAngular,show k^2*‖z.fst‖^2=1 from hz.1,show ‖z.snd‖^2=1 from hz.2,one_mul,smul_eq_mul]
  ring

theorem zonalLaplace_polynomial_value (hk : 0<k) (hα : 0<α) (hα₁ : α≤1) (ν : ℝ)
    (u : EvenPeriodic2 (m+2) α) (hu : IsCosinePolynomial (u : ℝ×ℝ→ℝ))
    {z : P} (hz : z∈sphereProduct k) :
    ambientAngular k ν ((zonalLiftCLM χ hk hα hα₁ u).val.val : P→ℝ) z =
      zonalLift (weightedAngularOperator hα hα₁ i j k ν u) z := by
  have hEq : ((zonalLiftCLM χ hk hα hα₁ u).val.val : P→ℝ) =ᶠ[𝓝 z] zonalLift u := by
    filter_upwards [χ.one_near z hz] with x hx
    rw [zonalLiftCLM_apply,hx,one_mul]
  have hnon := sphereProduct_subset_nonzero hk hz
  exact (ambientAngular_germ k ν hEq).trans ((zonalLift_operator hα hα₁ k ν u hu).2 z hnon.1 hnon.2)

/-- The genuine finite-order sphere-product differential operator
intertwines the angular operator through the bounded zonal lift.
The proof passes through uniform ambient jets with bounded big
Hölder norms, never through density in the latter norm. -/
theorem zonalLaplace_value (hk : 0<k) (hα : 0<α) (hα₁ : α≤1) (ν : ℝ)
    (u : EvenPeriodic2 (m+2) α) {z : P} (hz : z∈sphereProduct k) :
    ambientAngular k ν ((zonalLiftCLM χ hk hα hα₁ u).val.val : P→ℝ) z =
      zonalLift (weightedAngularOperator hα hα₁ i j k ν u) z := by
  let p : ℕ→EvenPeriodic2 (m+2) α := fun n=>fejerPolynomial hα hα₁ n u
  let L := weightedAngularOperator (m:=m) hα hα₁ i j k ν
  have hp (n : ℕ) := fejerPolynomial_norm hα hα₁ n u
  let C : ℝ≥0 := (‖L‖*(4*‖u‖)).toNNReal
  have hC : (C:ℝ)=‖L‖*(4*‖u‖) := Real.coe_toNNReal _ (by positivity)
  have hnorm (n : ℕ) : ‖L (p n)‖≤(C:ℝ) := by
    rw [hC]
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hp n) (norm_nonneg L))
  obtain ⟨f,φ,hφ,hf,hfjet⟩ := exists_subseq_evenPeriodicJets hα hα₁ (fun n=>L (p n)) C hnorm
  have heq : L u=f := angularOperator_eq_of_jetLimit hα hα₁ i j k ν
    (fun n=>(fejerPolynomial_uniform_jets hα hα₁ u n).comp hφ.tendsto_atTop)
    (fun x=>BoundedHolder.tendsto_eval_from_zeroJet (hfjet 0) x)
  let R := zonalLiftCLM (m:=m+2) χ hk hα hα₁
  let w : ℕ→BoundedHolder P ℝ (m+2) α := fun n=>(R (p (φ n))).val.val
  let B : ℝ≥0 := (‖R‖*(4*‖u‖)).toNNReal
  have hB : (B:ℝ)=‖R‖*(4*‖u‖) := Real.coe_toNNReal _ (by positivity)
  have hw (n : ℕ) : ‖w n‖≤(B:ℝ) := by
    rw [hB]
    exact (R.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hp (φ n)) (norm_nonneg R))
  have hs (n : ℕ) (x : P) (hx : x∉tsupport χ.toFun) : w n x=0 := by
    change (R (p (φ n))).val.val x=0
    rw [zonalLiftCLM_apply,χ.zero_off hx,zero_mul]
  obtain ⟨v,ψ,hψ,hv,hvjet⟩ := exists_subseq_compactSupportJets hα hα₁ w B hw
    (tsupport χ.toFun) χ.compact hs
  have hv' : v=(R u).val.val := by
    apply BoundedHolder.ext
    intro x
    apply tendsto_nhds_unique (BoundedHolder.tendsto_eval_from_zeroJet (hvjet 0) x)
    have hu := ((fejerPolynomial_tendsto_apply hα hα₁ u
      (Real.arccos (zonalCos x.fst),Real.arccos (zonalCos x.snd))).comp hφ.tendsto_atTop).comp hψ.tendsto_atTop
    rw [zonalLiftCLM_apply]
    exact (hu.const_mul (χ.toFun x)).congr' (Eventually.of_forall fun n=>
      (zonalLiftCLM_apply χ hk hα hα₁ (p (φ (ψ n))) x).symm)
  have hlim := ambientAngular_tendsto_jets k ν hvjet z
  rw [hv'] at hlim
  have hlim' := (BoundedHolder.tendsto_eval_from_zeroJet (hfjet 0)
      (Real.arccos (zonalCos z.fst),Real.arccos (zonalCos z.snd))).comp hψ.tendsto_atTop
  have he (n : ℕ) : ambientAngular k ν (w (ψ n)) z=
      L (p (φ (ψ n))) (Real.arccos (zonalCos z.fst),Real.arccos (zonalCos z.snd)) :=
    zonalLaplace_polynomial_value χ hk hα hα₁ ν (p (φ (ψ n)))
      (fejerPolynomial_mem hα hα₁ (φ (ψ n)) u) hz
  have hvEq : ambientAngular k ν (R u).val.val z=zonalLift f z :=
    tendsto_nhds_unique hlim (hlim'.congr' (Eventually.of_forall fun n=>(he n).symm))
  exact hvEq.trans (congrArg (fun g : EvenPeriodic2 m α => zonalLift g z) heq.symm)

/-- Operator conjugacy in the genuine Hölder spaces, not only on the
polynomial core. -/
theorem zonalLaplace_conjugacy (hk : 0<k) (hα : 0<α) (hα₁ : α≤1) (ν : ℝ)
    (u : EvenPeriodic2 (m+2) α) :
    laplaceCLM hk hα₁ χ ν (zonalLiftCLM χ hk hα hα₁ u).val =
      (zonalLiftCLM χ hk hα hα₁ (weightedAngularOperator hα hα₁ i j k ν u)).val := by
  apply restrict_injective hk
  funext z
  change (laplaceCLM hk hα₁ χ ν (zonalLiftCLM χ hk hα hα₁ u).val).val z.val=
    (zonalLiftCLM χ hk hα hα₁ (weightedAngularOperator hα hα₁ i j k ν u)).val.val z.val
  have hA := laplaceCLM_at_sphere χ hk hα₁ ν (zonalLiftCLM χ hk hα hα₁ u).val z.property
  have hB := zonalLiftCLM_apply χ hk hα hα₁ (weightedAngularOperator hα hα₁ i j k ν u) z.val
  have hC := zonalLaplace_value χ hk hα hα₁ ν u z.property
  rw [χ.one z.property,one_mul] at hB
  exact hA.trans (hC.trans hB.symm)

end SphereProductHolder

end TruthMines.Core.Analysis.EllipticRegularity.Schauder
end
