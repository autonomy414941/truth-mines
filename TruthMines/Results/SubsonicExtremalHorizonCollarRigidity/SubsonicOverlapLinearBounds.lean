/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicTransportDifferentiation
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicKillingDensity

/-!
# Finite component comparison of a field and its first derivative

Once a genuine tensor or differentiated connection has been
expressed as the finite linear coordinate-transform sum, its
first directional derivative needs only first derivatives of
the coefficients and first derivatives of the target field.
Uniform coefficient bounds on a compact overlap give one
constant for the field and directional derivative comparison.
-/
@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

open TruthMines.Core.Geometry.Lorentzian

lemma cylDirection_comp {U V:Set E} (hU:IsOpen U) (hV:IsOpen V)
    {Φ:E→E} (hΦ:ContDiffOn ℝ ∞ Φ U) (hm:MapsTo Φ U V)
    {f:E→ℝ} (hf:ContDiffOn ℝ ∞ f V) (X:E→E)
    {z:E} (hz:z∈U):
    cylDirection X (f∘Φ) z=
      cylDirection (fun _=>fderiv ℝ Φ z (X z)) f (Φ z) :=by
  rw [cylDirection_eq_fderiv,cylDirection_eq_fderiv,
    fderiv_comp z ((hf.contDiffAt (hV.mem_nhds (hm hz))).differentiableAt (by simp))
      ((hΦ.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)),ContinuousLinearMap.comp_apply]

lemma cylDirection_linear_direction {ι:Type*} [Fintype ι]
    {X:ι→E} {f:E→ℝ} (z:E) (a:ι→ℝ) :
    cylDirection (fun _=>∑ i:ι,a i • X i) f z=
      ∑ i:ι,a i*cylDirection (fun _=>X i) f z :=by
  unfold cylDirection
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _=>Finset.sum_congr rfl fun _ _=>by ring

theorem linearOverlap_value_derivative_bound {ι:Type*} [Fintype ι]
    {U V:Set E} (hU:IsOpen U) (hV:IsOpen V)
    {Φ:E→E} (hΦ:ContDiffOn ℝ ∞ Φ U) (hm:MapsTo Φ U V)
    {a:ι→E→ℝ} {g:ι→E→ℝ} {f:E→ℝ}
    (ha:∀ i,ContDiffOn ℝ ∞ (a i) U) (hg:∀ i,ContDiffOn ℝ ∞ (g i) V)
    (he:∀ y∈U,f y=∑ i:ι,a i y*g i (Φ y))
    (X:E→E) {z:E} (hz:z∈U) {C W:ℝ} (hC:1≤C)
    (hA:∀ i,|a i z|≤C) (hdA:∀ i,|cylDirection X (a i) z|≤C)
    (hG:∀ i,|g i (Φ z)|≤W)
    (hdG:∀ i,|cylDirection (fun _=>fderiv ℝ Φ z (X z)) (g i) (Φ z)|≤C*W):
    |f z|≤(Fintype.card ι:ℝ)*C*W ∧
      |cylDirection X f z|≤(Fintype.card ι:ℝ)*(C+C^2)*W :=by
  have hrel:f=ᶠ[𝓝 z](fun y=>∑ i:ι,a i y*(g i∘Φ) y):=by
    filter_upwards [hU.mem_nhds hz] with y hy
    exact he y hy
  have hdir:cylDirection X f z=
      ∑ i:ι,(cylDirection X (a i) z*g i (Φ z)+
        a i z*cylDirection (fun _=>fderiv ℝ Φ z (X z)) (g i) (Φ z)):=by
    have hc:cylDirection X f z=
        cylDirection X (fun y=>∑ i:ι,a i y*(g i∘Φ) y) z:=by
      unfold cylDirection
      simp_rw [D_congr_nhds hrel]
    rw [hc,cylDirection_sum hU (fun i=>(ha i).mul ((hg i).comp hΦ hm)) hz]
    exact Finset.sum_congr rfl fun i _=>by
      rw [cylDirection_mul hU (ha i) ((hg i).comp hΦ hm) hz,
        cylDirection_comp hU hV hΦ hm (hg i) X hz]
      rfl
  constructor
  · rw [he z hz]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _≤∑ i:ι,C*W:=Finset.sum_le_sum fun i _=>by
        rw [abs_mul]
        exact mul_le_mul (hA i) (hG i) (abs_nonneg _) (by linarith)
      _=_:=by simp;ring
  · rw [hdir]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _≤∑ i:ι,(C+C^2)*W:=Finset.sum_le_sum fun i _=>by
        refine (abs_add_le _ _).trans ?_
        have h1:|cylDirection X (a i) z*g i (Φ z)|≤C*W:=by
          rw [abs_mul]
          exact mul_le_mul (hdA i) (hG i) (abs_nonneg _) (by linarith)
        have h2:|a i z*cylDirection (fun _=>fderiv ℝ Φ z (X z)) (g i) (Φ z)|≤C*(C*W):=by
          rw [abs_mul]
          exact mul_le_mul (hA i) (hdG i) (abs_nonneg _) (by linarith)
        exact (add_le_add h1 h2).trans_eq (by ring)
      _=_:=by simp;ring

end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
