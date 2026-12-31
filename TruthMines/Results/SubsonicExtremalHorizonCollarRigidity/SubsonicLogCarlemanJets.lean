/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicLogCarlemanPrincipal

/-!
# Scaled logarithmic jets from actual affine jets

No Cartesian derivative of a divergent coefficient is bounded in
the unscaled coordinate basis. Instead the scaled derivatives
are transported exactly to nonsingular affine coefficients.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

def cylScaledIter : List I → (E→ℝ) → E → ℝ
  | [],f=>f
  | i::L,f=>cylScaledPartial i (cylScaledIter L f)

namespace NormalChart4

variable {S:HorizonShell4} (c:NormalChart4 S)

theorem regularScaledIter_log_comp {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ)
    {U:Set E} {R:ℝ} (hR:0<R) (hU:IsOpen U) (hsub:radialCylinder U R⊆c.spacetimeDomain)
    (htrans:∀ s:ℝ,∀ x:E,x∈U↔HorizonShell4.vTranslationFlow s x∈U)
    {sgn:ℝ} (hs:sgn=1∨sgn= -1)
    {f:E→ℝ} (hf:AllGeneratorFlat (radialCylinder U R) f) (L:List I)
    {z:E} (hz:z∈c.chartLogDomain Γ U R) :
    cylScaledIter L (f∘c.chartAffineFromLog Γ sgn) z=
      c.regularScaledIter Γ L f (c.chartAffineFromLog Γ sgn z) := by
  induction L generalizing z with
  | nil=>rfl
  | cons i L ih=>
    have ho:=c.chartLogDomain_open hg.smooth_Γ hR hU hsub
    have he:cylScaledIter L (f∘c.chartAffineFromLog Γ sgn)=ᶠ[𝓝 z]
      c.regularScaledIter Γ L f∘c.chartAffineFromLog Γ sgn := by
      filter_upwards [ho.mem_nhds hz] with y hy
      exact ih hy
    simp only [cylScaledIter,regularScaledIter,cylScaledPartial]
    rw [D_congr_nhds he i]
    change cylScaledPartial i (c.regularScaledIter Γ L f∘c.chartAffineFromLog Γ sgn) z=_
    rw [←cylScaledPartial_basis]
    exact c.regularScaledDerivative_log_comp hg hR hU hsub htrans hs
      (c.regularScaledIter_flat hg hU hsub hf L) hz i

/-- Uniform O(exp(-t)) estimate, on the true preimage of a compact
affine strip, for any finite array of smooth generator-flat
coefficient errors that vanish on the actual horizon. -/
theorem regularScaledIter_log_error {ι:Type*} [Fintype ι]
    {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ)
    {U:Set E} {R:ℝ} (hR:0<R) (hU:IsOpen U) (hsub:radialCylinder U R⊆c.spacetimeDomain)
    (htrans:∀ s:ℝ,∀ x:E,x∈U↔HorizonShell4.vTranslationFlow s x∈U)
    {K:Set E} (hK:IsCompact K) (hKW:K⊆radialCylinder U R)
    {f:ι→E→ℝ} (hf:∀ a,AllGeneratorFlat (radialCylinder U R) (f a))
    (hzero:∀ a z,z∈radialCylinder U R→z 1=0→f a z=0)
    (ls:Finset (List I)) :
    ∃ C≥0,∀ a L,L∈ls→∀ sgn, (sgn=1∨sgn= -1)→∀ z,
      z∈c.chartLogDomain Γ U R→ c.chartAffineFromLog Γ sgn z∈K→
      |cylScaledIter L (f a∘c.chartAffineFromLog Γ sgn) z|≤C*Real.exp (-z 1) := by
  classical
  have h (a:ι):∃ C≥0,∀ L∈ls,∀ z∈K,|c.regularScaledIter Γ L (f a) z|≤C* |z 1| :=
    c.regularScaledIter_radial_bound hg hU hsub (hf a) (hzero a) hK hKW ls
  choose C hC h using h
  obtain ⟨A,hA⟩:=(hK.exists_bound_of_continuousOn
    ((c.chartCalibration_smooth hg.smooth_Γ hsub).continuousOn.mono hKW))
  let c0:=∑ a:ι,C a
  have hc0:0≤c0:=Finset.sum_nonneg fun a _=>hC a
  refine ⟨c0*max A 0,by positivity,?_⟩
  intro a L hL sgn hs z hz hzK
  let w:=c.chartAffineFromLog Γ sgn z
  have hw: w∈radialCylinder U R:=hKW hzK
  have hΓ:0<c.chartCalibration Γ w:=c.chartCalibration_pos hg hsub hw
  have hr:|w 1|=c.chartCalibration Γ w*Real.exp (-z 1) := by
    unfold w
    rw [c.chartAffineFromLog_radial,←c.chartAffineFromLog_gamma Γ sgn z,abs_mul,abs_mul,
      abs_of_pos hΓ,abs_of_pos (Real.exp_pos _),show |sgn|=1 by rcases hs with rfl|rfl <;> norm_num,one_mul]
  have hA':c.chartCalibration Γ w≤max A 0 := by
    have hh:=hA w hzK
    rw [Real.norm_eq_abs,abs_of_pos hΓ] at hh
    exact hh.trans (le_max_left _ _)
  have ha:C a≤c0:=Finset.single_le_sum (fun b _=>hC b) (Finset.mem_univ a)
  rw [c.regularScaledIter_log_comp hg hR hU hsub htrans hs (hf a) L hz]
  calc
    _≤C a* |w 1|:=h a L hL w hzK
    _=C a*c.chartCalibration Γ w*Real.exp (-z 1):=by rw [hr];ring
    _≤_:=mul_le_mul_of_nonneg_right
      (mul_le_mul ha hA' hΓ.le hc0) (Real.exp_pos _).le

/-- Uniform bounds for the actual logarithmic derivatives, with
constants independent of the sign and the logarithmic parameters. -/
theorem regularScaledIter_log_bound {ι:Type*} [Fintype ι]
    {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ)
    {U:Set E} {R:ℝ} (hR:0<R) (hU:IsOpen U) (hsub:radialCylinder U R⊆c.spacetimeDomain)
    (htrans:∀ s:ℝ,∀ x:E,x∈U↔HorizonShell4.vTranslationFlow s x∈U)
    {K:Set E} (hK:IsCompact K) (hKW:K⊆radialCylinder U R)
    {f:ι→E→ℝ} (hf:∀ a,AllGeneratorFlat (radialCylinder U R) (f a))
    (ls:Finset (List I)) :
    ∃ C≥0,∀ a L,L∈ls→∀ sgn, (sgn=1∨sgn= -1)→∀ z,
      z∈c.chartLogDomain Γ U R→ c.chartAffineFromLog Γ sgn z∈K→
      |cylScaledIter L (f a∘c.chartAffineFromLog Γ sgn) z|≤C := by
  classical
  have h(a:ι):∃ C≥0,∀ L∈ls,∀ z∈K,|c.regularScaledIter Γ L (f a) z|≤C:=
    c.regularScaledIter_uniform hg hU hsub (hf a) hK hKW ls
  choose C hC h using h
  refine ⟨∑ a:ι,C a,Finset.sum_nonneg fun a _=>hC a,?_⟩
  intro a L hL sgn hs z hz hzK
  rw [c.regularScaledIter_log_comp hg hR hU hsub htrans hs (hf a) L hz]
  exact (h a L hL _ hzK).trans (Finset.single_le_sum (fun b _=>hC b) (Finset.mem_univ a))

end NormalChart4

end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
