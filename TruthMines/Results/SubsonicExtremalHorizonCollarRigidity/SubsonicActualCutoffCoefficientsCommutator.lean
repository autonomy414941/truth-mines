/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicActualCutoffCoefficientsWave

/-!
# The genuine normalized wave commutator with the partition cutoff

The native scalar-wave product rule identifies the two matching
scaled derivative terms. Combining the actual cutoff coefficient
bounds gives a pointwise commutator estimate independent of the
radial cutoff parameters and the affine sign.
-/
@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix
open scoped ContDiff Topology
namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
open TruthMines.Core.Geometry.Lorentzian
open NormalChart4

namespace NormalChart4
variable {S:HorizonShell4} (c:NormalChart4 S)

theorem chartLog_normalized_product {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ)
    {U:Set E} {R:ℝ} (hR:0<R) (hU:IsOpen U) (hsub:radialCylinder U R⊆c.spacetimeDomain)
    (htrans:∀ s:ℝ,∀ x:E,x∈U↔HorizonShell4.vTranslationFlow s x∈U)
    {sgn:ℝ} (hs:sgn=1∨sgn= -1) {z:E} (hz:z∈c.chartLogDomain Γ U R)
    {f u:E→ℝ} (hf:ContDiffOn ℝ ∞ f (c.chartLogDomain Γ U R))
    (hu:ContDiffOn ℝ ∞ u (c.chartLogDomain Γ U R)) :
    let M:=c.chartLogMetric g Γ sgn
    let Q:=c.chartScaledPrincipal g Γ (c.chartAffineFromLog Γ sgn z)
    coordinateScalarWave M (fun y=>f y*u y) z/(M z)⁻¹ 1 1-
      f z*(coordinateScalarWave M u z/(M z)⁻¹ 1 1) =
      u z*(coordinateScalarWave M f z/(M z)⁻¹ 1 1)+
      ∑ a:I,∑ b:I,Q a b*(cylScaledPartial a f z*cylScaledPartial b u z+
        cylScaledPartial a u z*cylScaledPartial b f z) := by
  intro M Q
  let P:=(c.chartScaledBlock g Γ (c.chartAffineFromLog Γ sgn z))⁻¹
  have hd:(M z)⁻¹ 1 1=P 1 1:=by
    change (c.chartLogMetric g Γ sgn z)⁻¹ 1 1=P 1 1
    rw [c.chartLogMetric_inverse hg hR hsub htrans hs hz]
    simp [Matrix.diagonal_mul,Matrix.mul_diagonal,logBasisScale,show (1:I)≠0 by decide,P]
  have hp:=c.chartLogScalarWave_product hg hR hU hsub htrans hs hf hu hz
  dsimp only at hp
  change coordinateScalarWave M (fun y=>f y*u y) z=
    u z*coordinateScalarWave M f z+f z*coordinateScalarWave M u z+
      ∑ a:I,∑ b:I,P a b*(cylScaledPartial a f z*cylScaledPartial b u z+
        cylScaledPartial a u z*cylScaledPartial b f z) at hp
  have hQ(a b:I):Q a b=(P 1 1)⁻¹*P a b:=rfl
  rw [hp,hd]
  simp only [div_eq_mul_inv,add_mul,Finset.sum_mul,hQ]
  have he:(∑ a:I,∑ b:I,P a b*(cylScaledPartial a f z*cylScaledPartial b u z+
      cylScaledPartial a u z*cylScaledPartial b f z)*(P 1 1)⁻¹)=
      ∑ a:I,∑ b:I,((P 1 1)⁻¹*P a b)*(cylScaledPartial a f z*cylScaledPartial b u z+
      cylScaledPartial a u z*cylScaledPartial b f z) :=
    Finset.sum_congr rfl fun a _=>Finset.sum_congr rfl fun b _=>by ring
  rw [he]
  ring

end NormalChart4

namespace HorizonShell4.AngularPartition
variable {S:HorizonShell4} (p:S.AngularPartition) (i:Fin p.n)

/-- Bounded commutator coefficients for the actual scalar wave
normalized by the actual inverse radial metric entry. -/
theorem calibration_tailCutoff_commutator_uniform
    {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0)
    {U:Set E} {R:ℝ} (hR:0<R) (hU:IsOpen U)
    (hsub:radialCylinder U R⊆(p.chart i).spacetimeDomain)
    (htrans:∀ s:ℝ,∀ x:E,x∈U↔HorizonShell4.vTranslationFlow s x∈U)
    (hp:∀ z∈radialCylinder U R,0<((p.chart i).chartScaledBlock g Γ z)⁻¹ 1 1)
    {K:Set E} (hK:IsCompact K) (hKW:K⊆radialCylinder U R) :
    let c:=p.chart i
    let χ:=c.chartCalibration (p.weight i)
    ∃ C≥1,∀ sgn,(sgn=1∨sgn= -1)→∀ T:ℝ,∀ N:ℕ,∀ z:E,
      z∈c.chartLogDomain Γ U R→c.chartAffineFromLog Γ sgn z∈K→
      ∀ u:E→ℝ,ContDiffOn ℝ ∞ u (c.chartLogDomain Γ U R)→
      let η:=fun y:E=>tailCutoff T N (y 1)
      let φ:=fun y:E=>χ y*η y
      let M:=c.chartLogMetric g Γ sgn
      |coordinateScalarWave M (fun y=>φ y*u y) z/(M z)⁻¹ 1 1-
        φ z*(coordinateScalarWave M u z/(M z)⁻¹ 1 1)|≤
        C*(|η z|+actualCutoffBand T N (z 1))*(|u z|+∑ a:I,|cylScaledPartial a u z|) := by
  intro c χ
  obtain ⟨A,hA,hA'⟩:=p.calibration_tailCutoff_jets i
  obtain ⟨B,hB,hB'⟩:=c.chartLogLowerCoefficients_uniform hg hΩ hR hU hsub htrans hp hK hKW
  obtain ⟨E₀,hE,hE'⟩:=p.calibration_tailCutoff_wave_uniform i hg hΩ hR hU hsub htrans hp hK hKW
  let C:=E₀+50*B*A
  have hC:1≤C:=by
    have h:0≤50*B*A:=by positivity
    dsimp [C];linarith
  refine ⟨C,hC,?_⟩
  intro sgn hs T N z hz hKz u hu η φ M
  let Q:=c.chartScaledPrincipal g Γ (c.chartAffineFromLog Γ sgn z)
  let m:=|η z|+actualCutoffBand T N (z 1)
  let S₀:=∑ a:I,|cylScaledPartial a u z|
  have hm:0≤m:=add_nonneg (abs_nonneg _) (actualCutoffBand_nonneg T N (z 1))
  have hS:0≤S₀:=Finset.sum_nonneg fun _ _=>abs_nonneg _
  have hSa(a:I):|cylScaledPartial a u z|≤S₀:=
    Finset.single_le_sum (fun j _=>abs_nonneg (cylScaledPartial j u z)) (Finset.mem_univ a)
  have hdom:=c.chartLogDomain_horizonDomain hR hsub hz
  have hφ:ContDiffOn ℝ ∞ φ (c.chartLogDomain Γ U R):=
    (p.calibration_tailCutoff_smooth i T N).mono (fun _ hy=>c.chartLogDomain_horizonDomain hR hsub hy)
  obtain ⟨h1,_,_⟩:=hA' T N z hdom
  obtain ⟨_,_,_,hQ,_⟩:=hB' sgn hs z hz hKz
  have hnorm:|coordinateScalarWave M φ z/(M z)⁻¹ 1 1|≤E₀*m:=
    hE' sgn hs T N z hz hKz
  have h:=c.chartLog_normalized_product hg hR hU hsub htrans hs hz hφ hu
  dsimp only at h
  change coordinateScalarWave M (fun y=>φ y*u y) z/(M z)⁻¹ 1 1-
    φ z*(coordinateScalarWave M u z/(M z)⁻¹ 1 1)=
    u z*(coordinateScalarWave M φ z/(M z)⁻¹ 1 1)+
      ∑ a:I,∑ b:I,Q a b*(cylScaledPartial a φ z*cylScaledPartial b u z+
        cylScaledPartial a u z*cylScaledPartial b φ z) at h
  rw [h]
  have hmul {x y X Y:ℝ} (hx:|x|≤X) (hy:|y|≤Y):|x*y|≤X*Y:=by
    rw [abs_mul]
    exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
  have hpair(a b:I):|Q a b*(cylScaledPartial a φ z*cylScaledPartial b u z+
        cylScaledPartial a u z*cylScaledPartial b φ z)|≤2*B*A*m*S₀:=by
    have hs':|cylScaledPartial a φ z*cylScaledPartial b u z+
      cylScaledPartial a u z*cylScaledPartial b φ z|≤(A*m)*S₀+S₀*(A*m):=
      (abs_add_le _ _).trans (add_le_add (hmul (h1 a) (hSa b)) (hmul (hSa a) (h1 b)))
    exact (hmul (hQ a b) hs').trans_eq (by ring)
  have hsum:|∑ a:I,∑ b:I,Q a b*(cylScaledPartial a φ z*cylScaledPartial b u z+
        cylScaledPartial a u z*cylScaledPartial b φ z)|≤50*B*A*m*S₀:=by
    calc
      _≤∑ a:I,|∑ b:I,Q a b*(cylScaledPartial a φ z*cylScaledPartial b u z+
             cylScaledPartial a u z*cylScaledPartial b φ z)|:=Finset.abs_sum_le_sum_abs _ _
      _≤∑ a:I,∑ b:I,2*B*A*m*S₀:=Finset.sum_le_sum fun a _=>
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _=>hpair a b)
      _=_:=by norm_num [I];ring
  have heC:E₀≤C:=by dsimp [C];have h:0≤50*B*A:=by positivity
                    linarith
  have hbC:50*B*A≤C:=by dsimp [C];linarith
  calc
    _≤|u z*(coordinateScalarWave M φ z/(M z)⁻¹ 1 1)|+
        |∑ a:I,∑ b:I,Q a b*(cylScaledPartial a φ z*cylScaledPartial b u z+
          cylScaledPartial a u z*cylScaledPartial b φ z)|:=abs_add_le _ _
    _≤|u z| *(E₀*m)+50*B*A*m*S₀:=add_le_add (hmul le_rfl hnorm) hsum
    _≤|u z| *(C*m)+C*m*S₀:=add_le_add
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right heC hm) (abs_nonneg _))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbC hm) hS)
    _=_:=by ring

end HorizonShell4.AngularPartition
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
