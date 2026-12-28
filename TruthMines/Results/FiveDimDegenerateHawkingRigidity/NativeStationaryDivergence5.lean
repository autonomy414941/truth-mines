/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeScalarDivergence5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.StationaryWaveFields5

@[expose] public noncomputable section

open Finset Function Matrix Set
open scoped ContDiff BigOperators
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

lemma pderiv5_stationary_zero5
    {S : CompactT2HorizonShell3} {f : Vec5→ℝ}
    (hf : ContDiffOn ℝ ∞ f S.collarDomain5)
    (hInv : ∀ s : ℝ,∀ z∈S.collarDomain5,f (z+s • basisVec5 0)=f z)
    {x : Vec5} (hx : x∈S.collarDomain5) :
    pderiv5 0 f x=0 := by
  have h := hasDerivAt_along_basis5 S.isOpen_collarDomain5 hf hx 0
  have he : (fun s : ℝ=>f (x+s • basisVec5 0))=fun _=>f x := funext fun s=>hInv s x hx
  rw [he] at h
  simpa using h.deriv.symm

lemma nativeScalarFlux_time_invariant5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {f : Vec5→ℝ}
    (hf : ContDiffOn ℝ ∞ f S.collarDomain5)
    (hInv : ∀ t : ℝ,∀ z∈S.collarDomain5,f (z+t • basisVec5 0)=f z)
    (hginv : ∀ t : ℝ,∀ z∈S.collarDomain5,g (z+t • basisVec5 0)=g z)
    (t : ℝ) {x : Vec5} (hx : x∈S.collarDomain5) (i : Fin 5) :
    nativeScalarFlux5 g f (x+t • basisVec5 0) i=nativeScalarFlux5 g f x i := by
  unfold nativeScalarFlux5 nativeMetricDensity5
  rw [hginv t x hx]
  simp_rw [pderiv5_time_invariant hf hInv t x hx]

lemma nativeScalarFlux_smooth5 {U : Set Vec5} (hu : IsOpen U) {g : Sym2Field5} {f : Vec5→ℝ}
    (hg : ∀ i j,ContDiffOn ℝ ∞ (fun z=>g z i j) U) (hf : ContDiffOn ℝ ∞ f U)
    (hd : ∀ z∈U,(g z).det≠0) (i : Fin 5) :
    ContDiffOn ℝ ∞ (fun z=>nativeScalarFlux5 g f z i) U :=
  (nativeMetricDensity_smooth5 hg hd).mul (ContDiffOn.sum fun j _=>
    (Coordinate.smooth_inv hg hd i j).mul (contDiffOn_pderiv5_of_isOpen hu hf j))

/-- Exact stationary scalar wave reduction on the actual time-zero
slice in the stationary chart. It does not assume axisymmetry of the
metric or field. The native stationary time flux has zero derivative. -/
theorem nativeStationaryScalar_divergence5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (hg : SatisfiesEinsteinVacuum5 g S.collarDomain5)
    (hT : IsKillingField5 (stationaryGen5 Ω₁ Ω₂) g S.collarDomain5)
    {f : Vec5→ℝ} (hf : ContDiffOn ℝ ∞ f S.collarDomain5)
    (hInv : ∀ t : ℝ,∀ z∈S.collarDomain5,f (z+t • basisVec5 0)=f z)
    {x : Vec5} (hx : x∈S.collarDomain5) :
    let G:=stationaryChartMetric5 Ω₁ Ω₂ g
    nativeMetricDensity5 G x*nativeScalarWave5 G f x=
      ∑ i : Fin 4,pderiv5 i.succ (fun z=>nativeScalarFlux5 G f z i.succ) x := by
  intro G
  have hG := stationaryChartMetric5_vacuum hg Ω₁ Ω₂
  have hs : ∀ z∈S.collarDomain5,(G z).IsSymm := fun z hz=>(hG.lorentzian z hz).isSymm
  have hd : ∀ z∈S.collarDomain5,(G z).det≠0 := fun z hz=>(hG.lorentzian z hz).det_neg.ne
  rw [nativeScalarWave_divergence5 S.isOpen_collarDomain5 hG.smooth hf hs hd hx,Fin.sum_univ_succ]
  have h0 := pderiv5_stationary_zero5 (nativeScalarFlux_smooth5 S.isOpen_collarDomain5 hG.smooth hf hd 0)
    (fun t z hz=>nativeScalarFlux_time_invariant5 hf hInv
      (fun t z hz=>stationaryChartMetric5_time_translation hg hT t hz) t hz 0) hx
  rw [h0,zero_add]

/-- The genuine change of radial integration density contributes one
first-order term. For D = ρ ∂ρ, the ordinary density divergence is
D F + F, whereas the logarithmic density divergence is D F. This
term must be retained in the reduced wave-transport error. -/
lemma radial_divergence_log_measure_correction5 {F : ℝ→ℝ} {ρ : ℝ}
    (hF : DifferentiableAt ℝ F ρ) :
    deriv (fun r=>r*F r) ρ=ρ*deriv F ρ+F ρ := by
  have h := (hasDerivAt_id ρ).mul hF.hasDerivAt
  change HasDerivAt (fun r=>r*F r) (1*F ρ+ρ*deriv F ρ) ρ at h
  rw [h.deriv]
  ring

/-- For either sign of nonzero radius the positive logarithmic
density is 1/|ρ|, and the correction above is the literal
divergence difference, not an assumed self-adjoint realization. -/
lemma radial_log_density_divergence5 {F : ℝ→ℝ} {ρ : ℝ}
    (hρ : ρ≠0) (hF : DifferentiableAt ℝ F ρ) :
    |ρ| * deriv (fun r=>|r|⁻¹ * (r*F r)) ρ=ρ*deriv F ρ := by
  rcases hρ.lt_or_gt with hneg | hpos
  · have he : (fun r=>|r|⁻¹ * (r*F r))=ᶠ[nhds ρ] fun r=>-F r := by
      filter_upwards [Iio_mem_nhds hneg] with r hr
      rw [abs_of_neg hr]
      field_simp [hr.ne]
    have hn := hF.hasDerivAt.neg
    change HasDerivAt (fun r=>-F r) (-deriv F ρ) ρ at hn
    rw [he.deriv_eq,hn.deriv,abs_of_neg hneg]
    ring
  · have he : (fun r=>|r|⁻¹ * (r*F r))=ᶠ[nhds ρ] F := by
      filter_upwards [Ioi_mem_nhds hpos] with r hr
      rw [abs_of_pos hr]
      field_simp [hr.ne']
    rw [he.deriv_eq,abs_of_pos hpos]

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
