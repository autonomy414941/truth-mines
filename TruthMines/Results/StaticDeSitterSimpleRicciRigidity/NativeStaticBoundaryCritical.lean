/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeStaticBoundaryConcircular
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! # Critical points of the actual concircular horizon field

On each actual connected horizon component, the energy first integral
has the strictly concave dependence on the positive reciprocal (u).
The explicit energy difference yields the strict signs at every
nonconstant critical extremum, without assuming a polar representation.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle FiberBundle
open scoped ContDiff Manifold Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.StaticDeSitterSimpleRicciRigidity
variable {M : Type*} [TopologicalSpace M] [ChartedSpace HalfSpace3 M]
  [IsManifold I3 ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
local notation "Euc2" => StaticBoundaryEuc
local notation "I2" => StaticBoundaryModel
local notation "H" => StaticBoundary M

/-- Literal first integral difference, with a strictly positive
quadratic remainder on the actual attained positive values. -/
theorem staticBoundaryReciprocal_energy_difference
    (S : CompactOrientedStaticDeSitterTriple M) (hgap : HasSimpleLeastRicciSpectrum S)
    {p q : H} (hq : q ∈ connectedComponent p) :
    let u := staticBoundaryReciprocal S hgap
    let ψ := staticBoundaryReciprocalHalfLap S hgap
    let E := staticBoundaryReciprocalEnergy S hgap
    E q - E p = 2*ψ p*(u q-u p) -
      (S.Λ/3+1/(u q*(u p)^2))*(u q-u p)^2 := by
  let u := staticBoundaryReciprocal S hgap
  let ψ := staticBoundaryReciprocalHalfLap S hgap
  let E := staticBoundaryReciprocalEnergy S hgap
  let A := staticBoundaryReciprocalFirst S hgap
  obtain ⟨hA,hB⟩ := staticBoundaryReciprocal_component_integrals S hgap p q hq
  change A q=A p at hA
  change E q-2*A q*u q+S.Λ/3*u q^2+(u q)⁻¹ =
    E p-2*A p*u p+S.Λ/3*u p^2+(u p)⁻¹ at hB
  rw [hA] at hB
  change E q-E p=_
  calc
    E q-E p = 2*A p*(u q-u p)-S.Λ/3*(u q^2-u p^2)-
        ((u q)⁻¹-(u p)⁻¹) := by linarith only [hB]
    _ = _ := by
      change 2*(ψ p+S.Λ/3*u p-1/(2*(u p)^2))*(u q-u p)-
        S.Λ/3*(u q^2-u p^2)-((u q)⁻¹-(u p)⁻¹) =
        2*ψ p*(u q-u p)-(S.Λ/3+1/(u q*(u p)^2))*(u q-u p)^2
      have hp : u p ≠ 0 := (staticBoundaryReciprocal_positive S hgap p).ne'
      have hq' : u q ≠ 0 := (staticBoundaryReciprocal_positive S hgap q).ne'
      field_simp [hp,hq']
      ring

/-- An actual critical point in a nonconstant connected component
has a nonzero half-Laplacian, with its sign determined by any different
attained value. -/
theorem staticBoundaryReciprocal_critical_sign
    (S : CompactOrientedStaticDeSitterTriple M) (hgap : HasSimpleLeastRicciSpectrum S)
    {p q : H} (hq : q ∈ connectedComponent p)
    (hc : staticBoundaryReciprocalEnergy S hgap p=0)
    (hne : staticBoundaryReciprocal S hgap q ≠ staticBoundaryReciprocal S hgap p) :
    0 < staticBoundaryReciprocalHalfLap S hgap p *
      (staticBoundaryReciprocal S hgap q-staticBoundaryReciprocal S hgap p) := by
  have he := staticBoundaryReciprocal_energy_difference S hgap hq
  dsimp only at he
  rw [hc,sub_zero] at he
  have hE := staticBoundaryReciprocalEnergy_nonneg S hgap q
  have hpos : 0 < S.Λ/3+1/(staticBoundaryReciprocal S hgap q *
      (staticBoundaryReciprocal S hgap p)^2) := by
    have h1 := S.hΛ
    have h2 := staticBoundaryReciprocal_positive S hgap q
    have h3 := staticBoundaryReciprocal_positive S hgap p
    positivity
  have hs := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  have hprod := mul_pos hpos hs
  linarith only [he,hE,hprod]

theorem staticBoundaryReciprocal_critical_nondegenerate
    (S : CompactOrientedStaticDeSitterTriple M) (hgap : HasSimpleLeastRicciSpectrum S)
    (p : H) (hc : staticBoundaryReciprocalEnergy S hgap p=0)
    (hne : ∃ q ∈ connectedComponent p,
      staticBoundaryReciprocal S hgap q ≠ staticBoundaryReciprocal S hgap p) :
    staticBoundaryReciprocalHalfLap S hgap p ≠ 0 := by
  obtain ⟨q,hq,hn⟩ := hne
  have h := staticBoundaryReciprocal_critical_sign S hgap hq hc hn
  intro hz
  rw [hz,zero_mul] at h
  exact (lt_irrefl 0 h)

omit [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M] in
theorem staticBoundaryReciprocalEnergy_eq_zero_iff_differential
    (S : CompactOrientedStaticDeSitterTriple M) (hgap : HasSimpleLeastRicciSpectrum S)
    (p : H) : staticBoundaryReciprocalEnergy S hgap p=0 ↔
      mfderiv I2 𝓘(ℝ,ℝ) (staticBoundaryReciprocal S hgap) p=0 := by
  let g := staticBoundaryMetric S
  let u := staticBoundaryReciprocal S hgap
  let G := staticBoundaryGrad g u p
  rw [staticBoundaryReciprocalEnergy_eq_zero]
  change G=0 ↔ mfderiv I2 𝓘(ℝ,ℝ) u p=0
  constructor
  · intro h
    ext v
    have he := staticBoundaryGrad_pair g u p v
    change g.form p G v=mfderiv I2 𝓘(ℝ,ℝ) u p v at he
    rw [h,map_zero,zero_apply] at he
    exact he.symm
  · intro h
    apply g.eq_of_form_eq
    intro v
    have he := staticBoundaryGrad_pair g u p v
    change g.form p G v=mfderiv I2 𝓘(ℝ,ℝ) u p v at he
    rw [h,zero_apply] at he
    simpa only [map_zero,zero_apply] using he

omit [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M] in
private theorem staticBoundary_localMin_differential_zero {u : H → ℝ} {p : H}
    (hu : MDifferentiableAt I2 𝓘(ℝ,ℝ) u p) (hm : IsLocalMin u p) :
    mfderiv I2 𝓘(ℝ,ℝ) u p=0 := by
  let c := staticBoundaryChart p
  have hc : c ∈ IsManifold.maximalAtlas I2 ∞ H := IsManifold.chart_mem_maximalAtlas p
  have hp : p∈c.source := staticBoundaryChart_mem p
  have ht : c p∈c.target := c.map_source hp
  let f := u ∘ c.symm
  have hs := contMDiffAt_symm_of_mem_maximalAtlas hc ht
  have hsp := c.left_inv hp
  have hfun : IsLocalMin f (c p) := by
    change ∀ᶠ y in 𝓝 (c p), u (c.symm (c p)) ≤ u (c.symm y)
    rw [hsp]
    change ∀ᶠ q in 𝓝 p, u p≤u q at hm
    exact (hsp ▸ hs.continuousAt.tendsto).eventually hm
  have hfd : mfderiv I2 𝓘(ℝ,ℝ) f (c p)=0 := by
    rw [mfderiv_eq_fderiv]
    exact hfun.fderiv_eq_zero
  have hu' : MDifferentiableAt I2 𝓘(ℝ,ℝ) u (c.symm (c p)) := by rw [hsp]; exact hu
  have hf : MDifferentiableAt I2 𝓘(ℝ,ℝ) f (c p) :=
    hu'.comp (c p) (hs.mdifferentiableAt (by simp))
  have hcomp : f ∘ c =ᶠ[𝓝 p] u := by
    filter_upwards [c.open_source.mem_nhds hp] with q hq
    exact congrArg u (c.left_inv hq)
  change mvfderiv I2 u p=0
  have hfd' : mvfderiv I2 f (c p)=0 := by unfold mvfderiv; rw [hfd]; simp
  rw [← show mvfderiv I2 (f ∘ c) p = mvfderiv I2 u p from hcomp.mfderiv_eq,
    mvfderiv_comp p hf ((contMDiffAt_of_mem_maximalAtlas hc hp).mdifferentiableAt (by simp)),
    hfd',ContinuousLinearMap.zero_comp]

omit [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M] in
theorem staticBoundaryReciprocalEnergy_zero_of_localMin
    (S : CompactOrientedStaticDeSitterTriple M) (hgap : HasSimpleLeastRicciSpectrum S)
    {p : H} (h : IsLocalMin (staticBoundaryReciprocal S hgap) p) :
    staticBoundaryReciprocalEnergy S hgap p=0 :=
  (staticBoundaryReciprocalEnergy_eq_zero_iff_differential S hgap p).2
    (staticBoundary_localMin_differential_zero
      ((staticBoundaryReciprocal_smooth S hgap p).mdifferentiableAt (by simp)) h)

omit [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M] in
theorem staticBoundaryReciprocalEnergy_zero_of_localMax
    (S : CompactOrientedStaticDeSitterTriple M) (hgap : HasSimpleLeastRicciSpectrum S)
    {p : H} (h : IsLocalMax (staticBoundaryReciprocal S hgap) p) :
    staticBoundaryReciprocalEnergy S hgap p=0 := by
  let u := staticBoundaryReciprocal S hgap
  have hu := (staticBoundaryReciprocal_smooth S hgap p).mdifferentiableAt (by simp)
  have hmin : IsLocalMin (-u) p := by
    change ∀ᶠ q in 𝓝 p, -u p≤-u q
    change ∀ᶠ q in 𝓝 p, u q≤u p at h
    exact h.mono fun q hq => neg_le_neg hq
  have hz := staticBoundary_localMin_differential_zero hu.neg hmin
  apply (staticBoundaryReciprocalEnergy_eq_zero_iff_differential S hgap p).2
  apply ContinuousLinearMap.ext
  intro v
  have ht : mvfderiv I2 (-u) p v=0 := by
    change mfderiv I2 𝓘(ℝ,ℝ) (-u) p v=0
    rw [hz,zero_apply]
  rw [mvfderiv_neg,neg_apply] at ht
  exact neg_eq_zero.mp ht

/-- Strict signs at an actual minimum and maximum of a nonconstant
connected horizon component. The manifold critical condition is derived
in its genuine chart. -/
theorem staticBoundaryReciprocal_component_extrema_signs
    (S : CompactOrientedStaticDeSitterTriple M) (hgap : HasSimpleLeastRicciSpectrum S)
    {p q : H} (hq : q∈connectedComponent p)
    (hmin : ∀x∈connectedComponent p, staticBoundaryReciprocal S hgap p≤staticBoundaryReciprocal S hgap x)
    (hmax : ∀x∈connectedComponent p, staticBoundaryReciprocal S hgap x≤staticBoundaryReciprocal S hgap q)
    (hlt : staticBoundaryReciprocal S hgap p<staticBoundaryReciprocal S hgap q) :
    staticBoundaryReciprocalEnergy S hgap p=0 ∧
    staticBoundaryReciprocalEnergy S hgap q=0 ∧
    0<staticBoundaryReciprocalHalfLap S hgap p ∧
    staticBoundaryReciprocalHalfLap S hgap q<0 := by
  let : LocallyConnectedSpace H := ChartedSpace.locallyConnectedSpace Euc2 H
  have hpN : connectedComponent p∈𝓝 p := isOpen_connectedComponent.mem_nhds mem_connectedComponent
  have hqN : connectedComponent p∈𝓝 q := isOpen_connectedComponent.mem_nhds hq
  have hml : IsLocalMin (staticBoundaryReciprocal S hgap) p := (show ∀ᶠ x in 𝓝 p, x∈connectedComponent p from hpN).mono hmin
  have hMl : IsLocalMax (staticBoundaryReciprocal S hgap) q := (show ∀ᶠ x in 𝓝 q, x∈connectedComponent p from hqN).mono hmax
  have he₁ := staticBoundaryReciprocalEnergy_zero_of_localMin S hgap hml
  have he₂ := staticBoundaryReciprocalEnergy_zero_of_localMax S hgap hMl
  have hp : p∈connectedComponent q := by rw [← connectedComponent_eq hq]; exact mem_connectedComponent
  have hs₁ := staticBoundaryReciprocal_critical_sign S hgap hq he₁ hlt.ne'
  have hs₂ := staticBoundaryReciprocal_critical_sign S hgap hp he₂ hlt.ne
  exact ⟨he₁,he₂,(mul_pos_iff.mp hs₁).resolve_right
    (fun h => (not_lt_of_ge (sub_nonneg.mpr hlt.le)) h.2) |>.1,
    ((mul_pos_iff.mp hs₂).resolve_left
      (fun h => (not_lt_of_ge (sub_nonpos.mpr hlt.le)) h.2)).1⟩

end TruthMines.Results.StaticDeSitterSimpleRicciRigidity
