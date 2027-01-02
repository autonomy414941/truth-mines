/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeStaticEigenCurrentSmooth
public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeStaticLocalRegularFrame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The genuine global sign-independent static current

A local unit eigenline section is chosen separately at each point.
The actual local sign-germ theorem makes the resulting weighted
current independent of those choices. No global unit eigenfield is
postulated or used. The native divergence theorem therefore applies
on the compact shell, with zero actual horizon flux. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle MeasureTheory
open scoped ContDiff Manifold Topology BigOperators ENNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence

namespace TruthMines.Results.StaticDeSitterSimpleRicciRigidity
variable {M : Type*} [TopologicalSpace M] [ChartedSpace HalfSpace3 M]
  [IsManifold I3 ∞ M]
local notation "Fld" => PseudoRiemannianMetric.TangentField I3 M

/-- A local smooth unit section near an explicitly specified point. -/
structure StaticLocalUnitLine (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) (p : M) where
  U : Set M
  nu : Fld
  open_set : IsOpen U
  mem_set : p ∈ U
  smooth : ContMDiffOn I3 I3.tangent ∞ (T% nu) U
  eigen : ∀ q ∈ U, S.g.form q (nu q) (nu q) = 1 ∧
    ∀ u, staticWeyl3 S q (nu q) u = staticWeylLargest S hgap q * S.g.form q (nu q) u

def staticLocalUnitLineAt (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) (p : M) : StaticLocalUnitLine S hgap p :=
  Classical.choice (by
    obtain ⟨U,nu,hU,hp,hn,he⟩ := staticWeyl_exists_local_unit_eigenline S hgap p
    exact ⟨⟨U,nu,hU,hp,hn,he⟩⟩)

/-- The literal VY field, now globally defined without choosing an
orientation of the distinguished eigenline. -/
def staticGlobalEigenCurrent (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) : Fld :=
  fun p => staticWeightedEigenCurrent S (staticLocalUnitLineAt S hgap p).nu
    (staticWeylLargest S hgap) p

theorem staticWeylLargest_pos (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) (p : M) : 0 < staticWeylLargest S hgap p :=
  (staticWeylLargest_root S hgap p).1

/-- On any local smooth unit section the chosen global field equals the
same weighted current, by the genuinely local sign equality. -/
theorem staticGlobalEigenCurrent_eq_local (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) {U : Set M} (hU : IsOpen U)
    (nu : Fld) (hnu : ContMDiffOn I3 I3.tangent ∞ (T% nu) U)
    (he : ∀ q ∈ U, S.g.form q (nu q) (nu q) = 1 ∧
      ∀ u, staticWeyl3 S q (nu q) u = staticWeylLargest S hgap q * S.g.form q (nu q) u)
    {p : M} (hp : p ∈ U) :
    staticGlobalEigenCurrent S hgap p =
      staticWeightedEigenCurrent S nu (staticWeylLargest S hgap) p := by
  let L := staticLocalUnitLineAt S hgap p
  have hn := (hnu p hp).contMDiffAt (hU.mem_nhds hp)
  have hL := (L.smooth p L.mem_set).contMDiffAt (L.open_set.mem_nhds L.mem_set)
  have hv : ∀ᶠ q in 𝓝 p, S.g.form q (nu q) (nu q) = 1 ∧
      S.g.form q (L.nu q) (L.nu q) = 1 ∧
      (∀ u, staticWeyl3 S q (nu q) u = staticWeylLargest S hgap q * S.g.form q (nu q) u) ∧
      (∀ u, staticWeyl3 S q (L.nu q) u = staticWeylLargest S hgap q * S.g.form q (L.nu q) u) := by
    filter_upwards [hU.mem_nhds hp, L.open_set.mem_nhds L.mem_set] with q hq hqL
    exact ⟨(he q hq).1,(L.eigen q hqL).1,(he q hq).2,(L.eigen q hqL).2⟩
  have hsign := staticWeyl_unit_sections_eventually_sign S hgap p nu L.nu hn hL hv
  exact staticWeightedEigenCurrent_congr_sign_germ S L.nu nu (staticWeylLargest S hgap)
    (hL.mdifferentiableAt (by simp)) (hn.mdifferentiableAt (by simp)) hsign

theorem staticGlobalEigenCurrent_smooth (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) :
    ContMDiff I3 I3.tangent ∞ (T% (staticGlobalEigenCurrent S hgap)) := by
  intro p
  let L := staticLocalUnitLineAt S hgap p
  have h := staticWeightedEigenCurrent_smoothAt S L.open_set L.mem_set L.nu
    (staticWeylLargest S hgap) L.smooth (staticWeylLargest_smooth S hgap).contMDiffOn
    (staticWeylLargest_pos S hgap p)
  apply h.congr_of_eventuallyEq
  filter_upwards [L.open_set.mem_nhds L.mem_set] with q hq
  have he := staticGlobalEigenCurrent_eq_local S hgap L.open_set L.nu L.smooth L.eigen hq
  change (⟨q,staticGlobalEigenCurrent S hgap q⟩ : TangentBundle I3 M) = _
  rw [he]

theorem staticGlobalEigenCurrent_boundary_zero (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) {p : M} (hp : p ∈ I3.boundary M) :
    staticGlobalEigenCurrent S hgap p = 0 := by
  let L := staticLocalUnitLineAt S hgap p
  exact staticWeightedEigenCurrent_boundary_zero S hgap hp L.nu (staticWeylLargest S hgap)
    (staticWeylLargest_pos S hgap p) (L.eigen p L.mem_set).1 (L.eigen p L.mem_set).2

private theorem weightedCurrent_eigenvalue_germ (S : CompactOrientedStaticDeSitterTriple M)
    (nu : Fld) (f g : M → ℝ) {p : M} (he : f =ᶠ[𝓝 p] g) :
    staticWeightedEigenCurrent S nu f p = staticWeightedEigenCurrent S nu g p := by
  have hh : riemannianGrad S.g f p = riemannianGrad S.g g p := by
    apply (S.g.musical p).injective
    ext u
    change S.g.form p (riemannianGrad S.g f p) u = S.g.form p (riemannianGrad S.g g p) u
    rw [riemannianGrad_pair, riemannianGrad_pair,
      show mvfderiv I3 f p = mvfderiv I3 g p from he.mfderiv_eq]
  unfold staticWeightedEigenCurrent
  rw [hh, he.eq_of_nhds]

theorem staticGlobalEigenCurrent_eq_frame (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) {U : Set M} (hU : IsOpen U)
    (F : StaticWeylFrame S U) (he : ∀ q ∈ U, ∀ i, F.ell i q = staticWeylValues S hgap q i)
    {p : M} (hp : p ∈ U) :
    staticGlobalEigenCurrent S hgap p = staticWeightedEigenCurrent S (F.e 0) (F.ell 0) p := by
  have htop (q : M) (hq : q ∈ U) : F.ell 0 q = staticWeylLargest S hgap q :=
    (he q hq 0).trans (staticWeylValues_zero S hgap q)
  rw [staticGlobalEigenCurrent_eq_local S hgap hU (F.e 0) (F.smooth 0) (fun q hq =>
    ⟨by simpa using F.orthonormal q hq 0 0, fun u => (F.eigen q hq 0 u).trans
      (by rw [htop q hq])⟩) hp]
  apply weightedCurrent_eigenvalue_germ
  filter_upwards [hU.mem_nhds hp] with q hq
  exact (htop q hq).symm

/-- The genuine divergence agrees with the eigenframe formula wherever an
actual smooth regular eigenframe is defined. -/
theorem staticGlobalEigenCurrent_expansion_eq_frame
    (S : CompactOrientedStaticDeSitterTriple M) (hgap : HasSimpleLeastRicciSpectrum S)
    {U : Set M} (hU : IsOpen U) (F : StaticWeylFrame S U)
    (he : ∀ q ∈ U, ∀ i, F.ell i q = staticWeylValues S hgap q i)
    {p : M} (hp : p ∈ U) :
    NullOptics.expansion S.cov (staticGlobalEigenCurrent S hgap) p =
      NullOptics.expansion S.cov (staticWeightedEigenCurrent S (F.e 0) (F.ell 0)) p := by
  have he₀ : 0 < F.ell 0 p := by rw [he p hp 0, staticWeylValues_zero]; exact staticWeylLargest_pos S hgap p
  apply staticExpansion_congr_germ S
  · exact (staticGlobalEigenCurrent_smooth S hgap p).mdifferentiableAt (by simp)
  · exact (staticWeightedEigenCurrent_smoothAt S hU hp _ _ (F.smooth 0)
      (F.ell_smooth hU 0) he₀).mdifferentiableAt (by simp)
  · filter_upwards [hU.mem_nhds hp] with q hq
    exact staticGlobalEigenCurrent_eq_frame S hgap hU F he hq

theorem staticGlobalEigenCurrent_expansion_nonneg_regular
    (S : CompactOrientedStaticDeSitterTriple M) (hgap : HasSimpleLeastRicciSpectrum S)
    {p : M} (hp : p∈staticWeylStrictSet S hgap ∪ staticWeylRepeatedOpenSet S hgap)
    (hi : p ∈ I3.interior M) :
    0 ≤ NullOptics.expansion S.cov (staticGlobalEigenCurrent S hgap) p := by
  obtain ⟨U,hU,hpU,F,he⟩ := staticWeyl_exists_regular_frame S hgap hp
  rw [staticGlobalEigenCurrent_expansion_eq_frame S hgap hU F he hpU]
  obtain ⟨E,h₀,h₁,h₂,_,_,_,_,_⟩ := staticWeylValues_eigenbasis S hgap p
  apply F.eigenCurrent_divergence_nonneg hU hpU (S.V_pos_interior p hi)
  · simpa only [he p hpU] using h₀
  · simpa only [he p hpU] using h₁.le
  · simpa only [he p hpU] using h₂.trans h₁.le

theorem staticGlobalEigenCurrent_expansion_pos_strict
    (S : CompactOrientedStaticDeSitterTriple M) (hgap : HasSimpleLeastRicciSpectrum S)
    {p : M} (hp : p∈staticWeylStrictSet S hgap) (hi : p ∈ I3.interior M) :
    0 < NullOptics.expansion S.cov (staticGlobalEigenCurrent S hgap) p := by
  obtain ⟨U,hU,hpU,F,he⟩ := staticWeyl_exists_regular_frame S hgap (Or.inl hp)
  rw [staticGlobalEigenCurrent_expansion_eq_frame S hgap hU F he hpU]
  obtain ⟨E,h₀,h₁,h₂,_,hD,_,_,_⟩ := staticWeylValues_eigenbasis S hgap p
  have hpos : 0 < staticWeylDiscriminant S hgap p := hp
  rw [hD] at hpos
  have hlt : staticWeylValues S hgap p 2 < staticWeylValues S hgap p 1 := by
    by_contra! h
    have heq := le_antisymm h₂ h
    simp [heq] at hpos
  apply F.eigenCurrent_divergence_pos hU hpU (S.V_pos_interior p hi)
  · simpa only [he p hpU] using h₀
  · simpa only [he p hpU] using h₁.le
  · simpa only [he p hpU] using hlt

theorem staticGlobalEigenCurrent_expansion_continuous
    (S : CompactOrientedStaticDeSitterTriple M) (hgap : HasSimpleLeastRicciSpectrum S) :
    Continuous (NullOptics.expansion S.cov (staticGlobalEigenCurrent S hgap)) :=
  (contMDiffOn_univ.mp (staticExpansion_smoothOn S isOpen_univ _
    (staticGlobalEigenCurrent_smooth S hgap).contMDiffOn)).continuous

/-- Nonnegativity holds on the whole closed shell by continuity and the
genuine dense union of regular spectral loci in the dense interior. -/
theorem staticGlobalEigenCurrent_expansion_nonneg
    (S : CompactOrientedStaticDeSitterTriple M) (hgap : HasSimpleLeastRicciSpectrum S)
    (p : M) :
    0 ≤ NullOptics.expansion S.cov (staticGlobalEigenCurrent S hgap) p := by
  let R := staticWeylStrictSet S hgap ∪ staticWeylRepeatedOpenSet S hgap
  have hr : Dense R := staticWeyl_regular_dense S hgap
  have hi : Dense (I3.interior M) := (admissibleModel_halfSpace (m := 2) (N := M)).dense_interior
  have ho : IsOpen R := (staticWeylStrictSet_open S hgap).union (staticWeylRepeatedOpenSet_open S hgap)
  have hd := hr.inter_of_isOpen_left hi ho
  exact closure_minimal (fun q hq => staticGlobalEigenCurrent_expansion_nonneg_regular S hgap hq.1 hq.2)
    (isClosed_le continuous_const (staticGlobalEigenCurrent_expansion_continuous S hgap)) (hd p)

section Integral
variable [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]

/-- The actual global divergence theorem with the genuine zero boundary
current, not a formal cancellation of unrelated fluxes. -/
theorem staticGlobalEigenCurrent_integral_zero
    (S : CompactOrientedStaticDeSitterTriple M) (hgap : HasSimpleLeastRicciSpectrum S) :
    ∫ p, NullOptics.expansion S.cov (staticGlobalEigenCurrent S hgap) p ∂metricVolumeMeasure S.g = 0 := by
  rw [global_divergence_theorem_of_leviCivita S.g
    (hasNonNullBoundary_of_isRiemannian S.g S.riemannian) S.cov S.cov_compatible S.cov_torsionFree
    ((staticGlobalEigenCurrent_smooth S hgap).of_le (by simp))]
  have he : (fun p => boundarySign S.g p * S.g.form p (staticGlobalEigenCurrent S hgap p)
      (outwardUnitNormal S.g p)) =ᵐ[boundaryMeasure S.g] fun _ => 0 := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun p hp => ?_) (boundaryMeasure_compl_boundary S.g)
    intro hp'
    exact hp (by rw [staticGlobalEigenCurrent_boundary_zero S hgap hp']; simp)
  rw [integral_congr_ae he, integral_zero]

end Integral
end TruthMines.Results.StaticDeSitterSimpleRicciRigidity
