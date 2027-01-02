/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeStaticWeylSmoothSpectrum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The genuine smooth simple eigenline of the static signed Weyl form -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle FiberBundle
open scoped ContDiff Manifold Topology BigOperators Matrix
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence

namespace TruthMines.Results.StaticDeSitterSimpleRicciRigidity
variable {M : Type*} [TopologicalSpace M] [ChartedSpace HalfSpace3 M]
  [IsManifold I3 ∞ M]
local notation "Fld" => PseudoRiemannianMetric.TangentField I3 M

omit [IsManifold I3 ∞ M] in
theorem staticChartBasis_repr (e : OpenPartialHomeomorph M HalfSpace3)
    (he : e ∈ IsManifold.maximalAtlas I3 ∞ M) {p : M} (hp : p ∈ e.source)
    (w : TangentSpace I3 p) (i : Fin 3) :
    (chartBasis he hp).repr w i =
      (show Euc3 from mfderiv I3 𝓘(ℝ, Euc3) (e.extend I3) p w) i := by
  change ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map
    (chartCoordEquiv he hp).symm.toLinearEquiv).repr w i = _
  rw [Module.Basis.map_repr]
  change (EuclideanSpace.basisFun (Fin 3) ℝ).repr ((chartCoordEquiv he hp) w) i = _
  rw [EuclideanSpace.basisFun_repr]
  rfl

/-- Applying the raised Weyl tensor to a smooth section is smooth, including
at the boundary, by genuine coordinate components in a native chart. -/
theorem staticWeylSharp_smoothAt (S : CompactOrientedStaticDeSitterTriple M)
    (X : Fld) (p : M) (hX : ContMDiffAt I3 I3.tangent ∞ (T% X) p) :
    ContMDiffAt I3 I3.tangent ∞ (T% (fun q => staticWeylSharp S q (X q))) p := by
  let e := chartAt HalfSpace3 p
  have he : e ∈ IsManifold.maximalAtlas I3 ∞ M := IsManifold.chart_mem_maximalAtlas p
  have hp : p ∈ e.source := mem_chart_source HalfSpace3 p
  let F (i : Fin 3) := staticChartField e (EuclideanSpace.single i 1)
  let c (i : Fin 3) (q : M) := ∑ j, staticChartWeylSharp S e q i j * staticChartVectorCoord e X q j
  have hx := staticChartVectorCoord_smoothAt e he hp X hX
  have hc (i : Fin 3) : ContMDiffAt I3 𝓘(ℝ,ℝ) ∞ (c i) p := by
    apply ContMDiffAt.sum
    intro j _
    let L : Euc3 →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Fin 3 => ℝ) j
    exact (staticChartWeylSharp_smoothAt S e he hp i j).mul
      (L.contDiff.contMDiff.contMDiffAt.comp p hx)
  have h := ContMDiffAt.sum_section (s := Finset.univ) (t := fun i => c i • F i)
    (fun i _ => (hc i).smul_section (staticChartField_smooth e he _ hp))
  apply h.congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds hp] with q hq
  congr 1
  let B := chartBasis he hq
  change staticWeylSharp S q (X q) = ∑ i, c i q • F i q
  have hF (i : Fin 3) : F i q = B i := staticChartField_basis e he hq i
  have hc' (i : Fin 3) : c i q = B.repr (staticWeylSharp S q (X q)) i := by
    dsimp only [c]
    rw [staticChartWeylSharp_eq_toMatrix S e he hq]
    have hm := congrFun (LinearMap.toMatrix_mulVec_repr B B (staticWeylSharp S q) (X q)) i
    change (∑ j, LinearMap.toMatrix B B (staticWeylSharp S q) i j *
      B.repr (X q) j) = B.repr (staticWeylSharp S q (X q)) i at hm
    change (∑ j, LinearMap.toMatrix B B (staticWeylSharp S q) i j *
      staticChartVectorCoord e X q j) = _
    convert hm using 1
    apply Finset.sum_congr rfl
    intro j _
    rw [staticChartBasis_repr e he hq (X q) j]
    rfl
  simp only [hc', hF]
  exact (B.sum_repr _).symm

/-- Basis-independent polynomial spectral projection onto the simple
largest eigenspace. The denominator is its characteristic derivative. -/
def staticWeylProjector (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) (p : M) : TangentSpace I3 p →ₗ[ℝ] TangentSpace I3 p :=
  let a := staticWeylLargest S hgap p
  let A := staticWeylCubicA S p
  (3*a^2-A)⁻¹ • ((staticWeylSharp S p)^2 + a • staticWeylSharp S p + (a^2-A) • 1)

theorem staticWeylProjector_eigenbasis (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) (p : M) :
    ∃ (b c : ℝ) (E : Module.Basis (Fin 3) ℝ (TangentSpace I3 p)),
      (∀ i j, S.g.form p (E i) (E j) = if i = j then 1 else 0) ∧
      (∀ i, staticWeylSharp S p (E i) = (![staticWeylLargest S hgap p,b,c] i) • E i) ∧
      (∀ i, staticWeylProjector S hgap p (E i) = if i = 0 then E i else 0) := by
  obtain ⟨b,c,E,ha,hba,hcb,hsum,hg,hE⟩ := staticWeylLargest_eigenbasis S hgap p
  let a := staticWeylLargest S hgap p
  let A := staticWeylCubicA S p
  obtain ⟨hA,_⟩ := staticWeylCubic_coefficients S p E a b c hE
  have hd : 3*a^2-A ≠ 0 := (staticWeylLargest_root S hgap p).2.2.1.ne'
  refine ⟨b,c,E,hg,hE,?_⟩
  intro i
  have hi : staticWeylSharp S p (E i) = (![a,b,c] i) • E i := hE i
  have eq : staticWeylProjector S hgap p (E i) =
      ((3*a^2-A)⁻¹ * ((![a,b,c] i)^2 + a*(![a,b,c] i) + (a^2-A))) • E i := by
    change ((3*a^2-A)⁻¹ • ((staticWeylSharp S p)^2 + a • staticWeylSharp S p +
      (a^2-A) • 1) : TangentSpace I3 p →ₗ[ℝ] TangentSpace I3 p) (E i) = _
    rw [pow_two]
    simp only [LinearMap.smul_apply, LinearMap.add_apply, Module.End.mul_apply,
      Module.End.one_apply, hi, map_smul, smul_smul, ← add_smul, pow_two]
  rw [eq]
  have hb0 : b^2 + a*b + (a^2-A) = 0 := by
    change b^2+a*b+(a^2-staticWeylCubicA S p)=0
    rw [hA]
    have hc : c = -a-b := by linarith
    rw [hc]
    ring
  have hc0 : c^2 + a*c + (a^2-A) = 0 := by
    change c^2+a*c+(a^2-staticWeylCubicA S p)=0
    rw [hA]
    have hb : b = -a-c := by linarith
    rw [hb]
    ring
  fin_cases i
  · change ((3*a^2-A)⁻¹ * (a^2+a*a+(a^2-A))) • E 0 = E 0
    rw [show a^2+a*a+(a^2-A)=3*a^2-A by ring, inv_mul_cancel₀ hd, one_smul]
  · change ((3*a^2-A)⁻¹ * (b^2+a*b+(a^2-A))) • E 1 = 0
    rw [hb0, mul_zero, zero_smul]
  · change ((3*a^2-A)⁻¹ * (c^2+a*c+(a^2-A))) • E 2 = 0
    rw [hc0, mul_zero, zero_smul]

theorem staticWeylProjector_image_eigen (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) (p : M) (u : TangentSpace I3 p) :
    staticWeylSharp S p (staticWeylProjector S hgap p u) =
      staticWeylLargest S hgap p • staticWeylProjector S hgap p u := by
  obtain ⟨b,c,E,_,hE,hP⟩ := staticWeylProjector_eigenbasis S hgap p
  rw [← E.sum_repr u]
  simp only [map_sum, map_smul, Finset.smul_sum, hP]
  apply Finset.sum_congr rfl
  intro i _
  fin_cases i
  · change (E.repr u 0) • staticWeylSharp S p (E 0) =
      staticWeylLargest S hgap p • ((E.repr u 0) • E 0)
    rw [hE 0]
    change (E.repr u 0) • (staticWeylLargest S hgap p • E 0) =
      staticWeylLargest S hgap p • ((E.repr u 0) • E 0)
    rw [smul_comm]
  · simp
  · simp

theorem staticWeylProjector_smoothAt (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) (X : Fld) (p : M)
    (hX : ContMDiffAt I3 I3.tangent ∞ (T% X) p) :
    ContMDiffAt I3 I3.tangent ∞ (T% (fun q => staticWeylProjector S hgap q (X q))) p := by
  let a := staticWeylLargest S hgap
  let A := staticWeylCubicA S
  let W : Fld → Fld := fun Y q => staticWeylSharp S q (Y q)
  have ha := staticWeylLargest_smooth S hgap p
  have hA := staticWeylCubicA_smooth S p
  have hd : (3*a p^2-A p) ≠ 0 := (staticWeylLargest_root S hgap p).2.2.1.ne'
  have hp2 := ha.mul ha
  have hden : ContMDiffAt I3 𝓘(ℝ,ℝ) ∞ (fun q => (3*a q^2-A q)⁻¹) p := by
    have hD : ContMDiffAt I3 𝓘(ℝ,ℝ) ∞ (fun q => 3*a q^2-A q) p := by
      simpa only [pow_two, a, A, Pi.mul_apply] using (contMDiffAt_const.mul hp2).sub hA
    exact hD.inv₀ hd
  have hW := staticWeylSharp_smoothAt S X p hX
  have hWW := staticWeylSharp_smoothAt S (W X) p hW
  have hscalar : ContMDiffAt I3 𝓘(ℝ,ℝ) ∞ (fun q => a q^2-A q) p := by
    simpa only [pow_two, a, A, Pi.mul_apply] using hp2.sub hA
  have ht := hden.smul_section ((hWW.add_section (ha.smul_section hW)).add_section
    (hscalar.smul_section hX))
  exact ht

/-- Every point, including every horizon point, has an actual smooth unit
section of the simple Weyl eigenline. No global orientation is assumed. -/
theorem staticWeyl_exists_local_unit_eigenline (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) (p : M) :
    ∃ (U : Set M) (ν : Fld), IsOpen U ∧ p ∈ U ∧
      ContMDiffOn I3 I3.tangent ∞ (T% ν) U ∧
      ∀ q ∈ U, S.g.form q (ν q) (ν q) = 1 ∧
        ∀ u, staticWeyl3 S q (ν q) u = staticWeylLargest S hgap q * S.g.form q (ν q) u := by
  obtain ⟨b,c,E,hg,hE,hP⟩ := staticWeylProjector_eigenbasis S hgap p
  let e := chartAt HalfSpace3 p
  have he : e ∈ IsManifold.maximalAtlas I3 ∞ M := IsManifold.chart_mem_maximalAtlas p
  have hp : p ∈ e.source := mem_chart_source HalfSpace3 p
  let X := staticChartField e (mfderiv I3 𝓘(ℝ, Euc3) (e.extend I3) p (E 0))
  let Z : Fld := fun q => staticWeylProjector S hgap q (X q)
  have hz (q : M) (hq : q ∈ e.source) : ContMDiffAt I3 I3.tangent ∞ (T% Z) q :=
    staticWeylProjector_smoothAt S hgap X q (staticChartField_smooth e he _ hq)
  have hZp : Z p = E 0 := by
    change staticWeylProjector S hgap p (X p) = E 0
    rw [show X p = E 0 from staticChartField_rev e he hp _, hP]
    simp
  let N : M → ℝ := fun q => S.g.form q (Z q) (Z q)
  have hNp : N p = 1 := by change S.g.form p (Z p) (Z p)=1; rw [hZp,hg]; simp
  have hNs (q : M) (hq : q ∈ e.source) : ContMDiffAt I3 𝓘(ℝ,ℝ) ∞ N q :=
    staticMetric_pair_smoothAt S Z Z q (hz q hq) (hz q hq)
  have hpos : ∀ᶠ q in 𝓝 p, 0 < N q :=
    (hNs p hp).continuousAt.eventually (IsOpen.mem_nhds isOpen_Ioi (by simp [hNp]))
  obtain ⟨U,hsub,hU,hpU⟩ := mem_nhds_iff.mp
    ((show ∀ᶠ q in 𝓝 p, q ∈ e.source from e.open_source.mem_nhds hp).and hpos)
  let ν : Fld := fun q => (Real.sqrt (N q))⁻¹ • Z q
  refine ⟨U,ν,hU,hpU,?_,?_⟩
  · intro q hq
    have hq' : q ∈ e.source ∧ 0 < N q := hsub hq
    have hsq : ContMDiffAt I3 𝓘(ℝ,ℝ) ∞ (fun z => Real.sqrt (N z)) q :=
      (Real.contDiffAt_sqrt hq'.2.ne').contMDiffAt.comp q (hNs q hq'.1)
    have hinv := hsq.inv₀ (Real.sqrt_pos.2 hq'.2).ne'
    exact (hinv.smul_section (hz q hq'.1)).contMDiffWithinAt
  · intro q hq
    have hq' : q ∈ e.source ∧ 0 < N q := hsub hq
    have hs : Real.sqrt (N q) ≠ 0 := (Real.sqrt_pos.2 hq'.2).ne'
    have hnorm : (Real.sqrt (N q))^2 = N q := Real.sq_sqrt hq'.2.le
    refine ⟨?_,?_⟩
    · change S.g.form q ((Real.sqrt (N q))⁻¹ • Z q) ((Real.sqrt (N q))⁻¹ • Z q)=1
      simp only [map_smul, smul_apply, smul_eq_mul]
      change (Real.sqrt (N q))⁻¹ * ((Real.sqrt (N q))⁻¹ * N q) = 1
      field_simp
      exact hnorm.symm
    · apply (staticWeylSharp_eigen_iff S q (ν q) _).1
      change staticWeylSharp S q ((Real.sqrt (N q))⁻¹ • Z q) =
        staticWeylLargest S hgap q • ((Real.sqrt (N q))⁻¹ • Z q)
      rw [map_smul, show staticWeylSharp S q (Z q) = staticWeylLargest S hgap q • Z q
        from staticWeylProjector_image_eigen S hgap q (X q), smul_comm]

end TruthMines.Results.StaticDeSitterSimpleRicciRigidity
