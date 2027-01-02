/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeStaticRegularEigenprojection
public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeStaticEigenframe
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! # Genuine local ordered eigenframes on both open regular loci

At the simple spectrum locus all three polynomials are projections.
On the interior of the lower double-root locus the last two sections
come from the smooth orthogonal complement of the simple eigenline.
Only a local Gram–Schmidt normalization is needed there.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle
open scoped ContDiff Manifold Topology Matrix
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.StaticDeSitterSimpleRicciRigidity
variable {M : Type*} [TopologicalSpace M] [ChartedSpace HalfSpace3 M]
  [IsManifold I3 ∞ M]
local notation "Fld" => PseudoRiemannianMetric.TangentField I3 M

private theorem staticWeyl_frame_of_raw (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) (p : M) (Z : Fin 3 → Fld)
    (hZ : ∀ᶠ q in 𝓝 p, ∀ i, ContMDiffAt I3 I3.tangent ∞ (T% (Z i)) q ∧
      staticWeylSharp S q (Z i q)=staticWeylValues S hgap q i • Z i q)
    (hg : ∀ i j, S.g.form p (Z i p) (Z j p)=if i=j then 1 else 0) :
    ∃ U : Set M, IsOpen U ∧ p∈U ∧ ∃ F : StaticWeylFrame S U,
      ∀ q ∈ U, ∀ i, F.ell i q = staticWeylValues S hgap q i := by
  let l := staticWeylValues S hgap
  let ν₀ := staticNormalizeSection S (Z 0)
  let ν₁ := staticNormalizeSection S (Z 1)
  have hpos (i : Fin 3) : ∀ᶠ q in 𝓝 p, 0 < S.g.form q (Z i q) (Z i q) := by
    have hc := (staticMetric_pair_smoothAt S (Z i) (Z i) p
      (hZ.self_of_nhds i).1 (hZ.self_of_nhds i).1).continuousAt
    exact hc.eventually (IsOpen.mem_nhds isOpen_Ioi (by
      change 0 < S.g.form p (Z i p) (Z i p)
      rw [hg]; simp))
  have hν₁p : ν₁ p = Z 1 p := staticNormalizeSection_of_unit S (Z 1) p (by rw [hg]; simp)
  let Y : Fld := fun q => Z 2 q - S.g.form q (Z 2 q) (ν₁ q) • ν₁ q
  have hYp : Y p = Z 2 p := by
    change Z 2 p-S.g.form p (Z 2 p) (ν₁ p) • ν₁ p=Z 2 p
    rw [hν₁p,hg]
    simp
  have hYsmooth (q : M) (h : ∀ i, ContMDiffAt I3 I3.tangent ∞ (T% (Z i)) q ∧
      staticWeylSharp S q (Z i q)=l q i • Z i q)
      (h1 : 0 < S.g.form q (Z 1 q) (Z 1 q)) :
      ContMDiffAt I3 I3.tangent ∞ (T% Y) q := by
    have hν₁ := staticNormalizeSection_smoothAt S (Z 1) q (h 1).1 h1
    exact (h 2).1.sub_section
      ((staticMetric_pair_smoothAt S (Z 2) ν₁ q (h 2).1 hν₁).smul_section hν₁)
  have hposY : ∀ᶠ q in 𝓝 p, 0 < S.g.form q (Y q) (Y q) := by
    have hs := hYsmooth p hZ.self_of_nhds (hpos 1).self_of_nhds
    have hc := (staticMetric_pair_smoothAt S Y Y p hs hs).continuousAt
    exact hc.eventually (IsOpen.mem_nhds isOpen_Ioi (by
      change 0 < S.g.form p (Y p) (Y p)
      rw [hYp,hg]; simp))
  let ν₂ := staticNormalizeSection S Y
  obtain ⟨U,hUsub,hU,hpU⟩ := mem_nhds_iff.mp
    (hZ.and ((hpos 0).and ((hpos 1).and hposY)))
  have hloc (q : M) (hq : q∈U) :
      (∀ i, ContMDiffAt I3 I3.tangent ∞ (T% (Z i)) q ∧
        staticWeylSharp S q (Z i q)=l q i • Z i q) ∧
      0 < S.g.form q (Z 0 q) (Z 0 q) ∧ 0 < S.g.form q (Z 1 q) (Z 1 q) ∧
      0 < S.g.form q (Y q) (Y q) := hUsub hq
  have hY_eigen (q : M) (hq : q∈U) :
      staticWeylSharp S q (Y q)=l q 2 • Y q := by
    have hz := (hloc q hq).1
    have hν₁ := staticNormalizeSection_eigen S (Z 1) q (l q 1) (hz 1).2
    by_cases h : l q 2=l q 1
    · change staticWeylSharp S q (Z 2 q - S.g.form q (Z 2 q) (ν₁ q) • ν₁ q)=_
      rw [map_sub,map_smul,(hz 2).2,hν₁,show l q 1=l q 2 from h.symm]
      simp only [Y,smul_sub,smul_comm (S.g.form q (Z 2 q) (ν₁ q)) (l q 2)]
      rfl
    · have hzero := staticWeyl_distinct_eigen_orthogonal S q (Z 2 q) (ν₁ q) _ _
        (hz 2).2 hν₁ h
      have hY : Y q=Z 2 q := by
        change Z 2 q-S.g.form q (Z 2 q) (ν₁ q) • ν₁ q=Z 2 q
        rw [hzero,zero_smul,sub_zero]
      rw [hY,(hz 2).2]
  let e : Fin 3 → Fld := ![ν₀,ν₁,ν₂]
  have hn (q : M) (hq : q∈U) (i : Fin 3) : S.g.form q (e i q) (e i q)=1 := by
    fin_cases i
    · exact staticNormalizeSection_unit S (Z 0) q (hloc q hq).2.1
    · exact staticNormalizeSection_unit S (Z 1) q (hloc q hq).2.2.1
    · exact staticNormalizeSection_unit S Y q (hloc q hq).2.2.2
  have he (q : M) (hq : q∈U) (i : Fin 3) :
      staticWeylSharp S q (e i q)=l q i • e i q := by
    fin_cases i
    · exact staticNormalizeSection_eigen S (Z 0) q _ ((hloc q hq).1 0).2
    · exact staticNormalizeSection_eigen S (Z 1) q _ ((hloc q hq).1 1).2
    · exact staticNormalizeSection_eigen S Y q _ (hY_eigen q hq)
  have ho (q : M) (hq : q∈U) : ∀ i j, S.g.form q (e i q) (e j q)=if i=j then 1 else 0 := by
    obtain ⟨_,_,h01,h12,_,_,_,_,_⟩ := staticWeylValues_eigenbasis S hgap q
    have h01' : l q 0 ≠ l q 1 := h01.ne'
    have h02' : l q 0 ≠ l q 2 := (lt_of_le_of_lt h12 h01).ne'
    have h₀₁ := staticWeyl_distinct_eigen_orthogonal S q (e 0 q) (e 1 q) _ _ (he q hq 0) (he q hq 1) h01'
    have h₀₂ := staticWeyl_distinct_eigen_orthogonal S q (e 0 q) (e 2 q) _ _ (he q hq 0) (he q hq 2) h02'
    have h₁₂ : S.g.form q (e 1 q) (e 2 q)=0 := by
      have hgY : S.g.form q (Y q) (ν₁ q)=0 := by
        change S.g.form q (Z 2 q-S.g.form q (Z 2 q) (ν₁ q) • ν₁ q) (ν₁ q)=0
        simp only [map_sub,map_smul,sub_apply,smul_apply,smul_eq_mul]
        change S.g.form q (Z 2 q) (ν₁ q) - S.g.form q (Z 2 q) (ν₁ q) *
          S.g.form q (e 1 q) (e 1 q)=0
        rw [hn q hq 1,mul_one,sub_self]
      change S.g.form q (ν₁ q) (staticNormalizeSection S Y q)=0
      rw [S.g.symmetric q]
      simp only [staticNormalizeSection,map_smul,smul_apply,smul_eq_mul,hgY,mul_zero]
    intro i j
    fin_cases i <;> fin_cases j
    · exact hn q hq 0
    · exact h₀₁
    · exact h₀₂
    · exact (S.g.symmetric q _ _).trans h₀₁
    · exact hn q hq 1
    · exact h₁₂
    · exact (S.g.symmetric q _ _).trans h₀₂
    · exact (S.g.symmetric q _ _).trans h₁₂
    · exact hn q hq 2
  refine ⟨U,hU,hpU,⟨e,fun i q => l q i,?_,ho,?_⟩,fun _ _ _ => rfl⟩
  · intro i q hq
    fin_cases i
    · exact (staticNormalizeSection_smoothAt S (Z 0) q ((hloc q hq).1 0).1
        (hloc q hq).2.1).contMDiffWithinAt
    · exact (staticNormalizeSection_smoothAt S (Z 1) q ((hloc q hq).1 1).1
        (hloc q hq).2.2.1).contMDiffWithinAt
    · exact (staticNormalizeSection_smoothAt S Y q
        (hYsmooth q (hloc q hq).1 (hloc q hq).2.2.1) (hloc q hq).2.2.2).contMDiffWithinAt
  · intro q hq i
    exact (staticWeylSharp_eigen_iff S q (e i q) _).1 (he q hq i)

/-- Every point of either actual open regular locus has a genuine local
ordered orthonormal eigenframe with the actual continuous eigenvalues. -/
theorem staticWeyl_exists_regular_frame (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) {p : M}
    (hp : p∈staticWeylStrictSet S hgap ∪ staticWeylRepeatedOpenSet S hgap) :
    ∃ U : Set M, IsOpen U ∧ p∈U ∧ ∃ F : StaticWeylFrame S U,
      ∀ q ∈ U, ∀ i, F.ell i q = staticWeylValues S hgap q i := by
  obtain ⟨E,_,_,_,_,_,_,hg,hE⟩ := staticWeylValues_eigenbasis S hgap p
  let e := chartAt HalfSpace3 p
  have he : e ∈ IsManifold.maximalAtlas I3 ∞ M := IsManifold.chart_mem_maximalAtlas p
  have hpe : p ∈ e.source := mem_chart_source HalfSpace3 p
  let X (i : Fin 3) := staticChartField e (mfderiv I3 𝓘(ℝ,Euc3) (e.extend I3) p (E i))
  have hX (i : Fin 3) : X i p=E i := staticChartField_rev e he hpe _
  rcases hp with hp | hp
  · let Z (i : Fin 3) : Fld := fun q => staticWeylStrictProjection S hgap q i (X i q)
    have hZ (i : Fin 3) : Z i p=E i := by
      change staticWeylStrictProjection S hgap p i (X i p)=E i
      rw [hX,staticWeylStrictProjection_basis S hgap hp E hE]
      simp
    apply staticWeyl_frame_of_raw S hgap p Z _ (by intro i j; rw [hZ,hZ,hg])
    filter_upwards [e.open_source.mem_nhds hpe,(staticWeylStrictSet_open S hgap).mem_nhds hp] with q hq hq'
    intro i
    exact ⟨staticWeylStrictProjection_smoothAt S hgap hq' i (X i)
      (staticChartField_smooth e he _ hq),staticWeylStrictProjection_image_eigen S hgap hq' i (X i q)⟩
  · let P (i : Fin 3) : Fld := fun q => staticWeylProjector S hgap q (X i q)
    let Z (i : Fin 3) : Fld := if i=0 then P i else X i-P i
    have hZ (i : Fin 3) : Z i p=E i := by
      have hP : P i p=if i=0 then E i else 0 := by
        change staticWeylProjector S hgap p (X i p)=_
        rw [hX,staticWeylProjector_basis_of_values S hgap p E hg hE]
      by_cases hi : i=0
      · subst i
        simpa only [Z,ite_true] using hP
      · simp [Z,hi,hP,hX]
    apply staticWeyl_frame_of_raw S hgap p Z _ (by intro i j; rw [hZ,hZ,hg])
    filter_upwards [e.open_source.mem_nhds hpe,(staticWeylRepeatedOpenSet_open S hgap).mem_nhds hp] with q hq hq'
    have hD' : q ∈ {z | staticWeylDiscriminant S hgap z=0} := interior_subset hq'
    have hD : staticWeylDiscriminant S hgap q=0 := hD'
    have h12 : staticWeylValues S hgap q 1=staticWeylValues S hgap q 2 := by
      change (-staticWeylLargest S hgap q+Real.sqrt (staticWeylDiscriminant S hgap q))/2 =
        (-staticWeylLargest S hgap q-Real.sqrt (staticWeylDiscriminant S hgap q))/2
      rw [hD,Real.sqrt_zero,add_zero,sub_zero]
    intro i
    have hXq : ContMDiffAt I3 I3.tangent ∞ (T% (X i)) q := staticChartField_smooth e he _ hq
    have hPq : ContMDiffAt I3 I3.tangent ∞ (T% (P i)) q := staticWeylProjector_smoothAt S hgap (X i) q hXq
    fin_cases i
    · change ContMDiffAt I3 I3.tangent ∞ (T% (P 0)) q ∧
        staticWeylSharp S q (P 0 q)=staticWeylLargest S hgap q • P 0 q
      exact ⟨hPq,staticWeylProjector_image_eigen S hgap q (X 0 q)⟩
    · change ContMDiffAt I3 I3.tangent ∞ (T% (X 1-P 1)) q ∧
        staticWeylSharp S q (X 1 q-P 1 q)=staticWeylValues S hgap q 1 • (X 1 q-P 1 q)
      exact ⟨hXq.sub_section hPq,staticWeyl_complement_eigen S hgap hD (X 1 q)⟩
    · change ContMDiffAt I3 I3.tangent ∞ (T% (X 2-P 2)) q ∧
        staticWeylSharp S q (X 2 q-P 2 q)=staticWeylValues S hgap q 2 • (X 2 q-P 2 q)
      rw [← h12]
      exact ⟨hXq.sub_section hPq,staticWeyl_complement_eigen S hgap hD (X 2 q)⟩

end TruthMines.Results.StaticDeSitterSimpleRicciRigidity
