/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.Reduction.ParabolicCover
public import TruthMines.Core.MeasureTheory.CompactFactorizationHaar
public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.CentralQuotient
public import TruthMines.Core.MeasureTheory.DiscreteQuotient

/-! # Finite covolume of GL(n,F) in the determinant-module-one adelic group

The finite-volume conclusion of Goldfeld–Jacquet, *Automorphic
Representations and L-functions for GL(n)*, §5, pp. 22–23 (Theorems 5.1–5.2).
The induction uses a bounded row from adelic Blichfeldt, the true line
parabolic Haar density, compact additive and norm-one idele representatives,
and compact-factorization integration. It does not assert the additional
finite-intersection property of general Siegel sets.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Matrix NumberField Set MeasureTheory MeasureTheory.Measure Topology
open scoped Classical ENNReal
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Global
open TruthMines.Core.MeasureTheory.InverseCoset
open TruthMines.Core.MeasureTheory.DiscreteQuotient
open TruthMines.Core.MeasureTheory.HaarFactorization

namespace TruthMines.Core.NumberTheory.Automorphic.Global.Reduction

private theorem partialDomain_measure_le_cover {G : Type*} [Group G]
    [MeasurableSpace G] [MeasurableMul G] (J : Subgroup G) [Countable J]
    (μ : Measure G) [μ.IsMulLeftInvariant] {A E : Set G}
    (hA : MeasurableSet A) (hE : MeasurableSet E)
    (hc : ∀ x∈A, ∃ j : J, j.val*x∈E)
    (hu : ∀ (x : G) (j j' : J), j.val*x∈A → j'.val*x∈A → j=j') :
    μ A≤μ E := by
  let f : G→ℝ≥0∞ := A.indicator (fun _=>1)
  let S (j : J) : Set G := (fun x=>j.val⁻¹*x) '' E
  have hf : Measurable f := measurable_const.indicator hA
  have hS (j : J) : MeasurableSet (S j) :=
    (MeasurableEquiv.mulLeft j.val⁻¹).measurableSet_image.mpr hE
  have hle : ∀ x, f x ≤ ∑' j : J, (S j).indicator f x := by
    intro x
    by_cases h : x∈A
    · obtain ⟨j,hj⟩ := hc x h
      have hx : x∈S j := ⟨j.val*x,hj,by simp⟩
      simpa only [Set.indicator_of_mem hx] using (ENNReal.le_tsum (f := fun i : J=>(S i).indicator f x) j :
        (S j).indicator f x≤∑' i : J,(S i).indicator f x)
    · simp [f,h]
  have hun (x : G) : (∑' j : J, f (j.val⁻¹*x))≤1 := by
    by_cases h : ∃ j : J, j.val⁻¹*x∈A
    · obtain ⟨j,hj⟩ := h
      have hz (i : J) (hi : i≠j) : f (i.val⁻¹*x)=0 := by
        apply Set.indicator_of_notMem
        intro hx
        exact hi (inv_injective (hu x i⁻¹ j⁻¹ hx hj))
      rw [tsum_eq_single j hz]
      simp [f,hj]
    · push Not at h
      simp [f,h]
  rw [← lintegral_indicator_one hA]
  change (∫⁻ x,f x ∂μ)≤μ E
  calc
    _ ≤ ∫⁻ x,∑' j : J,(S j).indicator f x ∂μ := lintegral_mono hle
    _ = ∑' j : J,∫⁻ x,(S j).indicator f x ∂μ :=
      lintegral_tsum (fun j=>(hf.indicator (hS j)).aemeasurable)
    _ = ∑' j : J,∫⁻ x in E,f (j.val⁻¹*x) ∂μ := by
      apply tsum_congr
      intro j
      rw [lintegral_indicator (hS j)]
      exact ((measurePreserving_mul_left μ j.val⁻¹).setLIntegral_comp_emb
        (MeasurableEquiv.mulLeft j.val⁻¹).measurableEmbedding f E).symm
    _ = ∫⁻ x in E,∑' j : J,f (j.val⁻¹*x) ∂μ :=
      (lintegral_tsum (fun j=>(hf.comp (measurable_const_mul _)).aemeasurable)).symm
    _ ≤ ∫⁻ _ in E,(1:ℝ≥0∞) ∂μ := lintegral_mono hun
    _ = _ := by simp

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

private theorem ambientDomain_finite (hn : 0<n) (B : ℝ)
    (μ : Measure (normOneGL (n+1) K)) [μ.IsHaarMeasure]
    (μP : Measure (normOneParabolic n K)) [μP.IsHaarMeasure]
    (E : Set (normOneParabolic n K)) (hE : MeasurableSet E) (hEm : μP E<⊤)
    (hEc : ∀ p : normOneParabolic n K, parabolicLineModule hn p≤B →
        ∃ r : rationalParabolic n K, r.val*p∈E)
    (D : Set (normOneGL (n+1) K)) (hD : MeasurableSet D)
    (hDc : D⊆reductionCut hn B)
    (hDu : ∀ g : normOneGL (n+1) K,
        ∃! γ : (rationalNormOneGL (n+1) K).range, γ.val*g∈D) :
    μ D<⊤ := by
  let H := normOneParabolic n K
  let L := compactNormOne (n+1) K
  let : LocallyCompactSpace H := (isClosed_normOneParabolic (K:=K) n).locallyCompactSpace
  let : LocallyCompactSpace L := (isCompact_compactNormOne (K:=K) (n+1)).isClosed.locallyCompactSpace
  let : CompactSpace L := isCompact_iff_compactSpace.mp (isCompact_compactNormOne (K:=K) (n+1))
  let : SecondCountableTopology H := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let : SecondCountableTopology L := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let : SigmaCompactSpace H := inferInstance
  let μL : Measure L := Measure.haar
  let : μL.IsHaarMeasure := by unfold μL; infer_instance
  let : SigmaFinite μP := IsHaarMeasure.sigmaFinite μP
  let : SigmaFinite μL := IsHaarMeasure.sigmaFinite μL
  let ψ (p : H×L) : normOneGL (n+1) K := p.1.val*p.2.val⁻¹
  have hψ : Continuous ψ :=
    (continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd).inv
  have hs : Function.Surjective ψ := by
    intro g
    obtain ⟨p,k,hg⟩ := normOne_lineParabolic_factorization n g
    exact ⟨(p,k⁻¹),by simpa [ψ] using hg.symm⟩
  obtain ⟨c,_,hcf,hμ⟩ := compactFactorization_measure_eq_smul H L
    (isClosed_normOneParabolic n) (isCompact_compactNormOne (n+1)) hs μ μP μL
  let A (k : L) : Set H := (fun p : H=>p.val*k.val⁻¹) ⁻¹' D
  have hA (k : L) : MeasurableSet (A k) :=
    hD.preimage ((continuous_subtype_val.mul continuous_const).measurable)
  have hbound (k : L) : μP (A k)≤μP E := by
    apply partialDomain_measure_le_cover (rationalParabolic n K) μP (hA k) hE
    · intro p hp
      have hcut : p.val*(k⁻¹:L).val∈reductionCut hn B := hDc hp
      exact hEc p ((reductionCut_mem_iff hn B p k⁻¹).mp hcut)
    · intro p r s hr hss
      let R : (rationalNormOneGL (n+1) K).range := ⟨r.val.val,r.property⟩
      let S : (rationalNormOneGL (n+1) K).range := ⟨s.val.val,s.property⟩
      have hr' : R.val*(p.val*k.val⁻¹)∈D := by
        change (r.val.val*p.val)*k.val⁻¹∈D at hr
        simpa only [R,mul_assoc] using hr
      have hs' : S.val*(p.val*k.val⁻¹)∈D := by
        change (s.val.val*p.val)*k.val⁻¹∈D at hss
        simpa only [S,mul_assoc] using hss
      obtain ⟨γ,_,hu⟩ := hDu (p.val*k.val⁻¹)
      have hRS : R=S := (hu R hr').trans (hu S hs').symm
      exact Subtype.ext (Subtype.ext (congrArg (fun x : (rationalNormOneGL (n+1) K).range=>x.val) hRS))
  let f : normOneGL (n+1) K→ℝ≥0∞ := D.indicator (fun _=>1)
  have hf : Measurable f := measurable_const.indicator hD
  have hfp : Measurable (f ∘ ψ) := hf.comp hψ.measurable
  have hprod : (∫⁻ x,f (ψ x) ∂μP.prod μL)≤μL univ*μP E := by
    rw [lintegral_prod_symm (fun x : H×L=>f (ψ x)) hfp.aemeasurable]
    calc
      _ = ∫⁻ k, μP (A k) ∂μL := by
        apply lintegral_congr
        intro k
        rw [← lintegral_indicator_one (hA k)]
        apply lintegral_congr
        intro p
        unfold f
        by_cases hp : p∈A k
        · rw [Set.indicator_of_mem hp,Set.indicator_of_mem (show ψ (p,k)∈D from hp)]
          rfl
        · rw [Set.indicator_of_notMem hp,Set.indicator_of_notMem (show ψ (p,k)∉D from hp)]
      _ ≤ ∫⁻ _ ,μP E ∂μL := lintegral_mono hbound
      _ = _ := by rw [lintegral_const,mul_comm]
  rw [← lintegral_indicator_one hD]
  change (∫⁻ g,f g ∂μ)<⊤
  rw [hμ,lintegral_smul_measure,lintegral_map hf hψ.measurable]
  change c*(∫⁻ x,f (ψ x) ∂μP.prod μL)<⊤
  calc
    _ ≤ c*(μL univ*μP E) := by gcongr
    _ < ⊤ := ENNReal.mul_lt_top hcf.lt_top (ENNReal.mul_lt_top isCompact_univ.measure_lt_top hEm)

/-- A Borel domain of finite Haar measure exists in every positive rank,
for the actual left orbit relation of GL(n,F). -/
theorem exists_finite_normOneDomain (n : ℕ) (hn : 0<n) (μ : Measure (normOneGL n K))
    [μ.IsHaarMeasure] :
    ∃ D : Set (normOneGL n K), MeasurableSet D ∧ μ D<⊤ ∧
      ∀ g : normOneGL n K,∃! γ : (rationalNormOneGL n K).range, γ.val*g∈D := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hz : n=0
    · subst n
      let Γ := (rationalNormOneGL 1 K).range
      let : CompactSpace (normOneAutomorphicQuotient 1 K) := compactSpace_normOneAutomorphicQuotient_one K
      obtain ⟨C,hC,hcov⟩ := exists_compact_lift Γ (isCompact_univ : IsCompact (univ : Set (normOneAutomorphicQuotient 1 K)))
      have hcc (g : normOneGL 1 K) : ∃ γ : Γ, γ.val*g∈C := by
        obtain ⟨x,hx,hxg⟩ := hcov (mem_univ (inverseCoset Γ g))
        obtain ⟨γ,hγ⟩ := (inverseCoset_eq_iff Γ g x).mp hxg.symm
        exact ⟨γ,hγ ▸ hx⟩
      obtain ⟨D,hDC,hD,hdu⟩ := Thesis.tile Γ C hC.measurableSet hcc
      exact ⟨D,hD,(measure_mono hDC).trans_lt hC.measure_lt_top,hdu⟩
    · have hpos : 0<n := Nat.pos_of_ne_zero hz
      let Γ := (rationalNormOneGL (n+1) K).range
      let μH : Measure (normOneGL n K) := Measure.haar
      let : μH.IsHaarMeasure := by unfold μH; infer_instance
      let : SigmaCompactSpace (normOneGL n K) := inferInstance
      let : SigmaFinite μH := IsHaarMeasure.sigmaFinite μH
      let μA := Idele.dmul K
      let : μA.IsHaarMeasure := by unfold μA; infer_instance
      let : SigmaFinite μA := IsHaarMeasure.sigmaFinite μA
      obtain ⟨S,hS,hSm,hSu⟩ := ih hpos μH
      have hSc (h : normOneGL n K) : ∃ γ : GeneralLinearGroup (Fin n) K, rationalNormOneGL n K γ*h∈S := by
        obtain ⟨γ,hγ,_⟩ := hSu h
        obtain ⟨r,hr⟩ := γ.property
        exact ⟨r,hr ▸ hγ⟩
      obtain ⟨B,_,hBc⟩ := exists_bounded_reductionCut (K:=K) hpos
      obtain ⟨E,hE,hEm,hEc⟩ := exists_parabolicCover μH μA hpos B S hS hSm hSc
      have hcover (g : normOneGL (n+1) K) : ∃ γ : Γ,γ.val*g∈reductionCut hpos B := by
        obtain ⟨r,hr⟩ := hBc g
        exact ⟨⟨rationalNormOneGL (n+1) K r,⟨r,rfl⟩⟩,hr⟩
      obtain ⟨D,hDc,hD,hDu⟩ := Thesis.tile Γ _ (isClosed_reductionCut hpos B).measurableSet hcover
      let : IsHaarMeasure (lineParabolicHaar hpos μH μA) :=
        isHaarMeasure_lineParabolicHaar μH μA hpos
      exact ⟨D,hD,ambientDomain_finite hpos B μ _ E hE hEm hEc D hD hDc hDu,hDu⟩

/-- For every number field, positive rank and choice of genuine ambient
Haar measure the actual norm-one adelic automorphic quotient has finite
volume. -/
theorem normOneAutomorphicMeasure_finite (n : ℕ) (hn : 0<n)
    (μ : Measure (normOneGL n K)) [μ.IsHaarMeasure] :
    normOneAutomorphicMeasure n μ univ<⊤ := by
  obtain ⟨D,hD,hDf,hDu⟩ := exists_finite_normOneDomain n hn μ
  have hFD : IsFundamentalDomain (rationalNormOneGL n K).range D μ :=
    IsFundamentalDomain.mk' hD.nullMeasurableSet hDu
  rw [normOneAutomorphicMeasure,leftQuotientMeasure_eq_map_restrict _ μ hFD,
    Measure.map_apply (measurable_inverseCoset _) MeasurableSet.univ,
    Set.preimage_univ,Measure.restrict_apply MeasurableSet.univ,univ_inter]
  exact hDf

/-- The quotient is nonzero, with the same Haar normalization as the
counting-fiber Weil formula. Together with finiteness this is the lattice
property of the rational points. -/
theorem normOneAutomorphicMeasure_pos (n : ℕ)
    (μ : Measure (normOneGL n K)) [μ.IsHaarMeasure] :
    0<normOneAutomorphicMeasure n μ univ := by
  by_contra! h
  have hz : normOneAutomorphicMeasure n μ=0 :=
    measure_univ_eq_zero.mp (nonpos_iff_eq_zero.mp h)
  have hw := normOneAutomorphicMeasure_Weil n μ
    (f:=fun _=> (1:ℝ≥0∞)) measurable_const
  rw [hz,lintegral_zero_measure,lintegral_const,one_mul] at hw
  exact (isOpen_univ.measure_ne_zero μ univ_nonempty) hw.symm

end TruthMines.Core.NumberTheory.Automorphic.Global.Reduction
