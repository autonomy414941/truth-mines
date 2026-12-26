/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.NumberTheory.Automorphic.Global.Whittaker.ArchimedeanCompactOrbitFamily
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Topology.Algebra.Module.ClosedSubmodule
public import Mathlib.Topology.Algebra.Group.Units

/-! # Smooth compact unit-group averaging of actual Banach vectors

Compact smooth tests on units give dense smooth vectors and preserve closed orbit conditions.
-/
@[expose] public noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory Function
open scoped ContDiff Pointwise
namespace TruthMines.Core.NumberTheory.Automorphic.Global


section ClosedIntegral
variable {Z E : Type*} [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  [SecondCountableTopology Z] {μ : Measure Z}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- Integrable continuous families in a closed subspace integrate there, for arbitrary measure. -/
theorem continuous_integral_mem_closedSubmodule (S : ClosedSubmodule ℂ E)
    {f : Z→E} (hf : Continuous f) (hi : Integrable f μ) (hmem : ∀ z,f z∈S) :
    (∫ z,f z ∂μ)∈S := by
  letI : CompleteSpace (S.toSubmodule) := S.isClosed.completeSpace_coe
  let g (z : Z) : S := ⟨f z,hmem z⟩
  have hc : Continuous g := hf.subtype_mk _
  have hg : Integrable g μ := ⟨hc.aestronglyMeasurable,hi.hasFiniteIntegral⟩
  have he : S.toSubmodule.subtypeL (∫ z,g z ∂μ)=(∫ z,f z ∂μ) :=
    (S.toSubmodule.subtypeL.integral_comp_comm hg).symm
  rw [←he]
  exact (∫ z,g z ∂μ).property

end ClosedIntegral

variable {A E : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  [FiniteDimensional ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
variable (ρ : Aˣ→*(E→L[ℂ] E))
variable (hρ : ∀ x,Continuous fun a=>ρ a x)
local notation "Ω" => unitAlgebraDomain A

private theorem compact_preimage_units {C : Set A} (hC : IsCompact C) (hCΩ : C⊆Ω) :
    IsCompact ((Units.val : Aˣ→A) ⁻¹' C) :=
  Units.isOpenEmbedding_val.isInducing.isCompact_preimage' hC
    (fun a ha=>hCΩ ha)

variable [MeasurableSpace Aˣ] [BorelSpace Aˣ]
variable (μ : Measure Aˣ) [μ.IsHaarMeasure]

/-- The actual matrix-coordinate compact convolution of a vector. -/
def compactUnitOrbitAverage (τ : A→ℝ) (x : E) : E :=
  ∫ g : Aˣ,τ (g:A) • ρ g x ∂μ

include hρ in
theorem integrable_compactUnitOrbitAverage (τ : A→ℝ)
    (hτ : Continuous τ) (hτc : HasCompactSupport τ) (hτΩ : tsupport τ⊆Ω) (x : E) :
    Integrable (fun g : Aˣ=>τ (g:A) • ρ g x) μ := by
  letI : SecondCountableTopology Aˣ := Units.isOpenEmbedding_val.isEmbedding.secondCountableTopology
  have hc : Continuous (fun g : Aˣ=>τ (g:A) • ρ g x) :=
    (hτ.comp Units.continuous_val).smul (hρ x)
  have hC := compact_preimage_units hτc hτΩ
  have hs : HasCompactSupport (fun g : Aˣ=>τ (g:A) • ρ g x) :=
    hC.of_isClosed_subset isClosed_closure
      (closure_minimal (fun g hg=>by
        by_contra hn
        exact hg (by change τ (g:A) • ρ g x=0; rw [show τ (g:A)=0 from notMem_support.mp
          (fun h=>hn (subset_closure h)),zero_smul]))
      (isClosed_closure.preimage Units.continuous_val))
  exact hc.integrable_of_hasCompactSupport hs

include hρ in
set_option maxHeartbeats 900000 in
/-- Compact convolution is smooth by moving unit translations onto the test with Haar invariance. -/
theorem smoothUnitVector_compactUnitOrbitAverage (τ : A→ℝ)
    (hτ : ContDiff ℝ ∞ τ) (hτc : HasCompactSupport τ) (hτΩ : tsupport τ⊆Ω) (x : E) :
    SmoothUnitVector ρ (compactUnitOrbitAverage ρ μ τ x) := by
  letI : SecondCountableTopology Aˣ := Units.isOpenEmbedding_val.isEmbedding.secondCountableTopology
  letI : LocallyCompactSpace Aˣ := Units.isOpenEmbedding_val.locallyCompactSpace
  let y := compactUnitOrbitAverage ρ μ τ x
  have hi := integrable_compactUnitOrbitAverage ρ hρ μ τ hτ.continuous hτc hτΩ x
  unfold SmoothUnitVector
  intro a ha
  obtain ⟨r,hr,hrsub⟩ := Metric.mem_nhds_iff.mp (Units.isOpen.mem_nhds ha)
  let D := Metric.closedBall a (r/2)
  let s := Metric.ball a (r/2)
  have hD : IsCompact D := isCompact_closedBall _ _
  have hDΩ : D⊆Ω := fun b hb=>hrsub (Metric.closedBall_subset_ball (by linarith) hb)
  have hsD : s⊆D := Metric.ball_subset_closedBall
  have hsΩ : s⊆Ω := hsD.trans hDΩ
  let C := ((Units.val : Aˣ→A) ⁻¹' D)*((Units.val : Aˣ→A) ⁻¹' tsupport τ)
  have hC : IsCompact C := (compact_preimage_units hD hDΩ).mul
    (compact_preimage_units hτc hτΩ)
  let F (p : A×(A×E)) : E := τ (Ring.inverse p.1*p.2.1) • p.2.2
  have hInv : ContDiffOn ℝ ∞ Ring.inverse s := fun b hb=>by
    have h := contDiffAt_ringInverse ℝ (n:=∞) (show IsUnit b from hsΩ hb).unit
    rw [(show IsUnit b from hsΩ hb).unit_spec] at h
    exact h.contDiffWithinAt
  have hF : ContDiffOn ℝ ∞ F (s×ˢuniv) :=
    (hτ.comp_contDiffOn ((hInv.comp contDiffOn_fst (fun p hp=>hp.1)).mul
      (contDiff_fst.comp contDiff_snd).contDiffOn)).smul
      (contDiff_snd.comp contDiff_snd).contDiffOn
  let i (g : Aˣ) : A×E := (g.val,ρ g x)
  have hi' : Continuous i := Units.continuous_val.prodMk (hρ x)
  have hzero (b : A) (hb : b∈s) (g : Aˣ) (hg : g∉C) : F (b,i g)=0 := by
    let u := (show IsUnit b from hsΩ hb).unit
    have hu : (u:A)=b := (show IsUnit b from hsΩ hb).unit_spec
    have hnot : (u⁻¹*g:Aˣ).val∉tsupport τ := fun hc=>hg
      ⟨u,by rw [Set.mem_preimage,hu]; exact hsD hb,
        u⁻¹*g,hc,by simp⟩
    change τ (Ring.inverse b*g.val) • ρ g x=0
    rw [←hu,Ring.inverse_unit,←Units.val_mul]
    rw [notMem_support.mp (fun h=>hnot (subset_closure h)),zero_smul]
  obtain ⟨hsm,_⟩ := smooth_integral_compactSupport (μ:=μ) Metric.isOpen_ball F hF i hi' hC hzero
  have he : Set.EqOn (fun b=>unitOrbit ρ y b) (fun b=>∫ g,F (b,i g) ∂μ) s := by
    intro b hb
    let u := (show IsUnit b from hsΩ hb).unit
    have hu : (u:A)=b := (show IsUnit b from hsΩ hb).unit_spec
    change unitOrbit ρ y b=∫ g,F (b,i g) ∂μ
    rw [←hu,unitOrbit_coe]
    change ρ u y=_
    have hρI : ρ u y=∫ g,ρ u (τ g.val • ρ g x) ∂μ :=
      ((ρ u).integral_comp_comm hi).symm
    rw [hρI]
    let ψ (g : Aˣ) := τ ((u⁻¹*g:Aˣ):A) • ρ g x
    have hψ := integral_mul_left_eq_self (μ:=μ) ψ u
    calc
      _ = ∫ g,ψ (u*g) ∂μ := by
        apply integral_congr_ae
        exact Eventually.of_forall fun g=>by
          change ρ u (τ g.val • ρ g x)=τ ((u⁻¹*(u*g):Aˣ):A) • ρ (u*g) x
          rw [show ρ u (τ g.val • ρ g x)=τ g.val • ρ u (ρ g x) from
            ((ρ u).restrictScalars ℝ).map_smul _ _,map_mul,inv_mul_cancel_left]
          rfl
      _ = ∫ g,ψ g ∂μ := hψ
      _ = _ := by
        apply integral_congr_ae
        exact Eventually.of_forall fun g=>by simp only [ψ,F,i,Ring.inverse_unit,Units.val_mul]
  have hsma := (hsm.congr he).contDiffAt
    (Metric.ball_mem_nhds a (by positivity : 0<r/2))
  exact hsma.contDiffWithinAt

include hρ μ in
set_option maxHeartbeats 900000 in
/-- Smooth vectors are dense by compact averaging, preserving closed orbit conditions. -/
theorem exists_smoothUnitVector_near_with_average (x : E) {ε : ℝ} (hε : 0<ε) :
    ∃ y : E,SmoothUnitVector ρ y ∧ ‖y-x‖<ε ∧
      (∀ S : ClosedSubmodule ℂ E,(∀ g,ρ g x∈S)→y∈S) ∧
      ∃ (τ : A→ℝ) (c : ℂ),ContDiff ℝ ∞ τ ∧ HasCompactSupport τ ∧ tsupport τ⊆Ω ∧
        y=c•compactUnitOrbitAverage ρ μ τ x := by
  letI : SecondCountableTopology Aˣ := Units.isOpenEmbedding_val.isEmbedding.secondCountableTopology
  let U : Set Aˣ := {g|‖ρ g x-x‖<ε/2}
  have hU : U∈𝓝 (1:Aˣ) := by
    apply IsOpen.mem_nhds
    · exact isOpen_lt ((hρ x).sub continuous_const).norm continuous_const
    · change ‖ρ 1 x-x‖<ε/2
      rw [map_one]; simp [hε]
  obtain ⟨τ,hτs,hτc,hτd,hτnn,hτ1⟩ :=
    exists_contDiff_tsupport_subset (n:=⊤)
      (Units.isOpenEmbedding_val.image_mem_nhds.mpr hU)
  have hτΩ : tsupport τ⊆Ω := fun a ha=>by
    obtain ⟨g,_,rfl⟩ := hτs ha
    exact g.isUnit
  let t (g : Aˣ) := τ g.val
  have ht : Continuous t := hτd.continuous.comp Units.continuous_val
  have htC : HasCompactSupport t := by
    have hC := compact_preimage_units hτc hτΩ
    exact hC.of_isClosed_subset isClosed_closure
      (closure_minimal (fun g hg=>subset_closure hg)
        (isClosed_closure.preimage Units.continuous_val))
  have htI : Integrable t μ := ht.integrable_of_hasCompactSupport htC
  let c := ∫ g,t g ∂μ
  have h1 : τ (1:A)=1 := by simpa only [Units.val_one] using hτ1
  have ht1 : t (1:Aˣ)≠0 := by
    change τ (1:A)≠0
    rw [h1]
    exact one_ne_zero
  have hc : 0<c := ht.integral_pos_of_hasCompactSupport_nonneg_nonzero htC
    (fun g=>(hτnn ⟨g.val,rfl⟩).1) ht1
  let z := compactUnitOrbitAverage ρ μ τ x
  let y := ((c⁻¹:ℝ):ℂ) • z
  have hsm : SmoothUnitVector ρ z :=
    smoothUnitVector_compactUnitOrbitAverage ρ hρ μ τ hτd hτc hτΩ x
  have hy : SmoothUnitVector ρ y := by
    unfold SmoothUnitVector at hsm ⊢
    rw [show unitOrbit ρ y=(fun a=>((c⁻¹:ℝ):ℂ) • unitOrbit ρ z a) from
      funext (unitOrbit_smul ρ ((c⁻¹:ℝ):ℂ) z)]
    exact contDiffOn_const.smul hsm
  have hi := integrable_compactUnitOrbitAverage ρ hρ μ τ hτd.continuous hτc hτΩ x
  have hp (g : Aˣ) : ‖t g • (ρ g x-x)‖≤t g*(ε/2) := by
    by_cases h0 : t g=0
    · simp [h0]
    · have h : g.val ∈ tsupport τ := subset_closure h0
      obtain ⟨k,hk,hkg⟩ := hτs h
      have he : k=g := Units.ext hkg
      subst k
      rw [norm_smul,Real.norm_of_nonneg ((hτnn ⟨g.val,rfl⟩).1)]
      exact mul_le_mul_of_nonneg_left (show ‖ρ g x-x‖<ε/2 from hk).le ((hτnn ⟨g.val,rfl⟩).1)
  have hpI : Integrable (fun g=>t g • (ρ g x-x)) μ := by
    simp_rw [smul_sub]
    exact hi.sub (htI.smul_const x)
  have hnormI : ‖∫ g,t g • (ρ g x-x) ∂μ‖≤c*(ε/2) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [←integral_mul_const]
    exact integral_mono hpI.norm (htI.mul_const _) hp
  have hIeq : (∫ g,t g • (ρ g x-x) ∂μ)=z-c•x := by
    simp_rw [smul_sub]
    rw [integral_sub hi (htI.smul_const x),integral_smul_const]
    rfl
  have hyeq : y-x=(c⁻¹:ℝ)•(z-c•x) := by
    rw [smul_sub,smul_smul,inv_mul_cancel₀ hc.ne',one_smul]
    rfl
  have hclose : ‖y-x‖<ε := by
    rw [hyeq,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hc.le)]
    rw [hIeq] at hnormI
    calc
      _≤c⁻¹*(c*(ε/2)) := mul_le_mul_of_nonneg_left hnormI (inv_nonneg.mpr hc.le)
      _=ε/2 := by rw [←mul_assoc,inv_mul_cancel₀ hc.ne',one_mul]
      _<ε := by linarith
  refine ⟨y,hy,hclose,(fun S hS=>S.smul_mem _ ?_),τ,(c⁻¹:ℝ),hτd,hτc,hτΩ,rfl⟩
  change (∫ g,τ g.val • ρ g x ∂μ)∈S
  exact continuous_integral_mem_closedSubmodule S
    (ht.smul (hρ x)) hi (fun g=>S.smul_mem (τ g.val:ℂ) (hS g))

include hρ μ in
/-- Smooth vectors are dense by compact averaging. -/
theorem exists_smoothUnitVector_near (x : E) {ε : ℝ} (hε : 0<ε) :
    ∃ y : E,SmoothUnitVector ρ y ∧ ‖y-x‖<ε ∧
      ∀ S : ClosedSubmodule ℂ E,(∀ g,ρ g x∈S)→y∈S := by
  obtain ⟨y,hy,hclose,hclosed,_,_,_,_,_,_⟩ :=
    exists_smoothUnitVector_near_with_average ρ hρ μ x hε
  exact ⟨y,hy,hclose,hclosed⟩

/-- Density of smooth vectors is independent of a chosen Haar normalization. -/
theorem exists_smoothUnitVector_near_canonical
    {R B : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    [FiniteDimensional ℝ R] [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B]
    (π : Rˣ→*(B→L[ℂ]B)) (hπ : ∀ x,Continuous fun a=>π a x)
    (x : B) {ε : ℝ} (hε : 0<ε) :
    ∃ y : B,SmoothUnitVector π y ∧ ‖y-x‖<ε := by
  letI : LocallyCompactSpace Rˣ := Units.isOpenEmbedding_val.locallyCompactSpace
  letI : MeasurableSpace Rˣ := borel Rˣ
  letI : BorelSpace Rˣ := ⟨rfl⟩
  let ν : Measure Rˣ := Measure.haar
  letI : ν.IsHaarMeasure := by dsimp [ν]; infer_instance
  obtain ⟨y,hy,hclose,_⟩ := exists_smoothUnitVector_near π hπ ν x hε
  exact ⟨y,hy,hclose⟩

end TruthMines.Core.NumberTheory.Automorphic.Global
end
