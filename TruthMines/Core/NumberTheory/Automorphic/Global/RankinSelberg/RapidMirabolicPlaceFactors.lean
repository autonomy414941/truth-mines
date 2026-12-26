/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.WeightedArchimedeanSynthesis
public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.FiniteSmoothClosedConditions
public import TruthMines.Core.NumberTheory.Automorphic.Global.Whittaker.ArchimedeanPlaceFactorConstruction
public import TruthMines.Core.NumberTheory.Automorphic.Global.Whittaker.FinitePlaceFactorConstruction

/-! # Compact mirabolic tests preserving genuine rapid cuspidal representatives -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 150000
open Matrix NumberField Set Filter Topology MeasureTheory
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.RepresentationTheory
open TruthMines.Core.NumberTheory.Automorphic.Whittaker
open scoped Classical ENNReal BoundedContinuousFunction Matrix Matrix.Norms.Operator ContDiff
namespace TruthMines.Core.NumberTheory.Automorphic.Global

section CompactMirabolic
variable {F : Type*} [Field F] [TopologicalSpace F] [IsTopologicalRing F] [ContinuousInv₀ F] {n : ℕ}

/-- Compact support in the true Levi quotient gives compact support in
the entire mirabolic modulo the standard upper unipotent subgroup. -/
theorem HasCompactSupportModulo.mirabolic_of_levi
    (f : Gn n F→ℂ) (φ : mirabolicSubgroup (n+1) F→ℂ)
    (hf : HasCompactSupportModulo (Gn.N n F).subtype f)
    (hφ : ∀ p,φ p≠0→f (mirabolicTopLeft p)≠0) :
    HasCompactSupportModulo (mirabolicUnipotentInclusion n F) φ := by
  obtain ⟨C,hC,hcov⟩ := hf
  refine ⟨mirabolicLevi n F '' C,hC.image continuous_mirabolicLevi,fun p hp=>?_⟩
  obtain ⟨u,z,hz,he⟩ := hcov _ (hφ p hp)
  obtain ⟨b,hb⟩ := mirabolic_eq_column_mul_levi p
  refine ⟨mirabolicColumnUnipotent n F (Multiplicative.ofAdd b)*mirabolicLeviUnipotent n F u,
    mirabolicLevi n F z,⟨z,hz,rfl⟩,?_⟩
  rw [map_mul,mirabolicUnipotentInclusion_column,mirabolicUnipotentInclusion_levi,
    hb,he,map_mul,mul_assoc]
  <;> rfl

end CompactMirabolic

section MirabolicSynthesis
variable {K : Type*} [Field K] [NumberField K] (w : InfinitePlace K) {n : ℕ}
local notation "Fv" => Place.Completion (Place.inf w)
local notation "P" => mirabolicSubgroup (n+1) Fv
variable {A E Y : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  [FiniteDimensional ℝ A] [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
variable (ρ : Aˣ→*(E→L[ℂ]E)) (hρ : ∀ x,Continuous fun a=>ρ a x)
  (hnorm : ∀ a x,‖ρ a x‖=‖x‖)
variable (L : E→L[ℂ]Y)

include hρ hnorm in
set_option maxHeartbeats 400000 in
/-- The entire mirabolic multiplier, not only its Levi restriction,
has compact support modulo the standard upper unipotent subgroup. -/
private theorem exists_compact_archimedean_mirabolic_factor
    (Q : E→Prop) (M U : Aˣ→Prop) (hQ : RowSynthesisStable ρ Q M U)
    (i : AffineGLMap (n+1) Fv A)
    (hM : ∀ a,M (i.action a))
    (hU : ∀ u : Gn.N (n+1) Fv,U (i.action u.val))
    (hcov : ∀ u : Gn.N (n+1) Fv,∀ z,
      L (ρ (i.action u.val) z)=(Place.inf w).psi (globalSimpleRootSum u) • L z)
    (X : E) (hXs : SmoothUnitVector ρ X) (hX : Q X) :
    ∃ (φ : P→ℂ) (Y : E),
      HasCompactSupportModulo (mirabolicUnipotentInclusion n Fv) φ ∧ Q Y ∧
      L Y=L X ∧ ∀ q : P,L (ρ (i.action q.val) Y)=φ q • L Y := by
  obtain ⟨f,hf,hfc,Y,_,hYQ,hY⟩ := exists_archimedean_mirabolic_test_with w ρ hρ hnorm L
    Q M U hQ n i hM hU hcov X hXs hX
  let c (q : P) := mirabolicColumnUnipotent n Fv
    (Multiplicative.ofAdd (mirabolic_eq_column_mul_levi q).choose)
  let φ (q : P) : ℂ := (Place.inf w).psi (globalSimpleRootSum (c q))*f (mirabolicTopLeft q)
  have hφc : HasCompactSupportModulo (mirabolicUnipotentInclusion n Fv) φ :=
    HasCompactSupportModulo.mirabolic_of_levi f φ hfc (fun q hq hzero=>hq (by simp [φ,hzero]))
  have hY₀ : L Y=L X := by
    have h := hY (1:Gn n Fv)
    rw [hf,one_smul,map_one,map_one,ContinuousLinearMap.one_apply] at h
    exact h
  refine ⟨φ,Y,hφc,hYQ,hY₀,fun q=>?_⟩
  have hq : q.val=(c q).val*(mirabolicLevi n Fv (mirabolicTopLeft q)).val :=
    congrArg Subtype.val (mirabolic_eq_column_mul_levi q).choose_spec
  rw [hq,map_mul,map_mul,ContinuousLinearMap.mul_apply,hY₀]
  change L (ρ (i.action (c q).val) (ρ (i.levi.action (mirabolicTopLeft q)) Y))=_
  rw [hcov,hY,smul_smul]

end MirabolicSynthesis

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "G" => AdelicGL (n+1) K
local notation "R" => ArchMatrixAlgebra (n+1) K
variable (μ : Measure (normOneGL (n+1) K)) [μ.IsHaarMeasure]
variable (χ : Multiplicative ℝ→*Circle) (S : ClosedSubmodule ℂ (cuspHilbert μ))
local notation "B" => boundedConstituent χ μ S
variable (hS : IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ) S)
local notation "ρ" => boundedConstituentAction χ μ (Nat.succ_pos n) S hS

/-- Native finite-place compact mirabolic tests are obtained in the
actual rapid linear subspace, preserving all previously fixed
closed local factor conditions. -/
theorem exists_rapidFinitePlaceFactor (v : FinPlace K)
    (C : ClosedSubmodule ℂ B)
    (hC : ∀ a : FinitePlaceGL (n+1) v,∀ x∈C,ρ (placeGLEmbed (n+1) (.fin v) a) x∈C)
    (x : B) (hx : x∈C) (hxr : IsRapidBoundedCusp μ χ S x)
    (hx₁ : boundedWhittakerAt μ χ S 1 x=1)
    (f : Gn n (Place.fin v).Completion→ℂ) (hf : IsMirabolicCompactTest v f) (hf₁ : f 1=1) :
    ∃ y : B,y∈C ∧ IsRapidBoundedCusp μ χ S y ∧ boundedWhittakerAt μ χ S 1 y=1 ∧
      y∈whittakerPlaceFactorClosed μ χ S (.fin v) (finiteWhittakerTestMultiplier v f) ∧
        IsFinitePlaceSmoothBoundedCusp μ χ S hS v y := by
  let Q := rapidBoundedCuspSubmodule μ χ S
  letI : TotallyDisconnectedSpace (FinitePlaceGL (n+1) v) := finitePlaceGL_totallyDisconnected (n+1) v
  obtain ⟨y,hy,hyr,hy₁,hyf,hys⟩ := exists_boundedConstituent_finitePlaceFactor_with_submodule
    v μ χ S hS C hC Q (fun a x hx=>isRapidBoundedCusp_translate μ χ S hS hx _)
    (fun L hc x hx=>isRapidBoundedCusp_compactAverage μ χ S hS
      (placeGLEmbed (n+1) (.fin v)) (continuous_placeGLEmbed (n+1) (.fin v)) L hc hx)
    x hx hxr hx₁ f hf hf₁
  exact ⟨y,hy,hyr,hy₁,hyf,hys⟩

theorem finiteWhittakerTestMultiplier_compact (v : FinPlace K)
    (f : Gn n (Place.fin v).Completion→ℂ) (hf : IsMirabolicCompactTest v f) :
    HasCompactSupportModulo (mirabolicUnipotentInclusion n (Place.fin v).Completion)
      (finiteWhittakerTestMultiplier v f) := by
  apply HasCompactSupportModulo.mirabolic_of_levi f _ hf.2.2
  intro p hp he
  apply hp
  simp [finiteWhittakerTestMultiplier,he]

/-- Smooth the entire Archimedean action after the finite-place tests;
choose a normalized vector without losing the fixed finite factors. -/
theorem exists_normalizedRapidArchSmooth
    (C : ClosedSubmodule ℂ B)
    (hC : ∀ a : Rˣ,∀ x∈C,boundedArchAction μ χ S hS a x∈C)
    (x : B) (hx : x∈C) (hxr : IsRapidBoundedCusp μ χ S x)
    (hx₁ : boundedWhittakerAt μ χ S 1 x=1) :
    ∃ y : B,y∈C ∧ IsArchRapidSmooth μ χ S hS y ∧ boundedWhittakerAt μ χ S 1 y=1 := by
  let L := boundedWhittakerAt μ χ S 1
  have hn : {z : B|L z≠0}∈𝓝 x :=
    (isOpen_ne_fun L.continuous continuous_const).mem_nhds (by
      change L x≠0; rw [hx₁]; exact one_ne_zero)
  obtain ⟨ε,hε,hεsub⟩ := Metric.mem_nhds_iff.mp hn
  obtain ⟨y,hy,hclose,hclosed⟩ := exists_rapidArchSmooth_near μ χ S hS x hxr hε
  have hyC := hclosed C (fun a=>hC a x hx)
  have hne : L y≠0 := hεsub (by rwa [Metric.mem_ball,dist_eq_norm])
  refine ⟨(L y)⁻¹•y,C.smul_mem _ hyC,IsArchRapidSmooth.smul μ χ S hS hy _,?_⟩
  rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hne]

variable (χ₁ χ₂ : Multiplicative ℝ→*Circle)
variable (S₁ S₂ : ClosedSubmodule ℂ (cuspHilbert μ))
variable (hS₁ : IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ₁) S₁)
variable (hS₂ : IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ₂) S₂)
local notation "B₁" => boundedConstituent χ₁ μ S₁
local notation "B₂" => boundedConstituent χ₂ μ S₂
local notation "τ₁" => boundedArchAction μ χ₁ S₁ hS₁
local notation "τ₂" => boundedArchAction μ χ₂ S₂ hS₂
local notation "ρ₁" => boundedConstituentAction χ₁ μ (Nat.succ_pos n) S₁ hS₁
local notation "ρ₂" => boundedConstituentAction χ₂ μ (Nat.succ_pos n) S₂ hS₂

variable (w : InfinitePlace K)
local notation "Fv" => Place.Completion (Place.inf w)
local notation "v" => Place.inf w
local notation "J" => PlaceGL (n+1) v
local notation "P" => mirabolicSubgroup (n+1) Fv

set_option maxHeartbeats 1600000 in
/-- At one of the actual infinite places, construct a common normalized
compact mirabolic test for two genuine cusp vectors. The entire
Archimedean orbit stays smooth in every weighted graph norm, and
all earlier closed local conditions are retained. -/
theorem exists_shared_rapidArchimedeanPlaceFactor
    (C₁ : ClosedSubmodule ℂ B₁) (C₂ : ClosedSubmodule ℂ B₂)
    (hC₁ : ∀ a : J,∀ x∈C₁,ρ₁ (placeGLEmbed (n+1) v a) x∈C₁)
    (hC₂ : ∀ a : J,∀ x∈C₂,ρ₂ (placeGLEmbed (n+1) v a) x∈C₂)
    (x₁ : B₁) (x₂ : B₂) (hx₁ : x₁∈C₁) (hx₂ : x₂∈C₂)
    (hr₁ : IsArchRapidSmooth μ χ₁ S₁ hS₁ x₁) (hr₂ : IsArchRapidSmooth μ χ₂ S₂ hS₂ x₂)
    (h₁ : boundedWhittakerAt μ χ₁ S₁ 1 x₁=1)
    (h₂ : boundedWhittakerAt μ χ₂ S₂ 1 x₂=1) :
    ∃ (φ : P→ℂ) (y₁ : B₁) (y₂ : B₂),
      HasCompactSupportModulo (mirabolicUnipotentInclusion n Fv) φ ∧
      y₁∈C₁ ∧ y₂∈C₂ ∧ IsArchRapidSmooth μ χ₁ S₁ hS₁ y₁ ∧
      IsArchRapidSmooth μ χ₂ S₂ hS₂ y₂ ∧
      boundedWhittakerAt μ χ₁ S₁ 1 y₁=1 ∧ boundedWhittakerAt μ χ₂ S₂ 1 y₂=1 ∧
      y₁∈whittakerPlaceFactorClosed μ χ₁ S₁ v φ ∧
      y₂∈whittakerPlaceFactorClosed μ χ₂ S₂ v φ := by
  letI : NormedAddCommGroup (boundedCusp (n+1) K) := (boundedCusp (n+1) K).normedAddCommGroup
  letI : NormedAddCommGroup B₁ := (boundedConstituent χ₁ μ S₁).normedAddCommGroup
  letI : NormedAddCommGroup B₂ := (boundedConstituent χ₂ μ S₂).normedAddCommGroup
  letI : NormedSpace ℂ B₁ := (boundedConstituent χ₁ μ S₁).normedSpace
  letI : NormedSpace ℂ B₂ := (boundedConstituent χ₂ μ S₂).normedSpace
  letI : CompleteSpace (boundedConstituent χ₁ μ S₁).toSubmodule :=
    (boundedConstituent χ₁ μ S₁).isClosed.completeSpace_coe
  letI : CompleteSpace (boundedConstituent χ₂ μ S₂).toSubmodule :=
    (boundedConstituent χ₂ μ S₂).isClosed.completeSpace_coe
  let σ : Rˣ→*((B₁×B₂)→L[ℂ](B₁×B₂)) :=
    {toFun := fun a=>(τ₁ a).prodMap (τ₂ a)
     map_one' := by ext z <;> simp
     map_mul' a b := by ext z <;> simp [map_mul]}
  have hσ (z : B₁×B₂) : Continuous fun a=>σ a z :=
    (boundedArchAction_continuous μ χ₁ S₁ hS₁ z.1).prodMk
      (boundedArchAction_continuous μ χ₂ S₂ hS₂ z.2)
  have hn (a : Rˣ) (z : B₁×B₂) : ‖σ a z‖=‖z‖ := by
    change max ‖τ₁ a z.1‖ ‖τ₂ a z.2‖=max ‖z.1‖ ‖z.2‖
    rw [norm_boundedArchAction,norm_boundedArchAction]
  let X : B₁×B₂ := (x₁,x₂)
  have hXs : SmoothUnitVector σ X := by
    have he (a : R) : unitOrbit σ X a=(unitOrbit τ₁ x₁ a,unitOrbit τ₂ x₂ a) := by
      by_cases ha : IsUnit a
      · simp only [unitOrbit,dite_eq_left ha]; rfl
      · simp [unitOrbit,ha] <;> rfl
    unfold SmoothUnitVector
    rw [show unitOrbit σ X=(fun a=>(unitOrbit τ₁ x₁ a,unitOrbit τ₂ x₂ a)) from funext he]
    exact (IsArchRapidSmooth.smooth μ χ₁ S₁ hS₁ hr₁).prodMk
      (IsArchRapidSmooth.smooth μ χ₂ S₂ hS₂ hr₂)
  let i := archPlaceAffineGLMap w (n:=n)
  let M (a : Rˣ) : Prop := ∃ g : J,a=archUnitSingle w g
  let U (a : Rˣ) : Prop := M a ∧ determinantModulus (n+1) K (archUnitEmbed a)=1
  let C : ClosedSubmodule ℂ (B₁×B₂) :=
    ClosedSubmodule.comap (ContinuousLinearMap.fst ℂ B₁ B₂) C₁ ⊓
      ClosedSubmodule.comap (ContinuousLinearMap.snd ℂ B₁ B₂) C₂
  have hCM (a : Rˣ) (ha : M a) (z : B₁×B₂) (hz : z∈C) : σ a z∈C := by
    obtain ⟨g,rfl⟩ := ha
    change z.1∈C₁ ∧ z.2∈C₂ at hz
    change τ₁ (archUnitSingle w g) z.1∈C₁ ∧ τ₂ (archUnitSingle w g) z.2∈C₂
    change ρ₁ (archUnitEmbed (archUnitSingle w g)) z.1∈C₁ ∧
      ρ₂ (archUnitEmbed (archUnitSingle w g)) z.2∈C₂
    rw [archUnitEmbed_single]
    exact ⟨hC₁ g _ hz.1,hC₂ g _ hz.2⟩
  let Q₁ (z : B₁×B₂) := IsArchRapidSmooth μ χ₁ S₁ hS₁ z.1
  let Q₂ (z : B₁×B₂) := IsArchRapidSmooth μ χ₂ S₂ hS₂ z.2
  have hQ₁ : RowSynthesisStable σ Q₁ M U :=
    RowSynthesisStable.comap σ τ₁ (ContinuousLinearMap.fst ℂ B₁ B₂) (fun _ _=>rfl) hσ hn
      (isArchRapidSmooth_rowSynthesisStable μ χ₁ S₁ hS₁ M U (fun _ hu=>hu.2))
  have hQ₂ : RowSynthesisStable σ Q₂ M U :=
    RowSynthesisStable.comap σ τ₂ (ContinuousLinearMap.snd ℂ B₁ B₂) (fun _ _=>rfl) hσ hn
      (isArchRapidSmooth_rowSynthesisStable μ χ₂ S₂ hS₂ M U (fun _ hu=>hu.2))
  have hQ := RowSynthesisStable.and σ
    (RowSynthesisStable.closedSubmodule σ hσ hn C M U hCM (fun a ha=>hCM a ha.1))
    (RowSynthesisStable.and σ hQ₁ hQ₂)
  let T := OutsidePlace (n:=n) v
  let L₁ := boundedWhittakerOutside μ χ₁ S₁ v
  let L₂ := boundedWhittakerOutside μ χ₂ S₂ v
  let L := L₁.prodMap L₂
  have hcov (u : Gn.N (n+1) Fv) (z : B₁×B₂) :
      L (σ (i.action u.val) z)=(Place.inf w).psi (globalSimpleRootSum u) • L z := by
    change (L₁ (ρ₁ (archUnitEmbed (archUnitSingle w u.val)) z.1),
      L₂ (ρ₂ (archUnitEmbed (archUnitSingle w u.val)) z.2))=_
    rw [archUnitEmbed_single]
    exact Prod.ext (boundedWhittakerOutside_unipotent μ χ₁ S₁ hS₁ v u z.1)
      (boundedWhittakerOutside_unipotent μ χ₂ S₂ hS₂ v u z.2)
  obtain ⟨φ,Y,hφc,hYQ,hY₀,hYq⟩ := exists_compact_archimedean_mirabolic_factor w σ hσ hn L
    _ M U hQ i (fun a=>⟨a,rfl⟩) (fun u=>⟨⟨u.val,rfl⟩,archUnitEmbed_single_unipotent w u⟩)
    hcov X hXs ⟨⟨hx₁,hx₂⟩,hr₁,hr₂⟩
  have h₀₁ : L₁ Y.1=L₁ X.1 := congrArg Prod.fst hY₀
  have h₀₂ : L₂ Y.2=L₂ X.2 := congrArg Prod.snd hY₀
  have h₁' : boundedWhittakerAt μ χ₁ S₁ 1 Y.1=1 :=
    (congrArg (fun b : T→ᵇℂ=>b ⟨1,map_one _⟩) h₀₁).trans h₁
  have h₂' : boundedWhittakerAt μ χ₂ S₂ 1 Y.2=1 :=
    (congrArg (fun b : T→ᵇℂ=>b ⟨1,map_one _⟩) h₀₂).trans h₂
  have hYC : Y.1∈C₁ ∧ Y.2∈C₂ := hYQ.1
  refine ⟨φ,Y.1,Y.2,hφc,hYC.1,hYC.2,hYQ.2.1,hYQ.2.2,h₁',h₂',?_,?_⟩
  · apply (mem_whittakerPlaceFactorClosed_iff μ χ₁ S₁ v φ _).mpr
    intro g hg q
    have h := congrArg (fun b : T→ᵇℂ=>b ⟨g,hg⟩) (congrArg Prod.fst (hYq q))
    change boundedWhittakerAt μ χ₁ S₁ g (ρ₁ (archUnitEmbed (archUnitSingle w q.val)) Y.1)=
      φ q * boundedWhittakerAt μ χ₁ S₁ g Y.1 at h
    rw [archUnitEmbed_single,boundedWhittakerAt_translate] at h
    exact h
  · apply (mem_whittakerPlaceFactorClosed_iff μ χ₂ S₂ v φ _).mpr
    intro g hg q
    have h := congrArg (fun b : T→ᵇℂ=>b ⟨g,hg⟩) (congrArg Prod.snd (hYq q))
    change boundedWhittakerAt μ χ₂ S₂ g (ρ₂ (archUnitEmbed (archUnitSingle w q.val)) Y.2)=
      φ q * boundedWhittakerAt μ χ₂ S₂ g Y.2 at h
    rw [archUnitEmbed_single,boundedWhittakerAt_translate] at h
    exact h

end TruthMines.Core.NumberTheory.Automorphic.Global
end
