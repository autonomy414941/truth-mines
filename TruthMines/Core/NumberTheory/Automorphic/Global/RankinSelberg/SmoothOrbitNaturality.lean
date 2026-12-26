/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.Whittaker.ArchimedeanSmoothRowSynthesis
public import TruthMines.Core.NumberTheory.Automorphic.Global.Whittaker.ArchimedeanOrbitSmoothing
public import TruthMines.Core.NumberTheory.Automorphic.Global.Whittaker.ArchimedeanMirabolicSynthesis

/-! # Naturality of compact smoothing and row Fourier synthesis -/

@[expose] public noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical ContDiff FourierTransform SchwartzMap
namespace TruthMines.Core.NumberTheory.Automorphic.Global

variable {A E Y : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  [FiniteDimensional ℝ A] [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
variable (ρ : Aˣ→*(E→L[ℂ]E)) (τ : Aˣ→*(Y→L[ℂ]Y))
variable (P : E→L[ℂ]Y) (hP : ∀ a x,P (ρ a x)=τ a (P x))

theorem smoothUnitVector_smul (x : E) (hx : SmoothUnitVector ρ x) (a : ℂ) :
    SmoothUnitVector ρ (a•x) := by
  unfold SmoothUnitVector at hx ⊢
  rw [show unitOrbit ρ (a•x)=(fun v=>a•unitOrbit ρ x v) from funext (unitOrbit_smul ρ a x)]
  exact contDiffOn_const.smul hx

include hP in
theorem smoothUnitVector_intertwines (x : E) (hx : SmoothUnitVector ρ x) :
    SmoothUnitVector τ (P x) := by
  have he (a : A) : unitOrbit τ (P x) a=P (unitOrbit ρ x a) := by
    by_cases ha : IsUnit a
    · simp only [unitOrbit,dite_eq_left ha,hP]
    · simp [unitOrbit,ha]
  unfold SmoothUnitVector at hx ⊢
  rw [show unitOrbit τ (P x)=P ∘ unitOrbit ρ x from funext he]
  exact (P.restrictScalars ℝ).contDiff.comp_contDiffOn hx

include hP in
/-- The same normalized measure and compact test give compatible
smooth vectors upstairs and downstairs. -/
theorem smoothUnitVector_compactAverage_lift
    [MeasurableSpace Aˣ] [BorelSpace Aˣ] (ν : Measure Aˣ) [ν.IsHaarMeasure]
    (hρ : ∀ x,Continuous fun a=>ρ a x)
    (φ : A→ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hΩ : tsupport φ⊆unitAlgebraDomain A) (x : E) (f : Y) (hx : P x=f) :
    ∃ y : E,P y=compactUnitOrbitAverage τ ν φ f ∧ SmoothUnitVector ρ y := by
  let y := compactUnitOrbitAverage ρ ν φ x
  have hi := integrable_compactUnitOrbitAverage ρ hρ ν φ hφ.continuous hc hΩ x
  refine ⟨y,?_,smoothUnitVector_compactUnitOrbitAverage ρ hρ ν φ hφ hc hΩ x⟩
  change P (∫ a,φ a.val•ρ a x ∂ν)=∫ a,φ a.val•τ a f ∂ν
  rw [←P.integral_comp_comm hi]
  apply integral_congr_ae
  exact .of_forall fun a=>by
    change P (φ a.val•ρ a x)=φ a.val•τ a f
    rw [show P (φ a.val•ρ a x)=φ a.val•P (ρ a x) from (P.restrictScalars ℝ).map_smul _ _,
      hP,hx]

section Row
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

include hP in
/-- Compatible smooth lifts of a compact row section remain compatible
after its column Fourier synthesis, when the upstairs operator
growth along the column family is polynomial. -/
theorem smoothUnitVector_rowSynthesis_lift
    (hρ : ∀ x,Continuous fun a=>ρ a x)
    (D : Aˣ→ℝ) (hD : Continuous D) (hD₀ : ∀ a,0≤D a)
    (hDmul : ∀ a b,D (a*b)≤D a*D b)
    (hnorm : ∀ a x,‖ρ a x‖≤D a*‖x‖)
    (x : E) (hx : SmoothUnitVector ρ x) (f : Y) (hf : P x=f)
    (φ : V→ℂ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (o : Set V) (ho : IsOpen o) (hφo : tsupport φ⊆o)
    (b : V→Aˣ) (hb : ContDiffOn ℝ ∞ (fun y=>(b y:A)) o)
    (w : 𝓢(V,Y)) (hw : ∀ y,w y=φ y•τ (b y) f)
    (col : V→Aˣ) (hcol : Continuous col)
    (q : ℕ) (B₀ : ℝ) (hB₀ : 0≤B₀) (hgrowth : ∀ u,D (col u)≤B₀*(1+‖u‖)^q)
    (C : ℝ) (hC : 0≤C) (hval : ∀ u,‖(col u:A)‖≤C*(1+‖u‖))
    (hinv : ∀ u,‖(((col u)⁻¹:Aˣ):A)‖≤C*(1+‖u‖)) :
    ∃ y : E,P y=rowFourierSynthesis (fun u=>τ (col u)) w ∧ SmoothUnitVector ρ y := by
  obtain ⟨z,hz,hzval⟩ := exists_smoothCompactOrbitFamily ρ x hx φ hφ hφc ho hφo b hb
  let y := rowFourierSynthesis (fun u=>ρ (col u)) z
  have hy := smoothUnitVector_rowFourierSynthesis_of_polynomial_bound ρ hρ
    D hD hD₀ hDmul hnorm col hcol q B₀ hB₀ hgrowth C hC hval hinv z hz
  have hi := integrable_rowFourierSynthesis_of_polynomial_bound
    (fun u=>ρ (col u)) (fun x=>(hρ x).comp hcol) (D ∘ col) (hD.comp hcol)
    (fun u x=>hnorm _ _) q B₀ hB₀ hgrowth z
  refine ⟨y,?_,hy⟩
  exact rowFourierSynthesis_intertwines (fun u=>ρ (col u)) (fun u=>τ (col u))
    P (fun u x=>hP (col u) x) z w (fun u=>by rw [hzval,hw,map_smul,hP,hf]) hi

end Row

section Simultaneous
variable {Z : ℕ→Type*} [∀ k,NormedAddCommGroup (Z k)] [∀ k,NormedSpace ℂ (Z k)]
  [∀ k,CompleteSpace (Z k)]
variable (σ : (k : ℕ)→Aˣ→*(Z k→L[ℂ]Z k))
variable (J : (k : ℕ)→Z k→L[ℂ]Y)
variable (hJ : ∀ k a x,J k (σ k a x)=τ a (J k x))
variable (hσ : ∀ k x,Continuous fun a=>σ k a x)

include hJ hσ in
/-- Compact smoothing in a single Haar normalization lifts to every
member of a family of compatible Banach representations. -/
theorem exists_simultaneousSmoothUnitLifts_near
    (hτ : ∀ f,Continuous fun a=>τ a f) (f : Y)
    (hf : ∀ k,∃ x : Z k,J k x=f) {ε : ℝ} (hε : 0<ε) :
    ∃ y : Y,(∀ k,∃ x : Z k,J k x=y ∧ SmoothUnitVector (σ k) x) ∧
      ‖y-f‖<ε ∧ ∀ C : ClosedSubmodule ℂ Y,(∀ a,τ a f∈C)→y∈C := by
  letI : LocallyCompactSpace Aˣ := Units.isOpenEmbedding_val.locallyCompactSpace
  letI : MeasurableSpace Aˣ := borel Aˣ
  letI : BorelSpace Aˣ := ⟨rfl⟩
  let ν : Measure Aˣ := Measure.haar
  letI : ν.IsHaarMeasure := by dsimp [ν]; infer_instance
  obtain ⟨y,_,hclose,hclosed,φ,c,hφ,hc,hΩ,he⟩ :=
    exists_smoothUnitVector_near_with_average τ hτ ν f hε
  refine ⟨y,?_,hclose,hclosed⟩
  intro k
  obtain ⟨x,hx⟩ := hf k
  obtain ⟨z,hz,hzs⟩ := smoothUnitVector_compactAverage_lift (σ k) τ (J k) (hJ k)
    ν (hσ k) φ hφ hc hΩ x f hx
  refine ⟨c•z,?_,smoothUnitVector_smul (σ k) z hzs c⟩
  rw [map_smul,hz,he]

include hJ hσ in
/-- Simultaneous smooth lifts remain available under every compact row
synthesis for which all lifted actions have the requisite polynomial
column bounds. -/
theorem simultaneousSmoothUnitLifts_rowSynthesisStable
    (M U : Aˣ→Prop) (D : ℕ→Aˣ→ℝ)
    (hD : ∀ k,Continuous (D k)) (hD₀ : ∀ k a,0≤D k a)
    (hDmul : ∀ k a b,D k (a*b)≤D k a*D k b)
    (hnorm : ∀ k a x,‖σ k a x‖≤D k a*‖x‖)
    (hgrowth : ∀ k (ι : Type) [Fintype ι] (col : EuclideanSpace ℝ ι→Aˣ),
      (∀ u,U (col u))→∀ C : ℝ,0≤C→
      (∀ u,‖(col u:A)‖≤C*(1+‖u‖))→
      (∀ u,‖(((col u)⁻¹:Aˣ):A)‖≤C*(1+‖u‖))→
      ∃ (q : ℕ) (B : ℝ),0≤B ∧ ∀ u,D k (col u)≤B*(1+‖u‖)^q) :
    RowSynthesisStable τ (fun f=>∀ k,∃ x : Z k,J k x=f ∧ SmoothUnitVector (σ k) x) M U := by
  intro ι inst f hf φ hφ hφc o ho hφo b hb hbM w hw col hcol hU C hC hval hinv k
  obtain ⟨x,hx,hxs⟩ := hf k
  obtain ⟨q,B,hB,hbound⟩ := hgrowth k ι col hU C hC hval hinv
  exact smoothUnitVector_rowSynthesis_lift (σ k) τ (J k) (hJ k)
    (hσ k) (D k) (hD k) (hD₀ k) (hDmul k) (hnorm k)
    x hxs f hx φ hφ hφc o ho hφo b hb w hw col hcol q B hB hbound C hC hval hinv

end Simultaneous

section StabilityNaturality
variable {A₀ : Type*} [NormedRing A₀] [NormedAlgebra ℝ A₀] [CompleteSpace A₀]
  [FiniteDimensional ℝ A₀]

variable {E₀ Y₀ : Type*}
  [NormedAddCommGroup E₀] [NormedSpace ℂ E₀] [CompleteSpace E₀]
  [NormedAddCommGroup Y₀] [NormedSpace ℂ Y₀] [CompleteSpace Y₀]
variable (π : A₀ˣ→*(E₀→L[ℂ]E₀)) (δ : A₀ˣ→*(Y₀→L[ℂ]Y₀))
variable (J : E₀→L[ℂ]Y₀) (hJ : ∀ a x,J (π a x)=δ a (J x))

include hJ in
/-- Stability under row synthesis pulls back along continuous linear
intertwiners; this lets genuine closed conditions and all graph-norm
regularity be carried simultaneously in a pair of cusp spaces. -/
theorem RowSynthesisStable.comap
    (hπ : ∀ x,Continuous fun a=>π a x) (hnorm : ∀ a x,‖π a x‖=‖x‖)
    {Q : Y₀→Prop} {M U : A₀ˣ→Prop} (hQ : RowSynthesisStable δ Q M U) :
    RowSynthesisStable π (fun x=>Q (J x)) M U := by
  intro ι inst x hx φ hφ hc o ho hφo b hb hbM W hW col hcol hU C hC hv hi
  let Z := SchwartzMap.postcompCLM J W
  have hZ (u : EuclideanSpace ℝ ι) : Z u=φ u•δ (b u) (J x) := by
    change J (W u)=_
    rw [hW,map_smul,hJ]
  have h := hQ ι (J x) hx φ hφ hc o ho hφo b hb hbM Z hZ col hcol hU C hC hv hi
  have hP := rowFourierSynthesis_intertwines (fun u=>π (col u)) (fun u=>δ (col u))
    J (fun u x=>hJ (col u) x) W Z (fun _=>rfl)
      (integrable_rowFourierSynthesis _ (fun x=>(hπ x).comp hcol) (fun u x=>hnorm _ _) W)
  rw [hP]
  exact h

/-- Independent simultaneous properties are retained by exactly the
same compact row synthesis. -/
theorem RowSynthesisStable.and {Q₁ Q₂ : E₀→Prop} {M U : A₀ˣ→Prop}
    (h₁ : RowSynthesisStable π Q₁ M U) (h₂ : RowSynthesisStable π Q₂ M U) :
    RowSynthesisStable π (fun x=>Q₁ x ∧ Q₂ x) M U := by
  intro ι inst x hx φ hφ hc o ho hφo b hb hbM W hW col hcol hU C hC hv hi
  exact ⟨h₁ ι x hx.1 φ hφ hc o ho hφo b hb hbM W hW col hcol hU C hC hv hi,
    h₂ ι x hx.2 φ hφ hc o ho hφo b hb hbM W hW col hcol hU C hC hv hi⟩

/-- A true closed invariant condition survives the same compact
row/Fourier synthesis whenever the row and column group elements
stabilize it. -/
theorem RowSynthesisStable.closedSubmodule
    (hπ : ∀ x,Continuous fun a=>π a x) (hnorm : ∀ a x,‖π a x‖=‖x‖)
    (C : ClosedSubmodule ℂ E₀) (M U : A₀ˣ→Prop)
    (hM : ∀ a,M a→∀ x∈C,π a x∈C) (hU : ∀ a,U a→∀ x∈C,π a x∈C) :
    RowSynthesisStable π (fun x=>x∈C) M U := by
  intro ι inst x hx φ hφ hc o ho hφo b hb hbM W hW col hcol hcolU D hD hv hi
  have hWC (y : EuclideanSpace ℝ ι) : W y∈C := by
    rw [hW]
    exact C.smul_mem _ (hM _ (hbM y) _ hx)
  have hFC (u : EuclideanSpace ℝ ι) : (𝓕 W) u∈C := by
    rw [SchwartzMap.fourier_coe,Real.fourier_eq]
    refine continuous_integral_mem_closedSubmodule C
      ((Real.continuous_fourierChar.comp
        (continuous_id.inner continuous_const).neg).smul W.continuous)
      ((Real.fourierIntegral_convergent_iff u).2 W.integrable) ?_
    intro y
    change Real.fourierChar (-inner ℝ y u) • W y∈C
    rw [Circle.smul_def]
    exact C.smul_mem _ (hWC y)
  exact continuous_integral_mem_closedSubmodule C
    (continuous_isometric_evaluation _ (fun x=>(hπ x).comp hcol) (fun u x=>hnorm _ _) (𝓕 W).continuous)
    (integrable_rowFourierSynthesis _ (fun x=>(hπ x).comp hcol) (fun u x=>hnorm _ _) W)
    (fun u=>hU _ (hcolU u) _ (hFC u))

end StabilityNaturality

end TruthMines.Core.NumberTheory.Automorphic.Global
end
