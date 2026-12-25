/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.Reduction.NormOneParabolic
public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.VectorHaar
public import Mathlib.MeasureTheory.Measure.WithDensity

/-! # The exact Haar density of the norm-one line parabolic -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Matrix NumberField Set Topology MeasureTheory MeasureTheory.Measure
open scoped ENNReal Classical
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Global
open TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson

namespace TruthMines.Core.NumberTheory.Automorphic.Global.Reduction

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

/-- In left-unipotent times Levi coordinates, Haar has the weight
|a|^(n+1) on the free scalar of the line parabolic of GL_(n+1). -/
def lineHaarWeight (n : ℕ) (a : Idele K) : ℝ≥0∞ :=
  ENNReal.ofReal ((Idele.moduleCharacter a)^(n+1))

theorem lineHaarWeight_ne_zero (n : ℕ) (a : Idele K) : lineHaarWeight n a≠0 :=
  (ENNReal.ofReal_pos.mpr (pow_pos (Idele.moduleCharacter_pos a) _)).ne'

theorem lineHaarWeight_mul (n : ℕ) (a b : Idele K) :
    lineHaarWeight n (a*b)=lineHaarWeight n a*lineHaarWeight n b := by
  unfold lineHaarWeight
  rw [map_mul,mul_pow,ENNReal.ofReal_mul (pow_nonneg (Idele.moduleCharacter_pos a).le _)]

theorem continuous_lineHaarWeight (n : ℕ) : Continuous (lineHaarWeight (K:=K) n) :=
  ENNReal.continuous_ofReal.comp (Idele.continuous_moduleCharacter.pow _)

/-- The actual additive unipotent column transforms with exactly the
inverse determinant module of the adjoint of the Levi. -/
theorem map_parabolicColumn (hn : 0<n) (h : normOneGL n K) (a : Idele K)
    (u : Fin n→Adele K) :
    (dxVec (Fin n) K).map
      (fun v => u+(↑(Idele.unitsEquiv a)⁻¹:Adele K) • ((normalizedLevi h (Idele.unitsEquiv a)).val *ᵥ v)) =
        lineHaarWeight n a • dxVec (Fin n) K := by
  let aU := Idele.unitsEquiv a
  let g := GeneralLinearGroup.scalar (Fin n) aU⁻¹ * normalizedLevi h aU
  have ha : unitModule K aU=Idele.moduleCharacter a := by
    change Idele.moduleCharacter (Idele.unitsEquiv.symm (Idele.unitsEquiv a))=_
    rw [Idele.unitsEquiv.symm_apply_apply]
  have hg : determinantModulus n K g=((Idele.moduleCharacter a)^(n+1))⁻¹ := by
    dsimp [g]
    rw [map_mul,normalizedLevi_det hn,ha]
    have hscalar : determinantModulus n K (GeneralLinearGroup.scalar (Fin n) aU⁻¹) =
        ((Idele.moduleCharacter a)⁻¹)^n := by
      rw [← Idele.unitsEquiv.apply_symm_apply aU⁻¹,determinantModulus_scalar]
      change (unitModule K aU⁻¹)^n=_
      rw [map_inv,ha]
    rw [hscalar,← pow_succ,inv_pow]
  have he : (fun v => (↑aU⁻¹:Adele K) • ((normalizedLevi h aU).val*ᵥ v))=vectorEquiv n g := by
    funext v
    rw [vectorEquiv_apply]
    change _ = (Matrix.scalar (Fin n) (↑aU⁻¹:Adele K)*(normalizedLevi h aU).val)*ᵥ v
    rw [← Matrix.mulVec_mulVec]
    change _ = Matrix.diagonal (fun _ : Fin n => (↑aU⁻¹:Adele K)) *ᵥ ((normalizedLevi h aU).val*ᵥ v)
    funext j
    rw [Matrix.mulVec_diagonal]
    rfl
  let μ := dxVec (Fin n) K
  let : IsAddHaarMeasure μ := by unfold μ dxVec; infer_instance
  have hmap : μ.map (vectorEquiv n g)=lineHaarWeight n a • μ := by
    rw [map_vectorEquiv,hg,inv_inv,lineHaarWeight]
  rw [show (fun v => u+(↑aU⁻¹:Adele K) • ((normalizedLevi h aU).val*ᵥ v)) =
    (u+·) ∘ (vectorEquiv n g) from by rw [← he]; rfl,
      ← Measure.map_map (measurable_const_add u) (vectorEquiv n g).continuous.measurable,
      hmap,Measure.map_smul,map_add_left_eq_self]
  exact (measurable_const_add u).aemeasurable

local notation "Q" => normOneGL n K × Idele K × (Fin n→Adele K)

/-- Haar in product coordinates before transfer to the actual parabolic. -/
def parabolicCoordinateMeasure (μH : Measure (normOneGL n K)) (μA : Measure (Idele K)) : Measure Q :=
  (μH.prod (μA.prod (dxVec (Fin n) K))).withDensity (fun p => lineHaarWeight n p.2.1)

/-- Pushforward of the weighted product Haar in the genuine line-parabolic homeomorphism. -/
def lineParabolicHaar (hn : 0<n) (μH : Measure (normOneGL n K)) (μA : Measure (Idele K)) :
    Measure (normOneParabolic n K) :=
  (parabolicCoordinateMeasure μH μA).map (normOneParabolicIdeleHomeomorph hn)

variable (μH : Measure (normOneGL n K)) (μA : Measure (Idele K))
variable [SigmaFinite μH] [SigmaFinite μA]

omit [SigmaFinite μH] in
theorem lintegral_lineParabolicHaar (hn : 0<n) (f : normOneParabolic n K→ℝ≥0∞)
    (hf : Measurable f) :
    (∫⁻ p,f p ∂lineParabolicHaar hn μH μA) =
      ∫⁻ h,∫⁻ a,lineHaarWeight n a * (∫⁻ u,f (normOneParabolicElement hn h (Idele.unitsEquiv a) u) ∂dxVec (Fin n) K)
        ∂μA ∂μH := by
  let : IsAddHaarMeasure (dxVec (Fin n) K) := by unfold dxVec; infer_instance
  let : SigmaFinite (dxVec (Fin n) K) := IsAddHaarMeasure.sigmaFinite _
  let e := normOneParabolicIdeleHomeomorph (K:=K) hn
  have he := e.continuous.measurable
  let w : Q→ℝ≥0∞ := fun p=>lineHaarWeight n p.2.1
  have hw : Measurable w := (continuous_lineHaarWeight n).measurable.comp (measurable_fst.comp measurable_snd)
  have hfm : Measurable (f ∘ e) := hf.comp he
  change (∫⁻ p,f p ∂((μH.prod (μA.prod (dxVec (Fin n) K))).withDensity w).map e)=_
  rw [lintegral_map hf he]
  change (∫⁻ a,(f ∘ e) a ∂((μH.prod (μA.prod (dxVec (Fin n) K))).withDensity w))=_
  rw [lintegral_withDensity_eq_lintegral_mul _ hw hfm]
  rw [lintegral_prod _ (hw.mul hfm).aemeasurable]
  apply lintegral_congr
  intro h
  have hsec : Measurable (fun p : Idele K×(Fin n→Adele K) =>
      lineHaarWeight n p.1 * f (e (h,p))) :=
    ((continuous_lineHaarWeight _).measurable.comp measurable_fst).mul (hfm.comp measurable_prodMk_left)
  change (∫⁻ y : Idele K×(Fin n→Adele K), lineHaarWeight n y.1*f (e (h,y)) ∂μA.prod (dxVec (Fin n) K))=_
  rw [lintegral_prod _ hsec.aemeasurable]
  apply lintegral_congr
  intro a
  change (∫⁻ u,lineHaarWeight n a * f (e (h,a,u)) ∂dxVec (Fin n) K)=_
  have hfun : Measurable (fun u=>f (e (h,a,u))) :=
    hfm.comp (measurable_prodMk_left.comp measurable_prodMk_left)
  exact lintegral_const_mul _ hfun

variable [μH.IsHaarMeasure] [μA.IsHaarMeasure]

set_option maxHeartbeats 600000 in
theorem lintegral_lineParabolicHaar_left (hn : 0<n) (p : normOneParabolic n K)
    (f : normOneParabolic n K→ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x,f (p*x) ∂lineParabolicHaar hn μH μA) =
      ∫⁻ x,f x ∂lineParabolicHaar hn μH μA := by
  obtain ⟨⟨h₀,a₀,u₀⟩,rfl⟩ := (normOneParabolicIdeleHomeomorph hn).surjective p
  let f' (x : normOneParabolic n K) := f (normOneParabolicIdeleHomeomorph hn (h₀,a₀,u₀)*x)
  have hf' : Measurable f' := hf.comp (measurable_const_mul _)
  change (∫⁻ x,f' x ∂lineParabolicHaar hn μH μA)=_
  rw [lintegral_lineParabolicHaar _ _ _ _ hf',lintegral_lineParabolicHaar _ _ _ _ hf]
  unfold f'
  simp only [normOneParabolicIdeleHomeomorph_apply,normOneParabolicElement_mul,← map_mul]
  have hinner (h : normOneGL n K) (a : Idele K) :
      (∫⁻ u,f (normOneParabolicElement hn (h₀*h) (Idele.unitsEquiv (a₀*a))
        (u₀+(↑(Idele.unitsEquiv a₀)⁻¹:Adele K) • ((normalizedLevi h₀ (Idele.unitsEquiv a₀)).val *ᵥ u))) ∂dxVec (Fin n) K) =
        lineHaarWeight n a₀ * (∫⁻ u,f (normOneParabolicElement hn (h₀*h) (Idele.unitsEquiv (a₀*a)) u) ∂dxVec (Fin n) K) := by
    let r : (Fin n→Adele K)→Q := fun u => (h₀*h,a₀*a,u)
    have hr : Measurable r := measurable_const.prodMk (measurable_const.prodMk measurable_id)
    let e : Q ≃ₜ normOneParabolic n K := normOneParabolicIdeleHomeomorph hn
    have he : Measurable (e : Q → normOneParabolic n K) := e.continuous.measurable
    have he' : Measurable (f ∘ (e : Q → normOneParabolic n K)) := hf.comp he
    have hr' : Measurable ((f ∘ (e : Q → normOneParabolic n K)) ∘ r) := he'.comp hr
    have hrEq : (fun u : Fin n→Adele K=>f (normOneParabolicElement hn (h₀*h) (Idele.unitsEquiv (a₀*a)) u)) =
        ((f ∘ (e : Q → normOneParabolic n K)) ∘ r) := by
      funext u
      change _ = f (normOneParabolicIdeleHomeomorph hn (h₀*h,a₀*a,u))
      rw [normOneParabolicIdeleHomeomorph_apply]
    have hfu : Measurable (fun u : Fin n→Adele K=>f (normOneParabolicElement hn (h₀*h) (Idele.unitsEquiv (a₀*a)) u)) := by rw [hrEq]; exact hr'
    have hc : Continuous (fun u : Fin n→Adele K => u₀+(↑(Idele.unitsEquiv a₀)⁻¹:Adele K) • ((normalizedLevi h₀ (Idele.unitsEquiv a₀)).val*ᵥ u)) := by
      have hmat : Continuous (fun u : Fin n→Adele K => (normalizedLevi h₀ (Idele.unitsEquiv a₀)).val *ᵥ u) :=
        continuous_const.matrix_mulVec continuous_id
      have hsm : Continuous (fun u : Fin n→Adele K => (↑(Idele.unitsEquiv a₀)⁻¹:Adele K) • ((normalizedLevi h₀ (Idele.unitsEquiv a₀)).val*ᵥ u)) :=
        continuous_pi (fun i => by
          change Continuous (fun u => (↑(Idele.unitsEquiv a₀)⁻¹:Adele K) * ((normalizedLevi h₀ (Idele.unitsEquiv a₀)).val*ᵥ u) i)
          exact continuous_const.mul ((continuous_apply i).comp hmat))
      exact continuous_const.add hsm
    let F (v : Fin n→Adele K) := f (normOneParabolicElement hn (h₀*h) (Idele.unitsEquiv (a₀*a)) v)
    let T (v : Fin n→Adele K) := u₀+(↑(Idele.unitsEquiv a₀)⁻¹:Adele K) • ((normalizedLevi h₀ (Idele.unitsEquiv a₀)).val*ᵥ v)
    change (∫⁻ u,F (T u) ∂dxVec (Fin n) K)=_
    calc
      _ = ∫⁻ u,F u ∂(dxVec (Fin n) K).map T := (lintegral_map hfu hc.measurable).symm
      _ = _ := by rw [show (dxVec (Fin n) K).map T=_ from map_parabolicColumn hn h₀ a₀ u₀,lintegral_smul_measure]; rfl
  simp_rw [hinner]
  have hEq (a : Idele K) (x : ℝ≥0∞) :
      lineHaarWeight n a*(lineHaarWeight n a₀*x)=lineHaarWeight n (a₀*a)*x := by
    rw [lineHaarWeight_mul,← mul_assoc,mul_comm (lineHaarWeight n a)]
  simp_rw [hEq]
  let L (h : normOneGL n K) (a : Idele K) :=
    lineHaarWeight n a*(∫⁻ u,f (normOneParabolicElement hn h (Idele.unitsEquiv a) u) ∂dxVec (Fin n) K)
  change (∫⁻ h,∫⁻ a,L (h₀*h) (a₀*a) ∂μA ∂μH)=∫⁻ h,∫⁻ a,L h a ∂μA ∂μH
  calc
    _ = ∫⁻ h,∫⁻ a,L (h₀*h) a ∂μA ∂μH :=
      lintegral_congr (fun h=>lintegral_mul_left_eq_self (L (h₀*h)) a₀)
    _ = _ := lintegral_mul_left_eq_self (fun h=>∫⁻ a,L h a ∂μA) h₀

end TruthMines.Core.NumberTheory.Automorphic.Global.Reduction
