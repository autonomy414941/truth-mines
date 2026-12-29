-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.RealOrbitalFreeBounds4
public import TruthMines.Results.GL4BeyondEndoscopy.PrincipalCompactSupport4

/-! # Uniform estimates for the actual mixed and elliptic normalized orbital integrals -/

@[expose] public noncomputable section
set_option autoImplicit false

open MeasureTheory MeasureTheory.Measure Set Matrix Filter
open scoped Classical ENNReal Matrix BigOperators Polynomial
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.MeasureTheory.InverseCoset
open TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta

namespace TruthMines.Results.GL4BeyondEndoscopy

local notation "G2" => Gn 2 ℝ
local notation "K2" => orthInGL 2
local notation "K4" => orthInGL 4
local notation "M2" => Matrix (Fin 2) (Fin 2) ℝ
local notation "M4" => Matrix (Fin 4) (Fin 4) ℝ
local notation "Z" => M2×K4

theorem admissible_uniform_testBound4 (f : RealGL4→ℂ) (hf : IsAdmissibleArchTest4 f) :
    ∃ B : ℝ,0<B ∧ ∀ g,‖f g‖≤B := by
  let F := descend posCenterSubgroup4 f hf.center_inv
  have hF : Continuous F := Continuous.quotient_lift
    ((admissibleArchTest4_continuous f hf).comp continuous_inv) _
  obtain ⟨B,hB⟩ := hf.compact_mod_center.bddAbove_image hF.norm.continuousOn
  refine ⟨max 1 B,lt_of_lt_of_le zero_lt_one (le_max_left _ _),fun g=>?_⟩
  by_cases hz : f g=0
  · rw [hz,norm_zero]; exact zero_le_one.trans (le_max_left _ _)
  · have hm : inverseCoset posCenterSubgroup4 g∈tsupport F := subset_tsupport F (by
      change F (inverseCoset posCenterSubgroup4 g)≠0
      rwa [show F (inverseCoset posCenterSubgroup4 g)=f g from descend_inverseCoset _ _ _ _])
    exact (show ‖f g‖≤B from by
      have h := hB ⟨_,hm,rfl⟩
      simpa only [F,descend_inverseCoset] using h).trans (le_max_right _ _)

theorem admissible_uniform_entries4 (f : RealGL4→ℂ) (hf : IsAdmissibleArchTest4 f) :
    ∃ R : ℝ,0<R ∧ ∀ (g : RealGL4) (k : K4),|g.val.det|=1 → f g≠0 →
      ∀ i j,|((k.val*g*k.val⁻¹).val) i j| ≤R := by
  let : CompactSpace K4 := isCompact_iff_compactSpace.mp (isCompact_orthInGL 4)
  obtain ⟨S,hS,hSc⟩ := admissibleArchTest4_compact_detOne f hf
  let J (p : K4×M4) : M4 := p.1.val.val*p.2*(p.1.val⁻¹).val
  let T := J '' ((univ:Set K4) ×ˢ S)
  have hJ : Continuous J := by
    apply Continuous.mul
    · exact (((realGL_chart 4).continuous.comp (continuous_subtype_val.comp continuous_fst)).mul continuous_snd)
    · exact (realGL_chart 4).continuous.comp ((continuous_subtype_val.comp continuous_fst).inv)
  have hT : IsCompact T := (isCompact_univ.prod hS).image hJ
  let U := ⋃ i : Fin 4,⋃ j : Fin 4,(fun A : M4=>|A i j|) '' T
  have hU : IsCompact U := isCompact_iUnion fun i=>isCompact_iUnion fun j=>
    hT.image (((continuous_apply j).comp (continuous_apply i)).abs)
  obtain ⟨R,hR⟩ := hU.bddAbove
  refine ⟨max 1 R,lt_of_lt_of_le zero_lt_one (le_max_left _ _),fun g k hg hfg i j=>?_⟩
  apply (hR (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨j,?_⟩⟩ : |((k.val*g*k.val⁻¹).val) i j|∈U)).trans (le_max_right _ _)
  exact ⟨(k.val*g*k.val⁻¹).val,⟨(k,g.val),⟨mem_univ _,hSc g hg hfg⟩,rfl⟩,rfl⟩

theorem GL4_det_of_charpoly4 (g : RealGL4) (b : Fin 3→ℝ) (c : ℝ)
    (h : g.val.charpoly=steinbergCharPoly 4 b c) : g.val.det=c := by
  have hh := congrArg (fun q : ℝ[X]=>q.coeff 0) h
  have hd := Matrix.det_eq_sign_charpoly_coeff g.val
  norm_num [steinbergCharPoly4_eq,Polynomial.coeff_sub,Polynomial.coeff_add,Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow,Polynomial.coeff_X] at hh
  norm_num at hd
  exact hd.trans hh

theorem blockPair_conj_det4 (A B g h : G2) (X : M2) (k : K4) :
    (k.val⁻¹*realPairBlockGL4 (g⁻¹*A*g) (h⁻¹*B*h) X*k.val).val.det=(realBlockDiag4 A B).val.det := by
  have hdet {n : ℕ} (a b : Gn n ℝ) : (b⁻¹*a*b).val.det=a.val.det := by
    simp only [Units.val_mul,Matrix.det_mul]
    have he : (b⁻¹).val.det*b.val.det=1 := by
      rw [←Matrix.det_mul,←Units.val_mul,inv_mul_cancel,Units.val_one,Matrix.det_one]
    rw [mul_right_comm,he,one_mul]
  rw [hdet]
  change (realPairBlockMat4 (g⁻¹*A*g).val (h⁻¹*B*h).val X).det=(realPairBlockMat4 A.val B.val 0).det
  rw [realPairBlockMat4_det,realPairBlockMat4_det,hdet,hdet]

private theorem blockEntrySupport4 (f : RealGL4→ℂ) (R : ℝ)
    (hR : ∀ (g : RealGL4) (k : K4),|g.val.det|=1 → f g≠0 →
      ∀ i j,|((k.val*g*k.val⁻¹).val) i j| ≤R)
    (A B g h : G2) (X : M2) (k : K4) (hd : |(realBlockDiag4 A B).val.det|=1)
    (hn : f (k.val⁻¹*realPairBlockGL4 (g⁻¹*A*g) (h⁻¹*B*h) X*k.val)≠0) :
    (g⁻¹*A*g).val∈entryBox2_4 R ∧ (h⁻¹*B*h).val∈entryBox2_4 R ∧ X∈entryBox2_4 R := by
  let G := k.val⁻¹*realPairBlockGL4 (g⁻¹*A*g) (h⁻¹*B*h) X*k.val
  have hh := hR G k ((blockPair_conj_det4 A B g h X k).symm ▸ hd) hn
  have he : k.val*G*k.val⁻¹=realPairBlockGL4 (g⁻¹*A*g) (h⁻¹*B*h) X := by unfold G; group
  rw [he] at hh
  have he' : (realPairBlockGL4 (g⁻¹*A*g) (h⁻¹*B*h) X).val=
      upperBlocks (by decide : 2≤4) (g⁻¹*A*g).val X (h⁻¹*B*h).val := rfl
  rw [he'] at hh
  refine ⟨fun i j=>?_,fun i j=>?_,fun i j=>?_⟩
  · simpa only [upperBlocks_apply_head_head] using hh (Fin.castLE (by decide : 2≤4) i) (Fin.castLE (by decide : 2≤4) j)
  · simpa only [upperBlocks_apply_tail_tail] using hh (tailIndex (by decide : 2≤4) i) (tailIndex (by decide : 2≤4) j)
  · simpa only [upperBlocks_apply_head_tail] using hh (Fin.castLE (by decide : 2≤4) i) (tailIndex (by decide : 2≤4) j)

theorem measurable_crossSylvester4 (A B : M2) : Measurable (crossSylvester4 A B) := by
  have h : Continuous (crossSylvester4 A B) := by
    unfold crossSylvester4
    exact (continuous_const.mul continuous_id).sub (continuous_id.mul continuous_const)
  exact h.measurable

def crossBox4 (a b : G2) (R : ℝ) : Set M2 :=
  crossSylvester4 a.val b.val ⁻¹' entryBox2_4 R

theorem crossBox4_measurable (a b : G2) (R : ℝ) : MeasurableSet (crossBox4 a b R) :=
  measurable_crossSylvester4 a.val b.val (entryBox2_4_measurable R)

theorem crossBox4_measure (a b : G2) (R : ℝ) (h : (crossSylvesterMatrix4 a.val b.val).det≠0) :
    realMatrixMeasure 2 (crossBox4 a b R)=
      ENNReal.ofReal |(crossSylvesterMatrix4 a.val b.val).det⁻¹| * realMatrixMeasure 2 (entryBox2_4 R) := by
  rw [crossBox4,←Measure.map_apply (measurable_crossSylvester4 a.val b.val) (entryBox2_4_measurable R),
    crossSylvester_map_volume4 _ _ h,Measure.smul_apply,smul_eq_mul]

def blockFreeIntegrand4 {Y₁ Y₂ : Type*} (g₁ : Y₁→G2) (g₂ : Y₂→G2) (A B : G2)
    (f : RealGL4→ℂ) (q : (Y₁×Y₂)×Z) : ℝ≥0∞ :=
  let a := (g₁ q.1.1)⁻¹*A*g₁ q.1.1
  let b := (g₂ q.1.2)⁻¹*B*g₂ q.1.2
  ENNReal.ofReal ‖f (q.2.2.val⁻¹*realPairBlockGL4 a b (crossSylvester4 a.val b.val q.2.1)*q.2.2.val)‖

theorem blockFreeIntegrand4_eq {Y₁ Y₂ : Type*} (g₁ : Y₁→G2) (g₂ : Y₂→G2) (A B : G2)
    (f : RealGL4→ℂ) (q : (Y₁×Y₂)×Z) : blockFreeIntegrand4 g₁ g₂ A B f q=
      ENNReal.ofReal ‖f ((realBlockDiag4 (g₁ q.1.1) (g₂ q.1.2)*realCrossUnipotent4 q.2.1*q.2.2.val)⁻¹*
      realBlockDiag4 A B*(realBlockDiag4 (g₁ q.1.1) (g₂ q.1.2)*realCrossUnipotent4 q.2.1*q.2.2.val))‖ := by
  rw [blockFreeIntegrand4,blockOrbitConj4]

/-- In the actual product Haar measure, the internal volume bounds and
cross resultant factor multiply. This estimate does not suppose that the
orbital integral exists: finiteness follows from the displayed majorant. -/
theorem freeBlockLIntegral_bound4 {Y₁ Y₂ : Type*} [MeasurableSpace Y₁] [MeasurableSpace Y₂]
    (μ₁ : Measure Y₁) (μ₂ : Measure Y₂) [SigmaFinite μ₁] [SigmaFinite μ₂]
    (g₁ : Y₁→G2) (g₂ : Y₂→G2) (A B : G2)
    (f : RealGL4→ℂ) (R M : ℝ) (hM : ∀ g,‖f g‖≤M)
    (hR : ∀ (g : RealGL4) (k : K4),|g.val.det|=1 → f g≠0 →
      ∀ i j,|((k.val*g*k.val⁻¹).val) i j| ≤R)
    (hd : |(realBlockDiag4 A B).val.det|=1)
    (hD : (crossSylvesterMatrix4 A.val B.val).det≠0)
    (S₁ : Set Y₁) (S₂ : Set Y₂) (hS₁ : MeasurableSet S₁) (hS₂ : MeasurableSet S₂)
    (h1 : ∀ y,((g₁ y)⁻¹*A*g₁ y).val∈entryBox2_4 R→y∈S₁)
    (h2 : ∀ y,((g₂ y)⁻¹*B*g₂ y).val∈entryBox2_4 R→y∈S₂)
    (hF : Measurable (blockFreeIntegrand4 g₁ g₂ A B f)) :
    (∫⁻ q,blockFreeIntegrand4 g₁ g₂ A B f q ∂(μ₁.prod μ₂).prod blockCrossHaar4) ≤
      ENNReal.ofReal M * μ₁ S₁ * μ₂ S₂ *
        (ENNReal.ofReal |(crossSylvesterMatrix4 A.val B.val).det⁻¹| * realMatrixMeasure 2 (entryBox2_4 R)) := by
  let : IsProbabilityMeasure (realCompactHaar 4) := realCompactHaar_isProbability 4
  let : SigmaFinite (realMatrixMeasure 2) := inferInstanceAs (SigmaFinite (volume:Measure (Fin 2→Fin 2→ℝ)))
  let : SigmaFinite blockCrossHaar4 := inferInstanceAs (SigmaFinite ((realMatrixMeasure 2).prod (realCompactHaar 4)))
  let C := ENNReal.ofReal M * (ENNReal.ofReal |(crossSylvesterMatrix4 A.val B.val).det⁻¹| * realMatrixMeasure 2 (entryBox2_4 R))
  let F := blockFreeIntegrand4 g₁ g₂ A B f
  change (∫⁻ q,F q ∂(μ₁.prod μ₂).prod blockCrossHaar4)≤_
  have hinner (y : Y₁×Y₂) : (∫⁻ q : Z,F (y,q) ∂blockCrossHaar4)≤
      (S₁ ×ˢ S₂).indicator (fun _=>C) y := by
    let a := (g₁ y.1)⁻¹*A*g₁ y.1
    let b := (g₂ y.2)⁻¹*B*g₂ y.2
    let T := crossBox4 a b R
    have hT : MeasurableSet T := crossBox4_measurable a b R
    have ht : (crossSylvesterMatrix4 a.val b.val).det=(crossSylvesterMatrix4 A.val B.val).det := by
      change (crossSylvesterMatrix4 (((g₁ y.1)⁻¹).val*A.val*(g₁ y.1).val)
        (((g₂ y.2)⁻¹).val*B.val*(g₂ y.2).val)).det = _
      exact crossSylvester_det_conj4 A.val B.val (g₁ y.1) (g₂ y.2)
    have hTvol : realMatrixMeasure 2 T=ENNReal.ofReal |(crossSylvesterMatrix4 A.val B.val).det⁻¹| * realMatrixMeasure 2 (entryBox2_4 R) := by
      rw [crossBox4_measure a b R (ht.symm ▸ hD),ht]
    have hsupport (q : Z) (hf' : F (y,q)≠0) : y∈S₁ ×ˢ S₂ ∧ q.1∈T := by
      change ENNReal.ofReal ‖f (q.2.val⁻¹*realPairBlockGL4 a b (crossSylvester4 a.val b.val q.1)*q.2.val)‖≠0 at hf' 
      have hn : f (q.2.val⁻¹*realPairBlockGL4 a b (crossSylvester4 a.val b.val q.1)*q.2.val)≠0 := by
        intro he
        apply hf'
        simp [he]
      obtain ⟨ha,hb,hx⟩ := blockEntrySupport4 f R hR A B (g₁ y.1) (g₂ y.2)
        (crossSylvester4 a.val b.val q.1) q.2 hd hn
      exact ⟨⟨h1 _ ha,h2 _ hb⟩,hx⟩
    by_cases hy : y∈S₁ ×ˢ S₂
    · rw [indicator_of_mem hy]
      calc
        _ ≤ ∫⁻ q : Z,(T ×ˢ (univ:Set K4)).indicator (fun _=>ENNReal.ofReal M) q ∂blockCrossHaar4 := by
          apply lintegral_mono
          intro q
          change F (y,q)≤(T ×ˢ (univ:Set K4)).indicator (fun _=>ENNReal.ofReal M) q
          by_cases hz : F (y,q)=0
          · rw [hz]; exact bot_le
          · rw [indicator_of_mem (show q∈T ×ˢ (univ:Set K4) from ⟨(hsupport q hz).2,mem_univ _⟩)]
            exact ENNReal.ofReal_le_ofReal (hM _)
        _ = C := by
          rw [lintegral_indicator_const (hT.prod MeasurableSet.univ),blockCrossHaar4,Measure.prod_prod,
            measure_univ,mul_one,hTvol]
    · rw [indicator_of_notMem hy]
      have hz : ∀ q : Z,F (y,q)=0 := by intro q; by_contra hh; exact hy (hsupport q hh).1
      simp [hz]
  rw [lintegral_prod _ hF.aemeasurable]
  calc
    _ ≤ ∫⁻ y : Y₁×Y₂,(S₁ ×ˢ S₂).indicator (fun _=>C) y ∂μ₁.prod μ₂ := lintegral_mono hinner
    _ = _ := by rw [lintegral_indicator_const (hS₁.prod hS₂),Measure.prod_prod]; dsimp [C]; ring

end TruthMines.Results.GL4BeyondEndoscopy
