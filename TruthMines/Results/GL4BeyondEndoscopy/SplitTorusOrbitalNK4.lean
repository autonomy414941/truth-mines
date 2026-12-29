-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.SplitCartanQuotientMeasure4
public import TruthMines.Results.GL4BeyondEndoscopy.UnipotentTriangularConjugation4

/-! # Actual split orbital integral in the six root coordinates

This transports the genuine quotient measure to the coordinates used in
the frozen real principal trace.  The polynomial root change of variables
then introduces exactly the reciprocal root Jacobian, without any
integrability assumption on the test. -/

@[expose] public noncomputable section
set_option autoImplicit false

open Matrix MeasureTheory MeasureTheory.Measure Set Filter Topology
open scoped Classical BigOperators Matrix Matrix.Norms.Operator ENNReal Topology
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
open TruthMines.Core.LinearAlgebra
open TruthMines.Core.MeasureTheory.InverseCoset

namespace TruthMines.Results.GL4BeyondEndoscopy

local notation "N4" => UpperCoordinates 4
local notation "N6" => Fin 6 → ℝ
local notation "K4" => orthInGL 4

def rootLexFun4 : Fin 6 → Unitriangular.UpperIndex 4 :=
  ![⟨(0,1),by decide⟩,⟨(0,2),by decide⟩,⟨(0,3),by decide⟩,
    ⟨(1,2),by decide⟩,⟨(1,3),by decide⟩,⟨(2,3),by decide⟩]

def rootLexEquiv4 : Fin 6 ≃ Unitriangular.UpperIndex 4 :=
  Equiv.ofBijective rootLexFun4 (by decide)

def rootLexChart4 : N6 ≃ᵐ N4 :=
  MeasurableEquiv.piCongrLeft (fun _ : Unitriangular.UpperIndex 4 => ℝ) rootLexEquiv4

theorem measurePreserving_rootLexChart4 : MeasurePreserving rootLexChart4 volume volume :=
  volume_measurePreserving_piCongrLeft _ rootLexEquiv4

theorem rootLexChart4_apply (x : N6) (i : Fin 6) :
    rootLexChart4 x (rootLexFun4 i) = x i := by
  have h := MeasurableEquiv.piCongrLeft_apply_apply
    (β := fun _ : Unitriangular.UpperIndex 4 => ℝ) rootLexEquiv4 x i
  change rootLexChart4 x (rootLexEquiv4 i) = x i at h
  simpa only [rootLexEquiv4,Equiv.coe_ofBijective] using h

theorem upperUnitriangularGL4_eq_rootChart4 (x : N6) :
    upperUnitriangularGL4 x = (rootChart 4 (rootLexChart4 x)).val := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j
  all_goals first
    | rfl
    | exact (rootLexChart4_apply x 0).symm
    | exact (rootLexChart4_apply x 1).symm
    | exact (rootLexChart4_apply x 2).symm
    | exact (rootLexChart4_apply x 3).symm
    | exact (rootLexChart4_apply x 4).symm
    | exact (rootLexChart4_apply x 5).symm

theorem continuous_upperUnitriangularGL4 : Continuous upperUnitriangularGL4 := by
  apply (realGL_chart 4).isEmbedding.isInducing.continuous_iff.mpr
  change Continuous upperUnitriangularMat4
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j
  all_goals first | exact continuous_const | exact continuous_apply _

theorem measurable_upperUnitriangularGL4 : Measurable upperUnitriangularGL4 :=
  continuous_upperUnitriangularGL4.measurable

def splitTorusElement4 (t : Fin 4 → ℝˣ) : splitTorus4 :=
  ⟨splitTorusHom4 t,⟨t,rfl⟩⟩

def splitConjugatedNK4 (t : Fin 4 → ℝˣ) (p : N6 × K4) : RealGL4 :=
  (upperUnitriangularGL4 p.1*p.2.val)⁻¹ * splitTorusHom4 t *
    (upperUnitriangularGL4 p.1*p.2.val)

def splitPrincipalNK4 (t : Fin 4 → ℝˣ) (p : N6 × K4) : RealGL4 :=
  p.2.val⁻¹*splitTorusHom4 t*upperUnitriangularGL4 p.1*p.2.val

theorem measurable_splitPrincipalNK4 (t : Fin 4 → ℝˣ) :
    Measurable (splitPrincipalNK4 t) := by
  unfold splitPrincipalNK4
  exact ((((continuous_subtype_val.comp continuous_snd).inv.mul continuous_const).mul
    (continuous_upperUnitriangularGL4.comp continuous_fst)).mul
    (continuous_subtype_val.comp continuous_snd)).measurable

private theorem conj_invCoset_split4 (f : RealGL4 → ℂ) (t u : splitTorus4) (g : RealGL4) :
    f ((u.val*g)⁻¹*t.val*(u.val*g)) = f (g⁻¹*t.val*g) := by
  congr 1
  have h : t.val*u.val = u.val*t.val := congrArg Subtype.val (splitTorus_comm4 t u)
  calc
    _ = g⁻¹*(u.val⁻¹*(t.val*u.val))*g := by group
    _ = g⁻¹*(u.val⁻¹*(u.val*t.val))*g := by rw [h]
    _ = _ := by simp

/-- The true split orbital integral is the integral over ordinary six
entry coordinates and the probability orthogonal Haar. -/
theorem splitTorusOrbital4_eq_conjugatedNK (f : RealGL4 → ℂ) (hf : Measurable f)
    (t : Fin 4 → ℝˣ) :
    splitTorusOrbital4 f (splitTorusElement4 t) = (2*Real.pi^4 : ℝ) •
      ∫ p, f (splitConjugatedNK4 t p) ∂(volume : Measure N6).prod (realCompactHaar 4) := by
  let : IsProbabilityMeasure (realCompactHaar 4) := realCompactHaar_isProbability 4
  let T := splitTorusElement4 t
  let F := descend splitTorus4 (fun g => f (g⁻¹*T.val*g)) (conj_invCoset_split4 f T)
  have hF : Measurable F := measurable_descend splitTorus4
    (hf.comp ((continuous_inv.mul continuous_const).mul continuous_id).measurable) _
  change (∫ q, F q ∂splitTorusQuotientMeasure4) = _
  rw [splitTorusQuotientMeasure4_eq_NK,integral_smul_measure,ENNReal.toReal_ofReal (by positivity),
    integral_map measurable_splitNKMap4.aemeasurable hF.aestronglyMeasurable]
  congr 1
  let E : N6 × K4 ≃ᵐ N4 × K4 :=
    rootLexChart4.prodCongr (MeasurableEquiv.refl K4)
  have hE : MeasurePreserving E ((volume : Measure N6).prod (realCompactHaar 4))
      ((volume : Measure N4).prod (realCompactHaar 4)) :=
    measurePreserving_rootLexChart4.prod (MeasurePreserving.id _)
  rw [← hE.integral_comp' (fun p => F (splitNKMap4 p))]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun p => by
    change F (inverseCoset splitTorus4 ((rootChart 4 (rootLexChart4 p.1)).val*p.2.val)) = _
    dsimp only [F]
    rw [descend_inverseCoset,← upperUnitriangularGL4_eq_rootChart4]
    rfl

/-- Exact root Jacobian in the actual real split orbital integral. -/
theorem splitTorusOrbital4_eq_principalNK (f : RealGL4 → ℂ) (hf : Measurable f)
    (t : Fin 4 → ℝˣ) (hreg : Function.Injective (fun i => (t i:ℝ))) :
    splitTorusOrbital4 f (splitTorusElement4 t) =
      (2*Real.pi^4*(unipotentRootJacobian4 (fun i => (t i:ℝ)))⁻¹ : ℝ) •
        ∫ p, f (splitPrincipalNK4 t p) ∂(volume : Measure N6).prod (realCompactHaar 4) := by
  let : IsProbabilityMeasure (realCompactHaar 4) := realCompactHaar_isProbability 4
  let R := rootConjugation4 (fun i => (t i:ℝ))
  let E : N6 × K4 → N6 × K4 := Prod.map R id
  let G (p : N6 × K4) := f (splitPrincipalNK4 t p)
  let j := unipotentRootJacobian4 (fun i => (t i:ℝ))
  have hj : 0 ≤ j := by
    unfold j unipotentRootJacobian4
    positivity
  have hE : Measurable E := (measurable_rootConjugation4 _).prodMap measurable_id
  have hG : Measurable G := hf.comp (measurable_splitPrincipalNK4 t)
  have hmap : ((volume : Measure N6).prod (realCompactHaar 4)).map E =
      ENNReal.ofReal j⁻¹ • (volume : Measure N6).prod (realCompactHaar 4) := by
    rw [← Measure.map_prod_map _ _ (measurable_rootConjugation4 _) measurable_id,
      Measure.map_id,rootConjugation4_map _ (fun i => (t i).ne_zero) hreg,Measure.prod_smul_left]
  have hpoint (p : N6 × K4) : f (splitConjugatedNK4 t p) = G (E p) := by
    congr 1
    change (upperUnitriangularGL4 p.1*p.2.val)⁻¹*splitTorusHom4 t*
      (upperUnitriangularGL4 p.1*p.2.val) =
      p.2.val⁻¹*splitTorusHom4 t*upperUnitriangularGL4 (R p.1)*p.2.val
    calc
      _ = p.2.val⁻¹*((upperUnitriangularGL4 p.1)⁻¹*splitTorusHom4 t*upperUnitriangularGL4 p.1)*p.2.val := by group
      _ = p.2.val⁻¹*(splitTorusHom4 t*upperUnitriangularGL4 (R p.1))*p.2.val := by
        rw [show splitTorusHom4 t*upperUnitriangularGL4 (R p.1) = _ from rootConjugation4_group t p.1]
      _ = _ := by group
  rw [splitTorusOrbital4_eq_conjugatedNK f hf t]
  rw [show (fun p => f (splitConjugatedNK4 t p)) = fun p => G (E p) from funext hpoint,
    ← integral_map hE.aemeasurable hG.aestronglyMeasurable,hmap,integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hj),smul_smul]

end TruthMines.Results.GL4BeyondEndoscopy
