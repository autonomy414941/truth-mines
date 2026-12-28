-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.TrivialTraceDeterminantSlice4

/-! # Genuine triangular unipotent conjugation on the split Cartan

The map n ↦ t⁻¹ n⁻¹ t n is a product of six actual coordinate-affine
changes with nonzero diagonal coefficients for a regular split torus
element. The exact ordinary Lebesgue Jacobian is the product over its
six positive roots. This proves the measure transport, not just the
algebraic conjugation identity. -/

@[expose] public noncomputable section
set_option autoImplicit false

open Matrix MeasureTheory MeasureTheory.Measure Set Filter Topology
open scoped Classical BigOperators Matrix Matrix.Norms.Operator ENNReal Topology

namespace TruthMines.Results.GL4BeyondEndoscopy

local notation "M4" => Matrix (Fin 4) (Fin 4) ℝ
local notation "V4" => Fin 4 → ℝ
local notation "N6" => Fin 6 → ℝ
local notation "N5" => Fin 5 → ℝ

/-- A single true coordinate-affine change with measurable shift depending
only on the other five entries. -/
def coordAffine6 (i : Fin 6) (a : ℝ) (p : N5 → ℝ) (x : N6) : N6 :=
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 6 => ℝ) i
  e.symm (a*(e x).1+p (e x).2,(e x).2)

theorem measurable_coordAffine6 (i : Fin 6) (a : ℝ) (p : N5 → ℝ) (hp : Measurable p) :
    Measurable (coordAffine6 i a p) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 6 => ℝ) i
  exact e.symm.measurable.comp
    (((measurable_const.mul measurable_fst).add (hp.comp measurable_snd)).prodMk measurable_snd |>.comp
      e.measurable)

private theorem affine_real_lintegral4 (F : ℝ → ℝ≥0∞) (hF : Measurable F) (a b : ℝ) (ha : a ≠ 0) :
    (∫⁻ x, F (a*x+b)) = ENNReal.ofReal |a|⁻¹ * ∫⁻ x, F x := by
  have hmA : Measurable (fun x : ℝ => a*x) := (continuous_const.mul continuous_id).measurable
  have hmB : Measurable (fun x : ℝ => x+b) := (continuous_id.add continuous_const).measurable
  have hm : Measurable (fun x : ℝ => a*x+b) := hmB.comp hmA
  have hmap : Measure.map (fun x : ℝ => a*x+b) volume = ENNReal.ofReal |a|⁻¹ • volume := by
    rw [show (fun x : ℝ => a*x+b) = (·+b) ∘ (a*·) from rfl,← Measure.map_map hmB hmA,
      Real.map_volume_mul_left ha,abs_inv,Measure.map_smul,map_add_right_eq_self]
    exact hmB.aemeasurable
  rw [← lintegral_map hF hm,hmap,lintegral_smul_measure,smul_eq_mul]

/-- Exact affine Jacobian for arbitrary measurable shifts in the remaining
five coordinates. The proof uses the actual product Lebesgue measure. -/
theorem coordAffine6_map (i : Fin 6) (a : ℝ) (ha : a ≠ 0) (p : N5 → ℝ) (hp : Measurable p) :
    Measure.map (coordAffine6 i a p) (volume : Measure N6) = ENNReal.ofReal |a|⁻¹ • volume := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 6 => ℝ) i
  have he : MeasurePreserving e (volume : Measure N6) (volume : Measure (ℝ × N5)) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin 6 => ℝ) i
  let T (q : ℝ × N5) := (a*q.1+p q.2,q.2)
  have hT : Measurable T :=
    ((measurable_const.mul measurable_fst).add (hp.comp measurable_snd)).prodMk measurable_snd
  apply Measure.ext_of_lintegral
  intro F hF
  rw [lintegral_map hF (measurable_coordAffine6 i a p hp),lintegral_smul_measure,smul_eq_mul]
  let G (q : ℝ × N5) := F (e.symm q)
  have hG : Measurable G := hF.comp e.symm.measurable
  have hGT : Measurable (fun q => G (T q)) := hG.comp hT
  have h1 : (∫⁻ x : N6, F (coordAffine6 i a p x)) =
      ∫⁻ q : ℝ × N5, G (T q) := he.lintegral_comp hGT
  have h2 : (∫⁻ x : N6, F x) = ∫⁻ q : ℝ × N5, G q :=
    (he.symm.lintegral_comp hF).symm
  rw [h1,h2,volume_eq_prod,lintegral_prod_symm G hG.aemeasurable,
    lintegral_prod_symm (fun q => G (T q)) hGT.aemeasurable]
  have h3 (z : N5) : (∫⁻ x, G (T (x,z))) = ENNReal.ofReal |a|⁻¹ * ∫⁻ x, G (x,z) :=
    affine_real_lintegral4 (fun x => G (x,z)) (hG.comp (measurable_id.prodMk measurable_const)) a (p z) ha
  simp_rw [h3]
  exact lintegral_const_mul _ hG.lintegral_prod_left'

/-- Affine scales on the six ordinary upper-triangular entries
(01,02,03,12,13,23). -/
def rootRatio4 (t : V4) (i j : Fin 4) : ℝ := t j / t i

def rootConjugation4 (t : V4) (x : N6) : N6 :=
  ![(1-rootRatio4 t 0 1)*x 0,
    (1-rootRatio4 t 0 2)*x 1+(rootRatio4 t 0 2-rootRatio4 t 0 1)*x 0*x 3,
    (1-rootRatio4 t 0 3)*x 2+(rootRatio4 t 0 3-rootRatio4 t 0 1)*x 0*x 4+
      (rootRatio4 t 0 3-rootRatio4 t 0 2)*x 1*x 5+
      (rootRatio4 t 0 2-rootRatio4 t 0 3)*x 0*x 3*x 5,
    (1-rootRatio4 t 1 2)*x 3,
    (1-rootRatio4 t 1 3)*x 4+(rootRatio4 t 1 3-rootRatio4 t 1 2)*x 3*x 5,
    (1-rootRatio4 t 2 3)*x 5]

private def shift03 (t : V4) (x : N5) : ℝ :=
  (rootRatio4 t 0 3-rootRatio4 t 0 1)*x 0*x 3+
    (rootRatio4 t 0 3-rootRatio4 t 0 2)*x 1*x 4+
    (rootRatio4 t 0 2-rootRatio4 t 0 3)*x 0*x 2*x 4
private def shift02 (t : V4) (x : N5) : ℝ :=
  (rootRatio4 t 0 2-rootRatio4 t 0 1)*x 0*x 2
private def shift13 (t : V4) (x : N5) : ℝ :=
  (rootRatio4 t 1 3-rootRatio4 t 1 2)*x 3*x 4

private theorem measurable_shift03 (t : V4) : Measurable (shift03 t) := by unfold shift03; fun_prop
private theorem measurable_shift02 (t : V4) : Measurable (shift02 t) := by unfold shift02; fun_prop
private theorem measurable_shift13 (t : V4) : Measurable (shift13 t) := by unfold shift13; fun_prop

private theorem rootConjugation4_factor (t : V4) :
    rootConjugation4 t =
      coordAffine6 5 (1-rootRatio4 t 2 3) (fun _ => 0) ∘
      coordAffine6 3 (1-rootRatio4 t 1 2) (fun _ => 0) ∘
      coordAffine6 0 (1-rootRatio4 t 0 1) (fun _ => 0) ∘
      coordAffine6 4 (1-rootRatio4 t 1 3) (shift13 t) ∘
      coordAffine6 1 (1-rootRatio4 t 0 2) (shift02 t) ∘
      coordAffine6 2 (1-rootRatio4 t 0 3) (shift03 t) := by
  funext x i
  fin_cases i
  · change (1-rootRatio4 t 0 1)*x 0 = (1-rootRatio4 t 0 1)*x 0+0
    ring
  · rfl
  · change (1-rootRatio4 t 0 3)*x 2+(rootRatio4 t 0 3-rootRatio4 t 0 1)*x 0*x 4+
      (rootRatio4 t 0 3-rootRatio4 t 0 2)*x 1*x 5+
      (rootRatio4 t 0 2-rootRatio4 t 0 3)*x 0*x 3*x 5 =
      (1-rootRatio4 t 0 3)*x 2+((rootRatio4 t 0 3-rootRatio4 t 0 1)*x 0*x 4+
      (rootRatio4 t 0 3-rootRatio4 t 0 2)*x 1*x 5+
      (rootRatio4 t 0 2-rootRatio4 t 0 3)*x 0*x 3*x 5)
    ring
  · change (1-rootRatio4 t 1 2)*x 3 = (1-rootRatio4 t 1 2)*x 3+0
    ring
  · rfl
  · change (1-rootRatio4 t 2 3)*x 5 = (1-rootRatio4 t 2 3)*x 5+0
    ring

theorem measurable_rootConjugation4 (t : V4) : Measurable (rootConjugation4 t) := by
  rw [rootConjugation4_factor]
  exact (measurable_coordAffine6 5 _ _ measurable_const).comp
    ((measurable_coordAffine6 3 _ _ measurable_const).comp
      ((measurable_coordAffine6 0 _ _ measurable_const).comp
        ((measurable_coordAffine6 4 _ _ (measurable_shift13 t)).comp
          ((measurable_coordAffine6 1 _ _ (measurable_shift02 t)).comp
            (measurable_coordAffine6 2 _ _ (measurable_shift03 t))))))

def unipotentRootJacobian4 (t : V4) : ℝ :=
  |1-rootRatio4 t 0 1| * |1-rootRatio4 t 0 2| * |1-rootRatio4 t 0 3| *
    |1-rootRatio4 t 1 2| * |1-rootRatio4 t 1 3| * |1-rootRatio4 t 2 3|

private theorem rootFactor_ne_zero4 (t : V4) (ht : ∀ i, t i ≠ 0) (hreg : Function.Injective t)
    (i j : Fin 4) (hij : i ≠ j) : 1-rootRatio4 t i j ≠ 0 := by
  intro h
  have he : t j / t i = 1 := by dsimp [rootRatio4] at h; linarith
  have H := (div_eq_iff (ht i)).mp he
  simp only [one_mul] at H
  exact hij (hreg H.symm)

/-- Actual pushforward Haar factor for the six-dimensional conjugation map. -/
theorem rootConjugation4_map (t : V4) (ht : ∀ i, t i ≠ 0) (hreg : Function.Injective t) :
    Measure.map (rootConjugation4 t) (volume : Measure N6) =
      ENNReal.ofReal (unipotentRootJacobian4 t)⁻¹ • volume := by
  let A0 := coordAffine6 0 (1-rootRatio4 t 0 1) (fun _ => 0)
  let A1 := coordAffine6 1 (1-rootRatio4 t 0 2) (shift02 t)
  let A2 := coordAffine6 2 (1-rootRatio4 t 0 3) (shift03 t)
  let A3 := coordAffine6 3 (1-rootRatio4 t 1 2) (fun _ => 0)
  let A4 := coordAffine6 4 (1-rootRatio4 t 1 3) (shift13 t)
  let A5 := coordAffine6 5 (1-rootRatio4 t 2 3) (fun _ => 0)
  have hm0 : Measurable A0 := measurable_coordAffine6 _ _ _ measurable_const
  have hm1 : Measurable A1 := measurable_coordAffine6 _ _ _ (measurable_shift02 t)
  have hm2 : Measurable A2 := measurable_coordAffine6 _ _ _ (measurable_shift03 t)
  have hm3 : Measurable A3 := measurable_coordAffine6 _ _ _ measurable_const
  have hm4 : Measurable A4 := measurable_coordAffine6 _ _ _ (measurable_shift13 t)
  have hm5 : Measurable A5 := measurable_coordAffine6 _ _ _ measurable_const
  have hn := rootFactor_ne_zero4 t ht hreg
  rw [rootConjugation4_factor]
  change Measure.map (A5 ∘ A3 ∘ A0 ∘ A4 ∘ A1 ∘ A2) volume = _
  rw [← Measure.map_map hm5 (hm3.comp (hm0.comp (hm4.comp (hm1.comp hm2)))),
    ← Measure.map_map hm3 (hm0.comp (hm4.comp (hm1.comp hm2))),
    ← Measure.map_map hm0 (hm4.comp (hm1.comp hm2)),
    ← Measure.map_map hm4 (hm1.comp hm2),← Measure.map_map hm1 hm2]
  rw [show Measure.map A2 volume = ENNReal.ofReal |1-rootRatio4 t 0 3|⁻¹ • volume from
      coordAffine6_map _ _ (hn 0 3 (by decide)) _ (measurable_shift03 t),
    Measure.map_smul _ hm1.aemeasurable,
    show Measure.map A1 volume = ENNReal.ofReal |1-rootRatio4 t 0 2|⁻¹ • volume from
      coordAffine6_map _ _ (hn 0 2 (by decide)) _ (measurable_shift02 t),
    smul_smul,Measure.map_smul _ hm4.aemeasurable,
    show Measure.map A4 volume = ENNReal.ofReal |1-rootRatio4 t 1 3|⁻¹ • volume from
      coordAffine6_map _ _ (hn 1 3 (by decide)) _ (measurable_shift13 t),
    smul_smul,Measure.map_smul _ hm0.aemeasurable,
    show Measure.map A0 volume = ENNReal.ofReal |1-rootRatio4 t 0 1|⁻¹ • volume from
      coordAffine6_map _ _ (hn 0 1 (by decide)) _ measurable_const,
    smul_smul,Measure.map_smul _ hm3.aemeasurable,
    show Measure.map A3 volume = ENNReal.ofReal |1-rootRatio4 t 1 2|⁻¹ • volume from
      coordAffine6_map _ _ (hn 1 2 (by decide)) _ measurable_const,
    smul_smul,Measure.map_smul _ hm5.aemeasurable,
    show Measure.map A5 volume = ENNReal.ofReal |1-rootRatio4 t 2 3|⁻¹ • volume from
      coordAffine6_map _ _ (hn 2 3 (by decide)) _ measurable_const,smul_smul]
  congr 1
  simp only [unipotentRootJacobian4,mul_inv]
  repeat rw [ENNReal.ofReal_mul (by positivity)]
  ac_rfl

/-- The actual native unipotent matrix represented by the six-coordinate
map intertwines the two torus conjugates. -/
theorem rootConjugation4_matrix (t : Fin 4 → ℝˣ) (x : N6) :
    upperUnitriangularGL4 x * splitTorusHom4 t *
      upperUnitriangularGL4 (rootConjugation4 (fun i => (t i:ℝ)) x) =
      splitTorusHom4 t * upperUnitriangularGL4 x := by
  apply Units.ext
  change upperUnitriangularMat4 x * Matrix.diagonal (fun i => (t i:ℝ)) *
    upperUnitriangularMat4 (rootConjugation4 (fun i => (t i:ℝ)) x) =
      Matrix.diagonal (fun i => (t i:ℝ)) * upperUnitriangularMat4 x
  ext i j
  rw [Matrix.diagonal_mul,Matrix.mul_apply]
  simp_rw [Matrix.mul_diagonal]
  fin_cases i <;> fin_cases j <;> norm_num [upperUnitriangularMat4,rootConjugation4,rootRatio4,Fin.sum_univ_four]
  all_goals (field_simp [Units.ne_zero (t 0),Units.ne_zero (t 1),Units.ne_zero (t 2),Units.ne_zero (t 3)]; ring)

theorem rootConjugation4_group (t : Fin 4 → ℝˣ) (x : N6) :
    splitTorusHom4 t * upperUnitriangularGL4 (rootConjugation4 (fun i => (t i:ℝ)) x) =
      (upperUnitriangularGL4 x)⁻¹*splitTorusHom4 t*upperUnitriangularGL4 x := by
  have h := congrArg (fun g => (upperUnitriangularGL4 x)⁻¹*g) (rootConjugation4_matrix t x)
  simpa only [← mul_assoc,inv_mul_cancel,one_mul] using h

end TruthMines.Results.GL4BeyondEndoscopy
