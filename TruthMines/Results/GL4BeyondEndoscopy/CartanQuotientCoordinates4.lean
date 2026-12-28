-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.CartanShellTopology4

/-! # Separating the coefficient shell from the native cyclic frame

The actual quotient coordinate is independent of the commuting polynomial
factor, and the inverse shell condition is exactly a condition on that
factor. These identities convert the true Weil measure into a product
Lebesgue integral. -/

@[expose] public noncomputable section
set_option autoImplicit false

open Matrix MeasureTheory MeasureTheory.Measure Set Filter Topology
open scoped Classical BigOperators Matrix Matrix.Norms.Operator ENNReal Topology
open TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
open TruthMines.Core.MeasureTheory.InverseCoset

namespace TruthMines.Results.GL4BeyondEndoscopy

local notation "M4" => Matrix (Fin 4) (Fin 4) ℝ
local notation "V4" => Fin 4 → ℝ
local notation "U4" => Fin 3 → V4

/-- A native invertible matrix on its determinant-nonzero locus, extended
by the identity elsewhere. -/
def unitsOfMatrix4 (A : M4) : RealGL4 :=
  if h : A.det ≠ 0 then Matrix.GeneralLinearGroup.mkOfDetNeZero A h else 1

theorem unitsOfMatrix4_val (A : M4) (h : A.det ≠ 0) :
    (unitsOfMatrix4 A).val = A := by simp [unitsOfMatrix4,h]

theorem measurable_unitsOfMatrix4 : Measurable unitsOfMatrix4 := by
  apply (realGL_chart 4).measurableEmbedding.measurable_comp_iff.mp
  have he : (fun A : M4 => (unitsOfMatrix4 A).val) =
      fun A => if A.det ≠ 0 then A else 1 := by
    funext A
    by_cases h : A.det ≠ 0 <;> simp [unitsOfMatrix4,h]
  change Measurable (fun A : M4 => (unitsOfMatrix4 A).val)
  rw [he]
  exact Measurable.ite (isOpen_ne_fun continuous_id.matrix_det continuous_const).measurableSet
    measurable_id measurable_const

/-- The three free columns determine the frame independently of the
last (polynomial coefficient) row. -/
def freeFrame4 (u : U4) : M4 := fun i j =>
  Fin.cases (if i = 0 then 1 else 0) (fun j => u j i) j

theorem frame_eq_freeFrame4 (x : M4) :
    chartFrame4 x = freeFrame4 (fun i : Fin 3 => x i.castSucc) := by
  ext i j
  refine Fin.cases ?_ (fun j => ?_) j
  · rw [chartFrame4_col_zero]
    rfl
  · rw [chartFrame4_col_succ]
    rfl

theorem continuous_freeFrame4 : Continuous freeFrame4 := by
  apply continuous_matrix
  intro i j
  refine Fin.cases ?_ (fun j => ?_) j
  · change Continuous (fun _ : U4 => if i = 0 then (1:ℝ) else 0)
    exact continuous_const
  · change Continuous (fun u : U4 => u j i)
    exact (continuous_apply i).comp (continuous_apply j)

/-- The actual centralizer unit associated to a power-basis coefficient
vector. The whole centralizer (not merely one chosen representative) is
used in the subgroup comparison. -/
def cartanCoefficientUnit4 (H : Subgroup RealGL4) (d : V4) (S : RealGL4)
    (hmem : ∀ u : RealGL4, Commute u.val (companionMatrix4 d) → S*u*S⁻¹ ∈ H) (a : V4) : H :=
  if h : (companionCentralizerLinear4 d a).det ≠ 0 then
    ⟨S * unitsOfMatrix4 (companionCentralizerLinear4 d a) * S⁻¹,
      hmem _ (by rw [unitsOfMatrix4_val _ h]; exact companionCentralizerLinear4_commutes d a)⟩
  else 1

theorem measurable_cartanCoefficientUnit4 (H : Subgroup RealGL4) (d : V4) (S : RealGL4)
    (hmem : ∀ u : RealGL4, Commute u.val (companionMatrix4 d) → S*u*S⁻¹ ∈ H) :
    Measurable (cartanCoefficientUnit4 H d S hmem) := by
  have he : (fun a => (cartanCoefficientUnit4 H d S hmem a).val) =
      fun a => if (companionCentralizerLinear4 d a).det ≠ 0 then
        S * unitsOfMatrix4 (companionCentralizerLinear4 d a) * S⁻¹ else 1 := by
    funext a
    by_cases h : (companionCentralizerLinear4 d a).det ≠ 0 <;> simp [cartanCoefficientUnit4,h]
  have hc := (companionCentralizerLinear4 d).toContinuousLinearMap.continuous
  have hm : Measurable (fun a => (cartanCoefficientUnit4 H d S hmem a).val) := by
    rw [he]
    exact Measurable.ite (isOpen_ne_fun hc.matrix_det continuous_const).measurableSet
      (((continuous_const.mul continuous_id).mul continuous_const :
        Continuous (fun g : RealGL4 => S*g*S⁻¹)).measurable.comp
        (measurable_unitsOfMatrix4.comp hc.measurable)) measurable_const
  exact hm.subtype_mk

/-- The inverse-shell coordinate becomes the direct commutant factor,
and the true inverse coset forgets this factor. -/
theorem cartanProductChart_coordinates4 (H : Subgroup RealGL4) (d : V4) (S : RealGL4)
    (hmem : ∀ u : RealGL4, Commute u.val (companionMatrix4 d) → S*u*S⁻¹ ∈ H)
    (x : M4) (hx : x ∈ centralizerProductDomain4 d) :
    let g := unitsOfMatrix4 (centralizerProductChart4 d x)
    (cartanCentralizerCoordinate4 H d S hmem (S*g⁻¹))⁻¹ =
      cartanCoefficientUnit4 H d S hmem (x 3) ∧
    inverseCoset H (S*g⁻¹) = inverseCoset H (S * (unitsOfMatrix4 (chartFrame4 x))⁻¹) := by
  let P := unitsOfMatrix4 (chartFrame4 x)
  let A := unitsOfMatrix4 (companionCentralizerLinear4 d (x 3))
  let g := unitsOfMatrix4 (centralizerProductChart4 d x)
  have hdet : (centralizerProductChart4 d x).det ≠ 0 := by
    rw [centralizerProductChart4,Matrix.det_mul]
    exact mul_ne_zero hx.1 hx.2
  have hg : g = P * A := by
    apply Units.ext
    change g.val = P.val * A.val
    rw [show g.val = centralizerProductChart4 d x from unitsOfMatrix4_val _ hdet,
      show P.val = chartFrame4 x from unitsOfMatrix4_val _ hx.1,
      show A.val = companionCentralizerLinear4 d (x 3) from unitsOfMatrix4_val _ hx.2,
      centralizerProductChart4]
  have hb : centralizerFirstVector4 d g = A⁻¹.val := by
    rw [centralizerFirstVector4,GeneralLinearGroup.coe_inv,show g.val = centralizerProductChart4 d x from
      unitsOfMatrix4_val _ hdet,centralizerProduct_inv_poly4 d x hx,
      show (companionCentralizerLinear4 d (x 3)) = A.val from (unitsOfMatrix4_val _ hx.2).symm,
      ← GeneralLinearGroup.coe_inv]
  have hd : S*g⁻¹ ∈ cartanProductChartDomain4 d S := by
    change (centralizerFirstVector4 d ((S*g⁻¹)⁻¹*S)).det ≠ 0
    rw [show (S*g⁻¹)⁻¹*S = g by group,hb]
    exact A⁻¹.det_ne_zero
  let u : H := cartanCoefficientUnit4 H d S hmem (x 3)
  have hu : u.val = S*A*S⁻¹ := by
    change (cartanCoefficientUnit4 H d S hmem (x 3)).val = _
    unfold cartanCoefficientUnit4
    rw [dite_eq_left hx.2]
  have hchi : cartanCentralizerCoordinate4 H d S hmem (S*g⁻¹) = u⁻¹ := by
    apply Subtype.ext
    apply Units.ext
    rw [cartanCentralizerCoordinate_val4 H d S hmem _ hd,
      show (S*g⁻¹)⁻¹*S = g by group,hb]
    change _ = (u.val⁻¹).val
    rw [hu,show (S*A*S⁻¹)⁻¹ = S*A⁻¹*S⁻¹ by group]
    rfl
  change (cartanCentralizerCoordinate4 H d S hmem (S*g⁻¹))⁻¹ = u ∧
    inverseCoset H (S*g⁻¹) = inverseCoset H (S*P⁻¹)
  refine ⟨by rw [hchi,inv_inv],?_⟩
  have hfac : S*g⁻¹ = u.val⁻¹*(S*P⁻¹) := by rw [hg,hu]; group
  rw [hfac]
  exact inverseCoset_subgroup_mul H u⁻¹ _

/-- The frame-coordinate map is measurable on the genuine full rank chart,
and the extension by the identity is only used outside the chart. -/
theorem measurable_freeFrameCoset4 (H : Subgroup RealGL4) (S : RealGL4) :
    Measurable (fun u : U4 => inverseCoset H (S*(unitsOfMatrix4 (freeFrame4 u))⁻¹)) :=
  (measurable_inverseCoset H).comp
    (((continuous_const.mul continuous_inv : Continuous (fun g : RealGL4 => S*g⁻¹))).measurable.comp
      (measurable_unitsOfMatrix4.comp continuous_freeFrame4.measurable))

end TruthMines.Results.GL4BeyondEndoscopy
