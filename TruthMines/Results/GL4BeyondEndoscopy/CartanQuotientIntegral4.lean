-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.CartanQuotientCoordinates4
public import Mathlib.MeasureTheory.Constructions.Pi

/-! # Actual Haar quotient as a cyclic frame integral

No integrability estimate is presupposed: a nonnegative function on the
actual left quotient is integrated with the frozen Weil Haar normalization.
Tonelli separates the polynomial commutant coefficients from the three
free cyclic columns, with their precise determinant Jacobians. -/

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

/-- The exact coefficient-volume factor in the normalized quotient. -/
def coefficientShellWeight4 (H : Subgroup RealGL4) (d : V4) (S : RealGL4)
    (hmem : ∀ u : RealGL4, Commute u.val (companionMatrix4 d) → S*u*S⁻¹ ∈ H)
    (B : Set H) (a : V4) : ℝ≥0∞ :=
  if (companionCentralizerLinear4 d a).det ≠ 0 ∧ cartanCoefficientUnit4 H d S hmem a ∈ B then
    ENNReal.ofReal |(companionCentralizerLinear4 d a).det|⁻¹ else 0

theorem measurable_coefficientShellWeight4 (H : Subgroup RealGL4) (d : V4) (S : RealGL4)
    (hmem : ∀ u : RealGL4, Commute u.val (companionMatrix4 d) → S*u*S⁻¹ ∈ H)
    (B : Set H) (hB : MeasurableSet B) : Measurable (coefficientShellWeight4 H d S hmem B) := by
  have hc := (companionCentralizerLinear4 d).toContinuousLinearMap.continuous
  exact Measurable.ite ((isOpen_ne_fun hc.matrix_det continuous_const).measurableSet.inter
      ((measurable_cartanCoefficientUnit4 H d S hmem) hB))
    (hc.matrix_det.abs.measurable.inv.ennreal_ofReal) measurable_const

/-- Density of the genuine cyclic frame, zero off its invertible locus. -/
def freeFrameWeight4 (H : Subgroup RealGL4) (S : RealGL4) (F : RealGL4 ⧸ H → ℝ≥0∞)
    (u : U4) : ℝ≥0∞ :=
  if (freeFrame4 u).det ≠ 0 then
    ENNReal.ofReal (|(freeFrame4 u).det|⁻¹ ^ 3) *
      F (inverseCoset H (S*(unitsOfMatrix4 (freeFrame4 u))⁻¹))
  else 0

theorem measurable_freeFrameWeight4 (H : Subgroup RealGL4) (S : RealGL4)
    (F : RealGL4 ⧸ H → ℝ≥0∞) (hF : Measurable F) : Measurable (freeFrameWeight4 H S F) :=
  Measurable.ite (isOpen_ne_fun continuous_freeFrame4.matrix_det continuous_const).measurableSet
    ((continuous_freeFrame4.matrix_det.abs.measurable.inv.pow_const 3).ennreal_ofReal.mul
      (hF.comp (measurable_freeFrameCoset4 H S))) measurable_const

/-- Exact factorization of the genuine Cartan quotient integral.  The
coefficient-volume factor is expressed as an actual additive Lebesgue
integral, whose evaluation uses the regular Cartan evaluation matrix. -/
theorem realQuotientMeasureAbelian4_lintegral_frames
    (H : Subgroup RealGL4) (d : V4) (S : RealGL4)
    (hcomm : ∀ u : H, Commute (S⁻¹*u.val*S).val (companionMatrix4 d))
    (hmem : ∀ u : RealGL4, Commute u.val (companionMatrix4 d) → S*u*S⁻¹ ∈ H)
    (hH : IsClosed (H : Set RealGL4)) (hComm : ∀ u v : H, u*v = v*u)
    (B : Set H) (hBcompact : IsCompact B) (hBint : (interior B).Nonempty)
    (V : ℝ) (hV : 0 < V) (F : RealGL4 ⧸ H → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ q, F q ∂realQuotientMeasureAbelian4 H hH hComm B V) =
      (ENNReal.ofReal V)⁻¹ *
        ((∫⁻ a, coefficientShellWeight4 H d S hmem B a) *
         ∫⁻ u, freeFrameWeight4 H S F u) := by
  let χ := cartanCentralizerCoordinate4 H d S hmem
  let D : Set RealGL4 := χ ⁻¹' (Inv.inv ⁻¹' B)
  have hD : MeasurableSet D := (measurable_cartanCentralizerCoordinate4 H d S hmem)
    (measurable_inv hBcompact.measurableSet)
  let f : RealGL4 → ℝ≥0∞ := D.indicator (fun g => F (inverseCoset H g))
  have hf : Measurable f := (hF.comp (measurable_inverseCoset H)).indicator hD
  let f' : RealGL4 → ℝ≥0∞ := fun g => f (S*g⁻¹)
  have hfp : Measurable f' := hf.comp (realGLWeighted_inv_left4 S).measurable
  obtain ⟨G,hG,hGeq⟩ := (realGL_chart 4).measurableEmbedding.exists_measurable_extend hfp (fun _ => ⟨0⟩)
  have hGe (g : RealGL4) : G g.val = f' g := congrFun hGeq g
  let A := coefficientShellWeight4 H d S hmem B
  let U := freeFrameWeight4 H S F
  have hA : Measurable A := measurable_coefficientShellWeight4 H d S hmem B hBcompact.measurableSet
  have hU : Measurable U := measurable_freeFrameWeight4 H S F hF
  have hfirst :
      (∫⁻ q, F q ∂realQuotientMeasureAbelian4 H hH hComm B V) =
        (ENNReal.ofReal V)⁻¹ * (∫⁻ g : RealGL4, G g.val ∂realGLWeighted 4) := by
    rw [realQuotientMeasureAbelian4_eq_inverseShell4 H d S hcomm hmem hH hComm B hBcompact hBint V hV,
      lintegral_smul_measure,lintegral_map hF (measurable_inverseCoset H)]
    change (ENNReal.ofReal V)⁻¹ * (∫⁻ g in D, F (inverseCoset H g) ∂realGLWeighted 4) = _
    rw [← lintegral_indicator hD]
    change _ * (∫⁻ g, f g ∂realGLWeighted 4) = _
    congr 1
    rw [← (realGLWeighted_inv_left4 S).lintegral_comp hf]
    exact lintegral_congr fun g => (hGe g).symm
  rw [hfirst,centralizerProduct_weighted_lintegral4 d G hG]
  congr 1
  let E := centralizerProductDomain4 d
  let J : M4 → ℝ≥0∞ := fun x => A (x 3) * U (fun i : Fin 3 => x i.castSucc)
  have hE : MeasurableSet E := (isOpen_centralizerProductDomain4 d).measurableSet
  have hJ (x : M4) (hx : x ∉ E) : J x = 0 := by
    by_cases hP : (chartFrame4 x).det ≠ 0
    · have ha : (companionCentralizerLinear4 d (x 3)).det = 0 := by
        by_contra hh; exact hx ⟨hP,hh⟩
      simp [J,A,coefficientShellWeight4,ha]
    · have hp : (freeFrame4 (fun i : Fin 3 => x i.castSucc)).det = 0 := by
        rw [← frame_eq_freeFrame4]; exact not_ne_iff.mp hP
      simp [J,U,freeFrameWeight4,hp]
  have hpoint (x : M4) (hx : x ∈ E) :
      ENNReal.ofReal (|(chartFrame4 x).det|⁻¹ ^ 3 *
          |(companionCentralizerLinear4 d (x 3)).det|⁻¹) *
        G (centralizerProductChart4 d x) = J x := by
    have hd : (centralizerProductChart4 d x).det ≠ 0 := by
      rw [centralizerProductChart4,Matrix.det_mul]; exact mul_ne_zero hx.1 hx.2
    let g := unitsOfMatrix4 (centralizerProductChart4 d x)
    have h := cartanProductChart_coordinates4 H d S hmem x hx
    rw [← show g.val = centralizerProductChart4 d x from unitsOfMatrix4_val _ hd,hGe g]
    change _ * f (S*g⁻¹) = J x
    have hB : S*g⁻¹ ∈ D ↔ cartanCoefficientUnit4 H d S hmem (x 3) ∈ B := by
      change (χ (S*g⁻¹))⁻¹ ∈ B ↔ _
      rw [h.1]
    have hP : (freeFrame4 (fun i : Fin 3 => x i.castSucc)).det ≠ 0 := by
      rw [← frame_eq_freeFrame4]; exact hx.1
    by_cases hb : cartanCoefficientUnit4 H d S hmem (x 3) ∈ B
    · rw [show f (S*g⁻¹) = F (inverseCoset H (S*g⁻¹)) from Set.indicator_of_mem (hB.mpr hb) _,
        h.2]
      dsimp only [J,A,U,coefficientShellWeight4,freeFrameWeight4]
      rw [ite_eq_left ⟨hx.2,hb⟩,ite_eq_left hP,← frame_eq_freeFrame4,
        ENNReal.ofReal_mul (by positivity)]
      ac_rfl
    · rw [show f (S*g⁻¹) = 0 from Set.indicator_of_notMem (mt hB.mp hb) _,mul_zero]
      simp [J,A,coefficientShellWeight4,hb]
  rw [setLIntegral_congr_fun hE hpoint,← lintegral_indicator hE]
  have Hind : E.indicator J = J := by
    funext x
    by_cases hx : x ∈ E
    · exact Set.indicator_of_mem hx _
    · rw [Set.indicator_of_notMem hx,hJ x hx]
  rw [Hind]
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => V4) (Fin.last 3)
  have he : MeasurePreserving e (realMatrixMeasure 4) (volume : Measure (V4 × U4)) := by
    change MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => V4) (Fin.last 3))
      (volume : Measure (Fin 4 → V4)) (volume : Measure (V4 × U4))
    exact volume_preserving_piFinSuccAbove (fun _ : Fin 4 => V4) (Fin.last 3)
  have heu : (fun x : M4 => A (e x).1 * U (e x).2) = J := by
    funext x
    change A (x 3) * U (fun i : Fin 3 => x ((Fin.last 3).succAbove i)) = _
    rw [Fin.succAbove_last]
  rw [← heu]
  have hM : Measurable (fun p : V4 × U4 => A p.1 * U p.2) :=
    (hA.comp measurable_fst).mul (hU.comp measurable_snd)
  calc
    _ = ∫⁻ p : V4 × U4, A p.1 * U p.2 := he.lintegral_comp hM
    _ = (∫⁻ a, A a) * (∫⁻ u, U u) := lintegral_prod_mul hA.aemeasurable hU.aemeasurable

end TruthMines.Results.GL4BeyondEndoscopy
