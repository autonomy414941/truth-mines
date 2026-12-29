module

public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.GaussianMomentsAndWick
public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.Mesoscopic.MaxwellRestriction
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.Analysis.Matrix.Order
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-!
# Canonical Gaussian law for an observation window

The colour components of the free curvature are independent, each with
the infinite-lattice Maxwell covariance. The law of their quadratic
energies depends only on the Gram matrix of the rows. The number of
input noise variables can change with the box.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic

open MeasureTheory Filter
open scoped Topology

open ProbabilityTheory

variable {ι κ α : Type} [Fintype ι] [Fintype κ] [Fintype α]

private theorem linear_image_law (A : α → ι → ℝ) (B : α → κ → ℝ)
    (h : ∀ p q, ∑ k, A p k * A q k = ∑ k, B p k * B q k) :
    (stdNormalPi ι).map (fun z p => ∑ k, A p k * z k) =
      (stdNormalPi κ).map (fun z p => ∑ k, B p k * z k) := by
  classical
  apply Measure.ext_of_charFunDual
  funext L
  rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one,
    Measure.map_map L.continuous.measurable (Measurable.of_eval fun p => measurable_linearComb (A p)),
    Measure.map_map L.continuous.measurable (Measurable.of_eval fun p => measurable_linearComb (B p))]
  let a : α → ℝ := fun p => L (Pi.single p 1)
  have hL (v : α → ℝ) : L v = ∑ p, a p * v p := by
    have he : v = ∑ p, v p • (Pi.single p 1 : α → ℝ) := by
      ext p
      simp [Finset.sum_apply, Pi.single_apply, mul_ite]
    conv_lhs => rw [he]
    rw [map_sum]
    exact Finset.sum_congr rfl fun p _ => by rw [map_smul, smul_eq_mul, mul_comm]
  have hlin {ι : Type} [Fintype ι] (M : α → ι → ℝ) :
      L ∘ (fun (z : ι → ℝ) p => ∑ k, M p k * z k) =
      (fun z => ∑ k, (∑ p, a p * M p k) * z k) := by
    ext z
    rw [Function.comp_apply, hL]
    simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  have hquad {ι : Type} [Fintype ι] (M : α → ι → ℝ) :
      (∑ k, (∑ p, a p * M p k) ^ 2) =
        ∑ p, ∑ q, a p * a q * (∑ k, M p k * M q k) := by
    simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hlin A, hlin B, map_linearComb_stdNormalPi, map_linearComb_stdNormalPi]
  have hv : (∑ k, (∑ p, a p * A p k) ^ 2) = ∑ k, (∑ p, a p * B p k) ^ 2 := by
    simp_rw [hquad, h]
  congr 2
  exact Subtype.ext hv

/-- Gauge-invariant free-field energies at all requested plaquettes,
formed from D independent real colours. -/
def gaussianEnergies (D : ℕ) (A : α → ι → ℝ) (z : ι × Fin D → ℝ) (p : α) : ℝ :=
  gaussianHalfNormSq D (colorGaussianVec D (A p) z)

omit [Fintype α] in
theorem continuous_gaussianEnergies (D : ℕ) (A : α → ι → ℝ) :
    Continuous (gaussianEnergies D A) := by
  unfold gaussianEnergies gaussianHalfNormSq colorGaussianVec
  fun_prop

/-- This law depends only on the covariance, independently of the
rectangular Gaussian factorization used by the entropy coupling. -/
theorem gaussianEnergies_law (D : ℕ) (A : α → ι → ℝ) (B : α → κ → ℝ)
    (h : ∀ p q, ∑ k, A p k * A q k = ∑ k, B p k * B q k) :
    (stdNormalPi (ι × Fin D)).map (gaussianEnergies D A) =
      (stdNormalPi (κ × Fin D)).map (gaussianEnergies D B) := by
  classical
  let R {ι : Type} := fun (M : α → ι → ℝ) (p : α × Fin D) (i : ι × Fin D) =>
    if i.2 = p.2 then M p.1 i.1 else 0
  have hr : ∀ p q, ∑ k, R A p k * R A q k = ∑ k, R B p k * R B q k := by
    rintro ⟨p, a⟩ ⟨q, b⟩
    by_cases hab : a = b
    · subst b
      simpa [R, Fintype.sum_prod_type, ite_mul, mul_ite] using h p q
    · have hz {ι : Type} [Fintype ι] (M : α → ι → ℝ) :
          ∑ k, R M (p, a) k * R M (q, b) k = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hka : k.2 = a
        · simp [R, hka, hab]
        · simp [R, hka]
      rw [hz A, hz B]
  let F := fun (y : α × Fin D → ℝ) (p : α) => gaussianHalfNormSq D (fun a => y (p, a))
  have hf : Measurable F := by unfold F gaussianHalfNormSq; fun_prop
  have he {ι : Type} [Fintype ι] (M : α → ι → ℝ) :
      (stdNormalPi (ι × Fin D)).map (gaussianEnergies D M) =
        ((stdNormalPi (ι × Fin D)).map (fun z p => ∑ k, R M p k * z k)).map F := by
    rw [Measure.map_map hf (Measurable.of_eval fun p => measurable_linearComb (R M p))]
    congr 1
    funext z p
    apply congrArg (gaussianHalfNormSq D)
    funext a
    simp [colorGaussianVec, R, Fintype.sum_prod_type, ite_mul]
  rw [he A, he B, linear_image_law _ _ hr]

open scoped MatrixOrder Matrix

/-- A canonical square factor for the restricted Fourier kernel. -/
def maxwellFactor (b : Fin 4 → ℕ) : Matrix (BoxPlaquette b) (BoxPlaquette b) ℝ :=
  CFC.sqrt (maxwellCovariance b)

theorem maxwellFactor_gram {b : Fin 4 → ℕ} (p q : BoxPlaquette b) :
    ∑ k, maxwellFactor b p k * maxwellFactor b q k = infMaxwellEntry p q := by
  let Q := maxwellCovariance b
  let S := CFC.sqrt Q
  have hs : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Q)
  have he : S * Sᴴ = Q := by
    rw [hs.isHermitian.eq]
    exact CFC.sqrt_mul_sqrt_self _ (Matrix.nonneg_iff_posSemidef.mpr (maxwellCovariance_psd b))
  change ∑ k, S p k * S q k = Q p q
  simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial] using
    congrArg (fun M : Matrix (BoxPlaquette b) (BoxPlaquette b) ℝ => M p q) he

end TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic
