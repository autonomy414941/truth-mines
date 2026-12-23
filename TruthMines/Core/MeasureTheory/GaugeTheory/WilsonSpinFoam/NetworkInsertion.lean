module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonSpinFoam.SiteLocal
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonSpinFoam.TensorHaar

/-!
# Insertion of an arbitrary lattice spin network

We use the unscaled representation entries in Oeckl and Pfeiffer, §3.2.
The comparison with the Core's orthonormal Peter–Weyl conventions is explicit.
All contractions are on the native lattice, including links that wrap to the same site.
-/

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators InnerProductSpace Matrix

namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonSpinFoam.Network
open CompactGraph SiteLocal SU2WilsonBessel

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

abbrev LinkLabels (L : Fin 4 → ℕ) := Link4D L → IrrepClass (SUN 2)
abbrev SiteTensors (τ : LinkLabels L) := ∀ x, vertexInvariantSpace τ origin dest x

/-- The genuine spin network obtained by contracting actual matrix elements with
invariant tensors at all sites, in the unscaled convention of the source. -/
def observable (τ : LinkLabels L) (Q : SiteTensors τ) : C(GaugeConfig 2 L, ℂ) :=
  let X := fun x => (Q x).1
  ⟨fun U => ∑ p : GraphIndex τ, tensorWeight τ origin dest X p *
    ∏ l, ((τ l).representative.matrices (U l)).1 (p l).1 (p l).2,
    continuous_finsetSum _ fun p _ => continuous_const.mul (continuous_finsetProd _ fun l _ =>
      (finiteMatrixEntry (τ l).representative.matrices (τ l).representative.continuous_matrices
        (p l).1 (p l).2).continuous.comp (continuous_apply l))⟩

/-- Core uses normalized matrix coefficients, contributing a square root of the
dimension per link. No representation-dependent factor is silently discarded. -/
theorem spinTensorObservable_eq (τ : LinkLabels L) (Q : SiteTensors τ) (U : GaugeConfig 2 L) :
    spinTensorObservable τ origin dest (fun x => (Q x).1) U =
      (∏ l, irrepCoefficientScale (τ l)) * observable τ Q U := by
  classical
  rw [spinTensorObservable_apply]
  change _ = _ * ∑ p : GraphIndex τ, _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl fun p _ => ?_
  change _ * (∏ l, irrepCoefficientScale (τ l) * ((τ l).representative.matrices (U l)).1
    (p l).1 (p l).2) = _
  rw [Finset.prod_mul_distrib]
  ring

theorem observable_gauge_invariant (τ : LinkLabels L) (Q : SiteTensors τ) (U : GaugeConfig 2 L)
    (g : Site4D L → SUN 2) : observable τ Q (gaugeTransform g U) = observable τ Q U := by
  have h := spinTensorObservable_invariant τ origin dest _ (fun x => (Q x).2) g U
  simp_rw [spinTensorObservable_eq τ Q] at h
  exact mul_left_cancel₀ (Finset.prod_ne_zero_iff.mpr fun l _ => irrepCoefficientScale_ne_zero (τ l)) h

abbrev Rows (m : Plaquette4D L → ℕ) := ∀ f, corners (spinAt m f)
abbrev FaceSlot (m : Plaquette4D L → ℕ) (l : Link4D L) := VertexSlot (strands (spinAt m)) S T l
abbrev joint (m : Plaquette4D L → ℕ) (τ : LinkLabels L) (l : Link4D L) :=
  tensorUnitaryRep (vertexTensorRep (strands (spinAt m)) S T l) (τ l).representative.matrices
abbrev invSpace (m : Plaquette4D L → ℕ) (τ : LinkLabels L) (l : Link4D L) :=
  (euclideanMatrixRep (joint m τ l)).invariants
abbrev Choice (m : Plaquette4D L → ℕ) (τ : LinkLabels L) :=
  ∀ l : Link4D L, Fin (Module.finrank ℂ (invSpace m τ l))
abbrev basis (m : Plaquette4D L → ℕ) (τ : LinkLabels L) (l : Link4D L) :=
  stdOrthonormalBasis ℂ (invSpace m τ l)

abbrev row (m : Plaquette4D L → ℕ) (i : Rows m) (l : Link4D L) : FaceSlot m l :=
  slot (spinAt m) (b 0) (b 1) (b 2) (b 3) (rows (spinAt m) i) l
abbrev col (m : Plaquette4D L → ℕ) (i : Rows m) (l : Link4D L) : FaceSlot m l :=
  slot (spinAt m) (b 0) (b 1) (b 2) (b 3) (cols (spinAt m) i) l

/-- Magnetic-index assignments before the physical sites are separated. -/
abbrev Indices (m : Plaquette4D L → ℕ) (τ : LinkLabels L) := Rows m × GraphIndex τ

private def cm (m : Plaquette4D L → ℕ) (τ : LinkLabels L) (z : Indices m τ) (l : Link4D L) :
    C(SUN 2, ℂ) :=
  finiteMatrixEntry (joint m τ l) (continuous_tensorUnitaryRep _ _
    (continuous_vertexTensorRep _ _ _ _) (τ l).representative.continuous_matrices)
    (row m z.1 l, (z.2 l).1) (col m z.1 l, (z.2 l).2)

abbrev val (m : Plaquette4D L → ℕ) (τ : LinkLabels L) (Q : SiteTensors τ)
    (k : Choice m τ) (z : Indices m τ) :=
  tensorWeight τ origin dest (fun x => (Q x).1) z.2 * ∏ l : Link4D L,
    (basis m τ l (k l)).1 (row m z.1 l,(z.2 l).1) *
      star ((basis m τ l (k l)).1 (col m z.1 l,(z.2 l).2))

private theorem multiply_inserted (m : Plaquette4D L → ℕ) (τ : LinkLabels L)
    (Q : SiteTensors τ) (U : GaugeConfig 2 L) :
    (∏ f, ((spinAt m f).representative.matrices (plaquetteHolonomy U f)).1.trace) * observable τ Q U =
      ∑ z : Indices m τ, tensorWeight τ origin dest (fun x => (Q x).1) z.2 * ∏ l, cm m τ z l (U l) := by
  classical
  have he := faceTraces_eq_linkTerms (spinAt m) (b 0) (b 1) (b 2) (b 3) U
  change (∏ f, ((spinAt m f).representative.matrices (plaquetteHolonomy U f)).1.trace) = _ at he
  rw [he]
  change (∑ i : Rows m, _) * (∑ p : GraphIndex τ, _) = _
  rw [Finset.sum_mul, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl fun p _ => ?_
  change _ * (_ * _) = _ * ∏ l, (vertexTensorMatrix (strands (spinAt m)) S T l (U l)
    (row m i l) (col m i l)) * ((τ l).representative.matrices (U l)).1 (p l).1 (p l).2
  rw [Finset.prod_mul_distrib]
  ring

/-- Before localization, integrate independent Haar link variables in the *enlarged*
representation, then sum over the true invariant intertwiners on every link. -/
theorem integral_with_insertion (m : Plaquette4D L → ℕ) (τ : LinkLabels L) (Q : SiteTensors τ) :
    (∫ U : GaugeConfig 2 L, (∏ f, ((spinAt m f).representative.matrices
      (plaquetteHolonomy U f)).1.trace) * observable τ Q U ∂configHaar 2 L) =
      ∑ k : Choice m τ, ∑ z : Indices m τ, val m τ Q k z := by
  classical
  simp_rw [multiply_inserted]
  rw [integral_finsetSum, Finset.sum_comm]
  · apply Finset.sum_congr rfl fun z _ => ?_
    rw [integral_const_mul]
    change _ * (∫ U : Link4D L → SUN 2, ∏ l, cm m τ z l (U l) ∂Measure.pi (fun _ => sunHaar 2)) = _
    rw [integral_fintype_prod_eq_prod]
    have hl (l : Link4D L) := integral_matrixEntry_eq_intertwiners (joint m τ l)
      (continuous_tensorUnitaryRep _ _ (continuous_vertexTensorRep _ _ _ _)
        (τ l).representative.continuous_matrices) (sunHaar 2) (basis m τ l)
        (row m z.1 l,(z.2 l).1) (col m z.1 l,(z.2 l).2)
    change _ * (∏ l : Link4D L, ∫ g, ((joint m τ l) g).1 (row m z.1 l,(z.2 l).1)
      (col m z.1 l,(z.2 l).2) ∂sunHaar 2) = _
    simp_rw [hl, Fintype.prod_sum, Finset.mul_sum]
  · intro z _
    exact (continuous_const.mul (continuous_finsetProd _ fun l _ =>
      (cm m τ z l).continuous.comp (continuous_apply l))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonSpinFoam.Network
