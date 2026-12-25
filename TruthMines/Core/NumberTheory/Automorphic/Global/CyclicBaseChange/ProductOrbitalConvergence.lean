/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.ProductOrbital
public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.SemisimpleOrbital

/-! # Absolute convergence of cyclic product orbital integrals

The class comparison implies that the true product orbit is the inverse
image of the closed norm orbit. Its actual centralizer quotient has the
closed-orbit topology, so all continuous compactly supported tests have
absolutely convergent integrals. For tensor tests the convolution
reduction is consequently an equality of absolutely convergent integrals. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open _root_.MeasureTheory _root_.MeasureTheory.Measure Set Function Topology
open scoped ENNReal Classical Pointwise
open TruthMines.Core.MeasureTheory.InverseCoset
open TruthMines.Core.MeasureTheory.Weil
open TruthMines.Core.NumberTheory.Automorphic.Shintani
open TruthMines.Core.NumberTheory.Automorphic.Global
open TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange
open TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.ProductOrbital
open TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.SemisimpleOrbital
namespace TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.ProductOrbital
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem continuous_chainNorm (m : ℕ) :
    Continuous (chainNorm m : (Fin (m+1) → G) → G) := by
  induction m with
  | zero => exact continuous_apply 0
  | succ m ih =>
    have ht : Continuous (Fin.tail : (Fin (m+2) → G) → (Fin (m+1) → G)) :=
      continuous_pi fun i => continuous_apply i.succ
    exact (continuous_apply 0).mul (ih.comp ht)

/-- Genuine product orbit closure is exactly the pullback of closure of
the one-component twisted norm orbit. -/
theorem isClosed_cycleOrbitalRange (m : ℕ) (τ : MulAut G) (δ : Fin (m+1) → G)
    (hc : IsClosed {y | ∃ c : G, c⁻¹*chainNorm m δ*τ c=y}) :
    IsClosed {y | ∃ x, cycleOrbitalPoint m τ δ x = y} := by
  have he : {y | ∃ x, cycleOrbitalPoint m τ δ x = y} =
      chainNorm m ⁻¹' {y | ∃ c : G, c⁻¹*chainNorm m δ*τ c=y} := by
    ext y
    exact cycleTwistedConj_iff_chainNorm m τ δ y
  rw [he]
  exact hc.preimage (continuous_chainNorm m)

variable [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

def cycleOrbitMap (m : ℕ) (τ : MulAut G) (δ : (Fin (m+1) → G)) :
    (Fin (m+1) → G) ⧸ cycleCentralizer m τ δ → (Fin (m+1) → G) :=
  descend _ (cycleOrbitalPoint m τ δ) (cycleOrbitalPoint_invariant m τ δ)

theorem isClosedEmbedding_cycleOrbitMap (m : ℕ) (τ : MulAut G) (hτ : Continuous τ)
    (δ : (Fin (m+1) → G)) (hc : IsClosed {y | ∃ c : G, c⁻¹*chainNorm m δ*τ c=y}) :
    IsClosedEmbedding (cycleOrbitMap m τ δ) := by
  let act := frobTwistAction (cycleShift m τ)
  let : SMul (Fin (m+1) → G) (Fin (m+1) → G) := act.toSemigroupAction.toSMul
  let : MulAction (Fin (m+1) → G) (Fin (m+1) → G) := act
  let : ContinuousSMul (Fin (m+1) → G) (Fin (m+1) → G) := ⟨by
    change Continuous (fun p : (Fin (m+1) → G) × (Fin (m+1) → G) => p.1*p.2*(cycleShift m τ p.1)⁻¹)
    exact (continuous_fst.mul continuous_snd).mul
      (((continuous_cycleShift m τ hτ).comp continuous_fst).inv)⟩
  have he : MulAction.orbit (Fin (m+1) → G) δ = {y | ∃ x, cycleOrbitalPoint m τ δ x = y} := by
    ext y
    constructor
    · rintro ⟨g,hg⟩
      refine ⟨g⁻¹,?_⟩
      change g*δ*(cycleShift m τ g)⁻¹=y at hg
      simpa [cycleOrbitalPoint] using hg
    · rintro ⟨g,hg⟩
      refine ⟨g⁻¹,?_⟩
      change g⁻¹*δ*(cycleShift m τ g⁻¹)⁻¹=y
      simpa [cycleOrbitalPoint] using hg
  have hclosed := isClosed_cycleOrbitalRange m τ δ hc
  rw [←he] at hclosed
  have hs : cycleCentralizer m τ δ = MulAction.stabilizer (Fin (m+1) → G) δ :=
    (stabilizer_frobTwistAction _ _).symm
  have h := closedEmbedding_ofQuotientStabilizer (G:=(Fin (m+1) → G)) δ hclosed
  have htr {H₁ H₂ : Subgroup (Fin (m+1) → G)} (e : H₁ = H₂) :
      IsClosedEmbedding (Subgroup.quotientEquivOfEq e) := by
    subst H₂
    have hq : (Subgroup.quotientEquivOfEq (rfl : H₁=H₁) : ((Fin (m+1) → G) ⧸ H₁) → _) = id := by
      funext q
      induction q using Quotient.inductionOn' with
      | _ g => rfl
    rw [hq]
    exact IsClosedEmbedding.id
  have hm : cycleOrbitMap m τ δ =
      MulAction.ofQuotientStabilizer (Fin (m+1) → G) δ ∘ Subgroup.quotientEquivOfEq hs := by
    funext q
    obtain ⟨x,rfl⟩ := inverseCoset_surj (cycleCentralizer m τ δ) q
    rw [cycleOrbitMap,descend_inverseCoset]
    change x⁻¹*δ*cycleShift m τ x = x⁻¹*δ*(cycleShift m τ x⁻¹)⁻¹
    rw [map_inv,inv_inv]
  rw [hm]
  exact h.comp (htr hs)

variable [MeasurableSpace G] [BorelSpace G]
/-- Absolute convergence for every compact continuous test on the actual
product group once the norm orbit is closed. -/
theorem integrable_cycleOrbitMap (m : ℕ) (τ : MulAut G) (hτ : Continuous τ)
    (δ : (Fin (m+1) → G)) (hc : IsClosed {y | ∃ c : G, c⁻¹*chainNorm m δ*τ c=y})
    (μ : Measure G) [μ.IsHaarMeasure]
    (η : Measure (chainCentralizer m τ δ)) [η.IsHaarMeasure] [η.IsMulRightInvariant]
    {f : (Fin (m+1) → G) → ℂ} (hf : Continuous f) (hfs : HasCompactSupport f) :
    Integrable (f ∘ cycleOrbitMap m τ δ)
      (quotientMeasureLCSC (cycleCentralizer m τ δ) (Measure.pi fun _ : Fin (m+1) => μ)
      (cycleCentralizerMeasure m τ δ η) (cycleCentralizer_closed m τ hτ δ)) := by
  let H := cycleCentralizer m τ δ
  let hH : IsClosed (H : Set (Fin (m+1) → G)) := cycleCentralizer_closed m τ hτ δ
  let : IsClosed (H : Set (Fin (m+1) → G)) := hH
  let : PolishSpace (Fin (m+1) → G) := polish_of_lcsc_group (Fin (m+1) → G)
  let : BorelSpace ((Fin (m+1) → G) ⧸ H) := CosetSpace.borelSpace
  let ν := quotientMeasureLCSC H (Measure.pi fun _ : Fin (m+1) => μ)
      (cycleCentralizerMeasure m τ δ η) hH
  let : IsFiniteMeasureOnCompacts ν :=
    quotientMeasureLCSC_finiteOnCompacts H _ _ hH
  have he := isClosedEmbedding_cycleOrbitMap m τ hτ δ hc
  have hs : HasCompactSupport (f ∘ cycleOrbitMap m τ δ) := by
    apply HasCompactSupport.of_support_subset_isCompact (he.isCompact_preimage hfs)
    intro q hq
    exact subset_tsupport f hq
  exact (hf.comp he.continuous).integrable_of_hasCompactSupport hs

theorem integrable_cycleOrbitalCompact (m : ℕ) (τ : MulAut G) (hτ : Continuous τ)
    (δ : (Fin (m+1) → G)) (hc : IsClosed {y | ∃ c : G, c⁻¹*chainNorm m δ*τ c=y})
    (μ : Measure G) [μ.IsHaarMeasure]
    (η : Measure (chainCentralizer m τ δ)) [η.IsHaarMeasure] [η.IsMulRightInvariant]
    (f : Fin (m+1) → G → ℂ) (hf : ∀ i, Continuous (f i))
    (hfs : ∀ i, HasCompactSupport (f i)) :
    Integrable (cycleOrbitalFunction m τ δ f) (quotientMeasureLCSC
      (cycleCentralizer m τ δ) (Measure.pi fun _ : Fin (m+1) => μ)
      (cycleCentralizerMeasure m τ δ η) (cycleCentralizer_closed m τ hτ δ)) := by
  let F : (Fin (m+1) → G) → ℂ := fun x => ∏ i, f i (x i)
  have hF : Continuous F := continuous_finsetProd _ fun i _ => (hf i).comp (continuous_apply i)
  have hFs : HasCompactSupport F := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_univ_pi fun i => hfs i)
    intro x hx
    change (∏ i, f i (x i)) ≠ 0 at hx
    intro i _
    apply subset_tsupport (f i)
    intro hz
    exact hx (Finset.prod_eq_zero (Finset.mem_univ i) hz)
  have hI := integrable_cycleOrbitMap m τ hτ δ hc μ η hF hFs
  have he : F ∘ cycleOrbitMap m τ δ = cycleOrbitalFunction m τ δ f := by
    funext q
    obtain ⟨x,rfl⟩ := inverseCoset_surj (cycleCentralizer m τ δ) q
    simp [cycleOrbitMap,cycleOrbitalFunction,F,descend_inverseCoset]
  rw [he] at hI
  exact hI

theorem integral_cycleOrbitalCompact (m : ℕ) (τ : MulAut G) (hτ : Continuous τ)
    (δ : (Fin (m+1) → G)) (hc : IsClosed {y | ∃ c : G, c⁻¹*chainNorm m δ*τ c=y})
    (μ : Measure G) [μ.IsHaarMeasure]
    (η : Measure (chainCentralizer m τ δ)) [η.IsHaarMeasure] [η.IsMulRightInvariant]
    (f : Fin (m+1) → G → ℂ) (hf : ∀ i, Continuous (f i))
    (hfs : ∀ i, HasCompactSupport (f i)) :
    Integrable (cycleOrbitalFunction m τ δ f) (quotientMeasureLCSC
      (cycleCentralizer m τ δ) (Measure.pi fun _ : Fin (m+1) => μ)
      (cycleCentralizerMeasure m τ δ η) (cycleCentralizer_closed m τ hτ δ)) ∧
    Integrable (chainOrbitalComplex m τ δ μ f) (quotientMeasureLCSC
      (chainCentralizer m τ δ) μ η (chainCentralizer_closed m τ hτ δ)) ∧
    (∫ q, cycleOrbitalFunction m τ δ f q ∂quotientMeasureLCSC
      (cycleCentralizer m τ δ) (Measure.pi fun _ : Fin (m+1) => μ)
      (cycleCentralizerMeasure m τ δ η) (cycleCentralizer_closed m τ hτ δ)) =
      ∫ q, chainOrbitalComplex m τ δ μ f q ∂quotientMeasureLCSC
      (chainCentralizer m τ δ) μ η (chainCentralizer_closed m τ hτ δ) := by
  have hI := integrable_cycleOrbitalCompact m τ hτ δ hc μ η f hf hfs
  exact ⟨hI,integral_cycleOrbitalComplex m τ hτ δ μ η f (fun i => (hf i).measurable) hI⟩

end TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.ProductOrbital
