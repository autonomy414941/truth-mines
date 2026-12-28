module

public import TruthMines.Core.Probability.StatMech.Gibbs.FiniteSpins
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Positive-density product Gibbs specifications

The weighted finite-spin construction extends to arbitrary measurable spin
spaces with a sigma-finite reference measure and arbitrary site sets. Each
finite block uses the corresponding finite product law; the old and new
values on a nested block may be exchanged by a measure-preserving
permutation of the product coordinates.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace TruthMines.Core.Probability.StatMech

open MeasureTheory Measure Filter Set
open scoped ENNReal

variable {V S : Type*} [MeasurableSpace S]

/-- Joint extension, measurable in the exterior configuration and the sampled
finite-coordinate vector. -/
theorem measurable_extendSpin_joint (Λ : Finset V) :
    @Measurable ((V → S) × (Λ → S)) (V → S)
      (.prod (cylinderEvents (Λ : Set V)ᶜ) MeasurableSpace.pi)
      MeasurableSpace.pi (fun p => extendSpin Λ p.1 p.2) := by
  classical
  rw [@measurable_pi_iff]
  intro x
  by_cases hx : x ∈ Λ
  · simp_rw [extendSpin_of_mem hx]
    exact (measurable_pi_apply (⟨x,hx⟩ : Λ)).comp measurable_snd
  · simp_rw [extendSpin_of_notMem hx]
    exact (measurable_cylinderEvent_apply hx).comp measurable_fst

private theorem measurable_extendSpin_joint' (Λ : Finset V) :
    Measurable (fun p : (V → S) × (Λ → S) => extendSpin Λ p.1 p.2) := by
  classical
  rw [@measurable_pi_iff]
  intro x
  by_cases hx : x ∈ Λ
  · simp_rw [extendSpin_of_mem hx]
    exact (measurable_pi_apply (⟨x,hx⟩ : Λ)).comp measurable_snd
  · simp_rw [extendSpin_of_notMem hx]
    exact (measurable_pi_apply x).comp measurable_fst

theorem measurable_extendSpin_right (Λ : Finset V) (η : V → S) :
    Measurable (extendSpin Λ η : (Λ → S) → V → S) :=
  (measurable_extendSpin_joint' Λ).comp (measurable_const.prodMk measurable_id)

section Swap

variable {Λ Λ' : Finset V}

private def swapBlockSlot (h : Λ ⊆ Λ') (q : Λ' ⊕ Λ) : Λ' ⊕ Λ := by
  classical
  exact match q with
    | Sum.inl i => if hi : i.val ∈ Λ then Sum.inr ⟨i.val,hi⟩ else Sum.inl i
    | Sum.inr j => Sum.inl ⟨j.val,h j.prop⟩

private theorem swapBlockSlot_involutive (h : Λ ⊆ Λ') :
    Function.Involutive (swapBlockSlot h) := by
  classical
  intro q
  cases q with
  | inl i =>
    by_cases hi : i.val ∈ Λ <;> simp [swapBlockSlot, hi]
  | inr j => simp [swapBlockSlot, j.prop]

private def swapBlockSlotEquiv (h : Λ ⊆ Λ') : (Λ' ⊕ Λ) ≃ (Λ' ⊕ Λ) :=
  ⟨swapBlockSlot h, swapBlockSlot h, swapBlockSlot_involutive h, swapBlockSlot_involutive h⟩

/-- Integral analogue of the finite-spin swap: exchange the two sampled values
of each site in the smaller block, leaving every other coordinate fixed. -/
theorem lintegral_extendSpin_swap (ν : Measure S) [SigmaFinite ν]
    (h : Λ ⊆ Λ') (η : V → S) {K : (V → S) × (V → S) → ℝ≥0∞} (hK : Measurable K) :
    (∫⁻ τ : Λ' → S, ∫⁻ ρ : Λ → S,
      K (extendSpin Λ' η τ, extendSpin Λ (extendSpin Λ' η τ) ρ)
        ∂Measure.pi (fun _ => ν) ∂Measure.pi (fun _ => ν)) =
    ∫⁻ τ : Λ' → S, ∫⁻ ρ : Λ → S,
      K (extendSpin Λ (extendSpin Λ' η τ) ρ, extendSpin Λ' η τ)
        ∂Measure.pi (fun _ => ν) ∂Measure.pi (fun _ => ν) := by
  classical
  let a := MeasurableEquiv.sumPiEquivProdPi (fun _ : Λ' ⊕ Λ => S)
  let b := MeasurableEquiv.piCongrLeft (fun _ : Λ' ⊕ Λ => S) (swapBlockSlotEquiv h)
  let e := a.symm.trans (b.trans a)
  let m := (Measure.pi (fun _ : Λ' => ν)).prod (Measure.pi (fun _ : Λ => ν))
  have ha := measurePreserving_sumPiEquivProdPi (fun _ : Λ' ⊕ Λ => ν)
  have hb := measurePreserving_piCongrLeft (fun _ : Λ' ⊕ Λ => ν) (swapBlockSlotEquiv h)
  have hp : MeasurePreserving e m m := ha.comp (hb.comp (ha.symm a))
  have hmap (z : Λ' ⊕ Λ → S) (q : Λ' ⊕ Λ) :
      b z q = z (swapBlockSlot h q) := by
    have heq := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => S) (swapBlockSlotEquiv h) z
      ((swapBlockSlotEquiv h).symm q)
    rw [Equiv.apply_symm_apply] at heq
    exact heq
  let σ (p : (Λ' → S) × (Λ → S)) := extendSpin Λ' η p.1
  let σ' (p : (Λ' → S) × (Λ → S)) := extendSpin Λ (σ p) p.2
  have hs : Measurable σ := (measurable_extendSpin_right Λ' η).comp measurable_fst
  have hs' : Measurable σ' := (measurable_extendSpin_joint' Λ).comp
    (hs.prodMk measurable_snd)
  have he₁ (p : (Λ' → S) × (Λ → S)) : σ (e p) = σ' p := by
    funext x
    by_cases hx' : x ∈ Λ'
    · rw [show σ (e p) x = (e p).1 ⟨x,hx'⟩ from extendSpin_of_mem hx']
      by_cases hx : x ∈ Λ
      · rw [show σ' p x = p.2 ⟨x,hx⟩ from extendSpin_of_mem hx]
        change (b (a.symm p)) (Sum.inl ⟨x,hx'⟩) = _
        rw [hmap]
        simp [swapBlockSlot, hx, a]; rfl
      · rw [show σ' p x = σ p x from extendSpin_of_notMem hx,
          show σ p x = p.1 ⟨x,hx'⟩ from extendSpin_of_mem hx']
        change (b (a.symm p)) (Sum.inl ⟨x,hx'⟩) = _
        rw [hmap]
        simp [swapBlockSlot, hx, a]; rfl
    · rw [show σ (e p) x = η x from extendSpin_of_notMem hx',
        show σ' p x = σ p x from extendSpin_of_notMem (fun hx => hx' (h hx)),
        show σ p x = η x from extendSpin_of_notMem hx']
  have he₂ (p : (Λ' → S) × (Λ → S)) : σ' (e p) = σ p := by
    funext x
    by_cases hx : x ∈ Λ
    · rw [show σ' (e p) x = (e p).2 ⟨x,hx⟩ from extendSpin_of_mem hx,
        show σ p x = p.1 ⟨x,h hx⟩ from extendSpin_of_mem (h hx)]
      change (b (a.symm p)) (Sum.inr ⟨x,hx⟩) = _
      rw [hmap]
      simp [swapBlockSlot, a]; rfl
    · rw [show σ' (e p) x = σ (e p) x from extendSpin_of_notMem hx, he₁,
        show σ' p x = σ p x from extendSpin_of_notMem hx]
  let g := fun p : (Λ' → S) × (Λ → S) => K (σ p, σ' p)
  have hg : Measurable g := hK.comp (hs.prodMk hs')
  have hg' : Measurable (fun p => K (σ' p, σ p)) := hK.comp (hs'.prodMk hs)
  have hswap := hp.lintegral_map_equiv g e
  have heq : (fun p => g (e p)) = fun p => K (σ' p, σ p) := by
    funext p
    simp only [g, he₁, he₂]
  rw [heq] at hswap
  rw [lintegral_prod _ hg.aemeasurable, lintegral_prod _ hg'.aemeasurable] at hswap
  exact hswap

end Swap

/-- Normalizer of a measurable weight against the finite product reference law. -/
def productWeightNormalizer (ν : Measure S) (w : (V → S) → ℝ≥0∞)
    (Λ : Finset V) (η : V → S) : ℝ≥0∞ :=
  ∫⁻ τ : Λ → S, w (extendSpin Λ η τ) ∂Measure.pi (fun _ => ν)

/-- The native finite-block resampling measure for a measurable density,
on any site set and with arbitrary sigma-finite reference measure. -/
def productWeightMeasure (ν : Measure S) (w : (V → S) → ℝ≥0∞)
    (Λ : Finset V) (η : V → S) : Measure (V → S) :=
  Measure.map (extendSpin Λ η) ((Measure.pi (fun _ : Λ => ν)).withDensity
    (fun τ => w (extendSpin Λ η τ) / productWeightNormalizer ν w Λ η))

theorem measurable_productWeightNormalizer (ν : Measure S) [SigmaFinite ν]
    {w : (V → S) → ℝ≥0∞} (hw : Measurable w) (Λ : Finset V) :
    Measurable[cylinderEvents (Λ : Set V)ᶜ] (productWeightNormalizer ν w Λ) :=
  @Measurable.lintegral_prod_right' (V → S) (Λ → S)
    (cylinderEvents (Λ : Set V)ᶜ) _ (Measure.pi (fun _ => ν)) _ _
    (hw.comp (measurable_extendSpin_joint Λ))

theorem productWeightMeasure_apply (ν : Measure S)
    {w : (V → S) → ℝ≥0∞} (Λ : Finset V) (η : V → S)
    {A : Set (V → S)} (hA : MeasurableSet A) :
    productWeightMeasure ν w Λ η A =
      ∫⁻ τ : Λ → S, A.indicator w (extendSpin Λ η τ) /
        productWeightNormalizer ν w Λ η ∂Measure.pi (fun _ => ν) := by
  classical
  have hs := measurable_extendSpin_right Λ η
  unfold productWeightMeasure
  rw [Measure.map_apply hs hA, withDensity_apply _ (hA.preimage hs),
    ← lintegral_indicator (hA.preimage hs)]
  congr 1
  funext τ
  by_cases h : extendSpin Λ η τ ∈ A <;> simp [h]

theorem isProbabilityMeasure_productWeightMeasure (ν : Measure S) [SigmaFinite ν]
    {w : (V → S) → ℝ≥0∞} (hw : Measurable w) (Λ : Finset V) (η : V → S)
    (hZ0 : productWeightNormalizer ν w Λ η ≠ 0)
    (hZtop : productWeightNormalizer ν w Λ η ≠ ⊤) :
    IsProbabilityMeasure (productWeightMeasure ν w Λ η) := by
  constructor
  rw [productWeightMeasure_apply ν Λ η MeasurableSet.univ, Set.indicator_univ]
  simp_rw [div_eq_mul_inv]
  have hw' : Measurable (fun τ : Λ → S => w (extendSpin Λ η τ)) :=
    hw.comp (measurable_extendSpin_right Λ η)
  rw [lintegral_mul_const _ hw']
  exact ENNReal.mul_inv_cancel hZ0 hZtop

theorem measurable_exterior_productWeightMeasure_apply (ν : Measure S) [SigmaFinite ν]
    {w : (V → S) → ℝ≥0∞} (hw : Measurable w) (Λ : Finset V)
    {A : Set (V → S)} (hA : MeasurableSet A) :
    Measurable[cylinderEvents (Λ : Set V)ᶜ] fun η => productWeightMeasure ν w Λ η A := by
  simp_rw [productWeightMeasure_apply ν Λ _ hA]
  have hz := measurable_productWeightNormalizer ν hw Λ
  have hf : @Measurable ((V → S) × (Λ → S)) ℝ≥0∞
      (.prod (cylinderEvents (Λ : Set V)ᶜ) MeasurableSpace.pi) _
      (fun p => A.indicator w (extendSpin Λ p.1 p.2) / productWeightNormalizer ν w Λ p.1) :=
    ((hw.indicator hA).comp (measurable_extendSpin_joint Λ)).div (hz.comp measurable_fst)
  exact @Measurable.lintegral_prod_right' (V → S) (Λ → S)
    (cylinderEvents (Λ : Set V)ᶜ) _ (Measure.pi (fun _ => ν)) _ _ hf

theorem lintegral_productWeightMeasure (ν : Measure S) [SigmaFinite ν]
    {w : (V → S) → ℝ≥0∞} (hw : Measurable w) (Λ : Finset V) (η : V → S)
    {f : (V → S) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ σ, f σ ∂productWeightMeasure ν w Λ η) =
      ∫⁻ τ : Λ → S, (w (extendSpin Λ η τ) / productWeightNormalizer ν w Λ η) *
        f (extendSpin Λ η τ) ∂Measure.pi (fun _ => ν) := by
  have hs := measurable_extendSpin_right Λ η
  unfold productWeightMeasure
  have hd : Measurable (fun τ : Λ → S => w (extendSpin Λ η τ) /
      productWeightNormalizer ν w Λ η) := (hw.comp hs).div_const _
  have hfs : Measurable (fun τ : Λ → S => f (extendSpin Λ η τ)) := hf.comp hs
  rw [lintegral_map hf hs, lintegral_withDensity_eq_lintegral_mul _ hd hfs]
  rfl

/-- The integral form of Georgii's weight consistency criterion (Definition
1.23, Definition 1.31 and Remark 1.32, 2nd ed.). There is no finiteness or
topological assumption on the spin space, nor finiteness assumption on the
site set. Only the updated blocks are finite. For weights with zero values,
the usual optional convention is `w ∅ = 1`; the finite nonzero
normalizer already ensures the empty-block kernel is the identity. The
criterion extends the nonempty-block, finite-valued weights of the source
to extended nonnegative weights with finite nonzero normalizers. -/
theorem isSpecification_productWeightMeasure (ν : Measure S) [SigmaFinite ν]
    {w : Finset V → (V → S) → ℝ≥0∞}
    (hm : ∀ Λ, Measurable (w Λ))
    (hZ0 : ∀ Λ σ, productWeightNormalizer ν (w Λ) Λ σ ≠ 0)
    (hZtop : ∀ Λ σ, productWeightNormalizer ν (w Λ) Λ σ ≠ ⊤)
    (hw : ∀ {Λ Λ' : Finset V}, Λ ⊆ Λ' → ∀ (σ : V → S) (ρ : Λ → S),
      w Λ' (extendSpin Λ σ ρ) * w Λ σ = w Λ' σ * w Λ (extendSpin Λ σ ρ)) :
    IsSpecification (fun Λ => productWeightMeasure ν (w Λ) Λ) := by
  classical
  refine ⟨fun Λ η => isProbabilityMeasure_productWeightMeasure ν (hm Λ) Λ η
    (hZ0 Λ η) (hZtop Λ η), fun Λ A hA =>
      measurable_exterior_productWeightMeasure_apply ν (hm Λ) Λ hA, ?_, ?_⟩
  · intro Λ η A B hA hB
    have hB' := cylinderEvents_le_pi _ hB
    have hmem (τ : Λ → S) : extendSpin Λ η τ ∈ B ↔ η ∈ B :=
      (dependsOn_of_measurableSet_cylinderEvents hB fun x hx =>
        extendSpin_of_notMem (by simpa using hx)).to_iff
    rw [productWeightMeasure_apply ν Λ η (hA.inter hB')]
    by_cases hη : η ∈ B
    · rw [Set.indicator_of_mem hη, productWeightMeasure_apply ν Λ η hA]
      simp only [Set.indicator_apply, Set.mem_inter_iff, hmem, hη, and_true]
    · simp only [Set.indicator_apply, Set.mem_inter_iff, hmem, hη, and_false, ite_false]
      simp [div_eq_mul_inv]
  · intro Λ Λ' h η A hA
    let Z := productWeightNormalizer ν (w Λ) Λ
    let Z' := productWeightNormalizer ν (w Λ') Λ' η
    have hZeq (σ : V → S) (ρ : Λ → S) : Z (extendSpin Λ σ ρ) = Z σ := by
      simp only [Z, productWeightNormalizer, extendSpin_extendSpin]
    have hmA : Measurable (fun σ => productWeightMeasure ν (w Λ) Λ σ A) :=
      (measurable_exterior_productWeightMeasure_apply ν (hm Λ) Λ hA).mono
        cylinderEvents_le_pi le_rfl
    rw [lintegral_productWeightMeasure ν (hm Λ') Λ' η hmA]
    let K : (V → S) × (V → S) → ℝ≥0∞ := fun p =>
      (w Λ' p.1 / Z') * (A.indicator (w Λ) p.2 / Z p.1)
    have hZm : Measurable Z := (measurable_productWeightNormalizer ν (hm Λ) Λ).mono
      cylinderEvents_le_pi le_rfl
    have hK : Measurable K :=
      (((hm Λ').comp measurable_fst).div_const Z').mul
        (((hm Λ).indicator hA).comp measurable_snd |>.div (hZm.comp measurable_fst))
    have hswap := lintegral_extendSpin_swap ν h η hK
    have he₁ : (∫⁻ τ : Λ' → S, w Λ' (extendSpin Λ' η τ) / Z' *
        productWeightMeasure ν (w Λ) Λ (extendSpin Λ' η τ) A
          ∂Measure.pi (fun _ => ν)) =
        ∫⁻ τ : Λ' → S, ∫⁻ ρ : Λ → S,
          K (extendSpin Λ' η τ, extendSpin Λ (extendSpin Λ' η τ) ρ)
            ∂Measure.pi (fun _ => ν) ∂Measure.pi (fun _ => ν) := by
      apply lintegral_congr
      intro τ
      rw [productWeightMeasure_apply ν Λ _ hA]
      have hf : Measurable (fun ρ : Λ → S => A.indicator (w Λ)
          (extendSpin Λ (extendSpin Λ' η τ) ρ) / Z (extendSpin Λ' η τ)) :=
        (((hm Λ).indicator hA).comp (measurable_extendSpin_right Λ _)).div_const _
      change _ * (∫⁻ ρ : Λ → S, A.indicator (w Λ)
          (extendSpin Λ (extendSpin Λ' η τ) ρ) / Z (extendSpin Λ' η τ)
          ∂Measure.pi (fun _ => ν)) = _
      rw [← lintegral_const_mul _ hf]
    have he₂ (σ : V → S) (ρ : Λ → S) :
        K (extendSpin Λ σ ρ, σ) = (A.indicator (w Λ') σ / Z') *
          (w Λ (extendSpin Λ σ ρ) / Z σ) := by
      dsimp only [K]
      rw [hZeq]
      by_cases hσ : σ ∈ A
      · rw [Set.indicator_of_mem hσ, Set.indicator_of_mem hσ]
        simp only [div_eq_mul_inv]
        calc
          _ = (w Λ' (extendSpin Λ σ ρ) * w Λ σ) * (Z'⁻¹ * (Z σ)⁻¹) := by ac_rfl
          _ = (w Λ' σ * w Λ (extendSpin Λ σ ρ)) * (Z'⁻¹ * (Z σ)⁻¹) := by rw [hw h]
          _ = _ := by ac_rfl
      · simp [Set.indicator_of_notMem hσ]
    have he₃ (σ : V → S) : (∫⁻ ρ : Λ → S, w Λ (extendSpin Λ σ ρ) / Z σ
        ∂Measure.pi (fun _ => ν)) = 1 := by
      simp_rw [div_eq_mul_inv]
      have hw' : Measurable (fun ρ : Λ → S => w Λ (extendSpin Λ σ ρ)) :=
        (hm Λ).comp (measurable_extendSpin_right Λ σ)
      rw [lintegral_mul_const _ hw']
      exact ENNReal.mul_inv_cancel (hZ0 Λ σ) (hZtop Λ σ)
    change (∫⁻ τ : Λ' → S, w Λ' (extendSpin Λ' η τ) / Z' *
      productWeightMeasure ν (w Λ) Λ (extendSpin Λ' η τ) A
        ∂Measure.pi (fun _ => ν)) = _
    rw [he₁, hswap, productWeightMeasure_apply ν Λ' η hA]
    apply lintegral_congr
    intro τ
    simp_rw [he₂]
    have hf : Measurable (fun ρ : Λ → S =>
        w Λ (extendSpin Λ (extendSpin Λ' η τ) ρ) / Z (extendSpin Λ' η τ)) :=
      ((hm Λ).comp (measurable_extendSpin_right Λ _)).div_const _
    rw [lintegral_const_mul _ hf, he₃, mul_one]

/-- The previous finite-spin law is exactly the product-reference construction
for counting measure, on the discrete measurable finite spin space. -/
theorem weightMeasure_eq_productWeightMeasure_count [Fintype S] [MeasurableSingletonClass S]
    {w : (V → S) → ℝ} (hw : ∀ σ, 0 < w σ) (Λ : Finset V) (η : V → S) :
    weightMeasure w Λ η =
      productWeightMeasure (Measure.count : Measure S) (fun σ => ENNReal.ofReal (w σ)) Λ η := by
  classical
  have hcount : Measure.pi (fun _ : Λ => (Measure.count : Measure S)) =
      (Measure.count : Measure (Λ → S)) := by
    apply Measure.ext_of_singleton
    intro τ
    simp
  have hZ : productWeightNormalizer (Measure.count : Measure S)
      (fun σ => ENNReal.ofReal (w σ)) Λ η =
      ENNReal.ofReal (∑ τ : Λ → S, w (extendSpin Λ η τ)) := by
    unfold productWeightNormalizer
    rw [hcount, lintegral_count, tsum_fintype, ENNReal.ofReal_sum_of_nonneg]
    exact fun τ _ => (hw _).le
  apply Measure.ext
  intro A hA
  rw [productWeightMeasure_apply (Measure.count : Measure S) Λ η hA, hZ, hcount,
    lintegral_count, tsum_fintype]
  unfold weightMeasure
  rw [Measure.finsetSum_apply]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Measure.smul_apply, Measure.dirac_apply' _ hA, smul_eq_mul]
  by_cases h : extendSpin Λ η τ ∈ A
  · simp [h, ENNReal.ofReal_div_of_pos (sum_weight_pos hw Λ η)]
  · simp [h, div_eq_mul_inv]

end TruthMines.Core.Probability.StatMech
