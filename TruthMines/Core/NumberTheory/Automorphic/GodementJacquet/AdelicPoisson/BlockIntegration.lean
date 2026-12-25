-- SPDX-License-Identifier: Apache-2.0
-- Adapted in part from Arith.Thesis.Integration (openai/math commit 0a7d702b).
module

public import TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson.ArchCoordinates
public import TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson.RestrictedProduct
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # Integration with one joint archimedean factor

The finite blocks are measured by the existing arithmetic projectivity. Keeping
the entire archimedean factor together allows arbitrary Schwartz dependence
between different real and complex embeddings.
-/

@[expose] public section

open Filter MeasureTheory MeasureTheory.Measure NumberField Set
open TruthMines.Core.NumberTheory.Arith
open scoped Classical ENNReal RestrictedProduct Topology

namespace TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson

noncomputable section

variable {I K : Type*} [Fintype I] [Field K] [NumberField K]

private def finiteIn (S : Finset (Place K)) : Finset (FinPlace K) :=
  S.filterMap (fun
    | .inf _ => none
    | .fin w => some w) (by
      intro a a' b h h'
      cases a <;> cases a' <;> simp_all)

omit [NumberField K] in
@[simp] private lemma mem_finiteIn (S : Finset (Place K)) (w : FinPlace K) :
    w ∈ finiteIn S ↔ Place.fin w ∈ S := by
  rw [finiteIn, Finset.mem_filterMap]
  constructor
  · rintro ⟨v,hv,he⟩
    cases v <;> simp_all
  · intro h
    exact ⟨.fin w, h, rfl⟩

private def splitIndex (S : Finset (Place K)) (hS : ∀ w, Place.inf w ∈ S) :
    InfinitePlace K ⊕ ↥(finiteIn S) ≃ ↥S :=
  Equiv.ofBijective (Sum.elim (fun w => ⟨Place.inf w,hS w⟩)
    (fun w => ⟨Place.fin w,(mem_finiteIn S w).mp w.property⟩)) (by
    constructor
    · intro p q h
      have he := congrArg Subtype.val h
      rcases p with p | p <;> rcases q with q | q
      · exact congrArg Sum.inl (Place.inf.inj he)
      · change Place.inf p = Place.fin q.val at he
        cases he
      · change Place.fin p.val = Place.inf q at he
        cases he
      · exact congrArg Sum.inr (Subtype.ext (Place.fin.inj he))
    · rintro ⟨v,hv⟩
      cases v with
      | inf w => exact ⟨Sum.inl w, rfl⟩
      | fin w => exact ⟨Sum.inr ⟨w,(mem_finiteIn S w).mpr hv⟩, rfl⟩)

private abbrev Block (S : Finset (Place K)) := (v : S) → I → (v : Place K).Completion

private def splitBlock (S : Finset (Place K)) (hS : ∀ w, Place.inf w ∈ S) (x : Block (I := I) S) :
    ArchVector I K × ((w : finiteIn S) → I → (Place.fin (w : FinPlace K)).Completion) :=
  (fun w => x (splitIndex S hS (Sum.inl w)), fun w => x (splitIndex S hS (Sum.inr w)))

private theorem splitBlock_preserving (S : Finset (Place K)) (hS : ∀ w, Place.inf w ∈ S) :
    MeasurePreserving (splitBlock S hS)
      (Measure.pi fun v : S => localVectorMeasure I K (v : Place K))
      ((archVectorMeasure I K).prod
        (Measure.pi fun w : finiteIn S => localVectorMeasure I K (Place.fin (w : FinPlace K)))) := by
  let e := splitIndex S hS
  let ν (v : S) := localVectorMeasure I K (v : Place K)
  have h₁ := (measurePreserving_piCongrLeft ν e).symm
  have h₂ := measurePreserving_sumPiEquivProdPi (fun v => ν (e v))
  exact h₂.comp h₁

/-- Place tensor with a single, possibly nonseparable archimedean factor. -/
def restrictedTensor (A : ArchVector I K → ℂ)
    (f : (w : FinPlace K) → (I → (Place.fin w).Completion) → ℂ)
    (x : RestrictedVec I K) : ℂ :=
  A (fun w => x (Place.inf w)) * ∏ᶠ w : FinPlace K, f w (x (Place.fin w))

theorem restrictedTensor_continuous (A : ArchVector I K → ℂ)
    (f : (w : FinPlace K) → (I → (Place.fin w).Completion) → ℂ)
    (hA : Continuous A) (hf : ∀ w, Continuous (f w))
    (hunit : ∀ᶠ w in cofinite, ∀ x ∈ (integerVec I K (Place.fin w) : Set _), f w x = 1) :
    Continuous (restrictedTensor A f) := by
  let g (v : Place K) : (I → v.Completion) → ℂ :=
    match v with | .inf _ => fun _ => 1 | .fin w => f w
  have hg : ∀ v, Continuous (g v) := by intro v; cases v; exact continuous_const; exact hf _
  have hbase : ∀ᶠ v : Place K in cofinite, ∀ x ∈ (integerVec I K v : Set _), g v x = 1 :=
    Place.eventually_iff_fin.mpr hunit
  have ht := RProd.continuous_tensor (integerVec_isOpen I K) g hg hbase
  have hh (x : RestrictedVec I K) : (∏ᶠ v : Place K, g v (x v)) =
      ∏ᶠ w : FinPlace K, f w (x (Place.fin w)) := by
    have hfin : Function.HasFiniteMulSupport (fun v : Place K => g v (x v)) :=
      x.2.mp (hbase.mono fun v h hx => h _ hx)
    rw [Place.finprod_split hfin]
    simp [g]
  have h' : Continuous (fun x : RestrictedVec I K => ∏ᶠ w, f w (x (Place.fin w))) := by
    simpa only [hh] using ht
  change Continuous (fun x : RestrictedVec I K => A (fun w => x (Place.inf w)) *
    ∏ᶠ w, f w (x (Place.fin w)))
  exact (hA.comp (continuous_pi fun w => RestrictedProduct.continuous_eval (Place.inf w))).mul h'

/-- The exact Euler integration formula, allowing a general joint archimedean factor.
The finite local total and absolute integrals are one off a finite exceptional set. -/
theorem restrictedTensor_integral {μ : Measure (RestrictedVec I K)}
    (hμ : RProd.Projective μ (localVectorMeasure I K))
    (A : ArchVector I K → ℂ)
    (f : (w : FinPlace K) → (I → (Place.fin w).Completion) → ℂ)
    (hA : Integrable A (archVectorMeasure I K))
    (hf : ∀ w, Integrable (f w) (localVectorMeasure I K (Place.fin w)))
    (hunit : ∀ᶠ w in cofinite,
      (∀ x ∈ (integerVec I K (Place.fin w) : Set _), f w x = 1) ∧
      (∫ x, f w x ∂(localVectorMeasure I K (Place.fin w))) = 1 ∧
      (∫ x, ‖f w x‖ ∂(localVectorMeasure I K (Place.fin w))) = 1) :
    Integrable (restrictedTensor A f) μ ∧
      (∫ x, restrictedTensor A f x ∂μ) =
        (∫ x, A x ∂(archVectorMeasure I K)) *
        ∏ᶠ w : FinPlace K, ∫ y, f w y ∂(localVectorMeasure I K (Place.fin w)) := by
  let F := restrictedTensor A f
  let realM := archVectorMeasure I K
  let _ : SigmaFinite realM := inferInstanceAs (SigmaFinite (archVectorMeasure I K))
  let u (w : FinPlace K) : ℂ := ∫ x, f w x ∂(localVectorMeasure I K (Place.fin w))
  let v (w : FinPlace K) : ℝ := ∫ x, ‖f w x‖ ∂(localVectorMeasure I K (Place.fin w))
  let good (w : FinPlace K) : Prop :=
    (∀ x ∈ (integerVec I K (Place.fin w) : Set _), f w x = 1) ∧ u w = 1 ∧ v w = 1
  have hgood : ∀ᶠ x : Place K in cofinite, match x with | .inf _ => True | .fin w => good w :=
    Place.eventually_iff_fin.mpr hunit
  have hall : ∀ᶠ S : Finset (Place K) in atTop, ∀ w : InfinitePlace K, Place.inf w ∈ S := by
    classical
    let P : Finset (Place K) := Finset.univ.image Place.inf
    exact (eventually_ge_atTop P).mono fun S hS w => hS (Finset.mem_image_of_mem _ (Finset.mem_univ w))
  have he : ∀ᶠ S : Finset (Place K) in atTop,
      IntegrableOn F (RProd.slice S) μ ∧
      (∫ x in RProd.slice S, F x ∂μ) = (∫ x, A x ∂realM) * ∏ᶠ w, u w ∧
      (∫ x in RProd.slice S, ‖F x‖ ∂μ) = (∫ x, ‖A x‖ ∂realM) * ∏ᶠ w, v w := by
    filter_upwards [hμ.eventually, RProd.eventually_outside hgood, hall] with S hS hg hi
    have hG (w : FinPlace K) (hw : w ∉ finiteIn S) : good w :=
      hg (Place.fin w) (mt (mem_finiteIn S w).mpr hw)
    let m := Measure.pi (fun w : finiteIn S => localVectorMeasure I K (Place.fin (w : FinPlace K)))
    let _ : SigmaFinite m := inferInstanceAs (SigmaFinite
      (Measure.pi (fun w : finiteIn S => localVectorMeasure I K (Place.fin (w : FinPlace K)))))
    let g (x : (w : finiteIn S) → I → (Place.fin (w : FinPlace K)).Completion) :=
      ∏ w : finiteIn S, f w (x w)
    let b (x : RestrictedVec I K) := splitBlock (I := I) S hi (fun v : S => x (v : Place K))
    have hb : MeasurePreserving b (μ.restrict (RProd.slice S)) (realM.prod m) :=
      (splitBlock_preserving (I := I) S hi).comp hS
    have hGintegrable : Integrable g m :=
      Integrable.fintype_prod_dep fun w : finiteIn S => hf w
    have hp : Integrable (fun y : ArchVector I K × _ => A y.1 * g y.2) (realM.prod m) :=
      hA.mul_prod hGintegrable
    have eq : F =ᵐ[μ.restrict (RProd.slice S)] fun x => A (b x).1 * g (b x).2 := by
      filter_upwards [ae_restrict_mem (hμ.slice S)] with x hx
      change A _ * (∏ᶠ w, f w (x (Place.fin w))) = A _ * ∏ w : finiteIn S, f w (x (Place.fin w))
      congr 1
      rw [finprod_eq_prod_of_mulSupport_subset _ (s := finiteIn S)]
      · exact ((finiteIn S).prod_attach _).symm
      · intro w hw
        by_contra hn
        exact hw ((hG w hn).1 _ (hx _ (mt (mem_finiteIn S w).mpr hn)))
    refine ⟨((hb.integrable_comp hp.1).mpr hp).congr eq.symm, ?_, ?_⟩
    · rw [integral_congr_ae eq, ← integral_map (f := fun y : ArchVector I K × _ => A y.1 * g y.2)
          hb.measurable.aemeasurable (hb.map_eq.symm ▸ hp.1), hb.map_eq,
          integral_prod_mul (μ := realM) (ν := m) A g]
      congr 1
      rw [show (∫ x, g x ∂m) = ∏ w : finiteIn S, u w by exact integral_fintype_prod_eq_prod _,
        finprod_eq_prod_of_mulSupport_subset _ (s := finiteIn S)]
      · exact (finiteIn S).prod_attach _
      · exact fun w hw => by_contra fun hn => hw (hG w hn).2.1
    · have en : (fun x => ‖F x‖) =ᵐ[μ.restrict (RProd.slice S)]
          (fun x => ‖A (b x).1‖ * ‖g (b x).2‖) := eq.mono fun x hx => by
        change F x = A (b x).1 * g (b x).2 at hx
        change ‖F x‖ = _
        rw [hx, norm_mul]
      have hp' : Integrable (fun x : ArchVector I K × _ => ‖A x.1‖ * ‖g x.2‖) (realM.prod m) :=
        hA.norm.mul_prod hGintegrable.norm
      rw [integral_congr_ae en, ← integral_map (f := fun y : ArchVector I K × _ => ‖A y.1‖ * ‖g y.2‖)
        hb.measurable.aemeasurable (hb.map_eq.symm ▸ hp'.1), hb.map_eq,
        integral_prod_mul (μ := realM) (ν := m) (fun x => ‖A x‖) (fun x => ‖g x‖)]
      congr 1
      rw [show (∫ x, ‖g x‖ ∂m) = ∏ w : finiteIn S, v w by
            simp only [g, norm_prod, m]
            exact integral_fintype_prod_eq_prod (fun (w : finiteIn S)
              (x : I → (Place.fin (w : FinPlace K)).Completion) => ‖f w x‖),
        finprod_eq_prod_of_mulSupport_subset _ (s := finiteIn S)]
      · exact (finiteIn S).prod_attach _
      · exact fun w hw => by_contra fun hn => hw (hG w hn).2.2
  have hc : AECover μ atTop RProd.slice :=
    ⟨.of_forall fun x => RProd.eventually_outside x.2, hμ.slice⟩
  have hfi : Integrable F μ := by
    refine hc.integrable_of_integral_norm_tendsto ((∫ x, ‖A x‖ ∂realM) * ∏ᶠ w, v w) (fun S => ?_) ?_
    · obtain ⟨T,hT,hST⟩ := (he.and (eventually_ge_atTop S)).exists
      exact hT.1.mono_set fun _ hx i hi => hx i (mt (@hST i) hi)
    · exact tendsto_const_nhds.congr' (he.mono fun S h => h.2.2.symm)
  exact ⟨hfi, tendsto_nhds_unique (hc.integral_tendsto_of_countably_generated hfi)
    (tendsto_const_nhds.congr' (he.mono fun S h => h.2.1.symm))⟩

end

end TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson

end
