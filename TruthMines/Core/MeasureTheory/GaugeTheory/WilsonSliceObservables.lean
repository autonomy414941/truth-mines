module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPhysicalTransfer
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.ContinuousL2Multiplication
import Mathlib.Data.List.OfFn

/-!
# Time-ordered spatial observables for the finite Wilson transfer

Gauge-invariant continuous functions of one spatial slice multiply the
physical Haar-L² states. Their products with the physical transfer give
the finite periodic time-ordered path integrals.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory InnerProductSpace
open TruthMines.Core.OperatorTheory.OsterwalderSchrader (continuousL2Multiplier continuousL2Multiplier_ae
  continuousL2Multiplier_toLp)
open scoped BigOperators InnerProductSpace ENNReal

namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer

noncomputable section

variable {S : Fin 3 → ℕ} [∀ j, NeZero (S j)] {N : ℕ}

private theorem continuousL2Multiplier_commutes_gauge (F : C(SliceSpace S N, ℂ))
    (hF : ∀ g U, F (sliceGauge g U) = F U) (g : SliceGaugeGroup (S := S) (N := N))
    (f : WilsonLinkL2 N (SliceLink S)) :
    gaugePullLp g (continuousL2Multiplier (sunProductHaar N (SliceLink S)) F f) = continuousL2Multiplier (sunProductHaar N (SliceLink S)) F (gaugePullLp g f) := by
  have h1 := gaugePullLp_apply_ae g (continuousL2Multiplier (sunProductHaar N (SliceLink S)) F f)
  have h2 := (measurePreserving_sliceGauge g).quasiMeasurePreserving.ae_eq_comp
    (continuousL2Multiplier_ae (sunProductHaar N (SliceLink S)) F f)
  have h3 := continuousL2Multiplier_ae (sunProductHaar N (SliceLink S)) F (gaugePullLp g f)
  have h4 := gaugePullLp_apply_ae g f
  apply Lp.ext
  refine (h1.trans h2).trans ?_
  filter_upwards [h3, h4] with U hu hv
  change (gaugePullLp g f : SliceSpace S N → ℂ) U = f (sliceGauge g U) at hv
  simp only [Function.comp_apply, hu, hv, hF]

/-- Gauge-invariant continuous spatial observables multiply physical states.
The bounded operator is the restriction of the actual Haar-L² multiplier. -/
@[no_expose] def physicalSliceMultiplier (F : C(SliceSpace S N, ℂ))
    (hF : ∀ g U, F (sliceGauge g U) = F U) :
    gaugeFixed (S := S) (N := N) →L[ℂ] gaugeFixed (S := S) (N := N) := by
  let V := gaugeFixed (S := S) (N := N)
  exact ((continuousL2Multiplier (sunProductHaar N (SliceLink S)) F).comp V.subtypeL).codRestrict V fun f =>
    (mem_gaugeFixed).2 fun g => by
      change gaugePullLp g (continuousL2Multiplier (sunProductHaar N (SliceLink S)) F f.1) = continuousL2Multiplier (sunProductHaar N (SliceLink S)) F f.1
      rw [continuousL2Multiplier_commutes_gauge F hF, (mem_gaugeFixed.1 f.2) g]

theorem physicalSliceMultiplier_apply_ae (F : C(SliceSpace S N, ℂ))
    (hF : ∀ g U, F (sliceGauge g U) = F U) (f : gaugeFixed (S := S) (N := N)) :
    ((physicalSliceMultiplier F hF f).1 : SliceSpace S N → ℂ) =ᵐ[sunProductHaar N (SliceLink S)]
      fun U => F U * f.1 U :=
  continuousL2Multiplier_ae (sunProductHaar N (SliceLink S)) F f.1

theorem physicalSliceMultiplier_toLp (F q : C(SliceSpace S N, ℂ))
    (hF : ∀ g U, F (sliceGauge g U) = F U) (f : gaugeFixed (S := S) (N := N))
    (hf : f.1 = sliceToLp q) :
    (physicalSliceMultiplier F hF f).1 = sliceToLp (F * q) := by
  change continuousL2Multiplier (sunProductHaar N (SliceLink S)) F f.1 = sliceToLp (F * q)
  rw [hf]
  exact continuousL2Multiplier_toLp (sunProductHaar N (SliceLink S)) F q

/-- Increasing-index operator word `M₀ T M₁ T ⋯ M_{r-1} T` for
the oriented kernel acting from its input to its output. The rightmost
factor acts first. The reverse, source-oriented word is defined below. -/
def spatialWilsonOrderedTransfer {r : ℕ} [NeZero r] (β : ℝ)
    (F : ZMod r → C(SliceSpace S N, ℂ))
    (hF : ∀ t g U, F t (sliceGauge g U) = F t U) :
    gaugeFixed (S := S) (N := N) →L[ℂ] gaugeFixed (S := S) (N := N) :=
  (List.ofFn fun t : Fin r =>
    physicalSliceMultiplier (F (ZMod.finEquiv r t)) (hF (ZMod.finEquiv r t)) *
      spatialPhysicalWilsonTransfer β).prod

theorem starSliceObservable_gauge (F : C(SliceSpace S N, ℂ))
    (hF : ∀ g U, F (sliceGauge g U) = F U) (g : SliceGaugeGroup (S := S) (N := N))
    (U : SliceSpace S N) : (star F) (sliceGauge g U) = (star F) U := by
  simp only [ContinuousMap.star_apply, hF]

theorem physicalSliceMultiplier_adjoint (F : C(SliceSpace S N, ℂ))
    (hF : ∀ g U, F (sliceGauge g U) = F U) :
    star (physicalSliceMultiplier F hF) =
      physicalSliceMultiplier (star F) (starSliceObservable_gauge F hF) := by
  rw [ContinuousLinearMap.star_eq_adjoint, eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro f q
  let G := gaugeFixed (S := S) (N := N)
  simp only [G.coe_inner, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [physicalSliceMultiplier_apply_ae F hF q,
    physicalSliceMultiplier_apply_ae (star F) (starSliceObservable_gauge F hF) f]
    with U hq hf
  rw [hq, hf]
  simp only [RCLike.inner_apply, ContinuousMap.star_apply, map_mul, starRingEnd_apply, star_star]
  ring

/-- Source-oriented word `T M_{r-1} ⋯ T M₀`. The rightmost factor acts
first, so the observable at time zero acts before the first transfer. -/
def spatialWilsonSourceOrderedTransfer {r : ℕ} [NeZero r] (β : ℝ)
    (F : ZMod r → C(SliceSpace S N, ℂ))
    (hF : ∀ t g U, F t (sliceGauge g U) = F t U) :
    gaugeFixed (S := S) (N := N) →L[ℂ] gaugeFixed (S := S) (N := N) :=
  (List.ofFn fun t : Fin r => spatialPhysicalWilsonTransfer β *
    physicalSliceMultiplier (F (ZMod.finEquiv r t)) (hF (ZMod.finEquiv r t))).reverse.prod

private theorem star_operators_prod {R : Type*} [Monoid R] [StarMul R] (l : List R) :
    star l.prod = (l.reverse.map star).prod := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.reverse_cons, List.map_append, star_mul, ih]

/-- Reversing the factor order requires the adjoint of the conjugated
insertions, not a cyclic permutation of the factors. -/
theorem spatialWilsonSourceOrderedTransfer_eq_star {r : ℕ} [NeZero r]
    {β : ℝ} (hβ : 0 ≤ β) (F : ZMod r → C(SliceSpace S N, ℂ))
    (hF : ∀ t g U, F t (sliceGauge g U) = F t U) :
    spatialWilsonSourceOrderedTransfer β F hF =
      star (spatialWilsonOrderedTransfer β (fun t => star (F t))
        (fun t => starSliceObservable_gauge (F t) (hF t))) := by
  have hT : star (spatialPhysicalWilsonTransfer (S := S) (N := N) β) =
      spatialPhysicalWilsonTransfer β :=
    (spatialPhysicalWilsonTransfer_positive hβ).isSelfAdjoint
  let G := gaugeFixed (S := S) (N := N)
  let A : Fin r → (G →L[ℂ] G) := fun i =>
    physicalSliceMultiplier (star (F (ZMod.finEquiv r i)))
      (starSliceObservable_gauge _ (hF _)) * spatialPhysicalWilsonTransfer β
  let B : Fin r → (G →L[ℂ] G) := fun i => spatialPhysicalWilsonTransfer β *
    physicalSliceMultiplier (F (ZMod.finEquiv r i)) (hF _)
  change (List.ofFn B).reverse.prod = star (List.ofFn A).prod
  have hAB (i : Fin r) : star (A i) = B i := by
    let t := ZMod.finEquiv r i
    let M : G →L[ℂ] G :=
      physicalSliceMultiplier (star (F t)) (starSliceObservable_gauge (F t) (hF t))
    let T : G →L[ℂ] G := spatialPhysicalWilsonTransfer β
    have hM : star M = physicalSliceMultiplier (F t) (hF t) := by
      simpa only [M, star_star] using
        (physicalSliceMultiplier_adjoint (star (F t)) (starSliceObservable_gauge (F t) (hF t)))
    change star (M * T) = T * physicalSliceMultiplier (F t) (hF t)
    exact (star_mul M T).trans (congrArg₂ (· * ·) hT hM)
  calc
    _ = ((List.ofFn A).reverse.map star).prod := by
      rw [List.map_reverse, List.map_ofFn]
      exact congrArg (fun q : Fin r → (G →L[ℂ] G) => (List.ofFn q).reverse.prod)
        (funext fun i => (hAB i).symm)
    _ = _ := (star_operators_prod (List.ofFn A)).symm

private theorem orderedProduct_toLp {n : ℕ}
    (O : Fin n → (gaugeFixed (S := S) (N := N) →L[ℂ] gaugeFixed (S := S) (N := N)))
    (A : Fin n → C(SliceSpace S N, ℂ) → C(SliceSpace S N, ℂ))
    (hO : ∀ i f q, f.1 = sliceToLp q → (O i f).1 = sliceToLp (A i q))
    (f : gaugeFixed (S := S) (N := N)) (q : C(SliceSpace S N, ℂ))
    (hf : f.1 = sliceToLp q) :
    ((List.ofFn O).prod f).1 = sliceToLp ((List.ofFn A).foldr (fun C g => C g) q) := by
  induction n generalizing f q with
  | zero => simpa only [List.ofFn_zero, List.prod_nil, one_apply_eq_self, List.foldr_nil] using hf
  | succ n ih =>
    simp only [List.ofFn_succ, List.prod_cons, mul_apply_eq_comp,
      List.foldr_cons]
    exact hO 0 _ _ (ih (fun i => O i.succ) (fun i => A i.succ) (fun i => hO i.succ) f q hf)

set_option maxHeartbeats 1500000 in
/-- Insert arbitrary continuous gauge-invariant spatial observables into
the physical Hilbert trace and the same closed periodic Wilson path.
There is one observable at every slice; unused slices take the unit. -/
theorem spatialWilsonOrderedTransfer_hasSum_periodicKernel {β : ℝ} (hβ : 0 ≤ β)
    (n : ℕ) (F : ZMod (n + 1) → C(SliceSpace S N, ℂ))
    (hF : ∀ t g U, F t (sliceGauge g U) = F t U)
    {J : Type*} (e : HilbertBasis J ℂ (gaugeFixed (S := S) (N := N))) :
    HasSum (fun j => ⟪e j, spatialWilsonOrderedTransfer β F hF (e j)⟫_ℂ)
      (∫ V : ZMod (n + 1) → SliceSpace S N, ∏ t : ZMod (n + 1),
        F t (V t) *
          (∫ W : SliceGaugeGroup (S := S) (N := N),
            (slabWilsonWeight β (V t) (V (t + 1)) W : ℂ) ∂(vertexHaar S N))
        ∂(Measure.pi fun _ : ZMod (n + 1) => sunProductHaar N (SliceLink S))) := by
  obtain ⟨I, a, φ, v, K, ha, hm, hK, hT, hv, hSlab⟩ :=
    spatialPhysicalWilsonTransfer_squareExpansion (S := S) (N := N) hβ
  let X := SliceSpace S N
  let μ := sunProductHaar N (SliceLink S)
  let G := gaugeFixed (S := S) (N := N)
  let T : G →L[ℂ] G := spatialPhysicalWilsonTransfer β
  let r := ZMod.finEquiv (n + 1)
  let tlast := r (Fin.last n)
  let O : Fin n → (G →L[ℂ] G) := fun i =>
    physicalSliceMultiplier (F (r i.castSucc)) (hF _) * T
  let B : G →L[ℂ] G := (List.ofFn O).prod * physicalSliceMultiplier (F tlast) (hF _)
  let A₀ (q : C(X, ℂ)) : C(X, ℂ) :=
    gaussContinuous (wilsonTransferContinuous β (sliceWeight β) (sliceToLp q))
  let A : Fin n → C(X, ℂ) → C(X, ℂ) := fun i q => F (r i.castSucc) * A₀ q
  let K₁ (t : ZMod (n + 1)) : C(X × X, ℂ) :=
    (F t).comp ⟨Prod.fst, continuous_fst⟩ * K
  have hA₀ (q : C(X, ℂ)) (u : X) : A₀ q u = ∫ x, K (u, x) * q x ∂μ := by
    change gaussContinuous (wilsonTransferContinuous β (sliceWeight β) (sliceToLp q)) u = _
    rw [gaussContinuous_wilsonTransfer_integral hβ]
    apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) μ (𝕜 := ℂ) q] with x hx
    rw [hSlab, hx]
  have hA (i : Fin n) (q : C(X, ℂ)) (u : X) :
      A i q u = ∫ x, K₁ (r i.castSucc) (u, x) * q x ∂μ := by
    change (F (r i.castSucc) * A₀ q) u = _
    rw [ContinuousMap.mul_apply, hA₀, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [K₁, ContinuousMap.mul_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk, mul_assoc]
  have hO (i : Fin n) (f : G) (q : C(X, ℂ)) (hf : f.1 = sliceToLp q) :
      (O i f).1 = sliceToLp (A i q) := by
    change (physicalSliceMultiplier (F (r i.castSucc)) (hF _) (T f)).1 = _
    exact physicalSliceMultiplier_toLp _ (A₀ q) _ _ (coe_spatialPhysicalWilsonTransfer_toLp β q f hf)
  have hB (i : I) :
      (B (v i)).1 = sliceToLp ((List.ofFn A).foldr (fun C g => C g) (F tlast * φ i)) := by
    change ((List.ofFn O).prod (physicalSliceMultiplier (F tlast) (hF _) (v i))).1 = _
    exact orderedProduct_toLp O A hO _ _ (physicalSliceMultiplier_toLp _ _ _ _ (hv i))
  have hPair (i : I) : ⟪v i, B (v i)⟫_ℂ =
      ∫ x, star (φ i x) * ((List.ofFn A).foldr (fun C g => C g) (F tlast * φ i)) x ∂μ := by
    rw [G.coe_inner, hv i, hB, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) μ (𝕜 := ℂ) (φ i),
      ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) μ (𝕜 := ℂ)
        ((List.ofFn A).foldr (fun C g => C g) (F tlast * φ i))] with x hx hy
    rw [hx, hy, RCLike.inner_apply]
    exact mul_comm _ _
  have hLoop := FiniteKernelTrace.closedPath_hasSum_diagonal_of_steps μ
    (fun i => K₁ (r i.castSucc)) A hA (F tlast) K a φ v ha hm hK T B hT hPair e
  have hMeasure :
      (∫ z : Fin (n + 1) → X, ((∏ i : Fin n, K₁ (r i.castSucc) (z i.castSucc, z i.succ)) *
        F tlast (z (Fin.last n))) * K (z (Fin.last n), z 0) ∂(Measure.pi fun _ => μ)) =
      ∫ z : ZMod (n + 1) → X, ∏ t : ZMod (n + 1), F t (z t) *
        (∫ W : SliceGaugeGroup (S := S) (N := N),
          (slabWilsonWeight β (z t) (z (t + 1)) W : ℂ) ∂(vertexHaar S N))
        ∂(Measure.pi fun _ => μ) := by
    calc
      _ = ∫ z : Fin (n + 1) → X, (∏ i : Fin n, K₁ (r i.castSucc) (z i.castSucc, z i.succ)) *
          K₁ tlast (z (Fin.last n), z 0) ∂(Measure.pi fun _ => μ) := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun z => by
          simp only [K₁, ContinuousMap.mul_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk, mul_assoc]
      _ = ∫ z : ZMod (n + 1) → X, ∏ t : ZMod (n + 1), K₁ t (z t, z (t + 1))
          ∂(Measure.pi fun _ => μ) :=
        (FiniteKernelTrace.integral_zmod_closedPath_family μ n (fun t => ⇑(K₁ t))).symm
      _ = _ := by simp only [K₁, ContinuousMap.mul_apply, ContinuousMap.comp_apply,
        ContinuousMap.coe_mk, hSlab]
  have hOrd : spatialWilsonOrderedTransfer β F hF = B * T := by
    simp only [spatialWilsonOrderedTransfer, List.ofFn_succ', List.concat_eq_append,
      List.prod_append, List.prod_cons, List.prod_nil, mul_one, B, O, T, r, tlast, mul_assoc]
  rw [hOrd]
  simp only [mul_apply_eq_comp]
  exact hMeasure ▸ hLoop

end
end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer
