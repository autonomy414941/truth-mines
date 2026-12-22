module

public import TruthMines.Core.MeasureTheory.GaugeTheory.LocalWilson.GaugeAverage
public import TruthMines.Core.MeasureTheory.GaugeTheory.LocalWilson.Pairings
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Strictness of a Wilson transfer on a completed OS space

Fredenhagen (1985), §§2–3, excludes the zero eigenvalue in the thermodynamic
limit by local operations and the Gibbs equations. Here the input from the
law is a one-link change of variables at time one. The companion application
derives it on every even-time periodic Wilson limit. The proof works on
gauge-invariant windows without identifying the whole space with time zero.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.LocalWilson

open _root_.MeasureTheory
open scoped Matrix

variable {N : ℕ}

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {μ : Measure (LinkField (SUN N))} [IsProbabilityMeasure μ]
    (q : futureObservables (SUN N) →ₗ[ℂ] H)
    (hq : ∀ F G, inner ℂ (q F) (q G) =
      ∫ ω, star (F.val (reflection ω)) * G.val ω ∂μ)

include hq in
/-- The physical norm of a future observable is at most its supremum norm. -/
theorem norm_quantize_le (F : futureObservables (SUN N)) :
    ‖q F‖ ≤ ‖F.val‖ := by
  have h (ω : LinkField (SUN N)) :
      ‖star (F.val (reflection ω)) * F.val ω‖ ≤ ‖F.val‖ ^ 2 := by
    rw [norm_mul, norm_star, sq]
    exact mul_le_mul (F.val.norm_coe_le_norm _) (F.val.norm_coe_le_norm _)
      (norm_nonneg _) (norm_nonneg _)
  have hi : ‖inner ℂ (q F) (q F)‖ ≤ ‖F.val‖ ^ 2 := by
    rw [hq]
    simpa only [probReal_univ, mul_one] using
      norm_integral_le_of_norm_le_const (μ := μ)
        (f := fun ω => star (F.val (reflection ω)) * F.val ω) (Filter.Eventually.of_forall h)
  have hr := (Complex.re_le_norm (inner ℂ (q F) (q F))).trans hi
  change RCLike.re (inner ℂ (q F) (q F)) ≤ ‖F.val‖ ^ 2 at hr
  rw [inner_self_eq_norm_sq] at hr
  nlinarith [norm_nonneg F.val]

/-- A gauge-invariant insertion already supported at positive times can
be shifted back one unit without leaving the future space. -/
private theorem positive_shift {b : ℕ} (F : futureObservables (SUN N))
    (hF : DependsOnWindow 1 b F.val) :
    ∃ G : futureObservables (SUN N), forwardObservable 1 G = F := by
  let G : futureObservables (SUN N) :=
    ⟨F.val.comp ⟨translate (-1), continuous_translate _⟩, by
      intro g u
      change F.val (translate (-1) (gaugeTransformZ4 g u)) = F.val (translate (-1) u)
      rw [translate_gauge, F.property.1],
      b, (hF.translate (-1)).enlarge (by omega) (by omega)⟩
  refine ⟨G, Subtype.ext (ContinuousMap.ext fun u => ?_)⟩
  change F.val (translate (-1) (translate (1 : ℕ) u)) = F.val u
  rw [translate_add, show (-1 : ℤ) + (1 : ℕ) = 0 by norm_num, translate_zero]

include hq in
private theorem quantize_resampled (hd : DenseRange q)
    (e : Edge) (W : C(LinkField (SUN N), ℂ)) (hn : ∀ ω, W ω ≠ 0)
    (hg : GaugeInvariant W)
    (hr : ∀ (r : SUN N) (G : C(LinkField (SUN N), ℂ)),
      (∫ ω, (W ω)⁻¹ * G (Function.update ω e.upper (r * ω e.upper)) ∂μ) =
        ∫ ω, (W ω)⁻¹ * G ω ∂μ)
    {b : ℕ} (hw : DependsOnWindow 0 b W) (F : C(LinkField (SUN N), ℂ))
    (hf : DependsOnWindow 0 b F) :
    q (projectWindow b (e.resample W hn F)) = q (projectWindow b F) := by
  apply ext_inner_left ℂ
  intro v
  refine hd.induction_on v (isClosed_eq (continuous_id.inner continuous_const)
    (continuous_id.inner continuous_const)) ?_
  intro G
  rw [hq, hq, e.projectWindow_resample W hn hw hg hf]
  exact e.integral_resample W hn hr G _

private theorem window_of_split (e : Edge) (β : ℝ)
    (W D : C(LinkField (SUN N), ℂ)) (hD : DependsOnWindow 1 2 D)
    (hs : ∀ ω, W ω = kinetic β (e.carried ω) (ω e.upper) * D ω) :
    DependsOnWindow 0 2 W := by
  intro u v huv
  rw [hs u, hs v, hD u v (fun a ha => huv a (by omega)),
    huv e.upper (by simp) (by simp)]
  simp only [Edge.carried, huv (e.val.1, 0) (by simp) (by simp), huv e.val (by simp) (by simp),
    huv (e.tip, 0) (by simp) (by simp)]

include hq in
/-- Strictness in the completed OS space for a law with the local Wilson
Gibbs identity. The time-one link is allowed to interact with all other
links in layers 1 and 2 through D. The application uses the actual remaining
five Wilson plaquette factors and proves the identity by a periodic limit. -/
theorem transfer_injective [NeZero N] [CompleteSpace H] {β : ℝ} (hβ : 0 < β)
    (hd : DenseRange q) (T : H →L[ℂ] H) (hT : IsSelfAdjoint T)
    (ht : ∀ F, T (q F) = q (forwardObservable 1 F))
    (W D : Edge → C(LinkField (SUN N), ℂ))
    (hn : ∀ e ω, W e ω ≠ 0) (hg : ∀ e, GaugeInvariant (W e))
    (hD : ∀ e ω, D e ω ≠ 0) (hw : ∀ e, DependsOnWindow 1 2 (D e))
    (hs : ∀ e ω, W e ω = kinetic β (e.carried ω) (ω e.upper) * D e ω)
    (hr : ∀ e (r : SUN N) (G : C(LinkField (SUN N), ℂ)),
      (∫ ω, (W e ω)⁻¹ * G (Function.update ω e.upper (r * ω e.upper)) ∂μ) =
        ∫ ω, (W e ω)⁻¹ * G ω ∂μ) : Function.Injective T := by
  suffices hker : ∀ v : H, T v = 0 → v = 0 by
    intro x y hxy
    exact sub_eq_zero.mp (hker (x - y) (by rw [map_sub, hxy, sub_self]))
  intro v hv
  have hz (G : futureObservables (SUN N)) : inner ℂ v (q (forwardObservable 1 G)) = 0 := by
    rw [← ht, ← ContinuousLinearMap.adjoint_inner_left, hT.adjoint_eq, hv, inner_zero_left]
  have hall (F : futureObservables (SUN N)) : inner ℂ v (q F) = 0 := by
    obtain ⟨m, hm⟩ := F.property.2
    let b := m + 2
    have hb : (2 : ℤ) ≤ b := by dsimp [b]; omega
    have hf : DependsOnWindow 0 b F.val := hm.enlarge le_rfl (by dsimp [b]; omega)
    let Q : C(LinkField (SUN N), ℂ) →L[ℂ] H :=
      (q.comp (projectWindow b)).mkContinuous 1 fun B => by
        rw [one_mul]
        exact (norm_quantize_le q hq _).trans (projectWindow_bound b B)
    let ℓ : C(LinkField (SUN N), ℂ) →L[ℂ] ℂ := (innerSL ℂ v).comp Q
    have hS (S : Finset Edge) : ∀ B : C(LinkField (SUN N), ℂ), Reads S b B → ℓ B = 0 := by
      induction S using Finset.induction_on with
      | empty =>
        intro B hB
        have hl : DependsOnWindow 1 b B := fun u w => hB u w (by simp)
        obtain ⟨G, he⟩ := positive_shift _ (projectWindow_later hl)
        change inner ℂ v (q (projectWindow b B)) = 0
        rw [← he]
        exact hz G
      | @insert e S _ ih =>
        apply e.eliminate β (D e) (W e) hβ (by omega) ((hw e).enlarge le_rfl hb)
          (hD e) (hn e) (hs e) ℓ _ ih
        intro B hB
        exact congrArg (inner ℂ v) (quantize_resampled q hq hd e (W e) (hn e) (hg e) (hr e)
          ((window_of_split e β (W e) (D e) (hw e) (hs e)).enlarge le_rfl hb) B hB)
    have hzero : ℓ F.val = 0 := by
      have hcl : IsClosed {B | ℓ B = 0} := isClosed_eq ℓ.continuous continuous_const
      apply hcl.closure_subset
      apply Metric.mem_closure_iff.mpr
      intro ε hε
      obtain ⟨S, B, hB, he⟩ := exists_reads_approx F.val F.property.1 hf hε
      exact ⟨B, hS S B hB, by rwa [dist_eq_norm]⟩
    change inner ℂ v (q (projectWindow b F.val)) = 0 at hzero
    rw [projectWindow_fixed hf] at hzero
    exact hzero
  apply ext_inner_right ℂ
  intro y
  rw [inner_zero_left]
  exact hd.induction_on y (p := fun z => inner ℂ v z = 0)
    (isClosed_eq (continuous_const.inner continuous_id) continuous_const) hall

end TruthMines.Core.MeasureTheory.GaugeTheory.LocalWilson
