module

public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.Mesoscopic.JointCoupling

/-!
# Joint Wilson–Maxwell comparison for periodic thermodynamic limits

Take the thermodynamic limit at each fixed β. This absorbs the
β-dependent size requirement without a parity condition. The bound
is uniform in the choice of limiting probability measure.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic

open MeasureTheory Filter
open scoped Topology

open TruthMines.Core.MeasureTheory.GaugeTheory

variable {N : ℕ} {β : ℝ} {b L : Fin 4 → ℕ} {ι : Type}
    {μ : ProbabilityMeasure (InfiniteGaugeConfig N)}

/-- Weak limits along a sequence of periodic boxes growing in all four
directions at a fixed value of the inverse coupling. -/
def PeriodicLimit (N : ℕ) (β : ℝ)
    (μ : ProbabilityMeasure (InfiniteGaugeConfig N)) : Prop :=
  ∃ (L : ℕ → Fin 4 → ℕ) (hpos : ∀ k ν, NeZero (L k ν)),
    (∀ i, Tendsto (fun k => L k i) atTop atTop) ∧
    Tendsto (fun k => @wilsonPeriodicProbMeasure N (L k) (hpos k) β) atTop (𝓝 μ)

theorem of_evenTimePeriodicLimit (h : IsEvenTimePeriodicLimit N β μ) :
    PeriodicLimit N β μ := by
  obtain ⟨L, _, hp, _, ht, hlim⟩ := h
  exact ⟨L, hp, ht, hlim⟩

/-- Infinite-lattice scaled energy at the origin-anchored copy of p. -/
def infiniteEnergy (β : ℝ) (p : BoxPlaquette b) (ω : InfiniteGaugeConfig N) : ℝ :=
  β * (1 - (infinitePlaquetteHolonomy ω (fun i => (p.1.1 i : ℕ)) p.1.2.1 p.1.2.2).1.trace.re / N)

theorem continuous_infiniteEnergy (β : ℝ) (p : BoxPlaquette b) :
    Continuous (infiniteEnergy (N := N) β p) := by
  unfold infiniteEnergy
  exact continuous_const.mul (continuous_const.sub ((Complex.continuous_re.comp
    ((continuous_infinitePlaquetteHolonomy _ _ _).subtype_val.matrix_trace)).div_const _))

theorem infiniteEnergy_lift (β : ℝ) (p : BoxPlaquette b) (U : GaugeConfig N L) :
    infiniteEnergy β p (periodicLiftConfig U) = torusPlaqDefect β (onTorus L p) U := by
  let x : SiteZ4 := fun i => (p.1.1 i : ℕ)
  have h : periodicLiftSite L x = (onTorus L p).1.1 := by
    funext i
    simp [periodicLiftSite, x, onTorus]
  unfold infiniteEnergy torusPlaqDefect infinitePlaquetteHolonomy periodicLiftConfig plaquetteHolonomy
  dsimp only
  simp only [periodicLiftSite_shiftSiteZ4, show periodicLiftSite L
    (fun i => ((p.1.1 i : ℕ) : ℤ)) = (onTorus L p).1.1 from h]
  rfl

private theorem continuous_integral {f : InfiniteGaugeConfig N → ℝ} (hf : Continuous f) :
    Continuous (fun μ : ProbabilityMeasure (InfiniteGaugeConfig N) => ∫ ω, f ω ∂(μ : Measure (InfiniteGaugeConfig N))) := by
  let g := BoundedContinuousFunction.mkOfCompact (⟨f, hf⟩ : C(InfiniteGaugeConfig N, ℝ))
  exact continuous_iff_continuousAt.mpr fun μ =>
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
      (show Tendsto (fun x => x) (𝓝 μ) (𝓝 μ) from tendsto_id) g

private theorem pass_limit (m : ℕ) (hμ : PeriodicLimit N β μ)
    {G : ProbabilityMeasure (InfiniteGaugeConfig N) → ℝ} (hG : Continuous G) {B : ℝ}
    (ht : ∀ (L : Fin 4 → ℕ) [∀ i, NeZero (L i)], (∀ i, m ≤ L i) →
      G (wilsonPeriodicProbMeasure N L β) ≤ B) : G μ ≤ B := by
  obtain ⟨L, hp, htend, hlim⟩ := hμ
  apply le_of_tendsto (hG.continuousAt.tendsto.comp hlim)
  have hg : ∀ᶠ k in atTop, ∀ i, m ≤ L k i :=
    eventually_all.mpr fun i => (htend i).eventually (eventually_ge_atTop _)
  filter_upwards [hg] with k hk
  exact @ht (L k) (hp k) hk

/-- Joint approximation uniform in the periodic limit, window, list,
contraction and quadratic test. Only the output coordinates contribute
to the free second-moment term. -/
theorem joint_limit (hN : 2 ≤ N) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ β : ℝ in atTop,
      ∀ {μ : ProbabilityMeasure (InfiniteGaugeConfig N)}, PeriodicLimit N β μ →
      ∀ {b : Fin 4 → ℕ}, (∀ i, 2 * b i ≤ tileScale β) →
      ∀ {ι : Type} [Fintype ι] (p : ι → BoxPlaquette b)
        {κ : Type} [Fintype κ] {T : (ι → ℝ) → κ → ℝ}, Contraction T →
      ∀ {F : (κ → ℝ) → ℝ}, QuadraticTest F → ∀ {s : ℝ}, 0 < s → s ≤ 1 →
        |(∫ ω, F (T (fun i => infiniteEnergy β (p i) ω)) ∂(μ : Measure (InfiniteGaugeConfig N))) -
          maxwellTest N p (F ∘ T)| ≤ (∑ j, s * (1 + maxwellTest N p (fun y => T y j ^ 2))) +
            (Fintype.card ι : ℝ) * (C * rate β ^ 2) / s := by
  obtain ⟨C, hC, hfin⟩ := joint_finite hN
  refine ⟨C, hC, ?_⟩
  filter_upwards [hfin] with β hβ
  obtain ⟨m, hm⟩ := hβ
  intro μ hμ b hb ι inst p κ instκ T hT F hF s hs h1
  have hc : Continuous (fun ω : InfiniteGaugeConfig N => F (T (fun i => infiniteEnergy β (p i) ω))) :=
    (hF.continuous.comp hT.continuous).comp (continuous_pi fun i => continuous_infiniteEnergy β (p i))
  refine pass_limit (max (8 * tileScale β + 8) m) hμ (((continuous_integral hc).sub (continuous_const
    (y := maxwellTest N p (F ∘ T)))).abs) ?_
  intro L instL hL
  simp only [Pi.sub_apply]
  rw [integral_wilsonPeriodicProbMeasure β hc]
  simp_rw [infiniteEnergy_lift]
  exact hm L (fun i => (max_le_iff.mp (hL i)).1)
    (fun i => (max_le_iff.mp (hL i)).2) hb p hT hF hs h1

end TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic
