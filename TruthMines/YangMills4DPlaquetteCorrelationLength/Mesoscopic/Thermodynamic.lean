module

public import TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic.FiniteCovariance
public import TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic.JointCoupling

/-!
# Joint and two-point laws in periodic thermodynamic limits

The joint test bound passes to arbitrary growing periodic sequences.
Only the two-point bound uses exponential moments and requires all sides
even. In both cases the bounds are uniform over the choice of limit.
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
directions. The side condition is kept explicit. -/
def PeriodicLimit (S : (Fin 4 → ℕ) → Prop) (N : ℕ) (β : ℝ)
    (μ : ProbabilityMeasure (InfiniteGaugeConfig N)) : Prop :=
  ∃ (L : ℕ → Fin 4 → ℕ) (hpos : ∀ k ν, NeZero (L k ν)),
    (∀ k, S (L k)) ∧ (∀ i, Tendsto (fun k => L k i) atTop atTop) ∧
    Tendsto (fun k => @wilsonPeriodicProbMeasure N (L k) (hpos k) β) atTop (𝓝 μ)

/-- Periodic weak limits obtained with even periods in all four directions. -/
abbrev AllEvenLimit := PeriodicLimit (fun L => ∀ i, Even (L i))

theorem AllEvenLimit.evenTime (h : AllEvenLimit N β μ) : IsEvenTimePeriodicLimit N β μ := by
  obtain ⟨L, hp, he, ht, hlim⟩ := h
  choose M hM using fun k => he k 0
  exact ⟨L, M, hp, fun k => (hM k).trans (two_mul _).symm, ht, hlim⟩

theorem exists_allEvenLimit (N : ℕ) (β : ℝ) :
    ∃ μ : ProbabilityMeasure (InfiniteGaugeConfig N), AllEvenLimit N β μ := by
  let L : ℕ → Fin 4 → ℕ := fun k _ => 2 * (k + 2)
  have hp : ∀ k i, NeZero (L k i) := fun k i => ⟨by unfold L; omega⟩
  have ht : ∀ i, Tendsto (fun k => L k i) atTop atTop :=
    fun i => tendsto_atTop_atTop.mpr fun n => ⟨n, fun k hk => by unfold L; omega⟩
  obtain ⟨μ, φ, hφ, hlim, _⟩ :=
    exists_evenTimePeriodicLimit_of_torusSeq N β L (fun k => k + 2) hp (fun _ => rfl) ht
  exact ⟨μ, L ∘ φ, fun k => hp (φ k), fun k i => even_two_mul _,
    fun i => (ht i).comp hφ.tendsto_atTop, hlim⟩

theorem of_evenTimePeriodicLimit (h : IsEvenTimePeriodicLimit N β μ) :
    PeriodicLimit (fun _ => True) N β μ := by
  obtain ⟨L, _, hp, _, ht, hlim⟩ := h
  exact ⟨L, hp, fun _ => trivial, ht, hlim⟩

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

/-- Connected covariance for the two scaled energies. -/
def infiniteCovariance (β : ℝ) (μ : ProbabilityMeasure (InfiniteGaugeConfig N))
    (p q : BoxPlaquette b) : ℝ :=
  (∫ ω, infiniteEnergy β p ω * infiniteEnergy β q ω ∂(μ : Measure (InfiniteGaugeConfig N))) -
    (∫ ω, infiniteEnergy β p ω ∂(μ : Measure (InfiniteGaugeConfig N))) * (∫ ω, infiniteEnergy β q ω ∂(μ : Measure (InfiniteGaugeConfig N)))

private theorem continuous_integral {f : InfiniteGaugeConfig N → ℝ} (hf : Continuous f) :
    Continuous (fun μ : ProbabilityMeasure (InfiniteGaugeConfig N) => ∫ ω, f ω ∂(μ : Measure (InfiniteGaugeConfig N))) := by
  let g := BoundedContinuousFunction.mkOfCompact (⟨f, hf⟩ : C(InfiniteGaugeConfig N, ℝ))
  exact continuous_iff_continuousAt.mpr fun μ =>
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
      (show Tendsto (fun x => x) (𝓝 μ) (𝓝 μ) from tendsto_id) g

private theorem pass_limit {S : (Fin 4 → ℕ) → Prop} (hμ : PeriodicLimit S N β μ)
    {G : ProbabilityMeasure (InfiniteGaugeConfig N) → ℝ} (hG : Continuous G) {B : ℝ}
    (ht : ∀ (L : Fin 4 → ℕ) [∀ i, NeZero (L i)], S L → (∀ i, 8 * tileScale β + 8 ≤ L i) →
      G (wilsonPeriodicProbMeasure N L β) ≤ B) : G μ ≤ B := by
  obtain ⟨L, hp, he, htend, hlim⟩ := hμ
  apply le_of_tendsto (hG.continuousAt.tendsto.comp hlim)
  have hg : ∀ᶠ k in atTop, ∀ i, 8 * tileScale β + 8 ≤ L k i :=
    eventually_all.mpr fun i => (htend i).eventually (eventually_ge_atTop _)
  filter_upwards [hg] with k hk
  exact @ht (L k) (hp k) (he k) hk

/-- Uniform joint law on arbitrary periodic thermodynamic limits. For tests
of the mean absolute distance the cardinality factor divides out. -/
theorem joint_limit (hN : 2 ≤ N) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ β : ℝ in atTop,
      ∀ {μ : ProbabilityMeasure (InfiniteGaugeConfig N)}, PeriodicLimit (fun _ => True) N β μ →
      ∀ {b : Fin 4 → ℕ}, (∀ i, 2 * b i ≤ tileScale β) →
      ∀ {ι : Type} [Fintype ι] (p : ι → BoxPlaquette b) {F : (ι → ℝ) → ℝ}, SumLipschitz F →
        |(∫ ω, F (fun i => infiniteEnergy β (p i) ω) ∂(μ : Measure (InfiniteGaugeConfig N))) - maxwellTest N p F| ≤
          (Fintype.card ι : ℝ) * (C * rate β) := by
  obtain ⟨C, hC, hfin⟩ := joint_finite hN
  refine ⟨C, hC, ?_⟩
  filter_upwards [hfin] with β hβ
  intro μ hμ b hb ι inst p F hF
  have hc : Continuous (fun ω : InfiniteGaugeConfig N => F (fun i => infiniteEnergy β (p i) ω)) :=
    hF.continuous.comp (continuous_pi fun i => continuous_infiniteEnergy β (p i))
  refine pass_limit hμ (((continuous_integral hc).sub (continuous_const
    (y := maxwellTest N p F))).abs) ?_
  intro L instL _ hL
  simp only [Pi.sub_apply]
  rw [integral_wilsonPeriodicProbMeasure β hc]
  simp_rw [infiniteEnergy_lift]
  exact hβ L hL hb p hF

/-- The covariance comparison in an all-even infinite-volume limit. -/
theorem covariance_limit (hN : 2 ≤ N) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ β : ℝ in atTop,
      ∀ {μ : ProbabilityMeasure (InfiniteGaugeConfig N)}, AllEvenLimit N β μ →
      ∀ {b : Fin 4 → ℕ}, (∀ i, 2 * b i ≤ tileScale β) →
        ∀ p q : BoxPlaquette b, |infiniteCovariance β μ p q - wickValue N p q| ≤ C * rate β := by
  obtain ⟨C, hC, hfin⟩ := covariance_finite hN
  refine ⟨C, hC, ?_⟩
  filter_upwards [hfin] with β hβ
  intro μ hμ b hb p q
  have hp := continuous_infiniteEnergy (N := N) β p
  have hq := continuous_infiniteEnergy (N := N) β q
  have hc : Continuous (fun ν : ProbabilityMeasure (InfiniteGaugeConfig N) =>
      infiniteCovariance β ν p q) :=
    (continuous_integral (hp.mul hq)).sub ((continuous_integral hp).mul (continuous_integral hq))
  refine pass_limit hμ ((hc.sub (continuous_const (y := wickValue N p q))).abs) ?_
  intro L inst he hL
  simp only [Pi.sub_apply, infiniteCovariance]
  have hprod : Continuous (fun ω : InfiniteGaugeConfig N => infiniteEnergy β p ω * infiniteEnergy β q ω) := hp.mul hq
  rw [integral_wilsonPeriodicProbMeasure β hprod, integral_wilsonPeriodicProbMeasure β hp,
    integral_wilsonPeriodicProbMeasure β hq]
  simp_rw [infiniteEnergy_lift]
  exact hβ L he hL hb p q

end TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic
