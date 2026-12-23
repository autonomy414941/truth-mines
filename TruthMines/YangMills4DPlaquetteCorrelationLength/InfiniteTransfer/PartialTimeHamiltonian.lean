module

public import TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer.PartialTimeReconstruction
public import TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer.WickHamiltonianBoundary

/-! # Partial-time Wilson reconstruction from actual Hamiltonian measurements

The real-time inputs are scalar vacuum coefficients of the supported Stone group
and the original fields. No complex-time interpolation is assumed of these inputs.
-/

@[expose] public section

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer

open MeasureTheory ProbabilityTheory Set Filter
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.ComplexTime
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.LogHamiltonian
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.StoneEvolution
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick.Poisson
open scoped NNReal BigOperators

variable {N n : ℕ} {β γ : ℝ} {μ ν : ProbabilityMeasure (InfiniteGaugeConfig N)}

/-- A real-time *measurement*, specified by the genuine logarithmic Hamiltonian,
its Stone group and bounded fields acting as the indicated ordinary multiplication
on the original dense local states. This makes no analytic extension assumption. -/
def IsWilsonHamiltonianWord (hμ : IsEvenTimePeriodicLimit N β μ) (hβ : 0 ≤ β)
    (f : Fin n → C(InfiniteGaugeConfig N,ℂ)) (q : (Fin n → ℝ) → ℂ) : Prop :=
  let H := (measureData hμ).space.PhysicalHilbert
  let T := (measureStep hμ).forward.transfer
  let Ω := localQ hμ (vacuumObservable (SUN N))
  ∃ (A : T.kerᗮ →ₗ.[ℂ] T.kerᗮ) (U : AddChar ℝ (T.kerᗮ ≃ₗᵢ[ℂ] T.kerᗮ)) (O : Fin n → H →L[ℂ] H),
    IsLogHamiltonian T (boundedLogResolvent T (wilson_transfer_positive hμ hβ)
      (measureStep hμ).forward.norm_transfer_le_one) A ∧ IsHamiltonianDynamics A U ∧
    (∀ i (v : futureObservables (SUN N)), ∃ w : futureObservables (SUN N),
      w.val = f i * v.val ∧ O i (localQ hμ v) = localQ hμ w) ∧
    ∀ t, q t = inner ℂ Ω
      (wordVector (fun s x => (U s (T.kerᗮ.orthogonalProjectionOnto x):H)) Ω n O t)

private theorem bounded_eq_of_dense_action {V K : Type*} [NormedAddCommGroup K]
    [NormedSpace ℂ K] (q : V → K) (hq : DenseRange q) (R : V → V → Prop)
    (hR : ∀ v w z, R v w → R v z → w = z) (A B : K →L[ℂ] K)
    (ha : ∀ v, ∃ w, R v w ∧ A (q v) = q w)
    (hb : ∀ v, ∃ w, R v w ∧ B (q v) = q w) : A = B := by
  apply ContinuousLinearMap.ext
  intro x
  refine hq.induction_on (p := fun y => A y = B y) x
    (isClosed_eq A.continuous B.continuous) ?_
  intro v
  obtain ⟨w, hw, e⟩ := ha v
  obtain ⟨z, hz, g⟩ := hb v
  exact e.trans ((congrArg q (hR v w z hw hz)).trans g.symm)

private theorem multiplication_family_unique (hμ : IsEvenTimePeriodicLimit N β μ)
    (f : Fin n → C(InfiniteGaugeConfig N,ℂ))
    (O P : Fin n → (measureData hμ).space.PhysicalHilbert →L[ℂ] (measureData hμ).space.PhysicalHilbert)
    (ho : ∀ i (v : futureObservables (SUN N)), ∃ w : futureObservables (SUN N),
      w.val = f i * v.val ∧ O i (localQ hμ v) = localQ hμ w)
    (hp : ∀ i (v : futureObservables (SUN N)), ∃ w : futureObservables (SUN N),
      w.val = f i * v.val ∧ P i (localQ hμ v) = localQ hμ w) : O = P := by
  funext i
  exact bounded_eq_of_dense_action (V := futureObservables (SUN N))
    (K := (measureData hμ).space.PhysicalHilbert)
    (fun v => localQ hμ v) (denseRange_localQ hμ)
    (fun v w => w.val = f i * v.val)
    (fun _ _ _ hw hz => Subtype.ext (hw.trans hz.symm)) (O i) (P i) (ho i) (hp i)

/-- Genuine Stone coefficients exist; **any** such physically specified
coefficient is the pointwise real boundary of every traced interpolation. -/
theorem wilson_hamiltonian_word_trace (hμ : IsEvenTimePeriodicLimit N β μ) (hβ : 0≤β)
    (f : Fin n → C(InfiniteGaugeConfig N,ℂ)) (hf : ∀ i, GaugeInvariant (f i))
    (hf0 : ∀ i, DependsOn (fun u => f i u) {e : LinkZ4 | e.2 ≠ 0 ∧ e.1 0 = 0}) :
    (∃ q, IsWilsonHamiltonianWord hμ hβ f q) ∧
    ∀ q, IsWilsonHamiltonianWord hμ hβ f q →
      ∀ G, IsInterpolation (ordinaryGapSamples μ f) G → ContinuousOn G (tube closedHalf n) →
      ∀ t : Fin n → ℝ, G (fun i => timePoint 0 (t i)) = q t := by
  obtain ⟨A,⟨ha,U,⟨hu,htr⟩,_⟩,_⟩ := wilson_wick_hamiltonian_boundary hμ hβ
  obtain ⟨O,ho,_hex,he⟩ := htr n f hf hf0
  constructor
  · exact ⟨_,A,U,O,ha,hu,ho,fun _ => rfl⟩
  · rintro q ⟨B,V,P,hb,hv,hp,hq⟩ G hG hGc t
    let T := (measureStep hμ).forward.transfer
    have eAB : A=B := (global_log_hamiltonian T (wilson_transfer_positive hμ hβ)
      (measureStep hμ).forward.norm_transfer_le_one).2.unique ha hb
    subst B
    have eUV := equal_of_same_hamiltonian A ha.1 U V hu.2.1 hv.2.1
    subst V
    have eOP := multiplication_family_unique hμ f O P ho hp
    subst P
    rw [hq t]
    simpa only [timePoint, Complex.ofReal_zero, zero_add] using he G hG hGc t

/-- The stability inequality for real-time measurements of the actual supported
Stone groups. The statement has neither an interpolant nor an error hypothesis on
the unobserved complement. -/
theorem wilson_gap_measurement_from_partial_stone_data (hμ : IsEvenTimePeriodicLimit N β μ)
    (hν : IsEvenTimePeriodicLimit N γ ν) (hβ : 0≤β) (hγ : 0≤γ)
    (f : Fin n → C(InfiniteGaugeConfig N,ℂ)) (hf : ∀ i, GaugeInvariant (f i))
    (hf0 : ∀ i, DependsOn (fun u => f i u) {e : LinkZ4 | e.2 ≠ 0 ∧ e.1 0 = 0})
    (d : Fin n → ℕ) {E : Set (Fin n → ℝ)} (hE : MeasurableSet E) {ε : ℝ} (hε : 0≤ε)
    (q r : (Fin n → ℝ) → ℂ) (hq : IsWilsonHamiltonianWord hμ hβ f q)
    (hr : IsWilsonHamiltonianWord hν hγ f r) (he : ∀ᵐ t ∂volume.restrict E, ‖q t-r t‖≤ε) :
    let m := Measure.pi fun i => cauchyMeasure 0 ((d i+1:ℕ):ℝ≥0)
    ‖ordinaryGapSamples μ f d-ordinaryGapSamples ν f d‖ ≤
      ε^(m.real E)*(2*∏ i, ‖f i‖)^(1-m.real E) := by
  obtain ⟨⟨G,hG,hGc⟩,⟨V,hV,hVc⟩,est⟩ :=
    wilson_gap_measurement_two_constants hμ hν hβ hγ n f hf hf0 d hE hε
  have eq := (wilson_hamiltonian_word_trace hμ hβ f hf hf0).2 q hq G hG hGc
  have er := (wilson_hamiltonian_word_trace hν hγ f hf hf0).2 r hr V hV hVc
  exact est G V hG hV hGc hVc (he.mono fun t ht => by rw [eq t,er t]; exact ht)

/-- For any positive-measure time patch, actual Stone vacuum-word coefficients
agree almost everywhere exactly when all raw positive-gap Wilson samples for
that word agree. No interpolants are parameters of this equivalence. -/
theorem wilson_samples_eq_iff_partial_stone_measurements (hμ : IsEvenTimePeriodicLimit N β μ)
    (hν : IsEvenTimePeriodicLimit N γ ν) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (f : Fin n → C(InfiniteGaugeConfig N, ℂ)) (hf : ∀ i, GaugeInvariant (f i))
    (hf0 : ∀ i, DependsOn (fun u => f i u) {e : LinkZ4 | e.2 ≠ 0 ∧ e.1 0 = 0})
    {E : Set (Fin n → ℝ)} (hE : MeasurableSet E) (hpos : 0 < volume E)
    (q r : (Fin n → ℝ) → ℂ) (hq : IsWilsonHamiltonianWord hμ hβ f q)
    (hr : IsWilsonHamiltonianWord hν hγ f r) :
    ordinaryGapSamples μ f = ordinaryGapSamples ν f ↔ q =ᵐ[volume.restrict E] r := by
  refine (wilson_samples_eq_iff_partial_real_time hμ hν hβ hγ n f hf hf0 hE hpos).trans ?_
  have hqtrace := (wilson_hamiltonian_word_trace hμ hβ f hf hf0).2 q hq
  have hrtrace := (wilson_hamiltonian_word_trace hν hγ f hf hf0).2 r hr
  constructor
  · rintro ⟨G, V, hG, hV, hGc, hVc, he⟩
    exact he.mono fun t e =>
      (hqtrace G hG hGc t).symm.trans (e.trans (hrtrace V hV hVc t))
  · intro he
    obtain ⟨G, hG, hGc⟩ := (wilson_product_poisson_reconstruction hμ hβ n f hf hf0).1
    obtain ⟨V, hV, hVc⟩ := (wilson_product_poisson_reconstruction hν hγ n f hf hf0).1
    exact ⟨G, V, hG, hV, hGc, hVc, he.mono fun t e =>
      (hqtrace G hG hGc t).trans (e.trans (hrtrace V hV hVc t).symm)⟩

/-- Direct observation of Hamiltonian coefficients on possibly different
positive-measure patches for different words. -/
def PartialWilsonHamiltonianData (hμ : IsEvenTimePeriodicLimit N β μ)
    (hν : IsEvenTimePeriodicLimit N γ ν) (hβ : 0≤β) (hγ : 0≤γ)
    (A : StarSubalgebra ℂ C(InfiniteGaugeConfig N,ℂ)) : Prop :=
  ∀ (n : ℕ) (f : Fin n → A), ∃ E : Set (Fin n → ℝ), MeasurableSet E ∧ 0<volume E ∧
    ∃ q r, IsWilsonHamiltonianWord hμ hβ (fun i => (f i).val) q ∧
      IsWilsonHamiltonianWord hν hγ (fun i => (f i).val) r ∧ q =ᵐ[volume.restrict E] r

/-- Partial measurement of the actual unitary-group coefficients on every word
identifies the observable sectors with all three intertwining conditions jointly. -/
theorem wilson_sector_from_partial_stone_data (hμ : IsEvenTimePeriodicLimit N β μ)
    (hν : IsEvenTimePeriodicLimit N γ ν) (hβ : 0≤β) (hγ : 0≤γ) :
    WilsonObservableEquivalenceFrom hμ hν (PartialWilsonHamiltonianData hμ hν hβ hγ) := by
  obtain ⟨A,hA,π,ρ,hact,hsT,hsV,hu⟩ := wilson_observable_sector_of_partial_real_time hμ hν hβ hγ
  refine ⟨A,hA,π,ρ,hact,hsT,hsV,fun h => hu ?_⟩
  intro n f
  obtain ⟨E,hE,hpos,q,r,hq,hr,he⟩ := h n f
  have hm (i : Fin n) := (hA _).1 (f i).property
  let g := fun i => (f i).val
  have hg (i) : GaugeInvariant (g i) := (hm i).1
  have hg0 (i) : DependsOn (fun u => g i u) {e : LinkZ4 | e.2 ≠ 0 ∧ e.1 0 = 0} := (hm i).2
  have hsamples := (wilson_samples_eq_iff_partial_stone_measurements
    hμ hν hβ hγ g hg hg0 hE hpos q r hq hr).2 he
  exact ⟨E, hE, hpos, (wilson_samples_eq_iff_partial_real_time
    hμ hν hβ hγ n g hg hg0 hE hpos).1 hsamples⟩

end TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer
