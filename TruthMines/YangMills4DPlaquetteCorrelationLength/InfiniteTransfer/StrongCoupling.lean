module

public import TruthMines.Core.MeasureTheory.GaugeTheory.LocalObservables
public import TruthMines.Core.MeasureTheory.GaugeTheory.LocalWilson.StrictTransfer
public import TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer.SingleLinkGibbs
public import TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer.SpectralGap

/-!
# Uniqueness and the mass gap of 4D `SU(N)` lattice Yang–Mills at strong coupling

For the Wilson weight `exp (β ∑ Re tr U_p / N)` on `ℤ⁴` and every rank `N`, if `0 ≤ β` and
`18 tanh β < 1`, then

* there is exactly one infinite-volume limit, and the periodic Wilson laws converge to it
  along all tori growing in the four directions (`existsUnique_evenTimePeriodicLimit`,
  `tendsto_wilsonPeriodicProbMeasure`);
* on the orthogonal complement of the vacuum, the spectrum of the one-step transfer operator
  lies in `[0, 18 tanh β]` (`wilson_strong_coupling_vacuum_spectrum`). For `0 < β` the lattice
  mass is therefore at least `-log (18 tanh β) > 0`; for `β = 0` that spectrum is contained in
  `{0}`;
* for `0 < β`, all connected correlations `⟨F(θω) G(τₙω)⟩ - ⟨F(θω)⟩⟨G⟩` of observables of bounded
  time windows are `O((18 tanh β) ^ n)` (`wilson_strong_coupling_connected_decay`).

The constant 18 counts the links sharing a plaquette with a given link. Nothing is claimed
for larger `β` or about a continuum limit.

References: R. L. Dobrushin, *Theory Probab. Appl.* 15 (1970) 458–486; K. Osterwalder and
E. Seiler, *Ann. Phys.* 110 (1978) 440–471.
-/

@[expose] public section

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer

open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open MeasureTheory Filter
open scoped Topology

variable {N : ℕ} {β : ℝ} {μ : ProbabilityMeasure (InfiniteGaugeConfig N)}

private theorem card_mul_tanh (β : ℝ) :
    (Fintype.card ((Fin 3 × Bool) × Fin 3) : ℝ) * Real.tanh β = 18 * Real.tanh β := by
  rw [card_linkNeighbour_index]; norm_num

private theorem rate_nonneg (hβ : 0 ≤ β) : 0 ≤ 18 * Real.tanh β :=
  card_mul_tanh β ▸ (finiteRangeInteraction_linkEnergy (N := 1) hβ).rate_nonneg

/-! ## Uniqueness of the infinite-volume limit -/

theorem isSingleSiteGibbs_of_isEvenTimePeriodicLimit (hμ : IsEvenTimePeriodicLimit N β μ) :
    IsSingleSiteGibbs (sunHaar N) (linkEnergy β) (μ : Measure (InfiniteGaugeConfig N)) := by
  obtain ⟨L, M, hpos, -, hL, hlim⟩ := hμ
  exact isSingleSiteGibbs_of_tendsto hpos hL hlim

private theorem eq_of_isSingleSiteGibbs (hβ : 0 ≤ β) (hsmall : 18 * Real.tanh β < 1)
    {μ' : ProbabilityMeasure (InfiniteGaugeConfig N)}
    (hμ : IsSingleSiteGibbs (sunHaar N) (linkEnergy β) (μ : Measure (InfiniteGaugeConfig N)))
    (hμ' : IsSingleSiteGibbs (sunHaar N) (linkEnergy β) (μ' : Measure (InfiniteGaugeConfig N))) :
    μ = μ' := by
  have h : (μ : Measure (InfiniteGaugeConfig N)) = μ' :=
    hμ.unique (finiteRangeInteraction_linkEnergy hβ) (by rwa [card_mul_tanh]) hμ'
  exact Subtype.ext h

/-- **Uniqueness at strong coupling.** If `18 tanh β < 1`, there is exactly one
infinite-volume limit of the periodic Wilson laws. -/
theorem existsUnique_evenTimePeriodicLimit (N : ℕ) (hβ : 0 ≤ β)
    (hsmall : 18 * Real.tanh β < 1) :
    ∃! μ : ProbabilityMeasure (InfiniteGaugeConfig N), IsEvenTimePeriodicLimit N β μ := by
  obtain ⟨μ, hμ⟩ := exists_evenTimePeriodicLimit N β
  exact ⟨μ, hμ, fun μ' hμ' => eq_of_isSingleSiteGibbs hβ hsmall
    (isSingleSiteGibbs_of_isEvenTimePeriodicLimit hμ')
    (isSingleSiteGibbs_of_isEvenTimePeriodicLimit hμ)⟩

/-- **Thermodynamic limit at strong coupling.** If `18 tanh β < 1`, the periodic Wilson laws
converge to the unique infinite-volume limit along every sequence of tori growing in all four
directions, without any parity condition. -/
theorem tendsto_wilsonPeriodicProbMeasure (hβ : 0 ≤ β) (hsmall : 18 * Real.tanh β < 1)
    (hμ : IsEvenTimePeriodicLimit N β μ) {L : ℕ → Fin 4 → ℕ} (hpos : ∀ k ν, NeZero (L k ν))
    (hL : ∀ ν, Tendsto (fun k => L k ν) atTop atTop) :
    Tendsto (fun k => @wilsonPeriodicProbMeasure N (L k) (hpos k) β) atTop (𝓝 μ) := by
  refine tendsto_of_subseq_tendsto fun φ hφ => ?_
  have hseq : IsSeqCompact (Set.univ : Set (ProbabilityMeasure (InfiniteGaugeConfig N))) :=
    isCompact_univ.isSeqCompact
  obtain ⟨μ', -, ψ, hψ, hlim⟩ := hseq fun k =>
    Set.mem_univ (@wilsonPeriodicProbMeasure N (L (φ k)) (hpos (φ k)) β)
  have hG := isSingleSiteGibbs_of_tendsto (fun k => hpos (φ (ψ k)))
    (fun ν => (hL ν).comp (hφ.comp hψ.tendsto_atTop)) hlim
  rw [eq_of_isSingleSiteGibbs hβ hsmall (isSingleSiteGibbs_of_isEvenTimePeriodicLimit hμ) hG]
  exact ⟨ψ, hlim⟩

/-! ## Decay of connected correlations of finite-range observables -/

/-- The time coordinate changes by at most one between links of a common plaquette. -/
private theorem time_le_time_linkNeighbour (e : LinkZ4) (k : (Fin 3 × Bool) × Fin 3) :
    (e.1 0).toNat ≤ ((linkNeighbour e k).1 0).toNat + 1 := by
  have hs (x : SiteZ4) (ν : Fin 4) :
      shiftSiteZ4 x ν 0 = x 0 + if ν = 0 then 1 else 0 := by
    by_cases h : ν = 0
    · subst h; simp [shiftSiteZ4]
    · simp [shiftSiteZ4, h, Function.update_of_ne (Ne.symm h)]
  have hb (x : SiteZ4) (ν : Fin 4) :
      Function.update x ν (x ν - 1) 0 = x 0 - if ν = 0 then 1 else 0 := by
    by_cases h : ν = 0
    · subst h; simp
    · simp [h, Function.update_of_ne (Ne.symm h)]
  obtain ⟨⟨k, b⟩, i⟩ := k
  have hne : e.2.succAbove k ≠ e.2 := Fin.succAbove_ne _ _
  have key : e.1 0 ≤ (linkNeighbour e ((k, b), i)).1 0 + 1 := by
    fin_cases i <;> cases b <;>
      simp only [linkNeighbour, faceNeighbour, Incident.anchor, finSuccAboveEquiv_apply,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Bool.false_eq_true,
        ite_true, ite_false, hs, hb] <;>
      omega
  omega

private theorem abs_covariance_le_real (hβ : 0 ≤ β) (hsmall : 18 * Real.tanh β ≤ 1)
    (hμ : IsSingleSiteGibbs (sunHaar N) (linkEnergy β) (μ : Measure (InfiniteGaugeConfig N)))
    {f g : InfiniteGaugeConfig N → ℝ} (hf : Continuous f) (hg : Continuous g)
    {S T : Finset LinkZ4} (hS : DependsOn f S) (hT : DependsOn g T) {n : ℕ}
    (hSn : ∀ e ∈ S, (n : ℤ) ≤ e.1 0) (hT0 : ∀ e ∈ T, e.1 0 ≤ 0) {M : ℝ}
    (hfM : ∀ ω, |f ω| ≤ M) (hgM : ∀ ω, |g ω| ≤ M) :
    |∫ ω, f ω * g ω ∂(μ : Measure (InfiniteGaugeConfig N)) -
        (∫ ω, f ω ∂(μ : Measure (InfiniteGaugeConfig N))) *
          ∫ ω, g ω ∂(μ : Measure (InfiniteGaugeConfig N))| ≤
      4 * M ^ 2 * S.card * (18 * Real.tanh β) ^ n := by
  have hq0 : 0 ≤ 18 * Real.tanh β := rate_nonneg hβ
  have hM : 0 ≤ M := (abs_nonneg _).trans (hfM 1)
  have hd : OscillationBound f fun _ => 2 * M := by
    intro e ω t
    have h1 := abs_le.mp (hfM (Function.update ω e t))
    have h2 := abs_le.mp (hfM ω)
    exact abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
  have h := hμ.abs_covariance_le (finiteRangeInteraction_linkEnergy hβ)
    (by rwa [card_mul_tanh]) (D := fun e => (e.1 0).toNat) time_le_time_linkNeighbour hf hg
    hS hT (fun e he => Int.toNat_of_nonpos (hT0 e he)) hgM hd
  rw [card_mul_tanh] at h
  refine h.trans ?_
  calc
    _ ≤ 2 * M * ∑ _e ∈ S, (18 * Real.tanh β) ^ n * (2 * M) := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e he => ?_) (by linarith)
      refine mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hq0 hsmall ?_) (by linarith)
      have := hSn e he
      omega
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring

private theorem norm_covariance_le (hβ : 0 ≤ β) (hsmall : 18 * Real.tanh β ≤ 1)
    (hμ : IsSingleSiteGibbs (sunHaar N) (linkEnergy β) (μ : Measure (InfiniteGaugeConfig N)))
    {F G : InfiniteGaugeConfig N → ℂ} (hF : Continuous F) (hG : Continuous G)
    {S T : Finset LinkZ4} (hS : DependsOn F S) (hT : DependsOn G T) {n : ℕ}
    (hSn : ∀ e ∈ S, (n : ℤ) ≤ e.1 0) (hT0 : ∀ e ∈ T, e.1 0 ≤ 0) {M : ℝ}
    (hFM : ∀ ω, ‖F ω‖ ≤ M) (hGM : ∀ ω, ‖G ω‖ ≤ M) :
    ‖∫ ω, G ω * F ω ∂(μ : Measure (InfiniteGaugeConfig N)) -
        (∫ ω, G ω ∂(μ : Measure (InfiniteGaugeConfig N))) *
          ∫ ω, F ω ∂(μ : Measure (InfiniteGaugeConfig N))‖ ≤
      16 * M ^ 2 * S.card * (18 * Real.tanh β) ^ n := by
  let P : Measure (InfiniteGaugeConfig N) := μ
  have hi {Φ : InfiniteGaugeConfig N → ℂ} (hΦ : Continuous Φ) : Integrable Φ P :=
    hΦ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hir {Φ : InfiniteGaugeConfig N → ℝ} (hΦ : Continuous Φ) : Integrable Φ P :=
    hΦ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hre {Φ : InfiniteGaugeConfig N → ℂ} (hΦ : Continuous Φ) :
      (∫ ω, Φ ω ∂P).re = ∫ ω, (Φ ω).re ∂P :=
    (Complex.reCLM.integral_comp_comm (hi hΦ)).symm
  have him {Φ : InfiniteGaugeConfig N → ℂ} (hΦ : Continuous Φ) :
      (∫ ω, Φ ω ∂P).im = ∫ ω, (Φ ω).im ∂P :=
    (Complex.imCLM.integral_comp_comm (hi hΦ)).symm
  have cGF : Continuous fun ω => G ω * F ω := hG.mul hF
  have cFr : Continuous fun ω => (F ω).re := Complex.continuous_re.comp hF
  have cFi : Continuous fun ω => (F ω).im := Complex.continuous_im.comp hF
  have cGr : Continuous fun ω => (G ω).re := Complex.continuous_re.comp hG
  have cGi : Continuous fun ω => (G ω).im := Complex.continuous_im.comp hG
  have dFr : DependsOn (fun ω => (F ω).re) S := fun x y h => congrArg Complex.re (hS h)
  have dFi : DependsOn (fun ω => (F ω).im) S := fun x y h => congrArg Complex.im (hS h)
  have dGr : DependsOn (fun ω => (G ω).re) T := fun x y h => congrArg Complex.re (hT h)
  have dGi : DependsOn (fun ω => (G ω).im) T := fun x y h => congrArg Complex.im (hT h)
  have bFr (ω) : |(F ω).re| ≤ M := (Complex.abs_re_le_norm _).trans (hFM ω)
  have bFi (ω) : |(F ω).im| ≤ M := (Complex.abs_im_le_norm _).trans (hFM ω)
  have bGr (ω) : |(G ω).re| ≤ M := (Complex.abs_re_le_norm _).trans (hGM ω)
  have bGi (ω) : |(G ω).im| ≤ M := (Complex.abs_im_le_norm _).trans (hGM ω)
  have h1 := abs_covariance_le_real hβ hsmall hμ cFr cGr dFr dGr hSn hT0 bFr bGr
  have h2 := abs_covariance_le_real hβ hsmall hμ cFi cGi dFi dGi hSn hT0 bFi bGi
  have h3 := abs_covariance_le_real hβ hsmall hμ cFi cGr dFi dGr hSn hT0 bFi bGr
  have h4 := abs_covariance_le_real hβ hsmall hμ cFr cGi dFr dGi hSn hT0 bFr bGi
  have hR : (∫ ω, G ω * F ω ∂P).re =
      ∫ ω, (F ω).re * (G ω).re ∂P - ∫ ω, (F ω).im * (G ω).im ∂P := by
    refine (hre cGF).trans (Eq.trans (integral_congr_ae (.of_forall fun ω => ?_))
      (integral_sub (hir (cFr.mul cGr)) (hir (cFi.mul cGi))))
    change (G ω * F ω).re = (F ω).re * (G ω).re - (F ω).im * (G ω).im
    rw [Complex.mul_re]; ring
  have hI : (∫ ω, G ω * F ω ∂P).im =
      ∫ ω, (F ω).im * (G ω).re ∂P + ∫ ω, (F ω).re * (G ω).im ∂P := by
    refine (him cGF).trans (Eq.trans (integral_congr_ae (.of_forall fun ω => ?_))
      (integral_add (hir (cFi.mul cGr)) (hir (cFr.mul cGi))))
    change (G ω * F ω).im = (F ω).im * (G ω).re + (F ω).re * (G ω).im
    rw [Complex.mul_im]; ring
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  change |(∫ ω, G ω * F ω ∂P - (∫ ω, G ω ∂P) * ∫ ω, F ω ∂P).re| +
    |(∫ ω, G ω * F ω ∂P - (∫ ω, G ω ∂P) * ∫ ω, F ω ∂P).im| ≤ _
  rw [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, hR, hI, hre hF, hre hG,
    him hF, him hG]
  change |∫ ω, (F ω).re * (G ω).re ∂P - (∫ ω, (F ω).re ∂P) * ∫ ω, (G ω).re ∂P| ≤ _ at h1
  change |∫ ω, (F ω).im * (G ω).im ∂P - (∫ ω, (F ω).im ∂P) * ∫ ω, (G ω).im ∂P| ≤ _ at h2
  change |∫ ω, (F ω).im * (G ω).re ∂P - (∫ ω, (F ω).im ∂P) * ∫ ω, (G ω).re ∂P| ≤ _ at h3
  change |∫ ω, (F ω).re * (G ω).im ∂P - (∫ ω, (F ω).re ∂P) * ∫ ω, (G ω).im ∂P| ≤ _ at h4
  rw [abs_le] at h1 h2 h3 h4
  have e1 := abs_le.mpr (⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩ :
    -(8 * M ^ 2 * S.card * (18 * Real.tanh β) ^ n) ≤
        ∫ ω, (F ω).re * (G ω).re ∂P - ∫ ω, (F ω).im * (G ω).im ∂P -
          ((∫ ω, (G ω).re ∂P) * (∫ ω, (F ω).re ∂P) - (∫ ω, (G ω).im ∂P) * ∫ ω, (F ω).im ∂P) ∧
      ∫ ω, (F ω).re * (G ω).re ∂P - ∫ ω, (F ω).im * (G ω).im ∂P -
          ((∫ ω, (G ω).re ∂P) * (∫ ω, (F ω).re ∂P) - (∫ ω, (G ω).im ∂P) * ∫ ω, (F ω).im ∂P) ≤
        8 * M ^ 2 * S.card * (18 * Real.tanh β) ^ n)
  have e2 := abs_le.mpr (⟨by linarith [h3.1, h4.1], by linarith [h3.2, h4.2]⟩ :
    -(8 * M ^ 2 * S.card * (18 * Real.tanh β) ^ n) ≤
        ∫ ω, (F ω).im * (G ω).re ∂P + ∫ ω, (F ω).re * (G ω).im ∂P -
          ((∫ ω, (G ω).re ∂P) * (∫ ω, (F ω).im ∂P) + (∫ ω, (G ω).im ∂P) * ∫ ω, (F ω).re ∂P) ∧
      ∫ ω, (F ω).im * (G ω).re ∂P + ∫ ω, (F ω).re * (G ω).im ∂P -
          ((∫ ω, (G ω).re ∂P) * (∫ ω, (F ω).im ∂P) + (∫ ω, (G ω).im ∂P) * ∫ ω, (F ω).re ∂P) ≤
        8 * M ^ 2 * S.card * (18 * Real.tanh β) ^ n)
  linarith

/-- An observable of finitely many links with nonnegative base time. -/
def IsFiniteRange (F : futureObservables (SUN N)) : Prop :=
  ∃ S : Finset LinkZ4, (∀ e ∈ S, 0 ≤ e.1 0) ∧ DependsOn F.val S

private theorem connected_decay_of_isFiniteRange (hβ : 0 ≤ β) (hsmall : 18 * Real.tanh β ≤ 1)
    (hμ : IsEvenTimePeriodicLimit N β μ) {F : futureObservables (SUN N)}
    (hF : IsFiniteRange F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖connectedCorrelation μ n F F‖ ≤ C * (18 * Real.tanh β) ^ n := by
  obtain ⟨S, hS0, hS⟩ := hF
  let M : ℝ := ‖F.val‖
  refine ⟨16 * M ^ 2 * S.card, by positivity, fun n => ?_⟩
  let P : Measure (InfiniteGaugeConfig N) := μ
  let A : InfiniteGaugeConfig N → ℂ := fun ω => F.val (translate n ω)
  let B : InfiniteGaugeConfig N → ℂ := fun ω => star (F.val (reflection ω))
  have hA : Continuous A := F.val.continuous.comp (continuous_translate n)
  have hB : Continuous B := (F.val.continuous.comp continuous_reflection).star
  have hAS : DependsOn A (S.image fun e => (timeSite n e.1, e.2) : Finset LinkZ4) := by
    intro x y h
    exact hS fun e he => h _ (Finset.mem_coe.mpr
      (Finset.mem_image_of_mem (fun e : LinkZ4 => (timeSite n e.1, e.2)) (Finset.mem_coe.mp he)))
  let ρ : LinkZ4 → LinkZ4 := fun e =>
    if e.2 = 0 then (timeSite (-1) (reflectSite e.1), e.2) else (reflectSite e.1, e.2)
  have hBT : DependsOn B (S.image ρ : Finset LinkZ4) := by
    intro x y h
    refine congrArg star (hS fun e he => ?_)
    have h' := h (ρ e) (Finset.mem_coe.mpr (Finset.mem_image_of_mem ρ (Finset.mem_coe.mp he)))
    unfold reflection
    by_cases h0 : e.2 = 0
    · rw [show ρ e = (timeSite (-1) (reflectSite e.1), e.2) from ite_eq_left h0] at h'
      rw [ite_eq_left h0, ite_eq_left h0, h']
    · rw [show ρ e = (reflectSite e.1, e.2) from ite_eq_right h0] at h'
      rw [ite_eq_right h0, ite_eq_right h0, h']
  have hSn : ∀ e ∈ S.image (fun e : LinkZ4 => (timeSite n e.1, e.2)), (n : ℤ) ≤ e.1 0 := by
    intro e he
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
    have := hS0 e' he'
    simp only [timeSite, Function.update_self]
    omega
  have hT0 : ∀ e ∈ S.image ρ, e.1 0 ≤ 0 := by
    intro e he
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
    have := hS0 e' he'
    by_cases h0 : e'.2 = 0
    · simp only [ρ, h0, ite_true, timeSite, reflectSite, Function.update_self]
      omega
    · simp only [ρ, h0, ite_false, reflectSite, Function.update_self]
      omega
  have h := norm_covariance_le hβ hsmall (isSingleSiteGibbs_of_isEvenTimePeriodicLimit hμ)
    hA hB hAS hBT hSn hT0 (M := M) (fun ω => F.val.norm_coe_le_norm _)
    (fun ω => (norm_star _).trans_le (F.val.norm_coe_le_norm _))
  have hmeanA : ∫ ω, A ω ∂P = ∫ ω, F.val ω ∂P :=
    (limit_preserves_translate hμ n).integral_comp' F.val
  have hmeanB : ∫ ω, B ω ∂P = star (∫ ω, F.val ω ∂P) := by
    have h1 : ∫ ω, B ω ∂P = star (∫ ω, F.val (reflection ω) ∂P) := integral_conj
    rw [h1]
    exact congrArg star ((limit_preserves_reflection hμ).integral_comp' F.val)
  have hconn : connectedCorrelation μ n F F =
      ∫ ω, B ω * A ω ∂P - (∫ ω, B ω ∂P) * ∫ ω, A ω ∂P := by
    rw [hmeanA, hmeanB]; rfl
  rw [hconn]
  refine h.trans (mul_le_mul_of_nonneg_right ?_
    (pow_nonneg (rate_nonneg hβ) n))
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr Finset.card_image_le) (by positivity)

/-! ## Density and the vacuum spectrum -/

/-- The finite-range gauge-invariant observables already generate the physical space. -/
theorem denseRange_localQ_isFiniteRange (hμ : IsEvenTimePeriodicLimit N β μ) :
    DenseRange fun F : {F : futureObservables (SUN N) // IsFiniteRange F} => localQ hμ F.1 := by
  refine Metric.denseRange_iff.mpr fun v ε hε => ?_
  obtain ⟨F, hF⟩ := Metric.denseRange_iff.mp (denseRange_localQ hμ) v (ε / 2) (half_pos hε)
  obtain ⟨F', hF', hd⟩ := exists_finite_range_futureObservable (sunHaar N) F
    (show 0 < ε / 4 by linarith)
  refine ⟨⟨F', hF'⟩, ?_⟩
  have h : dist (localQ hμ F) (localQ hμ F') ≤ ε / 4 := by
    rw [dist_eq_norm, ← map_sub]
    exact (LocalWilson.norm_quantize_le (localQ hμ) (localQ_inner hμ) (F - F')).trans
      ((ContinuousMap.norm_le _ (by linarith)).mpr hd)
  exact (dist_triangle _ _ _).trans_lt (by linarith)

/-- **Mass gap at strong coupling.** Let `0 ≤ β` and `18 tanh β < 1`. For the infinite-volume
`SU(N)` Wilson theory on `ℤ⁴`, the spectrum of the transfer operator on the orthogonal
complement of the vacuum is contained in `[0, 18 tanh β]`. -/
theorem wilson_strong_coupling_vacuum_spectrum (hβ : 0 ≤ β) (hsmall : 18 * Real.tanh β < 1)
    (hμ : IsEvenTimePeriodicLimit N β μ) :
    spectrum ℝ (vacuumRestriction (measureStep hμ).forward.transfer
      (localQ hμ (vacuumObservable (SUN N)))) ⊆ Set.Icc 0 (18 * Real.tanh β) := by
  have hq0 : 0 ≤ 18 * Real.tanh β := rate_nonneg hβ
  have key (r : ℝ) (hr : 18 * Real.tanh β < r) :
      spectrum ℝ (vacuumRestriction (measureStep hμ).forward.transfer
        (localQ hμ (vacuumObservable (SUN N)))) ⊆ Set.Icc 0 r := by
    refine (wilson_spectral_gap_iff_connected_decay_of_denseRange hμ hβ
      (Subtype.val : {F : futureObservables (SUN N) // IsFiniteRange F} → _)
      (denseRange_localQ_isFiniteRange hμ) (hq0.trans_lt hr)).mpr fun F => ?_
    obtain ⟨C, hC, h⟩ := connected_decay_of_isFiniteRange hβ hsmall.le hμ F.2
    exact ⟨C, fun n => (h n).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq0 hr.le n) hC)⟩
  intro x hx
  exact ⟨(key _ (lt_add_one _) hx).1, le_of_forall_gt_imp_ge_of_dense fun r hr => (key r hr hx).2⟩

/-- The connected correlations of any two continuous gauge-invariant observables of bounded time
windows decay at the common rate `18 tanh β`, whatever their spatial extent. -/
theorem wilson_strong_coupling_connected_decay (hβ : 0 < β) (hsmall : 18 * Real.tanh β < 1)
    (hμ : IsEvenTimePeriodicLimit N β μ) (F G : futureObservables (SUN N)) :
    ∃ C : ℝ, ∀ n : ℕ, ‖connectedCorrelation μ n F G‖ ≤ C * (18 * Real.tanh β) ^ n := by
  have hpos : 0 < 18 * Real.tanh β := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact mul_pos (by norm_num) (div_pos (Real.sinh_pos_iff.mpr hβ) (Real.cosh_pos β))
  exact (wilson_spectral_gap_iff_mixed_connected_decay hμ hβ.le hpos).mp
    (wilson_strong_coupling_vacuum_spectrum hβ.le hsmall hμ) F G

end TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer
