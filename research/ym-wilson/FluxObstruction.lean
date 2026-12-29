module

public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer.StringTension
public import TruthMines.Core.MeasureTheory.GaugeTheory.Vortex.Thermodynamic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# An obstruction to a volume-independent vortex bound for fixed rectangles

Consider the actual periodic SU(2) Wilson law and one nontrivial center
twist. On the strong-coupling strip of the vortex theorem, every fixed
nondegenerate loop eventually exceeds any function of the twist ratio
which is continuous and zero at one. The proof works on growing even
tori with polynomially bounded transverse area. The area fraction in
a Tomboulis--Yaffe type comparison is not fixed in this limit.
-/

@[expose] public section

open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.MeasureTheory.GaugeTheory.CenterFlux
open TruthMines.Core.MeasureTheory.GaugeTheory.CenterFlux.Vortex
open TruthMines.YangMills4DPlaquetteCorrelationLength
open TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer
open Filter MeasureTheory Topology

noncomputable section

namespace WilsonScreening

variable {N : ℕ} {β : ℝ} {L : ℕ → Fin 4 → ℕ}

/-- The normalized trace on a fixed periodic rectangle is a bounded continuous
test of the lifted Wilson measure. -/
theorem fixed_loop_limit {P : ProbabilityMeasure (InfiniteGaugeConfig N)}
    (hpos : ∀ k ν, NeZero (L k ν))
    (hlim : Tendsto (fun k => @wilsonPeriodicProbMeasure N (L k) (hpos k) β) atTop (𝓝 P))
    (x : SiteZ4) (μ ν : Fin 4) (a b : ℕ) :
    Tendsto (fun k => (@wilsonExpectation N (L k) (hpos k) β fun U =>
      (rectangleHolonomy U (periodicLiftSite (L k) x) μ ν a b).1.trace.re) / (N : ℝ))
      atTop (𝓝 (wilsonLoopMean P x μ ν a b)) := by
  rw [wilsonLoopMean, integral_div]
  have hc : Continuous fun ω : InfiniteGaugeConfig N =>
      (rectangleHolonomyZ4 ω x μ ν a b).1.trace.re :=
    Complex.continuous_re.comp (continuous_trace_rectangleHolonomyZ4 x μ ν a b)
  apply Tendsto.div_const
  refine ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim)
    (BoundedContinuousFunction.mkOfCompact ⟨_, hc⟩)).congr fun k => ?_
  have := hpos k
  refine (integral_wilsonPeriodicProbMeasure β hc).trans ?_
  simp only [rectangleHolonomyZ4_periodicLiftConfig]

/-- This finite-volume consequence of positivity in all periodic limit states
does not require a unique thermodynamic limit. -/
theorem fixed_loop_eventually_gt [NeZero N] [hpos : ∀ n i, NeZero (L n i)]
    (heven : ∀ n i, Even (L n i)) (hL : ∀ i, Tendsto (fun n => L n i) atTop atTop)
    (hβ : 0 < β) (x : SiteZ4) {μ ν : Fin 4} (hm : μ ≠ ν) (a b : ℕ)
    {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0)) :
    ∀ᶠ n in atTop, u n < (wilsonExpectation N (L n) β fun U =>
      (rectangleHolonomy U (periodicLiftSite (L n) x) μ ν a b).1.trace.re) / (N : ℝ) := by
  by_contra hh
  rw [eventually_atTop] at hh
  push Not at hh
  choose f hf hw using hh
  have ht : Tendsto f atTop atTop := tendsto_atTop_mono hf tendsto_id
  have hs : IsSeqCompact (Set.univ : Set (ProbabilityMeasure (InfiniteGaugeConfig N))) :=
    isCompact_univ.isSeqCompact
  obtain ⟨P, _, φ, hφ, hp⟩ := hs (fun n => Set.mem_univ
    (@wilsonPeriodicProbMeasure N (L (f n)) (hpos (f n)) β))
  have hseq : Tendsto (f ∘ φ) atTop atTop := ht.comp hφ.tendsto_atTop
  have hP : IsEvenPeriodicLimit N β P :=
    ⟨fun j => L (f (φ j)), fun j => hpos (f (φ j)), fun j => heven (f (φ j)),
      fun i => (hL i).comp hseq, hp⟩
  have hc := fixed_loop_limit (L := fun j => L (f (φ j))) (P := P) (β := β)
    (fun j => hpos (f (φ j))) hp x μ ν a b
  apply (wilsonLoopMean_pos hP hβ x hm a b).not_ge
  apply le_of_tendsto_of_tendsto hc (hu.comp hseq)
  exact Eventually.of_forall fun j => hw (φ j)

variable [∀ n i, NeZero (L n i)]

/-- A continuous penalty vanishing at twist ratio one cannot be a
uniform upper bound for fixed rectangles of the actual SU(2) theory. -/
theorem fixed_loop_gt_penalty
    (heven : ∀ n i, Even (L n i)) (hL : ∀ i, Tendsto (fun n => L n i) atTop atTop)
    (hβ : 0 < β) (hsmall : β < Real.log (401/400)/2)
    (d : Fin 4) (hd : d ≠ 0) (p : ℕ)
    (ht : ∀ᶠ n in atTop, transverseArea (L n) d ≤ (L n d * L n 0)^p)
    (x : SiteZ4) (a b : ℕ) {F : ℝ → ℝ} (hF : ContinuousAt F 1) (h1 : F 1 = 0) :
    ∀ᶠ n in atTop, F (twistRatio (L := L n) β d) < (wilsonExpectation 2 (L n) β fun U =>
      (rectangleHolonomy U (periodicLiftSite (L n) x) d 0 a b).1.trace.re) / (2 : ℝ) := by
  have hg : Tendsto (fun n => L n d * L n 0) atTop atTop := by
    apply tendsto_atTop_mono _ (hL d)
    intro n
    exact Nat.le_mul_of_pos_right _ (NeZero.pos _)
  have hu := hF.tendsto.comp (twistRatio_tendsto_one d hd hβ.le hsmall p hg ht)
  rw [h1] at hu
  simpa only [Nat.cast_ofNat, Function.comp_apply] using
    fixed_loop_eventually_gt (N := 2) heven hL hβ x hd a b hu


/-- A concrete family of even four-tori with all periods at least four. -/
def cube (n : ℕ) (_ : Fin 4) : ℕ := 2 * (n + 2)

instance cube_neZero (n : ℕ) (i : Fin 4) : NeZero (cube n i) := ⟨by unfold cube; omega⟩

/-- Failure of the proposed first inequality in (95) of Zenodo 25553051,
even with a fixed rectangle, ordinary Wilson coupling and isotropic boxes.
Here the stack is at coordinates zero in the 0,3 plane. -/
theorem twist_fraction_lt_rectangle
    (hβ : 0 < β) (hsmall : β < Real.log (401/400)/2) (a b : ℕ) :
    ∀ᶠ n in atTop, (1 - twistRatio (L := cube n) β 3) / (1 + twistRatio (L := cube n) β 3) <
      StaticCharge.rectangleMean β (periodicLiftSite (cube n) 0) 3 0 a b := by
  have he (n : ℕ) (i : Fin 4) : Even (cube n i) := even_two_mul _
  have hl (i : Fin 4) : Tendsto (fun n => cube n i) atTop atTop :=
    tendsto_atTop_mono (fun n => by unfold cube; dsimp only [id]; omega) tendsto_id
  have ht : ∀ᶠ n in atTop, transverseArea (cube n) 3 ≤ (cube n 3 * cube n 0)^1 := by
    have hc : Fintype.card {i : Fin 4 // i ≠ 0 ∧ i ≠ 3} = 2 := by decide
    apply Eventually.of_forall
    intro n
    simp [transverseArea, cube, hc, pow_two]
  let F (z : ℝ) := (1 - z) / (1 + z)
  have hF : ContinuousAt F 1 := (continuousAt_const.sub continuousAt_id).div
    (continuousAt_const.add continuousAt_id) (by norm_num)
  have h := fixed_loop_gt_penalty he hl hβ hsmall 3 (by decide) 1 ht 0 a b hF
    (by simp [F])
  filter_upwards [h] with n hn
  apply lt_of_lt_of_eq hn
  simp only [StaticCharge.rectangleMean, SU2WilsonBessel.halfTrace, wilsonExpectation,
    div_mul_eq_mul_div, integral_div]
  ring

end WilsonScreening
