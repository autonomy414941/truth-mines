module

public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer.StringTension
public import TruthMines.Core.MeasureTheory.GaugeTheory.Vortex.Thermodynamic
import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonLoopReflection
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# An obstruction to a volume-independent vortex bound for fixed rectangles

Consider the actual periodic SU(2) Wilson law and one nontrivial center
twist. On the strong-coupling strip of the vortex theorem, every fixed
Wilson rectangle eventually exceeds any function of the twist ratio
which is continuous and zero at one. The proof works on growing even
tori with polynomially bounded transverse area. The area fraction in
a Tomboulis--Yaffe type comparison is not fixed in this limit.

The last two theorems show sharp order of the exponent for bounds with
a constant prefactor, uniformly even for rectangles chosen after the box.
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


section Lower

variable {Q : Fin 4 → ℕ} [∀ i, NeZero (Q i)]

private theorem geometric_lower {u : ℕ → ℝ} {b : ℝ} (hb : 0 < b) (h0 : u 0 = 1)
    (h1 : b ≤ u 1) (n : ℕ) (h : ∀ i, i + 2 ≤ n → u (i+1)^2 ≤ u i * u (i+2)) :
    b^n ≤ u n := by
  have hs (i : ℕ) (hi : i+1 ≤ n) : 0 < u i ∧ b * u i ≤ u (i+1) := by
    induction i with
    | zero => simpa [h0]
    | succ i ih =>
      obtain ⟨hx,hy⟩ := ih (by omega)
      have hz := (mul_pos hb hx).trans_le hy
      refine ⟨hz, le_of_mul_le_mul_left ?_ hx⟩
      have ht := mul_le_mul_of_nonneg_right hy hz.le
      linarith only [ht,h i hi]
  have hk (j : ℕ) (hj : j ≤ n) : b^j ≤ u j := by
    induction j with
    | zero => simp [h0]
    | succ j ih =>
      rw [pow_succ']
      exact (mul_le_mul_of_nonneg_left (ih (by omega)) hb.le).trans (hs j hj).2
  exact hk n le_rfl

open StaticCharge

private theorem rectangle_normalize (β : ℝ) (x : Site4D Q) (μ ν : Fin 4) (a b : ℕ) :
    rectangleMean β x μ ν a b = (wilsonExpectation 2 Q β fun U =>
      (rectangleHolonomy U x μ ν a b).1.trace.re) / 2 := by
  simp only [rectangleMean, SU2WilsonBessel.halfTrace, wilsonExpectation, div_mul_eq_mul_div,
    integral_div]
  ring

private theorem rectangle_swap (β : ℝ) (x : Site4D Q) (μ ν : Fin 4) (a b : ℕ) :
    rectangleMean β x μ ν a b = rectangleMean β x ν μ b a := by
  have e (U : GaugeConfig 2 Q) :
      rectangleHolonomy U x μ ν a b = (rectangleHolonomy U x ν μ b a)⁻¹ := by
    unfold rectangleHolonomy
    group
  rw [rectangle_normalize, rectangle_normalize]
  simp only [e, re_trace_sun_inv]

private theorem rectangle_zero (β : ℝ) (x : Site4D Q) (μ ν : Fin 4) (b : ℕ) :
    rectangleMean β x μ ν 0 b = 1 := by
  have ht : SU2WilsonBessel.halfTrace 1 = 1 := by
    norm_num [SU2WilsonBessel.halfTrace]
  have hz := partitionFunction_pos 2 Q β
  simp only [rectangleMean, wilsonExpectation, rectangleHolonomy_width_zero, ht, one_mul]
  exact div_self hz.ne'

private theorem raise_one_side (hβ : 0 ≤ β) (x : Site4D Q) {μ ν : Fin 4}
    (hd : μ ≠ ν) (he : Even (Q μ)) {c : ℝ} (hc : 0 < c) (b : ℕ)
    (h1 : c ≤ rectangleMean β x μ ν 1 b) {a : ℕ} (ha : a+1 ≤ Q μ) :
    c ^ a ≤ rectangleMean β x μ ν a b := by
  refine geometric_lower (u := fun i => rectangleMean β x μ ν i b) hc
    (rectangle_zero β x μ ν b) h1 a (fun i hi => ?_)
  simp only [rectangle_normalize]
  rw [div_pow, div_mul_div_comm, ← sq]
  exact div_le_div_of_nonneg_right
    (wilsonExpectation_rectangle_sq_le hβ hd he x b (by omega)) (sq_nonneg _)

/-- A positive one-plaquette lower bound survives uniformly for all fitting
rectangles on the same torus, with the loop area as exponent. -/
theorem plaquette_power_le_rectangle (hβ : 0 ≤ β) (x : Site4D Q) {μ ν : Fin 4}
    (hd : μ ≠ ν) (he : Even (Q μ)) (he' : Even (Q ν)) {c : ℝ}
    (hc : 0 < c) (h1 : c ≤ rectangleMean β x μ ν 1 1)
    {a b : ℕ} (ha : a+1 ≤ Q μ) (hb : b+1 ≤ Q ν) :
    c ^ (a*b) ≤ rectangleMean β x μ ν a b := by
  rw [Nat.mul_comm, pow_mul]
  refine raise_one_side hβ x hd he (pow_pos hc b) b ?_ ha
  rw [rectangle_swap]
  exact raise_one_side hβ x hd.symm he' hc 1
    (by rw [rectangle_swap]; exact h1) hb

end Lower

open StaticCharge

/-- The compactness estimate is quantitative up to one positive constant
depending on the sequence. There is no choice of a single pure phase. -/
theorem eventually_rectangle_geometric
    (heven : ∀ n i, Even (L n i)) (hL : ∀ i, Tendsto (fun n => L n i) atTop atTop)
    (hβ : 0 < β) (x : SiteZ4) (d : Fin 4) (hd : d ≠ 0) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∀ᶠ n in atTop, ∀ a b : ℕ,
      a+1 ≤ L n d → b+1 ≤ L n 0 →
      q^(a*b) ≤ rectangleMean β (periodicLiftSite (L n) x) d 0 a b := by
  have hp : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
      c < rectangleMean β (periodicLiftSite (L n) x) d 0 1 1 := by
    by_contra! h
    have hf (k : ℕ) : ∃ n : ℕ, k ≤ n ∧
        rectangleMean β (periodicLiftSite (L n) x) d 0 1 1 ≤ 1 / (k+1 : ℝ) := by
      by_contra! hh
      have hle : ∀ᶠ n in atTop,
          1 / (k+1 : ℝ) < rectangleMean β (periodicLiftSite (L n) x) d 0 1 1 :=
        eventually_atTop.mpr ⟨k, hh⟩
      exact h (1 / (k+1 : ℝ)) (by positivity) (hle.mono fun _ hh' => hh'.not_ge)
    choose f hfk hf using hf
    have hft : Tendsto f atTop atTop := tendsto_atTop_mono hfk tendsto_id
    have hu : Tendsto (fun k : ℕ => 1 / (k+1 : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _
        tendsto_natCast_atTop_atTop)
    have hw := fixed_loop_eventually_gt (N := 2) (L := fun k => L (f k))
      (fun k => heven (f k)) (fun i => (hL i).comp hft) hβ x hd 1 1 hu
    obtain ⟨k,hk⟩ := hw.exists
    have hl := hf k
    rw [rectangle_normalize] at hl
    exact hk.not_ge (by simpa using hl)
  obtain ⟨c,hc,hp⟩ := hp
  have hq : 0 < min c (1/2) := lt_min hc (by norm_num)
  refine ⟨_,hq, (min_le_right _ _).trans_lt (by norm_num),?_⟩
  filter_upwards [hp] with n hn a b ha hb
  exact plaquette_power_le_rectangle hβ.le _ hd (heven n d) (heven n 0) hq
    ((min_le_left _ _).trans hn.le) ha hb

/-- Exponential smallness of the odd electric sector in the strong-coupling
strip, with the polynomial transverse multiplicity absorbed. -/
theorem eventually_flux_geometric (d : Fin 4) (hd : d ≠ 0) (hβ : 0 ≤ β)
    (hsmall : β < Real.log (401/400)/2) (p : ℕ)
    (hg : Tendsto (fun n => L n d * L n 0) atTop atTop)
    (ht : ∀ᶠ n in atTop, transverseArea (L n) d ≤ (L n d * L n 0)^p) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ᶠ n in atTop,
      electricFlux (L := L n) β d 0 ≤ ρ ^ (L n d * L n 0) := by
  let v := 400*(Real.exp (2*β)-1)
  have hv : 0 ≤ v := mul_nonneg (by norm_num)
    (sub_nonneg.mpr (Real.one_le_exp (by linarith)))
  obtain ⟨ρ,hρ,hρ'⟩ := exists_between ((area_ratio_lt_one_iff β).mpr hsmall)
  have hr : 0 < ρ := hv.trans_lt hρ
  refine ⟨ρ,hr,hρ',?_⟩
  have hl := (tendsto_pow_const_mul_const_pow_of_lt_one p (div_nonneg hv hr.le)
    ((div_lt_one hr).mpr hρ)).comp hg
  filter_upwards [ht, hl.eventually_lt_const (show (0:ℝ) < 2 by norm_num)] with n hn hx
  let k := L n d * L n 0
  have hk : (transverseArea (L n) d : ℝ) ≤ (k : ℝ)^p := by exact_mod_cast hn
  have hh : 2 * electricFlux (L := L n) β d 0 ≤ (k : ℝ)^p * v^k :=
    (electricFlux_le_area_rate hβ d hd 0).trans (mul_le_mul_of_nonneg_right hk (pow_nonneg hv k))
  change (k : ℝ)^p * (v/ρ)^k < 2 at hx
  rw [div_pow, ← mul_div_assoc, div_lt_iff₀ (pow_pos hr k)] at hx
  exact le_of_mul_le_mul_left (hh.trans hx.le) (by norm_num)

/-- A lower bound for a normalized rectangle forces a positive electric
weight in even periods, by applying the full comparison at one plaquette. -/
private theorem positive_flux_of_plaquette {Q : Fin 4 → ℕ} [∀ i, NeZero (Q i)]
    {d : Fin 4} (hd : d ≠ 0) (he : ∀ i, Even (Q i)) (hβ : 0 ≤ β)
    (x : Site4D Q) (hq : 0 < rectangleMean β x d 0 1 1) :
    0 < electricFlux (L := Q) β d 0 := by
  obtain ⟨H,hH⟩ := he d
  obtain ⟨M,hM⟩ := he 0
  rw [← two_mul] at hH hM
  have hdpos := NeZero.pos (Q d)
  have h0pos := NeZero.pos (Q 0)
  have h := wilsonRectangle_electricFlux hd hH hM hβ x 1 1 (by omega) (by omega)
  simp only [one_mul, pow_one, abs_of_pos hq] at h
  have h' := (pow_pos hq _).trans_le h
  exact pos_of_mul_pos_right
    (pos_of_mul_pos_right h' (pow_nonneg (by norm_num) _)) (by norm_num)

private theorem exponent_bound {q ρ C w x u : ℝ} {a n : ℕ}
    (hq : 0 < q) (hr : 0 < ρ) (hr1 : ρ < 1) (hC : 1 ≤ C)
    (ha : 0 < a) (hu : 0 ≤ u) (hw : q ^ a ≤ w) (hx : 0 < x)
    (hx' : x ≤ ρ ^ n) (h : w ≤ C * x ^ u) :
    u * n ≤ ((Real.log C - Real.log q) / (-Real.log ρ)) * a := by
  have h0 : 0 < C := zero_lt_one.trans_le hC
  have hm := Real.log_le_log (pow_pos hq _) (hw.trans h)
  rw [Real.log_mul h0.ne' (Real.rpow_pos_of_pos hx _).ne',
    Real.log_rpow hx, Real.log_pow] at hm
  have h2 := Real.log_le_log hx hx'
  rw [Real.log_pow] at h2
  have h3 := mul_le_mul_of_nonneg_left h2 hu
  have h4 := mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ a by exact_mod_cast ha)
    (Real.log_nonneg hC)
  rw [div_mul_eq_mul_div, le_div_iff₀ (neg_pos.mpr (Real.log_neg hr hr1))]
  linarith only [hm, h3, h4]

/-- Sharp order of a possible electric-flux exponent. For each fixed
prefactor at least one, even if the rectangle and the exponent are chosen
after seeing the box, the exponent is at most a constant times the area
fraction. The constant is independent of both side lengths and volume. -/
theorem area_fraction_necessary
    (heven : ∀ n i, Even (L n i)) (hL : ∀ i, Tendsto (fun n => L n i) atTop atTop)
    (hβ : 0 < β) (hsmall : β < Real.log (401/400)/2)
    (d : Fin 4) (hd : d ≠ 0) (p : ℕ)
    (ht : ∀ᶠ n in atTop, transverseArea (L n) d ≤ (L n d * L n 0)^p)
    (x : SiteZ4) {C : ℝ} (hC : 1 ≤ C) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in atTop, ∀ a b : ℕ, 0 < a → 0 < b →
      a+1 ≤ L n d → b+1 ≤ L n 0 → ∀ u : ℝ, 0 ≤ u →
      rectangleMean β (periodicLiftSite (L n) x) d 0 a b ≤
        C * (electricFlux (L := L n) β d 0) ^ u →
      u * ((L n d : ℝ) * L n 0) ≤ B * ((a : ℝ)*b) := by
  have hg : Tendsto (fun n => L n d * L n 0) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_right _ (NeZero.pos _)) (hL d)
  obtain ⟨q,hq,hq1,hw⟩ := eventually_rectangle_geometric heven hL hβ x d hd
  obtain ⟨ρ,hr,hr1,hx⟩ := eventually_flux_geometric d hd hβ.le hsmall p hg ht
  have hB := div_pos (sub_pos.mpr ((Real.log_neg hq hq1).trans_le (Real.log_nonneg hC)))
    (neg_pos.mpr (Real.log_neg hr hr1))
  refine ⟨_,hB,?_⟩
  filter_upwards [hw,hx] with n hn hm a b ha hb ha' hb' u hu h
  have hw1 := hn 1 1 (by omega) (by omega)
  have hx0 := positive_flux_of_plaquette hd (heven n) hβ.le _ ((pow_pos hq _).trans_le hw1)
  simpa only [Nat.cast_mul] using exponent_bound hq hr hr1 hC (Nat.mul_pos ha hb) hu
    (hn a b ha' hb') hx0 hm h


/-- Converse at the level of order. The exponent equal to the area
fraction works with a fixed prefactor, throughout the nonnegative
coupling range. The underlying two-step theorem has a sharper prefactor. -/
theorem area_fraction_sufficient {Q : Fin 4 → ℕ} [∀ i, NeZero (Q i)]
    {d : Fin 4} (hd : d ≠ 0) (he : ∀ i, Even (Q i)) (hβ : 0 ≤ β) (x : Site4D Q)
    {a b : ℕ} (ha : 2*a ≤ Q d) (hb : 2*b ≤ Q 0) :
    |rectangleMean β x d 0 a b| ≤ 4 * (electricFlux (L := Q) β d 0) ^
      (((a : ℝ)*b) / ((Q d : ℝ) * Q 0)) := by
  obtain ⟨H,hH⟩ := he d
  obtain ⟨M,hM⟩ := he 0
  rw [← two_mul] at hH hM
  have hv := electricFlux_boundary_sq hM β d hd 0 (fun _ => 0) continuous_const
    (by simp) (by simp) (by simp) (by simp)
  have hf : 0 ≤ electricFlux (L := Q) β d 0 :=
    nonneg_of_mul_nonneg_right ((sq_nonneg _).trans hv) (by norm_num : (0:ℝ)<4)
  have hw := wilsonRectangle_electricFlux hd hH hM hβ x a b (by omega) (by omega)
  rw [← hH, ← hM, mul_pow, ← mul_assoc, ← pow_add] at hw
  have hA : 0 < Q d * Q 0 := Nat.mul_pos (NeZero.pos _) (NeZero.pos _)
  have hc : a * Q 0 + a * b ≤ Q d * Q 0 := by
    apply le_trans _ (Nat.mul_le_mul_right _ ha)
    rw [two_mul, add_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
  apply le_of_pow_le_pow_left₀ hA.ne' (mul_nonneg (by norm_num) (Real.rpow_nonneg hf _))
  rw [mul_pow, ← Real.rpow_natCast ((electricFlux (L := Q) β d 0) ^ (_:ℝ)),
    ← Real.rpow_mul hf, Nat.cast_mul,
    div_mul_cancel₀ _ (show (Q d : ℝ) * Q 0 ≠ 0 by exact_mod_cast hA.ne'),
    ← Nat.cast_mul, Real.rpow_natCast]
  exact hw.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hc)
    (pow_nonneg hf _))

end WilsonScreening
