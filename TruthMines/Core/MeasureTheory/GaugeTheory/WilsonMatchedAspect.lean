module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonAspectExit
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonBalancedExit
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonShapeCovariance

/-!
# A matched multiplicative comparison on rectangular Wilson boxes

This specializes the changing-aspect estimate to a cyclic triple of
auxiliary slabs or to arithmetic mean gates on two cuts. Only the
original Wilson transfer is used for the gap and the covariance.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory

open WilsonShapeTwo WilsonThermal WilsonSlabExit BalancedSeam
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.SlabTriangle

namespace WilsonBallBridge.Geometry

/-- A terminal geometry with rate times the short time equal to
three times the rate times the unit of length. -/
def triple : Geometry := ⟨3,4,by decide,by decide,Real.log (1.004975^2),0.01656,by norm_num⟩

theorem valid_triple : triple.Valid := by
  intro N β s _ hβ h r hr hrs L _ hL
  change Real.log (ratio N β (3*s) (4*s) (4*s) (4*s)) ≤ Real.log (1.004975^2) at h
  have hf := (Real.log_le_log_iff (ratio_pos _ _ _ _ _ _) (by norm_num)).mp h
  change r * ↑(3*s) ≤ 0.01656 at hrs
  apply Aspect.criterion_all hβ hf hr _ hL
  push_cast at hrs ⊢
  linarith only [hrs]

end WilsonBallBridge.Geometry

namespace MatchedAspect

open WilsonBallBridge.Geometry

variable {N s L p n w : ℕ} [NeZero s] [NeZero L] [NeZero p]
    {β r x f : ℝ} {Q : Pair}

/-- The test is on time lengths 3s and 6s at common spatial side 4s. -/
def Test (N : ℕ) (β : ℝ) (s : ℕ) [NeZero s] : Prop :=
  ratio N β (3*s) (4*s) (4*s) (4*s) ≤ 1.004975^2

theorem Test.of_match (hm : Match (triple.pair N β s) Q f)
    (hr : Q.small^2 / Q.big ≤ x) (hb : x * Real.exp f ≤ 1.004975^2) : Test N β s := by
  have he := Real.exp_le_exp.mpr hm.transport
  unfold Pair.excess at he
  rw [Real.exp_add, Real.exp_log (div_pos (pow_pos (Pair.s _) _) (Pair.b _)),
    Real.exp_log (div_pos (pow_pos Q.s _) Q.b)] at he
  exact he.trans ((mul_le_mul_of_nonneg_right hr (Real.exp_pos _).le).trans hb)

theorem Test.of_trial {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {T : H →L[ℂ] H} {e : H} {l : ℝ} (hm : Match (triple.pair N β s) Q f)
    (h : Triangle Q T e l) (hx : 0 ≤ x)
    (hc : centered T e Q.small ≤ x * trial T e ^ 3)
    (hb : (1+x)^2 * Real.exp f ≤ 1.004975^2) : Test N β s :=
  .of_match hm (h.ratio hx hc) hb

/-- A signed normalized cubic contrast of 1/2000, with an additional
0.0019 on twice the short minus the long logarithm. -/
theorem Test.of_contrast {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {T : H →L[ℂ] H} {e : H} {l : ℝ} (hm : Match (triple.pair N β s) Q f)
    (h : Triangle Q T e l)
    (hc : centered T e Q.small ≤ (1/2000) * Triangle.unsigned T e Q.small)
    (hf : f ≤ 0.0019) : Test N β s := by
  apply Test.of_match hm
    (h.contrast (by norm_num) (by norm_num) hc (by norm_num : 8*(1/2000:ℝ) ≤
      (8/1999)*(1-1/2000)))
  have hx := (Real.exp_le_exp.mpr hf).trans
    (Real.exp_bound' (x := 0.0019) (by norm_num) (by norm_num) (n := 4) (by decide))
  apply (mul_le_mul_of_nonneg_left hx (sq_nonneg _)).trans
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem Test.of_gates {X : Type*} [MeasurableSpace X] {μ : _root_.MeasureTheory.Measure X}
    {F G F' G' : X → ℝ} {c d : ℝ} (hm : Match (triple.pair N β s) Q f)
    (h : Four μ F G F' G' (Q.small^2) Q.big) (hc : 0 < c) (hd : 0 < d)
    (hx : x < 1) (hcov : relative μ F G (gate F F' c) (gate G G' d) ≤ x)
    (hb : (1+x)/(1-x) * Real.exp f ≤ 1.004975^2) : Test N β s :=
  .of_match hm (h.ratio hc hd hx hcov) hb

theorem Test.anchor (h : Test N β s) (hβ : 0 ≤ β)
    (hr : 0 ≤ r) (hs : r*(s:ℝ) ≤ 0.00552) (hL : 6*s ≤ L) :
    Anchor N hβ L (Real.exp (-r)) := by
  apply Aspect.criterion_all hβ h hr _ (by omega)
  push_cast
  linarith only [hs]

theorem Test.spectrum (h : Test N β s) (hβ : 0 ≤ β)
    (hr : 0 < r) (hs : r*(s:ℝ) ≤ 0.00552) (hL : 6*s ≤ L) (hp : L ≤ p) :
    Separated N hβ L L L (Real.exp (-r)) ∧ Real.exp (-r) < 1 ∧
    ratio N β p L L L - 1 ≤ Real.exp (-r*p) := by
  have a := h.anchor hβ hr.le hs hL
  have hq := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hr)
  refine ⟨a.separated (Real.exp_pos _).le, hq, ?_⟩
  rw [mul_comm, Real.exp_nat_mul]
  exact a.long (Real.exp_pos _).le hq.le hp

theorem Test.covariance (h : Test N β s) (hβ : 0 ≤ β)
    (hr : 0 ≤ r) (hs : r*(s:ℝ) ≤ 0.00552) (hL : 6*s ≤ L)
    (hp : L ≤ p) (hw : 4*w < p) (hn : 2*w + 2*n < p) (hf : 4*n ≤ p)
    (X : SpatialTest (axes L L L) N w) :
    ‖X.connectedMoment β p n‖ ≤ 7*Real.exp (-r*n)*X.cap^2 := by
  rw [mul_comm (-r), Real.exp_nat_mul]
  exact (h.anchor hβ hr hs hL).covariance (Real.exp_pos _).le
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hr)) hp hw hn le_rfl hf X

end MatchedAspect

end TruthMines.Core.MeasureTheory.GaugeTheory
