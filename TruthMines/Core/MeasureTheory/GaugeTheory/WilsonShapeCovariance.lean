module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonShapeGap
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTestBounds
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Thermal.Covariance

/-!
# Connected Wilson bounds with a volume-independent prefactor

The one-shape test controls all large cubes, odd and even periods and
all spatial words. At separations up to one quarter of the period the
exponent is the full one delivered by the trace estimate. For larger
fitting separations one may keep the exponent at that quarter.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonShapeTwo

open WilsonThermal
open Filter
open scoped Topology

private theorem root_bill {D F B x y : ℝ} (hD : 0 ≤ D) (hF : F ≤ (2*B)^4)
    (hx : 0 ≤ x) (hu : D ≤ x^4) (hy : 0 ≤ y) (hy' : y ≤ 2*B^2) :
    Real.sqrt (Real.sqrt (D*F)*y) ≤ 3*x*B^2 := by
  have hi : Real.sqrt (D*F) ≤ 4*x^2*B^2 := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity, ?_⟩
    exact ((mul_le_mul_of_nonneg_left hF hD).trans
      (mul_le_mul_of_nonneg_right hu (by positivity))).trans_eq (by ring)
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity, (mul_le_mul hi hy' hy (by positivity)).trans ?_⟩
  linarith only [mul_nonneg (sq_nonneg x) (show 0 ≤ B^4 by positivity)]

variable {N t L p w n k : ℕ} [NeZero t] [NeZero L] [NeZero p]
    {β q r : ℝ} {hβ : 0 ≤ β}

theorem Anchor.covariance (h : Anchor N hβ L q) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hp : L ≤ p) (hw : 4*w < p) (hn : 2*w + 2*n < p)
    (hk : k ≤ n) (hk' : 4*k ≤ p) (X : SpatialTest (axes L L L) N w) :
    ‖X.connectedMoment β p n‖ ≤ 7*q^k*X.cap^2 := by
  let T := transfer N (axes L L L) hβ
  have hd : T.defect p ≤ q^p := by
    rw [to_ratio]
    exact h.long hq hq' hp
  have hu := T.covariance_bound hw hn hq hd (X.op β)
  rw [X.covariance_eq hβ (by omega : 2*w+n < p),
    X.covariance_eq hβ (by omega : 2*w+0 < p), X.fourth_eq hβ hw, X.covariance_eq hβ hn] at hu
  have hb : T.defect p ≤ (q^k)^4 := by
    rw [← pow_mul, Nat.mul_comm]
    exact hd.trans (pow_le_pow_of_le_one hq hq' hk')
  have hd0 := T.defect_nonneg (NeZero.pos p)
  have ht : T.defect p + q^n ≤ 2*q^k := by
    rw [two_mul]
    exact add_le_add (hd.trans (pow_le_pow_of_le_one hq hq' (by omega)))
      (pow_le_pow_of_le_one hq hq' hk)
  apply hu.trans
  have hf := root_bill hd0 (X.fourth_bound β hw) (pow_nonneg hq k) hb (norm_nonneg _)
    (X.connected_bound β hn)
  exact (add_le_add (mul_le_mul ht (X.connected_bound β (by omega : 2*w+0 < p))
    (norm_nonneg _) (by positivity)) hf).trans_eq (by ring)

theorem covariance_exp (hβ : 0 ≤ β) (h : seam N β t ≤ 0.03)
    (hr : 0 ≤ r) (ht : r*(t:ℝ) ≤ 0.0158) (hL : 2*t ≤ L)
    (hp : L ≤ p) (hw : 4*w < p) (hn : 2*w + 2*n < p) (hf : 4*n ≤ p)
    (X : SpatialTest (axes L L L) N w) :
    ‖X.connectedMoment β p n‖ ≤ 7*Real.exp (-r*n)*X.cap^2 := by
  rw [mul_comm (-r), Real.exp_nat_mul]
  exact (all_rate hβ h hr ht hL).covariance (Real.exp_pos _).le
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hr)) hp hw hn le_rfl hf X

/-- Applicable to every thermodynamic accumulation point. A constant
coupling and a common uniform rate on a compact window are both allowed.
No limit of the spatial operators is assumed. -/
theorem infinite_covariance {I : Type*} {l : Filter I} [l.NeBot]
    {L p w t : I → ℕ} [∀ i, NeZero (L i)] [∀ i, NeZero (p i)] [∀ i, NeZero (t i)]
    {b : I → ℝ} {C : ℝ} (X : ∀ i, SpatialTest (axes (L i) (L i) (L i)) N (w i))
    (hr : 0 < r)
    (h : ∀ᶠ i in l, 0 ≤ b i ∧ seam N (b i) (t i) ≤ 0.03 ∧
      r*↑(t i) ≤ 0.0158 ∧ 2*t i ≤ L i ∧ L i ≤ p i ∧ 4*w i < p i ∧ (X i).cap ≤ C)
    (hp : Tendsto p l atTop)
    {c : ℂ} (hc : Tendsto (fun i => (X i).connectedMoment (b i) (p i) n) l (𝓝 c)) :
    ‖c‖ ≤ 7*Real.exp (-r*n)*C^2 := by
  apply le_of_tendsto hc.norm
  filter_upwards [h, hp.eventually (eventually_ge_atTop (4*n))] with i hi hpi
  obtain ⟨hb, hs, ht, hL, hfit, hw, hC⟩ := hi
  exact (covariance_exp hb hs hr.le ht hL hfit hw (by omega : 2*w i+2*n < p i) hpi
    (X i)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (X i).cap_nonneg hC _) (by positivity))

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonShapeTwo
