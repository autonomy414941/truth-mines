module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonShapeCovariance

/-!
# Exponential decay for distinct spatial Wilson tests

Polarize on equal-width slabs. Both the mixed expectation and the
subtracted product of means are on the original periodic Wilson law.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonThermal.SpatialTest

open WilsonShapeTwo
open scoped ComplexConjugate
open Filter
open scoped Topology

variable {N w : ℕ} {S : Fin 3 → ℕ} [∀ j, NeZero (S j)]

def combine (X Y : SpatialTest S N w) (z : ℂ) : SpatialTest S N w where
  Index := X.Index ⊕ Y.Index
  coef := Sum.elim X.coef (fun i => z * Y.coef i)
  word := Sum.elim X.word Y.word
  width i := by cases i with
    | inl j => exact X.width j
    | inr j => exact Y.width j

theorem cap_combine (X Y : SpatialTest S N w) (z : ℂ) :
    (X.combine Y z).cap = X.cap + ‖z‖ * Y.cap := by
  unfold cap combine
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, norm_mul,
    Finset.mul_sum, mul_assoc]

variable (β : ℝ) (p : ℕ) [NeZero p]

theorem expect_combine (X Y : SpatialTest S N w) (z : ℂ) :
    (X.combine Y z).expect β p = X.expect β p + z * Y.expect β p := by
  unfold expect combine
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Finset.mul_sum, mul_assoc]

def joint (X Y : SpatialTest S N w) (n : ℕ) : ℂ :=
  ∑ i, ∑ j, star (X.coef i) * Y.coef j *
    ((((X.word i).reflect.join (Word.free n)).join (Y.word j)).expectation β p)

def cross (X Y : SpatialTest S N w) (n : ℕ) : ℂ :=
  joint β p X Y n - conj (X.expect β p) * Y.expect β p

theorem self (X : SpatialTest S N w) (n : ℕ) :
    cross β p X X n = X.connectedMoment β p n := by
  rw [cross, connectedMoment, Complex.conj_mul']
  congr 1
  unfold joint expect pair
  simp only [Fintype.sum_prod_type]

theorem cross_combine (X Y : SpatialTest S N w) (n : ℕ) (z : ℂ) :
    (X.combine Y z).connectedMoment β p n =
      X.connectedMoment β p n + z * cross β p X Y n +
      conj z * cross β p Y X n + conj z * z * Y.connectedMoment β p n := by
  have hj : joint β p (X.combine Y z) (X.combine Y z) n =
      joint β p X X n + z * joint β p X Y n +
      conj z * joint β p Y X n + conj z*z*joint β p Y Y n := by
    unfold joint combine
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Complex.star_def, map_mul, Finset.mul_sum, Finset.sum_add_distrib]
    simp only [mul_left_comm, mul_assoc, mul_comm]
    ring
  simp only [← self, cross, hj, expect_combine, map_add, map_mul]
  ring

theorem polarize (X Y : SpatialTest S N w) (n : ℕ) :
    4 * cross β p X Y n =
      ((X.combine Y 1).connectedMoment β p n - (X.combine Y (-1)).connectedMoment β p n) -
      Complex.I * ((X.combine Y Complex.I).connectedMoment β p n -
        (X.combine Y (-Complex.I)).connectedMoment β p n) := by
  simp only [cross_combine, map_neg, map_one, Complex.conj_I]
  linear_combination 2 * (cross β p X Y n - cross β p Y X n) * Complex.I_sq

variable {β p} {t L n k : ℕ} [NeZero t] [NeZero L] {q : ℝ} {hβ : 0 ≤ β}

theorem mixed (h : Anchor N hβ L q) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hp : L ≤ p) (hw : 4*w < p) (hn : 2*w + 2*n < p)
    (hk : k ≤ n) (hk' : 4*k ≤ p) (X Y : SpatialTest (axes L L L) N w) :
    ‖cross β p X Y n‖ ≤ 7*q^k*(X.cap+Y.cap)^2 := by
  let C := 7*q^k*(X.cap+Y.cap)^2
  have hb (z : ℂ) (hz : ‖z‖ = 1) : ‖(X.combine Y z).connectedMoment β p n‖ ≤ C := by
    simpa only [cap_combine, hz, one_mul] using h.covariance hq hq' hp hw hn hk hk' (X.combine Y z)
  have hd (u v : ℂ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
      ‖(X.combine Y u).connectedMoment β p n - (X.combine Y v).connectedMoment β p n‖ ≤
        C+C :=
    (norm_sub_le _ _).trans (add_le_add (hb u hu) (hb v hv))
  have he := congrArg norm (polarize β p X Y n)
  rw [norm_mul, show ‖(4:ℂ)‖ = 4 by norm_num] at he
  have ha := he.trans_le (norm_sub_le _ _)
  rw [norm_mul, Complex.norm_I, one_mul] at ha
  change _ ≤ C
  linarith only [ha, hd 1 (-1) norm_one (by simp),
    hd Complex.I (-Complex.I) Complex.norm_I (by simp)]

/-- Every common cluster point of the two pointed Wilson integrals
and their product of means satisfies this bound. -/
theorem mixed_limit {I : Type*} {l : Filter I} [l.NeBot]
    {L p w : I → ℕ} [∀ i, NeZero (L i)] [∀ i, NeZero (p i)]
    {b : I → ℝ} (hb : ∀ i, 0 ≤ b i) {C : ℝ}
    (X Y : ∀ i, SpatialTest (axes (L i) (L i) (L i)) N (w i))
    (hq : 0 ≤ q) (hq' : q ≤ 1)
    (h : ∀ᶠ i in l, Anchor N (hb i) (L i) q ∧ L i ≤ p i ∧ 4*w i < p i ∧
      (X i).cap + (Y i).cap ≤ C)
    (hp : Tendsto p l atTop) {c : ℂ}
    (hc : Tendsto (fun i => cross (b i) (p i) (X i) (Y i) n) l (𝓝 c)) :
    ‖c‖ ≤ 7*q^n*C^2 := by
  apply le_of_tendsto hc.norm
  filter_upwards [h,hp.eventually (eventually_ge_atTop (4*n))] with i hi hpi
  obtain ⟨ha,hl,hw,hc⟩ := hi
  have hu := mixed ha hq hq' hl hw (by omega : 2*w i+2*n < p i) le_rfl hpi (X i) (Y i)
  exact hu.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (add_nonneg (X i).cap_nonneg (Y i).cap_nonneg) hc _) (by positivity))

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonThermal.SpatialTest
