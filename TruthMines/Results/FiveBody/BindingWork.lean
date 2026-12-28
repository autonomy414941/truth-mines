module

public import TruthMines.Results.FiveBody.Binding
public import TruthMines.Results.FiveBody.Change

/-!
# Integrated work forced by a binding threshold crossing

On a terminal interval where the binding is at least v²/2 and each
exterior body is at distance at least A/v² from the binary center,
one crossing forces an integral of order v⁶. The size required of A
is independent of v.
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

variable {ι : Type*} [Fintype ι]

lemma continuous_work {w : ι → ℝ} {y u : ℝ → ι → Space} {s : Set ℝ}
    (hy : ∀ i, ContinuousOn (fun t => y t i) s)
    (hu : ∀ i, ContinuousOn (fun t => u t i) s)
    (hn : ∀ t ∈ s, ∀ i, y t i ≠ 0) : ContinuousOn (fun t => work w (y t) (u t)) s := by
  apply continuousOn_finsetSum
  intro i _
  exact continuousOn_const.mul ((hu i).norm.div ((hy i).norm.pow 4)
    (fun t ht => pow_ne_zero _ (norm_ne_zero_iff.mpr (hn t ht i))))

namespace PairMass
variable (m : PairMass) (w : ι → ℝ)

def hardRadius : ℝ := 2*(m.a*m.b)

lemma hardRadius_pos : 0 < m.hardRadius := mul_pos (by norm_num) (mul_pos m.ha m.hb)

lemma hard_bound {v : ℝ} (hv : 0 < v) {x z : Space}
    (h : m.energy x z ≤ -(v^2/2)) : ‖x‖ ≤ m.hardRadius/v^2 := by
  refine (m.radius_of_binding (by positivity) h).trans_eq ?_
  unfold hardRadius
  ring

lemma hard_bias (hw : ∀ i, 0 ≤ w i) {v A : ℝ} (hv : 0 < v) (ha : 0 < A)
    (h₁ : m.hardRadius ≤ A/2)
    (h₂ : (∑ i, w i) * (m.total * (3 * m.hardRadius^2 / A^3)) ≤ 1/8)
    {x : Space} {y : ι → Space} (hx : ‖x‖ ≤ m.hardRadius/v^2)
    (hy : ∀ i, A/v^2 ≤ ‖y i‖) : |m.bias w x y| ≤ v^2/8 := by
  have hh : ‖x‖ ≤ A/v^2/2 := hx.trans (by rw [div_right_comm A]; gcongr)
  refine (m.bias_bound w hw (by positivity) hh hy).trans ?_
  have hsum : 0 ≤ ∑ i, w i := Finset.sum_nonneg fun i _ => hw i
  have ht := m.total_pos
  calc
    _ ≤ (∑ i, w i) * (m.total * (3 * (m.hardRadius/v^2)^2 / (A/v^2)^3)) := by gcongr
    _ = ((∑ i, w i) * (m.total * (3 * m.hardRadius^2 / A^3))) * v^2 := by field_simp
    _ ≤ (1/8)*v^2 := mul_le_mul_of_nonneg_right h₂ (sq_nonneg _)
    _ = _ := by ring

/-- All external masses enter the work integral linearly. This includes
the case where one of them is itself part of a second close pair. -/
theorem crossing_work (hw : ∀ i, 0 ≤ w i) {v A : ℝ} (hv : 0 < v) (ha : 0 < A)
    (h₁ : m.hardRadius ≤ A/2)
    (h₂ : (∑ i, w i) * (m.total * (3 * m.hardRadius^2 / A^3)) ≤ 1/8)
    {a b : ℝ} (hab : a ≤ b) {x z : ℝ → Space} {y u : ℝ → ι → Space}
    (hx : ∀ t ∈ Icc a b, HasDerivAt x (z t) t)
    (hz : ∀ t ∈ Icc a b,
      HasDerivAt z (m.acceleration (x t) (m.externalForce w (x t) (y t))) t)
    (hy : ∀ t ∈ Icc a b, ∀ i, HasDerivAt (fun s => y s i) (u t i) t)
    (hu : ∀ i, ContinuousOn (fun t => u t i) (Icc a b))
    (hn : ∀ t ∈ Icc a b, x t ≠ 0) (hd : ∀ t ∈ Icc a b, ∀ i, A/v^2 ≤ ‖y t i‖)
    (he : ∀ t ∈ Icc a b, m.energy (x t) (z t) ≤ -(v^2/2))
    (he₁ : m.energy (x a) (z a) = -(v^2/2)) (he₂ : m.energy (x b) (z b) = -(v^2)) :
    v^6 ≤ (152 * m.total * m.hardRadius^2) * ∫ t in a..b, work w (y t) (u t) := by
  let F (t : ℝ) := m.energy (x t) (z t) + m.bias w (x t) (y t)
  have hr t ht := m.hard_bound hv (he t ht)
  have hb t ht := m.hard_bias w hw hv ha h₁ h₂ (hr t ht) (hd t ht)
  have low : v^2/4 ≤ ‖F b - F a‖ := by
    rw [Real.norm_eq_abs]
    refine le_trans ?_ (neg_le_abs _)
    unfold F
    rw [he₁,he₂]
    linarith [(abs_le.mp (hb a (left_mem_Icc.mpr hab))).1,
      (abs_le.mp (hb b (right_mem_Icc.mpr hab))).2]
  have hny : ∀ t ∈ Icc a b, ∀ i, y t i ≠ 0 :=
    fun t ht i => norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (hd t ht i))
  have hc := continuous_work (w := w)
    (fun i t ht => (hy t ht i).continuousAt.continuousWithinAt) hu hny
  have high : ‖F b - F a‖ ≤ ∫ t in a..b,
      (38*m.total*(m.hardRadius/v^2)^2)*work w (y t) (u t) := by
    apply change_le_integral hab (continuousOn_const.mul hc)
    intro t ht
    have hh : ∀ i, ‖x t‖ ≤ ‖y t i‖/2 := by
      intro i
      refine (hr t ht).trans (le_trans ?_ (div_le_div_of_nonneg_right (hd t ht i) (by norm_num)))
      rw [div_right_comm A]
      gcongr
    refine ⟨_,m.corrected_deriv w (hx t ht) (hz t ht) (hy t ht) (hn t ht) (hny t ht) hh,?_⟩
    rw [Real.norm_eq_abs]
    exact m.transfer_bound w hw (u t) (hr t ht) (hny t ht) hh
  rw [intervalIntegral.integral_const_mul] at high
  have h := low.trans high
  field_simp at h
  linarith only [h]

end PairMass
/-- The two size requirements in the crossing bound hold simultaneously
above a fixed threshold for each choice of masses. -/
theorem PairMass.eventually_large (m : PairMass) (w : ι → ℝ) :
    ∀ᶠ A : ℝ in atTop, 0 < A ∧ m.hardRadius ≤ A/2 ∧
      (∑ i, w i) * (m.total * (3 * m.hardRadius^2 / A^3)) ≤ 1/8 := by
  filter_upwards [eventually_ge_atTop (1:ℝ), eventually_ge_atTop (2*m.hardRadius),
    eventually_ge_atTop (24*(∑ i, w i)*m.total*m.hardRadius^2)] with A hA hB hC
  have ha : 0 < A := by linarith
  refine ⟨ha,by linarith,?_⟩
  have hp := pow_le_pow_right₀ hA (by decide : 1 ≤ 3)
  rw [pow_one] at hp
  field_simp
  linarith only [hC,hp]

end TruthMines.FiveBody
