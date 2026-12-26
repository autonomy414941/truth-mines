module

public import TruthMines.Results.HybridDensity.Disc
public import TruthMines.Results.HybridDensity.LocalJensen
public import TruthMines.Results.HybridDensity.Pairs

/-! # Uniform local counts and scaled row sums -/

@[expose] public noncomputable section

namespace TruthMines.Results.HybridDensity.LogFree

open HybridDensity Complex Finset Filter
open scoped Classical Topology

variable {d k : ℕ} {a D ξ T K B A σ : ℝ} {F : Family d}
variable {p : Parameters d k a D ξ} {S : Finset Mark}

private theorem choose_center (ha : 0 < a) (hK : 1 ≤ K) :
    ∃ B : ℝ, 1 ≤ B ∧ K * Real.exp (-(a*B)) ≤ 1/8 := by
  let B := max 1 (Real.log (8*K) / a)
  have hk : 0 < K := by linarith
  have hB : Real.log (8*K) ≤ a*B := by
    rw [mul_comm a B]
    exact (div_le_iff₀ ha).mp (le_max_right _ _)
  refine ⟨B,le_max_left _ _,?_⟩
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by norm_num)]
  have he := Real.exp_le_exp.mpr hB
  rw [Real.exp_log (by positivity)] at he
  linarith

def localConstant (a D K B : ℝ) :=
  (Real.log ((K+1)*4) + 4*(D+a+1)*B) / Real.log 2

theorem localConstant_nonneg (ha : 0 < a) (haD : a ≤ D) (hK : 1 ≤ K) (hB : 1 ≤ B) :
    0 ≤ localConstant a D K B := by
  unfold localConstant
  have hd : 0 < D := by linarith
  have hb : 0 < B := by linarith
  exact div_nonneg (add_nonneg (Real.log_nonneg (by linarith)) (by positivity))
    (Real.log_nonneg (by norm_num))

private theorem scale_peak (ha : 0 < a) (haD : a ≤ D) (hK : 1 ≤ K) (hB : 1 ≤ B)
    (hL : 0 < Real.log T) (hσ : σ ≤ 1) :
    Real.log (peak a D K B T σ * 4) / Real.log 2 ≤
      localConstant a D K B * (1 + Real.log T * (1-σ)) := by
  have hk : 0 < K := by linarith
  have hh : 0 ≤ Real.log T * (1-σ) := mul_nonneg hL.le (sub_nonneg.mpr hσ)
  have hp := Real.log_nonneg (show 1 ≤ (K+1)*4 by linarith)
  rw [peak, mul_right_comm _ _ (4:ℝ), Real.log_mul (by positivity) (by positivity),
    Real.log_exp, localConstant, div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by norm_num))
  rw [show (D+a+1)*Real.log T*(4*radius B T σ) =
    4*(D+a+1)*(B + Real.log T*(1-σ)) by unfold radius; field_simp; ring]
  have hd : 0 < D := by linarith
  have he := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hh hB)
    (by positivity : 0 ≤ 4*(D+a+1))
  nlinarith [mul_nonneg hp hh]

theorem one_window (hf : F.Admissible) (r : Ready F p T) (h : Sample F S T σ)
    (hc : controls F p.apos D K) (hK : 1 ≤ K)
    (hB : 1 ≤ B) (hb : B / Real.log T ≤ ξ/20) (hσ : 1-ξ/20 ≤ σ) (hu : σ ≤ 1)
    (he : K * Real.exp (-(a*B)) ≤ 1/8) (x : Twist) (v : ℝ) :
    windowMass S Prod.fst (fun j => Real.log T * ordinate j) x v ≤
      localConstant a D K B * (1 + Real.log T * (1-σ)) := by
  let J := S.filter (fun j => j.1 = x ∧ |Real.log T * ordinate j - v| ≤ 1)
  have hL : 0 < Real.log T := by linarith [r.log_ge]
  have hr : 0 < radius B T σ := add_pos_of_nonneg_of_pos (sub_nonneg.mpr hu)
    (div_pos (by linarith) hL)
  change (J.card:ℝ) ≤ _
  rcases J.eq_empty_or_nonempty with hJ|⟨i,hi⟩
  · rw [hJ,card_empty,Nat.cast_zero]
    exact mul_nonneg (localConstant_nonneg p.apos p.ale hK hB)
      (add_nonneg zero_le_one (mul_nonneg hL.le (sub_nonneg.mpr hu)))
  have hm (j : Mark) (hj : j ∈ J) := mem_filter.mp hj
  have hdisc (j : Mark) (hj : j ∈ J) := inside_inner h hB (hm j hj).1 (hm j hj).2.2
  obtain ⟨hM,hlo,hhi⟩ := disc_product hf r h hc hK hB hb hσ he (hm i hi).1
    (hm i hi).2.1 (hdisc i hi)
  have hx : x ∈ F.twists := (hm i hi).2.1 ▸ h.member _ (hm i hi).1
  have hn := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/4) hlo)
  refine le_trans ?_ (scale_peak p.apos p.ale hK hB hL hu)
  refine local_jensen hr hM (differentiable_product hf p.apos T hx) hlo hhi hdisc
    (x := x) (fun j hj => (hm j hj).2.1) (fun j hj => ?_)
  have hi' := h.index j (hm j hj).1
  rw [(hm j hj).2.1] at hi'
  exact hi'.trans_le (product_order hf hx p.apos hn _)

theorem eventually_spacing (hf : F.Admissible) (hF : PrimeBound F A) (hA : 1 ≤ A)
    (p : Parameters d k a D ξ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ σ : ℝ, 1-ξ/20 ≤ σ → σ ≤ 1 →
      ∀ S : Finset Mark, Sample F S T σ → ∀ j ∈ S,
        spacing S T j ≤ C * (1 + Real.log T * (1-σ)) := by
  obtain ⟨K,hK,hc⟩ := exists_control hf hF hA p
  obtain ⟨B,hB,he⟩ := choose_center p.apos hK
  have hn := localConstant_nonneg p.apos p.ale hK hB
  refine ⟨rowConstant * localConstant a D K B, mul_nonneg rowConstant_nonneg hn,?_⟩
  have hξ : 0 < ξ/20 := div_pos p.xpos (by norm_num)
  filter_upwards [eventually_ready hf p, Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop (B/(ξ/20)))] with T r ht
  intro σ hσ hu S h j _
  have hL : 0 < Real.log T := by linarith [r.log_ge]
  have hb : B/Real.log T ≤ ξ/20 := by
    rw [div_le_iff₀ hL,mul_comm]
    exact (div_le_iff₀ hξ).mp ht
  have hm := one_window hf r h hc hK hB hb hσ hu he
  rw [mul_assoc]
  exact crowd_le _ _ _ (mul_nonneg hn
    (add_nonneg zero_le_one (mul_nonneg hL.le (sub_nonneg.mpr hu)))) hm j

end TruthMines.Results.HybridDensity.LogFree
