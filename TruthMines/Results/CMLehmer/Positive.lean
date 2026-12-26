module

public import TruthMines.Results.CMLehmer.Average

/-!
# Detecting positive real quotients

For two distinct positive reals, adding their absolute logarithms
to the normalized pair energy gives at least one. This simple
inequality can be used simultaneously for all pairs of powers.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.CMLehmer

open RelativeLehmer Core.NumberTheory.TotallyPadic Core.NumberTheory.Arith Polynomial Finset Emb Real
open scoped Classical
open scoped ComplexConjugate

variable {x y : A}

def spread (x : A) (v : Emb A) := localHeight x v + localHeight x⁻¹ v

def charge (a b : A) (v : Emb A) := pair a b v + spread a v + spread b v

lemma spread_nonneg (x : A) (v : Emb A) : 0 ≤ spread x v :=
  add_nonneg (v.logsAff_nonneg Set.finite_range_const)
    (v.logsAff_nonneg Set.finite_range_const)

lemma charge_light (a b : A) : light (charge a b) := by
  have hh (x : A) : light (localHeight x) := light_logsAff Set.finite_range_const
  have hs (x : A) : light (spread x) := (hh _).add (hh _)
  exact ((((hh _).add (hh _)).sub (light_log _)).add (hs _)).add (hs _)

lemma mean_charge (a b : A) : mean A (charge a b) = 3*(height a + height b) := by
  unfold charge spread
  simp only [mean_add,mean_pair,mean_local,height_inv]
  ring

private lemma dist_log {a b : ℝ} (hb : 0 < b) (h : b < a) :
    1+log |a-b| ≤ 2*log a - log b := by
  have ha := hb.trans h
  have h1 := log_le_sub_one_of_pos (div_pos (sub_pos.mpr h) ha)
  have h2 := log_le_sub_one_of_pos (div_pos hb ha)
  rw [log_div (sub_pos.mpr h).ne' ha.ne',sub_div,div_self ha.ne'] at h1
  rw [log_div hb.ne' ha.ne'] at h2
  rw [abs_of_pos (sub_pos.mpr h)]
  linarith

private lemma dist_cost {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) :
    1+log |a-b| ≤ 2*log (max 1 a)+2*log (max 1 b)+
      log (max 1 a⁻¹)+log (max 1 b⁻¹) := by
  have h (t : ℝ) (ht : 0 < t) : log t ≤ log (max 1 t) ∧ -log t ≤ log (max 1 t⁻¹) := by
    rw [← log_inv]
    exact ⟨log_le_log ht (le_max_right ..),log_le_log (by positivity) (le_max_right ..)⟩
  have hp (t : ℝ) := log_nonneg (le_max_left 1 t)
  rcases hne.lt_or_gt with hh|hh
  · rw [abs_sub_comm]
    linarith [dist_log ha hh,(h a ha).2,(h b hb).1,hp a,hp b⁻¹]
  · linarith [dist_log hb hh,(h b hb).2,(h a ha).1,hp b,hp a⁻¹]

lemma positive_charge (σ : A →+* ℂ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hne : a ≠ b) (hx : σ x = (a:ℂ)) (hy : σ y = (b:ℂ)) :
    1 ≤ charge x y ⟨none,σ⟩ := by
  simp only [charge,pair,spread,local_eq]
  change 1 ≤ log (max 1 ‖σ x‖) + log (max 1 ‖σ y‖) - log ‖σ (x-y)‖ +
    (log (max 1 ‖σ x‖) + log (max 1 ‖σ x⁻¹‖)) +
    (log (max 1 ‖σ y‖) + log (max 1 ‖σ y⁻¹‖))
  simp only [map_sub,map_inv₀,hx,hy,norm_inv,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos ha,abs_of_pos hb]
  linarith [dist_cost ha hb hne]

end TruthMines.Results.CMLehmer
