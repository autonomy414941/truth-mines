module

public import TruthMines.Results.CircularTrace.Polynomial

/-!
# Bounds for the cost of extracting a short prefix
-/

@[expose] public section

namespace TruthMines.Results.CircularTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real AverageTrace SyncTrace
open scoped ComplexConjugate

variable {x y w u U V : Bits} {p : Parameter} {i j k l m n N R M r s d : ℕ}
variable {a b c t δ ε E H B L K A S X Y : ℝ} {z v q α β γ : ℂ}
variable {f g : Signal} {P Q : Experiment Bits} {σ τ : Sym}

def budgetLog (p : Parameter) (M : ℕ) (S : ℝ) := 20000*expense M S/rate p

namespace Plan

variable (h : Plan p n R M S)
include h

lemma floor_cost : S ≤ expense M S := by
  have hh : S ≤ S^131 := by simpa using h.power (show 1 ≤ 131 by decide)
  have hs := h.pos
  exact hh.trans ((le_mul_of_one_le_left (by positivity) h.one_count).trans
    (le_mul_of_one_le_left (by positivity) h.one_count))

lemma floor_log : 20000*expense M S ≤ budgetLog p M S := by
  have hs := h.pos
  have he := h.floor_cost
  exact le_div_self (by linarith) (rate_pos p) (rate_lt p).le

lemma retain_bound : (rate p)⁻¹ ≤ exp S := by
  refine le_trans (b := S) ?_ (by linarith [add_one_le_exp S])
  rw [← one_div,div_le_iff₀ (rate_pos p)]
  linarith [h.retain]

lemma cost_length (hw : w.length ≤ M^2) : (w.length:ℝ)*S ≤ expense M S := by
  have hs := h.pos
  have hh : S ≤ S^131 := by simpa using h.power (show 1 ≤ 131 by decide)
  rw [expense,← mul_assoc,← sq]
  exact mul_le_mul (by exact_mod_cast hw) hh hs.le (by positivity)

lemma source_cost (hw : w.length ≤ M^2) :
    n*((↑n+1)^w.length*exp (expense M S)) ≤ exp (4*expense M S) := by
  have hs : (n:ℝ)+1 ≤ exp (2*S) := by
    rw [two_mul,exp_add,h.scale]
    nlinarith [h.self,h.large]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) hs w.length) (exp_pos (expense M S)).le)
    (Nat.cast_nonneg (α := ℝ) n)).trans ?_
  rw [← h.scale,← exp_nat_mul,← exp_add,← exp_add,exp_le_exp]
  linarith [h.cost_length hw,h.floor_cost]

lemma observed_cost (hw : w.length ≤ M^2) :
    n*(((↑n+1)^w.length*exp (expense M S))/rate p) ≤ exp (5*expense M S) := by
  rw [div_eq_mul_inv,← mul_assoc]
  refine (mul_le_mul (h.source_cost hw) h.retain_bound (inv_nonneg.mpr (rate_pos p).le)
    (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]
  linarith [h.floor_cost]

lemma cost_gap (hw : w.length ≤ M^2) :
    exp (-(budgetLog p M S/2+expense M S)) ≤
      rate p^w.length * exp (-(2000*(5*expense M S)/rate p)) := by
  have hp := rate_pos p
  have he : exp (-((w.length:ℝ)*S)) ≤ rate p^w.length := by
    rw [exp_neg,exp_nat_mul,← inv_inv (rate p^w.length),← inv_pow (rate p)]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) h.retain_bound _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right he (exp_pos _).le)
  rw [← exp_add,exp_le_exp,budgetLog,
    show 20000*expense M S/rate p/2 = 2000*(5*expense M S)/rate p by ring]
  linarith [h.cost_length hw]

lemma signal (hx : x.length = n) (hy : y.length = n) (hne : ¬List.IsRotated x y)
    (hm : m ≤ M^2) (hu : u ∈ representatives x y)
    (ht : (starts (representatives x y) m u).card ≤ M) :
    ∃ g, (∀ v : Bits, v.length ≤ n → ‖g v‖ ≤ exp (5*expense M S)) ∧
      exp (-(budgetLog p M S/2+expense M S)) ≤
        ‖cm (circular p x) g - cm (circular p y) g‖ := by
  obtain ⟨w,f,hw,hf,hg⟩ := h.prefix_gap hx hy hne hu ht
  have hl := hw.trans hm
  have he : 1 ≤ expense M S := h.one.trans h.floor_cost
  obtain ⟨g,hg₁,hg₂⟩ := witness (w := w) hx hy
    (show 1 ≤ 5*expense M S by linarith) (exp_pos _).le hf
    ((mul_le_mul_of_nonneg_left (h.source_cost hl) (by norm_num : (0:ℝ) ≤ 2)).trans
      (times_exp (by linarith))) ((exp_le_exp.mpr (by linarith)).trans hg)
  exact ⟨g,fun _ hv => (hg₁ _ hv).trans (h.observed_cost hl),(h.cost_gap hl).trans hg₂⟩

end Plan

end

end TruthMines.Results.CircularTrace
