module

public import TruthMines.Results.AverageTrace.Response

/-!
# Forgetting the initial word
-/

@[expose] public section

namespace TruthMines.Results.AverageTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real
open scoped ComplexConjugate

variable {ι : Type} {x y w : List ι} {p : Parameter} {i j k l m n N R r s d : ℕ}
variable {a b c t u δ E B L : ℝ} {z v q : ℂ}
variable {f g h : List ι → ℂ} {α β γ : ℂ}

namespace State

lemma bound (hf : State a δ r f) (H : Room p a δ R N B) (hr : r ≤ R)
    (hx : x.length ≤ N) : ‖f x‖ ≤ B^r := by
  have hb := H.base
  induction hf generalizing x with
  | scalar hc => exact hc.trans (one_le_pow₀ H.one)
  | mix _ _ hm ih₁ ih₂ => exact norm_mix hm (ih₁ hr hx) (ih₂ hr hx)
  | @step r f z hz h0 hs ih =>
    have ht := Nat.le_of_succ_le hr
    have hu : ∀ (u : List ι) (b : ι), u.length < N →
        ‖f (u++[b])‖ ≤ exp (-0)*‖f u‖ + 4^r*B^r*exp (-0*u.length) := by
      intro u b hu
      rw [force_step f z r,neg_zero,exp_zero,one_mul,zero_mul,exp_zero,mul_one]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul,norm_mul,norm_pow,show ‖(4:ℂ)‖=4 by norm_num]
      exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (hz.unit H.pos.le))
        (mul_le_mul_of_nonneg_left (ih b ht hu.le) (by positivity))
    have hh := response (by norm_num : (0:ℝ) ≤ 1) (by positivity)
      (by simp [h0] : ‖f []‖ ≤ 0) hu hx
    simpa using hh.trans (mul_le_mul_of_nonneg_right
      (H.absorb r hx (by positivity) (by positivity) (H.le' ht)) (exp_pos _).le)

lemma forget (hf : State a δ r f) (H : Room p a δ R N B) (hr : r ≤ R)
    (hx : w.length+x.length ≤ N) :
    ‖f (w++x) - f x‖ ≤ B^(r+1)*exp (-a*x.length) := by
  have hb := H.base
  induction hf generalizing x with
  | scalar hc => simp; positivity
  | mix _ _ hm ih₁ ih₂ =>
    rw [add_sub_add_comm,← mul_sub,← mul_sub]
    exact norm_mix hm (ih₁ hr hx) (ih₂ hr hx)
  | @step r f z hz h0 hs ih =>
    have ht := Nat.le_of_succ_le hr
    let g (u : List ι) := f (w++u)-f u
    have hinit : ‖g []‖ ≤ B^(r+1) := by
      simpa [g,h0] using (step hz h0 hs).bound H hr (x := w) (by omega)
    have hu : ∀ (u : List ι) (b : ι), u.length < N-w.length →
        ‖g (u++[b])‖ ≤ exp (-a)*‖g u‖ + 4^r*B^(r+1)*exp (-a*u.length) := by
      intro u b hu
      have hh := ih b ht (x := u) (by omega)
      unfold g
      rw [← List.append_assoc,force_step f z r b (w++u),force_step f z r b u,
        add_sub_add_comm,← mul_sub,← mul_sub]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul,norm_mul,norm_pow,show ‖(4:ℂ)‖=4 by norm_num,mul_assoc ((4:ℝ)^r) _ (exp _)]
      exact add_le_add (mul_le_mul_of_nonneg_right hz.decay (norm_nonneg _))
        (mul_le_mul_of_nonneg_left hh (by positivity))
    have hh := response H.small (by positivity) hinit hu (x := x) (by omega)
    exact hh.trans (mul_le_mul_of_nonneg_right
      (H.absorb (r+1) (by omega) le_rfl (by positivity) (H.le' ht)) (exp_pos _).le)

end State

end

end TruthMines.Results.AverageTrace
