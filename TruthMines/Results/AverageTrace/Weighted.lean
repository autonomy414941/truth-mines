module

public import TruthMines.Results.AverageTrace.Forget

/-!
# Control of the inverse on weighted states
-/

@[expose] public section

namespace TruthMines.Results.AverageTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real
open scoped ComplexConjugate

variable {ι : Type} {x y w : List ι} {p : Parameter} {i j k l m n N R r s d : ℕ}
variable {a b c t u δ E B L : ℝ} {z v q : ℂ}
variable {f g h : List ι → ℂ} {α β γ : ℂ}

def weighted (z : ℂ) (f : List ι → ℂ) (x : List ι) := z^x.length * f x

lemma inv_geometric (p : Parameter) (z c : ℂ) (x : List ι) :
    invTest p (weighted z (fun _ => c)) x = inverseStep p z ^ x.length * c := by
  induction x using List.reverseRecOn with
  | nil => simp [weighted]
  | append_singleton x b ih =>
    rw [inv_dynamic p _ (fun _ => 0) x b (z := z) (α := 0)
      (by intro l; simp [weighted,pow_succ]; ring),ih]
    simp [pow_succ]
    ring

private lemma weighted_step (p : Parameter) (f : List ι → ℂ) (z v : ℂ) (r : ℕ)
    (u : List ι) (b : ι) :
    invTest p (weighted z f) (u++[b]) =
      inverseStep p (z*v) * invTest p (weighted z f) u +
      (z*4^r/rate p) * invTest p (weighted z
        (fun l => (f (l++[b])-v*f l)/4^r)) u := by
  apply inv_dynamic
  intro l
  simp only [weighted,List.length_append,List.length_singleton,pow_succ]
  field_simp
  ring

lemma State.inverse (hf : State a δ r f) (H : Room p a δ R N B)
    (hr : r ≤ R) (hz : Disk a δ 1 z) (hx : x.length ≤ N) :
    ‖invTest p (weighted z f) x‖ ≤ B^r*exp (-(a/8)*x.length) := by
  have hb := H.base
  have hp := rate_pos p
  have ha := H.pos
  have hδ := H.nonneg
  induction hf generalizing x with
  | @scalar r c hc =>
    have hu := hz.inverse ha H.small (p := p) (le_trans (by gcongr; push_cast; linarith [(Nat.cast_nonneg (α := ℝ) R)]) H.width)
    rw [neg_div] at hu
    rw [inv_geometric,norm_mul,norm_pow,mul_comm]
    rw [mul_comm (-(a/8)),exp_nat_mul]
    exact mul_le_mul (hc.trans (one_le_pow₀ H.one))
      (pow_le_pow_left₀ (norm_nonneg _) hu _) (by positivity) (by positivity)
  | @mix r f g α β _ _ hm ih₁ ih₂ =>
    rw [show weighted z (fun l => α*f l+β*g l) =
          fun l => α*weighted z f l + β*weighted z g l by funext l; unfold weighted; ring,
        inv_mix]
    exact norm_mix hm (ih₁ hr hx) (ih₂ hr hx)
  | @step r f v hv h0 hs ih =>
    have ht := Nat.le_of_succ_le hr
    have hu := (hz.mul hv ha.le hδ).inverse ha H.small (p := p)
      (le_trans (by gcongr; exact_mod_cast (show 1+(r+1) ≤ R+1 by omega)) H.width)
    rw [neg_div] at hu
    have hinit : ‖invTest p (weighted z f) []‖ ≤ 0 := by simp [weighted,h0]
    have hh : ∀ (u : List ι) (b : ι), u.length < N →
        ‖invTest p (weighted z f) (u++[b])‖ ≤ exp (-(a/8))*‖invTest p (weighted z f) u‖ +
          (4^r/rate p)*B^r*exp (-(a/8)*u.length) := by
      intro u b hlen
      rw [weighted_step p f z v r]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul,norm_mul,norm_div,norm_mul,norm_pow,show ‖(4:ℂ)‖=4 by norm_num,
        Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,mul_assoc (4^r/rate p) _ (exp _)]
      refine add_le_add (mul_le_mul_of_nonneg_right hu (norm_nonneg _))
        (mul_le_mul ?_ (ih b ht hlen.le) (norm_nonneg _) (by positivity))
      exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (by positivity)
        (hz.unit ha.le)) hp.le
    have hresp := response (by linarith [H.small]) (by positivity) hinit hh hx
    exact hresp.trans (mul_le_mul_of_nonneg_right
      (H.absorb r hx (by positivity) (by positivity) (H.le ht)) (exp_pos _).le)

end

end TruthMines.Results.AverageTrace
