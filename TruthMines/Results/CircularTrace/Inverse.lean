module

public import TruthMines.Results.CircularTrace.Factors

/-!
# Stable inverse for a product of continuation statistics
-/

@[expose] public section

namespace TruthMines.Results.CircularTrace

noncomputable section

open Finset Real LargeAlphabetDeletion RepeatChannel MultiTrace AverageTrace
open scoped ComplexConjugate

variable {ι : Type} {x y w u U V : List ι} {p : Parameter} {i j k l m n N R M r s d : ℕ}
variable {a b c t δ ε E H B L K A S X Y : ℝ} {z v q α β γ : ℂ}
variable {f g : List ι → ℂ} {P Q : Experiment Bits} {σ τ : Sym}

lemma inverse_unit (hz : Disk 0 δ r z) (hr : r*δ ≤ rate p/2) :
    ‖inverseStep p z‖ ≤ 1 := by
  rcases (hz.unit le_rfl).eq_or_lt with he|hl
  · have hh := hz.angle
    rw [he,sub_self,mul_zero] at hh
    have hu : z = 1 := (sub_eq_zero.mp (norm_eq_zero.mp
      (le_antisymm (by nlinarith) (norm_nonneg (1-z))))).symm
    rw [hu,inverse_one,norm_one]
  have ha := sub_pos.mpr hl
  have hh : Disk (1-‖z‖) δ r z := ⟨by linarith [add_one_le_exp (-(1-‖z‖))],hz.angle⟩
  exact (hh.inverse ha (by linarith [norm_nonneg z]) hr).trans
    (exp_le_one_iff.mpr (by linarith))

lemma inverse_bound (hf : State 0 δ r f) (H : Room p 1 δ R N B)
    (hr : r ≤ R) (hx : x.length ≤ N) : ‖invTest p f x‖ ≤ B^r := by
  have hb := H.base
  have hp := rate_pos p
  induction hf generalizing x with
  | @scalar r c hc =>
    have he := inv_geometric p 1 c x
    rw [show weighted 1 (fun _ => c) = fun _ => c by funext x; simp [weighted],
      inverse_one,one_pow,one_mul] at he
    rw [he]
    exact hc.trans (one_le_pow₀ H.one)
  | mix _ _ hm ih₁ ih₂ =>
    rw [inv_mix]
    exact norm_mix hm (ih₁ hr hx) (ih₂ hr hx)
  | @step r f z hz h0 hs ih =>
    have hδ := H.nonneg
    have hi := inverse_unit (p := p) hz
      ((by gcongr; exact_mod_cast (show r+1 ≤ R+1 by omega) :
        (↑(r+1:ℕ):ℝ)*δ ≤ (↑R+1)*δ).trans H.width)
    have ht := Nat.le_of_succ_le hr
    have he : ‖invTest p f []‖ ≤ 0 := by simp [h0]
    have hh (u : List ι) (b : ι) (hu : u.length < N) :
        ‖invTest p f (u++[b])‖ ≤ exp (-0)*‖invTest p f u‖ +
          ((4^r/rate p)*B^r)*exp (-0*u.length) := by
      rw [inv_dynamic p f _ _ _ (force_step f z r b),neg_zero,exp_zero,one_mul,
        zero_mul,exp_zero,mul_one]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul,norm_mul,norm_div,norm_pow,show ‖(4:ℂ)‖=4 by norm_num,
        Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
      exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) hi)
        (mul_le_mul_of_nonneg_left (ih b ht hu.le) (by positivity))
    have hu := response (by norm_num : (0:ℝ) ≤ 1) (by positivity) he hh hx
    simp only [neg_zero,zero_mul,exp_zero,mul_one] at hu
    exact hu.trans (H.absorb r hx (by positivity) (by positivity) (H.le ht))

lemma state_bound (hf : State 0 δ r f) (H : Room p 1 δ R N B)
    (hr : r ≤ R) (hx : x.length ≤ N) : ‖f x‖ ≤ B^r := by
  rw [← unbiased p f x]
  exact cm_bound fun u hu => inverse_bound hf H hr ((trace_le hu).trans hx)

end

end TruthMines.Results.CircularTrace
