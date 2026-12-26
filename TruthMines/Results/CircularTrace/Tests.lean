module

public import TruthMines.Results.CircularTrace.Allocation

/-!
# Bounded tests distinguishing any two circular words
-/

@[expose] public section

namespace TruthMines.Results.CircularTrace

noncomputable section

open Finset Real LargeAlphabetDeletion RepeatChannel MultiTrace AverageTrace SyncTrace
open scoped ComplexConjugate

variable {x y w u U V : Bits} {p : Parameter} {i j k l m n N R M r s d : ℕ}
variable {a b c t δ ε E H B L K A S X Y : ℝ} {z v q α β γ : ℂ}
variable {f g : Signal} {P Q : Experiment Bits} {σ τ : Sym}

lemma projection (hp : ∀ u, 0 < P.mass u → u.length ≤ n)
    (hq : ∀ u, 0 < Q.mass u → u.length ≤ n)
    (hf : ∀ u : Bits, u.length ≤ n → ‖f u‖ ≤ exp A)
    (hg : 0 < ‖cm P f-cm Q f‖) :
    ∃ T : Test, bounded T ∧ P.E T - Q.E T = exp (-A)*‖cm P f - cm Q f‖ := by
  let z := cm P f - cm Q f
  let v := conj (direction z)
  have hv : ‖v‖ = 1 := (Complex.norm_conj _).trans (dir_norm hg)
  have hz : v * z = (‖z‖:ℂ) := by
    calc
      _ = v * ((‖z‖:ℂ)*direction z) := by rw [norm_dir hg]
      _ = _ := by rw [mul_left_comm,show v*direction z = 1 from star_mul (dir_norm hg),mul_one]
  let T (u : Bits) := exp (-A)*(v*f (u.take n)).re
  have he (P : Experiment Bits) (hP : ∀ u, 0 < P.mass u → u.length ≤ n) :
      P.E T = exp (-A)*(v*cm P f).re := by
    unfold T
    rw [P.mul,← cm_mul]
    exact congrArg (exp (-A)*·) (econgr (P := P) (fun u hu => by
      rw [List.take_of_length_le (hP u hu)]))
  refine ⟨T,fun u => ?_,?_⟩
  · unfold T
    rw [abs_mul,abs_of_pos (exp_pos _)]
    refine (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (exp_pos _).le).trans ?_
    rw [norm_mul,hv,one_mul]
    exact (mul_le_mul_of_nonneg_left (hf _ (by simp)) (exp_pos _).le).trans_eq
      (by rw [← exp_add,neg_add_cancel,exp_zero])
  rw [he P hp,he Q hq,← mul_sub,← Complex.sub_re,← mul_sub,hz,Complex.ofReal_re]

lemma Plan.test (h : Plan p n R (2*k) S) (hk : 0 < k) (hm : n ≤ k^3)
    (hx : x.length = n) (hy : y.length = n) (hne : ¬List.IsRotated x y) :
    ∃ T : Test, bounded T ∧
      2*exp (-(budgetLog p (2*k) S)) ≤ (circular p x).E T - (circular p y).E T := by
  obtain ⟨u,hu,ht⟩ := anchor h.spos hx hy hk (show n ≤ k^2*k by rwa [← pow_succ])
  obtain ⟨f,hf,hg⟩ := h.signal hx hy hne (by gcongr; omega : k^2 ≤ (2*k)^2) hu ht
  obtain ⟨T,hT,he⟩ := projection (n := n) (P := circular p x) (Q := circular p y)
    (fun _ hw => (circular_length hw).trans hx.le)
    (fun _ hw => (circular_length hw).trans hy.le) hf ((exp_pos _).trans_le hg)
  refine ⟨T,hT,?_⟩
  rw [he]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hg (exp_pos _).le)
  rw [← exp_add]
  exact times_exp (by linarith [h.floor_log,h.floor_cost,h.large])

end

end TruthMines.Results.CircularTrace
