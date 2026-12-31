module

public import TruthMines.Results.VariableTrace.Affine

/-!
# A nonnegative source observable against a single exceptional word
-/

@[expose] public section

namespace TruthMines.Results.VariableTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real AverageTrace CircularTrace PopulationTrace
open TruthMines.Core.InformationTheory.DeletionChannel.Words hiding channel
open scoped ComplexConjugate

variable {p : Parameter} {i j k l m n N R M r s d t u a b : ℕ}
variable {c δ ε E H B L K A S X Y W z : ℝ} {x y : Bits} {f g : Test}

variable {T : Finset Bits}

structure Selects (p : Parameter) (x : Bits) (T : Finset Bits) (f : Test) : Prop where
  at_target : (trace p x).E f = 1
  nonneg : ∀ u : Bits, 0 ≤ (trace p u).E f
  vanishes : ∀ y ∈ T, y ≠ x → (trace p y).E f = 0

lemma single_word (h : Horizon p n R S) (hx : x ∈ words 2 n)
    (ht : T ⊆ words 2 n) (hc : T.card ≤ 1) :
    ∃ f : Test, Bound n f (exp (28*S^131)) ∧ Selects p x T f := by
  have H : Plan p n R 2 S := ⟨h,by decide⟩
  have he : (T.erase x).card ≤ 1 := (card_erase_le).trans hc
  obtain ⟨g,hg,hz,hg',hgx⟩ := witness (x := x) H ((erase_subset x T).trans ht)
    (by omega) hx (notMem_erase x T)
  let F : Signal := invTest p fun u => (g u:ℂ)
  have heval (u : Bits) : (trace p u).E (fun v => (F v).re) = g u :=
    congrArg Complex.re (unbiased p (fun u => (g u:ℂ)) u)
  have hpos := (exp_pos _).trans_le hgx
  have hb : (capacity S^2)^(R*2) ≤ exp (expense 2 S) := by
    rw [pow_mul,expense,exp_nat_mul]
    exact pow_le_pow_left₀ (by unfold AverageTrace.capacity; positivity) H.rank_budget _
  let f : Test := fun u => (g x)⁻¹*(F u).re
  have hef (u : Bits) : (trace p u).E f = (g x)⁻¹ * g u := by
    rw [show f = (fun u => (g x)⁻¹*(F u).re) from rfl,(trace p u).mul,heval]
  refine ⟨f,fun u hu => ?_,by rw [hef,inv_mul_cancel₀ hpos.ne'],fun u => ?_,fun y hy hn => ?_⟩
  · have hh : ‖F u‖ ≤ exp (expense 2 S) :=
      (inverse_bound hg (H.room_many (le_refl n)) le_rfl hu).trans hb
    unfold f
    rw [abs_mul,abs_inv,abs_of_pos hpos]
    refine (mul_le_mul (one_div_le_one_div_of_le (exp_pos _) hgx |>.trans' (le_of_eq (one_div _).symm))
      ((Complex.abs_re_le_norm _).trans hh) (abs_nonneg _) (by positivity)).trans ?_
    rw [one_div,← exp_neg,← exp_add,exp_le_exp,expense]
    norm_num
    linarith
  · rw [hef]
    exact mul_nonneg (inv_nonneg.mpr hpos.le) (hg' _)
  rw [hef,hz _ (mem_erase.mpr ⟨hn,hy⟩),mul_zero]

end

end TruthMines.Results.VariableTrace
