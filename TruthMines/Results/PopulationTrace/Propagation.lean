module

public import TruthMines.Results.PopulationTrace.Slices

/-!
# Propagating errors with one extra inspected bit per drop in rank

A linear functional is only controlled on the indicator queries. Restricting to a fixed
output length makes each non-forcing step a scalar multiple of the shorter prefix.
The forcing term splits on one output bit and consumes one unit of rank.
-/

@[expose] public section

namespace TruthMines.Results.PopulationTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace TruthMines.Core.InformationTheory.DeletionChannel.Words Finset Real AverageTrace CircularTrace
open scoped ComplexConjugate

variable {p : Parameter} {i j k l m n N R M r s d t u a b : ℕ}
variable {c δ ε E H B L K A S X Y : ℝ} {z v q w α β γ : ℂ}
variable {x y : Bits} {f g : Signal}

variable {D : Signal →ₗ[ℂ] ℂ} {U : Pattern}

lemma piece_iterate (h0 : f [] = 0) (hz : ‖inverseStep p z‖ ≤ 1) (hi : i ≤ N)
    (hB : 0 ≤ B) (h : ∀ j < N, ∀ b : Sym,
      ‖D (piece p N j ((j,b)::U) (next f z r b))‖ ≤ B) :
    ‖D (piece p N i U f)‖ ≤ 3*i*(4^r/rate p)*B := by
  have hp := rate_pos p
  induction i with
  | zero =>
    have he : piece p N 0 U f = 0 := by funext x; simp [piece,h0]
    simp [he]
  | succ i ih =>
    rw [piece_step hi p U f z r,map_add,map_smul,map_smul,map_add,
      smul_eq_mul,smul_eq_mul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,norm_div,norm_pow,show ‖(4:ℂ)‖=4 by norm_num,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,Nat.cast_succ]
    have he := (norm_add_le _ _).trans (add_le_add (h i hi 0) (h i hi 1))
    refine (add_le_add ((mul_le_of_le_one_left (norm_nonneg _) hz).trans (ih (by omega)))
      (mul_le_mul_of_nonneg_left he (by positivity))).trans ?_
    linarith only [show 0 ≤ 4^r/rate p*B by positivity]

lemma piece_bound (hf : State 0 δ r f) (H : Room p 1 δ R n B)
    (hE : 0 ≤ E) (hd : ∀ q ∈ queries n R, ‖D (indicator q)‖ ≤ E)
    (hn : N ≤ n) (hi : i ≤ N) (hu : Valid n U) (hr : U.length + r ≤ R) :
    ‖D (piece p N i U f)‖ ≤ B^r*E := by
  have hb := H.base
  have hp := rate_pos p
  induction hf generalizing i U with
  | @scalar r c hc =>
    rw [piece_const,map_smul,smul_eq_mul,norm_mul]
    have hq : (N,U) ∈ queries n R := mem_product.mpr ⟨mem_range.mpr (by omega),
      (mem_patterns U).mpr ⟨by omega,hu⟩⟩
    exact mul_le_mul (hc.trans (one_le_pow₀ H.one)) (hd _ hq) (norm_nonneg _) (by positivity)
  | mix _ _ hm ih₁ ih₂ =>
    rw [piece_mix,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    exact norm_mix hm (ih₁ hi hu hr) (ih₂ hi hu hr)
  | @step r f z hz h0 hs ih =>
    have hδ := H.nonneg
    have hz' := inverse_unit (p := p) hz
      ((by gcongr; exact_mod_cast (show r+1 ≤ R+1 by omega) :
        (↑(r+1:ℕ):ℝ)*δ ≤ (↑R+1)*δ).trans H.width)
    have hh (j : ℕ) (hj : j < N) (b : Sym) :
        ‖D (piece p N j ((j,b)::U) (next f z r b))‖ ≤ B^r*E :=
      ih b hj.le (valid_cons hu (hj.trans_le hn) b) (by simp only [List.length_cons]; omega)
    refine (piece_iterate h0 hz' hi (by positivity) hh).trans ?_
    have he := H.absorb r (hi.trans hn) (L := 0) (by positivity) (by positivity)
      (H.le (by omega : r ≤ R))
    rw [zero_add] at he
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right he hE

lemma assembled_bound (hf : State 0 δ R f) (H : Room p 1 δ R n B)
    (hE : 0 ≤ E) (hd : ∀ q ∈ queries n R, ‖D (indicator q)‖ ≤ E) :
    ‖D (assembled p n f)‖ ≤ (n+1:ℝ)*(B^R*E) := by
  rw [assembled,map_sum]
  refine (norm_sum_le _ _).trans ?_
  have h (N : ℕ) (hn : N ∈ range (n+1)) :
      ‖D (piece p N N [] f)‖ ≤ B^R*E :=
    piece_bound hf H hE hd (Nat.le_of_lt_succ (mem_range.mp hn)) le_rfl
      (by simp [Valid]) (by simp)
  simpa only [sum_const,nsmul_eq_mul,card_range,Nat.cast_succ] using sum_le_sum h

end

end TruthMines.Results.PopulationTrace
