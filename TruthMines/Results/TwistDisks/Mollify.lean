module

public import TruthMines.Results.TwistDisks.First
public import TruthMines.Results.TwistClusters.Mollifier
public import TruthMines.Results.TwistDisks.Cardinality

@[expose] public noncomputable section

namespace TruthMines.Results.TwistDisks

open HybridDensity Complex Finset MeasureTheory
open scoped Classical

/-! # A lower bound for the first moment of the product -/

open HybridDensity.LogFree TwistClusters Filter

variable {F : Family 3} {δ ε Q B C t : ℝ} {P : Cutoff}

private def atom (F : Family 3) (P : Cutoff) (Q t : ℝ) (m : ℕ) :=
  TwistClusters.inverse F P (Real.log Q) 0 m * (m:ℂ)^(-center t)

private theorem at_one (hf : F.Admissible) (P : Cutoff) (hQ : 1 < Q) (t : ℝ) :
    atom F P Q t 1 = 1 := by
  have hw := P.window_flat (Real.log_pos hQ) (one_ne_zero (α := ℕ))
    (by simp [mul_nonneg P.pos.le (Real.log_pos hQ).le])
  simp [atom,TwistClusters.inverse,phase,hf.invMult.1,hw]

private theorem atom_sum (hf : F.Admissible) (P : Cutoff) (hQ : 1 < Q) (t : ℝ) :
    (∑ m ∈ Icc 1 ⌊Q^P.b⌋₊, ‖atom F P Q t m‖) ≤ weightTwo F.b * (Q^P.b)^2 := by
  have hp : 0 < Q := by linarith
  have hu := (summable_weight_two hf.invMean).sum_le_tsum (Icc 1 ⌊Q^P.b⌋₊) (fun _ _ => by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hu (sq_nonneg _))
  rw [sum_mul]
  refine sum_le_sum fun m hm => ?_
  have hm₁ : 1 ≤ (m:ℝ) := by exact_mod_cast (mem_Icc.mp hm).1
  have hm₀ : 0 < (m:ℝ) := by linarith
  have hm₂ := (Nat.le_floor_iff (by positivity : 0 ≤ Q^P.b)).mp (mem_Icc.mp hm).2
  rw [atom,norm_mul,← ofReal_natCast,norm_cpow_eq_rpow_re_of_pos hm₀,neg_re,re_center]
  have hh : (m:ℝ)^(-(1/2:ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hm₁ (by norm_num)
  refine ((mul_le_of_le_one_right (norm_nonneg _) hh).trans (inverse_le _ _ _ _ _)).trans ?_
  calc
    _ = ‖F.b m‖ / (m:ℝ)^2 * (m:ℝ)^2 := (div_mul_cancel₀ _ (by positivity)).symm
    _ ≤ _ := by gcongr

private theorem identity (hf : F.Admissible) (P : Cutoff) (hQ : 1 < Q) (t : ℝ) :
    (∑ x ∈ family Q, G F P Q 0 x (center t)) - (family Q).card =
      ∑ m ∈ Icc 1 ⌊Q^P.b⌋₊, atom F P Q t m * remainder F Q m (center t) := by
  have hp : 0 < Q := by linarith
  have h₁ : 1 ∈ Icc 1 ⌊Q^P.b⌋₊ := mem_Icc.mpr ⟨le_rfl,
    (Nat.le_floor_iff (by positivity : 0 ≤ Q^P.b)).mpr
      (by simpa using Real.one_le_rpow hQ.le (P.pos.trans P.lt).le)⟩
  have he : (∑ m ∈ Icc 1 ⌊Q^P.b⌋₊, atom F P Q t m * mainTerm Q m) = (family Q).card := by
    rw [sum_eq_single_of_mem 1 h₁]
    · simp [at_one hf P hQ,mainTerm]
    exact fun m _ hm => by simp [mainTerm,hm]
  simp_rw [remainder,mul_sub]
  rw [sum_sub_distrib,he]
  congr 1
  simp_rw [mul_sum]
  rw [sum_comm (s := Icc 1 ⌊Q^P.b⌋₊)]
  refine sum_congr rfl fun x _ => ?_
  rw [G,Pi.mul_apply,M,moll,mul_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [atom,twist]
  ring

theorem mollified_error (hf : F.Admissible) (hQ : 1 < Q) (hC : 0 < C)
    (hc : ∀ m : ℕ, 0 < m → (m:ℝ) ≤ Q^P.b →
      ‖remainder F Q m (center t)‖ ≤ C * Q^(2-14*P.b)) :
    ‖(∑ x ∈ family Q, G F P Q 0 x (center t)) - (family Q).card‖ ≤
      weightTwo F.b * C * Q^(2-12*P.b) := by
  have hp : 0 < Q := by linarith
  rw [identity hf P hQ]
  refine le_trans (b := weightTwo F.b * (Q^P.b)^2 * (C * Q^(2-14*P.b))) ?_ (le_of_eq ?_)
  · exact (norm_sum_le_of_le _ (fun m hm => (norm_mul _ _).le.trans
      (mul_le_mul_of_nonneg_left (hc m (mem_Icc.mp hm).1
        ((Nat.le_floor_iff (by positivity : 0 ≤ Q^P.b)).mp (mem_Icc.mp hm).2))
        (norm_nonneg (atom F P Q t m))))).trans
      (by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (atom_sum hf P hQ t) (by positivity))
  rw [← Real.rpow_mul_natCast hp.le,
    show 2-12*P.b = P.b*(2:ℕ)+(2-14*P.b) by push_cast;ring,Real.rpow_add hp (P.b*↑(2:ℕ))]
  ring

theorem lower (hf : F.Admissible) (ha : ∀ x, x ∈ F.twists)
    (hs : spectral F) (hr : RootCancellation F.root)
    (h : Correlation F.a δ B) (hB : 0 < B) (hδ : 0 < δ) (hδ' : δ < 1/4)
    (hP : P.b ≤ δ/100) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ Q : ℝ in atTop, ∀ t : ℝ, |t| ≤ Q^P.b →
      a * Q^2 ≤ ‖∑ x ∈ family Q, G F P Q 0 x (center t)‖ := by
  have hb := P.pos.trans P.lt
  obtain ⟨C,hC,hc⟩ := first hf ha hs hr h hB hδ hδ' hb hP
  obtain ⟨c,hc',hnum⟩ := cardinality
  have ht := tendsto_rpow_atTop (show 0 < 12*P.b by positivity)
  refine ⟨c/2,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ),
    ht.eventually (eventually_ge_atTop (weightTwo F.b * C / (c/2)))] with Q hQ hpow
  intro t hT
  have hp : 0 < Q := by linarith
  have hw : weightTwo F.b * C ≤ Q^(12*P.b) * (c/2) :=
    (div_le_iff₀ (by positivity : 0 < c/2)).mp hpow
  have he := (mollified_error hf (by linarith : 1 < Q) hC
    (hc Q (by linarith) t hT)).trans (mul_le_mul_of_nonneg_right hw (by positivity))
  have he' : Q^(12*P.b) * (c/2)*Q^(2-12*P.b) = c/2 * Q^2 := by
    rw [mul_comm _ (c/2),mul_assoc,← Real.rpow_add hp,
      show 12*P.b+(2-12*P.b) = (2:ℝ) by ring,Real.rpow_two]
  rw [he'] at he
  have hl := norm_le_norm_add_norm_sub
    (∑ x ∈ family Q, G F P Q 0 x (center t)) ((family Q).card:ℂ)
  rw [norm_natCast] at hl
  linarith [hnum Q hQ]

end TruthMines.Results.TwistDisks
