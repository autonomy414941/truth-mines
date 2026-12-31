module

public import TruthMines.Results.CircularTrace.Inverse

/-!
# A joint rank budget for pairwise separating factors
-/

@[expose] public section

namespace TruthMines.Results.CircularTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real AverageTrace
open TruthMines.Core.InformationTheory.FiniteExperiment.Tests
open scoped ComplexConjugate

variable {x y w u U V : Bits} {p : Parameter} {i j k l m n N R M r s d : ℕ}
variable {a b c t δ ε E H B L K A S X Y : ℝ} {z v q α β γ : ℂ}
variable {f g : Signal} {P Q : Experiment Bits} {σ τ : Sym}

namespace Plan

variable (h : Plan p n R M S)
include h

lemma one_scale : 1 ≤ M*S^131 := one_le_mul_of_one_le_of_one_le h.one_count
  (one_le_pow₀ h.one)

lemma rank_budget : (capacity S^M)^R ≤ exp (M*S^131) := by
  have hs := h.pos
  rw [← pow_mul,AverageTrace.capacity,← exp_nat_mul,exp_le_exp,Nat.cast_mul,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg M)
  rw [show (131:ℕ) = 4+5+122 by decide,pow_add,pow_add]
  exact (mul_le_mul_of_nonneg_right (by linarith [h.cost_rank] : (R:ℝ) ≤ S^4)
    (by positivity : 0 ≤ S^5)).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h.one))

lemma amplify {ι : Type} [Inhabited ι] [Marks ι] {x y : List ι}
    (hN : N ≤ n) (hp : Pairing x y N d) (hK : (M:ℝ) ≤ K)
    (h₀ : Stage x y N d M K S (20*log S)) :
    ∃ (r : ℕ) (F : MarkOn ι) (z : ℂ), r+2 ≤ R ∧ Live 0 (angular S/M) r F ∧
      Disk 0 (angular S/M) 1 z ∧ exp (-(K*S^131)) ≤ ‖totalMark z F x - totalMark z F y‖ := by
  obtain ⟨X,⟨ht,hu,r,hr,F,v,hF,hv,hv',hg⟩,hl⟩ := h.reached hN hp hK h₀
  have ha := div_pos (exp_pos (-X)) h.count_pos
  have ht' := (div_le_self (exp_pos (-X)).le h.one_count).trans (h.small ht)
  have hw := Disk.of_phase ha (ht'.trans (by norm_num)) hv hv'
    (h.scale_angle ht le_rfl (by linarith [h.pos]))
  have hd := hp.proper
  refine ⟨r,F,_,h.scale_rank ht hu hr,hF.weaken le_rfl ha.le h.aperture le_rfl,
    hw.weaken le_rfl ha.le h.aperture le_rfl,?_⟩
  rw [hp.total,norm_mul,norm_pow,norm_damped v hv,← exp_nat_mul]
  have hE := h.loss_upper ht (by linarith [h.pos])
  have he : 1 ≤ K*loss S X := one_le_mul_of_one_le_of_one_le (h.one_count.trans hK)
    (by linarith [h.loss_lower ht,h.loss_large])
  have ht₁ : (d:ℝ)*(exp (-X)/M) ≤ 1 := by
    have hu : (d:ℝ) ≤ ↑(n^19:ℕ) := by
      exact_mod_cast (hd.le.trans hN).trans (Nat.le_self_pow (by decide : 19 ≠ 0) n)
    have hh := mul_le_mul hu (div_le_self (exp_pos (-X)).le h.one_count)
      ha.le (by positivity)
    linarith only [hh,h.phase_near hl]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hg (exp_pos _).le)
  rw [← exp_add,exp_le_exp]
  linarith only [he,ht₁,mul_le_mul_of_nonneg_left hE (h.count_pos.le.trans hK)]

lemma distinguish (hN : N ≤ n) (hx : x.length = N) (hy : y.length = N) (hne : x ≠ y) :
    ∃ f, State 0 (angular S/M) R f ∧ exp (-(M*S^131)) ≤ ‖f x-f y‖ := by
  obtain ⟨d,hd,hs⟩ := split_exists hx hy hne
  have hp : Pairing x y N d := ⟨hx,hy,hd,hs⟩
  obtain ⟨r,F,z,hr,hF,hz,hg⟩ := h.amplify hN hp le_rfl (h.start_at hN hp)
  have hstate := total_state hz le_rfl h.aperture hF
  exact ⟨_,hstate.weaken le_rfl le_rfl h.aperture hr,hg⟩

lemma factor (hN : N ≤ n) (hx : x.length = N) (hy : y.length = N) (hne : x ≠ y) :
    ∃ f, State 0 (angular S/M) R f ∧ f y = 0 ∧ exp (-(3*(M*S^131))) ≤ ‖f x‖ := by
  obtain ⟨f,hf,hg⟩ := h.distinguish hN hx hy hne
  have hr : R ≤ R*M := Nat.le_mul_of_pos_right _ h.positive
  have hb := (state_bound hf (h.room_many hN) hr hy.le).trans h.rank_budget
  have hu : 1 ≤ exp (M*S^131) := one_le_exp_iff.mpr (zero_le_one.trans h.one_scale)
  refine ⟨_,centered_state hf hb hu,by simp,?_⟩
  rw [norm_div,norm_mul,show ‖(2:ℂ)‖=2 by norm_num,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (exp_pos _),le_div_iff₀ (by positivity),mul_left_comm,← exp_add]
  exact (times_exp (by linarith [h.one_scale])).trans hg

end Plan

end

end TruthMines.Results.CircularTrace
