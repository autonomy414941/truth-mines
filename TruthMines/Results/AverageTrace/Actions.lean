module

public import TruthMines.Results.AverageTrace.Band

/-!
# The two linear actions of a mask
-/

@[expose] public section

namespace TruthMines.Results.AverageTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real
open scoped ComplexConjugate

variable {σ : Type} [Inhabited σ] [Marks σ]
variable {x y w : List σ} {p : Parameter} {i j k l m n N R r s d : ℕ}
variable {a b c t u δ E B L : ℝ} {z v q : ℂ}
variable {f g h : List σ → ℂ} {α β γ : ℂ}
variable {P Q : MarkOn σ}
variable {W : ℕ → ℝ}
variable {S U : List (Tone σ)} {T : Tone σ}
variable {G : List (Gate σ)} {g₀ : Gate σ}
variable {A C D : Curve σ} {ν : ℂ}
variable {M : ℝ}
variable {K : Row} {J : Row → Curve σ}

structure Bridge (p : Parameter) (a b δ : ℝ) (r R N : ℕ) (B M : ℝ) : Prop
    extends Room p a δ R N B where
  rank : r ≤ R
  positive : 0 < b
  smaller : b ≤ a
  safe : 2*(b+10^7*a)^2 ≤ δ*b
  large : 10 ≤ M
  size : (↑N+1)*B^r ≤ exp (M/4)

lemma Bridge.top_action (H : Bridge p a b δ r R N B M) (hP : Live a δ r P) :
    Action N b δ (r+1) M (top P) := by
  constructor
  · intro F G x j
    rw [top,top,top,sub_mul]
  · intro F t ht hf x hx j hj
    rw [top,norm_mul,mul_comm]
    have hb := H.base
    have hh := hP.bound H.toRoom H.rank hx.le j
    refine mul_le_mul (hh.trans (le_trans ?_ H.size)) (hf j hj) (norm_nonneg _) (exp_pos _).le
    exact le_mul_of_one_le_left (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) N])
  · intro U c z x j
    simp only [top,trig,sum_mul,mul_assoc]
  intro z hz hf
  refine ⟨1,fun x j => z^j*readAt P x j,by norm_num,?_,by simp [top]⟩
  exact ⟨z,P,hz,by simpa,hP.weaken H.positive.le H.smaller H.nonneg (Nat.le_succ _),
    fun _ _ _ _ => rfl⟩

lemma Bridge.history_action (H : Bridge p a b δ r R N B M)
    (hg : Tone.Valid a δ r g₀.tone) : Action N b δ (r+1) M (history b g₀) := by
  have hb := H.positive
  constructor
  · intro F G x j
    simp only [history,sub_mul,sum_sub_distrib]
  · intro F t ht hf x hx j hj
    have hB := H.base
    have hn : g₀.len j ≤ N := (g₀.bounds j).2.trans hj
    have hh : ‖(exp (-b):ℂ)*conj g₀.tone.phase‖ ≤ 1 := by
      rw [norm_damped _ (by rw [Complex.norm_conj,hg.2.1]) b,exp_le_one_iff]
      linarith
    refine le_trans (b := g₀.len j*(t*B^r)) ?_ ?_
    · apply sum_norm_range
      intro i hi
      rw [norm_mul,norm_mul,norm_pow]
      exact mul_le_mul (hf i (hi.trans_le hn))
        ((mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hh)).trans
          (hg.1.bound H.toRoom H.rank hx.le i)) (by positivity) ht
    rw [mul_comm t,← mul_assoc]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ H.size) ht
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact (Nat.cast_le.mpr hn).trans (by linarith)
  · intro U c z x j
    simp only [history,trig,sum_mul,mul_sum,mul_assoc]
    rw [sum_comm]
  intro z hz hf
  let v := conj (g₀.tone.phase*z)
  have hv : ‖v‖ = 1 := by unfold v; rw [Complex.norm_conj,norm_mul,hg.2.1,hz,one_mul]
  have hw : ‖1-v‖ ≤ 10^7*a := by
    unfold v
    rw [freq_conj]
    exact (freq_mul hg.2.1).trans (by linarith [H.smaller,H.pos,hg.2.2])
  have hd := Disk.of_phase hb (H.smaller.trans H.small) hv hw H.safe
  have hs := history_live (hg.1.weaken hb.le H.smaller H.nonneg le_rfl) hb.le H.nonneg hd
  refine ⟨2,fun x j => z^j*readAt (historyMark g₀ ((exp (-b):ℂ)*v)) x j,
    by norm_num,⟨z,_,hz,by simpa,hs,fun _ _ _ _ => rfl⟩,?_⟩
  intro x hx j hj
  exact history_wave g₀ b hz x (hj.trans_eq hx.symm)

end

end TruthMines.Results.AverageTrace
