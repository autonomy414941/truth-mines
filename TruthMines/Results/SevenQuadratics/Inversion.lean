module

public import TruthMines.Results.SevenQuadratics.SumAll

/-! Exact Fourier inversion, with no restriction on the level. -/

@[expose] public section

open Finset
open scoped Classical
noncomputable section

namespace TruthMines.Results.SevenQuadratics

variable {Q : Form} {X M C : ℕ} [NeZero M] [NeZero X]
  {f : I → ℤ → ℂ} {g h : ℤ → ℂ}

def weighted (Q : Form) (X : ℕ) (f : I → ℤ → ℂ) (g h : ℤ → ℂ) (n : ℤ) :=
  ∑ p ∈ box (interval X) with Q.eval p = n, weight f g h p

omit [NeZero M] in
lemma no_wrap (hM : 2*C < M) {a b : ℤ} (ha : |a| ≤ (C:ℤ)*X*X)
    (hb : |b| ≤ (C:ℤ)*X*X) :
    (a : Sample M X) = b ↔ a = b := by
  refine ⟨fun he ↦ ?_,fun h ↦ by rw [h]⟩
  have ht : 2*((C:ℤ)*X*X) < (Period M X:ℤ) := by
    unfold Period
    rw [← mul_assoc,← mul_assoc]
    exact_mod_cast Nat.mul_lt_mul_of_pos_right
      (Nat.mul_lt_mul_of_pos_right hM (NeZero.pos X)) (NeZero.pos X)
  rcases lt_trichotomy a b with h|h|h
  · linarith [residue_step h he,abs_le.mp ha,abs_le.mp hb]
  · exact h
  · linarith [residue_step h he.symm,abs_le.mp ha,abs_le.mp hb]

lemma inversion (Q : Form) (hM : 2*C < M)
    (hb : ∀ p ∈ box (interval X), |Q.eval p| ≤ (C:ℤ)*X*X)
    {n : ℤ} (hn : |n| ≤ (C:ℤ)*X*X) (f : I → ℤ → ℂ) (g h : ℤ → ℂ) :
    (Period M X:ℂ) * weighted Q X f g h n =
      ∑ k : Sample M X, wave k (-n) * expBox Q (wave k) (interval X) f g h := by
  simp only [weighted,expBox,sum_filter,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun p hp ↦ ?_
  have hpol := no_wrap hM (hb p hp) hn
  have hp' : ∑ k : Sample M X, wave k (-n) * wave k (Q.eval p) =
      if Q.eval p = n then (Period M X:ℂ) else 0 := by
    simp_rw [← AddChar.map_add_eq_mul,wave_apply]
    rw [ortho]
    simp only [Int.cast_add,Int.cast_neg,neg_add_eq_zero,eq_comm (a := (n : Sample M X)),hpol]
  simp only [← mul_assoc (wave _ (-n)),← sum_mul,hp',weight,ite_mul,mul_ite,mul_zero,zero_mul]

lemma weighted_bound (Q : Form) (hM : 2*C < M)
    (hb : ∀ p ∈ box (interval X), |Q.eval p| ≤ (C:ℤ)*X*X)
    {ε : ℝ} (he : 0 ≤ ε)
    (ha : sampleMass Q X f g h (univ : Finset (Sample M X)) ≤ ε * (X:ℝ)^7) (n : ℤ) :
    ‖weighted Q X f g h n‖ ≤ ε * (X:ℝ)^5 := by
  by_cases hn : |n| ≤ (C:ℤ)*X*X
  · apply le_of_mul_le_mul_left _ (qpos (Period M X))
    rw [← Complex.norm_natCast (Period M X), ← norm_mul,inversion Q hM hb hn,
      Complex.norm_natCast]
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_mul,wave_norm,one_mul]
    refine ha.trans ?_
    have hm : 1 ≤ (M:ℝ) := by exact_mod_cast NeZero.pos M
    unfold Period
    push_cast
    calc
      _ = 1 * X * (X:ℝ) * (ε * (X:ℝ)^5) := by ring
      _ ≤ _ := by gcongr
  · have hs : (box (interval X)).filter (fun p ↦ Q.eval p = n) = ∅ := by
      exact filter_eq_empty_iff.mpr fun p hp he ↦ hn (he ▸ hb p hp)
    rw [weighted,hs,sum_empty,norm_zero]
    positivity

/-- A generalized von Neumann estimate with one input small on progressions. -/
theorem one_cancellation (Q : Form) (hQ : Q.Generic) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {X : ℕ} [NeZero X] {f : I → ℤ → ℂ} {g h : ℤ → ℂ},
      BoxInputs X f g h → Cancels X f g h δ → ∀ n : ℤ,
        ‖weighted Q X f g h n‖ ≤ ε * (X:ℝ)^5 := by
  obtain ⟨C,hC⟩ := (degree_eval Q).size
  let M := 2*C+32
  have hM : 32 ≤ M := by unfold M; omega
  have : NeZero M := ⟨by omega⟩
  obtain ⟨δ,hδ,ha⟩ := sum_all hQ hM he
  refine ⟨δ,hδ,?_⟩
  intro X hx f g h hb hc n
  exact weighted_bound Q (M := M) (C := C) (by unfold M; omega) (fun _ hp ↦ hC hp)
    he.le (ha hb hc) n

end TruthMines.Results.SevenQuadratics
