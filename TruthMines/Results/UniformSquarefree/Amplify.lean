module

public import TruthMines.Results.UniformSquarefree.Doubling

/-! # Doubling an excess over the proposed bound -/

@[expose] public section

open Real Finset SquarefreeBoxes Polynomial TruthMines.Core.NumberTheory.PowerFree
open scoped Classical
noncomputable section
namespace UniformSquarefree

lemma Input.twice {f : ℤ[X]} {d N : ℕ} {H : ℝ} (hi : Input f d N H) :
    Input f d (2*N) (2*H) := by
  refine ⟨hi.degree,hi.simple,fun i => (hi.bounded i).trans (by linarith [hi.one]),
    Nat.mul_pos (by decide) hi.pos,?_⟩
  push_cast
  linarith [hi.fits]

lemma window_twice (k N : ℕ) {H : ℝ} (hH : 1 ≤ H) (ε : ℝ) :
    window k (2*N) * (2*H)^ε =
      (2 : ℝ)^(1/(k : ℝ)+ε) * (window k N * H^ε) := by
  have hp := zero_lt_one.trans_le hH
  unfold window
  rw [Nat.cast_mul,Nat.cast_ofNat, Real.mul_rpow (by norm_num) (by positivity),
    Real.mul_rpow (by norm_num) hp.le,Real.rpow_add (by norm_num)]
  ring

lemma bounded_excess {E : ℕ → ℝ} {d N : ℕ} {H : ℝ} {f : ℤ[X]} (hi : Input f d N H)
    (V : ℕ → ℝ → ℝ) {M : ℝ} (hM : ∀ n, E n ≤ M)
    (hv : ∀ {n Y}, Input f d n Y → 0 ≤ V n Y)
    (h : ∀ {n Y}, Input f d n Y → 2 * (E n - V n Y) ≤ E (2*n) - V (2*n) (2*Y)) :
    E N ≤ V N H := by
  by_contra! hbad
  have he (i : ℕ) : ∃ n Y, Input f d n Y ∧ 2^i * (E N - V N H) ≤ E n - V n Y := by
    induction i with
    | zero => exact ⟨N,H,hi,by simp⟩
    | succ i ih =>
      obtain ⟨n,Y,hy,hu⟩ := ih
      rw [pow_succ',mul_assoc]
      exact ⟨_,_,hy.twice,(mul_le_mul_of_nonneg_left hu (by norm_num)).trans (h hy)⟩
  obtain ⟨i,hi'⟩ := pow_unbounded_of_one_lt (M / (E N - V N H)) (by norm_num : (1 : ℝ) < 2)
  obtain ⟨n,Y,hy,hu⟩ := he i
  exact ((div_lt_iff₀ (sub_pos.mpr hbad)).mp hi').not_ge
    (hu.trans ((sub_le_self _ (hv hy)).trans (hM n)))

end UniformSquarefree
