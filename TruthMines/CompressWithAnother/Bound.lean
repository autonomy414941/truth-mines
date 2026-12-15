import Mathlib.Analysis.Real.Sqrt
import TruthMines.CompressWithAnother.Tradeoff

/-!
# An upper bound for the compress-with-another threshold

For a prescribed state of a strongly connected synchronizing automaton, the
shortest word merging it with *some* different state has length at most
`n(n+1)/3`, and asymptotically at most `(2 - √3 + o(1)) n²`. This is a partial
result toward [Szykuła, Conjecture 6](https://arxiv.org/abs/2608.24245),
which asks for a linear bound.
-/

open TruthMines.CernyCubicResetBound Finset

namespace TruthMines.CompressWithAnother

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {A : Automaton Q α}

omit [DecidableEq Q] in
private lemma last_isolated (hsync : A.IsSynchronizing)
    (hn : 2 ≤ Fintype.card Q) (q : Q) :
    ∃ (T : ℕ) (p : Q) (w : List α), Isolated A q T ∧ p ≠ q ∧
      A.eval p w = A.eval q w ∧ w.length ≤ T+1 := by
  classical
  have hex : ∃ t, ¬ Isolated A q t := by
    obtain ⟨w, _, he⟩ := hsync
    obtain ⟨p, _, hp⟩ := exists_mem_ne (show 1 < #(univ : Finset Q) by simpa) q
    exact ⟨w.length, fun h => h p ⟨hp.symm, w, le_rfl, (he q).trans (he p).symm⟩⟩
  let s := Nat.find hex
  have hprev (j : ℕ) (hj : j < s) : Isolated A q j := not_not.mp (Nat.find_min hex hj)
  have h : ¬ Isolated A q s := Nat.find_spec hex
  unfold Isolated at h
  push Not at h
  obtain ⟨p, hne, w, hw, he⟩ := h
  have hp : 0 < w.length := by
    by_contra! hz
    rw [List.eq_nil_of_length_eq_zero (by omega : w.length = 0)] at he
    exact hne he
  exact ⟨s - 1, p, w, hprev _ (by omega),
    hne.symm, he.symm, by omega⟩

/-- An explicit bound valid for every size, without unspecified constants. -/
theorem compress_with_another_finite (hsync : A.IsSynchronizing)
    (hsc : A.IsStronglyConnected) (hn : 2 ≤ Fintype.card Q) (q : Q) :
    ∃ (p : Q) (w : List α), p ≠ q ∧ A.eval p w = A.eval q w ∧
      3*w.length ≤ Fintype.card Q * (Fintype.card Q + 1) := by
  obtain ⟨T, p, w, hT, hp, he, hw⟩ := last_isolated hsync hn q
  exact ⟨p, w, hp, he, (Nat.mul_le_mul_left 3 hw).trans (hT.finite_bound hsync hsc hn)⟩

private lemma optimize {c n k m C : ℝ} (hc : 0 ≤ c) (hn : 0 ≤ n) (hk : 0 < k)
    (hsize : k*C ≤ n) (hlarge : m+c*n ≤ n^2 + C*n)
    (hsmall : 2*k*m ≤ k*c^2 + n^2 + C*n) (hk' : 1 ≤ k) :
    k*m ≤ (k*(2-Real.sqrt 3)+1)*n^2 := by
  have hs : C ≤ n := by nlinarith
  have hs' : k*C*n ≤ n^2 := by simpa [sq] using mul_le_mul_of_nonneg_right hsize hn
  by_cases h : (Real.sqrt 3-1)*n ≤ c
  · linarith only [mul_le_mul_of_nonneg_left hlarge hk.le, hs',
      mul_le_mul_of_nonneg_right h (mul_nonneg hk.le hn)]
  · have hh : c^2 ≤ ((Real.sqrt 3-1)*n)^2 := by
      exact pow_le_pow_left₀ hc (le_of_not_ge h) 2
    have he : ((Real.sqrt 3-1)*n)^2 = 2*(2-Real.sqrt 3)*n^2 := by
      rw [mul_pow, sub_sq, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
      ring
    rw [he] at hh
    linarith only [hsmall, mul_le_mul_of_nonneg_left hh hk.le, mul_le_mul_of_nonneg_right hs hn]

/-- **Compressing a prescribed state with another.** For every positive
`ε`, in all sufficiently large strongly connected synchronizing automata, each
state admits a collision with a different state in at most
`(2 - √3 + ε)n²` steps. The threshold is uniform over the alphabet. -/
theorem compress_with_another (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ {Q α : Type*} [Fintype Q] [DecidableEq Q] (A : Automaton Q α),
      A.IsSynchronizing → A.IsStronglyConnected → N ≤ Fintype.card Q →
      ∀ q : Q, ∃ (p : Q) (w : List α), p ≠ q ∧ A.eval p w = A.eval q w ∧
        (w.length : ℝ) ≤ (2 - Real.sqrt 3 + ε) * (Fintype.card Q : ℝ)^2 := by
  obtain ⟨k, hk⟩ := exists_nat_gt (1/ε)
  have hk' : 0 < (k : ℝ) := lt_trans (by positivity) hk
  have hkpos : 0 < k := Nat.cast_pos.mp hk'
  obtain ⟨C, hC⟩ := tradeoff k hkpos
  refine ⟨max 2 (k*C), ?_⟩
  intro Q α _ _ A hsync hsc hn q
  let : Nonempty Q := ⟨q⟩
  obtain ⟨hn, hsize⟩ := max_le_iff.mp hn
  obtain ⟨T,p,w,hT,hp,he,hw⟩ := last_isolated hsync hn q
  obtain ⟨c, _, hlarge, hsmall⟩ := hC A hsync hsc hn q T hT
  have hu := optimize (c := c) (n := Fintype.card Q) (k := k) (m := ((T+1 : ℕ) : ℝ)) (C := C)
    (by positivity) (by positivity) hk' (by exact_mod_cast hsize)
    (by exact_mod_cast hlarge) (by exact_mod_cast hsmall) (by exact_mod_cast hkpos)
  refine ⟨p, w, hp, he, ?_⟩
  apply le_of_mul_le_mul_left _ hk'
  rw [← mul_assoc]
  have hc : (k : ℝ)*(2-Real.sqrt 3)+1 ≤ k*(2-Real.sqrt 3+ε) := by
    linarith only [(div_lt_iff₀ hε).mp hk]
  exact ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hw) hk'.le).trans hu).trans
    (mul_le_mul_of_nonneg_right hc (sq_nonneg _))

end TruthMines.CompressWithAnother
