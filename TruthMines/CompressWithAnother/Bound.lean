import Mathlib.Analysis.Real.Sqrt
import TruthMines.CompressWithAnother.Tradeoff
import TruthMines.CompressWithAnother.QuarterBalance

/-!
# An upper bound for the compress-with-another threshold

For a prescribed state of a strongly connected synchronizing automaton, the
shortest word merging it with *some* different state has length at most
`n(n+1)/3`, and asymptotically at most `((√1577 - 19)²/2048 + o(1)) n²`.
This is a partial result toward [Szykuła, Conjecture 6](https://arxiv.org/abs/2608.24245),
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
    (hsize : k*C ≤ n) (hlarge : 32*m + 19*c*n ≤ 19*n^2 + C*n)
    (hsmall : 2*k*m ≤ k*c^2 + n^2 + C*n) (hk' : 1 ≤ k) :
    k*m ≤ (k*((Real.sqrt 1577 - 19)^2/2048)+1)*n^2 := by
  have hs : C ≤ n := by nlinarith
  have hs' : k*C*n ≤ n^2 := by simpa [sq] using mul_le_mul_of_nonneg_right hsize hn
  let r := (Real.sqrt 1577 - 19)/32
  let b := (Real.sqrt 1577 - 19)^2/2048
  have he : 32*b + 19*r = 19 := by
    unfold r b
    linarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1577)]
  change k*m ≤ (k*b+1)*n^2
  by_cases h : r*n ≤ c
  · linarith only [mul_le_mul_of_nonneg_left hlarge hk.le, hs', sq_nonneg n,
      mul_le_mul_of_nonneg_right h (mul_nonneg hk.le hn), congrArg (· * (k*n^2)) he]
  · have hh : c^2 ≤ (r*n)^2 := pow_le_pow_left₀ hc (le_of_not_ge h) 2
    have hr : (r*n)^2 = 2*b*n^2 := by unfold r b; ring
    rw [hr] at hh
    linarith only [hsmall, mul_le_mul_of_nonneg_left hh hk.le, mul_le_mul_of_nonneg_right hs hn]

/-- **Compressing a prescribed state with another.** For every positive
`ε`, in all sufficiently large strongly connected synchronizing automata, each
state admits a collision with a different state in at most
`((√1577 - 19)²/2048 + ε)n²` steps. The threshold is uniform over the alphabet. -/
theorem compress_with_another_priced (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ {Q α : Type*} [Fintype Q] [DecidableEq Q] (A : Automaton Q α),
      A.IsSynchronizing → A.IsStronglyConnected → N ≤ Fintype.card Q →
      ∀ q : Q, ∃ (p : Q) (w : List α), p ≠ q ∧ A.eval p w = A.eval q w ∧
        (w.length : ℝ) ≤ ((Real.sqrt 1577 - 19)^2/2048 + ε) * (Fintype.card Q : ℝ)^2 := by
  obtain ⟨k, hk⟩ := exists_nat_gt (1/ε)
  have hk' : 0 < (k : ℝ) := lt_trans (by positivity) hk
  have hkpos : 0 < k := Nat.cast_pos.mp hk'
  obtain ⟨C, hC⟩ := priced_tradeoff k hkpos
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
  have hc : (k : ℝ)*((Real.sqrt 1577 - 19)^2/2048)+1 ≤ k*((Real.sqrt 1577 - 19)^2/2048+ε) := by
    linarith only [(div_lt_iff₀ hε).mp hk]
  exact ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hw) hk'.le).trans hu).trans
    (mul_le_mul_of_nonneg_right hc (sq_nonneg _))

private lemma quarter_optimize {k n c r l m D C : ℝ}
    (hk : 0 < k) (hc : 0 ≤ c) (hn : 0 ≤ n) (hC : C ≤ n)
    (hD : 0 ≤ D) (hlarge : k*(4*D+2) ≤ n) (hr : r+c=n) (hl : l ≤ D*n)
    (hprice : m ≤ (31/57 : ℝ)*(r*n+4*l) + (5496311/581981400 : ℝ)*n^2+2*n)
    (hsmall : 2*k*m ≤ k*c^2+n^2+C*n) :
    k*m ≤ (k*(2051/10000 : ℝ)+1)*n^2 := by
  by_cases h : (1601/2500 : ℝ)*n ≤ c
  · have hR : r ≤ (899/2500 : ℝ)*n := by linarith only [h,hr]
    have hM : r*n+4*l ≤ (899/2500 : ℝ)*n^2+4*D*n := by
      linarith only [mul_le_mul_of_nonneg_right hR hn,hl]
    have hb : (31/57 : ℝ)*(899/2500)+(5496311/581981400) ≤ (2051/10000 : ℝ) := by
      norm_num
    have hU : m ≤ (2051/10000 : ℝ)*n^2+(4*D+2)*n := by
      linarith only [hprice, mul_le_mul_of_nonneg_left hM (by norm_num :
        (0:ℝ) ≤ 31/57), mul_le_mul_of_nonneg_right hb (sq_nonneg n),
        mul_nonneg hD hn]
    linarith only [mul_le_mul_of_nonneg_left hU hk.le, mul_le_mul_of_nonneg_right hlarge hn]
  · have hc₂ : c^2 ≤ ((1601/2500 : ℝ)*n)^2 := pow_le_pow_left₀ hc (le_of_not_ge h) 2
    have hb : (1601/2500 : ℝ)^2 ≤ 2*(2051/10000 : ℝ) := by norm_num
    have hu : c^2 ≤ (2*(2051/10000 : ℝ))*n^2 := by
      calc
        _ ≤ ((1601/2500 : ℝ)*n)^2 := hc₂
        _ = (1601/2500 : ℝ)^2*n^2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hb (sq_nonneg n)
    linarith only [hsmall, mul_le_mul_of_nonneg_left hu hk.le, mul_le_mul_of_nonneg_right hC hn]

/-- **Compressing a prescribed state with another.** In every sufficiently large
strongly connected synchronizing DFA, any specified state can be merged with
a different input state in at most `(0.2051+ε)n²` letters. The choice of
sufficient size is uniform over the automaton and its alphabet. -/
theorem compress_with_another_quarter_priced (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ {Q α : Type*} [Fintype Q] [DecidableEq Q] (A : Automaton Q α),
      A.IsSynchronizing → A.IsStronglyConnected → N ≤ Fintype.card Q →
      ∀ q : Q, ∃ (p : Q) (w : List α), p ≠ q ∧ A.eval p w = A.eval q w ∧
        (w.length : ℝ) ≤ (2051/10000 + ε) * (Fintype.card Q : ℝ)^2 := by
  obtain ⟨k, hk⟩ := exists_nat_gt (1/ε)
  have hk' : 0 < (k : ℝ) := lt_trans (by positivity) hk
  have hkpos : 0 < k := Nat.cast_pos.mp hk'
  obtain ⟨D,C,hDC⟩ := short_image_pair_tradeoff k hkpos
  refine ⟨max 2 (max C (k*(4*D+2))), ?_⟩
  intro Q α _ _ A hsync hsc hN q
  let : Nonempty Q := ⟨q⟩
  obtain ⟨hn, hmore⟩ := max_le_iff.mp hN
  obtain ⟨hC, hD⟩ := max_le_iff.mp hmore
  obtain ⟨T,p,w,hT,hp,he,hw⟩ := last_isolated hsync hn q
  obtain ⟨v,c,hv,hcard,hsmall⟩ := hDC A hsync hsc hn q T hT
  have hprice := hT.quarter_rank_price_bound hsync hsc hn v
  have hu := quarter_optimize (r := #(A.image univ v)) (c := c) (n := Fintype.card Q)
    (l := v.length) (D := D) (C := C) (m := ((T+1 : ℕ) : ℝ)) hk'
    (by positivity) (by positivity) (by exact_mod_cast hC) (by positivity) (by exact_mod_cast hD)
    (by exact_mod_cast hcard) (by exact_mod_cast hv) hprice (by exact_mod_cast hsmall)
  refine ⟨p,w,hp,he,?_⟩
  apply le_of_mul_le_mul_left _ hk'
  rw [← mul_assoc]
  have hkε : (k : ℝ)*(2051/10000 : ℝ)+1 ≤ k*(2051/10000+ε) := by
    linarith only [(div_lt_iff₀ hε).mp hk]
  exact ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hw) hk'.le).trans hu).trans
    (mul_le_mul_of_nonneg_right hkε (sq_nonneg _))

/-- The earlier coefficient follows from the improved bound. -/
theorem compress_with_another (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ {Q α : Type*} [Fintype Q] [DecidableEq Q] (A : Automaton Q α),
      A.IsSynchronizing → A.IsStronglyConnected → N ≤ Fintype.card Q →
      ∀ q : Q, ∃ (p : Q) (w : List α), p ≠ q ∧ A.eval p w = A.eval q w ∧
        (w.length : ℝ) ≤ (2 - Real.sqrt 3 + ε) * (Fintype.card Q : ℝ)^2 := by
  obtain ⟨N, hN⟩ := compress_with_another_priced ε hε
  refine ⟨N, ?_⟩
  intro Q α _ _ A hsync hsc hn q
  obtain ⟨p, w, hp, he, hw⟩ := hN A hsync hsc hn q
  refine ⟨p, w, hp, he, hw.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))⟩
  have h₁ : 39 ≤ Real.sqrt 1577 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have h₂ : Real.sqrt 3 ≤ 7/4 := by
    rw [Real.sqrt_le_iff]
    norm_num
  linarith only [h₁, h₂, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1577)]

end TruthMines.CompressWithAnother
