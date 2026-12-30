module

public import TruthMines.Results.TripleRendezvous.PriceGrowth

/-!
# Iterating the price bound

Write `q = 1 + 1/(2n)`, so that `q^n ≤ 2`. A bound of the form
`G(w) ≤ R (q^|w| - 1)` on gross increases controls all extensions by
at most `n` letters. The charging inequality then gives a smaller
coefficient on a horizon shorter by `n`. Starting with the crude cost
bound and shortening the horizon logarithmically many times makes it
impossible to erase even one cell in the first `2n` steps.
-/

@[expose] public section

open TruthMines.Core.Automata Finset

open TruthMines.Core.Automata.SubsetReset

namespace TruthMines.Results.TripleRendezvous.Pricing

variable {α : Type*} {n : ℕ}

private def q (n : ℕ) : ℚ := 1 + 1 / (2 * n : ℚ)

private lemma one_le_q (n : ℕ) : 1 ≤ q n := by unfold q; simp

private lemma q_pow (hn : 0 < n) : q n ^ n ≤ 2 := by
  let x : ℚ := 1 / (2 * (n : ℚ))
  have hn' : 1 ≤ (n : ℚ) := by exact_mod_cast (show 1 ≤ n from hn)
  have hx : 0 ≤ x := by unfold x; positivity
  have hx1 : x ≤ 1 := by unfold x; rw [div_le_iff₀ (by positivity)]; linarith
  have low : (1 / 2 : ℚ) ≤ (1 + -x) ^ n := by
    refine le_trans ?_ (one_add_mul_le_pow (a := -x) (by linarith) n)
    unfold x
    field_simp
    linarith
  have both : (1 + x) ^ n * (1 + -x) ^ n ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (mul_nonneg (by linarith) (by linarith)) (by nlinarith [sq_nonneg x])
  have hpos : 0 ≤ (1 + x) ^ n := by positivity
  change (1 + x) ^ n ≤ 2
  linarith [mul_le_mul_of_nonneg_left low hpos]

private lemma accumulate (hn : 0 < n) (G : List α → ℚ) (h0 : G [] = 0)
    (L : ℕ) (R : ℚ)
    (step : ∀ w : List α, w.length < L → ∀ a : α,
      2 * (n : ℚ) * (G (a :: w) - G w) ≤ R * q n ^ w.length)
    (w : List α) (hw : w.length ≤ L) :
    G w ≤ R * (q n ^ w.length - 1) := by
  induction w with
  | nil => simp [h0]
  | cons a w ih =>
    rw [List.length_cons] at hw ⊢
    have h := step w hw a
    have hd : G (a :: w) - G w ≤ R * q n ^ w.length / (2 * n : ℚ) := by
      rwa [le_div_iff₀ (by positivity), mul_comm]
    have hi := ih (by omega)
    calc
      G (a :: w) = G w + (G (a :: w) - G w) := by ring
      _ ≤ _ := add_le_add hi hd
      _ = _ := by rw [pow_succ]; unfold q; ring

/-- Absorb the bound on extensions into a smaller coefficient. -/
private lemma absorb {n b D R z X : ℚ} (hn : 0 < n) (hb : n ≤ b) (hD : 0 < D)
    (hprod : 16 * n^2 ≤ D * b) (hR : 8 * n ≤ R) (hz : 1 ≤ z)
    (h : D * b * X ≤ n * (D + 4 * R * z)) :
    2 * n * X ≤ R * z := by
  have hRz : 8 * n ≤ R * z := hR.trans (le_mul_of_one_le_right (by linarith) hz)
  have hbase : 8 * n^2 * D ≤ D * b * (R * z) := by
    calc
      _ = D * n * (8 * n) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hb hD.le) hRz (by positivity) (by
        have : 0 < b := hn.trans_le hb
        positivity)
  have hmain := mul_le_mul_of_nonneg_right hprod (by linarith : 0 ≤ R * z)
  have hb' : 0 < b := hn.trans_le hb
  apply le_of_mul_le_mul_left _ (show 0 < D * b by positivity)
  linarith [mul_le_mul_of_nonneg_left h hn.le, mul_nonneg (sq_nonneg n) hD.le]

variable {Q : Type*} [Fintype Q] [DecidableEq Q] {A : Automaton Q α}
    {B D b T m : ℕ} {C : Finset (Finset Q)} {p : Prices A B D b}

private def controlled (p : Prices A B D b) (C : Finset (Finset Q)) (j : ℕ) : Prop :=
  ∀ w : List α, w.length ≤ (j + 2) * Fintype.card Q →
    p.gross C w ≤ (8 + 2 ^ j : ℚ) * Fintype.card Q *
      (q (Fintype.card Q) ^ w.length - 1)

namespace Optimal

variable (opt : Optimal p C)
include opt

private lemma initial (hn : 0 < Fintype.card Q) (hm : Fintype.card Q ≤ 2 ^ m) :
    controlled p C (2*m+8) := by
  apply accumulate hn _ (Prices.gross_nil p C)
  intro w _ a
  have h1 : (Fintype.card Q : ℚ) ≤ (2 : ℚ) ^ m := by exact_mod_cast hm
  have h2 := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℚ) _) h1 2
  have h3 : 256 * (Fintype.card Q : ℚ)^2 ≤ (8 + 2 ^ (2*m+8) : ℚ) := by
    rw [pow_add, mul_comm 2 m, pow_mul]
    norm_num
    linarith
  refine le_trans (mul_le_mul_of_nonneg_left (opt.crude hn w a) (by positivity)) ?_
  have hq := one_le_pow₀ (n := w.length) (one_le_q (Fintype.card Q))
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hq)
  linarith [mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg (α := ℚ) (Fintype.card Q))]

private lemma improve (hs : A.IsSynchronizing) (hc : A.IsStronglyConnected)
    (hn : 3 ≤ Fintype.card Q) (h : NoTriple A T)
    (hb : Fintype.card Q ≤ b) (hD : 0 < D)
    (hd : 16 * (Fintype.card Q)^2 ≤ D * b) (j : ℕ)
    (ht : B + (j + 3) * Fintype.card Q ≤ T)
    (prev : controlled p C (j+1)) : controlled p C j := by
  let n := Fintype.card Q
  have hn0 : 0 < n := by unfold n; omega
  apply accumulate hn0 _ (Prices.gross_nil p C)
  intro w hw a
  have hw' : w.length < (j + 2) * n := hw
  change B + (j+3) * n ≤ T at ht
  have hlen : B + w.length + n ≤ T := by rw [Nat.add_mul] at ht hw'; omega
  have hq := one_le_pow₀ (n := w.length) (one_le_q n)
  refine absorb (Nat.cast_pos.mpr hn0) (Nat.cast_le.mpr hb) (Nat.cast_pos.mpr hD)
    (by exact_mod_cast hd) (by unfold n; nlinarith [show 0 ≤ (2 : ℚ)^j * Fintype.card Q by positivity])
    hq (opt.step hs hc hn h w hlen a ?_)
  intro u hu
  change u.length ≤ n at hu
  have hl : (u ++ w).length ≤ (j + 1 + 2) * n := by
    rw [List.length_append, Nat.add_mul, Nat.add_mul]
    rw [Nat.add_mul] at hw'
    omega
  have hp : q n ^ (u ++ w).length ≤ 2 * q n ^ w.length := by
    rw [List.length_append, pow_add]
    exact mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ (one_le_q n) hu).trans (q_pow hn0))
      (by linarith)
  refine (prev _ hl).trans ?_
  change (8 + 2 ^ (j+1) : ℚ) * n * (q n ^ (u ++ w).length - 1) ≤
    4 * ((8 + 2 ^ j : ℚ) * n) * q n ^ w.length
  have h1 : (8 + 2 ^ (j+1) : ℚ) ≤ 2 * (8 + 2 ^ j) := by rw [pow_succ]; linarith
  refine le_trans (mul_le_mul_of_nonneg_left (sub_le_self _ (by norm_num)) (by positivity)) ?_
  refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg n)) hp
    (by have := one_le_pow₀ (n := (u ++ w).length) (one_le_q n); linarith) (by positivity)) ?_
  exact le_of_eq (by ring)

/-- There is no minimizing cover with this much time remaining before a triple. -/
lemma obstruction (hs : A.IsSynchronizing) (hc : A.IsStronglyConnected)
    (hn : 3 ≤ Fintype.card Q) (h : NoTriple A T)
    (hm : Fintype.card Q ≤ 2 ^ m)
    (hb : Fintype.card Q ≤ b) (hD : 0 < D)
    (hd : 16 * (Fintype.card Q)^2 ≤ D * b)
    (ht : B + (2*m+10) * Fintype.card Q ≤ T) : False := by
  have hn0 : 0 < Fintype.card Q := by omega
  have all (j : ℕ) (hj : j ≤ 2*m+8) : controlled p C j := by
    induction hj using Nat.decreasingInduction with
    | self => exact opt.initial hn0 hm
    | of_succ j hj ih =>
      apply opt.improve hs hc hn h hb hD hd j _ ih
      exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _) ht
  obtain ⟨w, hw, hlarge⟩ := opt.large_gross hs hc hn h
    ((Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _).trans ht)
  have hsmall := all 0 (Nat.zero_le _) w hw
  have hpow : q (Fintype.card Q) ^ w.length ≤ 4 := by
    refine (pow_le_pow_right₀ (one_le_q _) hw).trans ?_
    rw [mul_comm, pow_mul]
    have hp : 0 ≤ q (Fintype.card Q) ^ Fintype.card Q :=
      zero_le_one.trans (one_le_pow₀ (one_le_q _))
    exact (pow_le_pow_left₀ hp (q_pow hn0) 2).trans (by norm_num)
  norm_num at hsmall
  have hpos : 0 < (Fintype.card Q : ℚ) := by exact_mod_cast hn0
  linarith [mul_le_mul_of_nonneg_left hpow hpos.le]

end Optimal

end TruthMines.Results.TripleRendezvous.Pricing
