-- SPDX-License-Identifier: MIT
module

public import TruthMines.BooleanOracle.Growth

/-!
# Simultaneous feasibility of the finite construction

Rows are n-bit strings with their first bit split off. Locations use
floor(n/2) independent bits. The number of headers or queries may be
exponential in any polynomial, the clock may be any polynomial, and the
number of rounds is a constant.
-/

@[expose] public section
namespace TruthMines.BooleanOracle
open Filter Switch Rates
noncomputable section

abbrev Row (n : ℕ) := Bool × Cube (Fin (n-1))
abbrev Word (n : ℕ) := Cube (Fin (n/2))

def denominator (T : ℕ) := 10*T^2

structure Feasible (J n T k h q : ℕ) : Prop where
  rows : 1 ≤ n
  clock : 1 ≤ T
  requested : 0 < k
  word : n/2 ≤ k
  room : denominator T ≤ Fintype.card (Word n)
  cost : expense J T (denominator T) k (Fintype.card (Row n)) h q
    (Fintype.card (Word n)) ≤ 2^k
  size : 1152 * T^2 * exceptions J T (denominator T) k < 2^(n-1)

lemma row_count {n : ℕ} (hn : 1 ≤ n) : Fintype.card (Row n) = 2^n := by
  simp only [Row,Cube,Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
  rw [← pow_succ',Nat.sub_add_cancel hn]

lemma word_count (n : ℕ) : Fintype.card (Word n) = 2^(n/2) := by
  simp [Word,Cube]

lemma denominator_ok {T : ℕ} (ht : 1 ≤ T) : T+1 ≤ denominator T := by
  unfold denominator
  have he : T ≤ T^2 := Nat.le_pow (by decide)
  omega

/-- All parameters can be chosen before the gate functions and prior oracle
prefix are known. -/
theorem feasible_eventually (J : ℕ) {T h q : Seq} (ht : Poly T)
    (hclock : ∀ᶠ n in atTop, 1 ≤ T n) (hh : Exp h) (hq : Exp q) :
    ∃ k : Seq, Poly k ∧ Poly (fun n ↦ exceptions J (T n) (denominator (T n)) (k n)) ∧
      ∀ᶠ n in atTop, Feasible J n (T n) (k n) (h n) (q n) := by
  have hr : Poly (fun n ↦ denominator (T n)) := (Poly.const 10).mul (ht.pow 2)
  have hl : Poly (fun n ↦ n/2) :=
    Poly.id.le (Eventually.of_forall fun n ↦ Nat.div_le_self n 2)
  have hN : Exp (fun n ↦ Fintype.card (Row n)) := by
    refine ⟨_,Poly.id,?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (row_count hn).le
  have hW : Exp (fun n ↦ Fintype.card (Word n)) := by
    simp only [word_count]
    exact hl.exp
  obtain ⟨k,hk,hb,hg⟩ := growth J ht hr hl hN hh hq hW
  have hp := (((Poly.const 1152).mul (ht.pow 2)).mul hb).half
  refine ⟨k,hk,hb,?_⟩
  filter_upwards [eventually_ge_atTop 2,hclock,hr.half,hg,hp] with n hn hc hw he hs
  refine ⟨by omega,hc,he.1,he.2.1,?_,he.2.2,?_⟩
  · rw [word_count]
    exact hw.le
  · exact hs.trans_le (Nat.pow_le_pow_right (by decide) (by omega))

variable {J n T k : ℕ} {H Q : Type} [Fintype H] [DecidableEq H] [Fintype Q]
  {r : H → ℕ} {C : Checks (Row n) H (Word n) Q} {G : Headers (Row n) H (Word n) Q}

/-- No approximation premise. All short queries over the direct addresses
are covered simultaneously, even for an arbitrary stratified header family. -/
theorem Feasible.coding (hf : Feasible J n T k (Fintype.card H) (Fintype.card Q))
    (hu : Short T C G) (hg : Stratified r (compose C G)) (hj : ∀ h, r h < J) :
    ∃ (b : Bits (Row n) H (Word n)) (v : Row n → Bits (Row n) H (Word n)),
      (∀ i, Legal (compose C G) (v i) i) ∧
      Close (augment C b) (fun i ↦ augment C (v i)) (exceptions J T (denominator T) k) := by
  have hp := short_fits (J := J) (R := denominator T) (k := k) hu r
    (by rw [Fintype.card_fin]; exact hf.word) hf.cost
  have hd : 0 < denominator T := lt_of_lt_of_le (Nat.succ_pos T) (denominator_ok hf.clock)
  have he : 1 / (Fintype.card (Word n) : ℝ) ≤ 1 / (denominator T : ℝ) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hf.room)
  exact finite_coding hu hg hj hf.clock (denominator_ok hf.clock) he
    (cutoff_pos _ _ hf.requested) hp

end
end TruthMines.BooleanOracle
