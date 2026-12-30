module

public import TruthMines.Results.TripleRendezvous.Statement
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import TruthMines.Results.TripleRendezvous.Discount
import TruthMines.Results.TripleRendezvous.OneTwelfth

/-!
# Solutions for subquadratic triple rendezvous
-/

open TruthMines.Core.Automata Finset

open TruthMines.Core.Automata.SubsetReset

namespace TruthMines.Results.TripleRendezvous

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {A : Automaton Q α}
    {T m a : ℕ}

private lemma strong_bound (hs : A.IsSynchronizing) (hc : A.IsStronglyConnected)
    (hn : 3 ≤ Fintype.card Q) (h : NoTriple A T)
    (ha : 0 < a) (hm : 0 < m) (hlog : Fintype.card Q ≤ 2 ^ m)
    (hsize : Fintype.card Q ≤ a^2 * m) :
    T < 37 * Fintype.card Q * a * m := by
  let n := Fintype.card Q
  let D := 16 * a * m
  let b := n * a
  let B := n + n * D + b * (m + 7)
  have hn0 : 0 < n := by unfold n; omega
  have hb : n ≤ b := Nat.le_mul_of_pos_right _ ha
  have hD : 0 < D := by unfold D; positivity
  have hprod : 16 * n^2 ≤ D * b := by
    calc
      _ = 16 * n * n := by ring
      _ ≤ 16 * n * (a^2 * m) := Nat.mul_le_mul_left _ hsize
      _ = D * b := by unfold D b; ring
  obtain ⟨p⟩ := Pricing.prices_exist (D := D) (B := B) hs (hn0.trans_le hb) hlog le_rfl
  obtain ⟨C, opt⟩ := Pricing.exists_optimal p
  by_contra! hbig
  apply opt.obstruction hs hc hn h hlog hb hD hprod
  refine le_trans ?_ hbig
  change B + (2*m+10)*n ≤ 37*n*a*m
  have h1 : n*a ≤ n*a*m := Nat.le_mul_of_pos_right _ hm
  have h2 : n*m ≤ n*a*m := Nat.mul_le_mul_right _ hb
  unfold B D b at *
  linarith

private lemma finite_bound (hs : A.IsSynchronizing) (hn : 3 ≤ Fintype.card Q)
    (ha : 0 < a) (hm : 0 < m) (hlog : Fintype.card Q ≤ 2 ^ m)
    (hsize : Fintype.card Q ≤ a^2 * m) :
    ∃ (w : List α) (y : Q), 3 ≤ #{x | A.eval x w = y} ∧
      w.length ≤ 37 * Fintype.card Q * a * m := by
  have ht : ¬ NoTriple A (37 * Fintype.card Q * a * m) := by
    intro h
    by_cases hsize' : 3 ≤ Fintype.card A.SinkState
    · have hle : Fintype.card A.SinkState ≤ Fintype.card Q :=
        Fintype.card_le_of_injective Subtype.val Subtype.val_injective
      have hbound := strong_bound (A.sinkAutomaton_isSynchronizing hs)
        A.sinkAutomaton_isStronglyConnected hsize' h.sink ha hm (hle.trans hlog) (hle.trans hsize)
      exact hbound.not_ge (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ hle)))
    · have hlt := noTriple_small_sink h hs hn (by omega)
      exact hlt.not_ge ((show 4 * Fintype.card Q ≤ 37 * Fintype.card Q by omega).trans
        ((Nat.le_mul_of_pos_right _ ha).trans (Nat.le_mul_of_pos_right _ hm)))
  unfold NoTriple FiberBound at ht
  push Not at ht
  obtain ⟨w, hw, y, hy⟩ := ht
  exact ⟨w, y, hy, hw⟩

private lemma choose_scale {n m : ℕ} (hm : 0 < m) (hle : m ≤ n) :
    ∃ a : ℕ, 0 < a ∧ n ≤ a^2 * m ∧ a^2 * m ≤ 4 * n := by
  have hex : ∃ a : ℕ, n ≤ a^2 * m := by
    refine ⟨n, le_trans ?_ (Nat.le_mul_of_pos_right _ hm)⟩
    rw [sq]
    exact Nat.le_mul_of_pos_right _ (hm.trans_le hle)
  let a := Nat.find hex
  have ha : n ≤ a^2 * m := Nat.find_spec hex
  have hpos : 0 < a := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h] at ha
    simp at ha
    omega
  refine ⟨a, hpos, ha, ?_⟩
  by_cases he : a = 1
  · rw [he, one_pow, one_mul]
    omega
  have hmin : (a-1)^2 * m < n :=
    lt_of_not_ge (Nat.find_min hex (show a-1 < a by omega))
  calc
    _ ≤ (2 * (a-1))^2 * m :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
    _ = 4 * ((a-1)^2 * m) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hmin.le

public theorem triple_rendezvous_subquadratic.{u, v} :
    Claim.triple_rendezvous_subquadratic.{u, v} := by
  intro Q α _ _ A hs hn
  let n := Fintype.card Q
  let m := Nat.log 2 n + 1
  have hm : 0 < m := Nat.succ_pos _
  have hlog : n ≤ 2 ^ m := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
  obtain ⟨a, ha, hsize, hle⟩ := choose_scale hm
    (show m ≤ n from Nat.log_lt_self 2 (show n ≠ 0 by unfold n; omega))
  obtain ⟨w, y, hy, hw⟩ := finite_bound hs hn ha hm hlog hsize
  refine ⟨w, y, hy, (Nat.pow_le_pow_left hw 2).trans ?_⟩
  calc
    (37 * n * a * m)^2 = 37^2 * n^2 * m * (a^2 * m) := by ring
    _ ≤ 37^2 * n^2 * m * (4 * n) := Nat.mul_le_mul_left _ hle
    _ = 74^2 * n^3 * m := by ring

public theorem triple_rendezvous_finite.{u, v} :
    Claim.triple_rendezvous_finite.{u, v} := by
  intro k hk
  obtain ⟨C, hC⟩ := noTriple_bound k hk
  refine ⟨C + 60*k, ?_⟩
  intro Q α _ _ A hsync hn
  let n := Fintype.card Q
  let B := (k+1)*n^2 + (C + 48*k)*n
  let T := B / (12*k) + 1
  have htrip : ¬ NoTriple A T := by
    intro h
    apply (Nat.lt_mul_div_succ B (by positivity : 0 < 12*k)).not_ge
    change 12*k*T ≤ B
    by_cases hsize : 3 ≤ Fintype.card A.SinkState
    · obtain ⟨x, hx⟩ := A.sinkFinset_nonempty_of_isSynchronizing hsync
      have : Nonempty A.SinkState := ⟨⟨x,hx⟩⟩
      have hu := hC A.sinkAutomaton (A.sinkAutomaton_isSynchronizing hsync)
        A.sinkAutomaton_isStronglyConnected hsize T h.sink
      have hle : Fintype.card A.SinkState ≤ n :=
        Fintype.card_le_of_injective Subtype.val Subtype.val_injective
      exact hu.trans (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle 2))
        (Nat.mul_le_mul (Nat.le_add_right _ _) hle))
    · have hlt : T < 4*n := noTriple_small_sink h hsync hn (by omega)
      have := Nat.mul_le_mul_left (12*k) hlt.le
      rw [show 12*k*(4*n) = 48*k*n by ring] at this
      exact this.trans ((Nat.mul_le_mul_right n (Nat.le_add_left _ C)).trans
        (Nat.le_add_left _ _))
  unfold NoTriple FiberBound at htrip
  push Not at htrip
  obtain ⟨w, hw, y, hy⟩ := htrip
  refine ⟨w, y, hy, ?_⟩
  have hprod : 12*k*w.length ≤ 12*k*(B / (12*k) + 1) := Nat.mul_le_mul_left _ hw
  have hdiv := Nat.mul_div_le B (12*k)
  have he : 12*k ≤ 12*k*n := Nat.le_mul_of_pos_right _ (by dsimp [n]; omega)
  change 12*k*w.length ≤ (k+1)*n^2 + (C+60*k)*n
  rw [Nat.mul_add, Nat.mul_one] at hprod
  have htot : 12*k*w.length ≤ B + 12*k*n := by omega
  exact htot.trans (le_of_eq (by unfold B; ring))

public theorem triple_rendezvous.{u, v} :
    Claim.triple_rendezvous.{u, v} := by
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (1/ε)
  have hk' : 0 < (k : ℝ) := lt_trans (by positivity) hk
  obtain ⟨C, hC⟩ := triple_rendezvous_finite.{u, v} k (Nat.cast_pos.mp hk')
  refine ⟨max 3 C, ?_⟩
  intro Q α _ _ A hsync hn
  obtain ⟨hn, hc⟩ := max_le_iff.mp hn
  obtain ⟨w, y, hy, hw⟩ := hC A hsync hn
  refine ⟨w, y, hy, ?_⟩
  have hu : 12*k*w.length ≤ (k+2)*Fintype.card Q^2 := by
    linarith [Nat.mul_le_mul_right (Fintype.card Q) hc]
  have hu' : 12*(k : ℝ)*w.length ≤ (k+2 : ℝ)*(Fintype.card Q : ℝ)^2 := by
    exact_mod_cast hu
  have hcoef : (k : ℝ) + 2 ≤ 12*k*(1/12 + ε) := by
    linarith [(div_lt_iff₀ hε).mp hk]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 12*(k : ℝ))
  rw [← mul_assoc]
  exact hu'.trans (mul_le_mul_of_nonneg_right hcoef (sq_nonneg _))

end TruthMines.Results.TripleRendezvous
