module

public import TruthMines.Results.FourRendezvous.Statement
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import TruthMines.Results.FourRendezvous.CoverContradiction
import TruthMines.Results.FourRendezvous.TwoNinths

/-!
# Solutions for subquadratic four-state rendezvous
-/

open Finset TruthMines.Core.Automata

open TruthMines.Core.Automata.SubsetReset

namespace TruthMines.Results.FourRendezvous

public theorem four_rendezvous_at_scale.{u, v} :
    Claim.four_rendezvous_at_scale.{u, v} := by
  intro Q α _ _ A hs hn N hN hm
  have ht : ¬ NoFour A (2048*N^63) := by
    intro hf
    by_cases h : 4 ≤ Fintype.card A.SinkState
    · have hle : Fintype.card A.SinkState ≤ Fintype.card Q := Fintype.card_subtype_le _
      exact Cover.strong_impossible (A.sinkAutomaton_isSynchronizing hs)
        A.sinkAutomaton_isStronglyConnected ⟨hN,hle.trans hm,h⟩ hf.sink
    · have hlt := hf.small_sink hs hn (N := 3) (by omega)
      have := hm.trans (Nat.pow_le_pow_right (by omega) (by decide : 32 ≤ 63))
      omega
  unfold NoFour FiberBound at ht
  push Not at ht
  obtain ⟨w,hw,y,hy⟩ := ht
  exact ⟨w,y,hy,hw⟩

private lemma choose_scale {n K : ℕ} (hn : 4 ≤ n) (hK : 2 ≤ K) :
    ∃ N, K ≤ N ∧ n ≤ N^32 ∧ N^32 ≤ K^32*n := by
  have hex : ∃ t, K ≤ t ∧ n ≤ t^32 := by
    refine ⟨K+n,by omega,?_⟩
    have := Nat.pow_le_pow_right (show 0 < K+n by omega) (by decide : 1 ≤ 32)
    rw [pow_one] at this
    omega
  let N := Nat.find hex
  obtain ⟨hl,hu⟩ : K ≤ N ∧ n ≤ N^32 := Nat.find_spec hex
  refine ⟨N,hl,hu,?_⟩
  by_cases he : K = N
  · rw [← he]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have ht : (N-1)^32 < n := by
    by_contra! h
    exact Nat.find_min hex (show N-1 < N by omega) ⟨by omega,h⟩
  have hN : N ≤ K*(N-1) :=
    le_trans (by omega : N ≤ 2*(N-1)) (Nat.mul_le_mul_right _ hK)
  refine (Nat.pow_le_pow_left hN 32).trans ?_
  rw [mul_pow]
  exact Nat.mul_le_mul_left _ ht.le

public theorem four_rendezvous_subquadratic.{u, v} :
    Claim.four_rendezvous_subquadratic.{u, v} := by
  let K := (2:ℕ)^60
  refine ⟨2048^32 * (K^32)^63,?_⟩
  intro Q α _ _ A hs hn
  obtain ⟨N,hN,hm,hsize⟩ := choose_scale hn (by decide : 2 ≤ K)
  obtain ⟨w,y,hy,hw⟩ := four_rendezvous_at_scale.{u, v} A hs hn hN hm
  refine ⟨w,y,hy,(Nat.pow_le_pow_left hw _).trans ?_⟩
  rw [mul_pow,← pow_mul,mul_comm 63 32,pow_mul,mul_assoc,← mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsize _)

public theorem four_rendezvous_finite.{u, v} :
    Claim.four_rendezvous_finite.{u, v} := by
  intro k hk
  obtain ⟨N,C,_,hC⟩ := noFour_bound k hk
  let D := C + 18*k*(4+N^2)
  refine ⟨D+18*k,?_⟩
  intro Q α _ _ A hsync hn
  let n := Fintype.card Q
  let B := (4*k+5)*n^2 + D*n
  let T := B/(18*k) + 1
  have hfour : ¬ NoFour A T := by
    intro h
    apply (Nat.lt_mul_div_succ B (by positivity : 0 < 18*k)).not_ge
    change 18*k*T ≤ B
    by_cases hsize : N ≤ Fintype.card A.SinkState
    · obtain ⟨x, hx⟩ := A.sinkFinset_nonempty_of_isSynchronizing hsync
      have : Nonempty A.SinkState := ⟨⟨x,hx⟩⟩
      have hu := hC A.sinkAutomaton (A.sinkAutomaton_isSynchronizing hsync)
        A.sinkAutomaton_isStronglyConnected hsize T h.sink
      have hle : Fintype.card A.SinkState ≤ n := Fintype.card_subtype_le _
      exact hu.trans (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle 2))
        (Nat.mul_le_mul (Nat.le_add_right _ _) hle))
    · have hlt : T < (4+N^2)*n := h.small_sink hsync hn (by omega)
      have := Nat.mul_le_mul_left (18*k) hlt.le
      unfold B D
      linarith only [this,Nat.zero_le (C*n),Nat.zero_le ((4*k+5)*n^2)]
  unfold NoFour FiberBound at hfour
  push Not at hfour
  obtain ⟨w, hw, y, hy⟩ := hfour
  refine ⟨w,y,hy,?_⟩
  have hprod : 18*k*w.length ≤ 18*k*(B/(18*k)+1) := Nat.mul_le_mul_left _ hw
  have hdiv := Nat.mul_div_le B (18*k)
  have he : 18*k ≤ 18*k*n := Nat.le_mul_of_pos_right _ (by unfold n; omega)
  change 18*k*w.length ≤ (4*k+5)*n^2 + (D+18*k)*n
  rw [Nat.mul_add, Nat.mul_one] at hprod
  have htot : 18*k*w.length ≤ B + 18*k*n := by omega
  exact htot.trans (le_of_eq (by unfold B; ring))

public theorem four_rendezvous.{u, v} :
    Claim.four_rendezvous.{u, v} := by
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (1/ε)
  have hk' : 0 < (k : ℝ) := lt_trans (by positivity) hk
  obtain ⟨C, hC⟩ := four_rendezvous_finite.{u, v} k (Nat.cast_pos.mp hk')
  refine ⟨max 4 C, ?_⟩
  intro Q α _ _ A hsync hn
  obtain ⟨hn,hc⟩ := max_le_iff.mp hn
  obtain ⟨w,y,hy,hw⟩ := hC A hsync hn
  refine ⟨w,y,hy,?_⟩
  have hu : 18*k*w.length ≤ (4*k+6)*Fintype.card Q^2 := by
    linarith only [hw,Nat.mul_le_mul_right (Fintype.card Q) hc]
  have hu' : 18*(k : ℝ)*w.length ≤ (4*k+6 : ℝ)*(Fintype.card Q : ℝ)^2 := by
    exact_mod_cast hu
  have hcoef : 4*(k : ℝ)+6 ≤ 18*k*(2/9+ε) := by
    linarith only [(div_lt_iff₀ hε).mp hk]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 18*(k : ℝ))
  rw [← mul_assoc]
  exact hu'.trans (mul_le_mul_of_nonneg_right hcoef (sq_nonneg _))

end TruthMines.Results.FourRendezvous
