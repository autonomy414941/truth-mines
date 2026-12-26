module

public import TruthMines.Results.DeligneEulerSums.Primitive
public import TruthMines.Core.NumberTheory.Transcendence.MixedTate.Hoffman.Independence

/-!
# Odd generators for the path to the extra endpoint

We raise the IA level of the two paths together. The distribution
identity in depth one with denominator `2^(n-1)` then makes the
ordinary associator's motion even relative to the new endpoint's
motion. In weight one the missing generator comes from Kummer theory.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Results.DeligneEulerSums

open TruthMines.Core.NumberTheory.Transcendence.Curves Series
open TruthMines.Core.NumberTheory.Transcendence.MixedTate.Hoffman Actor

variable {A B : Series₂} {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
    {r : Actor A Γ} {n i : ℕ} {a : ℂ} {s : Γ}

namespace Shift

variable (k : Shift r)

private theorem separating (w : List Bool) (hw : w.count true = 1)
    (hs : k.Level i s) (hm : r.move w s ≠ 0) (hi : i < w.length) :
    r.move w ((r.g*s)/(s^(5^i)*r.g)) ≠ 0 := by
  have ht := (hs.pow (5^i)).ia.ker
  have e : r.move w ((r.g*s)/(s^(5^i)*r.g)) =
      ((5:ℂ)^w.length - 5^i) * r.move w s := by
    rw [move_div hw (by simp only [map_mul, hs.ia.ker, ht, mul_one, one_mul]),
      r.acts_g.move hw, move_add hw ht, move_pow hw hs.ia.ker]
    push_cast
    ring
  rw [e]
  apply mul_ne_zero _ hm
  rw [sub_ne_zero]
  exact_mod_cast (pow_lt_pow_right₀ (by decide : 1 < 5) hi).ne'

theorem lift_move (w : List Bool) (hw : w.count true = 1) (hk : r.χ s = 1)
    (hm : r.move w s ≠ 0) (hi : i ≤ w.length) :
    ∃ t, k.Level i t ∧ r.move w t ≠ 0 := by
  induction i with
  | zero => exact ⟨s, ⟨⟨hk, orderGE_zero _⟩, orderGE_zero _⟩, hm⟩
  | succ i ih =>
    obtain ⟨t, ht, ht'⟩ := ih (by omega)
    exact ⟨_, ht.raise, k.separating w hw ht ht' hi⟩

theorem z_initial (hs : r.IA n s) {w : List Bool} (hw : w.length ≤ n) :
    r.Z s w - A w = period ^ w.length * r.Δ r.ι s w :=
  (ordinaryShift r).initial r.aug_assoc (s := s) (hs.map _) hw

theorem simultaneous (hn : 2 ≤ n) (ho : Odd n) :
    ∃ t, k.Level n t ∧ r.Δ r.ι t (word [n]) ≠ 0 := by
  have hw := singleton_weight (n := n) (by omega)
  obtain ⟨s,hs,hm⟩ := r.nonflat hn ho
  have hm' : r.move (word [n]) s ≠ 0 := by
    intro he
    apply hm
    exact r.delta_zero hs.ord hw.le (sub_eq_zero.mp he)
  obtain ⟨t,ht,he⟩ := k.lift_move (word [n]) (by simp) hs.ker hm' hw.ge
  refine ⟨t,ht,?_⟩
  intro h
  apply he
  rw [move, z_initial ht.ia hw.le]
  exact mul_eq_zero_of_right _ h

end Shift

/-- Distribution at the pair of endpoints of order dividing two. -/
def Distribution (A B : Series₂) : Prop :=
  ∀ n : ℕ, 2 ≤ n → (2:ℂ)^(n-1) * B (word [n]) =
    (1 - 2^(n-1)) * A (word [n])

/-- The arithmetic data at the two endpoints. -/
structure Generators (k : Shift r) (B : Series₂) : Prop where
  shuffle : IsShuffle B
  orbit (s : Γ) : IsShuffle (k.point B s)
  ordinary (s : Γ) : IsShuffle (r.Z s)
  distribution : Distribution A B
  preserves (s : Γ) : Distribution (r.Z s) (k.point B s)
  kummer : ∃ s, r.χ s = 1 ∧ k.D s [false] = 0 ∧ k.D s [true] ≠ 0

namespace Generators
variable {k : Shift r} (h : Generators k B)
include h

theorem first : ∃ a s, Test k (word [1]) a s := by
  obtain ⟨s,hk,hf,ht⟩ := h.kummer
  have hi := r.ker_ia hk
  have hp := k.primitive h.shuffle (k.first s) (h.orbit s)
  refine ⟨k.D s [true], s, ⟨hi.mono (by decide), k.first s⟩, by decide, ht,
    hp.pivot (by decide) (fun _ => hf) ?_, Layer.of_order _ _ ?_⟩
  · change Multiple _ (k.D s [true] - k.D s [true])
    rw [sub_self]
    exact .zero _
  · exact (hi.map _).mono (by decide : 2 ≤ 3)

theorem leading (hn : 2 ≤ n) (hs : k.Level n s) :
    (2:ℂ)^(n-1) * k.D s (word [n]) =
      (1 - 2^(n-1)) * r.Δ r.ι s (word [n]) := by
  have hw := singleton_weight (n := n) (by omega)
  have e := congrArg₂ (· - ·) (h.preserves s n hn) (h.distribution n hn)
  rw [← mul_sub, ← mul_sub, k.initial h.shuffle.nil hs.ord hw.le,
    Shift.z_initial hs.ia hw.le] at e
  apply mul_right_cancel₀ (pow_ne_zero (word [n]).length period_ne)
  rw [mul_right_comm _ _ (period ^ _), mul_right_comm (1 - _) _ (period ^ _),
    mul_assoc, mul_assoc]
  exact e

theorem higher (hn : 2 ≤ n) (ho : Odd n) : ∃ a s, Test k (word [n]) a s := by
  obtain ⟨s, hs, hd⟩ := k.simultaneous hn ho
  let a := r.Δ r.ι s (word [n]) / (2:ℂ)^(n-1)
  have nz : (2:ℂ)^(n-1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have Aeq : r.Δ r.ι s (word [n]) = 2^(n-1) * a := (mul_div_cancel₀ _ nz).symm
  have Beq : k.D s (word [n]) - a = -(2^(n-1) * a) := by
    have e := h.leading hn hs
    rw [Aeq, mul_left_comm] at e
    have f := mul_left_cancel₀ nz e
    rw [f]; ring
  have even : Multiple (2*a) (2^(n-1) * a) := by
    refine ⟨(2:ℤ_[2])^(n-2), ?_⟩
    rw [map_pow, map_ofNat]
    rw [show n-1 = n-2+1 by omega, pow_succ]
    ring
  have hw := singleton_weight (n := n) (by omega)
  refine ⟨a, s, hw.symm ▸ hs, by omega, div_ne_zero hd nz, ?_, ?_⟩
  · apply (k.primitive h.shuffle hs.ord (h.orbit s)).pivot (by omega) (by omega)
    rw [Beq]
    simpa using (Multiple.zero _).sub even
  · rw [hw, word_depth, List.length_singleton]
    have hp := (Shift.ordinaryShift r).primitive r.kz.toIsShuffle
      (s := s) (hs.ia.map _) (h.ordinary s)
    exact hp.layer (by omega) (by omega) (by rw [show (Shift.ordinaryShift r).D = r.Δ r.ι from rfl, Aeq]; exact even)

theorem tests (x : Index) : ∃ a s, Test k (word x.val) a s := by
  apply Deligne.test _ x.property
  intro n ho
  by_cases hn : 2 ≤ n
  · exact h.higher hn ho
  have := pos_of_odd ho
  obtain rfl : n = 1 := by omega
  exact h.first

end Generators

end TruthMines.Results.DeligneEulerSums
