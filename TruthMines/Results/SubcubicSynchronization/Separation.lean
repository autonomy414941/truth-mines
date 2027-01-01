module

public import TruthMines.Results.SubcubicSynchronization.Means
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Resolving the integer cardinality from nearly invariant real mass

Suppose two sets have almost the same positive mass under *all*
short permutation words. We only need a lower bound for the smaller
one and an upper bound for the larger one. Round scaled weights down
and test the smaller set from below and a bounded subset of the
larger set from above. The additive approximation to the group mean
is sufficiently accurate to distinguish the two cardinalities.
-/

@[expose] public section

open Finset TruthMines.Core.Automata TruthMines.Core.Automata.PermutationWords TruthMines.Core.Automata.PermutationWords.Placement

namespace TruthMines.Results.SubcubicSynchronization

def errorSize (r : ℕ) := (2^r)^2+r+1

def scale (r : ℕ) := 4*(2*r+1)*errorSize r

lemma scale_pos (r : ℕ) : 0 < scale r := by
  unfold scale errorSize
  positivity

private lemma incompatible {r a : ℕ} {n t z : ℝ} (hn : 0 < n) (ha : a ≤ r)
    (hz : 1/2 < z)
    (h₁ : n*((scale r:ℝ)*z-errorSize r) ≤ a*t)
    (h₂ : ((a:ℝ)+1)*t ≤ n*((scale r:ℝ)*z+errorSize r)) : False := by
  have he : ((a:ℝ)+1)*((scale r:ℝ)*z-errorSize r) ≤
      (a:ℝ)*((scale r:ℝ)*z+errorSize r) := by
    apply le_of_mul_le_mul_left _ hn
    linarith only [mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (a:ℝ)+1),
      mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) a)]
  have hs : (0:ℝ) < scale r := by exact_mod_cast scale_pos r
  have hi := mul_lt_mul_of_pos_left hz hs
  have hh : (2*(a:ℝ)+1)*errorSize r ≤ (2*(r:ℝ)+1)*errorSize r := by gcongr
  unfold scale at he hi hs
  push_cast at he hi hs
  linarith only [he,hi,hs,hh]

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] [Nonempty Q] {P : Automaton Q α}
    {X Y : Finset Q} {q r C : ℕ} {p : Q → ℝ} {z : ℝ}

lemma separation (G : Permutes P) (hc : P.IsStronglyConnected)
    (hq : 0 < q) (hr : 0 < r) (hC : 0 < C)
    (hn : cut r (scale r*C) q ≤ Fintype.card Q)
    (hp : ∀ x, 0 ≤ p x) (hb : ∀ x, p x ≤ C) (hz : 1/2 < z)
    (hx : #X < r) (hy : #X < #Y)
    (hl : ∀ w, q*w.length ≤ Fintype.card Q^2 →
      (scale r:ℝ)*z-1 ≤ scale r * (∑ x ∈ P.image X w, p x))
    (hu : ∀ w, q*w.length ≤ Fintype.card Q^2 →
      (scale r:ℝ) * (∑ x ∈ P.image Y w, p x) ≤ scale r*z+1) : False := by
  let g (x) := ⌊(scale r:ℝ) * p x⌋₊
  let n := Fintype.card Q
  have hn' : 0 < n := Fintype.card_pos
  have hs : 0 < scale r*C := Nat.mul_pos (scale_pos _) hC
  have hw (V : Finset Q) :
      (↑(∑ x ∈ V, g x):ℝ) ≤ scale r * (∑ x ∈ V, p x) := by
    rw [Nat.cast_sum,mul_sum]
    exact sum_le_sum (fun x _ => Nat.floor_le (mul_nonneg (by positivity) (hp x)))
  have hg (x) : g x ≤ scale r*C := by
    have hh := hw {x}
    rw [sum_singleton,sum_singleton] at hh
    exact_mod_cast hh.trans (mul_le_mul_of_nonneg_left (hb x)
      (Nat.cast_nonneg (α := ℝ) (scale r)))
  refine incompatible (n := (n:ℝ)) (by positivity) (t := (↑(∑ x, g x):ℝ)) hx.le hz ?_ ?_
  · obtain ⟨w,hw',he⟩ := low G hc hq hr hs hn hx.le hg
    let V := P.image X w
    have hh : (scale r:ℝ)*(∑ x ∈ V, p x) ≤ (↑(∑ x ∈ V, g x):ℝ) + r := by
      have hh := sum_le_sum (s := V) (fun x _ => (Nat.lt_floor_add_one
        ((scale r:ℝ) * p x)).le)
      rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] at hh
      rw [Nat.cast_sum]
      exact hh.trans (add_le_add le_rfl (Nat.cast_le.mpr ((G.card X w).le.trans hx.le)))
    have hh' : (n:ℝ)*(↑(∑ x ∈ V, g x):ℝ) ≤
        (#X:ℝ)*(↑(∑ x, g x):ℝ) + n*(((2^r)^2:ℕ):ℝ) := by exact_mod_cast he
    unfold errorSize
    push_cast
    change (scale r:ℝ)*(∑ x ∈ P.image X w, p x) ≤ _ at hh
    push_cast at hh' hh
    have ht := hl w hw'
    linarith only [hh',mul_le_mul_of_nonneg_left (ht.trans hh)
      (Nat.cast_nonneg (α := ℝ) n)]
  obtain ⟨Z,hZ,hz'⟩ := exists_subset_card_eq (Nat.succ_le_of_lt hy)
  obtain ⟨w,hw',he⟩ := high G hc hq hr hs hn (show #Z ≤ r from by omega) hg
  rw [hz'] at he
  have hh : (↑(∑ x ∈ P.image Z w, g x):ℝ) ≤ scale r*z+1 :=
    (hw _).trans ((mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
      (P.image_subset_image hZ w) (fun x _ _ => hp x)) (by positivity)).trans (hu w hw'))
  have hh' : ((#X:ℝ)+1)*(↑(∑ x, g x):ℝ) ≤ (n:ℝ)*(↑(∑ x ∈ P.image Z w, g x):ℝ)
      + n*(((2^r)^2:ℕ):ℝ) := by exact_mod_cast he
  have hu' : ((2^r)^2:ℝ)+1 ≤ errorSize r := by unfold errorSize; push_cast; linarith
  push_cast at hh' hh ⊢
  linarith only [hh',mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) n),
    mul_le_mul_of_nonneg_left hu' (Nat.cast_nonneg (α := ℝ) n)]

end TruthMines.Results.SubcubicSynchronization
