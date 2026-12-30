module

public import TruthMines.Core.Automata.MassBalance.Variation

/-!
# A necessary condition for cubic reset thresholds

For each fixed density, the same state mass balances linearly many
disjoint bounded-size fibers, uniformly over *all* added prefixes
up to a positive fraction of the quadratic scale. On linear time
intervals the maximum error tends to zero.
-/

@[expose] public section

open Finset TruthMines.Core.Automata

namespace TruthMines.Core.Automata.MassBalance

/-- A constant uniform in the number of states and the alphabet. -/
def variationBound (k : ℕ) := 40000 * (1 + 1000*k)^3 * k^3

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {A : Automaton Q α}
  {p : Q → ℝ} {S J : Finset Q} {w : List α} {k L : ℕ}

/-- The coordinates tested are the disjoint fibers of `w` at labels
in `J`. Each nearly preserves mass for every prefix up to length `L`. -/
structure Balanced (A : Automaton Q α) (k L : ℕ) (p : Q → ℝ)
    (w : List α) (J : Finset Q) : Prop where
  nonneg : ∀ x, 0 ≤ p x
  size : total p ≤ 101 * Fintype.card Q
  many : Fintype.card Q ≤ 4 * k * #J
  small : ∀ j ∈ J, #(A.preimage {j} w) ≤ 10*k
  load : ∀ j ∈ J, 1/2 < A.pushMap w p j ∧ A.pushMap w p j ≤ 1000 * k + 1/2
  variation : ∀ j ∈ J, ∀ v : List α, v.length ≤ L →
    (Fintype.card Q : ℝ)^2 * (A.pushMap (v ++ w) p j - A.pushMap w p j)^2 ≤
      variationBound k * ((v.length : ℝ) + 1)

/-- The balanced family contains a fiber whenever the state space is nonempty. -/
lemma Balanced.nonempty [Nonempty Q] (T : Balanced A k L p w J) : J.Nonempty := by
  have hh := T.many
  by_contra he
  rw [not_nonempty_iff_eq_empty.mp he,card_empty,mul_zero] at hh
  exact (Fintype.card_pos (α := Q)).not_ge hh

private lemma prices {n s : ℕ} (hk : 0 < k) (hn : 50*k ≤ n) (hs : n ≤ k*s) :
    ∃ c t : ℝ, 0 < c ∧ c ≤ n ∧ c * (n:ℝ)^2 = 1200 * (k:ℝ)^2 ∧
      0 < t ∧ 6*t ≤ 1 ∧ 3*t*s = c ∧ (n:ℝ)^3 * t ≤ 400 * (k:ℝ)^3 := by
  have hn' : 50 * (k:ℝ) ≤ n := by exact_mod_cast hn
  have hs' : (n:ℝ) ≤ k * (s:ℝ) := by exact_mod_cast hs
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hn₀ : 0 < n := by omega
  have hs₀ : 0 < s := Nat.pos_of_ne_zero (by intro h; rw [h, mul_zero] at hs; omega)
  have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast Nat.succ_le_of_lt hn₀
  have hs₁ : (1:ℝ) ≤ s := by exact_mod_cast Nat.succ_le_of_lt hs₀
  let c := 1200 * (k:ℝ)^2 / (n:ℝ)^2
  let t := c / (3*s)
  have hc : 0 < c := by unfold c; positivity
  have ht : 0 < t := by unfold t; positivity
  have hprice : c * (n:ℝ)^2 = 1200 * (k:ℝ)^2 := by unfold c; field_simp
  have hprice' : 3*t*s = c := by unfold t; field_simp
  have hc' : c ≤ 1/2 := by
    unfold c
    rw [div_le_iff₀ (by positivity)]
    have he : (50 * (k:ℝ))^2 ≤ (n:ℝ)^2 := by gcongr
    linarith only [he, sq_nonneg (k:ℝ)]
  refine ⟨c, t, hc, by linarith, hprice, ht, ?_, hprice', ?_⟩
  · linarith only [hprice', hc', mul_le_mul_of_nonneg_left hs₁ ht.le]
  · have hh : (n:ℝ)^2 * t * s = 400 * (k:ℝ)^2 := by
      rw [← hprice'] at hprice
      linarith only [hprice]
    linarith only [mul_le_mul_of_nonneg_left hs' (mul_nonneg (sq_nonneg (n:ℝ)) ht.le),
      congrArg (fun r : ℝ => r*k) hh]

private lemma horizon {n : ℕ} {t : ℝ} (hn : 0 < n)
    (ht : (n:ℝ)^3 * t ≤ 400 * (k:ℝ)^3) (hl : 4 * variationBound k * (L+1) ≤ n^2) :
    400 * (1 + 1000*(k:ℝ))^3 * (n * ((L:ℝ)+1)) * t ≤ 1 := by
  have hl' : 4 * (variationBound k : ℝ) * ((L:ℝ)+1) ≤ (n:ℝ)^2 := by exact_mod_cast hl
  unfold variationBound at hl'
  push_cast at hl'
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (show (0:ℝ) < n by positivity))
  linarith only [hl', mul_le_mul_of_nonneg_left ht
    (by positivity : 0 ≤ (1 + 1000*(k:ℝ))^3 * ((L:ℝ)+1))]

/-- Every large set with a quadratic charge per loss yields a common
mass and a partition with many small, simultaneously balanced cells. -/
theorem Slow.balanced (H : Slow A k S) (hk : 0 < k) (hn : 50*k ≤ Fintype.card Q)
    (hs : Fintype.card Q ≤ k * #S) (hl : 4 * variationBound k * (L+1) ≤ Fintype.card Q ^ 2) :
    ∃ p w J, Balanced A k L p w J ∧ #S ≤ 4 * #J ∧ J ⊆ A.image S w := by
  have hn₀ : 0 < Fintype.card Q := by omega
  have : Nonempty Q := Fintype.card_pos_iff.mp hn₀
  obtain ⟨c, t, hc, hc', he, ht, ht', hu, ht₃⟩ := prices hk hn hs
  obtain ⟨p, M⟩ := exists_anchor A hc
  let ρ := t / Fintype.card Q
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hρ' : ρ * Fintype.card Q = t := by unfold ρ; field_simp
  obtain ⟨P⟩ := exists_probe A p L hρ
  obtain ⟨w, J, _, hJ, hsub, hquiet⟩ := H.quiet_fibers hk hs he hc hc' ht ht' hu M P
  have hh := horizon hn₀ ht₃ hl
  have hm : Fintype.card Q ≤ 4 * k * #J := by
    calc
      _ ≤ k * (4 * #J) := hs.trans (Nat.mul_le_mul_left k hJ)
      _ = _ := by ring
  refine ⟨p, w, J, ⟨M.nonneg, by linarith only [M.size, hc'], hm,
    fun j hj => (hquiet j hj).small, fun j hj => (hquiet j hj).load M.nonneg ht hρ' hh,
    ?_⟩, hJ, hsub⟩
  intro j hj v hv
  refine (mul_le_mul_of_nonneg_left ((hquiet j hj).variation M.nonneg ht hρ' hh v hv)
    (sq_nonneg _)).trans ?_
  unfold variationBound
  push_cast
  linarith only [mul_le_mul_of_nonneg_left ht₃
    (by positivity : 0 ≤ (1 + 1000*(k:ℝ))^3 * ((v.length:ℝ)+1))]

def height (k : ℕ) := 1000*k+2

lemma accuracy {n D v L V : ℕ} {a b : ℝ} (hn : 0 < n) (hv : v ≤ L)
    (ht : D^2 * V * (L+1) ≤ n^2)
    (hh : (n:ℝ)^2 * (a-b)^2 ≤ V * ((v:ℝ)+1)) :
    (D:ℝ)*b-1 ≤ D*a ∧ (D:ℝ)*a ≤ D*b+1 := by
  have hl : (D:ℝ)^2 * V * ((v:ℝ)+1) ≤ (n:ℝ)^2 := by
    exact_mod_cast (Nat.mul_le_mul_left (D^2*V) (Nat.succ_le_succ hv)).trans ht
  have he : ((D:ℝ)*a-D*b)^2 ≤ (1:ℝ)^2 := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < (n:ℝ)^2 by positivity)
    linarith only [hl,mul_le_mul_of_nonneg_left hh (sq_nonneg (D:ℝ))]
  obtain ⟨hl,hu⟩ := abs_le_of_sq_le_sq' he zero_le_one
  constructor <;> linarith only [hl,hu]

lemma push_preimage (A : Automaton Q α) (p : Q → ℝ) (v w : List α) (j : Q) :
    A.pushMap (v++w) p j = ∑ x ∈ A.preimage (A.preimage {j} w) v, p x := by
  rw [← A.preimage_append]
  simpa using A.sum_pushMap_eq_sum_preimage p (v ++ w) {j}

end TruthMines.Core.Automata.MassBalance
