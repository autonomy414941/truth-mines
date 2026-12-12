module

public import TruthMines.GeneralizedSidon.FiniteTemplates
public import TruthMines.GeneralizedSidon.Interleaving
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Ring

/-!
# Lower bounds for generalized Sidon sets

The construction for every prime and the bound on arbitrarily large intervals
are unconditional. The transfer to all sufficiently large intervals has an
explicit prime-gap hypothesis.
-/

@[expose] public section

set_option autoImplicit false
namespace TruthMines.GeneralizedSidon

theorem width_pos (g : ℕ) : 0 < width g := by
  unfold width
  split_ifs <;> omega

/-- Lift any ordered template by the prime-order Bose–Chowla set. -/
theorem lift_at_prime {g p w : ℕ} {A : Finset ℕ}
    (hAw : ∀ a ∈ A, a < w) (hAr : ∀ s, reps A A s ≤ g) (hp : p.Prime) :
    ∃ S : Finset ℕ, S.card = A.card * p ∧
      (∀ x ∈ S, 1 ≤ x ∧ x ≤ w * (p^2 - 1)) ∧ IsBTwo g S := by
  obtain ⟨D,hD,hDw,hDr⟩ := bose_chowla p hp
  have hm : 0 < p^2 - 1 := by
    have := hp.two_le
    have : p < p^2 := by nlinarith
    omega
  obtain ⟨he,hsub⟩ := interleave_size hm hAw hDw
  exact ⟨_, by rw [he,hD], hsub, interleave_bound hm hAr hDr⟩

/-- At every prime order the full size of the template lifts to an
unordered representation bound on a positive integer interval. -/
theorem lower_at_prime {g p : ℕ} (hg : 6 ≤ g) (hp : p.Prime) :
    ∃ S : Finset ℕ, S.card = size g * p ∧
      (∀ x ∈ S, 1 ≤ x ∧ x ≤ width g * (p^2 - 1)) ∧ IsBTwo g S := by
  obtain ⟨A,hA,hAw,hAr⟩ := template g hg
  rw [← hA]
  exact lift_at_prime hAw hAr hp

private theorem large_from_template {g w u v : ℕ} {A : Finset ℕ}
    (hw : 0 < w) (hg : 0 < g) (hu : 0 < u)
    (hAw : ∀ a ∈ A, a < w) (hAr : ∀ s, reps A A s ≤ g)
    (hr : u * g * w ≤ v * A.card^2) (N₀ : ℕ) :
    ∃ N ≥ N₀, ∃ S : Finset ℕ, (∀ x ∈ S, 1 ≤ x ∧ x ≤ N) ∧ IsBTwo g S ∧
      u * g * N < v * S.card^2 := by
  obtain ⟨p,hp₀,hp⟩ := Nat.exists_infinite_primes (N₀+2)
  obtain ⟨S,he,hsub,hS⟩ := lift_at_prime hAw hAr hp
  have hp₂ : p < p^2 := by nlinarith
  refine ⟨w * (p^2 - 1), ?_, S, hsub, hS, ?_⟩
  · exact le_trans (show N₀ ≤ p^2 - 1 by omega) (Nat.le_mul_of_pos_left _ hw)
  calc
    _ = u * g * w * (p^2 - 1) := by ring
    _ < u * g * w * p^2 := Nat.mul_lt_mul_of_pos_left (by omega)
      (Nat.mul_pos (Nat.mul_pos hu hg) hw)
    _ ≤ v * A.card^2 * p^2 := Nat.mul_le_mul_right _ hr
    _ = _ := by rw [he]; ring

/-- For every budget from 18 onwards, the normalised size exceeds
`√(578/475)` on arbitrarily large intervals. -/
theorem uniform_arbitrarily_large {g : ℕ} (hg : 18 ≤ g) (N₀ : ℕ) :
    ∃ N ≥ N₀, ∃ S : Finset ℕ, (∀ x ∈ S, 1 ≤ x ∧ x ≤ N) ∧ IsBTwo g S ∧
      578 * g * N < 475 * S.card^2 := by
  obtain ⟨A,hA,hAw,hAr⟩ := template g (by omega)
  exact large_from_template (width_pos g) (by omega) (by decide) hAw hAr
    (by rw [hA]; exact (uniform_ratio hg).1) N₀

/-- For every even budget from 12 onwards, the normalised size exceeds
`13/√138` on arbitrarily large intervals. -/
theorem even_arbitrarily_large {g : ℕ} (hg : 12 ≤ g) (he : g % 2 = 0) (N₀ : ℕ) :
    ∃ N ≥ N₀, ∃ S : Finset ℕ, (∀ x ∈ S, 1 ≤ x ∧ x ≤ N) ∧ IsBTwo g S ∧
      169 * g * N < 138 * S.card^2 := by
  obtain ⟨w,hw,A,hAw,hAr,hr⟩ := even_template hg he
  exact large_from_template hw (by omega) (by decide) hAw hAr hr N₀

/-- A consequence of the prime number theorem, isolated as an input for
the eventual bound. -/
def RelativePrimeGaps : Prop :=
  ∀ k : ℕ, ∃ M : ℕ, ∀ n ≥ M, ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ k * (n+1) ≤ (k+1) * p

/-- The all-interval transfer with any fixed loss factor `k/(k+1)`.
Use a prime at or below `⌊√(N / w)⌋`. -/
theorem lift_eventually (hprime : RelativePrimeGaps) {g w : ℕ} {A : Finset ℕ}
    (hw : 0 < w) (hAw : ∀ a ∈ A, a < w) (hAr : ∀ s, reps A A s ≤ g) (k : ℕ) :
    ∃ M : ℕ, ∀ N ≥ M, ∃ S : Finset ℕ, (∀ x ∈ S, 1 ≤ x ∧ x ≤ N) ∧ IsBTwo g S ∧
      (k * A.card)^2 * N ≤ ((k+1) * S.card)^2 * w := by
  obtain ⟨m, hm⟩ := hprime k
  refine ⟨m^2 * w, ?_⟩
  intro N hN
  let n := Nat.sqrt (N / w)
  have hmn : m ≤ n := Nat.le_sqrt'.mpr ((Nat.le_div_iff_mul_le hw).mpr hN)
  obtain ⟨p,hp,hpn,hkp⟩ := hm n hmn
  obtain ⟨S,he,hsub,hS⟩ := lift_at_prime hAw hAr hp
  have hpN := (Nat.le_div_iff_mul_le hw).mp (Nat.le_sqrt'.mp hpn)
  have hupper : N ≤ (n+1)^2 * w :=
    ((Nat.div_lt_iff_lt_mul hw).mp (Nat.lt_succ_sqrt' (N / w))).le
  refine ⟨S, ?_, hS, ?_⟩
  · intro x hx
    obtain ⟨hlo,hhi⟩ := hsub x hx
    rw [Nat.mul_comm] at hhi
    exact ⟨hlo, hhi.trans ((Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans hpN)⟩
  calc
    _ ≤ (k * A.card)^2 * ((n+1)^2 * w) := Nat.mul_le_mul_left _ hupper
    _ = (k * (n+1))^2 * ((A.card)^2 * w) := by ring
    _ ≤ ((k+1) * p)^2 * ((A.card)^2 * w) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hkp 2)
    _ = _ := by rw [he]; ring

/-- The four-block coefficient with any fixed loss factor `k/(k+1)`. -/
theorem lower_eventually (hprime : RelativePrimeGaps) {g : ℕ} (hg : 6 ≤ g) (k : ℕ) :
    ∃ M : ℕ, ∀ N ≥ M, ∃ S : Finset ℕ, (∀ x ∈ S, 1 ≤ x ∧ x ≤ N) ∧ IsBTwo g S ∧
      (k * size g)^2 * N ≤ ((k+1) * S.card)^2 * width g := by
  obtain ⟨A,hA,hAw,hAr⟩ := template g hg
  rw [← hA]
  exact lift_eventually hprime (width_pos g) hAw hAr k

end TruthMines.GeneralizedSidon
