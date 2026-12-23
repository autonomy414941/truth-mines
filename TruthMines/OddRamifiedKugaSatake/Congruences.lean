module

public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

/-!
# Simultaneous simple poles at prescribed odd primes

For primes 3 or 5 modulo 8, a congruence condition on a point of
a rational conic creates a pole of order exactly one. The Chinese
remainder theorem imposes these conditions at all requested primes
using just two integral parameters.
-/

@[expose] public section
noncomputable section

namespace TruthMines.OddRamifiedKugaSatake

namespace Poles

/-- Odd primes inert in the real multiplication field of discriminant eight. -/
def Inert (p : ℕ) : Prop := p.Prime ∧ (p % 8 = 3 ∨ p % 8 = 5)

/-- Exactly one factor p divides n. -/
def Once (p n : ℕ) : Prop := p ∣ n ∧ ¬p ^ 2 ∣ n

variable {p n m k : ℕ}

theorem Inert.gt (h : Inert p) : 2 < p := by
  have := h.2
  omega

theorem Inert.nonsquare [Fact p.Prime] (h : Inert p) : ¬IsSquare (2 : ZMod p) := by
  rw [ZMod.exists_sq_eq_two_iff h.gt.ne']
  have := h.2
  omega

theorem Once.congr (h : Once p n) (e : m ≡ n [MOD p ^ 2]) : Once p m :=
  ⟨(e.dvd_iff (dvd_pow_self p (by decide : 2 ≠ 0))).mpr h.1,
    fun d => h.2 ((e.dvd_iff (dvd_refl _)).mp d)⟩

/-- Among two adjacent lifts of a root of `1 + k X²` modulo p at least
one is not a root modulo p². -/
theorem adjacent (h : Inert p) (hr : p ∣ 1 + k * n ^ 2) :
    ∃ x : ℕ, Once p (1 + k * x ^ 2) := by
  by_cases hv : p ^ 2 ∣ 1 + k * n ^ 2
  · have hk : ¬p ∣ k := fun d => h.1.not_dvd_one
      ((Nat.dvd_add_left (dvd_mul_of_dvd_left d (n ^ 2))).mp hr)
    have hn : ¬p ∣ n := fun d => h.1.not_dvd_one
      ((Nat.dvd_add_left (dvd_mul_of_dvd_right (dvd_pow d (by decide : 2 ≠ 0)) k)).mp hr)
    refine ⟨n + p, ?_⟩
    unfold Once
    rw [show 1 + k * (n + p) ^ 2 = 1 + k * n ^ 2 + p * (2 * k * n) + p ^ 2 * k by ring]
    constructor
    · exact dvd_add (dvd_add hr (dvd_mul_right _ _))
        (dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 2 ≠ 0)) _)
    · intro hw
      have he := (Nat.dvd_add_right hv).mp ((Nat.dvd_add_left (dvd_mul_right _ _)).mp hw)
      rw [sq] at he
      have hh := Nat.dvd_of_mul_dvd_mul_left h.1.pos he
      exact (h.1.dvd_mul.mp ((h.1.dvd_mul.mp hh).resolve_right hn)).elim
        (Nat.not_dvd_of_pos_of_lt (by decide) h.gt) hk
  · exact ⟨n, hr, hv⟩

theorem local_roots [Fact p.Prime] (h : Inert p) :
    ∃ x z : ℕ,
      (p % 8 = 3 ∧ Once p x ∧ Once p (1 + 2 * z ^ 2)) ∨
      (p % 8 = 5 ∧ Once p (1 + x ^ 2) ∧ z ≡ 1 [MOD p]) := by
  rcases h.2 with h₃ | h₅
  · obtain ⟨r, hr⟩ := (ZMod.exists_sq_eq_neg_two_iff (p := p) h.gt.ne').mpr (.inr h₃)
    have h₂ : (2 : ZMod p) ≠ 0 := fun e => h.nonsquare ⟨0, by rw [e, zero_mul]⟩
    have hw : p ∣ 1 + 2 * (r / 2).val ^ 2 := by
      rw [← ZMod.natCast_eq_zero_iff]
      push_cast
      rw [ZMod.natCast_zmod_val]
      field_simp
      linear_combination -hr
    obtain ⟨z, hz⟩ := adjacent h hw
    have hp : ¬p ^ 2 ∣ p := Nat.not_dvd_of_pos_of_lt h.1.pos
      (by simpa using Nat.pow_lt_pow_right h.1.one_lt (by decide : 1 < 2))
    exact ⟨p, z, .inl ⟨h₃, ⟨dvd_refl p, hp⟩, hz⟩⟩
  · obtain ⟨r, hr⟩ := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mpr (by omega)
    have hw : p ∣ 1 + 1 * r.val ^ 2 := by
      rw [← ZMod.natCast_eq_zero_iff]
      push_cast
      rw [ZMod.natCast_zmod_val]
      linear_combination -hr
    obtain ⟨x, hx⟩ := adjacent h hw
    rw [one_mul] at hx
    exact ⟨x, 1, .inr ⟨h₅, hx, Nat.ModEq.refl _⟩⟩

/-- An arbitrary finite set of inert primes is served by the same two
integers. Congruences are imposed modulo p² to prevent cancellation. -/
theorem simultaneous (P : Finset ℕ) (hP : ∀ p ∈ P, Inert p) :
    ∃ x z : ℕ, ∀ p ∈ P,
      (p % 8 = 3 ∧ Once p x ∧ Once p (1 + 2 * z ^ 2)) ∨
      (p % 8 = 5 ∧ Once p (1 + x ^ 2) ∧ z ≡ 1 [MOD p]) := by
  classical
  have h : ∀ p : ℕ, ∃ x z : ℕ, p ∈ P →
      (p % 8 = 3 ∧ Once p x ∧ Once p (1 + 2 * z ^ 2)) ∨
      (p % 8 = 5 ∧ Once p (1 + x ^ 2) ∧ z ≡ 1 [MOD p]) := by
    intro p
    by_cases hp : p ∈ P
    · have : Fact p.Prime := ⟨(hP p hp).1⟩
      obtain ⟨x, z, he⟩ := local_roots (hP p hp)
      exact ⟨x, z, fun _ => he⟩
    · exact ⟨0, 0, fun h => (hp h).elim⟩
  choose a b hab using h
  have crt (r : ℕ → ℕ) : ∃ w : ℕ, ∀ p ∈ P, w ≡ r p [MOD p ^ 2] := by
    have hs (i : ℕ) (hi : i ∈ P) : i ^ 2 ≠ 0 := pow_ne_zero _ (hP i hi).1.ne_zero
    have hc : Set.Pairwise (P : Set ℕ) (fun i j => Nat.Coprime (i ^ 2) (j ^ 2)) := by
      intro i hi j hj e
      exact ((Nat.coprime_primes (hP i hi).1 (hP j hj).1).mpr e).pow _ _
    obtain ⟨w, hw⟩ := Nat.chineseRemainderOfFinset r (fun i => i ^ 2) P hs hc
    exact ⟨w, hw⟩
  obtain ⟨x, hx⟩ := crt a
  obtain ⟨z, hz⟩ := crt b
  refine ⟨x, z, fun p hp => ?_⟩
  rcases hab p hp with ⟨h₃, ha, hb⟩ | ⟨h₅, ha, hb⟩
  · exact .inl ⟨h₃, ha.congr (hx p hp), hb.congr ((((hz p hp).pow 2).mul_left 2).add_left 1)⟩
  · exact .inr ⟨h₅, ha.congr (((hx p hp).pow 2).add_left 1),
      ((hz p hp).of_dvd (dvd_pow_self _ (by decide : 2 ≠ 0))).trans hb⟩

end Poles

end TruthMines.OddRamifiedKugaSatake
