module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.Quartic
public import Mathlib.Data.Nat.ChineseRemainder

/-!
# Simultaneous control modulo the squares of the prescribed primes

Starting at a simple root, one of the two adjacent lifts has
valuation exactly one. The Chinese remainder theorem then gives
a common height, with the original local conditions at 7 and 11.
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

open TruthMines.MixedRamification
open Matrix Entries
open scoped Matrix

namespace Bend


namespace Pencil

variable {p : ℕ}

def Exact (p t : ℕ) : Prop :=
  (height t : ZMod p) = 0 ∧ (height t : ZMod (p^2)) ≠ 0

private theorem expansion (x p : ℕ) :
    (height (x+p) : ℤ) = height x +
      p*(-960*(x : ℤ)+317520*(x : ℤ)^3) +
      (p : ℤ)^2*(-480 + 79380*(6*(x : ℤ)^2 + 4*x*p + (p : ℤ)^2)) := by
  rw [height_eq,height_eq]
  push_cast
  ring

theorem exact_exists [Fact p.Prime] (h : Progression p) : ∃ t : ℕ, Exact p t := by
  obtain ⟨x,hx,hd⟩ := simple_root h
  have hx₀ : (height x.val : ZMod p) = 0 := by
    rw [height_mod, ZMod.natCast_zmod_val]
    exact hx
  by_cases he : (height x.val : ZMod (p^2)) = 0
  · refine ⟨x.val+p,?_,?_⟩
    · rw [height_mod,Nat.cast_add,ZMod.natCast_self,add_zero,ZMod.natCast_zmod_val]
      exact hx
    intro hh
    rw [ZMod.natCast_eq_zero_iff] at he hh
    have h₁ : (p : ℤ)^2 ∣ (height x.val : ℤ) := by exact_mod_cast he
    have h₂ : (p : ℤ)^2 ∣ (height (x.val+p) : ℤ) := by exact_mod_cast hh
    rw [expansion] at h₂
    have h₃ := (dvd_add_left (dvd_mul_right ((p : ℤ)^2) _)).mp h₂
    have h₄ := (dvd_add_right h₁).mp h₃
    rw [sq] at h₄
    have hp : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Fact.out : Nat.Prime p).ne_zero
    have h₅ := (mul_dvd_mul_iff_left hp).mp h₄
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at h₅
    exact hd (by simpa using h₅)
  exact ⟨x.val,hx₀,he⟩

theorem Exact.congr {t u : ℕ} (h : Exact p t) (he : u ≡ t [MOD p^2]) : Exact p u := by
  constructor
  · have he' : (u : ZMod p) = t := (ZMod.natCast_eq_natCast_iff _ _ _).mpr
      (he.of_dvd (dvd_pow_self p (by decide : 2 ≠ 0)))
    rw [height_mod, he',← height_mod]
    exact h.1
  · rw [height_mod,(ZMod.natCast_eq_natCast_iff _ _ _).mpr he,← height_mod]
    exact h.2

def Admissible (S : Finset ℕ) : Prop := ∀ p ∈ S, Nat.Prime p ∧ Progression p

theorem Admissible.choose {S : Finset ℕ} (hs : Admissible S) :
    ∃ t : ℕ, (t : ZMod 7) = 0 ∧ (t : ZMod 11) = 0 ∧ ∀ p ∈ S, Exact p t := by
  let T := insert 7 (insert 11 S)
  have hT : ∀ p ∈ T, Nat.Prime p := by
    intro p hp
    simp only [T, Finset.mem_insert] at hp
    rcases hp with rfl|rfl|hp
    · decide
    · decide
    · exact (hs p hp).1
  have hT' : ∀ p, ∃ x : ℕ, (p ∈ S → Exact p x) ∧ (p ∉ S → x = 0) := by
    intro p
    by_cases hp : p ∈ S
    · have : Fact p.Prime := ⟨(hs p hp).1⟩
      obtain ⟨x,hx⟩ := exact_exists (hs p hp).2
      exact ⟨x,fun _ => hx,fun e => (e hp).elim⟩
    · exact ⟨0,fun e => (hp e).elim,fun _ => rfl⟩
  choose r hr using hT'
  obtain ⟨t,ht⟩ := Nat.chineseRemainderOfFinset r (fun p => p^2) T
    (fun p hp => pow_ne_zero _ (hT p hp).ne_zero) (by
      intro p hp q hq hpq
      exact (((Nat.coprime_primes (hT p hp) (hT q hq)).mpr hpq).pow_left _).pow_right _)
  have hz (p) (hp : p ∈ T) (hl : p < 67) : (t : ZMod p) = 0 := by
    have h₀ := (hr p).2 (fun he => hl.not_ge (hs p he).2.bound)
    have e := (ht p hp).of_dvd (dvd_pow_self p (by decide : 2 ≠ 0))
    rw [h₀,Nat.modEq_zero_iff_dvd] at e
    exact (ZMod.natCast_eq_zero_iff _ _).mpr e
  refine ⟨t,hz 7 (by simp [T]) (by decide),hz 11 (by simp [T]) (by decide),?_⟩
  intro p hp
  exact ((hr p).1 hp).congr (ht p (by simp [T,hp]))

end Pencil

end Bend

end

end TruthMines.ElevenTwist
