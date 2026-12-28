module

public import TruthMines.Results.SquarefulTriples.Statement
public import TruthMines.Results.SquarefulTriples.LiftRoot
public import Mathlib.NumberTheory.LegendreSymbol.Basic

/-!
# Local counts at prime cubes

At an odd prime the number of roots is given by the Legendre symbol.
At the prime two all four units modulo eight have square one.
-/

open Finset

@[expose] public noncomputable section

namespace SquarefulTriples

def twoCount (m : ℕ) (n : ℤ) : ℝ :=
  if 2 ∣ m then if (n : ZMod 8) = 1 then 4 else 0 else 1

def oddCount (m : ℕ) (n : ℤ) : ℝ :=
  ∏ p ∈ m.primeFactors.erase 2, (1 + (legendre p n : ℝ))

variable {n : ℤ} {p m : ℕ}

lemma rootCount_odd (hp : p.Prime) (ho : p ≠ 2) (hn : ¬(p : ℤ) ∣ n) :
    (rootCount (p^3) n : ℝ) = 1 + (legendre p n : ℝ) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Lift.card hp ho hn,add_comm]
  have he : (rootCount p n : ℤ) = legendre p n + 1 := by
    change (Nat.card ↑{x : ZMod p | x^2 = (n : ZMod p)} : ℤ) = _
    rw [Nat.card_coe_set_eq,Set.ncard_eq_toFinset_card',legendreSym.card_sqrts p ho,legendre,
      dite_eq_left hp]
  exact_mod_cast he

lemma unit_sq_eight {x : ZMod 8} (h : IsUnit x) : x^2 = 1 := by
  obtain ⟨u,rfl⟩ := h
  exact (by decide : ∀ t : (ZMod 8)ˣ, (t : ZMod 8)^2 = 1) u

lemma rootCount_two (hn : ¬(↑(2:ℕ) : ℤ) ∣ n) :
    (rootCount (2^3) n : ℝ) = if (n : ZMod 8) = 1 then 4 else 0 := by
  have hu : IsUnit (n : ZMod 8) :=
    Form.unit_cast ((Nat.prime_two.coprime_iff_not_dvd.mpr
      (mt Int.natCast_dvd.mpr hn)).symm.pow_right 3)
  change (Nat.card {x : ZMod 8 // x^2 = (n : ZMod 8)} : ℝ) = _
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  split
  next he =>
    rw [he,show #{x : ZMod 8 | x^2 = 1} = 4 by decide]
    norm_num
  next he =>
    have hh : ({x : ZMod 8 | x^2 = (n : ZMod 8)} : Finset _) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      have hx' := (mem_filter.mp hx).2
      have hu' : IsUnit x := by rw [← hx',sq,IsUnit.mul_iff] at hu; exact hu.1
      exact he (hx'.symm.trans (unit_sq_eight hu'))
    rw [hh,card_empty,Nat.cast_zero]

theorem rootCount_formula (h : Squarefree m) (hc : n.natAbs.Coprime m) :
    (rootCount (m^3) n : ℝ) = twoCount m n * oddCount m n := by
  have hn {p} (hp : p.Prime) (hd : p ∣ m) : ¬(p : ℤ) ∣ n :=
    fun ht => Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,Int.natCast_dvd.mp ht,hd⟩ hc
  rw [rootCount_squarefree h,Nat.cast_prod,oddCount,twoCount]
  have he : (∏ p ∈ m.primeFactors.erase 2, (1 + (legendre p n : ℝ))) =
      ∏ p ∈ m.primeFactors.erase 2, (rootCount (p^3) n : ℝ) := by
    refine prod_congr rfl fun p hp => ?_
    obtain ⟨ho,ht⟩ := mem_erase.mp hp
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp ht
    exact (rootCount_odd hp ho (hn hp hd)).symm
  rw [he]
  split
  next hd =>
    rw [← rootCount_two (hn Nat.prime_two hd),
      mul_prod_erase _ (fun p => (rootCount (p^3) n : ℝ)) (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,hd,h.ne_zero⟩)]
  next hd =>
    have ht : 2 ∉ m.primeFactors := fun h => hd (Nat.mem_primeFactors.mp h).2.1
    rw [erase_eq_of_notMem ht,one_mul]

end SquarefulTriples
