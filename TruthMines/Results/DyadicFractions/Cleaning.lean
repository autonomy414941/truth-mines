module

public import TruthMines.Results.DyadicFractions.Substitution

/-!
# Removing the common factor after transport

Before the diagonal multiplication, substitution and invertible
constant mixing preserve the unit ideal. Consequently every new
common divisor divides a power of the variable. Removing it merely
shifts the coefficients.
-/

@[expose] public section
noncomputable section

namespace TruthMines.DyadicFractions

open Filter Finset
open scoped Polynomial
open scoped Classical Topology

open TruthMines.Core.NumberTheory.ContinuedFractions TruthMines.SparseFractions Matrix

variable {J K : Type} [Fintype J] [Field K]

variable {r : ℕ} {t : K} {A : J → Prop} {H : SystemOf (Coord J) r K[X]} {P : ArrayOf J r K}

open Polynomial

theorem shift_dvd [CharZero K] {v : Bits J → K[X]} {d : K[X]}
    (hd : ∀ b, d ∣ shift t A v b) (b : Bits J) :
    d ∣ X^Fintype.card J * expand K 2 (v b) := by
  let L := act A (shock (-t))
  let N := Fintype.card J
  have he : X^N * expand K 2 (v b) =
      ∑ c, C (L b c) * (X^(N-level c) * shift t A v c) := by
    apply Polynomial.funext
    intro x
    let u c := (v c).eval (x^2)
    have hu : L *ᵥ act A (shock t) *ᵥ u = u := by
      rw [mulVec_mulVec,show L = _ from rfl,← act_mul,shock_cancel,act_one,one_mulVec]
    rw [eval_mul,eval_X_pow,expand_eq_comp_X_pow,eval_comp,eval_X_pow,eval_finsetSum]
    change x^N * u b = _
    conv_lhs => rw [← hu]
    change x^N * (∑ c, L b c * (act A (shock t) *ᵥ u) c) = _
    rw [Finset.mul_sum]
    refine sum_congr rfl fun c _ => ?_
    rw [eval_mul,eval_C,eval_mul,eval_X_pow,shift_eval,← mul_assoc (x^(N-level c)),← pow_add,
      Nat.sub_add_cancel (level_le c),mul_left_comm]
  rw [he]
  exact Finset.dvd_sum fun c _ => dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (hd c) _) _

def normal (P : ArrayOf J r K) := SpansUnit (listOf P)

def columns (f : (Fin r → Coord J) → K[X]) : ArrayOf J r K :=
  fun o b => f (select o b)

theorem clean [CharZero K] (hp : normal P) (t : K) (A : J → Prop) :
    ∃ (Q : ArrayOf J r K) (h : ℕ), normal Q ∧
      ∀ o b, shift t (duplicate r A) (P o) b = X^h * Q o b := by
  let S : ArrayOf J r K := fun o => shift t (duplicate r A) (P o)
  have he : ∀ d : K[X], (∀ c, d ∣ listOf S c) → d ∣ X ^ Fintype.card (Slots J r) := by
    intro d hd
    apply (SpansUnit.map hp (expand K 2).toRingHom).dvd
    intro c
    let o (i : Fin r) := (c i).1
    let b (p : Slots J r) := (c p.1).2 p.2
    exact shift_dvd (v := P o) (t := t) (A := duplicate r A) (fun u => hd (select o u)) b
  obtain ⟨Q,h,hu,hq⟩ := remove_power he
  exact ⟨columns Q,h,hu,fun o b => hq (select o b)⟩

theorem Reduced.pulled [CharZero K] (hp : Reduced H (listOf P))
    {Q : ArrayOf J r K} {h : ℕ} (hu : normal Q)
    (he : ∀ o b, shift t (duplicate r A) (P o) b = X^h * Q o b) :
    Reduced (pull t A H) (listOf Q) := by
  obtain ⟨d,hd,hf⟩ := hp.factor
  refine ⟨hu, expand K 2 d * X^h,mul_ne_zero ((Polynomial.expand_ne_zero (by decide : 0 < 2)).mpr hd)
    (pow_ne_zero _ X_ne_zero),?_⟩
  intro c
  obtain ⟨⟨o,b⟩,rfl⟩ := (layout J r).surjective c
  change minor _ (select o b) = _ * Q o b
  rw [pull_factor hf,he,mul_assoc]

end TruthMines.DyadicFractions
