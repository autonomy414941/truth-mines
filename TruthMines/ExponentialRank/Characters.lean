import Mathlib.FieldTheory.Finite.Trace
import Mathlib.FieldTheory.Finite.Extension

/-! Character projections for multilinear multiplication over finite fields.
A collection of exponent columns succeeds if the only Frobenius pattern
annihilated by all rows is the identity pattern. -/

namespace TruthMines.ExponentialRank
open Finset Module
noncomputable section

variable {F K R : Type} [Field F] [Field K] {L q n m : ℕ}

def Separates (L q n : ℕ) (a : Fin m → R → ℕ) : Prop :=
  ∀ j : Fin m → Fin n, (∀ r, L ∣ ∑ i, a i r * (q ^ (j i).val - 1)) →
    ∀ i, (j i).val = 0

private theorem power_sum {z : Kˣ} (hz : orderOf z = L) {e : ℕ} (he : ¬L ∣ e) :
    (∑ i : Fin L, ((z : K)^e)^i.val) = 0 := by
  have hn : (z : K) ^ e ≠ 1 := fun h =>
    he (by rw [← hz, ← orderOf_units]; exact orderOf_dvd_iff_pow_eq_one.mpr h)
  have hc : ((z : K)^e)^L = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, ← hz, ← orderOf_units, pow_orderOf_eq_one, one_pow]
  rw [Fin.sum_univ_eq_sum_range (fun i => ((z : K)^e)^i)]
  exact (mul_eq_zero.mp ((geom_sum_mul _ _).trans (sub_eq_zero.mpr hc))).resolve_right
    (sub_ne_zero.mpr hn)

variable [Fintype R]

def character (z : Kˣ) (a : R → ℕ) (w : R → Fin L) : K :=
  ∏ r, ((z : K)^a r)^(w r).val

theorem character_ne (z : Kˣ) (a : R → ℕ) (w : R → Fin L) :
    character z a w ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ _ => pow_ne_zero _ (pow_ne_zero _ z.ne_zero)

theorem collect (z : Kˣ) (a : Fin m → R → ℕ) (w : R → Fin L) (e : Fin m → ℕ) :
    (∏ i, character z (a i) w ^ e i) =
      ∏ r, ((z : K)^(∑ i, a i r * e i))^(w r).val := by
  simp only [character, ← prod_pow, ← pow_mul]
  rw [prod_comm]
  apply prod_congr rfl
  intro r _
  rw [sum_mul, Finset.prod_pow_eq_pow_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  ring

theorem orthogonal [DecidableEq R] {z : Kˣ} (hz : orderOf z = L)
    {a : Fin m → R → ℕ} {e : Fin m → ℕ} (r : R) (he : ¬ L ∣ ∑ i, a i r * e i) :
    (∑ w : R → Fin L, ∏ i, character z (a i) w ^ e i) = 0 := by
  simp_rw [collect]
  rw [← Fintype.prod_sum (κ := fun _ : R => Fin L)
    (fun s i => ((z : K)^(∑ j, a j s * e j))^i.val)]
  exact prod_eq_zero (mem_univ r) (power_sum hz he)

end
end TruthMines.ExponentialRank
