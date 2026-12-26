module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.Order.Ring.Int

/-!
# Arithmetic for the circular theta problem

Our grid has circumference `q` with confusability at distances below `p`.
The choice of a signed modular inverse is convenient for treating both
directions of approach to a rational.
-/

@[expose] public section

namespace TruthMines.Results.CircularTheta

structure Grid where
  p : ℕ
  q : ℕ
  u : ℤ
  hp : 0 < p
  sep : 2 * p < q
  inv : (p : ℤ) * u ≡ 1 [ZMOD q]

theorem modEq_small {a b q : ℤ} (h : a ≡ b [ZMOD q])
    (ha : 0 ≤ a) (ha' : a < q) (hb : 0 ≤ b) (hb' : b < q) : a = b := by
  simpa only [Int.ModEq, Int.emod_eq_of_lt ha ha', Int.emod_eq_of_lt hb hb'] using h

namespace Grid
variable (g : Grid)

theorem hq : 0 < g.q := by have := g.sep; omega

theorem hq' : 0 < (g.q : ℤ) := by have := g.hq; omega

theorem large : 3 ≤ g.q := by have := g.sep; have := g.hp; omega

theorem ofCoprime (p q : ℕ) (hp : 0 < p) (h : 2 * p < q)
    (hc : p.Coprime q) : ∃ g : Grid, g.p = p ∧ g.q = q := by
  have hh : (p : ℤ) * Nat.gcdA p q ≡ 1 [ZMOD q] := by
    simpa [hc.gcd_eq_one] using Int.gcd_a_modEq p q
  exact ⟨⟨p, q, _, hp, h, hh⟩, rfl, rfl⟩

theorem cancel (j : ℤ) : (g.p : ℤ) * (g.u * j) ≡ j [ZMOD g.q] := by
  simpa only [mul_assoc, one_mul] using g.inv.mul_right j

theorem cancel' (j : ℤ) : g.u * ((g.p : ℤ) * j) ≡ j [ZMOD g.q] := by
  rw [mul_left_comm]
  exact g.cancel j

theorem interior {j : ℤ} (hj : 0 < j) (hj' : j < g.p) :
    1 < (g.u * j) % g.q ∧ (g.u * j) % g.q < (g.q : ℤ) - 1 := by
  let r := (g.u * j) % g.q
  have hr : r ≡ g.u * j [ZMOD g.q] := Int.mod_modEq _ _
  have he := (hr.mul_left (g.p : ℤ)).trans (g.cancel j)
  have hlo : 0 ≤ r := Int.emod_nonneg _ g.hq'.ne'
  have hhi : r < g.q := Int.emod_lt_of_pos _ g.hq'
  have hs := g.sep
  have h₀ : r ≠ 0 := by
    intro h
    rw [h, mul_zero] at he
    have := modEq_small he (by omega) (by omega) (by omega) (by omega)
    omega
  have h₁ : r ≠ 1 := by
    intro h
    rw [h, mul_one] at he
    have := modEq_small he (by omega) (by omega) (by omega) (by omega)
    omega
  have h₂ : r ≠ (g.q : ℤ) - 1 := by
    intro h
    have hn : (g.q : ℤ) - g.p ≡ (g.p : ℤ) * r [ZMOD g.q] := by
      rw [h, mul_sub, mul_one]
      have hz : (g.p : ℤ) * g.q ≡ 0 [ZMOD g.q] :=
        Int.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)
      exact (Int.modulus_modEq_zero.trans hz.symm).sub_right _
    have := modEq_small (hn.trans he) (by omega) (by omega) (by omega) (by omega)
    omega
  change 1 < r ∧ r < _
  omega

theorem rotate {j : ℤ} (hj : 0 ≤ j) (hj' : j < g.q) (x : ℤ)
    (hx : g.u * j ≡ x [ZMOD g.q]) : ((g.p : ℤ) * x) % g.q = j := by
  simpa only [Int.ModEq, Int.emod_eq_of_lt hj hj'] using
    ((hx.symm.mul_left (g.p : ℤ)).trans (g.cancel j))

theorem turn {j : ℤ} (hj : 0 < j) (hj' : j < g.q) :
    0 < (g.u * j) % g.q := by
  have hn := Int.emod_nonneg (g.u * j) g.hq'.ne'
  by_contra! h
  have he : g.u * j ≡ 0 [ZMOD g.q] := by
    rw [Int.ModEq, Int.zero_emod]; omega
  have := g.rotate (by omega) hj' 0 he
  simp only [mul_zero, Int.zero_emod] at this
  omega

theorem turn_ne {j : ℤ} (hj : 0 ≤ j) (hj' : j < g.q) (hne : j ≠ g.p) :
    (g.u * j) % g.q ≠ 1 := by
  intro he
  have h₁ : g.u * j ≡ 1 [ZMOD g.q] := by
    rw [Int.ModEq, he, Int.emod_eq_of_lt (by decide : (0 : ℤ) ≤ 1) (by have := g.large; omega)]
  have := g.rotate hj hj' 1 h₁
  rw [mul_one, Int.emod_eq_of_lt (by omega) (by have := g.sep; omega)] at this
  exact hne this.symm

/-- A fixed denominator admits neighbors on either side at bounded spacing. -/
theorem neighbor (n : ℕ) (hn : 3 ≤ n) (ε : ℤ) (he : ε = 1 ∨ ε = -1) :
    ∃ G : Grid, n ≤ G.q ∧ G.q < n + g.q ∧ G.u = ε * (g.q : ℤ) ∧
      (g.q : ℤ) * G.p = (g.p : ℤ) * G.q + ε := by
  let r := (-ε * g.u - (n : ℤ)) % g.q
  let Q : ℤ := n + r
  have hr₁ : 0 ≤ r := Int.emod_nonneg _ g.hq'.ne'
  have hr₂ : r < g.q := Int.emod_lt_of_pos _ g.hq'
  have hQ : (n : ℤ) ≤ Q ∧ Q < (n : ℤ) + g.q := by dsimp [Q]; omega
  have hm : Q ≡ -ε * g.u [ZMOD g.q] := by
    have := (Int.mod_modEq (-ε * g.u - n) g.q).add_left (n : ℤ)
    rwa [add_sub_cancel] at this
  have hd : (g.p : ℤ) * Q + ε ≡ 0 [ZMOD g.q] := by
    have ha := hm.mul_left (g.p : ℤ)
    rw [mul_left_comm] at ha
    have hb := (ha.trans (g.inv.mul_left (-ε))).add_right ε
    simpa using hb
  obtain ⟨P,hP⟩ := Int.modEq_zero_iff_dvd.mp hd
  have hq := g.hq'
  have hp : (1 : ℤ) ≤ g.p := by have := g.hp; omega
  have hs : (g.p : ℤ) * 2 + 1 ≤ g.q := by have := g.sep; omega
  have hP₀ : 0 < P := by
    by_contra! h
    have hh := mul_le_mul_of_nonneg_left h hq.le
    rw [mul_zero, ← hP] at hh
    have := mul_le_mul_of_nonneg_right hp (by omega : 0 ≤ Q)
    omega
  have hsep : 2 * P < Q := by
    by_contra! h
    have hh := mul_le_mul_of_nonneg_left h hq.le
    have hx := mul_le_mul_of_nonneg_right hs (by omega : 0 ≤ Q)
    rw [← mul_assoc, mul_comm _ (2 : ℤ), mul_assoc, ← hP] at hh
    rw [add_mul, mul_right_comm (g.p : ℤ), one_mul] at hx
    rw [mul_comm _ (2 : ℤ)] at hx
    omega
  have hinv : (P.toNat : ℤ) * (ε * (g.q : ℤ)) ≡ 1 [ZMOD Q.toNat] := by
    rw [Int.toNat_of_nonneg hP₀.le, Int.toNat_of_nonneg (by omega : 0 ≤ Q)]
    rw [mul_left_comm, mul_comm P, ← hP, mul_add, ← mul_assoc, mul_self_eq_one_iff.mpr he]
    simp
  refine ⟨⟨P.toNat, Q.toNat, ε*g.q, by omega, by omega, hinv⟩, ?_, ?_, rfl, ?_⟩
  · dsimp; omega
  · dsimp; omega
  · dsimp
    rw [Int.toNat_of_nonneg hP₀.le, Int.toNat_of_nonneg (by omega : 0 ≤ Q)]
    exact hP.symm

end Grid
end TruthMines.Results.CircularTheta
