import TruthMines.ErdosStrausConjecture.Defs
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Height Bounds, Exact Two-Term Reduction, and Rav's Coprime Divisor Theorem

This module proves:
1. `hasEgyptianThreeRep_iff_twoTerm_remainder`: exact equivalence between fixing `x`
   in `k / n = 1 / x + 1 / y + 1 / z` and solving `(k * x - n) / (n * x) = 1 / y + 1 / z`.
2. `hasEgyptianTwoRep_iff_coprime_divisors`: Rav's exact coprime-divisor characterization
   of two-term Egyptian fractions `a / b = 1 / y + 1 / z`.
3. `egyptian_three_height_bounds` and `egyptian_three_finite_solutions`: sharp polynomial
   height bounds on ordered solutions `(x, y, z)` and finiteness of the solution set
   for every `k, n ≥ 1`.
-/

namespace TruthMines.ErdosStrausConjecture

/-- Exact two-term reduction: fixing `x ≥ 1` reduces `k / n = 1 / x + 1 / y + 1 / z`
to `n < k * x` and `HasEgyptianTwoRep (k * x - n) (n * x)`. -/
theorem hasEgyptianThreeRep_iff_twoTerm_remainder {k n x : ℕ}
    (hn : 0 < n) (hx : 0 < x) :
    (∃ y z : ℕ, 0 < y ∧ 0 < z ∧ k * x * y * z = n * (y * z + x * z + x * y)) ↔
      (n < k * x ∧ HasEgyptianTwoRep (k * x - n) (n * x)) := by
  constructor
  · rintro ⟨y, z, hy, hz, heq⟩
    have hlt : n < k * x := by
      have hpos : 0 < x * z + x * y := by positivity
      have h1 : n * (y * z) < n * (y * z + x * z + x * y) :=
        Nat.mul_lt_mul_of_pos_left (by omega) hn
      have h2 : n * (y * z) < k * x * (y * z) := by
        calc n * (y * z) < n * (y * z + x * z + x * y) := h1
          _ = k * x * (y * z) := by linarith [heq]
      exact Nat.lt_of_mul_lt_mul_right h2
    refine ⟨hlt, y, z, hy, hz, ?_⟩
    have hsub : (k * x - n) + n = k * x := Nat.sub_add_cancel hlt.le
    have h1 : (k * x - n) * y * z + n * y * z = n * x * (y + z) + n * y * z := by
      calc (k * x - n) * y * z + n * y * z = ((k * x - n) + n) * y * z := by ring
        _ = k * x * y * z := by rw [hsub]
        _ = n * (y * z + x * z + x * y) := heq
        _ = n * x * (y + z) + n * y * z := by ring
    exact Nat.add_right_cancel h1
  · rintro ⟨hlt, y, z, hy, hz, heq⟩
    refine ⟨y, z, hy, hz, ?_⟩
    have hsub : (k * x - n) + n = k * x := Nat.sub_add_cancel hlt.le
    calc k * x * y * z = ((k * x - n) + n) * y * z := by rw [hsub]
      _ = (k * x - n) * y * z + n * y * z := by ring
      _ = n * x * (y + z) + n * y * z := by rw [heq]
      _ = n * (y * z + x * z + x * y) := by ring

/-- If `Nat.Coprime u v`, then `Nat.Coprime (u * v) (u + v)`. -/
theorem coprime_mul_add_of_coprime {u v : ℕ} (hcop : Nat.Coprime u v) :
    Nat.Coprime (u * v) (u + v) := by
  refine Nat.coprime_of_dvd ?_
  intro q hq hquv hqadd
  rcases hq.dvd_mul.mp hquv with hqu | hqv
  · have hqv' : q ∣ v := (Nat.dvd_add_right hqu).mp hqadd
    exact hq.not_dvd_one (hcop ▸ Nat.dvd_gcd hqu hqv')
  · have hqu' : q ∣ u := (Nat.dvd_add_left hqv).mp hqadd
    exact hq.not_dvd_one (hcop ▸ Nat.dvd_gcd hqu' hqv)

/-- Rav's exact coprime-divisor characterization of two-term Egyptian fractions:
`a / b = 1 / y + 1 / z` iff `∃ u v t > 0` with `Nat.Coprime u v`, `b = t * u * v`,
and `a ∣ t * (u + v)`. -/
theorem hasEgyptianTwoRep_iff_coprime_divisors {a b : ℕ} (_ha : 0 < a) (hb : 0 < b) :
    HasEgyptianTwoRep a b ↔
      ∃ u v t : ℕ, 0 < u ∧ 0 < v ∧ 0 < t ∧
        Nat.Coprime u v ∧ b = t * u * v ∧ a ∣ t * (u + v) := by
  constructor
  · rintro ⟨y, z, hy, hz, heq⟩
    let g := Nat.gcd y z
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left z hy
    let u := y / g
    let v := z / g
    have hu_eq : g * u = y := Nat.mul_div_cancel' (Nat.gcd_dvd_left y z)
    have hv_eq : g * v = z := Nat.mul_div_cancel' (Nat.gcd_dvd_right y z)
    have hu_pos : 0 < u := by
      rcases Nat.eq_zero_or_pos u with h0 | h
      · rw [h0, Nat.mul_zero] at hu_eq; omega
      · exact h
    have hv_pos : 0 < v := by
      rcases Nat.eq_zero_or_pos v with h0 | h
      · rw [h0, Nat.mul_zero] at hv_eq; omega
      · exact h
    have hcop_uv : Nat.Coprime u v := Nat.coprime_div_gcd_div_gcd hg_pos
    have heq_g : a * g * (u * v) = b * (u + v) := by
      have hmul : g * (a * g * (u * v)) = g * (b * (u + v)) := by
        calc g * (a * g * (u * v)) = a * (g * u) * (g * v) := by ring
          _ = a * y * z := by rw [hu_eq, hv_eq]
          _ = b * (y + z) := heq
          _ = b * (g * u + g * v) := by rw [hu_eq, hv_eq]
          _ = g * (b * (u + v)) := by ring
      exact Nat.eq_of_mul_eq_mul_left hg_pos hmul
    have huv_dvd_b : u * v ∣ b := by
      have hdvd : u * v ∣ b * (u + v) := ⟨a * g, by linarith [heq_g]⟩
      exact (coprime_mul_add_of_coprime hcop_uv).dvd_of_dvd_mul_right hdvd
    rcases huv_dvd_b with ⟨t, ht_eq⟩
    have ht_pos : 0 < t := by
      rcases Nat.eq_zero_or_pos t with rfl | h
      · simp at ht_eq; omega
      · exact h
    have h_a_dvd : a ∣ t * (u + v) := by
      refine ⟨g, ?_⟩
      have hmul : (u * v) * (t * (u + v)) = (u * v) * (a * g) := by
        calc (u * v) * (t * (u + v)) = (u * v * t) * (u + v) := by ring
          _ = b * (u + v) := by rw [← ht_eq]
          _ = a * g * (u * v) := heq_g.symm
          _ = (u * v) * (a * g) := by ring
      exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hu_pos hv_pos) hmul
    exact ⟨u, v, t, hu_pos, hv_pos, ht_pos, hcop_uv, by linarith [ht_eq], h_a_dvd⟩
  · rintro ⟨u, v, t, hu, hv, ht, _, hb_eq, ⟨g, hg_eq⟩⟩
    have hg_pos : 0 < g := by
      rcases Nat.eq_zero_or_pos g with rfl | h
      · rw [Nat.mul_zero] at hg_eq
        have hpos : 0 < t * (u + v) := Nat.mul_pos ht (by omega)
        omega
      · exact h
    refine ⟨g * u, g * v, Nat.mul_pos hg_pos hu, Nat.mul_pos hg_pos hv, ?_⟩
    calc a * (g * u) * (g * v) = (a * g) * g * u * v := by ring
      _ = (t * (u + v)) * g * u * v := by rw [← hg_eq]
      _ = (t * u * v) * (g * u + g * v) := by ring
      _ = b * (g * u + g * v) := by rw [← hb_eq]

/-- Sharp height bounds for any ordered solution `0 < x ≤ y ≤ z` to `k / n = 1 / x + 1 / y + 1 / z`. -/
theorem egyptian_three_height_bounds {k n x y z : ℕ} (hn : 0 < n)
    (hx : 0 < x) (hxy : x ≤ y) (hyz : y ≤ z)
    (heq : k * x * y * z = n * (y * z + x * z + x * y)) :
    n < k * x ∧ k * x ≤ 3 * n ∧
    n * x < (k * x - n) * y ∧ (k * x - n) * y ≤ 2 * n * x ∧
    (k * x - n) * z ≤ n * x * (n * x + 1) := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  have hz : 0 < z := lt_of_lt_of_le hy hyz
  have h1 : n < k * x := by
    have hpos : 0 < x * z + x * y := by positivity
    have hlt : n * (y * z) < n * (y * z + x * z + x * y) :=
      Nat.mul_lt_mul_of_pos_left (by omega) hn
    have hlt2 : n * (y * z) < k * x * (y * z) := by linarith [heq]
    exact Nat.lt_of_mul_lt_mul_right hlt2
  have h2 : k * x ≤ 3 * n := by
    have ha : x * z ≤ y * z := Nat.mul_le_mul_right z hxy
    have hb : x * y ≤ y * z := by
      calc x * y ≤ z * y := Nat.mul_le_mul_right y (le_trans hxy hyz)
        _ = y * z := Nat.mul_comm z y
    have hc : y * z + x * z + x * y ≤ 3 * (y * z) := by omega
    have hmul : k * x * (y * z) ≤ 3 * n * (y * z) := by
      calc k * x * (y * z) = n * (y * z + x * z + x * y) := by linarith [heq]
        _ ≤ n * (3 * (y * z)) := Nat.mul_le_mul_left n hc
        _ = 3 * n * (y * z) := by ring
    exact Nat.le_of_mul_le_mul_right hmul (Nat.mul_pos hy hz)
  have hsub : (k * x - n) + n = k * x := Nat.sub_add_cancel h1.le
  have heq_two : (k * x - n) * y * z = n * x * (y + z) := by
    have hsum : (k * x - n) * y * z + n * y * z = n * x * (y + z) + n * y * z := by
      calc (k * x - n) * y * z + n * y * z = ((k * x - n) + n) * y * z := by ring
        _ = k * x * y * z := by rw [hsub]
        _ = n * (y * z + x * z + x * y) := heq
        _ = n * x * (y + z) + n * y * z := by ring
    exact Nat.add_right_cancel hsum
  have h3 : n * x < (k * x - n) * y := by
    have hnxz : 0 < n * x * y := Nat.mul_pos (Nat.mul_pos hn hx) hy
    have hlt : n * x * z < (k * x - n) * y * z := by
      calc n * x * z < n * x * z + n * x * y := Nat.lt_add_of_pos_right hnxz
        _ = n * x * (y + z) := by ring
        _ = (k * x - n) * y * z := heq_two.symm
    exact Nat.lt_of_mul_lt_mul_right hlt
  have h4 : (k * x - n) * y ≤ 2 * n * x := by
    have hsum : y + z ≤ 2 * z := by omega
    have hmul : (k * x - n) * y * z ≤ 2 * n * x * z := by
      calc (k * x - n) * y * z = n * x * (y + z) := heq_two
        _ ≤ n * x * (2 * z) := Nat.mul_le_mul_left (n * x) hsum
        _ = 2 * n * x * z := by ring
    exact Nat.le_of_mul_le_mul_right hmul hz
  have h5 : (k * x - n) * z ≤ n * x * (n * x + 1) := by
    have hgt_z : n * x < (k * x - n) * z := by
      have hle_yz : (k * x - n) * y ≤ (k * x - n) * z := Nat.mul_le_mul_left _ hyz
      omega
    let d := (k * x - n) * y - n * x
    let dPrime := (k * x - n) * z - n * x
    have hd_pos : 0 < d := by omega
    have hd_eq : d + n * x = (k * x - n) * y := Nat.sub_add_cancel h3.le
    have hdPrime_eq : dPrime + n * x = (k * x - n) * z := Nat.sub_add_cancel hgt_z.le
    have hprod : d * dPrime = (n * x) ^ 2 := by
      have h1_eq : d * dPrime + n * x * (d + dPrime + n * x) =
          (n * x) ^ 2 + n * x * (d + dPrime + n * x) := by
        calc d * dPrime + n * x * (d + dPrime + n * x) = (d + n * x) * (dPrime + n * x) := by ring
          _ = (k * x - n) * y * ((k * x - n) * z) := by rw [hd_eq, hdPrime_eq]
          _ = (k * x - n) * ((k * x - n) * y * z) := by ring
          _ = (k * x - n) * (n * x * (y + z)) := by rw [heq_two]
          _ = n * x * ((k * x - n) * y + (k * x - n) * z) := by ring
          _ = n * x * ((d + n * x) + (dPrime + n * x)) := by rw [hd_eq, hdPrime_eq]
          _ = (n * x) ^ 2 + n * x * (d + dPrime + n * x) := by ring
      exact Nat.add_right_cancel h1_eq
    have hdPrime_le : dPrime ≤ (n * x) ^ 2 := by
      calc dPrime = 1 * dPrime := by ring
        _ ≤ d * dPrime := Nat.mul_le_mul_right dPrime hd_pos
        _ = (n * x) ^ 2 := hprod
    calc (k * x - n) * z = dPrime + n * x := hdPrime_eq.symm
      _ ≤ (n * x) ^ 2 + n * x := Nat.add_le_add_right hdPrime_le (n * x)
      _ = n * x * (n * x + 1) := by ring
  exact ⟨h1, h2, h3, h4, h5⟩

/-- Finiteness of ordered solutions `(x, y, z)` to `k / n = 1 / x + 1 / y + 1 / z`
for every `k ≥ 1` and `n ≥ 1`. -/
theorem egyptian_three_finite_solutions {k n : ℕ} (hk : 0 < k) (hn : 0 < n) :
    { t : ℕ × ℕ × ℕ | 0 < t.1 ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧
      k * t.1 * t.2.1 * t.2.2 = n * (t.2.1 * t.2.2 + t.1 * t.2.2 + t.1 * t.2.1) }.Finite := by
  let xMax := 3 * n
  let yMax := 2 * n * xMax
  let zMax := n * xMax * (n * xMax + 1)
  have hsub : { t : ℕ × ℕ × ℕ | 0 < t.1 ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧
      k * t.1 * t.2.1 * t.2.2 = n * (t.2.1 * t.2.2 + t.1 * t.2.2 + t.1 * t.2.1) } ⊆
      ((Finset.Icc 1 xMax ×ˢ Finset.Icc 1 yMax ×ˢ Finset.Icc 1 zMax : Finset (ℕ × ℕ × ℕ)) :
        Set (ℕ × ℕ × ℕ)) := by
    rintro ⟨x, y, z⟩ ⟨hx, hxy, hyz, heq⟩
    obtain ⟨h1, h2, _, h4, h5⟩ := egyptian_three_height_bounds hn hx hxy hyz heq
    have hx_le : x ≤ xMax := by
      calc x ≤ k * x := Nat.le_mul_of_pos_left x hk
        _ ≤ 3 * n := h2
    have hkx_pos : 1 ≤ k * x - n := Nat.sub_pos_of_lt h1
    have hy_le : y ≤ yMax := by
      calc y ≤ (k * x - n) * y := Nat.le_mul_of_pos_left y hkx_pos
        _ ≤ 2 * n * x := h4
        _ ≤ 2 * n * xMax := Nat.mul_le_mul_left (2 * n) hx_le
    have hz_le : z ≤ zMax := by
      calc z ≤ (k * x - n) * z := Nat.le_mul_of_pos_left z hkx_pos
        _ ≤ n * x * (n * x + 1) := h5
        _ ≤ n * xMax * (n * xMax + 1) := by
            exact Nat.mul_le_mul (Nat.mul_le_mul_left n hx_le)
              (Nat.add_le_add_right (Nat.mul_le_mul_left n hx_le) 1)
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_Icc]
    exact ⟨⟨hx, hx_le⟩, ⟨lt_of_lt_of_le hx hxy, hy_le⟩,
      ⟨lt_of_lt_of_le (lt_of_lt_of_le hx hxy) hyz, hz_le⟩⟩
  exact (Finset.finite_toSet _).subset hsub

end TruthMines.ErdosStrausConjecture
