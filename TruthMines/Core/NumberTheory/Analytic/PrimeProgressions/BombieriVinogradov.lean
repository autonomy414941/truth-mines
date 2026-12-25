module

public import TruthMines.Core.NumberTheory.Analytic.PrimeProgressions.CharacterSums
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The Siegel–Walfisz and Bombieri–Vinogradov theorems

Write `ψ(x; q, a) = ∑_{n ≤ x, n ≡ a (q)} Λ(n)` for `a` coprime to `q`.

* `siegel_walfisz`: `ψ(x; q, a) = x / φ(q) + O(x exp (-c √(log x)))` uniformly for `q ≤ (log x)ᴬ`,
  for any `A` and `c`.
* `bombieri_vinogradov`: the errors `|ψ(y; q, a) - y / φ(q)|`, each taken at the worst `y ≤ x` and
  the worst class `a`, add up to `O(x / (log x)ᴬ)` over the moduli `q ≤ √x / (log x) ^ (A + 4)`.

Both follow from `abs_sum_residueClass_sub_le`, the square-root error term for a single modulus,
which rests on Core's critical-line theorem. So this is not the classical argument: Siegel's theorem
on exceptional zeros, the large sieve and Vaughan's identity are not used. The constants are
explicit in the proofs, whereas the classical proofs give ineffective ones.

## References

* A. Walfisz, *Zur additiven Zahlentheorie II*, Math. Z. 40 (1936).
* E. Bombieri, *On the large sieve*, Mathematika 12 (1965).
* A. I. Vinogradov, *The density hypothesis for Dirichlet L-series*, Izv. Akad. Nauk SSSR 29 (1965).
* H. Davenport, *Multiplicative Number Theory*, §§20, 22, 28.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.Analytic

open Finset ArithmeticFunction

/-- For `x ≥ 2`, `L = log x` satisfies `L ≥ 1 / 2` and `|log L| ≤ L`. -/
private theorem abs_log_log_le {x : ℝ} (hx : 2 ≤ x) :
    1 / 2 ≤ Real.log x ∧ |Real.log (Real.log x)| ≤ Real.log x := by
  have h2 := Real.log_two_gt_d9
  have hL : Real.log 2 ≤ Real.log x := Real.log_le_log two_pos hx
  have hL0 : 0 < Real.log x := by linarith
  refine ⟨by linarith, abs_le.mpr ⟨?_, by linarith [Real.log_le_sub_one_of_pos hL0]⟩⟩
  have h3 := Real.one_sub_inv_le_log_of_pos hL0
  have h4 : (Real.log x)⁻¹ ≤ 1 + Real.log x := by
    rw [inv_le_iff_one_le_mul₀ hL0]
    nlinarith
  linarith

/-- **The Siegel–Walfisz theorem.** For all real `A` and `c` there is `C` such that, uniformly for
`x ≥ 2`, moduli `q ≤ (log x)ᴬ` and classes `a` coprime to `q`,
`|∑_{n ≤ x, n ≡ a (q)} Λ(n) - x / φ(q)| ≤ C x exp (-c √(log x))`. -/
theorem siegel_walfisz (A c : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (a : ZMod q), IsUnit a →
    ∀ x : ℝ, 2 ≤ x → (q : ℝ) ≤ Real.log x ^ A →
      |∑ n ∈ Ioc 0 ⌊x⌋₊, vonMangoldt.residueClass a n - x / q.totient| ≤
        C * x * Real.exp (-c * √(Real.log x)) := by
  refine ⟨130000 * ((|A| + 1) ^ 4 * (24 * 8 ^ 4)) * Real.exp (2 * c ^ 2 + 1 / 8), by positivity,
    fun q _ a ha x hx hq => ?_⟩
  obtain ⟨hL, hLL⟩ := abs_log_log_le hx
  set L := Real.log x with hLdef
  have hx0 : 0 < x := by linarith
  have hL0 : 0 < L := by linarith
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hlogq : Real.log q ≤ |A| * L := by
    calc Real.log q ≤ Real.log (L ^ A) := Real.log_le_log (by linarith) hq
      _ = A * Real.log L := Real.log_rpow hL0 A
      _ ≤ |A| * |Real.log L| := by rw [← abs_mul]; exact le_abs_self _
      _ ≤ |A| * L := by gcongr
  have h1 : 1 + Real.log (q * x) ≤ (|A| + 1) * (1 + L) := by
    rw [Real.log_mul (by positivity) hx0.ne']
    nlinarith [abs_nonneg A]
  have h0 : 0 ≤ 1 + Real.log (q * x) := by
    have := Real.log_nonneg (show 1 ≤ q * x by nlinarith)
    linarith
  have h2 : (1 + L) ^ 4 ≤ 24 * 8 ^ 4 * Real.exp ((1 + L) / 8) := by
    have := Real.pow_div_factorial_le_exp ((1 + L) / 8) (by positivity) 4
    norm_num [Nat.factorial] at this ⊢
    linarith
  have h3 : √x = x * Real.exp (-(L / 2)) := by
    have h5 : x = Real.exp L := (Real.exp_log hx0).symm
    calc √x = Real.exp (L + -(L / 2)) := by
          rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx0, ← hLdef]
          ring_nf
      _ = x * Real.exp (-(L / 2)) := by rw [Real.exp_add, ← h5]
  have h4 : c * √L ≤ 2 * c ^ 2 + L / 8 := by
    nlinarith [sq_nonneg (4 * c - √L), Real.sq_sqrt hL0.le]
  calc _ ≤ 130000 * √x * (1 + Real.log (q * x)) ^ 4 := abs_sum_residueClass_sub_le ha (by linarith)
    _ ≤ 130000 * √x * ((|A| + 1) * (1 + L)) ^ 4 := by gcongr
    _ = 130000 * √x * ((|A| + 1) ^ 4 * (1 + L) ^ 4) := by ring
    _ ≤ 130000 * √x * ((|A| + 1) ^ 4 * (24 * 8 ^ 4 * Real.exp ((1 + L) / 8))) := by gcongr
    _ = 130000 * ((|A| + 1) ^ 4 * (24 * 8 ^ 4)) * x * Real.exp ((1 + L) / 8 - L / 2) := by
        rw [h3, sub_eq_add_neg, Real.exp_add]; ring
    _ ≤ 130000 * ((|A| + 1) ^ 4 * (24 * 8 ^ 4)) * x *
          Real.exp (2 * c ^ 2 + 1 / 8 + -c * √L) := by
        gcongr
        linarith
    _ = _ := by rw [Real.exp_add]; ring

/-- **The Bombieri–Vinogradov theorem.** For every `A ≥ 0` there is `C` such that for `x ≥ 2`,
`∑_{q ≤ √x / (log x)^(A + 4)} |∑_{n ≤ y, n ≡ a (q)} Λ(n) - y / φ(q)| ≤ C x / (log x)ᴬ`,
where `y ∈ [0, x]` and the class `a` coprime to `q` may depend on `q` in any way. So the bound holds
for the sum over `q` of the maximum over `y ≤ x` and over `a`. -/
theorem bombieri_vinogradov {A : ℝ} (hA : 0 ≤ A) : ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
    ∀ (y : ℕ → ℝ) (a : (q : ℕ) → (ZMod q)ˣ), (∀ q, 0 ≤ y q ∧ y q ≤ x) →
      ∑ q ∈ Ioc 0 ⌊√x / Real.log x ^ (A + 4)⌋₊,
        |∑ n ∈ Ioc 0 ⌊y q⌋₊, vonMangoldt.residueClass (a q : ZMod q) n - y q / q.totient| ≤
          C * x / Real.log x ^ A := by
  refine ⟨130000 * (A + 8) ^ 4, by positivity, fun x hx y a hy => ?_⟩
  obtain ⟨hL, hLL⟩ := abs_log_log_le hx
  set L := Real.log x with hLdef
  have hx0 : 0 < x := by linarith
  have hL0 : 0 < L := by linarith
  set Q : ℝ := √x / L ^ (A + 4) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have hterm (q : ℕ) (hq : q ∈ Ioc 0 ⌊Q⌋₊) :
      |∑ n ∈ Ioc 0 ⌊y q⌋₊, vonMangoldt.residueClass (a q : ZMod q) n - y q / q.totient| ≤
        130000 * √x * ((A + 8) * L) ^ 4 := by
    have hq0 : 0 < q := (mem_Ioc.mp hq).1
    have : NeZero q := ⟨hq0.ne'⟩
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq0
    have hqQ : (q : ℝ) ≤ Q := (Nat.le_floor_iff hQ0).mp (mem_Ioc.mp hq).2
    have hsx : 1 ≤ √x := Real.one_le_sqrt.mpr (by linarith)
    have hAL : 1 ≤ (A + 8) * L := by nlinarith
    obtain ⟨hy0, hyx⟩ := hy q
    rcases lt_or_ge (y q) 1 with hy1 | hy1
    · rw [Nat.floor_eq_zero.mpr hy1, Ioc_self, sum_empty, zero_sub, abs_neg,
        abs_of_nonneg (by positivity)]
      have hφ : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr hq0
      calc y q / q.totient ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
        _ ≤ 130000 * 1 * 1 ^ 4 := by norm_num
        _ ≤ _ := by gcongr
    · have hlogq : Real.log q ≤ L / 2 + (A + 4) * L := by
        have h1 : Real.log Q = L / 2 - (A + 4) * Real.log L := by
          rw [hQ, Real.log_div (by positivity) (by positivity), Real.log_sqrt hx0.le,
            Real.log_rpow hL0]
        have h2 := Real.log_le_log (by linarith) hqQ
        have h3 := (abs_le.mp hLL).1
        nlinarith
      have hlogy : Real.log (y q) ≤ L := Real.log_le_log (by linarith) hyx
      have h1 : 1 + Real.log (q * y q) ≤ (A + 8) * L := by
        rw [Real.log_mul (by positivity) (by positivity)]
        nlinarith
      have h0 : 0 ≤ 1 + Real.log (q * y q) := by
        have := Real.log_nonneg (show 1 ≤ q * y q by nlinarith)
        linarith
      refine (abs_sum_residueClass_sub_le (a q).isUnit hy1).trans ?_
      gcongr
  calc _ ≤ ∑ _q ∈ Ioc 0 ⌊Q⌋₊, 130000 * √x * ((A + 8) * L) ^ 4 := sum_le_sum hterm
    _ = ⌊Q⌋₊ * (130000 * √x * ((A + 8) * L) ^ 4) := by simp
    _ ≤ Q * (130000 * √x * ((A + 8) * L) ^ 4) := by
        gcongr
        exact Nat.floor_le hQ0
    _ = _ := by
        rw [hQ, Real.rpow_add hL0, show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]
        have hs : √x * √x = x := Real.mul_self_sqrt hx0.le
        field_simp
        nlinarith

end TruthMines.Core.NumberTheory.Analytic
