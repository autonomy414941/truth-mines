module

public import TruthMines.HyperTrace.Separation
public import TruthMines.HyperTrace.Candidates
public import TruthMines.MatrixTrace.Decoder

/-!
# Quasipolynomial worst-case trace reconstruction in every fixed dimension

Zhong and Zhang, Trace reconstruction of matrices and hypermatrices,
arXiv:2407.11795, Theorem 1.1(2)-(3), give bounds exponential in
n^(5/9) up to logarithms for d = 3 and n^(3/5) up to logarithms for
each fixed d ≥ 4. Here the exponent is polynomial in log n for each
fixed d. The degree grows quadratically with d.

The main difficulty is that all slices have the same inner masks.
The inner inverse is bounded simultaneously on an entire class of
products. Its normalized evaluation supplies the coefficients for a
one-axis triangular recurrence. Iterating this argument keeps the
cost under control throughout the frequency induction.

The theorem bounds sample complexity only.
-/

@[expose] public section

namespace TruthMines.HyperTrace

noncomputable section

open Finset Real LargeAlphabetDeletion RepeatChannel MultiTrace AverageTrace MatrixTrace CircularTrace
open scoped ComplexConjugate

variable {p : Parameter} {d n m k : ℕ}
variable {M D R r : ℕ} {S A B L K δ ε : ℝ} {α β z : ℂ}

open Filter
open scoped Classical

lemma large_enough (h : Horizon p n R S) (hd : 1 ≤ d) :
    10 ≤ (↑(n^d:ℕ):ℝ) ∧ 100 ≤ 3*S^degree d ∧ (↑(n^d:ℕ):ℝ) ≤ exp (3*S^degree d) := by
  have he : d+1 ≤ degree d := by unfold degree; omega
  have hh : S ≤ S^degree d := by simpa using h.power (show 1 ≤ degree d by omega)
  have hn : (n:ℝ) ≤ (n:ℝ)^d := by simpa using h.power_s hd
  rw [Nat.cast_pow]
  refine ⟨by linarith [h.large,h.self],by linarith [h.large],?_⟩
  have ht : (d:ℝ) ≤ S^d := by
    refine le_trans (b := (2:ℝ)^d) ?_ (pow_le_pow_left₀ (by norm_num) (by linarith [h.large]) _)
    exact_mod_cast (Nat.lt_two_pow_self (n := d)).le
  have hx := mul_le_mul_of_nonneg_right ht h.pos.le
  rw [← pow_succ] at hx
  rw [← h.exponent d,exp_le_exp]
  linarith [h.power he,h.pos]

/-- At every fixed deletion probability in (0,1), the side-length
threshold is independent of the dimension. The decoder sees only
the nested lists of surviving bits. -/
theorem hypermatrix_trace_reconstruction (p : Parameter) :
    ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, 1 ≤ d → ∃ (m : ℕ) (D : List (Tensor d) → Tensor d),
      (m:ℝ) ≤ exp (15*(log n)^(2*d^2+134*d)) ∧ ∀ X, Full n d X →
        prob (sample (slices p n d X) m) (fun u => D u ≠ X) ≤ exp (-((n:ℝ)^d)) := by
  filter_upwards [horizon_eventually p] with n hn
  obtain ⟨R,H⟩ := hn
  intro d hd
  let L := 3*(log n)^degree d
  obtain ⟨hs,hl,hb⟩ := large_enough H hd
  have hl' : 1 ≤ L := by unfold L; linarith
  obtain ⟨D,hD⟩ := finite_decoder (pool n d) (slices p n d)
    (zero_le_one.trans hl') (count L) (fun _ hx _ hy hn =>
      test H (pool_iff.mp hx) (pool_iff.mp hy) hn)
  refine ⟨count L,D,(count_bound hl').trans_eq (by unfold L degree; ring_nf),fun X hx => ?_⟩
  have hc : ((pool n d).card:ℝ) ≤ 2^(n^d) := by exact_mod_cast pool_card n d
  have ht := finite_risk hs hl hb
  rw [Nat.cast_pow] at ht
  exact (hD X (pool_iff.mpr hx)).trans (le_trans (by gcongr) ht)

end

end TruthMines.HyperTrace
