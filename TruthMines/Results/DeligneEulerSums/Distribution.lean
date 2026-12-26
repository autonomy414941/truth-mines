module

public import TruthMines.Results.DeligneEulerSums.Numerical
public import TruthMines.Results.DeligneEulerSums.Generators
public import TruthMines.Core.NumberTheory.Transcendence.MixedTate.Hoffman.Spanning

/-!
# Doubling the cutoff

In depth one, adding the two finite sums at +1 and -1 keeps exactly the
even summation variables. The identity survives in the limit. This yields
the comparison of weight-n displacements used in the parity argument.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Results.DeligneEulerSums

open TruthMines.Core.NumberTheory.Transcendence.MixedTate.Hoffman Confluence
open Filter Topology Finset

variable {s : List ℕ} {k : ℕ} {A B : Series₂}

/-- Compatibility with the ordinary multiple zeta series. The Hoffman
convention is increasing order, so its indices are reversed. -/
theorem tendsto_ordinary (hs : Admissible s.reverse) :
    Tendsto (partialLi 1 s) atTop (𝓝 (mzv s.reverse : ℂ)) := by
  have hp : Positive s := fun i hi => hs.1 i (List.mem_reverse.mpr hi)
  have he : HasSum (Expansion.coeff (word s)) ((-1:ℂ)^s.length * mzv s.reverse) := by
    have e := Complex.hasSum_ofReal.mpr ((legal_aux (code_end s.reverse)).summable hs.usable).hasSum
    rw [← G, hs.G_eq, List.length_reverse] at e
    simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one] at e
    exact e
  have h := (he.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).const_mul ((-1:ℂ)^s.length)
  rw [← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul] at h
  apply h.congr
  intro N
  have e := Expansion.partial_identity hp 1 N
  simp only [one_pow, mul_one] at e
  simp only [Function.comp_apply, e, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow]

theorem ordinary_eq (hs : Admissible s.reverse) : multipleLi 1 s = mzv s.reverse :=
  (tendsto_ordinary hs).limUnder_eq

theorem finite_doubling (hk : 0 < k) (N : ℕ) :
    (2:ℂ)^(k-1) * (partialLi 1 [k] (2*N) + partialLi (-1) [k] (2*N)) =
      partialLi 1 [k] N := by
  induction N with
  | zero => simp [partialLi]
  | succ N ih =>
    rw [Nat.mul_succ]
    have pair (z : ℂ) : partialLi z [k] (2*N+2) =
        partialLi z [k] (2*N) + z^(2*N+1) / ((2*N:ℂ)+1)^k +
        z^(2*N+2) / ((2*N:ℂ)+2)^k := by
      rw [partialLi, partialLi, sum_range_succ, sum_range_succ]
      simp only [harmonic, mul_one, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      congr 3
      ring
    have last : partialLi 1 [k] (N+1) = partialLi 1 [k] N + 1 / ((N:ℂ)+1)^k := by
      rw [partialLi, partialLi, sum_range_succ, harmonic, one_pow, one_mul]
    rw [pair, pair, last, ← ih]
    have ev : (-1:ℂ)^(2*N) = 1 := by rw [pow_mul]; simp
    rw [pow_add (-1:ℂ) _ 2, pow_succ (-1:ℂ), ev,
      show (2*N:ℂ)+2 = 2 * (N+1:ℂ) by ring, mul_pow]
    have two : (2:ℂ)^k = 2^(k-1)*2 := by rw [← pow_succ, Nat.sub_add_cancel hk]
    simp only [one_pow, two, one_mul]
    field_simp
    ring

theorem euler_single (hk : 2 ≤ k) :
    (2:ℂ)^(k-1) * euler [k] = (1-2^(k-1)) * riemannZeta k := by
  have hs : Admissible [k].reverse := by simpa using hk
  have hv := tendsto_ordinary hs
  rw [List.reverse_singleton, mzv_singleton hk] at hv
  have he := tendsto_euler (s := [k]) (by simp [Positive]; omega)
  have hm : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ 2*n by omega) tendsto_id
  have h := tendsto_nhds_unique_of_eventuallyEq
    (((hv.add he).comp hm).const_mul ((2:ℂ)^(k-1))) hv
    (Eventually.of_forall (finite_doubling (by omega : 0 < k)))
  linear_combination h

theorem distribution_of_euler (ha : IsKZ A)
    (hb : ∀ k, 2 ≤ k → B (word [k]) = -euler [k]) : Distribution A B := by
  intro k hk
  have h : A (word [k]) = -riemannZeta k := ha.zeta_single hk
  rw [hb k hk, h, mul_neg, mul_neg, euler_single hk]

end TruthMines.Results.DeligneEulerSums
