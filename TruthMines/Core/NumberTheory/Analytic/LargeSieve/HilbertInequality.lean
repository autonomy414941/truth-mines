module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.NumberTheory.ZetaValues

/-!
# The Montgomery–Vaughan generalized Hilbert inequality

For real numbers `x r` that are `δ`-separated modulo one,
`|∑_{r ≠ s} u r * conj (u s) / sin (π (x r - x s))| ≤ δ⁻¹ ∑ |u r|²` (`norm_sum_div_sin_le`),
and for real numbers `y r` that are `δ`-separated on the line,
`|∑_{r ≠ s} u r * conj (u s) / (y r - y s)| ≤ π δ⁻¹ ∑ |u r|²` (`norm_sum_div_sub_le`).

The two inequalities share one proof. A real antisymmetric kernel `h` with a companion kernel `c`
satisfying `h r s * h r t = h s t * (c r s - c r t)` has the squares of its eigenvalue magnitudes
bounded by the largest column sum of `h² + 2 |h c|` (`norm_sum_kernel_le`). The pairs
`(1 / sin, cos / sin)` and `(1 / x, 1 / x)` satisfy this identity, and both column sums are bounded
with `∑ 1 / k² = π² / 6`.

In Lean `1 / sin 0 = 0` and `1 / 0 = 0`, so the diagonal terms of the double sums vanish.

## References

* H. L. Montgomery, R. C. Vaughan, *Hilbert's inequality*, J. London Math. Soc. (2) 8 (1974).
* H. L. Montgomery, *The analytic principle of the large sieve*, Bull. Amer. Math. Soc. 84 (1978).
-/

@[expose] public section

open Finset ComplexConjugate

namespace TruthMines.Core.NumberTheory.Analytic.LargeSieve

section Kernel

variable {ι : Type*} [Fintype ι]

/-- A Hermitian matrix all of whose eigenvalues satisfy `μ² ≤ B` satisfies `‖A w‖² ≤ B ‖w‖²`. -/
private lemma sum_norm_mulVec_sq_le [DecidableEq ι] {A : Matrix ι ι ℂ} (hA : A.IsHermitian) {B : ℝ}
    (hB : ∀ i, hA.eigenvalues i ^ 2 ≤ B) (w : ι → ℂ) :
    ∑ r, ‖(A.mulVec w) r‖ ^ 2 ≤ B * ∑ r, ‖w r‖ ^ 2 := by
  have key (i : ι) : inner ℂ (hA.eigenvectorBasis i) (WithLp.toLp 2 (A.mulVec w)) =
      (hA.eigenvalues i : ℂ) * inner ℂ (hA.eigenvectorBasis i) (WithLp.toLp 2 w) := by
    have h := congrArg star (hA.mulVec_eigenvectorBasis i)
    rw [Matrix.star_mulVec, hA.eq] at h
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, h, dotProduct_comm w]
    simp [dotProduct, Finset.mul_sum, mul_assoc]
  have h1 := hA.eigenvectorBasis.sum_sq_norm_inner_right (WithLp.toLp 2 (A.mulVec w))
  have h2 := hA.eigenvectorBasis.sum_sq_norm_inner_right (WithLp.toLp 2 w)
  rw [EuclideanSpace.norm_sq_eq] at h1 h2
  simp only at h1 h2
  rw [← h1, ← h2, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [key, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  exact mul_le_mul_of_nonneg_right (hB i) (by positivity)

/-- Montgomery and Vaughan's eigenvalue estimate for an antisymmetric kernel with a companion
kernel. -/
private lemma eigenvalue_sq_le {h c : ι → ι → ℝ} (hanti : ∀ r s, h r s = -h s r)
    (canti : ∀ r s, c r s = -c s r)
    (hmul : ∀ r s t, r ≠ s → r ≠ t → s ≠ t → h r s * h r t = h s t * (c r s - c r t))
    {B : ℝ} (hB : ∀ s, ∑ r, (h r s ^ 2 + 2 * |h r s * c r s|) ≤ B)
    {u : ι → ℂ} (hu : u ≠ 0) {l : ℂ} (hl : conj l = -l)
    (heig : ∀ r, ∑ s, (h r s : ℂ) * u s = l * u r) : ‖l‖ ^ 2 ≤ B := by
  classical
  have hdiag (r) : h r r = 0 := by linarith [hanti r r]
  have cdiag (r) : c r r = 0 := by linarith [canti r r]
  set C : ι → ℝ := fun s => ∑ r, c r s with hC
  -- the Gram matrix of the columns of the kernel
  have gram (s t : ι) : ∑ r, h r s * h r t =
      (if s = t then ∑ r, h r s ^ 2 else 0) + h s t * (C s - C t) + 2 * (h s t * c s t) := by
    by_cases hst : s = t
    · subst hst
      simp [hdiag, sq]
    · have hterm (r : ι) : h r s * h r t = h s t * (c r s - c r t) +
          ((if r = s then h s t * c s t else 0) + (if r = t then h s t * c s t else 0)) := by
        by_cases hrs : r = s
        · subst hrs
          simp [hdiag, cdiag, hst]
        · by_cases hrt : r = t
          · subst hrt
            simp only [hdiag, cdiag, hrs, ite_false, ite_true]
            rw [canti r s]
            ring
          · simp [hrs, hrt, hmul r s t hrs hrt hst]
      rw [Finset.sum_congr rfl fun r _ => hterm r]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true, hst, ite_false, hC]
      ring
  have hcross₁ : ∑ s, ∑ t, u s * conj (u t) * ((h s t * C s : ℝ) : ℂ) =
      -l * ∑ s, (C s : ℂ) * (u s * conj (u s)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    have h1 : ∑ t, (h s t : ℂ) * conj (u t) = -l * conj (u s) := by
      have := congrArg conj (heig s)
      simpa [map_sum, hl] using this
    calc ∑ t, u s * conj (u t) * ((h s t * C s : ℝ) : ℂ)
        = u s * C s * ∑ t, (h s t : ℂ) * conj (u t) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun t _ => by push_cast; ring
      _ = _ := by rw [h1]; ring
  have hcross₂ : ∑ s, ∑ t, u s * conj (u t) * ((h s t * C t : ℝ) : ℂ) =
      -l * ∑ s, (C s : ℂ) * (u s * conj (u s)) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    calc ∑ s, u s * conj (u t) * ((h s t * C t : ℝ) : ℂ)
        = -(conj (u t) * C t * ∑ s, (h t s : ℂ) * u s) := by
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun s _ => by rw [hanti s t]; push_cast; ring
      _ = _ := by rw [heig t]; ring
  have hexp : ((‖l‖ ^ 2 * ∑ r, ‖u r‖ ^ 2 : ℝ) : ℂ) =
      ∑ s, ((‖u s‖ ^ 2 * ∑ r, h r s ^ 2 : ℝ) : ℂ) +
        ∑ s, ∑ t, u s * conj (u t) * ((2 * (h s t * c s t) : ℝ) : ℂ) := by
    calc ((‖l‖ ^ 2 * ∑ r, ‖u r‖ ^ 2 : ℝ) : ℂ)
        = ∑ r, (∑ s, (h r s : ℂ) * u s) * conj (∑ t, (h r t : ℂ) * u t) := by
          push_cast
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [heig r, map_mul, ← Complex.mul_conj', ← Complex.mul_conj']
          ring
      _ = ∑ s, ∑ t, u s * conj (u t) * ((∑ r, h r s * h r t : ℝ) : ℂ) := by
          simp only [map_sum, map_mul, Complex.conj_ofReal, Finset.sum_mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ => ?_
          push_cast
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun r _ => by ring
      _ = ∑ s, ∑ t, u s * conj (u t) * (((if s = t then ∑ r, h r s ^ 2 else 0) : ℝ) : ℂ) +
          (∑ s, ∑ t, u s * conj (u t) * ((h s t * C s : ℝ) : ℂ) -
            ∑ s, ∑ t, u s * conj (u t) * ((h s t * C t : ℝ) : ℂ)) +
          ∑ s, ∑ t, u s * conj (u t) * ((2 * (h s t * c s t) : ℝ) : ℂ) := by
          simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
          rw [gram s t]
          push_cast
          ring
      _ = _ := by
          rw [hcross₁, hcross₂, sub_self, add_zero]
          congr 1
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.sum_eq_single s (fun t _ hts => by simp [hts.symm]) (by simp)]
          rw [Complex.mul_conj']
          simp
  have hpos : 0 < ∑ r, ‖u r‖ ^ 2 := by
    obtain ⟨r, hr⟩ := Function.ne_iff.mp hu
    exact Finset.sum_pos' (fun _ _ => by positivity)
      ⟨r, Finset.mem_univ r, by have := norm_pos_iff.mpr hr; positivity⟩
  have hsymm (s t : ι) : |h s t * c s t| = |h t s * c t s| := by
    rw [hanti s t, canti s t, neg_mul_neg]
  have hbound : ‖l‖ ^ 2 * ∑ r, ‖u r‖ ^ 2 ≤ B * ∑ r, ‖u r‖ ^ 2 := by
    have hn := congrArg norm hexp
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hn
    rw [hn]
    calc _ ≤ ∑ s, ‖u s‖ ^ 2 * ∑ r, h r s ^ 2 +
          ∑ s, ∑ t, (‖u s‖ ^ 2 + ‖u t‖ ^ 2) * |h s t * c s t| := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
            rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ => ?_)
            rw [norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_mul,
              abs_two]
            nlinarith [abs_nonneg (h s t * c s t), two_mul_le_add_sq ‖u s‖ ‖u t‖]
      _ = ∑ s, ‖u s‖ ^ 2 * ∑ r, (h r s ^ 2 + 2 * |h r s * c r s|) := by
          have h2 : ∑ s, ∑ t, ‖u t‖ ^ 2 * |h s t * c s t| =
              ∑ s, ‖u s‖ ^ 2 * ∑ r, |h r s * c r s| := by
            rw [Finset.sum_comm]
            simp only [Finset.mul_sum]
          have h1 : ∑ s, ∑ t, ‖u s‖ ^ 2 * |h s t * c s t| =
              ∑ s, ‖u s‖ ^ 2 * ∑ r, |h r s * c r s| := by
            simp only [Finset.mul_sum]
            exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by rw [hsymm]
          have h3 : ∑ s, ∑ t, (‖u s‖ ^ 2 + ‖u t‖ ^ 2) * |h s t * c s t| =
              ∑ s, ∑ t, ‖u s‖ ^ 2 * |h s t * c s t| + ∑ s, ∑ t, ‖u t‖ ^ 2 * |h s t * c s t| := by
            simp only [add_mul, Finset.sum_add_distrib]
          rw [h3, h1, h2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          ring
      _ ≤ ∑ s, ‖u s‖ ^ 2 * B :=
          Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hB s) (by positivity)
      _ = B * ∑ r, ‖u r‖ ^ 2 := by rw [← Finset.sum_mul, mul_comm]
  exact le_of_mul_le_mul_right hbound hpos

/-- **Montgomery–Vaughan kernel bound.** Let `h` and `c` be real antisymmetric kernels with
`h r s * h r t = h s t * (c r s - c r t)` for distinct `r, s, t`. If every column sum of
`h² + 2 |h c|` is at most `B²`, then the bilinear form of `h` is bounded by `B`. -/
theorem norm_sum_kernel_le {h c : ι → ι → ℝ} (hanti : ∀ r s, h r s = -h s r)
    (canti : ∀ r s, c r s = -c s r)
    (hmul : ∀ r s t, r ≠ s → r ≠ t → s ≠ t → h r s * h r t = h s t * (c r s - c r t))
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ s, ∑ r, (h r s ^ 2 + 2 * |h r s * c r s|) ≤ B ^ 2)
    (u : ι → ℂ) :
    ‖∑ r, ∑ s, u r * conj (u s) * (h r s : ℂ)‖ ≤ B * ∑ r, ‖u r‖ ^ 2 := by
  classical
  set A : Matrix ι ι ℂ := fun r s => Complex.I * (h r s : ℂ) with hAdef
  have hA : A.IsHermitian := Matrix.IsHermitian.ext fun r s => by
    change star (Complex.I * (h s r : ℂ)) = Complex.I * (h r s : ℂ)
    rw [star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal, hanti s r]
    push_cast
    ring
  have hev (i : ι) : hA.eigenvalues i ^ 2 ≤ B ^ 2 := by
    have hne : (hA.eigenvectorBasis i : ι → ℂ) ≠ 0 := fun h0 =>
      hA.eigenvectorBasis.toBasis.ne_zero i (by
        ext r
        simpa using congrFun h0 r)
    have := eigenvalue_sq_le hanti canti hmul hB hne (l := -Complex.I * hA.eigenvalues i)
      (by simp) (fun r => by
        have h1 := congrFun (hA.mulVec_eigenvectorBasis i) r
        simp only [Matrix.mulVec, dotProduct, hAdef, Pi.smul_apply, Complex.real_smul, mul_assoc,
          ← Finset.mul_sum] at h1
        rw [mul_assoc, ← h1, ← mul_assoc]
        simp)
    simpa using this
  have hAu := sum_norm_mulVec_sq_le hA hev (fun r => conj (u r))
  have heq : ∑ r, ∑ s, u r * conj (u s) * (h r s : ℂ) =
      -Complex.I * ∑ r, u r * (A.mulVec fun r => conj (u r)) r := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [Matrix.mulVec, dotProduct, hAdef, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    linear_combination (u r * conj (u s) * (h r s : ℂ)) * Complex.I_mul_I
  rw [heq, norm_mul, norm_neg, Complex.norm_I, one_mul]
  simp only [RCLike.norm_conj] at hAu
  set S := ∑ r, ‖u r‖ ^ 2 with hS
  have hS0 : 0 ≤ S := by positivity
  calc ‖∑ r, u r * (A.mulVec fun r => conj (u r)) r‖
      ≤ ∑ r, ‖u r‖ * ‖(A.mulVec fun r => conj (u r)) r‖ :=
        (norm_sum_le _ _).trans_eq (by simp only [norm_mul])
    _ ≤ √S * √(∑ r, ‖(A.mulVec fun r => conj (u r)) r‖ ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ √S * √(B ^ 2 * S) := by gcongr
    _ = B * S := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hB0, mul_left_comm, Real.mul_self_sqrt hS0]

end Kernel

section Spacing

/-- `(1 + 2 cos θ) / sin² θ ≤ 3 / θ²` on `(0, π / 2]`, in product form. -/
private lemma sq_mul_one_add_two_cos_le {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 2) :
    t ^ 2 * (1 + 2 * Real.cos t) ≤ 3 * Real.sin t ^ 2 := by
  have hs : 0 ≤ t - t ^ 3 / 6 := by nlinarith [mul_nonneg h0 (sub_nonneg.2 h1)]
  have hsin := pow_le_pow_left₀ hs (Real.sin_ge_sub_cube h0) 2
  have hs' : 0 ≤ t / 2 - (t / 2) ^ 3 / 6 := by nlinarith [mul_nonneg h0 (sub_nonneg.2 h1)]
  have hcos := pow_le_pow_left₀ hs' (Real.sin_ge_sub_cube (by linarith : 0 ≤ t / 2)) 2
  have hc : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
    have := Real.cos_two_mul (t / 2)
    rw [mul_div_cancel₀ t two_ne_zero, Real.cos_sq'] at this
    linarith
  have hc' : 1 + 2 * Real.cos t ≤ 3 - t ^ 2 + t ^ 4 / 12 := by
    rw [hc]
    nlinarith [sq_nonneg (t ^ 3)]
  calc t ^ 2 * (1 + 2 * Real.cos t) ≤ t ^ 2 * (3 - t ^ 2 + t ^ 4 / 12) := by gcongr
    _ = 3 * (t - t ^ 3 / 6) ^ 2 := by ring
    _ ≤ _ := by linarith

/-- The column terms of the cosecant kernel are bounded by those of the kernel `1 / z`. -/
private lemma kernel_sin_le (z : ℝ) :
    (1 / Real.sin (Real.pi * z)) ^ 2 +
      2 * |1 / Real.sin (Real.pi * z) * (Real.cos (Real.pi * z) / Real.sin (Real.pi * z))| ≤
      3 / Real.pi ^ 2 * (1 / (z - round z) ^ 2) := by
  set y := z - round z with hy
  have hyabs : |y| ≤ 1 / 2 := abs_sub_round z
  have hz : Real.pi * z = Real.pi * y + (round z : ℤ) * Real.pi := by rw [hy]; ring
  have hsin : Real.sin (Real.pi * z) ^ 2 = Real.sin (Real.pi * |y|) ^ 2 := by
    rw [hz, Real.sin_add_int_mul_pi, mul_pow, ← zpow_natCast, ← zpow_mul, mul_comm (round z),
      zpow_mul]
    rcases abs_cases y with h | h <;> simp [h.1]
  have hcos : |Real.cos (Real.pi * z)| = Real.cos (Real.pi * |y|) := by
    rw [hz, Real.cos_add_int_mul_pi, abs_mul, abs_neg_one_zpow, one_mul]
    have : Real.cos (Real.pi * y) = Real.cos (Real.pi * |y|) := by
      rcases abs_cases y with h | h <;> simp [h.1]
    rw [this]
    refine abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩) <;>
      nlinarith [Real.pi_pos, abs_nonneg y]
  have hlhs : (1 / Real.sin (Real.pi * z)) ^ 2 +
      2 * |1 / Real.sin (Real.pi * z) * (Real.cos (Real.pi * z) / Real.sin (Real.pi * z))| =
      (1 + 2 * Real.cos (Real.pi * |y|)) / Real.sin (Real.pi * |y|) ^ 2 := by
    rw [← hsin, ← hcos, div_mul_div_comm, one_mul, ← sq, abs_div,
      abs_of_nonneg (sq_nonneg (Real.sin (Real.pi * z)))]
    ring
  rw [hlhs]
  rcases eq_or_ne y 0 with h0 | h0
  · simp [h0]
  have hy0 : 0 < |y| := abs_pos.2 h0
  have hs : 0 < Real.sin (Real.pi * |y|) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have := sq_mul_one_add_two_cos_le (t := Real.pi * |y|) (by positivity)
    (by nlinarith [Real.pi_le_four, Real.pi_pos])
  rw [mul_one_div, div_div, div_le_div_iff₀ (by positivity) (by positivity), ← sq_abs y]
  linarith [mul_pow Real.pi |y| 2]

private lemma sum_one_div_sq_le_aux {ι : Type*} (T : Finset ι) (y : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hy : ∀ r ∈ T, δ ≤ y r) (hsep : ∀ r ∈ T, ∀ s ∈ T, r ≠ s → δ ≤ |y r - y s|) :
    ∑ r ∈ T, 1 / y r ^ 2 ≤ Real.pi ^ 2 / 6 / δ ^ 2 := by
  classical
  set k : ι → ℕ := fun r => ⌊y r / δ⌋₊ with hk
  have hkle (r) (hr : r ∈ T) : (k r : ℝ) * δ ≤ y r := by
    have := Nat.floor_le (div_nonneg (hδ.le.trans (hy r hr)) hδ.le)
    rwa [le_div_iff₀ hδ] at this
  have hklt (r) : y r < (k r + 1) * δ := by
    have := Nat.lt_floor_add_one (y r / δ)
    rwa [div_lt_iff₀ hδ] at this
  have hk1 (r) (hr : r ∈ T) : 1 ≤ k r :=
    Nat.le_floor (by rw [Nat.cast_one, one_le_div hδ]; exact hy r hr)
  have hinj : Set.InjOn k T := by
    intro r hr s hs hrs
    by_contra hne
    have h1 := hsep r hr s hs hne
    have h2 := hkle r hr
    have h3 := hkle s hs
    have h4 := hklt r
    have h5 := hklt s
    rw [hrs] at h2 h4
    rcases abs_cases (y r - y s) with h | h <;> nlinarith
  calc ∑ r ∈ T, 1 / y r ^ 2 ≤ ∑ r ∈ T, 1 / (k r : ℝ) ^ 2 / δ ^ 2 := by
        refine Finset.sum_le_sum fun r hr => ?_
        have h1 : (0 : ℝ) < k r := by exact_mod_cast hk1 r hr
        rw [div_div, ← mul_pow]
        have := hkle r hr
        gcongr
    _ = (∑ n ∈ T.image k, 1 / (n : ℝ) ^ 2) / δ ^ 2 := by
        rw [Finset.sum_image hinj, Finset.sum_div]
    _ ≤ _ := by
        gcongr
        exact sum_le_hasSum _ (fun _ _ => by positivity) hasSum_zeta_two

/-- `∑ 1 / y r ² ≤ π² / (3 δ²)` for `δ`-separated reals of absolute value at least `δ`. -/
private lemma sum_one_div_sq_le {ι : Type*} (T : Finset ι) (y : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hy : ∀ r ∈ T, δ ≤ |y r|) (hsep : ∀ r ∈ T, ∀ s ∈ T, r ≠ s → δ ≤ |y r - y s|) :
    ∑ r ∈ T, 1 / y r ^ 2 ≤ Real.pi ^ 2 / 3 / δ ^ 2 := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not T fun r => 0 < y r]
  have h1 := sum_one_div_sq_le_aux (T.filter fun r => 0 < y r) y hδ
    (fun r hr => by
      rw [Finset.mem_filter] at hr
      simpa [abs_of_pos hr.2] using hy r hr.1)
    (fun r hr s hs => hsep r (Finset.mem_filter.1 hr).1 s (Finset.mem_filter.1 hs).1)
  have h2 := sum_one_div_sq_le_aux (T.filter fun r => ¬ 0 < y r) (fun r => -y r) hδ
    (fun r hr => by
      rw [Finset.mem_filter] at hr
      simpa [abs_of_nonpos (not_lt.1 hr.2)] using hy r hr.1)
    (fun r hr s hs hrs => by
      have := hsep r (Finset.mem_filter.1 hr).1 s (Finset.mem_filter.1 hs).1 hrs
      rwa [← abs_neg, neg_sub, ← neg_sub_neg] at this)
  simp only [neg_sq] at h2
  calc _ ≤ Real.pi ^ 2 / 6 / δ ^ 2 + Real.pi ^ 2 / 6 / δ ^ 2 := add_le_add h1 h2
    _ = _ := by ring

end Spacing

/-- **Montgomery–Vaughan's generalized Hilbert inequality**, circle form: if the `x r` are
`δ`-separated modulo one, the cosecant form has norm at most `δ⁻¹`. -/
theorem norm_sum_div_sin_le {ι : Type*} [Fintype ι] (x : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hx : Pairwise fun r s => δ ≤ ‖((x r - x s : ℝ) : UnitAddCircle)‖) (u : ι → ℂ) :
    ‖∑ r, ∑ s, u r * conj (u s) / (Real.sin (Real.pi * (x r - x s)) : ℂ)‖ ≤
      δ⁻¹ * ∑ r, ‖u r‖ ^ 2 := by
  classical
  have hsin (r s : ι) (hrs : r ≠ s) : Real.sin (Real.pi * (x r - x s)) ≠ 0 := by
    intro h0
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1 h0
    have hk' : x r - x s = k :=
      (mul_right_cancel₀ Real.pi_ne_zero (hk.trans (mul_comm _ _))).symm
    have := hx hrs
    simp only [hk', UnitAddCircle.norm_eq, round_intCast, sub_self, abs_zero] at this
    linarith
  have hneg (r s : ι) : Real.pi * (x r - x s) = -(Real.pi * (x s - x r)) := by ring
  have := norm_sum_kernel_le (h := fun r s => 1 / Real.sin (Real.pi * (x r - x s)))
    (c := fun r s => Real.cos (Real.pi * (x r - x s)) / Real.sin (Real.pi * (x r - x s)))
    (fun r s => by rw [hneg r s, Real.sin_neg, one_div_neg_eq_neg_one_div])
    (fun r s => by rw [hneg r s, Real.sin_neg, Real.cos_neg, div_neg])
    (fun r s t hrs hrt hst => by
      have h1 := hsin r s hrs
      have h2 := hsin r t hrt
      have h3 := hsin s t hst
      have h4 : Real.sin (Real.pi * (x s - x t)) =
          Real.sin (Real.pi * (x r - x t)) * Real.cos (Real.pi * (x r - x s)) -
            Real.cos (Real.pi * (x r - x t)) * Real.sin (Real.pi * (x r - x s)) := by
        rw [← Real.sin_sub]
        congr 1
        ring
      rw [div_sub_div _ _ h1 h2, div_mul_div_comm, div_mul_div_comm, one_mul, one_mul,
        div_eq_div_iff (mul_ne_zero h1 h2) (mul_ne_zero h3 (mul_ne_zero h1 h2)), h4]
      ring)
    (inv_nonneg.2 hδ.le) (fun s => ?_) u
  · simpa only [one_div, Complex.ofReal_inv, ← div_eq_mul_inv] using this
  set y : ι → ℝ := fun r => x r - x s - round (x r - x s) with hy
  have hys : 1 / y s ^ 2 = 0 := by simp [hy]
  calc _ ≤ ∑ r, 3 / Real.pi ^ 2 * (1 / y r ^ 2) :=
        Finset.sum_le_sum fun r _ => kernel_sin_le (x r - x s)
    _ = 3 / Real.pi ^ 2 * ∑ r ∈ Finset.univ.erase s, 1 / y r ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_erase (f := fun r => 1 / y r ^ 2) _ hys]
    _ ≤ 3 / Real.pi ^ 2 * (Real.pi ^ 2 / 3 / δ ^ 2) := by
        gcongr
        refine sum_one_div_sq_le _ y hδ (fun r hr => ?_) fun r _ r' _ hrr' => ?_
        · exact (hx (Finset.ne_of_mem_erase hr)).trans_eq UnitAddCircle.norm_eq
        · refine (hx hrr').trans ?_
          rw [UnitAddCircle.norm_eq]
          refine (round_le _ (round (x r - x s) - round (x r' - x s))).trans_eq ?_
          simp only [hy]
          congr 1
          push_cast
          ring
    _ = δ⁻¹ ^ 2 := by
        have := Real.pi_ne_zero
        field_simp

/-- **Montgomery–Vaughan's generalized Hilbert inequality**, line form: if the `y r` are
`δ`-separated real numbers, the form with kernel `1 / (y r - y s)` has norm at most `π / δ`. For
`y r = r` this is Hilbert's inequality with Schur's constant `π`. -/
theorem norm_sum_div_sub_le {ι : Type*} [Fintype ι] (y : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hy : Pairwise fun r s => δ ≤ |y r - y s|) (u : ι → ℂ) :
    ‖∑ r, ∑ s, u r * conj (u s) / ((y r - y s : ℝ) : ℂ)‖ ≤ Real.pi / δ * ∑ r, ‖u r‖ ^ 2 := by
  classical
  have hne (r s : ι) (hrs : r ≠ s) : y r - y s ≠ 0 :=
    abs_pos.1 (hδ.trans_le (hy hrs))
  have hneg (r s : ι) : 1 / (y r - y s) = -(1 / (y s - y r)) := by
    rw [← one_div_neg_eq_neg_one_div, neg_sub]
  have := norm_sum_kernel_le (h := fun r s => 1 / (y r - y s)) (c := fun r s => 1 / (y r - y s))
    hneg hneg
    (fun r s t hrs hrt hst => by
      have h1 := hne r s hrs
      have h2 := hne r t hrt
      have h3 := hne s t hst
      field_simp
      ring)
    (by positivity : 0 ≤ Real.pi / δ) (fun s => ?_) u
  · simpa only [one_div, Complex.ofReal_inv, ← div_eq_mul_inv] using this
  calc _ = 3 * ∑ r ∈ Finset.univ.erase s, 1 / (y r - y s) ^ 2 := by
        rw [Finset.sum_erase _ (by simp), Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [← sq, abs_of_nonneg (sq_nonneg _), one_div_pow]
        ring
    _ ≤ 3 * (Real.pi ^ 2 / 3 / δ ^ 2) := by
        gcongr
        refine sum_one_div_sq_le _ (fun r => y r - y s) hδ
          (fun r hr => hy (Finset.ne_of_mem_erase hr)) fun r _ r' _ hrr' => ?_
        rw [sub_sub_sub_cancel_right]
        exact hy hrr'
    _ = (Real.pi / δ) ^ 2 := by ring

end TruthMines.Core.NumberTheory.Analytic.LargeSieve
