import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Refined BMV lower bound: `E_{3,3}` when one matrix has at most three eigenvalues

Open Quantum Problem 40 (the refined BMV conjecture) asks, for Hermitian `H`, `K` and
integers `n, m ≥ 0`, whether the average `A_{n,m}(e^H, e^K)` of `tr W` over all words `W` with
`n` letters `e^H` and `m` letters `e^K` satisfies the lower bound
`L_{n,m} : A_{n,m}(e^H, e^K) ≥ tr exp (nH + mK)`.
Hägele (arXiv:2611.00129) proves `L_{n,m}` through the intermediate inequality
`E_{n,m} : A_{n,m}(A, B) ≥ tr (A^{n/m} B)^m` for positive semidefinite `A`, `B`, followed by
the Araki–Lieb–Thirring inequality. For `(n, m) = (3, 3)` the twenty words give
`A_{3,3} = (3V + 6E + C)/10` with `V = tr A³B³`, `E = Re tr A²BAB²`, `C = tr (AB)³`, so

  `E_{3,3}  ⟺  V + 2E ≥ 3C`.

Hägele establishes `E_{3,3}` in dimension at most three (by a computer-assisted certificate in
dimension three) and records the case of dimension at least four as open.

## Main results

* `E33_of_three_eigenvalues`: if `A`, `B` are positive semidefinite complex matrices of any size
  and `A` has at most three distinct eigenvalues, then `V + 2E ≥ 3C`.
* `E33_of_three_eigenvalues_right`: the same when `B` has at most three distinct eigenvalues.
* `E33_of_projections`: the underlying statement for `A = l₀P₀ + l₁P₁ + l₂P₂` with complementary
  orthogonal projections `Pᵢ` and `lᵢ ≥ 0`.

## Proof

Write `t i j k = tr (Pᵢ B Pⱼ B Pₖ B)`. Inserting `1 = P₀ + P₁ + P₂` expands each trace into
three-cycle traces, and `Re t` is invariant under all permutations of `(i, j, k)` (cyclicity and
conjugation). Grouping by index multisets gives
`V + 2E - 3C = Σ_{i ≠ k} (lᵢ - lₖ)² (lₖ + 4lᵢ) Re t i i k + 2 S(l₀, l₁, l₂) Re t 0 1 2`,
where `S(x,y,z) = (x+y+z)³ - 2(x+y+z)(xy+yz+zx) - 9xyz`.
For each "middle" index `k` with other indices `i, j` and reals `a, b`, the Gram form
`a² Re t k i i + 2ab Re t k i j + b² Re t k j j = ‖Yᴴ (aPᵢ + bPⱼ) B Pₖ‖²` is nonnegative
(`B = Y Yᴴ`). A `2 × 2` positivity argument then bounds `|Re t 0 1 2|` against the diagonal
terms with weights `|lᵢ - lₖ| |lⱼ - lₖ| · 2pq/(p+q)` (`p = lₖ + 4lᵢ`, `q = lₖ + 4lⱼ`, a harmonic
mean bounding `√(pq)` from below), and the proof closes with the scalar inequality
`S ≤ Σₖ |lᵢ - lₖ| |lⱼ - lₖ| · 2pq/(p+q)`. For `x ≤ y = x + b ≤ z = x + b + c`, clearing
denominators turns this into `16 b c · (a polynomial with nonnegative coefficients) ≥ 0`.
-/

noncomputable section

namespace TruthMines.RefinedBMV

open Matrix
open scoped ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Real-coefficient combination of three matrices. -/
def comb (P : Fin 3 → Matrix n n ℂ) (f : Fin 3 → ℝ) : Matrix n n ℂ :=
  ∑ i, ((f i : ℝ) : ℂ) • P i

/-- Real part of the three-cycle trace `tr (P i B P j B P k B)`. -/
def tau (P : Fin 3 → Matrix n n ℂ) (B : Matrix n n ℂ) (i j k : Fin 3) : ℝ :=
  (trace (P i * B * P j * B * P k * B)).re

omit [DecidableEq n] in
theorem tau_rot (P : Fin 3 → Matrix n n ℂ) (B : Matrix n n ℂ) (i j k : Fin 3) :
    tau P B i j k = tau P B j k i := by
  unfold tau
  have : P i * B * P j * B * P k * B = (P i * B) * (P j * B * P k * B) := by
    simp only [Matrix.mul_assoc]
  rw [this, trace_mul_comm]
  simp only [Matrix.mul_assoc]

omit [DecidableEq n] in
theorem tau_rev (P : Fin 3 → Matrix n n ℂ) (B : Matrix n n ℂ)
    (hP : ∀ i, (P i)ᴴ = P i) (hB : Bᴴ = B) (i j k : Fin 3) :
    tau P B i j k = tau P B k j i := by
  unfold tau
  have h1 : (P i * B * P j * B * P k * B)ᴴ = B * (P k * B * P j * B * P i) := by
    simp only [conjTranspose_mul, hP, hB, Matrix.mul_assoc]
  have h2 : trace (B * (P k * B * P j * B * P i)) = trace (P k * B * P j * B * P i * B) := by
    rw [trace_mul_comm]
  have h3 := trace_conjTranspose (P i * B * P j * B * P k * B)
  rw [h1, h2] at h3
  rw [h3]
  simp

theorem re_cast3 (a b c : ℝ) (z : ℂ) :
    ((a : ℂ) * ((b : ℂ) * ((c : ℂ) * z))).re = a * b * c * z.re := by
  rw [show (a : ℂ) * ((b : ℂ) * ((c : ℂ) * z)) = ((a * b * c : ℝ) : ℂ) * z by push_cast; ring]
  exact Complex.re_ofReal_mul _ _

theorem trace_expand (P : Fin 3 → Matrix n n ℂ) (B : Matrix n n ℂ) (f g h : Fin 3 → ℝ) :
    (trace (comb P f * B * comb P g * B * comb P h * B)).re =
      ∑ i, ∑ j, ∑ k, f i * g j * h k * tau P B i j k := by
  simp only [comb, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, trace_sum,
    trace_smul, smul_eq_mul, Complex.re_sum]
  simp only [re_cast3, Fin.sum_univ_three, tau]
  ring

theorem comb_mul (P : Fin 3 → Matrix n n ℂ)
    (hPP : ∀ i j, P i * P j = if i = j then P i else 0) (f g : Fin 3 → ℝ) :
    comb P f * comb P g = comb P (fun i => f i * g i) := by
  simp only [comb, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, hPP]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [smul_ite]

omit [Fintype n] in
theorem comb_one (P : Fin 3 → Matrix n n ℂ) (hsum : ∑ i, P i = 1) :
    comb P (fun _ => 1) = 1 := by
  simp [comb, hsum]

omit [Fintype n] [DecidableEq n] in
theorem comb_herm (P : Fin 3 → Matrix n n ℂ) (hP : ∀ i, (P i)ᴴ = P i) (f : Fin 3 → ℝ) :
    (comb P f)ᴴ = comb P f := by
  simp [comb, conjTranspose_sum, conjTranspose_smul, hP]

/-- Three times the symmetrised kernel. -/
def S3 (x y z : ℝ) : ℝ :=
  (x + y + z) ^ 3 - 2 * (x + y + z) * (x * y + y * z + z * x) - 9 * (x * y * z)

/-- Harmonic-mean lower bound for a geometric mean. -/
def hm (p q : ℝ) : ℝ := 2 * p * q / (p + q)

/-- Off-diagonal weight for middle value `m` and outer values `a`, `b`. -/
def rho1 (m a b : ℝ) : ℝ := |a - m| * |b - m| * hm (m + 4 * a) (m + 4 * b)

/-- Sum of the off-diagonal weights over the three middles. -/
def rho (x y z : ℝ) : ℝ := rho1 x y z + rho1 y x z + rho1 z x y

theorem S3_nonneg {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ S3 x y z := by
  unfold S3
  nlinarith [mul_nonneg (add_nonneg (add_nonneg hx hy) hz)
      (add_nonneg (add_nonneg (sq_nonneg (x - y)) (sq_nonneg (y - z))) (sq_nonneg (z - x))),
    mul_nonneg hx (sq_nonneg (y - z)), mul_nonneg hy (sq_nonneg (z - x)),
    mul_nonneg hz (sq_nonneg (x - y))]

theorem hm_sq_le {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) : hm p q ^ 2 ≤ p * q := by
  unfold hm
  rcases (add_nonneg hp hq).eq_or_lt with h | h
  · rw [← h]; simp; positivity
  · rw [div_pow, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (mul_nonneg hp hq) (sq_nonneg (p - q))]

theorem S3_le_rho_sorted {x y z : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z) :
    S3 x y z ≤ rho x y z := by
  obtain ⟨b, hb, rfl⟩ : ∃ b, 0 ≤ b ∧ y = x + b := ⟨y - x, by linarith, by ring⟩
  obtain ⟨c, hc, rfl⟩ : ∃ c, 0 ≤ c ∧ z = x + b + c := ⟨z - (x + b), by linarith, by ring⟩
  unfold rho rho1 hm S3
  have e1 : |x + b - x| = b := by rw [show x + b - x = b by ring, abs_of_nonneg hb]
  have e2 : |x + b + c - x| = b + c := by
    rw [show x + b + c - x = b + c by ring, abs_of_nonneg (by linarith)]
  have e3 : |x - (x + b)| = b := by rw [show x - (x + b) = -b by ring, abs_neg, abs_of_nonneg hb]
  have e4 : |x + b + c - (x + b)| = c := by
    rw [show x + b + c - (x + b) = c by ring, abs_of_nonneg hc]
  have e5 : |x - (x + b + c)| = b + c := by
    rw [show x - (x + b + c) = -(b + c) by ring, abs_neg, abs_of_nonneg (by linarith)]
  have e6 : |x + b - (x + b + c)| = c := by
    rw [show x + b - (x + b + c) = -c by ring, abs_neg, abs_of_nonneg hc]
  rw [e1, e2, e3, e4, e5, e6]
  rcases (add_nonneg (add_nonneg hx hb) hc).eq_or_lt with h0 | h0
  · have hx0 : x = 0 := by linarith
    have hb0 : b = 0 := by linarith
    have hc0 : c = 0 := by linarith
    subst hx0 hb0 hc0; norm_num
  · have d1 : 0 < x + 4 * (x + b) + (x + 4 * (x + b + c)) := by linarith
    have d2 : 0 < x + b + 4 * x + (x + b + 4 * (x + b + c)) := by linarith
    have d3 : 0 < x + b + c + 4 * x + (x + b + c + 4 * (x + b)) := by linarith
    rw [← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc, div_add_div _ _ d1.ne' d2.ne',
      div_add_div _ _ (by positivity) d3.ne', le_div_iff₀ (by positivity)]
    have key : 0 ≤ 16 * b * c * (625*x^4 + 1625*x^3*b + 875*x^3*c + 1475*x^2*b^2 + 1500*x^2*b*c
        + 350*x^2*c^2 + 535*x*b^3 + 755*x*b^2*c + 320*x*b*c^2 + 40*x*c^3 + 60*b^4 + 96*b^3*c
        + 46*b^2*c^2 + 6*b*c^3) := by positivity
    nlinarith [key]

theorem S3_le_rho {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    S3 x y z ≤ rho x y z := by
  have r1 : S3 x z y = S3 x y z := by unfold S3; ring
  have r2 : rho x z y = rho x y z := by unfold rho rho1 hm; ring_nf
  have r3 : S3 z x y = S3 x y z := by unfold S3; ring
  have r4 : rho z x y = rho x y z := by unfold rho rho1 hm; ring_nf
  have r5 : S3 y x z = S3 x y z := by unfold S3; ring
  have r6 : rho y x z = rho x y z := by unfold rho rho1 hm; ring_nf
  have r7 : S3 y z x = S3 x y z := by unfold S3; ring
  have r8 : rho y z x = rho x y z := by unfold rho rho1 hm; ring_nf
  have r9 : S3 z y x = S3 x y z := by unfold S3; ring
  have r10 : rho z y x = rho x y z := by unfold rho rho1 hm; ring_nf
  rcases le_total x y with h1 | h1 <;> rcases le_total y z with h2 | h2 <;>
    rcases le_total x z with h3 | h3
  · exact S3_le_rho_sorted hx h1 h2
  · exact S3_le_rho_sorted hx h1 h2
  · have := S3_le_rho_sorted hx h3 h2; linarith
  · have := S3_le_rho_sorted hz h3 h1; linarith
  · have := S3_le_rho_sorted hy h1 h3; linarith
  · have := S3_le_rho_sorted hy h2 h3; linarith
  · have := S3_le_rho_sorted hz h2 h1; linarith
  · have := S3_le_rho_sorted hz h2 h1; linarith

theorem rho1_sq_le {m a b : ℝ} (h0 : 0 ≤ m) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    rho1 m a b ^ 2 ≤ ((a - m) ^ 2 * (m + 4 * a)) * ((b - m) ^ 2 * (m + 4 * b)) := by
  have h := hm_sq_le (p := m + 4 * a) (q := m + 4 * b) (by linarith) (by linarith)
  calc rho1 m a b ^ 2 = ((a - m) ^ 2 * (b - m) ^ 2) * hm (m + 4 * a) (m + 4 * b) ^ 2 := by
        unfold rho1; rw [mul_pow, mul_pow, sq_abs, sq_abs]
    _ ≤ ((a - m) ^ 2 * (b - m) ^ 2) * ((m + 4 * a) * (m + 4 * b)) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

theorem gram2 {u v w α β γ : ℝ} (hG : ∀ a b : ℝ, 0 ≤ a ^ 2 * u + 2 * a * b * w + b ^ 2 * v)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : γ ^ 2 ≤ α * β) : 0 ≤ α * u + β * v + 2 * γ * w := by
  have hv : 0 ≤ v := by simpa using hG 0 1
  have hu : 0 ≤ u := by simpa using hG 1 0
  rcases hα.eq_or_lt with h | h
  · subst h
    have hγ0 : γ = 0 := by nlinarith [sq_nonneg γ]
    subst hγ0
    nlinarith [mul_nonneg hβ hv]
  · have h1 := hG α γ
    nlinarith [mul_nonneg (sub_nonneg.2 hγ) hv]

theorem final_comb {T w r s : ℝ} (h1 : 0 ≤ T + 2 * r * w) (h2 : 0 ≤ T - 2 * r * w)
    (hs : 0 ≤ s) (hsr : s ≤ r) : 0 ≤ T + 2 * s * w := by
  rcases (hs.trans hsr).eq_or_lt with h | h
  · have : s = 0 := le_antisymm (h ▸ hsr) hs
    subst this; linarith
  · nlinarith [mul_nonneg (add_nonneg (hs.trans hsr) hs) h1, mul_nonneg (sub_nonneg.2 hsr) h2]

theorem gram_nonneg (P : Fin 3 → Matrix n n ℂ) (hP : ∀ i, (P i)ᴴ = P i)
    (hPP : ∀ i j, P i * P j = if i = j then P i else 0) (Y B : Matrix n n ℂ) (hBY : B = Y * Yᴴ)
    (e f : Fin 3 → ℝ) (he : ∀ i, e i * e i = e i) :
    0 ≤ ∑ i, ∑ j, ∑ k, e i * f j * f k * tau P B i j k := by
  have hB : Bᴴ = B := by rw [hBY, conjTranspose_mul, conjTranspose_conjTranspose]
  set M := Yᴴ * comb P f * B * comb P e with hM
  have h1 : Mᴴ * M = comb P e * B * comb P f * B * comb P f * B * comb P e := by
    rw [hM]
    simp only [conjTranspose_mul, comb_herm P hP, hB, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [hBY]
    simp only [Matrix.mul_assoc]
  have h2 : trace (Mᴴ * M) = trace (comb P e * B * comb P f * B * comb P f * B) := by
    rw [h1, trace_mul_comm]
    simp only [← Matrix.mul_assoc, comb_mul P hPP, he]
  have h3 : 0 ≤ (trace (Mᴴ * M)).re := by
    have := (posSemidef_conjTranspose_mul_self M).trace_nonneg
    exact (Complex.le_def.mp this).1
  rw [h2, trace_expand] at h3
  exact h3

/-- Core certificate: `E_{3,3}` for `A = ∑ l i • P i` with three complementary orthogonal
projections and `B = Y Yᴴ`. -/
theorem E33_core (P : Fin 3 → Matrix n n ℂ) (hP : ∀ i, (P i)ᴴ = P i)
    (hPP : ∀ i j, P i * P j = if i = j then P i else 0) (hsum : ∑ i, P i = 1)
    (l : Fin 3 → ℝ) (hl : ∀ i, 0 ≤ l i) (Y B : Matrix n n ℂ) (hBY : B = Y * Yᴴ) :
    3 * (trace ((comb P l * B) ^ 3)).re ≤
      (trace (comb P l ^ 3 * B ^ 3)).re + 2 * (trace (comb P l ^ 2 * B * comb P l * B ^ 2)).re := by
  have hB : Bᴴ = B := by rw [hBY, conjTranspose_mul, conjTranspose_conjTranspose]
  have hA2 : comb P l * comb P l = comb P (fun i => l i ^ 2) := by
    rw [comb_mul P hPP]; congr 1; funext i; ring
  have hA3 : comb P l * comb P l * comb P l = comb P (fun i => l i ^ 3) := by
    rw [hA2, comb_mul P hPP]; congr 1
  have h1 : comb P (fun _ => 1) = 1 := comb_one P hsum
  have hV : comb P l ^ 3 * B ^ 3 =
      comb P (fun i => l i ^ 3) * B * comb P (fun _ => 1) * B * comb P (fun _ => 1) * B := by
    rw [← hA3, h1]
    simp only [pow_succ, pow_zero, one_mul, mul_one, Matrix.mul_assoc]
  have hE : comb P l ^ 2 * B * comb P l * B ^ 2 =
      comb P (fun i => l i ^ 2) * B * comb P l * B * comb P (fun _ => 1) * B := by
    rw [← hA2, h1]
    simp only [pow_succ, pow_zero, one_mul, mul_one, Matrix.mul_assoc]
  have hC : (comb P l * B) ^ 3 = comb P l * B * comb P l * B * comb P l * B := by
    simp only [pow_succ, pow_zero, one_mul, Matrix.mul_assoc]
  rw [hV, hE, hC, trace_expand, trace_expand, trace_expand]
  simp only [Fin.sum_univ_three]
  have c010 : tau P B 0 1 0 = tau P B 0 0 1 :=
    ((tau_rot P B 0 1 0).trans (tau_rot P B 1 0 0))
  have c020 : tau P B 0 2 0 = tau P B 0 0 2 :=
    ((tau_rot P B 0 2 0).trans (tau_rot P B 2 0 0))
  have c021 : tau P B 0 2 1 = tau P B 0 1 2 :=
    ((tau_rot P B 0 2 1).trans (tau_rev P B hP hB 2 1 0))
  have c100 : tau P B 1 0 0 = tau P B 0 0 1 :=
    (tau_rot P B 1 0 0)
  have c101 : tau P B 1 0 1 = tau P B 0 1 1 :=
    (tau_rot P B 1 0 1)
  have c102 : tau P B 1 0 2 = tau P B 0 1 2 :=
    ((tau_rev P B hP hB 1 0 2).trans (tau_rot P B 2 0 1))
  have c110 : tau P B 1 1 0 = tau P B 0 1 1 :=
    (tau_rev P B hP hB 1 1 0)
  have c120 : tau P B 1 2 0 = tau P B 0 1 2 :=
    ((tau_rot P B 1 2 0).trans (tau_rot P B 2 0 1))
  have c121 : tau P B 1 2 1 = tau P B 1 1 2 :=
    ((tau_rot P B 1 2 1).trans (tau_rot P B 2 1 1))
  have c200 : tau P B 2 0 0 = tau P B 0 0 2 :=
    (tau_rot P B 2 0 0)
  have c201 : tau P B 2 0 1 = tau P B 0 1 2 :=
    (tau_rot P B 2 0 1)
  have c202 : tau P B 2 0 2 = tau P B 0 2 2 :=
    (tau_rot P B 2 0 2)
  have c210 : tau P B 2 1 0 = tau P B 0 1 2 :=
    (tau_rev P B hP hB 2 1 0)
  have c211 : tau P B 2 1 1 = tau P B 1 1 2 :=
    (tau_rot P B 2 1 1)
  have c212 : tau P B 2 1 2 = tau P B 1 2 2 :=
    (tau_rot P B 2 1 2)
  have c220 : tau P B 2 2 0 = tau P B 0 2 2 :=
    (tau_rev P B hP hB 2 2 0)
  have c221 : tau P B 2 2 1 = tau P B 1 2 2 :=
    (tau_rev P B hP hB 2 2 1)
  simp only [c010, c020, c021, c100, c101, c102, c110, c120, c121,
    c200, c201, c202, c210, c211, c212, c220, c221]
  have he0 : ∀ i : Fin 3, (if i = 0 then (1:ℝ) else 0) * (if i = 0 then 1 else 0) =
      (if i = 0 then 1 else 0) := by intro i; split_ifs <;> norm_num
  have he1 : ∀ i : Fin 3, (if i = 1 then (1:ℝ) else 0) * (if i = 1 then 1 else 0) =
      (if i = 1 then 1 else 0) := by intro i; split_ifs <;> norm_num
  have he2 : ∀ i : Fin 3, (if i = 2 then (1:ℝ) else 0) * (if i = 2 then 1 else 0) =
      (if i = 2 then 1 else 0) := by intro i; split_ifs <;> norm_num
  have g0 : ∀ a b : ℝ, 0 ≤ a ^ 2 * tau P B 0 1 1 + 2 * a * b * tau P B 0 1 2 +
      b ^ 2 * tau P B 0 2 2 := by
    intro a b
    have h := gram_nonneg P hP hPP Y B hBY _ ![0, a, b] he0
    simp only [Fin.sum_univ_three] at h
    simp only [c010, c020, c021, c100, c101, c102, c110, c120, c121,
      c200, c201, c202, c210, c211, c212, c220, c221] at h
    norm_num at h
    linarith
  have g1 : ∀ a b : ℝ, 0 ≤ a ^ 2 * tau P B 0 0 1 + 2 * a * b * tau P B 0 1 2 +
      b ^ 2 * tau P B 1 2 2 := by
    intro a b
    have h := gram_nonneg P hP hPP Y B hBY _ ![a, 0, b] he1
    simp only [Fin.sum_univ_three] at h
    simp only [c010, c020, c021, c100, c101, c102, c110, c120, c121,
      c200, c201, c202, c210, c211, c212, c220, c221] at h
    norm_num at h
    linarith
  have g2 : ∀ a b : ℝ, 0 ≤ a ^ 2 * tau P B 0 0 2 + 2 * a * b * tau P B 0 1 2 +
      b ^ 2 * tau P B 1 1 2 := by
    intro a b
    have h := gram_nonneg P hP hPP Y B hBY _ ![a, b, 0] he2
    simp only [Fin.sum_univ_three] at h
    simp only [c010, c020, c021, c100, c101, c102, c110, c120, c121,
      c200, c201, c202, c210, c211, c212, c220, c221] at h
    norm_num at h
    linarith
  have x0 := hl 0
  have y0 := hl 1
  have z0 := hl 2
  have k0p := gram2
    (α := (l 1 - l 0) ^ 2 * (l 0 + 4 * l 1))
    (β := (l 2 - l 0) ^ 2 * (l 0 + 4 * l 2))
    (γ := rho1 (l 0) (l 1) (l 2)) g0 (by positivity) (by positivity) (rho1_sq_le x0 y0 z0)
  have k0m := gram2
    (α := (l 1 - l 0) ^ 2 * (l 0 + 4 * l 1))
    (β := (l 2 - l 0) ^ 2 * (l 0 + 4 * l 2))
    (γ := -rho1 (l 0) (l 1) (l 2)) g0 (by positivity) (by positivity)
    (by rw [neg_sq]; exact rho1_sq_le x0 y0 z0)
  have k1p := gram2
    (α := (l 0 - l 1) ^ 2 * (l 1 + 4 * l 0))
    (β := (l 2 - l 1) ^ 2 * (l 1 + 4 * l 2))
    (γ := rho1 (l 1) (l 0) (l 2)) g1 (by positivity) (by positivity) (rho1_sq_le y0 x0 z0)
  have k1m := gram2
    (α := (l 0 - l 1) ^ 2 * (l 1 + 4 * l 0))
    (β := (l 2 - l 1) ^ 2 * (l 1 + 4 * l 2))
    (γ := -rho1 (l 1) (l 0) (l 2)) g1 (by positivity) (by positivity)
    (by rw [neg_sq]; exact rho1_sq_le y0 x0 z0)
  have k2p := gram2
    (α := (l 0 - l 2) ^ 2 * (l 2 + 4 * l 0))
    (β := (l 1 - l 2) ^ 2 * (l 2 + 4 * l 1))
    (γ := rho1 (l 2) (l 0) (l 1)) g2 (by positivity) (by positivity) (rho1_sq_le z0 x0 y0)
  have k2m := gram2
    (α := (l 0 - l 2) ^ 2 * (l 2 + 4 * l 0))
    (β := (l 1 - l 2) ^ 2 * (l 2 + 4 * l 1))
    (γ := -rho1 (l 2) (l 0) (l 1)) g2 (by positivity) (by positivity)
    (by rw [neg_sq]; exact rho1_sq_le z0 x0 y0)
  have key := final_comb (T := ((l 1 - l 0) ^ 2 * (l 0 + 4 * l 1)) * tau P B 0 1 1
      + ((l 2 - l 0) ^ 2 * (l 0 + 4 * l 2)) * tau P B 0 2 2
      + ((l 0 - l 1) ^ 2 * (l 1 + 4 * l 0)) * tau P B 0 0 1
      + ((l 2 - l 1) ^ 2 * (l 1 + 4 * l 2)) * tau P B 1 2 2
      + ((l 0 - l 2) ^ 2 * (l 2 + 4 * l 0)) * tau P B 0 0 2
      + ((l 1 - l 2) ^ 2 * (l 2 + 4 * l 1)) * tau P B 1 1 2)
    (w := tau P B 0 1 2) (r := rho (l 0) (l 1) (l 2)) (s := S3 (l 0) (l 1) (l 2))
    (by unfold rho; linarith) (by unfold rho; linarith) (S3_nonneg x0 y0 z0) (S3_le_rho x0 y0 z0)
  unfold S3 at key
  linarith

open scoped MatrixOrder in
/-- `E_{3,3}` for `A = ∑ l i • P i` (three complementary orthogonal projections, `l i ≥ 0`)
and an arbitrary positive semidefinite `B`. -/
theorem E33_of_projections (P : Fin 3 → Matrix n n ℂ) (hP : ∀ i, (P i)ᴴ = P i)
    (hPP : ∀ i j, P i * P j = if i = j then P i else 0) (hsum : ∑ i, P i = 1)
    (l : Fin 3 → ℝ) (hl : ∀ i, 0 ≤ l i) (A B : Matrix n n ℂ) (hA : A = ∑ i, (l i : ℂ) • P i)
    (hB : B.PosSemidef) :
    3 * (trace ((A * B) ^ 3)).re ≤
      (trace (A ^ 3 * B ^ 3)).re + 2 * (trace (A ^ 2 * B * A * B ^ 2)).re := by
  obtain ⟨X, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
  subst hA
  exact E33_core P hP hPP hsum l hl Xᴴ _
    (by rw [conjTranspose_conjTranspose, star_eq_conjTranspose])

omit [Fintype n] in
theorem diag_sum3 (d : Fin 3 → n → ℂ) :
    ∑ k, diagonal (d k) = diagonal (fun i => ∑ k, d k i) := by
  ext i j
  rw [Matrix.sum_apply]
  by_cases h : i = j <;> simp [h]

/-- Projections onto the eigenvalue classes of a unitary diagonalisation. -/
theorem projections_of_diag (U : Matrix n n ℂ) (hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1)
    (c : n → Fin 3) :
    let P : Fin 3 → Matrix n n ℂ :=
      fun k => U * diagonal (fun i => if c i = k then (1 : ℂ) else 0) * Uᴴ
    (∀ k, (P k)ᴴ = P k) ∧ (∀ i j, P i * P j = if i = j then P i else 0) ∧ ∑ k, P k = 1 ∧
      ∀ v : Fin 3 → ℝ, U * diagonal (fun i => ((v (c i) : ℝ) : ℂ)) * Uᴴ = ∑ k, (v k : ℂ) • P k := by
  intro P
  have hd : ∀ k : Fin 3, (diagonal (fun i => if c i = k then (1 : ℂ) else 0))ᴴ =
      diagonal (fun i => if c i = k then (1 : ℂ) else 0) := by
    intro k
    rw [diagonal_conjTranspose]
    congr 1
    funext i
    simp only [Pi.star_apply]
    split_ifs <;> simp
  refine ⟨fun k => ?_, fun i j => ?_, ?_, fun v => ?_⟩
  · simp only [P, conjTranspose_mul, conjTranspose_conjTranspose, hd, Matrix.mul_assoc]
  · have hD : ∀ a b : Fin 3,
        diagonal (fun i => if c i = a then (1 : ℂ) else 0) *
          diagonal (fun i => if c i = b then (1 : ℂ) else 0) =
        if a = b then diagonal (fun i => if c i = a then (1 : ℂ) else 0) else 0 := by
      intro a b
      rw [diagonal_mul_diagonal]
      split_ifs with hab
      · subst hab; congr 1; ext i; split_ifs <;> simp
      · rw [← diagonal_zero]; congr 1; ext i
        split_ifs with h1 h2 <;> simp_all
    have : P i * P j = U * (diagonal (fun t => if c t = i then (1 : ℂ) else 0) *
        (Uᴴ * U) * diagonal (fun t => if c t = j then (1 : ℂ) else 0)) * Uᴴ := by
      simp only [P, Matrix.mul_assoc]
    rw [this, hU1, Matrix.mul_one, hD]
    split_ifs <;> simp [P]
  · have : ∑ k, P k = U * (∑ k, diagonal (fun i => if c i = k then (1 : ℂ) else 0)) * Uᴴ := by
      simp only [P, Matrix.mul_sum, Matrix.sum_mul]
    rw [this, diag_sum3]
    have h1 : (fun i => ∑ k : Fin 3, if c i = k then (1 : ℂ) else 0) = fun _ => 1 := by
      ext i; simp
    rw [h1, diagonal_one, Matrix.mul_one, hU2]
  · have hk : ∀ k, (v k : ℂ) • P k =
        U * diagonal (fun i => (v k : ℂ) * if c i = k then (1 : ℂ) else 0) * Uᴴ := by
      intro k
      rw [show (fun i => (v k : ℂ) * if c i = k then (1 : ℂ) else 0) =
          (v k : ℂ) • (fun i => if c i = k then (1 : ℂ) else 0) from rfl,
        diagonal_smul, Matrix.mul_smul, Matrix.smul_mul]
    simp only [hk]
    rw [← Finset.sum_mul, ← Finset.mul_sum, diag_sum3]
    congr 2
    funext i
    simp [mul_ite]

/-- **Refined BMV intermediate inequality `E_{3,3}` for spectra with at most three values.**
If `A` and `B` are positive semidefinite complex matrices of any size and `A` has at most three
distinct eigenvalues, then `tr A³B³ + 2 Re tr A²BAB² ≥ 3 tr (AB)³`. -/
theorem E33_of_three_eigenvalues (A B : Matrix n n ℂ) (hA : A.PosSemidef) (hB : B.PosSemidef)
    (h3 : (Finset.univ.image hA.isHermitian.eigenvalues).card ≤ 3) :
    3 * (trace ((A * B) ^ 3)).re ≤
      (trace (A ^ 3 * B ^ 3)).re + 2 * (trace (A ^ 2 * B * A * B ^ 2)).re := by
  set eig := hA.isHermitian.eigenvalues with heig
  set s := Finset.univ.image eig with hs
  let e := s.equivFin
  have mem : ∀ i, eig i ∈ s := fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)
  let c : n → Fin 3 := fun i => Fin.castLE h3 (e ⟨eig i, mem i⟩)
  let v : Fin 3 → ℝ := fun k => if h : k.val < s.card then (e.symm ⟨k.val, h⟩ : ℝ) else 0
  have hv : ∀ i, v (c i) = eig i := by
    intro i
    have hlt : (c i).val < s.card := (e ⟨eig i, mem i⟩).isLt
    simp only [v, hlt, dite_true]
    have : (⟨(c i).val, hlt⟩ : Fin s.card) = e ⟨eig i, mem i⟩ := Fin.ext rfl
    rw [this, Equiv.symm_apply_apply]
  have hv0 : ∀ k, 0 ≤ v k := by
    intro k
    simp only [v]
    split_ifs with h
    · obtain ⟨j, -, hj⟩ := Finset.mem_image.mp (e.symm ⟨k.val, h⟩).2
      rw [← hj]
      exact hA.eigenvalues_nonneg j
    · exact le_rfl
  let U : Matrix n n ℂ := (hA.isHermitian.eigenvectorUnitary : Matrix n n ℂ)
  have hU1 : Uᴴ * U = 1 := by
    simp [U, ← star_eq_conjTranspose]
  have hU2 : U * Uᴴ = 1 := by
    simp [U, ← star_eq_conjTranspose]
  obtain ⟨hP, hPP, hsum, hcomb⟩ := projections_of_diag U hU1 hU2 c
  have hdiag : (RCLike.ofReal ∘ eig : n → ℂ) = fun i => ((v (c i) : ℝ) : ℂ) := by
    funext i; simp [hv]
  refine E33_of_projections _ hP hPP hsum v hv0 A B ?_ hB
  rw [← hcomb v, ← hdiag]
  have hspec := hA.isHermitian.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] at hspec
  exact hspec

/-- The `E_{3,3}` expression is symmetric under exchanging the two Hermitian matrices. -/
theorem E33_terms_swap (A B : Matrix n n ℂ) (hAh : Aᴴ = A) (hBh : Bᴴ = B) :
    trace ((B * A) ^ 3) = trace ((A * B) ^ 3) ∧ trace (B ^ 3 * A ^ 3) = trace (A ^ 3 * B ^ 3) ∧
      (trace (B ^ 2 * A * B * A ^ 2)).re = (trace (A ^ 2 * B * A * B ^ 2)).re := by
  refine ⟨?_, trace_mul_comm _ _, ?_⟩
  · simp only [pow_succ, pow_zero, Matrix.one_mul]
    rw [show B * A * (B * A) * (B * A) = B * (A * B * (A * B) * A) by
      simp only [Matrix.mul_assoc]]
    rw [trace_mul_comm]
    simp only [Matrix.mul_assoc]
  · have h1 : trace (B ^ 2 * A * B * A ^ 2) = trace (A ^ 2 * (B ^ 2 * A * B)) := by
      rw [trace_mul_comm]
    have h2 : trace (A ^ 2 * B * A * B ^ 2) = trace ((A ^ 2 * (B ^ 2 * A * B))ᴴ) := by
      simp only [conjTranspose_mul, conjTranspose_pow, hAh, hBh]
      rw [trace_mul_comm (B * (A * B ^ 2)) (A ^ 2)]
      simp only [Matrix.mul_assoc]
    rw [h1, h2, trace_conjTranspose]
    simp

/-- **`E_{3,3}` when `B` has at most three distinct eigenvalues** (and `A` is arbitrary
positive semidefinite), by the `A ↔ B` symmetry of the inequality. -/
theorem E33_of_three_eigenvalues_right (A B : Matrix n n ℂ) (hA : A.PosSemidef)
    (hB : B.PosSemidef) (h3 : (Finset.univ.image hB.isHermitian.eigenvalues).card ≤ 3) :
    3 * (trace ((A * B) ^ 3)).re ≤
      (trace (A ^ 3 * B ^ 3)).re + 2 * (trace (A ^ 2 * B * A * B ^ 2)).re := by
  have h := E33_of_three_eigenvalues B A hB hA h3
  obtain ⟨e1, e2, e3⟩ := E33_terms_swap A B hA.isHermitian hB.isHermitian
  rw [e1, e2, e3] at h
  exact h

end TruthMines.RefinedBMV
