import TruthMines.GromovFillingAreaConjecture.ReflectionAndPluckerGramGap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Universal Finite-`n` Position-Independent Diagonal-SDP Fourier Barrier

Proves the **exact finite-`n` position-independent diagonal-SDP optimum** `posIndepSdpBarrierSeq n`
for every pair count `n ≥ 2` across all real skew-symmetric matrices `W ∈ 𝔰𝔬(n)` and all
diagonal-SDP witnesses `D` (`D + i W ⪰ 0`), together with the strict all-`n` upper bound
`posIndepSdpBarrierSeq n < (16 / π³) * oddReciprocalCubePartialSum (n / 2) < 5429 / 10000`
(whose external continuum limit as `n → ∞` corresponds to Chen-Li-Zhong's constant
`14 ζ(3) / π³ ≈ 0.5427545`, i.e. area multiplier `14 ζ(3) / π ≈ 5.35677`, `arXiv:2609.08251`).

## Main pure-kernel results

1. **Telescoping Closed Form of Odd-Mode Fourier Weights** (`oddModeFourierWeight_closed_form`,
   `oddModeFourierWeight_pos`):
   `∑_{t = 0}^{n - 1} t (n - t) sin(π (2 r + 1) t / n) = cos(π (2 r + 1) / (2 n)) / (2 sin³(π (2 r + 1) / (2 n))) > 0`.
2. **Exact Finite Odd-Fourier Reconstruction of the Boundary Parallelogram Kernel**
   (`lagWeight_oddFourier_expansion`): for every `n ≥ 2` and every `s ∈ {-(n - 1), ..., n - 1}`,
   `lagWeight n s = (2 / n) ∑_{r < n / 2} oddModeFourierWeight n r * sin(π (2 r + 1) s / n)`.
3. **All-`n` Position-Independent Diagonal-SDP Universal Ceiling & Exact Attainment**
   (`posIndepAction_le_barrier_mul_trace_half`, `antipodalSignSpectrumDiagDominant`,
   `antipodalSignSpectrumAttainsBarrier`):
   for every `n ≥ 2`, every skew-symmetric `W : Fin n → Fin n → ℝ`, and every `D : Fin n → ℝ`
   satisfying `IsHermitianDiagDominant D W`,
   `|posIndepBoundaryAction W| ≤ posIndepSdpBarrierSeq n * ((∑ i, D i) / 2)`,
   with exact equality attained by `antipodalSignSpectrumMatrix n` and `D = 1`.
4. **Strict Universal Upper Bound Below `14 ζ(3) / π³ < 5429 / 10000`**
   (`cotCube_lt_inv_cube_on_acute`, `posIndepSdpBarrier_lt_sixteen_div_pi_cube_mul_partialSum`,
   `oddReciprocalCubePartialSum_le_rationalCeiling`, `posIndepSdpBarrier_lt_universalCeiling`):
   for every `n ≥ 2`,
   `posIndepSdpBarrierSeq n < (16 / π³) * oddReciprocalCubePartialSum (n / 2) < 5429 / 10000`.
-/

set_option autoImplicit false

namespace TruthMines.GromovFillingAreaConjecture

open scoped BigOperators

noncomputable section

/-- Signed boundary-parallelogram lag kernel `s (n - |s|)` for `s = k - j`. -/
def lagWeight (n : ℕ) (s : ℤ) : ℝ :=
  (s : ℝ) * ((n : ℝ) - |(s : ℝ)|)

/-- Normalized position-independent (`1`-bin) boundary action (coefficient of `π²` against
half-trace budget `(∑ i, D i) / 2`): `(1 / n²) ∑_{j, k} lagWeight n (k - j) W_{jk}`. -/
def posIndepBoundaryAction {n : ℕ} (W : Fin n → Fin n → ℝ) : ℝ :=
  (1 / (n : ℝ) ^ 2) *
    ∑ j : Fin n, ∑ k : Fin n, lagWeight n ((k.val : ℤ) - (j.val : ℤ)) * W j k

/-- Odd-mode discrete Fourier weight
`∑_{t = 0}^{n - 1} t (n - t) sin(π (2 r + 1) t / n)`. -/
def oddModeFourierWeight (n r : ℕ) : ℝ :=
  ∑ t ∈ Finset.range n,
    (t : ℝ) * ((n : ℝ) - (t : ℝ)) *
      Real.sin (Real.pi * ((2 * r + 1 : ℕ) : ℝ) * (t : ℝ) / (n : ℝ))

/-- Exact position-independent diagonal-SDP ceiling sequence `Φ_SDP(n)`. -/
def posIndepSdpBarrierSeq (n : ℕ) : ℝ :=
  (4 / (n : ℝ) ^ 3) * ∑ r ∈ Finset.range (n / 2), oddModeFourierWeight n r

/-- Partial sum `∑_{r = 0}^{R - 1} 1 / (2 r + 1)³` whose limit is `(7 / 8) ζ(3)`. -/
def oddReciprocalCubePartialSum (R : ℕ) : ℝ :=
  ∑ r ∈ Finset.range R, (1 : ℝ) / ((2 * r + 1 : ℕ) : ℝ) ^ 3

/-- The antipodal sign-spectrum skew-circulant matrix attaining `posIndepSdpBarrierSeq n`. -/
def antipodalSignSpectrumMatrix (n : ℕ) (j k : Fin n) : ℝ :=
  (2 / (n : ℝ)) *
    ∑ r ∈ Finset.range (n / 2),
      Real.sin
        (Real.pi * ((2 * r + 1 : ℕ) : ℝ) * (((k.val : ℤ) - (j.val : ℤ) : ℤ) : ℝ) / (n : ℝ))

theorem lagWeight_zero (n : ℕ) : lagWeight n 0 = 0 := by
  unfold lagWeight
  simp

theorem lagWeight_neg (n : ℕ) (s : ℤ) : lagWeight n (-s) = -lagWeight n s := by
  unfold lagWeight
  push_cast
  rw [abs_neg]
  ring

private lemma local_sum_range_sub (f : ℕ → ℝ) :
    ∀ m : ℕ, (∑ t ∈ Finset.range m, (f (t + 1) - f t)) = f m - f 0
  | 0 => by simp
  | m + 1 => by
      rw [Finset.sum_range_succ, local_sum_range_sub f m]
      ring

private lemma odd_mul_pi_cos (r : ℕ) :
    Real.cos (((2 * r + 1 : ℕ) : ℝ) * Real.pi) = -1 := by
  have hcast : (((2 * r + 1 : ℕ) : ℝ) * Real.pi) = Real.pi + (r : ℕ) * (2 * Real.pi) := by
    push_cast
    ring
  rw [hcast, Real.cos_add_nat_mul_two_pi, Real.cos_pi]

private lemma odd_mul_pi_sin (r : ℕ) :
    Real.sin (((2 * r + 1 : ℕ) : ℝ) * Real.pi) = 0 := by
  have hcast : (((2 * r + 1 : ℕ) : ℝ) * Real.pi) = Real.pi + (r : ℕ) * (2 * Real.pi) := by
    push_cast
    ring
  rw [hcast, Real.sin_add_nat_mul_two_pi, Real.sin_pi]

/-- Exact closed-form evaluation of `oddModeFourierWeight n r` by polynomial-trigonometric
telescoping for every `n ≥ 2` and `r < n / 2`. -/
theorem oddModeFourierWeight_closed_form {n r : ℕ} (hn : 2 ≤ n) (hr : r < n / 2) :
    oddModeFourierWeight n r =
      Real.cos (Real.pi * ((2 * r + 1 : ℕ) : ℝ) / (2 * (n : ℝ))) /
        (2 * Real.sin (Real.pi * ((2 * r + 1 : ℕ) : ℝ) / (2 * (n : ℝ))) ^ 3) := by
  let a : ℝ := Real.pi * ((2 * r + 1 : ℕ) : ℝ) / (2 * (n : ℝ))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := by omega
    exact_mod_cast this
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  have hodd_lt : 2 * r + 1 < n := by omega
  have ha_pos : 0 < a := by
    dsimp [a]
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  have ha_lt_half : a < Real.pi / 2 := by
    dsimp [a]
    have hlt_real : ((2 * r + 1 : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast hodd_lt
    have hpi : 0 < Real.pi := Real.pi_pos
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hsa_pos : 0 < Real.sin a :=
    Real.sin_pos_of_pos_of_lt_pi ha_pos (lt_trans ha_lt_half (by linarith [Real.pi_pos]))
  let F : ℕ → ℝ := fun t =>
    (Real.sin a ^ 2 * ((t : ℝ) ^ 2 - ((n : ℝ) + 1) * (t : ℝ) + ((n : ℝ) + 1) / 2) - 1 / 2) *
      Real.cos (2 * a * (t : ℝ) - a) +
    (Real.sin a * Real.cos a * (((n : ℝ) + 1) / 2 - (t : ℝ))) *
      Real.sin (2 * a * (t : ℝ) - a)
  have hstep :
      ∀ t : ℕ,
        F (t + 1) - F t =
          2 * Real.sin a ^ 3 *
            ((t : ℝ) * ((n : ℝ) - (t : ℝ)) *
              Real.sin (Real.pi * ((2 * r + 1 : ℕ) : ℝ) * (t : ℝ) / (n : ℝ))) := by
    intro t
    have hang_eq :
        Real.pi * ((2 * r + 1 : ℕ) : ℝ) * (t : ℝ) / (n : ℝ) = 2 * a * (t : ℝ) := by
      dsimp [a]
      field_simp [hn_ne]
    rw [hang_eq]
    have hnext : 2 * a * ((t + 1 : ℕ) : ℝ) - a = (2 * a * (t : ℝ)) + a := by
      push_cast
      ring
    dsimp [F]
    rw [hnext, Real.cos_add (2 * a * (t : ℝ)) a, Real.cos_sub (2 * a * (t : ℝ)) a,
        Real.sin_add (2 * a * (t : ℝ)) a, Real.sin_sub (2 * a * (t : ℝ)) a]
    push_cast
    have hsc : Real.cos a ^ 2 = 1 - Real.sin a ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq a]
    linear_combination
      ((-1 : ℝ) * Real.sin a * Real.sin (2 * a * (t : ℝ))) * hsc
  have hsum := local_sum_range_sub F n
  simp_rw [hstep] at hsum
  rw [← Finset.mul_sum] at hsum
  have hF0 : F 0 = -(1 / 2 : ℝ) * Real.cos a := by
    dsimp [F]
    simp [Real.cos_neg, Real.sin_neg]
    ring
  have hFn : F n = (1 / 2 : ℝ) * Real.cos a := by
    dsimp [F]
    have h2an : 2 * a * (n : ℝ) = ((2 * r + 1 : ℕ) : ℝ) * Real.pi := by
      dsimp [a]
      field_simp [hn_ne]
    rw [h2an, Real.cos_sub, Real.sin_sub, odd_mul_pi_cos r, odd_mul_pi_sin r]
    ring
  rw [hF0, hFn] at hsum
  have hgoal : 2 * Real.sin a ^ 3 * oddModeFourierWeight n r = Real.cos a := by
    unfold oddModeFourierWeight
    linarith
  have hden_ne : 2 * Real.sin a ^ 3 ≠ 0 := by positivity
  exact eq_div_of_mul_eq hden_ne (by linarith)

/-- Strict positivity of every active odd-mode Fourier weight (`r < n / 2`). -/
theorem oddModeFourierWeight_pos {n r : ℕ} (hn : 2 ≤ n) (hr : r < n / 2) :
    0 < oddModeFourierWeight n r := by
  rw [oddModeFourierWeight_closed_form hn hr]
  let a : ℝ := Real.pi * ((2 * r + 1 : ℕ) : ℝ) / (2 * (n : ℝ))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := by omega
    exact_mod_cast this
  have hodd_lt : 2 * r + 1 < n := by omega
  have ha_pos : 0 < a := by
    dsimp [a]
    have hpi := Real.pi_pos
    positivity
  have ha_lt_half : a < Real.pi / 2 := by
    dsimp [a]
    have hlt_real : ((2 * r + 1 : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast hodd_lt
    have hpi := Real.pi_pos
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hsa : 0 < Real.sin a :=
    Real.sin_pos_of_pos_of_lt_pi ha_pos (lt_trans ha_lt_half (by linarith [Real.pi_pos]))
  have hca : 0 < Real.cos a :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], ha_lt_half⟩
  change 0 < Real.cos a / (2 * Real.sin a ^ 3)
  positivity

private lemma sin_pi_mul_div_ne_zero {n : ℕ} (hn : 2 ≤ n) {u : ℤ}
    (hlo : -(2 * (n : ℤ) - 2) ≤ u) (hhi : u ≤ 2 * (n : ℤ) - 2)
    (hu0 : u ≠ 0) (hun : u ≠ (n : ℤ)) (hunn : u ≠ -(n : ℤ)) :
    Real.sin (Real.pi * (u : ℝ) / (n : ℝ)) ≠ 0 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := by omega
    exact_mod_cast this
  have hpi := Real.pi_pos
  suffices hpos_abs : ∀ v : ℕ, 1 ≤ v → v ≤ 2 * n - 2 → v ≠ n →
      Real.sin (Real.pi * (v : ℝ) / (n : ℝ)) ≠ 0 by
    rcases lt_trichotomy u 0 with hneg | rfl | hpos
    · let v : ℕ := (-u).toNat
      have hv_eq : (v : ℤ) = -u := Int.toNat_of_nonneg (by omega)
      have hv1 : 1 ≤ v := by omega
      have hv2 : v ≤ 2 * n - 2 := by omega
      have hvn : v ≠ n := by omega
      have hcast : (u : ℝ) = -(v : ℝ) := by
        have : u = -(v : ℤ) := by omega
        exact_mod_cast this
      rw [hcast]
      have harg : Real.pi * -(v : ℝ) / (n : ℝ) = -(Real.pi * (v : ℝ) / (n : ℝ)) := by ring
      rw [harg, Real.sin_neg, neg_ne_zero]
      exact hpos_abs v hv1 hv2 hvn
    · exact absurd rfl hu0
    · let v : ℕ := u.toNat
      have hv_eq : (v : ℤ) = u := Int.toNat_of_nonneg (by omega)
      have hv1 : 1 ≤ v := by omega
      have hv2 : v ≤ 2 * n - 2 := by omega
      have hvn : v ≠ n := by omega
      have hcast : (u : ℝ) = (v : ℝ) := by
        have : u = (v : ℤ) := by omega
        exact_mod_cast this
      rw [hcast]
      exact hpos_abs v hv1 hv2 hvn
  intro v hv1 hv2 hvn
  rcases lt_trichotomy v n with hlt | rfl | hgt
  · have ha0 : 0 < Real.pi * (v : ℝ) / (n : ℝ) := by
      have : (0 : ℝ) < (v : ℝ) := by exact_mod_cast (by omega : 0 < v)
      positivity
    have hapi : Real.pi * (v : ℝ) / (n : ℝ) < Real.pi := by
      have hv_lt : (v : ℝ) < (n : ℝ) := by exact_mod_cast hlt
      rw [div_lt_iff₀ hn_pos]
      nlinarith
    exact ne_of_gt (Real.sin_pos_of_pos_of_lt_pi ha0 hapi)
  · exact absurd rfl hvn
  · let w : ℕ := v - n
    have hw1 : 1 ≤ w := by omega
    have hw_lt : w < n := by omega
    have hv_eq : (v : ℝ) = (w : ℝ) + (n : ℝ) := by
      have : v = w + n := by omega
      exact_mod_cast this
    have harg : Real.pi * (v : ℝ) / (n : ℝ) = Real.pi * (w : ℝ) / (n : ℝ) + Real.pi := by
      rw [hv_eq]
      field_simp [ne_of_gt hn_pos]
    rw [harg, Real.sin_add_pi, neg_ne_zero]
    have ha0 : 0 < Real.pi * (w : ℝ) / (n : ℝ) := by
      have : (0 : ℝ) < (w : ℝ) := by exact_mod_cast (by omega : 0 < w)
      positivity
    have hapi : Real.pi * (w : ℝ) / (n : ℝ) < Real.pi := by
      have hw_r : (w : ℝ) < (n : ℝ) := by exact_mod_cast hw_lt
      rw [div_lt_iff₀ hn_pos]
      nlinarith
    exact ne_of_gt (Real.sin_pos_of_pos_of_lt_pi ha0 hapi)

private lemma sum_odd_cos_div_n {n : ℕ} (hn : 2 ≤ n) (u : ℤ)
    (hlo : -(2 * (n : ℤ) - 2) ≤ u) (hhi : u ≤ 2 * (n : ℤ) - 2) :
    (∑ r ∈ Finset.range n,
      Real.cos (Real.pi * ((2 * r + 1 : ℕ) : ℝ) * (u : ℝ) / (n : ℝ))) =
    if u = 0 then (n : ℝ)
    else if u = (n : ℤ) ∨ u = -(n : ℤ) then -(n : ℝ)
    else 0 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := by omega
    exact_mod_cast this
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  by_cases hu0 : u = 0
  · subst hu0
    simp
  · simp only [hu0, ↓reduceIte]
    by_cases hun : u = (n : ℤ) ∨ u = -(n : ℤ)
    · simp only [hun, ↓reduceIte]
      rcases hun with rfl | rfl
      · have hterm :
            ∀ r : ℕ,
              Real.cos (Real.pi * ((2 * r + 1 : ℕ) : ℝ) * ((n : ℤ) : ℝ) / (n : ℝ)) = -1 := by
          intro r
          have harg :
              Real.pi * ((2 * r + 1 : ℕ) : ℝ) * ((n : ℤ) : ℝ) / (n : ℝ) =
                ((2 * r + 1 : ℕ) : ℝ) * Real.pi := by
            push_cast
            field_simp [hn_ne]
          rw [harg, odd_mul_pi_cos r]
        simp_rw [hterm]
        simp
      · have hterm :
            ∀ r : ℕ,
              Real.cos (Real.pi * ((2 * r + 1 : ℕ) : ℝ) * ((-(n : ℤ) : ℤ) : ℝ) / (n : ℝ)) = -1 := by
          intro r
          have harg :
              Real.pi * ((2 * r + 1 : ℕ) : ℝ) * ((-(n : ℤ) : ℤ) : ℝ) / (n : ℝ) =
                -(((2 * r + 1 : ℕ) : ℝ) * Real.pi) := by
            push_cast
            field_simp [hn_ne]
          rw [harg, Real.cos_neg, odd_mul_pi_cos r]
        simp_rw [hterm]
        simp
    · simp only [hun, ↓reduceIte]
      have hun1 : u ≠ (n : ℤ) := fun h => hun (Or.inl h)
      have hun2 : u ≠ -(n : ℤ) := fun h => hun (Or.inr h)
      let β : ℝ := Real.pi * (u : ℝ) / (n : ℝ)
      have hsin_ne : Real.sin β ≠ 0 := sin_pi_mul_div_ne_zero hn hlo hhi hu0 hun1 hun2
      let G : ℕ → ℝ := fun r => Real.sin (2 * (r : ℝ) * β)
      have htele :
          ∀ r : ℕ,
            2 * Real.sin β *
                Real.cos (Real.pi * ((2 * r + 1 : ℕ) : ℝ) * (u : ℝ) / (n : ℝ)) =
              G (r + 1) - G r := by
        intro r
        have harg :
            Real.pi * ((2 * r + 1 : ℕ) : ℝ) * (u : ℝ) / (n : ℝ) =
              (2 * (r : ℝ) * β + β) := by
          dsimp [β]
          push_cast
          ring
        rw [harg]
        dsimp [G]
        have hnext : 2 * ((r + 1 : ℕ) : ℝ) * β = (2 * (r : ℝ) * β + β) + β := by
          push_cast
          ring
        have hprev : 2 * (r : ℝ) * β = (2 * (r : ℝ) * β + β) - β := by ring
        rw [hnext, Real.sin_add (2 * (r : ℝ) * β + β) β]
        conv_rhs =>
          rhs
          rw [hprev, Real.sin_sub (2 * (r : ℝ) * β + β) β]
        ring
      have hsum := local_sum_range_sub G n
      simp_rw [← htele] at hsum
      rw [← Finset.mul_sum] at hsum
      have hG0 : G 0 = 0 := by simp [G]
      have hGn : G n = 0 := by
        dsimp [G, β]
        have harg : 2 * (n : ℝ) * (Real.pi * (u : ℝ) / (n : ℝ)) = ((2 * u : ℤ) : ℝ) * Real.pi := by
          push_cast
          field_simp [hn_ne]
        rw [harg, Real.sin_int_mul_pi (2 * u)]
      rw [hG0, hGn, sub_zero] at hsum
      have h2ne : 2 * Real.sin β ≠ 0 := mul_ne_zero two_ne_zero hsin_ne
      exact (mul_eq_zero.mp hsum).resolve_left h2ne

private lemma fold_half_range_eq {n : ℕ} (g : ℕ → ℝ)
    (hsym : ∀ r : ℕ, r < n → g (n - 1 - r) = g r)
    (hmid : n % 2 = 1 → g (n / 2) = 0) :
    2 * (∑ r ∈ Finset.range (n / 2), g r) = ∑ r ∈ Finset.range n, g r := by
  let q : ℕ := n / 2
  rcases Nat.mod_two_eq_zero_or_one n with heven | hodd
  · have hn_eq : n = q + q := by omega
    conv_rhs => rw [hn_eq, Finset.sum_range_add, ← Finset.sum_range_reflect (fun x => g (q + x)) q]
    have hmatch : (∑ x ∈ Finset.range q, g (q + (q - 1 - x))) = ∑ x ∈ Finset.range q, g x := by
      refine Finset.sum_congr rfl (fun x hx => ?_)
      rw [Finset.mem_range] at hx
      have hidx : q + (q - 1 - x) = n - 1 - x := by omega
      rw [hidx, hsym x (by omega)]
    rw [hmatch]
    dsimp [q]
    ring
  · have hn_eq : n = (q + 1) + q := by omega
    conv_rhs =>
      rw [hn_eq, Finset.sum_range_add, Finset.sum_range_succ,
          ← Finset.sum_range_reflect (fun x => g (q + 1 + x)) q]
    have hmid0 : g q = 0 := hmid hodd
    have hmatch :
        (∑ x ∈ Finset.range q, g (q + 1 + (q - 1 - x))) = ∑ x ∈ Finset.range q, g x := by
      refine Finset.sum_congr rfl (fun x hx => ?_)
      rw [Finset.mem_range] at hx
      have hidx : q + 1 + (q - 1 - x) = n - 1 - x := by omega
      rw [hidx, hsym x (by omega)]
    rw [hmid0, hmatch]
    dsimp [q]
    ring

private lemma fold_half_range_le {n : ℕ} (g : ℕ → ℝ)
    (hnn : ∀ r : ℕ, 0 ≤ g r)
    (hsym : ∀ r : ℕ, r < n → g (n - 1 - r) = g r) :
    2 * (∑ r ∈ Finset.range (n / 2), g r) ≤ ∑ r ∈ Finset.range n, g r := by
  let q : ℕ := n / 2
  rcases Nat.mod_two_eq_zero_or_one n with heven | hodd
  · have hn_eq : n = q + q := by omega
    conv_rhs => rw [hn_eq, Finset.sum_range_add, ← Finset.sum_range_reflect (fun x => g (q + x)) q]
    have hmatch : (∑ x ∈ Finset.range q, g (q + (q - 1 - x))) = ∑ x ∈ Finset.range q, g x := by
      refine Finset.sum_congr rfl (fun x hx => ?_)
      rw [Finset.mem_range] at hx
      have hidx : q + (q - 1 - x) = n - 1 - x := by omega
      rw [hidx, hsym x (by omega)]
    rw [hmatch]
    dsimp [q]
    linarith
  · have hn_eq : n = (q + 1) + q := by omega
    conv_rhs =>
      rw [hn_eq, Finset.sum_range_add, Finset.sum_range_succ,
          ← Finset.sum_range_reflect (fun x => g (q + 1 + x)) q]
    have hmatch :
        (∑ x ∈ Finset.range q, g (q + 1 + (q - 1 - x))) = ∑ x ∈ Finset.range q, g x := by
      refine Finset.sum_congr rfl (fun x hx => ?_)
      rw [Finset.mem_range] at hx
      have hidx : q + 1 + (q - 1 - x) = n - 1 - x := by omega
      rw [hidx, hsym x (by omega)]
    rw [hmatch]
    have hmid_nn : 0 ≤ g q := hnn q
    dsimp [q] at hmid_nn ⊢
    linarith

private lemma cos_two_mul_int_pi (z : ℤ) :
    Real.cos (((2 * z : ℤ) : ℝ) * Real.pi) = 1 := by
  rw [Real.cos_int_mul_pi (2 * z), zpow_mul]
  norm_num

private lemma sin_reflected_mode {n r : ℕ} (hn : 2 ≤ n) (hr : r < n) (z : ℤ) :
    Real.sin (Real.pi * ((2 * (n - 1 - r) + 1 : ℕ) : ℝ) * (z : ℝ) / (n : ℝ)) =
      -Real.sin (Real.pi * ((2 * r + 1 : ℕ) : ℝ) * (z : ℝ) / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := by omega
    exact_mod_cast this
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  have hidx : ((2 * (n - 1 - r) + 1 : ℕ) : ℝ) = 2 * (n : ℝ) - ((2 * r + 1 : ℕ) : ℝ) := by
    have hnat : (2 * (n - 1 - r) + 1) + (2 * r + 1) = 2 * n := by omega
    have hcast : (((2 * (n - 1 - r) + 1) + (2 * r + 1) : ℕ) : ℝ) = ((2 * n : ℕ) : ℝ) :=
      congrArg Nat.cast hnat
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hcast
    linarith
  have harg :
      Real.pi * ((2 * (n - 1 - r) + 1 : ℕ) : ℝ) * (z : ℝ) / (n : ℝ) =
        ((2 * z : ℤ) : ℝ) * Real.pi -
          Real.pi * ((2 * r + 1 : ℕ) : ℝ) * (z : ℝ) / (n : ℝ) := by
    rw [hidx]
    rw [Int.cast_mul, Int.cast_ofNat]
    field_simp [hn_ne]
  rw [harg, Real.sin_sub, Real.sin_int_mul_pi (2 * z), zero_mul, zero_sub, neg_inj,
      cos_two_mul_int_pi z, one_mul]

private lemma cos_reflected_mode {n r : ℕ} (hn : 2 ≤ n) (hr : r < n) (z : ℤ) :
    Real.cos (Real.pi * ((2 * (n - 1 - r) + 1 : ℕ) : ℝ) * (z : ℝ) / (n : ℝ)) =
      Real.cos (Real.pi * ((2 * r + 1 : ℕ) : ℝ) * (z : ℝ) / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := by omega
    exact_mod_cast this
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  have hidx : ((2 * (n - 1 - r) + 1 : ℕ) : ℝ) = 2 * (n : ℝ) - ((2 * r + 1 : ℕ) : ℝ) := by
    have hnat : (2 * (n - 1 - r) + 1) + (2 * r + 1) = 2 * n := by omega
    have hcast : (((2 * (n - 1 - r) + 1) + (2 * r + 1) : ℕ) : ℝ) = ((2 * n : ℕ) : ℝ) :=
      congrArg Nat.cast hnat
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hcast
    linarith
  have harg :
      Real.pi * ((2 * (n - 1 - r) + 1 : ℕ) : ℝ) * (z : ℝ) / (n : ℝ) =
        ((2 * z : ℤ) : ℝ) * Real.pi -
          Real.pi * ((2 * r + 1 : ℕ) : ℝ) * (z : ℝ) / (n : ℝ) := by
    rw [hidx]
    rw [Int.cast_mul, Int.cast_ofNat]
    field_simp [hn_ne]
  rw [harg, Real.cos_sub, Real.sin_int_mul_pi (2 * z), zero_mul, add_zero,
      cos_two_mul_int_pi z, one_mul]

private lemma sum_range_ite_int_eq {n : ℕ} (c : ℝ) (z : ℤ)
    (hz0 : 0 ≤ z) (hzn : z < (n : ℤ)) :
    (∑ t ∈ Finset.range n, if (t : ℤ) = z then c else 0) = c := by
  let m : ℕ := z.toNat
  have hm_eq : (m : ℤ) = z := Int.toNat_of_nonneg hz0
  have hm_lt : m < n := by omega
  have hiff : ∀ t : ℕ, ((t : ℤ) = z) ↔ (t = m) := by
    intro t
    rw [← hm_eq]
    exact Int.ofNat_inj
  simp_rw [hiff]
  simp [Finset.mem_range.mpr hm_lt]

/-- Exact finite odd-Fourier expansion of `lagWeight n s` for every `s ∈ {-(n - 1), ..., n - 1}`. -/
theorem lagWeight_oddFourier_expansion {n : ℕ} (hn : 2 ≤ n) {s : ℤ}
    (hslo : -((n : ℤ) - 1) ≤ s) (hshi : s ≤ (n : ℤ) - 1) :
    lagWeight n s =
      (2 / (n : ℝ)) *
        ∑ r ∈ Finset.range (n / 2),
          oddModeFourierWeight n r *
            Real.sin (Real.pi * ((2 * r + 1 : ℕ) : ℝ) * (s : ℝ) / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := by omega
    exact_mod_cast this
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  unfold oddModeFourierWeight
  have hfold :
      (2 / (n : ℝ)) *
        (∑ r ∈ Finset.range (n / 2),
          (∑ t ∈ Finset.range n,
            (t : ℝ) * ((n : ℝ) - (t : ℝ)) *
              Real.sin (Real.pi * ((2 * r + 1 : ℕ) : ℝ) * (t : ℝ) / (n : ℝ))) *
            Real.sin (Real.pi * ((2 * r + 1 : ℕ) : ℝ) * (s : ℝ) / (n : ℝ))) =
      (1 / (2 * (n : ℝ))) *
        ∑ t ∈ Finset.range n,
          (t : ℝ) * ((n : ℝ) - (t : ℝ)) *
            (∑ r ∈ Finset.range n,
              2 * Real.sin (Real.pi * ((2 * r + 1 : ℕ) : ℝ) * (t : ℝ) / (n : ℝ)) *
                Real.sin (Real.pi * ((2 * r + 1 : ℕ) : ℝ) * (s : ℝ) / (n : ℝ))) := by
    let g : ℕ → ℝ := fun r =>
      (∑ t ∈ Finset.range n,
        (t : ℝ) * ((n : ℝ) - (t : ℝ)) *
          Real.sin (Real.pi * ((2 * r + 1 : ℕ) : ℝ) * (t : ℝ) / (n : ℝ))) *
        Real.sin (Real.pi * ((2 * r + 1 : ℕ) : ℝ) * (s : ℝ) / (n : ℝ))
    have hgf := fold_half_range_eq g
      (fun r hr => by
        dsimp [g]
        have hs1 := sin_reflected_mode hn hr s
        have hs2 :
            (∑ t ∈ Finset.range n,
              (t : ℝ) * ((n : ℝ) - (t : ℝ)) *
                Real.sin (Real.pi * ((2 * (n - 1 - r) + 1 : ℕ) : ℝ) * (t : ℝ) / (n : ℝ))) =
            -(∑ t ∈ Finset.range n,
              (t : ℝ) * ((n : ℝ) - (t : ℝ)) *
                Real.sin (Real.pi * ((2 * r + 1 : ℕ) : ℝ) * (t : ℝ) / (n : ℝ))) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl (fun t _ => ?_)
          have ht := sin_reflected_mode hn hr (t : ℤ)
          rw [Int.cast_natCast] at ht
          rw [ht]
          ring
        rw [hs1, hs2]
        ring)
      (fun hodd => by
        dsimp [g]
        have h2q : 2 * (n / 2) + 1 = n := by omega
        rw [h2q]
        have harg : Real.pi * (n : ℝ) * (s : ℝ) / (n : ℝ) = (s : ℝ) * Real.pi := by
          field_simp [hn_ne]
        rw [harg, Real.sin_int_mul_pi s, mul_zero])
    have hlhs : (2 / (n : ℝ)) * (∑ r ∈ Finset.range (n / 2), g r) =
        (1 / (n : ℝ)) * ∑ r ∈ Finset.range n, g r := by
      rw [← hgf]
      ring
    change (2 / (n : ℝ)) * (∑ r ∈ Finset.range (n / 2), g r) = _
    rw [hlhs]
    have hcomm :
        (∑ r ∈ Finset.range n, g r) =
          (1 / 2 : ℝ) *
            ∑ t ∈ Finset.range n,
              (t : ℝ) * ((n : ℝ) - (t : ℝ)) *
                (∑ r ∈ Finset.range n,
                  2 * Real.sin (Real.pi * ((2 * r + 1 : ℕ) : ℝ) * (t : ℝ) / (n : ℝ)) *
                    Real.sin (Real.pi * ((2 * r + 1 : ℕ) : ℝ) * (s : ℝ) / (n : ℝ))) := by
      dsimp [g]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun r _ => by ring)
    rw [hcomm]
    ring
  rw [hfold]
  have hkernel :
      ∀ t ∈ Finset.range n,
        (t : ℝ) * ((n : ℝ) - (t : ℝ)) *
          (∑ r ∈ Finset.range n,
            2 * Real.sin (Real.pi * ((2 * r + 1 : ℕ) : ℝ) * (t : ℝ) / (n : ℝ)) *
              Real.sin (Real.pi * ((2 * r + 1 : ℕ) : ℝ) * (s : ℝ) / (n : ℝ))) =
        if s > 0 then
          (if (t : ℤ) = s then (n : ℝ) * lagWeight n s else 0) +
          (if (t : ℤ) = (n : ℤ) - s then (n : ℝ) * lagWeight n s else 0)
        else if s < 0 then
          (if (t : ℤ) = (n : ℤ) + s then (n : ℝ) * lagWeight n s else 0) +
          (if (t : ℤ) = -s then (n : ℝ) * lagWeight n s else 0)
        else 0 := by
    intro t ht
    rw [Finset.mem_range] at ht
    have hprod_to_cos :
        ∀ r : ℕ,
          2 * Real.sin (Real.pi * ((2 * r + 1 : ℕ) : ℝ) * (t : ℝ) / (n : ℝ)) *
              Real.sin (Real.pi * ((2 * r + 1 : ℕ) : ℝ) * (s : ℝ) / (n : ℝ)) =
            Real.cos (Real.pi * ((2 * r + 1 : ℕ) : ℝ) * ((s - (t : ℤ) : ℤ) : ℝ) / (n : ℝ)) -
              Real.cos (Real.pi * ((2 * r + 1 : ℕ) : ℝ) * ((s + (t : ℤ) : ℤ) : ℝ) / (n : ℝ)) := by
      intro r
      let A : ℝ := Real.pi * ((2 * r + 1 : ℕ) : ℝ) * (s : ℝ) / (n : ℝ)
      let B : ℝ := Real.pi * ((2 * r + 1 : ℕ) : ℝ) * (t : ℝ) / (n : ℝ)
      have hdiff_arg :
          Real.pi * ((2 * r + 1 : ℕ) : ℝ) * ((s - (t : ℤ) : ℤ) : ℝ) / (n : ℝ) = A - B := by
        dsimp [A, B]; push_cast; ring
      have hsum_arg :
          Real.pi * ((2 * r + 1 : ℕ) : ℝ) * ((s + (t : ℤ) : ℤ) : ℝ) / (n : ℝ) = A + B := by
        dsimp [A, B]; push_cast; ring
      rw [hdiff_arg, hsum_arg]
      change 2 * Real.sin B * Real.sin A = Real.cos (A - B) - Real.cos (A + B)
      rw [Real.cos_sub, Real.cos_add]
      ring
    by_cases ht0 : t = 0
    · subst ht0
      simp only [Nat.cast_zero, zero_mul]
      split_ifs <;> first | omega | norm_num
    · simp_rw [hprod_to_cos, Finset.sum_sub_distrib]
      rw [sum_odd_cos_div_n hn (s - (t : ℤ)) (by omega) (by omega),
          sum_odd_cos_div_n hn (s + (t : ℤ)) (by omega) (by omega)]
      unfold lagWeight
      by_cases hspos : s > 0
      · have hs_abs : |(s : ℝ)| = (s : ℝ) := abs_of_pos (by exact_mod_cast hspos)
        rw [hs_abs]
        split_ifs with h1 h2 h3 h4 h5 h6 <;>
          first
          | omega
          | (have hts : (t : ℝ) = (s : ℝ) := by
               have hz : (t : ℤ) = s := by omega
               exact_mod_cast hz
             rw [hts]; ring)
          | (have hts : (t : ℝ) = (n : ℝ) - (s : ℝ) := by
               have hz : (t : ℤ) = (n : ℤ) - s := by omega
               have hc : ((t : ℤ) : ℝ) = (((n : ℤ) - s : ℤ) : ℝ) := congrArg Int.cast hz
               push_cast at hc; exact hc
             rw [hts]; ring)
          | ring
      · by_cases hsneg : s < 0
        · have hs_abs : |(s : ℝ)| = -(s : ℝ) := abs_of_neg (by exact_mod_cast hsneg)
          rw [hs_abs]
          split_ifs with h1 h2 h3 h4 h5 h6 <;>
            first
            | omega
            | (have hts : (t : ℝ) = -(s : ℝ) := by
                 have hz : (t : ℤ) = -s := by omega
                 have hc : ((t : ℤ) : ℝ) = ((-s : ℤ) : ℝ) := congrArg Int.cast hz
                 push_cast at hc; exact hc
               rw [hts]; ring)
            | (have hts : (t : ℝ) = (n : ℝ) + (s : ℝ) := by
                 have hz : (t : ℤ) = (n : ℤ) + s := by omega
                 have hc : ((t : ℤ) : ℝ) = (((n : ℤ) + s : ℤ) : ℝ) := congrArg Int.cast hz
                 push_cast at hc; exact hc
               rw [hts]; ring)
            | ring
        · have hs0 : s = 0 := by omega
          subst hs0
          split_ifs <;> first | omega | ring
  rw [Finset.sum_congr rfl hkernel]
  by_cases hspos : s > 0
  · simp only [hspos, ↓reduceIte]
    rw [Finset.sum_add_distrib,
        sum_range_ite_int_eq _ s (by omega) (by omega),
        sum_range_ite_int_eq _ ((n : ℤ) - s) (by omega) (by omega)]
    field_simp [hn_ne]
    ring
  · simp only [hspos, ↓reduceIte]
    by_cases hsneg : s < 0
    · simp only [hsneg, ↓reduceIte]
      rw [Finset.sum_add_distrib,
          sum_range_ite_int_eq _ ((n : ℤ) + s) (by omega) (by omega),
          sum_range_ite_int_eq _ (-s) (by omega) (by omega)]
      field_simp [hn_ne]
      ring
    · simp only [hsneg, ↓reduceIte, Finset.sum_const_zero, mul_zero]
      have hs0 : s = 0 := by omega
      rw [hs0, lagWeight_zero]

/-- Exact odd-Fourier decomposition of `posIndepBoundaryAction W` into unit-circle bilinear tests
for every skew-symmetric matrix `W : Fin n → Fin n → ℝ`. -/
theorem posIndepAction_oddFourier_decomposition {n : ℕ} (hn : 2 ≤ n)
    {W : Fin n → Fin n → ℝ} (hW : IsSkewSymmetricMatrix W) :
    posIndepBoundaryAction W =
      (4 / (n : ℝ) ^ 3) *
        ∑ r ∈ Finset.range (n / 2),
          oddModeFourierWeight n r *
            bilinearPairing W
              (fun j => Real.cos (Real.pi * ((2 * r + 1 : ℕ) : ℝ) * (j.val : ℝ) / (n : ℝ)))
              (fun k => Real.sin (Real.pi * ((2 * r + 1 : ℕ) : ℝ) * (k.val : ℝ) / (n : ℝ))) := by
  unfold posIndepBoundaryAction
  have hexp :
      ∀ j k : Fin n,
        lagWeight n ((k.val : ℤ) - (j.val : ℤ)) * W j k =
          (2 / (n : ℝ)) *
            ∑ r ∈ Finset.range (n / 2),
              oddModeFourierWeight n r *
                (W j k *
                  Real.sin
                    (Real.pi * ((2 * r + 1 : ℕ) : ℝ) *
                      (((k.val : ℤ) - (j.val : ℤ) : ℤ) : ℝ) / (n : ℝ))) := by
    intro j k
    have hj := j.isLt
    have hk := k.isLt
    rw [lagWeight_oddFourier_expansion hn (by omega) (by omega), mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl (fun r _ => by ring)
  simp_rw [hexp, ← Finset.mul_sum]
  have hmode_bil :
      ∀ r : ℕ,
        (∑ j : Fin n, ∑ k : Fin n,
          W j k *
            Real.sin
              (Real.pi * ((2 * r + 1 : ℕ) : ℝ) *
                (((k.val : ℤ) - (j.val : ℤ) : ℤ) : ℝ) / (n : ℝ))) =
          2 *
            bilinearPairing W
              (fun j => Real.cos (Real.pi * ((2 * r + 1 : ℕ) : ℝ) * (j.val : ℝ) / (n : ℝ)))
              (fun k => Real.sin (Real.pi * ((2 * r + 1 : ℕ) : ℝ) * (k.val : ℝ) / (n : ℝ))) := by
    intro r
    let c : Fin n → ℝ := fun j =>
      Real.cos (Real.pi * ((2 * r + 1 : ℕ) : ℝ) * (j.val : ℝ) / (n : ℝ))
    let s : Fin n → ℝ := fun k =>
      Real.sin (Real.pi * ((2 * r + 1 : ℕ) : ℝ) * (k.val : ℝ) / (n : ℝ))
    have htrig :
        ∀ j k : Fin n,
          W j k *
            Real.sin
              (Real.pi * ((2 * r + 1 : ℕ) : ℝ) *
                (((k.val : ℤ) - (j.val : ℤ) : ℤ) : ℝ) / (n : ℝ)) =
            (c j * W j k * s k) - (s j * W j k * c k) := by
      intro j k
      have harg :
          Real.pi * ((2 * r + 1 : ℕ) : ℝ) * (((k.val : ℤ) - (j.val : ℤ) : ℤ) : ℝ) / (n : ℝ) =
            (Real.pi * ((2 * r + 1 : ℕ) : ℝ) * (k.val : ℝ) / (n : ℝ)) -
              (Real.pi * ((2 * r + 1 : ℕ) : ℝ) * (j.val : ℝ) / (n : ℝ)) := by
        push_cast
        ring
      rw [harg, Real.sin_sub]
      dsimp [c, s]
      ring
    simp_rw [htrig, Finset.sum_sub_distrib]
    have hswap :
        (∑ j : Fin n, ∑ k : Fin n, s j * W j k * c k) =
          -(∑ j : Fin n, ∑ k : Fin n, c j * W j k * s k) := by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [hW j k]
      ring
    rw [hswap]
    unfold bilinearPairing
    dsimp [c, s]
    ring
  have hpull :
      (∑ j : Fin n, ∑ k : Fin n, ∑ r ∈ Finset.range (n / 2),
        oddModeFourierWeight n r *
          (W j k *
            Real.sin
              (Real.pi * ((2 * r + 1 : ℕ) : ℝ) *
                (((k.val : ℤ) - (j.val : ℤ) : ℤ) : ℝ) / (n : ℝ)))) =
        ∑ r ∈ Finset.range (n / 2),
          oddModeFourierWeight n r *
            (∑ j : Fin n, ∑ k : Fin n,
              W j k *
                Real.sin
                  (Real.pi * ((2 * r + 1 : ℕ) : ℝ) *
                    (((k.val : ℤ) - (j.val : ℤ) : ℤ) : ℝ) / (n : ℝ))) := by
    have hinner_swap :
        ∀ j : Fin n,
          (∑ k : Fin n, ∑ r ∈ Finset.range (n / 2),
            oddModeFourierWeight n r *
              (W j k *
                Real.sin
                  (Real.pi * ((2 * r + 1 : ℕ) : ℝ) *
                    (((k.val : ℤ) - (j.val : ℤ) : ℤ) : ℝ) / (n : ℝ)))) =
          ∑ r ∈ Finset.range (n / 2), ∑ k : Fin n,
            oddModeFourierWeight n r *
              (W j k *
                Real.sin
                  (Real.pi * ((2 * r + 1 : ℕ) : ℝ) *
                    (((k.val : ℤ) - (j.val : ℤ) : ℤ) : ℝ) / (n : ℝ))) :=
      fun _ => Finset.sum_comm
    simp_rw [hinner_swap]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    simp_rw [← Finset.mul_sum]
  rw [hpull]
  simp_rw [hmode_bil]
  have hfactor :
      (∑ r ∈ Finset.range (n / 2),
        oddModeFourierWeight n r *
          (2 *
            bilinearPairing W
              (fun j => Real.cos (Real.pi * ((2 * r + 1 : ℕ) : ℝ) * (j.val : ℝ) / (n : ℝ)))
              (fun k => Real.sin (Real.pi * ((2 * r + 1 : ℕ) : ℝ) * (k.val : ℝ) / (n : ℝ))))) =
        2 *
          ∑ r ∈ Finset.range (n / 2),
            oddModeFourierWeight n r *
              bilinearPairing W
                (fun j => Real.cos (Real.pi * ((2 * r + 1 : ℕ) : ℝ) * (j.val : ℝ) / (n : ℝ)))
                (fun k => Real.sin (Real.pi * ((2 * r + 1 : ℕ) : ℝ) * (k.val : ℝ) / (n : ℝ))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun r _ => by ring)
  rw [hfactor]
  ring

/-- **All-`n` Position-Independent Diagonal-SDP Universal Barrier**:
for every `n ≥ 2`, every skew-symmetric matrix `W : Fin n → Fin n → ℝ`, and every diagonal
witness `D : Fin n → ℝ` satisfying `IsHermitianDiagDominant D W`,
`|posIndepBoundaryAction W| ≤ posIndepSdpBarrierSeq n * ((∑ i, D i) / 2)`. -/
theorem posIndepAction_le_barrier_mul_trace_half {n : ℕ} (hn : 2 ≤ n)
    {W : Fin n → Fin n → ℝ} (hW : IsSkewSymmetricMatrix W)
    {D : Fin n → ℝ} (hDW : IsHermitianDiagDominant D W) :
    |posIndepBoundaryAction W| ≤ posIndepSdpBarrierSeq n * ((∑ i : Fin n, D i) / 2) := by
  rw [posIndepAction_oddFourier_decomposition hn hW]
  have h4n_nn : 0 ≤ (4 / (n : ℝ) ^ 3) := by positivity
  rw [abs_mul, abs_of_nonneg h4n_nn]
  have htri :
      |∑ r ∈ Finset.range (n / 2),
        oddModeFourierWeight n r *
          bilinearPairing W
            (fun j => Real.cos (Real.pi * ((2 * r + 1 : ℕ) : ℝ) * (j.val : ℝ) / (n : ℝ)))
            (fun k => Real.sin (Real.pi * ((2 * r + 1 : ℕ) : ℝ) * (k.val : ℝ) / (n : ℝ)))| ≤
        ∑ r ∈ Finset.range (n / 2),
          oddModeFourierWeight n r * ((∑ i : Fin n, D i) / 2) := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine Finset.sum_le_sum (fun r hr => ?_)
    rw [Finset.mem_range] at hr
    have hw_pos : 0 ≤ oddModeFourierWeight n r := le_of_lt (oddModeFourierWeight_pos hn hr)
    rw [abs_mul, abs_of_nonneg hw_pos]
    refine mul_le_mul_of_nonneg_left ?_ hw_pos
    refine abs_bilinearPairing_le_trace_half hDW ?_
    intro i
    exact le_of_eq (Real.cos_sq_add_sin_sq _)
  rw [← Finset.sum_mul] at htri
  unfold posIndepSdpBarrierSeq
  calc
    (4 / (n : ℝ) ^ 3) *
        |∑ r ∈ Finset.range (n / 2),
          oddModeFourierWeight n r *
            bilinearPairing W
              (fun j => Real.cos (Real.pi * ((2 * r + 1 : ℕ) : ℝ) * (j.val : ℝ) / (n : ℝ)))
              (fun k => Real.sin (Real.pi * ((2 * r + 1 : ℕ) : ℝ) * (k.val : ℝ) / (n : ℝ)))|
        ≤ (4 / (n : ℝ) ^ 3) *
            ((∑ r ∈ Finset.range (n / 2), oddModeFourierWeight n r) *
              ((∑ i : Fin n, D i) / 2)) :=
          mul_le_mul_of_nonneg_left htri h4n_nn
    _ = ((4 / (n : ℝ) ^ 3) * ∑ r ∈ Finset.range (n / 2), oddModeFourierWeight n r) *
          ((∑ i : Fin n, D i) / 2) := by ring

theorem antipodalSignSpectrumIsSkewSymmetric (n : ℕ) :
    IsSkewSymmetricMatrix (antipodalSignSpectrumMatrix n) := by
  intro j k
  unfold antipodalSignSpectrumMatrix
  rw [← mul_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl (fun r _ => ?_)
  have harg :
      Real.pi * ((2 * r + 1 : ℕ) : ℝ) * (((j.val : ℤ) - (k.val : ℤ) : ℤ) : ℝ) / (n : ℝ) =
        -(Real.pi * ((2 * r + 1 : ℕ) : ℝ) * (((k.val : ℤ) - (j.val : ℤ) : ℤ) : ℝ) / (n : ℝ)) := by
    push_cast
    ring
  rw [harg, Real.sin_neg]

/-- Discrete odd-Fourier Parseval dominance: the unit diagonal `D_i = 1` satisfies
`IsHermitianDiagDominant (fun _ => 1) (antipodalSignSpectrumMatrix n)` for every `n ≥ 2`. -/
theorem antipodalSignSpectrumDiagDominant {n : ℕ} (hn : 2 ≤ n) :
    IsHermitianDiagDominant (fun _ => 1) (antipodalSignSpectrumMatrix n) := by
  intro x y
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := by omega
    exact_mod_cast this
  let θ : ℕ → Fin n → ℝ := fun r j =>
    Real.pi * ((2 * r + 1 : ℕ) : ℝ) * (j.val : ℝ) / (n : ℝ)
  let A : ℕ → ℝ := fun r => ∑ j : Fin n, x j * Real.cos (θ r j)
  let B : ℕ → ℝ := fun r => ∑ j : Fin n, x j * Real.sin (θ r j)
  let C : ℕ → ℝ := fun r => ∑ k : Fin n, y k * Real.cos (θ r k)
  let D : ℕ → ℝ := fun r => ∑ k : Fin n, y k * Real.sin (θ r k)
  have hbil_eq :
      2 * bilinearPairing (antipodalSignSpectrumMatrix n) x y =
        (4 / (n : ℝ)) * ∑ r ∈ Finset.range (n / 2), (A r * D r - B r * C r) := by
    unfold bilinearPairing antipodalSignSpectrumMatrix
    have hpt :
        ∀ j k : Fin n,
          x j *
            ((2 / (n : ℝ)) *
              ∑ r ∈ Finset.range (n / 2),
                Real.sin
                  (Real.pi * ((2 * r + 1 : ℕ) : ℝ) *
                    (((k.val : ℤ) - (j.val : ℤ) : ℤ) : ℝ) / (n : ℝ))) *
            y k =
          (2 / (n : ℝ)) *
            ∑ r ∈ Finset.range (n / 2),
              (x j * Real.cos (θ r j) * (y k * Real.sin (θ r k)) -
                x j * Real.sin (θ r j) * (y k * Real.cos (θ r k))) := by
      intro j k
      have harg :
          ∀ r : ℕ,
            Real.sin
              (Real.pi * ((2 * r + 1 : ℕ) : ℝ) *
                (((k.val : ℤ) - (j.val : ℤ) : ℤ) : ℝ) / (n : ℝ)) =
            Real.sin (θ r k) * Real.cos (θ r j) - Real.cos (θ r k) * Real.sin (θ r j) := by
        intro r
        have hd :
            Real.pi * ((2 * r + 1 : ℕ) : ℝ) * (((k.val : ℤ) - (j.val : ℤ) : ℤ) : ℝ) / (n : ℝ) =
              θ r k - θ r j := by
          dsimp [θ]; push_cast; ring
        rw [hd, Real.sin_sub]
      calc
        x j *
            ((2 / (n : ℝ)) *
              ∑ r ∈ Finset.range (n / 2),
                Real.sin
                  (Real.pi * ((2 * r + 1 : ℕ) : ℝ) *
                    (((k.val : ℤ) - (j.val : ℤ) : ℤ) : ℝ) / (n : ℝ))) *
            y k
            = (2 / (n : ℝ)) *
                (x j *
                  (∑ r ∈ Finset.range (n / 2),
                    Real.sin
                      (Real.pi * ((2 * r + 1 : ℕ) : ℝ) *
                        (((k.val : ℤ) - (j.val : ℤ) : ℤ) : ℝ) / (n : ℝ))) *
                  y k) := by ring
        _ = (2 / (n : ℝ)) *
              ∑ r ∈ Finset.range (n / 2),
                x j *
                  Real.sin
                    (Real.pi * ((2 * r + 1 : ℕ) : ℝ) *
                      (((k.val : ℤ) - (j.val : ℤ) : ℤ) : ℝ) / (n : ℝ)) *
                  y k := by
              congr 1
              rw [Finset.mul_sum, Finset.sum_mul]
        _ = (2 / (n : ℝ)) *
              ∑ r ∈ Finset.range (n / 2),
                (x j * Real.cos (θ r j) * (y k * Real.sin (θ r k)) -
                  x j * Real.sin (θ r j) * (y k * Real.cos (θ r k))) := by
              congr 1
              refine Finset.sum_congr rfl (fun r _ => ?_)
              rw [harg r]
              ring
    simp_rw [hpt, ← Finset.mul_sum]
    have hinner :
        ∀ j : Fin n,
          (∑ k : Fin n, ∑ r ∈ Finset.range (n / 2),
            (x j * Real.cos (θ r j) * (y k * Real.sin (θ r k)) -
              x j * Real.sin (θ r j) * (y k * Real.cos (θ r k)))) =
          ∑ r ∈ Finset.range (n / 2), ∑ k : Fin n,
            (x j * Real.cos (θ r j) * (y k * Real.sin (θ r k)) -
              x j * Real.sin (θ r j) * (y k * Real.cos (θ r k))) :=
      fun _ => Finset.sum_comm
    simp_rw [hinner]
    rw [Finset.sum_comm]
    have hfact :
        (∑ r ∈ Finset.range (n / 2), ∑ j : Fin n, ∑ k : Fin n,
          (x j * Real.cos (θ r j) * (y k * Real.sin (θ r k)) -
            x j * Real.sin (θ r j) * (y k * Real.cos (θ r k)))) =
        ∑ r ∈ Finset.range (n / 2), (A r * D r - B r * C r) := by
      refine Finset.sum_congr rfl (fun r _ => ?_)
      simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      rfl
    rw [hfact]
    ring
  rw [hbil_eq]
  have hparseval :
      ∀ v : Fin n → ℝ,
        2 * (∑ r ∈ Finset.range (n / 2),
          ((∑ j : Fin n, v j * Real.cos (θ r j)) ^ 2 +
            (∑ j : Fin n, v j * Real.sin (θ r j)) ^ 2)) ≤
        (n : ℝ) * ∑ j : Fin n, v j ^ 2 := by
    intro v
    let gv : ℕ → ℝ := fun r =>
      (∑ j : Fin n, v j * Real.cos (θ r j)) ^ 2 + (∑ j : Fin n, v j * Real.sin (θ r j)) ^ 2
    have hle := fold_half_range_le gv (fun _ => by positivity) (fun r hr => by
      dsimp [gv]
      have hc_eq :
          (∑ j : Fin n, v j * Real.cos (θ (n - 1 - r) j)) =
            ∑ j : Fin n, v j * Real.cos (θ r j) := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        have hj := cos_reflected_mode hn hr (j.val : ℤ)
        rw [Int.cast_natCast] at hj
        dsimp [θ]
        rw [hj]
      have hs_eq :
          (∑ j : Fin n, v j * Real.sin (θ (n - 1 - r) j)) =
            -(∑ j : Fin n, v j * Real.sin (θ r j)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        have hj := sin_reflected_mode hn hr (j.val : ℤ)
        rw [Int.cast_natCast] at hj
        dsimp [θ]
        rw [hj]
        ring
      rw [hc_eq, hs_eq]
      ring)
    have hfull : (∑ r ∈ Finset.range n, gv r) = (n : ℝ) * ∑ j : Fin n, v j ^ 2 := by
      have hexp_r :
          ∀ r : ℕ,
            gv r =
              ∑ j : Fin n, ∑ k : Fin n,
                v j * v k *
                  Real.cos
                    (Real.pi * ((2 * r + 1 : ℕ) : ℝ) *
                      (((j.val : ℤ) - (k.val : ℤ) : ℤ) : ℝ) / (n : ℝ)) := by
        intro r
        dsimp [gv]
        rw [sq, sq, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        have harg :
            Real.pi * ((2 * r + 1 : ℕ) : ℝ) * (((j.val : ℤ) - (k.val : ℤ) : ℤ) : ℝ) / (n : ℝ) =
              θ r j - θ r k := by
          dsimp [θ]; push_cast; ring
        rw [harg, Real.cos_sub]
        ring
      simp_rw [hexp_r]
      rw [Finset.sum_comm]
      calc
        (∑ j : Fin n, ∑ r ∈ Finset.range n, ∑ k : Fin n,
            v j * v k *
              Real.cos
                (Real.pi * ((2 * r + 1 : ℕ) : ℝ) *
                  (((j.val : ℤ) - (k.val : ℤ) : ℤ) : ℝ) / (n : ℝ)))
            = ∑ j : Fin n, ∑ k : Fin n,
                v j * v k *
                  (∑ r ∈ Finset.range n,
                    Real.cos
                      (Real.pi * ((2 * r + 1 : ℕ) : ℝ) *
                        (((j.val : ℤ) - (k.val : ℤ) : ℤ) : ℝ) / (n : ℝ))) := by
              refine Finset.sum_congr rfl (fun j _ => ?_)
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl (fun k _ => by rw [← Finset.mul_sum])
        _ = ∑ j : Fin n, (n : ℝ) * v j ^ 2 := by
              refine Finset.sum_congr rfl (fun j _ => ?_)
              have hterm :
                  ∀ k : Fin n,
                    v j * v k *
                      (∑ r ∈ Finset.range n,
                        Real.cos
                          (Real.pi * ((2 * r + 1 : ℕ) : ℝ) *
                            (((j.val : ℤ) - (k.val : ℤ) : ℤ) : ℝ) / (n : ℝ))) =
                    if k = j then (n : ℝ) * v j ^ 2 else 0 := by
                intro k
                have hjlt := j.isLt
                have hklt := k.isLt
                rw [sum_odd_cos_div_n hn ((j.val : ℤ) - (k.val : ℤ)) (by omega) (by omega)]
                have hnotn :
                    ¬ ((j.val : ℤ) - (k.val : ℤ) = (n : ℤ) ∨
                        (j.val : ℤ) - (k.val : ℤ) = -(n : ℤ)) := by omega
                by_cases hkj : k = j
                · subst hkj
                  simp [sq]
                  ring
                · have hne0 : (j.val : ℤ) - (k.val : ℤ) ≠ 0 := by
                    intro h0
                    apply hkj
                    ext
                    omega
                  simp [hkj, hne0, hnotn]
              simp_rw [hterm]
              simp
        _ = (n : ℝ) * ∑ j : Fin n, v j ^ 2 := by rw [← Finset.mul_sum]
    linarith
  have hcs :
      4 * (∑ r ∈ Finset.range (n / 2), (A r * D r - B r * C r)) ≤
        2 * (∑ r ∈ Finset.range (n / 2), (A r ^ 2 + B r ^ 2)) +
          2 * (∑ r ∈ Finset.range (n / 2), (C r ^ 2 + D r ^ 2)) := by
    have hpt :
        (∑ r ∈ Finset.range (n / 2), (4 * (A r * D r - B r * C r))) ≤
          ∑ r ∈ Finset.range (n / 2), (2 * (A r ^ 2 + B r ^ 2) + 2 * (C r ^ 2 + D r ^ 2)) := by
      refine Finset.sum_le_sum (fun r _ => ?_)
      nlinarith [sq_nonneg (A r - D r), sq_nonneg (B r + C r)]
    simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum] at hpt
    exact hpt
  have hx_bound := hparseval x
  have hy_bound := hparseval y
  have htot :
      4 * (∑ r ∈ Finset.range (n / 2), (A r * D r - B r * C r)) ≤
        (n : ℝ) * (∑ i : Fin n, (x i ^ 2 + y i ^ 2)) := by
    rw [Finset.sum_add_distrib]
    dsimp [A, B, C, D] at hcs
    linarith
  have hdiv :
      (4 / (n : ℝ)) * (∑ r ∈ Finset.range (n / 2), (A r * D r - B r * C r)) ≤
        ∑ i : Fin n, (x i ^ 2 + y i ^ 2) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hn_pos]
    linarith
  simpa [one_mul] using hdiv

private lemma sum_cos_two_pi_mul_div_n {n : ℕ} (hn : 2 ≤ n) {m : ℤ}
    (hlo : -((n : ℤ) - 1) ≤ m) (hhi : m ≤ (n : ℤ) - 1) :
    (∑ j : Fin n, Real.cos (2 * Real.pi * (m : ℝ) * (j.val : ℝ) / (n : ℝ))) =
      if m = 0 then (n : ℝ) else 0 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := by omega
    exact_mod_cast this
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  rw [Fin.sum_univ_eq_sum_range
    (fun j => Real.cos (2 * Real.pi * (m : ℝ) * (j : ℝ) / (n : ℝ))) n]
  by_cases hm0 : m = 0
  · subst hm0; simp
  · simp only [hm0, ↓reduceIte]
    let β : ℝ := Real.pi * (m : ℝ) / (n : ℝ)
    have hsin_ne : Real.sin β ≠ 0 :=
      sin_pi_mul_div_ne_zero hn (by omega) (by omega) hm0 (by omega) (by omega)
    let H : ℕ → ℝ := fun j => Real.sin ((2 * (j : ℝ) - 1) * β)
    have htele :
        ∀ j : ℕ,
          2 * Real.sin β * Real.cos (2 * Real.pi * (m : ℝ) * (j : ℝ) / (n : ℝ)) =
            H (j + 1) - H j := by
      intro j
      have harg : 2 * Real.pi * (m : ℝ) * (j : ℝ) / (n : ℝ) = 2 * (j : ℝ) * β := by
        dsimp [β]; ring
      rw [harg]
      dsimp [H]
      have hnext : (2 * ((j + 1 : ℕ) : ℝ) - 1) * β = 2 * (j : ℝ) * β + β := by
        push_cast; ring
      have hprev : (2 * (j : ℝ) - 1) * β = 2 * (j : ℝ) * β - β := by ring
      rw [hnext, hprev, Real.sin_add, Real.sin_sub]
      ring
    have hsum := local_sum_range_sub H n
    simp_rw [← htele] at hsum
    rw [← Finset.mul_sum] at hsum
    have hHn : H n = H 0 := by
      dsimp [H, β]
      have harg :
          (2 * (n : ℝ) - 1) * (Real.pi * (m : ℝ) / (n : ℝ)) =
            - (Real.pi * (m : ℝ) / (n : ℝ)) + ((2 * m : ℤ) : ℝ) * Real.pi := by
        push_cast; field_simp [hn_ne]; ring
      rw [Nat.cast_zero]
      have harg0 :
          (2 * (0 : ℝ) - 1) * (Real.pi * (m : ℝ) / (n : ℝ)) =
            - (Real.pi * (m : ℝ) / (n : ℝ)) := by ring
      rw [harg, harg0, Real.sin_add, Real.sin_int_mul_pi (2 * m), mul_zero, add_zero,
          cos_two_mul_int_pi m, mul_one]
    rw [hHn, sub_self] at hsum
    exact (mul_eq_zero.mp hsum).resolve_left (mul_ne_zero two_ne_zero hsin_ne)

private lemma sum_sin_two_pi_mul_div_n {n : ℕ} (hn : 2 ≤ n) {m : ℤ}
    (hlo : -((n : ℤ) - 1) ≤ m) (hhi : m ≤ (n : ℤ) - 1) :
    (∑ j : Fin n, Real.sin (2 * Real.pi * (m : ℝ) * (j.val : ℝ) / (n : ℝ))) = 0 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := by omega
    exact_mod_cast this
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  rw [Fin.sum_univ_eq_sum_range
    (fun j => Real.sin (2 * Real.pi * (m : ℝ) * (j : ℝ) / (n : ℝ))) n]
  by_cases hm0 : m = 0
  · subst hm0; simp
  · let β : ℝ := Real.pi * (m : ℝ) / (n : ℝ)
    have hsin_ne : Real.sin β ≠ 0 :=
      sin_pi_mul_div_ne_zero hn (by omega) (by omega) hm0 (by omega) (by omega)
    let H : ℕ → ℝ := fun j => -Real.cos ((2 * (j : ℝ) - 1) * β)
    have htele :
        ∀ j : ℕ,
          2 * Real.sin β * Real.sin (2 * Real.pi * (m : ℝ) * (j : ℝ) / (n : ℝ)) =
            H (j + 1) - H j := by
      intro j
      have harg : 2 * Real.pi * (m : ℝ) * (j : ℝ) / (n : ℝ) = 2 * (j : ℝ) * β := by
        dsimp [β]; ring
      rw [harg]
      dsimp [H]
      have hnext : (2 * ((j + 1 : ℕ) : ℝ) - 1) * β = 2 * (j : ℝ) * β + β := by
        push_cast; ring
      have hprev : (2 * (j : ℝ) - 1) * β = 2 * (j : ℝ) * β - β := by ring
      rw [hnext, hprev, Real.cos_add, Real.cos_sub]
      ring
    have hsum := local_sum_range_sub H n
    simp_rw [← htele] at hsum
    rw [← Finset.mul_sum] at hsum
    have hHn : H n = H 0 := by
      dsimp [H, β]
      have harg :
          (2 * (n : ℝ) - 1) * (Real.pi * (m : ℝ) / (n : ℝ)) =
            - (Real.pi * (m : ℝ) / (n : ℝ)) + ((2 * m : ℤ) : ℝ) * Real.pi := by
        push_cast; field_simp [hn_ne]; ring
      rw [Nat.cast_zero]
      have harg0 :
          (2 * (0 : ℝ) - 1) * (Real.pi * (m : ℝ) / (n : ℝ)) =
            - (Real.pi * (m : ℝ) / (n : ℝ)) := by ring
      rw [harg, harg0, Real.cos_add, Real.sin_int_mul_pi (2 * m), mul_zero, sub_zero,
          cos_two_mul_int_pi m, mul_one]
    rw [hHn, sub_self] at hsum
    exact (mul_eq_zero.mp hsum).resolve_left (mul_ne_zero two_ne_zero hsin_ne)

/-- Exact equality attainment: for every `n ≥ 2`, `antipodalSignSpectrumMatrix n` with `D_i = 1`
attains `posIndepBoundaryAction (antipodalSignSpectrumMatrix n) = posIndepSdpBarrierSeq n * ((∑ i, 1) / 2)`. -/
theorem antipodalSignSpectrumAttainsBarrier {n : ℕ} (hn : 2 ≤ n) :
    posIndepBoundaryAction (antipodalSignSpectrumMatrix n) =
      posIndepSdpBarrierSeq n * ((∑ _i : Fin n, (1 : ℝ)) / 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := by omega
    exact_mod_cast this
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  rw [posIndepAction_oddFourier_decomposition hn (antipodalSignSpectrumIsSkewSymmetric n)]
  let θ : ℕ → Fin n → ℝ := fun q j =>
    Real.pi * ((2 * q + 1 : ℕ) : ℝ) * (j.val : ℝ) / (n : ℝ)
  have hmode_orth :
      ∀ r ∈ Finset.range (n / 2),
        bilinearPairing (antipodalSignSpectrumMatrix n)
          (fun j => Real.cos (θ r j)) (fun k => Real.sin (θ r k)) = (n : ℝ) / 2 := by
    intro r hr
    rw [Finset.mem_range] at hr
    unfold bilinearPairing antipodalSignSpectrumMatrix
    have hpt :
        ∀ j k : Fin n,
          Real.cos (θ r j) *
            ((2 / (n : ℝ)) *
              ∑ q ∈ Finset.range (n / 2),
                Real.sin
                  (Real.pi * ((2 * q + 1 : ℕ) : ℝ) *
                    (((k.val : ℤ) - (j.val : ℤ) : ℤ) : ℝ) / (n : ℝ))) *
            Real.sin (θ r k) =
          (2 / (n : ℝ)) *
            ∑ q ∈ Finset.range (n / 2),
              ((Real.cos (θ r j) * Real.cos (θ q j)) * (Real.sin (θ r k) * Real.sin (θ q k)) -
                (Real.cos (θ r j) * Real.sin (θ q j)) * (Real.sin (θ r k) * Real.cos (θ q k))) := by
      intro j k
      have harg :
          ∀ q : ℕ,
            Real.sin
              (Real.pi * ((2 * q + 1 : ℕ) : ℝ) *
                (((k.val : ℤ) - (j.val : ℤ) : ℤ) : ℝ) / (n : ℝ)) =
            Real.sin (θ q k) * Real.cos (θ q j) - Real.cos (θ q k) * Real.sin (θ q j) := by
        intro q
        have hd :
            Real.pi * ((2 * q + 1 : ℕ) : ℝ) * (((k.val : ℤ) - (j.val : ℤ) : ℤ) : ℝ) / (n : ℝ) =
              θ q k - θ q j := by
          dsimp [θ]; push_cast; ring
        rw [hd, Real.sin_sub]
      calc
        Real.cos (θ r j) *
            ((2 / (n : ℝ)) *
              ∑ q ∈ Finset.range (n / 2),
                Real.sin
                  (Real.pi * ((2 * q + 1 : ℕ) : ℝ) *
                    (((k.val : ℤ) - (j.val : ℤ) : ℤ) : ℝ) / (n : ℝ))) *
            Real.sin (θ r k)
            = (2 / (n : ℝ)) *
                (Real.cos (θ r j) *
                  (∑ q ∈ Finset.range (n / 2),
                    Real.sin
                      (Real.pi * ((2 * q + 1 : ℕ) : ℝ) *
                        (((k.val : ℤ) - (j.val : ℤ) : ℤ) : ℝ) / (n : ℝ))) *
                  Real.sin (θ r k)) := by ring
        _ = (2 / (n : ℝ)) *
              ∑ q ∈ Finset.range (n / 2),
                Real.cos (θ r j) *
                  Real.sin
                    (Real.pi * ((2 * q + 1 : ℕ) : ℝ) *
                      (((k.val : ℤ) - (j.val : ℤ) : ℤ) : ℝ) / (n : ℝ)) *
                  Real.sin (θ r k) := by
              congr 1; rw [Finset.mul_sum, Finset.sum_mul]
        _ = _ := by
              congr 1
              refine Finset.sum_congr rfl (fun q _ => ?_)
              rw [harg q]; ring
    simp_rw [hpt, ← Finset.mul_sum]
    have hinner :
        ∀ j : Fin n,
          (∑ k : Fin n, ∑ q ∈ Finset.range (n / 2),
            ((Real.cos (θ r j) * Real.cos (θ q j)) * (Real.sin (θ r k) * Real.sin (θ q k)) -
              (Real.cos (θ r j) * Real.sin (θ q j)) * (Real.sin (θ r k) * Real.cos (θ q k)))) =
          ∑ q ∈ Finset.range (n / 2), ∑ k : Fin n,
            ((Real.cos (θ r j) * Real.cos (θ q j)) * (Real.sin (θ r k) * Real.sin (θ q k)) -
              (Real.cos (θ r j) * Real.sin (θ q j)) * (Real.sin (θ r k) * Real.cos (θ q k))) :=
      fun _ => Finset.sum_comm
    simp_rw [hinner]
    rw [Finset.sum_comm]
    have hq_eval :
        ∀ q ∈ Finset.range (n / 2),
          (∑ j : Fin n, ∑ k : Fin n,
            ((Real.cos (θ r j) * Real.cos (θ q j)) * (Real.sin (θ r k) * Real.sin (θ q k)) -
              (Real.cos (θ r j) * Real.sin (θ q j)) * (Real.sin (θ r k) * Real.cos (θ q k)))) =
          if q = r then (n : ℝ) ^ 2 / 4 else 0 := by
      intro q hq
      rw [Finset.mem_range] at hq
      simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      have hcc :
          (∑ j : Fin n, Real.cos (θ r j) * Real.cos (θ q j)) =
            if q = r then (n : ℝ) / 2 else 0 := by
        have hp :
            ∀ j : Fin n,
              Real.cos (θ r j) * Real.cos (θ q j) =
                (1 / 2 : ℝ) *
                  (Real.cos (2 * Real.pi * (((r : ℤ) - (q : ℤ) : ℤ) : ℝ) * (j.val : ℝ) / (n : ℝ)) +
                   Real.cos (2 * Real.pi * (((r + q + 1 : ℕ) : ℤ) : ℝ) * (j.val : ℝ) / (n : ℝ))) := by
          intro j
          have h1 : 2 * Real.pi * (((r : ℤ) - (q : ℤ) : ℤ) : ℝ) * (j.val : ℝ) / (n : ℝ) =
              θ r j - θ q j := by dsimp [θ]; push_cast; ring
          have h2 : 2 * Real.pi * (((r + q + 1 : ℕ) : ℤ) : ℝ) * (j.val : ℝ) / (n : ℝ) =
              θ r j + θ q j := by dsimp [θ]; push_cast; ring
          rw [h1, h2, Real.cos_sub, Real.cos_add]; ring
        simp_rw [hp, ← Finset.mul_sum, Finset.sum_add_distrib]
        rw [sum_cos_two_pi_mul_div_n hn (by omega) (by omega),
            sum_cos_two_pi_mul_div_n hn (by omega) (by omega)]
        have hp_ne : ((r + q + 1 : ℕ) : ℤ) ≠ 0 := by omega
        simp only [hp_ne, ↓reduceIte, add_zero]
        by_cases hqr : q = r
        · subst hqr; simp; ring
        · have hne : (r : ℤ) - (q : ℤ) ≠ 0 := by omega
          simp [hqr, hne]
      have hss :
          (∑ k : Fin n, Real.sin (θ r k) * Real.sin (θ q k)) =
            if q = r then (n : ℝ) / 2 else 0 := by
        have hp :
            ∀ k : Fin n,
              Real.sin (θ r k) * Real.sin (θ q k) =
                (1 / 2 : ℝ) *
                  (Real.cos (2 * Real.pi * (((r : ℤ) - (q : ℤ) : ℤ) : ℝ) * (k.val : ℝ) / (n : ℝ)) -
                   Real.cos (2 * Real.pi * (((r + q + 1 : ℕ) : ℤ) : ℝ) * (k.val : ℝ) / (n : ℝ))) := by
          intro k
          have h1 : 2 * Real.pi * (((r : ℤ) - (q : ℤ) : ℤ) : ℝ) * (k.val : ℝ) / (n : ℝ) =
              θ r k - θ q k := by dsimp [θ]; push_cast; ring
          have h2 : 2 * Real.pi * (((r + q + 1 : ℕ) : ℤ) : ℝ) * (k.val : ℝ) / (n : ℝ) =
              θ r k + θ q k := by dsimp [θ]; push_cast; ring
          rw [h1, h2, Real.cos_sub, Real.cos_add]; ring
        simp_rw [hp, ← Finset.mul_sum, Finset.sum_sub_distrib]
        rw [sum_cos_two_pi_mul_div_n hn (by omega) (by omega),
            sum_cos_two_pi_mul_div_n hn (by omega) (by omega)]
        have hp_ne : ((r + q + 1 : ℕ) : ℤ) ≠ 0 := by omega
        simp only [hp_ne, ↓reduceIte, sub_zero]
        by_cases hqr : q = r
        · subst hqr; simp; ring
        · have hne : (r : ℤ) - (q : ℤ) ≠ 0 := by omega
          simp [hqr, hne]
      have hcs : (∑ j : Fin n, Real.cos (θ r j) * Real.sin (θ q j)) = 0 := by
        have hp :
            ∀ j : Fin n,
              Real.cos (θ r j) * Real.sin (θ q j) =
                (1 / 2 : ℝ) *
                  (Real.sin (2 * Real.pi * (((r + q + 1 : ℕ) : ℤ) : ℝ) * (j.val : ℝ) / (n : ℝ)) -
                   Real.sin (2 * Real.pi * (((r : ℤ) - (q : ℤ) : ℤ) : ℝ) * (j.val : ℝ) / (n : ℝ))) := by
          intro j
          have h1 : 2 * Real.pi * (((r : ℤ) - (q : ℤ) : ℤ) : ℝ) * (j.val : ℝ) / (n : ℝ) =
              θ r j - θ q j := by dsimp [θ]; push_cast; ring
          have h2 : 2 * Real.pi * (((r + q + 1 : ℕ) : ℤ) : ℝ) * (j.val : ℝ) / (n : ℝ) =
              θ r j + θ q j := by dsimp [θ]; push_cast; ring
          rw [h1, h2, Real.sin_sub, Real.sin_add]; ring
        simp_rw [hp, ← Finset.mul_sum, Finset.sum_sub_distrib]
        rw [sum_sin_two_pi_mul_div_n hn (by omega) (by omega),
            sum_sin_two_pi_mul_div_n hn (by omega) (by omega)]
        ring
      rw [hcc, hss, hcs, zero_mul, sub_zero]
      by_cases hqr : q = r
      · subst hqr; simp; ring
      · simp [hqr]
    rw [Finset.sum_congr rfl hq_eval]
    simp [Finset.mem_range.mpr hr]
    field_simp [hn_ne]
    ring
  have hsum_congr :
      (∑ r ∈ Finset.range (n / 2),
        oddModeFourierWeight n r *
          bilinearPairing (antipodalSignSpectrumMatrix n)
            (fun j => Real.cos (θ r j)) (fun k => Real.sin (θ r k))) =
      (∑ r ∈ Finset.range (n / 2), oddModeFourierWeight n r) * ((n : ℝ) / 2) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun r hr => ?_)
    rw [hmode_orth r hr]
  change (4 / (n : ℝ) ^ 3) *
      (∑ r ∈ Finset.range (n / 2),
        oddModeFourierWeight n r *
          bilinearPairing (antipodalSignSpectrumMatrix n)
            (fun j => Real.cos (θ r j)) (fun k => Real.sin (θ r k))) = _
  rw [hsum_congr]
  unfold posIndepSdpBarrierSeq
  have hcard : (∑ _i : Fin n, (1 : ℝ)) = (n : ℝ) := by simp
  rw [hcard]
  ring

/-- Sharp elementary cotangent-cube comparison on `(0, π / 2)`:
`cos a / (2 sin³ a) < 1 / (2 a³)`. -/
theorem cotCube_lt_inv_cube_on_acute {a : ℝ} (ha0 : 0 < a) (hapi : a < Real.pi / 2) :
    Real.cos a / (2 * Real.sin a ^ 3) < 1 / (2 * a ^ 3) := by
  have hpi_lt : Real.pi < 3.141593 := Real.pi_lt_d6
  have ha_lt_two : a < 2 := by linarith
  have hsin_pos : 0 < Real.sin a :=
    Real.sin_pos_of_pos_of_lt_pi ha0 (lt_trans hapi (by linarith [Real.pi_pos]))
  have hsin_lb : a - a ^ 3 / 6 < Real.sin a := Real.sin_gt_sub_cube ha0
  have hlb_pos : 0 < a - a ^ 3 / 6 := by
    have : a - a ^ 3 / 6 = a * (6 - a ^ 2) / 6 := by ring
    rw [this]
    have : 0 < 6 - a ^ 2 := by nlinarith
    positivity
  have hsin3 : (a - a ^ 3 / 6) ^ 3 < Real.sin a ^ 3 :=
    pow_lt_pow_left₀ hsin_lb (le_of_lt hlb_pos) (by norm_num)
  have hhalf_pos : 0 < a / 2 := half_pos ha0
  have hsin_half : a / 2 - (a / 2) ^ 3 / 6 < Real.sin (a / 2) :=
    Real.sin_gt_sub_cube hhalf_pos
  have hlb_half_pos : 0 < a / 2 - (a / 2) ^ 3 / 6 := by
    have : a / 2 - (a / 2) ^ 3 / 6 = (a / 2) * (6 - (a / 2) ^ 2) / 6 := by ring
    rw [this]
    have : 0 < 6 - (a / 2) ^ 2 := by nlinarith
    positivity
  have hsin_half_sq : (a / 2 - (a / 2) ^ 3 / 6) ^ 2 < Real.sin (a / 2) ^ 2 :=
    pow_lt_pow_left₀ hsin_half (le_of_lt hlb_half_pos) (by norm_num)
  have hcos_id : Real.cos a = 1 - 2 * Real.sin (a / 2) ^ 2 := by
    have h2 : a = 2 * (a / 2) := by ring
    conv_lhs => rw [h2, Real.cos_two_mul (a / 2)]
    linarith [Real.sin_sq_add_cos_sq (a / 2)]
  have hcos_ub : Real.cos a < 1 - a ^ 2 / 2 + a ^ 4 / 24 := by
    rw [hcos_id]
    have hrem : 0 ≤ (a / 2) ^ 6 / 18 := by positivity
    nlinarith
  have hpoly_gap : a ^ 3 * (1 - a ^ 2 / 2 + a ^ 4 / 24) < (a - a ^ 3 / 6) ^ 3 := by
    have hdiff :
        (a - a ^ 3 / 6) ^ 3 - a ^ 3 * (1 - a ^ 2 / 2 + a ^ 4 / 24) =
          a ^ 7 * (9 - a ^ 2) / 216 := by ring
    have ha7 : 0 < a ^ 7 := pow_pos ha0 7
    have h9 : 0 < 9 - a ^ 2 := by nlinarith
    have hpos_rhs : 0 < a ^ 7 * (9 - a ^ 2) / 216 := by positivity
    linarith
  have hcore : a ^ 3 * Real.cos a < Real.sin a ^ 3 := by
    have ha3 : 0 < a ^ 3 := pow_pos ha0 3
    have h1 : a ^ 3 * Real.cos a < a ^ 3 * (1 - a ^ 2 / 2 + a ^ 4 / 24) :=
      mul_lt_mul_of_pos_left hcos_ub ha3
    linarith
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [pow_pos ha0 3, pow_pos hsin_pos 3]

/-- Modewise comparison `oddModeFourierWeight n r < 4 n³ / (π³ (2 r + 1)³)` for `r < n / 2`. -/
theorem oddModeFourierWeight_lt_inv_cube_mode {n r : ℕ} (hn : 2 ≤ n) (hr : r < n / 2) :
    oddModeFourierWeight n r <
      4 * (n : ℝ) ^ 3 / (Real.pi ^ 3 * ((2 * r + 1 : ℕ) : ℝ) ^ 3) := by
  rw [oddModeFourierWeight_closed_form hn hr]
  let a : ℝ := Real.pi * ((2 * r + 1 : ℕ) : ℝ) / (2 * (n : ℝ))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := by omega
    exact_mod_cast this
  have hodd_lt : 2 * r + 1 < n := by omega
  have ha_pos : 0 < a := by
    dsimp [a]
    have hpi := Real.pi_pos
    positivity
  have ha_lt_half : a < Real.pi / 2 := by
    dsimp [a]
    have hlt_real : ((2 * r + 1 : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast hodd_lt
    have hpi := Real.pi_pos
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hcot := cotCube_lt_inv_cube_on_acute ha_pos ha_lt_half
  have hinv_eq :
      1 / (2 * a ^ 3) = 4 * (n : ℝ) ^ 3 / (Real.pi ^ 3 * ((2 * r + 1 : ℕ) : ℝ) ^ 3) := by
    dsimp [a]
    have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
    have hm_ne : ((2 * r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hpi_ne, hn_ne, hm_ne]
    ring
  rw [← hinv_eq]
  exact hcot

/-- Strict finite-`n` Dirichlet-series bound:
`posIndepSdpBarrierSeq n < (16 / π³) * oddReciprocalCubePartialSum (n / 2)` for every `n ≥ 2`. -/
theorem posIndepSdpBarrier_lt_sixteen_div_pi_cube_mul_partialSum {n : ℕ} (hn : 2 ≤ n) :
    posIndepSdpBarrierSeq n <
      (16 / Real.pi ^ 3) * oddReciprocalCubePartialSum (n / 2) := by
  unfold posIndepSdpBarrierSeq oddReciprocalCubePartialSum
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := by omega
    exact_mod_cast this
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt hpi_pos
  have hne_empty : (Finset.range (n / 2)).Nonempty := by
    refine ⟨0, Finset.mem_range.mpr ?_⟩
    omega
  have hsum_lt :
      (∑ r ∈ Finset.range (n / 2), oddModeFourierWeight n r) <
        ∑ r ∈ Finset.range (n / 2),
          (4 * (n : ℝ) ^ 3 / (Real.pi ^ 3 * ((2 * r + 1 : ℕ) : ℝ) ^ 3)) := by
    refine Finset.sum_lt_sum_of_nonempty hne_empty (fun r hr => ?_)
    rw [Finset.mem_range] at hr
    exact oddModeFourierWeight_lt_inv_cube_mode hn hr
  have h4n_pos : 0 < (4 / (n : ℝ) ^ 3) := by positivity
  calc
    (4 / (n : ℝ) ^ 3) * ∑ r ∈ Finset.range (n / 2), oddModeFourierWeight n r
        < (4 / (n : ℝ) ^ 3) *
            ∑ r ∈ Finset.range (n / 2),
              (4 * (n : ℝ) ^ 3 / (Real.pi ^ 3 * ((2 * r + 1 : ℕ) : ℝ) ^ 3)) :=
          mul_lt_mul_of_pos_left hsum_lt h4n_pos
    _ = (16 / Real.pi ^ 3) *
          ∑ r ∈ Finset.range (n / 2), (1 : ℝ) / ((2 * r + 1 : ℕ) : ℝ) ^ 3 := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun r _ => ?_)
          have hm_ne : ((2 * r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp [hn_ne, hpi_ne, hm_ne]
          ring

/-- Uniform rational telescoping majorant `∑_{r = 0}^{R - 1} 1 / (2 r + 1)³ ≤ 56807 / 54000`
for all `R : ℕ` (controlling `(7 / 8) ζ(3) ≈ 1.05179979`). -/
theorem oddReciprocalCubePartialSum_le_rationalCeiling (R : ℕ) :
    oddReciprocalCubePartialSum R ≤ 56807 / 54000 := by
  rcases lt_or_ge R 3 with hlt | hge
  · rcases (by omega : R = 0 ∨ R = 1 ∨ R = 2) with rfl | rfl | rfl
    · simp [oddReciprocalCubePartialSum]; norm_num
    · simp [oddReciprocalCubePartialSum]; norm_num
    · simp [oddReciprocalCubePartialSum, Finset.sum_range_succ]; norm_num
  · suffices htele :
        ∀ m : ℕ, 3 ≤ m →
          oddReciprocalCubePartialSum m ≤ 56807 / 54000 - 1 / (16 * (m : ℝ) ^ 2) by
      have hm := htele R hge
      have hpos : 0 ≤ 1 / (16 * (R : ℝ) ^ 2) := by positivity
      linarith
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
        simp [oddReciprocalCubePartialSum, Finset.sum_range_succ]
        norm_num
    | succ k hk ih =>
        unfold oddReciprocalCubePartialSum at ih ⊢
        rw [Finset.sum_range_succ]
        have hk_pos : (0 : ℝ) < (k : ℝ) := by
          have : 0 < k := by omega
          exact_mod_cast this
        have hstep :
            (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 3 ≤
              1 / (16 * (k : ℝ) ^ 2) - 1 / (16 * ((k + 1 : ℕ) : ℝ) ^ 2) := by
          have hdiff :
              1 / (16 * (k : ℝ) ^ 2) - 1 / (16 * ((k + 1 : ℕ) : ℝ) ^ 2) =
                ((2 * k + 1 : ℕ) : ℝ) / (16 * (k : ℝ) ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2) := by
            push_cast
            field_simp [ne_of_gt hk_pos, (by positivity : (k : ℝ) + 1 ≠ 0)]
            ring
          rw [hdiff, div_le_div_iff₀ (by positivity) (by positivity)]
          have hpoly :
              ((2 * k + 1 : ℕ) : ℝ) ^ 4 - 16 * (k : ℝ) ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 =
                8 * (k : ℝ) ^ 2 + 8 * (k : ℝ) + 1 := by
            push_cast
            ring
          have hpos_gap : 0 ≤ 8 * (k : ℝ) ^ 2 + 8 * (k : ℝ) + 1 := by positivity
          have hpow4 :
              1 * (16 * (k : ℝ) ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2) ≤
                ((2 * k + 1 : ℕ) : ℝ) * ((2 * k + 1 : ℕ) : ℝ) ^ 3 := by
            nlinarith
          exact hpow4
        linarith

/-- **Universal Numerical Ceiling on All Position-Independent Diagonal-SDP Bounds**:
for every `n ≥ 2`, `posIndepSdpBarrierSeq n < 5429 / 10000` (reflecting
`14 ζ(3) / π³ ≈ 0.5427545 < 0.5429`), strictly below our four-pair multi-bin ratio `1189 / 2180`. -/
theorem posIndepSdpBarrier_lt_universalCeiling {n : ℕ} (hn : 2 ≤ n) :
    posIndepSdpBarrierSeq n < 5429 / 10000 := by
  have h1 := posIndepSdpBarrier_lt_sixteen_div_pi_cube_mul_partialSum hn
  have h2 := oddReciprocalCubePartialSum_le_rationalCeiling (n / 2)
  have hpi_gt : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi3 : (3.141592 : ℝ) ^ 3 < Real.pi ^ 3 :=
    pow_lt_pow_left₀ hpi_gt (by norm_num) (by norm_num)
  have hdiv_lt : 16 / Real.pi ^ 3 < 16 / (3.141592 : ℝ) ^ 3 := by
    rw [div_lt_div_iff₀ (pow_pos Real.pi_pos 3) (by positivity)]
    nlinarith
  have hsum_nn : 0 ≤ oddReciprocalCubePartialSum (n / 2) := by
    unfold oddReciprocalCubePartialSum
    exact Finset.sum_nonneg (fun _ _ => by positivity)
  have hnum : (16 / (3.141592 : ℝ) ^ 3) * (56807 / 54000) < 5429 / 10000 := by
    norm_num
  have hle_mid :
      (16 / Real.pi ^ 3) * oddReciprocalCubePartialSum (n / 2) ≤
        (16 / (3.141592 : ℝ) ^ 3) * (56807 / 54000) := by
    refine mul_le_mul (le_of_lt hdiv_lt) h2 hsum_nn (by positivity)
  linarith

end

end TruthMines.GromovFillingAreaConjecture
