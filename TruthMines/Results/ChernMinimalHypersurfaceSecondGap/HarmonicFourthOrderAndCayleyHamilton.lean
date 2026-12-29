module

public import TruthMines.Results.ChernMinimalHypersurfaceSecondGap.QuarticOmoriYauCascadeEngine

/-!
# Harmonic 4-Tensor Decomposition, 4D Cayley–Hamilton Identities, and Improved Pinching Bounds

Advances our pure-kernel second-gap pinching framework for constant-scalar-curvature minimal
hypersurface models (`CompleteCSCMinimalHypersurfaceModel`, `CompactCSCMinimalHypersurfaceModel`,
`GaussCodazziCompleteModel`, `GaussCodazziCompactModel`) via two exact algebraic and geometric
upgrades:

1. **Exact 4D Principal-Frame Cayley–Hamilton Identities and Hankel Discriminant (`n = 4`)**:
   proves the minimal-trace quintic and sextic Newton–Girard identities `∑_i λ_i⁵ = (5 / 6) S f₃`
   and `∑_i λ_i⁶ = (3 / 4) S f₄ + (1 / 3) f₃² - (1 / 8) S³` on `CSCMinimalHypersurfaceJet 4 S`,
   derives the exact cubic-deviation moment formula
   `(fDev / S²) ũ = σ (1 / 3 - s - (3 / 2) x)` and exact 4D Jacobi equality
   `2 uJac² + 2 wJac = (1 / 2) S³ - 2 S fDev - (3 / 2) f₃²`, and deduces the unconditional
   4D Hankel discriminant constraint `s (1 / 3 - s - (3 / 2) x)² ≤ x² (1 / 4 - x - (3 / 4) s)`.
2. **Full Harmonic Orthogonal 4-Tensor Decomposition on `(Fin n)⁴`**:
   projects the covariant Hessian 4-tensor `u₄` and symmetrized algebraic model tensors
   `Sym(X), Sym(Z)` onto the trace-free harmonic complement of the three pairwise orthogonal
   semi-trivial 4-tensors `{I₄, Y(λ), Y(ψ_μ)}` at critical points of a quartic potential.
   This sharpens the denominator `dz_harm`, fourth-order norm factor `sx_harm`, constant term
   `c0_harm`, and skewness shift `cs_harm` simultaneously across all dimensions `n ≥ 4`, achieving
   exact zero loss at Cartan's 3D isoparametric witness (`S = 2 n = 6`) and extending `t`-monotonicity
   across `u ∈ [0, 2]`.
3. **Generalized Coupled `(s, x, ũ)` Harmonic Cascade Checker (`checkHarmonicCascade_sound`)**:
   extends the pure-kernel `Frac` cascade engine to arbitrary-sign `μ₁ ∈ ℝ`, exact `(n + 4)`
   harmonic ratio intervals `τ = n / (n + 4)`, `u ∈ [0, 2]`, and optional 4D Cayley–Hamilton
   `(ũ, s, x)` pinning, powering upgraded pinching thresholds across all `n ≥ 4`:
   - `n = 4`: `S > (50 / 27) n = 200 / 27 ≈ 7.40741` (`1.85185… n`),
   - `4 ≤ n ≤ 5`: `S > (25 / 14) n ≈ 1.78571 n`,
   - `4 ≤ n ≤ 6`: `S > (7 / 4) n = 1.75000 n`,
   - `4 ≤ n ≤ 7`: `S > (40 / 23) n ≈ 1.73913 n`,
   - `4 ≤ n ≤ 8`: `S > (12 / 7) n ≈ 1.71429 n`,
   - `4 ≤ n ≤ 10`: `S > (17 / 10) n = 1.70000 n`,
   - `4 ≤ n ≤ 20`: `S > (5 / 3) n ≈ 1.66667 n`,
   - all `n ≥ 4`: `S > (18 / 11) n ≈ 1.63636 n`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.ChernMinimalHypersurfaceSecondGap

open scoped BigOperators Topology

namespace CSCMinimalHypersurfaceJet

/-! ## Exact 4D Principal-Frame Cayley–Hamilton Identities and Hankel Discriminant -/

/-- Exact quintic trace identity `∑_{i=1}^4 λ_i⁵ = (5 / 6) S f₃` for trace-free 4D principal
curvatures with `∑ λ_i² = S`. -/
theorem sum_lam_pow_five_dim4 {S : ℝ} (J : CSCMinimalHypersurfaceJet 4 S) :
    (∑ i : Fin 4, (J.lam i) ^ 5) = (5 / 6) * S * J.f3 := by
  set l0 := J.lam 0; set l1 := J.lam 1; set l2 := J.lam 2; set l3 := J.lam 3
  have h1 : l0 + l1 + l2 + l3 = 0 := by
    simpa only [Fin.sum_univ_four] using J.minimal_trace
  have hl3 : l3 = -(l0 + l1 + l2) := by linarith only [h1]
  have h2 : l0 ^ 2 + l1 ^ 2 + l2 ^ 2 + l3 ^ 2 = S := by
    simpa only [Fin.sum_univ_four] using J.norm_sq
  have hf3 : J.f3 = l0 ^ 3 + l1 ^ 3 + l2 ^ 3 + l3 ^ 3 := by
    unfold f3; exact Fin.sum_univ_four _
  rw [Fin.sum_univ_four]
  change l0 ^ 5 + l1 ^ 5 + l2 ^ 5 + l3 ^ 5 = (5 / 6) * S * J.f3
  calc
    l0 ^ 5 + l1 ^ 5 + l2 ^ 5 + l3 ^ 5 =
        (5 / 6) * (l0 ^ 2 + l1 ^ 2 + l2 ^ 2 + l3 ^ 2) *
          (l0 ^ 3 + l1 ^ 3 + l2 ^ 3 + l3 ^ 3) := by
      rw [hl3]; ring
    _ = (5 / 6) * S * J.f3 := by rw [h2, hf3]

/-- Exact sextic trace identity `∑_{i=1}^4 λ_i⁶ = (3 / 4) S f₄ + (1 / 3) f₃² - (1 / 8) S³`
for trace-free 4D principal curvatures with `∑ λ_i² = S`. -/
theorem sum_lam_pow_six_dim4 {S : ℝ} (J : CSCMinimalHypersurfaceJet 4 S) :
    (∑ i : Fin 4, (J.lam i) ^ 6) =
      (3 / 4) * S * J.f4 + (1 / 3) * J.f3 ^ 2 - (1 / 8) * S ^ 3 := by
  set l0 := J.lam 0; set l1 := J.lam 1; set l2 := J.lam 2; set l3 := J.lam 3
  have h1 : l0 + l1 + l2 + l3 = 0 := by
    simpa only [Fin.sum_univ_four] using J.minimal_trace
  have hl3 : l3 = -(l0 + l1 + l2) := by linarith only [h1]
  have h2 : l0 ^ 2 + l1 ^ 2 + l2 ^ 2 + l3 ^ 2 = S := by
    simpa only [Fin.sum_univ_four] using J.norm_sq
  have hf3 : J.f3 = l0 ^ 3 + l1 ^ 3 + l2 ^ 3 + l3 ^ 3 := by
    unfold f3; exact Fin.sum_univ_four _
  have hf4 : J.f4 = l0 ^ 4 + l1 ^ 4 + l2 ^ 4 + l3 ^ 4 := by
    unfold f4; exact Fin.sum_univ_four _
  rw [Fin.sum_univ_four]
  change l0 ^ 6 + l1 ^ 6 + l2 ^ 6 + l3 ^ 6 =
    (3 / 4) * S * J.f4 + (1 / 3) * J.f3 ^ 2 - (1 / 8) * S ^ 3
  calc
    l0 ^ 6 + l1 ^ 6 + l2 ^ 6 + l3 ^ 6 =
        (3 / 4) * (l0 ^ 2 + l1 ^ 2 + l2 ^ 2 + l3 ^ 2) *
            (l0 ^ 4 + l1 ^ 4 + l2 ^ 4 + l3 ^ 4) +
          (1 / 3) * (l0 ^ 3 + l1 ^ 3 + l2 ^ 3 + l3 ^ 3) ^ 2 -
          (1 / 8) * (l0 ^ 2 + l1 ^ 2 + l2 ^ 2 + l3 ^ 2) ^ 3 := by
      rw [hl3]; ring
    _ = (3 / 4) * S * J.f4 + (1 / 3) * J.f3 ^ 2 - (1 / 8) * S ^ 3 := by
      rw [h2, hf3, hf4]

/-- Exact 4D cubic-deviation moment `∑_{i=1}^4 λ_i a_i² = (1 / 3) S f₃ - 2 (f₃ / S) fDev - f₃³ / S²`. -/
theorem sum_lam_aVec_sq_dim4 {S : ℝ} (J : CSCMinimalHypersurfaceJet 4 S) (hS : 0 < S) :
    (∑ i : Fin 4, J.lam i * (J.aVec i) ^ 2) =
      (1 / 3) * S * J.f3 - 2 * (J.f3 / S) * J.fDev - J.f3 ^ 3 / S ^ 2 := by
  have hS0 : S ≠ 0 := ne_of_gt hS
  have hf4_eq : J.f4 = J.fDev + J.f3 ^ 2 / S + S ^ 2 / 4 := by
    have h := J.fDev_eq (by decide : 0 < 4) hS
    norm_num at h
    linarith only [h]
  have hexp :
      (∑ i : Fin 4, J.lam i * (J.aVec i) ^ 2) =
        (∑ i : Fin 4, (J.lam i) ^ 5) -
          2 * (J.f3 / S) * J.f4 +
          ((J.f3 / S) ^ 2 - S / 2) * J.f3 +
          2 * (J.f3 / S) * (S / 4) * (∑ i : Fin 4, (J.lam i) ^ 2) +
          (S / 4) ^ 2 * (∑ i : Fin 4, J.lam i) := by
    unfold aVec f4 f3
    push_cast
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hexp, J.sum_lam_pow_five_dim4, J.norm_sq, J.minimal_trace, hf4_eq]
  generalize J.f3 = f30, J.fDev = fd0
  field_simp [hS0]
  ring

/-- Exact 4D sextic-deviation moment
`∑_{i=1}^4 λ_i² a_i² = (1 / 4) S fDev - (1 / 3) f₃² + (f₃² / S²) fDev + f₃⁴ / S³`. -/
theorem sum_lam_sq_aVec_sq_dim4 {S : ℝ} (J : CSCMinimalHypersurfaceJet 4 S) (hS : 0 < S) :
    (∑ i : Fin 4, (J.lam i) ^ 2 * (J.aVec i) ^ 2) =
      (1 / 4) * S * J.fDev - (1 / 3) * J.f3 ^ 2 + (J.f3 ^ 2 / S ^ 2) * J.fDev +
        J.f3 ^ 4 / S ^ 3 := by
  have hS0 : S ≠ 0 := ne_of_gt hS
  have hf4_eq : J.f4 = J.fDev + J.f3 ^ 2 / S + S ^ 2 / 4 := by
    have h := J.fDev_eq (by decide : 0 < 4) hS
    norm_num at h
    linarith only [h]
  have hexp :
      (∑ i : Fin 4, (J.lam i) ^ 2 * (J.aVec i) ^ 2) =
        (∑ i : Fin 4, (J.lam i) ^ 6) -
          2 * (J.f3 / S) * (∑ i : Fin 4, (J.lam i) ^ 5) +
          ((J.f3 / S) ^ 2 - S / 2) * J.f4 +
          2 * (J.f3 / S) * (S / 4) * J.f3 +
          (S / 4) ^ 2 * (∑ i : Fin 4, (J.lam i) ^ 2) := by
    unfold aVec f4 f3
    push_cast
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hexp, J.sum_lam_pow_six_dim4, J.sum_lam_pow_five_dim4, J.norm_sq, hf4_eq]
  generalize J.f3 = f30, J.fDev = fd0
  field_simp [hS0]
  ring

/-- Unconditional 4D normalized moment relation `(fDev / S²) * ũ = σ * (1 / 3 - s - (3 / 2) x)`. -/
theorem x_mul_uTilde_eq_dim4 {S : ℝ} (J : CSCMinimalHypersurfaceJet 4 S) (hS : 0 < S) :
    (J.fDev / S ^ 2) * J.uTilde =
      J.sigmaNorm * (1 / 3 - J.f3 ^ 2 / S ^ 3 - (3 / 2) * (J.fDev / S ^ 2)) := by
  have hS0 : S ≠ 0 := ne_of_gt hS
  have hs32_ne : S * Real.sqrt S ≠ 0 := ne_of_gt (mul_pos hS (Real.sqrt_pos.mpr hS))
  have hsum := J.sum_lam_aVec_sq_dim4 hS
  rcases eq_or_lt_of_le J.fDev_nonneg with hf0 | hf_pos
  · have ha0 : ∀ i : Fin 4, J.aVec i = 0 := by
      intro i
      have hle : (J.aVec i) ^ 2 ≤ J.fDev :=
        Finset.single_le_sum (f := fun j : Fin 4 => (J.aVec j) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      rw [← hf0] at hle
      exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
    have hzero : 0 = (1 / 3) * S * J.f3 - J.f3 ^ 3 / S ^ 2 := by
      simpa [ha0, ← hf0] using hsum
    have hfac : J.f3 * (1 / 3 - J.f3 ^ 2 / S ^ 3) = 0 := by
      have hmul : S * (J.f3 * (1 / 3 - J.f3 ^ 2 / S ^ 3)) = 0 := by
        have hid : S * (J.f3 * (1 / 3 - J.f3 ^ 2 / S ^ 3)) =
            (1 / 3) * S * J.f3 - J.f3 ^ 3 / S ^ 2 := by field_simp [hS0]
        linarith only [hzero, hid]
      exact (mul_eq_zero.mp hmul).resolve_left hS0
    rw [← hf0, zero_div, zero_mul]
    rcases mul_eq_zero.mp hfac with hf30 | hrem0
    · unfold sigmaNorm; simp [hf30]
    · rw [mul_zero, sub_zero, hrem0, mul_zero]
  · have hf_ne : J.fDev ≠ 0 := ne_of_gt hf_pos
    have huJac_mul :
        J.fDev * J.uJac = J.f3 * ((1 / 3) * S ^ 2 - J.f3 ^ 2 / S - (3 / 2) * J.fDev) := by
      unfold uJac aTilde
      simp only [hf_ne, ↓reduceIte]
      push_cast
      have h1 : J.fDev * ((S / J.fDev) * (∑ i : Fin 4, J.lam i * (J.aVec i) ^ 2) + J.f3 / (4 - 2)) =
          S * (∑ i : Fin 4, J.lam i * (J.aVec i) ^ 2) + (1 / 2) * J.fDev * J.f3 := by
        field_simp [hf_ne]; ring
      rw [h1, hsum]
      generalize J.f3 = f30, J.fDev = fd0 at *
      field_simp [hS0]
      ring
    unfold uTilde sigmaNorm
    calc
      (J.fDev / S ^ 2) * ((J.f3Sign * J.uJac) / (S * Real.sqrt S))
          = (J.f3Sign * (J.fDev * J.uJac)) / (S ^ 2 * (S * Real.sqrt S)) := by ring
      _ = (J.f3Sign * (J.f3 * ((1 / 3) * S ^ 2 - J.f3 ^ 2 / S - (3 / 2) * J.fDev))) /
            (S ^ 2 * (S * Real.sqrt S)) := by rw [huJac_mul]
      _ = ((J.f3Sign * J.f3) / (S * Real.sqrt S)) *
            (1 / 3 - J.f3 ^ 2 / S ^ 3 - (3 / 2) * (J.fDev / S ^ 2)) := by
            generalize J.f3Sign = sg, J.f3 = f30, J.fDev = fd0, (S * Real.sqrt S) = s32 at hs32_ne ⊢
            field_simp [hS0, hs32_ne]

/-- Exact 4D Jacobi equality `2 uJac² + 2 wJac = (1 / 2) S³ - 2 S fDev - (3 / 2) f₃²`
whenever `fDev > 0` (`n = 4`, `0 < S`). -/
theorem jacobi_uJac_wJac_eq_dim4 {S : ℝ} (J : CSCMinimalHypersurfaceJet 4 S)
    (hS : 0 < S) (hf : 0 < J.fDev) :
    2 * J.uJac ^ 2 + 2 * J.wJac =
      (1 / 2) * S ^ 3 - 2 * S * J.fDev - (3 / 2) * J.f3 ^ 2 := by
  have hS0 : S ≠ 0 := ne_of_gt hS
  have hf_ne : J.fDev ≠ 0 := ne_of_gt hf
  have hgen := J.sum_lam_sq_aVec_sq_eq (by decide : 0 < 4) hS
  have hdim4 := J.sum_lam_sq_aVec_sq_dim4 hS
  have haEff_eq : J.aEff = J.uJac - J.f3 / 2 := by
    unfold aEff; push_cast; norm_num
  have huJac_mul :
      J.fDev * J.uJac = J.f3 * ((1 / 3) * S ^ 2 - J.f3 ^ 2 / S - (3 / 2) * J.fDev) := by
    unfold uJac aTilde
    simp only [hf_ne, ↓reduceIte]
    push_cast
    have h1 : J.fDev * ((S / J.fDev) * (∑ i : Fin 4, J.lam i * (J.aVec i) ^ 2) + J.f3 / (4 - 2)) =
        S * (∑ i : Fin 4, J.lam i * (J.aVec i) ^ 2) + (1 / 2) * J.fDev * J.f3 := by
      field_simp [hf_ne]; ring
    rw [h1, J.sum_lam_aVec_sq_dim4 hS]
    generalize J.f3 = f30, J.fDev = fd0 at *
    field_simp [hS0]; ring
  have heq :
      (J.fDev / S ^ 2) * (S * J.fDev + (J.uJac - J.f3 / 2) ^ 2 + J.wJac) =
        (1 / 4) * S * J.fDev - (1 / 3) * J.f3 ^ 2 + (J.f3 ^ 2 / S ^ 2) * J.fDev +
          J.f3 ^ 4 / S ^ 3 := by
    rw [← haEff_eq, ← hgen, hdim4]
  have hmul :
      J.fDev * (2 * J.uJac ^ 2 + 2 * J.wJac -
          ((1 / 2) * S ^ 3 - 2 * S * J.fDev - (3 / 2) * J.f3 ^ 2)) = 0 := by
    have hid :
        J.fDev * (2 * J.uJac ^ 2 + 2 * J.wJac -
            ((1 / 2) * S ^ 3 - 2 * S * J.fDev - (3 / 2) * J.f3 ^ 2)) =
          2 * S ^ 2 *
            ((J.fDev / S ^ 2) * (S * J.fDev + (J.uJac - J.f3 / 2) ^ 2 + J.wJac) -
              ((1 / 4) * S * J.fDev - (1 / 3) * J.f3 ^ 2 +
                (J.f3 ^ 2 / S ^ 2) * J.fDev + J.f3 ^ 4 / S ^ 3)) +
            2 * J.f3 *
              (J.fDev * J.uJac -
                J.f3 * ((1 / 3) * S ^ 2 - J.f3 ^ 2 / S - (3 / 2) * J.fDev)) := by
      generalize J.uJac = uj, J.wJac = wj, J.f3 = f30, J.fDev = fd0
      field_simp [hS0]
      ring
    rw [hid, sub_eq_zero.mpr heq, sub_eq_zero.mpr huJac_mul]
    ring
  linarith [(mul_eq_zero.mp hmul).resolve_left hf_ne]

/-- Unconditional 4D Hankel discriminant inequality (`n = 4`, `0 < S`, all `fDev ≥ 0`):
`s (1 / 3 - s - (3 / 2) x)² ≤ x² (1 / 4 - x - (3 / 4) s)`. -/
theorem hankel_discriminant_dim4 {S : ℝ} (J : CSCMinimalHypersurfaceJet 4 S) (hS : 0 < S) :
    (J.f3 ^ 2 / S ^ 3) * (1 / 3 - J.f3 ^ 2 / S ^ 3 - (3 / 2) * (J.fDev / S ^ 2)) ^ 2 ≤
      (J.fDev / S ^ 2) ^ 2 * (1 / 4 - J.fDev / S ^ 2 - (3 / 4) * (J.f3 ^ 2 / S ^ 3)) := by
  have hS0 : S ≠ 0 := ne_of_gt hS
  have hS3_pos : 0 < S ^ 3 := pow_pos hS 3
  have hpin := J.x_mul_uTilde_eq_dim4 hS
  have hsig_sq : J.sigmaNorm ^ 2 = J.f3 ^ 2 / S ^ 3 := by
    unfold sigmaNorm f3Sign
    have hs32_sq : (S * Real.sqrt S) ^ 2 = S ^ 3 := by
      rw [mul_pow, Real.sq_sqrt (le_of_lt hS)]; ring
    rw [div_pow, hs32_sq, mul_pow]
    split_ifs <;> ring
  have huT_sq : J.uTilde ^ 2 = J.uJac ^ 2 / S ^ 3 := by
    unfold uTilde f3Sign
    have hs32_sq : (S * Real.sqrt S) ^ 2 = S ^ 3 := by
      rw [mul_pow, Real.sq_sqrt (le_of_lt hS)]; ring
    rw [div_pow, hs32_sq, mul_pow]
    split_ifs <;> ring
  have hsq_eq :
      (J.f3 ^ 2 / S ^ 3) * (1 / 3 - J.f3 ^ 2 / S ^ 3 - (3 / 2) * (J.fDev / S ^ 2)) ^ 2 =
        (J.fDev / S ^ 2) ^ 2 * (J.uJac ^ 2 / S ^ 3) := by
    calc
      (J.f3 ^ 2 / S ^ 3) * (1 / 3 - J.f3 ^ 2 / S ^ 3 - (3 / 2) * (J.fDev / S ^ 2)) ^ 2
          = (J.sigmaNorm * (1 / 3 - J.f3 ^ 2 / S ^ 3 - (3 / 2) * (J.fDev / S ^ 2))) ^ 2 := by
            rw [mul_pow, hsig_sq]
      _ = ((J.fDev / S ^ 2) * J.uTilde) ^ 2 := by rw [← hpin]
      _ = (J.fDev / S ^ 2) ^ 2 * (J.uJac ^ 2 / S ^ 3) := by rw [mul_pow, huT_sq]
  have hjac := J.jacobi_uJac_wJac_bound (by decide : 4 ≤ 4) hS
  push_cast at hjac
  have hu_le : J.uJac ^ 2 / S ^ 3 ≤ 1 / 4 - J.fDev / S ^ 2 - (3 / 4) * (J.f3 ^ 2 / S ^ 3) := by
    have h2u : 2 * J.uJac ^ 2 ≤ (1 / 2) * S ^ 3 - 2 * S * J.fDev - (3 / 2) * J.f3 ^ 2 := by
      have hw := J.wJac_nonneg
      linarith only [hjac, hw]
    rw [div_le_iff₀ hS3_pos]
    have hrw : (1 / 4 - J.fDev / S ^ 2 - (3 / 4) * (J.f3 ^ 2 / S ^ 3)) * S ^ 3 =
        (1 / 2) * ((1 / 2) * S ^ 3 - 2 * S * J.fDev - (3 / 2) * J.f3 ^ 2) := by
      field_simp [hS0]; ring
    linarith only [h2u, hrw]
  rw [hsq_eq]
  exact mul_le_mul_of_nonneg_left hu_le (sq_nonneg _)

/-! ## Harmonic 4-Tensor Orthogonal Decomposition on `(Fin n)⁴` -/

/-- Exact normalized residual projection ratio `θ_ψ(μ) ∈ [0, 1]` satisfying
`phiStarMuSq μ = thetaPsi μ * (fDev / S²)` unconditionally across all degenerate cases
(`fDev = 0`, `fDev > 0 ∧ psiMuSq μ = 0`, and `psiMuSq μ > 0`). -/
noncomputable def thetaPsi {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S) (μ : ℝ) : ℝ :=
  if J.fDev = 0 then 0
  else if J.psiMuSq μ = 0 then 1
  else J.wJac / ((J.aEff + (1 - μ) * J.f3) ^ 2 + J.wJac)

/-- Unconditional properties of `thetaPsi`: range `[0, 1]`, exact factorization of `phiStarMuSq`,
upper-bound monotonicity against any `Wub ≥ wJac`, and exact `(psiMuSq, phiVec)` contractions. -/
theorem thetaPsi_spec {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S)
    (hn : 0 < n) (hS : 0 < S) (μ : ℝ) :
    (0 ≤ J.thetaPsi μ ∧ J.thetaPsi μ ≤ 1) ∧
    (J.phiStarMuSq μ = J.thetaPsi μ * (J.fDev / S ^ 2)) ∧
    (∀ Wub : ℝ, J.wJac ≤ Wub →
      ((J.aEff + (1 - μ) * J.f3) ^ 2 + Wub) * J.thetaPsi μ ≤ Wub) ∧
    (S ^ 2 * J.psiMuSq μ = J.fDev * ((J.aEff + (1 - μ) * J.f3) ^ 2 + J.wJac)) := by
  have hS0 : S ≠ 0 := ne_of_gt hS
  rcases eq_or_lt_of_le J.fDev_nonneg with hf0 | hf_pos
  · have hth0 : J.thetaPsi μ = 0 := by unfold thetaPsi; simp [← hf0]
    have hphi_le := J.phiStarMuSq_le μ
    rw [← hf0] at hphi_le
    have hphi0 : J.phiStarMuSq μ = 0 :=
      le_antisymm (by simpa using hphi_le) (J.phiStarMuSq_nonneg μ)
    have ha0 : ∀ i : Fin n, J.aVec i = 0 := by
      intro i
      have hle : (J.aVec i) ^ 2 ≤ J.fDev :=
        Finset.single_le_sum (f := fun j : Fin n => (J.aVec j) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      rw [← hf0] at hle
      exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
    have hpsi0 : J.psiMuSq μ = 0 := by
      set c_q : ℝ := (1 - μ) * (J.f3 ^ 2 / S ^ 2) + S / (n : ℝ)
      have hq : ∀ i : Fin n,
          J.qMuVec μ i = c_q * J.lam i + ((1 - μ) * J.f3 / (n : ℝ)) := by
        intro i
        have hlam2 : (J.lam i) ^ 2 = (J.f3 / S) * J.lam i + S / (n : ℝ) := by
          have hi := ha0 i; unfold aVec at hi; linarith only [hi]
        dsimp only [c_q]
        unfold qMuVec
        calc
          (J.lam i) ^ 3 - μ * (J.f3 / S) * (J.lam i) ^ 2
              = (J.lam i - μ * (J.f3 / S)) * (J.lam i) ^ 2 := by ring
          _ = (J.lam i - μ * (J.f3 / S)) * ((J.f3 / S) * J.lam i + S / (n : ℝ)) := by rw [hlam2]
          _ = (J.f3 / S) * (J.lam i) ^ 2 + (S / (n : ℝ) - μ * (J.f3 ^ 2 / S ^ 2)) * J.lam i -
                μ * (J.f3 / S) * (S / (n : ℝ)) := by ring
          _ = ((1 - μ) * (J.f3 ^ 2 / S ^ 2) + S / (n : ℝ)) * J.lam i +
                ((1 - μ) * J.f3 / (n : ℝ)) := by
            rw [hlam2]; field_simp [hS0]; ring
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
      have hsum_q : (∑ j : Fin n, J.qMuVec μ j) = (1 - μ) * J.f3 := by
        simp_rw [hq]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, J.minimal_trace]
        simp only [mul_zero, zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        field_simp [hn0]
      have hlam_q : (∑ j : Fin n, J.lam j * J.qMuVec μ j) = c_q * S := by
        have hrw : ∀ j : Fin n, J.lam j * J.qMuVec μ j =
            c_q * (J.lam j) ^ 2 + ((1 - μ) * J.f3 / (n : ℝ)) * J.lam j := by
          intro j; rw [hq j]; ring
        simp_rw [hrw]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, J.norm_sq, J.minimal_trace]
        ring
      have hpsi_vec0 : ∀ i : Fin n, J.psiMuVec μ i = 0 := by
        intro i
        unfold psiMuVec
        rw [hq i, hsum_q, hlam_q]
        field_simp [hn0, hS0]; ring
      unfold psiMuSq
      simp [hpsi_vec0]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hth0]; exact ⟨le_rfl, zero_le_one⟩
    · rw [hphi0, hth0, ← hf0]; ring
    · intro Wub hW; rw [hth0]; simpa using le_trans J.wJac_nonneg hW
    · rw [hpsi0, ← hf0]; ring
  · have hf_ne : J.fDev ≠ 0 := ne_of_gt hf_pos
    have haEff : J.aEff = J.aTilde := by
      unfold aEff uJac; simp only [hf_ne, ↓reduceIte]; ring
    have hwEq : J.wJac = (1 / J.fDev) * (∑ i : Fin n, (J.bTilde i) ^ 2) := by
      unfold wJac; simp only [hf_ne, ↓reduceIte]
    have hb_orth : (∑ i : Fin n, J.aVec i * J.bTilde i) = 0 := by
      have hlam2a : (∑ i : Fin n, (J.lam i) ^ 2 * J.aVec i) = J.fDev := by
        have hs : (∑ i : Fin n, (J.lam i) ^ 2 * J.aVec i) =
            J.fDev + (J.f3 / S) * (∑ i : Fin n, J.lam i * J.aVec i) +
              (S / (n : ℝ)) * (∑ i : Fin n, J.aVec i) := by
          unfold fDev aVec
          simp only [← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [hs, J.sum_lam_mul_aVec_eq_zero hS, J.sum_aVec_eq_zero hn]; ring
      have hexp :
          (∑ i : Fin n, J.aVec i * J.bTilde i) =
            S * (∑ i : Fin n, J.lam i * (J.aVec i) ^ 2) -
              J.fDev * (∑ i : Fin n, J.lam i * J.aVec i) -
              J.aTilde * J.fDev := by
        unfold bTilde fDev
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hexp, J.sum_lam_mul_aVec_eq_zero hS]
      unfold aTilde
      field_simp [hf_ne]; ring
    set V : ℝ := J.aEff + (1 - μ) * J.f3
    have hV_aT : J.aTilde + (1 - μ) * J.f3 = V := by dsimp only [V]; rw [haEff]
    have hS2_psiSq : S ^ 2 * J.psiMuSq μ = J.fDev * (V ^ 2 + J.wJac) := by
      have hsum : S ^ 2 * J.psiMuSq μ = ∑ i : Fin n, (S * J.psiMuVec μ i) ^ 2 := by
        unfold psiMuSq; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [hsum]
      simp_rw [J.mul_psiMuVec_eq hn hS hf_pos μ, hV_aT]
      have hexp :
          (∑ i : Fin n, (V * J.aVec i + J.bTilde i) ^ 2) =
            V ^ 2 * J.fDev + 2 * V * (∑ i : Fin n, J.aVec i * J.bTilde i) +
              (∑ i : Fin n, (J.bTilde i) ^ 2) := by
        unfold fDev
        simp only [add_sq, Finset.sum_add_distrib, Finset.mul_sum]
        refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) rfl
        · refine Finset.sum_congr rfl fun i _ => by ring
        · refine Finset.sum_congr rfl fun i _ => by ring
      rw [hexp, hb_orth, hwEq]
      field_simp [hf_ne]; ring
    have hS2_inner :
        S ^ 2 * (∑ i : Fin n, J.phiVec i * J.psiMuVec μ i) = J.fDev * V := by
      have hsum :
          S ^ 2 * (∑ i : Fin n, J.phiVec i * J.psiMuVec μ i) =
            ∑ i : Fin n, J.aVec i * (S * J.psiMuVec μ i) := by
        unfold phiVec; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by field_simp [hS0]
      rw [hsum]
      simp_rw [J.mul_psiMuVec_eq hn hS hf_pos μ, hV_aT]
      have hexp :
          (∑ i : Fin n, J.aVec i * (V * J.aVec i + J.bTilde i)) =
            V * J.fDev + (∑ i : Fin n, J.aVec i * J.bTilde i) := by
        rw [show J.fDev = ∑ i : Fin n, (J.aVec i) ^ 2 by rfl]
        simp only [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hexp, hb_orth]; ring
    by_cases hpsi : J.psiMuSq μ = 0
    · have hVW0 : V ^ 2 + J.wJac = 0 := by
        have h0 : J.fDev * (V ^ 2 + J.wJac) = 0 := by rw [← hS2_psiSq, hpsi, mul_zero]
        exact (mul_eq_zero.mp h0).resolve_left hf_ne
      have hV0 : V = 0 :=
        sq_eq_zero_iff.mp (le_antisymm (by linarith [hVW0, J.wJac_nonneg]) (sq_nonneg _))
      have hth1 : J.thetaPsi μ = 1 := by unfold thetaPsi; simp [hf_ne, hpsi]
      have hphi_eq : J.phiStarMuSq μ = J.fDev / S ^ 2 := by
        unfold phiStarMuSq phiStarMuVec; simp [hpsi, J.sum_phiVec_sq_eq]
      refine ⟨?_, ?_, ?_, hS2_psiSq⟩
      · rw [hth1]; exact ⟨zero_le_one, le_rfl⟩
      · rw [hphi_eq, hth1]; ring
      · intro Wub _; rw [hV0, hth1]; linarith
    · have hpsi_pos : 0 < J.psiMuSq μ :=
        lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hpsi)
      have hVW_pos : 0 < V ^ 2 + J.wJac := by
        have hpos : 0 < J.fDev * (V ^ 2 + J.wJac) := by
          rw [← hS2_psiSq]; exact mul_pos (sq_pos_of_pos hS) hpsi_pos
        exact pos_of_mul_pos_right hpos (le_of_lt hf_pos)
      have hVW0 : V ^ 2 + J.wJac ≠ 0 := ne_of_gt hVW_pos
      have hth_eq : J.thetaPsi μ = J.wJac / (V ^ 2 + J.wJac) := by
        unfold thetaPsi; simp [hf_ne, hpsi]; rfl
      refine ⟨?_, ?_, ?_, hS2_psiSq⟩
      · rw [hth_eq]
        exact ⟨div_nonneg J.wJac_nonneg (le_of_lt hVW_pos),
          (div_le_one hVW_pos).mpr (by linarith [sq_nonneg V])⟩
      · unfold phiStarMuSq phiStarMuVec
        simp only [hpsi, ↓reduceIte]
        set c := (∑ j : Fin n, J.phiVec j * J.psiMuVec μ j) / J.psiMuSq μ
        have horth :
            (∑ i : Fin n, (J.phiVec i - c * J.psiMuVec μ i) ^ 2) =
              J.fDev / S ^ 2 -
                (∑ j : Fin n, J.phiVec j * J.psiMuVec μ j) ^ 2 / J.psiMuSq μ := by
          have hexp :
              (∑ i : Fin n, (J.phiVec i - c * J.psiMuVec μ i) ^ 2) =
                (∑ i : Fin n, (J.phiVec i) ^ 2) -
                  2 * c * (∑ i : Fin n, J.phiVec i * J.psiMuVec μ i) +
                  c ^ 2 * J.psiMuSq μ := by
            unfold psiMuSq
            simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
            refine congrArg₂ (· + ·) (congrArg₂ (· - ·) rfl ?_) ?_
            · refine Finset.sum_congr rfl fun i _ => by ring
            · refine Finset.sum_congr rfl fun i _ => by ring
          rw [hexp, J.sum_phiVec_sq_eq]; dsimp only [c]; field_simp [hpsi]; ring
        rw [horth, hth_eq]
        have hpsi_eq : J.psiMuSq μ = J.fDev * (V ^ 2 + J.wJac) / S ^ 2 := by
          rw [← hS2_psiSq]; field_simp [hS0]
        have hinner_eq : (∑ j : Fin n, J.phiVec j * J.psiMuVec μ j) = J.fDev * V / S ^ 2 := by
          rw [← hS2_inner]; field_simp [hS0]
        rw [hpsi_eq, hinner_eq]
        field_simp [hS0, hf_ne, hVW0]; ring
      · intro Wub hW
        rw [hth_eq]
        have hdiff : Wub - (V ^ 2 + Wub) * (J.wJac / (V ^ 2 + J.wJac)) =
            V ^ 2 * (Wub - J.wJac) / (V ^ 2 + J.wJac) := by
          field_simp [hVW0]; ring
        have hnn : 0 ≤ V ^ 2 * (Wub - J.wJac) / (V ^ 2 + J.wJac) :=
          div_nonneg (mul_nonneg (sq_nonneg V) (by linarith only [hW])) (le_of_lt hVW_pos)
        linarith only [hdiff, hnn]

/-- Semi-trivial totally symmetric 4-tensor `Y(v)_{ijkl} = (S / 3) Sym(v ⊗ g)` associated to any
vector `v : Fin n → ℝ` (recovering `J.tensorY` at `v = J.lam`). -/
noncomputable def tensorYVec {n : ℕ} (S : ℝ) (v : Fin n → ℝ) (i j k l : Fin n) : ℝ :=
  (1 / 3) *
    ((S * ((v i * kroneckerReal i j) * (1 * kroneckerReal k l) +
        (1 * kroneckerReal i j) * (v k * kroneckerReal k l))) +
      (S * ((v i * kroneckerReal i k) * (1 * kroneckerReal j l) +
        (1 * kroneckerReal i k) * (v j * kroneckerReal j l))) +
      (S * ((v i * kroneckerReal i l) * (1 * kroneckerReal k j) +
        (1 * kroneckerReal i l) * (v k * kroneckerReal k j))))

/-- Semi-trivial 4-tensor `Y(ψ_μ)` along the projected cubic-gradient direction `ψ_μ`. -/
noncomputable def tensorYPsi {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S) (μ : ℝ)
    (i j k l : Fin n) : ℝ :=
  tensorYVec S (J.psiMuVec μ) i j k l

/-- Total symmetry of `tensorYVec S v` under adjacent index transpositions. -/
theorem tensorYVec_symm_all {n : ℕ} (S : ℝ) (v : Fin n → ℝ) :
    (∀ i j k l : Fin n, tensorYVec S v i j k l = tensorYVec S v j i k l) ∧
    (∀ i j k l : Fin n, tensorYVec S v i j k l = tensorYVec S v i k j l) ∧
    (∀ i j k l : Fin n, tensorYVec S v i j k l = tensorYVec S v i j l k) := by
  have hvk : ∀ a b : Fin n, v a * kroneckerReal a b = v b * kroneckerReal b a := by
    intro a b; unfold kroneckerReal
    by_cases h : a = b
    · subst h; rfl
    · have h' : b ≠ a := fun hba => h hba.symm; simp [h, h']
  refine ⟨?_, ?_, ?_⟩
  · intro i j k l; unfold tensorYVec
    rw [hvk i j, kroneckerReal_comm i j, hvk i k, hvk j k, kroneckerReal_comm i k,
      kroneckerReal_comm j k, hvk i l, hvk j l, kroneckerReal_comm i l, kroneckerReal_comm j l]
    ring
  · intro i j k l; unfold tensorYVec
    rw [hvk j k, kroneckerReal_comm j k]
    ring
  · intro i j k l; unfold tensorYVec
    rw [hvk k l, kroneckerReal_comm k l, hvk j k, hvk j l, kroneckerReal_comm j k,
      kroneckerReal_comm j l]
    ring

/-- Universal contraction of any totally symmetric 4-tensor `T` against `tensorYVec S v`. -/
theorem sum4_mul_tensorYVec {n : ℕ} (S : ℝ) (v : Fin n → ℝ)
    (T : Fin n → Fin n → Fin n → Fin n → ℝ)
    (h12 : ∀ i j k l, T i j k l = T j i k l)
    (h23 : ∀ i j k l, T i j k l = T i k j l)
    (h34 : ∀ i j k l, T i j k l = T i j l k) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, T i j k l * tensorYVec S v i j k l) =
      2 * S * (∑ i : Fin n, v i * (∑ k : Fin n, T i i k k)) := by
  let F : Fin n → Fin n → Fin n → Fin n → ℝ := fun a b c d =>
    S * ((v a * kroneckerReal a b) * ((1 : ℝ) * kroneckerReal c d) +
      ((1 : ℝ) * kroneckerReal a b) * (v c * kroneckerReal c d))
  have havg :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, T i j k l * tensorYVec S v i j k l) =
        ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, T i j k l * F i j k l :=
    sum4_symm_mul_pair_avg T F h23 h34
  rw [havg]
  have hexp :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, T i j k l * F i j k l) =
        S * ((∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
              T i j k l * ((v i * kroneckerReal i j) * ((1 : ℝ) * kroneckerReal k l))) +
            (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
              T i j k l * (((1 : ℝ) * kroneckerReal i j) * (v k * kroneckerReal k l)))) := by
    dsimp only [F]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  rw [hexp, sum4_mul_diag_pair T v (fun _ => 1), sum4_mul_diag_pair T (fun _ => 1) v]
  have hsym_diag : ∀ i k : Fin n, T i i k k = T k k i i := by
    intro i k
    calc T i i k k = T i k i k := h23 i i k k
      _ = T k i i k := h12 i k i k
      _ = T k i k i := h34 k i i k
      _ = T k k i i := h23 k i k i
  have hswap :
      (∑ i : Fin n, ∑ k : Fin n, (1 : ℝ) * v k * T i i k k) =
        ∑ i : Fin n, v i * (∑ k : Fin n, T i i k k) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by rw [hsym_diag i k]; ring
  have h1 :
      (∑ i : Fin n, ∑ k : Fin n, v i * (1 : ℝ) * T i i k k) =
        ∑ i : Fin n, v i * (∑ k : Fin n, T i i k k) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [h1, hswap]
  ring

set_option maxHeartbeats 600000 in
/-- Complete table of 4-tensor contractions against `J.tensorYPsi μ` at a critical point
`∀ k, ∑_i q_{μ, i} h_{iik} = 0`. -/
theorem fourth_order_contractions_YPsi {n : ℕ} {S : ℝ}
    (J : CSCMinimalHypersurfaceJet n S) (hn : 0 < n) (hS : 0 < S) (μ : ℝ)
    (b : Fin n → ℝ)
    (hGrad : ∀ k : Fin n, ∑ i : Fin n, J.qMuVec μ i * J.h3 i i k = 0) :
    ((∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        tensorI4 i j k l * J.tensorYPsi μ i j k l) = 0) ∧
    ((∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        J.tensorY i j k l * J.tensorYPsi μ i j k l) = 0) ∧
    ((∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        (J.tensorYPsi μ i j k l) ^ 2) =
      (2 * ((n : ℝ) + 4) / 3) * S ^ 2 * J.psiMuSq μ) ∧
    ((∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        J.u4 i j k l * J.tensorYPsi μ i j k l) = 0) ∧
    ((∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        J.tensorV b i j k l * J.tensorYPsi μ i j k l) = 0) ∧
    ((∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        J.symTensorZ i j k l * J.tensorYPsi μ i j k l) =
      (4 / 3) * J.fDev * (J.aEff + (1 - μ) * J.f3)) ∧
    ((∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        J.symTensorX i j k l * J.tensorYPsi μ i j k l) =
      (8 / 3) * (J.fDev / S) * (J.aEff * (J.aEff + (1 - μ) * J.f3) + J.wJac)) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
  have hS0 : S ≠ 0 := ne_of_gt hS
  have hpsi_sum : (∑ i : Fin n, J.psiMuVec μ i) = 0 := by
    unfold psiMuVec
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, J.minimal_trace, mul_zero, sub_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn0]; ring
  have hpsi_lam : (∑ i : Fin n, J.lam i * J.psiMuVec μ i) = 0 := by
    have hexp :
        (∑ i : Fin n, J.lam i * J.psiMuVec μ i) =
          (∑ i : Fin n, J.lam i * J.qMuVec μ i) -
            ((∑ j : Fin n, J.qMuVec μ j) / (n : ℝ)) * (∑ i : Fin n, J.lam i) -
            ((∑ j : Fin n, J.lam j * J.qMuVec μ j) / S) * (∑ i : Fin n, (J.lam i) ^ 2) := by
      unfold psiMuVec
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hexp, J.minimal_trace, J.norm_sq]
    field_simp [hS0]; ring
  have hpsi_h3 : ∀ k : Fin n, (∑ i : Fin n, J.psiMuVec μ i * J.h3 i i k) = 0 := by
    intro k
    have hexp :
        (∑ i : Fin n, J.psiMuVec μ i * J.h3 i i k) =
          (∑ i : Fin n, J.qMuVec μ i * J.h3 i i k) -
            ((∑ j : Fin n, J.qMuVec μ j) / (n : ℝ)) * (∑ i : Fin n, J.h3 i i k) -
            ((∑ j : Fin n, J.lam j * J.qMuVec μ j) / S) * (∑ i : Fin n, J.lam i * J.h3 i i k) := by
      unfold psiMuVec
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hexp, hGrad k, J.minimal_covariant_first k, J.const_scalar_first k]
    ring
  have hkr2 : ∀ a c : Fin n, kroneckerReal a c * kroneckerReal a c = kroneckerReal a c := by
    intro a c; unfold kroneckerReal; split_ifs <;> norm_num
  have hvk : ∀ (v : Fin n → ℝ) (a c : Fin n),
      v c * kroneckerReal c a = v a * kroneckerReal a c := by
    intro v a c; unfold kroneckerReal
    by_cases h : c = a
    · subst h; rfl
    · have h' : a ≠ c := fun hac => h hac.symm; simp [h, h']
  have hsum_kr : ∀ i : Fin n, (∑ k : Fin n, kroneckerReal i k) = 1 := by
    intro i
    simpa using sum_kroneckerReal_mul i (fun _ => (1 : ℝ))
  -- 1. ⟨I₄, Y(ψ_μ)⟩ = 0
  have hI_sym :
      (∀ i j k l : Fin n, tensorI4 i j k l = tensorI4 j i k l) ∧
      (∀ i j k l : Fin n, tensorI4 i j k l = tensorI4 i k j l) ∧
      (∀ i j k l : Fin n, tensorI4 i j k l = tensorI4 i j l k) := by
    refine ⟨?_, ?_, ?_⟩ <;> (intro i j k l; unfold tensorI4)
    · rw [kroneckerReal_comm i j, kroneckerReal_comm i k, kroneckerReal_comm j k,
        kroneckerReal_comm i l, kroneckerReal_comm j l]; ring
    · rw [kroneckerReal_comm j k]; ring
    · rw [kroneckerReal_comm k l, kroneckerReal_comm j k, kroneckerReal_comm j l]; ring
  have hI_YPsi :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          tensorI4 i j k l * J.tensorYPsi μ i j k l) = 0 := by
    unfold tensorYPsi
    rw [sum4_mul_tensorYVec S (J.psiMuVec μ) tensorI4 hI_sym.1 hI_sym.2.1 hI_sym.2.2]
    have hdiag : ∀ i : Fin n, (∑ k : Fin n, tensorI4 i i k k) = ((n : ℝ) + 2) / 3 := by
      intro i
      have hpt : ∀ k : Fin n, tensorI4 i i k k = (1 / 3) * (1 + 2 * kroneckerReal i k) := by
        intro k; unfold tensorI4
        simp only [kroneckerReal_self, hkr2 i k]; ring
      simp_rw [hpt, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_kr i]
      simp; ring
    simp_rw [hdiag, ← Finset.sum_mul, hpsi_sum]
    ring
  -- 2. ⟨Y(λ), Y(ψ_μ)⟩ = 0
  rcases J.tensorY_symm_all with ⟨hY12, hY23, hY34⟩
  have hY_YPsi :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          J.tensorY i j k l * J.tensorYPsi μ i j k l) = 0 := by
    unfold tensorYPsi
    rw [sum4_mul_tensorYVec S (J.psiMuVec μ) J.tensorY hY12 hY23 hY34]
    have hdiag : ∀ i : Fin n, (∑ k : Fin n, J.tensorY i i k k) = (S / 3) * ((n : ℝ) + 4) * J.lam i := by
      intro i
      have hpt : ∀ k : Fin n,
          J.tensorY i i k k = (S / 3) * (J.lam i + J.lam k + 4 * J.lam i * kroneckerReal i k) := by
        intro k; unfold tensorY
        simp only [kroneckerReal_self, mul_one]
        rw [hvk J.lam i k]
        have hk2 := hkr2 i k
        linear_combination (4 * S / 3) * J.lam i * hk2
      simp_rw [hpt, ← Finset.mul_sum, Finset.sum_add_distrib, J.minimal_trace, ← Finset.mul_sum,
        hsum_kr i]
      simp; ring
    have hrw : (∑ i : Fin n, J.psiMuVec μ i * (∑ k : Fin n, J.tensorY i i k k)) =
        ((S / 3) * ((n : ℝ) + 4)) * (∑ i : Fin n, J.lam i * J.psiMuVec μ i) := by
      simp_rw [hdiag]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hrw, hpsi_lam]; ring
  -- 3. ‖Y(ψ_μ)‖² = (2 (n + 4) / 3) S² |ψ_μ|²
  rcases tensorYVec_symm_all S (J.psiMuVec μ) with ⟨hYP12, hYP23, hYP34⟩
  have hYPsi_sq :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          (J.tensorYPsi μ i j k l) ^ 2) =
        (2 * ((n : ℝ) + 4) / 3) * S ^ 2 * J.psiMuSq μ := by
    simp_rw [sq]
    unfold tensorYPsi
    rw [sum4_mul_tensorYVec S (J.psiMuVec μ) (tensorYVec S (J.psiMuVec μ)) hYP12 hYP23 hYP34]
    have hdiag : ∀ i : Fin n,
        (∑ k : Fin n, tensorYVec S (J.psiMuVec μ) i i k k) =
          (S / 3) * ((n : ℝ) + 4) * J.psiMuVec μ i := by
      intro i
      have hpt : ∀ k : Fin n,
          tensorYVec S (J.psiMuVec μ) i i k k =
            (S / 3) * (J.psiMuVec μ i + J.psiMuVec μ k +
              4 * J.psiMuVec μ i * kroneckerReal i k) := by
        intro k; unfold tensorYVec
        simp only [kroneckerReal_self, mul_one, one_mul]
        rw [hvk (J.psiMuVec μ) i k, kroneckerReal_comm k i]
        have hk2 := hkr2 i k
        linear_combination (4 * S / 3) * J.psiMuVec μ i * hk2
      simp_rw [hpt, ← Finset.mul_sum, Finset.sum_add_distrib, hpsi_sum, ← Finset.mul_sum,
        hsum_kr i]
      simp; ring
    simp_rw [hdiag]
    unfold psiMuSq
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  -- 4. ⟨u₄, Y(ψ_μ)⟩ = 0
  have hu_YPsi :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          J.u4 i j k l * J.tensorYPsi μ i j k l) = 0 := by
    unfold tensorYPsi
    rw [sum4_mul_tensorYVec S (J.psiMuVec μ) J.u4 J.u4_symm_ij J.u4_symm_jk J.u4_symm_kl]
    have hdiag : ∀ i : Fin n, (∑ k : Fin n, J.u4 i i k k) = -((S - (n : ℝ)) / 2) * J.lam i := by
      intro i
      have hsym : ∀ k : Fin n, J.u4 i i k k = J.u4 k k i i := by
        intro k
        rw [J.u4_symm_jk i i k k, J.u4_symm_ij i k i k, J.u4_symm_kl k i i k, J.u4_symm_jk k i k i]
      simp_rw [hsym]
      simpa [kroneckerReal_self] using J.sum_u4_diag i i
    simp_rw [hdiag]
    have hexp :
        (∑ i : Fin n, J.psiMuVec μ i * (-((S - (n : ℝ)) / 2) * J.lam i)) =
          -((S - (n : ℝ)) / 2) * (∑ i : Fin n, J.lam i * J.psiMuVec μ i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hexp, hpsi_lam]; ring
  -- 5. ⟨V(b), Y(ψ_μ)⟩ = 0
  have hV_sym :
      (∀ i j k l : Fin n, J.tensorV b i j k l = J.tensorV b j i k l) ∧
      (∀ i j k l : Fin n, J.tensorV b i j k l = J.tensorV b i k j l) ∧
      (∀ i j k l : Fin n, J.tensorV b i j k l = J.tensorV b i j l k) := by
    refine ⟨?_, ?_, ?_⟩ <;> (intro i j k l; unfold tensorV)
    · rw [J.h3_perm_jki j k l, J.h3_perm_kij k l i, J.h3_perm_jik i j k, J.codazzi_symm_right l i j]; ring
    · rw [J.h3_perm_jik j k l, J.h3_perm_jki k l i, J.h3_perm_kij l i j, J.h3_perm_ikj i j k]; ring
    · rw [J.h3_perm_ikj j k l, J.h3_perm_jik k l i, J.h3_perm_jki l i j, J.h3_perm_kij i j k]; ring
  have hV_YPsi :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          J.tensorV b i j k l * J.tensorYPsi μ i j k l) = 0 := by
    unfold tensorYPsi
    rw [sum4_mul_tensorYVec S (J.psiMuVec μ) (J.tensorV b) hV_sym.1 hV_sym.2.1 hV_sym.2.2]
    have hdiag : ∀ i : Fin n, (∑ k : Fin n, J.tensorV b i i k k) = 2 * ∑ k : Fin n, b k * J.h3 i i k := by
      intro i
      have hpt : ∀ k : Fin n,
          J.tensorV b i i k k = 2 * (b i * J.h3 k k i + b k * J.h3 i i k) := by
        intro k; unfold tensorV
        rw [J.h3_perm_jik i k k, J.h3_perm_kij k k i, J.h3_perm_jki k i i, J.codazzi_symm_left k i k]; ring
      simp_rw [hpt, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
        J.minimal_covariant_first i]
      ring
    simp_rw [hdiag]
    have hcomm :
        (∑ i : Fin n, J.psiMuVec μ i * (2 * ∑ k : Fin n, b k * J.h3 i i k)) =
          2 * ∑ k : Fin n, b k * (∑ i : Fin n, J.psiMuVec μ i * J.h3 i i k) := by
      calc
        (∑ i : Fin n, J.psiMuVec μ i * (2 * ∑ k : Fin n, b k * J.h3 i i k))
            = ∑ i : Fin n, ∑ k : Fin n, 2 * b k * (J.psiMuVec μ i * J.h3 i i k) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun k _ => by ring
        _ = ∑ k : Fin n, ∑ i : Fin n, 2 * b k * (J.psiMuVec μ i * J.h3 i i k) := Finset.sum_comm
        _ = 2 * ∑ k : Fin n, b k * (∑ i : Fin n, J.psiMuVec μ i * J.h3 i i k) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [← Finset.mul_sum]; ring
    rw [hcomm]; simp_rw [hpsi_h3]; simp
  -- 6 & 7. ⟨Sym(Z), Y(ψ_μ)⟩ and ⟨Sym(X), Y(ψ_μ)⟩
  rcases J.symTensorXZ_symm_all with ⟨⟨hSZ12, hSZ23, hSZ34⟩, ⟨hSX12, hSX23, hSX34⟩⟩
  have hSZ_diag : ∀ i : Fin n, (∑ k : Fin n, J.symTensorZ i i k k) = (2 / 3) * (J.lam i) ^ 2 := by
    intro i
    have hpt : ∀ k : Fin n,
        J.symTensorZ i i k k =
          (1 / 3) * (J.lam i * J.lam k + 2 * (J.lam i) ^ 2 * kroneckerReal i k) := by
      intro k; unfold symTensorZ tensorZ
      simp only [kroneckerReal_self, mul_one]; rw [hvk J.lam i k]
      have hk2 := hkr2 i k
      linear_combination (2 / 3) * (J.lam i) ^ 2 * hk2
    simp_rw [hpt, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, J.minimal_trace,
      hsum_kr i]
    ring
  have hSX_diag : ∀ i : Fin n,
      (∑ k : Fin n, J.symTensorX i i k k) = (4 / 3) * J.lam i * J.aVec i := by
    intro i
    have hpt : ∀ k : Fin n,
        J.symTensorX i i k k =
          (1 / 3) * (J.lam i * J.aVec k + J.aVec i * J.lam k +
            4 * J.lam i * J.aVec i * kroneckerReal i k) := by
      intro k; unfold symTensorX tensorX
      simp only [kroneckerReal_self, mul_one]; rw [hvk J.aVec i k, hvk J.lam i k]
      have hk2 := hkr2 i k
      linear_combination (4 / 3) * J.lam i * J.aVec i * hk2
    simp_rw [hpt, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
      J.sum_aVec_eq_zero hn, J.minimal_trace, hsum_kr i]
    ring
  have hSZ_YPsi :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          J.symTensorZ i j k l * J.tensorYPsi μ i j k l) =
        (4 / 3) * J.fDev * (J.aEff + (1 - μ) * J.f3) := by
    unfold tensorYPsi
    rw [sum4_mul_tensorYVec S (J.psiMuVec μ) J.symTensorZ hSZ12 hSZ23 hSZ34]
    simp_rw [hSZ_diag]
    have hlam2_psi :
        (∑ i : Fin n, J.psiMuVec μ i * ((2 / 3) * (J.lam i) ^ 2)) =
          (2 / 3) * (∑ i : Fin n, J.aVec i * J.psiMuVec μ i) := by
      have hexp :
          (∑ i : Fin n, J.psiMuVec μ i * (J.lam i) ^ 2) =
            (∑ i : Fin n, J.aVec i * J.psiMuVec μ i) +
              (J.f3 / S) * (∑ i : Fin n, J.lam i * J.psiMuVec μ i) +
              (S / (n : ℝ)) * (∑ i : Fin n, J.psiMuVec μ i) := by
        unfold aVec
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      have hmul :
          (∑ i : Fin n, J.psiMuVec μ i * ((2 / 3) * (J.lam i) ^ 2)) =
            (2 / 3) * (∑ i : Fin n, J.psiMuVec μ i * (J.lam i) ^ 2) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [hmul, hexp, hpsi_lam, hpsi_sum]; ring
    rw [hlam2_psi]
    rcases eq_or_lt_of_le J.fDev_nonneg with hf0 | hf_pos
    · have ha0 : ∀ i : Fin n, J.aVec i = 0 := by
        intro i
        have hle : (J.aVec i) ^ 2 ≤ J.fDev :=
          Finset.single_le_sum (f := fun j : Fin n => (J.aVec j) ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
        rw [← hf0] at hle
        exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
      rw [← hf0]; simp [ha0]
    · have hf_ne : J.fDev ≠ 0 := ne_of_gt hf_pos
      have haEff : J.aEff = J.aTilde := by
        unfold aEff uJac; simp only [hf_ne, ↓reduceIte]; ring
      have hb_orth : (∑ i : Fin n, J.aVec i * J.bTilde i) = 0 := by
        have hexp :
            (∑ i : Fin n, J.aVec i * J.bTilde i) =
              S * (∑ i : Fin n, J.lam i * (J.aVec i) ^ 2) -
                J.fDev * (∑ i : Fin n, J.lam i * J.aVec i) - J.aTilde * J.fDev := by
          unfold bTilde fDev
          simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [hexp, J.sum_lam_mul_aVec_eq_zero hS]; unfold aTilde; field_simp [hf_ne]; ring
      have hmul :
          2 * S * ((2 / 3) * (∑ i : Fin n, J.aVec i * J.psiMuVec μ i)) =
            (4 / 3) * (∑ i : Fin n, J.aVec i * (S * J.psiMuVec μ i)) := by
        simp only [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [hmul]
      simp_rw [J.mul_psiMuVec_eq hn hS hf_pos μ]
      have hexp :
          (∑ i : Fin n, J.aVec i * ((J.aTilde + (1 - μ) * J.f3) * J.aVec i + J.bTilde i)) =
            (J.aTilde + (1 - μ) * J.f3) * J.fDev + (∑ i : Fin n, J.aVec i * J.bTilde i) := by
        rw [show J.fDev = ∑ i : Fin n, (J.aVec i) ^ 2 by rfl]
        simp only [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hexp, hb_orth, haEff]; ring
  have hSX_YPsi :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          J.symTensorX i j k l * J.tensorYPsi μ i j k l) =
        (8 / 3) * (J.fDev / S) * (J.aEff * (J.aEff + (1 - μ) * J.f3) + J.wJac) := by
    unfold tensorYPsi
    rw [sum4_mul_tensorYVec S (J.psiMuVec μ) J.symTensorX hSX12 hSX23 hSX34]
    simp_rw [hSX_diag]
    rcases eq_or_lt_of_le J.fDev_nonneg with hf0 | hf_pos
    · have ha0 : ∀ i : Fin n, J.aVec i = 0 := by
        intro i
        have hle : (J.aVec i) ^ 2 ≤ J.fDev :=
          Finset.single_le_sum (f := fun j : Fin n => (J.aVec j) ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
        rw [← hf0] at hle
        exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
      rw [← hf0]; simp [ha0]
    · have hf_ne : J.fDev ≠ 0 := ne_of_gt hf_pos
      have haEff : J.aEff = J.aTilde := by
        unfold aEff uJac; simp only [hf_ne, ↓reduceIte]; ring
      have hwEq : J.fDev * J.wJac = ∑ i : Fin n, (J.bTilde i) ^ 2 := by
        unfold wJac; simp only [hf_ne, ↓reduceIte]; field_simp [hf_ne]
      have hb_a : (∑ i : Fin n, J.aVec i * J.bTilde i) = 0 := by
        have hexp :
            (∑ i : Fin n, J.aVec i * J.bTilde i) =
              S * (∑ i : Fin n, J.lam i * (J.aVec i) ^ 2) -
                J.fDev * (∑ i : Fin n, J.lam i * J.aVec i) - J.aTilde * J.fDev := by
          unfold bTilde fDev
          simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [hexp, J.sum_lam_mul_aVec_eq_zero hS]; unfold aTilde; field_simp [hf_ne]; ring
      have hb_lam : (∑ i : Fin n, J.lam i * J.bTilde i) = 0 := by
        have hlam2a : (∑ i : Fin n, (J.lam i) ^ 2 * J.aVec i) = J.fDev := by
          have hs : (∑ i : Fin n, (J.lam i) ^ 2 * J.aVec i) =
              J.fDev + (J.f3 / S) * (∑ i : Fin n, J.lam i * J.aVec i) +
                (S / (n : ℝ)) * (∑ i : Fin n, J.aVec i) := by
            unfold fDev aVec
            simp only [← Finset.sum_add_distrib, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring
          rw [hs, J.sum_lam_mul_aVec_eq_zero hS, J.sum_aVec_eq_zero hn]; ring
        have hexp :
            (∑ i : Fin n, J.lam i * J.bTilde i) =
              S * (∑ i : Fin n, (J.lam i) ^ 2 * J.aVec i) -
                J.fDev * (∑ i : Fin n, (J.lam i) ^ 2) -
                J.aTilde * (∑ i : Fin n, J.lam i * J.aVec i) := by
          unfold bTilde
          simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [hexp, hlam2a, J.norm_sq, J.sum_lam_mul_aVec_eq_zero hS]; ring
      have hrew :
          2 * S * (∑ i : Fin n, J.psiMuVec μ i * ((4 / 3) * J.lam i * J.aVec i)) =
            (8 / (3 * S)) * (∑ i : Fin n, (S * J.psiMuVec μ i) * (S * J.lam i * J.aVec i)) := by
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by field_simp [hS0]; ring
      rw [hrew]
      have hlam_a : ∀ i : Fin n, S * J.lam i * J.aVec i =
          J.fDev * J.lam i + J.aTilde * J.aVec i + J.bTilde i := by
        intro i; unfold bTilde; ring
      simp_rw [J.mul_psiMuVec_eq hn hS hf_pos μ, hlam_a]
      set V : ℝ := J.aTilde + (1 - μ) * J.f3
      have hexp :
          (∑ i : Fin n, (V * J.aVec i + J.bTilde i) *
              (J.fDev * J.lam i + J.aTilde * J.aVec i + J.bTilde i)) =
            V * J.fDev * (∑ i : Fin n, J.lam i * J.aVec i) +
              V * J.aTilde * J.fDev +
              (V + J.aTilde) * (∑ i : Fin n, J.aVec i * J.bTilde i) +
              J.fDev * (∑ i : Fin n, J.lam i * J.bTilde i) +
              (∑ i : Fin n, (J.bTilde i) ^ 2) := by
        rw [show V * J.aTilde * J.fDev = V * J.aTilde * (∑ i : Fin n, (J.aVec i) ^ 2) by rfl]
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hexp, J.sum_lam_mul_aVec_eq_zero hS, hb_a, hb_lam, ← hwEq]
      dsimp only [V]
      rw [← haEff]
      field_simp [hS0]; ring
  exact ⟨hI_YPsi, hY_YPsi, hYPsi_sq, hu_YPsi, hV_YPsi, hSZ_YPsi, hSX_YPsi⟩

set_option maxHeartbeats 600000 in
/-- **Harmonic Fourth-Order Cauchy–Schwarz Inequality**:
projects `u₄`, `Sym(X)`, and `Sym(Z)` onto `span{I₄, Y(λ), Y(ψ_μ)}⊥` at any critical point
`∀ k, ∑_i q_{μ, i} h_{iik} = 0`, sharpening `dz`, `sxCoeff`, `c₀`, and `cs` simultaneously. -/
theorem harmonic_fourth_order_cauchy_schwarz {n : ℕ} {S : ℝ}
    (J : CSCMinimalHypersurfaceJet n S) (hn : 0 < n) (hnS : (n : ℝ) < S)
    (μ u vhat : ℝ)
    (hGrad : ∀ k : Fin n, ∑ i : Fin n, J.qMuVec μ i * J.h3 i i k = 0) :
    let t : ℝ := (S - (n : ℝ)) / S
    let τ : ℝ := (n : ℝ) / ((n : ℝ) + 4)
    let x : ℝ := J.fDev / S ^ 2
    let s : ℝ := J.f3 ^ 2 / S ^ 3
    let θ : ℝ := J.thetaPsi μ
    let sxHarm : ℝ :=
      min 2
        (2 / 3 + (8 / 3) * τ * (x + (J.aEff ^ 2 + J.wJac) / S ^ 3) +
          (8 / 3) * (1 - τ) * (μ - 1) ^ 2 * s * θ)
    let dzHarm : ℝ :=
      (2 - (n : ℝ) / ((n : ℝ) + 2) + 2 * τ * (x + s) + 2 * (1 - τ) * x * θ) / 3
    let hHarm : ℝ := τ * (J.aEff + J.f3) + (1 - τ) * (μ - 1) * θ * J.f3
    0 ≤
      3 * (J.termA - 2 * J.termB) + 4 * u * J.termA -
        (3 / 2 + 2 * (1 - τ) * t * u - u ^ 2 * sxHarm + 2 * u) * S * J.fDev -
        4 * u * J.f3 * (J.termC / S) +
        (((2 + 3 / (2 * (n : ℝ)) - (3 / 8) * (1 - τ)) * t -
          (1 + 3 / (n : ℝ) + 4 * u / (n : ℝ))) * t * S ^ 3) +
        (4 * vhat ^ 2 - (12 + 8 * u) * vhat) * (J.termD / (t * S ^ 2)) +
        (12 * vhat ^ 2 / (t ^ 2 * S ^ 4)) *
          (∑ i : Fin n, ∑ j : Fin n, (J.matB (fun k => J.lam k * J.vecD k) i j) ^ 2) -
        (1 / (S ^ 2 * dzHarm)) *
          (J.termC - (((1 / 2) * (1 - τ) * t * S) * J.f3 -
            (4 / 3) * u * (J.fDev / S) * hHarm)) ^ 2 := by
  intro t τ x s θ sxHarm dzHarm hHarm
  have hn_pos_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hn_pos_r
  have hnp4_pos : (0 : ℝ) < (n : ℝ) + 4 := by linarith only [hn_pos_r]
  have hnp4_ne : (n : ℝ) + 4 ≠ 0 := ne_of_gt hnp4_pos
  have hS : 0 < S := lt_trans hn_pos_r hnS
  have hS0 : S ≠ 0 := ne_of_gt hS
  have ht_pos : 0 < t := div_pos (by linarith only [hnS]) hS
  have ht0 : t ≠ 0 := ne_of_gt ht_pos
  rcases J.thetaPsi_spec hn hS μ with ⟨⟨hth0, hth1⟩, _, _, hS2_psiSq⟩
  have htau_0 : 0 ≤ τ := div_nonneg (le_of_lt hn_pos_r) (le_of_lt hnp4_pos)
  have h1mtau_eq : 1 - τ = 4 / ((n : ℝ) + 4) := by
    dsimp only [τ]; field_simp [hnp4_ne]; ring
  have h1mtau_0 : 0 ≤ 1 - τ := by rw [h1mtau_eq]; positivity
  have hx_nn : 0 ≤ x := div_nonneg J.fDev_nonneg (sq_nonneg S)
  have hs_nn : 0 ≤ s := div_nonneg (sq_nonneg _) (pow_nonneg (le_of_lt hS) 3)
  have hdz_pos : 0 < dzHarm := by
    dsimp only [dzHarm]
    have hrho1 : (n : ℝ) / ((n : ℝ) + 2) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have h1 : 0 ≤ 2 * τ * (x + s) := by positivity
    have h2 : 0 ≤ 2 * (1 - τ) * x * θ := mul_nonneg (mul_nonneg (by positivity) hx_nn) hth0
    linarith only [hrho1, h1, h2]
  have hS2dz_pos : 0 < S ^ 2 * dzHarm := mul_pos (sq_pos_of_pos hS) hdz_pos
  have hS2dz_ne : S ^ 2 * dzHarm ≠ 0 := ne_of_gt hS2dz_pos
  let b : Fin n → ℝ := fun l => J.lam l * J.vecD l / S ^ 2
  rcases J.fourth_order_contractions_XZY hn hS with ⟨_, _, _, hYY, huY, hXY, hZY⟩
  rcases J.fourth_order_contractions_u4_XZ hn hS with ⟨huZ, hXu⟩
  rcases J.fourth_order_contractions_V hS with ⟨hVY, hVZ, hXV, huV, hVV⟩
  have hSn_t : S - (n : ℝ) = t * S := by dsimp only [t]; field_simp [hS0]
  change (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.u4 i j k l * J.tensorY i j k l) =
    -t * S ^ 3 at huY
  change (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (J.tensorV b i j k l) ^ 2) =
    4 * t * J.termD / S ^ 2 +
      (12 / S ^ 4) * ∑ i : Fin n, ∑ j : Fin n, (J.matB (fun k => J.lam k * J.vecD k) i j) ^ 2 at hVV
  rcases J.fourth_order_contractions_symXZ hn hS with ⟨_, hSXZ, hSXX, hSXX_le⟩
  rcases J.fourth_order_contractions_tensorI4 hn hS b with
    ⟨_, _, huI, hXI, hYI, hVI, hSZ0_sq⟩
  rcases J.fourth_order_contractions_YPsi hn hS μ b hGrad with
    ⟨hI_YPsi, hY_YPsi, hYPsi_sq, hu_YPsi, hV_YPsi, hSZ_YPsi, hSX_YPsi⟩
  rcases J.tensorY_symm_all with ⟨_, hY23, hY34⟩
  have hV23 : ∀ i j k l : Fin n, J.tensorV b i j k l = J.tensorV b i k j l := by
    intro i j k l; unfold tensorV
    rw [J.h3_perm_jik j k l, J.h3_perm_jki k l i, J.h3_perm_kij l i j, J.h3_perm_ikj i j k]; ring
  have hV34 : ∀ i j k l : Fin n, J.tensorV b i j k l = J.tensorV b i j l k := by
    intro i j k l; unfold tensorV
    rw [J.h3_perm_ikj j k l, J.h3_perm_jik k l i, J.h3_perm_jki l i j, J.h3_perm_kij i j k]; ring
  have huSX :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.symTensorX i j k l * J.u4 i j k l) =
        -2 * J.termA + S * J.fDev + 2 * J.f3 * J.termC / S + 2 * t * S ^ 3 / (n : ℝ) := by
    calc
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.symTensorX i j k l * J.u4 i j k l)
          = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
              J.u4 i j k l * ((1 / 3) * (J.tensorX i j k l + J.tensorX i k j l + J.tensorX i l k j)) := by
              unfold symTensorX
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
                Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => mul_comm _ _
      _ = _ := (sum4_symm_mul_pair_avg J.u4 J.tensorX J.u4_symm_jk J.u4_symm_kl).trans <| by
              rw [← hXu]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
                Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => mul_comm _ _
  have huSZ :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.u4 i j k l * J.symTensorZ i j k l) =
        -J.termC := by
    unfold symTensorZ
    rw [sum4_symm_mul_pair_avg J.u4 J.tensorZ J.u4_symm_jk J.u4_symm_kl, huZ]
  have hSXY :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.symTensorX i j k l * J.tensorY i j k l) =
        (8 / 3) * S * J.fDev := by
    calc
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.symTensorX i j k l * J.tensorY i j k l)
          = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
              J.tensorY i j k l * ((1 / 3) * (J.tensorX i j k l + J.tensorX i k j l + J.tensorX i l k j)) := by
              unfold symTensorX
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
                Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => mul_comm _ _
      _ = _ := (sum4_symm_mul_pair_avg J.tensorY J.tensorX hY23 hY34).trans <| by
              rw [← hXY]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
                Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => mul_comm _ _
  have hSZY :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.symTensorZ i j k l * J.tensorY i j k l) =
        (4 / 3) * S * J.f3 := by
    calc
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.symTensorZ i j k l * J.tensorY i j k l)
          = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
              J.tensorY i j k l * ((1 / 3) * (J.tensorZ i j k l + J.tensorZ i k j l + J.tensorZ i l k j)) := by
              unfold symTensorZ
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
                Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => mul_comm _ _
      _ = _ := (sum4_symm_mul_pair_avg J.tensorY J.tensorZ hY23 hY34).trans <| by
              rw [← hZY]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
                Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => mul_comm _ _
  have hSXV :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.symTensorX i j k l * J.tensorV b i j k l) =
        4 * J.termD / S ^ 2 := by
    calc
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.symTensorX i j k l * J.tensorV b i j k l)
          = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
              J.tensorV b i j k l * ((1 / 3) * (J.tensorX i j k l + J.tensorX i k j l + J.tensorX i l k j)) := by
              unfold symTensorX
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
                Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => mul_comm _ _
      _ = _ := (sum4_symm_mul_pair_avg (J.tensorV b) J.tensorX hV23 hV34).trans <| by
              rw [← hXV]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
                Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => mul_comm _ _
  have hVSZ :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.tensorV b i j k l * J.symTensorZ i j k l) = 0 := by
    unfold symTensorZ
    rw [sum4_symm_mul_pair_avg (J.tensorV b) J.tensorZ hV23 hV34, hVZ]
  -- Define harmonic projections `ZH` and `XH` orthogonal to `{I₄, Y(λ), Y(ψ_μ)}`:
  set V : ℝ := J.aEff + (1 - μ) * J.f3
  set cY_Z : ℝ := (2 * J.f3) / (((n : ℝ) + 4) * S ^ 2)
  set cPsi_Z : ℝ :=
    if J.psiMuSq μ = 0 then 0 else (2 * J.fDev * V) / (((n : ℝ) + 4) * S ^ 2 * J.psiMuSq μ)
  set cY_X : ℝ := (4 * J.fDev) / (((n : ℝ) + 4) * S ^ 2)
  set cPsi_X : ℝ :=
    if J.psiMuSq μ = 0 then 0
    else (4 * J.fDev * (J.aEff * V + J.wJac)) / (((n : ℝ) + 4) * S ^ 3 * J.psiMuSq μ)
  let ZH : Fin n → Fin n → Fin n → Fin n → ℝ := fun i j k l =>
    J.symTensorZ0 i j k l - cY_Z * J.tensorY i j k l - cPsi_Z * J.tensorYPsi μ i j k l
  let XH : Fin n → Fin n → Fin n → Fin n → ℝ := fun i j k l =>
    J.symTensorX i j k l - cY_X * J.tensorY i j k l - cPsi_X * J.tensorYPsi μ i j k l
  -- Check exact coefficient-norm relations across all `psiMuSq` cases:
  have hZ0_Y :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          J.symTensorZ0 i j k l * J.tensorY i j k l) = (4 / 3) * S * J.f3 := by
    unfold symTensorZ0
    have hexp :
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
            (J.symTensorZ i j k l - (2 * S / ((n : ℝ) * ((n : ℝ) + 2))) * tensorI4 i j k l) *
              J.tensorY i j k l) =
          (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.symTensorZ i j k l * J.tensorY i j k l) -
            (2 * S / ((n : ℝ) * ((n : ℝ) + 2))) *
              (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.tensorY i j k l * tensorI4 i j k l) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    rw [hexp, hSZY, hYI]; ring
  have hZ0_YPsi :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          J.symTensorZ0 i j k l * J.tensorYPsi μ i j k l) = (4 / 3) * J.fDev * V := by
    unfold symTensorZ0
    have hexp :
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
            (J.symTensorZ i j k l - (2 * S / ((n : ℝ) * ((n : ℝ) + 2))) * tensorI4 i j k l) *
              J.tensorYPsi μ i j k l) =
          (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.symTensorZ i j k l * J.tensorYPsi μ i j k l) -
            (2 * S / ((n : ℝ) * ((n : ℝ) + 2))) *
              (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, tensorI4 i j k l * J.tensorYPsi μ i j k l) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    rw [hexp, hSZ_YPsi, hI_YPsi]; ring
  have hcPsiZ_norm :
      cPsi_Z * ((2 * ((n : ℝ) + 4) / 3) * S ^ 2 * J.psiMuSq μ) = (4 / 3) * J.fDev * V := by
    dsimp only [cPsi_Z]
    by_cases hp : J.psiMuSq μ = 0
    · simp only [hp, ↓reduceIte, zero_mul]
      have h0 : J.fDev * (V ^ 2 + J.wJac) = 0 := by rw [← hS2_psiSq, hp, mul_zero]
      rcases mul_eq_zero.mp h0 with hf0 | hvw0
      · simp [hf0]
      · have hv0 : V = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith [hvw0, J.wJac_nonneg]) (sq_nonneg _))
        simp [hv0]
    · simp only [hp, ↓reduceIte]; field_simp [hnp4_ne, hS0, hp]; ring
  have hcPsiX_norm :
      cPsi_X * ((2 * ((n : ℝ) + 4) / 3) * S ^ 2 * J.psiMuSq μ) =
        (8 / 3) * (J.fDev / S) * (J.aEff * V + J.wJac) := by
    dsimp only [cPsi_X]
    by_cases hp : J.psiMuSq μ = 0
    · simp only [hp, ↓reduceIte, zero_mul]
      have h0 : J.fDev * (V ^ 2 + J.wJac) = 0 := by rw [← hS2_psiSq, hp, mul_zero]
      rcases mul_eq_zero.mp h0 with hf0 | hvw0
      · simp [hf0]
      · have hv0 : V = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith [hvw0, J.wJac_nonneg]) (sq_nonneg _))
        have hw0 : J.wJac = 0 := le_antisymm (by linarith [hvw0, sq_nonneg V]) J.wJac_nonneg
        simp [hv0, hw0]
    · simp only [hp, ↓reduceIte]; field_simp [hnp4_ne, hS0, hp]; ring
  -- Three exact harmonic projection identities across all degenerate cases:
  have hPsi_three :
      cPsi_Z * ((4 / 3) * J.fDev * V) = (2 / 3) * (1 - τ) * S ^ 2 * x * (1 - θ) ∧
      cPsi_X * ((8 / 3) * (J.fDev / S) * (J.aEff * V + J.wJac)) =
        (8 / 3) * (1 - τ) * S * J.fDev * ((J.aEff ^ 2 + J.wJac) / S ^ 3 - (μ - 1) ^ 2 * s * θ) ∧
      cPsi_X * ((4 / 3) * J.fDev * V) =
        (4 / 3) * (1 - τ) * (J.fDev / S) * (J.aEff - (μ - 1) * θ * J.f3) := by
    rw [h1mtau_eq]
    rcases eq_or_lt_of_le J.fDev_nonneg with hf0 | hf_pos
    · have hth0_eq : θ = 0 := by dsimp only [θ]; unfold thetaPsi; simp [← hf0]
      have hp0 : J.psiMuSq μ = 0 := by
        have h := hS2_psiSq; rw [← hf0, zero_mul] at h
        exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 2 hS0)
      dsimp only [cPsi_Z, cPsi_X, x]
      simp [hp0, ← hf0, hth0_eq]
    · have hf_ne : J.fDev ≠ 0 := ne_of_gt hf_pos
      by_cases hp : J.psiMuSq μ = 0
      · have hvw0 : V ^ 2 + J.wJac = 0 := by
          have h0 : J.fDev * (V ^ 2 + J.wJac) = 0 := by rw [← hS2_psiSq, hp, mul_zero]
          exact (mul_eq_zero.mp h0).resolve_left hf_ne
        have hv0 : V = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith [hvw0, J.wJac_nonneg]) (sq_nonneg _))
        have hw0 : J.wJac = 0 := le_antisymm (by linarith [hvw0, sq_nonneg V]) J.wJac_nonneg
        have ha_eq : J.aEff = (μ - 1) * J.f3 := by dsimp only [V] at hv0; linarith only [hv0]
        have hth1_eq : θ = 1 := by dsimp only [θ]; unfold thetaPsi; simp [hf_ne, hp]
        dsimp only [cPsi_Z, cPsi_X, s]
        simp only [hp, ↓reduceIte, zero_mul, hth1_eq, sub_self, mul_zero, mul_one, hw0, ha_eq]
        refine ⟨trivial, ?_, trivial⟩
        ring
      · have hp_pos : 0 < J.psiMuSq μ :=
          lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hp)
        have hvw_pos : 0 < V ^ 2 + J.wJac := by
          have hpos : 0 < J.fDev * (V ^ 2 + J.wJac) := by
            rw [← hS2_psiSq]; exact mul_pos (sq_pos_of_pos hS) hp_pos
          exact pos_of_mul_pos_right hpos (le_of_lt hf_pos)
        have hvw_ne : V ^ 2 + J.wJac ≠ 0 := ne_of_gt hvw_pos
        have hth_eq : θ = J.wJac / (V ^ 2 + J.wJac) := by
          dsimp only [θ]; unfold thetaPsi; simp [hf_ne, hp]; rfl
        have hpsi_eq : J.psiMuSq μ = J.fDev * (V ^ 2 + J.wJac) / S ^ 2 := by
          rw [← hS2_psiSq]; field_simp [hS0]
        dsimp only [cPsi_Z, cPsi_X, x, s]
        simp only [hp, ↓reduceIte]
        rw [hpsi_eq, hth_eq]
        refine ⟨?_, ?_, ?_⟩
        · field_simp [hnp4_ne, hS0, hf_ne, hvw_ne]; ring
        · have hV_def : J.aEff - V = (μ - 1) * J.f3 := by dsimp only [V]; ring
          have hlag :
              (J.aEff ^ 2 + J.wJac) * (V ^ 2 + J.wJac) - (J.aEff * V + J.wJac) ^ 2 =
                (μ - 1) ^ 2 * J.f3 ^ 2 * J.wJac := by
            rw [← mul_pow, ← hV_def]; ring
          field_simp [hnp4_ne, hS0, hf_ne, hvw_ne]
          linear_combination -8 * S ^ 2 * J.fDev ^ 2 * hlag
        · have hV_def : J.aEff - V = (μ - 1) * J.f3 := by dsimp only [V]; ring
          have hdiff : J.aEff * (V ^ 2 + J.wJac) - (J.aEff * V + J.wJac) * V =
              (μ - 1) * J.f3 * J.wJac := by
            rw [← hV_def]; ring
          field_simp [hnp4_ne, hS0, hf_ne, hvw_ne]
          linear_combination -4 * S ^ 2 * J.fDev ^ 2 * hdiff
  rcases hPsi_three with ⟨hPsi_ZZ, hPsi_XX, hPsi_XZ⟩
  -- Norm of `ZH`:
  have hZH_sq :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (ZH i j k l) ^ 2) =
        S ^ 2 * dzHarm := by
    have hexp :
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (ZH i j k l) ^ 2) =
          (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (J.symTensorZ0 i j k l) ^ 2) +
            cY_Z ^ 2 * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (J.tensorY i j k l) ^ 2) +
            cPsi_Z ^ 2 * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (J.tensorYPsi μ i j k l) ^ 2) -
            2 * cY_Z * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.symTensorZ0 i j k l * J.tensorY i j k l) -
            2 * cPsi_Z * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.symTensorZ0 i j k l * J.tensorYPsi μ i j k l) +
            2 * cY_Z * cPsi_Z * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.tensorY i j k l * J.tensorYPsi μ i j k l) := by
      dsimp only [ZH]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    rw [hexp, hSZ0_sq, hYY, hYPsi_sq, hZ0_Y, hZ0_YPsi, hY_YPsi]
    have hc2 : cPsi_Z ^ 2 * ((2 * ((n : ℝ) + 4) / 3) * S ^ 2 * J.psiMuSq μ) =
        cPsi_Z * ((4 / 3) * J.fDev * V) := by
      calc cPsi_Z ^ 2 * ((2 * ((n : ℝ) + 4) / 3) * S ^ 2 * J.psiMuSq μ)
          = cPsi_Z * (cPsi_Z * ((2 * ((n : ℝ) + 4) / 3) * S ^ 2 * J.psiMuSq μ)) := by ring
        _ = cPsi_Z * ((4 / 3) * J.fDev * V) := by rw [hcPsiZ_norm]
    rw [show 2 * cPsi_Z * ((4 / 3) * J.fDev * V) = 2 * (cPsi_Z * ((4 / 3) * J.fDev * V)) by ring]
    rw [hc2, hPsi_ZZ]
    dsimp only [dzHarm, cY_Z, x, s]
    rw [h1mtau_eq]
    dsimp only [τ]
    generalize J.fDev = fd0, J.f3 = f30, θ = th0
    field_simp [hnp4_ne, hS0]; ring
  -- Norm bound on `XH`:
  have hXH_sq_le :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (XH i j k l) ^ 2) ≤
        sxHarm * S * J.fDev := by
    have hexp :
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (XH i j k l) ^ 2) =
          (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (J.symTensorX i j k l) ^ 2) +
            cY_X ^ 2 * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (J.tensorY i j k l) ^ 2) +
            cPsi_X ^ 2 * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (J.tensorYPsi μ i j k l) ^ 2) -
            2 * cY_X * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.symTensorX i j k l * J.tensorY i j k l) -
            2 * cPsi_X * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.symTensorX i j k l * J.tensorYPsi μ i j k l) +
            2 * cY_X * cPsi_X * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.tensorY i j k l * J.tensorYPsi μ i j k l) := by
      dsimp only [XH]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    rw [hexp, hYY, hYPsi_sq, hSXY, hSX_YPsi, hY_YPsi]
    have hcY : cY_X ^ 2 * ((2 * ((n : ℝ) + 4) / 3) * S ^ 3) - 2 * cY_X * ((8 / 3) * S * J.fDev) =
        -cY_X ^ 2 * ((2 * ((n : ℝ) + 4) / 3) * S ^ 3) := by
      dsimp only [cY_X]; field_simp [hnp4_ne, hS0]; ring
    have hcPsi :
        cPsi_X ^ 2 * ((2 * ((n : ℝ) + 4) / 3) * S ^ 2 * J.psiMuSq μ) =
          cPsi_X * ((8 / 3) * (J.fDev / S) * (J.aEff * V + J.wJac)) := by
      calc cPsi_X ^ 2 * ((2 * ((n : ℝ) + 4) / 3) * S ^ 2 * J.psiMuSq μ)
          = cPsi_X * (cPsi_X * ((2 * ((n : ℝ) + 4) / 3) * S ^ 2 * J.psiMuSq μ)) := by ring
        _ = _ := by rw [hcPsiX_norm]
    dsimp only [sxHarm]
    rcases le_total 2 (2 / 3 + (8 / 3) * τ * (x + (J.aEff ^ 2 + J.wJac) / S ^ 3) +
        (8 / 3) * (1 - τ) * (μ - 1) ^ 2 * s * θ) with hle | hle
    · rw [min_eq_left hle]
      have hnn1 : 0 ≤ cY_X ^ 2 * ((2 * ((n : ℝ) + 4) / 3) * S ^ 3) := by positivity
      have hnn2 : 0 ≤ cPsi_X ^ 2 * ((2 * ((n : ℝ) + 4) / 3) * S ^ 2 * J.psiMuSq μ) :=
        mul_nonneg (sq_nonneg _)
          (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      linarith only [hSXX_le, hcY, hcPsi, hnn1, hnn2]
    · rw [min_eq_right hle,
        show 2 * cPsi_X * ((8 / 3) * (J.fDev / S) * (J.aEff * V + J.wJac)) =
          2 * (cPsi_X * ((8 / 3) * (J.fDev / S) * (J.aEff * V + J.wJac))) by ring,
        hSXX, hcPsi, hPsi_XX]
      dsimp only [cY_X, x, s]
      rw [h1mtau_eq]; dsimp only [τ]
      generalize J.fDev = fd0, J.f3 = f30, J.aEff = ae0, J.wJac = wj0, θ = th0
      have hid :
          (2 * S * fd0 + 8 * (fd0 / S ^ 2) * (S * fd0 + ae0 ^ 2 + wj0)) / 3 +
              (4 * fd0 / (((n : ℝ) + 4) * S ^ 2)) ^ 2 * ((2 * ((n : ℝ) + 4) / 3) * S ^ 3) +
              (8 / 3) * (4 / ((n : ℝ) + 4)) * S * fd0 *
                ((ae0 ^ 2 + wj0) / S ^ 3 - (μ - 1) ^ 2 * (f30 ^ 2 / S ^ 3) * th0) -
              2 * (4 * fd0 / (((n : ℝ) + 4) * S ^ 2)) * ((8 / 3) * S * fd0) -
              2 * ((8 / 3) * (4 / ((n : ℝ) + 4)) * S * fd0 *
                ((ae0 ^ 2 + wj0) / S ^ 3 - (μ - 1) ^ 2 * (f30 ^ 2 / S ^ 3) * th0)) +
              2 * (4 * fd0 / (((n : ℝ) + 4) * S ^ 2)) * cPsi_X * 0 =
            (2 / 3 + (8 / 3) * ((n : ℝ) / ((n : ℝ) + 4)) *
                (fd0 / S ^ 2 + (ae0 ^ 2 + wj0) / S ^ 3) +
              (8 / 3) * (4 / ((n : ℝ) + 4)) * (μ - 1) ^ 2 * (f30 ^ 2 / S ^ 3) * th0) *
              S * fd0 := by
        field_simp [hnp4_ne, hS0]; ring
      linarith only [hid]
  -- Orthogonality of `XH` to `{I₄, Y(λ), Y(ψ_μ)}` and pairings with `u₄, V(b), ZH`:
  have hXH_I :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, XH i j k l * tensorI4 i j k l) = 0 := by
    have hexp :
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, XH i j k l * tensorI4 i j k l) =
          (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.symTensorX i j k l * tensorI4 i j k l) -
            cY_X * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.tensorY i j k l * tensorI4 i j k l) -
            cPsi_X * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, tensorI4 i j k l * J.tensorYPsi μ i j k l) := by
      dsimp only [XH]
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    rw [hexp, hXI, hYI, hI_YPsi]; ring
  have hXH_Y :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, XH i j k l * J.tensorY i j k l) = 0 := by
    have hexp :
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, XH i j k l * J.tensorY i j k l) =
          (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.symTensorX i j k l * J.tensorY i j k l) -
            cY_X * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (J.tensorY i j k l) ^ 2) -
            cPsi_X * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.tensorY i j k l * J.tensorYPsi μ i j k l) := by
      dsimp only [XH]
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    rw [hexp, hSXY, hYY, hY_YPsi]; dsimp only [cY_X]; field_simp [hnp4_ne, hS0]; ring
  have hXH_YPsi :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, XH i j k l * J.tensorYPsi μ i j k l) = 0 := by
    have hexp :
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, XH i j k l * J.tensorYPsi μ i j k l) =
          (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.symTensorX i j k l * J.tensorYPsi μ i j k l) -
            cY_X * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.tensorY i j k l * J.tensorYPsi μ i j k l) -
            cPsi_X * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (J.tensorYPsi μ i j k l) ^ 2) := by
      dsimp only [XH]
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    rw [hexp, hSX_YPsi, hY_YPsi, hYPsi_sq, hcPsiX_norm]; ring
  have hXH_u4 :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, XH i j k l * J.u4 i j k l) =
        -2 * J.termA + S * J.fDev + 2 * J.f3 * J.termC / S +
          2 * t * S ^ 3 / (n : ℝ) + (1 - τ) * t * S * J.fDev := by
    have hexp :
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, XH i j k l * J.u4 i j k l) =
          (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.symTensorX i j k l * J.u4 i j k l) -
            cY_X * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.u4 i j k l * J.tensorY i j k l) -
            cPsi_X * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.u4 i j k l * J.tensorYPsi μ i j k l) := by
      dsimp only [XH]
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    rw [hexp, huSX, huY, hu_YPsi, h1mtau_eq]
    dsimp only [cY_X]
    field_simp [hn0, hnp4_ne, hS0]; ring
  have hXH_V :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, XH i j k l * J.tensorV b i j k l) =
        4 * J.termD / S ^ 2 := by
    have hexp :
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, XH i j k l * J.tensorV b i j k l) =
          (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.symTensorX i j k l * J.tensorV b i j k l) -
            cY_X * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.tensorV b i j k l * J.tensorY i j k l) -
            cPsi_X * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.tensorV b i j k l * J.tensorYPsi μ i j k l) := by
      dsimp only [XH]
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    rw [hexp, hSXV, hVY, hV_YPsi]; ring
  have hXH_SZ :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, XH i j k l * J.symTensorZ i j k l) =
        (4 / 3) * (J.fDev / S) * hHarm := by
    have hexp :
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, XH i j k l * J.symTensorZ i j k l) =
          (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.symTensorX i j k l * J.symTensorZ i j k l) -
            cY_X * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.symTensorZ i j k l * J.tensorY i j k l) -
            cPsi_X * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.symTensorZ i j k l * J.tensorYPsi μ i j k l) := by
      dsimp only [XH]
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    rw [hexp, hSXZ, hSZY, hSZ_YPsi, hPsi_XZ]
    dsimp only [cY_X, hHarm]
    rw [h1mtau_eq]; dsimp only [τ]
    generalize J.fDev = fd0, J.f3 = f30, J.aEff = ae0, θ = th0
    field_simp [hnp4_ne, hS0]; ring
  -- Define harmonic test tensor `WH`:
  set cY_W : ℝ := 3 * t / (2 * ((n : ℝ) + 4))
  let WH : Fin n → Fin n → Fin n → Fin n → ℝ := fun i j k l =>
    J.u4 i j k l - u * XH i j k l + (vhat / t) * J.tensorV b i j k l + cY_W * J.tensorY i j k l
  have hWH_I :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, WH i j k l * tensorI4 i j k l) = 0 := by
    have hexp :
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, WH i j k l * tensorI4 i j k l) =
          (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.u4 i j k l * tensorI4 i j k l) -
            u * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, XH i j k l * tensorI4 i j k l) +
            (vhat / t) * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.tensorV b i j k l * tensorI4 i j k l) +
            cY_W * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.tensorY i j k l * tensorI4 i j k l) := by
      dsimp only [WH]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    rw [hexp, huI, hXH_I, hVI, hYI]; ring
  have hWH_Y :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, WH i j k l * J.tensorY i j k l) = 0 := by
    have hexp :
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, WH i j k l * J.tensorY i j k l) =
          (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.u4 i j k l * J.tensorY i j k l) -
            u * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, XH i j k l * J.tensorY i j k l) +
            (vhat / t) * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.tensorV b i j k l * J.tensorY i j k l) +
            cY_W * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (J.tensorY i j k l) ^ 2) := by
      dsimp only [WH]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    rw [hexp, huY, hXH_Y, hVY, hYY]; dsimp only [cY_W]; field_simp [hnp4_ne]; ring
  have hWH_YPsi :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, WH i j k l * J.tensorYPsi μ i j k l) = 0 := by
    have hexp :
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, WH i j k l * J.tensorYPsi μ i j k l) =
          (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.u4 i j k l * J.tensorYPsi μ i j k l) -
            u * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, XH i j k l * J.tensorYPsi μ i j k l) +
            (vhat / t) * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.tensorV b i j k l * J.tensorYPsi μ i j k l) +
            cY_W * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.tensorY i j k l * J.tensorYPsi μ i j k l) := by
      dsimp only [WH]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    rw [hexp, hu_YPsi, hXH_YPsi, hV_YPsi, hY_YPsi]; ring
  have hWH_ZH :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, WH i j k l * ZH i j k l) =
        -J.termC + ((1 / 2) * (1 - τ) * t * S) * J.f3 -
          (4 / 3) * u * (J.fDev / S) * hHarm := by
    have hexpZ :
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, WH i j k l * ZH i j k l) =
          (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, WH i j k l * J.symTensorZ i j k l) -
            (2 * S / ((n : ℝ) * ((n : ℝ) + 2))) *
              (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, WH i j k l * tensorI4 i j k l) -
            cY_Z * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, WH i j k l * J.tensorY i j k l) -
            cPsi_Z * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, WH i j k l * J.tensorYPsi μ i j k l) := by
      dsimp only [ZH]; unfold symTensorZ0
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    rw [hexpZ, hWH_I, hWH_Y, hWH_YPsi]
    have hexpW :
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, WH i j k l * J.symTensorZ i j k l) =
          (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.u4 i j k l * J.symTensorZ i j k l) -
            u * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, XH i j k l * J.symTensorZ i j k l) +
            (vhat / t) * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.tensorV b i j k l * J.symTensorZ i j k l) +
            cY_W * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.symTensorZ i j k l * J.tensorY i j k l) := by
      dsimp only [WH]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    rw [hexpW, huSZ, hXH_SZ, hVSZ, hSZY, h1mtau_eq]
    dsimp only [cY_W]
    field_simp [hnp4_ne]; ring
  have hWH_sq_le :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (WH i j k l) ^ 2) ≤
        3 * (J.termA - 2 * J.termB) + 4 * u * J.termA -
          (3 / 2 + 2 * (1 - τ) * t * u - u ^ 2 * sxHarm + 2 * u) * S * J.fDev -
          4 * u * J.f3 * (J.termC / S) +
          (((2 + 3 / (2 * (n : ℝ)) - (3 / 8) * (1 - τ)) * t -
            (1 + 3 / (n : ℝ) + 4 * u / (n : ℝ))) * t * S ^ 3) +
          (4 * vhat ^ 2 - (12 + 8 * u) * vhat) * (J.termD / (t * S ^ 2)) +
          (12 * vhat ^ 2 / (t ^ 2 * S ^ 4)) *
            (∑ i : Fin n, ∑ j : Fin n, (J.matB (fun k => J.lam k * J.vecD k) i j) ^ 2) := by
    have hexp :
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (WH i j k l) ^ 2) =
          (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (J.u4 i j k l) ^ 2) +
            u ^ 2 * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (XH i j k l) ^ 2) +
            (vhat / t) ^ 2 * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (J.tensorV b i j k l) ^ 2) +
            cY_W ^ 2 * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (J.tensorY i j k l) ^ 2) -
            2 * u * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, XH i j k l * J.u4 i j k l) +
            2 * (vhat / t) * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.u4 i j k l * J.tensorV b i j k l) +
            2 * cY_W * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.u4 i j k l * J.tensorY i j k l) -
            2 * u * (vhat / t) * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, XH i j k l * J.tensorV b i j k l) -
            2 * u * cY_W * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, XH i j k l * J.tensorY i j k l) +
            2 * (vhat / t) * cY_W * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.tensorV b i j k l * J.tensorY i j k l) := by
      dsimp only [WH]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    have hu4_sq := J.sum_u4_sq_eq hn hS
    dsimp only at hu4_sq
    have hu2_le :
        u ^ 2 * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (XH i j k l) ^ 2) ≤
          u ^ 2 * (sxHarm * S * J.fDev) :=
      mul_le_mul_of_nonneg_left hXH_sq_le (sq_nonneg u)
    have hid_rest :
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (J.u4 i j k l) ^ 2) +
            u ^ 2 * (sxHarm * S * J.fDev) +
            (vhat / t) ^ 2 * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (J.tensorV b i j k l) ^ 2) +
            cY_W ^ 2 * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (J.tensorY i j k l) ^ 2) -
            2 * u * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, XH i j k l * J.u4 i j k l) +
            2 * (vhat / t) * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.u4 i j k l * J.tensorV b i j k l) +
            2 * cY_W * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.u4 i j k l * J.tensorY i j k l) -
            2 * u * (vhat / t) * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, XH i j k l * J.tensorV b i j k l) -
            2 * u * cY_W * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, XH i j k l * J.tensorY i j k l) +
            2 * (vhat / t) * cY_W * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.tensorV b i j k l * J.tensorY i j k l) =
          3 * (J.termA - 2 * J.termB) + 4 * u * J.termA -
            (3 / 2 + 2 * (1 - τ) * t * u - u ^ 2 * sxHarm + 2 * u) * S * J.fDev -
            4 * u * J.f3 * (J.termC / S) +
            (((2 + 3 / (2 * (n : ℝ)) - (3 / 8) * (1 - τ)) * t -
              (1 + 3 / (n : ℝ) + 4 * u / (n : ℝ))) * t * S ^ 3) +
            (4 * vhat ^ 2 - (12 + 8 * u) * vhat) * (J.termD / (t * S ^ 2)) +
            (12 * vhat ^ 2 / (t ^ 2 * S ^ 4)) *
              (∑ i : Fin n, ∑ j : Fin n, (J.matB (fun k => J.lam k * J.vecD k) i j) ^ 2) := by
      rw [hSn_t] at hu4_sq
      rw [hu4_sq, hVV, hYY, hXH_u4, huV, huY, hXH_V, hXH_Y, hVY]
      dsimp only [cY_W]
      rw [h1mtau_eq]
      generalize J.termA = tA, J.termB = tB, J.termC = tC, J.termD = tD,
        J.f3 = f30, J.fDev = fd0,
        (∑ i : Fin n, ∑ j : Fin n, (J.matB (fun k => J.lam k * J.vecD k) i j) ^ 2) = hnrm0
      clear_value t sxHarm
      field_simp [hn0, hnp4_ne, hS0, ht0]; ring
    linarith only [hexp, hu2_le, hid_rest]
  -- Apply Cauchy–Schwarz on `(Fin n)⁴` between `WH` and `ZH`:
  have hcs :=
    Finset.sum_mul_sq_le_sq_mul_sq
      (Finset.univ : Finset (Fin n × Fin n × Fin n × Fin n))
      (fun p => WH p.1 p.2.1 p.2.2.1 p.2.2.2)
      (fun p => ZH p.1 p.2.1 p.2.2.1 p.2.2.2)
  have hf4_sum : ∀ (g : Fin n → Fin n → Fin n → Fin n → ℝ),
      (∑ p : Fin n × Fin n × Fin n × Fin n, g p.1 p.2.1 p.2.2.1 p.2.2.2) =
        ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, g i j k l := by
    intro g
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => Fintype.sum_prod_type _
  rw [hf4_sum (fun i j k l => WH i j k l * ZH i j k l),
    hf4_sum (fun i j k l => (WH i j k l) ^ 2),
    hf4_sum (fun i j k l => (ZH i j k l) ^ 2),
    hWH_ZH, hZH_sq] at hcs
  have hdiv :
      (1 / (S ^ 2 * dzHarm)) *
          (J.termC - (((1 / 2) * (1 - τ) * t * S) * J.f3 -
            (4 / 3) * u * (J.fDev / S) * hHarm)) ^ 2 ≤
        ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (WH i j k l) ^ 2 := by
    have hneg_sq :
        (-J.termC + ((1 / 2) * (1 - τ) * t * S) * J.f3 -
            (4 / 3) * u * (J.fDev / S) * hHarm) ^ 2 =
          (J.termC - (((1 / 2) * (1 - τ) * t * S) * J.f3 -
            (4 / 3) * u * (J.fDev / S) * hHarm)) ^ 2 := by ring
    rw [hneg_sq] at hcs
    have hmul := mul_le_mul_of_nonneg_left hcs (div_nonneg zero_le_one (le_of_lt hS2dz_pos))
    have hr :
        (1 / (S ^ 2 * dzHarm)) *
            ((∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (WH i j k l) ^ 2) *
              (S ^ 2 * dzHarm)) =
          ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (WH i j k l) ^ 2 := by
      field_simp [hS2dz_ne]
    linarith only [hmul, hr]
  have _ := htau_0; have _ := h1mtau_0; have _ := hth1; have _ := hs_nn
  linarith only [hdiv, hWH_sq_le]

/-- Monotonicity of `c_{0,harm}(t) + Q_{harm}(t) / (t * S³)` on `0 < t ≤ tStar` for `n ≥ 4`,
`u ∈ [0, 2]`, `μ ∈ [1, 2]`, and `θ ∈ [0, 1]`. -/
private theorem c0Q_harm_monotone_in_t
    (nr S t tStar u μ x s θ f3v aSum : ℝ)
    (hn4 : 4 ≤ nr) (hS : 0 < S) (ht_pos : 0 < t) (htStar : t ≤ tStar)
    (hu0 : 0 ≤ u) (hu2 : u ≤ 2)
    (hμ1 : 1 ≤ μ) (hμ2 : μ ≤ 2)
    (hx_nn : 0 ≤ x) (hx_half : x ≤ 1 / 2)
    (hs_nn : 0 ≤ s) (hs1 : s ≤ 1)
    (hth0 : 0 ≤ θ) (hth1 : θ ≤ 1)
    (hf3_sq : f3v ^ 2 = s * S ^ 3)
    (haSum_sq : aSum ^ 2 ≤ 2 * S ^ 3) :
    let τ : ℝ := nr / (nr + 4)
    let γ : ℝ := 4 + (8 / 3) * u
    let D : ℝ := 15 + 4 * u
    let dz : ℝ := (2 - nr / (nr + 2) + 2 * τ * (x + s) + 2 * (1 - τ) * x * θ) / 3
    let hHarm : ℝ := τ * aSum + (1 - τ) * (μ - 1) * θ * f3v
    let B_C : ℝ := (γ * μ - 2 * u) * f3v
    let cs_t : ℝ := ((1 / 2) * (1 - τ) * t) * f3v - (4 / 3) * u * x * hHarm
    let cs_ts : ℝ := ((1 / 2) * (1 - τ) * tStar) * f3v - (4 / 3) * u * x * hHarm
    ((2 + 3 / (2 * nr) - (3 / 8) * (1 - τ)) * t - (1 - 1 / nr + 4 * u / (3 * nr))) +
        (dz * B_C ^ 2 + 2 * B_C * cs_t - (D / t) * cs_t ^ 2) / ((D * dz + t) * S ^ 3) ≤
      ((2 + 3 / (2 * nr) - (3 / 8) * (1 - τ)) * tStar - (1 - 1 / nr + 4 * u / (3 * nr))) +
        (dz * B_C ^ 2 + 2 * B_C * cs_ts - (D / tStar) * cs_ts ^ 2) /
          ((D * dz + tStar) * S ^ 3) := by
  intro τ γ D dz hHarm B_C cs_t cs_ts
  have hn_pos : 0 < nr := by linarith only [hn4]
  have hn0 : nr ≠ 0 := ne_of_gt hn_pos
  have hnp4_pos : 0 < nr + 4 := by linarith only [hn_pos]
  have hnp4_ne : nr + 4 ≠ 0 := ne_of_gt hnp4_pos
  have hS3_pos : 0 < S ^ 3 := pow_pos hS 3
  have htStar_pos : 0 < tStar := lt_of_lt_of_le ht_pos htStar
  have hD_ge15 : (15 : ℝ) ≤ D := by dsimp only [D]; linarith only [hu0]
  have hD_pos : 0 < D := by linarith only [hD_ge15]
  have hrho_le1 : nr / (nr + 2) ≤ 1 := (div_le_one (by linarith only [hn_pos])).mpr (by linarith)
  have htau_half : 1 / 2 ≤ τ := by
    dsimp only [τ]
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hnp4_pos]
    linarith only [hn4]
  have htau_le1 : τ ≤ 1 := by
    dsimp only [τ]
    exact (div_le_one hnp4_pos).mpr (by linarith)
  have h1mtau_0 : 0 ≤ 1 - τ := by linarith only [htau_le1]
  have h1mtau_half : 1 - τ ≤ 1 / 2 := by linarith only [htau_half]
  have hdz_ge : 1 / 3 ≤ dz := by
    dsimp only [dz]
    have h1 : 0 ≤ 2 * τ * (x + s) := mul_nonneg (by linarith only [htau_half]) (by linarith)
    have h2 : 0 ≤ 2 * (1 - τ) * x * θ :=
      mul_nonneg (mul_nonneg (by linarith only [h1mtau_0]) hx_nn) hth0
    linarith only [hrho_le1, h1, h2]
  have hdz_pos : 0 < dz := by linarith only [hdz_ge]
  have hs_le_dz : s ≤ (3 / 2) * dz := by
    dsimp only [dz]
    have hts : s ≤ 2 * τ * s := by
      have hm := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 2 * τ by linarith only [htau_half]) hs_nn
      linarith only [hm]
    have htx : 0 ≤ 2 * τ * x := mul_nonneg (by linarith only [htau_half]) hx_nn
    have hthx : 0 ≤ 2 * (1 - τ) * x * θ :=
      mul_nonneg (mul_nonneg (by linarith only [h1mtau_0]) hx_nn) hth0
    linarith only [hrho_le1, hs1, hts, htx, hthx]
  have hhHarm_sq : hHarm ^ 2 ≤ 2 * S ^ 3 := by
    set w2 : ℝ := (μ - 1) * θ * f3v
    have hconv : hHarm ^ 2 ≤ τ * aSum ^ 2 + (1 - τ) * w2 ^ 2 := by
      have hid : τ * aSum ^ 2 + (1 - τ) * w2 ^ 2 - (τ * aSum + (1 - τ) * w2) ^ 2 =
          τ * (1 - τ) * (aSum - w2) ^ 2 := by ring
      have hnn : 0 ≤ τ * (1 - τ) * (aSum - w2) ^ 2 :=
        mul_nonneg (mul_nonneg (by linarith only [htau_half]) h1mtau_0) (sq_nonneg _)
      dsimp only [hHarm, w2] at hid hnn ⊢
      have heq : τ * aSum + (1 - τ) * (μ - 1) * θ * f3v = τ * aSum + (1 - τ) * ((μ - 1) * θ * f3v) := by
        ring
      rw [heq]; linarith only [hid, hnn]
    have hw2_sq : w2 ^ 2 ≤ 2 * S ^ 3 := by
      have hm_nn : 0 ≤ (μ - 1) * θ := mul_nonneg (by linarith only [hμ1]) hth0
      have hm_le1 : (μ - 1) * θ ≤ 1 := by
        have h1 : (μ - 1) * θ ≤ (2 - 1) * θ := mul_le_mul_of_nonneg_right (by linarith only [hμ2]) hth0
        linarith only [h1, hth1]
      have hm_sq : ((μ - 1) * θ) ^ 2 ≤ 1 := by
        have hp := mul_self_le_mul_self hm_nn hm_le1
        linarith [show ((μ - 1) * θ) * ((μ - 1) * θ) = ((μ - 1) * θ) ^ 2 by ring, hp]
      have hw_eq : w2 ^ 2 = ((μ - 1) * θ) ^ 2 * (s * S ^ 3) := by
        dsimp only [w2]
        calc ((μ - 1) * θ * f3v) ^ 2 = ((μ - 1) * θ) ^ 2 * f3v ^ 2 := by ring
          _ = ((μ - 1) * θ) ^ 2 * (s * S ^ 3) := by rw [hf3_sq]
      rw [hw_eq]
      have h1 : ((μ - 1) * θ) ^ 2 * (s * S ^ 3) ≤ 1 * (s * S ^ 3) :=
        mul_le_mul_of_nonneg_right hm_sq (mul_nonneg hs_nn (le_of_lt hS3_pos))
      have h2 : s * S ^ 3 ≤ 1 * S ^ 3 := mul_le_mul_of_nonneg_right hs1 (le_of_lt hS3_pos)
      linarith only [h1, h2, hS3_pos]
    have ht1 : τ * aSum ^ 2 ≤ τ * (2 * S ^ 3) :=
      mul_le_mul_of_nonneg_left haSum_sq (by linarith only [htau_half])
    have ht2 : (1 - τ) * w2 ^ 2 ≤ (1 - τ) * (2 * S ^ 3) :=
      mul_le_mul_of_nonneg_left hw2_sq h1mtau_0
    linarith only [hconv, ht1, ht2]
  set a1_S : ℝ := (1 / 2) * (1 - τ) * f3v
  set a0_S : ℝ := -(4 / 3) * u * x * hHarm
  have hcs_t_eq : cs_t = a1_S * t + a0_S := by dsimp only [cs_t, a1_S, a0_S]; ring
  have hcs_ts_eq : cs_ts = a1_S * tStar + a0_S := by dsimp only [cs_ts, a1_S, a0_S]; ring
  have hQ_diff :
      (dz * B_C ^ 2 + 2 * B_C * cs_ts - (D / tStar) * cs_ts ^ 2) / ((D * dz + tStar) * S ^ 3) -
        (dz * B_C ^ 2 + 2 * B_C * cs_t - (D / t) * cs_t ^ 2) / ((D * dz + t) * S ^ 3) =
      (tStar - t) *
        (a0_S ^ 2 / (t * tStar * dz * S ^ 3) -
          (dz * (B_C - D * a1_S) + a0_S) ^ 2 /
            (dz * (D * dz + t) * (D * dz + tStar) * S ^ 3)) := by
    rw [hcs_t_eq, hcs_ts_eq]
    exact q_sym_diff_identity D dz B_C a1_S a0_S t tStar (S ^ 3)
      hD_pos hdz_pos ht_pos htStar_pos hS3_pos
  have hγ_nn : 0 ≤ γ := by dsimp only [γ]; linarith only [hu0]
  have hγ_mu_hi : γ * μ ≤ γ * 2 := mul_le_mul_of_nonneg_left hμ2 hγ_nn
  have hγ_mu_lo : γ * 1 ≤ γ * μ := mul_le_mul_of_nonneg_left hμ1 hγ_nn
  have hcoeff_hi : γ * μ - 2 * u - (1 / 2) * (1 - τ) * D ≤ (2 / 3) * D := by
    have hD_nn : 0 ≤ (1 / 2) * (1 - τ) * D :=
      mul_nonneg (mul_nonneg (by norm_num) h1mtau_0) (le_of_lt hD_pos)
    dsimp only [γ, D] at hγ_mu_hi ⊢
    linarith only [hD_nn, hγ_mu_hi, hu0, hu2]
  have hcoeff_lo : -(2 / 3) * D ≤ γ * μ - 2 * u - (1 / 2) * (1 - τ) * D := by
    have hD_ub : (1 / 2) * (1 - τ) * D ≤ (1 / 4) * D := by
      have hm := mul_le_mul_of_nonneg_right h1mtau_half (le_of_lt hD_pos)
      linarith only [hm]
    dsimp only [γ, D] at hD_ub hγ_mu_lo ⊢
    linarith only [hD_ub, hγ_mu_lo, hu0, hu2]
  have hcoeff_sq : (γ * μ - 2 * u - (1 / 2) * (1 - τ) * D) ^ 2 ≤ (4 / 9) * D ^ 2 := by
    have hprod : 0 ≤ ((2 / 3) * D - (γ * μ - 2 * u - (1 / 2) * (1 - τ) * D)) *
        ((γ * μ - 2 * u - (1 / 2) * (1 - τ) * D) + (2 / 3) * D) :=
      mul_nonneg (by linarith only [hcoeff_hi]) (by linarith only [hcoeff_lo])
    have hexp : ((2 / 3) * D - (γ * μ - 2 * u - (1 / 2) * (1 - τ) * D)) *
        ((γ * μ - 2 * u - (1 / 2) * (1 - τ) * D) + (2 / 3) * D) =
        (4 / 9) * D ^ 2 - (γ * μ - 2 * u - (1 / 2) * (1 - τ) * D) ^ 2 := by ring
    linarith only [hprod, hexp]
  have hBC_sq : (B_C - D * a1_S) ^ 2 ≤ (4 / 9) * D ^ 2 * s * S ^ 3 := by
    have hrew : B_C - D * a1_S = (γ * μ - 2 * u - (1 / 2) * (1 - τ) * D) * f3v := by
      dsimp only [B_C, a1_S]; ring
    rw [hrew, mul_pow, hf3_sq]
    have hm := mul_le_mul_of_nonneg_right hcoeff_sq (mul_nonneg hs_nn (le_of_lt hS3_pos))
    linarith only [hm]
  have ha0_sq : a0_S ^ 2 ≤ (2 / 225) * D ^ 2 * S ^ 3 := by
    have hux : 0 ≤ (4 / 3) * u * x := by positivity
    have hux_ub : (4 / 3) * u * x ≤ (1 / 15) * D := by
      have hux_le : u * x ≤ u * (1 / 2) := mul_le_mul_of_nonneg_left hx_half hu0
      dsimp only [D]
      linarith only [hux_le, hu0, hu2]
    have hux_sq : ((4 / 3) * u * x) ^ 2 ≤ (1 / 225) * D ^ 2 := by
      have hp := mul_self_le_mul_self hux hux_ub
      linarith [show ((4 / 3) * u * x) * ((4 / 3) * u * x) = ((4 / 3) * u * x) ^ 2 by ring,
        show ((1 / 15) * D) * ((1 / 15) * D) = (1 / 225) * D ^ 2 by ring, hp]
    have ha0_eq : a0_S ^ 2 = ((4 / 3) * u * x) ^ 2 * hHarm ^ 2 := by
      dsimp only [a0_S]; ring
    rw [ha0_eq]
    have h1 : ((4 / 3) * u * x) ^ 2 * hHarm ^ 2 ≤ ((4 / 3) * u * x) ^ 2 * (2 * S ^ 3) :=
      mul_le_mul_of_nonneg_left hhHarm_sq (sq_nonneg _)
    have h2 : ((4 / 3) * u * x) ^ 2 * (2 * S ^ 3) ≤ ((1 / 225) * D ^ 2) * (2 * S ^ 3) :=
      mul_le_mul_of_nonneg_right hux_sq (by positivity)
    linarith only [h1, h2]
  have hdz3_lb : 1 ≤ 27 * dz ^ 3 := by
    have hdz2 : (1 / 9 : ℝ) ≤ dz ^ 2 := by
      have hp := mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 1 / 3) hdz_ge
      linarith [show (1 / 3 : ℝ) * (1 / 3) = 1 / 9 by norm_num, show dz * dz = dz ^ 2 by ring, hp]
    have hm := mul_le_mul hdz_ge hdz2 (by norm_num) (le_of_lt hdz_pos)
    linarith [show (1 / 3 : ℝ) * (1 / 9) = 1 / 27 by norm_num, show dz * dz ^ 2 = dz ^ 3 by ring, hm]
  have hc0_slope : (2 : ℝ) ≤ 2 + 3 / (2 * nr) - (3 / 8) * (1 - τ) := by
    have hid : (2 + 3 / (2 * nr) - (3 / 8) * (1 - τ)) - 2 = 6 / (nr * (nr + 4)) := by
      dsimp only [τ]; field_simp [hn0, hnp4_ne]; ring
    have hnn : 0 ≤ 6 / (nr * (nr + 4)) := div_nonneg (by norm_num) (mul_nonneg (le_of_lt hn_pos) (le_of_lt hnp4_pos))
    linarith only [hid, hnn]
  clear_value τ γ D dz hHarm B_C cs_t cs_ts a1_S a0_S
  have hnum_le :
      (dz * (B_C - D * a1_S) + a0_S) ^ 2 ≤ 2 * D ^ 2 * dz ^ 3 * S ^ 3 := by
    have hcau :
        (dz * (B_C - D * a1_S) + a0_S) ^ 2 ≤
          2 * dz ^ 2 * (B_C - D * a1_S) ^ 2 + 2 * a0_S ^ 2 := by
      have hsq : 0 ≤ (dz * (B_C - D * a1_S) - a0_S) ^ 2 := sq_nonneg _
      linarith only [hsq]
    have ht1 : 2 * dz ^ 2 * (B_C - D * a1_S) ^ 2 ≤ (4 / 3) * D ^ 2 * dz ^ 3 * S ^ 3 := by
      have hm1 := mul_le_mul_of_nonneg_left hBC_sq (by positivity : 0 ≤ 2 * dz ^ 2)
      have hm2 : (8 / 9) * D ^ 2 * dz ^ 2 * S ^ 3 * s ≤
          (8 / 9) * D ^ 2 * dz ^ 2 * S ^ 3 * ((3 / 2) * dz) :=
        mul_le_mul_of_nonneg_left hs_le_dz (by positivity)
      linarith only [hm1, hm2]
    have ht2 : 2 * a0_S ^ 2 ≤ (108 / 225) * D ^ 2 * dz ^ 3 * S ^ 3 := by
      have hm := mul_le_mul_of_nonneg_left hdz3_lb (by positivity : 0 ≤ (4 / 225) * D ^ 2 * S ^ 3)
      linarith only [ha0_sq, hm]
    have h408 : (4 / 3 + 108 / 225 : ℝ) * (D ^ 2 * dz ^ 3 * S ^ 3) ≤
        2 * (D ^ 2 * dz ^ 3 * S ^ 3) :=
      mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    linarith only [hcau, ht1, ht2, h408]
  have hden_ge : D ^ 2 * dz ^ 2 ≤ (D * dz + t) * (D * dz + tStar) := by
    have hexp : (D * dz + t) * (D * dz + tStar) - D ^ 2 * dz ^ 2 =
        D * dz * (t + tStar) + t * tStar := by ring
    have h1 : 0 ≤ D * dz * (t + tStar) :=
      mul_nonneg (mul_nonneg (le_of_lt hD_pos) (le_of_lt hdz_pos)) (by linarith only [ht_pos, htStar_pos])
    have h2 : 0 ≤ t * tStar := mul_nonneg (le_of_lt ht_pos) (le_of_lt htStar_pos)
    linarith only [hexp, h1, h2]
  have hrat_le2 :
      (dz * (B_C - D * a1_S) + a0_S) ^ 2 /
          (dz * (D * dz + t) * (D * dz + tStar) * S ^ 3) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have hm := mul_le_mul_of_nonneg_left hden_ge (by positivity : 0 ≤ 2 * dz * S ^ 3)
    linarith only [hnum_le, hm]
  have ha0_term_nn : 0 ≤ a0_S ^ 2 / (t * tStar * dz * S ^ 3) :=
    div_nonneg (sq_nonneg _) (by positivity)
  have htot_diff :
      (((2 + 3 / (2 * nr) - (3 / 8) * (1 - τ)) * tStar - (1 - 1 / nr + 4 * u / (3 * nr))) +
        (dz * B_C ^ 2 + 2 * B_C * cs_ts - (D / tStar) * cs_ts ^ 2) / ((D * dz + tStar) * S ^ 3)) -
      (((2 + 3 / (2 * nr) - (3 / 8) * (1 - τ)) * t - (1 - 1 / nr + 4 * u / (3 * nr))) +
        (dz * B_C ^ 2 + 2 * B_C * cs_t - (D / t) * cs_t ^ 2) / ((D * dz + t) * S ^ 3)) =
      (tStar - t) *
        ((2 + 3 / (2 * nr) - (3 / 8) * (1 - τ)) +
          a0_S ^ 2 / (t * tStar * dz * S ^ 3) -
          (dz * (B_C - D * a1_S) + a0_S) ^ 2 /
            (dz * (D * dz + t) * (D * dz + tStar) * S ^ 3)) := by
    linear_combination hQ_diff
  have hfac_nn :
      0 ≤ (tStar - t) *
        ((2 + 3 / (2 * nr) - (3 / 8) * (1 - τ)) +
          a0_S ^ 2 / (t * tStar * dz * S ^ 3) -
          (dz * (B_C - D * a1_S) + a0_S) ^ 2 /
            (dz * (D * dz + t) * (D * dz + tStar) * S ^ 3)) :=
    mul_nonneg (by linarith only [htStar]) (by linarith only [hc0_slope, ha0_term_nn, hrat_le2])
  linarith only [htot_diff, hfac_nn]

private theorem harm_complete_square_C_identity
    (u f3v tC S cs_t dz γ μ M_AB D B_C t : ℝ)
    (hS : 0 < S) (ht : 0 < t) (hdz : 0 < dz) (hM : 0 < M_AB)
    (hD : D = 3 * M_AB) (hBC : B_C = (γ * μ - 2 * u) * f3v) :
    -(4 * u * f3v * (tC / S)) -
      (tC / S - cs_t) ^ 2 / dz +
      (γ / S) * (μ * (2 * f3v * tC)) -
      M_AB * ((3 * tC ^ 2) / (t * S ^ 2)) +
      ((D * dz + t) / (t * dz)) *
        (tC / S - (t * (dz * B_C + cs_t)) / (D * dz + t)) ^ 2 =
    (t / (D * dz + t)) * (dz * B_C ^ 2 + 2 * B_C * cs_t - (D / t) * cs_t ^ 2) := by
  have _ := hS; have _ := ht; have _ := hdz; have _ := hM
  subst hD hBC
  field_simp
  ring

private theorem harm_base_algebraic_identity
    (nr τ S t u sxHarm γ M_AB μ ν tA tB f3v fDevv sD JD : ℝ)
    (hn0 : nr ≠ 0) (hS0 : S ≠ 0) (hγ : γ = 4 + (8 / 3) * u) (hM : M_AB = 5 + (4 / 3) * u) :
    (3 * (tA - 2 * tB) + 4 * u * tA -
        (3 / 2 + 2 * (1 - τ) * t * u - u ^ 2 * sxHarm + 2 * u) * S * fDevv +
        (((2 + 3 / (2 * nr) - (3 / 8) * (1 - τ)) * t -
          (1 + 3 / nr + 4 * u / nr)) * t * S ^ 3)) +
      (-(γ / S) *
        (-(t * S) * S * (fDevv + f3v ^ 2 / S + S ^ 2 / nr) +
          S * (2 * tA + tB) -
          μ * (-(t * S) * f3v ^ 2) - 3 * ν * sD)) +
      M_AB * (tA + 2 * tB - 4 * JD) =
    ((-(3 / 2 + 2 * u) + (γ - 2 * (1 - τ) * u) * t + u ^ 2 * sxHarm) * S * fDevv) +
      (((2 + 3 / (2 * nr) - (3 / 8) * (1 - τ)) * t -
        (1 - 1 / nr + 4 * u / (3 * nr))) * t * S ^ 3) +
      γ * (1 - μ) * t * f3v ^ 2 +
      (3 * ν * γ * (sD / S) - 4 * M_AB * JD) := by
  subst hγ hM
  field_simp [hn0, hS0]
  ring

/-- **Master Harmonic Quartic-Potential Bochner–Simons Inequality**:
upgrades `master_symmetrized_quartic_bochner_simons_bound` to the full harmonic 4-tensor space
`span{I₄, Y(λ), Y(ψ_μ)}⊥` across `u ∈ [0, 2]` whenever `u² * sxHarm ≤ 3 / 2 + 2 * u`. -/
theorem master_harmonic_quartic_bochner_simons_bound {n : ℕ} {S : ℝ}
    (J : CSCMinimalHypersurfaceJet n S)
    (hn : 4 ≤ n) (hnS : (n : ℝ) < S)
    (tStar μ ν u vhat khat z0 wD Rub : ℝ)
    (htStar : (S - (n : ℝ)) / S ≤ tStar) (htStar_half : tStar ≤ 1 / 2)
    (hu0 : 0 ≤ u) (hu2 : u ≤ 2)
    (hμ1 : 1 ≤ μ) (hμ2 : μ ≤ 2)
    (hk0 : 0 ≤ khat) (hk1 : khat ≤ 1)
    (hz0_lo : 0 ≤ z0) (hz0_hi : z0 ≤ 1 / 2)
    (hv_pos : 0 < vhat)
    (hv_hi : vhat ≤ (3 + 2 * u) * ((n : ℝ) + 2) / (4 * (n : ℝ) + 2))
    (hwD_nn : 0 ≤ wD)
    (hwD_hi : 3 * ν * (4 + (8 / 3) * u) - 4 * (5 + (4 / 3) * u) * (2 * khat - khat ^ 2) ≤ wD)
    (hRub_nn : 0 ≤ Rub)
    (hRub_z0 :
      let ρ : ℝ := (n : ℝ) / ((n : ℝ) + 2)
      let P0 : ℝ := ρ * wD
      let Q2 : ℝ := 24 * vhat ^ 2 * ρ / tStar
      P0 + Q2 * z0 ^ 2 ≤ Rub)
    (hRub_z1 :
      let ρ : ℝ := (n : ℝ) / ((n : ℝ) + 2)
      let M_AB : ℝ := 5 + (4 / 3) * u
      let P0 : ℝ := ρ * wD
      let L1 : ℝ :=
        ρ * (8 * M_AB * khat ^ 2 - 2 * wD) +
          (1 / tStar) * (4 * vhat ^ 2 * (1 + 3 * ρ) - 4 * (3 + 2 * u) * vhat)
      let Q2 : ℝ := 24 * vhat ^ 2 * ρ / tStar
      (P0 + Q2 * z0 ^ 2) + (1 / 2) * (L1 - 2 * Q2 * z0) ≤ Rub)
    (hu_sx :
      let τ : ℝ := (n : ℝ) / ((n : ℝ) + 4)
      let sxHarm : ℝ :=
        min 2
          (2 / 3 + (8 / 3) * τ * (J.fDev / S ^ 2 + (J.aEff ^ 2 + J.wJac) / S ^ 3) +
            (8 / 3) * (1 - τ) * (μ - 1) ^ 2 * (J.f3 ^ 2 / S ^ 3) * J.thetaPsi μ)
      u ^ 2 * sxHarm ≤ 3 / 2 + 2 * u)
    (hGrad : ∀ k : Fin n, ∑ i : Fin n, J.qMuVec μ i * J.h3 i i k = 0)
    (hLap :
      -(S - (n : ℝ)) * S * J.f4 + S * (2 * J.termA + J.termB) -
        μ * (-(S - (n : ℝ)) * J.f3 ^ 2 + 2 * J.f3 * J.termC) - 3 * ν * J.sumDSq ≤ 0) :
    let τ : ℝ := (n : ℝ) / ((n : ℝ) + 4)
    let x : ℝ := J.fDev / S ^ 2
    let s : ℝ := J.f3 ^ 2 / S ^ 3
    let θ : ℝ := J.thetaPsi μ
    let γ : ℝ := 4 + (8 / 3) * u
    let D : ℝ := 15 + 4 * u
    let dzHarm : ℝ :=
      (2 - (n : ℝ) / ((n : ℝ) + 2) + 2 * τ * (x + s) + 2 * (1 - τ) * x * θ) / 3
    let sxHarm : ℝ :=
      min 2
        (2 / 3 + (8 / 3) * τ * (x + (J.aEff ^ 2 + J.wJac) / S ^ 3) +
          (8 / 3) * (1 - τ) * (μ - 1) ^ 2 * s * θ)
    let hHarm : ℝ := τ * (J.aEff + J.f3) + (1 - τ) * (μ - 1) * θ * J.f3
    let B_C : ℝ := (γ * μ - 2 * u) * J.f3
    let cs_ts : ℝ := ((1 / 2) * (1 - τ) * tStar) * J.f3 - (4 / 3) * u * x * hHarm
    0 ≤
      ((2 + 3 / (2 * (n : ℝ)) - (3 / 8) * (1 - τ)) * tStar -
          (1 - 1 / (n : ℝ) + 4 * u / (3 * (n : ℝ)))) +
        γ * (1 - μ) * s +
        (dzHarm * B_C ^ 2 + 2 * B_C * cs_ts - (D / tStar) * cs_ts ^ 2) /
          ((D * dzHarm + tStar) * S ^ 3) +
        ((-(3 / 2 + 2 * u) + u ^ 2 * sxHarm) / tStar + γ - 2 * (1 - τ) * u) * x +
        Rub * θ * x := by
  intro τ x s θ γ D dzHarm sxHarm hHarm B_C cs_ts
  have hn_pos : 0 < n := by omega
  have hn4_r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos_r : (0 : ℝ) < (n : ℝ) := by linarith only [hn4_r]
  have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hn_pos_r
  have hS : 0 < S := lt_trans hn_pos_r hnS
  have hS0 : S ≠ 0 := ne_of_gt hS
  have _ := hk0; have _ := hk1; have _ := hz0_lo; have _ := hz0_hi
  have _ := htStar_half; have _ := hRub_nn
  rcases J.thetaPsi_spec hn_pos hS μ with ⟨⟨hth0, hth1⟩, hphi_eq, _, _⟩
  have h32 := J.harmonic_fourth_order_cauchy_schwarz hn_pos hnS μ u vhat hGrad
  dsimp only at h32
  have h22 := J.cubic_trace_cauchy_schwarz_bound hn_pos hS
  set t : ℝ := (S - (n : ℝ)) / S
  set JD : ℝ := ∑ l : Fin n, (J.vecD l) ^ 2 / (S + (2 * (n : ℝ) / ((n : ℝ) + 2)) * (J.lam l) ^ 2)
  set Hnorm : ℝ := ∑ i : Fin n, ∑ j : Fin n, (J.matB (fun k => J.lam k * J.vecD k) i j) ^ 2
  have ht_pos : 0 < t := div_pos (by linarith only [hnS]) hS
  have ht0 : t ≠ 0 := ne_of_gt ht_pos
  have htS_eq : S - (n : ℝ) = t * S := by dsimp only [t]; field_simp [hS0]
  have hSn_eq : S * (S - (n : ℝ)) = t * S ^ 2 := by rw [htS_eq]; ring
  set M_AB : ℝ := 5 + (4 / 3) * u
  have hγ_pos : 0 < γ := by dsimp only [γ]; linarith only [hu0]
  have hM_pos : 0 < M_AB := by dsimp only [M_AB]; linarith only [hu0]
  have hD_pos : 0 < D := by dsimp only [D]; linarith only [hu0]
  have hR_bound :
      (4 * vhat ^ 2 - (12 + 8 * u) * vhat) * (J.termD / (t * S ^ 2)) +
          3 * ν * γ * (J.sumDSq / S) +
          (12 * vhat ^ 2 / (t ^ 2 * S ^ 4)) * Hnorm -
          4 * M_AB * JD ≤
        t * S ^ 3 * Rub * (θ * x) := by
    have hr := J.fourth_order_residual_tangent_bound hn hnS tStar μ ν u vhat khat z0 wD Rub
      htStar hv_pos hv_hi hwD_nn hwD_hi hu0 hRub_z0 hRub_z1 hGrad
    rwa [hphi_eq] at hr
  have hf4_eq : J.f4 = J.fDev + J.f3 ^ 2 / S + S ^ 2 / (n : ℝ) := by
    have hfd := J.fDev_eq hn_pos hS; linarith only [hfd]
  have hx_nn : 0 ≤ x := div_nonneg J.fDev_nonneg (sq_nonneg S)
  have hs_nn : 0 ≤ s := div_nonneg (sq_nonneg _) (pow_nonneg (le_of_lt hS) 3)
  have hs1 : s ≤ 1 := by
    dsimp only [s]
    have hjac := J.jacobi_uJac_wJac_bound hn hS
    have hn2_pos : (0 : ℝ) < (n : ℝ) - 2 := by linarith only [hn4_r]
    have hn3_pos : (0 : ℝ) < (n : ℝ) - 3 := by linarith only [hn4_r]
    have h1 : 0 ≤ (((n : ℝ) - 2) / ((n : ℝ) - 3)) * J.uJac ^ 2 :=
      mul_nonneg (div_nonneg (le_of_lt hn2_pos) (le_of_lt hn3_pos)) (sq_nonneg _)
    have h2 : 0 ≤ 2 * J.wJac := mul_nonneg zero_le_two J.wJac_nonneg
    have h3 : 0 ≤ 2 * S * J.fDev := mul_nonneg (by linarith only [hS]) J.fDev_nonneg
    have h4 : 0 ≤ (2 / (n : ℝ)) * S ^ 3 :=
      mul_nonneg (div_nonneg zero_le_two (le_of_lt hn_pos_r)) (pow_nonneg (le_of_lt hS) 3)
    have hc_ge1 : (1 : ℝ) ≤ ((n : ℝ) - 1) / ((n : ℝ) - 2) :=
      (one_le_div hn2_pos).mpr (by linarith only [hn4_r])
    have hm := mul_le_mul_of_nonneg_right hc_ge1 (sq_nonneg J.f3)
    exact (div_le_one (pow_pos hS 3)).mpr (by linarith only [hjac, h1, h2, h3, h4, hm])
  have htau_0 : 0 ≤ τ := div_nonneg (le_of_lt hn_pos_r) (by linarith only [hn_pos_r])
  have h1mtau_0 : 0 ≤ 1 - τ := by
    have hle1 : τ ≤ 1 := (div_le_one (by linarith only [hn_pos_r])).mpr (by linarith)
    linarith only [hle1]
  have hdz_pos : 0 < dzHarm := by
    dsimp only [dzHarm]
    have h1 : (n : ℝ) / ((n : ℝ) + 2) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have h2 : 0 ≤ 2 * τ * (x + s) := mul_nonneg (by linarith only [htau_0]) (by linarith)
    have h3 : 0 ≤ 2 * (1 - τ) * x * θ :=
      mul_nonneg (mul_nonneg (by linarith only [h1mtau_0]) hx_nn) hth0
    linarith only [h1, h2, h3]
  have hdz0 : dzHarm ≠ 0 := ne_of_gt hdz_pos
  rcases J.jet_x_and_aSum_bounds hn hS with ⟨hx_half, haSum_sq⟩
  change x ≤ 1 / 2 at hx_half
  rw [hSn_eq] at h22
  have hLap' := hLap
  rw [hf4_eq, htS_eq] at hLap'
  set f3v : ℝ := J.f3
  set fDevv : ℝ := J.fDev
  set aSum : ℝ := J.aEff + J.f3
  set tA : ℝ := J.termA
  set tB : ℝ := J.termB
  set tC : ℝ := J.termC
  set tD : ℝ := J.termD
  set sD : ℝ := J.sumDSq
  have hf3_sq_eq : f3v ^ 2 = s * S ^ 3 := by dsimp only [f3v, s]; field_simp [hS0]
  have hfDev_eq_x : fDevv = x * S ^ 2 := by dsimp only [fDevv, x]; field_simp [hS0]
  change u ^ 2 * sxHarm ≤ 3 / 2 + 2 * u at hu_sx
  change 0 ≤ 3 * (tA - 2 * tB) + 4 * u * tA -
      (3 / 2 + 2 * (1 - τ) * t * u - u ^ 2 * sxHarm + 2 * u) * S * fDevv -
      4 * u * f3v * (tC / S) +
      (((2 + 3 / (2 * (n : ℝ)) - (3 / 8) * (1 - τ)) * t -
        (1 + 3 / (n : ℝ) + 4 * u / (n : ℝ))) * t * S ^ 3) +
      (4 * vhat ^ 2 - (12 + 8 * u) * vhat) * (tD / (t * S ^ 2)) +
      (12 * vhat ^ 2 / (t ^ 2 * S ^ 4)) * Hnorm -
      (1 / (S ^ 2 * dzHarm)) *
        (tC - (((1 / 2) * (1 - τ) * t * S) * f3v - (4 / 3) * u * (fDevv / S) * hHarm)) ^ 2 at h32
  change -(t * S) * S * (fDevv + f3v ^ 2 / S + S ^ 2 / (n : ℝ)) + S * (2 * tA + tB) -
      μ * (-(t * S) * f3v ^ 2 + 2 * f3v * tC) - 3 * ν * sD ≤ 0 at hLap'
  change 3 * tC ^ 2 ≤ (tA + 2 * tB - 4 * JD) * (t * S ^ 2) at h22
  change (4 * vhat ^ 2 - (12 + 8 * u) * vhat) * (tD / (t * S ^ 2)) +
      3 * ν * γ * (sD / S) + (12 * vhat ^ 2 / (t ^ 2 * S ^ 4)) * Hnorm -
      4 * M_AB * JD ≤ t * S ^ 3 * Rub * (θ * x) at hR_bound
  have hBC_def : B_C = (γ * μ - 2 * u) * f3v := rfl
  have hτ_eq : (n : ℝ) / ((n : ℝ) + 4) = τ := rfl
  have hhHarm_eq : τ * aSum + (1 - τ) * (μ - 1) * θ * f3v = hHarm := rfl
  have hdz_eq :
      (2 - (n : ℝ) / ((n : ℝ) + 2) + 2 * τ * (x + s) + 2 * (1 - τ) * x * θ) / 3 = dzHarm := rfl
  have hD_eq : 15 + 4 * u = D := rfl
  have hγ_eq : 4 + (8 / 3) * u = γ := rfl
  have hM_eq : M_AB = 5 + (4 / 3) * u := rfl
  have hD3M : D = 3 * M_AB := by dsimp only [D, M_AB]; ring
  have hcs_ts_eq : ((1 / 2) * (1 - τ) * tStar) * f3v - (4 / 3) * u * x * hHarm = cs_ts := rfl
  change 0 ≤ θ at hth0
  change θ ≤ 1 at hth1
  clear_value t JD Hnorm f3v fDevv aSum tA tB tC tD sD sxHarm x s θ τ dzHarm hHarm B_C cs_ts γ D M_AB
  have hLap_scaled :
      0 ≤ -(γ / S) *
        (-(t * S) * S * (fDevv + f3v ^ 2 / S + S ^ 2 / (n : ℝ)) +
          S * (2 * tA + tB) -
          μ * (-(t * S) * f3v ^ 2 + 2 * f3v * tC) - 3 * ν * sD) := by
    have hdiv_nn : 0 ≤ γ / S := div_nonneg (le_of_lt hγ_pos) (le_of_lt hS)
    have hnp := mul_nonpos_of_nonneg_of_nonpos hdiv_nn hLap'
    simpa only [neg_mul] using neg_nonneg.mpr hnp
  have hAB_lb : (3 * tC ^ 2) / (t * S ^ 2) + 4 * JD ≤ tA + 2 * tB := by
    have hts2 : 0 < t * S ^ 2 := mul_pos ht_pos (sq_pos_of_pos hS)
    have hdiv := (div_le_iff₀ hts2).mpr h22
    linarith only [hdiv]
  set cs_t : ℝ := ((1 / 2) * (1 - τ) * t) * f3v - (4 / 3) * u * x * hHarm
  have hDt_pos : 0 < D * dzHarm + t := add_pos (mul_pos hD_pos hdz_pos) ht_pos
  have hDt0 : D * dzHarm + t ≠ 0 := ne_of_gt hDt_pos
  have hcomb_C :
      0 ≤
        ((-(3 / 2 + 2 * u) + (γ - 2 * (1 - τ) * u) * t + u ^ 2 * sxHarm) * S * fDevv) +
          (((2 + 3 / (2 * (n : ℝ)) - (3 / 8) * (1 - τ)) * t -
            (1 - 1 / (n : ℝ) + 4 * u / (3 * (n : ℝ)))) * t * S ^ 3) +
          (γ * (1 - μ) * t * f3v ^ 2 +
            (t / (D * dzHarm + t)) * (dzHarm * B_C ^ 2 + 2 * B_C * cs_t - (D / t) * cs_t ^ 2)) +
          ((4 * vhat ^ 2 - (12 + 8 * u) * vhat) * (tD / (t * S ^ 2)) +
            3 * ν * γ * (sD / S) +
            (12 * vhat ^ 2 / (t ^ 2 * S ^ 4)) * Hnorm -
            4 * M_AB * JD) := by
    have hsq_C :
        0 ≤ ((D * dzHarm + t) / (t * dzHarm)) *
          (tC / S - (t * (dzHarm * B_C + cs_t)) / (D * dzHarm + t)) ^ 2 :=
      mul_nonneg (div_nonneg (le_of_lt hDt_pos) (le_of_lt (mul_pos ht_pos hdz_pos))) (sq_nonneg _)
    have hAB_diff :
        0 ≤ M_AB * (tA + 2 * tB - ((3 * tC ^ 2) / (t * S ^ 2) + 4 * JD)) :=
      mul_nonneg (le_of_lt hM_pos) (by linarith only [hAB_lb])
    have hcs_rew :
        (1 / (S ^ 2 * dzHarm)) *
            (tC - (((1 / 2) * (1 - τ) * t * S) * f3v - (4 / 3) * u * (fDevv / S) * hHarm)) ^ 2 =
          (tC / S - cs_t) ^ 2 / dzHarm := by
      dsimp only [cs_t]
      rw [hfDev_eq_x]
      field_simp [hS0, hdz0]
    have hid_C :=
      harm_complete_square_C_identity u f3v tC S cs_t dzHarm γ μ M_AB D B_C t
        hS ht_pos hdz_pos hM_pos hD3M hBC_def
    have hid_base :=
      harm_base_algebraic_identity (n : ℝ) τ S t u sxHarm γ M_AB μ ν tA tB f3v fDevv sD JD
        hn0 hS0 hγ_eq.symm hM_eq
    have hid_split :
        (-(γ / S) *
          (-(t * S) * S * (fDevv + f3v ^ 2 / S + S ^ 2 / (n : ℝ)) +
            S * (2 * tA + tB) -
            μ * (-(t * S) * f3v ^ 2 + 2 * f3v * tC) - 3 * ν * sD)) +
        M_AB * (tA + 2 * tB - ((3 * tC ^ 2) / (t * S ^ 2) + 4 * JD)) =
        (-(γ / S) *
          (-(t * S) * S * (fDevv + f3v ^ 2 / S + S ^ 2 / (n : ℝ)) +
            S * (2 * tA + tB) -
            μ * (-(t * S) * f3v ^ 2) - 3 * ν * sD)) +
        (γ / S) * (μ * (2 * f3v * tC)) +
        M_AB * (tA + 2 * tB - 4 * JD) -
        M_AB * ((3 * tC ^ 2) / (t * S ^ 2)) := by
      ring
    rw [hcs_rew] at h32
    linarith only [h32, hLap_scaled, hAB_diff, hsq_C, hid_split, hid_C, hid_base]
  have hnorm_t :
      0 ≤
        ((2 + 3 / (2 * (n : ℝ)) - (3 / 8) * (1 - τ)) * t -
            (1 - 1 / (n : ℝ) + 4 * u / (3 * (n : ℝ)))) +
          γ * (1 - μ) * s +
          (dzHarm * B_C ^ 2 + 2 * B_C * cs_t - (D / t) * cs_t ^ 2) /
            ((D * dzHarm + t) * S ^ 3) +
          ((-(3 / 2 + 2 * u) + u ^ 2 * sxHarm) / t + γ - 2 * (1 - τ) * u) * x +
          Rub * θ * x := by
    have hts3_pos : 0 < t * S ^ 3 := mul_pos ht_pos (pow_pos hS 3)
    have hsum_t :
        0 ≤ ((2 + 3 / (2 * (n : ℝ)) - (3 / 8) * (1 - τ)) * t -
              (1 - 1 / (n : ℝ) + 4 * u / (3 * (n : ℝ)))) * (t * S ^ 3) +
            (γ * (1 - μ) * t * f3v ^ 2 +
              (t / (D * dzHarm + t)) * (dzHarm * B_C ^ 2 + 2 * B_C * cs_t - (D / t) * cs_t ^ 2)) +
            ((-(3 / 2 + 2 * u) + (γ - 2 * (1 - τ) * u) * t + u ^ 2 * sxHarm) * S * fDevv) +
            (t * S ^ 3 * Rub * (θ * x)) := by
      linarith only [hcomb_C, hR_bound]
    have hS3_ne : S ^ 3 ≠ 0 := pow_ne_zero 3 hS0
    have hid_div :
        (((2 + 3 / (2 * (n : ℝ)) - (3 / 8) * (1 - τ)) * t -
            (1 - 1 / (n : ℝ) + 4 * u / (3 * (n : ℝ)))) +
          γ * (1 - μ) * s +
          (dzHarm * B_C ^ 2 + 2 * B_C * cs_t - (D / t) * cs_t ^ 2) /
            ((D * dzHarm + t) * S ^ 3) +
          ((-(3 / 2 + 2 * u) + u ^ 2 * sxHarm) / t + γ - 2 * (1 - τ) * u) * x +
          Rub * θ * x) * (t * S ^ 3) =
        ((2 + 3 / (2 * (n : ℝ)) - (3 / 8) * (1 - τ)) * t -
            (1 - 1 / (n : ℝ) + 4 * u / (3 * (n : ℝ)))) * (t * S ^ 3) +
          (γ * (1 - μ) * t * f3v ^ 2 +
            (t / (D * dzHarm + t)) * (dzHarm * B_C ^ 2 + 2 * B_C * cs_t - (D / t) * cs_t ^ 2)) +
          ((-(3 / 2 + 2 * u) + (γ - 2 * (1 - τ) * u) * t + u ^ 2 * sxHarm) * S * fDevv) +
          (t * S ^ 3 * Rub * (θ * x)) := by
      rw [hf3_sq_eq, hfDev_eq_x]
      field_simp [hDt0, hS3_ne, ht0]
      ring
    rw [← hid_div] at hsum_t
    exact nonneg_of_mul_nonneg_left hsum_t hts3_pos
  have hcx_mono :
      ((-(3 / 2 + 2 * u) + u ^ 2 * sxHarm) / t + γ - 2 * (1 - τ) * u) * x ≤
        ((-(3 / 2 + 2 * u) + u ^ 2 * sxHarm) / tStar + γ - 2 * (1 - τ) * u) * x := by
    have hnum_neg : -(3 / 2 + 2 * u) + u ^ 2 * sxHarm ≤ 0 := by linarith only [hu_sx]
    have ht_inv : 1 / tStar ≤ 1 / t := one_div_le_one_div_of_le ht_pos htStar
    have hdiv_le :
        (-(3 / 2 + 2 * u) + u ^ 2 * sxHarm) / t ≤
          (-(3 / 2 + 2 * u) + u ^ 2 * sxHarm) / tStar := by
      rw [div_eq_mul_one_div _ t, div_eq_mul_one_div _ tStar]
      exact mul_le_mul_of_nonpos_left ht_inv hnum_neg
    exact mul_le_mul_of_nonneg_right (by linarith only [hdiv_le]) hx_nn
  have hc0Q_mono :=
    c0Q_harm_monotone_in_t (n : ℝ) S t tStar u μ x s θ f3v aSum
      hn4_r hS ht_pos htStar hu0 hu2 hμ1 hμ2 hx_nn hx_half hs_nn hs1 hth0 hth1 hf3_sq_eq haSum_sq
  have hcs_t_eq : ((1 / 2) * (1 - τ) * t) * f3v - (4 / 3) * u * x * hHarm = cs_t := rfl
  dsimp only at hc0Q_mono
  rw [hτ_eq] at hc0Q_mono
  rw [hγ_eq, hD_eq, hdz_eq, hhHarm_eq, ← hBC_def, hcs_t_eq, hcs_ts_eq] at hc0Q_mono
  linarith only [hnorm_t, hcx_mono, hc0Q_mono]

end CSCMinimalHypersurfaceJet

/-! ## Generalized Coupled `(s, x, ũ)` Harmonic Cascade Checker -/

/-- Extended rational dimension-band specification adding `τ = n / (n + 4)` bounds
`[tauLo, tauHi]` and an exact `n = 4` Cayley–Hamilton specialization flag `isDim4Exact`. -/
structure HarmonicBandSpec where
  base : BandSpec
  tauLo : Frac
  tauHi : Frac
  isDim4Exact : Bool

open Frac

/-- Additional fractional constant `3 / 4` used in the 4D Hankel discriminant check. -/
def f3_4 : Frac := ⟨3, 4⟩

@[simp] theorem toReal_f3_4 : f3_4.toReal = 3 / 4 := by unfold f3_4 toReal; norm_num

def checkHarmonicBandSpec (hbp : HarmonicBandSpec) : Bool :=
  checkBandSpec hbp.base &&
    hbp.tauLo.posDen && hbp.tauHi.posDen &&
    flt f0 hbp.tauLo && fle hbp.tauLo hbp.tauHi && fle hbp.tauHi f1

def checkHarmonicUBoxDomains (hbp : HarmonicBandSpec) (ubx : UBoxCert) : Bool :=
  checkUBoxPosDen ubx &&
    fle ubx.ua ubx.ub &&
    fle f0 ubx.u && fle ubx.u f2 &&
    fle f0 ubx.sxUb && fle ubx.sxUb f2 &&
    fle (fmul (fmul ubx.u ubx.u) ubx.sxUb) (fadd f3_2 (fmul f2 ubx.u)) &&
    fle f0 ubx.khat && fle ubx.khat f1 &&
    fle f0 ubx.z0 && fle ubx.z0 fhalf &&
    flt f0 ubx.vhat &&
    fle (fmul ubx.vhat (fadd f1 (fmul f3 hbp.base.rhoHi))) (fadd f3 (fmul f2 ubx.u))

def checkHarmonicUBoxResidual (sa sb : Frac) (hbp : HarmonicBandSpec) (tStar mu0 mu1 : Frac)
    (ubx : UBoxCert) : Bool :=
  let gamma := fadd f4 (fmul f8_3 ubx.u)
  let M_AB := fadd f5 (fmul f4_3 ubx.u)
  let muLo := fmin (fadd mu0 (fmul mu1 sa)) (fadd mu0 (fmul mu1 sb))
  let muHi := fmax (fadd mu0 (fmul mu1 sa)) (fadd mu0 (fmul mu1 sb))
  let nuHi := fmax (fadd mu0 (fmul f3 (fmul mu1 sa))) (fadd mu0 (fmul f3 (fmul mu1 sb)))
  let rawWD := fsub (fmul f3 (fmul nuHi gamma))
    (fmul f4 (fmul M_AB (fsub (fmul f2 ubx.khat) (fmul ubx.khat ubx.khat))))
  fle f1 muLo && fle muHi f2 &&
    fle f0 ubx.wD && fle rawWD ubx.wD && fle f0 ubx.Rub &&
    checkRhoEndpoint hbp.base.rhoLo tStar ubx.u ubx.vhat ubx.khat ubx.z0 ubx.wD ubx.Rub &&
    checkRhoEndpoint hbp.base.rhoHi tStar ubx.u ubx.vhat ubx.khat ubx.z0 ubx.wD ubx.Rub

def sxHarmCornerFrac (xb YMax alphaLo tauHi sxShiftHi ue ce : Frac) : Frac :=
  let diff := fsub ue ce
  let aw := fadd (fmul diff diff) (fmul fhalf (fsub YMax (fmul alphaLo (fmul ue ue))))
  fadd (fadd f2_3 (fmul f8_3 (fmul tauHi (fadd xb aw)))) sxShiftHi

def sxHarmCubHiFrac (sa sigLo sigHi rtXbHi sxShiftHi : Frac) (hbp : HarmonicBandSpec)
    (ubx : UBoxCert) : Frac :=
  let bp := hbp.base
  let suHi := fmax (fmul sigLo ubx.ub) (fmul sigHi ubx.ub)
  let awxCubHi :=
    fadd (fsub (fadd bp.sigB (fmul bp.cCubHi rtXbHi)) (fmul bp.invN2Lo sa)) suHi
  fadd (fadd f2_3 (fmul f8_3 (fmul hbp.tauHi awxCubHi))) sxShiftHi

def checkHarmonicUBoxProjAndSx (sa sb sigLo sigHi xb rtXbHi YMax : Frac)
    (hbp : HarmonicBandSpec) (mu0 mu1 wHi : Frac) (ubx : UBoxCert) : Bool :=
  let bp := hbp.base
  let muLo := fmin (fadd mu0 (fmul mu1 sa)) (fadd mu0 (fmul mu1 sb))
  let muHi := fmax (fadd mu0 (fmul mu1 sa)) (fadd mu0 (fmul mu1 sb))
  let dMuLo := fadd (fsub muLo f1) bp.invN2Lo
  let dMuHi := fadd (fsub muHi f1) bp.invN2Hi
  let VLo := fsub ubx.ua (fmul dMuHi sigHi)
  let VHi := fsub ubx.ub (fmul dMuLo sigLo)
  let VSqLo := ivSqLo VLo VHi
  let denTh := fadd VSqLo wHi
  let muShift := fsub muHi f1
  let sxShiftHi :=
    fmul f8_3 (fmul (fsub f1 hbp.tauLo)
      (fmul (fmul muShift muShift) (fmul sb ubx.thetaUb)))
  let cLo := fmul sigLo bp.invN2Lo
  let cHi := fmul sigHi bp.invN2Hi
  fle f0 ubx.thetaUb && fle ubx.thetaUb f1 &&
    (feq ubx.thetaUb f1 || (flt f0 denTh && fle wHi (fmul ubx.thetaUb denTh))) &&
    (feq ubx.sxUb f2 ||
      fle (sxHarmCubHiFrac sa sigLo sigHi rtXbHi sxShiftHi hbp ubx) ubx.sxUb ||
      (fle (sxHarmCornerFrac xb YMax bp.alphaLo hbp.tauHi sxShiftHi ubx.ua cLo) ubx.sxUb &&
        fle (sxHarmCornerFrac xb YMax bp.alphaLo hbp.tauHi sxShiftHi ubx.ua cHi) ubx.sxUb &&
        fle (sxHarmCornerFrac xb YMax bp.alphaLo hbp.tauHi sxShiftHi ubx.ub cLo) ubx.sxUb &&
        fle (sxHarmCornerFrac xb YMax bp.alphaLo hbp.tauHi sxShiftHi ubx.ub cHi) ubx.sxUb))

def checkHarmonicUBoxMaster (sa sb sigLo sigHi xa xb : Frac) (hbp : HarmonicBandSpec)
    (tStar mu0 mu1 : Frac) (ubx : UBoxCert) : Bool :=
  let bp := hbp.base
  let gamma := fadd f4 (fmul f8_3 ubx.u)
  let D := fadd f15 (fmul f4 ubx.u)
  let muLo := fmin (fadd mu0 (fmul mu1 sa)) (fadd mu0 (fmul mu1 sb))
  let muHi := fmax (fadd mu0 (fmul mu1 sa)) (fadd mu0 (fmul mu1 sb))
  let linSig := fsub f1 (fmul f4_3 ubx.u)
  let linSigHi := if fle f0 linSig then fmul linSig bp.sigB else fmul linSig bp.sigA
  let c0SlopeHi := fsub (fadd f2 (fmul f3_2 bp.sigB)) (fmul f3_8 (fsub f1 hbp.tauHi))
  let c0Hi := fadd (fsub (fmul c0SlopeHi tStar) f1) linSigHi
  let cxHi := fsub
    (fadd (fdiv (fadd (fsub fm3_2 (fmul f2 ubx.u)) (fmul (fmul ubx.u ubx.u) ubx.sxUb)) tStar) gamma)
    (fmul f2 (fmul (fsub f1 hbp.tauHi) ubx.u))
  let slopeX := fadd cxHi (fmul ubx.Rub ubx.thetaUb)
  let xTermHi := fmax (fmul slopeX xa) (fmul slopeX xb)
  let dzLo := fmul f1_3 (fadd (fsub f2 bp.rhoHi) (fmul f2 (fmul hbp.tauLo (fadd xa sa))))
  let dzHi := fmul f1_3
    (fadd (fadd (fsub f2 bp.rhoLo) (fmul f2 (fmul hbp.tauHi (fadd xb sb))))
      (fmul f2 (fmul (fsub f1 hbp.tauLo) (fmul xb ubx.thetaUb))))
  let csHi := fmax (termAAtFrac gamma D tStar dzHi ubx.u muLo)
    (termAAtFrac gamma D tStar dzHi ubx.u muHi)
  let termAHi := if fle f0 csHi then fmul sb csHi else fmul sa csHi
  let bLo := fmul (fsub (fmul gamma muLo) (fmul f2 ubx.u)) sigLo
  let bHi := fmul (fsub (fmul gamma muHi) (fmul f2 ubx.u)) sigHi
  let asLo := fadd ubx.ua (fmul (fsub f1 bp.invN2Hi) sigLo)
  let asHi := fadd ubx.ub (fmul (fsub f1 bp.invN2Lo) sigHi)
  let hLo := fmin (fmul hbp.tauLo asLo) (fmul hbp.tauHi asLo)
  let hHi := fadd (fmax (fmul hbp.tauLo asHi) (fmul hbp.tauHi asHi))
    (fmul (fsub f1 hbp.tauLo) (fmul (fsub muHi f1) (fmul ubx.thetaUb sigHi)))
  let xhLo := fmin (fmul xa hLo) (fmul xb hLo)
  let xhHi := fmax (fmul xa hHi) (fmul xb hHi)
  let cLo := fsub (fmul fhalf (fmul (fsub f1 hbp.tauHi) (fmul tStar sigLo)))
    (fmul f4_3 (fmul ubx.u xhHi))
  let cHi := fsub (fmul fhalf (fmul (fsub f1 hbp.tauLo) (fmul tStar sigHi)))
    (fmul f4_3 (fmul ubx.u xhLo))
  let D_over_t := fdiv D tStar
  let termBHi :=
    if fle f0 ubx.numBHi then fdiv ubx.numBHi (fadd (fmul D dzLo) tStar)
    else fdiv ubx.numBHi (fadd (fmul D dzHi) tStar)
  fle (numBCornerFrac D_over_t ubx.c0Wit bLo cLo) ubx.numBHi &&
    fle (numBCornerFrac D_over_t ubx.c0Wit bLo cHi) ubx.numBHi &&
    fle (numBCornerFrac D_over_t ubx.c0Wit bHi cLo) ubx.numBHi &&
    fle (numBCornerFrac D_over_t ubx.c0Wit bHi cHi) ubx.numBHi &&
    flt (fadd (fadd c0Hi termAHi) (fadd termBHi xTermHi)) f0

def checkHarmonicUBox (sa sb sigLo sigHi xa xb rtXbHi YMax : Frac) (hbp : HarmonicBandSpec)
    (tStar mu0 mu1 : Frac) (ubx : UBoxCert) : Bool :=
  checkHarmonicUBoxDomains hbp ubx &&
    let wJacHi := fmul fhalf (fsub YMax (fmul hbp.base.alphaLo (ivSqLo ubx.ua ubx.ub)))
    let wCubHi := wCubHiFrac sb sigLo sigHi xa rtXbHi hbp.base ubx
    let wHi := fmin wJacHi wCubHi
    (flt wHi f0 ||
      (checkHarmonicUBoxResidual sa sb hbp tStar mu0 mu1 ubx &&
        checkHarmonicUBoxProjAndSx sa sb sigLo sigHi xb rtXbHi YMax hbp mu0 mu1 wHi ubx &&
        checkHarmonicUBoxMaster sa sb sigLo sigHi xa xb hbp tStar mu0 mu1 ubx))

def checkHarmonicUBoxChain (sa sb sigLo sigHi xa xb rtXbHi YMax : Frac) (hbp : HarmonicBandSpec)
    (tStar mu0 mu1 : Frac) (curU : Frac) (uPinHi : Option Frac) : List UBoxCert → Bool
  | [] => false
  | [ubx] =>
      let topOk :=
        match uPinHi with
        | some pHi => fle pHi ubx.ub
        | none => fle f0 ubx.ub && fle YMax (fmul hbp.base.alphaLo (fmul ubx.ub ubx.ub))
      fle ubx.ua curU && topOk &&
        checkHarmonicUBox sa sb sigLo sigHi xa xb rtXbHi YMax hbp tStar mu0 mu1 ubx
  | ubx :: rest =>
      fle ubx.ua curU &&
        checkHarmonicUBox sa sb sigLo sigHi xa xb rtXbHi YMax hbp tStar mu0 mu1 ubx &&
        checkHarmonicUBoxChain sa sb sigLo sigHi xa xb rtXbHi YMax hbp tStar mu0 mu1
          ubx.ub uPinHi rest

def checkDim4HankelPruned (sa sb xa xb : Frac) : Bool :=
  let rLo := fsub (fsub f1_3 sb) (fmul f3_2 xb)
  let rHi := fsub (fsub f1_3 sa) (fmul f3_2 xa)
  let lhsLo := fmul sa (ivSqLo rLo rHi)
  let qMax := fsub (fsub fquar xa) (fmul f3_4 sa)
  let rhsHi :=
    if fle f0 qMax then fmul (fmul xb xb) qMax else fmul (fmul xa xa) qMax
  flt rhsHi lhsLo

def dim4UPinBounds (sa sb sigLo sigHi xa xb : Frac) : Frac × Frac :=
  let rLo := fsub (fsub f1_3 sb) (fmul f3_2 xb)
  let rHi := fsub (fsub f1_3 sa) (fmul f3_2 xa)
  let srLo := if fle f0 rLo then fmul sigLo rLo else fmul sigHi rLo
  let srHi := if fle f0 rHi then fmul sigHi rHi else fmul sigLo rHi
  let uPinLo := if fle f0 srLo then fdiv srLo xb else fdiv srLo xa
  let uPinHi := if fle f0 srHi then fdiv srHi xa else fdiv srHi xb
  (uPinLo, uPinHi)

def checkHarmonicXBox (sa sb sigLo sigHi : Frac) (hbp : HarmonicBandSpec) (tStar mu0 mu1 : Frac)
    (box : XBoxCert) : Bool :=
  let bp := hbp.base
  box.xa.posDen && box.xb.posDen && box.rtXbHi.posDen &&
    fle f0 box.xa && fle box.xa box.xb &&
    fle f0 box.rtXbHi && fle box.xb (fmul box.rtXbHi box.rtXbHi) &&
    let jacBase := fsub (fsub f1 (fmul f2 bp.sigA)) (fmul (fadd f1 bp.invN2Lo) sa)
    let YMax := fsub jacBase (fmul f2 box.xa)
    match box.uBoxes with
    | [] => flt YMax f0 || (hbp.isDim4Exact && checkDim4HankelPruned sa sb box.xa box.xb)
    | u0 :: _ =>
        (fle u0.ua f0 && fle YMax (fmul bp.alphaLo (fmul u0.ua u0.ua)) &&
          checkHarmonicUBoxChain sa sb sigLo sigHi box.xa box.xb box.rtXbHi YMax hbp
            tStar mu0 mu1 u0.ua none box.uBoxes) ||
        (hbp.isDim4Exact && flt f0 box.xa &&
          let (uPinLo, uPinHi) := dim4UPinBounds sa sb sigLo sigHi box.xa box.xb
          fle u0.ua uPinLo &&
            checkHarmonicUBoxChain sa sb sigLo sigHi box.xa box.xb box.rtXbHi YMax hbp
              tStar mu0 mu1 u0.ua (some uPinHi) box.uBoxes)

def applyHarmonicPrevCapsHi (sa sb sMid : Frac) : List PrevCap → Frac → Frac
  | [], xHi => xHi
  | pc :: rest, xHi =>
      let c0 := fmul f4 pc.gCap
      let c1 := fmul (fsub (fmul f2 pc.mu0) f3) f1_3
      let c2 := fmul pc.mu1 f1_3
      let ub :=
        if fle pc.mu1 f0 then
          let t0 := fsub c0 (fmul c2 (fmul sMid sMid))
          let t1 := fadd c1 (fmul f2 (fmul c2 sMid))
          fmax (fadd t0 (fmul t1 sa)) (fadd t0 (fmul t1 sb))
        else
          let vA := fadd (fadd c0 (fmul c1 sa)) (fmul c2 (fmul sa sa))
          let vB := fadd (fadd c0 (fmul c1 sb)) (fmul c2 (fmul sb sb))
          fmax vA vB
      applyHarmonicPrevCapsHi sa sb sMid rest (fmin xHi ub)

def harmonicXStripBounds (sa sb : Frac) (hbp : HarmonicBandSpec) (prevCaps : List PrevCap)
    (mu0 mu1 : Frac) (gTarget : Option Frac) : Frac × Frac :=
  let bp := hbp.base
  let jacBase := fsub (fsub f1 (fmul f2 bp.sigA)) (fmul (fadd f1 bp.invN2Lo) sa)
  let xHi0 := fdiv jacBase f2
  let sMid := fdiv (fadd sa sb) f2
  let xHi := applyHarmonicPrevCapsHi sa sb sMid prevCaps xHi0
  let xLo :=
    match gTarget with
    | none => f0
    | some gT =>
        let c0 := fmul f4 gT
        let c1 := fmul (fsub (fmul f2 mu0) f3) f1_3
        let c2 := fmul mu1 f1_3
        let lb :=
          if fle mu1 f0 then
            let vA := fadd (fadd c0 (fmul c1 sa)) (fmul c2 (fmul sa sa))
            let vB := fadd (fadd c0 (fmul c1 sb)) (fmul c2 (fmul sb sb))
            fmin vA vB
          else
            let t0 := fsub c0 (fmul c2 (fmul sMid sMid))
            let t1 := fadd c1 (fmul f2 (fmul c2 sMid))
            fmin (fadd t0 (fmul t1 sa)) (fadd t0 (fmul t1 sb))
        fmax f0 lb
  (xLo, xHi)

def checkHarmonicXBoxChain (sa sb sigLo sigHi : Frac) (hbp : HarmonicBandSpec)
    (tStar mu0 mu1 curX xHi : Frac) : List XBoxCert → Bool
  | [] => false
  | [b] =>
      fle b.xa curX && fle xHi b.xb && checkHarmonicXBox sa sb sigLo sigHi hbp tStar mu0 mu1 b
  | b :: rest =>
      fle b.xa curX && checkHarmonicXBox sa sb sigLo sigHi hbp tStar mu0 mu1 b &&
        checkHarmonicXBoxChain sa sb sigLo sigHi hbp tStar mu0 mu1 b.xb xHi rest

def checkHarmonicSStrip (hbp : HarmonicBandSpec) (tStar mu0 mu1 : Frac)
    (prevCaps : List PrevCap) (gTarget : Option Frac) (st : SStripCert) : Bool :=
  st.sa.posDen && st.sb.posDen && st.sigLo.posDen && st.sigHi.posDen &&
    fle f0 st.sa && fle st.sa st.sb && fle st.sb f1 &&
    fle f0 st.sigLo && fle st.sigLo st.sigHi &&
    fle (fmul st.sigLo st.sigLo) st.sa && fle st.sb (fmul st.sigHi st.sigHi) &&
    let (xLo, xHi) := harmonicXStripBounds st.sa st.sb hbp prevCaps mu0 mu1 gTarget
    match st.xBoxes with
    | [] => flt xHi xLo
    | _ => checkHarmonicXBoxChain st.sa st.sb st.sigLo st.sigHi hbp tStar mu0 mu1 xLo xHi st.xBoxes

def checkHarmonicSStripChain (hbp : HarmonicBandSpec) (tStar mu0 mu1 : Frac)
    (prevCaps : List PrevCap) (gTarget : Option Frac) (curS : Frac) : List SStripCert → Bool
  | [] => false
  | [st] =>
      feq st.sa curS && feq st.sb f1 &&
        checkHarmonicSStrip hbp tStar mu0 mu1 prevCaps gTarget st
  | st :: rest =>
      feq st.sa curS && checkHarmonicSStrip hbp tStar mu0 mu1 prevCaps gTarget st &&
        checkHarmonicSStripChain hbp tStar mu0 mu1 prevCaps gTarget st.sb rest

def checkHarmonicCascadeAux (hbp : HarmonicBandSpec) (tStar : Frac) (prevCaps : List PrevCap) :
    List StepCert → Bool
  | [] => false
  | [step] =>
      step.mu0.posDen && step.mu1.posDen &&
        step.gTarget.isNone &&
        checkHarmonicSStripChain hbp tStar step.mu0 step.mu1 prevCaps none f0 step.strips
  | step :: rest =>
      match step.gTarget with
      | none => false
      | some gT =>
          step.mu0.posDen && step.mu1.posDen && gT.posDen &&
            checkHarmonicSStripChain hbp tStar step.mu0 step.mu1 prevCaps (some gT) f0 step.strips &&
            checkHarmonicCascadeAux hbp tStar (prevCaps ++ [⟨step.mu0, step.mu1, gT⟩]) rest

def checkHarmonicCascade (hbp : HarmonicBandSpec) (tStar : Frac) (steps : List StepCert) : Bool :=
  checkHarmonicBandSpec hbp && tStar.posDen && flt f0 tStar && fle tStar fhalf &&
    checkHarmonicCascadeAux hbp tStar [] steps

/-! ## Real-Analytic Soundness of the Harmonic Cascade Checker -/

/-- Semantic validity of `hbp : HarmonicBandSpec` at dimension `n : ℕ`. -/
def HarmonicBandValid (hbp : HarmonicBandSpec) (n : ℕ) : Prop :=
  BandValid hbp.base n ∧
    0 < hbp.tauLo.toReal ∧
    hbp.tauLo.toReal ≤ (n : ℝ) / ((n : ℝ) + 4) ∧
    (n : ℝ) / ((n : ℝ) + 4) ≤ hbp.tauHi.toReal ∧
    hbp.tauHi.toReal ≤ 1 ∧
    (hbp.isDim4Exact = true → n = 4)

/-- Semantic invariant for previously certified sublevel caps with arbitrary-sign `mu1`. -/
def HarmonicPrevCapsHold {n : ℕ} {S : ℝ} (M : CompleteCSCMinimalHypersurfaceModel n S)
    (prevCaps : List PrevCap) : Prop :=
  ∀ pc ∈ prevCaps,
    0 < pc.mu0.den ∧ 0 < pc.mu1.den ∧ 0 < pc.gCap.den ∧
      ∀ p : M.Point,
        gVal pc.mu0.toReal pc.mu1.toReal ((M.jet p).fDev / S ^ 2) ((M.jet p).f3 ^ 2 / S ^ 3) ≤
          pc.gCap.toReal

private theorem harm_affine_bounds {a b x c0 c1 : ℝ}
    (hax : a ≤ x) (hxb : x ≤ b) :
    min (c0 + c1 * a) (c0 + c1 * b) ≤ c0 + c1 * x ∧
      c0 + c1 * x ≤ max (c0 + c1 * a) (c0 + c1 * b) := by
  by_cases hc : 0 ≤ c1
  · have h1 : c1 * a ≤ c1 * x := mul_le_mul_of_nonneg_left hax hc
    have h2 : c1 * x ≤ c1 * b := mul_le_mul_of_nonneg_left hxb hc
    exact ⟨le_trans (min_le_left _ _) (by linarith only [h1]),
      le_trans (by linarith only [h2]) (le_max_right _ _)⟩
  · push Not at hc
    have h1 : c1 * b ≤ c1 * x := mul_le_mul_of_nonpos_left hxb (le_of_lt hc)
    have h2 : c1 * x ≤ c1 * a := mul_le_mul_of_nonpos_left hax (le_of_lt hc)
    exact ⟨le_trans (min_le_right _ _) (by linarith only [h1]),
      le_trans (by linarith only [h2]) (le_max_left _ _)⟩

private theorem harm_concave_quad_ge_min_endpoints {a b s c0 c1 c2 : ℝ}
    (has : a ≤ s) (hsb : s ≤ b) (hc2 : c2 ≤ 0) :
    min (c0 + c1 * a + c2 * a ^ 2) (c0 + c1 * b + c2 * b ^ 2) ≤ c0 + c1 * s + c2 * s ^ 2 := by
  by_cases hab : a = b
  · have hsa : s = a := le_antisymm (hab ▸ hsb) has
    subst hab hsa; simp
  · have hlt : a < b := lt_of_le_of_ne (le_trans has hsb) hab
    have hba_pos : 0 < b - a := sub_pos.mpr hlt
    set θ : ℝ := (s - a) / (b - a)
    have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr has) (le_of_lt hba_pos)
    have hθ1 : θ ≤ 1 := (div_le_one hba_pos).mpr (by linarith only [hsb])
    have hs_eq : s = (1 - θ) * a + θ * b := by
      dsimp only [θ]; field_simp [ne_of_gt hba_pos]; ring
    have hid :
        (c0 + c1 * s + c2 * s ^ 2) -
          ((1 - θ) * (c0 + c1 * a + c2 * a ^ 2) + θ * (c0 + c1 * b + c2 * b ^ 2)) =
          (-c2) * (θ * (1 - θ) * (b - a) ^ 2) := by
      rw [hs_eq]; ring
    have hdiff_nn : 0 ≤ (-c2) * (θ * (1 - θ) * (b - a) ^ 2) :=
      mul_nonneg (by linarith only [hc2])
        (mul_nonneg (mul_nonneg hθ0 (by linarith only [hθ1])) (sq_nonneg _))
    set m : ℝ := min (c0 + c1 * a + c2 * a ^ 2) (c0 + c1 * b + c2 * b ^ 2)
    have hm1 : (1 - θ) * m ≤ (1 - θ) * (c0 + c1 * a + c2 * a ^ 2) :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) (by linarith only [hθ1])
    have hm2 : θ * m ≤ θ * (c0 + c1 * b + c2 * b ^ 2) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) hθ0
    linarith only [hid, hdiff_nn, hm1, hm2]

private theorem harm_convex_quad_le_of_endpoints {a b x c0 c1 c2 B : ℝ}
    (hax : a ≤ x) (hxb : x ≤ b) (hc2 : 0 ≤ c2)
    (ha : c0 + c1 * a + c2 * a ^ 2 ≤ B) (hb : c0 + c1 * b + c2 * b ^ 2 ≤ B) :
    c0 + c1 * x + c2 * x ^ 2 ≤ B := by
  have hconc := harm_concave_quad_ge_min_endpoints (c0 := -c0) (c1 := -c1) (c2 := -c2)
    hax hxb (by linarith only [hc2])
  have hmin : -B ≤ min (-c0 + -c1 * a + -c2 * a ^ 2) (-c0 + -c1 * b + -c2 * b ^ 2) :=
    le_min (by linarith only [ha]) (by linarith only [hb])
  linarith only [hconc, hmin]

private theorem harm_ivSqLo_sound {a b : Frac} {z : ℝ}
    (ha : 0 < a.den) (hb : 0 < b.den) (haz : a.toReal ≤ z) (hzb : z ≤ b.toReal) :
    0 < (ivSqLo a b).den ∧ 0 ≤ (ivSqLo a b).toReal ∧ (ivSqLo a b).toReal ≤ z ^ 2 := by
  have hf0_d : (0 : ℤ) < f0.den := by decide
  unfold ivSqLo
  split_ifs with h1 h2
  · have ha0 : 0 ≤ a.toReal := by simpa using (fle_iff hf0_d ha).mp h1
    refine ⟨fmul_den_pos ha ha, ?_, ?_⟩
    · rw [toReal_fmul]; exact mul_self_nonneg _
    · rw [toReal_fmul, sq]; exact mul_self_le_mul_self ha0 haz
  · have hb0 : b.toReal ≤ 0 := by simpa using (fle_iff hb hf0_d).mp h2
    refine ⟨fmul_den_pos hb hb, ?_, ?_⟩
    · rw [toReal_fmul]; exact mul_self_nonneg _
    · rw [toReal_fmul]
      have hp := mul_self_le_mul_self (by linarith only [hb0]) (by linarith only [hzb] : -b.toReal ≤ -z)
      linarith [show (-b.toReal) * (-b.toReal) = b.toReal * b.toReal by ring,
        show (-z) * (-z) = z ^ 2 by ring, hp]
  · exact ⟨hf0_d, by rw [toReal_f0], by rw [toReal_f0]; exact sq_nonneg z⟩

private theorem harm_pos_num_of_pos_toReal {a : Frac} (hd : 0 < a.den) (hr : 0 < a.toReal) :
    0 < a.num := by
  unfold toReal at hr
  have hm := mul_pos hr (Int.cast_pos.mpr hd)
  rw [div_mul_cancel₀ _ (ne_of_gt (Int.cast_pos.mpr hd))] at hm
  exact Int.cast_pos.mp hm

private theorem harm_jet_norm_helpers {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S)
    (hn : 4 ≤ n) (hS : 0 < S) :
    (0 ≤ J.sigmaNorm ∧ J.sigmaNorm ^ 2 = J.f3 ^ 2 / S ^ 3) ∧
    (J.uTilde ^ 2 = J.uJac ^ 2 / S ^ 3) ∧
    (∀ c : ℝ, (J.aEff + c * J.f3) ^ 2 / S ^ 3 =
      (J.uTilde + (c - 1 / ((n : ℝ) - 2)) * J.sigmaNorm) ^ 2) ∧
    ((J.f3 * J.aEff) / S ^ 3 =
      J.sigmaNorm * J.uTilde - (1 / ((n : ℝ) - 2)) * (J.f3 ^ 2 / S ^ 3)) := by
  have hs32_pos : 0 < S * Real.sqrt S := mul_pos hS (Real.sqrt_pos.mpr hS)
  have hs32_ne : S * Real.sqrt S ≠ 0 := ne_of_gt hs32_pos
  have hs32_sq : (S * Real.sqrt S) ^ 2 = S ^ 3 := by
    rw [mul_pow, Real.sq_sqrt (le_of_lt hS)]; ring
  have hS3_ne : S ^ 3 ≠ 0 := ne_of_gt (pow_pos hS 3)
  have hn4_r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn2_ne : (n : ℝ) - 2 ≠ 0 := by linarith only [hn4_r]
  have hf3S_sq : J.f3Sign ^ 2 = 1 := by unfold CSCMinimalHypersurfaceJet.f3Sign; split_ifs <;> norm_num
  have hf3S_mul : J.f3Sign * J.f3Sign = 1 := by unfold CSCMinimalHypersurfaceJet.f3Sign; split_ifs <;> norm_num
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · unfold CSCMinimalHypersurfaceJet.sigmaNorm
    have hnn : 0 ≤ J.f3Sign * J.f3 := by unfold CSCMinimalHypersurfaceJet.f3Sign; split_ifs <;> linarith
    exact div_nonneg hnn (le_of_lt hs32_pos)
  · unfold CSCMinimalHypersurfaceJet.sigmaNorm; rw [div_pow, hs32_sq, mul_pow, hf3S_sq, one_mul]
  · unfold CSCMinimalHypersurfaceJet.uTilde; rw [div_pow, hs32_sq, mul_pow, hf3S_sq, one_mul]
  · intro c
    have hlin :
        (J.f3Sign * (J.aEff + c * J.f3)) / (S * Real.sqrt S) =
          J.uTilde + (c - 1 / ((n : ℝ) - 2)) * J.sigmaNorm := by
      unfold CSCMinimalHypersurfaceJet.uTilde CSCMinimalHypersurfaceJet.sigmaNorm CSCMinimalHypersurfaceJet.aEff
      generalize J.f3Sign = sg, J.uJac = uj, J.f3 = f30, (S * Real.sqrt S) = s32 at hs32_ne ⊢
      field_simp [hs32_ne, hn2_ne]; ring
    rw [← hlin, div_pow, hs32_sq, mul_pow, hf3S_sq, one_mul]
  · have hprod : J.sigmaNorm * J.uTilde = (J.f3 * J.uJac) / S ^ 3 := by
      unfold CSCMinimalHypersurfaceJet.sigmaNorm CSCMinimalHypersurfaceJet.uTilde
      have hnum : (J.f3Sign * J.f3) * (J.f3Sign * J.uJac) = J.f3 * J.uJac := by
        calc (J.f3Sign * J.f3) * (J.f3Sign * J.uJac) = (J.f3Sign * J.f3Sign) * (J.f3 * J.uJac) := by ring
          _ = J.f3 * J.uJac := by rw [hf3S_mul, one_mul]
      rw [div_mul_div_comm, hnum, ← sq, hs32_sq]
    rw [hprod]; unfold CSCMinimalHypersurfaceJet.aEff
    generalize J.uJac = uj, J.f3 = f30
    field_simp [hS3_ne, hn2_ne]

private theorem harm_quad_C_split_sigmaNorm {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S)
    (hn : 4 ≤ n) (hS : 0 < S) (γ μ u tStar D dz : ℝ)
    (htStar0 : tStar ≠ 0) (hDdz_ne : D * dz + tStar ≠ 0) :
    let τ : ℝ := (n : ℝ) / ((n : ℝ) + 4)
    let x : ℝ := J.fDev / S ^ 2
    let s : ℝ := J.f3 ^ 2 / S ^ 3
    let θ : ℝ := J.thetaPsi μ
    let hHarm : ℝ := τ * (J.aEff + J.f3) + (1 - τ) * (μ - 1) * θ * J.f3
    let B_C : ℝ := (γ * μ - 2 * u) * J.f3
    let cs_ts : ℝ := ((1 / 2) * (1 - τ) * tStar) * J.f3 - (4 / 3) * u * x * hHarm
    let hNorm : ℝ :=
      τ * (J.uTilde + (1 - 1 / ((n : ℝ) - 2)) * J.sigmaNorm) +
        (1 - τ) * (μ - 1) * θ * J.sigmaNorm
    let bHat : ℝ := (γ * μ - 2 * u) * J.sigmaNorm
    let cHat : ℝ := ((1 / 2) * (1 - τ) * tStar) * J.sigmaNorm - (4 / 3) * u * x * hNorm
    (dz * B_C ^ 2 + 2 * B_C * cs_ts - (D / tStar) * cs_ts ^ 2) / ((D * dz + tStar) * S ^ 3) =
      (dz * (γ * μ - 2 * u) ^ 2 / (D * dz + tStar)) * s +
        (2 * bHat * cHat - (D / tStar) * cHat ^ 2) / (D * dz + tStar) := by
  intro τ x s θ hHarm B_C cs_ts hNorm bHat cHat
  have _ := hDdz_ne
  have hs32_pos : 0 < S * Real.sqrt S := mul_pos hS (Real.sqrt_pos.mpr hS)
  have hs32_ne : S * Real.sqrt S ≠ 0 := ne_of_gt hs32_pos
  have hs32_sq : (S * Real.sqrt S) ^ 2 = S ^ 3 := by
    rw [mul_pow, Real.sq_sqrt (le_of_lt hS)]; ring
  have hS3_ne : S ^ 3 ≠ 0 := ne_of_gt (pow_pos hS 3)
  have hn4_r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn2_ne : (n : ℝ) - 2 ≠ 0 := by linarith only [hn4_r]
  have hf3S_sq : J.f3Sign ^ 2 = 1 := by unfold CSCMinimalHypersurfaceJet.f3Sign; split_ifs <;> norm_num
  have hf3S_mul : J.f3Sign * J.f3Sign = 1 := by unfold CSCMinimalHypersurfaceJet.f3Sign; split_ifs <;> norm_num
  have hf3_eq : J.f3Sign * J.f3 = J.sigmaNorm * (S * Real.sqrt S) := by
    unfold CSCMinimalHypersurfaceJet.sigmaNorm; field_simp [hs32_ne]
  have hb_eq : J.f3Sign * B_C = bHat * (S * Real.sqrt S) := by
    dsimp only [B_C, bHat]; unfold CSCMinimalHypersurfaceJet.sigmaNorm; field_simp [hs32_ne]
  have ha_eq :
      J.f3Sign * (J.aEff + J.f3) =
        (J.uTilde + (1 - 1 / ((n : ℝ) - 2)) * J.sigmaNorm) * (S * Real.sqrt S) := by
    unfold CSCMinimalHypersurfaceJet.uTilde CSCMinimalHypersurfaceJet.sigmaNorm CSCMinimalHypersurfaceJet.aEff
    generalize J.f3Sign = sg, J.uJac = uj, J.f3 = f30, (S * Real.sqrt S) = s32 at hs32_ne ⊢
    field_simp [hs32_ne, hn2_ne]; ring
  have hh_eq : J.f3Sign * hHarm = hNorm * (S * Real.sqrt S) := by
    dsimp only [hHarm, hNorm]
    linear_combination τ * ha_eq + (1 - τ) * (μ - 1) * θ * hf3_eq
  have hc_eq : J.f3Sign * cs_ts = cHat * (S * Real.sqrt S) := by
    dsimp only [cs_ts, cHat]
    linear_combination ((1 / 2) * (1 - τ) * tStar) * hf3_eq - (4 / 3) * u * x * hh_eq
  have hBC2 : B_C ^ 2 = (γ * μ - 2 * u) ^ 2 * s * S ^ 3 := by
    dsimp only [B_C, s]; field_simp [hS3_ne]
  have hBcs : B_C * cs_ts = bHat * cHat * S ^ 3 := by
    calc B_C * cs_ts = (J.f3Sign * J.f3Sign) * (B_C * cs_ts) := by rw [hf3S_mul, one_mul]
      _ = (J.f3Sign * B_C) * (J.f3Sign * cs_ts) := by ring
      _ = (bHat * (S * Real.sqrt S)) * (cHat * (S * Real.sqrt S)) := by rw [hb_eq, hc_eq]
      _ = bHat * cHat * (S * Real.sqrt S) ^ 2 := by ring
      _ = bHat * cHat * S ^ 3 := by rw [hs32_sq]
  have hcs2 : cs_ts ^ 2 = cHat ^ 2 * S ^ 3 := by
    calc cs_ts ^ 2 = J.f3Sign ^ 2 * cs_ts ^ 2 := by rw [hf3S_sq, one_mul]
      _ = (J.f3Sign * cs_ts) ^ 2 := by ring
      _ = (cHat * (S * Real.sqrt S)) ^ 2 := by rw [hc_eq]
      _ = cHat ^ 2 * (S * Real.sqrt S) ^ 2 := by ring
      _ = cHat ^ 2 * S ^ 3 := by rw [hs32_sq]
  rw [show 2 * B_C * cs_ts = 2 * (B_C * cs_ts) by ring, hBC2, hBcs, hcs2]
  clear_value τ x s θ hHarm B_C cs_ts hNorm bHat cHat
  field_simp [hDdz_ne, hS3_ne, htStar0]
  ring

private theorem harm_checkRhoEndpoint_sound
    {rho tStar u vhat khat z0 wD Rub : Frac}
    (hrho : 0 < rho.den) (htStar : 0 < tStar.den) (htStar_num : 0 < tStar.num)
    (hu : 0 < u.den) (hv : 0 < vhat.den) (hk : 0 < khat.den)
    (hz0 : 0 < z0.den) (hwD : 0 < wD.den) (hRub : 0 < Rub.den)
    (hchk : checkRhoEndpoint rho tStar u vhat khat z0 wD Rub = true) :
    let ρr := rho.toReal
    let M_AB := 5 + (4 / 3) * u.toReal
    let P0 := ρr * wD.toReal
    let L1 :=
      ρr * (8 * M_AB * khat.toReal ^ 2 - 2 * wD.toReal) +
        (1 / tStar.toReal) *
          (4 * vhat.toReal ^ 2 * (1 + 3 * ρr) - 4 * (3 + 2 * u.toReal) * vhat.toReal)
    let Q2 := 24 * vhat.toReal ^ 2 * ρr / tStar.toReal
    P0 + Q2 * z0.toReal ^ 2 ≤ Rub.toReal ∧
      (P0 + Q2 * z0.toReal ^ 2) + (1 / 2) * (L1 - 2 * Q2 * z0.toReal) ≤ Rub.toReal := by
  unfold checkRhoEndpoint at hchk
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨hc0, hc1⟩
  have hf1 : (0 : ℤ) < f1.den := by decide
  have hf2 : (0 : ℤ) < f2.den := by decide
  have hf3 : (0 : ℤ) < f3.den := by decide
  have hf4 : (0 : ℤ) < f4.den := by decide
  have hf5 : (0 : ℤ) < f5.den := by decide
  have hf8 : (0 : ℤ) < f8.den := by decide
  have hf24 : (0 : ℤ) < f24.den := by decide
  have hf43 : (0 : ℤ) < f4_3.den := by decide
  have hfh : (0 : ℤ) < fhalf.den := by decide
  set Mf := fadd f5 (fmul f4_3 u)
  have hM_d : 0 < Mf.den := fadd_den_pos hf5 (fmul_den_pos hf43 hu)
  set P0f := fmul rho wD
  have hP0_d : 0 < P0f.den := fmul_den_pos hrho hwD
  set numLf := fsub
    (fmul f4 (fmul (fmul vhat vhat) (fadd f1 (fmul f3 rho))))
    (fmul f4 (fmul (fadd f3 (fmul f2 u)) vhat))
  have hnumL_d : 0 < numLf.den :=
    fsub_den_pos
      (fmul_den_pos hf4 (fmul_den_pos (fmul_den_pos hv hv) (fadd_den_pos hf1 (fmul_den_pos hf3 hrho))))
      (fmul_den_pos hf4 (fmul_den_pos (fadd_den_pos hf3 (fmul_den_pos hf2 hu)) hv))
  set L1f := fadd
    (fmul rho (fsub (fmul f8 (fmul Mf (fmul khat khat))) (fmul f2 wD)))
    (fdiv numLf tStar)
  have hL1_d : 0 < L1f.den :=
    fadd_den_pos
      (fmul_den_pos hrho (fsub_den_pos (fmul_den_pos hf8 (fmul_den_pos hM_d (fmul_den_pos hk hk))) (fmul_den_pos hf2 hwD)))
      (fdiv_den_pos hnumL_d htStar_num)
  set Q2f := fdiv (fmul f24 (fmul (fmul vhat vhat) rho)) tStar
  have hQ2_d : 0 < Q2f.den :=
    fdiv_den_pos (fmul_den_pos hf24 (fmul_den_pos (fmul_den_pos hv hv) hrho)) htStar_num
  set a0f := fadd P0f (fmul Q2f (fmul z0 z0))
  have ha0_d : 0 < a0f.den := fadd_den_pos hP0_d (fmul_den_pos hQ2_d (fmul_den_pos hz0 hz0))
  set a1f := fsub L1f (fmul f2 (fmul Q2f z0))
  have ha1_d : 0 < a1f.den := fsub_den_pos hL1_d (fmul_den_pos hf2 (fmul_den_pos hQ2_d hz0))
  have ha0_eq : a0f.toReal = rho.toReal * wD.toReal +
      (24 * vhat.toReal ^ 2 * rho.toReal / tStar.toReal) * z0.toReal ^ 2 := by
    dsimp only [a0f, P0f, Q2f]
    rw [toReal_fadd hP0_d (fmul_den_pos hQ2_d (fmul_den_pos hz0 hz0)),
      toReal_fmul, toReal_fmul,
      toReal_fdiv (fmul_den_pos hf24 (fmul_den_pos (fmul_den_pos hv hv) hrho)) htStar htStar_num]
    simp only [toReal_fmul, toReal_f24]; ring
  have ha1_eq : a1f.toReal =
      (rho.toReal * (8 * (5 + (4 / 3) * u.toReal) * khat.toReal ^ 2 - 2 * wD.toReal) +
        (1 / tStar.toReal) *
          (4 * vhat.toReal ^ 2 * (1 + 3 * rho.toReal) - 4 * (3 + 2 * u.toReal) * vhat.toReal)) -
      2 * (24 * vhat.toReal ^ 2 * rho.toReal / tStar.toReal) * z0.toReal := by
    dsimp only [a1f, L1f, numLf]
    rw [toReal_fsub hL1_d (fmul_den_pos hf2 (fmul_den_pos hQ2_d hz0)),
      toReal_fadd
        (fmul_den_pos hrho (fsub_den_pos (fmul_den_pos hf8 (fmul_den_pos hM_d (fmul_den_pos hk hk))) (fmul_den_pos hf2 hwD)))
        (fdiv_den_pos hnumL_d htStar_num),
      toReal_fmul,
      toReal_fsub (fmul_den_pos hf8 (fmul_den_pos hM_d (fmul_den_pos hk hk))) (fmul_den_pos hf2 hwD),
      toReal_fdiv hnumL_d htStar htStar_num,
      toReal_fsub
        (fmul_den_pos hf4 (fmul_den_pos (fmul_den_pos hv hv) (fadd_den_pos hf1 (fmul_den_pos hf3 hrho))))
        (fmul_den_pos hf4 (fmul_den_pos (fadd_den_pos hf3 (fmul_den_pos hf2 hu)) hv))]
    simp only [toReal_fmul]
    dsimp only [Mf, Q2f]
    rw [toReal_fadd hf5 (fmul_den_pos hf43 hu),
      toReal_fadd hf1 (fmul_den_pos hf3 hrho),
      toReal_fadd hf3 (fmul_den_pos hf2 hu),
      toReal_fdiv (fmul_den_pos hf24 (fmul_den_pos (fmul_den_pos hv hv) hrho)) htStar htStar_num]
    simp only [toReal_fmul, toReal_f1, toReal_f2, toReal_f3, toReal_f4, toReal_f5, toReal_f8,
      toReal_f24, toReal_f4_3]
    ring
  have hr0 := (fle_iff ha0_d hRub).mp hc0
  have hr1 := (fle_iff (fadd_den_pos ha0_d (fmul_den_pos hfh ha1_d)) hRub).mp hc1
  rw [toReal_fadd ha0_d (fmul_den_pos hfh ha1_d), toReal_fmul, toReal_fhalf] at hr1
  rw [ha0_eq] at hr0 hr1
  rw [ha1_eq] at hr1
  exact ⟨hr0, hr1⟩

private theorem harm_wCubHiFrac_sound {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S)
    {sb sigLo sigHi xa rtXbHi : Frac} {bp : BandSpec} {ubx : UBoxCert}
    (hBand : BandValid bp n) (hnS : (n : ℝ) < S)
    (hsigB_d : 0 < bp.sigB.den) (hinvL_d : 0 < bp.invN2Lo.den) (hinvH_d : 0 < bp.invN2Hi.den)
    (hcCub_d : 0 < bp.cCubHi.den)
    (hsb_d : 0 < sb.den) (hsigLo_d : 0 < sigLo.den) (hsigHi_d : 0 < sigHi.den)
    (hxa_d : 0 < xa.den) (hrt_d : 0 < rtXbHi.den)
    (hua_d : 0 < ubx.ua.den) (hub_d : 0 < ubx.ub.den)
    (hsb : J.f3 ^ 2 / S ^ 3 ≤ sb.toReal)
    (hsigLo0 : 0 ≤ sigLo.toReal)
    (hsigLo_le : sigLo.toReal ≤ J.sigmaNorm) (hsigHi_ge : J.sigmaNorm ≤ sigHi.toReal)
    (hax : xa.toReal ≤ J.fDev / S ^ 2)
    (hrt_ge : Real.sqrt (J.fDev / S ^ 2) ≤ rtXbHi.toReal)
    (hua : ubx.ua.toReal ≤ J.uTilde) (hub : J.uTilde ≤ ubx.ub.toReal) :
    0 < (wCubHiFrac sb sigLo sigHi xa rtXbHi bp ubx).den ∧
      J.wJac / S ^ 3 ≤ (wCubHiFrac sb sigLo sigHi xa rtXbHi bp ubx).toReal := by
  rcases hBand with ⟨hn4, _, _, hsigB_ge, _, hinvL_le, hinvH_ge, _, _, _, _, _, _, _, _, hcCub_ge⟩
  have hn4_r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
  have hS : 0 < S := lt_trans (by linarith only [hn4_r]) hnS
  have hfh_d : (0 : ℤ) < fhalf.den := by decide
  have hfq_d : (0 : ℤ) < fquar.den := by decide
  unfold wCubHiFrac
  set remf := fadd (fadd (fsub bp.sigB xa) (fmul fquar sb)) (fmul bp.cCubHi rtXbHi)
  have hrem_d : 0 < remf.den :=
    fadd_den_pos (fadd_den_pos (fsub_den_pos hsigB_d hxa_d) (fmul_den_pos hfq_d hsb_d))
      (fmul_den_pos hcCub_d hrt_d)
  set dLof := fsub ubx.ua (fmul (fadd fhalf bp.invN2Hi) sigHi)
  have hdLo_d : 0 < dLof.den :=
    fsub_den_pos hua_d (fmul_den_pos (fadd_den_pos hfh_d hinvH_d) hsigHi_d)
  set dHif := fsub ubx.ub (fmul (fadd fhalf bp.invN2Lo) sigLo)
  have hdHi_d : 0 < dHif.den :=
    fsub_den_pos hub_d (fmul_den_pos (fadd_den_pos hfh_d hinvL_d) hsigLo_d)
  set dVal : ℝ := J.uTilde - (1 / 2 + 1 / ((n : ℝ) - 2)) * J.sigmaNorm
  have hd_lo : dLof.toReal ≤ dVal := by
    dsimp only [dLof, dVal]
    rw [toReal_fsub hua_d (fmul_den_pos (fadd_den_pos hfh_d hinvH_d) hsigHi_d),
      toReal_fmul, toReal_fadd hfh_d hinvH_d, toReal_fhalf]
    have hn2_nn : 0 ≤ 1 / 2 + 1 / ((n : ℝ) - 2) :=
      add_nonneg (by norm_num) (div_nonneg zero_le_one (by linarith only [hn4_r]))
    have hm : (1 / 2 + 1 / ((n : ℝ) - 2)) * J.sigmaNorm ≤
        (1 / 2 + bp.invN2Hi.toReal) * sigHi.toReal :=
      mul_le_mul (by linarith only [hinvH_ge]) hsigHi_ge
        (le_trans hsigLo0 hsigLo_le) (by linarith only [hn2_nn, hinvH_ge])
    linarith only [hua, hm]
  have hd_hi : dVal ≤ dHif.toReal := by
    dsimp only [dHif, dVal]
    rw [toReal_fsub hub_d (fmul_den_pos (fadd_den_pos hfh_d hinvL_d) hsigLo_d),
      toReal_fmul, toReal_fadd hfh_d hinvL_d, toReal_fhalf]
    have hm : (1 / 2 + bp.invN2Lo.toReal) * sigLo.toReal ≤
        (1 / 2 + 1 / ((n : ℝ) - 2)) * J.sigmaNorm :=
      mul_le_mul (by linarith only [hinvL_le]) hsigLo_le hsigLo0
        (add_nonneg (by norm_num) (div_nonneg zero_le_one (by linarith only [hn4_r])))
    linarith only [hub, hm]
  rcases harm_ivSqLo_sound hdLo_d hdHi_d hd_lo hd_hi with ⟨hdSq_d, _, hdSq_le⟩
  refine ⟨fsub_den_pos hrem_d hdSq_d, ?_⟩
  rw [toReal_fsub hrem_d hdSq_d]
  have hrem_eq :
      remf.toReal =
        bp.sigB.toReal - xa.toReal + (1 / 4) * sb.toReal + bp.cCubHi.toReal * rtXbHi.toReal := by
    dsimp only [remf]
    rw [toReal_fadd (fadd_den_pos (fsub_den_pos hsigB_d hxa_d) (fmul_den_pos hfq_d hsb_d))
      (fmul_den_pos hcCub_d hrt_d),
      toReal_fadd (fsub_den_pos hsigB_d hxa_d) (fmul_den_pos hfq_d hsb_d),
      toReal_fsub hsigB_d hxa_d, toReal_fmul, toReal_fmul, toReal_fquar]
  rcases harm_jet_norm_helpers J hn4 hS with ⟨_, _, haEff_shift, _⟩
  have hd2_eq : (J.aEff - (1 / 2) * J.f3) ^ 2 / S ^ 3 = dVal ^ 2 := by
    have h0 := haEff_shift (-(1 / 2))
    have hrw1 : J.aEff + (-(1 / 2)) * J.f3 = J.aEff - (1 / 2) * J.f3 := by ring
    have hrw2 : J.uTilde + (-(1 / 2) - 1 / ((n : ℝ) - 2)) * J.sigmaNorm = dVal := by
      dsimp only [dVal]; ring
    rwa [hrw1, hrw2] at h0
  have hwc := J.wJac_div_cube_cubic_bound hn4 hS
  rw [hd2_eq] at hwc
  have hc_nn : 0 ≤ ((n : ℝ) - 2) / Real.sqrt ((n : ℝ) * ((n : ℝ) - 1)) :=
    div_nonneg (by linarith only [hn4_r]) (Real.sqrt_nonneg _)
  have hrt_prod :
      (((n : ℝ) - 2) / Real.sqrt ((n : ℝ) * ((n : ℝ) - 1))) * Real.sqrt (J.fDev / S ^ 2) ≤
        bp.cCubHi.toReal * rtXbHi.toReal :=
    mul_le_mul hcCub_ge hrt_ge (Real.sqrt_nonneg _) (le_trans hc_nn hcCub_ge)
  rw [hrem_eq]
  linarith only [hwc, hsigB_ge, hax, hsb, hrt_prod, hdSq_le]

private theorem harm_sxCorner_le_of_four_corners
    {x xb YMax alpha ua ub u cLo cHi c : ℝ}
    (hx : x ≤ xb) (halpha : alpha ≤ 2)
    (hua : ua ≤ u) (hub : u ≤ ub) (hcL : cLo ≤ c) (hcH : c ≤ cHi) :
    let f := fun ue ce => xb + ((ue - ce) ^ 2 + (1 / 2) * (YMax - alpha * ue ^ 2))
    x + ((u - c) ^ 2 + (1 / 2) * (YMax - alpha * u ^ 2)) ≤
      max (max (f ua cLo) (f ua cHi)) (max (f ub cLo) (f ub cHi)) := by
  intro f
  set M := max (max (f ua cLo) (f ua cHi)) (max (f ub cLo) (f ub cHi))
  have h00 : f ua cLo ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have h01 : f ua cHi ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have h10 : f ub cLo ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have h11 : f ub cHi ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have hid_c : ∀ ue ce : ℝ,
      f ue ce = (xb + ue ^ 2 + (1 / 2) * (YMax - alpha * ue ^ 2)) + (-2 * ue) * ce + 1 * ce ^ 2 := by
    intro ue ce; dsimp only [f]; ring
  have hua_c : f ua c ≤ M := by
    rw [hid_c ua c]
    exact harm_convex_quad_le_of_endpoints hcL hcH zero_le_one
      (by rwa [← hid_c ua cLo]) (by rwa [← hid_c ua cHi])
  have hub_c : f ub c ≤ M := by
    rw [hid_c ub c]
    exact harm_convex_quad_le_of_endpoints hcL hcH zero_le_one
      (by rwa [← hid_c ub cLo]) (by rwa [← hid_c ub cHi])
  have hid_u : ∀ ue : ℝ,
      f ue c = (xb + c ^ 2 + (1 / 2) * YMax) + (-2 * c) * ue + ((1 / 2) * (2 - alpha)) * ue ^ 2 := by
    intro ue; dsimp only [f]; ring
  have hu_xb : f u c ≤ M := by
    rw [hid_u u]
    exact harm_convex_quad_le_of_endpoints hua hub (by linarith only [halpha])
      (by rwa [← hid_u ua]) (by rwa [← hid_u ub])
  dsimp only [f] at hu_xb
  linarith only [hx, hu_xb]

private theorem checkHarmonicUBoxProjAndSx_sound {n : ℕ} {S : ℝ}
    (J : CSCMinimalHypersurfaceJet n S)
    {sa sb sigLo sigHi xb rtXbHi YMax wHi : Frac} {hbp : HarmonicBandSpec}
    {mu0 mu1 : Frac} {ubx : UBoxCert}
    (hBand : HarmonicBandValid hbp n) (hnS : (n : ℝ) < S)
    (hbp_chk : checkHarmonicBandSpec hbp = true)
    (hsa_d : 0 < sa.den) (hsb_d : 0 < sb.den)
    (hsigLo_d : 0 < sigLo.den) (hsigHi_d : 0 < sigHi.den)
    (hxb_d : 0 < xb.den) (hrt_d : 0 < rtXbHi.den) (hYMax_d : 0 < YMax.den) (hwHi_d : 0 < wHi.den)
    (hmu0_d : 0 < mu0.den) (hmu1_d : 0 < mu1.den)
    (hua_d : 0 < ubx.ua.den) (hub_d : 0 < ubx.ub.den)
    (hth_d : 0 < ubx.thetaUb.den) (hsx_d : 0 < ubx.sxUb.den)
    (hmuLo_ge1 : 1 ≤ (fmin (fadd mu0 (fmul mu1 sa)) (fadd mu0 (fmul mu1 sb))).toReal)
    (hsa0 : 0 ≤ sa.toReal)
    (has : sa.toReal ≤ J.f3 ^ 2 / S ^ 3) (hsb : J.f3 ^ 2 / S ^ 3 ≤ sb.toReal)
    (hsigLo0 : 0 ≤ sigLo.toReal)
    (hsigLo_le : sigLo.toReal ≤ J.sigmaNorm) (hsigHi_ge : J.sigmaNorm ≤ sigHi.toReal)
    (hx_nn : 0 ≤ J.fDev / S ^ 2) (hxb : J.fDev / S ^ 2 ≤ xb.toReal)
    (hrt_ge : Real.sqrt (J.fDev / S ^ 2) ≤ rtXbHi.toReal)
    (hua : ubx.ua.toReal ≤ J.uTilde) (hub : J.uTilde ≤ ubx.ub.toReal)
    (hjac_Y : hbp.base.alphaLo.toReal * J.uTilde ^ 2 + 2 * (J.wJac / S ^ 3) ≤ YMax.toReal)
    (hwHi_le : J.wJac / S ^ 3 ≤ wHi.toReal)
    (hchk : checkHarmonicUBoxProjAndSx sa sb sigLo sigHi xb rtXbHi YMax hbp mu0 mu1 wHi ubx = true) :
    let μ : ℝ := muEff mu0.toReal mu1.toReal (J.f3 ^ 2 / S ^ 3)
    let τ : ℝ := (n : ℝ) / ((n : ℝ) + 4)
    0 ≤ ubx.thetaUb.toReal ∧ ubx.thetaUb.toReal ≤ 1 ∧
      J.thetaPsi μ ≤ ubx.thetaUb.toReal ∧
      min 2
        (2 / 3 + (8 / 3) * τ * (J.fDev / S ^ 2 + (J.aEff ^ 2 + J.wJac) / S ^ 3) +
          (8 / 3) * (1 - τ) * (μ - 1) ^ 2 * (J.f3 ^ 2 / S ^ 3) * J.thetaPsi μ) ≤
        ubx.sxUb.toReal := by
  intro μ τ
  unfold checkHarmonicBandSpec checkBandSpec at hbp_chk
  simp only [Bool.and_eq_true, posDen_iff, and_assoc] at hbp_chk
  rcases hbp_chk with ⟨_, hsigB_d, hinvL_d, hinvH_d, halpha_d, _, _, hcCub_d,
    htauL_d, htauH_d, _⟩
  rcases hBand with ⟨hBase, htauL_pos, htauL_le, htauH_ge, htauH_le1, _⟩
  rcases hBase with ⟨hn4, _, _, hsigB_ge, hinvL0, hinvL_le, hinvH_ge, _, _, _, halpha_le2,
    _, _, _, _, hcCub_ge⟩
  have hn_pos : 0 < n := by omega
  have hn4_r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
  have hS : 0 < S := lt_trans (by linarith only [hn4_r]) hnS
  have hS3 : 0 < S ^ 3 := pow_pos hS 3
  rcases harm_jet_norm_helpers J hn4 hS with ⟨⟨hσ_nn, _⟩, _, haEff_shift, hf3_aEff⟩
  rcases J.thetaPsi_spec hn_pos hS μ with ⟨⟨hth_pos0, hth_le1_J⟩, _, hth_wub, _⟩
  have hf0_d : (0 : ℤ) < f0.den := by decide
  have hf1_d : (0 : ℤ) < f1.den := by decide
  have hf2_d : (0 : ℤ) < f2.den := by decide
  have hfh_d : (0 : ℤ) < fhalf.den := by decide
  have hf23_d : (0 : ℤ) < f2_3.den := by decide
  have hf83_d : (0 : ℤ) < f8_3.den := by decide
  unfold checkHarmonicUBoxProjAndSx at hchk
  simp only [Bool.and_eq_true, Bool.or_eq_true, and_assoc] at hchk
  rcases hchk with ⟨hth_nn_b, hth_le1_b, hth_cases, hsx_cases⟩
  have hth_nn : 0 ≤ ubx.thetaUb.toReal := by simpa using (fle_iff hf0_d hth_d).mp hth_nn_b
  have hth_ub1 : ubx.thetaUb.toReal ≤ 1 := by simpa using (fle_iff hth_d hf1_d).mp hth_le1_b
  set muAf := fadd mu0 (fmul mu1 sa)
  have hmuA_d : 0 < muAf.den := fadd_den_pos hmu0_d (fmul_den_pos hmu1_d hsa_d)
  set muBf := fadd mu0 (fmul mu1 sb)
  have hmuB_d : 0 < muBf.den := fadd_den_pos hmu0_d (fmul_den_pos hmu1_d hsb_d)
  set muLof := fmin muAf muBf
  have hmuLo_d : 0 < muLof.den := fmin_den_pos hmuA_d hmuB_d
  set muHif := fmax muAf muBf
  have hmuHi_d : 0 < muHif.den := fmax_den_pos hmuA_d hmuB_d
  have hmu_bounds : muLof.toReal ≤ μ ∧ μ ≤ muHif.toReal := by
    dsimp only [muLof, muHif, muAf, muBf, μ, muEff]
    rw [toReal_fmin hmuA_d hmuB_d, toReal_fmax hmuA_d hmuB_d,
      toReal_fadd hmu0_d (fmul_den_pos hmu1_d hsa_d),
      toReal_fadd hmu0_d (fmul_den_pos hmu1_d hsb_d), toReal_fmul, toReal_fmul]
    exact harm_affine_bounds has hsb
  rcases hmu_bounds with ⟨hmu_lo, hmu_hi⟩
  -- 1. `J.thetaPsi μ ≤ ubx.thetaUb.toReal`:
  have hth_ub : J.thetaPsi μ ≤ ubx.thetaUb.toReal := by
    rcases hth_cases with hth1 | ⟨hden_pos_b, hwHi_le_b⟩
    · rw [feq_imp hth_d hf1_d hth1, toReal_f1]; exact hth_le1_J
    · set dMuLof := fadd (fsub muLof f1) hbp.base.invN2Lo
      have hdMuL_d : 0 < dMuLof.den := fadd_den_pos (fsub_den_pos hmuLo_d hf1_d) hinvL_d
      set dMuHif := fadd (fsub muHif f1) hbp.base.invN2Hi
      have hdMuH_d : 0 < dMuHif.den := fadd_den_pos (fsub_den_pos hmuHi_d hf1_d) hinvH_d
      set VLof := fsub ubx.ua (fmul dMuHif sigHi)
      have hVLo_d : 0 < VLof.den := fsub_den_pos hua_d (fmul_den_pos hdMuH_d hsigHi_d)
      set VHif := fsub ubx.ub (fmul dMuLof sigLo)
      have hVHi_d : 0 < VHif.den := fsub_den_pos hub_d (fmul_den_pos hdMuL_d hsigLo_d)
      set VSqLof := ivSqLo VLof VHif
      set denThf := fadd VSqLof wHi
      have hdMuL_eq : dMuLof.toReal = muLof.toReal - 1 + hbp.base.invN2Lo.toReal := by
        dsimp only [dMuLof]
        rw [toReal_fadd (fsub_den_pos hmuLo_d hf1_d) hinvL_d, toReal_fsub hmuLo_d hf1_d, toReal_f1]
      have hdMuH_eq : dMuHif.toReal = muHif.toReal - 1 + hbp.base.invN2Hi.toReal := by
        dsimp only [dMuHif]
        rw [toReal_fadd (fsub_den_pos hmuHi_d hf1_d) hinvH_d, toReal_fsub hmuHi_d hf1_d, toReal_f1]
      have hdMuL_nn : 0 ≤ dMuLof.toReal := by rw [hdMuL_eq]; linarith only [hmuLo_ge1, hinvL0]
      have hdMu_lo : dMuLof.toReal ≤ μ - 1 + 1 / ((n : ℝ) - 2) := by
        rw [hdMuL_eq]; linarith only [hmu_lo, hinvL_le]
      have hdMu_hi : μ - 1 + 1 / ((n : ℝ) - 2) ≤ dMuHif.toReal := by
        rw [hdMuH_eq]; linarith only [hmu_hi, hinvH_ge]
      have hsub_lo : dMuLof.toReal * sigLo.toReal ≤ (μ - 1 + 1 / ((n : ℝ) - 2)) * J.sigmaNorm :=
        mul_le_mul hdMu_lo hsigLo_le hsigLo0 (le_trans hdMuL_nn hdMu_lo)
      have hsub_hi : (μ - 1 + 1 / ((n : ℝ) - 2)) * J.sigmaNorm ≤ dMuHif.toReal * sigHi.toReal :=
        mul_le_mul hdMu_hi hsigHi_ge (le_trans hsigLo0 hsigLo_le)
          (le_trans (le_trans hdMuL_nn hdMu_lo) hdMu_hi)
      set V : ℝ := J.uTilde - (μ - 1 + 1 / ((n : ℝ) - 2)) * J.sigmaNorm
      have hV_lo : VLof.toReal ≤ V := by
        dsimp only [VLof, V]
        rw [toReal_fsub hua_d (fmul_den_pos hdMuH_d hsigHi_d), toReal_fmul]
        linarith only [hua, hsub_hi]
      have hV_hi : V ≤ VHif.toReal := by
        dsimp only [VHif, V]
        rw [toReal_fsub hub_d (fmul_den_pos hdMuL_d hsigLo_d), toReal_fmul]
        linarith only [hub, hsub_lo]
      rcases harm_ivSqLo_sound hVLo_d hVHi_d hV_lo hV_hi with ⟨hVSq_d, _, hVSq_le⟩
      have hdenTh_d : 0 < denThf.den := fadd_den_pos hVSq_d hwHi_d
      have hdenTh_pos : 0 < denThf.toReal := by
        simpa using (flt_iff hf0_d hdenTh_d).mp hden_pos_b
      have hwHi_prod : wHi.toReal ≤ ubx.thetaUb.toReal * denThf.toReal := by
        rw [← toReal_fmul]
        exact (fle_iff hwHi_d (fmul_den_pos hth_d hdenTh_d)).mp hwHi_le_b
      have hdenTh_eq : denThf.toReal = VSqLof.toReal + wHi.toReal := toReal_fadd hVSq_d hwHi_d
      have hV2_eq : (J.aEff + (1 - μ) * J.f3) ^ 2 / S ^ 3 = V ^ 2 := by
        have h := haEff_shift (1 - μ)
        have hv_rw : J.uTilde + ((1 - μ) - 1 / ((n : ℝ) - 2)) * J.sigmaNorm = V := by
          dsimp only [V]; ring
        rwa [hv_rw] at h
      have hwJac_ub : J.wJac ≤ S ^ 3 * wHi.toReal := by
        have hm := (div_le_iff₀' hS3).mp hwHi_le; linarith only [hm]
      have hcoup := hth_wub (S ^ 3 * wHi.toReal) hwJac_ub
      have hcoup_div : (V ^ 2 + wHi.toReal) * J.thetaPsi μ ≤ wHi.toReal := by
        have hdiv := div_le_div_of_nonneg_right hcoup (le_of_lt hS3)
        have hl :
            (((J.aEff + (1 - μ) * J.f3) ^ 2 + S ^ 3 * wHi.toReal) * J.thetaPsi μ) / S ^ 3 =
              (((J.aEff + (1 - μ) * J.f3) ^ 2 / S ^ 3) + wHi.toReal) * J.thetaPsi μ := by
          field_simp [ne_of_gt hS3]
        have hr : (S ^ 3 * wHi.toReal) / S ^ 3 = wHi.toReal := by field_simp [ne_of_gt hS3]
        rw [hl, hr, hV2_eq] at hdiv
        exact hdiv
      have hden_th : denThf.toReal * J.thetaPsi μ ≤ ubx.thetaUb.toReal * denThf.toReal := by
        dsimp only [VSqLof] at hdenTh_eq
        calc
          denThf.toReal * J.thetaPsi μ
              = (ivSqLo VLof VHif).toReal * J.thetaPsi μ + wHi.toReal * J.thetaPsi μ := by
                rw [hdenTh_eq, add_mul]
          _ ≤ V ^ 2 * J.thetaPsi μ + wHi.toReal * J.thetaPsi μ :=
                add_le_add (mul_le_mul_of_nonneg_right hVSq_le hth_pos0) le_rfl
          _ = (V ^ 2 + wHi.toReal) * J.thetaPsi μ := by ring
          _ ≤ wHi.toReal := hcoup_div
          _ ≤ ubx.thetaUb.toReal * denThf.toReal := hwHi_prod
      exact le_of_mul_le_mul_left
        (by linarith [show ubx.thetaUb.toReal * denThf.toReal = denThf.toReal * ubx.thetaUb.toReal by ring, hden_th])
        hdenTh_pos
  -- 2. `sxHarm ≤ ubx.sxUb.toReal`:
  have hsx_ub :
      min 2
        (2 / 3 + (8 / 3) * τ * (J.fDev / S ^ 2 + (J.aEff ^ 2 + J.wJac) / S ^ 3) +
          (8 / 3) * (1 - τ) * (μ - 1) ^ 2 * (J.f3 ^ 2 / S ^ 3) * J.thetaPsi μ) ≤
        ubx.sxUb.toReal := by
    set muShf := fsub muHif f1
    have hmuSh_d : 0 < muShf.den := fsub_den_pos hmuHi_d hf1_d
    set sxShiftf := fmul f8_3 (fmul (fsub f1 hbp.tauLo)
      (fmul (fmul muShf muShf) (fmul sb ubx.thetaUb)))
    have hsxSh_d : 0 < sxShiftf.den :=
      fmul_den_pos hf83_d (fmul_den_pos (fsub_den_pos hf1_d htauL_d)
        (fmul_den_pos (fmul_den_pos hmuSh_d hmuSh_d) (fmul_den_pos hsb_d hth_d)))
    have hsxSh_eq :
        sxShiftf.toReal =
          (8 / 3) * (1 - hbp.tauLo.toReal) * (muHif.toReal - 1) ^ 2 *
            sb.toReal * ubx.thetaUb.toReal := by
      dsimp only [sxShiftf, muShf]
      rw [toReal_fmul, toReal_fmul, toReal_fsub hf1_d htauL_d, toReal_fmul, toReal_fmul,
        toReal_fsub hmuHi_d hf1_d, toReal_fmul, toReal_f8_3, toReal_f1]
      ring
    have htau_0 : 0 ≤ τ := div_nonneg (by linarith only [hn4_r]) (by linarith only [hn4_r])
    have htau_1 : τ ≤ 1 := (div_le_one (by linarith only [hn4_r])).mpr (by linarith)
    have htauHi_nn : 0 ≤ hbp.tauHi.toReal := le_trans htau_0 htauH_ge
    have hsxSh_le :
        (8 / 3) * (1 - τ) * (μ - 1) ^ 2 * (J.f3 ^ 2 / S ^ 3) * J.thetaPsi μ ≤
          sxShiftf.toReal := by
      rw [hsxSh_eq]
      have hμ1 : 0 ≤ μ - 1 := by linarith only [hmuLo_ge1, hmu_lo]
      have hμ_sh : μ - 1 ≤ muHif.toReal - 1 := by linarith only [hmu_hi]
      have hμ_sq : (μ - 1) ^ 2 ≤ (muHif.toReal - 1) ^ 2 := by
        have hp := mul_self_le_mul_self hμ1 hμ_sh
        linarith [show (μ - 1) * (μ - 1) = (μ - 1) ^ 2 by ring,
          show (muHif.toReal - 1) * (muHif.toReal - 1) = (muHif.toReal - 1) ^ 2 by ring, hp]
      have hs_nn : 0 ≤ J.f3 ^ 2 / S ^ 3 := le_trans hsa0 has
      have h1 : (1 - τ) * (μ - 1) ^ 2 ≤ (1 - hbp.tauLo.toReal) * (muHif.toReal - 1) ^ 2 :=
        mul_le_mul (by linarith only [htauL_le]) hμ_sq (sq_nonneg _) (by linarith only [htau_1, htauL_le])
      have h2 : (J.f3 ^ 2 / S ^ 3) * J.thetaPsi μ ≤ sb.toReal * ubx.thetaUb.toReal :=
        mul_le_mul hsb hth_ub hth_pos0 (le_trans hs_nn hsb)
      have hprod := mul_le_mul h1 h2 (mul_nonneg hs_nn hth_pos0)
        (mul_nonneg (by linarith only [htau_1, htauL_le]) (sq_nonneg _))
      have hm := mul_le_mul_of_nonneg_left hprod (by norm_num : (0 : ℝ) ≤ 8 / 3)
      linarith [show (8 / 3 : ℝ) * (((1 - τ) * (μ - 1) ^ 2) * ((J.f3 ^ 2 / S ^ 3) * J.thetaPsi μ)) =
          (8 / 3) * (1 - τ) * (μ - 1) ^ 2 * (J.f3 ^ 2 / S ^ 3) * J.thetaPsi μ by ring,
        show (8 / 3 : ℝ) * (((1 - hbp.tauLo.toReal) * (muHif.toReal - 1) ^ 2) *
          (sb.toReal * ubx.thetaUb.toReal)) =
          (8 / 3) * (1 - hbp.tauLo.toReal) * (muHif.toReal - 1) ^ 2 *
            sb.toReal * ubx.thetaUb.toReal by ring, hm]
    have haw_nn : 0 ≤ J.fDev / S ^ 2 + (J.aEff ^ 2 + J.wJac) / S ^ 3 :=
      add_nonneg hx_nn (div_nonneg (add_nonneg (sq_nonneg _) J.wJac_nonneg) (le_of_lt hS3))
    rcases hsx_cases with (hsx2 | hsx_cub_b) | ⟨hc00, hc01, hc10, hc11⟩
    · rw [feq_imp hsx_d hf2_d hsx2, toReal_f2]; exact min_le_left _ _
    · refine le_trans (min_le_right _ _) ?_
      set suf := fmax (fmul sigLo ubx.ub) (fmul sigHi ubx.ub)
      have hsu_d : 0 < suf.den :=
        fmax_den_pos (fmul_den_pos hsigLo_d hub_d) (fmul_den_pos hsigHi_d hub_d)
      set awxf := fadd (fsub (fadd hbp.base.sigB (fmul hbp.base.cCubHi rtXbHi))
        (fmul hbp.base.invN2Lo sa)) suf
      have hawx_d : 0 < awxf.den :=
        fadd_den_pos
          (fsub_den_pos (fadd_den_pos hsigB_d (fmul_den_pos hcCub_d hrt_d))
            (fmul_den_pos hinvL_d hsa_d))
          hsu_d
      have hsxCub_d : 0 < (sxHarmCubHiFrac sa sigLo sigHi rtXbHi sxShiftf hbp ubx).den :=
        fadd_den_pos (fadd_den_pos hf23_d (fmul_den_pos hf83_d (fmul_den_pos htauH_d hawx_d))) hsxSh_d
      have hr := (fle_iff hsxCub_d hsx_d).mp hsx_cub_b
      unfold sxHarmCubHiFrac at hr
      rw [toReal_fadd (fadd_den_pos hf23_d (fmul_den_pos hf83_d (fmul_den_pos htauH_d hawx_d))) hsxSh_d,
        toReal_fadd hf23_d (fmul_den_pos hf83_d (fmul_den_pos htauH_d hawx_d)),
        toReal_fmul, toReal_fmul, toReal_f2_3, toReal_f8_3] at hr
      have hawx_eq :
          awxf.toReal =
            hbp.base.sigB.toReal + hbp.base.cCubHi.toReal * rtXbHi.toReal -
              hbp.base.invN2Lo.toReal * sa.toReal +
              max (sigLo.toReal * ubx.ub.toReal) (sigHi.toReal * ubx.ub.toReal) := by
        dsimp only [awxf, suf]
        rw [toReal_fadd
          (fsub_den_pos (fadd_den_pos hsigB_d (fmul_den_pos hcCub_d hrt_d))
            (fmul_den_pos hinvL_d hsa_d))
          hsu_d,
          toReal_fsub (fadd_den_pos hsigB_d (fmul_den_pos hcCub_d hrt_d))
            (fmul_den_pos hinvL_d hsa_d),
          toReal_fadd hsigB_d (fmul_den_pos hcCub_d hrt_d),
          toReal_fmax (fmul_den_pos hsigLo_d hub_d) (fmul_den_pos hsigHi_d hub_d)]
        simp only [toReal_fmul]
      have hsxc := J.sx_cubic_deviation_bound hn4 hS
      rw [hf3_aEff] at hsxc
      have hsu_le :
          J.sigmaNorm * J.uTilde ≤
            max (sigLo.toReal * ubx.ub.toReal) (sigHi.toReal * ubx.ub.toReal) := by
        have h1 : J.sigmaNorm * J.uTilde ≤ J.sigmaNorm * ubx.ub.toReal :=
          mul_le_mul_of_nonneg_left hub hσ_nn
        have h2 := (harm_affine_bounds (c0 := 0) (c1 := ubx.ub.toReal) hsigLo_le hsigHi_ge).2
        simp only [zero_add, mul_comm ubx.ub.toReal] at h2
        exact le_trans h1 h2
      have hinv_sa :
          hbp.base.invN2Lo.toReal * sa.toReal ≤ (1 / ((n : ℝ) - 2)) * (J.f3 ^ 2 / S ^ 3) :=
        mul_le_mul hinvL_le has hsa0 (div_nonneg zero_le_one (by linarith only [hn4_r]))
      have hc_nn : 0 ≤ ((n : ℝ) - 2) / Real.sqrt ((n : ℝ) * ((n : ℝ) - 1)) :=
        div_nonneg (by linarith only [hn4_r]) (Real.sqrt_nonneg _)
      have hrt_prod :
          (((n : ℝ) - 2) / Real.sqrt ((n : ℝ) * ((n : ℝ) - 1))) * Real.sqrt (J.fDev / S ^ 2) ≤
            hbp.base.cCubHi.toReal * rtXbHi.toReal :=
        mul_le_mul hcCub_ge hrt_ge (Real.sqrt_nonneg _) (le_trans hc_nn hcCub_ge)
      have hawx_ge : J.fDev / S ^ 2 + (J.aEff ^ 2 + J.wJac) / S ^ 3 ≤ awxf.toReal := by
        rw [hawx_eq]; linarith only [hsxc, hsigB_ge, hrt_prod, hinv_sa, hsu_le]
      have htau_awx :
          τ * (J.fDev / S ^ 2 + (J.aEff ^ 2 + J.wJac) / S ^ 3) ≤ hbp.tauHi.toReal * awxf.toReal :=
        mul_le_mul htauH_ge hawx_ge haw_nn htauHi_nn
      linarith only [hr, htau_awx, hsxSh_le]
    · refine le_trans (min_le_right _ _) ?_
      set cLof := fmul sigLo hbp.base.invN2Lo
      have hcLo_d : 0 < cLof.den := fmul_den_pos hsigLo_d hinvL_d
      set cHif := fmul sigHi hbp.base.invN2Hi
      have hcHi_d : 0 < cHif.den := fmul_den_pos hsigHi_d hinvH_d
      have hsx_corner : ∀ (ue ce : Frac), 0 < ue.den → 0 < ce.den →
          fle (sxHarmCornerFrac xb YMax hbp.base.alphaLo hbp.tauHi sxShiftf ue ce) ubx.sxUb = true →
          2 / 3 + (8 / 3) * (hbp.tauHi.toReal * (xb.toReal +
            ((ue.toReal - ce.toReal) ^ 2 +
              (1 / 2) * (YMax.toReal - hbp.base.alphaLo.toReal * ue.toReal ^ 2)))) +
            sxShiftf.toReal ≤ ubx.sxUb.toReal := by
        intro ue ce hue hce hfle
        have hd_diff : 0 < (fsub ue ce).den := fsub_den_pos hue hce
        have hd_aw : 0 < (fadd (fmul (fsub ue ce) (fsub ue ce))
            (fmul fhalf (fsub YMax (fmul hbp.base.alphaLo (fmul ue ue))))).den :=
          fadd_den_pos (fmul_den_pos hd_diff hd_diff)
            (fmul_den_pos hfh_d (fsub_den_pos hYMax_d (fmul_den_pos halpha_d (fmul_den_pos hue hue))))
        have hd_tot :
            0 < (sxHarmCornerFrac xb YMax hbp.base.alphaLo hbp.tauHi sxShiftf ue ce).den :=
          fadd_den_pos
            (fadd_den_pos hf23_d (fmul_den_pos hf83_d (fmul_den_pos htauH_d (fadd_den_pos hxb_d hd_aw))))
            hsxSh_d
        have hr := (fle_iff hd_tot hsx_d).mp hfle
        unfold sxHarmCornerFrac at hr
        rw [toReal_fadd
          (fadd_den_pos hf23_d (fmul_den_pos hf83_d (fmul_den_pos htauH_d (fadd_den_pos hxb_d hd_aw))))
          hsxSh_d,
          toReal_fadd hf23_d (fmul_den_pos hf83_d (fmul_den_pos htauH_d (fadd_den_pos hxb_d hd_aw))),
          toReal_fmul, toReal_fmul, toReal_fadd hxb_d hd_aw,
          toReal_fadd (fmul_den_pos hd_diff hd_diff)
            (fmul_den_pos hfh_d (fsub_den_pos hYMax_d (fmul_den_pos halpha_d (fmul_den_pos hue hue)))),
          toReal_fmul, toReal_fsub hue hce, toReal_fmul,
          toReal_fsub hYMax_d (fmul_den_pos halpha_d (fmul_den_pos hue hue)),
          toReal_fmul, toReal_fmul, toReal_f2_3, toReal_f8_3, toReal_fhalf] at hr
        linarith [show (ue.toReal - ce.toReal) * (ue.toReal - ce.toReal) =
            (ue.toReal - ce.toReal) ^ 2 by ring,
          show ue.toReal * ue.toReal = ue.toReal ^ 2 by ring, hr]
      have hc_lo : cLof.toReal ≤ J.sigmaNorm * (1 / ((n : ℝ) - 2)) := by
        dsimp only [cLof]; rw [toReal_fmul]
        exact mul_le_mul hsigLo_le hinvL_le hinvL0 (le_trans hsigLo0 hsigLo_le)
      have hc_hi : J.sigmaNorm * (1 / ((n : ℝ) - 2)) ≤ cHif.toReal := by
        dsimp only [cHif]; rw [toReal_fmul]
        have hn2_nn : 0 ≤ 1 / ((n : ℝ) - 2) := div_nonneg zero_le_one (by linarith only [hn4_r])
        exact mul_le_mul hsigHi_ge hinvH_ge hn2_nn (le_trans (le_trans hsigLo0 hsigLo_le) hsigHi_ge)
      have haEff_sq :
          J.aEff ^ 2 / S ^ 3 = (J.uTilde - J.sigmaNorm * (1 / ((n : ℝ) - 2))) ^ 2 := by
        have h0 := haEff_shift 0
        have hrw1 : J.aEff + 0 * J.f3 = J.aEff := by ring
        have hrw2 : J.uTilde + (0 - 1 / ((n : ℝ) - 2)) * J.sigmaNorm =
            J.uTilde - J.sigmaNorm * (1 / ((n : ℝ) - 2)) := by ring
        rwa [hrw1, hrw2] at h0
      have haw_le :
          J.fDev / S ^ 2 + (J.aEff ^ 2 + J.wJac) / S ^ 3 ≤
            J.fDev / S ^ 2 + ((J.uTilde - J.sigmaNorm * (1 / ((n : ℝ) - 2))) ^ 2 +
              (1 / 2) * (YMax.toReal - hbp.base.alphaLo.toReal * J.uTilde ^ 2)) := by
        rw [add_div, haEff_sq]; linarith only [hjac_Y]
      have h4c := harm_sxCorner_le_of_four_corners (YMax := YMax.toReal) hxb halpha_le2 hua hub hc_lo hc_hi
      dsimp only at h4c
      set M4 := max
        (max (xb.toReal + ((ubx.ua.toReal - cLof.toReal) ^ 2 + (1 / 2) * (YMax.toReal - hbp.base.alphaLo.toReal * ubx.ua.toReal ^ 2)))
          (xb.toReal + ((ubx.ua.toReal - cHif.toReal) ^ 2 + (1 / 2) * (YMax.toReal - hbp.base.alphaLo.toReal * ubx.ua.toReal ^ 2))))
        (max (xb.toReal + ((ubx.ub.toReal - cLof.toReal) ^ 2 + (1 / 2) * (YMax.toReal - hbp.base.alphaLo.toReal * ubx.ub.toReal ^ 2)))
          (xb.toReal + ((ubx.ub.toReal - cHif.toReal) ^ 2 + (1 / 2) * (YMax.toReal - hbp.base.alphaLo.toReal * ubx.ub.toReal ^ 2))))
      have haw_M4 : J.fDev / S ^ 2 + (J.aEff ^ 2 + J.wJac) / S ^ 3 ≤ M4 := le_trans haw_le h4c
      have htau_M4 : τ * (J.fDev / S ^ 2 + (J.aEff ^ 2 + J.wJac) / S ^ 3) ≤ hbp.tauHi.toReal * M4 :=
        mul_le_mul htauH_ge haw_M4 haw_nn htauHi_nn
      have hM4_sx : 2 / 3 + (8 / 3) * (hbp.tauHi.toReal * M4) + sxShiftf.toReal ≤ ubx.sxUb.toReal := by
        have hb00 := hsx_corner ubx.ua cLof hua_d hcLo_d hc00
        have hb01 := hsx_corner ubx.ua cHif hua_d hcHi_d hc01
        have hb10 := hsx_corner ubx.ub cLof hub_d hcLo_d hc10
        have hb11 := hsx_corner ubx.ub cHif hub_d hcHi_d hc11
        dsimp only [M4]
        rcases max_cases
          (max (xb.toReal + ((ubx.ua.toReal - cLof.toReal) ^ 2 + (1 / 2) * (YMax.toReal - hbp.base.alphaLo.toReal * ubx.ua.toReal ^ 2)))
            (xb.toReal + ((ubx.ua.toReal - cHif.toReal) ^ 2 + (1 / 2) * (YMax.toReal - hbp.base.alphaLo.toReal * ubx.ua.toReal ^ 2))))
          (max (xb.toReal + ((ubx.ub.toReal - cLof.toReal) ^ 2 + (1 / 2) * (YMax.toReal - hbp.base.alphaLo.toReal * ubx.ub.toReal ^ 2)))
            (xb.toReal + ((ubx.ub.toReal - cHif.toReal) ^ 2 + (1 / 2) * (YMax.toReal - hbp.base.alphaLo.toReal * ubx.ub.toReal ^ 2))))
          with ⟨h1, _⟩ | ⟨h1, _⟩
        · rw [h1]
          rcases max_cases
            (xb.toReal + ((ubx.ua.toReal - cLof.toReal) ^ 2 + (1 / 2) * (YMax.toReal - hbp.base.alphaLo.toReal * ubx.ua.toReal ^ 2)))
            (xb.toReal + ((ubx.ua.toReal - cHif.toReal) ^ 2 + (1 / 2) * (YMax.toReal - hbp.base.alphaLo.toReal * ubx.ua.toReal ^ 2)))
            with ⟨h2, _⟩ | ⟨h2, _⟩ <;> [rw [h2]; rw [h2]] <;> assumption
        · rw [h1]
          rcases max_cases
            (xb.toReal + ((ubx.ub.toReal - cLof.toReal) ^ 2 + (1 / 2) * (YMax.toReal - hbp.base.alphaLo.toReal * ubx.ub.toReal ^ 2)))
            (xb.toReal + ((ubx.ub.toReal - cHif.toReal) ^ 2 + (1 / 2) * (YMax.toReal - hbp.base.alphaLo.toReal * ubx.ub.toReal ^ 2)))
            with ⟨h2, _⟩ | ⟨h2, _⟩ <;> [rw [h2]; rw [h2]] <;> assumption
      have _ := htauL_pos; have _ := htauH_le1
      linarith only [htau_M4, hsxSh_le, hM4_sx]
  exact ⟨hth_nn, hth_ub1, hth_ub, hsx_ub⟩

private theorem harm_x_mul_interval_bounds {xa xb x hLo hHi hVal : ℝ}
    (hxa0 : 0 ≤ xa) (hax : xa ≤ x) (hxb : x ≤ xb)
    (hhL : hLo ≤ hVal) (hhH : hVal ≤ hHi) :
    min (xa * hLo) (xb * hLo) ≤ x * hVal ∧
      x * hVal ≤ max (xa * hHi) (xb * hHi) := by
  have hx0 : 0 ≤ x := le_trans hxa0 hax
  refine ⟨?_, ?_⟩
  · have h1 : x * hLo ≤ x * hVal := mul_le_mul_of_nonneg_left hhL hx0
    have h2 := (harm_affine_bounds (c0 := 0) (c1 := hLo) hax hxb).1
    simp only [zero_add, mul_comm hLo] at h2
    exact le_trans h2 h1
  · have h1 : x * hVal ≤ x * hHi := mul_le_mul_of_nonneg_left hhH hx0
    have h2 := (harm_affine_bounds (c0 := 0) (c1 := hHi) hax hxb).2
    simp only [zero_add, mul_comm hHi] at h2
    exact le_trans h1 h2

private theorem harm_bilinear_numB_le_of_four_corners {Dt c0 bLo bHi b cLo cHi c B : ℝ}
    (hDt : 0 ≤ Dt) (hbL : bLo ≤ b) (hbH : b ≤ bHi) (hcL : cLo ≤ c) (hcH : c ≤ cHi)
    (h00 : Dt * c0 ^ 2 + 2 * (bLo - Dt * c0) * cLo ≤ B)
    (h01 : Dt * c0 ^ 2 + 2 * (bLo - Dt * c0) * cHi ≤ B)
    (h10 : Dt * c0 ^ 2 + 2 * (bHi - Dt * c0) * cLo ≤ B)
    (h11 : Dt * c0 ^ 2 + 2 * (bHi - Dt * c0) * cHi ≤ B) :
    2 * b * c - Dt * c ^ 2 ≤ B := by
  have htan : 2 * b * c - Dt * c ^ 2 ≤ Dt * c0 ^ 2 + 2 * (b - Dt * c0) * c := by
    have hsq : 0 ≤ Dt * (c - c0) ^ 2 := mul_nonneg hDt (sq_nonneg _)
    have hid : (Dt * c0 ^ 2 + 2 * (b - Dt * c0) * c) - (2 * b * c - Dt * c ^ 2) =
        Dt * (c - c0) ^ 2 := by ring
    linarith only [hsq, hid]
  have hbLo_c : Dt * c0 ^ 2 + 2 * (bLo - Dt * c0) * c ≤ B :=
    le_trans (harm_affine_bounds hcL hcH).2 (max_le h00 h01)
  have hbHi_c : Dt * c0 ^ 2 + 2 * (bHi - Dt * c0) * c ≤ B :=
    le_trans (harm_affine_bounds hcL hcH).2 (max_le h10 h11)
  have hid_b : ∀ be : ℝ,
      Dt * c0 ^ 2 + 2 * (be - Dt * c0) * c = (Dt * c0 ^ 2 - 2 * Dt * c0 * c) + (2 * c) * be := by
    intro be; ring
  have hb_c : Dt * c0 ^ 2 + 2 * (b - Dt * c0) * c ≤ B := by
    rw [hid_b b]
    exact le_trans (harm_affine_bounds hbL hbH).2
      (max_le (by rwa [← hid_b bLo]) (by rwa [← hid_b bHi]))
  exact le_trans htan hb_c

private theorem harm_termA_bound_on_strip {γ D tStar u dz dzHi muLo muHi μ : ℝ}
    (hD_pos : 0 < D) (ht_pos : 0 < tStar)
    (hdz_pos : 0 < dz) (hdz_le : dz ≤ dzHi)
    (hmu_lo : muLo ≤ μ) (hmu_hi : μ ≤ muHi) :
    γ * (1 - μ) + dz * (γ * μ - 2 * u) ^ 2 / (D * dz + tStar) ≤
      max (γ * (1 - muLo) + dzHi * (γ * muLo - 2 * u) ^ 2 / (D * dzHi + tStar))
        (γ * (1 - muHi) + dzHi * (γ * muHi - 2 * u) ^ 2 / (D * dzHi + tStar)) := by
  have hdzHi_pos : 0 < dzHi := lt_of_lt_of_le hdz_pos hdz_le
  have hden1 : 0 < D * dz + tStar := add_pos (mul_pos hD_pos hdz_pos) ht_pos
  have hden2 : 0 < D * dzHi + tStar := add_pos (mul_pos hD_pos hdzHi_pos) ht_pos
  have hrat_le : dz / (D * dz + tStar) ≤ dzHi / (D * dzHi + tStar) := by
    rw [div_le_div_iff₀ hden1 hden2]
    have hid : dzHi * (D * dz + tStar) - dz * (D * dzHi + tStar) = (dzHi - dz) * tStar := by ring
    have hnn : 0 ≤ (dzHi - dz) * tStar := mul_nonneg (by linarith only [hdz_le]) (le_of_lt ht_pos)
    linarith only [hid, hnn]
  have hstep1 :
      γ * (1 - μ) + dz * (γ * μ - 2 * u) ^ 2 / (D * dz + tStar) ≤
        γ * (1 - μ) + dzHi * (γ * μ - 2 * u) ^ 2 / (D * dzHi + tStar) := by
    have hr1 : dz * (γ * μ - 2 * u) ^ 2 / (D * dz + tStar) =
        (dz / (D * dz + tStar)) * (γ * μ - 2 * u) ^ 2 := by ring
    have hr2 : dzHi * (γ * μ - 2 * u) ^ 2 / (D * dzHi + tStar) =
        (dzHi / (D * dzHi + tStar)) * (γ * μ - 2 * u) ^ 2 := by ring
    rw [hr1, hr2]
    have hm := mul_le_mul_of_nonneg_right hrat_le (sq_nonneg (γ * μ - 2 * u))
    linarith only [hm]
  set K : ℝ := dzHi / (D * dzHi + tStar)
  have hK_nn : 0 ≤ K := div_nonneg (le_of_lt hdzHi_pos) (le_of_lt hden2)
  have hid_m : ∀ m : ℝ,
      γ * (1 - m) + dzHi * (γ * m - 2 * u) ^ 2 / (D * dzHi + tStar) =
        (γ + 4 * K * u ^ 2) + (-(γ + 4 * K * γ * u)) * m + (K * γ ^ 2) * m ^ 2 := by
    intro m; dsimp only [K]; ring
  set M : ℝ := max (γ * (1 - muLo) + dzHi * (γ * muLo - 2 * u) ^ 2 / (D * dzHi + tStar))
    (γ * (1 - muHi) + dzHi * (γ * muHi - 2 * u) ^ 2 / (D * dzHi + tStar))
  have hstep2 : γ * (1 - μ) + dzHi * (γ * μ - 2 * u) ^ 2 / (D * dzHi + tStar) ≤ M := by
    rw [hid_m μ]
    exact harm_convex_quad_le_of_endpoints hmu_lo hmu_hi (mul_nonneg hK_nn (sq_nonneg γ))
      (by rw [← hid_m muLo]; exact le_max_left _ _)
      (by rw [← hid_m muHi]; exact le_max_right _ _)
  exact le_trans hstep1 hstep2

private theorem checkHarmonicUBoxMaster_sound {n : ℕ} {S : ℝ}
    (J : CSCMinimalHypersurfaceJet n S)
    {sa sb sigLo sigHi xa xb : Frac} {hbp : HarmonicBandSpec}
    {tStar mu0 mu1 : Frac} {ubx : UBoxCert}
    (hBand : HarmonicBandValid hbp n) (hnS : (n : ℝ) < S)
    (hbp_chk : checkHarmonicBandSpec hbp = true)
    (htStar_d : 0 < tStar.den) (htStar_num : 0 < tStar.num)
    (hsa_d : 0 < sa.den) (hsb_d : 0 < sb.den)
    (hsigLo_d : 0 < sigLo.den) (hsigHi_d : 0 < sigHi.den)
    (hxa_d : 0 < xa.den) (hxb_d : 0 < xb.den)
    (hmu0_d : 0 < mu0.den) (hmu1_d : 0 < mu1.den)
    (hua_d : 0 < ubx.ua.den) (hub_d : 0 < ubx.ub.den) (hu_d : 0 < ubx.u.den)
    (hRub_d : 0 < ubx.Rub.den) (hth_d : 0 < ubx.thetaUb.den) (hsx_d : 0 < ubx.sxUb.den)
    (hc0W_d : 0 < ubx.c0Wit.den) (hnumB_d : 0 < ubx.numBHi.den)
    (hu0 : 0 ≤ ubx.u.toReal) (hRub_nn : 0 ≤ ubx.Rub.toReal)
    (hmuLo_ge1 : 1 ≤ (fmin (fadd mu0 (fmul mu1 sa)) (fadd mu0 (fmul mu1 sb))).toReal)
    (hsa0 : 0 ≤ sa.toReal) (has : sa.toReal ≤ J.f3 ^ 2 / S ^ 3)
    (hsb : J.f3 ^ 2 / S ^ 3 ≤ sb.toReal)
    (hsigLo0 : 0 ≤ sigLo.toReal)
    (hsigLo_le : sigLo.toReal ≤ J.sigmaNorm) (hsigHi_ge : J.sigmaNorm ≤ sigHi.toReal)
    (hxa0 : 0 ≤ xa.toReal) (hax : xa.toReal ≤ J.fDev / S ^ 2)
    (hxb : J.fDev / S ^ 2 ≤ xb.toReal)
    (hua : ubx.ua.toReal ≤ J.uTilde) (hub : J.uTilde ≤ ubx.ub.toReal)
    (hth_nn : 0 ≤ ubx.thetaUb.toReal)
    (hth_ub : J.thetaPsi (muEff mu0.toReal mu1.toReal (J.f3 ^ 2 / S ^ 3)) ≤ ubx.thetaUb.toReal)
    (hsx_ub :
      let τ : ℝ := (n : ℝ) / ((n : ℝ) + 4)
      let μ : ℝ := muEff mu0.toReal mu1.toReal (J.f3 ^ 2 / S ^ 3)
      min 2
        (2 / 3 + (8 / 3) * τ * (J.fDev / S ^ 2 + (J.aEff ^ 2 + J.wJac) / S ^ 3) +
          (8 / 3) * (1 - τ) * (μ - 1) ^ 2 * (J.f3 ^ 2 / S ^ 3) * J.thetaPsi μ) ≤
        ubx.sxUb.toReal)
    (hchk : checkHarmonicUBoxMaster sa sb sigLo sigHi xa xb hbp tStar mu0 mu1 ubx = true) :
    let τ : ℝ := (n : ℝ) / ((n : ℝ) + 4)
    let x : ℝ := J.fDev / S ^ 2
    let s : ℝ := J.f3 ^ 2 / S ^ 3
    let μ : ℝ := muEff mu0.toReal mu1.toReal s
    let θ : ℝ := J.thetaPsi μ
    let γ : ℝ := 4 + (8 / 3) * ubx.u.toReal
    let D : ℝ := 15 + 4 * ubx.u.toReal
    let dzHarm : ℝ := (2 - (n : ℝ) / ((n : ℝ) + 2) + 2 * τ * (x + s) + 2 * (1 - τ) * x * θ) / 3
    let sxHarm : ℝ :=
      min 2
        (2 / 3 + (8 / 3) * τ * (x + (J.aEff ^ 2 + J.wJac) / S ^ 3) +
          (8 / 3) * (1 - τ) * (μ - 1) ^ 2 * s * θ)
    let hHarm : ℝ := τ * (J.aEff + J.f3) + (1 - τ) * (μ - 1) * θ * J.f3
    let B_C : ℝ := (γ * μ - 2 * ubx.u.toReal) * J.f3
    let cs_ts : ℝ := ((1 / 2) * (1 - τ) * tStar.toReal) * J.f3 - (4 / 3) * ubx.u.toReal * x * hHarm
    ((2 + 3 / (2 * (n : ℝ)) - (3 / 8) * (1 - τ)) * tStar.toReal -
        (1 - 1 / (n : ℝ) + 4 * ubx.u.toReal / (3 * (n : ℝ)))) +
      γ * (1 - μ) * s +
      (dzHarm * B_C ^ 2 + 2 * B_C * cs_ts - (D / tStar.toReal) * cs_ts ^ 2) /
        ((D * dzHarm + tStar.toReal) * S ^ 3) +
      ((-(3 / 2 + 2 * ubx.u.toReal) + ubx.u.toReal ^ 2 * sxHarm) / tStar.toReal +
        γ - 2 * (1 - τ) * ubx.u.toReal) * x +
      ubx.Rub.toReal * θ * x < 0 := by
  intro τ x s μ θ γ D dzHarm sxHarm hHarm B_C cs_ts
  unfold checkHarmonicBandSpec checkBandSpec at hbp_chk
  simp only [Bool.and_eq_true, posDen_iff, and_assoc] at hbp_chk
  rcases hbp_chk with ⟨hsigA_d, hsigB_d, hinvL_d, hinvH_d, _, hrhoL_d, hrhoH_d, _,
    htauL_d, htauH_d, _⟩
  rcases hBand with ⟨hBase, htauL_pos, htauL_le, htauH_ge, htauH_le1, _⟩
  rcases hBase with ⟨hn4, _, hsigA_le, hsigB_ge, _, hinvL_le, hinvH_ge, hinvH_le1,
    _, _, _, _, hrhoLo_le, hrhoHi_ge, hrhoHi_le1, _⟩
  have hn_pos : 0 < n := by omega
  have hn4_r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
  have hS : 0 < S := lt_trans (by linarith only [hn4_r]) hnS
  rcases J.thetaPsi_spec hn_pos hS μ with ⟨⟨hth0, _⟩, _, _, _⟩
  rcases harm_jet_norm_helpers J hn4 hS with ⟨⟨hσ_nn, _⟩, _, _, _⟩
  have htStar_pos : 0 < tStar.toReal :=
    div_pos (Int.cast_pos.mpr htStar_num) (Int.cast_pos.mpr htStar_d)
  have hf0_d : (0 : ℤ) < f0.den := by decide
  have hf1_d : (0 : ℤ) < f1.den := by decide
  have hf2_d : (0 : ℤ) < f2.den := by decide
  have hf4_d : (0 : ℤ) < f4.den := by decide
  have hf15_d : (0 : ℤ) < f15.den := by decide
  have hfh_d : (0 : ℤ) < fhalf.den := by decide
  have hf38_d : (0 : ℤ) < f3_8.den := by decide
  have hf32_d : (0 : ℤ) < f3_2.den := by decide
  have hfm32_d : (0 : ℤ) < fm3_2.den := by decide
  have hf83_d : (0 : ℤ) < f8_3.den := by decide
  have hf43_d : (0 : ℤ) < f4_3.den := by decide
  have hf13_d : (0 : ℤ) < f1_3.den := by decide
  unfold checkHarmonicUBoxMaster at hchk
  simp only [Bool.and_eq_true, and_assoc] at hchk
  rcases hchk with ⟨hnb00, hnb01, hnb10, hnb11, htot_lt_b⟩
  set gammaf := fadd f4 (fmul f8_3 ubx.u)
  have hgam_d : 0 < gammaf.den := fadd_den_pos hf4_d (fmul_den_pos hf83_d hu_d)
  have hgam_eq : gammaf.toReal = γ := by
    dsimp only [gammaf, γ]; rw [toReal_fadd hf4_d (fmul_den_pos hf83_d hu_d), toReal_fmul,
      toReal_f4, toReal_f8_3]
  set Df := fadd f15 (fmul f4 ubx.u)
  have hD_d : 0 < Df.den := fadd_den_pos hf15_d (fmul_den_pos hf4_d hu_d)
  have hD_eq : Df.toReal = D := by
    dsimp only [Df, D]; rw [toReal_fadd hf15_d (fmul_den_pos hf4_d hu_d), toReal_fmul,
      toReal_f15, toReal_f4]
  have hD_pos : 0 < D := by dsimp only [D]; linarith only [hu0]
  set muAf := fadd mu0 (fmul mu1 sa)
  have hmuA_d : 0 < muAf.den := fadd_den_pos hmu0_d (fmul_den_pos hmu1_d hsa_d)
  set muBf := fadd mu0 (fmul mu1 sb)
  have hmuB_d : 0 < muBf.den := fadd_den_pos hmu0_d (fmul_den_pos hmu1_d hsb_d)
  set muLof := fmin muAf muBf
  have hmuLo_d : 0 < muLof.den := fmin_den_pos hmuA_d hmuB_d
  set muHif := fmax muAf muBf
  have hmuHi_d : 0 < muHif.den := fmax_den_pos hmuA_d hmuB_d
  have hmu_bounds : muLof.toReal ≤ μ ∧ μ ≤ muHif.toReal := by
    dsimp only [muLof, muHif, muAf, muBf, μ, muEff]
    rw [toReal_fmin hmuA_d hmuB_d, toReal_fmax hmuA_d hmuB_d,
      toReal_fadd hmu0_d (fmul_den_pos hmu1_d hsa_d),
      toReal_fadd hmu0_d (fmul_den_pos hmu1_d hsb_d), toReal_fmul, toReal_fmul]
    exact harm_affine_bounds has hsb
  rcases hmu_bounds with ⟨hmu_lo, hmu_hi⟩
  -- 1. `c0Hi` bound:
  set linSigf := fsub f1 (fmul f4_3 ubx.u)
  have hlin_d : 0 < linSigf.den := fsub_den_pos hf1_d (fmul_den_pos hf43_d hu_d)
  set linSigHif := if fle f0 linSigf then fmul linSigf hbp.base.sigB else fmul linSigf hbp.base.sigA
  have hlinHi_d : 0 < linSigHif.den := by
    dsimp only [linSigHif]; split_ifs
    · exact fmul_den_pos hlin_d hsigB_d
    · exact fmul_den_pos hlin_d hsigA_d
  set c0Slopef := fsub (fadd f2 (fmul f3_2 hbp.base.sigB)) (fmul f3_8 (fsub f1 hbp.tauHi))
  have hc0Sl_d : 0 < c0Slopef.den :=
    fsub_den_pos (fadd_den_pos hf2_d (fmul_den_pos hf32_d hsigB_d))
      (fmul_den_pos hf38_d (fsub_den_pos hf1_d htauH_d))
  set c0Hif := fadd (fsub (fmul c0Slopef tStar) f1) linSigHif
  have hc0Hi_d : 0 < c0Hif.den :=
    fadd_den_pos (fsub_den_pos (fmul_den_pos hc0Sl_d htStar_d) hf1_d) hlinHi_d
  have hc0_ub :
      (2 + 3 / (2 * (n : ℝ)) - (3 / 8) * (1 - τ)) * tStar.toReal -
          (1 - 1 / (n : ℝ) + 4 * ubx.u.toReal / (3 * (n : ℝ))) ≤
        c0Hif.toReal := by
    have hlinHi_ub : (1 - (4 / 3) * ubx.u.toReal) * (1 / (n : ℝ)) ≤ linSigHif.toReal := by
      have hlin_eq : linSigf.toReal = 1 - (4 / 3) * ubx.u.toReal := by
        dsimp only [linSigf]
        rw [toReal_fsub hf1_d (fmul_den_pos hf43_d hu_d), toReal_fmul, toReal_f1, toReal_f4_3]
      dsimp only [linSigHif]
      split_ifs with hl0
      · rw [toReal_fmul, hlin_eq]
        have hnn : 0 ≤ 1 - (4 / 3) * ubx.u.toReal := by
          rw [← hlin_eq]; simpa using (fle_iff hf0_d hlin_d).mp hl0
        exact mul_le_mul_of_nonneg_left hsigB_ge hnn
      · rw [toReal_fmul, hlin_eq]
        have hneg : 1 - (4 / 3) * ubx.u.toReal ≤ 0 := by
          rw [← hlin_eq]
          have hnot : ¬ (0 : ℝ) ≤ linSigf.toReal := fun h =>
            hl0 ((fle_iff hf0_d hlin_d).mpr (by simpa using h))
          linarith only [hnot]
        exact mul_le_mul_of_nonpos_left hsigA_le hneg
    have hc0Hi_eq :
        c0Hif.toReal =
          (2 + (3 / 2) * hbp.base.sigB.toReal - (3 / 8) * (1 - hbp.tauHi.toReal)) * tStar.toReal -
            1 + linSigHif.toReal := by
      dsimp only [c0Hif, c0Slopef]
      rw [toReal_fadd (fsub_den_pos (fmul_den_pos hc0Sl_d htStar_d) hf1_d) hlinHi_d,
        toReal_fsub (fmul_den_pos hc0Sl_d htStar_d) hf1_d,
        toReal_fmul,
        toReal_fsub (fadd_den_pos hf2_d (fmul_den_pos hf32_d hsigB_d))
          (fmul_den_pos hf38_d (fsub_den_pos hf1_d htauH_d)),
        toReal_fadd hf2_d (fmul_den_pos hf32_d hsigB_d),
        toReal_fmul, toReal_fmul, toReal_fsub hf1_d htauH_d,
        toReal_f1, toReal_f2, toReal_f3_2, toReal_f3_8]
    have hrew :
        (2 + 3 / (2 * (n : ℝ)) - (3 / 8) * (1 - τ)) * tStar.toReal -
            (1 - 1 / (n : ℝ) + 4 * ubx.u.toReal / (3 * (n : ℝ))) =
          (2 + (3 / 2) * (1 / (n : ℝ)) - (3 / 8) * (1 - τ)) * tStar.toReal - 1 +
            (1 - (4 / 3) * ubx.u.toReal) * (1 / (n : ℝ)) := by
      field_simp [show (n : ℝ) ≠ 0 by linarith only [hn4_r]]; ring
    have hsl_le := mul_le_mul_of_nonneg_right
      (by linarith only [hsigB_ge, htauH_ge] :
        2 + (3 / 2) * (1 / (n : ℝ)) - (3 / 8) * (1 - τ) ≤
          2 + (3 / 2) * hbp.base.sigB.toReal - (3 / 8) * (1 - hbp.tauHi.toReal))
      (le_of_lt htStar_pos)
    rw [hrew, hc0Hi_eq]
    linarith only [hlinHi_ub, hsl_le]
  clear_value linSigf linSigHif c0Slopef c0Hif
  -- 2. `xTermHi` bound:
  set cxHif := fsub
    (fadd (fdiv (fadd (fsub fm3_2 (fmul f2 ubx.u)) (fmul (fmul ubx.u ubx.u) ubx.sxUb)) tStar) gammaf)
    (fmul f2 (fmul (fsub f1 hbp.tauHi) ubx.u))
  have hcxHi_d : 0 < cxHif.den :=
    fsub_den_pos
      (fadd_den_pos
        (fdiv_den_pos
          (fadd_den_pos (fsub_den_pos hfm32_d (fmul_den_pos hf2_d hu_d))
            (fmul_den_pos (fmul_den_pos hu_d hu_d) hsx_d))
          htStar_num)
        hgam_d)
      (fmul_den_pos hf2_d (fmul_den_pos (fsub_den_pos hf1_d htauH_d) hu_d))
  set slopeXf := fadd cxHif (fmul ubx.Rub ubx.thetaUb)
  have hslope_d : 0 < slopeXf.den := fadd_den_pos hcxHi_d (fmul_den_pos hRub_d hth_d)
  set xTermHif := fmax (fmul slopeXf xa) (fmul slopeXf xb)
  have hxTerm_d : 0 < xTermHif.den :=
    fmax_den_pos (fmul_den_pos hslope_d hxa_d) (fmul_den_pos hslope_d hxb_d)
  have hxTerm_ub :
      ((-(3 / 2 + 2 * ubx.u.toReal) + ubx.u.toReal ^ 2 * sxHarm) / tStar.toReal +
          γ - 2 * (1 - τ) * ubx.u.toReal) * x +
        ubx.Rub.toReal * θ * x ≤
      xTermHif.toReal := by
    have hcxHi_eq :
        cxHif.toReal =
          (-(3 / 2 + 2 * ubx.u.toReal) + ubx.u.toReal ^ 2 * ubx.sxUb.toReal) / tStar.toReal +
            γ - 2 * (1 - hbp.tauHi.toReal) * ubx.u.toReal := by
      dsimp only [cxHif]
      rw [toReal_fsub
        (fadd_den_pos
          (fdiv_den_pos
            (fadd_den_pos (fsub_den_pos hfm32_d (fmul_den_pos hf2_d hu_d))
              (fmul_den_pos (fmul_den_pos hu_d hu_d) hsx_d))
            htStar_num)
          hgam_d)
        (fmul_den_pos hf2_d (fmul_den_pos (fsub_den_pos hf1_d htauH_d) hu_d)),
        toReal_fadd
          (fdiv_den_pos
            (fadd_den_pos (fsub_den_pos hfm32_d (fmul_den_pos hf2_d hu_d))
              (fmul_den_pos (fmul_den_pos hu_d hu_d) hsx_d))
            htStar_num)
          hgam_d,
        toReal_fdiv
          (fadd_den_pos (fsub_den_pos hfm32_d (fmul_den_pos hf2_d hu_d))
            (fmul_den_pos (fmul_den_pos hu_d hu_d) hsx_d))
          htStar_d htStar_num,
        toReal_fadd (fsub_den_pos hfm32_d (fmul_den_pos hf2_d hu_d))
          (fmul_den_pos (fmul_den_pos hu_d hu_d) hsx_d),
        toReal_fsub hfm32_d (fmul_den_pos hf2_d hu_d),
        hgam_eq]
      simp only [toReal_fmul, toReal_fsub hf1_d htauH_d, toReal_fm3_2, toReal_f2, toReal_f1]; ring
    have hcx_le :
        (-(3 / 2 + 2 * ubx.u.toReal) + ubx.u.toReal ^ 2 * sxHarm) / tStar.toReal +
            γ - 2 * (1 - τ) * ubx.u.toReal ≤
          cxHif.toReal := by
      rw [hcxHi_eq]
      have hu2_sx : ubx.u.toReal ^ 2 * sxHarm ≤ ubx.u.toReal ^ 2 * ubx.sxUb.toReal :=
        mul_le_mul_of_nonneg_left hsx_ub (sq_nonneg _)
      have hd_le := div_le_div_of_nonneg_right
        (by linarith only [hu2_sx] :
          -(3 / 2 + 2 * ubx.u.toReal) + ubx.u.toReal ^ 2 * sxHarm ≤
            -(3 / 2 + 2 * ubx.u.toReal) + ubx.u.toReal ^ 2 * ubx.sxUb.toReal)
        (le_of_lt htStar_pos)
      have htau_u :
          2 * (1 - hbp.tauHi.toReal) * ubx.u.toReal ≤ 2 * (1 - τ) * ubx.u.toReal :=
        mul_le_mul_of_nonneg_right (by linarith only [htauH_ge]) hu0
      linarith only [hd_le, htau_u]
    have hx_nn : 0 ≤ x := le_trans hxa0 hax
    have hslope_eq : slopeXf.toReal = cxHif.toReal + ubx.Rub.toReal * ubx.thetaUb.toReal := by
      dsimp only [slopeXf]; rw [toReal_fadd hcxHi_d (fmul_den_pos hRub_d hth_d), toReal_fmul]
    have hstep1 :
        ((-(3 / 2 + 2 * ubx.u.toReal) + ubx.u.toReal ^ 2 * sxHarm) / tStar.toReal +
            γ - 2 * (1 - τ) * ubx.u.toReal) * x +
          ubx.Rub.toReal * θ * x ≤
        slopeXf.toReal * x := by
      rw [hslope_eq]
      have hm1 := mul_le_mul_of_nonneg_right hcx_le hx_nn
      have hm2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hth_ub hRub_nn) hx_nn
      linarith [show (cxHif.toReal + ubx.Rub.toReal * ubx.thetaUb.toReal) * x =
        cxHif.toReal * x + (ubx.Rub.toReal * ubx.thetaUb.toReal) * x by ring, hm1, hm2]
    have hxTerm_eq :
        xTermHif.toReal = max (slopeXf.toReal * xa.toReal) (slopeXf.toReal * xb.toReal) := by
      dsimp only [xTermHif]
      rw [toReal_fmax (fmul_den_pos hslope_d hxa_d) (fmul_den_pos hslope_d hxb_d),
        toReal_fmul, toReal_fmul]
    have hstep2 : slopeXf.toReal * x ≤ xTermHif.toReal := by
      rw [hxTerm_eq]
      simpa using (harm_affine_bounds (c0 := 0) (c1 := slopeXf.toReal) hax hxb).2
    exact le_trans hstep1 hstep2
  clear_value cxHif slopeXf xTermHif
  -- 3. `dzLo`, `dzHi`, `termAHi`:
  set dzLof := fmul f1_3 (fadd (fsub f2 hbp.base.rhoHi) (fmul f2 (fmul hbp.tauLo (fadd xa sa))))
  have hdzLo_d : 0 < dzLof.den :=
    fmul_den_pos hf13_d (fadd_den_pos (fsub_den_pos hf2_d hrhoH_d)
      (fmul_den_pos hf2_d (fmul_den_pos htauL_d (fadd_den_pos hxa_d hsa_d))))
  have hdzLo_eq :
      dzLof.toReal = (2 - hbp.base.rhoHi.toReal + 2 * hbp.tauLo.toReal * (xa.toReal + sa.toReal)) / 3 := by
    dsimp only [dzLof]
    rw [toReal_fmul,
      toReal_fadd (fsub_den_pos hf2_d hrhoH_d)
        (fmul_den_pos hf2_d (fmul_den_pos htauL_d (fadd_den_pos hxa_d hsa_d))),
      toReal_fsub hf2_d hrhoH_d, toReal_fmul, toReal_fmul, toReal_fadd hxa_d hsa_d,
      toReal_f1_3, toReal_f2]
    ring
  set dzHif := fmul f1_3
    (fadd (fadd (fsub f2 hbp.base.rhoLo) (fmul f2 (fmul hbp.tauHi (fadd xb sb))))
      (fmul f2 (fmul (fsub f1 hbp.tauLo) (fmul xb ubx.thetaUb))))
  have hdzHi_d : 0 < dzHif.den :=
    fmul_den_pos hf13_d
      (fadd_den_pos
        (fadd_den_pos (fsub_den_pos hf2_d hrhoL_d)
          (fmul_den_pos hf2_d (fmul_den_pos htauH_d (fadd_den_pos hxb_d hsb_d))))
        (fmul_den_pos hf2_d (fmul_den_pos (fsub_den_pos hf1_d htauL_d) (fmul_den_pos hxb_d hth_d))))
  have hdzHi_eq :
      dzHif.toReal =
        (2 - hbp.base.rhoLo.toReal + 2 * hbp.tauHi.toReal * (xb.toReal + sb.toReal) +
          2 * (1 - hbp.tauLo.toReal) * xb.toReal * ubx.thetaUb.toReal) / 3 := by
    dsimp only [dzHif]
    rw [toReal_fmul,
      toReal_fadd
        (fadd_den_pos (fsub_den_pos hf2_d hrhoL_d)
          (fmul_den_pos hf2_d (fmul_den_pos htauH_d (fadd_den_pos hxb_d hsb_d))))
        (fmul_den_pos hf2_d (fmul_den_pos (fsub_den_pos hf1_d htauL_d) (fmul_den_pos hxb_d hth_d))),
      toReal_fadd (fsub_den_pos hf2_d hrhoL_d)
        (fmul_den_pos hf2_d (fmul_den_pos htauH_d (fadd_den_pos hxb_d hsb_d))),
      toReal_fsub hf2_d hrhoL_d, toReal_fmul, toReal_fmul, toReal_fadd hxb_d hsb_d,
      toReal_fmul, toReal_fmul, toReal_fsub hf1_d htauL_d, toReal_fmul,
      toReal_f1_3, toReal_f2, toReal_f1]
    ring
  clear_value dzLof dzHif
  have htau_0 : 0 ≤ τ := div_nonneg (by linarith only [hn4_r]) (by linarith only [hn4_r])
  have htau_1 : τ ≤ 1 := (div_le_one (by linarith only [hn4_r])).mpr (by linarith)
  have hx_nn : 0 ≤ x := le_trans hxa0 hax
  have hs_nn : 0 ≤ s := le_trans hsa0 has
  have hdzLo_pos : 0 < dzLof.toReal := by
    rw [hdzLo_eq]
    have hp : 0 ≤ 2 * hbp.tauLo.toReal * (xa.toReal + sa.toReal) :=
      mul_nonneg (by linarith only [htauL_pos]) (by linarith only [hxa0, hsa0])
    linarith only [hrhoHi_le1, hp]
  have hdz_ge_Lo : dzLof.toReal ≤ dzHarm := by
    rw [hdzLo_eq]; dsimp only [dzHarm]
    have hm1 : hbp.tauLo.toReal * (xa.toReal + sa.toReal) ≤ τ * (x + s) :=
      mul_le_mul htauL_le (by linarith only [hax, has]) (by linarith only [hxa0, hsa0]) htau_0
    have hm2 : 0 ≤ 2 * (1 - τ) * x * θ :=
      mul_nonneg (mul_nonneg (by linarith only [htau_1]) hx_nn) hth0
    linarith only [hrhoHi_ge, hm1, hm2]
  have hdz_le_Hi : dzHarm ≤ dzHif.toReal := by
    rw [hdzHi_eq]; dsimp only [dzHarm]
    have hm1 : τ * (x + s) ≤ hbp.tauHi.toReal * (xb.toReal + sb.toReal) :=
      mul_le_mul htauH_ge (by linarith only [hxb, hsb]) (by linarith only [hx_nn, hs_nn])
        (le_trans htau_0 htauH_ge)
    have hm2 : (1 - τ) * (x * θ) ≤ (1 - hbp.tauLo.toReal) * (xb.toReal * ubx.thetaUb.toReal) :=
      mul_le_mul (by linarith only [htauL_le])
        (mul_le_mul hxb hth_ub hth0 (le_trans hx_nn hxb))
        (mul_nonneg hx_nn hth0) (by linarith only [htau_1, htauL_le])
    linarith only [hrhoLo_le, hm1, hm2]
  have hdz_pos : 0 < dzHarm := lt_of_lt_of_le hdzLo_pos hdz_ge_Lo
  have hdzHi_pos : 0 < dzHif.toReal := lt_of_lt_of_le hdz_pos hdz_le_Hi
  set denLof := fadd (fmul Df dzLof) tStar
  have hdenLo_d : 0 < denLof.den := fadd_den_pos (fmul_den_pos hD_d hdzLo_d) htStar_d
  have hdenLo_eq : denLof.toReal = D * dzLof.toReal + tStar.toReal := by
    dsimp only [denLof]; rw [toReal_fadd (fmul_den_pos hD_d hdzLo_d) htStar_d, toReal_fmul, hD_eq]
  have hdenLo_pos : 0 < denLof.toReal := by
    rw [hdenLo_eq]; exact add_pos (mul_pos hD_pos hdzLo_pos) htStar_pos
  have hdenLo_num : 0 < denLof.num := harm_pos_num_of_pos_toReal hdenLo_d hdenLo_pos
  set denHif := fadd (fmul Df dzHif) tStar
  have hdenHi_d : 0 < denHif.den := fadd_den_pos (fmul_den_pos hD_d hdzHi_d) htStar_d
  have hdenHi_eq : denHif.toReal = D * dzHif.toReal + tStar.toReal := by
    dsimp only [denHif]; rw [toReal_fadd (fmul_den_pos hD_d hdzHi_d) htStar_d, toReal_fmul, hD_eq]
  have hdenHi_pos : 0 < denHif.toReal := by
    rw [hdenHi_eq]; exact add_pos (mul_pos hD_pos hdzHi_pos) htStar_pos
  have hdenHi_num : 0 < denHif.num := harm_pos_num_of_pos_toReal hdenHi_d hdenHi_pos
  have htermA_ep : ∀ (mf : Frac), 0 < mf.den →
      0 < (termAAtFrac gammaf Df tStar dzHif ubx.u mf).den ∧
        (termAAtFrac gammaf Df tStar dzHif ubx.u mf).toReal =
          γ * (1 - mf.toReal) +
            dzHif.toReal * (γ * mf.toReal - 2 * ubx.u.toReal) ^ 2 /
              (D * dzHif.toReal + tStar.toReal) := by
    intro mf hmf
    unfold termAAtFrac
    have hnum_d : 0 < (fsub (fmul gammaf mf) (fmul f2 ubx.u)).den :=
      fsub_den_pos (fmul_den_pos hgam_d hmf) (fmul_den_pos hf2_d hu_d)
    have hd : 0 < (fadd (fmul gammaf (fsub f1 mf))
        (fdiv (fmul dzHif (fmul (fsub (fmul gammaf mf) (fmul f2 ubx.u))
          (fsub (fmul gammaf mf) (fmul f2 ubx.u)))) denHif)).den :=
      fadd_den_pos (fmul_den_pos hgam_d (fsub_den_pos hf1_d hmf))
        (fdiv_den_pos (fmul_den_pos hdzHi_d (fmul_den_pos hnum_d hnum_d)) hdenHi_num)
    refine ⟨hd, ?_⟩
    clear_value gammaf Df
    rw [toReal_fadd (fmul_den_pos hgam_d (fsub_den_pos hf1_d hmf))
      (fdiv_den_pos (fmul_den_pos hdzHi_d (fmul_den_pos hnum_d hnum_d)) hdenHi_num),
      toReal_fmul, toReal_fsub hf1_d hmf,
      toReal_fdiv (fmul_den_pos hdzHi_d (fmul_den_pos hnum_d hnum_d)) hdenHi_d hdenHi_num]
    simp only [toReal_fmul, toReal_fsub (fmul_den_pos hgam_d hmf) (fmul_den_pos hf2_d hu_d),
      hgam_eq, hdenHi_eq, toReal_f1, toReal_f2]
    ring
  rcases htermA_ep muLof hmuLo_d with ⟨htAL_d, htAL_eq⟩
  rcases htermA_ep muHif hmuHi_d with ⟨htAH_d, htAH_eq⟩
  set csHif := fmax (termAAtFrac gammaf Df tStar dzHif ubx.u muLof)
    (termAAtFrac gammaf Df tStar dzHif ubx.u muHif)
  have hcsHi_d : 0 < csHif.den := fmax_den_pos htAL_d htAH_d
  set termAHif := if fle f0 csHif then fmul sb csHif else fmul sa csHif
  have htermAHi_d : 0 < termAHif.den := by
    dsimp only [termAHif]; split_ifs
    · exact fmul_den_pos hsb_d hcsHi_d
    · exact fmul_den_pos hsa_d hcsHi_d
  have htermA_ub :
      γ * (1 - μ) * s + (dzHarm * (γ * μ - 2 * ubx.u.toReal) ^ 2 / (D * dzHarm + tStar.toReal)) * s ≤
        termAHif.toReal := by
    have hcs_le :
        γ * (1 - μ) + dzHarm * (γ * μ - 2 * ubx.u.toReal) ^ 2 / (D * dzHarm + tStar.toReal) ≤
          csHif.toReal := by
      dsimp only [csHif]
      rw [toReal_fmax htAL_d htAH_d, htAL_eq, htAH_eq]
      exact harm_termA_bound_on_strip hD_pos htStar_pos hdz_pos hdz_le_Hi hmu_lo hmu_hi
    have hs1 :
        (γ * (1 - μ) + dzHarm * (γ * μ - 2 * ubx.u.toReal) ^ 2 / (D * dzHarm + tStar.toReal)) * s ≤
          csHif.toReal * s :=
      mul_le_mul_of_nonneg_right hcs_le hs_nn
    rw [show γ * (1 - μ) * s +
        (dzHarm * (γ * μ - 2 * ubx.u.toReal) ^ 2 / (D * dzHarm + tStar.toReal)) * s =
      (γ * (1 - μ) + dzHarm * (γ * μ - 2 * ubx.u.toReal) ^ 2 / (D * dzHarm + tStar.toReal)) * s by ring]
    dsimp only [termAHif]
    split_ifs with hcs0
    · rw [toReal_fmul]
      have hnn : 0 ≤ csHif.toReal := by simpa using (fle_iff hf0_d hcsHi_d).mp hcs0
      have hm := mul_le_mul_of_nonneg_left hsb hnn
      linarith [show csHif.toReal * sb.toReal = sb.toReal * csHif.toReal by ring, hs1, hm]
    · rw [toReal_fmul]
      have hneg : csHif.toReal ≤ 0 := by
        have hnot : ¬ (0 : ℝ) ≤ csHif.toReal := fun h =>
          hcs0 ((fle_iff hf0_d hcsHi_d).mpr (by simpa using h))
        linarith only [hnot]
      have hm := mul_le_mul_of_nonpos_left has hneg
      linarith [show csHif.toReal * sa.toReal = sa.toReal * csHif.toReal by ring, hs1, hm]
  clear_value csHif termAHif
  -- 4. `termBHi` bound via 4-corner bilinear tangent bound:
  set bLof := fmul (fsub (fmul gammaf muLof) (fmul f2 ubx.u)) sigLo
  have hbLo_d : 0 < bLof.den :=
    fmul_den_pos (fsub_den_pos (fmul_den_pos hgam_d hmuLo_d) (fmul_den_pos hf2_d hu_d)) hsigLo_d
  set bHif := fmul (fsub (fmul gammaf muHif) (fmul f2 ubx.u)) sigHi
  have hbHi_d : 0 < bHif.den :=
    fmul_den_pos (fsub_den_pos (fmul_den_pos hgam_d hmuHi_d) (fmul_den_pos hf2_d hu_d)) hsigHi_d
  set asLof := fadd ubx.ua (fmul (fsub f1 hbp.base.invN2Hi) sigLo)
  have hasLo_d : 0 < asLof.den :=
    fadd_den_pos hua_d (fmul_den_pos (fsub_den_pos hf1_d hinvH_d) hsigLo_d)
  set asHif := fadd ubx.ub (fmul (fsub f1 hbp.base.invN2Lo) sigHi)
  have hasHi_d : 0 < asHif.den :=
    fadd_den_pos hub_d (fmul_den_pos (fsub_den_pos hf1_d hinvL_d) hsigHi_d)
  set hLof := fmin (fmul hbp.tauLo asLof) (fmul hbp.tauHi asLof)
  have hhLo_d : 0 < hLof.den :=
    fmin_den_pos (fmul_den_pos htauL_d hasLo_d) (fmul_den_pos htauH_d hasLo_d)
  set hHif := fadd (fmax (fmul hbp.tauLo asHif) (fmul hbp.tauHi asHif))
    (fmul (fsub f1 hbp.tauLo) (fmul (fsub muHif f1) (fmul ubx.thetaUb sigHi)))
  have hhHi_d : 0 < hHif.den :=
    fadd_den_pos (fmax_den_pos (fmul_den_pos htauL_d hasHi_d) (fmul_den_pos htauH_d hasHi_d))
      (fmul_den_pos (fsub_den_pos hf1_d htauL_d)
        (fmul_den_pos (fsub_den_pos hmuHi_d hf1_d) (fmul_den_pos hth_d hsigHi_d)))
  set xhLof := fmin (fmul xa hLof) (fmul xb hLof)
  have hxhLo_d : 0 < xhLof.den :=
    fmin_den_pos (fmul_den_pos hxa_d hhLo_d) (fmul_den_pos hxb_d hhLo_d)
  set xhHif := fmax (fmul xa hHif) (fmul xb hHif)
  have hxhHi_d : 0 < xhHif.den :=
    fmax_den_pos (fmul_den_pos hxa_d hhHi_d) (fmul_den_pos hxb_d hhHi_d)
  set cLof := fsub (fmul fhalf (fmul (fsub f1 hbp.tauHi) (fmul tStar sigLo)))
    (fmul f4_3 (fmul ubx.u xhHif))
  have hcLo_d : 0 < cLof.den :=
    fsub_den_pos
      (fmul_den_pos hfh_d (fmul_den_pos (fsub_den_pos hf1_d htauH_d) (fmul_den_pos htStar_d hsigLo_d)))
      (fmul_den_pos hf43_d (fmul_den_pos hu_d hxhHi_d))
  set cHif := fsub (fmul fhalf (fmul (fsub f1 hbp.tauLo) (fmul tStar sigHi)))
    (fmul f4_3 (fmul ubx.u xhLof))
  have hcHi_d : 0 < cHif.den :=
    fsub_den_pos
      (fmul_den_pos hfh_d (fmul_den_pos (fsub_den_pos hf1_d htauL_d) (fmul_den_pos htStar_d hsigHi_d)))
      (fmul_den_pos hf43_d (fmul_den_pos hu_d hxhLo_d))
  set Dtf := fdiv Df tStar
  have hDt_d : 0 < Dtf.den := fdiv_den_pos hD_d htStar_num
  have hDt_eq : Dtf.toReal = D / tStar.toReal := by
    dsimp only [Dtf]; rw [toReal_fdiv hD_d htStar_d htStar_num, hD_eq]
  set termBHif :=
    if fle f0 ubx.numBHi then fdiv ubx.numBHi denLof else fdiv ubx.numBHi denHif
  have htermBHi_d : 0 < termBHif.den := by
    dsimp only [termBHif]; split_ifs
    · exact fdiv_den_pos hnumB_d hdenLo_num
    · exact fdiv_den_pos hnumB_d hdenHi_num
  have htot_lt : c0Hif.toReal + termAHif.toReal + (termBHif.toReal + xTermHif.toReal) < 0 := by
    have hr := (flt_iff
      (fadd_den_pos (fadd_den_pos hc0Hi_d htermAHi_d) (fadd_den_pos htermBHi_d hxTerm_d))
      hf0_d).mp htot_lt_b
    rw [toReal_fadd (fadd_den_pos hc0Hi_d htermAHi_d) (fadd_den_pos htermBHi_d hxTerm_d),
      toReal_fadd hc0Hi_d htermAHi_d, toReal_fadd htermBHi_d hxTerm_d, toReal_f0] at hr
    exact hr
  set hNorm : ℝ :=
    τ * (J.uTilde + (1 - 1 / ((n : ℝ) - 2)) * J.sigmaNorm) +
      (1 - τ) * (μ - 1) * θ * J.sigmaNorm
  set bHat : ℝ := (γ * μ - 2 * ubx.u.toReal) * J.sigmaNorm
  set cHat : ℝ := ((1 / 2) * (1 - τ) * tStar.toReal) * J.sigmaNorm - (4 / 3) * ubx.u.toReal * x * hNorm
  have hγ_nn : 0 ≤ γ := by dsimp only [γ]; linarith only [hu0]
  have hb_lo : bLof.toReal ≤ bHat := by
    dsimp only [bLof, bHat]
    rw [toReal_fmul, toReal_fsub (fmul_den_pos hgam_d hmuLo_d) (fmul_den_pos hf2_d hu_d),
      toReal_fmul, toReal_fmul, hgam_eq, toReal_f2]
    have hm1 : γ * muLof.toReal - 2 * ubx.u.toReal ≤ γ * μ - 2 * ubx.u.toReal := by
      have hm := mul_le_mul_of_nonneg_left hmu_lo hγ_nn; linarith only [hm]
    have hpos : 0 ≤ γ * muLof.toReal - 2 * ubx.u.toReal := by
      have hm := mul_le_mul_of_nonneg_left hmuLo_ge1 hγ_nn
      dsimp only [γ] at hm ⊢; linarith only [hm, hu0]
    exact mul_le_mul hm1 hsigLo_le hsigLo0 (le_trans hpos hm1)
  have hb_hi : bHat ≤ bHif.toReal := by
    dsimp only [bHif, bHat]
    rw [toReal_fmul, toReal_fsub (fmul_den_pos hgam_d hmuHi_d) (fmul_den_pos hf2_d hu_d),
      toReal_fmul, toReal_fmul, hgam_eq, toReal_f2]
    have hm1 : γ * μ - 2 * ubx.u.toReal ≤ γ * muHif.toReal - 2 * ubx.u.toReal := by
      have hm := mul_le_mul_of_nonneg_left hmu_hi hγ_nn; linarith only [hm]
    have hpos : 0 ≤ γ * μ - 2 * ubx.u.toReal := by
      have hm := mul_le_mul_of_nonneg_left (le_trans hmuLo_ge1 hmu_lo) hγ_nn
      dsimp only [γ] at hm ⊢; linarith only [hm, hu0]
    exact mul_le_mul hm1 hsigHi_ge hσ_nn (le_trans hpos hm1)
  have hc_nn : 0 ≤ 1 - 1 / ((n : ℝ) - 2) := by
    have h1 : 1 / ((n : ℝ) - 2) ≤ 1 :=
      (div_le_one (by linarith only [hn4_r])).mpr (by linarith only [hn4_r])
    linarith only [h1]
  have has_lo : asLof.toReal ≤ J.uTilde + (1 - 1 / ((n : ℝ) - 2)) * J.sigmaNorm := by
    dsimp only [asLof]
    rw [toReal_fadd hua_d (fmul_den_pos (fsub_den_pos hf1_d hinvH_d) hsigLo_d),
      toReal_fmul, toReal_fsub hf1_d hinvH_d, toReal_f1]
    have hm := mul_le_mul (sub_le_sub_left hinvH_ge 1) hsigLo_le hsigLo0 hc_nn
    linarith only [hua, hm]
  have has_hi : J.uTilde + (1 - 1 / ((n : ℝ) - 2)) * J.sigmaNorm ≤ asHif.toReal := by
    dsimp only [asHif]
    rw [toReal_fadd hub_d (fmul_den_pos (fsub_den_pos hf1_d hinvL_d) hsigHi_d),
      toReal_fmul, toReal_fsub hf1_d hinvL_d, toReal_f1]
    have h1_le : 1 - 1 / ((n : ℝ) - 2) ≤ 1 - hbp.base.invN2Lo.toReal :=
      sub_le_sub_left hinvL_le 1
    have hm := mul_le_mul h1_le hsigHi_ge hσ_nn (le_trans hc_nn h1_le)
    linarith only [hub, hm]
  have hh_lo : hLof.toReal ≤ hNorm := by
    dsimp only [hLof, hNorm]
    rw [toReal_fmin (fmul_den_pos htauL_d hasLo_d) (fmul_den_pos htauH_d hasLo_d),
      toReal_fmul, toReal_fmul]
    have h1 := (harm_affine_bounds (c0 := 0) (c1 := asLof.toReal) htauL_le htauH_ge).1
    simp only [zero_add, mul_comm asLof.toReal] at h1
    have h2 : τ * asLof.toReal ≤ τ * (J.uTilde + (1 - 1 / ((n : ℝ) - 2)) * J.sigmaNorm) :=
      mul_le_mul_of_nonneg_left has_lo htau_0
    have h3 : 0 ≤ (1 - τ) * (μ - 1) * θ * J.sigmaNorm :=
      mul_nonneg
        (mul_nonneg (mul_nonneg (by linarith only [htau_1]) (by linarith only [hmuLo_ge1, hmu_lo])) hth0)
        hσ_nn
    linarith only [h1, h2, h3]
  have hh_hi : hNorm ≤ hHif.toReal := by
    dsimp only [hHif, hNorm]
    rw [toReal_fadd (fmax_den_pos (fmul_den_pos htauL_d hasHi_d) (fmul_den_pos htauH_d hasHi_d))
      (fmul_den_pos (fsub_den_pos hf1_d htauL_d)
        (fmul_den_pos (fsub_den_pos hmuHi_d hf1_d) (fmul_den_pos hth_d hsigHi_d))),
      toReal_fmax (fmul_den_pos htauL_d hasHi_d) (fmul_den_pos htauH_d hasHi_d),
      toReal_fmul, toReal_fmul, toReal_fmul, toReal_fsub hf1_d htauL_d,
      toReal_fmul, toReal_fsub hmuHi_d hf1_d, toReal_fmul, toReal_f1]
    have h1 : τ * (J.uTilde + (1 - 1 / ((n : ℝ) - 2)) * J.sigmaNorm) ≤ τ * asHif.toReal :=
      mul_le_mul_of_nonneg_left has_hi htau_0
    have h2 := (harm_affine_bounds (c0 := 0) (c1 := asHif.toReal) htauL_le htauH_ge).2
    simp only [zero_add, mul_comm asHif.toReal] at h2
    have hp1 : (1 - τ) * (μ - 1) ≤ (1 - hbp.tauLo.toReal) * (muHif.toReal - 1) :=
      mul_le_mul (by linarith only [htauL_le]) (by linarith only [hmu_hi])
        (by linarith only [hmuLo_ge1, hmu_lo]) (by linarith only [htau_1, htauL_le])
    have hp2 : θ * J.sigmaNorm ≤ ubx.thetaUb.toReal * sigHi.toReal :=
      mul_le_mul hth_ub hsigHi_ge hσ_nn hth_nn
    have h3 := mul_le_mul hp1 hp2 (mul_nonneg hth0 hσ_nn)
      (mul_nonneg (by linarith only [htau_1, htauL_le])
        (by linarith only [hmuLo_ge1, hmu_lo, hmu_hi]))
    linarith [show ((1 - τ) * (μ - 1)) * (θ * J.sigmaNorm) =
        (1 - τ) * (μ - 1) * θ * J.sigmaNorm by ring,
      show ((1 - hbp.tauLo.toReal) * (muHif.toReal - 1)) * (ubx.thetaUb.toReal * sigHi.toReal) =
        (1 - hbp.tauLo.toReal) * ((muHif.toReal - 1) * (ubx.thetaUb.toReal * sigHi.toReal)) by ring,
      h1, h2, h3]
  have hxh_lo : xhLof.toReal ≤ x * hNorm := by
    dsimp only [xhLof]
    rw [toReal_fmin (fmul_den_pos hxa_d hhLo_d) (fmul_den_pos hxb_d hhLo_d), toReal_fmul, toReal_fmul]
    exact (harm_x_mul_interval_bounds hxa0 hax hxb hh_lo hh_hi).1
  have hxh_hi : x * hNorm ≤ xhHif.toReal := by
    dsimp only [xhHif]
    rw [toReal_fmax (fmul_den_pos hxa_d hhHi_d) (fmul_den_pos hxb_d hhHi_d), toReal_fmul, toReal_fmul]
    exact (harm_x_mul_interval_bounds hxa0 hax hxb hh_lo hh_hi).2
  have hc_lo : cLof.toReal ≤ cHat := by
    dsimp only [cLof, cHat]
    rw [toReal_fsub
      (fmul_den_pos hfh_d (fmul_den_pos (fsub_den_pos hf1_d htauH_d) (fmul_den_pos htStar_d hsigLo_d)))
      (fmul_den_pos hf43_d (fmul_den_pos hu_d hxhHi_d))]
    simp only [toReal_fmul, toReal_fsub hf1_d htauH_d, toReal_fhalf, toReal_f1, toReal_f4_3]
    have ht1 : (1 - hbp.tauHi.toReal) * (tStar.toReal * sigLo.toReal) ≤
        (1 - τ) * (tStar.toReal * J.sigmaNorm) :=
      mul_le_mul (by linarith only [htauH_ge])
        (mul_le_mul_of_nonneg_left hsigLo_le (le_of_lt htStar_pos))
        (mul_nonneg (le_of_lt htStar_pos) hsigLo0) (by linarith only [htau_1])
    have ht2 : (4 / 3) * (ubx.u.toReal * (x * hNorm)) ≤ (4 / 3) * (ubx.u.toReal * xhHif.toReal) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hxh_hi hu0) (by norm_num)
    linarith only [ht1, ht2]
  have hc_hi : cHat ≤ cHif.toReal := by
    dsimp only [cHif, cHat]
    rw [toReal_fsub
      (fmul_den_pos hfh_d (fmul_den_pos (fsub_den_pos hf1_d htauL_d) (fmul_den_pos htStar_d hsigHi_d)))
      (fmul_den_pos hf43_d (fmul_den_pos hu_d hxhLo_d))]
    simp only [toReal_fmul, toReal_fsub hf1_d htauL_d, toReal_fhalf, toReal_f1, toReal_f4_3]
    have ht1 : (1 - τ) * (tStar.toReal * J.sigmaNorm) ≤
        (1 - hbp.tauLo.toReal) * (tStar.toReal * sigHi.toReal) :=
      mul_le_mul (by linarith only [htauL_le])
        (mul_le_mul_of_nonneg_left hsigHi_ge (le_of_lt htStar_pos))
        (mul_nonneg (le_of_lt htStar_pos) hσ_nn) (by linarith only [htau_1, htauL_le])
    have ht2 : (4 / 3) * (ubx.u.toReal * xhLof.toReal) ≤ (4 / 3) * (ubx.u.toReal * (x * hNorm)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hxh_lo hu0) (by norm_num)
    linarith only [ht1, ht2]
  have hnb_corner : ∀ (be ce : Frac), 0 < be.den → 0 < ce.den →
      fle (numBCornerFrac Dtf ubx.c0Wit be ce) ubx.numBHi = true →
      (D / tStar.toReal) * ubx.c0Wit.toReal ^ 2 +
        2 * (be.toReal - (D / tStar.toReal) * ubx.c0Wit.toReal) * ce.toReal ≤
        ubx.numBHi.toReal := by
    intro be ce hbe hce hfle
    have hd_tot : 0 < (numBCornerFrac Dtf ubx.c0Wit be ce).den :=
      fadd_den_pos (fmul_den_pos hDt_d (fmul_den_pos hc0W_d hc0W_d))
        (fmul_den_pos hf2_d (fmul_den_pos (fsub_den_pos hbe (fmul_den_pos hDt_d hc0W_d)) hce))
    have hr := (fle_iff hd_tot hnumB_d).mp hfle
    unfold numBCornerFrac at hr
    rw [toReal_fadd (fmul_den_pos hDt_d (fmul_den_pos hc0W_d hc0W_d))
      (fmul_den_pos hf2_d (fmul_den_pos (fsub_den_pos hbe (fmul_den_pos hDt_d hc0W_d)) hce)),
      toReal_fmul, toReal_fmul, toReal_fmul, toReal_fmul,
      toReal_fsub hbe (fmul_den_pos hDt_d hc0W_d), toReal_fmul, hDt_eq, toReal_f2] at hr
    linarith [show ubx.c0Wit.toReal * ubx.c0Wit.toReal = ubx.c0Wit.toReal ^ 2 by ring, hr]
  have hnumB_ub : 2 * bHat * cHat - (D / tStar.toReal) * cHat ^ 2 ≤ ubx.numBHi.toReal :=
    harm_bilinear_numB_le_of_four_corners (div_nonneg (le_of_lt hD_pos) (le_of_lt htStar_pos))
      hb_lo hb_hi hc_lo hc_hi
      (hnb_corner bLof cLof hbLo_d hcLo_d hnb00)
      (hnb_corner bLof cHif hbLo_d hcHi_d hnb01)
      (hnb_corner bHif cLof hbHi_d hcLo_d hnb10)
      (hnb_corner bHif cHif hbHi_d hcHi_d hnb11)
  have hden_real : 0 < D * dzHarm + tStar.toReal := add_pos (mul_pos hD_pos hdz_pos) htStar_pos
  have htermB_ub :
      (2 * bHat * cHat - (D / tStar.toReal) * cHat ^ 2) / (D * dzHarm + tStar.toReal) ≤
        termBHif.toReal := by
    have hstep1 :
        (2 * bHat * cHat - (D / tStar.toReal) * cHat ^ 2) / (D * dzHarm + tStar.toReal) ≤
          ubx.numBHi.toReal / (D * dzHarm + tStar.toReal) :=
      div_le_div_of_nonneg_right hnumB_ub (le_of_lt hden_real)
    dsimp only [termBHif]
    split_ifs with hnb0
    · rw [toReal_fdiv hnumB_d hdenLo_d hdenLo_num, hdenLo_eq]
      have hnn : 0 ≤ ubx.numBHi.toReal := by simpa using (fle_iff hf0_d hnumB_d).mp hnb0
      have h2 : ubx.numBHi.toReal / (D * dzHarm + tStar.toReal) ≤
          ubx.numBHi.toReal / (D * dzLof.toReal + tStar.toReal) := by
        rw [div_le_div_iff₀ hden_real (by rw [← hdenLo_eq]; exact hdenLo_pos)]
        have hden_le : D * dzLof.toReal + tStar.toReal ≤ D * dzHarm + tStar.toReal := by
          have := mul_le_mul_of_nonneg_left hdz_ge_Lo (le_of_lt hD_pos)
          linarith
        exact mul_le_mul_of_nonneg_left hden_le hnn
      exact le_trans hstep1 h2
    · rw [toReal_fdiv hnumB_d hdenHi_d hdenHi_num, hdenHi_eq]
      have hneg : ubx.numBHi.toReal ≤ 0 := by
        have hnot : ¬ (0 : ℝ) ≤ ubx.numBHi.toReal := fun h =>
          hnb0 ((fle_iff hf0_d hnumB_d).mpr (by simpa using h))
        linarith only [hnot]
      have h2 : ubx.numBHi.toReal / (D * dzHarm + tStar.toReal) ≤
          ubx.numBHi.toReal / (D * dzHif.toReal + tStar.toReal) := by
        rw [div_le_div_iff₀ hden_real (by rw [← hdenHi_eq]; exact hdenHi_pos)]
        have hden_le : D * dzHarm + tStar.toReal ≤ D * dzHif.toReal + tStar.toReal := by
          have := mul_le_mul_of_nonneg_left hdz_le_Hi (le_of_lt hD_pos)
          linarith
        exact mul_le_mul_of_nonpos_left hden_le hneg
      exact le_trans hstep1 h2
  have hQ_split :=
    harm_quad_C_split_sigmaNorm J hn4 hS γ μ ubx.u.toReal tStar.toReal D dzHarm
      (ne_of_gt htStar_pos) (ne_of_gt hden_real)
  dsimp only [τ, x, s, θ, hHarm, B_C, cs_ts, hNorm, bHat, cHat] at hQ_split ⊢
  rw [hQ_split]
  have _ := htauH_le1
  linarith only [hc0_ub, htermA_ub, htermB_ub, hxTerm_ub, htot_lt]

private theorem checkHarmonicUBox_sound {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S)
    {sa sb sigLo sigHi xa xb rtXbHi YMax : Frac} {hbp : HarmonicBandSpec}
    {tStar mu0 mu1 : Frac} {ubx : UBoxCert}
    (hBand : HarmonicBandValid hbp n) (hnS : (n : ℝ) < S)
    (htStar_le : (S - (n : ℝ)) / S ≤ tStar.toReal)
    (hbp_chk : checkHarmonicBandSpec hbp = true)
    (htStar_d : 0 < tStar.den) (htStar_num : 0 < tStar.num) (htStar_half : tStar.toReal ≤ 1 / 2)
    (hsa_d : 0 < sa.den) (hsb_d : 0 < sb.den)
    (hsigLo_d : 0 < sigLo.den) (hsigHi_d : 0 < sigHi.den)
    (hxa_d : 0 < xa.den) (hxb_d : 0 < xb.den) (hrt_d : 0 < rtXbHi.den) (hYMax_d : 0 < YMax.den)
    (hmu0_d : 0 < mu0.den) (hmu1_d : 0 < mu1.den)
    (hsa0 : 0 ≤ sa.toReal)
    (has : sa.toReal ≤ J.f3 ^ 2 / S ^ 3) (hsb : J.f3 ^ 2 / S ^ 3 ≤ sb.toReal)
    (hsigLo0 : 0 ≤ sigLo.toReal)
    (hsigLo_le : sigLo.toReal ≤ J.sigmaNorm) (hsigHi_ge : J.sigmaNorm ≤ sigHi.toReal)
    (hxa0 : 0 ≤ xa.toReal) (hax : xa.toReal ≤ J.fDev / S ^ 2) (hxb : J.fDev / S ^ 2 ≤ xb.toReal)
    (hrt_ge : Real.sqrt (J.fDev / S ^ 2) ≤ rtXbHi.toReal)
    (hua : ubx.ua.toReal ≤ J.uTilde) (hub : J.uTilde ≤ ubx.ub.toReal)
    (hjac_Y : hbp.base.alphaLo.toReal * J.uTilde ^ 2 + 2 * (J.wJac / S ^ 3) ≤ YMax.toReal)
    (hGrad : ∀ k : Fin n, quarticGrad S mu0.toReal mu1.toReal J k = 0)
    (hLap : quarticLaplacian S mu0.toReal mu1.toReal J ≤ 0)
    (hchk : checkHarmonicUBox sa sb sigLo sigHi xa xb rtXbHi YMax hbp tStar mu0 mu1 ubx = true) :
    False := by
  unfold checkHarmonicUBox checkHarmonicUBoxDomains checkUBoxPosDen at hchk
  simp only [Bool.and_eq_true, Bool.or_eq_true, posDen_iff, and_assoc] at hchk
  rcases hchk with ⟨hua_d, hub_d, hu_d, hv_d, hk_d, hz0_d, hwD_d, hRub_d, hth_d, hsx_d,
    hc0W_d, hnumB_d, huab_b, hu0_b, hu2_b, hsx0_b, hsx2_b, husx_b,
    hk0_b, hk1_b, hz0_lo_b, hz0_hi_b, hv_pos_b, hv_hi_b, hbranch⟩
  have _ := huab_b; have _ := hsx0_b; have _ := hsx2_b
  have hbp_save := hbp_chk
  unfold checkHarmonicBandSpec checkBandSpec at hbp_chk
  simp only [Bool.and_eq_true, posDen_iff, and_assoc] at hbp_chk
  rcases hbp_chk with ⟨_, hsigB_d, hinvL_d, hinvH_d, halpha_d, hrhoL_d, hrhoH_d, hcCub_d, _⟩
  have hBand_save := hBand
  rcases hBand.1 with ⟨hn4, _, _, _, _, _, _, _, _, _, _, _, hrhoLo_le, hrhoHi_ge, _, _⟩
  have hn4_r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
  have hS : 0 < S := lt_trans (by linarith only [hn4_r]) hnS
  have hS0 : S ≠ 0 := ne_of_gt hS
  have hS3 : 0 < S ^ 3 := pow_pos hS 3
  have hf0_d : (0 : ℤ) < f0.den := by decide
  have hf1_d : (0 : ℤ) < f1.den := by decide
  have hf2_d : (0 : ℤ) < f2.den := by decide
  have hf3_d : (0 : ℤ) < f3.den := by decide
  have hf4_d : (0 : ℤ) < f4.den := by decide
  have hf5_d : (0 : ℤ) < f5.den := by decide
  have hfh_d : (0 : ℤ) < fhalf.den := by decide
  have hf32_d : (0 : ℤ) < f3_2.den := by decide
  have hf83_d : (0 : ℤ) < f8_3.den := by decide
  have hf43_d : (0 : ℤ) < f4_3.den := by decide
  rcases harm_ivSqLo_sound hua_d hub_d hua hub with ⟨huSq_d, _, huSq_le⟩
  set wJacHif := fmul fhalf (fsub YMax (fmul hbp.base.alphaLo (ivSqLo ubx.ua ubx.ub)))
  have hwJac_d : 0 < wJacHif.den :=
    fmul_den_pos hfh_d (fsub_den_pos hYMax_d (fmul_den_pos halpha_d huSq_d))
  have hwJac_le : J.wJac / S ^ 3 ≤ wJacHif.toReal := by
    dsimp only [wJacHif]
    rw [toReal_fmul, toReal_fsub hYMax_d (fmul_den_pos halpha_d huSq_d), toReal_fmul, toReal_fhalf]
    have hα_nn : 0 ≤ hbp.base.alphaLo.toReal := by linarith [hBand_save.1.2.2.2.2.2.2.2.2.1]
    have hm := mul_le_mul_of_nonneg_left huSq_le hα_nn
    linarith only [hjac_Y, hm]
  rcases harm_wCubHiFrac_sound J hBand_save.1 hnS hsigB_d hinvL_d hinvH_d hcCub_d
    hsb_d hsigLo_d hsigHi_d hxa_d hrt_d hua_d hub_d
    hsb hsigLo0 hsigLo_le hsigHi_ge hax hrt_ge hua hub with ⟨hwCub_d, hwCub_le⟩
  set wHif := fmin wJacHif (wCubHiFrac sb sigLo sigHi xa rtXbHi hbp.base ubx)
  have hwHi_d : 0 < wHif.den := fmin_den_pos hwJac_d hwCub_d
  have hwHi_le : J.wJac / S ^ 3 ≤ wHif.toReal := by
    dsimp only [wHif]; rw [toReal_fmin hwJac_d hwCub_d]; exact le_min hwJac_le hwCub_le
  rcases hbranch with hw_neg_b | ⟨hRes, hProjSx, hMas⟩
  · have hw_neg : wHif.toReal < 0 := by simpa using (flt_iff hwHi_d hf0_d).mp hw_neg_b
    have hw_nn : 0 ≤ J.wJac / S ^ 3 := div_nonneg J.wJac_nonneg (le_of_lt hS3)
    linarith only [hw_nn, hwHi_le, hw_neg]
  · unfold checkHarmonicUBoxResidual at hRes
    simp only [Bool.and_eq_true, and_assoc] at hRes
    rcases hRes with ⟨hmuLo1_b, hmuHi2_b, hwD0_b, hrawWD_b, hRub0_b, hrhoL_chk, hrhoH_chk⟩
    have hu0 : 0 ≤ ubx.u.toReal := by simpa using (fle_iff hf0_d hu_d).mp hu0_b
    have hu2 : ubx.u.toReal ≤ 2 := by simpa using (fle_iff hu_d hf2_d).mp hu2_b
    have hk0 : 0 ≤ ubx.khat.toReal := by simpa using (fle_iff hf0_d hk_d).mp hk0_b
    have hk1 : ubx.khat.toReal ≤ 1 := by simpa using (fle_iff hk_d hf1_d).mp hk1_b
    have hz0_lo : 0 ≤ ubx.z0.toReal := by simpa using (fle_iff hf0_d hz0_d).mp hz0_lo_b
    have hz0_hi : ubx.z0.toReal ≤ 1 / 2 := by simpa using (fle_iff hz0_d hfh_d).mp hz0_hi_b
    have hv_pos : 0 < ubx.vhat.toReal := by simpa using (flt_iff hf0_d hv_d).mp hv_pos_b
    have hwD_nn : 0 ≤ ubx.wD.toReal := by simpa using (fle_iff hf0_d hwD_d).mp hwD0_b
    have hRub_nn : 0 ≤ ubx.Rub.toReal := by simpa using (fle_iff hf0_d hRub_d).mp hRub0_b
    have hu_sxUb : ubx.u.toReal ^ 2 * ubx.sxUb.toReal ≤ 3 / 2 + 2 * ubx.u.toReal := by
      have hr := (fle_iff (fmul_den_pos (fmul_den_pos hu_d hu_d) hsx_d)
        (fadd_den_pos hf32_d (fmul_den_pos hf2_d hu_d))).mp husx_b
      rw [toReal_fmul, toReal_fmul, toReal_fadd hf32_d (fmul_den_pos hf2_d hu_d),
        toReal_fmul, toReal_f3_2, toReal_f2, ← sq] at hr
      exact hr
    have hv_hi :
        ubx.vhat.toReal ≤ (3 + 2 * ubx.u.toReal) * ((n : ℝ) + 2) / (4 * (n : ℝ) + 2) := by
      have hr := (fle_iff
        (fmul_den_pos hv_d (fadd_den_pos hf1_d (fmul_den_pos hf3_d hrhoH_d)))
        (fadd_den_pos hf3_d (fmul_den_pos hf2_d hu_d))).mp hv_hi_b
      rw [toReal_fmul, toReal_fadd hf1_d (fmul_den_pos hf3_d hrhoH_d), toReal_fmul,
        toReal_fadd hf3_d (fmul_den_pos hf2_d hu_d), toReal_fmul,
        toReal_f1, toReal_f2, toReal_f3] at hr
      have hm := mul_le_mul_of_nonneg_left
        (show 1 + 3 * ((n : ℝ) / ((n : ℝ) + 2)) ≤ 1 + 3 * hbp.base.rhoHi.toReal by
          linarith only [hrhoHi_ge])
        (le_of_lt hv_pos)
      have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 := by linarith only [hn4_r]
      have h4n2_pos : (0 : ℝ) < 4 * (n : ℝ) + 2 := by linarith only [hn4_r]
      have hid : 1 + 3 * ((n : ℝ) / ((n : ℝ) + 2)) = (4 * (n : ℝ) + 2) / ((n : ℝ) + 2) := by
        field_simp [ne_of_gt hn2_pos]; ring
      have hv_prod : ubx.vhat.toReal * ((4 * (n : ℝ) + 2) / ((n : ℝ) + 2)) ≤ 3 + 2 * ubx.u.toReal := by
        rw [← hid]; exact le_trans hm hr
      rw [le_div_iff₀ h4n2_pos]
      have hm2 := mul_le_mul_of_nonneg_right hv_prod (le_of_lt hn2_pos)
      have hsimp :
          (ubx.vhat.toReal * ((4 * (n : ℝ) + 2) / ((n : ℝ) + 2))) * ((n : ℝ) + 2) =
            ubx.vhat.toReal * (4 * (n : ℝ) + 2) := by
        field_simp [ne_of_gt hn2_pos]
      rwa [hsimp] at hm2
    set s : ℝ := J.f3 ^ 2 / S ^ 3
    set μ : ℝ := muEff mu0.toReal mu1.toReal s
    set ν : ℝ := nuEff mu0.toReal mu1.toReal s
    set muAf := fadd mu0 (fmul mu1 sa)
    have hmuA_d : 0 < muAf.den := fadd_den_pos hmu0_d (fmul_den_pos hmu1_d hsa_d)
    set muBf := fadd mu0 (fmul mu1 sb)
    have hmuB_d : 0 < muBf.den := fadd_den_pos hmu0_d (fmul_den_pos hmu1_d hsb_d)
    set muLof := fmin muAf muBf
    have hmuLo_d : 0 < muLof.den := fmin_den_pos hmuA_d hmuB_d
    set muHif := fmax muAf muBf
    have hmuHi_d : 0 < muHif.den := fmax_den_pos hmuA_d hmuB_d
    have hmuLo_ge1 : 1 ≤ muLof.toReal := by simpa using (fle_iff hf1_d hmuLo_d).mp hmuLo1_b
    have hmuHi_le2 : muHif.toReal ≤ 2 := by simpa using (fle_iff hmuHi_d hf2_d).mp hmuHi2_b
    have hmu_bounds : muLof.toReal ≤ μ ∧ μ ≤ muHif.toReal := by
      dsimp only [muLof, muHif, muAf, muBf, μ, muEff]
      rw [toReal_fmin hmuA_d hmuB_d, toReal_fmax hmuA_d hmuB_d,
        toReal_fadd hmu0_d (fmul_den_pos hmu1_d hsa_d),
        toReal_fadd hmu0_d (fmul_den_pos hmu1_d hsb_d), toReal_fmul, toReal_fmul]
      exact harm_affine_bounds has hsb
    have hμ1 : 1 ≤ μ := le_trans hmuLo_ge1 hmu_bounds.1
    have hμ2 : μ ≤ 2 := le_trans hmu_bounds.2 hmuHi_le2
    have hwD_hi :
        3 * ν * (4 + (8 / 3) * ubx.u.toReal) -
          4 * (5 + (4 / 3) * ubx.u.toReal) * (2 * ubx.khat.toReal - ubx.khat.toReal ^ 2) ≤
          ubx.wD.toReal := by
      set nuAf := fadd mu0 (fmul f3 (fmul mu1 sa))
      have hnuA_d : 0 < nuAf.den := fadd_den_pos hmu0_d (fmul_den_pos hf3_d (fmul_den_pos hmu1_d hsa_d))
      set nuBf := fadd mu0 (fmul f3 (fmul mu1 sb))
      have hnuB_d : 0 < nuBf.den := fadd_den_pos hmu0_d (fmul_den_pos hf3_d (fmul_den_pos hmu1_d hsb_d))
      set nuHif := fmax nuAf nuBf
      have hnuHi_d : 0 < nuHif.den := fmax_den_pos hnuA_d hnuB_d
      set gammaf := fadd f4 (fmul f8_3 ubx.u)
      have hgam_d : 0 < gammaf.den := fadd_den_pos hf4_d (fmul_den_pos hf83_d hu_d)
      set Mf := fadd f5 (fmul f4_3 ubx.u)
      have hM_d : 0 < Mf.den := fadd_den_pos hf5_d (fmul_den_pos hf43_d hu_d)
      set kTermf := fsub (fmul f2 ubx.khat) (fmul ubx.khat ubx.khat)
      have hkT_d : 0 < kTermf.den :=
        fsub_den_pos (fmul_den_pos hf2_d hk_d) (fmul_den_pos hk_d hk_d)
      set rawWDf := fsub (fmul f3 (fmul nuHif gammaf)) (fmul f4 (fmul Mf kTermf))
      have hraw_d : 0 < rawWDf.den :=
        fsub_den_pos (fmul_den_pos hf3_d (fmul_den_pos hnuHi_d hgam_d))
          (fmul_den_pos hf4_d (fmul_den_pos hM_d hkT_d))
      have hr := (fle_iff hraw_d hwD_d).mp hrawWD_b
      dsimp only [rawWDf] at hr
      rw [toReal_fsub (fmul_den_pos hf3_d (fmul_den_pos hnuHi_d hgam_d))
        (fmul_den_pos hf4_d (fmul_den_pos hM_d hkT_d))] at hr
      simp only [toReal_fmul] at hr
      dsimp only [gammaf, Mf, kTermf] at hr
      rw [toReal_fadd hf4_d (fmul_den_pos hf83_d hu_d),
        toReal_fadd hf5_d (fmul_den_pos hf43_d hu_d),
        toReal_fsub (fmul_den_pos hf2_d hk_d) (fmul_den_pos hk_d hk_d)] at hr
      simp only [toReal_fmul, toReal_f2, toReal_f3, toReal_f4, toReal_f5, toReal_f8_3,
        toReal_f4_3] at hr
      have hnu_hi : ν ≤ nuHif.toReal := by
        dsimp only [nuHif, nuAf, nuBf, ν, nuEff]
        rw [toReal_fmax hnuA_d hnuB_d,
          toReal_fadd hmu0_d (fmul_den_pos hf3_d (fmul_den_pos hmu1_d hsa_d)),
          toReal_fadd hmu0_d (fmul_den_pos hf3_d (fmul_den_pos hmu1_d hsb_d)),
          toReal_fmul, toReal_fmul, toReal_fmul, toReal_fmul, toReal_f3]
        have haff := (harm_affine_bounds (c0 := mu0.toReal) (c1 := 3 * mu1.toReal) has hsb).2
        simp_rw [← mul_assoc]
        exact haff
      have h3gam_nn : 0 ≤ 3 * (4 + (8 / 3) * ubx.u.toReal) := by linarith only [hu0]
      have hm := mul_le_mul_of_nonneg_right hnu_hi h3gam_nn
      linarith [show ν * (3 * (4 + (8 / 3) * ubx.u.toReal)) =
          3 * ν * (4 + (8 / 3) * ubx.u.toReal) by ring,
        show nuHif.toReal * (3 * (4 + (8 / 3) * ubx.u.toReal)) =
          3 * (nuHif.toReal * (4 + 8 / 3 * ubx.u.toReal)) by ring,
        show ubx.khat.toReal * ubx.khat.toReal = ubx.khat.toReal ^ 2 by ring, hm, hr]
    rcases harm_checkRhoEndpoint_sound hrhoL_d htStar_d htStar_num hu_d hv_d hk_d hz0_d hwD_d hRub_d
      hrhoL_chk with ⟨hL_z0, hL_z1⟩
    rcases harm_checkRhoEndpoint_sound hrhoH_d htStar_d htStar_num hu_d hv_d hk_d hz0_d hwD_d hRub_d
      hrhoH_chk with ⟨hH_z0, hH_z1⟩
    set ρ : ℝ := (n : ℝ) / ((n : ℝ) + 2)
    have hRub_z0 :
        ρ * ubx.wD.toReal + (24 * ubx.vhat.toReal ^ 2 * ρ / tStar.toReal) * ubx.z0.toReal ^ 2 ≤
          ubx.Rub.toReal := by
      have hl : ∀ r : ℝ,
          r * ubx.wD.toReal + (24 * ubx.vhat.toReal ^ 2 * r / tStar.toReal) * ubx.z0.toReal ^ 2 =
            0 + (ubx.wD.toReal + (24 * ubx.vhat.toReal ^ 2 / tStar.toReal) * ubx.z0.toReal ^ 2) * r := by
        intro r; ring
      rw [hl]
      exact le_trans (harm_affine_bounds hrhoLo_le hrhoHi_ge).2
        (max_le (by rwa [← hl]) (by rwa [← hl]))
    have hRub_z1 :
        let M_AB : ℝ := 5 + (4 / 3) * ubx.u.toReal
        let P0 : ℝ := ρ * ubx.wD.toReal
        let L1 : ℝ :=
          ρ * (8 * M_AB * ubx.khat.toReal ^ 2 - 2 * ubx.wD.toReal) +
            (1 / tStar.toReal) *
              (4 * ubx.vhat.toReal ^ 2 * (1 + 3 * ρ) -
                4 * (3 + 2 * ubx.u.toReal) * ubx.vhat.toReal)
        let Q2 : ℝ := 24 * ubx.vhat.toReal ^ 2 * ρ / tStar.toReal
        (P0 + Q2 * ubx.z0.toReal ^ 2) + (1 / 2) * (L1 - 2 * Q2 * ubx.z0.toReal) ≤ ubx.Rub.toReal := by
      dsimp only
      set M_AB : ℝ := 5 + (4 / 3) * ubx.u.toReal
      have hl : ∀ r : ℝ,
          (r * ubx.wD.toReal + (24 * ubx.vhat.toReal ^ 2 * r / tStar.toReal) * ubx.z0.toReal ^ 2) +
            (1 / 2) *
              ((r * (8 * M_AB * ubx.khat.toReal ^ 2 - 2 * ubx.wD.toReal) +
                (1 / tStar.toReal) *
                  (4 * ubx.vhat.toReal ^ 2 * (1 + 3 * r) -
                    4 * (3 + 2 * ubx.u.toReal) * ubx.vhat.toReal)) -
                2 * (24 * ubx.vhat.toReal ^ 2 * r / tStar.toReal) * ubx.z0.toReal) =
          ((1 / (2 * tStar.toReal)) *
            (4 * ubx.vhat.toReal ^ 2 - 4 * (3 + 2 * ubx.u.toReal) * ubx.vhat.toReal)) +
          (ubx.wD.toReal +
            (24 * ubx.vhat.toReal ^ 2 / tStar.toReal) * ubx.z0.toReal ^ 2 +
            (1 / 2) * (8 * M_AB * ubx.khat.toReal ^ 2 - 2 * ubx.wD.toReal) +
            (6 * ubx.vhat.toReal ^ 2 / tStar.toReal) -
            (24 * ubx.vhat.toReal ^ 2 / tStar.toReal) * ubx.z0.toReal) * r := by
        intro r; ring
      rw [hl]
      exact le_trans (harm_affine_bounds hrhoLo_le hrhoHi_ge).2
        (max_le (by rwa [← hl]) (by rwa [← hl]))
    have hGrad_q : ∀ k : Fin n, ∑ i : Fin n, J.qMuVec μ i * J.h3 i i k = 0 := by
      intro k
      have hg := hGrad k
      rw [quarticGrad_eq J hS mu0.toReal mu1.toReal k] at hg
      exact (mul_eq_zero.mp hg).resolve_left hS0
    have hLap_q :
        -(S - (n : ℝ)) * S * J.f4 + S * (2 * J.termA + J.termB) -
          μ * (-(S - (n : ℝ)) * J.f3 ^ 2 + 2 * J.f3 * J.termC) - 3 * ν * J.sumDSq ≤ 0 := by
      have hl := hLap
      rwa [quarticLaplacian_eq J hS mu0.toReal mu1.toReal] at hl
    rcases checkHarmonicUBoxProjAndSx_sound J hBand_save hnS hbp_save
      hsa_d hsb_d hsigLo_d hsigHi_d hxb_d hrt_d hYMax_d hwHi_d hmu0_d hmu1_d
      hua_d hub_d hth_d hsx_d hmuLo_ge1 hsa0 has hsb hsigLo0 hsigLo_le hsigHi_ge
      (le_trans hxa0 hax) hxb hrt_ge hua hub hjac_Y hwHi_le hProjSx with
      ⟨hth_nn, _, hth_ub, hsx_ub⟩
    have hu_sxHarm :
        let τ : ℝ := (n : ℝ) / ((n : ℝ) + 4)
        let sxHarm : ℝ :=
          min 2
            (2 / 3 + (8 / 3) * τ * (J.fDev / S ^ 2 + (J.aEff ^ 2 + J.wJac) / S ^ 3) +
              (8 / 3) * (1 - τ) * (μ - 1) ^ 2 * (J.f3 ^ 2 / S ^ 3) * J.thetaPsi μ)
        ubx.u.toReal ^ 2 * sxHarm ≤ 3 / 2 + 2 * ubx.u.toReal := by
      dsimp only
      exact le_trans (mul_le_mul_of_nonneg_left hsx_ub (sq_nonneg _)) hu_sxUb
    have hMaster :=
      J.master_harmonic_quartic_bochner_simons_bound hn4 hnS
        tStar.toReal μ ν ubx.u.toReal ubx.vhat.toReal ubx.khat.toReal ubx.z0.toReal
        ubx.wD.toReal ubx.Rub.toReal
        htStar_le htStar_half hu0 hu2 hμ1 hμ2 hk0 hk1 hz0_lo hz0_hi
        hv_pos hv_hi hwD_nn hwD_hi hRub_nn hRub_z0 hRub_z1 hu_sxHarm hGrad_q hLap_q
    have hMas_lt := checkHarmonicUBoxMaster_sound J hBand_save hnS hbp_save
      htStar_d htStar_num hsa_d hsb_d hsigLo_d hsigHi_d hxa_d hxb_d
      hmu0_d hmu1_d hua_d hub_d hu_d hRub_d hth_d hsx_d hc0W_d hnumB_d
      hu0 hRub_nn hmuLo_ge1 hsa0 has hsb hsigLo0 hsigLo_le hsigHi_ge
      hxa0 hax hxb hua hub hth_nn hth_ub hsx_ub hMas
    dsimp only [s, μ] at hMaster hMas_lt
    linarith only [hMaster, hMas_lt]

private theorem checkDim4HankelPruned_sound {S : ℝ} (J : CSCMinimalHypersurfaceJet 4 S)
    {sa sb xa xb : Frac} (hS : 0 < S)
    (hsa_d : 0 < sa.den) (hsb_d : 0 < sb.den) (hxa_d : 0 < xa.den) (hxb_d : 0 < xb.den)
    (hsa0 : 0 ≤ sa.toReal) (has : sa.toReal ≤ J.f3 ^ 2 / S ^ 3) (hsb : J.f3 ^ 2 / S ^ 3 ≤ sb.toReal)
    (hxa0 : 0 ≤ xa.toReal) (hax : xa.toReal ≤ J.fDev / S ^ 2) (hxb : J.fDev / S ^ 2 ≤ xb.toReal)
    (hchk : checkDim4HankelPruned sa sb xa xb = true) :
    False := by
  unfold checkDim4HankelPruned at hchk
  have hf0_d : (0 : ℤ) < f0.den := by decide
  have hf13_d : (0 : ℤ) < f1_3.den := by decide
  have hf32_d : (0 : ℤ) < f3_2.den := by decide
  have hfq_d : (0 : ℤ) < fquar.den := by decide
  have hf34_d : (0 : ℤ) < f3_4.den := by decide
  set rLof := fsub (fsub f1_3 sb) (fmul f3_2 xb)
  have hrLo_d : 0 < rLof.den :=
    fsub_den_pos (fsub_den_pos hf13_d hsb_d) (fmul_den_pos hf32_d hxb_d)
  set rHif := fsub (fsub f1_3 sa) (fmul f3_2 xa)
  have hrHi_d : 0 < rHif.den :=
    fsub_den_pos (fsub_den_pos hf13_d hsa_d) (fmul_den_pos hf32_d hxa_d)
  set s : ℝ := J.f3 ^ 2 / S ^ 3
  set x : ℝ := J.fDev / S ^ 2
  set r : ℝ := 1 / 3 - s - (3 / 2) * x
  have hr_lo : rLof.toReal ≤ r := by
    dsimp only [rLof, r]
    rw [toReal_fsub (fsub_den_pos hf13_d hsb_d) (fmul_den_pos hf32_d hxb_d),
      toReal_fsub hf13_d hsb_d, toReal_fmul, toReal_f1_3, toReal_f3_2]
    linarith only [hsb, hxb]
  have hr_hi : r ≤ rHif.toReal := by
    dsimp only [rHif, r]
    rw [toReal_fsub (fsub_den_pos hf13_d hsa_d) (fmul_den_pos hf32_d hxa_d),
      toReal_fsub hf13_d hsa_d, toReal_fmul, toReal_f1_3, toReal_f3_2]
    linarith only [has, hax]
  rcases harm_ivSqLo_sound hrLo_d hrHi_d hr_lo hr_hi with ⟨hrSq_d, hrSq_nn, hrSq_le⟩
  set lhsLof := fmul sa (ivSqLo rLof rHif)
  have hlhs_d : 0 < lhsLof.den := fmul_den_pos hsa_d hrSq_d
  have hlhs_le : lhsLof.toReal ≤ s * r ^ 2 := by
    dsimp only [lhsLof]; rw [toReal_fmul]
    exact mul_le_mul has hrSq_le hrSq_nn (le_trans hsa0 has)
  set qMaxf := fsub (fsub fquar xa) (fmul f3_4 sa)
  have hqM_d : 0 < qMaxf.den :=
    fsub_den_pos (fsub_den_pos hfq_d hxa_d) (fmul_den_pos hf34_d hsa_d)
  have hqM_ge : 1 / 4 - x - (3 / 4) * s ≤ qMaxf.toReal := by
    dsimp only [qMaxf]
    rw [toReal_fsub (fsub_den_pos hfq_d hxa_d) (fmul_den_pos hf34_d hsa_d),
      toReal_fsub hfq_d hxa_d, toReal_fmul, toReal_fquar, toReal_f3_4]
    linarith only [hax, has]
  set rhsHif := if fle f0 qMaxf then fmul (fmul xb xb) qMaxf else fmul (fmul xa xa) qMaxf
  have hrhs_d : 0 < rhsHif.den := by
    dsimp only [rhsHif]; split_ifs
    · exact fmul_den_pos (fmul_den_pos hxb_d hxb_d) hqM_d
    · exact fmul_den_pos (fmul_den_pos hxa_d hxa_d) hqM_d
  have hrhs_ge : x ^ 2 * (1 / 4 - x - (3 / 4) * s) ≤ rhsHif.toReal := by
    have h1 : x ^ 2 * (1 / 4 - x - (3 / 4) * s) ≤ x ^ 2 * qMaxf.toReal :=
      mul_le_mul_of_nonneg_left hqM_ge (sq_nonneg x)
    dsimp only [rhsHif]
    split_ifs with hq0
    · rw [toReal_fmul, toReal_fmul, ← sq]
      have hq_nn : 0 ≤ qMaxf.toReal := by simpa using (fle_iff hf0_d hqM_d).mp hq0
      have hx2_le : x ^ 2 ≤ xb.toReal ^ 2 := by
        have hp := mul_self_le_mul_self (le_trans hxa0 hax) hxb
        linarith [show x * x = x ^ 2 by ring, show xb.toReal * xb.toReal = xb.toReal ^ 2 by ring, hp]
      exact le_trans h1 (mul_le_mul_of_nonneg_right hx2_le hq_nn)
    · rw [toReal_fmul, toReal_fmul, ← sq]
      have hq_neg : qMaxf.toReal ≤ 0 := by
        have hnot : ¬ (0 : ℝ) ≤ qMaxf.toReal := fun h =>
          hq0 ((fle_iff hf0_d hqM_d).mpr (by simpa using h))
        linarith only [hnot]
      have hx2_ge : xa.toReal ^ 2 ≤ x ^ 2 := by
        have hp := mul_self_le_mul_self hxa0 hax
        linarith [show xa.toReal * xa.toReal = xa.toReal ^ 2 by ring, show x * x = x ^ 2 by ring, hp]
      exact le_trans h1 (mul_le_mul_of_nonpos_right hx2_ge hq_neg)
  have hlt : rhsHif.toReal < lhsLof.toReal := (flt_iff hrhs_d hlhs_d).mp hchk
  have hhank := J.hankel_discriminant_dim4 hS
  change s * r ^ 2 ≤ x ^ 2 * (1 / 4 - x - (3 / 4) * s) at hhank
  linarith only [hlhs_le, hrhs_ge, hlt, hhank]

private theorem dim4UPinBounds_sound {S : ℝ} (J : CSCMinimalHypersurfaceJet 4 S)
    {sa sb sigLo sigHi xa xb : Frac} (hS : 0 < S)
    (hsa_d : 0 < sa.den) (hsb_d : 0 < sb.den)
    (hsigLo_d : 0 < sigLo.den) (hsigHi_d : 0 < sigHi.den)
    (hxa_d : 0 < xa.den) (hxb_d : 0 < xb.den)
    (has : sa.toReal ≤ J.f3 ^ 2 / S ^ 3) (hsb : J.f3 ^ 2 / S ^ 3 ≤ sb.toReal)
    (hsigLo0 : 0 ≤ sigLo.toReal)
    (hsigLo_le : sigLo.toReal ≤ J.sigmaNorm) (hsigHi_ge : J.sigmaNorm ≤ sigHi.toReal)
    (hxa_pos : 0 < xa.toReal) (hax : xa.toReal ≤ J.fDev / S ^ 2) (hxb : J.fDev / S ^ 2 ≤ xb.toReal) :
    let p := dim4UPinBounds sa sb sigLo sigHi xa xb
    0 < p.1.den ∧ 0 < p.2.den ∧ p.1.toReal ≤ J.uTilde ∧ J.uTilde ≤ p.2.toReal := by
  intro p
  have hf0_d : (0 : ℤ) < f0.den := by decide
  have hf13_d : (0 : ℤ) < f1_3.den := by decide
  have hf32_d : (0 : ℤ) < f3_2.den := by decide
  have hxa_num : 0 < xa.num := harm_pos_num_of_pos_toReal hxa_d hxa_pos
  have hxb_pos : 0 < xb.toReal := lt_of_lt_of_le (lt_of_lt_of_le hxa_pos hax) hxb
  have hxb_num : 0 < xb.num := harm_pos_num_of_pos_toReal hxb_d hxb_pos
  have hx_pos : 0 < J.fDev / S ^ 2 := lt_of_lt_of_le hxa_pos hax
  rcases harm_jet_norm_helpers J (by decide : 4 ≤ 4) hS with ⟨⟨hσ_nn, _⟩, _, _, _⟩
  set rLof := fsub (fsub f1_3 sb) (fmul f3_2 xb)
  have hrLo_d : 0 < rLof.den :=
    fsub_den_pos (fsub_den_pos hf13_d hsb_d) (fmul_den_pos hf32_d hxb_d)
  set rHif := fsub (fsub f1_3 sa) (fmul f3_2 xa)
  have hrHi_d : 0 < rHif.den :=
    fsub_den_pos (fsub_den_pos hf13_d hsa_d) (fmul_den_pos hf32_d hxa_d)
  set r : ℝ := 1 / 3 - J.f3 ^ 2 / S ^ 3 - (3 / 2) * (J.fDev / S ^ 2)
  have hr_lo : rLof.toReal ≤ r := by
    dsimp only [rLof, r]
    rw [toReal_fsub (fsub_den_pos hf13_d hsb_d) (fmul_den_pos hf32_d hxb_d),
      toReal_fsub hf13_d hsb_d, toReal_fmul, toReal_f1_3, toReal_f3_2]
    linarith only [hsb, hxb]
  have hr_hi : r ≤ rHif.toReal := by
    dsimp only [rHif, r]
    rw [toReal_fsub (fsub_den_pos hf13_d hsa_d) (fmul_den_pos hf32_d hxa_d),
      toReal_fsub hf13_d hsa_d, toReal_fmul, toReal_f1_3, toReal_f3_2]
    linarith only [has, hax]
  set srLof := if fle f0 rLof then fmul sigLo rLof else fmul sigHi rLof
  have hsrLo_d : 0 < srLof.den := by
    dsimp only [srLof]; split_ifs
    · exact fmul_den_pos hsigLo_d hrLo_d
    · exact fmul_den_pos hsigHi_d hrLo_d
  set srHif := if fle f0 rHif then fmul sigHi rHif else fmul sigLo rHif
  have hsrHi_d : 0 < srHif.den := by
    dsimp only [srHif]; split_ifs
    · exact fmul_den_pos hsigHi_d hrHi_d
    · exact fmul_den_pos hsigLo_d hrHi_d
  have hpin := J.x_mul_uTilde_eq_dim4 hS
  change (J.fDev / S ^ 2) * J.uTilde = J.sigmaNorm * r at hpin
  have hsr_lo : srLof.toReal ≤ (J.fDev / S ^ 2) * J.uTilde := by
    rw [hpin]
    have h1 : J.sigmaNorm * rLof.toReal ≤ J.sigmaNorm * r :=
      mul_le_mul_of_nonneg_left hr_lo hσ_nn
    dsimp only [srLof]
    split_ifs with hr0
    · rw [toReal_fmul]
      have hnn : 0 ≤ rLof.toReal := by simpa using (fle_iff hf0_d hrLo_d).mp hr0
      exact le_trans (mul_le_mul_of_nonneg_right hsigLo_le hnn) h1
    · rw [toReal_fmul]
      have hneg : rLof.toReal ≤ 0 := by
        have hnot : ¬ (0 : ℝ) ≤ rLof.toReal := fun h =>
          hr0 ((fle_iff hf0_d hrLo_d).mpr (by simpa using h))
        linarith only [hnot]
      exact le_trans (mul_le_mul_of_nonpos_right hsigHi_ge hneg) h1
  have hsr_hi : (J.fDev / S ^ 2) * J.uTilde ≤ srHif.toReal := by
    rw [hpin]
    have h1 : J.sigmaNorm * r ≤ J.sigmaNorm * rHif.toReal :=
      mul_le_mul_of_nonneg_left hr_hi hσ_nn
    dsimp only [srHif]
    split_ifs with hr0
    · rw [toReal_fmul]
      have hnn : 0 ≤ rHif.toReal := by simpa using (fle_iff hf0_d hrHi_d).mp hr0
      exact le_trans h1 (mul_le_mul_of_nonneg_right hsigHi_ge hnn)
    · rw [toReal_fmul]
      have hneg : rHif.toReal ≤ 0 := by
        have hnot : ¬ (0 : ℝ) ≤ rHif.toReal := fun h =>
          hr0 ((fle_iff hf0_d hrHi_d).mpr (by simpa using h))
        linarith only [hnot]
      have _ := hsigLo0
      exact le_trans h1 (mul_le_mul_of_nonpos_right hsigLo_le hneg)
  have hp1_eq : p.1 = (if fle f0 srLof then fdiv srLof xb else fdiv srLof xa) := rfl
  have hp2_eq : p.2 = (if fle f0 srHif then fdiv srHif xa else fdiv srHif xb) := rfl
  have hp1_d : 0 < p.1.den := by
    rw [hp1_eq]; split_ifs
    · exact fdiv_den_pos hsrLo_d hxb_num
    · exact fdiv_den_pos hsrLo_d hxa_num
  have hp2_d : 0 < p.2.den := by
    rw [hp2_eq]; split_ifs
    · exact fdiv_den_pos hsrHi_d hxa_num
    · exact fdiv_den_pos hsrHi_d hxb_num
  have hu_ge : p.1.toReal ≤ J.uTilde := by
    have hdiv : srLof.toReal / (J.fDev / S ^ 2) ≤ J.uTilde :=
      (div_le_iff₀' hx_pos).mpr hsr_lo
    rw [hp1_eq]
    split_ifs with hs0
    · rw [toReal_fdiv hsrLo_d hxb_d hxb_num]
      have hnn : 0 ≤ srLof.toReal := by simpa using (fle_iff hf0_d hsrLo_d).mp hs0
      have hstep : srLof.toReal / xb.toReal ≤ srLof.toReal / (J.fDev / S ^ 2) := by
        rw [div_le_div_iff₀ hxb_pos hx_pos]
        exact mul_le_mul_of_nonneg_left hxb hnn
      exact le_trans hstep hdiv
    · rw [toReal_fdiv hsrLo_d hxa_d hxa_num]
      have hneg : srLof.toReal ≤ 0 := by
        have hnot : ¬ (0 : ℝ) ≤ srLof.toReal := fun h =>
          hs0 ((fle_iff hf0_d hsrLo_d).mpr (by simpa using h))
        linarith only [hnot]
      have hstep : srLof.toReal / xa.toReal ≤ srLof.toReal / (J.fDev / S ^ 2) := by
        rw [div_le_div_iff₀ hxa_pos hx_pos]
        exact mul_le_mul_of_nonpos_left hax hneg
      exact le_trans hstep hdiv
  have hu_le : J.uTilde ≤ p.2.toReal := by
    have hdiv : J.uTilde ≤ srHif.toReal / (J.fDev / S ^ 2) :=
      (le_div_iff₀' hx_pos).mpr hsr_hi
    rw [hp2_eq]
    split_ifs with hs0
    · rw [toReal_fdiv hsrHi_d hxa_d hxa_num]
      have hnn : 0 ≤ srHif.toReal := by simpa using (fle_iff hf0_d hsrHi_d).mp hs0
      have hstep : srHif.toReal / (J.fDev / S ^ 2) ≤ srHif.toReal / xa.toReal := by
        rw [div_le_div_iff₀ hx_pos hxa_pos]
        exact mul_le_mul_of_nonneg_left hax hnn
      exact le_trans hdiv hstep
    · rw [toReal_fdiv hsrHi_d hxb_d hxb_num]
      have hneg : srHif.toReal ≤ 0 := by
        have hnot : ¬ (0 : ℝ) ≤ srHif.toReal := fun h =>
          hs0 ((fle_iff hf0_d hsrHi_d).mpr (by simpa using h))
        linarith only [hnot]
      have hstep : srHif.toReal / (J.fDev / S ^ 2) ≤ srHif.toReal / xb.toReal := by
        rw [div_le_div_iff₀ hx_pos hxb_pos]
        exact mul_le_mul_of_nonpos_left hxb hneg
      exact le_trans hdiv hstep
  exact ⟨hp1_d, hp2_d, hu_ge, hu_le⟩

private theorem checkHarmonicUBoxChain_sound {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S)
    {sa sb sigLo sigHi xa xb rtXbHi YMax : Frac} {hbp : HarmonicBandSpec}
    {tStar mu0 mu1 : Frac} {uPinHi : Option Frac}
    (hBand : HarmonicBandValid hbp n) (hnS : (n : ℝ) < S)
    (htStar_le : (S - (n : ℝ)) / S ≤ tStar.toReal)
    (hbp_chk : checkHarmonicBandSpec hbp = true)
    (htStar_d : 0 < tStar.den) (htStar_num : 0 < tStar.num) (htStar_half : tStar.toReal ≤ 1 / 2)
    (hsa_d : 0 < sa.den) (hsb_d : 0 < sb.den)
    (hsigLo_d : 0 < sigLo.den) (hsigHi_d : 0 < sigHi.den)
    (hxa_d : 0 < xa.den) (hxb_d : 0 < xb.den) (hrt_d : 0 < rtXbHi.den) (hYMax_d : 0 < YMax.den)
    (hmu0_d : 0 < mu0.den) (hmu1_d : 0 < mu1.den)
    (hsa0 : 0 ≤ sa.toReal)
    (has : sa.toReal ≤ J.f3 ^ 2 / S ^ 3) (hsb : J.f3 ^ 2 / S ^ 3 ≤ sb.toReal)
    (hsigLo0 : 0 ≤ sigLo.toReal)
    (hsigLo_le : sigLo.toReal ≤ J.sigmaNorm) (hsigHi_ge : J.sigmaNorm ≤ sigHi.toReal)
    (hxa0 : 0 ≤ xa.toReal) (hax : xa.toReal ≤ J.fDev / S ^ 2) (hxb : J.fDev / S ^ 2 ≤ xb.toReal)
    (hrt_ge : Real.sqrt (J.fDev / S ^ 2) ≤ rtXbHi.toReal)
    (hjac_Y : hbp.base.alphaLo.toReal * J.uTilde ^ 2 + 2 * (J.wJac / S ^ 3) ≤ YMax.toReal)
    (huPin_prop :
      match uPinHi with
      | none => True
      | some pHi => 0 < pHi.den ∧ J.uTilde ≤ pHi.toReal)
    (hGrad : ∀ k : Fin n, quarticGrad S mu0.toReal mu1.toReal J k = 0)
    (hLap : quarticLaplacian S mu0.toReal mu1.toReal J ≤ 0) :
    ∀ (uboxes : List UBoxCert) (curU : Frac),
      0 < curU.den →
      curU.toReal ≤ J.uTilde →
      checkHarmonicUBoxChain sa sb sigLo sigHi xa xb rtXbHi YMax hbp tStar mu0 mu1 curU uPinHi uboxes = true →
      False
  | [], _, _, _, hchk => by simp [checkHarmonicUBoxChain] at hchk
  | [ubx], curU, hcur_d, hcur_le, hchk => by
      unfold checkHarmonicUBoxChain at hchk
      simp only [Bool.and_eq_true, and_assoc] at hchk
      rcases hchk with ⟨hua_cur, htop_b, hub_chk⟩
      have hub_save := hub_chk
      unfold checkHarmonicUBox checkHarmonicUBoxDomains checkUBoxPosDen at hub_chk
      simp only [Bool.and_eq_true, posDen_iff, and_assoc] at hub_chk
      have hua_d : 0 < ubx.ua.den := hub_chk.1
      have hub_d : 0 < ubx.ub.den := hub_chk.2.1
      have hua : ubx.ua.toReal ≤ J.uTilde :=
        le_trans ((fle_iff hua_d hcur_d).mp hua_cur) hcur_le
      have hub : J.uTilde ≤ ubx.ub.toReal := by
        cases uPinHi with
        | some pHi =>
            rcases huPin_prop with ⟨hpHi_d, hpHi_ge⟩
            exact le_trans hpHi_ge ((fle_iff hpHi_d hub_d).mp htop_b)
        | none =>
            simp only [Bool.and_eq_true] at htop_b
            rcases htop_b with ⟨hub0_b, hY_ub_b⟩
            have hbp_tmp := hbp_chk
            unfold checkHarmonicBandSpec checkBandSpec at hbp_tmp
            simp only [Bool.and_eq_true, posDen_iff, and_assoc] at hbp_tmp
            have halpha_d : 0 < hbp.base.alphaLo.den := hbp_tmp.2.2.2.2.1
            have hf0_d : (0 : ℤ) < f0.den := by decide
            have hub0 : 0 ≤ ubx.ub.toReal := by simpa using (fle_iff hf0_d hub_d).mp hub0_b
            have hY_ub : YMax.toReal ≤ hbp.base.alphaLo.toReal * ubx.ub.toReal ^ 2 := by
              have hr := (fle_iff hYMax_d (fmul_den_pos halpha_d (fmul_den_pos hub_d hub_d))).mp hY_ub_b
              rw [toReal_fmul, toReal_fmul, ← sq] at hr; exact hr
            by_contra hgt
            push Not at hgt
            have hS : 0 < S := lt_trans (by exact_mod_cast (by linarith [hBand.1.1] : 0 < n)) hnS
            have hw_nn : 0 ≤ 2 * (J.wJac / S ^ 3) :=
              mul_nonneg zero_le_two (div_nonneg J.wJac_nonneg (pow_nonneg (le_of_lt hS) 3))
            have hα_pos : 0 < hbp.base.alphaLo.toReal := by linarith [hBand.1.2.2.2.2.2.2.2.2.1]
            have hu2_gt : ubx.ub.toReal ^ 2 < J.uTilde ^ 2 := by
              have hp := mul_lt_mul' (le_of_lt hgt) hgt hub0 (lt_of_le_of_lt hub0 hgt)
              linarith [show ubx.ub.toReal * ubx.ub.toReal = ubx.ub.toReal ^ 2 by ring,
                show J.uTilde * J.uTilde = J.uTilde ^ 2 by ring, hp]
            have hm := mul_lt_mul_of_pos_left hu2_gt hα_pos
            linarith only [hjac_Y, hw_nn, hY_ub, hm]
      exact checkHarmonicUBox_sound J hBand hnS htStar_le hbp_chk htStar_d htStar_num htStar_half
        hsa_d hsb_d hsigLo_d hsigHi_d hxa_d hxb_d hrt_d hYMax_d hmu0_d hmu1_d hsa0 has hsb
        hsigLo0 hsigLo_le hsigHi_ge hxa0 hax hxb hrt_ge hua hub hjac_Y hGrad hLap hub_save
  | ubx :: ubx2 :: rest, curU, hcur_d, hcur_le, hchk => by
      simp only [checkHarmonicUBoxChain, Bool.and_eq_true, and_assoc] at hchk
      rcases hchk with ⟨hua_cur, hub_chk, hrest_chk⟩
      have hub_save := hub_chk
      unfold checkHarmonicUBox checkHarmonicUBoxDomains checkUBoxPosDen at hub_chk
      simp only [Bool.and_eq_true, posDen_iff, and_assoc] at hub_chk
      have hua_d : 0 < ubx.ua.den := hub_chk.1
      have hub_d : 0 < ubx.ub.den := hub_chk.2.1
      by_cases hle_u : J.uTilde ≤ ubx.ub.toReal
      · have hua : ubx.ua.toReal ≤ J.uTilde :=
          le_trans ((fle_iff hua_d hcur_d).mp hua_cur) hcur_le
        exact checkHarmonicUBox_sound J hBand hnS htStar_le hbp_chk htStar_d htStar_num htStar_half
          hsa_d hsb_d hsigLo_d hsigHi_d hxa_d hxb_d hrt_d hYMax_d hmu0_d hmu1_d hsa0 has hsb
          hsigLo0 hsigLo_le hsigHi_ge hxa0 hax hxb hrt_ge hua hle_u hjac_Y hGrad hLap hub_save
      · push Not at hle_u
        exact checkHarmonicUBoxChain_sound J hBand hnS htStar_le hbp_chk htStar_d htStar_num htStar_half
          hsa_d hsb_d hsigLo_d hsigHi_d hxa_d hxb_d hrt_d hYMax_d hmu0_d hmu1_d hsa0 has hsb
          hsigLo0 hsigLo_le hsigHi_ge hxa0 hax hxb hrt_ge hjac_Y huPin_prop hGrad hLap
          (ubx2 :: rest) ubx.ub hub_d (le_of_lt hle_u) hrest_chk

private theorem checkHarmonicXBox_sound {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S)
    {sa sb sigLo sigHi : Frac} {hbp : HarmonicBandSpec} {tStar mu0 mu1 : Frac} {box : XBoxCert}
    (hBand : HarmonicBandValid hbp n) (hnS : (n : ℝ) < S)
    (htStar_le : (S - (n : ℝ)) / S ≤ tStar.toReal)
    (hbp_chk : checkHarmonicBandSpec hbp = true)
    (htStar_d : 0 < tStar.den) (htStar_num : 0 < tStar.num) (htStar_half : tStar.toReal ≤ 1 / 2)
    (hsa_d : 0 < sa.den) (hsb_d : 0 < sb.den)
    (hsigLo_d : 0 < sigLo.den) (hsigHi_d : 0 < sigHi.den)
    (hmu0_d : 0 < mu0.den) (hmu1_d : 0 < mu1.den)
    (hsa0 : 0 ≤ sa.toReal)
    (has : sa.toReal ≤ J.f3 ^ 2 / S ^ 3) (hsb : J.f3 ^ 2 / S ^ 3 ≤ sb.toReal)
    (hsigLo0 : 0 ≤ sigLo.toReal)
    (hsigLo_le : sigLo.toReal ≤ J.sigmaNorm) (hsigHi_ge : J.sigmaNorm ≤ sigHi.toReal)
    (hax : box.xa.toReal ≤ J.fDev / S ^ 2) (hxb : J.fDev / S ^ 2 ≤ box.xb.toReal)
    (hGrad : ∀ k : Fin n, quarticGrad S mu0.toReal mu1.toReal J k = 0)
    (hLap : quarticLaplacian S mu0.toReal mu1.toReal J ≤ 0)
    (hchk : checkHarmonicXBox sa sb sigLo sigHi hbp tStar mu0 mu1 box = true) :
    False := by
  unfold checkHarmonicXBox at hchk
  simp only [Bool.and_eq_true, posDen_iff, and_assoc] at hchk
  rcases hchk with ⟨hxa_d, hxb_d, hrt_d, hxa0_b, hxab_b, hrt0_b, hrt_sq_b, hU_chk⟩
  have _ := hxab_b
  have hf0_d : (0 : ℤ) < f0.den := by decide
  have hf1_d : (0 : ℤ) < f1.den := by decide
  have hf2_d : (0 : ℤ) < f2.den := by decide
  have hxa0 : 0 ≤ box.xa.toReal := by simpa using (fle_iff hf0_d hxa_d).mp hxa0_b
  have hrt0 : 0 ≤ box.rtXbHi.toReal := by simpa using (fle_iff hf0_d hrt_d).mp hrt0_b
  have hrt_ge : Real.sqrt (J.fDev / S ^ 2) ≤ box.rtXbHi.toReal := by
    have hsq : box.xb.toReal ≤ box.rtXbHi.toReal ^ 2 := by
      have hr := (fle_iff hxb_d (fmul_den_pos hrt_d hrt_d)).mp hrt_sq_b
      rwa [toReal_fmul, ← sq] at hr
    calc Real.sqrt (J.fDev / S ^ 2) ≤ Real.sqrt (box.rtXbHi.toReal ^ 2) :=
        Real.sqrt_le_sqrt (le_trans hxb hsq)
      _ = box.rtXbHi.toReal := Real.sqrt_sq hrt0
  have hbp_save := hbp_chk
  unfold checkHarmonicBandSpec checkBandSpec at hbp_chk
  simp only [Bool.and_eq_true, posDen_iff, and_assoc] at hbp_chk
  rcases hbp_chk with ⟨hsigA_d, _, hinvL_d, _, halpha_d, _⟩
  set jacBasef := fsub (fsub f1 (fmul f2 hbp.base.sigA)) (fmul (fadd f1 hbp.base.invN2Lo) sa)
  have hjac_d : 0 < jacBasef.den :=
    fsub_den_pos (fsub_den_pos hf1_d (fmul_den_pos hf2_d hsigA_d))
      (fmul_den_pos (fadd_den_pos hf1_d hinvL_d) hsa_d)
  set YMaxf := fsub jacBasef (fmul f2 box.xa)
  have hYMax_d : 0 < YMaxf.den := fsub_den_pos hjac_d (fmul_den_pos hf2_d hxa_d)
  have hBand_save := hBand
  rcases hBand.1 with ⟨hn4, _, hsigA_le, _, _, hinvL_le, _, _, halpha_ge1, halpha_le_n, _⟩
  have hn4_r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
  have hS : 0 < S := lt_trans (by linarith only [hn4_r]) hnS
  have hS0 : S ≠ 0 := ne_of_gt hS
  have hS3 : 0 < S ^ 3 := pow_pos hS 3
  rcases harm_jet_norm_helpers J hn4 hS with ⟨_, huT_sq, _, _⟩
  have hjac_Y : hbp.base.alphaLo.toReal * J.uTilde ^ 2 + 2 * (J.wJac / S ^ 3) ≤ YMaxf.toReal := by
    have hjb := J.jacobi_uJac_wJac_bound hn4 hS
    have hn2_pos : (0 : ℝ) < (n : ℝ) - 2 := by linarith only [hn4_r]
    have hdiv := div_le_div_of_nonneg_right hjb (le_of_lt hS3)
    have hl :
        ((((n : ℝ) - 2) / ((n : ℝ) - 3)) * J.uJac ^ 2 + 2 * J.wJac) / S ^ 3 =
          (((n : ℝ) - 2) / ((n : ℝ) - 3)) * J.uTilde ^ 2 + 2 * (J.wJac / S ^ 3) := by
      rw [huT_sq]; field_simp [hS0]
    have hr :
        ((1 - 2 / (n : ℝ)) * S ^ 3 - 2 * S * J.fDev -
            (((n : ℝ) - 1) / ((n : ℝ) - 2)) * J.f3 ^ 2) / S ^ 3 =
          (1 - 2 * (1 / (n : ℝ))) - (1 + 1 / ((n : ℝ) - 2)) * (J.f3 ^ 2 / S ^ 3) -
            2 * (J.fDev / S ^ 2) := by
      field_simp [hS0, ne_of_gt hn2_pos]; ring
    rw [hl, hr] at hdiv
    have hY_eq :
        YMaxf.toReal =
          (1 - 2 * hbp.base.sigA.toReal) - (1 + hbp.base.invN2Lo.toReal) * sa.toReal -
            2 * box.xa.toReal := by
      dsimp only [YMaxf, jacBasef]
      rw [toReal_fsub hjac_d (fmul_den_pos hf2_d hxa_d),
        toReal_fsub (fsub_den_pos hf1_d (fmul_den_pos hf2_d hsigA_d))
          (fmul_den_pos (fadd_den_pos hf1_d hinvL_d) hsa_d),
        toReal_fsub hf1_d (fmul_den_pos hf2_d hsigA_d),
        toReal_fmul, toReal_fmul, toReal_fadd hf1_d hinvL_d, toReal_fmul,
        toReal_f1, toReal_f2]
    rw [hY_eq]
    have hm1 := mul_le_mul_of_nonneg_right halpha_le_n (sq_nonneg J.uTilde)
    have hm2 : (1 + hbp.base.invN2Lo.toReal) * sa.toReal ≤
        (1 + 1 / ((n : ℝ) - 2)) * (J.f3 ^ 2 / S ^ 3) :=
      mul_le_mul (by linarith only [hinvL_le]) has hsa0 (by positivity)
    linarith only [hdiv, hm1, hm2, hsigA_le, hax]
  cases huboxes : box.uBoxes with
  | nil =>
      rw [huboxes] at hU_chk
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hU_chk
      rcases hU_chk with hY_neg_b | ⟨hdim4_b, hhank_b⟩
      · have hY_neg : YMaxf.toReal < 0 := by simpa using (flt_iff hYMax_d hf0_d).mp hY_neg_b
        have hnn1 : 0 ≤ hbp.base.alphaLo.toReal * J.uTilde ^ 2 :=
          mul_nonneg (by linarith only [halpha_ge1]) (sq_nonneg _)
        have hnn2 : 0 ≤ 2 * (J.wJac / S ^ 3) :=
          mul_nonneg zero_le_two (div_nonneg J.wJac_nonneg (le_of_lt hS3))
        linarith only [hjac_Y, hY_neg, hnn1, hnn2]
      · have hn_eq4 : n = 4 := hBand_save.2.2.2.2.2 hdim4_b
        subst hn_eq4
        exact checkDim4HankelPruned_sound J hS hsa_d hsb_d hxa_d hxb_d hsa0 has hsb hxa0 hax hxb hhank_b
  | cons u0 rest =>
      rw [huboxes] at hU_chk
      simp only [Bool.or_eq_true, Bool.and_eq_true, and_assoc] at hU_chk
      -- Extract `0 < u0.ua.den` from either branch's `checkHarmonicUBoxChain`:
      have get_ua_den : ∀ (pOpt : Option Frac),
          checkHarmonicUBoxChain sa sb sigLo sigHi box.xa box.xb box.rtXbHi YMaxf hbp
            tStar mu0 mu1 u0.ua pOpt (u0 :: rest) = true → 0 < u0.ua.den := by
        intro pOpt hch
        cases rest with
        | nil =>
            unfold checkHarmonicUBoxChain at hch
            simp only [Bool.and_eq_true, and_assoc] at hch
            have hu_c := hch.2.2
            unfold checkHarmonicUBox checkHarmonicUBoxDomains checkUBoxPosDen at hu_c
            simp only [Bool.and_eq_true, posDen_iff, and_assoc] at hu_c
            exact hu_c.1
        | cons u1 rest2 =>
            simp only [checkHarmonicUBoxChain, Bool.and_eq_true, and_assoc] at hch
            have hu_c := hch.2.1
            unfold checkHarmonicUBox checkHarmonicUBoxDomains checkUBoxPosDen at hu_c
            simp only [Bool.and_eq_true, posDen_iff, and_assoc] at hu_c
            exact hu_c.1
      rcases hU_chk with ⟨hu0_le0_b, hY_u0_b, hchain_none⟩ | ⟨hdim4_b, hxa_pos_b, hpin_lo_b, hchain_pin⟩
      · have hua_d : 0 < u0.ua.den := get_ua_den none hchain_none
        have hua_le0 : u0.ua.toReal ≤ 0 := by simpa using (fle_iff hua_d hf0_d).mp hu0_le0_b
        have hY_ua : YMaxf.toReal ≤ hbp.base.alphaLo.toReal * u0.ua.toReal ^ 2 := by
          have hr := (fle_iff hYMax_d (fmul_den_pos halpha_d (fmul_den_pos hua_d hua_d))).mp hY_u0_b
          rw [toReal_fmul, toReal_fmul, ← sq] at hr; exact hr
        have hua_le_u : u0.ua.toReal ≤ J.uTilde := by
          by_contra hlt
          push Not at hlt
          have hw_nn : 0 ≤ 2 * (J.wJac / S ^ 3) :=
            mul_nonneg zero_le_two (div_nonneg J.wJac_nonneg (le_of_lt hS3))
          have hna0 : 0 ≤ -u0.ua.toReal := by linarith only [hua_le0]
          have hnlt : -u0.ua.toReal < -J.uTilde := by linarith only [hlt]
          have hp := mul_lt_mul' (le_of_lt hnlt) hnlt hna0 (lt_of_le_of_lt hna0 hnlt)
          have hu2_gt : u0.ua.toReal ^ 2 < J.uTilde ^ 2 := by
            linarith [show (-u0.ua.toReal) * (-u0.ua.toReal) = u0.ua.toReal ^ 2 by ring,
              show (-J.uTilde) * (-J.uTilde) = J.uTilde ^ 2 by ring, hp]
          have hm := mul_lt_mul_of_pos_left hu2_gt (by linarith only [halpha_ge1])
          linarith only [hjac_Y, hw_nn, hY_ua, hm]
        exact checkHarmonicUBoxChain_sound (uPinHi := none) J hBand_save hnS htStar_le hbp_save
          htStar_d htStar_num htStar_half hsa_d hsb_d hsigLo_d hsigHi_d
          hxa_d hxb_d hrt_d hYMax_d hmu0_d hmu1_d hsa0 has hsb hsigLo0 hsigLo_le hsigHi_ge
          hxa0 hax hxb hrt_ge hjac_Y trivial hGrad hLap (u0 :: rest) u0.ua hua_d hua_le_u hchain_none
      · have hn_eq4 : n = 4 := hBand_save.2.2.2.2.2 hdim4_b
        subst hn_eq4
        have hxa_pos : 0 < box.xa.toReal := by simpa using (flt_iff hf0_d hxa_d).mp hxa_pos_b
        set pin := dim4UPinBounds sa sb sigLo sigHi box.xa box.xb
        rcases dim4UPinBounds_sound J hS hsa_d hsb_d hsigLo_d hsigHi_d hxa_d hxb_d
          has hsb hsigLo0 hsigLo_le hsigHi_ge hxa_pos hax hxb with
          ⟨hpinL_d, hpinH_d, hpinL_le, hpinH_ge⟩
        have hua_d : 0 < u0.ua.den := get_ua_den (some pin.2) hchain_pin
        have hua_le_u : u0.ua.toReal ≤ J.uTilde :=
          le_trans ((fle_iff hua_d hpinL_d).mp hpin_lo_b) hpinL_le
        exact checkHarmonicUBoxChain_sound (uPinHi := some pin.2) J hBand_save hnS htStar_le hbp_save
          htStar_d htStar_num htStar_half hsa_d hsb_d hsigLo_d hsigHi_d
          hxa_d hxb_d hrt_d hYMax_d hmu0_d hmu1_d hsa0 has hsb hsigLo0 hsigLo_le hsigHi_ge
          hxa0 hax hxb hrt_ge hjac_Y ⟨hpinH_d, hpinH_ge⟩ hGrad hLap
          (u0 :: rest) u0.ua hua_d hua_le_u hchain_pin

private theorem harm_gVal_le_of_seq_tendsto {n : ℕ} {S : ℝ}
    (M : CompleteCSCMinimalHypersurfaceModel n S)
    (hn : 0 < n) (hS : 0 < S)
    (JLim : CSCMinimalHypersurfaceJet n S) (seq : ℕ → M.Point)
    (hf3 : Filter.Tendsto (fun m => (M.jet (seq m)).f3) Filter.atTop (𝓝 JLim.f3))
    (hf4 : Filter.Tendsto (fun m => (M.jet (seq m)).f4) Filter.atTop (𝓝 JLim.f4))
    (μ0 μ1 gCap : ℝ)
    (hp : ∀ p : M.Point,
      gVal μ0 μ1 ((M.jet p).fDev / S ^ 2) ((M.jet p).f3 ^ 2 / S ^ 3) ≤ gCap) :
    gVal μ0 μ1 (JLim.fDev / S ^ 2) (JLim.f3 ^ 2 / S ^ 3) ≤ gCap := by
  rw [gVal_le_iff_quarticPotential_le JLim hn hS]
  have hseq_le : ∀ m : ℕ,
      quarticPotential S μ0 μ1 (M.jet (seq m)) ≤ S ^ 3 * (1 / (4 * (n : ℝ)) + gCap) :=
    fun m => (gVal_le_iff_quarticPotential_le (M.jet (seq m)) hn hS μ0 μ1 gCap).mp (hp (seq m))
  have htend :
      Filter.Tendsto (fun m => quarticPotential S μ0 μ1 (M.jet (seq m)))
        Filter.atTop (𝓝 (quarticPotential S μ0 μ1 JLim)) := by
    unfold quarticPotential
    exact ((hf4.const_mul (S / 4)).sub ((hf3.pow 2).const_mul (μ0 / 6))).sub
      ((hf3.pow 4).const_mul (μ1 / (12 * S ^ 3)))
  exact le_of_tendsto htend (Filter.Eventually.of_forall hseq_le)

private theorem applyHarmonicPrevCapsHi_sound {n : ℕ} {S : ℝ}
    (M : CompleteCSCMinimalHypersurfaceModel n S)
    (hn : 0 < n) (hS : 0 < S)
    (JLim : CSCMinimalHypersurfaceJet n S) (seq : ℕ → M.Point)
    (hf3 : Filter.Tendsto (fun m => (M.jet (seq m)).f3) Filter.atTop (𝓝 JLim.f3))
    (hf4 : Filter.Tendsto (fun m => (M.jet (seq m)).f4) Filter.atTop (𝓝 JLim.f4))
    (sa sb sMid : Frac) (hsa_d : 0 < sa.den) (hsb_d : 0 < sb.den) (hsm_d : 0 < sMid.den)
    (has : sa.toReal ≤ JLim.f3 ^ 2 / S ^ 3) (hsb : JLim.f3 ^ 2 / S ^ 3 ≤ sb.toReal) :
    ∀ (prevCaps : List PrevCap) (xHi : Frac),
      HarmonicPrevCapsHold M prevCaps →
      0 < xHi.den →
      JLim.fDev / S ^ 2 ≤ xHi.toReal →
      0 < (applyHarmonicPrevCapsHi sa sb sMid prevCaps xHi).den ∧
        JLim.fDev / S ^ 2 ≤ (applyHarmonicPrevCapsHi sa sb sMid prevCaps xHi).toReal
  | [], xHi, _, hxHi_d, hxHi_le => ⟨hxHi_d, hxHi_le⟩
  | pc :: rest, xHi, hPrev, hxHi_d, hxHi_le => by
      rcases hPrev pc List.mem_cons_self with ⟨hmu0_d, hmu1_d, hg_d, hp_bound⟩
      have hrest : HarmonicPrevCapsHold M rest := fun q hq => hPrev q (List.mem_cons_of_mem _ hq)
      have hJ_g := harm_gVal_le_of_seq_tendsto M hn hS JLim seq hf3 hf4 _ _ _ hp_bound
      have hf0_d : (0 : ℤ) < f0.den := by decide
      have hf2_d : (0 : ℤ) < f2.den := by decide
      have hf3_d : (0 : ℤ) < f3.den := by decide
      have hf4_d : (0 : ℤ) < f4.den := by decide
      have hf13_d : (0 : ℤ) < f1_3.den := by decide
      set c0f := fmul f4 pc.gCap
      have hc0_d : 0 < c0f.den := fmul_den_pos hf4_d hg_d
      set c1f := fmul (fsub (fmul f2 pc.mu0) f3) f1_3
      have hc1_d : 0 < c1f.den :=
        fmul_den_pos (fsub_den_pos (fmul_den_pos hf2_d hmu0_d) hf3_d) hf13_d
      set c2f := fmul pc.mu1 f1_3
      have hc2_d : 0 < c2f.den := fmul_den_pos hmu1_d hf13_d
      set s : ℝ := JLim.f3 ^ 2 / S ^ 3
      set x : ℝ := JLim.fDev / S ^ 2
      have hx_quad :
          x ≤ 4 * pc.gCap.toReal + ((2 * pc.mu0.toReal - 3) / 3) * s +
            (pc.mu1.toReal / 3) * s ^ 2 := by
        unfold gVal at hJ_g; linarith
      unfold applyHarmonicPrevCapsHi
      dsimp only
      split_ifs with hmu1_b
      · have hmu1_le : pc.mu1.toReal ≤ 0 := by simpa using (fle_iff hmu1_d hf0_d).mp hmu1_b
        set t0f := fsub c0f (fmul c2f (fmul sMid sMid))
        have ht0_d : 0 < t0f.den := fsub_den_pos hc0_d (fmul_den_pos hc2_d (fmul_den_pos hsm_d hsm_d))
        set t1f := fadd c1f (fmul f2 (fmul c2f sMid))
        have ht1_d : 0 < t1f.den := fadd_den_pos hc1_d (fmul_den_pos hf2_d (fmul_den_pos hc2_d hsm_d))
        set ubf := fmax (fadd t0f (fmul t1f sa)) (fadd t0f (fmul t1f sb))
        have hub_d : 0 < ubf.den :=
          fmax_den_pos (fadd_den_pos ht0_d (fmul_den_pos ht1_d hsa_d))
            (fadd_den_pos ht0_d (fmul_den_pos ht1_d hsb_d))
        have hx_ub : x ≤ ubf.toReal := by
          have htan_quad :
              4 * pc.gCap.toReal + ((2 * pc.mu0.toReal - 3) / 3) * s +
                  (pc.mu1.toReal / 3) * s ^ 2 ≤
                t0f.toReal + t1f.toReal * s := by
            have ht0_eq : t0f.toReal = 4 * pc.gCap.toReal - (pc.mu1.toReal / 3) * sMid.toReal ^ 2 := by
              dsimp only [t0f]
              rw [toReal_fsub hc0_d (fmul_den_pos hc2_d (fmul_den_pos hsm_d hsm_d))]
              dsimp only [c0f, c2f]
              simp only [toReal_fmul, toReal_f4, toReal_f1_3]; ring
            have ht1_eq :
                t1f.toReal = (2 * pc.mu0.toReal - 3) / 3 + 2 * (pc.mu1.toReal / 3) * sMid.toReal := by
              dsimp only [t1f]
              rw [toReal_fadd hc1_d (fmul_den_pos hf2_d (fmul_den_pos hc2_d hsm_d))]
              dsimp only [c1f, c2f]
              simp only [toReal_fmul]
              rw [toReal_fsub (fmul_den_pos hf2_d hmu0_d) hf3_d]
              simp only [toReal_fmul, toReal_f2, toReal_f3, toReal_f1_3]; ring
            have hdiff :
                (t0f.toReal + t1f.toReal * s) -
                  (4 * pc.gCap.toReal + ((2 * pc.mu0.toReal - 3) / 3) * s +
                    (pc.mu1.toReal / 3) * s ^ 2) =
                  (-(pc.mu1.toReal / 3)) * (s - sMid.toReal) ^ 2 := by
              rw [ht0_eq, ht1_eq]; ring
            have hnn : 0 ≤ (-(pc.mu1.toReal / 3)) * (s - sMid.toReal) ^ 2 :=
              mul_nonneg (by linarith only [hmu1_le]) (sq_nonneg _)
            linarith only [hdiff, hnn]
          have hub_eq :
              ubf.toReal =
                max (t0f.toReal + t1f.toReal * sa.toReal) (t0f.toReal + t1f.toReal * sb.toReal) := by
            dsimp only [ubf]
            rw [toReal_fmax (fadd_den_pos ht0_d (fmul_den_pos ht1_d hsa_d))
              (fadd_den_pos ht0_d (fmul_den_pos ht1_d hsb_d)),
              toReal_fadd ht0_d (fmul_den_pos ht1_d hsa_d),
              toReal_fadd ht0_d (fmul_den_pos ht1_d hsb_d), toReal_fmul, toReal_fmul]
          rw [hub_eq]
          exact le_trans hx_quad (le_trans htan_quad (harm_affine_bounds has hsb).2)
        exact applyHarmonicPrevCapsHi_sound M hn hS JLim seq hf3 hf4 sa sb sMid
          hsa_d hsb_d hsm_d has hsb rest (fmin xHi ubf) hrest (fmin_den_pos hxHi_d hub_d)
          (by rw [toReal_fmin hxHi_d hub_d]; exact le_min hxHi_le hx_ub)
      · have hmu1_pos : 0 ≤ pc.mu1.toReal := by
          have hnot : ¬ pc.mu1.toReal ≤ 0 := fun h =>
            hmu1_b ((fle_iff hmu1_d hf0_d).mpr (by simpa using h))
          linarith only [hnot]
        set vAf := fadd (fadd c0f (fmul c1f sa)) (fmul c2f (fmul sa sa))
        have hvA_d : 0 < vAf.den :=
          fadd_den_pos (fadd_den_pos hc0_d (fmul_den_pos hc1_d hsa_d))
            (fmul_den_pos hc2_d (fmul_den_pos hsa_d hsa_d))
        set vBf := fadd (fadd c0f (fmul c1f sb)) (fmul c2f (fmul sb sb))
        have hvB_d : 0 < vBf.den :=
          fadd_den_pos (fadd_den_pos hc0_d (fmul_den_pos hc1_d hsb_d))
            (fmul_den_pos hc2_d (fmul_den_pos hsb_d hsb_d))
        set ubf := fmax vAf vBf
        have hub_d : 0 < ubf.den := fmax_den_pos hvA_d hvB_d
        have hx_ub : x ≤ ubf.toReal := by
          have hvA_eq :
              vAf.toReal =
                4 * pc.gCap.toReal + ((2 * pc.mu0.toReal - 3) / 3) * sa.toReal +
                  (pc.mu1.toReal / 3) * sa.toReal ^ 2 := by
            dsimp only [vAf]
            rw [toReal_fadd (fadd_den_pos hc0_d (fmul_den_pos hc1_d hsa_d))
              (fmul_den_pos hc2_d (fmul_den_pos hsa_d hsa_d)),
              toReal_fadd hc0_d (fmul_den_pos hc1_d hsa_d)]
            dsimp only [c0f, c1f, c2f]
            simp only [toReal_fmul]
            rw [toReal_fsub (fmul_den_pos hf2_d hmu0_d) hf3_d]
            simp only [toReal_fmul, toReal_f2, toReal_f3, toReal_f4, toReal_f1_3]; ring
          have hvB_eq :
              vBf.toReal =
                4 * pc.gCap.toReal + ((2 * pc.mu0.toReal - 3) / 3) * sb.toReal +
                  (pc.mu1.toReal / 3) * sb.toReal ^ 2 := by
            dsimp only [vBf]
            rw [toReal_fadd (fadd_den_pos hc0_d (fmul_den_pos hc1_d hsb_d))
              (fmul_den_pos hc2_d (fmul_den_pos hsb_d hsb_d)),
              toReal_fadd hc0_d (fmul_den_pos hc1_d hsb_d)]
            dsimp only [c0f, c1f, c2f]
            simp only [toReal_fmul]
            rw [toReal_fsub (fmul_den_pos hf2_d hmu0_d) hf3_d]
            simp only [toReal_fmul, toReal_f2, toReal_f3, toReal_f4, toReal_f1_3]; ring
          dsimp only [ubf]
          rw [toReal_fmax hvA_d hvB_d]
          exact le_trans hx_quad
            (harm_convex_quad_le_of_endpoints has hsb (by linarith only [hmu1_pos])
              (by rw [← hvA_eq]; exact le_max_left _ _)
              (by rw [← hvB_eq]; exact le_max_right _ _))
        exact applyHarmonicPrevCapsHi_sound M hn hS JLim seq hf3 hf4 sa sb sMid
          hsa_d hsb_d hsm_d has hsb rest (fmin xHi ubf) hrest (fmin_den_pos hxHi_d hub_d)
          (by rw [toReal_fmin hxHi_d hub_d]; exact le_min hxHi_le hx_ub)

private theorem checkHarmonicXBoxChain_sound {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S)
    {sa sb sigLo sigHi : Frac} {hbp : HarmonicBandSpec} {tStar mu0 mu1 : Frac}
    (hBand : HarmonicBandValid hbp n) (hnS : (n : ℝ) < S)
    (htStar_le : (S - (n : ℝ)) / S ≤ tStar.toReal)
    (hbp_chk : checkHarmonicBandSpec hbp = true)
    (htStar_d : 0 < tStar.den) (htStar_num : 0 < tStar.num) (htStar_half : tStar.toReal ≤ 1 / 2)
    (hsa_d : 0 < sa.den) (hsb_d : 0 < sb.den)
    (hsigLo_d : 0 < sigLo.den) (hsigHi_d : 0 < sigHi.den)
    (hmu0_d : 0 < mu0.den) (hmu1_d : 0 < mu1.den)
    (hsa0 : 0 ≤ sa.toReal)
    (has : sa.toReal ≤ J.f3 ^ 2 / S ^ 3) (hsb : J.f3 ^ 2 / S ^ 3 ≤ sb.toReal)
    (hsigLo0 : 0 ≤ sigLo.toReal)
    (hsigLo_le : sigLo.toReal ≤ J.sigmaNorm) (hsigHi_ge : J.sigmaNorm ≤ sigHi.toReal)
    (hGrad : ∀ k : Fin n, quarticGrad S mu0.toReal mu1.toReal J k = 0)
    (hLap : quarticLaplacian S mu0.toReal mu1.toReal J ≤ 0) :
    ∀ (boxes : List XBoxCert) (curX xHi : Frac),
      0 < curX.den → 0 < xHi.den →
      curX.toReal ≤ J.fDev / S ^ 2 →
      J.fDev / S ^ 2 ≤ xHi.toReal →
      checkHarmonicXBoxChain sa sb sigLo sigHi hbp tStar mu0 mu1 curX xHi boxes = true →
      False
  | [], _, _, _, _, _, _, hchk => by simp [checkHarmonicXBoxChain] at hchk
  | [b], curX, xHi, hcur_d, hxHi_d, hcur_le, hxHi_le, hchk => by
      unfold checkHarmonicXBoxChain at hchk
      simp only [Bool.and_eq_true, and_assoc] at hchk
      rcases hchk with ⟨hxa_cur, hxHi_xb, hb_chk⟩
      have hb_save := hb_chk
      unfold checkHarmonicXBox at hb_chk
      simp only [Bool.and_eq_true, posDen_iff, and_assoc] at hb_chk
      have hxa_d : 0 < b.xa.den := hb_chk.1
      have hxb_d : 0 < b.xb.den := hb_chk.2.1
      have hax : b.xa.toReal ≤ J.fDev / S ^ 2 :=
        le_trans ((fle_iff hxa_d hcur_d).mp hxa_cur) hcur_le
      have hxb : J.fDev / S ^ 2 ≤ b.xb.toReal :=
        le_trans hxHi_le ((fle_iff hxHi_d hxb_d).mp hxHi_xb)
      exact checkHarmonicXBox_sound J hBand hnS htStar_le hbp_chk htStar_d htStar_num htStar_half
        hsa_d hsb_d hsigLo_d hsigHi_d hmu0_d hmu1_d hsa0 has hsb
        hsigLo0 hsigLo_le hsigHi_ge hax hxb hGrad hLap hb_save
  | b :: b2 :: rest, curX, xHi, hcur_d, hxHi_d, hcur_le, hxHi_le, hchk => by
      simp only [checkHarmonicXBoxChain, Bool.and_eq_true, and_assoc] at hchk
      rcases hchk with ⟨hxa_cur, hb_chk, hrest_chk⟩
      have hb_save := hb_chk
      unfold checkHarmonicXBox at hb_chk
      simp only [Bool.and_eq_true, posDen_iff, and_assoc] at hb_chk
      have hxa_d : 0 < b.xa.den := hb_chk.1
      have hxb_d : 0 < b.xb.den := hb_chk.2.1
      by_cases hle_b : J.fDev / S ^ 2 ≤ b.xb.toReal
      · have hax : b.xa.toReal ≤ J.fDev / S ^ 2 :=
          le_trans ((fle_iff hxa_d hcur_d).mp hxa_cur) hcur_le
        exact checkHarmonicXBox_sound J hBand hnS htStar_le hbp_chk htStar_d htStar_num htStar_half
          hsa_d hsb_d hsigLo_d hsigHi_d hmu0_d hmu1_d hsa0 has hsb
          hsigLo0 hsigLo_le hsigHi_ge hax hle_b hGrad hLap hb_save
      · push Not at hle_b
        exact checkHarmonicXBoxChain_sound J hBand hnS htStar_le hbp_chk htStar_d htStar_num htStar_half
          hsa_d hsb_d hsigLo_d hsigHi_d hmu0_d hmu1_d hsa0 has hsb
          hsigLo0 hsigLo_le hsigHi_ge hGrad hLap (b2 :: rest) b.xb xHi
          hxb_d hxHi_d (le_of_lt hle_b) hxHi_le hrest_chk

private theorem checkHarmonicSStrip_sound {n : ℕ} {S : ℝ}
    (M : CompleteCSCMinimalHypersurfaceModel n S)
    (JLim : CSCMinimalHypersurfaceJet n S) (seq : ℕ → M.Point)
    (hf3 : Filter.Tendsto (fun m => (M.jet (seq m)).f3) Filter.atTop (𝓝 JLim.f3))
    (hf4 : Filter.Tendsto (fun m => (M.jet (seq m)).f4) Filter.atTop (𝓝 JLim.f4))
    {hbp : HarmonicBandSpec} {tStar mu0 mu1 : Frac} {prevCaps : List PrevCap}
    {gTarget : Option Frac} {st : SStripCert}
    (hBand : HarmonicBandValid hbp n) (hnS : (n : ℝ) < S)
    (htStar_le : (S - (n : ℝ)) / S ≤ tStar.toReal)
    (hbp_chk : checkHarmonicBandSpec hbp = true)
    (htStar_d : 0 < tStar.den) (htStar_num : 0 < tStar.num) (htStar_half : tStar.toReal ≤ 1 / 2)
    (hmu0_d : 0 < mu0.den) (hmu1_d : 0 < mu1.den)
    (hPrev : HarmonicPrevCapsHold M prevCaps)
    (hgT_prop :
      match gTarget with
      | none => True
      | some gT =>
          0 < gT.den ∧
            gT.toReal ≤ gVal mu0.toReal mu1.toReal (JLim.fDev / S ^ 2) (JLim.f3 ^ 2 / S ^ 3))
    (has : st.sa.toReal ≤ JLim.f3 ^ 2 / S ^ 3)
    (hsb : JLim.f3 ^ 2 / S ^ 3 ≤ st.sb.toReal)
    (hGrad : ∀ k : Fin n, quarticGrad S mu0.toReal mu1.toReal JLim k = 0)
    (hLap : quarticLaplacian S mu0.toReal mu1.toReal JLim ≤ 0)
    (hchk : checkHarmonicSStrip hbp tStar mu0 mu1 prevCaps gTarget st = true) :
    False := by
  unfold checkHarmonicSStrip at hchk
  simp only [Bool.and_eq_true, posDen_iff, and_assoc] at hchk
  rcases hchk with ⟨hsa_d, hsb_d, hsigLo_d, hsigHi_d, hsa0_b, hsab_b, hsb1_b,
    hsigLo0_b, hsigLoHi_b, hsigLo_sq_b, hsigHi_sq_b, hboxes_chk⟩
  have _ := hsab_b; have _ := hsb1_b
  have hf0_d : (0 : ℤ) < f0.den := by decide
  have hf1_d : (0 : ℤ) < f1.den := by decide
  have hf2_d : (0 : ℤ) < f2.den := by decide
  have hf2_n : (0 : ℤ) < f2.num := by decide
  have hf3_d : (0 : ℤ) < f3.den := by decide
  have hf4_d : (0 : ℤ) < f4.den := by decide
  have hf13_d : (0 : ℤ) < f1_3.den := by decide
  have hsa0 : 0 ≤ st.sa.toReal := by simpa using (fle_iff hf0_d hsa_d).mp hsa0_b
  have hsigLo0 : 0 ≤ st.sigLo.toReal := by simpa using (fle_iff hf0_d hsigLo_d).mp hsigLo0_b
  have hsigHi0 : 0 ≤ st.sigHi.toReal :=
    le_trans hsigLo0 ((fle_iff hsigLo_d hsigHi_d).mp hsigLoHi_b)
  have hbp_save := hbp_chk
  unfold checkHarmonicBandSpec checkBandSpec at hbp_chk
  simp only [Bool.and_eq_true, posDen_iff, and_assoc] at hbp_chk
  rcases hbp_chk with ⟨hsigA_d, _, hinvL_d, _⟩
  rcases hBand.1 with ⟨hn4, _, hsigA_le, _, _, hinvL_le, _⟩
  have hn_pos : 0 < n := by omega
  have hS : 0 < S := lt_trans (by exact_mod_cast hn_pos) hnS
  have hS0 : S ≠ 0 := ne_of_gt hS
  have hS3 : 0 < S ^ 3 := pow_pos hS 3
  rcases harm_jet_norm_helpers JLim hn4 hS with ⟨⟨hσ_nn, hσ_sq⟩, _, _, _⟩
  have hsigLo_le : st.sigLo.toReal ≤ JLim.sigmaNorm := by
    have hsq_le : st.sigLo.toReal ^ 2 ≤ JLim.sigmaNorm ^ 2 := by
      have hr := (fle_iff (fmul_den_pos hsigLo_d hsigLo_d) hsa_d).mp hsigLo_sq_b
      rw [toReal_fmul, ← sq] at hr; rw [hσ_sq]; exact le_trans hr has
    by_contra hgt; push Not at hgt
    have hp := mul_lt_mul' (le_of_lt hgt) hgt hσ_nn (lt_of_le_of_lt hσ_nn hgt)
    linarith [show JLim.sigmaNorm * JLim.sigmaNorm = JLim.sigmaNorm ^ 2 by ring,
      show st.sigLo.toReal * st.sigLo.toReal = st.sigLo.toReal ^ 2 by ring, hsq_le, hp]
  have hsigHi_ge : JLim.sigmaNorm ≤ st.sigHi.toReal := by
    have hsq_le : JLim.sigmaNorm ^ 2 ≤ st.sigHi.toReal ^ 2 := by
      have hr := (fle_iff hsb_d (fmul_den_pos hsigHi_d hsigHi_d)).mp hsigHi_sq_b
      rw [toReal_fmul, ← sq] at hr; rw [hσ_sq]; exact le_trans hsb hr
    by_contra hgt; push Not at hgt
    have hp := mul_lt_mul' (le_of_lt hgt) hgt hsigHi0 (lt_of_le_of_lt hsigHi0 hgt)
    linarith [show st.sigHi.toReal * st.sigHi.toReal = st.sigHi.toReal ^ 2 by ring,
      show JLim.sigmaNorm * JLim.sigmaNorm = JLim.sigmaNorm ^ 2 by ring, hsq_le, hp]
  set jacBasef := fsub (fsub f1 (fmul f2 hbp.base.sigA)) (fmul (fadd f1 hbp.base.invN2Lo) st.sa)
  have hjac_d : 0 < jacBasef.den :=
    fsub_den_pos (fsub_den_pos hf1_d (fmul_den_pos hf2_d hsigA_d))
      (fmul_den_pos (fadd_den_pos hf1_d hinvL_d) hsa_d)
  set xHi0f := fdiv jacBasef f2
  have hxHi0_d : 0 < xHi0f.den := fdiv_den_pos hjac_d hf2_n
  set sMidf := fdiv (fadd st.sa st.sb) f2
  have hsMid_d : 0 < sMidf.den := fdiv_den_pos (fadd_den_pos hsa_d hsb_d) hf2_n
  have hxHi0_le : JLim.fDev / S ^ 2 ≤ xHi0f.toReal := by
    have hjt := JLim.jacobi_four_block_trace_bound hn4 hS
    have hn4_r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
    have hn2_pos : (0 : ℝ) < (n : ℝ) - 2 := by linarith only [hn4_r]
    have hnorm :
        2 * (JLim.fDev / S ^ 2) + (1 + 1 / ((n : ℝ) - 2)) * (JLim.f3 ^ 2 / S ^ 3) ≤
          1 - 2 / (n : ℝ) := by
      have hm := div_le_div_of_nonneg_right hjt (le_of_lt hS3)
      have hl : (2 * S * JLim.fDev + (((n : ℝ) - 1) / ((n : ℝ) - 2)) * JLim.f3 ^ 2) / S ^ 3 =
          2 * (JLim.fDev / S ^ 2) + (1 + 1 / ((n : ℝ) - 2)) * (JLim.f3 ^ 2 / S ^ 3) := by
        field_simp [hS0, ne_of_gt hn2_pos]; ring
      have hr : ((1 - 2 / (n : ℝ)) * S ^ 3) / S ^ 3 = 1 - 2 / (n : ℝ) := by field_simp [hS0]
      rwa [hl, hr] at hm
    have hxHi0_eq :
        xHi0f.toReal =
          ((1 - 2 * hbp.base.sigA.toReal) - (1 + hbp.base.invN2Lo.toReal) * st.sa.toReal) / 2 := by
      dsimp only [xHi0f, jacBasef]
      rw [toReal_fdiv hjac_d hf2_d hf2_n,
        toReal_fsub (fsub_den_pos hf1_d (fmul_den_pos hf2_d hsigA_d))
          (fmul_den_pos (fadd_den_pos hf1_d hinvL_d) hsa_d),
        toReal_fsub hf1_d (fmul_den_pos hf2_d hsigA_d),
        toReal_fmul, toReal_fmul, toReal_fadd hf1_d hinvL_d, toReal_f1, toReal_f2]
    rw [hxHi0_eq]
    have h1 : 2 * hbp.base.sigA.toReal ≤ 2 / (n : ℝ) := by
      rw [show (2 : ℝ) / (n : ℝ) = 2 * (1 / (n : ℝ)) by ring]
      exact mul_le_mul_of_nonneg_left hsigA_le (by norm_num)
    have h2 :
        (1 + hbp.base.invN2Lo.toReal) * st.sa.toReal ≤
          (1 + 1 / ((n : ℝ) - 2)) * (JLim.f3 ^ 2 / S ^ 3) :=
      mul_le_mul (by linarith only [hinvL_le]) has hsa0 (by positivity)
    linarith only [hnorm, h1, h2]
  rcases applyHarmonicPrevCapsHi_sound M hn_pos hS JLim seq hf3 hf4 st.sa st.sb sMidf
    hsa_d hsb_d hsMid_d has hsb prevCaps xHi0f hPrev hxHi0_d hxHi0_le with ⟨hxHi_d, hxHi_le⟩
  have hx_nn : 0 ≤ JLim.fDev / S ^ 2 := div_nonneg JLim.fDev_nonneg (sq_nonneg S)
  have hxLo_prop :
      0 < (harmonicXStripBounds st.sa st.sb hbp prevCaps mu0 mu1 gTarget).1.den ∧
        (harmonicXStripBounds st.sa st.sb hbp prevCaps mu0 mu1 gTarget).1.toReal ≤
          JLim.fDev / S ^ 2 := by
    unfold harmonicXStripBounds
    cases gTarget with
    | none =>
        refine ⟨hf0_d, ?_⟩; simpa using hx_nn
    | some gT =>
        rcases hgT_prop with ⟨hgT_d, hgT_le⟩
        set c0f := fmul f4 gT
        have hc0_d : 0 < c0f.den := fmul_den_pos hf4_d hgT_d
        set c1f := fmul (fsub (fmul f2 mu0) f3) f1_3
        have hc1_d : 0 < c1f.den :=
          fmul_den_pos (fsub_den_pos (fmul_den_pos hf2_d hmu0_d) hf3_d) hf13_d
        set c2f := fmul mu1 f1_3
        have hc2_d : 0 < c2f.den := fmul_den_pos hmu1_d hf13_d
        have hx_quad :
            4 * gT.toReal + ((2 * mu0.toReal - 3) / 3) * (JLim.f3 ^ 2 / S ^ 3) +
                (mu1.toReal / 3) * (JLim.f3 ^ 2 / S ^ 3) ^ 2 ≤
              JLim.fDev / S ^ 2 := by
          unfold gVal at hgT_le; linarith
        dsimp only
        split_ifs with hmu1_b
        · have hmu1_le : mu1.toReal ≤ 0 := by simpa using (fle_iff hmu1_d hf0_d).mp hmu1_b
          set vAf := fadd (fadd c0f (fmul c1f st.sa)) (fmul c2f (fmul st.sa st.sa))
          have hvA_d : 0 < vAf.den :=
            fadd_den_pos (fadd_den_pos hc0_d (fmul_den_pos hc1_d hsa_d))
              (fmul_den_pos hc2_d (fmul_den_pos hsa_d hsa_d))
          set vBf := fadd (fadd c0f (fmul c1f st.sb)) (fmul c2f (fmul st.sb st.sb))
          have hvB_d : 0 < vBf.den :=
            fadd_den_pos (fadd_den_pos hc0_d (fmul_den_pos hc1_d hsb_d))
              (fmul_den_pos hc2_d (fmul_den_pos hsb_d hsb_d))
          refine ⟨fmax_den_pos hf0_d (fmin_den_pos hvA_d hvB_d), ?_⟩
          rw [toReal_fmax hf0_d (fmin_den_pos hvA_d hvB_d), toReal_f0, toReal_fmin hvA_d hvB_d]
          refine max_le hx_nn ?_
          have hvA_eq :
              vAf.toReal =
                4 * gT.toReal + ((2 * mu0.toReal - 3) / 3) * st.sa.toReal +
                  (mu1.toReal / 3) * st.sa.toReal ^ 2 := by
            dsimp only [vAf]
            rw [toReal_fadd (fadd_den_pos hc0_d (fmul_den_pos hc1_d hsa_d))
              (fmul_den_pos hc2_d (fmul_den_pos hsa_d hsa_d)),
              toReal_fadd hc0_d (fmul_den_pos hc1_d hsa_d)]
            dsimp only [c0f, c1f, c2f]; simp only [toReal_fmul]
            rw [toReal_fsub (fmul_den_pos hf2_d hmu0_d) hf3_d]
            simp only [toReal_fmul, toReal_f2, toReal_f3, toReal_f4, toReal_f1_3]; ring
          have hvB_eq :
              vBf.toReal =
                4 * gT.toReal + ((2 * mu0.toReal - 3) / 3) * st.sb.toReal +
                  (mu1.toReal / 3) * st.sb.toReal ^ 2 := by
            dsimp only [vBf]
            rw [toReal_fadd (fadd_den_pos hc0_d (fmul_den_pos hc1_d hsb_d))
              (fmul_den_pos hc2_d (fmul_den_pos hsb_d hsb_d)),
              toReal_fadd hc0_d (fmul_den_pos hc1_d hsb_d)]
            dsimp only [c0f, c1f, c2f]; simp only [toReal_fmul]
            rw [toReal_fsub (fmul_den_pos hf2_d hmu0_d) hf3_d]
            simp only [toReal_fmul, toReal_f2, toReal_f3, toReal_f4, toReal_f1_3]; ring
          rw [hvA_eq, hvB_eq]
          exact le_trans (harm_concave_quad_ge_min_endpoints has hsb (by linarith only [hmu1_le])) hx_quad
        · have hmu1_pos : 0 ≤ mu1.toReal := by
            have hnot : ¬ mu1.toReal ≤ 0 := fun h =>
              hmu1_b ((fle_iff hmu1_d hf0_d).mpr (by simpa using h))
            linarith only [hnot]
          set t0f := fsub c0f (fmul c2f (fmul sMidf sMidf))
          have ht0_d : 0 < t0f.den :=
            fsub_den_pos hc0_d (fmul_den_pos hc2_d (fmul_den_pos hsMid_d hsMid_d))
          set t1f := fadd c1f (fmul f2 (fmul c2f sMidf))
          have ht1_d : 0 < t1f.den :=
            fadd_den_pos hc1_d (fmul_den_pos hf2_d (fmul_den_pos hc2_d hsMid_d))
          set lbf := fmin (fadd t0f (fmul t1f st.sa)) (fadd t0f (fmul t1f st.sb))
          have hlb_d : 0 < lbf.den :=
            fmin_den_pos (fadd_den_pos ht0_d (fmul_den_pos ht1_d hsa_d))
              (fadd_den_pos ht0_d (fmul_den_pos ht1_d hsb_d))
          refine ⟨fmax_den_pos hf0_d hlb_d, ?_⟩
          rw [toReal_fmax hf0_d hlb_d, toReal_f0]
          refine max_le hx_nn ?_
          have ht0_eq : t0f.toReal = 4 * gT.toReal - (mu1.toReal / 3) * sMidf.toReal ^ 2 := by
            dsimp only [t0f]
            rw [toReal_fsub hc0_d (fmul_den_pos hc2_d (fmul_den_pos hsMid_d hsMid_d))]
            dsimp only [c0f, c2f]
            simp only [toReal_fmul, toReal_f4, toReal_f1_3]; ring
          have ht1_eq : t1f.toReal = (2 * mu0.toReal - 3) / 3 + 2 * (mu1.toReal / 3) * sMidf.toReal := by
            dsimp only [t1f]
            rw [toReal_fadd hc1_d (fmul_den_pos hf2_d (fmul_den_pos hc2_d hsMid_d))]
            dsimp only [c1f, c2f]
            simp only [toReal_fmul]
            rw [toReal_fsub (fmul_den_pos hf2_d hmu0_d) hf3_d]
            simp only [toReal_fmul, toReal_f2, toReal_f3, toReal_f1_3]; ring
          have htan_lb :
              t0f.toReal + t1f.toReal * (JLim.f3 ^ 2 / S ^ 3) ≤
                4 * gT.toReal + ((2 * mu0.toReal - 3) / 3) * (JLim.f3 ^ 2 / S ^ 3) +
                  (mu1.toReal / 3) * (JLim.f3 ^ 2 / S ^ 3) ^ 2 := by
            have hdiff :
                (4 * gT.toReal + ((2 * mu0.toReal - 3) / 3) * (JLim.f3 ^ 2 / S ^ 3) +
                  (mu1.toReal / 3) * (JLim.f3 ^ 2 / S ^ 3) ^ 2) -
                (t0f.toReal + t1f.toReal * (JLim.f3 ^ 2 / S ^ 3)) =
                (mu1.toReal / 3) * (JLim.f3 ^ 2 / S ^ 3 - sMidf.toReal) ^ 2 := by
              rw [ht0_eq, ht1_eq]; ring
            have hnn : 0 ≤ (mu1.toReal / 3) * (JLim.f3 ^ 2 / S ^ 3 - sMidf.toReal) ^ 2 :=
              mul_nonneg (by linarith only [hmu1_pos]) (sq_nonneg _)
            linarith only [hdiff, hnn]
          have hlb_eq :
              lbf.toReal =
                min (t0f.toReal + t1f.toReal * st.sa.toReal) (t0f.toReal + t1f.toReal * st.sb.toReal) := by
            dsimp only [lbf]
            rw [toReal_fmin (fadd_den_pos ht0_d (fmul_den_pos ht1_d hsa_d))
              (fadd_den_pos ht0_d (fmul_den_pos ht1_d hsb_d)),
              toReal_fadd ht0_d (fmul_den_pos ht1_d hsa_d),
              toReal_fadd ht0_d (fmul_den_pos ht1_d hsb_d), toReal_fmul, toReal_fmul]
          rw [hlb_eq]
          exact le_trans (harm_affine_bounds has hsb).1 (le_trans htan_lb hx_quad)
  rcases hxLo_prop with ⟨hxLo_d, hxLo_le⟩
  have hxHi_eq :
      (harmonicXStripBounds st.sa st.sb hbp prevCaps mu0 mu1 gTarget).2 =
        applyHarmonicPrevCapsHi st.sa st.sb sMidf prevCaps xHi0f := rfl
  rw [← hxHi_eq] at hxHi_d hxHi_le
  cases hxb : st.xBoxes with
  | nil =>
      rw [hxb] at hboxes_chk
      have hlt_x := (flt_iff hxHi_d hxLo_d).mp hboxes_chk
      linarith only [hxLo_le, hxHi_le, hlt_x]
  | cons b rest =>
      rw [hxb] at hboxes_chk
      exact checkHarmonicXBoxChain_sound JLim hBand hnS htStar_le hbp_save htStar_d htStar_num
        htStar_half hsa_d hsb_d hsigLo_d hsigHi_d hmu0_d hmu1_d hsa0 has hsb
        hsigLo0 hsigLo_le hsigHi_ge hGrad hLap (b :: rest)
        (harmonicXStripBounds st.sa st.sb hbp prevCaps mu0 mu1 gTarget).1
        (harmonicXStripBounds st.sa st.sb hbp prevCaps mu0 mu1 gTarget).2
        hxLo_d hxHi_d hxLo_le hxHi_le hboxes_chk

private theorem checkHarmonicSStripChain_sound {n : ℕ} {S : ℝ}
    (M : CompleteCSCMinimalHypersurfaceModel n S)
    (JLim : CSCMinimalHypersurfaceJet n S) (seq : ℕ → M.Point)
    (hf3 : Filter.Tendsto (fun m => (M.jet (seq m)).f3) Filter.atTop (𝓝 JLim.f3))
    (hf4 : Filter.Tendsto (fun m => (M.jet (seq m)).f4) Filter.atTop (𝓝 JLim.f4))
    {hbp : HarmonicBandSpec} {tStar mu0 mu1 : Frac} {prevCaps : List PrevCap}
    {gTarget : Option Frac}
    (hBand : HarmonicBandValid hbp n) (hnS : (n : ℝ) < S)
    (htStar_le : (S - (n : ℝ)) / S ≤ tStar.toReal)
    (hbp_chk : checkHarmonicBandSpec hbp = true)
    (htStar_d : 0 < tStar.den) (htStar_num : 0 < tStar.num) (htStar_half : tStar.toReal ≤ 1 / 2)
    (hmu0_d : 0 < mu0.den) (hmu1_d : 0 < mu1.den)
    (hPrev : HarmonicPrevCapsHold M prevCaps)
    (hgT_prop :
      match gTarget with
      | none => True
      | some gT =>
          0 < gT.den ∧
            gT.toReal ≤ gVal mu0.toReal mu1.toReal (JLim.fDev / S ^ 2) (JLim.f3 ^ 2 / S ^ 3))
    (hGrad : ∀ k : Fin n, quarticGrad S mu0.toReal mu1.toReal JLim k = 0)
    (hLap : quarticLaplacian S mu0.toReal mu1.toReal JLim ≤ 0) :
    ∀ (strips : List SStripCert) (curS : Frac),
      0 < curS.den →
      curS.toReal ≤ JLim.f3 ^ 2 / S ^ 3 →
      JLim.f3 ^ 2 / S ^ 3 ≤ 1 →
      checkHarmonicSStripChain hbp tStar mu0 mu1 prevCaps gTarget curS strips = true →
      False
  | [], _, _, _, _, hchk => by simp [checkHarmonicSStripChain] at hchk
  | [st], curS, hcur_d, hcur_le, hs_le1, hchk => by
      unfold checkHarmonicSStripChain at hchk
      simp only [Bool.and_eq_true, and_assoc] at hchk
      rcases hchk with ⟨hsa_eq, hsb_eq, hst_chk⟩
      have hst_save := hst_chk
      unfold checkHarmonicSStrip at hst_chk
      simp only [Bool.and_eq_true, posDen_iff, and_assoc] at hst_chk
      have hsa_d : 0 < st.sa.den := hst_chk.1
      have hsb_d : 0 < st.sb.den := hst_chk.2.1
      have hf1_d : (0 : ℤ) < f1.den := by decide
      have has : st.sa.toReal ≤ JLim.f3 ^ 2 / S ^ 3 := by
        rw [feq_imp hsa_d hcur_d hsa_eq]; exact hcur_le
      have hsb : JLim.f3 ^ 2 / S ^ 3 ≤ st.sb.toReal := by
        rw [feq_imp hsb_d hf1_d hsb_eq, toReal_f1]; exact hs_le1
      exact checkHarmonicSStrip_sound M JLim seq hf3 hf4 hBand hnS htStar_le hbp_chk
        htStar_d htStar_num htStar_half hmu0_d hmu1_d hPrev hgT_prop has hsb hGrad hLap hst_save
  | st :: st2 :: rest, curS, hcur_d, hcur_le, hs_le1, hchk => by
      simp only [checkHarmonicSStripChain, Bool.and_eq_true, and_assoc] at hchk
      rcases hchk with ⟨hsa_eq, hst_chk, hrest_chk⟩
      have hst_save := hst_chk
      unfold checkHarmonicSStrip at hst_chk
      simp only [Bool.and_eq_true, posDen_iff, and_assoc] at hst_chk
      have hsa_d : 0 < st.sa.den := hst_chk.1
      have hsb_d : 0 < st.sb.den := hst_chk.2.1
      by_cases hle_st : JLim.f3 ^ 2 / S ^ 3 ≤ st.sb.toReal
      · have has : st.sa.toReal ≤ JLim.f3 ^ 2 / S ^ 3 := by
          rw [feq_imp hsa_d hcur_d hsa_eq]; exact hcur_le
        exact checkHarmonicSStrip_sound M JLim seq hf3 hf4 hBand hnS htStar_le hbp_chk
          htStar_d htStar_num htStar_half hmu0_d hmu1_d hPrev hgT_prop has hle_st hGrad hLap hst_save
      · push Not at hle_st
        exact checkHarmonicSStripChain_sound M JLim seq hf3 hf4 hBand hnS htStar_le hbp_chk
          htStar_d htStar_num htStar_half hmu0_d hmu1_d hPrev hgT_prop hGrad hLap
          (st2 :: rest) st.sb hsb_d (le_of_lt hle_st) hs_le1 hrest_chk

private theorem checkHarmonicCascadeAux_sound {n : ℕ} {S : ℝ}
    (M : CompleteCSCMinimalHypersurfaceModel n S)
    {hbp : HarmonicBandSpec} {tStar : Frac}
    (hBand : HarmonicBandValid hbp n) (hnS : (n : ℝ) < S)
    (htStar_le : (S - (n : ℝ)) / S ≤ tStar.toReal)
    (hbp_chk : checkHarmonicBandSpec hbp = true)
    (htStar_d : 0 < tStar.den) (htStar_num : 0 < tStar.num) (htStar_half : tStar.toReal ≤ 1 / 2) :
    ∀ (steps : List StepCert) (prevCaps : List PrevCap),
      HarmonicPrevCapsHold M prevCaps →
      checkHarmonicCascadeAux hbp tStar prevCaps steps = true →
      False
  | [], _, _, hchk => by simp [checkHarmonicCascadeAux] at hchk
  | [step], prevCaps, hPrev, hchk => by
      unfold checkHarmonicCascadeAux at hchk
      simp only [Bool.and_eq_true, posDen_iff, and_assoc] at hchk
      rcases hchk with ⟨hmu0_d, hmu1_d, _, hstrips_chk⟩
      have hf0_d : (0 : ℤ) < f0.den := by decide
      have hn_pos : 0 < n := by linarith [hBand.1.1]
      have hS : 0 < S := lt_trans (by exact_mod_cast hn_pos) hnS
      rcases M.omori_yau_quartic_limit step.mu0.toReal step.mu1.toReal with
        ⟨JLim, seq, hf3, hf4, _, hGrad, hLap⟩
      have hs0 : f0.toReal ≤ JLim.f3 ^ 2 / S ^ 3 := by
        rw [toReal_f0]; exact div_nonneg (sq_nonneg _) (pow_nonneg (le_of_lt hS) 3)
      have hs1 : JLim.f3 ^ 2 / S ^ 3 ≤ 1 :=
        (div_le_one (pow_pos hS 3)).mpr (JLim.f3_sq_le_cube hn_pos hS)
      exact checkHarmonicSStripChain_sound M JLim seq hf3 hf4 hBand hnS htStar_le hbp_chk
        htStar_d htStar_num htStar_half hmu0_d hmu1_d hPrev trivial hGrad hLap
        step.strips f0 hf0_d hs0 hs1 hstrips_chk
  | step :: step2 :: rest, prevCaps, hPrev, hchk => by
      simp only [checkHarmonicCascadeAux] at hchk
      cases hgT : step.gTarget with
      | none => rw [hgT] at hchk; simp at hchk
      | some gT =>
          rw [hgT] at hchk
          simp only [Bool.and_eq_true, posDen_iff, and_assoc] at hchk
          rcases hchk with ⟨hmu0_d, hmu1_d, hgT_d, hstrips_chk, hrest_chk⟩
          have hf0_d : (0 : ℤ) < f0.den := by decide
          have hn_pos : 0 < n := by linarith [hBand.1.1]
          have hS : 0 < S := lt_trans (by exact_mod_cast hn_pos) hnS
          rcases M.omori_yau_quartic_limit step.mu0.toReal step.mu1.toReal with
            ⟨JLim, seq, hf3, hf4, hSup, hGrad, hLap⟩
          have hs0 : f0.toReal ≤ JLim.f3 ^ 2 / S ^ 3 := by
            rw [toReal_f0]; exact div_nonneg (sq_nonneg _) (pow_nonneg (le_of_lt hS) 3)
          have hs1 : JLim.f3 ^ 2 / S ^ 3 ≤ 1 :=
            (div_le_one (pow_pos hS 3)).mpr (JLim.f3_sq_le_cube hn_pos hS)
          have hgJ_lt :
              gVal step.mu0.toReal step.mu1.toReal (JLim.fDev / S ^ 2) (JLim.f3 ^ 2 / S ^ 3) <
                gT.toReal := by
            by_contra hge; push Not at hge
            exact checkHarmonicSStripChain_sound (gTarget := some gT) M JLim seq hf3 hf4 hBand hnS
              htStar_le hbp_chk htStar_d htStar_num htStar_half hmu0_d hmu1_d hPrev
              ⟨hgT_d, hge⟩ hGrad hLap step.strips f0 hf0_d hs0 hs1 hstrips_chk
          have hp_cap : ∀ p : M.Point,
              gVal step.mu0.toReal step.mu1.toReal
                  ((M.jet p).fDev / S ^ 2) ((M.jet p).f3 ^ 2 / S ^ 3) ≤ gT.toReal := by
            intro p
            rw [gVal_le_iff_quarticPotential_le (M.jet p) hn_pos hS]
            have hJ_cap := (gVal_le_iff_quarticPotential_le JLim hn_pos hS _ _ _).mp (le_of_lt hgJ_lt)
            exact le_trans (hSup p) hJ_cap
          have hPrev_next : HarmonicPrevCapsHold M (prevCaps ++ [⟨step.mu0, step.mu1, gT⟩]) := by
            intro pc hmem
            rcases List.mem_append.mp hmem with hleft | hright
            · exact hPrev pc hleft
            · rcases List.mem_singleton.mp hright with rfl
              exact ⟨hmu0_d, hmu1_d, hgT_d, hp_cap⟩
          exact checkHarmonicCascadeAux_sound M hBand hnS htStar_le hbp_chk htStar_d htStar_num
            htStar_half (step2 :: rest) (prevCaps ++ [⟨step.mu0, step.mu1, gT⟩]) hPrev_next hrest_chk

/-- **Master Pure-Kernel Harmonic Coupled `(s, x, ũ)` Cascade Soundness Theorem**:
if `checkHarmonicCascade hbp tStar steps = true` and `HarmonicBandValid hbp n`, then every
complete minimal hypersurface model `M : CompleteCSCMinimalHypersurfaceModel n S` with `S > n`
satisfies `tStar.toReal < (S - n) / S`. -/
theorem checkHarmonicCascade_sound {n : ℕ} {S : ℝ}
    (M : CompleteCSCMinimalHypersurfaceModel n S)
    {hbp : HarmonicBandSpec} {tStar : Frac} {steps : List StepCert}
    (hBand : HarmonicBandValid hbp n) (hnS : (n : ℝ) < S)
    (hchk : checkHarmonicCascade hbp tStar steps = true) :
    tStar.toReal < (S - (n : ℝ)) / S := by
  unfold checkHarmonicCascade at hchk
  simp only [Bool.and_eq_true, posDen_iff, and_assoc] at hchk
  rcases hchk with ⟨hbp_chk, htStar_d, htStar_pos_b, htStar_half_b, haux_chk⟩
  have hf0_d : (0 : ℤ) < f0.den := by decide
  have hfh_d : (0 : ℤ) < fhalf.den := by decide
  have htStar_pos : 0 < tStar.toReal := by simpa using (flt_iff hf0_d htStar_d).mp htStar_pos_b
  have htStar_num : 0 < tStar.num := harm_pos_num_of_pos_toReal htStar_d htStar_pos
  have htStar_half : tStar.toReal ≤ 1 / 2 := by
    simpa using (fle_iff htStar_d hfh_d).mp htStar_half_b
  by_contra hnot
  push Not at hnot
  have hPrev_nil : HarmonicPrevCapsHold M [] := fun _ h => absurd h List.not_mem_nil
  exact checkHarmonicCascadeAux_sound M hBand hnS hnot hbp_chk htStar_d htStar_num htStar_half
    steps [] hPrev_nil haux_chk

/-! ## Harmonic Dimension-Band Builders, Segment Composition, and Threshold Conversions -/

/-- Builds `HarmonicBandSpec` for `[nLo, nHi]` (`4 ≤ nLo ≤ nHi`). -/
def makeHarmonicIntervalBand (nLo nHi cCubNum : ℕ) (isDim4 : Bool := false) : HarmonicBandSpec where
  base := makeIntervalBand nLo nHi cCubNum
  tauLo := ⟨nLo, (nLo : ℤ) + 4⟩
  tauHi := ⟨nHi, (nHi : ℤ) + 4⟩
  isDim4Exact := isDim4 && ((nLo == 4) && (nHi == 4))

/-- Builds `HarmonicBandSpec` for `[nLo, ∞)` (`4 ≤ nLo`). -/
def makeHarmonicRayBand (nLo : ℕ) : HarmonicBandSpec where
  base := makeRayBand nLo
  tauLo := ⟨nLo, (nLo : ℤ) + 4⟩
  tauHi := ⟨1, 1⟩
  isDim4Exact := false

theorem harmonicBandValid_interval (nLo nHi cCubNum n : ℕ) (isDim4 : Bool)
    (h4 : 4 ≤ nLo) (hlo : nLo ≤ n) (hhi : n ≤ nHi)
    (hCub : (10000 * (nHi - 2)) ^ 2 ≤ (nHi * (nHi - 1)) * cCubNum ^ 2) :
    HarmonicBandValid (makeHarmonicIntervalBand nLo nHi cCubNum isDim4) n := by
  have hbase := bandValid_interval nLo nHi cCubNum n h4 hlo hhi hCub
  have hlo_r : (4 : ℝ) ≤ (nLo : ℝ) := by exact_mod_cast h4
  have hn_lo_r : (nLo : ℝ) ≤ (n : ℝ) := by exact_mod_cast hlo
  have hn_hi_r : (n : ℝ) ≤ (nHi : ℝ) := by exact_mod_cast hhi
  have hlo_pos : (0 : ℝ) < (nLo : ℝ) := by linarith only [hlo_r]
  have hlo_p4 : (0 : ℝ) < (nLo : ℝ) + 4 := by linarith only [hlo_pos]
  have hn_p4 : (0 : ℝ) < (n : ℝ) + 4 := by linarith only [hlo_pos, hn_lo_r]
  have hhi_p4 : (0 : ℝ) < (nHi : ℝ) + 4 := by linarith only [hn_p4, hn_hi_r]
  refine ⟨hbase, ?_, ?_, ?_, ?_, ?_⟩
  · unfold makeHarmonicIntervalBand toReal; push_cast
    exact div_pos hlo_pos hlo_p4
  · unfold makeHarmonicIntervalBand toReal; push_cast
    rw [div_le_div_iff₀ hlo_p4 hn_p4]; nlinarith only [hlo_r, hn_lo_r]
  · unfold makeHarmonicIntervalBand toReal; push_cast
    rw [div_le_div_iff₀ hn_p4 hhi_p4]; nlinarith only [hlo_r, hn_lo_r, hn_hi_r]
  · unfold makeHarmonicIntervalBand toReal; push_cast
    exact (div_le_one hhi_p4).mpr (by linarith)
  · unfold makeHarmonicIntervalBand
    simp only [Bool.and_eq_true, beq_iff_eq]
    intro ⟨_, h1, h2⟩
    omega

theorem harmonicBandValid_ray (nLo n : ℕ) (h4 : 4 ≤ nLo) (hlo : nLo ≤ n) :
    HarmonicBandValid (makeHarmonicRayBand nLo) n := by
  have hbase := bandValid_ray nLo n h4 hlo
  have hlo_r : (4 : ℝ) ≤ (nLo : ℝ) := by exact_mod_cast h4
  have hn_lo_r : (nLo : ℝ) ≤ (n : ℝ) := by exact_mod_cast hlo
  have hlo_pos : (0 : ℝ) < (nLo : ℝ) := by linarith only [hlo_r]
  have hlo_p4 : (0 : ℝ) < (nLo : ℝ) + 4 := by linarith only [hlo_pos]
  have hn_p4 : (0 : ℝ) < (n : ℝ) + 4 := by linarith only [hlo_pos, hn_lo_r]
  refine ⟨hbase, ?_, ?_, ?_, ?_, ?_⟩
  · unfold makeHarmonicRayBand toReal; push_cast
    exact div_pos hlo_pos hlo_p4
  · unfold makeHarmonicRayBand toReal; push_cast
    rw [div_le_div_iff₀ hlo_p4 hn_p4]; nlinarith only [hlo_r, hn_lo_r]
  · unfold makeHarmonicRayBand toReal; push_cast
    simpa using (div_le_one hn_p4).mpr (by linarith)
  · unfold makeHarmonicRayBand toReal; norm_num
  · unfold makeHarmonicRayBand; intro h; cases h

/-- Checks a contiguous sub-list of `SStripCert`s running from `curS` to `endS` under
`checkHarmonicSStrip`. -/
def checkHarmonicSStripSegment (hbp : HarmonicBandSpec) (tStar mu0 mu1 : Frac)
    (prevCaps : List PrevCap) (gTarget : Option Frac) (curS endS : Frac) :
    List SStripCert → Bool
  | [] => (curS.num == endS.num) && (curS.den == endS.den)
  | st :: rest =>
      Frac.feq st.sa curS && checkHarmonicSStrip hbp tStar mu0 mu1 prevCaps gTarget st &&
        checkHarmonicSStripSegment hbp tStar mu0 mu1 prevCaps gTarget st.sb endS rest

theorem checkHarmonicSStripSegment_append {hbp : HarmonicBandSpec} {tStar mu0 mu1 : Frac}
    {prevCaps : List PrevCap} {gTarget : Option Frac} {s0 s1 s2 : Frac}
    {xs ys : List SStripCert}
    (h1 : checkHarmonicSStripSegment hbp tStar mu0 mu1 prevCaps gTarget s0 s1 xs = true)
    (h2 : checkHarmonicSStripSegment hbp tStar mu0 mu1 prevCaps gTarget s1 s2 ys = true) :
    checkHarmonicSStripSegment hbp tStar mu0 mu1 prevCaps gTarget s0 s2 (xs ++ ys) = true := by
  induction xs generalizing s0 with
  | nil =>
    simp only [checkHarmonicSStripSegment, Bool.and_eq_true, beq_iff_eq] at h1
    cases s0; cases s1; dsimp only at h1
    rcases h1 with ⟨rfl, rfl⟩
    simpa using h2
  | cons st rest ih =>
    simp only [checkHarmonicSStripSegment, List.cons_append, Bool.and_eq_true] at h1 ⊢
    exact ⟨⟨h1.1.1, h1.1.2⟩, ih h1.2⟩

theorem checkHarmonicSStripSegment_to_chain {hbp : HarmonicBandSpec} {tStar mu0 mu1 : Frac}
    {prevCaps : List PrevCap} {gTarget : Option Frac}
    {xs : List SStripCert}
    (h : checkHarmonicSStripSegment hbp tStar mu0 mu1 prevCaps gTarget ⟨0, 1⟩ ⟨1, 1⟩ xs = true) :
    checkHarmonicSStripChain hbp tStar mu0 mu1 prevCaps gTarget Frac.f0 xs = true := by
  have haux : ∀ (ys : List SStripCert) (curS : Frac), ys ≠ [] →
      checkHarmonicSStripSegment hbp tStar mu0 mu1 prevCaps gTarget curS ⟨1, 1⟩ ys = true →
      checkHarmonicSStripChain hbp tStar mu0 mu1 prevCaps gTarget curS ys = true := by
    intro ys
    induction ys with
    | nil => intro _ hne; exact absurd rfl hne
    | cons st rest ih =>
      intro curS _ hseg
      cases rest with
      | nil =>
        simp only [checkHarmonicSStripSegment, checkHarmonicSStripChain, Bool.and_eq_true,
          beq_iff_eq] at hseg ⊢
        rcases hseg with ⟨⟨hsa, hst⟩, hsb_n, hsb_d⟩
        have hsb : st.sb = Frac.f1 := by cases st_sb : st.sb; simp_all [Frac.f1]
        rw [hsb]
        exact ⟨⟨hsa, by decide⟩, hst⟩
      | cons st2 rest2 =>
        change (Frac.feq st.sa curS && checkHarmonicSStrip hbp tStar mu0 mu1 prevCaps gTarget st &&
          checkHarmonicSStripSegment hbp tStar mu0 mu1 prevCaps gTarget st.sb ⟨1, 1⟩ (st2 :: rest2)) = true at hseg
        change (Frac.feq st.sa curS && checkHarmonicSStrip hbp tStar mu0 mu1 prevCaps gTarget st &&
          checkHarmonicSStripChain hbp tStar mu0 mu1 prevCaps gTarget st.sb (st2 :: rest2)) = true
        simp only [Bool.and_eq_true] at hseg ⊢
        exact ⟨⟨hseg.1.1, hseg.1.2⟩, ih st.sb (List.cons_ne_nil _ _) hseg.2⟩
  refine haux xs ⟨0, 1⟩ ?_ h
  intro hnil; subst hnil
  simp [checkHarmonicSStripSegment] at h

theorem gt_50_div_27_of_t_gt {n : ℕ} {S : ℝ} (hS : 0 < S)
    (ht : (⟨23, 50⟩ : Frac).toReal < (S - (n : ℝ)) / S) :
    (50 / 27 : ℝ) * (n : ℝ) < S := by
  have hr : (23 / 50 : ℝ) < (S - (n : ℝ)) / S := by simpa [Frac.toReal] using ht
  rw [lt_div_iff₀ hS] at hr
  linarith

end TruthMines.ChernMinimalHypersurfaceSecondGap
