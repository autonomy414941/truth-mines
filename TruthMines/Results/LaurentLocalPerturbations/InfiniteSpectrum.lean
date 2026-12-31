module

public import TruthMines.Results.LaurentLocalPerturbations.Ellipse
public import TruthMines.Core.OperatorTheory.Resolvent
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# The Perturbed Laurent Operator Has Eigenvalues Filling the Ellipse

Let `A = a(S) + K` with `a(z) = z + z⁻¹ / 4` and `K = isolatingDefect`. The defect cuts the four
bonds of site `1`, so `A` decouples into the left half-line `…, -1, 0`, the isolated site `1`, and the
right half-line `2, 3, …`. For every `λ` in the open interior `G` of the ellipse `a(𝕋)`, both roots
`r₁, r₂` of `r² - λ r + 1 / 4` lie in the open unit disc, and the left half-line carries the
square-summable eigenvector

  `v_{1 - m} = w_m`,  `w_0 = 0`,  `w_{m+1} = ∑_{i+j=m} r₁ⁱ r₂ʲ`,

with `A v = λ v`. Hence `G ⊆ σ(A)`.
-/

@[expose] public section

set_option autoImplicit false

open Set

namespace TruthMines.Results.LaurentLocalPerturbations

/-! ## The half-chain amplitudes -/

/-- `w 0 = 0` and `w (m + 1) = r₁ ^ m + r₂ * w m`, so that `w (m + 1) = ∑_{i+j=m} r₁ⁱ r₂ʲ`. -/
noncomputable def halfChainAmplitude (r₁ r₂ : ℂ) : ℕ → ℂ
  | 0 => 0
  | m + 1 => r₁ ^ m + r₂ * halfChainAmplitude r₁ r₂ m

theorem halfChainAmplitude_one (r₁ r₂ : ℂ) : halfChainAmplitude r₁ r₂ 1 = 1 := by
  simp [halfChainAmplitude]

theorem halfChainAmplitude_two (r₁ r₂ : ℂ) : halfChainAmplitude r₁ r₂ 2 = r₁ + r₂ := by
  simp [halfChainAmplitude]

theorem halfChainAmplitude_recurrence (r₁ r₂ : ℂ) (m : ℕ) :
    halfChainAmplitude r₁ r₂ (m + 2) =
      (r₁ + r₂) * halfChainAmplitude r₁ r₂ (m + 1) - r₁ * r₂ * halfChainAmplitude r₁ r₂ m := by
  have h2 : halfChainAmplitude r₁ r₂ (m + 2) =
      r₁ ^ (m + 1) + r₂ * halfChainAmplitude r₁ r₂ (m + 1) := rfl
  have h1 : halfChainAmplitude r₁ r₂ (m + 1) = r₁ ^ m + r₂ * halfChainAmplitude r₁ r₂ m := rfl
  rw [h2, h1]
  ring

theorem norm_halfChainAmplitude_succ_le {r₁ r₂ : ℂ} {ρ : ℝ} (h₁ : ‖r₁‖ ≤ ρ) (h₂ : ‖r₂‖ ≤ ρ)
    (m : ℕ) : ‖halfChainAmplitude r₁ r₂ (m + 1)‖ ≤ ((m : ℝ) + 1) * ρ ^ m := by
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans h₁
  induction m with
  | zero => simp [halfChainAmplitude]
  | succ m ih =>
    have h : halfChainAmplitude r₁ r₂ (m + 1 + 1) =
        r₁ ^ (m + 1) + r₂ * halfChainAmplitude r₁ r₂ (m + 1) := rfl
    rw [h]
    calc ‖r₁ ^ (m + 1) + r₂ * halfChainAmplitude r₁ r₂ (m + 1)‖
        ≤ ‖r₁‖ ^ (m + 1) + ‖r₂‖ * ‖halfChainAmplitude r₁ r₂ (m + 1)‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_pow, norm_mul]
      _ ≤ ρ ^ (m + 1) + ρ * (((m : ℝ) + 1) * ρ ^ m) := by gcongr
      _ = (((m + 1 : ℕ) : ℝ) + 1) * ρ ^ (m + 1) := by push_cast; ring

theorem summable_sq_norm_halfChainAmplitude {r₁ r₂ : ℂ} (h₁ : ‖r₁‖ < 1) (h₂ : ‖r₂‖ < 1) :
    Summable fun m => ‖halfChainAmplitude r₁ r₂ m‖ ^ 2 := by
  obtain ⟨ρ, hρ1, hr₁, hr₂⟩ : ∃ ρ : ℝ, ρ < 1 ∧ ‖r₁‖ ≤ ρ ∧ ‖r₂‖ ≤ ρ :=
    ⟨max ‖r₁‖ ‖r₂‖, max_lt h₁ h₂, le_max_left _ _, le_max_right _ _⟩
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans hr₁
  have hq0 : 0 ≤ ρ ^ 2 := by positivity
  have hq1 : ρ ^ 2 < 1 := by nlinarith
  have hqn : ‖ρ ^ 2‖ < 1 := by rwa [Real.norm_of_nonneg hq0]
  have hmaj : Summable fun m : ℕ =>
      ((m : ℝ) ^ 2 * (ρ ^ 2) ^ m + 2 * ((m : ℝ) ^ 1 * (ρ ^ 2) ^ m)) + (ρ ^ 2) ^ m :=
    ((summable_pow_mul_geometric_of_norm_lt_one 2 hqn).add
      ((summable_pow_mul_geometric_of_norm_lt_one 1 hqn).mul_left 2)).add
      (summable_geometric_of_lt_one hq0 hq1)
  refine (summable_nat_add_iff 1).1 ?_
  refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_) hmaj
  have hb := norm_halfChainAmplitude_succ_le hr₁ hr₂ m
  have hpow : (ρ ^ 2) ^ m = (ρ ^ m) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
  calc ‖halfChainAmplitude r₁ r₂ (m + 1)‖ ^ 2 ≤ (((m : ℝ) + 1) * ρ ^ m) ^ 2 := by gcongr
    _ = _ := by rw [hpow]; ring

theorem summable_sq_norm_halfChain {r₁ r₂ : ℂ} (h₁ : ‖r₁‖ < 1) (h₂ : ‖r₂‖ < 1) :
    Summable fun i : ℤ => ‖halfChainAmplitude r₁ r₂ (1 - i).toNat‖ ^ 2 := by
  have hw := summable_sq_norm_halfChainAmplitude h₁ h₂
  refine Summable.of_nat_of_neg ?_ ?_
  · refine summable_of_ne_finset_zero (s := {0}) fun n hn => ?_
    have hn0 : n ≠ 0 := by simpa using hn
    have h : (1 - (n : ℤ)).toNat = 0 := by omega
    simp only [h]
    simp [halfChainAmplitude]
  · refine ((summable_nat_add_iff 1).2 hw).congr fun n => ?_
    have h : (1 - -(n : ℤ)).toNat = n + 1 := by omega
    simp only [h]

/-! ## The half-chain eigenvector -/

/-- The vector `v_i = w_{(1 - i)⁺}` in `ℓ²(ℤ)`, supported on the left half-line `i ≤ 0`. -/
noncomputable def halfChainVector (r₁ r₂ : ℂ) (h₁ : ‖r₁‖ < 1) (h₂ : ‖r₂‖ < 1) : Ell2 :=
  ⟨fun i => halfChainAmplitude r₁ r₂ (1 - i).toNat,
    (memℓp_two_iff _).2 (summable_sq_norm_halfChain h₁ h₂)⟩

section HalfChainVector

variable {r₁ r₂ : ℂ} (h₁ : ‖r₁‖ < 1) (h₂ : ‖r₂‖ < 1)

theorem halfChainVector_apply (i : ℤ) :
    halfChainVector r₁ r₂ h₁ h₂ i = halfChainAmplitude r₁ r₂ (1 - i).toNat := rfl

theorem halfChainVector_apply_of_one_le {i : ℤ} (hi : 1 ≤ i) : halfChainVector r₁ r₂ h₁ h₂ i = 0 := by
  rw [halfChainVector_apply, show (1 - i).toNat = 0 by omega]
  rfl

theorem halfChainVector_apply_zero : halfChainVector r₁ r₂ h₁ h₂ 0 = 1 := by
  rw [halfChainVector_apply, show (1 - (0 : ℤ)).toNat = 1 by omega, halfChainAmplitude_one]

theorem halfChainVector_apply_neg_one : halfChainVector r₁ r₂ h₁ h₂ (-1) = r₁ + r₂ := by
  rw [halfChainVector_apply, show (1 - (-1 : ℤ)).toNat = 2 by omega, halfChainAmplitude_two]

theorem halfChainVector_ne_zero : halfChainVector r₁ r₂ h₁ h₂ ≠ 0 := by
  intro h
  have h0 := congrArg (fun v : Ell2 => (v : ℤ → ℂ) 0) h
  simp only [halfChainVector_apply_zero, lp.coeFn_zero, Pi.zero_apply] at h0
  exact one_ne_zero h0

end HalfChainVector

/-! ## The perturbed operator on coordinates -/

theorem laurentOp_ellipseSymbol_apply (v : Ell2) (s : ℤ) :
    laurentOp ellipseSymbol v s = v (s - 1) + v (s + 1) / 4 := by
  rw [laurentOp_apply]
  unfold ellipseSymbol
  rw [Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _),
    Finsupp.sum_single_index (zero_mul _), Finsupp.sum_single_index (zero_mul _), sub_neg_eq_add]
  ring

theorem defectOp_isolatingDefect_apply (v : Ell2) (s : ℤ) :
    defectOp isolatingDefect v s =
      (if s = 0 then -(1 / 4) * v 1 else 0) +
        (if s = 1 then -v 0 + 9 / 8 * v 1 - 1 / 4 * v 2 else 0) +
        (if s = 2 then -v 1 else 0) := by
  rw [defectOp_apply]
  simp only [Fin.sum_univ_three, isolatingDefect, Matrix.of_apply, Fin.val_zero, Fin.val_one,
    Fin.val_two, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, isolatingEntry]
  rcases (show s = 0 ∨ s = 1 ∨ s = 2 ∨ (s ≠ 0 ∧ s ≠ 1 ∧ s ≠ 2) by omega) with
    rfl | rfl | rfl | ⟨h0, h1, h2⟩
  · norm_num
  · norm_num
    ring
  · norm_num
  · simp [h0, h1, h2]

/-- For roots `r₁ + r₂ = λ`, `r₁ r₂ = 1 / 4` in the open unit disc, the half-chain vector is an
eigenvector of `a(S) + K` with eigenvalue `λ`. -/
theorem perturbedLaurent_halfChainVector {r₁ r₂ μ : ℂ} (h₁ : ‖r₁‖ < 1) (h₂ : ‖r₂‖ < 1)
    (hsum : r₁ + r₂ = μ) (hprod : r₁ * r₂ = 1 / 4) :
    (laurentOp ellipseSymbol + defectOp isolatingDefect) (halfChainVector r₁ r₂ h₁ h₂) =
      μ • halfChainVector r₁ r₂ h₁ h₂ := by
  refine lp.ext (funext fun s => ?_)
  rw [add_apply, lp.coeFn_add, Pi.add_apply, laurentOp_ellipseSymbol_apply,
    defectOp_isolatingDefect_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, s = -1 - k := ⟨(-1 - s).toNat, by omega⟩
    have e1 : (1 - (-1 - (k : ℤ) - 1)).toNat = k + 3 := by omega
    have e2 : (1 - (-1 - (k : ℤ) + 1)).toNat = k + 1 := by omega
    have e3 : (1 - (-1 - (k : ℤ))).toNat = k + 2 := by omega
    have hrec : halfChainAmplitude r₁ r₂ (k + 3) =
        (r₁ + r₂) * halfChainAmplitude r₁ r₂ (k + 2) - r₁ * r₂ * halfChainAmplitude r₁ r₂ (k + 1) :=
      halfChainAmplitude_recurrence r₁ r₂ (k + 1)
    simp only [halfChainVector_apply, e1, e2, e3, show (-1 - (k : ℤ)) ≠ 0 by omega,
      show (-1 - (k : ℤ)) ≠ 1 by omega, show (-1 - (k : ℤ)) ≠ 2 by omega, ↓reduceIte, add_zero]
    linear_combination hrec + halfChainAmplitude r₁ r₂ (k + 2) * hsum -
      halfChainAmplitude r₁ r₂ (k + 1) * hprod
  · rw [show (0 : ℤ) - 1 = -1 by norm_num, show (0 : ℤ) + 1 = 1 by norm_num,
      halfChainVector_apply_neg_one, halfChainVector_apply_zero,
      halfChainVector_apply_of_one_le h₁ h₂ le_rfl, hsum]
    norm_num
  · rcases (show s = 1 ∨ s = 2 ∨ 3 ≤ s by omega) with rfl | rfl | hs3
    · rw [show (1 : ℤ) - 1 = 0 by norm_num, show (1 : ℤ) + 1 = 2 by norm_num,
        halfChainVector_apply_of_one_le h₁ h₂ le_rfl,
        halfChainVector_apply_of_one_le h₁ h₂ (show (1 : ℤ) ≤ 2 by norm_num)]
      norm_num
    · rw [show (2 : ℤ) - 1 = 1 by norm_num, show (2 : ℤ) + 1 = 3 by norm_num,
        halfChainVector_apply_of_one_le h₁ h₂ le_rfl,
        halfChainVector_apply_of_one_le h₁ h₂ (show (1 : ℤ) ≤ 2 by norm_num),
        halfChainVector_apply_of_one_le h₁ h₂ (show (1 : ℤ) ≤ 3 by norm_num)]
      norm_num
    · rw [halfChainVector_apply_of_one_le h₁ h₂ (show 1 ≤ s - 1 by omega),
        halfChainVector_apply_of_one_le h₁ h₂ (show 1 ≤ s + 1 by omega),
        halfChainVector_apply_of_one_le h₁ h₂ (show 1 ≤ s by omega)]
      simp [show s ≠ 0 by omega, show s ≠ 1 by omega, show s ≠ 2 by omega]

/-! ## The ellipse interior lies in the spectrum -/

/-- A root `r` of `r (λ - r) = 1 / 4` with `λ` in the open ellipse interior lies in the open unit
disc: otherwise `λ = r + (4 r)⁻¹` would lie outside the interior. -/
theorem norm_lt_one_of_root {μ r : ℂ} (hμ : μ ∈ ellipseInterior) (hr : r * (μ - r) = 1 / 4) :
    ‖r‖ < 1 := by
  by_contra hlt
  have hge : 1 ≤ ‖r‖ := not_lt.1 hlt
  have h4 : μ - r = (4 * r)⁻¹ := eq_inv_of_mul_eq_one_left (by linear_combination 4 * hr)
  have hμr : μ = r + (4 * r)⁻¹ := by rw [← h4]; ring
  have h1 := one_le_ellipseQuad_of_one_le_norm hge
  rw [← hμr] at h1
  exact (not_lt.2 h1) hμ

/-- Every point of the open ellipse interior `G` is an eigenvalue of `a(S) + K`. -/
theorem ellipseInterior_subset_spectrum :
    ellipseInterior ⊆ spectrum ℂ (laurentOp ellipseSymbol + defectOp isolatingDefect) := by
  intro μ hμ
  obtain ⟨s, hs⟩ := IsAlgClosed.isSquare (μ ^ 2 - 1)
  have h₁ : ‖(μ + s) / 2‖ < 1 :=
    norm_lt_one_of_root hμ (by linear_combination (1 / 4 : ℂ) * hs)
  have h₂ : ‖(μ - s) / 2‖ < 1 :=
    norm_lt_one_of_root hμ (by linear_combination (1 / 4 : ℂ) * hs)
  exact TruthMines.Core.OperatorTheory.mem_spectrum_of_eigenvector _ (halfChainVector_ne_zero h₁ h₂)
    (perturbedLaurent_halfChainVector h₁ h₂ (by ring) (by linear_combination (1 / 4 : ℂ) * hs))

end TruthMines.Results.LaurentLocalPerturbations
