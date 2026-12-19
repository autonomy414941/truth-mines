import TruthMines.LonelyRunnerCodimensionThree.FourRunnerRealization
import Mathlib.Analysis.LocallyConvex.Separation

set_option autoImplicit false

/-!
# Three-Dimensional Zonotope Contact Normal Form and Carathéodory Compression

This module develops the `3`-dimensional zonotope facet normal form, two-step orthogonal
gift-wrapping active `2`D facet extraction, extreme-point Carathéodory `2`D parallelogram tile
reduction, closed-slice containment, and four-column sublattice compression for proper
no-free-coordinate codimension-three subtori `U = charSubtorus C ⊆ (ℝ/ℤ)^n` (`n ≥ 5`) with
`0 < ρ = 1 - 2 ML(U) ≤ 1 / 2`.
-/

namespace TruthMines.LonelyRunnerCodimensionThree

open TruthMines.LonelyRunnerSpectralGap
open Module

/-! ### Section 1: `GL_d(ℤ)` Row-Basis and Signed-Column Invariance of Zonotopes -/

/-- Integer `3`D cross product `a × b` in `ℤ^3`. -/
def cross3Int (a b : Fin 3 → ℤ) : Fin 3 → ℤ :=
  ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

/-- Real `3`D cross product `a × b` in `ℝ^3`. -/
def cross3Real (a b : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

lemma cross3Int_cast (a b : Fin 3 → ℤ) (s : Fin 3) :
    ((cross3Int a b s : ℤ) : ℝ) = cross3Real (fun r ↦ (a r : ℝ)) (fun r ↦ (b r : ℝ)) s := by
  fin_cases s <;> simp [cross3Int, cross3Real]

lemma dot_cross3Real_left (a b : Fin 3 → ℝ) :
    (∑ s : Fin 3, cross3Real a b s * a s) = 0 := by
  rw [Fin.sum_univ_three]
  dsimp [cross3Real]
  ring

lemma dot_cross3Real_right (a b : Fin 3 → ℝ) :
    (∑ s : Fin 3, cross3Real a b s * b s) = 0 := by
  rw [Fin.sum_univ_three]
  dsimp [cross3Real]
  ring

lemma dot_cross3Int_left (a b : Fin 3 → ℤ) :
    (∑ s : Fin 3, cross3Int a b s * a s) = 0 := by
  rw [Fin.sum_univ_three]
  dsimp [cross3Int]
  ring

lemma dot_cross3Int_right (a b : Fin 3 → ℤ) :
    (∑ s : Fin 3, cross3Int a b s * b s) = 0 := by
  rw [Fin.sum_univ_three]
  dsimp [cross3Int]
  ring

/-- Lagrange's identity in `ℝ^3`: `‖a × b‖^2 = ‖a‖^2 ‖b‖^2 - (a · b)^2`. -/
lemma norm_sq_cross3Real (a b : Fin 3 → ℝ) :
    (∑ s : Fin 3, cross3Real a b s ^ 2) =
      (∑ s : Fin 3, a s ^ 2) * (∑ s : Fin 3, b s ^ 2) - (∑ s : Fin 3, a s * b s) ^ 2 := by
  dsimp [cross3Real]
  simp only [Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- If `a ≠ 0`, `b ≠ 0`, and `a · b = 0` in `ℝ^3`, then `cross3Real a b ≠ 0`. -/
lemma cross3Real_ne_zero_of_orth {a b : Fin 3 → ℝ}
    (ha : ∃ s : Fin 3, a s ≠ 0) (hb : ∃ s : Fin 3, b s ≠ 0)
    (horth : (∑ s : Fin 3, a s * b s) = 0) :
    ∃ s : Fin 3, cross3Real a b s ≠ 0 := by
  rcases ha with ⟨sa, hsa⟩
  rcases hb with ⟨sb, hsb⟩
  have ha_pos : 0 < ∑ s : Fin 3, a s ^ 2 := by
    refine Finset.sum_pos' (fun s _ ↦ sq_nonneg (a s)) ⟨sa, Finset.mem_univ sa, sq_pos_of_ne_zero hsa⟩
  have hb_pos : 0 < ∑ s : Fin 3, b s ^ 2 := by
    refine Finset.sum_pos' (fun s _ ↦ sq_nonneg (b s)) ⟨sb, Finset.mem_univ sb, sq_pos_of_ne_zero hsb⟩
  have hcr_pos : 0 < ∑ s : Fin 3, cross3Real a b s ^ 2 := by
    rw [norm_sq_cross3Real, horth]
    nlinarith [mul_pos ha_pos hb_pos]
  by_contra hall
  push Not at hall
  have h0 : (∑ s : Fin 3, cross3Real a b s ^ 2) = 0 := by
    simp [hall]
  linarith

/-- Flipping columns of `C` by signs `ε : Fin n → ℤ` with `ε j ∈ {1, -1}` preserves
`closedZonotope`, `openZonotope`, `fullParityCoset`, `intMatVec` surjectivity, and
non-unit-ness. -/
def signFlipMatrix {d n : ℕ} (ε : Fin n → ℤ) (C : Fin d → Fin n → ℤ) : Fin d → Fin n → ℤ :=
  fun s j ↦ ε j * C s j

lemma closedZonotope_signFlipMatrix {d n : ℕ} {ε : Fin n → ℤ}
    (hε : ∀ j : Fin n, ε j = 1 ∨ ε j = -1) (ρ : ℝ) (C : Fin d → Fin n → ℤ) :
    closedZonotope ρ (signFlipMatrix ε C) = closedZonotope ρ C := by
  have hε_sq : ∀ j : Fin n, (ε j : ℝ) * (ε j : ℝ) = 1 := by
    intro j; rcases hε j with h | h <;> simp [h]
  have hε_abs : ∀ j : Fin n, |(ε j : ℝ)| = 1 := by
    intro j; rcases hε j with h | h <;> simp [h]
  ext t
  constructor
  · rintro ⟨u, hu, htu⟩
    refine ⟨fun j ↦ (ε j : ℝ) * u j, fun j ↦ ?_, fun s ↦ ?_⟩
    · rw [abs_mul, hε_abs j, one_mul]; exact hu j
    · rw [htu s]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [signFlipMatrix]; push_cast; ring
  · rintro ⟨u, hu, htu⟩
    refine ⟨fun j ↦ (ε j : ℝ) * u j, fun j ↦ ?_, fun s ↦ ?_⟩
    · rw [abs_mul, hε_abs j, one_mul]; exact hu j
    · rw [htu s]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [signFlipMatrix]; push_cast
      calc
        (C s j : ℝ) * u j = (C s j : ℝ) * (((ε j : ℝ) * (ε j : ℝ)) * u j) := by
          rw [hε_sq j, one_mul]
        _ = (ε j : ℝ) * (C s j : ℝ) * ((ε j : ℝ) * u j) := by ring

lemma openZonotope_signFlipMatrix {d n : ℕ} {ε : Fin n → ℤ}
    (hε : ∀ j : Fin n, ε j = 1 ∨ ε j = -1) (ρ : ℝ) (C : Fin d → Fin n → ℤ) :
    openZonotope ρ (signFlipMatrix ε C) = openZonotope ρ C := by
  have hε_sq : ∀ j : Fin n, (ε j : ℝ) * (ε j : ℝ) = 1 := by
    intro j; rcases hε j with h | h <;> simp [h]
  have hε_abs : ∀ j : Fin n, |(ε j : ℝ)| = 1 := by
    intro j; rcases hε j with h | h <;> simp [h]
  ext t
  constructor
  · rintro ⟨u, hu, htu⟩
    refine ⟨fun j ↦ (ε j : ℝ) * u j, fun j ↦ ?_, fun s ↦ ?_⟩
    · rw [abs_mul, hε_abs j, one_mul]; exact hu j
    · rw [htu s]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [signFlipMatrix]; push_cast; ring
  · rintro ⟨u, hu, htu⟩
    refine ⟨fun j ↦ (ε j : ℝ) * u j, fun j ↦ ?_, fun s ↦ ?_⟩
    · rw [abs_mul, hε_abs j, one_mul]; exact hu j
    · rw [htu s]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [signFlipMatrix]; push_cast
      calc
        (C s j : ℝ) * u j = (C s j : ℝ) * (((ε j : ℝ) * (ε j : ℝ)) * u j) := by
          rw [hε_sq j, one_mul]
        _ = (ε j : ℝ) * (C s j : ℝ) * ((ε j : ℝ) * u j) := by ring

lemma fullParityCoset_signFlipMatrix {d n : ℕ} {ε : Fin n → ℤ}
    (hε : ∀ j : Fin n, ε j = 1 ∨ ε j = -1) (C : Fin d → Fin n → ℤ) :
    fullParityCoset (signFlipMatrix ε C) = fullParityCoset C := by
  let δ : Fin n → ℤ := fun j ↦ if ε j = 1 then 0 else -1
  have hδ : ∀ j : Fin n, ε j = 1 + 2 * δ j := by
    intro j
    rcases hε j with h | h <;> simp [δ, h]
  have hpar : ∀ s : Fin d,
      zonotopeParity (signFlipMatrix ε C) s =
        zonotopeParity C s + 2 * ∑ j : Fin n, δ j * C s j := by
    intro s
    dsimp [zonotopeParity, signFlipMatrix]
    calc
      ∑ j : Fin n, ε j * C s j = ∑ j : Fin n, (C s j + 2 * (δ j * C s j)) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hδ j]; ring
      _ = (∑ j : Fin n, C s j) + 2 * ∑ j : Fin n, δ j * C s j := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  ext t
  constructor
  · rintro ⟨w, htw⟩
    refine ⟨fun s ↦ w s + ∑ j : Fin n, δ j * C s j, fun s ↦ ?_⟩
    rw [htw s, hpar s]; push_cast; ring
  · rintro ⟨w, htw⟩
    refine ⟨fun s ↦ w s - ∑ j : Fin n, δ j * C s j, fun s ↦ ?_⟩
    rw [htw s, hpar s]; push_cast; ring

lemma surjective_intMatVec_signFlipMatrix {d n : ℕ} {ε : Fin n → ℤ}
    (hε : ∀ j : Fin n, ε j = 1 ∨ ε j = -1) {C : Fin d → Fin n → ℤ}
    (hsurj : Function.Surjective (intMatVec C)) :
    Function.Surjective (intMatVec (signFlipMatrix ε C)) := by
  intro y
  rcases hsurj y with ⟨z, rfl⟩
  refine ⟨fun j ↦ ε j * z j, ?_⟩
  ext s
  dsimp [intMatVec, signFlipMatrix]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases hε j with h | h <;> simp [h]

lemma not_unit_signFlipMatrix {d n : ℕ} {ε : Fin n → ℤ}
    (hε : ∀ j : Fin n, ε j = 1 ∨ ε j = -1) {C : Fin d → Fin n → ℤ}
    (hnot_unit : ∀ j : Fin n,
      ¬ ∃ μ : Fin d → ℚ, ∀ l : Fin n,
        (∑ s : Fin d, μ s * (C s l : ℚ)) = if l = j then 1 else 0) :
    ∀ j : Fin n,
      ¬ ∃ μ : Fin d → ℚ, ∀ l : Fin n,
        (∑ s : Fin d, μ s * (signFlipMatrix ε C s l : ℚ)) = if l = j then 1 else 0 := by
  intro j ⟨μ, hμ⟩
  apply hnot_unit j
  refine ⟨fun s ↦ (ε j : ℚ) * μ s, fun l ↦ ?_⟩
  have hl := hμ l
  have hsum : (∑ s : Fin d, (ε j : ℚ) * μ s * (C s l : ℚ)) =
      (ε j : ℚ) * (ε l : ℚ) * ∑ s : Fin d, μ s * (signFlipMatrix ε C s l : ℚ) := by
    have hεl : (ε l : ℚ) * (ε l : ℚ) = 1 := by
      rcases hε l with h | h <;> simp [h]
    dsimp [signFlipMatrix]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    calc
      (ε j : ℚ) * μ s * (C s l : ℚ)
        = (ε j : ℚ) * ((ε l : ℚ) * (ε l : ℚ)) * μ s * (C s l : ℚ) := by rw [hεl, mul_one]
      _ = (ε j : ℚ) * (ε l : ℚ) * (μ s * ((ε l : ℚ) * (C s l : ℚ))) := by ring
  rw [hsum, hl]
  split_ifs with hlj
  · subst hlj
    rcases hε l with h | h <;> simp [h]
  · simp

/-- Transforming rows of `C : Fin d → Fin n → ℤ` by `bM.repr` (`GL_d(ℤ)`) maps `closedZonotope`,
`openZonotope`, and `fullParityCoset` bijectively via `(fieldBasisOfIntBasis ℝ bM).repr` while
preserving `intMatVec` surjectivity and non-unit-ness. -/
def rowBasisMatrix {d n : ℕ} (bM : Basis (Fin d) ℤ (Fin d → ℤ)) (C : Fin d → Fin n → ℤ) :
    Fin d → Fin n → ℤ :=
  fun r j ↦ bM.repr (fun s ↦ C s j) r

def rowBasisMapReal {d : ℕ} (bM : Basis (Fin d) ℤ (Fin d → ℤ)) (t : Fin d → ℝ) : Fin d → ℝ :=
  fun r ↦ ∑ s : Fin d, ((bM.repr (Pi.single s 1) r : ℤ) : ℝ) * t s

lemma rowBasisMatrix_entry_eq {d n : ℕ} (bM : Basis (Fin d) ℤ (Fin d → ℤ))
    (C : Fin d → Fin n → ℤ) (r : Fin d) (j : Fin n) :
    rowBasisMatrix bM C r j = ∑ s : Fin d, bM.repr (Pi.single s 1) r * C s j := by
  have hv : (fun s : Fin d ↦ C s j) = ∑ s : Fin d, C s j • (Pi.single s 1 : Fin d → ℤ) := by
    ext s; simp [Finset.sum_apply, Pi.single_apply]
  have h := congrArg (fun v ↦ bM.repr v r) hv
  rw [map_sum, Finsupp.finsetSum_apply] at h
  dsimp [rowBasisMatrix]
  rw [h]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [LinearEquiv.map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

lemma rowBasisMapReal_inv {d : ℕ} (bM : Basis (Fin d) ℤ (Fin d → ℤ)) (y : Fin d → ℝ) (r : Fin d) :
    rowBasisMapReal bM (fun s ↦ ∑ r' : Fin d, y r' * (bM r' s : ℝ)) r = y r := by
  rcases int_basis_dual_identities bM with ⟨hAB, _⟩
  dsimp [rowBasisMapReal]
  calc
    ∑ s : Fin d, ((bM.repr (Pi.single s 1) r : ℤ) : ℝ) * (∑ r' : Fin d, y r' * (bM r' s : ℝ))
      = ∑ r' : Fin d, y r' *
          (∑ s : Fin d, ((bM.repr (Pi.single s 1) r : ℤ) : ℝ) * (bM r' s : ℝ)) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r' _ ↦
          Finset.sum_congr rfl fun s _ ↦ by ring
    _ = ∑ r' : Fin d, y r' * (if r' = r then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun r' _ ↦ ?_
        congr 1
        have h := hAB r' r
        exact_mod_cast h
    _ = y r := by simp

lemma mem_closedZonotope_rowBasisMatrix_iff {d n : ℕ} (bM : Basis (Fin d) ℤ (Fin d → ℤ))
    (ρ : ℝ) (C : Fin d → Fin n → ℤ) (t : Fin d → ℝ) :
    rowBasisMapReal bM t ∈ closedZonotope ρ (rowBasisMatrix bM C) ↔ t ∈ closedZonotope ρ C := by
  rcases int_basis_dual_identities bM with ⟨_, hBA⟩
  constructor
  · rintro ⟨u, hu, htu⟩
    refine ⟨u, hu, fun s₀ ↦ ?_⟩
    have hinv : t s₀ = ∑ r : Fin d, rowBasisMapReal bM t r * (bM r s₀ : ℝ) := by
      dsimp [rowBasisMapReal]
      calc
        t s₀ = ∑ s : Fin d, t s * (if s = s₀ then (1 : ℝ) else 0) := by simp
        _ = ∑ s : Fin d, t s *
              (∑ r : Fin d, ((bM.repr (Pi.single s 1) r : ℤ) : ℝ) * (bM r s₀ : ℝ)) := by
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            congr 1
            have h := hBA s s₀
            exact_mod_cast h.symm
        _ = ∑ r : Fin d, (∑ s : Fin d, ((bM.repr (Pi.single s 1) r : ℤ) : ℝ) * t s) *
              (bM r s₀ : ℝ) := by
            simp_rw [Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
    rw [hinv]
    simp_rw [htu, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcol : (C s₀ j : ℝ) = ∑ r : Fin d, (rowBasisMatrix bM C r j : ℝ) * (bM r s₀ : ℝ) := by
      have h := congrArg (fun v ↦ (v s₀ : ℝ)) (bM.sum_repr (fun s' ↦ C s' j)).symm
      simpa [Finset.sum_apply, rowBasisMatrix] using h
    rw [hcol, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ by ring
  · rintro ⟨u, hu, htu⟩
    refine ⟨u, hu, fun r ↦ ?_⟩
    dsimp [rowBasisMapReal]
    simp_rw [htu, rowBasisMatrix_entry_eq, Int.cast_sum, Int.cast_mul, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring

lemma mem_openZonotope_rowBasisMatrix_iff {d n : ℕ} (bM : Basis (Fin d) ℤ (Fin d → ℤ))
    (ρ : ℝ) (C : Fin d → Fin n → ℤ) (t : Fin d → ℝ) :
    rowBasisMapReal bM t ∈ openZonotope ρ (rowBasisMatrix bM C) ↔ t ∈ openZonotope ρ C := by
  rcases int_basis_dual_identities bM with ⟨_, hBA⟩
  constructor
  · rintro ⟨u, hu, htu⟩
    refine ⟨u, hu, fun s₀ ↦ ?_⟩
    have hinv : t s₀ = ∑ r : Fin d, rowBasisMapReal bM t r * (bM r s₀ : ℝ) := by
      dsimp [rowBasisMapReal]
      calc
        t s₀ = ∑ s : Fin d, t s * (if s = s₀ then (1 : ℝ) else 0) := by simp
        _ = ∑ s : Fin d, t s *
              (∑ r : Fin d, ((bM.repr (Pi.single s 1) r : ℤ) : ℝ) * (bM r s₀ : ℝ)) := by
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            congr 1
            have h := hBA s s₀
            exact_mod_cast h.symm
        _ = ∑ r : Fin d, (∑ s : Fin d, ((bM.repr (Pi.single s 1) r : ℤ) : ℝ) * t s) *
              (bM r s₀ : ℝ) := by
            simp_rw [Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
    rw [hinv]
    simp_rw [htu, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcol : (C s₀ j : ℝ) = ∑ r : Fin d, (rowBasisMatrix bM C r j : ℝ) * (bM r s₀ : ℝ) := by
      have h := congrArg (fun v ↦ (v s₀ : ℝ)) (bM.sum_repr (fun s' ↦ C s' j)).symm
      simpa [Finset.sum_apply, rowBasisMatrix] using h
    rw [hcol, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ by ring
  · rintro ⟨u, hu, htu⟩
    refine ⟨u, hu, fun r ↦ ?_⟩
    dsimp [rowBasisMapReal]
    simp_rw [htu, rowBasisMatrix_entry_eq, Int.cast_sum, Int.cast_mul, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring

lemma mem_fullParityCoset_rowBasisMatrix_iff {d n : ℕ} (bM : Basis (Fin d) ℤ (Fin d → ℤ))
    (C : Fin d → Fin n → ℤ) (t : Fin d → ℝ) :
    rowBasisMapReal bM t ∈ fullParityCoset (rowBasisMatrix bM C) ↔ t ∈ fullParityCoset C := by
  rcases int_basis_dual_identities bM with ⟨_, hBA⟩
  have hpar : ∀ r : Fin d,
      zonotopeParity (rowBasisMatrix bM C) r =
        ∑ s : Fin d, bM.repr (Pi.single s 1) r * zonotopeParity C s := by
    intro r
    dsimp [zonotopeParity]
    simp_rw [rowBasisMatrix_entry_eq, Finset.mul_sum]
    rw [Finset.sum_comm]
  constructor
  · rintro ⟨w', htw'⟩
    refine ⟨fun s₀ ↦ ∑ r : Fin d, w' r * bM r s₀, fun s₀ ↦ ?_⟩
    have hinv : t s₀ = ∑ r : Fin d, rowBasisMapReal bM t r * (bM r s₀ : ℝ) := by
      dsimp [rowBasisMapReal]
      calc
        t s₀ = ∑ s : Fin d, t s * (if s = s₀ then (1 : ℝ) else 0) := by simp
        _ = ∑ s : Fin d, t s *
              (∑ r : Fin d, ((bM.repr (Pi.single s 1) r : ℤ) : ℝ) * (bM r s₀ : ℝ)) := by
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            congr 1
            have h := hBA s s₀
            exact_mod_cast h.symm
        _ = ∑ r : Fin d, (∑ s : Fin d, ((bM.repr (Pi.single s 1) r : ℤ) : ℝ) * t s) *
              (bM r s₀ : ℝ) := by
            simp_rw [Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
    have hpar_inv : zonotopeParity C s₀ =
        ∑ r : Fin d, zonotopeParity (rowBasisMatrix bM C) r * bM r s₀ := by
      simp_rw [hpar, Finset.sum_mul]
      rw [Finset.sum_comm]
      calc
        zonotopeParity C s₀ = ∑ s : Fin d, zonotopeParity C s * (if s = s₀ then 1 else 0) := by
          simp
        _ = ∑ s : Fin d, ∑ r : Fin d,
              bM.repr (Pi.single s 1) r * zonotopeParity C s * bM r s₀ := by
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [← hBA s s₀, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hinv, hpar_inv]
    simp_rw [htw']
    push_cast
    simp_rw [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ by ring
  · rintro ⟨w, htw⟩
    refine ⟨fun r ↦ ∑ s : Fin d, bM.repr (Pi.single s 1) r * w s, fun r ↦ ?_⟩
    dsimp [rowBasisMapReal]
    rw [hpar r]
    simp_rw [htw]
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ by ring

lemma disjoint_openZonotope_rowBasisMatrix {d n : ℕ} (bM : Basis (Fin d) ℤ (Fin d → ℤ))
    (ρ : ℝ) (C : Fin d → Fin n → ℤ)
    (hdisj : fullParityCoset C ∩ openZonotope ρ C = ∅) :
    fullParityCoset (rowBasisMatrix bM C) ∩ openZonotope ρ (rowBasisMatrix bM C) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro y ⟨hy_cos, hy_open⟩
  let t : Fin d → ℝ := fun s ↦ ∑ r : Fin d, y r * (bM r s : ℝ)
  have hy_eq : rowBasisMapReal bM t = y := by
    ext r; exact rowBasisMapReal_inv bM y r
  rw [← hy_eq, mem_fullParityCoset_rowBasisMatrix_iff] at hy_cos
  rw [← hy_eq, mem_openZonotope_rowBasisMatrix_iff] at hy_open
  have hmem : t ∈ fullParityCoset C ∩ openZonotope ρ C := ⟨hy_cos, hy_open⟩
  rw [hdisj] at hmem
  exact hmem

lemma surjective_intMatVec_rowBasisMatrix {d n : ℕ} (bM : Basis (Fin d) ℤ (Fin d → ℤ))
    {C : Fin d → Fin n → ℤ} (hsurj : Function.Surjective (intMatVec C)) :
    Function.Surjective (intMatVec (rowBasisMatrix bM C)) := by
  intro y
  rcases hsurj (fun s ↦ ∑ r : Fin d, y r * bM r s) with ⟨z, hz⟩
  refine ⟨z, ?_⟩
  rcases int_basis_dual_identities bM with ⟨hAB, _⟩
  ext r₀
  dsimp [intMatVec]
  simp_rw [rowBasisMatrix_entry_eq, Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    ∑ s : Fin d, ∑ j : Fin n, bM.repr (Pi.single s 1) r₀ * C s j * z j
      = ∑ s : Fin d, bM.repr (Pi.single s 1) r₀ * intMatVec C z s := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        dsimp [intMatVec]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ s : Fin d, bM.repr (Pi.single s 1) r₀ * (∑ r : Fin d, y r * bM r s) := by
        simp_rw [hz]
    _ = ∑ r : Fin d, y r * (∑ s : Fin d, bM.repr (Pi.single s 1) r₀ * bM r s) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ ↦
          Finset.sum_congr rfl fun s _ ↦ by ring
    _ = y r₀ := by
        simp_rw [hAB]
        simp

lemma not_unit_rowBasisMatrix {d n : ℕ} (bM : Basis (Fin d) ℤ (Fin d → ℤ))
    {C : Fin d → Fin n → ℤ}
    (hnot_unit : ∀ j : Fin n,
      ¬ ∃ μ : Fin d → ℚ, ∀ l : Fin n,
        (∑ s : Fin d, μ s * (C s l : ℚ)) = if l = j then 1 else 0) :
    ∀ j : Fin n,
      ¬ ∃ μ : Fin d → ℚ, ∀ l : Fin n,
        (∑ r : Fin d, μ r * (rowBasisMatrix bM C r l : ℚ)) = if l = j then 1 else 0 := by
  intro j ⟨μ, hμ⟩
  apply hnot_unit j
  refine ⟨fun s ↦ ∑ r : Fin d, μ r * (bM.repr (Pi.single s 1) r : ℚ), fun l ↦ ?_⟩
  rw [← hμ l]
  simp_rw [rowBasisMatrix_entry_eq, Int.cast_sum, Int.cast_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring

/-! ### Section 2: `3`D Zonotope Openness, Gift-Wrapping Active `2`D Facet & Facet Normal Form -/

lemma convex_openZonotope {d m : ℕ} (ρ : ℝ) (C : Fin d → Fin m → ℤ) :
    Convex ℝ (openZonotope ρ C) := by
  rintro t₁ ⟨u₁, hu₁, ht₁⟩ t₂ ⟨u₂, hu₂, ht₂⟩ a b ha hb hab
  refine ⟨fun j ↦ a * u₁ j + b * u₂ j, fun j ↦ ?_, fun s ↦ ?_⟩
  · by_cases ha0 : a = 0
    · subst ha0
      have hb1 : b = 1 := by linarith
      subst hb1; simpa using hu₂ j
    · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      calc
        |a * u₁ j + b * u₂ j| ≤ |a * u₁ j| + |b * u₂ j| := abs_add_le _ _
        _ = a * |u₁ j| + b * |u₂ j| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ < a * ρ + b * ρ :=
            add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (hu₁ j) hapos)
              (mul_le_mul_of_nonneg_left (le_of_lt (hu₂ j)) hb)
        _ = ρ := by rw [← add_mul, hab, one_mul]
  · change a * t₁ s + b * t₂ s = _
    rw [ht₁ s, ht₂ s, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring

lemma isOpen_openZonotope_of_surjective {d m : ℕ} (hd : 0 < d) {ρ : ℝ} (_hρ : 0 < ρ)
    {C : Fin d → Fin m → ℤ} (hsurj : Function.Surjective (intMatVec C)) :
    IsOpen (openZonotope ρ C) := by
  have hm : 0 < m := by
    by_contra hm0
    have h0 : m = 0 := by omega
    subst h0
    rcases hsurj (Pi.single ⟨0, hd⟩ 1) with ⟨z, hz⟩
    have h1 := congrArg (fun f ↦ f ⟨0, hd⟩) hz
    simp [intMatVec] at h1
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  choose z hz using fun r : Fin d ↦ hsurj (Pi.single r 1)
  let M : ℝ := 1 + ∑ r : Fin d, ∑ j : Fin m, |(z r j : ℝ)|
  have hM_pos : 0 < M := by
    have hnn : 0 ≤ ∑ r : Fin d, ∑ j : Fin m, |(z r j : ℝ)| :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    dsimp [M]; linarith
  rw [Metric.isOpen_iff]
  rintro t ⟨u, hu, htu⟩
  let gap : ℝ := Finset.univ.inf' hne (fun j ↦ ρ - |u j|)
  have hgap_pos : 0 < gap := by
    rw [Finset.lt_inf'_iff]
    intro j _; linarith [hu j]
  refine ⟨gap / M, div_pos hgap_pos hM_pos, fun t' ht' ↦ ?_⟩
  have hnorm_lt : ‖t' - t‖ < gap / M := by simpa [dist_eq_norm] using ht'
  let u' : Fin m → ℝ := fun j ↦ u j + ∑ r : Fin d, (t' r - t r) * (z r j : ℝ)
  refine ⟨u', fun j ↦ ?_, fun s ↦ ?_⟩
  · have hgap_le : gap ≤ ρ - |u j| := Finset.inf'_le _ (Finset.mem_univ j)
    have hdiff : |∑ r : Fin d, (t' r - t r) * (z r j : ℝ)| ≤ (gap / M) * (M - 1) := by
      calc
        |∑ r : Fin d, (t' r - t r) * (z r j : ℝ)|
          ≤ ∑ r : Fin d, |(t' r - t r) * (z r j : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ r : Fin d, |t' r - t r| * |(z r j : ℝ)| := by
            refine Finset.sum_congr rfl fun r _ ↦ abs_mul _ _
        _ ≤ ∑ r : Fin d, (gap / M) * |(z r j : ℝ)| := by
            refine Finset.sum_le_sum fun r _ ↦ ?_
            have hr : |t' r - t r| ≤ ‖t' - t‖ := norm_le_pi_norm (t' - t) r
            exact mul_le_mul_of_nonneg_right (hr.trans (le_of_lt hnorm_lt)) (abs_nonneg _)
        _ = (gap / M) * ∑ r : Fin d, |(z r j : ℝ)| := (Finset.mul_sum _ _ _).symm
        _ ≤ (gap / M) * ∑ r : Fin d, ∑ l : Fin m, |(z r l : ℝ)| := by
            refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (div_pos hgap_pos hM_pos))
            refine Finset.sum_le_sum fun r _ ↦ ?_
            exact Finset.single_le_sum (fun (l : Fin m) _ ↦ abs_nonneg ((z r l : ℝ)))
              (Finset.mem_univ j)
        _ = (gap / M) * (M - 1) := by dsimp [M]; ring
    have hstrict : (gap / M) * (M - 1) < gap := by
      have : (gap / M) * M = gap := div_mul_cancel₀ gap (ne_of_gt hM_pos)
      linarith [div_pos hgap_pos hM_pos]
    calc
      |u' j| ≤ |u j| + |∑ r : Fin d, (t' r - t r) * (z r j : ℝ)| := abs_add_le _ _
      _ < |u j| + gap := (add_lt_add_iff_left (|u j|)).mpr (lt_of_le_of_lt hdiff hstrict)
      _ ≤ ρ := by linarith
  · dsimp [u']
    simp_rw [mul_add, Finset.sum_add_distrib, ← htu s]
    have hdelta : (∑ j : Fin m, (C s j : ℝ) * ∑ r : Fin d, (t' r - t r) * (z r j : ℝ)) =
        t' s - t s := by
      calc
        (∑ j : Fin m, (C s j : ℝ) * ∑ r : Fin d, (t' r - t r) * (z r j : ℝ))
          = ∑ r : Fin d, (t' r - t r) * (∑ j : Fin m, (C s j : ℝ) * (z r j : ℝ)) := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        _ = ∑ r : Fin d, (t' r - t r) * (if s = r then (1 : ℝ) else 0) := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            congr 1
            have hzr := congrArg (fun f ↦ (f s : ℝ)) (hz r)
            simpa [intMatVec, Pi.single_apply] using hzr
        _ = t' s - t s := by simp
    rw [hdelta]; ring

lemma exists_functional_attaining_support {d m : ℕ} (hd : 0 < d) {ρ : ℝ} (hρ : 0 < ρ)
    {C : Fin d → Fin m → ℤ} (hsurj : Function.Surjective (intMatVec C))
    {t : Fin d → ℝ} (hclosed : t ∈ closedZonotope ρ C) (hnot_open : t ∉ openZonotope ρ C) :
    ∃ α : Fin d → ℝ, (∃ s : Fin d, α s ≠ 0) ∧
      (∑ s : Fin d, α s * t s) = ρ * ∑ j : Fin m, |∑ s : Fin d, α s * (C s j : ℝ)| := by
  obtain ⟨f, hf⟩ := geometric_hahn_banach_point_open (convex_openZonotope ρ C)
    (isOpen_openZonotope_of_surjective hd hρ hsurj) hnot_open
  let α : Fin d → ℝ := fun s ↦ -f (Pi.single s 1)
  have hf_eq : ∀ y : Fin d → ℝ, -f y = ∑ s : Fin d, α s * y s := by
    intro y
    have hy : y = ∑ s : Fin d, y s • (Pi.single s (1 : ℝ)) := by
      ext s; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hy]
    rw [map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [map_smul, smul_eq_mul]
    dsimp [α]; ring
  have hsep : ∀ b ∈ openZonotope ρ C, (∑ s : Fin d, α s * b s) < ∑ s : Fin d, α s * t s := by
    intro b hb
    have hlt := hf b hb
    have h1 := hf_eq b
    have h2 := hf_eq t
    linarith
  have h0_open : (0 : Fin d → ℝ) ∈ openZonotope ρ C :=
    ⟨0, fun _ ↦ by simpa using hρ, fun _ ↦ by simp⟩
  have hpos_t : 0 < ∑ s : Fin d, α s * t s := by
    have h := hsep 0 h0_open
    simpa using h
  have hα_nz : ∃ s : Fin d, α s ≠ 0 := by
    by_contra hall
    push Not at hall
    simp [hall] at hpos_t
  refine ⟨α, hα_nz, le_antisymm ?_ ?_⟩
  · rcases hclosed with ⟨u, hu, htu⟩
    calc
      ∑ s : Fin d, α s * t s
        = ∑ j : Fin m, (∑ s : Fin d, α s * (C s j : ℝ)) * u j := by
          simp_rw [htu, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
      _ ≤ ∑ j : Fin m, |(∑ s : Fin d, α s * (C s j : ℝ)) * u j| :=
          Finset.sum_le_sum fun j _ ↦ le_abs_self _
      _ = ∑ j : Fin m, |∑ s : Fin d, α s * (C s j : ℝ)| * |u j| :=
          Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
      _ ≤ ∑ j : Fin m, |∑ s : Fin d, α s * (C s j : ℝ)| * ρ :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hu j) (abs_nonneg _)
      _ = ρ * ∑ j : Fin m, |∑ s : Fin d, α s * (C s j : ℝ)| := by
          rw [← Finset.sum_mul, mul_comm]
  · let S : ℝ := ∑ j : Fin m, |∑ s : Fin d, α s * (C s j : ℝ)|
    have hS_pos : 0 < S := by
      by_contra hSle
      have hS0 : S = 0 := le_antisymm (not_lt.mp hSle) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      rcases hclosed with ⟨u, hu, htu⟩
      have hle : (∑ s : Fin d, α s * t s) ≤ ρ * S := by
        calc
          ∑ s : Fin d, α s * t s
            = ∑ j : Fin m, (∑ s : Fin d, α s * (C s j : ℝ)) * u j := by
              simp_rw [htu, Finset.mul_sum, Finset.sum_mul]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
          _ ≤ ∑ j : Fin m, |∑ s : Fin d, α s * (C s j : ℝ)| * ρ := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              calc
                (∑ s : Fin d, α s * (C s j : ℝ)) * u j
                  ≤ |(∑ s : Fin d, α s * (C s j : ℝ)) * u j| := le_abs_self _
                _ = |∑ s : Fin d, α s * (C s j : ℝ)| * |u j| := abs_mul _ _
                _ ≤ |∑ s : Fin d, α s * (C s j : ℝ)| * ρ :=
                    mul_le_mul_of_nonneg_left (hu j) (abs_nonneg _)
          _ = ρ * S := by dsimp [S]; rw [← Finset.sum_mul, mul_comm]
      rw [hS0, mul_zero] at hle
      linarith
    by_contra hlt
    push Not at hlt
    let ε : ℝ := min (ρ / 2) ((ρ * S - ∑ s : Fin d, α s * t s) / (2 * S))
    have hε_pos : 0 < ε := lt_min (by linarith) (div_pos (by linarith) (by linarith))
    have hε_lt_ρ : ε < ρ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    let u_ε : Fin m → ℝ := fun j ↦
      (ρ - ε) * (if 0 ≤ ∑ s : Fin d, α s * (C s j : ℝ) then 1 else -1)
    let b_ε : Fin d → ℝ := fun s ↦ ∑ j : Fin m, (C s j : ℝ) * u_ε j
    have hb_open : b_ε ∈ openZonotope ρ C := by
      refine ⟨u_ε, fun j ↦ ?_, fun _ ↦ rfl⟩
      dsimp [u_ε]
      rw [abs_mul, abs_of_pos (by linarith)]
      split_ifs <;> simp <;> linarith
    have hb_dot : (∑ s : Fin d, α s * b_ε s) = (ρ - ε) * S := by
      dsimp [b_ε, S]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      calc
        ∑ j : Fin m, ∑ s : Fin d, α s * ((C s j : ℝ) * u_ε j)
          = ∑ j : Fin m, (∑ s : Fin d, α s * (C s j : ℝ)) * u_ε j :=
            Finset.sum_congr rfl fun j _ ↦ by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun s _ ↦ by ring
        _ = ∑ j : Fin m, (ρ - ε) * |∑ s : Fin d, α s * (C s j : ℝ)| := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            dsimp [u_ε]
            split_ifs with hnn
            · rw [abs_of_nonneg hnn]; ring
            · push Not at hnn; rw [abs_of_neg hnn]; ring
    have h1 := hsep b_ε hb_open
    rw [hb_dot] at h1
    have hε_le : ε ≤ (ρ * S - ∑ s : Fin d, α s * t s) / (2 * S) := min_le_right _ _
    have h2 : ε * (2 * S) ≤ ρ * S - ∑ s : Fin d, α s * t s :=
      (le_div_iff₀ (by linarith : 0 < 2 * S)).mp hε_le
    nlinarith

lemma tight_iff_attaining_support {d m : ℕ} {ρ : ℝ} {C : Fin d → Fin m → ℤ}
    {t : Fin d → ℝ} {u : Fin m → ℝ} (_hρ0 : 0 ≤ ρ)
    (hu : ∀ j : Fin m, |u j| ≤ ρ)
    (htu : ∀ s : Fin d, t s = ∑ j : Fin m, (C s j : ℝ) * u j)
    (α : Fin d → ℝ) :
    ((∑ s : Fin d, α s * t s) = ρ * ∑ j : Fin m, |∑ s : Fin d, α s * (C s j : ℝ)|) ↔
      (∀ j : Fin m, (∑ s : Fin d, α s * (C s j : ℝ)) * u j =
        ρ * |∑ s : Fin d, α s * (C s j : ℝ)|) := by
  have hsum_eq : (∑ s : Fin d, α s * t s) =
      ∑ j : Fin m, (∑ s : Fin d, α s * (C s j : ℝ)) * u j := by
    simp_rw [htu, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
  have hterm_le : ∀ j : Fin m,
      (∑ s : Fin d, α s * (C s j : ℝ)) * u j ≤ ρ * |∑ s : Fin d, α s * (C s j : ℝ)| := by
    intro j
    calc
      (∑ s : Fin d, α s * (C s j : ℝ)) * u j
        ≤ |(∑ s : Fin d, α s * (C s j : ℝ)) * u j| := le_abs_self _
      _ = |∑ s : Fin d, α s * (C s j : ℝ)| * |u j| := abs_mul _ _
      _ ≤ |∑ s : Fin d, α s * (C s j : ℝ)| * ρ :=
          mul_le_mul_of_nonneg_left (hu j) (abs_nonneg _)
      _ = ρ * |∑ s : Fin d, α s * (C s j : ℝ)| := mul_comm _ _
  constructor
  · intro heq j
    rw [hsum_eq, Finset.mul_sum] at heq
    have hdiff0 : (∑ l : Fin m,
        (ρ * |∑ s : Fin d, α s * (C s l : ℝ)| -
          (∑ s : Fin d, α s * (C s l : ℝ)) * u l)) = 0 := by
      rw [Finset.sum_sub_distrib, heq, sub_self]
    have hnn : ∀ l ∈ (Finset.univ : Finset (Fin m)),
        0 ≤ ρ * |∑ s : Fin d, α s * (C s l : ℝ)| -
          (∑ s : Fin d, α s * (C s l : ℝ)) * u l := fun l _ ↦ sub_nonneg.mpr (hterm_le l)
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hdiff0 j (Finset.mem_univ j)
    linarith
  · intro hall
    rw [hsum_eq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ hall j

/-- Reusable one-step orthogonal gift-wrapping tilt in `ℝ^3`. -/
lemma gift_wrap_tilt_step {n : ℕ} {ρ : ℝ} {C : Fin 3 → Fin n → ℤ} {u : Fin n → ℝ}
    {α β : Fin 3 → ℝ} (hα_nz : ∃ s : Fin 3, α s ≠ 0)
    (horth : (∑ s : Fin 3, α s * β s) = 0)
    (htight : ∀ j : Fin n,
      (∑ s : Fin 3, α s * (C s j : ℝ)) * u j = ρ * |∑ s : Fin 3, α s * (C s j : ℝ)|)
    (S : Finset (Fin n))
    (hS_out : ∀ j : Fin n, j ∉ S →
      (∑ s : Fin 3, α s * (C s j : ℝ)) = 0 ∧ (∑ s : Fin 3, β s * (C s j : ℝ)) = 0)
    (hS_hit : ∃ j ∈ S, (∑ s : Fin 3, β s * (C s j : ℝ)) ≠ 0) :
    ∃ a ∈ S, ∃ α' : Fin 3 → ℝ,
      (∃ s : Fin 3, α' s ≠ 0) ∧
      (∀ j : Fin n,
        (∑ s : Fin 3, α' s * (C s j : ℝ)) * u j = ρ * |∑ s : Fin 3, α' s * (C s j : ℝ)|) ∧
      (∀ j : Fin n, j ∉ S → (∑ s : Fin 3, α' s * (C s j : ℝ)) = 0) ∧
      (∑ s : Fin 3, α' s * (C s a : ℝ)) = 0 := by
  by_cases h_already : ∃ a ∈ S, (∑ s : Fin 3, α s * (C s a : ℝ)) = 0
  · rcases h_already with ⟨a, haS, ha0⟩
    exact ⟨a, haS, α, hα_nz, htight, fun j hj ↦ (hS_out j hj).1, ha0⟩
  · push Not at h_already
    rcases hS_hit with ⟨j₀, hj₀S, hβj₀⟩
    have hαj₀ : (∑ s : Fin 3, α s * (C s j₀ : ℝ)) ≠ 0 := h_already j₀ hj₀S
    let sgn : ℝ := if 0 < (∑ s : Fin 3, β s * (C s j₀ : ℝ)) /
        (∑ s : Fin 3, α s * (C s j₀ : ℝ)) then 1 else -1
    let β' : Fin 3 → ℝ := fun s ↦ sgn * β s
    have hβ'j₀_pos : 0 < (∑ s : Fin 3, β' s * (C s j₀ : ℝ)) /
        (∑ s : Fin 3, α s * (C s j₀ : ℝ)) := by
      have hquot_nz : (∑ s : Fin 3, β s * (C s j₀ : ℝ)) /
          (∑ s : Fin 3, α s * (C s j₀ : ℝ)) ≠ 0 := div_ne_zero hβj₀ hαj₀
      have hmul : (∑ s : Fin 3, β' s * (C s j₀ : ℝ)) =
          sgn * (∑ s : Fin 3, β s * (C s j₀ : ℝ)) := by
        dsimp [β']; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ by ring
      rw [hmul, mul_div_assoc]
      dsimp [sgn]
      split_ifs with hpos
      · linarith
      · have hneg : (∑ s : Fin 3, β s * (C s j₀ : ℝ)) /
            (∑ s : Fin 3, α s * (C s j₀ : ℝ)) < 0 := lt_of_le_of_ne (not_lt.mp hpos) hquot_nz
        linarith
    let Spos : Finset (Fin n) := S.filter fun j ↦
      0 < (∑ s : Fin 3, β' s * (C s j : ℝ)) / (∑ s : Fin 3, α s * (C s j : ℝ))
    have hSpos_ne : Spos.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨hj₀S, hβ'j₀_pos⟩⟩
    obtain ⟨a, ha_mem, ha_min⟩ := Spos.exists_min_image
      (fun j ↦ (∑ s : Fin 3, α s * (C s j : ℝ)) / (∑ s : Fin 3, β' s * (C s j : ℝ))) hSpos_ne
    have haS : a ∈ S := (Finset.mem_filter.mp ha_mem).1
    have ha_qpos : 0 < (∑ s : Fin 3, β' s * (C s a : ℝ)) /
        (∑ s : Fin 3, α s * (C s a : ℝ)) := (Finset.mem_filter.mp ha_mem).2
    let τ : ℝ := (∑ s : Fin 3, α s * (C s a : ℝ)) / (∑ s : Fin 3, β' s * (C s a : ℝ))
    have hτ_pos : 0 < τ := by
      dsimp [τ]; rw [← inv_div]; exact inv_pos.mpr ha_qpos
    let α' : Fin 3 → ℝ := fun s ↦ α s - τ * β' s
    have hα'_dot : ∀ j : Fin n, (∑ s : Fin 3, α' s * (C s j : ℝ)) =
        (∑ s : Fin 3, α s * (C s j : ℝ)) - τ * (∑ s : Fin 3, β' s * (C s j : ℝ)) := by
      intro j
      dsimp [α']
      simp_rw [sub_mul, Finset.sum_sub_distrib]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ by ring
    refine ⟨a, haS, α', ?_, ?_, ?_, ?_⟩
    · rcases hα_nz with ⟨s₀, hs₀⟩
      have hsq_pos : 0 < ∑ s : Fin 3, α s ^ 2 :=
        Finset.sum_pos' (fun s _ ↦ sq_nonneg (α s)) ⟨s₀, Finset.mem_univ s₀, sq_pos_of_ne_zero hs₀⟩
      have hdot_pos : 0 < ∑ s : Fin 3, α' s * α s := by
        have : (∑ s : Fin 3, α' s * α s) =
            (∑ s : Fin 3, α s ^ 2) - (τ * sgn) * (∑ s : Fin 3, α s * β s) := by
          dsimp [α', β']
          simp_rw [sub_mul, Finset.sum_sub_distrib]
          congr 1
          · refine Finset.sum_congr rfl fun s _ ↦ by ring
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ ↦ by ring
        rw [this, horth, mul_zero, sub_zero]
        exact hsq_pos
      by_contra hall0
      push Not at hall0
      simp [hall0] at hdot_pos
    · intro j
      by_cases hjS : j ∈ S
      · have hαj : (∑ s : Fin 3, α s * (C s j : ℝ)) ≠ 0 := h_already j hjS
        let qj : ℝ := (∑ s : Fin 3, β' s * (C s j : ℝ)) / (∑ s : Fin 3, α s * (C s j : ℝ))
        have hlam_nn : 0 ≤ 1 - τ * qj := by
          by_cases hqpos : 0 < qj
          · have hj_pos : j ∈ Spos := Finset.mem_filter.mpr ⟨hjS, hqpos⟩
            have hle : τ ≤ (∑ s : Fin 3, α s * (C s j : ℝ)) /
                (∑ s : Fin 3, β' s * (C s j : ℝ)) := ha_min j hj_pos
            have hinv : (∑ s : Fin 3, α s * (C s j : ℝ)) /
                (∑ s : Fin 3, β' s * (C s j : ℝ)) = 1 / qj := by
              dsimp [qj]; rw [one_div, inv_div]
            rw [hinv] at hle
            have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt hqpos)
            rw [one_div_mul_cancel (ne_of_gt hqpos)] at hmul
            linarith
          · have hqle : qj ≤ 0 := not_lt.mp hqpos
            have hnp : τ * qj ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hτ_pos) hqle
            linarith
        have hfactor : (∑ s : Fin 3, α' s * (C s j : ℝ)) =
            (1 - τ * qj) * (∑ s : Fin 3, α s * (C s j : ℝ)) := by
          rw [hα'_dot j]
          dsimp [qj]
          field_simp [hαj]
        rw [hfactor, mul_assoc, htight j, abs_mul, abs_of_nonneg hlam_nn]
        ring
      · rcases hS_out j hjS with ⟨ha0, hb0⟩
        have hb'0 : (∑ s : Fin 3, β' s * (C s j : ℝ)) = 0 := by
          dsimp [β']
          have : (∑ s : Fin 3, sgn * β s * (C s j : ℝ)) =
              sgn * ∑ s : Fin 3, β s * (C s j : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ ↦ by ring
          rw [this, hb0, mul_zero]
        rw [hα'_dot j, ha0, hb'0]
        simp
    · intro j hjS
      rcases hS_out j hjS with ⟨ha0, hb0⟩
      have hb'0 : (∑ s : Fin 3, β' s * (C s j : ℝ)) = 0 := by
        dsimp [β']
        have : (∑ s : Fin 3, sgn * β s * (C s j : ℝ)) =
            sgn * ∑ s : Fin 3, β s * (C s j : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ ↦ by ring
        rw [this, hb0, mul_zero]
      rw [hα'_dot j, ha0, hb'0, mul_zero, sub_self]
    · have hβ'a_nz : (∑ s : Fin 3, β' s * (C s a : ℝ)) ≠ 0 := by
        intro h0
        rw [h0, zero_div] at ha_qpos
        exact lt_irrefl 0 ha_qpos
      rw [hα'_dot a]
      dsimp [τ]
      rw [div_mul_cancel₀ _ hβ'a_nz, sub_self]

lemma baccab_cross3Real (a b α : Fin 3 → ℝ) (s : Fin 3) :
    cross3Real (cross3Real a b) α s =
      (∑ r : Fin 3, α r * a r) * b s - (∑ r : Fin 3, α r * b r) * a s := by
  fin_cases s <;> (dsimp [cross3Real]; simp_rw [Fin.sum_univ_three]; ring)

/-- Gift-wrapping active `2`D facet extraction in `ℝ^3`: from any boundary point
`t^* ∈ closedZonotope ρ C \ openZonotope ρ C` (`0 < ρ`, `intMatVec C` surjective), produces two
columns `a, b : Fin n` with `cross3Int (C · a) (C · b) ≠ 0` and an integer normal
`w = ± cross3Int (C · a) (C · b) ∈ ℤ^3 \ {0}` attaining `w · t^* = ρ ∑_j |w · c_j|`. -/
lemma exists_int_cross_functional_attaining_support {n : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    {C : Fin 3 → Fin n → ℤ} (hsurj : Function.Surjective (intMatVec C))
    {t : Fin 3 → ℝ} (hclosed : t ∈ closedZonotope ρ C) (hnot_open : t ∉ openZonotope ρ C) :
    ∃ (a b : Fin n) (w : Fin 3 → ℤ),
      (∃ s : Fin 3, w s ≠ 0) ∧
      (w = cross3Int (fun s ↦ C s a) (fun s ↦ C s b) ∨
        w = -cross3Int (fun s ↦ C s a) (fun s ↦ C s b)) ∧
      (∑ s : Fin 3, (w s : ℝ) * (C s a : ℝ)) = 0 ∧
      (∑ s : Fin 3, (w s : ℝ) * (C s b : ℝ)) = 0 ∧
      (∑ s : Fin 3, (w s : ℝ) * t s) =
        ρ * ∑ j : Fin n, |∑ s : Fin 3, (w s : ℝ) * (C s j : ℝ)| := by
  obtain ⟨α₀, hα₀_nz, hα₀_eq⟩ :=
    exists_functional_attaining_support (by decide : 0 < 3) hρ hsurj hclosed hnot_open
  rcases hclosed with ⟨u, hu, htu⟩
  have htight₀ := (tight_iff_attaining_support (le_of_lt hρ) hu htu α₀).mp hα₀_eq
  -- Helper: any nonzero vector in `ℝ^3` has nonzero dot product with some column of `C`
  have hspan : ∀ γ : Fin 3 → ℝ, (∃ s : Fin 3, γ s ≠ 0) →
      ∃ j : Fin n, (∑ s : Fin 3, γ s * (C s j : ℝ)) ≠ 0 := by
    intro γ ⟨s₀, hs₀⟩
    rcases hsurj (Pi.single s₀ 1) with ⟨z, hz⟩
    by_contra hall0
    push Not at hall0
    have hsum0 : (∑ j : Fin n, (z j : ℝ) * ∑ s : Fin 3, γ s * (C s j : ℝ)) = 0 := by
      simp [hall0]
    have hsum_γ : (∑ j : Fin n, (z j : ℝ) * ∑ s : Fin 3, γ s * (C s j : ℝ)) = γ s₀ := by
      calc
        (∑ j : Fin n, (z j : ℝ) * ∑ s : Fin 3, γ s * (C s j : ℝ))
          = ∑ s : Fin 3, γ s * ∑ j : Fin n, (C s j : ℝ) * (z j : ℝ) := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        _ = ∑ s : Fin 3, γ s * (if s = s₀ then (1 : ℝ) else 0) := by
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            congr 1
            have hzs := congrArg (fun f ↦ (f s : ℝ)) hz
            simpa [intMatVec, Pi.single_apply] using hzs
        _ = γ s₀ := by simp
    exact hs₀ (hsum_γ.symm.trans hsum0)
  -- Step 1: pick `β₁ ⊥ α₀` nonzero and tilt `α₀` onto a first nonzero column `a`
  let β₁ : Fin 3 → ℝ :=
    if α₀ 0 ≠ 0 ∨ α₀ 1 ≠ 0 then ![-α₀ 1, α₀ 0, 0] else ![0, -α₀ 2, α₀ 1]
  have hβ₁_nz : ∃ s : Fin 3, β₁ s ≠ 0 := by
    dsimp [β₁]
    split_ifs with h01
    · rcases h01 with h0 | h1
      · exact ⟨1, by simpa using h0⟩
      · exact ⟨0, by simpa using h1⟩
    · push Not at h01
      rcases hα₀_nz with ⟨s, hs⟩
      fin_cases s
      · exact (hs h01.1).elim
      · exact (hs h01.2).elim
      · exact ⟨1, by simpa using hs⟩
  have horth₁ : (∑ s : Fin 3, α₀ s * β₁ s) = 0 := by
    dsimp [β₁]
    split_ifs <;> (rw [Fin.sum_univ_three]; simp; ring)
  let S₁ : Finset (Fin n) := Finset.univ.filter fun j ↦ ∃ s : Fin 3, C s j ≠ 0
  have hS₁_out : ∀ j : Fin n, j ∉ S₁ →
      (∑ s : Fin 3, α₀ s * (C s j : ℝ)) = 0 ∧ (∑ s : Fin 3, β₁ s * (C s j : ℝ)) = 0 := by
    intro j hj
    have hc0 : ∀ s : Fin 3, C s j = 0 := by
      simpa [S₁] using hj
    simp [hc0]
  have hS₁_hit : ∃ j ∈ S₁, (∑ s : Fin 3, β₁ s * (C s j : ℝ)) ≠ 0 := by
    rcases hspan β₁ hβ₁_nz with ⟨j, hj_nz⟩
    refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩, hj_nz⟩
    by_contra hall0
    push Not at hall0
    simp [hall0] at hj_nz
  obtain ⟨a, haS₁, α₁, hα₁_nz, htight₁, _, hα₁_ca⟩ :=
    gift_wrap_tilt_step hα₀_nz horth₁ htight₀ S₁ hS₁_out hS₁_hit
  have hca_nz : ∃ s : Fin 3, (C s a : ℝ) ≠ 0 := by
    rcases (Finset.mem_filter.mp haS₁).2 with ⟨s, hs⟩
    exact ⟨s, Int.cast_ne_zero.mpr hs⟩
  -- Step 2: set `β₂ = α₁ × c_a` and tilt `α₁` onto a second non-collinear column `b`
  let caR : Fin 3 → ℝ := fun s ↦ (C s a : ℝ)
  let β₂ : Fin 3 → ℝ := cross3Real α₁ caR
  have hβ₂_nz : ∃ s : Fin 3, β₂ s ≠ 0 :=
    cross3Real_ne_zero_of_orth hα₁_nz hca_nz hα₁_ca
  have horth₂ : (∑ s : Fin 3, α₁ s * β₂ s) = 0 := by
    have h := dot_cross3Real_left α₁ caR
    simpa [β₂, mul_comm] using h
  have hβ₂_ca : (∑ s : Fin 3, β₂ s * caR s) = 0 := dot_cross3Real_right α₁ caR
  let S₂ : Finset (Fin n) := Finset.univ.filter fun j ↦
    ∃ s : Fin 3, cross3Int (fun r ↦ C r a) (fun r ↦ C r j) s ≠ 0
  have hS₂_out : ∀ j : Fin n, j ∉ S₂ →
      (∑ s : Fin 3, α₁ s * (C s j : ℝ)) = 0 ∧ (∑ s : Fin 3, β₂ s * (C s j : ℝ)) = 0 := by
    intro j hj
    have hcr0 : ∀ s : Fin 3, cross3Real caR (fun r ↦ (C r j : ℝ)) s = 0 := by
      have hint : ∀ s : Fin 3, cross3Int (fun r ↦ C r a) (fun r ↦ C r j) s = 0 := by
        simpa [S₂] using hj
      intro s
      have hcast := cross3Int_cast (fun r ↦ C r a) (fun r ↦ C r j) s
      rw [hint s, Int.cast_zero] at hcast
      exact hcast.symm
    rcases hca_nz with ⟨s_a, hs_a⟩
    have hca_sq_pos : 0 < ∑ s : Fin 3, caR s ^ 2 :=
      Finset.sum_pos' (fun s _ ↦ sq_nonneg (caR s))
        ⟨s_a, Finset.mem_univ s_a, sq_pos_of_ne_zero hs_a⟩
    -- By BAC-CAB: `0 = (ca × cj) × ca = (ca · ca) cj - (ca · cj) ca`
    have hcol : ∀ s : Fin 3,
        (∑ r : Fin 3, caR r ^ 2) * (C s j : ℝ) =
          (∑ r : Fin 3, caR r * (C r j : ℝ)) * caR s := by
      intro s
      have hbc := baccab_cross3Real caR (fun r ↦ (C r j : ℝ)) caR s
      have h0 : cross3Real (cross3Real caR (fun r ↦ (C r j : ℝ))) caR s = 0 := by
        have : cross3Real caR (fun r ↦ (C r j : ℝ)) = 0 := funext hcr0
        rw [this]; fin_cases s <;> simp [cross3Real]
      have hsq : (∑ r : Fin 3, caR r * caR r) = ∑ r : Fin 3, caR r ^ 2 :=
        Finset.sum_congr rfl fun r _ ↦ by ring
      rw [h0, hsq] at hbc
      linarith
    have hdot_zero : ∀ γ : Fin 3 → ℝ, (∑ s : Fin 3, γ s * caR s) = 0 →
        (∑ s : Fin 3, γ s * (C s j : ℝ)) = 0 := by
      intro γ hγ
      have hmul : (∑ r : Fin 3, caR r ^ 2) * (∑ s : Fin 3, γ s * (C s j : ℝ)) =
          (∑ r : Fin 3, caR r * (C r j : ℝ)) * (∑ s : Fin 3, γ s * caR s) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        calc
          (∑ r : Fin 3, caR r ^ 2) * (γ s * (C s j : ℝ))
            = γ s * ((∑ r : Fin 3, caR r ^ 2) * (C s j : ℝ)) := by ring
          _ = γ s * ((∑ r : Fin 3, caR r * (C r j : ℝ)) * caR s) := by rw [hcol s]
          _ = (∑ r : Fin 3, caR r * (C r j : ℝ)) * (γ s * caR s) := by ring
      rw [hγ, mul_zero] at hmul
      exact (mul_eq_zero.mp hmul).resolve_left (ne_of_gt hca_sq_pos)
    exact ⟨hdot_zero α₁ hα₁_ca, hdot_zero β₂ hβ₂_ca⟩
  have hS₂_hit : ∃ j ∈ S₂, (∑ s : Fin 3, β₂ s * (C s j : ℝ)) ≠ 0 := by
    rcases hspan β₂ hβ₂_nz with ⟨j, hj_nz⟩
    refine ⟨j, ?_, hj_nz⟩
    by_contra hj_not
    exact hj_nz (hS₂_out j hj_not).2
  obtain ⟨b, hbS₂, α₂, hα₂_nz, htight₂, hα₂_out, hα₂_cb⟩ :=
    gift_wrap_tilt_step hα₁_nz horth₂ htight₁ S₂ hS₂_out hS₂_hit
  have ha_not_S₂ : a ∉ S₂ := by
    simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, Decidable.not_not]
    intro s; fin_cases s <;> (dsimp [cross3Int]; ring)
  have hα₂_ca : (∑ s : Fin 3, α₂ s * caR s) = 0 := hα₂_out a ha_not_S₂
  let w₀ : Fin 3 → ℤ := cross3Int (fun r ↦ C r a) (fun r ↦ C r b)
  let w₀R : Fin 3 → ℝ := fun s ↦ (w₀ s : ℝ)
  have hw₀_nz : ∃ s : Fin 3, w₀ s ≠ 0 := (Finset.mem_filter.mp hbS₂).2
  rcases hw₀_nz with ⟨s_w, hs_w⟩
  have hw₀R_sq_pos : 0 < ∑ s : Fin 3, w₀R s ^ 2 :=
    Finset.sum_pos' (fun s _ ↦ sq_nonneg (w₀R s))
      ⟨s_w, Finset.mem_univ s_w, sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hs_w)⟩
  have hw₀_cross_α₂ : cross3Real w₀R α₂ = 0 := by
    ext s
    have hcast : w₀R = cross3Real caR (fun r ↦ (C r b : ℝ)) :=
      funext fun r ↦ cross3Int_cast (fun i ↦ C i a) (fun i ↦ C i b) r
    rw [hcast, baccab_cross3Real, hα₂_ca, hα₂_cb]
    simp
  let c_sc : ℝ := (∑ r : Fin 3, w₀R r * α₂ r) / (∑ r : Fin 3, w₀R r ^ 2)
  have hα₂_prop : ∀ s : Fin 3, α₂ s = c_sc * w₀R s := by
    intro s
    have hbc := baccab_cross3Real w₀R α₂ w₀R s
    rw [hw₀_cross_α₂] at hbc
    have h0 : cross3Real (0 : Fin 3 → ℝ) w₀R s = 0 := by
      fin_cases s <;> simp [cross3Real]
    rw [h0] at hbc
    have hsq : (∑ r : Fin 3, w₀R r * w₀R r) = ∑ r : Fin 3, w₀R r ^ 2 :=
      Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hsq] at hbc
    dsimp [c_sc]
    rw [div_mul_eq_mul_div, eq_div_iff (ne_of_gt hw₀R_sq_pos)]
    linarith
  have hc_sc_nz : c_sc ≠ 0 := by
    rcases hα₂_nz with ⟨s₀, hs₀⟩
    intro h0
    apply hs₀
    rw [hα₂_prop s₀, h0, zero_mul]
  let w : Fin 3 → ℤ := if 0 < c_sc then w₀ else -w₀
  have hw_prop : ∀ s : Fin 3, α₂ s = |c_sc| * (w s : ℝ) := by
    intro s
    rw [hα₂_prop s]
    dsimp [w, w₀R]
    split_ifs with hpos
    · rw [abs_of_pos hpos]
    · have hneg : c_sc < 0 := lt_of_le_of_ne (not_lt.mp hpos) hc_sc_nz
      have hneg_w : (-w₀) s = -(w₀ s) := rfl
      rw [abs_of_neg hneg, hneg_w]; push_cast; ring
  have hα₂_eq := (tight_iff_attaining_support (le_of_lt hρ) hu htu α₂).mpr htight₂
  have habs_pos : 0 < |c_sc| := abs_pos.mpr hc_sc_nz
  refine ⟨a, b, w, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨s_w, ?_⟩
    dsimp [w]; split_ifs <;> simp [hs_w]
  · dsimp [w]; split_ifs with hpos
    · exact Or.inl rfl
    · exact Or.inr rfl
  · dsimp [w]
    split_ifs
    · exact_mod_cast dot_cross3Int_left (fun r ↦ C r a) (fun r ↦ C r b)
    · have h := dot_cross3Int_left (fun r ↦ C r a) (fun r ↦ C r b)
      have h0 : (∑ s : Fin 3, (w₀ s : ℝ) * (C s a : ℝ)) = 0 := by exact_mod_cast h
      calc
        (∑ s : Fin 3, (((-w₀) s : ℤ) : ℝ) * (C s a : ℝ))
          = -(∑ s : Fin 3, (w₀ s : ℝ) * (C s a : ℝ)) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun s _ ↦ by
              have hw_s : (-w₀) s = -(w₀ s) := rfl
              rw [hw_s]; push_cast; ring
        _ = 0 := by rw [h0, neg_zero]
  · dsimp [w]
    split_ifs
    · exact_mod_cast dot_cross3Int_right (fun r ↦ C r a) (fun r ↦ C r b)
    · have h := dot_cross3Int_right (fun r ↦ C r a) (fun r ↦ C r b)
      have h0 : (∑ s : Fin 3, (w₀ s : ℝ) * (C s b : ℝ)) = 0 := by exact_mod_cast h
      calc
        (∑ s : Fin 3, (((-w₀) s : ℤ) : ℝ) * (C s b : ℝ))
          = -(∑ s : Fin 3, (w₀ s : ℝ) * (C s b : ℝ)) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun s _ ↦ by
              have hw_s : (-w₀) s = -(w₀ s) := rfl
              rw [hw_s]; push_cast; ring
        _ = 0 := by rw [h0, neg_zero]
  · have hlhs : (∑ s : Fin 3, α₂ s * t s) = |c_sc| * ∑ s : Fin 3, (w s : ℝ) * t s := by
      simp_rw [hw_prop, mul_assoc]
      rw [← Finset.mul_sum]
    have hrhs : (∑ j : Fin n, |∑ s : Fin 3, α₂ s * (C s j : ℝ)|) =
        |c_sc| * ∑ j : Fin n, |∑ s : Fin 3, (w s : ℝ) * (C s j : ℝ)| := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have : (∑ s : Fin 3, α₂ s * (C s j : ℝ)) =
          |c_sc| * ∑ s : Fin 3, (w s : ℝ) * (C s j : ℝ) := by
        simp_rw [hw_prop, mul_assoc]
        rw [← Finset.mul_sum]
      rw [this, abs_mul, abs_of_pos habs_pos]
    rw [hlhs, hrhs] at hα₂_eq
    nlinarith

lemma neg_mem_fullParityCoset {d m : ℕ} {C : Fin d → Fin m → ℤ} {t : Fin d → ℝ}
    (ht : t ∈ fullParityCoset C) : (-t) ∈ fullParityCoset C := by
  rcases ht with ⟨w, htw⟩
  refine ⟨fun s ↦ -zonotopeParity C s - w s, fun s ↦ ?_⟩
  change -(t s) = _
  rw [htw s]; push_cast; ring

lemma neg_mem_closedZonotope {d m : ℕ} {ρ : ℝ} {C : Fin d → Fin m → ℤ} {t : Fin d → ℝ}
    (ht : t ∈ closedZonotope ρ C) : (-t) ∈ closedZonotope ρ C := by
  rcases ht with ⟨u, hu, htu⟩
  refine ⟨fun j ↦ -u j, fun j ↦ by simpa using hu j, fun s ↦ ?_⟩
  change -(t s) = _
  rw [htu s, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- **`3`D Zonotope Active Facet Normal Form Theorem**:
Given a surjective character matrix `C : Fin 3 → Fin n → ℤ` with no unit columns (`not_unit`),
`0 < ρ < 1`, `fullParityCoset C ∩ openZonotope ρ C = ∅`, and a parity-coset boundary point
`t₀ ∈ fullParityCoset C ∩ closedZonotope ρ C`, applying a `GL_3(ℤ)` row-basis change and column
sign flips produces `C₁ : Fin 3 → Fin n → ℤ` and an integer vector `t₁ : Fin 3 → ℤ` such that:
1. `Function.Surjective (intMatVec C₁)` and `C₁` has no unit columns,
2. `fullParityCoset C₁ ∩ openZonotope ρ C₁ = ∅`,
3. `(fun s ↦ (t₁ s : ℝ)) ∈ fullParityCoset C₁ ∩ closedZonotope ρ C₁`,
4. `∀ j : Fin n, 0 ≤ C₁ 0 j`, with `2` columns having `1 ≤ C₁ 0 j`, and `∃ z, ∑ j, C₁ 0 j * z j = 1`,
5. Two tangential columns `a ≠ b` satisfy `C₁ 0 a = 0`, `C₁ 0 b = 0`, and
   `det2Int (fun r ↦ C₁ r.succ a) (fun r ↦ C₁ r.succ b) ≠ 0`,
6. Setting `N := ∑ j : Fin n, C₁ 0 j` and `k := t₁ 0`, we have `0 < k`, `k < N`,
   `2 ∣ (N - k)`, and `ρ = (k : ℝ) / (N : ℝ)`. -/
theorem exists_active_facet_normal_form_3d {n : ℕ} {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_lt1 : ρ < 1)
    {C : Fin 3 → Fin n → ℤ} (hsurj : Function.Surjective (intMatVec C))
    (hnot_unit : ∀ j : Fin n,
      ¬ ∃ μ : Fin 3 → ℚ, ∀ l : Fin n,
        (∑ s : Fin 3, μ s * (C s l : ℚ)) = if l = j then 1 else 0)
    (hdisj : fullParityCoset C ∩ openZonotope ρ C = ∅)
    {t₀ : Fin 3 → ℝ} (ht₀_cos : t₀ ∈ fullParityCoset C) (ht₀_cl : t₀ ∈ closedZonotope ρ C) :
    ∃ (C₁ : Fin 3 → Fin n → ℤ) (t₁ : Fin 3 → ℤ) (a b : Fin n),
      Function.Surjective (intMatVec C₁) ∧
      (∀ j : Fin n,
        ¬ ∃ μ : Fin 3 → ℚ, ∀ l : Fin n,
          (∑ s : Fin 3, μ s * (C₁ s l : ℚ)) = if l = j then 1 else 0) ∧
      fullParityCoset C₁ ∩ openZonotope ρ C₁ = ∅ ∧
      (fun s ↦ (t₁ s : ℝ)) ∈ fullParityCoset C₁ ∧
      (fun s ↦ (t₁ s : ℝ)) ∈ closedZonotope ρ C₁ ∧
      (∀ j : Fin n, 0 ≤ C₁ 0 j) ∧
      (∃ j₁ j₂ : Fin n, j₁ ≠ j₂ ∧ 1 ≤ C₁ 0 j₁ ∧ 1 ≤ C₁ 0 j₂) ∧
      (∃ z : Fin n → ℤ, (∑ j : Fin n, C₁ 0 j * z j) = 1) ∧
      a ≠ b ∧ C₁ 0 a = 0 ∧ C₁ 0 b = 0 ∧
      det2Int (fun r ↦ C₁ r.succ a) (fun r ↦ C₁ r.succ b) ≠ 0 ∧
      0 < t₁ 0 ∧ t₁ 0 < (∑ j : Fin n, C₁ 0 j) ∧
      2 ∣ ((∑ j : Fin n, C₁ 0 j) - t₁ 0) ∧
      ρ = (t₁ 0 : ℝ) / ((∑ j : Fin n, C₁ 0 j : ℤ) : ℝ) := by
  have ht₀_not_open : t₀ ∉ openZonotope ρ C := by
    intro hopen
    have hmem : t₀ ∈ fullParityCoset C ∩ openZonotope ρ C := ⟨ht₀_cos, hopen⟩
    rw [hdisj] at hmem; exact hmem
  obtain ⟨a, b, w, hw_nz, hw_cr, hwa, hwb, hwt⟩ :=
    exists_int_cross_functional_attaining_support hρ_pos hsurj ht₀_cl ht₀_not_open
  have hab_ne : a ≠ b := by
    intro hab; subst hab
    rcases hw_nz with ⟨s₀, hs₀⟩
    have hself : cross3Int (fun s ↦ C s a) (fun s ↦ C s a) s₀ = 0 := by
      fin_cases s₀ <;> (dsimp [cross3Int]; ring)
    rcases hw_cr with h | h
    · rw [h] at hs₀; exact hs₀ hself
    · rw [h] at hs₀; apply hs₀
      change -(cross3Int (fun s ↦ C s a) (fun s ↦ C s a) s₀) = 0
      rw [hself, neg_zero]
  -- Saturated rank-2 kernel `K_w = {y ∈ ℤ^3 | w · y = 0}`
  let Kw : Submodule ℤ (Fin 3 → ℤ) :=
    { carrier := {y | (∑ s : Fin 3, w s * y s) = 0}
      add_mem' := fun {x y} hx hy ↦ by
        change (∑ s : Fin 3, w s * (x s + y s)) = 0
        have hx' : (∑ s : Fin 3, w s * x s) = 0 := hx
        have hy' : (∑ s : Fin 3, w s * y s) = 0 := hy
        simp_rw [mul_add, Finset.sum_add_distrib]
        rw [hx', hy', add_zero]
      zero_mem' := by simp
      smul_mem' := fun c x hx ↦ by
        change (∑ s : Fin 3, w s * (c * x s)) = 0
        have : (∑ s : Fin 3, w s * (c * x s)) = c * ∑ s : Fin 3, w s * x s := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ by ring
        rw [this, hx, mul_zero] }
  have hKw_sat : IsSaturatedIntSubmodule Kw := by
    intro m y hm hmy
    change (∑ s : Fin 3, w s * y s) = 0
    have h1 : m * ∑ s : Fin 3, w s * y s = 0 := by
      have : (∑ s : Fin 3, w s * (m * y s)) = m * ∑ s : Fin 3, w s * y s := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ by ring
      rw [← this]; exact hmy
    exact (mul_eq_zero.mp h1).resolve_left hm
  obtain ⟨k₀, hk₀3, bM₀, hKw_eq⟩ := exists_basis_of_saturated Kw hKw_sat
  have hca_Kw : (fun s ↦ C s a) ∈ Kw := by exact_mod_cast hwa
  have hcb_Kw : (fun s ↦ C s b) ∈ Kw := by exact_mod_cast hwb
  have hk₀_lt3 : k₀ < 3 := by
    by_contra hge
    have hk3 : k₀ = 3 := by omega
    subst hk3
    have hw_not_Kw : w ∉ Kw := by
      rcases hw_nz with ⟨s₀, hs₀⟩
      change (∑ s : Fin 3, w s * w s) ≠ 0
      have hpos : 0 < ∑ s : Fin 3, w s ^ 2 :=
        Finset.sum_pos' (fun s _ ↦ sq_nonneg (w s))
          ⟨s₀, Finset.mem_univ s₀, sq_pos_of_ne_zero hs₀⟩
      have heq : (∑ s : Fin 3, w s * w s) = ∑ s : Fin 3, w s ^ 2 :=
        Finset.sum_congr rfl fun s _ ↦ by ring
      rw [heq]; omega
    apply hw_not_Kw
    rw [hKw_eq]
    have hrange : Set.range (fun r : Fin 3 ↦ bM₀ (Fin.castLE (le_refl 3) r)) = Set.range bM₀ := by
      ext y; simp
    rw [hrange, Basis.span_eq]
    trivial
  have hk₀_eq2 : k₀ = 2 := by
    have hcr_nz : ∃ s₀ : Fin 3, cross3Int (fun r ↦ C r a) (fun r ↦ C r b) s₀ ≠ 0 := by
      rcases hw_nz with ⟨s₀, hs₀⟩
      refine ⟨s₀, ?_⟩
      rcases hw_cr with h | h
      · rwa [← h]
      · intro h0; apply hs₀; rw [h]; simp [h0]
    by_contra hne2
    have hk01 : k₀ = 0 ∨ k₀ = 1 := by omega
    rcases hk01 with rfl | rfl
    · have hempty : Set.range (fun r : Fin 0 ↦ bM₀ (Fin.castLE hk₀3 r)) = ∅ :=
        Set.eq_empty_of_forall_notMem fun _ ⟨r, _⟩ ↦ Fin.elim0 r
      rw [hempty, Submodule.span_empty] at hKw_eq
      rw [hKw_eq, Submodule.mem_bot] at hca_Kw
      rcases hcr_nz with ⟨s₀, hs₀⟩
      apply hs₀
      have h0 : ∀ r : Fin 3, C r a = 0 := fun r ↦ congrArg (fun f ↦ f r) hca_Kw
      fin_cases s₀ <;> simp [cross3Int, h0]
    · have hsing : Set.range (fun r : Fin 1 ↦ bM₀ (Fin.castLE hk₀3 r)) = {bM₀ 0} := by
        ext y; simp only [Set.mem_range, Set.mem_singleton_iff]
        constructor
        · rintro ⟨r, rfl⟩; congr 1; ext; fin_cases r; rfl
        · rintro rfl; exact ⟨0, congrArg bM₀ (by ext; rfl)⟩
      rw [hsing] at hKw_eq
      rw [hKw_eq, Submodule.mem_span_singleton] at hca_Kw hcb_Kw
      rcases hca_Kw with ⟨ma, hma⟩
      rcases hcb_Kw with ⟨mb, hmb⟩
      rcases hcr_nz with ⟨s₀, hs₀⟩
      apply hs₀
      have ha_eq : ∀ r : Fin 3, C r a = ma * bM₀ 0 r :=
        fun r ↦ (congrArg (fun f ↦ f r) hma).symm
      have hb_eq : ∀ r : Fin 3, C r b = mb * bM₀ 0 r :=
        fun r ↦ (congrArg (fun f ↦ f r) hmb).symm
      fin_cases s₀ <;> (dsimp [cross3Int]; simp only [ha_eq, hb_eq]; ring)
  subst hk₀_eq2
  have hbM₀_0 : (∑ s : Fin 3, w s * bM₀ 0 s) = 0 := by
    have h : bM₀ 0 ∈ Kw := by
      rw [hKw_eq]; exact Submodule.subset_span ⟨⟨0, by decide⟩, congrArg bM₀ (by ext; rfl)⟩
    exact h
  have hbM₀_1 : (∑ s : Fin 3, w s * bM₀ 1 s) = 0 := by
    have h : bM₀ 1 ∈ Kw := by
      rw [hKw_eq]; exact Submodule.subset_span ⟨⟨1, by decide⟩, congrArg bM₀ (by ext; rfl)⟩
    exact h
  let bM : Basis (Fin 3) ℤ (Fin 3 → ℤ) := bM₀.reindex (Equiv.swap (0 : Fin 3) (2 : Fin 3))
  have hbM_1 : (∑ s : Fin 3, w s * bM 1 s) = 0 := by
    have hsw : (Equiv.swap (0 : Fin 3) (2 : Fin 3)) 1 = 1 := by decide
    have : bM 1 = bM₀ 1 := by simp [bM, hsw]
    rwa [this]
  have hbM_2 : (∑ s : Fin 3, w s * bM 2 s) = 0 := by
    have : bM 2 = bM₀ 0 := by simp [bM]
    rwa [this]
  let D_w : ℤ := ∑ s : Fin 3, w s * bM 0 s
  have hw_dot_int : ∀ y : Fin 3 → ℤ, (∑ s : Fin 3, w s * y s) = bM.repr y 0 * D_w := by
    intro y
    have hy : ∀ s : Fin 3, y s = ∑ r : Fin 3, bM.repr y r * bM r s := by
      intro s
      have h := congrArg (fun f ↦ f s) (bM.sum_repr y).symm
      simpa [Finset.sum_apply] using h
    calc
      ∑ s : Fin 3, w s * y s
        = ∑ r : Fin 3, bM.repr y r * (∑ s : Fin 3, w s * bM r s) := by
          simp_rw [hy, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
      _ = bM.repr y 0 * D_w := by
          rw [Fin.sum_univ_three, hbM_1, hbM_2]
          dsimp [D_w]; ring
  have hDw_nz : D_w ≠ 0 := by
    rcases hw_nz with ⟨s₀, hs₀⟩
    intro h0
    have h := hw_dot_int (Pi.single s₀ 1)
    rw [h0, mul_zero] at h
    simp [Pi.single_apply] at h
    exact hs₀ h
  have hw_dot_real : ∀ y : Fin 3 → ℝ,
      (∑ s : Fin 3, (w s : ℝ) * y s) = rowBasisMapReal bM y 0 * (D_w : ℝ) := by
    intro y
    rcases int_basis_dual_identities bM with ⟨_, hBA⟩
    have hy : ∀ s : Fin 3, y s = ∑ r : Fin 3, rowBasisMapReal bM y r * (bM r s : ℝ) := by
      intro s₀
      dsimp [rowBasisMapReal]
      calc
        y s₀ = ∑ s : Fin 3, y s * (if s = s₀ then (1 : ℝ) else 0) := by simp
        _ = ∑ s : Fin 3, y s *
              (∑ r : Fin 3, ((bM.repr (Pi.single s 1) r : ℤ) : ℝ) * (bM r s₀ : ℝ)) := by
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            congr 1; exact_mod_cast (hBA s s₀).symm
        _ = ∑ r : Fin 3, (∑ s : Fin 3, ((bM.repr (Pi.single s 1) r : ℤ) : ℝ) * y s) *
              (bM r s₀ : ℝ) := by
            simp_rw [Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
    calc
      ∑ s : Fin 3, (w s : ℝ) * y s
        = ∑ r : Fin 3, rowBasisMapReal bM y r * (∑ s : Fin 3, (w s : ℝ) * (bM r s : ℝ)) := by
          simp_rw [hy, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
      _ = rowBasisMapReal bM y 0 * (D_w : ℝ) := by
          have h1R : (∑ s : Fin 3, (w s : ℝ) * (bM 1 s : ℝ)) = 0 := by exact_mod_cast hbM_1
          have h2R : (∑ s : Fin 3, (w s : ℝ) * (bM 2 s : ℝ)) = 0 := by exact_mod_cast hbM_2
          rw [Fin.sum_univ_three, h1R, h2R]
          dsimp [D_w]; push_cast; ring
  let Cb : Fin 3 → Fin n → ℤ := rowBasisMatrix bM C
  let ε : Fin n → ℤ := fun j ↦ if Cb 0 j < 0 then -1 else 1
  have hε : ∀ j : Fin n, ε j = 1 ∨ ε j = -1 := by
    intro j; dsimp [ε]; split_ifs <;> simp
  let C₁ : Fin 3 → Fin n → ℤ := signFlipMatrix ε Cb
  have hC₁_nonneg : ∀ j : Fin n, 0 ≤ C₁ 0 j := by
    intro j; dsimp [C₁, signFlipMatrix, ε]; split_ifs <;> omega
  have hC₁_abs : ∀ j : Fin n, (C₁ 0 j : ℝ) = |(Cb 0 j : ℝ)| := by
    intro j
    dsimp [C₁, signFlipMatrix, ε]
    split_ifs with hlt
    · have hltR : (Cb 0 j : ℝ) < 0 := by exact_mod_cast hlt
      rw [abs_of_neg hltR]; push_cast; ring
    · have hnnR : 0 ≤ (Cb 0 j : ℝ) := by exact_mod_cast (not_lt.mp hlt)
      rw [abs_of_nonneg hnnR]; push_cast; ring
  let t_dir : Fin 3 → ℝ := if 0 < D_w then t₀ else -t₀
  have ht_dir_cos : t_dir ∈ fullParityCoset C := by
    dsimp [t_dir]; split_ifs
    · exact ht₀_cos
    · exact neg_mem_fullParityCoset ht₀_cos
  have ht_dir_cl : t_dir ∈ closedZonotope ρ C := by
    dsimp [t_dir]; split_ifs
    · exact ht₀_cl
    · exact neg_mem_closedZonotope ht₀_cl
  let tb : Fin 3 → ℝ := rowBasisMapReal bM t_dir
  have htb_cos : tb ∈ fullParityCoset C₁ := by
    dsimp [C₁, Cb, tb]
    rw [fullParityCoset_signFlipMatrix hε, mem_fullParityCoset_rowBasisMatrix_iff]
    exact ht_dir_cos
  have htb_cl : tb ∈ closedZonotope ρ C₁ := by
    dsimp [C₁, Cb, tb]
    rw [closedZonotope_signFlipMatrix hε, mem_closedZonotope_rowBasisMatrix_iff]
    exact ht_dir_cl
  rcases htb_cos with ⟨wt, hwt_eq⟩
  let t₁ : Fin 3 → ℤ := fun s ↦ zonotopeParity C₁ s + 2 * wt s
  have htb_eq : (fun s ↦ (t₁ s : ℝ)) = tb := funext fun s ↦ (hwt_eq s).symm
  have hsurj₁ : Function.Surjective (intMatVec C₁) :=
    surjective_intMatVec_signFlipMatrix hε (surjective_intMatVec_rowBasisMatrix bM hsurj)
  have hnot_unit₁ : ∀ j : Fin n,
      ¬ ∃ μ : Fin 3 → ℚ, ∀ l : Fin n,
        (∑ s : Fin 3, μ s * (C₁ s l : ℚ)) = if l = j then 1 else 0 :=
    not_unit_signFlipMatrix hε (not_unit_rowBasisMatrix bM hnot_unit)
  have hdisj₁ : fullParityCoset C₁ ∩ openZonotope ρ C₁ = ∅ := by
    dsimp [C₁, Cb]
    rw [fullParityCoset_signFlipMatrix hε, openZonotope_signFlipMatrix hε]
    exact disjoint_openZonotope_rowBasisMatrix bM ρ C hdisj
  -- Verify `tb 0 = ρ * ∑ j, C₁ 0 j`
  have ht₁_zero_eq : (t₁ 0 : ℝ) = ρ * ((∑ j : Fin n, C₁ 0 j : ℤ) : ℝ) := by
    have htb0 : tb 0 * (D_w : ℝ) = (D_w : ℝ) * (ρ * ∑ j : Fin n, (C₁ 0 j : ℝ)) := by
      have hdot_dir : (∑ s : Fin 3, (w s : ℝ) * t_dir s) = tb 0 * (D_w : ℝ) :=
        hw_dot_real t_dir
      have hcol_abs : ∀ j : Fin n,
          |∑ s : Fin 3, (w s : ℝ) * (C s j : ℝ)| = |(D_w : ℝ)| * (C₁ 0 j : ℝ) := by
        intro j
        have hj : (∑ s : Fin 3, (w s : ℝ) * (C s j : ℝ)) = (Cb 0 j : ℝ) * (D_w : ℝ) := by
          have hZ := hw_dot_int (fun s ↦ C s j)
          exact_mod_cast hZ
        rw [hj, abs_mul, hC₁_abs j, mul_comm]
      simp_rw [hcol_abs, ← Finset.mul_sum] at hwt
      rw [← hdot_dir]
      dsimp [t_dir]
      have hDwR_nz : (D_w : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hDw_nz
      split_ifs with hpos
      · have hposR : 0 < (D_w : ℝ) := by exact_mod_cast hpos
        rw [hwt, abs_of_pos hposR]; ring
      · have hnegR : (D_w : ℝ) < 0 := by
          have : D_w < 0 := lt_of_le_of_ne (not_lt.mp hpos) hDw_nz
          exact_mod_cast this
        have hneg_sum : (∑ s : Fin 3, (w s : ℝ) * (-t₀ s)) =
            -(∑ s : Fin 3, (w s : ℝ) * t₀ s) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun s _ ↦ by ring
        change (∑ s : Fin 3, (w s : ℝ) * (-t₀ s)) = _
        rw [hneg_sum, hwt, abs_of_neg hnegR]; ring
    have hDwR_nz : (D_w : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hDw_nz
    have htb0' : tb 0 = ρ * ∑ j : Fin n, (C₁ 0 j : ℝ) := by
      apply mul_left_cancel₀ hDwR_nz
      linarith
    have h1 : (t₁ 0 : ℝ) = tb 0 := congrArg (fun f ↦ f 0) htb_eq
    rw [h1, htb0']; push_cast; rfl
  -- Bezout identity on row `0` of `C₁`
  have hbez : ∃ z : Fin n → ℤ, (∑ j : Fin n, C₁ 0 j * z j) = 1 := by
    rcases hsurj₁ (Pi.single 0 1) with ⟨z, hz⟩
    exact ⟨z, by simpa [intMatVec] using congrArg (fun f ↦ f 0) hz⟩
  -- At least two distinct columns have `1 ≤ C₁ 0 j`
  have htwo_pos : ∃ j₁ j₂ : Fin n, j₁ ≠ j₂ ∧ 1 ≤ C₁ 0 j₁ ∧ 1 ≤ C₁ 0 j₂ := by
    rcases hbez with ⟨z₀, hz₀⟩
    have hex1 : ∃ j₁ : Fin n, 1 ≤ C₁ 0 j₁ := by
      by_contra hall0
      push Not at hall0
      have h0 : ∀ j : Fin n, C₁ 0 j = 0 := fun j ↦ by have := hC₁_nonneg j; have := hall0 j; omega
      simp [h0] at hz₀
    rcases hex1 with ⟨j₁, hj₁⟩
    by_contra hno2
    push Not at hno2
    have hother0 : ∀ l : Fin n, l ≠ j₁ → C₁ 0 l = 0 := by
      intro l hl
      have := hC₁_nonneg l
      have := hno2 j₁ l hl.symm hj₁
      omega
    apply hnot_unit₁ j₁
    have hcj₁_nz : (C₁ 0 j₁ : ℚ) ≠ 0 := by
      exact_mod_cast (by omega : C₁ 0 j₁ ≠ 0)
    refine ⟨![1 / (C₁ 0 j₁ : ℚ), 0, 0], fun l ↦ ?_⟩
    rw [Fin.sum_univ_three]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, zero_mul, add_zero]
    split_ifs with hlj₁
    · subst hlj₁; exact one_div_mul_cancel hcj₁_nz
    · rw [hother0 l hlj₁, Int.cast_zero, mul_zero]
  -- Tangential columns `a` and `b`
  have hCb_a0 : Cb 0 a = 0 := by
    have h := hw_dot_int (fun s ↦ C s a)
    have h0 : (∑ s : Fin 3, w s * C s a) = 0 := hca_Kw
    rw [h0] at h
    exact (mul_eq_zero.mp h.symm).resolve_right hDw_nz
  have hCb_b0 : Cb 0 b = 0 := by
    have h := hw_dot_int (fun s ↦ C s b)
    have h0 : (∑ s : Fin 3, w s * C s b) = 0 := hcb_Kw
    rw [h0] at h
    exact (mul_eq_zero.mp h.symm).resolve_right hDw_nz
  have hε_a : ε a = 1 := by simp [ε, hCb_a0]
  have hε_b : ε b = 1 := by simp [ε, hCb_b0]
  have hC₁_a0 : C₁ 0 a = 0 := by simp [C₁, signFlipMatrix, hCb_a0]
  have hC₁_b0 : C₁ 0 b = 0 := by simp [C₁, signFlipMatrix, hCb_b0]
  have hdet_ab : det2Int (fun r ↦ C₁ r.succ a) (fun r ↦ C₁ r.succ b) ≠ 0 := by
    intro hdet0
    have hca_exp : ∀ s : Fin 3, C s a = C₁ 1 a * bM 1 s + C₁ 2 a * bM 2 s := by
      intro s
      have h := congrArg (fun f ↦ f s) (bM.sum_repr (fun s' ↦ C s' a)).symm
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three] at h
      have h1 : bM.repr (fun s' ↦ C s' a) 0 = 0 := hCb_a0
      have h2 : bM.repr (fun s' ↦ C s' a) 1 = C₁ 1 a := by
        simp [C₁, signFlipMatrix, hε_a, Cb, rowBasisMatrix]
      have h3 : bM.repr (fun s' ↦ C s' a) 2 = C₁ 2 a := by
        simp [C₁, signFlipMatrix, hε_a, Cb, rowBasisMatrix]
      rw [h1, h2, h3] at h; linarith
    have hcb_exp : ∀ s : Fin 3, C s b = C₁ 1 b * bM 1 s + C₁ 2 b * bM 2 s := by
      intro s
      have h := congrArg (fun f ↦ f s) (bM.sum_repr (fun s' ↦ C s' b)).symm
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three] at h
      have h1 : bM.repr (fun s' ↦ C s' b) 0 = 0 := hCb_b0
      have h2 : bM.repr (fun s' ↦ C s' b) 1 = C₁ 1 b := by
        simp [C₁, signFlipMatrix, hε_b, Cb, rowBasisMatrix]
      have h3 : bM.repr (fun s' ↦ C s' b) 2 = C₁ 2 b := by
        simp [C₁, signFlipMatrix, hε_b, Cb, rowBasisMatrix]
      rw [h1, h2, h3] at h; linarith
    have hcr_prop : ∀ s : Fin 3,
        cross3Int (fun r ↦ C r a) (fun r ↦ C r b) s =
          det2Int (fun r ↦ C₁ r.succ a) (fun r ↦ C₁ r.succ b) *
            cross3Int (bM 1) (bM 2) s := by
      intro s
      have ha0 := hca_exp 0; have ha1 := hca_exp 1; have ha2 := hca_exp 2
      have hb0 := hcb_exp 0; have hb1 := hcb_exp 1; have hb2 := hcb_exp 2
      fin_cases s <;>
        (dsimp [cross3Int, det2Int]; simp only [ha0, ha1, ha2, hb0, hb1, hb2]; ring)
    rcases hw_nz with ⟨s₀, hs₀⟩
    apply hs₀
    rcases hw_cr with h | h <;> rw [h]
    · rw [hcr_prop s₀, hdet0, zero_mul]
    · change -(cross3Int (fun r ↦ C r a) (fun r ↦ C r b) s₀) = 0
      rw [hcr_prop s₀, hdet0, zero_mul, neg_zero]
  -- Bounds on `N = ∑ j, C₁ 0 j` and `k = t₁ 0`
  have hN_pos : 0 < ∑ j : Fin n, C₁ 0 j := by
    rcases htwo_pos with ⟨j₁, _, _, hj₁, _⟩
    exact Finset.sum_pos' (fun j _ ↦ hC₁_nonneg j) ⟨j₁, Finset.mem_univ j₁, by omega⟩
  have hNR_pos : (0 : ℝ) < ((∑ j : Fin n, C₁ 0 j : ℤ) : ℝ) := by exact_mod_cast hN_pos
  have hk_pos : 0 < t₁ 0 := by
    have hposR : (0 : ℝ) < (t₁ 0 : ℝ) := by
      rw [ht₁_zero_eq]; exact mul_pos hρ_pos hNR_pos
    exact_mod_cast hposR
  have hk_lt_N : t₁ 0 < ∑ j : Fin n, C₁ 0 j := by
    have hltR : (t₁ 0 : ℝ) < ((∑ j : Fin n, C₁ 0 j : ℤ) : ℝ) := by
      rw [ht₁_zero_eq]
      nlinarith
    exact_mod_cast hltR
  have h2_dvd : 2 ∣ ((∑ j : Fin n, C₁ 0 j) - t₁ 0) := by
    refine ⟨-wt 0, ?_⟩
    dsimp [t₁, zonotopeParity]; ring
  have hρ_formula : ρ = (t₁ 0 : ℝ) / ((∑ j : Fin n, C₁ 0 j : ℤ) : ℝ) := by
    rw [ht₁_zero_eq, mul_div_cancel_right₀ _ (ne_of_gt hNR_pos)]
  refine ⟨C₁, t₁, a, b, hsurj₁, hnot_unit₁, hdisj₁, ?_, ?_, hC₁_nonneg, htwo_pos, hbez,
    hab_ne, hC₁_a0, hC₁_b0, hdet_ab, hk_pos, hk_lt_N, h2_dvd, hρ_formula⟩
  · rw [htb_eq]; exact ⟨wt, hwt_eq⟩
  · rwa [htb_eq]

/-! ### Section 3: Extreme-Point Carathéodory `2`D Parallelogram Tile Reduction -/

/-- Every non-tangential column (`1 ≤ C₁ 0 j`) must attain `u j = ρ` at a boundary point `t₁`
with `t₁ 0 = ρ * ∑ j, C₁ 0 j` and `C₁ 0 j ≥ 0`. -/
lemma nontangential_coeff_eq_rho {n : ℕ} {ρ : ℝ} {C₁ : Fin 3 → Fin n → ℤ} {u : Fin n → ℝ}
    (hnonneg : ∀ j : Fin n, 0 ≤ C₁ 0 j)
    (hu : ∀ j : Fin n, |u j| ≤ ρ)
    (ht0 : (∑ j : Fin n, (C₁ 0 j : ℝ) * u j) = ρ * ∑ j : Fin n, (C₁ 0 j : ℝ))
    {j : Fin n} (hj : 1 ≤ C₁ 0 j) :
    u j = ρ := by
  have hdiff0 : (∑ l : Fin n, (C₁ 0 l : ℝ) * (ρ - u l)) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ht0, ← Finset.sum_mul, mul_comm ρ]
    ring
  have hnn : ∀ l ∈ (Finset.univ : Finset (Fin n)), 0 ≤ (C₁ 0 l : ℝ) * (ρ - u l) := by
    intro l _
    have hc : (0 : ℝ) ≤ (C₁ 0 l : ℝ) := by exact_mod_cast hnonneg l
    have hul : u l ≤ ρ := (le_abs_self (u l)).trans (hu l)
    exact mul_nonneg hc (by linarith)
  have hall := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hdiff0 j (Finset.mem_univ j)
  have hcj_pos : (0 : ℝ) < (C₁ 0 j : ℝ) := by exact_mod_cast (by omega : 0 < C₁ 0 j)
  rcases mul_eq_zero.mp hall with h0 | hsub
  · linarith
  · linarith

/-- One-step Carathéodory boundary push on `[-1, 1]^{I₀}` along a `2`D kernel vector `δ`. -/
lemma push_linear_relation_to_boundary {n : ℕ} (I₀ : Finset (Fin n)) (v : Fin n → Fin 2 → ℤ)
    (lam : Fin n → ℝ) (hlam : ∀ j ∈ I₀, |lam j| ≤ 1)
    (δ : Fin n → ℝ)
    (hδ_out : ∀ j : Fin n, j ∉ I₀.filter (fun l ↦ |lam l| < 1) → δ j = 0)
    (hδ_nz : ∃ j₀ ∈ I₀.filter (fun l ↦ |lam l| < 1), δ j₀ ≠ 0)
    (hδ_ker : ∀ r : Fin 2, (∑ j ∈ I₀, (v j r : ℝ) * δ j) = 0) :
    ∃ lam' : Fin n → ℝ,
      (∀ j ∈ I₀, |lam' j| ≤ 1) ∧
      (∀ r : Fin 2, (∑ j ∈ I₀, (v j r : ℝ) * lam' j) = ∑ j ∈ I₀, (v j r : ℝ) * lam j) ∧
      (I₀.filter (fun l ↦ |lam' l| < 1)).card <
        (I₀.filter (fun l ↦ |lam l| < 1)).card := by
  let F : Finset (Fin n) := I₀.filter (fun l ↦ |lam l| < 1)
  let Fnz : Finset (Fin n) := F.filter (fun l ↦ δ l ≠ 0)
  rcases hδ_nz with ⟨j₀, hj₀F, hδj₀⟩
  have hFnz_ne : Fnz.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨hj₀F, hδj₀⟩⟩
  let step : Fin n → ℝ := fun j ↦
    if 0 < δ j then (1 - lam j) / δ j else (-1 - lam j) / δ j
  have hstep_pos : ∀ j ∈ Fnz, 0 < step j := by
    intro j hj
    have hjF : j ∈ F := (Finset.mem_filter.mp hj).1
    have hδj : δ j ≠ 0 := (Finset.mem_filter.mp hj).2
    have hlt1 : |lam j| < 1 := (Finset.mem_filter.mp hjF).2
    rcases abs_lt.mp hlt1 with ⟨hlo, hhi⟩
    dsimp [step]
    split_ifs with hpos
    · exact div_pos (by linarith) hpos
    · have hneg : δ j < 0 := lt_of_le_of_ne (not_lt.mp hpos) hδj
      exact div_pos_of_neg_of_neg (by linarith) hneg
  obtain ⟨j_min, hj_min_mem, hj_min_le⟩ := Fnz.exists_min_image step hFnz_ne
  let τ : ℝ := step j_min
  have hτ_pos : 0 < τ := hstep_pos j_min hj_min_mem
  let lam' : Fin n → ℝ := fun j ↦ lam j + τ * δ j
  refine ⟨lam', ?_, ?_, ?_⟩
  · intro j hjI
    by_cases hjF : j ∈ F
    · by_cases hδj : δ j = 0
      · dsimp [lam']; rw [hδj, mul_zero, add_zero]; exact hlam j hjI
      · have hjFnz : j ∈ Fnz := Finset.mem_filter.mpr ⟨hjF, hδj⟩
        have hτ_le : τ ≤ step j := hj_min_le j hjFnz
        have hlt1 : |lam j| < 1 := (Finset.mem_filter.mp hjF).2
        rcases abs_lt.mp hlt1 with ⟨hlo, hhi⟩
        dsimp [lam']
        rw [abs_le]
        dsimp [step] at hτ_le
        split_ifs at hτ_le with hpos
        · have hmul : τ * δ j ≤ 1 - lam j := (le_div_iff₀ hpos).mp hτ_le
          have hnn : 0 ≤ τ * δ j := mul_nonneg (le_of_lt hτ_pos) (le_of_lt hpos)
          constructor <;> linarith
        · have hneg : δ j < 0 := lt_of_le_of_ne (not_lt.mp hpos) hδj
          have hmul : -1 - lam j ≤ τ * δ j := (le_div_iff_of_neg hneg).mp hτ_le
          have hnp : τ * δ j ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hτ_pos) (le_of_lt hneg)
          constructor <;> linarith
    · have h0 : δ j = 0 := hδ_out j hjF
      dsimp [lam']; rw [h0, mul_zero, add_zero]; exact hlam j hjI
  · intro r
    dsimp [lam']
    simp_rw [mul_add, Finset.sum_add_distrib]
    have hker_τ : (∑ j ∈ I₀, (v j r : ℝ) * (τ * δ j)) = 0 := by
      have : (∑ j ∈ I₀, (v j r : ℝ) * (τ * δ j)) = τ * ∑ j ∈ I₀, (v j r : ℝ) * δ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [this, hδ_ker r, mul_zero]
    rw [hker_τ, add_zero]
  · refine Finset.card_lt_card ⟨fun j hj ↦ ?_, ?_⟩
    · have hjI : j ∈ I₀ := (Finset.mem_filter.mp hj).1
      have hlt' : |lam' j| < 1 := (Finset.mem_filter.mp hj).2
      refine Finset.mem_filter.mpr ⟨hjI, ?_⟩
      by_contra hge
      have hj_not_F : j ∉ F := by
        intro hmem; exact hge (Finset.mem_filter.mp hmem).2
      have h0 : δ j = 0 := hδ_out j hj_not_F
      have heq : lam' j = lam j := by dsimp [lam']; rw [h0, mul_zero, add_zero]
      rw [heq] at hlt'
      exact hge hlt'
    · intro hsub
      have hj_min_F : j_min ∈ F := (Finset.mem_filter.mp hj_min_mem).1
      have hδ_min : δ j_min ≠ 0 := (Finset.mem_filter.mp hj_min_mem).2
      have hj_in' : j_min ∈ I₀.filter (fun l ↦ |lam' l| < 1) := hsub hj_min_F
      have hlt' : |lam' j_min| < 1 := (Finset.mem_filter.mp hj_in').2
      have habs1 : |lam' j_min| = 1 := by
        dsimp [lam', τ, step]
        split_ifs with hpos
        · rw [div_mul_cancel₀ _ (ne_of_gt hpos)]
          have : lam j_min + (1 - lam j_min) = 1 := by ring
          rw [this, abs_one]
        · have hneg : δ j_min < 0 := lt_of_le_of_ne (not_lt.mp hpos) hδ_min
          rw [div_mul_cancel₀ _ (ne_of_lt hneg)]
          have : lam j_min + (-1 - lam j_min) = -1 := by ring
          rw [this, abs_neg, abs_one]
      linarith

/-- Extreme-point Carathéodory reduction on `[-1, 1]^{I₀}` in `ℝ^2`: preserves `∑_{j ∈ I₀} lam_j v_j`
while pushing all except two linearly independent columns `a' ≠ b' ∈ I₀` to `±1`. -/
lemma caratheodory_box_2d {n : ℕ} (I₀ : Finset (Fin n)) (v : Fin n → Fin 2 → ℤ)
    {a b : Fin n} (ha : a ∈ I₀) (hb : b ∈ I₀) (hdet_ab : det2Int (v a) (v b) ≠ 0)
    (lam : Fin n → ℝ) (hlam : ∀ j ∈ I₀, |lam j| ≤ 1) :
    ∃ (a' b' : Fin n) (lam' : Fin n → ℝ),
      a' ∈ I₀ ∧ b' ∈ I₀ ∧ a' ≠ b' ∧ det2Int (v a') (v b') ≠ 0 ∧
      (∀ j ∈ I₀, |lam' j| ≤ 1) ∧
      (∀ r : Fin 2, (∑ j ∈ I₀, (v j r : ℝ) * lam' j) = ∑ j ∈ I₀, (v j r : ℝ) * lam j) ∧
      (∀ j ∈ I₀, j ≠ a' → j ≠ b' → ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ lam' j = (ε : ℝ)) := by
  suffices hrec : ∀ (c : ℕ) (lam : Fin n → ℝ),
      (∀ j ∈ I₀, |lam j| ≤ 1) →
      (I₀.filter (fun l ↦ |lam l| < 1)).card ≤ c →
      ∃ (a' b' : Fin n) (lam' : Fin n → ℝ),
        a' ∈ I₀ ∧ b' ∈ I₀ ∧ a' ≠ b' ∧ det2Int (v a') (v b') ≠ 0 ∧
        (∀ j ∈ I₀, |lam' j| ≤ 1) ∧
        (∀ r : Fin 2, (∑ j ∈ I₀, (v j r : ℝ) * lam' j) = ∑ j ∈ I₀, (v j r : ℝ) * lam j) ∧
        (∀ j ∈ I₀, j ≠ a' → j ≠ b' → ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ lam' j = (ε : ℝ)) from
    hrec (I₀.filter (fun l ↦ |lam l| < 1)).card lam hlam (le_refl _)
  intro c
  induction c with
  | zero =>
    intro lam hlam hcard0
    have hF_empty : I₀.filter (fun l ↦ |lam l| < 1) = ∅ :=
      Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard0)
    have hab_ne : a ≠ b := by
      intro heq; subst heq
      apply hdet_ab; dsimp [det2Int]; ring
    refine ⟨a, b, lam, ha, hb, hab_ne, hdet_ab, hlam, fun _ ↦ rfl, fun j hjI _ _ ↦ ?_⟩
    have hj_not : j ∉ I₀.filter (fun l ↦ |lam l| < 1) := by simp [hF_empty]
    have hge1 : 1 ≤ |lam j| := not_lt.mp fun hlt ↦ hj_not (Finset.mem_filter.mpr ⟨hjI, hlt⟩)
    have habs1 : |lam j| = 1 := le_antisymm (hlam j hjI) hge1
    rcases eq_or_eq_neg_of_abs_eq habs1 with h1 | hm1
    · exact ⟨1, Or.inl rfl, by simpa using h1⟩
    · exact ⟨-1, Or.inr rfl, by simpa using hm1⟩
  | succ c ih =>
    intro lam hlam hcard
    let F : Finset (Fin n) := I₀.filter (fun l ↦ |lam l| < 1)
    by_cases h_lt : F.card ≤ c
    · exact ih lam hlam h_lt
    · have hF_card : F.card = c + 1 := by dsimp [F] at h_lt ⊢; omega
      -- Subcase 1: a zero vector in `F`
      by_cases h_zero : ∃ j₀ ∈ F, ∀ r : Fin 2, v j₀ r = 0
      · rcases h_zero with ⟨j₀, hj₀F, hv0⟩
        let δ : Fin n → ℝ := fun j ↦ if j = j₀ then 1 else 0
        obtain ⟨lam', hlam', hsum', hlt'⟩ := push_linear_relation_to_boundary I₀ v lam hlam δ
          (fun j hj ↦ by
            have hne : j ≠ j₀ := fun h ↦ hj (h ▸ hj₀F)
            simp [δ, hne])
          ⟨j₀, hj₀F, by simp [δ]⟩
          (fun r ↦ Finset.sum_eq_zero fun j _ ↦ by
            dsimp [δ]; split_ifs with h
            · subst h; simp [hv0 r]
            · simp)
        obtain ⟨a', b', lam'', ha', hb', hab', hdet', hlam'', hsum'', hpm''⟩ :=
          ih lam' hlam' (by dsimp [F] at hF_card; omega)
        exact ⟨a', b', lam'', ha', hb', hab', hdet', hlam'',
          fun r ↦ (hsum'' r).trans (hsum' r), hpm''⟩
      · push Not at h_zero
        -- Subcase 2: two collinear vectors in `F`
        by_cases h_col : ∃ j₁ ∈ F, ∃ j₂ ∈ F, j₁ ≠ j₂ ∧ det2Int (v j₁) (v j₂) = 0
        · rcases h_col with ⟨j₁, hj₁F, j₂, hj₂F, hj12, hdet12⟩
          rcases h_zero j₁ hj₁F with ⟨r₀, hr₀⟩
          have hsq_pos : 0 < v j₁ 0 ^ 2 + v j₁ 1 ^ 2 := by
            fin_cases r₀
            · have : 0 < v j₁ 0 ^ 2 := sq_pos_of_ne_zero hr₀
              have : 0 ≤ v j₁ 1 ^ 2 := sq_nonneg _
              omega
            · have : 0 ≤ v j₁ 0 ^ 2 := sq_nonneg _
              have : 0 < v j₁ 1 ^ 2 := sq_pos_of_ne_zero hr₀
              omega
          let c₁ : ℝ := ((v j₂ 0 * v j₁ 0 + v j₂ 1 * v j₁ 1 : ℤ) : ℝ)
          let c₂ : ℝ := -((v j₁ 0 ^ 2 + v j₁ 1 ^ 2 : ℤ) : ℝ)
          have hc₂_nz : c₂ ≠ 0 := by
            dsimp [c₂]; exact neg_ne_zero.mpr (Int.cast_ne_zero.mpr (by omega))
          let δ : Fin n → ℝ := fun j ↦ if j = j₁ then c₁ else if j = j₂ then c₂ else 0
          have hδ_ker : ∀ r : Fin 2, (∑ j ∈ I₀, (v j r : ℝ) * δ j) = 0 := by
            intro r
            have hj₁I : j₁ ∈ I₀ := (Finset.mem_filter.mp hj₁F).1
            have hj₂I : j₂ ∈ I₀.erase j₁ :=
              Finset.mem_erase.mpr ⟨hj12.symm, (Finset.mem_filter.mp hj₂F).1⟩
            rw [← Finset.add_sum_erase _ _ hj₁I, ← Finset.add_sum_erase _ _ hj₂I]
            have hrest : (∑ j ∈ (I₀.erase j₁).erase j₂, (v j r : ℝ) * δ j) = 0 :=
              Finset.sum_eq_zero fun j hj ↦ by
                have h2 : j ≠ j₂ := (Finset.mem_erase.mp hj).1
                have h1 : j ≠ j₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
                simp [δ, h1, h2]
            rw [hrest, add_zero]
            have hd1 : δ j₁ = c₁ := by simp [δ]
            have hd2 : δ j₂ = c₂ := by simp [δ, hj12.symm]
            rw [hd1, hd2]
            have hdetR : ((det2Int (v j₁) (v j₂) : ℤ) : ℝ) = 0 := by exact_mod_cast hdet12
            dsimp [det2Int] at hdetR
            push_cast at hdetR
            fin_cases r
            · dsimp [c₁, c₂]; push_cast; linear_combination (v j₁ 1 : ℝ) * hdetR
            · dsimp [c₁, c₂]; push_cast; linear_combination -(v j₁ 0 : ℝ) * hdetR
          obtain ⟨lam', hlam', hsum', hlt'⟩ := push_linear_relation_to_boundary I₀ v lam hlam δ
            (fun j hj ↦ by
              have h1 : j ≠ j₁ := fun h ↦ hj (h ▸ hj₁F)
              have h2 : j ≠ j₂ := fun h ↦ hj (h ▸ hj₂F)
              simp [δ, h1, h2])
            ⟨j₂, hj₂F, by simp [δ, hj12.symm, hc₂_nz]⟩
            hδ_ker
          obtain ⟨a', b', lam'', ha', hb', hab', hdet', hlam'', hsum'', hpm''⟩ :=
            ih lam' hlam' (by dsimp [F] at hF_card; omega)
          exact ⟨a', b', lam'', ha', hb', hab', hdet', hlam'',
            fun r ↦ (hsum'' r).trans (hsum' r), hpm''⟩
        · push Not at h_col
          -- Subcase 3: `3 ≤ F.card`, Cramer's rule relation in `ℝ^2`
          by_cases h3 : 3 ≤ F.card
          · have hF_ne1 : F.Nonempty := Finset.card_pos.mp (by omega)
            rcases hF_ne1 with ⟨j₁, hj₁F⟩
            have hF_ne2 : (F.erase j₁).Nonempty :=
              Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hj₁F]; omega)
            rcases hF_ne2 with ⟨j₂, hj₂_er⟩
            have hj21 : j₂ ≠ j₁ := (Finset.mem_erase.mp hj₂_er).1
            have hj₂F : j₂ ∈ F := (Finset.mem_erase.mp hj₂_er).2
            have hF_ne3 : ((F.erase j₁).erase j₂).Nonempty :=
              Finset.card_pos.mp (by
                rw [Finset.card_erase_of_mem hj₂_er, Finset.card_erase_of_mem hj₁F]; omega)
            rcases hF_ne3 with ⟨j₃, hj₃_er⟩
            have hj32 : j₃ ≠ j₂ := (Finset.mem_erase.mp hj₃_er).1
            have hj31 : j₃ ≠ j₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj₃_er).2).1
            have hj₃F : j₃ ∈ F := (Finset.mem_erase.mp (Finset.mem_erase.mp hj₃_er).2).2
            let c₁ : ℝ := (det2Int (v j₂) (v j₃) : ℝ)
            let c₂ : ℝ := (det2Int (v j₃) (v j₁) : ℝ)
            let c₃ : ℝ := (det2Int (v j₁) (v j₂) : ℝ)
            have hc₃_nz : c₃ ≠ 0 :=
              Int.cast_ne_zero.mpr (h_col j₁ hj₁F j₂ hj₂F hj21.symm)
            let δ : Fin n → ℝ := fun j ↦
              if j = j₁ then c₁ else if j = j₂ then c₂ else if j = j₃ then c₃ else 0
            have hδ_ker : ∀ r : Fin 2, (∑ j ∈ I₀, (v j r : ℝ) * δ j) = 0 := by
              intro r
              have hj₁I : j₁ ∈ I₀ := (Finset.mem_filter.mp hj₁F).1
              have hj₂I : j₂ ∈ I₀.erase j₁ :=
                Finset.mem_erase.mpr ⟨hj21, (Finset.mem_filter.mp hj₂F).1⟩
              have hj₃I : j₃ ∈ (I₀.erase j₁).erase j₂ :=
                Finset.mem_erase.mpr ⟨hj32,
                  Finset.mem_erase.mpr ⟨hj31, (Finset.mem_filter.mp hj₃F).1⟩⟩
              rw [← Finset.add_sum_erase _ _ hj₁I, ← Finset.add_sum_erase _ _ hj₂I,
                ← Finset.add_sum_erase _ _ hj₃I]
              have hrest : (∑ j ∈ ((I₀.erase j₁).erase j₂).erase j₃, (v j r : ℝ) * δ j) = 0 :=
                Finset.sum_eq_zero fun j hj ↦ by
                  have h3' : j ≠ j₃ := (Finset.mem_erase.mp hj).1
                  have h2' : j ≠ j₂ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
                  have h1' : j ≠ j₁ :=
                    (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).2).1
                  simp [δ, h1', h2', h3']
              rw [hrest, add_zero]
              have hd1 : δ j₁ = c₁ := by simp [δ]
              have hd2 : δ j₂ = c₂ := by simp [δ, hj21]
              have hd3 : δ j₃ = c₃ := by simp [δ, hj31, hj32]
              rw [hd1, hd2, hd3]
              fin_cases r <;> (dsimp [c₁, c₂, c₃, det2Int]; push_cast; ring)
            obtain ⟨lam', hlam', hsum', hlt'⟩ := push_linear_relation_to_boundary I₀ v lam hlam δ
              (fun j hj ↦ by
                have h1 : j ≠ j₁ := fun h ↦ hj (h ▸ hj₁F)
                have h2 : j ≠ j₂ := fun h ↦ hj (h ▸ hj₂F)
                have h3' : j ≠ j₃ := fun h ↦ hj (h ▸ hj₃F)
                simp [δ, h1, h2, h3'])
              ⟨j₃, hj₃F, by simp [δ, hj31, hj32, hc₃_nz]⟩
              hδ_ker
            obtain ⟨a', b', lam'', ha', hb', hab', hdet', hlam'', hsum'', hpm''⟩ :=
              ih lam' hlam' (by dsimp [F] at hF_card; omega)
            exact ⟨a', b', lam'', ha', hb', hab', hdet', hlam'',
              fun r ↦ (hsum'' r).trans (hsum' r), hpm''⟩
          -- Subcase 4: `F.card ∈ {1, 2}` and pairwise non-collinear nonzero vectors
          · have hpm_out : ∀ j ∈ I₀, j ∉ F → ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ lam j = (ε : ℝ) := by
              intro j hjI hjF
              have hge1 : 1 ≤ |lam j| :=
                not_lt.mp fun hlt ↦ hjF (Finset.mem_filter.mpr ⟨hjI, hlt⟩)
              have habs1 : |lam j| = 1 := le_antisymm (hlam j hjI) hge1
              rcases eq_or_eq_neg_of_abs_eq habs1 with h1 | hm1
              · exact ⟨1, Or.inl rfl, by simpa using h1⟩
              · exact ⟨-1, Or.inr rfl, by simpa using hm1⟩
            have h12 : F.card = 1 ∨ F.card = 2 := by omega
            rcases h12 with hcard1 | hcard2
            · obtain ⟨a', hFa'⟩ := Finset.card_eq_one.mp hcard1
              have ha'F : a' ∈ F := by simp [hFa']
              have ha'I : a' ∈ I₀ := (Finset.mem_filter.mp ha'F).1
              rcases h_zero a' ha'F with ⟨r₀, hr₀⟩
              have hex_b : det2Int (v a') (v a) ≠ 0 ∨ det2Int (v a') (v b) ≠ 0 := by
                by_contra hboth
                push Not at hboth
                rcases hboth with ⟨hda, hdb⟩
                have hid : v a' r₀ * det2Int (v a) (v b) =
                    v a r₀ * det2Int (v a') (v b) - v b r₀ * det2Int (v a') (v a) := by
                  fin_cases r₀ <;> (dsimp [det2Int]; ring)
                rw [hda, hdb, mul_zero, mul_zero, sub_self] at hid
                exact hr₀ ((mul_eq_zero.mp hid).resolve_right hdet_ab)
              rcases hex_b with hda | hdb
              · have hne : a' ≠ a := fun h ↦ by subst h; apply hda; dsimp [det2Int]; ring
                refine ⟨a', a, lam, ha'I, ha, hne, hda, hlam, fun _ ↦ rfl, fun j hjI hja' _ ↦ ?_⟩
                apply hpm_out j hjI
                rw [hFa']; simpa using hja'
              · have hne : a' ≠ b := fun h ↦ by subst h; apply hdb; dsimp [det2Int]; ring
                refine ⟨a', b, lam, ha'I, hb, hne, hdb, hlam, fun _ ↦ rfl, fun j hjI hja' _ ↦ ?_⟩
                apply hpm_out j hjI
                rw [hFa']; simpa using hja'
            · obtain ⟨a', b', hab', hFab⟩ := Finset.card_eq_two.mp hcard2
              have ha'F : a' ∈ F := by simp [hFab]
              have hb'F : b' ∈ F := by simp [hFab]
              have ha'I : a' ∈ I₀ := (Finset.mem_filter.mp ha'F).1
              have hb'I : b' ∈ I₀ := (Finset.mem_filter.mp hb'F).1
              have hdet' : det2Int (v a') (v b') ≠ 0 := h_col a' ha'F b' hb'F hab'
              refine ⟨a', b', lam, ha'I, hb'I, hab', hdet', hlam, fun _ ↦ rfl,
                fun j hjI hja' hjb' ↦ ?_⟩
              apply hpm_out j hjI
              rw [hFab]; simp [hja', hjb']

/-- `3 × 3` parallelogram tile matrix `[(N, Q), (0, v_a), (0, v_b)]`. -/
def tileMatrix3D (N : ℤ) (Q v_a v_b : Fin 2 → ℤ) : Fin 3 → Fin 3 → ℤ :=
  fun s j ↦
    match j with
    | ⟨0, _⟩ => if h : s = 0 then N else Q (s.pred h)
    | ⟨1, _⟩ => if h : s = 0 then 0 else v_a (s.pred h)
    | ⟨2, _⟩ => if h : s = 0 then 0 else v_b (s.pred h)

/-- `3 × 4` four-column compression `[(A, q), (N - A, Q - q), (0, v_a), (0, v_b)]`. -/
def fourColCompression (A N : ℤ) (q Q v_a v_b : Fin 2 → ℤ) : Fin 3 → Fin 4 → ℤ :=
  fun s j ↦
    match j with
    | ⟨0, _⟩ => if h : s = 0 then A else q (s.pred h)
    | ⟨1, _⟩ => if h : s = 0 then N - A else Q (s.pred h) - q (s.pred h)
    | ⟨2, _⟩ => if h : s = 0 then 0 else v_a (s.pred h)
    | ⟨3, _⟩ => if h : s = 0 then 0 else v_b (s.pred h)

@[simp] lemma zonotopeParity_tileMatrix3D_zero (N : ℤ) (Q v_a v_b : Fin 2 → ℤ) :
    zonotopeParity (tileMatrix3D N Q v_a v_b) 0 = N := by
  simp [zonotopeParity, Fin.sum_univ_three, tileMatrix3D]

@[simp] lemma zonotopeParity_tileMatrix3D_succ (N : ℤ) (Q v_a v_b : Fin 2 → ℤ) (r : Fin 2) :
    zonotopeParity (tileMatrix3D N Q v_a v_b) r.succ = Q r + v_a r + v_b r := by
  dsimp [zonotopeParity]
  rw [Fin.sum_univ_three]
  have hne : r.succ ≠ 0 := Fin.succ_ne_zero r
  simp [tileMatrix3D, hne]

lemma zonotopeParity_fourColCompression (A N : ℤ) (q Q v_a v_b : Fin 2 → ℤ) :
    zonotopeParity (fourColCompression A N q Q v_a v_b) =
      zonotopeParity (tileMatrix3D N Q v_a v_b) := by
  ext s
  dsimp [zonotopeParity]
  rw [Fin.sum_univ_four, Fin.sum_univ_three]
  fin_cases s <;> (dsimp [fourColCompression, tileMatrix3D]; ring)

lemma fullParityCoset_fourColCompression (A N : ℤ) (q Q v_a v_b : Fin 2 → ℤ) :
    fullParityCoset (fourColCompression A N q Q v_a v_b) =
      fullParityCoset (tileMatrix3D N Q v_a v_b) := by
  ext t
  dsimp [fullParityCoset]
  simp only [zonotopeParity_fourColCompression]

/-- Carathéodory `2`D parallelogram tile reduction on an active-facet normal-form matrix `C₁`:
selects two linearly independent tangential columns `a' ≠ b'` (`C₁ 0 a' = C₁ 0 b' = 0`,
`det2Int v_a v_b ≠ 0`) and absorbs all remaining tangential columns `l ∉ {a', b'}` with signs
`ε_l ∈ {1, -1}` into a chosen non-tangential column `j₀` (`1 ≤ C₁ 0 j₀`), producing modified
non-tangential `2`D vectors `q_nt : Fin n → Fin 2 → ℤ` summing to `Q` such that:
1. `fullParityCoset (tileMatrix3D N Q v_a v_b) = fullParityCoset C₁`,
2. `(fun s ↦ (t₁ s : ℝ)) ∈ closedZonotope ρ (tileMatrix3D N Q v_a v_b)`,
3. Every `Z_1` combination `(A, q)` of `{(C₁ 0 j, q_nt j) : 1 ≤ C₁ 0 j}` satisfies
   `openZonotope ρ (fourColCompression A N q Q v_a v_b) ⊆ openZonotope ρ C₁`. -/
theorem exists_two_tangential_tile_3d {n : ℕ} {ρ : ℝ} (hρ_pos : 0 < ρ)
    {C₁ : Fin 3 → Fin n → ℤ} {t₁ : Fin 3 → ℤ} {a b : Fin n}
    (hC₁_nonneg : ∀ j : Fin n, 0 ≤ C₁ 0 j)
    (htwo_pos : ∃ j₁ j₂ : Fin n, j₁ ≠ j₂ ∧ 1 ≤ C₁ 0 j₁ ∧ 1 ≤ C₁ 0 j₂)
    (ht₁_cl : (fun s ↦ (t₁ s : ℝ)) ∈ closedZonotope ρ C₁)
    (hρ_eq : ρ = (t₁ 0 : ℝ) / ((∑ j : Fin n, C₁ 0 j : ℤ) : ℝ))
    (ha0 : C₁ 0 a = 0) (hb0 : C₁ 0 b = 0)
    (hdet_ab : det2Int (fun r ↦ C₁ r.succ a) (fun r ↦ C₁ r.succ b) ≠ 0) :
    ∃ (a' b' j₀ : Fin n) (ε : Fin n → ℤ) (q_nt : Fin n → Fin 2 → ℤ),
      let I_pos := Finset.univ.filter (fun j : Fin n ↦ 1 ≤ C₁ 0 j)
      let I_zero := Finset.univ.filter (fun j : Fin n ↦ C₁ 0 j = 0)
      let I_rem := (I_zero.erase a').erase b'
      let N := ∑ j ∈ I_pos, C₁ 0 j
      let Q : Fin 2 → ℤ := fun r ↦ ∑ j ∈ I_pos, q_nt j r
      let v_a : Fin 2 → ℤ := fun r ↦ C₁ r.succ a'
      let v_b : Fin 2 → ℤ := fun r ↦ C₁ r.succ b'
      j₀ ∈ I_pos ∧ 2 ≤ I_pos.card ∧
      a' ∈ I_zero ∧ b' ∈ I_zero ∧ a' ≠ b' ∧ det2Int v_a v_b ≠ 0 ∧
      (∀ l ∈ I_rem, ε l = 1 ∨ ε l = -1) ∧
      (∀ j ∈ I_pos, ∀ r : Fin 2,
        q_nt j r = C₁ r.succ j + if j = j₀ then ∑ l ∈ I_rem, ε l * C₁ r.succ l else 0) ∧
      N = ∑ j : Fin n, C₁ 0 j ∧
      fullParityCoset (tileMatrix3D N Q v_a v_b) = fullParityCoset C₁ ∧
      (fun s ↦ (t₁ s : ℝ)) ∈ closedZonotope ρ (tileMatrix3D N Q v_a v_b) ∧
      (∀ (A : ℤ) (q : Fin 2 → ℤ) (μ : Fin n → ℝ),
        (∀ j ∈ I_pos, 0 ≤ μ j ∧ μ j ≤ 1) →
        (A : ℝ) = (∑ j ∈ I_pos, μ j * (C₁ 0 j : ℝ)) →
        (∀ r : Fin 2, (q r : ℝ) = ∑ j ∈ I_pos, μ j * (q_nt j r : ℝ)) →
        openZonotope ρ (fourColCompression A N q Q v_a v_b) ⊆ openZonotope ρ C₁) := by
  let I_pos : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ 1 ≤ C₁ 0 j)
  let I_zero : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ C₁ 0 j = 0)
  have hpart_disj : Disjoint I_pos I_zero := by
    rw [Finset.disjoint_left]
    intro j hj1 hj0
    have h1 := (Finset.mem_filter.mp hj1).2
    have h0 := (Finset.mem_filter.mp hj0).2
    omega
  have hpart_union : I_pos ∪ I_zero = Finset.univ := by
    ext j
    simp only [I_pos, I_zero, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    have := hC₁_nonneg j
    omega
  rcases htwo_pos with ⟨j₁, j₂, hj12, hj₁_pos, hj₂_pos⟩
  have hj₁_mem : j₁ ∈ I_pos := Finset.mem_filter.mpr ⟨Finset.mem_univ j₁, hj₁_pos⟩
  have hj₂_mem : j₂ ∈ I_pos := Finset.mem_filter.mpr ⟨Finset.mem_univ j₂, hj₂_pos⟩
  have hcard_pos : 2 ≤ I_pos.card := by
    have hsub : ({j₁, j₂} : Finset (Fin n)) ⊆ I_pos := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have h2 : ({j₁, j₂} : Finset (Fin n)).card = 2 := Finset.card_pair hj12
    exact h2 ▸ Finset.card_le_card hsub
  have hN_eq : (∑ j ∈ I_pos, C₁ 0 j) = ∑ j : Fin n, C₁ 0 j := by
    rw [← hpart_union, Finset.sum_union hpart_disj]
    have h0 : (∑ j ∈ I_zero, C₁ 0 j) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ (Finset.mem_filter.mp hj).2
    rw [h0, add_zero]
  have hN_pos : 0 < ∑ j : Fin n, C₁ 0 j := by
    rw [← hN_eq]
    exact Finset.sum_pos' (fun j _ ↦ hC₁_nonneg j) ⟨j₁, hj₁_mem, by omega⟩
  have hNR_nz : ((∑ j : Fin n, C₁ 0 j : ℤ) : ℝ) ≠ 0 :=
    Int.cast_ne_zero.mpr (ne_of_gt hN_pos)
  have ht₁0_eq : (t₁ 0 : ℝ) = ρ * ∑ j : Fin n, (C₁ 0 j : ℝ) := by
    rw [hρ_eq, ← Int.cast_sum, div_mul_cancel₀ _ hNR_nz]
  rcases ht₁_cl with ⟨u, hu, htu⟩
  have hu_pos : ∀ j ∈ I_pos, u j = ρ := fun j hj ↦
    nontangential_coeff_eq_rho hC₁_nonneg hu
      ((htu 0).symm.trans ht₁0_eq) (Finset.mem_filter.mp hj).2
  let lam : Fin n → ℝ := fun j ↦ u j / ρ
  have hlam : ∀ j ∈ I_zero, |lam j| ≤ 1 := by
    intro j _
    dsimp [lam]
    rw [abs_div, abs_of_pos hρ_pos]
    exact (div_le_one hρ_pos).mpr (hu j)
  have haI : a ∈ I_zero := Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha0⟩
  have hbI : b ∈ I_zero := Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb0⟩
  obtain ⟨a', b', lam', ha'I, hb'I, hab', hdet', hlam', hsum', hpm'⟩ :=
    caratheodory_box_2d I_zero (fun j r ↦ C₁ r.succ j) haI hbI hdet_ab lam hlam
  let I_rem : Finset (Fin n) := (I_zero.erase a').erase b'
  have hpm_rem : ∀ l : Fin n, ∃ ε : ℤ,
      l ∈ I_rem → (ε = 1 ∨ ε = -1) ∧ lam' l = (ε : ℝ) := by
    intro l
    by_cases hl : l ∈ I_rem
    · have hlb : l ≠ b' := (Finset.mem_erase.mp hl).1
      have hla : l ≠ a' := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
      have hlI : l ∈ I_zero := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).2
      rcases hpm' l hlI hla hlb with ⟨ε, hε, hlam_ε⟩
      exact ⟨ε, fun _ ↦ ⟨hε, hlam_ε⟩⟩
    · exact ⟨1, fun h ↦ (hl h).elim⟩
  choose ε hε_spec using hpm_rem
  let q_nt : Fin n → Fin 2 → ℤ := fun j r ↦
    C₁ r.succ j + if j = j₁ then ∑ l ∈ I_rem, ε l * C₁ r.succ l else 0
  let N : ℤ := ∑ j ∈ I_pos, C₁ 0 j
  let Q : Fin 2 → ℤ := fun r ↦ ∑ j ∈ I_pos, q_nt j r
  let v_a : Fin 2 → ℤ := fun r ↦ C₁ r.succ a'
  let v_b : Fin 2 → ℤ := fun r ↦ C₁ r.succ b'
  have hQ_eq : ∀ r : Fin 2,
      Q r = (∑ j ∈ I_pos, C₁ r.succ j) + ∑ l ∈ I_rem, ε l * C₁ r.succ l := by
    intro r
    dsimp [Q, q_nt]
    rw [Finset.sum_add_distrib]
    congr 1
    simp [hj₁_mem]
  have hb'_er : b' ∈ I_zero.erase a' := Finset.mem_erase.mpr ⟨hab'.symm, hb'I⟩
  have hI_zero_decomp : ∀ f : Fin n → ℝ,
      (∑ j ∈ I_zero, f j) = f a' + f b' + ∑ l ∈ I_rem, f l := by
    intro f
    rw [← Finset.add_sum_erase _ _ ha'I, ← Finset.add_sum_erase _ _ hb'_er]
    dsimp [I_rem]; ring
  have hI_zero_decomp_int : ∀ f : Fin n → ℤ,
      (∑ j ∈ I_zero, f j) = f a' + f b' + ∑ l ∈ I_rem, f l := by
    intro f
    rw [← Finset.add_sum_erase _ _ ha'I, ← Finset.add_sum_erase _ _ hb'_er]
    dsimp [I_rem]; ring
  refine ⟨a', b', j₁, ε, q_nt, hj₁_mem, hcard_pos, ha'I, hb'I, hab', hdet',
    fun l hl ↦ (hε_spec l hl).1, fun _ _ _ ↦ rfl, hN_eq, ?_, ?_, ?_⟩
  -- 1. Parity coset equality
  · have hpar_diff : ∀ s : Fin 3,
        ∃ k_par : ℤ, zonotopeParity C₁ s - zonotopeParity (tileMatrix3D N Q v_a v_b) s =
          2 * k_par := by
      intro s
      fin_cases s
      · refine ⟨0, ?_⟩
        simp only [Fin.zero_eta, zonotopeParity_tileMatrix3D_zero]
        dsimp [zonotopeParity, N]
        rw [hN_eq]; ring
      · refine ⟨∑ l ∈ I_rem, ((1 - ε l) / 2) * C₁ 1 l, ?_⟩
        change zonotopeParity C₁ (0 : Fin 2).succ -
          zonotopeParity (tileMatrix3D N Q v_a v_b) (0 : Fin 2).succ = _
        rw [zonotopeParity_tileMatrix3D_succ, hQ_eq 0]
        dsimp [zonotopeParity, v_a, v_b]
        rw [← hpart_union, Finset.sum_union hpart_disj, hI_zero_decomp_int (fun j ↦ C₁ 1 j)]
        have hrem : (∑ l ∈ I_rem, C₁ 1 l) - (∑ l ∈ I_rem, ε l * C₁ 1 l) =
            2 * ∑ l ∈ I_rem, ((1 - ε l) / 2) * C₁ 1 l := by
          rw [← Finset.sum_sub_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun l hl ↦ ?_
          rcases (hε_spec l hl).1 with h1 | hm1
          · rw [h1]; ring
          · rw [hm1]; ring
        linarith
      · refine ⟨∑ l ∈ I_rem, ((1 - ε l) / 2) * C₁ 2 l, ?_⟩
        change zonotopeParity C₁ (1 : Fin 2).succ -
          zonotopeParity (tileMatrix3D N Q v_a v_b) (1 : Fin 2).succ = _
        rw [zonotopeParity_tileMatrix3D_succ, hQ_eq 1]
        dsimp [zonotopeParity, v_a, v_b]
        rw [← hpart_union, Finset.sum_union hpart_disj, hI_zero_decomp_int (fun j ↦ C₁ 2 j)]
        have hrem : (∑ l ∈ I_rem, C₁ 2 l) - (∑ l ∈ I_rem, ε l * C₁ 2 l) =
            2 * ∑ l ∈ I_rem, ((1 - ε l) / 2) * C₁ 2 l := by
          rw [← Finset.sum_sub_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun l hl ↦ ?_
          rcases (hε_spec l hl).1 with h1 | hm1
          · rw [h1]; ring
          · rw [hm1]; ring
        linarith
    choose k_par hk_par using hpar_diff
    ext t
    dsimp [fullParityCoset]
    constructor
    · rintro ⟨w, htw⟩
      refine ⟨fun s ↦ w s - k_par s, fun s ↦ ?_⟩
      rw [htw s]
      have hs := hk_par s
      have hsR : (zonotopeParity C₁ s : ℝ) -
          (zonotopeParity (tileMatrix3D N Q v_a v_b) s : ℝ) = 2 * (k_par s : ℝ) := by
        exact_mod_cast hs
      push_cast; linarith
    · rintro ⟨w, htw⟩
      refine ⟨fun s ↦ w s + k_par s, fun s ↦ ?_⟩
      rw [htw s]
      have hs := hk_par s
      have hsR : (zonotopeParity C₁ s : ℝ) -
          (zonotopeParity (tileMatrix3D N Q v_a v_b) s : ℝ) = 2 * (k_par s : ℝ) := by
        exact_mod_cast hs
      push_cast; linarith
  -- 2. Closed zonotope attainment on `tileMatrix3D N Q v_a v_b`
  · refine ⟨![ρ, ρ * lam' a', ρ * lam' b'], fun i ↦ ?_, fun s ↦ ?_⟩
    · fin_cases i
      · simp [abs_of_pos hρ_pos]
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [abs_mul, abs_of_pos hρ_pos]
        nlinarith [hlam' a' ha'I]
      · simp only [Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
        rw [abs_mul, abs_of_pos hρ_pos]
        nlinarith [hlam' b' hb'I]
    · have hsucc_tile : ∀ r : Fin 2,
          (t₁ r.succ : ℝ) =
            (Q r : ℝ) * ρ + (v_a r : ℝ) * (ρ * lam' a') + (v_b r : ℝ) * (ρ * lam' b') := by
        intro r
        have htr : (t₁ r.succ : ℝ) = ∑ j : Fin n, (C₁ r.succ j : ℝ) * u j := htu r.succ
        rw [htr, ← hpart_union, Finset.sum_union hpart_disj]
        have hpos_sum : (∑ j ∈ I_pos, (C₁ r.succ j : ℝ) * u j) =
            ρ * ∑ j ∈ I_pos, (C₁ r.succ j : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj ↦ by rw [hu_pos j hj]; ring
        have hzero_sum : (∑ j ∈ I_zero, (C₁ r.succ j : ℝ) * u j) =
            ρ * ∑ j ∈ I_zero, (C₁ r.succ j : ℝ) * lam' j := by
          have hu_lam : (∑ j ∈ I_zero, (C₁ r.succ j : ℝ) * u j) =
              ρ * ∑ j ∈ I_zero, (C₁ r.succ j : ℝ) * lam j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by
              dsimp [lam]
              have hρ_nz : ρ ≠ 0 := ne_of_gt hρ_pos
              field_simp [hρ_nz]
          rw [hu_lam, ← hsum' r]
        rw [hpos_sum, hzero_sum, hI_zero_decomp (fun j ↦ (C₁ r.succ j : ℝ) * lam' j)]
        have hrem_lam : (∑ l ∈ I_rem, (C₁ r.succ l : ℝ) * lam' l) =
            ∑ l ∈ I_rem, (ε l : ℝ) * (C₁ r.succ l : ℝ) :=
          Finset.sum_congr rfl fun l hl ↦ by
            rw [(hε_spec l hl).2]; ring
        rw [hrem_lam, hQ_eq r]
        dsimp [v_a, v_b]
        push_cast; ring
      rw [Fin.sum_univ_three]
      fin_cases s
      · simp only [Fin.zero_eta, tileMatrix3D, ↓reduceDIte, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
          Int.cast_zero, zero_mul, add_zero]
        rw [ht₁0_eq, hN_eq]; push_cast; ring
      · exact hsucc_tile 0
      · exact hsucc_tile 1
  -- 3. `Z_1` open-zonotope containment into `openZonotope ρ C₁`
  · intro A q μ hμ hA hq t ht
    rcases ht with ⟨u', hu', htu'⟩
    let u_pos : Fin n → ℝ := fun j ↦ μ j * u' 0 + (1 - μ j) * u' 1
    have hu_pos_lt : ∀ j ∈ I_pos, |u_pos j| < ρ := by
      intro j hj
      rcases hμ j hj with ⟨h0, h1⟩
      have h1m : 0 ≤ 1 - μ j := by linarith
      dsimp [u_pos]
      by_cases hμ0 : μ j = 0
      · rw [hμ0]; simpa using hu' 1
      · have hμ_pos : 0 < μ j := lt_of_le_of_ne h0 (Ne.symm hμ0)
        calc
          |μ j * u' 0 + (1 - μ j) * u' 1|
            ≤ |μ j * u' 0| + |(1 - μ j) * u' 1| := abs_add_le _ _
          _ = μ j * |u' 0| + (1 - μ j) * |u' 1| := by
              rw [abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg h1m]
          _ < μ j * ρ + (1 - μ j) * ρ :=
              add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (hu' 0) hμ_pos)
                (mul_le_mul_of_nonneg_left (le_of_lt (hu' 1)) h1m)
          _ = ρ := by ring
    let u_w : Fin n → ℝ := fun j ↦
      if j ∈ I_pos then u_pos j
      else if j = a' then u' 2
      else if j = b' then u' 3
      else (ε j : ℝ) * u_pos j₁
    refine ⟨u_w, fun j ↦ ?_, fun s ↦ ?_⟩
    · dsimp [u_w]
      split_ifs with h1 h2 h3
      · exact hu_pos_lt j h1
      · exact hu' 2
      · exact hu' 3
      · have hj_zero : j ∈ I_zero := by
          have : j ∈ I_pos ∪ I_zero := by rw [hpart_union]; exact Finset.mem_univ j
          exact (Finset.mem_union.mp this).resolve_left h1
        have hj_rem : j ∈ I_rem :=
          Finset.mem_erase.mpr ⟨h3, Finset.mem_erase.mpr ⟨h2, hj_zero⟩⟩
        rw [abs_mul]
        have habs_ε : |(ε j : ℝ)| = 1 := by
          rcases (hε_spec j hj_rem).1 with he | he <;> simp [he]
        rw [habs_ε, one_mul]
        exact hu_pos_lt j₁ hj₁_mem
    · rw [htu' s]
      conv_rhs => rw [← hpart_union, Finset.sum_union hpart_disj]
      have hpos_eq : ∀ f : Fin n → ℝ,
          (∑ j ∈ I_pos, f j * u_w j) = ∑ j ∈ I_pos, f j * u_pos j :=
        fun f ↦ Finset.sum_congr rfl fun j hj ↦ by simp [u_w, hj]
      have ha'_not_pos : a' ∉ I_pos := Finset.disjoint_right.mp hpart_disj ha'I
      have hb'_not_pos : b' ∉ I_pos := Finset.disjoint_right.mp hpart_disj hb'I
      have hzero_eq : ∀ f : Fin n → ℝ,
          (∑ j ∈ I_zero, f j * u_w j) =
            f a' * u' 2 + f b' * u' 3 +
              u_pos j₁ * ∑ l ∈ I_rem, (ε l : ℝ) * f l := by
        intro f
        rw [hI_zero_decomp (fun j ↦ f j * u_w j)]
        have hwa : u_w a' = u' 2 := by simp [u_w, ha'_not_pos]
        have hwb : u_w b' = u' 3 := by simp [u_w, hb'_not_pos, hab'.symm]
        rw [hwa, hwb]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        have hlb : l ≠ b' := (Finset.mem_erase.mp hl).1
        have hla : l ≠ a' := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
        have hl0 : l ∈ I_zero := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).2
        have hlnp : l ∉ I_pos := Finset.disjoint_right.mp hpart_disj hl0
        simp [u_w, hlnp, hla, hlb]
        ring
      have hr : ∀ r : Fin 2,
          (∑ i : Fin 4, (fourColCompression A N q Q v_a v_b r.succ i : ℝ) * u' i) =
            (∑ j ∈ I_pos, (C₁ r.succ j : ℝ) * u_pos j) +
              ((C₁ r.succ a' : ℝ) * u' 2 + (C₁ r.succ b' : ℝ) * u' 3 +
                u_pos j₁ * ∑ l ∈ I_rem, (ε l : ℝ) * (C₁ r.succ l : ℝ)) := by
        intro r
        rw [Fin.sum_univ_four]
        have hne : r.succ ≠ 0 := Fin.succ_ne_zero r
        simp only [fourColCompression, hne, ↓reduceDIte, Fin.pred_succ]
        have hqnt_sum : (∑ j ∈ I_pos, (C₁ r.succ j : ℝ) * u_pos j) +
            u_pos j₁ * (∑ l ∈ I_rem, (ε l : ℝ) * (C₁ r.succ l : ℝ)) =
              ∑ j ∈ I_pos, (q_nt j r : ℝ) * u_pos j := by
          dsimp [q_nt]
          push_cast
          simp_rw [add_mul, Finset.sum_add_distrib]
          congr 1
          simp_rw [ite_mul, zero_mul]
          rw [Finset.sum_ite_eq' I_pos j₁]
          simp only [hj₁_mem, ↓reduceIte, mul_comm]
        have hlin : (∑ j ∈ I_pos, (q_nt j r : ℝ) * u_pos j) =
            (∑ j ∈ I_pos, μ j * (q_nt j r : ℝ)) * u' 0 +
              ((∑ j ∈ I_pos, (q_nt j r : ℝ)) -
                ∑ j ∈ I_pos, μ j * (q_nt j r : ℝ)) * u' 1 := by
          rw [sub_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul,
            ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ by dsimp [u_pos]; ring
        have hQr : (Q r : ℝ) = ∑ j ∈ I_pos, (q_nt j r : ℝ) := by
          dsimp [Q]; push_cast; rfl
        rw [← add_assoc, add_right_comm _ ((C₁ r.succ a' : ℝ) * u' 2 + _),
          hqnt_sum, hlin, ← hq r, ← hQr]
        dsimp [v_a, v_b]; push_cast; ring
      fin_cases s
      · change (∑ i : Fin 4, (fourColCompression A N q Q v_a v_b 0 i : ℝ) * u' i) =
          (∑ j ∈ I_pos, (C₁ 0 j : ℝ) * u_w j) + ∑ j ∈ I_zero, (C₁ 0 j : ℝ) * u_w j
        rw [Fin.sum_univ_four, hpos_eq, hzero_eq]
        have h0z : ∀ j ∈ I_zero, (C₁ 0 j : ℝ) = 0 := fun j hj ↦ by
          exact_mod_cast (Finset.mem_filter.mp hj).2
        have hrem0 : (∑ l ∈ I_rem, (ε l : ℝ) * (C₁ 0 l : ℝ)) = 0 :=
          Finset.sum_eq_zero fun l hl ↦ by
            have hl0 : l ∈ I_zero := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).2
            rw [h0z l hl0, mul_zero]
        rw [h0z a' ha'I, h0z b' hb'I, hrem0]
        simp only [fourColCompression, ↓reduceDIte, Int.cast_zero, zero_mul, add_zero]
        have hlin : (∑ j ∈ I_pos, (C₁ 0 j : ℝ) * u_pos j) =
            (∑ j ∈ I_pos, μ j * (C₁ 0 j : ℝ)) * u' 0 +
              ((∑ j ∈ I_pos, (C₁ 0 j : ℝ)) - ∑ j ∈ I_pos, μ j * (C₁ 0 j : ℝ)) * u' 1 := by
          rw [sub_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul,
            ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ by dsimp [u_pos]; ring
        rw [hlin, ← hA]
        dsimp [N]; push_cast; ring
      · change (∑ i : Fin 4, (fourColCompression A N q Q v_a v_b (0 : Fin 2).succ i : ℝ) * u' i) =
          (∑ j ∈ I_pos, (C₁ (0 : Fin 2).succ j : ℝ) * u_w j) +
            ∑ j ∈ I_zero, (C₁ (0 : Fin 2).succ j : ℝ) * u_w j
        rw [hpos_eq, hzero_eq]; exact hr 0
      · change (∑ i : Fin 4, (fourColCompression A N q Q v_a v_b (1 : Fin 2).succ i : ℝ) * u' i) =
          (∑ j ∈ I_pos, (C₁ (1 : Fin 2).succ j : ℝ) * u_w j) +
            ∑ j ∈ I_zero, (C₁ (1 : Fin 2).succ j : ℝ) * u_w j
        rw [hpos_eq, hzero_eq]; exact hr 1


end TruthMines.LonelyRunnerCodimensionThree
