import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Real.Sqrt
import TruthMines.AbsolutePPTSeparability.Defs

/-!
# Bipartite Matrix Realignment Map and Contraction Norm Bounds

Defines the Chen–Wu / Rudolph matrix realignment map `realignMap` on bipartite operators
`Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ → Matrix (Fin m × Fin m) (Fin n × Fin n) ℂ` and establishes
finite Cauchy–Schwarz inequalities together with the two key contraction bounds for any
`W : Matrix (Fin m × Fin m) (Fin n × Fin n) ℂ` satisfying `(1 - W * Wᴴ).PosSemidef`:
1. `contraction_frob_le`: `∑ p, Complex.normSq (W p.1 p.2) ≤ m^2`.
2. `contraction_realignOne_normSq_le`: `Complex.normSq (∑ p, E₀ p * star (W p.1 p.2)) ≤ 1`,
   where `E₀ = (1 / √(m * n)) • realignMap 1` is the unit-Frobenius realignment of the identity.
-/

set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder

namespace TruthMines.AbsolutePPTSeparability

/-- Bipartite matrix realignment map `R(ρ)` (Chen–Wu 2003; Rudolph 2005):
`(realignMap ρ) (i₁, i₂) (j₁, j₂) = ρ (i₁, j₁) (i₂, j₂)`. -/
def realignMap {m n : ℕ} (ρ : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) :
    Matrix (Fin m × Fin m) (Fin n × Fin n) ℂ :=
  Matrix.of fun a b => ρ (a.1, b.1) (a.2, b.2)

/-- Unit-Frobenius realignment of the bipartite identity `(1 / √(m * n)) • realignMap 1`. -/
noncomputable def realignUnitIdentity (m n : ℕ) (p : (Fin m × Fin m) × (Fin n × Fin n)) : ℂ :=
  if p.1.1 = p.1.2 ∧ p.2.1 = p.2.2 then
    (((Real.sqrt ((m : ℝ) * (n : ℝ)))⁻¹ : ℝ) : ℂ)
  else 0

theorem real_sum_mul_sq_le {γ : Type*} (s : Finset γ) (f g : γ → ℝ) :
    (∑ x ∈ s, f x * g x) ^ 2 ≤ (∑ x ∈ s, (f x) ^ 2) * (∑ x ∈ s, (g x) ^ 2) := by
  by_cases hg0 : (∑ x ∈ s, (g x) ^ 2) = 0
  · have hall : ∀ x ∈ s, g x = 0 := fun x hx => by
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun y _ => sq_nonneg (g y)).mp hg0 x hx
      exact sq_eq_zero_iff.mp h0
    have hfg : (∑ x ∈ s, f x * g x) = 0 :=
      Finset.sum_eq_zero fun x hx => by rw [hall x hx, mul_zero]
    rw [hfg, hg0]; norm_num
  · have hg_pos : 0 < ∑ x ∈ s, (g x) ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun x _ => sq_nonneg _) (Ne.symm hg0)
    let t : ℝ := (∑ x ∈ s, f x * g x) / (∑ x ∈ s, (g x) ^ 2)
    have hnn : 0 ≤ ∑ x ∈ s, (f x - t * g x) ^ 2 :=
      Finset.sum_nonneg fun x _ => sq_nonneg _
    have hexp : (∑ x ∈ s, (f x - t * g x) ^ 2) =
        (∑ x ∈ s, (f x) ^ 2) - (∑ x ∈ s, f x * g x) ^ 2 / (∑ x ∈ s, (g x) ^ 2) := by
      have h1 : (∑ x ∈ s, (f x - t * g x) ^ 2) =
          (∑ x ∈ s, (f x) ^ 2) - 2 * t * (∑ x ∈ s, f x * g x) +
            t ^ 2 * (∑ x ∈ s, (g x) ^ 2) := by
        trans (∑ x ∈ s, (f x) ^ 2) - (∑ x ∈ s, 2 * t * (f x * g x)) +
          ∑ x ∈ s, t ^ 2 * (g x) ^ 2
        · simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ => by ring
        · rw [← Finset.mul_sum, ← Finset.mul_sum]
      rw [h1]; dsimp [t]; field_simp; ring
    exact (div_le_iff₀ hg_pos).mp (by linarith)

theorem complex_frob_re_sq_le {γ : Type*} (s : Finset γ) (A B : γ → ℂ) :
    ((∑ x ∈ s, A x * star (B x)).re) ^ 2 ≤
      (∑ x ∈ s, Complex.normSq (A x)) * (∑ x ∈ s, Complex.normSq (B x)) := by
  have h1 : (∑ x ∈ s, A x * star (B x)).re =
      ∑ x ∈ s, ((A x).re * (B x).re + (A x).im * (B x).im) := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ => by
      simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  rw [h1]
  let U : Finset (γ × Bool) := s ×ˢ Finset.univ
  let f : γ × Bool → ℝ := fun p => if p.2 then (A p.1).re else (A p.1).im
  let g : γ × Bool → ℝ := fun p => if p.2 then (B p.1).re else (B p.1).im
  have hcs := real_sum_mul_sq_le U f g
  have hsum_fg : (∑ p ∈ U, f p * g p) =
      ∑ x ∈ s, ((A x).re * (B x).re + (A x).im * (B x).im) := by
    dsimp [U, f, g]; rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun x _ => by simp
  have hsum_f2 : (∑ p ∈ U, (f p) ^ 2) = ∑ x ∈ s, Complex.normSq (A x) := by
    dsimp [U, f]; rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun x _ => by simp [Complex.normSq_apply, sq]
  have hsum_g2 : (∑ p ∈ U, (g p) ^ 2) = ∑ x ∈ s, Complex.normSq (B x) := by
    dsimp [U, g]; rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun x _ => by simp [Complex.normSq_apply, sq]
  rwa [hsum_fg, hsum_f2, hsum_g2] at hcs

theorem realignUnitIdentity_normSq_sum {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (∑ p : (Fin m × Fin m) × (Fin n × Fin n), Complex.normSq (realignUnitIdentity m n p)) = 1 := by
  have hmn_pos : 0 < (m : ℝ) * (n : ℝ) := by
    have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
    positivity
  unfold realignUnitIdentity
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have hinner : ∀ i₁ i₂ : Fin m,
      (∑ j₁ : Fin n, ∑ j₂ : Fin n,
        Complex.normSq (if i₁ = i₂ ∧ j₁ = j₂ then
          (((Real.sqrt ((m : ℝ) * (n : ℝ)))⁻¹ : ℝ) : ℂ) else 0)) =
      if i₁ = i₂ then (n : ℝ) * ((m : ℝ) * (n : ℝ))⁻¹ else 0 := by
    intro i₁ i₂
    by_cases hi : i₁ = i₂
    · subst hi
      simp only [true_and, ↓reduceIte]
      have h1 : ∀ j₁ : Fin n,
          (∑ j₂ : Fin n, Complex.normSq (if j₁ = j₂ then
            (((Real.sqrt ((m : ℝ) * (n : ℝ)))⁻¹ : ℝ) : ℂ) else 0)) =
          ((m : ℝ) * (n : ℝ))⁻¹ := fun j₁ => by
        rw [Finset.sum_eq_single j₁]
        · simp only [↓reduceIte, Complex.normSq_ofReal]
          rw [← sq, inv_pow, Real.sq_sqrt hmn_pos.le]
        · intro j₂ _ hj₂; simp [Ne.symm hj₂]
        · intro h; exact (h (Finset.mem_univ _)).elim
      simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    · simp [hi]
  simp_rw [hinner]
  have houter : ∀ i₁ : Fin m,
      (∑ i₂ : Fin m, if i₁ = i₂ then (n : ℝ) * ((m : ℝ) * (n : ℝ))⁻¹ else 0) =
        (n : ℝ) * ((m : ℝ) * (n : ℝ))⁻¹ := fun i₁ => by
    rw [Finset.sum_eq_single i₁]
    · simp
    · intro i₂ _ hi₂; simp [Ne.symm hi₂]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp_rw [houter, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

theorem contraction_frob_le {m n : ℕ}
    {W : Matrix (Fin m × Fin m) (Fin n × Fin n) ℂ}
    (hW : ((1 : Matrix (Fin m × Fin m) (Fin m × Fin m) ℂ) - W * Wᴴ).PosSemidef) :
    (∑ p : (Fin m × Fin m) × (Fin n × Fin n), Complex.normSq (W p.1 p.2)) ≤ (m : ℝ) ^ 2 := by
  have hrow : ∀ a : Fin m × Fin m, (∑ b : Fin n × Fin n, Complex.normSq (W a b)) ≤ 1 := by
    intro a
    have hnn : 0 ≤ (star (Pi.single a (1 : ℂ)) ⬝ᵥ
        ((1 : Matrix (Fin m × Fin m) _ ℂ) - W * Wᴴ).mulVec (Pi.single a 1)).re := by
      simpa [Complex.zero_re] using
        (Complex.le_def.mp (hW.dotProduct_mulVec_nonneg (Pi.single a 1))).1
    have heval : (star (Pi.single a (1 : ℂ)) ⬝ᵥ
        ((1 : Matrix (Fin m × Fin m) _ ℂ) - W * Wᴴ).mulVec (Pi.single a 1)).re =
        1 - ∑ b : Fin n × Fin n, Complex.normSq (W a b) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Pi.single_apply]
      rw [Finset.sum_eq_single a]
      · simp only [↓reduceIte, star_one, one_mul]
        rw [Finset.sum_eq_single a]
        · simp only [↓reduceIte, mul_one, Matrix.sub_apply, Matrix.one_apply_eq,
            Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.sub_re, Complex.one_re,
            Complex.re_sum]
          congr 1
          refine Finset.sum_congr rfl fun b _ => by
            rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
        · intro a' _ ha'; simp [ha']
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro a' _ ha'; simp [ha']
      · intro h; exact (h (Finset.mem_univ _)).elim
    linarith
  rw [Fintype.sum_prod_type]
  calc (∑ a : Fin m × Fin m, ∑ b : Fin n × Fin n, Complex.normSq (W a b))
      ≤ ∑ _a : Fin m × Fin m, (1 : ℝ) := Finset.sum_le_sum fun a _ => hrow a
    _ = (m : ℝ) ^ 2 := by simp [Finset.sum_const, Fintype.card_prod, Fintype.card_fin]; ring

theorem contraction_realignUnitIdentity_normSq_le {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {W : Matrix (Fin m × Fin m) (Fin n × Fin n) ℂ}
    (hW : ((1 : Matrix (Fin m × Fin m) (Fin m × Fin m) ℂ) - W * Wᴴ).PosSemidef) :
    Complex.normSq
      (∑ p : (Fin m × Fin m) × (Fin n × Fin n),
        realignUnitIdentity m n p * star (W p.1 p.2)) ≤ 1 := by
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hmn_pos : 0 < (m : ℝ) * (n : ℝ) := by positivity
  let Φm : Fin m × Fin m → ℂ := fun a => if a.1 = a.2 then 1 else 0
  let Φn : Fin n × Fin n → ℂ := fun b => if b.1 = b.2 then 1 else 0
  have hΦm_norm : (star Φm ⬝ᵥ Φm).re = (m : ℝ) := by
    simp only [Φm, dotProduct, Pi.star_apply, Fintype.sum_prod_type, Complex.re_sum]
    have h1 : ∀ i₁ : Fin m, (∑ i₂ : Fin m, (star (if i₁ = i₂ then (1 : ℂ) else 0) *
        (if i₁ = i₂ then (1 : ℂ) else 0)).re) = 1 := fun i₁ => by
      rw [Finset.sum_eq_single i₁]
      · simp
      · intro i₂ _ hi₂; simp [Ne.symm hi₂]
      · intro h; exact (h (Finset.mem_univ _)).elim
    simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hWm_norm : (∑ b : Fin n × Fin n, Complex.normSq ((Wᴴ *ᵥ Φm) b)) ≤ (m : ℝ) := by
    have hre : 0 ≤ (star Φm ⬝ᵥ ((1 : Matrix (Fin m × Fin m) _ ℂ) - W * Wᴴ).mulVec Φm).re := by
      simpa [Complex.zero_re] using (Complex.le_def.mp (hW.dotProduct_mulVec_nonneg Φm)).1
    have hsplit : (star Φm ⬝ᵥ ((1 : Matrix (Fin m × Fin m) _ ℂ) - W * Wᴴ).mulVec Φm).re =
        (star Φm ⬝ᵥ Φm).re - ∑ b : Fin n × Fin n, Complex.normSq ((Wᴴ *ᵥ Φm) b) := by
      simp only [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, Complex.sub_re]
      congr 1
      have hq : star Φm ⬝ᵥ (W * Wᴴ).mulVec Φm =
          ∑ b : Fin n × Fin n, (Complex.normSq ((Wᴴ *ᵥ Φm) b) : ℂ) := by
        trans star (Wᴴ *ᵥ Φm) ⬝ᵥ (Wᴴ *ᵥ Φm)
        · rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.star_mulVec,
            Matrix.conjTranspose_conjTranspose]
        · simp only [dotProduct, Pi.star_apply]
          refine Finset.sum_congr rfl fun b _ => by
            rw [Complex.star_def, mul_comm, Complex.mul_conj]
      rw [hq, ← Complex.ofReal_sum, Complex.ofReal_re]
    linarith
  let u : Fin n × Fin n → ℂ := Wᴴ *ᵥ Φm
  have hcW_eq : (∑ p : (Fin m × Fin m) × (Fin n × Fin n),
      realignUnitIdentity m n p * star (W p.1 p.2)) =
      (((Real.sqrt ((m : ℝ) * (n : ℝ)))⁻¹ : ℝ) : ℂ) * ∑ b : Fin n × Fin n, Φn b * u b := by
    dsimp [realignUnitIdentity, Φm, Φn, u]
    rw [Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]
    by_cases hb : b.1 = b.2
    · simp only [hb, and_true, ↓reduceIte, one_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
    · simp [hb]
  rw [hcW_eq, Complex.normSq_mul, Complex.normSq_ofReal, ← sq, inv_pow, Real.sq_sqrt hmn_pos.le]
  have hdiag_cs : Complex.normSq (∑ b : Fin n × Fin n, Φn b * u b) ≤
      (n : ℝ) * ∑ b : Fin n × Fin n, Complex.normSq (u b) := by
    have hcoll : (∑ b : Fin n × Fin n, Φn b * u b) = ∑ j : Fin n, u (j, j) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j₁ _ => ?_
      rw [Finset.sum_eq_single j₁]
      · simp [Φn]
      · intro j₂ _ hj₂; simp [Φn, Ne.symm hj₂]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hcoll, Complex.normSq_apply]
    have hre_cs := real_sum_mul_sq_le (Finset.univ : Finset (Fin n))
      (fun j => (u (j, j)).re) (fun _ => 1)
    have him_cs := real_sum_mul_sq_le (Finset.univ : Finset (Fin n))
      (fun j => (u (j, j)).im) (fun _ => 1)
    simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hre_cs him_cs
    rw [Complex.re_sum, Complex.im_sum]
    have hsub : (∑ j : Fin n, Complex.normSq (u (j, j))) ≤
        ∑ b : Fin n × Fin n, Complex.normSq (u b) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_le_sum fun j₁ _ =>
        Finset.single_le_sum (f := fun j₂ => Complex.normSq (u (j₁, j₂)))
          (fun j₂ _ => Complex.normSq_nonneg _) (Finset.mem_univ j₁)
    have hsum_norm : (∑ j : Fin n, (u (j, j)).re ^ 2) + (∑ j : Fin n, (u (j, j)).im ^ 2) =
        ∑ j : Fin n, Complex.normSq (u (j, j)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by simp [Complex.normSq_apply, sq]
    nlinarith
  have hprod_le : ((m : ℝ) * (n : ℝ))⁻¹ * Complex.normSq (∑ b : Fin n × Fin n, Φn b * u b) ≤
      ((m : ℝ) * (n : ℝ))⁻¹ * ((n : ℝ) * (m : ℝ)) :=
    mul_le_mul_of_nonneg_left
      (le_trans hdiag_cs (mul_le_mul_of_nonneg_left hWm_norm (by linarith)))
      (inv_nonneg.mpr hmn_pos.le)
  have h1 : ((m : ℝ) * (n : ℝ))⁻¹ * ((n : ℝ) * (m : ℝ)) = 1 := by field_simp
  linarith

end TruthMines.AbsolutePPTSeparability
