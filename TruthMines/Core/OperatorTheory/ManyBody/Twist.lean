/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.OperatorTheory.ManyBody.LocalHamiltonian
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! The global charge twist as a genuine unitary of the finite-chain Hilbert space. -/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Matrix

namespace TruthMines.Core.OperatorTheory.ManyBody

variable {L : ℕ} {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- A root-of-unity phase at integral charge or charge moment `a`. -/
noncomputable def chargePhase (L : ℕ) (a : ℤ) : ℂ :=
  Complex.exp (Complex.I * ((2 * Real.pi * (a : ℝ) / (L : ℝ) : ℝ) : ℂ))

@[simp] theorem norm_chargePhase (L : ℕ) (a : ℤ) : ‖chargePhase L a‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal _

/-- The first moment of the onsite integral charge on the chosen cyclic cut. -/
def chargeMoment (q : σ → ℤ) (x : Configuration L σ) : ℤ :=
  ∑ i, (i.val : ℤ) * q (x i)

/-- The diagonal global twist; the two orientations have signs `1` and `-1`. -/
noncomputable def globalTwistMatrix (q : σ → ℤ) (sign : ℤ) :
    Matrix (Configuration L σ) (Configuration L σ) ℂ :=
  Matrix.diagonal fun x => chargePhase L (sign * chargeMoment q x)

/-- The explicit finite-size coefficient in the twist energy estimate. -/
noncomputable def lsmConstant (r : ℕ) (B : ℝ)
    (h : Matrix (Fin r → σ) (Fin r → σ) ℂ) : ℝ :=
  2 * Real.pi ^ 2 * (2 * B * (r : ℝ) ^ 2) ^ 2 * Real.sqrt (hsNormSq h)

@[simp] theorem chargePhase_zero (L : ℕ) : chargePhase L 0 = 1 := by
  simp [chargePhase]

theorem chargePhase_add (L : ℕ) (a b : ℤ) :
    chargePhase L (a + b) = chargePhase L a * chargePhase L b := by
  simp only [chargePhase, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem chargePhase_eq_one_iff [NeZero L] (a : ℤ) :
    chargePhase L a = 1 ↔ (L : ℤ) ∣ a := by
  have hL : (L : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne L)
  have hp : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  rw [chargePhase, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hi := congrArg Complex.im hk
    have hi' : 2 * Real.pi * (a : ℝ) / (L : ℝ) = (k : ℝ) * (2 * Real.pi) := by
      simpa [Complex.mul_im, Complex.mul_re] using hi
    have hv : (a : ℝ) = (L : ℝ) * (k : ℝ) := by
      apply mul_left_cancel₀ hp
      have hh := (div_eq_iff hL).mp hi'
      linear_combination hh
    exact_mod_cast hv
  · rintro ⟨k, rfl⟩
    refine ⟨k, Complex.ext ?_ ?_⟩
    · simp [Complex.mul_im, Complex.mul_re]
    · have h₂re : (2 : ℂ).re = 2 := rfl
      have h₂im : (2 : ℂ).im = 0 := rfl
      simp only [Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im,
        h₂re, h₂im, zero_mul, mul_zero, one_mul, mul_one,
        add_zero, zero_add, Int.cast_mul, Int.cast_natCast]
      field_simp
      ring

theorem chargePhase_add_multiple [NeZero L] (a k : ℤ) :
    chargePhase L (a + (L : ℤ) * k) = chargePhase L a := by
  rw [chargePhase_add, (chargePhase_eq_one_iff _).2 (dvd_mul_right _ _), mul_one]

theorem star_chargePhase (L : ℕ) (a : ℤ) :
    star (chargePhase L a) = chargePhase L (-a) := by
  simp only [chargePhase, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I,
    Complex.conj_ofReal, Int.cast_neg]
  congr 1
  push_cast
  ring

/-- The diagonal phase twist is an element of the native unitary group. -/
theorem globalTwistMatrix_mem_unitaryGroup (q : σ → ℤ) (sign : ℤ) :
    globalTwistMatrix q sign ∈ Matrix.unitaryGroup (Configuration L σ) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, globalTwistMatrix,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  apply congrArg Matrix.diagonal
  funext x
  change star (chargePhase L (sign * chargeMoment q x)) *
    chargePhase L (sign * chargeMoment q x) = (1 : ℂ)
  rw [complex_star_mul_eq_norm_sq, norm_chargePhase]
  norm_num

@[simp] theorem globalTwist_apply (q : σ → ℤ) (sign : ℤ)
    (ψ : SpinSpace L σ) (x : Configuration L σ) :
    (globalTwistMatrix q sign).toEuclideanLin ψ x =
      chargePhase L (sign * chargeMoment q x) * ψ x := by
  change Matrix.mulVec (globalTwistMatrix q sign) (WithLp.ofLp ψ) x = _
  simp [globalTwistMatrix, Matrix.mulVec, dotProduct, Matrix.diagonal]

theorem globalTwist_inner (q : σ → ℤ) (sign : ℤ) (ψ φ : SpinSpace L σ) :
    inner ℂ ((globalTwistMatrix q sign).toEuclideanLin ψ)
      ((globalTwistMatrix q sign).toEuclideanLin φ) = inner ℂ ψ φ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply]
  apply Finset.sum_congr rfl
  intro x _
  change (globalTwistMatrix q sign).toEuclideanLin φ x *
    star ((globalTwistMatrix q sign).toEuclideanLin ψ x) = φ x * star (ψ x)
  simp only [globalTwist_apply, star_mul]
  set p := chargePhase L (sign * chargeMoment q x)
  have h : star p * p = (1 : ℂ) := by
    rw [complex_star_mul_eq_norm_sq, show ‖p‖ = 1 from norm_chargePhase _ _]
    norm_num
  calc
    (p * φ x) * (star (ψ x) * star p) =
        φ x * star (ψ x) * (star p * p) := by ring
    _ = _ := by rw [h, mul_one]

theorem globalTwist_norm (q : σ → ℤ) (sign : ℤ) (ψ : SpinSpace L σ) :
    ‖(globalTwistMatrix q sign).toEuclideanLin ψ‖ = ‖ψ‖ := by
  have h := globalTwist_inner q sign ψ ψ
  simp only [inner_self_eq_norm_sq_to_K] at h
  have hr : ‖(globalTwistMatrix q sign).toEuclideanLin ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    exact_mod_cast h
  exact le_antisymm
    ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hr.le)
    ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hr.ge)

theorem globalTwist_inChargeSector (q : σ → ℤ) (sign M : ℤ) (ψ : SpinSpace L σ)
    (hψ : InChargeSector q M ψ) :
    InChargeSector q M ((globalTwistMatrix q sign).toEuclideanLin ψ) := by
  intro x hx
  rw [globalTwist_apply, hψ _ hx, mul_zero]

/-- The one-cell cycle of lattice sites. -/
def siteRotation (L : ℕ) [NeZero L] : Fin L ≃ Fin L where
  toFun i := i + 1
  invFun i := i - 1
  left_inv i := add_sub_cancel_right i 1
  right_inv i := sub_add_cancel i 1

/-- Relabel a computational basis configuration by the one-cell cycle. -/
def rotateConfiguration [NeZero L] : Configuration L σ ≃ Configuration L σ where
  toFun x i := x (siteRotation L i)
  invFun x i := x ((siteRotation L).symm i)
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

omit [DecidableEq σ] in
@[simp] theorem translate_apply [NeZero L] (ψ : SpinSpace L σ) (x : Configuration L σ) :
    translate ψ x = ψ (rotateConfiguration x) := rfl

omit [DecidableEq σ] in
theorem translate_inner [NeZero L] (ψ φ : SpinSpace L σ) :
    inner ℂ (translate ψ) (translate φ) = inner ℂ ψ φ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply]
  change (∑ x, φ (rotateConfiguration x) * star (ψ (rotateConfiguration x))) =
    ∑ x, φ x * star (ψ x)
  exact rotateConfiguration.sum_comp (fun x => φ x * star (ψ x))

omit [Fintype σ] [DecidableEq σ] in
theorem totalCharge_rotate [NeZero L] (q : σ → ℤ) (x : Configuration L σ) :
    totalCharge q (rotateConfiguration x) = totalCharge q x := by
  exact (siteRotation L).sum_comp (fun i => q (x i))

/-- Number of times adding canonical site indices passes the cyclic cut. -/
def wrapIndex (i j : Fin L) : ℤ := ((i.val + j.val) / L : ℕ)

theorem site_add_val [NeZero L] (i j : Fin L) :
    ((i + j).val : ℤ) = (i.val : ℤ) + (j.val : ℤ) - (L : ℤ) * wrapIndex i j := by
  rw [Fin.val_add, wrapIndex]
  have h : ((((i.val + j.val) % L : ℕ)) : ℤ) +
      (L : ℤ) * (((i.val + j.val) / L : ℕ) : ℤ) = (i.val : ℤ) + (j.val : ℤ) := by
    exact_mod_cast Nat.mod_add_div (i.val + j.val) L
  linarith

omit [Fintype σ] [DecidableEq σ] in
/--
Rotation changes the weighted charge moment by minus the total charge, up to
the contribution of crossing the cyclic cut, which is a multiple of the period.
-/
theorem chargeMoment_rotate [NeZero L] (hL : 1 < L) (q : σ → ℤ)
    (x : Configuration L σ) :
    ∃ k : ℤ, chargeMoment q (rotateConfiguration x) =
      chargeMoment q x - totalCharge q x + (L : ℤ) * k := by
  refine ⟨∑ i : Fin L, wrapIndex i 1 * q (x (i + 1)), ?_⟩
  have h₁ : ((1 : Fin L).val : ℤ) = 1 := by
    rw [Fin.val_one', Nat.mod_eq_of_lt hL]
    norm_num
  have hmoment : (∑ i : Fin L, ((i + 1).val : ℤ) * q (x (i + 1))) =
      chargeMoment q x :=
    (siteRotation L).sum_comp (fun i => (i.val : ℤ) * q (x i))
  have htotal : (∑ i : Fin L, q (x (i + 1))) = totalCharge q x :=
    (siteRotation L).sum_comp (fun i => q (x i))
  have hex : (∑ i : Fin L, ((i + 1).val : ℤ) * q (x (i + 1))) =
      (∑ i : Fin L, (i.val : ℤ) * q (x (i + 1))) +
        (∑ i : Fin L, q (x (i + 1))) -
        (L : ℤ) * ∑ i : Fin L, wrapIndex i 1 * q (x (i + 1)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [site_add_val, h₁]
    ring
  rw [hmoment, htotal] at hex
  change (∑ i : Fin L, (i.val : ℤ) * q (x (i + 1))) = _
  linarith

/-- A twist in a fixed sector changes the momentum by its charge phase. -/
theorem translate_globalTwist [NeZero L] (hL : 1 < L) (q : σ → ℤ)
    (sign M : ℤ) (ψ : SpinSpace L σ) (hψ : InChargeSector q M ψ)
    (κ : ℂ) (hk : translate ψ = κ • ψ) :
    translate ((globalTwistMatrix q sign).toEuclideanLin ψ) =
      (chargePhase L (-sign * M) * κ) • (globalTwistMatrix q sign).toEuclideanLin ψ := by
  ext x : 1
  have hψx : ψ (rotateConfiguration x) = κ * ψ x := by
    have he := congrArg (fun z : SpinSpace L σ => z x) hk
    exact he
  change translate ((globalTwistMatrix q sign).toEuclideanLin ψ) x =
    (chargePhase L (-sign * M) * κ) * (globalTwistMatrix q sign).toEuclideanLin ψ x
  rw [translate_apply, globalTwist_apply, globalTwist_apply]
  by_cases hx : totalCharge q x = M
  · obtain ⟨k, hm⟩ := chargeMoment_rotate hL q x
    have he : sign * chargeMoment q (rotateConfiguration x) =
        (sign * chargeMoment q x + (-sign) * M) + (L : ℤ) * (sign * k) := by
      rw [hm, hx]
      ring
    rw [he, chargePhase_add_multiple, chargePhase_add, hψx]
    ring
  · rw [hψx, hψ x hx, mul_zero, mul_zero, mul_zero, mul_zero]

/-- Both orientations of the twist are orthogonal to a momentum eigenvector
at fractional filling. -/
theorem globalTwist_orthogonal [NeZero L] (q : σ → ℤ) (sign M : ℤ)
    (hs : sign = 1 ∨ sign = -1) (hfill : ¬ (L : ℤ) ∣ M)
    (ψ : SpinSpace L σ) (hsec : InChargeSector q M ψ) (hψ : ‖ψ‖ = 1)
    (κ : ℂ) (hk : translate ψ = κ • ψ) :
    inner ℂ ψ ((globalTwistMatrix q sign).toEuclideanLin ψ) = 0 := by
  have hL : 1 < L := by
    by_contra! hn
    have h0 := NeZero.ne L
    have hh : L = 1 := by omega
    exact hfill (by simp [hh])
  have hp : chargePhase L (-sign * M) ≠ 1 := by
    intro h
    have hd := (chargePhase_eq_one_iff _).mp h
    rcases hs with hh | hh
    · exact hfill (by simpa [hh] using hd)
    · exact hfill (by simpa [hh] using hd)
  set φ := (globalTwistMatrix q sign).toEuclideanLin ψ
  set p := chargePhase L (-sign * M)
  have hφ : translate φ = (p * κ) • φ := translate_globalTwist hL q sign M ψ hsec κ hk
  have hκ := translate_inner ψ ψ
  rw [hk, inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, hψ] at hκ
  have hκ' : star κ * κ = (1 : ℂ) := by simpa using hκ
  have he := translate_inner ψ φ
  rw [hk, hφ, inner_smul_left, inner_smul_right] at he
  set z := inner ℂ ψ φ
  have he' : p * z = z := by
    calc
      p * z = (star κ * κ) * (p * z) := by rw [hκ', one_mul]
      _ = star κ * ((p * κ) * z) := by ring
      _ = z := he
  have hz : (p - 1) * z = 0 := by rw [sub_mul, one_mul, he', sub_self]
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hp)

end TruthMines.Core.OperatorTheory.ManyBody
