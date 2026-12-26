module

public import TruthMines.Results.BinarySidon.ProductLaw

/-!
# A binary seed with prescribed spectral and spatial laws
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.BinarySidon

open Finset Function Real
open scoped Classical

open Matrix

def rot (s : ℝ) : Mat Bool := Matrix.of fun a b ↦
  if a = b then √(1-s) else if a then √s else -√s

def eig (q : ℝ) : Mat Bool := diagonal fun b ↦ √(law q b)

def seed (q s : ℝ) : Mat Bool := rot s * eig q * (rot s)ᵀ

def spatial (q s : ℝ) : ℝ := q + s * (1 - 2*q)

variable {q s : ℝ}

theorem rot_orthogonal (hs : s ∈ Set.Ioo (0:ℝ) 1) : (rot s)ᵀ * rot s = 1 := by
  ext a b
  have ha := sq_sqrt hs.1.le
  have hb := sq_sqrt (sub_pos.mpr hs.2).le
  cases a <;> cases b <;> simp [mul_apply, rot] <;> nlinarith

theorem eig_sq (hq : q ∈ Set.Ioo (0:ℝ) 1) : eig q * eig q = diagonal (law q) := by
  unfold eig
  rw [diagonal_mul_diagonal]
  congr 1
  funext b
  exact mul_self_sqrt (law_pos hq b).le

theorem seed_symm (q s : ℝ) : (seed q s)ᵀ = seed q s := by
  simp [seed, eig, transpose_mul, Matrix.mul_assoc]

theorem seed_sq (hq : q ∈ Set.Ioo (0:ℝ) 1) (hs : s ∈ Set.Ioo (0:ℝ) 1) :
    seed q s * seed q s = rot s * diagonal (law q) * (rot s)ᵀ := by
  rw [seed, rotate_mul (rot_orthogonal hs), eig_sq hq]

theorem seed_mass (hq : q ∈ Set.Ioo (0:ℝ) 1) (hs : s ∈ Set.Ioo (0:ℝ) 1) :
    mass (seed q s) = 1 := by
  rw [mass, pair, seed_symm, seed_sq hq hs, rotate_trace (rot_orthogonal hs), trace_diagonal]
  simp [law]

theorem seed_diag (hq : q ∈ Set.Ioo (0:ℝ) 1) (hs : s ∈ Set.Ioo (0:ℝ) 1) (b : Bool) :
    (seed q s * seed q s) b b = law (spatial q s) b := by
  rw [seed_sq hq hs, mul_apply]
  have ha := sq_sqrt hs.1.le
  have hb := sq_sqrt (sub_pos.mpr hs.2).le
  cases b <;> simp [mul_diagonal, rot, law, spatial] <;>
    nlinarith only [ha,hb,congrArg (fun z ↦ q*z) ha,congrArg (fun z ↦ q*z) hb]

theorem seed_entry (q s : ℝ) :
    seed q s false true = (√(1-q) - √q) * √s * √(1-s) := by
  rw [seed, mul_apply]
  simp [eig, mul_diagonal, rot, law]
  ring

theorem seed_contrast (hq : q ∈ Set.Ioo (0:ℝ) 1) (hs : s ∈ Set.Ioo (0:ℝ) 1) :
    contrast (seed q s) = 1 - 4 * (√(1-q) - √q)^2 * s * (1-s) := by
  have he : seed q s true false = seed q s false true :=
    congrFun (congrFun (seed_symm q s) false) true
  have ht := seed_mass hq hs
  rw [mass_eq] at ht
  have hc : contrast (seed q s) = 1 - 4 * seed q s false true ^ 2 := by
    simp [contrast, bitSign, he] at ht ⊢
    linarith
  rw [hc, seed_entry, mul_pow, mul_pow, sq_sqrt hs.1.le, sq_sqrt (sub_pos.mpr hs.2).le]
  ring

end TruthMines.Results.BinarySidon
