module

public import TruthMines.Results.StabilizerBarrier.Copies
public import TruthMines.Results.StabilizerBarrier.Cut
import Mathlib.Tactic.Linarith

/-!
# Spectral multiplicities of a threefold compression
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.StabilizerBarrier

open Finset
open scoped InnerProductSpace Classical ComplexConjugate

variable {ρ ν : Type} [Fintype ρ] [Fintype ν] {l m k g : ℕ}

namespace Spectral

abbrev Index (ρ : Type) [Fintype ρ] := Fin (Module.finrank ℂ (Vec ρ))

variable {H : Op ρ} (hs : H.IsSymmetric)

def basis : OrthonormalBasis (Index ρ) ℂ (Vec ρ) := hs.eigenvectorBasis rfl

def level : Index ρ → ℝ := hs.eigenvalues rfl

theorem eigen (i : Index ρ) : H (basis hs i) = (level hs i : ℂ) • basis hs i :=
  hs.apply_eigenvectorBasis rfl i

theorem spectral (v : Vec ρ) :
    energy H v = ∑ i, level hs i * ‖⟪basis hs i, v⟫_ℂ‖ ^ 2 := by
  rw [energy, ← (basis hs).sum_inner_mul_inner v, Complex.re_sum]
  apply sum_congr rfl
  intro i _
  rw [← hs (basis hs i),eigen hs,inner_smul_left,Complex.conj_ofReal,
    ← inner_conj_symm v (basis hs i),mul_left_comm,Complex.conj_mul',
    ← Complex.ofReal_pow,Complex.re_ofReal_mul,Complex.ofReal_re]

def coefficients : Vec (Sector ρ ν) →ₗ[ℂ] (Fin 3 × Index ρ → ℂ) where
  toFun x := fun i => ⟪basis hs i.2, row i.1 x⟫_ℂ
  map_add' x y := by ext i; simp [inner_add_right]
  map_smul' c x := by ext i; simp [inner_smul_right]

theorem mass_eq (x : Vec (Sector ρ ν)) : mass (coefficients hs x) = ‖inside x‖^2 := by
  rw [mass,inside_norm,Fintype.sum_prod_type]
  exact sum_congr rfl fun a _ => (basis hs).sum_sq_norm_inner_right (row a x)

theorem weight_eq (x : Vec (Sector ρ ν)) :
    weight (level hs) (coefficients hs x) = ∑ a, energy H (row a x) := by
  rw [weight,Fintype.sum_prod_type]
  exact sum_congr rfl fun a _ => (spectral hs (row a x)).symm

end Spectral

theorem threefold (P : Submodule ℂ (Vec (Sector ρ ν))) {G : Op (Sector ρ ν)}
    (hs : G.IsSymmetric) (hi : identical G)
    (hl : ∀ x ∈ P, x ≠ 0 → energy G (inside x) < 1/2 * ‖inside x‖^2)
    (hh : ∀ x ∈ Pᗮ, ‖x‖^2 ≤ energy G x) :
    3 ∣ Module.finrank ℂ P := by
  have he := compress_symmetric hs
  apply triple_cut P (Spectral.level he) (Spectral.coefficients he) exterior
  · simp [Sector,Spectral.Index,Vec,finrank_euclideanSpace]
  · intro x hx hn
    rw [Spectral.weight_eq,← compress_energy hi,Spectral.mass_eq]
    exact hl x hx hn
  · intro x hx hb hn
    rw [Spectral.weight_eq,← compress_energy hi,Spectral.mass_eq,inside_of_exterior hb]
    exact lt_of_lt_of_le (by linarith only [pow_pos (norm_pos_iff.mpr hn) 2]) (hh _ hx)

end TruthMines.Results.StabilizerBarrier
