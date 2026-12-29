/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Binary Weyl operators on the finite qubit Hilbert space

The actual signed real representatives Z^b X^a on the Euclidean computational
basis, and their Hermitian phase representatives, are used by the stabilizer
energy and local-channel barrier proofs. The dot products are Mathlib's usual
matrix dot products; no duplicate bilinear pairing is introduced.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Core.InformationTheory.Quantum.BinaryWeyl

open Finset Matrix
open scoped InnerProductSpace

abbrev Bits (n : ℕ) := Fin n → ZMod 2
abbrev Word (n : ℕ) := Bits n × Bits n
abbrev Vec (n : ℕ) := EuclideanSpace ℂ (Bits n)
abbrev Op (n : ℕ) := Module.End ℂ (Vec n)

variable {n : ℕ}

/-- The real representative Z^b X^a. The phase of the representative
does not affect its eigenspaces. -/
def pauli (p : Word n) : Op n where
  toFun v := WithLp.toLp 2 fun x =>
    (if dotProduct p.2 x = 0 then (1 : ℂ) else -1) * v (x + p.1)
  map_add' v w := by
    apply PiLp.ext
    intro x
    exact mul_add _ _ _
  map_smul' c v := by
    apply PiLp.ext
    intro x
    exact mul_left_comm _ c _

theorem pauli_apply (p : Word n) (u : Vec n) (x : Bits n) :
    pauli p u x = (if dotProduct p.2 x = 0 then (1 : ℂ) else -1) * u (x + p.1) := rfl

theorem bits_self (a : Bits n) : a + a = 0 := by
  funext j
  exact CharTwo.add_self_eq_zero (a j)

def sign (z : ZMod 2) : ℂ := if z = 0 then 1 else -1

private theorem binary (z : ZMod 2) : z = 0 ∨ z = 1 := by
  exact (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) z

theorem sign_eq_one (a : ZMod 2) :
    sign a = if a = 1 then (-1 : ℂ) else 1 := by
  rcases binary a with rfl | rfl <;> norm_num [sign]

theorem sign_add (z w : ZMod 2) : sign (z + w) = sign z * sign w := by
  rcases binary z with rfl | rfl <;> rcases binary w with rfl | rfl <;>
    simp [sign, CharTwo.add_self_eq_zero]

theorem opposite_signs (x : ZMod 2) : sign x * sign x = 1 := by
  rw [← sign_add, CharTwo.add_self_eq_zero]
  rfl

theorem sign_conj (x : ZMod 2) : (starRingEnd ℂ) (sign x) = sign x := by
  by_cases h : x = 0 <;> simp [sign,h]

theorem sign_opp {z w : ZMod 2} (h : z ≠ w) : sign z = -sign w := by
  rcases binary z with rfl | rfl <;> rcases binary w with rfl | rfl <;>
    simp_all [sign]

theorem pauli_comp (p q : Word n) (v : Vec n) :
    pauli p (pauli q v) = sign (dotProduct q.2 p.1) • pauli (p + q) v := by
  apply PiLp.ext
  intro x
  change sign (dotProduct p.2 x) * (sign (dotProduct q.2 (x + p.1)) * v (x + p.1 + q.1)) =
    sign (dotProduct q.2 p.1) * (sign (dotProduct (p.2 + q.2) x) * v (x + (p.1 + q.1)))
  rw [dotProduct_add, add_dotProduct, sign_add, sign_add, add_assoc]
  ring

theorem pauli_inner (p : Word n) (v w : Vec n) :
    ⟪pauli p v, pauli p w⟫_ℂ = ⟪v, w⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  apply Fintype.sum_equiv (Equiv.addRight p.1)
  intro x
  change ⟪sign (dotProduct p.2 x) • v (x + p.1),
      sign (dotProduct p.2 x) • w (x + p.1)⟫_ℂ = ⟪v (x + p.1), w (x + p.1)⟫_ℂ
  rw [inner_smul_left, inner_smul_right, ← mul_assoc, sign_conj, opposite_signs, one_mul]

theorem pauli_sq (p : Word n) (v : Vec n) :
    pauli p (pauli p v) = sign (dotProduct p.2 p.1) • v := by
  rw [pauli_comp]
  have hp : p + p = 0 := Prod.ext (bits_self _) (bits_self _)
  have hzero : pauli (0 : Word n) v = v := by
    apply PiLp.ext
    intro x
    simp [pauli_apply, dotProduct]
  rw [hp, hzero]

def phase (p : Word n) : ℂ := if dotProduct p.2 p.1 = 0 then 1 else Complex.I

theorem phase_norm (p : Word n) : ‖phase p‖ = 1 := by
  unfold phase
  split <;> simp

theorem phase_ne (p : Word n) : phase p ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [phase_norm]; exact one_ne_zero)


/-- Hermitian Pauli involution used to split a vector into its eigenspaces. -/
def spin (p : Word n) : Op n := phase p • pauli p

theorem spin_apply (p : Word n) (v : Vec n) : spin p v = phase p • pauli p v := rfl

theorem spin_sq (p : Word n) (v : Vec n) : spin p (spin p v) = v := by
  rw [spin_apply, spin_apply, map_smul, pauli_sq, smul_smul, smul_smul]
  by_cases h : dotProduct p.2 p.1 = 0 <;> simp [phase, sign, h, Complex.I_mul_I]

theorem spin_inner (p : Word n) (v w : Vec n) :
    ⟪spin p v, spin p w⟫_ℂ = ⟪v, w⟫_ℂ := by
  rw [spin_apply, spin_apply, inner_smul_left, inner_smul_right, ← mul_assoc,
    Complex.conj_mul', phase_norm, pauli_inner]
  simp

theorem spin_move {p q : Word n} (h : dotProduct p.2 q.1 = dotProduct q.2 p.1) (v : Vec n) :
    pauli q (spin p v) = spin p (pauli q v) := by
  rw [spin_apply, map_smul, pauli_comp, spin_apply, pauli_comp, add_comm q p,
    show dotProduct p.2 q.1 = _ from h]

theorem spin_flip {p q : Word n} (h : dotProduct p.2 q.1 ≠ dotProduct q.2 p.1) (v : Vec n) :
    pauli q (spin p v) = -spin p (pauli q v) := by
  rw [spin_apply, map_smul, pauli_comp, spin_apply, pauli_comp, add_comm q p,
    sign_opp (show dotProduct p.2 q.1 ≠ _ from h), neg_smul, smul_neg]

theorem spin_commute {p q : Word n} (h : dotProduct p.2 q.1 = dotProduct q.2 p.1) (v : Vec n) :
    spin q (spin p v) = spin p (spin q v) := by
  rw [spin_apply q, spin_move h, spin_apply q, map_smul]

def Definite (p : Word n) (v : Vec n) : Prop := spin p v = v ∨ spin p v = -v

theorem Definite.smul {p : Word n} {v : Vec n} (h : Definite p v) (c : ℂ) :
    Definite p (c • v) := by
  unfold Definite
  rw [map_smul]
  rcases h with h | h
  · exact Or.inl (by rw [h])
  · exact Or.inr (by rw [h, smul_neg])

theorem Definite.eigen {p : Word n} {v : Vec n} (h : Definite p v) :
    ∃ c : ℂ, pauli p v = c • v := by
  have hn : phase p ≠ 0 := phase_ne p
  have he : pauli p v = (phase p)⁻¹ • spin p v := by rw [spin_apply, inv_smul_smul₀ hn]
  rcases h with h | h
  · exact ⟨(phase p)⁻¹, by rw [he, h]⟩
  · exact ⟨-(phase p)⁻¹, by rw [he, h, smul_neg, neg_smul]⟩

theorem Definite.zero {p q : Word n} {v : Vec n} (h : Definite p v) (hc : dotProduct p.2 q.1 ≠ dotProduct q.2 p.1) :
    ⟪v, pauli q v⟫_ℂ = 0 := by
  have h₁ : ⟪spin p v, pauli q (spin p v)⟫_ℂ = -⟪v, pauli q v⟫_ℂ := by
    rw [spin_flip hc, inner_neg_right, spin_inner]
  have h₂ : ⟪v, pauli q v⟫_ℂ = -⟪v, pauli q v⟫_ℂ := by
    rcases h with h | h <;> simpa [h] using h₁
  exact self_eq_neg.mp h₂



end TruthMines.Core.InformationTheory.Quantum.BinaryWeyl
