-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702ba), Transcendence/Arith/Scale/Basic and Quotient.
-- Generalized the sequence ring and maximal ideal to arbitrary normed fields.
module

public import TruthMines.Core.NumberTheory.Transcendence.Shared.ExpScale
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# The field at an exponential scale

Divide the ring of at most exponentially growing sequences by the
ideal of sequences decaying faster than every exponential.
-/

@[expose] public section
noncomputable section

open Filter

namespace TruthMines.Core.NumberTheory.Transcendence.ExpScale

variable {ι : Type*} (s : ExpScale ι) (K : Type*) [NormedField K]

/-- The algebra of moderate sequences over the underlying normed field. -/
def mildAlgebra : Subalgebra K (ι → K) where
  carrier := {x | s.Mild x}
  algebraMap_mem' a := s.mild_const a
  add_mem' := Mild.add
  mul_mem' := Mild.mul

def tinyIdeal : Ideal (s.mildAlgebra K) where
  carrier := {x | s.Tiny x.val}
  zero_mem' := s.tiny_zero
  add_mem' := Tiny.add
  smul_mem' x _ hy := (show s.Mild x.val from x.property).mul_tiny hy

instance tinyIdeal_maximal : (s.tinyIdeal K).IsMaximal := by
  refine Ideal.isMaximal_iff.mpr ⟨mt (s.tiny_const (1 : K)).mp one_ne_zero, ?_⟩
  intro J x h hx hx'
  obtain ⟨hne, hmi⟩ := s.not_tiny_iff_inv.mp (show ¬s.Tiny x.val from hx)
  let y : s.mildAlgebra K := ⟨_, hmi⟩
  have hxy : 1 - y * x ∈ s.tinyIdeal K :=
    s.tiny_zero.congr' (hne.mono fun i hi ↦ by
      change 0 = 1 - (x.val i)⁻¹ * x.val i
      simp [hi])
  exact (J.sub_mem_iff_left (J.mul_mem_left _ hx')).mp (h hxy)

/-- Residue field for the exponential scale. -/
def Residue := ↥(s.mildAlgebra K) ⧸ s.tinyIdeal K

instance : Field (s.Residue K) := Ideal.Quotient.field _

def residue : s.mildAlgebra K →+* s.Residue K := Ideal.Quotient.mk _

theorem residue_surjective : Function.Surjective (s.residue K) :=
  Ideal.Quotient.mk_surjective

theorem residue_eq_zero (x : s.mildAlgebra K) : s.residue K x = 0 ↔ s.Tiny x.val :=
  Ideal.Quotient.eq_zero_iff_mem

end TruthMines.Core.NumberTheory.Transcendence.ExpScale
