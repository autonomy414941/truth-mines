module

public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.Parity

/-!
# Real multiplication identities for two polarizations

The comparison C=a+bD need not be a scalar. The skew expression
cancels on pairing it with its D-transform.
-/

@[expose] public section

namespace TruthMines.MixedRamification

noncomputable section

namespace KS

open CliffordAlgebra

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {q r : QuadraticForm K V} {D C : Module.End K V} {d : K}

/-- Comparison of the two symmetric forms, over the original field.
C is the multiplier from r to q, lying in the span of 1 and D. -/
structure Change (q r : QuadraticForm K V) (D C : Module.End K V) (d : K) : Prop where
  src : RM q D d
  tgt : RM r D d
  expansion : ∃ a b : K, ∀ x, C x = a • x + b • D x
  relation (x : V) : QuadraticMap.polar r (C x) x = 2 * q x

namespace Change

variable (h : Change q r D C d)

include h

theorem commute (x : V) : D (C x) = C (D x) := by
  obtain ⟨a,b,e⟩ := h.expansion
  rw [e, e (D x), map_add, map_smul, map_smul]

theorem shift (x y : V) :
    pair r (C x) y + d⁻¹ • pair r (D (C x)) (D y) =
      pair r x (C y) + d⁻¹ • pair r (D x) (D (C y)) := by
  obtain ⟨a,b,e⟩ := h.expansion
  simp only [e, map_add, map_smul, h.tgt.square, LinearMap.add_apply, LinearMap.smul_apply,
    smul_add, smul_comm b d, inv_smul_smul₀ h.tgt.nonzero]
  module

theorem swap (x : V) : h.tgt.θ (pair r (C x) x) = pair r x (C x) := by
  obtain ⟨a,b,e⟩ := h.expansion
  rw [RM.θ_pair, e, map_add D, map_smul D, map_smul D, h.tgt.square]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    pair_self, h.tgt.scale, Algebra.algebraMap_eq_smul_one, mul_smul, smul_add,
    smul_comm b d, smul_comm a d,
    inv_smul_smul₀ h.tgt.nonzero]

theorem swap' (x : V) : h.tgt.θ (pair r x (C x)) = pair r (C x) x := by
  rw [← h.swap x, RM.θ_involutive]

theorem sum_pair (x : V) :
    pair r (C x) x + pair r x (C x) = (2 : K) • q x • (1 : H r) := by
  rw [pair_swap, h.relation, Algebra.algebraMap_eq_smul_one, mul_smul]

theorem shift_skew (x y : V) :
    pair r x (D (C y)) - pair r (C x) (D y) +
      (pair r (D x) (C y) - pair r (D (C x)) y) = 0 := by
  obtain ⟨a,b,e⟩ := h.expansion
  simp only [e, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, h.tgt.square]
  module

theorem shift_diag (x : V) : pair r x (D (C x)) = pair r (C x) (D x) := by
  obtain ⟨a,b,e⟩ := h.expansion
  simp only [e, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, h.tgt.square,
    pair_self, h.tgt.scale, Algebra.algebraMap_eq_smul_one, mul_smul]

end Change

end KS

end

end TruthMines.MixedRamification
