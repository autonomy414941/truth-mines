module

public import TruthMines.LatticeSpectralCondition.Forward
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SpacetimeCalculus

/-!
# The positive transfer and the joint functional calculus
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.LatticeSpectralCondition.Kernel.Positive

open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.SpacetimeSpectrum
open scoped ComplexOrder
open UniformSpace

variable {ι : Type*} {F : Correlation ι} (h : Positive F)

/-- The physically completed space of the lattice kernel. -/
abbrev Hilbert := FormDomain.PhysicalHilbert h.form

abbrev q := FormDomain.quantize h.form

/-- All joint shifts, including the one-step physical transfer. -/
def op (d : Index) : h.Hilbert →L[ℂ] h.Hilbert :=
  ((h.move d).mkContinuous 1 (by
    intro p
    simpa only [one_mul] using h.move_contracts d p)).completion

theorem op_q (d : Index) (p : Tests ι) : h.op d (h.q p) = h.q (slide d p) :=
  ContinuousLinearMap.completion_apply_coe _ (h.vec p)

theorem op_le (d : Index) : ‖h.op d‖ ≤ 1 := by
  apply (h.op d).opNorm_le_bound zero_le_one
  intro x
  rw [one_mul]
  refine (FormDomain.denseRange_quantize h.form).induction_on
    (p := fun y => ‖h.op d y‖ ≤ ‖y‖) x (isClosed_le (h.op d).continuous.norm continuous_norm) ?_
  intro p
  change ‖h.op d (h.q p)‖ ≤ ‖h.q p‖
  rw [op_q]
  change ‖(h.vec (slide d p) : Completion (FormDomain h.form))‖ ≤
    ‖(h.vec p : Completion (FormDomain h.form))‖
  rw [Completion.norm_coe, Completion.norm_coe]
  exact h.move_contracts d (h.vec p)

theorem op_zero : h.op 0 = 1 := by
  apply ContinuousLinearMap.ext
  intro x
  refine (FormDomain.denseRange_quantize h.form).induction_on
    (p := fun y => h.op 0 y = y) x (isClosed_eq (h.op 0).continuous continuous_id) ?_
  intro p
  exact (h.op_q 0 p).trans (congrArg h.q (slide_zero p))

theorem op_add (a b : Index) : h.op (a+b) = h.op a * h.op b := by
  apply ContinuousLinearMap.ext
  intro x
  refine (FormDomain.denseRange_quantize h.form).induction_on
    (p := fun y => h.op (a+b) y = h.op a (h.op b y)) x
    (isClosed_eq (h.op (a+b)).continuous ((h.op a).continuous.comp (h.op b).continuous)) ?_
  intro p
  change h.op (a+b) (h.q p) = h.op a (h.op b (h.q p))
  rw [op_q, op_q, op_q, slide_add]

theorem op_star (n : ℕ) (a : Fin 3 → ℤ) :
    star (h.op (n,a)) = h.op (n,-a) := by
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  induction x, y using Completion.induction_on₂ with
  | hp => apply isClosed_eq <;> fun_prop
  | ih x y =>
    change inner ℂ (h.op (n,a) (h.q (h.raw x))) (h.q (h.raw y)) =
      inner ℂ (h.q (h.raw x)) (h.op (n,-a) (h.q (h.raw y)))
    rw [op_q, op_q]
    exact (FormDomain.inner_quantize h.form _ _).trans ((slide_adjoint _ _ _ _).trans
      (FormDomain.inner_quantize h.form _ _).symm)

theorem op_positive : (h.op (1,0)).IsPositive := by
  apply (ContinuousLinearMap.isPositive_iff' _).mpr
  refine ⟨by show star _ = _; rw [op_star, neg_zero], fun x => ?_⟩
  refine (FormDomain.denseRange_quantize h.form).induction_on
    (p := fun y => 0 ≤ inner ℂ (h.op (1,0) y) y) x
    (isClosed_le continuous_const ((h.op (1,0)).continuous.inner continuous_id)) ?_
  intro p
  change 0 ≤ inner ℂ (h.op (1,0) (h.q p)) (h.q p)
  rw [op_q]
  exact (FormDomain.inner_quantize h.form _ _).symm ▸ slide_positive h p

/-- The two-sided spatial shifts inside the bounded-operator algebra. -/
def spatial : AddChar (Fin 3 → ℤ) (unitary (h.Hilbert →L[ℂ] h.Hilbert)) where
  toFun a := ⟨h.op (0,a), by
    rw [Unitary.mem_iff, op_star, ← op_add, ← op_add]
    simp
    exact h.op_zero⟩
  map_zero_eq_one' := Subtype.ext h.op_zero
  map_add_eq_mul' a b := Subtype.ext (h.op_add (0,a) (0,b))

/-- A single joint functional calculus for the entire label family. -/
theorem has_calculus :
    ∃ Φ : C(SpectralBox, ℂ) →⋆ₐ[ℂ] (h.Hilbert →L[ℂ] h.Hilbert),
      ∀ n a, Φ (kernel n a) = h.op (n,a) := by
  have hc (a : Fin 3 → ℤ) :
      Commute (h.op (1,0)) ((h.spatial a).val) := by
    change h.op (1,0) * h.op (0,a) = h.op (0,a) * h.op (1,0)
    rw [← op_add, ← op_add, add_comm]
  obtain ⟨Φ, ht, hs⟩ := joint_calculus _ h.op_positive (h.op_le _) h.spatial hc
  have hp (n : ℕ) : h.op (1,0) ^ n = h.op (n,0) := by
    induction n with
    | zero => exact (pow_zero _).trans h.op_zero.symm
    | succ n ih => rw [pow_succ, ih, ← op_add]; simp
  refine ⟨Φ, fun n a => ?_⟩
  rw [kernel, map_mul, map_pow, ht, hp, hs]
  change h.op (n,0) * h.op (0,a) = _
  rw [← op_add]
  simp

end TruthMines.LatticeSpectralCondition.Kernel.Positive
