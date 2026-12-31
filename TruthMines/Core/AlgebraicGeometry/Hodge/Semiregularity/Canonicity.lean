module

public import TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity.Correction
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Abel

/-!
# Canonicity of the obstruction

Changing an input representative by the Lie ideal or by a cochain
in the kernel leaves the obstruction unchanged. Thus its vanishing is
an intrinsic criterion for an actual lift through the small extension.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity.Pair.Lift

open TensorProduct

variable {K B R : Type*} [Field K] [CommRing B] [Algebra K B] [Ring R] [Algebra K R]
  {P : Pair K R} {m J : Ideal B} {x y : B ⊗[K] R}

variable [CharZero K]

private theorem square_difference (h : P.Lift m J x) (g : P.Lift m J y)
    (he : x-y ∈ coefficients (⊤ : Ideal B) P.I ⊔ coefficients J (⊤ : Submodule K R)) :
    x*x - y*y ∈ coefficients (⊤ : Ideal B) P.I := by
  obtain ⟨v,hv,z,hz,e⟩ := Submodule.mem_sup.mp he
  have hw := Submodule.add_mem _ h.point g.point
  have ha : P.signB B (x-y) * (x+y) - (x+y) * (x-y) ∈ coefficients (⊤ : Ideal B) P.I := by
    rw [← e,map_add,add_mul,mul_add (x+y),
      coefficients.kill (show J*m = ⊥ by rw [mul_comm,h.small.annihilated])
        (P.signB_mem hz) hw,coefficients.kill h.small.annihilated hw hz,add_zero,add_zero]
    exact P.odd_bracket hw hv
  rw [map_sub,P.oddB h.point,P.oddB g.point] at ha
  have hc : (-x - -y)*(x+y) - (x+y)*(x-y) = -(x*x - y*y + (x*x - y*y)) := by noncomm_ring
  rw [hc,Submodule.neg_mem_iff] at ha
  have hu : (2:K) • (x*x-y*y) ∈ coefficients (⊤ : Ideal B) P.I := by rwa [two_smul]
  have hi := Submodule.smul_mem _ (2:K)⁻¹ hu
  rwa [inv_smul_smul₀ (show (2:K) ≠ 0 by norm_num)] at hi

/-- The obstruction depends only on the Maurer–Cartan element of
the quotient DG Lie algebra over the smaller coefficient ring. -/
theorem tensor_eq_of_congr (h : P.Lift m J x) (g : P.Lift m J y)
    (he : x-y ∈ coefficients (⊤ : Ideal B) P.I ⊔ coefficients J (⊤ : Submodule K R)) :
    h.obstructionTensor = g.obstructionTensor := by
  apply subspace_tensor_ext
  intro l
  rw [h.extract_obstructionTensor, g.extract_obstructionTensor, obstruction, obstruction,
    ← sub_eq_zero, ← map_sub, QuotientData.toH_eq_zero]
  refine ⟨extract B l (x-y),coefficients.extract_mem l (Submodule.sub_mem _ h.point g.point),?_⟩
  change extract B l (P.defect x) - extract B l (P.defect y) -
    P.D (extract B l (x-y)) ∈ P.I
  rw [← extract_lTensor, ← map_sub, ← map_sub, defect, defect, map_sub (P.D.lTensor B),
    add_sub_add_comm, add_sub_cancel_left]
  exact coefficients.extract_mem l (h.square_difference g he)

omit [CharZero K] in
theorem tensor_eq_zero_of_solution (h : P.Lift m J x) (g : P.MaurerCartan m x) :
    h.obstructionTensor = 0 := by
  rw [h.tensor_eq_zero]
  intro l
  apply (P.lieQuotient.toH_eq_zero 2 _).mpr
  refine ⟨0,Submodule.zero_mem _,?_⟩
  change extract B l (P.defect x) - P.D 0 ∈ P.I
  rw [map_zero,sub_zero]
  exact coefficients.extract_mem l g.2

/-- The tensor vanishes if and only if a correction with coefficients
in J gives an actual solution. -/
theorem tensor_eq_zero_iff (h : P.Lift m J x) :
    h.obstructionTensor = 0 ↔
      ∃ y, x - y ∈ coefficients J (P.degree 1) ∧ P.MaurerCartan m y := by
  refine ⟨h.lift_of_tensor_eq_zero,?_⟩
  rintro ⟨y,hy,he⟩
  have g : P.Lift m J y := ⟨h.small,he.1,Submodule.mem_sup_left he.2⟩
  rw [h.tensor_eq_of_congr g (Submodule.mem_sup_right (coefficients.mono le_rfl le_top hy))]
  exact g.tensor_eq_zero_of_solution he

end TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity.Pair.Lift
