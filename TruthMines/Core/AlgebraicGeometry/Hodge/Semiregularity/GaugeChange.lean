module

public import TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity.GaugeFormula
public import TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity.LieConjugation
public import TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity.SmallExtension
import Mathlib.Tactic.NoncommRing

/-!
# The obstruction is preserved by gauge transformations

We prove the change-of-frame formula in the given curved algebra.
Only Lie stability is used for the ideal, even for changes by
arbitrary units congruent to the identity modulo a nilpotent
parameter ideal.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity.Pair

open TensorProduct

variable {K B C R : Type*} [Field K] [CharZero K] [CommRing B] [Algebra K B]
  [CommRing C] [Algebra K C] [Ring R] [Algebra K R]
  {P : Pair K R} {m J : Ideal B} {x y b : B ⊗[K] R}

omit [CharZero K] in
private theorem even_bracket (hb : b ∈ coefficients m (P.degree 0))
    {v : B ⊗[K] R} (hv : v ∈ coefficients (⊤ : Ideal B) P.I) :
    b*v - v*b ∈ coefficients (⊤ : Ideal B) P.I := by
  apply coefficients.induction hb
  · intro a _ u hu
    apply coefficients.induction hv
    · intro c _ w hw
      have he : u*w-w*u ∈ P.I := by
        simpa [bracket] using P.lie 0 u hu w hw
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        mul_comm c a, ← tmul_sub]
      exact coefficients.tmul Submodule.mem_top he
    · intro c d hc hd
      rw [mul_add, add_mul, add_sub_add_comm]
      exact Submodule.add_mem _ hc hd
  · intro c d hc hd
    rw [add_mul, mul_add, add_sub_add_comm]
    exact Submodule.add_mem _ hc hd

theorem Change.defect_diff (h : P.Change b x y) (hb : b ∈ coefficients m (P.degree 0))
    (hn : IsNilpotent b) (hx : P.Lift m J x) (hy : y ∈ coefficients m (P.degree 1)) :
    P.defect y - P.defect x ∈ coefficients (⊤ : Ideal B) P.I := by
  obtain ⟨v,hv,z,hz,e⟩ := Submodule.mem_sup.mp hx.equation
  have hi : P.curvatureB B + v ∈ coefficients (⊤ : Ideal B) P.I :=
    Submodule.add_mem _ (P.curvature_mem B) hv
  apply difference_of_intertwining _ (fun n _ ha => even_bracket (power_zero_degree hb n) ha)
    hi _ hn
  have he := h.intertwine hb hy
  have hc : P.defect y - P.defect x + (P.defect y - P.defect x) * b =
      b * (P.curvatureB B + P.defect x) - (P.curvatureB B + P.defect x) * b := by
    rw [mul_add, mul_one, add_mul (1 : B ⊗[K] R) b, one_mul] at he
    apply sub_eq_zero.mp
    calc
      _ = (P.curvatureB B + P.defect y + (P.curvatureB B + P.defect y)*b) -
          ((P.curvatureB B + P.defect x) + b*(P.curvatureB B + P.defect x)) := by noncomm_ring
      _ = 0 := sub_eq_zero.mpr he
  rw [hc, ← e, ← add_assoc, mul_add, add_mul,
    coefficients.kill hx.small.annihilated hb hz, coefficients.kill
      (show J*m = ⊥ by rw [mul_comm,hx.small.annihilated]) hz hb, add_zero, add_zero]

theorem Change.lift (h : P.Change b x y) (hb : b ∈ coefficients m (P.degree 0))
    (hn : IsNilpotent b) (hx : P.Lift m J x) (hy : y ∈ coefficients m (P.degree 1)) :
    ∃ g : P.Lift m J y, g.obstructionTensor = hx.obstructionTensor := by
  have he := h.defect_diff hb hn hx hy
  have g : P.Lift m J y := ⟨hx.small,hy,by
    simpa only [sub_add_cancel] using Submodule.add_mem _ (Submodule.mem_sup_left he)
      hx.equation⟩
  refine ⟨g,?_⟩
  apply subspace_tensor_ext
  intro l
  rw [g.extract_obstructionTensor,hx.extract_obstructionTensor,Lift.obstruction,
    Lift.obstruction,← sub_eq_zero, ← map_sub, QuotientData.toH_eq_zero]
  refine ⟨0,Submodule.zero_mem _,?_⟩
  change extract _ l (P.defect y) - extract _ l (P.defect x) - P.D 0 ∈ P.I
  rw [map_zero, sub_zero, ← map_sub]
  exact coefficients.extract_mem l he

omit [CharZero K] in
theorem Change.map (h : P.Change b x y) (q : B →ₐ[K] C) :
    P.Change (q.toLinearMap.rTensor R b) (q.toLinearMap.rTensor R x)
      (q.toLinearMap.rTensor R y) := by
  let f := Algebra.TensorProduct.map q (AlgHom.id K R)
  have H : f (P.D.lTensor B b) = P.D.lTensor C (f b) := by
    clear h
    induction b using TensorProduct.inductionOn with
    | tmul a v => simp [f]
    | add b d hb hd => rw [map_add,map_add,hb,hd,map_add,map_add]
  unfold Change at h
  have he := congrArg f h
  rw [map_mul,map_add,map_one,map_sub,map_mul,map_add,map_one,H] at he
  exact he

end TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity.Pair
