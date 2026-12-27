module

public import TruthMines.Results.SymplecticTorus.Tetrahedron
import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section
noncomputable section

open Module
open scoped RealInnerProductSpace

namespace TruthMines.Results.SymplecticTorus.Tetrahedron

open SumZero

abbrev W := PiLp 2 (fun _ : B => T)

def productBasis :=
  (Pi.basis fun _ : B => integralBasis).map (WithLp.linearEquiv 2 ℝ (B → T)).symm

abbrev periods := Submodule.span ℤ (Set.range ⇑productBasis)

lemma periods_iff (x : W) : x ∈ periods ↔ ∀ i, x i ∈ lattice := by
  rw [productBasis.mem_span_iff_repr_mem ℤ]
  simp only [integralBasis.mem_span_iff_repr_mem ℤ,productBasis,Basis.map_repr,
    LinearEquiv.symm_symm]
  exact ⟨fun h i k => h ⟨i,k⟩,fun h k => h k.1 k.2⟩

lemma dimension : finrank ℝ W = 32 := by
  rw [(WithLp.linearEquiv 2 ℝ (B → T)).finrank_eq, finrank_pi_fintype]
  simp [B,dim]

def incl (i : B) : T →ₗ[ℝ] W :=
  (WithLp.linearEquiv 2 ℝ (B → T)).symm.toLinearMap.comp
    (LinearMap.single ℝ (fun _ : B => T) i)

lemma entry (i : B) (x : T) (j : B) : incl i x j = if j = i then x else 0 :=
  PiLp.single_apply 2 T i x j

lemma incl_inj (i : B) : Function.Injective (incl i) := by
  intro x y e
  simpa only [entry,ite_true] using congrArg (fun w : W => w i) e

lemma whole (w : W) : ∑ i, incl i (w i) = w := by
  apply PiLp.ext
  intro i
  rw [WithLp.ofLp_sum,Finset.sum_apply]
  simp [entry]

def operate (k : Wreath) (w : W) : W :=
  WithLp.toLp 2 (fun i => perm (k.left i) (w (k.right.val⁻¹ i)))

lemma op_one (x : W) : operate 1 x = x := by
  apply PiLp.ext
  intro i
  change perm 1 (x i) = x i
  rw [map_one]
  rfl

lemma op_mul (g h : Wreath) (x : W) :
    operate (g * h) x = operate g (operate h x) := by
  apply PiLp.ext
  intro i
  change perm (g.left i * h.left (g.right.val⁻¹ i))
    (x (h.right.val⁻¹ (g.right.val⁻¹ i))) = _
  rw [map_mul]
  rfl

def linear : Wreath →* (W ≃ₗ[ℝ] W) where
  toFun g :=
    { toFun := operate g
      invFun := operate g⁻¹
      left_inv := fun x => by rw [← op_mul,inv_mul_cancel,op_one]
      right_inv := fun x => by rw [← op_mul,mul_inv_cancel,op_one]
      map_add' := fun x y => PiLp.ext fun i => map_add (perm (g.left i)) _ _
      map_smul' := fun a x => PiLp.ext fun i => map_smul (perm (g.left i)) a _ }
  map_one' := LinearEquiv.ext op_one
  map_mul' g h := LinearEquiv.ext (op_mul g h)

lemma coord (g : Wreath) (x : W) (i : B) :
    linear g x i = perm (g.left i) (x (g.right.val⁻¹ i)) := rfl

lemma isometric (g : Wreath) (x y : W) : ⟪linear g x,linear g y⟫ = ⟪x,y⟫ := by
  rw [PiLp.inner_apply,PiLp.inner_apply]
  simp only [coord,iso]
  exact Equiv.sum_comp g.right.val.symm (fun i => ⟪x i,y i⟫)

lemma preserves (g : Wreath) (x : W) (hx : x ∈ periods) : linear g x ∈ periods :=
  (periods_iff _).mpr fun _ => integral _ _ ((periods_iff _).mp hx _)

end TruthMines.Results.SymplecticTorus.Tetrahedron
