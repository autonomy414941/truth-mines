module

public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.Plane

/-!
# Rational Kuga–Satake comparison on the entire period domain

The maps preserve the actual complex structures. They are chosen once
over the rationals, before the oriented positive plane is specified.
-/

@[expose] public section

namespace TruthMines.MixedRamification

noncomputable section

namespace KS

open CliffordAlgebra
open scoped TensorProduct

variable {V : Type*} [AddCommGroup V] [Module ℚ V]
variable {q r : QuadraticForm ℚ V} {D C : Module.End ℚ V} {d : ℚ}

/-- A uniform comparison of two specified Kuga–Satake tensors.
The four maps are rational, independent of the point in the period domain.
The real structures on both sides come from oriented orthonormal bases
of the very same plane. -/
def Compares (q r : QuadraticForm ℚ V) (D C : Module.End ℚ V) (d : ℚ) (v w : V) : Prop :=
  ∃ (i j : H q ≃ₗ[ℚ] H r) (p n : H q →ₗ[ℚ] H r),
    p + n = i.toLinearMap ∧
    (∀ x u, κ q v x u = j.symm (κ r w x (p u) + κ r w (C x) (n u))) ∧
    ∀ (x y : ℝ ⊗[ℚ] V) (t : ℝ), t^2 = (d : ℝ) →
      D.baseChange ℝ x = t • x → D.baseChange ℝ y = t • y → UnitPlane q x y →
      ∃ z : ℝ, 0 < z ∧ UnitPlane r (z • x) (z • y) ∧
        PreservesComplex q r x y (z • x) (z • y) i.toLinearMap ∧
        PreservesComplex r q (z • x) (z • y) x y j.symm.toLinearMap ∧
        PreservesComplex q r x y (z • x) (z • y) p ∧
        PreservesComplex q r x y (z • x) (z • y) n

theorem PreservesComplex.symm {x y z t : ℝ ⊗[ℚ] V} {j : H q ≃ₗ[ℚ] H r}
    (h : PreservesComplex q r x y z t j.toLinearMap) :
    PreservesComplex r q z t x y j.symm.toLinearMap := by
  intro u
  let f := j.toLinearMap.baseChange ℝ
  let g := j.symm.toLinearMap.baseChange ℝ
  have hfg (a) : f (g a) = a := by
    change (j.toLinearMap.baseChange ℝ ∘ₗ j.symm.toLinearMap.baseChange ℝ) a = _
    rw [← LinearMap.baseChange_comp, show j.toLinearMap ∘ₗ j.symm.toLinearMap = LinearMap.id by
      apply LinearMap.ext; exact j.apply_symm_apply, LinearMap.baseChange_id]
    rfl
  have hgf (a) : g (f a) = a := by
    change (j.symm.toLinearMap.baseChange ℝ ∘ₗ j.toLinearMap.baseChange ℝ) a = _
    rw [← LinearMap.baseChange_comp, show j.symm.toLinearMap ∘ₗ j.toLinearMap = LinearMap.id by
      apply LinearMap.ext; exact j.symm_apply_apply, LinearMap.baseChange_id]
    rfl
  have e : f (rotation q x y (g u)) = rotation r z t (f (g u)) := h _
  rw [hfg] at e
  change g (rotation r z t u) = rotation q x y (g u)
  rw [← e, hgf]

theorem baseChange_lincomb {a b : ℚ} (e : ∀ x, C x = a • x + b • D x)
    (x : ℝ ⊗[ℚ] V) :
    C.baseChange ℝ x = (a : ℝ) • x + (b : ℝ) • D.baseChange ℝ x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, hx, hy, map_add, smul_add, smul_add, add_add_add_comm]
  | tmul c x =>
    rw [LinearMap.baseChange_tmul, e, TensorProduct.tmul_add, TensorProduct.tmul_smul,
      TensorProduct.tmul_smul, LinearMap.baseChange_tmul, TensorProduct.smul_tmul',
      TensorProduct.smul_tmul', Rat.smul_def, Rat.smul_def,
      TensorProduct.smul_tmul' (a : ℝ), TensorProduct.smul_tmul' (b : ℝ), smul_eq_mul, smul_eq_mul]

theorem Change.compares {B : Module.End ℚ V} (h : Change q r D C d) (g : Change r q D B d)
    (hbc : ∀ x, B (C x) = x) (hcb : ∀ x, C (B x) = x)
    (hpos : ∃ a b : ℚ, (∀ x, C x = a • x + b • D x) ∧
      ∀ t : ℝ, t^2 = (d : ℝ) → 0 < (a : ℝ) + (b : ℝ)*t)
    {v w : V} (hv : q v ≠ 0) (hw : r w ≠ 0) : Compares q r D C d v w := by
  obtain ⟨i,j,hi,hj,hp,hn,he⟩ := h.comparison g hbc hcb hv hw
  refine ⟨i, j, i.toLinearMap.comp h.src.plus, i.toLinearMap.comp h.src.minus,
    ?_, he, ?_⟩
  · apply LinearMap.ext
    intro u
    rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, ← map_add, h.src.split]
  intro x y t ht hx hy hxy
  obtain ⟨a,b,e,hc⟩ := hpos
  let c := (a : ℝ) + (b : ℝ)*t
  have hc' : 0 < c := hc t ht
  have hcx : C.baseChange ℝ x = c • x := by
    rw [baseChange_lincomb e, hx, smul_smul, ← add_smul]
  have hcy : C.baseChange ℝ y = c • y := by
    rw [baseChange_lincomb e, hy, smul_smul, ← add_smul]
  exact ⟨Real.sqrt c, Real.sqrt_pos.2 hc', hxy.change h hc' hcx hcy,
    hi.complex h.src.nonzero ht hx hy hcx hc',
    (hj.complex h.src.nonzero ht hx hy hcx hc').symm,
    hp.complex h.src.nonzero ht hx hy hcx hc',
    hn.complex h.src.nonzero ht hx hy hcx hc'⟩

end KS

end

end TruthMines.MixedRamification
