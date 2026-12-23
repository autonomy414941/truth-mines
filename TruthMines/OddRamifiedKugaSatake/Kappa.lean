module

public import TruthMines.OddRamifiedKugaSatake.EvenMap

/-!
# Transport of the standard even-Clifford Kuga–Satake tensor

Use the right auxiliary vector convention. The tensor acts on the
actual even algebra. We keep the two auxiliary vectors independent
and compute the even right-multiplication correction explicitly.
-/

@[expose] public section
noncomputable section

namespace TruthMines.OddRamifiedKugaSatake

namespace Spin

open CliffordAlgebra

variable {K V W : Type*} [Field K] [AddCommGroup V] [AddCommGroup W]
  [Module K V] [Module K W] {q : QuadraticForm K V} {r : QuadraticForm K W}

theorem sandwich_even (x e : V) (c : even q) : ι q x * c.val * ι q e ∈ even q := by
  have hc : c.val ∈ evenOdd q 0 := c.property
  have h := SetLike.mul_mem_graded
    (SetLike.mul_mem_graded (ι_mem_evenOdd_one q x) hc) (ι_mem_evenOdd_one q e)
  rw [show (1 : ZMod 2) + 0 + 1 = 0 by decide] at h
  exact h

/-- The standard tensor sends x to the endomorphism c ↦ x c e of C⁺. -/
def kappa (q : QuadraticForm K V) (e : V) : V →ₗ[K] Module.End K (even q) :=
  LinearMap.mk₂ K (fun x c => (⟨ι q x * c.val * ι q e, sandwich_even x e c⟩ : even q))
    (fun x y c => by
      apply Subtype.ext
      simp [add_mul])
    (fun a x c => by
      apply Subtype.ext
      simp)
    (fun x c d => by
      apply Subtype.ext
      simp [mul_add, add_mul])
    (fun a x c => by
      apply Subtype.ext
      simp)

@[simp] theorem kappa_val (e x : V) (c : even q) :
    (kappa q e x c : CliffordAlgebra q) = ι q x * c.val * ι q e := rfl

/-- The right correction is the even element d⁻¹g(e). -/
def correction (g : q.IsometryEquiv r) (e : V) (d : W) : even r :=
  (r d)⁻¹ • (even.ι r).bilin d (g e)

theorem change_auxiliary (d y x : W) (hd : r d ≠ 0) (c : even r) :
    kappa r d x c * ((r d)⁻¹ • (even.ι r).bilin d y) = kappa r y x c := by
  apply Subtype.ext
  change ι r x * c.val * ι r d * ((r d)⁻¹ • (ι r d * ι r y)) =
    ι r x * c.val * ι r y
  rw [mul_smul_comm, mul_assoc (ι r x * c.val), ← mul_assoc (ι r d),
    ι_sq_scalar, ← Algebra.smul_def, mul_smul_comm, inv_smul_smul₀ hd]

theorem transport (g : q.IsometryEquiv r) (e x : V) (d : W) (hd : r d ≠ 0)
    (c : even q) :
    kappa q e x c = (evenEquiv g).symm
      (kappa r d (g x) (evenEquiv g c) * correction g e d) := by
  apply (evenEquiv g).injective
  rw [AlgEquiv.apply_symm_apply, correction, change_auxiliary d (g e) (g x) hd]
  apply Subtype.ext
  rw [evenEquiv_val, kappa_val, kappa_val, evenEquiv_val, map_mul, map_mul]
  simp only [equivOfIsometry_apply, map_apply_ι]
  rfl

end Spin

end TruthMines.OddRamifiedKugaSatake
