module

public import TruthMines.OddRamifiedKugaSatake.KappaProducts
public import TruthMines.OddRamifiedKugaSatake.Unchanged
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Obstruction to a single left and right composition

Even arbitrary linear factors cannot produce the tensor for a
nonproportional form in one term. The proof compares the Clifford
triple products. No choice of the auxiliary vectors removes the
obstruction.
-/

@[expose] public section
noncomputable section

namespace TruthMines.OddRamifiedKugaSatake

namespace KS

open CliffordAlgebra
open scoped TensorProduct

variable {V : Type*} [AddCommGroup V] [Module ℚ V]


namespace Descent

variable {q r : QuadraticForm ℚ V}
  {P : Frame (realForm q)} {T : Frame (realForm r)}

open Spin

theorem equal_dimension (g : (realForm q).IsometryEquiv (realForm r)) :
    Module.finrank ℚ (even q) = Module.finrank ℚ (even r) := by
  let G := (scalarEquiv q).trans ((evenEquiv g).trans (scalarEquiv r).symm)
  simpa only [Module.finrank_baseChange] using G.toLinearEquiv.finrank_eq

variable {e d : V} {L : even r →ₗ[ℚ] even q} {F : even q →ₗ[ℚ] even r}

/-- One term with no Hodge, adjoint or invertibility conditions on
the two linear maps. -/
def OneTerm {q r : QuadraticForm ℚ V} (e d : V)
    (L : even r →ₗ[ℚ] even q) (F : even q →ₗ[ℚ] even r) : Prop :=
  ∀ x c, kappa q e x c = L (kappa r d x (F c))

namespace OneTerm

theorem onto (h : OneTerm e d L F) (he : q e ≠ 0) : Function.Surjective L := by
  intro c
  refine ⟨kappa r d e (F (kappa q e e ((q e * q e)⁻¹ • c))), ?_⟩
  rw [← h e, kappa_square, smul_inv_smul₀ (mul_ne_zero he he)]

theorem middle (h : OneTerm e d L F) (hi : Function.Injective L) (c : even r) :
    (r d * r e) • F (kappa q e e (L c)) = (q e * q e) • kappa r d e c := by
  have e₁ : kappa r d e (F (kappa q e e (L c))) = (q e * q e) • c := by
    apply hi
    rw [← h e, kappa_square, map_smul]
  rw [← kappa_square, e₁, map_smul]

theorem triple (h : OneTerm e d L F) (hi : Function.Injective L) (x : V) (c : even q) :
    (r d * r e) • kappa q e x (kappa q e e (kappa q e x c)) =
    (q e * q e) • L (kappa r d x (kappa r d e (kappa r d x (F c)))) := by
  rw [h x c, h x, ← map_smul, ← map_smul, h.middle hi, map_smul, map_smul]

/-- Conjugating the ternary identities forces equality of their
vector arguments after cross multiplication. -/
theorem vectors (h : OneTerm e d L F) (hi : Function.Injective L)
    (he : q e ≠ 0) (hd : r d ≠ 0) (x : V) :
    r e • (QuadraticMap.polar q x e • x - q x • e) =
      q e • (QuadraticMap.polar r x e • x - r x • e) := by
  apply kappa_injective he
  apply LinearMap.ext
  intro c
  have eq := h.triple hi x c
  rw [kappa_triple, kappa_triple, map_smul L, ← h _ c,
    smul_smul, smul_smul,
    show r d * r e * q e = r d * q e * r e by ring,
    show q e * q e * r d = r d * q e * q e by ring,
    ← smul_smul, ← smul_smul (r d * q e) (q e)] at eq
  rw [map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply]
  exact smul_right_injective _ (mul_ne_zero hd he) eq

theorem ratio (h : OneTerm e d L F) (hi : Function.Injective L)
    (he : q e ≠ 0) (hd : r d ≠ 0) (x : V) : r e * q x = q e * r x := by
  have hv := h.vectors hi he hd x
  rw [smul_sub, smul_sub, smul_smul, smul_smul, smul_smul, smul_smul] at hv
  let a := r e * QuadraticMap.polar q x e - q e * QuadraticMap.polar r x e
  let b := r e * q x - q e * r x
  have e₁ : a • x = b • e := by
    unfold a b
    rw [sub_smul, sub_smul]
    rw [sub_eq_iff_eq_add.mp hv]
    abel
  by_cases ha : a = 0
  · have h₀ : b • e = 0 := e₁.symm.trans (by rw [ha, zero_smul])
    have hn : e ≠ 0 := fun e₀ => he (by rw [e₀, map_zero])
    exact sub_eq_zero.mp ((smul_eq_zero.mp h₀).resolve_right hn)
  · have hx : x = (a⁻¹ * b) • e := by rw [← smul_smul, ← e₁, inv_smul_smul₀ ha]
    rw [hx, QuadraticMap.map_smul, QuadraticMap.map_smul, smul_eq_mul, smul_eq_mul]
    ring

theorem proportional [FiniteDimensional ℚ V] (h : OneTerm e d L F)
    (he : q e ≠ 0) (hd : r d ≠ 0)
    (g : (realForm q).IsometryEquiv (realForm r)) :
    ∃ a : ℚ, a ≠ 0 ∧ ∀ x, r x = a * q x := by
  let : FiniteDimensional ℚ (even q) := even_finite q
  let : FiniteDimensional ℚ (even r) := even_finite r
  have hi := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (equal_dimension g).symm).mpr (h.onto he)
  have hn : r e ≠ 0 := by
    intro hz
    have e₁ := h.ratio hi he hd d
    rw [hz, zero_mul] at e₁
    exact mul_ne_zero he hd e₁.symm
  refine ⟨r e / q e, div_ne_zero hn he, fun x => ?_⟩
  rw [div_mul_eq_mul_div, h.ratio hi he hd, mul_div_cancel_left₀ _ he]

end OneTerm

end Descent

end KS

end TruthMines.OddRamifiedKugaSatake
