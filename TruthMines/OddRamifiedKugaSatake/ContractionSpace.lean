module

public import TruthMines.OddRamifiedKugaSatake.Characterize

/-!
# Equality of the Hodge and contraction spaces

Every linear combination of the indicated traces represents a
Hodge morphism under the polar pairing. The converse holds for
full periods, with no restrictions on rational Hodge endomorphisms.
-/

@[expose] public section
noncomputable section

namespace TruthMines.OddRamifiedKugaSatake

namespace KS

open CliffordAlgebra
open scoped TensorProduct

variable {V : Type*} [AddCommGroup V] [Module ℚ V]


namespace Descent

variable {W : Type*} [AddCommGroup W] [Module ℚ W]
  {q : QuadraticForm ℚ V} {r : QuadraticForm ℚ W}
  {P : Frame (realForm q)} {T : Frame (realForm r)}


/-- The contraction as a rational bilinear form. -/
def traceBilinear (e : V) (d : W) (F : HodgeHom T P) (L : HodgeHom P T) :
    V →ₗ[ℚ] W →ₗ[ℚ] ℚ :=
  LinearMap.mk₂ ℚ (contract r d (term e F L))
    (fun x y w => by
      simp only [contract, term, map_add, LinearMap.add_comp, LinearMap.comp_add, add_mul])
    (fun a x w => by
      simp only [contract, term, map_smul, LinearMap.smul_comp, LinearMap.comp_smul, smul_mul_assoc])
    (fun x v w => by rw [contract, map_add, mul_add, map_add]; rfl)
    (fun a x w => by rw [contract, map_smul, mul_smul_comm, map_smul]; rfl)

variable {e : V} {d : W} {b : V → W → ℚ}

theorem span_bilinear (h : b ∈ contractions P T e d) :
    ∃ B : V →ₗ[ℚ] W →ₗ[ℚ] ℚ, ∀ x y, B x y = b x y := by
  unfold contractions at h
  induction h using Submodule.span_induction with
  | mem b hb =>
    obtain ⟨F, L, rfl⟩ := hb
    exact ⟨traceBilinear e d F L, fun _ _ => rfl⟩
  | zero => exact ⟨0, fun _ _ => rfl⟩
  | add b c _ _ hb hc =>
    obtain ⟨B, hB⟩ := hb
    obtain ⟨C, hC⟩ := hc
    refine ⟨B + C, fun x y => ?_⟩
    rw [LinearMap.add_apply, LinearMap.add_apply, hB, hC]
    rfl
  | smul a b _ hb =>
    obtain ⟨B, hB⟩ := hb
    refine ⟨a • B, fun x y => ?_⟩
    rw [LinearMap.smul_apply, LinearMap.smul_apply, hB]
    rfl

variable [FiniteDimensional ℚ W]

theorem represents_hodge (ht : T.NegativeComplement) (h : b ∈ contractions P T e d) :
    ∃ f : V →ₗ[ℚ] W, HodgeMap P T f ∧ b = fun x y => QuadraticMap.polar r (f x) y := by
  obtain ⟨B, hB⟩ := span_bilinear h
  have hi := rational_nondegenerate ht
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).mp hi
  let E := LinearEquiv.ofBijective r.polarBilin ⟨hi, hs⟩
  let f := E.symm.toLinearMap.comp B
  have he : b = fun x y => QuadraticMap.polar r (f x) y := by
    funext x y
    rw [← hB]
    exact (DFunLike.congr_fun (E.apply_symm_apply (B x)) y).symm
  exact ⟨f, hodge_of_contraction (P := P) (e := e) (d := d) ht (he ▸ h), he⟩

/-- The space of all Hodge morphisms, viewed as pairings, is exactly
the rational span of traces of the prescribed tensors with rational
weight-one Hodge maps. No prior identification of V and W is used. -/
theorem contraction_space [FiniteDimensional ℚ V]
    (hp : P.NegativeComplement) (ht : T.NegativeComplement)
    (hp' : P.Full) (ht' : T.Full) (he : q e ≠ 0) (hd : r d ≠ 0) :
    b ∈ contractions P T e d ↔
      ∃ f : V →ₗ[ℚ] W, HodgeMap P T f ∧ b = fun x y => QuadraticMap.polar r (f x) y := by
  refine ⟨represents_hodge ht, ?_⟩
  rintro ⟨f, h, rfl⟩
  exact (characterize hp ht hp' ht' he hd f).2.mp h
end Descent

end KS

end TruthMines.OddRamifiedKugaSatake
