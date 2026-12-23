module

public import TruthMines.KugaSatakeContractions.Trace

/-!
# All Hodge morphisms as trace contractions

For two rational polarized Hodge structures of K3 type without rational
(1,1) classes, the Hodge morphisms, viewed as pairings, are exactly the
span of contractions of the two given Kuga–Satake tensors. Both directions
are proved for arbitrary endomorphism fields, polarizations and period axes.
-/

@[expose] public section
noncomputable section

namespace TruthMines.KugaSatakeContractions

namespace KS

open CliffordAlgebra
open scoped TensorProduct

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

namespace Descent

variable {W : Type*} [AddCommGroup W] [Module ℚ W]
  {q : QuadraticForm ℚ V} {r : QuadraticForm ℚ W}
  {P : Frame (realForm q)} {T : Frame (realForm r)}

variable {e : V} {d : W} {f : V →ₗ[ℚ] W} [FiniteDimensional ℚ W]

theorem contraction_of_through (hd : r d ≠ 0)
    (h : (fun x => Spin.kappa r d (f x)) ∈ through P T e) :
    (fun x y => QuadraticMap.polar r (f x) y) ∈ contractions P T e d := by
  let : FiniteDimensional ℚ (even r) := even_finite r
  have hn : (Module.finrank ℚ (even r) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  have hm := (contractions P T e d).smul_mem (r d * Module.finrank ℚ (even r))⁻¹
    ((contractions P T e d).smul_mem 2 (contract_mem d h))
  convert hm using 1
  funext x y
  simp only [Pi.smul_apply, smul_eq_mul, contract, Spin.kappa_trace]
  rw [mul_right_comm (r d), inv_mul_cancel_left₀ (mul_ne_zero hd hn)]

theorem hodge_of_contraction (ht : T.NegativeComplement)
    (h : (fun x y => QuadraticMap.polar r (f x) y) ∈ contractions P T e d) :
    HodgeMap P T f := hodge_of_pairing ht (span_invariant h)

variable [FiniteDimensional ℚ V]

/-- For an arbitrary rational map, Hodge compatibility can be tested either
by the weight-one conjugation span or by the trace contraction span. -/
theorem characterize (hp : P.NegativeComplement) (ht : T.NegativeComplement)
    (hp' : P.Full) (ht' : T.Full) (he : q e ≠ 0) (hd : r d ≠ 0) (f : V →ₗ[ℚ] W) :
    (HodgeMap P T f ↔ (fun x => Spin.kappa r d (f x)) ∈ through P T e) ∧
    (HodgeMap P T f ↔ (fun x y => QuadraticMap.polar r (f x) y) ∈ contractions P T e d) := by
  have h₁ := fun h : HodgeMap P T f => through_map h hp ht hp' ht' he d
  exact ⟨⟨h₁, fun h => hodge_of_contraction ht (contraction_of_through hd h)⟩,
    ⟨fun h => contraction_of_through hd (h₁ h), hodge_of_contraction ht⟩⟩

end Descent

end KS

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
    obtain ⟨F, L, _, rfl⟩ := hb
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
weight-one Hodge conjugations. No prior identification of V and W is used. -/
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

end TruthMines.KugaSatakeContractions
