module

public import TruthMines.KugaSatakeContractions.LatticeLift
public import TruthMines.KugaSatakeContractions.Contractions

/-!
# Holomorphic maps on the Kuga–Satake tori

For each polarization we realize the even Clifford structure on an actual
complex torus. The generators below use analytic group homomorphisms of
these quotients and their induced rational actions. An integral multiple
of every weight-one morphism is such an action.
-/

@[expose] public section
noncomputable section

namespace TruthMines.KugaSatakeContractions

namespace KS

open CliffordAlgebra
open scoped TensorProduct

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

namespace Descent

open Tori

variable {W : Type*} [AddCommGroup W] [Module ℚ W]
  {q : QuadraticForm ℚ V} {r : QuadraticForm ℚ W}
  {P : Frame (realForm q)} {T : Frame (realForm r)}

abbrev KSTorus (P : Frame (realForm q)) := Model (complexStructure P)

/-- The coordinates and marked full lattice required to form the torus
exist for every period and rational form in finite dimension. -/
theorem ks_exists [FiniteDimensional ℚ V] (P : Frame (realForm q)) : Nonempty (KSTorus P) := by
  let : FiniteDimensional ℚ (even q) := even_finite q
  exact model_exists _ (complexStructure_square P)

variable {M : KSTorus P} {N : KSTorus T}

theorem extend_scalar (L : even q →ₗ[ℚ] even r) (z : Space (even q)) :
    extend L (scalarEquiv q z) = scalarEquiv r (L.baseChange ℝ z) := by
  change scalarEquiv r (L.baseChange ℝ ((scalarEquiv q).symm (scalarEquiv q z))) = _
  rw [AlgEquiv.symm_apply_apply]

/-- The weight-one map induced by an actual torus homomorphism. -/
def onWeightOne (f : M.Hom N) : HodgeHom P T where
  rational := f.action
  realMap := extend f.action
  agrees := extend_realize f.action
  intertwines c := by
    obtain ⟨z, rfl⟩ := (scalarEquiv q).surjective c
    rw [← scalarEquiv_complex, extend_scalar, f.action_commutes, scalarEquiv_complex, extend_scalar]

/-- Compose with a pair of holomorphic maps on the tori, using
the rational actions induced by their lifts. -/
def analyticTerm (e : V) (F : N.Hom M) (L : M.Hom N) (x : V) :
    Module.End ℚ (even r) :=
  L.action.comp ((Spin.kappa q e x).comp F.action)

def analyticSpan (M : KSTorus P) (N : KSTorus T) (e : V) :
    Submodule ℚ (V → Module.End ℚ (even r)) :=
  Submodule.span ℚ {k | ∃ F : N.Hom M, ∃ L : M.Hom N, k = analyticTerm e F L}

def analyticPairings (M : KSTorus P) (N : KSTorus T) (e : V) (d : W) :
    Submodule ℚ (V → W → ℚ) :=
  Submodule.span ℚ {b | ∃ F : N.Hom M, ∃ L : M.Hom N,
    b = contract r d (analyticTerm e F L)}

theorem term_multiple (M : KSTorus P) (N : KSTorus T) (e : V)
    (F : HodgeHom T P) (L : HodgeHom P T) :
    ∃ a : ℚ, a ≠ 0 ∧ ∃ A : N.Hom M, ∃ B : M.Hom N, a • term e F L = analyticTerm e A B := by
  obtain ⟨m, hm, A, ha⟩ := N.realize_multiple M F.rational F.commutes_complex
  obtain ⟨n, hn, B, hb⟩ := M.realize_multiple N L.rational L.commutes_complex
  refine ⟨(n : ℚ) * m, mul_ne_zero (Nat.cast_ne_zero.mpr hn) (Nat.cast_ne_zero.mpr hm), A, B, ?_⟩
  funext x
  apply LinearMap.ext
  intro c
  rw [Pi.smul_apply, LinearMap.smul_apply, term, analyticTerm, ha, hb]
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_nsmul, mul_smul, Nat.cast_smul_eq_nsmul]
  rw [smul_comm n m]

theorem analytic_span_eq (M : KSTorus P) (N : KSTorus T) (e : V) :
    analyticSpan M N e = through P T e := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro k ⟨F, L, rfl⟩
    exact Submodule.subset_span ⟨onWeightOne F, onWeightOne L, rfl⟩
  · apply Submodule.span_le.mpr
    rintro k ⟨F, L, rfl⟩
    obtain ⟨a, ha, A, B, h⟩ := term_multiple M N e F L
    rw [← inv_smul_smul₀ ha (term e F L), h]
    exact (analyticSpan M N e).smul_mem _ (Submodule.subset_span ⟨A, B, rfl⟩)

theorem analytic_pairings_eq (M : KSTorus P) (N : KSTorus T) (e : V) (d : W) :
    analyticPairings M N e d = contractions P T e d := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro b ⟨F, L, rfl⟩
    exact Submodule.subset_span ⟨onWeightOne F, onWeightOne L, rfl⟩
  · apply Submodule.span_le.mpr
    rintro b ⟨F, L, rfl⟩
    obtain ⟨a, ha, A, B, h⟩ := term_multiple M N e F L
    have hb : a • contract r d (term e F L) = contract r d (analyticTerm e A B) := by
      rw [← h]
      funext x y
      simp only [contract, Pi.smul_apply, smul_mul_assoc, map_smul]
    rw [← inv_smul_smul₀ ha (contract r d (term e F L)), hb]
    exact (analyticPairings M N e d).smul_mem _ (Submodule.subset_span ⟨A, B, rfl⟩)

end Descent

end KS

end TruthMines.KugaSatakeContractions
