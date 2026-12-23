module

public import TruthMines.KugaSatakeContractions.Isogeny
public import TruthMines.KugaSatakeContractions.Contractions

/-!
# Holomorphic isogenies on the Kuga–Satake tori

For each polarization we realize the even Clifford structure on an actual
complex torus. The generators below use analytic isogenies of
these quotients and their induced rational actions. An integral multiple
of every weight-one isomorphism is such an action.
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

/-- The rational inverse of the action of a holomorphic torus homomorphism
intertwines the complex structures as well. -/
theorem inverse_is_hodge (F : N.Hom M) (B : even q →ₗ[ℚ] even r)
    (hl : ∀ c, B (F.action c) = c) (hr : ∀ c, F.action (B c) = c) :
    ∃ L : HodgeHom P T, L.rational = B ∧ InversePair (onWeightOne F) L := by
  let A := (onWeightOne F).realMap
  have hA (c : even r) : A (realize r c) = realize q (F.action c) :=
    (onWeightOne F).agrees c
  have hf (c : even (realForm q)) : A (extend B c) = c := by
    induction c using induction_even with
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | pure a x => rw [map_smul, map_smul, extend_realize, hA, hr]
  have hg (c : even (realForm r)) : extend B (A c) = c := by
    induction c using induction_even with
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | pure a x => rw [map_smul, map_smul, hA, extend_realize, hl]
  have hi : Function.Injective A := Function.LeftInverse.injective (g := extend B) hg
  let L : HodgeHom P T := {
    rational := B
    realMap := extend B
    agrees := extend_realize B
    intertwines := fun c => hi (by
      have h : A (T.J (extend B c)) = P.J (A (extend B c)) :=
        (onWeightOne F).intertwines _
      rw [hf, h, hf]) }
  exact ⟨L, rfl, ⟨hl, hr⟩⟩

/-- The actual isogeny and the inverse of its induced rational map.
The latter is uniquely specified by the two inverse equations. -/
structure Transport (N : KSTorus T) (M : KSTorus P) where
  F : N.Hom M
  isogeny : F.Isogeny
  back : even q →ₗ[ℚ] even r
  left : ∀ c, back (F.action c) = c
  right : ∀ c, F.action (back c) = c

def analyticTerm (e : V) (U : Transport N M) (x : V) : Module.End ℚ (even r) :=
  U.back.comp ((Spin.kappa q e x).comp U.F.action)

/-- Simultaneous conjugation span. -/
def analyticSpan (M : KSTorus P) (N : KSTorus T) (e : V) :
    Submodule ℚ (V → Module.End ℚ (even r)) :=
  Submodule.span ℚ {k | ∃ U : Transport N M, k = analyticTerm e U}

/-- Trace pairings obtained by single isogenies and rational linear
combinations. Each isogeny acts by conjugation. -/
def analyticPairings (M : KSTorus P) (N : KSTorus T) (e : V) (d : W) :
    Submodule ℚ (V → W → ℚ) :=
  Submodule.span ℚ {b | ∃ U : Transport N M, b = contract r d (analyticTerm e U)}

theorem realizes_conjugation (M : KSTorus P) (N : KSTorus T) (e : V)
    (F : HodgeHom T P) (L : HodgeHom P T) (h : InversePair F L) :
    ∃ U : Transport N M, term e F L = analyticTerm e U := by
  obtain ⟨m, hm, A, ha⟩ := N.realize_multiple M F.rational F.commutes_complex
  obtain ⟨n, hn, B, hb⟩ := M.realize_multiple N L.rational L.commutes_complex
  have his : A.Isogeny := by
    apply A.isogeny_of_multiples B (Nat.mul_pos (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hn))
    · intro c
      rw [ha, hb, LinearMap.smul_apply, LinearMap.smul_apply, map_nsmul, h.1, mul_smul,
        smul_comm n m]
    · intro c
      rw [ha, hb, LinearMap.smul_apply, LinearMap.smul_apply, map_nsmul, h.2, mul_smul]
  have hm' : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have he : A.action = (m : ℚ) • F.rational := by rw [ha, Nat.cast_smul_eq_nsmul]
  let U : Transport N M := {
    F := A
    isogeny := his
    back := (m : ℚ)⁻¹ • L.rational
    left := fun c => by
      rw [he, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, h.1, inv_smul_smul₀ hm']
    right := fun c => by
      rw [he, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, h.2, smul_inv_smul₀ hm'] }
  refine ⟨U, funext fun x => LinearMap.ext fun c => ?_⟩
  change L.rational (Spin.kappa q e x (F.rational c)) =
    ((m : ℚ)⁻¹ • L.rational) (Spin.kappa q e x (A.action c))
  rw [he, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, map_smul, inv_smul_smul₀ hm']

theorem analytic_generators (M : KSTorus P) (N : KSTorus T) (e : V)
    (k : V → Module.End ℚ (even r)) :
    (∃ U : Transport N M, k = analyticTerm e U) ↔
      ∃ F : HodgeHom T P, ∃ L : HodgeHom P T, InversePair F L ∧ k = term e F L := by
  constructor
  · rintro ⟨U, rfl⟩
    obtain ⟨L, hL, hi⟩ := inverse_is_hodge U.F U.back U.left U.right
    refine ⟨onWeightOne U.F, L, hi, ?_⟩
    funext x
    rw [term, hL]
    rfl
  · rintro ⟨F, L, hi, rfl⟩
    exact realizes_conjugation M N e F L hi

theorem analytic_span_eq (M : KSTorus P) (N : KSTorus T) (e : V) :
    analyticSpan M N e = through P T e := by
  unfold analyticSpan through
  exact congrArg (Submodule.span ℚ) (Set.ext (analytic_generators M N e))

theorem analytic_pairings_eq (M : KSTorus P) (N : KSTorus T) (e : V) (d : W) :
    analyticPairings M N e d = contractions P T e d := by
  unfold analyticPairings contractions
  apply congrArg (Submodule.span ℚ)
  ext b
  constructor
  · rintro ⟨U, rfl⟩
    obtain ⟨F, L, hi, he⟩ := (analytic_generators M N e _).mp ⟨U, rfl⟩
    exact ⟨F, L, hi, congrArg (contract r d) he⟩
  · rintro ⟨F, L, hi, rfl⟩
    obtain ⟨U, he⟩ := realizes_conjugation M N e F L hi
    exact ⟨U, congrArg (contract r d) he⟩

end Descent

end KS

end TruthMines.KugaSatakeContractions
