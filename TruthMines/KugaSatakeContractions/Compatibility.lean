module

public import TruthMines.KugaSatakeContractions.Polarizations
public import TruthMines.KugaSatakeContractions.Pullback

/-!
# Compatibility with arbitrary Hodge isomorphisms

No common choice of frame or polarization is required. On full periods we
get a tensor identity for every Hodge morphism, including the zero map.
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

/-- One composition through the given tensor. -/
def term (e : V) (F : HodgeHom T P) (L : HodgeHom P T) (x : V) : Module.End ℚ (even r) :=
  L.rational.comp ((Spin.kappa q e x).comp F.rational)

/-- Span of conjugates by weight-one Hodge isomorphisms. -/
def through (P : Frame (realForm q)) (T : Frame (realForm r)) (e : V) :
    Submodule ℚ (V → Module.End ℚ (even r)) :=
  Submodule.span ℚ {k | ∃ F : HodgeHom T P, ∃ L : HodgeHom P T,
    InversePair F L ∧ k = term e F L}

variable {s : QuadraticForm ℚ V} {B : Frame (realForm s)}

theorem conjugate_span (g : s.IsometryEquiv r) (hv : Spin.evenEquiv (realLift g) B.volume = T.volume)
    {e : V} {k : V → even s → even s} (hk : k ∈ fixed B P e) :
    ∃ m ∈ through P T e, ∀ x c, m x c = Spin.evenEquiv g (k x ((Spin.evenEquiv g).symm c)) := by
  unfold fixed at hk
  induction hk using Submodule.span_induction with
  | mem k hk =>
    obtain ⟨F, L, hp, rfl⟩ := hk
    let G := compose F (inverse g hv)
    let J := compose (forward g hv) L
    have hij : InversePair G J := by
      constructor
      · intro c
        change Spin.evenEquiv g (L.rational (F.rational ((Spin.evenEquiv g).symm c))) = c
        rw [hp.1, AlgEquiv.apply_symm_apply]
      · intro c
        change F.rational ((Spin.evenEquiv g).symm (Spin.evenEquiv g (L.rational c))) = c
        rw [AlgEquiv.symm_apply_apply, hp.2]
    exact ⟨term e G J, Submodule.subset_span ⟨G, J, hij, rfl⟩, fun _ _ => rfl⟩
  | zero =>
    refine ⟨0, (through P T e).zero_mem, fun x c => ?_⟩
    exact (map_zero (Spin.evenEquiv g)).symm
  | add k l _ _ ihk ihl =>
    obtain ⟨m, hm, em⟩ := ihk
    obtain ⟨n, hn, en⟩ := ihl
    refine ⟨m + n, (through P T e).add_mem hm hn, fun x c => ?_⟩
    rw [Pi.add_apply, LinearMap.add_apply, em, en, ← map_add]
    rfl
  | smul a k _ ih =>
    obtain ⟨m, hm, em⟩ := ih
    refine ⟨a • m, (through P T e).smul_mem a hm, fun x c => ?_⟩
    rw [Pi.smul_apply, LinearMap.smul_apply, em, ← map_smul]
    rfl

/-- The full isomorphism theorem allows arbitrary rational spaces,
polarizations and choices of period axes. -/
theorem through_iso [FiniteDimensional ℚ V] (f : V ≃ₗ[ℚ] W) (h : HodgeMap P T f.toLinearMap)
    (hp : P.NegativeComplement) (ht : T.NegativeComplement) {e : V} (he : q e ≠ 0) (d : W) :
    (fun x => Spin.kappa r d (f x)) ∈ through P T e := by
  obtain ⟨B, ⟨D⟩, hb, hv⟩ := align_pull f h ht
  let g := pull r f
  have hk := unchanged_input D.reverse hb hp he (g.symm d)
  obtain ⟨m, hm, em⟩ := conjugate_span g hv hk
  convert hm using 1
  funext x
  apply LinearMap.ext
  intro c
  rw [em, isometry_tensor g, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
  rfl

/-- No nonzero or bijectivity condition is needed for full periods. -/
theorem through_map [FiniteDimensional ℚ V] [FiniteDimensional ℚ W] {f : V →ₗ[ℚ] W}
    (h : HodgeMap P T f) (hp : P.NegativeComplement) (ht : T.NegativeComplement)
    (hp' : P.Full) (ht' : T.Full) {e : V} (he : q e ≠ 0) (d : W) :
    (fun x => Spin.kappa r d (f x)) ∈ through P T e := by
  by_cases hf : f = 0
  · subst f
    simp only [LinearMap.zero_apply, map_zero]
    exact (through P T e).zero_mem
  exact through_iso (LinearEquiv.ofBijective f (h.bijective hp' ht' hf)) h hp ht he d

end Descent

end KS

end TruthMines.KugaSatakeContractions
