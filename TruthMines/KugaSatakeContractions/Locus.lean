module

public import TruthMines.KugaSatakeContractions.PullImage
public import TruthMines.KugaSatakeContractions.MarkedIsogeny

/-!
# Exact detection of the Hodge condition

The comparison and the map of the two rational even spaces are fixed.
For each new pair of periods the Hodge condition on the original map
implies the one on the same weight-one map. The trace formula gives
the converse even at periods carrying rational classes of type (1,1).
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

variable {A : Module.End ℚ V} {f : V ≃ₗ[ℚ] W} {U : even q ≃ₗ[ℚ] even r}

theorem Represents.hodge [FiniteDimensional ℚ W] (h : Represents U f A)
    (he : ∃ e : V, e ≠ 0) (ht : T.NegativeComplement)
    (hc : Commutes P T U.toLinearMap) : HodgeMap P T f.toLinearMap := by
  obtain ⟨e, he⟩ := he
  obtain ⟨d, _, hd⟩ := (h e he (fun x y => QuadraticMap.polar r (f x) y)).mpr
    ⟨1, 0, fun x y => by rw [one_smul, zero_smul, add_zero]⟩
  apply hodge_of_pairing ht
  intro φ x y
  have hi := contract_invariant e d (commutes_inverse hc).hodge hc.hodge φ x y
  change single U e d (axis P φ x) y + single U e d x (axis T φ y) = 0 at hi
  rw [hd, hd] at hi
  exact hi

variable [FiniteDimensional ℚ V]

theorem transported_hodge (D : Quadratic A) (hp : P.NegativeComplement)
    (h : Frame.Compares (realForm (r.comp f.toLinearMap)) (realForm q) (A.baseChange ℝ))
    (L : even q ≃ₗ[ℚ] even (r.comp f.toLinearMap))
    (hl : ∀ c, D.direct hp h (realize q c) = realize (r.comp f.toLinearMap) (L c))
    {P' : Frame (realForm q)} (ht : T.NegativeComplement) (hf : HodgeMap P' T f.toLinearMap) :
    Commutes P' T (transport f L).toLinearMap := by
  obtain ⟨B, ⟨hb⟩, hi, hv⟩ := align_pull f hf ht
  let F : HodgeHom P' B := {
    rational := L.toLinearMap
    realMap := D.direct hp h
    agrees := hl
    intertwines := D.direct_intertwines hp h hb hi }
  exact hom_commutes (compose (forward (pull r f) hv) F)

variable [FiniteDimensional ℚ W]

/-- One rational identification of the even spaces detects the exact locus,
with the two polarized periods allowed to vary independently. -/
theorem uniform_map (f : V ≃ₗ[ℚ] W) (D : Quadratic A)
    (hp : P.NegativeComplement) (ht : T.NegativeComplement)
    (hd : 6 ≤ Module.finrank ℚ V)
    (h : ∀ x y, QuadraticMap.polar r (f (A x)) (f y) = QuadraticMap.polar q x y) :
    ∃ U : even q ≃ₗ[ℚ] even r, Represents U f A ∧
      ∀ (P' : Frame (realForm q)) (T' : Frame (realForm r)), T'.NegativeComplement →
        (HodgeMap P' T' f.toLinearMap ↔ Commutes P' T' U.toLinearMap) := by
  have hc : Frame.Compares (realForm (r.comp f.toLinearMap)) (realForm q) (A.baseChange ℝ) :=
    polar_base fun x y => (pull_polar f r (A x) y).trans (h x y)
  have ht' := Frame.push_index ht (realLift (pull r f)).symm
  obtain ⟨L, hl, hl'⟩ := D.rational_equiv hp hc
  have hr := represents_transport f L (D.exact_image hp hc L hl hl' ht' hd)
  have : Nontrivial V := Module.finrank_pos_iff.mp (by omega : 0 < Module.finrank ℚ V)
  refine ⟨transport f L, hr, fun P' T' hT => ⟨?_, hr.hodge (exists_ne 0) hT⟩⟩
  exact transported_hodge D hp hc L hl hT
end Descent

end KS

end TruthMines.KugaSatakeContractions
