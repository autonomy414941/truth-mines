module

public import TruthMines.OddRadon.Pullback
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# Closed immersion into the incidence over the double cover

All equations are taken as principal ideals, including on rings with
nilpotents. Away from the poles the immersion is an isomorphism.
-/

@[expose] public section


namespace TruthMines.OddRadon

noncomputable section

open Polynomial Finset

open AlgebraicGeometry CategoryTheory

variable {K R : Type*} [Field K] [DecidableEq K] [CommRing R]
  {s : Finset K} {r : K → K} {P : R[X]} {c : K}

abbrev cut (f : R) := Spec (CommRingCat.of (R ⧸ Ideal.span {f}))

def intoChart (f : R) : cut f ⟶ Spec (CommRingCat.of R) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {f})))

theorem graph_chart (ι : K →+* R) (hc : c ∈ s)
    (hr : ∀ t ∈ s, r t ^ 2 = t) (hp : P.natDegree + 3 ≤ #s) (u v : R) :
    ∃ e : cut (fixedForm ι s r P) ⟶ cut (orbitForm ι s r c u v (insertSheet u v P)),
      IsClosedImmersion e ∧
      e ≫ intoChart (orbitForm ι s r c u v (insertSheet u v P)) = intoChart (fixedForm ι s r P) ∧
      ((∀ t ∈ s, IsUnit (u + ι (r t) * v)) → IsIso e) := by
  have h : Ideal.span {orbitForm ι s r c u v (insertSheet u v P)} ≤
      Ideal.span {fixedForm ι s r P} := by
    rw [pullback_ideal ι hc hr hp]
    exact Ideal.mul_le_right
  refine ⟨Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor h)),
    IsClosedImmersion.spec_of_surjective _ (Ideal.Quotient.factor_surjective h), ?_, ?_⟩
  · unfold intoChart
    rw [← Spec.map_comp]
    rfl
  · intro hunit
    have h' := (pullback_off_poles ι hc hr hp hunit).ge
    refine ⟨Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor h')), ?_, ?_⟩
    · rw [← Spec.map_comp, ← Spec.map_id]
      congr 1
      exact CommRingCat.hom_ext (Ideal.Quotient.factor_comp h' h |>.trans
        (Ideal.Quotient.factor_eq))
    · rw [← Spec.map_comp, ← Spec.map_id]
      congr 1
      exact CommRingCat.hom_ext (Ideal.Quotient.factor_comp h h' |>.trans
        (Ideal.Quotient.factor_eq))

end

end TruthMines.OddRadon
