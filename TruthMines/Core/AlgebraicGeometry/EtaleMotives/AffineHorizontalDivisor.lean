/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.AffinePrimeDivisor
public import Mathlib.Algebra.MvPolynomial.Equiv

/-! # Horizontal divisors of an actual affine-line bundle

On the generic polynomial fibre, every closed point is cut out with
multiplicity one by its irreducible polynomial. The same rational function
on the total space has that horizontal divisor, without any assertion that
its vertical coefficients vanish.
-/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Order
open scoped Classical
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
universe u
variable {X V : Scheme.{u}} [IsIntegral X] [IsIntegral V]

/-- A flat preimmersion between integral schemes identifies their function
fields, including in the case of the non-open generic-fibre inclusion. -/
def flatPreimmersionFunctionFieldIso (j : V ⟶ X) [_root_.AlgebraicGeometry.Flat j] [IsPreimmersion j] :
    X.functionField ≅ V.functionField :=
  letI := isIso_stalkMap_flat_preimmersion j (genericPoint V)
  X.presheaf.stalkCongr (.of_eq (generic_image_flat j).symm) ≪≫ asIso (j.stalkMap (genericPoint V))

theorem flatPreimmersion_principalCycle [_root_.AlgebraicGeometry.IsNoetherian X] [_root_.AlgebraicGeometry.IsNoetherian V]
    (j : V ⟶ X) [_root_.AlgebraicGeometry.Flat j] [IsPreimmersion j] (q : X.functionField) (z : V) :
    principalCycle ((flatPreimmersionFunctionFieldIso j).hom q) z = principalCycle q (j z) := by
  have := isIso_stalkMap_flat_preimmersion j z
  exact order_restrict_isoStalk j (generic_image_flat j) q z

variable (n : Type u) [Unique n] (X)

/-- The genuine affine polynomial line over the point field maps isomorphically
onto the scheme fibre, not just bijectively on its geometric points. -/
def polynomialLineFiberIso (x : X) :
    Spec (.of (Polynomial (X.residueField x))) ≅ (𝔸(n; X) ↘ X).fiber x :=
  let e := (MvPolynomial.uniqueAlgEquiv (X.residueField x) n).toRingEquiv.toCommRingCatIso
  Scheme.Spec.mapIso e.op ≪≫ affineBundleFiberIso n X x

/-- The polynomial line over the generic residue field inside the total space. -/
def horizontalPolynomialLine :
    Spec (.of (Polynomial (X.residueField (genericPoint X)))) ⟶ 𝔸(n; X) :=
  (polynomialLineFiberIso (X := X) (n := n) (genericPoint X)).hom ≫ (𝔸(n; X) ↘ X).fiberι (genericPoint X)

instance : IsPreimmersion (horizontalPolynomialLine (X := X) (n := n)) := by
  unfold horizontalPolynomialLine
  infer_instance

set_option backward.isDefEq.respectTransparency.types false in
instance : _root_.AlgebraicGeometry.Flat (horizontalPolynomialLine (X := X) (n := n)) := by
  have h := generic_residue_flat X
  have hf : _root_.AlgebraicGeometry.Flat ((𝔸(n; X) ↘ X).fiberι (genericPoint X)) :=
    MorphismProperty.pullback_fst _ _ h
  exact _root_.AlgebraicGeometry.Flat.comp _ _

theorem range_horizontalPolynomialLine :
    Set.range (horizontalPolynomialLine (X := X) (n := n)) = (𝔸(n; X) ↘ X) ⁻¹' {genericPoint X} := by
  let e := polynomialLineFiberIso (X := X) (n := n) (genericPoint X)
  let j := (𝔸(n; X) ↘ X).fiberι (genericPoint X)
  change Set.range ((j : _ → _) ∘ (e.hom : _ → _)) = _
  rw [Set.range_comp, e.hom.surjective.range_eq, Set.image_univ, Scheme.Hom.range_fiberι]

/-- For each nongeneric horizontal point, one rational function on the
actual total space removes it with coefficient exactly one, without
introducing any other horizontal divisor. -/
theorem affineLine_horizontal_divisor [_root_.AlgebraicGeometry.IsNoetherian 𝔸(n; X)]
    (t : 𝔸(n; X)) (ht : (𝔸(n; X) ↘ X) t = genericPoint X)
    (hne : t ≠ genericPoint 𝔸(n; X)) :
    ∃ q : 𝔸(n; X).functionField, q ≠ 0 ∧
      ∀ z : 𝔸(n; X), (𝔸(n; X) ↘ X) z = genericPoint X →
        principalCycle q z = if z = t then (1 : ℤ) else 0 := by
  classical
  let K := X.residueField (genericPoint X)
  let L := Spec (.of (Polynomial K))
  let J := horizontalPolynomialLine (X := X) (n := n)
  have htr : t ∈ Set.range J := (range_horizontalPolynomialLine (X := X) (n := n)) ▸ ht
  obtain ⟨p,rfl⟩ := htr
  have hnp : (show PrimeSpectrum (Polynomial K) from p).asIdeal ≠ ⊥ := by
    intro hb
    have hp : p = genericPoint L := by
      rw [genericPoint_eq_bot_of_affine]
      exact PrimeSpectrum.ext hb
    exact hne ((congrArg J hp).trans (generic_image_flat J))
  obtain ⟨q,hq,hc⟩ := affineLine_principal_closedPoint K p hnp
  let e := flatPreimmersionFunctionFieldIso J
  have he : e.hom (e.inv q) = q := congrArg (fun h : L.functionField ⟶ L.functionField ↦ h q) e.inv_hom_id
  refine ⟨e.inv q,(map_ne_zero e.inv.hom).mpr hq,?_⟩
  intro z hz
  obtain ⟨w,rfl⟩ : z ∈ Set.range J := (range_horizontalPolynomialLine (X := X) (n := n)) ▸ hz
  have h := (flatPreimmersion_principalCycle J (e.inv q) w).symm
  change principalCycle (e.inv q) (J w) = principalCycle (e.hom (e.inv q)) w at h
  rw [he,hc] at h
  refine h.trans ?_
  change Finsupp.single p (1:ℤ) w = _
  rw [Finsupp.single_apply]
  by_cases hwp : w = p
  · subst w; simp
  · simp [hwp,Ne.symm hwp,show J w ≠ J p from fun he' ↦ hwp (J.isEmbedding.injective he')]

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
