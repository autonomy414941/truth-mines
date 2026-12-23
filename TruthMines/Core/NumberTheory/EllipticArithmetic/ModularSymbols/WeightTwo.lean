module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.ModularSymbols.ManinRelations
public import Mathlib.RepresentationTheory.Coinvariants

/-!
# The integral weight-two Manin presentation

The quotient of unimodular cusp edges by the two Manin relations and left
subgroup invariance maps isomorphically to the Mathlib coinvariants of
degree-zero divisors on the actual cusps. Both sides retain torsion.
-/

@[expose] public section

open Matrix CongruenceSubgroup
open scoped MatrixGroups

namespace TruthMines.Core.NumberTheory.EllipticArithmetic

noncomputable section

local notation "P" => PSL(2, ℤ)

/-- Integral divisors supported on the cusps. -/
abbrev CuspDivisors := ManinCusps →₀ ℤ

/-- The sum of the coefficients of a cusp divisor, on either points or orbits. -/
def cuspDegree {α : Type*} : (α →₀ ℤ) →ₗ[ℤ] ℤ :=
  Finsupp.linearCombination ℤ (fun _ => 1)

/-- Passing a divisor along a map on its support preserves its total degree. -/
theorem cuspDegree_lmapDomain {α β : Type*} (f : α → β) :
    (cuspDegree (α := β)).comp (Finsupp.lmapDomain ℤ ℤ f) = cuspDegree := by
  apply Finsupp.lhom_ext
  intro a n
  simp [cuspDegree, Finsupp.linearCombination_single]

/-- Degree-zero divisors supported on the actual modular cusps. -/
def CuspDegreeZero : Submodule ℤ CuspDivisors := cuspDegree.ker

private def cuspDivisorRep : Representation ℤ P CuspDivisors :=
  ((MonoidAlgebra.coeffLinearEquiv ℤ).conjRingEquiv.toRingHom.toMonoidHom).comp
    (Representation.ofMulAction ℤ P ManinCusps)

private theorem cuspDivisorRep_single (a : P) (c : ManinCusps) (n : ℤ) :
    cuspDivisorRep a (Finsupp.single c n) = Finsupp.single (maninCuspTranslate a c) n := by
  simp [cuspDivisorRep, Representation.ofMulAction_def]

private theorem cuspDegree_invariant (a : P) (x : CuspDivisors) :
    cuspDegree (cuspDivisorRep a x) = cuspDegree x := by
  have h : cuspDegree.comp (cuspDivisorRep a) = cuspDegree := by
    apply Finsupp.lhom_ext
    intro c n
    simp [LinearMap.comp_apply, cuspDivisorRep_single, cuspDegree, Finsupp.linearCombination_single]
  exact LinearMap.congr_fun h x

/-- The actual modular action on degree-zero cusp divisors, restricted to Γ. -/
@[no_expose] def cuspDegreeZeroRep (Γ : Subgroup P) : Representation ℤ Γ CuspDegreeZero where
  toFun a := (cuspDivisorRep a.val).restrict (fun x hx => by
    change cuspDegree (cuspDivisorRep a.val x) = 0
    rw [cuspDegree_invariant]
    exact hx)
  map_one' := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change cuspDivisorRep 1 x.val = x.val
    rw [map_one]
    rfl
  map_mul' a b := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change cuspDivisorRep (a.val*b.val) x.val = cuspDivisorRep a.val (cuspDivisorRep b.val x.val)
    rw [map_mul]
    rfl

/-- On underlying divisors the degree-zero action is pushforward of cusp points. -/
theorem cuspDegreeZeroRep_val (Γ : Subgroup P) (a : Γ) (x : CuspDegreeZero) :
    (cuspDegreeZeroRep Γ a x).val =
      Finsupp.lmapDomain ℤ ℤ (maninCuspTranslate a.val) x.val := by
  change cuspDivisorRep a.val x.val = _
  have h : cuspDivisorRep a.val = Finsupp.lmapDomain ℤ ℤ (maninCuspTranslate a.val) := by
    apply Finsupp.lhom_ext
    intro y n
    simp [cuspDivisorRep_single]
  rw [h]

/-- The cusp divisor [x] - [∞]. -/
@[no_expose] def cuspDivisorFromInfty (x : ManinCusps) : CuspDegreeZero :=
  ⟨Finsupp.single x 1 - Finsupp.single (maninCuspAt 1) 1, by
    change cuspDegree _ = 0
    simp [cuspDegree, Finsupp.linearCombination_single]⟩

/-- The underlying integral divisor of a normalized cusp divisor. -/
theorem cuspDivisorFromInfty_val (x : ManinCusps) :
    (cuspDivisorFromInfty x).val = Finsupp.single x 1 - Finsupp.single (maninCuspAt 1) 1 := by
  unfold cuspDivisorFromInfty
  rfl

private theorem normalizedDiv_base : cuspDivisorFromInfty (maninCuspAt 1) = 0 := by
  apply Subtype.ext
  change (_ - _ : CuspDivisors) = 0
  exact sub_self _

private theorem normalizedDiv_translate (Γ : Subgroup P) (a : Γ) (x : ManinCusps) :
    cuspDegreeZeroRep Γ a (cuspDivisorFromInfty x) =
      cuspDivisorFromInfty (maninCuspTranslate a.val x) - cuspDivisorFromInfty (maninCuspAt a.val) := by
  apply Subtype.ext
  change cuspDivisorRep a.val (Finsupp.single x 1 - Finsupp.single (maninCuspAt 1) 1) = _
  rw [map_sub, cuspDivisorRep_single, cuspDivisorRep_single, maninCuspTranslate_at, mul_one]
  change _ = (_ - _) - (_ - _)
  abel

private def normalizedDivLinear : CuspDivisors →ₗ[ℤ] CuspDegreeZero :=
  Finsupp.linearCombination ℤ cuspDivisorFromInfty

private theorem normalizedDivLinear_restrict (x : CuspDegreeZero) :
    normalizedDivLinear x.val = x := by
  have h : CuspDegreeZero.subtype.comp normalizedDivLinear =
      LinearMap.id - cuspDegree.smulRight (Finsupp.single (maninCuspAt 1) 1) := by
    apply Finsupp.lhom_ext
    intro y n
    change (normalizedDivLinear (Finsupp.single y n)).val = _
    rw [normalizedDivLinear, Finsupp.linearCombination_single]
    simp [cuspDivisorFromInfty, cuspDegree, LinearMap.smulRight_apply, Finsupp.linearCombination_single,
      smul_sub]
  apply Subtype.ext
  have hx : cuspDegree x.val = 0 := x.property
  simpa [hx, LinearMap.smulRight_apply] using LinearMap.congr_fun h x.val

private theorem normalizedDiv_ext {W : Type*} [AddCommGroup W] [Module ℤ W]
    {f g : CuspDegreeZero →ₗ[ℤ] W} (h : ∀ y, f (cuspDivisorFromInfty y) = g (cuspDivisorFromInfty y)) :
    f = g := by
  have he : f.comp normalizedDivLinear = g.comp normalizedDivLinear := by
    apply Finsupp.lhom_ext
    intro y n
    simp [normalizedDivLinear, LinearMap.comp_apply, Finsupp.linearCombination_single, h y]
  apply LinearMap.ext
  intro x
  simpa only [LinearMap.comp_apply, normalizedDivLinear_restrict] using LinearMap.congr_fun he x.val


/-- Integral weight-two modular symbols before any removal of torsion. -/
abbrev WeightTwoSymbols (Γ : Subgroup P) := (cuspDegreeZeroRep Γ).Coinvariants

/-- Integral formal combinations of unimodular edges. -/
abbrev ManinEdgeDivisors := P →₀ ℤ
private def edgeDiv (g : P) : ManinEdgeDivisors := Finsupp.single g 1

private def maninRelSet (Γ : Subgroup P) : Set ManinEdgeDivisors :=
  Set.range (fun g => edgeDiv g + edgeDiv (g*projectiveModularS)) ∪
  Set.range (fun g => edgeDiv g + edgeDiv (g*projectiveModularR) + edgeDiv (g*projectiveModularR^2)) ∪
  Set.range (fun p : Γ × P => edgeDiv (p.1.val*p.2) - edgeDiv p.2)

/-- The submodule spanned by the two Manin relations and left subgroup relations. -/
@[no_expose] def maninRelationSpan (Γ : Subgroup P) : Submodule ℤ ManinEdgeDivisors :=
  Submodule.span ℤ (maninRelSet Γ)

/-- Weight-two Manin symbols: unimodular edges modulo the order-two,
order-three, and left subgroup relations. -/
abbrev ManinPresentation (Γ : Subgroup P) := ManinEdgeDivisors ⧸ maninRelationSpan Γ

/-- The class of an oriented unimodular edge in the Manin presentation. -/
@[no_expose] def maninEdge (Γ : Subgroup P) (g : P) : ManinPresentation Γ :=
  (maninRelationSpan Γ).mkQ (edgeDiv g)

private theorem maninRel_zero (Γ : Subgroup P) {v : ManinEdgeDivisors} (hv : v ∈ maninRelSet Γ) :
    (maninRelationSpan Γ).mkQ v = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span hv)

/-- Manin generators satisfy the two cyclic relations and left subgroup invariance. -/
theorem maninEdge_conditions (Γ : Subgroup P) :
    ManinConditions (maninEdge Γ) ∧ ∀ a : Γ, ∀ g, maninEdge Γ (a.val*g) = maninEdge Γ g := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro g
    rw [maninEdge, maninEdge, ← map_add]
    exact maninRel_zero Γ (Or.inl (Or.inl ⟨g, rfl⟩))
  · intro g
    rw [maninEdge, maninEdge, maninEdge, ← map_add, ← map_add]
    exact maninRel_zero Γ (Or.inl (Or.inr ⟨g, rfl⟩))
  · intro a g
    apply sub_eq_zero.mp
    rw [maninEdge, maninEdge, ← map_sub]
    exact maninRel_zero Γ (Or.inr ⟨(a,g), rfl⟩)

open Representation.Coinvariants in
private def coinvPotential (Γ : Subgroup P) (x : ManinCusps) : WeightTwoSymbols Γ :=
  mk (cuspDegreeZeroRep Γ) (cuspDivisorFromInfty x)

private theorem coinvPotential_base (Γ : Subgroup P) : coinvPotential Γ (maninCuspAt 1) = 0 := by
  simp [coinvPotential, normalizedDiv_base]

private theorem coinvPotential_invariant (Γ : Subgroup P) (a : Γ) (g : P) :
    coinvPotential Γ (maninCuspAt (a.val*g)) - coinvPotential Γ (maninCuspAt a.val) =
      coinvPotential Γ (maninCuspAt g) := by
  rw [coinvPotential, coinvPotential, coinvPotential, ← map_sub, ← maninCuspTranslate_at,
    ← normalizedDiv_translate, Representation.Coinvariants.mk_self_apply]

private def coinvEdge (Γ : Subgroup P) (g : P) : WeightTwoSymbols Γ :=
  coinvPotential Γ (maninCuspAt (g*projectiveModularS)) - coinvPotential Γ (maninCuspAt g)

private theorem coinvEdge_invariant (Γ : Subgroup P) (a : Γ) (g : P) :
    coinvEdge Γ (a.val*g) = coinvEdge Γ g := by
  calc
    _ = (coinvPotential Γ (maninCuspAt (a.val*(g*projectiveModularS))) - coinvPotential Γ (maninCuspAt a.val)) -
        (coinvPotential Γ (maninCuspAt (a.val*g)) - coinvPotential Γ (maninCuspAt a.val)) := by
          simp only [coinvEdge, mul_assoc]
          abel
    _ = _ := by rw [coinvPotential_invariant, coinvPotential_invariant, coinvEdge]

private def coinvEdgeLinear (Γ : Subgroup P) : ManinEdgeDivisors →ₗ[ℤ] WeightTwoSymbols Γ :=
  Finsupp.linearCombination ℤ (coinvEdge Γ)

private theorem maninRel_le_ker (Γ : Subgroup P) :
    maninRelationSpan Γ ≤ (coinvEdgeLinear Γ).ker := by
  apply Submodule.span_le.2
  rintro v ((⟨g, rfl⟩ | ⟨g, rfl⟩) | ⟨⟨a,g⟩, rfl⟩)
  · simpa [coinvEdgeLinear, edgeDiv, Finsupp.linearCombination_single, coinvEdge] using
      (maninEdgeDiff_conditions (coinvPotential Γ)).1 g
  · simpa [coinvEdgeLinear, edgeDiv, Finsupp.linearCombination_single, coinvEdge] using
      (maninEdgeDiff_conditions (coinvPotential Γ)).2 g
  · simp [coinvEdgeLinear, edgeDiv, Finsupp.linearCombination_single, coinvEdge_invariant Γ a g]

private def maninToCoinv (Γ : Subgroup P) : ManinPresentation Γ →ₗ[ℤ] WeightTwoSymbols Γ :=
  (maninRelationSpan Γ).liftQ (coinvEdgeLinear Γ) (maninRel_le_ker Γ)

private theorem maninToCoinv_edge (Γ : Subgroup P) (g : P) :
    maninToCoinv Γ (maninEdge Γ g) = coinvEdge Γ g := by
  change coinvEdgeLinear Γ (edgeDiv g) = _
  simp [coinvEdgeLinear, edgeDiv, Finsupp.linearCombination_single]

private def integralPotential (Γ : Subgroup P) : ManinCusps → ManinPresentation Γ :=
  ((maninRelations_subgroup_iff Γ (maninEdge Γ)).1 (maninEdge_conditions Γ)).exists.choose

private theorem integralPotential_spec (Γ : Subgroup P) :
    integralPotential Γ (maninCuspAt 1) = 0 ∧
      (∀ g, integralPotential Γ (maninCuspAt (g*projectiveModularS)) - integralPotential Γ (maninCuspAt g) = maninEdge Γ g) ∧
      (∀ a : Γ, ∀ g, integralPotential Γ (maninCuspAt (a.val*g)) - integralPotential Γ (maninCuspAt a.val) =
        integralPotential Γ (maninCuspAt g)) :=
  ((maninRelations_subgroup_iff Γ (maninEdge Γ)).1 (maninEdge_conditions Γ)).exists.choose_spec

private def normalizedCuspPotentialFunctional {W : Type*} [AddCommGroup W]
    (v : ManinCusps → W) : CuspDegreeZero →ₗ[ℤ] W :=
  (Finsupp.linearCombination ℤ v).comp CuspDegreeZero.subtype

private theorem normalizedCuspPotentialFunctional_apply {W : Type*} [AddCommGroup W]
    (v : ManinCusps → W) (h0 : v (maninCuspAt 1) = 0) (x : ManinCusps) :
    normalizedCuspPotentialFunctional v (cuspDivisorFromInfty x) = v x := by
  simp [normalizedCuspPotentialFunctional, cuspDivisorFromInfty, Finsupp.linearCombination_single, h0]

/-- A normalized potential whose translation error is constant induces a
linear functional on integral weight-two modular symbols. -/
@[no_expose] def weightTwoSymbolFromPotential (Γ : Subgroup P) {W : Type*} [AddCommGroup W]
    (v : ManinCusps → W) (h0 : v (maninCuspAt 1) = 0)
    (hv : ∀ a : Γ, ∀ g : P,
      v (maninCuspAt (a.val * g)) - v (maninCuspAt a.val) = v (maninCuspAt g)) :
    WeightTwoSymbols Γ →ₗ[ℤ] W :=
  Representation.Coinvariants.lift (cuspDegreeZeroRep Γ) (normalizedCuspPotentialFunctional v)
    (by
      intro a
      apply normalizedDiv_ext
      intro x
      obtain ⟨g, rfl⟩ := maninCuspAt_surjective x
      rw [LinearMap.comp_apply, normalizedDiv_translate, maninCuspTranslate_at, map_sub,
        normalizedCuspPotentialFunctional_apply v h0, normalizedCuspPotentialFunctional_apply v h0,
        normalizedCuspPotentialFunctional_apply v h0]
      exact hv a g)

@[simp] theorem weightTwoSymbolFromPotential_mk (Γ : Subgroup P) {W : Type*} [AddCommGroup W]
    (v : ManinCusps → W) (h0 : v (maninCuspAt 1) = 0)
    (hv : ∀ a : Γ, ∀ g : P,
      v (maninCuspAt (a.val * g)) - v (maninCuspAt a.val) = v (maninCuspAt g)) (x : ManinCusps) :
    weightTwoSymbolFromPotential Γ v h0 hv
        (Representation.Coinvariants.mk (cuspDegreeZeroRep Γ) (cuspDivisorFromInfty x)) = v x := by
  exact normalizedCuspPotentialFunctional_apply v h0 x

private def coinvToManin (Γ : Subgroup P) : WeightTwoSymbols Γ →ₗ[ℤ] ManinPresentation Γ :=
  weightTwoSymbolFromPotential Γ (integralPotential Γ) (integralPotential_spec Γ).1
    (integralPotential_spec Γ).2.2

private theorem coinvToManin_potential (Γ : Subgroup P) (x : ManinCusps) :
    coinvToManin Γ (coinvPotential Γ x) = integralPotential Γ x := by
  exact weightTwoSymbolFromPotential_mk _ _ _ _ _

private theorem edgeDiv_ext {W : Type*} [AddCommGroup W] [Module ℤ W]
    {f g : ManinEdgeDivisors →ₗ[ℤ] W} (h : ∀ x, f (edgeDiv x) = g (edgeDiv x)) : f = g := by
  apply Finsupp.lhom_ext
  intro x n
  have hsingle : Finsupp.single x n = n • edgeDiv x := by
    simp [edgeDiv, Finsupp.smul_single]
  rw [hsingle, LinearMap.map_smul, LinearMap.map_smul, h]

private theorem coinvToManin_comp_toCoinv (Γ : Subgroup P) :
    (coinvToManin Γ).comp (maninToCoinv Γ) = LinearMap.id := by
  apply Submodule.linearMap_qext
  apply edgeDiv_ext
  intro g
  change coinvToManin Γ (maninToCoinv Γ (maninEdge Γ g)) = maninEdge Γ g
  rw [maninToCoinv_edge, coinvEdge, map_sub, coinvToManin_potential, coinvToManin_potential]
  exact (integralPotential_spec Γ).2.1 g

private theorem maninToCoinv_integralPotential (Γ : Subgroup P) :
    (fun x => maninToCoinv Γ (integralPotential Γ x)) = coinvPotential Γ := by
  apply maninPotential_unique
  · rw [(integralPotential_spec Γ).1, map_zero, coinvPotential_base]
  · intro g
    change _ = coinvEdge Γ g
    rw [← map_sub, (integralPotential_spec Γ).2.1, maninToCoinv_edge]

private theorem maninToCoinv_comp_toManin (Γ : Subgroup P) :
    (maninToCoinv Γ).comp (coinvToManin Γ) = LinearMap.id := by
  apply Representation.Coinvariants.hom_ext
  apply normalizedDiv_ext
  intro x
  change maninToCoinv Γ (coinvToManin Γ (coinvPotential Γ x)) = coinvPotential Γ x
  rw [coinvToManin_potential]
  exact congrFun (maninToCoinv_integralPotential Γ) x

/-- The integral weight-two Manin presentation of modular symbols, on actual
Mathlib cusps and actual representation coinvariants, for every projective
modular subgroup. No torsion is discarded on either side. -/
@[no_expose] def weightTwoManinEquiv (Γ : Subgroup P) : ManinPresentation Γ ≃ₗ[ℤ] WeightTwoSymbols Γ :=
  LinearEquiv.ofLinearMap (maninToCoinv Γ) (coinvToManin Γ)
    (maninToCoinv_comp_toManin Γ) (coinvToManin_comp_toCoinv Γ)

/-- The equivalence sends the Manin generator to its oriented cusp boundary. -/
theorem weightTwoManinEquiv_edge (Γ : Subgroup P) (g : P) :
    weightTwoManinEquiv Γ (maninEdge Γ g) =
      Representation.Coinvariants.mk (cuspDegreeZeroRep Γ)
        (cuspDivisorFromInfty (maninCuspAt (g*projectiveModularS)) - cuspDivisorFromInfty (maninCuspAt g)) := by
  rw [map_sub]
  exact maninToCoinv_edge Γ g

/-- The projective image of the Hecke congruence subgroup at level N. -/
def Gamma0Projective (N : ℕ) : Subgroup P := (Gamma0 N).map projectiveModularQuotient

/-- The integral weight-two Manin presentation at every Hecke level. -/
def weightTwoGamma0ManinEquiv (N : ℕ) :
    ManinPresentation (Gamma0Projective N) ≃ₗ[ℤ] WeightTwoSymbols (Gamma0Projective N) :=
  weightTwoManinEquiv (Gamma0Projective N)

/-- The modular symbol of the oriented edge from the cusp x to the cusp y. -/
def weightTwoCuspEdge (N : ℕ) (x y : ManinCusps) : WeightTwoSymbols (Gamma0Projective N) :=
  Representation.Coinvariants.mk (cuspDegreeZeroRep (Gamma0Projective N))
    (cuspDivisorFromInfty y - cuspDivisorFromInfty x)

/-- An oriented cusp edge is the class of the difference of its endpoints. -/
theorem weightTwoCuspEdge_eq_mk (N : ℕ) (x y : ManinCusps) :
    weightTwoCuspEdge N x y = Representation.Coinvariants.mk (cuspDegreeZeroRep (Gamma0Projective N))
      (cuspDivisorFromInfty y - cuspDivisorFromInfty x) := rfl

/-- A linear map out of integral symbols is determined by the oriented cusp edges. -/
theorem weightTwoCuspEdges_ext (N : ℕ) {V : Type*} [AddCommGroup V] [Module ℤ V]
    {f g : WeightTwoSymbols (Gamma0Projective N) →ₗ[ℤ] V}
    (h : ∀ x y, f (weightTwoCuspEdge N x y) = g (weightTwoCuspEdge N x y)) : f = g := by
  apply LinearMap.ext
  intro y
  let q := Representation.Coinvariants.mk (cuspDegreeZeroRep (Gamma0Projective N))
  obtain ⟨d,rfl⟩ := Representation.Coinvariants.mk_surjective (cuspDegreeZeroRep (Gamma0Projective N)) y
  have he : f.comp q = g.comp q := by
    apply normalizedDiv_ext
    intro x
    change f (q (cuspDivisorFromInfty x)) = g (q (cuspDivisorFromInfty x))
    simpa only [q, weightTwoCuspEdge, normalizedDiv_base, sub_zero]
      using h (maninCuspAt 1) x
  exact LinearMap.congr_fun he d

/-- A Manin generator maps to the cusp edge used by the Hecke formulas. -/
theorem weightTwoGamma0ManinEquiv_edge (N : ℕ) (g : P) :
    weightTwoGamma0ManinEquiv N (maninEdge (Gamma0Projective N) g) =
      weightTwoCuspEdge N (maninCuspAt g) (maninCuspAt (g * projectiveModularS)) := by
  simpa only [weightTwoGamma0ManinEquiv, weightTwoCuspEdge_eq_mk] using
    weightTwoManinEquiv_edge (Gamma0Projective N) g

end

end TruthMines.Core.NumberTheory.EllipticArithmetic
