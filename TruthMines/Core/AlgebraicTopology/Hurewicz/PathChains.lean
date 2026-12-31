/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.PathConnectedSpaceStdSimplex
public import Mathlib.Geometry.Convex.ConvexSpace.Topology
public import Mathlib.Topology.Homotopy.TopCat.ZerothHomotopy

/-!
# Concrete Singular Chains and First Singular Homology

This module bridges Mathlib's abstract singular chain complex and first singular homology
`((singularHomologyFunctor AddCommGrpCat 1).obj (AddCommGrpCat.of ℤ)).obj X` with concrete
free abelian groups (`Finsupp` into `ℤ`) on singular simplices in degrees `0`, `1`, and `2`.

## Main definitions and results

* `singularChainIso`: canonical isomorphism in `AddCommGrpCat` identifying the degree-`n`
  singular chain group with `SingularSimplex X n →₀ ℤ`.
* `simplex1Equiv`, `bary2`: concrete geometric descriptions of singular `1`-simplices
  (continuous maps `I → X` via `Convexity.StdSimplex.homeomorphI`) and barycentric coordinates on
  the standard `2`-simplex, reusing Mathlib's `TopCat.toSSetObj₀Equiv` for `0`-simplices.
* `boundary₁`, `boundary₂`: explicit boundary formulas `∂₁(s) = s(1) - s(0)` and
  `∂₂(τ) = d₀τ - d₁τ + d₂τ`.
* `singularHomology₁Iso`, `singularHomology₁AddEquiv`: explicit isomorphism and additive
  equivalence between Mathlib's `H₁(X; ℤ)` and the concrete quotient `cycles₁ X ⧸ boundaries₁ X`.
* `toH₁` and `singularHomology₁Map_toH₁`: concrete quotient projection onto `H₁(X; ℤ)` with
  exact kernel characterization (`toH₁_eq_zero_iff`) and naturality for continuous maps.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace TruthMines.Core.AlgebraicTopology.Hurewicz

open CategoryTheory Limits _root_.AlgebraicTopology Convexity
open scoped Simplicial unitInterval

/-- The singular chain complex of a topological space `X : TopCat.{0}` with `ℤ` coefficients.
Definitionally equal to `((singularChainComplexFunctor AddCommGrpCat.{0}).obj (AddCommGrpCat.of ℤ)).obj X`. -/
abbrev singularChainComplex (X : TopCat.{0}) : ChainComplex AddCommGrpCat.{0} ℕ :=
  (TopCat.toSSet.obj X).chainComplex (AddCommGrpCat.of ℤ)

/-- The first singular homology group `H₁(X; ℤ)` of `X : TopCat.{0}` as an object of
`AddCommGrpCat.{0}`. -/
abbrev singularHomology₁ (X : TopCat.{0}) : AddCommGrpCat.{0} :=
  ((singularHomologyFunctor AddCommGrpCat.{0} 1).obj (AddCommGrpCat.of ℤ)).obj X

/-- The morphism `H₁(X; ℤ) ⟶ H₁(Y; ℤ)` induced by a continuous map `f : X ⟶ Y` in `TopCat.{0}`. -/
abbrev singularHomology₁Map {X Y : TopCat.{0}} (f : X ⟶ Y) :
    singularHomology₁ X ⟶ singularHomology₁ Y :=
  ((singularHomologyFunctor AddCommGrpCat.{0} 1).obj (AddCommGrpCat.of ℤ)).map f

/-- The type of singular `n`-simplices of `X : TopCat.{0}`. -/
abbrev SingularSimplex (X : TopCat.{0}) (n : ℕ) : Type :=
  (TopCat.toSSet.obj X) _⦋n⦌

/-- Concrete singular `n`-chains on `X` with `ℤ` coefficients. -/
abbrev SingularChain (X : TopCat.{0}) (n : ℕ) : Type :=
  SingularSimplex X n →₀ ℤ

section Geometry

/-- Equivalence between singular `n`-simplices of `X` and continuous maps
`StdSimplex ℝ (Fin (n + 1)) → X`. -/
def simplexEquiv (X : TopCat.{0}) (n : ℕ) :
    SingularSimplex X n ≃ C(StdSimplex ℝ (Fin (n + 1)), X) :=
  TopCat.toSSetObjEquiv X (.op ⦋n⦌)

/-- Continuous map between standard simplices induced by a face inclusion `SimplexCategory.δ i`. -/
def stdSimplexFace {n : ℕ} (i : Fin (n + 2)) :
    C(StdSimplex ℝ (Fin (n + 1)), StdSimplex ℝ (Fin (n + 2))) :=
  ⟨StdSimplex.map (SimplexCategory.δ i).toOrderHom, StdSimplex.continuous_map ℝ _⟩

@[simp]
lemma stdSimplexFace_apply {n : ℕ} (i : Fin (n + 2)) (w : StdSimplex ℝ (Fin (n + 1))) :
    stdSimplexFace i w = w.map (SimplexCategory.δ i).toOrderHom := rfl

lemma simplexEquiv_map {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ) (s : SingularSimplex X n) :
    simplexEquiv Y n ((TopCat.toSSet.map f).app (.op ⦋n⦌) s) =
      f.hom.comp (simplexEquiv X n s) := by
  ext w
  rfl

lemma simplexEquiv_δ {X : TopCat.{0}} {n : ℕ} (i : Fin (n + 2))
    (s : SingularSimplex X (n + 1)) :
    simplexEquiv X n ((TopCat.toSSet.obj X).δ i s) =
      (simplexEquiv X (n + 1) s).comp (stdSimplexFace i) := by
  ext w
  rfl

/-- Singular `1`-simplices of `X` correspond bijectively to continuous maps `I → X`, via
Mathlib's homeomorphism `StdSimplex.homeomorphI : StdSimplex ℝ (Fin 2) ≃ₜ I`. -/
def simplex1Equiv (X : TopCat.{0}) : SingularSimplex X 1 ≃ C(I, X) :=
  (simplexEquiv X 1).trans (StdSimplex.homeomorphI.continuousMapCongr (.refl X))

@[simp]
lemma simplex1Equiv_apply (X : TopCat.{0}) (s : SingularSimplex X 1) (t : I) :
    simplex1Equiv X s t = simplexEquiv X 1 s (StdSimplex.homeomorphI.symm t) := rfl

@[simp]
lemma simplex1Equiv_symm_apply (X : TopCat.{0}) (γ : C(I, X)) (w : StdSimplex ℝ (Fin 2)) :
    simplexEquiv X 1 ((simplex1Equiv X).symm γ) w = γ (StdSimplex.homeomorphI w) := by
  simp [simplex1Equiv]

lemma simplex1Equiv_map {X Y : TopCat.{0}} (f : X ⟶ Y) (s : SingularSimplex X 1) :
    simplex1Equiv Y ((TopCat.toSSet.map f).app (.op ⦋1⦌) s) =
      f.hom.comp (simplex1Equiv X s) := by
  ext t
  simp [simplex1Equiv_apply, simplexEquiv_map]

/-- Start point `s(0)` of a singular `1`-simplex `s`. -/
def simplex1Source {X : TopCat.{0}} (s : SingularSimplex X 1) : X :=
  simplex1Equiv X s 0

/-- Endpoint `s(1)` of a singular `1`-simplex `s`. -/
def simplex1Target {X : TopCat.{0}} (s : SingularSimplex X 1) : X :=
  simplex1Equiv X s 1

@[simp]
lemma simplex1Source_map {X Y : TopCat.{0}} (f : X ⟶ Y) (s : SingularSimplex X 1) :
    simplex1Source ((TopCat.toSSet.map f).app (.op ⦋1⦌) s) = f (simplex1Source s) := by
  simp [simplex1Source, simplex1Equiv_map]

@[simp]
lemma simplex1Target_map {X Y : TopCat.{0}} (f : X ⟶ Y) (s : SingularSimplex X 1) :
    simplex1Target ((TopCat.toSSet.map f).app (.op ⦋1⦌) s) = f (simplex1Target s) := by
  simp [simplex1Target, simplex1Equiv_map]

lemma toSSetObj₀Equiv_δ_zero {X : TopCat.{0}} (s : SingularSimplex X 1) :
    TopCat.toSSetObj₀Equiv ((TopCat.toSSet.obj X).δ 0 s) = simplex1Target s := by
  rw [← TopCat.toSSetObj₁Equiv_apply_one s]
  rfl

lemma toSSetObj₀Equiv_δ_one {X : TopCat.{0}} (s : SingularSimplex X 1) :
    TopCat.toSSetObj₀Equiv ((TopCat.toSSet.obj X).δ 1 s) = simplex1Source s := by
  rw [← TopCat.toSSetObj₁Equiv_apply_zero s]
  rfl

/-- The three barycentric weights on `StdSimplex ℝ (Fin 3)` sum to `1`. -/
lemma weights_sum_fin3 (w : StdSimplex ℝ (Fin 3)) :
    w.weights 0 + w.weights 1 + w.weights 2 = 1 := by
  have h := StdSimplex.total_of_fintype w
  rw [Fin.sum_univ_three] at h
  exact h

/-- Construct a point of `StdSimplex ℝ (Fin 3)` from explicit barycentric coordinates `(a, b, c)`. -/
def bary2 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (habc : a + b + c = 1) :
    StdSimplex ℝ (Fin 3) where
  weights := Finsupp.equivFunOnFinite.symm ![a, b, c]
  nonneg i := by
    fin_cases i <;> simpa using ‹_›
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    simpa [Fin.sum_univ_three] using habc

@[simp]
lemma bary2_weights_zero (a b c : ℝ) (ha hb hc habc) :
    (bary2 a b c ha hb hc habc).weights 0 = a := rfl

@[simp]
lemma bary2_weights_one (a b c : ℝ) (ha hb hc habc) :
    (bary2 a b c ha hb hc habc).weights 1 = b := rfl

@[simp]
lemma bary2_weights_two (a b c : ℝ) (ha hb hc habc) :
    (bary2 a b c ha hb hc habc).weights 2 = c := rfl

lemma homeomorphI_symm_weights_one (t : I) :
    (StdSimplex.homeomorphI.symm t).weights 1 = (t : ℝ) :=
  (StdSimplex.homeomorphI_apply_coe (StdSimplex.homeomorphI.symm t)).symm.trans
    (congr_arg Subtype.val (StdSimplex.homeomorphI.apply_symm_apply t))

lemma homeomorphI_symm_weights_zero (t : I) :
    (StdSimplex.homeomorphI.symm t).weights 0 = 1 - (t : ℝ) := by
  have htot := StdSimplex.total_fin_two (StdSimplex.homeomorphI.symm t)
  have h1 := homeomorphI_symm_weights_one t
  linarith

private lemma mapDomain_fin2_apply (g : Fin 2 → Fin 3) (v : Fin 2 →₀ ℝ) (j : Fin 3) :
    Finsupp.mapDomain g v j =
      Finsupp.single (g 0) (v 0) j + Finsupp.single (g 1) (v 1) j := by
  rw [Finsupp.mapDomain, Finsupp.sum_fintype _ _ (fun _ ↦ by simp),
    Finsupp.finsetSum_apply, Fin.sum_univ_two]

lemma stdSimplexFace_zero_homeomorphI_symm (t : I) :
    stdSimplexFace (0 : Fin 3) (StdSimplex.homeomorphI.symm t) =
      bary2 0 (1 - (t : ℝ)) (t : ℝ) le_rfl
        (sub_nonneg.mpr (unitInterval.le_one t)) (unitInterval.nonneg t) (by ring) := by
  rw [← StdSimplex.weights_inj]
  ext i
  simp only [stdSimplexFace_apply, StdSimplex.weights_map]
  rw [mapDomain_fin2_apply]
  fin_cases i
  · change Finsupp.single (1 : Fin 3) _ (0 : Fin 3) + Finsupp.single (2 : Fin 3) _ (0 : Fin 3) = 0
    simp
  · change Finsupp.single (1 : Fin 3) _ (1 : Fin 3) + Finsupp.single (2 : Fin 3) _ (1 : Fin 3) =
      1 - (t : ℝ)
    simp [homeomorphI_symm_weights_zero]
  · change Finsupp.single (1 : Fin 3) _ (2 : Fin 3) + Finsupp.single (2 : Fin 3) _ (2 : Fin 3) =
      (t : ℝ)
    simp [homeomorphI_symm_weights_one]

lemma stdSimplexFace_one_homeomorphI_symm (t : I) :
    stdSimplexFace (1 : Fin 3) (StdSimplex.homeomorphI.symm t) =
      bary2 (1 - (t : ℝ)) 0 (t : ℝ)
        (sub_nonneg.mpr (unitInterval.le_one t)) le_rfl (unitInterval.nonneg t) (by ring) := by
  rw [← StdSimplex.weights_inj]
  ext i
  simp only [stdSimplexFace_apply, StdSimplex.weights_map]
  rw [mapDomain_fin2_apply]
  fin_cases i
  · change Finsupp.single (0 : Fin 3) _ (0 : Fin 3) + Finsupp.single (2 : Fin 3) _ (0 : Fin 3) =
      1 - (t : ℝ)
    simp [homeomorphI_symm_weights_zero]
  · change Finsupp.single (0 : Fin 3) _ (1 : Fin 3) + Finsupp.single (2 : Fin 3) _ (1 : Fin 3) = 0
    simp
  · change Finsupp.single (0 : Fin 3) _ (2 : Fin 3) + Finsupp.single (2 : Fin 3) _ (2 : Fin 3) =
      (t : ℝ)
    simp [homeomorphI_symm_weights_one]

lemma stdSimplexFace_two_homeomorphI_symm (t : I) :
    stdSimplexFace (2 : Fin 3) (StdSimplex.homeomorphI.symm t) =
      bary2 (1 - (t : ℝ)) (t : ℝ) 0
        (sub_nonneg.mpr (unitInterval.le_one t)) (unitInterval.nonneg t) le_rfl (by ring) := by
  rw [← StdSimplex.weights_inj]
  ext i
  simp only [stdSimplexFace_apply, StdSimplex.weights_map]
  rw [mapDomain_fin2_apply]
  fin_cases i
  · change Finsupp.single (0 : Fin 3) _ (0 : Fin 3) + Finsupp.single (1 : Fin 3) _ (0 : Fin 3) =
      1 - (t : ℝ)
    simp [homeomorphI_symm_weights_zero]
  · change Finsupp.single (0 : Fin 3) _ (1 : Fin 3) + Finsupp.single (1 : Fin 3) _ (1 : Fin 3) =
      (t : ℝ)
    simp [homeomorphI_symm_weights_one]
  · change Finsupp.single (0 : Fin 3) _ (2 : Fin 3) + Finsupp.single (1 : Fin 3) _ (2 : Fin 3) = 0
    simp

lemma simplex1Equiv_δ_zero {X : TopCat.{0}} (τ : SingularSimplex X 2) (t : I) :
    simplex1Equiv X ((TopCat.toSSet.obj X).δ 0 τ) t =
      simplexEquiv X 2 τ
        (bary2 0 (1 - (t : ℝ)) (t : ℝ) le_rfl
          (sub_nonneg.mpr (unitInterval.le_one t)) (unitInterval.nonneg t) (by ring)) := by
  rw [simplex1Equiv_apply, simplexEquiv_δ, ContinuousMap.comp_apply,
    stdSimplexFace_zero_homeomorphI_symm]

lemma simplex1Equiv_δ_one {X : TopCat.{0}} (τ : SingularSimplex X 2) (t : I) :
    simplex1Equiv X ((TopCat.toSSet.obj X).δ 1 τ) t =
      simplexEquiv X 2 τ
        (bary2 (1 - (t : ℝ)) 0 (t : ℝ)
          (sub_nonneg.mpr (unitInterval.le_one t)) le_rfl (unitInterval.nonneg t) (by ring)) := by
  rw [simplex1Equiv_apply, simplexEquiv_δ, ContinuousMap.comp_apply,
    stdSimplexFace_one_homeomorphI_symm]

lemma simplex1Equiv_δ_two {X : TopCat.{0}} (τ : SingularSimplex X 2) (t : I) :
    simplex1Equiv X ((TopCat.toSSet.obj X).δ 2 τ) t =
      simplexEquiv X 2 τ
        (bary2 (1 - (t : ℝ)) (t : ℝ) 0
          (sub_nonneg.mpr (unitInterval.le_one t)) (unitInterval.nonneg t) le_rfl (by ring)) := by
  rw [simplex1Equiv_apply, simplexEquiv_δ, ContinuousMap.comp_apply,
    stdSimplexFace_two_homeomorphI_symm]

end Geometry

section ConcreteChains

/-- The cofan `AddCommGrpCat.of (α →₀ ℤ)` of copies of `ℤ` indexed by `α`. -/
def finsuppCofan (α : Type) : Cofan (fun _ : α ↦ AddCommGrpCat.of ℤ) :=
  Cofan.mk (AddCommGrpCat.of (α →₀ ℤ)) (fun a ↦ AddCommGrpCat.ofHom (Finsupp.singleAddHom a))

/-- `finsuppCofan α` is a colimit cofan in `AddCommGrpCat.{0}`. -/
def isColimitFinsuppCofan (α : Type) : IsColimit (finsuppCofan α) where
  desc s := AddCommGrpCat.ofHom (Finsupp.liftAddHom (fun a ↦ (s.ι.app ⟨a⟩).hom))
  fac s j := by
    cases j with
    | mk a =>
      ext x
      simp [finsuppCofan]
  uniq s m hm := by
    ext : 1
    apply Finsupp.addHom_ext
    intro a x
    have h := congr_arg (fun f : AddCommGrpCat.of ℤ ⟶ s.pt ↦ f x) (hm ⟨a⟩)
    change m (Finsupp.single a x) = (s.ι.app ⟨a⟩) x at h
    change m (Finsupp.single a x) =
      Finsupp.liftAddHom (fun b ↦ (s.ι.app ⟨b⟩).hom) (Finsupp.single a x)
    rw [Finsupp.liftAddHom_apply_single]
    exact h

/-- Canonical isomorphism identifying the degree-`n` singular chain group with `SingularChain X n`. -/
def singularChainIso (X : TopCat.{0}) (n : ℕ) :
    (singularChainComplex X).X n ≅ AddCommGrpCat.of (SingularChain X n) :=
  ((TopCat.toSSet.obj X).isColimitChainComplexXCofan (AddCommGrpCat.of ℤ) n).coconePointUniqueUpToIso
    (isColimitFinsuppCofan (SingularSimplex X n))

@[reassoc (attr := simp)]
lemma ιChainComplex_comp_singularChainIso_hom (X : TopCat.{0}) {n : ℕ}
    (s : SingularSimplex X n) :
    (TopCat.toSSet.obj X).ιChainComplex s ≫ (singularChainIso X n).hom =
      AddCommGrpCat.ofHom (Finsupp.singleAddHom s) :=
  ((TopCat.toSSet.obj X).isColimitChainComplexXCofan (AddCommGrpCat.of ℤ) n).comp_coconePointUniqueUpToIso_hom
    (isColimitFinsuppCofan (SingularSimplex X n)) ⟨s⟩

/-- Concrete induced chain map on `SingularChain X n`. -/
def mapChain {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ) :
    SingularChain X n →+ SingularChain Y n :=
  Finsupp.mapDomain.addMonoidHom ((TopCat.toSSet.map f).app (.op ⦋n⦌))

@[simp]
lemma mapChain_single {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ)
    (s : SingularSimplex X n) (k : ℤ) :
    mapChain f n (Finsupp.single s k) =
      Finsupp.single ((TopCat.toSSet.map f).app (.op ⦋n⦌) s) k := by
  simp [mapChain]

@[reassoc]
lemma chainComplexMap_comp_singularChainIso_hom {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ) :
    (SSet.chainComplexMap (TopCat.toSSet.map f) (AddCommGrpCat.of ℤ)).f n ≫
        (singularChainIso Y n).hom =
      (singularChainIso X n).hom ≫ AddCommGrpCat.ofHom (mapChain f n) := by
  apply SSet.chainComplex_hom_ext
  intro s
  rw [SSet.ι_chainComplexMap_f_assoc, ιChainComplex_comp_singularChainIso_hom,
    ιChainComplex_comp_singularChainIso_hom_assoc]
  ext k
  simp [mapChain]

/-- The concrete alternating-face boundary homomorphism `∂_{n+1} : C_{n+1}(X) →+ C_n(X)`. -/
def boundary (X : TopCat.{0}) (n : ℕ) : SingularChain X (n + 1) →+ SingularChain X n :=
  Finsupp.liftAddHom (fun s ↦
    zmultiplesHom (SingularChain X n)
      (∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • Finsupp.single ((TopCat.toSSet.obj X).δ i s) 1))

lemma boundary_single_one (X : TopCat.{0}) (n : ℕ) (s : SingularSimplex X (n + 1)) :
    boundary X n (Finsupp.single s 1) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • Finsupp.single ((TopCat.toSSet.obj X).δ i s) 1 := by
  simp [boundary]

private lemma addCommGrpCat_sum_apply {A B : AddCommGrpCat.{0}} {ι : Type*}
    (S : Finset ι) (g : ι → (A ⟶ B)) (a : A) :
    (∑ i ∈ S, g i) a = ∑ i ∈ S, (g i) a := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact congr_arg ((g i) a + ·) ih

@[reassoc]
lemma d_comp_singularChainIso_hom (X : TopCat.{0}) (n : ℕ) :
    (singularChainComplex X).d (n + 1) n ≫ (singularChainIso X n).hom =
      (singularChainIso X (n + 1)).hom ≫ AddCommGrpCat.ofHom (boundary X n) := by
  apply SSet.chainComplex_hom_ext
  intro s
  rw [SSet.ιChainComplex_d_assoc, Preadditive.sum_comp, ιChainComplex_comp_singularChainIso_hom_assoc]
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext_int
  change (∑ i : Fin (n + 2),
      ((-1 : ℤ) ^ i.val • (TopCat.toSSet.obj X).ιChainComplex ((TopCat.toSSet.obj X).δ i s)) ≫
        (singularChainIso X n).hom) (1 : ℤ) =
    boundary X n (Finsupp.single s 1)
  rw [addCommGrpCat_sum_apply, boundary_single_one]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Preadditive.zsmul_comp, ιChainComplex_comp_singularChainIso_hom]
  rfl

/-- Concrete degree-`0` chain isomorphism identifying `(singularChainComplex X).X 0` with
`X →₀ ℤ`. -/
noncomputable def singularChain0Iso (X : TopCat.{0}) :
    (singularChainComplex X).X 0 ≅ AddCommGrpCat.of (X →₀ ℤ) :=
  singularChainIso X 0 ≪≫
    (Finsupp.domCongr ((TopCat.toSSetObj₀Equiv (X := X)))).toAddCommGrpIso

/-- Explicit degree-`1` boundary map `∂₁ : C₁(X) →+ (X →₀ ℤ)` sending a `1`-simplex `s` to
`s(1) - s(0)`. -/
def boundary₁ (X : TopCat.{0}) : SingularChain X 1 →+ (X →₀ ℤ) :=
  Finsupp.liftAddHom (fun s ↦
    zmultiplesHom (X →₀ ℤ)
      (Finsupp.single (simplex1Target s) 1 - Finsupp.single (simplex1Source s) 1))

@[simp]
lemma boundary₁_single_one (X : TopCat.{0}) (s : SingularSimplex X 1) :
    boundary₁ X (Finsupp.single s 1) =
      Finsupp.single (simplex1Target s) 1 - Finsupp.single (simplex1Source s) 1 := by
  simp [boundary₁]

/-- Explicit degree-`2` boundary map `∂₂ : C₂(X) →+ C₁(X)`. -/
abbrev boundary₂ (X : TopCat.{0}) : SingularChain X 2 →+ SingularChain X 1 :=
  boundary X 1

lemma boundary₂_single_one (X : TopCat.{0}) (τ : SingularSimplex X 2) :
    boundary₂ X (Finsupp.single τ 1) =
      Finsupp.single ((TopCat.toSSet.obj X).δ 0 τ) 1 -
        Finsupp.single ((TopCat.toSSet.obj X).δ 1 τ) 1 +
        Finsupp.single ((TopCat.toSSet.obj X).δ 2 τ) 1 := by
  rw [boundary_single_one, Fin.sum_univ_three]
  simp [sub_eq_add_neg]

lemma domCongr_comp_boundary_zero (X : TopCat.{0}) :
    (Finsupp.domCongr ((TopCat.toSSetObj₀Equiv (X := X)))).toAddMonoidHom.comp (boundary X 0) = boundary₁ X := by
  apply Finsupp.addHom_ext
  intro s k
  simp only [AddMonoidHom.coe_comp, Function.comp_apply, boundary, boundary₁,
    Finsupp.liftAddHom_apply_single, zmultiplesHom_apply, map_zsmul]
  congr 1
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_smul,
    AddEquiv.toAddMonoidHom_eq_coe, map_add, map_neg]
  change Finsupp.equivMapDomain ((TopCat.toSSetObj₀Equiv (X := X))) (Finsupp.single ((TopCat.toSSet.obj X).δ 0 s) 1) +
      -Finsupp.equivMapDomain ((TopCat.toSSetObj₀Equiv (X := X))) (Finsupp.single ((TopCat.toSSet.obj X).δ 1 s) 1) =
    Finsupp.single (simplex1Target s) 1 - Finsupp.single (simplex1Source s) 1
  simp only [Finsupp.equivMapDomain_single, toSSetObj₀Equiv_δ_zero, toSSetObj₀Equiv_δ_one,
    sub_eq_add_neg]

@[reassoc]
lemma d10_comp_singularChain0Iso_hom (X : TopCat.{0}) :
    (singularChainComplex X).d 1 0 ≫ (singularChain0Iso X).hom =
      (singularChainIso X 1).hom ≫ AddCommGrpCat.ofHom (boundary₁ X) := by
  rw [singularChain0Iso, Iso.trans_hom, d_comp_singularChainIso_hom_assoc]
  congr 1
  change AddCommGrpCat.ofHom (boundary X 0) ≫
    AddCommGrpCat.ofHom (Finsupp.domCongr ((TopCat.toSSetObj₀Equiv (X := X)))).toAddMonoidHom =
    AddCommGrpCat.ofHom (boundary₁ X)
  rw [← AddCommGrpCat.ofHom_comp]
  exact congr_arg AddCommGrpCat.ofHom (domCongr_comp_boundary_zero X)

lemma boundary₁_comp_boundary₂ (X : TopCat.{0}) :
    (boundary₁ X).comp (boundary₂ X) = 0 := by
  have h0 : (singularChainComplex X).d 2 1 ≫ (singularChainComplex X).d 1 0 = 0 :=
    (singularChainComplex X).d_comp_d 2 1 0
  have h1 : (singularChainIso X 2).hom ≫
      AddCommGrpCat.ofHom ((boundary₁ X).comp (boundary₂ X)) = 0 := by
    rw [AddCommGrpCat.ofHom_comp, ← d_comp_singularChainIso_hom_assoc,
      ← d10_comp_singularChain0Iso_hom, reassoc_of% h0, zero_comp]
  have h2 := (cancel_epi (singularChainIso X 2).hom).mp (by simpa using h1)
  exact congr_arg AddCommGrpCat.Hom.hom h2

lemma boundary₁_comp_mapChain {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (boundary₁ Y).comp (mapChain f 1) =
      (Finsupp.mapDomain.addMonoidHom f).comp (boundary₁ X) := by
  apply Finsupp.addHom_ext
  intro s k
  simp only [AddMonoidHom.coe_comp, Function.comp_apply, mapChain_single, boundary₁,
    Finsupp.liftAddHom_apply_single, zmultiplesHom_apply, map_zsmul, map_sub,
    Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_single,
    simplex1Target_map, simplex1Source_map]

lemma boundary₂_comp_mapChain {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (boundary₂ Y).comp (mapChain f 2) = (mapChain f 1).comp (boundary₂ X) := by
  have hnat : (SSet.chainComplexMap (TopCat.toSSet.map f) (AddCommGrpCat.of ℤ)).f 2 ≫
      (singularChainComplex Y).d 2 1 =
      (singularChainComplex X).d 2 1 ≫
        (SSet.chainComplexMap (TopCat.toSSet.map f) (AddCommGrpCat.of ℤ)).f 1 :=
    (SSet.chainComplexMap (TopCat.toSSet.map f) (AddCommGrpCat.of ℤ)).comm 2 1
  have h1 : (singularChainIso X 2).hom ≫ AddCommGrpCat.ofHom ((boundary₂ Y).comp (mapChain f 2)) =
      (singularChainIso X 2).hom ≫ AddCommGrpCat.ofHom ((mapChain f 1).comp (boundary₂ X)) := by
    rw [AddCommGrpCat.ofHom_comp, AddCommGrpCat.ofHom_comp,
      ← Category.assoc, ← chainComplexMap_comp_singularChainIso_hom f 2,
      Category.assoc, ← d_comp_singularChainIso_hom Y 1,
      reassoc_of% hnat,
      chainComplexMap_comp_singularChainIso_hom f 1,
      d_comp_singularChainIso_hom_assoc X 1]
  exact congr_arg AddCommGrpCat.Hom.hom ((cancel_epi (singularChainIso X 2).hom).mp h1)

end ConcreteChains

section ConcreteHomology

/-- Concrete short complex `C₂(X) --∂₂--> C₁(X) --∂₁--> (X →₀ ℤ)`. -/
def concreteShortComplex₁ (X : TopCat.{0}) : ShortComplex AddCommGrpCat.{0} :=
  ShortComplex.mk
    (AddCommGrpCat.ofHom (boundary₂ X))
    (AddCommGrpCat.ofHom (boundary₁ X))
    (by
      rw [← AddCommGrpCat.ofHom_comp, boundary₁_comp_boundary₂]
      rfl)

/-- Isomorphism between the abstract short complex `(singularChainComplex X).sc' 2 1 0`
and `concreteShortComplex₁ X`. -/
def shortComplex₁Iso (X : TopCat.{0}) :
    (singularChainComplex X).sc' 2 1 0 ≅ concreteShortComplex₁ X :=
  ShortComplex.isoMk
    (singularChainIso X 2)
    (singularChainIso X 1)
    (singularChain0Iso X)
    (d_comp_singularChainIso_hom X 1).symm
    (d10_comp_singularChain0Iso_hom X).symm

/-- Concrete morphism of short complexes induced by `f : X ⟶ Y`. -/
def concreteShortComplex₁Map {X Y : TopCat.{0}} (f : X ⟶ Y) :
    concreteShortComplex₁ X ⟶ concreteShortComplex₁ Y where
  τ₁ := AddCommGrpCat.ofHom (mapChain f 2)
  τ₂ := AddCommGrpCat.ofHom (mapChain f 1)
  τ₃ := AddCommGrpCat.ofHom (Finsupp.mapDomain.addMonoidHom f)
  comm₁₂ := by
    dsimp [concreteShortComplex₁]
    rw [← AddCommGrpCat.ofHom_comp, ← AddCommGrpCat.ofHom_comp]
    exact congr_arg AddCommGrpCat.ofHom (boundary₂_comp_mapChain f)
  comm₂₃ := by
    dsimp [concreteShortComplex₁]
    rw [← AddCommGrpCat.ofHom_comp, ← AddCommGrpCat.ofHom_comp]
    exact congr_arg AddCommGrpCat.ofHom (boundary₁_comp_mapChain f)

lemma shortComplex₁Iso_naturality {X Y : TopCat.{0}} (f : X ⟶ Y) :
    ((HomologicalComplex.shortComplexFunctor' AddCommGrpCat.{0} (ComplexShape.down ℕ) 2 1 0).map
        (SSet.chainComplexMap (TopCat.toSSet.map f) (AddCommGrpCat.of ℤ))) ≫
      (shortComplex₁Iso Y).hom =
      (shortComplex₁Iso X).hom ≫ concreteShortComplex₁Map f := by
  apply ShortComplex.hom_ext
  · exact chainComplexMap_comp_singularChainIso_hom f 2
  · exact chainComplexMap_comp_singularChainIso_hom f 1
  · change (SSet.chainComplexMap (TopCat.toSSet.map f) (AddCommGrpCat.of ℤ)).f 0 ≫
        (singularChain0Iso Y).hom =
      (singularChain0Iso X).hom ≫ AddCommGrpCat.ofHom (Finsupp.mapDomain.addMonoidHom f)
    dsimp [singularChain0Iso]
    rw [← Category.assoc, chainComplexMap_comp_singularChainIso_hom f 0, Category.assoc, Category.assoc]
    congr 1
    apply AddCommGrpCat.hom_ext
    apply Finsupp.addHom_ext
    intro s k
    simp only [AddCommGrpCat.hom_comp, AddCommGrpCat.hom_ofHom, AddMonoidHom.coe_comp,
      Function.comp_apply, mapChain_single, Finsupp.mapDomain.addMonoidHom_apply]
    change Finsupp.equivMapDomain ((TopCat.toSSetObj₀Equiv (X := Y)))
        (Finsupp.single ((TopCat.toSSet.map f).app (.op ⦋0⦌) s) k) =
      Finsupp.mapDomain f (Finsupp.equivMapDomain ((TopCat.toSSetObj₀Equiv (X := X))) (Finsupp.single s k))
    simp [Finsupp.equivMapDomain_single, Finsupp.mapDomain_single, TopCat.toSSetObj₀Equiv_apply]; rfl

/-- The subgroup `Z₁(X) = ker(∂₁)` of singular `1`-cycles on `X`. -/
abbrev cycles₁ (X : TopCat.{0}) : AddSubgroup (SingularChain X 1) :=
  ((concreteShortComplex₁ X).g.hom).ker

/-- The subgroup `B₁(X) ⊆ Z₁(X)` of singular `1`-boundaries on `X`. -/
abbrev boundaries₁ (X : TopCat.{0}) : AddSubgroup (cycles₁ X) :=
  (concreteShortComplex₁ X).abToCycles.range

lemma mem_boundaries₁_iff (X : TopCat.{0}) (z : cycles₁ X) :
    z ∈ boundaries₁ X ↔ ∃ c : SingularChain X 2, boundary₂ X c = z.1 := by
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, congr_arg Subtype.val hc⟩
  · rintro ⟨c, hc⟩
    exact ⟨c, Subtype.ext hc⟩

/-- Explicit isomorphism in `AddCommGrpCat.{0}` identifying Mathlib's first singular homology
`H₁(X; ℤ)` with the concrete quotient `Z₁(X) / B₁(X)`. -/
def singularHomology₁Iso (X : TopCat.{0}) :
    singularHomology₁ X ≅ AddCommGrpCat.of (cycles₁ X ⧸ boundaries₁ X) :=
  (singularChainComplex X).homologyIsoSc' 2 1 0 (by simp) (by simp) ≪≫
    ShortComplex.homologyMapIso (shortComplex₁Iso X) ≪≫
    (concreteShortComplex₁ X).abHomologyIso

/-- Explicit `AddEquiv` identifying Mathlib's first singular homology `H₁(X; ℤ)` with
`cycles₁ X ⧸ boundaries₁ X`. -/
def singularHomology₁AddEquiv (X : TopCat.{0}) :
    singularHomology₁ X ≃+ (cycles₁ X ⧸ boundaries₁ X) :=
  (singularHomology₁Iso X).addCommGroupIsoToAddEquiv

/-- Canonical quotient homomorphism `Z₁(X) →+ H₁(X; ℤ)` sending a `1`-cycle to its homology class. -/
def toH₁ (X : TopCat.{0}) : cycles₁ X →+ singularHomology₁ X :=
  (singularHomology₁AddEquiv X).symm.toAddMonoidHom.comp (QuotientAddGroup.mk' (boundaries₁ X))

lemma toH₁_surjective (X : TopCat.{0}) : Function.Surjective (toH₁ X) :=
  (singularHomology₁AddEquiv X).symm.surjective.comp (QuotientAddGroup.mk'_surjective (boundaries₁ X))

lemma singularHomology₁AddEquiv_toH₁ (X : TopCat.{0}) (z : cycles₁ X) :
    singularHomology₁AddEquiv X (toH₁ X z) = QuotientAddGroup.mk z := by
  simp [toH₁]

lemma toH₁_eq_zero_iff (X : TopCat.{0}) (z : cycles₁ X) :
    toH₁ X z = 0 ↔ ∃ c : SingularChain X 2, boundary₂ X c = z.1 := by
  rw [← (singularHomology₁AddEquiv X).map_eq_zero_iff, singularHomology₁AddEquiv_toH₁,
    QuotientAddGroup.eq_zero_iff, mem_boundaries₁_iff]

lemma toH₁_eq_iff (X : TopCat.{0}) (z₁ z₂ : cycles₁ X) :
    toH₁ X z₁ = toH₁ X z₂ ↔ ∃ c : SingularChain X 2, boundary₂ X c = z₁.1 - z₂.1 := by
  rw [← sub_eq_zero, ← map_sub, toH₁_eq_zero_iff]
  rfl

/-- Map on `1`-cycles induced by a continuous map `f : X ⟶ Y`. -/
def mapCycles₁ {X Y : TopCat.{0}} (f : X ⟶ Y) : cycles₁ X →+ cycles₁ Y where
  toFun z := ⟨mapChain f 1 z.1, by
    change boundary₁ Y (mapChain f 1 z.1) = 0
    have h := congr_arg (fun φ : SingularChain X 1 →+ (Y →₀ ℤ) ↦ φ z.1)
      (boundary₁_comp_mapChain f)
    dsimp at h
    have hz : boundary₁ X z.1 = 0 := z.2
    rw [h, hz, map_zero]⟩
  map_zero' := by ext : 1; simp
  map_add' z₁ z₂ := by ext : 1; simp

@[simp]
lemma mapCycles₁_coe {X Y : TopCat.{0}} (f : X ⟶ Y) (z : cycles₁ X) :
    (mapCycles₁ f z : SingularChain Y 1) = mapChain f 1 z.1 := rfl

lemma mapCycles₁_mem_boundaries₁ {X Y : TopCat.{0}} (f : X ⟶ Y) {z : cycles₁ X}
    (hz : z ∈ boundaries₁ X) : mapCycles₁ f z ∈ boundaries₁ Y := by
  rw [mem_boundaries₁_iff] at hz ⊢
  obtain ⟨c, hc⟩ := hz
  refine ⟨mapChain f 2 c, ?_⟩
  have h := congr_arg (fun φ : SingularChain X 2 →+ SingularChain Y 1 ↦ φ c)
    (boundary₂_comp_mapChain f)
  dsimp at h
  rw [h, hc, mapCycles₁_coe]

/-- Quotient map `(cycles₁ X ⧸ boundaries₁ X) →+ (cycles₁ Y ⧸ boundaries₁ Y)` induced by `f`. -/
def mapConcreteH₁ {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (cycles₁ X ⧸ boundaries₁ X) →+ (cycles₁ Y ⧸ boundaries₁ Y) :=
  QuotientAddGroup.map (boundaries₁ X) (boundaries₁ Y) (mapCycles₁ f)
    (fun _ hz ↦ mapCycles₁_mem_boundaries₁ f hz)

lemma singularHomology₁Iso_naturality {X Y : TopCat.{0}} (f : X ⟶ Y) :
    singularHomology₁Map f ≫ (singularHomology₁Iso Y).hom =
      (singularHomology₁Iso X).hom ≫ AddCommGrpCat.ofHom (mapConcreteH₁ f) := by
  let φ : singularChainComplex X ⟶ singularChainComplex Y :=
    SSet.chainComplexMap (TopCat.toSSet.map f) (AddCommGrpCat.of ℤ)
  have hsc : HomologicalComplex.homologyMap φ 1 ≫
      ((singularChainComplex Y).homologyIsoSc' 2 1 0 (by simp) (by simp)).hom =
      ((singularChainComplex X).homologyIsoSc' 2 1 0 (by simp) (by simp)).hom ≫
        ShortComplex.homologyMap
          ((HomologicalComplex.shortComplexFunctor' AddCommGrpCat.{0} (ComplexShape.down ℕ) 2 1 0).map φ) := by
    rw [← cancel_epi ((singularChainComplex X).homologyπ 1),
      HomologicalComplex.homologyπ_naturality_assoc,
      HomologicalComplex.π_homologyIsoSc'_hom,
      HomologicalComplex.π_homologyIsoSc'_hom_assoc]
    change (HomologicalComplex.cyclesMap φ 1 ≫ ((singularChainComplex Y).cyclesIsoSc' 2 1 0 (by simp) (by simp)).hom) ≫
        ((singularChainComplex Y).sc' 2 1 0).homologyπ =
      ((singularChainComplex X).cyclesIsoSc' 2 1 0 (by simp) (by simp)).hom ≫
        ((singularChainComplex X).sc' 2 1 0).homologyπ ≫ _
    rw [ShortComplex.homologyπ_naturality, ← Category.assoc]
    congr 1
    rw [← cancel_mono ((singularChainComplex Y).sc' 2 1 0).iCycles]
    simp only [Category.assoc, HomologicalComplex.cyclesIsoSc'_hom_iCycles,
      ShortComplex.cyclesMap_i, HomologicalComplex.cyclesMap_i]
    rw [← Category.assoc, HomologicalComplex.cyclesIsoSc'_hom_iCycles]
    rfl
  have hmid : ShortComplex.homologyMap
      ((HomologicalComplex.shortComplexFunctor' AddCommGrpCat.{0} (ComplexShape.down ℕ) 2 1 0).map φ) ≫
      (ShortComplex.homologyMapIso (shortComplex₁Iso Y)).hom =
      (ShortComplex.homologyMapIso (shortComplex₁Iso X)).hom ≫
        ShortComplex.homologyMap (concreteShortComplex₁Map f) := by
    change ShortComplex.homologyMap
        ((HomologicalComplex.shortComplexFunctor' AddCommGrpCat.{0} (ComplexShape.down ℕ) 2 1 0).map φ) ≫
        ShortComplex.homologyMap (shortComplex₁Iso Y).hom =
      ShortComplex.homologyMap (shortComplex₁Iso X).hom ≫
        ShortComplex.homologyMap (concreteShortComplex₁Map f)
    rw [← ShortComplex.homologyMap_comp, ← ShortComplex.homologyMap_comp,
      shortComplex₁Iso_naturality f]
  have hab : ShortComplex.homologyMap (concreteShortComplex₁Map f) ≫
      (concreteShortComplex₁ Y).abHomologyIso.hom =
      (concreteShortComplex₁ X).abHomologyIso.hom ≫ AddCommGrpCat.ofHom (mapConcreteH₁ f) := by
    let hX := (concreteShortComplex₁ X).abLeftHomologyData
    let hY := (concreteShortComplex₁ Y).abLeftHomologyData
    let mc : hX.K ⟶ hY.K := AddCommGrpCat.ofHom (mapCycles₁ f)
    let mh : hX.H ⟶ hY.H := AddCommGrpCat.ofHom (mapConcreteH₁ f)
    change ShortComplex.homologyMap (concreteShortComplex₁Map f) ≫ hY.homologyIso.hom =
      hX.homologyIso.hom ≫ mh
    apply (cancel_epi (concreteShortComplex₁ X).homologyπ).mp
    have hcyc : ShortComplex.cyclesMap (concreteShortComplex₁Map f) ≫ hY.cyclesIso.hom =
        hX.cyclesIso.hom ≫ mc := by
      apply (cancel_mono hY.i).mp
      rw [Category.assoc, hY.cyclesIso_hom_comp_i, ShortComplex.cyclesMap_i, Category.assoc]
      have hsub : mc ≫ hY.i = hX.i ≫ (concreteShortComplex₁Map f).τ₂ := by
        ext ⟨z, hz⟩
        rfl
      rw [hsub, ← Category.assoc, hX.cyclesIso_hom_comp_i]
    have hquot : mc ≫ hY.π = hX.π ≫ mh := by
      apply AddCommGrpCat.hom_ext
      ext z
      rfl
    calc
      (concreteShortComplex₁ X).homologyπ ≫
          ShortComplex.homologyMap (concreteShortComplex₁Map f) ≫ hY.homologyIso.hom
          = ShortComplex.cyclesMap (concreteShortComplex₁Map f) ≫
              (concreteShortComplex₁ Y).homologyπ ≫ hY.homologyIso.hom :=
            ShortComplex.homologyπ_naturality_assoc _ _
      _ = ShortComplex.cyclesMap (concreteShortComplex₁Map f) ≫ hY.cyclesIso.hom ≫ hY.π := by
            rw [hY.homologyπ_comp_homologyIso_hom]
      _ = hX.cyclesIso.hom ≫ mc ≫ hY.π := by rw [← Category.assoc, hcyc, Category.assoc]
      _ = hX.cyclesIso.hom ≫ hX.π ≫ mh := by rw [hquot]
      _ = (concreteShortComplex₁ X).homologyπ ≫ hX.homologyIso.hom ≫ mh := by
            rw [← Category.assoc, ← hX.homologyπ_comp_homologyIso_hom, Category.assoc]
  change HomologicalComplex.homologyMap φ 1 ≫
      (((singularChainComplex Y).homologyIsoSc' 2 1 0 (by simp) (by simp)).hom ≫
        (ShortComplex.homologyMapIso (shortComplex₁Iso Y)).hom ≫
        (concreteShortComplex₁ Y).abHomologyIso.hom) =
    (((singularChainComplex X).homologyIsoSc' 2 1 0 (by simp) (by simp)).hom ≫
        (ShortComplex.homologyMapIso (shortComplex₁Iso X)).hom ≫
        (concreteShortComplex₁ X).abHomologyIso.hom) ≫
      AddCommGrpCat.ofHom (mapConcreteH₁ f)
  rw [reassoc_of% hsc, reassoc_of% hmid, Category.assoc, Category.assoc, hab]
  rfl

lemma singularHomology₁Map_toH₁ {X Y : TopCat.{0}} (f : X ⟶ Y) (z : cycles₁ X) :
    singularHomology₁Map f (toH₁ X z) = toH₁ Y (mapCycles₁ f z) := by
  apply (singularHomology₁AddEquiv Y).injective
  have h := congr_arg (fun φ : singularHomology₁ X ⟶ AddCommGrpCat.of (cycles₁ Y ⧸ boundaries₁ Y) ↦
      φ (toH₁ X z)) (singularHomology₁Iso_naturality f)
  change (singularHomology₁Iso Y).hom (singularHomology₁Map f (toH₁ X z)) =
    (singularHomology₁Iso Y).hom (toH₁ Y (mapCycles₁ f z))
  rw [show (singularHomology₁Iso Y).hom (singularHomology₁Map f (toH₁ X z)) =
      (singularHomology₁Map f ≫ (singularHomology₁Iso Y).hom) (toH₁ X z) from rfl, h]
  change mapConcreteH₁ f (singularHomology₁AddEquiv X (toH₁ X z)) =
    singularHomology₁AddEquiv Y (toH₁ Y (mapCycles₁ f z))
  rw [singularHomology₁AddEquiv_toH₁, singularHomology₁AddEquiv_toH₁]
  rfl

end ConcreteHomology

end TruthMines.Core.AlgebraicTopology.Hurewicz
