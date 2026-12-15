/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Truth Mines autonomous research fleet
-/
import TruthMines.SmoothPoincare4D.MazurCorkClassAndRankStratification

/-!
# Pillar XXVI-C — Basepoint Dart-Dot Action, Lee Dot Invertibility & Negative-Crossing CMW Flip

Lifts the cochain-level basepoint Frobenius dart operator `diagramDartMulEndo R h t D d₀ ⟨0, 1⟩`
(`X_{d₀}`) to all-degree raw cohomology `natH p`, writhe-normalized `ℤ`-graded Khovanov / Bar-Natan /
Lee cohomology `ZH i`, and `(1, 2)` handlebody degree-`0` cohomology
`GeometricDottedKirby12Diagram.writheZeroCohomology R h t`, establishing four exact structural laws:

1. **Universal Quadratic Frobenius Dot Law (`diagramDartDotEndo_sq`, `dartDotWritheZeroMap_sq`)**:
   On every planar checkerboard diagram `D` and every dart `d₀`, `X_{d₀}² = t • id + h • X_{d₀}` holds
   strictly at the cochain level and on `natH p`, `ZH i`, and `writheZeroCohomology`.
2. **Universal Lee `(0, t)` Single-Dot Quotient Collapse (`dartDotWritheZeroMap_surjective_of_lee`)**:
   At `h = 0` whenever `IsUnit t` (including standard Lee `(h, t) = (0, 1)`), `X_{d₀}² = t • id`
   makes *every* dart-dot endomorphism `X_{d₀}` surjective on `writheZeroCohomology`, collapsing
   `writheZeroCohomology R 0 t ⧸ im(X_{d₀})` to `Subsingleton` (`0`) on *every* diagram (both Hopf
   and Mazur) and explaining why nilpotent `t = 0` is required for non-trivial dotted quotients.
3. **Strict Cochain-Level Negative-Crossing CMW Dot-Flip (`mazur_negativeCrossing_cochain_dotFlip`)**:
   On `mazurLinkDiagram` (`L7a3`), across negative crossings `{1, 3}` separating component-`0`
   (`1`-handle) dart `0` (`c₀`-orbit) from component-`0` darts `{5, 7, 12}` (`c₁`-orbit, including
   canonical `1`-handle basepoint `12` of `geometricMazurWindingThree12Diagram f`),
   `(X_0 + X_{d₃}) ω_{b₈} = h • ω_{b₈}` holds strictly on `2`-cochains over *every* `CommRing R`
   and `(h, t) ∈ R × R`; at Bar-Natan `(h, 0)` with `IsUnit h`, `im(X_0) ⊔ im(X_{12})` kills both
   Seifert classes `mazurZHZeroClass0` and `mazurZHZeroClass1`.
4. **Explicit `1`-Coboundary Dot-Transfer Matrix on `([ω₀], [ω₁])` (`mazurDotTransfer1Cochain_d1_eq`,
   `mazur_ZHZero_dotAction_on_seifertBasis`)**:
   Constructs `mazurDotTransfer1Cochain` supported at weight-`1` vertex `[3]` (`1₀ X₃ - X₀ 1₃`)
   with exact coboundary `d¹ y₀ = X_0 ω₀ - ω₁`, proving `[X_0 ω₀] = [ω₁]`,
   `[X_0 ω₁] = t • [ω₀] + h • [ω₁]`, `[X_{12} ω₀] = h • [ω₀] - [ω₁]`, and
   `[X_{12} ω₁] = -(t • [ω₀])` over *every* commutative ring `R` and *all* `(h, t) ∈ R × R`.
-/

set_option linter.style.longLine false
set_option autoImplicit false

namespace TruthMines.SmoothPoincare4D

universe u v

/-! ## Section 1: Quadratic Frobenius Dot Law & Functorial `natH` / `ZH` Dart-Dot Endomorphisms -/

/-- Exact quadratic Frobenius relation `X² = t · 1 + h · X` for `circleFrobeniusMul h t c₀ ⟨0, 1⟩`
on `MultiCircleState R I` over every commutative ring `R` and `(h, t) ∈ R × R`. -/
theorem circleFrobeniusMul_dot_sq {R : Type u} [CommRing R] (h t : R)
    {I : Type*} [DecidableEq I] (c₀ : I) (g : MultiCircleState R I) :
    circleFrobeniusMul h t c₀ ⟨0, 1⟩ (circleFrobeniusMul h t c₀ ⟨0, 1⟩ g) =
      t • g + h • circleFrobeniusMul h t c₀ ⟨0, 1⟩ g := by
  funext σ
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, circleFrobeniusMul_apply]
  dsimp only [boolSum, frobeniusActCoeff]
  have hupd2 : ∀ a b : Bool,
      Function.update (Function.update σ c₀ a) c₀ b = Function.update σ c₀ b := by
    intro a b; funext c
    by_cases hc : c = c₀ <;> simp [Function.update, hc]
  simp only [Function.update_self, hupd2]
  cases hσ : σ c₀
  · have hself : Function.update σ c₀ false = σ := by
      funext c; by_cases hc : c = c₀
      · subst hc; simp [hσ]
      · simp [Function.update, hc]
    rw [hself]; ring
  · have hself : Function.update σ c₀ true = σ := by
      funext c; by_cases hc : c = c₀
      · subst hc; simp [hσ]
      · simp [Function.update, hc]
    rw [hself]; ring

/-- Basepoint Frobenius dot endomorphism `X_{d₀} := diagramDartMulEndo R h t D d₀ ⟨0, 1⟩` on the
planar cochain complex `D.toNatCochainComplex R h t`. -/
def diagramDartDotEndo (R : Type u) [CommRing R] (h t : R)
    {n m : ℕ} (D : CheckerboardLinkDiagram n m) (d₀ : Fin m) :
    NatChainEndo (D.toNatCochainComplex R h t) :=
  diagramDartMulEndo R h t D d₀ ⟨0, 1⟩

/-- Strict cochain-level quadratic relation `X_{d₀} (X_{d₀} x) = t • x + h • X_{d₀} x` in every
degree `k : ℕ` on any planar checkerboard diagram `D`. -/
theorem diagramDartDotEndo_sq (R : Type u) [CommRing R] (h t : R)
    {n m : ℕ} (D : CheckerboardLinkDiagram n m) (d₀ : Fin m)
    (k : ℕ) (x : (D.toNatCochainComplex R h t).obj k) :
    (diagramDartDotEndo R h t D d₀).f k ((diagramDartDotEndo R h t D d₀).f k x) =
      t • x + h • (diagramDartDotEndo R h t D d₀).f k x := by
  funext v
  exact circleFrobeniusMul_dot_sq h t (cycleRepOf (smoothedPerm D v.1) d₀) (x v)

/-- View a `NatChainEndo C` as a `NatChainMap C C`. -/
def NatChainEndo.toNatChainMap {R : Type u} [CommRing R] {C : NatCochainComplex.{u, v} R}
    (E : NatChainEndo C) : NatChainMap C C where
  f := E.f
  comm := E.comm

/-- Induced `R`-linear map `A.natH p →ₗ[R] B.natH p` in every degree `p : ℕ` for any `NatChainMap`. -/
def NatChainMap.natHMap {R : Type u} [CommRing R] {A B : NatCochainComplex.{u, v} R}
    (Φ : NatChainMap A B) (p : ℕ) : A.natH p →ₗ[R] B.natH p :=
  let fKer : LinearMap.ker (A.d p) →ₗ[R] LinearMap.ker (B.d p) :=
    { toFun := fun z => ⟨Φ.f p z.1, by
        rw [LinearMap.mem_ker]
        have hc := LinearMap.congr_fun (Φ.comm p) z.1
        simp only [LinearMap.comp_apply] at hc
        rw [hc, LinearMap.mem_ker.mp z.2, map_zero]⟩
      map_add' := fun x y => Subtype.ext (map_add (Φ.f p) x.1 y.1)
      map_smul' := fun r x => Subtype.ext (map_smul (Φ.f p) r x.1) }
  Submodule.mapQ (A.coboundarySubmodule p) (B.coboundarySubmodule p) fKer (by
    intro z hz
    cases p with
    | zero =>
        change z ∈ (⊥ : Submodule R _) at hz
        rw [Submodule.mem_bot] at hz
        subst hz
        simp only [Submodule.mem_comap, map_zero]
        exact Submodule.zero_mem _
    | succ k =>
        rcases hz with ⟨u, hu⟩
        refine ⟨Φ.f k u, ?_⟩
        have hc := LinearMap.congr_fun (Φ.comm k) u
        simp only [LinearMap.comp_apply] at hc
        rw [hc, hu]; rfl)

@[simp]
theorem NatChainMap.natHMap_mk {R : Type u} [CommRing R] {A B : NatCochainComplex.{u, v} R}
    (Φ : NatChainMap A B) (p : ℕ) (z : LinearMap.ker (A.d p)) (hΦz : Φ.f p z.1 ∈ LinearMap.ker (B.d p)) :
    Φ.natHMap p (Submodule.Quotient.mk z) = Submodule.Quotient.mk ⟨Φ.f p z.1, hΦz⟩ :=
  rfl

/-- Functorial transport of `Φ.natHMap` across `shiftZ_ZHEquiv_natH` on `ℤ`-graded shifted complexes. -/
noncomputable def NatChainMap.shiftZHMap {R : Type u} [CommRing R]
    {A B : NatCochainComplex.{u, u} R} (Φ : NatChainMap A B) (nNeg : ℕ) (i : ℤ) :
    (A.shiftZ nNeg).ZH i →ₗ[R] (B.shiftZ nNeg).ZH i :=
  if hi : 0 ≤ i + (nNeg : ℤ) then
    let p := (i + (nNeg : ℤ)).toNat
    have hip : i + (nNeg : ℤ) = (p : ℤ) := (Int.toNat_of_nonneg hi).symm
    (shiftZ_ZHEquiv_natH B nNeg i p hip).symm.toLinearMap.comp
      ((Φ.natHMap p).comp (shiftZ_ZHEquiv_natH A nNeg i p hip).toLinearMap)
  else 0

theorem NatChainMap.shiftZHMap_intertwines_natH {R : Type u} [CommRing R]
    {A B : NatCochainComplex.{u, u} R} (Φ : NatChainMap A B) (nNeg : ℕ)
    (i : ℤ) (p : ℕ) (hip : i + (nNeg : ℤ) = (p : ℤ)) :
    (shiftZ_ZHEquiv_natH B nNeg i p hip).toLinearMap.comp (Φ.shiftZHMap nNeg i) =
      (Φ.natHMap p).comp (shiftZ_ZHEquiv_natH A nNeg i p hip).toLinearMap := by
  have hi : 0 ≤ i + (nNeg : ℤ) := by omega
  have hp : p = (i + (nNeg : ℤ)).toNat := by omega
  unfold NatChainMap.shiftZHMap
  rw [dite_eq_left_of_eq_true (eq_true hi)]
  subst hp
  apply LinearMap.ext; intro c
  dsimp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  exact (shiftZ_ZHEquiv_natH B nNeg i _ _).apply_symm_apply _

/-- Induced dart-dot `R`-linear endomorphism `X_{d₀}` on `natH p(D; R, h, t)`. -/
def diagramDartDotNatHMap (R : Type u) [CommRing R] (h t : R)
    {n m : ℕ} (D : CheckerboardLinkDiagram n m) (d₀ : Fin m) (p : ℕ) :
    (D.toNatCochainComplex R h t).natH p →ₗ[R] (D.toNatCochainComplex R h t).natH p :=
  (diagramDartDotEndo R h t D d₀).toNatChainMap.natHMap p

theorem diagramDartDotEndo_preserves_ker (R : Type u) [CommRing R] (h t : R)
    {n m : ℕ} (D : CheckerboardLinkDiagram n m) (d₀ : Fin m) (p : ℕ)
    {z : (D.toNatCochainComplex R h t).obj p}
    (hz : z ∈ LinearMap.ker ((D.toNatCochainComplex R h t).d p)) :
    (diagramDartDotEndo R h t D d₀).f p z ∈
      LinearMap.ker ((D.toNatCochainComplex R h t).d p) := by
  rw [LinearMap.mem_ker]
  have hc := LinearMap.congr_fun ((diagramDartDotEndo R h t D d₀).comm p) z
  simp only [LinearMap.comp_apply] at hc
  rw [hc, LinearMap.mem_ker.mp hz, map_zero]

theorem diagramDartDotNatHMap_mk (R : Type u) [CommRing R] (h t : R)
    {n m : ℕ} (D : CheckerboardLinkDiagram n m) (d₀ : Fin m) (p : ℕ)
    (z : LinearMap.ker ((D.toNatCochainComplex R h t).d p)) :
    diagramDartDotNatHMap R h t D d₀ p
      (Submodule.Quotient.mk (p := (D.toNatCochainComplex R h t).coboundarySubmodule p) z) =
      Submodule.Quotient.mk (p := (D.toNatCochainComplex R h t).coboundarySubmodule p)
        ⟨(diagramDartDotEndo R h t D d₀).f p z.1,
          diagramDartDotEndo_preserves_ker R h t D d₀ p z.2⟩ :=
  rfl

theorem diagramDartDotNatHMap_sq (R : Type u) [CommRing R] (h t : R)
    {n m : ℕ} (D : CheckerboardLinkDiagram n m) (d₀ : Fin m) (p : ℕ)
    (c : (D.toNatCochainComplex R h t).natH p) :
    diagramDartDotNatHMap R h t D d₀ p (diagramDartDotNatHMap R h t D d₀ p c) =
      t • c + h • diagramDartDotNatHMap R h t D d₀ p c := by
  refine Submodule.Quotient.induction_on _ c fun z => ?_
  rw [diagramDartDotNatHMap_mk, diagramDartDotNatHMap_mk]
  rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_add]
  congr 1
  apply Subtype.ext
  exact diagramDartDotEndo_sq R h t D d₀ p z.1

/-- Writhe-normalized `ℤ`-graded dart-dot cochain endomorphism on `D.toZKhovanovComplex R h t`. -/
def orientedDartDotZChainMap (R : Type u) [CommRing R] (h t : R)
    {n m : ℕ} (D : OrientedCheckerboardLinkDiagram n m) (d₀ : Fin m) :
    ZChainMap (D.toZKhovanovComplex R h t) (D.toZKhovanovComplex R h t) :=
  (diagramDartDotEndo R h t D.diagram d₀).toNatChainMap.toZShift D.negCount

/-- Writhe-normalized `ℤ`-graded dart-dot cohomology endomorphism `X_{d₀}` on `ZH^i(D; R, h, t)`. -/
noncomputable def orientedDartDotZHMap (R : Type u) [CommRing R] (h t : R)
    {n m : ℕ} (D : OrientedCheckerboardLinkDiagram n m) (d₀ : Fin m) (i : ℤ) :
    (D.toZKhovanovComplex R h t).ZH i →ₗ[R] (D.toZKhovanovComplex R h t).ZH i :=
  (diagramDartDotEndo R h t D.diagram d₀).toNatChainMap.shiftZHMap D.negCount i

theorem orientedDartDotZHMap_intertwines_natH (R : Type u) [CommRing R] (h t : R)
    {n m : ℕ} (D : OrientedCheckerboardLinkDiagram n m) (d₀ : Fin m)
    (i : ℤ) (p : ℕ) (hip : i + (D.negCount : ℤ) = (p : ℤ)) :
    (orientedZHEquiv_natH R h t D i p hip).toLinearMap.comp (orientedDartDotZHMap R h t D d₀ i) =
      (diagramDartDotNatHMap R h t D.diagram d₀ p).comp
        (orientedZHEquiv_natH R h t D i p hip).toLinearMap :=
  ((diagramDartDotEndo R h t D.diagram d₀).toNatChainMap).shiftZHMap_intertwines_natH
    D.negCount i p hip

/-- Dart-dot endomorphism `X_{d₀}` on `K.writheZeroCohomology R h t` (`ZH 0`) of a geometric
dotted `(1, 2)` handlebody diagram `K`. -/
noncomputable def GeometricDottedKirby12Diagram.dartDotWritheZeroMap
    (K : GeometricDottedKirby12Diagram) (R : Type u) [CommRing R] (h t : R) (d₀ : Fin K.darts) :
    K.writheZeroCohomology R h t →ₗ[R] K.writheZeroCohomology R h t :=
  (K.writheZeroCohomologyEquiv R h t).symm.toLinearMap.comp
    ((orientedDartDotZHMap R h t K.strandOrient.toOrientedDiagram d₀ 0).comp
      (K.writheZeroCohomologyEquiv R h t).toLinearMap)

/-- Canonical `i`-th `1`-handle basepoint dot operator `X_{(K.dottedBaseHalfEdge i).1}` on
`K.writheZeroCohomology R h t`. -/
noncomputable def GeometricDottedKirby12Diagram.oneHandleBaseDotMap
    (K : GeometricDottedKirby12Diagram) (R : Type u) [CommRing R] (h t : R)
    (i : Fin K.numOneHandles) :
    K.writheZeroCohomology R h t →ₗ[R] K.writheZeroCohomology R h t :=
  K.dartDotWritheZeroMap R h t (K.dottedBaseHalfEdge i).1

theorem GeometricDottedKirby12Diagram.dartDotWritheZeroMap_intertwines_natH
    (K : GeometricDottedKirby12Diagram) (R : Type u) [CommRing R] (h t : R)
    (d₀ : Fin K.darts) (p : ℕ)
    (hp : (0 : ℤ) + (K.strandOrient.toOrientedDiagram.negCount : ℤ) = (p : ℤ))
    (c : K.writheZeroCohomology R h t) :
    ((K.writheZeroCohomologyEquiv R h t).trans
      (orientedZHEquiv_natH R h t K.strandOrient.toOrientedDiagram 0 p hp))
        (K.dartDotWritheZeroMap R h t d₀ c) =
      diagramDartDotNatHMap R h t K.strandOrient.toOrientedDiagram.diagram d₀ p
        (((K.writheZeroCohomologyEquiv R h t).trans
          (orientedZHEquiv_natH R h t K.strandOrient.toOrientedDiagram 0 p hp)) c) := by
  have hint := LinearMap.congr_fun
    (orientedDartDotZHMap_intertwines_natH R h t K.strandOrient.toOrientedDiagram d₀ 0 p hp)
    ((K.writheZeroCohomologyEquiv R h t) c)
  simp only [LinearEquiv.trans_apply, GeometricDottedKirby12Diagram.dartDotWritheZeroMap,
    LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply] at hint ⊢
  exact hint

theorem GeometricDottedKirby12Diagram.dartDotWritheZeroMap_sq
    (K : GeometricDottedKirby12Diagram) (R : Type u) [CommRing R] (h t : R)
    (d₀ : Fin K.darts) (c : K.writheZeroCohomology R h t) :
    K.dartDotWritheZeroMap R h t d₀ (K.dartDotWritheZeroMap R h t d₀ c) =
      t • c + h • K.dartDotWritheZeroMap R h t d₀ c := by
  let p := K.strandOrient.toOrientedDiagram.negCount
  have hp : (0 : ℤ) + (K.strandOrient.toOrientedDiagram.negCount : ℤ) = (p : ℤ) := by omega
  let e := (K.writheZeroCohomologyEquiv R h t).trans
    (orientedZHEquiv_natH R h t K.strandOrient.toOrientedDiagram 0 p hp)
  have h1 := K.dartDotWritheZeroMap_intertwines_natH R h t d₀ p hp c
  have h2 := K.dartDotWritheZeroMap_intertwines_natH R h t d₀ p hp (K.dartDotWritheZeroMap R h t d₀ c)
  apply e.injective
  change e (K.dartDotWritheZeroMap R h t d₀ (K.dartDotWritheZeroMap R h t d₀ c)) =
    e (t • c + h • K.dartDotWritheZeroMap R h t d₀ c)
  rw [map_add, map_smul, map_smul, h2, h1, diagramDartDotNatHMap_sq]

/-! ## Section 2: Universal Lee `(0, t)` Single-Dot Surjectivity & Quotient Collapse -/

/-- **Universal Lee `(0, t)` Dot Invertibility & Quotient Vanishing**:
at `h = 0` whenever `IsUnit t` (e.g. standard Lee `(h, t) = (0, 1)`), `X_{d₀}² = t • id` implies
`K.dartDotWritheZeroMap R 0 t d₀` is surjective on *every* geometric `(1, 2)` handlebody diagram `K`
and *every* dart `d₀`, collapsing `K.writheZeroCohomology R 0 t ⧸ im(X_{d₀})` to `Subsingleton`. -/
theorem GeometricDottedKirby12Diagram.dartDotWritheZeroMap_surjective_of_lee
    (K : GeometricDottedKirby12Diagram) (R : Type u) [CommRing R] (t : R) (ht : IsUnit t)
    (d₀ : Fin K.darts) :
    Function.Surjective (K.dartDotWritheZeroMap R 0 t d₀) ∧
    LinearMap.range (K.dartDotWritheZeroMap R 0 t d₀) = ⊤ ∧
    Subsingleton (K.writheZeroCohomology R 0 t ⧸
      LinearMap.range (K.dartDotWritheZeroMap R 0 t d₀)) := by
  obtain ⟨u, rfl⟩ := ht
  have hsurj : Function.Surjective (K.dartDotWritheZeroMap R 0 (u : R) d₀) := by
    intro c
    refine ⟨((↑u⁻¹ : R) • K.dartDotWritheZeroMap R 0 (u : R) d₀ c), ?_⟩
    rw [map_smul, K.dartDotWritheZeroMap_sq R 0 (u : R) d₀ c, zero_smul, add_zero,
      smul_smul, Units.inv_mul, one_smul]
  have htop : LinearMap.range (K.dartDotWritheZeroMap R 0 (u : R) d₀) = ⊤ :=
    LinearMap.range_eq_top.mpr hsurj
  refine ⟨hsurj, htop, ⟨fun a b => ?_⟩⟩
  refine Submodule.Quotient.induction_on _ a fun x => ?_
  refine Submodule.Quotient.induction_on _ b fun y => ?_
  rw [Submodule.Quotient.eq, htop]
  trivial

/-! ## Section 3: Strict Cochain-Level Negative-Crossing CMW Dot-Flip on `mazurLinkDiagram` -/

private theorem seifertRep_ne :
    mazurSeifertRep0 ≠ mazurSeifertRep3 ∧
    mazurSeifertRep0 ≠ mazurSeifertRep8 ∧
    mazurSeifertRep3 ≠ mazurSeifertRep8 := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (congrArg Subtype.val h) (by decide)
  · exact absurd (congrArg Subtype.val h) (by decide)
  · exact absurd (congrArg Subtype.val h) (by decide)

/-- **Strict Cochain-Level Negative-Crossing CMW Dot-Flip on `mazurLinkDiagram`**:
across negative crossings `{1, 3}` separating component-`0` dart `0` (orbit `c₀`) from
component-`0` darts `d₃ ∈ {5, 7, 12}` (orbit `c₁`, including basepoint `12` of
`geometricMazurWindingThree12Diagram f`), `(X_0 + X_{d₃}) ω_{b₈} = h • ω_{b₈}` holds identically
on `2`-cochains over *every* commutative ring `R` and *all* `(h, t) ∈ R × R`. -/
theorem mazur_negativeCrossing_cochain_dotFlip
    (R : Type u) [CommRing R] (h t : R) (b₈ : Bool)
    (d₃ : Fin 14) (hd₃ : d₃ = 5 ∨ d₃ = 7 ∨ d₃ = 12) :
    (diagramDartDotEndo R h t mazurLinkDiagram 0).f 2 (mazurSeifertCocycle R b₈) +
      (diagramDartDotEndo R h t mazurLinkDiagram d₃).f 2 (mazurSeifertCocycle R b₈) =
      h • mazurSeifertCocycle R b₈ := by
  let D := mazurLinkDiagram
  funext w
  by_cases hw : w.1 = mazurSeifertVertex
  · have hw_sub : w = mazurSeifertSubVertex := Subtype.ext hw
    subst hw_sub
    have hself : mazurSeifertCocycle R b₈ mazurSeifertSubVertex = mazurSeifertAntisymState R b₈ :=
      diagramSingleVertexCochain_at_self R D mazurSeifertVertex (by decide) _
    have hrep0 : cycleRepOf (smoothedPerm D mazurSeifertVertex) 0 = mazurSeifertRep0 :=
      cycleRepOf_eq_rep_of_any_iter _ _ mazurSeifertRep0 (by decide)
    have hrep3 : cycleRepOf (smoothedPerm D mazurSeifertVertex) d₃ = mazurSeifertRep3 := by
      rcases hd₃ with rfl | rfl | rfl <;>
        exact cycleRepOf_eq_rep_of_any_iter _ _ mazurSeifertRep3 (by decide)
    change circleFrobeniusMul h t (cycleRepOf (smoothedPerm D mazurSeifertVertex) 0) ⟨0, 1⟩
        (mazurSeifertCocycle R b₈ mazurSeifertSubVertex) +
      circleFrobeniusMul h t (cycleRepOf (smoothedPerm D mazurSeifertVertex) d₃) ⟨0, 1⟩
        (mazurSeifertCocycle R b₈ mazurSeifertSubVertex) =
      h • (mazurSeifertCocycle R b₈ mazurSeifertSubVertex)
    rw [hself, hrep0, hrep3]
    funext σ
    obtain ⟨hne03, hne08, hne38⟩ := seifertRep_ne
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, circleFrobeniusMul_apply]
    dsimp only [boolSum, frobeniusActCoeff, mazurSeifertAntisymState, mazurSeifertBasis,
      Pi.sub_apply]
    simp only [Function.update_self,
      Function.update_of_ne hne03.symm, Function.update_of_ne hne08.symm,
      Function.update_of_ne hne03, Function.update_of_ne hne38.symm]
    cases σ mazurSeifertRep0 <;> cases σ mazurSeifertRep3 <;>
      cases σ mazurSeifertRep8 <;> cases b₈ <;> simp
  · have hzero : mazurSeifertCocycle R b₈ w = 0 :=
      diagramSingleVertexCochain_at_ne R D mazurSeifertVertex _ w hw
    change circleFrobeniusMul h t _ ⟨0, 1⟩ (mazurSeifertCocycle R b₈ w) +
      circleFrobeniusMul h t _ ⟨0, 1⟩ (mazurSeifertCocycle R b₈ w) =
      h • (mazurSeifertCocycle R b₈ w)
    rw [hzero, map_zero, map_zero, add_zero, smul_zero]

/-! ## Section 4: Explicit `1`-Coboundary at `[3]` & `(2 × 2)` Dot Action on `([ω₀], [ω₁])` -/

/-- Weight-`1` resolution vertex `[3] = ![false, false, false, true, false, false, false]` of
`mazurLinkDiagram` (smoothing negative crossing `3` alone, `2` circles `c₀ = 0` and `c₁ = 3`). -/
def mazurTransferVertex : CubeVertex 7 :=
  ![false, false, false, true, false, false, false]

noncomputable def mazurTransferRep0 :
    CycleRep (smoothedPerm mazurLinkDiagram mazurTransferVertex) :=
  ⟨0, cycleMin_self_of_iter _ 0 (by decide)⟩

noncomputable def mazurTransferRep3 :
    CycleRep (smoothedPerm mazurLinkDiagram mazurTransferVertex) :=
  ⟨3, cycleMin_self_of_iter _ 3 (by decide)⟩

private theorem mazurTransferRep_ne : mazurTransferRep0 ≠ mazurTransferRep3 :=
  fun h => absurd (congrArg Subtype.val h) (by decide)

private theorem mazurTransfer_rep_aux (x : Fin 14)
    (hle : ∀ k ∈ List.range 15,
      x ≤ iterApply (smoothedPerm mazurLinkDiagram mazurTransferVertex) k x) :
    x = 0 ∨ x = 3 := by
  revert hle; fin_cases x <;> decide

private theorem mazurTransfer_rep_dichotomy
    (c : CycleRep (smoothedPerm mazurLinkDiagram mazurTransferVertex)) :
    c = mazurTransferRep0 ∨ c = mazurTransferRep3 := by
  rcases mazurTransfer_rep_aux c.1 ((cycleMin_eq_self_iff_forall_range _ c.1).mp c.2) with h0 | h3
  · exact Or.inl (Subtype.ext h0)
  · exact Or.inr (Subtype.ext h3)

noncomputable def mazurTransferBasis (R : Type u) [CommRing R] (b₀ b₃ : Bool) :
    MultiCircleState R (CycleRep (smoothedPerm mazurLinkDiagram mazurTransferVertex)) :=
  fun σ => if (σ mazurTransferRep0 == b₀) && (σ mazurTransferRep3 == b₃) then 1 else 0

/-- Antisymmetric `2`-circle state `1₀ ⊗ X₃ - X₀ ⊗ 1₃` at `mazurTransferVertex` (`[3]`). -/
noncomputable def mazurTransferAntisymState (R : Type u) [CommRing R] :
    MultiCircleState R (CycleRep (smoothedPerm mazurLinkDiagram mazurTransferVertex)) :=
  mazurTransferBasis R false true - mazurTransferBasis R true false

/-- Explicit `1`-cochain `y₀` supported at `[3]` (`mazurTransferVertex`) witnessing `[X_0 ω₀] = [ω₁]`. -/
noncomputable def mazurDotTransfer1Cochain (R : Type u) [CommRing R] :
    DiagramDegObj R mazurLinkDiagram 1 :=
  diagramSingleVertexCochain R mazurLinkDiagram mazurTransferVertex (mazurTransferAntisymState R)

private theorem mazurTransfer_outgoing_merge_annihilates
    (R : Type u) [CommRing R] (h t : R)
    (i : Fin 7) (hi : i = 0 ∨ i = 2 ∨ i = 4 ∨ i = 5 ∨ i = 6)
    (π_w : Equiv.Perm (Fin 14))
    (hs : π_w = smoothedPerm mazurLinkDiagram mazurTransferVertex *
      Equiv.swap (mazurLinkDiagram.dartA i) (mazurLinkDiagram.dartB i)) :
    (permSwapValidSaddle (smoothedPerm mazurLinkDiagram mazurTransferVertex) π_w
      (mazurLinkDiagram.dartA i) (mazurLinkDiagram.dartB i)
      (mazurLinkDiagram.dart_ne i) hs).toPlanarSaddleEdge.eval h t
      (mazurTransferAntisymState R) = 0 := by
  let D := mazurLinkDiagram
  let π₀ := smoothedPerm D mazurTransferVertex
  have hA : cycleRepOf π₀ (D.dartA i) = mazurTransferRep0 := by
    rcases hi with rfl | rfl | rfl | rfl | rfl <;>
      exact cycleRepOf_eq_rep_of_any_iter _ _ mazurTransferRep0 (by decide)
  have hB : cycleRepOf π₀ (D.dartB i) = mazurTransferRep3 := by
    rcases hi with rfl | rfl | rfl | rfl | rfl <;>
      exact cycleRepOf_eq_rep_of_any_iter _ _ mazurTransferRep3 (by decide)
  have hne : cycleRepOf π₀ (D.dartA i) ≠ cycleRepOf π₀ (D.dartB i) := by
    rw [hA, hB]; exact mazurTransferRep_ne
  rw [(permSwapEdge_sameSaddle_merge π₀ π_w (D.dartA i) (D.dartB i) (D.dart_ne i) hs hne
        mazurTransferRep0 mazurTransferRep3 (cycleRepOf π_w (D.dartA i))
        (Or.inl ⟨hA.symm, hB.symm⟩) rfl).eval_eq h t]
  funext τ
  dsimp only [PlanarSaddleEdge.eval, multiCircleMerge_apply, boolSum,
    mazurTransferAntisymState, mazurTransferBasis, Pi.sub_apply, Pi.zero_apply]
  have hl0 : ∀ b₁ b₂ : Bool,
      liftMergeState (cycleFwd π₀ π_w) mazurTransferRep0 mazurTransferRep3 τ b₁ b₂
        mazurTransferRep0 = b₁ := fun _ _ => by simp [liftMergeState]
  have hl3 : ∀ b₁ b₂ : Bool,
      liftMergeState (cycleFwd π₀ π_w) mazurTransferRep0 mazurTransferRep3 τ b₁ b₂
        mazurTransferRep3 = b₂ := fun _ _ => by simp [liftMergeState, mazurTransferRep_ne.symm]
  simp only [hl0, hl3]
  cases τ (cycleRepOf π_w (D.dartA i)) <;> simp [frobeniusMulCoeff]

/-- **Exact `1`-Coboundary Dot-Transfer Identity**:
over *every* commutative ring `R` and *all* `(h, t) ∈ R × R`,
`d¹(mazurDotTransfer1Cochain R) = X_0(mazurSeifertCocycle0 R) - mazurSeifertCocycle1 R`. -/
theorem mazurDotTransfer1Cochain_d1_eq (R : Type u) [CommRing R] (h t : R) :
    let C := mazurLinkDiagram.toNatCochainComplex R h t
    C.d 1 (mazurDotTransfer1Cochain R) =
      @HSub.hSub (C.obj 2) (C.obj 2) (C.obj 2) (@instHSub (C.obj 2) (C.addGrp 2).toSub)
        ((diagramDartDotEndo R h t mazurLinkDiagram 0).f 2 (mazurSeifertCocycle0 R))
        (mazurSeifertCocycle1 R) := by
  let D := mazurLinkDiagram
  funext w
  change ((D.toNatCochainComplex R h t).d 1 (mazurDotTransfer1Cochain R) : DiagramDegObj R D 2) w =
    circleFrobeniusMul h t (cycleRepOf (smoothedPerm D w.1) 0) ⟨0, 1⟩ (mazurSeifertCocycle0 R w) -
      mazurSeifertCocycle1 R w
  by_cases hw : w.1 = mazurSeifertVertex
  · have hw_sub : w = mazurSeifertSubVertex := Subtype.ext hw
    subst hw_sub
    have hu1 : Function.update mazurSeifertVertex 1 false = mazurTransferVertex := by
      funext k; fin_cases k <;> rfl
    have hu3_ne : Function.update mazurSeifertVertex 3 false ≠ mazurTransferVertex := by
      intro heq
      have := congrFun heq 3
      simp [mazurTransferVertex] at this
    have hw1 : cubeWeight (Function.update mazurSeifertVertex 1 false) = 1 := by
      rw [hu1, cubeWeight_eq_sum7]; rfl
    have hw3 : cubeWeight (Function.update mazurSeifertVertex 3 false) = 1 := by
      rw [cubeWeight_eq_sum7]; rfl
    rw [diagramToNatComplex_d_apply]
    have hsub : ({1, 3} : Finset (Fin 7)) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hsub (fun i _ hni => by
      have hnt : ¬ mazurSeifertSubVertex.1 i = true := by
        fin_cases i <;> simp_all [mazurSeifertVertex]
      exact dite_eq_right hnt)]
    rw [Finset.sum_pair (by decide)]
    have ht1 : mazurSeifertSubVertex.1 1 = true := rfl
    have ht3 : mazurSeifertSubVertex.1 3 = true := rfl
    rw [dite_eq_left ht1, dite_eq_left ht3, dite_eq_left hw1, dite_eq_left hw3]
    have hy3 : mazurDotTransfer1Cochain R ⟨Function.update mazurSeifertVertex 3 false, hw3⟩ = 0 :=
      diagramSingleVertexCochain_at_ne R D mazurTransferVertex _ _ hu3_ne
    rw [hy3, map_zero, smul_zero, add_zero]
    have hy1 : mazurDotTransfer1Cochain R ⟨Function.update mazurSeifertVertex 1 false, hw1⟩ =
        castPermState (congrArg (smoothedPerm D) hu1.symm) (mazurTransferAntisymState R) := by
      dsimp [mazurDotTransfer1Cochain, diagramSingleVertexCochain]
      rw [dite_eq_left hu1]
    have hs1 : smoothedPerm D mazurSeifertVertex =
        smoothedPerm D mazurTransferVertex * Equiv.swap (D.dartA 1) (D.dartB 1) := by
      have hs := smoothedPerm_step D mazurSeifertVertex 1 rfl
      rwa [hu1] at hs
    rw [hy1,
      eval_permSwap_cast h t (congrArg (smoothedPerm D) hu1) (D.dartA 1) (D.dartB 1)
        (D.dart_ne 1) _ hs1,
      show koszulEdgeSign R (Function.update mazurSeifertVertex 1 false) 1 = 1 by
        rw [hu1]; exact koszulEdgeSign_eq_one_of_even R mazurTransferVertex 1 (by decide),
      one_smul,
      (permSwapEdge_sameSaddle_split (smoothedPerm D mazurTransferVertex)
        (smoothedPerm D mazurSeifertVertex)
        (D.dartA 1) (D.dartB 1) (D.dart_ne 1) hs1
        (cycleRepOf_eq_of_any_iter _ _ _ (by decide))
        mazurTransferRep3 mazurSeifertRep8 mazurSeifertRep3
        (cycleRepOf_eq_rep_of_any_iter _ _ mazurTransferRep3 (by decide)).symm
        (Or.inl ⟨(cycleRepOf_eq_rep_of_any_iter _ _ mazurSeifertRep8 (by decide)).symm,
                 (cycleRepOf_eq_rep_of_any_iter _ _ mazurSeifertRep3 (by decide)).symm⟩)).eval_eq h t]
    have hself0 : mazurSeifertCocycle0 R mazurSeifertSubVertex = mazurSeifertAntisymState R false :=
      diagramSingleVertexCochain_at_self R D mazurSeifertVertex (by decide) _
    have hself1 : mazurSeifertCocycle1 R mazurSeifertSubVertex = mazurSeifertAntisymState R true :=
      diagramSingleVertexCochain_at_self R D mazurSeifertVertex (by decide) _
    have hrep0 : cycleRepOf (smoothedPerm D mazurSeifertVertex) 0 = mazurSeifertRep0 :=
      cycleRepOf_eq_rep_of_any_iter _ _ mazurSeifertRep0 (by decide)
    funext σ
    change multiCircleSplit h t
        (cycleFwd (smoothedPerm D mazurTransferVertex) (smoothedPerm D mazurSeifertVertex))
        mazurTransferRep3 mazurSeifertRep8 mazurSeifertRep3 (mazurTransferAntisymState R) σ =
      circleFrobeniusMul h t (cycleRepOf (smoothedPerm D mazurSeifertVertex) 0) ⟨0, 1⟩
        (mazurSeifertCocycle0 R mazurSeifertSubVertex) σ -
      mazurSeifertCocycle1 R mazurSeifertSubVertex σ
    rw [hself0, hself1, hrep0, circleFrobeniusMul_apply]
    have hl0 : ∀ b_in : Bool,
        liftSplitState
          (cycleFwd (smoothedPerm D mazurTransferVertex) (smoothedPerm D mazurSeifertVertex))
          mazurTransferRep3 σ b_in mazurTransferRep0 = σ mazurSeifertRep0 := by
      intro b_in
      unfold liftSplitState
      rw [ite_eq_right mazurTransferRep_ne]
      have hfwd : cycleFwd (smoothedPerm D mazurTransferVertex)
          (smoothedPerm D mazurSeifertVertex) mazurTransferRep0 = mazurSeifertRep0 :=
        cycleRepOf_eq_rep_of_any_iter _ 0 mazurSeifertRep0 (by decide)
      rw [hfwd]
    have hl3 : ∀ b_in : Bool,
        liftSplitState
          (cycleFwd (smoothedPerm D mazurTransferVertex) (smoothedPerm D mazurSeifertVertex))
          mazurTransferRep3 σ b_in mazurTransferRep3 = b_in := by
      intro b_in; unfold liftSplitState; rw [ite_eq_left rfl]
    obtain ⟨hne03, hne08, _⟩ := seifertRep_ne
    dsimp only [multiCircleSplit_apply, boolSum, frobeniusActCoeff,
      mazurTransferAntisymState, mazurTransferBasis,
      mazurSeifertAntisymState, mazurSeifertBasis, Pi.sub_apply]
    simp only [hl0, hl3, Function.update_self,
      Function.update_of_ne hne03.symm, Function.update_of_ne hne08.symm]
    cases σ mazurSeifertRep0 <;> cases σ mazurSeifertRep3 <;>
      cases σ mazurSeifertRep8 <;> simp [frobeniusComulCoeff]
  · have hz0 : mazurSeifertCocycle0 R w = 0 :=
      diagramSingleVertexCochain_at_ne R D mazurSeifertVertex _ w hw
    have hz1 : mazurSeifertCocycle1 R w = 0 :=
      diagramSingleVertexCochain_at_ne R D mazurSeifertVertex _ w hw
    rw [hz0, hz1, map_zero, sub_self, diagramToNatComplex_d_apply]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hwi : w.1 i = true
    · rw [dite_eq_left hwi]
      by_cases hv : cubeWeight (Function.update w.1 i false) = 1
      · rw [dite_eq_left hv]
        by_cases heq : Function.update w.1 i false = mazurTransferVertex
        · have htf : mazurTransferVertex i = false := by
            rw [← heq, Function.update_self]
          have hi1_ne : i ≠ 1 := by
            rintro rfl
            apply hw
            funext k; fin_cases k
            · exact congrFun heq 0
            · exact hwi
            · exact congrFun heq 2
            · exact congrFun heq 3
            · exact congrFun heq 4
            · exact congrFun heq 5
            · exact congrFun heq 6
          have hi : i = 0 ∨ i = 2 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by
            fin_cases i
            · exact Or.inl rfl
            · exact absurd rfl hi1_ne
            · exact Or.inr (Or.inl rfl)
            · exact absurd htf (by decide)
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
          have hc : mazurDotTransfer1Cochain R ⟨Function.update w.1 i false, hv⟩ =
              castPermState (congrArg (smoothedPerm D) heq.symm) (mazurTransferAntisymState R) := by
            dsimp [mazurDotTransfer1Cochain, diagramSingleVertexCochain]
            rw [dite_eq_left heq]
          have hs₀ : smoothedPerm D w.1 =
              smoothedPerm D mazurTransferVertex * Equiv.swap (D.dartA i) (D.dartB i) := by
            have hs := smoothedPerm_step D w.1 i hwi
            rwa [heq] at hs
          rw [hc, eval_permSwap_cast h t (congrArg (smoothedPerm D) heq)
            (D.dartA i) (D.dartB i) (D.dart_ne i) _ hs₀,
            mazurTransfer_outgoing_merge_annihilates R h t i hi (smoothedPerm D w.1) hs₀,
            smul_zero]; rfl
        · have hc0 : mazurDotTransfer1Cochain R ⟨Function.update w.1 i false, hv⟩ = 0 :=
            diagramSingleVertexCochain_at_ne R D mazurTransferVertex _ _ heq
          rw [hc0, map_zero, smul_zero]; rfl
      · rw [dite_eq_right hv, map_zero, smul_zero]; rfl
    · rw [dite_eq_right hwi]; rfl

/-- Exact `natH 2` dot-transfer equations `[X_0 ω₀] = [ω₁]` and `[X_0 ω₁] = t • [ω₀] + h • [ω₁]`
over *every* commutative ring `R` and `(h, t) ∈ R × R`. -/
theorem mazur_natH2_dot0_on_seifertBasis (R : Type u) [CommRing R] (h t : R) :
    let C := mazurLinkDiagram.toNatCochainComplex R h t
    let c₀ : C.natH 2 :=
      Submodule.Quotient.mk (p := C.coboundarySubmodule 2)
        ⟨mazurSeifertCocycle0 R, mazurSeifertCocycle_mem_ker_d2 R h t false⟩
    let c₁ : C.natH 2 :=
      Submodule.Quotient.mk (p := C.coboundarySubmodule 2)
        ⟨mazurSeifertCocycle1 R, mazurSeifertCocycle_mem_ker_d2 R h t true⟩
    diagramDartDotNatHMap R h t mazurLinkDiagram 0 2 c₀ = c₁ ∧
    diagramDartDotNatHMap R h t mazurLinkDiagram 0 2 c₁ = t • c₀ + h • c₁ := by
  let C := mazurLinkDiagram.toNatCochainComplex R h t
  let z₀ : LinearMap.ker (C.d 2) :=
    ⟨mazurSeifertCocycle0 R, mazurSeifertCocycle_mem_ker_d2 R h t false⟩
  let z₁ : LinearMap.ker (C.d 2) :=
    ⟨mazurSeifertCocycle1 R, mazurSeifertCocycle_mem_ker_d2 R h t true⟩
  have h01 : diagramDartDotNatHMap R h t mazurLinkDiagram 0 2
      (Submodule.Quotient.mk (p := C.coboundarySubmodule 2) z₀) =
      Submodule.Quotient.mk (p := C.coboundarySubmodule 2) z₁ := by
    rw [diagramDartDotNatHMap_mk, Submodule.Quotient.eq]
    exact ⟨mazurDotTransfer1Cochain R, mazurDotTransfer1Cochain_d1_eq R h t⟩
  refine ⟨h01, ?_⟩
  rw [← h01, diagramDartDotNatHMap_sq]

/-- Exact `natH 2` negative-crossing CMW dot-flip `(X_0 + X_{12}) [ω_j] = h • [ω_j]`. -/
theorem mazur_natH2_negativeCrossing_dotFlip (R : Type u) [CommRing R] (h t : R) (b₈ : Bool) :
    let C := mazurLinkDiagram.toNatCochainComplex R h t
    let c : C.natH 2 :=
      Submodule.Quotient.mk (p := C.coboundarySubmodule 2)
        ⟨mazurSeifertCocycle R b₈, mazurSeifertCocycle_mem_ker_d2 R h t b₈⟩
    diagramDartDotNatHMap R h t mazurLinkDiagram 0 2 c +
      diagramDartDotNatHMap R h t mazurLinkDiagram 12 2 c = h • c := by
  dsimp only
  rw [diagramDartDotNatHMap_mk, diagramDartDotNatHMap_mk,
    ← Submodule.Quotient.mk_add, ← Submodule.Quotient.mk_smul]
  congr 1; apply Subtype.ext
  exact mazur_negativeCrossing_cochain_dotFlip R h t b₈ 12 (Or.inr (Or.inr rfl))

private theorem intertwines_trans_orientedZH {R : Type u} [CommRing R] (h t : R)
    {M : Type u} [AddCommGroup M] [Module R M]
    {n m : ℕ} (D : OrientedCheckerboardLinkDiagram n m)
    (e₀ : M ≃ₗ[R] (D.toZKhovanovComplex R h t).ZH 0)
    (d₀ : Fin m) (p : ℕ) (hp : (0 : ℤ) + (D.negCount : ℤ) = (p : ℤ)) (c : M) :
    (e₀.trans (orientedZHEquiv_natH R h t D 0 p hp))
        (e₀.symm (orientedDartDotZHMap R h t D d₀ 0 (e₀ c))) =
      diagramDartDotNatHMap R h t D.diagram d₀ p
        ((e₀.trans (orientedZHEquiv_natH R h t D 0 p hp)) c) := by
  dsimp only [LinearEquiv.trans_apply]
  rw [e₀.apply_symm_apply]
  exact LinearMap.congr_fun (orientedDartDotZHMap_intertwines_natH R h t D d₀ 0 p hp) (e₀ c)

/-- Direct intertwining of `mazurWritheZeroEquivNatH2` with `dartDotWritheZeroMap`. -/
theorem mazurWritheZeroEquivNatH2_intertwines_dot
    (R : Type u) [CommRing R] (h t : R) (f : ℤ) (d₀ : Fin 14)
    (c : (geometricMazurWindingThree12Diagram f).writheZeroCohomology R h t) :
    mazurWritheZeroEquivNatH2 R h t f
        ((geometricMazurWindingThree12Diagram f).dartDotWritheZeroMap R h t d₀ c) =
      diagramDartDotNatHMap R h t mazurLinkDiagram d₀ 2
        (mazurWritheZeroEquivNatH2 R h t f c) := by
  unfold mazurWritheZeroEquivNatH2 GeometricDottedKirby12Diagram.dartDotWritheZeroMap
  dsimp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  exact intertwines_trans_orientedZH h t mazurStrandOrientation.toOrientedDiagram
    ((geometricMazurWindingThree12Diagram f).writheZeroCohomologyEquiv R h t) d₀ 2 _ c

attribute [irreducible] GeometricDottedKirby12Diagram.dartDotWritheZeroMap

theorem mazur_oneHandleBaseDotMap_eq_dot12 (R : Type u) [CommRing R] (h t : R) (f : ℤ) :
    (geometricMazurWindingThree12Diagram f).oneHandleBaseDotMap R h t (0 : Fin 1) =
      (geometricMazurWindingThree12Diagram f).dartDotWritheZeroMap R h t (12 : Fin 14) := by
  unfold GeometricDottedKirby12Diagram.oneHandleBaseDotMap
  have hb : ((geometricMazurWindingThree12Diagram f).dottedBaseHalfEdge (0 : Fin 1)).1 =
      (12 : Fin 14) := rfl
  rw [hb]

/-- **Complete `(2 × 2)` `1`-Handle Dot-Operator Formulas on `ZH 0(geometricMazurWindingThree12Diagram f)`**:
over *every* commutative ring `R`, *all* `(h, t) ∈ R × R`, and *all* `f : ℤ`:
1. `(X_0 + X_{12}) [ω₀] = h • [ω₀]` and `(X_0 + X_{12}) [ω₁] = h • [ω₁]` (negative-crossing CMW flip),
2. `X_0 [ω₀] = [ω₁]` and `X_0 [ω₁] = t • [ω₀] + h • [ω₁]`,
3. `X_{12} [ω₀] = h • [ω₀] - [ω₁]` and `X_{12} [ω₁] = -(t • [ω₀])` for `oneHandleBaseDotMap` (`d = 12`). -/
theorem mazur_ZHZero_dotAction_on_seifertBasis (R : Type u) [CommRing R] (h t : R) (f : ℤ) :
    let w₀ := mazurZHZeroClass0 R h t f
    let w₁ := mazurZHZeroClass1 R h t f
    let X₀ := (geometricMazurWindingThree12Diagram f).dartDotWritheZeroMap R h t (0 : Fin 14)
    let X₁₂ := (geometricMazurWindingThree12Diagram f).oneHandleBaseDotMap R h t (0 : Fin 1)
    X₀ w₀ + X₁₂ w₀ = h • w₀ ∧
    X₀ w₁ + X₁₂ w₁ = h • w₁ ∧
    X₀ w₀ = w₁ ∧
    X₀ w₁ = t • w₀ + h • w₁ ∧
    X₁₂ w₀ = h • w₀ - w₁ ∧
    X₁₂ w₁ = -(t • w₀) := by
  let K := geometricMazurWindingThree12Diagram f
  let e := mazurWritheZeroEquivNatH2 R h t f
  let C := mazurLinkDiagram.toNatCochainComplex R h t
  let B := C.coboundarySubmodule 2
  let z₀ : LinearMap.ker (C.d 2) :=
    ⟨mazurSeifertCocycle0 R, mazurSeifertCocycle_mem_ker_d2 R h t false⟩
  let z₁ : LinearMap.ker (C.d 2) :=
    ⟨mazurSeifertCocycle1 R, mazurSeifertCocycle_mem_ker_d2 R h t true⟩
  have hsec0 : mazurNatH2SplitSec R h t ![1, 0] = Submodule.Quotient.mk (p := B) z₀ := by
    dsimp only [mazurNatH2SplitSec, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    rw [one_smul, zero_smul, add_zero]
  have hsec1 : mazurNatH2SplitSec R h t ![0, 1] = Submodule.Quotient.mk (p := B) z₁ := by
    dsimp only [mazurNatH2SplitSec, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    rw [zero_smul, one_smul, zero_add]
  have he0 : e (mazurZHZeroClass0 R h t f) = Submodule.Quotient.mk (p := B) z₀ := by
    unfold mazurZHZeroClass0 mazurZHZeroSplitSec
    dsimp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    exact (e.apply_symm_apply (mazurNatH2SplitSec R h t ![1, 0])).trans hsec0
  have he1 : e (mazurZHZeroClass1 R h t f) = Submodule.Quotient.mk (p := B) z₁ := by
    unfold mazurZHZeroClass1 mazurZHZeroSplitSec
    dsimp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    exact (e.apply_symm_apply (mazurNatH2SplitSec R h t ![0, 1])).trans hsec1
  have hint0 : ∀ c, e (K.dartDotWritheZeroMap R h t (0 : Fin 14) c) =
      diagramDartDotNatHMap R h t mazurLinkDiagram 0 2 (e c) :=
    mazurWritheZeroEquivNatH2_intertwines_dot R h t f 0
  have hint12 : ∀ c, e (K.oneHandleBaseDotMap R h t (0 : Fin 1) c) =
      diagramDartDotNatHMap R h t mazurLinkDiagram 12 2 (e c) := by
    intro c
    rw [mazur_oneHandleBaseDotMap_eq_dot12]
    exact mazurWritheZeroEquivNatH2_intertwines_dot R h t f 12 c
  obtain ⟨hnat0, hnat1⟩ := mazur_natH2_dot0_on_seifertBasis R h t
  have hx0_w0 : K.dartDotWritheZeroMap R h t (0 : Fin 14) (mazurZHZeroClass0 R h t f) =
      mazurZHZeroClass1 R h t f := by
    apply e.injective
    rw [hint0, he0, he1]; exact hnat0
  have hx0_w1 : K.dartDotWritheZeroMap R h t (0 : Fin 14) (mazurZHZeroClass1 R h t f) =
      t • mazurZHZeroClass0 R h t f + h • mazurZHZeroClass1 R h t f := by
    apply e.injective
    rw [hint0, he1, map_add, map_smul, map_smul, he0, he1]; exact hnat1
  have hflip0 : K.dartDotWritheZeroMap R h t (0 : Fin 14) (mazurZHZeroClass0 R h t f) +
      K.oneHandleBaseDotMap R h t (0 : Fin 1) (mazurZHZeroClass0 R h t f) =
      h • mazurZHZeroClass0 R h t f := by
    apply e.injective
    rw [map_add, map_smul, hint0, hint12, he0]
    exact mazur_natH2_negativeCrossing_dotFlip R h t false
  have hflip1 : K.dartDotWritheZeroMap R h t (0 : Fin 14) (mazurZHZeroClass1 R h t f) +
      K.oneHandleBaseDotMap R h t (0 : Fin 1) (mazurZHZeroClass1 R h t f) =
      h • mazurZHZeroClass1 R h t f := by
    apply e.injective
    rw [map_add, map_smul, hint0, hint12, he1]
    exact mazur_natH2_negativeCrossing_dotFlip R h t true
  have hx12_w0 : K.oneHandleBaseDotMap R h t (0 : Fin 1) (mazurZHZeroClass0 R h t f) =
      h • mazurZHZeroClass0 R h t f - mazurZHZeroClass1 R h t f := by
    rw [hx0_w0] at hflip0
    exact eq_sub_of_add_eq' hflip0
  have hx12_w1 : K.oneHandleBaseDotMap R h t (0 : Fin 1) (mazurZHZeroClass1 R h t f) =
      -(t • mazurZHZeroClass0 R h t f) := by
    rw [hx0_w1] at hflip1
    have hsub := eq_sub_of_add_eq' hflip1
    rw [hsub]; abel
  exact ⟨hflip0, hflip1, hx0_w0, hx0_w1, hx12_w0, hx12_w1⟩

/-- **Bar-Natan `(h, 0)` Negative-Crossing `1`-Handle Dot-Pair Collapse**:
whenever `IsUnit h`, both universal Seifert classes `mazurZHZeroClass0` and `mazurZHZeroClass1`
lie in `im(X_0) ⊔ im(X_{12})` inside `(geometricMazurWindingThree12Diagram f).writheZeroCohomology R h 0`. -/
theorem mazur_barNatan_dotPair_kills_seifertClasses
    (R : Type u) [CommRing R] (h : R) (hh : IsUnit h) (f : ℤ) :
    let S := LinearMap.range
        ((geometricMazurWindingThree12Diagram f).dartDotWritheZeroMap R h 0 (0 : Fin 14)) ⊔
      LinearMap.range
        ((geometricMazurWindingThree12Diagram f).oneHandleBaseDotMap R h 0 (0 : Fin 1))
    mazurZHZeroClass0 R h 0 f ∈ S ∧ mazurZHZeroClass1 R h 0 f ∈ S := by
  obtain ⟨u, rfl⟩ := hh
  obtain ⟨hflip0, hflip1, _, _, _, _⟩ := mazur_ZHZero_dotAction_on_seifertBasis R (u : R) 0 f
  refine ⟨?_, ?_⟩
  · have hmul := congrArg (fun x => (↑u⁻¹ : R) • x) hflip0
    rw [smul_add, smul_smul, Units.inv_mul, one_smul, ← map_smul, ← map_smul] at hmul
    rw [← hmul]
    exact Submodule.add_mem _
      (Submodule.mem_sup_left ⟨_, rfl⟩)
      (Submodule.mem_sup_right ⟨_, rfl⟩)
  · have hmul := congrArg (fun x => (↑u⁻¹ : R) • x) hflip1
    rw [smul_add, smul_smul, Units.inv_mul, one_smul, ← map_smul, ← map_smul] at hmul
    rw [← hmul]
    exact Submodule.add_mem _
      (Submodule.mem_sup_left ⟨_, rfl⟩)
      (Submodule.mem_sup_right ⟨_, rfl⟩)

end TruthMines.SmoothPoincare4D
