/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Truth Mines autonomous research fleet
-/
import TruthMines.SmoothPoincare4D.DisjointUnionKunnethCohomology

/-!
# Pillar XXIII-A — All-Degree Writhe-Normalized `ℤ`-Graded Disjoint-Union Künneth Product

Lifts `disjointUnionNatCohomologyKunneth` across `OrientedCheckerboardLinkDiagram.disjointUnion`
using writhe/negative-crossing additivity `negCount (D₁ ⊔ D₂) = negCount D₁ + negCount D₂`:

1. Establishes the all-degree `R`-linear shift cohomology identification
   `shiftZ_ZHEquiv_natH : (C.shiftZ nNeg).ZH i ≃ₗ[R] C.natH p` whenever `i + (nNeg : ℤ) = (p : ℤ)`,
   together with `Subsingleton ((C.shiftZ nNeg).ZH i)` for `i + (nNeg : ℤ) < 0`.
2. Constructs the universal all-degree writhe-normalized `ℤ`-graded Khovanov Künneth product
   `zGradedDisjointUnionKunneth : ZH^i(D₁) ⊗_R ZH^j(D₂) →ₗ[R] ZH^{i+j}(D₁ ⊔ D₂)` for all
   `(i, j) ∈ ℤ × ℤ` over *every* commutative ring `R` and arbitrary `(h, t) ∈ R × R`.
3. Proves compatibility with Pillar XXI's `disjointUnionHZeroKunneth` at `(0, 0)`, yielding bottom
   writhe-shifted `ℤ`-degree Künneth injectivity `zGradedDisjointUnionKunneth_bottom_injective`
   and `finrank` supermultiplicativity `zGradedDisjointUnion_bottom_finrank_mul_le` over every field `k`.
-/

set_option linter.style.longLine false
set_option autoImplicit false

namespace TruthMines.SmoothPoincare4D

universe u

section AllDegreeZGradedKunneth

/-- Below the bottom degree `-nNeg`, `(C.shiftZ nNeg).ZH i` is `Subsingleton`. -/
theorem shiftZ_ZH_subsingleton_of_lt {R : Type u} [CommRing R]
    (C : NatCochainComplex R) (nNeg : ℕ) {i : ℤ} (hlt : i + (nNeg : ℤ) < 0) :
    Subsingleton ((C.shiftZ nNeg).ZH i) :=
  ⟨fun a b =>
    (shiftZ_ZH_eq_zero_of_lt C nNeg hlt a).trans (shiftZ_ZH_eq_zero_of_lt C nNeg hlt b).symm⟩

private noncomputable def shiftZSuccEquivNatHAux {R : Type u} [CommRing R]
    (C : NatCochainComplex R) (nNeg : ℕ) (i : ℤ) (k : ℕ)
    (hi : 0 ≤ i + (nNeg : ℤ))
    (him1 : 0 ≤ (i - 1) + (nNeg : ℤ))
    (hip1 : 0 ≤ (i + 1) + (nNeg : ℤ))
    (hkm1 : ((i - 1) + (nNeg : ℤ)).toNat = k)
    (hk0 : (i + (nNeg : ℤ)).toNat = k + 1)
    (hk1 : ((i + 1) + (nNeg : ℤ)).toNat = k + 2) :
    (C.shiftZ nNeg).ZH i ≃ₗ[R] C.natH (k + 1) := by
  let castM1 := castComplexObj C hkm1
  let cast0 := castComplexObj C hk0
  let cast1 := castComplexObj C hk1
  have hd0_comm :
      ∀ x : (C.shiftZ nNeg).obj i,
        cast1 (((C.shiftZ nNeg).d i (i + 1)) x ⟨hip1⟩) = C.d (k + 1) (cast0 (x ⟨hi⟩)) := by
    intro x
    change cast1 (shiftZDiff C nNeg i (i + 1) x ⟨hip1⟩) = C.d (k + 1) (cast0 (x ⟨hi⟩))
    rw [shiftZDiff_apply]
    have hcond : 0 ≤ i + (nNeg : ℤ) ∧ i + 1 = i + 1 := ⟨hi, rfl⟩
    rw [dite_eq_left_of_eq_true (eq_true hcond)]
    dsimp only [cast0, cast1]
    have hgen :
        ∀ (a b : ℕ) (ha : a = k + 1) (hb : b = k + 2) (hab : a + 1 = b) (u : C.obj a),
          castComplexObj C hb (castComplexObj C hab (C.d a u)) =
            C.d (k + 1) (castComplexObj C ha u) := by
      rintro _ _ rfl rfl _ u; rfl
    exact hgen (i + (nNeg : ℤ)).toNat ((i + 1) + (nNeg : ℤ)).toNat hk0 hk1 (by omega) (x ⟨hi⟩)
  have hdm1_comm :
      ∀ u : (C.shiftZ nNeg).obj (i - 1),
        cast0 (((C.shiftZ nNeg).d (i - 1) i) u ⟨hi⟩) = C.d k (castM1 (u ⟨him1⟩)) := by
    intro u
    change cast0 (shiftZDiff C nNeg (i - 1) i u ⟨hi⟩) = C.d k (castM1 (u ⟨him1⟩))
    rw [shiftZDiff_apply]
    have hcond : 0 ≤ (i - 1) + (nNeg : ℤ) ∧ i = (i - 1) + 1 := ⟨him1, by omega⟩
    rw [dite_eq_left_of_eq_true (eq_true hcond)]
    dsimp only [castM1, cast0]
    have hgen :
        ∀ (a b : ℕ) (ha : a = k) (hb : b = k + 1) (hab : a + 1 = b) (v : C.obj a),
          castComplexObj C hb (castComplexObj C hab (C.d a v)) =
            C.d k (castComplexObj C ha v) := by
      rintro _ _ rfl rfl _ v; rfl
    exact hgen ((i - 1) + (nNeg : ℤ)).toNat (i + (nNeg : ℤ)).toNat hkm1 hk0 (by omega) (u ⟨him1⟩)
  let kerFwd : LinearMap.ker ((C.shiftZ nNeg).d i (i + 1)) →ₗ[R] LinearMap.ker (C.d (k + 1)) :=
    { toFun := fun z => ⟨cast0 (z.1 ⟨hi⟩), by
        rw [LinearMap.mem_ker]
        have hker := congrFun (LinearMap.mem_ker.mp z.2) ⟨hip1⟩
        rw [← hd0_comm z.1, hker]
        exact map_zero cast1⟩
      map_add' := fun x y => Subtype.ext (map_add cast0 _ _)
      map_smul' := fun r x => Subtype.ext (map_smul cast0 r _) }
  let kerBwd : LinearMap.ker (C.d (k + 1)) →ₗ[R] LinearMap.ker ((C.shiftZ nNeg).d i (i + 1)) :=
    { toFun := fun w => ⟨fun _ => cast0.symm w.1, by
        rw [LinearMap.mem_ker]
        funext ⟨_⟩
        apply cast1.injective
        rw [hd0_comm (fun _ => cast0.symm w.1), LinearEquiv.apply_symm_apply,
          LinearMap.mem_ker.mp w.2]
        exact (map_zero cast1).symm⟩
      map_add' := fun x y => Subtype.ext (by funext _; exact map_add cast0.symm _ _)
      map_smul' := fun r x => Subtype.ext (by funext _; exact map_smul cast0.symm r _) }
  let kerEquiv :
      LinearMap.ker ((C.shiftZ nNeg).d i (i + 1)) ≃ₗ[R] LinearMap.ker (C.d (k + 1)) :=
    LinearEquiv.ofLinearMap kerFwd kerBwd
      (LinearMap.ext fun w => Subtype.ext (LinearEquiv.apply_symm_apply cast0 w.1))
      (LinearMap.ext fun z =>
        Subtype.ext (by funext ⟨_⟩; exact LinearEquiv.symm_apply_apply cast0 (z.1 ⟨hi⟩)))
  let B_Z := (LinearMap.range ((C.shiftZ nNeg).d (i - 1) i)).comap
    (LinearMap.ker ((C.shiftZ nNeg).d i (i + 1))).subtype
  have hB : B_Z.map (kerEquiv : _ →ₗ[R] _) = C.coboundarySubmodule (k + 1) := by
    ext w
    simp only [Submodule.mem_map]
    constructor
    · rintro ⟨z, ⟨u, hu⟩, rfl⟩
      refine ⟨castM1 (u ⟨him1⟩), ?_⟩
      change C.d k (castM1 (u ⟨him1⟩)) = cast0 (z.1 ⟨hi⟩)
      rw [← hdm1_comm u, congrFun hu ⟨hi⟩]
      rfl
    · rintro ⟨v, hv⟩
      refine ⟨kerEquiv.symm w, ⟨fun _ => castM1.symm v, ?_⟩, kerEquiv.apply_symm_apply w⟩
      funext ⟨_⟩
      apply cast0.injective
      rw [hdm1_comm (fun _ => castM1.symm v), LinearEquiv.apply_symm_apply]
      change C.d k v = cast0 (cast0.symm w.1)
      rw [LinearEquiv.apply_symm_apply]
      exact hv
  exact Submodule.Quotient.equiv B_Z (C.coboundarySubmodule (k + 1)) kerEquiv hB

/-- **All-Degree Writhe-Shifted Cohomology Identification**:
for every `i : ℤ` and `p : ℕ` with `i + (nNeg : ℤ) = (p : ℤ)`, `(C.shiftZ nNeg).ZH i` is canonically
`R`-linearly isomorphic to `C.natH p`. -/
noncomputable def shiftZ_ZHEquiv_natH {R : Type u} [CommRing R]
    (C : NatCochainComplex R) (nNeg : ℕ) (i : ℤ) :
    ∀ (p : ℕ), i + (nNeg : ℤ) = (p : ℤ) → ((C.shiftZ nNeg).ZH i ≃ₗ[R] C.natH p)
  | 0, hip =>
      have hi_eq : i = -(nNeg : ℤ) := by omega
      hi_eq ▸ (shiftZ_ZH_bottom_equiv_HZero C nNeg).trans C.natHZeroEquiv.symm
  | k + 1, hip =>
      shiftZSuccEquivNatHAux C nNeg i k
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

/-- Canonical `R`-linear identification `ZH^i(D) ≃ₗ[R] H^p(D.diagram)` for any oriented diagram `D`
whenever `i + n₋(D) = p` (typed directly on `(D.toZKhovanovComplex R h t).ZH i`). -/
noncomputable def orientedZHEquiv_natH (R : Type u) [CommRing R] (h t : R)
    {n m : ℕ} (D : OrientedCheckerboardLinkDiagram n m) (i : ℤ) (p : ℕ)
    (hip : i + (D.negCount : ℤ) = (p : ℤ)) :
    (D.toZKhovanovComplex R h t).ZH i ≃ₗ[R] (D.diagram.toNatCochainComplex R h t).natH p :=
  shiftZ_ZHEquiv_natH (D.diagram.toNatCochainComplex R h t) D.negCount i p hip

/-- **All-Degree Writhe-Normalized `ℤ`-Graded Khovanov Disjoint-Union Künneth Product**:
for arbitrary oriented checkerboard link diagrams `D₁, D₂` and all integer degrees `(i, j) ∈ ℤ × ℤ`,
induces a canonical `R`-linear product
`ZH^i(D₁; R, h, t) ⊗_R ZH^j(D₂; R, h, t) →ₗ[R] ZH^{i+j}(D₁ ⊔ D₂; R, h, t)`
over *every* commutative ring `R` and arbitrary `(h, t) ∈ R × R`. -/
noncomputable def zGradedDisjointUnionKunneth (R : Type u) [CommRing R] (h t : R)
    {n₁ m₁ n₂ m₂ : ℕ}
    (D₁ : OrientedCheckerboardLinkDiagram n₁ m₁)
    (D₂ : OrientedCheckerboardLinkDiagram n₂ m₂) (i j : ℤ) :
    TensorProduct R
      ((D₁.toZKhovanovComplex R h t).ZH i)
      ((D₂.toZKhovanovComplex R h t).ZH j) →ₗ[R]
        (((D₁.disjointUnion D₂).toZKhovanovComplex R h t).ZH (i + j)) :=
  if hi : 0 ≤ i + (D₁.negCount : ℤ) then
    if hj : 0 ≤ j + (D₂.negCount : ℤ) then
      let p := (i + (D₁.negCount : ℤ)).toNat
      let q := (j + (D₂.negCount : ℤ)).toNat
      have hip : i + (D₁.negCount : ℤ) = (p : ℤ) := (Int.toNat_of_nonneg hi).symm
      have hjq : j + (D₂.negCount : ℤ) = (q : ℤ) := (Int.toNat_of_nonneg hj).symm
      have hij : (i + j) + ((D₁.disjointUnion D₂).negCount : ℤ) = ((p + q : ℕ) : ℤ) := by
        rw [(OrientedCheckerboardLinkDiagram.disjointUnion_counts_and_writhe D₁ D₂).2.1]
        push_cast; omega
      let e₁ := orientedZHEquiv_natH R h t D₁ i p hip
      let e₂ := orientedZHEquiv_natH R h t D₂ j q hjq
      let e₁₂ := orientedZHEquiv_natH R h t (D₁.disjointUnion D₂) (i + j) (p + q) hij
      e₁₂.symm.toLinearMap.comp
        ((disjointUnionNatCohomologyKunneth R h t D₁.diagram D₂.diagram p q).comp
          (TensorProduct.congr e₁ e₂).toLinearMap)
    else 0
  else 0

/-- Below the left bottom writhe-shifted degree `-D₁.negCount`, `zGradedDisjointUnionKunneth` vanishes. -/
theorem zGradedDisjointUnionKunneth_eq_zero_of_left_lt (R : Type u) [CommRing R] (h t : R)
    {n₁ m₁ n₂ m₂ : ℕ}
    (D₁ : OrientedCheckerboardLinkDiagram n₁ m₁)
    (D₂ : OrientedCheckerboardLinkDiagram n₂ m₂) {i : ℤ} (j : ℤ)
    (hi : i + (D₁.negCount : ℤ) < 0) :
    zGradedDisjointUnionKunneth R h t D₁ D₂ i j = 0 := by
  have hnot : ¬ (0 ≤ i + (D₁.negCount : ℤ)) := by omega
  unfold zGradedDisjointUnionKunneth
  simp [hnot]

/-- Below the right bottom writhe-shifted degree `-D₂.negCount`, `zGradedDisjointUnionKunneth` vanishes. -/
theorem zGradedDisjointUnionKunneth_eq_zero_of_right_lt (R : Type u) [CommRing R] (h t : R)
    {n₁ m₁ n₂ m₂ : ℕ}
    (D₁ : OrientedCheckerboardLinkDiagram n₁ m₁)
    (D₂ : OrientedCheckerboardLinkDiagram n₂ m₂) (i : ℤ) {j : ℤ}
    (hj : j + (D₂.negCount : ℤ) < 0) :
    zGradedDisjointUnionKunneth R h t D₁ D₂ i j = 0 := by
  have hnot : ¬ (0 ≤ j + (D₂.negCount : ℤ)) := by omega
  unfold zGradedDisjointUnionKunneth
  by_cases hi : 0 ≤ i + (D₁.negCount : ℤ) <;> simp [hi, hnot]

/-- Compatibility of `zGradedDisjointUnionKunneth` with `disjointUnionNatCohomologyKunneth`
across all active non-negative shifted degrees `i + n₋(D₁) = p`, `j + n₋(D₂) = q`. -/
theorem zGradedDisjointUnionKunneth_intertwines_natH (R : Type u) [CommRing R] (h t : R)
    {n₁ m₁ n₂ m₂ : ℕ}
    (D₁ : OrientedCheckerboardLinkDiagram n₁ m₁)
    (D₂ : OrientedCheckerboardLinkDiagram n₂ m₂)
    (i j : ℤ) (p q : ℕ)
    (hip : i + (D₁.negCount : ℤ) = (p : ℤ))
    (hjq : j + (D₂.negCount : ℤ) = (q : ℤ)) :
    let hij : (i + j) + ((D₁.disjointUnion D₂).negCount : ℤ) = ((p + q : ℕ) : ℤ) := by
      rw [(OrientedCheckerboardLinkDiagram.disjointUnion_counts_and_writhe D₁ D₂).2.1]
      push_cast; omega
    (orientedZHEquiv_natH R h t (D₁.disjointUnion D₂) (i + j) (p + q) hij).toLinearMap.comp
        (zGradedDisjointUnionKunneth R h t D₁ D₂ i j) =
      (disjointUnionNatCohomologyKunneth R h t D₁.diagram D₂.diagram p q).comp
        (TensorProduct.congr
          (orientedZHEquiv_natH R h t D₁ i p hip)
          (orientedZHEquiv_natH R h t D₂ j q hjq)).toLinearMap := by
  have hi : 0 ≤ i + (D₁.negCount : ℤ) := by omega
  have hj : 0 ≤ j + (D₂.negCount : ℤ) := by omega
  have hp : p = (i + (D₁.negCount : ℤ)).toNat := by omega
  have hq : q = (j + (D₂.negCount : ℤ)).toNat := by omega
  unfold zGradedDisjointUnionKunneth
  rw [dite_eq_left_of_eq_true (eq_true hi), dite_eq_left_of_eq_true (eq_true hj)]
  subst hp; subst hq
  apply LinearMap.ext; intro z
  dsimp only
  exact (orientedZHEquiv_natH R h t (D₁.disjointUnion D₂) (i + j) _ _).apply_symm_apply _

/-- Degree-`(0, 0)` intertwining between `disjointUnionNatCohomologyKunneth` and Pillar XXI's
`disjointUnionHZeroKunneth` via `NatCochainComplex.natHZeroEquiv`. -/
theorem disjointUnionNatCohomologyKunneth_zero_zero_intertwines
    (R : Type u) [CommRing R] (h t : R)
    {n₁ m₁ n₂ m₂ : ℕ}
    (D₁ : CheckerboardLinkDiagram n₁ m₁) (D₂ : CheckerboardLinkDiagram n₂ m₂) :
    ((D₁.disjointUnion D₂).toNatCochainComplex R h t).natHZeroEquiv.toLinearMap.comp
        (disjointUnionNatCohomologyKunneth R h t D₁ D₂ 0 0) =
      (disjointUnionHZeroKunneth R h t D₁ D₂).comp
        (TensorProduct.congr
          (D₁.toNatCochainComplex R h t).natHZeroEquiv
          (D₂.toNatCochainComplex R h t).natHZeroEquiv).toLinearMap := by
  apply TensorProduct.ext'
  intro c₁ c₂
  refine Submodule.Quotient.induction_on _ c₁ fun z₁ => ?_
  refine Submodule.Quotient.induction_on _ c₂ fun z₂ => ?_
  apply Subtype.ext
  change disjointUnionCochainBilin R h t D₁ D₂ 0 0 z₁.1 z₂.1 =
    disjointUnionZeroBilin R h t D₁ D₂ z₁.1 z₂.1
  rw [disjointUnionCochainBilin_zero_zero_eq]

/-- **Bottom Writhe-Shifted `ℤ`-Degree Disjoint-Union Künneth Injectivity Over Any Field `k`**:
at `i = -n₋(D₁)` and `j = -n₋(D₂)`, `zGradedDisjointUnionKunneth k h t D₁ D₂` is injective. -/
theorem zGradedDisjointUnionKunneth_bottom_injective
    (k : Type u) [Field k] (h t : k)
    {n₁ m₁ n₂ m₂ : ℕ}
    (D₁ : OrientedCheckerboardLinkDiagram n₁ m₁)
    (D₂ : OrientedCheckerboardLinkDiagram n₂ m₂) :
    Function.Injective
      (zGradedDisjointUnionKunneth k h t D₁ D₂ (-(D₁.negCount : ℤ)) (-(D₂.negCount : ℤ))) := by
  have hip : (-(D₁.negCount : ℤ)) + (D₁.negCount : ℤ) = ((0 : ℕ) : ℤ) := by omega
  have hjq : (-(D₂.negCount : ℤ)) + (D₂.negCount : ℤ) = ((0 : ℕ) : ℤ) := by omega
  have hint := zGradedDisjointUnionKunneth_intertwines_natH k h t D₁ D₂
    (-(D₁.negCount : ℤ)) (-(D₂.negCount : ℤ)) 0 0 hip hjq
  have h00 := disjointUnionNatCohomologyKunneth_zero_zero_intertwines k h t D₁.diagram D₂.diagram
  have hinj_nat00 :
      Function.Injective (disjointUnionNatCohomologyKunneth k h t D₁.diagram D₂.diagram 0 0) := by
    have hcomp_inj :
        Function.Injective
          (((D₁.diagram.disjointUnion D₂.diagram).toNatCochainComplex k h t).natHZeroEquiv.toLinearMap.comp
            (disjointUnionNatCohomologyKunneth k h t D₁.diagram D₂.diagram 0 0)) := by
      rw [h00]
      exact (disjointUnionHZeroKunneth_injective k h t D₁.diagram D₂.diagram).comp
        (TensorProduct.congr _ _).injective
    exact Function.Injective.of_comp hcomp_inj
  have hcompZ_inj :
      Function.Injective
        ((orientedZHEquiv_natH k h t (D₁.disjointUnion D₂)
          (-(D₁.negCount : ℤ) + -(D₂.negCount : ℤ)) (0 + 0)
          (by rw [(OrientedCheckerboardLinkDiagram.disjointUnion_counts_and_writhe D₁ D₂).2.1]; push_cast; omega)).toLinearMap.comp
          (zGradedDisjointUnionKunneth k h t D₁ D₂ (-(D₁.negCount : ℤ)) (-(D₂.negCount : ℤ)))) := by
    rw [hint]
    exact hinj_nat00.comp (TensorProduct.congr _ _).injective
  exact Function.Injective.of_comp hcompZ_inj

/-- **Bottom Writhe-Shifted `ℤ`-Degree `finrank` Supermultiplicativity Under Disjoint Union**:
`finrank_k ZH(-n₋(D₁))(D₁) * finrank_k ZH(-n₋(D₂))(D₂) ≤ finrank_k ZH(-n₋(D₁ ⊔ D₂))(D₁ ⊔ D₂)`. -/
theorem zGradedDisjointUnion_bottom_finrank_mul_le
    (k : Type u) [Field k] (h t : k)
    {n₁ m₁ n₂ m₂ : ℕ}
    (D₁ : OrientedCheckerboardLinkDiagram n₁ m₁)
    (D₂ : OrientedCheckerboardLinkDiagram n₂ m₂) :
    Module.finrank k ((D₁.toZKhovanovComplex k h t).ZH (-(D₁.negCount : ℤ))) *
      Module.finrank k ((D₂.toZKhovanovComplex k h t).ZH (-(D₂.negCount : ℤ))) ≤
      Module.finrank k
        (((D₁.disjointUnion D₂).toZKhovanovComplex k h t).ZH
          (-((D₁.disjointUnion D₂).negCount : ℤ))) := by
  have hneg :
      (-((D₁.disjointUnion D₂).negCount : ℤ)) = (-(D₁.negCount : ℤ)) + (-(D₂.negCount : ℤ)) := by
    rw [(OrientedCheckerboardLinkDiagram.disjointUnion_counts_and_writhe D₁ D₂).2.1]
    push_cast; omega
  rw [hneg]
  have e₁₂ := shiftZ_ZH_bottom_equiv_HZero
    ((D₁.disjointUnion D₂).diagram.toNatCochainComplex k h t)
    (D₁.disjointUnion D₂).negCount
  have hfd_H0 : FiniteDimensional k
      (((D₁.disjointUnion D₂).diagram.toNatCochainComplex k h t).HZero) :=
    diagramHZero_finiteDimensional k h t (D₁.disjointUnion D₂).diagram
  have hfd_Z : FiniteDimensional k
      (((D₁.disjointUnion D₂).toZKhovanovComplex k h t).ZH
        ((-(D₁.negCount : ℤ)) + (-(D₂.negCount : ℤ)))) := by
    rw [← hneg]
    exact Module.Finite.equiv e₁₂.symm
  rw [← Module.finrank_tensorProduct (R := k) (S := k)]
  exact LinearMap.finrank_le_finrank_of_injective
    (zGradedDisjointUnionKunneth_bottom_injective k h t D₁ D₂)

end AllDegreeZGradedKunneth

end TruthMines.SmoothPoincare4D
