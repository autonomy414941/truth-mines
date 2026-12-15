/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Truth Mines autonomous research fleet
-/
import TruthMines.SmoothPoincare4D.GeometricBeltDiscriminantAndSurvival
import TruthMines.SmoothPoincare4D.DottedOneHandleWordAndCellularBoundary

/-!
# Pillar XXV-C — Manolescu–Neithalath `ψ[0]` vs. `ψ[1]` Quotient Relations & Ren–Willis Lee `(0, 1)` Final-Quotient Collapse

Directly addresses Early Draft Feedback #17 (`#issuecomment-7721120176`) Risks 1 & 2 and
Suggestions 1 & 2:

1. **Manolescu–Neithalath `N = 2` Undotted `ψ[0]` vs. Dotted `ψ[1]` & Explicit Caps
   ([Manolescu–Neithalath, `arXiv:2009.08520`, Remark 3.2 & Def. 3.4, p. 8](https://arxiv.org/pdf/2009.08520#page=8))**:
   - Constructs the explicitly `1`-dotted single-circle cap `capIsolatedCircleDottedMap` (`1 ↦ 1, X ↦ h`)
     alongside `capIsolatedCircleCounitMap` (`1 ↦ 0, X ↦ 1`) and proves all four sphere pairings
     (`capIsolatedCircleDotted_comp_unit_and_dotted`).
   - Separates the `1 → 3` antiparallel pair introduction on `hopfMN10CabledOrientation` into the
     **undotted** annulus map `hopfPsiZeroUndottedIntroZMap` (`ψ[0]`, via `adjoinIsolatedCircleUnitMap`)
     and the **`1`-dotted** annulus map `hopfPsiOneDottedIntroZMap` (`ψ[1]`, via `adjoinIsolatedCircleDottedMap`),
     along with both `3 → 1` annulus caps (`hopfUndottedAnnulusCapZMap` and `hopfDottedAnnulusCapZMap`).
   - Proves the exact `N = 2` two-core-disk quotient relation (`mn_psiZero_psiOne_twoCoreDisk_quotient`):
     under the two-disk parallel-strand cap `ε ⊗ ε` (`twoCoreDiskCounitCap`, capping `K₁⁻` and `K₁⁺`
     by their 2-handle core disks `D²_- ∪ D²_+`), `ψ[0]` (`Δ(1)`) vanishes identically (`S²_undotted = 0`)
     while `ψ[1]` (`Δ(X)`) evaluates to `id` (`S²_{1-dotted} = 1`), descending to a split section in
     `MNLocalPsiZeroQuotient`.

2. **Ren–Willis Theorem 4.1 (`arXiv:2402.10452`, p. 21) Standard Lee `(0, 1)` Final-Quotient Collapse,
   Bar-Natan `(1, 0)` Split Idempotents & Flat Base-Change Obstruction**:
   - Proves that Lee charge/orientation-reversal involution `ι_Lee : (1 ↦ 1, X ↦ -X)` descends to
     `leeBeltQuotientInvolution : TwoUnlinkGeometricBeltQuotient R 0 t ≃ₗ[R] TwoUnlinkGeometricBeltQuotient R 0 t`
     with `ι_Lee(eval ω_opp) = -eval ω_opp` (`ι`-odd, `2(e_+ ⊗ e_- - e_- ⊗ e_+)`) and
     `ι_Lee(eval ω_quad) = +eval ω_quad` (`ι`-even, `-2(e_+ ⊗ e_- + e_- ⊗ e_+)`).
   - Under *any* `ι_Lee`-invariant final evaluation `Q` (modeling the `1`-dimensional `(0, 0)` Lee
     skein lasagna sector of any empty-boundary `H₂(X; ℤ) = 0` 4-manifold in Ren–Willis Thm. 4.1,
     whose rank on standard `S⁴` is `1`), **`hopfOppositePairClass` (`ω_opp`) is killed** whenever
     `IsUnit (2 : R)` (e.g. `R = ℚ`), while `leeZeroZeroVacuumFunctional` maps `ω_opp ↦ 0` and
     `ω_quad ↦ -2t` (`-2 ≠ 0` at `(0, 1)`).
   - Proves Bar-Natan `(1, 0)` split semisimplicity (`e₁ = X, e₀ = 1 - X` over *every* `CommRing R`)
     and `ι_BN`-oddness of `ω_opp`, plus `flatBaseChange_oneDim_no_linearIndependent_pair` showing
     that flat base change to any finite splitting field `K/k` where `finrank_K W ≤ 1` forces
     `finrank_k V ≤ 1` — isolating why escaping Ren–Willis Thm. 4.1 on empty-boundary `H₂(X) = 0`
     4-manifolds requires non-invertible discriminant (`¬ IsUnit (h² + 4t)`) / integral torsion.
-/

set_option linter.style.longLine false
set_option autoImplicit false

namespace TruthMines.SmoothPoincare4D

open scoped TensorProduct

noncomputable section

universe u

/-! ## Section 1: Manolescu–Neithalath `ψ[0]` vs. `ψ[1]` & Explicit Dotted Caps -/

private def tensorDottedCapProjMap {R : Type u} [CommRing R] (h : R)
    (C : NatCochainComplex.{u, u} R) :
    NatChainMap (indexedTensorNatComplex (ULift.{u} (Fin 2)) C) C where
  f _ :=
    { toFun := fun φ => φ (ULift.up 0) + h • φ (ULift.up 1)
      map_add' := fun φ ψ => by
        dsimp
        rw [smul_add, add_add_add_comm]
      map_smul' := fun r φ => by
        dsimp
        rw [smul_add, smul_comm h r (φ (ULift.up 1))] }
  comm k := by
    apply LinearMap.ext; intro φ
    dsimp [indexedTensorNatComplex]
    rw [map_add, map_smul]

/-- Explicitly `1`-dotted 3D disk-cap cochain map `C*(D.addIsolatedCircle) → C*(D)`
(`1 ↦ ε(X · 1) = 1`, `X ↦ ε(X²) = h`), complementing `capIsolatedCircleCounitMap` (`1 ↦ 0, X ↦ 1`). -/
def capIsolatedCircleDottedMap {n m : ℕ} (R : Type u) [CommRing R] (h t : R)
    (D : CheckerboardLinkDiagram n m) :
    NatChainMap (D.addIsolatedCircle.toNatCochainComplex R h t) (D.toNatCochainComplex R h t) :=
  (tensorDottedCapProjMap h (D.toNatCochainComplex R h t)).comp
    (addIsolatedCircle_natChainIso R h t D).toNatChainMap

/-- Exact `S²` evaluation table of `capIsolatedCircleDottedMap` against undotted (`1`) and
`1`-dotted (`X`) isolated circle births:
`1`-dotted cap ∘ undotted cup = `id` (`1`-dotted `S² = 1`),
`1`-dotted cap ∘ `1`-dotted cup = `h • id` (`2`-dotted `S² = ε(X²) = h`). -/
theorem capIsolatedCircleDotted_comp_unit_and_dotted {n m : ℕ} (R : Type u) [CommRing R] (h t : R)
    (D : CheckerboardLinkDiagram n m) (k : ℕ) :
    ((capIsolatedCircleDottedMap R h t D).comp (adjoinIsolatedCircleUnitMap R h t D)).f k =
      LinearMap.id ∧
    ((capIsolatedCircleDottedMap R h t D).comp (adjoinIsolatedCircleDottedMap R h t D)).f k =
      h • LinearMap.id := by
  constructor
  · apply LinearMap.ext; intro x
    dsimp [capIsolatedCircleDottedMap, tensorDottedCapProjMap, adjoinIsolatedCircleUnitMap,
      addIsolatedCircle_natChainIso, NatChainMap.comp, NatChainIso.toNatChainMap]
    have hinv := ((addIsolatedCircle_natChainIso_inv R h t D).equiv k).left_inv
      (fun idx : ULift.{u} (Fin 2) => if idx.down = 0 then x else 0)
    have h0 : ((addIsolatedCircle_natChainIso_inv R h t D).symm.equiv k)
        (((addIsolatedCircle_natChainIso_inv R h t D).equiv k)
          (fun idx : ULift.{u} (Fin 2) => if idx.down = 0 then x else 0)) (ULift.up 0) = x :=
      congrFun hinv (ULift.up 0)
    have h1 : ((addIsolatedCircle_natChainIso_inv R h t D).symm.equiv k)
        (((addIsolatedCircle_natChainIso_inv R h t D).equiv k)
          (fun idx : ULift.{u} (Fin 2) => if idx.down = 0 then x else 0)) (ULift.up 1) = 0 :=
      congrFun hinv (ULift.up 1)
    rw [h0, h1, smul_zero, add_zero]
  · apply LinearMap.ext; intro x
    dsimp [capIsolatedCircleDottedMap, tensorDottedCapProjMap, adjoinIsolatedCircleDottedMap,
      addIsolatedCircle_natChainIso, NatChainMap.comp, NatChainIso.toNatChainMap]
    have hinv := ((addIsolatedCircle_natChainIso_inv R h t D).equiv k).left_inv
      (fun idx : ULift.{u} (Fin 2) => if idx.down = 1 then x else 0)
    have h0 : ((addIsolatedCircle_natChainIso_inv R h t D).symm.equiv k)
        (((addIsolatedCircle_natChainIso_inv R h t D).equiv k)
          (fun idx : ULift.{u} (Fin 2) => if idx.down = 1 then x else 0)) (ULift.up 0) = 0 :=
      congrFun hinv (ULift.up 0)
    have h1 : ((addIsolatedCircle_natChainIso_inv R h t D).symm.equiv k)
        (((addIsolatedCircle_natChainIso_inv R h t D).equiv k)
          (fun idx : ULift.{u} (Fin 2) => if idx.down = 1 then x else 0)) (ULift.up 1) = x :=
      congrFun hinv (ULift.up 1)
    rw [h0, h1, zero_add]

private theorem oneUnknot_addCircle_eq_twoUnlink :
    oneUnknotDiagram.addIsolatedCircle = twoUnlinkDiagram := by
  have hP : oneUnknotDiagram.addIsolatedCircle.basePerm = twoUnlinkDiagram.basePerm := by
    apply Equiv.ext; intro x; fin_cases x <;> decide
  have hA : oneUnknotDiagram.addIsolatedCircle.dartA = twoUnlinkDiagram.dartA :=
    funext fun i => Fin.elim0 i
  have hB : oneUnknotDiagram.addIsolatedCircle.dartB = twoUnlinkDiagram.dartB :=
    funext fun i => Fin.elim0 i
  rcases h1 : oneUnknotDiagram.addIsolatedCircle with ⟨bp1, dA1, dB1, _, _⟩
  rcases h2 : twoUnlinkDiagram with ⟨bp2, dA2, dB2, _, _⟩
  rw [h1, h2] at hP hA hB
  dsimp at hP hA hB
  subst hP hA hB; rfl

/-- **Manolescu–Neithalath `ψ[0]` (Undotted Antiparallel Pair Introduction, `1 → 3` Components)**:
adjoins an **undotted** circle via `adjoinIsolatedCircleUnitMap` (`1`), transports across the two
Reidemeister-II bigons, and splits into `K₁⁻ ∪ K₁⁺` (`Δ(1)`). -/
def hopfPsiZeroUndottedIntroZMap (R : Type u) [CommRing R] (h t : R) :
    ZChainMap
      ((oneUnknotDiagram.toNatCochainComplex R h t).shiftZ 0)
      (hopfMN10CabledOrientation.toOrientedDiagram.toZKhovanovComplex R h t) :=
  hopfFixedAlphaAntiparallelIntroZMap R h t

/-- **Manolescu–Neithalath `ψ[1]` (`1`-Dotted Antiparallel Pair Introduction, `1 → 3` Components)**
(Feedback #17 Risk 2 & Suggestion 2, [`arXiv:2009.08520`, Def. 3.4, p. 8](https://arxiv.org/pdf/2009.08520#page=8)):
adjoins a **`1`-dotted** circle via `adjoinIsolatedCircleDottedMap` (`X`), transports across the two
Reidemeister-II bigons, and splits into `K₁⁻ ∪ K₁⁺` (`Δ(X)`). -/
def hopfPsiOneDottedIntroZMap (R : Type u) [CommRing R] (h t : R) :
    ZChainMap
      ((oneUnknotDiagram.toNatCochainComplex R h t).shiftZ 0)
      (hopfMN10CabledOrientation.toOrientedDiagram.toZKhovanovComplex R h t) :=
  let dMap : NatChainMap (oneUnknotDiagram.toNatCochainComplex R h t)
      (twoUnlinkDiagram.toNatCochainComplex R h t) :=
    (diagramCongrIso R h t oneUnknot_addCircle_eq_twoUnlink).toNatChainMap.comp
      (adjoinIsolatedCircleDottedMap R h t oneUnknotDiagram)
  let eInv := hopfMN10Slid_zChainHomotopyEquiv_twoUnlink R h t
  let splitMap := bandSumSaddleZChainMap R h t hopfMN10SlidOrientation 8 9 (by decide)
    hopfMN10Slid_cf8 hopfMN10Slid_cf9 rfl
  ZChainMap.comp splitMap (ZChainMap.comp ⟨eInv.g, eInv.g_comm⟩ (dMap.toZShift 0))

/-- **Undotted Annulus Merge + Cap (`3 → 1` Components, `capIsolatedCircleCounitMap`)**. -/
def hopfUndottedAnnulusCapZMap (R : Type u) [CommRing R] (h t : R) :
    ZChainMap
      (hopfMN10CabledOrientation.toOrientedDiagram.toZKhovanovComplex R h t)
      ((oneUnknotDiagram.toNatCochainComplex R h t).shiftZ 0) :=
  hopfMN10ToR0CapZMap R h t

/-- **Explicitly `1`-Dotted Annulus Merge + Cap (`3 → 1` Components, `capIsolatedCircleDottedMap`)**
(Feedback #17 Risk 2 & Suggestion 2). -/
def hopfDottedAnnulusCapZMap (R : Type u) [CommRing R] (h t : R) :
    ZChainMap
      (hopfMN10CabledOrientation.toOrientedDiagram.toZKhovanovComplex R h t)
      ((oneUnknotDiagram.toNatCochainComplex R h t).shiftZ 0) :=
  let capDotMap : NatChainMap (twoUnlinkDiagram.toNatCochainComplex R h t)
      (oneUnknotDiagram.toNatCochainComplex R h t) :=
    (capIsolatedCircleDottedMap R h t oneUnknotDiagram).comp
      (diagramCongrIso R h t oneUnknot_addCircle_eq_twoUnlink.symm).toNatChainMap
  let eFwd := hopfMN10Slid_zChainHomotopyEquiv_twoUnlink R h t
  ZChainMap.comp (capDotMap.toZShift 0)
    (ZChainMap.comp ⟨eFwd.f, eFwd.f_comm⟩ (hopfMN10ThreeToTwoFusionZMap R h t))

/-- Local `0 → 2` undotted annulus birth `ψ_local[0] : R →ₗ[R] H⁰(twoUnlinkDiagram)` (`1 ↦ Δ(1)`). -/
def mnPsiZeroLocalState (R : Type u) [CommRing R] (h t : R) :
    R →ₗ[R] (twoUnlinkDiagram.toNatCochainComplex R h t).HZero :=
  (twoUnlinkHZeroEquiv R h t).symm.toLinearMap.comp
    ({ toFun := fun r => ![-(h * r), r, r, 0]
       map_add' := fun r s => by funext i; fin_cases i <;> dsimp <;> try ring
       map_smul' := fun c r => by funext i; fin_cases i <;> dsimp <;> try ring } :
      R →ₗ[R] (Fin 4 → R))

/-- Local `0 → 2` `1`-dotted annulus birth `ψ_local[1] : R →ₗ[R] H⁰(twoUnlinkDiagram)` (`1 ↦ Δ(X)`). -/
def mnPsiOneLocalState (R : Type u) [CommRing R] (h t : R) :
    R →ₗ[R] (twoUnlinkDiagram.toNatCochainComplex R h t).HZero :=
  (twoUnlinkHZeroEquiv R h t).symm.toLinearMap.comp
    ({ toFun := fun r => ![t * r, 0, 0, r]
       map_add' := fun r s => by funext i; fin_cases i <;> dsimp <;> try ring
       map_smul' := fun c r => by funext i; fin_cases i <;> dsimp <;> try ring } :
      R →ₗ[R] (Fin 4 → R))

/-- Two-disk parallel-strand 4D core-cap functional `(ε ⊗ ε) : H⁰(twoUnlinkDiagram) →ₗ[R] R`
(`X ⊗ X ↦ 1`, `1 ⊗ 1, X ⊗ 1, 1 ⊗ X ↦ 0`), capping both antiparallel strands `K₁⁻` and `K₁⁺`
with their 2-handle core disks `D²_- ∪ D²_+`. -/
def twoCoreDiskCounitCap (R : Type u) [CommRing R] (h t : R) :
    (twoUnlinkDiagram.toNatCochainComplex R h t).HZero →ₗ[R] R :=
  (LinearMap.proj (3 : Fin 4)).comp (twoUnlinkHZeroEquiv R h t).toLinearMap

/-- Manolescu–Neithalath local `ψ[0]`-quotient `H⁰(twoUnlinkDiagram) ⧸ im(ψ_local[0])`. -/
abbrev MNLocalPsiZeroQuotient (R : Type u) [CommRing R] (h t : R) : Type u :=
  (twoUnlinkDiagram.toNatCochainComplex R h t).HZero ⧸
    LinearMap.range (mnPsiZeroLocalState R h t)

/-- `twoCoreDiskCounitCap` descends across the undotted `ψ[0]` relation to
`MNLocalPsiZeroQuotient R h t →ₗ[R] R`. -/
def mnPsiZeroQuotientCap (R : Type u) [CommRing R] (h t : R) :
    MNLocalPsiZeroQuotient R h t →ₗ[R] R :=
  Submodule.liftQ (LinearMap.range (mnPsiZeroLocalState R h t))
    (twoCoreDiskCounitCap R h t)
    (by
      intro z hz
      rcases hz with ⟨r, rfl⟩
      rw [LinearMap.mem_ker]
      dsimp [twoCoreDiskCounitCap, mnPsiZeroLocalState]
      rw [(twoUnlinkHZeroEquiv R h t).apply_symm_apply]; rfl)

/-- **Manolescu–Neithalath `N = 2` Quotient Theorem (`ψ[0] = 0` vs. `ψ[1]` Section,
Feedback #17 Risk 2 & Suggestion 2)**:
over *every* commutative ring `R` and `(h, t) ∈ R × R`:
1. `(twoCoreDiskCounitCap R h t) ∘ (mnPsiZeroLocalState R h t) = 0` (undotted `ψ[0]` caps to an
   undotted `2`-sphere `S²_undotted = 0` and vanishes identically in `MNLocalPsiZeroQuotient`),
2. `(twoCoreDiskCounitCap R h t) ∘ (mnPsiOneLocalState R h t) = id` (`1`-dotted `ψ[1]` caps to a
   `1`-dotted `2`-sphere `S²_{1-dotted} = 1`),
3. In `MNLocalPsiZeroQuotient R h t`, `[ψ_local[0](r)] = 0` whereas
   `mnPsiZeroQuotientCap [ψ_local[1](r)] = r` (so `r ↦ [ψ_local[1](r)]` is a split `R`-linear
   injection identifying the `r = 0` class with `ψ[1]`, never `ψ[0]`). -/
theorem mn_psiZero_psiOne_twoCoreDisk_quotient (R : Type u) [CommRing R] (h t : R) :
    (twoCoreDiskCounitCap R h t).comp (mnPsiZeroLocalState R h t) = 0 ∧
    (twoCoreDiskCounitCap R h t).comp (mnPsiOneLocalState R h t) = LinearMap.id ∧
    (∀ r : R,
      (Submodule.Quotient.mk (mnPsiZeroLocalState R h t r) :
        MNLocalPsiZeroQuotient R h t) = 0 ∧
      mnPsiZeroQuotientCap R h t
        (Submodule.Quotient.mk (mnPsiOneLocalState R h t r)) = r) := by
  refine ⟨?_, ?_, fun r => ⟨?_, ?_⟩⟩
  · apply LinearMap.ext; intro r
    dsimp [twoCoreDiskCounitCap, mnPsiZeroLocalState]
    rw [(twoUnlinkHZeroEquiv R h t).apply_symm_apply]; rfl
  · apply LinearMap.ext; intro r
    dsimp [twoCoreDiskCounitCap, mnPsiOneLocalState]
    rw [(twoUnlinkHZeroEquiv R h t).apply_symm_apply]; rfl
  · exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨r, rfl⟩
  · change twoCoreDiskCounitCap R h t (mnPsiOneLocalState R h t r) = r
    dsimp [twoCoreDiskCounitCap, mnPsiOneLocalState]
    rw [(twoUnlinkHZeroEquiv R h t).apply_symm_apply]; rfl

/-! ## Section 2: Ren–Willis Theorem 4.1 Standard Lee `(0, 1)` Final-Quotient Collapse & Base-Change Obstruction -/

/-- Lee charge / orientation-reversal involution `ι_Lee` (`1 ↦ 1, X ↦ -X` on both circles, swapping
Lee canonical generators `e_+ ↔ e_-`) descended to `TwoUnlinkGeometricBeltQuotient R 0 t`:
in quotient coordinates `(v₁ - v₂, v₀ - t v₃)`, `ι_Lee` sends `![w₀, w₁] ↦ ![-w₀, w₁]`. -/
def leeBeltQuotientInvolution (R : Type u) [CommRing R] (t : R) :
    TwoUnlinkGeometricBeltQuotient R 0 t ≃ₗ[R] TwoUnlinkGeometricBeltQuotient R 0 t :=
  ((twoUnlinkGeometricBeltQuotientEquiv R 0 t).trans
    ({ toFun := fun w => ![-w 0, w 1]
       invFun := fun w => ![-w 0, w 1]
       map_add' := fun u v => by funext i; fin_cases i; exact neg_add (u 0) (v 0); rfl
       map_smul' := fun r u => by funext i; fin_cases i <;> simp
       left_inv := fun u => by funext i; fin_cases i <;> simp
       right_inv := fun u => by funext i; fin_cases i <;> simp } :
      (Fin 2 → R) ≃ₗ[R] (Fin 2 → R))).trans
      (twoUnlinkGeometricBeltQuotientEquiv R 0 t).symm

/-- Canonical `ι_Lee`-invariant `(0, 0)` Lee vacuum functional `v₀ - t v₃` on
`TwoUnlinkGeometricBeltQuotient R 0 t` (modeling projection onto the unique `(0, 0)` basis element
of Ren–Willis [`arXiv:2402.10452`, Theorem 4.1, p. 21](https://arxiv.org/pdf/2402.10452#page=21)
when `H₂(X; ℤ) = 0`). -/
def leeZeroZeroVacuumFunctional (R : Type u) [CommRing R] (t : R) :
    TwoUnlinkGeometricBeltQuotient R 0 t →ₗ[R] R :=
  (LinearMap.proj (1 : Fin 2)).comp (twoUnlinkGeometricBeltQuotientEquiv R 0 t).toLinearMap

/-- **Exact Standard-Lee Final-Quotient Identification (Feedback #17 Risk 1 & Suggestion 1)**:
at `h = 0` (including standard Lee `(h, t) = (0, 1)`):
1. `hopfOppositePairClass` (`ω_opp = X ⊗ 1 - 1 ⊗ X = 2(e_+ ⊗ e_- - e_- ⊗ e_+)`) is **`ι_Lee`-odd**
   (`ι_Lee(eval ω_opp) = -eval ω_opp`), whereas `hopfQuadraticPairClass`
   (`ω_quad = X ⊗ X - t(1 ⊗ 1) = -2(e_+ ⊗ e_- + e_- ⊗ e_+)`) is **`ι_Lee`-even**
   (`ι_Lee(eval ω_quad) = +eval ω_quad`).
2. For *every* `ι_Lee`-invariant final evaluation `Q : TwoUnlinkGeometricBeltQuotient R 0 t →ₗ[R] V`
   (such as evaluation into the `1`-dimensional `(0, 0)` Lee skein lasagna sector of any empty-boundary
   `H₂(X; ℤ) = 0` 4-manifold under Ren–Willis Thm. 4.1), `(2 : R) • Q(eval ω_opp) = 0`, so when
   `IsUnit (2 : R)` (e.g. `R = ℚ`), **`hopfOppositePairClass` (`ω_opp`) is lost (`Q(eval ω_opp) = 0`)**.
3. On `leeZeroZeroVacuumFunctional R t`, `eval ω_opp ↦ 0` while `eval ω_quad ↦ -2 * t`
   (`= -2 ≠ 0` at `(0, 1)` over `ℚ`, spanning the `1`-dimensional `S⁴ / B⁴` Lee vacuum). -/
theorem renWillis_lee_finalQuotient_kills_oppositePairClass
    (R : Type u) [CommRing R] (t : R) :
    (leeBeltQuotientInvolution R t
        (hopfGeometricBeltQuotientEval R 0 t (hopfOppositePairClass R 0 t)) =
      -hopfGeometricBeltQuotientEval R 0 t (hopfOppositePairClass R 0 t)) ∧
    (leeBeltQuotientInvolution R t
        (hopfGeometricBeltQuotientEval R 0 t (hopfQuadraticPairClass R 0 t)) =
      hopfGeometricBeltQuotientEval R 0 t (hopfQuadraticPairClass R 0 t)) ∧
    (∀ {V : Type u} [AddCommGroup V] [Module R V]
       (Q : TwoUnlinkGeometricBeltQuotient R 0 t →ₗ[R] V),
       (∀ q, Q (leeBeltQuotientInvolution R t q) = Q q) →
         (2 : R) • Q (hopfGeometricBeltQuotientEval R 0 t (hopfOppositePairClass R 0 t)) = 0 ∧
         (IsUnit (2 : R) →
           Q (hopfGeometricBeltQuotientEval R 0 t (hopfOppositePairClass R 0 t)) = 0)) ∧
    (∀ q, leeZeroZeroVacuumFunctional R t (leeBeltQuotientInvolution R t q) =
      leeZeroZeroVacuumFunctional R t q) ∧
    leeZeroZeroVacuumFunctional R t
      (hopfGeometricBeltQuotientEval R 0 t (hopfOppositePairClass R 0 t)) = 0 ∧
    leeZeroZeroVacuumFunctional R t
      (hopfGeometricBeltQuotientEval R 0 t (hopfQuadraticPairClass R 0 t)) = -(2 * t) := by
  obtain ⟨hc0, hc1, _, _⟩ := hopfGeometricBeltQuotientEval_coords R 0 t
  have hodd : leeBeltQuotientInvolution R t
      (hopfGeometricBeltQuotientEval R 0 t (hopfOppositePairClass R 0 t)) =
      -hopfGeometricBeltQuotientEval R 0 t (hopfOppositePairClass R 0 t) := by
    apply (twoUnlinkGeometricBeltQuotientEquiv R 0 t).injective
    dsimp [leeBeltQuotientInvolution]
    rw [map_neg, (twoUnlinkGeometricBeltQuotientEquiv R 0 t).apply_symm_apply, hc0]
    funext i; fin_cases i <;> simp
  have heven : leeBeltQuotientInvolution R t
      (hopfGeometricBeltQuotientEval R 0 t (hopfQuadraticPairClass R 0 t)) =
      hopfGeometricBeltQuotientEval R 0 t (hopfQuadraticPairClass R 0 t) := by
    apply (twoUnlinkGeometricBeltQuotientEquiv R 0 t).injective
    dsimp [leeBeltQuotientInvolution]
    rw [(twoUnlinkGeometricBeltQuotientEquiv R 0 t).apply_symm_apply, hc1]
    funext i; fin_cases i <;> simp
  refine ⟨hodd, heven, ?_, ?_, ?_, ?_⟩
  · intro V _ _ Q hQ
    have hneg : Q (hopfGeometricBeltQuotientEval R 0 t (hopfOppositePairClass R 0 t)) =
        -Q (hopfGeometricBeltQuotientEval R 0 t (hopfOppositePairClass R 0 t)) := by
      calc
        Q (hopfGeometricBeltQuotientEval R 0 t (hopfOppositePairClass R 0 t))
            = Q (leeBeltQuotientInvolution R t
                (hopfGeometricBeltQuotientEval R 0 t (hopfOppositePairClass R 0 t))) :=
              (hQ _).symm
        _ = Q (-hopfGeometricBeltQuotientEval R 0 t (hopfOppositePairClass R 0 t)) := by rw [hodd]
        _ = -Q (hopfGeometricBeltQuotientEval R 0 t (hopfOppositePairClass R 0 t)) := map_neg Q _
    have h2z : (2 : R) • Q (hopfGeometricBeltQuotientEval R 0 t (hopfOppositePairClass R 0 t)) = 0 := by
      rw [two_smul]
      exact add_eq_zero_iff_eq_neg.mpr hneg
    refine ⟨h2z, fun ⟨u, hu⟩ => ?_⟩
    calc
      Q (hopfGeometricBeltQuotientEval R 0 t (hopfOppositePairClass R 0 t))
          = ((↑(u⁻¹) : R) * (↑u : R)) •
              Q (hopfGeometricBeltQuotientEval R 0 t (hopfOppositePairClass R 0 t)) := by
            rw [Units.inv_mul, one_smul]
      _ = (↑(u⁻¹) : R) • ((2 : R) •
            Q (hopfGeometricBeltQuotientEval R 0 t (hopfOppositePairClass R 0 t))) := by
            rw [hu, mul_smul]
      _ = 0 := by rw [h2z, smul_zero]
  · intro q
    dsimp [leeZeroZeroVacuumFunctional, leeBeltQuotientInvolution]
    rw [(twoUnlinkGeometricBeltQuotientEquiv R 0 t).apply_symm_apply]; rfl
  · dsimp [leeZeroZeroVacuumFunctional]; rw [hc0]; simp
  · dsimp [leeZeroZeroVacuumFunctional]; rw [hc1]; simp

/-- **Bar-Natan `(h, t) = (1, 0)` Universal Split Idempotents**:
over *every* commutative ring `R` (including `ZMod 2`), `QuadExt R 1 0` (`X² = X`) splits into
orthogonal idempotents `e₁ = X` and `e₀ = 1 - X` (`e₁ + e₀ = 1`, `e₁² = e₁`, `e₀² = e₀`, `e₁ e₀ = 0`). -/
theorem barNatan_quadExt_split_idempotents (R : Type u) [CommRing R] :
    let e₁ : QuadExt R 1 0 := QuadExt.gen
    let e₀ : QuadExt R 1 0 := 1 - QuadExt.gen
    e₁ + e₀ = 1 ∧ e₁ * e₁ = e₁ ∧ e₀ * e₀ = e₀ ∧ e₁ * e₀ = 0 := by
  dsimp only
  refine ⟨by ring, ?_, ?_, ?_⟩
  · apply QuadExt.ext <;> simp [QuadExt.gen]
  · apply QuadExt.ext <;> simp [QuadExt.gen]
  · apply QuadExt.ext <;> simp [QuadExt.gen]

/-- **Flat Splitting-Field Base-Change Obstruction (Feedback #17 Risk 1 & Suggestion 1)**:
for any finite field extension `K / k` (such as the degree-`2` splitting field `QuadExt k h t` of
an irreducible Frobenius polynomial `X² - h X - t`), if a finite-dimensional `k`-vector space `V`
base-changes (`K ⊗_k V ≃ₗ[k] W`) to a `K`-vector space `W` with `Module.finrank K W ≤ 1`
(as in Ren–Willis Thm. 4.1 for `H₂(X; ℤ) = 0` with empty boundary link, where `S⁴` has rank `1`),
then `Module.finrank k V ≤ 1` and **no two `k`-linearly independent classes can exist in `V`**. -/
theorem flatBaseChange_oneDim_no_linearIndependent_pair
    (k : Type u) [Field k] (K : Type u) [Field K] [Algebra k K] [FiniteDimensional k K]
    (V : Type u) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (W : Type u) [AddCommGroup W] [Module k W] [Module K W] [IsScalarTower k K W]
    (e : TensorProduct k K V ≃ₗ[k] W)
    (hW : Module.finrank K W ≤ 1) :
    Module.finrank k V ≤ 1 ∧ ¬ ∃ c₀ c₁ : V, LinearIndependent k ![c₀, c₁] := by
  have hK_pos : 0 < Module.finrank k K := Module.finrank_pos
  have hmul : Module.finrank k K * Module.finrank k V =
      Module.finrank k K * Module.finrank K W := by
    calc
      Module.finrank k K * Module.finrank k V
          = Module.finrank k (TensorProduct k K V) :=
            (Module.finrank_tensorProduct (R := k) (S := k) (M := K) (M' := V)).symm
      _ = Module.finrank k W := e.finrank_eq
      _ = Module.finrank k K * Module.finrank K W := (Module.finrank_mul_finrank k K W).symm
  have hV : Module.finrank k V ≤ 1 := by
    have heq : Module.finrank k V = Module.finrank K W := Nat.eq_of_mul_eq_mul_left hK_pos hmul
    omega
  exact ⟨hV, oneDimInput_no_linearIndependent_pair k V hV⟩

end

end TruthMines.SmoothPoincare4D

