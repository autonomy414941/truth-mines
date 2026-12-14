/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TruthMines.SmoothPoincare4D.DeformedKhovanovCubeAndReidemeister

/-!
# Three-Crossing Reidemeister III Chain-Homotopy Invariance, Pair-of-Pants Current-Algebra Leading-Derivative Injectivity, and Quotient Charge / Glued Cable / Adjoint Gram Bridges

Formalizes Pillar XII (Stage 12) of the `TruthMines.SmoothPoincare4D` verification and gap-audit
campaign, machine-checking 3-crossing deformed `(h, t)` Khovanov / Bar-Natan **Reidemeister III**
chain-homotopy invariance over arbitrary commutative rings, the pair-of-pants exceptional
`(p, n) = (1, 2)` current-algebra primitive and graded cokernel leading-derivative injectivity
criterion (`X-positive.tex` §10.5 Lemmas `lem:positive-current` & `lem:positive-pants`), and three
structural bridges connecting relation-quotient conserved charges (`X-charge.tex` §6.4 Proposition
`ch:torsion`), un-decomposed two-recipient glued cable connections (`X-positive.tex` §10.4 Theorem
`thm:positive-profiles`), and `9 × 9` `SL₂(ℤ)` adjoint Gram unipotent-belt exclusion (`X-charge.tex`
§6.1 & `X-vertical.tex` §7.3):

1. **4-Term Cochain Complexes, Homotopy Composition, & Division-Free 3-Crossing Reidemeister III**:
   * Constructs `ChainComplex4 R` (`C⁰ →[d0] C¹ →[d1] C² →[d2] C³`), degree-`0..3` cohomology
     `R`-modules `H0..H3`, and two-sided homotopy equivalences `ChainHomotopyEquiv4`, proving
     symmetry (`symm`), composition (`trans` via `h₁₃ = h₁₂ + g₁₂ ∘ h₂₃ ∘ f₁₂`), and induced
     `R`-linear cohomology isomorphisms in all four degrees (`H0LinearEquiv..H3LinearEquiv`).
   * Proves `planar_middle_bigon_identities` (`m₁₂ ∘ cupMid = id`, `m₀₁ ∘ cupMid = id`,
     `capMid ∘ Δ₀ = id`, `capMid ∘ Δ₁ = id`, `capMid ∘ cupMid = 0`, and the unimodular direct-sum
     decompositions `Δ₀ ∘ capMid + cupMid ∘ m₁₂ ∘ (id - Δ₀ ∘ capMid) = id` and
     `Δ₁ ∘ capMid + cupMid ∘ m₀₁ ∘ (id - Δ₁ ∘ capMid) = id`).
   * Constructs the 3-crossing positive braid complexes `reidemeister3LeftComplex4 R h t`
     (`σ₁ σ₂ σ₁`) and `reidemeister3RightComplex4 R h t` (`σ₂ σ₁ σ₂`) over `QuadExt R h t`, proves
     strong deformation retractions onto their 3-term bigon-eliminated complexes, and composes them
     with the middle-strand swap isomorphism to obtain **`reidemeister3_chainHomotopyEquiv`** over
     *every* commutative ring `R` and deformation pair `(h, t) ∈ R × R` (with zero division by `2`).
2. **Pair-of-Pants Current-Algebra Primitives & Graded Cokernel Leading-Derivative Injectivity
   (`X-positive.tex` §10.5 Lemmas `lem:positive-current` & `lem:positive-pants`)**:
   * Proves `order_one_current_map_injective_on_invariants`: using `[𝔰𝔩₂, 𝔰𝔩₂] = 𝔰𝔩₂`
     (`[H₁, E_l] = 2 E_{l+1}`, `[H₁, F_l] = -2 F_{l+1}`, `[E₁, F_l] = H_{l+1}`) and `M^P = 0`, any
     `G₀`-invariant killed by order-`1` currents is killed by all currents and vanishes, proving
     injectivity of `μ : M_{j+1}^{G₀} → (Sl2Gen → M_j)`.
   * Proves `formal_primitive_relation_vanishes`, `invariant_primitive_from_split_extension`, and
     the exact adjoint multiplicity intersection equality `adjoint_multiplicity_intersection_eq`
     (`μ(M_{j+2}^{G₀}) ∩ im ∂_Hom = ∂_Hom(μ(M_{j+1}^{G₀}))`).
   * Proves `no_two_weight_drop_of_connecting_injective` (deriving Eq. `(eq:positive-graded-cokernel)`
     by ruling out two-weight drops when `K_r` is injective),
     `graded_cokernel_leading_derivative_injective` (`(C_j ⧸ im K_j) →+ (C_{j+1} ⧸ im K_{j+1})`
     injective), and `filtered_connection_injective_of_associated_graded_injective`.
3. **Genuine Quotient Charge Torsion (`Γ = B_Σ ⊕ B_{YM}`), Un-Decomposed Two-Recipient Glued Cable
   `∇`-Comparison, and Concrete `9 × 9` `SL₂(ℤ)` Non-Vanishing Adjoint Gram Exclusion**:
   * Constructs the actual relation-quotient abelian groups `BSigmaGroup` (3 connected Heegaard
     pages modulo edge relations) and `BYMGroup := C0_YM ⧸ PolygonSlotRelSubgroup` (`≅ ℤ³ ⊕ (ℤ/2)²`
     on the 11 bar-parity-matched torus slots modulo `2 Λ_polygon`), proves every element of the
     genuine torsion subgroup `ConservedChargeTorsionSubgroup` satisfies **`2 • γ = 0`** (ruling out
     `ℤ/4`), and constructs `conservedChargeTorsionEquiv : ((Fin 3 → ZMod 2) × (ZMod 2 × ZMod 2))
     ≃+ ConservedChargeTorsionSubgroup`.
   * Constructs the un-decomposed two-recipient cable algebra `TwoRecipientCableAlgebra A s₁ s₂`
     (`A[b₁, b₂]/(b₁² - s₁², b₂² - s₂²)`) with logarithmic Gauss–Manin connection
     `twoRecipientCableDerivation` (`∇ b_r = (s_r⁻¹ dA s_r) b_r`), proves the explicit `A`-algebra
     comparison isomorphism `twoRecipientSignComparisonAlgEquiv` onto `((Fin 2 → Bool) → A)`
     intertwines `∇` with `profileCoordDerivation dA 2`, and derives
     `twoRecipientCableHorizontalKernelEquiv`.
   * Proves the `3 × 3` `𝔰𝔩₂` adjoint trace formula `sl2AdjointMatrix_trace_mul_eq_trace_sq_sub_one`
     (`tr(Ad(G₁) Ad(G₂)) = (tr(G₁ G₂))² - 1`), exhibits 9 explicit `SL₂(ℤ)` words
     `concreteNineSL2Words` whose `9 × 9` adjoint Gram determinant is nonzero (`det ≠ 0`), and
     composes with `unipotent_belt_fixes_invariant_line` + `upper_triangular_adjoint_gram_det_zero`
     to prove `nontrivial_unipotent_belt_excluded_by_gram_det_ne_zero` and
     `concreteNineSL2Words_gram_det_ne_zero_and_excludes_belt`.
-/

namespace TruthMines.SmoothPoincare4D

open scoped BigOperators Matrix

/-! ## Section 1: 4-Term Cochain Complexes, Homotopy Composition, and Division-Free 3-Crossing Reidemeister III Invariance -/

section Reidemeister3Invariance

/-- 4-term `R`-linear cochain complex `C⁰ →[d0] C¹ →[d1] C² →[d2] C³` (`d1 ∘ d0 = 0`,
`d2 ∘ d1 = 0`), sized for 3-crossing Khovanov / Bar-Natan cubes of resolutions. -/
structure ChainComplex4 (R : Type*) [CommRing R] where
  C0 : Type*
  C1 : Type*
  C2 : Type*
  C3 : Type*
  [add0 : AddCommGroup C0]
  [mod0 : Module R C0]
  [add1 : AddCommGroup C1]
  [mod1 : Module R C1]
  [add2 : AddCommGroup C2]
  [mod2 : Module R C2]
  [add3 : AddCommGroup C3]
  [mod3 : Module R C3]
  d0 : C0 →ₗ[R] C1
  d1 : C1 →ₗ[R] C2
  d2 : C2 →ₗ[R] C3
  d1_comp_d0 : d1.comp d0 = 0
  d2_comp_d1 : d2.comp d1 = 0

attribute [instance] ChainComplex4.add0 ChainComplex4.mod0
  ChainComplex4.add1 ChainComplex4.mod1
  ChainComplex4.add2 ChainComplex4.mod2
  ChainComplex4.add3 ChainComplex4.mod3

/-- Degree-`0` cohomology `R`-module `H⁰(C) = ker(d0)`. -/
abbrev ChainComplex4.H0 {R : Type*} [CommRing R] (C : ChainComplex4 R) :=
  LinearMap.ker C.d0

/-- Coboundary submodule `im(d0) ≤ ker(d1)` for degree-`1` cohomology. -/
def ChainComplex4.B1Submodule {R : Type*} [CommRing R] (C : ChainComplex4 R) :
    Submodule R (LinearMap.ker C.d1) :=
  (LinearMap.range C.d0).comap (LinearMap.ker C.d1).subtype

/-- Degree-`1` cohomology `R`-module `H¹(C) = ker(d1) ⧸ im(d0)`. -/
abbrev ChainComplex4.H1 {R : Type*} [CommRing R] (C : ChainComplex4 R) :=
  (LinearMap.ker C.d1) ⧸ C.B1Submodule

/-- Coboundary submodule `im(d1) ≤ ker(d2)` for degree-`2` cohomology. -/
def ChainComplex4.B2Submodule {R : Type*} [CommRing R] (C : ChainComplex4 R) :
    Submodule R (LinearMap.ker C.d2) :=
  (LinearMap.range C.d1).comap (LinearMap.ker C.d2).subtype

/-- Degree-`2` cohomology `R`-module `H²(C) = ker(d2) ⧸ im(d1)`. -/
abbrev ChainComplex4.H2 {R : Type*} [CommRing R] (C : ChainComplex4 R) :=
  (LinearMap.ker C.d2) ⧸ C.B2Submodule

/-- Degree-`3` cohomology `R`-module `H³(C) = C³ ⧸ im(d2)`. -/
abbrev ChainComplex4.H3 {R : Type*} [CommRing R] (C : ChainComplex4 R) :=
  C.C3 ⧸ LinearMap.range C.d2

/-- Explicit two-sided `R`-linear chain-homotopy equivalence between 4-term cochain complexes
`C` and `D` (`g ∘ f + d ∘ hC + hC ∘ d = id_C` and `f ∘ g + d ∘ hD + hD ∘ d = id_D`). -/
structure ChainHomotopyEquiv4 {R : Type*} [CommRing R] (C D : ChainComplex4 R) where
  f0 : C.C0 →ₗ[R] D.C0
  f1 : C.C1 →ₗ[R] D.C1
  f2 : C.C2 →ₗ[R] D.C2
  f3 : C.C3 →ₗ[R] D.C3
  g0 : D.C0 →ₗ[R] C.C0
  g1 : D.C1 →ₗ[R] C.C1
  g2 : D.C2 →ₗ[R] C.C2
  g3 : D.C3 →ₗ[R] C.C3
  f_comm0 : D.d0.comp f0 = f1.comp C.d0
  f_comm1 : D.d1.comp f1 = f2.comp C.d1
  f_comm2 : D.d2.comp f2 = f3.comp C.d2
  g_comm0 : C.d0.comp g0 = g1.comp D.d0
  g_comm1 : C.d1.comp g1 = g2.comp D.d1
  g_comm2 : C.d2.comp g2 = g3.comp D.d2
  hC1 : C.C1 →ₗ[R] C.C0
  hC2 : C.C2 →ₗ[R] C.C1
  hC3 : C.C3 →ₗ[R] C.C2
  hD1 : D.C1 →ₗ[R] D.C0
  hD2 : D.C2 →ₗ[R] D.C1
  hD3 : D.C3 →ₗ[R] D.C2
  gf0 : g0.comp f0 + hC1.comp C.d0 = LinearMap.id
  gf1 : g1.comp f1 + (C.d0.comp hC1 + hC2.comp C.d1) = LinearMap.id
  gf2 : g2.comp f2 + (C.d1.comp hC2 + hC3.comp C.d2) = LinearMap.id
  gf3 : g3.comp f3 + C.d2.comp hC3 = LinearMap.id
  fg0 : f0.comp g0 + hD1.comp D.d0 = LinearMap.id
  fg1 : f1.comp g1 + (D.d0.comp hD1 + hD2.comp D.d1) = LinearMap.id
  fg2 : f2.comp g2 + (D.d1.comp hD2 + hD3.comp D.d2) = LinearMap.id
  fg3 : f3.comp g3 + D.d2.comp hD3 = LinearMap.id

/-- Symmetry of 4-term chain-homotopy equivalence (`C ≃_h D → D ≃_h C`). -/
def ChainHomotopyEquiv4.symm {R : Type*} [CommRing R] {C D : ChainComplex4 R}
    (E : ChainHomotopyEquiv4 C D) : ChainHomotopyEquiv4 D C where
  f0 := E.g0
  f1 := E.g1
  f2 := E.g2
  f3 := E.g3
  g0 := E.f0
  g1 := E.f1
  g2 := E.f2
  g3 := E.f3
  f_comm0 := E.g_comm0
  f_comm1 := E.g_comm1
  f_comm2 := E.g_comm2
  g_comm0 := E.f_comm0
  g_comm1 := E.f_comm1
  g_comm2 := E.f_comm2
  hC1 := E.hD1
  hC2 := E.hD2
  hC3 := E.hD3
  hD1 := E.hC1
  hD2 := E.hC2
  hD3 := E.hC3
  gf0 := E.fg0
  gf1 := E.fg1
  gf2 := E.fg2
  gf3 := E.fg3
  fg0 := E.gf0
  fg1 := E.gf1
  fg2 := E.gf2
  fg3 := E.gf3

/-- Transitivity (composition) of 4-term chain-homotopy equivalences (`A ≃_h B → B ≃_h C → A ≃_h C`)
via `hA = hA₁ + g₁ ∘ hB₂ ∘ f₁` and `hC = hC₂ + f₂ ∘ hB₁ ∘ g₂`. -/
def ChainHomotopyEquiv4.trans {R : Type*} [CommRing R] {A B C : ChainComplex4 R}
    (E1 : ChainHomotopyEquiv4 A B) (E2 : ChainHomotopyEquiv4 B C) :
    ChainHomotopyEquiv4 A C where
  f0 := E2.f0.comp E1.f0
  f1 := E2.f1.comp E1.f1
  f2 := E2.f2.comp E1.f2
  f3 := E2.f3.comp E1.f3
  g0 := E1.g0.comp E2.g0
  g1 := E1.g1.comp E2.g1
  g2 := E1.g2.comp E2.g2
  g3 := E1.g3.comp E2.g3
  f_comm0 := by rw [← LinearMap.comp_assoc, E2.f_comm0, LinearMap.comp_assoc, E1.f_comm0]; rfl
  f_comm1 := by rw [← LinearMap.comp_assoc, E2.f_comm1, LinearMap.comp_assoc, E1.f_comm1]; rfl
  f_comm2 := by rw [← LinearMap.comp_assoc, E2.f_comm2, LinearMap.comp_assoc, E1.f_comm2]; rfl
  g_comm0 := by rw [← LinearMap.comp_assoc, E1.g_comm0, LinearMap.comp_assoc, E2.g_comm0]; rfl
  g_comm1 := by rw [← LinearMap.comp_assoc, E1.g_comm1, LinearMap.comp_assoc, E2.g_comm1]; rfl
  g_comm2 := by rw [← LinearMap.comp_assoc, E1.g_comm2, LinearMap.comp_assoc, E2.g_comm2]; rfl
  hC1 := E1.hC1 + (E1.g0.comp E2.hC1).comp E1.f1
  hC2 := E1.hC2 + (E1.g1.comp E2.hC2).comp E1.f2
  hC3 := E1.hC3 + (E1.g2.comp E2.hC3).comp E1.f3
  hD1 := E2.hD1 + (E2.f0.comp E1.hD1).comp E2.g1
  hD2 := E2.hD2 + (E2.f1.comp E1.hD2).comp E2.g2
  hD3 := E2.hD3 + (E2.f2.comp E1.hD3).comp E2.g3
  gf0 := by
    apply LinearMap.ext; intro x
    have h2 := LinearMap.ext_iff.mp E2.gf0 (E1.f0 x)
    have h1 := LinearMap.ext_iff.mp E1.gf0 x
    have hfc0 := LinearMap.ext_iff.mp E1.f_comm0 x
    dsimp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at h1 h2 hfc0 ⊢
    rw [← hfc0]
    have h2g := congrArg E1.g0 h2
    rw [map_add] at h2g
    calc
      E1.g0 (E2.g0 (E2.f0 (E1.f0 x))) +
          (E1.hC1 (A.d0 x) + E1.g0 (E2.hC1 (B.d0 (E1.f0 x))))
        = (E1.g0 (E2.g0 (E2.f0 (E1.f0 x))) + E1.g0 (E2.hC1 (B.d0 (E1.f0 x)))) +
            E1.hC1 (A.d0 x) := by abel
      _ = E1.g0 (E1.f0 x) + E1.hC1 (A.d0 x) := by rw [h2g]
      _ = x := h1
  gf1 := by
    apply LinearMap.ext; intro x
    have h2 := LinearMap.ext_iff.mp E2.gf1 (E1.f1 x)
    have h1 := LinearMap.ext_iff.mp E1.gf1 x
    have hgc0 := LinearMap.ext_iff.mp E1.g_comm0 (E2.hC1 (E1.f1 x))
    have hfc1 := LinearMap.ext_iff.mp E1.f_comm1 x
    dsimp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at h1 h2 hgc0 hfc1 ⊢
    rw [map_add A.d0, hgc0, ← hfc1]
    have h2g := congrArg E1.g1 h2
    rw [map_add, map_add] at h2g
    calc
      E1.g1 (E2.g1 (E2.f1 (E1.f1 x))) +
          ((A.d0 (E1.hC1 x) + E1.g1 (B.d0 (E2.hC1 (E1.f1 x)))) +
           (E1.hC2 (A.d1 x) + E1.g1 (E2.hC2 (B.d1 (E1.f1 x)))))
        = (E1.g1 (E2.g1 (E2.f1 (E1.f1 x))) +
            (E1.g1 (B.d0 (E2.hC1 (E1.f1 x))) + E1.g1 (E2.hC2 (B.d1 (E1.f1 x))))) +
            (A.d0 (E1.hC1 x) + E1.hC2 (A.d1 x)) := by abel
      _ = E1.g1 (E1.f1 x) + (A.d0 (E1.hC1 x) + E1.hC2 (A.d1 x)) := by rw [h2g]
      _ = x := h1
  gf2 := by
    apply LinearMap.ext; intro x
    have h2 := LinearMap.ext_iff.mp E2.gf2 (E1.f2 x)
    have h1 := LinearMap.ext_iff.mp E1.gf2 x
    have hgc1 := LinearMap.ext_iff.mp E1.g_comm1 (E2.hC2 (E1.f2 x))
    have hfc2 := LinearMap.ext_iff.mp E1.f_comm2 x
    dsimp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at h1 h2 hgc1 hfc2 ⊢
    rw [map_add A.d1, hgc1, ← hfc2]
    have h2g := congrArg E1.g2 h2
    rw [map_add, map_add] at h2g
    calc
      E1.g2 (E2.g2 (E2.f2 (E1.f2 x))) +
          ((A.d1 (E1.hC2 x) + E1.g2 (B.d1 (E2.hC2 (E1.f2 x)))) +
           (E1.hC3 (A.d2 x) + E1.g2 (E2.hC3 (B.d2 (E1.f2 x)))))
        = (E1.g2 (E2.g2 (E2.f2 (E1.f2 x))) +
            (E1.g2 (B.d1 (E2.hC2 (E1.f2 x))) + E1.g2 (E2.hC3 (B.d2 (E1.f2 x))))) +
            (A.d1 (E1.hC2 x) + E1.hC3 (A.d2 x)) := by abel
      _ = E1.g2 (E1.f2 x) + (A.d1 (E1.hC2 x) + E1.hC3 (A.d2 x)) := by rw [h2g]
      _ = x := h1
  gf3 := by
    apply LinearMap.ext; intro x
    have h2 := LinearMap.ext_iff.mp E2.gf3 (E1.f3 x)
    have h1 := LinearMap.ext_iff.mp E1.gf3 x
    have hgc2 := LinearMap.ext_iff.mp E1.g_comm2 (E2.hC3 (E1.f3 x))
    dsimp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at h1 h2 hgc2 ⊢
    rw [map_add A.d2, hgc2]
    have h2g := congrArg E1.g3 h2
    rw [map_add] at h2g
    calc
      E1.g3 (E2.g3 (E2.f3 (E1.f3 x))) +
          (A.d2 (E1.hC3 x) + E1.g3 (B.d2 (E2.hC3 (E1.f3 x))))
        = (E1.g3 (E2.g3 (E2.f3 (E1.f3 x))) + E1.g3 (B.d2 (E2.hC3 (E1.f3 x)))) +
            A.d2 (E1.hC3 x) := by abel
      _ = E1.g3 (E1.f3 x) + A.d2 (E1.hC3 x) := by rw [h2g]
      _ = x := h1
  fg0 := by
    apply LinearMap.ext; intro x
    have h1 := LinearMap.ext_iff.mp E1.fg0 (E2.g0 x)
    have h2 := LinearMap.ext_iff.mp E2.fg0 x
    have hgc0 := LinearMap.ext_iff.mp E2.g_comm0 x
    dsimp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at h1 h2 hgc0 ⊢
    rw [← hgc0]
    have h1f := congrArg E2.f0 h1
    rw [map_add] at h1f
    calc
      E2.f0 (E1.f0 (E1.g0 (E2.g0 x))) +
          (E2.hD1 (C.d0 x) + E2.f0 (E1.hD1 (B.d0 (E2.g0 x))))
        = (E2.f0 (E1.f0 (E1.g0 (E2.g0 x))) + E2.f0 (E1.hD1 (B.d0 (E2.g0 x)))) +
            E2.hD1 (C.d0 x) := by abel
      _ = E2.f0 (E2.g0 x) + E2.hD1 (C.d0 x) := by rw [h1f]
      _ = x := h2
  fg1 := by
    apply LinearMap.ext; intro x
    have h1 := LinearMap.ext_iff.mp E1.fg1 (E2.g1 x)
    have h2 := LinearMap.ext_iff.mp E2.fg1 x
    have hfc0 := LinearMap.ext_iff.mp E2.f_comm0 (E1.hD1 (E2.g1 x))
    have hgc1 := LinearMap.ext_iff.mp E2.g_comm1 x
    dsimp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at h1 h2 hfc0 hgc1 ⊢
    rw [map_add C.d0, hfc0, ← hgc1]
    have h1f := congrArg E2.f1 h1
    rw [map_add, map_add] at h1f
    calc
      E2.f1 (E1.f1 (E1.g1 (E2.g1 x))) +
          ((C.d0 (E2.hD1 x) + E2.f1 (B.d0 (E1.hD1 (E2.g1 x)))) +
           (E2.hD2 (C.d1 x) + E2.f1 (E1.hD2 (B.d1 (E2.g1 x)))))
        = (E2.f1 (E1.f1 (E1.g1 (E2.g1 x))) +
            (E2.f1 (B.d0 (E1.hD1 (E2.g1 x))) + E2.f1 (E1.hD2 (B.d1 (E2.g1 x))))) +
            (C.d0 (E2.hD1 x) + E2.hD2 (C.d1 x)) := by abel
      _ = E2.f1 (E2.g1 x) + (C.d0 (E2.hD1 x) + E2.hD2 (C.d1 x)) := by rw [h1f]
      _ = x := h2
  fg2 := by
    apply LinearMap.ext; intro x
    have h1 := LinearMap.ext_iff.mp E1.fg2 (E2.g2 x)
    have h2 := LinearMap.ext_iff.mp E2.fg2 x
    have hfc1 := LinearMap.ext_iff.mp E2.f_comm1 (E1.hD2 (E2.g2 x))
    have hgc2 := LinearMap.ext_iff.mp E2.g_comm2 x
    dsimp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at h1 h2 hfc1 hgc2 ⊢
    rw [map_add C.d1, hfc1, ← hgc2]
    have h1f := congrArg E2.f2 h1
    rw [map_add, map_add] at h1f
    calc
      E2.f2 (E1.f2 (E1.g2 (E2.g2 x))) +
          ((C.d1 (E2.hD2 x) + E2.f2 (B.d1 (E1.hD2 (E2.g2 x)))) +
           (E2.hD3 (C.d2 x) + E2.f2 (E1.hD3 (B.d2 (E2.g2 x)))))
        = (E2.f2 (E1.f2 (E1.g2 (E2.g2 x))) +
            (E2.f2 (B.d1 (E1.hD2 (E2.g2 x))) + E2.f2 (E1.hD3 (B.d2 (E2.g2 x))))) +
            (C.d1 (E2.hD2 x) + E2.hD3 (C.d2 x)) := by abel
      _ = E2.f2 (E2.g2 x) + (C.d1 (E2.hD2 x) + E2.hD3 (C.d2 x)) := by rw [h1f]
      _ = x := h2
  fg3 := by
    apply LinearMap.ext; intro x
    have h1 := LinearMap.ext_iff.mp E1.fg3 (E2.g3 x)
    have h2 := LinearMap.ext_iff.mp E2.fg3 x
    have hfc2 := LinearMap.ext_iff.mp E2.f_comm2 (E1.hD3 (E2.g3 x))
    dsimp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at h1 h2 hfc2 ⊢
    rw [map_add C.d2, hfc2]
    have h1f := congrArg E2.f3 h1
    rw [map_add] at h1f
    calc
      E2.f3 (E1.f3 (E1.g3 (E2.g3 x))) +
          (C.d2 (E2.hD3 x) + E2.f3 (B.d2 (E1.hD3 (E2.g3 x))))
        = (E2.f3 (E1.f3 (E1.g3 (E2.g3 x))) + E2.f3 (B.d2 (E1.hD3 (E2.g3 x)))) +
            C.d2 (E2.hD3 x) := by abel
      _ = E2.f3 (E2.g3 x) + C.d2 (E2.hD3 x) := by rw [h1f]
      _ = x := h2
/-- Induced `R`-linear degree-`0` cohomology isomorphism `H⁰(C) ≃ₗ[R] H⁰(D)`. -/
def ChainHomotopyEquiv4.H0LinearEquiv {R : Type*} [CommRing R] {C D : ChainComplex4 R}
    (E : ChainHomotopyEquiv4 C D) : C.H0 ≃ₗ[R] D.H0 where
  toFun z := ⟨E.f0 z.1, by
    rw [LinearMap.mem_ker]
    have h := LinearMap.ext_iff.mp E.f_comm0 z.1
    dsimp only [LinearMap.comp_apply] at h
    rw [h, LinearMap.mem_ker.mp z.2, map_zero]⟩
  map_add' z₁ z₂ := Subtype.ext (map_add E.f0 z₁.1 z₂.1)
  map_smul' r z := Subtype.ext (map_smul E.f0 r z.1)
  invFun w := ⟨E.g0 w.1, by
    rw [LinearMap.mem_ker]
    have h := LinearMap.ext_iff.mp E.g_comm0 w.1
    dsimp only [LinearMap.comp_apply] at h
    rw [h, LinearMap.mem_ker.mp w.2, map_zero]⟩
  left_inv z := by
    apply Subtype.ext
    have h := LinearMap.ext_iff.mp E.gf0 z.1
    dsimp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at h
    rw [LinearMap.mem_ker.mp z.2, map_zero, add_zero] at h
    exact h
  right_inv w := by
    apply Subtype.ext
    have h := LinearMap.ext_iff.mp E.fg0 w.1
    dsimp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at h
    rw [LinearMap.mem_ker.mp w.2, map_zero, add_zero] at h
    exact h

/-- Induced `R`-linear degree-`1` cohomology isomorphism `H¹(C) ≃ₗ[R] H¹(D)`. -/
def ChainHomotopyEquiv4.H1LinearEquiv {R : Type*} [CommRing R] {C D : ChainComplex4 R}
    (E : ChainHomotopyEquiv4 C D) : C.H1 ≃ₗ[R] D.H1 := by
  let fKer : LinearMap.ker C.d1 →ₗ[R] LinearMap.ker D.d1 :=
    { toFun := fun z => ⟨E.f1 z.1, by
        rw [LinearMap.mem_ker]
        have h := LinearMap.ext_iff.mp E.f_comm1 z.1
        dsimp only [LinearMap.comp_apply] at h
        rw [h, LinearMap.mem_ker.mp z.2, map_zero]⟩
      map_add' := fun z₁ z₂ => Subtype.ext (map_add E.f1 z₁.1 z₂.1)
      map_smul' := fun r z => Subtype.ext (map_smul E.f1 r z.1) }
  let gKer : LinearMap.ker D.d1 →ₗ[R] LinearMap.ker C.d1 :=
    { toFun := fun w => ⟨E.g1 w.1, by
        rw [LinearMap.mem_ker]
        have h := LinearMap.ext_iff.mp E.g_comm1 w.1
        dsimp only [LinearMap.comp_apply] at h
        rw [h, LinearMap.mem_ker.mp w.2, map_zero]⟩
      map_add' := fun w₁ w₂ => Subtype.ext (map_add E.g1 w₁.1 w₂.1)
      map_smul' := fun r w => Subtype.ext (map_smul E.g1 r w.1) }
  have hfB : C.B1Submodule ≤ D.B1Submodule.comap fKer := by
    rintro z ⟨u, hu⟩
    change E.f1 z.1 ∈ LinearMap.range D.d0
    refine ⟨E.f0 u, ?_⟩
    have h := LinearMap.ext_iff.mp E.f_comm0 u
    dsimp only [LinearMap.comp_apply] at h
    rw [h, hu]
    rfl
  have hgB : D.B1Submodule ≤ C.B1Submodule.comap gKer := by
    rintro w ⟨v, hv⟩
    change E.g1 w.1 ∈ LinearMap.range C.d0
    refine ⟨E.g0 v, ?_⟩
    have h := LinearMap.ext_iff.mp E.g_comm0 v
    dsimp only [LinearMap.comp_apply] at h
    rw [h, hv]
    rfl
  refine LinearEquiv.ofLinearMap
    (Submodule.mapQ C.B1Submodule D.B1Submodule fKer hfB)
    (Submodule.mapQ D.B1Submodule C.B1Submodule gKer hgB) ?_ ?_
  · apply LinearMap.ext; intro q
    refine Quotient.inductionOn' q (fun w => ?_)
    change Submodule.Quotient.mk (fKer (gKer w)) = Submodule.Quotient.mk w
    rw [Submodule.Quotient.eq]
    change E.f1 (E.g1 w.1) - w.1 ∈ LinearMap.range D.d0
    have h := LinearMap.ext_iff.mp E.fg1 w.1
    dsimp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at h
    rw [LinearMap.mem_ker.mp w.2, map_zero, add_zero] at h
    refine ⟨-E.hD1 w.1, ?_⟩
    calc
      D.d0 (-E.hD1 w.1) = -D.d0 (E.hD1 w.1) := map_neg D.d0 _
      _ = E.f1 (E.g1 w.1) - (E.f1 (E.g1 w.1) + D.d0 (E.hD1 w.1)) := by abel
      _ = E.f1 (E.g1 w.1) - w.1 := by rw [h]
  · apply LinearMap.ext; intro q
    refine Quotient.inductionOn' q (fun z => ?_)
    change Submodule.Quotient.mk (gKer (fKer z)) = Submodule.Quotient.mk z
    rw [Submodule.Quotient.eq]
    change E.g1 (E.f1 z.1) - z.1 ∈ LinearMap.range C.d0
    have h := LinearMap.ext_iff.mp E.gf1 z.1
    dsimp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at h
    rw [LinearMap.mem_ker.mp z.2, map_zero, add_zero] at h
    refine ⟨-E.hC1 z.1, ?_⟩
    calc
      C.d0 (-E.hC1 z.1) = -C.d0 (E.hC1 z.1) := map_neg C.d0 _
      _ = E.g1 (E.f1 z.1) - (E.g1 (E.f1 z.1) + C.d0 (E.hC1 z.1)) := by abel
      _ = E.g1 (E.f1 z.1) - z.1 := by rw [h]

/-- Induced `R`-linear degree-`2` cohomology isomorphism `H²(C) ≃ₗ[R] H²(D)`. -/
def ChainHomotopyEquiv4.H2LinearEquiv {R : Type*} [CommRing R] {C D : ChainComplex4 R}
    (E : ChainHomotopyEquiv4 C D) : C.H2 ≃ₗ[R] D.H2 := by
  let fKer : LinearMap.ker C.d2 →ₗ[R] LinearMap.ker D.d2 :=
    { toFun := fun z => ⟨E.f2 z.1, by
        rw [LinearMap.mem_ker]
        have h := LinearMap.ext_iff.mp E.f_comm2 z.1
        dsimp only [LinearMap.comp_apply] at h
        rw [h, LinearMap.mem_ker.mp z.2, map_zero]⟩
      map_add' := fun z₁ z₂ => Subtype.ext (map_add E.f2 z₁.1 z₂.1)
      map_smul' := fun r z => Subtype.ext (map_smul E.f2 r z.1) }
  let gKer : LinearMap.ker D.d2 →ₗ[R] LinearMap.ker C.d2 :=
    { toFun := fun w => ⟨E.g2 w.1, by
        rw [LinearMap.mem_ker]
        have h := LinearMap.ext_iff.mp E.g_comm2 w.1
        dsimp only [LinearMap.comp_apply] at h
        rw [h, LinearMap.mem_ker.mp w.2, map_zero]⟩
      map_add' := fun w₁ w₂ => Subtype.ext (map_add E.g2 w₁.1 w₂.1)
      map_smul' := fun r w => Subtype.ext (map_smul E.g2 r w.1) }
  have hfB : C.B2Submodule ≤ D.B2Submodule.comap fKer := by
    rintro z ⟨u, hu⟩
    change E.f2 z.1 ∈ LinearMap.range D.d1
    refine ⟨E.f1 u, ?_⟩
    have h := LinearMap.ext_iff.mp E.f_comm1 u
    dsimp only [LinearMap.comp_apply] at h
    rw [h, hu]
    rfl
  have hgB : D.B2Submodule ≤ C.B2Submodule.comap gKer := by
    rintro w ⟨v, hv⟩
    change E.g2 w.1 ∈ LinearMap.range C.d1
    refine ⟨E.g1 v, ?_⟩
    have h := LinearMap.ext_iff.mp E.g_comm1 v
    dsimp only [LinearMap.comp_apply] at h
    rw [h, hv]
    rfl
  refine LinearEquiv.ofLinearMap
    (Submodule.mapQ C.B2Submodule D.B2Submodule fKer hfB)
    (Submodule.mapQ D.B2Submodule C.B2Submodule gKer hgB) ?_ ?_
  · apply LinearMap.ext; intro q
    refine Quotient.inductionOn' q (fun w => ?_)
    change Submodule.Quotient.mk (fKer (gKer w)) = Submodule.Quotient.mk w
    rw [Submodule.Quotient.eq]
    change E.f2 (E.g2 w.1) - w.1 ∈ LinearMap.range D.d1
    have h := LinearMap.ext_iff.mp E.fg2 w.1
    dsimp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at h
    rw [LinearMap.mem_ker.mp w.2, map_zero, add_zero] at h
    refine ⟨-E.hD2 w.1, ?_⟩
    calc
      D.d1 (-E.hD2 w.1) = -D.d1 (E.hD2 w.1) := map_neg D.d1 _
      _ = E.f2 (E.g2 w.1) - (E.f2 (E.g2 w.1) + D.d1 (E.hD2 w.1)) := by abel
      _ = E.f2 (E.g2 w.1) - w.1 := by rw [h]
  · apply LinearMap.ext; intro q
    refine Quotient.inductionOn' q (fun z => ?_)
    change Submodule.Quotient.mk (gKer (fKer z)) = Submodule.Quotient.mk z
    rw [Submodule.Quotient.eq]
    change E.g2 (E.f2 z.1) - z.1 ∈ LinearMap.range C.d1
    have h := LinearMap.ext_iff.mp E.gf2 z.1
    dsimp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at h
    rw [LinearMap.mem_ker.mp z.2, map_zero, add_zero] at h
    refine ⟨-E.hC2 z.1, ?_⟩
    calc
      C.d1 (-E.hC2 z.1) = -C.d1 (E.hC2 z.1) := map_neg C.d1 _
      _ = E.g2 (E.f2 z.1) - (E.g2 (E.f2 z.1) + C.d1 (E.hC2 z.1)) := by abel
      _ = E.g2 (E.f2 z.1) - z.1 := by rw [h]

/-- Induced `R`-linear degree-`3` cohomology isomorphism `H³(C) ≃ₗ[R] H³(D)`. -/
def ChainHomotopyEquiv4.H3LinearEquiv {R : Type*} [CommRing R] {C D : ChainComplex4 R}
    (E : ChainHomotopyEquiv4 C D) : C.H3 ≃ₗ[R] D.H3 := by
  have hfB : LinearMap.range C.d2 ≤ (LinearMap.range D.d2).comap E.f3 := by
    rintro z ⟨u, rfl⟩
    refine ⟨E.f2 u, ?_⟩
    have h := LinearMap.ext_iff.mp E.f_comm2 u
    dsimp only [LinearMap.comp_apply] at h
    exact h
  have hgB : LinearMap.range D.d2 ≤ (LinearMap.range C.d2).comap E.g3 := by
    rintro w ⟨v, rfl⟩
    refine ⟨E.g2 v, ?_⟩
    have h := LinearMap.ext_iff.mp E.g_comm2 v
    dsimp only [LinearMap.comp_apply] at h
    exact h
  refine LinearEquiv.ofLinearMap
    (Submodule.mapQ (LinearMap.range C.d2) (LinearMap.range D.d2) E.f3 hfB)
    (Submodule.mapQ (LinearMap.range D.d2) (LinearMap.range C.d2) E.g3 hgB) ?_ ?_
  · apply LinearMap.ext; intro q
    refine Quotient.inductionOn' q (fun w => ?_)
    change Submodule.Quotient.mk (E.f3 (E.g3 w)) = Submodule.Quotient.mk w
    rw [Submodule.Quotient.eq]
    have h := LinearMap.ext_iff.mp E.fg3 w
    dsimp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at h
    refine ⟨-E.hD3 w, ?_⟩
    calc
      D.d2 (-E.hD3 w) = -D.d2 (E.hD3 w) := map_neg D.d2 _
      _ = E.f3 (E.g3 w) - (E.f3 (E.g3 w) + D.d2 (E.hD3 w)) := by abel
      _ = E.f3 (E.g3 w) - w := by rw [h]
  · apply LinearMap.ext; intro q
    refine Quotient.inductionOn' q (fun z => ?_)
    change Submodule.Quotient.mk (E.g3 (E.f3 z)) = Submodule.Quotient.mk z
    rw [Submodule.Quotient.eq]
    have h := LinearMap.ext_iff.mp E.gf3 z
    dsimp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at h
    refine ⟨-E.hC3 z, ?_⟩
    calc
      C.d2 (-E.hC3 z) = -C.d2 (E.hC3 z) := map_neg C.d2 _
      _ = E.g3 (E.f3 z) - (E.g3 (E.f3 z) + C.d2 (E.hC3 z)) := by abel
      _ = E.g3 (E.f3 z) - z := by rw [h]

/-- Middle-slot disk-cup insertion `(id ⊗ 1 ⊗ id) : PlanarTwoCircles R →ₗ[R] PlanarThreeCircles R`,
inserting the unit `1 ∈ QuadExt R h t` on the inner Reidemeister-II bigon circle (slot `1`) inside
the `(1, 0, 1)` smoothing of a 3-crossing braid. -/
def planarCupMidMap (R : Type*) [CommRing R] :
    PlanarTwoCircles R →ₗ[R] PlanarThreeCircles R where
  toFun T i j k := if j.1 = 0 then T i k else 0
  map_add' T₁ T₂ := by
    ext i j k
    fin_cases j <;> simp
  map_smul' r T := by
    ext i j k
    fin_cases j <;> simp

/-- Middle-slot disk-cap evaluation `(id ⊗ ε ⊗ id) : PlanarThreeCircles R →ₗ[R] PlanarTwoCircles R`,
extracting the `X`-coordinate (`j = 1`) on the inner Reidemeister-II bigon circle (slot `1`). -/
def planarCapMidMap (R : Type*) [CommRing R] :
    PlanarThreeCircles R →ₗ[R] PlanarTwoCircles R where
  toFun W i k := W i 1 k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **Unimodular Middle-Bigon Delooping & Saddle-Split Identities on `PlanarThreeCircles R`**:
over *every* commutative ring `R` and parameters `h, t ∈ R`, `planarCupMidMap R` (`1` on slot `1`)
and `planarCapMidMap R` (`ε` on slot `1`) satisfy:
1. `m₁₂ ∘ cupMid = id` and `m₀₁ ∘ cupMid = id`,
2. `capMid ∘ Δ₀ = id` and `capMid ∘ Δ₁ = id`,
3. `capMid ∘ cupMid = 0`, and
4. Unimodular direct-sum decompositions of `PlanarThreeCircles R`:
   `Δ₀ ∘ capMid + cupMid ∘ m₁₂ ∘ (id - Δ₀ ∘ capMid) = id` and
   `Δ₁ ∘ capMid + cupMid ∘ m₀₁ ∘ (id - Δ₁ ∘ capMid) = id`. -/
theorem planar_middle_bigon_identities {R : Type*} [CommRing R] (h t : R) :
    (planarMerge12 h t).comp (planarCupMidMap R) = LinearMap.id ∧
      (planarMerge01 h t).comp (planarCupMidMap R) = LinearMap.id ∧
      (planarCapMidMap R).comp (planarSplit0 h t) = LinearMap.id ∧
      (planarCapMidMap R).comp (planarSplit1 h t) = LinearMap.id ∧
      (planarCapMidMap R).comp (planarCupMidMap R) = 0 ∧
      (planarSplit0 h t).comp (planarCapMidMap R) +
          ((planarCupMidMap R).comp (planarMerge12 h t)).comp
            (LinearMap.id - (planarSplit0 h t).comp (planarCapMidMap R)) =
        LinearMap.id ∧
      (planarSplit1 h t).comp (planarCapMidMap R) +
          ((planarCupMidMap R).comp (planarMerge01 h t)).comp
            (LinearMap.id - (planarSplit1 h t).comp (planarCapMidMap R)) =
        LinearMap.id := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply LinearMap.ext; intro T; funext i k
    fin_cases i <;> fin_cases k <;>
      simp [planarMerge12, planarCupMidMap, planarMergeMap, quadCoordMap]
  · apply LinearMap.ext; intro T; funext i k
    fin_cases i <;> fin_cases k <;>
      simp [planarMerge01, planarCupMidMap, planarMergeMap, quadCoordMap]
  · apply LinearMap.ext; intro T; funext i k
    fin_cases i <;> fin_cases k <;>
      simp [planarCapMidMap, planarSplit0, planarSplitMap]
  · apply LinearMap.ext; intro T; funext i k
    fin_cases i <;> fin_cases k <;>
      simp [planarCapMidMap, planarSplit1, planarSplitMap]
  · apply LinearMap.ext; intro T; funext i k
    simp [planarCapMidMap, planarCupMidMap]
  · apply LinearMap.ext; intro W; funext i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [planarSplit0, planarCapMidMap, planarCupMidMap, planarMerge12,
        planarSplitMap, planarMergeMap, quadCoordMap]
  · apply LinearMap.ext; intro W; funext i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [planarSplit1, planarCapMidMap, planarCupMidMap, planarMerge01,
        planarSplitMap, planarMergeMap, quadCoordMap]

/-- Unified 3-crossing positive-braid 4-term deformed `(h, t)` cube complex parameterized by
`(mA, mB, sA, mBigon)` satisfying `m ∘ mA = m ∘ mB` and `mBigon ∘ sA = Δ ∘ m`:
- `(mA, mB, sA, mBigon) = (m₀₁, m₁₂, Δ₀, m₁₂)` yields the left braid `σ₁ σ₂ σ₁`, and
- `(mA, mB, sA, mBigon) = (m₁₂, m₀₁, Δ₁, m₀₁)` yields the right braid `σ₂ σ₁ σ₂`. -/
abbrev reidemeister3ParamComplex4 {R : Type*} [CommRing R] (h t : R)
    (mA mB : PlanarThreeCircles R →ₗ[R] PlanarTwoCircles R)
    (sA : PlanarTwoCircles R →ₗ[R] PlanarThreeCircles R)
    (mBigon : PlanarThreeCircles R →ₗ[R] PlanarTwoCircles R)
    (hassoc : (planarMergeMap h t).comp mA = (planarMergeMap h t).comp mB)
    (hfrob : mBigon.comp sA = (planarSplitMap h t).comp (planarMergeMap h t)) :
    ChainComplex4 R where
  C0 := PlanarThreeCircles R
  C1 := PlanarTwoCircles R × (PlanarTwoCircles R × PlanarTwoCircles R)
  C2 := QuadExt R h t × (PlanarThreeCircles R × QuadExt R h t)
  C3 := PlanarTwoCircles R
  d0 := mA.prod (mB.prod mA)
  d1 :=
    let p1 := LinearMap.fst R (PlanarTwoCircles R) (PlanarTwoCircles R × PlanarTwoCircles R)
    let p23 := LinearMap.snd R (PlanarTwoCircles R) (PlanarTwoCircles R × PlanarTwoCircles R)
    let p2 := (LinearMap.fst R (PlanarTwoCircles R) (PlanarTwoCircles R)).comp p23
    let p3 := (LinearMap.snd R (PlanarTwoCircles R) (PlanarTwoCircles R)).comp p23
    let m := planarMergeMap h t
    ((-m.comp p1) + m.comp p2).prod
      (((-sA.comp p1) + sA.comp p3).prod ((-m.comp p2) + m.comp p3))
  d2 :=
    let q1 := LinearMap.fst R (QuadExt R h t) (PlanarThreeCircles R × QuadExt R h t)
    let q23 := LinearMap.snd R (QuadExt R h t) (PlanarThreeCircles R × QuadExt R h t)
    let qw := (LinearMap.fst R (PlanarThreeCircles R) (QuadExt R h t)).comp q23
    let q2 := (LinearMap.snd R (PlanarThreeCircles R) (QuadExt R h t)).comp q23
    let s := planarSplitMap h t
    (s.comp q1 - mBigon.comp qw) + s.comp q2
  d1_comp_d0 := by
    apply LinearMap.ext; intro W
    have ha := LinearMap.ext_iff.mp hassoc W
    dsimp only [LinearMap.comp_apply] at ha
    apply Prod.ext
    · change -planarMergeMap h t (mA W) + planarMergeMap h t (mB W) = 0
      rw [ha, neg_add_cancel]
    · apply Prod.ext
      · change -sA (mA W) + sA (mA W) = 0
        exact neg_add_cancel _
      · change -planarMergeMap h t (mB W) + planarMergeMap h t (mA W) = 0
        rw [ha, neg_add_cancel]
  d2_comp_d1 := by
    apply LinearMap.ext; intro u
    rcases u with ⟨u1, u2, u3⟩
    have hf1 := LinearMap.ext_iff.mp hfrob u1
    have hf3 := LinearMap.ext_iff.mp hfrob u3
    dsimp only [LinearMap.comp_apply] at hf1 hf3
    change (planarSplitMap h t (-planarMergeMap h t u1 + planarMergeMap h t u2) -
        mBigon (-sA u1 + sA u3)) +
      planarSplitMap h t (-planarMergeMap h t u2 + planarMergeMap h t u3) = 0
    rw [map_add, map_neg, map_add, map_neg, map_add, map_neg, hf1, hf3]
    abel

/-- Bigon-eliminated 3-term reduced complex associated to `reidemeister3ParamComplex4`:
`PlanarThreeCircles R →[(mA, mB)] PlanarTwoCircles R × PlanarTwoCircles R →[(-m+m, m-m)]
QuadExt R h t × QuadExt R h t → 0`. -/
abbrev reidemeister3ParamReduced4 {R : Type*} [CommRing R] (h t : R)
    (mA mB : PlanarThreeCircles R →ₗ[R] PlanarTwoCircles R)
    (hassoc : (planarMergeMap h t).comp mA = (planarMergeMap h t).comp mB) :
    ChainComplex4 R where
  C0 := PlanarThreeCircles R
  C1 := PlanarTwoCircles R × PlanarTwoCircles R
  C2 := QuadExt R h t × QuadExt R h t
  C3 := Unit
  d0 := mA.prod mB
  d1 :=
    let p1 := LinearMap.fst R (PlanarTwoCircles R) (PlanarTwoCircles R)
    let p2 := LinearMap.snd R (PlanarTwoCircles R) (PlanarTwoCircles R)
    let m := planarMergeMap h t
    ((-m.comp p1) + m.comp p2).prod (m.comp p1 - m.comp p2)
  d2 := 0
  d1_comp_d0 := by
    apply LinearMap.ext; intro W
    have ha := LinearMap.ext_iff.mp hassoc W
    dsimp only [LinearMap.comp_apply] at ha
    apply Prod.ext
    · change -planarMergeMap h t (mA W) + planarMergeMap h t (mB W) = 0
      rw [ha, neg_add_cancel]
    · change planarMergeMap h t (mA W) - planarMergeMap h t (mB W) = 0
      rw [ha, sub_self]
  d2_comp_d1 := LinearMap.zero_comp _

/-- **General Division-Free Two-Step Gaussian Elimination SDR for 3-Crossing Positive Braids**:
simultaneously eliminates the `(1, 1, 1)` vertex (`C3`) against the `1_bigon` summand of
`(1, 0, 1)` and the `(0, 0, 1)` vertex against the `X_bigon` summand of `(1, 0, 1)`, yielding a
strict strong deformation retraction (`f ∘ g = id`, `hD = 0`) over *every* commutative ring `R`. -/
def reidemeister3Param_sdr {R : Type*} [CommRing R] (h t : R)
    (mA mB : PlanarThreeCircles R →ₗ[R] PlanarTwoCircles R)
    (sA : PlanarTwoCircles R →ₗ[R] PlanarThreeCircles R)
    (mBigon : PlanarThreeCircles R →ₗ[R] PlanarTwoCircles R)
    (hassoc : (planarMergeMap h t).comp mA = (planarMergeMap h t).comp mB)
    (hfrob : mBigon.comp sA = (planarSplitMap h t).comp (planarMergeMap h t))
    (hcup : mBigon.comp (planarCupMidMap R) = LinearMap.id)
    (hcap_s : (planarCapMidMap R).comp sA = LinearMap.id)
    (hcap_cup : (planarCapMidMap R).comp (planarCupMidMap R) = 0)
    (hdecomp : sA.comp (planarCapMidMap R) +
        ((planarCupMidMap R).comp mBigon).comp
          (LinearMap.id - sA.comp (planarCapMidMap R)) = LinearMap.id) :
    ChainHomotopyEquiv4
      (reidemeister3ParamComplex4 h t mA mB sA mBigon hassoc hfrob)
      (reidemeister3ParamReduced4 h t mA mB hassoc) where
  f0 := LinearMap.id
  f1 :=
    let p1 := LinearMap.fst R (PlanarTwoCircles R) (PlanarTwoCircles R × PlanarTwoCircles R)
    let p23 := LinearMap.snd R (PlanarTwoCircles R) (PlanarTwoCircles R × PlanarTwoCircles R)
    let p2 := (LinearMap.fst R (PlanarTwoCircles R) (PlanarTwoCircles R)).comp p23
    p1.prod p2
  f2 :=
    let q1 := LinearMap.fst R (QuadExt R h t) (PlanarThreeCircles R × QuadExt R h t)
    let q23 := LinearMap.snd R (QuadExt R h t) (PlanarThreeCircles R × QuadExt R h t)
    let qw := (LinearMap.fst R (PlanarThreeCircles R) (QuadExt R h t)).comp q23
    let q2 := (LinearMap.snd R (PlanarThreeCircles R) (QuadExt R h t)).comp q23
    q1.prod (q2 - ((planarMergeMap h t).comp (planarCapMidMap R)).comp qw)
  f3 := 0
  g0 := LinearMap.id
  g1 :=
    let r1 := LinearMap.fst R (PlanarTwoCircles R) (PlanarTwoCircles R)
    let r2 := LinearMap.snd R (PlanarTwoCircles R) (PlanarTwoCircles R)
    r1.prod (r2.prod r1)
  g2 :=
    let z1 := LinearMap.fst R (QuadExt R h t) (QuadExt R h t)
    let z2 := LinearMap.snd R (QuadExt R h t) (QuadExt R h t)
    let s := planarSplitMap h t
    z1.prod (((planarCupMidMap R).comp (s.comp z1 + s.comp z2)).prod z2)
  g3 := 0
  f_comm0 := by apply LinearMap.ext; intro _; rfl
  f_comm1 := by
    apply LinearMap.ext; intro u
    rcases u with ⟨u1, u2, u3⟩
    have hc1 := LinearMap.ext_iff.mp hcap_s u1
    have hc3 := LinearMap.ext_iff.mp hcap_s u3
    dsimp only [LinearMap.comp_apply, LinearMap.id_apply] at hc1 hc3
    apply Prod.ext
    · rfl
    · change planarMergeMap h t u1 - planarMergeMap h t u2 =
        (-planarMergeMap h t u2 + planarMergeMap h t u3) -
          planarMergeMap h t (planarCapMidMap R (-sA u1 + sA u3))
      rw [map_add, map_neg, hc1, hc3, map_add, map_neg]
      abel
  f_comm2 := by apply LinearMap.ext; intro _; rfl
  g_comm0 := by apply LinearMap.ext; intro _; rfl
  g_comm1 := by
    apply LinearMap.ext; intro u
    rcases u with ⟨u1, u2⟩
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · change -sA u1 + sA u1 = planarCupMidMap R
          (planarSplitMap h t (-planarMergeMap h t u1 + planarMergeMap h t u2) +
            planarSplitMap h t (planarMergeMap h t u1 - planarMergeMap h t u2))
        have hsum : (-planarMergeMap h t u1 + planarMergeMap h t u2) +
            (planarMergeMap h t u1 - planarMergeMap h t u2) = 0 := by abel
        rw [neg_add_cancel, ← map_add (planarSplitMap h t), hsum, map_zero, map_zero]
      · change -planarMergeMap h t u2 + planarMergeMap h t u1 =
          planarMergeMap h t u1 - planarMergeMap h t u2
        abel
  g_comm2 := by
    apply LinearMap.ext; intro z
    rcases z with ⟨z1, z2⟩
    have hc := LinearMap.ext_iff.mp hcup (planarSplitMap h t z1 + planarSplitMap h t z2)
    dsimp only [LinearMap.comp_apply, LinearMap.id_apply] at hc
    change (planarSplitMap h t z1 -
        mBigon (planarCupMidMap R (planarSplitMap h t z1 + planarSplitMap h t z2))) +
      planarSplitMap h t z2 = 0
    rw [hc]
    abel
  hC1 := 0
  hC2 :=
    let q23 := LinearMap.snd R (QuadExt R h t) (PlanarThreeCircles R × QuadExt R h t)
    let qw := (LinearMap.fst R (PlanarThreeCircles R) (QuadExt R h t)).comp q23
    (0 : _ →ₗ[R] PlanarTwoCircles R).prod
      ((0 : _ →ₗ[R] PlanarTwoCircles R).prod ((planarCapMidMap R).comp qw))
  hC3 :=
    (0 : PlanarTwoCircles R →ₗ[R] QuadExt R h t).prod
      ((-(planarCupMidMap R)).prod (0 : PlanarTwoCircles R →ₗ[R] QuadExt R h t))
  hD1 := 0
  hD2 := 0
  hD3 := 0
  gf0 := by apply LinearMap.ext; intro x; change x + 0 = x; exact add_zero x
  gf1 := by
    apply LinearMap.ext; intro u
    rcases u with ⟨u1, u2, u3⟩
    have hc1 := LinearMap.ext_iff.mp hcap_s u1
    have hc3 := LinearMap.ext_iff.mp hcap_s u3
    dsimp only [LinearMap.comp_apply, LinearMap.id_apply] at hc1 hc3
    apply Prod.ext
    · simp [reidemeister3ParamComplex4]
    · apply Prod.ext
      · simp [reidemeister3ParamComplex4]
      · simp [reidemeister3ParamComplex4, hc1, hc3]
  gf2 := by
    apply LinearMap.ext; intro q
    rcases q with ⟨y1, w, y2⟩
    apply Prod.ext
    · change y1 + ((-planarMergeMap h t 0 + planarMergeMap h t 0) + 0) = y1
      simp
    · apply Prod.ext
      · have hf := LinearMap.ext_iff.mp hfrob (planarCapMidMap R w)
        have hd := LinearMap.ext_iff.mp hdecomp w
        dsimp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
          LinearMap.id_apply] at hf hd
        change planarCupMidMap R
            (planarSplitMap h t y1 +
              planarSplitMap h t (y2 - planarMergeMap h t (planarCapMidMap R w))) +
          ((-sA 0 + sA (planarCapMidMap R w)) +
            (-(planarCupMidMap R
              ((planarSplitMap h t y1 - mBigon w) + planarSplitMap h t y2)))) = w
        rw [map_zero, neg_zero, zero_add, map_sub (planarSplitMap h t), ← hf]
        repeat rw [map_add (planarCupMidMap R)]
        repeat rw [map_sub (planarCupMidMap R)]
        calc
          (planarCupMidMap R (planarSplitMap h t y1) +
              (planarCupMidMap R (planarSplitMap h t y2) -
                planarCupMidMap R (mBigon (sA (planarCapMidMap R w))))) +
            (sA (planarCapMidMap R w) +
              (-((planarCupMidMap R (planarSplitMap h t y1) -
                  planarCupMidMap R (mBigon w)) +
                planarCupMidMap R (planarSplitMap h t y2))))
            = sA (planarCapMidMap R w) +
                (planarCupMidMap R (mBigon w) -
                  planarCupMidMap R (mBigon (sA (planarCapMidMap R w)))) := by abel
          _ = sA (planarCapMidMap R w) +
                planarCupMidMap R (mBigon (w - sA (planarCapMidMap R w))) := by
              rw [← map_sub (planarCupMidMap R), ← map_sub mBigon]
          _ = w := hd
      · change (y2 - planarMergeMap h t (planarCapMidMap R w)) +
          ((-planarMergeMap h t 0 + planarMergeMap h t (planarCapMidMap R w)) + 0) = y2
        rw [map_zero, neg_zero, zero_add, add_zero, sub_add_cancel]
  gf3 := by
    apply LinearMap.ext; intro z
    have hc := LinearMap.ext_iff.mp hcup z
    dsimp only [LinearMap.comp_apply, LinearMap.id_apply] at hc
    change 0 + ((planarSplitMap h t 0 - mBigon (-planarCupMidMap R z)) +
      planarSplitMap h t 0) = z
    rw [zero_add, map_zero, zero_sub, add_zero, map_neg, neg_neg, hc]
  fg0 := by apply LinearMap.ext; intro x; change x + 0 = x; exact add_zero x
  fg1 := by
    apply LinearMap.ext; intro u
    rcases u with ⟨u1, u2⟩
    apply Prod.ext <;> simp
  fg2 := by
    apply LinearMap.ext; intro z
    rcases z with ⟨z1, z2⟩
    have hcc : ∀ y, planarCapMidMap R (planarCupMidMap R y) = 0 :=
      fun y => by simpa using LinearMap.ext_iff.mp hcap_cup y
    apply Prod.ext
    · simp [reidemeister3ParamReduced4]
    · simp [reidemeister3ParamReduced4, hcc]
  fg3 := by apply LinearMap.ext; intro u; cases u; rfl

/-- 3-crossing positive left-braid (`σ₁ σ₂ σ₁`) deformed `(h, t)` Khovanov / Bar-Natan cube
complex over `QuadExt R h t`. -/
abbrev reidemeister3LeftComplex4 (R : Type*) [CommRing R] (h t : R) : ChainComplex4 R :=
  reidemeister3ParamComplex4 h t (planarMerge01 h t) (planarMerge12 h t)
    (planarSplit0 h t) (planarMerge12 h t)
    (planar_frobenius_2d_cube_faces h t).1
    (planar_frobenius_2d_cube_faces h t).2.2.2.1

/-- 3-crossing positive right-braid (`σ₂ σ₁ σ₂`) deformed `(h, t)` Khovanov / Bar-Natan cube
complex over `QuadExt R h t`. -/
abbrev reidemeister3RightComplex4 (R : Type*) [CommRing R] (h t : R) : ChainComplex4 R :=
  reidemeister3ParamComplex4 h t (planarMerge12 h t) (planarMerge01 h t)
    (planarSplit1 h t) (planarMerge01 h t)
    (planar_frobenius_2d_cube_faces h t).1.symm
    (planar_frobenius_2d_cube_faces h t).2.2.2.2

/-- Bigon-eliminated reduced complex for `σ₁ σ₂ σ₁`. -/
abbrev reidemeister3LeftReduced4 (R : Type*) [CommRing R] (h t : R) : ChainComplex4 R :=
  reidemeister3ParamReduced4 h t (planarMerge01 h t) (planarMerge12 h t)
    (planar_frobenius_2d_cube_faces h t).1

/-- Bigon-eliminated reduced complex for `σ₂ σ₁ σ₂`. -/
abbrev reidemeister3RightReduced4 (R : Type*) [CommRing R] (h t : R) : ChainComplex4 R :=
  reidemeister3ParamReduced4 h t (planarMerge12 h t) (planarMerge01 h t)
    (planar_frobenius_2d_cube_faces h t).1.symm

/-- Explicit strong deformation retraction of `reidemeister3LeftComplex4 R h t` (`σ₁ σ₂ σ₁`) onto
`reidemeister3LeftReduced4 R h t`. -/
def reidemeister3Left_sdr {R : Type*} [CommRing R] (h t : R) :
    ChainHomotopyEquiv4 (reidemeister3LeftComplex4 R h t) (reidemeister3LeftReduced4 R h t) :=
  let hid := planar_middle_bigon_identities h t
  reidemeister3Param_sdr h t (planarMerge01 h t) (planarMerge12 h t)
    (planarSplit0 h t) (planarMerge12 h t)
    (planar_frobenius_2d_cube_faces h t).1
    (planar_frobenius_2d_cube_faces h t).2.2.2.1
    hid.1 hid.2.2.1 hid.2.2.2.2.1 hid.2.2.2.2.2.1

/-- Explicit strong deformation retraction of `reidemeister3RightComplex4 R h t` (`σ₂ σ₁ σ₂`) onto
`reidemeister3RightReduced4 R h t`. -/
def reidemeister3Right_sdr {R : Type*} [CommRing R] (h t : R) :
    ChainHomotopyEquiv4 (reidemeister3RightComplex4 R h t) (reidemeister3RightReduced4 R h t) :=
  let hid := planar_middle_bigon_identities h t
  reidemeister3Param_sdr h t (planarMerge12 h t) (planarMerge01 h t)
    (planarSplit1 h t) (planarMerge01 h t)
    (planar_frobenius_2d_cube_faces h t).1.symm
    (planar_frobenius_2d_cube_faces h t).2.2.2.2
    hid.2.1 hid.2.2.2.1 hid.2.2.2.2.1 hid.2.2.2.2.2.2

/-- Strict chain isomorphism (`hC = 0`, `hD = 0`) between `reidemeister3LeftReduced4 R h t` and
`reidemeister3RightReduced4 R h t` induced by swapping the two surviving weight-`1` and weight-`2`
factors (`(u₁, u₂) ↦ (u₂, u₁)` and `(z₁, z₂) ↦ (z₂, z₁)`). -/
def reidemeister3Reduced_swapEquiv {R : Type*} [CommRing R] (h t : R) :
    ChainHomotopyEquiv4 (reidemeister3LeftReduced4 R h t) (reidemeister3RightReduced4 R h t) :=
  let swap1 : (PlanarTwoCircles R × PlanarTwoCircles R) →ₗ[R]
      (PlanarTwoCircles R × PlanarTwoCircles R) :=
    (LinearMap.snd R _ _).prod (LinearMap.fst R _ _)
  let swap2 : (QuadExt R h t × QuadExt R h t) →ₗ[R] (QuadExt R h t × QuadExt R h t) :=
    (LinearMap.snd R _ _).prod (LinearMap.fst R _ _)
  { f0 := LinearMap.id
    f1 := swap1
    f2 := swap2
    f3 := LinearMap.id
    g0 := LinearMap.id
    g1 := swap1
    g2 := swap2
    g3 := LinearMap.id
    f_comm0 := by apply LinearMap.ext; intro _; rfl
    f_comm1 := by
      apply LinearMap.ext; intro u
      rcases u with ⟨u1, u2⟩
      apply Prod.ext
      · change -planarMergeMap h t u2 + planarMergeMap h t u1 =
          planarMergeMap h t u1 - planarMergeMap h t u2
        abel
      · change planarMergeMap h t u2 - planarMergeMap h t u1 =
          -planarMergeMap h t u1 + planarMergeMap h t u2
        abel
    f_comm2 := by apply LinearMap.ext; intro _; rfl
    g_comm0 := by apply LinearMap.ext; intro _; rfl
    g_comm1 := by
      apply LinearMap.ext; intro u
      rcases u with ⟨u1, u2⟩
      apply Prod.ext
      · change -planarMergeMap h t u2 + planarMergeMap h t u1 =
          planarMergeMap h t u1 - planarMergeMap h t u2
        abel
      · change planarMergeMap h t u2 - planarMergeMap h t u1 =
          -planarMergeMap h t u1 + planarMergeMap h t u2
        abel
    g_comm2 := by apply LinearMap.ext; intro _; rfl
    hC1 := 0
    hC2 := 0
    hC3 := 0
    hD1 := 0
    hD2 := 0
    hD3 := 0
    gf0 := by apply LinearMap.ext; intro x; exact add_zero x
    gf1 := by apply LinearMap.ext; intro u; rcases u with ⟨u1, u2⟩; apply Prod.ext <;> simp [swap1]
    gf2 := by apply LinearMap.ext; intro z; rcases z with ⟨z1, z2⟩; apply Prod.ext <;> simp [swap2]
    gf3 := by apply LinearMap.ext; intro u; cases u; rfl
    fg0 := by apply LinearMap.ext; intro x; exact add_zero x
    fg1 := by apply LinearMap.ext; intro u; rcases u with ⟨u1, u2⟩; apply Prod.ext <;> simp [swap1]
    fg2 := by apply LinearMap.ext; intro z; rcases z with ⟨z1, z2⟩; apply Prod.ext <;> simp [swap2]
    fg3 := by apply LinearMap.ext; intro u; cases u; rfl }

/-- **Division-Free 3-Crossing Deformed `(h, t)` Reidemeister-III Chain-Homotopy Equivalence**:
over *every* commutative ring `R` and arbitrary Frobenius deformation parameters `(h, t) ∈ R × R`
(covering ordinary Khovanov `(0, 0)`, Lee `(0, 1)`, and general Bar-Natan `(h, t)` simultaneously,
with zero division by `2`), the 3-crossing braid complexes `reidemeister3LeftComplex4 R h t`
(`σ₁ σ₂ σ₁`) and `reidemeister3RightComplex4 R h t` (`σ₂ σ₁ σ₂`) are explicitly chain-homotopy
equivalent. -/
def reidemeister3_chainHomotopyEquiv {R : Type*} [CommRing R] (h t : R) :
    ChainHomotopyEquiv4
      (reidemeister3LeftComplex4 R h t) (reidemeister3RightComplex4 R h t) :=
  ((reidemeister3Left_sdr h t).trans (reidemeister3Reduced_swapEquiv h t)).trans
    (reidemeister3Right_sdr h t).symm

/-- **Induced `R`-Linear Cohomology Isomorphisms Across All Four Degrees (`H⁰, H¹, H², H³`)
for Deformed `(h, t)` Reidemeister III**:
`reidemeister3_chainHomotopyEquiv h t` induces `R`-linear isomorphisms between the cohomologies of
`σ₁ σ₂ σ₁` and `σ₂ σ₁ σ₂` in every cohomological degree `0, 1, 2, 3`. -/
def reidemeister3_cohomologyLinearEquivs {R : Type*} [CommRing R] (h t : R) :
    ((reidemeister3LeftComplex4 R h t).H0 ≃ₗ[R] (reidemeister3RightComplex4 R h t).H0) ×
      ((reidemeister3LeftComplex4 R h t).H1 ≃ₗ[R] (reidemeister3RightComplex4 R h t).H1) ×
      ((reidemeister3LeftComplex4 R h t).H2 ≃ₗ[R] (reidemeister3RightComplex4 R h t).H2) ×
      ((reidemeister3LeftComplex4 R h t).H3 ≃ₗ[R] (reidemeister3RightComplex4 R h t).H3) :=
  let E := reidemeister3_chainHomotopyEquiv h t
  (E.H0LinearEquiv, E.H1LinearEquiv, E.H2LinearEquiv, E.H3LinearEquiv)

end Reidemeister3Invariance
/-! ## Section 2: Pair-of-Pants Current-Algebra Primitives & Graded Cokernel Leading-Derivative Injectivity (`X-positive.tex` §10.5) -/

section PantsCurrentsAndGradedCokernel

/-- Chevalley basis indices `{E, F, H}` of `𝔰𝔩₂` (`[H, E] = 2 E`, `[H, F] = -2 F`, `[E, F] = H`). -/
inductive Sl2Gen
  | E
  | F
  | H
  deriving DecidableEq

/-- **Order-One Current Generation & Injectivity of `μ : M^{G₀} → Hom(𝔰𝔩₂, M)`
(`X-positive.tex` §10.5 Lemma `lem:positive-pants`, lines 841–843 & 1018–1020)**:
in any `2`-torsion-free additive group `M` (`∀ x : M, (2 : ℤ) • x = 0 → x = 0`) carrying current
operators `Y : ℕ → Sl2Gen → (M →+ M)` satisfying the positive `𝔰𝔩₂[u]` bracket relations
`[H₁, E_l] = 2 E_{l+1}`, `[H₁, F_l] = -2 F_{l+1}`, `[E₁, F_l] = H_{l+1}` (`l ≥ 1`) and
`M^P = 0` (`(∀ l g, Y l g v = 0) → v = 0`):
1. Any `G₀`-invariant `w : M` (`∀ g, Y 0 g w = 0`) killed by all order-`1` currents
   (`∀ g, Y 1 g w = 0`) is killed by **all** currents `Y l g` (`∀ l g`) and equals `0`, and
2. For any `G₀`-invariant subgroup `MG0 : AddSubgroup M` (`∀ w ∈ MG0, ∀ g, Y 0 g w = 0`), the
   order-`1` adjoint evaluation `w ↦ (g ↦ Y 1 g w.1)` is **injective**. -/
theorem order_one_current_map_injective_on_invariants {M : Type*} [AddCommGroup M]
    (h2_free : ∀ x : M, (2 : ℤ) • x = 0 → x = 0)
    (Y : ℕ → Sl2Gen → (M →+ M))
    (hbrE : ∀ l : ℕ, 1 ≤ l → ∀ v : M,
      Y 1 .H (Y l .E v) - Y l .E (Y 1 .H v) = (2 : ℤ) • Y (l + 1) .E v)
    (hbrF : ∀ l : ℕ, 1 ≤ l → ∀ v : M,
      Y 1 .H (Y l .F v) - Y l .F (Y 1 .H v) = -((2 : ℤ) • Y (l + 1) .F v))
    (hbrH : ∀ l : ℕ, 1 ≤ l → ∀ v : M,
      Y 1 .E (Y l .F v) - Y l .F (Y 1 .E v) = Y (l + 1) .H v)
    (hMP : ∀ v : M, (∀ l : ℕ, ∀ g : Sl2Gen, Y l g v = 0) → v = 0) :
    (∀ w : M, (∀ g : Sl2Gen, Y 0 g w = 0) → (∀ g : Sl2Gen, Y 1 g w = 0) →
        (∀ l : ℕ, ∀ g : Sl2Gen, Y l g w = 0) ∧ w = 0) ∧
      (∀ (MG0 : AddSubgroup M), (∀ w ∈ MG0, ∀ g : Sl2Gen, Y 0 g w = 0) →
        Function.Injective (fun (w : MG0) (g : Sl2Gen) => Y 1 g w.1)) := by
  have hall_vanish : ∀ w : M, (∀ g : Sl2Gen, Y 0 g w = 0) → (∀ g : Sl2Gen, Y 1 g w = 0) →
      ∀ l : ℕ, ∀ g : Sl2Gen, Y l g w = 0 := by
    intro w h0 h1 l
    induction l with
    | zero => exact h0
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · exact h1
      · intro g
        cases g with
        | E =>
          have h := hbrE k hk w
          rw [ih .E, map_zero, h1 .H, map_zero, sub_self] at h
          exact h2_free _ h.symm
        | F =>
          have h := hbrF k hk w
          rw [ih .F, map_zero, h1 .H, map_zero, sub_self] at h
          exact h2_free _ (neg_eq_zero.mp h.symm)
        | H =>
          have h := hbrH k hk w
          rw [ih .F, map_zero, h1 .E, map_zero, sub_self] at h
          exact h.symm
  refine ⟨fun w h0 h1 => ⟨hall_vanish w h0 h1, hMP w (hall_vanish w h0 h1)⟩, ?_⟩
  intro MG0 hMG0 w₁ w₂ hEq
  apply Subtype.ext
  have hdiff_mem : w₁.1 - w₂.1 ∈ MG0 := MG0.sub_mem w₁.2 w₂.2
  have h0 : ∀ g : Sl2Gen, Y 0 g (w₁.1 - w₂.1) = 0 := hMG0 _ hdiff_mem
  have h1 : ∀ g : Sl2Gen, Y 1 g (w₁.1 - w₂.1) = 0 := by
    intro g
    rw [map_sub, sub_eq_zero]
    exact congrFun hEq g
  exact sub_eq_zero.mp (hMP (w₁.1 - w₂.1) (hall_vanish _ h0 h1))

/-- **Formal-Primitive Current Relation Vanishing (`X-positive.tex` §10.5 Lemma
`lem:positive-current`, lines 834–841)**:
when `dM : M →+ M` is injective (established by `current_translation_injective`),
1. For every `y ∈ Set.range dM`, the preimage `u = dM⁻¹(y)` is uniquely determined, and
2. For any positive-degree current relation `D` on the formal-primitive extension `M ⊕ k·s`
   (`∂ s = w`, `D s ∈ M`) satisfying `dM D_s = D_w - comm_D_s` with `D_w = 0` and `comm_D_s = 0`
   (by induction on current order), **`D_s = 0`**. -/
theorem formal_primitive_relation_vanishes {M : Type*} [AddCommGroup M]
    (dM : M →+ M) (hdM_inj : Function.Injective dM) :
    (∀ u₁ u₂ y : M, dM u₁ = y → dM u₂ = y → u₁ = u₂) ∧
      (∀ D_s D_w comm_D_s : M, dM D_s = D_w - comm_D_s → D_w = 0 → comm_D_s = 0 → D_s = 0) := by
  refine ⟨fun u₁ u₂ y h1 h2 => hdM_inj (h1.trans h2.symm), ?_⟩
  intro D_s D_w comm_D_s hrel hDw hcomm
  apply hdM_inj
  rw [hrel, hDw, hcomm, sub_self, map_zero]

/-- **Invariant Primitive Recovery from Split Formal-Primitive Extension (`X-positive.tex` §10.5
Lemma `lem:positive-current`, lines 855–862)**:
let `dM : M →+ M` be `G₀`-equivariant (`[Y 0 α, dM] = 0`) and satisfy
`[Y (l + 1) α, dM] = (l + 1) • Y l α` (`l : ℕ`) with `M^P = 0`. Let `w ∈ M^{G₀}`
(`∀ α, Y 0 α w = 0`), and suppose vanishing of `H¹(P, M)` splits the formal-primitive extension
`0 → M → M ⊕ k·s → k → 0` via a `P`-invariant lift `s - w'` (`w' ∈ M`), so that:
- `∀ α, Y 0 α w' = 0` (`w' ∈ M^{G₀}`), and
- `∀ l α, Y (l + 1) α w - dM (Y (l + 1) α w') = (l + 1) • Y l α w'`
  (substituting `Y_ext r α s = Y r α w'` into `[Y_ext (l + 1) α, ∂_ext] s = (l + 1) • Y_ext l α s`).
Then **`∀ l α, Y l α (w - dM w') = 0`** and **`w = dM w'`**. -/
theorem invariant_primitive_from_split_extension {M ι : Type*} [AddCommGroup M]
    (dM : M →+ M) (Y : ℕ → ι → (M →+ M))
    (hG0_comm : ∀ α : ι, ∀ v : M, Y 0 α (dM v) = dM (Y 0 α v))
    (hcomm : ∀ l : ℕ, ∀ α : ι, ∀ v : M,
      Y (l + 1) α (dM v) - dM (Y (l + 1) α v) = (l + 1) • Y l α v)
    (hMP : ∀ v : M, (∀ l : ℕ, ∀ α : ι, Y l α v = 0) → v = 0)
    {w w' : M}
    (hw_inv : ∀ α : ι, Y 0 α w = 0)
    (hw'_inv : ∀ α : ι, Y 0 α w' = 0)
    (hsplit : ∀ l : ℕ, ∀ α : ι,
      Y (l + 1) α w - dM (Y (l + 1) α w') = (l + 1) • Y l α w') :
    (∀ l : ℕ, ∀ α : ι, Y l α (w - dM w') = 0) ∧ w = dM w' := by
  have hall : ∀ l : ℕ, ∀ α : ι, Y l α (w - dM w') = 0 := by
    intro l α
    cases l with
    | zero =>
      rw [map_sub, hw_inv α, hG0_comm α w', hw'_inv α, map_zero, sub_self]
    | succ k =>
      have hs := hsplit k α
      have hc := hcomm k α w'
      rw [map_sub]
      calc
        Y (k + 1) α w - Y (k + 1) α (dM w')
          = (Y (k + 1) α w - dM (Y (k + 1) α w')) -
              (Y (k + 1) α (dM w') - dM (Y (k + 1) α w')) := by abel
        _ = (k + 1) • Y k α w' - (k + 1) • Y k α w' := by rw [hs, hc]
        _ = 0 := sub_self _
  exact ⟨hall, sub_eq_zero.mp (hMP (w - dM w') hall)⟩

/-- **Adjoint Multiplicity Space Intersection Identity (`X-positive.tex` §10.5 Lemma
`lem:positive-pants`, Eq. line 1041)**:
proves the exact equality
`μ(M_{j+2}^{G₀}) ∩ ∂_M(Hom_{G₀}(𝔰𝔩₂, M_j)) = ∂_M(μ(M_{j+1}^{G₀}))`
on `G₀`-equivariant multiplicity maps `ι → M`:
- `(⊇)` follows from `[Y 1 α, ∂_M] u = Y 0 α u = 0` (`Y 1 α (∂_M u) = ∂_M (Y 1 α u)`) on
  `u ∈ MG0_mid`, and
- `(⊆)` uses the invariant-primitive property (`lem:positive-current` part 2) to write
  `w = ∂_M u` with `u ∈ MG0_mid` whenever each `Y 1 α w` lies in `im ∂_M`, and then commutes
  `Y 1 α` past `∂_M` on `u`. -/
theorem adjoint_multiplicity_intersection_eq {M ι : Type*} [AddCommGroup M]
    (dM : M →+ M) (Y0 Y1 : ι → (M →+ M))
    (hcomm1 : ∀ α : ι, ∀ v : M, Y1 α (dM v) - dM (Y1 α v) = Y0 α v)
    (MG0_mid MG0_top : Set M)
    (HomG0_low : Set (ι → M))
    (hmid_inv : ∀ u ∈ MG0_mid, ∀ α : ι, Y0 α u = 0)
    (hdM_inv : ∀ u ∈ MG0_mid, dM u ∈ MG0_top)
    (hmu_hom : ∀ u ∈ MG0_mid, (fun α => Y1 α u) ∈ HomG0_low)
    (hprim : ∀ w ∈ MG0_top, (∀ α : ι, ∃ x : M, dM x = Y1 α w) →
      ∃ u ∈ MG0_mid, dM u = w) :
    ({f : ι → M | ∃ w ∈ MG0_top, ∀ α : ι, f α = Y1 α w} ∩
        {f : ι → M | ∃ g ∈ HomG0_low, ∀ α : ι, f α = dM (g α)}) =
      {f : ι → M | ∃ u ∈ MG0_mid, ∀ α : ι, f α = dM (Y1 α u)} := by
  ext f
  constructor
  · rintro ⟨⟨w, hw_mem, hfw⟩, ⟨g, _, hfg⟩⟩
    have hdiv : ∀ α : ι, ∃ x : M, dM x = Y1 α w := fun α =>
      ⟨g α, (hfg α).symm.trans (hfw α)⟩
    obtain ⟨u, hu_mem, hdu⟩ := hprim w hw_mem hdiv
    refine ⟨u, hu_mem, fun α => ?_⟩
    rw [hfw α, ← hdu]
    have hc := hcomm1 α u
    rw [hmid_inv u hu_mem α, sub_eq_zero] at hc
    exact hc
  · rintro ⟨u, hu_mem, hfu⟩
    have hcomm_u : ∀ α : ι, Y1 α (dM u) = dM (Y1 α u) := by
      intro α
      have hc := hcomm1 α u
      rw [hmid_inv u hu_mem α, sub_eq_zero] at hc
      exact hc
    refine ⟨⟨dM u, hdM_inv u hu_mem, fun α => (hfu α).trans (hcomm_u α).symm⟩,
      ⟨fun α => Y1 α u, hmu_hom u hu_mem, hfu⟩⟩

/-- **Exclusion of Two-Weight Drops in `coker B` Under Injectivity of the Connecting Maps `K_r`
(`X-positive.tex` §10.5 Eq. `(eq:positive-graded-cokernel)`, lines 1022–1031)**:
let `B_hom r : M r →+ N_out r` be the constant-holonomy graded spine map at internal weight `r`,
and let `K r : AddMonoidHom.ker (B_hom (r + 1)) →+ (N_out r ⧸ (B_hom r).range)` be the one-step
weight-drop connecting map, assumed **injective** for all `r ≥ j + 1`. For any weight-supported
chain `m : ∀ r : ℕ, M r` (with `m r = 0` for `r > j + d + 1`) and filtered spine output
`Bm : ∀ r : ℕ, N_out r` satisfying:
1. Top-symbol compatibility: whenever `∀ s > r, m s = 0`, `Bm r = B_hom r (m r)`,
2. Subleading connecting law: whenever `∀ s > r + 1, m s = 0` and
   `hm : m (r + 1) ∈ AddMonoidHom.ker (B_hom (r + 1))`,
   `QuotientAddGroup.mk (Bm r) = K r ⟨m (r + 1), hm⟩`, and
3. Filtration bound `Bm r = 0` for all `r ≥ j + 1` (`Bm ∈ F'_j`),
we have **`∀ r ≥ j + 2, m r = 0`**, **`m (j + 1) ∈ AddMonoidHom.ker (B_hom (j + 1))`**, and
**`QuotientAddGroup.mk (Bm j) = K j ⟨m (j + 1), _⟩`** — proving Eq. `(eq:positive-graded-cokernel)`
(`gr_j coker B = coker B_j / im K_j`). -/
theorem no_two_weight_drop_of_connecting_injective
    {M N_out : ℕ → Type*} [∀ r, AddCommGroup (M r)] [∀ r, AddCommGroup (N_out r)]
    (B_hom : ∀ r : ℕ, M r →+ N_out r)
    (K : ∀ r : ℕ, AddMonoidHom.ker (B_hom (r + 1)) →+ (N_out r ⧸ (B_hom r).range))
    (j : ℕ)
    (hK_inj : ∀ r : ℕ, j + 1 ≤ r → Function.Injective (K r))
    (m : ∀ r : ℕ, M r) (Bm : ∀ r : ℕ, N_out r)
    (htop : ∀ r : ℕ, (∀ s : ℕ, r < s → m s = 0) → Bm r = B_hom r (m r))
    (hconn : ∀ r : ℕ, (∀ s : ℕ, r + 1 < s → m s = 0) →
      ∀ hm : m (r + 1) ∈ AddMonoidHom.ker (B_hom (r + 1)),
        (QuotientAddGroup.mk (Bm r) : N_out r ⧸ (B_hom r).range) = K r ⟨m (r + 1), hm⟩)
    (hvanish : ∀ r : ℕ, j + 1 ≤ r → Bm r = 0) :
    ∀ d : ℕ, (∀ s : ℕ, j + d + 1 < s → m s = 0) →
      (∀ r : ℕ, j + 2 ≤ r → m r = 0) ∧
        ∃ hm : m (j + 1) ∈ AddMonoidHom.ker (B_hom (j + 1)),
          (QuotientAddGroup.mk (Bm j) : N_out j ⧸ (B_hom j).range) =
            K j ⟨m (j + 1), hm⟩ := by
  intro d
  induction d with
  | zero =>
    intro hsupp
    have hge2 : ∀ r : ℕ, j + 2 ≤ r → m r = 0 := fun r hr => hsupp r (by omega)
    have hBm_top : Bm (j + 1) = B_hom (j + 1) (m (j + 1)) :=
      htop (j + 1) (fun s hs => hsupp s (by omega))
    have hm_ker : m (j + 1) ∈ AddMonoidHom.ker (B_hom (j + 1)) := by
      rw [AddMonoidHom.mem_ker, ← hBm_top]
      exact hvanish (j + 1) (le_refl _)
    refine ⟨hge2, hm_ker, hconn j (fun s hs => hsupp s (by omega)) hm_ker⟩
  | succ k ih =>
    intro hsupp
    have hidx : j + (k + 1) + 1 = (j + k + 1) + 1 := by omega
    rw [hidx] at hsupp
    have htop_k : Bm ((j + k + 1) + 1) = B_hom ((j + k + 1) + 1) (m ((j + k + 1) + 1)) :=
      htop ((j + k + 1) + 1) hsupp
    have hm_ker_k : m ((j + k + 1) + 1) ∈ AddMonoidHom.ker (B_hom ((j + k + 1) + 1)) := by
      rw [AddMonoidHom.mem_ker, ← htop_k]
      exact hvanish ((j + k + 1) + 1) (by omega)
    have hconn_k := hconn (j + k + 1) (fun s hs => hsupp s hs) hm_ker_k
    rw [hvanish (j + k + 1) (by omega), QuotientAddGroup.mk_zero] at hconn_k
    have hzero_sub : (⟨m ((j + k + 1) + 1), hm_ker_k⟩ :
        AddMonoidHom.ker (B_hom ((j + k + 1) + 1))) = 0 :=
      hK_inj (j + k + 1) (by omega) (by rw [← hconn_k, map_zero])
    have hm_top_zero : m ((j + k + 1) + 1) = 0 := congrArg Subtype.val hzero_sub
    refine ih (fun s hs => ?_)
    rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hs) with heq | hgt
    · rw [← heq]
      exact hm_top_zero
    · exact hsupp s hgt

/-- Induced leading-derivative homomorphism `(C_j ⧸ K_j.range) →+ (C_{j+1} ⧸ K_{j+1}.range)` on
the successive graded cokernel quotients of Eq. `(eq:positive-graded-cokernel)`. -/
def leadingDerivGradedCokernel {I1 I2 C1 C2 : Type*}
    [AddCommGroup I1] [AddCommGroup I2] [AddCommGroup C1] [AddCommGroup C2]
    (dI : I1 →+ I2) (dC : C1 →+ C2)
    (K1 : I1 →+ C1) (K2 : I2 →+ C2)
    (hcomm : dC.comp K1 = K2.comp dI) :
    (C1 ⧸ K1.range) →+ (C2 ⧸ K2.range) :=
  QuotientAddGroup.map K1.range K2.range dC (by
    rintro _ ⟨u, rfl⟩
    change dC (K1 u) ∈ K2.range
    have hc := AddMonoidHom.ext_iff.mp hcomm u
    dsimp only [AddMonoidHom.comp_apply] at hc
    exact ⟨dI u, hc.symm⟩)

/-- **Injectivity of the Leading Derivative on `gr_j coker B = coker B_j / im K_j`
(`X-positive.tex` §10.5 Lemma `lem:positive-pants`, lines 1033–1053)**:
whenever `dC : C1 →+ C2` (`∂_M : coker B_j → coker B_{j+1}`) is injective,
`dC ∘ K1 = K2 ∘ dI` (`[Y₁, ∂_M] = Y₀ = 0` on invariants), and every invariant class whose
connecting image lies in `im dC` has an invariant primitive (`∀ w : I2, K2 w ∈ dC.range →
w ∈ dI.range`), the induced leading derivative
`leadingDerivGradedCokernel : (C1 ⧸ K1.range) →+ (C2 ⧸ K2.range)` is **injective**. -/
theorem graded_cokernel_leading_derivative_injective
    {I1 I2 C1 C2 : Type*}
    [AddCommGroup I1] [AddCommGroup I2] [AddCommGroup C1] [AddCommGroup C2]
    (dI : I1 →+ I2) (dC : C1 →+ C2)
    (K1 : I1 →+ C1) (K2 : I2 →+ C2)
    (hcomm : dC.comp K1 = K2.comp dI)
    (hdC_inj : Function.Injective dC)
    (hdiv : ∀ w : I2, K2 w ∈ dC.range → w ∈ dI.range) :
    Function.Injective (leadingDerivGradedCokernel dI dC K1 K2 hcomm) := by
  rw [← AddMonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro q
  refine QuotientAddGroup.induction_on q (fun c hc => ?_)
  rw [AddMonoidHom.mem_ker] at hc
  change QuotientAddGroup.mk (dC c) = (0 : C2 ⧸ K2.range) at hc
  rw [QuotientAddGroup.eq_zero_iff] at hc
  rcases hc with ⟨w, hw⟩
  have hw_range : K2 w ∈ dC.range := ⟨c, hw.symm⟩
  obtain ⟨u, rfl⟩ := hdiv w hw_range
  have hcomm_u := AddMonoidHom.ext_iff.mp hcomm u
  dsimp only [AddMonoidHom.comp_apply] at hcomm_u
  rw [← hcomm_u] at hw
  have hc_eq : c = K1 u := hdC_inj hw.symm
  rw [AddSubgroup.mem_bot, QuotientAddGroup.eq_zero_iff]
  exact ⟨u, hc_eq.symm⟩

/-- **Global Injectivity Across an Exhaustive Bounded-Below Weight Filtration
(`X-positive.tex` §10.5 Lemma `lem:positive-pants`, lines 1051–1055)**:
let `F : ℕ → AddSubgroup H` be an exhaustive increasing weight filtration (`F j ≤ F (j + 1)`,
`∀ x : H, ∃ j, x ∈ F j`) and `dH : H →+ H` a weight-raising connection (`∀ j, ∀ x ∈ F j,
dH x ∈ F (j + 1)`) such that:
1. `dH` is injective on `F 0` (`∀ x ∈ F 0, dH x = 0 → x = 0`), and
2. `dH` induces an injective associated-graded map `(F (j + 1) / F j) → (F (j + 2) / F (j + 1))`
   at every stage `j` (`∀ j, ∀ x ∈ F (j + 1), dH x ∈ F (j + 1) → x ∈ F j`).
Then **`Function.Injective dH`** holds globally on `H`. -/
theorem filtered_connection_injective_of_associated_graded_injective
    {H : Type*} [AddCommGroup H]
    (F : ℕ → AddSubgroup H)
    (hexh : ∀ x : H, ∃ j : ℕ, x ∈ F j)
    (dH : H →+ H)
    (hF0_inj : ∀ x ∈ F 0, dH x = 0 → x = 0)
    (hgr_inj : ∀ j : ℕ, ∀ x ∈ F (j + 1), dH x ∈ F (j + 1) → x ∈ F j) :
    Function.Injective dH := by
  rw [← AddMonoidHom.ker_eq_bot_iff, eq_bot_iff]
  have hstep : ∀ j : ℕ, ∀ x ∈ F j, dH x = 0 → x = 0 := by
    intro j
    induction j with
    | zero => exact hF0_inj
    | succ k ih =>
      intro x hx hdx
      have hdx_mem : dH x ∈ F (k + 1) := by
        rw [hdx]
        exact (F (k + 1)).zero_mem
      exact ih x (hgr_inj k x hx hdx_mem) hdx
  intro x hx
  rw [AddMonoidHom.mem_ker] at hx
  obtain ⟨j, hj⟩ := hexh x
  rw [AddSubgroup.mem_bot]
  exact hstep j x hj hx

end PantsCurrentsAndGradedCokernel

/-! ## Section 3: Genuine Relation-Quotient Charge Torsion (`Γ = B_Σ ⊕ B_{YM}`), Un-Decomposed Two-Recipient Glued Cable `∇`-Comparison, and Concrete `9 × 9` `SL₂(ℤ)` Adjoint Gram Exclusion -/

section QuotientChargeGluedCableAndAdjointGram

/-! ### Subsection 3.1: Actual Relation-Quotient Conserved Charge Group `Γ = B_Σ ⊕ B_{YM}` and Exponent-`2` Torsion (`X-charge.tex` §6.4 Proposition `ch:torsion`) -/

/-- Explicit 4-polygon tuple constructor with `@[simp]` evaluation on `0, 1, 2, 3 : Fin 4`. -/
def mkPoly4 {α : Type*} (p0 p1 p2 p3 : α) (i : Fin 4) : α :=
  if i = 0 then p0 else if i = 1 then p1 else if i = 2 then p2 else p3

@[simp] theorem mkPoly4_0 {α : Type*} (p0 p1 p2 p3 : α) : mkPoly4 p0 p1 p2 p3 0 = p0 := by
  simp [mkPoly4]
@[simp] theorem mkPoly4_1 {α : Type*} (p0 p1 p2 p3 : α) : mkPoly4 p0 p1 p2 p3 1 = p1 := by
  simp [mkPoly4]
@[simp] theorem mkPoly4_2 {α : Type*} (p0 p1 p2 p3 : α) : mkPoly4 p0 p1 p2 p3 2 = p2 := by
  simp [mkPoly4]
@[simp] theorem mkPoly4_3 {α : Type*} (p0 p1 p2 p3 : α) : mkPoly4 p0 p1 p2 p3 3 = p3 := by
  simp [mkPoly4]

private theorem nsmul_mul_right_zero {G : Type*} [AddCommGroup G] (a b : ℕ) {x : G}
    (hx : b • x = 0) : (a * b) • x = 0 := by
  induction a with
  | zero => simp
  | succ k ih => rw [Nat.succ_mul, add_nsmul, ih, hx, add_zero]

private theorem nsmul_add_distrib {G : Type*} [AddCommGroup G] (n : ℕ) (x y : G) :
    n • (x + y) = n • x + n • y := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [succ_nsmul, succ_nsmul, succ_nsmul, ih]
    abel

/-- Even-parity edge-relation lattice `{(2 k, 2 k) | k ∈ ℤ} ≤ ℤ × ℤ` on a connected Heegaard page
(`X-charge.tex` Proposition `ch:torsion`, lines 1143–1150: primitive incidence pairs `(1, 1)` along
the rational relation line realize odd parity and their doubling `(2, 2)` is a sum of actual edge
relations, leaving quotient `ℤ ⊕ (ℤ/2)` with non-trivial free part and `2`-torsion). -/
def HeegaardPageRelSubgroup : AddSubgroup (ℤ × ℤ) :=
  (AddMonoidHom.mk' (fun k : ℤ => (2 * k, 2 * k)) (by
    intro a b; ext <;> simp <;> ring)).range

/-- Single connected Heegaard page charge quotient group `(ℤ × ℤ) ⧸ HeegaardPageRelSubgroup`
(`≅ ℤ ⊕ (ℤ/2)`). -/
abbrev BSigmaPageGroup := (ℤ × ℤ) ⧸ HeegaardPageRelSubgroup

/-- Total Heegaard page charge group `B_Σ = ⨁_{c ∈ Fin 3} BSigmaPageGroup` across the 3 connected
Heegaard pages (`≅ ℤ³ ⊕ (ℤ/2)³`). -/
abbrev BSigmaGroup := Fin 3 → BSigmaPageGroup

/-- Ambient 11-slot bar-parity-matched integer lattice `C0_YM ≤ (Fin 11 → ℤ)` (`X-charge.tex`
Proposition `ch:torsion`, lines 1165–1168), requiring slots matched across the same handle bar to
carry equal mod-`2` parities:
- Bar `03` (`slots 0, 3, 4`): `m 3 ≡ m 0`, `m 4 ≡ m 0` (mod `2`),
- Bar `12` (`slots 5, 6, 9`): `m 6 ≡ m 5`, `m 9 ≡ m 5` (mod `2`),
- Bar `45` (`slots 2, 8, 10`): `m 8 ≡ m 2`, `m 10 ≡ m 2` (mod `2`), and
- Bar `67` (`slots 1, 7`): `m 7 ≡ m 1` (mod `2`). -/
def C0_YM : AddSubgroup (Fin 11 → ℤ) where
  carrier := {m |
    ((m 3 : ℤ) : ZMod 2) = (m 0 : ZMod 2) ∧
      ((m 4 : ℤ) : ZMod 2) = (m 0 : ZMod 2) ∧
      ((m 6 : ℤ) : ZMod 2) = (m 5 : ZMod 2) ∧
      ((m 9 : ℤ) : ZMod 2) = (m 5 : ZMod 2) ∧
      ((m 8 : ℤ) : ZMod 2) = (m 2 : ZMod 2) ∧
      ((m 10 : ℤ) : ZMod 2) = (m 2 : ZMod 2) ∧
      ((m 7 : ℤ) : ZMod 2) = (m 1 : ZMod 2)}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    rcases hx with ⟨h0, h1, h2, h3, h4, h5, h6⟩
    rcases hy with ⟨g0, g1, g2, g3, g4, g5, g6⟩
    exact ⟨by simp [h0, g0], by simp [h1, g1], by simp [h2, g2], by simp [h3, g3],
      by simp [h4, g4], by simp [h5, g5], by simp [h6, g6]⟩
  neg_mem' {x} hx := by
    rcases hx with ⟨h0, h1, h2, h3, h4, h5, h6⟩
    exact ⟨by simp [h0], by simp [h1], by simp [h2], by simp [h3],
      by simp [h4], by simp [h5], by simp [h6]⟩

/-- The 11-slot integer polygon-offset inclusion `J_YM : (Fin 4 → ℤ × ℤ) →+ (Fin 11 → ℤ)` from
the boundary circuit table of `X-charge.tex` Proposition `ch:torsion` (line 1182). -/
def polygonSlotIntHom : (Fin 4 → ℤ × ℤ) →+ (Fin 11 → ℤ) :=
  AddMonoidHom.mk'
    (fun uw s =>
      if s = 0 then (uw 0).1
      else if s = 1 then 2 * (uw 0).1 + (uw 0).2
      else if s = 2 then (uw 0).1 + (uw 0).2
      else if s = 3 then (uw 0).2
      else if s = 4 then (uw 1).1
      else if s = 5 then (uw 1).1 + 2 * (uw 1).2
      else if s = 6 then (uw 2).1
      else if s = 7 then (uw 2).1 + (uw 2).2
      else if s = 8 then (uw 2).2
      else if s = 9 then (uw 3).1
      else (uw 3).2)
    (by
      intro x y
      ext s
      fin_cases s <;> simp <;> ring)

@[simp] theorem polygonSlotIntHom_0 (uw : Fin 4 → ℤ × ℤ) : polygonSlotIntHom uw 0 = (uw 0).1 := by
  simp [polygonSlotIntHom]
@[simp] theorem polygonSlotIntHom_1 (uw : Fin 4 → ℤ × ℤ) :
    polygonSlotIntHom uw 1 = 2 * (uw 0).1 + (uw 0).2 := by simp [polygonSlotIntHom]
@[simp] theorem polygonSlotIntHom_2 (uw : Fin 4 → ℤ × ℤ) :
    polygonSlotIntHom uw 2 = (uw 0).1 + (uw 0).2 := by simp [polygonSlotIntHom]
@[simp] theorem polygonSlotIntHom_3 (uw : Fin 4 → ℤ × ℤ) : polygonSlotIntHom uw 3 = (uw 0).2 := by
  simp [polygonSlotIntHom]
@[simp] theorem polygonSlotIntHom_4 (uw : Fin 4 → ℤ × ℤ) : polygonSlotIntHom uw 4 = (uw 1).1 := by
  simp [polygonSlotIntHom]
@[simp] theorem polygonSlotIntHom_5 (uw : Fin 4 → ℤ × ℤ) :
    polygonSlotIntHom uw 5 = (uw 1).1 + 2 * (uw 1).2 := by simp [polygonSlotIntHom]
@[simp] theorem polygonSlotIntHom_6 (uw : Fin 4 → ℤ × ℤ) : polygonSlotIntHom uw 6 = (uw 2).1 := by
  simp [polygonSlotIntHom]
@[simp] theorem polygonSlotIntHom_7 (uw : Fin 4 → ℤ × ℤ) :
    polygonSlotIntHom uw 7 = (uw 2).1 + (uw 2).2 := by simp [polygonSlotIntHom]
@[simp] theorem polygonSlotIntHom_8 (uw : Fin 4 → ℤ × ℤ) : polygonSlotIntHom uw 8 = (uw 2).2 := by
  simp [polygonSlotIntHom]
@[simp] theorem polygonSlotIntHom_9 (uw : Fin 4 → ℤ × ℤ) : polygonSlotIntHom uw 9 = (uw 3).1 := by
  simp [polygonSlotIntHom]
@[simp] theorem polygonSlotIntHom_10 (uw : Fin 4 → ℤ × ℤ) :
    polygonSlotIntHom uw 10 = (uw 3).2 := by simp [polygonSlotIntHom]

/-- Injectivity of `polygonSlotIntHom` (`X-charge.tex` line 1160: "because `J` is injective"). -/
theorem polygonSlotIntHom_injective : Function.Injective polygonSlotIntHom := by
  intro x y hxy
  have h : ∀ s : Fin 11, polygonSlotIntHom x s = polygonSlotIntHom y s :=
    fun s => congrFun hxy s
  have h0 : (x 0).1 = (y 0).1 := by simpa using h 0
  have h3 : (x 0).2 = (y 0).2 := by simpa using h 3
  have h4 : (x 1).1 = (y 1).1 := by simpa using h 4
  have h5 : (x 1).1 + 2 * (x 1).2 = (y 1).1 + 2 * (y 1).2 := by simpa using h 5
  have h6 : (x 2).1 = (y 2).1 := by simpa using h 6
  have h8 : (x 2).2 = (y 2).2 := by simpa using h 8
  have h9 : (x 3).1 = (y 3).1 := by simpa using h 9
  have h10 : (x 3).2 = (y 3).2 := by simpa using h 10
  have h1_snd : (x 1).2 = (y 1).2 := by omega
  ext i : 1
  fin_cases i
  · exact Prod.ext h0 h3
  · exact Prod.ext h4 h1_snd
  · exact Prod.ext h6 h8
  · exact Prod.ext h9 h10

/-- Doubled polygon-offset relation map `(Fin 4 → ℤ × ℤ) →+ C0_YM` (`k ↦ J_YM(2 • k)`, representing
`⨁_s 2 Λ_s` inside `C0_YM`). -/
def polygonSlotDoubledHom : (Fin 4 → ℤ × ℤ) →+ C0_YM where
  toFun k :=
    ⟨polygonSlotIntHom (2 • k), by
      have hz2 : ∀ n : ℤ, ((2 * n : ℤ) : ZMod 2) = 0 := by
        intro n; push_cast; exact zero_mul _
      have heven : ∀ s : Fin 11, ((polygonSlotIntHom (2 • k) s : ℤ) : ZMod 2) = 0 := by
        intro s
        have hs : polygonSlotIntHom (2 • k) s = 2 * polygonSlotIntHom k s := by
          have h1 := congrFun (map_nsmul polygonSlotIntHom 2 k) s
          simpa [nsmul_eq_mul] using h1
        rw [hs]
        exact hz2 _
      exact ⟨by rw [heven 3, heven 0], by rw [heven 4, heven 0],
        by rw [heven 6, heven 5], by rw [heven 9, heven 5],
        by rw [heven 8, heven 2], by rw [heven 10, heven 2],
        by rw [heven 7, heven 1]⟩⟩
  map_zero' := Subtype.ext (by simp)
  map_add' x y := Subtype.ext (by
    change polygonSlotIntHom (2 • (x + y)) = polygonSlotIntHom (2 • x) + polygonSlotIntHom (2 • y)
    rw [nsmul_add_distrib, map_add])

/-- Polygon slot relation subgroup `im(J_YM ∘ 2) ≤ C0_YM`. -/
def PolygonSlotRelSubgroup : AddSubgroup C0_YM :=
  polygonSlotDoubledHom.range

/-- Actual match-charge quotient abelian group `B_{YM} := C0_YM ⧸ PolygonSlotRelSubgroup`
(`≅ ℤ³ ⊕ (ℤ/2)²`, having free rank `11 - 8 = 3` and torsion subgroup `(ℤ/2)²`). -/
abbrev BYMGroup := C0_YM ⧸ PolygonSlotRelSubgroup

/-- Full single-recipient conserved charge quotient abelian group
`Γ = B_Σ ⊕ B_{YM}` (`X-charge.tex` §6.3 Eq. line 1132). -/
abbrev ConservedChargeGroup := BSigmaGroup × BYMGroup

/-- Genuine torsion subgroup `Γ_tors := {γ ∈ Γ | ∃ n ≥ 1, n • γ = 0}` of the conserved charge
quotient group `ConservedChargeGroup` (with **no** pre-assumed exponent `2`). -/
def ConservedChargeTorsionSubgroup : AddSubgroup ConservedChargeGroup where
  carrier := {γ | ∃ n : ℕ, 1 ≤ n ∧ n • γ = 0}
  zero_mem' := ⟨1, le_refl 1, nsmul_zero 1⟩
  add_mem' {x y} hx hy := by
    rcases hx with ⟨nx, hnx, hx0⟩
    rcases hy with ⟨ny, hny, hy0⟩
    refine ⟨nx * ny, Nat.mul_le_mul hnx hny, ?_⟩
    have h1 : (nx * ny) • x = 0 := by
      rw [mul_comm]; exact nsmul_mul_right_zero ny nx hx0
    have h2 : (nx * ny) • y = 0 := nsmul_mul_right_zero nx ny hy0
    rw [nsmul_add_distrib, h1, h2, add_zero]
  neg_mem' {x} hx := by
    rcases hx with ⟨n, hn, hx0⟩
    refine ⟨n, hn, ?_⟩
    have hsum : n • (-x) + n • x = 0 := by
      rw [← nsmul_add_distrib, neg_add_cancel, nsmul_zero]
    rw [hx0, add_zero] at hsum
    exact hsum

private theorem int_even_iff_cast_zmod2_eq_zero (z : ℤ) :
    ((z : ZMod 2) = 0) ↔ ∃ k : ℤ, z = 2 * k := by
  have hz2 : ∀ k : ℤ, ((2 * k : ℤ) : ZMod 2) = 0 := by
    intro k; push_cast; exact zero_mul _
  constructor
  · intro hz
    have hdiv : 2 * (z / 2) + z % 2 = z := by omega
    rcases (by omega : z % 2 = 0 ∨ z % 2 = 1) with hr0 | hr1
    · exact ⟨z / 2, by omega⟩
    · exfalso
      have hcast := congrArg (fun n : ℤ => (n : ZMod 2)) hdiv
      rw [hz, hr1, Int.cast_add, hz2 (z / 2), zero_add] at hcast
      exact one_ne_zero hcast
  · rintro ⟨k, rfl⟩
    exact hz2 k

private def bsigmaPageTorsionSubgroup : AddSubgroup BSigmaPageGroup where
  carrier := {q | ∃ n : ℕ, 1 ≤ n ∧ n • q = 0}
  zero_mem' := ⟨1, le_refl 1, nsmul_zero 1⟩
  add_mem' {x y} hx hy := by
    rcases hx with ⟨nx, hnx, hx0⟩
    rcases hy with ⟨ny, hny, hy0⟩
    refine ⟨nx * ny, Nat.mul_le_mul hnx hny, ?_⟩
    have h1 : (nx * ny) • x = 0 := by
      rw [mul_comm]; exact nsmul_mul_right_zero ny nx hx0
    have h2 : (nx * ny) • y = 0 := nsmul_mul_right_zero nx ny hy0
    rw [nsmul_add_distrib, h1, h2, add_zero]
  neg_mem' {x} hx := by
    rcases hx with ⟨n, hn, hx0⟩
    refine ⟨n, hn, ?_⟩
    have hsum : n • (-x) + n • x = 0 := by
      rw [← nsmul_add_distrib, neg_add_cancel, nsmul_zero]
    rw [hx0, add_zero] at hsum
    exact hsum

private theorem bsigmaPage_torsion_classify (p : ℤ × ℤ) :
    (QuotientAddGroup.mk p : BSigmaPageGroup) ∈ bsigmaPageTorsionSubgroup ↔ p.2 = p.1 := by
  constructor
  · rintro ⟨n, hn, h0⟩
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at h0
    rcases h0 with ⟨k, hk⟩
    have h1 : 2 * k = (n : ℤ) * p.1 := by simpa [nsmul_eq_mul] using congrArg Prod.fst hk
    have h2 : 2 * k = (n : ℤ) * p.2 := by simpa [nsmul_eq_mul] using congrArg Prod.snd hk
    have heq : (n : ℤ) * p.2 = (n : ℤ) * p.1 := h2.symm.trans h1
    have hnne : (n : ℤ) ≠ 0 := by omega
    exact mul_left_cancel₀ hnne heq
  · intro hp
    refine ⟨2, by omega, ?_⟩
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
    refine ⟨p.1, ?_⟩
    ext
    · simp [nsmul_eq_mul]
    · simp [nsmul_eq_mul, hp]

private def bymTorsionSubgroup : AddSubgroup BYMGroup where
  carrier := {q | ∃ n : ℕ, 1 ≤ n ∧ n • q = 0}
  zero_mem' := ⟨1, le_refl 1, nsmul_zero 1⟩
  add_mem' {x y} hx hy := by
    rcases hx with ⟨nx, hnx, hx0⟩
    rcases hy with ⟨ny, hny, hy0⟩
    refine ⟨nx * ny, Nat.mul_le_mul hnx hny, ?_⟩
    have h1 : (nx * ny) • x = 0 := by
      rw [mul_comm]; exact nsmul_mul_right_zero ny nx hx0
    have h2 : (nx * ny) • y = 0 := nsmul_mul_right_zero nx ny hy0
    rw [nsmul_add_distrib, h1, h2, add_zero]
  neg_mem' {x} hx := by
    rcases hx with ⟨n, hn, hx0⟩
    refine ⟨n, hn, ?_⟩
    have hsum : n • (-x) + n • x = 0 := by
      rw [← nsmul_add_distrib, neg_add_cancel, nsmul_zero]
    rw [hx0, add_zero] at hsum
    exact hsum

/-- Integer lift `(A, W₁) ↦ J_YM [(A, A), (A, W₁), (A, 0), (A, 0)] ∈ C0_YM` realizing the two
generators of `(B_{YM})_tors` cleanly as an additive group homomorphism `(ℤ × ℤ) →+ C0_YM`. -/
def bymTorsionIntLift : (ℤ × ℤ) →+ C0_YM where
  toFun p :=
    ⟨polygonSlotIntHom (mkPoly4 (p.1, p.1) (p.1, p.2) (p.1, 0) (p.1, 0)), by
      have hz2 : ∀ n : ℤ, ((2 * n : ℤ) : ZMod 2) = 0 := by
        intro n; push_cast; exact zero_mul _
      have h3a : ((2 * p.1 + p.1 : ℤ) : ZMod 2) = (p.1 : ZMod 2) := by
        rw [Int.cast_add, hz2 p.1, zero_add]
      have ha2w : ((p.1 + 2 * p.2 : ℤ) : ZMod 2) = (p.1 : ZMod 2) := by
        rw [Int.cast_add, hz2 p.2, add_zero]
      have h2a : ((p.1 + p.1 : ℤ) : ZMod 2) = 0 := by
        rw [show p.1 + p.1 = 2 * p.1 by ring]; exact hz2 p.1
      refine ⟨by simp, by simp, ?_, ?_, ?_, ?_, ?_⟩
      · simp [ha2w]
      · simp [ha2w]
      · simp [h2a]
      · simp [h2a]
      · simp [h3a]⟩
  map_zero' := Subtype.ext (by ext s; fin_cases s <;> simp)
  map_add' p q := Subtype.ext (by ext s; fin_cases s <;> simp <;> ring)

@[simp] private theorem bymTorsionIntLift_val_0 (p : ℤ × ℤ) :
    (bymTorsionIntLift p).1 0 = p.1 := by simp [bymTorsionIntLift]
@[simp] private theorem bymTorsionIntLift_val_4 (p : ℤ × ℤ) :
    (bymTorsionIntLift p).1 4 = p.1 := by simp [bymTorsionIntLift]
@[simp] private theorem bymTorsionIntLift_val_5 (p : ℤ × ℤ) :
    (bymTorsionIntLift p).1 5 = p.1 + 2 * p.2 := by simp [bymTorsionIntLift]

private theorem bym_torsion_rep_classification (m : C0_YM) :
    (QuotientAddGroup.mk m : BYMGroup) ∈ bymTorsionSubgroup →
      (2 : ℕ) • (QuotientAddGroup.mk m : BYMGroup) = 0 ∧
        ∃ p : ℤ × ℤ, (QuotientAddGroup.mk m : BYMGroup) =
          QuotientAddGroup.mk (bymTorsionIntLift p) := by
  rintro ⟨n, hn, h0⟩
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at h0
  rcases h0 with ⟨k, hk⟩
  have hslot : ∀ s : Fin 11, 2 * polygonSlotIntHom k s = (n : ℤ) * m.1 s := by
    intro s
    have hs := congrFun (congrArg Subtype.val hk) s
    change polygonSlotIntHom (2 • k) s = ((n • m.1) s) at hs
    have hns := congrFun (map_nsmul polygonSlotIntHom 2 k) s
    rw [hns] at hs
    simpa [nsmul_eq_mul] using hs
  have hnne_q : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  let uw : Fin 4 → ℚ × ℚ := fun i =>
    (((2 * (k i).1 : ℤ) : ℚ) / (n : ℚ), ((2 * (k i).2 : ℤ) : ℚ) / (n : ℚ))
  let par : Fin 4 → ZMod 2 :=
    mkPoly4 (m.1 0 : ZMod 2) (m.1 5 : ZMod 2) (m.1 2 : ZMod 2) (m.1 1 : ZMod 2)
  have hslot_q : ∀ s : Fin 11,
      ((2 * polygonSlotIntHom k s : ℤ) : ℚ) / (n : ℚ) = (m.1 s : ℚ) := by
    intro s
    rw [hslot s]
    push_cast
    exact mul_div_cancel_left₀ (m.1 s : ℚ) hnne_q
  rcases m.2 with ⟨hc3, hc4, hc6, hc9, hc8, hc10, hc7⟩
  have hvalid : PolygonMatchOffsetValid uw par := by
    refine ⟨⟨m.1 0, ?_, by simp [par]⟩,
      ⟨m.1 1, ?_, by simp [par]⟩,
      ⟨m.1 2, ?_, by simp [par]⟩,
      ⟨m.1 3, ?_, by simp [par, hc3]⟩,
      ⟨m.1 4, ?_, by simp [par, hc4]⟩,
      ⟨m.1 5, ?_, by simp [par]⟩,
      ⟨m.1 6, ?_, by simp [par, hc6]⟩,
      ⟨m.1 7, ?_, by simp [par, hc7]⟩,
      ⟨m.1 8, ?_, by simp [par, hc8]⟩,
      ⟨m.1 9, ?_, by simp [par, hc9]⟩,
      ⟨m.1 10, ?_, by simp [par, hc10]⟩⟩
    · have h := hslot_q 0; simp only [polygonSlotIntHom_0] at h; exact h
    · have h := hslot_q 1; simp only [polygonSlotIntHom_1] at h
      dsimp only [uw]; rw [← h]; push_cast; ring
    · have h := hslot_q 2; simp only [polygonSlotIntHom_2] at h
      dsimp only [uw]; rw [← h]; push_cast; ring
    · have h := hslot_q 3; simp only [polygonSlotIntHom_3] at h; exact h
    · have h := hslot_q 4; simp only [polygonSlotIntHom_4] at h; exact h
    · have h := hslot_q 5; simp only [polygonSlotIntHom_5] at h
      dsimp only [uw]; rw [← h]; push_cast; ring
    · have h := hslot_q 6; simp only [polygonSlotIntHom_6] at h; exact h
    · have h := hslot_q 7; simp only [polygonSlotIntHom_7] at h
      dsimp only [uw]; rw [← h]; push_cast; ring
    · have h := hslot_q 8; simp only [polygonSlotIntHom_8] at h; exact h
    · have h := hslot_q 9; simp only [polygonSlotIntHom_9] at h; exact h
    · have h := hslot_q 10; simp only [polygonSlotIntHom_10] at h; exact h
  have hclass := (rational_polygon_match_torsion_classification uw par).mp hvalid
  rcases hclass with ⟨_, _, _,
    ⟨z00, hz00, hp00⟩, ⟨z01, hz01, hp01⟩,
    ⟨z10, hz10, hp10⟩, ⟨_, z11, hz11, _⟩,
    ⟨z20, hz20, hp20⟩, ⟨z21, hz21, hp21⟩,
    ⟨z30, hz30, hp30⟩, ⟨z31, hz31, hp31⟩⟩
  let z : Fin 4 → ℤ × ℤ := mkPoly4 (z00, z01) (z10, z11) (z20, z21) (z30, z31)
  have hm_eq_z : m.1 = polygonSlotIntHom z := by
    have hnne_z : (n : ℤ) ≠ 0 := by omega
    have hu0 : 2 * (k 0).1 = (n : ℤ) * z00 := by
      exact_mod_cast ((div_eq_iff hnne_q).mp hz00).trans (mul_comm _ _)
    have hw0 : 2 * (k 0).2 = (n : ℤ) * z01 := by
      exact_mod_cast ((div_eq_iff hnne_q).mp hz01).trans (mul_comm _ _)
    have hu1 : 2 * (k 1).1 = (n : ℤ) * z10 := by
      exact_mod_cast ((div_eq_iff hnne_q).mp hz10).trans (mul_comm _ _)
    have hw1 : 2 * (k 1).2 = (n : ℤ) * z11 := by
      exact_mod_cast ((div_eq_iff hnne_q).mp hz11).trans (mul_comm _ _)
    have hu2 : 2 * (k 2).1 = (n : ℤ) * z20 := by
      exact_mod_cast ((div_eq_iff hnne_q).mp hz20).trans (mul_comm _ _)
    have hw2 : 2 * (k 2).2 = (n : ℤ) * z21 := by
      exact_mod_cast ((div_eq_iff hnne_q).mp hz21).trans (mul_comm _ _)
    have hu3 : 2 * (k 3).1 = (n : ℤ) * z30 := by
      exact_mod_cast ((div_eq_iff hnne_q).mp hz30).trans (mul_comm _ _)
    have hw3 : 2 * (k 3).2 = (n : ℤ) * z31 := by
      exact_mod_cast ((div_eq_iff hnne_q).mp hz31).trans (mul_comm _ _)
    ext s
    apply mul_left_cancel₀ hnne_z
    rw [← hslot s]
    fin_cases s <;> simp [z] <;> linarith
  have h2m : (2 : ℕ) • (QuotientAddGroup.mk m : BYMGroup) = 0 := by
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
    refine ⟨z, Subtype.ext ?_⟩
    change polygonSlotIntHom (2 • z) = (2 : ℕ) • m.1
    rw [hm_eq_z, ← map_nsmul]
  obtain ⟨d01, hd01⟩ := (int_even_iff_cast_zmod2_eq_zero (z01 - z00)).mp (by
    push_cast; rw [hp01, hp00, sub_self])
  obtain ⟨d10, hd10⟩ := (int_even_iff_cast_zmod2_eq_zero (z10 - z00)).mp (by
    push_cast; rw [hp10, hp00, sub_self])
  obtain ⟨d20, hd20⟩ := (int_even_iff_cast_zmod2_eq_zero (z20 - z00)).mp (by
    push_cast; rw [hp20, hp00, sub_self])
  obtain ⟨d21, hd21⟩ := (int_even_iff_cast_zmod2_eq_zero z21).mp hp21
  obtain ⟨d30, hd30⟩ := (int_even_iff_cast_zmod2_eq_zero (z30 - z00)).mp (by
    push_cast; rw [hp30, hp00, sub_self])
  obtain ⟨d31, hd31⟩ := (int_even_iff_cast_zmod2_eq_zero z31).mp hp31
  refine ⟨h2m, ⟨(z00, z11), ?_⟩⟩
  rw [QuotientAddGroup.eq]
  refine ⟨mkPoly4 (0, -d01) (-d10, 0) (-d20, -d21) (-d30, -d31), Subtype.ext ?_⟩
  change polygonSlotIntHom (2 • mkPoly4 (0, -d01) (-d10, 0) (-d20, -d21) (-d30, -d31)) =
    -m.1 + (bymTorsionIntLift (z00, z11)).1
  rw [hm_eq_z]
  change polygonSlotIntHom (2 • mkPoly4 (0, -d01) (-d10, 0) (-d20, -d21) (-d30, -d31)) =
    -polygonSlotIntHom z +
      polygonSlotIntHom (mkPoly4 (z00, z00) (z00, z11) (z00, 0) (z00, 0))
  rw [← map_neg, ← map_add]
  congr 1
  ext i : 1
  fin_cases i <;> apply Prod.ext <;>
    simp [z, mkPoly4] <;>
    omega

/-- **Unconditional Exponent-`2` Theorem on the Actual Relation-Quotient Torsion Subgroup
`ConservedChargeTorsionSubgroup ≤ B_Σ ⊕ B_{YM}` (`X-charge.tex` Proposition `ch:torsion`)**:
every torsion class `γ ∈ ConservedChargeTorsionSubgroup` (`∃ n ≥ 1, n • γ = 0`) of the genuine
quotient abelian group `ConservedChargeGroup = BSigmaGroup × BYMGroup` satisfies **`2 • γ = 0`**
— unconditionally ruling out `ℤ/4` (or any odd / higher-`2`-power torsion) without pre-assuming
exponent `2`. -/
theorem conservedChargeTorsion_two_nsmul_eq_zero
    (γ : ConservedChargeGroup) (hγ : γ ∈ ConservedChargeTorsionSubgroup) :
    (2 : ℕ) • γ = 0 := by
  rcases γ with ⟨gSigma, gYM⟩
  rcases hγ with ⟨n, hn, h0⟩
  have h0Sigma : n • gSigma = 0 := congrArg Prod.fst h0
  have h0YM : n • gYM = 0 := congrArg Prod.snd h0
  apply Prod.ext
  · funext c
    have h0c : n • gSigma c = 0 := congrFun h0Sigma c
    change (2 : ℕ) • gSigma c = 0
    revert h0c
    refine QuotientAddGroup.induction_on (gSigma c) (fun p h0c => ?_)
    have hp_eq : p.2 = p.1 := (bsigmaPage_torsion_classify p).mp ⟨n, hn, h0c⟩
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
    refine ⟨p.1, ?_⟩
    ext
    · simp [nsmul_eq_mul]
    · simp [nsmul_eq_mul, hp_eq]
  · change (2 : ℕ) • gYM = 0
    revert h0YM
    refine QuotientAddGroup.induction_on gYM (fun m h0YM => ?_)
    exact (bym_torsion_rep_classification m ⟨n, hn, h0YM⟩).1

/-- **Explicit Additive Group Isomorphism `((Fin 3 → ZMod 2) × (ZMod 2 × ZMod 2)) ≃+
ConservedChargeTorsionSubgroup` (`X-charge.tex` Proposition `ch:torsion`)**:
identifies the genuine torsion subgroup `ConservedChargeTorsionSubgroup` of the relation-quotient
abelian group `ConservedChargeGroup = B_Σ ⊕ B_{YM}` with `(ℤ/2)³ × (ℤ/2)² ≅ (ℤ/2)^5`. -/
def conservedChargeTorsionEquiv :
    ((Fin 3 → ZMod 2) × (ZMod 2 × ZMod 2)) ≃+ ConservedChargeTorsionSubgroup := by
  have hz2_val_add : ∀ x y : ZMod 2,
      ∃ k : ℤ, ((x.val : ℤ) + (y.val : ℤ)) - ((x + y).val : ℤ) = 2 * k := by
    intro x y
    refine (int_even_iff_cast_zmod2_eq_zero _).mp ?_
    push_cast
    simp
  let toFunRaw : ((Fin 3 → ZMod 2) × (ZMod 2 × ZMod 2)) → ConservedChargeTorsionSubgroup :=
    fun ⟨f, a, w1⟩ =>
      ⟨(fun c => QuotientAddGroup.mk (((f c).val : ℤ), ((f c).val : ℤ)),
        QuotientAddGroup.mk (bymTorsionIntLift ((a.val : ℤ), (w1.val : ℤ)))),
       ⟨2, by omega, by
        apply Prod.ext
        · funext c
          change (2 : ℕ) •
            (QuotientAddGroup.mk (((f c).val : ℤ), ((f c).val : ℤ)) : BSigmaPageGroup) = 0
          rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
          exact ⟨(f c).val, by ext <;> simp⟩
        · change (2 : ℕ) •
            (QuotientAddGroup.mk
              (bymTorsionIntLift ((a.val : ℤ), (w1.val : ℤ))) : BYMGroup) = 0
          rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
          refine ⟨mkPoly4 ((a.val : ℤ), (a.val : ℤ)) ((a.val : ℤ), (w1.val : ℤ))
              ((a.val : ℤ), 0) ((a.val : ℤ), 0), Subtype.ext ?_⟩
          change polygonSlotIntHom
              (2 • mkPoly4 ((a.val : ℤ), (a.val : ℤ)) ((a.val : ℤ), (w1.val : ℤ))
                ((a.val : ℤ), 0) ((a.val : ℤ), 0)) =
            (2 : ℕ) • (bymTorsionIntLift ((a.val : ℤ), (w1.val : ℤ))).1
          exact map_nsmul polygonSlotIntHom 2 _⟩⟩
  let invPage : BSigmaPageGroup → ZMod 2 := fun q =>
    Quotient.liftOn' q (fun p : ℤ × ℤ => (p.1 : ZMod 2)) (by
      intro p₁ p₂ hrel
      have hrel' : (QuotientAddGroup.mk p₁ : BSigmaPageGroup) = QuotientAddGroup.mk p₂ :=
        Quotient.sound' hrel
      rw [QuotientAddGroup.eq] at hrel'
      rcases hrel' with ⟨k, hk⟩
      have h1 : 2 * k = -p₁.1 + p₂.1 := congrArg Prod.fst hk
      have hd : p₁.1 - p₂.1 = 2 * (-k) := by omega
      have h0 : ((p₁.1 - p₂.1 : ℤ) : ZMod 2) = 0 :=
        (int_even_iff_cast_zmod2_eq_zero _).mpr ⟨-k, hd⟩
      push_cast at h0
      exact sub_eq_zero.mp h0)
  let invBYM : BYMGroup → ZMod 2 × ZMod 2 := fun q =>
    Quotient.liftOn' q
      (fun m : C0_YM => ((m.1 0 : ZMod 2), (((m.1 5 - m.1 4) / 2 : ℤ) : ZMod 2)))
      (by
        intro m₁ m₂ hrel
        have hrel' : (QuotientAddGroup.mk m₁ : BYMGroup) = QuotientAddGroup.mk m₂ :=
          Quotient.sound' hrel
        rw [QuotientAddGroup.eq] at hrel'
        rcases hrel' with ⟨k, hk⟩
        have hs : ∀ s : Fin 11, 2 * polygonSlotIntHom k s = -m₁.1 s + m₂.1 s := by
          intro s
          have h := congrFun (congrArg Subtype.val hk) s
          change polygonSlotIntHom (2 • k) s = -m₁.1 s + m₂.1 s at h
          have hns := congrFun (map_nsmul polygonSlotIntHom 2 k) s
          rw [hns] at h
          simpa [nsmul_eq_mul] using h
        have hs0 : 2 * (k 0).1 = -m₁.1 0 + m₂.1 0 := by simpa using hs 0
        have hs4 : 2 * (k 1).1 = -m₁.1 4 + m₂.1 4 := by simpa using hs 4
        have hs5 : 2 * ((k 1).1 + 2 * (k 1).2) = -m₁.1 5 + m₂.1 5 := by simpa using hs 5
        apply Prod.ext
        · have hd : m₁.1 0 - m₂.1 0 = 2 * (-(k 0).1) := by omega
          have h0 := (int_even_iff_cast_zmod2_eq_zero _).mpr ⟨-(k 0).1, hd⟩
          push_cast at h0
          exact sub_eq_zero.mp h0
        · have hdiff : m₂.1 5 - m₂.1 4 = (m₁.1 5 - m₁.1 4) + 2 * (2 * (k 1).2) := by omega
          have hdiv : (m₂.1 5 - m₂.1 4) / 2 = (m₁.1 5 - m₁.1 4) / 2 + 2 * (k 1).2 := by omega
          rw [hdiv]
          have h2z : ((2 * (k 1).2 : ℤ) : ZMod 2) = 0 :=
            (int_even_iff_cast_zmod2_eq_zero _).mpr ⟨(k 1).2, rfl⟩
          rw [Int.cast_add, h2z, add_zero])
  refine
    { toFun := toFunRaw
      invFun := fun γ => (fun c => invPage (γ.1.1 c), invBYM γ.1.2)
      left_inv := fun ⟨f, a, w1⟩ => by
        apply Prod.ext
        · funext c
          dsimp only [toFunRaw, invPage]
          change (((f c).val : ℤ) : ZMod 2) = f c
          simp
        · apply Prod.ext
          · change (((bymTorsionIntLift ((a.val : ℤ), (w1.val : ℤ))).1 0 : ℤ) : ZMod 2) = a
            simp
          · change ((((bymTorsionIntLift ((a.val : ℤ), (w1.val : ℤ))).1 5 -
              (bymTorsionIntLift ((a.val : ℤ), (w1.val : ℤ))).1 4) / 2 : ℤ) : ZMod 2) = w1
            simp only [bymTorsionIntLift_val_5, bymTorsionIntLift_val_4]
            have hsimp : ((a.val : ℤ) + 2 * (w1.val : ℤ) - (a.val : ℤ)) / 2 = (w1.val : ℤ) := by
              omega
            rw [hsimp]
            simp
      right_inv := fun ⟨⟨gSigma, gYM⟩, hγ⟩ => by
        rcases hγ with ⟨n, hn, h0⟩
        have h0Sigma : ∀ c, n • gSigma c = 0 := fun c => congrFun (congrArg Prod.fst h0) c
        have h0YM : n • gYM = 0 := congrArg Prod.snd h0
        apply Subtype.ext
        apply Prod.ext
        · funext c
          have h0c := h0Sigma c
          change (QuotientAddGroup.mk (((invPage (gSigma c)).val : ℤ),
              ((invPage (gSigma c)).val : ℤ)) : BSigmaPageGroup) = gSigma c
          revert h0c
          refine QuotientAddGroup.induction_on (gSigma c) (fun p h0c => ?_)
          have hp_eq : p.2 = p.1 := (bsigmaPage_torsion_classify p).mp ⟨n, hn, h0c⟩
          change (QuotientAddGroup.mk (((p.1 : ZMod 2).val : ℤ), ((p.1 : ZMod 2).val : ℤ)) :
              BSigmaPageGroup) = QuotientAddGroup.mk p
          rw [QuotientAddGroup.eq]
          obtain ⟨k, hk⟩ := (int_even_iff_cast_zmod2_eq_zero
            (p.1 - ((p.1 : ZMod 2).val : ℤ))).mp (by push_cast; simp)
          refine ⟨k, ?_⟩
          ext
          · simp only [AddMonoidHom.mk'_apply, Prod.fst_add, Prod.fst_neg]; omega
          · simp only [AddMonoidHom.mk'_apply, Prod.snd_add, Prod.snd_neg]; rw [hp_eq]; omega
        · change (QuotientAddGroup.mk
              (bymTorsionIntLift (((invBYM gYM).1.val : ℤ), ((invBYM gYM).2.val : ℤ))) :
              BYMGroup) = gYM
          revert h0YM
          refine QuotientAddGroup.induction_on gYM (fun m h0YM => ?_)
          obtain ⟨_, ⟨⟨A, W1⟩, hrep⟩⟩ :=
            bym_torsion_rep_classification m ⟨n, hn, h0YM⟩
          rw [hrep]
          have hinv_eq : invBYM (QuotientAddGroup.mk (bymTorsionIntLift (A, W1))) =
              ((A : ZMod 2), (W1 : ZMod 2)) := by
            apply Prod.ext
            · change (((bymTorsionIntLift (A, W1)).1 0 : ℤ) : ZMod 2) = (A : ZMod 2)
              simp
            · change ((((bymTorsionIntLift (A, W1)).1 5 -
                (bymTorsionIntLift (A, W1)).1 4) / 2 : ℤ) : ZMod 2) = (W1 : ZMod 2)
              simp only [bymTorsionIntLift_val_5, bymTorsionIntLift_val_4]
              have hs : (A + 2 * W1 - A) / 2 = W1 := by omega
              rw [hs]
          rw [hinv_eq, QuotientAddGroup.eq]
          obtain ⟨kA, hkA⟩ := (int_even_iff_cast_zmod2_eq_zero
            (A - ((A : ZMod 2).val : ℤ))).mp (by push_cast; simp)
          obtain ⟨kW, hkW⟩ := (int_even_iff_cast_zmod2_eq_zero
            (W1 - ((W1 : ZMod 2).val : ℤ))).mp (by push_cast; simp)
          refine ⟨mkPoly4 (kA, kA) (kA, kW) (kA, 0) (kA, 0), Subtype.ext ?_⟩
          rw [← map_neg bymTorsionIntLift, ← map_add bymTorsionIntLift]
          change polygonSlotIntHom (2 • mkPoly4 (kA, kA) (kA, kW) (kA, 0) (kA, 0)) =
            polygonSlotIntHom
              (mkPoly4
                ((-(((A : ZMod 2).val : ℤ), ((W1 : ZMod 2).val : ℤ)) + (A, W1)).1,
                 (-(((A : ZMod 2).val : ℤ), ((W1 : ZMod 2).val : ℤ)) + (A, W1)).1)
                ((-(((A : ZMod 2).val : ℤ), ((W1 : ZMod 2).val : ℤ)) + (A, W1)).1,
                 (-(((A : ZMod 2).val : ℤ), ((W1 : ZMod 2).val : ℤ)) + (A, W1)).2)
                ((-(((A : ZMod 2).val : ℤ), ((W1 : ZMod 2).val : ℤ)) + (A, W1)).1, 0)
                ((-(((A : ZMod 2).val : ℤ), ((W1 : ZMod 2).val : ℤ)) + (A, W1)).1, 0))
          congr 1
          generalize ((A : ZMod 2).val : ℤ) = a0 at hkA ⊢
          generalize ((W1 : ZMod 2).val : ℤ) = w0 at hkW ⊢
          ext i : 1
          fin_cases i <;> apply Prod.ext <;>
            simp [mkPoly4] <;> omega
      map_add' := fun ⟨f1, a1, w1⟩ ⟨f2, a2, w2⟩ => by
        apply Subtype.ext
        apply Prod.ext
        · funext c
          change (QuotientAddGroup.mk (((f1 c + f2 c).val : ℤ), ((f1 c + f2 c).val : ℤ)) :
              BSigmaPageGroup) =
            QuotientAddGroup.mk (((f1 c).val : ℤ), ((f1 c).val : ℤ)) +
              QuotientAddGroup.mk (((f2 c).val : ℤ), ((f2 c).val : ℤ))
          rw [← QuotientAddGroup.mk_add, QuotientAddGroup.eq]
          obtain ⟨kc, hkc⟩ := hz2_val_add (f1 c) (f2 c)
          refine ⟨kc, ?_⟩
          ext <;> simp only [AddMonoidHom.mk'_apply, Prod.fst_add, Prod.snd_add,
            Prod.fst_neg, Prod.snd_neg] <;> omega
        · change (QuotientAddGroup.mk
              (bymTorsionIntLift (((a1 + a2).val : ℤ), ((w1 + w2).val : ℤ))) : BYMGroup) =
            QuotientAddGroup.mk (bymTorsionIntLift ((a1.val : ℤ), (w1.val : ℤ))) +
              QuotientAddGroup.mk (bymTorsionIntLift ((a2.val : ℤ), (w2.val : ℤ)))
          rw [← QuotientAddGroup.mk_add, ← map_add bymTorsionIntLift, QuotientAddGroup.eq]
          obtain ⟨ka, hka⟩ := hz2_val_add a1 a2
          obtain ⟨kw, hkw⟩ := hz2_val_add w1 w2
          refine ⟨mkPoly4 (ka, ka) (ka, kw) (ka, 0) (ka, 0), Subtype.ext ?_⟩
          rw [← map_neg bymTorsionIntLift, ← map_add bymTorsionIntLift]
          change polygonSlotIntHom (2 • mkPoly4 (ka, ka) (ka, kw) (ka, 0) (ka, 0)) =
            polygonSlotIntHom
              (mkPoly4
                ((-(((a1 + a2).val : ℤ), ((w1 + w2).val : ℤ)) +
                  ((a1.val : ℤ) + (a2.val : ℤ), (w1.val : ℤ) + (w2.val : ℤ))).1,
                 (-(((a1 + a2).val : ℤ), ((w1 + w2).val : ℤ)) +
                  ((a1.val : ℤ) + (a2.val : ℤ), (w1.val : ℤ) + (w2.val : ℤ))).1)
                ((-(((a1 + a2).val : ℤ), ((w1 + w2).val : ℤ)) +
                  ((a1.val : ℤ) + (a2.val : ℤ), (w1.val : ℤ) + (w2.val : ℤ))).1,
                 (-(((a1 + a2).val : ℤ), ((w1 + w2).val : ℤ)) +
                  ((a1.val : ℤ) + (a2.val : ℤ), (w1.val : ℤ) + (w2.val : ℤ))).2)
                ((-(((a1 + a2).val : ℤ), ((w1 + w2).val : ℤ)) +
                  ((a1.val : ℤ) + (a2.val : ℤ), (w1.val : ℤ) + (w2.val : ℤ))).1, 0)
                ((-(((a1 + a2).val : ℤ), ((w1 + w2).val : ℤ)) +
                  ((a1.val : ℤ) + (a2.val : ℤ), (w1.val : ℤ) + (w2.val : ℤ))).1, 0))
          congr 1
          generalize ((a1 + a2).val : ℤ) = a12v at hka ⊢
          generalize (a1.val : ℤ) = a1v at hka ⊢
          generalize (a2.val : ℤ) = a2v at hka ⊢
          generalize ((w1 + w2).val : ℤ) = w12v at hkw ⊢
          generalize (w1.val : ℤ) = w1v at hkw ⊢
          generalize (w2.val : ℤ) = w2v at hkw ⊢
          ext i : 1
          fin_cases i <;> apply Prod.ext <;>
            simp [mkPoly4] <;> omega }

/-! ### Subsection 3.2: Un-Decomposed Two-Recipient Glued Cable Algebra `A[b₁, b₂]/(b₁² - s₁², b₂² - s₂²)` and `∇`-Intertwining Comparison onto the 4 Sign Profiles -/

/-- Un-decomposed two-recipient glued cable algebra `A[b₁, b₂] / (b₁² - S₁, b₂² - S₂)` prior to
sign-idempotent splitting, represented on its rank-`4` free `A`-basis `{1, b₁, b₂, b₁ b₂}`
(`c00 + c10 b₁ + c01 b₂ + c11 b₁ b₂`, `X-positive.tex` §§10.3–10.4 Theorem
`thm:positive-profiles`). -/
@[ext]
structure TwoRecipientCable (A : Type*) (S₁ S₂ : A) where
  c00 : A
  c10 : A
  c01 : A
  c11 : A
  deriving DecidableEq

namespace TwoRecipientCable

section RingAndModule

variable {A : Type*} [CommRing A] {S₁ S₂ : A}

instance : Zero (TwoRecipientCable A S₁ S₂) := ⟨⟨0, 0, 0, 0⟩⟩
instance : One (TwoRecipientCable A S₁ S₂) := ⟨⟨1, 0, 0, 0⟩⟩

instance : Add (TwoRecipientCable A S₁ S₂) :=
  ⟨fun x y => ⟨x.c00 + y.c00, x.c10 + y.c10, x.c01 + y.c01, x.c11 + y.c11⟩⟩

instance : Neg (TwoRecipientCable A S₁ S₂) :=
  ⟨fun x => ⟨-x.c00, -x.c10, -x.c01, -x.c11⟩⟩

instance : Sub (TwoRecipientCable A S₁ S₂) :=
  ⟨fun x y => ⟨x.c00 - y.c00, x.c10 - y.c10, x.c01 - y.c01, x.c11 - y.c11⟩⟩

instance : Mul (TwoRecipientCable A S₁ S₂) :=
  ⟨fun x y =>
    ⟨x.c00 * y.c00 + S₁ * x.c10 * y.c10 + S₂ * x.c01 * y.c01 + S₁ * S₂ * x.c11 * y.c11,
     x.c00 * y.c10 + x.c10 * y.c00 + S₂ * (x.c01 * y.c11 + x.c11 * y.c01),
     x.c00 * y.c01 + x.c01 * y.c00 + S₁ * (x.c10 * y.c11 + x.c11 * y.c10),
     x.c00 * y.c11 + x.c10 * y.c01 + x.c01 * y.c10 + x.c11 * y.c00⟩⟩

@[simp] theorem zero_c00 : (0 : TwoRecipientCable A S₁ S₂).c00 = 0 := rfl
@[simp] theorem zero_c10 : (0 : TwoRecipientCable A S₁ S₂).c10 = 0 := rfl
@[simp] theorem zero_c01 : (0 : TwoRecipientCable A S₁ S₂).c01 = 0 := rfl
@[simp] theorem zero_c11 : (0 : TwoRecipientCable A S₁ S₂).c11 = 0 := rfl

@[simp] theorem one_c00 : (1 : TwoRecipientCable A S₁ S₂).c00 = 1 := rfl
@[simp] theorem one_c10 : (1 : TwoRecipientCable A S₁ S₂).c10 = 0 := rfl
@[simp] theorem one_c01 : (1 : TwoRecipientCable A S₁ S₂).c01 = 0 := rfl
@[simp] theorem one_c11 : (1 : TwoRecipientCable A S₁ S₂).c11 = 0 := rfl

@[simp] theorem add_c00 (x y : TwoRecipientCable A S₁ S₂) : (x + y).c00 = x.c00 + y.c00 := rfl
@[simp] theorem add_c10 (x y : TwoRecipientCable A S₁ S₂) : (x + y).c10 = x.c10 + y.c10 := rfl
@[simp] theorem add_c01 (x y : TwoRecipientCable A S₁ S₂) : (x + y).c01 = x.c01 + y.c01 := rfl
@[simp] theorem add_c11 (x y : TwoRecipientCable A S₁ S₂) : (x + y).c11 = x.c11 + y.c11 := rfl

@[simp] theorem neg_c00 (x : TwoRecipientCable A S₁ S₂) : (-x).c00 = -x.c00 := rfl
@[simp] theorem neg_c10 (x : TwoRecipientCable A S₁ S₂) : (-x).c10 = -x.c10 := rfl
@[simp] theorem neg_c01 (x : TwoRecipientCable A S₁ S₂) : (-x).c01 = -x.c01 := rfl
@[simp] theorem neg_c11 (x : TwoRecipientCable A S₁ S₂) : (-x).c11 = -x.c11 := rfl

@[simp] theorem sub_c00 (x y : TwoRecipientCable A S₁ S₂) : (x - y).c00 = x.c00 - y.c00 := rfl
@[simp] theorem sub_c10 (x y : TwoRecipientCable A S₁ S₂) : (x - y).c10 = x.c10 - y.c10 := rfl
@[simp] theorem sub_c01 (x y : TwoRecipientCable A S₁ S₂) : (x - y).c01 = x.c01 - y.c01 := rfl
@[simp] theorem sub_c11 (x y : TwoRecipientCable A S₁ S₂) : (x - y).c11 = x.c11 - y.c11 := rfl

@[simp] theorem mul_c00 (x y : TwoRecipientCable A S₁ S₂) :
    (x * y).c00 =
      x.c00 * y.c00 + S₁ * x.c10 * y.c10 + S₂ * x.c01 * y.c01 + S₁ * S₂ * x.c11 * y.c11 := rfl
@[simp] theorem mul_c10 (x y : TwoRecipientCable A S₁ S₂) :
    (x * y).c10 = x.c00 * y.c10 + x.c10 * y.c00 + S₂ * (x.c01 * y.c11 + x.c11 * y.c01) := rfl
@[simp] theorem mul_c01 (x y : TwoRecipientCable A S₁ S₂) :
    (x * y).c01 = x.c00 * y.c01 + x.c01 * y.c00 + S₁ * (x.c10 * y.c11 + x.c11 * y.c10) := rfl
@[simp] theorem mul_c11 (x y : TwoRecipientCable A S₁ S₂) :
    (x * y).c11 = x.c00 * y.c11 + x.c10 * y.c01 + x.c01 * y.c10 + x.c11 * y.c00 := rfl

instance : CommRing (TwoRecipientCable A S₁ S₂) where
  add := (· + ·)
  add_assoc a b c := by ext <;> exact add_assoc _ _ _
  zero := 0
  zero_add a := by ext <;> exact zero_add _
  add_zero a := by ext <;> exact add_zero _
  nsmul := nsmulRec
  neg := Neg.neg
  sub := Sub.sub
  sub_eq_add_neg a b := by ext <;> exact sub_eq_add_neg _ _
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> exact neg_add_cancel _
  add_comm a b := by ext <;> exact add_comm _ _
  mul := (· * ·)
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_assoc a b c := by ext <;> simp <;> ring
  one := 1
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  mul_comm a b := by ext <;> simp <;> ring

instance {k : Type*} [CommRing k] [Module k A] : SMul k (TwoRecipientCable A S₁ S₂) :=
  ⟨fun r x => ⟨r • x.c00, r • x.c10, r • x.c01, r • x.c11⟩⟩

@[simp] theorem smul_c00 {k : Type*} [CommRing k] [Module k A] (r : k)
    (x : TwoRecipientCable A S₁ S₂) : (r • x).c00 = r • x.c00 := rfl
@[simp] theorem smul_c10 {k : Type*} [CommRing k] [Module k A] (r : k)
    (x : TwoRecipientCable A S₁ S₂) : (r • x).c10 = r • x.c10 := rfl
@[simp] theorem smul_c01 {k : Type*} [CommRing k] [Module k A] (r : k)
    (x : TwoRecipientCable A S₁ S₂) : (r • x).c01 = r • x.c01 := rfl
@[simp] theorem smul_c11 {k : Type*} [CommRing k] [Module k A] (r : k)
    (x : TwoRecipientCable A S₁ S₂) : (r • x).c11 = r • x.c11 := rfl

instance {k : Type*} [CommRing k] [Module k A] : Module k (TwoRecipientCable A S₁ S₂) where
  one_smul x := by ext <;> exact one_smul k _
  mul_smul r s x := by ext <;> exact mul_smul r s _
  smul_zero r := by ext <;> exact smul_zero r
  smul_add r x y := by ext <;> exact smul_add r _ _
  add_smul r s x := by ext <;> exact add_smul r s _
  zero_smul x := by ext <;> exact zero_smul k _

/-- Canonical base embedding `A →+* TwoRecipientCable A S₁ S₂`. -/
def ofBase : A →+* TwoRecipientCable A S₁ S₂ where
  toFun a := ⟨a, 0, 0, 0⟩
  map_one' := rfl
  map_mul' a b := by ext <;> simp
  map_zero' := rfl
  map_add' a b := by ext <;> simp

/-- First unnormalized cable seam generator `b₁` (`b₁² = ofBase S₁`). -/
def b1 : TwoRecipientCable A S₁ S₂ := ⟨0, 1, 0, 0⟩

/-- Second unnormalized cable seam generator `b₂` (`b₂² = ofBase S₂`). -/
def b2 : TwoRecipientCable A S₁ S₂ := ⟨0, 0, 1, 0⟩

theorem b1_sq_and_b2_sq :
    (b1 : TwoRecipientCable A S₁ S₂) * b1 = ofBase S₁ ∧
      (b2 : TwoRecipientCable A S₁ S₂) * b2 = ofBase S₂ := by
  constructor <;> (ext <;> simp [b1, b2, ofBase])

end RingAndModule

end TwoRecipientCable

/-- Gauss–Manin logarithmic first-jet differential `∇` on the un-decomposed two-recipient cable
algebra `TwoRecipientCable A (s₁.1²) (s₂.1²)`, characterized by `∇ b_r = (s_r⁻¹ dA s_r) · b_r`
(so `b₁, b₂` are **not** horizontal whenever `dA s_r ≠ 0`). -/
def twoRecipientCableDifferential {k A ι : Type*} [CommRing k] [CommRing A] [Algebra k A]
    (s₁ s₂ : Aˣ) (dA : A →ₗ[k] (ι → A)) :
    TwoRecipientCable A (s₁.1 ^ 2) (s₂.1 ^ 2) →ₗ[k]
      (ι → TwoRecipientCable A (s₁.1 ^ 2) (s₂.1 ^ 2)) where
  toFun w i :=
    let ω₁ := (↑(s₁⁻¹) : A) * dA s₁.1 i
    let ω₂ := (↑(s₂⁻¹) : A) * dA s₂.1 i
    ⟨dA w.c00 i,
     dA w.c10 i + ω₁ * w.c10,
     dA w.c01 i + ω₂ * w.c01,
     dA w.c11 i + (ω₁ + ω₂) * w.c11⟩
  map_add' x y := by
    funext i
    ext <;> simp <;> ring
  map_smul' r x := by
    funext i
    ext <;>
      simp only [TwoRecipientCable.smul_c00, TwoRecipientCable.smul_c10,
        TwoRecipientCable.smul_c01, TwoRecipientCable.smul_c11,
        map_smul, Pi.smul_apply, RingHom.id_apply] <;>
      simp [Algebra.smul_def] <;> ring

/-- **Leibniz Rule for the Un-Decomposed Two-Recipient Cable Connection `∇`**:
even when `∇ b₁ = (s₁⁻¹ dA s₁) b₁ ≠ 0` and `∇ b₂ = (s₂⁻¹ dA s₂) b₂ ≠ 0`,
`twoRecipientCableDifferential` is an `A`-valued multi-derivation on
`TwoRecipientCable A (s₁.1²) (s₂.1²)`. -/
theorem twoRecipientCableDifferential_leibniz
    {k A ι : Type*} [CommRing k] [CommRing A] [Algebra k A]
    (s₁ s₂ : Aˣ) (dA : A →ₗ[k] (ι → A))
    (hLeib : ∀ (i : ι) (x y : A), dA (x * y) i = dA x i * y + x * dA y i)
    (w₁ w₂ : TwoRecipientCable A (s₁.1 ^ 2) (s₂.1 ^ 2)) (i : ι) :
    twoRecipientCableDifferential s₁ s₂ dA (w₁ * w₂) i =
      twoRecipientCableDifferential s₁ s₂ dA w₁ i * w₂ +
        w₁ * twoRecipientCableDifferential s₁ s₂ dA w₂ i := by
  have hs1 : s₁.1 * (↑(s₁⁻¹) : A) = 1 := Units.mul_inv s₁
  have hs2 : s₂.1 * (↑(s₂⁻¹) : A) = 1 := Units.mul_inv s₂
  have hd_s1_sq : dA (s₁.1 ^ 2) i = 2 * s₁.1 * dA s₁.1 i := by
    rw [sq, hLeib i s₁.1 s₁.1]; ring
  have hd_s2_sq : dA (s₂.1 ^ 2) i = 2 * s₂.1 * dA s₂.1 i := by
    rw [sq, hLeib i s₂.1 s₂.1]; ring
  ext
  · simp only [twoRecipientCableDifferential, LinearMap.coe_mk, AddHom.coe_mk,
      TwoRecipientCable.mul_c00, TwoRecipientCable.add_c00, map_add, Pi.add_apply,
      hLeib, hd_s1_sq, hd_s2_sq]
    linear_combination
      -(2 * s₁.1 * dA s₁.1 i * w₁.c10 * w₂.c10) * hs1 -
        (2 * s₂.1 * dA s₂.1 i * w₁.c01 * w₂.c01) * hs2 -
        (2 * s₁.1 * s₂.1 ^ 2 * dA s₁.1 i * w₁.c11 * w₂.c11) * hs1 -
        (2 * s₁.1 ^ 2 * s₂.1 * dA s₂.1 i * w₁.c11 * w₂.c11) * hs2
  · simp only [twoRecipientCableDifferential, LinearMap.coe_mk, AddHom.coe_mk,
      TwoRecipientCable.mul_c10, TwoRecipientCable.add_c10, map_add, Pi.add_apply,
      hLeib, hd_s2_sq]
    linear_combination
      -(2 * s₂.1 * dA s₂.1 i * (w₁.c01 * w₂.c11 + w₁.c11 * w₂.c01)) * hs2
  · simp only [twoRecipientCableDifferential, LinearMap.coe_mk, AddHom.coe_mk,
      TwoRecipientCable.mul_c01, TwoRecipientCable.add_c01, map_add, Pi.add_apply,
      hLeib, hd_s1_sq]
    linear_combination
      -(2 * s₁.1 * dA s₁.1 i * (w₁.c10 * w₂.c11 + w₁.c11 * w₂.c10)) * hs1
  · simp only [twoRecipientCableDifferential, LinearMap.coe_mk, AddHom.coe_mk,
      TwoRecipientCable.mul_c11, TwoRecipientCable.add_c11, map_add, Pi.add_apply, hLeib]
    ring

/-- Explicit bijective ring comparison isomorphism
`TwoRecipientCable A (s₁.1²) (s₂.1²) ≃+* ((Fin 2 → Bool) → A)` evaluating `b₁ ↦ ± s₁`,
`b₂ ↦ ± s₂` across the `2² = 4` recipient sign profiles `Fin 2 → Bool` (`X-positive.tex`
Theorem `thm:positive-profiles`). -/
def twoRecipientSignComparisonRingEquiv {A : Type*} [CommRing A]
    {half : A} (h2 : (2 : A) * half = 1) (s₁ s₂ : Aˣ) :
    TwoRecipientCable A (s₁.1 ^ 2) (s₂.1 ^ 2) ≃+* ((Fin 2 → Bool) → A) where
  toFun w ε :=
    w.c00 + boolSign (ε 0) * s₁.1 * w.c10 + boolSign (ε 1) * s₂.1 * w.c01 +
      boolSign (ε 0) * boolSign (ε 1) * s₁.1 * s₂.1 * w.c11
  invFun f :=
    let fTT := f ![true, true]
    let fTF := f ![true, false]
    let fFT := f ![false, true]
    let fFF := f ![false, false]
    ⟨half ^ 2 * (fTT + fTF + fFT + fFF),
     half ^ 2 * (↑(s₁⁻¹) : A) * (fTT + fTF - fFT - fFF),
     half ^ 2 * (↑(s₂⁻¹) : A) * (fTT - fTF + fFT - fFF),
     half ^ 2 * (↑(s₁⁻¹) : A) * (↑(s₂⁻¹) : A) * (fTT - fTF - fFT + fFF)⟩
  left_inv w := by
    have h4 : (4 : A) * half ^ 2 = 1 := by
      calc
        (4 : A) * half ^ 2 = ((2 : A) * half) ^ 2 := by ring
        _ = 1 := by rw [h2, one_pow]
    have hs1 : (↑(s₁⁻¹) : A) * s₁.1 = 1 := Units.inv_mul s₁
    have hs2 : (↑(s₂⁻¹) : A) * s₂.1 = 1 := Units.inv_mul s₂
    ext
    · simp only [boolSign, Matrix.cons_val_zero, Matrix.cons_val_one,
        ↓reduceIte, Bool.false_eq_true]
      linear_combination w.c00 * h4
    · simp only [boolSign, Matrix.cons_val_zero, Matrix.cons_val_one,
        ↓reduceIte, Bool.false_eq_true]
      linear_combination (4 * half ^ 2 * w.c10) * hs1 + w.c10 * h4
    · simp only [boolSign, Matrix.cons_val_zero, Matrix.cons_val_one,
        ↓reduceIte, Bool.false_eq_true]
      linear_combination (4 * half ^ 2 * w.c01) * hs2 + w.c01 * h4
    · simp only [boolSign, Matrix.cons_val_zero, Matrix.cons_val_one,
        ↓reduceIte, Bool.false_eq_true]
      linear_combination
        (4 * half ^ 2 * (↑(s₂⁻¹) : A) * s₂.1 * w.c11) * hs1 +
          (4 * half ^ 2 * w.c11) * hs2 + w.c11 * h4
  right_inv f := by
    have h4 : (4 : A) * half ^ 2 = 1 := by
      calc
        (4 : A) * half ^ 2 = ((2 : A) * half) ^ 2 := by ring
        _ = 1 := by rw [h2, one_pow]
    have hs1 : s₁.1 * (↑(s₁⁻¹) : A) = 1 := Units.mul_inv s₁
    have hs2 : s₂.1 * (↑(s₂⁻¹) : A) = 1 := Units.mul_inv s₂
    funext ε
    have hε : ε = ![ε 0, ε 1] := by
      ext j; fin_cases j <;> rfl
    rw [hε]
    cases ε 0 <;> cases ε 1 <;>
      simp only [boolSign, Matrix.cons_val_zero, Matrix.cons_val_one,
        ↓reduceIte, Bool.false_eq_true]
    · linear_combination
        -(half ^ 2 * (f ![true, true] + f ![true, false] - f ![false, true] - f ![false, false])) * hs1 -
          (half ^ 2 * (f ![true, true] - f ![true, false] + f ![false, true] - f ![false, false])) * hs2 +
          (half ^ 2 * s₂.1 * (↑(s₂⁻¹) : A) *
            (f ![true, true] - f ![true, false] - f ![false, true] + f ![false, false])) * hs1 +
          (half ^ 2 *
            (f ![true, true] - f ![true, false] - f ![false, true] + f ![false, false])) * hs2 +
          f ![false, false] * h4
    · linear_combination
        -(half ^ 2 * (f ![true, true] + f ![true, false] - f ![false, true] - f ![false, false])) * hs1 +
          (half ^ 2 * (f ![true, true] - f ![true, false] + f ![false, true] - f ![false, false])) * hs2 -
          (half ^ 2 * s₂.1 * (↑(s₂⁻¹) : A) *
            (f ![true, true] - f ![true, false] - f ![false, true] + f ![false, false])) * hs1 -
          (half ^ 2 *
            (f ![true, true] - f ![true, false] - f ![false, true] + f ![false, false])) * hs2 +
          f ![false, true] * h4
    · linear_combination
        (half ^ 2 * (f ![true, true] + f ![true, false] - f ![false, true] - f ![false, false])) * hs1 -
          (half ^ 2 * (f ![true, true] - f ![true, false] + f ![false, true] - f ![false, false])) * hs2 -
          (half ^ 2 * s₂.1 * (↑(s₂⁻¹) : A) *
            (f ![true, true] - f ![true, false] - f ![false, true] + f ![false, false])) * hs1 -
          (half ^ 2 *
            (f ![true, true] - f ![true, false] - f ![false, true] + f ![false, false])) * hs2 +
          f ![true, false] * h4
    · linear_combination
        (half ^ 2 * (f ![true, true] + f ![true, false] - f ![false, true] - f ![false, false])) * hs1 +
          (half ^ 2 * (f ![true, true] - f ![true, false] + f ![false, true] - f ![false, false])) * hs2 +
          (half ^ 2 * s₂.1 * (↑(s₂⁻¹) : A) *
            (f ![true, true] - f ![true, false] - f ![false, true] + f ![false, false])) * hs1 +
          (half ^ 2 *
            (f ![true, true] - f ![true, false] - f ![false, true] + f ![false, false])) * hs2 +
          f ![true, true] * h4
  map_mul' x y := by
    funext ε
    have hb0 : (boolSign (ε 0) : A) ^ 2 = 1 := boolSign_sq (ε 0)
    have hb1 : (boolSign (ε 1) : A) ^ 2 = 1 := boolSign_sq (ε 1)
    simp only [TwoRecipientCable.mul_c00, TwoRecipientCable.mul_c10,
      TwoRecipientCable.mul_c01, TwoRecipientCable.mul_c11, Pi.mul_apply]
    linear_combination
      -(s₁.1 ^ 2 * x.c10 * y.c10 + s₁.1 ^ 2 * boolSign (ε 1) * s₂.1 * (x.c10 * y.c11 + x.c11 * y.c10)) * hb0 -
        (s₂.1 ^ 2 * x.c01 * y.c01 + s₂.1 ^ 2 * boolSign (ε 0) * s₁.1 * (x.c01 * y.c11 + x.c11 * y.c01)) * hb1 -
        (s₁.1 ^ 2 * s₂.1 ^ 2 * x.c11 * y.c11 * (boolSign (ε 1) : A) ^ 2) * hb0 -
        (s₁.1 ^ 2 * s₂.1 ^ 2 * x.c11 * y.c11) * hb1
  map_add' x y := by
    funext ε
    simp only [TwoRecipientCable.add_c00, TwoRecipientCable.add_c10,
      TwoRecipientCable.add_c01, TwoRecipientCable.add_c11, Pi.add_apply]
    ring

/-- The two-recipient cable-to-4-sign-profile comparison upgraded to a `k`-linear isomorphism
`TwoRecipientCable A (s₁.1²) (s₂.1²) ≃ₗ[k] ((Fin 2 → Bool) → A)`. -/
def twoRecipientSignComparisonLinearEquiv {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
    {half : A} (h2 : (2 : A) * half = 1) (s₁ s₂ : Aˣ) :
    TwoRecipientCable A (s₁.1 ^ 2) (s₂.1 ^ 2) ≃ₗ[k] ((Fin 2 → Bool) → A) where
  toFun := twoRecipientSignComparisonRingEquiv h2 s₁ s₂
  invFun := (twoRecipientSignComparisonRingEquiv h2 s₁ s₂).symm
  left_inv := (twoRecipientSignComparisonRingEquiv h2 s₁ s₂).left_inv
  right_inv := (twoRecipientSignComparisonRingEquiv h2 s₁ s₂).right_inv
  map_add' := (twoRecipientSignComparisonRingEquiv h2 s₁ s₂).map_add
  map_smul' r w := by
    funext ε
    change (r • w).c00 + boolSign (ε 0) * s₁.1 * (r • w).c10 +
        boolSign (ε 1) * s₂.1 * (r • w).c01 +
        boolSign (ε 0) * boolSign (ε 1) * s₁.1 * s₂.1 * (r • w).c11 =
      r • (w.c00 + boolSign (ε 0) * s₁.1 * w.c10 + boolSign (ε 1) * s₂.1 * w.c01 +
        boolSign (ε 0) * boolSign (ε 1) * s₁.1 * s₂.1 * w.c11)
    simp only [TwoRecipientCable.smul_c00, TwoRecipientCable.smul_c10,
      TwoRecipientCable.smul_c01, TwoRecipientCable.smul_c11, Algebra.smul_def]
    ring

/-- **Exact Intertwining of the Un-Decomposed Cable Connection `∇` with `profileCoordMap dA 2`
(`X-positive.tex` Theorem `thm:positive-profiles`)**:
under `twoRecipientSignComparisonLinearEquiv h2 s₁ s₂`, the logarithmic Gauss–Manin connection
`twoRecipientCableDifferential s₁ s₂ dA` (`∇ b_r = (s_r⁻¹ dA s_r) b_r`) diagonalizes strictly
into the coordinatewise differential `profileCoordMap dA 2` across the `4` sign profiles. -/
theorem twoRecipientSignComparison_intertwines_differential
    {k A ι : Type*} [CommRing k] [CommRing A] [Algebra k A]
    {half : A} (h2 : (2 : A) * half = 1) (s₁ s₂ : Aˣ)
    (dA : A →ₗ[k] (ι → A))
    (hLeib : ∀ (i : ι) (x y : A), dA (x * y) i = dA x i * y + x * dA y i)
    (w : TwoRecipientCable A (s₁.1 ^ 2) (s₂.1 ^ 2)) (i : ι) (ε : Fin 2 → Bool) :
    twoRecipientSignComparisonLinearEquiv (k := k) h2 s₁ s₂
        (twoRecipientCableDifferential s₁ s₂ dA w i) ε =
      (profileCoordMap dA 2 (twoRecipientSignComparisonLinearEquiv (k := k) h2 s₁ s₂ w) ε) i := by
  have hs1 : s₁.1 * (↑(s₁⁻¹) : A) = 1 := Units.mul_inv s₁
  have hs2 : s₂.1 * (↑(s₂⁻¹) : A) = 1 := Units.mul_inv s₂
  have hd_one : dA 1 i = 0 := by
    have h1 := hLeib i 1 1
    rw [one_mul] at h1
    linear_combination -h1
  have hd_sign : ∀ b : Bool, dA (boolSign b : A) i = 0 := by
    intro b
    cases b
    · change dA (-1 : A) i = 0
      rw [map_neg, Pi.neg_apply, hd_one, neg_zero]
    · exact hd_one
  change dA w.c00 i +
      boolSign (ε 0) * s₁.1 * (dA w.c10 i + (↑(s₁⁻¹) : A) * dA s₁.1 i * w.c10) +
      boolSign (ε 1) * s₂.1 * (dA w.c01 i + (↑(s₂⁻¹) : A) * dA s₂.1 i * w.c01) +
      boolSign (ε 0) * boolSign (ε 1) * s₁.1 * s₂.1 *
        (dA w.c11 i + ((↑(s₁⁻¹) : A) * dA s₁.1 i + (↑(s₂⁻¹) : A) * dA s₂.1 i) * w.c11) =
    dA (w.c00 + boolSign (ε 0) * s₁.1 * w.c10 + boolSign (ε 1) * s₂.1 * w.c01 +
      boolSign (ε 0) * boolSign (ε 1) * s₁.1 * s₂.1 * w.c11) i
  simp only [map_add, Pi.add_apply, hLeib, hd_sign, zero_mul]
  linear_combination
    (boolSign (ε 0) * dA s₁.1 i * w.c10) * hs1 +
      (boolSign (ε 1) * dA s₂.1 i * w.c01) * hs2 +
      (boolSign (ε 0) * boolSign (ε 1) * s₂.1 * dA s₁.1 i * w.c11) * hs1 +
      (boolSign (ε 0) * boolSign (ε 1) * s₁.1 * dA s₂.1 i * w.c11) * hs2

/-- **Induced `k`-Linear Isomorphism of Horizontal Kernels Between the Un-Decomposed
Two-Recipient Glued Cable Algebra and `ker(profileCoordMap dA 2)`**:
`ker(twoRecipientCableDifferential s₁ s₂ dA) ≃ₗ[k] ker(profileCoordMap dA 2)`. -/
def twoRecipientCableKernelEquiv
    {k A ι : Type*} [CommRing k] [CommRing A] [Algebra k A]
    {half : A} (h2 : (2 : A) * half = 1) (s₁ s₂ : Aˣ)
    (dA : A →ₗ[k] (ι → A))
    (hLeib : ∀ (i : ι) (x y : A), dA (x * y) i = dA x i * y + x * dA y i) :
    LinearMap.ker (twoRecipientCableDifferential s₁ s₂ dA) ≃ₗ[k]
      LinearMap.ker (profileCoordMap dA 2) := by
  let Φ := twoRecipientSignComparisonLinearEquiv (k := k) h2 s₁ s₂
  have hmem_fwd : ∀ w : TwoRecipientCable A (s₁.1 ^ 2) (s₂.1 ^ 2),
      w ∈ LinearMap.ker (twoRecipientCableDifferential s₁ s₂ dA) →
        Φ w ∈ LinearMap.ker (profileCoordMap dA 2) := by
    intro w hw
    rw [LinearMap.mem_ker] at hw ⊢
    funext ε i
    have hi : twoRecipientCableDifferential s₁ s₂ dA w i = 0 := by rw [hw]; rfl
    rw [← twoRecipientSignComparison_intertwines_differential h2 s₁ s₂ dA hLeib w i ε,
      hi, map_zero]
    rfl
  have hmem_bwd : ∀ f : (Fin 2 → Bool) → A,
      f ∈ LinearMap.ker (profileCoordMap dA 2) →
        Φ.symm f ∈ LinearMap.ker (twoRecipientCableDifferential s₁ s₂ dA) := by
    intro f hf
    rw [LinearMap.mem_ker] at hf ⊢
    funext i
    apply Φ.injective
    rw [Pi.zero_apply, map_zero]
    funext ε
    have hfi : (profileCoordMap dA 2 f ε) i = 0 := by rw [hf]; rfl
    rw [twoRecipientSignComparison_intertwines_differential h2 s₁ s₂ dA hLeib (Φ.symm f) i ε,
      Φ.apply_symm_apply, hfi]
    rfl
  exact
    { toFun := fun w => ⟨Φ w.1, hmem_fwd w.1 w.2⟩
      invFun := fun f => ⟨Φ.symm f.1, hmem_bwd f.1 f.2⟩
      left_inv := fun w => Subtype.ext (Φ.symm_apply_apply w.1)
      right_inv := fun f => Subtype.ext (Φ.apply_symm_apply f.1)
      map_add' := fun w₁ w₂ => Subtype.ext (map_add Φ w₁.1 w₂.1)
      map_smul' := fun r w => Subtype.ext (map_smul Φ r w.1) }

section ConcreteBar45TwoRecipient

attribute [local instance] quadCoverAlgebra

/-- **Concrete Two-Recipient (`m = 2`) Un-Decomposed Cable Kernel Isomorphism Onto
`Bar45HorizontalKernel k 2`**:
for the concrete bivariate Bar-`45` match ring
`A₄₅ = QuadExt (MvPolynomial (Fin 2) k) 0 (knotBar45BivariatePoly 2 3 1 2)` and *any* two seam
units `s₁, s₂ : A₄₅ˣ`, the horizontal kernel of `twoRecipientCableDifferential` on the
un-decomposed glued cable algebra `TwoRecipientCable A₄₅ (s₁.1²) (s₂.1²)` is `k`-linearly
isomorphic to **`Bar45HorizontalKernel k 2`** (`≃ₗ[k] ((Fin 2 → Bool) → k)`). -/
noncomputable def concreteBar45TwoRecipientCableKernelEquiv
    {k : Type*} [Field k] [CharZero k]
    (s₁ s₂ : (QuadExt (MvPolynomial (Fin 2) k) 0
      (knotBar45BivariatePoly (2 : k) 3 1 2))ˣ) :
    let F := knotBar45BivariatePoly (2 : k) 3 1 2
    let dBar45 := scaledQuadCoverFirstJetDifferential (MvPolynomial.C (2⁻¹ : k)) F
      (fun i => (MvPolynomial.pderiv i).toLinearMap)
    LinearMap.ker (twoRecipientCableDifferential s₁ s₂ dBar45) ≃ₗ[k]
      Bar45HorizontalKernel k 2 := by
  let R := MvPolynomial (Fin 2) k
  let F := knotBar45BivariatePoly (2 : k) 3 1 2
  let halfR : R := MvPolynomial.C (2⁻¹ : k)
  have h2R : (2 : R) * halfR = 1 := by
    change (2 : R) * MvPolynomial.C (2⁻¹ : k) = 1
    rw [← map_ofNat MvPolynomial.C 2, ← map_mul,
      mul_inv_cancel₀ (two_ne_zero : (2 : k) ≠ 0), map_one]
  let halfA : QuadExt R 0 F := QuadExt.ofBase halfR
  have h2A : (2 : QuadExt R 0 F) * halfA = 1 := by
    have hre2 : (2 : QuadExt R 0 F).re = (2 : R) := by
      rw [← (one_add_one_eq_two : (1 : QuadExt R 0 F) + 1 = 2)]
      change (1 : R) + 1 = 2
      exact one_add_one_eq_two
    have him2 : (2 : QuadExt R 0 F).im = (0 : R) := by
      rw [← (one_add_one_eq_two : (1 : QuadExt R 0 F) + 1 = 2)]
      change (0 : R) + 0 = 0
      exact add_zero 0
    apply QuadExt.ext
    · simp [halfA, QuadExt.ofBase, hre2, h2R]
    · simp [halfA, QuadExt.ofBase, him2]
  let dBar45 := scaledQuadCoverFirstJetDifferential halfR F
    (fun i => (MvPolynomial.pderiv i).toLinearMap)
  have hLeib45 : ∀ (i : Fin 2) (x y : QuadExt R 0 F),
      dBar45 (x * y) i = dBar45 x i * y + x * dBar45 y i := by
    intro i x y
    have hp_re := Derivation.leibniz (MvPolynomial.pderiv i) x.re y.re
    have hp_im := Derivation.leibniz (MvPolynomial.pderiv i) x.im y.im
    have hp_Fxy := Derivation.leibniz (MvPolynomial.pderiv i) (F * x.im) y.im
    have hp_Fx := Derivation.leibniz (MvPolynomial.pderiv i) F x.im
    have hp_xre_yim := Derivation.leibniz (MvPolynomial.pderiv i) x.re y.im
    have hp_xim_yre := Derivation.leibniz (MvPolynomial.pderiv i) x.im y.re
    simp only [smul_eq_mul] at hp_re hp_im hp_Fxy hp_Fx hp_xre_yim hp_xim_yre
    apply QuadExt.ext
    · change F * MvPolynomial.pderiv i (x.re * y.re + F * x.im * y.im) =
        (F * MvPolynomial.pderiv i x.re) * y.re +
          F * (F * MvPolynomial.pderiv i x.im + x.im * halfR * MvPolynomial.pderiv i F) * y.im +
          (x.re * (F * MvPolynomial.pderiv i y.re) +
            F * x.im * (F * MvPolynomial.pderiv i y.im + y.im * halfR * MvPolynomial.pderiv i F))
      rw [map_add, hp_re, hp_Fxy, hp_Fx]
      linear_combination -(F * x.im * y.im * MvPolynomial.pderiv i F) * h2R
    · change F * MvPolynomial.pderiv i (x.re * y.im + x.im * y.re + 0 * x.im * y.im) +
          (x.re * y.im + x.im * y.re + 0 * x.im * y.im) * halfR * MvPolynomial.pderiv i F =
        (F * MvPolynomial.pderiv i x.re) * y.im +
          (F * MvPolynomial.pderiv i x.im + x.im * halfR * MvPolynomial.pderiv i F) * y.re +
          0 +
          (x.re * (F * MvPolynomial.pderiv i y.im + y.im * halfR * MvPolynomial.pderiv i F) +
            x.im * (F * MvPolynomial.pderiv i y.re) + 0)
      simp only [zero_mul, add_zero]
      rw [map_add, hp_xre_yim, hp_xim_yre]
      ring
  exact twoRecipientCableKernelEquiv h2A s₁ s₂ dBar45 hLeib45

end ConcreteBar45TwoRecipient

/-! ### Subsection 3.3: `3 × 3` `𝔰𝔩₂` Adjoint Trace Identity, Vertical-Cleaving Unipotent-Belt Exclusion Synthesis, and Concrete `9 × 9` `SL₂(ℤ)` Non-Vanishing Gram Witness (`X-charge.tex` §6.1 & `X-vertical.tex` §7.3) -/

/-- Explicit `3 × 3` adjoint action matrix `Ad(G)` of a `2 × 2` determinant-one matrix
`G = !![a, b; c, d]` in the basis `[E, F, H]` of `𝔰𝔩₂`. -/
def sl2AdjointMatrix {R : Type*} [CommRing R] (G : Matrix (Fin 2) (Fin 2) R) :
    Matrix (Fin 3) (Fin 3) R :=
  let a := G 0 0; let b := G 0 1; let c := G 1 0; let d := G 1 1
  !![a ^ 2, -(b ^ 2), -(2 * a * b);
     -(c ^ 2), d ^ 2, 2 * c * d;
     -(a * c), b * d, a * d + b * c]

/-- **Projective Adjoint Trace Formula (`X-charge.tex` §6.1 & `X-vertical.tex` §7.3)**:
for any two determinant-one `2 × 2` matrices `G₁, G₂` over *any* commutative ring `R`,
`tr_{𝔰𝔩₂}(Ad(G₁) Ad(G₂)) = (tr(G₁ G₂))² - 1` (certifying why `End(𝔰𝔩₂)` has dimension `3² = 9`
and why the `9 × 9` Gram matrix `((G_a * G_b).trace)² - 1` tests spanning of `End(𝔰𝔩₂)`). -/
theorem sl2AdjointMatrix_trace_mul_eq_trace_sq_sub_one {R : Type*} [CommRing R]
    (G₁ G₂ : Matrix (Fin 2) (Fin 2) R)
    (hd1 : G₁.det = 1) (hd2 : G₂.det = 1) :
    (sl2AdjointMatrix G₁ * sl2AdjointMatrix G₂).trace = ((G₁ * G₂).trace) ^ 2 - 1 := by
  have h1 : G₁ 0 0 * G₁ 1 1 - G₁ 0 1 * G₁ 1 0 = 1 := by
    simpa [Matrix.det_fin_two] using hd1
  have h2 : G₂ 0 0 * G₂ 1 1 - G₂ 0 1 * G₂ 1 0 = 1 := by
    simpa [Matrix.det_fin_two] using hd2
  simp [sl2AdjointMatrix, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Fin.sum_univ_three, Fin.sum_univ_two]
  linear_combination
    (-G₂ 0 0*G₂ 1 1 + G₂ 0 1*G₂ 1 0) * h1 + (-1) * h2

/-- **End-to-End Synthesis Excluding Nontrivial Unipotent Compression Belts
(`X-charge.tex` §6.1 Lemma `ch:belt` & `X-vertical.tex` §7.3 Lemma `lem:vertical-move`)**:
composes `unipotent_belt_fixes_invariant_line` with `upper_triangular_adjoint_gram_det_zero`:
over *any* integral domain `K` with `(2 : K) ≠ 0`, if `G : Fin 9 → Matrix (Fin 2) (Fin 2) K` are
nine determinant-one matrices whose `9 × 9` adjoint Gram matrix
`M a b := ((G a * G b).trace)² - 1` has **`M.det ≠ 0`**, then `G` **cannot** simultaneously
satisfy the capped-bank belt identities `((G a * U).trace)² = (G a).trace²` and
`((G a * mat2Adj U).trace)² = (G a).trace²` against `U = unipotentBeltMatrix K`. -/
theorem nontrivial_unipotent_belt_excluded_by_gram_det_ne_zero
    {K : Type*} [CommRing K] [IsDomain K] (h2 : (2 : K) ≠ 0)
    (G : Fin 9 → Matrix (Fin 2) (Fin 2) K)
    (hdet : ∀ a : Fin 9, (G a).det = 1)
    (hGram : (Matrix.of (fun a b : Fin 9 => ((G a * G b).trace) ^ 2 - 1)).det ≠ 0) :
    ¬ (∀ a : Fin 9,
        ((G a * unipotentBeltMatrix K).trace) ^ 2 = ((G a).trace) ^ 2 ∧
          ((G a * mat2Adj (unipotentBeltMatrix K)).trace) ^ 2 = ((G a).trace) ^ 2) := by
  intro hbelt
  have hup : ∀ a : Fin 9, G a 1 0 = 0 := fun a =>
    (unipotent_belt_fixes_invariant_line h2 (G a) (hbelt a).1 (hbelt a).2).2.2.2
  exact hGram (upper_triangular_adjoint_gram_det_zero G hup hdet)

/-- Nine concrete `SL₂(ℤ)` basepoint matrices (`I, T, T⁻¹, L, S, S T, T S, L T, T⁻¹ L⁻¹`) whose
adjoint images `Ad(G_a)` span `End(𝔰𝔩₂)` (`9 × 9` Gram determinant `-36864 ≠ 0`). -/
def concreteNineSL2Words (a : Fin 9) : Matrix (Fin 2) (Fin 2) ℤ :=
  match a.1 with
  | 0 => !![1, 0; 0, 1]
  | 1 => !![1, 1; 0, 1]
  | 2 => !![1, -1; 0, 1]
  | 3 => !![1, 0; 1, 1]
  | 4 => !![0, -1; 1, 0]
  | 5 => !![0, -1; 1, 1]
  | 6 => !![1, -1; 1, 0]
  | 7 => !![1, 1; 1, 2]
  | _ => !![2, -1; -1, 1]

/-- Integer `9 × 9` adjoint Gram matrix `M a b = ((G_a G_b).trace)² - 1` of
`concreteNineSL2Words`. -/
def concreteNineSL2GramInt : Matrix (Fin 9) (Fin 9) ℤ :=
  fun a b => ((concreteNineSL2Words a * concreteNineSL2Words b).trace) ^ 2 - 1

/-- Exact `24`-scaled integer inverse `N = 24 · M⁻¹` of `concreteNineSL2GramInt`
(`M * N = 24 • I₉`). -/
def concreteNineSL2GramScaledInv : Matrix (Fin 9) (Fin 9) ℤ :=
  fun i j =>
    let row : Fin 9 → ℤ :=
      match i.1 with
      | 0 => ![66, 0, 18, -18, 6, 9, 0, -6, -15]
      | 1 => ![0, 0, -12, 12, 0, -3, 3, -3, 3]
      | 2 => ![18, -12, 18, 18, 54, -24, -27, -3, -6]
      | 3 => ![-18, 12, 18, 18, 18, -15, -12, -6, -3]
      | 4 => ![6, 0, 54, 18, 66, -27, -36, -6, -15]
      | 5 => ![9, -3, -24, -15, -27, 12, 21, 4, 5]
      | 6 => ![0, 3, -27, -12, -36, 21, 18, 2, 7]
      | 7 => ![-6, -3, -3, -6, -6, 4, 2, 4, 2]
      | _ => ![-15, 3, -6, -3, -15, 5, 7, 2, 4]
    row j

theorem concreteNineSL2GramInt_mul_scaledInv :
    concreteNineSL2GramInt * concreteNineSL2GramScaledInv =
      (24 : ℤ) • (1 : Matrix (Fin 9) (Fin 9) ℤ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- **Concrete `9 × 9` `SL₂` Adjoint Gram Non-Vanishing (`det ≠ 0`) and Unipotent-Belt Exclusion**:
1. Every matrix `concreteNineSL2Words a` (`a : Fin 9`) has `det = 1`,
2. Over `ℤ`, `concreteNineSL2GramInt.det ≠ 0`, and
3. Over *every* integral domain `K` with `(2 : K) ≠ 0` and `(3 : K) ≠ 0` (including every
   characteristic-zero field or domain), the mapped `9 × 9` Gram matrix has **`det ≠ 0`** and
   **unconditionally excludes** simultaneous capped-bank squared-trace invariance with
   `unipotentBeltMatrix K` and its inverse. -/
theorem concreteNineSL2Words_gram_det_ne_zero_and_excludes_belt :
    (∀ a : Fin 9, (concreteNineSL2Words a).det = 1) ∧
      concreteNineSL2GramInt.det ≠ 0 ∧
      (∀ {K : Type*} [CommRing K] [IsDomain K], (2 : K) ≠ 0 → (3 : K) ≠ 0 →
        let GK : Fin 9 → Matrix (Fin 2) (Fin 2) K :=
          fun a => (concreteNineSL2Words a).map (Int.castRingHom K)
        let MK : Matrix (Fin 9) (Fin 9) K :=
          Matrix.of (fun a b : Fin 9 => ((GK a * GK b).trace) ^ 2 - 1)
        (∀ a : Fin 9, (GK a).det = 1) ∧
          MK.det ≠ 0 ∧
          ¬ (∀ a : Fin 9,
              ((GK a * unipotentBeltMatrix K).trace) ^ 2 = ((GK a).trace) ^ 2 ∧
                ((GK a * mat2Adj (unipotentBeltMatrix K)).trace) ^ 2 = ((GK a).trace) ^ 2)) := by
  have hdet_int : ∀ a : Fin 9, (concreteNineSL2Words a).det = 1 := by
    intro a; fin_cases a <;> decide
  have hmul_det : concreteNineSL2GramInt.det * concreteNineSL2GramScaledInv.det = (24 : ℤ) ^ 9 := by
    have h := congrArg Matrix.det concreteNineSL2GramInt_mul_scaledInv
    rw [Matrix.det_mul, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one] at h
    exact h
  have hgram_int_ne : concreteNineSL2GramInt.det ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hmul_det
    norm_num at hmul_det
  refine ⟨hdet_int, hgram_int_ne, ?_⟩
  intro K _ _ h2 h3 GK MK
  have hdet_K : ∀ a : Fin 9, (GK a).det = 1 := by
    intro a
    dsimp only [GK]
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, hdet_int a, map_one]
  have hMK_eq : MK = concreteNineSL2GramInt.map (Int.castRingHom K) := by
    ext a b
    dsimp only [MK, GK, concreteNineSL2GramInt, Matrix.of_apply, Matrix.map_apply]
    rw [← Matrix.map_mul]
    simp [Matrix.trace, Fin.sum_univ_two]
  have h24_K : (24 : K) ≠ 0 := by
    have hfac : (24 : K) = 2 * (2 * (2 * 3)) := by norm_num
    rw [hfac]
    exact mul_ne_zero h2 (mul_ne_zero h2 (mul_ne_zero h2 h3))
  have hMK_det_ne : MK.det ≠ 0 := by
    intro h0
    have hcast := congrArg (Int.castRingHom K) hmul_det
    rw [map_mul, RingHom.map_det, RingHom.mapMatrix_apply, ← hMK_eq, h0, zero_mul, map_pow] at hcast
    have h24_cast : (Int.castRingHom K) 24 = (24 : K) := by norm_num
    rw [h24_cast] at hcast
    exact pow_ne_zero 9 h24_K hcast.symm
  exact ⟨hdet_K, hMK_det_ne,
    nontrivial_unipotent_belt_excluded_by_gram_det_ne_zero h2 GK hdet_K hMK_det_ne⟩

end QuotientChargeGluedCableAndAdjointGram

end TruthMines.SmoothPoincare4D
