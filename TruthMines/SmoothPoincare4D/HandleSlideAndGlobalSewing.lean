/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Truth Mines Campaign
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TruthMines.SmoothPoincare4D.Reidemeister3AndPantsCurrents

/-!
# 4D 2-Handle Band / Handle-Slide Cobordism Invariance & Global Sewing Injectivity Audit (Pillar XIII)

This module advances the `TruthMines.SmoothPoincare4D` campaign to **Pillar XIII**, machine-checking:

1. **4D 2-Handle Band / Saddle Chain Maps, Mapping-Cone Homotopy Functoriality, and Handle-Slide
   Cobordism Invariance Over `QuadExt R h t` (`X-planar.tex` §5.2 & Ren Dec 2026 §§2–3)**:
   * Formalizes `ChainMap3`, `ChainHomotopy3`, and `ChainHomotopy3.H0Map_eq` (chain-homotopic maps
     induce strictly equal `R`-linear maps on degree-`0` cohomology over *every* commutative ring),
     together with `ChainMap4`, `ChainHomotopy4`, and the general two-sided equivalence constructor
     `ChainHomotopyEquiv4.ofLeftRightHomotopyInverse`.
   * Constructs the 4D 2-handle surgery / band-attachment mapping cone
     `mappingConeComplex4 : ChainMap3 A B → ChainComplex4 R` and proves **side-condition-free
     mapping-cone homotopy functoriality** over *every* commutative ring `R`:
     - `mappingCone_chainHomotopyEquiv_of_homotopic` (band-isotopy / chain-homotopy invariance of
       2-handle mapping cones via an explicit strict block-shear chain isomorphism),
     - `mappingCone_chainHomotopyEquiv_of_targetEquiv` (post-band target equivalence invariance
       `Cone(φ) ≃_h Cone(E ∘ φ)` for *any* `ChainHomotopyEquiv3 B B'`), and
     - `mappingCone_chainHomotopyEquiv_of_sourceEquiv` (pre-band source equivalence invariance
       `Cone(φ ∘ E) ≃_h Cone(φ)` for *any* `ChainHomotopyEquiv3 A' A`).
   * Applies mapping-cone functoriality to concrete deformed `(h, t)` 2-handle saddle attachments
     over `QuadExt R h t`, proving **`handleSlide_twoHandleCone_chainHomotopyEquiv`** (division-free
     chain-homotopy invariance of 4D 2-handle band cones under sliding an attaching circle over a
     parallel 2-handle via the 2-crossing Reidemeister-II movie, post-band sliding, and
     Reidemeister-I framing-curl push-off twists, inducing `H⁰..H³` cohomology isomorphisms) and
     **`braidBandSlide_reidemeister3_intertwines`** (3-strand crossing band-slide compatibility).

2. **Global Sewing, Characteristic-Zero Torus Detection Transcendence, Multi-Recipient Joint Tangent
   vs. Summed Translation Audit, and DVR Good-Reduction Profile Descent (`X-close.tex` §§11–13)**:
   * **Sign-Sector Splitting (`X-close.tex` §11.1 `sew:signs`)**: proves `seamSectorLinearEquiv`
     and `seamSector_mul_compat` (`F' ≃ₗ[F'] F₁^χ` via `x ↦ x · p_χ` with exact inverse
     `w ↦ 2 * w.1.re` over any commutative ring `F'` with `2 · half = 1`), paired with the
     characteristic-`2` nilpotent collapse `seamSector_splitting_fails_in_char_two`.
   * **Normalized Sewing Bar `H⁰` Injection & Torus Detection (`X-close.tex` §11.2 Theorems
     `sew:inj` & `X:detection`)**: proves `skeletal_bar_H0_injective_of_layer_H_neg_one_zero`
     (paired with `skeletal_bar_H0_not_injective_counterexample` when `H⁻¹(Q_n) ≠ 0`) and
     **`transcendental_and_torus_detection_of_derivation_ne_zero`**: over *any* characteristic-zero
     field `k` and integral domain `A`, `D t ≠ 0` under a `k`-linear derivation `D : A →ₗ[k] A`
     **unconditionally forces `Transcendental k t`** (`∀ P : Polynomial k, aeval t P = 0 → P = 0`),
     `LinearIndependent k (fun j : ℕ => t ^ j)`, and `k`-linear independence of all parallel cap-torus
     classes `{c_j}_{j ∈ ℕ}` whenever `α(c_j) = ι(t^j)` with `ι` injective (`sew:inj`) — paired with
     the positive-characteristic inseparable counterexample
     `derivation_ne_zero_not_transcendental_in_char_two` (`𝔽₂[T]` over `𝔽₂[T²]`).
   * **All-Plus Sector Horizontal Isolation & Multi-Recipient Joint Derivation Audit (`X-close.tex`
     §§12.2–12.3 `sew:finish`, `sew:product`, `X:profile`)**: proves
     `allPlus_sector_filtered_horizontal_equiv` (paired with off-plus vacuum counterexample) and
     `joint_independent_pderiv_vs_summed_translation_audit`, explaining and certifying why a summed
     scalar operator `∂₁ ⊗ id + id ⊗ ∂₂` acquires spurious off-diagonal horizontal classes even for
     nilpotent `∂_r` (`e₀₁ - e₁₀` on `k² ⊗ k²`, and `T₁ - T₂ ∉ k` on `k[T₁, T₂]`), whereas the
     universal tangent-tuple first-jet differential `(∂₁, ∂₂)` isolates `k^Ω` (`dim_k = 2^m`).
   * **DVR Good-Reduction Integral Sign-Profile Descent (`X-close.tex` §13 Corollary
     `cor:modular-integral` & Theorem `X:profile`(4))**: proves
     `good_reduction_integral_sign_profiles_and_mod_pi_independence` (`V`-integral sign projectors
     reducing to `k`-linearly independent orthogonal idempotents mod `π` when `res(x X) ∈ kˣ`),
     contrasted with `bad_reduction_leg_vanishing_mod_pi_nilpotent_collapse` (`res(x) = 0` collapses
     the reduced fiber to `k[b]/(b²)` with zero non-scalar involutions).

3. **Empty-Filling Seam Orientation vs. Paired Cable Sign Profiles, Faithful `𝔰𝔩₂[u]` Current
   Extension Discharging `hdiv`, and `FreeGroup (Fin 2)` Gram Specialization Transfer**:
   * `seam_single_flip_vs_cable_pair_allPlus_invariance` certifies sharpness of the empty-filling
     orientation calibration `∏_i b_i = ∏_ℓ t_ℓ` (exhibiting an unpaired single-seam `ℚ` witness
     with `u = -1 ≠ 1` satisfying all quadratic seam-slot equations) while proving that every
     matched cable-bar double-seam sign flip (`seams {6, 7}`, `(boolSign ε)² = 1`) preserves
     `∏_i b_i = ∏_ℓ t_ℓ` and evaluates to `u_r = +1` across all `m` recipients and all `2^m` cable
     sign profiles `ε : Fin m → Bool`.
   * `concrete_pants_current_extension_discharges_hdiv_and_cokernel_injective` constructs a faithful
     torsion-free `𝔰𝔩₂[u]` current extension `PantsCurrentModule = Polynomial ℤ × (Sl2Gen → Polynomial ℤ)`
     satisfying `[H₁, E_l] = 2 E_{l+1}`, `[H₁, F_l] = -2 F_{l+1}`, `[E₁, F_l] = H_{l+1}`,
     `[Y_{l+1}, dM] = (l + 1) Y_l`, finite cutoff, and `M^P = 0`, deriving `dM`/`dC` injectivity,
     `K` injectivity, `hdiv`, nontriviality of the graded cokernel, and injectivity of
     `leadingDerivGradedCokernel` end-to-end with zero uninstantiated hypotheses.
   * `sl2PairRep_concreteNineFreeWords_specialization_excludes_belt` expresses all nine matrices of
     `concreteNineSL2Words` as length-`≤ 3` words in `FreeGroup (Fin 2)` on the elementary `SL₂(ℤ)`
     shears `(E_+, E_-)`, transferring `9 × 9` adjoint Gram determinant non-vanishing and unipotent-belt
     exclusion to any two-generator `SL₂(R)` representation admitting a basepoint specialization to
     `(E_+, E_-)`.

All proofs are 100% self-contained against Mathlib, with zero `sorry`, zero `native_decide`, and
zero custom axioms.
-/

noncomputable section

namespace TruthMines.SmoothPoincare4D

/-! ## Section 1: 4D 2-Handle Band / Saddle Chain Maps, Mapping-Cone Functoriality, and Handle-Slide Cobordism Invariance -/

section HandleSlideAndMappingCones

/-- `R`-linear cochain map between 3-term cochain complexes (`CNeg → CZero → CPos`), representing a
4D link cobordism (such as an elementary 2-handle band / saddle attachment). -/
@[ext]
structure ChainMap3 {R : Type*} [CommRing R] (C D : ChainComplex3 R) where
  fNeg : C.CNeg →ₗ[R] D.CNeg
  fZero : C.CZero →ₗ[R] D.CZero
  fPos : C.CPos →ₗ[R] D.CPos
  comm_neg : D.dNeg.comp fNeg = fZero.comp C.dNeg
  comm_zero : D.dZero.comp fZero = fPos.comp C.dZero

/-- Identity 3-term cochain map. -/
def ChainMap3.id {R : Type*} [CommRing R] (C : ChainComplex3 R) : ChainMap3 C C where
  fNeg := LinearMap.id
  fZero := LinearMap.id
  fPos := LinearMap.id
  comm_neg := by apply LinearMap.ext; intro _; rfl
  comm_zero := by apply LinearMap.ext; intro _; rfl

/-- Composition of 3-term cochain maps (`ψ ∘ φ`). -/
def ChainMap3.comp {R : Type*} [CommRing R] {A B C : ChainComplex3 R}
    (ψ : ChainMap3 B C) (φ : ChainMap3 A B) : ChainMap3 A C where
  fNeg := ψ.fNeg.comp φ.fNeg
  fZero := ψ.fZero.comp φ.fZero
  fPos := ψ.fPos.comp φ.fPos
  comm_neg := by
    rw [← LinearMap.comp_assoc, ψ.comm_neg, LinearMap.comp_assoc, φ.comm_neg,
      ← LinearMap.comp_assoc]
  comm_zero := by
    rw [← LinearMap.comp_assoc, ψ.comm_zero, LinearMap.comp_assoc, φ.comm_zero,
      ← LinearMap.comp_assoc]

/-- Forward `ChainMap3` underlying a `ChainHomotopyEquiv3`. -/
def ChainHomotopyEquiv3.toChainMap {R : Type*} [CommRing R] {C D : ChainComplex3 R}
    (E : ChainHomotopyEquiv3 C D) : ChainMap3 C D where
  fNeg := E.fNeg
  fZero := E.fZero
  fPos := E.fPos
  comm_neg := E.f_comm_neg
  comm_zero := E.f_comm_zero

/-- Backward `ChainMap3` underlying a `ChainHomotopyEquiv3`. -/
def ChainHomotopyEquiv3.invChainMap {R : Type*} [CommRing R] {C D : ChainComplex3 R}
    (E : ChainHomotopyEquiv3 C D) : ChainMap3 D C where
  fNeg := E.gNeg
  fZero := E.gZero
  fPos := E.gPos
  comm_neg := E.g_comm_neg
  comm_zero := E.g_comm_zero

/-- Symmetry of `ChainHomotopyEquiv3` (`C ≃_h D → D ≃_h C`). -/
def ChainHomotopyEquiv3.symm {R : Type*} [CommRing R] {C D : ChainComplex3 R}
    (E : ChainHomotopyEquiv3 C D) : ChainHomotopyEquiv3 D C where
  fNeg := E.gNeg
  fZero := E.gZero
  fPos := E.gPos
  gNeg := E.fNeg
  gZero := E.fZero
  gPos := E.fPos
  f_comm_neg := E.g_comm_neg
  f_comm_zero := E.g_comm_zero
  g_comm_neg := E.f_comm_neg
  g_comm_zero := E.f_comm_zero
  hCZero := E.hDZero
  hCPos := E.hDPos
  hDZero := E.hCZero
  hDPos := E.hCPos
  gf_neg := E.fg_neg
  gf_zero := E.fg_zero
  gf_pos := E.fg_pos
  fg_neg := E.gf_neg
  fg_zero := E.gf_zero
  fg_pos := E.gf_pos

/-- Induced `R`-linear map `H⁰(C) →ₗ[R] H⁰(D)` of a 3-term cochain map `φ : ChainMap3 C D`. -/
def ChainMap3.H0Map {R : Type*} [CommRing R] {C D : ChainComplex3 R}
    (φ : ChainMap3 C D) : C.H0 →ₗ[R] D.H0 :=
  let fKer : LinearMap.ker C.dZero →ₗ[R] LinearMap.ker D.dZero :=
    { toFun := fun z => ⟨φ.fZero z.1, by
        rw [LinearMap.mem_ker]
        have h := LinearMap.ext_iff.mp φ.comm_zero z.1
        dsimp only [LinearMap.comp_apply] at h
        rw [h, (LinearMap.mem_ker.mp z.2), map_zero]⟩
      map_add' := fun x y => Subtype.ext (map_add φ.fZero x.1 y.1)
      map_smul' := fun r x => Subtype.ext (map_smul φ.fZero r x.1) }
  Submodule.mapQ C.B0Submodule D.B0Submodule fKer (by
    rintro z ⟨u, hu⟩
    change φ.fZero z.1 ∈ LinearMap.range D.dNeg
    refine ⟨φ.fNeg u, ?_⟩
    have hc := LinearMap.ext_iff.mp φ.comm_neg u
    dsimp only [LinearMap.comp_apply] at hc
    rw [hc, hu]; rfl)

/-- Explicit `R`-linear chain homotopy `φ - ψ = d ∘ h + h ∘ d` between 3-term cochain maps. -/
structure ChainHomotopy3 {R : Type*} [CommRing R] {C D : ChainComplex3 R}
    (φ ψ : ChainMap3 C D) where
  hZero : C.CZero →ₗ[R] D.CNeg
  hPos : C.CPos →ₗ[R] D.CZero
  htpy_neg : φ.fNeg - ψ.fNeg = hZero.comp C.dNeg
  htpy_zero : φ.fZero - ψ.fZero = D.dNeg.comp hZero + hPos.comp C.dZero
  htpy_pos : φ.fPos - ψ.fPos = D.dZero.comp hPos

/-- **Cohomology Invariance of Chain-Homotopic Cobordism Maps**:
any two chain-homotopic 3-term cochain maps `φ, ψ : ChainMap3 C D` induce **strictly equal**
`R`-linear maps `φ.H0Map = ψ.H0Map : C.H0 →ₗ[R] D.H0` over *every* commutative ring `R`. -/
theorem ChainHomotopy3.H0Map_eq {R : Type*} [CommRing R] {C D : ChainComplex3 R}
    {φ ψ : ChainMap3 C D} (H : ChainHomotopy3 φ ψ) :
    φ.H0Map = ψ.H0Map := by
  apply LinearMap.ext
  intro q
  refine Quotient.inductionOn' q (fun z => ?_)
  change (Submodule.Quotient.mk ⟨φ.fZero z.1, _⟩ : D.H0) =
    Submodule.Quotient.mk ⟨ψ.fZero z.1, _⟩
  rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero]
  change φ.fZero z.1 - ψ.fZero z.1 ∈ LinearMap.range D.dNeg
  have hz := LinearMap.ext_iff.mp H.htpy_zero z.1
  dsimp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply] at hz
  rw [hz, LinearMap.mem_ker.mp z.2, map_zero, add_zero]
  exact ⟨H.hZero z.1, rfl⟩

/-- `R`-linear cochain map between 4-term cochain complexes (`C⁰ → C¹ → C² → C³`). -/
@[ext]
structure ChainMap4 {R : Type*} [CommRing R] (C D : ChainComplex4 R) where
  f0 : C.C0 →ₗ[R] D.C0
  f1 : C.C1 →ₗ[R] D.C1
  f2 : C.C2 →ₗ[R] D.C2
  f3 : C.C3 →ₗ[R] D.C3
  comm0 : D.d0.comp f0 = f1.comp C.d0
  comm1 : D.d1.comp f1 = f2.comp C.d1
  comm2 : D.d2.comp f2 = f3.comp C.d2

/-- Identity 4-term cochain map. -/
def ChainMap4.id {R : Type*} [CommRing R] (C : ChainComplex4 R) : ChainMap4 C C where
  f0 := LinearMap.id
  f1 := LinearMap.id
  f2 := LinearMap.id
  f3 := LinearMap.id
  comm0 := by apply LinearMap.ext; intro _; rfl
  comm1 := by apply LinearMap.ext; intro _; rfl
  comm2 := by apply LinearMap.ext; intro _; rfl

/-- Composition of 4-term cochain maps (`Ψ ∘ Φ`). -/
def ChainMap4.comp {R : Type*} [CommRing R] {A B C : ChainComplex4 R}
    (Ψ : ChainMap4 B C) (Φ : ChainMap4 A B) : ChainMap4 A C where
  f0 := Ψ.f0.comp Φ.f0
  f1 := Ψ.f1.comp Φ.f1
  f2 := Ψ.f2.comp Φ.f2
  f3 := Ψ.f3.comp Φ.f3
  comm0 := by
    rw [← LinearMap.comp_assoc, Ψ.comm0, LinearMap.comp_assoc, Φ.comm0, ← LinearMap.comp_assoc]
  comm1 := by
    rw [← LinearMap.comp_assoc, Ψ.comm1, LinearMap.comp_assoc, Φ.comm1, ← LinearMap.comp_assoc]
  comm2 := by
    rw [← LinearMap.comp_assoc, Ψ.comm2, LinearMap.comp_assoc, Φ.comm2, ← LinearMap.comp_assoc]

/-- Explicit `R`-linear homotopy witness `Ψ + (d ∘ h + h ∘ d) = id_C` on a 4-term complex `C`. -/
structure HomotopyToId4 {R : Type*} [CommRing R] {C : ChainComplex4 R}
    (Ψ : ChainMap4 C C) where
  h1 : C.C1 →ₗ[R] C.C0
  h2 : C.C2 →ₗ[R] C.C1
  h3 : C.C3 →ₗ[R] C.C2
  eq0 : Ψ.f0 + h1.comp C.d0 = LinearMap.id
  eq1 : Ψ.f1 + (C.d0.comp h1 + h2.comp C.d1) = LinearMap.id
  eq2 : Ψ.f2 + (C.d1.comp h2 + h3.comp C.d2) = LinearMap.id
  eq3 : Ψ.f3 + C.d2.comp h3 = LinearMap.id

/-- **Two-Sided 4-Term Chain-Homotopy Equivalence From Separate Left & Right Homotopy Inverses**:
if `Φ : ChainMap4 C D` admits *any* left homotopy inverse `L : ChainMap4 D C`
(`L ∘ Φ + d hL + hL d = id_C`) and *any* right homotopy inverse `R_inv : ChainMap4 D C`
(`Φ ∘ R_inv + d hR + hR d = id_D`), then `(Φ, R_inv)` upgrades constructively to a full two-sided
`ChainHomotopyEquiv4 C D` via the corrected left homotopy
`k_i := hL_i + (L_{i-1} ∘ hR_i - hL_i ∘ R_i) ∘ Φ_i`. -/
def ChainHomotopyEquiv4.ofLeftRightHomotopyInverse {R : Type*} [CommRing R]
    {C D : ChainComplex4 R}
    (Φ : ChainMap4 C D) (L R_inv : ChainMap4 D C)
    (hL : HomotopyToId4 (L.comp Φ)) (hR : HomotopyToId4 (Φ.comp R_inv)) :
    ChainHomotopyEquiv4 C D where
  f0 := Φ.f0
  f1 := Φ.f1
  f2 := Φ.f2
  f3 := Φ.f3
  g0 := R_inv.f0
  g1 := R_inv.f1
  g2 := R_inv.f2
  g3 := R_inv.f3
  f_comm0 := Φ.comm0
  f_comm1 := Φ.comm1
  f_comm2 := Φ.comm2
  g_comm0 := R_inv.comm0
  g_comm1 := R_inv.comm1
  g_comm2 := R_inv.comm2
  hC1 := hL.h1 + (L.f0.comp hR.h1 - hL.h1.comp R_inv.f1).comp Φ.f1
  hC2 := hL.h2 + (L.f1.comp hR.h2 - hL.h2.comp R_inv.f2).comp Φ.f2
  hC3 := hL.h3 + (L.f2.comp hR.h3 - hL.h3.comp R_inv.f3).comp Φ.f3
  hD1 := hR.h1
  hD2 := hR.h2
  hD3 := hR.h3
  gf0 := by
    apply LinearMap.ext; intro x
    have hl0 := LinearMap.ext_iff.mp hL.eq0 x
    have hl0_R := LinearMap.ext_iff.mp hL.eq0 (R_inv.f0 (Φ.f0 x))
    have hr0 := LinearMap.ext_iff.mp hR.eq0 (Φ.f0 x)
    have hΦ0 := LinearMap.ext_iff.mp Φ.comm0 x
    have hR0 := LinearMap.ext_iff.mp R_inv.comm0 (Φ.f0 x)
    dsimp only [ChainMap4.comp, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.comp_apply, LinearMap.id_apply] at hl0 hl0_R hr0 hΦ0 hR0 ⊢
    rw [← hΦ0, ← hR0]
    have hL_hr0 := congrArg L.f0 hr0
    rw [map_add] at hL_hr0
    calc
      R_inv.f0 (Φ.f0 x) +
          (hL.h1 (C.d0 x) + (L.f0 (hR.h1 (D.d0 (Φ.f0 x))) - hL.h1 (C.d0 (R_inv.f0 (Φ.f0 x)))))
        = (L.f0 (Φ.f0 x) + hL.h1 (C.d0 x)) +
            (L.f0 (Φ.f0 (R_inv.f0 (Φ.f0 x))) + L.f0 (hR.h1 (D.d0 (Φ.f0 x))) - L.f0 (Φ.f0 x)) -
            (L.f0 (Φ.f0 (R_inv.f0 (Φ.f0 x))) + hL.h1 (C.d0 (R_inv.f0 (Φ.f0 x))) -
              R_inv.f0 (Φ.f0 x)) := by abel
      _ = x + (L.f0 (Φ.f0 x) - L.f0 (Φ.f0 x)) - (R_inv.f0 (Φ.f0 x) - R_inv.f0 (Φ.f0 x)) := by
          rw [hl0, hL_hr0, hl0_R]
      _ = x := by abel
  gf1 := by
    apply LinearMap.ext; intro x
    have hl1 := LinearMap.ext_iff.mp hL.eq1 x
    have hl1_R := LinearMap.ext_iff.mp hL.eq1 (R_inv.f1 (Φ.f1 x))
    have hr1 := LinearMap.ext_iff.mp hR.eq1 (Φ.f1 x)
    have hΦ1 := LinearMap.ext_iff.mp Φ.comm1 x
    have hR1 := LinearMap.ext_iff.mp R_inv.comm1 (Φ.f1 x)
    have hL0 := LinearMap.ext_iff.mp L.comm0 (hR.h1 (Φ.f1 x))
    dsimp only [ChainMap4.comp, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.comp_apply, LinearMap.id_apply] at hl1 hl1_R hr1 hΦ1 hR1 hL0 ⊢
    rw [map_add C.d0, map_sub C.d0, hL0, ← hΦ1, ← hR1]
    have hL_hr1 := congrArg L.f1 hr1
    rw [map_add, map_add] at hL_hr1
    calc
      R_inv.f1 (Φ.f1 x) +
          ((C.d0 (hL.h1 x) + (L.f1 (D.d0 (hR.h1 (Φ.f1 x))) - C.d0 (hL.h1 (R_inv.f1 (Φ.f1 x))))) +
           (hL.h2 (C.d1 x) + (L.f1 (hR.h2 (D.d1 (Φ.f1 x))) - hL.h2 (C.d1 (R_inv.f1 (Φ.f1 x))))))
        = (L.f1 (Φ.f1 x) + (C.d0 (hL.h1 x) + hL.h2 (C.d1 x))) +
            (L.f1 (Φ.f1 (R_inv.f1 (Φ.f1 x))) +
              (L.f1 (D.d0 (hR.h1 (Φ.f1 x))) + L.f1 (hR.h2 (D.d1 (Φ.f1 x)))) - L.f1 (Φ.f1 x)) -
            (L.f1 (Φ.f1 (R_inv.f1 (Φ.f1 x))) +
              (C.d0 (hL.h1 (R_inv.f1 (Φ.f1 x))) + hL.h2 (C.d1 (R_inv.f1 (Φ.f1 x)))) -
              R_inv.f1 (Φ.f1 x)) := by abel
      _ = x + (L.f1 (Φ.f1 x) - L.f1 (Φ.f1 x)) - (R_inv.f1 (Φ.f1 x) - R_inv.f1 (Φ.f1 x)) := by
          rw [hl1, hL_hr1, hl1_R]
      _ = x := by abel
  gf2 := by
    apply LinearMap.ext; intro x
    have hl2 := LinearMap.ext_iff.mp hL.eq2 x
    have hl2_R := LinearMap.ext_iff.mp hL.eq2 (R_inv.f2 (Φ.f2 x))
    have hr2 := LinearMap.ext_iff.mp hR.eq2 (Φ.f2 x)
    have hΦ2 := LinearMap.ext_iff.mp Φ.comm2 x
    have hR2 := LinearMap.ext_iff.mp R_inv.comm2 (Φ.f2 x)
    have hL1 := LinearMap.ext_iff.mp L.comm1 (hR.h2 (Φ.f2 x))
    dsimp only [ChainMap4.comp, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.comp_apply, LinearMap.id_apply] at hl2 hl2_R hr2 hΦ2 hR2 hL1 ⊢
    rw [map_add C.d1, map_sub C.d1, hL1, ← hΦ2, ← hR2]
    have hL_hr2 := congrArg L.f2 hr2
    rw [map_add, map_add] at hL_hr2
    calc
      R_inv.f2 (Φ.f2 x) +
          ((C.d1 (hL.h2 x) + (L.f2 (D.d1 (hR.h2 (Φ.f2 x))) - C.d1 (hL.h2 (R_inv.f2 (Φ.f2 x))))) +
           (hL.h3 (C.d2 x) + (L.f2 (hR.h3 (D.d2 (Φ.f2 x))) - hL.h3 (C.d2 (R_inv.f2 (Φ.f2 x))))))
        = (L.f2 (Φ.f2 x) + (C.d1 (hL.h2 x) + hL.h3 (C.d2 x))) +
            (L.f2 (Φ.f2 (R_inv.f2 (Φ.f2 x))) +
              (L.f2 (D.d1 (hR.h2 (Φ.f2 x))) + L.f2 (hR.h3 (D.d2 (Φ.f2 x)))) - L.f2 (Φ.f2 x)) -
            (L.f2 (Φ.f2 (R_inv.f2 (Φ.f2 x))) +
              (C.d1 (hL.h2 (R_inv.f2 (Φ.f2 x))) + hL.h3 (C.d2 (R_inv.f2 (Φ.f2 x)))) -
              R_inv.f2 (Φ.f2 x)) := by abel
      _ = x + (L.f2 (Φ.f2 x) - L.f2 (Φ.f2 x)) - (R_inv.f2 (Φ.f2 x) - R_inv.f2 (Φ.f2 x)) := by
          rw [hl2, hL_hr2, hl2_R]
      _ = x := by abel
  gf3 := by
    apply LinearMap.ext; intro x
    have hl3 := LinearMap.ext_iff.mp hL.eq3 x
    have hl3_R := LinearMap.ext_iff.mp hL.eq3 (R_inv.f3 (Φ.f3 x))
    have hr3 := LinearMap.ext_iff.mp hR.eq3 (Φ.f3 x)
    have hL2 := LinearMap.ext_iff.mp L.comm2 (hR.h3 (Φ.f3 x))
    dsimp only [ChainMap4.comp, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.comp_apply, LinearMap.id_apply] at hl3 hl3_R hr3 hL2 ⊢
    rw [map_add C.d2, map_sub C.d2, hL2]
    have hL_hr3 := congrArg L.f3 hr3
    rw [map_add] at hL_hr3
    calc
      R_inv.f3 (Φ.f3 x) +
          (C.d2 (hL.h3 x) + (L.f3 (D.d2 (hR.h3 (Φ.f3 x))) - C.d2 (hL.h3 (R_inv.f3 (Φ.f3 x)))))
        = (L.f3 (Φ.f3 x) + C.d2 (hL.h3 x)) +
            (L.f3 (Φ.f3 (R_inv.f3 (Φ.f3 x))) + L.f3 (D.d2 (hR.h3 (Φ.f3 x))) - L.f3 (Φ.f3 x)) -
            (L.f3 (Φ.f3 (R_inv.f3 (Φ.f3 x))) + C.d2 (hL.h3 (R_inv.f3 (Φ.f3 x))) -
              R_inv.f3 (Φ.f3 x)) := by abel
      _ = x + (L.f3 (Φ.f3 x) - L.f3 (Φ.f3 x)) - (R_inv.f3 (Φ.f3 x) - R_inv.f3 (Φ.f3 x)) := by
          rw [hl3, hL_hr3, hl3_R]
      _ = x := by abel
  fg0 := hR.eq0
  fg1 := hR.eq1
  fg2 := hR.eq2
  fg3 := hR.eq3

/-- Perturbing an endomorphism `U : ChainMap4 C C` by `d ∘ h + h ∘ d` yields another cochain map
`ChainMap4 C C` (using `d₁ ∘ d₀ = 0` and `d₂ ∘ d₁ = 0`). -/
def perturbedByHomotopyChainMap4 {R : Type*} [CommRing R] {C : ChainComplex4 R}
    (U : ChainMap4 C C)
    (h1 : C.C1 →ₗ[R] C.C0) (h2 : C.C2 →ₗ[R] C.C1) (h3 : C.C3 →ₗ[R] C.C2) :
    ChainMap4 C C where
  f0 := U.f0 + h1.comp C.d0
  f1 := U.f1 + (C.d0.comp h1 + h2.comp C.d1)
  f2 := U.f2 + (C.d1.comp h2 + h3.comp C.d2)
  f3 := U.f3 + C.d2.comp h3
  comm0 := by
    apply LinearMap.ext; intro x
    have hu := LinearMap.ext_iff.mp U.comm0 x
    have hd := LinearMap.ext_iff.mp C.d1_comp_d0 x
    dsimp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply] at hu hd ⊢
    rw [map_add, hu, hd, map_zero, add_zero]
  comm1 := by
    apply LinearMap.ext; intro x
    have hu := LinearMap.ext_iff.mp U.comm1 x
    have hd0 := LinearMap.ext_iff.mp C.d1_comp_d0 (h1 x)
    have hd1 := LinearMap.ext_iff.mp C.d2_comp_d1 x
    dsimp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply] at hu hd0 hd1 ⊢
    rw [map_add, map_add, hu, hd0, hd1, zero_add, map_zero, add_zero]
  comm2 := by
    apply LinearMap.ext; intro x
    have hu := LinearMap.ext_iff.mp U.comm2 x
    have hd1 := LinearMap.ext_iff.mp C.d2_comp_d1 (h2 x)
    dsimp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply] at hu hd1 ⊢
    rw [map_add, map_add, hu, hd1, zero_add]

/-- Any degreewise invertible 4-term cochain map `T : ChainMap4 C C` has a strict inverse cochain
map `S : ChainMap4 C C`. -/
def invChainMap4 {R : Type*} [CommRing R] {C : ChainComplex4 R}
    (T : ChainMap4 C C)
    (s0 : C.C0 →ₗ[R] C.C0) (s1 : C.C1 →ₗ[R] C.C1)
    (s2 : C.C2 →ₗ[R] C.C2) (s3 : C.C3 →ₗ[R] C.C3)
    (hts0 : T.f0.comp s0 = LinearMap.id)
    (sth1 : s1.comp T.f1 = LinearMap.id) (hts1 : T.f1.comp s1 = LinearMap.id)
    (sth2 : s2.comp T.f2 = LinearMap.id) (hts2 : T.f2.comp s2 = LinearMap.id)
    (sth3 : s3.comp T.f3 = LinearMap.id) :
    ChainMap4 C C where
  f0 := s0
  f1 := s1
  f2 := s2
  f3 := s3
  comm0 := by
    calc
      C.d0.comp s0 = (s1.comp T.f1).comp (C.d0.comp s0) := by rw [sth1, LinearMap.id_comp]
      _ = s1.comp ((T.f1.comp C.d0).comp s0) := by
          rw [LinearMap.comp_assoc, LinearMap.comp_assoc]
      _ = s1.comp ((C.d0.comp T.f0).comp s0) := by rw [T.comm0]
      _ = s1.comp (C.d0.comp (T.f0.comp s0)) := by rw [LinearMap.comp_assoc]
      _ = s1.comp C.d0 := by rw [hts0, LinearMap.comp_id]
  comm1 := by
    calc
      C.d1.comp s1 = (s2.comp T.f2).comp (C.d1.comp s1) := by rw [sth2, LinearMap.id_comp]
      _ = s2.comp ((T.f2.comp C.d1).comp s1) := by
          rw [LinearMap.comp_assoc, LinearMap.comp_assoc]
      _ = s2.comp ((C.d1.comp T.f1).comp s1) := by rw [T.comm1]
      _ = s2.comp (C.d1.comp (T.f1.comp s1)) := by rw [LinearMap.comp_assoc]
      _ = s2.comp C.d1 := by rw [hts1, LinearMap.comp_id]
  comm2 := by
    calc
      C.d2.comp s2 = (s3.comp T.f3).comp (C.d2.comp s2) := by rw [sth3, LinearMap.id_comp]
      _ = s3.comp ((T.f3.comp C.d2).comp s2) := by
          rw [LinearMap.comp_assoc, LinearMap.comp_assoc]
      _ = s3.comp ((C.d2.comp T.f2).comp s2) := by rw [T.comm2]
      _ = s3.comp (C.d2.comp (T.f2.comp s2)) := by rw [LinearMap.comp_assoc]
      _ = s3.comp C.d2 := by rw [hts2, LinearMap.comp_id]

/-- Right-composing a homotopy perturbation `T = Φ ∘ Ψ + (d h + h d)` with a strict chain-map
inverse `S` of `T` produces a genuine right homotopy inverse `Ψ ∘ S` of `Φ`. -/
def rightHomotopyToId_of_perturbedInv {R : Type*} [CommRing R] {C D : ChainComplex4 R}
    (Φ : ChainMap4 C D) (Ψ : ChainMap4 D C)
    (h1 : D.C1 →ₗ[R] D.C0) (h2 : D.C2 →ₗ[R] D.C1) (h3 : D.C3 →ₗ[R] D.C2)
    (S : ChainMap4 D D)
    (hts0 : (perturbedByHomotopyChainMap4 (Φ.comp Ψ) h1 h2 h3).f0.comp S.f0 = LinearMap.id)
    (hts1 : (perturbedByHomotopyChainMap4 (Φ.comp Ψ) h1 h2 h3).f1.comp S.f1 = LinearMap.id)
    (hts2 : (perturbedByHomotopyChainMap4 (Φ.comp Ψ) h1 h2 h3).f2.comp S.f2 = LinearMap.id)
    (hts3 : (perturbedByHomotopyChainMap4 (Φ.comp Ψ) h1 h2 h3).f3.comp S.f3 = LinearMap.id) :
    HomotopyToId4 (Φ.comp (Ψ.comp S)) where
  h1 := h1.comp S.f1
  h2 := h2.comp S.f2
  h3 := h3.comp S.f3
  eq0 := by
    apply LinearMap.ext; intro x
    have ht := LinearMap.ext_iff.mp hts0 x
    have hs := LinearMap.ext_iff.mp S.comm0 x
    dsimp only [perturbedByHomotopyChainMap4, ChainMap4.comp, LinearMap.add_apply,
      LinearMap.comp_apply, LinearMap.id_apply] at ht hs ⊢
    rw [← hs]; exact ht
  eq1 := by
    apply LinearMap.ext; intro x
    have ht := LinearMap.ext_iff.mp hts1 x
    have hs := LinearMap.ext_iff.mp S.comm1 x
    dsimp only [perturbedByHomotopyChainMap4, ChainMap4.comp, LinearMap.add_apply,
      LinearMap.comp_apply, LinearMap.id_apply] at ht hs ⊢
    rw [← hs]; exact ht
  eq2 := by
    apply LinearMap.ext; intro x
    have ht := LinearMap.ext_iff.mp hts2 x
    have hs := LinearMap.ext_iff.mp S.comm2 x
    dsimp only [perturbedByHomotopyChainMap4, ChainMap4.comp, LinearMap.add_apply,
      LinearMap.comp_apply, LinearMap.id_apply] at ht hs ⊢
    rw [← hs]; exact ht
  eq3 := by
    apply LinearMap.ext; intro x
    have ht := LinearMap.ext_iff.mp hts3 x
    dsimp only [perturbedByHomotopyChainMap4, ChainMap4.comp, LinearMap.add_apply,
      LinearMap.comp_apply, LinearMap.id_apply] at ht ⊢
    exact ht

/-- Left-composing a homotopy perturbation `T = Ψ ∘ Φ + (d h + h d)` with a strict chain-map
inverse `S` of `T` produces a genuine left homotopy inverse `S ∘ Ψ` of `Φ`. -/
def leftHomotopyToId_of_perturbedInv {R : Type*} [CommRing R] {C D : ChainComplex4 R}
    (Φ : ChainMap4 C D) (Ψ : ChainMap4 D C)
    (h1 : C.C1 →ₗ[R] C.C0) (h2 : C.C2 →ₗ[R] C.C1) (h3 : C.C3 →ₗ[R] C.C2)
    (S : ChainMap4 C C)
    (sth0 : S.f0.comp (perturbedByHomotopyChainMap4 (Ψ.comp Φ) h1 h2 h3).f0 = LinearMap.id)
    (sth1 : S.f1.comp (perturbedByHomotopyChainMap4 (Ψ.comp Φ) h1 h2 h3).f1 = LinearMap.id)
    (sth2 : S.f2.comp (perturbedByHomotopyChainMap4 (Ψ.comp Φ) h1 h2 h3).f2 = LinearMap.id)
    (sth3 : S.f3.comp (perturbedByHomotopyChainMap4 (Ψ.comp Φ) h1 h2 h3).f3 = LinearMap.id) :
    HomotopyToId4 ((S.comp Ψ).comp Φ) where
  h1 := S.f0.comp h1
  h2 := S.f1.comp h2
  h3 := S.f2.comp h3
  eq0 := by
    apply LinearMap.ext; intro x
    have ht := LinearMap.ext_iff.mp sth0 x
    dsimp only [perturbedByHomotopyChainMap4, ChainMap4.comp, LinearMap.add_apply,
      LinearMap.comp_apply, LinearMap.id_apply] at ht ⊢
    rw [← map_add S.f0]; exact ht
  eq1 := by
    apply LinearMap.ext; intro x
    have ht := LinearMap.ext_iff.mp sth1 x
    have hs := LinearMap.ext_iff.mp S.comm0 (h1 x)
    dsimp only [perturbedByHomotopyChainMap4, ChainMap4.comp, LinearMap.add_apply,
      LinearMap.comp_apply, LinearMap.id_apply] at ht hs ⊢
    rw [hs, ← map_add S.f1, ← map_add S.f1]; exact ht
  eq2 := by
    apply LinearMap.ext; intro x
    have ht := LinearMap.ext_iff.mp sth2 x
    have hs := LinearMap.ext_iff.mp S.comm1 (h2 x)
    dsimp only [perturbedByHomotopyChainMap4, ChainMap4.comp, LinearMap.add_apply,
      LinearMap.comp_apply, LinearMap.id_apply] at ht hs ⊢
    rw [hs, ← map_add S.f2, ← map_add S.f2]; exact ht
  eq3 := by
    apply LinearMap.ext; intro x
    have ht := LinearMap.ext_iff.mp sth3 x
    have hs := LinearMap.ext_iff.mp S.comm2 (h3 x)
    dsimp only [perturbedByHomotopyChainMap4, ChainMap4.comp, LinearMap.add_apply,
      LinearMap.comp_apply, LinearMap.id_apply] at ht hs ⊢
    rw [hs, ← map_add S.f3]; exact ht

/-- **4D 2-Handle Surgery / Band-Attachment Mapping Cone `Cone(φ)` (`ChainComplex4 R`)**:
for any 3-term cochain map `φ : ChainMap3 A B` (representing an elementary 2-handle band/saddle
cobordism between link resolution complexes `A` and `B`), `mappingConeComplex4 φ` is the 4-term
mapping cone
`A⁻¹ → A⁰ ⊕ B⁻¹ → A¹ ⊕ B⁰ → B¹`
with differentials `d₀(a_m) = (dA₋ a_m, φ₋ a_m)`, `d₁(a₀, b_m) = (dA₀ a₀, dB₋ b_m - φ₀ a₀)`, and
`d₂(a_p, b₀) = dB₀ b₀ + φ₊ a_p`. -/
abbrev mappingConeComplex4 {R : Type*} [CommRing R] {A B : ChainComplex3 R}
    (φ : ChainMap3 A B) : ChainComplex4 R where
  C0 := A.CNeg
  C1 := A.CZero × B.CNeg
  C2 := A.CPos × B.CZero
  C3 := B.CPos
  d0 := A.dNeg.prod φ.fNeg
  d1 :=
    let pA := LinearMap.fst R A.CZero B.CNeg
    let pB := LinearMap.snd R A.CZero B.CNeg
    (A.dZero.comp pA).prod (B.dNeg.comp pB - φ.fZero.comp pA)
  d2 :=
    let qA := LinearMap.fst R A.CPos B.CZero
    let qB := LinearMap.snd R A.CPos B.CZero
    B.dZero.comp qB + φ.fPos.comp qA
  d1_comp_d0 := by
    apply LinearMap.ext; intro a
    have hdA := LinearMap.ext_iff.mp A.d_sq a
    have hc := LinearMap.ext_iff.mp φ.comm_neg a
    dsimp only [LinearMap.comp_apply, LinearMap.zero_apply] at hdA hc
    apply Prod.ext
    · exact hdA
    · change B.dNeg (φ.fNeg a) - φ.fZero (A.dNeg a) = 0
      rw [hc, sub_self]
  d2_comp_d1 := by
    apply LinearMap.ext; intro x
    rcases x with ⟨a₀, b_m⟩
    have hdB := LinearMap.ext_iff.mp B.d_sq b_m
    have hc := LinearMap.ext_iff.mp φ.comm_zero a₀
    dsimp only [LinearMap.comp_apply, LinearMap.zero_apply] at hdB hc
    change B.dZero (B.dNeg b_m - φ.fZero a₀) + φ.fPos (A.dZero a₀) = 0
    rw [map_sub, hdB, zero_sub, hc, neg_add_cancel]

/-- **Band-Isotopy / Chain-Homotopy Invariance of 4D 2-Handle Mapping Cones**:
if two 2-handle band chain maps `φ, ψ : ChainMap3 A B` are chain-homotopic (`H : ChainHomotopy3 φ ψ`),
then `Cone(φ)` and `Cone(ψ)` are explicitly chain-homotopy equivalent (in fact strictly isomorphic
via the block-unitriangular shear `(a₀, b_m) ↦ (a₀, b_m - h₀ a₀)`, `(a_p, b₀) ↦ (a_p, b₀ + h₊ a_p)`)
over *every* commutative ring `R`. -/
def mappingCone_chainHomotopyEquiv_of_homotopic {R : Type*} [CommRing R]
    {A B : ChainComplex3 R} {φ ψ : ChainMap3 A B} (H : ChainHomotopy3 φ ψ) :
    ChainHomotopyEquiv4 (mappingConeComplex4 φ) (mappingConeComplex4 ψ) where
  f0 := LinearMap.id
  f1 :=
    let pA := LinearMap.fst R A.CZero B.CNeg
    let pB := LinearMap.snd R A.CZero B.CNeg
    pA.prod (pB - H.hZero.comp pA)
  f2 :=
    let qA := LinearMap.fst R A.CPos B.CZero
    let qB := LinearMap.snd R A.CPos B.CZero
    qA.prod (qB + H.hPos.comp qA)
  f3 := LinearMap.id
  g0 := LinearMap.id
  g1 :=
    let pA := LinearMap.fst R A.CZero B.CNeg
    let pB := LinearMap.snd R A.CZero B.CNeg
    pA.prod (pB + H.hZero.comp pA)
  g2 :=
    let qA := LinearMap.fst R A.CPos B.CZero
    let qB := LinearMap.snd R A.CPos B.CZero
    qA.prod (qB - H.hPos.comp qA)
  g3 := LinearMap.id
  f_comm0 := by
    apply LinearMap.ext; intro a
    have hh := LinearMap.ext_iff.mp H.htpy_neg a
    dsimp only [LinearMap.sub_apply, LinearMap.comp_apply] at hh
    apply Prod.ext
    · rfl
    · change ψ.fNeg a = φ.fNeg a - H.hZero (A.dNeg a)
      rw [← hh]; abel
  f_comm1 := by
    apply LinearMap.ext; intro x
    rcases x with ⟨a₀, b_m⟩
    have hh := LinearMap.ext_iff.mp H.htpy_zero a₀
    dsimp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply] at hh
    apply Prod.ext
    · rfl
    · change B.dNeg (b_m - H.hZero a₀) - ψ.fZero a₀ =
        (B.dNeg b_m - φ.fZero a₀) + H.hPos (A.dZero a₀)
      rw [map_sub]
      have hφ : φ.fZero a₀ = ψ.fZero a₀ + (B.dNeg (H.hZero a₀) + H.hPos (A.dZero a₀)) :=
        sub_eq_iff_eq_add'.mp hh
      rw [hφ]; abel
  f_comm2 := by
    apply LinearMap.ext; intro x
    rcases x with ⟨a_p, b₀⟩
    have hh := LinearMap.ext_iff.mp H.htpy_pos a_p
    dsimp only [LinearMap.sub_apply, LinearMap.comp_apply] at hh
    change B.dZero (b₀ + H.hPos a_p) + ψ.fPos a_p = B.dZero b₀ + φ.fPos a_p
    rw [map_add, ← hh]; abel
  g_comm0 := by
    apply LinearMap.ext; intro a
    have hh := LinearMap.ext_iff.mp H.htpy_neg a
    dsimp only [LinearMap.sub_apply, LinearMap.comp_apply] at hh
    apply Prod.ext
    · rfl
    · change φ.fNeg a = ψ.fNeg a + H.hZero (A.dNeg a)
      exact sub_eq_iff_eq_add'.mp hh
  g_comm1 := by
    apply LinearMap.ext; intro x
    rcases x with ⟨a₀, b_m⟩
    have hh := LinearMap.ext_iff.mp H.htpy_zero a₀
    dsimp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply] at hh
    apply Prod.ext
    · rfl
    · change B.dNeg (b_m + H.hZero a₀) - φ.fZero a₀ =
        (B.dNeg b_m - ψ.fZero a₀) - H.hPos (A.dZero a₀)
      rw [map_add, sub_eq_iff_eq_add'.mp hh]; abel
  g_comm2 := by
    apply LinearMap.ext; intro x
    rcases x with ⟨a_p, b₀⟩
    have hh := LinearMap.ext_iff.mp H.htpy_pos a_p
    dsimp only [LinearMap.sub_apply, LinearMap.comp_apply] at hh
    change B.dZero (b₀ - H.hPos a_p) + φ.fPos a_p = B.dZero b₀ + ψ.fPos a_p
    rw [map_sub, sub_eq_iff_eq_add'.mp hh]; abel
  hC1 := 0
  hC2 := 0
  hC3 := 0
  hD1 := 0
  hD2 := 0
  hD3 := 0
  gf0 := by apply LinearMap.ext; intro x; simp
  gf1 := by
    apply LinearMap.ext; intro x; rcases x with ⟨a₀, b_m⟩
    apply Prod.ext <;> simp
  gf2 := by
    apply LinearMap.ext; intro x; rcases x with ⟨a_p, b₀⟩
    apply Prod.ext <;> simp
  gf3 := by apply LinearMap.ext; intro x; simp
  fg0 := by apply LinearMap.ext; intro x; simp
  fg1 := by
    apply LinearMap.ext; intro x; rcases x with ⟨a₀, b_m⟩
    apply Prod.ext <;> simp
  fg2 := by
    apply LinearMap.ext; intro x; rcases x with ⟨a_p, b₀⟩
    apply Prod.ext <;> simp
  fg3 := by apply LinearMap.ext; intro x; simp

/-- **Post-Band Target Homotopy-Equivalence Invariance of 4D 2-Handle Mapping Cones**:
for *any* 2-handle band chain map `φ : ChainMap3 A B` and *any* chain-homotopy equivalence
`E : ChainHomotopyEquiv3 B B'` (with **zero** side conditions on `E`), the mapping cones
`Cone(φ)` and `Cone(E ∘ φ)` are explicitly chain-homotopy equivalent over *every* commutative
ring `R`. -/
def mappingCone_chainHomotopyEquiv_of_targetEquiv {R : Type*} [CommRing R]
    {A B B' : ChainComplex3 R} (φ : ChainMap3 A B) (E : ChainHomotopyEquiv3 B B') :
    ChainHomotopyEquiv4 (mappingConeComplex4 φ) (mappingConeComplex4 (E.toChainMap.comp φ)) := by
  let C := mappingConeComplex4 φ
  let D := mappingConeComplex4 (E.toChainMap.comp φ)
  let Φ : ChainMap4 C D :=
    { f0 := LinearMap.id
      f1 := (LinearMap.fst R A.CZero B.CNeg).prod (E.fNeg.comp (LinearMap.snd R A.CZero B.CNeg))
      f2 := (LinearMap.fst R A.CPos B.CZero).prod (E.fZero.comp (LinearMap.snd R A.CPos B.CZero))
      f3 := E.fPos
      comm0 := by apply LinearMap.ext; intro _; rfl
      comm1 := by
        apply LinearMap.ext; intro x; rcases x with ⟨a₀, b_m⟩
        have hc := LinearMap.ext_iff.mp E.f_comm_neg b_m
        dsimp only [LinearMap.comp_apply] at hc
        apply Prod.ext
        · rfl
        · change B'.dNeg (E.fNeg b_m) - E.fZero (φ.fZero a₀) = E.fZero (B.dNeg b_m - φ.fZero a₀)
          rw [map_sub, hc]
      comm2 := by
        apply LinearMap.ext; intro x; rcases x with ⟨a_p, b₀⟩
        have hc := LinearMap.ext_iff.mp E.f_comm_zero b₀
        dsimp only [LinearMap.comp_apply] at hc
        change B'.dZero (E.fZero b₀) + E.fPos (φ.fPos a_p) = E.fPos (B.dZero b₀ + φ.fPos a_p)
        rw [map_add, hc] }
  let Ψ : ChainMap4 D C :=
    { f0 := LinearMap.id
      f1 :=
        let pA := LinearMap.fst R A.CZero B'.CNeg
        let pB := LinearMap.snd R A.CZero B'.CNeg
        pA.prod (E.gNeg.comp pB + (E.hCZero.comp φ.fZero).comp pA)
      f2 :=
        let qA := LinearMap.fst R A.CPos B'.CZero
        let qB := LinearMap.snd R A.CPos B'.CZero
        qA.prod (E.gZero.comp qB - (E.hCPos.comp φ.fPos).comp qA)
      f3 := E.gPos
      comm0 := by
        apply LinearMap.ext; intro a
        have hφ := LinearMap.ext_iff.mp φ.comm_neg a
        have hgf := LinearMap.ext_iff.mp E.gf_neg (φ.fNeg a)
        dsimp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at hφ hgf
        apply Prod.ext
        · rfl
        · change φ.fNeg a = E.gNeg (E.fNeg (φ.fNeg a)) + E.hCZero (φ.fZero (A.dNeg a))
          rw [← hφ, hgf]
      comm1 := by
        apply LinearMap.ext; intro x; rcases x with ⟨a₀, b'_m⟩
        have hg := LinearMap.ext_iff.mp E.g_comm_neg b'_m
        have hφ := LinearMap.ext_iff.mp φ.comm_zero a₀
        have hgf := LinearMap.ext_iff.mp E.gf_zero (φ.fZero a₀)
        dsimp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at hg hφ hgf
        apply Prod.ext
        · rfl
        · change B.dNeg (E.gNeg b'_m + E.hCZero (φ.fZero a₀)) - φ.fZero a₀ =
            E.gZero (B'.dNeg b'_m - E.fZero (φ.fZero a₀)) - E.hCPos (φ.fPos (A.dZero a₀))
          rw [map_add, map_sub, ← hg, ← hφ, eq_sub_of_add_eq hgf]
          abel
      comm2 := by
        apply LinearMap.ext; intro x; rcases x with ⟨a_p, b'₀⟩
        have hg := LinearMap.ext_iff.mp E.g_comm_zero b'₀
        have hgf := LinearMap.ext_iff.mp E.gf_pos (φ.fPos a_p)
        dsimp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at hg hgf
        change B.dZero (E.gZero b'₀ - E.hCPos (φ.fPos a_p)) + φ.fPos a_p =
          E.gPos (B'.dZero b'₀ + E.fPos (φ.fPos a_p))
        rw [map_sub, map_add, hg, eq_sub_of_add_eq hgf]
        abel }
  let hL : HomotopyToId4 (Ψ.comp Φ) :=
    { h1 := 0
      h2 := (0 : C.C2 →ₗ[R] A.CZero).prod (E.hCZero.comp (LinearMap.snd R A.CPos B.CZero))
      h3 := (0 : C.C3 →ₗ[R] A.CPos).prod (E.hCPos)
      eq0 := by apply LinearMap.ext; intro a; simp [Ψ, Φ, ChainMap4.comp]
      eq1 := by
        apply LinearMap.ext; intro x; rcases x with ⟨a₀, b_m⟩
        have hgf := LinearMap.ext_iff.mp E.gf_neg b_m
        dsimp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at hgf
        apply Prod.ext
        · simp [Ψ, Φ, C, ChainMap4.comp]; rfl
        · change (E.gNeg (E.fNeg b_m) + E.hCZero (φ.fZero a₀)) +
            (φ.fNeg 0 + E.hCZero (B.dNeg b_m - φ.fZero a₀)) = b_m
          rw [map_zero, zero_add, map_sub, eq_sub_of_add_eq hgf]
          abel
      eq2 := by
        apply LinearMap.ext; intro x; rcases x with ⟨a_p, b₀⟩
        have hgf := LinearMap.ext_iff.mp E.gf_zero b₀
        dsimp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at hgf
        apply Prod.ext
        · simp [Ψ, Φ, C, ChainMap4.comp]; rfl
        · change (E.gZero (E.fZero b₀) - E.hCPos (φ.fPos a_p)) +
            ((B.dNeg (E.hCZero b₀) - φ.fZero 0) + E.hCPos (B.dZero b₀ + φ.fPos a_p)) = b₀
          rw [map_zero, sub_zero, map_add, eq_sub_of_add_eq hgf]
          abel
      eq3 := by
        apply LinearMap.ext; intro b_p
        have hgf := LinearMap.ext_iff.mp E.gf_pos b_p
        dsimp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at hgf
        change E.gPos (E.fPos b_p) + (B.dZero (E.hCPos b_p) + φ.fPos 0) = b_p
        rw [map_zero, add_zero]; exact hgf }
  let hD1 : D.C1 →ₗ[R] D.C0 := 0
  let hD2 : D.C2 →ₗ[R] D.C1 :=
    (0 : D.C2 →ₗ[R] A.CZero).prod (E.hDZero.comp (LinearMap.snd R A.CPos B'.CZero))
  let hD3 : D.C3 →ₗ[R] D.C2 := (0 : D.C3 →ₗ[R] A.CPos).prod E.hDPos
  let T := perturbedByHomotopyChainMap4 (Φ.comp Ψ) hD1 hD2 hD3
  let δ1 : A.CZero →ₗ[R] B'.CNeg := (E.fNeg.comp E.hCZero - E.hDZero.comp E.fZero).comp φ.fZero
  let δ2 : A.CPos →ₗ[R] B'.CZero := (E.hDPos.comp E.fPos - E.fZero.comp E.hCPos).comp φ.fPos
  let s1 : D.C1 →ₗ[R] D.C1 :=
    let pA := LinearMap.fst R A.CZero B'.CNeg
    let pB := LinearMap.snd R A.CZero B'.CNeg
    pA.prod (pB - δ1.comp pA)
  let s2 : D.C2 →ₗ[R] D.C2 :=
    let qA := LinearMap.fst R A.CPos B'.CZero
    let qB := LinearMap.snd R A.CPos B'.CZero
    qA.prod (qB - δ2.comp qA)
  have hT0 : T.f0 = LinearMap.id := by apply LinearMap.ext; intro a; simp [T, perturbedByHomotopyChainMap4, Φ, Ψ, ChainMap4.comp, hD1]
  have hT3 : T.f3 = LinearMap.id := by
    apply LinearMap.ext; intro b'_p
    have hfg := LinearMap.ext_iff.mp E.fg_pos b'_p
    dsimp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at hfg
    change E.fPos (E.gPos b'_p) + (B'.dZero (E.hDPos b'_p) + E.fPos (φ.fPos 0)) = b'_p
    rw [map_zero, map_zero, add_zero]; exact hfg
  have hT1 : ∀ a₀ b'_m, T.f1 (a₀, b'_m) = (a₀, b'_m + δ1 a₀) := by
    intro a₀ b'_m
    have hfg := LinearMap.ext_iff.mp E.fg_neg b'_m
    dsimp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at hfg
    apply Prod.ext
    · simp [T, perturbedByHomotopyChainMap4, Φ, Ψ, D, ChainMap4.comp, hD1, hD2]; rfl
    · change E.fNeg (E.gNeg b'_m + E.hCZero (φ.fZero a₀)) +
        (E.fNeg (φ.fNeg 0) + E.hDZero (B'.dNeg b'_m - E.fZero (φ.fZero a₀))) =
        b'_m + (E.fNeg (E.hCZero (φ.fZero a₀)) - E.hDZero (E.fZero (φ.fZero a₀)))
      rw [map_add E.fNeg, map_zero, map_zero, zero_add, map_sub, eq_sub_of_add_eq hfg]
      abel
  have hT2 : ∀ a_p b'₀, T.f2 (a_p, b'₀) = (a_p, b'₀ + δ2 a_p) := by
    intro a_p b'₀
    have hfg := LinearMap.ext_iff.mp E.fg_zero b'₀
    dsimp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at hfg
    apply Prod.ext
    · simp [T, perturbedByHomotopyChainMap4, Φ, Ψ, D, ChainMap4.comp, hD2, hD3]; rfl
    · change E.fZero (E.gZero b'₀ - E.hCPos (φ.fPos a_p)) +
        ((B'.dNeg (E.hDZero b'₀) - E.fZero (φ.fZero 0)) +
          E.hDPos (B'.dZero b'₀ + E.fPos (φ.fPos a_p))) =
        b'₀ + (E.hDPos (E.fPos (φ.fPos a_p)) - E.fZero (E.hCPos (φ.fPos a_p)))
      rw [map_sub E.fZero, map_zero, map_zero, sub_zero, map_add E.hDPos, eq_sub_of_add_eq hfg]
      abel
  have hts0 : T.f0.comp LinearMap.id = LinearMap.id := by rw [hT0, LinearMap.id_comp]
  have sth1 : s1.comp T.f1 = LinearMap.id := by
    apply LinearMap.ext; rintro ⟨a₀, b'_m⟩
    change s1 (T.f1 (a₀, b'_m)) = (a₀, b'_m)
    rw [hT1]
    apply Prod.ext
    · rfl
    · change (b'_m + δ1 a₀) - δ1 a₀ = b'_m; abel
  have hts1 : T.f1.comp s1 = LinearMap.id := by
    apply LinearMap.ext; rintro ⟨a₀, b'_m⟩
    change T.f1 (a₀, b'_m - δ1 a₀) = (a₀, b'_m)
    rw [hT1]
    apply Prod.ext
    · rfl
    · change (b'_m - δ1 a₀) + δ1 a₀ = b'_m; abel
  have sth2 : s2.comp T.f2 = LinearMap.id := by
    apply LinearMap.ext; rintro ⟨a_p, b'₀⟩
    change s2 (T.f2 (a_p, b'₀)) = (a_p, b'₀)
    rw [hT2]
    apply Prod.ext
    · rfl
    · change (b'₀ + δ2 a_p) - δ2 a_p = b'₀; abel
  have hts2 : T.f2.comp s2 = LinearMap.id := by
    apply LinearMap.ext; rintro ⟨a_p, b'₀⟩
    change T.f2 (a_p, b'₀ - δ2 a_p) = (a_p, b'₀)
    rw [hT2]
    apply Prod.ext
    · rfl
    · change (b'₀ - δ2 a_p) + δ2 a_p = b'₀; abel
  have sth3 : LinearMap.id.comp T.f3 = LinearMap.id := by rw [hT3, LinearMap.id_comp]
  have hts3 : T.f3.comp LinearMap.id = LinearMap.id := by rw [hT3, LinearMap.id_comp]
  let S := invChainMap4 T LinearMap.id s1 s2 LinearMap.id hts0 sth1 hts1 sth2 hts2 sth3
  let hR := rightHomotopyToId_of_perturbedInv Φ Ψ hD1 hD2 hD3 S hts0 hts1 hts2 hts3
  exact ChainHomotopyEquiv4.ofLeftRightHomotopyInverse Φ Ψ (Ψ.comp S) hL hR

/-- **Pre-Band Source Homotopy-Equivalence Invariance of 4D 2-Handle Mapping Cones**:
for *any* 2-handle band chain map `φ : ChainMap3 A B` and *any* chain-homotopy equivalence
`E : ChainHomotopyEquiv3 A' A` (with **zero** side conditions on `E`), the mapping cones
`Cone(φ ∘ E)` and `Cone(φ)` are explicitly chain-homotopy equivalent over *every* commutative
ring `R`. -/
def mappingCone_chainHomotopyEquiv_of_sourceEquiv {R : Type*} [CommRing R]
    {A' A B : ChainComplex3 R} (φ : ChainMap3 A B) (E : ChainHomotopyEquiv3 A' A) :
    ChainHomotopyEquiv4 (mappingConeComplex4 (φ.comp E.toChainMap)) (mappingConeComplex4 φ) := by
  let C := mappingConeComplex4 (φ.comp E.toChainMap)
  let D := mappingConeComplex4 φ
  let Φ : ChainMap4 C D :=
    { f0 := E.fNeg
      f1 := (E.fZero.comp (LinearMap.fst R A'.CZero B.CNeg)).prod (LinearMap.snd R A'.CZero B.CNeg)
      f2 := (E.fPos.comp (LinearMap.fst R A'.CPos B.CZero)).prod (LinearMap.snd R A'.CPos B.CZero)
      f3 := LinearMap.id
      comm0 := by
        apply LinearMap.ext; intro a'
        have hc := LinearMap.ext_iff.mp E.f_comm_neg a'
        dsimp only [LinearMap.comp_apply] at hc
        apply Prod.ext
        · exact hc
        · rfl
      comm1 := by
        apply LinearMap.ext; rintro ⟨a'₀, b_m⟩
        have hc := LinearMap.ext_iff.mp E.f_comm_zero a'₀
        dsimp only [LinearMap.comp_apply] at hc
        apply Prod.ext
        · exact hc
        · rfl
      comm2 := by apply LinearMap.ext; rintro ⟨_, _⟩; rfl }
  let Ψ : ChainMap4 D C :=
    { f0 := E.gNeg
      f1 :=
        let pA := LinearMap.fst R A.CZero B.CNeg
        let pB := LinearMap.snd R A.CZero B.CNeg
        (E.gZero.comp pA).prod (pB - (φ.fNeg.comp E.hDZero).comp pA)
      f2 :=
        let qA := LinearMap.fst R A.CPos B.CZero
        let qB := LinearMap.snd R A.CPos B.CZero
        (E.gPos.comp qA).prod (qB + (φ.fZero.comp E.hDPos).comp qA)
      f3 := LinearMap.id
      comm0 := by
        apply LinearMap.ext; intro a
        have hg := LinearMap.ext_iff.mp E.g_comm_neg a
        have hfg := LinearMap.ext_iff.mp E.fg_neg a
        dsimp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at hg hfg
        apply Prod.ext
        · exact hg
        · change φ.fNeg (E.fNeg (E.gNeg a)) = φ.fNeg a - φ.fNeg (E.hDZero (A.dNeg a))
          rw [← map_sub φ.fNeg]
          exact congrArg φ.fNeg (eq_sub_of_add_eq hfg)
      comm1 := by
        apply LinearMap.ext; rintro ⟨a₀, b_m⟩
        have hg := LinearMap.ext_iff.mp E.g_comm_zero a₀
        have hφ := LinearMap.ext_iff.mp φ.comm_neg (E.hDZero a₀)
        have hfg := LinearMap.ext_iff.mp E.fg_zero a₀
        dsimp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at hg hφ hfg
        apply Prod.ext
        · exact hg
        · change B.dNeg (b_m - φ.fNeg (E.hDZero a₀)) - φ.fZero (E.fZero (E.gZero a₀)) =
            (B.dNeg b_m - φ.fZero a₀) + φ.fZero (E.hDPos (A.dZero a₀))
          have hφ_fg := congrArg φ.fZero hfg
          rw [map_add, map_add] at hφ_fg
          rw [map_sub B.dNeg, hφ, eq_sub_of_add_eq hφ_fg]
          abel
      comm2 := by
        apply LinearMap.ext; rintro ⟨a_p, b₀⟩
        have hφ := LinearMap.ext_iff.mp φ.comm_zero (E.hDPos a_p)
        have hfg := LinearMap.ext_iff.mp E.fg_pos a_p
        dsimp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at hφ hfg
        change B.dZero (b₀ + φ.fZero (E.hDPos a_p)) + φ.fPos (E.fPos (E.gPos a_p)) =
          B.dZero b₀ + φ.fPos a_p
        have hφ_fg := congrArg φ.fPos hfg
        rw [map_add] at hφ_fg
        rw [map_add B.dZero, hφ, eq_sub_of_add_eq hφ_fg]
        abel }
  let hR : HomotopyToId4 (Φ.comp Ψ) :=
    { h1 := E.hDZero.comp (LinearMap.fst R A.CZero B.CNeg)
      h2 := (E.hDPos.comp (LinearMap.fst R A.CPos B.CZero)).prod 0
      h3 := 0
      eq0 := E.fg_neg
      eq1 := by
        apply LinearMap.ext; rintro ⟨a₀, b_m⟩
        have hfg := LinearMap.ext_iff.mp E.fg_zero a₀
        dsimp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at hfg
        apply Prod.ext
        · exact hfg
        · change (b_m - φ.fNeg (E.hDZero a₀)) + (φ.fNeg (E.hDZero a₀) + 0) = b_m
          abel
      eq2 := by
        apply LinearMap.ext; rintro ⟨a_p, b₀⟩
        have hfg := LinearMap.ext_iff.mp E.fg_pos a_p
        dsimp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at hfg
        apply Prod.ext
        · change E.fPos (E.gPos a_p) + (A.dZero (E.hDPos a_p) + 0) = a_p
          rw [add_zero]; exact hfg
        · change (b₀ + φ.fZero (E.hDPos a_p)) + ((B.dNeg 0 - φ.fZero (E.hDPos a_p)) + 0) = b₀
          rw [map_zero, zero_sub, add_zero]; abel
      eq3 := by apply LinearMap.ext; intro b_p; simp [Φ, Ψ, D, ChainMap4.comp] }
  let hC1 : C.C1 →ₗ[R] C.C0 := E.hCZero.comp (LinearMap.fst R A'.CZero B.CNeg)
  let hC2 : C.C2 →ₗ[R] C.C1 := (E.hCPos.comp (LinearMap.fst R A'.CPos B.CZero)).prod 0
  let hC3 : C.C3 →ₗ[R] C.C2 := 0
  let T := perturbedByHomotopyChainMap4 (Ψ.comp Φ) hC1 hC2 hC3
  let δ1 : A'.CZero →ₗ[R] B.CNeg := φ.fNeg.comp (E.fNeg.comp E.hCZero - E.hDZero.comp E.fZero)
  let δ2 : A'.CPos →ₗ[R] B.CZero := φ.fZero.comp (E.hDPos.comp E.fPos - E.fZero.comp E.hCPos)
  let s1 : C.C1 →ₗ[R] C.C1 :=
    let pA := LinearMap.fst R A'.CZero B.CNeg
    let pB := LinearMap.snd R A'.CZero B.CNeg
    pA.prod (pB - δ1.comp pA)
  let s2 : C.C2 →ₗ[R] C.C2 :=
    let qA := LinearMap.fst R A'.CPos B.CZero
    let qB := LinearMap.snd R A'.CPos B.CZero
    qA.prod (qB - δ2.comp qA)
  have hT0 : T.f0 = LinearMap.id := E.gf_neg
  have hT3 : T.f3 = LinearMap.id := by
    apply LinearMap.ext; intro b_p; simp [T, perturbedByHomotopyChainMap4, Ψ, Φ, C, ChainMap4.comp, hC3]
  have hT1 : ∀ a'₀ b_m, T.f1 (a'₀, b_m) = (a'₀, b_m + δ1 a'₀) := by
    intro a'₀ b_m
    have hgf := LinearMap.ext_iff.mp E.gf_zero a'₀
    dsimp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at hgf
    apply Prod.ext
    · exact hgf
    · change (b_m - φ.fNeg (E.hDZero (E.fZero a'₀))) +
        (φ.fNeg (E.fNeg (E.hCZero a'₀)) + 0) =
        b_m + φ.fNeg (E.fNeg (E.hCZero a'₀) - E.hDZero (E.fZero a'₀))
      rw [map_sub φ.fNeg]; abel
  have hT2 : ∀ a'_p b₀, T.f2 (a'_p, b₀) = (a'_p, b₀ + δ2 a'_p) := by
    intro a'_p b₀
    have hgf := LinearMap.ext_iff.mp E.gf_pos a'_p
    dsimp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at hgf
    apply Prod.ext
    · change E.gPos (E.fPos a'_p) + (A'.dZero (E.hCPos a'_p) + 0) = a'_p
      rw [add_zero]; exact hgf
    · change (b₀ + φ.fZero (E.hDPos (E.fPos a'_p))) +
        ((B.dNeg 0 - φ.fZero (E.fZero (E.hCPos a'_p))) + 0) =
        b₀ + φ.fZero (E.hDPos (E.fPos a'_p) - E.fZero (E.hCPos a'_p))
      rw [map_zero, map_sub φ.fZero]; abel
  have hts0 : T.f0.comp LinearMap.id = LinearMap.id := by rw [hT0, LinearMap.id_comp]
  have sth0 : LinearMap.id.comp T.f0 = LinearMap.id := by rw [hT0, LinearMap.id_comp]
  have sth1 : s1.comp T.f1 = LinearMap.id := by
    apply LinearMap.ext; rintro ⟨a'₀, b_m⟩
    change s1 (T.f1 (a'₀, b_m)) = (a'₀, b_m)
    rw [hT1]
    apply Prod.ext
    · rfl
    · change (b_m + δ1 a'₀) - δ1 a'₀ = b_m; abel
  have hts1 : T.f1.comp s1 = LinearMap.id := by
    apply LinearMap.ext; rintro ⟨a'₀, b_m⟩
    change T.f1 (a'₀, b_m - δ1 a'₀) = (a'₀, b_m)
    rw [hT1]
    apply Prod.ext
    · rfl
    · change (b_m - δ1 a'₀) + δ1 a'₀ = b_m; abel
  have sth2 : s2.comp T.f2 = LinearMap.id := by
    apply LinearMap.ext; rintro ⟨a'_p, b₀⟩
    change s2 (T.f2 (a'_p, b₀)) = (a'_p, b₀)
    rw [hT2]
    apply Prod.ext
    · rfl
    · change (b₀ + δ2 a'_p) - δ2 a'_p = b₀; abel
  have hts2 : T.f2.comp s2 = LinearMap.id := by
    apply LinearMap.ext; rintro ⟨a'_p, b₀⟩
    change T.f2 (a'_p, b₀ - δ2 a'_p) = (a'_p, b₀)
    rw [hT2]
    apply Prod.ext
    · rfl
    · change (b₀ - δ2 a'_p) + δ2 a'_p = b₀; abel
  have sth3 : LinearMap.id.comp T.f3 = LinearMap.id := by rw [hT3, LinearMap.id_comp]
  let S := invChainMap4 T LinearMap.id s1 s2 LinearMap.id hts0 sth1 hts1 sth2 hts2 sth3
  let hL := leftHomotopyToId_of_perturbedInv Φ Ψ hC1 hC2 hC3 S sth0 sth1 sth2 sth3
  exact ChainHomotopyEquiv4.ofLeftRightHomotopyInverse Φ (S.comp Ψ) Ψ hL hR

/-- Elementary deformed `(h, t)` 4D 2-handle merge-band chain map
`PlanarTwoCircles R → QuadExt R h t` attaching a band saddle between two uncrossed parallel
circles (`(0 → V ⊗ V → 0) → (0 → V → 0)`). -/
def directBandMergeChainMap {R : Type*} [CommRing R] (h t : R) :
    ChainMap3 (concentratedComplex3 R (PlanarTwoCircles R))
      (concentratedComplex3 R (QuadExt R h t)) where
  fNeg := 0
  fZero := planarMergeMap h t
  fPos := 0
  comm_neg := by apply LinearMap.ext; intro _; simp
  comm_zero := by apply LinearMap.ext; intro _; simp

/-- Elementary deformed `(h, t)` 4D 2-handle split-band chain map
`QuadExt R h t → PlanarTwoCircles R` attaching a splitting band saddle to a single circle. -/
def directBandSplitChainMap {R : Type*} [CommRing R] (h t : R) :
    ChainMap3 (concentratedComplex3 R (QuadExt R h t))
      (concentratedComplex3 R (PlanarTwoCircles R)) where
  fNeg := 0
  fZero := planarSplitMap h t
  fPos := 0
  comm_neg := by apply LinearMap.ext; intro _; simp
  comm_zero := by apply LinearMap.ext; intro _; simp

/-- Pre-band 2-handle slide chain map `reidemeister2Complex3 R h t → concentratedComplex3 R (QuadExt R h t)`:
slides one attaching circle across the parallel 2-handle via the 2-crossing Reidemeister-II movie
and attaches the deformed `(h, t)` merge-band saddle along the parallel push-off. -/
def slidBandMergeChainMap {R : Type*} [CommRing R] (h t : R) :
    ChainMap3 (reidemeister2Complex3 R h t)
      (concentratedComplex3 R (QuadExt R h t)) :=
  (directBandMergeChainMap h t).comp (reidemeister2_chainHomotopyEquiv h t).toChainMap

/-- Post-band 2-handle slide chain map `concentratedComplex3 R (QuadExt R h t) → reidemeister2Complex3 R h t`:
attaches the deformed `(h, t)` split-band saddle and slides the resulting strand across the parallel
2-handle via the 2-crossing Reidemeister-II movie inverse. -/
def slidPostBandSplitChainMap {R : Type*} [CommRing R] (h t : R) :
    ChainMap3 (concentratedComplex3 R (QuadExt R h t))
      (reidemeister2Complex3 R h t) :=
  (reidemeister2_chainHomotopyEquiv h t).symm.toChainMap.comp (directBandSplitChainMap h t)

/-- Framing-curl push-off 2-handle band chain map
`rightCurlComplex3 R h t → concentratedComplex3 R (PlanarTwoCircles R)`:
changes the 2-handle parallel push-off framing by a right Reidemeister-I curl before attaching the
split-band saddle. -/
def curledFramingBandSplitChainMap {R : Type*} [CommRing R] (h t : R) :
    ChainMap3 (rightCurlComplex3 R h t)
      (concentratedComplex3 R (PlanarTwoCircles R)) :=
  (directBandSplitChainMap h t).comp (reidemeister1_right_chainHomotopyEquiv h t).toChainMap

/-- **Division-Free Deformed `(h, t)` 4D 2-Handle Slide & Framing-Curl Mapping-Cone Chain-Homotopy
Invariance**:
over *every* commutative ring `R` and arbitrary Frobenius deformation parameters `(h, t) ∈ R × R`
(covering ordinary Khovanov `(0, 0)`, Lee `(0, 1)`, and general Bar-Natan `(h, t)` simultaneously,
with zero division by `2`):
1. Pre-band 2-handle sliding across a parallel 2-handle (`Cone(slidBandMergeChainMap h t)`) is
   chain-homotopy equivalent to direct 2-handle band attachment (`Cone(directBandMergeChainMap h t)`),
2. Post-band 2-handle sliding (`Cone(slidPostBandSplitChainMap h t)`) is chain-homotopy equivalent
   to direct split-band attachment (`Cone(directBandSplitChainMap h t)`), and
3. Twisting the parallel push-off framing by a Reidemeister-I curl
   (`Cone(curledFramingBandSplitChainMap h t)`) is chain-homotopy equivalent to direct split-band
   attachment (`Cone(directBandSplitChainMap h t)`). -/
def handleSlide_twoHandleCone_chainHomotopyEquiv {R : Type*} [CommRing R] (h t : R) :
    ChainHomotopyEquiv4
        (mappingConeComplex4 (slidBandMergeChainMap h t))
        (mappingConeComplex4 (directBandMergeChainMap h t)) ×
      ChainHomotopyEquiv4
        (mappingConeComplex4 (directBandSplitChainMap h t))
        (mappingConeComplex4 (slidPostBandSplitChainMap h t)) ×
      ChainHomotopyEquiv4
        (mappingConeComplex4 (curledFramingBandSplitChainMap h t))
        (mappingConeComplex4 (directBandSplitChainMap h t)) :=
  (mappingCone_chainHomotopyEquiv_of_sourceEquiv
      (directBandMergeChainMap h t) (reidemeister2_chainHomotopyEquiv h t),
   mappingCone_chainHomotopyEquiv_of_targetEquiv
      (directBandSplitChainMap h t) (reidemeister2_chainHomotopyEquiv h t).symm,
   mappingCone_chainHomotopyEquiv_of_sourceEquiv
      (directBandSplitChainMap h t) (reidemeister1_right_chainHomotopyEquiv h t))

/-- **Induced `R`-Linear Cohomology Isomorphisms (`H⁰..H³`) for 4D 2-Handle Band Slides**:
sliding a 2-handle band attachment across a parallel 2-handle induces `R`-linear cohomology
isomorphisms across all four mapping-cone degrees `H⁰, H¹, H², H³`. -/
def handleSlide_twoHandleCone_cohomologyLinearEquivs {R : Type*} [CommRing R] (h t : R) :
    let C_slid := mappingConeComplex4 (slidBandMergeChainMap h t)
    let C_dir := mappingConeComplex4 (directBandMergeChainMap h t)
    (C_slid.H0 ≃ₗ[R] C_dir.H0) × (C_slid.H1 ≃ₗ[R] C_dir.H1) ×
      (C_slid.H2 ≃ₗ[R] C_dir.H2) × (C_slid.H3 ≃ₗ[R] C_dir.H3) :=
  let E := (handleSlide_twoHandleCone_chainHomotopyEquiv h t).1
  (E.H0LinearEquiv, E.H1LinearEquiv, E.H2LinearEquiv, E.H3LinearEquiv)

/-- **3-Strand Braid-Band Handle-Slide Compatibility With Deformed `(h, t)` Reidemeister III**:
on the 3-crossing positive braid complexes `σ₁ σ₂ σ₁` (`reidemeister3LeftComplex4 R h t`) and
`σ₂ σ₁ σ₂` (`reidemeister3RightComplex4 R h t`), attaching a merge-band saddle along strands `(0, 1)`
vs. strands `(1, 2)` on the all-`0` resolution `PlanarThreeCircles R` followed by merging the third
circle (`planarMergeMap h t ∘ planarMerge01 h t` vs. `planarMergeMap h t ∘ planarMerge12 h t`) is
strictly intertwined by `(reidemeister3_chainHomotopyEquiv h t).f0` and `(·).g0`. -/
theorem braidBandSlide_reidemeister3_intertwines {R : Type*} [CommRing R] (h t : R) :
    ((planarMergeMap h t).comp (planarMerge12 h t)).comp
        (reidemeister3_chainHomotopyEquiv h t).f0 =
      (planarMergeMap h t).comp (planarMerge01 h t) ∧
    ((planarMergeMap h t).comp (planarMerge01 h t)).comp
        (reidemeister3_chainHomotopyEquiv h t).g0 =
      (planarMergeMap h t).comp (planarMerge12 h t) := by
  have hassoc := (planar_frobenius_2d_cube_faces h t).1
  constructor
  · apply LinearMap.ext; intro W
    have ha := LinearMap.ext_iff.mp hassoc W
    dsimp only [LinearMap.comp_apply] at ha
    change planarMergeMap h t (planarMerge12 h t
        ((reidemeister3_chainHomotopyEquiv h t).f0 W)) =
      planarMergeMap h t (planarMerge01 h t W)
    have hf0 : (reidemeister3_chainHomotopyEquiv h t).f0 W = W := rfl
    rw [hf0, ha]
  · apply LinearMap.ext; intro W
    have ha := LinearMap.ext_iff.mp hassoc W
    dsimp only [LinearMap.comp_apply] at ha
    change planarMergeMap h t (planarMerge01 h t
        ((reidemeister3_chainHomotopyEquiv h t).g0 W)) =
      planarMergeMap h t (planarMerge12 h t W)
    have hg0 : (reidemeister3_chainHomotopyEquiv h t).g0 W = W := rfl
    rw [hg0, ha]

end HandleSlideAndMappingCones

/-! ## Section 2: Global Sewing, Torus Detection Transcendence, Multi-Recipient Joint Derivation Audit, and DVR Good-Reduction Profile Descent (`X-close.tex` §§11–13) -/

section GlobalSewingAndProfileAudit

/-! ### Subsection 2.1: Sign-Sector Idempotent Equivalence `F' ≃ₗ[F'] F₁^χ` & Characteristic-`2` Nilpotent Collapse (`X-close.tex` §11.1 `sew:signs`) -/

/-- Normalized seam-volume involution `u := c⁻¹ · b_A ∈ F₁ = F'[b_A] / (b_A² - c²)` obtained after
adjoining the classical pants square-root generator `b_A = QuadExt.gen` and normalizing by the unit
`c ∈ (F')ˣ` from the remaining seams and slots (`X-close.tex` §11.1 lines 163–167 & 200–213). -/
def seamNormalizedInvolution {F' : Type*} [CommRing F'] (c : F'ˣ) :
    QuadExt F' 0 ((↑c : F') ^ 2) :=
  ⟨0, (↑(c⁻¹) : F')⟩

/-- Sector projection idempotent `p_χ := half · (1 + χ · u)` (`χ ∈ Bool`) in
`F₁ = QuadExt F' 0 ((↑c : F') ^ 2)` (`X-close.tex` §11.1 lines 187–213). -/
def seamSectorIdempotent {F' : Type*} [CommRing F'] (half : F') (c : F'ˣ) (χ : Bool) :
    QuadExt F' 0 ((↑c : F') ^ 2) :=
  half • (1 + (boolSign χ : F') • seamNormalizedInvolution c)

/-- **Orthogonal Idempotent & Eigenvalue Properties of `seamSectorIdempotent`
(`X-close.tex` §11.1 `sew:signs`)**:
over *any* commutative ring `F'` with `2 * half = 1` and unit `c ∈ (F')ˣ`, `u = seamNormalizedInvolution c`
and `p_χ = seamSectorIdempotent half c χ` satisfy `u² = 1`, `p_true + p_false = 1`,
`p_true * p_false = 0`, `p_χ * p_χ = p_χ`, and `u * p_χ = boolSign χ • p_χ`. -/
theorem seamSectorIdempotent_properties {F' : Type*} [CommRing F']
    {half : F'} (h2 : (2 : F') * half = 1) (c : F'ˣ) :
    let u := seamNormalizedInvolution c
    let pPlus := seamSectorIdempotent half c true
    let pMinus := seamSectorIdempotent half c false
    u * u = 1 ∧
      pPlus + pMinus = 1 ∧
      pPlus * pMinus = 0 ∧
      (∀ χ : Bool, seamSectorIdempotent half c χ * seamSectorIdempotent half c χ =
        seamSectorIdempotent half c χ) ∧
      (∀ χ : Bool, u * seamSectorIdempotent half c χ =
        (boolSign χ : F') • seamSectorIdempotent half c χ) := by
  have hc : (↑(c⁻¹) : F') * (↑c : F') = 1 := Units.inv_mul c
  have hc_sq : ((↑c : F') ^ 2) * (↑(c⁻¹) : F') * (↑(c⁻¹) : F') = 1 := by
    calc
      ((↑c : F') ^ 2) * (↑(c⁻¹) : F') * (↑(c⁻¹) : F')
        = ((↑(c⁻¹) : F') * (↑c : F')) ^ 2 := by ring
      _ = 1 := by rw [hc, one_pow]
  have hu_sq : seamNormalizedInvolution c * seamNormalizedInvolution c = 1 := by
    apply QuadExt.ext
    · change 0 * 0 + ((↑c : F') ^ 2) * (↑(c⁻¹) : F') * (↑(c⁻¹) : F') = 1
      rw [zero_mul, zero_add]; exact hc_sq
    · simp [seamNormalizedInvolution]
  refine ⟨hu_sq, ?_, ?_, ?_, ?_⟩
  · apply QuadExt.ext <;> simp [seamSectorIdempotent, seamNormalizedInvolution, boolSign]
    linear_combination h2
  · apply QuadExt.ext <;> simp [seamSectorIdempotent, seamNormalizedInvolution, boolSign]
    · linear_combination -(half ^ 2) * hc_sq
    · ring
  · intro χ
    have hbs : (boolSign χ : F') ^ 2 = 1 := boolSign_sq χ
    apply QuadExt.ext <;> simp [seamSectorIdempotent, seamNormalizedInvolution]
    · linear_combination
        (half ^ 2 * (boolSign χ : F') ^ 2) * hc_sq + (half ^ 2) * hbs + half * h2
    · linear_combination (half * (boolSign χ : F') * (↑(c⁻¹) : F')) * h2
  · intro χ
    have hbs : (boolSign χ : F') ^ 2 = 1 := boolSign_sq χ
    apply QuadExt.ext <;> simp [seamSectorIdempotent, seamNormalizedInvolution]
    · linear_combination (half * (boolSign χ : F')) * hc_sq
    · linear_combination -(half * (↑(c⁻¹) : F')) * hbs

/-- Projected `χ`-sector `F'`-submodule `F₁^χ := {w ∈ F₁ | w * p_χ = w}` (`X-close.tex` §11.1). -/
def seamSectorSubmodule {F' : Type*} [CommRing F'] (half : F') (c : F'ˣ) (χ : Bool) :
    Submodule F' (QuadExt F' 0 ((↑c : F') ^ 2)) where
  carrier := {w | w * seamSectorIdempotent half c χ = w}
  zero_mem' := zero_mul _
  add_mem' {w₁ w₂} hw₁ hw₂ := by change (w₁ + w₂) * _ = w₁ + w₂; rw [add_mul, hw₁, hw₂]
  smul_mem' r {w} hw := by change (r • w) * _ = r • w; rw [smul_mul_assoc, hw]

/-- **Explicit Sector Equivalence `F' ≃ₗ[F'] F₁^χ` With Constant-Extraction Inverse `w ↦ 2 * w.1.re`
(`X-close.tex` §11.1 `sew:signs`, lines 199–213)**:
multiplication by `p_χ` (`x ↦ QuadExt.ofBase x * p_χ`) is an `F'`-linear equivalence from `F'` onto
`seamSectorSubmodule half c χ` whose exact two-sided inverse extracts the constant coefficient `w.1.re`
and multiplies by `2`, and preserves multiplication (`(x * y) · p_χ = (x · p_χ) * (y · p_χ)`). -/
def seamSectorLinearEquiv {F' : Type*} [CommRing F']
    {half : F'} (h2 : (2 : F') * half = 1) (c : F'ˣ) (χ : Bool) :
    F' ≃ₗ[F'] seamSectorSubmodule half c χ where
  toFun x :=
    ⟨QuadExt.ofBase x * seamSectorIdempotent half c χ, by
      change (QuadExt.ofBase x * seamSectorIdempotent half c χ) * seamSectorIdempotent half c χ = _
      rw [mul_assoc, (seamSectorIdempotent_properties h2 c).2.2.2.1 χ]⟩
  invFun w := (2 : F') * w.1.re
  left_inv x := by
    change (2 : F') * (QuadExt.ofBase x * seamSectorIdempotent half c χ).re = x
    simp [seamSectorIdempotent, seamNormalizedInvolution]
    linear_combination x * h2
  right_inv w := by
    rcases w with ⟨w, hw⟩
    change (⟨_, _⟩ : seamSectorSubmodule half c χ) = ⟨w, hw⟩
    apply Subtype.ext
    have hw_eq : w * seamSectorIdempotent half c χ = w := hw
    have him := congrArg QuadExt.im hw_eq
    simp [seamSectorIdempotent, seamNormalizedInvolution] at him
    apply QuadExt.ext <;> simp [seamSectorIdempotent, seamNormalizedInvolution]
    · linear_combination w.re * h2
    · linear_combination (2 : F') * him - w.im * h2
  map_add' x y := by
    apply Subtype.ext
    change QuadExt.ofBase (x + y) * _ = QuadExt.ofBase x * _ + QuadExt.ofBase y * _
    rw [map_add, add_mul]
  map_smul' r x := by
    apply Subtype.ext
    change QuadExt.ofBase (r * x) * _ = r • (QuadExt.ofBase x * _)
    apply QuadExt.ext <;> simp [QuadExt.ofBase] <;> ring

theorem seamSector_mul_compat {F' : Type*} [CommRing F']
    {half : F'} (h2 : (2 : F') * half = 1) (c : F'ˣ) (χ : Bool) (x y : F') :
    (seamSectorLinearEquiv h2 c χ (x * y)).1 =
      (seamSectorLinearEquiv h2 c χ x).1 * (seamSectorLinearEquiv h2 c χ y).1 := by
  change QuadExt.ofBase (x * y) * seamSectorIdempotent half c χ =
    (QuadExt.ofBase x * seamSectorIdempotent half c χ) *
      (QuadExt.ofBase y * seamSectorIdempotent half c χ)
  rw [map_mul]
  have hidem := (seamSectorIdempotent_properties h2 c).2.2.2.1 χ
  calc
    (QuadExt.ofBase x * QuadExt.ofBase y) * seamSectorIdempotent half c χ
      = QuadExt.ofBase x * QuadExt.ofBase y *
          (seamSectorIdempotent half c χ * seamSectorIdempotent half c χ) := by
          rw [hidem, mul_assoc]
    _ = (QuadExt.ofBase x * seamSectorIdempotent half c χ) *
          (QuadExt.ofBase y * seamSectorIdempotent half c χ) := by ring

/-- **Sharpness Ruling — Characteristic-`2` Collapse of Seam Sign-Sector Splitting**:
over `ZMod 2`, in `F₁ = QuadExt (ZMod 2) 0 1` (`u² = 1`), `1 + u ≠ 0` yet `(1 + u)² = 0` (so `F₁` is
a non-reduced local ring isomorphic to `𝔽₂[ε]/(ε²)` rather than `𝔽₂ × 𝔽₂`), and **no** nontrivial
idempotent `e ∉ {0, 1}` exists in `F₁`. -/
theorem seamSector_splitting_fails_in_char_two :
    let u : QuadExt (ZMod 2) 0 1 := ⟨0, 1⟩
    u * u = 1 ∧
      (1 + u : QuadExt (ZMod 2) 0 1) ≠ 0 ∧
      (1 + u : QuadExt (ZMod 2) 0 1) ^ 2 = 0 ∧
      ∀ e : QuadExt (ZMod 2) 0 1, e * e = e → e = 0 ∨ e = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply QuadExt.ext <;> decide
  · intro h0
    have him : (1 + (⟨0, 1⟩ : QuadExt (ZMod 2) 0 1)).im = 0 := congrArg QuadExt.im h0
    exact absurd him (by decide)
  · rw [sq]
    apply QuadExt.ext <;> decide
  · rintro ⟨a, b⟩
    fin_cases a <;> fin_cases b <;> intro he
    · left; rfl
    · exfalso; exact absurd (congrArg QuadExt.re he) (by decide)
    · right; rfl
    · exfalso; exact absurd (congrArg QuadExt.im he) (by decide)

/-! ### Subsection 2.2: Normalized Sewing Bar Length-`0` `H⁰` Injection (`sew:inj`) & Characteristic-Zero Torus Detection (`X:detection`) -/

/-- Explicit `N`-step iterated additive group homomorphism
`H0 0 →(step 0) H0 1 → ... →(step (N - 1)) H0 N` (preserving the concrete composite morphism in
all conclusions rather than existentially erasing it). -/
def iteratedStepAddMonoidHom (H0 : ℕ → Type*) [∀ n, AddCommGroup (H0 n)]
    (step : ∀ n : ℕ, H0 n →+ H0 (n + 1)) :
    (N : ℕ) → (H0 0 →+ H0 N)
  | 0 => AddMonoidHom.id (H0 0)
  | n + 1 => (step n).comp (iteratedStepAddMonoidHom H0 step n)

/-- **Normalized Sewing Bar Length-`0` `H⁰` Injection (`X-close.tex` §11.2 Theorem `sew:inj`)**:
given an `N`-step skeletal bar tower `H0 0 →(step 0) H0 1 → ... → H0 N` where each step fits into a
long exact cohomology fragment `H_neg1 n →(conn n) H0 n →(step n) H0 (n + 1)`
(`∀ x, step n x = 0 → ∃ y, conn n y = x`), separates the two implications:
1. **`H⁻¹ = 0 ⟹ conn = 0`**: vanishing of `H_neg1 n` (`∀ n < N, ∀ y : H_neg1 n, y = 0`) forces
   `conn n = 0` for all `n < N`; and
2. **`conn = 0 ⟹ step Injective & Explicit Iterated Composition Injective`**: vanishing of
   `conn n` (`n < N`) implies injectivity of every single step `step n` (`n < N`) and injectivity
   of the explicit iterated composition `iteratedStepAddMonoidHom H0 step N : H0 0 →+ H0 N`. -/
theorem skeletal_bar_H0_injective_of_layer_H_neg_one_zero :
    ∀ (N : ℕ) (H0 H_neg1 : ℕ → Type*)
      [∀ n, AddCommGroup (H0 n)] [∀ n, AddCommGroup (H_neg1 n)]
      (step : ∀ n : ℕ, H0 n →+ H0 (n + 1))
      (conn : ∀ n : ℕ, H_neg1 n →+ H0 n),
      ((∀ n : ℕ, n < N → ∀ y : H_neg1 n, y = 0) →
        (∀ n : ℕ, n < N → conn n = 0)) ∧
      ((∀ n : ℕ, n < N → ∀ x : H0 n, step n x = 0 → ∃ y : H_neg1 n, conn n y = x) →
        (∀ n : ℕ, n < N → conn n = 0) →
        (∀ n : ℕ, n < N → Function.Injective (step n)) ∧
          Function.Injective (iteratedStepAddMonoidHom H0 step N)) := by
  intro N H0 H_neg1 _ _ step conn
  refine ⟨fun hH0 n hn => AddMonoidHom.ext (fun y => by rw [hH0 n hn y, map_zero]; rfl),
    fun hexact hconn0 => ?_⟩
  have hstep_inj : ∀ n : ℕ, n < N → Function.Injective (step n) := by
    intro n hn
    rw [← AddMonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro x hx
    rw [AddMonoidHom.mem_ker] at hx
    obtain ⟨y, rfl⟩ := hexact n hn x hx
    rw [hconn0 n hn]; rfl
  refine ⟨hstep_inj, ?_⟩
  have hind : ∀ k : ℕ, k ≤ N → Function.Injective (iteratedStepAddMonoidHom H0 step k) := by
    intro k
    induction k with
    | zero => intro _; exact Function.injective_id
    | succ m ih =>
      intro hm
      change Function.Injective ((step m).comp (iteratedStepAddMonoidHom H0 step m))
      exact (hstep_inj m (Nat.lt_of_succ_le hm)).comp (ih (Nat.le_of_succ_le hm))
  exact hind N (le_refl N)

/-- **Sharpness Counterexample — Failure of Length-`0` Sewing Injection When `H⁻¹_δ(L₁) ≠ 0`**:
if a positive-length normalized bar layer violates the relative `δ`-bound `b(D) ≥ 1` so that
`H⁻¹_δ(L₁) = ℤ` and `conn 0 = id_ℤ` kills the vacuum `1 ∈ H⁰(S₀) = ℤ`, then the exact bar step
`step 0 : ℤ →+ ℤ` (`step 0 = 0`) fails to be injective and annihilates the vacuum. -/
theorem skeletal_bar_H0_not_injective_counterexample :
    let step0 : ℤ →+ ℤ := 0
    let conn0 : ℤ →+ ℤ := AddMonoidHom.id ℤ
    (∀ x : ℤ, step0 x = 0 → ∃ y : ℤ, conn0 y = x) ∧
      step0 (1 : ℤ) = 0 ∧
      ¬ Function.Injective step0 := by
  refine ⟨fun x _ => ⟨x, rfl⟩, rfl, ?_⟩
  intro hinj
  have h10 : (1 : ℤ) = 0 := hinj (rfl : (0 : ℤ →+ ℤ) 1 = (0 : ℤ →+ ℤ) 0)
  exact one_ne_zero h10

/-- Chain rule for a `k`-linear derivation `D : A →ₗ[k] A` applied to `Polynomial.aeval t P`:
`D (aeval t P) = aeval t (derivative P) * D t`. -/
theorem derivation_aeval_eq {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
    (D : A →ₗ[k] A) (hLeib : ∀ x y : A, D (x * y) = D x * y + x * D y)
    (t : A) (P : Polynomial k) :
    D (Polynomial.aeval t P) = Polynomial.aeval t (Polynomial.derivative P) * D t := by
  have hd1 : D 1 = 0 := by
    have h1 := hLeib 1 1
    rw [one_mul] at h1
    linear_combination -h1
  have hd_pow : ∀ n : ℕ, D (t ^ (n + 1)) = ((n + 1 : ℕ) : A) * t ^ n * D t := by
    intro n
    induction n with
    | zero =>
      rw [zero_add, pow_one, pow_zero, Nat.cast_one, one_mul, one_mul]
    | succ m ih =>
      rw [pow_succ t (m + 1), hLeib, ih]
      push_cast
      ring
  have hd_monom : ∀ (i : ℕ) (c : k),
      D (Polynomial.aeval t (Polynomial.monomial i c)) =
        Polynomial.aeval t (Polynomial.derivative (Polynomial.monomial i c)) * D t := by
    intro i c
    cases i with
    | zero =>
      rw [Polynomial.aeval_monomial, pow_zero, mul_one, Algebra.algebraMap_eq_smul_one,
        map_smul, hd1, smul_zero, Polynomial.derivative_monomial, Nat.cast_zero, mul_zero,
        map_zero, map_zero, zero_mul]
    | succ n =>
      rw [Polynomial.aeval_monomial, ← Algebra.smul_def, map_smul, hd_pow n, Algebra.smul_def,
        Polynomial.derivative_monomial, Nat.add_sub_cancel, Polynomial.aeval_monomial,
        map_mul, map_natCast]
      ring
  conv_lhs => rw [Polynomial.as_sum_range P]
  conv_rhs => rw [Polynomial.as_sum_range P]
  rw [map_sum (Polynomial.aeval t), map_sum D, map_sum Polynomial.derivative,
    map_sum (Polynomial.aeval t), Finset.sum_mul]
  refine Finset.sum_congr rfl (fun i _ => hd_monom i (P.coeff i))

/-- **Unconditional Characteristic-Zero Derivation Transcendence & Parallel Cap-Torus Detection
(`X-close.tex` §11.2 Theorem `X:detection`, lines 315–348)**:
over *any* characteristic-zero field `k` (`[Field k] [CharZero k]`) and integral domain `A`
(`[CommRing A] [IsDomain A] [Algebra k A]`), if `D : A →ₗ[k] A` is a `k`-linear derivation
(`∀ x y, D (x * y) = D x * y + x * D y`) and `t ∈ A` has **nonzero differential `D t ≠ 0`**, then:
1. `t` is transcendental over `k` (`∀ P : Polynomial k, Polynomial.aeval t P = 0 → P = 0`),
2. All monomial powers `fun j : ℕ => t ^ j` are `k`-linearly independent in `A`, and
3. (**Torus Detection `X:detection`**): for *any* `k`-vector spaces `HV` (`H^{0,0} V(X_i)`) and
   `HW` (`H^{0,0} W^{fin}`), forward reduction map `α : HV →ₗ[k] HW`, **injective** length-`0`
   sewing map `ι : A →ₗ[k] HW` (`Theorem sew:inj`), and parallel cap-torus classes `c : ℕ → HV`
   satisfying `∀ j : ℕ, α (c j) = ι (t ^ j)`, the family `c : ℕ → HV` is **unconditionally
   `k`-linearly independent** in `HV`. -/
theorem transcendental_and_torus_detection_of_derivation_ne_zero
    {k A : Type*} [Field k] [CharZero k] [CommRing A] [IsDomain A] [Algebra k A]
    (D : A →ₗ[k] A) (hLeib : ∀ x y : A, D (x * y) = D x * y + x * D y)
    {t : A} (hDt : D t ≠ 0) :
    (∀ P : Polynomial k, Polynomial.aeval t P = 0 → P = 0) ∧
      LinearIndependent k (fun j : ℕ => t ^ j) ∧
      (∀ {HV HW : Type*} [AddCommGroup HV] [Module k HV] [AddCommGroup HW] [Module k HW]
        (α : HV →ₗ[k] HW) (ι : A →ₗ[k] HW),
        Function.Injective ι →
        ∀ (c : ℕ → HV), (∀ j : ℕ, α (c j) = ι (t ^ j)) →
          LinearIndependent k c) := by
  have htrans_deg : ∀ (m : ℕ) (P : Polynomial k),
      P.natDegree ≤ m → Polynomial.aeval t P = 0 → P = 0 := by
    intro m
    induction m with
    | zero =>
      intro P hdeg hP0
      rw [Nat.le_zero] at hdeg
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg] at hP0 ⊢
      rw [Polynomial.aeval_C] at hP0
      have hc0 : P.coeff 0 = 0 :=
        (RingHom.injective (algebraMap k A)) (hP0.trans (map_zero _).symm)
      rw [hc0, map_zero]
    | succ m ih =>
      intro P hdeg hP0
      by_cases hle : P.natDegree ≤ m
      · exact ih P hle hP0
      · have hdeg_eq : P.natDegree = m + 1 := by omega
        have hDP : Polynomial.aeval t (Polynomial.derivative P) * D t = 0 := by
          rw [← derivation_aeval_eq D hLeib t P, hP0, map_zero]
        have hderiv_eval : Polynomial.aeval t (Polynomial.derivative P) = 0 :=
          (mul_eq_zero.mp hDP).resolve_right hDt
        have hderiv_deg : (Polynomial.derivative P).natDegree ≤ m := by
          rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
          intro n hn
          rw [Polynomial.coeff_derivative]
          have hcoeff : P.coeff (n + 1) = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          rw [hcoeff, zero_mul]
        have hderiv_zero : Polynomial.derivative P = 0 := ih _ hderiv_deg hderiv_eval
        have hlead_mul : P.coeff (m + 1) * ((m + 1 : ℕ) : k) = 0 := by
          have hc := congrArg (fun Q : Polynomial k => Q.coeff m) hderiv_zero
          simpa [Polynomial.coeff_derivative] using hc
        have hm1_ne : ((m + 1 : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
        have hlead_zero : P.leadingCoeff = 0 := by
          rw [Polynomial.leadingCoeff, hdeg_eq]
          exact (mul_eq_zero.mp hlead_mul).resolve_right hm1_ne
        have hP_zero : P = 0 := Polynomial.leadingCoeff_eq_zero.mp hlead_zero
        rw [hP_zero] at hdeg_eq
        exact absurd hdeg_eq (by simp)
  have htrans : ∀ P : Polynomial k, Polynomial.aeval t P = 0 → P = 0 :=
    fun P hP0 => htrans_deg P.natDegree P (le_refl _) hP0
  have hlin_t : LinearIndependent k (fun j : ℕ => t ^ j) := by
    rw [linearIndependent_iff']
    intro s g hsum i hi
    let P : Polynomial k := ∑ j ∈ s, Polynomial.monomial j (g j)
    have hP_eval : Polynomial.aeval t P = 0 := by
      dsimp only [P]
      rw [map_sum (Polynomial.aeval t)]
      have hconv : (∑ j ∈ s, Polynomial.aeval t (Polynomial.monomial j (g j))) =
          ∑ j ∈ s, g j • t ^ j := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [Polynomial.aeval_monomial, Algebra.smul_def]
      rw [hconv, hsum]
    have hP0 : P = 0 := htrans P hP_eval
    have hci : P.coeff i = 0 := by rw [hP0, Polynomial.coeff_zero]
    dsimp only [P] at hci
    rw [Polynomial.finsetSum_coeff] at hci
    simpa [Polynomial.coeff_monomial, hi] using hci
  refine ⟨htrans, hlin_t, ?_⟩
  intro HV HW _ _ _ _ α ι hι_inj c hαc
  rw [linearIndependent_iff']
  intro s g hsum i hi
  have hα_sum : α (∑ j ∈ s, g j • c j) = 0 := by rw [hsum, map_zero]
  rw [map_sum α] at hα_sum
  have hconv : (∑ j ∈ s, α (g j • c j)) = ι (∑ j ∈ s, g j • t ^ j) := by
    rw [map_sum ι]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [map_smul α, hαc j, map_smul ι]
  rw [hconv] at hα_sum
  have ht_sum : ∑ j ∈ s, g j • t ^ j = 0 := hι_inj (hα_sum.trans (map_zero ι).symm)
  exact linearIndependent_iff'.mp hlin_t s g ht_sum i hi

/-- **Sharpness Ruling — Characteristic-`p` Inseparable Failure of `D t ≠ 0 ⟹ Transcendental`**:
in characteristic `2` (`A = Polynomial (ZMod 2) = 𝔽₂[T]`), the injective squaring ring homomorphism
`sqHom : P(Y) ↦ P(Y²)` maps `𝔽₂[Y]` onto the constant subring `𝔽₂[T²] ≤ ker(Polynomial.derivative)`
(`∀ P, (sqHom P).derivative = 0`), and `t = T` has **nonzero derivative `derivative T = 1 ≠ 0`**,
yet `t` satisfies the nontrivial degree-`2` algebraic equation `1 * t² + sqHom Y * 1 = 0` over the
derivation-constant subring `im(sqHom)` — certifying why `[CharZero k]` in `X-close.tex` line 345
is strictly necessary. -/
theorem derivation_ne_zero_not_transcendental_in_char_two :
    let A := Polynomial (ZMod 2)
    let sqHom : A →+* A := Polynomial.eval₂RingHom Polynomial.C (Polynomial.X ^ 2)
    Function.Injective sqHom ∧
      (∀ P : A, Polynomial.derivative (sqHom P) = 0) ∧
      Polynomial.derivative (Polynomial.X : A) ≠ 0 ∧
      (Polynomial.X : A) ^ 2 + sqHom Polynomial.X = 0 := by
  intro A sqHom
  have hsq_monom : ∀ (n : ℕ) (c : ZMod 2),
      sqHom (Polynomial.monomial n c) = Polynomial.monomial (2 * n) c := by
    intro n c
    change Polynomial.eval₂ Polynomial.C (Polynomial.X ^ 2) (Polynomial.monomial n c) = _
    rw [Polynomial.eval₂_monomial, ← Polynomial.C_mul_X_pow_eq_monomial, ← pow_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro P Q hPQ
    ext n
    have hcoeff := congrArg (fun R : A => R.coeff (2 * n)) hPQ
    have hval : ∀ R : A, (sqHom R).coeff (2 * n) = R.coeff n := by
      intro R
      conv_lhs => rw [Polynomial.as_sum_range R]
      rw [map_sum sqHom, Polynomial.finsetSum_coeff]
      have hterm : ∀ i : ℕ,
          (sqHom (Polynomial.monomial i (R.coeff i))).coeff (2 * n) =
            if i = n then R.coeff n else 0 := by
        intro i
        rw [hsq_monom, Polynomial.coeff_monomial]
        by_cases h : i = n
        · subst h; simp
        · have h2 : 2 * i ≠ 2 * n := by omega
          simp [h, h2]
      simp_rw [hterm]
      by_cases hn : n < R.natDegree + 1
      · simp [Finset.mem_range.mpr hn]
      · have hn_gt : R.natDegree < n := by omega
        rw [Finset.sum_eq_zero (fun i hi => by
          have hi_lt : i < R.natDegree + 1 := Finset.mem_range.mp hi
          have hne : i ≠ n := by omega
          simp [hne])]
        exact (Polynomial.coeff_eq_zero_of_natDegree_lt hn_gt).symm
    rw [← hval P, ← hval Q, hcoeff]
  · intro P
    conv_lhs => rw [Polynomial.as_sum_range P]
    rw [map_sum sqHom, map_sum Polynomial.derivative]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    rw [hsq_monom, Polynomial.derivative_monomial]
    have h20 : ((2 * i : ℕ) : ZMod 2) = 0 := by
      push_cast; exact zero_mul _
    rw [h20, mul_zero, map_zero]
  · rw [Polynomial.derivative_X]
    exact one_ne_zero
  · have hX : sqHom Polynomial.X = Polynomial.X ^ 2 := by
      change Polynomial.eval₂ Polynomial.C (Polynomial.X ^ 2) Polynomial.X = _
      rw [Polynomial.eval₂_X]
    rw [hX]
    ext n
    rw [Polynomial.coeff_add, Polynomial.coeff_zero]
    have hz2 : ∀ x : ZMod 2, x + x = 0 := by intro x; fin_cases x <;> decide
    exact hz2 _

/-! ### Subsection 2.3: All-Plus Sector Horizontal Isolation & Multi-Recipient Joint Tangent vs. Summed Translation Audit (`X-close.tex` §§12.2–12.3 `sew:finish`, `sew:product`, `X:profile`) -/

/-- All-plus seam-volume sign tuple `(+, ..., +) : Fin m → Bool` (`X-close.tex` §11.1 line 216). -/
def allPlusSector (m : ℕ) : Fin m → Bool :=
  fun _ => true

/-- Sector-wise direct-sum translation operator `⊕_χ dW χ` across the `2^m` seam-volume sign
sectors `χ : Fin m → Bool` (`X-close.tex` §12.2 `sew:finish`). -/
def sectorDirectSumDifferential {k : Type*} [CommRing k] {m : ℕ}
    {W ΩW : (Fin m → Bool) → Type*}
    [∀ χ, AddCommGroup (W χ)] [∀ χ, Module k (W χ)]
    [∀ χ, AddCommGroup (ΩW χ)] [∀ χ, Module k (ΩW χ)]
    (dW : ∀ χ : Fin m → Bool, W χ →ₗ[k] ΩW χ) :
    (∀ χ : Fin m → Bool, W χ) →ₗ[k] (∀ χ : Fin m → Bool, ΩW χ) where
  toFun w χ := dW χ (w χ)
  map_add' x y := by funext χ; exact map_add (dW χ) (x χ) (y χ)
  map_smul' r x := by funext χ; exact map_smul (dW χ) r (x χ)

/-- **All-Plus Sector Filtered Horizontal Cohomology Isolation
(`X-close.tex` §12.2 `sew:finish` & §12.3 `sew:product`, lines 450–513 & 624–683)**:
suppose the `m`-recipient sewn cohomology decomposes into `2^m` seam-volume sectors
`W : (Fin m → Bool) → Type*` with sector-preserving translation `dW χ : W χ →ₗ[k] ΩW χ` and an
exhaustive bar filtration `F χ : ℕ → Submodule k (W χ)` (`∀ x, ∃ n, x ∈ F χ n`) such that:
1. Every positive bar layer has zero horizontal leading classes
   (`∀ χ n x, x ∈ F χ (n + 1) → dW χ x = 0 → x ∈ F χ n`), and
2. Off `allPlusSector m = (+, ..., +)`, length `0` has no horizontal classes
   (`∀ χ ≠ allPlusSector m, ∀ x ∈ F χ 0, dW χ x = 0 → x = 0`, because `k_O ∈ K^+`).
Then projection to `allPlusSector m` induces a canonical `k`-linear isomorphism
`ker(sectorDirectSumDifferential dW) ≃ₗ[k] ker((dW (allPlusSector m)).domRestrict (F (allPlusSector m) 0))`. -/
def allPlus_sector_filtered_horizontal_equiv
    {k : Type*} [CommRing k] {m : ℕ}
    {W ΩW : (Fin m → Bool) → Type*}
    [∀ χ, AddCommGroup (W χ)] [∀ χ, Module k (W χ)]
    [∀ χ, AddCommGroup (ΩW χ)] [∀ χ, Module k (ΩW χ)]
    (dW : ∀ χ : Fin m → Bool, W χ →ₗ[k] ΩW χ)
    (F : ∀ χ : Fin m → Bool, ℕ → Submodule k (W χ))
    (hexh : ∀ (χ : Fin m → Bool) (x : W χ), ∃ n : ℕ, x ∈ F χ n)
    (hpos : ∀ (χ : Fin m → Bool) (n : ℕ) (x : W χ),
      x ∈ F χ (n + 1) → dW χ x = 0 → x ∈ F χ n)
    (hoff : ∀ χ : Fin m → Bool, χ ≠ allPlusSector m →
      ∀ x : W χ, x ∈ F χ 0 → dW χ x = 0 → x = 0) :
    LinearMap.ker (sectorDirectSumDifferential dW) ≃ₗ[k]
      LinearMap.ker ((dW (allPlusSector m)).domRestrict (F (allPlusSector m) 0)) := by
  have hdesc : ∀ (χ : Fin m → Bool) (n : ℕ) (x : W χ),
      x ∈ F χ n → dW χ x = 0 → x ∈ F χ 0 := by
    intro χ n
    induction n with
    | zero => intro x hx _; exact hx
    | succ l ih =>
      intro x hx hd0
      exact ih x (hpos χ l x hx hd0) hd0
  have hinF0 : ∀ (χ : Fin m → Bool) (x : W χ), dW χ x = 0 → x ∈ F χ 0 := by
    intro χ x hd0
    obtain ⟨n, hn⟩ := hexh χ x
    exact hdesc χ n x hn hd0
  let plus := allPlusSector m
  let K_tot := LinearMap.ker (sectorDirectSumDifferential dW)
  let K_plus := LinearMap.ker ((dW plus).domRestrict (F plus 0))
  have hfwd : ∀ w : K_tot,
      w.1 plus ∈ F plus 0 ∧ dW plus (w.1 plus) = 0 := by
    intro w
    have hd : dW plus (w.1 plus) = 0 := congrFun (LinearMap.mem_ker.mp w.2) plus
    exact ⟨hinF0 plus (w.1 plus) hd, hd⟩
  let invRaw : K_plus → (∀ χ : Fin m → Bool, W χ) := fun z χ =>
    if h : χ = plus then h ▸ z.1.1 else 0
  have hbwd : ∀ z : K_plus, invRaw z ∈ K_tot := by
    intro z
    rw [LinearMap.mem_ker]
    funext χ
    change dW χ (invRaw z χ) = 0
    dsimp only [invRaw]
    by_cases h : χ = plus
    · subst h
      have hz0 : dW plus z.1.1 = 0 := LinearMap.mem_ker.mp z.2
      simpa using hz0
    · simp [h]
  exact
    { toFun := fun w => ⟨⟨w.1 plus, (hfwd w).1⟩, LinearMap.mem_ker.mpr (hfwd w).2⟩
      invFun := fun z => ⟨invRaw z, hbwd z⟩
      left_inv := fun w => by
        apply Subtype.ext
        funext χ
        dsimp only [invRaw]
        by_cases h : χ = plus
        · subst h; simp
        · simp only [h, ↓reduceDIte]
          have hd : dW χ (w.1 χ) = 0 := congrFun (LinearMap.mem_ker.mp w.2) χ
          exact (hoff χ h (w.1 χ) (hinF0 χ (w.1 χ) hd) hd).symm
      right_inv := fun z => by
        apply Subtype.ext; apply Subtype.ext
        dsimp only [invRaw]
        simp
      map_add' := fun x y => by apply Subtype.ext; apply Subtype.ext; rfl
      map_smul' := fun r x => by apply Subtype.ext; apply Subtype.ext; rfl }

/-- **Sharpness Counterexample — Nonzero Off-Plus Vacuum Component Strictly Enlarges Horizontal
Kernel**:
for `m = 1` (`Fin 1 → Bool`), if `dW χ = 0` on both `W ![true] = R` and `W ![false] = R` (violating
the `k_O ∈ K^+` vanishing of off-plus length-`0` horizontal classes), then `(fun χ => if χ 0 then 0 else 1)`
is a nonzero horizontal class lying strictly outside the all-plus sector `χ = ![true]`. -/
theorem offPlus_vacuum_nonzero_extra_horizontal_class {R : Type*} [CommRing R] [Nontrivial R] :
    let dZeroSec : ∀ _ : Fin 1 → Bool, R →ₗ[R] R := fun _ => 0
    let wExtra : (Fin 1 → Bool) → R := fun χ => if χ 0 = true then 0 else 1
    wExtra ∈ LinearMap.ker (sectorDirectSumDifferential dZeroSec) ∧
      wExtra (allPlusSector 1) = 0 ∧
      wExtra ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [LinearMap.mem_ker]; funext _; rfl
  · simp [allPlusSector]
  · intro h0
    have hf : (1 : R) = 0 := by simpa using congrFun h0 (fun _ => false)
    exact one_ne_zero hf

/-- Left nilpotent shift `N ⊗ id` on `k² ⊗ k² ≅ (Fin 2 × Fin 2 → k)` where `N(e₀) = 0`, `N(e₁) = e₀`
(`(N ⊗ id)(f)(0, j) = f(1, j)`, `(N ⊗ id)(f)(1, j) = 0`). -/
def leftNilpotentTensorOp (k : Type*) [CommRing k] :
    (Fin 2 × Fin 2 → k) →ₗ[k] (Fin 2 × Fin 2 → k) where
  toFun f p := if p.1 = 0 then f (1, p.2) else 0
  map_add' x y := by funext p; by_cases h : p.1 = 0 <;> simp [h]
  map_smul' r x := by funext p; by_cases h : p.1 = 0 <;> simp [h]

/-- Right nilpotent shift `id ⊗ N` on `k² ⊗ k² ≅ (Fin 2 × Fin 2 → k)`
(`(id ⊗ N)(f)(i, 0) = f(i, 1)`, `(id ⊗ N)(f)(i, 1) = 0`). -/
def rightNilpotentTensorOp (k : Type*) [CommRing k] :
    (Fin 2 × Fin 2 → k) →ₗ[k] (Fin 2 × Fin 2 → k) where
  toFun f p := if p.2 = 0 then f (p.1, 1) else 0
  map_add' x y := by funext p; by_cases h : p.2 = 0 <;> simp [h]
  map_smul' r x := by funext p; by_cases h : p.2 = 0 <;> simp [h]

/-- **Multi-Recipient Joint Universal-Tangent First-Jet Differential vs. Summed Scalar Translation
Audit (`X-close.tex` §12.3 Proposition `sew:product`, lines 564–621)**:
1. **(Nilpotent Tensor-Sum Kernel Jump — Certifying `X-close.tex` line 566)**:
   on `k² ⊗ k²`, `N_L = leftNilpotentTensorOp k` and `N_R = rightNilpotentTensorOp k` are commuting
   square-zero derivations (`N_L² = 0`, `N_R² = 0`), and their **independent pair** `(N_L, N_R)` has
   kernel equal to the `1`-dimensional tensor product of kernels `k · e₀₀`
   (`N_L f = 0 ∧ N_R f = 0 ↔ f(1, 0) = 0 ∧ f(0, 1) = 0 ∧ f(1, 1) = 0`), whereas their **sum**
   `N_L + N_R` ALSO annihilates the nonzero antisymmetric off-diagonal tensor `e₀₁ - e₁₀`!
2. **(Smooth Product Chart `k[T₁, T₂]` — Certifying `X-close.tex` lines 579–621)**:
   over *any* characteristic-zero field `k`, on `MvPolynomial (Fin 2) k`:
   - the **summed scalar translation** `pderiv 0 + pderiv 1` annihilates `X 0 - X 1 ∉ range C`,
     whereas
   - the **universal tangent-tuple first-jet differential** `∀ i : Fin 2, pderiv i P = 0` forces
     `P ∈ range C` (`∃ c : k, C c = P`). -/
theorem joint_independent_pderiv_vs_summed_translation_audit :
    (∀ (k : Type*) [CommRing k] [Nontrivial k],
      let NL := leftNilpotentTensorOp k
      let NR := rightNilpotentTensorOp k
      let wAnti : Fin 2 × Fin 2 → k := fun p =>
        if p = (0, 1) then 1 else if p = (1, 0) then -1 else 0
      NL.comp NL = 0 ∧
        NR.comp NR = 0 ∧
        (NL + NR) wAnti = 0 ∧
        wAnti ≠ 0 ∧
        NL wAnti ≠ 0 ∧
        (∀ f : Fin 2 × Fin 2 → k,
          (NL f = 0 ∧ NR f = 0) ↔ (f (1, 0) = 0 ∧ f (0, 1) = 0 ∧ f (1, 1) = 0))) ∧
    (∀ (k : Type*) [Field k] [CharZero k],
      let P_diff : MvPolynomial (Fin 2) k := MvPolynomial.X 0 - MvPolynomial.X 1
      MvPolynomial.pderiv 0 P_diff + MvPolynomial.pderiv 1 P_diff = 0 ∧
        (¬ ∃ c : k, MvPolynomial.C c = P_diff) ∧
        (∀ P : MvPolynomial (Fin 2) k,
          (∀ i : Fin 2, MvPolynomial.pderiv i P = 0) ↔ ∃ c : k, MvPolynomial.C c = P)) := by
  constructor
  · intro k _ _ NL NR wAnti
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · apply LinearMap.ext; intro f; funext ⟨i, j⟩
      fin_cases i <;> fin_cases j <;> simp [NL, leftNilpotentTensorOp]
    · apply LinearMap.ext; intro f; funext ⟨i, j⟩
      fin_cases i <;> fin_cases j <;> simp [NR, rightNilpotentTensorOp]
    · funext ⟨i, j⟩
      fin_cases i <;> fin_cases j <;> simp [NL, NR, wAnti, leftNilpotentTensorOp, rightNilpotentTensorOp]
    · intro h0
      have h01 : (1 : k) = 0 := by simpa [wAnti] using congrFun h0 (0, 1)
      exact one_ne_zero h01
    · intro h0
      have h00 : (-1 : k) = 0 := by
        simpa [NL, wAnti, leftNilpotentTensorOp] using congrFun h0 (0, 0)
      exact one_ne_zero (neg_eq_zero.mp h00)
    · intro f
      constructor
      · rintro ⟨hL, hR⟩
        have h10 : f (1, 0) = 0 := by
          simpa [NL, leftNilpotentTensorOp] using congrFun hL (0, 0)
        have h11 : f (1, 1) = 0 := by
          simpa [NL, leftNilpotentTensorOp] using congrFun hL (0, 1)
        have h01 : f (0, 1) = 0 := by
          simpa [NR, rightNilpotentTensorOp] using congrFun hR (0, 0)
        exact ⟨h10, h01, h11⟩
      · rintro ⟨h10, h01, h11⟩
        constructor
        · funext ⟨i, j⟩
          fin_cases i <;> fin_cases j <;> simp [NL, leftNilpotentTensorOp, h10, h11]
        · funext ⟨i, j⟩
          fin_cases i <;> fin_cases j <;> simp [NR, rightNilpotentTensorOp, h01, h11]
  · intro k _ _ P_diff
    refine ⟨?_, ?_, mvPolynomial_joint_pderiv_eq_zero_iff_const⟩
    · dsimp only [P_diff]
      rw [map_sub, map_sub, MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_self]
      have h01 : MvPolynomial.pderiv (0 : Fin 2) (MvPolynomial.X 1 : MvPolynomial (Fin 2) k) = 0 := by
        rw [MvPolynomial.pderiv_X_of_ne (by decide)]
      have h10 : MvPolynomial.pderiv (1 : Fin 2) (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) = 0 := by
        rw [MvPolynomial.pderiv_X_of_ne (by decide)]
      rw [h01, h10]; ring
    · rintro ⟨c, hc⟩
      have hval := congrArg (MvPolynomial.eval ![1, 0]) hc
      have hval2 := congrArg (MvPolynomial.eval ![0, 0]) hc
      simp [P_diff] at hval hval2
      exact zero_ne_one (hval2.symm.trans hval)

/-! ### Subsection 2.4: DVR Good-Reduction Integral Sign-Profile Descent & Bad-Reduction Nilpotent Collapse (`X-close.tex` §13 Corollary `cor:modular-integral` & Theorem `X:profile`(4)) -/

/-- Ring homomorphism `QuadExt V h t →+* QuadExt k (φ h) (φ t)` induced by base change `φ : V →+* k`
(used both for fraction-field inclusion `V →+* K₀` and DVR residue reduction `V →+* V/(π) = k`). -/
def quadExtZeroMapRingHom {V k : Type*} [CommRing V] [CommRing k]
    (φ : V →+* k) (t : V) :
    QuadExt V 0 t →+* QuadExt k 0 (φ t) where
  toFun w := ⟨φ w.re, φ w.im⟩
  map_one' := by apply QuadExt.ext <;> simp
  map_mul' a b := by apply QuadExt.ext <;> simp [map_add, map_mul]
  map_zero' := by apply QuadExt.ext <;> simp
  map_add' a b := by apply QuadExt.ext <;> simp [map_add]

/-- **DVR Good-Reduction Integral Sign-Profile Representatives & Special-Fiber Linear Independence
(`X-close.tex` §13 Corollary `cor:modular-integral` & Theorem `X:profile`(4), lines 753–813)**:
let `V` be any valuation / ground ring with `(2 : V) * half = 1` and good-reduction external leg
units `x, X : Vˣ`, and let `res : V →+* k` be the residue homomorphism onto a nontrivial commutative
ring `k`. Then:
1. Over `V`, the integral cable profile `vV = ⟨0, ↑((x * X)⁻¹)⟩ ∈ QuadExt V 0 ((↑(x * X))²)` and
   integral sign projectors `ePlus = half • (1 + vV)`, `eMinus = half • (1 - vV)` satisfy `vV² = 1`,
   `ePlus + eMinus = 1`, `ePlus * ePlus = ePlus`, `eMinus * eMinus = eMinus`, `ePlus * eMinus = 0`;
2. Under base change `π_res = quadExtZeroMapRingHom res` to the special fiber
   `QuadExt k 0 (res ((↑(x * X))²))`, the reduced sign projectors `π_res ePlus` and `π_res eMinus`
   are **both nonzero, distinct, orthogonal idempotents, and `k`-linearly independent**
   (`∀ c₁ c₂ : k, c₁ • π_res ePlus + c₂ • π_res eMinus = 0 → c₁ = 0 ∧ c₂ = 0`). -/
theorem good_reduction_integral_sign_profiles_and_mod_pi_independence
    {V k : Type*} [CommRing V] [CommRing k] [Nontrivial k]
    {half : V} (h2 : (2 : V) * half = 1) (x X : Vˣ) (res : V →+* k) :
    let u := x * X
    let AV := QuadExt V 0 ((↑u : V) ^ 2)
    let vV : AV := seamNormalizedInvolution u
    let ePlus : AV := seamSectorIdempotent half u true
    let eMinus : AV := seamSectorIdempotent half u false
    let π_res := quadExtZeroMapRingHom res ((↑u : V) ^ 2)
    vV * vV = 1 ∧
      ePlus + eMinus = 1 ∧
      ePlus * ePlus = ePlus ∧
      eMinus * eMinus = eMinus ∧
      ePlus * eMinus = 0 ∧
      π_res ePlus ≠ 0 ∧
      π_res eMinus ≠ 0 ∧
      π_res ePlus ≠ π_res eMinus ∧
      (∀ c₁ c₂ : k, c₁ • π_res ePlus + c₂ • π_res eMinus = 0 → c₁ = 0 ∧ c₂ = 0) := by
  intro u AV vV ePlus eMinus π_res
  have hp := seamSectorIdempotent_properties h2 u
  have hv_sq : vV * vV = 1 := hp.1
  have hsum : ePlus + eMinus = 1 := hp.2.1
  have horth : ePlus * eMinus = 0 := hp.2.2.1
  have hid_p : ePlus * ePlus = ePlus := hp.2.2.2.1 true
  have hid_m : eMinus * eMinus = eMinus := hp.2.2.2.1 false
  have horth_m : eMinus * ePlus = 0 := by rw [mul_comm]; exact horth
  have hres_sum : π_res ePlus + π_res eMinus = 1 := by
    rw [← map_add π_res, hsum, map_one]
  have hres_p : π_res ePlus * π_res ePlus = π_res ePlus := by
    rw [← map_mul π_res, hid_p]
  have hres_m : π_res eMinus * π_res eMinus = π_res eMinus := by
    rw [← map_mul π_res, hid_m]
  have hres_orth : π_res ePlus * π_res eMinus = 0 := by
    rw [← map_mul π_res, horth, map_zero]
  have hres_orth_m : π_res eMinus * π_res ePlus = 0 := by
    rw [← map_mul π_res, horth_m, map_zero]
  have h2_res : (2 : k) * res half = 1 := by
    have h := congrArg res h2
    simpa [map_mul, map_ofNat, map_one] using h
  have hhalf_ne : res half ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h2_res
    exact zero_ne_one h2_res
  have huinv_ne : res (↑(u⁻¹) : V) ≠ 0 := by
    have hmul := congrArg res (Units.inv_mul u)
    rw [map_mul, map_one] at hmul
    intro h0
    rw [h0, zero_mul] at hmul
    exact zero_ne_one hmul
  have hp_re : (π_res ePlus).re = res half := by
    simp [π_res, quadExtZeroMapRingHom, ePlus, seamSectorIdempotent, seamNormalizedInvolution]
  have hm_re : (π_res eMinus).re = res half := by
    simp [π_res, quadExtZeroMapRingHom, eMinus, seamSectorIdempotent, seamNormalizedInvolution]
  have hp_im : (π_res ePlus).im = res half * res (↑(u⁻¹) : V) := by
    simp [π_res, quadExtZeroMapRingHom, ePlus, seamSectorIdempotent, seamNormalizedInvolution,
      boolSign, map_mul]
  have hm_im : (π_res eMinus).im = -(res half * res (↑(u⁻¹) : V)) := by
    simp [π_res, quadExtZeroMapRingHom, eMinus, seamSectorIdempotent, seamNormalizedInvolution,
      boolSign, map_mul]
  have hp_ne : π_res ePlus ≠ 0 := by
    intro h0
    have hr : (π_res ePlus).re = 0 := congrArg QuadExt.re h0
    rw [hp_re] at hr
    exact hhalf_ne hr
  have hm_ne : π_res eMinus ≠ 0 := by
    intro h0
    have hr : (π_res eMinus).re = 0 := congrArg QuadExt.re h0
    rw [hm_re] at hr
    exact hhalf_ne hr
  have hpm_ne : π_res ePlus ≠ π_res eMinus := by
    intro heq
    have hi := congrArg QuadExt.im heq
    rw [hp_im, hm_im] at hi
    have h2im : (2 : k) * (res half * res (↑(u⁻¹) : V)) = 0 := by
      linear_combination hi
    have him0 : res (↑(u⁻¹) : V) = 0 := by
      calc
        res (↑(u⁻¹) : V) = ((2 : k) * res half) * res (↑(u⁻¹) : V) := by rw [h2_res, one_mul]
        _ = (2 : k) * (res half * res (↑(u⁻¹) : V)) := by ring
        _ = 0 := h2im
    exact huinv_ne him0
  refine ⟨hv_sq, hsum, hid_p, hid_m, horth, hp_ne, hm_ne, hpm_ne, ?_⟩
  intro c₁ c₂ hlin
  have hmul_p : (c₁ • π_res ePlus + c₂ • π_res eMinus) * π_res ePlus = 0 := by
    rw [hlin, zero_mul]
  rw [add_mul, smul_mul_assoc, smul_mul_assoc, hres_p, hres_orth_m, smul_zero, add_zero] at hmul_p
  have hc₁ : c₁ = 0 := by
    have hr := congrArg QuadExt.re hmul_p
    simp only [QuadExt.smul_re, QuadExt.zero_re] at hr
    rw [hp_re] at hr
    calc
      c₁ = c₁ * ((2 : k) * res half) := by rw [h2_res, mul_one]
      _ = (2 : k) * (c₁ * res half) := by ring
      _ = 0 := by rw [hr, mul_zero]
  have hmul_m : (c₁ • π_res ePlus + c₂ • π_res eMinus) * π_res eMinus = 0 := by
    rw [hlin, zero_mul]
  rw [add_mul, smul_mul_assoc, smul_mul_assoc, hres_orth, hres_m, smul_zero, zero_add] at hmul_m
  have hc₂ : c₂ = 0 := by
    have hr := congrArg QuadExt.re hmul_m
    simp only [QuadExt.smul_re, QuadExt.zero_re] at hr
    rw [hm_re] at hr
    calc
      c₂ = c₂ * ((2 : k) * res half) := by rw [h2_res, mul_one]
      _ = (2 : k) * (c₂ * res half) := by ring
      _ = 0 := by rw [hr, mul_zero]
  exact ⟨hc₁, hc₂⟩

/-- **Sharpness Ruling — Bad-Reduction Leg Vanishing Mod `π` Collapses the Cable Sign Splitting**:
when an external leg factor `x ∈ V` vanishes under `res : V →+* k` (`res x = 0`, violating the
good-reduction nonvanishing test of `X-close.tex` Corollary `cor:modular-integral` lines 768–773),
`res ((x * X)²) = 0` so the reduced cable fiber `QuadExt k 0 (res ((x * X)²))` degenerates to the
non-reduced dual-number ring `QuadExt k 0 0 ≅ k[b]/(b²)` with nonzero nilpotent `b = QuadExt.gen`
(`b ≠ 0`, `b² = 0`); over any integral domain `k` with `(2 : k) ≠ 0`, **every** involution `w² = 1`
in `QuadExt k 0 0` is scalar (`w = 1 ∨ w = -1`), so no non-scalar cable sign profile survives. -/
theorem bad_reduction_leg_vanishing_mod_pi_nilpotent_collapse
    {V k : Type*} [CommRing V] [CommRing k] [IsDomain k]
    (h2 : (2 : k) ≠ 0) (res : V →+* k) {x : V} (hx0 : res x = 0) (X : V) :
    res ((x * X) ^ 2) = 0 ∧
      (QuadExt.gen : QuadExt k 0 0) ≠ 0 ∧
      (QuadExt.gen : QuadExt k 0 0) ^ 2 = 0 ∧
      (∀ w : QuadExt k 0 0, w * w = 1 ↔ w = 1 ∨ w = -1) := by
  have hres0 : res ((x * X) ^ 2) = 0 := by
    rw [map_pow, map_mul, hx0, zero_mul, zero_pow (by omega)]
  refine ⟨hres0, ?_, ?_, ?_⟩
  · intro h0
    have him : (QuadExt.gen : QuadExt k 0 0).im = 0 := congrArg QuadExt.im h0
    exact one_ne_zero him
  · rw [sq]
    apply QuadExt.ext <;> simp
  · intro w
    constructor
    · intro hw
      have hre : w.re * w.re = 1 := by
        have h := congrArg QuadExt.re hw
        simpa using h
      have him : (2 : k) * w.re * w.im = 0 := by
        have h := congrArg QuadExt.im hw
        change w.re * w.im + w.im * w.re + 0 * w.im * w.im = 0 at h
        linear_combination h
      have hre_ne : w.re ≠ 0 := by
        intro hr0
        rw [hr0, zero_mul] at hre
        exact zero_ne_one hre
      have him0 : w.im = 0 :=
        (mul_eq_zero.mp him).resolve_left (mul_ne_zero h2 hre_ne)
      have hre_pm : (w.re - 1) * (w.re + 1) = 0 := by
        linear_combination hre
      rcases mul_eq_zero.mp hre_pm with hm | hp
      · left
        apply QuadExt.ext
        · exact sub_eq_zero.mp hm
        · exact him0
      · right
        apply QuadExt.ext
        · exact eq_neg_of_add_eq_zero_left hp
        · simpa using him0
    · rintro (rfl | rfl)
      · exact one_mul 1
      · ring

end GlobalSewingAndProfileAudit

/-! ## Section 3: Seam Orientation Calibration vs. Paired Cable Sign Profiles, Faithful `𝔰𝔩₂[u]` Current-Extension Primitive Discharge, and `FreeGroup (Fin 2)` Gram Specialization Transfer -/

section ReviewAuditExtensions

/-! ### Subsection 3.1: Unpaired Seam Flip (`u = -1`) vs. Matched Cable-Bar Double-Seam Sign Profile Invariance (`u = +1` Across All `2^m` Profiles) -/

/-- Matched cable-bar sign lift across the `8` seams of `Y = ∂O`: flipping the internal cable
square-root sign `ε : Bool` of a recipient acts simultaneously on **both** exposed valence-`2`
cable seams `6` and `7` (`WidthZeroAndExactTriangle.seam_slot_degree_table`), multiplying `b 6` and
`b 7` by `boolSign ε` while leaving the `6` product pants seams `0..5` unchanged. -/
def cablePairSeamLift {A : Type*} [CommRing A] (b : Fin 8 → A) (ε : Bool) (i : Fin 8) : A :=
  if i = 6 ∨ i = 7 then (boolSign ε : A) * b i else b i

/-- **Sharpness of Empty-Filling Seam Orientation Calibration (`u = -1` Witness) vs. All-Plus
Preservation Across All `2^m` Matched Cable Sign Profiles (`X-positive.tex` §10.4 & `X-close.tex` §11.1)**:
1. (**Sharpness of `∏_i b_i = ∏_ℓ t_ℓ`**): over `ℚ`, setting `t ℓ = 1` (`ℓ : Fin 11`) and flipping
   a **single** unpaired seam `b₀ i := if i = 0 then -1 else 1` satisfies every quadratic seam-slot
   equation `∀ i : Fin 8, (b₀ i)² = ∏_{ℓ ∈ incidentSlots i} (t ℓ : ℚ)`, yet evaluates to
   **`seamSignInvolution b₀ t = -1 ≠ 1`**.
2. (**All `2^m` Matched Cable Sign Profiles Land in `allPlusSector m`**): over *any* commutative
   ring `A`, for any calibrated empty-filling orientation `(b, t)` satisfying
   `∀ i, (b i)² = ∏_{ℓ ∈ incidentSlots i} (t ℓ : A)` and `(∏ i, b i) = ∏ ℓ, (t ℓ : A)`, **both**
   cable sign lifts `cablePairSeamLift b true` and `cablePairSeamLift b false` satisfy every
   quadratic seam-slot equation, preserve the numerator product
   `∏ i, cablePairSeamLift b ε i = ∏ ℓ, (t ℓ : A)` (via `(boolSign ε)² = 1` across seams `{6, 7}`),
   and evaluate to **`seamSignInvolution (cablePairSeamLift b ε) t = 1`** across all `m` recipients
   and all `2^m` profiles `ε : Fin m → Bool`. -/
theorem seam_single_flip_vs_cable_pair_allPlus_invariance :
    (let t1 : Fin 11 → ℚˣ := fun _ => 1
     let bFlip0 : Fin 8 → ℚ := fun i => if i = 0 then -1 else 1
     (∀ i : Fin 8, bFlip0 i ^ 2 = ∏ ℓ ∈ incidentSlots i, (↑(t1 ℓ) : ℚ)) ∧
       seamSignInvolution bFlip0 t1 = -1 ∧
       seamSignInvolution bFlip0 t1 ≠ 1) ∧
    (∀ {A : Type*} [CommRing A] {m : ℕ}
      (b : Fin m → Fin 8 → A) (t : Fin m → Fin 11 → Aˣ),
      (∀ (r : Fin m) (i : Fin 8), (b r i) ^ 2 = ∏ ℓ ∈ incidentSlots i, (↑(t r ℓ) : A)) →
      (∀ r : Fin m, (∏ i : Fin 8, b r i) = (∏ ℓ : Fin 11, (↑(t r ℓ) : A))) →
      ∀ (ε : Fin m → Bool) (r : Fin m),
        (∀ i : Fin 8,
          (cablePairSeamLift (b r) (ε r) i) ^ 2 = ∏ ℓ ∈ incidentSlots i, (↑(t r ℓ) : A)) ∧
        (∏ i : Fin 8, cablePairSeamLift (b r) (ε r) i) = (∏ ℓ : Fin 11, (↑(t r ℓ) : A)) ∧
        seamSignInvolution (cablePairSeamLift (b r) (ε r)) (t r) = 1) := by
  constructor
  · dsimp only
    have hval : seamSignInvolution
        (fun i : Fin 8 => if i = 0 then (-1 : ℚ) else 1) (fun _ : Fin 11 => (1 : ℚˣ)) = -1 := by
      unfold seamSignInvolution
      simp
    refine ⟨?_, hval, ?_⟩
    · intro i
      by_cases hi : i = 0 <;> simp [hi]
    · rw [hval]
      intro h1
      have h20 : (2 : ℚ) = 0 := by linear_combination -h1
      exact two_ne_zero h20
  · intro A _ m b t hb_sq hcal ε r
    have hsq_lift : ∀ i : Fin 8,
        (cablePairSeamLift (b r) (ε r) i) ^ 2 = ∏ ℓ ∈ incidentSlots i, (↑(t r ℓ) : A) := by
      intro i
      dsimp only [cablePairSeamLift]
      by_cases h67 : i = 6 ∨ i = 7
      · simp only [h67, ↓reduceIte, mul_pow, boolSign_sq (ε r), one_mul, hb_sq r i]
      · simp only [h67, ↓reduceIte, hb_sq r i]
    have hprod_lift : (∏ i : Fin 8, cablePairSeamLift (b r) (ε r) i) =
        (∏ ℓ : Fin 11, (↑(t r ℓ) : A)) := by
      have hexpand : (∏ i : Fin 8, cablePairSeamLift (b r) (ε r) i) =
          ∏ i : Fin 8, b r i := by
        cases hε : ε r <;> simp [Fin.prod_univ_eight, cablePairSeamLift, boolSign]
      rw [hexpand, hcal r]
    refine ⟨hsq_lift, hprod_lift, ?_⟩
    exact (seam_volume_operator_sq_and_positive_eigenvalue
      (cablePairSeamLift (b r) (ε r)) (t r) hsq_lift).2 hprod_lift

/-! ### Subsection 3.2: Faithful Torsion-Free `𝔰𝔩₂[u]` Current-Extension Realization Discharging `dM`/`dC` Injectivity, `K` Injectivity, and `hdiv` End-to-End -/

/-- Adjoint action `[g, ·]` of `g : Sl2Gen` on `𝔰𝔩₂ ⊗ Polynomial ℤ ≅ (Sl2Gen → Polynomial ℤ)`
with standard `𝔰𝔩₂` brackets `[H, E] = 2E`, `[H, F] = -2F`, `[E, F] = H`. -/
def sl2PolyAdjoint (g : Sl2Gen) (φ : Sl2Gen → Polynomial ℤ) : Sl2Gen → Polynomial ℤ :=
  match g with
  | .H => fun h =>
      match h with
      | .E => 2 * φ .E
      | .F => -(2 * φ .F)
      | .H => 0
  | .E => fun h =>
      match h with
      | .E => -(2 * φ .H)
      | .F => 0
      | .H => φ .F
  | .F => fun h =>
      match h with
      | .E => 0
      | .F => 2 * φ .H
      | .H => -(φ .E)

/-- Concrete split `G₀`-module `V₀[X] ⊕ (𝔰𝔩₂ ⊗ ℤ[X])` modeling the `(p, n) = (1, 2)` pair-of-pants
current extension (`G₀`-trivial invariant summand `Polynomial ℤ` plus `G₀`-adjoint summand
`Sl2Gen → Polynomial ℤ`). -/
abbrev PantsCurrentModule : Type :=
  Polynomial ℤ × (Sl2Gen → Polynomial ℤ)

/-- Arc-translation operator `dM(p, φ) := (X * p, fun h => X * φ h)` on `PantsCurrentModule`. -/
def pantsCurrentTranslation : PantsCurrentModule →+ PantsCurrentModule where
  toFun v := (Polynomial.X * v.1, fun h => Polynomial.X * v.2 h)
  map_zero' := by ext <;> simp
  map_add' x y := by
    apply Prod.ext
    · exact mul_add Polynomial.X x.1 y.1
    · funext h; exact mul_add Polynomial.X (x.2 h) (y.2 h)

theorem iterated_derivative_zero_int (m : ℕ) :
    (Polynomial.derivative^[m]) (0 : Polynomial ℤ) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih, map_zero]

theorem iterated_derivative_add_int (m : ℕ) (a b : Polynomial ℤ) :
    (Polynomial.derivative^[m]) (a + b) =
      (Polynomial.derivative^[m]) a + (Polynomial.derivative^[m]) b := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, map_add,
      ← Function.iterate_succ_apply' Polynomial.derivative m a,
      ← Function.iterate_succ_apply' Polynomial.derivative m b]

theorem iterated_derivative_sub_int (m : ℕ) (a b : Polynomial ℤ) :
    (Polynomial.derivative^[m]) (a - b) =
      (Polynomial.derivative^[m]) a - (Polynomial.derivative^[m]) b := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, map_sub,
      ← Function.iterate_succ_apply' Polynomial.derivative m a,
      ← Function.iterate_succ_apply' Polynomial.derivative m b]

theorem iterated_derivative_neg_int (m : ℕ) (a : Polynomial ℤ) :
    (Polynomial.derivative^[m]) (-a) = -(Polynomial.derivative^[m]) a := by
  have h := iterated_derivative_sub_int m 0 a
  rw [zero_sub, iterated_derivative_zero_int, zero_sub] at h
  exact h

theorem iterated_derivative_intCast_mul (m : ℕ) (c : ℤ) (q : Polynomial ℤ) :
    (Polynomial.derivative^[m]) ((c : Polynomial ℤ) * q) =
      (c : Polynomial ℤ) * (Polynomial.derivative^[m]) q := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, Polynomial.derivative_mul]
    have hc0 : ((c : Polynomial ℤ)).derivative = 0 := Polynomial.derivative_intCast
    rw [hc0, zero_mul, zero_add, ← Function.iterate_succ_apply' Polynomial.derivative m q]

/-- Explicit `𝔰𝔩₂[u]` current operators `Y l g : PantsCurrentModule →+ PantsCurrentModule`:
- for `l = 0`, `G₀` acts trivially on `V₀[X]` and by `sl2PolyAdjoint g` on `𝔰𝔩₂ ⊗ ℤ[X]`;
- for `l = k + 1 ≥ 1`, `Y (k + 1) g (p, φ)` sends `p ∈ V₀[X]` to `(k + 1) · (D^k p) · e_g` and acts
  on `φ ∈ 𝔰𝔩₂ ⊗ ℤ[X]` by `D^(k + 1) ∘ sl2PolyAdjoint g`. -/
def pantsCurrentOp : ℕ → Sl2Gen → (PantsCurrentModule →+ PantsCurrentModule)
  | 0, g =>
    { toFun := fun v => (0, sl2PolyAdjoint g v.2)
      map_zero' := by
        apply Prod.ext; · rfl
        funext h; cases g <;> cases h <;> simp [sl2PolyAdjoint]
      map_add' := fun x y => by
        apply Prod.ext; · simp
        funext h; cases g <;> cases h <;> simp [sl2PolyAdjoint] <;> ring }
  | k + 1, g =>
    { toFun := fun v =>
        (0, fun h =>
          (if h = g then ((k + 1 : ℕ) : Polynomial ℤ) * ((Polynomial.derivative^[k]) v.1) else 0) +
            (Polynomial.derivative^[k + 1]) (sl2PolyAdjoint g v.2 h))
      map_zero' := by
        apply Prod.ext; · rfl
        funext h
        change (if h = g then ((k + 1 : ℕ) : Polynomial ℤ) *
            (Polynomial.derivative^[k]) (0 : Polynomial ℤ) else 0) +
          (Polynomial.derivative^[k + 1])
            (sl2PolyAdjoint g (0 : Sl2Gen → Polynomial ℤ) h) = 0
        have had0 : sl2PolyAdjoint g (0 : Sl2Gen → Polynomial ℤ) h = 0 := by
          cases g <;> cases h <;> simp [sl2PolyAdjoint]
        rw [had0, iterated_derivative_zero_int k, iterated_derivative_zero_int (k + 1),
          mul_zero, add_zero]
        by_cases hhg : h = g <;> simp [hhg]
      map_add' := fun x y => by
        have had_add : ∀ h : Sl2Gen,
            sl2PolyAdjoint g (x.2 + y.2) h = sl2PolyAdjoint g x.2 h + sl2PolyAdjoint g y.2 h := by
          intro h; cases g <;> cases h <;> simp [sl2PolyAdjoint] <;> ring
        apply Prod.ext; · simp
        funext h
        change (if h = g then ((k + 1 : ℕ) : Polynomial ℤ) *
            (Polynomial.derivative^[k]) (x.1 + y.1) else 0) +
          (Polynomial.derivative^[k + 1]) (sl2PolyAdjoint g (x.2 + y.2) h) =
          ((if h = g then ((k + 1 : ℕ) : Polynomial ℤ) *
              (Polynomial.derivative^[k]) x.1 else 0) +
            (Polynomial.derivative^[k + 1]) (sl2PolyAdjoint g x.2 h)) +
          ((if h = g then ((k + 1 : ℕ) : Polynomial ℤ) *
              (Polynomial.derivative^[k]) y.1 else 0) +
            (Polynomial.derivative^[k + 1]) (sl2PolyAdjoint g y.2 h))
        rw [iterated_derivative_add_int k x.1 y.1, had_add h,
          iterated_derivative_add_int (k + 1)]
        by_cases hhg : h = g
        · subst hhg; simp only [↓reduceIte]; ring
        · simp only [hhg, ↓reduceIte, zero_add] }

@[simp]
theorem pantsCurrentOp_fst (l : ℕ) (g : Sl2Gen) (v : PantsCurrentModule) :
    (pantsCurrentOp l g v).1 = 0 := by
  cases l <;> rfl

@[simp]
theorem pantsCurrentOp_zero_snd (g : Sl2Gen) (v : PantsCurrentModule) (h : Sl2Gen) :
    (pantsCurrentOp 0 g v).2 h = sl2PolyAdjoint g v.2 h := rfl

@[simp]
theorem pantsCurrentOp_succ_snd (k : ℕ) (g : Sl2Gen) (v : PantsCurrentModule) (h : Sl2Gen) :
    (pantsCurrentOp (k + 1) g v).2 h =
      (if h = g then ((k + 1 : ℕ) : Polynomial ℤ) * ((Polynomial.derivative^[k]) v.1) else 0) +
        (Polynomial.derivative^[k + 1]) (sl2PolyAdjoint g v.2 h) := rfl

theorem iterated_derivative_mul_X_comm (m : ℕ) (p : Polynomial ℤ) :
    (Polynomial.derivative^[m]) (Polynomial.X * p) =
      Polynomial.X * (Polynomial.derivative^[m]) p +
        ((m : ℕ) : Polynomial ℤ) * (Polynomial.derivative^[m - 1]) p := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, map_add, Polynomial.derivative_mul,
      Polynomial.derivative_X, one_mul, Polynomial.derivative_mul]
    have hcast : (((k : ℕ) : Polynomial ℤ)).derivative = 0 := Polynomial.derivative_natCast
    rw [hcast, zero_mul, zero_add, ← Function.iterate_succ_apply' Polynomial.derivative k p]
    cases k with
    | zero => simp; ring
    | succ r =>
      simp only [Nat.add_sub_cancel]
      rw [← Function.iterate_succ_apply' Polynomial.derivative r p]
      push_cast
      ring

theorem iterated_derivative_eq_zero_of_natDegree_lt :
    ∀ (d : ℕ) (p : Polynomial ℤ), p.natDegree ≤ d →
      ∀ m : ℕ, d < m → (Polynomial.derivative^[m]) p = 0 := by
  intro d
  induction d with
  | zero =>
    intro p hdeg m hm
    rw [Nat.le_zero] at hdeg
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg]
    cases m with
    | zero => omega
    | succ k =>
      rw [Function.iterate_succ_apply, Polynomial.derivative_C]
      exact iterated_derivative_zero_int k
  | succ d ih =>
    intro p hdeg m hm
    cases m with
    | zero => omega
    | succ k =>
      rw [Function.iterate_succ_apply]
      have hdeg' : p.derivative.natDegree ≤ d := by
        rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro n hn
        rw [Polynomial.coeff_derivative]
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
      exact ih p.derivative hdeg' k (by omega)

theorem pantsCurrentOp_lie_brackets :
    (∀ l : ℕ, 1 ≤ l → ∀ v : PantsCurrentModule,
      pantsCurrentOp 1 .H (pantsCurrentOp l .E v) -
        pantsCurrentOp l .E (pantsCurrentOp 1 .H v) =
        (2 : ℤ) • pantsCurrentOp (l + 1) .E v) ∧
    (∀ l : ℕ, 1 ≤ l → ∀ v : PantsCurrentModule,
      pantsCurrentOp 1 .H (pantsCurrentOp l .F v) -
        pantsCurrentOp l .F (pantsCurrentOp 1 .H v) =
        -((2 : ℤ) • pantsCurrentOp (l + 1) .F v)) ∧
    (∀ l : ℕ, 1 ≤ l → ∀ v : PantsCurrentModule,
      pantsCurrentOp 1 .E (pantsCurrentOp l .F v) -
        pantsCurrentOp l .F (pantsCurrentOp 1 .E v) =
        pantsCurrentOp (l + 1) .H v) := by
  have hsucc : ∀ (m : ℕ) (q : Polynomial ℤ),
      (Polynomial.derivative^[m + 1]) q = ((Polynomial.derivative^[m]) q).derivative :=
    fun m q => Function.iterate_succ_apply' Polynomial.derivative m q
  have hcomm_D : ∀ (m : ℕ) (q : Polynomial ℤ),
      (Polynomial.derivative^[m]) q.derivative =
        ((Polynomial.derivative^[m]) q).derivative := by
    intro m q
    exact (Function.iterate_succ_apply Polynomial.derivative m q).symm.trans (hsucc m q)
  have hiter2 : ∀ (m : ℕ) (q : Polynomial ℤ),
      (Polynomial.derivative^[m]) (2 * q) = 2 * (Polynomial.derivative^[m]) q :=
    fun m q => iterated_derivative_intCast_mul m 2 q
  have hderiv2 : ∀ q : Polynomial ℤ, (2 * q).derivative = 2 * q.derivative := by
    intro q
    simp [Polynomial.derivative_mul]
  refine ⟨?_, ?_, ?_⟩
  · intro l hl ⟨p, φ⟩
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0) with ⟨k, rfl⟩
    apply Prod.ext; · simp
    funext h
    change (pantsCurrentOp (0 + 1) .H (pantsCurrentOp (k + 1) .E (p, φ))).2 h -
        (pantsCurrentOp (k + 1) .E (pantsCurrentOp (0 + 1) .H (p, φ))).2 h =
      (2 : ℤ) • (pantsCurrentOp ((k + 1) + 1) .E (p, φ)).2 h
    cases h <;>
      simp [sl2PolyAdjoint, hsucc, Function.iterate_zero, hiter2, hcomm_D,
        hderiv2, zsmul_eq_mul]
    all_goals ring
  · intro l hl ⟨p, φ⟩
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0) with ⟨k, rfl⟩
    apply Prod.ext; · simp
    funext h
    change (pantsCurrentOp (0 + 1) .H (pantsCurrentOp (k + 1) .F (p, φ))).2 h -
        (pantsCurrentOp (k + 1) .F (pantsCurrentOp (0 + 1) .H (p, φ))).2 h =
      -((2 : ℤ) • (pantsCurrentOp ((k + 1) + 1) .F (p, φ)).2 h)
    cases h <;>
      simp [sl2PolyAdjoint, hsucc, Function.iterate_zero, hiter2, hcomm_D,
        hderiv2, zsmul_eq_mul]
    all_goals ring
  · intro l hl ⟨p, φ⟩
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0) with ⟨k, rfl⟩
    apply Prod.ext; · simp
    funext h
    change (pantsCurrentOp (0 + 1) .E (pantsCurrentOp (k + 1) .F (p, φ))).2 h -
        (pantsCurrentOp (k + 1) .F (pantsCurrentOp (0 + 1) .E (p, φ))).2 h =
      (pantsCurrentOp ((k + 1) + 1) .H (p, φ)).2 h
    cases h <;>
      simp [sl2PolyAdjoint, hsucc, Function.iterate_zero, hiter2, hcomm_D, hderiv2]
    all_goals ring

theorem pantsCurrentOp_translation_and_cutoff :
    (∀ g : Sl2Gen, ∀ v : PantsCurrentModule,
      pantsCurrentOp 0 g (pantsCurrentTranslation v) =
        pantsCurrentTranslation (pantsCurrentOp 0 g v)) ∧
    (∀ (l : ℕ) (g : Sl2Gen) (v : PantsCurrentModule),
      pantsCurrentOp (l + 1) g (pantsCurrentTranslation v) -
        pantsCurrentTranslation (pantsCurrentOp (l + 1) g v) =
        (l + 1) • pantsCurrentOp l g v) ∧
    (∀ v : PantsCurrentModule,
      ∃ L : ℕ, ∀ l : ℕ, L ≤ l → ∀ g : Sl2Gen, pantsCurrentOp l g v = 0) ∧
    (∀ v : PantsCurrentModule,
      (∀ l : ℕ, ∀ g : Sl2Gen, pantsCurrentOp l g v = 0) → v = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g ⟨p, φ⟩
    apply Prod.ext; · simp [pantsCurrentOp, pantsCurrentTranslation]
    funext h
    dsimp only [pantsCurrentOp, pantsCurrentTranslation]
    cases g <;> cases h <;> simp [sl2PolyAdjoint] <;> ring
  · intro l g ⟨p, φ⟩
    have had_X : ∀ h : Sl2Gen,
        sl2PolyAdjoint g (fun s => Polynomial.X * φ s) h =
          Polynomial.X * sl2PolyAdjoint g φ h := by
      intro h; cases g <;> cases h <;> simp [sl2PolyAdjoint] <;> ring
    cases l with
    | zero =>
      apply Prod.ext
      · simp [pantsCurrentOp, pantsCurrentTranslation]
      · funext h
        change ((if h = g then (1 : Polynomial ℤ) * (Polynomial.X * p) else 0) +
            Polynomial.derivative (sl2PolyAdjoint g (fun s => Polynomial.X * φ s) h)) -
          Polynomial.X * ((if h = g then (1 : Polynomial ℤ) * p else 0) +
            Polynomial.derivative (sl2PolyAdjoint g φ h)) =
          (1 : ℕ) • sl2PolyAdjoint g φ h
        rw [had_X h, Polynomial.derivative_mul, Polynomial.derivative_X, one_mul, one_smul]
        by_cases hhg : h = g
        · subst hhg; simp only [↓reduceIte]; ring
        · simp only [hhg, ↓reduceIte, zero_add]; ring
    | succ k =>
      apply Prod.ext
      · simp [pantsCurrentOp, pantsCurrentTranslation]
      · funext h
        change ((if h = g then ((k + 1 + 1 : ℕ) : Polynomial ℤ) *
              (Polynomial.derivative^[k + 1]) (Polynomial.X * p) else 0) +
            (Polynomial.derivative^[k + 2]) (sl2PolyAdjoint g (fun s => Polynomial.X * φ s) h)) -
          Polynomial.X * ((if h = g then ((k + 1 + 1 : ℕ) : Polynomial ℤ) *
              (Polynomial.derivative^[k + 1]) p else 0) +
            (Polynomial.derivative^[k + 2]) (sl2PolyAdjoint g φ h)) =
          (k + 1 + 1) • ((if h = g then ((k + 1 : ℕ) : Polynomial ℤ) *
              (Polynomial.derivative^[k]) p else 0) +
            (Polynomial.derivative^[k + 1]) (sl2PolyAdjoint g φ h))
        rw [had_X h, iterated_derivative_mul_X_comm (k + 1) p,
          iterated_derivative_mul_X_comm (k + 2) (sl2PolyAdjoint g φ h), nsmul_eq_mul]
        simp only [Nat.add_sub_cancel]
        by_cases hhg : h = g
        · subst hhg; simp only [↓reduceIte]; push_cast; ring
        · simp only [hhg, ↓reduceIte, zero_add]; push_cast; ring
  · rintro ⟨p, φ⟩
    let Dmax := p.natDegree + (φ .E).natDegree + (φ .F).natDegree + (φ .H).natDegree
    refine ⟨Dmax + 2, fun l hl g => ?_⟩
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0) with ⟨k, rfl⟩
    have hkp : p.natDegree < k := by omega
    have h2deg : ∀ q : Polynomial ℤ, (2 * q).natDegree ≤ q.natDegree := by
      intro q
      calc
        (2 * q).natDegree ≤ (2 : Polynomial ℤ).natDegree + q.natDegree :=
          Polynomial.natDegree_mul_le
        _ = q.natDegree := by rw [Polynomial.natDegree_ofNat, zero_add]
    have had_zero : ∀ h : Sl2Gen,
        (Polynomial.derivative^[k + 1]) (sl2PolyAdjoint g φ h) = 0 := by
      intro h
      have hdeg_le : (sl2PolyAdjoint g φ h).natDegree ≤ Dmax := by
        cases g <;> cases h <;> dsimp only [sl2PolyAdjoint] <;>
          try rw [Polynomial.natDegree_neg]
        all_goals
          first
          | (rw [Polynomial.natDegree_zero]; omega)
          | exact le_trans (h2deg _) (by omega)
          | omega
      exact iterated_derivative_eq_zero_of_natDegree_lt Dmax _ hdeg_le (k + 1) (by omega)
    apply Prod.ext; · simp
    funext h
    change (pantsCurrentOp (k + 1) g (p, φ)).2 h = 0
    rw [pantsCurrentOp_succ_snd,
      iterated_derivative_eq_zero_of_natDegree_lt p.natDegree p (le_refl _) k hkp,
      mul_zero, had_zero h, add_zero]
    by_cases hhg : h = g <;> simp [hhg]
  · rintro ⟨p, φ⟩ hall
    have hE0 : (2 : Polynomial ℤ) * φ .E = 0 :=
      congrFun (congrArg Prod.snd (hall 0 .H)) .E
    have hF0 : -((2 : Polynomial ℤ) * φ .F) = 0 :=
      congrFun (congrArg Prod.snd (hall 0 .H)) .F
    have hH0 : -((2 : Polynomial ℤ) * φ .H) = 0 :=
      congrFun (congrArg Prod.snd (hall 0 .E)) .E
    have h2_ne : (2 : Polynomial ℤ) ≠ 0 := by
      intro h20
      have hc : ((2 : Polynomial ℤ)).coeff 0 = 0 := by rw [h20, Polynomial.coeff_zero]
      exact absurd hc (by simp)
    have hpE : φ .E = 0 := (mul_eq_zero.mp hE0).resolve_left h2_ne
    have hpF : φ .F = 0 := (mul_eq_zero.mp (neg_eq_zero.mp hF0)).resolve_left h2_ne
    have hpH : φ .H = 0 := (mul_eq_zero.mp (neg_eq_zero.mp hH0)).resolve_left h2_ne
    have hφ0 : φ = 0 := by funext h; cases h <;> assumption
    have hp0 : p = 0 := by
      have h1 := congrFun (congrArg Prod.snd (hall 1 .H)) .H
      simpa [pantsCurrentOp, hφ0, sl2PolyAdjoint] using h1
    exact Prod.ext hp0 hφ0

/-- `G₀`-invariant subgroup `M^{G₀} = {(p, 0) | p ∈ Polynomial ℤ}` of `PantsCurrentModule`. -/
def pantsG0Invariants : AddSubgroup PantsCurrentModule where
  carrier := {v | v.2 = 0}
  zero_mem' := rfl
  add_mem' {x y} hx hy := by change x.2 + y.2 = 0; rw [hx, hy, add_zero]
  neg_mem' {x} hx := by change -x.2 = 0; rw [hx, neg_zero]

/-- **End-to-End Concrete `𝔰𝔩₂[u]` Current-Extension Realization Discharging `dM`/`dC` Injectivity,
`K` Injectivity, `hdiv`, and Graded Cokernel Leading-Derivative Injectivity With Zero Assumed
Hypotheses (`X-positive.tex` §10.5 Lemmas `lem:positive-current` & `lem:positive-pants`)**:
on `M = PantsCurrentModule`, `dM = pantsCurrentTranslation` is **derived injective** via
`current_translation_injective`, `K : pantsG0Invariants →+ (Sl2Gen → M)` is **derived injective**
via `order_one_current_map_injective_on_invariants`, the invariant-primitive condition
`∀ w, K w ∈ dC.range → w ∈ dI.range` (`hdiv`) is **derived** via
`invariant_primitive_from_split_extension`, the graded cokernel `(Sl2Gen → M) ⧸ K.range` is
nontrivial, and `leadingDerivGradedCokernel dI dC K K hcomm` is **unconditionally injective**. -/
theorem concrete_pants_current_extension_discharges_hdiv_and_cokernel_injective :
    let dM := pantsCurrentTranslation
    let Y := pantsCurrentOp
    let MG0 := pantsG0Invariants
    let dI : MG0 →+ MG0 :=
      { toFun := fun w => ⟨dM w.1, by
          change (fun h => Polynomial.X * w.1.2 h) = 0
          rw [w.2]; funext _; exact mul_zero _⟩
        map_zero' := Subtype.ext (map_zero dM)
        map_add' := fun x y => Subtype.ext (map_add dM x.1 y.1) }
    let dC : (Sl2Gen → PantsCurrentModule) →+ (Sl2Gen → PantsCurrentModule) :=
      { toFun := fun f g => dM (f g)
        map_zero' := by funext _; exact map_zero dM
        map_add' := fun x y => by funext g; exact map_add dM (x g) (y g) }
    let K : MG0 →+ (Sl2Gen → PantsCurrentModule) :=
      { toFun := fun w g => Y 1 g w.1
        map_zero' := by funext g; exact map_zero (Y 1 g)
        map_add' := fun x y => by funext g; exact map_add (Y 1 g) x.1 y.1 }
    ∃ hcomm : dC.comp K = K.comp dI,
      Function.Injective dM ∧
        Function.Injective K ∧
        (∀ w : MG0, K w ∈ dC.range → w ∈ dI.range) ∧
        Nontrivial ((Sl2Gen → PantsCurrentModule) ⧸ K.range) ∧
        Function.Injective (leadingDerivGradedCokernel dI dC K K hcomm) := by
  intro dM Y MG0 dI dC K
  have h2_ne : (2 : Polynomial ℤ) ≠ 0 := by
    intro h20
    have hc : ((2 : Polynomial ℤ)).coeff 0 = 0 := by rw [h20, Polynomial.coeff_zero]
    exact absurd hc (by simp)
  have h2tf_int : ∀ x : PantsCurrentModule, (2 : ℤ) • x = 0 → x = 0 := by
    rintro ⟨p, φ⟩ h2
    have hp : (2 : Polynomial ℤ) * p = 0 := by simpa [zsmul_eq_mul] using congrArg Prod.fst h2
    have hφ : ∀ g : Sl2Gen, (2 : Polynomial ℤ) * φ g = 0 := fun g => by
      simpa [zsmul_eq_mul] using congrFun (congrArg Prod.snd h2) g
    apply Prod.ext
    · exact (mul_eq_zero.mp hp).resolve_left h2_ne
    · funext g; exact (mul_eq_zero.mp (hφ g)).resolve_left h2_ne
  have hntf : ∀ (n : ℕ) (x : PantsCurrentModule), 1 ≤ n → n • x = 0 → x = 0 := by
    rintro n ⟨p, φ⟩ hn hnx
    have hn_ne : ((n : ℕ) : Polynomial ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hp : ((n : ℕ) : Polynomial ℤ) * p = 0 := by
      simpa [nsmul_eq_mul] using congrArg Prod.fst hnx
    have hφ : ∀ g : Sl2Gen, ((n : ℕ) : Polynomial ℤ) * φ g = 0 := fun g => by
      simpa [nsmul_eq_mul] using congrFun (congrArg Prod.snd hnx) g
    apply Prod.ext
    · exact (mul_eq_zero.mp hp).resolve_left hn_ne
    · funext g; exact (mul_eq_zero.mp (hφ g)).resolve_left hn_ne
  have hbr := pantsCurrentOp_lie_brackets
  have htc := pantsCurrentOp_translation_and_cutoff
  have hdM_inj : Function.Injective dM :=
    current_translation_injective dM Y htc.2.1 hntf htc.2.2.1 htc.2.2.2
  have hdC_inj : Function.Injective dC := by
    intro f₁ f₂ hf; funext g; exact hdM_inj (congrFun hf g)
  have hMG0_inv : ∀ w ∈ MG0, ∀ g : Sl2Gen, Y 0 g w = 0 := by
    intro w hw g
    have hw2 : w.2 = 0 := hw
    apply Prod.ext; · rfl
    funext h
    change sl2PolyAdjoint g w.2 h = 0
    rw [hw2]; cases g <;> cases h <;> simp [sl2PolyAdjoint]
  have hK_inj : Function.Injective K := by
    intro w₁ w₂ hKw
    exact (order_one_current_map_injective_on_invariants h2tf_int Y hbr.1 hbr.2.1 hbr.2.2
      htc.2.2.2).2 MG0 hMG0_inv (funext (fun g => congrFun hKw g))
  have hcomm : dC.comp K = K.comp dI := by
    apply AddMonoidHom.ext; intro w; funext g
    change dM (Y 1 g w.1) = Y 1 g (dM w.1)
    have hc := htc.2.1 0 g w.1
    rw [hMG0_inv w.1 w.2 g, smul_zero, sub_eq_zero] at hc
    exact hc.symm
  have hdiv : ∀ w : MG0, K w ∈ dC.range → w ∈ dI.range := by
    rintro w ⟨f, hf⟩
    have hw2 : w.1.2 = 0 := w.2
    let q₀ : Polynomial ℤ := (f .H).2 .H
    let w' : MG0 := ⟨(q₀, 0), rfl⟩
    have hwp : w.1.1 = Polynomial.X * q₀ := by
      have hH := congrFun (congrArg Prod.snd (congrFun hf .H)) .H
      simpa [dC, K, dM, Y, pantsCurrentTranslation, pantsCurrentOp, hw2, sl2PolyAdjoint, q₀]
        using hH.symm
    have hsplit : ∀ l : ℕ, ∀ g : Sl2Gen,
        Y (l + 1) g w.1 - dM (Y (l + 1) g w'.1) = (l + 1) • Y l g w'.1 := by
      intro l g
      have hw_eq : w.1 = dM w'.1 := by
        apply Prod.ext
        · exact hwp
        · rw [hw2]; funext _; simp [dM, pantsCurrentTranslation, w']
      rw [hw_eq]
      exact htc.2.1 l g w'.1
    have hprim := (invariant_primitive_from_split_extension dM Y htc.1 htc.2.1 htc.2.2.2
      (hMG0_inv w.1 w.2) (hMG0_inv w'.1 w'.2) hsplit).2
    exact ⟨w', Subtype.ext hprim.symm⟩
  have hNontriv : Nontrivial ((Sl2Gen → PantsCurrentModule) ⧸ K.range) := by
    let f_witness : Sl2Gen → PantsCurrentModule := fun _ => (1, 0)
    refine ⟨⟨QuotientAddGroup.mk f_witness, 0, ?_⟩⟩
    intro heq
    rw [QuotientAddGroup.eq_zero_iff] at heq
    rcases heq with ⟨w, hw⟩
    have h10 : (0 : Polynomial ℤ) = 1 := congrArg Prod.fst (congrFun hw .H)
    exact zero_ne_one h10
  exact ⟨hcomm, hdM_inj, hK_inj, hdiv, hNontriv,
    graded_cokernel_leading_derivative_injective dI dC K K hcomm hdC_inj hdiv⟩

/-! ### Subsection 3.3: `FreeGroup (Fin 2)` Representation Generation of `concreteNineSL2Words` & Basepoint Specialization Transfer of `9 × 9` Gram Belt Exclusion -/

/-- Invertible `2 × 2` matrix unit `(A, mat2Adj A)` associated to any `A : Matrix (Fin 2) (Fin 2) R`
with `A.det = 1`. -/
def detOneMatrixUnit {R : Type*} [CommRing R] {A : Matrix (Fin 2) (Fin 2) R} (hA : A.det = 1) :
    (Matrix (Fin 2) (Fin 2) R)ˣ where
  val := A
  inv := mat2Adj A
  val_inv := by rw [(mat2_mul_adj A).1, hA, one_smul]
  inv_val := by rw [(mat2_mul_adj A).2, hA, one_smul]

/-- Universal two-generator `SL₂(R)` group representation `FreeGroup (Fin 2) →* (Matrix (Fin 2) (Fin 2) R)ˣ`
sending `0 ↦ A` and `1 ↦ B`. -/
def sl2PairRep {R : Type*} [CommRing R] {A B : Matrix (Fin 2) (Fin 2) R}
    (hA : A.det = 1) (hB : B.det = 1) :
    FreeGroup (Fin 2) →* (Matrix (Fin 2) (Fin 2) R)ˣ :=
  FreeGroup.lift ![detOneMatrixUnit hA, detOneMatrixUnit hB]

/-- Nine explicit `FreeGroup (Fin 2)` words (`1, g₀, g₀⁻¹, g₁, g₀⁻¹ g₁ g₀⁻¹, g₀⁻¹ g₁, g₁ g₀⁻¹,
g₁ g₀, g₀⁻¹ g₁⁻¹`) of word length `≤ 3` generating `concreteNineSL2Words` on the elementary
`SL₂(ℤ)` shear pair `(!![1, 1; 0, 1], !![1, 0; 1, 1])`. -/
def concreteNineFreeWords (a : Fin 9) : FreeGroup (Fin 2) :=
  match a.1 with
  | 0 => 1
  | 1 => FreeGroup.of 0
  | 2 => (FreeGroup.of 0)⁻¹
  | 3 => FreeGroup.of 1
  | 4 => (FreeGroup.of 0)⁻¹ * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹
  | 5 => (FreeGroup.of 0)⁻¹ * FreeGroup.of 1
  | 6 => FreeGroup.of 1 * (FreeGroup.of 0)⁻¹
  | 7 => FreeGroup.of 1 * FreeGroup.of 0
  | _ => (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹

/-- Every word `w : FreeGroup (Fin 2)` evaluates under `sl2PairRep hA hB` to a determinant-`1`
matrix in `Matrix (Fin 2) (Fin 2) R`, and commutes with ring homomorphisms `ev : R →+* K₀`. -/
theorem sl2PairRep_det_and_map {R K₀ : Type*} [CommRing R] [CommRing K₀]
    {A B : Matrix (Fin 2) (Fin 2) R} (hA : A.det = 1) (hB : B.det = 1)
    {A₀ B₀ : Matrix (Fin 2) (Fin 2) K₀} (hA₀ : A₀.det = 1) (hB₀ : B₀.det = 1)
    (ev : R →+* K₀) (hevA : A.map ev = A₀) (hevB : B.map ev = B₀)
    (w : FreeGroup (Fin 2)) :
    (sl2PairRep hA hB w).val.det = 1 ∧
      ((sl2PairRep hA hB w).val).map ev = (sl2PairRep hA₀ hB₀ w).val := by
  have hdet_hom :
      (Units.map Matrix.detMonoidHom).comp (sl2PairRep hA hB) = 1 := by
    apply FreeGroup.lift.symm.injective
    funext i
    fin_cases i
    · apply Units.ext; simp [sl2PairRep, detOneMatrixUnit, hA]
    · apply Units.ext; simp [sl2PairRep, detOneMatrixUnit, hB]
  have hdet_w : (sl2PairRep hA hB w).val.det = 1 := by
    have hw := congrArg (fun f : FreeGroup (Fin 2) →* Rˣ => (f w).val) hdet_hom
    simpa using hw
  have hmap_hom :
      (Units.map (ev.mapMatrix : Matrix (Fin 2) (Fin 2) R →+* Matrix (Fin 2) (Fin 2) K₀).toMonoidHom).comp
        (sl2PairRep hA hB) =
      sl2PairRep hA₀ hB₀ := by
    apply FreeGroup.lift.symm.injective
    funext i
    fin_cases i
    · apply Units.ext; simp [sl2PairRep, detOneMatrixUnit, ← hevA, RingHom.mapMatrix_apply]
    · apply Units.ext; simp [sl2PairRep, detOneMatrixUnit, ← hevB, RingHom.mapMatrix_apply]
  have hmap_w : ((sl2PairRep hA hB w).val).map ev = (sl2PairRep hA₀ hB₀ w).val := by
    have hw := congrArg (fun f : FreeGroup (Fin 2) →* (Matrix (Fin 2) (Fin 2) K₀)ˣ => (f w).val)
      hmap_hom
    simpa [RingHom.mapMatrix_apply] using hw
  exact ⟨hdet_w, hmap_w⟩

/-- **Two-Generator `FreeGroup (Fin 2)` Generation of `concreteNineSL2Words` & Basepoint
Specialization Transfer of `9 × 9` Adjoint Gram Belt Exclusion**:
1. Evaluating `concreteNineFreeWords` under `sl2PairRep` on the elementary `SL₂(ℤ)` shear generators
   `E_+ = !![1, 1; 0, 1]` and `E_- = !![1, 0; 1, 1]` reproduces `concreteNineSL2Words` identically;
2. For *any* integral domain `R` with `(2 : R) ≠ 0`, any two `SL₂(R)` generator matrices `A, B`
   (`A.det = 1`, `B.det = 1`), and *any* basepoint specialization homomorphism `ev : R →+* K₀`
   into an integral domain `K₀` with `(2 : K₀) ≠ 0` and `(3 : K₀) ≠ 0` satisfying
   `A.map ev = !![1, 1; 0, 1]` and `B.map ev = !![1, 0; 1, 1]`, the nine representation words
   `G_R a := (sl2PairRep hA hB (concreteNineFreeWords a)).val` satisfy `(G_R a).det = 1`, have
   **nonzero `9 × 9` adjoint Gram determinant over `R`**, and **exclude** simultaneous capped-bank
   squared-trace invariance with `unipotentBeltMatrix R` and its inverse. -/
theorem sl2PairRep_concreteNineFreeWords_specialization_excludes_belt :
    (let E_plus : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 0, 1]
     let E_minus : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 1, 1]
     have hEp : E_plus.det = 1 := by decide
     have hEm : E_minus.det = 1 := by decide
     ∀ a : Fin 9,
       (sl2PairRep hEp hEm (concreteNineFreeWords a)).val = concreteNineSL2Words a) ∧
    (∀ {R K₀ : Type*} [CommRing R] [IsDomain R] [CommRing K₀] [IsDomain K₀],
      (2 : R) ≠ 0 → (2 : K₀) ≠ 0 → (3 : K₀) ≠ 0 →
      ∀ {A B : Matrix (Fin 2) (Fin 2) R} (hA : A.det = 1) (hB : B.det = 1)
        (ev : R →+* K₀),
        A.map ev = !![1, 1; 0, 1] →
        B.map ev = !![1, 0; 1, 1] →
        let GR : Fin 9 → Matrix (Fin 2) (Fin 2) R :=
          fun a => (sl2PairRep hA hB (concreteNineFreeWords a)).val
        (∀ a : Fin 9, (GR a).det = 1) ∧
          (Matrix.of (fun a b : Fin 9 => ((GR a * GR b).trace) ^ 2 - 1)).det ≠ 0 ∧
          ¬ (∀ a : Fin 9,
              ((GR a * unipotentBeltMatrix R).trace) ^ 2 = ((GR a).trace) ^ 2 ∧
                ((GR a * mat2Adj (unipotentBeltMatrix R)).trace) ^ 2 = ((GR a).trace) ^ 2)) := by
  have heval_int :
      ∀ a : Fin 9,
        (sl2PairRep (A := (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ))
          (B := (!![1, 0; 1, 1] : Matrix (Fin 2) (Fin 2) ℤ))
          (by decide) (by decide) (concreteNineFreeWords a)).val =
        concreteNineSL2Words a := by
    intro a
    fin_cases a <;>
      simp [concreteNineFreeWords, sl2PairRep, detOneMatrixUnit, mat2Adj, concreteNineSL2Words]
    decide
  refine ⟨heval_int, ?_⟩
  intro R K₀ _ _ _ _ h2R h2K h3K A B hA hB ev hevA hevB GR
  have hEpK : ((!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) K₀)).det = 1 := by
    simp [Matrix.det_fin_two]
  have hEmK : ((!![1, 0; 1, 1] : Matrix (Fin 2) (Fin 2) K₀)).det = 1 := by
    simp [Matrix.det_fin_two]
  have hEp_int : ((!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ)).map (Int.castRingHom K₀) =
      (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) K₀) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hEm_int : ((!![1, 0; 1, 1] : Matrix (Fin 2) (Fin 2) ℤ)).map (Int.castRingHom K₀) =
      (!![1, 0; 1, 1] : Matrix (Fin 2) (Fin 2) K₀) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hGR_det : ∀ a : Fin 9, (GR a).det = 1 := fun a =>
    (sl2PairRep_det_and_map hA hB hEpK hEmK ev hevA hevB (concreteNineFreeWords a)).1
  have hGR_map : ∀ a : Fin 9,
      (GR a).map ev = (concreteNineSL2Words a).map (Int.castRingHom K₀) := by
    intro a
    have h1 := (sl2PairRep_det_and_map hA hB hEpK hEmK ev hevA hevB (concreteNineFreeWords a)).2
    have h2 := (sl2PairRep_det_and_map (A := (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ))
      (B := (!![1, 0; 1, 1] : Matrix (Fin 2) (Fin 2) ℤ)) (by decide) (by decide)
      hEpK hEmK (Int.castRingHom K₀) hEp_int hEm_int (concreteNineFreeWords a)).2
    rw [h1, ← h2, heval_int a]
  let MR : Matrix (Fin 9) (Fin 9) R :=
    Matrix.of (fun a b : Fin 9 => ((GR a * GR b).trace) ^ 2 - 1)
  let MK : Matrix (Fin 9) (Fin 9) K₀ :=
    Matrix.of (fun a b : Fin 9 =>
      (((concreteNineSL2Words a).map (Int.castRingHom K₀) *
        (concreteNineSL2Words b).map (Int.castRingHom K₀)).trace) ^ 2 - 1)
  have hMR_map : ev.mapMatrix MR = MK := by
    ext a b
    change ev (((GR a * GR b).trace) ^ 2 - 1) = _
    have hmul_ab : (GR a * GR b).map ev = (GR a).map ev * (GR b).map ev := by
      ext i j; simp [Matrix.mul_apply, Fin.sum_univ_two]
    have htr : ev (GR a * GR b).trace = ((GR a).map ev * (GR b).map ev).trace := by
      simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, map_add, ← hmul_ab,
        Matrix.map_apply]
    rw [map_sub, map_one, map_pow, htr, hGR_map a, hGR_map b]
    rfl
  have hMK_det_ne : MK.det ≠ 0 :=
    (concreteNineSL2Words_gram_det_ne_zero_and_excludes_belt.2.2 h2K h3K).2.1
  have hMR_det_ne : MR.det ≠ 0 := by
    intro h0
    have hev_det : ev MR.det = MK.det := by rw [RingHom.map_det, hMR_map]
    rw [h0, map_zero] at hev_det
    exact hMK_det_ne hev_det.symm
  exact ⟨hGR_det, hMR_det_ne,
    nontrivial_unipotent_belt_excluded_by_gram_det_ne_zero h2R GR hGR_det hMR_det_ne⟩

end ReviewAuditExtensions

end TruthMines.SmoothPoincare4D
