/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TruthMines.SmoothPoincare4D.AnnularChargeAndPlanarCobordisms

/-!
# Multi-Crossing Deformed Khovanov / Bar-Natan Cube of Resolutions, Reidemeister Chain-Homotopy Invariance, and Cable-Gluing Tensor Calculus

Formalizes Pillar XI (Stage 11) of the `TruthMines.SmoothPoincare4D` verification and gap-audit
campaign, extending the elementary planar merge/split/cap operators of Pillar X to multi-crossing
deformed `(h, t)` Khovanov / Bar-Natan chain complexes over `QuadExt R h t`, proving universal
Koszul-signed hypercube `d² = 0`, explicit division-free chain-homotopy equivalences for
Reidemeister I (both right- and left-handed curls) and Reidemeister II (2-crossing bigon Gaussian
elimination), chain-level disjoint-union / cable-gluing tensor Künneth calculus, and the
`m`-color recipient cable algebra `R_c^{⊗ m}` / positive seam-volume eigenvalue `u_j² = 1`,
`u_j = +1` decomposition (`X-planar.tex` §5.2 & `X-positive.tex` §§10.3–10.4):

1. **Three-Circle Deformed `(h, t)` Saddle Calculus & All Four 2D Cube-Face Movie Moves**:
   * Constructs `PlanarThreeCircles R`, `planarMerge01`, `planarMerge12`, `planarMerge02`,
     `planarSplit0`, and `planarSplit1` over `QuadExt R h t`.
   * Proves `planar_frobenius_2d_cube_faces`: double-merge associativity
     (`m ∘ m₀₁ = m ∘ m₁₂ = m ∘ m₀₂`), double-split coassociativity (`Δ₀ ∘ Δ = Δ₁ ∘ Δ`), and
     Frobenius saddle-exchange compatibility (`m₁₂ ∘ Δ₀ = Δ ∘ m = m₀₁ ∘ Δ₁`) over every
     commutative ring `R` and deformation pair `(h, t) ∈ R × R`.
2. **Arbitrary `n`-Crossing Hypercube of Resolutions & Universal Koszul-Signed `d² = 0`**:
   * Proves `koszulEdgeSign_anticommute`: for any `v : Fin n → Bool` and `i < j` with
     `v i = false`, `v j = false`, flipping `i` then `j` and flipping `j` then `i` produce opposite
     Koszul signs (`ε(v, i) ε(v[i ↦ 1], j) + ε(v, j) ε(v[j ↦ 1], i) = 0`).
   * Constructs `cubeDifferential` on any heterogeneous family of vertex `R`-modules
     `V : (Fin n → Bool) → Type*` with commuting unsigned incoming 2D faces `inEdge` (zero
     dependent-type transport) and proves **`cubeDifferential_sq_zero` (`d² = 0`) unconditionally
     for every crossing number `n ∈ ℕ`**, together with concrete 2-crossing deformed `(h, t)` link
     and tangle cube instantiations (`hopfLinkCube_d_sq_zero`, `reidemeister2Cube_d_sq_zero`).
3. **Explicit Division-Free Reidemeister I & Reidemeister II Chain-Homotopy Equivalences**:
   * Defines graded `ChainComplex3` (`C⁻¹ →[dNeg] C⁰ →[dZero] C¹`, `dZero ∘ₗ dNeg = 0`) and
     `ChainHomotopyEquiv`, proving that every chain-homotopy equivalence induces an explicit
     `R`-linear degree-`0` cohomology isomorphism (`chainHomotopyEquiv_H0_nonempty_iso`).
   * Proves `reidemeister1_right_chainHomotopyEquiv` (`C⁰ = V ⊗ V →[m] C¹ = V`),
     `reidemeister1_left_chainHomotopyEquiv` (`C⁻¹ = V →[Δ] C⁰ = V ⊗ V`), and
     **`reidemeister2_chainHomotopyEquiv`** (`C⁻¹ = V →[(Δ, Δ)] C⁰ = (V⊗V) × (V⊗V) →[m - m] C¹ = V`
     chain-homotopy equivalent to the uncrossed 2-circle complex `0 → V ⊗ V → 0` via explicit bigon
     disk-cap/cup Gaussian elimination) over *every* commutative ring `R` and *every* `(h, t)`.
4. **Chain-Level Disjoint-Union / Cable-Gluing Tensor Complex & Recipient Cable Seam Profiles
   (`X-positive.tex` §§10.3–10.4)**:
   * Proves `tensorChain2_d_sq_zero` and Künneth cycle bilinear assembly on 2-term complexes,
     `cable_profile_involution_and_horizontal` (`v := (x X)⁻¹ b ∈ R[b]/(b² - x² X²)` satisfies
     `v² = 1` and `∂ v = 0` under every derivation `∂` when `2 ∈ Rˣ`, without any domain assumption),
     `multiColorCableProfileEquiv` (`((Fin m → Bool) → R)` idempotent evaluation on `m` cable sign
     profiles), and `seam_volume_operator_sq_and_positive_eigenvalue` (`u_j² = 1` and `u_j = 1`
     across any 2-incident seam-slot graph, instantiated on the `8`-seam / `11`-slot boundary).
-/

noncomputable section

namespace TruthMines.SmoothPoincare4D

/-! ## Section 1: Three-Circle Deformed `(h, t)` Saddle Operators & All 2D Frobenius Cube Faces -/

section ThreeCircleFrobeniusFaces

/-- Concrete rank-`8` `R`-module `(Fin 2 → Fin 2 → Fin 2 → R)` representing the three-circle state
space `(QuadExt R h t)^{⊗ 3}` in the basis `{X^i ⊗ X^j ⊗ X^k | i, j, k ∈ {0, 1}}`. -/
abbrev PlanarThreeCircles (R : Type*) :=
  Fin 2 → Fin 2 → Fin 2 → R

/-- Coordinate projection `QuadExt R h t →ₗ[R] R` reading `.re` at `0` (`1`-coefficient) and `.im`
at `1` (`X`-coefficient). -/
def quadCoordMap {R : Type*} [CommRing R] (h t : R) (i : Fin 2) :
    QuadExt R h t →ₗ[R] R where
  toFun x := if i.1 = 0 then x.re else x.im
  map_add' x y := by split_ifs <;> rfl
  map_smul' r x := by split_ifs <;> simp

/-- Three-circle saddle `m₀₁ = m ⊗ id : PlanarThreeCircles R →ₗ[R] PlanarTwoCircles R` merging
circles `0` and `1` and keeping circle `2` as the second output circle. -/
def planarMerge01 {R : Type*} [CommRing R] (h t : R) :
    PlanarThreeCircles R →ₗ[R] PlanarTwoCircles R where
  toFun W i k := quadCoordMap h t i (planarMergeMap h t (fun a b => W a b k))
  map_add' W₁ W₂ := by
    ext i k
    exact congrArg (quadCoordMap h t i)
      (map_add (planarMergeMap h t) (fun a b => W₁ a b k) (fun a b => W₂ a b k)) |>.trans
      (map_add (quadCoordMap h t i) _ _)
  map_smul' r W := by
    ext i k
    exact congrArg (quadCoordMap h t i)
      (map_smul (planarMergeMap h t) r (fun a b => W a b k)) |>.trans
      (map_smul (quadCoordMap h t i) r _)

/-- Three-circle saddle `m₁₂ = id ⊗ m : PlanarThreeCircles R →ₗ[R] PlanarTwoCircles R` keeping
circle `0` as the first output circle and merging circles `1` and `2`. -/
def planarMerge12 {R : Type*} [CommRing R] (h t : R) :
    PlanarThreeCircles R →ₗ[R] PlanarTwoCircles R where
  toFun W i k := quadCoordMap h t k (planarMergeMap h t (fun b c => W i b c))
  map_add' W₁ W₂ := by
    ext i k
    exact congrArg (quadCoordMap h t k)
      (map_add (planarMergeMap h t) (fun b c => W₁ i b c) (fun b c => W₂ i b c)) |>.trans
      (map_add (quadCoordMap h t k) _ _)
  map_smul' r W := by
    ext i k
    exact congrArg (quadCoordMap h t k)
      (map_smul (planarMergeMap h t) r (fun b c => W i b c)) |>.trans
      (map_smul (quadCoordMap h t k) r _)

/-- Three-circle saddle `m₀₂ : PlanarThreeCircles R →ₗ[R] PlanarTwoCircles R` merging circles `0`
and `2` into output circle `0` and keeping circle `1` as output circle `1`. -/
def planarMerge02 {R : Type*} [CommRing R] (h t : R) :
    PlanarThreeCircles R →ₗ[R] PlanarTwoCircles R where
  toFun W i j := quadCoordMap h t i (planarMergeMap h t (fun a c => W a j c))
  map_add' W₁ W₂ := by
    ext i j
    exact congrArg (quadCoordMap h t i)
      (map_add (planarMergeMap h t) (fun a c => W₁ a j c) (fun a c => W₂ a j c)) |>.trans
      (map_add (quadCoordMap h t i) _ _)
  map_smul' r W := by
    ext i j
    exact congrArg (quadCoordMap h t i)
      (map_smul (planarMergeMap h t) r (fun a c => W a j c)) |>.trans
      (map_smul (quadCoordMap h t i) r _)

/-- Two-to-three circle split `Δ₀ = Δ ⊗ id : PlanarTwoCircles R →ₗ[R] PlanarThreeCircles R`
splitting circle `0` into `(0, 1)` and keeping old circle `1` at output index `2`. -/
def planarSplit0 {R : Type*} [CommRing R] (h t : R) :
    PlanarTwoCircles R →ₗ[R] PlanarThreeCircles R where
  toFun T i j k := planarSplitMap h t ⟨T 0 k, T 1 k⟩ i j
  map_add' T₁ T₂ := by
    ext i j k
    have hadd : (⟨(T₁ + T₂) 0 k, (T₁ + T₂) 1 k⟩ : QuadExt R h t) =
        ⟨T₁ 0 k, T₁ 1 k⟩ + ⟨T₂ 0 k, T₂ 1 k⟩ := QuadExt.ext rfl rfl
    rw [hadd, map_add]
    rfl
  map_smul' r T := by
    ext i j k
    have hsm : (⟨(r • T) 0 k, (r • T) 1 k⟩ : QuadExt R h t) =
        r • (⟨T 0 k, T 1 k⟩ : QuadExt R h t) := QuadExt.ext (by simp) (by simp)
    rw [hsm, map_smul]
    rfl

/-- Two-to-three circle split `Δ₁ = id ⊗ Δ : PlanarTwoCircles R →ₗ[R] PlanarThreeCircles R`
keeping circle `0` at output index `0` and splitting circle `1` into `(1, 2)`. -/
def planarSplit1 {R : Type*} [CommRing R] (h t : R) :
    PlanarTwoCircles R →ₗ[R] PlanarThreeCircles R where
  toFun T i j k := planarSplitMap h t ⟨T i 0, T i 1⟩ j k
  map_add' T₁ T₂ := by
    ext i j k
    have hadd : (⟨(T₁ + T₂) i 0, (T₁ + T₂) i 1⟩ : QuadExt R h t) =
        ⟨T₁ i 0, T₁ i 1⟩ + ⟨T₂ i 0, T₂ i 1⟩ := QuadExt.ext rfl rfl
    rw [hadd, map_add]
    rfl
  map_smul' r T := by
    ext i j k
    have hsm : (⟨(r • T) i 0, (r • T) i 1⟩ : QuadExt R h t) =
        r • (⟨T i 0, T i 1⟩ : QuadExt R h t) := QuadExt.ext (by simp) (by simp)
    rw [hsm, map_smul]
    rfl

/-- **All Four Deformed `(h, t)` Bar-Natan 2D Cube-Face Commutativity Identities
(`X-planar.tex` §5.2 & Deformed Frobenius Movie Moves)**:
over *every* commutative ring `R` and parameters `h, t ∈ R`, every elementary 2-crossing planar
saddle square commutes strictly prior to Koszul signs:
1. **Double-merge associativity (`3 → 2 → 1`)**:
   `m ∘ m₀₁ = m ∘ m₁₂` and `m ∘ m₀₁ = m ∘ m₀₂`,
2. **Double-split coassociativity (`1 → 2 → 3`)**:
   `Δ₀ ∘ Δ = Δ₁ ∘ Δ`, and
3. **Frobenius saddle-exchange compatibility (`2 → 3 → 2` vs. `2 → 1 → 2`)**:
   `m₁₂ ∘ Δ₀ = Δ ∘ m` and `m₀₁ ∘ Δ₁ = Δ ∘ m`. -/
theorem planar_frobenius_2d_cube_faces {R : Type*} [CommRing R] (h t : R) :
    (planarMergeMap h t).comp (planarMerge01 h t) =
        (planarMergeMap h t).comp (planarMerge12 h t) ∧
      (planarMergeMap h t).comp (planarMerge01 h t) =
        (planarMergeMap h t).comp (planarMerge02 h t) ∧
      (planarSplit0 h t).comp (planarSplitMap h t) =
        (planarSplit1 h t).comp (planarSplitMap h t) ∧
      (planarMerge12 h t).comp (planarSplit0 h t) =
        (planarSplitMap h t).comp (planarMergeMap h t) ∧
      (planarMerge01 h t).comp (planarSplit1 h t) =
        (planarSplitMap h t).comp (planarMergeMap h t) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply LinearMap.ext; intro W
    apply QuadExt.ext
    · simp [planarMergeMap, planarMerge01, planarMerge12, quadCoordMap]; ring
    · simp [planarMergeMap, planarMerge01, planarMerge12, quadCoordMap]; ring
  · apply LinearMap.ext; intro W
    apply QuadExt.ext
    · simp [planarMergeMap, planarMerge01, planarMerge02, quadCoordMap]; ring
    · simp [planarMergeMap, planarMerge01, planarMerge02, quadCoordMap]; ring
  · apply LinearMap.ext; intro x; funext i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp only [LinearMap.comp_apply, planarSplit0, planarSplit1, planarSplitMap,
        LinearMap.coe_mk, AddHom.coe_mk, Fin.val_zero, Fin.val_one, ↓reduceIte,
        (by decide : (1 : ℕ) ≠ 0)]
  · apply LinearMap.ext; intro T; funext i k
    fin_cases i <;> fin_cases k <;>
      (simp only [LinearMap.comp_apply, planarMerge12, planarSplit0, planarSplitMap,
        planarMergeMap, quadCoordMap, LinearMap.coe_mk, AddHom.coe_mk,
        Fin.val_zero, Fin.val_one, ↓reduceIte, (by decide : (1 : ℕ) ≠ 0)]; try ring)
  · apply LinearMap.ext; intro T; funext i k
    fin_cases i <;> fin_cases k <;>
      (simp only [LinearMap.comp_apply, planarMerge01, planarSplit1, planarSplitMap,
        planarMergeMap, quadCoordMap, LinearMap.coe_mk, AddHom.coe_mk,
        Fin.val_zero, Fin.val_one, ↓reduceIte, (by decide : (1 : ℕ) ≠ 0)]; try ring)

end ThreeCircleFrobeniusFaces

/-! ## Section 2: Arbitrary `n`-Crossing Hypercube of Resolutions & Universal Koszul-Signed `d² = 0` -/

section HypercubeOfResolutions

/-- Smoothing state vertex of an `n`-crossing Khovanov / Bar-Natan cube of resolutions
(`false` = `0`-smoothing, `true` = `1`-smoothing). -/
abbrev CubeVertex (n : ℕ) :=
  Fin n → Bool

/-- Cohomological Hamming weight `|v| = #{k | v k = true}` of a cube vertex `v`. -/
def cubeWeight {n : ℕ} (v : CubeVertex n) : ℕ :=
  (Finset.univ.filter (fun k : Fin n => v k = true)).card

/-- Strict prefix set `{k < i | v k = true}` governing the Koszul sign of the `i`-th crossing edge
out of `v`. -/
def koszulPrefixSet {n : ℕ} (v : CubeVertex n) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun k : Fin n => k < i ∧ v k = true)

/-- Koszul edge sign `(-1)^{#{k < i | v k = true}} ∈ R` for flipping crossing `i` at vertex `v`. -/
def koszulEdgeSign {n : ℕ} (R : Type*) [CommRing R] (v : CubeVertex n) (i : Fin n) : R :=
  (-1 : R) ^ (koszulPrefixSet v i).card

/-- **Universal Koszul Edge-Sign Anticommutation Theorem**:
over *every* commutative ring `R` and crossing count `n ∈ ℕ`, for any vertex `v : CubeVertex n`
and crossings `i < j` with `v i = false` and `v j = false`, flipping `i` before `j` increases
`j`'s prefix count by `1` while flipping `j` before `i` leaves `i`'s prefix count unchanged, so
`ε(v, i) · ε(v[i ↦ true], j) + ε(v, j) · ε(v[j ↦ true], i) = 0`. -/
theorem koszulEdgeSign_anticommute {n : ℕ} (R : Type*) [CommRing R]
    (v : CubeVertex n) {i j : Fin n} (hij : i < j)
    (hvi : v i = false) :
    (koszulPrefixSet (Function.update v j true) i).card = (koszulPrefixSet v i).card ∧
      (koszulPrefixSet (Function.update v i true) j).card = (koszulPrefixSet v j).card + 1 ∧
      koszulEdgeSign R v i * koszulEdgeSign R (Function.update v i true) j +
        koszulEdgeSign R v j * koszulEdgeSign R (Function.update v j true) i = 0 := by
  have hset_i : koszulPrefixSet (Function.update v j true) i = koszulPrefixSet v i := by
    ext k
    simp only [koszulPrefixSet, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hki, hk⟩
      have hkj : k ≠ j := ne_of_lt (lt_trans hki hij)
      rw [Function.update_of_ne hkj] at hk
      exact ⟨hki, hk⟩
    · rintro ⟨hki, hk⟩
      have hkj : k ≠ j := ne_of_lt (lt_trans hki hij)
      rw [Function.update_of_ne hkj]
      exact ⟨hki, hk⟩
  have hset_j : koszulPrefixSet (Function.update v i true) j =
      insert i (koszulPrefixSet v j) := by
    ext k
    simp only [koszulPrefixSet, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hki : k = i
    · subst hki
      simp [hij]
    · rw [Function.update_of_ne hki]
      simp [hki]
  have hi_notMem : i ∉ koszulPrefixSet v j := by
    simp [koszulPrefixSet, hvi]
  have hcard_i : (koszulPrefixSet (Function.update v j true) i).card =
      (koszulPrefixSet v i).card := congrArg Finset.card hset_i
  have hcard_j : (koszulPrefixSet (Function.update v i true) j).card =
      (koszulPrefixSet v j).card + 1 := by
    rw [hset_j, Finset.card_insert_of_notMem hi_notMem]
  refine ⟨hcard_i, hcard_j, ?_⟩
  dsimp only [koszulEdgeSign]
  rw [hcard_i, hcard_j, pow_succ]
  ring

/-- **Division-Free Skew-Symmetric Double-Sum Vanishing over `Fin n × Fin n`**:
in *any* additive commutative monoid `M` (with no `2`-invertibility or subtraction required), if
`f : Fin n → Fin n → M` vanishes on the diagonal (`∀ i, f i i = 0`) and cancels across strict
upper/lower pairs (`∀ i j, i < j → f i j + f j i = 0`), then `∑ i, ∑ j, f i j = 0`. -/
theorem fin_double_sum_eq_zero_of_diag_and_lt_add_zero
    {M : Type*} [AddCommMonoid M] :
    ∀ {n : ℕ} (f : Fin n → Fin n → M),
      (∀ i : Fin n, f i i = 0) →
      (∀ i j : Fin n, i < j → f i j + f j i = 0) →
      (∑ i : Fin n, ∑ j : Fin n, f i j) = 0
  | 0, _, _, _ => by simp
  | n + 1, f, hdiag, hskew => by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.sum_univ_castSucc]
      rw [Finset.sum_add_distrib, hdiag (Fin.last n), add_zero]
      have hblock : (∑ i : Fin n, ∑ j : Fin n, f i.castSucc j.castSucc) = 0 :=
        fin_double_sum_eq_zero_of_diag_and_lt_add_zero
          (fun i j => f i.castSucc j.castSucc)
          (fun i => hdiag i.castSucc)
          (fun i j hij => hskew i.castSucc j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hij))
      rw [hblock, zero_add, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero (fun i _ => ?_)
      exact hskew i.castSucc (Fin.last n) (Fin.castSucc_lt_last i)

/-- Koszul-signed `n`-crossing total hypercube differential on the direct-sum/product state space
`∀ v : CubeVertex n, V v` built from heterogeneous vertex modules `V v` and incoming unsigned
saddle maps `inEdge w i : V (Function.update w i false) →ₗ[R] V w` (`w i = true`). -/
def cubeDifferential {R : Type*} [CommRing R] {n : ℕ}
    {V : CubeVertex n → Type*}
    [∀ v, AddCommGroup (V v)] [∀ v, Module R (V v)]
    (inEdge : ∀ (w : CubeVertex n) (i : Fin n), V (Function.update w i false) →ₗ[R] V w) :
    (∀ v : CubeVertex n, V v) →ₗ[R] (∀ v : CubeVertex n, V v) where
  toFun x w :=
    ∑ i : Fin n,
      if w i = true then
        koszulEdgeSign R (Function.update w i false) i •
          inEdge w i (x (Function.update w i false))
      else 0
  map_add' x y := by
    ext w
    dsimp only [Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    split_ifs
    · rw [map_add, smul_add]
    · exact (add_zero 0).symm
  map_smul' r x := by
    ext w
    dsimp only [Pi.smul_apply, RingHom.id_apply]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    split_ifs
    · rw [map_smul, smul_comm]
    · exact (smul_zero r).symm

/-- **Universal `n`-Crossing Hypercube `d² = 0` Theorem**:
for *every* commutative ring `R`, *every* crossing count `n ∈ ℕ`, and *every* heterogeneous family
`V : CubeVertex n → Type*` of `R`-modules equipped with unsigned incoming edge operators `inEdge`
whose 2D squares commute (`hcomm`), the Koszul-signed total hypercube differential satisfies
`(cubeDifferential inEdge) ∘ₗ (cubeDifferential inEdge) = 0`. -/
theorem cubeDifferential_sq_zero {R : Type*} [CommRing R] {n : ℕ}
    {V : CubeVertex n → Type*}
    [∀ v, AddCommGroup (V v)] [∀ v, Module R (V v)]
    (inEdge : ∀ (w : CubeVertex n) (i : Fin n), V (Function.update w i false) →ₗ[R] V w)
    (hcomm : ∀ (w : CubeVertex n) (i j : Fin n),
      i < j → w i = true → w j = true → ∀ (x : ∀ v : CubeVertex n, V v),
        inEdge w i (inEdge (Function.update w i false) j
          (x (Function.update (Function.update w i false) j false))) =
        inEdge w j (inEdge (Function.update w j false) i
          (x (Function.update (Function.update w j false) i false)))) :
    (cubeDifferential inEdge).comp (cubeDifferential inEdge) = 0 := by
  apply LinearMap.ext
  intro x
  funext w
  change cubeDifferential inEdge (cubeDifferential inEdge x) w = 0
  let term : Fin n → Fin n → V w := fun i j =>
    if w i = true then
      if (Function.update w i false) j = true then
        (koszulEdgeSign R (Function.update w i false) i *
          koszulEdgeSign R (Function.update (Function.update w i false) j false) j) •
          inEdge w i (inEdge (Function.update w i false) j
            (x (Function.update (Function.update w i false) j false)))
      else 0
    else 0
  have hexpand : cubeDifferential inEdge (cubeDifferential inEdge x) w =
      ∑ i : Fin n, ∑ j : Fin n, term i j := by
    dsimp only [cubeDifferential, LinearMap.coe_mk, AddHom.coe_mk]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases hwi : w i = true
    · simp only [term, hwi, ↓reduceIte, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      by_cases hwj : (Function.update w i false) j = true
      · simp only [hwj, ↓reduceIte, map_smul, smul_smul]
      · simp only [Bool.not_eq_true] at hwj
        simp only [hwj, Bool.false_eq_true, ↓reduceIte, map_zero, smul_zero]
    · simp only [Bool.not_eq_true] at hwi
      simp only [term, hwi, Bool.false_eq_true, ↓reduceIte]
      exact Finset.sum_const_zero.symm
  rw [hexpand]
  refine fin_double_sum_eq_zero_of_diag_and_lt_add_zero term (fun i => ?_) (fun i j hlt => ?_)
  · simp only [term, Function.update_self, Bool.false_eq_true, ↓reduceIte, ite_self]
  · have hij : i ≠ j := ne_of_lt hlt
    have hup_ij : (Function.update w i false) j = w j := Function.update_of_ne hij.symm false w
    have hup_ji : (Function.update w j false) i = w i := Function.update_of_ne hij false w
    by_cases hwi : w i = true
    · by_cases hwj : w j = true
      · dsimp only [term]
        simp only [hup_ij, hup_ji, hwi, hwj, ↓reduceIte]
        let u : CubeVertex n := Function.update (Function.update w i false) j false
        have hu_comm : Function.update (Function.update w j false) i false = u :=
          Function.update_comm hij.symm false false w
        have hui : u i = false := by
          dsimp only [u]
          rw [Function.update_of_ne hij, Function.update_self]
        have huj_upd : Function.update u j true = Function.update w i false := by
          funext k
          dsimp only [u]
          by_cases hkj : k = j
          · subst hkj
            rw [Function.update_self, Function.update_of_ne hij.symm, hwj]
          · rw [Function.update_of_ne hkj, Function.update_of_ne hkj]
        have hui_upd : Function.update u i true = Function.update w j false := by
          rw [← hu_comm]
          funext k
          by_cases hki : k = i
          · subst hki
            rw [Function.update_self, Function.update_of_ne hij, hwi]
          · rw [Function.update_of_ne hki, Function.update_of_ne hki]
        rw [hcomm w i j hlt hwi hwj x]
        change (koszulEdgeSign R (Function.update w i false) i * koszulEdgeSign R u j) •
            inEdge w j (inEdge (Function.update w j false) i
              (x (Function.update (Function.update w j false) i false))) +
          (koszulEdgeSign R (Function.update w j false) j *
            koszulEdgeSign R (Function.update (Function.update w j false) i false) i) •
            inEdge w j (inEdge (Function.update w j false) i
              (x (Function.update (Function.update w j false) i false))) = 0
        rw [← add_smul]
        have hsign0 :
            koszulEdgeSign R (Function.update w i false) i * koszulEdgeSign R u j +
              koszulEdgeSign R (Function.update w j false) j *
                koszulEdgeSign R (Function.update (Function.update w j false) i false) i = 0 := by
          rw [hu_comm, ← huj_upd, ← hui_upd]
          linear_combination (koszulEdgeSign_anticommute R u hlt hui).2.2
        rw [hsign0, zero_smul]
      · simp only [Bool.not_eq_true] at hwj
        simp only [term, hup_ij, hwi, hwj, Bool.false_eq_true, ↓reduceIte, zero_add]
    · simp only [Bool.not_eq_true] at hwi
      by_cases hwj : w j = true
      · simp only [term, hup_ji, hwi, hwj, Bool.false_eq_true, ↓reduceIte, zero_add]
      · simp only [Bool.not_eq_true] at hwj
        simp only [term, hwi, hwj, Bool.false_eq_true, ↓reduceIte, zero_add]

end HypercubeOfResolutions

/-! ## Section 3: Graded 3-Term Chain Complexes, Cohomology `H⁰`, and Explicit Reidemeister I & II Homotopy Equivalences -/

section ReidemeisterChainHomotopy

/-- Three-term `R`-linear cochain complex `CNeg →[dNeg] CZero →[dZero] CPos` concentrated in
cohomological degrees `{-1, 0, +1}` with `dZero ∘ₗ dNeg = 0`. -/
structure ChainComplex3 (R : Type*) [CommRing R] where
  CNeg : Type*
  CZero : Type*
  CPos : Type*
  [addNeg : AddCommGroup CNeg]
  [modNeg : Module R CNeg]
  [addZero : AddCommGroup CZero]
  [modZero : Module R CZero]
  [addPos : AddCommGroup CPos]
  [modPos : Module R CPos]
  dNeg : CNeg →ₗ[R] CZero
  dZero : CZero →ₗ[R] CPos
  d_sq : dZero.comp dNeg = 0

attribute [instance] ChainComplex3.addNeg ChainComplex3.modNeg
  ChainComplex3.addZero ChainComplex3.modZero
  ChainComplex3.addPos ChainComplex3.modPos

/-- Submodule of `0`-coboundaries `im(dNeg)` pulled back inside `0`-cocycles `ker(dZero)`. -/
def ChainComplex3.B0Submodule {R : Type*} [CommRing R] (C : ChainComplex3 R) :
    Submodule R (LinearMap.ker C.dZero) :=
  (LinearMap.range C.dNeg).comap (LinearMap.ker C.dZero).subtype

/-- Degree-`0` cohomology `R`-module `H⁰(C) = ker(dZero) ⧸ im(dNeg)` of a 3-term cochain complex. -/
abbrev ChainComplex3.H0 {R : Type*} [CommRing R] (C : ChainComplex3 R) :=
  (LinearMap.ker C.dZero) ⧸ C.B0Submodule

/-- Chain complex concentrated in degree `0` (`0 → M → 0`, representing an uncrossed planar state
module `M`). -/
abbrev concentratedComplex3 (R : Type*) [CommRing R] (M : Type*)
    [AddCommGroup M] [Module R M] : ChainComplex3 R where
  CNeg := Unit
  CZero := M
  CPos := Unit
  dNeg := 0
  dZero := 0
  d_sq := LinearMap.comp_zero 0

/-- Canonical `R`-linear isomorphism `H⁰(0 → M → 0) ≃ₗ[R] M`. -/
def concentratedH0Equiv {R : Type*} [CommRing R] (M : Type*)
    [AddCommGroup M] [Module R M] :
    (concentratedComplex3 R M).H0 ≃ₗ[R] M where
  toFun := Submodule.liftQ _ ((LinearMap.ker (0 : M →ₗ[R] Unit)).subtype) (by
    intro z hz
    change z.1 ∈ LinearMap.range (0 : Unit →ₗ[R] M) at hz
    rcases hz with ⟨_, hu⟩
    simpa using hu.symm)
  map_add' x y := map_add _ x y
  map_smul' r x := map_smul _ r x
  invFun m := Submodule.Quotient.mk ⟨m, rfl⟩
  left_inv q := by
    refine Quotient.inductionOn' q (fun z => ?_)
    rcases z with ⟨m, _⟩
    rfl
  right_inv m := rfl

/-- Explicit two-sided `R`-linear chain-homotopy equivalence between 3-term cochain complexes
`C` and `D` (`g ∘ f + d ∘ h_C + h_C ∘ d = id_C` and `f ∘ g + d ∘ h_D + h_D ∘ d = id_D`). -/
structure ChainHomotopyEquiv3 {R : Type*} [CommRing R] (C D : ChainComplex3 R) where
  fNeg : C.CNeg →ₗ[R] D.CNeg
  fZero : C.CZero →ₗ[R] D.CZero
  fPos : C.CPos →ₗ[R] D.CPos
  gNeg : D.CNeg →ₗ[R] C.CNeg
  gZero : D.CZero →ₗ[R] C.CZero
  gPos : D.CPos →ₗ[R] C.CPos
  f_comm_neg : D.dNeg.comp fNeg = fZero.comp C.dNeg
  f_comm_zero : D.dZero.comp fZero = fPos.comp C.dZero
  g_comm_neg : C.dNeg.comp gNeg = gZero.comp D.dNeg
  g_comm_zero : C.dZero.comp gZero = gPos.comp D.dZero
  hCZero : C.CZero →ₗ[R] C.CNeg
  hCPos : C.CPos →ₗ[R] C.CZero
  hDZero : D.CZero →ₗ[R] D.CNeg
  hDPos : D.CPos →ₗ[R] D.CZero
  gf_neg : gNeg.comp fNeg + hCZero.comp C.dNeg = LinearMap.id
  gf_zero : gZero.comp fZero + (C.dNeg.comp hCZero + hCPos.comp C.dZero) = LinearMap.id
  gf_pos : gPos.comp fPos + C.dZero.comp hCPos = LinearMap.id
  fg_neg : fNeg.comp gNeg + hDZero.comp D.dNeg = LinearMap.id
  fg_zero : fZero.comp gZero + (D.dNeg.comp hDZero + hDPos.comp D.dZero) = LinearMap.id
  fg_pos : fPos.comp gPos + D.dZero.comp hDPos = LinearMap.id

/-- **Induced `R`-Linear Degree-`0` Cohomology Isomorphism `H⁰(C) ≃ₗ[R] H⁰(D)`**:
every explicit chain-homotopy equivalence `ChainHomotopyEquiv3 C D` induces a canonical `R`-linear
isomorphism on degree-`0` cohomology `C.H0 ≃ₗ[R] D.H0`. -/
def ChainHomotopyEquiv3.H0LinearEquiv {R : Type*} [CommRing R] {C D : ChainComplex3 R}
    (E : ChainHomotopyEquiv3 C D) :
    C.H0 ≃ₗ[R] D.H0 := by
  let fKer : LinearMap.ker C.dZero →ₗ[R] LinearMap.ker D.dZero :=
    { toFun := fun z => ⟨E.fZero z.1, by
        rw [LinearMap.mem_ker]
        have h := LinearMap.ext_iff.mp E.f_comm_zero z.1
        dsimp only [LinearMap.comp_apply] at h
        rw [h, LinearMap.mem_ker.mp z.2, map_zero]⟩
      map_add' := fun z₁ z₂ => Subtype.ext (map_add E.fZero z₁.1 z₂.1)
      map_smul' := fun r z => Subtype.ext (map_smul E.fZero r z.1) }
  let gKer : LinearMap.ker D.dZero →ₗ[R] LinearMap.ker C.dZero :=
    { toFun := fun w => ⟨E.gZero w.1, by
        rw [LinearMap.mem_ker]
        have h := LinearMap.ext_iff.mp E.g_comm_zero w.1
        dsimp only [LinearMap.comp_apply] at h
        rw [h, LinearMap.mem_ker.mp w.2, map_zero]⟩
      map_add' := fun w₁ w₂ => Subtype.ext (map_add E.gZero w₁.1 w₂.1)
      map_smul' := fun r w => Subtype.ext (map_smul E.gZero r w.1) }
  have hfB : C.B0Submodule ≤ D.B0Submodule.comap fKer := by
    rintro z ⟨u, hu⟩
    change E.fZero z.1 ∈ LinearMap.range D.dNeg
    refine ⟨E.fNeg u, ?_⟩
    have h := LinearMap.ext_iff.mp E.f_comm_neg u
    dsimp only [LinearMap.comp_apply] at h
    rw [h, hu]
    rfl
  have hgB : D.B0Submodule ≤ C.B0Submodule.comap gKer := by
    rintro w ⟨v, hv⟩
    change E.gZero w.1 ∈ LinearMap.range C.dNeg
    refine ⟨E.gNeg v, ?_⟩
    have h := LinearMap.ext_iff.mp E.g_comm_neg v
    dsimp only [LinearMap.comp_apply] at h
    rw [h, hv]
    rfl
  let F := Submodule.mapQ C.B0Submodule D.B0Submodule fKer hfB
  let G := Submodule.mapQ D.B0Submodule C.B0Submodule gKer hgB
  refine LinearEquiv.ofLinearMap F G ?_ ?_
  · apply LinearMap.ext
    intro q
    refine Quotient.inductionOn' q (fun w => ?_)
    change Submodule.Quotient.mk (fKer (gKer w)) = Submodule.Quotient.mk w
    rw [Submodule.Quotient.eq]
    change E.fZero (E.gZero w.1) - w.1 ∈ LinearMap.range D.dNeg
    have h := LinearMap.ext_iff.mp E.fg_zero w.1
    dsimp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at h
    rw [LinearMap.mem_ker.mp w.2, map_zero, add_zero] at h
    refine ⟨-E.hDZero w.1, ?_⟩
    calc
      D.dNeg (-E.hDZero w.1) = -D.dNeg (E.hDZero w.1) := map_neg D.dNeg _
      _ = E.fZero (E.gZero w.1) - (E.fZero (E.gZero w.1) + D.dNeg (E.hDZero w.1)) := by abel
      _ = E.fZero (E.gZero w.1) - w.1 := by rw [h]
  · apply LinearMap.ext
    intro q
    refine Quotient.inductionOn' q (fun z => ?_)
    change Submodule.Quotient.mk (gKer (fKer z)) = Submodule.Quotient.mk z
    rw [Submodule.Quotient.eq]
    change E.gZero (E.fZero z.1) - z.1 ∈ LinearMap.range C.dNeg
    have h := LinearMap.ext_iff.mp E.gf_zero z.1
    dsimp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at h
    rw [LinearMap.mem_ker.mp z.2, map_zero, add_zero] at h
    refine ⟨-E.hCZero z.1, ?_⟩
    calc
      C.dNeg (-E.hCZero z.1) = -C.dNeg (E.hCZero z.1) := map_neg C.dNeg _
      _ = E.gZero (E.fZero z.1) - (E.gZero (E.fZero z.1) + C.dNeg (E.hCZero z.1)) := by abel
      _ = E.gZero (E.fZero z.1) - z.1 := by rw [h]

/-- Left disk-cup insertion `(1 ⊗ ·) : QuadExt R h t →ₗ[R] PlanarTwoCircles R`. -/
def planarCupLeftMap {R : Type*} [CommRing R] (h t : R) :
    QuadExt R h t →ₗ[R] PlanarTwoCircles R where
  toFun y i j := if i.1 = 0 then (if j.1 = 0 then y.re else y.im) else 0
  map_add' y₁ y₂ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_smul' r y := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp

/-- Right disk-cup insertion `(· ⊗ 1) : QuadExt R h t →ₗ[R] PlanarTwoCircles R`. -/
def planarCupRightMap {R : Type*} [CommRing R] (h t : R) :
    QuadExt R h t →ₗ[R] PlanarTwoCircles R where
  toFun y i j := if j.1 = 0 then (if i.1 = 0 then y.re else y.im) else 0
  map_add' y₁ y₂ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_smul' r y := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp

/-- Right-handed Reidemeister-I curl inclusion `y ↦ X ⊗ y - 1 ⊗ (X * y)` as an `R`-linear map
`QuadExt R h t →ₗ[R] PlanarTwoCircles R`. -/
def rightCurlInclMap {R : Type*} [CommRing R] (h t : R) :
    QuadExt R h t →ₗ[R] PlanarTwoCircles R :=
  (LinearMap.ker (planarMergeMap h t)).subtype.comp (curlCycleEquiv h t).toLinearMap

/-- Left-handed Reidemeister-I curl projection `PlanarTwoCircles R →ₗ[R] QuadExt R h t`
(`1 ⊗ y ↦ y`, `X ⊗ y ↦ (h - X) * y`). -/
def leftCurlProjMap {R : Type*} [CommRing R] (h t : R) :
    PlanarTwoCircles R →ₗ[R] QuadExt R h t where
  toFun T := ⟨T 0 0 + h * T 1 0 - t * T 1 1, T 0 1 - T 1 0⟩
  map_add' T₁ T₂ := by ext <;> simp <;> ring
  map_smul' r T := by ext <;> simp <;> ring

/-- 1-crossing right-handed Reidemeister-I curl cochain complex
`0 → PlanarTwoCircles R →[planarMergeMap h t] QuadExt R h t`. -/
abbrev rightCurlComplex3 (R : Type*) [CommRing R] (h t : R) : ChainComplex3 R where
  CNeg := Unit
  CZero := PlanarTwoCircles R
  CPos := QuadExt R h t
  dNeg := 0
  dZero := planarMergeMap h t
  d_sq := LinearMap.comp_zero _

/-- 1-crossing left-handed Reidemeister-I curl cochain complex
`QuadExt R h t →[planarSplitMap h t] PlanarTwoCircles R → 0`. -/
abbrev leftCurlComplex3 (R : Type*) [CommRing R] (h t : R) : ChainComplex3 R where
  CNeg := QuadExt R h t
  CZero := PlanarTwoCircles R
  CPos := Unit
  dNeg := planarSplitMap h t
  dZero := 0
  d_sq := LinearMap.zero_comp _

/-- **Explicit Division-Free Right-Handed Reidemeister-I Chain-Homotopy Equivalence**:
over *every* commutative ring `R` and deformation pair `(h, t) ∈ R × R`, `rightCurlComplex3 R h t`
admits an explicit strong deformation retraction onto `concentratedComplex3 R (QuadExt R h t)`. -/
def reidemeister1_right_chainHomotopyEquiv {R : Type*} [CommRing R] (h t : R) :
    ChainHomotopyEquiv3 (rightCurlComplex3 R h t)
      (concentratedComplex3 R (QuadExt R h t)) where
  fNeg := 0
  fZero := planarCapLeftMap h t
  fPos := 0
  gNeg := 0
  gZero := rightCurlInclMap h t
  gPos := 0
  f_comm_neg := by apply LinearMap.ext; intro _; simp
  f_comm_zero := by apply LinearMap.ext; intro _; rfl
  g_comm_neg := by apply LinearMap.ext; intro _; simp
  g_comm_zero := by
    apply LinearMap.ext; intro y
    change planarMergeMap h t ((curlCycleEquiv h t y).1) = 0
    exact LinearMap.mem_ker.mp (curlCycleEquiv h t y).2
  hCZero := 0
  hCPos := planarCupLeftMap h t
  hDZero := 0
  hDPos := 0
  gf_neg := by apply LinearMap.ext; intro x; cases x; rfl
  gf_zero := by
    apply LinearMap.ext; intro T; funext i j
    change ((quadTensorPure (h := h) (t := t) QuadExt.gen (planarCapLeftMap h t T) -
        quadTensorPure (h := h) (t := t) 1 (QuadExt.gen * planarCapLeftMap h t T)) +
      (0 + planarCupLeftMap h t (planarMergeMap h t T))) i j = T i j
    fin_cases i <;> fin_cases j <;>
      (simp [planarCapLeftMap, planarCupLeftMap, planarMergeMap, quadTensorPure]; try ring)
  gf_pos := by
    apply LinearMap.ext; intro z
    apply QuadExt.ext
    · simp [rightCurlComplex3, planarMergeMap, planarCupLeftMap]
    · simp [rightCurlComplex3, planarMergeMap, planarCupLeftMap]
  fg_neg := by apply LinearMap.ext; intro x; cases x; rfl
  fg_zero := by
    apply LinearMap.ext; intro y
    change planarCapLeftMap h t ((curlCycleEquiv h t y).1) + (0 + 0) = y
    rw [add_zero, add_zero]
    exact (curlCycleEquiv h t).left_inv y
  fg_pos := by apply LinearMap.ext; intro x; cases x; rfl

/-- **Explicit Division-Free Left-Handed Reidemeister-I Chain-Homotopy Equivalence**:
over *every* commutative ring `R` and deformation pair `(h, t) ∈ R × R`, `leftCurlComplex3 R h t`
admits an explicit strong deformation retraction onto `concentratedComplex3 R (QuadExt R h t)`. -/
def reidemeister1_left_chainHomotopyEquiv {R : Type*} [CommRing R] (h t : R) :
    ChainHomotopyEquiv3 (leftCurlComplex3 R h t)
      (concentratedComplex3 R (QuadExt R h t)) where
  fNeg := 0
  fZero := leftCurlProjMap h t
  fPos := 0
  gNeg := 0
  gZero := planarCupLeftMap h t
  gPos := 0
  f_comm_neg := by
    apply LinearMap.ext; intro x
    apply QuadExt.ext
    · simp [leftCurlComplex3, concentratedComplex3, leftCurlProjMap, planarSplitMap]
    · simp [leftCurlComplex3, concentratedComplex3, leftCurlProjMap, planarSplitMap]
  f_comm_zero := by apply LinearMap.ext; intro _; rfl
  g_comm_neg := by apply LinearMap.ext; intro _; simp
  g_comm_zero := by apply LinearMap.ext; intro _; rfl
  hCZero := planarCapLeftMap h t
  hCPos := 0
  hDZero := 0
  hDPos := 0
  gf_neg := by
    apply LinearMap.ext; intro x
    change 0 + planarCapLeftMap h t (planarSplitMap h t x) = x
    rw [zero_add]
    exact (planar_barNatan_frobenius_identities h t x 1).2.2.1
  gf_zero := by
    apply LinearMap.ext; intro T; funext i j
    fin_cases i <;> fin_cases j <;>
      simp [leftCurlComplex3, leftCurlProjMap, planarCupLeftMap, planarCapLeftMap,
        planarSplitMap]
  gf_pos := by apply LinearMap.ext; intro x; cases x; rfl
  fg_neg := by apply LinearMap.ext; intro x; cases x; rfl
  fg_zero := by
    apply LinearMap.ext; intro y
    apply QuadExt.ext
    · simp [concentratedComplex3, leftCurlProjMap, planarCupLeftMap]
    · simp [concentratedComplex3, leftCurlProjMap, planarCupLeftMap]
  fg_pos := by apply LinearMap.ext; intro x; cases x; rfl

/-- 2-crossing deformed `(h, t)` saddle-exchange Frobenius diamond complex
`PlanarTwoCircles R →[(Δ₀, m)] PlanarThreeCircles R × QuadExt R h t →[m₁₂ - Δ] PlanarTwoCircles R`
whose `d² = 0` identity holds by `planar_frobenius_2d_cube_faces`. -/
abbrev saddleExchangeComplex3 (R : Type*) [CommRing R] (h t : R) : ChainComplex3 R where
  CNeg := PlanarTwoCircles R
  CZero := PlanarThreeCircles R × QuadExt R h t
  CPos := PlanarTwoCircles R
  dNeg := (planarSplit0 h t).prod (planarMergeMap h t)
  dZero :=
    (planarMerge12 h t).comp (LinearMap.fst R (PlanarThreeCircles R) (QuadExt R h t)) -
      (planarSplitMap h t).comp (LinearMap.snd R (PlanarThreeCircles R) (QuadExt R h t))
  d_sq := by
    apply LinearMap.ext; intro T
    change planarMerge12 h t (planarSplit0 h t T) -
      planarSplitMap h t (planarMergeMap h t T) = 0
    have hfrob := LinearMap.ext_iff.mp (planar_frobenius_2d_cube_faces h t).2.2.2.1 T
    dsimp only [LinearMap.comp_apply] at hfrob
    rw [hfrob, sub_self]

/-- 2-crossing deformed `(h, t)` Hopf-link cube complex
`PlanarTwoCircles R →[(m, m)] QuadExt R h t × QuadExt R h t →[Δ - Δ] PlanarTwoCircles R`. -/
abbrev hopfLinkComplex3 (R : Type*) [CommRing R] (h t : R) : ChainComplex3 R where
  CNeg := PlanarTwoCircles R
  CZero := QuadExt R h t × QuadExt R h t
  CPos := PlanarTwoCircles R
  dNeg := (planarMergeMap h t).prod (planarMergeMap h t)
  dZero :=
    (planarSplitMap h t).comp (LinearMap.fst R (QuadExt R h t) (QuadExt R h t)) -
      (planarSplitMap h t).comp (LinearMap.snd R (QuadExt R h t) (QuadExt R h t))
  d_sq := by
    apply LinearMap.ext; intro T
    change planarSplitMap h t (planarMergeMap h t T) -
      planarSplitMap h t (planarMergeMap h t T) = 0
    exact sub_self _

/-- 2-crossing deformed `(h, t)` Reidemeister-II planar tangle cube complex
`QuadExt R h t →[(Δ, Δ)] PlanarTwoCircles R × PlanarTwoCircles R →[m - m] QuadExt R h t`,
where the first degree-`0` factor `(0, 1)` is the uncrossed two-circle resolution and the second
degree-`0` factor `(1, 0)` carries the outer circle tensored with the central Reidemeister-II
bigon circle. -/
abbrev reidemeister2Complex3 (R : Type*) [CommRing R] (h t : R) : ChainComplex3 R where
  CNeg := QuadExt R h t
  CZero := PlanarTwoCircles R × PlanarTwoCircles R
  CPos := QuadExt R h t
  dNeg := (planarSplitMap h t).prod (planarSplitMap h t)
  dZero :=
    (planarMergeMap h t).comp (LinearMap.fst R (PlanarTwoCircles R) (PlanarTwoCircles R)) -
      (planarMergeMap h t).comp (LinearMap.snd R (PlanarTwoCircles R) (PlanarTwoCircles R))
  d_sq := by
    apply LinearMap.ext; intro x
    change planarMergeMap h t (planarSplitMap h t x) -
      planarMergeMap h t (planarSplitMap h t x) = 0
    exact sub_self _

/-- **Explicit Division-Free 2-Crossing Reidemeister-II Chain-Homotopy Equivalence**:
over *every* commutative ring `R` and deformation pair `(h, t) ∈ R × R`, Bar-Natan bigon Gaussian
elimination via `τ = planarCapRightMap h t` (`id ⊗ ε`) and `σ = planarCupRightMap h t` (`· ⊗ 1`)
defines an explicit two-sided chain-homotopy equivalence between `reidemeister2Complex3 R h t` and
the uncrossed two-circle complex `concentratedComplex3 R (PlanarTwoCircles R)`. -/
def reidemeister2_chainHomotopyEquiv {R : Type*} [CommRing R] (h t : R) :
    ChainHomotopyEquiv3 (reidemeister2Complex3 R h t)
      (concentratedComplex3 R (PlanarTwoCircles R)) where
  fNeg := 0
  fZero :=
    LinearMap.fst R (PlanarTwoCircles R) (PlanarTwoCircles R) -
      ((planarSplitMap h t).comp (planarCapRightMap h t)).comp
        (LinearMap.snd R (PlanarTwoCircles R) (PlanarTwoCircles R))
  fPos := 0
  gNeg := 0
  gZero := (LinearMap.id).prod ((planarCupRightMap h t).comp (planarMergeMap h t))
  gPos := 0
  f_comm_neg := by
    apply LinearMap.ext; intro x
    change 0 = planarSplitMap h t x -
      planarSplitMap h t (planarCapRightMap h t (planarSplitMap h t x))
    rw [(planar_barNatan_frobenius_identities h t x 1).2.2.2.1, sub_self]
  f_comm_zero := by apply LinearMap.ext; intro _; rfl
  g_comm_neg := by apply LinearMap.ext; intro _; simp
  g_comm_zero := by
    apply LinearMap.ext; intro u
    apply QuadExt.ext
    · simp [reidemeister2Complex3, concentratedComplex3, planarMergeMap, planarCupRightMap]
    · simp [reidemeister2Complex3, concentratedComplex3, planarMergeMap, planarCupRightMap]
  hCZero :=
    (planarCapRightMap h t).comp (LinearMap.snd R (PlanarTwoCircles R) (PlanarTwoCircles R))
  hCPos := (0 : QuadExt R h t →ₗ[R] PlanarTwoCircles R).prod (-(planarCupRightMap h t))
  hDZero := 0
  hDPos := 0
  gf_neg := by
    apply LinearMap.ext; intro x
    change 0 + planarCapRightMap h t (planarSplitMap h t x) = x
    rw [zero_add]
    exact (planar_barNatan_frobenius_identities h t x 1).2.2.2.1
  gf_zero := by
    apply LinearMap.ext; intro p
    rcases p with ⟨u, w⟩
    apply Prod.ext
    · funext i j
      change (u - planarSplitMap h t (planarCapRightMap h t w) +
          (planarSplitMap h t (planarCapRightMap h t w) + 0)) i j = u i j
      rw [add_zero, sub_add_cancel]
    · funext i j
      dsimp only [reidemeister2Complex3, LinearMap.add_apply, LinearMap.sub_apply,
        LinearMap.comp_apply, LinearMap.prod_apply, LinearMap.fst_apply, LinearMap.snd_apply,
        LinearMap.neg_apply, LinearMap.id_apply]
      fin_cases i <;> fin_cases j
      · simp [planarCupRightMap, planarCapRightMap, planarMergeMap, planarSplitMap]; ring
      · simp [planarCupRightMap, planarCapRightMap, planarMergeMap, planarSplitMap]
      · simp [planarCupRightMap, planarCapRightMap, planarMergeMap, planarSplitMap]; ring
      · simp [planarCupRightMap, planarCapRightMap, planarMergeMap, planarSplitMap]
  gf_pos := by
    apply LinearMap.ext; intro z
    apply QuadExt.ext
    · simp [reidemeister2Complex3, planarMergeMap, planarCupRightMap]
    · simp [reidemeister2Complex3, planarMergeMap, planarCupRightMap]
  fg_neg := by apply LinearMap.ext; intro x; cases x; rfl
  fg_zero := by
    apply LinearMap.ext; intro u
    have hcap_cup : ∀ z : QuadExt R h t,
        planarCapRightMap h t (planarCupRightMap h t z) = 0 := by
      intro z
      apply QuadExt.ext <;> rfl
    change (u - planarSplitMap h t
      (planarCapRightMap h t (planarCupRightMap h t (planarMergeMap h t u)))) + (0 + 0) = u
    rw [hcap_cup, map_zero, sub_zero, add_zero, add_zero]
  fg_pos := by apply LinearMap.ext; intro x; cases x; rfl

/-- Induced `R`-linear degree-`0` cohomology isomorphism
`H⁰(reidemeister2Complex3 R h t) ≃ₗ[R] PlanarTwoCircles R`. -/
def reidemeister2_H0LinearEquiv {R : Type*} [CommRing R] (h t : R) :
    (reidemeister2Complex3 R h t).H0 ≃ₗ[R] PlanarTwoCircles R :=
  (reidemeister2_chainHomotopyEquiv h t).H0LinearEquiv.trans
    (concentratedH0Equiv (PlanarTwoCircles R))

end ReidemeisterChainHomotopy

/-! ## Section 4: Cable-Gluing Tensor Complex, Künneth Glued Curl Cycles, and Recipient Cable Seam Profiles (`X-positive.tex` §§10.3–10.4) -/

section CableGluingAndSeamProfiles

/-- General 2-factor tensor / gluing 3-term cochain complex
`T₀₀ →[(dL₀, dR₀)] T₁₀ × T₀₁ →[dR₁ - dL₁] T₁₁` assembled from a commuting square
`dR₁ ∘ₗ dL₀ = dL₁ ∘ₗ dR₀`. -/
abbrev commutingSquareTensorComplex3 {R : Type*} [CommRing R]
    {T₀₀ T₁₀ T₀₁ T₁₁ : Type*}
    [AddCommGroup T₀₀] [Module R T₀₀]
    [AddCommGroup T₁₀] [Module R T₁₀]
    [AddCommGroup T₀₁] [Module R T₀₁]
    [AddCommGroup T₁₁] [Module R T₁₁]
    (dL₀ : T₀₀ →ₗ[R] T₁₀) (dR₀ : T₀₀ →ₗ[R] T₀₁)
    (dR₁ : T₁₀ →ₗ[R] T₁₁) (dL₁ : T₀₁ →ₗ[R] T₁₁)
    (hcomm : dR₁.comp dL₀ = dL₁.comp dR₀) : ChainComplex3 R where
  CNeg := T₀₀
  CZero := T₁₀ × T₀₁
  CPos := T₁₁
  dNeg := dL₀.prod dR₀
  dZero := dR₁.comp (LinearMap.fst R T₁₀ T₀₁) - dL₁.comp (LinearMap.snd R T₁₀ T₀₁)
  d_sq := by
    apply LinearMap.ext; intro x
    change dR₁ (dL₀ x) - dL₁ (dR₀ x) = 0
    have hc := LinearMap.ext_iff.mp hcomm x
    dsimp only [LinearMap.comp_apply] at hc
    rw [hc, sub_self]

/-- **Bilinear Künneth Cocycle Injection on Tensor Complexes**:
if a bilinear assembly map `μ₀₀ : A₀ →ₗ[R] B₀ →ₗ[R] T₀₀` intertwines `dA : A₀ →ₗ[R] A₁` and
`dB : B₀ →ₗ[R] B₁` with `dL₀ : T₀₀ →ₗ[R] T₁₀` and `dR₀ : T₀₀ →ₗ[R] T₀₁`, then every pair of
cocycles `a ∈ ker dA`, `b ∈ ker dB` produces a joint cocycle `μ₀₀ a b ∈ ker (dL₀.prod dR₀)`. -/
theorem kunneth_bilinear_cocycle_mem_ker {R : Type*} [CommRing R]
    {A₀ A₁ B₀ B₁ T₀₀ T₁₀ T₀₁ : Type*}
    [AddCommGroup A₀] [Module R A₀] [AddCommGroup A₁] [Module R A₁]
    [AddCommGroup B₀] [Module R B₀] [AddCommGroup B₁] [Module R B₁]
    [AddCommGroup T₀₀] [Module R T₀₀] [AddCommGroup T₁₀] [Module R T₁₀]
    [AddCommGroup T₀₁] [Module R T₀₁]
    (dA : A₀ →ₗ[R] A₁) (dB : B₀ →ₗ[R] B₁)
    (dL₀ : T₀₀ →ₗ[R] T₁₀) (dR₀ : T₀₀ →ₗ[R] T₀₁)
    (μ₀₀ : A₀ →ₗ[R] B₀ →ₗ[R] T₀₀)
    (μ₁₀ : A₁ →ₗ[R] B₀ →ₗ[R] T₁₀)
    (μ₀₁ : A₀ →ₗ[R] B₁ →ₗ[R] T₀₁)
    (hL : ∀ (a : A₀) (b : B₀), dL₀ (μ₀₀ a b) = μ₁₀ (dA a) b)
    (hR : ∀ (a : A₀) (b : B₀), dR₀ (μ₀₀ a b) = μ₀₁ a (dB b))
    {a : A₀} {b : B₀} (ha : a ∈ LinearMap.ker dA) (hb : b ∈ LinearMap.ker dB) :
    μ₀₀ a b ∈ LinearMap.ker (dL₀.prod dR₀) := by
  rw [LinearMap.mem_ker]
  apply Prod.ext
  · change dL₀ (μ₀₀ a b) = 0
    rw [hL, LinearMap.mem_ker.mp ha, map_zero, LinearMap.zero_apply]
  · change dR₀ (μ₀₀ a b) = 0
    rw [hR, LinearMap.mem_ker.mp hb, map_zero]

/-- Concrete 2-crossing deformed `(h, t)` complex obtained by **gluing two 1-crossing right-handed
curls along a shared middle circle** (`3` circles at `(0, 0)` → `2 ⊕ 2` circles at `(1, 0) ⊕ (0, 1)`
→ `1` circle at `(1, 1)`), with `d² = 0` certified by double-merge associativity
`(planar_frobenius_2d_cube_faces h t).1`. -/
abbrev gluedTwoCurlsComplex3 (R : Type*) [CommRing R] (h t : R) : ChainComplex3 R :=
  commutingSquareTensorComplex3
    (planarMerge01 h t) (planarMerge12 h t)
    (planarMergeMap h t) (planarMergeMap h t)
    (planar_frobenius_2d_cube_faces h t).1

/-- Pure 3-circle tensor `x ⊗ y ⊗ z ∈ PlanarThreeCircles R`. -/
def quadTensorPure3 {R : Type*} [CommRing R] {h t : R}
    (x y z : QuadExt R h t) : PlanarThreeCircles R :=
  fun i j k =>
    (if i.1 = 0 then x.re else x.im) *
      (if j.1 = 0 then y.re else y.im) *
      (if k.1 = 0 then z.re else z.im)

/-- Underlying 3-circle state vector `X ⊗ y ⊗ X - 1 ⊗ (X * y) ⊗ X - X ⊗ (X * y) ⊗ 1 +
1 ⊗ (X² * y) ⊗ 1` of the glued two-curl Künneth cocycle. -/
def gluedTwoCurlsCycleVec {R : Type*} [CommRing R] (h t : R)
    (y : QuadExt R h t) : PlanarThreeCircles R :=
  quadTensorPure3 (h := h) (t := t) QuadExt.gen y QuadExt.gen -
    quadTensorPure3 (h := h) (t := t) 1 (QuadExt.gen * y) QuadExt.gen -
    quadTensorPure3 (h := h) (t := t) QuadExt.gen (QuadExt.gen * y) 1 +
    quadTensorPure3 (h := h) (t := t) 1 (QuadExt.gen * (QuadExt.gen * y)) 1

private theorem gluedTwoCurlsCycleVec_mem_ker {R : Type*} [CommRing R] (h t : R)
    (y : QuadExt R h t) :
    gluedTwoCurlsCycleVec h t y ∈ LinearMap.ker (gluedTwoCurlsComplex3 R h t).dNeg := by
  rw [LinearMap.mem_ker]
  apply Prod.ext
  · funext i k
    fin_cases i <;> fin_cases k <;>
      (simp [gluedTwoCurlsComplex3, commutingSquareTensorComplex3, gluedTwoCurlsCycleVec,
        planarMerge01, planarMergeMap, quadCoordMap, quadTensorPure3]; try ring)
  · funext i k
    fin_cases i <;> fin_cases k <;>
      (simp [gluedTwoCurlsComplex3, commutingSquareTensorComplex3, gluedTwoCurlsCycleVec,
        planarMerge12, planarMergeMap, quadCoordMap, quadTensorPure3]; try ring)

/-- **Exact Künneth Cocycle Isomorphism on Two Glued Deformed `(h, t)` Curls**:
over *every* commutative ring `R` and deformation pair `(h, t) ∈ R × R`, the glued two-curl
cocycle map `y ↦ X ⊗ y ⊗ X - 1 ⊗ (X * y) ⊗ X - X ⊗ (X * y) ⊗ 1 + 1 ⊗ (X² * y) ⊗ 1` defines an
exact `R`-linear isomorphism `QuadExt R h t ≃ₗ[R] LinearMap.ker (gluedTwoCurlsComplex3 R h t).dNeg`
with inverse `W ↦ ⟨W 1 0 1, W 1 1 1⟩` (`ε₀ ⊗ id₁ ⊗ ε₂`). -/
def gluedTwoCurlsCycleEquiv {R : Type*} [CommRing R] (h t : R) :
    QuadExt R h t ≃ₗ[R] LinearMap.ker (gluedTwoCurlsComplex3 R h t).dNeg where
  toFun y := ⟨gluedTwoCurlsCycleVec h t y, gluedTwoCurlsCycleVec_mem_ker h t y⟩
  map_add' y₁ y₂ := by
    apply Subtype.ext
    funext i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      (simp [gluedTwoCurlsCycleVec, quadTensorPure3]; try ring)
  map_smul' r y := by
    apply Subtype.ext
    funext i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      (simp [gluedTwoCurlsCycleVec, quadTensorPure3]; try ring)
  invFun W := ⟨W.1 1 0 1, W.1 1 1 1⟩
  left_inv y := by
    apply QuadExt.ext <;> simp [gluedTwoCurlsCycleVec, quadTensorPure3]
  right_inv W := by
    rcases W with ⟨Wval, hker⟩
    have h0 := LinearMap.mem_ker.mp hker
    have h01 : planarMerge01 h t Wval = 0 := congrArg Prod.fst h0
    have h12 : planarMerge12 h t Wval = 0 := congrArg Prod.snd h0
    have hm01_00 : Wval 0 0 0 + t * Wval 1 1 0 = 0 := by
      simpa [planarMerge01, planarMergeMap, quadCoordMap] using congrFun (congrFun h01 0) 0
    have hm01_01 : Wval 0 0 1 + t * Wval 1 1 1 = 0 := by
      simpa [planarMerge01, planarMergeMap, quadCoordMap] using congrFun (congrFun h01 0) 1
    have hm01_10 : Wval 0 1 0 + Wval 1 0 0 + h * Wval 1 1 0 = 0 := by
      simpa [planarMerge01, planarMergeMap, quadCoordMap] using congrFun (congrFun h01 1) 0
    have hm01_11 : Wval 0 1 1 + Wval 1 0 1 + h * Wval 1 1 1 = 0 := by
      simpa [planarMerge01, planarMergeMap, quadCoordMap] using congrFun (congrFun h01 1) 1
    have hm12_10 : Wval 1 0 0 + t * Wval 1 1 1 = 0 := by
      simpa [planarMerge12, planarMergeMap, quadCoordMap] using congrFun (congrFun h12 1) 0
    have hm12_11 : Wval 1 0 1 + Wval 1 1 0 + h * Wval 1 1 1 = 0 := by
      simpa [planarMerge12, planarMergeMap, quadCoordMap] using congrFun (congrFun h12 1) 1
    apply Subtype.ext
    funext i j k
    fin_cases i <;> fin_cases j <;> fin_cases k
    · simp [gluedTwoCurlsCycleVec, quadTensorPure3]; linear_combination -hm01_00 + t * hm12_11
    · simp [gluedTwoCurlsCycleVec, quadTensorPure3]; linear_combination -hm01_01
    · simp [gluedTwoCurlsCycleVec, quadTensorPure3]
      linear_combination -hm01_10 + hm12_10 + h * hm12_11
    · simp [gluedTwoCurlsCycleVec, quadTensorPure3]; linear_combination -hm01_11
    · simp [gluedTwoCurlsCycleVec, quadTensorPure3]; linear_combination -hm12_10
    · simp [gluedTwoCurlsCycleVec, quadTensorPure3]
    · simp [gluedTwoCurlsCycleVec, quadTensorPure3]; linear_combination -hm12_11
    · simp [gluedTwoCurlsCycleVec, quadTensorPure3]

/-- Single-color recipient cable seam bidegree-`(0, 0)` algebra `R_c = R[b] / (b² - t_L t_R)`
(`X-positive.tex` §10.3 Lemma `lem:positive-cable`: `b² = t_L t_R`). -/
abbrev CableSeamAlgebra (R : Type*) [CommRing R] (tL tR : R) :=
  QuadExt R 0 (tL * tR)

/-- Matched single-color cable profile `v = b / (x X) ∈ R[b] / (b² - x² X²)`
(`X-positive.tex` §10.4 line 520). -/
def cableProfile {R : Type*} [CommRing R] (x X : Rˣ) :
    CableSeamAlgebra R ((↑x : R) ^ 2) ((↑X : R) ^ 2) :=
  ⟨0, (↑(x⁻¹) : R) * ↑(X⁻¹)⟩

/-- **Cable Profile Involution, Orthogonal Sign Idempotents, and Reducible-Fiber Horizontality
(`X-positive.tex` §10.4 Theorem `thm:positive-profiles`, lines 520 & 635–642)**:
over *every* commutative ring `R` (with **no** integral-domain hypothesis on `R` or on the
reducible matched fiber `R[b] / (b² - x² X²)`), for any `x, X : Rˣ`:
1. `v := cableProfile x X` satisfies **`v * v = 1`** (`v² = 1`),
2. Whenever `(2 : R) * half = 1`, `ePlus := half • (1 + v)` and `eMinus := half • (1 - v)` satisfy
   `ePlus + eMinus = 1`, `ePlus * ePlus = ePlus`, `eMinus * eMinus = eMinus`, `ePlus * eMinus = 0`,
   `v * ePlus = ePlus`, and `v * eMinus = -eMinus`, and
3. Under *any* additive Leibniz derivation `D` on `CableSeamAlgebra R (x²) (X²)`
   (`∀ a b, D (a * b) = D a * b + a * D b`), differentiating `v² = 1` forces **`D v = 0`**
   (because `v` is invertible with `v⁻¹ = v`, even though `(v - 1)(v + 1) = 0` has zero divisors). -/
theorem cable_profile_involution_and_horizontal {R : Type*} [CommRing R]
    (x X : Rˣ) :
    let A := CableSeamAlgebra R ((↑x : R) ^ 2) ((↑X : R) ^ 2)
    let v : A := cableProfile x X
    v * v = 1 ∧
      (∀ (half : R), (2 : R) * half = 1 →
        let ePlus : A := half • (1 + v)
        let eMinus : A := half • (1 - v)
        ePlus + eMinus = 1 ∧
          ePlus * ePlus = ePlus ∧
          eMinus * eMinus = eMinus ∧
          ePlus * eMinus = 0 ∧
          v * ePlus = ePlus ∧
          v * eMinus = -eMinus) ∧
      (∀ (half : R), (2 : R) * half = 1 →
        ∀ (D : A →+ A),
          (∀ a b : A, D (a * b) = D a * b + a * D b) →
          D v = 0) := by
  intro A v
  have hx_inv : (↑x : R) * ↑(x⁻¹) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hX_inv : (↑X : R) * ↑(X⁻¹) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hv_sq : v * v = 1 := by
    change (cableProfile x X : QuadExt R 0 ((↑x : R) ^ 2 * (↑X : R) ^ 2)) *
      cableProfile x X = 1
    apply QuadExt.ext
    · simp only [cableProfile, QuadExt.mul_re, QuadExt.one_re]
      linear_combination ((↑x : R) * ↑(x⁻¹) + 1) * ((↑X : R) ^ 2 * ↑(X⁻¹) ^ 2) * hx_inv +
        ((↑X : R) * ↑(X⁻¹) + 1) * hX_inv
    · simp [cableProfile]
  refine ⟨hv_sq, ?_, ?_⟩
  · intro half h2 ePlus eMinus
    have hsum : ePlus + eMinus = 1 := by
      dsimp only [ePlus, eMinus]
      have h1v : (1 + v) + (1 - v) = ((1 : R) + 1) • (1 : A) := by
        rw [add_smul, one_smul]
        abel
      calc
        half • (1 + v) + half • (1 - v) = half • ((1 + v) + (1 - v)) :=
          (smul_add half (1 + v) (1 - v)).symm
        _ = ((2 : R) * half) • (1 : A) := by
            rw [h1v, smul_smul, one_add_one_eq_two, mul_comm half (2 : R)]
        _ = 1 := by rw [h2, one_smul]
    have hv_ePlus : v * ePlus = ePlus := by
      calc
        v * ePlus = half • (v * (1 + v)) := mul_smul_comm half v (1 + v)
        _ = half • (v + v * v) := by rw [mul_add, mul_one]
        _ = half • (1 + v) := by rw [hv_sq, add_comm]
    have hv_eMinus : v * eMinus = -eMinus := by
      calc
        v * eMinus = half • (v * (1 - v)) := mul_smul_comm half v (1 - v)
        _ = half • (v - 1) := by rw [mul_sub, mul_one, hv_sq]
        _ = -eMinus := by
            dsimp only [eMinus]
            rw [← smul_neg, neg_sub]
    have hePlus_sq : ePlus * ePlus = ePlus := by
      calc
        ePlus * ePlus = half • ((1 + v) * ePlus) := smul_mul_assoc half (1 + v) ePlus
        _ = half • (ePlus + v * ePlus) := by rw [add_mul, one_mul]
        _ = half • ((1 + 1 : R) • ePlus) := by rw [hv_ePlus, add_smul, one_smul]
        _ = ((2 : R) * half) • ePlus := by
            rw [smul_smul, one_add_one_eq_two, mul_comm half 2]
        _ = ePlus := by rw [h2, one_smul]
    have heMinus_sq : eMinus * eMinus = eMinus := by
      calc
        eMinus * eMinus = half • ((1 - v) * eMinus) := smul_mul_assoc half (1 - v) eMinus
        _ = half • (eMinus - v * eMinus) := by rw [sub_mul, one_mul]
        _ = half • ((1 + 1 : R) • eMinus) := by
            rw [hv_eMinus, sub_neg_eq_add, add_smul, one_smul]
        _ = ((2 : R) * half) • eMinus := by
            rw [smul_smul, one_add_one_eq_two, mul_comm half 2]
        _ = eMinus := by rw [h2, one_smul]
    have heProd : ePlus * eMinus = 0 := by
      calc
        ePlus * eMinus = half • ((1 + v) * eMinus) := smul_mul_assoc half (1 + v) eMinus
        _ = half • (eMinus + (-eMinus)) := by rw [add_mul, one_mul, hv_eMinus]
        _ = 0 := by rw [add_neg_cancel, smul_zero]
    exact ⟨hsum, hePlus_sq, heMinus_sq, heProd, hv_ePlus, hv_eMinus⟩
  · intro half h2 D hLeib
    have hD1 : D 1 = 0 := by
      have h11 : D (1 * 1) = D 1 * 1 + 1 * D 1 := hLeib 1 1
      rw [mul_one, mul_one, one_mul] at h11
      calc
        D 1 = (D 1 + D 1) - D 1 := by abel
        _ = D 1 - D 1 := by rw [← h11]
        _ = 0 := sub_self _
    have hDv2 : (2 : R) • (v * D v) = 0 := by
      calc
        (2 : R) • (v * D v) = v * D v + v * D v := two_smul R (v * D v)
        _ = D v * v + v * D v := by rw [mul_comm v (D v)]
        _ = D (v * v) := (hLeib v v).symm
        _ = 0 := by rw [hv_sq, hD1]
    have hvDv : v * D v = 0 := by
      calc
        v * D v = ((2 : R) * half) • (v * D v) := by rw [h2, one_smul]
        _ = half • ((2 : R) • (v * D v)) := by rw [mul_comm (2 : R) half, smul_smul]
        _ = 0 := by rw [hDv2, smul_zero]
    calc
      D v = (v * v) * D v := by rw [hv_sq, one_mul]
      _ = v * (v * D v) := mul_assoc v v (D v)
      _ = 0 := by rw [hvDv, mul_zero]

/-- **8-Seam / 11-Slot Seam-Volume Operator Involution & `+1` Eigenvalue Theorem
(`X-positive.tex` §10.4 Eq. `(eq:positive-volume)` & Theorem `thm:positive-profiles`)**:
across the `8` seams (`6` product pants seams of slot degree `3` and `2` cable/knot seams of free
slot degree `2`) and `11` exposed torus slots (`WidthZeroAndExactTriangle.incidentSlots`) of
`Y = ∂O`:
1. Whenever each seam lift `b i` satisfies `b i ^ 2 = ∏ ℓ ∈ incidentSlots i, (↑(t ℓ) : A)`, the
   seam-volume operator `u = (∏ i : Fin 8, b i) * (∏ ℓ : Fin 11, ↑((t ℓ)⁻¹))` satisfies
   **`u ^ 2 = 1`** (`seamSignInvolution`), and
2. Whenever coherent handle/cable orientation lifts evaluate the joint numerator placement to
   `∏ i : Fin 8, b i = ∏ ℓ : Fin 11, (↑(t ℓ) : A)` (`X-positive.tex` lines 682–686), **`u = 1`**
   independently in every color `j ∈ Fin m` (placing all `2^m` cable sign profiles in the
   simultaneous `+1` positive seam-volume sector). -/
theorem seam_volume_operator_sq_and_positive_eigenvalue {A : Type*} [CommRing A]
    (b : Fin 8 → A) (t : Fin 11 → Aˣ)
    (hb_sq : ∀ i : Fin 8, b i ^ 2 = ∏ ℓ ∈ incidentSlots i, (↑(t ℓ) : A)) :
    seamSignInvolution b t ^ 2 = 1 ∧
      ((∏ i : Fin 8, b i) = (∏ ℓ : Fin 11, (↑(t ℓ) : A)) →
        seamSignInvolution b t = 1) := by
  refine ⟨seam_sign_involution_sq_eq_one b t hb_sq, fun hnum => ?_⟩
  unfold seamSignInvolution
  rw [hnum, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one (fun ℓ _ => ?_)
  rw [← Units.val_mul, mul_inv_cancel, Units.val_one]

end CableGluingAndSeamProfiles

end TruthMines.SmoothPoincare4D

end
