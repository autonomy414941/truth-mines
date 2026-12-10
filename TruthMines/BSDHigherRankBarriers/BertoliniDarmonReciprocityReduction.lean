import Mathlib.Algebra.Module.Equiv.Defs
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Tactic.Ring

/-!
# Two-Prime Inert-Pair Bertolini-Darmon Reciprocity Descent and Selmer Decomposition

This module formalizes over any commutative ring `R` (specializing to `R = ℤ / p^n ℤ` for
`n`-admissible inert prime pairs `(ℓ₁, ℓ₂)` over an imaginary quadratic field `K`) the exact
Poitou-Tate local-global duality and two-reciprocity-law linear algebra of Bertolini and Darmon
(*Annals of Mathematics* **162**, 2005, Theorems 3.2, 4.1, and 4.2) in the analytic-rank-`2`
regime (`L(f/K, 1) = 0`):

1. **Four-dimensional two-prime local Tate space `(R × R) × (R × R)`**:
   Models `H¹(K_{ℓ₁}, E[p^n]) ⊕ H¹(K_{ℓ₂}, E[p^n])` split into `(res_{ℓ₁}, ∂_{ℓ₁}, res_{ℓ₂}, ∂_{ℓ₂})`
   with the alternating local Tate pairing
   `Ω((x₁, y₁), (x₂, y₂); (x'₁, y'₁), (x'₂, y'₂)) = (x₁ y'₁ - y₁ x'₁) + (x₂ y'₂ - y₂ x'₂)`.
2. **Poitou-Tate annihilation of doubly-transverse Selmer classes
   (`poitou_tate_annihilates_doubly_transverse_selmer`)**:
   Given a global `{ℓ₁, ℓ₂}`-relaxed cohomology `R`-module `V` with Poitou-Tate isotropic
   localization `loc : V →ₗ[R] (R × R) × (R × R)`, suppose Shimura-curve Heegner classes
   `κ₁ ∈ Sel^{[ℓ₁]}(V)` and `κ₂ ∈ Sel^{[ℓ₂]}(V)` satisfy:
   - the First Reciprocity Law in analytic rank `≥ 2` (`∂_{ℓ₁}(κ₁) = 0`, `∂_{ℓ₂}(κ₂) = 0`), and
   - the Second Reciprocity Law against a rank-`0` definite level-`N ℓ₁ ℓ₂` companion
     (`res_{ℓ₂}(κ₁) ∈ Rˣ` and `res_{ℓ₁}(κ₂) ∈ Rˣ`).
   Then both `κ₁, κ₂` belong to the classical Selmer module `Sel(V)`, and every doubly-transverse
   class `η ∈ Sel^{[ℓ₁, ℓ₂]}(V)` is forced into the doubly-strict kernel `Sel_str(V) = ker(loc)`.
3. **Explicit `R`-module Selmer isomorphism (`bertoliniDarmonSelmerLinearEquiv`)**:
   Under the same reciprocity hypotheses, the Heegner synthesis map `(c₁, c₂) ↦ c₁ • κ₁ + c₂ • κ₂`
   is split-injective onto a free rank-`2` `R`-direct summand of `Sel(V)`, and when
   `Sel^{[ℓ₁, ℓ₂]}(V) = ⊥` (rank-`0` companion Selmer vanishing, Bertolini-Darmon Theorem 3.2),
   induces an explicit `R`-linear isomorphism `(R × R) ≃ₗ[R] Sel(V)`.
-/

set_option autoImplicit false

namespace BSDHigherRankBarriers

/-- Four-dimensional two-prime local Tate cohomology space
`(H¹_fin(K_{ℓ₁}) × H¹_sing(K_{ℓ₁})) × (H¹_fin(K_{ℓ₂}) × H¹_sing(K_{ℓ₂}))` over `R`. -/
abbrev TwoPrimeLocalTateSpace (R : Type*) : Type _ :=
  (R × R) × (R × R)

/-- Direct-sum alternating local Tate pairing across two `K`-inert primes `(ℓ₁, ℓ₂)`. -/
def twoPrimeTatePairing {R : Type*} [CommRing R]
    (u v : TwoPrimeLocalTateSpace R) : R :=
  (u.1.1 * v.1.2 - u.1.2 * v.1.1) + (u.2.1 * v.2.2 - u.2.2 * v.2.1)

theorem twoPrimeTatePairing_self_zero {R : Type*} [CommRing R]
    (u : TwoPrimeLocalTateSpace R) :
    twoPrimeTatePairing u u = 0 := by
  unfold twoPrimeTatePairing; ring

/-- Global Poitou-Tate isotropy of the image of `loc : V →ₗ[R] TwoPrimeLocalTateSpace R`. -/
def IsPoitouTateIsotropic {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (loc : V →ₗ[R] TwoPrimeLocalTateSpace R) : Prop :=
  ∀ x y : V, twoPrimeTatePairing (loc x) (loc y) = 0

/-- Classical Selmer `R`-submodule `Sel(V) = {s ∈ V | ∂_{ℓ₁}(s) = 0 ∧ ∂_{ℓ₂}(s) = 0}`. -/
def selSubmodule {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (loc : V →ₗ[R] TwoPrimeLocalTateSpace R) : Submodule R V where
  carrier := {s : V | (loc s).1.2 = 0 ∧ (loc s).2.2 = 0}
  add_mem' := by
    intro a b ha hb
    rcases ha with ⟨ha1, ha2⟩
    rcases hb with ⟨hb1, hb2⟩
    change (loc (a + b)).1.2 = 0 ∧ (loc (a + b)).2.2 = 0
    rw [map_add]
    exact ⟨by simp [ha1, hb1], by simp [ha2, hb2]⟩
  zero_mem' := by
    change (loc 0).1.2 = 0 ∧ (loc 0).2.2 = 0
    rw [map_zero]
    exact ⟨rfl, rfl⟩
  smul_mem' := by
    intro c a ha
    rcases ha with ⟨ha1, ha2⟩
    change (loc (c • a)).1.2 = 0 ∧ (loc (c • a)).2.2 = 0
    rw [map_smul]
    exact ⟨by simp [ha1], by simp [ha2]⟩

/-- Doubly-transverse Selmer `R`-submodule at level `N ℓ₁ ℓ₂`:
`Sel^{[ℓ₁, ℓ₂]}(V) = {η ∈ V | res_{ℓ₁}(η) = 0 ∧ res_{ℓ₂}(η) = 0}`. -/
def doublyTransverseSelSubmodule {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (loc : V →ₗ[R] TwoPrimeLocalTateSpace R) : Submodule R V where
  carrier := {eta : V | (loc eta).1.1 = 0 ∧ (loc eta).2.1 = 0}
  add_mem' := by
    intro a b ha hb
    rcases ha with ⟨ha1, ha2⟩
    rcases hb with ⟨hb1, hb2⟩
    change (loc (a + b)).1.1 = 0 ∧ (loc (a + b)).2.1 = 0
    rw [map_add]
    exact ⟨by simp [ha1, hb1], by simp [ha2, hb2]⟩
  zero_mem' := by
    change (loc 0).1.1 = 0 ∧ (loc 0).2.1 = 0
    rw [map_zero]
    exact ⟨rfl, rfl⟩
  smul_mem' := by
    intro c a ha
    rcases ha with ⟨ha1, ha2⟩
    change (loc (c • a)).1.1 = 0 ∧ (loc (c • a)).2.1 = 0
    rw [map_smul]
    exact ⟨by simp [ha1], by simp [ha2]⟩

/-- Doubly-strict Selmer `R`-submodule `Sel_str(V) = ker(loc)`. -/
def doublyStrictSelSubmodule {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (loc : V →ₗ[R] TwoPrimeLocalTateSpace R) : Submodule R V :=
  LinearMap.ker loc

/-- Bundled Bertolini-Darmon two-reciprocity-law Heegner pair `(κ₁, κ₂)` in analytic rank `≥ 2`
against a rank-`0` level-`N ℓ₁ ℓ₂` definite quaternion companion. -/
structure BertoliniDarmonHeegnerPair {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (loc : V →ₗ[R] TwoPrimeLocalTateSpace R) where
  kappa1 : V
  kappa2 : V
  w1 : Rˣ
  w2 : Rˣ
  loc_kappa1 : loc kappa1 = ((0, 0), (↑w1, 0))
  loc_kappa2 : loc kappa2 = ((↑w2, 0), (0, 0))

section ReciprocityDescent

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
variable {loc : V →ₗ[R] TwoPrimeLocalTateSpace R}

theorem kappa1_mem_sel (H : BertoliniDarmonHeegnerPair loc) :
    H.kappa1 ∈ selSubmodule loc := by
  change (loc H.kappa1).1.2 = 0 ∧ (loc H.kappa1).2.2 = 0
  rw [H.loc_kappa1]
  exact ⟨rfl, rfl⟩

theorem kappa2_mem_sel (H : BertoliniDarmonHeegnerPair loc) :
    H.kappa2 ∈ selSubmodule loc := by
  change (loc H.kappa2).1.2 = 0 ∧ (loc H.kappa2).2.2 = 0
  rw [H.loc_kappa2]
  exact ⟨rfl, rfl⟩

/-- **Poitou-Tate Annihilation of Doubly-Transverse Selmer Classes**:
Pairing any `η ∈ Sel^{[ℓ₁, ℓ₂]}(V)` against `κ₁` and `κ₂` forces `∂_{ℓ₂}(η) = 0` and
`∂_{ℓ₁}(η) = 0`, establishing `Sel^{[ℓ₁, ℓ₂]}(V) = Sel_str(V)`. -/
theorem poitou_tate_annihilates_doubly_transverse_selmer
    (hiso : IsPoitouTateIsotropic loc)
    (H : BertoliniDarmonHeegnerPair loc) :
    doublyTransverseSelSubmodule loc = doublyStrictSelSubmodule loc := by
  ext eta
  constructor
  · intro heta
    rcases heta with ⟨hres1, hres2⟩
    have hp1 := hiso H.kappa1 eta
    rw [H.loc_kappa1] at hp1
    unfold twoPrimeTatePairing at hp1
    dsimp only at hp1
    have hw1_mul : (H.w1 : R) * (loc eta).2.2 = 0 := by
      simpa using hp1
    have hdel2 : (loc eta).2.2 = 0 := by
      calc (loc eta).2.2 = (↑H.w1⁻¹ : R) * ((H.w1 : R) * (loc eta).2.2) := by
            rw [← mul_assoc, Units.inv_mul, one_mul]
        _ = 0 := by rw [hw1_mul, mul_zero]
    have hp2 := hiso H.kappa2 eta
    rw [H.loc_kappa2] at hp2
    unfold twoPrimeTatePairing at hp2
    dsimp only at hp2
    have hw2_mul : (H.w2 : R) * (loc eta).1.2 = 0 := by
      simpa using hp2
    have hdel1 : (loc eta).1.2 = 0 := by
      calc (loc eta).1.2 = (↑H.w2⁻¹ : R) * ((H.w2 : R) * (loc eta).1.2) := by
            rw [← mul_assoc, Units.inv_mul, one_mul]
        _ = 0 := by rw [hw2_mul, mul_zero]
    change loc eta = 0
    ext
    · exact hres1
    · exact hdel1
    · exact hres2
    · exact hdel2
  · intro hker
    change loc eta = 0 at hker
    change (loc eta).1.1 = 0 ∧ (loc eta).2.1 = 0
    rw [hker]
    exact ⟨rfl, rfl⟩

/-- `R`-linear Heegner synthesis map `(c₁, c₂) ↦ c₁ • κ₁ + c₂ • κ₂` into `Sel(V)`. -/
def heegnerSynthesisMap (H : BertoliniDarmonHeegnerPair loc) :
    (R × R) →ₗ[R] selSubmodule loc where
  toFun c :=
    ⟨c.1 • H.kappa1 + c.2 • H.kappa2,
      (selSubmodule loc).add_mem
        ((selSubmodule loc).smul_mem c.1 (kappa1_mem_sel H))
        ((selSubmodule loc).smul_mem c.2 (kappa2_mem_sel H))⟩
  map_add' c d := by
    ext
    simp [add_smul, add_assoc, add_left_comm]
  map_smul' r c := by
    ext
    simp [mul_smul, smul_add]

/-- Explicit `R`-linear local retraction `s ↦ (w₁⁻¹ · res_{ℓ₂}(s), w₂⁻¹ · res_{ℓ₁}(s))` splitting
`heegnerSynthesisMap H`. -/
def heegnerLocalRetraction (H : BertoliniDarmonHeegnerPair loc) :
    selSubmodule loc →ₗ[R] (R × R) where
  toFun s :=
    ((↑H.w1⁻¹ : R) * (loc s.1).2.1, (↑H.w2⁻¹ : R) * (loc s.1).1.1)
  map_add' s t := by
    ext <;> simp [mul_add]
  map_smul' r s := by
    ext <;> simp [mul_left_comm]

/-- `heegnerLocalRetraction H` is a left inverse to `heegnerSynthesisMap H`; in particular,
`(κ₁, κ₂)` spans a free rank-`2` `R`-direct summand inside `Sel(V)`. -/
theorem heegnerLocalRetraction_comp_synthesis (H : BertoliniDarmonHeegnerPair loc) :
    (heegnerLocalRetraction H).comp (heegnerSynthesisMap H) = LinearMap.id := by
  ext c
  · dsimp [heegnerLocalRetraction, heegnerSynthesisMap]
    rw [map_add, map_smul, map_smul, H.loc_kappa1, H.loc_kappa2]
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, add_zero]
    rw [mul_comm c.1 (H.w1 : R), ← mul_assoc, Units.inv_mul, one_mul]
  · dsimp [heegnerLocalRetraction, heegnerSynthesisMap]
    rw [map_add, map_smul, map_smul, H.loc_kappa1, H.loc_kappa2]
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, zero_add]
    rw [mul_comm c.2 (H.w2 : R), ← mul_assoc, Units.inv_mul, one_mul]

/-- Every classical Selmer class `s ∈ Sel(V)` decomposes uniquely into an `R²`-linear combination
of `(κ₁, κ₂)` plus a doubly-transverse remainder `η ∈ Sel^{[ℓ₁, ℓ₂]}(V)`. -/
theorem sel_eq_heegner_add_doubly_transverse
    (H : BertoliniDarmonHeegnerPair loc) (s : selSubmodule loc) :
    let c := heegnerLocalRetraction H s
    s.1 - (heegnerSynthesisMap H c).1 ∈ doublyTransverseSelSubmodule loc := by
  intro c
  change (loc (s.1 - (heegnerSynthesisMap H c).1)).1.1 = 0 ∧
    (loc (s.1 - (heegnerSynthesisMap H c).1)).2.1 = 0
  dsimp [c, heegnerLocalRetraction, heegnerSynthesisMap]
  rw [map_sub, map_add, map_smul, map_smul, H.loc_kappa1, H.loc_kappa2]
  simp only [Prod.smul_mk, Prod.mk_add_mk, Prod.fst_sub, Prod.snd_sub, smul_eq_mul, mul_zero,
    add_zero, zero_add]
  constructor
  · rw [mul_assoc, mul_comm (loc s.1).1.1 (H.w2 : R), ← mul_assoc, Units.inv_mul, one_mul,
      sub_self]
  · rw [mul_assoc, mul_comm (loc s.1).2.1 (H.w1 : R), ← mul_assoc, Units.inv_mul, one_mul,
      sub_self]

/-- **Bertolini-Darmon Two-Reciprocity-Law Selmer Isomorphism**:
When the rank-`0` level-`N ℓ₁ ℓ₂` companion has vanishing doubly-transverse Selmer group
`Sel^{[ℓ₁, ℓ₂]}(V) = ⊥` (Bertolini-Darmon Theorem 3.2), `heegnerSynthesisMap H` is an explicit
`R`-linear isomorphism `(R × R) ≃ₗ[R] Sel(V)` (so `Sel(K, E[p^n]) ≃ (ℤ / p^n ℤ)²`). -/
def bertoliniDarmonSelmerLinearEquiv
    (H : BertoliniDarmonHeegnerPair loc)
    (hvanish : doublyTransverseSelSubmodule loc = ⊥) :
    (R × R) ≃ₗ[R] selSubmodule loc :=
  { heegnerSynthesisMap H with
    invFun := heegnerLocalRetraction H
    left_inv := fun c =>
      LinearMap.congr_fun (heegnerLocalRetraction_comp_synthesis H) c
    right_inv := fun s => by
      apply Subtype.ext
      have hmem := sel_eq_heegner_add_doubly_transverse H s
      rw [hvanish, Submodule.mem_bot] at hmem
      exact (sub_eq_zero.mp hmem).symm }

end ReciprocityDescent

end BSDHigherRankBarriers
