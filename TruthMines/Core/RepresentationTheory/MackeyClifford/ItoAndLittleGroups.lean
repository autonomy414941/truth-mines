/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.RepresentationTheory.MackeyClifford.Clifford
public import TruthMines.Core.RepresentationTheory.Burnside.CentralCharacters
public import Mathlib.GroupTheory.Complement

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Schur's Degree Divisibility Theorem, Itô's Theorem, and Wigner–Mackey Little-Group Classification

This module establishes three foundational theorems of finite-group representation theory on top
of `MackeyClifford.Clifford` and `Burnside.CentralCharacters`:

* **Schur's Degree Divisibility Theorem** (`schur_finrank_dvd_index`,
  `schur_finrank_dvd_center_index`; Serre §6.5 Thm. 12; Isaacs Ch. 3 Thm. 3.12):
  for every finite group `G`, central subgroup `Z ≤ Subgroup.center G`, and simple
  `V : FDRep ℂ G`, `dim V ∣ [G : Z]`, proved via the Tate–Isaacs external tensor-power reduction
  to `Burnside.finrank_dvd_card_group`.
* **Itô's Degree Theorem** (`ito_finrank_dvd_index`; Itô 1951; Isaacs Ch. 6 Thm. 6.15):
  for every finite group `G`, normal abelian subgroup `A ⊴ G`, and simple `V : FDRep ℂ G`,
  `dim V ∣ [G : A]`, proved by strong induction on `|G|` using Clifford's theorem and Schur's
  theorem modulo `ker V`.
* **Wigner–Mackey Little-Group Classification** (Serre §8.2 Prop. 25):
  for a finite group `G` with a normal abelian subgroup `A ⊴ G` and complement `H ≤ G`
  (`A ⊓ H = ⊥`, `A ⊔ H = ⊤`), every simple `G`-representation is isomorphic to
  `θ_{λ, ρ} = Ind_{T_λ}^G (λ̃ ⊗ Inf ρ)` for a linear character `λ : A →* ℂˣ` and a simple
  representation `ρ` of its little group `H_λ`, every such `θ_{λ, ρ}` is simple, and
  `θ_{λ, ρ} ≅ θ_{λ', ρ'}` if and only if `λ, λ'` lie in the same `H`-orbit and the transported
  little-group representations are isomorphic (`simple_littleGroupIndRep`,
  `exists_iso_littleGroupIndRep`, `exists_conjLinearChar_eq_of_iso_littleGroupIndRep`,
  `nonempty_iso_littleGroupIndRep_same_iff`, `nonempty_iso_littleGroupIndRep_iff`).
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Module
open scoped MonoidalCategory TensorProduct
open TruthMines.Core.RepresentationTheory.Burnside
open TruthMines.Core.RepresentationTheory.FrobeniusKernel

namespace TruthMines.Core.RepresentationTheory.MackeyClifford

/-! ## External Tensor Products, Quotients, and Schur's Degree Divisibility Theorem -/

section SchurTheorem

/-- External tensor product `V₁ ⊠ V₂ : FDRep ℂ (G₁ × G₂)` of two representations. -/
def extTensorFDRep {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (V₁ : FDRep ℂ G₁) (V₂ : FDRep ℂ G₂) : FDRep ℂ (G₁ × G₂) :=
  pullbackFDRep (MonoidHom.fst G₁ G₂) V₁ ⊗ pullbackFDRep (MonoidHom.snd G₁ G₂) V₂

@[simp]
theorem character_extTensorFDRep {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (V₁ : FDRep ℂ G₁) (V₂ : FDRep ℂ G₂) (g : G₁ × G₂) :
    (extTensorFDRep V₁ V₂).character g = V₁.character g.1 * V₂.character g.2 := by
  change (pullbackFDRep (MonoidHom.fst G₁ G₂) V₁ ⊗
    pullbackFDRep (MonoidHom.snd G₁ G₂) V₂).character g = _
  rw [FDRep.char_tensor]
  rfl

theorem finrank_extTensorFDRep {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (V₁ : FDRep ℂ G₁) (V₂ : FDRep ℂ G₂) :
    Module.finrank ℂ (extTensorFDRep V₁ V₂) = Module.finrank ℂ V₁ * Module.finrank ℂ V₂ := by
  have hC : ((Module.finrank ℂ (extTensorFDRep V₁ V₂) : ℕ) : ℂ) =
      ((Module.finrank ℂ V₁ * Module.finrank ℂ V₂ : ℕ) : ℂ) := by
    rw [← FDRep.char_one (extTensorFDRep V₁ V₂), character_extTensorFDRep]
    change V₁.character 1 * V₂.character 1 = _
    rw [FDRep.char_one, FDRep.char_one]
    push_cast
    rfl
  exact_mod_cast hC

/-- The external tensor product of two simple representations of finite groups is simple. -/
theorem simple_extTensorFDRep {G₁ G₂ : Type*} [Group G₁] [Group G₂] [Fintype G₁] [Fintype G₂]
    (V₁ : FDRep ℂ G₁) (V₂ : FDRep ℂ G₂) [Simple V₁] [Simple V₂] :
    Simple (extTensorFDRep V₁ V₂) := by
  rw [simple_iff_charInner_self_eq_one]
  unfold charInner
  have hcard : (Nat.card (G₁ × G₂) : ℂ)⁻¹ = (Nat.card G₁ : ℂ)⁻¹ * (Nat.card G₂ : ℂ)⁻¹ := by
    rw [Nat.card_prod, Nat.cast_mul, mul_inv]
  rw [hcard, Fintype.sum_prod_type]
  have hsum :
      ∑ g₁ : G₁, ∑ g₂ : G₂,
        (extTensorFDRep V₁ V₂).character (g₁, g₂) *
          star ((extTensorFDRep V₁ V₂).character (g₁, g₂)) =
      (∑ g₁ : G₁, V₁.character g₁ * star (V₁.character g₁)) *
        (∑ g₂ : G₂, V₂.character g₂ * star (V₂.character g₂)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun g₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun g₂ _ => ?_
    rw [character_extTensorFDRep, star_mul']
    ring
  rw [hsum]
  have h1 : (Nat.card G₁ : ℂ)⁻¹ * ∑ g₁ : G₁, V₁.character g₁ * star (V₁.character g₁) = 1 :=
    charInner_self_of_simple V₁
  have h2 : (Nat.card G₂ : ℂ)⁻¹ * ∑ g₂ : G₂, V₂.character g₂ * star (V₂.character g₂) = 1 :=
    charInner_self_of_simple V₂
  calc (Nat.card G₁ : ℂ)⁻¹ * (Nat.card G₂ : ℂ)⁻¹ *
        ((∑ g₁ : G₁, V₁.character g₁ * star (V₁.character g₁)) *
         (∑ g₂ : G₂, V₂.character g₂ * star (V₂.character g₂)))
      = ((Nat.card G₁ : ℂ)⁻¹ * ∑ g₁ : G₁, V₁.character g₁ * star (V₁.character g₁)) *
        ((Nat.card G₂ : ℂ)⁻¹ * ∑ g₂ : G₂, V₂.character g₂ * star (V₂.character g₂)) := by ring
    _ = 1 * 1 := by rw [h1, h2]
    _ = 1 := one_mul 1

/-- If `V₁.ρ g₁ = c₁ • id` and `V₂.ρ g₂ = c₂ • id`, then `(V₁ ⊠ V₂).ρ (g₁, g₂) = (c₁ * c₂) • id`. -/
theorem extTensorFDRep_rho_smul {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (V₁ : FDRep ℂ G₁) (V₂ : FDRep ℂ G₂) {g₁ : G₁} {g₂ : G₂} {c₁ c₂ : ℂ}
    (h₁ : V₁.ρ g₁ = c₁ • LinearMap.id) (h₂ : V₂.ρ g₂ = c₂ • LinearMap.id) :
    (extTensorFDRep V₁ V₂).ρ (g₁, g₂) = (c₁ * c₂) • LinearMap.id := by
  change TensorProduct.map (V₁.ρ g₁) (V₂.ρ g₂) = (c₁ * c₂) • LinearMap.id
  rw [h₁, h₂]
  ext v₁ v₂
  simp [TensorProduct.map_tmul, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul, mul_comm]
  rfl

/-- Descend a representation `V : FDRep ℂ G` to the quotient `G ⧸ K` when a normal subgroup `K ⊴ G`
acts trivially on `V`. -/
def descendFDRep {G : Type*} [Group G] (V : FDRep ℂ G) (K : Subgroup G) [K.Normal]
    (hK : ∀ k ∈ K, V.ρ k = 1) : FDRep ℂ (G ⧸ K) :=
  FDRep.of (QuotientGroup.lift K V.ρ hK)

@[simp]
theorem finrank_descendFDRep {G : Type*} [Group G] (V : FDRep ℂ G) (K : Subgroup G) [K.Normal]
    (hK : ∀ k ∈ K, V.ρ k = 1) :
    Module.finrank ℂ (descendFDRep V K hK) = Module.finrank ℂ V :=
  rfl

theorem simple_descendFDRep {G : Type*} [Group G] (V : FDRep ℂ G) [Simple V]
    (K : Subgroup G) [K.Normal] (hK : ∀ k ∈ K, V.ρ k = 1) :
    Simple (descendFDRep V K hK) := by
  rw [simple_iff_forall_invariant_submodule]
  refine ⟨nontrivial_of_simple V, fun S hS => ?_⟩
  have hS' : ∀ g : G, ∀ v ∈ S, V.ρ g v ∈ S := fun g v hv => hS (QuotientGroup.mk g) v hv
  exact ((simple_iff_forall_invariant_submodule V).mp inferInstance).2 S hS'

/-- Elementary arithmetic lemma: if `c > 0` and `a^m ∣ c * b^m` for all `m ≥ 1`, then `a ∣ b`. -/
private theorem dvd_of_pow_dvd_mul_pow {a b c : ℕ} (ha : a ≠ 0) (hc : c ≠ 0)
    (h : ∀ m : ℕ, 1 ≤ m → a ^ m ∣ c * b ^ m) : a ∣ b := by
  by_cases hb : b = 0
  · subst hb; exact dvd_zero a
  rw [← Nat.factorization_le_iff_dvd ha hb]
  intro p
  by_contra hlt
  push Not at hlt
  set m : ℕ := c.factorization p + 1
  have hm1 : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le _)
  have hdvd : a ^ m ∣ c * b ^ m := h m hm1
  have hcb : c * b ^ m ≠ 0 := mul_ne_zero hc (pow_ne_zero m hb)
  have hle := (Nat.factorization_le_iff_dvd (pow_ne_zero m ha) hcb).mpr hdvd p
  simp only [Nat.factorization_pow, Nat.factorization_mul hc (pow_ne_zero m hb),
    Finsupp.coe_smul, Finsupp.coe_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hle
  have hdiff : m * (b.factorization p + 1) ≤ m * a.factorization p :=
    Nat.mul_le_mul_left m hlt
  have hexpand : m * b.factorization p + m ≤ c.factorization p + m * b.factorization p := by
    calc m * b.factorization p + m
        = m * (b.factorization p + 1) := by ring
      _ ≤ m * a.factorization p := hdiff
      _ ≤ c.factorization p + m * b.factorization p := hle
  omega

/-- Inductive construction of the `m`-fold external tensor power `V^{⊠ m}` of a simple
representation `V : FDRep ℂ G` together with the central embedding `(Fin m → Z) →* P`. -/
private theorem exists_extTensorPow.{u} {G : Type u} [Group G] [Fintype G]
    (Z : Subgroup G) (hZ : Z ≤ Subgroup.center G) (V : FDRep ℂ G) [Simple V]
    (lam : Z →* ℂ) (hlam : ∀ z : Z, V.ρ z.1 = lam z • LinearMap.id) :
    ∀ m : ℕ, ∃ (P : Type u) (_ : Group P) (_ : Fintype P) (W : FDRep ℂ P)
      (_ : Simple W) (ι : (Fin m → Z) →* P),
      Nat.card P = (Nat.card G) ^ m ∧
      Module.finrank ℂ W = (Module.finrank ℂ V) ^ m ∧
      Function.Injective ι ∧
      (∀ f : Fin m → Z, ι f ∈ Subgroup.center P) ∧
      (∀ f : Fin m → Z, W.ρ (ι f) = (∏ i : Fin m, lam (f i)) • LinearMap.id) := by
  intro m
  induction m with
  | zero =>
    refine ⟨PUnit, inferInstance, inferInstance, trivialRep PUnit, inferInstance, 1,
      ?_, ?_, ?_, ?_, ?_⟩
    · simp
    · change Module.finrank ℂ ℂ = 1
      simp
    · intro f₁ f₂ _
      funext i
      exact Fin.elim0 i
    · intro f
      exact (Subgroup.center PUnit).one_mem
    · intro f
      rw [Fin.prod_univ_zero, one_smul]
      exact (trivialRep PUnit).ρ.map_one
  | succ m ih =>
    obtain ⟨P, hGrp, hFin, W, hSimp, ι, hcardP, hdimW, hinj, hcent, hact⟩ := ih
    let ι' : (Fin (m + 1) → Z) →* P × G :=
      { toFun := fun f => (ι (fun i : Fin m => f i.castSucc), (f (Fin.last m)).1)
        map_one' := by
          apply Prod.ext
          · exact ι.map_one
          · rfl
        map_mul' := fun f₁ f₂ => by
          apply Prod.ext
          · exact ι.map_mul _ _
          · rfl }
    refine ⟨P × G, inferInstance, inferInstance, extTensorFDRep W V,
      simple_extTensorFDRep W V, ι', ?_, ?_, ?_, ?_, ?_⟩
    · rw [Nat.card_prod, hcardP, pow_succ]
    · rw [finrank_extTensorFDRep, hdimW, pow_succ]
    · intro f₁ f₂ hEq
      have h1 : ι (fun i : Fin m => f₁ i.castSucc) = ι (fun i : Fin m => f₂ i.castSucc) :=
        congrArg Prod.fst hEq
      have h2 : f₁ (Fin.last m) = f₂ (Fin.last m) := Subtype.ext (congrArg Prod.snd hEq)
      have h1' := congrFun (hinj h1)
      funext i
      refine Fin.lastCases h2 (fun j => h1' j) i
    · intro f
      rw [Subgroup.mem_center_iff]
      intro ⟨p, g⟩
      apply Prod.ext
      · exact (Subgroup.mem_center_iff.mp (hcent _)) p
      · exact (Subgroup.mem_center_iff.mp (hZ (f (Fin.last m)).2)) g
    · intro f
      have hstep := extTensorFDRep_rho_smul W V
        (hact (fun i : Fin m => f i.castSucc)) (hlam (f (Fin.last m)))
      rw [Fin.prod_univ_castSucc]
      exact hstep

/-- **Schur's Degree Divisibility Theorem** (Serre §6.5 Thm. 12; Isaacs Ch. 3 Thm. 3.12):
for every finite group `G`, every central subgroup `Z ≤ Subgroup.center G`, and every simple
`V : FDRep ℂ G`, `dim V ∣ [G : Z]`. -/
theorem schur_finrank_dvd_index {G : Type*} [Group G] [Finite G]
    (Z : Subgroup G) (hZ : Z ≤ Subgroup.center G) (V : FDRep ℂ G) [Simple V] :
    Module.finrank ℂ V ∣ Z.index := by
  classical
  have : Fintype G := Fintype.ofFinite G
  have : Fintype Z := Fintype.ofFinite Z
  -- By Schur's lemma, each `z ∈ Z` acts on `V` by a scalar `lam z`.
  have hscalar : ∀ z : Z, ∃ c : ℂ, V.ρ z.1 = c • LinearMap.id := by
    intro z
    refine exists_eq_smul_id_of_comm V (V.ρ z.1) fun g => ?_
    have hz : g * z.1 = z.1 * g := (Subgroup.mem_center_iff.mp (hZ z.2)) g
    have h1 : V.ρ (z.1 * g) = V.ρ z.1 * V.ρ g := map_mul V.ρ z.1 g
    have h2 : V.ρ (g * z.1) = V.ρ g * V.ρ z.1 := map_mul V.ρ g z.1
    change V.ρ z.1 * V.ρ g = V.ρ g * V.ρ z.1
    rw [← h1, ← h2, hz]
  let lamFun : Z → ℂ := fun z => Classical.choose (hscalar z)
  have hlamFun : ∀ z : Z, V.ρ z.1 = lamFun z • LinearMap.id :=
    fun z => Classical.choose_spec (hscalar z)
  have hntV : Nontrivial V := nontrivial_of_simple V
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  have hsmul_inj : ∀ {c₁ c₂ : ℂ}, c₁ • (LinearMap.id : V →ₗ[ℂ] V) = c₂ • LinearMap.id → c₁ = c₂ := by
    intro c₁ c₂ hEq
    have hv := congrArg (fun (T : V →ₗ[ℂ] V) => T v₀) hEq
    simp only [LinearMap.smul_apply, LinearMap.id_apply] at hv
    exact smul_left_injective ℂ hv₀ hv
  let lam : Z →* ℂ :=
    { toFun := lamFun
      map_one' := hsmul_inj (by rw [← hlamFun 1]; simp; rfl)
      map_mul' := fun z₁ z₂ => hsmul_inj (by
        rw [← hlamFun (z₁ * z₂), Subgroup.coe_mul, map_mul]
        change (V.ρ z₁.1).comp (V.ρ z₂.1) = (lamFun z₁ * lamFun z₂) • LinearMap.id
        rw [hlamFun z₁, hlamFun z₂]
        ext v
        simp [mul_smul]) }
  have hlam : ∀ z : Z, V.ρ z.1 = lam z • LinearMap.id := hlamFun
  have hZcomm : ∀ z₁ z₂ : Z, z₁ * z₂ = z₂ * z₁ := fun z₁ z₂ =>
    Subtype.ext ((Subgroup.mem_center_iff.mp (hZ z₂.2)) z₁.1)
  have hpow : ∀ m : ℕ, 1 ≤ m → (Module.finrank ℂ V) ^ m ∣ Nat.card Z * Z.index ^ m := by
    intro m hm
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, (Nat.sub_add_cancel hm).symm⟩
    obtain ⟨P, hGrp, hFin, W, hSimp, ι, hcardP, hdimW, hinj, hcent, hact⟩ :=
      exists_extTensorPow Z hZ V lam hlam (k + 1)
    -- Product homomorphism `(Fin (k + 1) → Z) →* Z` (well-defined since `Z` is commutative).
    let _ : CommGroup Z :=
      { (inferInstance : Group Z) with mul_comm := hZcomm }
    let prodZ : (Fin (k + 1) → Z) →* Z :=
      { toFun := fun f => ∏ i : Fin (k + 1), f i
        map_one' := by simp
        map_mul' := fun f₁ f₂ => by simp [Finset.prod_mul_distrib] }
    have hprod_surj : Function.Surjective prodZ := by
      intro z
      refine ⟨Function.update 1 0 z, ?_⟩
      change ∏ i : Fin (k + 1), Function.update (1 : Fin (k + 1) → Z) 0 z i = z
      rw [Finset.prod_eq_single (0 : Fin (k + 1))]
      · simp
      · intro i _ hi; simp [Function.update_of_ne hi]
      · intro h; exact absurd (Finset.mem_univ 0) h
    let K : Subgroup P := prodZ.ker.map ι
    have hK_cent : K ≤ Subgroup.center P := by
      rintro _ ⟨f, _, rfl⟩
      exact hcent f
    have hK_norm : K.Normal :=
      { conj_mem := fun x hx p => by
          have hx' : p * x = x * p := (Subgroup.mem_center_iff.mp (hK_cent hx)) p
          simpa [hx'] using hx }
    have hK_triv : ∀ x ∈ K, W.ρ x = 1 := by
      rintro _ ⟨f, hf, rfl⟩
      rw [hact f]
      have hprod1 : ∏ i : Fin (k + 1), f i = 1 := hf
      have hlam1 : ∏ i : Fin (k + 1), lam (f i) = 1 := by
        rw [← map_prod lam f Finset.univ, hprod1, map_one]
      rw [hlam1, one_smul]
      rfl
    let Wbar : FDRep ℂ (P ⧸ K) := descendFDRep W K hK_triv
    have hWbar_simp : Simple Wbar := simple_descendFDRep W K hK_triv
    have hdvd_quot : Module.finrank ℂ Wbar ∣ Nat.card (P ⧸ K) :=
      finrank_dvd_card_group Wbar
    -- Compute `Nat.card (P ⧸ K) = Nat.card Z * Z.index ^ (k + 1)`.
    have hker_card : Nat.card prodZ.ker * Nat.card Z = (Nat.card Z) ^ (k + 1) := by
      have hquot : Nat.card ((Fin (k + 1) → Z) ⧸ prodZ.ker) = Nat.card Z :=
        Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective prodZ hprod_surj).toEquiv
      have hlag : prodZ.ker.index * Nat.card prodZ.ker = Nat.card (Fin (k + 1) → Z) :=
        Subgroup.index_mul_card prodZ.ker
      have hidx : prodZ.ker.index = Nat.card Z := hquot
      have hpi : Nat.card (Fin (k + 1) → Z) = (Nat.card Z) ^ (k + 1) := by
        rw [Nat.card_pi]
        simp
      rw [hidx, hpi, mul_comm] at hlag
      exact hlag
    have hK_card : Nat.card K = Nat.card prodZ.ker :=
      Nat.card_congr (Equiv.ofBijective (fun x : prodZ.ker => (⟨ι x.1, ⟨x.1, x.2, rfl⟩⟩ : K))
        ⟨fun x₁ x₂ h => Subtype.ext (hinj (congrArg Subtype.val h)),
         fun ⟨_, ⟨f, hf, hEq⟩⟩ => ⟨⟨f, hf⟩, Subtype.ext hEq⟩⟩).symm
    have hK_mul_Z : Nat.card K * Nat.card Z = (Nat.card Z) ^ (k + 1) := by
      rw [hK_card, hker_card]
    have hcard_quot : Nat.card (P ⧸ K) = Nat.card Z * Z.index ^ (k + 1) := by
      have hlagP : Nat.card (P ⧸ K) * Nat.card K = Nat.card P := Subgroup.index_mul_card K
      have hlagG : Z.index * Nat.card Z = Nat.card G := Subgroup.index_mul_card Z
      have hK_pos : 0 < Nat.card K := Nat.card_pos
      have hmul : Nat.card (P ⧸ K) * Nat.card K = (Nat.card Z * Z.index ^ (k + 1)) * Nat.card K := by
        calc Nat.card (P ⧸ K) * Nat.card K
            = Nat.card P := hlagP
          _ = (Nat.card G) ^ (k + 1) := hcardP
          _ = (Z.index * Nat.card Z) ^ (k + 1) := by rw [hlagG]
          _ = Z.index ^ (k + 1) * (Nat.card Z) ^ (k + 1) := mul_pow _ _ _
          _ = Z.index ^ (k + 1) * (Nat.card K * Nat.card Z) := by rw [hK_mul_Z]
          _ = (Nat.card Z * Z.index ^ (k + 1)) * Nat.card K := by ring
      exact Nat.eq_of_mul_eq_mul_right hK_pos hmul
    rw [finrank_descendFDRep, hdimW, hcard_quot] at hdvd_quot
    exact hdvd_quot
  exact dvd_of_pow_dvd_mul_pow (finrank_pos_of_simple V).ne' (Nat.card_pos (α := Z)).ne' hpow

/-- **Schur's Theorem for the Full Center** (Serre §6.5 Thm. 12; Isaacs Thm. 3.12):
for every finite group `G` and simple `V : FDRep ℂ G`, `dim V ∣ [G : Z(G)]`. -/
theorem schur_finrank_dvd_center_index {G : Type*} [Group G] [Finite G]
    (V : FDRep ℂ G) [Simple V] :
    Module.finrank ℂ V ∣ (Subgroup.center G).index :=
  schur_finrank_dvd_index (Subgroup.center G) le_rfl V

end SchurTheorem

/-! ## Linear Characters and Itô's Degree Theorem -/

section ItoTheorem

/-- A 1-dimensional complex representation built from a multiplicative character `lam : A →* ℂˣ`. -/
def linearCharFDRep {A : Type*} [Group A] (lam : A →* ℂˣ) : FDRep ℂ A :=
  FDRep.of (R := ℂ) (G := A) (V := ℂ)
    { toFun := fun a => (lam a : ℂ) • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)
      map_one' := by ext; simp
      map_mul' := fun a b => by
        ext
        simp [map_mul, mul_comm] }

@[simp]
theorem character_linearCharFDRep {A : Type*} [Group A] (lam : A →* ℂˣ) (a : A) :
    (linearCharFDRep lam).character a = (lam a : ℂ) := by
  change LinearMap.trace ℂ ℂ ((lam a : ℂ) • LinearMap.id) = (lam a : ℂ)
  rw [map_smul, LinearMap.trace_id]
  simp

@[simp]
theorem finrank_linearCharFDRep {A : Type*} [Group A] (lam : A →* ℂˣ) :
    Module.finrank ℂ (linearCharFDRep lam) = 1 := by
  change Module.finrank ℂ ℂ = 1
  simp

instance simple_linearCharFDRep {A : Type*} [Group A] (lam : A →* ℂˣ) :
    Simple (linearCharFDRep lam) := by
  rw [simple_iff_forall_invariant_submodule]
  have hdim : Module.finrank ℂ (linearCharFDRep lam) = 1 := finrank_linearCharFDRep lam
  have hnt : Nontrivial (linearCharFDRep lam) :=
    (Module.finrank_pos_iff (R := ℂ)).mp (by omega)
  refine ⟨hnt, fun S _ => ?_⟩
  by_cases hbot : S = ⊥
  · exact Or.inl hbot
  · right
    have hSpos : 0 < Module.finrank ℂ S := by
      rw [Module.finrank_pos_iff (R := ℂ)]
      have hne : ∃ x ∈ S, x ≠ (0 : linearCharFDRep lam) := by
        by_contra hall; push Not at hall
        exact hbot ((Submodule.eq_bot_iff S).mpr hall)
      obtain ⟨x, hxS, hx0⟩ := hne
      exact ⟨⟨⟨x, hxS⟩, 0, fun h => hx0 (congrArg Subtype.val h)⟩⟩
    have hSle : Module.finrank ℂ S ≤ Module.finrank ℂ (linearCharFDRep lam) :=
      Submodule.finrank_le S
    exact Submodule.eq_top_of_finrank_eq (by omega)

theorem nonempty_iso_linearCharFDRep_iff {A : Type*} [Group A] (lam₁ lam₂ : A →* ℂˣ) :
    Nonempty (linearCharFDRep lam₁ ≅ linearCharFDRep lam₂) ↔ lam₁ = lam₂ := by
  constructor
  · rintro ⟨e⟩
    ext a
    have h := congrFun (FDRep.char_iso e) a
    simpa [character_linearCharFDRep] using h
  · rintro rfl
    exact ⟨Iso.refl _⟩

/-- Every simple representation of an abelian group acts by a multiplicative scalar character
`lam : A →* ℂˣ` and has dimension `1`. -/
theorem exists_linearChar_of_simple_comm {A : Type*} [Group A]
    (hcomm : ∀ a b : A, a * b = b * a) (W : FDRep ℂ A) [Simple W] :
    ∃ lam : A →* ℂˣ,
      (∀ a : A, W.ρ a = (lam a : ℂ) • LinearMap.id) ∧
      Module.finrank ℂ W = 1 ∧
      Nonempty (W ≅ linearCharFDRep lam) := by
  have hscalar : ∀ a : A, ∃ c : ℂ, W.ρ a = c • LinearMap.id := by
    intro a
    refine exists_eq_smul_id_of_comm W (W.ρ a) fun b => ?_
    change W.ρ a * W.ρ b = W.ρ b * W.ρ a
    rw [← map_mul, ← map_mul, hcomm a b]
  let cFun : A → ℂ := fun a => Classical.choose (hscalar a)
  have hcFun : ∀ a : A, W.ρ a = cFun a • LinearMap.id := fun a => Classical.choose_spec (hscalar a)
  have hnt : Nontrivial W := nontrivial_of_simple W
  obtain ⟨w₀, hw₀⟩ := exists_ne (0 : W)
  have hsmul_inj : ∀ {c₁ c₂ : ℂ}, c₁ • (LinearMap.id : W →ₗ[ℂ] W) = c₂ • LinearMap.id → c₁ = c₂ := by
    intro c₁ c₂ hEq
    have hv := congrArg (fun (T : W →ₗ[ℂ] W) => T w₀) hEq
    simp only [LinearMap.smul_apply, LinearMap.id_apply] at hv
    exact smul_left_injective ℂ hw₀ hv
  have hc1 : cFun 1 = 1 := hsmul_inj (by rw [← hcFun 1]; simp; rfl)
  have hcmul : ∀ a b : A, cFun (a * b) = cFun a * cFun b := fun a b => hsmul_inj (by
    rw [← hcFun (a * b), map_mul]
    change (W.ρ a).comp (W.ρ b) = (cFun a * cFun b) • LinearMap.id
    rw [hcFun a, hcFun b]
    ext v
    simp [mul_smul])
  have hc_ne : ∀ a : A, cFun a ≠ 0 := by
    intro a h0
    have hprod : cFun a * cFun a⁻¹ = 1 := by rw [← hcmul, mul_inv_cancel, hc1]
    rw [h0, zero_mul] at hprod
    exact zero_ne_one hprod
  let lam : A →* ℂˣ :=
    { toFun := fun a => Units.mk0 (cFun a) (hc_ne a)
      map_one' := Units.ext hc1
      map_mul' := fun a b => Units.ext (hcmul a b) }
  have hlam : ∀ a : A, W.ρ a = (lam a : ℂ) • LinearMap.id := hcFun
  have hspan_inv : ∀ a : A, ∀ w ∈ Submodule.span ℂ ({w₀} : Set W),
      W.ρ a w ∈ Submodule.span ℂ ({w₀} : Set W) := by
    intro a w hw
    rw [hlam a, LinearMap.smul_apply, LinearMap.id_apply]
    exact Submodule.smul_mem _ _ hw
  have hspan_ne : Submodule.span ℂ ({w₀} : Set W) ≠ ⊥ := by
    intro hbot
    exact hw₀ ((Submodule.mem_bot ℂ).mp (hbot ▸ Submodule.subset_span (Set.mem_singleton w₀)))
  have hspan_top : Submodule.span ℂ ({w₀} : Set W) = ⊤ := by
    rcases ((simple_iff_forall_invariant_submodule W).mp inferInstance).2 _ hspan_inv with hbot | htop
    · exact absurd hbot hspan_ne
    · exact htop
  have hdim1 : Module.finrank ℂ W = 1 := by
    rw [← finrank_top ℂ W, ← hspan_top, finrank_span_singleton hw₀]
  let eLin : (linearCharFDRep lam : Type) ≃ₗ[ℂ] (W : Type) :=
    LinearEquiv.ofBijective
      ({ toFun := fun (c : ℂ) => c • w₀
         map_add' := fun c₁ c₂ => add_smul c₁ c₂ w₀
         map_smul' := fun c₁ c₂ => mul_smul c₁ c₂ w₀ } : ℂ →ₗ[ℂ] W)
      ⟨fun c₁ c₂ h => smul_left_injective ℂ hw₀ h, fun w => by
        have hw : w ∈ Submodule.span ℂ ({w₀} : Set W) := hspan_top ▸ Submodule.mem_top
        exact Submodule.mem_span_singleton.mp hw⟩
  have eIso : linearCharFDRep lam ≅ W :=
    isoOfEquivariant eLin fun a => LinearMap.ext fun (c : ℂ) => by
      change ((lam a : ℂ) * c) • w₀ = W.ρ a (c • w₀)
      rw [hlam a, LinearMap.smul_apply, LinearMap.id_apply, mul_smul]
  exact ⟨lam, hlam, hdim1, ⟨eIso.symm⟩⟩

/-- **Itô's Degree Theorem** (Itô 1951; Isaacs Ch. 6 Thm. 6.15):
for every finite group `G`, every normal abelian subgroup `A ⊴ G`, and every simple
`V : FDRep ℂ G`, `dim V ∣ [G : A]`. -/
theorem ito_finrank_dvd_index.{u} {G : Type u} [Group G] [Finite G]
    (A : Subgroup G) [A.Normal] (hA : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a)
    (V : FDRep ℂ G) [Simple V] :
    Module.finrank ℂ V ∣ A.index := by
  suffices h : ∀ n : ℕ, ∀ {G : Type u} [Group G] [Finite G], Nat.card G = n →
      ∀ (A : Subgroup G) [A.Normal], (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) →
      ∀ (V : FDRep ℂ G) [Simple V], Module.finrank ℂ V ∣ A.index by
    exact h (Nat.card G) rfl A hA V
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G _ _ hcardG A _ hA V _
    have : Nontrivial (resFDRep A V) := nontrivial_of_simple V
    obtain ⟨W, hWsimp, hWpos⟩ := exists_simple_constituent (resFDRep A V)
    have hLies : LiesOver A W V := hWpos
    have hAcomm : ∀ a b : A, a * b = b * a := fun a b => Subtype.ext (hA a.1 a.2 b.1 b.2)
    obtain ⟨lam, hlam, _, _⟩ := exists_linearChar_of_simple_comm hAcomm W
    let T := inertiaSubgroup A W
    by_cases hT : T = ⊤
    · -- Case 1: `W` is `G`-invariant, so `A` acts by scalars `lam a` on all of `V`.
      obtain ⟨_, hsup_top⟩ := clifford_isotypic_decomposition A W V hLies
      have hsub_quot : Subsingleton (G ⧸ T) := by
        refine ⟨fun q₁ q₂ => ?_⟩
        induction q₁ using QuotientGroup.induction_on with | H g₁ =>
        induction q₂ using QuotientGroup.induction_on with | H g₂ =>
        rw [QuotientGroup.eq, hT]
        exact Subgroup.mem_top _
      have hiso_top : isotypicSubmodule A W V = ⊤ := by
        rw [← hsup_top]
        refine le_antisymm (hsup_top ▸ le_top) (iSup_le fun q => ?_)
        have hmemT : cosetRep T q ∈ T := (SetLike.ext_iff.mp hT (cosetRep T q)).mpr (Subgroup.mem_top _)
        obtain ⟨e⟩ := (mem_inertiaSubgroup A W).mp hmemT
        dsimp only
        rw [isotypicSubmodule_eq_of_iso A e V]
      have hA_scalar : ∀ a : A, V.ρ a.1 = (lam a : ℂ) • LinearMap.id := by
        intro a
        let E : Submodule ℂ V :=
          { carrier := {v : V | V.ρ a.1 v = (lam a : ℂ) • v}
            add_mem' := fun {v₁ v₂} hv₁ hv₂ => by
              change V.ρ a.1 (v₁ + v₂) = (lam a : ℂ) • (v₁ + v₂)
              rw [map_add, hv₁, hv₂, smul_add]
            zero_mem' := by simp
            smul_mem' := fun c {v} hv => by
              change V.ρ a.1 (c • v) = (lam a : ℂ) • (c • v)
              rw [map_smul, hv, smul_comm] }
        have hE_top : E = ⊤ := by
          rw [← hiso_top]
          refine le_antisymm (hiso_top ▸ le_top) (iSup_le fun f => ?_)
          rintro _ ⟨w, rfl⟩
          change (resFDRep A V).ρ a (f.hom.hom.hom w) = (lam a : ℂ) • f.hom.hom.hom w
          rw [← fdRepHom_comm_apply f a w, hlam a, LinearMap.smul_apply, LinearMap.id_apply,
            map_smul]
        refine LinearMap.ext fun v => ?_
        have hv : v ∈ E := hE_top ▸ Submodule.mem_top
        exact hv
      -- Quotient out `K = ker (V.ρ)`; the image of `A` becomes central in `G ⧸ K`.
      let K : Subgroup G := V.ρ.ker
      have hK_triv : ∀ k ∈ K, V.ρ k = 1 := fun _ hk => hk
      let Abar : Subgroup (G ⧸ K) := A.map (QuotientGroup.mk' K)
      have hAbar_cent : Abar ≤ Subgroup.center (G ⧸ K) := by
        rintro _ ⟨a, ha, rfl⟩
        rw [Subgroup.mem_center_iff]
        intro q
        induction q using QuotientGroup.induction_on with | H g =>
        change QuotientGroup.mk (s := K) (g * a) = QuotientGroup.mk (s := K) (a * g)
        rw [QuotientGroup.eq]
        change V.ρ ((g * a)⁻¹ * (a * g)) = 1
        have hcomm_eq : (g * a)⁻¹ * (a * g) = a⁻¹ * g⁻¹ * a * g := by group
        rw [hcomm_eq, map_mul, map_mul, map_mul]
        ext v
        have hinv : V.ρ g⁻¹ (V.ρ g v) = v := by
          have hm := congrArg (fun (T : Module.End ℂ V) => T v) (V.ρ.map_mul g⁻¹ g).symm
          change (V.ρ g⁻¹ * V.ρ g) v = v
          rw [hm, inv_mul_cancel, map_one]; rfl
        have hinv_a : V.ρ a⁻¹ = (lam ⟨a, ha⟩ : ℂ)⁻¹ • LinearMap.id := by
          have h1 := hA_scalar ⟨a⁻¹, A.inv_mem ha⟩
          have h2 : (⟨a⁻¹, A.inv_mem ha⟩ : A) = (⟨a, ha⟩ : A)⁻¹ := rfl
          rw [h2, map_inv, Units.val_inv_eq_inv_val] at h1
          exact h1
        change V.ρ a⁻¹ (V.ρ g⁻¹ (V.ρ a (V.ρ g v))) = v
        rw [hA_scalar ⟨a, ha⟩, hinv_a]
        simp only [LinearMap.smul_apply, LinearMap.id_apply, map_smul, hinv, smul_smul,
          mul_inv_cancel₀ (Units.ne_zero (lam ⟨a, ha⟩)), one_smul]
      let Vbar : FDRep ℂ (G ⧸ K) := descendFDRep V K hK_triv
      have : Simple Vbar := simple_descendFDRep V K hK_triv
      have hdvd1 : Module.finrank ℂ V ∣ Abar.index := by
        simpa [Vbar] using schur_finrank_dvd_index Abar hAbar_cent Vbar
      -- Show `Abar.index ∣ A.index` via `A ≤ Abar.comap (QuotientGroup.mk' K)`.
      let M : Subgroup G := Abar.comap (QuotientGroup.mk' K)
      have hAM : A ≤ M := fun a ha => ⟨a, ha, rfl⟩
      have hM_idx : M.index = Abar.index :=
        Subgroup.index_comap_of_surjective Abar (QuotientGroup.mk'_surjective K)
      have hdvd2 : Abar.index ∣ A.index := by
        rw [← hM_idx]
        exact Subgroup.index_dvd_of_le hAM
      exact hdvd1.trans hdvd2
    · -- Case 2: `T < ⊤`, so `|T| < |G|`; apply Clifford's theorem and the induction hypothesis.
      have hT_lt : Nat.card T < n := by
        rw [← hcardG]
        have hlag : T.index * Nat.card T = Nat.card G := Subgroup.index_mul_card T
        have hidx_gt : 1 < T.index := by
          have hne1 : T.index ≠ 1 := fun h1 => hT (Subgroup.index_eq_one.mp h1)
          have hpos : 0 < T.index := Nat.card_pos
          omega
        have hT_pos : 0 < Nat.card T := Nat.card_pos
        calc Nat.card T = 1 * Nat.card T := (one_mul _).symm
          _ < T.index * Nat.card T := Nat.mul_lt_mul_of_pos_right hidx_gt hT_pos
          _ = Nat.card G := hlag
      let U : FDRep ℂ T := isotypicFDRep A W V
      have hUsimp : Simple U := clifford_isotypic_simple A W V hLies
      obtain ⟨eV⟩ := clifford_isotypic_iso_indFDRep A W V hLies
      have hdimV : Module.finrank ℂ V = T.index * Module.finrank ℂ U := by
        have h1 : Module.finrank ℂ V = Module.finrank ℂ (indFDRep T U) :=
          (FDRep.isoToLinearEquiv eV).finrank_eq
        rw [h1, finrank_indFDRep]
      let A_T : Subgroup T := A.subgroupOf T
      have hAT_comm : ∀ a ∈ A_T, ∀ b ∈ A_T, a * b = b * a := fun a ha b hb =>
        Subtype.ext (hA a.1 ha b.1 hb)
      have hIH : Module.finrank ℂ U ∣ A_T.index := ih (Nat.card T) hT_lt rfl A_T hAT_comm U
      have hidx_mul : T.index * A_T.index = A.index := by
        have h1 : T.index * Nat.card T = Nat.card G := Subgroup.index_mul_card T
        have h2 : A_T.index * Nat.card A_T = Nat.card T := Subgroup.index_mul_card A_T
        have h3 : Nat.card A_T = Nat.card A :=
          Nat.card_congr (Subgroup.subgroupOfEquivOfLe (le_inertiaSubgroup A W)).toEquiv
        have h4 : A.index * Nat.card A = Nat.card G := Subgroup.index_mul_card A
        have hA_pos : 0 < Nat.card A := Nat.card_pos
        have hmul : (T.index * A_T.index) * Nat.card A = A.index * Nat.card A := by
          calc (T.index * A_T.index) * Nat.card A
              = T.index * (A_T.index * Nat.card A_T) := by rw [h3]; ring
            _ = T.index * Nat.card T := by rw [h2]
            _ = Nat.card G := h1
            _ = A.index * Nat.card A := h4.symm
        exact Nat.eq_of_mul_eq_mul_right hA_pos hmul
      rw [hdimV, ← hidx_mul]
      exact mul_dvd_mul_left T.index hIH

end ItoTheorem

/-! ## Wigner–Mackey Little-Group Classification -/

section LittleGroups

variable {G : Type*} [Group G]

/-- Semidirect product unique factorization: if `A ⊴ G`, `A ⊓ H = ⊥`, and `A ⊔ H = ⊤`, then
every `g : G` factors uniquely as `g = a * h` with `a : A` and `h : H`. -/
theorem existsUnique_mul_of_compl (A : Subgroup G) [A.Normal] (H : Subgroup G)
    (hDisj : A ⊓ H = ⊥) (hSup : A ⊔ H = ⊤) (g : G) :
    ∃! p : A × H, g = p.1.1 * p.2.1 := by
  let S : Subgroup G :=
    { carrier := {x : G | ∃ a ∈ A, ∃ h ∈ H, x = a * h}
      one_mem' := ⟨1, A.one_mem, 1, H.one_mem, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨a₁, ha₁, h₁, hh₁, rfl⟩ ⟨a₂, ha₂, h₂, hh₂, rfl⟩
        refine ⟨a₁ * (h₁ * a₂ * h₁⁻¹),
          A.mul_mem ha₁ (Subgroup.Normal.conj_mem ‹A.Normal› a₂ ha₂ h₁),
          h₁ * h₂, H.mul_mem hh₁ hh₂, by group⟩
      inv_mem' := by
        rintro _ ⟨a, ha, h, hh, rfl⟩
        refine ⟨h⁻¹ * a⁻¹ * h, by
          simpa [mul_assoc] using Subgroup.Normal.conj_mem' ‹A.Normal› a⁻¹ (A.inv_mem ha) h,
          h⁻¹, H.inv_mem hh, by group⟩ }
  have hS_top : S = ⊤ := by
    rw [eq_top_iff, ← hSup]
    refine sup_le ?_ ?_
    · intro a ha; exact ⟨a, ha, 1, H.one_mem, by simp⟩
    · intro h hh; exact ⟨1, A.one_mem, h, hh, by simp⟩
  have hgS : g ∈ S := hS_top ▸ Subgroup.mem_top g
  obtain ⟨a, ha, h, hh, hEq⟩ := hgS
  refine ⟨(⟨a, ha⟩, ⟨h, hh⟩), hEq, ?_⟩
  rintro ⟨⟨a', ha'⟩, ⟨h', hh'⟩⟩ hEq'
  have hprod : a' * h' = a * h := hEq'.symm.trans hEq
  have hcomm : a⁻¹ * a' = h * h'⁻¹ := by
    calc a⁻¹ * a' = a⁻¹ * (a' * h') * h'⁻¹ := by group
      _ = a⁻¹ * (a * h) * h'⁻¹ := by rw [hprod]
      _ = h * h'⁻¹ := by group
  have hmem : a⁻¹ * a' ∈ A ⊓ H :=
    ⟨A.mul_mem (A.inv_mem ha) ha', hcomm ▸ H.mul_mem hh (H.inv_mem hh')⟩
  have h1 : a⁻¹ * a' = 1 := (Subgroup.mem_bot.mp (hDisj ▸ hmem))
  have ha_eq : a' = a := by
    calc a' = a * (a⁻¹ * a') := by group
      _ = a * 1 := by rw [h1]
      _ = a := mul_one a
  have hh_eq : h' = h := by
    have h2 : h * h'⁻¹ = 1 := hcomm.symm.trans h1
    calc h' = (h * h'⁻¹)⁻¹ * h := by group
      _ = 1⁻¹ * h := by rw [h2]
      _ = h := by simp
  exact Prod.ext (Subtype.ext ha_eq) (Subtype.ext hh_eq)

/-- Bridge to Mathlib's `Subgroup.IsComplement'`: for a normal subgroup `A ⊴ G` and subgroup
`H ≤ G`, `A.IsComplement' H` holds if and only if `A ⊓ H = ⊥ ∧ A ⊔ H = ⊤`. -/
theorem isComplement'_iff_inf_sup (A : Subgroup G) [A.Normal] (H : Subgroup G) :
    A.IsComplement' H ↔ A ⊓ H = ⊥ ∧ A ⊔ H = ⊤ := by
  refine ⟨fun h => ⟨disjoint_iff.mp h.disjoint, h.sup_eq_top⟩, fun ⟨hDisj, hSup⟩ => ?_⟩
  refine ⟨fun p₁ p₂ hEq => ?_, fun g => ?_⟩
  · exact (existsUnique_mul_of_compl A H hDisj hSup (p₁.1.1 * p₁.2.1)).unique rfl hEq
  · obtain ⟨p, hp, _⟩ := existsUnique_mul_of_compl A H hDisj hSup g
    exact ⟨p, hp.symm⟩

/-- Conjugation action of `H` on linear characters `lam : A →* ℂˣ`:
`(ʰlam)(a) = lam(h⁻¹ a h)`. -/
def conjLinearChar (A : Subgroup G) [A.Normal] {H : Subgroup G} (h : H) (lam : A →* ℂˣ) :
    A →* ℂˣ :=
  lam.comp ((MulAut.conjNormal (H := A) h.1).symm).toMonoidHom

@[simp]
theorem conjLinearChar_apply (A : Subgroup G) [A.Normal] {H : Subgroup G} (h : H)
    (lam : A →* ℂˣ) (a : A) :
    conjLinearChar A h lam a = lam ((MulAut.conjNormal (H := A) h.1).symm a) :=
  rfl

/-- Conjugating the 1-dimensional representation `linearCharFDRep lam` by `h : H` yields the
1-dimensional representation of the conjugate character `conjLinearChar A h lam`. -/
def conjNormalFDRepLinearCharIso (A : Subgroup G) [A.Normal] {H : Subgroup G}
    (h : H) (lam : A →* ℂˣ) :
    conjNormalFDRep A h.1 (linearCharFDRep lam) ≅ linearCharFDRep (conjLinearChar A h lam) :=
  isoOfEquivariant (LinearEquiv.refl ℂ ℂ) fun _ => LinearMap.ext fun _ => rfl

/-- The **little group** `H_λ = {h ∈ H | ʰλ = λ}` stabilizing a linear character `λ : A →* ℂˣ`. -/
def littleGroup (A : Subgroup G) [A.Normal] (H : Subgroup G) (lam : A →* ℂˣ) : Subgroup H where
  carrier := {h : H | conjLinearChar A h lam = lam}
  one_mem' := by
    ext a
    change (lam ((MulAut.conjNormal (H := A) 1).symm a) : ℂ) = (lam a : ℂ)
    congr 2
    exact Subtype.ext (by rw [MulAut.conjNormal_symm_apply]; group)
  mul_mem' := fun {h₁ h₂} hh₁ hh₂ => by
    ext a
    change (lam ((MulAut.conjNormal (H := A) (h₁.1 * h₂.1)).symm a) : ℂ) = (lam a : ℂ)
    have hsplit : (MulAut.conjNormal (H := A) (h₁.1 * h₂.1)).symm a =
        (MulAut.conjNormal (H := A) h₂.1).symm ((MulAut.conjNormal (H := A) h₁.1).symm a) :=
      Subtype.ext (by simp only [MulAut.conjNormal_symm_apply]; group)
    rw [hsplit]
    have h2 : lam ((MulAut.conjNormal (H := A) h₂.1).symm ((MulAut.conjNormal (H := A) h₁.1).symm a)) =
        lam ((MulAut.conjNormal (H := A) h₁.1).symm a) :=
      congrFun (congrArg DFunLike.coe hh₂) ((MulAut.conjNormal (H := A) h₁.1).symm a)
    have h1 : lam ((MulAut.conjNormal (H := A) h₁.1).symm a) = lam a :=
      congrFun (congrArg DFunLike.coe hh₁) a
    rw [h2, h1]
  inv_mem' := fun {h} hh => by
    ext a
    change (lam ((MulAut.conjNormal (H := A) h.1⁻¹).symm a) : ℂ) = (lam a : ℂ)
    have h1 : lam ((MulAut.conjNormal (H := A) h.1).symm ((MulAut.conjNormal (H := A) h.1⁻¹).symm a)) =
        lam ((MulAut.conjNormal (H := A) h.1⁻¹).symm a) :=
      congrFun (congrArg DFunLike.coe hh) ((MulAut.conjNormal (H := A) h.1⁻¹).symm a)
    have hcancel : (MulAut.conjNormal (H := A) h.1).symm ((MulAut.conjNormal (H := A) h.1⁻¹).symm a) = a :=
      Subtype.ext (by simp only [MulAut.conjNormal_symm_apply]; group)
    rw [hcancel] at h1
    exact congrArg Units.val h1.symm

@[simp]
theorem mem_littleGroup (A : Subgroup G) [A.Normal] (H : Subgroup G) (lam : A →* ℂˣ) {h : H} :
    h ∈ littleGroup A H lam ↔ conjLinearChar A h lam = lam :=
  Iff.rfl

/-- The inertia subgroup `T_λ = I_G(λ)` of the linear character `λ : A →* ℂˣ`. -/
abbrev littleInertiaSubgroup (A : Subgroup G) [A.Normal] (lam : A →* ℂˣ) : Subgroup G :=
  inertiaSubgroup A (linearCharFDRep lam)

/-- Characterization of `T_λ` in terms of the semidirect decomposition `G = A · H`:
`a * h ∈ T_λ ↔ h ∈ H_λ`. -/
theorem mul_mem_littleInertiaSubgroup_iff (A : Subgroup G) [A.Normal] (H : Subgroup G)
    (lam : A →* ℂˣ) (a : A) (h : H) :
    a.1 * h.1 ∈ littleInertiaSubgroup A lam ↔ h ∈ littleGroup A H lam := by
  have ha : a.1 ∈ littleInertiaSubgroup A lam := le_inertiaSubgroup A (linearCharFDRep lam) a.2
  rw [Subgroup.mul_mem_cancel_left _ ha, mem_inertiaSubgroup, mem_littleGroup]
  have eConj := conjNormalFDRepLinearCharIso A h lam
  constructor
  · rintro ⟨e⟩
    exact (nonempty_iso_linearCharFDRep_iff _ _).mp ⟨eConj.symm ≪≫ e⟩
  · intro heq
    exact ⟨eConj ≪≫ ((nonempty_iso_linearCharFDRep_iff _ _).mpr heq).some⟩

/-- The `A`-component of `g : G` in the semidirect product `G = A · H`. -/
def semidirectFst (A : Subgroup G) [A.Normal] (H : Subgroup G)
    (hDisj : A ⊓ H = ⊥) (hSup : A ⊔ H = ⊤) (g : G) : A :=
  (Classical.choose (existsUnique_mul_of_compl A H hDisj hSup g)).1

/-- The `H`-component of `g : G` in the semidirect product `G = A · H`. -/
def semidirectSnd (A : Subgroup G) [A.Normal] (H : Subgroup G)
    (hDisj : A ⊓ H = ⊥) (hSup : A ⊔ H = ⊤) (g : G) : H :=
  (Classical.choose (existsUnique_mul_of_compl A H hDisj hSup g)).2

theorem semidirect_mul (A : Subgroup G) [A.Normal] (H : Subgroup G)
    (hDisj : A ⊓ H = ⊥) (hSup : A ⊔ H = ⊤) (g : G) :
    (semidirectFst A H hDisj hSup g).1 * (semidirectSnd A H hDisj hSup g).1 = g :=
  (Classical.choose_spec (existsUnique_mul_of_compl A H hDisj hSup g)).1.symm

theorem semidirect_unique (A : Subgroup G) [A.Normal] (H : Subgroup G)
    (hDisj : A ⊓ H = ⊥) (hSup : A ⊔ H = ⊤) {g : G} {a : A} {h : H}
    (hg : g = a.1 * h.1) :
    semidirectFst A H hDisj hSup g = a ∧ semidirectSnd A H hDisj hSup g = h := by
  have huniq := (Classical.choose_spec (existsUnique_mul_of_compl A H hDisj hSup g)).2 (a, h) hg
  exact ⟨congrArg Prod.fst huniq.symm, congrArg Prod.snd huniq.symm⟩

/-- The canonical projection homomorphism `T_λ →* H_λ` sending `a * h ↦ h`. -/
def littleGroupProj (A : Subgroup G) [A.Normal] (H : Subgroup G)
    (hDisj : A ⊓ H = ⊥) (hSup : A ⊔ H = ⊤) (lam : A →* ℂˣ) :
    littleInertiaSubgroup A lam →* littleGroup A H lam where
  toFun t :=
    ⟨semidirectSnd A H hDisj hSup t.1,
      (mul_mem_littleInertiaSubgroup_iff A H lam
        (semidirectFst A H hDisj hSup t.1) (semidirectSnd A H hDisj hSup t.1)).mp
        (by rw [semidirect_mul]; exact t.2)⟩
  map_one' := Subtype.ext (semidirect_unique A H hDisj hSup (a := 1) (h := 1) (by simp)).2
  map_mul' t₁ t₂ := by
    apply Subtype.ext
    let a₁ := semidirectFst A H hDisj hSup t₁.1
    let h₁ := semidirectSnd A H hDisj hSup t₁.1
    let a₂ := semidirectFst A H hDisj hSup t₂.1
    let h₂ := semidirectSnd A H hDisj hSup t₂.1
    have hprod : (t₁ * t₂).1 =
        (a₁ * ⟨h₁.1 * a₂.1 * h₁.1⁻¹, Subgroup.Normal.conj_mem ‹A.Normal› a₂.1 a₂.2 h₁.1⟩).1 *
        (h₁ * h₂).1 := by
      change t₁.1 * t₂.1 = a₁.1 * (h₁.1 * a₂.1 * h₁.1⁻¹) * (h₁.1 * h₂.1)
      rw [← semidirect_mul A H hDisj hSup t₁.1, ← semidirect_mul A H hDisj hSup t₂.1]
      dsimp only [a₁, h₁, a₂, h₂]
      group
    exact (semidirect_unique A H hDisj hSup hprod).2

theorem littleGroupProj_apply_mul (A : Subgroup G) [A.Normal] (H : Subgroup G)
    (hDisj : A ⊓ H = ⊥) (hSup : A ⊔ H = ⊤) (lam : A →* ℂˣ)
    (a : A) (h : littleGroup A H lam) :
    littleGroupProj A H hDisj hSup lam
      ⟨a.1 * h.1.1, (mul_mem_littleInertiaSubgroup_iff A H lam a h.1).mpr h.2⟩ = h := by
  apply Subtype.ext
  exact (semidirect_unique A H hDisj hSup (a := a) (h := h.1) rfl).2

/-- The canonical 1-dimensional extension `λ̃ : T_λ →* ℂˣ` defined by `λ̃(a * h) = λ(a)`
(Serre §8.2). -/
def extLinearChar (A : Subgroup G) [A.Normal] (H : Subgroup G)
    (hDisj : A ⊓ H = ⊥) (hSup : A ⊔ H = ⊤) (lam : A →* ℂˣ) :
    littleInertiaSubgroup A lam →* ℂˣ where
  toFun t := lam (semidirectFst A H hDisj hSup t.1)
  map_one' := by
    rw [(semidirect_unique A H hDisj hSup (a := 1) (h := 1) (by simp)).1, map_one]
  map_mul' t₁ t₂ := by
    let a₁ := semidirectFst A H hDisj hSup t₁.1
    let h₁ := semidirectSnd A H hDisj hSup t₁.1
    let a₂ := semidirectFst A H hDisj hSup t₂.1
    let h₂ := semidirectSnd A H hDisj hSup t₂.1
    let a₂' : A := ⟨h₁.1 * a₂.1 * h₁.1⁻¹, Subgroup.Normal.conj_mem ‹A.Normal› a₂.1 a₂.2 h₁.1⟩
    have hprod : (t₁ * t₂).1 = (a₁ * a₂').1 * (h₁ * h₂).1 := by
      change t₁.1 * t₂.1 = a₁.1 * (h₁.1 * a₂.1 * h₁.1⁻¹) * (h₁.1 * h₂.1)
      rw [← semidirect_mul A H hDisj hSup t₁.1, ← semidirect_mul A H hDisj hSup t₂.1]
      dsimp only [a₁, h₁, a₂, h₂]
      group
    rw [(semidirect_unique A H hDisj hSup hprod).1, map_mul]
    congr 1
    have hh₁ : h₁ ∈ littleGroup A H lam :=
      (mul_mem_littleInertiaSubgroup_iff A H lam a₁ h₁).mp
        (by rw [semidirect_mul]; exact t₁.2)
    have hinv : h₁⁻¹ ∈ littleGroup A H lam := (littleGroup A H lam).inv_mem hh₁
    have hconj : (MulAut.conjNormal (H := A) h₁⁻¹.1).symm a₂ = a₂' :=
      Subtype.ext (by simp only [a₂', MulAut.conjNormal_symm_apply, Subgroup.coe_inv]; group)
    have hlam_eq : lam ((MulAut.conjNormal (H := A) h₁⁻¹.1).symm a₂) = lam a₂ :=
      congrFun (congrArg DFunLike.coe hinv) a₂
    rw [← hconj, hlam_eq]

theorem extLinearChar_apply_mul (A : Subgroup G) [A.Normal] (H : Subgroup G)
    (hDisj : A ⊓ H = ⊥) (hSup : A ⊔ H = ⊤) (lam : A →* ℂˣ)
    (a : A) (h : littleGroup A H lam) :
    extLinearChar A H hDisj hSup lam
      ⟨a.1 * h.1.1, (mul_mem_littleInertiaSubgroup_iff A H lam a h.1).mpr h.2⟩ = lam a := by
  change lam (semidirectFst A H hDisj hSup (a.1 * h.1.1)) = lam a
  rw [(semidirect_unique A H hDisj hSup (a := a) (h := h.1) rfl).1]

/-- Product bijection `A × H_λ ≃ T_λ`, `(a, h) ↦ a * h`. -/
def littleInertiaEquivProd (A : Subgroup G) [A.Normal] (H : Subgroup G)
    (hDisj : A ⊓ H = ⊥) (hSup : A ⊔ H = ⊤) (lam : A →* ℂˣ) :
    A × littleGroup A H lam ≃ littleInertiaSubgroup A lam where
  toFun p := ⟨p.1.1 * p.2.1.1, (mul_mem_littleInertiaSubgroup_iff A H lam p.1 p.2.1).mpr p.2.2⟩
  invFun t := (semidirectFst A H hDisj hSup t.1, littleGroupProj A H hDisj hSup lam t)
  left_inv p := Prod.ext
    (semidirect_unique A H hDisj hSup (a := p.1) (h := p.2.1) rfl).1
    (littleGroupProj_apply_mul A H hDisj hSup lam p.1 p.2)
  right_inv t := by apply Subtype.ext; exact semidirect_mul A H hDisj hSup t.1

/-- The representation `λ̃ ⊗ Inf(ρ)` on `T_λ = A · H_λ`. -/
def littleGroupInertiaRep (A : Subgroup G) [A.Normal] (H : Subgroup G)
    (hDisj : A ⊓ H = ⊥) (hSup : A ⊔ H = ⊤)
    (lam : A →* ℂˣ) (ρ : FDRep ℂ (littleGroup A H lam)) :
    FDRep ℂ (littleInertiaSubgroup A lam) :=
  linearCharFDRep (extLinearChar A H hDisj hSup lam) ⊗
    pullbackFDRep (littleGroupProj A H hDisj hSup lam) ρ

theorem character_littleGroupInertiaRep (A : Subgroup G) [A.Normal] (H : Subgroup G)
    (hDisj : A ⊓ H = ⊥) (hSup : A ⊔ H = ⊤)
    (lam : A →* ℂˣ) (ρ : FDRep ℂ (littleGroup A H lam))
    (a : A) (h : littleGroup A H lam) :
    (littleGroupInertiaRep A H hDisj hSup lam ρ).character
      ⟨a.1 * h.1.1, (mul_mem_littleInertiaSubgroup_iff A H lam a h.1).mpr h.2⟩ =
      (lam a : ℂ) * ρ.character h := by
  unfold littleGroupInertiaRep
  rw [FDRep.char_tensor, Pi.mul_apply, character_linearCharFDRep, character_pullbackFDRep,
    extLinearChar_apply_mul, littleGroupProj_apply_mul]

/-- The Wigner–Mackey induced representation `θ_{λ, ρ} = Ind_{T_λ}^G (λ̃ ⊗ Inf(ρ))`
(Serre §8.2 Prop. 25). -/
def littleGroupIndRep [Finite G] (A : Subgroup G) [A.Normal] (H : Subgroup G)
    (hDisj : A ⊓ H = ⊥) (hSup : A ⊔ H = ⊤)
    (lam : A →* ℂˣ) (ρ : FDRep ℂ (littleGroup A H lam)) : FDRep ℂ G :=
  indFDRep (littleInertiaSubgroup A lam) (littleGroupInertiaRep A H hDisj hSup lam ρ)

/-- Helper: `λ̃ ⊗ Inf(ρ)` is simple whenever `ρ` is simple, and lies over `λ`. -/
theorem simple_and_liesOver_littleGroupInertiaRep [Fintype G] (A : Subgroup G) [A.Normal]
    (H : Subgroup G) (hDisj : A ⊓ H = ⊥) (hSup : A ⊔ H = ⊤)
    (lam : A →* ℂˣ) (ρ : FDRep ℂ (littleGroup A H lam)) [Simple ρ] :
    Simple (littleGroupInertiaRep A H hDisj hSup lam ρ) ∧
    LiesOver (A.subgroupOf (littleInertiaSubgroup A lam))
      (transportToSubgroupOf (le_inertiaSubgroup A (linearCharFDRep lam)) (linearCharFDRep lam))
      (littleGroupInertiaRep A H hDisj hSup lam ρ) := by
  let T := littleInertiaSubgroup A lam
  let U := littleGroupInertiaRep A H hDisj hSup lam ρ
  have : Fintype T := Fintype.ofFinite T
  have : Fintype A := Fintype.ofFinite A
  have : Fintype (littleGroup A H lam) := Fintype.ofFinite _
  have hunit : ∀ a : A, (lam a : ℂ) * star (lam a : ℂ) = 1 := by
    intro a
    have hst := star_character_eq_character_inv (linearCharFDRep lam) a
    simp only [character_linearCharFDRep, map_inv, Units.val_inv_eq_inv_val] at hst
    rw [hst, mul_inv_cancel₀ (Units.ne_zero (lam a))]
  have hUsimp : Simple U := by
    rw [simple_iff_charInner_self_eq_one]
    unfold charInner
    let e := littleInertiaEquivProd A H hDisj hSup lam
    rw [← Nat.card_congr e, Nat.card_prod, Nat.cast_mul, mul_inv]
    rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type]
    have hterm : ∀ (a : A) (h : littleGroup A H lam),
        U.character (e (a, h)) * star (U.character (e (a, h))) =
          ρ.character h * star (ρ.character h) := by
      intro a h
      change U.character ⟨a.1 * h.1.1, _⟩ * star (U.character ⟨a.1 * h.1.1, _⟩) = _
      rw [character_littleGroupInertiaRep, star_mul']
      calc _
          = ((lam a : ℂ) * star (lam a : ℂ)) * (ρ.character h * star (ρ.character h)) := by ring
        _ = 1 * (ρ.character h * star (ρ.character h)) := by rw [hunit a]
        _ = ρ.character h * star (ρ.character h) := one_mul _
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
    have hA_ne : (Nat.card A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.card_pos (α := A)).ne'
    have hρ1 : (Nat.card (littleGroup A H lam) : ℂ)⁻¹ *
        ∑ h : littleGroup A H lam, ρ.character h * star (ρ.character h) = 1 :=
      charInner_self_of_simple ρ
    calc (Nat.card A : ℂ)⁻¹ * (Nat.card (littleGroup A H lam) : ℂ)⁻¹ *
          ((Nat.card A : ℂ) * ∑ h : littleGroup A H lam, ρ.character h * star (ρ.character h))
        = ((Nat.card A : ℂ)⁻¹ * (Nat.card A : ℂ)) *
          ((Nat.card (littleGroup A H lam) : ℂ)⁻¹ *
            ∑ h : littleGroup A H lam, ρ.character h * star (ρ.character h)) := by ring
      _ = 1 * 1 := by rw [inv_mul_cancel₀ hA_ne, hρ1]
      _ = 1 := one_mul 1
  have hULies : LiesOver (A.subgroupOf T)
      (transportToSubgroupOf (le_inertiaSubgroup A (linearCharFDRep lam)) (linearCharFDRep lam)) U := by
    have : Fintype (A.subgroupOf T) := Fintype.ofFinite _
    rw [liesOver_iff_charInner_ne_zero]
    unfold charInner
    have hsum : ∀ x : A.subgroupOf T,
        resClassFun (A.subgroupOf T) U.character x *
          star ((transportToSubgroupOf (le_inertiaSubgroup A (linearCharFDRep lam))
            (linearCharFDRep lam)).character x) = (Module.finrank ℂ ρ : ℂ) := by
      intro x
      let a : A := Subgroup.subgroupOfEquivOfLe (le_inertiaSubgroup A (linearCharFDRep lam)) x
      have hx : x.1 = ⟨a.1 * (1 : littleGroup A H lam).1.1,
          (mul_mem_littleInertiaSubgroup_iff A H lam a 1).mpr (littleGroup A H lam).one_mem⟩ :=
        Subtype.ext (by simp [a, Subgroup.subgroupOfEquivOfLe])
      change U.character x.1 *
        star ((pullbackFDRep (Subgroup.subgroupOfEquivOfLe (le_inertiaSubgroup A (linearCharFDRep lam))).toMonoidHom
          (linearCharFDRep lam)).character x) = _
      rw [character_pullbackFDRep, character_linearCharFDRep]
      rw [hx, character_littleGroupInertiaRep, FDRep.char_one]
      calc (lam a : ℂ) * (Module.finrank ℂ ρ : ℂ) * star (lam a : ℂ)
          = ((lam a : ℂ) * star (lam a : ℂ)) * (Module.finrank ℂ ρ : ℂ) := by ring
        _ = 1 * (Module.finrank ℂ ρ : ℂ) := by rw [hunit a]
        _ = (Module.finrank ℂ ρ : ℂ) := one_mul _
    simp_rw [hsum]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
      ← mul_assoc, inv_mul_cancel₀ (a := (Nat.card (A.subgroupOf T) : ℂ))
        (Nat.cast_ne_zero.mpr (Nat.card_pos (α := A.subgroupOf T)).ne'), one_mul]
    exact Nat.cast_ne_zero.mpr (finrank_pos_of_simple ρ).ne'
  exact ⟨hUsimp, hULies⟩

/-- **Wigner–Mackey Little-Group Classification (Part 1: Irreducibility)** (Serre §8.2 Prop. 25):
for every linear character `λ : A →* ℂˣ` and every simple `ρ : FDRep ℂ H_λ`,
`θ_{λ, ρ} = Ind_{T_λ}^G (λ̃ ⊗ Inf(ρ))` is simple. -/
theorem simple_littleGroupIndRep [Fintype G] (A : Subgroup G) [A.Normal] (H : Subgroup G)
    (hDisj : A ⊓ H = ⊥) (hSup : A ⊔ H = ⊤)
    (lam : A →* ℂˣ) (ρ : FDRep ℂ (littleGroup A H lam)) [Simple ρ] :
    Simple (littleGroupIndRep A H hDisj hSup lam ρ) := by
  obtain ⟨hUsimp, hULies⟩ := simple_and_liesOver_littleGroupInertiaRep A H hDisj hSup lam ρ
  exact clifford_correspondence_simple A (linearCharFDRep lam)
    (littleGroupInertiaRep A H hDisj hSup lam ρ) hULies

/-- **Wigner–Mackey Little-Group Classification (Part 2: Completeness)** (Serre §8.2 Prop. 25):
every simple `V : FDRep ℂ G` is isomorphic to `θ_{λ, ρ}` for some linear character `λ : A →* ℂˣ`
and some simple `ρ : FDRep ℂ H_λ`. -/
theorem exists_iso_littleGroupIndRep [Fintype G] (A : Subgroup G) [A.Normal]
    (hA : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a) (H : Subgroup G)
    (hDisj : A ⊓ H = ⊥) (hSup : A ⊔ H = ⊤)
    (V : FDRep ℂ G) [Simple V] :
    ∃ (lam : A →* ℂˣ) (ρ : FDRep ℂ (littleGroup A H lam)),
      Simple ρ ∧ Nonempty (V ≅ littleGroupIndRep A H hDisj hSup lam ρ) := by
  have : Nontrivial (resFDRep A V) := nontrivial_of_simple V
  obtain ⟨W, hWsimp, hWpos⟩ := exists_simple_constituent (resFDRep A V)
  have hAcomm : ∀ a b : A, a * b = b * a := fun a b => Subtype.ext (hA a.1 a.2 b.1 b.2)
  obtain ⟨lam, _, _, ⟨eW⟩⟩ := exists_linearChar_of_simple_comm hAcomm W
  have hLies : LiesOver A (linearCharFDRep lam) V := liesOver_of_iso_left eW hWpos
  obtain ⟨U, hUsimp, hULies, ⟨eInd⟩⟩ :=
    clifford_correspondence_surjective A (linearCharFDRep lam) V hLies
  -- `A_T` acts on `U` by scalars `lam a`.
  let T := littleInertiaSubgroup A lam
  let A_T := A.subgroupOf T
  let W_T := transportToSubgroupOf (le_inertiaSubgroup A (linearCharFDRep lam)) (linearCharFDRep lam)
  have : Fintype T := Fintype.ofFinite T
  have : Fintype A := Fintype.ofFinite A
  have : Fintype (littleGroup A H lam) := Fintype.ofFinite _
  have : Simple W_T := simple_transportToSubgroupOf _ (linearCharFDRep lam)
  have hI_top : inertiaSubgroup A_T W_T = ⊤ := by
    rw [eq_top_iff]
    intro t _
    rw [mem_inertiaSubgroup]
    obtain ⟨e⟩ := (mem_inertiaSubgroup A (linearCharFDRep lam)).mp t.2
    let eLin : (conjNormalFDRep A_T t W_T : Type) ≃ₗ[ℂ] (W_T : Type) :=
      FDRep.isoToLinearEquiv (G := A)
        (V := conjNormalFDRep A t.1 (linearCharFDRep lam)) (W := linearCharFDRep lam) e
    refine ⟨isoOfEquivariant eLin fun a => LinearMap.ext fun w => ?_⟩
    have hconj : Subgroup.subgroupOfEquivOfLe (le_inertiaSubgroup A (linearCharFDRep lam))
        ((MulAut.conjNormal (H := A_T) t).symm a) =
        (MulAut.conjNormal (H := A) t.1).symm
          (Subgroup.subgroupOfEquivOfLe (le_inertiaSubgroup A (linearCharFDRep lam)) a) :=
      Subtype.ext (by simp only [Subgroup.subgroupOfEquivOfLe, MulEquiv.coe_mk, Equiv.coe_fn_mk,
        MulAut.conjNormal_symm_apply, Subgroup.coe_mul, Subgroup.coe_inv])
    change e.hom.hom.hom
        ((linearCharFDRep lam).ρ (Subgroup.subgroupOfEquivOfLe (le_inertiaSubgroup A (linearCharFDRep lam))
          ((MulAut.conjNormal (H := A_T) t).symm a)) w) =
      (linearCharFDRep lam).ρ (Subgroup.subgroupOfEquivOfLe (le_inertiaSubgroup A (linearCharFDRep lam)) a)
        (e.hom.hom.hom w)
    rw [hconj]
    exact fdRepHom_comm_apply e.hom
      (Subgroup.subgroupOfEquivOfLe (le_inertiaSubgroup A (linearCharFDRep lam)) a) w
  have hiso_top : isotypicSubmodule A_T W_T U = ⊤ := by
    obtain ⟨_, hsup_top⟩ := clifford_isotypic_decomposition A_T W_T U hULies
    rw [← hsup_top]
    refine le_antisymm (hsup_top ▸ le_top) (iSup_le fun q => ?_)
    have hmem : cosetRep (inertiaSubgroup A_T W_T) q ∈ inertiaSubgroup A_T W_T :=
      (SetLike.ext_iff.mp hI_top (cosetRep (inertiaSubgroup A_T W_T) q)).mpr (Subgroup.mem_top _)
    obtain ⟨e⟩ := (mem_inertiaSubgroup A_T W_T).mp hmem
    dsimp only
    rw [isotypicSubmodule_eq_of_iso A_T e U]
  have hU_scalar : ∀ a : A,
      U.ρ ⟨a.1, le_inertiaSubgroup A (linearCharFDRep lam) a.2⟩ = (lam a : ℂ) • LinearMap.id := by
    intro a
    let aT : A_T := ⟨⟨a.1, le_inertiaSubgroup A (linearCharFDRep lam) a.2⟩, a.2⟩
    let E : Submodule ℂ U :=
      { carrier := {u : U | U.ρ aT.1 u = (lam a : ℂ) • u}
        add_mem' := fun {u₁ u₂} hu₁ hu₂ => by
          change U.ρ aT.1 (u₁ + u₂) = (lam a : ℂ) • (u₁ + u₂)
          rw [map_add, hu₁, hu₂, smul_add]
        zero_mem' := by simp
        smul_mem' := fun c {u} hu => by
          change U.ρ aT.1 (c • u) = (lam a : ℂ) • (c • u)
          rw [map_smul, hu, smul_comm] }
    have hE_top : E = ⊤ := by
      rw [← hiso_top]
      refine le_antisymm (hiso_top ▸ le_top) (iSup_le fun f => ?_)
      rintro _ ⟨w, rfl⟩
      change (resFDRep A_T U).ρ aT (f.hom.hom.hom w) = (lam a : ℂ) • f.hom.hom.hom w
      rw [← fdRepHom_comm_apply f aT w]
      have hWa : W_T.ρ aT w = (lam a : ℂ) • w := by
        have haT : Subgroup.subgroupOfEquivOfLe (le_inertiaSubgroup A (linearCharFDRep lam)) aT = a :=
          Subtype.ext rfl
        change (linearCharFDRep lam).ρ (Subgroup.subgroupOfEquivOfLe _ aT) w = (lam a : ℂ) • w
        rw [haT]
        rfl
      rw [hWa, map_smul]
    refine LinearMap.ext fun u => ?_
    have hu : u ∈ E := hE_top ▸ Submodule.mem_top
    exact hu
  -- Restrict `U` to `H_λ ≤ T_λ` via the inclusion `H_λ →* T_λ`.
  let inclH : littleGroup A H lam →* T :=
    { toFun := fun h =>
        ⟨h.1.1, by
          have hmem := (mul_mem_littleInertiaSubgroup_iff A H lam 1 h.1).mpr h.2
          rw [Subgroup.coe_one, one_mul] at hmem
          exact hmem⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  let ρ : FDRep ℂ (littleGroup A H lam) := pullbackFDRep inclH U
  have hchar_eq : (littleGroupInertiaRep A H hDisj hSup lam ρ).character = U.character := by
    ext t
    let a := semidirectFst A H hDisj hSup t.1
    let h := littleGroupProj A H hDisj hSup lam t
    have ht : t = ⟨a.1 * h.1.1, (mul_mem_littleInertiaSubgroup_iff A H lam a h.1).mpr h.2⟩ := by
      apply Subtype.ext
      exact (semidirect_mul A H hDisj hSup t.1).symm
    rw [ht, character_littleGroupInertiaRep]
    have hsplit : (⟨a.1 * h.1.1, (mul_mem_littleInertiaSubgroup_iff A H lam a h.1).mpr h.2⟩ : T) =
        ⟨a.1, le_inertiaSubgroup A (linearCharFDRep lam) a.2⟩ * inclH h :=
      Subtype.ext rfl
    rw [hsplit]
    change (lam a : ℂ) * LinearMap.trace ℂ U (U.ρ (inclH h)) =
      LinearMap.trace ℂ U (U.ρ (⟨a.1, _⟩ * inclH h))
    rw [map_mul]
    change (lam a : ℂ) * LinearMap.trace ℂ U (U.ρ (inclH h)) =
      LinearMap.trace ℂ U ((U.ρ ⟨a.1, _⟩).comp (U.ρ (inclH h)))
    rw [hU_scalar a, LinearMap.smul_comp, LinearMap.id_comp, map_smul, smul_eq_mul]
  have hunit : ∀ a : A, (lam a : ℂ) * star (lam a : ℂ) = 1 := by
    intro a
    have hst := star_character_eq_character_inv (linearCharFDRep lam) a
    simp only [character_linearCharFDRep, map_inv, Units.val_inv_eq_inv_val] at hst
    rw [hst, mul_inv_cancel₀ (Units.ne_zero (lam a))]
  have hρ_simp : Simple ρ := by
    rw [simple_iff_charInner_self_eq_one]
    have hU1 : charInner U.character U.character = 1 := charInner_self_of_simple U
    rw [← hchar_eq] at hU1
    unfold charInner at hU1 ⊢
    let e := littleInertiaEquivProd A H hDisj hSup lam
    rw [← Nat.card_congr e, Nat.card_prod, Nat.cast_mul, mul_inv,
      ← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type] at hU1
    have hterm : ∀ (a : A) (h : littleGroup A H lam),
        (littleGroupInertiaRep A H hDisj hSup lam ρ).character (e (a, h)) *
          star ((littleGroupInertiaRep A H hDisj hSup lam ρ).character (e (a, h))) =
        ρ.character h * star (ρ.character h) := by
      intro a h
      change (littleGroupInertiaRep A H hDisj hSup lam ρ).character ⟨a.1 * h.1.1, _⟩ *
        star ((littleGroupInertiaRep A H hDisj hSup lam ρ).character ⟨a.1 * h.1.1, _⟩) = _
      rw [character_littleGroupInertiaRep, star_mul']
      calc _
          = ((lam a : ℂ) * star (lam a : ℂ)) * (ρ.character h * star (ρ.character h)) := by ring
        _ = 1 * (ρ.character h * star (ρ.character h)) := by rw [hunit a]
        _ = ρ.character h * star (ρ.character h) := one_mul _
    simp_rw [hterm] at hU1
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card] at hU1
    have hA_ne : (Nat.card A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.card_pos (α := A)).ne'
    calc (Nat.card (littleGroup A H lam) : ℂ)⁻¹ *
          ∑ h : littleGroup A H lam, ρ.character h * star (ρ.character h)
        = ((Nat.card A : ℂ)⁻¹ * (Nat.card A : ℂ)) *
          ((Nat.card (littleGroup A H lam) : ℂ)⁻¹ *
            ∑ h : littleGroup A H lam, ρ.character h * star (ρ.character h)) := by
            rw [inv_mul_cancel₀ hA_ne, one_mul]
      _ = (Nat.card A : ℂ)⁻¹ * (Nat.card (littleGroup A H lam) : ℂ)⁻¹ *
          ((Nat.card A : ℂ) * ∑ h : littleGroup A H lam, ρ.character h * star (ρ.character h)) := by
            ring
      _ = 1 := hU1
  obtain ⟨eU⟩ := nonempty_iso_of_character_eq hchar_eq
  exact ⟨lam, ρ, hρ_simp, ⟨eInd.symm ≪≫ indFDRepIso T eU.symm⟩⟩

/-- **Wigner–Mackey Little-Group Classification (Part 3: Same `H`-Orbit Criterion)**
(Serre §8.2 Prop. 25):
if `θ_{λ, ρ} ≅ θ_{λ', ρ'}` for simple `ρ, ρ'`, then `λ` and `λ'` lie in the same `H`-orbit. -/
theorem exists_conjLinearChar_eq_of_iso_littleGroupIndRep [Fintype G]
    (A : Subgroup G) [A.Normal] (H : Subgroup G)
    (hDisj : A ⊓ H = ⊥) (hSup : A ⊔ H = ⊤)
    {lam lam' : A →* ℂˣ}
    {ρ : FDRep ℂ (littleGroup A H lam)} {ρ' : FDRep ℂ (littleGroup A H lam')}
    [Simple ρ] [Simple ρ']
    (hiso : Nonempty (littleGroupIndRep A H hDisj hSup lam ρ ≅
      littleGroupIndRep A H hDisj hSup lam' ρ')) :
    ∃ h : H, conjLinearChar A h lam = lam' := by
  obtain ⟨hUsimp, hULies⟩ := simple_and_liesOver_littleGroupInertiaRep A H hDisj hSup lam ρ
  obtain ⟨hU'simp, hU'Lies⟩ := simple_and_liesOver_littleGroupInertiaRep A H hDisj hSup lam' ρ'
  have hVsimp : Simple (littleGroupIndRep A H hDisj hSup lam ρ) :=
    simple_littleGroupIndRep A H hDisj hSup lam ρ
  have hLies1 : LiesOver A (linearCharFDRep lam) (littleGroupIndRep A H hDisj hSup lam ρ) :=
    clifford_correspondence_liesOver A (linearCharFDRep lam) _ hULies
  have hLies2' : LiesOver A (linearCharFDRep lam') (littleGroupIndRep A H hDisj hSup lam' ρ') :=
    clifford_correspondence_liesOver A (linearCharFDRep lam') _ hU'Lies
  obtain ⟨e⟩ := hiso
  have hLies2 : LiesOver A (linearCharFDRep lam') (littleGroupIndRep A H hDisj hSup lam ρ) :=
    liesOver_of_iso_right e.symm hLies2'
  obtain ⟨g, ⟨eg⟩⟩ := clifford_constituents_conjugate A (linearCharFDRep lam)
    (littleGroupIndRep A H hDisj hSup lam ρ) hLies1 (linearCharFDRep lam') hLies2
  let a := semidirectFst A H hDisj hSup g
  let h := semidirectSnd A H hDisj hSup g
  have hg : g = a.1 * h.1 := (semidirect_mul A H hDisj hSup g).symm
  have eah : conjNormalFDRep A g (linearCharFDRep lam) ≅
      conjNormalFDRep A h.1 (linearCharFDRep lam) := by
    have e1 : conjNormalFDRep A (a.1 * h.1) (linearCharFDRep lam) ≅
        conjNormalFDRep A a.1 (conjNormalFDRep A h.1 (linearCharFDRep lam)) :=
      conjNormalFDRepMulIso A a.1 h.1 (linearCharFDRep lam)
    have e2 := conjNormalFDRepMemIso A a (conjNormalFDRep A h.1 (linearCharFDRep lam))
    exact (by simpa [hg] using e1 ≪≫ e2)
  refine ⟨h, (nonempty_iso_linearCharFDRep_iff (conjLinearChar A h lam) lam').mp ?_⟩
  exact ⟨(conjNormalFDRepLinearCharIso A h lam).symm ≪≫ eah.symm ≪≫ eg⟩

/-- **Wigner–Mackey Little-Group Classification (Part 4: Uniqueness for Fixed `λ`)**
(Serre §8.2 Prop. 25):
for a fixed linear character `λ : A →* ℂˣ` and simple `ρ, ρ' : FDRep ℂ H_λ`,
`θ_{λ, ρ} ≅ θ_{λ, ρ'} ↔ ρ ≅ ρ'`. -/
theorem nonempty_iso_littleGroupIndRep_same_iff [Fintype G]
    (A : Subgroup G) [A.Normal] (H : Subgroup G)
    (hDisj : A ⊓ H = ⊥) (hSup : A ⊔ H = ⊤)
    (lam : A →* ℂˣ)
    (ρ ρ' : FDRep ℂ (littleGroup A H lam)) [Simple ρ] [Simple ρ'] :
    Nonempty (littleGroupIndRep A H hDisj hSup lam ρ ≅
      littleGroupIndRep A H hDisj hSup lam ρ') ↔ Nonempty (ρ ≅ ρ') := by
  have : Fintype (littleGroup A H lam) := Fintype.ofFinite _
  constructor
  · intro hiso
    obtain ⟨hUsimp, hULies⟩ := simple_and_liesOver_littleGroupInertiaRep A H hDisj hSup lam ρ
    obtain ⟨hU'simp, hU'Lies⟩ := simple_and_liesOver_littleGroupInertiaRep A H hDisj hSup lam ρ'
    obtain ⟨eU⟩ := clifford_correspondence_injective A (linearCharFDRep lam)
      (littleGroupInertiaRep A H hDisj hSup lam ρ)
      (littleGroupInertiaRep A H hDisj hSup lam ρ') hULies hU'Lies hiso
    refine nonempty_iso_of_character_eq ?_
    ext h
    have hchar := congrFun (FDRep.char_iso eU)
      ⟨(1 : A).1 * h.1.1, (mul_mem_littleInertiaSubgroup_iff A H lam 1 h.1).mpr h.2⟩
    rw [character_littleGroupInertiaRep, character_littleGroupInertiaRep, map_one,
      Units.val_one, one_mul, one_mul] at hchar
    exact hchar
  · rintro ⟨e⟩
    have eU : littleGroupInertiaRep A H hDisj hSup lam ρ ≅
        littleGroupInertiaRep A H hDisj hSup lam ρ' := by
      have : Fintype (littleInertiaSubgroup A lam) := Fintype.ofFinite _
      exact Classical.choice (nonempty_iso_of_character_eq (by
        ext t
        let a := semidirectFst A H hDisj hSup t.1
        let h := littleGroupProj A H hDisj hSup lam t
        have ht : t = ⟨a.1 * h.1.1, (mul_mem_littleInertiaSubgroup_iff A H lam a h.1).mpr h.2⟩ := by
          apply Subtype.ext
          exact (semidirect_mul A H hDisj hSup t.1).symm
        rw [ht, character_littleGroupInertiaRep, character_littleGroupInertiaRep, FDRep.char_iso e]))
    exact ⟨indFDRepIso (littleInertiaSubgroup A lam) eU⟩

/-- Conjugation isomorphism `H_{λ'} ≃* H_λ` induced by `h : H` satisfying `ʰλ = λ'`:
`k ↦ h⁻¹ k h`. -/
def conjLittleGroupEquiv (A : Subgroup G) [A.Normal] (H : Subgroup G)
    {lam lam' : A →* ℂˣ} (h : H) (hh : conjLinearChar A h lam = lam') :
    littleGroup A H lam' ≃* littleGroup A H lam where
  toFun k :=
    ⟨h⁻¹ * k.1 * h, by
      rw [mem_littleGroup]
      ext a
      have h1 : (MulAut.conjNormal (H := A) (h⁻¹ * k.1 * h).1).symm a =
          (MulAut.conjNormal (H := A) h.1).symm
            ((MulAut.conjNormal (H := A) k.1.1).symm ((MulAut.conjNormal (H := A) h⁻¹.1).symm a)) :=
        Subtype.ext (by simp only [MulAut.conjNormal_symm_apply, Subgroup.coe_mul, Subgroup.coe_inv]; group)
      change (lam ((MulAut.conjNormal (H := A) (h⁻¹ * k.1 * h).1).symm a) : ℂ) = (lam a : ℂ)
      rw [h1]
      have hlam1 : lam ((MulAut.conjNormal (H := A) h.1).symm
            ((MulAut.conjNormal (H := A) k.1.1).symm ((MulAut.conjNormal (H := A) h⁻¹.1).symm a))) =
          lam' ((MulAut.conjNormal (H := A) k.1.1).symm ((MulAut.conjNormal (H := A) h⁻¹.1).symm a)) :=
        congrFun (congrArg DFunLike.coe hh) _
      have hk : lam' ((MulAut.conjNormal (H := A) k.1.1).symm ((MulAut.conjNormal (H := A) h⁻¹.1).symm a)) =
          lam' ((MulAut.conjNormal (H := A) h⁻¹.1).symm a) :=
        congrFun (congrArg DFunLike.coe k.2) _
      have hlam2 : lam' ((MulAut.conjNormal (H := A) h⁻¹.1).symm a) =
          lam ((MulAut.conjNormal (H := A) h.1).symm ((MulAut.conjNormal (H := A) h⁻¹.1).symm a)) :=
        (congrFun (congrArg DFunLike.coe hh) _).symm
      have hcancel : (MulAut.conjNormal (H := A) h.1).symm ((MulAut.conjNormal (H := A) h⁻¹.1).symm a) = a :=
        Subtype.ext (by simp only [MulAut.conjNormal_symm_apply, Subgroup.coe_inv]; group)
      rw [hlam1, hk, hlam2, hcancel]⟩
  invFun k :=
    ⟨h * k.1 * h⁻¹, by
      rw [mem_littleGroup]
      ext a
      have h1 : (MulAut.conjNormal (H := A) (h * k.1 * h⁻¹).1).symm a =
          (MulAut.conjNormal (H := A) h⁻¹.1).symm
            ((MulAut.conjNormal (H := A) k.1.1).symm ((MulAut.conjNormal (H := A) h.1).symm a)) :=
        Subtype.ext (by simp only [MulAut.conjNormal_symm_apply, Subgroup.coe_mul, Subgroup.coe_inv]; group)
      change (lam' ((MulAut.conjNormal (H := A) (h * k.1 * h⁻¹).1).symm a) : ℂ) = (lam' a : ℂ)
      rw [h1]
      have hlam1 : lam' ((MulAut.conjNormal (H := A) h⁻¹.1).symm
            ((MulAut.conjNormal (H := A) k.1.1).symm ((MulAut.conjNormal (H := A) h.1).symm a))) =
          lam ((MulAut.conjNormal (H := A) h.1).symm ((MulAut.conjNormal (H := A) h⁻¹.1).symm
            ((MulAut.conjNormal (H := A) k.1.1).symm ((MulAut.conjNormal (H := A) h.1).symm a)))) :=
        (congrFun (congrArg DFunLike.coe hh) _).symm
      have hcancel : (MulAut.conjNormal (H := A) h.1).symm ((MulAut.conjNormal (H := A) h⁻¹.1).symm
            ((MulAut.conjNormal (H := A) k.1.1).symm ((MulAut.conjNormal (H := A) h.1).symm a))) =
          (MulAut.conjNormal (H := A) k.1.1).symm ((MulAut.conjNormal (H := A) h.1).symm a) :=
        Subtype.ext (by simp only [MulAut.conjNormal_symm_apply, Subgroup.coe_inv]; group)
      have hk : lam ((MulAut.conjNormal (H := A) k.1.1).symm ((MulAut.conjNormal (H := A) h.1).symm a)) =
          lam ((MulAut.conjNormal (H := A) h.1).symm a) :=
        congrFun (congrArg DFunLike.coe k.2) _
      have hlam2 : lam ((MulAut.conjNormal (H := A) h.1).symm a) = lam' a :=
        congrFun (congrArg DFunLike.coe hh) a
      rw [hlam1, hcancel, hk, hlam2]⟩
  left_inv k := Subtype.ext (by group)
  right_inv k := Subtype.ext (by group)
  map_mul' k₁ k₂ := Subtype.ext (by
    change h⁻¹ * (k₁.1 * k₂.1) * h = (h⁻¹ * k₁.1 * h) * (h⁻¹ * k₂.1 * h)
    group)

/-- Transport of a little-group representation `ρ : FDRep ℂ H_λ` to `H_{λ'}` along `h : H` with
`ʰλ = λ'`. -/
def conjLittleGroupFDRep (A : Subgroup G) [A.Normal] (H : Subgroup G)
    {lam lam' : A →* ℂˣ} (h : H) (hh : conjLinearChar A h lam = lam')
    (ρ : FDRep ℂ (littleGroup A H lam)) : FDRep ℂ (littleGroup A H lam') :=
  pullbackFDRep (conjLittleGroupEquiv A H h hh).toMonoidHom ρ

/-- **Wigner–Mackey Little-Group Classification (Part 5: Exact Orbit-Representation Equivalence)**
(Serre §8.2 Prop. 25):
for any linear characters `λ, λ' : A →* ℂˣ` and simple `ρ : FDRep ℂ H_λ`, `ρ' : FDRep ℂ H_{λ'}`,
`θ_{λ, ρ} ≅ θ_{λ', ρ'}` if and only if there exists `h ∈ H` with `ʰλ = λ'` and `ʰρ ≅ ρ'`. -/
theorem nonempty_iso_littleGroupIndRep_iff [Fintype G]
    (A : Subgroup G) [A.Normal] (H : Subgroup G)
    (hDisj : A ⊓ H = ⊥) (hSup : A ⊔ H = ⊤)
    {lam lam' : A →* ℂˣ}
    (ρ : FDRep ℂ (littleGroup A H lam)) (ρ' : FDRep ℂ (littleGroup A H lam'))
    [Simple ρ] [Simple ρ'] :
    Nonempty (littleGroupIndRep A H hDisj hSup lam ρ ≅
      littleGroupIndRep A H hDisj hSup lam' ρ') ↔
      ∃ (h : H) (hh : conjLinearChar A h lam = lam'),
        Nonempty (conjLittleGroupFDRep A H h hh ρ ≅ ρ') := by
  have hconj_iso : ∀ (h : H) (hh : conjLinearChar A h lam = lam'),
      Nonempty (littleGroupIndRep A H hDisj hSup lam ρ ≅
        littleGroupIndRep A H hDisj hSup lam' (conjLittleGroupFDRep A H h hh ρ)) := by
    intro h hh
    refine nonempty_iso_of_character_eq ?_
    rw [littleGroupIndRep, littleGroupIndRep, character_indFDRep, character_indFDRep]
    ext g
    unfold indClassFun
    have hT_conj : ∀ x : G, x ∈ littleInertiaSubgroup A lam' ↔
        h.1⁻¹ * x * h.1 ∈ littleInertiaSubgroup A lam := by
      intro x
      let a := semidirectFst A H hDisj hSup x
      let k := semidirectSnd A H hDisj hSup x
      have hx : x = a.1 * k.1 := (semidirect_mul A H hDisj hSup x).symm
      have hconj_x : h.1⁻¹ * x * h.1 =
          ((MulAut.conjNormal (H := A) h.1).symm a).1 * (h⁻¹ * k * h).1 := by
        rw [hx, MulAut.conjNormal_symm_apply]
        change h.1⁻¹ * (a.1 * k.1) * h.1 = (h.1⁻¹ * a.1 * h.1) * (h.1⁻¹ * k.1 * h.1)
        group
      rw [hx, mul_mem_littleInertiaSubgroup_iff A H lam' a k, ← hx, hconj_x,
        mul_mem_littleInertiaSubgroup_iff A H lam ((MulAut.conjNormal (H := A) h.1).symm a) (h⁻¹ * k * h)]
      constructor
      · intro hk
        exact (conjLittleGroupEquiv A H h hh ⟨k, hk⟩).2
      · intro hk
        have hback : h * (h⁻¹ * k * h) * h⁻¹ ∈ littleGroup A H lam' :=
          ((conjLittleGroupEquiv A H h hh).symm ⟨h⁻¹ * k * h, hk⟩).2
        have hEq : h * (h⁻¹ * k * h) * h⁻¹ = k := by group
        exact hEq ▸ hback
    let eT : littleInertiaSubgroup A lam' ≃ littleInertiaSubgroup A lam :=
      { toFun := fun x => ⟨h.1⁻¹ * x.1 * h.1, (hT_conj x.1).mp x.2⟩
        invFun := fun x => ⟨h.1 * x.1 * h.1⁻¹, (hT_conj _).mpr (by simp [mul_assoc, x.2])⟩
        left_inv := fun x => Subtype.ext (by group)
        right_inv := fun x => Subtype.ext (by group) }
    rw [← Nat.card_congr eT]
    congr 1
    classical
    refine Fintype.sum_equiv (Equiv.mulRight h.1⁻¹) _ _ fun x => ?_
    have harg : (x * h.1⁻¹)⁻¹ * g * (x * h.1⁻¹) = h.1 * (x⁻¹ * g * x) * h.1⁻¹ := by group
    change (if hx : x⁻¹ * g * x ∈ littleInertiaSubgroup A lam then
        (littleGroupInertiaRep A H hDisj hSup lam ρ).character ⟨x⁻¹ * g * x, hx⟩ else 0) =
      if hx' : (x * h.1⁻¹)⁻¹ * g * (x * h.1⁻¹) ∈ littleInertiaSubgroup A lam' then
        (littleGroupInertiaRep A H hDisj hSup lam' (conjLittleGroupFDRep A H h hh ρ)).character
          ⟨(x * h.1⁻¹)⁻¹ * g * (x * h.1⁻¹), hx'⟩ else 0
    by_cases hx : x⁻¹ * g * x ∈ littleInertiaSubgroup A lam
    · have hx' : (x * h.1⁻¹)⁻¹ * g * (x * h.1⁻¹) ∈ littleInertiaSubgroup A lam' := by
        rw [hT_conj, harg]
        simpa [mul_assoc] using hx
      rw [dite_eq_left hx, dite_eq_left hx']
      let y : littleInertiaSubgroup A lam' := ⟨(x * h.1⁻¹)⁻¹ * g * (x * h.1⁻¹), hx'⟩
      let a' := semidirectFst A H hDisj hSup y.1
      let k' := littleGroupProj A H hDisj hSup lam' y
      have hy : y = ⟨a'.1 * k'.1.1, (mul_mem_littleInertiaSubgroup_iff A H lam' a' k'.1).mpr k'.2⟩ :=
        Subtype.ext (semidirect_mul A H hDisj hSup y.1).symm
      have hx_eq : (⟨x⁻¹ * g * x, hx⟩ : littleInertiaSubgroup A lam) =
          ⟨((MulAut.conjNormal (H := A) h.1).symm a').1 * (conjLittleGroupEquiv A H h hh k').1.1,
            (mul_mem_littleInertiaSubgroup_iff A H lam _ _).mpr
              (conjLittleGroupEquiv A H h hh k').2⟩ := by
        apply Subtype.ext
        have hyval : y.1 = a'.1 * k'.1.1 := congrArg Subtype.val hy
        change x⁻¹ * g * x =
          (((MulAut.conjNormal (H := A) h.1).symm a' : A) : G) * (h.1⁻¹ * k'.1.1 * h.1)
        rw [MulAut.conjNormal_symm_apply]
        have : h.1⁻¹ * y.1 * h.1 = x⁻¹ * g * x := by
          change h.1⁻¹ * ((x * h.1⁻¹)⁻¹ * g * (x * h.1⁻¹)) * h.1 = x⁻¹ * g * x
          group
        rw [← this, hyval]
        group
      rw [hx_eq, character_littleGroupInertiaRep]
      change (lam ((MulAut.conjNormal (H := A) h.1).symm a') : ℂ) *
          ρ.character (conjLittleGroupEquiv A H h hh k') =
        (littleGroupInertiaRep A H hDisj hSup lam' (conjLittleGroupFDRep A H h hh ρ)).character y
      rw [hy, character_littleGroupInertiaRep]
      have hlam_eq : lam ((MulAut.conjNormal (H := A) h.1).symm a') = lam' a' :=
        congrFun (congrArg DFunLike.coe hh) a'
      rw [hlam_eq]
      rfl
    · have hx' : (x * h.1⁻¹)⁻¹ * g * (x * h.1⁻¹) ∉ littleInertiaSubgroup A lam' := by
        intro hc
        rw [hT_conj, harg] at hc
        exact hx (by simpa [mul_assoc] using hc)
      rw [dite_eq_right hx, dite_eq_right hx']
  constructor
  · intro hiso
    obtain ⟨h, hh⟩ := exists_conjLinearChar_eq_of_iso_littleGroupIndRep A H hDisj hSup hiso
    obtain ⟨e1⟩ := hconj_iso h hh
    obtain ⟨e2⟩ := hiso
    have : Simple (conjLittleGroupFDRep A H h hh ρ) :=
      simple_pullbackFDRep_of_surjective (conjLittleGroupEquiv A H h hh).surjective ρ
    exact ⟨h, hh, (nonempty_iso_littleGroupIndRep_same_iff A H hDisj hSup lam'
      (conjLittleGroupFDRep A H h hh ρ) ρ').mp ⟨e1.symm ≪≫ e2⟩⟩
  · rintro ⟨h, hh, hiso⟩
    obtain ⟨e1⟩ := hconj_iso h hh
    have : Simple (conjLittleGroupFDRep A H h hh ρ) :=
      simple_pullbackFDRep_of_surjective (conjLittleGroupEquiv A H h hh).surjective ρ
    obtain ⟨e2⟩ := (nonempty_iso_littleGroupIndRep_same_iff A H hDisj hSup lam'
      (conjLittleGroupFDRep A H h hh ρ) ρ').mpr hiso
    exact ⟨e1 ≪≫ e2⟩

end LittleGroups

end TruthMines.Core.RepresentationTheory.MackeyClifford
