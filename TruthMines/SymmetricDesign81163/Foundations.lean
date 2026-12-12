/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.GroupTheory.Perm.Basic

set_option autoImplicit false

/-!
# Foundations of Symmetric `2-(81, 16, 3)` Designs and Automorphism Groups

Core structures and general structural identities for finite symmetric `2-(v, k, λ)` designs and
their specialization `Triplane81163` (`v = 81, k = 16, λ = 3`, order `n = k - λ = 13`):

* `SymmetricDesign`: finite symmetric `2-(v, k, λ)` design with block size `k`, distinct-block
  intersection `λ`, and distinct-point codegree `λ`.
* `SymmetricDesign.point_degree_eq`: double-counting proof that every point lies in `k` blocks
  whenever `(v - 1) * λ = k * (k - 1)` and `1 < k`.
* `SymmetricDesign.dual`: the dual symmetric `2-(v, k, λ)` design on `(B, V)`.
* `SymmetricDesign.inc_injective`: distinct blocks have distinct point sets whenever `λ < k`.
* `DesignAutomorphism`: the finite group `Aut(D)` of incidence-preserving permutation pairs,
  with injective group homomorphisms `pointHom : Aut(D) →* Perm V`, `blockHom : Aut(D) →* Perm B`,
  and duality isomorphism `dualHom81 : Aut(D) →* Aut(D.dual81)`.
* `DesignAutomorphism.card_fixedPoints_eq_card_fixedBlocks`: elementary `ℕ`-double-counting proof
  of Brauer's fixed-structure theorem `|F_p(α)| = |F_b(α)|` for every `α ∈ Aut(D)` when `λ < k`.
-/

namespace TruthMines.SymmetricDesign81163

open scoped BigOperators

/-- A finite symmetric `2-(v, k, lam)` block design on point type `V` and block type `B`. -/
structure SymmetricDesign (V B : Type*) [Fintype V] [Fintype B] [DecidableEq V] [DecidableEq B]
    (v k lam : Nat) where
  /-- Incidence map sending each block to its finite set of incident points. -/
  inc : B → Finset V
  /-- Number of points equals `v`. -/
  card_points : Fintype.card V = v
  /-- Number of blocks equals `v`. -/
  card_blocks : Fintype.card B = v
  /-- Every block contains `k` points. -/
  block_card : ∀ b : B, (inc b).card = k
  /-- Every two distinct blocks intersect in `lam` points. -/
  inter_card : ∀ b₁ b₂ : B, b₁ ≠ b₂ → (inc b₁ ∩ inc b₂).card = lam
  /-- Every two distinct points lie together in `lam` blocks. -/
  codegree_card :
    ∀ x y : V, x ≠ y → (Finset.univ.filter (fun b : B => x ∈ inc b ∧ y ∈ inc b)).card = lam

/-- Specialization to the open symmetric `2-(81, 16, 3)` triplane of order `13`. -/
abbrev Triplane81163 (V B : Type*) [Fintype V] [Fintype B]
    [DecidableEq V] [DecidableEq B] : Type _ :=
  SymmetricDesign V B 81 16 3

/-- Parameter identity `(v - 1) * λ = k * (k - 1)` for `2-(81, 16, 3)`. -/
theorem parameter_pair_identity : (81 - 1) * 3 = 16 * (16 - 1) := by
  decide

/-- Design order `n = k - λ = 13` for `2-(81, 16, 3)`. -/
theorem design_order_eq_thirteen : 16 - 3 = 13 := by
  decide

namespace SymmetricDesign

variable {V B : Type*} [Fintype V] [Fintype B] [DecidableEq V] [DecidableEq B]
variable {v k lam : Nat}

/-- The set of blocks incident with a point `x : V`. -/
def blocksThrough (D : SymmetricDesign V B v k lam) (x : V) : Finset B :=
  Finset.univ.filter (fun b : B => x ∈ D.inc b)

@[simp]
theorem mem_blocksThrough (D : SymmetricDesign V B v k lam) (x : V) (b : B) :
    b ∈ D.blocksThrough x ↔ x ∈ D.inc b :=
  Finset.mem_filter.trans ⟨fun h => h.2, fun h => ⟨Finset.mem_univ b, h⟩⟩

/-- Every point of a symmetric `2-(v, k, lam)` design with `1 < k` and `(v - 1) * lam = k * (k - 1)`
lies in exactly `k` blocks. -/
theorem point_degree_eq (D : SymmetricDesign V B v k lam)
    (hk : 1 < k) (hparam : (v - 1) * lam = k * (k - 1)) (x : V) :
    (D.blocksThrough x).card = k := by
  have hsum_pts :
      ∑ y ∈ Finset.univ.erase x,
        (Finset.univ.filter (fun b : B => x ∈ D.inc b ∧ y ∈ D.inc b)).card =
      (v - 1) * lam := by
    have hcongr :
        ∀ y ∈ Finset.univ.erase x,
          (Finset.univ.filter (fun b : B => x ∈ D.inc b ∧ y ∈ D.inc b)).card = lam := by
      intro y hy
      exact D.codegree_card x y (Finset.ne_of_mem_erase hy).symm
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Nat.nsmul_eq_mul,
      Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, D.card_points]
  have hsum_blks :
      ∑ b ∈ D.blocksThrough x, ((D.inc b).erase x).card =
      (D.blocksThrough x).card * (k - 1) := by
    have hcongr : ∀ b ∈ D.blocksThrough x, ((D.inc b).erase x).card = k - 1 := by
      intro b hb
      rw [Finset.card_erase_of_mem ((D.mem_blocksThrough x b).1 hb), D.block_card b]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Nat.nsmul_eq_mul]
  have hdouble :
      ∑ y ∈ Finset.univ.erase x,
        (Finset.univ.filter (fun b : B => x ∈ D.inc b ∧ y ∈ D.inc b)).card =
      ∑ b ∈ D.blocksThrough x, ((D.inc b).erase x).card := by
    simp only [Finset.card_eq_sum_ones]
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_sigma.1 hp with ⟨hy, hb⟩
      have hy_ne : p.1 ≠ x := Finset.ne_of_mem_erase hy
      have hxb : x ∈ D.inc p.2 ∧ p.1 ∈ D.inc p.2 := (Finset.mem_filter.1 hb).2
      exact Finset.mem_sigma.2 ⟨(D.mem_blocksThrough x p.2).2 hxb.1,
        Finset.mem_erase.2 ⟨hy_ne, hxb.2⟩⟩
    · intro p₁ _ p₂ _ h
      cases p₁; cases p₂
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
      exact Sigma.ext h.2 (heq_of_eq h.1)
    · intro q hq
      rcases Finset.mem_sigma.1 hq with ⟨hb, hy⟩
      have hxb : x ∈ D.inc q.1 := (D.mem_blocksThrough x q.1).1 hb
      rcases Finset.mem_erase.1 hy with ⟨hy_ne, hyb⟩
      refine ⟨⟨q.2, q.1⟩, Finset.mem_sigma.2 ⟨Finset.mem_erase.2 ⟨hy_ne, Finset.mem_univ _⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hxb, hyb⟩⟩, rfl⟩
    · intros; rfl
  have hmul : (D.blocksThrough x).card * (k - 1) = k * (k - 1) := by
    omega
  exact Nat.eq_of_mul_eq_mul_right (by omega) hmul

/-- Every point of a `Triplane81163` lies in `16` blocks. -/
theorem point_degree_sixteen (D : Triplane81163 V B) (x : V) :
    (D.blocksThrough x).card = 16 :=
  D.point_degree_eq (by decide) parameter_pair_identity x

/-- The dual symmetric `2-(v, k, lam)` design on `(B, V)`. -/
def dual (D : SymmetricDesign V B v k lam)
    (hk : 1 < k) (hparam : (v - 1) * lam = k * (k - 1)) :
    SymmetricDesign B V v k lam where
  inc := D.blocksThrough
  card_points := D.card_blocks
  card_blocks := D.card_points
  block_card := D.point_degree_eq hk hparam
  inter_card := by
    intro x y hxy
    have hflt :
        D.blocksThrough x ∩ D.blocksThrough y =
        Finset.univ.filter (fun b : B => x ∈ D.inc b ∧ y ∈ D.inc b) := by
      ext b
      simp [blocksThrough]
    rw [hflt]
    exact D.codegree_card x y hxy
  codegree_card := by
    intro b₁ b₂ hb
    have hflt :
        Finset.univ.filter (fun x : V => b₁ ∈ D.blocksThrough x ∧ b₂ ∈ D.blocksThrough x) =
        D.inc b₁ ∩ D.inc b₂ := by
      ext x
      simp [blocksThrough]
    rw [hflt]
    exact D.inter_card b₁ b₂ hb

/-- Specialization of `dual` to `Triplane81163`. -/
def dual81 (D : Triplane81163 V B) : Triplane81163 B V :=
  D.dual (by decide) parameter_pair_identity

/-- Distinct blocks have distinct incident point sets whenever `lam < k`. -/
theorem inc_injective (D : SymmetricDesign V B v k lam) (hlam : lam < k) :
    Function.Injective D.inc := by
  intro b₁ b₂ h
  by_contra hne
  have hinter := D.inter_card b₁ b₂ hne
  rw [h, Finset.inter_self, D.block_card b₂] at hinter
  omega

/-- Distinct points have distinct incident block sets in `Triplane81163`. -/
theorem blocksThrough_injective (D : Triplane81163 V B) :
    Function.Injective D.blocksThrough :=
  (D.dual81).inc_injective (by decide)

end SymmetricDesign

/-- An automorphism of a symmetric design `D` is a pair of point and block permutations preserving
point-block incidence. -/
@[ext]
structure DesignAutomorphism {V B : Type*} [Fintype V] [Fintype B]
    [DecidableEq V] [DecidableEq B] {v k lam : Nat}
    (D : SymmetricDesign V B v k lam) where
  /-- Permutation on points. -/
  pointPerm : Equiv.Perm V
  /-- Permutation on blocks. -/
  blockPerm : Equiv.Perm B
  /-- Incidence preservation. -/
  mem_iff : ∀ (x : V) (b : B), pointPerm x ∈ D.inc (blockPerm b) ↔ x ∈ D.inc b

namespace DesignAutomorphism

variable {V B : Type*} [Fintype V] [Fintype B] [DecidableEq V] [DecidableEq B]
variable {v k lam : Nat} {D : SymmetricDesign V B v k lam}

private theorem perm_apply_inv_self {X : Type*} (σ : Equiv.Perm X) (x : X) :
    σ (σ⁻¹ x) = x := by
  change (σ * σ⁻¹) x = x
  rw [mul_inv_cancel]
  rfl

instance : DecidableEq (DesignAutomorphism D) := fun α β =>
  if hp : α.pointPerm = β.pointPerm then
    if hb : α.blockPerm = β.blockPerm then
      isTrue (DesignAutomorphism.ext hp hb)
    else
      isFalse (fun h => hb (congrArg blockPerm h))
  else
    isFalse (fun h => hp (congrArg pointPerm h))

instance : One (DesignAutomorphism D) where
  one := ⟨1, 1, fun _ _ => Iff.rfl⟩

instance : Mul (DesignAutomorphism D) where
  mul α β := ⟨α.pointPerm * β.pointPerm, α.blockPerm * β.blockPerm, fun x b => by
    simp only [Equiv.Perm.coe_mul, Function.comp_apply]
    exact (α.mem_iff (β.pointPerm x) (β.blockPerm b)).trans (β.mem_iff x b)⟩

instance : Inv (DesignAutomorphism D) where
  inv α := ⟨α.pointPerm⁻¹, α.blockPerm⁻¹, fun x b => by
    have h := α.mem_iff (α.pointPerm⁻¹ x) (α.blockPerm⁻¹ b)
    rw [perm_apply_inv_self, perm_apply_inv_self] at h
    exact h.symm⟩

instance : Group (DesignAutomorphism D) where
  mul_assoc _ _ _ := DesignAutomorphism.ext (mul_assoc _ _ _) (mul_assoc _ _ _)
  one_mul _ := DesignAutomorphism.ext (one_mul _) (one_mul _)
  mul_one _ := DesignAutomorphism.ext (mul_one _) (mul_one _)
  inv_mul_cancel _ := DesignAutomorphism.ext (inv_mul_cancel _) (inv_mul_cancel _)

instance : Fintype (DesignAutomorphism D) :=
  Fintype.ofEquiv
    { p : Equiv.Perm V × Equiv.Perm B //
        ∀ (x : V) (b : B), p.1 x ∈ D.inc (p.2 b) ↔ x ∈ D.inc b }
    { toFun := fun s => ⟨s.1.1, s.1.2, s.2⟩
      invFun := fun α => ⟨(α.pointPerm, α.blockPerm), α.mem_iff⟩
      left_inv := fun s => by cases s; rfl
      right_inv := fun α => by cases α; rfl }

/-- Projection homomorphism `Aut(D) →* Perm V`. -/
def pointHom (D : SymmetricDesign V B v k lam) :
    DesignAutomorphism D →* Equiv.Perm V where
  toFun := pointPerm
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Projection homomorphism `Aut(D) →* Perm B`. -/
def blockHom (D : SymmetricDesign V B v k lam) :
    DesignAutomorphism D →* Equiv.Perm B where
  toFun := blockPerm
  map_one' := rfl
  map_mul' _ _ := rfl

/-- When `lam < k`, the point action `pointPerm` uniquely determines the automorphism. -/
theorem pointPerm_injective (D : SymmetricDesign V B v k lam) (hlam : lam < k) :
    Function.Injective (pointHom D) := by
  intro α β h
  have hp : α.pointPerm = β.pointPerm := h
  refine DesignAutomorphism.ext hp ?_
  ext b
  apply D.inc_injective hlam
  ext y
  obtain ⟨x, rfl⟩ := α.pointPerm.surjective y
  have h1 := α.mem_iff x b
  have h2 := β.mem_iff x b
  rw [← hp] at h2
  exact h1.trans h2.symm

/-- For `Triplane81163`, the block action `blockPerm` also uniquely determines the automorphism. -/
theorem blockPerm_injective81 (D : Triplane81163 V B) :
    Function.Injective (blockHom D) := by
  intro α β h
  have hb : α.blockPerm = β.blockPerm := h
  refine DesignAutomorphism.ext ?_ hb
  ext x
  apply D.blocksThrough_injective
  ext b'
  obtain ⟨b, rfl⟩ := α.blockPerm.surjective b'
  simp only [SymmetricDesign.mem_blocksThrough]
  have h1 := α.mem_iff x b
  have h2 := β.mem_iff x b
  rw [← hb] at h2
  exact h1.trans h2.symm

/-- Duality homomorphism `Aut(D) →* Aut(D.dual81)`. -/
def dualHom81 (D : Triplane81163 V B) :
    DesignAutomorphism D →* DesignAutomorphism D.dual81 where
  toFun α :=
    { pointPerm := α.blockPerm
      blockPerm := α.pointPerm
      mem_iff := fun b x => by
        simp only [SymmetricDesign.dual81, SymmetricDesign.dual, SymmetricDesign.mem_blocksThrough]
        exact α.mem_iff x b }
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Finite set of points fixed by `α`. -/
def fixedPoints (α : DesignAutomorphism D) : Finset V :=
  Finset.univ.filter (fun x : V => α.pointPerm x = x)

/-- Finite set of blocks fixed by `α`. -/
def fixedBlocks (α : DesignAutomorphism D) : Finset B :=
  Finset.univ.filter (fun b : B => α.blockPerm b = b)

@[simp]
theorem mem_fixedPoints (α : DesignAutomorphism D) (x : V) :
    x ∈ α.fixedPoints ↔ α.pointPerm x = x :=
  Finset.mem_filter.trans ⟨fun h => h.2, fun h => ⟨Finset.mem_univ x, h⟩⟩

@[simp]
theorem mem_fixedBlocks (α : DesignAutomorphism D) (b : B) :
    b ∈ α.fixedBlocks ↔ α.blockPerm b = b :=
  Finset.mem_filter.trans ⟨fun h => h.2, fun h => ⟨Finset.mem_univ b, h⟩⟩

/-- Incidence characterization with `blockPerm⁻¹`. -/
theorem apply_mem_inc_iff (α : DesignAutomorphism D) (x : V) (b : B) :
    α.pointPerm x ∈ D.inc b ↔ x ∈ D.inc (α.blockPerm⁻¹ b) := by
  have h := α.mem_iff x (α.blockPerm⁻¹ b)
  rw [perm_apply_inv_self] at h
  exact h

/-- **Brauer's Fixed-Count Theorem for Symmetric Designs**:
every automorphism `α` of a symmetric `2-(v, k, lam)` design with `1 < k`, `lam < k`, and
`(v - 1) * lam = k * (k - 1)` fixes the same number of points and blocks:
`|F_p(α)| = |F_b(α)|`. -/
theorem card_fixedPoints_eq_card_fixedBlocks
    (D : SymmetricDesign V B v k lam) (hk : 1 < k) (hlam : lam < k)
    (hparam : (v - 1) * lam = k * (k - 1)) (α : DesignAutomorphism D) :
    α.fixedPoints.card = α.fixedBlocks.card := by
  let pairs : Finset (V × B) :=
    Finset.univ.filter (fun p : V × B => p.1 ∈ D.inc p.2 ∧ α.pointPerm p.1 ∈ D.inc p.2)
  have h_by_x :
      pairs.card =
      ∑ x : V, (Finset.univ.filter (fun b : B => x ∈ D.inc b ∧ α.pointPerm x ∈ D.inc b)).card := by
    simp only [pairs, Finset.card_eq_sum_ones]
    rw [← Finset.univ_product_univ, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [← Finset.sum_filter]
  have h_eval_x :
      ∑ x : V, (Finset.univ.filter (fun b : B => x ∈ D.inc b ∧ α.pointPerm x ∈ D.inc b)).card =
      α.fixedPoints.card * k + (v - α.fixedPoints.card) * lam := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : V => α.pointPerm x = x)]
    have h1 :
        ∑ x ∈ α.fixedPoints,
          (Finset.univ.filter (fun b : B => x ∈ D.inc b ∧ α.pointPerm x ∈ D.inc b)).card =
        α.fixedPoints.card * k := by
      have hc : ∀ x ∈ α.fixedPoints,
          (Finset.univ.filter (fun b : B => x ∈ D.inc b ∧ α.pointPerm x ∈ D.inc b)).card = k := by
        intro x hx
        have hfx : α.pointPerm x = x := (α.mem_fixedPoints x).1 hx
        have hflt :
            Finset.univ.filter (fun b : B => x ∈ D.inc b ∧ α.pointPerm x ∈ D.inc b) =
            D.blocksThrough x := by
          ext b
          simp [SymmetricDesign.blocksThrough, hfx]
        rw [hflt]
        exact D.point_degree_eq hk hparam x
      rw [Finset.sum_congr rfl hc, Finset.sum_const, Nat.nsmul_eq_mul]
    have h2 :
        ∑ x ∈ Finset.univ.filter (fun x : V => ¬ α.pointPerm x = x),
          (Finset.univ.filter (fun b : B => x ∈ D.inc b ∧ α.pointPerm x ∈ D.inc b)).card =
        (v - α.fixedPoints.card) * lam := by
      have hc :
          ∀ x ∈ Finset.univ.filter (fun x : V => ¬ α.pointPerm x = x),
            (Finset.univ.filter (fun b : B => x ∈ D.inc b ∧ α.pointPerm x ∈ D.inc b)).card = lam := by
        intro x hx
        have hne : x ≠ α.pointPerm x := fun h => (Finset.mem_filter.1 hx).2 h.symm
        exact D.codegree_card x (α.pointPerm x) hne
      rw [Finset.sum_congr rfl hc, Finset.sum_const, Nat.nsmul_eq_mul]
      have hpart := Finset.sum_filter_add_sum_filter_not
        (s := (Finset.univ : Finset V)) (p := fun x : V => α.pointPerm x = x) (f := fun _ => (1 : Nat))
      simp only [← Finset.card_eq_sum_ones, Finset.card_univ, D.card_points] at hpart
      have hsub :
          (Finset.univ.filter (fun x : V => ¬ α.pointPerm x = x)).card = v - α.fixedPoints.card := by
        dsimp [fixedPoints]
        omega
      rw [hsub]
    dsimp [fixedPoints] at h1 ⊢
    rw [h1, h2]; rfl
  have h_by_b :
      pairs.card =
      ∑ b : B, (Finset.univ.filter (fun x : V => x ∈ D.inc b ∧ α.pointPerm x ∈ D.inc b)).card := by
    simp only [pairs, Finset.card_eq_sum_ones]
    rw [← Finset.univ_product_univ, Finset.sum_filter, Finset.sum_product_right]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [← Finset.sum_filter]
  have h_eval_b :
      ∑ b : B, (Finset.univ.filter (fun x : V => x ∈ D.inc b ∧ α.pointPerm x ∈ D.inc b)).card =
      α.fixedBlocks.card * k + (v - α.fixedBlocks.card) * lam := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun b : B => α.blockPerm b = b)]
    have h1 :
        ∑ b ∈ α.fixedBlocks,
          (Finset.univ.filter (fun x : V => x ∈ D.inc b ∧ α.pointPerm x ∈ D.inc b)).card =
        α.fixedBlocks.card * k := by
      have hc : ∀ b ∈ α.fixedBlocks,
          (Finset.univ.filter (fun x : V => x ∈ D.inc b ∧ α.pointPerm x ∈ D.inc b)).card = k := by
        intro b hb
        have hfb : α.blockPerm b = b := (α.mem_fixedBlocks b).1 hb
        have hbinv : α.blockPerm⁻¹ b = b := by
          apply α.blockPerm.injective
          rw [perm_apply_inv_self, hfb]
        have hflt :
            Finset.univ.filter (fun x : V => x ∈ D.inc b ∧ α.pointPerm x ∈ D.inc b) = D.inc b := by
          ext x
          simp [α.apply_mem_inc_iff, hbinv]
        rw [hflt, D.block_card b]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, Nat.nsmul_eq_mul]
    have h2 :
        ∑ b ∈ Finset.univ.filter (fun b : B => ¬ α.blockPerm b = b),
          (Finset.univ.filter (fun x : V => x ∈ D.inc b ∧ α.pointPerm x ∈ D.inc b)).card =
        (v - α.fixedBlocks.card) * lam := by
      have hc :
          ∀ b ∈ Finset.univ.filter (fun b : B => ¬ α.blockPerm b = b),
            (Finset.univ.filter (fun x : V => x ∈ D.inc b ∧ α.pointPerm x ∈ D.inc b)).card = lam := by
        intro b hb
        have hne : b ≠ α.blockPerm⁻¹ b := by
          intro h
          apply (Finset.mem_filter.1 hb).2
          have h2 := congrArg α.blockPerm h
          rw [perm_apply_inv_self] at h2
          exact h2
        have hflt :
            Finset.univ.filter (fun x : V => x ∈ D.inc b ∧ α.pointPerm x ∈ D.inc b) =
            D.inc b ∩ D.inc (α.blockPerm⁻¹ b) := by
          ext x
          simp [α.apply_mem_inc_iff]
        rw [hflt]
        exact D.inter_card b (α.blockPerm⁻¹ b) hne
      rw [Finset.sum_congr rfl hc, Finset.sum_const, Nat.nsmul_eq_mul]
      have hpart := Finset.sum_filter_add_sum_filter_not
        (s := (Finset.univ : Finset B)) (p := fun b : B => α.blockPerm b = b) (f := fun _ => (1 : Nat))
      simp only [← Finset.card_eq_sum_ones, Finset.card_univ, D.card_blocks] at hpart
      have hsub :
          (Finset.univ.filter (fun b : B => ¬ α.blockPerm b = b)).card = v - α.fixedBlocks.card := by
        dsimp [fixedBlocks]
        omega
      rw [hsub]
    dsimp [fixedBlocks] at h1 ⊢
    rw [h1, h2]; rfl
  have hfp_le : α.fixedPoints.card ≤ v := by
    calc α.fixedPoints.card ≤ (Finset.univ : Finset V).card := Finset.card_le_card (Finset.subset_univ _)
      _ = v := by rw [Finset.card_univ, D.card_points]
  have hfb_le : α.fixedBlocks.card ≤ v := by
    calc α.fixedBlocks.card ≤ (Finset.univ : Finset B).card := Finset.card_le_card (Finset.subset_univ _)
      _ = v := by rw [Finset.card_univ, D.card_blocks]
  have heq :
      α.fixedPoints.card * k + (v - α.fixedPoints.card) * lam =
      α.fixedBlocks.card * k + (v - α.fixedBlocks.card) * lam := by
    omega
  have hlin : α.fixedPoints.card * (k - lam) = α.fixedBlocks.card * (k - lam) := by
    have h1 :
        α.fixedPoints.card * k + (v - α.fixedPoints.card) * lam =
        α.fixedPoints.card * (k - lam) + v * lam := by
      have := Nat.mul_sub_left_distrib α.fixedPoints.card k lam
      have := Nat.sub_mul v α.fixedPoints.card lam
      have : α.fixedPoints.card * lam ≤ v * lam := Nat.mul_le_mul_right lam hfp_le
      have : α.fixedPoints.card * lam ≤ α.fixedPoints.card * k :=
        Nat.mul_le_mul_left α.fixedPoints.card (Nat.le_of_lt hlam)
      omega
    have h2 :
        α.fixedBlocks.card * k + (v - α.fixedBlocks.card) * lam =
        α.fixedBlocks.card * (k - lam) + v * lam := by
      have := Nat.mul_sub_left_distrib α.fixedBlocks.card k lam
      have := Nat.sub_mul v α.fixedBlocks.card lam
      have : α.fixedBlocks.card * lam ≤ v * lam := Nat.mul_le_mul_right lam hfb_le
      have : α.fixedBlocks.card * lam ≤ α.fixedBlocks.card * k :=
        Nat.mul_le_mul_left α.fixedBlocks.card (Nat.le_of_lt hlam)
      omega
    omega
  exact Nat.eq_of_mul_eq_mul_right (by omega) hlin

/-- Specialization of Brauer's Fixed-Count Theorem to `Triplane81163`. -/
theorem card_fixedPoints_eq_card_fixedBlocks81
    {D : Triplane81163 V B} (α : DesignAutomorphism D) :
    α.fixedPoints.card = α.fixedBlocks.card :=
  card_fixedPoints_eq_card_fixedBlocks D (by decide) (by decide) parameter_pair_identity α

end DesignAutomorphism

end TruthMines.SymmetricDesign81163
