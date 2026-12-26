module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import TruthMines.Results.MagicHierarchyGaugedCollapse.Statement

/-!
# Circuit Primitives, Wire Embeddings, Disjoint Parallel Layers, and Clifford Algebra

Foundational lemmas for `TruthMines.Results.MagicHierarchyGaugedCollapse`:
* Equivalence between `Bits ι` and `ι → ZMod 2`, plus `zeroState` and `tensorState` algebra.
* Injective wire embeddings `embedOp (e : κ ↪ ι) (u : Op κ) : Op ι`, functoriality under
  multiplication and conjugate transpose, disjoint commutativity, and `tensorState` actions.
* Closure of `IsTwoQubitLayer` and `IsShallowCircuit` under sequential multiplication,
  conjugate transpose, wire embedding, parallel disjoint execution, and greedy hypergraph coloring.
* Closure of `IsCliffordUnitary` under multiplication, wire embedding, single-wire Hadamard gates,
  and invertible `𝔽_2`-linear basis permutations `linearPermOp`.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Results.MagicHierarchyGaugedCollapse

open Matrix
open scoped BigOperators

/-! ## 1. Bit / `ZMod 2` Conversions and Basic State Algebra -/

/-- Canonical `Fin 2 → ZMod 2` conversion (`0 ↦ 0, 1 ↦ 1`). -/
def bitToZMod2 (b : Fin 2) : ZMod 2 :=
  if b = 0 then 0 else 1

@[simp]
theorem zmod2ToBit_zero : zmod2ToBit 0 = 0 := rfl

@[simp]
theorem zmod2ToBit_one : zmod2ToBit 1 = 1 := by
  decide

@[simp]
theorem bitToZMod2_zero : bitToZMod2 0 = 0 := rfl

@[simp]
theorem bitToZMod2_one : bitToZMod2 1 = 1 := by
  decide

@[simp]
theorem zmod2ToBit_bitToZMod2 (b : Fin 2) : zmod2ToBit (bitToZMod2 b) = b := by
  fin_cases b <;> decide

theorem zmod2_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z
  · exact Or.inl rfl
  · exact Or.inr rfl

@[simp]
theorem bitToZMod2_zmod2ToBit (z : ZMod 2) : bitToZMod2 (zmod2ToBit z) = z := by
  rcases zmod2_eq_zero_or_one z with rfl | rfl <;> rfl

/-- Coordinatewise equivalence `Bits ι ≃ (ι → ZMod 2)`. -/
def bitsEquivZMod2 (ι : Type) : Bits ι ≃ (ι → ZMod 2) where
  toFun x i := bitToZMod2 (x i)
  invFun v i := zmod2ToBit (v i)
  left_inv x := funext fun i => zmod2ToBit_bitToZMod2 (x i)
  right_inv v := funext fun i => bitToZMod2_zmod2ToBit (v i)

@[simp]
theorem bitsEquivZMod2_zero (ι : Type) : bitsEquivZMod2 ι 0 = 0 :=
  funext fun _ => rfl

@[simp]
theorem bitsEquivZMod2_symm_zero (ι : Type) : (bitsEquivZMod2 ι).symm 0 = 0 :=
  funext fun _ => rfl

theorem bitsEquivZMod2_symm_eq_zmod2VecToBits {m : ℕ} (v : Fin m → ZMod 2) :
    (bitsEquivZMod2 (Fin m)).symm v = zmod2VecToBits v := rfl

/-- Sum-splitting equivalence `Bits (ι₁ ⊕ ι₂) ≃ Bits ι₁ × Bits ι₂`. -/
def sumBitsEquiv (ι₁ ι₂ : Type) : Bits (ι₁ ⊕ ι₂) ≃ Bits ι₁ × Bits ι₂ where
  toFun x := (x ∘ Sum.inl, x ∘ Sum.inr)
  invFun p := Sum.elim p.1 p.2
  left_inv x := funext fun k => by cases k <;> rfl
  right_inv p := by ext <;> rfl

theorem tensorState_zeroState (ι₁ ι₂ : Type)
    [DecidableEq (Bits ι₁)] [DecidableEq (Bits ι₂)] [DecidableEq (Bits (ι₁ ⊕ ι₂))] :
    tensorState (zeroState ι₁) (zeroState ι₂) = zeroState (ι₁ ⊕ ι₂) := by
  funext x
  simp only [tensorState, zeroState]
  by_cases h1 : x ∘ Sum.inl = 0
  · by_cases h2 : x ∘ Sum.inr = 0
    · have hx : x = 0 := funext fun k => by
        cases k with
        | inl i => exact congr_fun h1 i
        | inr j => exact congr_fun h2 j
      rw [ite_eq_left (h1), ite_eq_left (h2),
        ite_eq_left (hx), mul_one]
    · have hx : x ≠ 0 := by
        intro hc
        apply h2
        exact funext fun j => congr_fun hc (Sum.inr j)
      rw [ite_eq_right (h2), ite_eq_right (hx), mul_zero]
  · have hx : x ≠ 0 := by
      intro hc
      apply h1
      exact funext fun i => congr_fun hc (Sum.inl i)
    rw [ite_eq_right (h1), ite_eq_right (hx), zero_mul]

/-! ## 2. Wire Patching and Injective Operator Embeddings -/

open Classical in
/-- Overwrite `base : Bits ι` along `e : κ ↪ ι` with `sub : Bits κ`. -/
def patchBits {κ ι : Type} (e : κ ↪ ι) (base : Bits ι) (sub : Bits κ) : Bits ι :=
  fun i =>
    if h : ∃ k : κ, e k = i then
      sub h.choose
    else
      base i

@[simp]
theorem patchBits_embed {κ ι : Type} (e : κ ↪ ι) (base : Bits ι) (sub : Bits κ) (k : κ) :
    patchBits e base sub (e k) = sub k := by
  classical
  unfold patchBits
  have h : ∃ k' : κ, e k' = e k := ⟨k, rfl⟩
  simp only [h, ↓reduceDIte]
  congr 1
  exact e.injective h.choose_spec

theorem patchBits_outside {κ ι : Type} [Fintype κ] [DecidableEq ι]
    (e : κ ↪ ι) (base : Bits ι) (sub : Bits κ) {i : ι}
    (hi : i ∉ Finset.univ.image e) :
    patchBits e base sub i = base i := by
  classical
  unfold patchBits
  have hne : ¬ ∃ k : κ, e k = i := by
    rintro ⟨k, rfl⟩
    exact hi (Finset.mem_image_of_mem e (Finset.mem_univ k))
  simp only [hne, ↓reduceDIte]

@[simp]
theorem patchBits_comp_embed {κ ι : Type} (e : κ ↪ ι) (base : Bits ι) (sub : Bits κ) :
    patchBits e base sub ∘ e = sub :=
  funext fun k => patchBits_embed e base sub k

theorem eq_patchBits_of_agree {κ ι : Type} [Fintype κ] [DecidableEq ι]
    (e : κ ↪ ι) {y base : Bits ι}
    (h : ∀ i ∉ Finset.univ.image e, y i = base i) :
    y = patchBits e base (y ∘ e) := by
  funext i
  by_cases hi : i ∈ Finset.univ.image e
  · rcases Finset.mem_image.mp hi with ⟨k, _, rfl⟩
    simp
  · rw [patchBits_outside e base _ hi, h i hi]

theorem patchBits_injective {κ ι : Type} (e : κ ↪ ι) (base : Bits ι) :
    Function.Injective (patchBits e base) := by
  intro b₁ b₂ h
  refine funext fun k => ?_
  have hk := congr_fun h (e k)
  simpa using hk

theorem sum_agree_outside_image {κ ι : Type} {M : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι] [AddCommMonoid M]
    (e : κ ↪ ι) (base : Bits ι) (F : Bits ι → M) :
    (∑ y : Bits ι, if (∀ i ∉ Finset.univ.image e, y i = base i) then F y else 0) =
      ∑ b : Bits κ, F (patchBits e base b) := by
  rw [← Finset.sum_filter]
  refine (Finset.sum_bij (fun b _ => patchBits e base b) ?_ ?_ ?_ (fun _ _ => rfl)).symm
  · intro b _
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, fun i hi => patchBits_outside e base b hi⟩
  · intro b₁ _ b₂ _ h
    exact patchBits_injective e base h
  · intro y hy
    rw [Finset.mem_filter] at hy
    exact ⟨y ∘ e, Finset.mem_univ _, (eq_patchBits_of_agree e hy.2).symm⟩

/-- Embed a local operator `u : Op κ` into `Op ι` along an injective wire map `e : κ ↪ ι`,
acting as the identity on all wires outside `Finset.univ.image e`. -/
def embedOp {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    (e : κ ↪ ι) (u : Op κ) : Op ι :=
  Matrix.of fun x y =>
    if ∀ i ∉ Finset.univ.image e, x i = y i then
      u (x ∘ e) (y ∘ e)
    else
      0

theorem embedOp_apply {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    (e : κ ↪ ι) (u : Op κ) (x y : Bits ι) :
    embedOp e u x y =
      if ∀ i ∉ Finset.univ.image e, x i = y i then u (x ∘ e) (y ∘ e) else 0 := rfl

theorem embedOp_mulVec {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    (e : κ ↪ ι) (u : Op κ) (ψ : State ι) (x : Bits ι) :
    (embedOp e u *ᵥ ψ) x =
      ∑ b : Bits κ, u (x ∘ e) b * ψ (patchBits e x b) := by
  simp only [Matrix.mulVec, dotProduct, embedOp_apply]
  have hcond : ∀ y : Bits ι,
      ((∀ i ∉ Finset.univ.image e, x i = y i) ↔
        (∀ i ∉ Finset.univ.image e, y i = x i)) := by
    intro y
    exact ⟨fun h i hi => (h i hi).symm, fun h i hi => (h i hi).symm⟩
  have hrew :
      (∑ y : Bits ι,
        (if ∀ i ∉ Finset.univ.image e, x i = y i then u (x ∘ e) (y ∘ e) else 0) * ψ y) =
      ∑ y : Bits ι,
        if ∀ i ∉ Finset.univ.image e, y i = x i then u (x ∘ e) (y ∘ e) * ψ y else 0 := by
    refine Finset.sum_congr rfl fun y _ => ?_
    simp_rw [hcond y]
    split_ifs <;> ring
  rw [hrew, sum_agree_outside_image e x (fun y => u (x ∘ e) (y ∘ e) * ψ y)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [patchBits_comp_embed]

@[simp]
theorem embedOp_one {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    (e : κ ↪ ι) : embedOp e (1 : Op κ) = (1 : Op ι) := by
  ext x y
  rw [embedOp_apply]
  by_cases hxy : x = y
  · subst hxy
    simp
  · rw [Matrix.one_apply_ne hxy]
    split_ifs with h_out
    · have hne : x ∘ e ≠ y ∘ e := by
        intro hc
        apply hxy
        rw [eq_patchBits_of_agree e (y := x) (base := y) h_out, hc,
          (eq_patchBits_of_agree e (y := y) (base := y) (fun _ _ => rfl)).symm]
      exact Matrix.one_apply_ne hne
    · rfl

@[simp]
theorem embedOp_conjTranspose {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    (e : κ ↪ ι) (u : Op κ) : (embedOp e u)ᴴ = embedOp e uᴴ := by
  ext x y
  simp only [Matrix.conjTranspose_apply, embedOp_apply]
  split_ifs with h₁ h₂ h₂
  · rfl
  · exfalso; exact h₂ fun i hi => (h₁ i hi).symm
  · exfalso; exact h₁ fun i hi => (h₂ i hi).symm
  · exact star_zero ℂ

theorem embedOp_mul {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    (e : κ ↪ ι) (u v : Op κ) :
    embedOp e (u * v) = embedOp e u * embedOp e v := by
  ext x z
  simp only [Matrix.mul_apply, embedOp_apply]
  split_ifs with hxz
  · have hrew :
        (∑ y : Bits ι,
          (if ∀ i ∉ Finset.univ.image e, x i = y i then u (x ∘ e) (y ∘ e) else 0) *
          (if ∀ i ∉ Finset.univ.image e, y i = z i then v (y ∘ e) (z ∘ e) else 0)) =
        ∑ y : Bits ι,
          if ∀ i ∉ Finset.univ.image e, y i = x i then
            u (x ∘ e) (y ∘ e) * v (y ∘ e) (z ∘ e)
          else 0 := by
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hyx : ∀ i ∉ Finset.univ.image e, y i = x i
      · have hxy : ∀ i ∉ Finset.univ.image e, x i = y i := fun i hi => (hyx i hi).symm
        have hyz : ∀ i ∉ Finset.univ.image e, y i = z i :=
          fun i hi => (hyx i hi).trans (hxz i hi)
        rw [ite_eq_left (hxy), ite_eq_left (hyz),
          ite_eq_left (hyx)]
      · have hxy : ¬ ∀ i ∉ Finset.univ.image e, x i = y i :=
          fun hc => hyx fun i hi => (hc i hi).symm
        rw [ite_eq_right (hxy), ite_eq_right (hyx), zero_mul]
    rw [hrew, sum_agree_outside_image e x]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [patchBits_comp_embed]
  · symm
    refine Finset.sum_eq_zero fun y _ => ?_
    by_cases hxy : ∀ i ∉ Finset.univ.image e, x i = y i
    · have hyz : ¬ ∀ i ∉ Finset.univ.image e, y i = z i :=
        fun hyz => hxz fun i hi => (hxy i hi).trans (hyz i hi)
      rw [ite_eq_left (hxy), ite_eq_right (hyz), mul_zero]
    · rw [ite_eq_right (hxy), zero_mul]

theorem embedOp_mem_unitaryGroup {κ ι : Type} [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι]
    (e : κ ↪ ι) {u : Op κ} (hu : u ∈ Matrix.unitaryGroup (Bits κ) ℂ) :
    embedOp e u ∈ Matrix.unitaryGroup (Bits ι) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at hu ⊢
  rw [embedOp_conjTranspose, ← embedOp_mul, hu, embedOp_one]

/-- Canonical equivalence between `κ` and `↥(Finset.univ.image e)` for `e : κ ↪ ι`. -/
def equivImageUniv {κ ι : Type} [Fintype κ] [DecidableEq ι]
    (e : κ ↪ ι) : κ ≃ ↥(Finset.univ.image e) where
  toFun k := ⟨e k, Finset.mem_image_of_mem e (Finset.mem_univ k)⟩
  invFun s := (Finset.mem_image.mp s.2).choose
  left_inv k := e.injective (Finset.mem_image.mp
    (Finset.mem_image_of_mem e (Finset.mem_univ k))).choose_spec.2
  right_inv s := Subtype.ext (Finset.mem_image.mp s.2).choose_spec.2

theorem embedOp_supportedOn {κ ι : Type} [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι] (e : κ ↪ ι) (u : Op κ) :
    SupportedOn (Finset.univ.image e) (embedOp e u) := by
  refine ⟨Matrix.of fun x y =>
    u (fun k => x (equivImageUniv e k)) (fun k => y (equivImageUniv e k)), ?_⟩
  intro x y
  rw [embedOp_apply]
  split_ifs with h
  · rfl
  · rfl

theorem embedOp_comm_of_disjoint {κ₁ κ₂ ι : Type}
    [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]
    [Fintype ι] [DecidableEq ι]
    (e₁ : κ₁ ↪ ι) (e₂ : κ₂ ↪ ι)
    (hdisj : Disjoint (Finset.univ.image e₁) (Finset.univ.image e₂))
    (u₁ : Op κ₁) (u₂ : Op κ₂) :
    embedOp e₁ u₁ * embedOp e₂ u₂ = embedOp e₂ u₂ * embedOp e₁ u₁ := by
  ext x z
  simp only [Matrix.mul_apply, embedOp_apply]
  set S₁ := Finset.univ.image e₁
  set S₂ := Finset.univ.image e₂
  by_cases h_out : ∀ i, i ∉ S₁ → i ∉ S₂ → x i = z i
  · set yL : Bits ι := fun i => if i ∈ S₁ then z i else x i
    set yR : Bits ι := fun i => if i ∈ S₂ then z i else x i
    have hyL1 : ∀ i ∉ S₁, x i = yL i := fun i hi => by simp [yL, hi]
    have hyL2 : ∀ i ∉ S₂, yL i = z i := by
      intro i hi₂
      by_cases hi₁ : i ∈ S₁
      · simp [yL, hi₁]
      · simp [yL, hi₁, h_out i hi₁ hi₂]
    have hyR1 : ∀ i ∉ S₂, x i = yR i := fun i hi => by simp [yR, hi]
    have hyR2 : ∀ i ∉ S₁, yR i = z i := by
      intro i hi₁
      by_cases hi₂ : i ∈ S₂
      · simp [yR, hi₂]
      · simp [yR, hi₂, h_out i hi₁ hi₂]
    rw [Finset.sum_eq_single yL, Finset.sum_eq_single yR]
    · have hL_e₁ : yL ∘ e₁ = z ∘ e₁ := by
        funext k₁
        have hk₁ : e₁ k₁ ∈ S₁ := Finset.mem_image_of_mem e₁ (Finset.mem_univ k₁)
        simp [yL, hk₁]
      have hL_e₂ : yL ∘ e₂ = x ∘ e₂ := by
        funext k₂
        have hk₂ : e₂ k₂ ∈ S₂ := Finset.mem_image_of_mem e₂ (Finset.mem_univ k₂)
        have hnot : e₂ k₂ ∉ S₁ := Finset.disjoint_right.mp hdisj hk₂
        simp [yL, hnot]
      have hR_e₂ : yR ∘ e₂ = z ∘ e₂ := by
        funext k₂
        have hk₂ : e₂ k₂ ∈ S₂ := Finset.mem_image_of_mem e₂ (Finset.mem_univ k₂)
        simp [yR, hk₂]
      have hR_e₁ : yR ∘ e₁ = x ∘ e₁ := by
        funext k₁
        have hk₁ : e₁ k₁ ∈ S₁ := Finset.mem_image_of_mem e₁ (Finset.mem_univ k₁)
        have hnot : e₁ k₁ ∉ S₂ := Finset.disjoint_left.mp hdisj hk₁
        simp [yR, hnot]
      split_ifs
      rw [hL_e₁, hL_e₂, hR_e₂, hR_e₁, mul_comm]
    · intro y _ hy
      by_cases h1 : ∀ i ∉ S₂, x i = y i
      · by_cases h2 : ∀ i ∉ S₁, y i = z i
        · exfalso; apply hy; funext i
          by_cases hi₂ : i ∈ S₂
          · have hi₁ : i ∉ S₁ := Finset.disjoint_right.mp hdisj hi₂
            simp [yR, hi₂, h2 i hi₁]
          · simp [yR, hi₂, (h1 i hi₂).symm]
        · rw [ite_eq_right (h2), mul_zero]
      · rw [ite_eq_right (h1), zero_mul]
    · intro h; exact (h (Finset.mem_univ yR)).elim
    · intro y _ hy
      by_cases h1 : ∀ i ∉ S₁, x i = y i
      · by_cases h2 : ∀ i ∉ S₂, y i = z i
        · exfalso; apply hy; funext i
          by_cases hi₁ : i ∈ S₁
          · have hi₂ : i ∉ S₂ := Finset.disjoint_left.mp hdisj hi₁
            simp [yL, hi₁, h2 i hi₂]
          · simp [yL, hi₁, (h1 i hi₁).symm]
        · rw [ite_eq_right (h2), mul_zero]
      · rw [ite_eq_right (h1), zero_mul]
    · intro h; exact (h (Finset.mem_univ yL)).elim
  · push Not at h_out
    rcases h_out with ⟨i₀, hi₁, hi₂, hne⟩
    have hL0 : (∑ y : Bits ι,
        (if ∀ i ∉ S₁, x i = y i then u₁ (x ∘ e₁) (y ∘ e₁) else 0) *
        (if ∀ i ∉ S₂, y i = z i then u₂ (y ∘ e₂) (z ∘ e₂) else 0)) = 0 := by
      refine Finset.sum_eq_zero fun y _ => ?_
      by_cases h1 : ∀ i ∉ S₁, x i = y i
      · have h2 : ¬ ∀ i ∉ S₂, y i = z i :=
          fun hc => hne ((h1 i₀ hi₁).trans (hc i₀ hi₂))
        rw [ite_eq_right (h2), mul_zero]
      · rw [ite_eq_right (h1), zero_mul]
    have hR0 : (∑ y : Bits ι,
        (if ∀ i ∉ S₂, x i = y i then u₂ (x ∘ e₂) (y ∘ e₂) else 0) *
        (if ∀ i ∉ S₁, y i = z i then u₁ (y ∘ e₁) (z ∘ e₁) else 0)) = 0 := by
      refine Finset.sum_eq_zero fun y _ => ?_
      by_cases h1 : ∀ i ∉ S₂, x i = y i
      · have h2 : ¬ ∀ i ∉ S₁, y i = z i :=
          fun hc => hne ((h1 i₀ hi₂).trans (hc i₀ hi₁))
        rw [ite_eq_right (h2), mul_zero]
      · rw [ite_eq_right (h1), zero_mul]
    rw [hL0, hR0]

theorem embedOp_inl_mulVec_tensorState {ι₁ ι₂ : Type}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (u₁ : Op ι₁) (ψ₁ : State ι₁) (ψ₂ : State ι₂) :
    embedOp (Function.Embedding.inl : ι₁ ↪ ι₁ ⊕ ι₂) u₁ *ᵥ tensorState ψ₁ ψ₂ =
      tensorState (u₁ *ᵥ ψ₁) ψ₂ := by
  funext x
  rw [embedOp_mulVec]
  simp only [tensorState, Matrix.mulVec, dotProduct]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  have h_inl : patchBits (Function.Embedding.inl : ι₁ ↪ ι₁ ⊕ ι₂) x b ∘ Sum.inl = b :=
    funext fun i => patchBits_embed (Function.Embedding.inl : ι₁ ↪ ι₁ ⊕ ι₂) x b i
  have h_inr : patchBits (Function.Embedding.inl : ι₁ ↪ ι₁ ⊕ ι₂) x b ∘ Sum.inr = x ∘ Sum.inr :=
    funext fun j => patchBits_outside (Function.Embedding.inl : ι₁ ↪ ι₁ ⊕ ι₂) x b (by simp)
  have hx_inl : x ∘ (Function.Embedding.inl : ι₁ ↪ ι₁ ⊕ ι₂) = x ∘ Sum.inl := rfl
  rw [hx_inl, h_inl, h_inr, mul_assoc]

theorem embedOp_inr_mulVec_tensorState {ι₁ ι₂ : Type}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (u₂ : Op ι₂) (ψ₁ : State ι₁) (ψ₂ : State ι₂) :
    embedOp (Function.Embedding.inr : ι₂ ↪ ι₁ ⊕ ι₂) u₂ *ᵥ tensorState ψ₁ ψ₂ =
      tensorState ψ₁ (u₂ *ᵥ ψ₂) := by
  funext x
  rw [embedOp_mulVec]
  simp only [tensorState, Matrix.mulVec, dotProduct]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have h_inr : patchBits (Function.Embedding.inr : ι₂ ↪ ι₁ ⊕ ι₂) x b ∘ Sum.inr = b :=
    funext fun j => patchBits_embed (Function.Embedding.inr : ι₂ ↪ ι₁ ⊕ ι₂) x b j
  have h_inl : patchBits (Function.Embedding.inr : ι₂ ↪ ι₁ ⊕ ι₂) x b ∘ Sum.inl = x ∘ Sum.inl :=
    funext fun i => patchBits_outside (Function.Embedding.inr : ι₂ ↪ ι₁ ⊕ ι₂) x b (by simp)
  have hx_inr : x ∘ (Function.Embedding.inr : ι₂ ↪ ι₁ ⊕ ι₂) = x ∘ Sum.inr := rfl
  rw [hx_inr, h_inr, h_inl]
  ring

/-! ## 3. Nested Embeddings, `SupportedOn`, and `IsShallowCircuit` Combinators -/

/-- Embedding of a `Finset` subtype `↥S ↪ ι`. -/
def subtypeEmb {ι : Type} (S : Finset ι) : ↥S ↪ ι :=
  Function.Embedding.subtype (· ∈ S)

@[simp]
theorem image_univ_subtypeEmb {ι : Type} [DecidableEq ι] (S : Finset ι) :
    Finset.univ.image (subtypeEmb S) = S := by
  ext i
  simp [subtypeEmb]

theorem supportedOn_iff_exists_embedOp {ι : Type} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (U : Op ι) :
    SupportedOn S U ↔ ∃ u : Op S, U = embedOp (subtypeEmb S) u := by
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨u, ?_⟩
    ext x y
    rw [hu x y, embedOp_apply, image_univ_subtypeEmb]
    rfl
  · rintro ⟨u, rfl⟩
    refine ⟨u, fun x y => ?_⟩
    rw [embedOp_apply, image_univ_subtypeEmb]
    rfl

theorem supportedOn_mono {ι : Type} [Fintype ι] [DecidableEq ι]
    {S T : Finset ι} (hST : S ⊆ T) {U : Op ι} (hU : SupportedOn S U) :
    SupportedOn T U := by
  rcases (supportedOn_iff_exists_embedOp S U).mp hU with ⟨u, rfl⟩
  let inc : ↥S ↪ ↥T := ⟨fun x => ⟨x.1, hST x.2⟩, fun a b h =>
    Subtype.ext (by simpa using congr_arg Subtype.val h)⟩
  refine (supportedOn_iff_exists_embedOp T _).mpr ⟨embedOp inc u, ?_⟩
  ext x y
  simp only [embedOp_apply, image_univ_subtypeEmb]
  have h_cond : ∀ (hT : ∀ i ∉ T, x i = y i),
      (∀ i ∉ S, x i = y i) ↔
        (∀ j : ↥T, j ∉ Finset.univ.image inc → (x ∘ subtypeEmb T) j = (y ∘ subtypeEmb T) j) := by
    intro hT
    constructor
    · intro hS j hj
      exact hS j.1 fun hjS => hj (Finset.mem_image.mpr ⟨⟨j.1, hjS⟩, Finset.mem_univ _, rfl⟩)
    · intro hinc i hiS
      by_cases hiT : i ∈ T
      · apply hinc ⟨i, hiT⟩
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨s, _, hs⟩
        exact hiS (by
          have hval : s.1 = i := congr_arg Subtype.val hs
          exact hval ▸ s.2)
      · exact hT i hiT
  by_cases hT : ∀ i ∉ T, x i = y i
  · have h_iff := h_cond hT
    by_cases hS : ∀ i ∉ S, x i = y i
    · have hinc := h_iff.mp hS
      split_ifs; rfl
    · have hinc : ¬ ∀ j : ↥T, j ∉ Finset.univ.image inc →
          (x ∘ subtypeEmb T) j = (y ∘ subtypeEmb T) j :=
        fun hc => hS (h_iff.mpr hc)
      split_ifs; rfl
  · have hnotS : ¬ ∀ i ∉ S, x i = y i :=
      fun hS => hT fun i hiT => hS i fun hiS => hiT (hST hiS)
    split_ifs; rfl

theorem supportedOn_one {ι : Type} [Fintype ι] [DecidableEq ι] (S : Finset ι) :
    SupportedOn S (1 : Op ι) := by
  rw [supportedOn_iff_exists_embedOp]
  exact ⟨1, (embedOp_one (subtypeEmb S)).symm⟩

theorem supportedOn_mul {ι : Type} [Fintype ι] [DecidableEq ι]
    {S : Finset ι} {U₁ U₂ : Op ι} (h₁ : SupportedOn S U₁) (h₂ : SupportedOn S U₂) :
    SupportedOn S (U₁ * U₂) := by
  rcases (supportedOn_iff_exists_embedOp S U₁).mp h₁ with ⟨u₁, rfl⟩
  rcases (supportedOn_iff_exists_embedOp S U₂).mp h₂ with ⟨u₂, rfl⟩
  rw [supportedOn_iff_exists_embedOp]
  exact ⟨u₁ * u₂, (embedOp_mul (subtypeEmb S) u₁ u₂).symm⟩

theorem supportedOn_list_prod {ι : Type} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) {l : List (Op ι)} (hl : ∀ U ∈ l, SupportedOn S U) :
    SupportedOn S l.prod := by
  induction l with
  | nil => simpa using supportedOn_one S
  | cons U rest ih =>
      rw [List.prod_cons]
      exact supportedOn_mul (hl U List.mem_cons_self)
        (ih fun V hV => hl V (List.mem_cons_of_mem _ hV))

theorem comm_of_supportedOn_disjoint {ι : Type} [Fintype ι] [DecidableEq ι]
    {S₁ S₂ : Finset ι} (hdisj : Disjoint S₁ S₂)
    {U₁ U₂ : Op ι} (h₁ : SupportedOn S₁ U₁) (h₂ : SupportedOn S₂ U₂) :
    U₁ * U₂ = U₂ * U₁ := by
  rcases (supportedOn_iff_exists_embedOp S₁ U₁).mp h₁ with ⟨u₁, rfl⟩
  rcases (supportedOn_iff_exists_embedOp S₂ U₂).mp h₂ with ⟨u₂, rfl⟩
  apply embedOp_comm_of_disjoint
  rw [image_univ_subtypeEmb, image_univ_subtypeEmb]
  exact hdisj

theorem embedOp_embedOp {γ κ ι : Type}
    [Fintype γ] [DecidableEq γ] [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    (e₁ : γ ↪ κ) (e₂ : κ ↪ ι) (u : Op γ) :
    embedOp e₂ (embedOp e₁ u) = embedOp (e₁.trans e₂) u := by
  ext x y
  simp only [embedOp_apply]
  have hcond :
      (∀ i ∉ Finset.univ.image e₂, x i = y i) ∧
        (∀ k ∉ Finset.univ.image e₁, x (e₂ k) = y (e₂ k)) ↔
      (∀ i ∉ Finset.univ.image (e₁.trans e₂), x i = y i) := by
    constructor
    · rintro ⟨h₂, h₁⟩ i hi
      by_cases hi₂ : i ∈ Finset.univ.image e₂
      · rcases Finset.mem_image.mp hi₂ with ⟨k, _, rfl⟩
        apply h₁ k
        rintro hk₁
        rcases Finset.mem_image.mp hk₁ with ⟨c, _, rfl⟩
        exact hi (Finset.mem_image_of_mem (e₁.trans e₂) (Finset.mem_univ c))
      · exact h₂ i hi₂
    · intro h
      refine ⟨fun i hi₂ => h i fun hc => ?_, fun k hk₁ => h (e₂ k) fun hc => ?_⟩
      · rcases Finset.mem_image.mp hc with ⟨c, _, rfl⟩
        exact hi₂ (Finset.mem_image_of_mem e₂ (Finset.mem_univ (e₁ c)))
      · rcases Finset.mem_image.mp hc with ⟨c, _, hce⟩
        exact hk₁ (Finset.mem_image.mpr ⟨c, Finset.mem_univ _, e₂.injective hce⟩)
  by_cases hall : ∀ i ∉ Finset.univ.image (e₁.trans e₂), x i = y i
  · rcases hcond.mpr hall with ⟨h₂, h₁⟩
    have h₁' : ∀ i ∉ Finset.univ.image e₁, (x ∘ e₂) i = (y ∘ e₂) i := h₁
    split_ifs; rfl
  · by_cases h₂ : ∀ i ∉ Finset.univ.image e₂, x i = y i
    · have h₁' : ¬ ∀ i ∉ Finset.univ.image e₁, (x ∘ e₂) i = (y ∘ e₂) i :=
        fun h₁ => hall (hcond.mp ⟨h₂, h₁⟩)
      split_ifs; rfl
    · split_ifs; rfl

theorem embedOp_list_prod {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    (e : κ ↪ ι) (l : List (Op κ)) :
    embedOp e l.prod = (l.map (embedOp e)).prod := by
  induction l with
  | nil => simp
  | cons u rest ih => simp [embedOp_mul, ih]

theorem nodup_flatMap_toList_iff {ι : Type} [DecidableEq ι]
    (gates : List (Finset ι × Op ι)) :
    (gates.flatMap fun g => g.1.toList).Nodup ↔
      gates.Pairwise (fun g₁ g₂ => Disjoint g₁.1 g₂.1) := by
  rw [List.nodup_flatMap]
  simp only [Finset.nodup_toList, implies_true, true_and]
  constructor
  · intro h
    refine h.imp ?_
    intro g₁ g₂ hdisj
    simpa [Function.onFun, List.Disjoint, Finset.disjoint_left] using hdisj
  · intro h
    refine h.imp ?_
    intro g₁ g₂ hdisj
    simpa [Function.onFun, List.Disjoint, Finset.disjoint_left] using hdisj

theorem isTwoQubitLayer_one {ι : Type} [Fintype ι] [DecidableEq ι] :
    IsTwoQubitLayer (1 : Op ι) :=
  ⟨[], by simp, by simp, rfl⟩

theorem isShallowCircuit_zero_one {ι : Type} [Fintype ι] [DecidableEq ι] :
    IsShallowCircuit 0 (1 : Op ι) :=
  ⟨[], by simp, by simp, rfl⟩

theorem isShallowCircuit_one {ι : Type} [Fintype ι] [DecidableEq ι] (D : ℕ) :
    IsShallowCircuit D (1 : Op ι) :=
  ⟨[], Nat.zero_le D, by simp, rfl⟩

theorem IsShallowCircuit.of_isTwoQubitLayer {ι : Type} [Fintype ι] [DecidableEq ι]
    {V : Op ι} (h : IsTwoQubitLayer V) :
    IsShallowCircuit 1 V :=
  ⟨[V], by simp, by simp [h], by simp⟩

theorem IsShallowCircuit.mono {ι : Type} [Fintype ι] [DecidableEq ι]
    {D₁ D₂ : ℕ} (h : D₁ ≤ D₂) {V : Op ι} (hV : IsShallowCircuit D₁ V) :
    IsShallowCircuit D₂ V := by
  rcases hV with ⟨layers, hlen, hlay, rfl⟩
  exact ⟨layers, hlen.trans h, hlay, rfl⟩

theorem IsShallowCircuit.mul {ι : Type} [Fintype ι] [DecidableEq ι]
    {D₁ D₂ : ℕ} {V₁ V₂ : Op ι}
    (h₁ : IsShallowCircuit D₁ V₁) (h₂ : IsShallowCircuit D₂ V₂) :
    IsShallowCircuit (D₁ + D₂) (V₁ * V₂) := by
  rcases h₁ with ⟨l₁, hlen₁, hlay₁, rfl⟩
  rcases h₂ with ⟨l₂, hlen₂, hlay₂, rfl⟩
  refine ⟨l₁ ++ l₂, ?_, ?_, (List.prod_append).symm⟩
  · rw [List.length_append]
    exact Nat.add_le_add hlen₁ hlen₂
  · intro L hL
    rcases List.mem_append.mp hL with h | h
    · exact hlay₁ L h
    · exact hlay₂ L h

theorem isTwoQubitLayer_globalPhase {ι : Type} [Fintype ι] [DecidableEq ι] (θ : ℝ) :
    IsTwoQubitLayer (Complex.exp (Complex.I * (θ : ℂ)) • (1 : Op ι)) := by
  set c : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  have hc_star : star c * c = 1 ∧ c * star c = 1 := by
    have hnorm : ‖c‖ = 1 := by
      have : c = Complex.exp ((θ : ℂ) * Complex.I) := by dsimp [c]; ring_nf
      rw [this]
      exact Complex.norm_exp_ofReal_mul_I θ
    have h1 : c * star c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
    rw [hnorm] at h1
    norm_num at h1
    exact ⟨by rw [mul_comm]; exact h1, h1⟩
  have hunit : c • (1 : Op ι) ∈ Matrix.unitaryGroup (Bits ι) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one]
    ext x y
    simp only [Matrix.smul_mul, Matrix.mul_smul, one_mul, Matrix.smul_apply, smul_eq_mul]
    calc
      c * (star c * (1 : Op ι) x y) = (c * star c) * (1 : Op ι) x y := by ring
      _ = (1 : Op ι) x y := by rw [hc_star.2, one_mul]
  have hsupp : SupportedOn (∅ : Finset ι) (c • (1 : Op ι)) := by
    rw [supportedOn_iff_exists_embedOp]
    refine ⟨c • (1 : Op (∅ : Finset ι)), ?_⟩
    ext x y
    rw [embedOp_apply, image_univ_subtypeEmb]
    by_cases hxy : x = y
    · subst hxy
      simp
    · have hnot : ¬ ∀ i ∉ (∅ : Finset ι), x i = y i := by
        intro h
        exact hxy (funext fun i => h i (Finset.notMem_empty i))
      simp only [hnot, ↓reduceIte, Matrix.smul_apply, Matrix.one_apply_ne hxy, smul_zero]
  refine ⟨[(∅, c • (1 : Op ι))], ?_, ?_, by simp⟩
  · intro g hg
    rw [List.mem_singleton] at hg
    subst hg
    exact ⟨by simp, hunit, hsupp⟩
  · simp

theorem isTwoQubitLayer_embedOp_of_card_le_two {κ ι : Type}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    (e : κ ↪ ι) (hcard : Fintype.card κ ≤ 2)
    {u : Op κ} (hu : u ∈ Matrix.unitaryGroup (Bits κ) ℂ) :
    IsTwoQubitLayer (embedOp e u) := by
  refine ⟨[(Finset.univ.image e, embedOp e u)], ?_, ?_, by simp⟩
  · intro g hg
    rw [List.mem_singleton] at hg
    subst hg
    refine ⟨?_, embedOp_mem_unitaryGroup e hu, embedOp_supportedOn e u⟩
    rw [Finset.card_image_of_injective _ e.injective, Finset.card_univ]
    exact hcard
  · rw [nodup_flatMap_toList_iff]
    exact List.pairwise_singleton _ _

theorem isTwoQubitLayer_embedOp_with_support {κ ι : Type}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    (e : κ ↪ ι) {V : Op κ} (hV : IsTwoQubitLayer V) :
    ∃ gates : List (Finset ι × Op ι),
      (∀ g ∈ gates, g.1 ⊆ Finset.univ.image e ∧ g.1.card ≤ 2 ∧
        g.2 ∈ Matrix.unitaryGroup (Bits ι) ℂ ∧ SupportedOn g.1 g.2) ∧
      gates.Pairwise (fun g₁ g₂ => Disjoint g₁.1 g₂.1) ∧
      embedOp e V = (gates.map Prod.snd).prod := by
  rcases hV with ⟨gates, hprops, hnodup, rfl⟩
  rw [nodup_flatMap_toList_iff] at hnodup
  refine ⟨gates.map (fun g => (g.1.image e, embedOp e g.2)), ?_, ?_, ?_⟩
  · intro g' hg'
    rcases List.mem_map.mp hg' with ⟨g, hg, rfl⟩
    rcases hprops g hg with ⟨hcard, hunit, hsupp⟩
    refine ⟨?_, ?_, embedOp_mem_unitaryGroup e hunit, ?_⟩
    · intro i hi
      rcases Finset.mem_image.mp hi with ⟨k, _, rfl⟩
      exact Finset.mem_image_of_mem e (Finset.mem_univ k)
    · rw [Finset.card_image_of_injective _ e.injective]
      exact hcard
    · rcases (supportedOn_iff_exists_embedOp g.1 g.2).mp hsupp with ⟨u_g, h_eq⟩
      rw [h_eq, embedOp_embedOp, supportedOn_iff_exists_embedOp]
      have himg : Finset.univ.image ((subtypeEmb g.1).trans e) = g.1.image e := by
        ext i
        simp [subtypeEmb]
      let eqv : ↥g.1 ≃ ↥(g.1.image e) :=
        { toFun := fun s => ⟨e s.1, Finset.mem_image_of_mem e s.2⟩
          invFun := fun t => ⟨(Finset.mem_image.mp t.2).choose, (Finset.mem_image.mp t.2).choose_spec.1⟩
          left_inv := fun s => Subtype.ext (e.injective (Finset.mem_image.mp
            (Finset.mem_image_of_mem e s.2)).choose_spec.2)
          right_inv := fun t => Subtype.ext (Finset.mem_image.mp t.2).choose_spec.2 }
      refine ⟨Matrix.of fun x y => u_g (fun s => x (eqv s)) (fun s => y (eqv s)), ?_⟩
      ext x y
      simp only [embedOp_apply, himg, image_univ_subtypeEmb]
      split_ifs <;> rfl
  · rw [List.pairwise_map]
    refine hnodup.imp ?_
    intro g₁ g₂ hdisj
    rw [Finset.disjoint_left] at hdisj ⊢
    intro i hi₁ hi₂
    rcases Finset.mem_image.mp hi₁ with ⟨k₁, hk₁, rfl⟩
    rcases Finset.mem_image.mp hi₂ with ⟨k₂, hk₂, hk⟩
    rcases e.injective hk with rfl
    exact hdisj hk₁ hk₂
  · rw [embedOp_list_prod, List.map_map, List.map_map]
    rfl

theorem isTwoQubitLayer_embedOp {κ ι : Type}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    (e : κ ↪ ι) {V : Op κ} (hV : IsTwoQubitLayer V) :
    IsTwoQubitLayer (embedOp e V) := by
  rcases isTwoQubitLayer_embedOp_with_support e hV with ⟨gates, hprops, hpair, heq⟩
  exact ⟨gates, fun g hg => ⟨(hprops g hg).2.1, (hprops g hg).2.2.1, (hprops g hg).2.2.2⟩,
    (nodup_flatMap_toList_iff gates).mpr hpair, heq⟩

theorem isShallowCircuit_embedOp {κ ι : Type}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    (e : κ ↪ ι) {D : ℕ} {V : Op κ} (hV : IsShallowCircuit D V) :
    IsShallowCircuit D (embedOp e V) := by
  rcases hV with ⟨layers, hlen, hlay, rfl⟩
  exact ⟨layers.map (embedOp e),
    by simpa using hlen,
    fun L hL => by
      rcases List.mem_map.mp hL with ⟨L₀, hL₀, rfl⟩
      exact isTwoQubitLayer_embedOp e (hlay L₀ hL₀),
    embedOp_list_prod e layers⟩

/-! ## 4. Scoped Layers, Parallel Disjoint Circuit Execution, and Hypergraph Coloring -/

/-- A two-qubit layer whose active gate supports all lie inside `E : Finset ι`. -/
def IsScopedTwoQubitLayer {ι : Type} [Fintype ι] [DecidableEq ι]
    (E : Finset ι) (V : Op ι) : Prop :=
  ∃ gates : List (Finset ι × Op ι),
    (∀ g ∈ gates, g.1 ⊆ E ∧ g.1.card ≤ 2 ∧ g.2 ∈ Matrix.unitaryGroup (Bits ι) ℂ ∧
      SupportedOn g.1 g.2) ∧
    gates.Pairwise (fun g₁ g₂ => Disjoint g₁.1 g₂.1) ∧
    V = (gates.map Prod.snd).prod

theorem isScopedTwoQubitLayer_one {ι : Type} [Fintype ι] [DecidableEq ι] (E : Finset ι) :
    IsScopedTwoQubitLayer E (1 : Op ι) :=
  ⟨[], by simp, List.Pairwise.nil, rfl⟩

theorem IsScopedTwoQubitLayer.to_isTwoQubitLayer {ι : Type} [Fintype ι] [DecidableEq ι]
    {E : Finset ι} {V : Op ι} (h : IsScopedTwoQubitLayer E V) :
    IsTwoQubitLayer V := by
  rcases h with ⟨gates, hprops, hpair, heq⟩
  exact ⟨gates, fun g hg => ⟨(hprops g hg).2.1, (hprops g hg).2.2.1, (hprops g hg).2.2.2⟩,
    (nodup_flatMap_toList_iff gates).mpr hpair, heq⟩

theorem IsScopedTwoQubitLayer.supportedOn {ι : Type} [Fintype ι] [DecidableEq ι]
    {E : Finset ι} {V : Op ι} (h : IsScopedTwoQubitLayer E V) :
    SupportedOn E V := by
  rcases h with ⟨gates, hprops, _, rfl⟩
  apply supportedOn_list_prod E
  intro U hU
  rcases List.mem_map.mp hU with ⟨g, hg, rfl⟩
  exact supportedOn_mono (hprops g hg).1 (hprops g hg).2.2.2

private theorem disjoint_foldr_union {α ι : Type} [DecidableEq ι]
    (E₀ : Finset ι) (rs : List α) (E : α → Finset ι)
    (h : ∀ c ∈ rs, Disjoint E₀ (E c)) :
    Disjoint E₀ (rs.foldr (fun c acc => E c ∪ acc) ∅) := by
  induction rs with
  | nil => simp
  | cons c cs ihc =>
      simp only [List.foldr_cons, Finset.disjoint_union_right]
      exact ⟨h c List.mem_cons_self, ihc fun d hd => h d (List.mem_cons_of_mem _ hd)⟩

theorem isScopedTwoQubitLayer_list_prod {α ι : Type} [Fintype ι] [DecidableEq ι]
    (l : List α) (E : α → Finset ι) (H : α → Op ι)
    (hdisj : l.Pairwise (fun a b => Disjoint (E a) (E b)))
    (hH : ∀ a ∈ l, IsScopedTwoQubitLayer (E a) (H a)) :
    IsScopedTwoQubitLayer (l.foldr (fun b acc => E b ∪ acc) ∅) ((l.map H).prod) := by
  induction l with
  | nil =>
      simpa using isScopedTwoQubitLayer_one (∅ : Finset ι)
  | cons b rs ihr =>
      rcases List.pairwise_cons.mp hdisj with ⟨hb_disj, hrs_disj⟩
      rcases hH b List.mem_cons_self with ⟨g₁, hp₁, hpair₁, heq₁⟩
      rcases ihr hrs_disj (fun c hc => hH c (List.mem_cons_of_mem _ hc)) with
        ⟨g₂, hp₂, hpair₂, heq₂⟩
      refine ⟨g₁ ++ g₂, ?_, ?_, ?_⟩
      · intro g hg
        rcases List.mem_append.mp hg with hg₁ | hg₂
        · rcases hp₁ g hg₁ with ⟨hs, hc, hu, hsp⟩
          exact ⟨hs.trans Finset.subset_union_left, hc, hu, hsp⟩
        · rcases hp₂ g hg₂ with ⟨hs, hc, hu, hsp⟩
          exact ⟨hs.trans Finset.subset_union_right, hc, hu, hsp⟩
      · rw [List.pairwise_append]
        refine ⟨hpair₁, hpair₂, fun x hx y hy =>
          Disjoint.mono (hp₁ x hx).1 (hp₂ y hy).1
            (disjoint_foldr_union (E b) rs E hb_disj)⟩
      · simp [List.map_append, List.prod_append, heq₁, heq₂]

theorem isTwoQubitLayer_list_prod_of_scoped {α ι : Type} [Fintype ι] [DecidableEq ι]
    (l : List α) (E : α → Finset ι) (H : α → Op ι)
    (hdisj : l.Pairwise (fun a b => Disjoint (E a) (E b)))
    (hH : ∀ a ∈ l, IsScopedTwoQubitLayer (E a) (H a)) :
    IsTwoQubitLayer ((l.map H).prod) :=
  (isScopedTwoQubitLayer_list_prod l E H hdisj hH).to_isTwoQubitLayer

private theorem comm_with_list_prod_of_supportedOn {α ι : Type} [Fintype ι] [DecidableEq ι]
    (E₀ : Finset ι) {T₀ : Op ι} (hT₀ : SupportedOn E₀ T₀)
    (l : List α) (E : α → Finset ι) (H : α → Op ι)
    (hdisj : ∀ b ∈ l, Disjoint E₀ (E b))
    (hH : ∀ b ∈ l, SupportedOn (E b) (H b)) :
    T₀ * (l.map H).prod = (l.map H).prod * T₀ := by
  induction l with
  | nil => simp
  | cons b rest ih =>
      simp only [List.map_cons, List.prod_cons]
      have hcomm_b : T₀ * H b = H b * T₀ :=
        comm_of_supportedOn_disjoint (hdisj b List.mem_cons_self) hT₀
          (hH b List.mem_cons_self)
      have hcomm_rest : T₀ * (rest.map H).prod = (rest.map H).prod * T₀ :=
        ih (fun c hc => hdisj c (List.mem_cons_of_mem _ hc))
          (fun c hc => hH c (List.mem_cons_of_mem _ hc))
      calc
        T₀ * (H b * (rest.map H).prod) = (T₀ * H b) * (rest.map H).prod := (mul_assoc _ _ _).symm
        _ = (H b * T₀) * (rest.map H).prod := by rw [hcomm_b]
        _ = H b * (T₀ * (rest.map H).prod) := mul_assoc _ _ _
        _ = H b * ((rest.map H).prod * T₀) := by rw [hcomm_rest]
        _ = (H b * (rest.map H).prod) * T₀ := (mul_assoc _ _ _).symm

private theorem list_prod_mul_split_of_disjoint {α ι : Type} [Fintype ι] [DecidableEq ι]
    (l : List α) (E : α → Finset ι) (H T : α → Op ι)
    (hdisj : l.Pairwise (fun a b => Disjoint (E a) (E b)))
    (hH : ∀ a ∈ l, SupportedOn (E a) (H a))
    (hT : ∀ a ∈ l, SupportedOn (E a) (T a)) :
    (l.map fun a => H a * T a).prod = (l.map H).prod * (l.map T).prod := by
  induction l with
  | nil => simp
  | cons a rest ih =>
      rcases List.pairwise_cons.mp hdisj with ⟨h_head, h_rest⟩
      simp only [List.map_cons, List.prod_cons]
      rw [ih h_rest (fun b hb => hH b (List.mem_cons_of_mem _ hb))
        (fun b hb => hT b (List.mem_cons_of_mem _ hb))]
      have hcomm := comm_with_list_prod_of_supportedOn (E a) (hT a List.mem_cons_self)
        rest E H h_head (fun b hb => hH b (List.mem_cons_of_mem _ hb))
      calc
        (H a * T a) * ((rest.map H).prod * (rest.map T).prod)
            = H a * ((T a * (rest.map H).prod) * (rest.map T).prod) := by
                simp only [mul_assoc]
        _ = H a * (((rest.map H).prod * T a) * (rest.map T).prod) := by rw [hcomm]
        _ = (H a * (rest.map H).prod) * (T a * (rest.map T).prod) := by
              simp only [mul_assoc]

private theorem isShallowCircuit_list_padded {α ι : Type} [Fintype ι] [DecidableEq ι]
    (D : ℕ) (l : List α) (E : α → Finset ι) (L : α → List (Op ι))
    (hdisj : l.Pairwise (fun a b => Disjoint (E a) (E b)))
    (hlen : ∀ a ∈ l, (L a).length = D)
    (hscop : ∀ a ∈ l, ∀ V ∈ L a, IsScopedTwoQubitLayer (E a) V) :
    IsShallowCircuit D ((l.map fun a => (L a).prod).prod) := by
  induction D generalizing L with
  | zero =>
      have hone : (l.map fun a => (L a).prod).prod = 1 := by
        induction l with
        | nil => simp
        | cons a rest ih =>
            have hLa : L a = [] := List.eq_nil_of_length_eq_zero (hlen a List.mem_cons_self)
            rcases List.pairwise_cons.mp hdisj with ⟨_, h_rest⟩
            simp [hLa, ih h_rest (fun b hb => hlen b (List.mem_cons_of_mem _ hb))
              (fun b hb => hscop b (List.mem_cons_of_mem _ hb))]
      rw [hone]
      exact isShallowCircuit_zero_one
  | succ D ih =>
      let H : α → Op ι := fun a => (L a).headD 1
      let TL : α → List (Op ι) := fun a => (L a).tail
      have hdecomp : ∀ a ∈ l, (L a).prod = H a * (TL a).prod := by
        intro a ha
        cases hLa : L a with
        | nil =>
            have h0 := hlen a ha
            rw [hLa] at h0
            simp at h0
        | cons hd tl =>
            simp [H, TL, hLa]
      have hmap_eq : (l.map fun a => (L a).prod) =
          (l.map fun a => H a * (TL a).prod) :=
        List.map_congr_left hdecomp
      have hH_scop : ∀ a ∈ l, IsScopedTwoQubitLayer (E a) (H a) := by
        intro a ha
        cases hLa : L a with
        | nil =>
            have h0 := hlen a ha
            rw [hLa] at h0
            simp at h0
        | cons hd tl =>
            have hmem : hd ∈ L a := by simp [hLa]
            simpa [H, hLa] using hscop a ha hd hmem
      have hTL_len : ∀ a ∈ l, (TL a).length = D := by
        intro a ha
        have h1 := hlen a ha
        simp [TL, h1]
      have hTL_scop : ∀ a ∈ l, ∀ V ∈ TL a, IsScopedTwoQubitLayer (E a) V := by
        intro a ha V hV
        exact hscop a ha V (List.mem_of_mem_tail hV)
      have hH_supp : ∀ a ∈ l, SupportedOn (E a) (H a) :=
        fun a ha => (hH_scop a ha).supportedOn
      have hT_supp : ∀ a ∈ l, SupportedOn (E a) ((TL a).prod) := by
        intro a ha
        apply supportedOn_list_prod (E a)
        intro V hV
        exact (hTL_scop a ha V hV).supportedOn
      rw [hmap_eq, list_prod_mul_split_of_disjoint l E H (fun a => (TL a).prod)
        hdisj hH_supp hT_supp]
      have h1 : IsShallowCircuit 1 ((l.map H).prod) :=
        IsShallowCircuit.of_isTwoQubitLayer
          (isTwoQubitLayer_list_prod_of_scoped l E H hdisj hH_scop)
      have h2 : IsShallowCircuit D ((l.map fun a => (TL a).prod).prod) :=
        ih TL hTL_len hTL_scop
      simpa [Nat.add_comm 1 D] using h1.mul h2

/-- Parallel disjoint execution of local depth-`D` circuits on a list of pairwise disjoint
wire embeddings takes total depth at most `D`. -/
theorem isShallowCircuit_list_parallel {α ι : Type} [Fintype ι] [DecidableEq ι]
    (D : ℕ) (l : List α)
    (κ : α → Type) [∀ a, Fintype (κ a)] [∀ a, DecidableEq (κ a)]
    (e : ∀ a : α, κ a ↪ ι) (u : ∀ a : α, Op (κ a))
    (hdisj : l.Pairwise (fun a b =>
      Disjoint (Finset.univ.image (e a)) (Finset.univ.image (e b))))
    (hu : ∀ a ∈ l, IsShallowCircuit D (u a)) :
    IsShallowCircuit D ((l.map fun a => embedOp (e a) (u a)).prod) := by
  classical
  let chosen : ∀ a ∈ l, List (Op (κ a)) := fun a ha => (hu a ha).choose
  have hchosen_len : ∀ a (ha : a ∈ l), (chosen a ha).length ≤ D :=
    fun a ha => (hu a ha).choose_spec.1
  have hchosen_lay : ∀ a (ha : a ∈ l), ∀ L₀ ∈ chosen a ha, IsTwoQubitLayer L₀ :=
    fun a ha => (hu a ha).choose_spec.2.1
  have hchosen_prod : ∀ a (ha : a ∈ l), u a = (chosen a ha).prod :=
    fun a ha => (hu a ha).choose_spec.2.2
  let rawLayers : α → List (Op ι) := fun a =>
    if ha : a ∈ l then
      (chosen a ha).map (embedOp (e a))
    else
      []
  let padded : α → List (Op ι) := fun a =>
    rawLayers a ++ List.replicate (D - (rawLayers a).length) 1
  have hraw_eq : ∀ a (ha : a ∈ l), rawLayers a = (chosen a ha).map (embedOp (e a)) := by
    intro a ha
    dsimp only [rawLayers]
    simp only [ha, ↓reduceDIte]
  have hpadded_prod :
      (l.map fun a => embedOp (e a) (u a)) = (l.map fun a => (padded a).prod) := by
    refine List.map_congr_left fun a ha => ?_
    simp only [padded, hraw_eq a ha, List.prod_append, List.prod_replicate, one_pow, mul_one]
    rw [← embedOp_list_prod (e a), ← hchosen_prod a ha]
  rw [hpadded_prod]
  refine isShallowCircuit_list_padded D l (fun a => Finset.univ.image (e a)) padded hdisj ?_ ?_
  · intro a ha
    have hle : (rawLayers a).length ≤ D := by
      rw [hraw_eq a ha, List.length_map]
      exact hchosen_len a ha
    simp only [padded, List.length_append, List.length_replicate]
    omega
  · intro a ha V hV
    rcases List.mem_append.mp hV with hmem | hrep
    · rw [hraw_eq a ha] at hmem
      rcases List.mem_map.mp hmem with ⟨L₀, hL₀, rfl⟩
      rcases isTwoQubitLayer_embedOp_with_support (e a) (hchosen_lay a ha L₀ hL₀) with
        ⟨gates, hprops, hpair, heq⟩
      exact ⟨gates, hprops, hpair, heq⟩
    · have hV1 : V = 1 := List.eq_of_mem_replicate hrep
      subst hV1
      exact isScopedTwoQubitLayer_one _

/-- Greedy `(B + 1)`-coloring of any finite family of wire subsets whose pairwise intersection
conflict degree is bounded by `B`. -/
theorem exists_disjoint_coloring {α ι : Type} [DecidableEq α] [DecidableEq ι]
    (F : Finset α) (S : α → Finset ι) (B : ℕ)
    (hdeg : ∀ a ∈ F, (F.filter fun b => b ≠ a ∧ ¬ Disjoint (S a) (S b)).card ≤ B) :
    ∃ c : α → Fin (B + 1),
      ∀ a ∈ F, ∀ b ∈ F, a ≠ b → c a = c b → Disjoint (S a) (S b) := by
  induction F using Finset.induction_on with
  | empty =>
      exact ⟨fun _ => ⟨0, Nat.zero_lt_succ B⟩, by simp⟩
  | @insert a₀ F' ha₀ ih =>
      have hdeg' : ∀ a ∈ F', (F'.filter fun b => b ≠ a ∧ ¬ Disjoint (S a) (S b)).card ≤ B := by
        intro a ha
        refine (Finset.card_le_card ?_).trans (hdeg a (Finset.mem_insert_of_mem ha))
        intro b hb
        rw [Finset.mem_filter] at hb ⊢
        exact ⟨Finset.mem_insert_of_mem hb.1, hb.2⟩
      rcases ih hdeg' with ⟨c', hc'⟩
      let N : Finset α := F'.filter (fun b => ¬ Disjoint (S a₀) (S b))
      have hN_le : N.card ≤ B := by
        refine (Finset.card_le_card ?_).trans (hdeg a₀ (Finset.mem_insert_self a₀ F'))
        intro b hb
        rw [Finset.mem_filter] at hb ⊢
        exact ⟨Finset.mem_insert_of_mem hb.1, ⟨fun h => ha₀ (h ▸ hb.1), hb.2⟩⟩
      have hcard_lt : (N.image c').card < (Finset.univ : Finset (Fin (B + 1))).card := by
        calc
          (N.image c').card ≤ N.card := Finset.card_image_le
          _ ≤ B := hN_le
          _ < B + 1 := Nat.lt_succ_self B
          _ = (Finset.univ : Finset (Fin (B + 1))).card := by simp
      have hnonempty : ((Finset.univ : Finset (Fin (B + 1))) \ N.image c').Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
        exact (lt_irrefl _) (hcard_lt.trans_le (Finset.card_le_card h))
      rcases hnonempty with ⟨col₀, hcol₀⟩
      rw [Finset.mem_sdiff] at hcol₀
      refine ⟨Function.update c' a₀ col₀, ?_⟩
      intro a ha b hb hab hcab
      rcases Finset.mem_insert.mp ha with h_eq_a | ha'
      · subst h_eq_a
        rcases Finset.mem_insert.mp hb with h_eq_b | hb'
        · exact (hab h_eq_b.symm).elim
        · have hb_ne : b ≠ a := fun h => hab h.symm
          simp only [Function.update_self, Function.update_of_ne hb_ne] at hcab
          by_contra hndisj
          apply hcol₀.2
          rw [hcab]
          exact Finset.mem_image_of_mem c' (Finset.mem_filter.mpr ⟨hb', hndisj⟩)
      · rcases Finset.mem_insert.mp hb with h_eq_b | hb'
        · subst h_eq_b
          have ha_ne : a ≠ b := hab
          simp only [Function.update_of_ne ha_ne, Function.update_self] at hcab
          by_contra hndisj
          apply hcol₀.2
          rw [← hcab]
          exact Finset.mem_image_of_mem c'
            (Finset.mem_filter.mpr ⟨ha', fun hd => hndisj (Disjoint.symm hd)⟩)
        · have ha_ne : a ≠ a₀ := fun h => ha₀ (h ▸ ha')
          have hb_ne : b ≠ a₀ := fun h => ha₀ (h ▸ hb')
          simp only [Function.update_of_ne ha_ne, Function.update_of_ne hb_ne] at hcab
          exact hc' a ha' b hb' hab hcab

theorem matrix_diagonal_list_prod {α ι : Type} [Fintype ι] [DecidableEq ι]
    (l : List α) (d : α → Bits ι → ℂ) :
    (l.map fun a => Matrix.diagonal (d a)).prod =
      Matrix.diagonal (fun x => (l.map fun a => d a x).prod) := by
  induction l with
  | nil =>
      ext x y
      by_cases h : x = y
      · subst h; simp
      · simp [Matrix.one_apply_ne h, Matrix.diagonal_apply_ne _ h]
  | cons a rest ih =>
      simp [List.map_cons, List.prod_cons, ih, Matrix.diagonal_mul_diagonal]

/-- Any finite product of diagonal operators `Matrix.diagonal (d a) = embedOp (e a) (u a)`
whose wire supports have conflict degree at most `B` and local depth at most `D`
has total circuit depth at most `(B + 1) * D`. -/
theorem isShallowCircuit_colored_diagonal {α ι : Type}
    [DecidableEq α] [Fintype ι] [DecidableEq ι]
    (F : Finset α) (B D : ℕ)
    (κ : α → Type) [∀ a, Fintype (κ a)] [∀ a, DecidableEq (κ a)]
    (e : ∀ a : α, κ a ↪ ι) (u : ∀ a : α, Op (κ a)) (d : α → Bits ι → ℂ)
    (hdeg : ∀ a ∈ F,
      (F.filter fun b => b ≠ a ∧
        ¬ Disjoint (Finset.univ.image (e a)) (Finset.univ.image (e b))).card ≤ B)
    (hdiag : ∀ a ∈ F, Matrix.diagonal (d a) = embedOp (e a) (u a))
    (hu : ∀ a ∈ F, IsShallowCircuit D (u a)) :
    IsShallowCircuit ((B + 1) * D) (Matrix.diagonal (fun x => ∏ a ∈ F, d a x)) := by
  rcases exists_disjoint_coloring F (fun a => Finset.univ.image (e a)) B hdeg with ⟨c, hc⟩
  let classSet : Fin (B + 1) → Finset α := fun col => F.filter (fun a => c a = col)
  let classOp : Fin (B + 1) → Op ι := fun col =>
    ((classSet col).toList.map fun a => embedOp (e a) (u a)).prod
  have hclass_shallow : ∀ col : Fin (B + 1), IsShallowCircuit D (classOp col) := by
    intro col
    apply isShallowCircuit_list_parallel D (classSet col).toList κ e u
    · refine (Finset.nodup_toList (classSet col)).pairwise_of_forall_ne ?_
      intro a ha b hb hab
      rw [Finset.mem_toList, Finset.mem_filter] at ha hb
      exact hc a ha.1 b hb.1 hab (ha.2.trans hb.2.symm)
    · intro a ha
      rw [Finset.mem_toList, Finset.mem_filter] at ha
      exact hu a ha.1
  have hclass_eq : ∀ col : Fin (B + 1),
      classOp col = Matrix.diagonal (fun x => ∏ a ∈ classSet col, d a x) := by
    intro col
    dsimp only [classOp]
    have hmap : ((classSet col).toList.map fun a => embedOp (e a) (u a)) =
        ((classSet col).toList.map fun a => Matrix.diagonal (d a)) := by
      refine List.map_congr_left fun a ha => ?_
      rw [Finset.mem_toList, Finset.mem_filter] at ha
      exact (hdiag a ha.1).symm
    rw [hmap, matrix_diagonal_list_prod]
    congr 1
    funext x
    rw [Finset.prod_map_toList]
  have htotal : Matrix.diagonal (fun x => ∏ a ∈ F, d a x) =
      ((List.finRange (B + 1)).map classOp).prod := by
    have hmap : ((List.finRange (B + 1)).map classOp) =
        ((List.finRange (B + 1)).map fun col =>
          Matrix.diagonal (fun x => ∏ a ∈ classSet col, d a x)) :=
      List.map_congr_left fun col _ => hclass_eq col
    rw [hmap, matrix_diagonal_list_prod]
    congr 1
    funext x
    have hpart : (∏ col : Fin (B + 1), ∏ a ∈ classSet col, d a x) = ∏ a ∈ F, d a x := by
      simpa [classSet] using (Finset.prod_fiberwise_of_maps_to
        (s := F) (t := (Finset.univ : Finset (Fin (B + 1))))
        (g := c) (f := fun a => d a x) (fun _ _ => Finset.mem_univ _))
    rw [← hpart, Fin.prod_univ_def]
  rw [htotal]
  have hlist_shallow : ∀ (l : List (Fin (B + 1))),
      IsShallowCircuit (l.length * D) ((l.map classOp).prod) := by
    intro l
    induction l with
    | nil =>
        simpa using (isShallowCircuit_zero_one (ι := ι))
    | cons col rest ih =>
        simp only [List.map_cons, List.prod_cons, List.length_cons]
        have h1 := (hclass_shallow col).mul ih
        simpa [Nat.succ_mul, Nat.add_comm D (rest.length * D)] using h1
  simpa [List.length_finRange] using hlist_shallow (List.finRange (B + 1))

/-! ## 5. Global Clifford Algebra, Hadamards, and Invertible `𝔽_2`-Linear Permutations -/

theorem pauliOp_apply {ι : Type} [Fintype ι] [DecidableEq ι]
    (P : PauliWord ι) (x y : Bits ι) :
    pauliOp P x y = ∏ i : ι, TruthMines.Core.pauliMatrix (P i) (x i) (y i) := rfl

theorem isCliffordUnitary_one {ι : Type} [Fintype ι] [DecidableEq ι] :
    IsCliffordUnitary (1 : Op ι) := by
  refine ⟨OneMemClass.one_mem _, fun P => ⟨P, Or.inl ?_⟩⟩
  simp

theorem IsCliffordUnitary.mul {ι : Type} [Fintype ι] [DecidableEq ι]
    {C₁ C₂ : Op ι} (h₁ : IsCliffordUnitary C₁) (h₂ : IsCliffordUnitary C₂) :
    IsCliffordUnitary (C₁ * C₂) := by
  refine ⟨Submonoid.mul_mem _ h₁.1 h₂.1, fun P => ?_⟩
  rcases h₂.2 P with ⟨Q₁, hQ₁ | hQ₁⟩
  · rcases h₁.2 Q₁ with ⟨Q₂, hQ₂ | hQ₂⟩
    · refine ⟨Q₂, Or.inl ?_⟩
      calc
        (C₁ * C₂) * pauliOp P * (C₁ * C₂)ᴴ
            = C₁ * (C₂ * pauliOp P * C₂ᴴ) * C₁ᴴ := by
                simp [Matrix.conjTranspose_mul, mul_assoc]
        _ = pauliOp Q₂ := by rw [hQ₁, hQ₂]
    · refine ⟨Q₂, Or.inr ?_⟩
      calc
        (C₁ * C₂) * pauliOp P * (C₁ * C₂)ᴴ
            = C₁ * (C₂ * pauliOp P * C₂ᴴ) * C₁ᴴ := by
                simp [Matrix.conjTranspose_mul, mul_assoc]
        _ = -pauliOp Q₂ := by
              rw [hQ₁]
              simpa [Matrix.mul_neg, Matrix.neg_mul] using hQ₂
  · rcases h₁.2 Q₁ with ⟨Q₂, hQ₂ | hQ₂⟩
    · refine ⟨Q₂, Or.inr ?_⟩
      calc
        (C₁ * C₂) * pauliOp P * (C₁ * C₂)ᴴ
            = C₁ * (C₂ * pauliOp P * C₂ᴴ) * C₁ᴴ := by
                simp [Matrix.conjTranspose_mul, mul_assoc]
        _ = -(C₁ * pauliOp Q₁ * C₁ᴴ) := by
              rw [hQ₁]
              simp
        _ = -pauliOp Q₂ := by rw [hQ₂]
    · refine ⟨Q₂, Or.inl ?_⟩
      calc
        (C₁ * C₂) * pauliOp P * (C₁ * C₂)ᴴ
            = C₁ * (C₂ * pauliOp P * C₂ᴴ) * C₁ᴴ := by
                simp [Matrix.conjTranspose_mul, mul_assoc]
        _ = -(C₁ * pauliOp Q₁ * C₁ᴴ) := by
              rw [hQ₁]
              simp
        _ = pauliOp Q₂ := by rw [hQ₂, neg_neg]

theorem IsCliffordUnitary.list_prod {ι : Type} [Fintype ι] [DecidableEq ι]
    {l : List (Op ι)} (hl : ∀ C ∈ l, IsCliffordUnitary C) :
    IsCliffordUnitary l.prod := by
  induction l with
  | nil => simpa using (isCliffordUnitary_one (ι := ι))
  | cons C rest ih =>
      rw [List.prod_cons]
      exact (hl C List.mem_cons_self).mul
        (ih fun C' hC' => hl C' (List.mem_cons_of_mem _ hC'))

theorem isCliffordUnitary_embedOp {κ ι : Type}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    (e : κ ↪ ι) {C : Op κ} (hC : IsCliffordUnitary C) :
    IsCliffordUnitary (embedOp e C) := by
  classical
  refine ⟨embedOp_mem_unitaryGroup e hC.1, fun P => ?_⟩
  set S := Finset.univ.image e
  rcases hC.2 (P ∘ e) with ⟨Q_sub, hQ⟩
  let Q : PauliWord ι := fun i =>
    if h : ∃ k : κ, e k = i then Q_sub h.choose else P i
  have hQ_embed : ∀ k : κ, Q (e k) = Q_sub k := by
    intro k
    have h : ∃ k' : κ, e k' = e k := ⟨k, rfl⟩
    dsimp only [Q]
    simp only [h, ↓reduceDIte]
    congr 1
    exact e.injective h.choose_spec
  have hQ_out : ∀ i ∉ S, Q i = P i := by
    intro i hi
    have hne : ¬ ∃ k : κ, e k = i := by
      rintro ⟨k, rfl⟩
      exact hi (Finset.mem_image_of_mem e (Finset.mem_univ k))
    dsimp only [Q]
    simp only [hne, ↓reduceDIte]
  have hconj : ∀ x z : Bits ι,
      (embedOp e C * pauliOp P * (embedOp e C)ᴴ) x z =
        (∏ i ∈ Sᶜ, TruthMines.Core.pauliMatrix (P i) (x i) (z i)) *
          ((C * pauliOp (P ∘ e) * Cᴴ) (x ∘ e) (z ∘ e)) := by
    intro x z
    rw [embedOp_conjTranspose]
    simp only [Matrix.mul_apply, embedOp_apply, pauliOp_apply]
    have h1 : ∀ y₂ : Bits ι,
        (∑ y₁ : Bits ι,
          (if ∀ i ∉ S, x i = y₁ i then C (x ∘ e) (y₁ ∘ e) else 0) *
            ∏ i : ι, TruthMines.Core.pauliMatrix (P i) (y₁ i) (y₂ i)) =
        ∑ b₁ : Bits κ,
          C (x ∘ e) b₁ *
            ∏ i : ι, TruthMines.Core.pauliMatrix (P i) (patchBits e x b₁ i) (y₂ i) := by
      intro y₂
      have hrew :
          (∑ y₁ : Bits ι,
            (if ∀ i ∉ S, x i = y₁ i then C (x ∘ e) (y₁ ∘ e) else 0) *
              ∏ i : ι, TruthMines.Core.pauliMatrix (P i) (y₁ i) (y₂ i)) =
          ∑ y₁ : Bits ι,
            if ∀ i ∉ S, y₁ i = x i then
              C (x ∘ e) (y₁ ∘ e) * ∏ i : ι, TruthMines.Core.pauliMatrix (P i) (y₁ i) (y₂ i)
            else 0 := by
        refine Finset.sum_congr rfl fun y₁ _ => ?_
        by_cases hy₁ : ∀ i ∉ S, y₁ i = x i
        · have hx₁ : ∀ i ∉ S, x i = y₁ i := fun i hi => (hy₁ i hi).symm
          split_ifs; ring
        · have hx₁ : ¬ ∀ i ∉ S, x i = y₁ i := fun hc => hy₁ fun i hi => (hc i hi).symm
          split_ifs; ring
      rw [hrew, sum_agree_outside_image e x]
      refine Finset.sum_congr rfl fun b₁ _ => ?_
      exact congr_arg (fun t => C (x ∘ e) t * _) (patchBits_comp_embed e x b₁)
    have h1_sum :
        (∑ y₂ : Bits ι,
          (∑ y₁ : Bits ι,
            (if ∀ i ∉ S, x i = y₁ i then C (x ∘ e) (y₁ ∘ e) else 0) *
              ∏ i : ι, TruthMines.Core.pauliMatrix (P i) (y₁ i) (y₂ i)) *
          (if ∀ i ∉ S, y₂ i = z i then Cᴴ (y₂ ∘ e) (z ∘ e) else 0)) =
        ∑ y₂ : Bits ι,
          (∑ b₁ : Bits κ,
            C (x ∘ e) b₁ *
              ∏ i : ι, TruthMines.Core.pauliMatrix (P i) (patchBits e x b₁ i) (y₂ i)) *
          (if ∀ i ∉ S, y₂ i = z i then Cᴴ (y₂ ∘ e) (z ∘ e) else 0) :=
      Finset.sum_congr rfl fun y₂ _ => by rw [h1 y₂]
    rw [h1_sum]
    have h2 :
        (∑ y₂ : Bits ι,
          (∑ b₁ : Bits κ,
            C (x ∘ e) b₁ *
              ∏ i : ι, TruthMines.Core.pauliMatrix (P i) (patchBits e x b₁ i) (y₂ i)) *
          (if ∀ i ∉ S, y₂ i = z i then Cᴴ (y₂ ∘ e) (z ∘ e) else 0)) =
        ∑ b₂ : Bits κ,
          (∑ b₁ : Bits κ,
            C (x ∘ e) b₁ *
              ∏ i : ι, TruthMines.Core.pauliMatrix (P i) (patchBits e x b₁ i)
                (patchBits e z b₂ i)) *
          Cᴴ b₂ (z ∘ e) := by
      have hrew :
          (∑ y₂ : Bits ι,
            (∑ b₁ : Bits κ,
              C (x ∘ e) b₁ *
                ∏ i : ι, TruthMines.Core.pauliMatrix (P i) (patchBits e x b₁ i) (y₂ i)) *
            (if ∀ i ∉ S, y₂ i = z i then Cᴴ (y₂ ∘ e) (z ∘ e) else 0)) =
          ∑ y₂ : Bits ι,
            if ∀ i ∉ S, y₂ i = z i then
              (∑ b₁ : Bits κ,
                C (x ∘ e) b₁ *
                  ∏ i : ι, TruthMines.Core.pauliMatrix (P i) (patchBits e x b₁ i) (y₂ i)) *
                Cᴴ (y₂ ∘ e) (z ∘ e)
            else 0 := by
        refine Finset.sum_congr rfl fun y₂ _ => ?_
        split_ifs <;> ring
      rw [hrew, sum_agree_outside_image e z]
      refine Finset.sum_congr rfl fun b₂ _ => ?_
      exact congr_arg (fun t => _ * Cᴴ t (z ∘ e)) (patchBits_comp_embed e z b₂)
    rw [h2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b₂ _ => ?_
    rw [← mul_assoc, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b₁ _ => ?_
    have hsplit :
        (∏ i : ι, TruthMines.Core.pauliMatrix (P i) (patchBits e x b₁ i) (patchBits e z b₂ i)) =
        (∏ i ∈ Sᶜ, TruthMines.Core.pauliMatrix (P i) (x i) (z i)) *
          (∏ k : κ, TruthMines.Core.pauliMatrix (P (e k)) (b₁ k) (b₂ k)) := by
      rw [← Finset.prod_compl_mul_prod S]
      congr 1
      · refine Finset.prod_congr rfl fun i hi => ?_
        rw [Finset.mem_compl] at hi
        rw [patchBits_outside e x b₁ hi, patchBits_outside e z b₂ hi]
      · rw [Finset.prod_image (fun k₁ _ k₂ _ h => e.injective h)]
        refine Finset.prod_congr rfl fun k _ => ?_
        rw [patchBits_embed, patchBits_embed]
    rw [hsplit]
    have hPe : (∏ k : κ, TruthMines.Core.pauliMatrix (P (e k)) (b₁ k) (b₂ k)) =
        (∏ k : κ, TruthMines.Core.pauliMatrix ((P ∘ e) k) (b₁ k) (b₂ k)) := rfl
    rw [hPe]
    ring
  have hrecomb : ∀ x z : Bits ι,
      (∏ i ∈ Sᶜ, TruthMines.Core.pauliMatrix (P i) (x i) (z i)) *
        pauliOp Q_sub (x ∘ e) (z ∘ e) =
      pauliOp Q x z := by
    intro x z
    rw [pauliOp_apply, pauliOp_apply, ← Finset.prod_compl_mul_prod S]
    congr 1
    · refine Finset.prod_congr rfl fun i hi => ?_
      rw [Finset.mem_compl] at hi
      rw [hQ_out i hi]
    · rw [Finset.prod_image (fun k₁ _ k₂ _ h => e.injective h)]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [hQ_embed k]
      rfl
  rcases hQ with hpos | hneg
  · refine ⟨Q, Or.inl ?_⟩
    ext x z
    rw [hconj x z, hpos, hrecomb x z]
  · refine ⟨Q, Or.inr ?_⟩
    ext x z
    rw [hconj x z, hneg, Matrix.neg_apply, mul_neg, hrecomb x z, Matrix.neg_apply]

/-- Single-wire wire embedding `Fin 1 ↪ ι` selecting wire `i`. -/
def singleWireEmb {ι : Type} (i : ι) : Fin 1 ↪ ι :=
  ⟨fun _ => i, fun a b _ => Subsingleton.elim a b⟩

/-- Single-qubit `2 × 2` Hadamard operator on `Op (Fin 1)`. -/
def hadamard1 : Op (Fin 1) :=
  Matrix.of fun x y =>
    (((Real.sqrt 2 : ℂ))⁻¹) *
      (if x 0 = 1 ∧ y 0 = 1 then (-1 : ℂ) else 1)

theorem hadamard1_conjTranspose : hadamard1ᴴ = hadamard1 := by
  ext x y
  simp only [Matrix.conjTranspose_apply, hadamard1, Matrix.of_apply, star_mul', star_inv₀]
  have hsqrt : star (Real.sqrt 2 : ℂ) = (Real.sqrt 2 : ℂ) := Complex.conj_ofReal _
  rw [hsqrt]
  by_cases hx : x 0 = 1 <;> by_cases hy : y 0 = 1 <;> simp [hx, hy]

theorem hadamard1_sq : hadamard1 * hadamard1 = 1 := by
  have hb0 : ∀ b : Bits (Fin 1), b 0 = 0 ∨ b 0 = 1 := by
    intro b
    have h := (b 0).isLt
    rcases b 0 with ⟨v, hv⟩
    interval_cases v
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hsum : ∀ F : Bits (Fin 1) → ℂ,
      (∑ z : Bits (Fin 1), F z) = F (fun _ => 0) + F (fun _ => 1) := by
    intro F
    let e : Fin 2 ≃ Bits (Fin 1) :=
      { toFun := fun b _ => b
        invFun := fun z => z 0
        left_inv := fun _ => rfl
        right_inv := fun z => funext fun i => by rw [Subsingleton.elim i 0] }
    rw [← Equiv.sum_comp e, Fin.sum_univ_two]
    rfl
  have hsqrt_sq : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) * (2 : ℂ) = 1 := by
    have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      norm_cast
      exact Real.mul_self_sqrt (by norm_num)
    have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by
      intro hc
      rw [hc, zero_mul] at h2
      norm_num at h2
    rw [← h2]
    field_simp [hne]
  ext x y
  rw [Matrix.mul_apply, hsum]
  rcases hb0 x with hx | hx <;> rcases hb0 y with hy | hy
  · have hxy : x = y := funext fun i => by rw [Subsingleton.elim i 0, hx, hy]
    subst hxy
    simp only [hadamard1, Matrix.of_apply, hx, Matrix.one_apply_eq]
    calc
      (Real.sqrt 2 : ℂ)⁻¹ * 1 * ((Real.sqrt 2 : ℂ)⁻¹ * 1) +
          (Real.sqrt 2 : ℂ)⁻¹ * 1 * ((Real.sqrt 2 : ℂ)⁻¹ * 1)
          = (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ * (2 : ℂ) := by ring
      _ = 1 := hsqrt_sq
  · have hxy : x ≠ y := fun hc => by have h0 := congr_fun hc 0; rw [hx, hy] at h0; revert h0; decide
    simp [hadamard1, hx, hy, Matrix.one_apply_ne hxy]
  · have hxy : x ≠ y := fun hc => by have h0 := congr_fun hc 0; rw [hx, hy] at h0; revert h0; decide
    simp [hadamard1, hx, hy, Matrix.one_apply_ne hxy]
  · have hxy : x = y := funext fun i => by rw [Subsingleton.elim i 0, hx, hy]
    subst hxy
    simp only [hadamard1, Matrix.of_apply, hx, Matrix.one_apply_eq]
    calc
      (Real.sqrt 2 : ℂ)⁻¹ * 1 * ((Real.sqrt 2 : ℂ)⁻¹ * 1) +
          (Real.sqrt 2 : ℂ)⁻¹ * (-1) * ((Real.sqrt 2 : ℂ)⁻¹ * (-1))
          = (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ * (2 : ℂ) := by ring
      _ = 1 := hsqrt_sq

theorem hadamard1_mem_unitaryGroup : hadamard1 ∈ Matrix.unitaryGroup (Bits (Fin 1)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, hadamard1_conjTranspose,
    hadamard1_sq]

theorem isCliffordUnitary_hadamard1 : IsCliffordUnitary hadamard1 := by
  refine ⟨hadamard1_mem_unitaryGroup, fun P => ?_⟩
  let e : Fin 2 ≃ Bits (Fin 1) :=
    { toFun := fun b _ => b
      invFun := fun z => z 0
      left_inv := fun _ => rfl
      right_inv := fun z => funext fun i => by rw [Subsingleton.elim i 0] }
  have hsum : ∀ F : Bits (Fin 1) → ℂ,
      (∑ z : Bits (Fin 1), F z) = F (fun _ => 0) + F (fun _ => 1) := by
    intro F
    rw [← Equiv.sum_comp e, Fin.sum_univ_two]
    rfl
  have hprod : ∀ Q : PauliWord (Fin 1), ∀ x y : Bits (Fin 1),
      pauliOp Q x y = TruthMines.Core.pauliMatrix (Q 0) (x 0) (y 0) := by
    intro Q x y
    simp [pauliOp]
  have hsqrt_sq : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) * (2 : ℂ) = 1 := by
    have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      norm_cast
      exact Real.mul_self_sqrt (by norm_num)
    have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by
      intro hc
      rw [hc, zero_mul] at h2
      norm_num at h2
    rw [← h2]
    field_simp [hne]
  have hentry : ∀ (a : Fin 4) (bx by_ : Fin 2),
      (∑ z₂ : Bits (Fin 1),
        (∑ z₁ : Bits (Fin 1),
          hadamard1 (fun _ => bx) z₁ * TruthMines.Core.pauliMatrix a (z₁ 0) (z₂ 0)) *
        hadamard1 z₂ (fun _ => by_)) =
      if a = 0 then TruthMines.Core.pauliMatrix 0 bx by_
      else if a = 1 then TruthMines.Core.pauliMatrix 3 bx by_
      else if a = 2 then -TruthMines.Core.pauliMatrix 2 bx by_
      else TruthMines.Core.pauliMatrix 1 bx by_ := by
    intro a bx by_
    rw [hsum]
    simp only [hsum]
    fin_cases a <;> fin_cases bx <;> fin_cases by_ <;>
      norm_num [hadamard1, TruthMines.Core.pauliMatrix] <;>
      try first
      | linear_combination hsqrt_sq
      | linear_combination -hsqrt_sq
      | linear_combination Complex.I * hsqrt_sq
      | linear_combination -Complex.I * hsqrt_sq
  generalize hP0 : P 0 = a
  have hPx : ∀ x y : Bits (Fin 1),
      (hadamard1 * pauliOp P * hadamard1ᴴ) x y =
        (∑ z₂ : Bits (Fin 1),
          (∑ z₁ : Bits (Fin 1),
            hadamard1 (fun _ => x 0) z₁ * TruthMines.Core.pauliMatrix a (z₁ 0) (z₂ 0)) *
          hadamard1 z₂ (fun _ => y 0)) := by
    intro x y
    rw [hadamard1_conjTranspose]
    simp only [Matrix.mul_apply, hprod, hP0]
    rfl
  fin_cases a
  · refine ⟨fun _ => 0, Or.inl ?_⟩
    ext x y; rw [hPx, hentry, hprod]; simp
  · refine ⟨fun _ => 3, Or.inl ?_⟩
    ext x y; rw [hPx, hentry, hprod]; simp
  · refine ⟨fun _ => 2, Or.inr ?_⟩
    ext x y; rw [hPx, hentry, Matrix.neg_apply, hprod]; simp
  · refine ⟨fun _ => 1, Or.inl ?_⟩
    ext x y; rw [hPx, hentry, hprod]; simp

/-- Single-wire Hadamard gate on wire `i : ι`. -/
def singleH {ι : Type} [Fintype ι] [DecidableEq ι] (i : ι) : Op ι :=
  embedOp (singleWireEmb i) hadamard1

theorem isTwoQubitLayer_singleH {ι : Type} [Fintype ι] [DecidableEq ι] (i : ι) :
    IsTwoQubitLayer (singleH i) :=
  isTwoQubitLayer_embedOp_of_card_le_two (singleWireEmb i) (by simp) hadamard1_mem_unitaryGroup

theorem isShallowCircuit_singleH {ι : Type} [Fintype ι] [DecidableEq ι] (i : ι) :
    IsShallowCircuit 1 (singleH i) :=
  IsShallowCircuit.of_isTwoQubitLayer (isTwoQubitLayer_singleH i)

theorem isCliffordUnitary_singleH {ι : Type} [Fintype ι] [DecidableEq ι] (i : ι) :
    IsCliffordUnitary (singleH i) :=
  isCliffordUnitary_embedOp (singleWireEmb i) isCliffordUnitary_hadamard1

/-! ## 6. Invertible `𝔽_2`-Linear Computational-Basis Permutations -/

/-- Computational-basis permutation unitary on `Op ι` induced by a `ZMod 2`-linear
automorphism `L : (ι → ZMod 2) ≃ₗ[ZMod 2] (ι → ZMod 2)`. -/
def linearPermOp {ι : Type} [Fintype ι] [DecidableEq ι]
    (L : (ι → ZMod 2) ≃ₗ[ZMod 2] (ι → ZMod 2)) : Op ι :=
  Matrix.of fun x y =>
    if bitsEquivZMod2 ι x = L (bitsEquivZMod2 ι y) then 1 else 0

theorem linearPermOp_apply {ι : Type} [Fintype ι] [DecidableEq ι]
    (L : (ι → ZMod 2) ≃ₗ[ZMod 2] (ι → ZMod 2)) (x y : Bits ι) :
    linearPermOp L x y =
      if bitsEquivZMod2 ι x = L (bitsEquivZMod2 ι y) then 1 else 0 := rfl

theorem linearPermOp_mulVec {ι : Type} [Fintype ι] [DecidableEq ι]
    (L : (ι → ZMod 2) ≃ₗ[ZMod 2] (ι → ZMod 2)) (ψ : State ι) (x : Bits ι) :
    (linearPermOp L *ᵥ ψ) x =
      ψ ((bitsEquivZMod2 ι).symm (L.symm (bitsEquivZMod2 ι x))) := by
  simp only [Matrix.mulVec, dotProduct, linearPermOp_apply]
  set y₀ : Bits ι := (bitsEquivZMod2 ι).symm (L.symm (bitsEquivZMod2 ι x))
  rw [Finset.sum_eq_single y₀]
  · have hy₀ : bitsEquivZMod2 ι x = L (bitsEquivZMod2 ι y₀) := by
      simp [y₀]
    simp only [hy₀, ↓reduceIte, one_mul]
  · intro y _ hy
    have hne : bitsEquivZMod2 ι x ≠ L (bitsEquivZMod2 ι y) := by
      intro hc
      apply hy
      apply (bitsEquivZMod2 ι).injective
      simp [y₀, hc]
    simp only [hne, ↓reduceIte, zero_mul]
  · intro h; exact (h (Finset.mem_univ y₀)).elim

@[simp]
theorem linearPermOp_refl {ι : Type} [Fintype ι] [DecidableEq ι] :
    linearPermOp (LinearEquiv.refl (ZMod 2) (ι → ZMod 2)) = (1 : Op ι) := by
  ext x y
  rw [linearPermOp_apply, Matrix.one_apply]
  split_ifs with h₁ h₂ h₂
  · rfl
  · exfalso; exact h₂ ((bitsEquivZMod2 ι).injective h₁)
  · exfalso; exact h₁ (congr_arg (bitsEquivZMod2 ι) h₂)
  · rfl

@[simp]
theorem linearPermOp_conjTranspose {ι : Type} [Fintype ι] [DecidableEq ι]
    (L : (ι → ZMod 2) ≃ₗ[ZMod 2] (ι → ZMod 2)) :
    (linearPermOp L)ᴴ = linearPermOp L.symm := by
  ext x y
  simp only [Matrix.conjTranspose_apply, linearPermOp_apply]
  by_cases h : bitsEquivZMod2 ι x = L.symm (bitsEquivZMod2 ι y)
  · have h' : bitsEquivZMod2 ι y = L (bitsEquivZMod2 ι x) := by simp [h]
    split_ifs; simp
  · have h' : ¬ bitsEquivZMod2 ι y = L (bitsEquivZMod2 ι x) := fun hc => h (by simp [hc])
    split_ifs; simp

theorem linearPermOp_mul {ι : Type} [Fintype ι] [DecidableEq ι]
    (L₁ L₂ : (ι → ZMod 2) ≃ₗ[ZMod 2] (ι → ZMod 2)) :
    linearPermOp L₁ * linearPermOp L₂ = linearPermOp (L₂.trans L₁) := by
  ext x z
  simp only [Matrix.mul_apply, linearPermOp_apply]
  set y₀ : Bits ι := (bitsEquivZMod2 ι).symm (L₁.symm (bitsEquivZMod2 ι x))
  rw [Finset.sum_eq_single y₀]
  · have hy₀ : bitsEquivZMod2 ι x = L₁ (bitsEquivZMod2 ι y₀) := by simp [y₀]
    have hcond : (bitsEquivZMod2 ι y₀ = L₂ (bitsEquivZMod2 ι z)) ↔
        (bitsEquivZMod2 ι x = (L₂.trans L₁) (bitsEquivZMod2 ι z)) := by
      simp only [y₀, Equiv.apply_symm_apply, LinearEquiv.trans_apply]
      exact ⟨fun h => by rw [← h, LinearEquiv.apply_symm_apply],
        fun h => by rw [h, LinearEquiv.symm_apply_apply]⟩
    rw [ite_eq_left (hy₀), one_mul]
    by_cases h : bitsEquivZMod2 ι x = (L₂.trans L₁) (bitsEquivZMod2 ι z)
    · rw [ite_eq_left ((hcond.mpr h)), ite_eq_left (h)]
    · have h' : ¬ bitsEquivZMod2 ι y₀ = L₂ (bitsEquivZMod2 ι z) := fun hc => h (hcond.mp hc)
      rw [ite_eq_right (h'), ite_eq_right (h)]
  · intro y _ hy
    have hne : bitsEquivZMod2 ι x ≠ L₁ (bitsEquivZMod2 ι y) := by
      intro hc
      apply hy
      apply (bitsEquivZMod2 ι).injective
      simp [y₀, hc]
    rw [ite_eq_right (hne), zero_mul]
  · intro h; exact (h (Finset.mem_univ y₀)).elim

theorem linearPermOp_mem_unitaryGroup {ι : Type} [Fintype ι] [DecidableEq ι]
    (L : (ι → ZMod 2) ≃ₗ[ZMod 2] (ι → ZMod 2)) :
    linearPermOp L ∈ Matrix.unitaryGroup (Bits ι) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
    linearPermOp_conjTranspose, linearPermOp_mul, LinearEquiv.self_trans_symm, linearPermOp_refl]

private def pauliXBit (a : Fin 4) : ZMod 2 :=
  if a = 1 ∨ a = 2 then 1 else 0

private def pauliZBit (a : Fin 4) : ZMod 2 :=
  if a = 2 ∨ a = 3 then 1 else 0

private def sympToPauli (xb zb : ZMod 2) : Fin 4 :=
  if xb = 0 then (if zb = 0 then 0 else 3) else (if zb = 0 then 1 else 2)

private theorem sympToPauli_xb (xb zb : ZMod 2) :
    pauliXBit (sympToPauli xb zb) = xb := by
  rcases zmod2_eq_zero_or_one xb with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one zb with rfl | rfl <;> rfl

private theorem sympToPauli_zb (xb zb : ZMod 2) :
    pauliZBit (sympToPauli xb zb) = zb := by
  rcases zmod2_eq_zero_or_one xb with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one zb with rfl | rfl <;> rfl

private theorem pauliMatrix_zmod2_entry (a : Fin 4) (bx by_ : ZMod 2) :
    TruthMines.Core.pauliMatrix a (zmod2ToBit bx) (zmod2ToBit by_) =
      if bx = by_ + pauliXBit a then
        (if pauliXBit a = 1 ∧ pauliZBit a = 1 then Complex.I else 1) *
          (if pauliZBit a * by_ = 1 then (-1 : ℂ) else 1)
      else 0 := by
  have h11 : ((1 : ZMod 2) + 1) = 0 := by decide
  fin_cases a <;>
    rcases zmod2_eq_zero_or_one bx with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one by_ with rfl | rfl <;>
    simp [TruthMines.Core.pauliMatrix, pauliXBit, pauliZBit, zmod2ToBit, h11]

private theorem zmod2_sign_prod {ι : Type} [Fintype ι] (f : ι → ZMod 2) :
    (∏ i : ι, (if f i = 1 then (-1 : ℂ) else 1)) =
      if (∑ i : ι, f i) = 1 then (-1 : ℂ) else 1 := by
  classical
  have h11 : ((1 : ZMod 2) + 1) = 0 := by decide
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty =>
      have h0 : ((0 : ZMod 2) = 1) ↔ False := by decide
      simp [h0]
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih]
      rcases zmod2_eq_zero_or_one (f a) with hfa | hfa <;>
        rcases zmod2_eq_zero_or_one (∑ x ∈ s, f x) with hfs | hfs <;>
        rw [hfa, hfs] <;> simp [h11]

private theorem card_and_eq_sum_mul_zmod2 {ι : Type} [Fintype ι]
    (a c : ι → ZMod 2) :
    (((Finset.univ.filter fun i : ι => a i = 1 ∧ c i = 1).card : ℕ) : ZMod 2) =
      ∑ i : ι, a i * c i := by
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases zmod2_eq_zero_or_one (a i) with hai | hai <;>
    rcases zmod2_eq_zero_or_one (c i) with hci | hci <;>
    rw [hai, hci] <;> norm_num

private theorem pow_I_sign_of_zmod2_eq {k₁ k₂ : ℕ}
    (h : (k₁ : ZMod 2) = (k₂ : ZMod 2)) :
    Complex.I ^ k₁ = Complex.I ^ k₂ ∨ Complex.I ^ k₁ = -(Complex.I ^ k₂) := by
  have hmod : k₁ % 2 = k₂ % 2 := by
    have hval := congr_arg ZMod.val h
    simpa [ZMod.val_natCast] using hval
  have hdecomp : ∀ k : ℕ, Complex.I ^ k = ((-1 : ℂ) ^ (k / 2)) * Complex.I ^ (k % 2) := by
    intro k
    conv_lhs => rw [← Nat.div_add_mod k 2]
    rw [pow_add, pow_mul, Complex.I_sq]
  rw [hdecomp k₁, hdecomp k₂, hmod]
  rcases Nat.even_or_odd (k₁ / 2) with he₁ | ho₁ <;>
    rcases Nat.even_or_odd (k₂ / 2) with he₂ | ho₂
  · rw [he₁.neg_one_pow, he₂.neg_one_pow]; exact Or.inl rfl
  · rw [he₁.neg_one_pow, ho₂.neg_one_pow]; exact Or.inr (by ring)
  · rw [ho₁.neg_one_pow, he₂.neg_one_pow]; exact Or.inr (by ring)
  · rw [ho₁.neg_one_pow, ho₂.neg_one_pow]; exact Or.inl rfl

theorem isCliffordUnitary_linearPermOp {ι : Type} [Fintype ι] [DecidableEq ι]
    (L : (ι → ZMod 2) ≃ₗ[ZMod 2] (ι → ZMod 2)) :
    IsCliffordUnitary (linearPermOp L) := by
  refine ⟨linearPermOp_mem_unitaryGroup L, fun P => ?_⟩
  let xP : ι → ZMod 2 := fun i => pauliXBit (P i)
  let zP : ι → ZMod 2 := fun i => pauliZBit (P i)
  let zQ : ι → ZMod 2 := fun i => ∑ j : ι, zP j * L.symm (Pi.single i 1) j
  let xQ : ι → ZMod 2 := L xP
  let Q : PauliWord ι := fun i => sympToPauli (xQ i) (zQ i)
  have hxQ : ∀ i : ι, pauliXBit (Q i) = xQ i := fun i => sympToPauli_xb _ _
  have hzQ : ∀ i : ι, pauliZBit (Q i) = zQ i := fun i => sympToPauli_zb _ _
  have hxQ_fn : (fun i => pauliXBit (Q i)) = xQ := funext hxQ
  have hdual : ∀ v : ι → ZMod 2, (∑ i : ι, zQ i * v i) = ∑ j : ι, zP j * L.symm v j := by
    intro v
    dsimp only [zQ]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hv : v = ∑ i : ι, v i • Pi.single i (1 : ZMod 2) := by
      ext k; simp [Pi.single_apply]
    have hLv : L.symm v j = ∑ i : ι, v i * L.symm (Pi.single i 1) j := by
      conv_lhs => rw [hv]
      rw [map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [LinearEquiv.map_smul, Pi.smul_apply, smul_eq_mul]
    rw [hLv, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hpauli_zmod2 : ∀ (R : PauliWord ι) (vx vy : ι → ZMod 2),
      pauliOp R ((bitsEquivZMod2 ι).symm vx) ((bitsEquivZMod2 ι).symm vy) =
        if vx = vy + (fun i => pauliXBit (R i)) then
          (Complex.I ^
            (Finset.univ.filter fun i : ι =>
              pauliXBit (R i) = 1 ∧ pauliZBit (R i) = 1).card) *
            (if (∑ i : ι, pauliZBit (R i) * vy i) = 1 then (-1 : ℂ) else 1)
        else 0 := by
    intro R vx vy
    rw [pauliOp_apply]
    have hrew :
        (∏ i : ι, TruthMines.Core.pauliMatrix (R i)
          (((bitsEquivZMod2 ι).symm vx) i) (((bitsEquivZMod2 ι).symm vy) i)) =
        ∏ i : ι,
          if vx i = vy i + pauliXBit (R i) then
            (if pauliXBit (R i) = 1 ∧ pauliZBit (R i) = 1 then Complex.I else 1) *
              (if pauliZBit (R i) * vy i = 1 then (-1 : ℂ) else 1)
          else 0 :=
      Finset.prod_congr rfl fun i _ => pauliMatrix_zmod2_entry (R i) (vx i) (vy i)
    rw [hrew]
    by_cases heq : vx = vy + (fun i => pauliXBit (R i))
    · have h1 : ∀ i : ι, vx i = vy i + pauliXBit (R i) := fun i => congr_fun heq i
      have hprod_eq :
          (∏ i : ι,
            if vx i = vy i + pauliXBit (R i) then
              (if pauliXBit (R i) = 1 ∧ pauliZBit (R i) = 1 then Complex.I else 1) *
                (if pauliZBit (R i) * vy i = 1 then (-1 : ℂ) else 1)
            else 0) =
          (∏ i : ι, if pauliXBit (R i) = 1 ∧ pauliZBit (R i) = 1 then Complex.I else 1) *
            (∏ i : ι, if pauliZBit (R i) * vy i = 1 then (-1 : ℂ) else 1) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [ite_eq_left ((h1 i))]
      have hI_prod :
          (∏ i : ι, if pauliXBit (R i) = 1 ∧ pauliZBit (R i) = 1 then Complex.I else 1) =
            Complex.I ^ (Finset.univ.filter fun i : ι =>
              pauliXBit (R i) = 1 ∧ pauliZBit (R i) = 1).card := by
        rw [← Finset.prod_filter]
        simp
      rw [hprod_eq, hI_prod, zmod2_sign_prod, ite_eq_left (heq)]
    · rw [ite_eq_right (heq)]
      have hne : ∃ i₀ : ι, vx i₀ ≠ vy i₀ + pauliXBit (R i₀) := by
        by_contra hc
        push Not at hc
        exact heq (funext fun i => hc i)
      rcases hne with ⟨i₀, hi₀⟩
      exact Finset.prod_eq_zero (Finset.mem_univ i₀)
        (ite_eq_right (hi₀))
  have hconj_apply : ∀ (A : Op ι) (x y : Bits ι),
      (linearPermOp L * A * (linearPermOp L)ᴴ) x y =
        A ((bitsEquivZMod2 ι).symm (L.symm (bitsEquivZMod2 ι x)))
          ((bitsEquivZMod2 ι).symm (L.symm (bitsEquivZMod2 ι y))) := by
    intro A x y
    rw [linearPermOp_conjTranspose]
    simp only [Matrix.mul_apply, linearPermOp_apply]
    set y' := (bitsEquivZMod2 ι).symm (L.symm (bitsEquivZMod2 ι y))
    set x' := (bitsEquivZMod2 ι).symm (L.symm (bitsEquivZMod2 ι x))
    rw [Finset.sum_eq_single y']
    · have hy' : bitsEquivZMod2 ι y' = L.symm (bitsEquivZMod2 ι y) := by simp [y']
      simp only [hy', ↓reduceIte, mul_one]
      rw [Finset.sum_eq_single x']
      · have hx' : bitsEquivZMod2 ι x = L (bitsEquivZMod2 ι x') := by simp [x']
        simp only [hx', ↓reduceIte, one_mul]
      · intro u _ hu
        have hne : bitsEquivZMod2 ι x ≠ L (bitsEquivZMod2 ι u) := by
          intro hc; apply hu; apply (bitsEquivZMod2 ι).injective; simp [x', hc]
        simp only [hne, ↓reduceIte, zero_mul]
      · intro h; exact (h (Finset.mem_univ x')).elim
    · intro v _ hv
      have hne : bitsEquivZMod2 ι v ≠ L.symm (bitsEquivZMod2 ι y) := by
        intro hc; apply hv; apply (bitsEquivZMod2 ι).injective; simp [y', hc]
      simp only [hne, ↓reduceIte, mul_zero]
    · intro h; exact (h (Finset.mem_univ y')).elim
  have hmod :
      (((Finset.univ.filter fun i : ι =>
        pauliXBit (P i) = 1 ∧ pauliZBit (P i) = 1).card : ℕ) : ZMod 2) =
      (((Finset.univ.filter fun i : ι =>
        pauliXBit (Q i) = 1 ∧ pauliZBit (Q i) = 1).card : ℕ) : ZMod 2) := by
    rw [card_and_eq_sum_mul_zmod2, card_and_eq_sum_mul_zmod2]
    have hsumQ : (∑ i : ι, pauliXBit (Q i) * pauliZBit (Q i)) = ∑ i : ι, xQ i * zQ i :=
      Finset.sum_congr rfl fun i _ => by rw [hxQ i, hzQ i]
    rw [hsumQ]
    calc
      (∑ i : ι, xP i * zP i) = ∑ i : ι, zP i * L.symm (L xP) i := by simp [mul_comm]
      _ = ∑ i : ι, zQ i * L xP i := (hdual (L xP)).symm
      _ = ∑ i : ι, xQ i * zQ i := Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rcases pow_I_sign_of_zmod2_eq hmod with hI | hI
  · refine ⟨Q, Or.inl ?_⟩
    ext x y
    rw [hconj_apply, hpauli_zmod2]
    have hxy : x = (bitsEquivZMod2 ι).symm (bitsEquivZMod2 ι x) := by simp
    have hyy : y = (bitsEquivZMod2 ι).symm (bitsEquivZMod2 ι y) := by simp
    conv_rhs => rw [hxy, hyy, hpauli_zmod2]
    have hcond : (L.symm (bitsEquivZMod2 ι x) = L.symm (bitsEquivZMod2 ι y) + xP) ↔
        (bitsEquivZMod2 ι x = bitsEquivZMod2 ι y + (fun i => pauliXBit (Q i))) := by
      rw [hxQ_fn]
      exact ⟨fun h => by simpa [map_add] using congr_arg L h,
        fun h => by
          have h' := congr_arg L.symm h
          simpa [map_add, xQ] using h'⟩
    have hdot : (∑ i : ι, pauliZBit (Q i) * bitsEquivZMod2 ι y i) =
        ∑ i : ι, zP i * L.symm (bitsEquivZMod2 ι y) i := by
      simp_rw [hzQ]
      exact hdual (bitsEquivZMod2 ι y)
    rw [hI, hdot]
    by_cases hc : bitsEquivZMod2 ι x = bitsEquivZMod2 ι y + (fun i => pauliXBit (Q i))
    · have hc' : L.symm (bitsEquivZMod2 ι x) = L.symm (bitsEquivZMod2 ι y) + xP := hcond.mpr hc
      rw [ite_eq_left (hc'), ite_eq_left (hc)]
    · have hc' : ¬ L.symm (bitsEquivZMod2 ι x) = L.symm (bitsEquivZMod2 ι y) + xP :=
        fun h => hc (hcond.mp h)
      rw [ite_eq_right (hc'), ite_eq_right (hc)]
  · refine ⟨Q, Or.inr ?_⟩
    ext x y
    rw [hconj_apply, hpauli_zmod2, Matrix.neg_apply]
    have hxy : x = (bitsEquivZMod2 ι).symm (bitsEquivZMod2 ι x) := by simp
    have hyy : y = (bitsEquivZMod2 ι).symm (bitsEquivZMod2 ι y) := by simp
    conv_rhs => rw [hxy, hyy, hpauli_zmod2]
    have hcond : (L.symm (bitsEquivZMod2 ι x) = L.symm (bitsEquivZMod2 ι y) + xP) ↔
        (bitsEquivZMod2 ι x = bitsEquivZMod2 ι y + (fun i => pauliXBit (Q i))) := by
      rw [hxQ_fn]
      exact ⟨fun h => by simpa [map_add] using congr_arg L h,
        fun h => by
          have h' := congr_arg L.symm h
          simpa [map_add, xQ] using h'⟩
    have hdot : (∑ i : ι, pauliZBit (Q i) * bitsEquivZMod2 ι y i) =
        ∑ i : ι, zP i * L.symm (bitsEquivZMod2 ι y) i := by
      simp_rw [hzQ]
      exact hdual (bitsEquivZMod2 ι y)
    rw [hI, hdot]
    by_cases hc : bitsEquivZMod2 ι x = bitsEquivZMod2 ι y + (fun i => pauliXBit (Q i))
    · have hc' : L.symm (bitsEquivZMod2 ι x) = L.symm (bitsEquivZMod2 ι y) + xP := hcond.mpr hc
      rw [ite_eq_left (hc'), ite_eq_left (hc)]
      ring
    · have hc' : ¬ L.symm (bitsEquivZMod2 ι x) = L.symm (bitsEquivZMod2 ι y) + xP :=
        fun h => hc (hcond.mp h)
      rw [ite_eq_right (hc'), ite_eq_right (hc), neg_zero]

end TruthMines.Results.MagicHierarchyGaugedCollapse
