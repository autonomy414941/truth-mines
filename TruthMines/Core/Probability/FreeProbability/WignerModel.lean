/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.WignerWalkGraphs
public import TruthMines.Core.Probability.FreeProbability.GUEModel
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.IdentDistrib

/-! # Infinite independent Hermitian Wigner entries and actual walk expectations

The upper triangular entries come from one countably infinite sequence,
with each unordered edge assigned its native distinct natural-number index.
The square-prefix pairing of natural numbers permits strong-law control
without imposing a triangular-array independence hypothesis.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Finset Equiv MeasureTheory ProbabilityTheory Complex Matrix
open scoped BigOperators
namespace TruthMines.Core.Probability.Wigner

/-- A symmetric natural-number address for an unordered matrix entry. -/
def entryIndex (i j : ℕ) : ℕ := Nat.pair (min i j) (max i j)

theorem entryIndex_comm (i j : ℕ) : entryIndex i j=entryIndex j i := by
  simp [entryIndex,min_comm,max_comm]

theorem entryIndex_eq_iff (i j k l : ℕ) :
    entryIndex i j=entryIndex k l ↔ (i=k ∧ j=l) ∨ (i=l ∧ j=k) := by
  rw [entryIndex,entryIndex,Nat.pair_eq_pair]
  rcases le_total i j with h|h <;> rcases le_total k l with h'|h'
  · rw [min_eq_left h,max_eq_right h,min_eq_left h',max_eq_right h']
    omega
  · rw [min_eq_left h,max_eq_right h,min_eq_right h',max_eq_left h']
    omega
  · rw [min_eq_right h,max_eq_left h,min_eq_left h',max_eq_right h']
    omega
  · rw [min_eq_right h,max_eq_left h,min_eq_right h',max_eq_left h']
    omega

theorem entryIndex_lt_square {N : ℕ} (i j : Fin N) : entryIndex i j<N^2 := by
  have h := Nat.pair_lt_max_add_one_sq (min i.val j.val) (max i.val j.val)
  rw [max_eq_right (min_le_max)] at h
  exact h.trans_le (Nat.pow_le_pow_left (by omega) _)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- A sample of the unnormalized zero-diagonal Hermitian Wigner matrix. -/
def orientedValue (i j : ℕ) (z : ℂ) : ℂ :=
  if i < j then z else if j < i then star z else 0

theorem orientedValue_reverse (i j : ℕ) (z : ℂ) :
    orientedValue j i z=star (orientedValue i j z) := by
  unfold orientedValue
  rcases lt_trichotomy i j with h|rfl|h
  · simp [h,not_lt.mpr h.le]
  · simp
  · simp [h,not_lt.mpr h.le]

theorem orientedValue_norm_le (i j : ℕ) (z : ℂ) : ‖orientedValue i j z‖≤‖z‖ := by
  unfold orientedValue
  split_ifs <;> simp

theorem measurable_orientedValue (i j : ℕ) : Measurable (orientedValue i j) := by
  unfold orientedValue
  split_ifs <;> fun_prop

theorem orientedValue_reverse_mul (i j : ℕ) (hne : i≠j) (z : ℂ) :
    orientedValue i j z*orientedValue j i z=(‖z‖^2:ℝ) := by
  rw [orientedValue_reverse]
  rcases lt_or_gt_of_ne hne with h|h
  · simp [orientedValue,h,not_lt.mpr h.le,Complex.mul_conj,Complex.sq_norm]
  · simp [orientedValue,h,not_lt.mpr h.le,mul_comm,Complex.mul_conj,Complex.sq_norm]

def zeroDiagMatrix (X : ℕ→Ω→ℂ) (N : ℕ) (ω : Ω) : Matrix (Fin N) (Fin N) ℂ :=
  fun i j => orientedValue i.val j.val (X (entryIndex i.val j.val) ω)

theorem zeroDiagMatrix_hermitian (X : ℕ→Ω→ℂ) (N : ℕ) (ω : Ω) :
    (zeroDiagMatrix X N ω).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply,zeroDiagMatrix,entryIndex_comm j.val i.val,
    orientedValue_reverse i.val j.val,star_star]

/-- True normalized Hermitian Wigner matrix including the independent real diagonal. -/
def wignerMatrix (X : ℕ→Ω→ℂ) (D : ℕ→Ω→ℝ) (N : ℕ) (ω : Ω) :
    Matrix (Fin N) (Fin N) ℂ :=
  ((Real.sqrt N)⁻¹:ℂ) • (zeroDiagMatrix X N ω + Matrix.diagonal (fun i=> (D i.val ω:ℂ)))

theorem wignerMatrix_hermitian (X : ℕ→Ω→ℂ) (D : ℕ→Ω→ℝ) (N : ℕ) (ω : Ω) :
    (wignerMatrix X D N ω).IsHermitian := by
  ext i j
  simp only [wignerMatrix,Matrix.conjTranspose_apply,Matrix.smul_apply,Matrix.add_apply,
    smul_eq_mul,star_mul,star_add,Complex.star_def,Complex.conj_ofReal,Complex.conj_inv]
  have h := congrFun (congrFun (zeroDiagMatrix_hermitian X N ω) i) j
  simp only [Matrix.conjTranspose_apply,Complex.star_def] at h
  rw [h,mul_comm (_ + _) _]
  apply congrArg (fun z : ℂ => ((Real.sqrt N:ℂ)⁻¹) * z)
  apply congrArg (fun z : ℂ => zeroDiagMatrix X N ω i j + z)
  by_cases hh : i=j <;> simp [Matrix.diagonal_apply,hh,eq_comm]

variable {α : Type*} [Fintype α] {N : ℕ}

/-- Actual edge index on the native distinct-vertex walk graph. -/
def walkEdgeIndex (x : α→Fin N) : Sym2 (WalkVertex x)→ℕ :=
  Sym2.lift ⟨fun a b => entryIndex a.val.val b.val.val,
    fun a b => entryIndex_comm _ _⟩

theorem walkEdgeIndex_injective (x : α→Fin N) : Function.Injective (walkEdgeIndex x) := by
  intro e f
  induction e using Sym2.inductionOn with
  | _ a b =>
    induction f using Sym2.inductionOn with
    | _ c d =>
      simp only [walkEdgeIndex,Sym2.lift_mk,entryIndex_eq_iff,Sym2.eq_iff,Subtype.ext_iff,Fin.ext_iff]
      exact id

theorem walkEdgeIndex_apply (γ : Perm α) (x : α→Fin N) (i : α) :
    walkEdgeIndex x (walkEdge γ x i)=entryIndex (x i).val (x (γ i)).val := rfl

def walkProduct (X : ℕ→Ω→ℂ) (γ : Perm α) (x : α→Fin N) (ω : Ω) : ℂ :=
  ∏ i, zeroDiagMatrix X N ω (x i) (x (γ i))

def edgeFactor (γ : Perm α) (x : α→Fin N) (e : Sym2 (WalkVertex x)) (z : ℂ) : ℂ := by
  classical
  exact ∏ i∈edgeFiber γ x e,
    orientedValue (x i).val (x (γ i)).val z

theorem measurable_edgeFactor (γ : Perm α) (x : α→Fin N) (e : Sym2 (WalkVertex x)) :
    Measurable (edgeFactor γ x e) := by
  classical
  unfold edgeFactor
  exact Finset.measurable_fun_prod _ (fun i _ => measurable_orientedValue _ _)

theorem measurable_walkProduct (X : ℕ→Ω→ℂ) (hX : ∀ j,Measurable (X j))
    (γ : Perm α) (x : α→Fin N) : Measurable (walkProduct X γ x) := by
  unfold walkProduct
  exact Finset.measurable_fun_prod _ (fun i _ => (measurable_orientedValue _ _).comp (hX _))

theorem walkProduct_norm_le (X : ℕ→Ω→ℂ) (C : ℝ) (hC : 0≤C)
    (hX : ∀ j ω,‖X j ω‖≤C) (γ : Perm α) (x : α→Fin N) (ω : Ω) :
    ‖walkProduct X γ x ω‖≤C^(Fintype.card α) := by
  unfold walkProduct
  rw [norm_prod,← card_univ (α:=α),← prod_const]
  exact prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun _ _ =>
    (orientedValue_norm_le _ _ _).trans (hX _ _))

theorem integral_walkProduct_factor (X : ℕ→Ω→ℂ)
    (hI : iIndepFun X μ) (hM : ∀ j,Measurable (X j))
    (γ : Perm α) (x : α→Fin N) :
    ∫ ω,walkProduct X γ x ω ∂μ =
      ∏ e∈walkEdges γ x, ∫ ω,edgeFactor γ x e (X (walkEdgeIndex x e) ω) ∂μ := by
  classical
  have heq (ω : Ω) : walkProduct X γ x ω =
      ∏ e∈walkEdges γ x,edgeFactor γ x e (X (walkEdgeIndex x e) ω) := by
    unfold walkProduct edgeFactor
    rw [← prod_fiberwise_of_maps_to (g:=walkEdge γ x) (t:=walkEdges γ x)
      (fun i _ => walkEdges_mem γ x i)]
    apply prod_congr rfl
    intro e he
    have hf : univ.filter (fun i => walkEdge γ x i=e)=edgeFiber γ x e := by
      ext i
      simp [mem_edgeFiber]
    apply prod_congr hf
    intro i hi
    have hj : i∈edgeFiber γ x e := hf ▸ hi
    rw [← (mem_edgeFiber γ x e i).mp hj,walkEdgeIndex_apply]
    rfl
  rw [show walkProduct X γ x = fun ω =>
        ∏ e : walkEdges γ x,edgeFactor γ x e.val (X (walkEdgeIndex x e.val) ω) from
      funext (fun ω=> (heq ω).trans (Finset.prod_coe_sort _ _).symm),
    ← Finset.prod_coe_sort]
  exact (hI.precomp (show Function.Injective (fun e : walkEdges γ x =>
      walkEdgeIndex x e.val) from (walkEdgeIndex_injective x).comp Subtype.val_injective)
    ).integral_fun_prod_comp (fun e => (hM _).aemeasurable) (fun e =>
      (measurable_edgeFactor γ x e.val).aestronglyMeasurable)

theorem integral_walkProduct_zero_of_single (X : ℕ→Ω→ℂ)
    (hI : iIndepFun X μ) (hM : ∀ j,Measurable (X j))
    (hZ : ∀ j,∫ ω,X j ω ∂μ=0)
    (γ : Perm α) (x : α→Fin N) (e : Sym2 (WalkVertex x)) (he : e∈walkEdges γ x)
    (hs : edgeMultiplicity γ x e=1) : ∫ ω,walkProduct X γ x ω ∂μ=0 := by
  classical
  rw [integral_walkProduct_factor X hI hM]
  apply prod_eq_zero he
  unfold edgeMultiplicity at hs
  obtain ⟨i,hi⟩ := card_eq_one.mp hs
  have hf (z : ℂ) : edgeFactor γ x e z=orientedValue (x i).val (x (γ i)).val z := by
    unfold edgeFactor
    rw [hi,prod_singleton]
  simp_rw [hf,orientedValue]
  split_ifs <;> simp [hZ,Complex.star_def,integral_conj]

theorem edgeMultiplicity_pos (γ : Perm α) (x : α→Fin N)
    (e : Sym2 (WalkVertex x)) (he : e∈walkEdges γ x) : 0<edgeMultiplicity γ x e := by
  classical
  obtain ⟨i,hi⟩ := (mem_walkEdges_iff γ x e).mp he
  exact card_pos.mpr ⟨i,(mem_edgeFiber γ x e i).mpr hi⟩

theorem integral_walkProduct_eq_one_of_tree (X : ℕ→Ω→ℂ)
    (hI : iIndepFun X μ) (hM : ∀ j,Measurable (X j))
    (hV : ∀ j,∫ ω,‖X j ω‖^2 ∂μ=1)
    (γ : Perm α) (x : α→Fin N)
    (ht : (walkGraph γ x).IsTree)
    (he : ∀ i,walkEdge γ x i∈(walkGraph γ x).edgeSet)
    (h2 : ∀ e∈walkEdges γ x,edgeMultiplicity γ x e=2) :
    ∫ ω,walkProduct X γ x ω ∂μ=1 := by
  classical
  rw [integral_walkProduct_factor X hI hM]
  apply prod_eq_one
  intro e hm
  obtain ⟨i,rfl⟩ := (mem_walkEdges_iff γ x e).mp hm
  obtain ⟨j,hj₁,hj₂⟩ := walk_bridge_reverse γ x ht id γ (fun _=>rfl) i (he i)
  simp only [id] at hj₁ hj₂
  have hne : x i ≠ x (γ i) := by
    intro hh
    have hh' : walkVertex x i=walkVertex x (γ i) := Subtype.ext hh
    have ha : (walkGraph γ x).Adj (walkVertex x i) (walkVertex x (γ i)) := he i
    exact (walkGraph γ x).loopless.irrefl _ (hh' ▸ ha)
  have hji : j≠i := by intro hh; subst j; exact hne hj₁
  have hcard := h2 _ hm
  unfold edgeMultiplicity at hcard
  have hf : edgeFiber γ x (walkEdge γ x i)={i,j} := by
    symm
    apply eq_of_subset_of_card_le
    · intro k hk
      rcases mem_insert.mp hk with rfl|hk
      · exact (mem_edgeFiber γ x _ _).mpr rfl
      · obtain rfl := mem_singleton.mp hk
        rw [mem_edgeFiber,walkEdge_eq_iff]
        exact Or.inr ⟨hj₁,hj₂⟩
    · simpa [hji,hji.symm] using hcard.le
  have hf' (z : ℂ) : edgeFactor γ x (walkEdge γ x i) z= (‖z‖^2:ℝ) := by
    unfold edgeFactor
    rw [hf,prod_insert (show i∉({j}:Finset α) from fun h=>hji.symm (mem_singleton.mp h)),prod_singleton]
    change orientedValue (x i).val (x (γ i)).val z *
      orientedValue (x j).val (x (γ j)).val z=_
    rw [hj₁,hj₂]
    exact orientedValue_reverse_mul _ _ (fun hh=>hne (Fin.ext hh)) z
  simp_rw [hf']
  rw [integral_complex_ofReal,hV]
  norm_num

end TruthMines.Core.Probability.Wigner
end
