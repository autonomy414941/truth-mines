import Mathlib.Data.Fintype.Basic
import TruthMines.TutteFiveFlowConjecture.ThreeEdgeCutOrbit

/-!
# Universal `(ZMod 5)` Degree-`5` Boundary Partition-Weight Formula

Proves the exact `11`-parameter inclusion-exclusion partition formula
(`exists_degreeFive_partition_weights`) for nowhere-zero `(ZMod 5)`-circulations at any degree-`5`
vertex `w` of any finite oriented multigraph `H` with non-loop incident edges
`incidentEdges H w = {e 0, e 1, e 2, e 3, e 4}`.

Because every integer partition of `5` with no singleton blocks has shape either `5` (`1` partition)
or `2 + 3` (`10` partitions, indexed by the `10` unordered pairs `{pairFst p, pairSnd p} ⊂ Fin 5`),
there exist `11` integer invariants `α₀ : ℤ` and `α : Fin 10 → ℤ` depending only on `(H, w, e)`
such that for every nowhere-zero zero-sum boundary vector `x : Fin 5 → ZMod 5`
(`∀ i, x i ≠ 0`, `∑ i, x i = 0`), the exact number of nowhere-zero `(ZMod 5)`-circulations on `H`
with outgoing boundary `x` at `w` equals

  `α₀ + ∑ p : Fin 10, (if x (pairFst p) + x (pairSnd p) = 0 then α p else 0)`.
-/

set_option autoImplicit false

namespace TruthMines.TutteFiveFlowConjecture

open scoped BigOperators
open TruthMines.TutteFiveFlowUnitVectors

/-- First coordinate of the `p`-th unordered pair in `Fin 5` (`0 ≤ pairFst p < pairSnd p < 5`). -/
def pairFst : Fin 10 → Fin 5
  | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 0 | ⟨3, _⟩ => 0
  | ⟨4, _⟩ => 1 | ⟨5, _⟩ => 1 | ⟨6, _⟩ => 1
  | ⟨7, _⟩ => 2 | ⟨8, _⟩ => 2
  | ⟨9, _⟩ => 3

/-- Second coordinate of the `p`-th unordered pair in `Fin 5` (`0 ≤ pairFst p < pairSnd p < 5`). -/
def pairSnd : Fin 10 → Fin 5
  | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 3 | ⟨3, _⟩ => 4
  | ⟨4, _⟩ => 2 | ⟨5, _⟩ => 3 | ⟨6, _⟩ => 4
  | ⟨7, _⟩ => 3 | ⟨8, _⟩ => 4
  | ⟨9, _⟩ => 4

lemma pairFst_lt_pairSnd : ∀ p : Fin 10, pairFst p < pairSnd p := by decide

lemma exists_pairIndex_of_lt :
    ∀ i j : Fin 5, i < j → ∃ p : Fin 10, pairFst p = i ∧ pairSnd p = j := by decide

/-- Nowhere-zero `(ZMod 5)`-circulations on `H` realizing the exact outgoing boundary vector
`x : Fin 5 → ZMod 5` along `e : Fin 5 → E` at vertex `w`. -/
noncomputable def rayFlows5 {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (H : OrientedGraph V E) (w : V) (e : Fin 5 → E) (x : Fin 5 → ZMod 5) :
    Finset (E → ZMod 5) :=
  letI := Classical.decPred (fun φ : E → ZMod 5 =>
    IsCirculation H φ ∧ (∀ d : E, φ d ≠ 0) ∧
    ∀ i : Fin 5, outFromVertex H w φ (e i) = x i)
  Finset.univ.filter (fun φ : E → ZMod 5 =>
    IsCirculation H φ ∧ (∀ d : E, φ d ≠ 0) ∧
    ∀ i : Fin 5, outFromVertex H w φ (e i) = x i)

/-- Conservation of signed outgoing flow `outFromVertex H w φ` at a degree-`5` vertex `w` with
distinct non-loop incident edges `{e 0, e 1, e 2, e 3, e 4}`. -/
lemma sum_outFromVertex_degreeFive_eq_zero
    {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {H : OrientedGraph V E} {w : V} {e : Fin 5 → E}
    (he_inj : Function.Injective e)
    (hinc : incidentEdges H w = {e 0, e 1, e 2, e 3, e 4})
    (hloop : ∀ i : Fin 5, H.src (e i) ≠ H.dst (e i))
    {φ : E → ZMod 5} (hφ : IsCirculation H φ) :
    outFromVertex H w φ (e 0) + outFromVertex H w φ (e 1) +
      outFromVertex H w φ (e 2) + outFromVertex H w φ (e 3) +
      outFromVertex H w φ (e 4) = 0 := by
  have hB_eq : (Finset.univ : Finset (Fin 5)).image e = {e 0, e 1, e 2, e 3, e 4} := by
    have hu : (Finset.univ : Finset (Fin 5)) = {0, 1, 2, 3, 4} := by decide
    rw [hu]; simp
  have hpt : ∀ d : E,
      (if H.src d = w then φ d else 0) - (if H.dst d = w then φ d else 0) =
        if d ∈ (Finset.univ : Finset (Fin 5)).image e then outFromVertex H w φ d else 0 := by
    intro d
    by_cases hmem : d ∈ (Finset.univ : Finset (Fin 5)).image e
    · rcases Finset.mem_image.mp hmem with ⟨i, _, rfl⟩
      have hd_inc : e i ∈ incidentEdges H w := hinc.symm ▸ (hB_eq ▸ hmem)
      simp only [hmem, ↓reduceIte, outFromVertex]
      rcases (Finset.mem_filter.mp hd_inc).2 with hd | hs
      · have hns : H.src (e i) ≠ w := fun h => hloop i (h.trans hd.symm)
        simp [hd, hns]
      · have hnd : H.dst (e i) ≠ w := fun h => hloop i (hs.trans h.symm)
        simp [hs, hnd]
    · have hnot_inc : d ∉ incidentEdges H w := fun h => hmem (hB_eq.symm ▸ (hinc ▸ h))
      have hnd : H.dst d ≠ w := fun h =>
        hnot_inc (Finset.mem_filter.mpr ⟨Finset.mem_univ d, Or.inl h⟩)
      have hns : H.src d ≠ w := fun h =>
        hnot_inc (Finset.mem_filter.mpr ⟨Finset.mem_univ d, Or.inr h⟩)
      simp [hmem, hns, hnd]
  have hsum_zero :
      ∑ d : E, ((if H.src d = w then φ d else 0) - (if H.dst d = w then φ d else 0)) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter, hφ w, sub_self]
  rw [Finset.sum_congr rfl (fun d _ => hpt d), ← Finset.sum_filter] at hsum_zero
  have hfeq :
      Finset.univ.filter (fun d : E => d ∈ (Finset.univ : Finset (Fin 5)).image e) =
        (Finset.univ : Finset (Fin 5)).image e := by
    ext d; simp
  rw [hfeq, Finset.sum_image (fun i _ j _ hij => he_inj hij)] at hsum_zero
  have hu : (Finset.univ : Finset (Fin 5)) = {0, 1, 2, 3, 4} := by decide
  rw [hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton] at hsum_zero
  simpa only [add_assoc] using hsum_zero

private def symRel5 (r01 r02 r03 r04 r12 r13 r14 r23 r24 r34 : Bool) (i j : Fin 5) : Bool :=
  match i.1, j.1 with
  | 0, 0 => true | 1, 1 => true | 2, 2 => true | 3, 3 => true | 4, 4 => true
  | 0, 1 => r01  | 1, 0 => r01
  | 0, 2 => r02  | 2, 0 => r02
  | 0, 3 => r03  | 3, 0 => r03
  | 0, 4 => r04  | 4, 0 => r04
  | 1, 2 => r12  | 2, 1 => r12
  | 1, 3 => r13  | 3, 1 => r13
  | 1, 4 => r14  | 4, 1 => r14
  | 2, 3 => r23  | 3, 2 => r23
  | 2, 4 => r24  | 4, 2 => r24
  | 3, 4 => r34  | 4, 3 => r34
  | _, _ => false

private def pairSplitRel (p : Fin 10) (i j : Fin 5) : Bool :=
  ((i == pairFst p || i == pairSnd p) == (j == pairFst p || j == pairSnd p))

private lemma symRel5_classify (r01 r02 r03 r04 r12 r13 r14 r23 r24 r34 : Bool) :
    (∀ a b c : Fin 5,
      symRel5 r01 r02 r03 r04 r12 r13 r14 r23 r24 r34 a b = true →
      symRel5 r01 r02 r03 r04 r12 r13 r14 r23 r24 r34 b c = true →
      symRel5 r01 r02 r03 r04 r12 r13 r14 r23 r24 r34 a c = true) →
    (∃ i₀ : Fin 5, ∀ j : Fin 5,
      symRel5 r01 r02 r03 r04 r12 r13 r14 r23 r24 r34 i₀ j = decide (j = i₀)) ∨
    (∀ i j : Fin 5,
      symRel5 r01 r02 r03 r04 r12 r13 r14 r23 r24 r34 i j = true) ∨
    (∃ p : Fin 10, ∀ i j : Fin 5,
      symRel5 r01 r02 r03 r04 r12 r13 r14 r23 r24 r34 i j = pairSplitRel p i j) := by
  decide +revert

private lemma pairSplitRel_inj :
    ∀ p q : Fin 10, (∀ i j : Fin 5, pairSplitRel p i j = pairSplitRel q i j) → p = q := by
  decide

private lemma pairSplitRel_not_all :
    ∀ p : Fin 10, ¬ (∀ i j : Fin 5, pairSplitRel p i j = true) := by
  decide

private lemma singleton_not_all :
    ∀ i₀ : Fin 5, ¬ (∀ i j : Fin 5, (if i = i₀ then decide (j = i₀) else true) = true ∧
      decide (j = i₀) = true) := by
  decide

private lemma reflTransGen_adjIn_symm5 {V E : Type} (H : OrientedGraph V E) (F : Finset E)
    {u v : V} (h : Relation.ReflTransGen (AdjIn H F) u v) :
    Relation.ReflTransGen (AdjIn H F) v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hbc ih =>
    have hcb : AdjIn H F c b := by
      rcases hbc with ⟨e, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · exact ⟨e, he, Or.inr ⟨h1, h2⟩⟩
      · exact ⟨e, he, Or.inl ⟨h1, h2⟩⟩
    exact (Relation.ReflTransGen.single hcb).trans ih

private lemma pairSplit_singleton_disjoint :
    ∀ (i₀ : Fin 5) (p : Fin 10), ¬ (∀ j : Fin 5, pairSplitRel p i₀ j = decide (j = i₀)) := by
  decide

private lemma all_singleton_disjoint :
    ∀ i₀ : Fin 5, ¬ (∀ j : Fin 5, true = decide (j = i₀)) := by
  decide

private lemma filter_pairSplit_fst (p : Fin 10) :
    (Finset.univ : Finset (Fin 5)).filter (fun j => pairSplitRel p (pairFst p) j = true) =
      {pairFst p, pairSnd p} := by
  revert p; decide

private lemma filter_pairSplit_cases (p : Fin 10) (i : Fin 5) :
    (Finset.univ : Finset (Fin 5)).filter (fun j => pairSplitRel p i j = true) =
      {pairFst p, pairSnd p} ∨
    (Finset.univ : Finset (Fin 5)).filter (fun j => pairSplitRel p i j = true) =
      Finset.univ \ {pairFst p, pairSnd p} := by
  revert p i; decide

private lemma symRel5_of_bool_symm (bRel : Fin 5 → Fin 5 → Bool)
    (hrefl : ∀ a : Fin 5, bRel a a = true)
    (hsym : ∀ a b : Fin 5, bRel a b = bRel b a) :
    ∀ a b : Fin 5,
      symRel5 (bRel 0 1) (bRel 0 2) (bRel 0 3) (bRel 0 4)
        (bRel 1 2) (bRel 1 3) (bRel 1 4)
        (bRel 2 3) (bRel 2 4) (bRel 3 4) a b = bRel a b := by
  have hf5 : ∀ k : Fin 5, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by decide
  intro a b
  rcases hf5 a with rfl | rfl | rfl | rfl | rfl <;>
  rcases hf5 b with rfl | rfl | rfl | rfl | rfl <;>
  first
  | exact (hrefl _).symm
  | rfl
  | exact hsym _ _

/-- **Universal `(ZMod 5)` Degree-`5` Boundary Partition-Weight Formula**:
at any degree-`5` vertex `w` of any finite oriented multigraph `H` with `5` distinct non-loop
incident edges `incidentEdges H w = {e 0, e 1, e 2, e 3, e 4}`, there exist `11` integer invariants
`α₀ : ℤ` and `α : Fin 10 → ℤ` depending only on `(H, w, e)` such that for every nowhere-zero
zero-sum vector `x : Fin 5 → ZMod 5`,
`((rayFlows5 H w e x).card : ℤ) = α₀ + ∑ p : Fin 10, (if x (pairFst p) + x (pairSnd p) = 0 then α p else 0)`. -/
theorem exists_degreeFive_partition_weights
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (H : OrientedGraph V E) (w : V) (e : Fin 5 → E)
    (he_inj : Function.Injective e)
    (hinc : incidentEdges H w = {e 0, e 1, e 2, e 3, e 4})
    (hloop : ∀ i : Fin 5, H.src (e i) ≠ H.dst (e i)) :
    ∃ (α₀ : ℤ) (α : Fin 10 → ℤ),
      ∀ x : Fin 5 → ZMod 5,
        (∀ i : Fin 5, x i ≠ 0) →
        x 0 + x 1 + x 2 + x 3 + x 4 = 0 →
        ((rayFlows5 H w e x).card : ℤ) =
          α₀ + ∑ p : Fin 10, (if x (pairFst p) + x (pairSnd p) = 0 then α p else 0) := by
  classical
  let B₅ : Finset E := {e 0, e 1, e 2, e 3, e 4}
  have hB₅_img : (Finset.univ : Finset (Fin 5)).image e = B₅ := by
    have hu : (Finset.univ : Finset (Fin 5)) = {0, 1, 2, 3, 4} := by decide
    rw [hu]; simp [B₅]
  let S₀ : Finset E := Finset.univ \ B₅
  let v (i : Fin 5) : V := if H.src (e i) = w then H.dst (e i) else H.src (e i)
  have hv_spec : ∀ i : Fin 5,
      v i ≠ w ∧ ((H.src (e i) = w ∧ H.dst (e i) = v i) ∨ (H.dst (e i) = w ∧ H.src (e i) = v i)) := by
    intro i
    have he_B : e i ∈ B₅ := by
      rw [← hB₅_img]; exact Finset.mem_image_of_mem e (Finset.mem_univ i)
    have he_inc : e i ∈ incidentEdges H w := hinc.symm ▸ he_B
    rcases (Finset.mem_filter.mp he_inc).2 with hd | hs
    · have hns : H.src (e i) ≠ w := fun h => hloop i (h.trans hd.symm)
      exact ⟨by simp [v, hns], Or.inr ⟨hd, by simp [v, hns]⟩⟩
    · have hnd : H.dst (e i) ≠ w := fun h => hloop i (hs.trans h.symm)
      exact ⟨by simp [v, hs]; exact hnd, Or.inl ⟨hs, by simp [v, hs]⟩⟩
  let TConn (T : Finset E) (i j : Fin 5) : Prop :=
    Relation.ReflTransGen (AdjIn H T) (v i) (v j)
  let kerCard (T : Finset E) : ℤ :=
    ((Finset.univ.filter (fun ψ : E → ZMod 5 =>
      IsCirculation H ψ ∧
      (∀ i : Fin 5, outFromVertex H w ψ (e i) = 0) ∧
      (∀ d ∈ S₀ \ T, ψ d = 0))).card : ℤ)
  let termWeight (T : Finset E) : ℤ := (-1 : ℤ) ^ (S₀ \ T).card * kerCard T
  let isAllConn (T : Finset E) : Prop := ∀ i j : Fin 5, TConn T i j
  let isPairType (p : Fin 10) (T : Finset E) : Prop :=
    ∀ i j : Fin 5, decide (TConn T i j) = pairSplitRel p i j
  let α₀ : ℤ := ∑ T ∈ S₀.powerset.filter isAllConn, termWeight T
  let α (p : Fin 10) : ℤ := ∑ T ∈ S₀.powerset.filter (isPairType p), termWeight T
  refine ⟨α₀, α, fun x hx_nz hx_sum => ?_⟩
  have hu5 : (Finset.univ : Finset (Fin 5)) = {0, 1, 2, 3, 4} := by decide
  have hsum_univ_x : ∑ j : Fin 5, x j = 0 := by
    rw [hu5, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simpa only [add_assoc] using hx_sum
  let P (φ : E → ZMod 5) : Prop :=
    IsCirculation H φ ∧ ∀ i : Fin 5, outFromVertex H w φ (e i) = x i
  have hray_eq :
      rayFlows5 H w e x =
        Finset.univ.filter (fun φ : E → ZMod 5 => P φ ∧ ∀ d ∈ S₀, φ d ≠ 0) := by
    ext φ
    simp only [rayFlows5, Finset.mem_filter, Finset.mem_univ, true_and, P, S₀]
    constructor
    · rintro ⟨hc, hnz, hout⟩
      exact ⟨⟨hc, hout⟩, fun d _ => hnz d⟩
    · rintro ⟨⟨hc, hout⟩, hall⟩
      refine ⟨hc, fun d => ?_, hout⟩
      by_cases hdB : d ∈ B₅
      · rw [← hB₅_img] at hdB
        rcases Finset.mem_image.mp hdB with ⟨i, _, rfl⟩
        intro h0
        apply hx_nz i
        rw [← hout i]
        simp [outFromVertex, h0]
      · exact hall d (Finset.mem_sdiff.mpr ⟨Finset.mem_univ d, hdB⟩)
  rw [hray_eq, card_nowhereZero_on_eq_alternating_sum S₀ P]
  have hT_eval : ∀ T ∈ S₀.powerset,
      (-1 : ℤ) ^ (S₀ \ T).card *
        ((Finset.univ.filter (fun φ : E → ZMod 5 => P φ ∧ ∀ d ∈ S₀ \ T, φ d = 0)).card : ℤ) =
      (if isAllConn T then termWeight T else 0) +
      ∑ p : Fin 10,
        (if x (pairFst p) + x (pairSnd p) = 0 then
          (if isPairType p T then termWeight T else 0)
        else 0) := by
    intro T hT
    have hT_sub : T ⊆ S₀ := Finset.mem_powerset.mp hT
    have hT_no_B5 : ∀ d ∈ T, d ∉ B₅ := fun d hd => (Finset.mem_sdiff.mp (hT_sub hd)).2
    set MT := Finset.univ.filter (fun φ : E → ZMod 5 => P φ ∧ ∀ d ∈ S₀ \ T, φ d = 0)
    have hMT_card_of_nonempty : MT.Nonempty → (MT.card : ℤ) = kerCard T := by
      rintro ⟨φ₀, hφ₀⟩
      rcases (Finset.mem_filter.mp hφ₀).2 with ⟨⟨hφ₀_circ, hφ₀_out⟩, hφ₀_zero⟩
      dsimp only [kerCard]
      congr 1
      refine (Finset.card_bij (fun ψ _ => fun d => φ₀ d + ψ d) ?_ ?_ ?_).symm
      · intro ψ hψ
        rcases (Finset.mem_filter.mp hψ).2 with ⟨hψ_circ, hψ_out, hψ_zero⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨⟨fun z => ?_, fun i => ?_⟩, fun d hd => ?_⟩⟩
        · simp only [Finset.sum_add_distrib, hφ₀_circ z, hψ_circ z]
        · have hlin : outFromVertex H w (fun d => φ₀ d + ψ d) (e i) =
              outFromVertex H w φ₀ (e i) + outFromVertex H w ψ (e i) := by
            dsimp [outFromVertex]; split_ifs <;> ring
          rw [hlin, hφ₀_out i, hψ_out i, add_zero]
        · simp [hφ₀_zero d hd, hψ_zero d hd]
      · intro ψ₁ _ ψ₂ _ heq
        ext d; exact add_left_cancel (congrFun heq d)
      · intro φ hφ
        rcases (Finset.mem_filter.mp hφ).2 with ⟨⟨hφ_circ, hφ_out⟩, hφ_zero⟩
        refine ⟨fun d => φ d - φ₀ d, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, fun z => ?_, fun i => ?_, fun d hd => ?_⟩, ?_⟩
        · simp only [Finset.sum_sub_distrib, hφ_circ z, hφ₀_circ z]
        · have hlin : outFromVertex H w (fun d => φ d - φ₀ d) (e i) =
              outFromVertex H w φ (e i) - outFromVertex H w φ₀ (e i) := by
            dsimp [outFromVertex]; split_ifs <;> ring
          rw [hlin, hφ_out i, hφ₀_out i, sub_self]
        · simp [hφ_zero d hd, hφ₀_zero d hd]
        · ext d; simp
    have hMT_nonempty_iff :
        MT.Nonempty ↔
          ∀ i : Fin 5,
            ∑ j ∈ (Finset.univ : Finset (Fin 5)).filter (fun j => TConn T i j), x j = 0 := by
      constructor
      · rintro ⟨φ₀, hφ₀⟩ i
        rcases (Finset.mem_filter.mp hφ₀).2 with ⟨⟨hφ₀_circ, hφ₀_out⟩, hφ₀_zero⟩
        set C := compOf H T (v i)
        have hw_notC : w ∉ C := by
          intro hwC
          have hpath := (mem_compOf_iff H T (v i) w).mp hwC
          rcases Relation.ReflTransGen.cases_tail hpath with hvw | ⟨u, _, hstep⟩
          · exact (hv_spec i).1 hvw.symm
          · rcases hstep with ⟨d, hdT, hstep_eq⟩
            have hd_inc : d ∈ incidentEdges H w := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ d, ?_⟩
              rcases hstep_eq with ⟨_, hd⟩ | ⟨hs, _⟩
              · exact Or.inl hd
              · exact Or.inr hs
            have hd_B5 : d ∈ B₅ := by dsimp [B₅]; rwa [← hinc]
            exact hT_no_B5 d hdT hd_B5
        have hcut_zero_outside : ∀ d : E, d ∉ B₅ → CrossesCut H C d → φ₀ d = 0 := by
          intro d hd_notB hcross
          have hd_S0 : d ∈ S₀ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ d, hd_notB⟩
          have hd_notT : d ∉ T := by
            intro hdT
            rcases hcross with ⟨hs, hd⟩ | ⟨hs, hd⟩
            · have hadj : AdjIn H T (H.src d) (H.dst d) := ⟨d, hdT, Or.inl ⟨rfl, rfl⟩⟩
              exact hd ((mem_compOf_iff H T (v i) _).mpr
                (Relation.ReflTransGen.tail ((mem_compOf_iff H T (v i) _).mp hs) hadj))
            · have hadj : AdjIn H T (H.dst d) (H.src d) := ⟨d, hdT, Or.inr ⟨rfl, rfl⟩⟩
              exact hs ((mem_compOf_iff H T (v i) _).mpr
                (Relation.ReflTransGen.tail ((mem_compOf_iff H T (v i) _).mp hd) hadj))
          exact hφ₀_zero d (Finset.mem_sdiff.mpr ⟨hd_S0, hd_notT⟩)
        have hbalC : ∑ d ∈ inCutEdges H C, φ₀ d - ∑ d ∈ outCutEdges H C, φ₀ d = 0 := by
          rw [circulation_cut_eq hφ₀_circ C, sub_self]
        have hptC : ∀ d : E,
            (if d ∈ inCutEdges H C then φ₀ d else 0) - (if d ∈ outCutEdges H C then φ₀ d else 0) =
              if d ∈ B₅ then
                (if (if H.src d = w then H.dst d else H.src d) ∈ C
                 then outFromVertex H w φ₀ d else 0)
              else 0 := by
          intro d
          by_cases hdB : d ∈ B₅
          · rw [← hB₅_img] at hdB
            rcases Finset.mem_image.mp hdB with ⟨j, _, rfl⟩
            have hj_B : e j ∈ B₅ := by rw [← hB₅_img]; exact Finset.mem_image_of_mem e (Finset.mem_univ j)
            simp only [hj_B, ↓reduceIte]
            change _ = if v j ∈ C then outFromVertex H w φ₀ (e j) else 0
            by_cases hvC : v j ∈ C
            · rcases (hv_spec j).2 with ⟨hs, hd⟩ | ⟨hd, hs⟩
              · have hin : e j ∈ inCutEdges H C :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs ▸ hw_notC, hd ▸ hvC⟩
                have hout : e j ∉ outCutEdges H C := fun h => hw_notC (hs ▸ (Finset.mem_filter.mp h).2.1)
                simp [hvC, hin, hout, outFromVertex, hs]
              · have hout : e j ∈ outCutEdges H C :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs ▸ hvC, hd ▸ hw_notC⟩
                have hin : e j ∉ inCutEdges H C := fun h => hw_notC (hd ▸ (Finset.mem_filter.mp h).2.2)
                have hns : H.src (e j) ≠ w := hs.symm ▸ (hv_spec j).1
                simp [hvC, hin, hout, outFromVertex, hns]
            · rcases (hv_spec j).2 with ⟨hs, hd⟩ | ⟨hd, hs⟩
              · have hin : e j ∉ inCutEdges H C := fun h => hvC (hd ▸ (Finset.mem_filter.mp h).2.2)
                have hout : e j ∉ outCutEdges H C := fun h => hw_notC (hs ▸ (Finset.mem_filter.mp h).2.1)
                simp [hvC, hin, hout]
              · have hin : e j ∉ inCutEdges H C := fun h => hw_notC (hd ▸ (Finset.mem_filter.mp h).2.2)
                have hout : e j ∉ outCutEdges H C := fun h => hvC (hs ▸ (Finset.mem_filter.mp h).2.1)
                simp [hvC, hin, hout]
          · simp only [hdB, ↓reduceIte]
            by_cases hin : d ∈ inCutEdges H C
            · have hc : CrossesCut H C d := (mem_cutEdges_iff H C d).mp (Finset.mem_union_right _ hin)
              simp [hcut_zero_outside d hdB hc]
            · by_cases hout : d ∈ outCutEdges H C
              · have hc : CrossesCut H C d := (mem_cutEdges_iff H C d).mp (Finset.mem_union_left _ hout)
                simp [hcut_zero_outside d hdB hc]
              · simp [hin, hout]
        have hlhs :
            ∑ d : E, ((if d ∈ inCutEdges H C then φ₀ d else 0) -
              (if d ∈ outCutEdges H C then φ₀ d else 0)) = 0 := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
          simp [hbalC]
        rw [Finset.sum_congr rfl (fun d _ => hptC d), ← Finset.sum_filter] at hlhs
        have hfeq : Finset.univ.filter (fun d : E => d ∈ B₅) = (Finset.univ : Finset (Fin 5)).image e := by
          rw [hB₅_img]; ext d; simp
        rw [hfeq, Finset.sum_image (fun a _ b _ hab => he_inj hab)] at hlhs
        rw [Finset.sum_filter]
        convert hlhs using 2 with j
        change (if TConn T i j then x j else 0) =
          if v j ∈ C then outFromVertex H w φ₀ (e j) else 0
        rw [hφ₀_out j]
        by_cases hconn : TConn T i j
        · have hvC : v j ∈ C := (mem_compOf_iff H T (v i) (v j)).mpr hconn
          simp [hconn, hvC]
        · have hvC : v j ∉ C := fun h => hconn ((mem_compOf_iff H T (v i) (v j)).mp h)
          simp [hconn, hvC]
      · intro hcompat
        let root (j : Fin 5) : Fin 5 :=
          if TConn T 0 j then 0
          else if TConn T 1 j then 1
          else if TConn T 2 j then 2
          else if TConn T 3 j then 3
          else 4
        have hconn_symm : ∀ a b : Fin 5, TConn T a b → TConn T b a :=
          fun _ _ h => reflTransGen_adjIn_symm5 H T h
        have hconn_trans : ∀ a b c : Fin 5, TConn T a b → TConn T b c → TConn T a c :=
          fun _ _ _ h1 h2 => h1.trans h2
        have hconn_root : ∀ j : Fin 5, TConn T j (root j) := by
          intro j
          dsimp [root]
          by_cases h0 : TConn T 0 j
          · simp [h0, hconn_symm 0 j h0]
          · by_cases h1 : TConn T 1 j
            · simp [h0, h1, hconn_symm 1 j h1]
            · by_cases h2 : TConn T 2 j
              · simp [h0, h1, h2, hconn_symm 2 j h2]
              · by_cases h3 : TConn T 3 j
                · simp [h0, h1, h2, h3, hconn_symm 3 j h3]
                · simp only [h0, h1, h2, h3, ↓reduceIte]
                  have hj4 : j = 4 := by
                    have hf5 : ∀ k : Fin 5, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by decide
                    rcases hf5 j with rfl | rfl | rfl | rfl | rfl
                    · exact False.elim (h0 Relation.ReflTransGen.refl)
                    · exact False.elim (h1 Relation.ReflTransGen.refl)
                    · exact False.elim (h2 Relation.ReflTransGen.refl)
                    · exact False.elim (h3 Relation.ReflTransGen.refl)
                    · rfl
                  subst hj4; exact Relation.ReflTransGen.refl
        let P_tr (j : Fin 5) : Trail H T (v j) (v (root j)) :=
          Classical.choice (nonempty_trail_of_reflTransGen H T (hconn_root j))
        let unitOut (i : Fin 5) : ZMod 5 := if H.src (e i) = w then 1 else -1
        let δ (j : Fin 5) (d : E) : ZMod 5 :=
          ((P_tr j).flow d : ZMod 5) + (if d = e j then unitOut j else 0)
        let φ₀ (d : E) : ZMod 5 := ∑ j : Fin 5, x j * δ j d
        have hδ_net : ∀ (j : Fin 5) (z : V),
            ∑ d ∈ Finset.univ.filter (fun d => H.dst d = z), δ j d -
            ∑ d ∈ Finset.univ.filter (fun d => H.src d = z), δ j d =
              (if v (root j) = z then 1 else 0) - (if w = z then 1 else 0) := by
          intro j z
          have hP_net :
              ∑ d ∈ Finset.univ.filter (fun d => H.dst d = z), ((P_tr j).flow d : ZMod 5) -
              ∑ d ∈ Finset.univ.filter (fun d => H.src d = z), ((P_tr j).flow d : ZMod 5) =
                (if v (root j) = z then (1 : ZMod 5) else 0) - (if v j = z then 1 else 0) := by
            have hZ := (P_tr j).netFlow_eq z
            simpa using congrArg (fun n : ℤ => (n : ZMod 5)) hZ
          have hu_net :
              ∑ d ∈ Finset.univ.filter (fun d => H.dst d = z), (if d = e j then unitOut j else 0) -
              ∑ d ∈ Finset.univ.filter (fun d => H.src d = z), (if d = e j then unitOut j else 0) =
                (if v j = z then (1 : ZMod 5) else 0) - (if w = z then 1 else 0) := by
            simp only [Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ, true_and]
            rcases (hv_spec j).2 with ⟨hs, hd⟩ | ⟨hd, hs⟩
            · simp [unitOut, hs, hd]
            · simp only [unitOut, hd, hs, (hv_spec j).1, ↓reduceIte]
              by_cases hz1 : v j = z <;> by_cases hz2 : w = z <;> simp [hz1, hz2]
          dsimp only [δ]
          simp only [Finset.sum_add_distrib]
          calc
            (∑ d ∈ Finset.univ.filter (fun d => H.dst d = z), ((P_tr j).flow d : ZMod 5) +
             ∑ d ∈ Finset.univ.filter (fun d => H.dst d = z), (if d = e j then unitOut j else 0)) -
            (∑ d ∈ Finset.univ.filter (fun d => H.src d = z), ((P_tr j).flow d : ZMod 5) +
             ∑ d ∈ Finset.univ.filter (fun d => H.src d = z), (if d = e j then unitOut j else 0))
              = (∑ d ∈ Finset.univ.filter (fun d => H.dst d = z), ((P_tr j).flow d : ZMod 5) -
                 ∑ d ∈ Finset.univ.filter (fun d => H.src d = z), ((P_tr j).flow d : ZMod 5)) +
                (∑ d ∈ Finset.univ.filter (fun d => H.dst d = z), (if d = e j then unitOut j else 0) -
                 ∑ d ∈ Finset.univ.filter (fun d => H.src d = z), (if d = e j then unitOut j else 0)) := by
                ring
            _ = (if v (root j) = z then 1 else 0) - (if w = z then 1 else 0) := by
                rw [hP_net, hu_net]; ring
        refine ⟨φ₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨⟨fun z => ?_, fun i => ?_⟩, fun d hd => ?_⟩⟩⟩
        · have hnet_φ :
              ∑ d ∈ Finset.univ.filter (fun d => H.dst d = z), φ₀ d -
              ∑ d ∈ Finset.univ.filter (fun d => H.src d = z), φ₀ d = 0 := by
            dsimp only [φ₀]
            rw [Finset.sum_comm (t := (Finset.univ : Finset (Fin 5))),
              Finset.sum_comm (t := (Finset.univ : Finset (Fin 5))),
              ← Finset.sum_sub_distrib]
            have hpull : ∀ j : Fin 5,
                ∑ d ∈ Finset.univ.filter (fun d => H.dst d = z), x j * δ j d -
                ∑ d ∈ Finset.univ.filter (fun d => H.src d = z), x j * δ j d =
                  x j * ((if v (root j) = z then 1 else 0) - (if w = z then 1 else 0)) := by
              intro j
              rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_sub, hδ_net j z]
            rw [Finset.sum_congr rfl (fun j _ => hpull j)]
            have hsplit : ∀ j : Fin 5,
                x j * ((if v (root j) = z then (1 : ZMod 5) else 0) - (if w = z then 1 else 0)) =
                  (if v (root j) = z then x j else 0) - (if w = z then x j else 0) := by
              intro j; by_cases h1 : v (root j) = z <;> by_cases h2 : w = z <;> simp [h1, h2]
            simp_rw [hsplit, Finset.sum_sub_distrib]
            have hw_sum : ∑ j : Fin 5, (if w = z then x j else 0) = 0 := by
              by_cases hwz : w = z
              · simp [hwz, hsum_univ_x]
              · simp [hwz]
            have hroot_sum : ∑ j : Fin 5, (if v (root j) = z then x j else 0) = 0 := by
              by_cases hex : ∃ i₀ : Fin 5, v (root i₀) = z
              · rcases hex with ⟨i₀, hi₀⟩
                have heq_iff : ∀ j : Fin 5, v (root j) = z ↔ TConn T i₀ j := by
                  intro j
                  constructor
                  · intro hjz
                    have hvr_eq : v (root i₀) = v (root j) := hi₀.trans hjz.symm
                    have hrr : TConn T (root i₀) (root j) := by
                      dsimp [TConn]; rw [hvr_eq]
                    exact hconn_trans _ _ _ (hconn_root i₀)
                      (hconn_trans _ _ _ hrr (hconn_symm _ _ (hconn_root j)))
                  · intro hij
                    have hri_rj : root i₀ = root j := by
                      dsimp [root]
                      have hiff : ∀ k : Fin 5, TConn T k i₀ ↔ TConn T k j := fun k =>
                        ⟨fun h => hconn_trans _ _ _ h hij,
                         fun h => hconn_trans _ _ _ h (hconn_symm _ _ hij)⟩
                      by_cases hk0 : TConn T 0 i₀ <;>
                      by_cases hk1 : TConn T 1 i₀ <;>
                      by_cases hk2 : TConn T 2 i₀ <;>
                      by_cases hk3 : TConn T 3 i₀ <;>
                      simp [hk0, hk1, hk2, hk3, (hiff 0).mp, (hiff 1).mp, (hiff 2).mp, (hiff 3).mp,
                        mt (hiff 0).mpr, mt (hiff 1).mpr, mt (hiff 2).mpr, mt (hiff 3).mpr]
                    rw [← hri_rj, hi₀]
                simp_rw [heq_iff]
                rw [← Finset.sum_filter]
                exact hcompat i₀
              · push Not at hex
                exact Finset.sum_eq_zero fun j _ => by simp [hex j]
            rw [hroot_sum, hw_sum, sub_self]
          exact sub_eq_zero.mp hnet_φ
        · have hei_notT : e i ∉ T := fun h =>
            hT_no_B5 (e i) h (by rw [← hB₅_img]; exact Finset.mem_image_of_mem e (Finset.mem_univ i))
          have hφ_ei : φ₀ (e i) = x i * unitOut i := by
            dsimp [φ₀, δ]
            rw [Finset.sum_eq_single i]
            · rw [(P_tr i).flow_eq_zero_of_notMem hei_notT]; simp
            · intro j _ hji
              rw [(P_tr j).flow_eq_zero_of_notMem hei_notT]
              simp [he_inj.ne hji.symm]
            · intro hnot; exact False.elim (hnot (Finset.mem_univ i))
          dsimp [outFromVertex, unitOut] at hφ_ei ⊢
          rw [hφ_ei]; split_ifs <;> ring
        · rcases Finset.mem_sdiff.mp hd with ⟨hdS0, hd_notT⟩
          have hd_notB : d ∉ B₅ := (Finset.mem_sdiff.mp hdS0).2
          dsimp [φ₀, δ]
          refine Finset.sum_eq_zero fun j _ => ?_
          have hdj : d ≠ e j := fun h =>
            hd_notB (h ▸ (by rw [← hB₅_img]; exact Finset.mem_image_of_mem e (Finset.mem_univ j)))
          rw [(P_tr j).flow_eq_zero_of_notMem hd_notT]
          simp [hdj]
    let bRel (a b : Fin 5) : Bool := decide (TConn T a b)
    have hb_refl : ∀ a : Fin 5, bRel a a = true :=
      fun a => decide_eq_true Relation.ReflTransGen.refl
    have hb_symm : ∀ a b : Fin 5, bRel a b = bRel b a := by
      intro a b
      by_cases h : TConn T a b
      · have h' : TConn T b a := reflTransGen_adjIn_symm5 H T h
        simp [bRel, h, h']
      · have h' : ¬ TConn T b a := fun hba => h (reflTransGen_adjIn_symm5 H T hba)
        simp [bRel, h, h']
    have hsym_eq : ∀ a b : Fin 5,
        symRel5 (bRel 0 1) (bRel 0 2) (bRel 0 3) (bRel 0 4)
          (bRel 1 2) (bRel 1 3) (bRel 1 4)
          (bRel 2 3) (bRel 2 4) (bRel 3 4) a b = decide (TConn T a b) :=
      symRel5_of_bool_symm bRel hb_refl hb_symm
    have htrans : ∀ a b c : Fin 5,
        symRel5 (bRel 0 1) (bRel 0 2) (bRel 0 3) (bRel 0 4)
          (bRel 1 2) (bRel 1 3) (bRel 1 4)
          (bRel 2 3) (bRel 2 4) (bRel 3 4) a b = true →
        symRel5 (bRel 0 1) (bRel 0 2) (bRel 0 3) (bRel 0 4)
          (bRel 1 2) (bRel 1 3) (bRel 1 4)
          (bRel 2 3) (bRel 2 4) (bRel 3 4) b c = true →
        symRel5 (bRel 0 1) (bRel 0 2) (bRel 0 3) (bRel 0 4)
          (bRel 1 2) (bRel 1 3) (bRel 1 4)
          (bRel 2 3) (bRel 2 4) (bRel 3 4) a c = true := by
      intro a b c hab hbc
      rw [hsym_eq] at hab hbc ⊢
      exact decide_eq_true ((of_decide_eq_true hab).trans (of_decide_eq_true hbc))
    rcases symRel5_classify (bRel 0 1) (bRel 0 2) (bRel 0 3) (bRel 0 4)
        (bRel 1 2) (bRel 1 3) (bRel 1 4) (bRel 2 3) (bRel 2 4) (bRel 3 4) htrans with
      ⟨i₀, hiso⟩ | hall | ⟨p₀, hp₀⟩
    · -- Case 1: `i₀` is an isolated singleton terminal
      have hiso_iff : ∀ j : Fin 5, TConn T i₀ j ↔ j = i₀ := by
        intro j
        have h := hiso j
        rw [hsym_eq] at h
        exact ⟨fun h1 => of_decide_eq_true (h ▸ decide_eq_true h1),
               fun h2 => of_decide_eq_true (h.symm ▸ decide_eq_true h2)⟩
      have hnot_MT : ¬ MT.Nonempty := by
        rw [hMT_nonempty_iff]
        intro hc
        have hflt : (Finset.univ : Finset (Fin 5)).filter (fun j => TConn T i₀ j) = {i₀} := by
          ext j; simp [hiso_iff j]
        have hi := hc i₀
        rw [hflt, Finset.sum_singleton] at hi
        exact hx_nz i₀ hi
      have hMT_zero : (MT.card : ℤ) = 0 := by
        rw [Finset.not_nonempty_iff_eq_empty.mp hnot_MT]; rfl
      have hn_all : ¬ isAllConn T := by
        intro ha
        exact all_singleton_disjoint i₀ (fun j => by
          have hj := hiso j; rw [hsym_eq, decide_eq_true (ha i₀ j)] at hj; exact hj)
      have hn_pair : ∀ p : Fin 10, ¬ isPairType p T := by
        intro p hp
        exact pairSplit_singleton_disjoint i₀ p (fun j => by
          have hj := hiso j; rw [hsym_eq, hp i₀ j] at hj; exact hj)
      simp [hMT_zero, hn_all, hn_pair]
    · -- Case 2: All `5` terminals lie in a single connected component
      have ht_all : isAllConn T := by
        intro i j
        have h := hall i j; rw [hsym_eq] at h; exact of_decide_eq_true h
      have hn_pair : ∀ p : Fin 10, ¬ isPairType p T := by
        intro p hp
        exact pairSplitRel_not_all p (fun i j => by
          rw [← hp i j]; exact decide_eq_true (ht_all i j))
      have hne : MT.Nonempty := by
        rw [hMT_nonempty_iff]
        intro i
        have hf : (Finset.univ : Finset (Fin 5)).filter (fun j => TConn T i j) = Finset.univ := by
          ext j; simp [ht_all i j]
        rw [hf]; exact hsum_univ_x
      rw [hMT_card_of_nonempty hne]
      simp [ht_all, hn_pair, termWeight]
    · -- Case 3: `(2, 3)` pair-split `p₀`
      have htp : isPairType p₀ T := by
        intro i j; have h := hp₀ i j; rwa [hsym_eq] at h
      have hn_all : ¬ isAllConn T := by
        intro ha
        exact pairSplitRel_not_all p₀ (fun i j => by
          rw [← htp i j]; exact decide_eq_true (ha i j))
      have hother_pair : ∀ p : Fin 10, p ≠ p₀ → ¬ isPairType p T := by
        intro p hne hp
        exact hne (pairSplitRel_inj p p₀ (fun i j => (hp i j).symm.trans (htp i j)))
      have hflt_eq : ∀ i : Fin 5,
          (Finset.univ : Finset (Fin 5)).filter (fun j => TConn T i j) =
            (Finset.univ : Finset (Fin 5)).filter (fun j => pairSplitRel p₀ i j = true) := by
        intro i; ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← htp i j, decide_eq_true_eq]
      have hpair_ne : pairFst p₀ ≠ pairSnd p₀ := ne_of_lt (pairFst_lt_pairSnd p₀)
      have hne_iff : MT.Nonempty ↔ x (pairFst p₀) + x (pairSnd p₀) = 0 := by
        rw [hMT_nonempty_iff]
        constructor
        · intro hall_z
          have h0 := hall_z (pairFst p₀)
          rw [hflt_eq, filter_pairSplit_fst p₀, Finset.sum_pair hpair_ne] at h0
          exact h0
        · intro hpair_z i
          rw [hflt_eq]
          rcases filter_pairSplit_cases p₀ i with h1 | h2
          · rw [h1, Finset.sum_pair hpair_ne]; exact hpair_z
          · rw [h2]
            have hsub : ({pairFst p₀, pairSnd p₀} : Finset (Fin 5)) ⊆ Finset.univ :=
              Finset.subset_univ _
            have hadd := Finset.sum_sdiff hsub (f := x)
            rw [Finset.sum_pair hpair_ne, hpair_z, add_zero, hsum_univ_x] at hadd
            exact hadd
      have hsum_single :
          (∑ p : Fin 10,
            if x (pairFst p) + x (pairSnd p) = 0 then
              (if isPairType p T then termWeight T else 0)
            else 0) =
          if x (pairFst p₀) + x (pairSnd p₀) = 0 then termWeight T else 0 := by
        rw [Finset.sum_eq_single p₀]
        · simp [htp]
        · intro p _ hp_ne; simp [hother_pair p hp_ne]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ p₀))
      rw [hsum_single]
      by_cases hpz : x (pairFst p₀) + x (pairSnd p₀) = 0
      · rw [hMT_card_of_nonempty (hne_iff.mpr hpz)]
        simp [hpz, hn_all, termWeight]
      · have hemp : MT = ∅ := Finset.not_nonempty_iff_eq_empty.mp (mt hne_iff.mp hpz)
        simp [hemp, hpz, hn_all]
  rw [Finset.sum_congr rfl hT_eval, Finset.sum_add_distrib, Finset.sum_comm]
  have h0_eq : ∑ T ∈ S₀.powerset, (if isAllConn T then termWeight T else 0) = α₀ := by
    rw [← Finset.sum_filter]
  have hp_eq : ∀ p : Fin 10,
      ∑ T ∈ S₀.powerset,
        (if x (pairFst p) + x (pairSnd p) = 0 then
          (if isPairType p T then termWeight T else 0)
        else 0) =
      if x (pairFst p) + x (pairSnd p) = 0 then α p else 0 := by
    intro p
    by_cases hpz : x (pairFst p) + x (pairSnd p) = 0
    · simp only [hpz, ↓reduceIte]; rw [← Finset.sum_filter]
    · simp [hpz]
  rw [h0_eq, Finset.sum_congr rfl (fun p _ => hp_eq p)]

end TruthMines.TutteFiveFlowConjecture
