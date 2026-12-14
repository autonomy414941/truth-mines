import Mathlib.Data.Fintype.Basic
import TruthMines.TutteFiveFlowConjecture.ThreeEdgeCutOrbit

/-!
# Universal `(ZMod 5)` Degree-`4` Boundary Partition-Weight Formula

Proves the exact inclusion-exclusion partition formula (`exists_degreeFour_partition_weights`) for
nowhere-zero `(ZMod 5)`-circulations at any degree-`4` vertex `w` of any finite oriented multigraph
`H` with non-loop incident edges `incidentEdges H w = {e 0, e 1, e 2, e 3}`: there exist four
integer invariants `(α₀, α₁, α₂, α₃)` depending only on `(H, w, e)` such that for every
nowhere-zero zero-sum boundary vector `x : Fin 4 → ZMod 5` (`∀ i, x i ≠ 0`, `∑ i, x i = 0`),
the exact number of nowhere-zero `(ZMod 5)`-circulations on `H` with outgoing boundary `x` at `w`
is

  `α₀ + (if x 0 + x 1 = 0 then α₁ else 0) + (if x 0 + x 2 = 0 then α₂ else 0) + (if x 0 + x 3 = 0 then α₃ else 0)`.
-/

set_option autoImplicit false

namespace TruthMines.TutteFiveFlowConjecture

open scoped BigOperators
open TruthMines.TutteFiveFlowUnitVectors

/-- Nowhere-zero `(ZMod 5)`-circulations on `H` realizing the exact outgoing boundary vector
`x : Fin 4 → ZMod 5` along `e : Fin 4 → E` at vertex `w`. -/
noncomputable def rayFlows4 {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (H : OrientedGraph V E) (w : V) (e : Fin 4 → E) (x : Fin 4 → ZMod 5) :
    Finset (E → ZMod 5) :=
  letI := Classical.decPred (fun φ : E → ZMod 5 =>
    IsCirculation H φ ∧ (∀ d : E, φ d ≠ 0) ∧
    ∀ i : Fin 4, outFromVertex H w φ (e i) = x i)
  Finset.univ.filter (fun φ : E → ZMod 5 =>
    IsCirculation H φ ∧ (∀ d : E, φ d ≠ 0) ∧
    ∀ i : Fin 4, outFromVertex H w φ (e i) = x i)

/-- Conservation of signed outgoing flow `outFromVertex H w φ` at a degree-`4` vertex `w` with
distinct non-loop incident edges `{e 0, e 1, e 2, e 3}`. -/
lemma sum_outFromVertex_degreeFour_eq_zero
    {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {H : OrientedGraph V E} {w : V} {e : Fin 4 → E}
    (he_inj : Function.Injective e)
    (hinc : incidentEdges H w = {e 0, e 1, e 2, e 3})
    (hloop : ∀ i : Fin 4, H.src (e i) ≠ H.dst (e i))
    {φ : E → ZMod 5} (hφ : IsCirculation H φ) :
    outFromVertex H w φ (e 0) + outFromVertex H w φ (e 1) +
      outFromVertex H w φ (e 2) + outFromVertex H w φ (e 3) = 0 := by
  have hB_eq : (Finset.univ : Finset (Fin 4)).image e = {e 0, e 1, e 2, e 3} := by
    have hu : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
    rw [hu]; simp
  have hpt : ∀ d : E,
      (if H.src d = w then φ d else 0) - (if H.dst d = w then φ d else 0) =
        if d ∈ (Finset.univ : Finset (Fin 4)).image e then outFromVertex H w φ d else 0 := by
    intro d
    by_cases hmem : d ∈ (Finset.univ : Finset (Fin 4)).image e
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
      Finset.univ.filter (fun d : E => d ∈ (Finset.univ : Finset (Fin 4)).image e) =
        (Finset.univ : Finset (Fin 4)).image e := by
    ext d; simp
  rw [hfeq, Finset.sum_image (fun i _ j _ hij => he_inj hij)] at hsum_zero
  have hu : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
  rw [hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton] at hsum_zero
  simpa only [add_assoc] using hsum_zero

private def symRel4 (r01 r02 r03 r12 r13 r23 : Bool) (i j : Fin 4) : Bool :=
  match i.1, j.1 with
  | 0, 0 => true | 1, 1 => true | 2, 2 => true | 3, 3 => true
  | 0, 1 => r01  | 1, 0 => r01
  | 0, 2 => r02  | 2, 0 => r02
  | 0, 3 => r03  | 3, 0 => r03
  | 1, 2 => r12  | 2, 1 => r12
  | 1, 3 => r13  | 3, 1 => r13
  | 2, 3 => r23  | 3, 2 => r23
  | _, _ => false

private lemma symRel4_classify :
    ∀ (r01 r02 r03 r12 r13 r23 : Bool),
      (∀ i j k : Fin 4,
        symRel4 r01 r02 r03 r12 r13 r23 i j = true →
        symRel4 r01 r02 r03 r12 r13 r23 j k = true →
        symRel4 r01 r02 r03 r12 r13 r23 i k = true) →
      ((r01 = false ∧ r02 = false ∧ r03 = false) ∨
       (r01 = false ∧ r12 = false ∧ r13 = false) ∨
       (r02 = false ∧ r12 = false ∧ r23 = false) ∨
       (r03 = false ∧ r13 = false ∧ r23 = false)) ∨
      (r01 = true ∧ r02 = true ∧ r03 = true ∧ r12 = true ∧ r13 = true ∧ r23 = true) ∨
      (r01 = true ∧ r02 = false ∧ r03 = false ∧ r12 = false ∧ r13 = false ∧ r23 = true) ∨
      (r01 = false ∧ r02 = true ∧ r03 = false ∧ r12 = false ∧ r13 = true ∧ r23 = false) ∨
      (r01 = false ∧ r02 = false ∧ r03 = true ∧ r12 = true ∧ r13 = false ∧ r23 = false) := by
  intro r01 r02 r03 r12 r13 r23
  cases r01 <;> cases r02 <;> cases r03 <;> cases r12 <;> cases r13 <;> cases r23 <;> decide

private lemma reflTransGen_adjIn_symm4 {V E : Type} (H : OrientedGraph V E) (T : Finset E)
    {a b : V} (h : Relation.ReflTransGen (AdjIn H T) a b) :
    Relation.ReflTransGen (AdjIn H T) b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail c d _ hcd ih =>
    rcases hcd with ⟨e₀, he₀, hdir⟩
    exact (Relation.ReflTransGen.single ⟨e₀, he₀, hdir.symm⟩).trans ih
/-- **Universal `(ZMod 5)` Degree-`4` Partition-Weight Formula**:
for any finite oriented multigraph `H`, any vertex `w`, and any four distinct non-loop incident
edges `incidentEdges H w = {e 0, e 1, e 2, e 3}`, there exist four integer weights
`α₀, α₁, α₂, α₃ : ℤ` such that for every nowhere-zero zero-sum boundary vector
`x : Fin 4 → ZMod 5`,
`((rayFlows4 H w e x).card : ℤ) = α₀ + (if x 0 + x 1 = 0 then α₁ else 0) + (if x 0 + x 2 = 0 then α₂ else 0) + (if x 0 + x 3 = 0 then α₃ else 0)`. -/
theorem exists_degreeFour_partition_weights
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (H : OrientedGraph V E) (w : V) (e : Fin 4 → E)
    (he_inj : Function.Injective e)
    (hinc : incidentEdges H w = {e 0, e 1, e 2, e 3})
    (hloop : ∀ i : Fin 4, H.src (e i) ≠ H.dst (e i)) :
    ∃ α₀ α₁ α₂ α₃ : ℤ,
      ∀ x : Fin 4 → ZMod 5,
        (∀ i : Fin 4, x i ≠ 0) →
        x 0 + x 1 + x 2 + x 3 = 0 →
        ((rayFlows4 H w e x).card : ℤ) =
          α₀ +
          (if x 0 + x 1 = 0 then α₁ else 0) +
          (if x 0 + x 2 = 0 then α₂ else 0) +
          (if x 0 + x 3 = 0 then α₃ else 0) := by
  classical
  let B₄ : Finset E := {e 0, e 1, e 2, e 3}
  have hB₄_img : (Finset.univ : Finset (Fin 4)).image e = B₄ := by
    have hu : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
    rw [hu]; simp [B₄]
  let S₀ : Finset E := Finset.univ \ B₄
  let v (i : Fin 4) : V := if H.src (e i) = w then H.dst (e i) else H.src (e i)
  have hv_spec : ∀ i : Fin 4,
      v i ≠ w ∧ ((H.src (e i) = w ∧ H.dst (e i) = v i) ∨ (H.dst (e i) = w ∧ H.src (e i) = v i)) := by
    intro i
    have he_B : e i ∈ B₄ := by
      rw [← hB₄_img]; exact Finset.mem_image_of_mem e (Finset.mem_univ i)
    have he_inc : e i ∈ incidentEdges H w := hinc.symm ▸ he_B
    rcases (Finset.mem_filter.mp he_inc).2 with hd | hs
    · have hns : H.src (e i) ≠ w := fun h => hloop i (h.trans hd.symm)
      exact ⟨by simp [v, hns], Or.inr ⟨hd, by simp [v, hns]⟩⟩
    · have hnd : H.dst (e i) ≠ w := fun h => hloop i (hs.trans h.symm)
      exact ⟨by simp [v, hs]; exact hnd, Or.inl ⟨hs, by simp [v, hs]⟩⟩
  let TConn (T : Finset E) (i j : Fin 4) : Prop :=
    Relation.ReflTransGen (AdjIn H T) (v i) (v j)
  let kerCard (T : Finset E) : ℤ :=
    ((Finset.univ.filter (fun ψ : E → ZMod 5 =>
      IsCirculation H ψ ∧
      (∀ i : Fin 4, outFromVertex H w ψ (e i) = 0) ∧
      (∀ d ∈ S₀ \ T, ψ d = 0))).card : ℤ)
  let termWeight (T : Finset E) : ℤ := (-1 : ℤ) ^ (S₀ \ T).card * kerCard T
  let isType0 (T : Finset E) : Prop :=
    TConn T 0 1 ∧ TConn T 0 2 ∧ TConn T 0 3 ∧ TConn T 1 2 ∧ TConn T 1 3 ∧ TConn T 2 3
  let isType1 (T : Finset E) : Prop :=
    TConn T 0 1 ∧ ¬ TConn T 0 2 ∧ ¬ TConn T 0 3 ∧ ¬ TConn T 1 2 ∧ ¬ TConn T 1 3 ∧ TConn T 2 3
  let isType2 (T : Finset E) : Prop :=
    ¬ TConn T 0 1 ∧ TConn T 0 2 ∧ ¬ TConn T 0 3 ∧ ¬ TConn T 1 2 ∧ TConn T 1 3 ∧ ¬ TConn T 2 3
  let isType3 (T : Finset E) : Prop :=
    ¬ TConn T 0 1 ∧ ¬ TConn T 0 2 ∧ TConn T 0 3 ∧ TConn T 1 2 ∧ ¬ TConn T 1 3 ∧ ¬ TConn T 2 3
  let α₀ : ℤ := ∑ T ∈ S₀.powerset.filter isType0, termWeight T
  let α₁ : ℤ := ∑ T ∈ S₀.powerset.filter isType1, termWeight T
  let α₂ : ℤ := ∑ T ∈ S₀.powerset.filter isType2, termWeight T
  let α₃ : ℤ := ∑ T ∈ S₀.powerset.filter isType3, termWeight T
  refine ⟨α₀, α₁, α₂, α₃, fun x hx_nz hx_sum => ?_⟩
  let P (φ : E → ZMod 5) : Prop :=
    IsCirculation H φ ∧ ∀ i : Fin 4, outFromVertex H w φ (e i) = x i
  have hray_eq :
      rayFlows4 H w e x =
        Finset.univ.filter (fun φ : E → ZMod 5 => P φ ∧ ∀ d ∈ S₀, φ d ≠ 0) := by
    ext φ
    simp only [rayFlows4, Finset.mem_filter, Finset.mem_univ, true_and, P, S₀]
    constructor
    · rintro ⟨hc, hnz, hout⟩
      exact ⟨⟨hc, hout⟩, fun d _ => hnz d⟩
    · rintro ⟨⟨hc, hout⟩, hall⟩
      refine ⟨hc, fun d => ?_, hout⟩
      by_cases hdB : d ∈ B₄
      · rw [← hB₄_img] at hdB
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
      (if isType0 T then termWeight T else 0) +
      (if x 0 + x 1 = 0 then (if isType1 T then termWeight T else 0) else 0) +
      (if x 0 + x 2 = 0 then (if isType2 T then termWeight T else 0) else 0) +
      (if x 0 + x 3 = 0 then (if isType3 T then termWeight T else 0) else 0) := by
    intro T hT
    have hT_sub : T ⊆ S₀ := Finset.mem_powerset.mp hT
    have hT_no_B4 : ∀ d ∈ T, d ∉ B₄ := fun d hd => (Finset.mem_sdiff.mp (hT_sub hd)).2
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
          ∀ i : Fin 4,
            ∑ j ∈ (Finset.univ : Finset (Fin 4)).filter (fun j => TConn T i j), x j = 0 := by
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
            have hd_B4 : d ∈ B₄ := by dsimp [B₄]; rwa [← hinc]
            exact hT_no_B4 d hdT hd_B4
        have hcut_zero_outside : ∀ d : E, d ∉ B₄ → CrossesCut H C d → φ₀ d = 0 := by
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
              if d ∈ B₄ then
                (if (if H.src d = w then H.dst d else H.src d) ∈ C
                 then outFromVertex H w φ₀ d else 0)
              else 0 := by
          intro d
          by_cases hdB : d ∈ B₄
          · rw [← hB₄_img] at hdB
            rcases Finset.mem_image.mp hdB with ⟨j, _, rfl⟩
            have hj_B : e j ∈ B₄ := by rw [← hB₄_img]; exact Finset.mem_image_of_mem e (Finset.mem_univ j)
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
        have hfeq : Finset.univ.filter (fun d : E => d ∈ B₄) = (Finset.univ : Finset (Fin 4)).image e := by
          rw [hB₄_img]; ext d; simp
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
        let root (j : Fin 4) : Fin 4 :=
          if TConn T 0 j then 0
          else if TConn T 1 j then 1
          else if TConn T 2 j then 2
          else 3
        have hconn_symm : ∀ a b : Fin 4, TConn T a b → TConn T b a :=
          fun _ _ h => reflTransGen_adjIn_symm4 H T h
        have hconn_trans : ∀ a b c : Fin 4, TConn T a b → TConn T b c → TConn T a c :=
          fun _ _ _ h1 h2 => h1.trans h2
        have hconn_root : ∀ j : Fin 4, TConn T j (root j) := by
          intro j
          dsimp [root]
          by_cases h0 : TConn T 0 j
          · simp [h0, hconn_symm 0 j h0]
          · by_cases h1 : TConn T 1 j
            · simp [h0, h1, hconn_symm 1 j h1]
            · by_cases h2 : TConn T 2 j
              · simp [h0, h1, h2, hconn_symm 2 j h2]
              · simp only [h0, h1, h2, ↓reduceIte]
                have hj3 : j = 3 := by
                  have hf4 : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
                  rcases hf4 j with rfl | rfl | rfl | rfl
                  · exact False.elim (h0 Relation.ReflTransGen.refl)
                  · exact False.elim (h1 Relation.ReflTransGen.refl)
                  · exact False.elim (h2 Relation.ReflTransGen.refl)
                  · rfl
                subst hj3; exact Relation.ReflTransGen.refl
        let P_tr (j : Fin 4) : Trail H T (v j) (v (root j)) :=
          Classical.choice (nonempty_trail_of_reflTransGen H T (hconn_root j))
        let unitOut (i : Fin 4) : ZMod 5 := if H.src (e i) = w then 1 else -1
        let δ (j : Fin 4) (d : E) : ZMod 5 :=
          ((P_tr j).flow d : ZMod 5) + (if d = e j then unitOut j else 0)
        let φ₀ (d : E) : ZMod 5 := ∑ j : Fin 4, x j * δ j d
        have hδ_net : ∀ (j : Fin 4) (z : V),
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
            rw [Finset.sum_comm (t := (Finset.univ : Finset (Fin 4))),
              Finset.sum_comm (t := (Finset.univ : Finset (Fin 4))),
              ← Finset.sum_sub_distrib]
            have hpull : ∀ j : Fin 4,
                ∑ d ∈ Finset.univ.filter (fun d => H.dst d = z), x j * δ j d -
                ∑ d ∈ Finset.univ.filter (fun d => H.src d = z), x j * δ j d =
                  x j * ((if v (root j) = z then 1 else 0) - (if w = z then 1 else 0)) := by
              intro j
              rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_sub, hδ_net j z]
            rw [Finset.sum_congr rfl (fun j _ => hpull j)]
            have hsplit : ∀ j : Fin 4,
                x j * ((if v (root j) = z then (1 : ZMod 5) else 0) - (if w = z then 1 else 0)) =
                  (if v (root j) = z then x j else 0) - (if w = z then x j else 0) := by
              intro j; by_cases h1 : v (root j) = z <;> by_cases h2 : w = z <;> simp [h1, h2]
            simp_rw [hsplit, Finset.sum_sub_distrib]
            have hw_sum : ∑ j : Fin 4, (if w = z then x j else 0) = 0 := by
              by_cases hwz : w = z
              · simp only [hwz, ↓reduceIte]
                have hu : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
                rw [hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
                  Finset.sum_insert (by decide), Finset.sum_singleton]
                simpa only [add_assoc] using hx_sum
              · simp [hwz]
            have hroot_sum : ∑ j : Fin 4, (if v (root j) = z then x j else 0) = 0 := by
              by_cases hex : ∃ i₀ : Fin 4, v (root i₀) = z
              · rcases hex with ⟨i₀, hi₀⟩
                have heq_iff : ∀ j : Fin 4, v (root j) = z ↔ TConn T i₀ j := by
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
                      have hiff : ∀ k : Fin 4, TConn T k i₀ ↔ TConn T k j := fun k =>
                        ⟨fun h => hconn_trans _ _ _ h hij,
                         fun h => hconn_trans _ _ _ h (hconn_symm _ _ hij)⟩
                      by_cases hk0 : TConn T 0 i₀ <;>
                      by_cases hk1 : TConn T 1 i₀ <;>
                      by_cases hk2 : TConn T 2 i₀ <;>
                      simp [hk0, hk1, hk2, (hiff 0).mp, (hiff 1).mp, (hiff 2).mp,
                        mt (hiff 0).mpr, mt (hiff 1).mpr, mt (hiff 2).mpr]
                    rw [← hri_rj, hi₀]
                simp_rw [heq_iff]
                rw [← Finset.sum_filter]
                exact hcompat i₀
              · push Not at hex
                exact Finset.sum_eq_zero fun j _ => by simp [hex j]
            rw [hroot_sum, hw_sum, sub_self]
          exact sub_eq_zero.mp hnet_φ
        · have hei_notT : e i ∉ T := fun h =>
            hT_no_B4 (e i) h (by rw [← hB₄_img]; exact Finset.mem_image_of_mem e (Finset.mem_univ i))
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
          have hd_notB : d ∉ B₄ := (Finset.mem_sdiff.mp hdS0).2
          dsimp [φ₀, δ]
          refine Finset.sum_eq_zero fun j _ => ?_
          have hdj : d ≠ e j := fun h =>
            hd_notB (h ▸ (by rw [← hB₄_img]; exact Finset.mem_image_of_mem e (Finset.mem_univ j)))
          rw [(P_tr j).flow_eq_zero_of_notMem hd_notT]
          simp [hdj]
    let r01 := decide (TConn T 0 1)
    let r02 := decide (TConn T 0 2)
    let r03 := decide (TConn T 0 3)
    let r12 := decide (TConn T 1 2)
    let r13 := decide (TConn T 1 3)
    let r23 := decide (TConn T 2 3)
    have hsym_eq : ∀ a b : Fin 4,
        symRel4 r01 r02 r03 r12 r13 r23 a b = decide (TConn T a b) := by
      have hf4 : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
      intro a b
      rcases hf4 a with rfl | rfl | rfl | rfl <;>
      rcases hf4 b with rfl | rfl | rfl | rfl
      · simp [symRel4, TConn, Relation.ReflTransGen.refl]
      · rfl
      · rfl
      · rfl
      · dsimp [symRel4, r01]
        by_cases h : TConn T 0 1
        · simp [h]; exact reflTransGen_adjIn_symm4 H T h
        · have h' : ¬ TConn T 1 0 := fun h10 => h (reflTransGen_adjIn_symm4 H T h10)
          simp [h, h']
      · simp [symRel4, TConn, Relation.ReflTransGen.refl]
      · rfl
      · rfl
      · dsimp [symRel4, r02]
        by_cases h : TConn T 0 2
        · simp [h]; exact reflTransGen_adjIn_symm4 H T h
        · have h' : ¬ TConn T 2 0 := fun h20 => h (reflTransGen_adjIn_symm4 H T h20)
          simp [h, h']
      · dsimp [symRel4, r12]
        by_cases h : TConn T 1 2
        · simp [h]; exact reflTransGen_adjIn_symm4 H T h
        · have h' : ¬ TConn T 2 1 := fun h21 => h (reflTransGen_adjIn_symm4 H T h21)
          simp [h, h']
      · simp [symRel4, TConn, Relation.ReflTransGen.refl]
      · rfl
      · dsimp [symRel4, r03]
        by_cases h : TConn T 0 3
        · simp [h]; exact reflTransGen_adjIn_symm4 H T h
        · have h' : ¬ TConn T 3 0 := fun h30 => h (reflTransGen_adjIn_symm4 H T h30)
          simp [h, h']
      · dsimp [symRel4, r13]
        by_cases h : TConn T 1 3
        · simp [h]; exact reflTransGen_adjIn_symm4 H T h
        · have h' : ¬ TConn T 3 1 := fun h31 => h (reflTransGen_adjIn_symm4 H T h31)
          simp [h, h']
      · dsimp [symRel4, r23]
        by_cases h : TConn T 2 3
        · simp [h]; exact reflTransGen_adjIn_symm4 H T h
        · have h' : ¬ TConn T 3 2 := fun h32 => h (reflTransGen_adjIn_symm4 H T h32)
          simp [h, h']
      · simp [symRel4, TConn, Relation.ReflTransGen.refl]
    have htrans : ∀ a b c : Fin 4,
        symRel4 r01 r02 r03 r12 r13 r23 a b = true →
        symRel4 r01 r02 r03 r12 r13 r23 b c = true →
        symRel4 r01 r02 r03 r12 r13 r23 a c = true := by
      intro a b c hab hbc
      rw [hsym_eq] at hab hbc ⊢
      exact decide_eq_true ((of_decide_eq_true hab).trans (of_decide_eq_true hbc))
    have hbool_iff : ∀ a b : Fin 4,
        TConn T a b ↔ symRel4 r01 r02 r03 r12 r13 r23 a b = true := by
      intro a b; rw [hsym_eq]; exact Iff.symm decide_eq_true_iff
    have hu4 : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
    have hf4_all : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
    rcases symRel4_classify r01 r02 r03 r12 r13 r23 htrans with
      hsing | h0 | h1 | h2 | h3
    · have hex_iso : ∃ i₀ : Fin 4, ∀ j : Fin 4, TConn T i₀ j ↔ j = i₀ := by
        rcases hsing with h_0 | h_1 | h_2 | h_3
        · refine ⟨0, fun j => ?_⟩
          rw [hbool_iff]; rcases hf4_all j with rfl | rfl | rfl | rfl <;> simp [symRel4, h_0]
        · refine ⟨1, fun j => ?_⟩
          rw [hbool_iff]; rcases hf4_all j with rfl | rfl | rfl | rfl <;> simp [symRel4, h_1]
        · refine ⟨2, fun j => ?_⟩
          rw [hbool_iff]; rcases hf4_all j with rfl | rfl | rfl | rfl <;> simp [symRel4, h_2]
        · refine ⟨3, fun j => ?_⟩
          rw [hbool_iff]; rcases hf4_all j with rfl | rfl | rfl | rfl <;> simp [symRel4, h_3]
      rcases hex_iso with ⟨i₀, hiso⟩
      have hnot_MT : ¬ MT.Nonempty := by
        rw [hMT_nonempty_iff]
        intro hall
        have hflt : (Finset.univ : Finset (Fin 4)).filter (fun j => TConn T i₀ j) = {i₀} := by
          ext j; simp [hiso j]
        have hi := hall i₀
        rw [hflt, Finset.sum_singleton] at hi
        exact hx_nz i₀ hi
      have hMT_zero : (MT.card : ℤ) = 0 := by
        rw [Finset.not_nonempty_iff_eq_empty.mp hnot_MT]; rfl
      have hn0 : ¬ isType0 T := by
        dsimp [isType0]; simp only [hbool_iff]
        rcases hsing with h_0 | h_1 | h_2 | h_3
        · simp [symRel4, h_0]
        · simp [symRel4, h_1]
        · simp [symRel4, h_2]
        · simp [symRel4, h_3]
      have hn1 : ¬ isType1 T := by
        dsimp [isType1]; simp only [hbool_iff]
        rcases hsing with h_0 | h_1 | h_2 | h_3
        · simp [symRel4, h_0]
        · simp [symRel4, h_1]
        · simp [symRel4, h_2]
        · simp [symRel4, h_3]
      have hn2 : ¬ isType2 T := by
        dsimp [isType2]; simp only [hbool_iff]
        rcases hsing with h_0 | h_1 | h_2 | h_3
        · simp [symRel4, h_0]
        · simp [symRel4, h_1]
        · simp [symRel4, h_2]
        · simp [symRel4, h_3]
      have hn3 : ¬ isType3 T := by
        dsimp [isType3]; simp only [hbool_iff]
        rcases hsing with h_0 | h_1 | h_2 | h_3
        · simp [symRel4, h_0]
        · simp [symRel4, h_1]
        · simp [symRel4, h_2]
        · simp [symRel4, h_3]
      simp [hMT_zero, hn0, hn1, hn2, hn3]
    · have ht0 : isType0 T := by
        dsimp [isType0]; simp only [hbool_iff]; simp [symRel4, h0]
      have hn1 : ¬ isType1 T := fun h => h.2.1 ht0.2.1
      have hn2 : ¬ isType2 T := fun h => h.1 ht0.1
      have hn3 : ¬ isType3 T := fun h => h.1 ht0.1
      have hne : MT.Nonempty := by
        rw [hMT_nonempty_iff]
        intro i
        have hall_conn : (Finset.univ : Finset (Fin 4)).filter (fun j => TConn T i j) = Finset.univ := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          rw [hbool_iff]; rcases hf4_all i with rfl | rfl | rfl | rfl <;>
            rcases hf4_all j with rfl | rfl | rfl | rfl <;> simp [symRel4, h0]
        rw [hall_conn, hu4, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_singleton]
        simpa only [add_assoc] using hx_sum
      rw [hMT_card_of_nonempty hne]
      simp [ht0, hn1, hn2, hn3, termWeight]
    · have ht1 : isType1 T := by
        dsimp [isType1]; simp only [hbool_iff]; simp [symRel4, h1]
      have hn0 : ¬ isType0 T := fun h => ht1.2.1 h.2.1
      have hn2 : ¬ isType2 T := fun h => h.1 ht1.1
      have hn3 : ¬ isType3 T := fun h => h.1 ht1.1
      have hne_iff : MT.Nonempty ↔ x 0 + x 1 = 0 := by
        rw [hMT_nonempty_iff]
        have hf0 : (Finset.univ : Finset (Fin 4)).filter (fun j => TConn T 0 j) = {0, 1} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hbool_iff]
          rcases hf4_all j with rfl | rfl | rfl | rfl <;> simp [symRel4, h1]
        have hf1 : (Finset.univ : Finset (Fin 4)).filter (fun j => TConn T 1 j) = {0, 1} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hbool_iff]
          rcases hf4_all j with rfl | rfl | rfl | rfl <;> simp [symRel4, h1]
        have hf2 : (Finset.univ : Finset (Fin 4)).filter (fun j => TConn T 2 j) = {2, 3} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hbool_iff]
          rcases hf4_all j with rfl | rfl | rfl | rfl <;> simp [symRel4, h1]
        have hf3 : (Finset.univ : Finset (Fin 4)).filter (fun j => TConn T 3 j) = {2, 3} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hbool_iff]
          rcases hf4_all j with rfl | rfl | rfl | rfl <;> simp [symRel4, h1]
        constructor
        · intro hall; have := hall 0; rw [hf0, Finset.sum_pair (by decide)] at this; exact this
        · intro hx01 i
          have hx23 : x 2 + x 3 = 0 := by
            calc x 2 + x 3 = (x 0 + x 1 + x 2 + x 3) - (x 0 + x 1) := by ring
              _ = 0 := by rw [hx_sum, hx01, sub_self]
          rcases hf4_all i with rfl | rfl | rfl | rfl
          · rw [hf0, Finset.sum_pair (by decide)]; exact hx01
          · rw [hf1, Finset.sum_pair (by decide)]; exact hx01
          · rw [hf2, Finset.sum_pair (by decide)]; exact hx23
          · rw [hf3, Finset.sum_pair (by decide)]; exact hx23
      by_cases hx01 : x 0 + x 1 = 0
      · rw [hMT_card_of_nonempty (hne_iff.mpr hx01)]; simp [hx01, hn0, ht1, hn2, hn3, termWeight]
      · have hemp : MT = ∅ := Finset.not_nonempty_iff_eq_empty.mp (mt hne_iff.mp hx01)
        simp [hemp, hx01, hn0, hn2, hn3]
    · have ht2 : isType2 T := by
        dsimp [isType2]; simp only [hbool_iff]; simp [symRel4, h2]
      have hn0 : ¬ isType0 T := fun h => ht2.1 h.1
      have hn1 : ¬ isType1 T := fun h => ht2.1 h.1
      have hn3 : ¬ isType3 T := fun h => h.2.1 ht2.2.1
      have hne_iff : MT.Nonempty ↔ x 0 + x 2 = 0 := by
        rw [hMT_nonempty_iff]
        have hf0 : (Finset.univ : Finset (Fin 4)).filter (fun j => TConn T 0 j) = {0, 2} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hbool_iff]
          rcases hf4_all j with rfl | rfl | rfl | rfl <;> simp [symRel4, h2]
        have hf1 : (Finset.univ : Finset (Fin 4)).filter (fun j => TConn T 1 j) = {1, 3} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hbool_iff]
          rcases hf4_all j with rfl | rfl | rfl | rfl <;> simp [symRel4, h2]
        have hf2 : (Finset.univ : Finset (Fin 4)).filter (fun j => TConn T 2 j) = {0, 2} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hbool_iff]
          rcases hf4_all j with rfl | rfl | rfl | rfl <;> simp [symRel4, h2]
        have hf3 : (Finset.univ : Finset (Fin 4)).filter (fun j => TConn T 3 j) = {1, 3} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hbool_iff]
          rcases hf4_all j with rfl | rfl | rfl | rfl <;> simp [symRel4, h2]
        constructor
        · intro hall; have := hall 0; rw [hf0, Finset.sum_pair (by decide)] at this; exact this
        · intro hx02 i
          have hx13 : x 1 + x 3 = 0 := by
            calc x 1 + x 3 = (x 0 + x 1 + x 2 + x 3) - (x 0 + x 2) := by ring
              _ = 0 := by rw [hx_sum, hx02, sub_self]
          rcases hf4_all i with rfl | rfl | rfl | rfl
          · rw [hf0, Finset.sum_pair (by decide)]; exact hx02
          · rw [hf1, Finset.sum_pair (by decide)]; exact hx13
          · rw [hf2, Finset.sum_pair (by decide)]; exact hx02
          · rw [hf3, Finset.sum_pair (by decide)]; exact hx13
      by_cases hx02 : x 0 + x 2 = 0
      · rw [hMT_card_of_nonempty (hne_iff.mpr hx02)]; simp [hx02, hn0, hn1, ht2, hn3, termWeight]
      · have hemp : MT = ∅ := Finset.not_nonempty_iff_eq_empty.mp (mt hne_iff.mp hx02)
        simp [hemp, hx02, hn0, hn1, hn3]
    · have ht3 : isType3 T := by
        dsimp [isType3]; simp only [hbool_iff]; simp [symRel4, h3]
      have hn0 : ¬ isType0 T := fun h => ht3.1 h.1
      have hn1 : ¬ isType1 T := fun h => ht3.1 h.1
      have hn2 : ¬ isType2 T := fun h => ht3.2.1 h.2.1
      have hne_iff : MT.Nonempty ↔ x 0 + x 3 = 0 := by
        rw [hMT_nonempty_iff]
        have hf0 : (Finset.univ : Finset (Fin 4)).filter (fun j => TConn T 0 j) = {0, 3} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hbool_iff]
          rcases hf4_all j with rfl | rfl | rfl | rfl <;> simp [symRel4, h3]
        have hf1 : (Finset.univ : Finset (Fin 4)).filter (fun j => TConn T 1 j) = {1, 2} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hbool_iff]
          rcases hf4_all j with rfl | rfl | rfl | rfl <;> simp [symRel4, h3]
        have hf2 : (Finset.univ : Finset (Fin 4)).filter (fun j => TConn T 2 j) = {1, 2} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hbool_iff]
          rcases hf4_all j with rfl | rfl | rfl | rfl <;> simp [symRel4, h3]
        have hf3 : (Finset.univ : Finset (Fin 4)).filter (fun j => TConn T 3 j) = {0, 3} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hbool_iff]
          rcases hf4_all j with rfl | rfl | rfl | rfl <;> simp [symRel4, h3]
        constructor
        · intro hall; have := hall 0; rw [hf0, Finset.sum_pair (by decide)] at this; exact this
        · intro hx03 i
          have hx12 : x 1 + x 2 = 0 := by
            calc x 1 + x 2 = (x 0 + x 1 + x 2 + x 3) - (x 0 + x 3) := by ring
              _ = 0 := by rw [hx_sum, hx03, sub_self]
          rcases hf4_all i with rfl | rfl | rfl | rfl
          · rw [hf0, Finset.sum_pair (by decide)]; exact hx03
          · rw [hf1, Finset.sum_pair (by decide)]; exact hx12
          · rw [hf2, Finset.sum_pair (by decide)]; exact hx12
          · rw [hf3, Finset.sum_pair (by decide)]; exact hx03
      by_cases hx03 : x 0 + x 3 = 0
      · rw [hMT_card_of_nonempty (hne_iff.mpr hx03)]; simp [hx03, hn0, hn1, hn2, ht3, termWeight]
      · have hemp : MT = ∅ := Finset.not_nonempty_iff_eq_empty.mp (mt hne_iff.mp hx03)
        simp [hemp, hx03, hn0, hn1, hn2]
  rw [Finset.sum_congr rfl hT_eval,
    Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hs0 : ∑ T ∈ S₀.powerset, (if isType0 T then termWeight T else 0) = α₀ := by
    rw [← Finset.sum_filter]
  have hs1 : ∑ T ∈ S₀.powerset,
      (if x 0 + x 1 = 0 then (if isType1 T then termWeight T else 0) else 0) =
      if x 0 + x 1 = 0 then α₁ else 0 := by
    by_cases h : x 0 + x 1 = 0
    · simp only [h, ↓reduceIte]; rw [← Finset.sum_filter]
    · simp [h]
  have hs2 : ∑ T ∈ S₀.powerset,
      (if x 0 + x 2 = 0 then (if isType2 T then termWeight T else 0) else 0) =
      if x 0 + x 2 = 0 then α₂ else 0 := by
    by_cases h : x 0 + x 2 = 0
    · simp only [h, ↓reduceIte]; rw [← Finset.sum_filter]
    · simp [h]
  have hs3 : ∑ T ∈ S₀.powerset,
      (if x 0 + x 3 = 0 then (if isType3 T then termWeight T else 0) else 0) =
      if x 0 + x 3 = 0 then α₃ else 0 := by
    by_cases h : x 0 + x 3 = 0
    · simp only [h, ↓reduceIte]; rw [← Finset.sum_filter]
    · simp [h]
  rw [hs0, hs1, hs2, hs3]

end TruthMines.TutteFiveFlowConjecture
