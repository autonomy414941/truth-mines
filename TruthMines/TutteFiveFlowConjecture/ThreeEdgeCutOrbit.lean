import TruthMines.TutteFiveFlowConjecture.InclusionExclusionCount
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TruthMines.TutteFiveFlowConjecture.Defs
import TruthMines.TutteFiveFlowConjecture.KleinFourFlow

/-!
# Universal `(ZMod 5)` Degree-`3` Boundary Orbit Equidistribution Theorem

Proves that for **any** finite oriented multigraph `H`, any vertex `w`, and any three distinct
non-loop edges `e₁, e₂, e₃` forming `incidentEdges H w = {e₁, e₂, e₃}`, the exact number of
nowhere-zero `(ZMod 5)`-circulations on `H` whose signed outgoing boundary values at `w` satisfy
`outFromVertex H w φ e₁ = outFromVertex H w φ e₂` equals the number satisfying
`outFromVertex H w φ e₂ = outFromVertex H w φ e₃` and equals the number satisfying
`outFromVertex H w φ e₁ = outFromVertex H w φ e₃` (`card_orbitFlows_eq`).

Consequently, whenever `HasNowhereZeroGroupFlow H (ZMod 5)` holds, **every** one of the three
boundary pairings at `w` is realized by a nowhere-zero `(ZMod 5)`-circulation
(`exists_zmod5_flow_degreeThree_prescribed_pair`), providing the algebraic engine for the
unconditional `3`-edge-cut contraction splitting theorem in `ThreeEdgeCutReduction.lean`.
-/

set_option autoImplicit false

namespace TruthMines.TutteFiveFlowConjecture

open scoped BigOperators
open TruthMines.TutteFiveFlowUnitVectors

/-- Signed outgoing `(ZMod 5)`-flow from vertex `w` along edge `e`. -/
def outFromVertex {V E : Type} [DecidableEq V] (H : OrientedGraph V E) (w : V)
    (φ : E → ZMod 5) (e : E) : ZMod 5 :=
  if H.src e = w then φ e else -φ e

/-- Nowhere-zero `(ZMod 5)`-circulations on `H` whose signed outgoing values from `w` on `eₐ` and
`e_b` coincide. -/
noncomputable def orbitFlows {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (H : OrientedGraph V E) (w : V) (eₐ e_b : E) : Finset (E → ZMod 5) :=
  letI := Classical.decPred (fun φ : E → ZMod 5 =>
    IsCirculation H φ ∧ (∀ e : E, φ e ≠ 0) ∧
    outFromVertex H w φ eₐ = outFromVertex H w φ e_b)
  Finset.univ.filter (fun φ : E → ZMod 5 =>
    IsCirculation H φ ∧ (∀ e : E, φ e ≠ 0) ∧
    outFromVertex H w φ eₐ = outFromVertex H w φ e_b)

private lemma zmod5_zero_sum_triple_pair :
    ∀ a b c : ZMod 5, a ≠ 0 → b ≠ 0 → c ≠ 0 → a + b + c = 0 →
      a = b ∨ b = c ∨ a = c := by
  decide

private lemma zmod5_zero_sum_eq_three_mul :
    ∀ a b c : ZMod 5, a + b + c = 0 → a = b → c = 3 * a := by
  decide

private lemma zmod5_orbit_shift_12_to_23 :
    ∀ a b c : ZMod 5, a ≠ 0 → b ≠ 0 → c ≠ 0 → a + b + c = 0 → a = b →
      let a' := a + 2 * b
      let b' := b
      let c' := c - 2 * b
      a' ≠ 0 ∧ b' ≠ 0 ∧ c' ≠ 0 ∧ b' = c' := by
  decide

private lemma zmod5_orbit_shift_23_to_12 :
    ∀ a b c : ZMod 5, a ≠ 0 → b ≠ 0 → c ≠ 0 → a + b + c = 0 → b = c →
      let a' := a - 2 * b
      let b' := b
      let c' := c + 2 * b
      a' ≠ 0 ∧ b' ≠ 0 ∧ c' ≠ 0 ∧ a' = b' := by
  decide

/-- Conservation of signed outgoing flow `outFromVertex H w φ` at a degree-`3` vertex `w` with
non-loop incident edges `{e₁, e₂, e₃}`. -/
lemma sum_outFromVertex_degreeThree_eq_zero
    {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {H : OrientedGraph V E} {w : V} {e₁ e₂ e₃ : E}
    (hne12 : e₁ ≠ e₂) (hne13 : e₁ ≠ e₃) (hne23 : e₂ ≠ e₃)
    (hinc : incidentEdges H w = {e₁, e₂, e₃})
    (hloop1 : H.src e₁ ≠ H.dst e₁) (hloop2 : H.src e₂ ≠ H.dst e₂) (hloop3 : H.src e₃ ≠ H.dst e₃)
    {φ : E → ZMod 5} (hφ : IsCirculation H φ) :
    outFromVertex H w φ e₁ + outFromVertex H w φ e₂ + outFromVertex H w φ e₃ = 0 := by
  have hpt : ∀ e : E,
      (if H.src e = w then φ e else 0) - (if H.dst e = w then φ e else 0) =
        if e ∈ ({e₁, e₂, e₃} : Finset E) then outFromVertex H w φ e else 0 := by
    intro e
    by_cases hmem : e ∈ ({e₁, e₂, e₃} : Finset E)
    · have he_inc : e ∈ incidentEdges H w := hinc.symm ▸ hmem
      have hnl : H.src e ≠ H.dst e := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl
        · exact hloop1
        · exact hloop2
        · exact hloop3
      simp only [hmem, ↓reduceIte, outFromVertex]
      rcases (Finset.mem_filter.mp he_inc).2 with hd | hs
      · have hns : H.src e ≠ w := fun h => hnl (h.trans hd.symm)
        simp [hd, hns]
      · have hnd : H.dst e ≠ w := fun h => hnl (hs.trans h.symm)
        simp [hs, hnd]
    · have hnot_inc : e ∉ incidentEdges H w := fun h => hmem (hinc ▸ h)
      have hnd : H.dst e ≠ w := fun h =>
        hnot_inc (Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inl h⟩)
      have hns : H.src e ≠ w := fun h =>
        hnot_inc (Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inr h⟩)
      simp [hmem, hns, hnd]
  have hsum_zero :
      ∑ e : E, ((if H.src e = w then φ e else 0) - (if H.dst e = w then φ e else 0)) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter, hφ w, sub_self]
  have hsum_three :
      ∑ e : E, (if e ∈ ({e₁, e₂, e₃} : Finset E) then outFromVertex H w φ e else 0) =
        outFromVertex H w φ e₁ + outFromVertex H w φ e₂ + outFromVertex H w φ e₃ := by
    rw [← Finset.sum_filter]
    have hfeq : Finset.univ.filter (fun e : E => e ∈ ({e₁, e₂, e₃} : Finset E)) = {e₁, e₂, e₃} := by
      ext e; simp
    rw [hfeq, Finset.sum_insert (by simp [hne12, hne13]),
      Finset.sum_insert (by simp [hne23]), Finset.sum_singleton, add_assoc]
  rw [Finset.sum_congr rfl (fun e _ => hpt e), hsum_three] at hsum_zero
  exact hsum_zero

/-- **Universal `(ZMod 5)` Degree-`3` Orbit Equidistribution Theorem (`|orbitFlows e₁ e₂| = |orbitFlows e₂ e₃|`)**:
at any vertex `w` of any finite oriented multigraph `H` whose incident edges are three distinct
non-loop edges `{e₁, e₂, e₃}`, the exact number of nowhere-zero `(ZMod 5)`-circulations on `H`
having equal signed outgoing values on `(e₁, e₂)` equals the number having equal signed outgoing
values on `(e₂, e₃)`. -/
theorem card_orbitFlows_eq
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (H : OrientedGraph V E) (w : V) {e₁ e₂ e₃ : E}
    (hne12 : e₁ ≠ e₂) (hne13 : e₁ ≠ e₃) (hne23 : e₂ ≠ e₃)
    (hinc : incidentEdges H w = {e₁, e₂, e₃})
    (hloop1 : H.src e₁ ≠ H.dst e₁) (hloop2 : H.src e₂ ≠ H.dst e₂) (hloop3 : H.src e₃ ≠ H.dst e₃) :
    (orbitFlows H w e₁ e₂).card = (orbitFlows H w e₂ e₃).card := by
  classical
  set B₃ : Finset E := {e₁, e₂, e₃}
  set S₀ : Finset E := Finset.univ \ B₃
  let P₁₂ (φ : E → ZMod 5) : Prop :=
    IsCirculation H φ ∧ φ e₁ ≠ 0 ∧ φ e₂ ≠ 0 ∧ φ e₃ ≠ 0 ∧
      outFromVertex H w φ e₁ = outFromVertex H w φ e₂
  let P₂₃ (φ : E → ZMod 5) : Prop :=
    IsCirculation H φ ∧ φ e₁ ≠ 0 ∧ φ e₂ ≠ 0 ∧ φ e₃ ≠ 0 ∧
      outFromVertex H w φ e₂ = outFromVertex H w φ e₃
  have horb12 : orbitFlows H w e₁ e₂ =
      Finset.univ.filter (fun φ : E → ZMod 5 => P₁₂ φ ∧ ∀ e ∈ S₀, φ e ≠ 0) := by
    ext φ
    simp only [orbitFlows, Finset.mem_filter, Finset.mem_univ, true_and, P₁₂, S₀, B₃,
      Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hc, hnz, heq⟩
      exact ⟨⟨hc, hnz e₁, hnz e₂, hnz e₃, heq⟩, fun e _ => hnz e⟩
    · rintro ⟨⟨hc, h1, h2, h3, heq⟩, hall⟩
      refine ⟨hc, fun e => ?_, heq⟩
      by_cases hm : e = e₁ ∨ e = e₂ ∨ e = e₃
      · rcases hm with rfl | rfl | rfl <;> assumption
      · exact hall e hm
  have horb23 : orbitFlows H w e₂ e₃ =
      Finset.univ.filter (fun φ : E → ZMod 5 => P₂₃ φ ∧ ∀ e ∈ S₀, φ e ≠ 0) := by
    ext φ
    simp only [orbitFlows, Finset.mem_filter, Finset.mem_univ, true_and, P₂₃, S₀, B₃,
      Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hc, hnz, heq⟩
      exact ⟨⟨hc, hnz e₁, hnz e₂, hnz e₃, heq⟩, fun e _ => hnz e⟩
    · rintro ⟨⟨hc, h1, h2, h3, heq⟩, hall⟩
      refine ⟨hc, fun e => ?_, heq⟩
      by_cases hm : e = e₁ ∨ e = e₂ ∨ e = e₃
      · rcases hm with rfl | rfl | rfl <;> assumption
      · exact hall e hm
  -- Prove `(𝓜₁₂ T).card = (𝓜₂₃ T).card` for every `T ⊆ S₀`!
  have hM_eq : ∀ T ∈ S₀.powerset,
      (Finset.univ.filter (fun φ : E → ZMod 5 => P₁₂ φ ∧ ∀ e ∈ S₀ \ T, φ e = 0)).card =
      (Finset.univ.filter (fun φ : E → ZMod 5 => P₂₃ φ ∧ ∀ e ∈ S₀ \ T, φ e = 0)).card := by
    intro T hT
    have hT_sub : T ⊆ S₀ := Finset.mem_powerset.mp hT
    set M₁₂ := Finset.univ.filter (fun φ : E → ZMod 5 => P₁₂ φ ∧ ∀ e ∈ S₀ \ T, φ e = 0)
    set M₂₃ := Finset.univ.filter (fun φ : E → ZMod 5 => P₂₃ φ ∧ ∀ e ∈ S₀ \ T, φ e = 0)
    by_cases hempty : M₁₂ = ∅ ∧ M₂₃ = ∅
    · rw [hempty.1, hempty.2]
    -- Otherwise there exists `φ₀ ∈ M₁₂ ∪ M₂₃`!
    have hex_φ₀ : ∃ φ₀ : E → ZMod 5,
        IsCirculation H φ₀ ∧ φ₀ e₁ ≠ 0 ∧ φ₀ e₂ ≠ 0 ∧ φ₀ e₃ ≠ 0 ∧
        (outFromVertex H w φ₀ e₁ = outFromVertex H w φ₀ e₂ ∨
         outFromVertex H w φ₀ e₂ = outFromVertex H w φ₀ e₃) ∧
        ∀ e ∈ S₀ \ T, φ₀ e = 0 := by
      by_cases h1 : M₁₂.Nonempty
      · rcases h1 with ⟨φ₀, hφ₀⟩
        rcases (Finset.mem_filter.mp hφ₀).2 with ⟨⟨hc, nz1, nz2, nz3, ho⟩, hz⟩
        exact ⟨φ₀, hc, nz1, nz2, nz3, Or.inl ho, hz⟩
      · have hM12_emp : M₁₂ = ∅ := Finset.not_nonempty_iff_eq_empty.mp h1
        have hM23_ne : M₂₃ ≠ ∅ := fun h2 => hempty ⟨hM12_emp, h2⟩
        rcases Finset.nonempty_iff_ne_empty.mpr hM23_ne with ⟨φ₀, hφ₀⟩
        rcases (Finset.mem_filter.mp hφ₀).2 with ⟨⟨hc, nz1, nz2, nz3, ho⟩, hz⟩
        exact ⟨φ₀, hc, nz1, nz2, nz3, Or.inr ho, hz⟩
    rcases hex_φ₀ with ⟨φ₀, hφ₀_circ, hnz1, hnz2, hnz3, horb₀, hφ₀_zero⟩
    let otherEnd (e : E) : V := if H.src e = w then H.dst e else H.src e
    set v₁ := otherEnd e₁
    set v₂ := otherEnd e₂
    set v₃ := otherEnd e₃
    have hend_spec : ∀ {e : E}, e ∈ B₃ →
        otherEnd e ≠ w ∧
        ((H.src e = w ∧ H.dst e = otherEnd e) ∨ (H.dst e = w ∧ H.src e = otherEnd e)) := by
      intro e he
      have he_inc : e ∈ incidentEdges H w := hinc.symm ▸ he
      have hnl : H.src e ≠ H.dst e := by
        simp only [B₃, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl <;> assumption
      rcases (Finset.mem_filter.mp he_inc).2 with hd | hs
      · have hns : H.src e ≠ w := fun h => hnl (h.trans hd.symm)
        exact ⟨by simp [otherEnd, hns], Or.inr ⟨hd, by simp [otherEnd, hns]⟩⟩
      · have hnd : H.dst e ≠ w := fun h => hnl (hs.trans h.symm)
        exact ⟨by simp [otherEnd, hs]; exact hnd, Or.inl ⟨hs, by simp [otherEnd, hs]⟩⟩
    have hv1_spec : v₁ ≠ w ∧ ((H.src e₁ = w ∧ H.dst e₁ = v₁) ∨ (H.dst e₁ = w ∧ H.src e₁ = v₁)) :=
      hend_spec (by simp [B₃] : e₁ ∈ B₃)
    have hv2_spec : v₂ ≠ w ∧ ((H.src e₂ = w ∧ H.dst e₂ = v₂) ∨ (H.dst e₂ = w ∧ H.src e₂ = v₂)) :=
      hend_spec (by simp [B₃] : e₂ ∈ B₃)
    have hv3_spec : v₃ ≠ w ∧ ((H.src e₃ = w ∧ H.dst e₃ = v₃) ∨ (H.dst e₃ = w ∧ H.src e₃ = v₃)) :=
      hend_spec (by simp [B₃] : e₃ ∈ B₃)
    -- Show `Relation.ReflTransGen (AdjIn H T) v₁ v₃` using `C := compOf H T v₁`
    have hT_no_B3 : ∀ e ∈ T, e ∉ B₃ := fun e he => (Finset.mem_sdiff.mp (hT_sub he)).2
    have hconn13 : Relation.ReflTransGen (AdjIn H T) v₁ v₃ := by
      by_contra hnot_conn
      set C := compOf H T v₁
      have hv1_C : v₁ ∈ C := mem_compOf_self H T v₁
      have hv3_notC : v₃ ∉ C := fun h => hnot_conn ((mem_compOf_iff H T v₁ v₃).mp h)
      have hw_notC : w ∉ C := by
        intro hwC
        have hpath := (mem_compOf_iff H T v₁ w).mp hwC
        rcases Relation.ReflTransGen.cases_tail hpath with hvw | ⟨u, _, hstep⟩
        · exact hv1_spec.1 hvw.symm
        · rcases hstep with ⟨e, heT, hstep_eq⟩
          have he_inc : e ∈ incidentEdges H w := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ e, ?_⟩
            rcases hstep_eq with ⟨_, hd⟩ | ⟨hs, _⟩
            · exact Or.inl hd
            · exact Or.inr hs
          exact hT_no_B3 e heT (hinc ▸ he_inc)
      -- Every edge outside `B₃` crossing `C` has `φ₀ e = 0`!
      have hcut_zero_outside : ∀ e : E, e ∉ B₃ → CrossesCut H C e → φ₀ e = 0 := by
        intro e he_notB hcross
        have he_S0 : e ∈ S₀ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, he_notB⟩
        have he_notT : e ∉ T := by
          intro heT
          rcases hcross with ⟨hs, hd⟩ | ⟨hs, hd⟩
          · have hadj : AdjIn H T (H.src e) (H.dst e) := ⟨e, heT, Or.inl ⟨rfl, rfl⟩⟩
            exact hd ((mem_compOf_iff H T v₁ _).mpr
              (Relation.ReflTransGen.tail ((mem_compOf_iff H T v₁ _).mp hs) hadj))
          · have hadj : AdjIn H T (H.dst e) (H.src e) := ⟨e, heT, Or.inr ⟨rfl, rfl⟩⟩
            exact hs ((mem_compOf_iff H T v₁ _).mpr
              (Relation.ReflTransGen.tail ((mem_compOf_iff H T v₁ _).mp hd) hadj))
        exact hφ₀_zero e (Finset.mem_sdiff.mpr ⟨he_S0, he_notT⟩)
      -- Evaluate `∑_{in C} φ₀ - ∑_{out C} φ₀ = 0` on `C`!
      have hbalC : ∑ e ∈ inCutEdges H C, φ₀ e - ∑ e ∈ outCutEdges H C, φ₀ e = 0 := by
        rw [circulation_cut_eq hφ₀_circ C, sub_self]
      have hptC : ∀ e : E,
          (if e ∈ inCutEdges H C then φ₀ e else 0) - (if e ∈ outCutEdges H C then φ₀ e else 0) =
            if e = e₁ then outFromVertex H w φ₀ e₁
            else if e = e₂ then (if v₂ ∈ C then outFromVertex H w φ₀ e₂ else 0)
            else 0 := by
        intro e
        by_cases h1 : e = e₁
        · subst e
          rcases hv1_spec.2 with ⟨hs, hd⟩ | ⟨hd, hs⟩
          · have hin : e₁ ∈ inCutEdges H C :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs ▸ hw_notC, hd ▸ hv1_C⟩
            have hout : e₁ ∉ outCutEdges H C := fun h => hw_notC (hs ▸ (Finset.mem_filter.mp h).2.1)
            simp [hin, hout, outFromVertex, hs]
          · have hout : e₁ ∈ outCutEdges H C :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs ▸ hv1_C, hd ▸ hw_notC⟩
            have hin : e₁ ∉ inCutEdges H C := fun h => hw_notC (hd ▸ (Finset.mem_filter.mp h).2.2)
            have hns : H.src e₁ ≠ w := hs.symm ▸ hv1_spec.1
            simp [hin, hout, outFromVertex, hns]
        · by_cases h2 : e = e₂
          · subst e
            simp only [h1, ↓reduceIte]
            by_cases hv2C : v₂ ∈ C
            · rcases hv2_spec.2 with ⟨hs, hd⟩ | ⟨hd, hs⟩
              · have hin : e₂ ∈ inCutEdges H C :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs ▸ hw_notC, hd ▸ hv2C⟩
                have hout : e₂ ∉ outCutEdges H C := fun h => hw_notC (hs ▸ (Finset.mem_filter.mp h).2.1)
                simp [hv2C, hin, hout, outFromVertex, hs]
              · have hout : e₂ ∈ outCutEdges H C :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs ▸ hv2C, hd ▸ hw_notC⟩
                have hin : e₂ ∉ inCutEdges H C := fun h => hw_notC (hd ▸ (Finset.mem_filter.mp h).2.2)
                have hns : H.src e₂ ≠ w := hs.symm ▸ hv2_spec.1
                simp [hv2C, hin, hout, outFromVertex, hns]
            · rcases hv2_spec.2 with ⟨hs, hd⟩ | ⟨hd, hs⟩
              · have hin : e₂ ∉ inCutEdges H C := fun h => hv2C (hd ▸ (Finset.mem_filter.mp h).2.2)
                have hout : e₂ ∉ outCutEdges H C := fun h => hw_notC (hs ▸ (Finset.mem_filter.mp h).2.1)
                simp [hv2C, hin, hout]
              · have hin : e₂ ∉ inCutEdges H C := fun h => hw_notC (hd ▸ (Finset.mem_filter.mp h).2.2)
                have hout : e₂ ∉ outCutEdges H C := fun h => hv2C (hs ▸ (Finset.mem_filter.mp h).2.1)
                simp [hv2C, hin, hout]
          · simp only [h1, h2, ↓reduceIte]
            by_cases h3 : e = e₃
            · subst e
              rcases hv3_spec.2 with ⟨hs, hd⟩ | ⟨hd, hs⟩
              · have hin : e₃ ∉ inCutEdges H C := fun h => hv3_notC (hd ▸ (Finset.mem_filter.mp h).2.2)
                have hout : e₃ ∉ outCutEdges H C := fun h => hw_notC (hs ▸ (Finset.mem_filter.mp h).2.1)
                simp [hin, hout]
              · have hin : e₃ ∉ inCutEdges H C := fun h => hw_notC (hd ▸ (Finset.mem_filter.mp h).2.2)
                have hout : e₃ ∉ outCutEdges H C := fun h => hv3_notC (hs ▸ (Finset.mem_filter.mp h).2.1)
                simp [hin, hout]
            · have hnotB : e ∉ B₃ := by
                simp only [B₃, Finset.mem_insert, Finset.mem_singleton]; tauto
              by_cases hin : e ∈ inCutEdges H C
              · have hc : CrossesCut H C e := (mem_cutEdges_iff H C e).mp (Finset.mem_union_right _ hin)
                simp [hcut_zero_outside e hnotB hc]
              · by_cases hout : e ∈ outCutEdges H C
                · have hc : CrossesCut H C e := (mem_cutEdges_iff H C e).mp (Finset.mem_union_left _ hout)
                  simp [hcut_zero_outside e hnotB hc]
                · simp [hin, hout]
      have hsumC :
          outFromVertex H w φ₀ e₁ + (if v₂ ∈ C then outFromVertex H w φ₀ e₂ else 0) = 0 := by
        have hlhs :
            ∑ e : E, ((if e ∈ inCutEdges H C then φ₀ e else 0) -
              (if e ∈ outCutEdges H C then φ₀ e else 0)) = 0 := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
          simp [hbalC]
        rw [Finset.sum_congr rfl (fun e _ => hptC e)] at hlhs
        have hsplit : ∀ e : E,
            (if e = e₁ then outFromVertex H w φ₀ e₁
             else if e = e₂ then (if v₂ ∈ C then outFromVertex H w φ₀ e₂ else 0) else 0) =
            (if e = e₁ then outFromVertex H w φ₀ e₁ else 0) +
            (if e = e₂ then (if v₂ ∈ C then outFromVertex H w φ₀ e₂ else 0) else 0) := by
          intro e; by_cases h1 : e = e₁
          · subst e; simp [hne12]
          · simp [h1]
        simp_rw [hsplit, Finset.sum_add_distrib] at hlhs
        simpa using hlhs
      have hsum3 := sum_outFromVertex_degreeThree_eq_zero hne12 hne13 hne23 hinc
        hloop1 hloop2 hloop3 hφ₀_circ
      set a := outFromVertex H w φ₀ e₁
      set b := outFromVertex H w φ₀ e₂
      set c := outFromVertex H w φ₀ e₃
      have ha_nz : a ≠ 0 := by dsimp [a, outFromVertex]; split_ifs <;> simp [hnz1]
      have hb_nz : b ≠ 0 := by dsimp [b, outFromVertex]; split_ifs <;> simp [hnz2]
      have hc_nz : c ≠ 0 := by dsimp [c, outFromVertex]; split_ifs <;> simp [hnz3]
      by_cases hv2C : v₂ ∈ C
      · simp only [hv2C, ↓reduceIte] at hsumC
        have himp : ∀ x y z : ZMod 5, x ≠ 0 → y ≠ 0 → z ≠ 0 →
            x + y + z = 0 → x + y = 0 → False := by
          decide
        exact himp a b c ha_nz hb_nz hc_nz hsum3 hsumC
      · simp only [hv2C, ↓reduceIte, add_zero] at hsumC
        exact ha_nz hsumC
    -- Build the `T`-supported cycle circulation `δ` through `e₁`, `P : Trail H T v₁ v₃`, and `e₃`!
    rcases nonempty_trail_of_reflTransGen H T hconn13 with ⟨P⟩
    let unitOut (e : E) : ZMod 5 := if H.src e = w then 1 else -1
    let δ (e : E) : ZMod 5 :=
      (P.flow e : ZMod 5) + (if e = e₁ then unitOut e₁ else 0) -
        (if e = e₃ then unitOut e₃ else 0)
    have hunit_net : ∀ {e₀ : E} {v₀ : V} (hspec : v₀ ≠ w ∧
        ((H.src e₀ = w ∧ H.dst e₀ = v₀) ∨ (H.dst e₀ = w ∧ H.src e₀ = v₀)))
        (x : V),
        ∑ e ∈ Finset.univ.filter (fun e => H.dst e = x), (if e = e₀ then unitOut e₀ else 0) -
        ∑ e ∈ Finset.univ.filter (fun e => H.src e = x), (if e = e₀ then unitOut e₀ else 0) =
          (if v₀ = x then (1 : ZMod 5) else 0) - (if w = x then 1 else 0) := by
      intro e₀ v₀ hspec x
      simp only [Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hspec.2 with ⟨hs, hd⟩ | ⟨hd, hs⟩
      · simp only [unitOut, hs, ↓reduceIte, hd]
      · simp only [unitOut, hd, hs, hspec.1, ↓reduceIte]
        by_cases hx1 : v₀ = x <;> by_cases hx2 : w = x <;> simp [hx1, hx2]
    have hδ_circ : IsCirculation H δ := by
      intro x
      have hP_net :
          ∑ e ∈ Finset.univ.filter (fun e => H.dst e = x), (P.flow e : ZMod 5) -
          ∑ e ∈ Finset.univ.filter (fun e => H.src e = x), (P.flow e : ZMod 5) =
            (if v₃ = x then (1 : ZMod 5) else 0) - (if v₁ = x then 1 else 0) := by
        have hZ := P.netFlow_eq x
        have hcast := congrArg (fun n : ℤ => (n : ZMod 5)) hZ
        simpa using hcast
      have h1_net := hunit_net hv1_spec x
      have h3_net := hunit_net hv3_spec x
      have hdiff :
          ∑ e ∈ Finset.univ.filter (fun e => H.dst e = x), δ e -
          ∑ e ∈ Finset.univ.filter (fun e => H.src e = x), δ e = 0 := by
        dsimp only [δ]
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
        calc
          ((∑ e ∈ Finset.univ.filter (fun e => H.dst e = x), (P.flow e : ZMod 5) +
            ∑ e ∈ Finset.univ.filter (fun e => H.dst e = x), (if e = e₁ then unitOut e₁ else 0)) -
            ∑ e ∈ Finset.univ.filter (fun e => H.dst e = x), (if e = e₃ then unitOut e₃ else 0)) -
          ((∑ e ∈ Finset.univ.filter (fun e => H.src e = x), (P.flow e : ZMod 5) +
            ∑ e ∈ Finset.univ.filter (fun e => H.src e = x), (if e = e₁ then unitOut e₁ else 0)) -
            ∑ e ∈ Finset.univ.filter (fun e => H.src e = x), (if e = e₃ then unitOut e₃ else 0))
          = (∑ e ∈ Finset.univ.filter (fun e => H.dst e = x), (P.flow e : ZMod 5) -
             ∑ e ∈ Finset.univ.filter (fun e => H.src e = x), (P.flow e : ZMod 5)) +
            (∑ e ∈ Finset.univ.filter (fun e => H.dst e = x), (if e = e₁ then unitOut e₁ else 0) -
             ∑ e ∈ Finset.univ.filter (fun e => H.src e = x), (if e = e₁ then unitOut e₁ else 0)) -
            (∑ e ∈ Finset.univ.filter (fun e => H.dst e = x), (if e = e₃ then unitOut e₃ else 0) -
             ∑ e ∈ Finset.univ.filter (fun e => H.src e = x), (if e = e₃ then unitOut e₃ else 0)) := by
            ring
          _ = 0 := by rw [hP_net, h1_net, h3_net]; ring
      exact sub_eq_zero.mp hdiff
    have hδ_zero : ∀ e ∈ S₀ \ T, δ e = 0 := by
      intro e he
      rcases Finset.mem_sdiff.mp he with ⟨heS0, he_notT⟩
      have he_notB : e ∉ B₃ := (Finset.mem_sdiff.mp heS0).2
      have hne1 : e ≠ e₁ := fun h => he_notB (by simp [B₃, h])
      have hne3 : e ≠ e₃ := fun h => he_notB (by simp [B₃, h])
      simp [δ, P.flow_eq_zero_of_notMem he_notT, hne1, hne3]
    have hP_e1 : P.flow e₁ = 0 := P.flow_eq_zero_of_notMem (fun h => hT_no_B3 e₁ h (by simp [B₃]))
    have hP_e2 : P.flow e₂ = 0 := P.flow_eq_zero_of_notMem (fun h => hT_no_B3 e₂ h (by simp [B₃]))
    have hP_e3 : P.flow e₃ = 0 := P.flow_eq_zero_of_notMem (fun h => hT_no_B3 e₃ h (by simp [B₃]))
    have hout_δ1 : outFromVertex H w δ e₁ = 1 := by
      dsimp [outFromVertex, δ, unitOut]
      rw [hP_e1]; simp [hne13]; split_ifs <;> ring
    have hout_δ2 : outFromVertex H w δ e₂ = 0 := by
      dsimp [outFromVertex, δ]
      rw [hP_e2]; simp [hne12.symm, hne23]
    have hout_δ3 : outFromVertex H w δ e₃ = -1 := by
      dsimp [outFromVertex, δ, unitOut]
      rw [hP_e3]; simp [hne13.symm]; split_ifs <;> ring
    have hout_lin : ∀ (φ : E → ZMod 5) (k : ZMod 5) (e : E),
        outFromVertex H w (fun x => φ x + k * δ x) e =
          outFromVertex H w φ e + k * outFromVertex H w δ e := by
      intro φ k e; dsimp [outFromVertex]; split_ifs <;> ring
    have hcirc_add : ∀ {φ : E → ZMod 5}, IsCirculation H φ → ∀ k : ZMod 5,
        IsCirculation H (fun x => φ x + k * δ x) := by
      intro φ hφ k x
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hφ x, hδ_circ x]
    -- Bijection `M₁₂ → M₂₃` via `φ ↦ φ + (2 * outFromVertex H w φ e₂) • δ`
    refine Finset.card_bij
      (fun φ _ => fun e => φ e + (2 * outFromVertex H w φ e₂) * δ e) ?_ ?_ ?_
    · intro φ hφ
      rcases (Finset.mem_filter.mp hφ).2 with ⟨⟨hc, nz1, nz2, nz3, heq12⟩, hz⟩
      set ψ : E → ZMod 5 := fun e => φ e + (2 * outFromVertex H w φ e₂) * δ e
      have hsum3 := sum_outFromVertex_degreeThree_eq_zero hne12 hne13 hne23 hinc
        hloop1 hloop2 hloop3 hc
      have ha_nz : outFromVertex H w φ e₁ ≠ 0 := by dsimp [outFromVertex]; split_ifs <;> simp [nz1]
      have hb_nz : outFromVertex H w φ e₂ ≠ 0 := by dsimp [outFromVertex]; split_ifs <;> simp [nz2]
      have hc_nz : outFromVertex H w φ e₃ ≠ 0 := by dsimp [outFromVertex]; split_ifs <;> simp [nz3]
      have hsh := zmod5_orbit_shift_12_to_23 _ _ _ ha_nz hb_nz hc_nz hsum3 heq12
      have ho1 : outFromVertex H w ψ e₁ = outFromVertex H w φ e₁ + 2 * outFromVertex H w φ e₂ := by
        rw [hout_lin, hout_δ1]; ring
      have ho2 : outFromVertex H w ψ e₂ = outFromVertex H w φ e₂ := by
        rw [hout_lin, hout_δ2]; ring
      have ho3 : outFromVertex H w ψ e₃ = outFromVertex H w φ e₃ - 2 * outFromVertex H w φ e₂ := by
        rw [hout_lin, hout_δ3]; ring
      have hnz_of_out : ∀ {e : E}, outFromVertex H w ψ e ≠ 0 → ψ e ≠ 0 := by
        intro e ho h0; apply ho; simp [outFromVertex, h0]
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨hcirc_add hc _, hnz_of_out (ho1 ▸ hsh.1), hnz_of_out (ho2 ▸ hsh.2.1),
          hnz_of_out (ho3 ▸ hsh.2.2.1), by rw [ho2, ho3]; exact hsh.2.2.2⟩,
        fun e he => by simp [ψ, hz e he, hδ_zero e he]⟩
    · intro φ₁ hφ₁ φ₂ hφ₂ heq
      have ho2_1 : outFromVertex H w (fun e => φ₁ e + (2 * outFromVertex H w φ₁ e₂) * δ e) e₂ =
          outFromVertex H w φ₁ e₂ := by rw [hout_lin, hout_δ2]; ring
      have ho2_2 : outFromVertex H w (fun e => φ₂ e + (2 * outFromVertex H w φ₂ e₂) * δ e) e₂ =
          outFromVertex H w φ₂ e₂ := by rw [hout_lin, hout_δ2]; ring
      have hb_eq : outFromVertex H w φ₁ e₂ = outFromVertex H w φ₂ e₂ := by
        rw [← ho2_1, ← ho2_2, heq]
      ext e
      have hpt := congrFun heq e
      rw [hb_eq] at hpt
      exact add_right_cancel hpt
    · intro ψ hψ
      rcases (Finset.mem_filter.mp hψ).2 with ⟨⟨hc, nz1, nz2, nz3, heq23⟩, hz⟩
      let φ : E → ZMod 5 := fun e => ψ e - (2 * outFromVertex H w ψ e₂) * δ e
      have hφ_eq : φ = fun e => ψ e + (-2 * outFromVertex H w ψ e₂) * δ e := by
        ext e; dsimp [φ]; ring
      have hsum3 := sum_outFromVertex_degreeThree_eq_zero hne12 hne13 hne23 hinc
        hloop1 hloop2 hloop3 hc
      have ha_nz : outFromVertex H w ψ e₁ ≠ 0 := by dsimp [outFromVertex]; split_ifs <;> simp [nz1]
      have hb_nz : outFromVertex H w ψ e₂ ≠ 0 := by dsimp [outFromVertex]; split_ifs <;> simp [nz2]
      have hc_nz : outFromVertex H w ψ e₃ ≠ 0 := by dsimp [outFromVertex]; split_ifs <;> simp [nz3]
      have hsh := zmod5_orbit_shift_23_to_12 _ _ _ ha_nz hb_nz hc_nz hsum3 heq23
      have ho1 : outFromVertex H w φ e₁ = outFromVertex H w ψ e₁ - 2 * outFromVertex H w ψ e₂ := by
        rw [hφ_eq, hout_lin, hout_δ1]; ring
      have ho2 : outFromVertex H w φ e₂ = outFromVertex H w ψ e₂ := by
        rw [hφ_eq, hout_lin, hout_δ2]; ring
      have ho3 : outFromVertex H w φ e₃ = outFromVertex H w ψ e₃ + 2 * outFromVertex H w ψ e₂ := by
        rw [hφ_eq, hout_lin, hout_δ3]; ring
      have hnz_of_out : ∀ {e : E}, outFromVertex H w φ e ≠ 0 → φ e ≠ 0 := by
        intro e ho h0; apply ho; simp [outFromVertex, h0]
      refine ⟨φ, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨hφ_eq ▸ hcirc_add hc _, hnz_of_out (ho1 ▸ hsh.1), hnz_of_out (ho2 ▸ hsh.2.1),
          hnz_of_out (ho3 ▸ hsh.2.2.1), by rw [ho1, ho2]; exact hsh.2.2.2⟩,
        fun e he => by simp [φ, hz e he, hδ_zero e he]⟩, ?_⟩
      ext e
      dsimp [φ]; rw [ho2]; ring
  -- Conclude `(orbitFlows H w e₁ e₂).card = (orbitFlows H w e₂ e₃).card` via inclusion-exclusion!
  have hIE12 := card_nowhereZero_on_eq_alternating_sum S₀ P₁₂
  have hIE23 := card_nowhereZero_on_eq_alternating_sum S₀ P₂₃
  have hint_eq : ((orbitFlows H w e₁ e₂).card : ℤ) = ((orbitFlows H w e₂ e₃).card : ℤ) := by
    rw [horb12, horb23, hIE12, hIE23]
    refine Finset.sum_congr rfl fun T hT => ?_
    rw [hM_eq T hT]
  exact_mod_cast hint_eq

/-- **Prescribed Boundary-Pairing Existence at Any Degree-`3` Vertex (`ZMod 5`)**:
if `H` admits a nowhere-zero `(ZMod 5)`-flow and `incidentEdges H w = {e₁, e₂, e₃}` consists of
three distinct non-loop edges, then `H` admits a nowhere-zero `(ZMod 5)`-flow `φ` satisfying
`outFromVertex H w φ e₁ = outFromVertex H w φ e₂` (and `outFromVertex H w φ e₃ = 3 * outFromVertex H w φ e₁`). -/
theorem exists_zmod5_flow_degreeThree_prescribed_pair
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {H : OrientedGraph V E} (hflow : HasNowhereZeroGroupFlow H (ZMod 5))
    (w : V) {e₁ e₂ e₃ : E}
    (hne12 : e₁ ≠ e₂) (hne13 : e₁ ≠ e₃) (hne23 : e₂ ≠ e₃)
    (hinc : incidentEdges H w = {e₁, e₂, e₃})
    (hloop1 : H.src e₁ ≠ H.dst e₁) (hloop2 : H.src e₂ ≠ H.dst e₂) (hloop3 : H.src e₃ ≠ H.dst e₃) :
    ∃ φ : E → ZMod 5,
      IsCirculation H φ ∧ (∀ e : E, φ e ≠ 0) ∧
      outFromVertex H w φ e₁ = outFromVertex H w φ e₂ ∧
      outFromVertex H w φ e₃ = 3 * outFromVertex H w φ e₁ := by
  have heq_23 : (orbitFlows H w e₁ e₂).card = (orbitFlows H w e₂ e₃).card :=
    card_orbitFlows_eq H w hne12 hne13 hne23 hinc hloop1 hloop2 hloop3
  have hinc_13 : incidentEdges H w = {e₂, e₁, e₃} := by
    rw [hinc]; ext e; simp [or_left_comm]
  have heq_13 : (orbitFlows H w e₁ e₂).card = (orbitFlows H w e₁ e₃).card := by
    have hsymm : orbitFlows H w e₂ e₁ = orbitFlows H w e₁ e₂ := by
      ext φ; simp [orbitFlows, eq_comm]
    rw [← hsymm]
    exact card_orbitFlows_eq H w hne12.symm hne23 hne13 hinc_13 hloop2 hloop1 hloop3
  rcases hflow with ⟨φ₀, hφ₀_circ, hφ₀_nz⟩
  have hsum₀ := sum_outFromVertex_degreeThree_eq_zero hne12 hne13 hne23 hinc
    hloop1 hloop2 hloop3 hφ₀_circ
  have ha₀ : outFromVertex H w φ₀ e₁ ≠ 0 := by dsimp [outFromVertex]; split_ifs <;> simp [hφ₀_nz]
  have hb₀ : outFromVertex H w φ₀ e₂ ≠ 0 := by dsimp [outFromVertex]; split_ifs <;> simp [hφ₀_nz]
  have hc₀ : outFromVertex H w φ₀ e₃ ≠ 0 := by dsimp [outFromVertex]; split_ifs <;> simp [hφ₀_nz]
  have hpos : 0 < (orbitFlows H w e₁ e₂).card := by
    rcases zmod5_zero_sum_triple_pair _ _ _ ha₀ hb₀ hc₀ hsum₀ with h12 | h23 | h13
    · exact Finset.card_pos.mpr ⟨φ₀, by simp [orbitFlows, hφ₀_circ, hφ₀_nz, h12]⟩
    · rw [heq_23]
      exact Finset.card_pos.mpr ⟨φ₀, by simp [orbitFlows, hφ₀_circ, hφ₀_nz, h23]⟩
    · rw [heq_13]
      exact Finset.card_pos.mpr ⟨φ₀, by simp [orbitFlows, hφ₀_circ, hφ₀_nz, h13]⟩
  rcases Finset.card_pos.mp hpos with ⟨φ, hφ_mem⟩
  have hφ_prop : IsCirculation H φ ∧ (∀ e : E, φ e ≠ 0) ∧
      outFromVertex H w φ e₁ = outFromVertex H w φ e₂ := by
    simpa [orbitFlows] using hφ_mem
  rcases hφ_prop with ⟨hc, hnz, h12⟩
  have hsum := sum_outFromVertex_degreeThree_eq_zero hne12 hne13 hne23 hinc hloop1 hloop2 hloop3 hc
  exact ⟨φ, hc, hnz, h12, zmod5_zero_sum_eq_three_mul _ _ _ hsum h12⟩

end TruthMines.TutteFiveFlowConjecture
