import TruthMines.TutteFiveFlowConjecture.CycSixSnarkConn
import TruthMines.TutteFiveFlowConjecture.SnarkOddness
import TruthMines.TutteFiveFlowConjecture.UnconditionalHubClawFiveFlow

/-!
# Unbounded Oddness, Exact `r_f = 3`, Exact `ω' = 4`, and Unconditional `5`-Flows on `cycSixFlowSnark`

Establishes that the cyclically `6`-edge-connected `K_{1,3}` hub-claw cubic family
`cycSixFlowSnark (2 * m)` has unbounded oddness `m ≤ oddness (cycSixFlowSnark (2 * m))`, exact flow
resistance `flowResistance (cycSixFlowSnark (2 * m)) = 3` (`m ≥ 5`), exact minimal `K_{1,3}`
hub-claw integer `4`-flow zero set `zeroEdges f = incidentEdges (cycSixFlowSnark (2 * m)) (.base .hub)`,
and nowhere-zero integer `5`-flows via
`hasNowhereZeroIntFlow_five_of_cyclicallySixConnected_hubClaw_intFourFlow`.

In particular, for every `m ≥ 6` (and arbitrarily large target bounds `B : ℕ`),
`cycSixFlowSnark (2 * m)` is cyclically `6`-edge-connected, has `r_f(G) = 3` with a minimal
hub-claw `4`-flow, and satisfies `ω(G) ≥ m ≥ 6 > 4`, strictly exceeding the `ω(G) ≤ 4` scope of
G. Mazzuoccolo and E. Steffen (*J. Graph Theory* **85**(2) (2017), 363–371, Theorem 1.2).
-/

set_option autoImplicit false

namespace TruthMines.TutteFiveFlowConjecture

open scoped BigOperators
open TruthMines.TutteFiveFlowUnitVectors

attribute [local irreducible]
  instFintypeSnarkV instFintypeSnarkE
  instFintypeCycEdge instFintypeRemEdge
  instFintypeCycSnarkV instFintypeCycSnarkE

/-! ### Part 1: Proper `2`-Coloring on `2`-Factor Subgraphs Free of Internal Odd Components -/

private lemma sum_deg_eq_sum_endpoint_filter {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) (S : Finset V) (E' : Finset E) :
    (∑ x ∈ S, (incidentEdges G x ∩ E').card) =
    ∑ e ∈ E', (S.filter (fun x => G.dst e = x ∨ G.src e = x)).card := by
  have h1 : ∀ x ∈ S,
      (incidentEdges G x ∩ E').card =
      ∑ e ∈ E', (if G.dst e = x ∨ G.src e = x then 1 else 0) := by
    intro x _
    rw [← Finset.card_filter]
    congr 1
    apply Finset.ext
    intro e
    simp [incidentEdges, and_comm]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.card_filter]

private lemma exists_properBoolColoring_aux {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hloop : ∀ e : E, G.src e ≠ G.dst e)
    {F : Finset E} (hF : IsTwoFactor G F)
    {W : Finset V}
    (hno_odd : ∀ w ∈ W, compOf G F w ⊆ W → ¬ Odd (compOf G F w).card) :
    ∀ (n : ℕ) (F₀ : Finset E),
      F₀.card = n →
      F₀ ⊆ F →
      (∀ e ∈ F₀, G.src e ∈ W ∧ G.dst e ∈ W) →
      ∃ col : V → Bool, ∀ e ∈ F₀, col (G.src e) ≠ col (G.dst e) := by
  intro n
  induction n with
  | zero =>
    intro F₀ hcard _ _
    rw [Finset.card_eq_zero.mp hcard]
    exact ⟨fun _ => false, fun _ h => False.elim (Finset.notMem_empty _ h)⟩
  | succ m ih =>
    intro F₀ hcard hsubF hW
    by_cases hex1 : ∃ u : V, (incidentEdges G u ∩ F₀).card = 1
    · rcases hex1 with ⟨u, hu1⟩
      rcases Finset.card_eq_one.mp hu1 with ⟨e₀, he₀_eq⟩
      have he₀_mem : e₀ ∈ incidentEdges G u ∩ F₀ := by rw [he₀_eq]; simp
      rcases Finset.mem_inter.mp he₀_mem with ⟨he₀_inc, he₀_F₀⟩
      let F₀' := F₀.erase e₀
      have hcard' : F₀'.card = m := by
        rw [Finset.card_erase_of_mem he₀_F₀, hcard]; rfl
      have hsubF' : F₀' ⊆ F := (Finset.erase_subset e₀ F₀).trans hsubF
      have hW' : ∀ e ∈ F₀', G.src e ∈ W ∧ G.dst e ∈ W :=
        fun e he => hW e (Finset.mem_of_mem_erase he)
      rcases ih F₀' hcard' hsubF' hW' with ⟨col', hcol'⟩
      let v' : V := if G.src e₀ = u then G.dst e₀ else G.src e₀
      have hne_ep : G.src e₀ ≠ G.dst e₀ := hloop e₀
      refine ⟨fun x => if x = u then !(col' v') else col' x, fun e heF₀ => ?_⟩
      by_cases hee : e = e₀
      · subst hee
        rcases (by simpa [incidentEdges] using he₀_inc : G.dst e = u ∨ G.src e = u) with hd | hs
        · have hs_ne : G.src e ≠ u := fun h => hne_ep (h.trans hd.symm)
          simp only [hs_ne, hd, ↓reduceIte]
          have hsv : v' = G.src e := by simp [v', hs_ne]
          rw [hsv]
          cases col' (G.src e) <;> simp
        · have hd_ne : G.dst e ≠ u := fun h => hne_ep (hs.trans h.symm)
          simp only [hs, hd_ne, ↓reduceIte]
          have hdv : v' = G.dst e := by simp [v', hs]
          rw [hdv]
          cases col' (G.dst e) <;> simp
      · have he_src_ne : G.src e ≠ u := by
          intro hs
          have hmem : e ∈ incidentEdges G u ∩ F₀ :=
            Finset.mem_inter.mpr ⟨by simp [incidentEdges, hs], heF₀⟩
          rw [he₀_eq, Finset.mem_singleton] at hmem
          exact hee hmem
        have he_dst_ne : G.dst e ≠ u := by
          intro hd
          have hmem : e ∈ incidentEdges G u ∩ F₀ :=
            Finset.mem_inter.mpr ⟨by simp [incidentEdges, hd], heF₀⟩
          rw [he₀_eq, Finset.mem_singleton] at hmem
          exact hee hmem
        simp only [he_src_ne, he_dst_ne, ↓reduceIte]
        exact hcol' e (Finset.mem_erase.mpr ⟨hee, heF₀⟩)
    · have hall_ne1 : ∀ u : V, (incidentEdges G u ∩ F₀).card ≠ 1 :=
        fun u hu => hex1 ⟨u, hu⟩
      have hpos : 0 < F₀.card := by omega
      rcases Finset.card_pos.mp hpos with ⟨e₀, he₀_F₀⟩
      let u₀ := G.src e₀
      let v₀ := G.dst e₀
      let C₀ := compOf G F₀ u₀
      have hex_inc_C₀ : ∀ x ∈ C₀, ∃ e ∈ F₀, e ∈ incidentEdges G x := by
        intro x hx
        rw [mem_compOf_iff] at hx
        cases hx with
        | refl =>
          exact ⟨e₀, he₀_F₀, by simp [incidentEdges, u₀]⟩
        | tail _ hadj =>
          rcases hadj with ⟨e, he, ⟨_, rfl⟩ | ⟨rfl, _⟩⟩
          · exact ⟨e, he, by simp [incidentEdges]⟩
          · exact ⟨e, he, by simp [incidentEdges]⟩
      have hdeg2_C₀ : ∀ x ∈ C₀, (incidentEdges G x ∩ F₀).card = 2 := by
        intro x hx
        rcases hex_inc_C₀ x hx with ⟨e, heF, heInc⟩
        have hpos_x : 0 < (incidentEdges G x ∩ F₀).card :=
          Finset.card_pos.mpr ⟨e, Finset.mem_inter.mpr ⟨heInc, heF⟩⟩
        have hle2 : (incidentEdges G x ∩ F₀).card ≤ 2 := by
          rw [← hF x]
          exact Finset.card_le_card (Finset.inter_subset_inter_left hsubF)
        have hne1 := hall_ne1 x
        omega
      have heq_inc_C₀ : ∀ x ∈ C₀, incidentEdges G x ∩ F₀ = incidentEdges G x ∩ F := by
        intro x hx
        apply Finset.eq_of_subset_of_card_le (Finset.inter_subset_inter_left hsubF)
        rw [hF x, hdeg2_C₀ x hx]
      have hC₀_sub_W : C₀ ⊆ W := by
        intro x hx
        rcases hex_inc_C₀ x hx with ⟨e, heF, heInc⟩
        rcases (by simpa [incidentEdges] using heInc : G.dst e = x ∨ G.src e = x) with rfl | rfl
        · exact (hW e heF).2
        · exact (hW e heF).1
      have hcomp_eq : compOf G F u₀ = C₀ := by
        apply Finset.Subset.antisymm
        · intro x hx
          rw [mem_compOf_iff] at hx
          have hu₀_C₀ : u₀ ∈ C₀ := mem_compOf_self G F₀ u₀
          induction hx with
          | refl => exact hu₀_C₀
          | @tail a d _ hadj ih_p =>
            rcases hadj with ⟨e, heF, ⟨hsa, hdd⟩ | ⟨hsa, hdd⟩⟩
            · have heInc : e ∈ incidentEdges G a ∩ F :=
                Finset.mem_inter.mpr ⟨by simp [incidentEdges, hsa], heF⟩
              rw [← heq_inc_C₀ a ih_p] at heInc
              have hadj₀ : AdjIn G F₀ a d :=
                ⟨e, (Finset.mem_inter.mp heInc).2, Or.inl ⟨hsa, hdd⟩⟩
              exact (mem_compOf_iff G F₀ u₀ d).mpr
                (((mem_compOf_iff G F₀ u₀ a).mp ih_p).tail hadj₀)
            · have heInc : e ∈ incidentEdges G a ∩ F :=
                Finset.mem_inter.mpr ⟨by simp [incidentEdges, hdd], heF⟩
              rw [← heq_inc_C₀ a ih_p] at heInc
              have hadj₀ : AdjIn G F₀ a d :=
                ⟨e, (Finset.mem_inter.mp heInc).2, Or.inr ⟨hsa, hdd⟩⟩
              exact (mem_compOf_iff G F₀ u₀ d).mpr
                (((mem_compOf_iff G F₀ u₀ a).mp ih_p).tail hadj₀)
        · intro x hx
          rw [mem_compOf_iff] at hx ⊢
          induction hx with
          | refl => exact .refl
          | tail _ hadj ih_p =>
            rcases hadj with ⟨e, he, h⟩
            exact ih_p.tail ⟨e, hsubF he, h⟩
      have hnot_odd : ¬ Odd C₀.card := by
        rw [← hcomp_eq]
        exact hno_odd u₀ (hW e₀ he₀_F₀).1 (by rw [hcomp_eq]; exact hC₀_sub_W)
      let F₀' := F₀.erase e₀
      have hcard' : F₀'.card = m := by
        rw [Finset.card_erase_of_mem he₀_F₀, hcard]; rfl
      rcases ih F₀' hcard' ((Finset.erase_subset e₀ F₀).trans hsubF)
          (fun e he => hW e (Finset.mem_of_mem_erase he)) with ⟨col', hcol'⟩
      by_cases hdiff : col' u₀ ≠ col' v₀
      · refine ⟨col', fun e heF₀ => ?_⟩
        by_cases hee : e = e₀
        · subst hee; exact hdiff
        · exact hcol' e (Finset.mem_erase.mpr ⟨hee, heF₀⟩)
      · exfalso
        have hsame : col' v₀ = col' u₀ := (Classical.not_not.mp hdiff).symm
        let c₀ := col' u₀
        let C_same := C₀.filter (fun x => col' x = c₀)
        let C_opp := C₀.filter (fun x => col' x = !c₀)
        have hpart : C_same.card + C_opp.card = C₀.card := by
          have hun : C_same ∪ C_opp = C₀ := by
            apply Finset.ext; intro x
            simp only [C_same, C_opp, Finset.mem_union, Finset.mem_filter]
            cases col' x <;> cases c₀ <;> simp
          have hdisj : Disjoint C_same C_opp := by
            rw [Finset.disjoint_left]; intro x h1 h2
            simp only [C_same, C_opp, Finset.mem_filter] at h1 h2
            rw [h1.2] at h2; cases c₀ <;> simp at h2
          rw [← Finset.card_union_of_disjoint hdisj, hun]
        have he_closed : ∀ e ∈ F₀', G.src e ∈ C₀ ↔ G.dst e ∈ C₀ := by
          intro e he'
          have he₀_mem' : e ∈ F₀ := Finset.mem_of_mem_erase he'
          have hadj : AdjIn G F₀ (G.src e) (G.dst e) := ⟨e, he₀_mem', Or.inl ⟨rfl, rfl⟩⟩
          simp only [C₀, mem_compOf_iff]
          exact ⟨fun h => h.tail hadj, fun h => h.tail (adjIn_symm G F₀ hadj)⟩
        have hsum_eq :
            (∑ x ∈ C_same, (incidentEdges G x ∩ F₀').card) =
            (∑ x ∈ C_opp, (incidentEdges G x ∩ F₀').card) := by
          rw [sum_deg_eq_sum_endpoint_filter G C_same F₀',
              sum_deg_eq_sum_endpoint_filter G C_opp F₀']
          refine Finset.sum_congr rfl fun e he' => ?_
          by_cases hsC : G.src e ∈ C₀
          · have hdC : G.dst e ∈ C₀ := (he_closed e he').mp hsC
            have hneq_c : col' (G.src e) ≠ col' (G.dst e) := hcol' e he'
            have hdich :
                (col' (G.src e) = c₀ ∧ col' (G.dst e) = !c₀) ∨
                (col' (G.src e) = !c₀ ∧ col' (G.dst e) = c₀) := by
              cases h1 : col' (G.src e) <;> cases h2 : col' (G.dst e) <;> cases c₀ <;>
                simp_all
            rcases hdich with ⟨hsc, hdc⟩ | ⟨hsc, hdc⟩
            · have hf1 : C_same.filter (fun x => G.dst e = x ∨ G.src e = x) = {G.src e} := by
                apply Finset.ext; intro x
                simp only [C_same, Finset.mem_filter, Finset.mem_singleton]
                constructor
                · rintro ⟨⟨_, hcx⟩, rfl | rfl⟩
                  · rw [hdc] at hcx; cases c₀ <;> simp at hcx
                  · rfl
                · rintro rfl; exact ⟨⟨hsC, hsc⟩, Or.inr rfl⟩
              have hf2 : C_opp.filter (fun x => G.dst e = x ∨ G.src e = x) = {G.dst e} := by
                apply Finset.ext; intro x
                simp only [C_opp, Finset.mem_filter, Finset.mem_singleton]
                constructor
                · rintro ⟨⟨_, hcx⟩, rfl | rfl⟩
                  · rfl
                  · rw [hsc] at hcx; cases c₀ <;> simp at hcx
                · rintro rfl; exact ⟨⟨hdC, hdc⟩, Or.inl rfl⟩
              rw [hf1, hf2, Finset.card_singleton, Finset.card_singleton]
            · have hf1 : C_same.filter (fun x => G.dst e = x ∨ G.src e = x) = {G.dst e} := by
                apply Finset.ext; intro x
                simp only [C_same, Finset.mem_filter, Finset.mem_singleton]
                constructor
                · rintro ⟨⟨_, hcx⟩, rfl | rfl⟩
                  · rfl
                  · rw [hsc] at hcx; cases c₀ <;> simp at hcx
                · rintro rfl; exact ⟨⟨hdC, hdc⟩, Or.inl rfl⟩
              have hf2 : C_opp.filter (fun x => G.dst e = x ∨ G.src e = x) = {G.src e} := by
                apply Finset.ext; intro x
                simp only [C_opp, Finset.mem_filter, Finset.mem_singleton]
                constructor
                · rintro ⟨⟨_, hcx⟩, rfl | rfl⟩
                  · rw [hdc] at hcx; cases c₀ <;> simp at hcx
                  · rfl
                · rintro rfl; exact ⟨⟨hsC, hsc⟩, Or.inr rfl⟩
              rw [hf1, hf2, Finset.card_singleton, Finset.card_singleton]
          · have hdC : G.dst e ∉ C₀ := fun h => hsC ((he_closed e he').mpr h)
            have hf1 : C_same.filter (fun x => G.dst e = x ∨ G.src e = x) = ∅ := by
              rw [Finset.filter_eq_empty_iff]; intro x hx hds
              have hxC : x ∈ C₀ := (Finset.mem_filter.mp hx).1
              rcases hds with rfl | rfl
              · exact hdC hxC
              · exact hsC hxC
            have hf2 : C_opp.filter (fun x => G.dst e = x ∨ G.src e = x) = ∅ := by
              rw [Finset.filter_eq_empty_iff]; intro x hx hds
              have hxC : x ∈ C₀ := (Finset.mem_filter.mp hx).1
              rcases hds with rfl | rfl
              · exact hdC hxC
              · exact hsC hxC
            rw [hf1, hf2]
        have hdeg_F₀' : ∀ x ∈ C₀,
            (incidentEdges G x ∩ F₀').card = if (x = u₀ ∨ x = v₀) then 1 else 2 := by
          intro x hx
          have her : incidentEdges G x ∩ F₀' = (incidentEdges G x ∩ F₀).erase e₀ := by
            apply Finset.ext; intro e; simp [F₀', and_left_comm]
          rw [her]
          by_cases hxu : x = u₀ ∨ x = v₀
          · simp only [hxu, ↓reduceIte]
            have hmem₀ : e₀ ∈ incidentEdges G x ∩ F₀ := by
              refine Finset.mem_inter.mpr ⟨?_, he₀_F₀⟩
              rcases hxu with rfl | rfl <;> simp [incidentEdges, u₀, v₀]
            rw [Finset.card_erase_of_mem hmem₀, hdeg2_C₀ x hx]
          · simp only [hxu, ↓reduceIte]
            have hnot₀ : e₀ ∉ incidentEdges G x ∩ F₀ := by
              intro hm
              have hinc := (Finset.mem_inter.mp hm).1
              rcases (by simpa [incidentEdges] using hinc : v₀ = x ∨ u₀ = x) with h1 | h2
              · exact hxu (Or.inr h1.symm)
              · exact hxu (Or.inl h2.symm)
            rw [Finset.erase_eq_of_notMem hnot₀, hdeg2_C₀ x hx]
        have hopp_sum : (∑ x ∈ C_opp, (incidentEdges G x ∩ F₀').card) = 2 * C_opp.card := by
          have h2 : ∀ x ∈ C_opp, (incidentEdges G x ∩ F₀').card = 2 := by
            intro x hx
            rcases Finset.mem_filter.mp hx with ⟨hxC, hcx⟩
            rw [hdeg_F₀' x hxC]
            have hne : ¬ (x = u₀ ∨ x = v₀) := by
              rintro (rfl | rfl)
              · change col' u₀ = !c₀ at hcx; change col' u₀ = !(col' u₀) at hcx
                cases col' u₀ <;> simp at hcx
              · rw [hsame] at hcx; change col' u₀ = !(col' u₀) at hcx
                cases col' u₀ <;> simp at hcx
            simp [hne]
          rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
        have hu₀_C₀ : u₀ ∈ C₀ := mem_compOf_self G F₀ u₀
        have hv₀_C₀ : v₀ ∈ C₀ :=
          (mem_compOf_iff G F₀ u₀ v₀).mpr
            (Relation.ReflTransGen.single ⟨e₀, he₀_F₀, Or.inl ⟨rfl, rfl⟩⟩)
        have hpair_same : C_same.filter (fun x => x = u₀ ∨ x = v₀) = {u₀, v₀} := by
          apply Finset.ext; intro x
          simp only [C_same, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · exact fun h => h.2
          · rintro (rfl | rfl)
            · exact ⟨⟨hu₀_C₀, rfl⟩, Or.inl rfl⟩
            · exact ⟨⟨hv₀_C₀, hsame⟩, Or.inr rfl⟩
        have hsame_sum :
            (∑ x ∈ C_same, (incidentEdges G x ∩ F₀').card) + 2 = 2 * C_same.card := by
          have hpair_card : (∑ x ∈ C_same, if x = u₀ ∨ x = v₀ then 1 else 0) = 2 := by
            rw [← Finset.card_filter, hpair_same, Finset.card_pair (hloop e₀)]
          have htwo : ∀ x ∈ C_same,
              (incidentEdges G x ∩ F₀').card + (if x = u₀ ∨ x = v₀ then 1 else 0) = 2 := by
            intro x hx
            rw [hdeg_F₀' x (Finset.mem_filter.mp hx).1]
            by_cases h : x = u₀ ∨ x = v₀ <;> simp [h]
          calc (∑ x ∈ C_same, (incidentEdges G x ∩ F₀').card) + 2
              = (∑ x ∈ C_same, (incidentEdges G x ∩ F₀').card) +
                (∑ x ∈ C_same, if x = u₀ ∨ x = v₀ then 1 else 0) := by rw [hpair_card]
            _ = ∑ x ∈ C_same,
                ((incidentEdges G x ∩ F₀').card + (if x = u₀ ∨ x = v₀ then 1 else 0)) := by
                  rw [← Finset.sum_add_distrib]
            _ = ∑ _x ∈ C_same, 2 := Finset.sum_congr rfl htwo
            _ = 2 * C_same.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        exact hnot_odd ⟨C_opp.card, by omega⟩

private lemma exists_properBoolColoring_on_subset {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hloop : ∀ e : E, G.src e ≠ G.dst e)
    {F : Finset E} (hF : IsTwoFactor G F)
    {W : Finset V}
    (hno_odd : ∀ w ∈ W, compOf G F w ⊆ W → ¬ Odd (compOf G F w).card) :
    ∃ col : V → Bool,
      ∀ e ∈ F, G.src e ∈ W → G.dst e ∈ W → col (G.src e) ≠ col (G.dst e) := by
  let F₀ := F.filter (fun e => G.src e ∈ W ∧ G.dst e ∈ W)
  rcases exists_properBoolColoring_aux hloop hF hno_odd F₀.card F₀ rfl
      (Finset.filter_subset _ F) (fun e he => (Finset.mem_filter.mp he).2) with ⟨col, hcol⟩
  exact ⟨col, fun e he hs hd => hcol e (Finset.mem_filter.mpr ⟨he, hs, hd⟩)⟩

/-! ### Part 2: `ZMod 2` Cut-Parity Propagation Across `cycSixFlowSnark b` -/

private lemma cutEdges_inter_card_zmod2_zero_of_isTwoFactor_gen
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hloop : ∀ e : E, G.src e ≠ G.dst e)
    {F : Finset E} (hF : IsTwoFactor G F) (R : Finset V) :
    (((cutEdges G R ∩ F).card : ℕ) : ZMod 2) = 0 := by
  have hsum_zero : ∑ w ∈ R, (((incidentEdges G w ∩ F).card : ℕ) : ZMod 2) = 0 := by
    refine Finset.sum_eq_zero fun w _ => ?_
    rw [hF w]; decide
  have hrew :
      ∀ w ∈ R,
        (((incidentEdges G w ∩ F).card : ℕ) : ZMod 2) =
        ∑ e ∈ F, (if G.dst e = w ∨ G.src e = w then (1 : ZMod 2) else 0) := by
    intro w _
    have hc :
        (incidentEdges G w ∩ F).card =
        (F.filter (fun e => G.dst e = w ∨ G.src e = w)).card := by
      congr 1; apply Finset.ext; intro e; simp [incidentEdges, and_comm]
    rw [hc, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases h : G.dst e = w ∨ G.src e = w <;> simp [h]
  rw [Finset.sum_congr rfl hrew, Finset.sum_comm] at hsum_zero
  have hedge :
      ∀ e ∈ F,
        (∑ w ∈ R, (if G.dst e = w ∨ G.src e = w then (1 : ZMod 2) else 0)) =
        (if e ∈ cutEdges G R then (1 : ZMod 2) else 0) := by
    intro e _
    have hne_ep : G.src e ≠ G.dst e := hloop e
    rw [← Finset.sum_filter]
    by_cases hs : G.src e ∈ R <;> by_cases hd : G.dst e ∈ R
    · have hf : R.filter (fun w => G.dst e = w ∨ G.src e = w) = {G.src e, G.dst e} := by
        apply Finset.ext; intro w
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨_, rfl | rfl⟩; exact Or.inr rfl; exact Or.inl rfl
        · rintro (rfl | rfl); exact ⟨hs, Or.inr rfl⟩; exact ⟨hd, Or.inl rfl⟩
      have hnc : e ∉ cutEdges G R := by simp [mem_cutEdges_iff, CrossesCut, hs, hd]
      rw [hf, Finset.sum_pair hne_ep]; simp only [hnc, ↓reduceIte]; decide
    · have hf : R.filter (fun w => G.dst e = w ∨ G.src e = w) = {G.src e} := by
        apply Finset.ext; intro w
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hw, rfl | rfl⟩; exact False.elim (hd hw); rfl
        · rintro rfl; exact ⟨hs, Or.inr rfl⟩
      have hc : e ∈ cutEdges G R := by simp [mem_cutEdges_iff, CrossesCut, hs, hd]
      rw [hf, Finset.sum_singleton]; simp [hc]
    · have hf : R.filter (fun w => G.dst e = w ∨ G.src e = w) = {G.dst e} := by
        apply Finset.ext; intro w
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hw, rfl | rfl⟩; rfl; exact False.elim (hs hw)
        · rintro rfl; exact ⟨hd, Or.inl rfl⟩
      have hc : e ∈ cutEdges G R := by simp [mem_cutEdges_iff, CrossesCut, hs, hd]
      rw [hf, Finset.sum_singleton]; simp [hc]
    · have hf : R.filter (fun w => G.dst e = w ∨ G.src e = w) = ∅ := by
        apply Finset.ext; intro w
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨hw, rfl | rfl⟩; exact hd hw; exact hs hw
      have hnc : e ∉ cutEdges G R := by simp [mem_cutEdges_iff, CrossesCut, hs, hd]
      rw [hf, Finset.sum_empty]; simp [hnc]
  rw [Finset.sum_congr rfl hedge, ← Finset.sum_filter] at hsum_zero
  have hfilt_eq : F.filter (fun e => e ∈ cutEdges G R) = cutEdges G R ∩ F := by
    apply Finset.ext; intro e; simp [and_comm]
  rw [hfilt_eq, Finset.sum_const, nsmul_eq_mul, mul_one] at hsum_zero
  exact hsum_zero

private lemma mem_cutEdges_filter_bool_iff {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (G : OrientedGraph V E) (p : V → Bool) (e : E) :
    e ∈ cutEdges G (Finset.univ.filter (fun w => p w = true)) ↔ p (G.src e) ≠ p (G.dst e) := by
  rw [mem_cutEdges_iff, CrossesCut]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  cases p (G.src e) <;> cases p (G.dst e) <;> decide

/-- Circuit step `k : CycEdge b` crossing junction `(c, j)` in `cycSixFlowSnark b`. -/
def juncStep (b : ℕ) (c : Fin 3) (j : Fin (b + 1)) : CycEdge b :=
  if h : (j : ℕ) = 0 then .cStep c 6
  else .bStep c ⟨(j : ℕ) - 1, by omega⟩ 5

/-- The `4` directed edges crossing junction `(c, j)` from left to right. -/
def juncWire (b : ℕ) (c : Fin 3) (j : Fin (b + 1)) : Fin 4 → CycSnarkE b
  | 0 => .mainR (juncStep b c j)
  | 1 => .pass (juncStep b c j) 0
  | 2 => .pass (juncStep b c j) 1
  | 3 => .rem (.wire1 c j)

/-- Set of `4` junction wires at `(c, j)`. -/
def juncWireSet (b : ℕ) (c : Fin 3) (j : Fin (b + 1)) : Finset (CycSnarkE b) :=
  {juncWire b c j 0, juncWire b c j 1, juncWire b c j 2, juncWire b c j 3}

/-- Number of active `2`-factor edges among the `4` wires at junction `(c, j)`. -/
def cycWireCount {b : ℕ} (F : Finset (CycSnarkE b)) (c : Fin 3) (j : Fin (b + 1)) : ℕ :=
  (if juncWire b c j 0 ∈ F then 1 else 0) +
  (if juncWire b c j 1 ∈ F then 1 else 0) +
  (if juncWire b c j 2 ∈ F then 1 else 0) +
  (if juncWire b c j 3 ∈ F then 1 else 0)

private lemma juncStep_zero (b : ℕ) (c : Fin 3) :
    juncStep b c 0 = .cStep c 6 := rfl

private lemma juncStep_castSucc (b : ℕ) (c : Fin 3) (i : Fin b) :
    juncStep b c i.castSucc = cycPrev b (.bStep c i 0) := by
  by_cases hi : (i : ℕ) = 0
  · simp [juncStep, hi, cycPrev]
  · have hpos : 0 < (i : ℕ) := by omega
    simp [juncStep, hi, cycPrev, hpos]

private lemma juncStep_succ (b : ℕ) (c : Fin 3) (i : Fin b) :
    juncStep b c i.succ = .bStep c i 5 := by
  simp [juncStep]

private lemma juncStep_sub_one_last (b : ℕ) (c : Fin 3) :
    juncStep b (c - 1) (Fin.last b) = cycPrev b (.cStep c 0) := by
  by_cases hb : 0 < b
  · have hne : ¬ (b = 0) := by omega
    simp [juncStep, Fin.last, hne, cycPrev, hb]
  · have h0 : b = 0 := by omega
    subst h0
    simp [juncStep, Fin.last, cycPrev]

private def isBlockStep {b : ℕ} (c : Fin 3) (i : Fin b) : CycEdge b → Bool
  | .bStep c' i' _ => decide (c' = c ∧ i' = i)
  | _ => false

def isBlockUnitVert {b : ℕ} (c : Fin 3) (i : Fin b) : CycSnarkV b → Bool
  | .base (.block c' i' _) => decide (c' = c ∧ i' = i)
  | .gad k _ => isBlockStep c i k
  | _ => false

def blockUnitVerts (b : ℕ) (c : Fin 3) (i : Fin b) : Finset (CycSnarkV b) :=
  Finset.univ.filter (fun w => isBlockUnitVert c i w = true)

private def isCornerStep {b : ℕ} (c : Fin 3) : CycEdge b → Bool
  | .cStep c' _ => decide (c' = c)
  | _ => false

def isCornerUnitVert {b : ℕ} (c : Fin 3) : CycSnarkV b → Bool
  | .base (.corner c' _) => decide (c' = c)
  | .gad k _ => isCornerStep c k
  | _ => false

def cornerUnitVerts (b : ℕ) (c : Fin 3) : Finset (CycSnarkV b) :=
  Finset.univ.filter (fun w => isCornerUnitVert c w = true)

private lemma isBlockUnitVert_cycStart (b : ℕ) (c : Fin 3) (i : Fin b) (k : CycEdge b) :
    isBlockUnitVert c i (.base (cycStart b k)) = isBlockStep c i k := by
  cases k <;> rfl

private lemma isCornerUnitVert_cycStart (b : ℕ) (c : Fin 3) (k : CycEdge b) :
    isCornerUnitVert c (.base (cycStart b k)) = isCornerStep c k := by
  cases k <;> rfl

private lemma isBlockStep_ne_cycNext_iff (b : ℕ) (c : Fin 3) (i : Fin b) (k : CycEdge b) :
    isBlockStep c i k ≠ isBlockStep c i (cycNext b k) ↔
      k = juncStep b c i.castSucc ∨ k = juncStep b c i.succ := by
  rw [juncStep_castSucc, juncStep_succ]
  constructor
  · intro hne
    cases hk : isBlockStep c i k
    · have hnext : isBlockStep c i (cycNext b k) = true := by
        cases h2 : isBlockStep c i (cycNext b k)
        · exact False.elim (hne (hk.trans h2.symm))
        · rfl
      cases hn : cycNext b k with
      | cStep _ _ => rw [hn] at hnext; simp [isBlockStep] at hnext
      | bStep c' i' s' =>
        rw [hn] at hnext
        simp only [isBlockStep, decide_eq_true_eq] at hnext
        rcases hnext with ⟨hc', hi'⟩
        subst hc'; subst hi'
        have hk_eq : k = cycPrev b (.bStep c' i' s') := (cycNext_eq_iff b k _).mp hn
        by_cases hs0 : 0 < (s' : ℕ)
        · rw [hk_eq] at hk
          simp [cycPrev, hs0, isBlockStep] at hk
        · have hs'0 : s' = 0 := by apply Fin.ext; dsimp; omega
          subst hs'0
          exact Or.inl hk_eq
    · have hnext : isBlockStep c i (cycNext b k) = false := by
        cases h2 : isBlockStep c i (cycNext b k)
        · rfl
        · exact False.elim (hne (hk.trans h2.symm))
      cases k with
      | cStep _ _ => simp [isBlockStep] at hk
      | bStep c' i' s' =>
        simp only [isBlockStep, decide_eq_true_eq] at hk
        rcases hk with ⟨rfl, rfl⟩
        by_cases hs5 : (s' : ℕ) < 5
        · simp [cycNext, hs5, isBlockStep] at hnext
        · have hs'5 : s' = 5 := by apply Fin.ext; dsimp; omega
          subst hs'5
          exact Or.inr rfl
  · rintro (rfl | rfl)
    · rw [cycNext_cycPrev]
      by_cases hi0 : 0 < (i : ℕ)
      · have hne_i : (⟨(i : ℕ) - 1, by omega⟩ : Fin b) ≠ i := by
          intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
        simp [cycPrev, hi0, isBlockStep, hne_i]
      · simp [cycPrev, hi0, isBlockStep]
    · by_cases hi1 : (i : ℕ) + 1 < b
      · have hne_i : (⟨(i : ℕ) + 1, hi1⟩ : Fin b) ≠ i := by
          intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
        simp [cycNext, hi1, isBlockStep, hne_i]
      · simp [cycNext, hi1, isBlockStep]

private lemma isCornerStep_ne_cycNext_iff (b : ℕ) (c : Fin 3) (k : CycEdge b) :
    isCornerStep c k ≠ isCornerStep c (cycNext b k) ↔
      k = juncStep b (c - 1) (Fin.last b) ∨ k = juncStep b c 0 := by
  rw [juncStep_sub_one_last, juncStep_zero]
  have hc_sub : c - 1 ≠ c := (show ∀ x : Fin 3, x - 1 ≠ x by decide) c
  have hc_add : c + 1 ≠ c := (show ∀ x : Fin 3, x + 1 ≠ x by decide) c
  constructor
  · intro hne
    cases hk : isCornerStep c k
    · have hnext : isCornerStep c (cycNext b k) = true := by
        cases h2 : isCornerStep c (cycNext b k)
        · exact False.elim (hne (hk.trans h2.symm))
        · rfl
      cases hn : cycNext b k with
      | bStep _ _ _ => rw [hn] at hnext; simp [isCornerStep] at hnext
      | cStep c' s' =>
        rw [hn] at hnext
        simp only [isCornerStep, decide_eq_true_eq] at hnext
        subst c'
        have hk_eq : k = cycPrev b (.cStep c s') := (cycNext_eq_iff b k _).mp hn
        by_cases hs0 : 0 < (s' : ℕ)
        · rw [hk_eq] at hk
          simp [cycPrev, hs0, isCornerStep] at hk
        · have hs'0 : s' = 0 := by apply Fin.ext; dsimp; omega
          subst hs'0
          exact Or.inl hk_eq
    · have hnext : isCornerStep c (cycNext b k) = false := by
        cases h2 : isCornerStep c (cycNext b k)
        · rfl
        · exact False.elim (hne (hk.trans h2.symm))
      cases k with
      | bStep _ _ _ => simp [isCornerStep] at hk
      | cStep c' s' =>
        simp only [isCornerStep, decide_eq_true_eq] at hk
        subst c'
        by_cases hs6 : (s' : ℕ) < 6
        · simp [cycNext, hs6, isCornerStep] at hnext
        · have hs'6 : s' = 6 := by apply Fin.ext; dsimp; omega
          subst hs'6
          exact Or.inr rfl
  · rintro (rfl | rfl)
    · rw [cycNext_cycPrev]
      by_cases hb : 0 < b <;> simp [cycPrev, hb, isCornerStep, hc_sub]
    · by_cases hb : 0 < b <;>
        simp [cycNext, hb, isCornerStep, hc_add]

private lemma cutEdges_blockUnitVerts (b : ℕ) (c : Fin 3) (i : Fin b) :
    cutEdges (cycSixFlowSnark b) (blockUnitVerts b c i) =
      juncWireSet b c i.castSucc ∪ juncWireSet b c i.succ := by
  apply Finset.ext
  intro e
  rw [blockUnitVerts, mem_cutEdges_filter_bool_iff]
  cases e with
  | rem re =>
    cases re with
    | spoke c' =>
      simp [cycSixFlowSnark, remSrc, remDst, isBlockUnitVert, juncWireSet, juncWire]
    | cRem c' r =>
      simp [cycSixFlowSnark, remSrc, remDst, isBlockUnitVert, juncWireSet, juncWire]
    | bRem c' i' r =>
      simp [cycSixFlowSnark, remSrc, remDst, isBlockUnitVert, juncWireSet, juncWire]
    | wire1 c' j' =>
      simp only [cycSixFlowSnark, remSrc, remDst, juncWireSet, juncWire,
        Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        reduceCtorEq, CycSnarkE.rem.injEq, RemEdge.wire1.injEq, false_or]
      have hsrc : isBlockUnitVert c i (.base (wireSrc b c' j' 1)) =
          decide (c' = c ∧ j' = i.succ) := by
        by_cases hz : (j' : ℕ) = 0
        · have hne : j' ≠ i.succ := by
            intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
          simp [wireSrc, hz, isBlockUnitVert, hne]
        · simp only [wireSrc, hz, ↓reduceDIte, isBlockUnitVert]
          by_cases hc : c' = c
          · subst hc
            have hiff : (⟨(j' : ℕ) - 1, by omega⟩ : Fin b) = i ↔ j' = i.succ := by
              constructor
              · intro h; apply Fin.ext; have hv := congrArg Fin.val h; dsimp at hv ⊢; omega
              · intro h; apply Fin.ext; have hv := congrArg Fin.val h; dsimp at hv ⊢; omega
            simp [hiff]
          · simp [hc]
      have hdst : isBlockUnitVert c i (.base (wireDst b c' j' 1)) =
          decide (c' = c ∧ j' = i.castSucc) := by
        by_cases hlt : (j' : ℕ) < b
        · simp only [wireDst, hlt, ↓reduceDIte, isBlockUnitVert]
          by_cases hc : c' = c
          · subst hc
            have hiff : (⟨(j' : ℕ), hlt⟩ : Fin b) = i ↔ j' = i.castSucc := by
              constructor
              · intro h; apply Fin.ext; simpa using congrArg Fin.val h
              · intro h; apply Fin.ext; simpa using congrArg Fin.val h
            simp [hiff]
          · simp [hc]
        · have hne : j' ≠ i.castSucc := by
            intro h; have hv := congrArg Fin.val h; dsimp at hv; have := i.isLt; omega
          simp [wireDst, hlt, isBlockUnitVert, hne]
      rw [hsrc, hdst]
      have hcs_ne : i.castSucc ≠ i.succ := by
        intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
      by_cases hc : c' = c
      · subst hc
        by_cases h1 : j' = i.castSucc
        · subst h1; simp [hcs_ne]
        · by_cases h2 : j' = i.succ
          · subst h2; simp [hcs_ne.symm]
          · simp [h1, h2]
      · simp [hc]
  | yInt k e₀ =>
    simp [cycSixFlowSnark, isBlockUnitVert, juncWireSet, juncWire]
  | mainL k =>
    dsimp [cycSixFlowSnark]
    rw [isBlockUnitVert_cycStart]
    simp [isBlockUnitVert, juncWireSet, juncWire]
  | mainR k =>
    dsimp [cycSixFlowSnark]
    rw [isBlockUnitVert_cycStart]
    change isBlockStep c i k ≠ isBlockStep c i (cycNext b k) ↔ _
    rw [isBlockStep_ne_cycNext_iff]
    simp [juncWireSet, juncWire]; tauto
  | pass k t =>
    simp only [cycSixFlowSnark, isBlockUnitVert, isBlockStep_ne_cycNext_iff,
      juncWireSet, juncWire, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      reduceCtorEq, CycSnarkE.pass.injEq, false_or, or_false]
    fin_cases t <;> simp

private lemma cutEdges_cornerUnitVerts (b : ℕ) (c : Fin 3) :
    cutEdges (cycSixFlowSnark b) (cornerUnitVerts b c) =
      insert (.rem (.spoke c))
        (juncWireSet b (c - 1) (Fin.last b) ∪ juncWireSet b c 0) := by
  apply Finset.ext
  intro e
  rw [cornerUnitVerts, mem_cutEdges_filter_bool_iff]
  have hsub1 : ∀ c' : Fin 3, c' + 1 = c ↔ c' = c - 1 :=
    (show ∀ c₀ c' : Fin 3, c' + 1 = c₀ ↔ c' = c₀ - 1 by decide) c
  have hc_sub : c - 1 ≠ c := (show ∀ x : Fin 3, x - 1 ≠ x by decide) c
  cases e with
  | rem re =>
    cases re with
    | spoke c' =>
      by_cases hc : c' = c <;>
        simp [cycSixFlowSnark, remSrc, remDst, isCornerUnitVert, juncWireSet, juncWire, hc]
    | cRem c' r =>
      simp [cycSixFlowSnark, remSrc, remDst, isCornerUnitVert, juncWireSet, juncWire]
    | bRem c' i' r =>
      simp [cycSixFlowSnark, remSrc, remDst, isCornerUnitVert, juncWireSet, juncWire]
    | wire1 c' j' =>
      simp only [cycSixFlowSnark, remSrc, remDst, Finset.mem_insert, Finset.mem_union,
        juncWireSet, juncWire, CycSnarkE.rem.injEq, reduceCtorEq, false_or]
      have hsrc : isCornerUnitVert c (.base (wireSrc b c' j' 1)) =
          decide (c' = c ∧ j' = 0) := by
        by_cases hz : (j' : ℕ) = 0
        · have hj0 : j' = 0 := Fin.ext hz
          subst hj0; simp [wireSrc, isCornerUnitVert]
        · have hjne : j' ≠ 0 := fun h => hz (congrArg Fin.val h)
          simp [wireSrc, hz, isCornerUnitVert, hjne]
      have hdst : isCornerUnitVert c (.base (wireDst b c' j' 1)) =
          decide (c' = c - 1 ∧ j' = Fin.last b) := by
        by_cases hlt : (j' : ℕ) < b
        · have hjne : j' ≠ Fin.last b := by
            intro h; have hv := congrArg Fin.val h; dsimp [Fin.last] at hv; omega
          simp [wireDst, hlt, isCornerUnitVert, hjne]
        · have hjlast : j' = Fin.last b := by
            apply Fin.ext; dsimp [Fin.last]; have := j'.isLt; omega
          simp [wireDst, isCornerUnitVert, hjlast, hsub1]
      rw [hsrc, hdst]
      by_cases h1 : c' = c ∧ j' = 0
      · rcases h1 with ⟨rfl, rfl⟩
        simp [hc_sub.symm]
      · by_cases h2 : c' = c - 1 ∧ j' = Fin.last b
        · rcases h2 with ⟨rfl, rfl⟩
          simp [hc_sub]
        · simp [h1, h2]
  | yInt k e₀ =>
    simp [cycSixFlowSnark, isCornerUnitVert, juncWireSet, juncWire]
  | mainL k =>
    dsimp [cycSixFlowSnark]
    rw [isCornerUnitVert_cycStart]
    simp [isCornerUnitVert, juncWireSet, juncWire]
  | mainR k =>
    dsimp [cycSixFlowSnark]
    rw [isCornerUnitVert_cycStart]
    change isCornerStep c k ≠ isCornerStep c (cycNext b k) ↔ _
    rw [isCornerStep_ne_cycNext_iff]
    simp [juncWireSet, juncWire]; tauto
  | pass k t =>
    dsimp [cycSixFlowSnark]
    change isCornerStep c k ≠ isCornerStep c (cycNext b k) ↔ _
    rw [isCornerStep_ne_cycNext_iff]
    fin_cases t <;> simp [juncWireSet, juncWire] <;> tauto

private lemma card_juncWireSet_inter {b : ℕ} (F : Finset (CycSnarkE b))
    (c : Fin 3) (j : Fin (b + 1)) :
    (juncWireSet b c j ∩ F).card = cycWireCount F c j := by
  have heq : juncWireSet b c j ∩ F = (juncWireSet b c j).filter (fun e => e ∈ F) := by
    apply Finset.ext; intro e; simp
  rw [heq, juncWireSet, Finset.card_filter]
  have h0 : juncWire b c j 0 ∉
      ({juncWire b c j 1, juncWire b c j 2, juncWire b c j 3} : Finset (CycSnarkE b)) := by
    simp [juncWire]
  have h1 : juncWire b c j 1 ∉
      ({juncWire b c j 2, juncWire b c j 3} : Finset (CycSnarkE b)) := by
    simp [juncWire]
  have h2 : juncWire b c j 2 ≠ juncWire b c j 3 := by simp [juncWire]
  rw [Finset.sum_insert h0, Finset.sum_insert h1, Finset.sum_pair h2]
  simp only [cycWireCount]
  omega

private lemma disjoint_juncWireSet_of_ne (b : ℕ) {c₁ c₂ : Fin 3}
    {j₁ j₂ : Fin (b + 1)} (hne : c₁ ≠ c₂ ∨ j₁ ≠ j₂) :
    Disjoint (juncWireSet b c₁ j₁) (juncWireSet b c₂ j₂) := by
  have hstep_ne : juncStep b c₁ j₁ ≠ juncStep b c₂ j₂ := by
    intro hs
    by_cases hz1 : (j₁ : ℕ) = 0 <;> by_cases hz2 : (j₂ : ℕ) = 0
    · simp only [juncStep, hz1, hz2, ↓reduceDIte, CycEdge.cStep.injEq, and_true] at hs
      have hj : j₁ = j₂ := Fin.ext (hz1.trans hz2.symm)
      rcases hne with hc | hj'; exact hc hs; exact hj' hj
    · simp [juncStep, hz1, hz2] at hs
    · simp [juncStep, hz1, hz2] at hs
    · simp only [juncStep, hz1, hz2, ↓reduceDIte, CycEdge.bStep.injEq, and_true] at hs
      rcases hs with ⟨hc, hij⟩
      have hj : j₁ = j₂ := by
        apply Fin.ext; have hv := congrArg Fin.val hij; dsimp at hv; omega
      rcases hne with hc' | hj'; exact hc' hc; exact hj' hj
  have hw_ne : ¬ (c₁ = c₂ ∧ j₁ = j₂) := by tauto
  rw [Finset.disjoint_left]
  intro e h1 h2
  simp only [juncWireSet, juncWire, Finset.mem_insert, Finset.mem_singleton] at h1 h2
  rcases h1 with rfl | rfl | rfl | rfl <;>
  rcases h2 with h | h | h | h <;>
    simp [hstep_ne, hw_ne] at h

private lemma cycWireCount_zmod2_const {b : ℕ}
    {F : Finset (CycSnarkE b)} (hF : IsTwoFactor (cycSixFlowSnark b) F)
    (c : Fin 3) (j : Fin (b + 1)) :
    ((cycWireCount F c j : ℕ) : ZMod 2) = ((cycWireCount F c 0 : ℕ) : ZMod 2) := by
  have hstep : ∀ (n : ℕ) (hn : n < b + 1),
      ((cycWireCount F c ⟨n, hn⟩ : ℕ) : ZMod 2) = ((cycWireCount F c 0 : ℕ) : ZMod 2) := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      let i : Fin b := ⟨m, by omega⟩
      have hpar := cutEdges_inter_card_zmod2_zero_of_isTwoFactor_gen
        (cycSixFlowSnark_loopless b) hF (blockUnitVerts b c i)
      rw [cutEdges_blockUnitVerts, Finset.union_inter_distrib_right] at hpar
      have hcs_ne : i.castSucc ≠ i.succ := by
        intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
      have hdisj : Disjoint (juncWireSet b c i.castSucc ∩ F) (juncWireSet b c i.succ ∩ F) :=
        (disjoint_juncWireSet_of_ne b (Or.inr hcs_ne)).mono
          Finset.inter_subset_left Finset.inter_subset_left
      rw [Finset.card_union_of_disjoint hdisj, card_juncWireSet_inter,
          card_juncWireSet_inter, Nat.cast_add] at hpar
      have hsum0 :
          ((cycWireCount F c i.castSucc : ℕ) : ZMod 2) =
          ((cycWireCount F c i.succ : ℕ) : ZMod 2) := by
        have h2 : ∀ a d : ZMod 2, a + d = 0 → a = d := by decide
        exact h2 _ _ hpar
      have hisucc : (⟨m + 1, hm⟩ : Fin (b + 1)) = i.succ := rfl
      rw [hisucc, ← hsum0]
      exact ih (by omega)
  exact hstep j.val j.isLt

private lemma exists_arm_with_odd_cycWireCount {b : ℕ}
    {F : Finset (CycSnarkE b)} (hF : IsTwoFactor (cycSixFlowSnark b) F) :
    ∃ c : Fin 3, ∀ j : Fin (b + 1), ((cycWireCount F c j : ℕ) : ZMod 2) = 1 := by
  have hhub := hF (.base .hub)
  rw [incidentEdges_cycSixFlowSnark_eq] at hhub
  simp only [cycSnarkInEdges, cycSnarkOutEdges, Finset.empty_union] at hhub
  have hpos : 0 < (({.rem (.spoke 0), .rem (.spoke 1), .rem (.spoke 2)} :
      Finset (CycSnarkE b)) ∩ F).card := by omega
  rcases Finset.card_pos.mp hpos with ⟨e, he⟩
  rcases Finset.mem_inter.mp he with ⟨he_sp, heF⟩
  have hex_c : ∃ c₀ : Fin 3, CycSnarkE.rem (.spoke c₀) ∈ F := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at he_sp
    rcases he_sp with rfl | rfl | rfl
    · exact ⟨0, heF⟩
    · exact ⟨1, heF⟩
    · exact ⟨2, heF⟩
  rcases hex_c with ⟨c₀, hspF⟩
  have hpar := cutEdges_inter_card_zmod2_zero_of_isTwoFactor_gen
    (cycSixFlowSnark_loopless b) hF (cornerUnitVerts b c₀)
  rw [cutEdges_cornerUnitVerts] at hpar
  let U := juncWireSet b (c₀ - 1) (Fin.last b) ∪ juncWireSet b c₀ 0
  have hsp_not_U : CycSnarkE.rem (.spoke c₀) ∉ U := by
    simp [U, juncWireSet, juncWire]
  have hins_inter :
      insert (CycSnarkE.rem (.spoke c₀)) U ∩ F =
      insert (CycSnarkE.rem (.spoke c₀)) (U ∩ F) := by
    apply Finset.ext; intro x
    simp only [Finset.mem_inter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hxU, hxF⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hxU, hxF⟩
    · rintro (rfl | ⟨hxU, hxF⟩)
      · exact ⟨Or.inl rfl, hspF⟩
      · exact ⟨Or.inr hxU, hxF⟩
  have hsp_not_UF : CycSnarkE.rem (.spoke c₀) ∉ U ∩ F :=
    fun h => hsp_not_U (Finset.mem_inter.mp h).1
  have hc_sub : c₀ - 1 ≠ c₀ := (show ∀ x : Fin 3, x - 1 ≠ x by decide) c₀
  have hdisj :
      Disjoint (juncWireSet b (c₀ - 1) (Fin.last b) ∩ F) (juncWireSet b c₀ 0 ∩ F) :=
    (disjoint_juncWireSet_of_ne b (Or.inl hc_sub)).mono
      Finset.inter_subset_left Finset.inter_subset_left
  rw [hins_inter, Finset.card_insert_of_notMem hsp_not_UF] at hpar
  have hUcard :
      (U ∩ F).card =
      cycWireCount F (c₀ - 1) (Fin.last b) + cycWireCount F c₀ 0 := by
    dsimp [U]
    rw [Finset.union_inter_distrib_right, Finset.card_union_of_disjoint hdisj,
        card_juncWireSet_inter, card_juncWireSet_inter]
  rw [hUcard, Nat.cast_add, Nat.cast_add, Nat.cast_one,
      cycWireCount_zmod2_const hF (c₀ - 1) (Fin.last b)] at hpar
  have hor :
      ((cycWireCount F (c₀ - 1) 0 : ℕ) : ZMod 2) = 1 ∨
      ((cycWireCount F c₀ 0 : ℕ) : ZMod 2) = 1 := by
    have h2 : ∀ a d : ZMod 2, a + d + 1 = 0 → a = 1 ∨ d = 1 := by decide
    exact h2 _ _ hpar
  rcases hor with h1 | h2
  · exact ⟨c₀ - 1, fun j => (cycWireCount_zmod2_const hF (c₀ - 1) j).trans h1⟩
  · exact ⟨c₀, fun j => (cycWireCount_zmod2_const hF c₀ j).trans h2⟩

/-! ### Part 3: Oriented Edge States, `UInt32` Transfer Tables, and `1`-D Double-Block Wavefront -/

private def b2nat (x : Bool) : ℕ := if x then 1 else 0

private def mkIn (c : Bool) (d : Bool) : Fin 3 := if d then (if c then 1 else 2) else 0
private def mkOut (c : Bool) (d : Bool) : Fin 3 := if d then (if c then 2 else 1) else 0

private def vtxOk12 (a b c : Fin 3) : Bool :=
  decide (∃ col d1 d2 d3 : Bool,
    b2nat d1 + b2nat d2 + b2nat d3 = 2 ∧
    a = mkIn col d1 ∧ b = mkOut col d2 ∧ c = mkOut col d3)

private def vtxOk21 (a b c : Fin 3) : Bool :=
  decide (∃ col d1 d2 d3 : Bool,
    b2nat d1 + b2nat d2 + b2nat d3 = 2 ∧
    a = mkIn col d1 ∧ b = mkIn col d2 ∧ c = mkOut col d3)

private def vtxOk03 (a b c : Fin 3) : Bool :=
  decide (∃ col d1 d2 d3 : Bool,
    b2nat d1 + b2nat d2 + b2nat d3 = 2 ∧
    a = mkOut col d1 ∧ b = mkOut col d2 ∧ c = mkOut col d3)

private def vtxOk30 (a b c : Fin 3) : Bool :=
  decide (∃ col d1 d2 d3 : Bool,
    b2nat d1 + b2nat d2 + b2nat d3 = 2 ∧
    a = mkIn col d1 ∧ b = mkIn col d2 ∧ c = mkIn col d3)

private def enc2 (a b : Fin 3) : Fin 9 :=
  ⟨a.val * 3 + b.val, by omega⟩

private def enc3 (a b c : Fin 3) : Fin 27 :=
  ⟨a.val * 9 + b.val * 3 + c.val, by omega⟩

private def enc4 (a b c d : Fin 3) : Fin 81 :=
  ⟨a.val * 27 + b.val * 9 + c.val * 3 + d.val, by omega⟩

private def isOddState81 (x : Fin 81) : Bool :=
  let a := x.val / 27
  let b := (x.val / 9) % 3
  let c := (x.val / 3) % 3
  let d := x.val % 3
  (((if a != 0 then 1 else 0) + (if b != 0 then 1 else 0) +
    (if c != 0 then 1 else 0) + (if d != 0 then 1 else 0)) % 2) == 1

private def p0Row (r : Fin 27) : UInt32 :=
  match r.val with
  | 0 => 0x110 | 1 => 0x004 | 2 => 0x002 | 3 => 0x040 | 4 => 0x001
  | 6 => 0x008 | 8 => 0x001 | 10 => 0x080 | 11 => 0x010 | 12 => 0x020
  | 14 => 0x004 | 15 => 0x010 | 16 => 0x040 | 17 => 0x00a | 19 => 0x100
  | 20 => 0x020 | 21 => 0x100 | 22 => 0x044 | 23 => 0x008 | 24 => 0x080
  | 25 => 0x002
  | _ => 0

private def p0Tbl (r : Fin 27) (c : Fin 9) : Bool :=
  (((p0Row r) >>> c.val.toUInt32) &&& 1) == 1

private def p1Row (r : Fin 9) : UInt32 :=
  match r.val with
  | 0 => 0x0000110 | 1 => 0x0820040 | 2 => 0x0410008 | 3 => 0x2020004 | 4 => 0x0008801
  | 5 => 0x1000400 | 6 => 0x0404002 | 7 => 0x0101000 | 8 => 0x0280001
  | _ => 0

private def p1Tbl (r : Fin 9) (c : Fin 27) : Bool :=
  (((p1Row r) >>> c.val.toUInt32) &&& 1) == 1

private def p2Row (r : Fin 27) : UInt32 :=
  match r.val with
  | 1 => 0x0802000 | 2 => 0x4010000 | 3 => 0x4004000 | 4 => 0x0200800 | 5 => 0x1100000
  | 6 => 0x2002000 | 7 => 0x0001400 | 8 => 0x0088000 | 9 => 0x4400000 | 10 => 0x0080020
  | 11 => 0x0100100 | 12 => 0x1000100 | 13 => 0x0000008 | 14 => 0x0040044 | 15 => 0x0200080
  | 16 => 0x0040000 | 17 => 0x0000002 | 18 => 0x0022000 | 19 => 0x0000410 | 20 => 0x0000880
  | 21 => 0x0008020 | 22 => 0x0000004 | 23 => 0x0000200 | 24 => 0x0001010 | 25 => 0x000020a
  | 26 => 0x0000040
  | _ => 0

private def p2Tbl (r : Fin 27) (c : Fin 27) : Bool :=
  (((p2Row r) >>> c.val.toUInt32) &&& 1) == 1

private def p3Row (r : Fin 27) : UInt32 :=
  match r.val with
  | 1 => 0x4004000 | 2 => 0x2002000 | 3 => 0x4010000 | 4 => 0x1100000 | 5 => 0x0088000
  | 6 => 0x0802000 | 7 => 0x0200800 | 8 => 0x0001400 | 9 => 0x4400000 | 10 => 0x1000100
  | 11 => 0x0200080 | 12 => 0x0100100 | 13 => 0x0040044 | 14 => 0x0000002 | 15 => 0x0080020
  | 16 => 0x0000008 | 17 => 0x0040000 | 18 => 0x0022000 | 19 => 0x0008020 | 20 => 0x0001010
  | 21 => 0x0000880 | 22 => 0x0000200 | 23 => 0x0000040 | 24 => 0x0000410 | 25 => 0x0000004
  | 26 => 0x000020a
  | _ => 0

private def p3Tbl (r : Fin 27) (c : Fin 27) : Bool :=
  (((p3Row r) >>> c.val.toUInt32) &&& 1) == 1

private def p4Row (r : Fin 27) : UInt32 :=
  match r.val with
  | 1 => 0x0820000 | 2 => 0x0410000 | 3 => 0x2020000 | 4 => 0x0008800 | 5 => 0x1000400
  | 6 => 0x0404000 | 7 => 0x0101000 | 8 => 0x0280000 | 9 => 0x0022000 | 10 => 0x0008100
  | 11 => 0x0001080 | 12 => 0x0000900 | 13 => 0x0000244 | 14 => 0x0000002 | 15 => 0x0000420
  | 16 => 0x0000008 | 17 => 0x0000200 | 18 => 0x4400000 | 19 => 0x1000020 | 20 => 0x0200010
  | 21 => 0x0100080 | 22 => 0x0040000 | 23 => 0x0000040 | 24 => 0x0080010 | 25 => 0x0000004
  | 26 => 0x004000a
  | _ => 0

private def p4Tbl (r : Fin 27) (c : Fin 27) : Bool :=
  (((p4Row r) >>> c.val.toUInt32) &&& 1) == 1

private def p23Row (r : Fin 27) : UInt32 :=
  match r.val with
  | 1 => 0x0040044 | 2 => 0x000020a | 3 => 0x000020a | 4 => 0x0200880 | 5 => 0x0001410
  | 6 => 0x0040044 | 7 => 0x1100100 | 8 => 0x0088020 | 9 => 0x000020a | 10 => 0x0088020
  | 11 => 0x0001410 | 12 => 0x0001410 | 13 => 0x4010000 | 14 => 0x2822000 | 15 => 0x0200880
  | 16 => 0x0022000 | 17 => 0x4004000 | 18 => 0x0040044 | 19 => 0x1100100 | 20 => 0x0200880
  | 21 => 0x0088020 | 22 => 0x2002000 | 23 => 0x4400000 | 24 => 0x1100100 | 25 => 0x4414000
  | 26 => 0x0802000
  | _ => 0

private def p23Tbl (r : Fin 27) (c : Fin 27) : Bool :=
  (((p23Row r) >>> c.val.toUInt32) &&& 1) == 1

private def p234Row (r : Fin 27) : UInt32 :=
  match r.val with
  | 1 => 0x4414000 | 2 => 0x2822000 | 3 => 0x2822000 | 4 => 0x0101080 | 5 => 0x0008900
  | 6 => 0x4414000 | 7 => 0x0280010 | 8 => 0x1000420 | 9 => 0x2822000 | 10 => 0x1000420
  | 11 => 0x0008900 | 12 => 0x0008900 | 13 => 0x004000a | 14 => 0x0000244 | 15 => 0x0101080
  | 16 => 0x0000244 | 17 => 0x004000a | 18 => 0x4414000 | 19 => 0x0280010 | 20 => 0x0101080
  | 21 => 0x1000420 | 22 => 0x0000244 | 23 => 0x004000a | 24 => 0x0280010 | 25 => 0x004000a
  | 26 => 0x0000244
  | _ => 0

private def p234Tbl (r : Fin 27) (c : Fin 27) : Bool :=
  (((p234Row r) >>> c.val.toUInt32) &&& 1) == 1

private def p1234Row (r : Fin 81) : UInt32 :=
  match r.val with
  | 0 => 0x0288910 | 1 => 0x004000a | 2 => 0x0000244 | 9 => 0x4414000 | 10 => 0x0280010
  | 11 => 0x0101080 | 12 => 0x0280010 | 13 => 0x004000a | 14 => 0x0000244 | 15 => 0x0101080
  | 16 => 0x0000244 | 17 => 0x004000a | 18 => 0x2822000 | 19 => 0x1000420 | 20 => 0x0008900
  | 21 => 0x1000420 | 22 => 0x0000244 | 23 => 0x004000a | 24 => 0x0008900 | 25 => 0x004000a
  | 26 => 0x0000244 | 27 => 0x4414000 | 28 => 0x0280010 | 29 => 0x1000420 | 30 => 0x0280010
  | 31 => 0x004000a | 32 => 0x0000244 | 33 => 0x1000420 | 34 => 0x0000244 | 35 => 0x004000a
  | 37 => 0x4414000 | 38 => 0x2822000 | 39 => 0x4414000 | 40 => 0x0280010 | 41 => 0x11014a0
  | 48 => 0x2822000 | 49 => 0x0101080 | 50 => 0x0008900 | 51 => 0x4414000 | 52 => 0x0280010
  | 53 => 0x0101080 | 54 => 0x2822000 | 55 => 0x0101080 | 56 => 0x0008900 | 57 => 0x0101080
  | 58 => 0x0000244 | 59 => 0x004000a | 60 => 0x0008900 | 61 => 0x004000a | 62 => 0x0000244
  | 66 => 0x2822000 | 67 => 0x1000420 | 68 => 0x0008900 | 69 => 0x4414000 | 70 => 0x0280010
  | 71 => 0x1000420 | 73 => 0x4414000 | 74 => 0x2822000 | 78 => 0x2822000 | 79 => 0x11014a0
  | 80 => 0x0008900
  | _ => 0

private def p1234Tbl (r : Fin 81) (c : Fin 27) : Bool :=
  (((p1234Row r) >>> c.val.toUInt32) &&& 1) == 1

private def tyRow (r : Fin 27) : UInt32 :=
  match r.val with
  | 0 => 0x02080a1 | 1 => 0x441420a | 2 => 0x2862044 | 3 => 0x4414208 | 5 => 0x02888a1
  | 6 => 0x2862040 | 7 => 0x02888a1 | 9 => 0x441420a | 11 => 0x00808a1 | 13 => 0x2062044
  | 14 => 0x041420a | 15 => 0x02888a0 | 16 => 0x441420a | 17 => 0x2842044 | 18 => 0x2862044
  | 19 => 0x00808a1 | 21 => 0x02888a0 | 22 => 0x401420a | 23 => 0x2862044 | 25 => 0x2860044
  | 26 => 0x440420a
  | _ => 0

private def tyTbl (r : Fin 27) (c : Fin 27) : Bool :=
  (((tyRow r) >>> c.val.toUInt32) &&& 1) == 1

private def w1ARow (r : Fin 9) : UInt32 :=
  match r.val with
  | 0 => 0x6c7624e | 1 => 0x02888a1 | 2 => 0x02888a1 | 3 => 0x02888a1 | 4 => 0x6c7624e
  | 5 => 0x6c7624e | 6 => 0x02888a1 | 7 => 0x6c7624e | 8 => 0x6c7624e
  | _ => 0

private def w1ATbl (r : Fin 9) (c : Fin 27) : Bool :=
  (((w1ARow r) >>> c.val.toUInt32) &&& 1) == 1

private def w1BRow (r : Fin 27) : UInt32 :=
  match r.val with
  | 0 => 0x6c7624e | 1 => 0x02888a1 | 2 => 0x02888a1 | 4 => 0x2862044 | 5 => 0x441420a
  | 7 => 0x2862044 | 8 => 0x441420a | 10 => 0x2862044 | 11 => 0x441420a | 12 => 0x6c7624e
  | 13 => 0x02888a1 | 14 => 0x02888a1 | 15 => 0x6c7624e | 16 => 0x02888a1 | 17 => 0x02888a1
  | 19 => 0x2862044 | 20 => 0x441420a | 21 => 0x6c7624e | 22 => 0x02888a1 | 23 => 0x02888a1
  | 24 => 0x6c7624e | 25 => 0x02888a1 | 26 => 0x02888a1
  | _ => 0

private def w1BTbl (r : Fin 27) (c : Fin 27) : Bool :=
  (((w1BRow r) >>> c.val.toUInt32) &&& 1) == 1

private def w1CRow (r : Fin 81) : UInt32 :=
  match r.val with
  | 0 => 0x6c7624e | 1 => 0x02888a1 | 2 => 0x02888a1 | 4 => 0x441420a | 5 => 0x2862044
  | 7 => 0x441420a | 8 => 0x2862044 | 12 => 0x441420a | 13 => 0x02888a1 | 15 => 0x2862044
  | 17 => 0x02888a1 | 21 => 0x441420a | 22 => 0x02888a1 | 24 => 0x2862044 | 26 => 0x02888a1
  | 30 => 0x441420a | 31 => 0x02888a1 | 33 => 0x2862044 | 35 => 0x02888a1 | 36 => 0x6c7624e
  | 37 => 0x02888a1 | 38 => 0x02888a1 | 40 => 0x441420a | 41 => 0x2862044 | 43 => 0x441420a
  | 44 => 0x2862044 | 45 => 0x6c7624e | 46 => 0x02888a1 | 47 => 0x02888a1 | 49 => 0x441420a
  | 50 => 0x2862044 | 52 => 0x441420a | 53 => 0x2862044 | 57 => 0x441420a | 58 => 0x02888a1
  | 60 => 0x2862044 | 62 => 0x02888a1 | 63 => 0x6c7624e | 64 => 0x02888a1 | 65 => 0x02888a1
  | 67 => 0x441420a | 68 => 0x2862044 | 70 => 0x441420a | 71 => 0x2862044 | 72 => 0x6c7624e
  | 73 => 0x02888a1 | 74 => 0x02888a1 | 76 => 0x441420a | 77 => 0x2862044 | 79 => 0x441420a
  | 80 => 0x2862044
  | _ => 0

private def w1CTbl (r : Fin 81) (c : Fin 27) : Bool :=
  (((w1CRow r) >>> c.val.toUInt32) &&& 1) == 1

private def w1DRow (r : Fin 81) : UInt32 :=
  match r.val with
  | 3 => 0x02888a1 | 4 => 0x6c7624e | 6 => 0x02888a1 | 8 => 0x6c7624e | 9 => 0x02888a1
  | 10 => 0x2862044 | 11 => 0x2862044 | 12 => 0x2862044 | 13 => 0x02888a1 | 15 => 0x441420a
  | 16 => 0x02888a1 | 18 => 0x02888a1 | 19 => 0x441420a | 20 => 0x441420a | 21 => 0x2862044
  | 23 => 0x02888a1 | 24 => 0x441420a | 26 => 0x02888a1 | 27 => 0x02888a1 | 28 => 0x6c7624e
  | 29 => 0x6c7624e | 31 => 0x02888a1 | 32 => 0x02888a1 | 34 => 0x02888a1 | 35 => 0x02888a1
  | 36 => 0x6c7624e | 39 => 0x02888a1 | 40 => 0x2862044 | 41 => 0x441420a | 43 => 0x2862044
  | 44 => 0x6c7624e | 45 => 0x6c7624e | 49 => 0x6c7624e | 50 => 0x441420a | 51 => 0x02888a1
  | 52 => 0x2862044 | 53 => 0x441420a | 54 => 0x02888a1 | 55 => 0x6c7624e | 56 => 0x6c7624e
  | 58 => 0x02888a1 | 59 => 0x02888a1 | 61 => 0x02888a1 | 62 => 0x02888a1 | 63 => 0x6c7624e
  | 66 => 0x02888a1 | 67 => 0x2862044 | 68 => 0x441420a | 70 => 0x2862044 | 71 => 0x6c7624e
  | 72 => 0x6c7624e | 76 => 0x6c7624e | 77 => 0x441420a | 78 => 0x02888a1 | 79 => 0x2862044
  | 80 => 0x441420a
  | _ => 0

private def w1DTbl (r : Fin 81) (c : Fin 27) : Bool :=
  (((w1DRow r) >>> c.val.toUInt32) &&& 1) == 1

private def w1ERow (r : Fin 27) : UInt32 :=
  match r.val with
  | 0 => 0x6c7624e | 1 => 0x02888a1 | 2 => 0x02888a1 | 4 => 0x6c7624e | 5 => 0x6c7624e
  | 7 => 0x6c7624e | 8 => 0x6c7624e | 9 => 0x02888a1 | 10 => 0x441420a | 11 => 0x441420a
  | 12 => 0x6c7624e | 13 => 0x02888a1 | 14 => 0x02888a1 | 15 => 0x2862044 | 16 => 0x02888a1
  | 17 => 0x02888a1 | 18 => 0x02888a1 | 19 => 0x2862044 | 20 => 0x2862044 | 21 => 0x441420a
  | 22 => 0x02888a1 | 23 => 0x02888a1 | 24 => 0x6c7624e | 25 => 0x02888a1 | 26 => 0x02888a1
  | _ => 0

private def w1ETbl (r : Fin 27) (c : Fin 27) : Bool :=
  (((w1ERow r) >>> c.val.toUInt32) &&& 1) == 1

private def w2ARow (r : Fin 9) : UInt32 :=
  match r.val with
  | 0 => 0x6c7624e | 1 => 0x02888a1 | 2 => 0x02888a1 | 4 => 0x441420a | 5 => 0x2862044
  | 7 => 0x441420a | 8 => 0x2862044
  | _ => 0

private def w2ATbl (r : Fin 9) (c : Fin 27) : Bool :=
  (((w2ARow r) >>> c.val.toUInt32) &&& 1) == 1

private def w2BRow (r : Fin 27) : UInt32 :=
  match r.val with
  | 0 => 0x6c7624e | 1 => 0x02888a1 | 2 => 0x02888a1 | 4 => 0x2862044 | 5 => 0x441420a
  | 7 => 0x2862044 | 8 => 0x441420a | 12 => 0x2862044 | 13 => 0x02888a1 | 15 => 0x441420a
  | 17 => 0x02888a1 | 21 => 0x2862044 | 22 => 0x02888a1 | 24 => 0x441420a | 26 => 0x02888a1
  | _ => 0

private def w2BTbl (r : Fin 27) (c : Fin 27) : Bool :=
  (((w2BRow r) >>> c.val.toUInt32) &&& 1) == 1

private def w2CRow (r : Fin 81) : UInt32 :=
  match r.val with
  | 0 => 0x6c7624e | 1 => 0x02888a1 | 2 => 0x02888a1 | 4 => 0x441420a | 5 => 0x2862044
  | 7 => 0x441420a | 8 => 0x2862044 | 12 => 0x441420a | 13 => 0x02888a1 | 15 => 0x2862044
  | 17 => 0x02888a1 | 21 => 0x441420a | 22 => 0x02888a1 | 24 => 0x2862044 | 26 => 0x02888a1
  | 36 => 0x441420a | 37 => 0x02888a1 | 40 => 0x441420a | 41 => 0x2862044 | 45 => 0x2862044
  | 47 => 0x02888a1 | 52 => 0x441420a | 53 => 0x2862044 | 63 => 0x441420a | 64 => 0x02888a1
  | 67 => 0x441420a | 68 => 0x2862044 | 72 => 0x2862044 | 74 => 0x02888a1 | 79 => 0x441420a
  | 80 => 0x2862044
  | _ => 0

private def w2CTbl (r : Fin 81) (c : Fin 27) : Bool :=
  (((w2CRow r) >>> c.val.toUInt32) &&& 1) == 1

private def w2DRow (r : Fin 81) : UInt32 :=
  match r.val with
  | 9 => 0x02888a1 | 10 => 0x2862044 | 11 => 0x2862044 | 13 => 0x02888a1 | 16 => 0x02888a1
  | 18 => 0x02888a1 | 19 => 0x441420a | 20 => 0x441420a | 23 => 0x02888a1 | 26 => 0x02888a1
  | 27 => 0x02888a1 | 28 => 0x6c7624e | 31 => 0x02888a1 | 32 => 0x02888a1 | 36 => 0x2862044
  | 39 => 0x02888a1 | 40 => 0x2862044 | 41 => 0x441420a | 44 => 0x2862044 | 45 => 0x2862044
  | 49 => 0x6c7624e | 50 => 0x441420a | 51 => 0x02888a1 | 53 => 0x441420a | 54 => 0x02888a1
  | 56 => 0x6c7624e | 61 => 0x02888a1 | 62 => 0x02888a1 | 63 => 0x441420a | 66 => 0x02888a1
  | 67 => 0x2862044 | 70 => 0x2862044 | 71 => 0x6c7624e | 72 => 0x441420a | 76 => 0x441420a
  | 78 => 0x02888a1 | 79 => 0x2862044 | 80 => 0x441420a
  | _ => 0

private def w2DTbl (r : Fin 81) (c : Fin 27) : Bool :=
  (((w2DRow r) >>> c.val.toUInt32) &&& 1) == 1

private def w2ERow (r : Fin 27) : UInt32 :=
  match r.val with
  | 0 => 0x6c7624e | 1 => 0x02888a1 | 2 => 0x02888a1 | 4 => 0x2862044 | 5 => 0x2862044
  | 7 => 0x441420a | 8 => 0x441420a | 10 => 0x441420a | 11 => 0x441420a | 12 => 0x6c7624e
  | 13 => 0x02888a1 | 14 => 0x02888a1 | 16 => 0x02888a1 | 17 => 0x02888a1 | 19 => 0x2862044
  | 20 => 0x2862044 | 22 => 0x02888a1 | 23 => 0x02888a1 | 24 => 0x6c7624e | 25 => 0x02888a1
  | 26 => 0x02888a1
  | _ => 0

private def w2ETbl (r : Fin 27) (c : Fin 27) : Bool :=
  (((w2ERow r) >>> c.val.toUInt32) &&& 1) == 1

private def reach1Chunk (q : Nat) : UInt32 :=
  match q with
  | 0 => 0x0c7024e
  | 1 => 0x1389181
  | 2 => 0x1209c31
  | _ => 0

private def reach1Tbl (x : Fin 81) : Bool :=
  (((reach1Chunk (x.val / 27)) >>> (x.val % 27).toUInt32) &&& 1) == 1

private lemma p0_step :
    ∀ L0 y0 y1 : Fin 3, vtxOk12 L0 y0 y1 = true →
    ∀ y23 R2 : Fin 3, vtxOk21 y0 y23 R2 = true →
    ∀ y22 y2 : Fin 3, vtxOk21 y1 y22 y2 = true →
    p0Tbl (enc3 L0 y22 y23) (enc2 R2 y2) = true := by decide

private lemma p1_step :
    ∀ y3 y4 R0 : Fin 3, vtxOk03 y3 y4 R0 = true →
    ∀ L1 y5 : Fin 3, vtxOk21 y3 L1 y5 = true →
    ∀ y2 y6 : Fin 3, vtxOk21 y2 y4 y6 = true →
    p1Tbl (enc2 L1 y2) (enc3 R0 y5 y6) = true := by decide

private lemma p2_step :
    ∀ y7 y8 y9 : Fin 3, vtxOk03 y7 y8 y9 = true →
    ∀ y5 y10 : Fin 3, vtxOk21 y5 y7 y10 = true →
    ∀ y11 R1 : Fin 3, vtxOk12 y8 y11 R1 = true →
    ∀ y6 y12 : Fin 3, vtxOk21 y6 y9 y12 = true →
    p2Tbl (enc3 y5 y6 R1) (enc3 y10 y11 y12) = true := by decide

private lemma p3_step :
    ∀ y13 y14 y15 : Fin 3, vtxOk03 y13 y14 y15 = true →
    ∀ y10 y16 : Fin 3, vtxOk21 y10 y13 y16 = true →
    ∀ y11 y17 : Fin 3, vtxOk21 y11 y14 y17 = true →
    ∀ y12 y18 : Fin 3, vtxOk21 y12 y15 y18 = true →
    p3Tbl (enc3 y10 y11 y12) (enc3 y16 y17 y18) = true := by decide

private lemma p4_step :
    ∀ y19 y20 y21 : Fin 3, vtxOk03 y19 y20 y21 = true →
    ∀ y16 L2 : Fin 3, vtxOk30 y16 y19 L2 = true →
    ∀ y17 y22 : Fin 3, vtxOk21 y17 y20 y22 = true →
    ∀ y18 y23 : Fin 3, vtxOk21 y18 y21 y23 = true →
    p4Tbl (enc3 y16 y17 y18) (enc3 L2 y22 y23) = true := by decide

private lemma p23_step :
    ∀ r a : Fin 27, p2Tbl r a = true →
    ∀ b : Fin 27, p3Tbl a b = true →
    p23Tbl r b = true := by decide

private lemma p234_step :
    ∀ r b : Fin 27, p23Tbl r b = true →
    ∀ c : Fin 27, p4Tbl b c = true →
    p234Tbl r c = true := by decide

private lemma p1234_step :
    ∀ L1 y2 R0 y5 y6 : Fin 3, p1Tbl (enc2 L1 y2) (enc3 R0 y5 y6) = true →
    ∀ R1 : Fin 3, ∀ c : Fin 27, p234Tbl (enc3 y5 y6 R1) c = true →
    p1234Tbl (enc4 L1 y2 R0 R1) c = true := by decide

private lemma ty_step :
    ∀ L0 y22 y23 R2 y2 : Fin 3, p0Tbl (enc3 L0 y22 y23) (enc2 R2 y2) = true →
    ∀ L1 R0 R1 L2 : Fin 3, p1234Tbl (enc4 L1 y2 R0 R1) (enc3 L2 y22 y23) = true →
    tyTbl (enc3 L0 L1 L2) (enc3 R0 R1 R2) = true := by decide

private lemma w1A_step :
    ∀ jw0 jw1 jw2 jw3 : Fin 3, isOddState81 (enc4 jw0 jw1 jw2 jw3) = true →
    ∀ mL0 r0 : Fin 3, vtxOk12 jw0 mL0 r0 = true →
    ∀ g0R : Fin 27, tyTbl (enc3 mL0 jw1 jw2) g0R = true →
    w1ATbl (enc2 jw3 r0) g0R = true := by decide

private lemma w1B_step :
    ∀ jw3 r0 mR0 p0_0 p0_1 : Fin 3, w1ATbl (enc2 jw3 r0) (enc3 mR0 p0_0 p0_1) = true →
    ∀ r4 mL1 : Fin 3, vtxOk21 r4 mR0 mL1 = true →
    ∀ g1R : Fin 27, tyTbl (enc3 mL1 p0_0 p0_1) g1R = true →
    w1BTbl (enc3 jw3 r0 r4) g1R = true := by decide

private lemma w1C_step :
    ∀ jw3 r0 r4 mR1 p1_0 p1_1 : Fin 3, w1BTbl (enc3 jw3 r0 r4) (enc3 mR1 p1_0 p1_1) = true →
    ∀ mL2 jw3_o : Fin 3, vtxOk12 mR1 mL2 jw3_o = true →
    ∀ g2R : Fin 27, tyTbl (enc3 mL2 p1_0 p1_1) g2R = true →
    w1CTbl (enc4 jw3 r0 r4 jw3_o) g2R = true := by decide

private lemma w1D_step :
    ∀ jw3 r0 r4 jw3_o mR2 p2_0 p2_1 : Fin 3,
      w1CTbl (enc4 jw3 r0 r4 jw3_o) (enc3 mR2 p2_0 p2_1) = true →
    ∀ mL3 r1 : Fin 3, vtxOk12 mR2 mL3 r1 = true →
    ∀ r2 : Fin 3, vtxOk21 r1 jw3 r2 = true →
    ∀ g3R : Fin 27, tyTbl (enc3 mL3 p2_0 p2_1) g3R = true →
    w1DTbl (enc4 r0 r2 r4 jw3_o) g3R = true := by decide

private lemma w1E_step :
    ∀ r0 r2 r4 jw3_o mR3 p3_0 p3_1 : Fin 3,
      w1DTbl (enc4 r0 r2 r4 jw3_o) (enc3 mR3 p3_0 p3_1) = true →
    ∀ mL4 : Fin 3, vtxOk21 r0 mR3 mL4 = true →
    ∀ g4R : Fin 27, tyTbl (enc3 mL4 p3_0 p3_1) g4R = true →
    w1ETbl (enc3 r2 r4 jw3_o) g4R = true := by decide

private lemma w1F_step :
    ∀ r2 r4 jw3_o mR4 p4_0 p4_1 : Fin 3,
      w1ETbl (enc3 r2 r4 jw3_o) (enc3 mR4 p4_0 p4_1) = true →
    ∀ mL5 r3 : Fin 3, vtxOk12 mR4 mL5 r3 = true →
    vtxOk21 r2 r3 r4 = true →
    ∀ jw0_o jw1_o jw2_o : Fin 3, tyTbl (enc3 mL5 p4_0 p4_1) (enc3 jw0_o jw1_o jw2_o) = true →
    reach1Tbl (enc4 jw0_o jw1_o jw2_o jw3_o) = true := by decide

private lemma w2A_step :
    ∀ jw0 jw1 jw2 jw3 : Fin 3, reach1Tbl (enc4 jw0 jw1 jw2 jw3) = true →
    ∀ mL0 r0 : Fin 3, vtxOk12 jw0 mL0 r0 = true →
    ∀ g0R : Fin 27, tyTbl (enc3 mL0 jw1 jw2) g0R = true →
    w2ATbl (enc2 jw3 r0) g0R = true := by decide

private lemma w2B_step :
    ∀ jw3 r0 mR0 p0_0 p0_1 : Fin 3, w2ATbl (enc2 jw3 r0) (enc3 mR0 p0_0 p0_1) = true →
    ∀ r4 mL1 : Fin 3, vtxOk21 r4 mR0 mL1 = true →
    ∀ g1R : Fin 27, tyTbl (enc3 mL1 p0_0 p0_1) g1R = true →
    w2BTbl (enc3 jw3 r0 r4) g1R = true := by decide

private lemma w2C_step :
    ∀ jw3 r0 r4 mR1 p1_0 p1_1 : Fin 3, w2BTbl (enc3 jw3 r0 r4) (enc3 mR1 p1_0 p1_1) = true →
    ∀ mL2 jw3_o : Fin 3, vtxOk12 mR1 mL2 jw3_o = true →
    ∀ g2R : Fin 27, tyTbl (enc3 mL2 p1_0 p1_1) g2R = true →
    w2CTbl (enc4 jw3 r0 r4 jw3_o) g2R = true := by decide

private lemma w2D_step :
    ∀ jw3 r0 r4 jw3_o mR2 p2_0 p2_1 : Fin 3,
      w2CTbl (enc4 jw3 r0 r4 jw3_o) (enc3 mR2 p2_0 p2_1) = true →
    ∀ mL3 r1 : Fin 3, vtxOk12 mR2 mL3 r1 = true →
    ∀ r2 : Fin 3, vtxOk21 r1 jw3 r2 = true →
    ∀ g3R : Fin 27, tyTbl (enc3 mL3 p2_0 p2_1) g3R = true →
    w2DTbl (enc4 r0 r2 r4 jw3_o) g3R = true := by decide

private lemma w2E_step :
    ∀ r0 r2 r4 jw3_o mR3 p3_0 p3_1 : Fin 3,
      w2DTbl (enc4 r0 r2 r4 jw3_o) (enc3 mR3 p3_0 p3_1) = true →
    ∀ mL4 : Fin 3, vtxOk21 r0 mR3 mL4 = true →
    ∀ g4R : Fin 27, tyTbl (enc3 mL4 p3_0 p3_1) g4R = true →
    w2ETbl (enc3 r2 r4 jw3_o) g4R = true := by decide

private lemma w2F_unsat :
    ∀ r2 r4 jw3_o mR4 p4_0 p4_1 : Fin 3,
      w2ETbl (enc3 r2 r4 jw3_o) (enc3 mR4 p4_0 p4_1) = true →
    ∀ mL5 r3 : Fin 3, vtxOk12 mR4 mL5 r3 = true →
    vtxOk21 r2 r3 r4 = true →
    ∀ jw0_o jw1_o jw2_o : Fin 3, tyTbl (enc3 mL5 p4_0 p4_1) (enc3 jw0_o jw1_o jw2_o) = true →
    False := by decide

/-! ### Connecting Oriented Edge States on `cycSixFlowSnark b` to the Wavefront Tables -/

private def inSt {V E : Type} [DecidableEq E]
    (G : OrientedGraph V E) (F : Finset E) (col : V → Bool) (e : E) : Fin 3 :=
  if e ∈ F then (if col (G.dst e) then 1 else 2) else 0

private def outSt {V E : Type} [DecidableEq E]
    (G : OrientedGraph V E) (F : Finset E) (col : V → Bool) (e : E) : Fin 3 :=
  if e ∈ F then (if col (G.src e) then 2 else 1) else 0

private lemma outSt_eq_inSt_of_internal {V E : Type} [DecidableEq E]
    {G : OrientedGraph V E} {F : Finset E} {W : Finset V} {col : V → Bool}
    (hprop : ∀ e ∈ F, G.src e ∈ W → G.dst e ∈ W → col (G.src e) ≠ col (G.dst e))
    {e : E} (hs : G.src e ∈ W) (hd : G.dst e ∈ W) :
    outSt G F col e = inSt G F col e := by
  by_cases he : e ∈ F
  · have hne := hprop e he hs hd
    simp only [outSt, inSt, he, ↓reduceIte]
    cases hcs : col (G.src e) <;> cases hcd : col (G.dst e)
    · exact False.elim (hne (hcs.trans hcd.symm))
    · rfl
    · rfl
    · exact False.elim (hne (hcs.trans hcd.symm))
  · simp [outSt, inSt, he]

private lemma card_triple_inter_eq_b2nat {E : Type} [DecidableEq E]
    (F : Finset E) {e₁ e₂ e₃ : E}
    (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h23 : e₂ ≠ e₃) :
    (({e₁, e₂, e₃} : Finset E) ∩ F).card =
    b2nat (decide (e₁ ∈ F)) + b2nat (decide (e₂ ∈ F)) + b2nat (decide (e₃ ∈ F)) := by
  have heq : ({e₁, e₂, e₃} : Finset E) ∩ F =
      ({e₁, e₂, e₃} : Finset E).filter (fun e => e ∈ F) := by
    apply Finset.ext; intro e; simp
  have hnot1 : e₁ ∉ ({e₂, e₃} : Finset E) := by simp [h12, h13]
  rw [heq, Finset.card_filter, Finset.sum_insert hnot1, Finset.sum_pair h23]
  by_cases m1 : e₁ ∈ F <;> by_cases m2 : e₂ ∈ F <;> by_cases m3 : e₃ ∈ F <;>
    simp [m1, m2, m3, b2nat]

private lemma inSt_eq_mkIn {V E : Type} [DecidableEq E]
    (G : OrientedGraph V E) (F : Finset E) (col : V → Bool) {e : E} {w : V}
    (hd : G.dst e = w) :
    inSt G F col e = mkIn (col w) (decide (e ∈ F)) := by
  by_cases he : e ∈ F <;> simp [inSt, mkIn, he, hd]

private lemma outSt_eq_mkOut {V E : Type} [DecidableEq E]
    (G : OrientedGraph V E) (F : Finset E) (col : V → Bool) {e : E} {w : V}
    (hs : G.src e = w) :
    outSt G F col e = mkOut (col w) (decide (e ∈ F)) := by
  by_cases he : e ∈ F <;> simp [outSt, mkOut, he, hs]

private lemma vtxOk12_of_deg2 {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} {F : Finset E} (col : V → Bool) {w : V}
    (hdeg : (incidentEdges G w ∩ F).card = 2)
    {e₁ e₂ e₃ : E}
    (hinc : incidentEdges G w = {e₁, e₂, e₃})
    (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h23 : e₂ ≠ e₃)
    (hd1 : G.dst e₁ = w) (hs2 : G.src e₂ = w) (hs3 : G.src e₃ = w) :
    vtxOk12 (inSt G F col e₁) (outSt G F col e₂) (outSt G F col e₃) = true := by
  rw [hinc, card_triple_inter_eq_b2nat F h12 h13 h23] at hdeg
  rw [vtxOk12, decide_eq_true_eq]
  exact ⟨col w, decide (e₁ ∈ F), decide (e₂ ∈ F), decide (e₃ ∈ F), hdeg,
    inSt_eq_mkIn G F col hd1, outSt_eq_mkOut G F col hs2, outSt_eq_mkOut G F col hs3⟩

private lemma vtxOk21_of_deg2 {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} {F : Finset E} (col : V → Bool) {w : V}
    (hdeg : (incidentEdges G w ∩ F).card = 2)
    {e₁ e₂ e₃ : E}
    (hinc : incidentEdges G w = {e₁, e₂, e₃})
    (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h23 : e₂ ≠ e₃)
    (hd1 : G.dst e₁ = w) (hd2 : G.dst e₂ = w) (hs3 : G.src e₃ = w) :
    vtxOk21 (inSt G F col e₁) (inSt G F col e₂) (outSt G F col e₃) = true := by
  rw [hinc, card_triple_inter_eq_b2nat F h12 h13 h23] at hdeg
  rw [vtxOk21, decide_eq_true_eq]
  exact ⟨col w, decide (e₁ ∈ F), decide (e₂ ∈ F), decide (e₃ ∈ F), hdeg,
    inSt_eq_mkIn G F col hd1, inSt_eq_mkIn G F col hd2, outSt_eq_mkOut G F col hs3⟩

private lemma vtxOk03_of_deg2 {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} {F : Finset E} (col : V → Bool) {w : V}
    (hdeg : (incidentEdges G w ∩ F).card = 2)
    {e₁ e₂ e₃ : E}
    (hinc : incidentEdges G w = {e₁, e₂, e₃})
    (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h23 : e₂ ≠ e₃)
    (hs1 : G.src e₁ = w) (hs2 : G.src e₂ = w) (hs3 : G.src e₃ = w) :
    vtxOk03 (outSt G F col e₁) (outSt G F col e₂) (outSt G F col e₃) = true := by
  rw [hinc, card_triple_inter_eq_b2nat F h12 h13 h23] at hdeg
  rw [vtxOk03, decide_eq_true_eq]
  exact ⟨col w, decide (e₁ ∈ F), decide (e₂ ∈ F), decide (e₃ ∈ F), hdeg,
    outSt_eq_mkOut G F col hs1, outSt_eq_mkOut G F col hs2, outSt_eq_mkOut G F col hs3⟩

private lemma vtxOk30_of_deg2 {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} {F : Finset E} (col : V → Bool) {w : V}
    (hdeg : (incidentEdges G w ∩ F).card = 2)
    {e₁ e₂ e₃ : E}
    (hinc : incidentEdges G w = {e₁, e₂, e₃})
    (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h23 : e₂ ≠ e₃)
    (hd1 : G.dst e₁ = w) (hd2 : G.dst e₂ = w) (hd3 : G.dst e₃ = w) :
    vtxOk30 (inSt G F col e₁) (inSt G F col e₂) (inSt G F col e₃) = true := by
  rw [hinc, card_triple_inter_eq_b2nat F h12 h13 h23] at hdeg
  rw [vtxOk30, decide_eq_true_eq]
  exact ⟨col w, decide (e₁ ∈ F), decide (e₂ ∈ F), decide (e₃ ∈ F), hdeg,
    inSt_eq_mkIn G F col hd1, inSt_eq_mkIn G F col hd2, inSt_eq_mkIn G F col hd3⟩

private lemma tyTbl_of_gad_subset {b : ℕ} {F : Finset (CycSnarkE b)}
    (hF : IsTwoFactor (cycSixFlowSnark b) F)
    {W : Finset (CycSnarkV b)} {col : CycSnarkV b → Bool}
    (hprop : ∀ e ∈ F, (cycSixFlowSnark b).src e ∈ W → (cycSixFlowSnark b).dst e ∈ W →
      col ((cycSixFlowSnark b).src e) ≠ col ((cycSixFlowSnark b).dst e))
    (k : CycEdge b) (hk : ∀ u : Fin 18, CycSnarkV.gad k u ∈ W) :
    tyTbl
      (enc3 (inSt (cycSixFlowSnark b) F col (.mainL k))
            (inSt (cycSixFlowSnark b) F col (.pass (cycPrev b k) 0))
            (inSt (cycSixFlowSnark b) F col (.pass (cycPrev b k) 1)))
      (enc3 (outSt (cycSixFlowSnark b) F col (.mainR k))
            (outSt (cycSixFlowSnark b) F col (.pass k 0))
            (outSt (cycSixFlowSnark b) F col (.pass k 1))) = true := by
  let G := cycSixFlowSnark b
  let y : Fin 24 → Fin 3 := fun e => inSt G F col (.yInt k e)
  have hy_out : ∀ e : Fin 24, outSt G F col (.yInt k e) = y e := fun e =>
    outSt_eq_inSt_of_internal hprop (hk (ySrc e)) (hk (yDst e))
  have hinc_gad : ∀ u : Fin 18,
      incidentEdges G (.gad k u) = cycSnarkInEdges b (.gad k u) ∪ cycSnarkOutEdges b (.gad k u) :=
    fun u => incidentEdges_cycSixFlowSnark_eq b (.gad k u)
  have hu0 : vtxOk12 (inSt G F col (.mainL k)) (y 0) (y 1) = true := by
    rw [← hy_out 0, ← hy_out 1]
    exact vtxOk12_of_deg2 col (hF (.gad k 0))
      (by rw [hinc_gad 0]; apply Finset.ext; intro x; simp [cycSnarkInEdges, cycSnarkOutEdges]; try tauto) (by simp) (by simp) (by simp) rfl rfl rfl
  have hu1 : vtxOk21 (y 0) (y 23) (outSt G F col (.pass k 1)) = true :=
    vtxOk21_of_deg2 col (hF (.gad k 1))
      (by rw [hinc_gad 1]; apply Finset.ext; intro x; simp [cycSnarkInEdges, cycSnarkOutEdges]) (by simp) (by simp) (by simp) rfl rfl rfl
  have hu2 : vtxOk21 (y 1) (y 22) (y 2) = true := by
    rw [← hy_out 2]
    exact vtxOk21_of_deg2 col (hF (.gad k 2))
      (by rw [hinc_gad 2]; apply Finset.ext; intro x; simp [cycSnarkInEdges, cycSnarkOutEdges]) (by simp) (by simp) (by simp) rfl rfl rfl
  have hu3 : vtxOk03 (y 3) (y 4) (outSt G F col (.mainR k)) = true := by
    rw [← hy_out 3, ← hy_out 4]
    exact vtxOk03_of_deg2 col (hF (.gad k 3))
      (by rw [hinc_gad 3]; apply Finset.ext; intro x; simp [cycSnarkInEdges, cycSnarkOutEdges]) (by simp) (by simp) (by simp) rfl rfl rfl
  have hu4 : vtxOk21 (y 3) (inSt G F col (.pass (cycPrev b k) 0)) (y 5) = true := by
    rw [← hy_out 5]
    exact vtxOk21_of_deg2 col (hF (.gad k 4))
      (by rw [hinc_gad 4]; apply Finset.ext; intro x; simp [cycSnarkInEdges, cycSnarkOutEdges]) (by simp) (by simp) (by simp)
      rfl (by simp [cycSixFlowSnark, cycNext_cycPrev, yLeftPass]) rfl
  have hu5 : vtxOk21 (y 2) (y 4) (y 6) = true := by
    rw [← hy_out 6]
    exact vtxOk21_of_deg2 col (hF (.gad k 5))
      (by rw [hinc_gad 5]; apply Finset.ext; intro x; simp [cycSnarkInEdges, cycSnarkOutEdges]) (by simp) (by simp) (by simp) rfl rfl rfl
  have hu6 : vtxOk03 (y 7) (y 8) (y 9) = true := by
    rw [← hy_out 7, ← hy_out 8, ← hy_out 9]
    exact vtxOk03_of_deg2 col (hF (.gad k 6))
      (by rw [hinc_gad 6]; apply Finset.ext; intro x; simp [cycSnarkInEdges, cycSnarkOutEdges]) (by simp) (by simp) (by simp) rfl rfl rfl
  have hu7 : vtxOk21 (y 5) (y 7) (y 10) = true := by
    rw [← hy_out 10]
    exact vtxOk21_of_deg2 col (hF (.gad k 7))
      (by rw [hinc_gad 7]; apply Finset.ext; intro x; simp [cycSnarkInEdges, cycSnarkOutEdges]) (by simp) (by simp) (by simp) rfl rfl rfl
  have hu8 : vtxOk12 (y 8) (y 11) (outSt G F col (.pass k 0)) = true := by
    rw [← hy_out 11]
    exact vtxOk12_of_deg2 col (hF (.gad k 8))
      (by rw [hinc_gad 8]; apply Finset.ext; intro x; simp [cycSnarkInEdges, cycSnarkOutEdges]; try tauto) (by simp) (by simp) (by simp) rfl rfl rfl
  have hu9 : vtxOk21 (y 6) (y 9) (y 12) = true := by
    rw [← hy_out 12]
    exact vtxOk21_of_deg2 col (hF (.gad k 9))
      (by rw [hinc_gad 9]; apply Finset.ext; intro x; simp [cycSnarkInEdges, cycSnarkOutEdges]) (by simp) (by simp) (by simp) rfl rfl rfl
  have hu10 : vtxOk03 (y 13) (y 14) (y 15) = true := by
    rw [← hy_out 13, ← hy_out 14, ← hy_out 15]
    exact vtxOk03_of_deg2 col (hF (.gad k 10))
      (by rw [hinc_gad 10]; apply Finset.ext; intro x; simp [cycSnarkInEdges, cycSnarkOutEdges]) (by simp) (by simp) (by simp) rfl rfl rfl
  have hu11 : vtxOk21 (y 10) (y 13) (y 16) = true := by
    rw [← hy_out 16]
    exact vtxOk21_of_deg2 col (hF (.gad k 11))
      (by rw [hinc_gad 11]; apply Finset.ext; intro x; simp [cycSnarkInEdges, cycSnarkOutEdges]) (by simp) (by simp) (by simp) rfl rfl rfl
  have hu12 : vtxOk21 (y 11) (y 14) (y 17) = true := by
    rw [← hy_out 17]
    exact vtxOk21_of_deg2 col (hF (.gad k 12))
      (by rw [hinc_gad 12]; apply Finset.ext; intro x; simp [cycSnarkInEdges, cycSnarkOutEdges]) (by simp) (by simp) (by simp) rfl rfl rfl
  have hu13 : vtxOk21 (y 12) (y 15) (y 18) = true := by
    rw [← hy_out 18]
    exact vtxOk21_of_deg2 col (hF (.gad k 13))
      (by rw [hinc_gad 13]; apply Finset.ext; intro x; simp [cycSnarkInEdges, cycSnarkOutEdges]) (by simp) (by simp) (by simp) rfl rfl rfl
  have hu14 : vtxOk03 (y 19) (y 20) (y 21) = true := by
    rw [← hy_out 19, ← hy_out 20, ← hy_out 21]
    exact vtxOk03_of_deg2 col (hF (.gad k 14))
      (by rw [hinc_gad 14]; apply Finset.ext; intro x; simp [cycSnarkInEdges, cycSnarkOutEdges]) (by simp) (by simp) (by simp) rfl rfl rfl
  have hu15 : vtxOk30 (y 16) (y 19) (inSt G F col (.pass (cycPrev b k) 1)) = true :=
    vtxOk30_of_deg2 col (hF (.gad k 15))
      (by rw [hinc_gad 15]; apply Finset.ext; intro x; simp [cycSnarkInEdges, cycSnarkOutEdges]) (by simp) (by simp) (by simp)
      rfl rfl (by simp [cycSixFlowSnark, cycNext_cycPrev, yLeftPass])
  have hu16 : vtxOk21 (y 17) (y 20) (y 22) = true := by
    rw [← hy_out 22]
    exact vtxOk21_of_deg2 col (hF (.gad k 16))
      (by rw [hinc_gad 16]; apply Finset.ext; intro x; simp [cycSnarkInEdges, cycSnarkOutEdges]) (by simp) (by simp) (by simp) rfl rfl rfl
  have hu17 : vtxOk21 (y 18) (y 21) (y 23) = true := by
    rw [← hy_out 23]
    exact vtxOk21_of_deg2 col (hF (.gad k 17))
      (by rw [hinc_gad 17]; apply Finset.ext; intro x; simp [cycSnarkInEdges, cycSnarkOutEdges]) (by simp) (by simp) (by simp) rfl rfl rfl
  have hp0 := p0_step _ _ _ hu0 _ _ hu1 _ _ hu2
  have hp1 := p1_step _ _ _ hu3 _ _ hu4 _ _ hu5
  have hp2 := p2_step _ _ _ hu6 _ _ hu7 _ _ hu8 _ _ hu9
  have hp3 := p3_step _ _ _ hu10 _ _ hu11 _ _ hu12 _ _ hu13
  have hp4 := p4_step _ _ _ hu14 _ _ hu15 _ _ hu16 _ _ hu17
  have hp23 := p23_step _ _ hp2 _ hp3
  have hp234 := p234_step _ _ hp23 _ hp4
  have hp1234 := p1234_step _ _ _ _ _ hp1 _ _ hp234
  exact ty_step _ _ _ _ _ hp0 _ _ _ _ hp1234

private def blockInState {b : ℕ} (F : Finset (CycSnarkE b)) (col : CycSnarkV b → Bool)
    (c : Fin 3) (i : Fin b) : Fin 81 :=
  let G := cycSixFlowSnark b
  enc4 (inSt G F col (juncWire b c i.castSucc 0))
       (inSt G F col (juncWire b c i.castSucc 1))
       (inSt G F col (juncWire b c i.castSucc 2))
       (inSt G F col (juncWire b c i.castSucc 3))

private def blockOutState {b : ℕ} (F : Finset (CycSnarkE b)) (col : CycSnarkV b → Bool)
    (c : Fin 3) (i : Fin b) : Fin 81 :=
  let G := cycSixFlowSnark b
  enc4 (outSt G F col (juncWire b c i.succ 0))
       (outSt G F col (juncWire b c i.succ 1))
       (outSt G F col (juncWire b c i.succ 2))
       (outSt G F col (juncWire b c i.succ 3))

private lemma isOddState81_enc4_iff :
    ∀ a b c d : Fin 3,
      isOddState81 (enc4 a b c d) = true ↔
      (((if a ≠ 0 then 1 else 0) + (if b ≠ 0 then 1 else 0) +
        (if c ≠ 0 then 1 else 0) + (if d ≠ 0 then 1 else 0) : ℕ) : ZMod 2) = 1 := by
  decide

private lemma inSt_ne_zero_iff {V E : Type} [DecidableEq E]
    (G : OrientedGraph V E) (F : Finset E) (col : V → Bool) (e : E) :
    inSt G F col e ≠ 0 ↔ e ∈ F := by
  by_cases he : e ∈ F <;> cases hcol : col (G.dst e) <;> simp [inSt, he, hcol]

private lemma isOddState81_blockInState_of_odd_wireCount {b : ℕ}
    {F : Finset (CycSnarkE b)} (col : CycSnarkV b → Bool)
    (c : Fin 3) (i : Fin b)
    (hodd : ((cycWireCount F c i.castSucc : ℕ) : ZMod 2) = 1) :
    isOddState81 (blockInState F col c i) = true := by
  rw [blockInState, isOddState81_enc4_iff]
  simp only [inSt_ne_zero_iff]
  exact hodd

private lemma block_local_constraints {b : ℕ} {F : Finset (CycSnarkE b)}
    (hF : IsTwoFactor (cycSixFlowSnark b) F)
    {W : Finset (CycSnarkV b)} {col : CycSnarkV b → Bool}
    (hprop : ∀ e ∈ F, (cycSixFlowSnark b).src e ∈ W → (cycSixFlowSnark b).dst e ∈ W →
      col ((cycSixFlowSnark b).src e) ≠ col ((cycSixFlowSnark b).dst e))
    (c : Fin 3) (i : Fin b)
    (hsub : blockUnitVerts b c i ⊆ W) :
    ∃ (mL0 mL1 mL2 mL3 mL4 mL5 r0 r1 r2 r3 r4 : Fin 3)
      (mR0 p0_0 p0_1 mR1 p1_0 p1_1 mR2 p2_0 p2_1 mR3 p3_0 p3_1 mR4 p4_0 p4_1 : Fin 3),
      let G := cycSixFlowSnark b
      let jw0 := inSt G F col (juncWire b c i.castSucc 0)
      let jw1 := inSt G F col (juncWire b c i.castSucc 1)
      let jw2 := inSt G F col (juncWire b c i.castSucc 2)
      let jw3 := inSt G F col (juncWire b c i.castSucc 3)
      let jw0_o := outSt G F col (juncWire b c i.succ 0)
      let jw1_o := outSt G F col (juncWire b c i.succ 1)
      let jw2_o := outSt G F col (juncWire b c i.succ 2)
      let jw3_o := outSt G F col (juncWire b c i.succ 3)
      vtxOk12 jw0 mL0 r0 = true ∧
      tyTbl (enc3 mL0 jw1 jw2) (enc3 mR0 p0_0 p0_1) = true ∧
      vtxOk21 r4 mR0 mL1 = true ∧
      tyTbl (enc3 mL1 p0_0 p0_1) (enc3 mR1 p1_0 p1_1) = true ∧
      vtxOk12 mR1 mL2 jw3_o = true ∧
      tyTbl (enc3 mL2 p1_0 p1_1) (enc3 mR2 p2_0 p2_1) = true ∧
      vtxOk12 mR2 mL3 r1 = true ∧
      vtxOk21 r1 jw3 r2 = true ∧
      tyTbl (enc3 mL3 p2_0 p2_1) (enc3 mR3 p3_0 p3_1) = true ∧
      vtxOk21 r0 mR3 mL4 = true ∧
      tyTbl (enc3 mL4 p3_0 p3_1) (enc3 mR4 p4_0 p4_1) = true ∧
      vtxOk12 mR4 mL5 r3 = true ∧
      vtxOk21 r2 r3 r4 = true ∧
      tyTbl (enc3 mL5 p4_0 p4_1) (enc3 jw0_o jw1_o jw2_o) = true := by
  let G := cycSixFlowSnark b
  have hbv : ∀ v : Fin 8, CycSnarkV.base (.block c i v) ∈ W := fun v =>
    hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [isBlockUnitVert]⟩)
  have hgv : ∀ (s : Fin 6) (u : Fin 18), CycSnarkV.gad (.bStep c i s) u ∈ W := fun s u =>
    hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [isBlockUnitVert, isBlockStep]⟩)
  have hmL_eq : ∀ s : Fin 6,
      outSt G F col (.mainL (.bStep c i s)) = inSt G F col (.mainL (.bStep c i s)) :=
    fun s => outSt_eq_inSt_of_internal hprop (hbv (xCycVert s)) (hgv s 0)
  have hbRem_eq : ∀ r : Fin 5,
      outSt G F col (.rem (.bRem c i r)) = inSt G F col (.rem (.bRem c i r)) :=
    fun r => outSt_eq_inSt_of_internal hprop (hbv (bRemSrc r)) (hbv (bRemDst r))
  have hmR_eq : ∀ (s : Fin 6) (hs : (s : ℕ) < 5),
      outSt G F col (.mainR (.bStep c i s)) = inSt G F col (.mainR (.bStep c i s)) := by
    intro s hs
    refine outSt_eq_inSt_of_internal hprop (hgv s 3) ?_
    simpa [G, cycSixFlowSnark, cycNext, hs, cycStart] using hbv (xCycVert ⟨(s : ℕ) + 1, by omega⟩)
  have hpass_eq : ∀ (s : Fin 6) (hs : (s : ℕ) < 5) (t : Fin 2),
      outSt G F col (.pass (.bStep c i s) t) = inSt G F col (.pass (.bStep c i s) t) := by
    intro s hs t
    refine outSt_eq_inSt_of_internal hprop (hgv s (yRightPass t)) ?_
    simpa [G, cycSixFlowSnark, cycNext, hs] using hgv ⟨(s : ℕ) + 1, by omega⟩ (yLeftPass t)
  have hinc_b : ∀ v : Fin 8,
      incidentEdges G (.base (.block c i v)) =
      cycSnarkInEdges b (.base (.block c i v)) ∪ cycSnarkOutEdges b (.base (.block c i v)) :=
    fun v => incidentEdges_cycSixFlowSnark_eq b (.base (.block c i v))
  refine ⟨inSt G F col (.mainL (.bStep c i 0)),
    inSt G F col (.mainL (.bStep c i 1)),
    inSt G F col (.mainL (.bStep c i 2)),
    inSt G F col (.mainL (.bStep c i 3)),
    inSt G F col (.mainL (.bStep c i 4)),
    inSt G F col (.mainL (.bStep c i 5)),
    inSt G F col (.rem (.bRem c i 0)),
    inSt G F col (.rem (.bRem c i 1)),
    inSt G F col (.rem (.bRem c i 2)),
    inSt G F col (.rem (.bRem c i 3)),
    inSt G F col (.rem (.bRem c i 4)),
    inSt G F col (.mainR (.bStep c i 0)),
    inSt G F col (.pass (.bStep c i 0) 0),
    inSt G F col (.pass (.bStep c i 0) 1),
    inSt G F col (.mainR (.bStep c i 1)),
    inSt G F col (.pass (.bStep c i 1) 0),
    inSt G F col (.pass (.bStep c i 1) 1),
    inSt G F col (.mainR (.bStep c i 2)),
    inSt G F col (.pass (.bStep c i 2) 0),
    inSt G F col (.pass (.bStep c i 2) 1),
    inSt G F col (.mainR (.bStep c i 3)),
    inSt G F col (.pass (.bStep c i 3) 0),
    inSt G F col (.pass (.bStep c i 3) 1),
    inSt G F col (.mainR (.bStep c i 4)),
    inSt G F col (.pass (.bStep c i 4) 0),
    inSt G F col (.pass (.bStep c i 4) 1), ?_⟩
  have hv0 : vtxOk12 (inSt G F col (juncWire b c i.castSucc 0))
      (inSt G F col (.mainL (.bStep c i 0))) (inSt G F col (.rem (.bRem c i 0))) = true := by
    rw [← hmL_eq 0, ← hbRem_eq 0]
    exact vtxOk12_of_deg2 col (hF (.base (.block c i 0)))
      (by rw [hinc_b 0]; apply Finset.ext; intro x
          simp [cycSnarkInEdges, cycSnarkOutEdges, juncWire, juncStep_castSucc]; try tauto)
      (by simp [juncWire]) (by simp [juncWire]) (by simp)
      (by simp [cycSixFlowSnark, juncWire, juncStep_castSucc, cycNext_cycPrev, cycStart, xCycVert])
      rfl rfl
  have hg0 : tyTbl
      (enc3 (inSt G F col (.mainL (.bStep c i 0)))
            (inSt G F col (juncWire b c i.castSucc 1))
            (inSt G F col (juncWire b c i.castSucc 2)))
      (enc3 (inSt G F col (.mainR (.bStep c i 0)))
            (inSt G F col (.pass (.bStep c i 0) 0))
            (inSt G F col (.pass (.bStep c i 0) 1))) = true := by
    rw [← hmR_eq 0 (by decide), ← hpass_eq 0 (by decide) 0, ← hpass_eq 0 (by decide) 1]
    simpa [G, juncWire, juncStep_castSucc] using tyTbl_of_gad_subset hF hprop (.bStep c i 0) (hgv 0)
  have hv4 : vtxOk21 (inSt G F col (.rem (.bRem c i 4)))
      (inSt G F col (.mainR (.bStep c i 0))) (inSt G F col (.mainL (.bStep c i 1))) = true := by
    rw [← hmL_eq 1]
    exact vtxOk21_of_deg2 col (hF (.base (.block c i 4)))
      (by rw [hinc_b 4]; apply Finset.ext; intro x; simp [cycSnarkInEdges, cycSnarkOutEdges])
      (by simp) (by simp) (by simp)
      rfl (by simp [cycSixFlowSnark, cycNext, cycStart, xCycVert]) rfl
  have hg1 : tyTbl
      (enc3 (inSt G F col (.mainL (.bStep c i 1)))
            (inSt G F col (.pass (.bStep c i 0) 0))
            (inSt G F col (.pass (.bStep c i 0) 1)))
      (enc3 (inSt G F col (.mainR (.bStep c i 1)))
            (inSt G F col (.pass (.bStep c i 1) 0))
            (inSt G F col (.pass (.bStep c i 1) 1))) = true := by
    rw [← hmR_eq 1 (by decide), ← hpass_eq 1 (by decide) 0, ← hpass_eq 1 (by decide) 1]
    simpa [G, cycPrev] using tyTbl_of_gad_subset hF hprop (.bStep c i 1) (hgv 1)
  have hv6 : vtxOk12 (inSt G F col (.mainR (.bStep c i 1)))
      (inSt G F col (.mainL (.bStep c i 2)))
      (outSt G F col (juncWire b c i.succ 3)) = true := by
    rw [← hmL_eq 2]
    exact vtxOk12_of_deg2 col (hF (.base (.block c i 6)))
      (by rw [hinc_b 6]; apply Finset.ext; intro x
          simp [cycSnarkInEdges, cycSnarkOutEdges, juncWire]; try tauto)
      (by simp) (by simp [juncWire]) (by simp [juncWire])
      (by simp [cycSixFlowSnark, cycNext, cycStart, xCycVert]) rfl
      (by simp [cycSixFlowSnark, juncWire, remSrc, wireSrc, xRightTerm])
  have hg2 : tyTbl
      (enc3 (inSt G F col (.mainL (.bStep c i 2)))
            (inSt G F col (.pass (.bStep c i 1) 0))
            (inSt G F col (.pass (.bStep c i 1) 1)))
      (enc3 (inSt G F col (.mainR (.bStep c i 2)))
            (inSt G F col (.pass (.bStep c i 2) 0))
            (inSt G F col (.pass (.bStep c i 2) 1))) = true := by
    rw [← hmR_eq 2 (by decide), ← hpass_eq 2 (by decide) 0, ← hpass_eq 2 (by decide) 1]
    simpa [G, cycPrev] using tyTbl_of_gad_subset hF hprop (.bStep c i 2) (hgv 2)
  have hv2 : vtxOk12 (inSt G F col (.mainR (.bStep c i 2)))
      (inSt G F col (.mainL (.bStep c i 3))) (inSt G F col (.rem (.bRem c i 1))) = true := by
    rw [← hmL_eq 3, ← hbRem_eq 1]
    exact vtxOk12_of_deg2 col (hF (.base (.block c i 2)))
      (by rw [hinc_b 2]; apply Finset.ext; intro x; simp [cycSnarkInEdges, cycSnarkOutEdges]; try tauto)
      (by simp) (by simp) (by simp)
      (by simp [cycSixFlowSnark, cycNext, cycStart, xCycVert]) rfl rfl
  have hv3 : vtxOk21 (inSt G F col (.rem (.bRem c i 1)))
      (inSt G F col (juncWire b c i.castSucc 3))
      (inSt G F col (.rem (.bRem c i 2))) = true := by
    rw [← hbRem_eq 2]
    exact vtxOk21_of_deg2 col (hF (.base (.block c i 3)))
      (by rw [hinc_b 3]; apply Finset.ext; intro x
          simp [cycSnarkInEdges, cycSnarkOutEdges, juncWire])
      (by simp [juncWire]) (by simp) (by simp [juncWire])
      rfl (by simp [cycSixFlowSnark, juncWire, remDst, wireDst, xLeftTerm]) rfl
  have hg3 : tyTbl
      (enc3 (inSt G F col (.mainL (.bStep c i 3)))
            (inSt G F col (.pass (.bStep c i 2) 0))
            (inSt G F col (.pass (.bStep c i 2) 1)))
      (enc3 (inSt G F col (.mainR (.bStep c i 3)))
            (inSt G F col (.pass (.bStep c i 3) 0))
            (inSt G F col (.pass (.bStep c i 3) 1))) = true := by
    rw [← hmR_eq 3 (by decide), ← hpass_eq 3 (by decide) 0, ← hpass_eq 3 (by decide) 1]
    simpa [G, cycPrev] using tyTbl_of_gad_subset hF hprop (.bStep c i 3) (hgv 3)
  have hv1 : vtxOk21 (inSt G F col (.rem (.bRem c i 0)))
      (inSt G F col (.mainR (.bStep c i 3))) (inSt G F col (.mainL (.bStep c i 4))) = true := by
    rw [← hmL_eq 4]
    exact vtxOk21_of_deg2 col (hF (.base (.block c i 1)))
      (by rw [hinc_b 1]; apply Finset.ext; intro x; simp [cycSnarkInEdges, cycSnarkOutEdges])
      (by simp) (by simp) (by simp)
      rfl (by simp [cycSixFlowSnark, cycNext, cycStart, xCycVert]) rfl
  have hg4 : tyTbl
      (enc3 (inSt G F col (.mainL (.bStep c i 4)))
            (inSt G F col (.pass (.bStep c i 3) 0))
            (inSt G F col (.pass (.bStep c i 3) 1)))
      (enc3 (inSt G F col (.mainR (.bStep c i 4)))
            (inSt G F col (.pass (.bStep c i 4) 0))
            (inSt G F col (.pass (.bStep c i 4) 1))) = true := by
    rw [← hmR_eq 4 (by decide), ← hpass_eq 4 (by decide) 0, ← hpass_eq 4 (by decide) 1]
    simpa [G, cycPrev] using tyTbl_of_gad_subset hF hprop (.bStep c i 4) (hgv 4)
  have hv5 : vtxOk12 (inSt G F col (.mainR (.bStep c i 4)))
      (inSt G F col (.mainL (.bStep c i 5))) (inSt G F col (.rem (.bRem c i 3))) = true := by
    rw [← hmL_eq 5, ← hbRem_eq 3]
    exact vtxOk12_of_deg2 col (hF (.base (.block c i 5)))
      (by rw [hinc_b 5]; apply Finset.ext; intro x; simp [cycSnarkInEdges, cycSnarkOutEdges]; try tauto)
      (by simp) (by simp) (by simp)
      (by simp [cycSixFlowSnark, cycNext, cycStart, xCycVert]) rfl rfl
  have hv7 : vtxOk21 (inSt G F col (.rem (.bRem c i 2)))
      (inSt G F col (.rem (.bRem c i 3))) (inSt G F col (.rem (.bRem c i 4))) = true := by
    rw [← hbRem_eq 4]
    exact vtxOk21_of_deg2 col (hF (.base (.block c i 7)))
      (by rw [hinc_b 7]; apply Finset.ext; intro x; simp [cycSnarkInEdges, cycSnarkOutEdges])
      (by simp) (by simp) (by simp) rfl rfl rfl
  have hg5 : tyTbl
      (enc3 (inSt G F col (.mainL (.bStep c i 5)))
            (inSt G F col (.pass (.bStep c i 4) 0))
            (inSt G F col (.pass (.bStep c i 4) 1)))
      (enc3 (outSt G F col (juncWire b c i.succ 0))
            (outSt G F col (juncWire b c i.succ 1))
            (outSt G F col (juncWire b c i.succ 2))) = true := by
    simpa [G, juncWire, juncStep_succ, cycPrev] using
      tyTbl_of_gad_subset hF hprop (.bStep c i 5) (hgv 5)
  exact ⟨hv0, hg0, hv4, hg1, hv6, hg2, hv2, hv3, hg3, hv1, hg4, hv5, hv7, hg5⟩

private lemma blockOutState_eq_blockInState_of_adj {b : ℕ}
    {F : Finset (CycSnarkE b)} {W : Finset (CycSnarkV b)} {col : CycSnarkV b → Bool}
    (hprop : ∀ e ∈ F, (cycSixFlowSnark b).src e ∈ W → (cycSixFlowSnark b).dst e ∈ W →
      col ((cycSixFlowSnark b).src e) ≠ col ((cycSixFlowSnark b).dst e))
    (c : Fin 3) (i₀ i₁ : Fin b)
    (hsub₀ : blockUnitVerts b c i₀ ⊆ W)
    (hsub₁ : blockUnitVerts b c i₁ ⊆ W)
    (hadj : i₀.succ = i₁.castSucc) :
    blockOutState F col c i₀ = blockInState F col c i₁ := by
  let G := cycSixFlowSnark b
  have hbv₀ : ∀ v : Fin 8, CycSnarkV.base (.block c i₀ v) ∈ W := fun v =>
    hsub₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [isBlockUnitVert]⟩)
  have hgv₀ : ∀ u : Fin 18, CycSnarkV.gad (.bStep c i₀ 5) u ∈ W := fun u =>
    hsub₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [isBlockUnitVert, isBlockStep]⟩)
  have hbv₁ : ∀ v : Fin 8, CycSnarkV.base (.block c i₁ v) ∈ W := fun v =>
    hsub₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [isBlockUnitVert]⟩)
  have hgv₁ : ∀ u : Fin 18, CycSnarkV.gad (.bStep c i₁ 0) u ∈ W := fun u =>
    hsub₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [isBlockUnitVert, isBlockStep]⟩)
  have hnext5 : cycNext b (.bStep c i₀ 5) = .bStep c i₁ 0 := by
    have hi1 : (i₀ : ℕ) + 1 < b := by
      have hv := congrArg Fin.val hadj; dsimp at hv; have := i₁.isLt; omega
    have hi_eq : (⟨(i₀ : ℕ) + 1, hi1⟩ : Fin b) = i₁ := by
      apply Fin.ext; simpa using congrArg Fin.val hadj
    simp [cycNext, hi1, hi_eq]
  have hw0 : outSt G F col (juncWire b c i₀.succ 0) = inSt G F col (juncWire b c i₁.castSucc 0) := by
    rw [hadj]
    refine outSt_eq_inSt_of_internal hprop ?_ ?_
    · simpa [G, cycSixFlowSnark, juncWire, ← hadj, juncStep_succ] using hgv₀ 3
    · simpa [G, cycSixFlowSnark, juncWire, ← hadj, juncStep_succ, hnext5, cycStart, xCycVert]
        using hbv₁ 0
  have hw1 : outSt G F col (juncWire b c i₀.succ 1) = inSt G F col (juncWire b c i₁.castSucc 1) := by
    rw [hadj]
    refine outSt_eq_inSt_of_internal hprop ?_ ?_
    · simpa [G, cycSixFlowSnark, juncWire, ← hadj, juncStep_succ, yRightPass] using hgv₀ 8
    · simpa [G, cycSixFlowSnark, juncWire, ← hadj, juncStep_succ, hnext5, yLeftPass]
        using hgv₁ 4
  have hw2 : outSt G F col (juncWire b c i₀.succ 2) = inSt G F col (juncWire b c i₁.castSucc 2) := by
    rw [hadj]
    refine outSt_eq_inSt_of_internal hprop ?_ ?_
    · simpa [G, cycSixFlowSnark, juncWire, ← hadj, juncStep_succ, yRightPass] using hgv₀ 1
    · simpa [G, cycSixFlowSnark, juncWire, ← hadj, juncStep_succ, hnext5, yLeftPass]
        using hgv₁ 15
  have hw3 : outSt G F col (juncWire b c i₀.succ 3) = inSt G F col (juncWire b c i₁.castSucc 3) := by
    rw [hadj]
    have hne0 : ((i₀.succ : Fin (b + 1)) : ℕ) ≠ 0 := Nat.succ_ne_zero _
    have hlt1 : (i₁.castSucc : ℕ) < b := i₁.isLt
    refine outSt_eq_inSt_of_internal hprop ?_ ?_
    · simpa [G, cycSixFlowSnark, juncWire, ← hadj, remSrc, wireSrc, hne0, xRightTerm]
        using hbv₀ 6
    · simpa [G, cycSixFlowSnark, juncWire, remDst, wireDst, hlt1, xLeftTerm]
        using hbv₁ 3
  dsimp [blockOutState, blockInState]; change enc4 (outSt G F col _) (outSt G F col _) (outSt G F col _) (outSt G F col _) = enc4 (inSt G F col _) (inSt G F col _) (inSt G F col _) (inSt G F col _); rw [hw0, hw1, hw2, hw3]

private lemma exists_odd_comp_in_doubleBlock {m : ℕ}
    {F : Finset (CycSnarkE (2 * m))} (hF : IsTwoFactor (cycSixFlowSnark (2 * m)) F)
    (c : Fin 3) (r : Fin m)
    (hodd_wire : ∀ j : Fin (2 * m + 1), ((cycWireCount F c j : ℕ) : ZMod 2) = 1) :
    let i₀ : Fin (2 * m) := ⟨2 * r.val, by omega⟩
    let i₁ : Fin (2 * m) := ⟨2 * r.val + 1, by omega⟩
    let W : Finset (CycSnarkV (2 * m)) :=
      blockUnitVerts (2 * m) c i₀ ∪ blockUnitVerts (2 * m) c i₁
    ∃ w ∈ W,
      Odd (compOf (cycSixFlowSnark (2 * m)) F w).card ∧
      compOf (cycSixFlowSnark (2 * m)) F w ⊆ W := by
  intro i₀ i₁ W
  by_contra hno
  have hno_odd : ∀ w ∈ W,
      compOf (cycSixFlowSnark (2 * m)) F w ⊆ W →
      ¬ Odd (compOf (cycSixFlowSnark (2 * m)) F w).card :=
    fun w hw hsub hodd => hno ⟨w, hw, hodd, hsub⟩
  rcases exists_properBoolColoring_on_subset (cycSixFlowSnark_loopless (2 * m)) hF hno_odd with
    ⟨col, hprop⟩
  have hinit : isOddState81 (blockInState F col c i₀) = true :=
    isOddState81_blockInState_of_odd_wireCount col c i₀ (hodd_wire i₀.castSucc)
  rcases block_local_constraints hF hprop c i₀ Finset.subset_union_left with
    ⟨mL0, mL1, mL2, mL3, mL4, mL5, r0, r1, r2, r3, r4,
     mR0, p0_0, p0_1, mR1, p1_0, p1_1, mR2, p2_0, p2_1,
     mR3, p3_0, p3_1, mR4, p4_0, p4_1,
     hv0, hg0, hv4, hg1, hv6, hg2, hv2, hv3, hg3, hv1, hg4, hv5, hv7, hg5⟩
  have h1A := w1A_step _ _ _ _ hinit _ _ hv0 _ hg0
  have h1B := w1B_step _ _ _ _ _ h1A _ _ hv4 _ hg1
  have h1C := w1C_step _ _ _ _ _ _ h1B _ _ hv6 _ hg2
  have h1D := w1D_step _ _ _ _ _ _ _ h1C _ _ hv2 _ hv3 _ hg3
  have h1E := w1E_step _ _ _ _ _ _ _ h1D _ hv1 _ hg4
  have hreach1 : reach1Tbl (blockOutState F col c i₀) = true :=
    w1F_step _ _ _ _ _ _ h1E _ _ hv5 hv7 _ _ _ hg5
  have hadj : i₀.succ = i₁.castSucc := by apply Fin.ext; dsimp [i₀, i₁]
  rw [blockOutState_eq_blockInState_of_adj hprop c i₀ i₁
      Finset.subset_union_left Finset.subset_union_right hadj] at hreach1
  rcases block_local_constraints hF hprop c i₁ Finset.subset_union_right with
    ⟨mL0', mL1', mL2', mL3', mL4', mL5', r0', r1', r2', r3', r4',
     mR0', p0_0', p0_1', mR1', p1_0', p1_1', mR2', p2_0', p2_1',
     mR3', p3_0', p3_1', mR4', p4_0', p4_1',
     hv0', hg0', hv4', hg1', hv6', hg2', hv2', hv3', hg3', hv1', hg4', hv5', hv7', hg5'⟩
  have h2A := w2A_step _ _ _ _ hreach1 _ _ hv0' _ hg0'
  have h2B := w2B_step _ _ _ _ _ h2A _ _ hv4' _ hg1'
  have h2C := w2C_step _ _ _ _ _ _ h2B _ _ hv6' _ hg2'
  have h2D := w2D_step _ _ _ _ _ _ _ h2C _ _ hv2' _ hv3' _ hg3'
  have h2E := w2E_step _ _ _ _ _ _ _ h2D _ hv1' _ hg4'
  exact w2F_unsat _ _ _ _ _ _ h2E _ _ hv5' hv7' _ _ _ hg5'

/-! ### Part 4: Unbounded Oddness, Exact `r_f = 3`, `5`-Flows, and Mazzuoccolo–Steffen Separation -/

private lemma disjoint_blockUnitVerts_of_ne (b : ℕ) (c : Fin 3) {i₁ i₂ : Fin b}
    (hne : i₁ ≠ i₂) :
    Disjoint (blockUnitVerts b c i₁) (blockUnitVerts b c i₂) := by
  rw [Finset.disjoint_left]
  intro w h1 h2
  rw [blockUnitVerts, Finset.mem_filter] at h1 h2
  cases w with
  | base bw =>
    cases bw with
    | hub => simp [isBlockUnitVert] at h1
    | corner _ _ => simp [isBlockUnitVert] at h1
    | block c' i' _ =>
      simp only [isBlockUnitVert, decide_eq_true_eq] at h1 h2
      exact hne (h1.2.2.symm.trans h2.2.2)
  | gad k _ =>
    cases k with
    | cStep _ _ => simp [isBlockUnitVert, isBlockStep] at h1
    | bStep c' i' _ =>
      simp only [isBlockUnitVert, isBlockStep, decide_eq_true_eq] at h1 h2
      exact hne (h1.2.2.symm.trans h2.2.2)

/-- **Unbounded Oddness Lower Bound on `cycSixFlowSnark (2 * m)`**:
every `2`-factor of `cycSixFlowSnark (2 * m)` (`m : ℕ`) has at least `m` odd connected components,
so `m ≤ oddness (cycSixFlowSnark (2 * m))`. -/
theorem cycSixFlowSnark_oddness_ge (m : ℕ) :
    m ≤ oddness (cycSixFlowSnark (2 * m)) := by
  refine le_oddness_of_forall_isTwoFactor (cycSixFlowSnark_exists_isTwoFactor (2 * m)) fun F hF => ?_
  rcases exists_arm_with_odd_cycWireCount hF with ⟨c, hodd_wire⟩
  let dblW : Fin m → Finset (CycSnarkV (2 * m)) := fun r =>
    blockUnitVerts (2 * m) c ⟨2 * r.val, by omega⟩ ∪
    blockUnitVerts (2 * m) c ⟨2 * r.val + 1, by omega⟩
  have hex : ∀ r : Fin m,
      ∃ w ∈ dblW r,
        Odd (compOf (cycSixFlowSnark (2 * m)) F w).card ∧
        compOf (cycSixFlowSnark (2 * m)) F w ⊆ dblW r :=
    fun r => exists_odd_comp_in_doubleBlock hF c r hodd_wire
  let seed : Fin m → CycSnarkV (2 * m) := fun r => Classical.choose (hex r)
  have hodd : ∀ r : Fin m, Odd (compOf (cycSixFlowSnark (2 * m)) F (seed r)).card :=
    fun r => (Classical.choose_spec (hex r)).2.1
  have hinj : ∀ r₁ r₂ : Fin m,
      compOf (cycSixFlowSnark (2 * m)) F (seed r₁) =
      compOf (cycSixFlowSnark (2 * m)) F (seed r₂) → r₁ = r₂ := by
    intro r₁ r₂ heq
    by_contra hne
    have hmem1 : seed r₁ ∈ dblW r₁ := (Classical.choose_spec (hex r₁)).1
    have hmem2 : seed r₁ ∈ dblW r₂ := by
      have hm : seed r₁ ∈ compOf (cycSixFlowSnark (2 * m)) F (seed r₂) := by
        rw [← heq]; exact mem_compOf_self _ _ _
      exact (Classical.choose_spec (hex r₂)).2.2 hm
    have hne00 : (⟨2 * r₁.val, by omega⟩ : Fin (2 * m)) ≠ ⟨2 * r₂.val, by omega⟩ := by
      intro h; apply hne; apply Fin.ext; have hv := congrArg Fin.val h; dsimp at hv; omega
    have hne01 : (⟨2 * r₁.val, by omega⟩ : Fin (2 * m)) ≠ ⟨2 * r₂.val + 1, by omega⟩ := by
      intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
    have hne10 : (⟨2 * r₁.val + 1, by omega⟩ : Fin (2 * m)) ≠ ⟨2 * r₂.val, by omega⟩ := by
      intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
    have hne11 : (⟨2 * r₁.val + 1, by omega⟩ : Fin (2 * m)) ≠ ⟨2 * r₂.val + 1, by omega⟩ := by
      intro h; apply hne; apply Fin.ext; have hv := congrArg Fin.val h; dsimp at hv; omega
    rcases Finset.mem_union.mp hmem1 with h1a | h1b <;>
    rcases Finset.mem_union.mp hmem2 with h2a | h2b
    · exact Finset.disjoint_left.mp (disjoint_blockUnitVerts_of_ne (2 * m) c hne00) h1a h2a
    · exact Finset.disjoint_left.mp (disjoint_blockUnitVerts_of_ne (2 * m) c hne01) h1a h2b
    · exact Finset.disjoint_left.mp (disjoint_blockUnitVerts_of_ne (2 * m) c hne10) h1b h2a
    · exact Finset.disjoint_left.mp (disjoint_blockUnitVerts_of_ne (2 * m) c hne11) h1b h2b
  have hle := card_le_oddComponentCount_of_inj (cycSixFlowSnark (2 * m)) F seed hodd hinj
  simpa [Fintype.card_fin] using hle

/-- **Nowhere-Zero Integer `5`-Flows on `cycSixFlowSnark b` (`b : ℕ`)**:
every member of the cyclically `6`-edge-connected hub-claw family `cycSixFlowSnark b` admits a
nowhere-zero integer `5`-flow, obtained directly from our unconditional hub-claw `5`-flow theorem
`hasNowhereZeroIntFlow_five_of_cyclicallySixConnected_hubClaw_intFourFlow`. -/
theorem cycSixFlowSnark_hasNowhereZeroIntFlow_five (b : ℕ) :
    HasNowhereZeroIntFlow (cycSixFlowSnark b) 5 := by
  rcases cycSixFlowSnark_exists_hubClaw_intFourFlow b with ⟨f, hf, hsub⟩
  exact hasNowhereZeroIntFlow_five_of_cyclicallySixConnected_hubClaw_intFourFlow
    (cycSixFlowSnark_isLooplessCubic b)
    (cycSixFlowSnark_isCyclicallySixEdgeConnected b)
    hf hsub

/-! ### Part 5: Exact Weak Oddness `weakOddness (cycSixFlowSnark b) = 4` for All `b ≥ 4` -/

private lemma k2_add_self (x : ZMod 2 × ZMod 2) : x + x = 0 := by
  rcases x with ⟨x₁, x₂⟩; fin_cases x₁ <;> fin_cases x₂ <;> rfl

private lemma k2_eq_of_add_zero {x y : ZMod 2 × ZMod 2} (h : x + y = 0) : x = y := by
  have := congrArg (fun z => z + y) h
  rw [add_assoc, k2_add_self, add_zero, zero_add] at this
  exact this

private lemma edgeEndpoints_zeroEdges_cycSnarkKleinFlow_subset (b : ℕ) :
    edgeEndpoints (cycSixFlowSnark b) (zeroEdges (cycSnarkKleinFlow b)) ⊆
      ({.base .hub, .base (.corner 0 8), .base (.corner 1 8), .base (.corner 2 8)} :
        Finset (CycSnarkV b)) := by
  intro w hw
  rw [mem_edgeEndpoints_iff] at hw
  rcases hw with ⟨e, he⟩
  rcases Finset.mem_inter.mp he with ⟨hinc, heZ⟩
  rw [zeroEdges_cycSnarkKleinFlow b, incidentEdges_cycSixFlowSnark_eq] at heZ
  simp only [cycSnarkInEdges, cycSnarkOutEdges, Finset.empty_union,
    Finset.mem_insert, Finset.mem_singleton] at heZ
  rcases (Finset.mem_filter.mp hinc).2 with hdst | hsrc
  · rcases heZ with rfl | rfl | rfl <;>
      (simp [cycSixFlowSnark, remDst] at hdst; subst hdst; simp)
  · rcases heZ with rfl | rfl | rfl <;>
      (simp [cycSixFlowSnark, remSrc] at hsrc; subst hsrc; simp)

/-- **Universal Weak Oddness Upper Bound `weakOddness (cycSixFlowSnark b) ≤ 4` (`b : ℕ`)**:
every member of `cycSixFlowSnark b` admits an even factor with at most `4` odd connected
components (`kempeEdges (cycSnarkKleinFlow b) (1, 0) (0, 1)`), so `weakOddness (cycSixFlowSnark b) ≤ 4`. -/
theorem cycSixFlowSnark_weakOddness_le_four (b : ℕ) :
    weakOddness (cycSixFlowSnark b) ≤ 4 := by
  let G := cycSixFlowSnark b
  let φ := cycSnarkKleinFlow b
  have hcubic := cycSixFlowSnark_isLooplessCubic b
  have hφ := cycSnarkKleinFlow_isCirculation b
  let a : ZMod 2 × ZMod 2 := (1, 0)
  let d : ZMod 2 × ZMod 2 := (0, 1)
  have ha : a ≠ 0 := by decide
  have hd : d ≠ 0 := by decide
  have had : a ≠ d := by decide
  let F := kempeEdges φ a d
  let F₁ := colorEdges φ a
  have hEven : IsEvenFactor G F := isEvenFactor_kempeEdges hcubic hφ ha hd had
  have hsub : F₁ ⊆ F := by
    intro e he
    simp only [F₁, F, colorEdges, kempeEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    exact Or.inl he
  let W₀ : Finset (CycSnarkV b) :=
    {.base .hub, .base (.corner 0 8), .base (.corner 1 8), .base (.corner 2 8)}
  have hW₀_le4 : W₀.card ≤ 4 := by
    refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    simp
  have hD_sub : edgeEndpoints G (zeroEdges φ) ⊆ W₀ :=
    edgeEndpoints_zeroEdges_cycSnarkKleinFlow_subset b
  have hhit : ∀ C ∈ factorComponents G F, Odd C.card → (C ∩ W₀).Nonempty := by
    intro C hC hodd
    rw [factorComponents, Finset.mem_image] at hC
    rcases hC with ⟨v₀, _, rfl⟩
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hdeg1 : ∀ w ∈ compOf G F v₀, (incidentEdges G w ∩ F₁).card = 1 := by
      intro w hw
      have hwD : w ∉ edgeEndpoints G (zeroEdges φ) := fun hmem =>
        Finset.notMem_empty w (hempty ▸ Finset.mem_inter.mpr ⟨hw, hD_sub hmem⟩)
      exact card_incident_colorEdges_of_notMem_zero hcubic hφ ha hwD
    exact not_odd_card_compOf_of_unit_submatching G F F₁
      (fun e _ => hcubic.1 e) hsub hdeg1 hodd
  exact weakOddness_le_of_hasWeakOddnessLe
    ⟨F, hEven, (oddComponentCount_le_card_of_hitting G F W₀ hhit).trans hW₀_le4⟩

private lemma cutEdges_sum_kleinFour_zero_of_defectFree
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hloop : ∀ e : E, G.src e ≠ G.dst e)
    {φ : E → ZMod 2 × ZMod 2} (R : Finset V)
    (hcons : ∀ w ∈ R,
      (∑ e ∈ Finset.univ.filter (fun e => G.dst e = w), φ e) =
      ∑ e ∈ Finset.univ.filter (fun e => G.src e = w), φ e) :
    (∑ e ∈ cutEdges G R, φ e) = 0 := by
  have hinc_zero : ∀ w ∈ R, (∑ e ∈ incidentEdges G w, φ e) = 0 := by
    intro w hw
    have hsplit : incidentEdges G w =
        Finset.univ.filter (fun e => G.dst e = w) ∪
        Finset.univ.filter (fun e => G.src e = w) := by
      apply Finset.ext; intro e; simp [incidentEdges]
    have hdisj : Disjoint
        (Finset.univ.filter (fun e : E => G.dst e = w))
        (Finset.univ.filter (fun e : E => G.src e = w)) := by
      rw [Finset.disjoint_left]
      intro e hd hs
      exact hloop e ((Finset.mem_filter.mp hs).2.trans (Finset.mem_filter.mp hd).2.symm)
    rw [hsplit, Finset.sum_union hdisj, hcons w hw, k2_add_self]
  have hsum_zero : ∑ w ∈ R, (∑ e ∈ incidentEdges G w, φ e) = 0 :=
    Finset.sum_eq_zero hinc_zero
  have hrew : ∀ w ∈ R,
      (∑ e ∈ incidentEdges G w, φ e) =
      ∑ e : E, (if G.dst e = w ∨ G.src e = w then φ e else 0) := by
    intro w _
    rw [← Finset.sum_filter]; rfl
  rw [Finset.sum_congr rfl hrew, Finset.sum_comm] at hsum_zero
  have hedge : ∀ e : E,
      (∑ w ∈ R, (if G.dst e = w ∨ G.src e = w then φ e else 0)) =
      (if e ∈ cutEdges G R then φ e else 0) := by
    intro e
    have hne_ep : G.src e ≠ G.dst e := hloop e
    rw [← Finset.sum_filter]
    by_cases hs : G.src e ∈ R <;> by_cases hd : G.dst e ∈ R
    · have hf : R.filter (fun w => G.dst e = w ∨ G.src e = w) = {G.src e, G.dst e} := by
        apply Finset.ext; intro w
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨_, rfl | rfl⟩; exact Or.inr rfl; exact Or.inl rfl
        · rintro (rfl | rfl); exact ⟨hs, Or.inr rfl⟩; exact ⟨hd, Or.inl rfl⟩
      have hnc : e ∉ cutEdges G R := by simp [mem_cutEdges_iff, CrossesCut, hs, hd]
      rw [hf, Finset.sum_pair hne_ep, k2_add_self]; simp [hnc]
    · have hf : R.filter (fun w => G.dst e = w ∨ G.src e = w) = {G.src e} := by
        apply Finset.ext; intro w
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hw, rfl | rfl⟩; exact False.elim (hd hw); rfl
        · rintro rfl; exact ⟨hs, Or.inr rfl⟩
      have hc : e ∈ cutEdges G R := by simp [mem_cutEdges_iff, CrossesCut, hs, hd]
      rw [hf, Finset.sum_singleton]; simp [hc]
    · have hf : R.filter (fun w => G.dst e = w ∨ G.src e = w) = {G.dst e} := by
        apply Finset.ext; intro w
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hw, rfl | rfl⟩; rfl; exact False.elim (hs hw)
        · rintro rfl; exact ⟨hd, Or.inl rfl⟩
      have hc : e ∈ cutEdges G R := by simp [mem_cutEdges_iff, CrossesCut, hs, hd]
      rw [hf, Finset.sum_singleton]; simp [hc]
    · have hf : R.filter (fun w => G.dst e = w ∨ G.src e = w) = ∅ := by
        apply Finset.ext; intro w
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨hw, rfl | rfl⟩; exact hd hw; exact hs hw
      have hnc : e ∉ cutEdges G R := by simp [mem_cutEdges_iff, CrossesCut, hs, hd]
      rw [hf, Finset.sum_empty]; simp [hnc]
  have hfin :
      (∑ e : E, ∑ w ∈ R, (if G.dst e = w ∨ G.src e = w then φ e else 0)) =
      ∑ e ∈ cutEdges G R, φ e := by
    rw [Finset.sum_congr rfl (fun e _ => hedge e), ← Finset.sum_filter]
    congr 1; apply Finset.ext; intro e; simp
  rwa [hfin] at hsum_zero

private def juncKleinSum {b : ℕ} (φ : CycSnarkE b → ZMod 2 × ZMod 2)
    (c : Fin 3) (j : Fin (b + 1)) : ZMod 2 × ZMod 2 :=
  φ (juncWire b c j 0) + φ (juncWire b c j 1) + φ (juncWire b c j 2) + φ (juncWire b c j 3)

private lemma sum_juncWireSet_eq {b : ℕ} (φ : CycSnarkE b → ZMod 2 × ZMod 2)
    (c : Fin 3) (j : Fin (b + 1)) :
    (∑ e ∈ juncWireSet b c j, φ e) = juncKleinSum φ c j := by
  have h0 : juncWire b c j 0 ∉
      ({juncWire b c j 1, juncWire b c j 2, juncWire b c j 3} : Finset (CycSnarkE b)) := by
    simp [juncWire]
  have h1 : juncWire b c j 1 ∉
      ({juncWire b c j 2, juncWire b c j 3} : Finset (CycSnarkE b)) := by
    simp [juncWire]
  have h2 : juncWire b c j 2 ≠ juncWire b c j 3 := by simp [juncWire]
  rw [juncWireSet, Finset.sum_insert h0, Finset.sum_insert h1, Finset.sum_pair h2]
  dsimp [juncKleinSum]
  simp [add_assoc]

private lemma juncKleinSum_eq_of_defectFree_block {b : ℕ}
    {φ : CycSnarkE b → ZMod 2 × ZMod 2} (c : Fin 3) (i : Fin b)
    (hcons : ∀ w ∈ blockUnitVerts b c i,
      (∑ e ∈ Finset.univ.filter (fun e => (cycSixFlowSnark b).dst e = w), φ e) =
      ∑ e ∈ Finset.univ.filter (fun e => (cycSixFlowSnark b).src e = w), φ e) :
    juncKleinSum φ c i.castSucc = juncKleinSum φ c i.succ := by
  have hcut := cutEdges_sum_kleinFour_zero_of_defectFree
    (cycSixFlowSnark_loopless b) (blockUnitVerts b c i) hcons
  have hcs_ne : i.castSucc ≠ i.succ := by
    intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
  rw [cutEdges_blockUnitVerts,
      Finset.sum_union (disjoint_juncWireSet_of_ne b (Or.inr hcs_ne)),
      sum_juncWireSet_eq, sum_juncWireSet_eq] at hcut
  exact k2_eq_of_add_zero hcut

private lemma spoke_eq_juncKleinSum_of_defectFree_corner {b : ℕ}
    {φ : CycSnarkE b → ZMod 2 × ZMod 2} (c : Fin 3)
    (hcons : ∀ w ∈ cornerUnitVerts b c,
      (∑ e ∈ Finset.univ.filter (fun e => (cycSixFlowSnark b).dst e = w), φ e) =
      ∑ e ∈ Finset.univ.filter (fun e => (cycSixFlowSnark b).src e = w), φ e) :
    φ (.rem (.spoke c)) =
      juncKleinSum φ (c - 1) (Fin.last b) + juncKleinSum φ c 0 := by
  have hcut := cutEdges_sum_kleinFour_zero_of_defectFree
    (cycSixFlowSnark_loopless b) (cornerUnitVerts b c) hcons
  let U := juncWireSet b (c - 1) (Fin.last b) ∪ juncWireSet b c 0
  have hsp_not_U : CycSnarkE.rem (.spoke c) ∉ U := by
    simp [U, juncWireSet, juncWire]
  have hc_sub : c - 1 ≠ c := (show ∀ c' : Fin 3, c' - 1 ≠ c' by decide) c
  rw [cutEdges_cornerUnitVerts, Finset.sum_insert hsp_not_U,
      Finset.sum_union (disjoint_juncWireSet_of_ne b (Or.inl hc_sub)),
      sum_juncWireSet_eq, sum_juncWireSet_eq] at hcut
  exact k2_eq_of_add_zero hcut

/-! ### `UInt32` Nowhere-Zero Klein-Four Transfer Tables Across Two Superposed `X`-Blocks -/

private def kVal : Fin 3 → ZMod 2 × ZMod 2
  | 0 => (1, 0)
  | 1 => (0, 1)
  | 2 => (1, 1)

private def kValEnc (x : ZMod 2 × ZMod 2) : Fin 3 :=
  if x = (1, 0) then 0 else if x = (0, 1) then 1 else 2

private lemma kVal_kValEnc_of_ne_zero {x : ZMod 2 × ZMod 2} (hx : x ≠ 0) :
    kVal (kValEnc x) = x := by
  revert x hx; decide

private def kvOk (a d g : Fin 3) : Bool :=
  decide (kVal a + kVal d + kVal g = 0)

private def fin3Mod (n : ℕ) : Fin 3 :=
  ⟨n % 3, Nat.mod_lt _ (by decide)⟩

private def isNzSum81 (x : Fin 81) : Bool :=
  let a := fin3Mod (x.val / 27)
  let d := fin3Mod (x.val / 9)
  let g := fin3Mod (x.val / 3)
  let h := fin3Mod x.val
  decide (kVal a + kVal d + kVal g + kVal h ≠ 0)

private lemma isNzSum81_enc4_iff :
    ∀ a d g h : Fin 3,
      isNzSum81 (enc4 a d g h) = true ↔ kVal a + kVal d + kVal g + kVal h ≠ 0 := by
  decide

private def kp0Row (r : Fin 27) : UInt32 :=
  match r.val with
  | 0 => 0x0a0 | 1 => 0x004 | 2 => 0x002 | 3 => 0x040 | 5 => 0x001
  | 6 => 0x008 | 7 => 0x001 | 10 => 0x080 | 11 => 0x010 | 12 => 0x020
  | 13 => 0x044 | 14 => 0x008 | 15 => 0x010 | 16 => 0x002 | 19 => 0x100
  | 20 => 0x020 | 21 => 0x100 | 23 => 0x004 | 24 => 0x080 | 25 => 0x040
  | 26 => 0x00a
  | _ => 0

private def kp0Tbl (r : Fin 27) (c : Fin 9) : Bool :=
  (((kp0Row r) >>> c.val.toUInt32) &&& 1) == 1

private def kp1Row (r : Fin 9) : UInt32 :=
  match r.val with
  | 0 => 0x00000a0 | 1 => 0x4004040 | 2 => 0x2002008 | 3 => 0x4010004 | 4 => 0x0008800
  | 5 => 0x1000401 | 6 => 0x0802002 | 7 => 0x0101001 | 8 => 0x0280000
  | _ => 0

private def kp1Tbl (r : Fin 9) (c : Fin 27) : Bool :=
  (((kp1Row r) >>> c.val.toUInt32) &&& 1) == 1

private def kp2Row (r : Fin 27) : UInt32 :=
  match r.val with
  | 1 => 0x2020000 | 2 => 0x0404000 | 3 => 0x0820000 | 4 => 0x1100000 | 5 => 0x0200800
  | 6 => 0x0410000 | 7 => 0x0088000 | 8 => 0x0001400 | 9 => 0x2800000 | 10 => 0x0100100
  | 11 => 0x0080020 | 12 => 0x1000100 | 14 => 0x0040004 | 15 => 0x0200080 | 16 => 0x0040040
  | 17 => 0x000000a | 18 => 0x0014000 | 19 => 0x0000880 | 20 => 0x0000410 | 21 => 0x0008020
  | 22 => 0x0000044 | 23 => 0x0000208 | 24 => 0x0001010 | 25 => 0x0000202
  | _ => 0

private def kp2Tbl (r : Fin 27) (c : Fin 27) : Bool :=
  (((kp2Row r) >>> c.val.toUInt32) &&& 1) == 1

private def kp3Row (r : Fin 27) : UInt32 :=
  match r.val with
  | 1 => 0x0820000 | 2 => 0x0410000 | 3 => 0x2020000 | 4 => 0x1100000 | 5 => 0x0088000
  | 6 => 0x0404000 | 7 => 0x0200800 | 8 => 0x0001400 | 9 => 0x2800000 | 10 => 0x1000100
  | 11 => 0x0200080 | 12 => 0x0100100 | 14 => 0x0040040 | 15 => 0x0080020 | 16 => 0x0040004
  | 17 => 0x000000a | 18 => 0x0014000 | 19 => 0x0008020 | 20 => 0x0001010 | 21 => 0x0000880
  | 22 => 0x0000044 | 23 => 0x0000202 | 24 => 0x0000410 | 25 => 0x0000208
  | _ => 0

private def kp3Tbl (r : Fin 27) (c : Fin 27) : Bool :=
  (((kp3Row r) >>> c.val.toUInt32) &&& 1) == 1

private def kp4Row (r : Fin 27) : UInt32 :=
  match r.val with
  | 1 => 0x0820000 | 2 => 0x0410000 | 3 => 0x2020000 | 4 => 0x1100000 | 5 => 0x0088000
  | 6 => 0x0404000 | 7 => 0x0200800 | 8 => 0x0001400 | 9 => 0x2800000 | 10 => 0x1000100
  | 11 => 0x0200080 | 12 => 0x0100100 | 14 => 0x0040040 | 15 => 0x0080020 | 16 => 0x0040004
  | 17 => 0x000000a | 18 => 0x0014000 | 19 => 0x0008020 | 20 => 0x0001010 | 21 => 0x0000880
  | 22 => 0x0000044 | 23 => 0x0000202 | 24 => 0x0000410 | 25 => 0x0000208
  | _ => 0

private def kp4Tbl (r : Fin 27) (c : Fin 27) : Bool :=
  (((kp4Row r) >>> c.val.toUInt32) &&& 1) == 1

private def kp23Row (r : Fin 27) : UInt32 :=
  match r.val with
  | 1 => 0x000020a | 2 => 0x0040044 | 3 => 0x000020a | 4 => 0x0001410 | 5 => 0x0200880
  | 6 => 0x0040044 | 7 => 0x0088020 | 8 => 0x1100100 | 9 => 0x000020a | 10 => 0x0001410
  | 11 => 0x0088020 | 12 => 0x0001410 | 14 => 0x0414000 | 15 => 0x0200880 | 16 => 0x0414000
  | 17 => 0x2820000 | 18 => 0x0040044 | 19 => 0x0200880 | 20 => 0x1100100 | 21 => 0x0088020
  | 22 => 0x0414000 | 23 => 0x2820000 | 24 => 0x1100100 | 25 => 0x2820000
  | _ => 0

private def kp23Tbl (r : Fin 27) (c : Fin 27) : Bool :=
  (((kp23Row r) >>> c.val.toUInt32) &&& 1) == 1

private def kp234Row (r : Fin 27) : UInt32 :=
  match r.val with
  | 1 => 0x2820000 | 2 => 0x0414000 | 3 => 0x2820000 | 4 => 0x1100100 | 5 => 0x0200880
  | 6 => 0x0414000 | 7 => 0x0088020 | 8 => 0x0001410 | 9 => 0x2820000 | 10 => 0x1100100
  | 11 => 0x0088020 | 12 => 0x1100100 | 14 => 0x0040044 | 15 => 0x0200880 | 16 => 0x0040044
  | 17 => 0x000020a | 18 => 0x0414000 | 19 => 0x0200880 | 20 => 0x0001410 | 21 => 0x0088020
  | 22 => 0x0040044 | 23 => 0x000020a | 24 => 0x0001410 | 25 => 0x000020a
  | _ => 0

private def kp234Tbl (r : Fin 27) (c : Fin 27) : Bool :=
  (((kp234Row r) >>> c.val.toUInt32) &&& 1) == 1

private def kp1234Row (r : Fin 81) : UInt32 :=
  match r.val with
  | 0 => 0x02888a0 | 1 => 0x0040044 | 2 => 0x000020a | 9 => 0x0414000 | 10 => 0x0200880
  | 11 => 0x0001410 | 12 => 0x0200880 | 13 => 0x0040044 | 14 => 0x000020a | 15 => 0x0001410
  | 16 => 0x000020a | 18 => 0x2820000 | 19 => 0x1100100 | 20 => 0x0088020 | 21 => 0x1100100
  | 23 => 0x0040044 | 24 => 0x0088020 | 25 => 0x0040044 | 26 => 0x000020a | 27 => 0x0414000
  | 28 => 0x0088020 | 29 => 0x0001410 | 30 => 0x0088020 | 31 => 0x0040044 | 32 => 0x000020a
  | 33 => 0x0001410 | 34 => 0x000020a | 39 => 0x0414000 | 40 => 0x02888a0 | 41 => 0x0001410
  | 46 => 0x2820000 | 47 => 0x0414000 | 48 => 0x2820000 | 49 => 0x1100100 | 50 => 0x0200880
  | 51 => 0x0414000 | 52 => 0x0200880 | 53 => 0x0001410 | 54 => 0x2820000 | 55 => 0x1100100
  | 56 => 0x0200880 | 57 => 0x1100100 | 59 => 0x0040044 | 60 => 0x0200880 | 61 => 0x0040044
  | 62 => 0x000020a | 64 => 0x2820000 | 65 => 0x0414000 | 66 => 0x2820000 | 67 => 0x1100100
  | 68 => 0x0088020 | 69 => 0x0414000 | 70 => 0x0088020 | 71 => 0x0001410 | 78 => 0x2820000
  | 79 => 0x1100100 | 80 => 0x02888a0
  | _ => 0

private def kp1234Tbl (r : Fin 81) (c : Fin 27) : Bool :=
  (((kp1234Row r) >>> c.val.toUInt32) &&& 1) == 1

private def kyRow (r : Fin 27) : UInt32 :=
  match r.val with
  | 0 => 0x1001111 | 1 => 0x282020a | 2 => 0x0454044 | 3 => 0x0822208 | 4 => 0x1101511
  | 6 => 0x4450040 | 8 => 0x1101511 | 9 => 0x282220a | 10 => 0x0100511 | 12 => 0x1101510
  | 13 => 0x2022202 | 14 => 0x0454044 | 16 => 0x4450040 | 17 => 0x282220a | 18 => 0x4454044
  | 20 => 0x0100511 | 22 => 0x4454044 | 23 => 0x0822208 | 24 => 0x1101510 | 25 => 0x282020a
  | 26 => 0x4444004
  | _ => 0

private def kyTbl (r : Fin 27) (c : Fin 27) : Bool :=
  (((kyRow r) >>> c.val.toUInt32) &&& 1) == 1

private def kw1ARow (r : Fin 9) : UInt32 :=
  match r.val with
  | 0 => 0x7d7775f | 1 => 0x392371b | 2 => 0x5555555 | 3 => 0x392371b | 4 => 0x7d7775f
  | 5 => 0x6c7624e | 6 => 0x5555555 | 7 => 0x6c7624e | 8 => 0x7d7775f
  | _ => 0

private def kw1ATbl (r : Fin 9) (c : Fin 27) : Bool :=
  (((kw1ARow r) >>> c.val.toUInt32) &&& 1) == 1

private def kw1BRow (r : Fin 27) : UInt32 :=
  match r.val with
  | 0 => 0x6c7624e | 1 => 0x5555555 | 2 => 0x392371b | 3 => 0x4454044 | 4 => 0x4454044
  | 5 => 0x392371b | 6 => 0x282220a | 7 => 0x5555555 | 8 => 0x282220a | 9 => 0x4454044
  | 10 => 0x4454044 | 11 => 0x392371b | 12 => 0x6c7624e | 13 => 0x5555555 | 14 => 0x392371b
  | 15 => 0x6c7624e | 16 => 0x1101511 | 17 => 0x1101511 | 18 => 0x282220a | 19 => 0x5555555
  | 20 => 0x282220a | 21 => 0x6c7624e | 22 => 0x1101511 | 23 => 0x1101511 | 24 => 0x6c7624e
  | 25 => 0x5555555 | 26 => 0x392371b
  | _ => 0

private def kw1BTbl (r : Fin 27) (c : Fin 27) : Bool :=
  (((kw1BRow r) >>> c.val.toUInt32) &&& 1) == 1

private def kw1CRow (r : Fin 81) : UInt32 :=
  match r.val with
  | 0 => 0x6c7624e | 1 => 0x1101511 | 2 => 0x1101511 | 3 => 0x282220a | 4 => 0x5555555
  | 5 => 0x282220a | 6 => 0x4454044 | 7 => 0x4454044 | 8 => 0x392371b | 9 => 0x282220a
  | 10 => 0x1101511 | 12 => 0x282220a | 13 => 0x1101511 | 15 => 0x4454044 | 16 => 0x4454044
  | 17 => 0x392371b | 18 => 0x4454044 | 20 => 0x1101511 | 21 => 0x282220a | 22 => 0x5555555
  | 23 => 0x282220a | 24 => 0x4454044 | 26 => 0x1101511 | 27 => 0x282220a | 28 => 0x1101511
  | 30 => 0x282220a | 31 => 0x1101511 | 33 => 0x4454044 | 34 => 0x4454044 | 35 => 0x392371b
  | 36 => 0x6c7624e | 37 => 0x1101511 | 38 => 0x1101511 | 39 => 0x282220a | 40 => 0x5555555
  | 41 => 0x282220a | 42 => 0x4454044 | 43 => 0x4454044 | 44 => 0x392371b | 45 => 0x6c7624e
  | 46 => 0x1101511 | 47 => 0x1101511 | 49 => 0x4454044 | 50 => 0x282220a | 52 => 0x4454044
  | 53 => 0x282220a | 54 => 0x4454044 | 56 => 0x1101511 | 57 => 0x282220a | 58 => 0x5555555
  | 59 => 0x282220a | 60 => 0x4454044 | 62 => 0x1101511 | 63 => 0x6c7624e | 64 => 0x1101511
  | 65 => 0x1101511 | 67 => 0x4454044 | 68 => 0x282220a | 70 => 0x4454044 | 71 => 0x282220a
  | 72 => 0x6c7624e | 73 => 0x1101511 | 74 => 0x1101511 | 75 => 0x282220a | 76 => 0x5555555
  | 77 => 0x282220a | 78 => 0x4454044 | 79 => 0x4454044 | 80 => 0x392371b
  | _ => 0

private def kw1CTbl (r : Fin 81) (c : Fin 27) : Bool :=
  (((kw1CRow r) >>> c.val.toUInt32) &&& 1) == 1

private def kw1DRow (r : Fin 81) : UInt32 :=
  match r.val with
  | 0 => 0x1101511 | 1 => 0x282220a | 2 => 0x4454044 | 3 => 0x1101511 | 4 => 0x7d7775f
  | 6 => 0x1101511 | 8 => 0x7d7775f | 9 => 0x392371b | 10 => 0x282220a | 11 => 0x282220a
  | 12 => 0x5555555 | 13 => 0x282220a | 14 => 0x5555555 | 15 => 0x282220a | 17 => 0x392371b
  | 18 => 0x5555555 | 19 => 0x4454044 | 20 => 0x4454044 | 21 => 0x4454044 | 22 => 0x5555555
  | 24 => 0x392371b | 25 => 0x392371b | 26 => 0x4454044 | 27 => 0x1101511 | 28 => 0x6c7624e
  | 29 => 0x6c7624e | 30 => 0x1101511 | 31 => 0x392371b | 32 => 0x1101511 | 34 => 0x1101511
  | 35 => 0x392371b | 36 => 0x7d7775f | 37 => 0x282220a | 39 => 0x1101511 | 40 => 0x282220a
  | 41 => 0x4454044 | 43 => 0x282220a | 44 => 0x7d7775f | 45 => 0x6c7624e | 46 => 0x4454044
  | 48 => 0x4454044 | 49 => 0x6c7624e | 50 => 0x4454044 | 51 => 0x392371b | 52 => 0x392371b
  | 53 => 0x4454044 | 54 => 0x1101511 | 55 => 0x6c7624e | 56 => 0x6c7624e | 58 => 0x5555555
  | 59 => 0x1101511 | 60 => 0x1101511 | 61 => 0x1101511 | 62 => 0x5555555 | 63 => 0x6c7624e
  | 65 => 0x282220a | 66 => 0x5555555 | 67 => 0x282220a | 68 => 0x5555555 | 69 => 0x282220a
  | 70 => 0x282220a | 71 => 0x6c7624e | 72 => 0x7d7775f | 74 => 0x4454044 | 76 => 0x7d7775f
  | 77 => 0x4454044 | 78 => 0x1101511 | 79 => 0x282220a | 80 => 0x4454044
  | _ => 0

private def kw1DTbl (r : Fin 81) (c : Fin 27) : Bool :=
  (((kw1DRow r) >>> c.val.toUInt32) &&& 1) == 1

private def kw1ERow (r : Fin 27) : UInt32 :=
  match r.val with
  | 0 => 0x6c7624e | 1 => 0x5555555 | 2 => 0x392371b | 3 => 0x4454044 | 4 => 0x6c7624e
  | 5 => 0x6c7624e | 6 => 0x282220a | 7 => 0x6c7624e | 8 => 0x6c7624e | 9 => 0x5555555
  | 10 => 0x4454044 | 11 => 0x5555555 | 12 => 0x6c7624e | 13 => 0x5555555 | 14 => 0x392371b
  | 15 => 0x5555555 | 16 => 0x1101511 | 17 => 0x5555555 | 18 => 0x392371b | 19 => 0x392371b
  | 20 => 0x282220a | 21 => 0x392371b | 22 => 0x392371b | 23 => 0x1101511 | 24 => 0x6c7624e
  | 25 => 0x5555555 | 26 => 0x392371b
  | _ => 0

private def kw1ETbl (r : Fin 27) (c : Fin 27) : Bool :=
  (((kw1ERow r) >>> c.val.toUInt32) &&& 1) == 1

private def kw2ARow (r : Fin 9) : UInt32 :=
  match r.val with
  | 0 => 0x6c7624e | 1 => 0x1101511 | 2 => 0x1101511 | 3 => 0x282220a | 4 => 0x5555555
  | 5 => 0x282220a | 6 => 0x4454044 | 7 => 0x4454044 | 8 => 0x392371b
  | _ => 0

private def kw2ATbl (r : Fin 9) (c : Fin 27) : Bool :=
  (((kw2ARow r) >>> c.val.toUInt32) &&& 1) == 1

private def kw2BRow (r : Fin 27) : UInt32 :=
  match r.val with
  | 0 => 0x6c7624e | 1 => 0x1101511 | 2 => 0x1101511 | 4 => 0x4454044 | 5 => 0x282220a
  | 7 => 0x4454044 | 8 => 0x282220a | 9 => 0x4454044 | 11 => 0x1101511 | 12 => 0x282220a
  | 13 => 0x5555555 | 14 => 0x282220a | 15 => 0x4454044 | 17 => 0x1101511 | 18 => 0x282220a
  | 19 => 0x1101511 | 21 => 0x282220a | 22 => 0x1101511 | 24 => 0x4454044 | 25 => 0x4454044
  | 26 => 0x392371b
  | _ => 0

private def kw2BTbl (r : Fin 27) (c : Fin 27) : Bool :=
  (((kw2BRow r) >>> c.val.toUInt32) &&& 1) == 1

private def kw2CRow (r : Fin 81) : UInt32 :=
  match r.val with
  | 0 => 0x6c7624e | 1 => 0x1101511 | 2 => 0x1101511 | 4 => 0x4454044 | 5 => 0x282220a
  | 7 => 0x4454044 | 8 => 0x282220a | 12 => 0x282220a | 13 => 0x1101511 | 15 => 0x4454044
  | 17 => 0x1101511 | 21 => 0x282220a | 22 => 0x1101511 | 24 => 0x4454044 | 26 => 0x1101511
  | 27 => 0x282220a | 28 => 0x1101511 | 34 => 0x4454044 | 35 => 0x282220a | 36 => 0x4454044
  | 38 => 0x1101511 | 39 => 0x282220a | 40 => 0x5555555 | 41 => 0x282220a | 42 => 0x4454044
  | 44 => 0x1101511 | 45 => 0x282220a | 46 => 0x1101511 | 52 => 0x4454044 | 53 => 0x282220a
  | 54 => 0x4454044 | 56 => 0x1101511 | 58 => 0x4454044 | 59 => 0x282220a | 63 => 0x4454044
  | 65 => 0x1101511 | 67 => 0x4454044 | 68 => 0x282220a | 72 => 0x282220a | 73 => 0x1101511
  | 75 => 0x282220a | 76 => 0x1101511 | 78 => 0x4454044 | 79 => 0x4454044 | 80 => 0x392371b
  | _ => 0

private def kw2CTbl (r : Fin 81) (c : Fin 27) : Bool :=
  (((kw2CRow r) >>> c.val.toUInt32) &&& 1) == 1

private def kw2DRow (r : Fin 81) : UInt32 :=
  match r.val with
  | 0 => 0x1101511 | 1 => 0x282220a | 2 => 0x4454044 | 4 => 0x1101511 | 8 => 0x1101511
  | 9 => 0x392371b | 10 => 0x282220a | 11 => 0x282220a | 13 => 0x282220a | 14 => 0x5555555
  | 17 => 0x1101511 | 18 => 0x5555555 | 19 => 0x4454044 | 20 => 0x4454044 | 22 => 0x1101511
  | 25 => 0x392371b | 26 => 0x4454044 | 27 => 0x1101511 | 29 => 0x6c7624e | 30 => 0x1101511
  | 31 => 0x392371b | 32 => 0x1101511 | 35 => 0x282220a | 36 => 0x282220a | 39 => 0x1101511
  | 40 => 0x282220a | 41 => 0x4454044 | 44 => 0x282220a | 45 => 0x282220a | 48 => 0x4454044
  | 49 => 0x6c7624e | 50 => 0x4454044 | 51 => 0x392371b | 53 => 0x4454044 | 54 => 0x1101511
  | 55 => 0x6c7624e | 58 => 0x4454044 | 60 => 0x1101511 | 61 => 0x1101511 | 62 => 0x5555555
  | 63 => 0x4454044 | 66 => 0x5555555 | 67 => 0x282220a | 69 => 0x282220a | 70 => 0x282220a
  | 71 => 0x6c7624e | 72 => 0x4454044 | 76 => 0x4454044 | 78 => 0x1101511 | 79 => 0x282220a
  | 80 => 0x4454044
  | _ => 0

private def kw2DTbl (r : Fin 81) (c : Fin 27) : Bool :=
  (((kw2DRow r) >>> c.val.toUInt32) &&& 1) == 1

private def kw2ERow (r : Fin 27) : UInt32 :=
  match r.val with
  | 0 => 0x6c7624e | 1 => 0x5555555 | 2 => 0x392371b | 3 => 0x4454044 | 4 => 0x4454044
  | 5 => 0x4454044 | 6 => 0x282220a | 7 => 0x282220a | 8 => 0x282220a | 9 => 0x4454044
  | 10 => 0x4454044 | 11 => 0x4454044 | 12 => 0x6c7624e | 13 => 0x5555555 | 14 => 0x392371b
  | 15 => 0x1101511 | 16 => 0x1101511 | 17 => 0x1101511 | 18 => 0x282220a | 19 => 0x282220a
  | 20 => 0x282220a | 21 => 0x1101511 | 22 => 0x1101511 | 23 => 0x1101511 | 24 => 0x6c7624e
  | 25 => 0x5555555 | 26 => 0x392371b
  | _ => 0

private def kw2ETbl (r : Fin 27) (c : Fin 27) : Bool :=
  (((kw2ERow r) >>> c.val.toUInt32) &&& 1) == 1

private def kreach1Chunk (q : Nat) : UInt32 :=
  match q with
  | 0 => 0x60c6aee
  | 1 => 0x561dc35
  | 2 => 0x3bab183
  | _ => 0

private def kreach1Tbl (x : Fin 81) : Bool :=
  (((kreach1Chunk (x.val / 27)) >>> (x.val % 27).toUInt32) &&& 1) == 1

private lemma kp0_step :
    ∀ L0 y0 y1 : Fin 3, kvOk L0 y0 y1 = true →
    ∀ y23 R2 : Fin 3, kvOk y0 y23 R2 = true →
    ∀ y22 y2 : Fin 3, kvOk y1 y22 y2 = true →
    kp0Tbl (enc3 L0 y22 y23) (enc2 R2 y2) = true := by decide

private lemma kp1_step :
    ∀ y3 y4 R0 : Fin 3, kvOk y3 y4 R0 = true →
    ∀ L1 y5 : Fin 3, kvOk y3 L1 y5 = true →
    ∀ y2 y6 : Fin 3, kvOk y2 y4 y6 = true →
    kp1Tbl (enc2 L1 y2) (enc3 R0 y5 y6) = true := by decide

private lemma kp2_step :
    ∀ y7 y8 y9 : Fin 3, kvOk y7 y8 y9 = true →
    ∀ y5 y10 : Fin 3, kvOk y5 y7 y10 = true →
    ∀ y11 R1 : Fin 3, kvOk y8 y11 R1 = true →
    ∀ y6 y12 : Fin 3, kvOk y6 y9 y12 = true →
    kp2Tbl (enc3 y5 y6 R1) (enc3 y10 y11 y12) = true := by decide

private lemma kp3_step :
    ∀ y13 y14 y15 : Fin 3, kvOk y13 y14 y15 = true →
    ∀ y10 y16 : Fin 3, kvOk y10 y13 y16 = true →
    ∀ y11 y17 : Fin 3, kvOk y11 y14 y17 = true →
    ∀ y12 y18 : Fin 3, kvOk y12 y15 y18 = true →
    kp3Tbl (enc3 y10 y11 y12) (enc3 y16 y17 y18) = true := by decide

private lemma kp4_step :
    ∀ y19 y20 y21 : Fin 3, kvOk y19 y20 y21 = true →
    ∀ y16 L2 : Fin 3, kvOk y16 y19 L2 = true →
    ∀ y17 y22 : Fin 3, kvOk y17 y20 y22 = true →
    ∀ y18 y23 : Fin 3, kvOk y18 y21 y23 = true →
    kp4Tbl (enc3 y16 y17 y18) (enc3 L2 y22 y23) = true := by decide

private lemma kp23_step :
    ∀ r a : Fin 27, kp2Tbl r a = true →
    ∀ b : Fin 27, kp3Tbl a b = true →
    kp23Tbl r b = true := by decide

private lemma kp234_step :
    ∀ r b : Fin 27, kp23Tbl r b = true →
    ∀ c : Fin 27, kp4Tbl b c = true →
    kp234Tbl r c = true := by decide

private lemma kp1234_step :
    ∀ L1 y2 R0 y5 y6 : Fin 3, kp1Tbl (enc2 L1 y2) (enc3 R0 y5 y6) = true →
    ∀ R1 : Fin 3, ∀ c : Fin 27, kp234Tbl (enc3 y5 y6 R1) c = true →
    kp1234Tbl (enc4 L1 y2 R0 R1) c = true := by decide

private lemma ky_step :
    ∀ L0 y22 y23 R2 y2 : Fin 3, kp0Tbl (enc3 L0 y22 y23) (enc2 R2 y2) = true →
    ∀ L1 R0 R1 L2 : Fin 3, kp1234Tbl (enc4 L1 y2 R0 R1) (enc3 L2 y22 y23) = true →
    kyTbl (enc3 L0 L1 L2) (enc3 R0 R1 R2) = true := by decide

private lemma kw1A_step :
    ∀ jw0 jw1 jw2 jw3 : Fin 3, isNzSum81 (enc4 jw0 jw1 jw2 jw3) = true →
    ∀ mL0 r0 : Fin 3, kvOk jw0 mL0 r0 = true →
    ∀ g0R : Fin 27, kyTbl (enc3 mL0 jw1 jw2) g0R = true →
    kw1ATbl (enc2 jw3 r0) g0R = true := by decide

private lemma kw1B_step :
    ∀ jw3 r0 mR0 p0_0 p0_1 : Fin 3, kw1ATbl (enc2 jw3 r0) (enc3 mR0 p0_0 p0_1) = true →
    ∀ r4 mL1 : Fin 3, kvOk r4 mR0 mL1 = true →
    ∀ g1R : Fin 27, kyTbl (enc3 mL1 p0_0 p0_1) g1R = true →
    kw1BTbl (enc3 jw3 r0 r4) g1R = true := by decide

private lemma kw1C_step :
    ∀ jw3 r0 r4 mR1 p1_0 p1_1 : Fin 3, kw1BTbl (enc3 jw3 r0 r4) (enc3 mR1 p1_0 p1_1) = true →
    ∀ mL2 jw3_o : Fin 3, kvOk mR1 mL2 jw3_o = true →
    ∀ g2R : Fin 27, kyTbl (enc3 mL2 p1_0 p1_1) g2R = true →
    kw1CTbl (enc4 jw3 r0 r4 jw3_o) g2R = true := by decide

private lemma kw1D_step :
    ∀ jw3 r0 r4 jw3_o mR2 p2_0 p2_1 : Fin 3,
      kw1CTbl (enc4 jw3 r0 r4 jw3_o) (enc3 mR2 p2_0 p2_1) = true →
    ∀ mL3 r1 : Fin 3, kvOk mR2 mL3 r1 = true →
    ∀ r2 : Fin 3, kvOk r1 jw3 r2 = true →
    ∀ g3R : Fin 27, kyTbl (enc3 mL3 p2_0 p2_1) g3R = true →
    kw1DTbl (enc4 r0 r2 r4 jw3_o) g3R = true := by decide

private lemma kw1E_step :
    ∀ r0 r2 r4 jw3_o mR3 p3_0 p3_1 : Fin 3,
      kw1DTbl (enc4 r0 r2 r4 jw3_o) (enc3 mR3 p3_0 p3_1) = true →
    ∀ mL4 : Fin 3, kvOk r0 mR3 mL4 = true →
    ∀ g4R : Fin 27, kyTbl (enc3 mL4 p3_0 p3_1) g4R = true →
    kw1ETbl (enc3 r2 r4 jw3_o) g4R = true := by decide

private lemma kw1F_step :
    ∀ r2 r4 jw3_o mR4 p4_0 p4_1 : Fin 3,
      kw1ETbl (enc3 r2 r4 jw3_o) (enc3 mR4 p4_0 p4_1) = true →
    ∀ mL5 r3 : Fin 3, kvOk mR4 mL5 r3 = true →
    kvOk r2 r3 r4 = true →
    ∀ jw0_o jw1_o jw2_o : Fin 3, kyTbl (enc3 mL5 p4_0 p4_1) (enc3 jw0_o jw1_o jw2_o) = true →
    kreach1Tbl (enc4 jw0_o jw1_o jw2_o jw3_o) = true := by decide

private lemma kw2A_step :
    ∀ jw0 jw1 jw2 jw3 : Fin 3, kreach1Tbl (enc4 jw0 jw1 jw2 jw3) = true →
    ∀ mL0 r0 : Fin 3, kvOk jw0 mL0 r0 = true →
    ∀ g0R : Fin 27, kyTbl (enc3 mL0 jw1 jw2) g0R = true →
    kw2ATbl (enc2 jw3 r0) g0R = true := by decide

private lemma kw2B_step :
    ∀ jw3 r0 mR0 p0_0 p0_1 : Fin 3, kw2ATbl (enc2 jw3 r0) (enc3 mR0 p0_0 p0_1) = true →
    ∀ r4 mL1 : Fin 3, kvOk r4 mR0 mL1 = true →
    ∀ g1R : Fin 27, kyTbl (enc3 mL1 p0_0 p0_1) g1R = true →
    kw2BTbl (enc3 jw3 r0 r4) g1R = true := by decide

private lemma kw2C_step :
    ∀ jw3 r0 r4 mR1 p1_0 p1_1 : Fin 3, kw2BTbl (enc3 jw3 r0 r4) (enc3 mR1 p1_0 p1_1) = true →
    ∀ mL2 jw3_o : Fin 3, kvOk mR1 mL2 jw3_o = true →
    ∀ g2R : Fin 27, kyTbl (enc3 mL2 p1_0 p1_1) g2R = true →
    kw2CTbl (enc4 jw3 r0 r4 jw3_o) g2R = true := by decide

private lemma kw2D_step :
    ∀ jw3 r0 r4 jw3_o mR2 p2_0 p2_1 : Fin 3,
      kw2CTbl (enc4 jw3 r0 r4 jw3_o) (enc3 mR2 p2_0 p2_1) = true →
    ∀ mL3 r1 : Fin 3, kvOk mR2 mL3 r1 = true →
    ∀ r2 : Fin 3, kvOk r1 jw3 r2 = true →
    ∀ g3R : Fin 27, kyTbl (enc3 mL3 p2_0 p2_1) g3R = true →
    kw2DTbl (enc4 r0 r2 r4 jw3_o) g3R = true := by decide

private lemma kw2E_step :
    ∀ r0 r2 r4 jw3_o mR3 p3_0 p3_1 : Fin 3,
      kw2DTbl (enc4 r0 r2 r4 jw3_o) (enc3 mR3 p3_0 p3_1) = true →
    ∀ mL4 : Fin 3, kvOk r0 mR3 mL4 = true →
    ∀ g4R : Fin 27, kyTbl (enc3 mL4 p3_0 p3_1) g4R = true →
    kw2ETbl (enc3 r2 r4 jw3_o) g4R = true := by decide

private lemma kw2F_unsat :
    ∀ r2 r4 jw3_o mR4 p4_0 p4_1 : Fin 3,
      kw2ETbl (enc3 r2 r4 jw3_o) (enc3 mR4 p4_0 p4_1) = true →
    ∀ mL5 r3 : Fin 3, kvOk mR4 mL5 r3 = true →
    kvOk r2 r3 r4 = true →
    ∀ jw0_o jw1_o jw2_o : Fin 3, kyTbl (enc3 mL5 p4_0 p4_1) (enc3 jw0_o jw1_o jw2_o) = true →
    False := by decide

private lemma kvOk_of_eq_add {x y z : ZMod 2 × ZMod 2}
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (h : x = y + z) :
    kvOk (kValEnc x) (kValEnc y) (kValEnc z) = true := by
  revert x y z hx hy hz h; decide

private lemma kvOk_of_add_eq {x y z : ZMod 2 × ZMod 2}
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (h : x + y = z) :
    kvOk (kValEnc x) (kValEnc y) (kValEnc z) = true := by
  revert x y z hx hy hz h; decide

private lemma kvOk_of_zero_eq_add3 {x y z : ZMod 2 × ZMod 2}
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (h : 0 = x + (y + z)) :
    kvOk (kValEnc x) (kValEnc y) (kValEnc z) = true := by
  revert x y z hx hy hz h; decide

private lemma kvOk_of_add3_eq_zero {x y z : ZMod 2 × ZMod 2}
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (h : x + (y + z) = 0) :
    kvOk (kValEnc x) (kValEnc y) (kValEnc z) = true := by
  revert x y z hx hy hz h; decide

private lemma kv12_of_cons {b : ℕ} {φ : CycSnarkE b → ZMod 2 × ZMod 2}
    (hnz : ∀ e : CycSnarkE b, φ e ≠ 0) {w : CycSnarkV b}
    (hcons : (∑ e ∈ Finset.univ.filter (fun e => (cycSixFlowSnark b).dst e = w), φ e) =
      ∑ e ∈ Finset.univ.filter (fun e => (cycSixFlowSnark b).src e = w), φ e)
    {e₁ e₂ e₃ : CycSnarkE b}
    (hin : cycSnarkInEdges b w = {e₁})
    (hout : cycSnarkOutEdges b w = {e₂, e₃}) (h23 : e₂ ≠ e₃) :
    kvOk (kValEnc (φ e₁)) (kValEnc (φ e₂)) (kValEnc (φ e₃)) = true := by
  rw [filter_dst_cycSixFlowSnark_eq, filter_src_cycSixFlowSnark_eq, hin, hout,
      Finset.sum_singleton, Finset.sum_pair h23] at hcons
  exact kvOk_of_eq_add (hnz e₁) (hnz e₂) (hnz e₃) hcons

private lemma kv21_of_cons {b : ℕ} {φ : CycSnarkE b → ZMod 2 × ZMod 2}
    (hnz : ∀ e : CycSnarkE b, φ e ≠ 0) {w : CycSnarkV b}
    (hcons : (∑ e ∈ Finset.univ.filter (fun e => (cycSixFlowSnark b).dst e = w), φ e) =
      ∑ e ∈ Finset.univ.filter (fun e => (cycSixFlowSnark b).src e = w), φ e)
    {e₁ e₂ e₃ : CycSnarkE b}
    (hin : cycSnarkInEdges b w = {e₁, e₂}) (h12 : e₁ ≠ e₂)
    (hout : cycSnarkOutEdges b w = {e₃}) :
    kvOk (kValEnc (φ e₁)) (kValEnc (φ e₂)) (kValEnc (φ e₃)) = true := by
  rw [filter_dst_cycSixFlowSnark_eq, filter_src_cycSixFlowSnark_eq, hin, hout,
      Finset.sum_pair h12, Finset.sum_singleton] at hcons
  exact kvOk_of_add_eq (hnz e₁) (hnz e₂) (hnz e₃) hcons

private lemma kv03_of_cons {b : ℕ} {φ : CycSnarkE b → ZMod 2 × ZMod 2}
    (hnz : ∀ e : CycSnarkE b, φ e ≠ 0) {w : CycSnarkV b}
    (hcons : (∑ e ∈ Finset.univ.filter (fun e => (cycSixFlowSnark b).dst e = w), φ e) =
      ∑ e ∈ Finset.univ.filter (fun e => (cycSixFlowSnark b).src e = w), φ e)
    {e₁ e₂ e₃ : CycSnarkE b}
    (hin : cycSnarkInEdges b w = ∅)
    (hout : cycSnarkOutEdges b w = {e₁, e₂, e₃})
    (h1 : e₁ ∉ ({e₂, e₃} : Finset (CycSnarkE b))) (h23 : e₂ ≠ e₃) :
    kvOk (kValEnc (φ e₁)) (kValEnc (φ e₂)) (kValEnc (φ e₃)) = true := by
  rw [filter_dst_cycSixFlowSnark_eq, filter_src_cycSixFlowSnark_eq, hin, hout,
      Finset.sum_empty, Finset.sum_insert h1, Finset.sum_pair h23] at hcons
  exact kvOk_of_zero_eq_add3 (hnz e₁) (hnz e₂) (hnz e₃) hcons

private lemma kv30_of_cons {b : ℕ} {φ : CycSnarkE b → ZMod 2 × ZMod 2}
    (hnz : ∀ e : CycSnarkE b, φ e ≠ 0) {w : CycSnarkV b}
    (hcons : (∑ e ∈ Finset.univ.filter (fun e => (cycSixFlowSnark b).dst e = w), φ e) =
      ∑ e ∈ Finset.univ.filter (fun e => (cycSixFlowSnark b).src e = w), φ e)
    {e₁ e₂ e₃ : CycSnarkE b}
    (hin : cycSnarkInEdges b w = {e₁, e₂, e₃})
    (h1 : e₁ ∉ ({e₂, e₃} : Finset (CycSnarkE b))) (h23 : e₂ ≠ e₃)
    (hout : cycSnarkOutEdges b w = ∅) :
    kvOk (kValEnc (φ e₁)) (kValEnc (φ e₂)) (kValEnc (φ e₃)) = true := by
  rw [filter_dst_cycSixFlowSnark_eq, filter_src_cycSixFlowSnark_eq, hin, hout,
      Finset.sum_insert h1, Finset.sum_pair h23, Finset.sum_empty] at hcons
  exact kvOk_of_add3_eq_zero (hnz e₁) (hnz e₂) (hnz e₃) hcons

private lemma kyTbl_of_gad_defectFree {b : ℕ} {φ : CycSnarkE b → ZMod 2 × ZMod 2}
    (hnz : ∀ e : CycSnarkE b, φ e ≠ 0) (k : CycEdge b)
    (hk : ∀ u : Fin 18,
      (∑ e ∈ Finset.univ.filter (fun e => (cycSixFlowSnark b).dst e = .gad k u), φ e) =
      ∑ e ∈ Finset.univ.filter (fun e => (cycSixFlowSnark b).src e = .gad k u), φ e) :
    kyTbl
      (enc3 (kValEnc (φ (.mainL k)))
            (kValEnc (φ (.pass (cycPrev b k) 0)))
            (kValEnc (φ (.pass (cycPrev b k) 1))))
      (enc3 (kValEnc (φ (.mainR k)))
            (kValEnc (φ (.pass k 0)))
            (kValEnc (φ (.pass k 1)))) = true := by
  have hu0 := kv12_of_cons hnz (hk 0) rfl rfl (by simp)
  have hu1 := kv21_of_cons hnz (hk 1) rfl (by simp) rfl
  have hu2 := kv21_of_cons hnz (hk 2) rfl (by simp) rfl
  have hu3 := kv03_of_cons hnz (hk 3) rfl rfl (by simp) (by simp)
  have hu4 := kv21_of_cons hnz (hk 4) rfl (by simp) rfl
  have hu5 := kv21_of_cons hnz (hk 5) rfl (by simp) rfl
  have hu6 := kv03_of_cons hnz (hk 6) rfl rfl (by simp) (by simp)
  have hu7 := kv21_of_cons hnz (hk 7) rfl (by simp) rfl
  have hu8 := kv12_of_cons hnz (hk 8) rfl rfl (by simp)
  have hu9 := kv21_of_cons hnz (hk 9) rfl (by simp) rfl
  have hu10 := kv03_of_cons hnz (hk 10) rfl rfl (by simp) (by simp)
  have hu11 := kv21_of_cons hnz (hk 11) rfl (by simp) rfl
  have hu12 := kv21_of_cons hnz (hk 12) rfl (by simp) rfl
  have hu13 := kv21_of_cons hnz (hk 13) rfl (by simp) rfl
  have hu14 := kv03_of_cons hnz (hk 14) rfl rfl (by simp) (by simp)
  have hu15 := kv30_of_cons hnz (hk 15) rfl (by simp) (by simp) rfl
  have hu16 := kv21_of_cons hnz (hk 16) rfl (by simp) rfl
  have hu17 := kv21_of_cons hnz (hk 17) rfl (by simp) rfl
  have hp0 := kp0_step _ _ _ hu0 _ _ hu1 _ _ hu2
  have hp1 := kp1_step _ _ _ hu3 _ _ hu4 _ _ hu5
  have hp2 := kp2_step _ _ _ hu6 _ _ hu7 _ _ hu8 _ _ hu9
  have hp3 := kp3_step _ _ _ hu10 _ _ hu11 _ _ hu12 _ _ hu13
  have hp4 := kp4_step _ _ _ hu14 _ _ hu15 _ _ hu16 _ _ hu17
  have hp23 := kp23_step _ _ hp2 _ hp3
  have hp234 := kp234_step _ _ hp23 _ hp4
  have hp1234 := kp1234_step _ _ _ _ _ hp1 _ _ hp234
  exact ky_step _ _ _ _ _ hp0 _ _ _ _ hp1234

private def kJuncState {b : ℕ} (φ : CycSnarkE b → ZMod 2 × ZMod 2)
    (c : Fin 3) (j : Fin (b + 1)) : Fin 81 :=
  enc4 (kValEnc (φ (juncWire b c j 0)))
       (kValEnc (φ (juncWire b c j 1)))
       (kValEnc (φ (juncWire b c j 2)))
       (kValEnc (φ (juncWire b c j 3)))

private lemma isNzSum81_kJuncState_of_ne_zero {b : ℕ}
    {φ : CycSnarkE b → ZMod 2 × ZMod 2} (hnz : ∀ e : CycSnarkE b, φ e ≠ 0)
    (c : Fin 3) (j : Fin (b + 1))
    (hsum : juncKleinSum φ c j ≠ 0) :
    isNzSum81 (kJuncState φ c j) = true := by
  rw [kJuncState, isNzSum81_enc4_iff]
  rw [kVal_kValEnc_of_ne_zero (hnz _), kVal_kValEnc_of_ne_zero (hnz _),
      kVal_kValEnc_of_ne_zero (hnz _), kVal_kValEnc_of_ne_zero (hnz _)]
  exact hsum

private lemma kBlock_local_constraints {b : ℕ} {φ : CycSnarkE b → ZMod 2 × ZMod 2}
    (hnz : ∀ e : CycSnarkE b, φ e ≠ 0) (c : Fin 3) (i : Fin b)
    (hcons : ∀ w ∈ blockUnitVerts b c i,
      (∑ e ∈ Finset.univ.filter (fun e => (cycSixFlowSnark b).dst e = w), φ e) =
      ∑ e ∈ Finset.univ.filter (fun e => (cycSixFlowSnark b).src e = w), φ e) :
    ∃ (mL0 mL1 mL2 mL3 mL4 mL5 r0 r1 r2 r3 r4 : Fin 3)
      (mR0 p0_0 p0_1 mR1 p1_0 p1_1 mR2 p2_0 p2_1 mR3 p3_0 p3_1 mR4 p4_0 p4_1 : Fin 3),
      let jw0 := kValEnc (φ (juncWire b c i.castSucc 0))
      let jw1 := kValEnc (φ (juncWire b c i.castSucc 1))
      let jw2 := kValEnc (φ (juncWire b c i.castSucc 2))
      let jw3 := kValEnc (φ (juncWire b c i.castSucc 3))
      let jw0_o := kValEnc (φ (juncWire b c i.succ 0))
      let jw1_o := kValEnc (φ (juncWire b c i.succ 1))
      let jw2_o := kValEnc (φ (juncWire b c i.succ 2))
      let jw3_o := kValEnc (φ (juncWire b c i.succ 3))
      kvOk jw0 mL0 r0 = true ∧
      kyTbl (enc3 mL0 jw1 jw2) (enc3 mR0 p0_0 p0_1) = true ∧
      kvOk r4 mR0 mL1 = true ∧
      kyTbl (enc3 mL1 p0_0 p0_1) (enc3 mR1 p1_0 p1_1) = true ∧
      kvOk mR1 mL2 jw3_o = true ∧
      kyTbl (enc3 mL2 p1_0 p1_1) (enc3 mR2 p2_0 p2_1) = true ∧
      kvOk mR2 mL3 r1 = true ∧
      kvOk r1 jw3 r2 = true ∧
      kyTbl (enc3 mL3 p2_0 p2_1) (enc3 mR3 p3_0 p3_1) = true ∧
      kvOk r0 mR3 mL4 = true ∧
      kyTbl (enc3 mL4 p3_0 p3_1) (enc3 mR4 p4_0 p4_1) = true ∧
      kvOk mR4 mL5 r3 = true ∧
      kvOk r2 r3 r4 = true ∧
      kyTbl (enc3 mL5 p4_0 p4_1) (enc3 jw0_o jw1_o jw2_o) = true := by
  have hbv : ∀ v : Fin 8,
      (∑ e ∈ Finset.univ.filter (fun e => (cycSixFlowSnark b).dst e = .base (.block c i v)), φ e) =
      ∑ e ∈ Finset.univ.filter (fun e => (cycSixFlowSnark b).src e = .base (.block c i v)), φ e :=
    fun v => hcons _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [isBlockUnitVert]⟩)
  have hgv : ∀ (s : Fin 6) (u : Fin 18),
      (∑ e ∈ Finset.univ.filter (fun e => (cycSixFlowSnark b).dst e = .gad (.bStep c i s) u), φ e) =
      ∑ e ∈ Finset.univ.filter (fun e => (cycSixFlowSnark b).src e = .gad (.bStep c i s) u), φ e :=
    fun s u => hcons _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [isBlockUnitVert, isBlockStep]⟩)
  refine ⟨kValEnc (φ (.mainL (.bStep c i 0))),
    kValEnc (φ (.mainL (.bStep c i 1))),
    kValEnc (φ (.mainL (.bStep c i 2))),
    kValEnc (φ (.mainL (.bStep c i 3))),
    kValEnc (φ (.mainL (.bStep c i 4))),
    kValEnc (φ (.mainL (.bStep c i 5))),
    kValEnc (φ (.rem (.bRem c i 0))),
    kValEnc (φ (.rem (.bRem c i 1))),
    kValEnc (φ (.rem (.bRem c i 2))),
    kValEnc (φ (.rem (.bRem c i 3))),
    kValEnc (φ (.rem (.bRem c i 4))),
    kValEnc (φ (.mainR (.bStep c i 0))),
    kValEnc (φ (.pass (.bStep c i 0) 0)),
    kValEnc (φ (.pass (.bStep c i 0) 1)),
    kValEnc (φ (.mainR (.bStep c i 1))),
    kValEnc (φ (.pass (.bStep c i 1) 0)),
    kValEnc (φ (.pass (.bStep c i 1) 1)),
    kValEnc (φ (.mainR (.bStep c i 2))),
    kValEnc (φ (.pass (.bStep c i 2) 0)),
    kValEnc (φ (.pass (.bStep c i 2) 1)),
    kValEnc (φ (.mainR (.bStep c i 3))),
    kValEnc (φ (.pass (.bStep c i 3) 0)),
    kValEnc (φ (.pass (.bStep c i 3) 1)),
    kValEnc (φ (.mainR (.bStep c i 4))),
    kValEnc (φ (.pass (.bStep c i 4) 0)),
    kValEnc (φ (.pass (.bStep c i 4) 1)), ?_⟩
  have hv0 : kvOk (kValEnc (φ (juncWire b c i.castSucc 0)))
      (kValEnc (φ (.mainL (.bStep c i 0)))) (kValEnc (φ (.rem (.bRem c i 0)))) = true :=
    kv12_of_cons hnz (hbv 0) (by simp [cycSnarkInEdges, juncWire, juncStep_castSucc]) rfl (by simp)
  have hg0 : kyTbl
      (enc3 (kValEnc (φ (.mainL (.bStep c i 0))))
            (kValEnc (φ (juncWire b c i.castSucc 1)))
            (kValEnc (φ (juncWire b c i.castSucc 2))))
      (enc3 (kValEnc (φ (.mainR (.bStep c i 0))))
            (kValEnc (φ (.pass (.bStep c i 0) 0)))
            (kValEnc (φ (.pass (.bStep c i 0) 1)))) = true := by
    simpa [juncWire, juncStep_castSucc] using kyTbl_of_gad_defectFree hnz (.bStep c i 0) (hgv 0)
  have hv4 := kv21_of_cons hnz (hbv 4) rfl (by simp) rfl
  have hg1 := kyTbl_of_gad_defectFree hnz (.bStep c i 1) (hgv 1)
  have hv6 : kvOk (kValEnc (φ (.mainR (.bStep c i 1))))
      (kValEnc (φ (.mainL (.bStep c i 2))))
      (kValEnc (φ (juncWire b c i.succ 3))) = true :=
    kv12_of_cons hnz (hbv 6) rfl rfl (by simp [juncWire])
  have hg2 := kyTbl_of_gad_defectFree hnz (.bStep c i 2) (hgv 2)
  have hv2 := kv12_of_cons hnz (hbv 2) rfl rfl (by simp)
  have hv3 : kvOk (kValEnc (φ (.rem (.bRem c i 1))))
      (kValEnc (φ (juncWire b c i.castSucc 3)))
      (kValEnc (φ (.rem (.bRem c i 2)))) = true :=
    kv21_of_cons hnz (hbv 3) rfl (by simp [juncWire]) rfl
  have hg3 := kyTbl_of_gad_defectFree hnz (.bStep c i 3) (hgv 3)
  have hv1 := kv21_of_cons hnz (hbv 1) rfl (by simp) rfl
  have hg4 := kyTbl_of_gad_defectFree hnz (.bStep c i 4) (hgv 4)
  have hv5 := kv12_of_cons hnz (hbv 5) rfl rfl (by simp)
  have hv7 := kv21_of_cons hnz (hbv 7) rfl (by simp) rfl
  have hg5 : kyTbl
      (enc3 (kValEnc (φ (.mainL (.bStep c i 5))))
            (kValEnc (φ (.pass (.bStep c i 4) 0)))
            (kValEnc (φ (.pass (.bStep c i 4) 1))))
      (enc3 (kValEnc (φ (juncWire b c i.succ 0)))
            (kValEnc (φ (juncWire b c i.succ 1)))
            (kValEnc (φ (juncWire b c i.succ 2)))) = true := by
    simpa [juncWire, juncStep_succ, cycPrev] using kyTbl_of_gad_defectFree hnz (.bStep c i 5) (hgv 5)
  exact ⟨hv0, hg0, hv4, hg1, hv6, hg2, hv2, hv3, hg3, hv1, hg4, hv5, hv7, hg5⟩

private lemma juncKleinSum_zero_of_two_defectFree_blocks {b : ℕ}
    {φ : CycSnarkE b → ZMod 2 × ZMod 2} (hnz : ∀ e : CycSnarkE b, φ e ≠ 0)
    (c : Fin 3) (i₀ i₁ : Fin b) (hadj : i₀.succ = i₁.castSucc)
    (hcons₀ : ∀ w ∈ blockUnitVerts b c i₀,
      (∑ e ∈ Finset.univ.filter (fun e => (cycSixFlowSnark b).dst e = w), φ e) =
      ∑ e ∈ Finset.univ.filter (fun e => (cycSixFlowSnark b).src e = w), φ e)
    (hcons₁ : ∀ w ∈ blockUnitVerts b c i₁,
      (∑ e ∈ Finset.univ.filter (fun e => (cycSixFlowSnark b).dst e = w), φ e) =
      ∑ e ∈ Finset.univ.filter (fun e => (cycSixFlowSnark b).src e = w), φ e) :
    juncKleinSum φ c i₀.castSucc = 0 := by
  by_contra hne
  have hinit : isNzSum81 (kJuncState φ c i₀.castSucc) = true :=
    isNzSum81_kJuncState_of_ne_zero hnz c i₀.castSucc hne
  rcases kBlock_local_constraints hnz c i₀ hcons₀ with
    ⟨mL0, mL1, mL2, mL3, mL4, mL5, r0, r1, r2, r3, r4,
     mR0, p0_0, p0_1, mR1, p1_0, p1_1, mR2, p2_0, p2_1,
     mR3, p3_0, p3_1, mR4, p4_0, p4_1,
     hv0, hg0, hv4, hg1, hv6, hg2, hv2, hv3, hg3, hv1, hg4, hv5, hv7, hg5⟩
  have h1A := kw1A_step _ _ _ _ hinit _ _ hv0 _ hg0
  have h1B := kw1B_step _ _ _ _ _ h1A _ _ hv4 _ hg1
  have h1C := kw1C_step _ _ _ _ _ _ h1B _ _ hv6 _ hg2
  have h1D := kw1D_step _ _ _ _ _ _ _ h1C _ _ hv2 _ hv3 _ hg3
  have h1E := kw1E_step _ _ _ _ _ _ _ h1D _ hv1 _ hg4
  have hreach1 : kreach1Tbl (kJuncState φ c i₀.succ) = true :=
    kw1F_step _ _ _ _ _ _ h1E _ _ hv5 hv7 _ _ _ hg5
  rw [hadj] at hreach1
  rcases kBlock_local_constraints hnz c i₁ hcons₁ with
    ⟨mL0', mL1', mL2', mL3', mL4', mL5', r0', r1', r2', r3', r4',
     mR0', p0_0', p0_1', mR1', p1_0', p1_1', mR2', p2_0', p2_1',
     mR3', p3_0', p3_1', mR4', p4_0', p4_1',
     hv0', hg0', hv4', hg1', hv6', hg2', hv2', hv3', hg3', hv1', hg4', hv5', hv7', hg5'⟩
  have h2A := kw2A_step _ _ _ _ hreach1 _ _ hv0' _ hg0'
  have h2B := kw2B_step _ _ _ _ _ h2A _ _ hv4' _ hg1'
  have h2C := kw2C_step _ _ _ _ _ _ h2B _ _ hv6' _ hg2'
  have h2D := kw2D_step _ _ _ _ _ _ _ h2C _ _ hv2' _ hv3' _ hg3'
  have h2E := kw2E_step _ _ _ _ _ _ _ h2D _ hv1' _ hg4'
  exact kw2F_unsat _ _ _ _ _ _ h2E _ _ hv5' hv7' _ _ _ hg5'

private def cycPadCorner {b : ℕ} (hb : 4 ≤ b) (c : Fin 3) : Finset (CycSnarkV b) :=
  blockUnitVerts b (c - 1) ⟨b - 2, by omega⟩ ∪
  blockUnitVerts b (c - 1) ⟨b - 1, by omega⟩ ∪
  cornerUnitVerts b c ∪
  blockUnitVerts b c ⟨0, by omega⟩ ∪
  blockUnitVerts b c ⟨1, by omega⟩

private lemma blockUnitVerts_inter_eq_of_mem {b : ℕ} {c₁ c₂ : Fin 3} {i₁ i₂ : Fin b}
    {w : CycSnarkV b} (h1 : w ∈ blockUnitVerts b c₁ i₁) (h2 : w ∈ blockUnitVerts b c₂ i₂) :
    c₁ = c₂ ∧ i₁ = i₂ := by
  rw [blockUnitVerts, Finset.mem_filter] at h1 h2
  cases w with
  | base bw =>
    cases bw with
    | hub => simp [isBlockUnitVert] at h1
    | corner _ _ => simp [isBlockUnitVert] at h1
    | block c' i' _ =>
      simp only [isBlockUnitVert, decide_eq_true_eq] at h1 h2
      exact ⟨h1.2.1.symm.trans h2.2.1, h1.2.2.symm.trans h2.2.2⟩
  | gad k _ =>
    cases k with
    | cStep _ _ => simp [isBlockUnitVert, isBlockStep] at h1
    | bStep c' i' _ =>
      simp only [isBlockUnitVert, isBlockStep, decide_eq_true_eq] at h1 h2
      exact ⟨h1.2.1.symm.trans h2.2.1, h1.2.2.symm.trans h2.2.2⟩

private lemma not_mem_cornerUnitVerts_of_mem_blockUnitVerts {b : ℕ} {c₁ c₂ : Fin 3}
    {i₁ : Fin b} {w : CycSnarkV b}
    (h1 : w ∈ blockUnitVerts b c₁ i₁) (h2 : w ∈ cornerUnitVerts b c₂) : False := by
  rw [blockUnitVerts, Finset.mem_filter] at h1
  rw [cornerUnitVerts, Finset.mem_filter] at h2
  cases w with
  | base bw =>
    cases bw <;> simp [isBlockUnitVert, isCornerUnitVert] at h1 h2
  | gad k _ =>
    cases k <;> simp [isBlockUnitVert, isBlockStep, isCornerUnitVert, isCornerStep] at h1 h2

private lemma cornerUnitVerts_eq_of_mem {b : ℕ} {c₁ c₂ : Fin 3} {w : CycSnarkV b}
    (h1 : w ∈ cornerUnitVerts b c₁) (h2 : w ∈ cornerUnitVerts b c₂) : c₁ = c₂ := by
  rw [cornerUnitVerts, Finset.mem_filter] at h1 h2
  cases w with
  | base bw =>
    cases bw with
    | hub => simp [isCornerUnitVert] at h1
    | block _ _ _ => simp [isCornerUnitVert] at h1
    | corner c' _ =>
      simp only [isCornerUnitVert, decide_eq_true_eq] at h1 h2
      exact h1.2.symm.trans h2.2
  | gad k _ =>
    cases k with
    | bStep _ _ _ => simp [isCornerUnitVert, isCornerStep] at h1
    | cStep c' _ =>
      simp only [isCornerUnitVert, isCornerStep, decide_eq_true_eq] at h1 h2
      exact h1.2.symm.trans h2.2

private lemma disjoint_cycPadCorner {b : ℕ} (hb : 4 ≤ b) {c₁ c₂ : Fin 3} (hne : c₁ ≠ c₂) :
    Disjoint (cycPadCorner hb c₁) (cycPadCorner hb c₂) := by
  have hsub_inj : c₁ - 1 ≠ c₂ - 1 := by revert c₁ c₂ hne; decide
  rw [Finset.disjoint_left]
  intro w hw1 hw2
  simp only [cycPadCorner, Finset.mem_union] at hw1 hw2
  have hidx_ne : ∀ {a₁ a₂ : Fin 3} {i₁ i₂ : Fin b},
      ((a₁ = c₁ - 1 ∧ ((i₁ : ℕ) = b - 2 ∨ (i₁ : ℕ) = b - 1)) ∨
       (a₁ = c₁ ∧ ((i₁ : ℕ) = 0 ∨ (i₁ : ℕ) = 1))) →
      ((a₂ = c₂ - 1 ∧ ((i₂ : ℕ) = b - 2 ∨ (i₂ : ℕ) = b - 1)) ∨
       (a₂ = c₂ ∧ ((i₂ : ℕ) = 0 ∨ (i₂ : ℕ) = 1))) →
      w ∈ blockUnitVerts b a₁ i₁ → w ∈ blockUnitVerts b a₂ i₂ → False := by
    intro a₁ a₂ i₁ i₂ hA hB hm1 hm2
    rcases blockUnitVerts_inter_eq_of_mem hm1 hm2 with ⟨rfl, hi⟩
    have hv := congrArg Fin.val hi
    rcases hA with ⟨ha1, hi1⟩ | ⟨ha1, hi1⟩ <;>
    rcases hB with ⟨ha2, hi2⟩ | ⟨ha2, hi2⟩
    · exact hsub_inj (ha1.symm.trans ha2)
    · omega
    · omega
    · exact hne (ha1.symm.trans ha2)
  rcases hw1 with (((h1 | h1) | h1) | h1) | h1
  · rcases hw2 with (((h2 | h2) | h2) | h2) | h2
    · exact hidx_ne (Or.inl ⟨rfl, Or.inl rfl⟩) (Or.inl ⟨rfl, Or.inl rfl⟩) h1 h2
    · exact hidx_ne (Or.inl ⟨rfl, Or.inl rfl⟩) (Or.inl ⟨rfl, Or.inr rfl⟩) h1 h2
    · exact not_mem_cornerUnitVerts_of_mem_blockUnitVerts h1 h2
    · exact hidx_ne (Or.inl ⟨rfl, Or.inl rfl⟩) (Or.inr ⟨rfl, Or.inl rfl⟩) h1 h2
    · exact hidx_ne (Or.inl ⟨rfl, Or.inl rfl⟩) (Or.inr ⟨rfl, Or.inr rfl⟩) h1 h2
  · rcases hw2 with (((h2 | h2) | h2) | h2) | h2
    · exact hidx_ne (Or.inl ⟨rfl, Or.inr rfl⟩) (Or.inl ⟨rfl, Or.inl rfl⟩) h1 h2
    · exact hidx_ne (Or.inl ⟨rfl, Or.inr rfl⟩) (Or.inl ⟨rfl, Or.inr rfl⟩) h1 h2
    · exact not_mem_cornerUnitVerts_of_mem_blockUnitVerts h1 h2
    · exact hidx_ne (Or.inl ⟨rfl, Or.inr rfl⟩) (Or.inr ⟨rfl, Or.inl rfl⟩) h1 h2
    · exact hidx_ne (Or.inl ⟨rfl, Or.inr rfl⟩) (Or.inr ⟨rfl, Or.inr rfl⟩) h1 h2
  · rcases hw2 with (((h2 | h2) | h2) | h2) | h2
    · exact not_mem_cornerUnitVerts_of_mem_blockUnitVerts h2 h1
    · exact not_mem_cornerUnitVerts_of_mem_blockUnitVerts h2 h1
    · exact hne (cornerUnitVerts_eq_of_mem h1 h2)
    · exact not_mem_cornerUnitVerts_of_mem_blockUnitVerts h2 h1
    · exact not_mem_cornerUnitVerts_of_mem_blockUnitVerts h2 h1
  · rcases hw2 with (((h2 | h2) | h2) | h2) | h2
    · exact hidx_ne (Or.inr ⟨rfl, Or.inl rfl⟩) (Or.inl ⟨rfl, Or.inl rfl⟩) h1 h2
    · exact hidx_ne (Or.inr ⟨rfl, Or.inl rfl⟩) (Or.inl ⟨rfl, Or.inr rfl⟩) h1 h2
    · exact not_mem_cornerUnitVerts_of_mem_blockUnitVerts h1 h2
    · exact hidx_ne (Or.inr ⟨rfl, Or.inl rfl⟩) (Or.inr ⟨rfl, Or.inl rfl⟩) h1 h2
    · exact hidx_ne (Or.inr ⟨rfl, Or.inl rfl⟩) (Or.inr ⟨rfl, Or.inr rfl⟩) h1 h2
  · rcases hw2 with (((h2 | h2) | h2) | h2) | h2
    · exact hidx_ne (Or.inr ⟨rfl, Or.inr rfl⟩) (Or.inl ⟨rfl, Or.inl rfl⟩) h1 h2
    · exact hidx_ne (Or.inr ⟨rfl, Or.inr rfl⟩) (Or.inl ⟨rfl, Or.inr rfl⟩) h1 h2
    · exact not_mem_cornerUnitVerts_of_mem_blockUnitVerts h1 h2
    · exact hidx_ne (Or.inr ⟨rfl, Or.inr rfl⟩) (Or.inr ⟨rfl, Or.inl rfl⟩) h1 h2
    · exact hidx_ne (Or.inr ⟨rfl, Or.inr rfl⟩) (Or.inr ⟨rfl, Or.inr rfl⟩) h1 h2

/-- **Exact Weak Oddness `weakOddness (cycSixFlowSnark b) = 4` (`b ≥ 4`)**:
for every `b ≥ 4`, `cycSixFlowSnark b` has exact weak oddness `4` (strictly exceeding `2`, so
simultaneously outside Huck–Kochol's `ω'(G) ≤ 2` `5`-flow theorem as well as Mazzuoccolo–Steffen's
`ω(G) ≤ 4` theorem when `b = 2 * m` with `m ≥ 6`). -/
theorem cycSixFlowSnark_weakOddness_eq_four {b : ℕ} (hb : 4 ≤ b) :
    weakOddness (cycSixFlowSnark b) = 4 := by
  have hle4 : weakOddness (cycSixFlowSnark b) ≤ 4 := cycSixFlowSnark_weakOddness_le_four b
  have hnot_le2 : ¬ (weakOddness (cycSixFlowSnark b) ≤ 2) := by
    intro hle2
    rcases exists_kleinFour_singleDefectPair_of_weakOddness_le_two
        (.base .hub : CycSnarkV b) (cycSixFlowSnark_isLooplessCubic b) hle2 with
      ⟨u₀, v₀, φ, hφ_nz, hcons⟩
    have hex_c : ∃ c : Fin 3, u₀ ∉ cycPadCorner hb c ∧ v₀ ∉ cycPadCorner hb c := by
      by_contra hall
      push Not at hall
      have hc0 := hall 0; have hc1 := hall 1; have hc2 := hall 2
      have hd01 := disjoint_cycPadCorner hb (by decide : (0 : Fin 3) ≠ 1)
      have hd02 := disjoint_cycPadCorner hb (by decide : (0 : Fin 3) ≠ 2)
      have hd12 := disjoint_cycPadCorner hb (by decide : (1 : Fin 3) ≠ 2)
      by_cases hu0 : u₀ ∈ cycPadCorner hb 0
      · have hu_not1 : u₀ ∉ cycPadCorner hb 1 := Finset.disjoint_left.mp hd01 hu0
        have hu_not2 : u₀ ∉ cycPadCorner hb 2 := Finset.disjoint_left.mp hd02 hu0
        have hv1 : v₀ ∈ cycPadCorner hb 1 := hc1 hu_not1
        have hv2 : v₀ ∈ cycPadCorner hb 2 := hc2 hu_not2
        exact Finset.disjoint_left.mp hd12 hv1 hv2
      · have hv0 : v₀ ∈ cycPadCorner hb 0 := hc0 hu0
        have hv_not1 : v₀ ∉ cycPadCorner hb 1 := Finset.disjoint_left.mp hd01 hv0
        have hv_not2 : v₀ ∉ cycPadCorner hb 2 := Finset.disjoint_left.mp hd02 hv0
        have hu1 : u₀ ∈ cycPadCorner hb 1 := by
          by_contra h; exact hv_not1 (hc1 h)
        have hu2 : u₀ ∈ cycPadCorner hb 2 := by
          by_contra h; exact hv_not2 (hc2 h)
        exact Finset.disjoint_left.mp hd12 hu1 hu2
    rcases hex_c with ⟨c, hu_not, hv_not⟩
    have hcons_pad : ∀ w ∈ cycPadCorner hb c,
        (∑ e ∈ Finset.univ.filter (fun e => (cycSixFlowSnark b).dst e = w), φ e) =
        ∑ e ∈ Finset.univ.filter (fun e => (cycSixFlowSnark b).src e = w), φ e :=
      fun w hw => hcons w (fun h => hu_not (h ▸ hw)) (fun h => hv_not (h ▸ hw))
    let iL0 : Fin b := ⟨b - 2, by omega⟩
    let iL1 : Fin b := ⟨b - 1, by omega⟩
    let iR0 : Fin b := ⟨0, by omega⟩
    let iR1 : Fin b := ⟨1, by omega⟩
    have hconsL0 : ∀ w ∈ blockUnitVerts b (c - 1) iL0, _ := fun w hw =>
      hcons_pad w (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_union_left _ hw))))
    have hconsL1 : ∀ w ∈ blockUnitVerts b (c - 1) iL1, _ := fun w hw =>
      hcons_pad w (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_union_right _ hw))))
    have hconsC : ∀ w ∈ cornerUnitVerts b c, _ := fun w hw =>
      hcons_pad w (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ hw)))
    have hconsR0 : ∀ w ∈ blockUnitVerts b c iR0, _ := fun w hw =>
      hcons_pad w (Finset.mem_union_left _ (Finset.mem_union_right _ hw))
    have hconsR1 : ∀ w ∈ blockUnitVerts b c iR1, _ := fun w hw =>
      hcons_pad w (Finset.mem_union_right _ hw)
    have hadjL : iL0.succ = iL1.castSucc := by apply Fin.ext; dsimp [iL0, iL1]; omega
    have hadjR : iR0.succ = iR1.castSucc := by apply Fin.ext; rfl
    have hsumL0 : juncKleinSum φ (c - 1) iL0.castSucc = 0 :=
      juncKleinSum_zero_of_two_defectFree_blocks hφ_nz (c - 1) iL0 iL1 hadjL hconsL0 hconsL1
    have hsumL_eq1 := juncKleinSum_eq_of_defectFree_block (c - 1) iL0 hconsL0
    have hsumL_eq2 := juncKleinSum_eq_of_defectFree_block (c - 1) iL1 hconsL1
    have hiL1_succ : iL1.succ = Fin.last b := by
      apply Fin.ext; dsimp [iL1, Fin.succ, Fin.last]; omega
    have hsumL_last : juncKleinSum φ (c - 1) (Fin.last b) = 0 := by
      rw [← hiL1_succ, ← hsumL_eq2, hadjL.symm, ← hsumL_eq1, hsumL0]
    have hsumR0 : juncKleinSum φ c iR0.castSucc = 0 :=
      juncKleinSum_zero_of_two_defectFree_blocks hφ_nz c iR0 iR1 hadjR hconsR0 hconsR1
    have hiR0_cast : iR0.castSucc = (0 : Fin (b + 1)) := by apply Fin.ext; rfl
    rw [hiR0_cast] at hsumR0
    have hsp := spoke_eq_juncKleinSum_of_defectFree_corner c hconsC
    rw [hsumL_last, hsumR0, zero_add] at hsp
    exact hφ_nz (.rem (.spoke c)) hsp
  rcases even_weakOddness_of_isLooplessCubic (cycSixFlowSnark_isLooplessCubic b) with ⟨k, hk⟩
  omega

/-- **Exact Flow Resistance `r_f(cycSixFlowSnark (2 * m)) = 3` for `m ≥ 5`**:
combining `cycSixFlowSnark_flowResistance_le_three`, `cycSixFlowSnark_oddness_ge`, and
`oddness_le_four_of_flowResistance_le_two` (`r_f ≤ 2 ⟹ ω ≤ 4`) pins
`flowResistance (cycSixFlowSnark (2 * m)) = 3` for all `m ≥ 5`. -/
theorem cycSixFlowSnark_flowResistance_eq_three {m : ℕ} (hm : 5 ≤ m) :
    flowResistance (cycSixFlowSnark (2 * m)) = 3 := by
  apply le_antisymm (cycSixFlowSnark_flowResistance_le_three (2 * m))
  by_contra hlt3
  have hle4 : oddness (cycSixFlowSnark (2 * m)) ≤ 4 :=
    oddness_le_four_of_flowResistance_le_two
      (cycSixFlowSnark_isLooplessCubic (2 * m)) (by omega)
  have hgem : m ≤ oddness (cycSixFlowSnark (2 * m)) := cycSixFlowSnark_oddness_ge m
  omega

/-- **Exact Minimal Hub-Claw `4`-Flow and Exact Weak Oddness `= 4` on `cycSixFlowSnark (2 * m)` (`m ≥ 5`)**:
for every `m ≥ 5`, `cycSixFlowSnark (2 * m)` admits a minimal integer `4`-flow `f` whose zero set
has cardinality `3 = flowResistance (cycSixFlowSnark (2 * m))` and equals the exact `K_{1,3}`
hub-claw `incidentEdges (cycSixFlowSnark (2 * m)) (.base .hub)`, with
`weakOddness (cycSixFlowSnark (2 * m)) = 4`. -/
theorem cycSixFlowSnark_exists_exact_hubClaw_intFourFlow {m : ℕ} (hm : 5 ≤ m) :
    (∃ f : CycSnarkE (2 * m) → ℤ,
      IsIntFourFlow (cycSixFlowSnark (2 * m)) f ∧
      (zeroEdges f).card = flowResistance (cycSixFlowSnark (2 * m)) ∧
      zeroEdges f = incidentEdges (cycSixFlowSnark (2 * m)) (.base .hub)) ∧
    weakOddness (cycSixFlowSnark (2 * m)) = 4 := by
  let G := cycSixFlowSnark (2 * m)
  have hcubic := cycSixFlowSnark_isLooplessCubic (2 * m)
  have hrf3 : flowResistance G = 3 := cycSixFlowSnark_flowResistance_eq_three hm
  rcases cycSixFlowSnark_exists_hubClaw_intFourFlow (2 * m) with ⟨f, hf, hsub⟩
  have hinc3 : (incidentEdges G (.base .hub)).card = 3 :=
    card_incidentEdges_of_isLooplessCubic hcubic (.base .hub)
  have hrf_le : flowResistance G ≤ (zeroEdges f).card :=
    (flowResistance_le_iff G _).mpr ⟨f, hf, le_rfl⟩
  have hZ_le3 : (zeroEdges f).card ≤ 3 := (Finset.card_le_card hsub).trans hinc3.le
  have hZ3 : (zeroEdges f).card = 3 := by omega
  have hZ_eq : zeroEdges f = incidentEdges G (.base .hub) :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  exact ⟨⟨f, hf, hZ3.trans hrf3.symm, hZ_eq⟩,
    cycSixFlowSnark_weakOddness_eq_four (by omega)⟩

/-- **Strict Separation of Unconditional Hub-Claw Elimination from Both Huck–Kochol (`ω' ≤ 2`) and Mazzuoccolo–Steffen (`ω ≤ 4`)**:
for every target oddness bound `B : ℕ`, there exists an explicit finite loopless, bridgeless,
**cyclically `6`-edge-connected** cubic graph `G` and hub vertex `h` with `flowResistance G = 3`,
a minimal integer `4`-flow `f` whose zero set equals `incidentEdges G h`,
exact weak oddness `weakOddness G = 4`, `max B 6 ≤ oddness G` (in particular `6 ≤ oddness G`,
strictly outside both Huck–Kochol's `ω'(G) ≤ 2` and Mazzuoccolo–Steffen's `ω(G) ≤ 4` theorems),
and `HasNowhereZeroIntFlow G 5`. -/
theorem exists_cyclicallySixConnected_hubClaw_flowResistance_three_oddness_ge (B : ℕ) :
    ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (_ : DecidableEq V) (_ : DecidableEq E)
      (G : OrientedGraph V E) (h : V),
      IsLooplessCubic G ∧
      IsBridgeless G ∧
      IsCyclicallyKEdgeConnected G 6 ∧
      flowResistance G = 3 ∧
      (∃ f : E → ℤ,
        IsIntFourFlow G f ∧
        (zeroEdges f).card = flowResistance G ∧
        zeroEdges f = incidentEdges G h) ∧
      weakOddness G = 4 ∧
      max B 6 ≤ oddness G ∧
      HasNowhereZeroIntFlow G 5 := by
  let m := max B 6
  have hm5 : 5 ≤ m := le_trans (by decide : 5 ≤ 6) (Nat.le_max_right B 6)
  have hcubic := cycSixFlowSnark_isLooplessCubic (2 * m)
  have hcyc6 := cycSixFlowSnark_isCyclicallySixEdgeConnected (2 * m)
  have hbr := isBridgeless_of_isLooplessCubic_of_cyclicallySixConnected hcubic hcyc6
  rcases cycSixFlowSnark_exists_exact_hubClaw_intFourFlow hm5 with ⟨hex_f, hwo4⟩
  exact ⟨CycSnarkV (2 * m), CycSnarkE (2 * m), inferInstance, inferInstance,
    inferInstance, inferInstance, cycSixFlowSnark (2 * m), .base .hub,
    hcubic, hbr, hcyc6,
    cycSixFlowSnark_flowResistance_eq_three hm5,
    hex_f, hwo4,
    cycSixFlowSnark_oddness_ge m,
    cycSixFlowSnark_hasNowhereZeroIntFlow_five (2 * m)⟩

end TruthMines.TutteFiveFlowConjecture
