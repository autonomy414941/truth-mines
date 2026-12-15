import TruthMines.TutteFiveFlowConjecture.FlowResistanceThreeWeakOddness
import TruthMines.TutteFiveFlowConjecture.OddnessTwoFiveFlow

/-!
# Kempe-Partition `5`-Flow Collapse and One-Step Partner-Multiplicity Increase on `3 K_2` Minimal `4`-Flows

Establishes the Kempe-component size bound, two-component Kempe-join `5`-flow collapse, and
one-step partner-multiplicity increase for `3 K_2`-matching minimal Klein-four circulations on
bridgeless loopless cubic multigraphs:

1. `card_kempeComp_inter_zeroEndpoints_le_of_minimal`:
   in any minimal Klein-four circulation `φ` (`(zeroEdges φ).card = flowResistance G`) on a
   loopless multigraph `G`, every `(c₁, c₂)`-Kempe component meets `edgeEndpoints G (zeroEdges φ)`
   in at most `(zeroEdges φ).card` vertices (at most `3` when `flowResistance G = 3`).
2. `weakOddness_le_two_and_fiveFlow_of_two_kempeJoins`:
   on any bridgeless loopless cubic multigraph `G` and any matching-zero Klein-four circulation `φ`
   with `(edgeEndpoints G (zeroEdges φ)).card ≤ 6`, if some pair of distinct nonzero colors `c₁ ≠ c₂`
   has **two distinct Kempe components** each meeting `edgeEndpoints G (zeroEdges φ)` in at least
   `2` vertices, then `weakOddness G ≤ 2` and `HasNowhereZeroIntFlow G 5`.
3. `globalKleinSwap` & `exists_kempeSwap_increase_partnerVerts_of_card_two`:
   global `Aut(ZMod 2 × ZMod 2)` color transpositions and local `(a, c)`-Kempe swaps strictly
   increase `(partnerVerts G _ c).card` whenever `(partnerVerts G φ a).card = 2`, `(a, c)` admits a
   Kempe join on `edgeEndpoints G (zeroEdges φ)`, and `¬ HasNowhereZeroIntFlow G 5`.
-/

set_option autoImplicit false

namespace TruthMines.TutteFiveFlowConjecture

open scoped BigOperators
open TruthMines.TutteFiveFlowUnitVectors

/-- Subset of zero-endpoints `edgeEndpoints G (zeroEdges φ)` carrying partner color `c`
(`2` incident edges of color `c`). -/
def partnerVerts {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) (φ : E → ZMod 2 × ZMod 2) (c : ZMod 2 × ZMod 2) : Finset V :=
  (edgeEndpoints G (zeroEdges φ)).filter (fun v => (incidentEdges G v ∩ colorEdges φ c).card = 2)

lemma mem_partnerVerts_iff {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} {φ : E → ZMod 2 × ZMod 2} {c : ZMod 2 × ZMod 2} (hc : c ≠ 0) (v : V) :
    v ∈ partnerVerts G φ c ↔
      v ∈ edgeEndpoints G (zeroEdges φ) ∧ HasPartnerColor G φ v c := by
  simp only [partnerVerts, Finset.mem_filter, HasPartnerColor]
  exact ⟨fun ⟨hv, h2⟩ => ⟨hv, hc, h2⟩, fun ⟨hv, _, h2⟩ => ⟨hv, h2⟩⟩

lemma zeroDeg_eq_one_of_mem_matching
    {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} {φ : E → ZMod 2 × ZMod 2}
    (hmatch : ∀ w : V, (incidentEdges G w ∩ zeroEdges φ).card ≤ 1)
    {v : V} (hv : v ∈ edgeEndpoints G (zeroEdges φ)) :
    (incidentEdges G v ∩ zeroEdges φ).card = 1 := by
  have hpos : 0 < (incidentEdges G v ∩ zeroEdges φ).card :=
    Finset.card_pos.mpr ((mem_edgeEndpoints_iff G (zeroEdges φ) v).mp hv)
  have hle := hmatch v
  omega

private lemma klein_four_vals (x : ZMod 2 × ZMod 2) :
    x = 0 ∨ x = (1, 0) ∨ x = (0, 1) ∨ x = (1, 1) := by
  rcases x with ⟨x₁, x₂⟩
  fin_cases x₁ <;> fin_cases x₂
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inr rfl))

private lemma klein_three_nonzero_cover
    (a b c x : ZMod 2 × ZMod 2)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hx : x ≠ 0) :
    x = a ∨ x = b ∨ x = c := by
  have h0 : (0 : ZMod 2 × ZMod 2) ∉ ({a, b, c} : Finset (ZMod 2 × ZMod 2)) := by
    simp [ha.symm, hb.symm, hc.symm]
  have ha' : a ∉ ({b, c} : Finset (ZMod 2 × ZMod 2)) := by simp [hab, hac]
  have hb' : b ∉ ({c} : Finset (ZMod 2 × ZMod 2)) := by simp [hbc]
  have hcard : ({0, a, b, c} : Finset (ZMod 2 × ZMod 2)).card = Fintype.card (ZMod 2 × ZMod 2) := by
    rw [Finset.card_insert_of_notMem h0, Finset.card_insert_of_notMem ha',
      Finset.card_insert_of_notMem hb', Finset.card_singleton]
    decide
  have huniv : ({0, a, b, c} : Finset (ZMod 2 × ZMod 2)) = Finset.univ :=
    Finset.eq_univ_of_card _ hcard
  have hx_mem : x ∈ ({0, a, b, c} : Finset (ZMod 2 × ZMod 2)) := by
    rw [huniv]; exact Finset.mem_univ x
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx_mem
  rcases hx_mem with rfl | rfl | rfl | rfl
  · exact False.elim (hx rfl)
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

lemma partnerVerts_disjoint_of_ne
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G)
    {φ : E → ZMod 2 × ZMod 2} (hφ : IsCirculation G φ)
    (hmatch : ∀ w : V, (incidentEdges G w ∩ zeroEdges φ).card ≤ 1)
    {c₁ c₂ : ZMod 2 × ZMod 2} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (h12 : c₁ ≠ c₂) :
    Disjoint (partnerVerts G φ c₁) (partnerVerts G φ c₂) := by
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  rcases (mem_partnerVerts_iff hc₁ v).mp hv1 with ⟨hvD, hp1⟩
  rcases (mem_partnerVerts_iff hc₂ v).mp hv2 with ⟨_, hp2⟩
  have h0 := card_colorEdges_zero_of_zeroDeg_one_hasPartnerColor_ne
    hcubic hφ (zeroDeg_eq_one_of_mem_matching hmatch hvD) hp1 hc₂ h12.symm
  have h2 := hp2.2
  omega

lemma partnerVerts_card_sum_eq
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G)
    {φ : E → ZMod 2 × ZMod 2} (hφ : IsCirculation G φ)
    (hmatch : ∀ w : V, (incidentEdges G w ∩ zeroEdges φ).card ≤ 1)
    {a b c : ZMod 2 × ZMod 2}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (partnerVerts G φ a).card + (partnerVerts G φ b).card + (partnerVerts G φ c).card =
      (edgeEndpoints G (zeroEdges φ)).card := by
  have hd_ab := partnerVerts_disjoint_of_ne hcubic hφ hmatch ha hb hab
  have hd_ac := partnerVerts_disjoint_of_ne hcubic hφ hmatch ha hc hac
  have hd_bc := partnerVerts_disjoint_of_ne hcubic hφ hmatch hb hc hbc
  have hd_ab_c : Disjoint (partnerVerts G φ a ∪ partnerVerts G φ b) (partnerVerts G φ c) :=
    Finset.disjoint_union_left.mpr ⟨hd_ac, hd_bc⟩
  have hun : (partnerVerts G φ a ∪ partnerVerts G φ b) ∪ partnerVerts G φ c =
      edgeEndpoints G (zeroEdges φ) := by
    ext v
    simp only [Finset.mem_union]
    constructor
    · rintro ((h | h) | h) <;> exact (Finset.mem_filter.mp h).1
    · intro hvD
      rcases exists_hasPartnerColor_of_zeroDeg_eq_one hcubic hφ
          (zeroDeg_eq_one_of_mem_matching hmatch hvD) with ⟨cv, hcv, _⟩
      rcases klein_three_nonzero_cover a b c cv ha hb hc hab hac hbc hcv.1 with rfl | rfl | rfl
      · exact Or.inl (Or.inl ((mem_partnerVerts_iff ha v).mpr ⟨hvD, hcv⟩))
      · exact Or.inl (Or.inr ((mem_partnerVerts_iff hb v).mpr ⟨hvD, hcv⟩))
      · exact Or.inr ((mem_partnerVerts_iff hc v).mpr ⟨hvD, hcv⟩)
  rw [← hun, Finset.card_union_of_disjoint hd_ab_c, Finset.card_union_of_disjoint hd_ab]

/-- Any zero-endpoint carrying the third partner color `c ∉ {a, b}` has zero incident
`(a, b)`-Kempe edges and therefore forms a singleton `(a, b)`-Kempe component `{v}`. -/
lemma compOf_kempeEdges_eq_singleton_of_mem_third_partnerVerts
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G)
    {φ : E → ZMod 2 × ZMod 2} (hφ : IsCirculation G φ)
    (hmatch : ∀ w : V, (incidentEdges G w ∩ zeroEdges φ).card ≤ 1)
    {a b c : ZMod 2 × ZMod 2}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hac : a ≠ c) (hbc : b ≠ c)
    {v : V} (hv : v ∈ partnerVerts G φ c) :
    compOf G (kempeEdges φ a b) v = {v} := by
  rcases (mem_partnerVerts_iff hc v).mp hv with ⟨hvD, hpc⟩
  have hv1 := zeroDeg_eq_one_of_mem_matching hmatch hvD
  have h0a := card_colorEdges_zero_of_zeroDeg_one_hasPartnerColor_ne hcubic hφ hv1 hpc ha hac
  have h0b := card_colorEdges_zero_of_zeroDeg_one_hasPartnerColor_ne hcubic hφ hv1 hpc hb hbc
  have hemp : incidentEdges G v ∩ kempeEdges φ a b = ∅ := by
    have hsub : incidentEdges G v ∩ kempeEdges φ a b ⊆
        (incidentEdges G v ∩ colorEdges φ a) ∪ (incidentEdges G v ∩ colorEdges φ b) := by
      intro e he
      rcases Finset.mem_inter.mp he with ⟨hinc, hke⟩
      rcases (Finset.mem_filter.mp hke).2 with hea | heb
      · exact Finset.mem_union_left _
          (Finset.mem_inter.mpr ⟨hinc, Finset.mem_filter.mpr ⟨Finset.mem_univ e, hea⟩⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_inter.mpr ⟨hinc, Finset.mem_filter.mpr ⟨Finset.mem_univ e, heb⟩⟩)
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [h0a, h0b] at hle
    exact Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hle)
  ext w
  rw [mem_compOf_iff, Finset.mem_singleton]
  refine ⟨fun h => ?_, fun h => h ▸ .refl⟩
  cases h using Relation.ReflTransGen.head_induction_on with
  | refl => rfl
  | @head _ z hadj _ =>
    rcases hadj with ⟨e, heK, ⟨hs, _⟩ | ⟨_, hd⟩⟩
    · exact False.elim (Finset.notMem_empty e (hemp ▸ Finset.mem_inter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inr hs⟩, heK⟩))
    · exact False.elim (Finset.notMem_empty e (hemp ▸ Finset.mem_inter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inl hd⟩, heK⟩))

/-- **Minimal Zero-Set Kempe-Component Intersection Bound (`|K ∩ V(Z(φ))| ≤ |Z(φ)|`)**:
in any minimal Klein-four circulation `φ` (`(zeroEdges φ).card = flowResistance G`) on a loopless
multigraph `G`, every `(c₁, c₂)`-Kempe component meets `edgeEndpoints G (zeroEdges φ)` in at most
`(zeroEdges φ).card` vertices (at most `3` when `flowResistance G = 3`). -/
theorem card_kempeComp_inter_zeroEndpoints_le_of_minimal
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hloop : ∀ e : E, G.src e ≠ G.dst e)
    {φ : E → ZMod 2 × ZMod 2} (hφ : IsCirculation G φ)
    (hmin : (zeroEdges φ).card = flowResistance G)
    {c₁ c₂ : ZMod 2 × ZMod 2} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (h12 : c₁ ≠ c₂)
    (u : V) :
    (compOf G (kempeEdges φ c₁ c₂) u ∩ edgeEndpoints G (zeroEdges φ)).card ≤
      (zeroEdges φ).card := by
  set S := compOf G (kempeEdges φ c₁ c₂) u ∩ edgeEndpoints G (zeroEdges φ)
  by_cases hS : S.Nonempty
  · rcases hS with ⟨u₀, hu₀⟩
    have hex : ∀ x : V, x ∈ S → ∃ e : E, e ∈ incidentEdges G x ∩ zeroEdges φ :=
      fun x hx => (mem_edgeEndpoints_iff G (zeroEdges φ) x).mp (Finset.mem_inter.mp hx).2
    let pickE : V → E := fun x =>
      if hx : x ∈ S then Classical.choose (hex x hx) else Classical.choose (hex u₀ hu₀)
    refine Finset.card_le_card_of_injOn pickE ?_ ?_
    · intro x hx
      have hxS : x ∈ S := hx
      have hp : pickE x = Classical.choose (hex x hxS) := by simp [pickE, hxS]
      rw [hp]
      exact (Finset.mem_inter.mp (Classical.choose_spec (hex x hxS))).2
    · intro x hx y hy hxy_eq
      by_contra hne
      have hxS : x ∈ S := hx
      have hyS : y ∈ S := hy
      have hpx : pickE x = Classical.choose (hex x hxS) := by simp [pickE, hxS]
      have hpy : pickE y = Classical.choose (hex y hyS) := by simp [pickE, hyS]
      rw [hpx, hpy] at hxy_eq
      set e₀ := Classical.choose (hex x hxS)
      have hx_e₀ : e₀ ∈ incidentEdges G x ∩ zeroEdges φ := Classical.choose_spec (hex x hxS)
      have hy_e₀ : e₀ ∈ incidentEdges G y ∩ zeroEdges φ := by
        rw [hxy_eq]; exact Classical.choose_spec (hex y hyS)
      have he₀_Z : e₀ ∈ zeroEdges φ := (Finset.mem_inter.mp hx_e₀).2
      have hx_ep : x ∈ ({G.src e₀, G.dst e₀} : Finset V) := by
        rcases (Finset.mem_filter.mp (Finset.mem_inter.mp hx_e₀).1).2 with hd | hs
        · simp [hd]
        · simp [hs]
      have hy_ep : y ∈ ({G.src e₀, G.dst e₀} : Finset V) := by
        rcases (Finset.mem_filter.mp (Finset.mem_inter.mp hy_e₀).1).2 with hd | hs
        · simp [hd]
        · simp [hs]
      have hep_eq : ({G.src e₀, G.dst e₀} : Finset V) = {x, y} := by
        apply (Finset.eq_of_subset_of_card_le
          (Finset.insert_subset_iff.mpr ⟨hx_ep, Finset.singleton_subset_iff.mpr hy_ep⟩) ?_).symm
        rw [Finset.card_pair (hloop e₀), Finset.card_pair hne]
      have hx_K : x ∈ compOf G (kempeEdges φ c₁ c₂) u := (Finset.mem_inter.mp hxS).1
      have hy_K : y ∈ compOf G (kempeEdges φ c₁ c₂) u := (Finset.mem_inter.mp hyS).1
      have hy_in_x : y ∈ compOf G (kempeEdges φ c₁ c₂) x := by
        rw [compOf_eq_of_mem G (kempeEdges φ c₁ c₂) hx_K]
        exact hy_K
      exact not_mem_kempeComp_of_mem_zeroEdges_of_minimal hφ hmin he₀_Z hep_eq hc₁ hc₂ h12 hy_in_x
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty]
    exact Nat.zero_le _

/-- **Two-Component Kempe-Join `5`-Flow Collapse (`weakOddness G ≤ 2 ∧ HasNowhereZeroIntFlow G 5`)**:
on any bridgeless loopless cubic multigraph `G` and any matching-zero Klein-four circulation `φ`
with `(edgeEndpoints G (zeroEdges φ)).card ≤ 6`, if some pair of distinct nonzero colors `c₁ ≠ c₂`
has **two distinct `(c₁, c₂)`-Kempe components** each intersecting `edgeEndpoints G (zeroEdges φ)`
in at least `2` vertices, then `weakOddness G ≤ 2` and `G` admits a nowhere-zero integer `5`-flow. -/
theorem weakOddness_le_two_and_fiveFlow_of_two_kempeJoins
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hbr : IsBridgeless G) (hcubic : IsLooplessCubic G)
    {φ : E → ZMod 2 × ZMod 2} (hφ : IsCirculation G φ)
    (hmatch : ∀ w : V, (incidentEdges G w ∩ zeroEdges φ).card ≤ 1)
    (hD_le6 : (edgeEndpoints G (zeroEdges φ)).card ≤ 6)
    {c₁ c₂ : ZMod 2 × ZMod 2} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (h12 : c₁ ≠ c₂)
    {u₁ u₂ : V}
    (hK_ne : compOf G (kempeEdges φ c₁ c₂) u₁ ≠ compOf G (kempeEdges φ c₁ c₂) u₂)
    (hK1_ge2 : 2 ≤ (compOf G (kempeEdges φ c₁ c₂) u₁ ∩ edgeEndpoints G (zeroEdges φ)).card)
    (hK2_ge2 : 2 ≤ (compOf G (kempeEdges φ c₁ c₂) u₂ ∩ edgeEndpoints G (zeroEdges φ)).card) :
    weakOddness G ≤ 2 ∧ HasNowhereZeroIntFlow G 5 := by
  set F := kempeEdges φ c₁ c₂
  set D := edgeEndpoints G (zeroEdges φ)
  set K₁ := compOf G F u₁
  set K₂ := compOf G F u₂
  set OddC := (factorComponents G F).filter (fun C => Odd C.card)
  set R := OddC \ ({K₁, K₂} : Finset (Finset V))
  set B := insert K₁ (insert K₂ R)
  have hK1_fc : K₁ ∈ factorComponents G F := Finset.mem_image_of_mem _ (Finset.mem_univ u₁)
  have hK2_fc : K₂ ∈ factorComponents G F := Finset.mem_image_of_mem _ (Finset.mem_univ u₂)
  have hB_sub_fc : B ⊆ factorComponents G F := by
    intro C hC
    rcases Finset.mem_insert.mp hC with rfl | hC'
    · exact hK1_fc
    · rcases Finset.mem_insert.mp hC' with rfl | hCR
      · exact hK2_fc
      · exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hCR).1).1
  have hfc_disj : ∀ C₁ ∈ factorComponents G F, ∀ C₂ ∈ factorComponents G F,
      C₁ ≠ C₂ → Disjoint C₁ C₂ := by
    intro C₁ h1 C₂ h2 hne
    rcases Finset.mem_image.mp h1 with ⟨x₁, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨x₂, _, rfl⟩
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    exact hne ((compOf_eq_of_mem G F hz1).symm.trans (compOf_eq_of_mem G F hz2))
  have hsum_le_D : (∑ C ∈ B, (C ∩ D).card) ≤ D.card := by
    have hbi_eq : (B.biUnion (fun C => C ∩ D)).card = ∑ C ∈ B, (C ∩ D).card := by
      apply Finset.card_biUnion
      intro C₁ h1 C₂ h2 hne
      dsimp [Function.onFun]
      exact (hfc_disj C₁ (hB_sub_fc h1) C₂ (hB_sub_fc h2) hne).mono
        Finset.inter_subset_left Finset.inter_subset_left
    rw [← hbi_eq]
    refine Finset.card_le_card fun z hz => ?_
    rcases Finset.mem_biUnion.mp hz with ⟨_, _, hzCD⟩
    exact (Finset.mem_inter.mp hzCD).2
  have hK1_not_ins : K₁ ∉ insert K₂ R := by
    intro hm
    rcases Finset.mem_insert.mp hm with h12eq | h1R
    · exact hK_ne h12eq
    · exact (Finset.mem_sdiff.mp h1R).2 (by simp)
  have hK2_not_R : K₂ ∉ R := fun hm => (Finset.mem_sdiff.mp hm).2 (by simp)
  have hsum_split :
      (∑ C ∈ B, (C ∩ D).card) =
        (K₁ ∩ D).card + (K₂ ∩ D).card + ∑ C ∈ R, (C ∩ D).card := by
    rw [Finset.sum_insert hK1_not_ins, Finset.sum_insert hK2_not_R, add_assoc]
  have hOddC_inter_odd : ∀ C ∈ OddC, Odd (C ∩ D).card := by
    intro C hC
    rcases Finset.mem_filter.mp hC with ⟨hC_fc, hC_odd⟩
    rcases Finset.mem_image.mp hC_fc with ⟨w, _, rfl⟩
    exact (odd_card_kempeComp_iff_odd_inter_zeroEndpoints hcubic hφ hmatch hc₁ c₂ w).mp hC_odd
  have hR_sum : R.card ≤ ∑ C ∈ R, (C ∩ D).card := by
    calc
      R.card = ∑ _C ∈ R, 1 := by simp
      _ ≤ ∑ C ∈ R, (C ∩ D).card := by
        refine Finset.sum_le_sum fun C hCR => ?_
        rcases hOddC_inter_odd C (Finset.mem_sdiff.mp hCR).1 with ⟨k, hk⟩
        omega
  have hOddC_le2 : OddC.card ≤ 2 := by
    by_cases h1o : K₁ ∈ OddC <;> by_cases h2o : K₂ ∈ OddC
    · have h1_ge3 : 3 ≤ (K₁ ∩ D).card := by
        rcases hOddC_inter_odd K₁ h1o with ⟨k, hk⟩; omega
      have h2_ge3 : 3 ≤ (K₂ ∩ D).card := by
        rcases hOddC_inter_odd K₂ h2o with ⟨k, hk⟩; omega
      have hsub12 : ({K₁, K₂} : Finset (Finset V)) ⊆ OddC :=
        Finset.insert_subset_iff.mpr ⟨h1o, Finset.singleton_subset_iff.mpr h2o⟩
      have hcard_R : R.card + 2 = OddC.card := by
        have h := Finset.card_sdiff_add_card_eq_card hsub12
        rwa [Finset.card_pair hK_ne] at h
      omega
    · have h1_ge3 : 3 ≤ (K₁ ∩ D).card := by
        rcases hOddC_inter_odd K₁ h1o with ⟨k, hk⟩; omega
      have hR_eq : R = OddC.erase K₁ := by
        ext C
        simp only [R, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
        exact ⟨fun ⟨hC, hn⟩ => ⟨fun h => hn (Or.inl h), hC⟩,
               fun ⟨hne1, hC⟩ => ⟨hC, fun h => h.elim hne1 (fun h2 => h2o (h2 ▸ hC))⟩⟩
      have hcard_R : R.card + 1 = OddC.card := by
        rw [hR_eq, Finset.card_erase_add_one h1o]
      omega
    · have h2_ge3 : 3 ≤ (K₂ ∩ D).card := by
        rcases hOddC_inter_odd K₂ h2o with ⟨k, hk⟩; omega
      have hR_eq : R = OddC.erase K₂ := by
        ext C
        simp only [R, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
        exact ⟨fun ⟨hC, hn⟩ => ⟨fun h => hn (Or.inr h), hC⟩,
               fun ⟨hne2, hC⟩ => ⟨hC, fun h => h.elim (fun h1 => h1o (h1 ▸ hC)) hne2⟩⟩
      have hcard_R : R.card + 1 = OddC.card := by
        rw [hR_eq, Finset.card_erase_add_one h2o]
      omega
    · have hR_eq : R = OddC := by
        ext C
        simp only [R, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun h => h.1,
               fun hC => ⟨hC, fun h => h.elim (fun h1 => h1o (h1 ▸ hC)) (fun h2 => h2o (h2 ▸ hC))⟩⟩
      have hcard_R : R.card = OddC.card := congrArg Finset.card hR_eq
      omega
  have hwo2 : weakOddness G ≤ 2 :=
    weakOddness_le_of_hasWeakOddnessLe ⟨F, isEvenFactor_kempeEdges hcubic hφ hc₁ hc₂ h12, hOddC_le2⟩
  exact ⟨hwo2, hasNowhereZeroIntFlow_five_of_isBridgeless_of_weakOddness_le_two hbr hcubic hwo2⟩

/-! ### Global Color Automorphisms (`Aut(ZMod 2 × ZMod 2)`) and Local Kempe Partner Accounting -/

private lemma kSwap_invol (p q x : ZMod 2 × ZMod 2) :
    kleinSwap p q (kleinSwap p q x) = x := by
  dsimp [kleinSwap]
  by_cases hxp : x = p
  · rw [hxp]
    by_cases hqp : q = p <;> simp [hqp]
  · by_cases hxq : x = q
    · rw [hxq]
      have hqp : q ≠ p := fun h => hxp (hxq.trans h)
      simp [hqp]
    · simp [hxp, hxq]

private lemma kSwap_self_l (p q : ZMod 2 × ZMod 2) : kleinSwap p q p = q := by
  dsimp [kleinSwap]; simp

private lemma kSwap_self_r (p q : ZMod 2 × ZMod 2) : kleinSwap p q q = p := by
  dsimp [kleinSwap]
  by_cases hqp : q = p <;> simp [hqp]

/-- Global color transposition `e ↦ kleinSwap p q (φ e)` (`p ≠ 0, q ≠ 0`), acting as a group
automorphism of `ZMod 2 × ZMod 2`. -/
def globalKleinSwap {E : Type} (p q : ZMod 2 × ZMod 2) (φ : E → ZMod 2 × ZMod 2) :
    E → ZMod 2 × ZMod 2 :=
  fun e => kleinSwap p q (φ e)

lemma isCirculation_globalKleinSwap
    {V E : Type} [Fintype E] [DecidableEq V]
    {G : OrientedGraph V E} {φ : E → ZMod 2 × ZMod 2} (hφ : IsCirculation G φ)
    {p q : ZMod 2 × ZMod 2} (hp : p ≠ 0) (hq : q ≠ 0) :
    IsCirculation G (globalKleinSwap p q φ) := by
  have hsum_map : ∀ S : Finset E,
      (∑ e ∈ S, kleinSwap p q (φ e)) = kleinSwap p q (∑ e ∈ S, φ e) := by
    intro S
    classical
    induction S using Finset.induction_on with
    | empty =>
      simp [kleinSwap_zero p q hp hq]
    | @insert e S he ih =>
      rw [Finset.sum_insert he, Finset.sum_insert he, ih, kleinSwap_add p q hp hq]
  intro v
  dsimp [globalKleinSwap]
  rw [hsum_map, hsum_map, hφ v]

lemma zeroEdges_globalKleinSwap
    {E : Type} [Fintype E] (φ : E → ZMod 2 × ZMod 2)
    {p q : ZMod 2 × ZMod 2} (hp : p ≠ 0) (hq : q ≠ 0) :
    zeroEdges (globalKleinSwap p q φ) = zeroEdges φ := by
  ext e
  rw [zeroEdges, zeroEdges, Finset.mem_filter, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, globalKleinSwap]
  exact kleinSwap_eq_zero_iff p q hp hq (φ e)

lemma partnerVerts_globalKleinSwap
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) (φ : E → ZMod 2 × ZMod 2)
    {p q : ZMod 2 × ZMod 2} (hp : p ≠ 0) (hq : q ≠ 0) (c : ZMod 2 × ZMod 2) :
    partnerVerts G (globalKleinSwap p q φ) c = partnerVerts G φ (kleinSwap p q c) := by
  have hcol : colorEdges (globalKleinSwap p q φ) c = colorEdges φ (kleinSwap p q c) := by
    ext e
    simp only [colorEdges, Finset.mem_filter, Finset.mem_univ, true_and]
    change kleinSwap p q (φ e) = c ↔ φ e = kleinSwap p q c
    exact ⟨fun h => by rw [← h, kSwap_invol], fun h => by rw [h, kSwap_invol]⟩
  simp only [partnerVerts, zeroEdges_globalKleinSwap φ hp hq, hcol]

/-- Exact transformation of `partnerVerts G _ c` under a local `(a, c)`-Kempe component swap at `u`:
`partnerVerts G (kempeSwapComponent G φ a c u) c = (partnerVerts G φ c \ K) ∪ (partnerVerts G φ a ∩ K)`. -/
lemma partnerVerts_kempeSwapComponent_right
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G)
    {φ : E → ZMod 2 × ZMod 2} (hφ : IsCirculation G φ)
    (hmatch : ∀ w : V, (incidentEdges G w ∩ zeroEdges φ).card ≤ 1)
    {a c : ZMod 2 × ZMod 2} (ha : a ≠ 0) (hc : c ≠ 0) (u : V) :
    let K := compOf G (kempeEdges φ a c) u
    partnerVerts G (kempeSwapComponent G φ a c u) c =
      (partnerVerts G φ c \ K) ∪ (partnerVerts G φ a ∩ K) := by
  intro K
  set φ' := kempeSwapComponent G φ a c u
  have hφ' : IsCirculation G φ' := isCirculation_kempeSwapComponent hφ ha hc u
  have hZ' : zeroEdges φ' = zeroEdges φ := zeroEdges_kempeSwapComponent G φ ha hc u
  have hK' : kempeEdges φ' a c = kempeEdges φ a c := kempeEdges_kempeSwapComponent G φ a c u
  ext v
  rw [mem_partnerVerts_iff hc, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter,
    mem_partnerVerts_iff hc, mem_partnerVerts_iff ha, hZ']
  by_cases hvK : v ∈ K
  · simp only [hvK, not_true_eq_false, and_false, and_true, false_or]
    constructor
    · rintro ⟨hvD, hpc'⟩
      refine ⟨hvD, ?_⟩
      have hvK' : v ∈ compOf G (kempeEdges φ' a c) u := by rwa [hK']
      have hback := hasPartnerColor_kempeSwapComponent_mem ha hc hvK' hpc'
      rw [kSwap_self_r a c] at hback
      have invol_φ : kempeSwapComponent G φ' a c u = φ := by
        funext e
        have hdef : ∀ ψ : E → ZMod 2 × ZMod 2,
            kempeSwapComponent G ψ a c u e =
              if e ∈ kempeEdges ψ a c ∧ G.src e ∈ compOf G (kempeEdges ψ a c) u then
                kleinSwap a c (ψ e)
              else ψ e := by
          intro ψ
          dsimp [kempeSwapComponent]
          by_cases h : e ∈ kempeEdges ψ a c ∧ G.src e ∈ compOf G (kempeEdges ψ a c) u <;> simp [h]
        rw [hdef φ', hK', show φ' e = kempeSwapComponent G φ a c u e from rfl, hdef φ]
        split_ifs with h
        · exact kSwap_invol a c (φ e)
        · rfl
      rwa [invol_φ] at hback
    · rintro ⟨hvD, hpa⟩
      refine ⟨hvD, ?_⟩
      have hfwd := hasPartnerColor_kempeSwapComponent_mem ha hc hvK hpa
      rwa [kSwap_self_l a c] at hfwd
  · simp only [hvK, not_false_eq_true, and_true, and_false, or_false]
    constructor
    · rintro ⟨hvD, hpc'⟩
      refine ⟨hvD, ?_⟩
      rcases exists_hasPartnerColor_of_zeroDeg_eq_one hcubic hφ
          (zeroDeg_eq_one_of_mem_matching hmatch hvD) with ⟨cv, hcv, _⟩
      have hcv' : HasPartnerColor G φ' v cv :=
        hasPartnerColor_kempeSwapComponent_notMem a c hvK hcv
      have heq_c : cv = c := by
        by_contra hne
        have hne' : c ≠ cv := fun h => hne h.symm
        have hv1' : (incidentEdges G v ∩ zeroEdges φ').card = 1 := by
          rw [hZ']; exact zeroDeg_eq_one_of_mem_matching hmatch hvD
        have h0 := card_colorEdges_zero_of_zeroDeg_one_hasPartnerColor_ne
          hcubic hφ' hv1' hcv' hc hne'
        have h2 := hpc'.2
        omega
      exact heq_c ▸ hcv
    · rintro ⟨hvD, hpc⟩
      exact ⟨hvD, hasPartnerColor_kempeSwapComponent_notMem a c hvK hpc⟩

/-- **One-Step Partner-Multiplicity Increase Lemma (`|D_a| = 2 → ∃ u, |D_c| + 1 ≤ |D_c'|`)**:
on a bridgeless loopless cubic multigraph `G` with `¬ HasNowhereZeroIntFlow G 5` and a minimal
`3 K_2`-matching Klein-four circulation `φ` (`|Z(φ)| = 3`, `|D| = 6`), if
`(partnerVerts G φ a).card = 2` and `(a, c)` admits a Kempe join on `D`, then a single
`(a, c)`-Kempe component swap strictly increases `(partnerVerts G _ c).card`. -/
theorem exists_kempeSwap_increase_partnerVerts_of_card_two
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hbr : IsBridgeless G) (hcubic : IsLooplessCubic G)
    (hno5 : ¬ HasNowhereZeroIntFlow G 5)
    {φ : E → ZMod 2 × ZMod 2} (hφ : IsCirculation G φ)
    (hmin : (zeroEdges φ).card = flowResistance G)
    (hZ3 : (zeroEdges φ).card = 3)
    (hmatch : ∀ w : V, (incidentEdges G w ∩ zeroEdges φ).card ≤ 1)
    (hD6 : (edgeEndpoints G (zeroEdges φ)).card = 6)
    {a c : ZMod 2 × ZMod 2} (ha : a ≠ 0) (hc : c ≠ 0) (hac : a ≠ c)
    (ha_card2 : (partnerVerts G φ a).card = 2)
    (hjoin : ∃ x ∈ edgeEndpoints G (zeroEdges φ),
      ∃ y ∈ edgeEndpoints G (zeroEdges φ),
        x ≠ y ∧ y ∈ compOf G (kempeEdges φ a c) x) :
    ∃ u : V,
      (partnerVerts G φ c).card + 1 ≤
        (partnerVerts G (kempeSwapComponent G φ a c u) c).card := by
  set D := edgeEndpoints G (zeroEdges φ)
  rcases hjoin with ⟨x, hxD, y, hyD, hxy, hy_in_x⟩
  set K₀ := compOf G (kempeEdges φ a c) x
  have hK₀_ge2 : 2 ≤ (K₀ ∩ D).card := by
    have hsub : ({x, y} : Finset V) ⊆ K₀ ∩ D := by
      intro w hw
      rcases Finset.mem_insert.mp hw with hwx | hwy
      · rw [hwx]; exact Finset.mem_inter.mpr ⟨mem_compOf_self G _ x, hxD⟩
      · rw [Finset.mem_singleton.mp hwy]
        exact Finset.mem_inter.mpr ⟨hy_in_x, hyD⟩
    simpa [Finset.card_pair hxy] using Finset.card_le_card hsub
  have hK₀_le3 : (K₀ ∩ D).card ≤ 3 := by
    have hle := card_kempeComp_inter_zeroEndpoints_le_of_minimal hcubic.1 hφ hmin ha hc hac x
    change (K₀ ∩ D).card ≤ (zeroEdges φ).card at hle
    omega
  by_cases hsub_a : partnerVerts G φ a ⊆ K₀
  · refine ⟨x, ?_⟩
    rw [partnerVerts_kempeSwapComponent_right hcubic hφ hmatch ha hc x]
    have hdisj_u : Disjoint (partnerVerts G φ c \ K₀) (partnerVerts G φ a ∩ K₀) := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      exact (Finset.mem_sdiff.mp hw1).2 (Finset.mem_inter.mp hw2).2
    rw [Finset.card_union_of_disjoint hdisj_u]
    have ha_inter : partnerVerts G φ a ∩ K₀ = partnerVerts G φ a :=
      Finset.inter_eq_left.mpr hsub_a
    rw [ha_inter, ha_card2]
    have hac_disj : Disjoint (partnerVerts G φ a ∩ K₀) (partnerVerts G φ c ∩ K₀) :=
      (partnerVerts_disjoint_of_ne hcubic hφ hmatch ha hc hac).mono
        Finset.inter_subset_left Finset.inter_subset_left
    have hac_sub : (partnerVerts G φ a ∩ K₀) ∪ (partnerVerts G φ c ∩ K₀) ⊆ K₀ ∩ D := by
      intro w hw
      rcases Finset.mem_union.mp hw with hwa | hwc
      · exact Finset.mem_inter.mpr
          ⟨(Finset.mem_inter.mp hwa).2, (Finset.mem_filter.mp (Finset.mem_inter.mp hwa).1).1⟩
      · exact Finset.mem_inter.mpr
          ⟨(Finset.mem_inter.mp hwc).2, (Finset.mem_filter.mp (Finset.mem_inter.mp hwc).1).1⟩
    have hc_inter_le1 : (partnerVerts G φ c ∩ K₀).card ≤ 1 := by
      have hcard_u := (Finset.card_union_of_disjoint hac_disj).symm.trans_le
        ((Finset.card_le_card hac_sub).trans hK₀_le3)
      rw [ha_inter, ha_card2] at hcard_u
      omega
    have hpart_c : (partnerVerts G φ c \ K₀).card + (partnerVerts G φ c ∩ K₀).card =
        (partnerVerts G φ c).card :=
      Finset.card_sdiff_add_card_inter _ _
    omega
  · rcases Finset.not_subset.mp hsub_a with ⟨u, hu_a, hu_notK₀⟩
    refine ⟨u, ?_⟩
    set Ku := compOf G (kempeEdges φ a c) u
    have huD : u ∈ D := (Finset.mem_filter.mp hu_a).1
    have hKu_ne : K₀ ≠ Ku := fun heq => hu_notK₀ (heq ▸ mem_compOf_self G _ u)
    have hKu_le1 : (Ku ∩ D).card ≤ 1 := by
      by_contra hgt1
      have hge2 : 2 ≤ (Ku ∩ D).card := by omega
      exact hno5 (weakOddness_le_two_and_fiveFlow_of_two_kempeJoins
        hbr hcubic hφ hmatch hD6.le ha hc hac hKu_ne hK₀_ge2 hge2).2
    have hKu_eq : Ku ∩ D = {u} := by
      apply (Finset.eq_of_subset_of_card_le
        (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨mem_compOf_self G _ u, huD⟩))
        (by simpa using hKu_le1)).symm
    rw [partnerVerts_kempeSwapComponent_right hcubic hφ hmatch ha hc u]
    have hdisj_u : Disjoint (partnerVerts G φ c \ Ku) (partnerVerts G φ a ∩ Ku) := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      exact (Finset.mem_sdiff.mp hw1).2 (Finset.mem_inter.mp hw2).2
    rw [Finset.card_union_of_disjoint hdisj_u]
    have hc_inter_empty : partnerVerts G φ c ∩ Ku = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro w hw
      rcases Finset.mem_inter.mp hw with ⟨hw_c, hw_Ku⟩
      have hw_in : w ∈ Ku ∩ D := Finset.mem_inter.mpr ⟨hw_Ku, (Finset.mem_filter.mp hw_c).1⟩
      rw [hKu_eq, Finset.mem_singleton] at hw_in
      subst hw_in
      exact Finset.disjoint_left.mp
        (partnerVerts_disjoint_of_ne hcubic hφ hmatch ha hc hac) hu_a hw_c
    have ha_inter_u : partnerVerts G φ a ∩ Ku = {u} := by
      ext w
      simp only [Finset.mem_inter, Finset.mem_singleton]
      refine ⟨fun ⟨hw_a, hw_Ku⟩ => ?_, fun h => h ▸ ⟨hu_a, mem_compOf_self G _ u⟩⟩
      have hw_in : w ∈ Ku ∩ D := Finset.mem_inter.mpr ⟨hw_Ku, (Finset.mem_filter.mp hw_a).1⟩
      rwa [hKu_eq, Finset.mem_singleton] at hw_in
    have hpart_c : (partnerVerts G φ c \ Ku).card + (partnerVerts G φ c ∩ Ku).card =
        (partnerVerts G φ c).card :=
      Finset.card_sdiff_add_card_inter _ _
    rw [hc_inter_empty, Finset.card_empty] at hpart_c
    rw [ha_inter_u, Finset.card_singleton]
    omega

end TruthMines.TutteFiveFlowConjecture
