import TruthMines.TutteFiveFlowConjecture.CubicHubClawSetup
import TruthMines.TutteFiveFlowConjecture.OddnessTwoFiveFlow

/-!
# Unified Hub-Claw Kempe-Trail `ω(G) ≤ 2` Switching Theorem

Proves `hasOddnessLe_two_of_hubClaw_trail`, `exists_trail_avoid_other_of_trail`, and
`hasOddnessLe_two_of_hubClaw_kempeJoin`: whenever two neighbor leaves of a `K_{1,3}` hub-claw
Klein-four circulation `φ` are Kempe-joined (in either the same-color or distinct-color regime),
`HasOddnessLe G 2` holds (forcing `oddness G ≤ 2` and an unconditional nowhere-zero `5`-flow
on every bridgeless cubic graph).
-/

set_option autoImplicit false

namespace TruthMines.TutteFiveFlowConjecture

open scoped BigOperators
open TruthMines.TutteFiveFlowUnitVectors

private lemma zmod2_le2_eq1 {n : ℕ} (hle : n ≤ 2) (h1 : (n : ZMod 2) = 1) : n = 1 := by
  have : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases this with rfl | rfl | rfl
  · exact False.elim (zero_ne_one h1)
  · rfl
  · exfalso; revert h1; decide

private lemma zmod2_le2_eq0 {n : ℕ} (hle : n ≤ 2) (h0 : (n : ZMod 2) = 0) : n = 0 ∨ n = 2 := by
  have : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases this with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact False.elim (one_ne_zero h0)
  · exact Or.inr rfl

private lemma card_sdiff_symm_left {E : Type} [DecidableEq E] {X Y : Finset E} (h : Y ⊆ X) :
    ((X \ Y) ∪ (Y \ X)).card = X.card - Y.card := by
  have h0 : Y \ X = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr h
  rw [h0, Finset.union_empty]
  have hu : (X \ Y) ∪ Y = X := Finset.sdiff_union_of_subset h
  have hc := Finset.card_union_of_disjoint (Finset.sdiff_disjoint (s := Y) (t := X))
  rw [hu] at hc; omega

private lemma card_sdiff_symm_right {E : Type} [DecidableEq E] {X Y : Finset E} (h : X ⊆ Y) :
    ((X \ Y) ∪ (Y \ X)).card = Y.card - X.card := by
  rw [Finset.union_comm]; exact card_sdiff_symm_left h

/-- **Unified Hub-Claw Kempe-Trail `HasOddnessLe G 2` Theorem**:
for any `K_{1,3}` hub-claw Klein-four circulation `φ` (`IsHubClawZero G φ h e₁ e₂ e₃ u₁ u₂ u₃`),
if `u₁` has partner color `a`, `u₂` has partner color `c₂ ∈ {a, c*}`, `u₃` has partner color
`c₃ ≠ c*` (`a ≠ 0`, `c* ≠ 0`, `a ≠ c*`), and `T` is a trail from `u₁` to `u₂` in
`kempeEdges φ a c* \ incidentEdges G u₃`, then `HasOddnessLe G 2` holds (so `oddness G ≤ 2`). -/
theorem hasOddnessLe_two_of_hubClaw_trail
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G)
    {φ : E → ZMod 2 × ZMod 2} (hφ : IsCirculation G φ)
    {h : V} {e₁ e₂ e₃ : E} {u₁ u₂ u₃ : V}
    (hc : IsHubClawZero G φ h e₁ e₂ e₃ u₁ u₂ u₃)
    {a cStar c₂ c₃ : ZMod 2 × ZMod 2}
    (ha : a ≠ 0) (hcs : cStar ≠ 0) (hacs : a ≠ cStar)
    (hu₁ : HasPartnerColor G φ u₁ a)
    (hu₂ : HasPartnerColor G φ u₂ c₂)
    (hu₃ : HasPartnerColor G φ u₃ c₃)
    (hc₂_cases : c₂ = a ∨ c₂ = cStar)
    (hc₃_ne : c₃ ≠ cStar)
    (T : Trail G (kempeEdges φ a cStar \ incidentEdges G u₃) u₁ u₂) :
    HasOddnessLe G 2 := by
  rcases hc.hub_ne_leaves hcubic.1 with ⟨hh1, hh2, hh3⟩
  rcases hc.inter_zeroEdges_leaves hcubic.1 with ⟨hz1, hz2, hz3⟩
  have h1_card : (incidentEdges G u₁ ∩ zeroEdges φ).card = 1 := by rw [hz1]; simp
  have h2_card : (incidentEdges G u₂ ∩ zeroEdges φ).card = 1 := by rw [hz2]; simp
  have h3_card : (incidentEdges G u₃ ∩ zeroEdges φ).card = 1 := by rw [hz3]; simp
  have he₁_zero : φ e₁ = 0 := by
    have hm : e₁ ∈ zeroEdges φ := by rw [hc.zero_eq, hc.inc_h]; simp
    exact (Finset.mem_filter.mp hm).2
  have he₂_zero : φ e₂ = 0 := by
    have hm : e₂ ∈ zeroEdges φ := by rw [hc.zero_eq, hc.inc_h]; simp
    exact (Finset.mem_filter.mp hm).2
  have he₃_zero : φ e₃ = 0 := by
    have hm : e₃ ∈ zeroEdges φ := by rw [hc.zero_eq, hc.inc_h]; simp
    exact (Finset.mem_filter.mp hm).2
  have hT_sub : T.edgeSet ⊆ kempeEdges φ a cStar \ incidentEdges G u₃ := T.edgeSet_subset
  have hT_kempe : T.edgeSet ⊆ kempeEdges φ a cStar := hT_sub.trans Finset.sdiff_subset
  let B := colorEdges φ cStar
  let K := (B \ T.edgeSet) ∪ (T.edgeSet \ B)
  let M := insert e₃ K
  have he₃_inc_iff := inc_iff_of_ep hc.ep3
  have he₃_not_K : e₃ ∉ K := by
    intro hm
    simp only [K, B, colorEdges, Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter,
      Finset.mem_univ, true_and] at hm
    rcases hm with ⟨hcol, _⟩ | ⟨ht, _⟩
    · exact hcs (hcol.symm.trans he₃_zero)
    · have hk := hT_kempe ht
      simp only [kempeEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      rcases hk with hcol | hcol
      · exact ha (hcol.symm.trans he₃_zero)
      · exact hcs (hcol.symm.trans he₃_zero)
  have hK_inter : ∀ v : V,
      incidentEdges G v ∩ K =
        ((incidentEdges G v ∩ B) \ (incidentEdges G v ∩ T.edgeSet)) ∪
        ((incidentEdges G v ∩ T.edgeSet) \ (incidentEdges G v ∩ B)) := by
    intro v; ext e; simp only [K, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]; tauto
  have hEven : IsEvenFactor G (kempeEdges φ a cStar) :=
    isEvenFactor_kempeEdges hcubic hφ ha hcs hacs
  have hle2_T : ∀ v : V, (incidentEdges G v ∩ T.edgeSet).card ≤ 2 := by
    intro v
    have hle := Finset.card_le_card (Finset.inter_subset_inter_left (s := incidentEdges G v) hT_kempe)
    rcases hEven v with h0 | h2 <;> omega
  have hM : IsOneFactor G M := by
    intro v
    by_cases hv3 : v = h ∨ v = u₃
    · have he₃_in : e₃ ∈ incidentEdges G v := (he₃_inc_iff v).mpr hv3
      have hins : incidentEdges G v ∩ M = insert e₃ (incidentEdges G v ∩ K) := by
        ext e; simp only [M, Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨hi, rfl | hk⟩; exact Or.inl rfl; exact Or.inr ⟨hi, hk⟩
        · rintro (rfl | ⟨hi, hk⟩); exact ⟨he₃_in, Or.inl rfl⟩; exact ⟨hi, Or.inr hk⟩
      have hnot_i : e₃ ∉ incidentEdges G v ∩ K := fun hm => he₃_not_K (Finset.mem_inter.mp hm).2
      rw [hins, Finset.card_insert_of_notMem hnot_i, hK_inter v]
      have hX0 : incidentEdges G v ∩ B = ∅ := by
        rcases hv3 with rfl | rfl
        · rw [Finset.eq_empty_iff_forall_notMem]
          intro e he
          rcases Finset.mem_inter.mp he with ⟨hinc_v, heB⟩
          rw [← hc.zero_eq] at hinc_v
          exact hcs ((Finset.mem_filter.mp heB).2.symm.trans (Finset.mem_filter.mp hinc_v).2)
        · rw [← Finset.card_eq_zero]
          exact card_colorEdges_zero_of_zeroDeg_one_hasPartnerColor_ne hcubic hφ h3_card hu₃ hcs hc₃_ne.symm
      have hY0 : incidentEdges G v ∩ T.edgeSet = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro e he
        rcases Finset.mem_inter.mp he with ⟨hinc_v, heT⟩
        rcases hv3 with rfl | rfl
        · rw [← hc.zero_eq] at hinc_v
          have he0 := (Finset.mem_filter.mp hinc_v).2
          rcases (Finset.mem_filter.mp (hT_kempe heT)).2 with hca | hcb
          · exact ha (hca.symm.trans he0)
          · exact hcs (hcb.symm.trans he0)
        · exact (Finset.mem_sdiff.mp (hT_sub heT)).2 hinc_v
      simp [hX0, hY0]
    · have he₃_nin : e₃ ∉ incidentEdges G v := fun hm => hv3 ((he₃_inc_iff v).mp hm)
      have hins : incidentEdges G v ∩ M = incidentEdges G v ∩ K := by
        ext e; simp only [M, Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨hi, rfl | hk⟩; exact False.elim (he₃_nin hi); exact ⟨hi, hk⟩
        · rintro ⟨hi, hk⟩; exact ⟨hi, Or.inr hk⟩
      rw [hins, hK_inter v]
      by_cases hv1 : v = u₁
      · subst hv1
        have hX0 : incidentEdges G v ∩ B = ∅ := by
          rw [← Finset.card_eq_zero]
          exact card_colorEdges_zero_of_zeroDeg_one_hasPartnerColor_ne hcubic hφ h1_card hu₁ hcs hacs.symm
        have hpar := card_incidentEdges_inter_trail_zmod2 hcubic.1 T v
        simp only [↓reduceIte, hc.ne12_u.symm, add_zero] at hpar
        have hY1 : (incidentEdges G v ∩ T.edgeSet).card = 1 := zmod2_le2_eq1 (hle2_T v) hpar
        simp [hX0, hY1]
      · by_cases hv2 : v = u₂
        · subst hv2
          have hpar := card_incidentEdges_inter_trail_zmod2 hcubic.1 T v
          simp only [hc.ne12_u, ↓reduceIte, zero_add] at hpar
          have hY1 : (incidentEdges G v ∩ T.edgeSet).card = 1 := zmod2_le2_eq1 (hle2_T v) hpar
          rcases hc₂_cases with rfl | rfl
          · have hX0 : incidentEdges G v ∩ B = ∅ := by
              rw [← Finset.card_eq_zero]
              exact card_colorEdges_zero_of_zeroDeg_one_hasPartnerColor_ne hcubic hφ h2_card hu₂ hcs hacs.symm
            simp [hX0, hY1]
          · have hXa0 : incidentEdges G v ∩ colorEdges φ a = ∅ := by
              rw [← Finset.card_eq_zero]
              exact card_colorEdges_zero_of_zeroDeg_one_hasPartnerColor_ne hcubic hφ h2_card hu₂ ha hacs
            have hY_sub_X : incidentEdges G v ∩ T.edgeSet ⊆ incidentEdges G v ∩ B := by
              intro e he
              rcases Finset.mem_inter.mp he with ⟨hinc_v, heT⟩
              refine Finset.mem_inter.mpr ⟨hinc_v, ?_⟩
              rcases (Finset.mem_filter.mp (hT_kempe heT)).2 with hca | hcb
              · exfalso
                have hm : e ∈ incidentEdges G v ∩ colorEdges φ a :=
                  Finset.mem_inter.mpr ⟨hinc_v, Finset.mem_filter.mpr ⟨Finset.mem_univ e, hca⟩⟩
                rw [hXa0] at hm; exact Finset.notMem_empty e hm
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ e, hcb⟩
            rw [card_sdiff_symm_left hY_sub_X, hu₂.2, hY1]
        · have hv_not_D : v ∉ edgeEndpoints G (zeroEdges φ) := by
            rw [hc.edgeEndpoints_eq]; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
          have hX1 : (incidentEdges G v ∩ B).card = 1 :=
            card_incident_colorEdges_of_notMem_zero hcubic hφ hcs hv_not_D
          have hXa1 : (incidentEdges G v ∩ colorEdges φ a).card = 1 :=
            card_incident_colorEdges_of_notMem_zero hcubic hφ ha hv_not_D
          have hkab_eq : incidentEdges G v ∩ kempeEdges φ a cStar =
              (incidentEdges G v ∩ colorEdges φ a) ∪ (incidentEdges G v ∩ B) := by
            ext e; simp [B, kempeEdges, colorEdges, and_or_left]
          have hkab_disj : Disjoint (incidentEdges G v ∩ colorEdges φ a) (incidentEdges G v ∩ B) := by
            rw [Finset.disjoint_left]
            intro e ha_e hb_e
            exact hacs ((Finset.mem_filter.mp (Finset.mem_inter.mp ha_e).2).2.symm.trans
              (Finset.mem_filter.mp (Finset.mem_inter.mp hb_e).2).2)
          have hkab2 : (incidentEdges G v ∩ kempeEdges φ a cStar).card = 2 := by
            rw [hkab_eq, Finset.card_union_of_disjoint hkab_disj, hXa1, hX1]
          have hpar := card_incidentEdges_inter_trail_zmod2 hcubic.1 T v
          have hne1 : u₁ ≠ v := fun heq => hv1 heq.symm
          have hne2 : u₂ ≠ v := fun heq => hv2 heq.symm
          simp only [hne1, hne2, ↓reduceIte, add_zero] at hpar
          rcases zmod2_le2_eq0 (hle2_T v) hpar with hY0 | hY2
          · rw [Finset.card_eq_zero] at hY0; simp [hY0, hX1]
          · have hY_eq : incidentEdges G v ∩ T.edgeSet = incidentEdges G v ∩ kempeEdges φ a cStar :=
              Finset.eq_of_subset_of_card_le (Finset.inter_subset_inter_left hT_kempe) (by omega)
            have hX_sub_Y : incidentEdges G v ∩ B ⊆ incidentEdges G v ∩ T.edgeSet := by
              rw [hY_eq, hkab_eq]; exact Finset.subset_union_right
            rw [card_sdiff_symm_right hX_sub_Y, hY2, hX1]
  let F := Finset.univ \ M
  have hF : IsTwoFactor G F := isTwoFactor_compl_of_isOneFactor hcubic hM
  have hb_prop := klein_third_nonzero a cStar ha hcs hacs
  let b := a + cStar
  have hb0 : b ≠ 0 := hb_prop.1
  have hba : b ≠ a := hb_prop.2.1
  have hbcs : b ≠ cStar := hb_prop.2.2
  have hFb_sub : colorEdges φ b ⊆ F := by
    intro e he
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ e, ?_⟩
    have heb : φ e = b := (Finset.mem_filter.mp he).2
    intro hm
    simp only [M, K, B, colorEdges, Finset.mem_insert, Finset.mem_union, Finset.mem_sdiff,
      Finset.mem_filter, Finset.mem_univ, true_and] at hm
    rcases hm with rfl | (⟨hcol, _⟩ | ⟨ht, _⟩)
    · exact hb0 (heb.symm.trans he₃_zero)
    · exact hbcs (heb.symm.trans hcol)
    · rcases (Finset.mem_filter.mp (hT_kempe ht)).2 with hca | hcb
      · exact hba (heb.symm.trans hca)
      · exact hbcs (heb.symm.trans hcb)
  have he₁_in_F : e₁ ∈ F := by
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ _, ?_⟩
    intro hm
    simp only [M, K, B, colorEdges, Finset.mem_insert, Finset.mem_union, Finset.mem_sdiff,
      Finset.mem_filter, Finset.mem_univ, true_and] at hm
    rcases hm with heq | (⟨hcol, _⟩ | ⟨ht, _⟩)
    · exact hc.ne13_e heq
    · exact hcs (hcol.symm.trans he₁_zero)
    · rcases (Finset.mem_filter.mp (hT_kempe ht)).2 with hca | hcb
      · exact ha (hca.symm.trans he₁_zero)
      · exact hcs (hcb.symm.trans he₁_zero)
  have he₂_in_F : e₂ ∈ F := by
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ _, ?_⟩
    intro hm
    simp only [M, K, B, colorEdges, Finset.mem_insert, Finset.mem_union, Finset.mem_sdiff,
      Finset.mem_filter, Finset.mem_univ, true_and] at hm
    rcases hm with heq | (⟨hcol, _⟩ | ⟨ht, _⟩)
    · exact hc.ne23_e heq
    · exact hcs (hcol.symm.trans he₂_zero)
    · rcases (Finset.mem_filter.mp (hT_kempe ht)).2 with hca | hcb
      · exact ha (hca.symm.trans he₂_zero)
      · exact hcs (hcb.symm.trans he₂_zero)
  have hadj_h1 : AdjIn G F u₁ h := by
    refine ⟨e₁, he₁_in_F, ?_⟩
    have hm1 : u₁ ∈ ({G.src e₁, G.dst e₁} : Finset V) := by rw [hc.ep1]; simp
    have hmh : h ∈ ({G.src e₁, G.dst e₁} : Finset V) := by rw [hc.ep1]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hmh
    rcases hm1 with rfl | rfl <;> rcases hmh with h1 | h2
    · exact False.elim (hh1 h1)
    · exact Or.inl ⟨rfl, h2.symm⟩
    · exact Or.inr ⟨h1.symm, rfl⟩
    · exact False.elim (hh1 h2)
  have hadj_h2 : AdjIn G F u₂ h := by
    refine ⟨e₂, he₂_in_F, ?_⟩
    have hm2 : u₂ ∈ ({G.src e₂, G.dst e₂} : Finset V) := by rw [hc.ep2]; simp
    have hmh : h ∈ ({G.src e₂, G.dst e₂} : Finset V) := by rw [hc.ep2]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm2 hmh
    rcases hm2 with rfl | rfl <;> rcases hmh with h1 | h2
    · exact False.elim (hh2 h1)
    · exact Or.inl ⟨rfl, h2.symm⟩
    · exact Or.inr ⟨h1.symm, rfl⟩
    · exact False.elim (hh2 h2)
  have hhit : ∀ C ∈ factorComponents G F, Odd C.card → (C ∩ ({h, u₃} : Finset V)).Nonempty := by
    intro C hC hodd
    rw [factorComponents, Finset.mem_image] at hC
    rcases hC with ⟨v₀, _, rfl⟩
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hh_not : h ∉ compOf G F v₀ := fun hm =>
      Finset.notMem_empty h (hempty ▸ Finset.mem_inter.mpr ⟨hm, by simp⟩)
    have hu3_not : u₃ ∉ compOf G F v₀ := fun hm =>
      Finset.notMem_empty u₃ (hempty ▸ Finset.mem_inter.mpr ⟨hm, by simp⟩)
    have hu1_not : u₁ ∉ compOf G F v₀ := by
      intro hm
      rw [mem_compOf_iff] at hm
      exact hh_not ((mem_compOf_iff G F v₀ h).mpr (hm.tail hadj_h1))
    have hu2_not : u₂ ∉ compOf G F v₀ := by
      intro hm
      rw [mem_compOf_iff] at hm
      exact hh_not ((mem_compOf_iff G F v₀ h).mpr (hm.tail hadj_h2))
    have hdeg1 : ∀ w ∈ compOf G F v₀, (incidentEdges G w ∩ colorEdges φ b).card = 1 := by
      intro w hw
      have hw_not_D : w ∉ edgeEndpoints G (zeroEdges φ) := by
        rw [hc.edgeEndpoints_eq]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (rfl | rfl | rfl | rfl)
        · exact hh_not hw
        · exact hu1_not hw
        · exact hu2_not hw
        · exact hu3_not hw
      exact card_incident_colorEdges_of_notMem_zero hcubic hφ hb0 hw_not_D
    exact not_odd_card_compOf_of_unit_submatching G F (colorEdges φ b)
      (fun e _ => hcubic.1 e) hFb_sub hdeg1 hodd
  refine ⟨F, hF, ?_⟩
  exact (oddComponentCount_le_card_of_hitting G F ({h, u₃} : Finset V) hhit).trans
    ((Finset.card_insert_le h {u₃}).trans (by simp))

/-- First-hit truncation of an edge-simple `Trail G S x y` against a second target `z`:
if `x ∉ {y, z}`, then `T` restricts to either a trail in `S \ incidentEdges G z` from `x` to `y`
or a trail in `S \ incidentEdges G y` from `x` to `z`. -/
lemma exists_trail_avoid_other_of_trail
    {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} :
    ∀ {S : Finset E} {x y : V},
      Trail G S x y → ∀ {z : V}, y ≠ z → x ≠ y → x ≠ z →
      Nonempty (Trail G (S \ incidentEdges G z) x y) ∨
      Nonempty (Trail G (S \ incidentEdges G y) x z) := by
  intro S x y T
  induction T with
  | nil _ _ =>
    intro _ _ hxy; exact False.elim (hxy rfl)
  | @consFwd S₀ u w y₀ e₀ he₀ hsrc hdst rest ih =>
    intro z hyz huy huz
    have hnot_inc : ∀ t : V, t ≠ u → t ≠ w → e₀ ∉ incidentEdges G t := by
      intro t htu htw hm
      rcases (Finset.mem_filter.mp hm).2 with hd | hs
      · exact htw (hd.symm.trans hdst)
      · exact htu (hs.symm.trans hsrc)
    by_cases hwy : w = y₀
    · subst hwy
      exact Or.inl ⟨Trail.consFwd e₀
        (Finset.mem_sdiff.mpr ⟨he₀, hnot_inc z huz.symm (Ne.symm hyz)⟩)
        hsrc hdst (Trail.nil _ w)⟩
    · by_cases hwz : w = z
      · subst hwz
        exact Or.inr ⟨Trail.consFwd e₀
          (Finset.mem_sdiff.mpr ⟨he₀, hnot_inc y₀ huy.symm (Ne.symm hwy)⟩)
          hsrc hdst (Trail.nil _ w)⟩
      · rcases ih hyz hwy hwz with h1 | h2
        · rcases h1 with ⟨T₁⟩
          have hsub : S₀.erase e₀ \ incidentEdges G z ⊆ (S₀ \ incidentEdges G z).erase e₀ := by
            intro e he
            simp only [Finset.mem_sdiff, Finset.mem_erase] at he ⊢
            exact ⟨he.1.1, he.1.2, he.2⟩
          exact Or.inl ⟨Trail.consFwd e₀
            (Finset.mem_sdiff.mpr ⟨he₀, hnot_inc z huz.symm (Ne.symm hwz)⟩)
            hsrc hdst (T₁.mono hsub)⟩
        · rcases h2 with ⟨T₂⟩
          have hsub : S₀.erase e₀ \ incidentEdges G y₀ ⊆ (S₀ \ incidentEdges G y₀).erase e₀ := by
            intro e he
            simp only [Finset.mem_sdiff, Finset.mem_erase] at he ⊢
            exact ⟨he.1.1, he.1.2, he.2⟩
          exact Or.inr ⟨Trail.consFwd e₀
            (Finset.mem_sdiff.mpr ⟨he₀, hnot_inc y₀ huy.symm (Ne.symm hwy)⟩)
            hsrc hdst (T₂.mono hsub)⟩
  | @consBwd S₀ u w y₀ e₀ he₀ hdst hsrc rest ih =>
    intro z hyz huy huz
    have hnot_inc : ∀ t : V, t ≠ u → t ≠ w → e₀ ∉ incidentEdges G t := by
      intro t htu htw hm
      rcases (Finset.mem_filter.mp hm).2 with hd | hs
      · exact htu (hd.symm.trans hdst)
      · exact htw (hs.symm.trans hsrc)
    by_cases hwy : w = y₀
    · subst hwy
      exact Or.inl ⟨Trail.consBwd e₀
        (Finset.mem_sdiff.mpr ⟨he₀, hnot_inc z huz.symm (Ne.symm hyz)⟩)
        hdst hsrc (Trail.nil _ w)⟩
    · by_cases hwz : w = z
      · subst hwz
        exact Or.inr ⟨Trail.consBwd e₀
          (Finset.mem_sdiff.mpr ⟨he₀, hnot_inc y₀ huy.symm (Ne.symm hwy)⟩)
          hdst hsrc (Trail.nil _ w)⟩
      · rcases ih hyz hwy hwz with h1 | h2
        · rcases h1 with ⟨T₁⟩
          have hsub : S₀.erase e₀ \ incidentEdges G z ⊆ (S₀ \ incidentEdges G z).erase e₀ := by
            intro e he
            simp only [Finset.mem_sdiff, Finset.mem_erase] at he ⊢
            exact ⟨he.1.1, he.1.2, he.2⟩
          exact Or.inl ⟨Trail.consBwd e₀
            (Finset.mem_sdiff.mpr ⟨he₀, hnot_inc z huz.symm (Ne.symm hwz)⟩)
            hdst hsrc (T₁.mono hsub)⟩
        · rcases h2 with ⟨T₂⟩
          have hsub : S₀.erase e₀ \ incidentEdges G y₀ ⊆ (S₀ \ incidentEdges G y₀).erase e₀ := by
            intro e he
            simp only [Finset.mem_sdiff, Finset.mem_erase] at he ⊢
            exact ⟨he.1.1, he.1.2, he.2⟩
          exact Or.inr ⟨Trail.consBwd e₀
            (Finset.mem_sdiff.mpr ⟨he₀, hnot_inc y₀ huy.symm (Ne.symm hwy)⟩)
            hdst hsrc (T₂.mono hsub)⟩

private lemma trail_reflTransGen_symm {V E : Type} [DecidableEq E]
    {G : OrientedGraph V E} :
    ∀ {S : Finset E} {u v : V}, Trail G S u v → Relation.ReflTransGen (AdjIn G S) v u := by
  intro S u v T
  induction T with
  | nil _ u => exact Relation.ReflTransGen.refl
  | @consFwd S₀ u w v e he hsrc hdst _ ih =>
    have ih' : Relation.ReflTransGen (AdjIn G S₀) v w := by
      clear * - ih
      induction ih using Relation.ReflTransGen.head_induction_on with
      | refl => exact Relation.ReflTransGen.refl
      | head hadj _ ih2 =>
        rcases hadj with ⟨e', he', hdir⟩
        exact (Relation.ReflTransGen.single ⟨e', Finset.erase_subset e S₀ he', hdir⟩).trans ih2
    exact ih'.tail ⟨e, he, Or.inr ⟨hsrc, hdst⟩⟩
  | @consBwd S₀ u w v e he hdst hsrc _ ih =>
    have ih' : Relation.ReflTransGen (AdjIn G S₀) v w := by
      clear * - ih
      induction ih using Relation.ReflTransGen.head_induction_on with
      | refl => exact Relation.ReflTransGen.refl
      | head hadj _ ih2 =>
        rcases hadj with ⟨e', he', hdir⟩
        exact (Relation.ReflTransGen.single ⟨e', Finset.erase_subset e S₀ he', hdir⟩).trans ih2
    exact ih'.tail ⟨e, he, Or.inl ⟨hsrc, hdst⟩⟩

/-- **Component-Level Hub-Claw Kempe-Join `HasOddnessLe G 2` Theorem**:
if `IsHubClawZero G φ h e₁ e₂ e₃ u₁ u₂ u₃` has partner colors `a` at `u₁`, `c₂ ∈ {a, c*}` at `u₂`,
and `c₃ ≠ c*` at `u₃` (`a ≠ 0`, `c* ≠ 0`, `a ≠ c*`), and `u₂ ∈ compOf G (kempeEdges φ a c*) u₁`,
then `HasOddnessLe G 2` holds (and hence `oddness G ≤ 2`, yielding an unconditional nowhere-zero
`5`-flow whenever `IsBridgeless G`). -/
theorem hasOddnessLe_two_of_hubClaw_kempeJoin
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G)
    {φ : E → ZMod 2 × ZMod 2} (hφ : IsCirculation G φ)
    {h : V} {e₁ e₂ e₃ : E} {u₁ u₂ u₃ : V}
    (hc : IsHubClawZero G φ h e₁ e₂ e₃ u₁ u₂ u₃)
    {a cStar c₂ c₃ : ZMod 2 × ZMod 2}
    (ha : a ≠ 0) (hcs : cStar ≠ 0) (hacs : a ≠ cStar)
    (hu₁ : HasPartnerColor G φ u₁ a)
    (hu₂ : HasPartnerColor G φ u₂ c₂)
    (hu₃ : HasPartnerColor G φ u₃ c₃)
    (hc₂_cases : c₂ = a ∨ c₂ = cStar)
    (hc₃_ne : c₃ ≠ cStar)
    (hjoin : u₂ ∈ compOf G (kempeEdges φ a cStar) u₁) :
    HasOddnessLe G 2 := by
  rcases nonempty_trail_of_reflTransGen G (kempeEdges φ a cStar)
      ((mem_compOf_iff G _ u₁ u₂).mp hjoin) with ⟨T₀⟩
  rcases exists_trail_avoid_other_of_trail T₀ hc.ne23_u hc.ne12_u hc.ne13_u with h1 | h2
  · rcases h1 with ⟨T₁⟩
    exact hasOddnessLe_two_of_hubClaw_trail hcubic hφ hc ha hcs hacs
      hu₁ hu₂ hu₃ hc₂_cases hc₃_ne T₁
  · rcases h2 with ⟨T₂⟩
    have hc₃_eq_a : c₃ = a := by
      rcases hc.inter_zeroEdges_leaves hcubic.1 with ⟨_, _, hz3⟩
      have h3_card : (incidentEdges G u₃ ∩ zeroEdges φ).card = 1 := by rw [hz3]; simp
      have hle2 : (incidentEdges G u₃ ∩ T₂.edgeSet).card ≤ 2 := by
        have hEven := isEvenFactor_kempeEdges hcubic hφ ha hcs hacs u₃
        have hsub : T₂.edgeSet ⊆ kempeEdges φ a cStar := T₂.edgeSet_subset.trans Finset.sdiff_subset
        have hle := Finset.card_le_card (Finset.inter_subset_inter_left (s := incidentEdges G u₃) hsub)
        rcases hEven with h0 | h2' <;> omega
      have hpar := card_incidentEdges_inter_trail_zmod2 hcubic.1 T₂ u₃
      simp only [hc.ne13_u, ↓reduceIte, zero_add] at hpar
      have h1' : (incidentEdges G u₃ ∩ T₂.edgeSet).card = 1 := zmod2_le2_eq1 hle2 hpar
      rcases Finset.card_pos.mp (by omega : 0 < (incidentEdges G u₃ ∩ T₂.edgeSet).card) with ⟨e, he⟩
      rcases Finset.mem_inter.mp he with ⟨hinc3, heT⟩
      have hk := T₂.edgeSet_subset.trans Finset.sdiff_subset heT
      by_contra hne_a
      rcases (Finset.mem_filter.mp hk).2 with hca | hcb
      · have h0 := Finset.card_eq_zero.mp
          (card_colorEdges_zero_of_zeroDeg_one_hasPartnerColor_ne hcubic hφ h3_card hu₃ ha (Ne.symm hne_a))
        have hm : e ∈ incidentEdges G u₃ ∩ colorEdges φ a :=
          Finset.mem_inter.mpr ⟨hinc3, Finset.mem_filter.mpr ⟨Finset.mem_univ e, hca⟩⟩
        rw [h0] at hm; exact Finset.notMem_empty e hm
      · have h0 := Finset.card_eq_zero.mp
          (card_colorEdges_zero_of_zeroDeg_one_hasPartnerColor_ne hcubic hφ h3_card hu₃ hcs hc₃_ne.symm)
        have hm : e ∈ incidentEdges G u₃ ∩ colorEdges φ cStar :=
          Finset.mem_inter.mpr ⟨hinc3, Finset.mem_filter.mpr ⟨Finset.mem_univ e, hcb⟩⟩
        rw [h0] at hm; exact Finset.notMem_empty e hm
    have hu₃_a : HasPartnerColor G φ u₃ a := hc₃_eq_a ▸ hu₃
    rcases hc₂_cases with hc₂_a | hc₂_cs
    · exact hasOddnessLe_two_of_hubClaw_trail hcubic hφ hc.swap23 ha hcs hacs
        hu₁ hu₃_a (hc₂_a ▸ hu₂) (Or.inl rfl) hacs T₂
    · have hjoin_21 : u₁ ∈ compOf G (kempeEdges φ a cStar) u₂ := by
        have hsymm := compOf_eq_of_mem G _ hjoin
        rw [hsymm]; exact mem_compOf_self G _ u₁
      rcases nonempty_trail_of_reflTransGen G (kempeEdges φ a cStar)
          ((mem_compOf_iff G _ u₂ u₁).mp hjoin_21) with ⟨S₀⟩
      rcases exists_trail_avoid_other_of_trail S₀ hc.ne13_u hc.ne12_u.symm hc.ne23_u with hs1 | hs2
      · rcases hs1 with ⟨S₁⟩
        rcases nonempty_trail_of_reflTransGen G _ (trail_reflTransGen_symm S₁) with ⟨T₁'⟩
        exact hasOddnessLe_two_of_hubClaw_trail hcubic hφ hc ha hcs hacs
          hu₁ (hc₂_cs ▸ hu₂) hu₃_a (Or.inr rfl) hacs T₁'
      · rcases hs2 with ⟨S₂⟩
        rcases nonempty_trail_of_reflTransGen G _ (trail_reflTransGen_symm S₂) with ⟨T₂'⟩
        have hc321 : IsHubClawZero G φ h e₃ e₂ e₁ u₃ u₂ u₁ := hc.swap23.swap12.swap23
        exact hasOddnessLe_two_of_hubClaw_trail hcubic hφ hc321 ha hcs hacs
          hu₃_a (hc₂_cs ▸ hu₂) hu₁ (Or.inr rfl) hacs T₂'

end TruthMines.TutteFiveFlowConjecture
