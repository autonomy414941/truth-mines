module

public import TruthMines.Results.TutteFiveFlowConjecture.KempeSwitching

/-!
# Unified Kempe-Trail `1`-Factor Switching for `|zeroEdges φ| = 2`

Proves the Kempe-trail `1`-factor switching reduction for loopless cubic Klein-four
circulations with exactly two zero edges.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.TutteFiveFlowConjecture

open scoped BigOperators
open TruthMines.Results.TutteFiveFlowUnitVectors

/-! ### Unified Kempe-Trail 1-Factor Switching for `|zeroEdges φ| = 2` -/

private lemma zmod2_cast_le_two_eq_one {n : ℕ} (hle : n ≤ 2) (h1 : (n : ZMod 2) = 1) : n = 1 := by
  have : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases this with rfl | rfl | rfl
  · exfalso; exact zero_ne_one h1
  · rfl
  · exfalso; revert h1; decide

private lemma zmod2_cast_le_two_eq_zero {n : ℕ} (hle : n ≤ 2) (h0 : (n : ZMod 2) = 0) :
    n = 0 ∨ n = 2 := by
  have : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases this with rfl | rfl | rfl
  · exact Or.inl rfl
  · exfalso; exact one_ne_zero h0
  · exact Or.inr rfl

private lemma card_symmDiff_of_subset_left {E : Type} [DecidableEq E] {X Y : Finset E}
    (h : Y ⊆ X) : ((X \ Y) ∪ (Y \ X)).card = X.card - Y.card := by
  have h0 : Y \ X = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr h
  rw [h0, Finset.union_empty]
  have hu : (X \ Y) ∪ Y = X := Finset.sdiff_union_of_subset h
  have hd : Disjoint (X \ Y) Y := Finset.sdiff_disjoint
  have hc := Finset.card_union_of_disjoint hd
  rw [hu] at hc
  omega

lemma sdiff_union_eq {E : Type} [DecidableEq E] (A B C : Finset E) :
    A \ (B ∪ C) = (A \ B) \ C := by
  ext e; simp [and_assoc]

lemma edgeEndpoints_pair_eq {V E : Type} [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) (e₁ e₂ : E) :
    edgeEndpoints G ({e₁, e₂} : Finset E) =
      ({G.src e₁, G.dst e₁} : Finset V) ∪ {G.src e₂, G.dst e₂} := by
  ext v
  simp [edgeEndpoints]

private lemma card_symmDiff_of_subset_right {E : Type} [DecidableEq E] {X Y : Finset E}
    (h : X ⊆ Y) : ((X \ Y) ∪ (Y \ X)).card = Y.card - X.card := by
  rw [Finset.union_comm]
  exact card_symmDiff_of_subset_left h

lemma disjoint_endpoints_of_zeroEdges_pair {V E : Type}
    [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G)
    {φ : E → ZMod 2 × ZMod 2} (hφ : IsCirculation G φ)
    {e₁ e₂ : E} (he₁₂ : e₁ ≠ e₂) (hZ : zeroEdges φ = ({e₁, e₂} : Finset E)) :
    Disjoint ({G.src e₁, G.dst e₁} : Finset V) ({G.src e₂, G.dst e₂} : Finset V) := by
  have hle2 : (zeroEdges φ).card ≤ 2 := by
    rw [hZ, Finset.card_pair he₁₂]
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  have he1_inc : e₁ ∈ incidentEdges G v ∩ zeroEdges φ := by
    rw [Finset.mem_inter, hZ]
    refine ⟨?_, by simp⟩
    rw [Finset.mem_insert, Finset.mem_singleton] at hv1
    simp only [incidentEdges, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hv1 with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
  have he2_inc : e₂ ∈ incidentEdges G v ∩ zeroEdges φ := by
    rw [Finset.mem_inter, hZ]
    refine ⟨?_, by simp⟩
    rw [Finset.mem_insert, Finset.mem_singleton] at hv2
    simp only [incidentEdges, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hv2 with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hvD : v ∈ edgeEndpoints G (zeroEdges φ) :=
    (mem_edgeEndpoints_iff G (zeroEdges φ) v).mpr ⟨e₁, he1_inc⟩
  have h1 := (exists_vertexColor_of_mem_zero_le_two hcubic hφ hle2 hvD).1
  have hsub : ({e₁, e₂} : Finset E) ⊆ incidentEdges G v ∩ zeroEdges φ := by
    intro e he
    rw [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact he1_inc
    · exact he2_inc
  have h2 : 2 ≤ (incidentEdges G v ∩ zeroEdges φ).card := by
    have := Finset.card_le_card hsub
    rwa [Finset.card_pair he₁₂] at this
  omega

/-- **Unified Kempe-Trail 1-Factor Switching Lemma**:
suppose `zeroEdges φ = {e₁, e₂}` (`e₁ ≠ e₂`), `{G.src e₁, G.dst e₁} = {r, s}`,
`{G.src e₂, G.dst e₂} = {p, q}`, `HasPartnerColor G φ p a`, `HasPartnerColor G φ q b` (`a ≠ b`),
`HasPartnerColor G φ r cr`, `HasPartnerColor G φ s cs` with `cr ≠ b` and `cs ≠ b`, and `T` is a
trail in `kempeEdges φ a b \ (incidentEdges G r ∪ incidentEdges G s)` from `p` to `q`. Then
`M := ((colorEdges φ b \ T.edgeSet) ∪ (T.edgeSet \ colorEdges φ b)) ∪ {e₁}` is a `1`-factor whose
complementary `2`-factor has at most `2` odd components (`HasOddnessLe G 2`). -/
lemma hasOddnessLe_two_of_trail_between_zero_endpoints
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G)
    {φ : E → ZMod 2 × ZMod 2} (hφ : IsCirculation G φ)
    {e₁ e₂ : E} (he₁₂ : e₁ ≠ e₂) (hZ : zeroEdges φ = ({e₁, e₂} : Finset E))
    {r s p q : V}
    (he₁_ep : ({G.src e₁, G.dst e₁} : Finset V) = {r, s})
    (he₂_ep : ({G.src e₂, G.dst e₂} : Finset V) = {p, q})
    {a b cr cs : ZMod 2 × ZMod 2}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (hp : HasPartnerColor G φ p a) (hq : HasPartnerColor G φ q b)
    (hr : HasPartnerColor G φ r cr) (hs : HasPartnerColor G φ s cs)
    (hcr_ne : cr ≠ b) (hcs_ne : cs ≠ b)
    (T : Trail G (kempeEdges φ a b \ (incidentEdges G r ∪ incidentEdges G s)) p q) :
    HasOddnessLe G 2 := by
  have hle2 : (zeroEdges φ).card ≤ 2 := by rw [hZ, Finset.card_pair he₁₂]
  have hdisj_ep : Disjoint ({r, s} : Finset V) ({p, q} : Finset V) := by
    rw [← he₁_ep, ← he₂_ep]
    exact disjoint_endpoints_of_zeroEdges_pair hcubic hφ he₁₂ hZ
  have hpq_ne : p ≠ q := by
    have hcard2 : ({p, q} : Finset V).card = 2 := by
      rw [← he₂_ep, Finset.card_pair (hcubic.1 e₂)]
    intro heq; subst heq; simp at hcard2
  have hD_eq : edgeEndpoints G (zeroEdges φ) = ({r, s} : Finset V) ∪ {p, q} := by
    rw [hZ, edgeEndpoints_pair_eq, he₁_ep, he₂_ep]
  have hr_D : r ∈ edgeEndpoints G (zeroEdges φ) := by simp [hD_eq]
  have hs_D : s ∈ edgeEndpoints G (zeroEdges φ) := by simp [hD_eq]
  have hp_D : p ∈ edgeEndpoints G (zeroEdges φ) := by simp [hD_eq]
  have hq_D : q ∈ edgeEndpoints G (zeroEdges φ) := by simp [hD_eq]
  have he₁_zero : φ e₁ = 0 := by
    have hm : e₁ ∈ zeroEdges φ := by simp [hZ]
    exact (Finset.mem_filter.mp hm).2
  have he₂_zero : φ e₂ = 0 := by
    have hm : e₂ ∈ zeroEdges φ := by simp [hZ]
    exact (Finset.mem_filter.mp hm).2
  have hT_sub : T.edgeSet ⊆ kempeEdges φ a b \ (incidentEdges G r ∪ incidentEdges G s) :=
    T.edgeSet_subset
  have hT_kempe : T.edgeSet ⊆ kempeEdges φ a b :=
    hT_sub.trans Finset.sdiff_subset
  let B := colorEdges φ b
  let K := (B \ T.edgeSet) ∪ (T.edgeSet \ B)
  let M := insert e₁ K
  have he₁_not_K : e₁ ∉ K := by
    intro hm
    simp only [K, B, colorEdges, Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter,
      Finset.mem_univ, true_and] at hm
    rcases hm with ⟨hcol, _⟩ | ⟨ht, _⟩
    · exact hb (hcol.symm.trans he₁_zero)
    · have hk := hT_kempe ht
      simp only [kempeEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      rcases hk with hcol | hcol
      · exact ha (hcol.symm.trans he₁_zero)
      · exact hb (hcol.symm.trans he₁_zero)
  have he₁_inc_iff : ∀ v : V, e₁ ∈ incidentEdges G v ↔ (v = r ∨ v = s) := by
    intro v
    have hmem : v ∈ ({G.src e₁, G.dst e₁} : Finset V) ↔ (v = r ∨ v = s) := by
      rw [he₁_ep]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    simp only [incidentEdges, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (rfl | rfl)
      · exact hmem.mp (Or.inr rfl)
      · exact hmem.mp (Or.inl rfl)
    · intro hvs
      rcases hmem.mpr hvs with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl rfl
  have he₂_inc_iff : ∀ v : V, e₂ ∈ incidentEdges G v ↔ (v = p ∨ v = q) := by
    intro v
    have hmem : v ∈ ({G.src e₂, G.dst e₂} : Finset V) ↔ (v = p ∨ v = q) := by
      rw [he₂_ep]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    simp only [incidentEdges, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (rfl | rfl)
      · exact hmem.mp (Or.inr rfl)
      · exact hmem.mp (Or.inl rfl)
    · intro hvp
      rcases hmem.mpr hvp with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl rfl
  have hK_inter :
      ∀ v : V,
        incidentEdges G v ∩ K =
        ((incidentEdges G v ∩ B) \ (incidentEdges G v ∩ T.edgeSet)) ∪
        ((incidentEdges G v ∩ T.edgeSet) \ (incidentEdges G v ∩ B)) := by
    intro v
    ext e
    simp only [K, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
    tauto
  have hEven_ab : IsEvenFactor G (kempeEdges φ a b) :=
    isEvenFactor_kempeEdges hcubic hφ ha hb hab
  have hle2_T : ∀ v : V, (incidentEdges G v ∩ T.edgeSet).card ≤ 2 := by
    intro v
    have hsub_v : incidentEdges G v ∩ T.edgeSet ⊆ incidentEdges G v ∩ kempeEdges φ a b :=
      Finset.inter_subset_inter_left hT_kempe
    have hle := Finset.card_le_card hsub_v
    rcases hEven_ab v with h0 | h2 <;> omega
  have hM : IsOneFactor G M := by
    intro v
    by_cases hvs : v = r ∨ v = s
    · have he₁_in : e₁ ∈ incidentEdges G v := (he₁_inc_iff v).mpr hvs
      have hins : incidentEdges G v ∩ M = insert e₁ (incidentEdges G v ∩ K) := by
        ext e; simp only [M, Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨hi, rfl | hk⟩; exact Or.inl rfl; exact Or.inr ⟨hi, hk⟩
        · rintro (rfl | ⟨hi, hk⟩); exact ⟨he₁_in, Or.inl rfl⟩; exact ⟨hi, Or.inr hk⟩
      have hnot_i : e₁ ∉ incidentEdges G v ∩ K := fun hm => he₁_not_K (Finset.mem_inter.mp hm).2
      rw [hins, Finset.card_insert_of_notMem hnot_i, hK_inter v]
      have hX0 : incidentEdges G v ∩ B = ∅ := by
        rw [← Finset.card_eq_zero]
        rcases hvs with rfl | rfl
        · exact card_colorEdges_zero_of_hasPartnerColor_ne hcubic hφ hle2 hr_D hr hb hcr_ne.symm
        · exact card_colorEdges_zero_of_hasPartnerColor_ne hcubic hφ hle2 hs_D hs hb hcs_ne.symm
      have hY0 : incidentEdges G v ∩ T.edgeSet = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro e he
        rw [Finset.mem_inter] at he
        have hsdiff := hT_sub he.2
        rw [Finset.mem_sdiff, Finset.mem_union] at hsdiff
        rcases hvs with rfl | rfl
        · exact hsdiff.2 (Or.inl he.1)
        · exact hsdiff.2 (Or.inr he.1)
      simp [hX0, hY0]
    · have he₁_nin : e₁ ∉ incidentEdges G v := fun h => hvs ((he₁_inc_iff v).mp h)
      have hins : incidentEdges G v ∩ M = incidentEdges G v ∩ K := by
        ext e; simp only [M, Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨hi, rfl | hk⟩; exact False.elim (he₁_nin hi); exact ⟨hi, hk⟩
        · rintro ⟨hi, hk⟩; exact ⟨hi, Or.inr hk⟩
      rw [hins, hK_inter v]
      by_cases hvp : v = p
      · subst hvp
        have hX0 : incidentEdges G v ∩ B = ∅ := by
          rw [← Finset.card_eq_zero]
          exact card_colorEdges_zero_of_hasPartnerColor_ne hcubic hφ hle2 hp_D hp hb hab.symm
        have hpar := card_incidentEdges_inter_trail_zmod2 hcubic.1 T v
        simp only [↓reduceIte, hpq_ne.symm, add_zero] at hpar
        have hY1 : (incidentEdges G v ∩ T.edgeSet).card = 1 :=
          zmod2_cast_le_two_eq_one (hle2_T v) hpar
        simp [hX0, hY1]
      · by_cases hvq : v = q
        · subst hvq
          have hXa0 : incidentEdges G v ∩ colorEdges φ a = ∅ := by
            rw [← Finset.card_eq_zero]
            exact card_colorEdges_zero_of_hasPartnerColor_ne hcubic hφ hle2 hq_D hq ha hab
          have hY_sub_X : incidentEdges G v ∩ T.edgeSet ⊆ incidentEdges G v ∩ B := by
            intro e he
            rw [Finset.mem_inter] at he ⊢
            refine ⟨he.1, ?_⟩
            have hk := hT_kempe he.2
            simp only [kempeEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hk
            rcases hk with hca | hcb
            · exfalso
              have hm : e ∈ incidentEdges G v ∩ colorEdges φ a :=
                Finset.mem_inter.mpr ⟨he.1, Finset.mem_filter.mpr ⟨Finset.mem_univ e, hca⟩⟩
              rw [hXa0] at hm; exact Finset.notMem_empty e hm
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ e, hcb⟩
          have hpar := card_incidentEdges_inter_trail_zmod2 hcubic.1 T v
          simp only [hpq_ne, ↓reduceIte, zero_add] at hpar
          have hY1 : (incidentEdges G v ∩ T.edgeSet).card = 1 :=
            zmod2_cast_le_two_eq_one (hle2_T v) hpar
          rw [card_symmDiff_of_subset_left hY_sub_X, hq.2, hY1]
        · have hv_not_D : v ∉ edgeEndpoints G (zeroEdges φ) := by
            rw [hD_eq, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
              Finset.mem_insert, Finset.mem_singleton]
            tauto
          have hX1 : (incidentEdges G v ∩ B).card = 1 :=
            card_incident_colorEdges_of_notMem_zero hcubic hφ hb hv_not_D
          have hXa1 : (incidentEdges G v ∩ colorEdges φ a).card = 1 :=
            card_incident_colorEdges_of_notMem_zero hcubic hφ ha hv_not_D
          have hkab_eq :
              incidentEdges G v ∩ kempeEdges φ a b =
              (incidentEdges G v ∩ colorEdges φ a) ∪ (incidentEdges G v ∩ B) := by
            ext e; simp [B, kempeEdges, colorEdges, and_or_left]
          have hkab_disj :
              Disjoint (incidentEdges G v ∩ colorEdges φ a) (incidentEdges G v ∩ B) := by
            rw [Finset.disjoint_left]
            intro e ha_e hb_e
            simp only [B, colorEdges, Finset.mem_inter, Finset.mem_filter] at ha_e hb_e
            exact hab (ha_e.2.2.symm.trans hb_e.2.2)
          have hkab2 : (incidentEdges G v ∩ kempeEdges φ a b).card = 2 := by
            rw [hkab_eq, Finset.card_union_of_disjoint hkab_disj, hXa1, hX1]
          have hpar := card_incidentEdges_inter_trail_zmod2 hcubic.1 T v
          have hne_pv : p ≠ v := fun h => hvp h.symm
          have hne_qv : q ≠ v := fun h => hvq h.symm
          simp only [hne_pv, hne_qv, ↓reduceIte, add_zero] at hpar
          rcases zmod2_cast_le_two_eq_zero (hle2_T v) hpar with hY0 | hY2
          · rw [Finset.card_eq_zero] at hY0
            simp [hY0, hX1]
          · have hY_eq_kab :
                incidentEdges G v ∩ T.edgeSet = incidentEdges G v ∩ kempeEdges φ a b :=
              Finset.eq_of_subset_of_card_le
                (Finset.inter_subset_inter_left hT_kempe) (by omega)
            have hX_sub_Y : incidentEdges G v ∩ B ⊆ incidentEdges G v ∩ T.edgeSet := by
              rw [hY_eq_kab, hkab_eq]
              exact Finset.subset_union_right
            rw [card_symmDiff_of_subset_right hX_sub_Y, hY2, hX1]
  let F := Finset.univ \ M
  have hF : IsTwoFactor G F := isTwoFactor_compl_of_isOneFactor hcubic hM
  have hc_prop := klein_third_nonzero a b ha hb hab
  let c := a + b
  have hc0 : c ≠ 0 := hc_prop.1
  have hca : c ≠ a := hc_prop.2.1
  have hcb : c ≠ b := hc_prop.2.2
  let Fc := insert e₂ (colorEdges φ c)
  have hFc_sub : Fc ⊆ F := by
    intro e he
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ e, ?_⟩
    intro hm
    simp only [Fc, colorEdges, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
      true_and] at he
    simp only [M, K, B, colorEdges, Finset.mem_insert, Finset.mem_union, Finset.mem_sdiff,
      Finset.mem_filter, Finset.mem_univ, true_and] at hm
    rcases he with rfl | hec
    · rcases hm with heq | (⟨hcb', _⟩ | ⟨ht, _⟩)
      · exact he₁₂ heq.symm
      · exact hb (hcb'.symm.trans he₂_zero)
      · have hk := hT_kempe ht
        simp only [kempeEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        rcases hk with hca' | hcb'
        · exact ha (hca'.symm.trans he₂_zero)
        · exact hb (hcb'.symm.trans he₂_zero)
    · rcases hm with rfl | (⟨hcb', _⟩ | ⟨ht, _⟩)
      · exact hc0 (hec.symm.trans he₁_zero)
      · exact hcb (hec.symm.trans hcb')
      · have hk := hT_kempe ht
        simp only [kempeEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        rcases hk with hca' | hcb'
        · exact hca (hec.symm.trans hca')
        · exact hcb (hec.symm.trans hcb')
  have he₂_not_c : e₂ ∉ colorEdges φ c := by
    simp [colorEdges, he₂_zero, hc0.symm]
  have hhit : ∀ C ∈ factorComponents G F, Odd C.card → (C ∩ ({r, s} : Finset V)).Nonempty := by
    intro C hC hodd
    rw [factorComponents, Finset.mem_image] at hC
    rcases hC with ⟨v₀, _, rfl⟩
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hdeg1 : ∀ w ∈ compOf G F v₀, (incidentEdges G w ∩ Fc).card = 1 := by
      intro w hw
      have hw_not_rs : ¬(w = r ∨ w = s) := by
        intro hrs
        have hmem : w ∈ compOf G F v₀ ∩ ({r, s} : Finset V) := by
          rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨hw, hrs⟩
        rw [hempty] at hmem
        exact Finset.notMem_empty w hmem
      by_cases hwpq : w = p ∨ w = q
      · have he₂_in : e₂ ∈ incidentEdges G w := (he₂_inc_iff w).mpr hwpq
        have hins :
            incidentEdges G w ∩ Fc = insert e₂ (incidentEdges G w ∩ colorEdges φ c) := by
          ext e; simp only [Fc, Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro ⟨hi, rfl | hc'⟩; exact Or.inl rfl; exact Or.inr ⟨hi, hc'⟩
          · rintro (rfl | ⟨hi, hc'⟩); exact ⟨he₂_in, Or.inl rfl⟩; exact ⟨hi, Or.inr hc'⟩
        have hnot_i : e₂ ∉ incidentEdges G w ∩ colorEdges φ c :=
          fun hm => he₂_not_c (Finset.mem_inter.mp hm).2
        rw [hins, Finset.card_insert_of_notMem hnot_i]
        have hc0_w : (incidentEdges G w ∩ colorEdges φ c).card = 0 := by
          rcases hwpq with rfl | rfl
          · exact card_colorEdges_zero_of_hasPartnerColor_ne hcubic hφ hle2 hp_D hp hc0 hca
          · exact card_colorEdges_zero_of_hasPartnerColor_ne hcubic hφ hle2 hq_D hq hc0 hcb
        omega
      · have he₂_nin : e₂ ∉ incidentEdges G w := fun h => hwpq ((he₂_inc_iff w).mp h)
        have hins : incidentEdges G w ∩ Fc = incidentEdges G w ∩ colorEdges φ c := by
          ext e; simp only [Fc, Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro ⟨hi, rfl | hc'⟩; exact False.elim (he₂_nin hi); exact ⟨hi, hc'⟩
          · rintro ⟨hi, hc'⟩; exact ⟨hi, Or.inr hc'⟩
        have hw_not_D : w ∉ edgeEndpoints G (zeroEdges φ) := by
          rw [hD_eq, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
            Finset.mem_insert, Finset.mem_singleton]
          tauto
        rw [hins]
        exact card_incident_colorEdges_of_notMem_zero hcubic hφ hc0 hw_not_D
    exact not_odd_card_compOf_of_unit_submatching G F Fc
      (fun e _ => hcubic.1 e) hFc_sub hdeg1 hodd
  refine ⟨F, hF, ?_⟩
  exact (oddComponentCount_le_card_of_hitting G F ({r, s} : Finset V) hhit).trans
    ((Finset.card_insert_le r {s}).trans (by simp))

end TruthMines.Results.TutteFiveFlowConjecture
