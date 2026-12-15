import TruthMines.TutteFiveFlowConjecture.CubicThreeMatchingArms
import TruthMines.TutteFiveFlowConjecture.FlowResistanceTwoBound

/-!
# Kempe-Component Parity Law and Universal `r_f(G) ≤ 3 → ω'(G) ≤ 4 ∨ ω(G) ≤ 6` Dichotomy

Establishes the exact parity law for Kempe components of matching-zero Klein-four circulations on
loopless cubic multigraphs and uses it to extend the `r_f(G) ≤ 2 → ω(G) ≤ 4` collapse theorem to a
sharp universal dichotomy across *all* finite loopless cubic multigraphs with `flowResistance G ≤ 3`:

1. `odd_card_kempeComp_iff_odd_inter_zeroEndpoints`:
   for any matching-zero Klein-four circulation `φ` (`∀ w, (incidentEdges G w ∩ zeroEdges φ).card ≤ 1`)
   on a loopless cubic multigraph `G`, any distinct nonzero colors `a ≠ b`, and any `u : V`,
   `Odd (compOf G (kempeEdges φ a b) u).card ↔ Odd (compOf G (kempeEdges φ a b) u ∩ edgeEndpoints G (zeroEdges φ)).card`.
2. `weakOddness_le_four_of_threeMatching_kempeJoin` & `oddness_le_six_of_threeMatching_avoiding_color`:
   on a `≤ 3`-edge matching-zero circulation (`|V(Z(φ))| ≤ 6`), any `(a, b)`-Kempe join between two
   distinct zero-endpoints forces `weakOddness G ≤ 4`, whereas omitting color `a` on `V(Z(φ))`
   yields a `2`-factor `Finset.univ \ (colorEdges φ a ∪ zeroEdges φ)` certifying `oddness G ≤ 6`.
3. `flowResistance_le_three_weakOddness_le_four_or_oddness_le_six`:
   **every finite loopless cubic multigraph `G` with `flowResistance G ≤ 3` satisfies
   `weakOddness G ≤ 4 ∨ oddness G ≤ 6`** (both disjuncts sharp: `flowSnark b` for `b ≥ 7` has
   `r_f = 3, ω' ≤ 4, ω ≥ b > 6`, while `3` disjoint Petersen copies have `r_f = 3, ω' = ω = 6`).
   In particular, `r_f(G) ≤ 3 ∧ 6 < ω(G) → ω'(G) ≤ 4` universally without connectivity assumptions.
4. `cyclicallySixConnected_flowResistance_three_fiveFlow_or_exact_oddness_invariants`:
   on any cyclically `6`-edge-connected bridgeless loopless cubic multigraph `G` with
   `flowResistance G = 3`, either `HasNowhereZeroIntFlow G 5`, or `weakOddness G = 4 ∧ 6 ≤ oddness G`,
   or `weakOddness G = 6 ∧ oddness G = 6`.
-/

set_option autoImplicit false

namespace TruthMines.TutteFiveFlowConjecture

open scoped BigOperators
open TruthMines.TutteFiveFlowUnitVectors

private lemma compOf_eq_singleton_of_inter_empty
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) (H : Finset E) {u : V}
    (h0 : (incidentEdges G u ∩ H).card = 0) :
    compOf G H u = {u} := by
  have hemp : incidentEdges G u ∩ H = ∅ := Finset.card_eq_zero.mp h0
  ext w
  rw [mem_compOf_iff, Finset.mem_singleton]
  constructor
  · intro hwu
    cases hwu using Relation.ReflTransGen.head_induction_on with
    | refl => rfl
    | @head _ z hadj _ =>
      rcases hadj with ⟨e, heH, hdir⟩
      have hinc : e ∈ incidentEdges G u := by
        rw [incidentEdges, Finset.mem_filter]
        rcases hdir with ⟨hs, _⟩ | ⟨_, hd⟩
        · exact ⟨Finset.mem_univ e, Or.inr hs⟩
        · exact ⟨Finset.mem_univ e, Or.inl hd⟩
      exact False.elim (Finset.notMem_empty e (hemp ▸ Finset.mem_inter.mpr ⟨hinc, heH⟩))
  · rintro rfl
    exact .refl

private lemma even_sum_of_forall_even {α : Type} (s : Finset α) (g : α → ℕ)
    (h : ∀ x ∈ s, Even (g x)) :
    Even (∑ x ∈ s, g x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx]
    rcases h x (Finset.mem_insert_self x s) with ⟨m₁, hm₁⟩
    rcases ih (fun y hy => h y (Finset.mem_insert_of_mem hy)) with ⟨m₂, hm₂⟩
    exact ⟨m₁ + m₂, by omega⟩

/-- **Exact Kempe-Component Parity Law on Matching-Zero Cubic Circulations**:
for every loopless cubic multigraph `G`, every matching-zero Klein-four circulation `φ`
(`∀ w, (incidentEdges G w ∩ zeroEdges φ).card ≤ 1`), every nonzero color `a ≠ 0`, every `b`, and
every vertex `u : V`, the `(a, b)`-Kempe component `K = compOf G (kempeEdges φ a b) u` has odd
vertex count if and only if `K` contains an odd number of zero-endpoints of `φ`. -/
theorem odd_card_kempeComp_iff_odd_inter_zeroEndpoints
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G)
    {φ : E → ZMod 2 × ZMod 2} (hφ : IsCirculation G φ)
    (hmatch : ∀ w : V, (incidentEdges G w ∩ zeroEdges φ).card ≤ 1)
    {a : ZMod 2 × ZMod 2} (ha : a ≠ 0) (b : ZMod 2 × ZMod 2) (u : V) :
    Odd (compOf G (kempeEdges φ a b) u).card ↔
    Odd (compOf G (kempeEdges φ a b) u ∩ edgeEndpoints G (zeroEdges φ)).card := by
  set H := kempeEdges φ a b
  set K := compOf G H u
  set D := edgeEndpoints G (zeroEdges φ)
  by_cases hu0 : (incidentEdges G u ∩ H).card = 0
  · have hK_eq : K = {u} := compOf_eq_singleton_of_inter_empty G H hu0
    have hu_in_D : u ∈ D := by
      by_contra hu_not
      have ha1 := card_incident_colorEdges_of_notMem_zero hcubic hφ ha hu_not
      have hsub : incidentEdges G u ∩ colorEdges φ a ⊆ incidentEdges G u ∩ H :=
        Finset.inter_subset_inter_left fun e he =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inl (Finset.mem_filter.mp he).2⟩
      have hle := Finset.card_le_card hsub
      omega
    have hKD_eq : K ∩ D = {u} := by
      rw [hK_eq, Finset.singleton_inter_of_mem hu_in_D]
    rw [hKD_eq, hK_eq]
  · let Ca := colorEdges φ a
    have hsub_Ca : Ca ⊆ H := fun e he =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inl (Finset.mem_filter.mp he).2⟩
    have hK_fc : K ∈ factorComponents G H :=
      Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩
    have hcutH : cutEdges G K ∩ H = ∅ :=
      cutEdges_inter_factor_eq_empty_of_mem_factorComponents G H hK_fc
    have hcut_Ca : (cutEdges G K ∩ Ca).card = 0 := by
      rw [Finset.card_eq_zero, ← Finset.subset_empty, ← hcutH]
      exact Finset.inter_subset_inter_left hsub_Ca
    have hdeg_Ca := subgraph_degree_sum_eq_two_mul_internal_add_cut hcubic.1 Ca K
    rw [hcut_Ca, add_zero] at hdeg_Ca
    have hpart_K : (K ∩ D) ∪ (K \ D) = K := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    have hdisj_K : Disjoint (K ∩ D) (K \ D) :=
      Finset.disjoint_left.mpr fun _ h1 h2 =>
        (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
    have hsum_split :
        ∑ w ∈ K, (incidentEdges G w ∩ Ca).card =
        (∑ w ∈ K ∩ D, (incidentEdges G w ∩ Ca).card) +
        (∑ w ∈ K \ D, (incidentEdges G w ∩ Ca).card) := by
      conv_lhs => rw [← hpart_K]
      exact Finset.sum_union hdisj_K
    have hsum_sdiff : ∑ w ∈ K \ D, (incidentEdges G w ∩ Ca).card = (K \ D).card := by
      have h1 : ∀ w ∈ K \ D, (incidentEdges G w ∩ Ca).card = 1 := fun w hw =>
        card_incident_colorEdges_of_notMem_zero hcubic hφ ha (Finset.mem_sdiff.mp hw).2
      rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
    have heven_inter : Even (∑ w ∈ K ∩ D, (incidentEdges G w ∩ Ca).card) := by
      refine even_sum_of_forall_even (K ∩ D) _ fun w hw => ?_
      have hwD : w ∈ D := (Finset.mem_inter.mp hw).2
      have hpos : 0 < (incidentEdges G w ∩ zeroEdges φ).card :=
        Finset.card_pos.mpr ((mem_edgeEndpoints_iff G (zeroEdges φ) w).mp hwD)
      have hle1 := hmatch w
      have hz1 : (incidentEdges G w ∩ zeroEdges φ).card = 1 := by omega
      rcases exists_hasPartnerColor_of_zeroDeg_eq_one hcubic hφ hz1 with ⟨cw, hcw, _⟩
      by_cases hca : cw = a
      · have hwa : HasPartnerColor G φ w a := hca ▸ hcw
        rw [hwa.2]; exact ⟨1, rfl⟩
      · rw [card_colorEdges_zero_of_zeroDeg_one_hasPartnerColor_ne hcubic hφ hz1 hcw ha (Ne.symm hca)]
        exact ⟨0, rfl⟩
    have hcard_K : K.card = (K ∩ D).card + (K \ D).card := by
      rw [← Finset.card_union_of_disjoint hdisj_K, hpart_K]
    rcases heven_inter with ⟨m, hm⟩
    have heven_sdiff : (K \ D).card = 2 * ((internalEdges G K ∩ Ca).card - m) := by omega
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k - ((internalEdges G K ∩ Ca).card - m), ?_⟩
      omega
    · rintro ⟨k, hk⟩
      refine ⟨k + ((internalEdges G K ∩ Ca).card - m), ?_⟩
      omega

private lemma tripleCount_color_or_zero_oneFactor :
    ∀ c x y z : ZMod 2 × ZMod 2,
      c ≠ 0 → x + y + z = 0 →
      (tripleCount (fun w => decide (w = 0)) x y z = 0 ∨
       (tripleCount (fun w => decide (w = 0)) x y z = 1 ∧
        tripleCount (fun w => decide (w = c)) x y z = 0)) →
      tripleCount (fun w => decide (w = c ∨ w = 0)) x y z = 1 := by
  decide

private lemma klein_exists_other_nonzero :
    ∀ c : ZMod 2 × ZMod 2, c ≠ 0 → ∃ a : ZMod 2 × ZMod 2, a ≠ 0 ∧ a ≠ c := by
  decide

/-- **`ω'(G) ≤ 4` under Any `(a, b)`-Kempe Join on a `≤ 3`-Matching Circulation**:
on any loopless cubic multigraph `G`, if a matching-zero Klein-four circulation `φ` has at most `6`
zero-endpoints (`(edgeEndpoints G (zeroEdges φ)).card ≤ 6`) and two distinct zero-endpoints `u ≠ v`
lie in the same `(a, b)`-Kempe component (`a ≠ 0, b ≠ 0, a ≠ b`), then `weakOddness G ≤ 4`. -/
theorem weakOddness_le_four_of_threeMatching_kempeJoin
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G)
    {φ : E → ZMod 2 × ZMod 2} (hφ : IsCirculation G φ)
    (hD_le6 : (edgeEndpoints G (zeroEdges φ)).card ≤ 6)
    {a b : ZMod 2 × ZMod 2} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    {u v : V} (hu : u ∈ edgeEndpoints G (zeroEdges φ)) (hv : v ∈ edgeEndpoints G (zeroEdges φ))
    (huv_ne : u ≠ v) (hjoin : v ∈ compOf G (kempeEdges φ a b) u) :
    weakOddness G ≤ 4 := by
  set H := kempeEdges φ a b
  set D := edgeEndpoints G (zeroEdges φ)
  set D' := D.erase v
  have hEvenH : IsEvenFactor G H := isEvenFactor_kempeEdges hcubic hφ ha hb hab
  have hu_D' : u ∈ D' := Finset.mem_erase.mpr ⟨huv_ne, hu⟩
  have hCa_sub : colorEdges φ a ⊆ H := fun e he =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inl (Finset.mem_filter.mp he).2⟩
  have hhit' : ∀ C ∈ factorComponents G H, Odd C.card → (C ∩ D').Nonempty := by
    intro C hC hodd
    rw [factorComponents, Finset.mem_image] at hC
    rcases hC with ⟨v₀, _, rfl⟩
    by_cases hvC : v ∈ compOf G H v₀
    · have heq1 : compOf G H v₀ = compOf G H v := (compOf_eq_of_mem G H hvC).symm
      have heq2 : compOf G H v = compOf G H u := compOf_eq_of_mem G H hjoin
      have huC : u ∈ compOf G H v₀ := by
        rw [heq1, heq2]; exact mem_compOf_self G H u
      exact ⟨u, Finset.mem_inter.mpr ⟨huC, hu_D'⟩⟩
    · by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hdeg1 : ∀ w ∈ compOf G H v₀, (incidentEdges G w ∩ colorEdges φ a).card = 1 := by
        intro w hw
        have hw_not_D : w ∉ D := by
          intro hwD
          have hwv : w ≠ v := fun h => hvC (h ▸ hw)
          exact Finset.notMem_empty w
            (hempty ▸ Finset.mem_inter.mpr ⟨hw, Finset.mem_erase.mpr ⟨hwv, hwD⟩⟩)
        exact card_incident_colorEdges_of_notMem_zero hcubic hφ ha hw_not_D
      exact not_odd_card_compOf_of_unit_submatching G H (colorEdges φ a)
        (fun e _ => hcubic.1 e) hCa_sub hdeg1 hodd
  have hle_D' : oddComponentCount G H ≤ D'.card :=
    oddComponentCount_le_card_of_hitting G H D' hhit'
  have hD'_le5 : D'.card ≤ 5 := by
    have her : D'.card + 1 = D.card := Finset.card_erase_add_one hv
    omega
  have hle5 : oddComponentCount G H ≤ 5 := hle_D'.trans hD'_le5
  have heven := even_oddComponentCount_of_isLooplessCubic hcubic H
  have hle4 : oddComponentCount G H ≤ 4 := by
    rcases heven with ⟨k, hk⟩; omega
  exact weakOddness_le_of_hasWeakOddnessLe ⟨H, hEvenH, hle4⟩

/-- **`HasOddnessLe G 6` for Any Color-Omitting `≤ 3`-Matching Circulation**:
on any loopless cubic multigraph `G`, if a matching-zero Klein-four circulation `φ` has at most `6`
zero-endpoints and omits one nonzero color `c₃ ≠ 0` on all zero-endpoints, then `G` admits an
explicit `2`-factor with at most `6` odd connected components (`HasOddnessLe G 6`). -/
theorem hasOddnessLe_six_of_threeMatching_avoiding_color
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G)
    {φ : E → ZMod 2 × ZMod 2} (hφ : IsCirculation G φ)
    (hmatch : ∀ v : V, (incidentEdges G v ∩ zeroEdges φ).card ≤ 1)
    (hD_le6 : (edgeEndpoints G (zeroEdges φ)).card ≤ 6)
    {c₃ : ZMod 2 × ZMod 2} (hc₃ : c₃ ≠ 0)
    (havoid : ∀ v ∈ edgeEndpoints G (zeroEdges φ), (incidentEdges G v ∩ colorEdges φ c₃).card = 0) :
    HasOddnessLe G 6 := by
  let M : Finset E := colorEdges φ c₃ ∪ zeroEdges φ
  let D := edgeEndpoints G (zeroEdges φ)
  have hM : IsOneFactor G M := by
    intro v
    rcases exists_cubic_klein_triple hcubic hφ v with ⟨e₁, e₂, e₃, _, _, _, _, hsum, hcnt⟩
    have hrew_M : M = Finset.univ.filter (fun e => decide (φ e = c₃ ∨ φ e = 0) = true) := by
      ext e; simp [M, colorEdges, zeroEdges]
    have hrew_z : zeroEdges φ = Finset.univ.filter (fun e => decide (φ e = 0) = true) := by
      ext e; simp [zeroEdges]
    have hrew_c : colorEdges φ c₃ = Finset.univ.filter (fun e => decide (φ e = c₃) = true) := by
      ext e; simp [colorEdges]
    rw [hrew_M, hcnt (fun w => decide (w = c₃ ∨ w = 0))]
    by_cases hv : v ∈ D
    · have hpos : 0 < (incidentEdges G v ∩ zeroEdges φ).card :=
        Finset.card_pos.mpr ((mem_edgeEndpoints_iff G (zeroEdges φ) v).mp hv)
      have hle1 := hmatch v
      have hz1 : (incidentEdges G v ∩ zeroEdges φ).card = 1 := by omega
      have hc0 : (incidentEdges G v ∩ colorEdges φ c₃).card = 0 := havoid v hv
      rw [hrew_z, hcnt (fun w => decide (w = 0))] at hz1
      rw [hrew_c, hcnt (fun w => decide (w = c₃))] at hc0
      exact tripleCount_color_or_zero_oneFactor c₃ (φ e₁) (φ e₂) (φ e₃) hc₃ hsum (Or.inr ⟨hz1, hc0⟩)
    · have hz0 : (incidentEdges G v ∩ zeroEdges φ).card = 0 := by
        rw [Finset.card_eq_zero]
        by_contra hne
        exact hv ((mem_edgeEndpoints_iff G (zeroEdges φ) v).mpr
          (Finset.nonempty_iff_ne_empty.mpr hne))
      rw [hrew_z, hcnt (fun w => decide (w = 0))] at hz0
      exact tripleCount_color_or_zero_oneFactor c₃ (φ e₁) (φ e₂) (φ e₃) hc₃ hsum (Or.inl hz0)
  let F := Finset.univ \ M
  have hF : IsTwoFactor G F := isTwoFactor_compl_of_isOneFactor hcubic hM
  rcases klein_exists_other_nonzero c₃ hc₃ with ⟨c₁, hc₁, hc₁_ne⟩
  let F₁ := colorEdges φ c₁
  have hsub : F₁ ⊆ F := by
    intro e he
    simp only [F₁, F, M, colorEdges, zeroEdges, Finset.mem_sdiff, Finset.mem_union,
      Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    rw [he]
    exact fun h => h.elim hc₁_ne hc₁
  have hhit : ∀ C ∈ factorComponents G F, Odd C.card → (C ∩ D).Nonempty := by
    intro C hC hodd
    rw [factorComponents, Finset.mem_image] at hC
    rcases hC with ⟨v₀, _, rfl⟩
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hdeg1 : ∀ w ∈ compOf G F v₀, (incidentEdges G w ∩ F₁).card = 1 := by
      intro w hw
      have hwD : w ∉ D := fun hd =>
        Finset.notMem_empty w (hempty ▸ Finset.mem_inter.mpr ⟨hw, hd⟩)
      exact card_incident_colorEdges_of_notMem_zero hcubic hφ hc₁ hwD
    exact not_odd_card_compOf_of_unit_submatching G F F₁
      (fun e _ => hcubic.1 e) hsub hdeg1 hodd
  exact ⟨F, hF, (oddComponentCount_le_card_of_hitting G F D hhit).trans hD_le6⟩

/-- **`ω(G) ≤ 6` for Any Color-Omitting `≤ 3`-Matching Circulation**:
on any loopless cubic multigraph `G`, if a matching-zero Klein-four circulation `φ` has at most `6`
zero-endpoints and omits one nonzero color `c₃ ≠ 0` on all zero-endpoints, then `oddness G ≤ 6`. -/
theorem oddness_le_six_of_threeMatching_avoiding_color
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G)
    {φ : E → ZMod 2 × ZMod 2} (hφ : IsCirculation G φ)
    (hmatch : ∀ v : V, (incidentEdges G v ∩ zeroEdges φ).card ≤ 1)
    (hD_le6 : (edgeEndpoints G (zeroEdges φ)).card ≤ 6)
    {c₃ : ZMod 2 × ZMod 2} (hc₃ : c₃ ≠ 0)
    (havoid : ∀ v ∈ edgeEndpoints G (zeroEdges φ), (incidentEdges G v ∩ colorEdges φ c₃).card = 0) :
    oddness G ≤ 6 :=
  oddness_le_of_hasOddnessLe
    (hasOddnessLe_six_of_threeMatching_avoiding_color hcubic hφ hmatch hD_le6 hc₃ havoid)

/-- **Universal `r_f(G) ≤ 3` Factor-Existence Dichotomy (`HasWeakOddnessLe G 4 ∨ HasOddnessLe G 6`)**:
every finite loopless cubic multigraph `G` with `flowResistance G ≤ 3` (without any connectivity or
bridgelessness assumption) either admits an even factor with at most `4` odd components
(`HasWeakOddnessLe G 4`) or admits an explicit `2`-factor with at most `6` odd components
(`HasOddnessLe G 6`, independent of the `oddness G = 0` fallback). -/
theorem flowResistance_le_three_hasWeakOddnessLe_four_or_hasOddnessLe_six
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G)
    (hrf : flowResistance G ≤ 3) :
    HasWeakOddnessLe G 4 ∨ HasOddnessLe G 6 := by
  have hwo_to_has : weakOddness G ≤ 4 → HasWeakOddnessLe G 4 := by
    intro hle4
    classical
    rcases Nat.find_spec (exists_hasWeakOddnessLe G) with ⟨F, hEven, hcnt⟩
    exact ⟨F, hEven, hcnt.trans hle4⟩
  by_cases hle2 : flowResistance G ≤ 2
  · rcases hasOddnessLe_four_of_flowResistance_le_two hcubic hle2 with ⟨F, hF, hle4⟩
    exact Or.inr ⟨F, hF, hle4.trans (by norm_num)⟩
  · have hrf3 : flowResistance G = 3 := by omega
    have hhas3 : HasFlowResistanceLe G 3 := (flowResistance_le_iff G 3).mp (hrf3.le)
    rcases hhas3 with ⟨f, hf, hZ_le3⟩
    have hZ3 : (zeroEdges f).card = 3 := by
      apply le_antisymm hZ_le3
      rw [← hrf3]
      by_contra hlt
      have hrf_le : flowResistance G ≤ (zeroEdges f).card :=
        (flowResistance_le_iff G _).mpr ⟨f, hf, le_rfl⟩
      omega
    rcases cubic_flowResistance_three_zeroEdges_dichotomy hcubic hrf3 hf hZ3 with
      ⟨_, _, _, _, hwo4⟩ | ⟨hmatch, hD6, _⟩
    · exact Or.inl (hwo_to_has hwo4)
    · rcases (exists_intFourFlow_zeroSubset_iff_kleinFour G (zeroEdges f)).mp
          ⟨f, hf, Finset.Subset.refl _⟩ with ⟨φ, hφ, hZφ_sub⟩
      have hZφ_eq : zeroEdges φ = zeroEdges f := by
        apply Finset.eq_of_subset_of_card_le hZφ_sub
        have hge3 : 3 ≤ (zeroEdges φ).card := by
          rw [← hrf3]
          by_contra hlt
          have hrf_le : flowResistance G ≤ (zeroEdges φ).card :=
            (flowResistance_le_iff G _).mpr
              ((hasFlowResistanceLe_iff_kleinFourZerosLe G _).mpr ⟨φ, hφ, le_rfl⟩)
          omega
        omega
      have hmatch_φ : ∀ w : V, (incidentEdges G w ∩ zeroEdges φ).card ≤ 1 := by
        simpa [hZφ_eq] using hmatch
      have hD6_φ : (edgeEndpoints G (zeroEdges φ)).card = 6 := by
        simpa [hZφ_eq] using hD6
      let a : ZMod 2 × ZMod 2 := (1, 0)
      let cStar : ZMod 2 × ZMod 2 := (0, 1)
      have ha : a ≠ 0 := by decide
      have hcs : cStar ≠ 0 := by decide
      have hacs : a ≠ cStar := by decide
      by_cases hex_join :
          ∃ u ∈ edgeEndpoints G (zeroEdges φ),
            ∃ v ∈ edgeEndpoints G (zeroEdges φ),
              u ≠ v ∧ v ∈ compOf G (kempeEdges φ a cStar) u
      · rcases hex_join with ⟨u, hu, v, hv, huv, hjoin⟩
        exact Or.inl (hwo_to_has (weakOddness_le_four_of_threeMatching_kempeJoin
          hcubic hφ hD6_φ.le ha hcs hacs hu hv huv hjoin))
      · have hno_join :
            ∀ u ∈ edgeEndpoints G (zeroEdges φ),
              ∀ v ∈ edgeEndpoints G (zeroEdges φ),
                u ≠ v → v ∉ compOf G (kempeEdges φ a cStar) u :=
          fun u hu v hv huv hjoin => hex_join ⟨u, hu, v, hv, huv, hjoin⟩
        rcases exists_matching_avoiding_color_of_no_kempeJoin
            hcubic hφ hmatch_φ ha hcs hacs hno_join with
          ⟨φ', hφ', hZφ'_eq, havoid'⟩
        have hmatch' : ∀ w : V, (incidentEdges G w ∩ zeroEdges φ').card ≤ 1 := by
          simpa [hZφ'_eq] using hmatch_φ
        have hD6' : (edgeEndpoints G (zeroEdges φ')).card ≤ 6 := by
          rw [hZφ'_eq, hD6_φ]
        exact Or.inr (hasOddnessLe_six_of_threeMatching_avoiding_color
          hcubic hφ' hmatch' hD6' ha havoid')

/-- **Universal `r_f(G) ≤ 3` Weak-Oddness / Oddness Dichotomy**:
every finite loopless cubic multigraph `G` with `flowResistance G ≤ 3` (without any connectivity or
bridgelessness assumption) satisfies `weakOddness G ≤ 4 ∨ oddness G ≤ 6`. -/
theorem flowResistance_le_three_weakOddness_le_four_or_oddness_le_six
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G)
    (hrf : flowResistance G ≤ 3) :
    weakOddness G ≤ 4 ∨ oddness G ≤ 6 :=
  (flowResistance_le_three_hasWeakOddnessLe_four_or_hasOddnessLe_six hcubic hrf).imp
    weakOddness_le_of_hasWeakOddnessLe oddness_le_of_hasOddnessLe

/-- **High-Oddness Weak-Oddness Collapse at `r_f(G) ≤ 3`**:
every finite loopless cubic multigraph `G` with `flowResistance G ≤ 3` and `6 < oddness G`
universally satisfies `weakOddness G ≤ 4` (strictly below `2 * flowResistance G = 6`). -/
theorem weakOddness_le_four_of_flowResistance_le_three_of_six_lt_oddness
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G)
    (hrf : flowResistance G ≤ 3) (hodd : 6 < oddness G) :
    weakOddness G ≤ 4 := by
  rcases flowResistance_le_three_weakOddness_le_four_or_oddness_le_six hcubic hrf with hwo | hle6
  · exact hwo
  · omega

/-- **Exact Invariant Pinning at `r_f(G) = 3` on Cyclically `6`-Edge-Connected Cubic Graphs**:
for every cyclically `6`-edge-connected bridgeless loopless cubic multigraph `G` with
`flowResistance G = 3`, either `G` admits a nowhere-zero `5`-flow, or `weakOddness G = 4` with
`6 ≤ oddness G`, or `weakOddness G = 6 ∧ oddness G = 6`. -/
theorem cyclicallySixConnected_flowResistance_three_fiveFlow_or_exact_oddness_invariants
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hbr : IsBridgeless G) (hcubic : IsLooplessCubic G)
    (hcyc6 : IsCyclicallyKEdgeConnected G 6) (hrf3 : flowResistance G = 3) :
    HasNowhereZeroIntFlow G 5 ∨
    (weakOddness G = 4 ∧ 6 ≤ oddness G) ∨
    (weakOddness G = 6 ∧ oddness G = 6) := by
  by_cases h5 : HasNowhereZeroIntFlow G 5
  · exact Or.inl h5
  · right
    have hwo_ge4 : 4 ≤ weakOddness G := four_le_weakOddness_of_not_fiveFlow hbr hcubic h5
    have hwo_le6 : weakOddness G ≤ 6 := by
      have h2 := weakOddness_le_two_mul_flowResistance hcubic
      omega
    have hodd_gt4 : ¬ oddness G ≤ 4 := fun hle4 =>
      h5 (hasNowhereZeroIntFlow_five_of_cyclicallySixConnected_oddness_le_four hbr hcubic hcyc6 hle4)
    rcases even_oddness_of_isLooplessCubic hcubic with ⟨ko, hko⟩
    have hodd_ge6 : 6 ≤ oddness G := by omega
    rcases even_weakOddness_of_isLooplessCubic hcubic with ⟨kw, hkw⟩
    rcases flowResistance_le_three_weakOddness_le_four_or_oddness_le_six hcubic hrf3.le with
      hwo_le4 | hodd_le6
    · exact Or.inl ⟨by omega, hodd_ge6⟩
    · by_cases hwo4 : weakOddness G = 4
      · exact Or.inl ⟨hwo4, hodd_ge6⟩
      · exact Or.inr ⟨by omega, by omega⟩

end TruthMines.TutteFiveFlowConjecture
