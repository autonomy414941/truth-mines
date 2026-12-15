import TruthMines.TutteFiveFlowConjecture.CubicHubClawSetup

/-!
# Universal Minimal-Zero Kempe Separation, Three-Color Cycle Necessity, and Isolated Matching Arms

Establishes foundational structural theorems for minimal Klein-four circulations and matching-zero
circulations on multigraphs:

1. `exists_kleinFour_erase_zero_of_kempeJoin` & `not_mem_kempeComp_of_mem_zeroEdges_of_minimal`:
   toggling `φ` by `+(a + b)` along an `(a, b)`-trail closed by `e₀ ∈ zeroEdges φ` erases `e₀`, so
   no minimal Klein-four circulation ever has the two endpoints of a zero edge in the same
   `(a, b)`-Kempe component.
2. `exists_kleinFour_erase_evenSubgraph_zeros_of_twoColor` &
   `exists_all_three_colors_on_evenSubgraph_with_zero_of_minimal`:
   partial zero-edge covering by any loopless `{0, a, b}`-even subgraph `C` yields `φ'` with
   `zeroEdges φ' = zeroEdges φ \ C`; hence in any minimal Klein-four circulation, every loopless
   even subgraph (in particular every cycle) containing at least one zero edge must use *all three*
   nonzero Klein-four colors.
3. `exists_kleinFour_erase_two_zeros_of_sharedVertex_kempeJoin` &
   `not_mem_kempeComp_of_sharedVertex_zeroEdges_of_minimal`:
   if two distinct zero edges `e₁ ≠ e₂` share a vertex `w` with opposite endpoints `u₁, u₂`, any
   `(a, b)`-Kempe join between `u₁` and `u₂` erases *both* `e₁` and `e₂`; hence leaf-to-leaf Kempe
   joins are universally impossible for minimal Klein-four circulations.
4. `isolated_matchingZero_arm_properties`:
   characterizes isolated `(a, c*)`-Kempe arms at zero-endpoints of matching-zero cubic circulations.
-/

set_option autoImplicit false

namespace TruthMines.TutteFiveFlowConjecture

open scoped BigOperators
open TruthMines.TutteFiveFlowUnitVectors

private def zmod2ScaleKlein (n : ℤ) (c : ZMod 2 × ZMod 2) : ZMod 2 × ZMod 2 :=
  ((n : ZMod 2) * c.1, (n : ZMod 2) * c.2)

private lemma zmod2ScaleKlein_add (m n : ℤ) (c : ZMod 2 × ZMod 2) :
    zmod2ScaleKlein (m + n) c = zmod2ScaleKlein m c + zmod2ScaleKlein n c := by
  ext <;> simp [zmod2ScaleKlein, add_mul]

private lemma zmod2ScaleKlein_sub (m n : ℤ) (c : ZMod 2 × ZMod 2) :
    zmod2ScaleKlein (m - n) c = zmod2ScaleKlein m c - zmod2ScaleKlein n c := by
  ext <;> simp [zmod2ScaleKlein, sub_mul]

private lemma zmod2ScaleKlein_zero (c : ZMod 2 × ZMod 2) :
    zmod2ScaleKlein 0 c = 0 := by
  ext <;> simp [zmod2ScaleKlein]

private lemma zmod2ScaleKlein_sum {α : Type} (s : Finset α) (g : α → ℤ) (c : ZMod 2 × ZMod 2) :
    zmod2ScaleKlein (∑ x ∈ s, g x) c = ∑ x ∈ s, zmod2ScaleKlein (g x) c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zmod2ScaleKlein_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, zmod2ScaleKlein_add, ih, Finset.sum_insert ha]

private lemma zmod2ScaleKlein_unit {n : ℤ} (h1 : n = 1 ∨ n = -1) (c : ZMod 2 × ZMod 2) :
    zmod2ScaleKlein n c = c := by
  have hn : (n : ZMod 2) = 1 := by
    rcases h1 with rfl | rfl
    · rfl
    · decide
  ext <;> simp [zmod2ScaleKlein, hn]

private lemma klein_add_cancel_left :
    ∀ a b : ZMod 2 × ZMod 2, a + (a + b) = b := by
  decide

private lemma klein_add_cancel_right :
    ∀ a b : ZMod 2 × ZMod 2, b + (a + b) = a := by
  decide

private lemma klein_add_sum_nonzero
    (a b x : ZMod 2 × ZMod 2)
    (ha : a ≠ 0) (hb : b ≠ 0) (h : x = a ∨ x = b) :
    x + (a + b) ≠ 0 := by
  rcases h with rfl | rfl
  · rw [klein_add_cancel_left]; exact hb
  · rw [klein_add_cancel_right]; exact ha

private lemma klein_sum_ne_zero :
    ∀ a b : ZMod 2 × ZMod 2, a ≠ b → a + b ≠ 0 := by
  decide

private lemma klein_fourth_color_match :
    ∀ a cStar x : ZMod 2 × ZMod 2,
      a ≠ 0 → cStar ≠ 0 → a ≠ cStar →
      x ≠ 0 → x ≠ a → x ≠ cStar → x = a + cStar := by
  decide

/-- **Kempe-Closed Zero-Edge Elimination Theorem**:
if `φ` is a Klein-four circulation on an oriented multigraph `G`, `e₀ ∈ zeroEdges φ`, and `a, b`
are distinct nonzero colors such that `G.dst e₀ ∈ compOf G (kempeEdges φ a b) (G.src e₀)`, then
there exists a Klein-four circulation `φ'` on `G` with `zeroEdges φ' = (zeroEdges φ).erase e₀`. -/
theorem exists_kleinFour_erase_zero_of_kempeJoin
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E}
    {φ : E → ZMod 2 × ZMod 2} (hφ : IsCirculation G φ)
    {e₀ : E} (he₀ : e₀ ∈ zeroEdges φ)
    {a b : ZMod 2 × ZMod 2} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (hjoin : G.dst e₀ ∈ compOf G (kempeEdges φ a b) (G.src e₀)) :
    ∃ φ' : E → ZMod 2 × ZMod 2,
      IsCirculation G φ' ∧ zeroEdges φ' = (zeroEdges φ).erase e₀ := by
  rw [mem_compOf_iff] at hjoin
  rcases nonempty_trail_of_reflTransGen G (kempeEdges φ a b) hjoin with ⟨T⟩
  have he₀_zero : φ e₀ = 0 := (Finset.mem_filter.mp he₀).2
  have he₀_notH : e₀ ∉ kempeEdges φ a b := by
    intro hm
    rcases (Finset.mem_filter.mp hm).2 with hca | hcb
    · exact ha (hca.symm.trans he₀_zero)
    · exact hb (hcb.symm.trans he₀_zero)
  have he₀_notT : e₀ ∉ T.edgeSet := fun hm => he₀_notH (T.edgeSet_subset hm)
  let ψ : E → ℤ := fun e => T.flow e - if e = e₀ then 1 else 0
  have hψ_circ : ∀ v : V,
      (∑ e ∈ Finset.univ.filter (fun e => G.dst e = v), ψ e) -
      (∑ e ∈ Finset.univ.filter (fun e => G.src e = v), ψ e) = 0 := by
    intro v
    have hT_net := T.netFlow_eq v
    have hd_e₀ :
        (∑ e ∈ Finset.univ.filter (fun e => G.dst e = v), (if e = e₀ then (1 : ℤ) else 0)) =
        if G.dst e₀ = v then 1 else 0 := by
      by_cases hvd : G.dst e₀ = v
      · subst hvd
        rw [← Finset.sum_filter]
        have hf : (Finset.univ.filter (fun e => G.dst e = G.dst e₀)).filter (fun e => e = e₀) = {e₀} := by
          ext e
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun h => h.2, fun h => ⟨h ▸ rfl, h⟩⟩
        rw [hf, Finset.sum_singleton]
        simp
      · simp only [hvd, ↓reduceIte]
        refine Finset.sum_eq_zero fun e he => ?_
        have hne : e ≠ e₀ := by
          rintro rfl
          exact hvd (Finset.mem_filter.mp he).2
        simp [hne]
    have hs_e₀ :
        (∑ e ∈ Finset.univ.filter (fun e => G.src e = v), (if e = e₀ then (1 : ℤ) else 0)) =
        if G.src e₀ = v then 1 else 0 := by
      by_cases hvs : G.src e₀ = v
      · subst hvs
        rw [← Finset.sum_filter]
        have hf : (Finset.univ.filter (fun e => G.src e = G.src e₀)).filter (fun e => e = e₀) = {e₀} := by
          ext e
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun h => h.2, fun h => ⟨h ▸ rfl, h⟩⟩
        rw [hf, Finset.sum_singleton]
        simp
      · simp only [hvs, ↓reduceIte]
        refine Finset.sum_eq_zero fun e he => ?_
        have hne : e ≠ e₀ := by
          rintro rfl
          exact hvs (Finset.mem_filter.mp he).2
        simp [hne]
    dsimp [ψ]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hd_e₀, hs_e₀]
    linarith
  let δ : E → ZMod 2 × ZMod 2 := fun e => zmod2ScaleKlein (ψ e) (a + b)
  let φ' : E → ZMod 2 × ZMod 2 := fun e => φ e + δ e
  refine ⟨φ', ?_, ?_⟩
  · intro v
    have hδ_v :
        (∑ e ∈ Finset.univ.filter (fun e => G.dst e = v), δ e) =
        (∑ e ∈ Finset.univ.filter (fun e => G.src e = v), δ e) := by
      apply sub_eq_zero.mp
      dsimp [δ]
      rw [← zmod2ScaleKlein_sum, ← zmod2ScaleKlein_sum, ← zmod2ScaleKlein_sub,
        hψ_circ v, zmod2ScaleKlein_zero]
    dsimp [φ']
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hφ v, hδ_v]
  · ext e
    rw [zeroEdges, Finset.mem_filter, Finset.mem_erase, zeroEdges, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    by_cases hee₀ : e = e₀
    · subst hee₀
      have hTf0 : T.flow e = 0 := by
        by_contra hnz
        exact he₀_notT ((T.flow_ne_zero_iff_mem_edgeSet e).mp hnz)
      have hψ1 : ψ e = -1 := by dsimp [ψ]; simp [hTf0]
      have hδ_ab : δ e = a + b := zmod2ScaleKlein_unit (Or.inr hψ1) (a + b)
      have hφ'_nz : φ' e ≠ 0 := by
        dsimp [φ']
        rw [he₀_zero, zero_add, hδ_ab]
        exact klein_sum_ne_zero a b hab
      simp [hφ'_nz]
    · by_cases heT : e ∈ T.edgeSet
      · have habs := T.flow_abs_le_one e
        rw [abs_le] at habs
        have hnz := (T.flow_ne_zero_iff_mem_edgeSet e).mpr heT
        have h1 : T.flow e = 1 ∨ T.flow e = -1 := by omega
        have hψ1 : ψ e = 1 ∨ ψ e = -1 := by
          dsimp [ψ]; simp [hee₀, h1]
        have hδ_ab : δ e = a + b := zmod2ScaleKlein_unit hψ1 (a + b)
        have heH : φ e = a ∨ φ e = b := (Finset.mem_filter.mp (T.edgeSet_subset heT)).2
        have hφ'_nz : φ' e ≠ 0 := by
          dsimp [φ']; rw [hδ_ab]
          exact klein_add_sum_nonzero a b (φ e) ha hb heH
        have he_nz : φ e ≠ 0 := by
          rcases heH with hca | hcb
          · rw [hca]; exact ha
          · rw [hcb]; exact hb
        simp [hee₀, hφ'_nz, he_nz]
      · have hTf0 : T.flow e = 0 := by
          by_contra hnz
          exact heT ((T.flow_ne_zero_iff_mem_edgeSet e).mp hnz)
        have hψ0 : ψ e = 0 := by dsimp [ψ]; simp [hTf0, hee₀]
        have hδ0 : δ e = 0 := by dsimp [δ]; rw [hψ0, zmod2ScaleKlein_zero]
        dsimp [φ']
        rw [hδ0, add_zero]
        simp [hee₀]

/-- **Universal Minimal-Zero Kempe Endpoint Separation**:
for any finite oriented multigraph `G` and any minimal Klein-four circulation `φ`
(`(zeroEdges φ).card = flowResistance G`), the two endpoints of any zero edge `e₀ ∈ zeroEdges φ`
never lie in the same `(a, b)`-Kempe component for any distinct nonzero colors `a ≠ b`. -/
theorem not_mem_kempeComp_of_mem_zeroEdges_of_minimal
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E}
    {φ : E → ZMod 2 × ZMod 2} (hφ : IsCirculation G φ)
    (hmin : (zeroEdges φ).card = flowResistance G)
    {e₀ : E} (he₀ : e₀ ∈ zeroEdges φ)
    {u v : V} (hep : ({G.src e₀, G.dst e₀} : Finset V) = {u, v})
    {a b : ZMod 2 × ZMod 2} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    v ∉ compOf G (kempeEdges φ a b) u := by
  intro hv_in
  have hjoin_sd : G.dst e₀ ∈ compOf G (kempeEdges φ a b) (G.src e₀) := by
    by_cases hsd : G.src e₀ = G.dst e₀
    · rw [← hsd]; exact mem_compOf_self G _ _
    · have hs_mem : G.src e₀ ∈ ({u, v} : Finset V) := by rw [← hep]; simp
      have hd_mem : G.dst e₀ ∈ ({u, v} : Finset V) := by rw [← hep]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs_mem hd_mem
      rcases hs_mem with hs | hs <;> rcases hd_mem with hd | hd
      · exact False.elim (hsd (hs.trans hd.symm))
      · rw [hs, hd]; exact hv_in
      · rw [hs, hd, compOf_eq_of_mem G _ hv_in]; exact mem_compOf_self G _ u
      · exact False.elim (hsd (hs.trans hd.symm))
  rcases exists_kleinFour_erase_zero_of_kempeJoin hφ he₀ ha hb hab hjoin_sd with ⟨φ', hφ', hZ'⟩
  have hcard_lt : (zeroEdges φ').card < flowResistance G := by
    have her : ((zeroEdges φ).erase e₀).card + 1 = (zeroEdges φ).card :=
      Finset.card_erase_add_one he₀
    rw [hZ']
    omega
  have hrf_le : flowResistance G ≤ (zeroEdges φ').card :=
    (flowResistance_le_iff G _).mpr
      ((hasFlowResistanceLe_iff_kleinFourZerosLe G _).mpr ⟨φ', hφ', le_rfl⟩)
  omega

private lemma klein_add_self :
    ∀ x : ZMod 2 × ZMod 2, x + x = 0 := by
  decide

private lemma klein_eq_iff_add_eq_zero :
    ∀ x y : ZMod 2 × ZMod 2, x = y ↔ x + y = 0 := by
  decide

private lemma exists_other_two_klein_colors :
    ∀ c : ZMod 2 × ZMod 2, c ≠ 0 →
      ∃ a b : ZMod 2 × ZMod 2,
        a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧
        ∀ x : ZMod 2 × ZMod 2, x ≠ c → x = 0 ∨ x = a ∨ x = b := by
  decide

/-- **Partial Zero-Edge Covering Elimination by Two-Color Even Subgraphs**:
if `φ` is a Klein-four circulation on `G` and `C ⊆ E` is a loopless even subgraph
(`∀ e ∈ C, G.src e ≠ G.dst e` and `∀ v, Even (incidentEdges G v ∩ C).card`) whose edges all take
values in `{0, a, b}` for distinct nonzero colors `a ≠ b`, then adding `a + b` on `C` produces a
Klein-four circulation `φ'` with `zeroEdges φ' = zeroEdges φ \ C`. -/
theorem exists_kleinFour_erase_evenSubgraph_zeros_of_twoColor
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E}
    {φ : E → ZMod 2 × ZMod 2} (hφ : IsCirculation G φ)
    {C : Finset E} (hloopC : ∀ e ∈ C, G.src e ≠ G.dst e)
    (heven : ∀ v : V, Even (incidentEdges G v ∩ C).card)
    {a b : ZMod 2 × ZMod 2} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (hcol : ∀ e ∈ C, φ e = 0 ∨ φ e = a ∨ φ e = b) :
    ∃ φ' : E → ZMod 2 × ZMod 2,
      IsCirculation G φ' ∧ zeroEdges φ' = zeroEdges φ \ C := by
  let c := a + b
  let δ : E → ZMod 2 × ZMod 2 := fun e => if e ∈ C then c else 0
  have hδ_circ : IsCirculation G δ := by
    intro v
    let Cin := (Finset.univ.filter (fun e => G.dst e = v)) ∩ C
    let Cout := (Finset.univ.filter (fun e => G.src e = v)) ∩ C
    have hsum_in : (∑ e ∈ Finset.univ.filter (fun e => G.dst e = v), δ e) = Cin.card • c := by
      dsimp [δ, Cin]
      rw [← Finset.sum_filter]
      have hf : (Finset.univ.filter (fun e => G.dst e = v)).filter (fun e => e ∈ C) =
          (Finset.univ.filter (fun e => G.dst e = v)) ∩ C := by
        ext e; simp
      rw [hf, Finset.sum_const]
    have hsum_out : (∑ e ∈ Finset.univ.filter (fun e => G.src e = v), δ e) = Cout.card • c := by
      dsimp [δ, Cout]
      rw [← Finset.sum_filter]
      have hf : (Finset.univ.filter (fun e => G.src e = v)).filter (fun e => e ∈ C) =
          (Finset.univ.filter (fun e => G.src e = v)) ∩ C := by
        ext e; simp
      rw [hf, Finset.sum_const]
    have hdisj : Disjoint Cin Cout := by
      rw [Finset.disjoint_left]
      intro e hin hout
      have heC : e ∈ C := (Finset.mem_inter.mp hin).2
      have hd : G.dst e = v := (Finset.mem_filter.mp (Finset.mem_inter.mp hin).1).2
      have hs : G.src e = v := (Finset.mem_filter.mp (Finset.mem_inter.mp hout).1).2
      exact hloopC e heC (hs.trans hd.symm)
    have hunion : Cin ∪ Cout = incidentEdges G v ∩ C := by
      ext e
      simp [Cin, Cout, incidentEdges, or_and_right]
    have hcard : Cin.card + Cout.card = (incidentEdges G v ∩ C).card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    rw [hsum_in, hsum_out, klein_eq_iff_add_eq_zero, ← add_nsmul, hcard]
    rcases heven v with ⟨k, hk⟩
    rw [hk, ← two_mul, mul_nsmul', two_nsmul, klein_add_self]
  refine ⟨fun e => φ e + δ e, ?_, ?_⟩
  · intro v
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hφ v, hδ_circ v]
  · ext e
    rw [zeroEdges, Finset.mem_filter, Finset.mem_sdiff, zeroEdges, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    by_cases heC : e ∈ C
    · have hδe : δ e = a + b := by dsimp [δ, c]; simp [heC]
      have hnz : φ e + δ e ≠ 0 := by
        rw [hδe]
        rcases hcol e heC with h0 | ha_eq | hb_eq
        · rw [h0, zero_add]; exact klein_sum_ne_zero a b hab
        · exact klein_add_sum_nonzero a b (φ e) ha hb (Or.inl ha_eq)
        · exact klein_add_sum_nonzero a b (φ e) ha hb (Or.inr hb_eq)
      simp [heC, hnz]
    · have hδe : δ e = 0 := by dsimp [δ]; simp [heC]
      simp [heC, hδe]

/-- **Minimal Klein-Four Even-Subgraph Three-Color Necessity**:
in any minimal Klein-four circulation `φ` (`(zeroEdges φ).card = flowResistance G`), every loopless
even subgraph `C` containing at least one zero edge of `φ` must contain edges of *all three*
nonzero Klein-four colors. -/
theorem exists_all_three_colors_on_evenSubgraph_with_zero_of_minimal
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E}
    {φ : E → ZMod 2 × ZMod 2} (hφ : IsCirculation G φ)
    (hmin : (zeroEdges φ).card = flowResistance G)
    {C : Finset E} (hloopC : ∀ e ∈ C, G.src e ≠ G.dst e)
    (heven : ∀ v : V, Even (incidentEdges G v ∩ C).card)
    (hhas_zero : (C ∩ zeroEdges φ).Nonempty)
    {c : ZMod 2 × ZMod 2} (hc : c ≠ 0) :
    ∃ e ∈ C, φ e = c := by
  by_contra hno_ex
  have hno_c : ∀ e ∈ C, φ e ≠ c := fun e heC h => hno_ex ⟨e, heC, h⟩
  rcases exists_other_two_klein_colors c hc with ⟨a, b, ha, hb, hab, hcov⟩
  have hcol : ∀ e ∈ C, φ e = 0 ∨ φ e = a ∨ φ e = b :=
    fun e heC => hcov (φ e) (hno_c e heC)
  rcases exists_kleinFour_erase_evenSubgraph_zeros_of_twoColor hφ hloopC heven ha hb hab hcol with
    ⟨φ', hφ', hZ'⟩
  rcases hhas_zero with ⟨e₀, he₀⟩
  rcases Finset.mem_inter.mp he₀ with ⟨he₀_C, he₀_Z⟩
  have hsub : zeroEdges φ \ C ⊆ (zeroEdges φ).erase e₀ := by
    intro e he
    rcases Finset.mem_sdiff.mp he with ⟨heZ, he_notC⟩
    exact Finset.mem_erase.mpr ⟨fun h => he_notC (h ▸ he₀_C), heZ⟩
  have hlt : (zeroEdges φ').card < flowResistance G := by
    rw [hZ']
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_erase_add_one he₀_Z
    omega
  have hrf_le : flowResistance G ≤ (zeroEdges φ').card :=
    (flowResistance_le_iff G _).mpr
      ((hasFlowResistanceLe_iff_kleinFourZerosLe G _).mpr ⟨φ', hφ', le_rfl⟩)
  omega

private def edgeStepFlow {V E : Type} [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) (e₀ : E) (x : V) (e : E) : ℤ :=
  if e = e₀ then (if G.src e₀ = x then 1 else -1) else 0

private lemma edgeStepFlow_netFlow
    {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) (e₀ : E) {x y : V}
    (hep : ({G.src e₀, G.dst e₀} : Finset V) = {x, y}) (v : V) :
    (∑ e ∈ Finset.univ.filter (fun e => G.dst e = v), edgeStepFlow G e₀ x e) -
    (∑ e ∈ Finset.univ.filter (fun e => G.src e = v), edgeStepFlow G e₀ x e) =
    (if y = v then 1 else 0) - (if x = v then 1 else 0) := by
  have hd_sum :
      (∑ e ∈ Finset.univ.filter (fun e => G.dst e = v), edgeStepFlow G e₀ x e) =
      if G.dst e₀ = v then (if G.src e₀ = x then 1 else -1) else 0 := by
    by_cases hdv : G.dst e₀ = v
    · have hmem : e₀ ∈ Finset.univ.filter (fun e => G.dst e = v) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ e₀, hdv⟩
      rw [← Finset.add_sum_erase _ _ hmem]
      have hrest : ∑ e ∈ (Finset.univ.filter (fun e => G.dst e = v)).erase e₀,
          edgeStepFlow G e₀ x e = 0 :=
        Finset.sum_eq_zero fun e he => by
          simp [edgeStepFlow, (Finset.mem_erase.mp he).1]
      rw [hrest, add_zero]
      simp [edgeStepFlow, hdv]
    · simp only [hdv, ↓reduceIte]
      refine Finset.sum_eq_zero fun e he => ?_
      have hne : e ≠ e₀ := fun h => hdv (h ▸ (Finset.mem_filter.mp he).2)
      simp [edgeStepFlow, hne]
  have hs_sum :
      (∑ e ∈ Finset.univ.filter (fun e => G.src e = v), edgeStepFlow G e₀ x e) =
      if G.src e₀ = v then (if G.src e₀ = x then 1 else -1) else 0 := by
    by_cases hsv : G.src e₀ = v
    · have hmem : e₀ ∈ Finset.univ.filter (fun e => G.src e = v) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ e₀, hsv⟩
      rw [← Finset.add_sum_erase _ _ hmem]
      have hrest : ∑ e ∈ (Finset.univ.filter (fun e => G.src e = v)).erase e₀,
          edgeStepFlow G e₀ x e = 0 :=
        Finset.sum_eq_zero fun e he => by
          simp [edgeStepFlow, (Finset.mem_erase.mp he).1]
      rw [hrest, add_zero]
      simp [edgeStepFlow, hsv]
    · simp only [hsv, ↓reduceIte]
      refine Finset.sum_eq_zero fun e he => ?_
      have hne : e ≠ e₀ := fun h => hsv (h ▸ (Finset.mem_filter.mp he).2)
      simp [edgeStepFlow, hne]
  rw [hd_sum, hs_sum]
  have hs_mem : G.src e₀ ∈ ({x, y} : Finset V) := by rw [← hep]; simp
  have hd_mem : G.dst e₀ ∈ ({x, y} : Finset V) := by rw [← hep]; simp
  have hx_mem : x ∈ ({G.src e₀, G.dst e₀} : Finset V) := by rw [hep]; simp
  have hy_mem : y ∈ ({G.src e₀, G.dst e₀} : Finset V) := by rw [hep]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs_mem hd_mem hx_mem hy_mem
  by_cases hxy : x = y
  · subst hxy
    have hsx : G.src e₀ = x := by rcases hs_mem with h | h <;> exact h
    have hdx : G.dst e₀ = x := by rcases hd_mem with h | h <;> exact h
    rw [hsx, hdx]
    by_cases hvx : x = v <;> simp [hvx]
  · by_cases hsx : G.src e₀ = x
    · have hdy : G.dst e₀ = y := by
        rcases hy_mem with hy1 | hy2
        · exact False.elim (hxy (hsx.symm.trans hy1.symm))
        · exact hy2.symm
      rw [hsx, hdy]
      by_cases hvy : y = v <;> by_cases hvx : x = v <;> simp [hvy, hvx]
    · have hsy : G.src e₀ = y := by
        rcases hs_mem with h1 | h2
        · exact False.elim (hsx h1)
        · exact h2
      have hdx : G.dst e₀ = x := by
        rcases hx_mem with hx1 | hx2
        · exact False.elim (hsx hx1.symm)
        · exact hx2.symm
      rw [hsy, hdx]
      have hyx : ¬(y = x) := fun h => hxy h.symm
      simp only [hyx, ↓reduceIte]
      by_cases hvy : y = v <;> by_cases hvx : x = v <;> simp [hvy, hvx]

/-- **Shared-Vertex Two-Zero Kempe Elimination Theorem**:
on any finite oriented multigraph `G`, if two distinct zero edges `e₁ ≠ e₂` of a Klein-four
circulation `φ` share a vertex `w` with opposite endpoints `u₁, u₂`, and `u₂` lies in
`compOf G (kempeEdges φ a b) u₁` for distinct nonzero colors `a ≠ b`, then toggling `φ` by
`+(a + b)` along the `(a, b)`-trail closed by `e₁, e₂` through `w` produces a Klein-four
circulation `φ'` erasing *both* `e₁` and `e₂` (`zeroEdges φ' = ((zeroEdges φ).erase e₁).erase e₂`). -/
theorem exists_kleinFour_erase_two_zeros_of_sharedVertex_kempeJoin
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E}
    {φ : E → ZMod 2 × ZMod 2} (hφ : IsCirculation G φ)
    {e₁ e₂ : E} (he₁ : e₁ ∈ zeroEdges φ) (he₂ : e₂ ∈ zeroEdges φ) (he12 : e₁ ≠ e₂)
    {w u₁ u₂ : V}
    (hep₁ : ({G.src e₁, G.dst e₁} : Finset V) = {w, u₁})
    (hep₂ : ({G.src e₂, G.dst e₂} : Finset V) = {w, u₂})
    {a b : ZMod 2 × ZMod 2} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (hjoin : u₂ ∈ compOf G (kempeEdges φ a b) u₁) :
    ∃ φ' : E → ZMod 2 × ZMod 2,
      IsCirculation G φ' ∧ zeroEdges φ' = ((zeroEdges φ).erase e₁).erase e₂ := by
  rw [mem_compOf_iff] at hjoin
  rcases nonempty_trail_of_reflTransGen G (kempeEdges φ a b) hjoin with ⟨T⟩
  have he₁_zero : φ e₁ = 0 := (Finset.mem_filter.mp he₁).2
  have he₂_zero : φ e₂ = 0 := (Finset.mem_filter.mp he₂).2
  have hnotT : ∀ {e : E}, φ e = 0 → e ∉ T.edgeSet := by
    intro e hz hm
    rcases (Finset.mem_filter.mp (T.edgeSet_subset hm)).2 with hca | hcb
    · exact ha (hca.symm.trans hz)
    · exact hb (hcb.symm.trans hz)
  have he₁_notT : e₁ ∉ T.edgeSet := hnotT he₁_zero
  have he₂_notT : e₂ ∉ T.edgeSet := hnotT he₂_zero
  have hep₂' : ({G.src e₂, G.dst e₂} : Finset V) = {u₂, w} := by
    rw [hep₂, Finset.pair_comm]
  let ψ : E → ℤ := fun e => T.flow e + edgeStepFlow G e₁ w e + edgeStepFlow G e₂ u₂ e
  have hψ_circ : ∀ v : V,
      (∑ e ∈ Finset.univ.filter (fun e => G.dst e = v), ψ e) -
      (∑ e ∈ Finset.univ.filter (fun e => G.src e = v), ψ e) = 0 := by
    intro v
    have hT := T.netFlow_eq v
    have h1 := edgeStepFlow_netFlow G e₁ hep₁ v
    have h2 := edgeStepFlow_netFlow G e₂ hep₂' v
    dsimp [ψ]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, Finset.sum_add_distrib]
    linarith
  let δ : E → ZMod 2 × ZMod 2 := fun e => zmod2ScaleKlein (ψ e) (a + b)
  let φ' : E → ZMod 2 × ZMod 2 := fun e => φ e + δ e
  refine ⟨φ', ?_, ?_⟩
  · intro v
    have hδ_v :
        (∑ e ∈ Finset.univ.filter (fun e => G.dst e = v), δ e) =
        (∑ e ∈ Finset.univ.filter (fun e => G.src e = v), δ e) := by
      apply sub_eq_zero.mp
      dsimp [δ]
      rw [← zmod2ScaleKlein_sum, ← zmod2ScaleKlein_sum, ← zmod2ScaleKlein_sub,
        hψ_circ v, zmod2ScaleKlein_zero]
    dsimp [φ']
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hφ v, hδ_v]
  · ext e
    rw [zeroEdges, Finset.mem_filter, Finset.mem_erase, Finset.mem_erase,
      zeroEdges, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    by_cases hee₁ : e = e₁
    · subst hee₁
      have hTf0 : T.flow e = 0 := by
        by_contra hnz
        exact he₁_notT ((T.flow_ne_zero_iff_mem_edgeSet e).mp hnz)
      have hψ1 : ψ e = 1 ∨ ψ e = -1 := by
        dsimp [ψ, edgeStepFlow]
        rw [hTf0]
        by_cases hsw : G.src e = w <;> simp [hsw, he12]
      have hδ_ab : δ e = a + b := zmod2ScaleKlein_unit hψ1 (a + b)
      have hφ'_nz : φ' e ≠ 0 := by
        dsimp [φ']; rw [he₁_zero, zero_add, hδ_ab]
        exact klein_sum_ne_zero a b hab
      simp [he12, hφ'_nz]
    · by_cases hee₂ : e = e₂
      · subst hee₂
        have hTf0 : T.flow e = 0 := by
          by_contra hnz
          exact he₂_notT ((T.flow_ne_zero_iff_mem_edgeSet e).mp hnz)
        have hψ1 : ψ e = 1 ∨ ψ e = -1 := by
          dsimp [ψ, edgeStepFlow]
          rw [hTf0]
          by_cases hsu : G.src e = u₂ <;> simp [hsu, he12.symm]
        have hδ_ab : δ e = a + b := zmod2ScaleKlein_unit hψ1 (a + b)
        have hφ'_nz : φ' e ≠ 0 := by
          dsimp [φ']; rw [he₂_zero, zero_add, hδ_ab]
          exact klein_sum_ne_zero a b hab
        simp [hφ'_nz]
      · by_cases heT : e ∈ T.edgeSet
        · have habs := T.flow_abs_le_one e
          rw [abs_le] at habs
          have hnz := (T.flow_ne_zero_iff_mem_edgeSet e).mpr heT
          have h1 : T.flow e = 1 ∨ T.flow e = -1 := by omega
          have hψ1 : ψ e = 1 ∨ ψ e = -1 := by
            dsimp [ψ, edgeStepFlow]; simp [hee₁, hee₂, h1]
          have hδ_ab : δ e = a + b := zmod2ScaleKlein_unit hψ1 (a + b)
          have heH : φ e = a ∨ φ e = b := (Finset.mem_filter.mp (T.edgeSet_subset heT)).2
          have hφ'_nz : φ' e ≠ 0 := by
            dsimp [φ']; rw [hδ_ab]
            exact klein_add_sum_nonzero a b (φ e) ha hb heH
          have he_nz : φ e ≠ 0 := by
            rcases heH with hca | hcb
            · rw [hca]; exact ha
            · rw [hcb]; exact hb
          simp [hee₁, hee₂, hφ'_nz, he_nz]
        · have hTf0 : T.flow e = 0 := by
            by_contra hnz
            exact heT ((T.flow_ne_zero_iff_mem_edgeSet e).mp hnz)
          have hψ0 : ψ e = 0 := by
            dsimp [ψ, edgeStepFlow]; simp [hTf0, hee₁, hee₂]
          have hδ0 : δ e = 0 := by dsimp [δ]; rw [hψ0, zmod2ScaleKlein_zero]
          dsimp [φ']
          rw [hδ0, add_zero]
          simp [hee₁, hee₂]

/-- **Universal Shared-Vertex Minimal-Zero Kempe Non-Join Theorem**:
for any finite oriented multigraph `G` and any minimal Klein-four circulation `φ`
(`(zeroEdges φ).card = flowResistance G`), if two distinct zero edges `e₁ ≠ e₂` share a vertex `w`
with opposite endpoints `u₁, u₂`, then `u₂ ∉ compOf G (kempeEdges φ a b) u₁` for *all* distinct
nonzero colors `a ≠ b`. -/
theorem not_mem_kempeComp_of_sharedVertex_zeroEdges_of_minimal
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E}
    {φ : E → ZMod 2 × ZMod 2} (hφ : IsCirculation G φ)
    (hmin : (zeroEdges φ).card = flowResistance G)
    {e₁ e₂ : E} (he₁ : e₁ ∈ zeroEdges φ) (he₂ : e₂ ∈ zeroEdges φ) (he12 : e₁ ≠ e₂)
    {w u₁ u₂ : V}
    (hep₁ : ({G.src e₁, G.dst e₁} : Finset V) = {w, u₁})
    (hep₂ : ({G.src e₂, G.dst e₂} : Finset V) = {w, u₂})
    {a b : ZMod 2 × ZMod 2} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    u₂ ∉ compOf G (kempeEdges φ a b) u₁ := by
  intro hjoin
  rcases exists_kleinFour_erase_two_zeros_of_sharedVertex_kempeJoin
      hφ he₁ he₂ he12 hep₁ hep₂ ha hb hab hjoin with ⟨φ', hφ', hZ'⟩
  have he₂_er : e₂ ∈ (zeroEdges φ).erase e₁ := Finset.mem_erase.mpr ⟨he12.symm, he₂⟩
  have hcard_lt : (zeroEdges φ').card < flowResistance G := by
    have her1 := Finset.card_erase_add_one he₁
    have her2 := Finset.card_erase_add_one he₂_er
    rw [hZ']
    omega
  have hrf_le : flowResistance G ≤ (zeroEdges φ').card :=
    (flowResistance_le_iff G _).mpr
      ((hasFlowResistanceLe_iff_kleinFourZerosLe G _).mpr ⟨φ', hφ', le_rfl⟩)
  omega

/-- **Isolated Matching-Zero Kempe Arm Theorem**:
on any loopless cubic graph `G` with a matching-zero Klein-four circulation `φ`
(`∀ w, (incidentEdges G w ∩ zeroEdges φ).card ≤ 1`), if `e₀ ∈ zeroEdges φ` has endpoints `{u, v}`
with `HasPartnerColor G φ u a`, `cStar ∉ {0, a}`, and `K = compOf G (kempeEdges φ a cStar) u`
contains no other zero-endpoint `w ∈ edgeEndpoints G (zeroEdges φ) \ {u}`, then `v ∉ K`, `K`
contains a cycle, `K.card` and `(cutEdges G K).card` are odd, `e₀ ∈ cutEdges G K`, and
`cutEdges G K \ {e₀} ⊆ colorEdges φ (a + cStar)`. -/
theorem isolated_matchingZero_arm_properties
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G)
    {φ : E → ZMod 2 × ZMod 2} (hφ : IsCirculation G φ)
    (hmatch : ∀ w : V, (incidentEdges G w ∩ zeroEdges φ).card ≤ 1)
    {e₀ : E} (he₀ : e₀ ∈ zeroEdges φ)
    {u v : V} (hep : ({G.src e₀, G.dst e₀} : Finset V) = {u, v})
    {a cStar : ZMod 2 × ZMod 2} (ha : a ≠ 0) (hcs : cStar ≠ 0) (hacs : a ≠ cStar)
    (hu_col : HasPartnerColor G φ u a)
    (hiso : ∀ w ∈ edgeEndpoints G (zeroEdges φ), w ≠ u → w ∉ compOf G (kempeEdges φ a cStar) u) :
    let H := kempeEdges φ a cStar
    let K := compOf G H u
    let b := a + cStar
    v ∉ K ∧
    ContainsCycleIn G K ∧
    Odd K.card ∧
    Odd (cutEdges G K).card ∧
    e₀ ∈ cutEdges G K ∧
    cutEdges G K \ {e₀} ⊆ colorEdges φ b := by
  dsimp only
  set H := kempeEdges φ a cStar
  set K := compOf G H u
  set b := a + cStar
  have huv_ne : u ≠ v := by
    rintro rfl
    rw [Finset.insert_eq_of_mem (Finset.mem_singleton_self u)] at hep
    have hs : G.src e₀ = u := Finset.mem_singleton.mp (hep ▸ Finset.mem_insert_self _ _)
    have hd : G.dst e₀ = u := Finset.mem_singleton.mp
      (hep ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    exact hcubic.1 e₀ (hs.trans hd.symm)
  have hu_inc_e₀ : e₀ ∈ incidentEdges G u := (inc_iff_of_ep hep u).mpr (Or.inl rfl)
  have hv_inc_e₀ : e₀ ∈ incidentEdges G v := (inc_iff_of_ep hep v).mpr (Or.inr rfl)
  have hu_in_D : u ∈ edgeEndpoints G (zeroEdges φ) :=
    (mem_edgeEndpoints_iff G (zeroEdges φ) u).mpr ⟨e₀, Finset.mem_inter.mpr ⟨hu_inc_e₀, he₀⟩⟩
  have hv_in_D : v ∈ edgeEndpoints G (zeroEdges φ) :=
    (mem_edgeEndpoints_iff G (zeroEdges φ) v).mpr ⟨e₀, Finset.mem_inter.mpr ⟨hv_inc_e₀, he₀⟩⟩
  have hv_not : v ∉ K := hiso v hv_in_D huv_ne.symm
  have hu_in_K : u ∈ K := mem_compOf_self G H u
  have hu_Z_eq : incidentEdges G u ∩ zeroEdges φ = {e₀} := by
    have hsub : ({e₀} : Finset E) ⊆ incidentEdges G u ∩ zeroEdges φ :=
      Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨hu_inc_e₀, he₀⟩)
    exact (Finset.eq_of_subset_of_card_le hsub (by simpa using hmatch u)).symm
  have hu1_card : (incidentEdges G u ∩ zeroEdges φ).card = 1 := by rw [hu_Z_eq]; simp
  have hw_not_D : ∀ w ∈ K, w ≠ u → w ∉ edgeEndpoints G (zeroEdges φ) :=
    fun w hwK hwu hwD => hiso w hwD hwu hwK
  have hdegH_two : ∀ w ∈ K, (incidentEdges G w ∩ H).card = 2 := by
    intro w hwK
    have heq : incidentEdges G w ∩ H =
        (incidentEdges G w ∩ colorEdges φ a) ∪ (incidentEdges G w ∩ colorEdges φ cStar) := by
      ext e; simp [H, kempeEdges, colorEdges, and_or_left]
    have hdisj : Disjoint (incidentEdges G w ∩ colorEdges φ a)
        (incidentEdges G w ∩ colorEdges φ cStar) := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      exact hacs ((Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).2.symm.trans
        (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2)
    by_cases hwu : w = u
    · subst hwu
      have hc0 := card_colorEdges_zero_of_zeroDeg_one_hasPartnerColor_ne
        hcubic hφ hu1_card hu_col hcs hacs.symm
      rw [heq, Finset.card_union_of_disjoint hdisj, hu_col.2, hc0]
    · have hnotD := hw_not_D w hwK hwu
      rw [heq, Finset.card_union_of_disjoint hdisj,
        card_incident_colorEdges_of_notMem_zero hcubic hφ ha hnotD,
        card_incident_colorEdges_of_notMem_zero hcubic hφ hcs hnotD]
  have hK_mem_fc : K ∈ factorComponents G H :=
    Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩
  have hcutH_empty : cutEdges G K ∩ H = ∅ :=
    cutEdges_inter_factor_eq_empty_of_mem_factorComponents G H hK_mem_fc
  have hcycK : ContainsCycleIn G K := by
    have hdeg := subgraph_degree_sum_eq_two_mul_internal_add_cut hcubic.1 H K
    rw [hcutH_empty, Finset.card_empty, add_zero,
      Finset.sum_congr rfl hdegH_two, Finset.sum_const, smul_eq_mul, mul_comm] at hdeg
    have hle : K.card ≤ (internalEdges G K).card := by
      have hint_eq : (internalEdges G K ∩ H).card = K.card := by omega
      rw [← hint_eq]
      exact Finset.card_le_card Finset.inter_subset_left
    exact (exists_short_closedTrailIn_of_card_le_internalEdges hcubic.1 ⟨u, hu_in_K⟩ hle).choose_spec.2.2.2
  have hoddK : Odd K.card := by
    let Ccs := colorEdges φ cStar
    have hsub_cs : Ccs ⊆ H := fun e he =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inr (Finset.mem_filter.mp he).2⟩
    have hcut_cs : (cutEdges G K ∩ Ccs).card = 0 := by
      rw [Finset.card_eq_zero, ← Finset.subset_empty, ← hcutH_empty]
      exact Finset.inter_subset_inter_left hsub_cs
    have hdeg_cs := subgraph_degree_sum_eq_two_mul_internal_add_cut hcubic.1 Ccs K
    rw [hcut_cs, add_zero] at hdeg_cs
    have hu_cs0 : (incidentEdges G u ∩ Ccs).card = 0 :=
      card_colorEdges_zero_of_zeroDeg_one_hasPartnerColor_ne hcubic hφ hu1_card hu_col hcs hacs.symm
    have hother_cs1 : ∀ w ∈ K.erase u, (incidentEdges G w ∩ Ccs).card = 1 := by
      intro w hw
      rcases Finset.mem_erase.mp hw with ⟨hwu, hwK⟩
      exact card_incident_colorEdges_of_notMem_zero hcubic hφ hcs (hw_not_D w hwK hwu)
    have hsum_cs : ∑ w ∈ K, (incidentEdges G w ∩ Ccs).card = (K.erase u).card := by
      rw [← Finset.add_sum_erase K _ hu_in_K, hu_cs0, zero_add,
        Finset.sum_congr rfl hother_cs1, Finset.sum_const, smul_eq_mul, mul_one]
    have her : (K.erase u).card + 1 = K.card := Finset.card_erase_add_one hu_in_K
    refine ⟨(internalEdges G K ∩ Ccs).card, ?_⟩
    omega
  have hoddCut : Odd (cutEdges G K).card :=
    (odd_cutEdges_iff_odd_card_of_isLooplessCubic hcubic K).mpr hoddK
  have he₀_cut : e₀ ∈ cutEdges G K := by
    rw [mem_cutEdges_iff]
    dsimp [CrossesCut]
    have hmu : u ∈ ({G.src e₀, G.dst e₀} : Finset V) := by rw [hep]; simp
    have hmv : v ∈ ({G.src e₀, G.dst e₀} : Finset V) := by rw [hep]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmu hmv
    rcases hmu with rfl | rfl <;> rcases hmv with h1 | h2
    · exact False.elim (huv_ne h1.symm)
    · exact Or.inl ⟨hu_in_K, h2.symm ▸ hv_not⟩
    · exact Or.inr ⟨h1.symm ▸ hv_not, hu_in_K⟩
    · exact False.elim (huv_ne h2.symm)
  have hmono_b : cutEdges G K \ {e₀} ⊆ colorEdges φ b := by
    intro e he
    rcases Finset.mem_sdiff.mp he with ⟨he_cut, he_ne⟩
    rw [Finset.mem_singleton] at he_ne
    have he_notH : e ∉ H := fun hm =>
      Finset.notMem_empty e (hcutH_empty ▸ Finset.mem_inter.mpr ⟨he_cut, hm⟩)
    have hex_w : ∃ w ∈ K, e ∈ incidentEdges G w := by
      rcases (mem_cutEdges_iff G K e).mp he_cut with ⟨hs, _⟩ | ⟨_, hd⟩
      · exact ⟨G.src e, hs, Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inr rfl⟩⟩
      · exact ⟨G.dst e, hd, Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inl rfl⟩⟩
    rcases hex_w with ⟨w, hwK, hinc_w⟩
    have hnot_a : φ e ≠ a := fun hcol =>
      he_notH (Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inl hcol⟩)
    have hnot_cs : φ e ≠ cStar := fun hcol =>
      he_notH (Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inr hcol⟩)
    have hnot_zero : φ e ≠ 0 := by
      intro hz0
      have heZ : e ∈ incidentEdges G w ∩ zeroEdges φ :=
        Finset.mem_inter.mpr ⟨hinc_w, Finset.mem_filter.mpr ⟨Finset.mem_univ e, hz0⟩⟩
      by_cases hwu : w = u
      · subst hwu
        rw [hu_Z_eq, Finset.mem_singleton] at heZ
        exact he_ne heZ
      · exact hw_not_D w hwK hwu ((mem_edgeEndpoints_iff G (zeroEdges φ) w).mpr ⟨e, heZ⟩)
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ e, klein_fourth_color_match a cStar (φ e) ha hcs hacs hnot_zero hnot_a hnot_cs⟩
  exact ⟨hv_not, hcycK, hoddK, hoddCut, he₀_cut, hmono_b⟩

end TruthMines.TutteFiveFlowConjecture
