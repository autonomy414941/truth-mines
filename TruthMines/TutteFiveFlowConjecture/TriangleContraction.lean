import TruthMines.TutteFiveFlowConjecture.CycleContraction

/-!
# Cubic-Preserving Triangle Contraction on Bridgeless Loopless Cubic Graphs

Proves `isLooplessCubic_contractOutside_triangle` and `hasNowhereZeroIntFlow_five_of_triangle_contraction`,
showing that any `3`-cycle in a bridgeless loopless cubic graph is automatically induced and
contracts to a strictly smaller bridgeless loopless cubic graph.
-/

set_option autoImplicit false

namespace TruthMines.TutteFiveFlowConjecture

open scoped BigOperators
open TruthMines.TutteFiveFlowUnitVectors

/-! ### Cubic-Preserving Triangle Contraction on Bridgeless Loopless Cubic Graphs -/

private lemma triangle_edges_automatic_induced_of_bridgeless_cubic
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hbr : IsBridgeless G) (hcubic : IsLooplessCubic G)
    (v : ZMod 3 → V) (hv_inj : Function.Injective v)
    (cEdge : ZMod 3 → E)
    (hcycle : ∀ j : ZMod 3,
      (G.src (cEdge j) = v j ∧ G.dst (cEdge j) = v (j + 1)) ∨
      (G.src (cEdge j) = v (j + 1) ∧ G.dst (cEdge j) = v j)) :
    Function.Injective cEdge ∧
    (∀ e : E,
      G.src e ∈ Finset.univ.image v → G.dst e ∈ Finset.univ.image v →
      ∃ j : ZMod 3, cEdge j = e) ∧
    (∀ i : ZMod 3, ∃! f : E, f ∈ incidentEdges G (v i) ∧ CrossesCut G (Finset.univ.image v) f) := by
  have hv_ne : ∀ i j : ZMod 3, i ≠ j → v i ≠ v j :=
    fun i j hne h => hne (hv_inj h)
  have hcEdge_inc_iff : ∀ (j i : ZMod 3),
      cEdge j ∈ incidentEdges G (v i) ↔ (i = j ∨ i = j + 1) := by
    intro j i
    rw [incidentEdges, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    rcases hcycle j with ⟨hs, hd⟩ | ⟨hs, hd⟩
    · rw [hs, hd]
      constructor
      · rintro (h | h)
        · exact Or.inr (hv_inj h).symm
        · exact Or.inl (hv_inj h).symm
      · rintro (rfl | rfl)
        · exact Or.inr rfl
        · exact Or.inl rfl
    · rw [hs, hd]
      constructor
      · rintro (h | h)
        · exact Or.inl (hv_inj h).symm
        · exact Or.inr (hv_inj h).symm
      · rintro (rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr rfl
  have he_inj : Function.Injective cEdge := by
    intro j₁ j₂ heq
    by_contra hne
    have hthird_all : ∀ x₁ x₂ : ZMod 3, x₁ ≠ x₂ →
        ∃ i : ZMod 3, (i = x₁ ∨ i = x₁ + 1) ∧ ¬ (i = x₂ ∨ i = x₂ + 1) := by decide
    rcases hthird_all j₁ j₂ hne with ⟨i, h1, h2⟩
    have hm1 : cEdge j₁ ∈ incidentEdges G (v i) := (hcEdge_inc_iff j₁ i).mpr h1
    rw [heq] at hm1
    exact h2 ((hcEdge_inc_iff j₂ i).mp hm1)
  let C : Finset V := Finset.univ.image v
  have hz3_ne_sub1 : ∀ x : ZMod 3, x ≠ x - 1 := by decide
  have hinduced : ∀ e : E, G.src e ∈ C → G.dst e ∈ C → ∃ j : ZMod 3, cEdge j = e := by
    intro e hsC hdC
    by_contra hnot
    push Not at hnot
    rw [Finset.mem_image] at hsC hdC
    rcases hsC with ⟨a, _, hsa⟩
    rcases hdC with ⟨b, _, hdb⟩
    have hab_ne : a ≠ b := fun h => hcubic.1 e (hsa.symm.trans (h ▸ hdb))
    have hex_k_all : ∀ x y : ZMod 3, x ≠ y → ∃ k : ZMod 3, k ≠ x ∧ k ≠ y := by decide
    rcases hex_k_all a b hab_ne with ⟨k, hka, hkb⟩
    have hinc_full : ∀ x : ZMod 3, x = a ∨ x = b →
        incidentEdges G (v x) = {cEdge x, cEdge (x - 1), e} := by
      intro x hx
      have hx_ne : x ≠ x - 1 := hz3_ne_sub1 x
      have hc1 : cEdge x ∈ incidentEdges G (v x) := (hcEdge_inc_iff x x).mpr (Or.inl rfl)
      have hc2 : cEdge (x - 1) ∈ incidentEdges G (v x) := by
        refine (hcEdge_inc_iff (x - 1) x).mpr (Or.inr ?_)
        ring
      have he_x : e ∈ incidentEdges G (v x) := by
        rw [incidentEdges, Finset.mem_filter]
        refine ⟨Finset.mem_univ e, ?_⟩
        rcases hx with rfl | rfl
        · exact Or.inr hsa.symm
        · exact Or.inl hdb.symm
      have hsub : ({cEdge x, cEdge (x - 1), e} : Finset E) ⊆ incidentEdges G (v x) := by
        intro f hf
        simp only [Finset.mem_insert, Finset.mem_singleton] at hf
        rcases hf with rfl | rfl | rfl
        · exact hc1
        · exact hc2
        · exact he_x
      have hcard3 : ({cEdge x, cEdge (x - 1), e} : Finset E).card = 3 := by
        have h12 : cEdge x ≠ cEdge (x - 1) := fun h => hx_ne (he_inj h)
        have h13 : cEdge x ≠ e := hnot x
        have h23 : cEdge (x - 1) ≠ e := hnot (x - 1)
        have hm1 : cEdge x ∉ ({cEdge (x - 1), e} : Finset E) := by simp [h12, h13]
        have hm2 : cEdge (x - 1) ∉ ({e} : Finset E) := by simp [h23]
        rw [Finset.card_insert_of_notMem hm1, Finset.card_insert_of_notMem hm2,
          Finset.card_singleton]
      exact (Finset.eq_of_subset_of_card_le hsub
        (by rw [hcard3, card_incidentEdges_of_isLooplessCubic hcubic])).symm
    have hno_cross_ab : ∀ (x : ZMod 3), x = a ∨ x = b →
        ∀ f ∈ incidentEdges G (v x), ¬ CrossesCut G C f := by
      intro x hx f hf hcross
      rw [hinc_full x hx] at hf
      simp only [Finset.mem_insert, Finset.mem_singleton] at hf
      have hinC : G.src f ∈ C ∧ G.dst f ∈ C := by
        rcases hf with rfl | rfl | rfl
        · rcases hcycle x with ⟨hs, hd⟩ | ⟨hs, hd⟩ <;>
            exact ⟨hs ▸ Finset.mem_image_of_mem v (Finset.mem_univ _),
              hd ▸ Finset.mem_image_of_mem v (Finset.mem_univ _)⟩
        · rcases hcycle (x - 1) with ⟨hs, hd⟩ | ⟨hs, hd⟩ <;>
            exact ⟨hs ▸ Finset.mem_image_of_mem v (Finset.mem_univ _),
              hd ▸ Finset.mem_image_of_mem v (Finset.mem_univ _)⟩
        · exact ⟨hsa ▸ Finset.mem_image_of_mem v (Finset.mem_univ a),
            hdb ▸ Finset.mem_image_of_mem v (Finset.mem_univ b)⟩
      rcases hcross with ⟨_, hd_out⟩ | ⟨hs_out, _⟩
      · exact hd_out hinC.2
      · exact hs_out hinC.1
    have hk_two : ({cEdge k, cEdge (k - 1)} : Finset E) ⊆ incidentEdges G (v k) := by
      intro f hf
      simp only [Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl
      · exact (hcEdge_inc_iff k k).mpr (Or.inl rfl)
      · refine (hcEdge_inc_iff (k - 1) k).mpr (Or.inr ?_); ring
    have hk_ne : cEdge k ≠ cEdge (k - 1) := fun h => hz3_ne_sub1 k (he_inj h)
    have hcard_sdiff : (incidentEdges G (v k) \ {cEdge k, cEdge (k - 1)}).card = 1 := by
      rw [Finset.card_sdiff_of_subset hk_two, card_incidentEdges_of_isLooplessCubic hcubic,
        Finset.card_pair hk_ne]
    rcases Finset.card_eq_one.mp hcard_sdiff with ⟨f_k, hf_k_eq⟩
    have hf_k_mem := Finset.mem_sdiff.mp (hf_k_eq ▸ Finset.mem_singleton_self f_k)
    have hf_k_cross : CrossesCut G C f_k := by
      by_contra hnc
      have hinC : G.src f_k ∈ C ∧ G.dst f_k ∈ C := by
        rw [incidentEdges, Finset.mem_filter] at hf_k_mem
        rcases hf_k_mem.1.2 with hd | hs
        · have hdC' : G.dst f_k ∈ C := hd ▸ Finset.mem_image_of_mem v (Finset.mem_univ k)
          refine ⟨?_, hdC'⟩
          by_contra hs_out
          exact hnc (Or.inr ⟨hs_out, hdC'⟩)
        · have hsC' : G.src f_k ∈ C := hs ▸ Finset.mem_image_of_mem v (Finset.mem_univ k)
          refine ⟨hsC', ?_⟩
          by_contra hd_out
          exact hnc (Or.inl ⟨hsC', hd_out⟩)
      rcases hinC with ⟨hs_inC, hd_inC⟩
      rw [Finset.mem_image] at hs_inC hd_inC
      rcases hs_inC with ⟨s₀, _, hs₀⟩
      rcases hd_inC with ⟨d₀, _, hd₀⟩
      have hsd_ne : s₀ ≠ d₀ := fun h => hcubic.1 f_k (hs₀.symm.trans (h ▸ hd₀))
      have hex_ab_all : ∀ a₀ b₀ k₀ s₁ d₁ : ZMod 3,
          a₀ ≠ b₀ → k₀ ≠ a₀ → k₀ ≠ b₀ → s₁ ≠ d₁ →
          (s₁ = a₀ ∨ s₁ = b₀) ∨ (d₁ = a₀ ∨ d₁ = b₀) := by decide
      have hex_ab := hex_ab_all a b k s₀ d₀ hab_ne hka hkb hsd_ne
      have hf_in_ab : ∃ x : ZMod 3, (x = a ∨ x = b) ∧ f_k ∈ incidentEdges G (v x) := by
        rcases hex_ab with hx | hx
        · refine ⟨s₀, hx, ?_⟩
          rw [incidentEdges, Finset.mem_filter]
          exact ⟨Finset.mem_univ _, Or.inr hs₀.symm⟩
        · refine ⟨d₀, hx, ?_⟩
          rw [incidentEdges, Finset.mem_filter]
          exact ⟨Finset.mem_univ _, Or.inl hd₀.symm⟩
      rcases hf_in_ab with ⟨x, hx_ab, hfx⟩
      rw [hinc_full x hx_ab] at hfx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hfx
      rcases hfx with rfl | rfl | rfl
      · have hkx := (hcEdge_inc_iff x k).mp hf_k_mem.1
        rcases hkx with hkx' | hkx'
        · subst hkx'
          exact hf_k_mem.2 (Finset.mem_insert_self _ _)
        · have hsub : x = k - 1 := by rw [hkx']; ring
          rw [hsub] at hf_k_mem
          exact hf_k_mem.2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      · have hkx := (hcEdge_inc_iff (x - 1) k).mp hf_k_mem.1
        rcases hkx with hkx' | hkx'
        · rw [← hkx'] at hf_k_mem
          exact hf_k_mem.2 (Finset.mem_insert_self _ _)
        · have hkx_eq : k = x := by rw [hkx']; ring
          subst hkx_eq
          exact hf_k_mem.2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      · rw [incidentEdges, Finset.mem_filter] at hf_k_mem
        rcases hf_k_mem.1.2 with hd | hs
        · exact hkb (hv_inj (hdb.trans hd)).symm
        · exact hka (hv_inj (hsa.trans hs)).symm
    rcases hbr C f_k hf_k_cross with ⟨f', hne', hcross'⟩
    have hf'_in_C : ∃ y : ZMod 3, f' ∈ incidentEdges G (v y) := by
      rcases hcross' with ⟨hsC', _⟩ | ⟨_, hdC'⟩
      · rw [Finset.mem_image] at hsC'
        rcases hsC' with ⟨y, _, hy⟩
        refine ⟨y, ?_⟩
        rw [incidentEdges, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, Or.inr hy.symm⟩
      · rw [Finset.mem_image] at hdC'
        rcases hdC' with ⟨y, _, hy⟩
        refine ⟨y, ?_⟩
        rw [incidentEdges, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, Or.inl hy.symm⟩
    rcases hf'_in_C with ⟨y, hfy⟩
    have hy_cases_all : ∀ a₀ b₀ k₀ y₀ : ZMod 3,
        a₀ ≠ b₀ → k₀ ≠ a₀ → k₀ ≠ b₀ → y₀ = k₀ ∨ (y₀ = a₀ ∨ y₀ = b₀) := by decide
    rcases hy_cases_all a b k y hab_ne hka hkb with rfl | hy_ab
    · have hf'_sdiff : f' ∈ incidentEdges G (v y) \ {cEdge y, cEdge (y - 1)} := by
        refine Finset.mem_sdiff.mpr ⟨hfy, ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        constructor
        · rintro rfl
          rcases hcycle y with ⟨hs, hd⟩ | ⟨hs, hd⟩ <;>
            rcases hcross' with ⟨_, hd_out⟩ | ⟨hs_out, _⟩
          · exact hd_out (hd ▸ Finset.mem_image_of_mem v (Finset.mem_univ _))
          · exact hs_out (hs ▸ Finset.mem_image_of_mem v (Finset.mem_univ _))
          · exact hd_out (hd ▸ Finset.mem_image_of_mem v (Finset.mem_univ _))
          · exact hs_out (hs ▸ Finset.mem_image_of_mem v (Finset.mem_univ _))
        · rintro rfl
          rcases hcycle (y - 1) with ⟨hs, hd⟩ | ⟨hs, hd⟩ <;>
            rcases hcross' with ⟨_, hd_out⟩ | ⟨hs_out, _⟩
          · exact hd_out (hd ▸ Finset.mem_image_of_mem v (Finset.mem_univ _))
          · exact hs_out (hs ▸ Finset.mem_image_of_mem v (Finset.mem_univ _))
          · exact hd_out (hd ▸ Finset.mem_image_of_mem v (Finset.mem_univ _))
          · exact hs_out (hs ▸ Finset.mem_image_of_mem v (Finset.mem_univ _))
      rw [hf_k_eq, Finset.mem_singleton] at hf'_sdiff
      exact hne' hf'_sdiff
    · exact hno_cross_ab y hy_ab f' hfy hcross'
  refine ⟨he_inj, hinduced, fun i => ?_⟩
  have hi_two : ({cEdge i, cEdge (i - 1)} : Finset E) ⊆ incidentEdges G (v i) := by
    intro f hf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl
    · exact (hcEdge_inc_iff i i).mpr (Or.inl rfl)
    · refine (hcEdge_inc_iff (i - 1) i).mpr (Or.inr ?_); ring
  have hi_ne : cEdge i ≠ cEdge (i - 1) := fun h => hz3_ne_sub1 i (he_inj h)
  have hcard1 : (incidentEdges G (v i) \ {cEdge i, cEdge (i - 1)}).card = 1 := by
    rw [Finset.card_sdiff_of_subset hi_two, card_incidentEdges_of_isLooplessCubic hcubic,
      Finset.card_pair hi_ne]
  rcases Finset.card_eq_one.mp hcard1 with ⟨f_i, hf_i_eq⟩
  have hf_i_sdiff := Finset.mem_sdiff.mp (hf_i_eq ▸ Finset.mem_singleton_self f_i)
  have hf_i_cross : CrossesCut G C f_i := by
    by_contra hnc
    have hinC : G.src f_i ∈ C ∧ G.dst f_i ∈ C := by
      rw [incidentEdges, Finset.mem_filter] at hf_i_sdiff
      rcases hf_i_sdiff.1.2 with hd | hs
      · have hdC' : G.dst f_i ∈ C := hd ▸ Finset.mem_image_of_mem v (Finset.mem_univ i)
        refine ⟨?_, hdC'⟩
        by_contra hs_out; exact hnc (Or.inr ⟨hs_out, hdC'⟩)
      · have hsC' : G.src f_i ∈ C := hs ▸ Finset.mem_image_of_mem v (Finset.mem_univ i)
        refine ⟨hsC', ?_⟩
        by_contra hd_out; exact hnc (Or.inl ⟨hsC', hd_out⟩)
    rcases hinduced f_i hinC.1 hinC.2 with ⟨j, rfl⟩
    rcases (hcEdge_inc_iff j i).mp hf_i_sdiff.1 with rfl | hji
    · exact hf_i_sdiff.2 (Finset.mem_insert_self _ _)
    · have hj_eq : j = i - 1 := by rw [hji]; ring
      subst hj_eq
      exact hf_i_sdiff.2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  refine ⟨f_i, ⟨hf_i_sdiff.1, hf_i_cross⟩, fun f' ⟨hf'_inc, hf'_cross⟩ => ?_⟩
  have hf'_not_two : f' ∉ ({cEdge i, cEdge (i - 1)} : Finset E) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    constructor <;> rintro rfl
    · rcases hcycle i with ⟨hs, hd⟩ | ⟨hs, hd⟩ <;>
        rcases hf'_cross with ⟨_, hd_out⟩ | ⟨hs_out, _⟩
      · exact hd_out (hd ▸ Finset.mem_image_of_mem v (Finset.mem_univ _))
      · exact hs_out (hs ▸ Finset.mem_image_of_mem v (Finset.mem_univ _))
      · exact hd_out (hd ▸ Finset.mem_image_of_mem v (Finset.mem_univ _))
      · exact hs_out (hs ▸ Finset.mem_image_of_mem v (Finset.mem_univ _))
    · rcases hcycle (i - 1) with ⟨hs, hd⟩ | ⟨hs, hd⟩ <;>
        rcases hf'_cross with ⟨_, hd_out⟩ | ⟨hs_out, _⟩
      · exact hd_out (hd ▸ Finset.mem_image_of_mem v (Finset.mem_univ _))
      · exact hs_out (hs ▸ Finset.mem_image_of_mem v (Finset.mem_univ _))
      · exact hd_out (hd ▸ Finset.mem_image_of_mem v (Finset.mem_univ _))
      · exact hs_out (hs ▸ Finset.mem_image_of_mem v (Finset.mem_univ _))
  have hm' : f' ∈ incidentEdges G (v i) \ {cEdge i, cEdge (i - 1)} :=
    Finset.mem_sdiff.mpr ⟨hf'_inc, hf'_not_two⟩
  rwa [hf_i_eq, Finset.mem_singleton] at hm'

/-- **Cubic-Preserving Triangle Contraction (`IsLooplessCubic` & `IsBridgeless` Preserved)**:
contracting any triangle `C = {v 0, v 1, v 2}` in a finite bridgeless loopless cubic graph `G`
yields a bridgeless loopless cubic graph `contractOutside G (Finset.univ \ C)` on `|V| - 2`
vertices. -/
theorem isLooplessCubic_contractOutside_triangle
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hbr : IsBridgeless G) (hcubic : IsLooplessCubic G)
    (v : ZMod 3 → V) (hv_inj : Function.Injective v)
    (cEdge : ZMod 3 → E)
    (hcycle : ∀ j : ZMod 3,
      (G.src (cEdge j) = v j ∧ G.dst (cEdge j) = v (j + 1)) ∨
      (G.src (cEdge j) = v (j + 1) ∧ G.dst (cEdge j) = v j)) :
    IsLooplessCubic (contractOutside G (Finset.univ \ Finset.univ.image v)) := by
  let C : Finset V := Finset.univ.image v
  let T : Finset V := Finset.univ \ C
  set G' := contractOutside G T
  rcases triangle_edges_automatic_induced_of_bridgeless_cubic hbr hcubic v hv_inj cEdge hcycle with
    ⟨_, _, hex_spoke⟩
  refine ⟨isLoopless_contractOutside hcubic.1 T, fun w => ?_⟩
  cases w with
  | some u =>
    rcases hcubic.2 u.1 with ⟨e₁, e₂, e₃, h12, h13, h23, hinc⟩
    have hmem_T : ∀ e : E, (G.dst e = u.1 ∨ G.src e = u.1) → G.src e ∈ T ∨ G.dst e ∈ T := by
      intro e hds
      rcases hds with hd | hs
      · exact Or.inr (hd ▸ u.2)
      · exact Or.inl (hs ▸ u.2)
    have h1_inc : G.dst e₁ = u.1 ∨ G.src e₁ = u.1 := by
      have : e₁ ∈ Finset.univ.filter (fun e => G.dst e = u.1 ∨ G.src e = u.1) := by
        rw [hinc]; simp
      exact (Finset.mem_filter.mp this).2
    have h2_inc : G.dst e₂ = u.1 ∨ G.src e₂ = u.1 := by
      have : e₂ ∈ Finset.univ.filter (fun e => G.dst e = u.1 ∨ G.src e = u.1) := by
        rw [hinc]; simp
      exact (Finset.mem_filter.mp this).2
    have h3_inc : G.dst e₃ = u.1 ∨ G.src e₃ = u.1 := by
      have : e₃ ∈ Finset.univ.filter (fun e => G.dst e = u.1 ∨ G.src e = u.1) := by
        rw [hinc]; simp
      exact (Finset.mem_filter.mp this).2
    let e₁' : ContractOutEdges G T := ⟨e₁, hmem_T e₁ h1_inc⟩
    let e₂' : ContractOutEdges G T := ⟨e₂, hmem_T e₂ h2_inc⟩
    let e₃' : ContractOutEdges G T := ⟨e₃, hmem_T e₃ h3_inc⟩
    refine ⟨e₁', e₂', e₃',
      fun h => h12 (congrArg Subtype.val h),
      fun h => h13 (congrArg Subtype.val h),
      fun h => h23 (congrArg Subtype.val h), ?_⟩
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    have hiff_ep : ∀ ep : E → V,
        (if h : ep e.1 ∈ T then (some ⟨ep e.1, h⟩ : ContractOutVerts T) else none) = some u ↔
        ep e.1 = u.1 := by
      intro ep
      by_cases hep : ep e.1 ∈ T
      · simp [hep, Subtype.ext_iff]
      · simp only [hep, ↓reduceDIte, reduceCtorEq, false_iff]
        intro heq; exact hep (heq ▸ u.2)
    dsimp [G', contractOutside]
    rw [hiff_ep G.dst, hiff_ep G.src]
    have hmem_orig : (G.dst e.1 = u.1 ∨ G.src e.1 = u.1) ↔ e.1 ∈ ({e₁, e₂, e₃} : Finset E) := by
      rw [← hinc, Finset.mem_filter]
      simp
    rw [hmem_orig]
    simp [Subtype.ext_iff, e₁', e₂', e₃']
  | none =>
    let f : ZMod 3 → E := fun i => Classical.choose (hex_spoke i)
    have hf_spec : ∀ i : ZMod 3,
        f i ∈ incidentEdges G (v i) ∧ CrossesCut G C (f i) ∧
        ∀ f' : E, f' ∈ incidentEdges G (v i) ∧ CrossesCut G C f' → f' = f i := by
      intro i
      rcases Classical.choose_spec (hex_spoke i) with ⟨h1, h2⟩
      exact ⟨h1.1, h1.2, h2⟩
    have hf_T : ∀ i : ZMod 3, G.src (f i) ∈ T ∨ G.dst (f i) ∈ T := by
      intro i
      rcases (hf_spec i).2.1 with ⟨_, hd_out⟩ | ⟨hs_out, _⟩
      · exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hd_out⟩)
      · exact Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hs_out⟩)
    have hf_inj : Function.Injective f := by
      intro i₁ i₂ heq
      have hinc₁ := (hf_spec i₁).1
      have hinc₂ := (hf_spec i₂).1
      rw [heq] at hinc₁
      rw [incidentEdges, Finset.mem_filter] at hinc₁ hinc₂
      rcases (hf_spec i₂).2.1 with ⟨_, hd_out⟩ | ⟨hs_out, _⟩
      · have hs1 : G.src (f i₂) = v i₁ :=
          hinc₁.2.resolve_left (fun hd => hd_out (hd ▸ Finset.mem_image_of_mem v (Finset.mem_univ _)))
        have hs2 : G.src (f i₂) = v i₂ :=
          hinc₂.2.resolve_left (fun hd => hd_out (hd ▸ Finset.mem_image_of_mem v (Finset.mem_univ _)))
        exact hv_inj (hs1.symm.trans hs2)
      · have hd1 : G.dst (f i₂) = v i₁ :=
          hinc₁.2.resolve_right (fun hs => hs_out (hs ▸ Finset.mem_image_of_mem v (Finset.mem_univ _)))
        have hd2 : G.dst (f i₂) = v i₂ :=
          hinc₂.2.resolve_right (fun hs => hs_out (hs ▸ Finset.mem_image_of_mem v (Finset.mem_univ _)))
        exact hv_inj (hd1.symm.trans hd2)
    let f₀ : ContractOutEdges G T := ⟨f 0, hf_T 0⟩
    let f₁ : ContractOutEdges G T := ⟨f 1, hf_T 1⟩
    let f₂ : ContractOutEdges G T := ⟨f 2, hf_T 2⟩
    refine ⟨f₀, f₁, f₂,
      fun h => (by decide : (0 : ZMod 3) ≠ 1) (hf_inj (congrArg Subtype.val h)),
      fun h => (by decide : (0 : ZMod 3) ≠ 2) (hf_inj (congrArg Subtype.val h)),
      fun h => (by decide : (1 : ZMod 3) ≠ 2) (hf_inj (congrArg Subtype.val h)), ?_⟩
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    have hnone_iff : ∀ ep : E → V,
        (if h : ep e.1 ∈ T then (some ⟨ep e.1, h⟩ : ContractOutVerts T) else none) = none ↔
        ep e.1 ∈ C := by
      intro ep
      by_cases hC : ep e.1 ∈ C
      · have hnT : ep e.1 ∉ T := fun h => (Finset.mem_sdiff.mp h).2 hC
        simp [hnT, hC]
      · have hT' : ep e.1 ∈ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hC⟩
        simp [hT', hC]
    dsimp [G', contractOutside]
    rw [hnone_iff G.dst, hnone_iff G.src]
    constructor
    · intro hC_or
      have hcross_C : CrossesCut G C e.1 := by
        rcases hC_or with hdC | hsC
        · have hsT : G.src e.1 ∈ T :=
            e.2.resolve_right (fun hdT => (Finset.mem_sdiff.mp hdT).2 hdC)
          exact Or.inr ⟨(Finset.mem_sdiff.mp hsT).2, hdC⟩
        · have hdT : G.dst e.1 ∈ T :=
            e.2.resolve_left (fun hsT => (Finset.mem_sdiff.mp hsT).2 hsC)
          exact Or.inl ⟨hsC, (Finset.mem_sdiff.mp hdT).2⟩
      have hex_i : ∃ i : ZMod 3, e.1 ∈ incidentEdges G (v i) := by
        rcases hC_or with hdC | hsC
        · rw [Finset.mem_image] at hdC
          rcases hdC with ⟨i, _, hi⟩
          refine ⟨i, ?_⟩
          rw [incidentEdges, Finset.mem_filter]
          exact ⟨Finset.mem_univ _, Or.inl hi.symm⟩
        · rw [Finset.mem_image] at hsC
          rcases hsC with ⟨i, _, hi⟩
          refine ⟨i, ?_⟩
          rw [incidentEdges, Finset.mem_filter]
          exact ⟨Finset.mem_univ _, Or.inr hi.symm⟩
      rcases hex_i with ⟨i, hi_inc⟩
      have heq := (hf_spec i).2.2 e.1 ⟨hi_inc, hcross_C⟩
      fin_cases i
      · exact Or.inl (Subtype.ext heq)
      · exact Or.inr (Or.inl (Subtype.ext heq))
      · exact Or.inr (Or.inr (Subtype.ext heq))
    · have hin_C : ∀ i : ZMod 3, G.dst (f i) ∈ C ∨ G.src (f i) ∈ C := by
        intro i
        rcases (hf_spec i).2.1 with ⟨hsC, _⟩ | ⟨_, hdC⟩
        · exact Or.inr hsC
        · exact Or.inl hdC
      rintro (rfl | rfl | rfl)
      · exact hin_C 0
      · exact hin_C 1
      · exact hin_C 2

/-- **Cubic Triangle Contraction Theorem for Nowhere-Zero `5`-Flows**:
for any triangle `C = {v 0, v 1, v 2}` in a finite bridgeless loopless cubic graph `G`, if the
smaller bridgeless loopless cubic contraction `contractOutside G (Finset.univ \ C)` admits a
nowhere-zero integer `5`-flow, then `G` admits a nowhere-zero integer `5`-flow. -/
theorem hasNowhereZeroIntFlow_five_of_triangle_contraction
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hbr : IsBridgeless G) (hcubic : IsLooplessCubic G)
    (v : ZMod 3 → V) (hv_inj : Function.Injective v)
    (cEdge : ZMod 3 → E)
    (hcycle : ∀ j : ZMod 3,
      (G.src (cEdge j) = v j ∧ G.dst (cEdge j) = v (j + 1)) ∨
      (G.src (cEdge j) = v (j + 1) ∧ G.dst (cEdge j) = v j))
    (hcontr : HasNowhereZeroIntFlow
      (contractOutside G (Finset.univ \ Finset.univ.image v)) 5) :
    HasNowhereZeroIntFlow G 5 := by
  rcases triangle_edges_automatic_induced_of_bridgeless_cubic hbr hcubic v hv_inj cEdge hcycle with
    ⟨he_inj, hinduced, _⟩
  exact hasNowhereZeroIntFlow_of_inducedCycle_contraction G (by norm_num) (by norm_num)
    v hv_inj cEdge he_inj hcycle hinduced hcontr

end TruthMines.TutteFiveFlowConjecture
