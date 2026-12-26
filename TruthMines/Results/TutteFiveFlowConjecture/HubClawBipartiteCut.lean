module

public import TruthMines.Results.TutteFiveFlowConjecture.CubicHubClawThreeArms
public import TruthMines.Results.TutteFiveFlowConjecture.OddnessFourFiveFlow

/-!
# Closed-Form `(E₂ ∪ E₃)` Bipartition and Bad `6`-Edge-Cut Extraction for `K_{1,3}` Hub-Claws

Establishes the acyclic-side connectivity bounds implied by `IsLooplessCubic G` and
`IsCyclicallyKEdgeConnected G 6` alone (with zero girth hypothesis), constructs the closed-form
bipartition `(Rpos, Rneg)` of `V \ {h, w₁, w₂, w₃}` properly `2`-coloring both nonzero Klein-four
matchings `E₂ = colorEdges φ (0, 1)` and `E₃ = colorEdges φ (1, 1)` when all three hub leaves
are aligned to partner color `(1, 0)`, and proves that any cut failing `{±5/3}` sign-balance on
`B = Rpos ∪ Wpos` (`Wpos ⊆ {h, w₁, w₂, w₃}`, `Wpos.card = 2`) normalizes to a bad `6`-edge cut `X`
with `(cutEdges G X ∩ E₁).card = 0`, `(cutEdges G X ∩ (E₂ ∪ E₃)).card = 4`, monotonic orientation
`negEnd e ∈ X → posEnd e ∈ X`, and `X ∩ W₀ = Wpos`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.TutteFiveFlowConjecture

open scoped BigOperators
open TruthMines.Results.TutteFiveFlowUnitVectors

/-! ### Acyclic-Side Connectivity Bounds from Cyclic `6`-Edge-Connectivity Alone -/

lemma cutEdges_compl_eq_hub
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) (S : Finset V) :
    cutEdges G (Finset.univ \ S) = cutEdges G S := by
  ext e
  simp only [mem_cutEdges_iff, CrossesCut, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
  exact or_comm

/-- On any cyclically `6`-edge-connected loopless cubic multigraph `G`, every vertex subset `S ⊆ V`
and threshold `1 ≤ t ≤ 4` with `t ≤ S.card` and `t ≤ (Finset.univ \ S).card` satisfies
`t + 2 ≤ (cutEdges G S).card`. -/
theorem t_add_two_le_cutEdges_of_cyclicallySixConnected
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G)
    (hcyc6 : IsCyclicallyKEdgeConnected G 6)
    (S : Finset V) {t : ℕ} (ht1 : 1 ≤ t) (ht4 : t ≤ 4)
    (hS : t ≤ S.card) (hSc : t ≤ (Finset.univ \ S).card) :
    t + 2 ≤ (cutEdges G S).card := by
  by_cases hcycS : ContainsCycleIn G S
  · by_cases hcycSc : ContainsCycleIn G (Finset.univ \ S)
    · have h6 := hcyc6 S hcycS hcycSc
      omega
    · have hSc_ne : (Finset.univ \ S).Nonempty := Finset.card_pos.mp (by omega)
      have hint_lt : (internalEdges G (Finset.univ \ S)).card < (Finset.univ \ S).card := by
        by_contra hge
        exact hcycSc (exists_short_closedTrailIn_of_card_le_internalEdges
          hcubic.1 hSc_ne (by omega)).choose_spec.2.2.2
      have h3 := three_mul_card_eq_two_mul_internalEdges_add_cutEdges hcubic (Finset.univ \ S)
      rw [cutEdges_compl_eq_hub] at h3
      omega
  · have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hint_lt : (internalEdges G S).card < S.card := by
      by_contra hge
      exact hcycS (exists_short_closedTrailIn_of_card_le_internalEdges
        hcubic.1 hS_ne (by omega)).choose_spec.2.2.2
    have h3 := three_mul_card_eq_two_mul_internalEdges_add_cutEdges hcubic S
    omega

/-- Every cyclically `6`-edge-connected loopless cubic multigraph is `3`-edge-connected and
bridgeless. -/
theorem isBridgeless_of_isLooplessCubic_of_cyclicallySixConnected
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G)
    (hcyc6 : IsCyclicallyKEdgeConnected G 6) :
    IsBridgeless G := by
  intro S e₀ hc₀
  have he₀ : e₀ ∈ cutEdges G S := (mem_cutEdges_iff G S e₀).mpr hc₀
  have hS1 : 1 ≤ S.card := by
    rcases hc₀ with ⟨hs, _⟩ | ⟨_, hd⟩
    · exact Finset.card_pos.mpr ⟨G.src e₀, hs⟩
    · exact Finset.card_pos.mpr ⟨G.dst e₀, hd⟩
  have hSc1 : 1 ≤ (Finset.univ \ S).card := by
    rcases hc₀ with ⟨_, hd⟩ | ⟨hs, _⟩
    · exact Finset.card_pos.mpr ⟨G.dst e₀, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hd⟩⟩
    · exact Finset.card_pos.mpr ⟨G.src e₀, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hs⟩⟩
  have h3 := t_add_two_le_cutEdges_of_cyclicallySixConnected hcubic hcyc6 S le_rfl (by decide) hS1 hSc1
  rcases Finset.exists_mem_ne (by omega : 1 < (cutEdges G S).card) e₀ with ⟨e', he', hne⟩
  exact ⟨e', hne, (mem_cutEdges_iff G S e').mp he'⟩

/-! ### Closed-Form Bipartition of `E₂ ∪ E₃` Outside `W₀ = {h, w₁, w₂, w₃}` -/

theorem exists_hubClaw_bipartition
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G)
    {φ : E → ZMod 2 × ZMod 2} (hφ : IsCirculation G φ)
    {h : V} {e₁ e₂ e₃ : E} {w₁ w₂ w₃ : V}
    (hc : IsHubClawZero G φ h e₁ e₂ e₃ w₁ w₂ w₃)
    (hw₁ : HasPartnerColor G φ w₁ (1, 0))
    (hw₂ : HasPartnerColor G φ w₂ (1, 0))
    (hw₃ : HasPartnerColor G φ w₃ (1, 0)) :
    let W₀ : Finset V := {h, w₁, w₂, w₃}
    let H : Finset E := colorEdges φ (0, 1) ∪ colorEdges φ (1, 1)
    ∃ (Rpos Rneg : Finset V) (posEnd negEnd : E → V),
      Disjoint Rpos Rneg ∧
      Disjoint Rpos W₀ ∧
      Disjoint Rneg W₀ ∧
      Rpos ∪ Rneg = Finset.univ \ W₀ ∧
      Rpos.card = Rneg.card ∧
      (∀ e ∈ H, posEnd e ∈ Rpos ∧ negEnd e ∈ Rneg ∧
        ((G.src e = posEnd e ∧ G.dst e = negEnd e) ∨
         (G.src e = negEnd e ∧ G.dst e = posEnd e))) ∧
      (∀ S : Finset V,
        (H.filter (fun e => posEnd e ∈ S)).card = 2 * (S ∩ Rpos).card ∧
        (H.filter (fun e => negEnd e ∈ S)).card = 2 * (S ∩ Rneg).card) := by
  intro W₀ H
  have hloop := hcubic.1
  have hW₀_eq : edgeEndpoints G (zeroEdges φ) = W₀ := hc.edgeEndpoints_eq
  let c1 : ZMod 2 × ZMod 2 := (1, 0)
  let c2 : ZMod 2 × ZMod 2 := (0, 1)
  let c3 : ZMod 2 × ZMod 2 := (1, 1)
  have hc2_nz : c2 ≠ 0 := by decide
  have hc3_nz : c3 ≠ 0 := by decide
  have hc2_ne_c1 : c2 ≠ c1 := by decide
  have hc3_ne_c1 : c3 ≠ c1 := by decide
  have hc2_ne_c3 : c2 ≠ c3 := by decide
  let E₂ := colorEdges φ c2
  let E₃ := colorEdges φ c3
  have hdisj23 : Disjoint E₂ E₃ := by
    rw [Finset.disjoint_left]
    intro e h2 h3
    simp only [E₂, E₃, colorEdges, Finset.mem_filter] at h2 h3
    exact hc2_ne_c3 (h2.2.symm.trans h3.2)
  rcases hc.inter_zeroEdges_leaves hloop with ⟨hzw1, hzw2, hzw3⟩
  have hdeg_W₀ : ∀ u ∈ W₀,
      (incidentEdges G u ∩ E₂).card = 0 ∧ (incidentEdges G u ∩ E₃).card = 0 := by
    intro u hu
    simp only [W₀, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · constructor
      · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro e he
        rcases Finset.mem_inter.mp he with ⟨hinc, hcol⟩
        have hz : e ∈ zeroEdges φ := hc.zero_eq ▸ hinc
        simp only [zeroEdges, E₂, colorEdges, Finset.mem_filter] at hz hcol
        exact hc2_nz (hcol.2.symm.trans hz.2)
      · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro e he
        rcases Finset.mem_inter.mp he with ⟨hinc, hcol⟩
        have hz : e ∈ zeroEdges φ := hc.zero_eq ▸ hinc
        simp only [zeroEdges, E₃, colorEdges, Finset.mem_filter] at hz hcol
        exact hc3_nz (hcol.2.symm.trans hz.2)
    · exact ⟨card_colorEdges_zero_of_zeroDeg_one_hasPartnerColor_ne hcubic hφ
        (by rw [hzw1]; simp) hw₁ hc2_nz hc2_ne_c1,
        card_colorEdges_zero_of_zeroDeg_one_hasPartnerColor_ne hcubic hφ
        (by rw [hzw1]; simp) hw₁ hc3_nz hc3_ne_c1⟩
    · exact ⟨card_colorEdges_zero_of_zeroDeg_one_hasPartnerColor_ne hcubic hφ
        (by rw [hzw2]; simp) hw₂ hc2_nz hc2_ne_c1,
        card_colorEdges_zero_of_zeroDeg_one_hasPartnerColor_ne hcubic hφ
        (by rw [hzw2]; simp) hw₂ hc3_nz hc3_ne_c1⟩
    · exact ⟨card_colorEdges_zero_of_zeroDeg_one_hasPartnerColor_ne hcubic hφ
        (by rw [hzw3]; simp) hw₃ hc2_nz hc2_ne_c1,
        card_colorEdges_zero_of_zeroDeg_one_hasPartnerColor_ne hcubic hφ
        (by rw [hzw3]; simp) hw₃ hc3_nz hc3_ne_c1⟩
  have hdeg_R₀ : ∀ v : V, v ∉ W₀ →
      (incidentEdges G v ∩ E₂).card = 1 ∧ (incidentEdges G v ∩ E₃).card = 1 := by
    intro v hv
    have hv' : v ∉ edgeEndpoints G (zeroEdges φ) := by rwa [hW₀_eq]
    exact ⟨card_incident_colorEdges_of_notMem_zero hcubic hφ hc2_nz hv',
      card_incident_colorEdges_of_notMem_zero hcubic hφ hc3_nz hv'⟩
  have hdeg_H : ∀ v : V,
      (v ∈ W₀ → (incidentEdges G v ∩ H).card = 0) ∧
      (v ∉ W₀ → (incidentEdges G v ∩ H).card = 2) := by
    intro v
    have hsplit : incidentEdges G v ∩ H =
        (incidentEdges G v ∩ E₂) ∪ (incidentEdges G v ∩ E₃) := Finset.inter_union_distrib_left _ _ _
    have hd : Disjoint (incidentEdges G v ∩ E₂) (incidentEdges G v ∩ E₃) :=
      hdisj23.mono Finset.inter_subset_right Finset.inter_subset_right
    rw [hsplit, Finset.card_union_of_disjoint hd]
    constructor
    · intro hv; rw [(hdeg_W₀ v hv).1, (hdeg_W₀ v hv).2]
    · intro hv; rw [(hdeg_R₀ v hv).1, (hdeg_R₀ v hv).2]
  have hg_circ : IsCirculation G (fun e => if e ∈ H then (1 : ZMod 2) else 0) := by
    intro v
    have hdisj_ds : Disjoint
        (Finset.univ.filter (fun e : E => G.dst e = v))
        (Finset.univ.filter (fun e : E => G.src e = v)) := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      rw [Finset.mem_filter] at h1 h2
      exact hloop e (h2.2.trans h1.2.symm)
    have hunion_ds :
        Finset.univ.filter (fun e : E => G.dst e = v) ∪
        Finset.univ.filter (fun e : E => G.src e = v) = incidentEdges G v := by
      ext e; simp [incidentEdges]
    have hsum0 : (∑ e ∈ incidentEdges G v, (if e ∈ H then (1 : ZMod 2) else 0)) = 0 := by
      rw [← Finset.sum_filter]
      have hf : (incidentEdges G v).filter (fun e => e ∈ H) = incidentEdges G v ∩ H := by
        ext e; simp
      rw [hf, Finset.sum_const, nsmul_eq_mul, mul_one]
      by_cases hv : v ∈ W₀
      · rw [(hdeg_H v).1 hv]; rfl
      · rw [(hdeg_H v).2 hv]; decide
    rw [← hunion_ds, Finset.sum_union hdisj_ds] at hsum0
    have hneg : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
    exact hneg _ _ hsum0
  rcases lift_zmod2_circulation_to_sign hg_circ with ⟨ψ, hψ_circ, hψ_le1, hψ_mod, hψ_zero⟩
  have hψ_abs : ∀ e ∈ H, |ψ e| = 1 := by
    intro e he
    have hm1 : (ψ e : ZMod 2) = 1 := by simpa [he] using hψ_mod e
    have hnz : ψ e ≠ 0 := fun hz => by rw [hz] at hm1; exact zero_ne_one hm1
    exact le_antisymm (hψ_le1 e) (Int.one_le_abs hnz)
  let ψ₂ : E → ℤ := fun e => if e ∈ E₂ then ψ e else 0
  let ψ₃ : E → ℤ := fun e => if e ∈ E₃ then ψ e else 0
  have hψ_split : ∀ e : E, ψ e = ψ₂ e + ψ₃ e := by
    intro e
    by_cases h2 : e ∈ E₂
    · have h3 : e ∉ E₃ := Finset.disjoint_left.mp hdisj23 h2
      simp [ψ₂, ψ₃, h2, h3]
    · by_cases h3 : e ∈ E₃
      · simp [ψ₂, ψ₃, h2, h3]
      · have hnH : e ∉ H := fun hm => by
          rcases Finset.mem_union.mp hm with hm2 | hm3
          · exact h2 hm2
          · exact h3 hm3
        simp [ψ₂, ψ₃, h2, h3, hψ_zero e (by simp [hnH])]
  let netIn : (E → ℤ) → V → ℤ := fun g v =>
    (∑ e ∈ Finset.univ.filter (fun e => G.dst e = v), g e) -
    (∑ e ∈ Finset.univ.filter (fun e => G.src e = v), g e)
  have hnet_sum_zero : ∀ v : V, netIn ψ₂ v + netIn ψ₃ v = 0 := by
    intro v
    have h0 : netIn ψ v = 0 := sub_eq_zero.mpr (hψ_circ v)
    have hsp : netIn ψ v = netIn ψ₂ v + netIn ψ₃ v := by
      dsimp [netIn]; simp_rw [hψ_split]; simp only [Finset.sum_add_distrib]; linarith
    linarith
  have hnet_single : ∀ {A : Finset E} (_hsub : A ⊆ H) {e₀ : E} {v : V},
      incidentEdges G v ∩ A = {e₀} →
      netIn (fun e => if e ∈ A then ψ e else 0) v =
        if G.dst e₀ = v then ψ e₀ else -ψ e₀ := by
    intro A _ e₀ v he₀
    have he₀_mem : e₀ ∈ incidentEdges G v ∩ A := he₀ ▸ Finset.mem_singleton_self e₀
    have he₀A : e₀ ∈ A := (Finset.mem_inter.mp he₀_mem).2
    have hd_filt : ∀ e ∈ Finset.univ.filter (fun e => G.dst e = v), e ≠ e₀ →
        (if e ∈ A then ψ e else 0) = 0 := by
      intro e hd hne
      have hinc : e ∈ incidentEdges G v :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inl (Finset.mem_filter.mp hd).2⟩
      have hnA : e ∉ A := fun hm => hne (Finset.mem_singleton.mp (he₀ ▸ Finset.mem_inter.mpr ⟨hinc, hm⟩))
      simp [hnA]
    have hs_filt : ∀ e ∈ Finset.univ.filter (fun e => G.src e = v), e ≠ e₀ →
        (if e ∈ A then ψ e else 0) = 0 := by
      intro e hs hne
      have hinc : e ∈ incidentEdges G v :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inr (Finset.mem_filter.mp hs).2⟩
      have hnA : e ∉ A := fun hm => hne (Finset.mem_singleton.mp (he₀ ▸ Finset.mem_inter.mpr ⟨hinc, hm⟩))
      simp [hnA]
    rcases (Finset.mem_filter.mp (Finset.mem_inter.mp he₀_mem).1).2 with hdst | hsrc
    · have hnsrc : G.src e₀ ≠ v := fun hs => hloop e₀ (hs.trans hdst.symm)
      have h1 : ∑ e ∈ Finset.univ.filter (fun e => G.dst e = v), (if e ∈ A then ψ e else 0) = ψ e₀ := by
        rw [Finset.sum_eq_single e₀ hd_filt]
        · simp [he₀A]
        · intro hn; exact False.elim (hn (Finset.mem_filter.mpr ⟨Finset.mem_univ e₀, hdst⟩))
      have h2 : ∑ e ∈ Finset.univ.filter (fun e => G.src e = v), (if e ∈ A then ψ e else 0) = 0 := by
        refine Finset.sum_eq_zero fun e hs => hs_filt e hs ?_
        rintro rfl; exact hnsrc (Finset.mem_filter.mp hs).2
      dsimp [netIn]; rw [h1, h2]; simp [hdst]
    · have hndst : G.dst e₀ ≠ v := fun hd => hloop e₀ (hsrc.trans hd.symm)
      have h1 : ∑ e ∈ Finset.univ.filter (fun e => G.dst e = v), (if e ∈ A then ψ e else 0) = 0 := by
        refine Finset.sum_eq_zero fun e hd => hd_filt e hd ?_
        rintro rfl; exact hndst (Finset.mem_filter.mp hd).2
      have h2 : ∑ e ∈ Finset.univ.filter (fun e => G.src e = v), (if e ∈ A then ψ e else 0) = ψ e₀ := by
        rw [Finset.sum_eq_single e₀ hs_filt]
        · simp [he₀A]
        · intro hn; exact False.elim (hn (Finset.mem_filter.mpr ⟨Finset.mem_univ e₀, hsrc⟩))
      dsimp [netIn]; rw [h1, h2]; simp [hndst]
  have hnet₂_R₀ : ∀ v : V, v ∉ W₀ → netIn ψ₂ v = 1 ∨ netIn ψ₂ v = -1 := by
    intro v hv
    rcases Finset.card_eq_one.mp (hdeg_R₀ v hv).1 with ⟨e₀, he₀⟩
    have he₀H : e₀ ∈ H := Finset.mem_union_left _
      (Finset.mem_inter.mp (he₀ ▸ Finset.mem_singleton_self e₀)).2
    have habs0 : ψ e₀ = 1 ∨ ψ e₀ = -1 := by
      have h := hψ_abs e₀ he₀H; rw [abs_eq (by norm_num)] at h; exact h
    rw [hnet_single Finset.subset_union_left he₀]
    by_cases hd : G.dst e₀ = v
    · simp [hd]; exact habs0
    · simp [hd]; rcases habs0 with h | h <;> [right; left] <;> omega
  have hedge_opp : ∀ e ∈ H,
      G.src e ∉ W₀ ∧ G.dst e ∉ W₀ ∧ netIn ψ₂ (G.src e) + netIn ψ₂ (G.dst e) = 0 := by
    intro e he
    have hs_not : G.src e ∉ W₀ := fun hs => by
      have h0 := (hdeg_H (G.src e)).1 hs
      have hinc : e ∈ incidentEdges G (G.src e) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inr rfl⟩
      have := Finset.card_pos.mpr ⟨e, Finset.mem_inter.mpr ⟨hinc, he⟩⟩; omega
    have hd_not : G.dst e ∉ W₀ := fun hd => by
      have h0 := (hdeg_H (G.dst e)).1 hd
      have hinc : e ∈ incidentEdges G (G.dst e) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inl rfl⟩
      have := Finset.card_pos.mpr ⟨e, Finset.mem_inter.mpr ⟨hinc, he⟩⟩; omega
    refine ⟨hs_not, hd_not, ?_⟩
    have hinc_s : e ∈ incidentEdges G (G.src e) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inr rfl⟩
    have hinc_d : e ∈ incidentEdges G (G.dst e) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inl rfl⟩
    rcases Finset.mem_union.mp he with he2 | he3
    · have hs_eq : incidentEdges G (G.src e) ∩ E₂ = {e} := by
        rcases Finset.card_eq_one.mp (hdeg_R₀ (G.src e) hs_not).1 with ⟨e', he'⟩
        have hmem : e ∈ ({e'} : Finset E) := he' ▸ Finset.mem_inter.mpr ⟨hinc_s, he2⟩
        rwa [← Finset.mem_singleton.mp hmem] at he'
      have hd_eq : incidentEdges G (G.dst e) ∩ E₂ = {e} := by
        rcases Finset.card_eq_one.mp (hdeg_R₀ (G.dst e) hd_not).1 with ⟨e', he'⟩
        have hmem : e ∈ ({e'} : Finset E) := he' ▸ Finset.mem_inter.mpr ⟨hinc_d, he2⟩
        rwa [← Finset.mem_singleton.mp hmem] at he'
      have hns := hnet_single Finset.subset_union_left hs_eq
      have hnd := hnet_single Finset.subset_union_left hd_eq
      have hne_ds : G.dst e ≠ G.src e := (hloop e).symm
      change netIn ψ₂ (G.src e) = _ at hns
      change netIn ψ₂ (G.dst e) = _ at hnd
      rw [hns, hnd]; simp [hne_ds]
    · have hs_eq : incidentEdges G (G.src e) ∩ E₃ = {e} := by
        rcases Finset.card_eq_one.mp (hdeg_R₀ (G.src e) hs_not).2 with ⟨e', he'⟩
        have hmem : e ∈ ({e'} : Finset E) := he' ▸ Finset.mem_inter.mpr ⟨hinc_s, he3⟩
        rwa [← Finset.mem_singleton.mp hmem] at he'
      have hd_eq : incidentEdges G (G.dst e) ∩ E₃ = {e} := by
        rcases Finset.card_eq_one.mp (hdeg_R₀ (G.dst e) hd_not).2 with ⟨e', he'⟩
        have hmem : e ∈ ({e'} : Finset E) := he' ▸ Finset.mem_inter.mpr ⟨hinc_d, he3⟩
        rwa [← Finset.mem_singleton.mp hmem] at he'
      have hns := hnet_single Finset.subset_union_right hs_eq
      have hnd := hnet_single Finset.subset_union_right hd_eq
      have hne_ds : G.dst e ≠ G.src e := (hloop e).symm
      change netIn ψ₃ (G.src e) = _ at hns
      change netIn ψ₃ (G.dst e) = _ at hnd
      have h1 := hnet_sum_zero (G.src e)
      have h2 := hnet_sum_zero (G.dst e)
      rw [hns] at h1; rw [hnd] at h2
      simp only [hne_ds, ↓reduceIte] at h1 h2
      linarith
  let Rpos : Finset V := (Finset.univ \ W₀).filter (fun v => netIn ψ₂ v = 1)
  let Rneg : Finset V := (Finset.univ \ W₀).filter (fun v => netIn ψ₂ v = -1)
  let posEnd : E → V := fun e => if G.src e ∈ Rpos then G.src e else G.dst e
  let negEnd : E → V := fun e => if G.src e ∈ Rpos then G.dst e else G.src e
  have hdisj_pn : Disjoint Rpos Rneg := by
    rw [Finset.disjoint_left]; intro v h1 h2
    have a := (Finset.mem_filter.mp h1).2
    have b := (Finset.mem_filter.mp h2).2; omega
  have hdisj_pW : Disjoint Rpos W₀ := by
    rw [Finset.disjoint_left]; intro v h1 h2
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2 h2
  have hdisj_nW : Disjoint Rneg W₀ := by
    rw [Finset.disjoint_left]; intro v h1 h2
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2 h2
  have hunion_pn : Rpos ∪ Rneg = Finset.univ \ W₀ := by
    ext v; simp only [Rpos, Rneg, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff,
      Finset.mem_univ, true_and]
    refine ⟨by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h, fun hv => ?_⟩
    rcases hnet₂_R₀ v hv with h1 | hm1
    · exact Or.inl ⟨hv, h1⟩
    · exact Or.inr ⟨hv, hm1⟩
  have hpos_neg_H : ∀ e ∈ H, posEnd e ∈ Rpos ∧ negEnd e ∈ Rneg ∧
      ((G.src e = posEnd e ∧ G.dst e = negEnd e) ∨
       (G.src e = negEnd e ∧ G.dst e = posEnd e)) := by
    intro e he
    rcases hedge_opp e he with ⟨hsW, hdW, hopp⟩
    rcases hnet₂_R₀ (G.src e) hsW with hs1 | hsm1
    · have hs_p : G.src e ∈ Rpos :=
        Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hsW⟩, hs1⟩
      have hd_n : G.dst e ∈ Rneg :=
        Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hdW⟩, by linarith⟩
      simp [posEnd, negEnd, hs_p, hd_n]
    · have hs_n : G.src e ∈ Rneg :=
        Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hsW⟩, hsm1⟩
      have hs_np : G.src e ∉ Rpos := Finset.disjoint_right.mp hdisj_pn hs_n
      have hd_p : G.dst e ∈ Rpos :=
        Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hdW⟩, by linarith⟩
      simp [posEnd, negEnd, hs_np, hd_p, hs_n]
  have hcount_S : ∀ S : Finset V,
      (H.filter (fun e => posEnd e ∈ S)).card = 2 * (S ∩ Rpos).card ∧
      (H.filter (fun e => negEnd e ∈ S)).card = 2 * (S ∩ Rneg).card := by
    intro S
    constructor
    · have hmaps : ∀ e ∈ H.filter (fun e => posEnd e ∈ S), posEnd e ∈ S ∩ Rpos := by
        intro e he
        rcases Finset.mem_filter.mp he with ⟨heH, heS⟩
        exact Finset.mem_inter.mpr ⟨heS, (hpos_neg_H e heH).1⟩
      rw [Finset.card_eq_sum_card_fiberwise hmaps]
      have hfib : ∀ u ∈ S ∩ Rpos,
          ((H.filter (fun e => posEnd e ∈ S)).filter (fun e => posEnd e = u)).card = 2 := by
        intro u hu
        rcases Finset.mem_inter.mp hu with ⟨huS, huP⟩
        have huW : u ∉ W₀ := Finset.disjoint_left.mp hdisj_pW huP
        have huN : u ∉ Rneg := Finset.disjoint_left.mp hdisj_pn huP
        have heq : (H.filter (fun e => posEnd e ∈ S)).filter (fun e => posEnd e = u) =
            incidentEdges G u ∩ H := by
          ext e
          simp only [Finset.mem_filter, Finset.mem_inter, incidentEdges, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨heH, _⟩, rfl⟩
            refine ⟨?_, heH⟩
            rcases (hpos_neg_H e heH).2.2 with ⟨hs, _⟩ | ⟨_, hd⟩
            · exact Or.inr hs
            · exact Or.inl hd
          · rintro ⟨hinc, heH⟩
            rcases (hpos_neg_H e heH) with ⟨_, hn_mem, ⟨hs, hd⟩ | ⟨hs, hd⟩⟩
            · rcases hinc with hdu | hsu
              · exact False.elim (huN (hdu ▸ hd ▸ hn_mem))
              · exact ⟨⟨heH, by rw [← hs, hsu]; exact huS⟩, hs.symm.trans hsu⟩
            · rcases hinc with hdu | hsu
              · exact ⟨⟨heH, by rw [← hd, hdu]; exact huS⟩, hd.symm.trans hdu⟩
              · exact False.elim (huN (hsu ▸ hs ▸ hn_mem))
        rw [heq, (hdeg_H u).2 huW]
      rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
    · have hmaps : ∀ e ∈ H.filter (fun e => negEnd e ∈ S), negEnd e ∈ S ∩ Rneg := by
        intro e he
        rcases Finset.mem_filter.mp he with ⟨heH, heS⟩
        exact Finset.mem_inter.mpr ⟨heS, (hpos_neg_H e heH).2.1⟩
      rw [Finset.card_eq_sum_card_fiberwise hmaps]
      have hfib : ∀ u ∈ S ∩ Rneg,
          ((H.filter (fun e => negEnd e ∈ S)).filter (fun e => negEnd e = u)).card = 2 := by
        intro u hu
        rcases Finset.mem_inter.mp hu with ⟨huS, huN⟩
        have huW : u ∉ W₀ := Finset.disjoint_left.mp hdisj_nW huN
        have huP : u ∉ Rpos := Finset.disjoint_right.mp hdisj_pn huN
        have heq : (H.filter (fun e => negEnd e ∈ S)).filter (fun e => negEnd e = u) =
            incidentEdges G u ∩ H := by
          ext e
          simp only [Finset.mem_filter, Finset.mem_inter, incidentEdges, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨heH, _⟩, rfl⟩
            refine ⟨?_, heH⟩
            rcases (hpos_neg_H e heH).2.2 with ⟨_, hd⟩ | ⟨hs, _⟩
            · exact Or.inl hd
            · exact Or.inr hs
          · rintro ⟨hinc, heH⟩
            rcases (hpos_neg_H e heH) with ⟨hp_mem, _, ⟨hs, hd⟩ | ⟨hs, hd⟩⟩
            · rcases hinc with hdu | hsu
              · exact ⟨⟨heH, by rw [← hd, hdu]; exact huS⟩, hd.symm.trans hdu⟩
              · exact False.elim (huP (hsu ▸ hs ▸ hp_mem))
            · rcases hinc with hdu | hsu
              · exact False.elim (huP (hdu ▸ hd ▸ hp_mem))
              · exact ⟨⟨heH, by rw [← hs, hsu]; exact huS⟩, hs.symm.trans hsu⟩
        rw [heq, (hdeg_H u).2 huW]
      rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
  have hcard_eq : Rpos.card = Rneg.card := by
    have ⟨hp, hn⟩ := hcount_S Finset.univ
    have hf1 : H.filter (fun e => posEnd e ∈ Finset.univ) = H :=
      Finset.filter_true_of_mem (fun _ _ => Finset.mem_univ _)
    have hf2 : H.filter (fun e => negEnd e ∈ Finset.univ) = H :=
      Finset.filter_true_of_mem (fun _ _ => Finset.mem_univ _)
    rw [hf1, Finset.univ_inter] at hp
    rw [hf2, Finset.univ_inter] at hn
    omega
  exact ⟨Rpos, Rneg, posEnd, negEnd, hdisj_pn, hdisj_pW, hdisj_nW, hunion_pn,
    hcard_eq, hpos_neg_H, hcount_S⟩
/-! ### Bad `6`-Edge-Cut Extraction for Balanced Hub-Claw Sign Partitions -/

private def b2nHub (b : Bool) : ℕ := if b then 1 else 0

private lemma w0_bool_bounds :
    ∀ b0 b1 b2 b3 x0 x1 x2 x3 : Bool,
      b2nHub b0 + b2nHub b1 + b2nHub b2 + b2nHub b3 = 2 →
      let wp := b2nHub (x0 && b0) + b2nHub (x1 && b1) + b2nHub (x2 && b2) + b2nHub (x3 && b3)
      let wn := b2nHub (x0 && !b0) + b2nHub (x1 && !b1) + b2nHub (x2 && !b2) + b2nHub (x3 && !b3)
      let z  := b2nHub (xor x0 x1) + b2nHub (xor x0 x2) + b2nHub (xor x0 x3)
      wp ≤ wn + z ∧ wp ≤ wn + 2 ∧
      (wp = wn + 2 → (x0 = b0 ∧ x1 = b1 ∧ x2 = b2 ∧ x3 = b3)) := by
  decide

theorem exists_bad_hubClaw_sixCut
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G)
    (hcyc6 : IsCyclicallyKEdgeConnected G 6)
    {φ : E → ZMod 2 × ZMod 2} {h : V} {e₁ e₂ e₃ : E} {w₁ w₂ w₃ : V}
    (hc : IsHubClawZero G φ h e₁ e₂ e₃ w₁ w₂ w₃)
    {Rpos Rneg : Finset V} {posEnd negEnd : E → V}
    (hdisj_pn : Disjoint Rpos Rneg)
    (hdisj_pW : Disjoint Rpos ({h, w₁, w₂, w₃} : Finset V))
    (hdisj_nW : Disjoint Rneg ({h, w₁, w₂, w₃} : Finset V))
    (hunion_pn : Rpos ∪ Rneg = Finset.univ \ ({h, w₁, w₂, w₃} : Finset V))
    (hcard_eq : Rpos.card = Rneg.card)
    (hpos_neg_H : ∀ e ∈ colorEdges φ (0, 1) ∪ colorEdges φ (1, 1),
      posEnd e ∈ Rpos ∧ negEnd e ∈ Rneg ∧
      ((G.src e = posEnd e ∧ G.dst e = negEnd e) ∨
       (G.src e = negEnd e ∧ G.dst e = posEnd e)))
    (hcount_S : ∀ S : Finset V,
      ((colorEdges φ (0, 1) ∪ colorEdges φ (1, 1)).filter (fun e => posEnd e ∈ S)).card =
        2 * (S ∩ Rpos).card ∧
      ((colorEdges φ (0, 1) ∪ colorEdges φ (1, 1)).filter (fun e => negEnd e ∈ S)).card =
        2 * (S ∩ Rneg).card)
    (Wpos : Finset V)
    (hWpos_sub : Wpos ⊆ ({h, w₁, w₂, w₃} : Finset V))
    (hWpos_card : Wpos.card = 2)
    (hno5 : ¬ HasNowhereZeroIntFlow G 5) :
    ∃ X : Finset V,
      (cutEdges G X ∩ colorEdges φ (1, 0)).card = 0 ∧
      (cutEdges G X ∩ (colorEdges φ (0, 1) ∪ colorEdges φ (1, 1))).card = 4 ∧
      (∀ e ∈ colorEdges φ (0, 1) ∪ colorEdges φ (1, 1), negEnd e ∈ X → posEnd e ∈ X) ∧
      (∀ u ∈ ({h, w₁, w₂, w₃} : Finset V), u ∈ X ↔ u ∈ Wpos) := by
  let W₀ : Finset V := {h, w₁, w₂, w₃}
  let E₁ : Finset E := colorEdges φ (1, 0)
  let H : Finset E := colorEdges φ (0, 1) ∪ colorEdges φ (1, 1)
  let B : Finset V := Rpos ∪ Wpos
  rcases hc.hub_ne_leaves hcubic.1 with ⟨hh1, hh2, hh3⟩
  have hW₀_card : W₀.card = 4 := by
    have hm1 : h ∉ ({w₁, w₂, w₃} : Finset V) := by simp [hh1, hh2, hh3]
    have hm2 : w₁ ∉ ({w₂, w₃} : Finset V) := by simp [hc.ne12_u, hc.ne13_u]
    rw [show W₀ = insert h (insert w₁ ({w₂, w₃} : Finset V)) from rfl,
      Finset.card_insert_of_notMem hm1, Finset.card_insert_of_notMem hm2,
      Finset.card_pair hc.ne23_u]
  have hdisj_pWp : Disjoint Rpos Wpos := hdisj_pW.mono_right hWpos_sub
  have hdisj_nWn : Disjoint Rneg (W₀ \ Wpos) := hdisj_nW.mono_right Finset.sdiff_subset
  have hWn_card : (W₀ \ Wpos).card = 2 := by
    have hu : (W₀ \ Wpos) ∪ Wpos = W₀ := Finset.sdiff_union_of_subset hWpos_sub
    have hd : Disjoint (W₀ \ Wpos) Wpos := Finset.sdiff_disjoint
    have hc4 := congrArg Finset.card hu
    rw [Finset.card_union_of_disjoint hd, hW₀_card, hWpos_card] at hc4
    omega
  have hUB_eq : ∀ U : Finset V,
      (U ∩ B).card = (U ∩ Rpos).card + (U ∩ Wpos).card ∧
      (U \ B).card = (U ∩ Rneg).card + (U ∩ (W₀ \ Wpos)).card := by
    intro U
    constructor
    · rw [show U ∩ B = (U ∩ Rpos) ∪ (U ∩ Wpos) from Finset.inter_union_distrib_left U Rpos Wpos,
        Finset.card_union_of_disjoint
          (hdisj_pWp.mono Finset.inter_subset_right Finset.inter_subset_right)]
    · have heq : U \ B = (U ∩ Rneg) ∪ (U ∩ (W₀ \ Wpos)) := by
        ext v
        have hv_cov : v ∈ Rpos ∪ Rneg ∨ v ∈ W₀ := by
          rw [hunion_pn]
          by_cases hvW : v ∈ W₀
          · exact Or.inr hvW
          · exact Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvW⟩)
        have hnp : v ∈ Rneg → v ∉ Rpos := fun hm => Finset.disjoint_right.mp hdisj_pn hm
        have hnW : v ∈ Rneg → v ∉ Wpos := fun hm =>
          Finset.disjoint_left.mp (hdisj_nW.mono_right hWpos_sub) hm
        have hWn_p : v ∈ W₀ → v ∉ Rpos := fun hm => Finset.disjoint_right.mp hdisj_pW hm
        by_cases hvU : v ∈ U
        · rcases hv_cov with hpn | hvW
          · rcases Finset.mem_union.mp hpn with hp | hn
            · have hnN : v ∉ Rneg := Finset.disjoint_left.mp hdisj_pn hp
              have hnW0 : v ∉ W₀ := Finset.disjoint_left.mp hdisj_pW hp
              simp [B, hvU, hp, hnN, hnW0]
            · have hnW0 : v ∉ W₀ := Finset.disjoint_left.mp hdisj_nW hn
              simp [B, hvU, hn, hnp hn, hnW hn, hnW0]
          · have hnN : v ∉ Rneg := Finset.disjoint_right.mp hdisj_nW hvW
            by_cases hvWp : v ∈ Wpos
            · simp [B, hvU, hvW, hvWp, hWn_p hvW, hnN]
            · simp [B, hvU, hvW, hvWp, hWn_p hvW, hnN]
        · simp [hvU]
      rw [heq, Finset.card_union_of_disjoint
        (hdisj_nWn.mono Finset.inter_subset_right Finset.inter_subset_right)]
  have hB_bal : B.card = (Finset.univ \ B).card := by
    have ⟨h1, h2⟩ := hUB_eq Finset.univ
    simp only [Finset.univ_inter] at h1 h2
    omega
  have hfail : ∃ U₀ : Finset V,
      (3 : ℤ) * ((cutEdges G U₀).card : ℤ) <
        (5 : ℤ) * |((U₀ ∩ B).card : ℤ) - ((U₀ \ B).card : ℤ)| := by
    by_contra hall; push Not at hall
    exact hno5 ((cubic_hasNowhereZeroIntFlow_five_iff_balancedSignPartition hcubic).mpr ⟨B, hall⟩)
  rcases hfail with ⟨U₀, hU₀_gt⟩
  have hex_X : ∃ X : Finset V,
      (X \ B).card < (X ∩ B).card ∧
      3 * (cutEdges G X).card < 5 * ((X ∩ B).card - (X \ B).card) := by
    by_cases hpos : (U₀ \ B).card < (U₀ ∩ B).card
    · refine ⟨U₀, hpos, ?_⟩
      have hge0 : (0 : ℤ) ≤ ((U₀ ∩ B).card : ℤ) - ((U₀ \ B).card : ℤ) := by omega
      rw [abs_of_nonneg hge0] at hU₀_gt
      omega
    · let X := Finset.univ \ U₀
      have hpartB : (U₀ ∩ B).card + (X ∩ B).card = B.card := by
        have hu : (U₀ ∩ B) ∪ (X ∩ B) = B := by ext v; by_cases hv : v ∈ U₀ <;> simp [X, hv]
        have hd : Disjoint (U₀ ∩ B) (X ∩ B) := by
          rw [Finset.disjoint_left]; intro v a b
          exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp b).1).2 (Finset.mem_inter.mp a).1
        rw [← Finset.card_union_of_disjoint hd, hu]
      have hpartNB : (U₀ \ B).card + (X \ B).card = (Finset.univ \ B).card := by
        have hu : (U₀ \ B) ∪ (X \ B) = Finset.univ \ B := by
          ext v; by_cases hv : v ∈ U₀ <;> simp [X, hv]
        have hd : Disjoint (U₀ \ B) (X \ B) := by
          rw [Finset.disjoint_left]; intro v a b
          exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp b).1).2 (Finset.mem_sdiff.mp a).1
        rw [← Finset.card_union_of_disjoint hd, hu]
      have hcutX : cutEdges G X = cutEdges G U₀ := cutEdges_compl_eq_hub G U₀
      rw [← hcutX] at hU₀_gt
      have hle0 : ((U₀ ∩ B).card : ℤ) - ((U₀ \ B).card : ℤ) ≤ 0 := by omega
      rw [abs_of_nonpos hle0] at hU₀_gt
      refine ⟨X, by omega, by omega⟩
  rcases hex_X with ⟨X, hX_gt_card, hX_viol⟩
  let intH := (H.filter (fun e => posEnd e ∈ X ∧ negEnd e ∈ X)).card
  let outH := (H.filter (fun e => posEnd e ∈ X ∧ negEnd e ∉ X)).card
  let inH  := (H.filter (fun e => posEnd e ∉ X ∧ negEnd e ∈ X)).card
  have hposX : 2 * (X ∩ Rpos).card = intH + outH := by
    rw [← (hcount_S X).1]
    have hu : H.filter (fun e => posEnd e ∈ X) =
        H.filter (fun e => posEnd e ∈ X ∧ negEnd e ∈ X) ∪
        H.filter (fun e => posEnd e ∈ X ∧ negEnd e ∉ X) := by
      ext e; by_cases hn : negEnd e ∈ X <;> simp [hn]
    have hd : Disjoint
        (H.filter (fun e => posEnd e ∈ X ∧ negEnd e ∈ X))
        (H.filter (fun e => posEnd e ∈ X ∧ negEnd e ∉ X)) := by
      rw [Finset.disjoint_left]; intro e a b
      exact (Finset.mem_filter.mp b).2.2 (Finset.mem_filter.mp a).2.2
    rw [hu, Finset.card_union_of_disjoint hd]
  have hnegX : 2 * (X ∩ Rneg).card = intH + inH := by
    rw [← (hcount_S X).2]
    have hu : H.filter (fun e => negEnd e ∈ X) =
        H.filter (fun e => posEnd e ∈ X ∧ negEnd e ∈ X) ∪
        H.filter (fun e => posEnd e ∉ X ∧ negEnd e ∈ X) := by
      ext e; by_cases hp : posEnd e ∈ X <;> simp [hp]
    have hd : Disjoint
        (H.filter (fun e => posEnd e ∈ X ∧ negEnd e ∈ X))
        (H.filter (fun e => posEnd e ∉ X ∧ negEnd e ∈ X)) := by
      rw [Finset.disjoint_left]; intro e a b
      exact (Finset.mem_filter.mp b).2.1 (Finset.mem_filter.mp a).2.1
    rw [hu, Finset.card_union_of_disjoint hd]
  have hcutH_eq : (cutEdges G X ∩ H).card = outH + inH := by
    have hu : cutEdges G X ∩ H =
        H.filter (fun e => posEnd e ∈ X ∧ negEnd e ∉ X) ∪
        H.filter (fun e => posEnd e ∉ X ∧ negEnd e ∈ X) := by
      ext e
      simp only [Finset.mem_inter, mem_cutEdges_iff, CrossesCut, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ⟨hcr, heH⟩
        rcases (hpos_neg_H e heH).2.2 with ⟨hs, hd⟩ | ⟨hs, hd⟩
        · rw [hs, hd] at hcr
          rcases hcr with h1 | h2
          · exact Or.inl ⟨heH, h1⟩
          · exact Or.inr ⟨heH, h2⟩
        · rw [hs, hd] at hcr
          rcases hcr with ⟨hn, hp⟩ | ⟨hn, hp⟩
          · exact Or.inr ⟨heH, hp, hn⟩
          · exact Or.inl ⟨heH, hp, hn⟩
      · rintro (⟨heH, hp, hn⟩ | ⟨heH, hp, hn⟩)
        · refine ⟨?_, heH⟩
          rcases (hpos_neg_H e heH).2.2 with ⟨hs, hd⟩ | ⟨hs, hd⟩
          · rw [hs, hd]; exact Or.inl ⟨hp, hn⟩
          · rw [hs, hd]; exact Or.inr ⟨hn, hp⟩
        · refine ⟨?_, heH⟩
          rcases (hpos_neg_H e heH).2.2 with ⟨hs, hd⟩ | ⟨hs, hd⟩
          · rw [hs, hd]; exact Or.inr ⟨hp, hn⟩
          · rw [hs, hd]; exact Or.inl ⟨hn, hp⟩
    have hd : Disjoint
        (H.filter (fun e => posEnd e ∈ X ∧ negEnd e ∉ X))
        (H.filter (fun e => posEnd e ∉ X ∧ negEnd e ∈ X)) := by
      rw [Finset.disjoint_left]; intro e a b
      exact (Finset.mem_filter.mp b).2.1 (Finset.mem_filter.mp a).2.1
    rw [hu, Finset.card_union_of_disjoint hd]
  have hcut_part : (cutEdges G X).card =
      (cutEdges G X ∩ zeroEdges φ).card + (cutEdges G X ∩ E₁).card + (cutEdges G X ∩ H).card := by
    have hd01 : Disjoint (cutEdges G X ∩ zeroEdges φ) (cutEdges G X ∩ E₁) := by
      rw [Finset.disjoint_left]; intro e a b
      have ha := (Finset.mem_filter.mp (Finset.mem_inter.mp a).2).2
      have hb := (Finset.mem_filter.mp (Finset.mem_inter.mp b).2).2
      rw [ha] at hb; exact absurd hb (by decide)
    have hd01H : Disjoint ((cutEdges G X ∩ zeroEdges φ) ∪ (cutEdges G X ∩ E₁)) (cutEdges G X ∩ H) := by
      rw [Finset.disjoint_left]; intro e a b
      rcases Finset.mem_union.mp (Finset.mem_inter.mp b).2 with hb2 | hb3
      · have hb := (Finset.mem_filter.mp hb2).2
        rcases Finset.mem_union.mp a with ha | ha <;>
          (have h0 := (Finset.mem_filter.mp (Finset.mem_inter.mp ha).2).2; rw [hb] at h0;
           exact absurd h0 (by decide))
      · have hb := (Finset.mem_filter.mp hb3).2
        rcases Finset.mem_union.mp a with ha | ha <;>
          (have h0 := (Finset.mem_filter.mp (Finset.mem_inter.mp ha).2).2; rw [hb] at h0;
           exact absurd h0 (by decide))
    have hun : ((cutEdges G X ∩ zeroEdges φ) ∪ (cutEdges G X ∩ E₁)) ∪ (cutEdges G X ∩ H) =
        cutEdges G X := by
      ext e
      simp only [H, E₁, Finset.mem_union, Finset.mem_inter, zeroEdges, colorEdges,
        Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨by rintro ((⟨he, _⟩ | ⟨he, _⟩) | ⟨he, _⟩) <;> exact he, fun he => ?_⟩
      have h4 : ∀ c : ZMod 2 × ZMod 2,
          c = (0, 0) ∨ c = (1, 0) ∨ c = (0, 1) ∨ c = (1, 1) := by decide
      rcases h4 (φ e) with h0 | h1 | h2 | h3
      · exact Or.inl (Or.inl ⟨he, h0⟩)
      · exact Or.inl (Or.inr ⟨he, h1⟩)
      · exact Or.inr ⟨he, Or.inl h2⟩
      · exact Or.inr ⟨he, Or.inr h3⟩
    have hc0 := congrArg Finset.card hun
    rw [Finset.card_union_of_disjoint hd01H, Finset.card_union_of_disjoint hd01] at hc0
    exact hc0.symm
  have hX_split : X.card = (X ∩ B).card + (X \ B).card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter X B).symm,
      Finset.union_comm, Finset.sdiff_union_inter]
  have hXc_split : (Finset.univ \ X).card =
      (B.card - (X ∩ B).card) + ((Finset.univ \ B).card - (X \ B).card) := by
    have hp1 : (X ∩ B).card + ((Finset.univ \ X) ∩ B).card = B.card := by
      have hu : (X ∩ B) ∪ ((Finset.univ \ X) ∩ B) = B := by
        ext v; by_cases hv : v ∈ X <;> simp [hv]
      have hd : Disjoint (X ∩ B) ((Finset.univ \ X) ∩ B) := by
        rw [Finset.disjoint_left]; intro v a b
        exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp b).1).2 (Finset.mem_inter.mp a).1
      rw [← Finset.card_union_of_disjoint hd, hu]
    have hp2 : (X \ B).card + ((Finset.univ \ X) \ B).card = (Finset.univ \ B).card := by
      have hu : (X \ B) ∪ ((Finset.univ \ X) \ B) = Finset.univ \ B := by
        ext v; by_cases hv : v ∈ X <;> simp [hv]
      have hd : Disjoint (X \ B) ((Finset.univ \ X) \ B) := by
        rw [Finset.disjoint_left]; intro v a b
        exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp b).1).2 (Finset.mem_sdiff.mp a).1
      rw [← Finset.card_union_of_disjoint hd, hu]
    have hp3 : (Finset.univ \ X).card =
        ((Finset.univ \ X) ∩ B).card + ((Finset.univ \ X) \ B).card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter _ B).symm,
        Finset.union_comm, Finset.sdiff_union_inter]
    omega
  have hXB_le : (X ∩ B).card ≤ B.card := Finset.card_le_card Finset.inter_subset_right
  have hXNB_le : (X \ B).card ≤ (Finset.univ \ B).card :=
    Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.subset_univ X) (Finset.Subset.refl B))
  have hd_ge6 : 6 ≤ (cutEdges G X).card := by
    have ht4 : 4 ≤ X.card ∧ 4 ≤ (Finset.univ \ X).card := by
      by_contra hlt4
      have hm1 : 1 ≤ X.card ∧ 1 ≤ (Finset.univ \ X).card := ⟨by omega, by omega⟩
      have hd3 := t_add_two_le_cutEdges_of_cyclicallySixConnected hcubic hcyc6 X le_rfl (by decide) hm1.1 hm1.2
      by_cases hm2 : 2 ≤ X.card ∧ 2 ≤ (Finset.univ \ X).card
      · have hd4 := t_add_two_le_cutEdges_of_cyclicallySixConnected hcubic hcyc6 X (by decide) (by decide) hm2.1 hm2.2
        by_cases hm3 : 3 ≤ X.card ∧ 3 ≤ (Finset.univ \ X).card
        · have hd5 := t_add_two_le_cutEdges_of_cyclicallySixConnected hcubic hcyc6 X (by decide) (by decide) hm3.1 hm3.2
          omega
        · omega
      · omega
    exact t_add_two_le_cutEdges_of_cyclicallySixConnected hcubic hcyc6 X (by decide) le_rfl ht4.1 ht4.2
  have hep_cross : ∀ {e : E} {u : V}, ({G.src e, G.dst e} : Finset V) = {h, u} →
      (e ∈ cutEdges G X ↔ ((h ∈ X ∧ u ∉ X) ∨ (h ∉ X ∧ u ∈ X))) := by
    intro e u hep
    rw [mem_cutEdges_iff, CrossesCut]
    have hs : G.src e = h ∨ G.src e = u := by
      have : G.src e ∈ ({h, u} : Finset V) := hep ▸ by simp
      simpa using this
    have hd : G.dst e = h ∨ G.dst e = u := by
      have : G.dst e ∈ ({h, u} : Finset V) := hep ▸ by simp
      simpa using this
    rcases hs with hs0 | hs0 <;> rcases hd with hd0 | hd0
    · exact False.elim (hcubic.1 e (hs0.trans hd0.symm))
    · rw [hs0, hd0]
    · rw [hs0, hd0]; tauto
    · exact False.elim (hcubic.1 e (hs0.trans hd0.symm))
  have hz_card : (cutEdges G X ∩ zeroEdges φ).card =
      b2nHub (xor (decide (h ∈ X)) (decide (w₁ ∈ X))) +
      b2nHub (xor (decide (h ∈ X)) (decide (w₂ ∈ X))) +
      b2nHub (xor (decide (h ∈ X)) (decide (w₃ ∈ X))) := by
    rw [hc.zero_eq, hc.inc_h]
    have hsub : cutEdges G X ∩ ({e₁, e₂, e₃} : Finset E) =
        ({e₁, e₂, e₃} : Finset E).filter (fun e => e ∈ cutEdges G X) := by
      ext e; simp [and_comm]
    have hm1 : e₁ ∉ ({e₂, e₃} : Finset E) := by simp [hc.ne12_e, hc.ne13_e]
    have hm2 : e₂ ∉ ({e₃} : Finset E) := by simp [hc.ne23_e]
    rw [hsub, Finset.card_filter,
      show ({e₁, e₂, e₃} : Finset E) = insert e₁ (insert e₂ ({e₃} : Finset E)) from rfl,
      Finset.sum_insert hm1, Finset.sum_insert hm2, Finset.sum_singleton]
    have hc1 := hep_cross hc.ep1
    have hc2 := hep_cross hc.ep2
    have hc3 := hep_cross hc.ep3
    have i1 : (if e₁ ∈ cutEdges G X then 1 else 0) =
        b2nHub (xor (decide (h ∈ X)) (decide (w₁ ∈ X))) := by
      by_cases hx : h ∈ X <;> by_cases hw : w₁ ∈ X <;> simp [b2nHub, hc1, hx, hw]
    have i2 : (if e₂ ∈ cutEdges G X then 1 else 0) =
        b2nHub (xor (decide (h ∈ X)) (decide (w₂ ∈ X))) := by
      by_cases hx : h ∈ X <;> by_cases hw : w₂ ∈ X <;> simp [b2nHub, hc2, hx, hw]
    have i3 : (if e₃ ∈ cutEdges G X then 1 else 0) =
        b2nHub (xor (decide (h ∈ X)) (decide (w₃ ∈ X))) := by
      by_cases hx : h ∈ X <;> by_cases hw : w₃ ∈ X <;> simp [b2nHub, hc3, hx, hw]
    omega
  have hW_four : ∀ S : Finset V, S ⊆ W₀ →
      S.card = b2nHub (decide (h ∈ S)) + b2nHub (decide (w₁ ∈ S)) +
               b2nHub (decide (w₂ ∈ S)) + b2nHub (decide (w₃ ∈ S)) := by
    intro S hSW
    have heq : S = W₀.filter (fun u => u ∈ S) := by
      ext u; simp only [Finset.mem_filter]; exact ⟨fun hu => ⟨hSW hu, hu⟩, fun hu => hu.2⟩
    have hm1 : h ∉ ({w₁, w₂, w₃} : Finset V) := by simp [hh1, hh2, hh3]
    have hm2 : w₁ ∉ ({w₂, w₃} : Finset V) := by simp [hc.ne12_u, hc.ne13_u]
    have hm3 : w₂ ∉ ({w₃} : Finset V) := by simp [hc.ne23_u]
    conv_lhs => rw [heq]
    rw [Finset.card_filter,
      show W₀ = insert h (insert w₁ (insert w₂ ({w₃} : Finset V))) from rfl,
      Finset.sum_insert hm1, Finset.sum_insert hm2, Finset.sum_insert hm3, Finset.sum_singleton]
    simp [b2nHub, add_assoc]
  have hWp_sum := (hW_four Wpos hWpos_sub).symm.trans hWpos_card
  have hXWp_sum : (X ∩ Wpos).card =
      b2nHub (decide (h ∈ X) && decide (h ∈ Wpos)) +
      b2nHub (decide (w₁ ∈ X) && decide (w₁ ∈ Wpos)) +
      b2nHub (decide (w₂ ∈ X) && decide (w₂ ∈ Wpos)) +
      b2nHub (decide (w₃ ∈ X) && decide (w₃ ∈ Wpos)) := by
    rw [hW_four (X ∩ Wpos) (Finset.inter_subset_right.trans hWpos_sub)]
    simp [Finset.mem_inter, Bool.decide_and]
  have hXWn_sum : (X ∩ (W₀ \ Wpos)).card =
      b2nHub (decide (h ∈ X) && !decide (h ∈ Wpos)) +
      b2nHub (decide (w₁ ∈ X) && !decide (w₁ ∈ Wpos)) +
      b2nHub (decide (w₂ ∈ X) && !decide (w₂ ∈ Wpos)) +
      b2nHub (decide (w₃ ∈ X) && !decide (w₃ ∈ Wpos)) := by
    rw [hW_four (X ∩ (W₀ \ Wpos)) (Finset.inter_subset_right.trans Finset.sdiff_subset)]
    have m0 : h ∈ W₀ := by simp [W₀]
    have m1 : w₁ ∈ W₀ := by simp [W₀]
    have m2 : w₂ ∈ W₀ := by simp [W₀]
    have m3 : w₃ ∈ W₀ := by simp [W₀]
    simp [Finset.mem_inter, Finset.mem_sdiff, m0, m1, m2, m3, Bool.decide_and]
  have hwb := w0_bool_bounds
    (decide (h ∈ Wpos)) (decide (w₁ ∈ Wpos)) (decide (w₂ ∈ Wpos)) (decide (w₃ ∈ Wpos))
    (decide (h ∈ X)) (decide (w₁ ∈ X)) (decide (w₂ ∈ X)) (decide (w₃ ∈ X)) hWp_sum
  dsimp only at hwb
  rw [← hXWp_sum, ← hXWn_sum, ← hz_card] at hwb
  rcases even_card_add_cutEdges_of_isLooplessCubic hcubic X with ⟨r, hr⟩
  have ⟨hUB1, hUB2⟩ := hUB_eq X
  have hc1_eq : (cutEdges G X ∩ E₁).card = 0 := by omega
  have hcH_eq : (cutEdges G X ∩ H).card = 4 := by omega
  have hinH_eq : inH = 0 := by omega
  have hWp_eq : (X ∩ Wpos).card = (X ∩ (W₀ \ Wpos)).card + 2 := by omega
  rcases hwb.2.2 hWp_eq with ⟨e0, e1, e2, e3⟩
  refine ⟨X, hc1_eq, hcH_eq, ?_, ?_⟩
  · intro e heH hnegX_e
    by_contra hposX_e
    have hm : e ∈ H.filter (fun e => posEnd e ∉ X ∧ negEnd e ∈ X) :=
      Finset.mem_filter.mpr ⟨heH, hposX_e, hnegX_e⟩
    have := Finset.card_pos.mpr ⟨e, hm⟩
    change 0 < inH at this
    omega
  · intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · simpa [decide_eq_decide] using e0
    · simpa [decide_eq_decide] using e1
    · simpa [decide_eq_decide] using e2
    · simpa [decide_eq_decide] using e3

end TruthMines.Results.TutteFiveFlowConjecture
