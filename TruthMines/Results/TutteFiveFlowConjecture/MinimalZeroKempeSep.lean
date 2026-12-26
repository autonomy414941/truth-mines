module

public import TruthMines.Results.TutteFiveFlowConjecture.CubicHubClawSetup

/-!
# Kempe separation for adjacent zero edges

If two zero edges share one endpoint and the opposite ends are connected
by a trail in two nonzero colors, adding the third color around the
resulting closed trail erases both zeros. This rules out such a join in
a circulation with a minimum number of zeros.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.TutteFiveFlowConjecture

open scoped BigOperators
open TruthMines.Results.TutteFiveFlowUnitVectors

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

end TruthMines.Results.TutteFiveFlowConjecture
