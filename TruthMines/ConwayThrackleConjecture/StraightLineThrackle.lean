import TruthMines.ConwayThrackleConjecture.Defs

/-!
# Straight-Line Thrackles

This module proves Conway's thrackle conjecture unconditionally for all straight-line
(geometric) thrackles in `ℝ × ℝ`:
1. `straight_line_thrackle_no_four_cycle`: no straight-line thrackle contains a 4-cycle.
2. `not_straight_line_thrackle_cycle_four`: `C_4` admits no straight-line thrackle drawing.
3. `straight_line_thrackle_edge_bound`: every finite straight-line thrackle satisfies
   `G.edgeFinset.card ≤ Fintype.card V` (the Hopf–Pannwitz / Perles bound, proved
   without even assuming general position).
-/

namespace TruthMines.ConwayThrackleConjecture

open SimpleGraph

section FourCycleObstruction

/-- A straight-line thrackle cannot contain a cycle of length four. -/
theorem straight_line_thrackle_no_four_cycle {V : Type*} (G : SimpleGraph V)
    (pos : V → ℝ × ℝ) (h : IsStraightLineThrackle G pos) : ¬ HasFourCycle G := by
  rintro ⟨a, b, c, d, hab, hbc, hcd, hda, hac, hbd, eab, ebc, ecd, eda⟩
  have hcross_ac := h.disjoint_edges_cross eab ecd hac hda.symm hbc hbd
  have hcross_bd := h.disjoint_edges_cross ebc eda hbd hab.symm hcd hac.symm
  set oabc := orient (pos a) (pos b) (pos c)
  set oabd := orient (pos a) (pos b) (pos d)
  set ocda := orient (pos c) (pos d) (pos a)
  set ocdb := orient (pos c) (pos d) (pos b)
  set obcd := orient (pos b) (pos c) (pos d)
  set obca := orient (pos b) (pos c) (pos a)
  set odab := orient (pos d) (pos a) (pos b)
  set odac := orient (pos d) (pos a) (pos c)
  have hpl := orient_plucker (pos a) (pos b) (pos c) (pos d)
  have h1 : oabc * oabd < 0 := hcross_ac.1
  have h2 : ocda * ocdb < 0 := hcross_ac.2
  have h3 : obcd * obca < 0 := hcross_bd.1
  have h4 : odab * odac < 0 := hcross_bd.2
  have eq_obca : obca = oabc := by simp only [obca, oabc, orient]; ring
  have eq_ocda : orient (pos a) (pos c) (pos d) = ocda := by simp only [ocda, orient]; ring
  have eq_ocdb : obcd = ocdb := by simp only [obcd, ocdb, orient]; ring
  have eq_odab : odab = oabd := by simp only [odab, oabd, orient]; ring
  have eq_odac : odac = ocda := by simp only [odac, ocda, orient]; ring
  rw [eq_obca] at h3
  rw [eq_odab, eq_odac] at h4
  have hpl' : oabc - oabd + ocda - ocdb = 0 := by
    have : oabc - oabd + orient (pos a) (pos c) (pos d) - obcd = 0 := hpl
    linarith [eq_ocda, eq_ocdb]
  rcases lt_or_gt_of_ne (mul_neg_iff.mp h1 |>.elim (fun p => p.1.ne') (fun p => p.1.ne)) with hoabc | hoabc
  · -- oabc < 0
    have hoabd : 0 < oabd := by nlinarith
    have hocda : ocda < 0 := by nlinarith
    have hocdb : 0 < ocdb := by nlinarith
    linarith
  · -- 0 < oabc
    have hoabd : oabd < 0 := by nlinarith
    have hocda : 0 < ocda := by nlinarith
    have hocdb : ocdb < 0 := by nlinarith
    linarith

/-- Explicit 4-cycle graph on `Fin 4`. -/
def cycleFourGraph : SimpleGraph (Fin 4) where
  Adj i j := (i.val + 1) % 4 = j.val ∨ (j.val + 1) % 4 = i.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun i h => by fin_cases i <;> simp at h⟩

/-- The 4-cycle graph on `Fin 4` admits no straight-line thrackle drawing. -/
theorem not_straight_line_thrackle_cycle_four (pos : Fin 4 → ℝ × ℝ) :
    ¬ IsStraightLineThrackle cycleFourGraph pos := by
  intro h
  apply straight_line_thrackle_no_four_cycle cycleFourGraph pos h
  refine ⟨0, 1, 2, 3, by decide, by decide, by decide, by decide, by decide, by decide, ?_, ?_, ?_, ?_⟩
  all_goals simp [cycleFourGraph]

end FourCycleObstruction

section HopfPannwitzPerles

/-- Core Perles/Hopf–Pannwitz lemma: an edge `{u, v}` cannot simultaneously have a
neighbor `w₁` of `u` strictly to the left of `uv` and a neighbor `w₂` of `v` strictly
to the left of `vu`. -/
lemma not_both_left_neighbors {V : Type*} (G : SimpleGraph V) (pos : V → ℝ × ℝ)
    (h : IsStraightLineThrackle G pos) {u v w₁ w₂ : V}
    (huv : G.Adj u v) (huw : G.Adj u w₁) (hvw : G.Adj v w₂)
    (hl₁ : 0 < orient (pos u) (pos v) (pos w₁))
    (hl₂ : 0 < orient (pos v) (pos u) (pos w₂)) : False := by
  have hne_uv : u ≠ v := G.ne_of_adj huv
  have hne_w₁v : w₁ ≠ v := by
    rintro rfl
    simp only [orient] at hl₁
    linarith
  have hne_w₂u : w₂ ≠ u := by
    rintro rfl
    simp only [orient] at hl₂
    linarith
  have hne_w₁w₂ : w₁ ≠ w₂ := by
    rintro rfl
    have : orient (pos v) (pos u) (pos w₁) = -orient (pos u) (pos v) (pos w₁) :=
      orient_swap_left (pos u) (pos v) (pos w₁)
    linarith
  have hcross := h.disjoint_edges_cross huw hvw hne_uv hne_w₂u.symm hne_w₁v hne_w₁w₂
  have h1 : orient (pos u) (pos w₁) (pos v) * orient (pos u) (pos w₁) (pos w₂) < 0 := hcross.1
  have h2 : orient (pos v) (pos w₂) (pos u) * orient (pos v) (pos w₂) (pos w₁) < 0 := hcross.2
  have hw₁v : orient (pos u) (pos w₁) (pos v) < 0 := by
    rw [orient_swap_right]
    linarith
  have hw₁w₂ : 0 < orient (pos u) (pos w₁) (pos w₂) := by nlinarith
  have hw₂u : orient (pos v) (pos w₂) (pos u) < 0 := by
    have : orient (pos v) (pos w₂) (pos u) = -orient (pos v) (pos u) (pos w₂) :=
      orient_swap_right (pos v) (pos u) (pos w₂)
    linarith
  have hw₂w₁ : 0 < orient (pos v) (pos w₂) (pos w₁) := by nlinarith
  have hpl := orient_plucker (pos u) (pos v) (pos w₁) (pos w₂)
  have eq₁ : orient (pos u) (pos v) (pos w₂) = -orient (pos v) (pos u) (pos w₂) :=
    orient_swap_left (pos v) (pos u) (pos w₂)
  have eq₂ : orient (pos v) (pos w₁) (pos w₂) = -orient (pos v) (pos w₂) (pos w₁) :=
    orient_swap_right (pos v) (pos w₂) (pos w₁)
  linarith

/-- If a vertex `u` has two distinct neighbors `v₁, v₂` collinear with `u`, then every
edge of `G` is incident to `u`. -/
lemma collinear_neighbors_implies_all_incident {V : Type*} (G : SimpleGraph V) (pos : V → ℝ × ℝ)
    (h : IsStraightLineThrackle G pos) {u v₁ v₂ : V}
    (hv₁ : G.Adj u v₁) (hv₂ : G.Adj u v₂) (hne : v₁ ≠ v₂)
    (hcol : orient (pos u) (pos v₁) (pos v₂) = 0) :
    ∀ ⦃a b : V⦄, G.Adj a b → a = u ∨ b = u := by
  have hnsr := h.incident_edges_not_same_ray hv₁ hv₂ hne
  simp only [SameRayFrom, hcol, true_and, not_lt] at hnsr
  set dx₁ := (pos v₁).1 - (pos u).1
  set dy₁ := (pos v₁).2 - (pos u).2
  set dx₂ := (pos v₂).1 - (pos u).1
  set dy₂ := (pos v₂).2 - (pos u).2
  have hdot_neg : dx₁ * dx₂ + dy₁ * dy₂ < 0 := by
    by_contra hge
    have hdot0 : dx₁ * dx₂ + dy₁ * dy₂ = 0 := le_antisymm hnsr (not_lt.mp hge)
    have hsq : (dx₁ ^ 2 + dy₁ ^ 2) * (dx₂ ^ 2 + dy₂ ^ 2) =
        (dx₁ * dx₂ + dy₁ * dy₂) ^ 2 + (dx₁ * dy₂ - dy₁ * dx₂) ^ 2 := by ring
    have hdet0 : dx₁ * dy₂ - dy₁ * dx₂ = 0 := by
      simpa [orient, dx₁, dy₁, dx₂, dy₂] using hcol
    rw [hdot0, hdet0] at hsq
    have hzero : (dx₁ ^ 2 + dy₁ ^ 2) * (dx₂ ^ 2 + dy₂ ^ 2) = 0 := by linarith
    rcases mul_eq_zero.mp hzero with hz₁ | hz₂
    · have : (pos v₁).1 = (pos u).1 ∧ (pos v₁).2 = (pos u).2 := by
        constructor <;> nlinarith
      exact G.ne_of_adj hv₁ (h.pos_inj (Prod.ext this.1 this.2)).symm
    · have : (pos v₂).1 = (pos u).1 ∧ (pos v₂).2 = (pos u).2 := by
        constructor <;> nlinarith
      exact G.ne_of_adj hv₂ (h.pos_inj (Prod.ext this.1 this.2)).symm
  set c := -(dx₁ * dx₂ + dy₁ * dy₂)
  set s := dx₁ ^ 2 + dy₁ ^ 2
  have hc : 0 < c := by linarith
  have hs : 0 < s := by
    have : dx₁ ≠ 0 ∨ dy₁ ≠ 0 := by
      by_contra h0
      push Not at h0
      have hpu : pos v₁ = pos u := Prod.ext (by linarith) (by linarith)
      exact G.ne_of_adj hv₁ (h.pos_inj hpu).symm
    rcases this with hx | hy
    · have : 0 < dx₁ ^ 2 := sq_pos_of_ne_zero hx
      linarith [sq_nonneg dy₁]
    · have : 0 < dy₁ ^ 2 := sq_pos_of_ne_zero hy
      linarith [sq_nonneg dx₁]
  have hlin : ∀ p q : ℝ × ℝ,
      c * orient p q (pos v₁) + s * orient p q (pos v₂) = (c + s) * orient p q (pos u) := by
    intro p q
    have hdet0 : dx₁ * dy₂ - dy₁ * dx₂ = 0 := by
      simpa [orient, dx₁, dy₁, dx₂, dy₂] using hcol
    have hx : c * dx₁ + s * dx₂ = 0 := by
      dsimp [c, s]
      linear_combination -dy₁ * hdet0
    have hy : c * dy₁ + s * dy₂ = 0 := by
      dsimp [c, s]
      linear_combination dx₁ * hdet0
    have hdiff : c * ((pos v₁).1 - (pos u).1) + s * ((pos v₂).1 - (pos u).1) = 0 ∧
        c * ((pos v₁).2 - (pos u).2) + s * ((pos v₂).2 - (pos u).2) = 0 := ⟨hx, hy⟩
    simp only [orient]
    linear_combination (q.1 - p.1) * hdiff.2 - (q.2 - p.2) * hdiff.1
  intro a b hab
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hau, hbu⟩
  have hdet0 : dx₁ * dy₂ - dy₁ * dx₂ = 0 := by
    simpa [orient, dx₁, dy₁, dx₂, dy₂] using hcol
  have hnot_adj_v₁ : ∀ x : V, G.Adj v₁ x → x ≠ u → False := by
    intro x hv₁x hxu
    have hxv₂ : x ≠ v₂ := by
      intro hxv₂
      have hv₁v₂ : G.Adj v₁ v₂ := hxv₂ ▸ hv₁x
      apply h.incident_edges_not_same_ray hv₁.symm hv₁v₂ (G.ne_of_adj hv₂)
      refine ⟨?_, ?_⟩
      · have : orient (pos v₁) (pos u) (pos v₂) = -orient (pos u) (pos v₁) (pos v₂) :=
          orient_swap_left (pos u) (pos v₁) (pos v₂)
        linarith
      · have hpos : 0 < (-dx₁) * (dx₂ - dx₁) + (-dy₁) * (dy₂ - dy₁) := by linarith
        simpa [dx₁, dy₁, dx₂, dy₂] using hpos
    have hcross := h.disjoint_edges_cross hv₁x hv₂ (G.ne_of_adj hv₁).symm hne hxu hxv₂
    have hneg : orient (pos v₁) (pos x) (pos u) * orient (pos v₁) (pos x) (pos v₂) < 0 :=
      hcross.1
    have hcomb := hlin (pos v₁) (pos x)
    have hv₁self : orient (pos v₁) (pos x) (pos v₁) = 0 := by simp [orient]
    rw [hv₁self, mul_zero, zero_add] at hcomb
    have hmul : s * (orient (pos v₁) (pos x) (pos u) * orient (pos v₁) (pos x) (pos v₂)) =
        (c + s) * (orient (pos v₁) (pos x) (pos u) * orient (pos v₁) (pos x) (pos u)) := by
      linear_combination orient (pos v₁) (pos x) (pos u) * hcomb
    nlinarith [mul_self_nonneg (orient (pos v₁) (pos x) (pos u))]
  have hnot_adj_v₂ : ∀ x : V, G.Adj v₂ x → x ≠ u → False := by
    intro x hv₂x hxu
    have hxv₁ : x ≠ v₁ := by
      intro hxv₁
      have hv₂v₁ : G.Adj v₂ v₁ := hxv₁ ▸ hv₂x
      apply h.incident_edges_not_same_ray hv₂.symm hv₂v₁ (G.ne_of_adj hv₁)
      refine ⟨?_, ?_⟩
      · have : orient (pos v₂) (pos u) (pos v₁) = -orient (pos u) (pos v₂) (pos v₁) :=
          orient_swap_left (pos u) (pos v₂) (pos v₁)
        have : orient (pos u) (pos v₂) (pos v₁) = -orient (pos u) (pos v₁) (pos v₂) :=
          orient_swap_right (pos u) (pos v₁) (pos v₂)
        linarith
      · have hpos : 0 < (-dx₂) * (dx₁ - dx₂) + (-dy₂) * (dy₁ - dy₂) := by
          have : 0 < dx₂ ^ 2 + dy₂ ^ 2 := by
            have : dx₂ ≠ 0 ∨ dy₂ ≠ 0 := by
              by_contra h0
              push Not at h0
              have hpu : pos v₂ = pos u := Prod.ext (by linarith) (by linarith)
              exact G.ne_of_adj hv₂ (h.pos_inj hpu).symm
            rcases this with hx | hy
            · have : 0 < dx₂ ^ 2 := sq_pos_of_ne_zero hx; linarith [sq_nonneg dy₂]
            · have : 0 < dy₂ ^ 2 := sq_pos_of_ne_zero hy; linarith [sq_nonneg dx₂]
          linarith
        simpa [dx₁, dy₁, dx₂, dy₂] using hpos
    have hcross := h.disjoint_edges_cross hv₂x hv₁ (G.ne_of_adj hv₂).symm hne.symm hxu hxv₁
    have hneg : orient (pos v₂) (pos x) (pos u) * orient (pos v₂) (pos x) (pos v₁) < 0 :=
      hcross.1
    have hcomb := hlin (pos v₂) (pos x)
    have hv₂self : orient (pos v₂) (pos x) (pos v₂) = 0 := by simp [orient]
    rw [hv₂self, mul_zero, add_zero] at hcomb
    have hmul : c * (orient (pos v₂) (pos x) (pos u) * orient (pos v₂) (pos x) (pos v₁)) =
        (c + s) * (orient (pos v₂) (pos x) (pos u) * orient (pos v₂) (pos x) (pos u)) := by
      linear_combination orient (pos v₂) (pos x) (pos u) * hcomb
    nlinarith [mul_self_nonneg (orient (pos v₂) (pos x) (pos u))]
  by_cases hav₁ : a = v₁
  · exact hnot_adj_v₁ b (hav₁ ▸ hab) hbu
  · by_cases hbv₁ : b = v₁
    · exact hnot_adj_v₁ a (hbv₁ ▸ hab.symm) hau
    · by_cases hav₂ : a = v₂
      · exact hnot_adj_v₂ b (hav₂ ▸ hab) hbu
      · by_cases hbv₂ : b = v₂
        · exact hnot_adj_v₂ a (hbv₂ ▸ hab.symm) hau
        · have hc₁ := (h.disjoint_edges_cross hab hv₁ hau hav₁ hbu hbv₁).1
          have hc₂ := (h.disjoint_edges_cross hab hv₂ hau hav₂ hbu hbv₂).1
          have hcomb := hlin (pos a) (pos b)
          have hmul : c * (orient (pos a) (pos b) (pos u) * orient (pos a) (pos b) (pos v₁)) +
              s * (orient (pos a) (pos b) (pos u) * orient (pos a) (pos b) (pos v₂)) =
              (c + s) * (orient (pos a) (pos b) (pos u) * orient (pos a) (pos b) (pos u)) := by
            linear_combination orient (pos a) (pos b) (pos u) * hcomb
          nlinarith [mul_self_nonneg (orient (pos a) (pos b) (pos u))]

/-- **Conway's Thrackle Conjecture for Straight-Line Thrackles** (Hopf–Pannwitz / Perles):
every finite straight-line thrackle has at most as many edges as vertices. -/
theorem straight_line_thrackle_edge_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (pos : V → ℝ × ℝ)
    (h : IsStraightLineThrackle G pos) :
    G.edgeFinset.card ≤ Fintype.card V := by
  classical
  by_cases hcol_ex : ∃ u v₁ v₂ : V,
      G.Adj u v₁ ∧ G.Adj u v₂ ∧ v₁ ≠ v₂ ∧ orient (pos u) (pos v₁) (pos v₂) = 0
  · rcases hcol_ex with ⟨u, v₁, v₂, hv₁, hv₂, hne, hcol⟩
    have hall := collinear_neighbors_implies_all_incident G pos h hv₁ hv₂ hne hcol
    have hsub : G.edgeFinset ⊆ Finset.image (fun w => s(u, w)) (Finset.univ.erase u) := by
      intro e he
      induction e using Sym2.ind with
      | _ a b =>
        have hab : G.Adj a b := (G.mem_edgeFinset).mp he
        rcases hall hab with rfl | rfl
        · exact Finset.mem_image.mpr ⟨b, Finset.mem_erase.mpr ⟨(G.ne_of_adj hab).symm, Finset.mem_univ _⟩, rfl⟩
        · exact Finset.mem_image.mpr ⟨a, Finset.mem_erase.mpr ⟨G.ne_of_adj hab, Finset.mem_univ _⟩,
            Sym2.eq_swap⟩
    calc
      G.edgeFinset.card ≤ (Finset.image (fun w => s(u, w)) (Finset.univ.erase u)).card :=
        Finset.card_le_card hsub
      _ ≤ (Finset.univ.erase u).card := Finset.card_image_le
      _ ≤ Finset.univ.card := Finset.card_le_univ _
      _ = Fintype.card V := Finset.card_univ
  · push Not at hcol_ex
    by_cases hV : Nonempty V
    · let _instV : Nonempty V := hV
      let IsLeftmost (u v : V) : Prop :=
        G.Adj u v ∧ ∀ w : V, G.Adj u w → orient (pos u) (pos v) (pos w) ≤ 0
      have hcov : ∀ e ∈ G.edgeFinset, ∃ u v : V, s(u, v) = e ∧ IsLeftmost u v := by
        intro e he
        induction e using Sym2.ind with
        | _ u v =>
          have huv : G.Adj u v := (G.mem_edgeFinset).mp he
          by_cases hlu : ∀ w : V, G.Adj u w → orient (pos u) (pos v) (pos w) ≤ 0
          · exact ⟨u, v, rfl, huv, hlu⟩
          · push Not at hlu
            rcases hlu with ⟨w₁, huw₁, hl₁⟩
            refine ⟨v, u, Sym2.eq_swap, huv.symm, fun w₂ hvw₂ => ?_⟩
            by_contra hlt
            exact not_both_left_neighbors G pos h huv huw₁ hvw₂ hl₁ (not_le.mp hlt)
      have huniq : ∀ u v₁ v₂ : V, IsLeftmost u v₁ → IsLeftmost u v₂ → v₁ = v₂ := by
        intro u v₁ v₂ ⟨hv₁, h₁⟩ ⟨hv₂, h₂⟩
        by_contra hne
        have ha := h₁ v₂ hv₂
        have hb := h₂ v₁ hv₁
        have hsw : orient (pos u) (pos v₂) (pos v₁) = -orient (pos u) (pos v₁) (pos v₂) :=
          orient_swap_right (pos u) (pos v₁) (pos v₂)
        have hz : orient (pos u) (pos v₁) (pos v₂) = 0 := by linarith
        exact hcol_ex u v₁ v₂ hv₁ hv₂ hne hz
      let f : ∀ e ∈ G.edgeFinset, V := fun e he => Classical.choose (hcov e he)
      have hf_spec : ∀ (e : Sym2 V) (he : e ∈ G.edgeFinset),
          ∃ v : V, s(f e he, v) = e ∧ IsLeftmost (f e he) v :=
        fun e he => Classical.choose_spec (hcov e he)
      have hinj : ∀ (e₁ : Sym2 V) (he₁ : e₁ ∈ G.edgeFinset)
          (e₂ : Sym2 V) (he₂ : e₂ ∈ G.edgeFinset),
          f e₁ he₁ = f e₂ he₂ → e₁ = e₂ := by
        intro e₁ he₁ e₂ he₂ heq
        rcases hf_spec e₁ he₁ with ⟨v₁, hv₁_eq, hm₁⟩
        rcases hf_spec e₂ he₂ with ⟨v₂, hv₂_eq, hm₂⟩
        rw [heq] at hm₁
        have hv₁_eq' : s(f e₂ he₂, v₁) = e₁ := by rwa [← heq]
        have hv_eq : v₁ = v₂ := huniq (f e₂ he₂) v₁ v₂ hm₁ hm₂
        calc
          e₁ = s(f e₂ he₂, v₁) := hv₁_eq'.symm
          _ = s(f e₂ he₂, v₂) := by rw [hv_eq]
          _ = e₂ := hv₂_eq
      exact Finset.card_le_card_of_injOn
        (fun e => if he : e ∈ G.edgeFinset then f e he else Classical.arbitrary V)
        (fun _ _ => Finset.mem_univ _)
        (fun e₁ he₁ e₂ he₂ heq => by
          dsimp only at heq
          split_ifs at heq with h₁ h₂
          · exact hinj e₁ h₁ e₂ h₂ heq
          · exact absurd he₂ h₂
          · exact absurd he₁ h₁
          · exact absurd he₁ h₁)
    · have _instEmpty : IsEmpty V := not_nonempty_iff.mp hV
      have hcard : G.edgeFinset.card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro e he
        induction e using Sym2.ind with
        | _ u _ => exact IsEmpty.false u
      omega

end HopfPannwitzPerles

end TruthMines.ConwayThrackleConjecture
