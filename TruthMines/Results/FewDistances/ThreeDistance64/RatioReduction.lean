module

public import TruthMines.Results.FewDistances.ThreeDistance64.PaletteCells
public import TruthMines.Results.FewDistances.ThreeDistance64.ClassPartition

/-! # Packing resolves every ratio outside the strict ultrametric case -/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64

local notation "P" => (Fin 3 → ℝ)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Distance in the ambient real norm, expressed in three linear coordinates. -/
def pulledDist (e : P ≃L[ℝ] E) (x y : P) : ℝ := ‖e (x - y)‖

omit [FiniteDimensional ℝ E] in
theorem pulledDist_triangle (e : P ≃L[ℝ] E) (x y z : P) :
    pulledDist e x z ≤ pulledDist e x y + pulledDist e y z := by
  simpa only [pulledDist, map_sub] using norm_triangle_on_points (e x) (e y) (e z)

omit [FiniteDimensional ℝ E] in
private theorem threshold_equivalence (e : P ≃L[ℝ] E) (S : Finset P) {r : ℝ} (hr : 0 ≤ r)
    (htrans : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, pulledDist e x y ≤ r → pulledDist e y z ≤ r →
      pulledDist e x z ≤ r) :
    EquivalenceOnFinset S (fun x y => pulledDist e x y ≤ r) where
  refl_mem := fun x _ => by simpa [pulledDist] using hr
  symm_mem := by
    intro x _ y _ h
    rw [pulledDist, map_sub, norm_sub_rev (e y) (e x), ← map_sub]
    exact h
  trans_mem := htrans

omit [FiniteDimensional ℝ E] in
private theorem threshold_one_equivalence (e : P ≃L[ℝ] E) (S : Finset P)
    {b c : ℝ} (hb : 2 < b) (hc : b < c)
    (hp : ∀ x ∈ S, ∀ y ∈ S, InPalette b c (pulledDist e x y)) :
    EquivalenceOnFinset S (fun x y => pulledDist e x y ≤ 1) := by
  apply threshold_equivalence e S (by norm_num)
  intro x hx y _ z hz hxy hyz
  have h := pulledDist_triangle e x y z
  rcases hp x hx z hz with h' | h' | h' | h' <;> linarith

private theorem packing_of_rel_cells (e : P ≃L[ℝ] E) (S : Finset P) {R : P → P → Prop}
    (hR : EquivalenceOnFinset S R) {m eta L D : ℝ}
    (hm : 1 ≤ m) (heta : 0 ≤ eta) (hL : 0 ≤ L) (hD : 0 ≤ D)
    (hfine : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ pulledDist e x y)
    (hwhole : ∀ x ∈ S, ∀ y ∈ S, pulledDist e x y ≤ L)
    (hin : ∀ x ∈ S, ∀ y ∈ S, R x y → pulledDist e x y ≤ D)
    (hmin : ∀ x ∈ S, ∀ u ∈ S, ¬ R x u → m ≤ pulledDist e x u)
    (hosc : ∀ x ∈ S, ∀ y ∈ S, ∀ u ∈ S, ∀ v ∈ S,
      R x y → R u v → ¬ R x u → pulledDist e y v ≤ pulledDist e x u + eta) :
    let s := (1 + eta) / (m + eta)
    (S.card : ℝ) ≤ (s * L + (1 - s) * D + 1) ^ 3 := by
  classical
  have hs (H : Finset P) (hH : H ∈ carrierCells S R) {x : P} (hx : x ∈ H) : x ∈ S :=
    carrierCell_subset hH hx
  have h := packing_of_metric_cells e (carrierCells S R) id hm heta hL hD
    (fun i hi x hx y hy hxy => hfine x (hs i hi hx) y (hs i hi hy) hxy)
    (fun i hi j hj x hx y hy => hwhole x (hs i hi hx) y (hs j hj hy))
    (fun i hi x hx y hy => hin x (hs i hi hx) y (hs i hi hy) (carrierCell_same_rel hR hi hx hy))
    (fun i hi j hj hij x hx u hu =>
      hmin x (hs i hi hx) u (hs j hj hu) (carrierCell_different_not_rel hR hi hj hij hx hu))
    (fun i hi j hj hij x hx y hy u hu v hv =>
      hosc x (hs i hi hx) y (hs i hi hy) u (hs j hj hu) v (hs j hj hv)
        (carrierCell_same_rel hR hi hx hy) (carrierCell_same_rel hR hj hu hv)
        (carrierCell_different_not_rel hR hi hj hij hx hu))
  simpa only [id_eq, carrierCells_sum_card hR] using h

private theorem card_le64_of_radius3 {S : Finset P} {L : ℝ}
    (hL₀ : 0 ≤ L) (hL : L ≤ 3) (h : (S.card : ℝ) ≤ (L + 1) ^ 3) :
    S.card ≤ 64 := by
  have hbase : L + 1 ≤ (4 : ℝ) := by linarith
  have hpos : 0 ≤ L + 1 := by linarith
  have h' : (S.card : ℝ) ≤ 64 :=
    h.trans ((pow_le_pow_left₀ hpos hbase 3).trans_eq (by norm_num))
  exact_mod_cast h'

omit [FiniteDimensional ℝ E] in
private theorem palette_diameter {e : P ≃L[ℝ] E} {S : Finset P} {b c : ℝ}
    (hb : 1 < b) (hc : b < c)
    (hp : ∀ x ∈ S, ∀ y ∈ S, InPalette b c (pulledDist e x y)) :
    ∀ x ∈ S, ∀ y ∈ S, pulledDist e x y ≤ c := by
  intro x hx y hy
  rcases hp x hx y hy with q | q | q | q <;> linarith

omit [FiniteDimensional ℝ E] in
private theorem palette_separation {e : P ≃L[ℝ] E} {S : Finset P} {b c : ℝ}
    (hb : 1 < b) (hc : b < c)
    (hp : ∀ x ∈ S, ∀ y ∈ S, InPalette b c (pulledDist e x y)) :
    ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ pulledDist e x y := by
  intro x hx y hy hxy
  have hh : 0 < pulledDist e x y :=
    norm_pos_iff.mpr (fun h => (sub_ne_zero.mpr hxy) (e.injective (by simpa using h)))
  rcases hp x hx y hy with q | q | q | q <;> linarith

private theorem branch_medium_cells (e : P ≃L[ℝ] E) (S : Finset P)
    {b c : ℝ} (hb : 1 < b) (hc : 2 * b < c) (hb2 : b ≤ 2)
    (hp : ∀ x ∈ S, ∀ y ∈ S, InPalette b c (pulledDist e x y)) : S.card ≤ 64 := by
  let R (x y : P) := pulledDist e x y ≤ b
  have hR : EquivalenceOnFinset S R := threshold_equivalence e S (by linarith) (by
    intro x hx y _ z hz hxy hyz
    have h := pulledDist_triangle e x y z
    rcases hp x hx z hz with q | q | q | q <;> linarith)
  have hcross (x u : P) (hx : x ∈ S) (hu : u ∈ S) (hxu : ¬ R x u) :
      pulledDist e x u = c := different_groups_length hb.le (hp x hx u hu) (lt_of_not_ge hxu)
  have hbc : b < c := by linarith
  have hcp : 0 < c := by linarith
  have h := packing_of_rel_cells e S hR (m := c) (eta := 0) (L := c) (D := b)
    (by linarith) (by norm_num) hcp.le (by linarith)
    (palette_separation hb hbc hp) (palette_diameter hb hbc hp)
    (fun _ _ _ _ h => h)
    (fun x hx u hu hxu => (hcross x u hx hu hxu).ge) (by
      intro x hx y hy u hu v hv _ _ hxu
      rw [hcross x u hx hu hxu, add_zero]
      exact palette_diameter hb hbc hp y hy v hv)
  have hcore : (S.card : ℝ) ≤ ((1 / c) * c + (1 - 1 / c) * b + 1) ^ 3 := by
    simpa only [add_zero] using h
  have hmul : (1 / c) * c = 1 := div_mul_cancel₀ _ hcp.ne'
  have hn : 0 ≤ 1 / c := by positivity
  have h1 : 1 / c ≤ 1 := (div_le_iff₀ hcp).2 (by linarith)
  have hBound : (1 - 1 / c) * b ≤ b := by
    have hq : 0 ≤ (1 / c) * b := by positivity
    linarith
  exact card_le64_of_radius3 (by rw [hmul]; positivity) (by linarith) hcore

private theorem branch_unit_cells_narrow (e : P ≃L[ℝ] E) (S : Finset P)
    {b c : ℝ} (hb : 2 < b) (hc : b < c) (hgap : c - b ≤ 1)
    (hp : ∀ x ∈ S, ∀ y ∈ S, InPalette b c (pulledDist e x y)) : S.card ≤ 64 := by
  let R (x y : P) := pulledDist e x y ≤ 1
  have hR : EquivalenceOnFinset S R := threshold_one_equivalence e S hb hc hp
  have hmin (x u : P) (hx : x ∈ S) (hu : u ∈ S) (hxu : ¬ R x u) :
      b ≤ pulledDist e x u := by
    have ht : 1 < pulledDist e x u := lt_of_not_ge hxu
    rcases hp x hx u hu with q | q | q | q <;> linarith
  have h := packing_of_rel_cells e S hR (m := b) (eta := c - b) (L := c) (D := 1)
    (by linarith) (by linarith) (by linarith) (by norm_num)
    (palette_separation (by linarith) hc hp) (palette_diameter (by linarith) hc hp)
    (fun _ _ _ _ h => h) (fun x hx u hu hn => hmin x u hx hu hn) (by
      intro x hx y hy u hu v hv _ _ hxu
      exact (palette_diameter (by linarith) hc hp y hy v hv).trans (by linarith [hmin x u hx hu hxu]))
  let s := (1 + (c - b)) / c
  have hcore : (S.card : ℝ) ≤ (s * c + (1 - s) * 1 + 1) ^ 3 := by
    change (S.card : ℝ) ≤ (((1 + (c - b)) / c) * c + (1 - (1 + (c - b)) / c) * 1 + 1) ^ 3
    simpa only [show b + (c - b) = c by ring] using h
  have hcp : 0 < c := by linarith
  have hmul : s * c = 1 + (c - b) := div_mul_cancel₀ _ hcp.ne'
  have h₀ : 0 ≤ s := div_nonneg (by linarith) hcp.le
  have h₁ : s ≤ 1 := (div_le_iff₀ hcp).2 (by linarith)
  exact card_le64_of_radius3 (by rw [hmul]; positivity) (by linarith) hcore

private theorem branch_unit_components (e : P ≃L[ℝ] E) (S : Finset P)
    {b c : ℝ} (hb : 1 < b) (hc : b < c) (hgap : b + 1 < c) (hc2 : c ≤ 2 * b)
    (hp : ∀ x ∈ S, ∀ y ∈ S, InPalette b c (pulledDist e x y)) : S.card ≤ 64 := by
  let T := e '' (S : Set P)
  let R (x y : P) := UnitChain T (e x) (e y)
  have hmem (x : P) (hx : x ∈ S) : e x ∈ T := ⟨x, hx, rfl⟩
  have hPal (x : E) (hx : x ∈ T) (y : E) (hy : y ∈ T) : InPalette b c ‖x - y‖ := by
    obtain ⟨x', hx', rfl⟩ := hx
    obtain ⟨y', hy', rfl⟩ := hy
    simpa only [pulledDist, map_sub] using hp x' hx' y' hy'
  have hR : EquivalenceOnFinset S R :=
    ⟨fun x hx => UnitChain.base (hmem x hx),
      fun _ _ _ _ h => h.symm, fun _ _ _ _ _ _ p q => p.trans q⟩
  have hmin (x u : P) (hx : x ∈ S) (hu : u ∈ S) (hxu : ¬ R x u) :
      b ≤ pulledDist e x u := by
    have h1 : 1 < pulledDist e x u := by
      by_contra! h
      exact hxu (.step (.base (hmem x hx)) (hmem u hu) (by simpa only [pulledDist, map_sub] using h))
    rcases hp x hx u hu with q | q | q | q <;> linarith
  let D := if 2 < b then 1 else b
  have hD : 0 ≤ D := by dsimp [D]; split <;> linarith
  have h := packing_of_rel_cells e S hR (m := b) (eta := 0) (L := c) (D := D)
    hb.le (by norm_num) (by linarith) hD (palette_separation hb hc hp)
    (palette_diameter hb hc hp) (by
      intro x _ y _ hxy
      dsimp [D]
      split
      · simpa only [pulledDist, map_sub] using hxy.diameter_le_one ‹2 < b› hc hPal
      · simpa only [pulledDist, map_sub] using hxy.diameter_le_middle hb.le hgap hPal)
    (fun x hx u hu hn => hmin x u hx hu hn) (by
      intro x _ y hy u hu v _ hxy huv hxu
      have hL := hxy.external_label_constant hgap hPal (hmem u hu) hxu
      have hn : ¬ UnitChain T (e u) (e y) := fun g => hxu (hxy.trans g.symm)
      have hR' := huv.external_label_constant hgap hPal (hmem y hy) hn
      rw [norm_sub_rev (e u) (e y), norm_sub_rev (e v) (e y)] at hR'
      simpa only [add_zero, pulledDist, map_sub] using (hL.trans hR').ge)
  let s := 1 / b
  have hcore : (S.card : ℝ) ≤ (s * c + (1 - s) * D + 1) ^ 3 := by simpa only [add_zero] using h
  have hbp : 0 < b := by linarith
  have hs₀ : 0 ≤ s := by positivity
  have hs₁ : s ≤ 1 := (div_le_iff₀ hbp).mpr (by linarith)
  have hsc : s * c ≤ 2 := by
    have hh : (1 / b) * c = c / b := by ring
    change (1 / b) * c ≤ 2
    rw [hh]
    exact (div_le_iff₀ hbp).mpr hc2
  have hsd : (1 - s) * D ≤ 1 := by
    dsimp [D]
    split
    · linarith
    · have hmul : s * b = 1 := div_mul_cancel₀ _ hbp.ne'
      rw [sub_mul, one_mul, hmul]
      linarith
  exact card_le64_of_radius3
    (add_nonneg (mul_nonneg hs₀ (by linarith)) (mul_nonneg (sub_nonneg.mpr hs₁) hD))
    (by linarith) hcore

/-- Any normalized counterexample is in the strict ultrametric regime. -/
theorem normalized_le64_or_strict (e : P ≃L[ℝ] E) (S : Finset P) {b c : ℝ}
    (hb : 1 < b) (hc : b < c)
    (hp : ∀ x ∈ S, ∀ y ∈ S, InPalette b c (pulledDist e x y)) :
    S.card ≤ 64 ∨ (2 < b ∧ 2 * b < c) := by
  by_cases hc3 : c ≤ 3
  · left
    apply card_le64_of_radius3 (by linarith) hc3
    exact ordinary_packing_card e S (by linarith) (palette_separation hb hc hp)
      (palette_diameter hb hc hp)
  · by_cases hcb : 2 * b < c
    · by_cases hb2 : 2 < b
      · exact Or.inr ⟨hb2,hcb⟩
      · exact Or.inl (branch_medium_cells e S hb hcb (by linarith) hp)
    · left
      by_cases hgap : c - b ≤ 1
      · exact branch_unit_cells_narrow e S (by linarith) hc hgap hp
      · exact branch_unit_components e S hb hc (by linarith) (by linarith) hp

/-- A medium-distance group in the strict regime has at most 27 points.
The geometry of multiple groups subsequently improves this number. -/
theorem diameter_b_card_le27 (e : P ≃L[ℝ] E) (S : Finset P)
    {b c : ℝ} (hb : 2 < b) (hc : b < c)
    (hp : ∀ x ∈ S, ∀ y ∈ S, InPalette b c (pulledDist e x y))
    (hD : ∀ x ∈ S, ∀ y ∈ S, pulledDist e x y ≤ b) : S.card ≤ 27 := by
  let R (x y : P) := pulledDist e x y ≤ 1
  have hR : EquivalenceOnFinset S R := threshold_one_equivalence e S hb hc hp
  have hcross (x : P) (hx : x ∈ S) (y : P) (hy : y ∈ S) (hxy : ¬ R x y) :
      pulledDist e x y = b := by
    have h : 1 < pulledDist e x y := lt_of_not_ge hxy
    rcases hp x hx y hy with q | q | q | q <;> linarith [hD x hx y hy]
  have h := packing_of_rel_cells e S hR (m := b) (eta := 0) (L := b) (D := 1)
    (by linarith) (by norm_num) (by linarith) (by norm_num)
    (palette_separation (by linarith) hc hp) hD (fun _ _ _ _ h => h)
    (fun x hx y hy hxy => (hcross x hx y hy hxy).ge) (by
      intro x hx y hy u hu v hv _ _ hxu
      rw [hcross x hx u hu hxu, add_zero]
      exact hD y hy v hv)
  have hbp : 0 < b := by linarith
  have hc' : (S.card : ℝ) ≤ ((1 / b) * b + (1 - 1 / b) * 1 + 1) ^ 3 := by
    simpa only [add_zero] using h
  rw [div_mul_cancel₀ _ hbp.ne', mul_one] at hc'
  have hn : 0 ≤ 1 / b := by positivity
  have h1 : 1 / b ≤ 1 := (div_le_iff₀ hbp).mpr (by linarith)
  have hh : (S.card : ℝ) ≤ 27 :=
    hc'.trans ((pow_le_pow_left₀ (by linarith) (show 1 + (1 - 1 / b) + 1 ≤ 3 by linarith) 3).trans_eq
      (by norm_num))
  exact_mod_cast hh

end TruthMines.FewDistances.ThreeDistance64
