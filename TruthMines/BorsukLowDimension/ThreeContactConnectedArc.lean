import TruthMines.BorsukLowDimension.ThreeContactAngularSpan
import TruthMines.BorsukLowDimension.ThreeContactConnectedArcCertificate

/-!
# Connected Angular-Arc Upper Bounds and Three-Chord Minimality on `H₃(1/3)`

Two-endpoint testing in `ThreeContactAngularSpan` bounds the angular separation of
Cells `4` (`< 11.48°`) and `2, 3` (`< 28.96°`), while on the wide first-plane side
cells `0, 1` two endpoints alone allow wraparound pairs across the complementary arc
(`360° - Δθ`), giving only antipodal exclusion (`cos(θ₂ - θ₁) > -4999/5000`).

When a unit chord `(p, q)` in `H₃(1/3)` blocks `cell k θ j` across a *connected*
closed interval `Set.Icc θ₁ θ₂`, sampling five interior Pythagorean angles
`φ - 2δ₀, φ - δ₀, φ, φ + δ₀, φ + 2δ₀` with `δ₀ = 2 arctan(1/3)` (`cos δ₀ = 4/5`,
`sin δ₀ = 3/5`, `cos(2δ₀) = 7/25`, `sin(2δ₀) = 24/25`) eliminates wraparound via
one compact `27`-facet, `115`-vertex `SimplePolytopeCert` (`ThreeContactConnectedArcCertificate`)
and establishes across *all* contacts `k : Fin 3` and *all* cells `j : Fin 5`:

1. `connected_cell_arc_lt_eight_arctan_inv_three`: every connected blocked single-cell
   interval `Set.Icc θ₁ θ₂` satisfies `θ₂ - θ₁ < 8 * Real.arctan (1 / 3)` (`≈ 147.48°`).
2. `eight_arctan_inv_three_lt_five_pi_div_six` and `connected_cell_arc_lt_five_pi_div_six`:
   `8 * Real.arctan (1 / 3) < 5 * Real.pi / 6`, so `θ₂ - θ₁ < 5 * Real.pi / 6` (`150°`).
3. `not_two_chords_cover_five_pi_div_three_by_connected_arcs` and
   `not_two_chords_cover_circle_by_connected_arcs`: no two unit chords in `H₃(1/3)`
   can cover an angular interval of length `5π/3` (hence cannot cover `[θ₀, θ₀ + 2π]`)
   via two connected single-cell arcs, proving the strict three-chord minimality of
   `FixedContactFrameBlocker` and `TwoContactFrameBlocker`.
-/

set_option autoImplicit false

namespace TruthMines.BorsukLowDimension.ThreeContactConnectedArc

open Set
open TruthMines.BorsukLowDimension.SimplePolytopeCert
open ThreeContactAdaptiveFrames (frameCoords score cell rotFirstPlane mem_cell_rotFirstPlane_iff)
open ThreeContactCellBounds (InEquilateralHull)
open ThreeContactAngularSpan

private abbrev E := EuclideanSpace ℝ (Fin 4)

noncomputable section

private lemma root_three_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
private lemma root_two_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

/-- Pythagorean half-step angle `δ₀ = 2 arctan(1/3)` (`cos δ₀ = 4/5`, `sin δ₀ = 3/5`). -/
def pythStep : ℝ := 2 * Real.arctan (1 / 3)

private lemma arctan_inv_three_pos : 0 < Real.arctan (1 / 3) :=
  Real.arctan_pos.mpr (by norm_num)

private lemma arctan_inv_three_lt_pi_div_four : Real.arctan (1 / 3) < Real.pi / 4 := by
  let α := Real.arctan (1 / 3)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hα_pos : 0 < α := arctan_inv_three_pos
  have hα_hi : α < Real.pi / 2 := Real.arctan_lt_pi_div_two (1 / 3)
  have hcos_pos : 0 < Real.cos α :=
    Real.cos_pos_of_mem_Ioo ⟨Real.neg_pi_div_two_lt_arctan _, hα_hi⟩
  have hcos_ne : Real.cos α ≠ 0 := ne_of_gt hcos_pos
  have htan : Real.tan α = 1 / 3 := Real.tan_arctan (1 / 3)
  have hsin : Real.sin α = Real.cos α / 3 := by
    rw [Real.tan_eq_sin_div_cos] at htan
    field_simp [hcos_ne] at htan ⊢
    linarith
  have hsq : Real.cos α ^ 2 = 9 / 10 := by
    have h1 := Real.sin_sq_add_cos_sq α
    rw [hsin] at h1; linarith
  have hc4_sq : Real.cos (Real.pi / 4) ^ 2 = 1 / 2 := by
    rw [Real.cos_pi_div_four]; ring_nf; rw [root_two_sq]; norm_num
  have hc4_nn : 0 ≤ Real.cos (Real.pi / 4) := by
    rw [Real.cos_pi_div_four]; positivity
  have hcos_lt : Real.cos (Real.pi / 4) < Real.cos α := by nlinarith
  by_contra hge
  push Not at hge
  have hanti := Real.strictAntiOn_cos.antitoneOn
    ⟨by positivity, by linarith⟩ ⟨le_of_lt hα_pos, by linarith⟩ hge
  linarith

lemma pythStep_pos : 0 < pythStep := by
  unfold pythStep; linarith [arctan_inv_three_pos]

lemma cos_pythStep : Real.cos pythStep = 4 / 5 := by
  let α := Real.arctan (1 / 3)
  have htan : Real.tan α = 1 / 3 := Real.tan_arctan (1 / 3)
  have hcos_pos : 0 < Real.cos α :=
    Real.cos_pos_of_mem_Ioo ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
  have hcos_ne : Real.cos α ≠ 0 := ne_of_gt hcos_pos
  have hsin : Real.sin α = Real.cos α / 3 := by
    rw [Real.tan_eq_sin_div_cos] at htan
    field_simp [hcos_ne] at htan ⊢
    linarith
  have hsq : Real.cos α ^ 2 = 9 / 10 := by
    have h1 := Real.sin_sq_add_cos_sq α
    rw [hsin] at h1; linarith
  change Real.cos (2 * α) = 4 / 5
  rw [Real.cos_two_mul, hsq]; norm_num

lemma sin_pythStep : Real.sin pythStep = 3 / 5 := by
  let α := Real.arctan (1 / 3)
  have htan : Real.tan α = 1 / 3 := Real.tan_arctan (1 / 3)
  have hcos_pos : 0 < Real.cos α :=
    Real.cos_pos_of_mem_Ioo ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
  have hcos_ne : Real.cos α ≠ 0 := ne_of_gt hcos_pos
  have hsin : Real.sin α = Real.cos α / 3 := by
    rw [Real.tan_eq_sin_div_cos] at htan
    field_simp [hcos_ne] at htan ⊢
    linarith
  have hsq : Real.cos α ^ 2 = 9 / 10 := by
    have h1 := Real.sin_sq_add_cos_sq α
    rw [hsin] at h1; linarith
  change Real.sin (2 * α) = 3 / 5
  rw [Real.sin_two_mul, hsin]; nlinarith

lemma cos_two_pythStep : Real.cos (2 * pythStep) = 7 / 25 := by
  rw [Real.cos_two_mul, cos_pythStep]; norm_num

lemma sin_two_pythStep : Real.sin (2 * pythStep) = 24 / 25 := by
  rw [Real.sin_two_mul, sin_pythStep, cos_pythStep]; norm_num

/-- `8 * Real.arctan (1 / 3) < 5 * Real.pi / 6` (`147.48° < 150°`). -/
theorem eight_arctan_inv_three_lt_five_pi_div_six :
    8 * Real.arctan (1 / 3) < 5 * Real.pi / 6 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have ha_lo : 0 ≤ 2 * pythStep := le_of_lt (by linarith [pythStep_pos])
  have ha_hi : 2 * pythStep ≤ Real.pi := by
    unfold pythStep; linarith [arctan_inv_three_lt_pi_div_four]
  have hb_lo : (0 : ℝ) ≤ 5 * Real.pi / 12 := by positivity
  have hb_hi : 5 * Real.pi / 12 ≤ Real.pi := by linarith
  have hcos_5pi12 : Real.cos (5 * Real.pi / 12) =
      Real.sqrt 2 * (Real.sqrt 3 - 1) / 4 := by
    rw [show 5 * Real.pi / 12 = Real.pi / 4 + Real.pi / 6 by ring,
      Real.cos_add, Real.cos_pi_div_four, Real.sin_pi_div_four,
      Real.cos_pi_div_six, Real.sin_pi_div_six]
    ring
  have hs3_gt : (1 : ℝ) < Real.sqrt 3 := by
    have h0 : (0 : ℝ) ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
    nlinarith [root_three_sq]
  have h625 : (1054 : ℝ) < 625 * Real.sqrt 3 := by
    have h0 : (0 : ℝ) ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
    nlinarith [root_three_sq]
  have hsq_lt : (Real.sqrt 2 * (Real.sqrt 3 - 1) / 4) ^ 2 < (7 / 25 : ℝ) ^ 2 := by
    have hexp : (Real.sqrt 2 * (Real.sqrt 3 - 1) / 4) ^ 2 = (2 - Real.sqrt 3) / 4 := by
      ring_nf; rw [root_two_sq, root_three_sq]; ring
    rw [hexp]; linarith
  have hcos_lt : Real.cos (5 * Real.pi / 12) < Real.cos (2 * pythStep) := by
    rw [hcos_5pi12, cos_two_pythStep]
    have hnn : 0 ≤ Real.sqrt 2 * (Real.sqrt 3 - 1) / 4 := by
      have : (0 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
      nlinarith
    nlinarith
  have h2lt : 2 * pythStep < 5 * Real.pi / 12 := by
    by_contra hge
    push Not at hge
    have hanti := Real.strictAntiOn_cos.antitoneOn
      ⟨hb_lo, hb_hi⟩ ⟨ha_lo, ha_hi⟩ hge
    linarith
  unfold pythStep at h2lt
  linarith

private lemma tierWall_holds {z : R4} (hz : InBalls z)
    (hmid : ∀ j, shiftedScore 1 0 1 j z ≤ shiftedScore 1 0 1 0 z)
    (hhalf_p : ∀ j, shiftedScore (4 / 5) (Real.sqrt 3 * (3 / 5)) 1 j z ≤
      shiftedScore (4 / 5) (Real.sqrt 3 * (3 / 5)) 1 0 z)
    (hhalf_n : ∀ j, shiftedScore (4 / 5) (Real.sqrt 3 * (3 / 5)) (-1) j z ≤
      shiftedScore (4 / 5) (Real.sqrt 3 * (3 / 5)) (-1) 0 z)
    (hend_p : ∀ j, shiftedScore (7 / 25) (Real.sqrt 3 * (24 / 25)) 1 j z ≤
      shiftedScore (7 / 25) (Real.sqrt 3 * (24 / 25)) 1 0 z)
    (hend_n : ∀ j, shiftedScore (7 / 25) (Real.sqrt 3 * (24 / 25)) (-1) j z ≤
      shiftedScore (7 / 25) (Real.sqrt 3 * (24 / 25)) (-1) 0 z)
    (tier : Fin 3) (idx : Fin 8) :
    (tierWall tier idx).holds z := by
  have hs3_nn : (0 : ℝ) ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hmid_n : ∀ j, shiftedScore 1 0 (-1) j z ≤ shiftedScore 1 0 (-1) 0 z := by
    intro j
    have heq : ∀ l : Fin 5, shiftedScore 1 0 (-1) l z = shiftedScore 1 0 1 l z := by
      intro l; fin_cases l <;> simp [shiftedScore]
    rw [heq j, heq 0]; exact hmid j
  fin_cases tier
  · change (rawWall 0 2000 2000 0 0 idx).holds z
    exact rawWall_holds hz (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hmid hmid_n idx
  · change (rawWall 0 1600 1600 2078 2079 idx).holds z
    have hs1 : (2078 : ℝ) / 2000 ≤ Real.sqrt 3 * (3 / 5) := by
      nlinarith [root_three_sq, sq_nonneg (Real.sqrt 3 * (3 / 5) - 2078 / 2000)]
    have hs2 : Real.sqrt 3 * (3 / 5) ≤ (2079 : ℝ) / 2000 := by
      nlinarith [root_three_sq, sq_nonneg ((2079 : ℝ) / 2000 - Real.sqrt 3 * (3 / 5))]
    exact rawWall_holds hz (by norm_num) (by norm_num) hs1 hs2 hhalf_p hhalf_n idx
  · change (rawWall 0 560 560 3325 3326 idx).holds z
    have hs1 : (3325 : ℝ) / 2000 ≤ Real.sqrt 3 * (24 / 25) := by
      nlinarith [root_three_sq, sq_nonneg (Real.sqrt 3 * (24 / 25) - 3325 / 2000)]
    have hs2 : Real.sqrt 3 * (24 / 25) ≤ (3326 : ℝ) / 2000 := by
      nlinarith [root_three_sq, sq_nonneg ((3326 : ℝ) / 2000 - Real.sqrt 3 * (24 / 25))]
    exact rawWall_holds hz (by norm_num) (by norm_num) hs1 hs2 hend_p hend_n idx

private lemma connectedArcPolyCert_diam_le {z w : R4} (hz : InBalls z) (hw : InBalls w)
    (hz_mid : ∀ j, shiftedScore 1 0 1 j z ≤ shiftedScore 1 0 1 0 z)
    (hz_hp : ∀ j, shiftedScore (4 / 5) (Real.sqrt 3 * (3 / 5)) 1 j z ≤
      shiftedScore (4 / 5) (Real.sqrt 3 * (3 / 5)) 1 0 z)
    (hz_hn : ∀ j, shiftedScore (4 / 5) (Real.sqrt 3 * (3 / 5)) (-1) j z ≤
      shiftedScore (4 / 5) (Real.sqrt 3 * (3 / 5)) (-1) 0 z)
    (hz_ep : ∀ j, shiftedScore (7 / 25) (Real.sqrt 3 * (24 / 25)) 1 j z ≤
      shiftedScore (7 / 25) (Real.sqrt 3 * (24 / 25)) 1 0 z)
    (hz_en : ∀ j, shiftedScore (7 / 25) (Real.sqrt 3 * (24 / 25)) (-1) j z ≤
      shiftedScore (7 / 25) (Real.sqrt 3 * (24 / 25)) (-1) 0 z)
    (hw_mid : ∀ j, shiftedScore 1 0 1 j w ≤ shiftedScore 1 0 1 0 w)
    (hw_hp : ∀ j, shiftedScore (4 / 5) (Real.sqrt 3 * (3 / 5)) 1 j w ≤
      shiftedScore (4 / 5) (Real.sqrt 3 * (3 / 5)) 1 0 w)
    (hw_hn : ∀ j, shiftedScore (4 / 5) (Real.sqrt 3 * (3 / 5)) (-1) j w ≤
      shiftedScore (4 / 5) (Real.sqrt 3 * (3 / 5)) (-1) 0 w)
    (hw_ep : ∀ j, shiftedScore (7 / 25) (Real.sqrt 3 * (24 / 25)) 1 j w ≤
      shiftedScore (7 / 25) (Real.sqrt 3 * (24 / 25)) 1 0 w)
    (hw_en : ∀ j, shiftedScore (7 / 25) (Real.sqrt 3 * (24 / 25)) (-1) j w ≤
      shiftedScore (7 / 25) (Real.sqrt 3 * (24 / 25)) (-1) 0 w) :
    distSqG metricFull.gR4 z w ≤ 998 / 1000 := by
  have hf {u : R4} (hu : InBalls u)
      (h0 : ∀ j, shiftedScore 1 0 1 j u ≤ shiftedScore 1 0 1 0 u)
      (h1p : ∀ j, shiftedScore (4 / 5) (Real.sqrt 3 * (3 / 5)) 1 j u ≤
        shiftedScore (4 / 5) (Real.sqrt 3 * (3 / 5)) 1 0 u)
      (h1n : ∀ j, shiftedScore (4 / 5) (Real.sqrt 3 * (3 / 5)) (-1) j u ≤
        shiftedScore (4 / 5) (Real.sqrt 3 * (3 / 5)) (-1) 0 u)
      (h2p : ∀ j, shiftedScore (7 / 25) (Real.sqrt 3 * (24 / 25)) 1 j u ≤
        shiftedScore (7 / 25) (Real.sqrt 3 * (24 / 25)) 1 0 u)
      (h2n : ∀ j, shiftedScore (7 / 25) (Real.sqrt 3 * (24 / 25)) (-1) j u ≤
        shiftedScore (7 / 25) (Real.sqrt 3 * (24 / 25)) (-1) 0 u) :
      ∀ h ∈ connectedArcPolyCert.facets.toList, h.holds u := by
    intro h hh
    change h ∈ (connectedArcCuts.map connectedArcFacet).toList at hh
    rw [BTree.toList_map, List.mem_map] at hh
    obtain ⟨c, _, rfl⟩ := hh
    cases c with
    | wall tier idx mult bump =>
        exact relaxHalfspace_holds (tierWall_holds hu h0 h1p h1n h2p h2n tier idx) mult bump
    | tangent m u0 v0 w0 t0 mult bump =>
        exact relaxHalfspace_holds (rawTangent_holds hu m u0 v0 w0 t0) mult bump
  have hd := connectedArcPolyCert.diam_le connectedArcPolyCert_valid
    (hf hz hz_mid hz_hp hz_hn hz_ep hz_en) (hf hw hw_mid hw_hp hw_hn hw_ep hw_en)
  simpa [connectedArcPolyCert, metricFull, MetricBoundZ.D2] using hd

/-- **Sharp Connected Single-Cell Arc Bound on `H₃(1/3)`**:
For *every* contact `k : Fin 3`, *every* cell `j : Fin 5`, and *every* unit chord
`(p, q)` in `InEquilateralHull` that remains in `cell k θ j` throughout `Set.Icc θ₁ θ₂`,
the arc length satisfies `θ₂ - θ₁ < 8 * Real.arctan (1 / 3)` (`≈ 147.48°`). -/
theorem connected_cell_arc_lt_eight_arctan_inv_three (k : Fin 3) (j : Fin 5)
    {θ₁ θ₂ : ℝ} {p q : E}
    (hp : InEquilateralHull p) (hq : InEquilateralHull q)
    (harc : ∀ θ ∈ Icc θ₁ θ₂, p ∈ cell k θ j ∧ q ∈ cell k θ j)
    (hd : dist p q = 1) :
    θ₂ - θ₁ < 8 * Real.arctan (1 / 3) := by
  by_contra hge
  push Not at hge
  have hstep : 0 < pythStep := pythStep_pos
  have h4step : 4 * pythStep ≤ θ₂ - θ₁ := by unfold pythStep; linarith
  let φ : ℝ := θ₁ + 2 * pythStep
  have hm2 : φ - 2 * pythStep ∈ Icc θ₁ θ₂ := ⟨by dsimp [φ]; linarith, by dsimp [φ]; linarith⟩
  have hm1 : φ - pythStep ∈ Icc θ₁ θ₂ := ⟨by dsimp [φ]; linarith, by dsimp [φ]; linarith⟩
  have hm0 : φ ∈ Icc θ₁ θ₂ := ⟨by dsimp [φ]; linarith, by dsimp [φ]; linarith⟩
  have hp1 : φ + pythStep ∈ Icc θ₁ θ₂ := ⟨by dsimp [φ]; linarith, by dsimp [φ]; linarith⟩
  have hp2 : φ + 2 * pythStep ∈ Icc θ₁ θ₂ := ⟨by dsimp [φ]; linarith, by dsimp [φ]; linarith⟩
  fin_cases j
  · let p' : E := rotFirstPlane (-k) p
    let q' : E := rotFirstPlane (-k) q
    have hp' : InEquilateralHull p' := inEquilateralHull_rot (-k) hp
    have hq' : InEquilateralHull q' := inEquilateralHull_rot (-k) hq
    have hd' : dist p' q' = 1 := by rw [(rotFirstPlane (-k)).dist_eq]; exact hd
    have hrot : ∀ θ ∈ Icc θ₁ θ₂, p' ∈ cell 0 θ 0 ∧ q' ∈ cell 0 θ 0 := by
      intro θ hmem
      rcases harc θ hmem with ⟨hpc, hqc⟩
      have h1 : rotFirstPlane (-k) p ∈ cell (k + (-k)) θ 0 :=
        (mem_cell_rotFirstPlane_iff k (-k) θ 0 p).mpr hpc
      have h2 : rotFirstPlane (-k) q ∈ cell (k + (-k)) θ 0 :=
        (mem_cell_rotFirstPlane_iff k (-k) θ 0 q).mpr hqc
      simpa only [add_neg_cancel] using And.intro h1 h2
    have hsh_mid : ∀ {x : E}, x ∈ cell 0 φ 0 →
        ∀ l, shiftedScore 1 0 1 l (frameCoords 0 φ x) ≤
          shiftedScore 1 0 1 0 (frameCoords 0 φ x) := by
      intro x hx l
      have h0 := score_zero_add_eta φ 0 x
      simp only [add_zero, Real.cos_zero, Real.sin_zero, mul_zero] at h0
      rw [← h0 l, ← h0 0]; exact hx l
    have hsh_hp : ∀ {x : E}, x ∈ cell 0 (φ + pythStep) 0 →
        ∀ l, shiftedScore (4 / 5) (Real.sqrt 3 * (3 / 5)) 1 l (frameCoords 0 φ x) ≤
          shiftedScore (4 / 5) (Real.sqrt 3 * (3 / 5)) 1 0 (frameCoords 0 φ x) := by
      intro x hx l
      have h1 := score_zero_add_eta φ pythStep x
      rw [cos_pythStep, sin_pythStep] at h1
      rw [← h1 l, ← h1 0]; exact hx l
    have hsh_hn : ∀ {x : E}, x ∈ cell 0 (φ - pythStep) 0 →
        ∀ l, shiftedScore (4 / 5) (Real.sqrt 3 * (3 / 5)) (-1) l (frameCoords 0 φ x) ≤
          shiftedScore (4 / 5) (Real.sqrt 3 * (3 / 5)) (-1) 0 (frameCoords 0 φ x) := by
      intro x hx l
      have h1 := score_zero_sub_eta φ pythStep x
      rw [cos_pythStep, sin_pythStep] at h1
      rw [← h1 l, ← h1 0]; exact hx l
    have hsh_ep : ∀ {x : E}, x ∈ cell 0 (φ + 2 * pythStep) 0 →
        ∀ l, shiftedScore (7 / 25) (Real.sqrt 3 * (24 / 25)) 1 l (frameCoords 0 φ x) ≤
          shiftedScore (7 / 25) (Real.sqrt 3 * (24 / 25)) 1 0 (frameCoords 0 φ x) := by
      intro x hx l
      have h2 := score_zero_add_eta φ (2 * pythStep) x
      rw [cos_two_pythStep, sin_two_pythStep] at h2
      rw [← h2 l, ← h2 0]; exact hx l
    have hsh_en : ∀ {x : E}, x ∈ cell 0 (φ - 2 * pythStep) 0 →
        ∀ l, shiftedScore (7 / 25) (Real.sqrt 3 * (24 / 25)) (-1) l (frameCoords 0 φ x) ≤
          shiftedScore (7 / 25) (Real.sqrt 3 * (24 / 25)) (-1) 0 (frameCoords 0 φ x) := by
      intro x hx l
      have h2 := score_zero_sub_eta φ (2 * pythStep) x
      rw [cos_two_pythStep, sin_two_pythStep] at h2
      rw [← h2 l, ← h2 0]; exact hx l
    have hdiam := connectedArcPolyCert_diam_le
      (frameCoords_zero_inBalls hp' φ) (frameCoords_zero_inBalls hq' φ)
      (hsh_mid (hrot φ hm0).1) (hsh_hp (hrot _ hp1).1) (hsh_hn (hrot _ hm1).1)
      (hsh_ep (hrot _ hp2).1) (hsh_en (hrot _ hm2).1)
      (hsh_mid (hrot φ hm0).2) (hsh_hp (hrot _ hp1).2) (hsh_hn (hrot _ hm1).2)
      (hsh_ep (hrot _ hp2).2) (hsh_en (hrot _ hm2).2)
    rw [← dist_sq_eq_metricFull φ p' q', hd'] at hdiam
    norm_num at hdiam
  · let p' : E := rotFirstPlane (-k) p
    let q' : E := rotFirstPlane (-k) q
    have hp' : InEquilateralHull p' := inEquilateralHull_rot (-k) hp
    have hq' : InEquilateralHull q' := inEquilateralHull_rot (-k) hq
    have hd' : dist p' q' = 1 := by rw [(rotFirstPlane (-k)).dist_eq]; exact hd
    have hrot : ∀ θ ∈ Icc θ₁ θ₂, p' ∈ cell 0 θ 1 ∧ q' ∈ cell 0 θ 1 := by
      intro θ hmem
      rcases harc θ hmem with ⟨hpc, hqc⟩
      have h1 : rotFirstPlane (-k) p ∈ cell (k + (-k)) θ 1 :=
        (mem_cell_rotFirstPlane_iff k (-k) θ 1 p).mpr hpc
      have h2 : rotFirstPlane (-k) q ∈ cell (k + (-k)) θ 1 :=
        (mem_cell_rotFirstPlane_iff k (-k) θ 1 q).mpr hqc
      simpa only [add_neg_cancel] using And.intro h1 h2
    let perm : Fin 5 → Fin 5 := ![1, 0, 2, 3, 4]
    have hflip : ∀ (C σ : ℝ) (u : R4) (s : Int) (l : Fin 5),
        shiftedScore C σ s l (flipSecond u) = shiftedScore C σ s (perm l) u := by
      intro C σ u s l; fin_cases l <;> (simp [perm, flipSecond, shiftedScore]; try ring)
    have hsh_pos : ∀ {η C σ : ℝ}, Real.cos η = C → Real.sqrt 3 * Real.sin η = σ →
        ∀ {x : E}, x ∈ cell 0 (φ + η) 1 →
          ∀ l, shiftedScore C σ 1 l (flipSecond (frameCoords 0 φ x)) ≤
            shiftedScore C σ 1 0 (flipSecond (frameCoords 0 φ x)) := by
      intro η C σ hC hS x hx l
      rw [hflip C σ _ 1 l, hflip C σ _ 1 0]
      change shiftedScore C σ 1 (perm l) (frameCoords 0 φ x) ≤
        shiftedScore C σ 1 1 (frameCoords 0 φ x)
      rw [← hC, ← hS, ← score_zero_add_eta, ← score_zero_add_eta]
      exact hx (perm l)
    have hsh_neg : ∀ {η C σ : ℝ}, Real.cos η = C → Real.sqrt 3 * Real.sin η = σ →
        ∀ {x : E}, x ∈ cell 0 (φ - η) 1 →
          ∀ l, shiftedScore C σ (-1) l (flipSecond (frameCoords 0 φ x)) ≤
            shiftedScore C σ (-1) 0 (flipSecond (frameCoords 0 φ x)) := by
      intro η C σ hC hS x hx l
      rw [hflip C σ _ (-1) l, hflip C σ _ (-1) 0]
      change shiftedScore C σ (-1) (perm l) (frameCoords 0 φ x) ≤
        shiftedScore C σ (-1) 1 (frameCoords 0 φ x)
      rw [← hC, ← hS, ← score_zero_sub_eta, ← score_zero_sub_eta]
      exact hx (perm l)
    have hc0 : Real.cos (0 : ℝ) = 1 := Real.cos_zero
    have hs0 : Real.sqrt 3 * Real.sin (0 : ℝ) = 0 := by simp
    have hrot0 : p' ∈ cell 0 (φ + 0) 1 ∧ q' ∈ cell 0 (φ + 0) 1 := by
      simpa only [add_zero] using hrot φ hm0
    have hs1 : Real.sqrt 3 * Real.sin pythStep = Real.sqrt 3 * (3 / 5) := by rw [sin_pythStep]
    have hs2 : Real.sqrt 3 * Real.sin (2 * pythStep) = Real.sqrt 3 * (24 / 25) := by
      rw [sin_two_pythStep]
    have hdiam := connectedArcPolyCert_diam_le
      (flipSecond_inBalls (frameCoords_zero_inBalls hp' φ))
      (flipSecond_inBalls (frameCoords_zero_inBalls hq' φ))
      (hsh_pos hc0 hs0 hrot0.1) (hsh_pos cos_pythStep hs1 (hrot _ hp1).1)
      (hsh_neg cos_pythStep hs1 (hrot _ hm1).1)
      (hsh_pos cos_two_pythStep hs2 (hrot _ hp2).1)
      (hsh_neg cos_two_pythStep hs2 (hrot _ hm2).1)
      (hsh_pos hc0 hs0 hrot0.2) (hsh_pos cos_pythStep hs1 (hrot _ hp1).2)
      (hsh_neg cos_pythStep hs1 (hrot _ hm1).2)
      (hsh_pos cos_two_pythStep hs2 (hrot _ hp2).2)
      (hsh_neg cos_two_pythStep hs2 (hrot _ hm2).2)
    rw [flipSecond_distSqG, ← dist_sq_eq_metricFull φ p' q', hd'] at hdiam
    norm_num at hdiam
  · have hgt := second_plane_cell_cos_sub_gt k (Or.inl rfl) hp hq
      (harc φ hm0).1 (harc φ hm0).2 (harc (φ + pythStep) hp1).1 (harc (φ + pythStep) hp1).2 hd
    rw [show (φ + pythStep) - φ = pythStep by ring, cos_pythStep] at hgt
    norm_num at hgt
  · have hgt := second_plane_cell_cos_sub_gt k (Or.inr rfl) hp hq
      (harc φ hm0).1 (harc φ hm0).2 (harc (φ + pythStep) hp1).1 (harc (φ + pythStep) hp1).2 hd
    rw [show (φ + pythStep) - φ = pythStep by ring, cos_pythStep] at hgt
    norm_num at hgt
  · have hgt := middle_cell_cos_sub_gt k hp hq
      (harc φ hm0).1 (harc φ hm0).2 (harc (φ + pythStep) hp1).1 (harc (φ + pythStep) hp1).2 hd
    rw [show (φ + pythStep) - φ = pythStep by ring, cos_pythStep] at hgt
    norm_num at hgt

/-- Every connected single-cell blocked interval `Set.Icc θ₁ θ₂` on `H₃(1/3)` has
length strictly less than `5π/6` (`150°`). -/
theorem connected_cell_arc_lt_five_pi_div_six (k : Fin 3) (j : Fin 5)
    {θ₁ θ₂ : ℝ} {p q : E}
    (hp : InEquilateralHull p) (hq : InEquilateralHull q)
    (harc : ∀ θ ∈ Icc θ₁ θ₂, p ∈ cell k θ j ∧ q ∈ cell k θ j)
    (hd : dist p q = 1) :
    θ₂ - θ₁ < 5 * Real.pi / 6 :=
  (connected_cell_arc_lt_eight_arctan_inv_three k j hp hq harc hd).trans
    eight_arctan_inv_three_lt_five_pi_div_six

/-- **Two-Chord Connected-Arc Impossibility on Length `5π/3` (`300°`)**:
No two unit chords `(p₁, q₁), (p₂, q₂)` in `H₃(1/3)` blocking single cells `(k₁, j₁)` on
`Set.Icc a₁ a₂` and `(k₂, j₂)` on `Set.Icc b₁ b₂` can have `Set.Icc θ₀ (θ₀ + 5π/3)` covered by
`Set.Icc a₁ a₂ ∪ Set.Icc b₁ b₂`. -/
theorem not_two_chords_cover_five_pi_div_three_by_connected_arcs
    (k₁ k₂ : Fin 3) (j₁ j₂ : Fin 5) (θ₀ a₁ a₂ b₁ b₂ : ℝ)
    {p₁ q₁ p₂ q₂ : E}
    (hp₁ : InEquilateralHull p₁) (hq₁ : InEquilateralHull q₁) (hd₁ : dist p₁ q₁ = 1)
    (harc₁ : ∀ θ ∈ Icc a₁ a₂, p₁ ∈ cell k₁ θ j₁ ∧ q₁ ∈ cell k₁ θ j₁)
    (hp₂ : InEquilateralHull p₂) (hq₂ : InEquilateralHull q₂) (hd₂ : dist p₂ q₂ = 1)
    (harc₂ : ∀ θ ∈ Icc b₁ b₂, p₂ ∈ cell k₂ θ j₂ ∧ q₂ ∈ cell k₂ θ j₂) :
    ¬ Icc θ₀ (θ₀ + 5 * Real.pi / 3) ⊆ Icc a₁ a₂ ∪ Icc b₁ b₂ := by
  intro hcov
  have hpi : 0 < Real.pi := Real.pi_pos
  have ht0 : θ₀ ∈ Icc θ₀ (θ₀ + 5 * Real.pi / 3) := ⟨le_rfl, by linarith⟩
  have ht1 : θ₀ + 5 * Real.pi / 6 ∈ Icc θ₀ (θ₀ + 5 * Real.pi / 3) := ⟨by linarith, by linarith⟩
  have ht2 : θ₀ + 5 * Real.pi / 3 ∈ Icc θ₀ (θ₀ + 5 * Real.pi / 3) := ⟨by linarith, le_rfl⟩
  have hlenA : ∀ {u v : ℝ}, u ∈ Icc a₁ a₂ → v ∈ Icc a₁ a₂ → v - u < 5 * Real.pi / 6 := by
    intro u v hu hv
    have hlt := connected_cell_arc_lt_five_pi_div_six k₁ j₁ hp₁ hq₁ harc₁ hd₁
    linarith [hu.1, hv.2]
  have hlenB : ∀ {u v : ℝ}, u ∈ Icc b₁ b₂ → v ∈ Icc b₁ b₂ → v - u < 5 * Real.pi / 6 := by
    intro u v hu hv
    have hlt := connected_cell_arc_lt_five_pi_div_six k₂ j₂ hp₂ hq₂ harc₂ hd₂
    linarith [hu.1, hv.2]
  rcases hcov ht0 with h0A | h0B
  · rcases hcov ht1 with h1A | h1B
    · have h := hlenA h0A h1A; linarith
    · rcases hcov ht2 with h2A | h2B
      · have h := hlenA h0A h2A; linarith
      · have h := hlenB h1B h2B; linarith
  · rcases hcov ht1 with h1A | h1B
    · rcases hcov ht2 with h2A | h2B
      · have h := hlenA h1A h2A; linarith
      · have h := hlenB h0B h2B; linarith
    · have h := hlenB h0B h1B; linarith

/-- **Three-Chord Minimality Theorem on `S¹`**:
No two unit chords `(p₁, q₁), (p₂, q₂)` in `H₃(1/3)` can cover a full `2π` circle
`Set.Icc θ₀ (θ₀ + 2π)` via two connected single-cell arcs `Set.Icc a₁ a₂` and `Set.Icc b₁ b₂`,
demonstrating that the three-chord blockers in `FixedContactFrameBlocker` and
`TwoContactFrameBlocker` achieve the minimum possible number of chords. -/
theorem not_two_chords_cover_circle_by_connected_arcs
    (k₁ k₂ : Fin 3) (j₁ j₂ : Fin 5) (θ₀ a₁ a₂ b₁ b₂ : ℝ)
    {p₁ q₁ p₂ q₂ : E}
    (hp₁ : InEquilateralHull p₁) (hq₁ : InEquilateralHull q₁) (hd₁ : dist p₁ q₁ = 1)
    (harc₁ : ∀ θ ∈ Icc a₁ a₂, p₁ ∈ cell k₁ θ j₁ ∧ q₁ ∈ cell k₁ θ j₁)
    (hp₂ : InEquilateralHull p₂) (hq₂ : InEquilateralHull q₂) (hd₂ : dist p₂ q₂ = 1)
    (harc₂ : ∀ θ ∈ Icc b₁ b₂, p₂ ∈ cell k₂ θ j₂ ∧ q₂ ∈ cell k₂ θ j₂) :
    ¬ Icc θ₀ (θ₀ + 2 * Real.pi) ⊆ Icc a₁ a₂ ∪ Icc b₁ b₂ := by
  intro hcov
  have hsub : Icc θ₀ (θ₀ + 5 * Real.pi / 3) ⊆ Icc θ₀ (θ₀ + 2 * Real.pi) :=
    Icc_subset_Icc_right (by linarith [Real.pi_pos])
  exact not_two_chords_cover_five_pi_div_three_by_connected_arcs k₁ k₂ j₁ j₂ θ₀ a₁ a₂ b₁ b₂
    hp₁ hq₁ hd₁ harc₁ hp₂ hq₂ hd₂ harc₂ (hsub.trans hcov)

end

end TruthMines.BorsukLowDimension.ThreeContactConnectedArc
