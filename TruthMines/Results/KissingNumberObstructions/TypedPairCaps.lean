module

public import TruthMines.Results.KissingNumberObstructions.AntipodalAndNearBounds

/-!
# Closed-Form Degree-5 Schur-Complement Pair Caps in `ℝ⁶` and `ℝ⁷` and Elementary `ℝ⁵` Baselines

Establishes unconditional structural antipodal-pair obstructions for above-record kissing
configurations `X ⊂ S^(d-1)` (`X = antipodalPart X ⊔ unpairedPart X`) across `5 ≤ d ≤ 7`:

1. **Elementary Cover-Free `ℝ⁵` Ramsey + `Anti40` Baselines (`N = 41, 42`)**:
   Combining `antipodal_kissing_dim5_card_le_40` (`τ_ant(5) ≤ 40`), `no_obtuse_triangle`, and an
   inline proof of the unit-vector Ramsey theorem `R(3, 3) = 6`, we obtain short cover-free proofs
   that `41 ≤ X.card → (antipodalPart X).card ≤ 36` (`≤ 18` pairs) and
   `42 ≤ X.card → (antipodalPart X).card ≤ 34` (`≤ 17` pairs). (Note: Toya Nishiwaki,
   `doi:10.5281/zenodo.24638988`, Nov 29, 2026 already proved `Anti40`, `k ≤ 18` at `N = 41`, and
   the stronger cover-assisted bound `k ≤ 17` at `N = 41` in Lean 4; see also Uchral Nyam-Osor,
   `doi:10.5281/zenodo.24668793` and `doi:10.5281/zenodo.24814540`.)

2. **Closed-Form Degree-5 2-Typed Schur-Complement Master Pair-Cap Theorem (`5 ≤ d ≤ 9`)**:
   Using the degree-5 odd-harmonic polynomial envelope
   `f_{UU, α}(t) = (2 / (4α - 1)) * (t - 1 / 2) * (t² + α t + (2α - 1) / 8)²` (`α > 1 / 2`)
   on `unpairedPart X` coupled with the degree-4 even-harmonic envelope `t⁴ - (1 / 4) t²` on `X`
   with optimized pair-vs-unpaired weight ratio `w_*`, we prove the division-free master inequality
   `typed_degree5_master_pair_cap` and derive unconditional pair-cap theorems across
   `d ∈ {5, 6, 7}`:
   * `d = 5`: `43 ≤ X.card → (antipodalPart X).card ≤ 26` (`≤ 13` pairs, single-parameter 2-point
     baseline; cf. Nyam-Osor `doi:10.5281/zenodo.24814540` for `k ≤ 12` via 2-point LP and
     `doi:10.5281/zenodo.24383942` for `k ≤ 5` via 3-point SDP);
   * `d = 6`: `73, 74, 75, 76 ≤ X.card → (antipodalPart X).card ≤ 56, 48, 42, 38`
     (`≤ 28, 24, 21, 19` pairs);
   * `d = 7`: `127, 128, 129, 130, 131, 132 ≤ X.card → (antipodalPart X).card ≤ 110, 102, 96, 92, 88, 84`
     (`≤ 55, 51, 48, 46, 44, 42` pairs).
-/

set_option autoImplicit false

noncomputable section

@[expose] public section

namespace TruthMines.Results.KissingNumberObstructions

open TruthMines.Core.Analysis
open scoped BigOperators Classical

/-! ### 1. Antipodal Closure of Unpaired Cliques and Unit-Vector Ramsey `R(3, 3) = 6` -/

theorem disjoint_antipodalPart_unpairedPart {d : ℕ} (X : Finset (Fin d → ℝ)) :
    Disjoint (antipodalPart X) (unpairedPart X) := by
  rw [Finset.disjoint_left]
  intro x hxP hxU
  rw [antipodalPart, Finset.mem_filter] at hxP
  rw [unpairedPart, Finset.mem_filter] at hxU
  exact hxU.2 hxP.2

theorem unpairedPart_subset {d : ℕ} (X : Finset (Fin d → ℝ)) :
    unpairedPart X ⊆ X :=
  Finset.filter_subset _ X

theorem union_antipodalPart_unpairedPart {d : ℕ} (X : Finset (Fin d → ℝ)) :
    antipodalPart X ∪ unpairedPart X = X := by
  ext x
  simp only [antipodalPart, unpairedPart, Finset.mem_union, Finset.mem_filter]
  by_cases h : -x ∈ X <;> simp [h]

/-- **Antipodal closure of an unpaired `(-1 / 2)`-clique**: if `S ⊆ unpairedPart X` has pairwise
inner products `≥ -1 / 2`, then `antipodalPart X ∪ S ∪ (-S)` is an antipodal kissing configuration
of cardinality `(antipodalPart X).card + 2 * S.card`. -/
theorem antipodal_closure_of_unpaired_clique {d : ℕ} {X S : Finset (Fin d → ℝ)}
    (hX : IsKissingConfiguration d X) (hSU : S ⊆ unpairedPart X)
    (hclique : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → -1 / 2 ≤ euclidDot u v) :
    ∃ Y : Finset (Fin d → ℝ),
      IsKissingConfiguration d Y ∧
      IsAntipodal Y ∧
      Y.card = (antipodalPart X).card + 2 * S.card := by
  let negS : Finset (Fin d → ℝ) := S.image fun u => -u
  let Y : Finset (Fin d → ℝ) := (antipodalPart X ∪ S) ∪ negS
  have hSX : S ⊆ X := fun u hu => (Finset.mem_filter.mp (hSU hu)).1
  have hnot_neg : ∀ u ∈ S, -u ∉ X := fun u hu => (Finset.mem_filter.mp (hSU hu)).2
  have hdisj_PS : Disjoint (antipodalPart X) S :=
    (disjoint_antipodalPart_unpairedPart X).mono_right hSU
  have hdisj_PnegS : Disjoint (antipodalPart X) negS := by
    rw [Finset.disjoint_left]
    intro x hxP hxN
    rcases Finset.mem_image.mp hxN with ⟨u, huS, rfl⟩
    exact hnot_neg u huS (antipodalPart_subset X hxP)
  have hdisj_SnegS : Disjoint S negS := by
    rw [Finset.disjoint_left]
    intro x hxS hxN
    rcases Finset.mem_image.mp hxN with ⟨u, huS, rfl⟩
    exact hnot_neg u huS (hSX hxS)
  have hcard_Y : Y.card = (antipodalPart X).card + 2 * S.card := by
    have hdisj12 : Disjoint (antipodalPart X ∪ S) negS :=
      Finset.disjoint_union_left.mpr ⟨hdisj_PnegS, hdisj_SnegS⟩
    have hinj : Function.Injective (fun u : Fin d → ℝ => -u) := neg_injective
    dsimp [Y, negS]
    rw [Finset.card_union_of_disjoint hdisj12, Finset.card_union_of_disjoint hdisj_PS,
      Finset.card_image_of_injective _ hinj]
    ring
  have hant_Y : IsAntipodal Y := by
    intro x hx
    dsimp [Y, negS] at hx ⊢
    rcases Finset.mem_union.mp hx with hxPS | hxN
    · rcases Finset.mem_union.mp hxPS with hxP | hxS
      · exact Finset.mem_union_left _
          (Finset.mem_union_left _ (isAntipodal_antipodalPart X x hxP))
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hxS)
    · rcases Finset.mem_image.mp hxN with ⟨u, huS, rfl⟩
      rw [neg_neg]
      exact Finset.mem_union_left _ (Finset.mem_union_right _ huS)
  have hunit_Y : ∀ x ∈ Y, euclidDot x x = 1 := by
    intro x hx
    dsimp [Y, negS] at hx
    rcases Finset.mem_union.mp hx with hxPS | hxN
    · rcases Finset.mem_union.mp hxPS with hxP | hxS
      · exact hX.1 x (antipodalPart_subset X hxP)
      · exact hX.1 x (hSX hxS)
    · rcases Finset.mem_image.mp hxN with ⟨u, huS, rfl⟩
      rw [euclidDot_neg_left, euclidDot_neg_right, neg_neg]
      exact hX.1 u (hSX huS)
  have hpair_Y : ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → euclidDot x y ≤ 1 / 2 := by
    intro x hx y hy hne
    dsimp [Y, negS] at hx hy
    have hPS_sub : antipodalPart X ∪ S ⊆ X :=
      Finset.union_subset (antipodalPart_subset X) hSX
    rcases Finset.mem_union.mp hx with hxPS | hxN <;>
    rcases Finset.mem_union.mp hy with hyPS | hyN
    · exact hX.2 x (hPS_sub hxPS) y (hPS_sub hyPS) hne
    · rcases Finset.mem_image.mp hyN with ⟨v, hvS, rfl⟩
      rcases Finset.mem_union.mp hxPS with hxP | hxS
      · have hnxP : -x ∈ antipodalPart X := isAntipodal_antipodalPart X x hxP
        have hnx_ne_v : -x ≠ v := fun hEq =>
          Finset.disjoint_left.mp hdisj_PS hnxP (hEq ▸ hvS)
        have hdot := hX.2 (-x) (antipodalPart_subset X hnxP) v (hSX hvS) hnx_ne_v
        rw [euclidDot_neg_left] at hdot
        rw [euclidDot_neg_right]
        linarith
      · by_cases hxv : x = v
        · subst hxv
          rw [euclidDot_neg_right, hX.1 x (hSX hxS)]
          norm_num
        · have hge := hclique x hxS v hvS hxv
          rw [euclidDot_neg_right]
          linarith
    · rcases Finset.mem_image.mp hxN with ⟨u, huS, rfl⟩
      rcases Finset.mem_union.mp hyPS with hyP | hyS
      · have hnyP : -y ∈ antipodalPart X := isAntipodal_antipodalPart X y hyP
        have hu_ne_ny : u ≠ -y := fun hEq =>
          Finset.disjoint_left.mp hdisj_PS hnyP (hEq ▸ huS)
        have hdot := hX.2 u (hSX huS) (-y) (antipodalPart_subset X hnyP) hu_ne_ny
        rw [euclidDot_neg_right] at hdot
        rw [euclidDot_neg_left]
        linarith
      · by_cases huy : u = y
        · subst huy
          rw [euclidDot_neg_left, hX.1 u (hSX huS)]
          norm_num
        · have hge := hclique u huS y hyS huy
          rw [euclidDot_neg_left]
          linarith
    · rcases Finset.mem_image.mp hxN with ⟨u, huS, rfl⟩
      rcases Finset.mem_image.mp hyN with ⟨v, hvS, rfl⟩
      rw [euclidDot_neg_left, euclidDot_neg_right, neg_neg]
      exact hX.2 u (hSX huS) v (hSX hvS) fun h => hne (congrArg (fun z => -z) h)
  exact ⟨Y, ⟨hunit_Y, hpair_Y⟩, hant_Y, hcard_Y⟩

private lemma exists_pair_of_card_ge_2 {α : Type*} {T : Finset α} (hT : 2 ≤ T.card) :
    ∃ a ∈ T, ∃ b ∈ T, a ≠ b := by
  rcases Finset.card_pos.mp (by omega : 0 < T.card) with ⟨a, ha⟩
  have h1 : 0 < (T.erase a).card := by
    rw [Finset.card_erase_of_mem ha]
    omega
  rcases Finset.card_pos.mp h1 with ⟨b, hb⟩
  exact ⟨a, ha, b, Finset.mem_of_mem_erase hb, (Finset.ne_of_mem_erase hb).symm⟩

private lemma exists_triple_of_card_ge_3 {α : Type*} {T : Finset α} (hT : 3 ≤ T.card) :
    ∃ a ∈ T, ∃ b ∈ T, ∃ c ∈ T, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  rcases Finset.card_pos.mp (by omega : 0 < T.card) with ⟨a, ha⟩
  have h2 : 2 ≤ (T.erase a).card := by
    rw [Finset.card_erase_of_mem ha]
    omega
  rcases exists_pair_of_card_ge_2 h2 with ⟨b, hb, c, hc, hbc⟩
  exact ⟨a, ha, b, Finset.mem_of_mem_erase hb, c, Finset.mem_of_mem_erase hc,
    (Finset.ne_of_mem_erase hb).symm, (Finset.ne_of_mem_erase hc).symm, hbc⟩

/-- Among any `3`-element subset `T` of unit vectors, at least one `2`-element subset `S ⊆ T` has
pairwise inner product `≥ -1 / 2`. -/
theorem exists_pair_ge_neg_half_of_card_ge_3 {d : ℕ} {U : Finset (Fin d → ℝ)}
    (hunit : ∀ u ∈ U, euclidDot u u = 1) (hcard : 3 ≤ U.card) :
    ∃ S : Finset (Fin d → ℝ), S ⊆ U ∧ S.card = 2 ∧
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → -1 / 2 ≤ euclidDot u v := by
  rcases exists_triple_of_card_ge_3 hcard with ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩
  have hpair_set : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → -1 / 2 ≤ euclidDot x y →
      ∃ S : Finset (Fin d → ℝ), S ⊆ U ∧ S.card = 2 ∧
        ∀ u ∈ S, ∀ v ∈ S, u ≠ v → -1 / 2 ≤ euclidDot u v := by
    intro x hx y hy hxy hge
    refine ⟨{x, y}, ?_, Finset.card_pair hxy, ?_⟩
    · intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact hx
      · rw [Finset.mem_singleton.mp hz']; exact hy
    · intro u hu v hv huv
      rcases Finset.mem_insert.mp hu with rfl | hu' <;>
      rcases Finset.mem_insert.mp hv with rfl | hv'
      · exact False.elim (huv rfl)
      · rw [Finset.mem_singleton.mp hv']; exact hge
      · rw [Finset.mem_singleton.mp hu', euclidDot_comm]; exact hge
      · exfalso
        rw [Finset.mem_singleton.mp hu', Finset.mem_singleton.mp hv'] at huv
        exact huv rfl
  by_cases h1 : -1 / 2 ≤ euclidDot a b
  · exact hpair_set a ha b hb hab h1
  · by_cases h2 : -1 / 2 ≤ euclidDot a c
    · exact hpair_set a ha c hc hac h2
    · have h3 : -1 / 2 ≤ euclidDot b c := by
        by_contra h3'
        exact no_obtuse_triangle (hunit a ha) (hunit b hb) (hunit c hc)
          (lt_of_not_ge h1) (lt_of_not_ge h2) (lt_of_not_ge h3')
      exact hpair_set b hb c hc hbc h3

/-- **Unit-vector Ramsey `R(3, 3) = 6` theorem**: among any `6` or more unit vectors `U ⊂ S^(d-1)`,
there exists a `3`-element subset `S ⊆ U` whose pairwise inner products all satisfy
`⟨u, v⟩ ≥ -1 / 2`. -/
theorem exists_triple_ge_neg_half_of_card_ge_6 {d : ℕ} {U : Finset (Fin d → ℝ)}
    (hunit : ∀ u ∈ U, euclidDot u u = 1) (hcard : 6 ≤ U.card) :
    ∃ S : Finset (Fin d → ℝ), S ⊆ U ∧ S.card = 3 ∧
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → -1 / 2 ≤ euclidDot u v := by
  have build_triple : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U,
      x ≠ y → x ≠ z → y ≠ z →
      -1 / 2 ≤ euclidDot x y → -1 / 2 ≤ euclidDot x z → -1 / 2 ≤ euclidDot y z →
      ∃ S : Finset (Fin d → ℝ), S ⊆ U ∧ S.card = 3 ∧
        ∀ u ∈ S, ∀ v ∈ S, u ≠ v → -1 / 2 ≤ euclidDot u v := by
    intro x hx y hy z hz hxy hxz hyz gxy gxz gyz
    let S : Finset (Fin d → ℝ) := insert x {y, z}
    have hx_not : x ∉ ({y, z} : Finset (Fin d → ℝ)) := by
      simp [hxy, hxz]
    refine ⟨S, ?_, ?_, ?_⟩
    · intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · exact hx
      · rcases Finset.mem_insert.mp hw' with rfl | hw''
        · exact hy
        · rw [Finset.mem_singleton.mp hw'']; exact hz
    · dsimp [S]
      rw [Finset.card_insert_of_notMem hx_not, Finset.card_pair hyz]
    · intro u hu v hv huv
      dsimp [S] at hu hv
      rcases Finset.mem_insert.mp hu with rfl | hu1 <;>
      rcases Finset.mem_insert.mp hv with rfl | hv1
      · exact False.elim (huv rfl)
      · rcases Finset.mem_insert.mp hv1 with rfl | hv2
        · exact gxy
        · rw [Finset.mem_singleton.mp hv2]; exact gxz
      · rcases Finset.mem_insert.mp hu1 with rfl | hu2
        · rw [euclidDot_comm]; exact gxy
        · rw [Finset.mem_singleton.mp hu2, euclidDot_comm]; exact gxz
      · rcases Finset.mem_insert.mp hu1 with rfl | hu2 <;>
        rcases Finset.mem_insert.mp hv1 with rfl | hv2
        · exact False.elim (huv rfl)
        · rw [Finset.mem_singleton.mp hv2]; exact gyz
        · rw [Finset.mem_singleton.mp hu2, euclidDot_comm]; exact gyz
        · exfalso
          rw [Finset.mem_singleton.mp hu2, Finset.mem_singleton.mp hv2] at huv
          exact huv rfl
  rcases Finset.card_pos.mp (by omega : 0 < U.card) with ⟨u₀, hu₀⟩
  let R : Finset (Fin d → ℝ) := U.erase u₀
  have hR_card : 5 ≤ R.card := by
    rw [Finset.card_erase_of_mem hu₀]
    omega
  let Bad : Finset (Fin d → ℝ) := R.filter fun v => euclidDot u₀ v < -1 / 2
  let Good : Finset (Fin d → ℝ) := R.filter fun v => ¬ (euclidDot u₀ v < -1 / 2)
  have hsum : Bad.card + Good.card = R.card :=
    Finset.card_filter_add_card_filter_not _
  by_cases hBad : 3 ≤ Bad.card
  · rcases exists_triple_of_card_ge_3 hBad with ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩
    have haU : a ∈ U := Finset.mem_of_mem_erase (Finset.mem_of_mem_filter a ha)
    have hbU : b ∈ U := Finset.mem_of_mem_erase (Finset.mem_of_mem_filter b hb)
    have hcU : c ∈ U := Finset.mem_of_mem_erase (Finset.mem_of_mem_filter c hc)
    have halt : euclidDot u₀ a < -1 / 2 := (Finset.mem_filter.mp ha).2
    have hblt : euclidDot u₀ b < -1 / 2 := (Finset.mem_filter.mp hb).2
    have hclt : euclidDot u₀ c < -1 / 2 := (Finset.mem_filter.mp hc).2
    have gab : -1 / 2 ≤ euclidDot a b := by
      by_contra hlt
      exact no_obtuse_triangle (hunit u₀ hu₀) (hunit a haU) (hunit b hbU)
        halt hblt (lt_of_not_ge hlt)
    have gac : -1 / 2 ≤ euclidDot a c := by
      by_contra hlt
      exact no_obtuse_triangle (hunit u₀ hu₀) (hunit a haU) (hunit c hcU)
        halt hclt (lt_of_not_ge hlt)
    have gbc : -1 / 2 ≤ euclidDot b c := by
      by_contra hlt
      exact no_obtuse_triangle (hunit u₀ hu₀) (hunit b hbU) (hunit c hcU)
        hblt hclt (lt_of_not_ge hlt)
    exact build_triple a haU b hbU c hcU hab hac hbc gab gac gbc
  · have hGood : 3 ≤ Good.card := by omega
    rcases exists_triple_of_card_ge_3 hGood with ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩
    have haR : a ∈ R := Finset.mem_of_mem_filter a ha
    have hbR : b ∈ R := Finset.mem_of_mem_filter b hb
    have hcR : c ∈ R := Finset.mem_of_mem_filter c hc
    have haU : a ∈ U := Finset.mem_of_mem_erase haR
    have hbU : b ∈ U := Finset.mem_of_mem_erase hbR
    have hcU : c ∈ U := Finset.mem_of_mem_erase hcR
    have hu₀a : u₀ ≠ a := (Finset.ne_of_mem_erase haR).symm
    have hu₀b : u₀ ≠ b := (Finset.ne_of_mem_erase hbR).symm
    have hu₀c : u₀ ≠ c := (Finset.ne_of_mem_erase hcR).symm
    have g0a : -1 / 2 ≤ euclidDot u₀ a := le_of_not_gt (Finset.mem_filter.mp ha).2
    have g0b : -1 / 2 ≤ euclidDot u₀ b := le_of_not_gt (Finset.mem_filter.mp hb).2
    have g0c : -1 / 2 ≤ euclidDot u₀ c := le_of_not_gt (Finset.mem_filter.mp hc).2
    by_cases gab : -1 / 2 ≤ euclidDot a b
    · exact build_triple u₀ hu₀ a haU b hbU hu₀a hu₀b hab g0a g0b gab
    · by_cases gac : -1 / 2 ≤ euclidDot a c
      · exact build_triple u₀ hu₀ a haU c hcU hu₀a hu₀c hac g0a g0c gac
      · have gbc : -1 / 2 ≤ euclidDot b c := by
          by_contra hlt
          exact no_obtuse_triangle (hunit a haU) (hunit b hbU) (hunit c hcU)
            (lt_of_not_ge gab) (lt_of_not_ge gac) (lt_of_not_ge hlt)
        exact build_triple u₀ hu₀ b hbU c hcU hu₀b hu₀c hbc g0b g0c gbc

theorem even_card_antipodalPart {d : ℕ} {X : Finset (Fin d → ℝ)}
    (hX : IsKissingConfiguration d X) :
    ∃ k : ℕ, (antipodalPart X).card = 2 * k := by
  rcases exists_projectiveHalfCode_of_antipodal
    (hX.subset (antipodalPart_subset X)) (isAntipodal_antipodalPart X) with ⟨L, _, hcard⟩
  exact ⟨L.card, hcard⟩

/-- **Elementary cover-free `N ≥ 41` pair cap in `ℝ⁵` (`|antipodalPart X| ≤ 36`, `≤ 18` pairs)**
via pigeonhole (`no_obtuse_triangle`) and `antipodal_kissing_dim5_card_le_40` (cf. Nishiwaki,
`doi:10.5281/zenodo.24638988`, Nov 2026, who further proves `≤ 34` / `≤ 17` pairs at `N = 41`
via explicit cover enumeration). -/
theorem kissing_dim5_card_41_antipodalPart_le_36 {X : Finset (Fin 5 → ℝ)}
    (hX : IsKissingConfiguration 5 X) (hcard : 41 ≤ X.card) :
    (antipodalPart X).card ≤ 36 := by
  by_contra hgt
  rcases even_card_antipodalPart hX with ⟨k, hk⟩
  have hpart := card_antipodalPart_add_unpairedPart X
  have hp_le40 : (antipodalPart X).card ≤ 40 :=
    antipodal_kissing_dim5_card_le_40
      (hX.subset (antipodalPart_subset X)) (isAntipodal_antipodalPart X)
  by_cases hk19 : k = 19
  · have hp38 : (antipodalPart X).card = 38 := by omega
    have hu3 : 3 ≤ (unpairedPart X).card := by omega
    rcases exists_pair_ge_neg_half_of_card_ge_3
      (fun u hu => hX.1 u (unpairedPart_subset X hu)) hu3 with ⟨S, hSU, hScard, hcl⟩
    rcases antipodal_closure_of_unpaired_clique hX hSU hcl with ⟨Y, hY, hantY, hYcard⟩
    have hY40 := antipodal_kissing_dim5_card_le_40 hY hantY
    omega
  · have hp40 : (antipodalPart X).card = 40 := by omega
    have hu1 : 0 < (unpairedPart X).card := by omega
    rcases Finset.card_pos.mp hu1 with ⟨u₀, hu₀⟩
    rcases antipodal_closure_of_unpaired_clique hX (Finset.singleton_subset_iff.mpr hu₀)
      (fun u hu v hv hne => by
        rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv] at hne
        exact False.elim (hne rfl)) with ⟨Y, hY, hantY, hYcard⟩
    have hY40 := antipodal_kissing_dim5_card_le_40 hY hantY
    rw [Finset.card_singleton] at hYcard
    omega

/-- **Elementary cover-free `N ≥ 42` pair cap in `ℝ⁵` (`|antipodalPart X| ≤ 34`, `≤ 17` pairs)**
via unit-vector Ramsey `R(3, 3) = 6` and `antipodal_kissing_dim5_card_le_40` (without cover data;
cf. Nishiwaki, `doi:10.5281/zenodo.24638988`, Nov 2026 for `N = 41`). -/
theorem kissing_dim5_card_42_antipodalPart_le_34 {X : Finset (Fin 5 → ℝ)}
    (hX : IsKissingConfiguration 5 X) (hcard : 42 ≤ X.card) :
    (antipodalPart X).card ≤ 34 := by
  have hp36 : (antipodalPart X).card ≤ 36 :=
    kissing_dim5_card_41_antipodalPart_le_36 hX (by omega)
  by_contra hgt
  rcases even_card_antipodalPart hX with ⟨k, hk⟩
  have hp_eq36 : (antipodalPart X).card = 36 := by omega
  have hpart := card_antipodalPart_add_unpairedPart X
  have hu6 : 6 ≤ (unpairedPart X).card := by omega
  rcases exists_triple_ge_neg_half_of_card_ge_6
    (fun u hu => hX.1 u (unpairedPart_subset X hu)) hu6 with ⟨S, hSU, hScard, hcl⟩
  rcases antipodal_closure_of_unpaired_clique hX hSU hcl with ⟨Y, hY, hantY, hYcard⟩
  have hY40 := antipodal_kissing_dim5_card_le_40 hY hantY
  omega

/-! ### 2. Closed-Form Degree-5 2-Typed Schur-Complement Master Pair-Cap Theorem -/

/-- Degree-3 Gegenbauer coefficient `q₃(d, α)` in the degree-5 odd-harmonic envelope. -/
def typedOddCoeff3 (d : ℕ) (α : ℝ) : ℝ :=
  (2 * ((2 * α - 1) / 8) + α ^ 2 - α) + 10 / ((d : ℝ) + 6)

/-- Degree-1 Gegenbauer coefficient `q₁(d, α)` in the degree-5 odd-harmonic envelope. -/
def typedOddCoeff1 (d : ℕ) (α : ℝ) : ℝ :=
  (((2 * α - 1) / 8) ^ 2 - α * ((2 * α - 1) / 8)) -
    15 / (((d : ℝ) + 4) * ((d : ℝ) + 6)) +
    (3 / ((d : ℝ) + 2)) * typedOddCoeff3 d α

/-- Constant term `c₀(α) = (2α - 1)² / (64 (4α - 1))` of the degree-5 odd-harmonic envelope. -/
def typedOddConst (α : ℝ) : ℝ :=
  (2 * α - 1) ^ 2 / (64 * (4 * α - 1))

/-- Diagonal value `f_{UU, α}(1) = (10α + 7)² / (64 (4α - 1))` of the degree-5 envelope. -/
def typedDiagVal (α : ℝ) : ℝ :=
  (10 * α + 7) ^ 2 / (64 * (4 * α - 1))

private lemma typed_degree5_poly_identity (d : ℕ) {α : ℝ} (hα : 1 / 2 < α) (t : ℝ) :
    (t ^ 4 - (1 / 4) * t ^ 2) +
      (2 / (4 * α - 1)) *
        ((t ^ 5 - (10 / ((d : ℝ) + 6)) * t ^ 3 +
            (15 / (((d : ℝ) + 4) * ((d : ℝ) + 6))) * t) +
          typedOddCoeff3 d α * (t ^ 3 - (3 / ((d : ℝ) + 2)) * t) +
          typedOddCoeff1 d α * t) =
      (2 / (4 * α - 1)) * (t - 1 / 2) * (t ^ 2 + α * t + (2 * α - 1) / 8) ^ 2 +
        typedOddConst α := by
  have hd2 : (d : ℝ) + 2 ≠ 0 := by positivity
  have hd4 : (d : ℝ) + 4 ≠ 0 := by positivity
  have hd6 : (d : ℝ) + 6 ≠ 0 := by positivity
  have h4α : 4 * α - 1 ≠ 0 := by linarith
  unfold typedOddCoeff1 typedOddCoeff3 typedOddConst
  field_simp [hd2, hd4, hd6, h4α]
  ring

private lemma antipodalPart_even_row_le {d : ℕ} {X : Finset (Fin d → ℝ)}
    (hX : IsKissingConfiguration d X) {x : Fin d → ℝ} (hx : x ∈ antipodalPart X) :
    (∑ y ∈ antipodalPart X, ((euclidDot x y) ^ 4 - (1 / 4) * (euclidDot x y) ^ 2)) ≤ 3 / 2 := by
  have hxX : x ∈ X := antipodalPart_subset X hx
  have hnx : -x ∈ antipodalPart X := isAntipodal_antipodalPart X x hx
  have hne_neg : -x ≠ x := by
    intro hEq
    have h1 : euclidDot x x = 1 := hX.1 x hxX
    have h2 : euclidDot (-x) x = 1 := by rw [hEq]; exact h1
    rw [euclidDot_neg_left] at h2
    linarith
  rw [← Finset.add_sum_erase (antipodalPart X) _ hx]
  have hnx_er : -x ∈ (antipodalPart X).erase x := Finset.mem_erase.mpr ⟨hne_neg, hnx⟩
  rw [← Finset.add_sum_erase _ _ hnx_er]
  have hself : (euclidDot x x) ^ 4 - (1 / 4) * (euclidDot x x) ^ 2 = 3 / 4 := by
    rw [hX.1 x hxX]; norm_num
  have hanti : (euclidDot x (-x)) ^ 4 - (1 / 4) * (euclidDot x (-x)) ^ 2 = 3 / 4 := by
    rw [euclidDot_neg_right, hX.1 x hxX]; norm_num
  have hrest : (∑ y ∈ ((antipodalPart X).erase x).erase (-x),
      ((euclidDot x y) ^ 4 - (1 / 4) * (euclidDot x y) ^ 2)) ≤ 0 := by
    refine Finset.sum_nonpos fun y hy => ?_
    have hy_ne_nx : y ≠ -x := (Finset.mem_erase.mp hy).1
    have hy_er1 : y ∈ (antipodalPart X).erase x := (Finset.mem_erase.mp hy).2
    have hy_ne_x : y ≠ x := (Finset.mem_erase.mp hy_er1).1
    have hyP : y ∈ antipodalPart X := (Finset.mem_erase.mp hy_er1).2
    have habs := abs_euclidDot_le_half_of_mem_antipodalPart hX hx (antipodalPart_subset X hyP)
      hy_ne_x hy_ne_nx
    have hsq : (euclidDot x y) ^ 2 ≤ 1 / 4 := by
      nlinarith [sq_abs (euclidDot x y), abs_nonneg (euclidDot x y)]
    have hfac : (euclidDot x y) ^ 4 - (1 / 4) * (euclidDot x y) ^ 2 =
        (euclidDot x y) ^ 2 * ((euclidDot x y) ^ 2 - 1 / 4) := by ring
    rw [hfac]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith)
  linarith

private lemma sum_union_sq {α : Type*} [DecidableEq α] {P U : Finset α} (hdisj : Disjoint P U)
    (w : α → ℝ) (f : α → α → ℝ) :
    (∑ x ∈ P ∪ U, ∑ y ∈ P ∪ U, w x * w y * f x y) =
      (∑ x ∈ P, ∑ y ∈ P, w x * w y * f x y) +
      (∑ x ∈ P, ∑ y ∈ U, w x * w y * f x y) +
      (∑ x ∈ U, ∑ y ∈ P, w x * w y * f x y) +
      (∑ x ∈ U, ∑ y ∈ U, w x * w y * f x y) := by
  rw [Finset.sum_union hdisj]
  simp_rw [Finset.sum_union hdisj, Finset.sum_add_distrib]
  ring

private lemma schur_opt_identity (Pmax p u : ℝ)
    (hPmax : Pmax ≠ 0) (hgap : 2 * Pmax - p ≠ 0) :
    (3 / (4 * Pmax)) * ((p * (u / (2 * Pmax - p)) + u) ^ 2) -
      (3 / 2) * p * ((u / (2 * Pmax - p)) ^ 2) =
      (3 * (u ^ 2)) / (2 * (2 * Pmax - p)) := by
  generalize hg : 2 * Pmax - p = g at hgap ⊢
  have hp : p = 2 * Pmax - g := by linarith
  rw [hp]
  field_simp [hPmax, hgap]
  ring

/-- **Closed-form degree-5 2-typed Schur-complement master pair-cap theorem (`5 ≤ d ≤ 9`)**:
for any kissing configuration `X ⊂ S^(d-1)` and any parameter `α > 1 / 2` such that
`typedOddCoeff3 d α ≥ 0` and `typedOddCoeff1 d α ≥ 0`, writing
`Pmax = 3 d (d + 2) / (10 - d)` yields the exact division-free obstruction connecting
`|antipodalPart X|` and `|unpairedPart X|`. -/
theorem typed_degree5_master_pair_cap {d : ℕ} (hd5 : 5 ≤ d) (hd9 : d ≤ 9)
    {X : Finset (Fin d → ℝ)} (hX : IsKissingConfiguration d X)
    {α : ℝ} (hα : 1 / 2 < α)
    (hq3 : 0 ≤ typedOddCoeff3 d α) (hq1 : 0 ≤ typedOddCoeff1 d α) :
    let Pmax : ℝ := (3 * (d : ℝ) * ((d : ℝ) + 2)) / (10 - (d : ℝ))
    (3 - 2 * (2 * Pmax - ((antipodalPart X).card : ℝ)) * typedOddConst α) *
      ((unpairedPart X).card : ℝ) ≤
      2 * (2 * Pmax - ((antipodalPart X).card : ℝ)) * typedDiagVal α := by
  intro Pmax
  let P : Finset (Fin d → ℝ) := antipodalPart X
  let U : Finset (Fin d → ℝ) := unpairedPart X
  have hd1 : 1 ≤ d := by omega
  have hd9_real : (d : ℝ) ≤ 9 := Nat.cast_le.mpr hd9
  have hd5_real : (5 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd5
  have h10d_pos : (0 : ℝ) < 10 - (d : ℝ) := by linarith
  have hPmax_pos : 0 < Pmax := by dsimp [Pmax]; positivity
  -- First establish the parametric quadratic inequality for every wP ≥ 0:
  have hquad : ∀ wP : ℝ, 0 ≤ wP →
      (3 / (4 * Pmax)) * (((P.card : ℝ) * wP + (U.card : ℝ)) ^ 2) ≤
        (3 / 2) * (P.card : ℝ) * wP ^ 2 +
          (U.card : ℝ) * typedDiagVal α +
          ((U.card : ℝ) ^ 2) * typedOddConst α := by
    intro wP hwP
    let w : (Fin d → ℝ) → ℝ := fun x => if x ∈ P then wP else 1

    have hw_on_P : ∀ x ∈ P, w x = wP := by
      intro x hx; dsimp [w]; simp [hx]
    have hw_on_U : ∀ x ∈ U, w x = 1 := by
      intro x hx
      have hnot : x ∉ P := Finset.disjoint_right.mp (disjoint_antipodalPart_unpairedPart X) hx
      dsimp [w]; simp [hnot]
    have hdisj : Disjoint P U := disjoint_antipodalPart_unpairedPart X
    have hunion : P ∪ U = X := union_antipodalPart_unpairedPart X
    have hw_sum : (∑ x ∈ X, w x) = (P.card : ℝ) * wP + (U.card : ℝ) := by
      rw [← hunion, Finset.sum_union hdisj,
        Finset.sum_congr rfl hw_on_P, Finset.sum_congr rfl hw_on_U,
        Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one]
    -- 1. Even harmonic lower bound on X:
    have hP4 := weighted_sum_P4_nonneg X w id hX.1
    have hP2 := weighted_sum_P2_nonneg hd1 X w id hX.1
    simp only [id_eq] at hP4 hP2
    have hc2_nn : 0 ≤ 6 / ((d : ℝ) + 4) - 1 / 4 := by
      have hle : (1 / 4 : ℝ) ≤ 6 / ((d : ℝ) + 4) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      linarith
    have heven_lb : (3 / (4 * Pmax)) * (((P.card : ℝ) * wP + (U.card : ℝ)) ^ 2) ≤
        ∑ x ∈ X, ∑ y ∈ X, w x * w y *
          ((euclidDot x y) ^ 4 - (1 / 4) * (euclidDot x y) ^ 2) := by
      have hpt : ∀ x y : Fin d → ℝ,
          w x * w y * ((euclidDot x y) ^ 4 - (1 / 4) * (euclidDot x y) ^ 2) =
          w x * w y * ((euclidDot x y) ^ 4 - (6 / ((d : ℝ) + 4)) * (euclidDot x y) ^ 2 +
            3 / (((d : ℝ) + 2) * ((d : ℝ) + 4))) +
          (6 / ((d : ℝ) + 4) - 1 / 4) *
            (w x * w y * ((euclidDot x y) ^ 2 - 1 / (d : ℝ))) +
          (3 / (4 * Pmax)) * (w x * w y) := by
        intro x y
        dsimp [Pmax]
        have hd0 : (d : ℝ) ≠ 0 := by positivity
        have hd2 : (d : ℝ) + 2 ≠ 0 := by positivity
        have hd4 : (d : ℝ) + 4 ≠ 0 := by positivity
        have h10 : (10 : ℝ) - (d : ℝ) ≠ 0 := ne_of_gt h10d_pos
        field_simp [hd0, hd2, hd4, h10]
        ring
      have hsum_w2 : (∑ x ∈ X, ∑ y ∈ X, (3 / (4 * Pmax)) * (w x * w y)) =
          (3 / (4 * Pmax)) * (((P.card : ℝ) * wP + (U.card : ℝ)) ^ 2) := by
        simp_rw [← Finset.mul_sum]
        have hwx : (∑ x ∈ X, w x * (∑ y ∈ X, w y)) = (∑ x ∈ X, w x) ^ 2 := by
          rw [← Finset.sum_mul, sq]
        rw [hwx, hw_sum]
      have hsum_split :
          (∑ x ∈ X, ∑ y ∈ X, w x * w y *
            ((euclidDot x y) ^ 4 - (1 / 4) * (euclidDot x y) ^ 2)) =
          (∑ x ∈ X, ∑ y ∈ X, w x * w y *
            ((euclidDot x y) ^ 4 - (6 / ((d : ℝ) + 4)) * (euclidDot x y) ^ 2 +
              3 / (((d : ℝ) + 2) * ((d : ℝ) + 4)))) +
          (6 / ((d : ℝ) + 4) - 1 / 4) *
            (∑ x ∈ X, ∑ y ∈ X, w x * w y * ((euclidDot x y) ^ 2 - 1 / (d : ℝ))) +
          (∑ x ∈ X, ∑ y ∈ X, (3 / (4 * Pmax)) * (w x * w y)) := by
        simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hsum_split, hsum_w2]
      have h2nn : 0 ≤ (6 / ((d : ℝ) + 4) - 1 / 4) *
          (∑ x ∈ X, ∑ y ∈ X, w x * w y * ((euclidDot x y) ^ 2 - 1 / (d : ℝ))) :=
        mul_nonneg hc2_nn hP2
      linarith
    -- 2. Split X = P ∪ U on the even double sum:
    have hPP_le : (∑ x ∈ P, ∑ y ∈ P, w x * w y *
        ((euclidDot x y) ^ 4 - (1 / 4) * (euclidDot x y) ^ 2)) ≤
        (3 / 2) * (P.card : ℝ) * wP ^ 2 := by
      have h1 : ∀ x ∈ P,
          (∑ y ∈ P, w x * w y * ((euclidDot x y) ^ 4 - (1 / 4) * (euclidDot x y) ^ 2)) ≤
            wP ^ 2 * (3 / 2) := by
        intro x hx
        have hinner : (∑ y ∈ P, w x * w y *
            ((euclidDot x y) ^ 4 - (1 / 4) * (euclidDot x y) ^ 2)) =
            wP ^ 2 * (∑ y ∈ P, ((euclidDot x y) ^ 4 - (1 / 4) * (euclidDot x y) ^ 2)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y hy => ?_
          rw [hw_on_P x hx, hw_on_P y hy]
          ring
        rw [hinner]
        exact mul_le_mul_of_nonneg_left (antipodalPart_even_row_le hX hx) (sq_nonneg wP)
      calc
        (∑ x ∈ P, ∑ y ∈ P, w x * w y *
            ((euclidDot x y) ^ 4 - (1 / 4) * (euclidDot x y) ^ 2))
            ≤ ∑ _x ∈ P, wP ^ 2 * (3 / 2) := Finset.sum_le_sum h1
        _ = (3 / 2) * (P.card : ℝ) * wP ^ 2 := by
              rw [Finset.sum_const, nsmul_eq_mul]; ring
    have hcross_nonpos : ∀ x ∈ P, ∀ y ∈ U,
        (euclidDot x y) ^ 4 - (1 / 4) * (euclidDot x y) ^ 2 ≤ 0 := by
      intro x hxP y hyU
      have hy_ne_x : y ≠ x := fun hEq => Finset.disjoint_right.mp hdisj hyU (hEq ▸ hxP)
      have hy_ne_nx : y ≠ -x := fun hEq =>
        Finset.disjoint_right.mp hdisj hyU (hEq ▸ isAntipodal_antipodalPart X x hxP)
      have habs := abs_euclidDot_le_half_of_mem_antipodalPart hX hxP
        (unpairedPart_subset X hyU) hy_ne_x hy_ne_nx
      have hsq : (euclidDot x y) ^ 2 ≤ 1 / 4 := by
        nlinarith [sq_abs (euclidDot x y), abs_nonneg (euclidDot x y)]
      have hfac : (euclidDot x y) ^ 4 - (1 / 4) * (euclidDot x y) ^ 2 =
          (euclidDot x y) ^ 2 * ((euclidDot x y) ^ 2 - 1 / 4) := by ring
      rw [hfac]
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith)
    have hPU_le : (∑ x ∈ P, ∑ y ∈ U, w x * w y *
        ((euclidDot x y) ^ 4 - (1 / 4) * (euclidDot x y) ^ 2)) ≤ 0 := by
      refine Finset.sum_nonpos fun x hxP => Finset.sum_nonpos fun y hyU => ?_
      rw [hw_on_P x hxP, hw_on_U y hyU, mul_one]
      exact mul_nonpos_of_nonneg_of_nonpos hwP (hcross_nonpos x hxP y hyU)
    have hUP_le : (∑ x ∈ U, ∑ y ∈ P, w x * w y *
        ((euclidDot x y) ^ 4 - (1 / 4) * (euclidDot x y) ^ 2)) ≤ 0 := by
      refine Finset.sum_nonpos fun y hyU => Finset.sum_nonpos fun x hxP => ?_
      rw [hw_on_U y hyU, hw_on_P x hxP, one_mul, euclidDot_comm]
      exact mul_nonpos_of_nonneg_of_nonpos hwP (hcross_nonpos x hxP y hyU)
    have hUU_eq : (∑ x ∈ U, ∑ y ∈ U, w x * w y *
        ((euclidDot x y) ^ 4 - (1 / 4) * (euclidDot x y) ^ 2)) =
        ∑ x ∈ U, ∑ y ∈ U, ((euclidDot x y) ^ 4 - (1 / 4) * (euclidDot x y) ^ 2) := by
      refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
      rw [hw_on_U x hx, hw_on_U y hy, one_mul, one_mul]
    have heven_ub : (∑ x ∈ X, ∑ y ∈ X, w x * w y *
        ((euclidDot x y) ^ 4 - (1 / 4) * (euclidDot x y) ^ 2)) ≤
        (3 / 2) * (P.card : ℝ) * wP ^ 2 +
          ∑ x ∈ U, ∑ y ∈ U, ((euclidDot x y) ^ 4 - (1 / 4) * (euclidDot x y) ^ 2) := by
      rw [← hunion, sum_union_sq hdisj, hUU_eq]
      linarith
    -- 3. Odd harmonic PSD inequality on U:
    have hU_unit : ∀ u ∈ U, euclidDot u u = 1 := fun u hu => hX.1 u (unpairedPart_subset X hu)
    have hP5 := weighted_sum_P5_nonneg U (fun _ => (1 : ℝ)) id hU_unit
    have hP3 := weighted_sum_P3_nonneg U (fun _ => (1 : ℝ)) id hU_unit
    have hP1 := weighted_sum_P1_nonneg U (fun _ => (1 : ℝ)) id
    simp only [one_mul, id_eq] at hP5 hP3 hP1
    have hscale_pos : 0 < 2 / (4 * α - 1) := by
      have : 0 < 4 * α - 1 := by linarith
      positivity
    have hodd_nn : 0 ≤ (2 / (4 * α - 1)) *
        (∑ x ∈ U, ∑ y ∈ U,
          (((euclidDot x y) ^ 5 - (10 / ((d : ℝ) + 6)) * (euclidDot x y) ^ 3 +
              (15 / (((d : ℝ) + 4) * ((d : ℝ) + 6))) * euclidDot x y) +
            typedOddCoeff3 d α * ((euclidDot x y) ^ 3 - (3 / ((d : ℝ) + 2)) * euclidDot x y) +
            typedOddCoeff1 d α * euclidDot x y)) := by
      have hsum_odd :
          (∑ x ∈ U, ∑ y ∈ U,
            (((euclidDot x y) ^ 5 - (10 / ((d : ℝ) + 6)) * (euclidDot x y) ^ 3 +
                (15 / (((d : ℝ) + 4) * ((d : ℝ) + 6))) * euclidDot x y) +
              typedOddCoeff3 d α * ((euclidDot x y) ^ 3 - (3 / ((d : ℝ) + 2)) * euclidDot x y) +
              typedOddCoeff1 d α * euclidDot x y)) =
          (∑ x ∈ U, ∑ y ∈ U,
            ((euclidDot x y) ^ 5 - (10 / ((d : ℝ) + 6)) * (euclidDot x y) ^ 3 +
              (15 / (((d : ℝ) + 4) * ((d : ℝ) + 6))) * euclidDot x y)) +
          typedOddCoeff3 d α *
            (∑ x ∈ U, ∑ y ∈ U, ((euclidDot x y) ^ 3 - (3 / ((d : ℝ) + 2)) * euclidDot x y)) +
          typedOddCoeff1 d α * (∑ x ∈ U, ∑ y ∈ U, euclidDot x y) := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hsum_odd]
      exact mul_nonneg (le_of_lt hscale_pos)
        (add_nonneg (add_nonneg hP5 (mul_nonneg hq3 hP3)) (mul_nonneg hq1 hP1))
    -- 4. Combine even + odd on U × U via typed_degree5_poly_identity:
    have hUU_comb :
        (∑ x ∈ U, ∑ y ∈ U, ((euclidDot x y) ^ 4 - (1 / 4) * (euclidDot x y) ^ 2)) +
        (2 / (4 * α - 1)) *
          (∑ x ∈ U, ∑ y ∈ U,
            (((euclidDot x y) ^ 5 - (10 / ((d : ℝ) + 6)) * (euclidDot x y) ^ 3 +
                (15 / (((d : ℝ) + 4) * ((d : ℝ) + 6))) * euclidDot x y) +
              typedOddCoeff3 d α * ((euclidDot x y) ^ 3 - (3 / ((d : ℝ) + 2)) * euclidDot x y) +
              typedOddCoeff1 d α * euclidDot x y)) ≤
        (U.card : ℝ) * typedDiagVal α + ((U.card : ℝ) ^ 2) * typedOddConst α := by
      rw [Finset.mul_sum]
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib,
        typed_degree5_poly_identity d hα]
      simp_rw [Finset.sum_add_distrib]
      have hconst_U : (∑ _x ∈ U, ∑ _y ∈ U, typedOddConst α) =
          ((U.card : ℝ) ^ 2) * typedOddConst α := by
        simp only [Finset.sum_const, nsmul_eq_mul]; ring
      rw [hconst_U]
      have hf_le : (∑ x ∈ U, ∑ y ∈ U,
          (2 / (4 * α - 1)) * (euclidDot x y - 1 / 2) *
            ((euclidDot x y) ^ 2 + α * euclidDot x y + (2 * α - 1) / 8) ^ 2) ≤
          (U.card : ℝ) * typedDiagVal α := by
        have hrow : ∀ x ∈ U,
            (∑ y ∈ U,
              (2 / (4 * α - 1)) * (euclidDot x y - 1 / 2) *
                ((euclidDot x y) ^ 2 + α * euclidDot x y + (2 * α - 1) / 8) ^ 2) ≤
              typedDiagVal α := by
          intro x hx
          rw [← Finset.add_sum_erase U _ hx]
          have hdiag_val : (2 / (4 * α - 1)) * (euclidDot x x - 1 / 2) *
              ((euclidDot x x) ^ 2 + α * euclidDot x x + (2 * α - 1) / 8) ^ 2 =
              typedDiagVal α := by
            rw [hU_unit x hx]
            unfold typedDiagVal
            have h4α : 4 * α - 1 ≠ 0 := by linarith
            field_simp [h4α]
            ring
          have hoff_nonpos : (∑ y ∈ U.erase x,
              (2 / (4 * α - 1)) * (euclidDot x y - 1 / 2) *
                ((euclidDot x y) ^ 2 + α * euclidDot x y + (2 * α - 1) / 8) ^ 2) ≤ 0 := by
            refine Finset.sum_nonpos fun y hy => ?_
            have hne : x ≠ y := (Finset.ne_of_mem_erase hy).symm
            have hyX : y ∈ X := unpairedPart_subset X (Finset.mem_of_mem_erase hy)
            have hxy : euclidDot x y ≤ 1 / 2 := hX.2 x (unpairedPart_subset X hx) y hyX hne
            have h1 : (2 / (4 * α - 1)) * (euclidDot x y - 1 / 2) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (le_of_lt hscale_pos) (by linarith)
            exact mul_nonpos_of_nonpos_of_nonneg h1 (sq_nonneg _)
          linarith
        calc
          (∑ x ∈ U, ∑ y ∈ U,
              (2 / (4 * α - 1)) * (euclidDot x y - 1 / 2) *
                ((euclidDot x y) ^ 2 + α * euclidDot x y + (2 * α - 1) / 8) ^ 2)
              ≤ ∑ _x ∈ U, typedDiagVal α := Finset.sum_le_sum hrow
          _ = (U.card : ℝ) * typedDiagVal α := by
                rw [Finset.sum_const, nsmul_eq_mul]
      linarith
    linarith
  -- Now optimize wP ≥ 0 to obtain the division-free master inequality:
  have hP_top : (P.card : ℝ) ≤ 2 * Pmax := by
    rcases exists_projectiveHalfCode_of_antipodal
      (hX.subset (antipodalPart_subset X)) (isAntipodal_antipodalPart X) with ⟨L, hL, hPcard⟩
    have hb := projectiveHalfCode_card_bound hd5 hd9 hL
    have hb_real : (L.card : ℝ) * (10 - (d : ℝ)) ≤ 3 * (d : ℝ) * ((d : ℝ) + 2) := by
      have hc : ((L.card * (10 - d) : ℕ) : ℝ) ≤ ((3 * d * (d + 2) : ℕ) : ℝ) :=
        Nat.cast_le.mpr hb
      push_cast [Nat.cast_sub (by omega : d ≤ 10)] at hc
      exact hc
    have hL_le : (L.card : ℝ) ≤ Pmax := by
      dsimp [Pmax]
      rwa [le_div_iff₀ h10d_pos]
    have hP_cast : (P.card : ℝ) = 2 * (L.card : ℝ) := by exact_mod_cast hPcard
    linarith
  by_cases hU0 : U.card = 0
  · rw [hU0, Nat.cast_zero, mul_zero]
    have hf1_nn : 0 ≤ typedDiagVal α := by
      unfold typedDiagVal
      have : 0 < 4 * α - 1 := by linarith
      positivity
    exact mul_nonneg (by linarith) hf1_nn
  · have hU_pos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hU0)
    by_cases hP_eq : (P.card : ℝ) = 2 * Pmax
    · -- Boundary case |P| = 2 * Pmax: wP² cancels identically, letting wP be large refutes U.card > 0!
      let B_rhs : ℝ := (U.card : ℝ) * typedDiagVal α + ((U.card : ℝ) ^ 2) * typedOddConst α
      have hB_nn : 0 ≤ B_rhs := by
        dsimp [B_rhs]
        have : 0 < 4 * α - 1 := by linarith
        have hf : 0 ≤ typedDiagVal α := by unfold typedDiagVal; positivity
        have hc : 0 ≤ typedOddConst α := by unfold typedOddConst; positivity
        positivity
      let wP₀ : ℝ := B_rhs / (U.card : ℝ) + 1
      have hwP₀_nn : 0 ≤ wP₀ := by dsimp [wP₀]; positivity
      have hq := hquad wP₀ hwP₀_nn
      rw [hP_eq] at hq
      have hPmax_ne : Pmax ≠ 0 := ne_of_gt hPmax_pos
      have hsimp : (3 / (4 * Pmax)) * ((2 * Pmax * wP₀ + (U.card : ℝ)) ^ 2) -
          (3 / 2) * (2 * Pmax) * wP₀ ^ 2 =
          3 * (U.card : ℝ) * wP₀ + (3 / (4 * Pmax)) * ((U.card : ℝ) ^ 2) := by
        field_simp [hPmax_ne]
        ring
      have h3w : 3 * (U.card : ℝ) * wP₀ ≤ B_rhs := by
        have hsq_u : 0 ≤ (3 / (4 * Pmax)) * ((U.card : ℝ) ^ 2) := by positivity
        dsimp [B_rhs] at hq ⊢
        linarith
      have hU_ne : (U.card : ℝ) ≠ 0 := ne_of_gt hU_pos
      have hw_val : (U.card : ℝ) * wP₀ = B_rhs + (U.card : ℝ) := by
        dsimp [wP₀]
        field_simp [hU_ne]
      exfalso
      nlinarith
    · -- Generic case |P| < 2 * Pmax: plug in exact Schur-complement maximizer wP_*
      have hgap_pos : 0 < 2 * Pmax - (P.card : ℝ) := sub_pos.mpr (lt_of_le_of_ne hP_top hP_eq)
      let wP_star : ℝ := (U.card : ℝ) / (2 * Pmax - (P.card : ℝ))
      have hwP_nn : 0 ≤ wP_star := div_nonneg (le_of_lt hU_pos) (le_of_lt hgap_pos)
      have hq := hquad wP_star hwP_nn
      have hschur := schur_opt_identity Pmax (P.card : ℝ) (U.card : ℝ)
        (ne_of_gt hPmax_pos) (ne_of_gt hgap_pos)
      have hle1 : (3 * ((U.card : ℝ) ^ 2)) / (2 * (2 * Pmax - (P.card : ℝ))) ≤
          (U.card : ℝ) * typedDiagVal α + ((U.card : ℝ) ^ 2) * typedOddConst α := by
        linarith
      rw [div_le_iff₀ (by positivity)] at hle1
      nlinarith

/-! ### 3. Concrete Above-Record Pair-Cap Theorems Across `d ∈ {5, 6, 7}` -/

private lemma pair_cap_of_typed_degree5 {d N k_cap : ℕ} (hd5 : 5 ≤ d) (hd9 : d ≤ 9)
    {X : Finset (Fin d → ℝ)} (hX : IsKissingConfiguration d X) (hN : N ≤ X.card)
    {α : ℝ} (hα : 1 / 2 < α)
    (hq3 : 0 ≤ typedOddCoeff3 d α) (hq1 : 0 ≤ typedOddCoeff1 d α)
    (hgap1 : 2 * ((k_cap : ℝ) + 1) < (6 * (d : ℝ) * ((d : ℝ) + 2)) / (10 - (d : ℝ)))
    (hN_top : (6 * (d : ℝ) * ((d : ℝ) + 2)) / (10 - (d : ℝ)) < (N : ℝ))
    (hpos_c : 0 < 3 - 2 * ((6 * (d : ℝ) * ((d : ℝ) + 2)) / (10 - (d : ℝ)) -
        2 * ((k_cap : ℝ) + 1)) * typedOddConst α)
    (hviol : 2 * ((6 * (d : ℝ) * ((d : ℝ) + 2)) / (10 - (d : ℝ)) -
        2 * ((k_cap : ℝ) + 1)) * typedDiagVal α <
      (3 - 2 * ((6 * (d : ℝ) * ((d : ℝ) + 2)) / (10 - (d : ℝ)) -
          2 * ((k_cap : ℝ) + 1)) * typedOddConst α) *
        ((N : ℝ) - 2 * ((k_cap : ℝ) + 1))) :
    (antipodalPart X).card ≤ 2 * k_cap := by
  by_contra hgt
  rcases even_card_antipodalPart hX with ⟨k, hk⟩
  have hk_ge : k_cap + 1 ≤ k := by omega
  have hp_ge : 2 * ((k_cap : ℝ) + 1) ≤ ((antipodalPart X).card : ℝ) := by
    have : 2 * (k_cap + 1) ≤ (antipodalPart X).card := by omega
    exact_mod_cast this
  have h10d_pos : (0 : ℝ) < 10 - (d : ℝ) := by
    have : (d : ℝ) ≤ 9 := Nat.cast_le.mpr hd9
    linarith
  let p_top : ℝ := (6 * (d : ℝ) * ((d : ℝ) + 2)) / (10 - (d : ℝ))
  let p₁ : ℝ := 2 * ((k_cap : ℝ) + 1)
  let p : ℝ := ((antipodalPart X).card : ℝ)
  let u : ℝ := ((unpairedPart X).card : ℝ)
  have hp_le : p ≤ p_top := by
    rcases exists_projectiveHalfCode_of_antipodal
      (hX.subset (antipodalPart_subset X)) (isAntipodal_antipodalPart X) with ⟨L, hL, hPcard⟩
    have hb := projectiveHalfCode_card_bound hd5 hd9 hL
    have hb_real : (L.card : ℝ) * (10 - (d : ℝ)) ≤ 3 * (d : ℝ) * ((d : ℝ) + 2) := by
      have hc : ((L.card * (10 - d) : ℕ) : ℝ) ≤ ((3 * d * (d + 2) : ℕ) : ℝ) :=
        Nat.cast_le.mpr hb
      push_cast [Nat.cast_sub (by omega : d ≤ 10)] at hc
      exact hc
    have hP_cast : p = 2 * (L.card : ℝ) := by dsimp [p]; exact_mod_cast hPcard
    dsimp [p_top]
    rw [le_div_iff₀ h10d_pos, hP_cast]
    linarith
  have hu_ge : (N : ℝ) - p ≤ u := by
    have hpart := card_antipodalPart_add_unpairedPart X
    have hsum_real : p + u = (X.card : ℝ) := by dsimp [p, u]; exact_mod_cast hpart
    have hN_real : (N : ℝ) ≤ (X.card : ℝ) := Nat.cast_le.mpr hN
    linarith
  have hmaster := typed_degree5_master_pair_cap hd5 hd9 hX hα hq3 hq1
  have h2Pmax : 2 * ((3 * (d : ℝ) * ((d : ℝ) + 2)) / (10 - (d : ℝ))) = p_top := by
    dsimp [p_top]; ring
  dsimp only at hmaster
  rw [h2Pmax] at hmaster
  change (3 - 2 * (p_top - p) * typedOddConst α) * u ≤ 2 * (p_top - p) * typedDiagVal α at hmaster
  have hc0_pos : 0 < typedOddConst α := by
    unfold typedOddConst
    have h1 : 0 < 2 * α - 1 := by linarith
    have h2 : 0 < 4 * α - 1 := by linarith
    positivity
  have hcoeff_p : 0 < 3 - 2 * (p_top - p) * typedOddConst α := by
    have h1 : p₁ ≤ p := hp_ge
    have h2 : 0 < 3 - 2 * (p_top - p₁) * typedOddConst α := hpos_c
    nlinarith
  have hΔ_p_le : (3 - 2 * (p_top - p) * typedOddConst α) * ((N : ℝ) - p) -
      2 * (p_top - p) * typedDiagVal α ≤ 0 := by
    have hmul : (3 - 2 * (p_top - p) * typedOddConst α) * ((N : ℝ) - p) ≤
        (3 - 2 * (p_top - p) * typedOddConst α) * u :=
      mul_le_mul_of_nonneg_left hu_ge (le_of_lt hcoeff_p)
    linarith
  -- Concavity identity on [p₁, p_top]:
  have hconcav :
      (p_top - p₁) *
        ((3 - 2 * (p_top - p) * typedOddConst α) * ((N : ℝ) - p) -
          2 * (p_top - p) * typedDiagVal α) =
      (p_top - p) *
        ((3 - 2 * (p_top - p₁) * typedOddConst α) * ((N : ℝ) - p₁) -
          2 * (p_top - p₁) * typedDiagVal α) +
      (p - p₁) * (3 * ((N : ℝ) - p_top)) +
      2 * typedOddConst α * (p_top - p₁) * (p - p₁) * (p_top - p) := by
    ring
  have hlen_pos : 0 < p_top - p₁ := by dsimp [p_top, p₁]; linarith
  have hp_lo : 0 ≤ p - p₁ := by dsimp [p₁]; linarith
  have hp_hi : 0 ≤ p_top - p := by linarith
  have hΔ1_pos : 0 < (3 - 2 * (p_top - p₁) * typedOddConst α) * ((N : ℝ) - p₁) -
      2 * (p_top - p₁) * typedDiagVal α := by dsimp [p_top, p₁]; linarith
  have hΔtop_pos : 0 < 3 * ((N : ℝ) - p_top) := by dsimp [p_top]; linarith
  have hcubic_nn : 0 ≤ 2 * typedOddConst α * (p_top - p₁) * (p - p₁) * (p_top - p) := by
    positivity
  have hlhs_nonpos : (p_top - p₁) *
      ((3 - 2 * (p_top - p) * typedOddConst α) * ((N : ℝ) - p) -
        2 * (p_top - p) * typedDiagVal α) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (le_of_lt hlen_pos) hΔ_p_le
  rw [hconcav] at hlhs_nonpos
  by_cases hpeq : p = p₁
  · have h1_pos : 0 < (p_top - p) *
        ((3 - 2 * (p_top - p₁) * typedOddConst α) * ((N : ℝ) - p₁) -
          2 * (p_top - p₁) * typedDiagVal α) := by
      rw [hpeq]
      exact mul_pos hlen_pos hΔ1_pos
    have h2_nn : 0 ≤ (p - p₁) * (3 * ((N : ℝ) - p_top)) :=
      mul_nonneg hp_lo (le_of_lt hΔtop_pos)
    linarith
  · have hp_lo_pos : 0 < p - p₁ := by
      have hne0 : p - p₁ ≠ 0 := sub_ne_zero.mpr hpeq
      exact lt_of_le_of_ne hp_lo hne0.symm
    have h1_nn : 0 ≤ (p_top - p) *
        ((3 - 2 * (p_top - p₁) * typedOddConst α) * ((N : ℝ) - p₁) -
          2 * (p_top - p₁) * typedDiagVal α) :=
      mul_nonneg hp_hi (le_of_lt hΔ1_pos)
    have h2_pos : 0 < (p - p₁) * (3 * ((N : ℝ) - p_top)) :=
      mul_pos hp_lo_pos hΔtop_pos
    linarith

/-- **Dimension-5 `N ≥ 43` single-parameter 2-point harmonic baseline
(`|antipodalPart X| ≤ 26`, `≤ 13` pairs)**; cf. Nyam-Osor (`doi:10.5281/zenodo.24814540`, Dec 2026)
for `k ≤ 12` via 2-point LP and (`doi:10.5281/zenodo.24383942`, Nov 2026) for `k ≤ 5` via
3-point SDP. -/
theorem kissing_dim5_card_43_antipodalPart_le_26 {X : Finset (Fin 5 → ℝ)}
    (hX : IsKissingConfiguration 5 X) (hcard : 43 ≤ X.card) :
    (antipodalPart X).card ≤ 26 :=
  pair_cap_of_typed_degree5 (k_cap := 13) (α := 7 / 8)
    (by norm_num) (by norm_num) hX hcard (by norm_num)
    (by unfold typedOddCoeff3; norm_num)
    (by unfold typedOddCoeff1 typedOddCoeff3; norm_num)
    (by norm_num) (by norm_num)
    (by unfold typedOddConst; norm_num)
    (by unfold typedDiagVal typedOddConst; norm_num)

/-- **Dimension-6 `N ≥ 73` pair cap (`|antipodalPart X| ≤ 56`, `≤ 28` pairs)**. -/
theorem kissing_dim6_card_73_antipodalPart_le_56 {X : Finset (Fin 6 → ℝ)}
    (hX : IsKissingConfiguration 6 X) (hcard : 73 ≤ X.card) :
    (antipodalPart X).card ≤ 56 :=
  pair_cap_of_typed_degree5 (k_cap := 28) (α := 7 / 8)
    (by norm_num) (by norm_num) hX hcard (by norm_num)
    (by unfold typedOddCoeff3; norm_num)
    (by unfold typedOddCoeff1 typedOddCoeff3; norm_num)
    (by norm_num) (by norm_num)
    (by unfold typedOddConst; norm_num)
    (by unfold typedDiagVal typedOddConst; norm_num)

/-- **Dimension-6 `N ≥ 74` pair cap (`|antipodalPart X| ≤ 48`, `≤ 24` pairs)**. -/
theorem kissing_dim6_card_74_antipodalPart_le_48 {X : Finset (Fin 6 → ℝ)}
    (hX : IsKissingConfiguration 6 X) (hcard : 74 ≤ X.card) :
    (antipodalPart X).card ≤ 48 :=
  pair_cap_of_typed_degree5 (k_cap := 24) (α := 7 / 8)
    (by norm_num) (by norm_num) hX hcard (by norm_num)
    (by unfold typedOddCoeff3; norm_num)
    (by unfold typedOddCoeff1 typedOddCoeff3; norm_num)
    (by norm_num) (by norm_num)
    (by unfold typedOddConst; norm_num)
    (by unfold typedDiagVal typedOddConst; norm_num)

/-- **Dimension-6 `N ≥ 75` pair cap (`|antipodalPart X| ≤ 42`, `≤ 21` pairs)**. -/
theorem kissing_dim6_card_75_antipodalPart_le_42 {X : Finset (Fin 6 → ℝ)}
    (hX : IsKissingConfiguration 6 X) (hcard : 75 ≤ X.card) :
    (antipodalPart X).card ≤ 42 :=
  pair_cap_of_typed_degree5 (k_cap := 21) (α := 7 / 8)
    (by norm_num) (by norm_num) hX hcard (by norm_num)
    (by unfold typedOddCoeff3; norm_num)
    (by unfold typedOddCoeff1 typedOddCoeff3; norm_num)
    (by norm_num) (by norm_num)
    (by unfold typedOddConst; norm_num)
    (by unfold typedDiagVal typedOddConst; norm_num)

/-- **Dimension-6 `N ≥ 76` pair cap (`|antipodalPart X| ≤ 38`, `≤ 19` pairs)**. -/
theorem kissing_dim6_card_76_antipodalPart_le_38 {X : Finset (Fin 6 → ℝ)}
    (hX : IsKissingConfiguration 6 X) (hcard : 76 ≤ X.card) :
    (antipodalPart X).card ≤ 38 :=
  pair_cap_of_typed_degree5 (k_cap := 19) (α := 33 / 40)
    (by norm_num) (by norm_num) hX hcard (by norm_num)
    (by unfold typedOddCoeff3; norm_num)
    (by unfold typedOddCoeff1 typedOddCoeff3; norm_num)
    (by norm_num) (by norm_num)
    (by unfold typedOddConst; norm_num)
    (by unfold typedDiagVal typedOddConst; norm_num)

/-- **Dimension-7 `N ≥ 127` pair cap (`|antipodalPart X| ≤ 110`, `≤ 55` pairs)**. -/
theorem kissing_dim7_card_127_antipodalPart_le_110 {X : Finset (Fin 7 → ℝ)}
    (hX : IsKissingConfiguration 7 X) (hcard : 127 ≤ X.card) :
    (antipodalPart X).card ≤ 110 :=
  pair_cap_of_typed_degree5 (k_cap := 55) (α := 7 / 8)
    (by norm_num) (by norm_num) hX hcard (by norm_num)
    (by unfold typedOddCoeff3; norm_num)
    (by unfold typedOddCoeff1 typedOddCoeff3; norm_num)
    (by norm_num) (by norm_num)
    (by unfold typedOddConst; norm_num)
    (by unfold typedDiagVal typedOddConst; norm_num)

/-- **Dimension-7 `N ≥ 128` pair cap (`|antipodalPart X| ≤ 102`, `≤ 51` pairs)**. -/
theorem kissing_dim7_card_128_antipodalPart_le_102 {X : Finset (Fin 7 → ℝ)}
    (hX : IsKissingConfiguration 7 X) (hcard : 128 ≤ X.card) :
    (antipodalPart X).card ≤ 102 :=
  pair_cap_of_typed_degree5 (k_cap := 51) (α := 7 / 8)
    (by norm_num) (by norm_num) hX hcard (by norm_num)
    (by unfold typedOddCoeff3; norm_num)
    (by unfold typedOddCoeff1 typedOddCoeff3; norm_num)
    (by norm_num) (by norm_num)
    (by unfold typedOddConst; norm_num)
    (by unfold typedDiagVal typedOddConst; norm_num)

/-- **Dimension-7 `N ≥ 129` pair cap (`|antipodalPart X| ≤ 96`, `≤ 48` pairs)**. -/
theorem kissing_dim7_card_129_antipodalPart_le_96 {X : Finset (Fin 7 → ℝ)}
    (hX : IsKissingConfiguration 7 X) (hcard : 129 ≤ X.card) :
    (antipodalPart X).card ≤ 96 :=
  pair_cap_of_typed_degree5 (k_cap := 48) (α := 7 / 8)
    (by norm_num) (by norm_num) hX hcard (by norm_num)
    (by unfold typedOddCoeff3; norm_num)
    (by unfold typedOddCoeff1 typedOddCoeff3; norm_num)
    (by norm_num) (by norm_num)
    (by unfold typedOddConst; norm_num)
    (by unfold typedDiagVal typedOddConst; norm_num)

/-- **Dimension-7 `N ≥ 130` pair cap (`|antipodalPart X| ≤ 92`, `≤ 46` pairs)**. -/
theorem kissing_dim7_card_130_antipodalPart_le_92 {X : Finset (Fin 7 → ℝ)}
    (hX : IsKissingConfiguration 7 X) (hcard : 130 ≤ X.card) :
    (antipodalPart X).card ≤ 92 :=
  pair_cap_of_typed_degree5 (k_cap := 46) (α := 33 / 40)
    (by norm_num) (by norm_num) hX hcard (by norm_num)
    (by unfold typedOddCoeff3; norm_num)
    (by unfold typedOddCoeff1 typedOddCoeff3; norm_num)
    (by norm_num) (by norm_num)
    (by unfold typedOddConst; norm_num)
    (by unfold typedDiagVal typedOddConst; norm_num)

/-- **Dimension-7 `N ≥ 131` pair cap (`|antipodalPart X| ≤ 88`, `≤ 44` pairs)**. -/
theorem kissing_dim7_card_131_antipodalPart_le_88 {X : Finset (Fin 7 → ℝ)}
    (hX : IsKissingConfiguration 7 X) (hcard : 131 ≤ X.card) :
    (antipodalPart X).card ≤ 88 :=
  pair_cap_of_typed_degree5 (k_cap := 44) (α := 4 / 5)
    (by norm_num) (by norm_num) hX hcard (by norm_num)
    (by unfold typedOddCoeff3; norm_num)
    (by unfold typedOddCoeff1 typedOddCoeff3; norm_num)
    (by norm_num) (by norm_num)
    (by unfold typedOddConst; norm_num)
    (by unfold typedDiagVal typedOddConst; norm_num)

/-- **Dimension-7 `N ≥ 132` pair cap (`|antipodalPart X| ≤ 84`, `≤ 42` pairs)**. -/
theorem kissing_dim7_card_132_antipodalPart_le_84 {X : Finset (Fin 7 → ℝ)}
    (hX : IsKissingConfiguration 7 X) (hcard : 132 ≤ X.card) :
    (antipodalPart X).card ≤ 84 :=
  pair_cap_of_typed_degree5 (k_cap := 42) (α := 31 / 40)
    (by norm_num) (by norm_num) hX hcard (by norm_num)
    (by unfold typedOddCoeff3; norm_num)
    (by unfold typedOddCoeff1 typedOddCoeff3; norm_num)
    (by norm_num) (by norm_num)
    (by unfold typedOddConst; norm_num)
    (by unfold typedDiagVal typedOddConst; norm_num)

end TruthMines.Results.KissingNumberObstructions

end
