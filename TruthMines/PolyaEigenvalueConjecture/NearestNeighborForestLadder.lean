import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod

/-!
# Nearest-Neighbor Forest Bipartition and All-Scale Convex Separation Ladder

This module establishes a universal Euclidean metric-refinement theorem for finite `ρ`-separated
subsets of convex domains in any real inner product space `E`:

* **Functional Nearest-Neighbor Bipartition (`exists_bipartite_nearestNeighbor_index`)**:
  for every finite set `I` of cardinality `M ≥ 2` equipped with a symmetric distance/weight
  `w : α → α → ℝ`, breaking distance ties strictly on unordered pairs turns the nearest-neighbor
  functional graph `x ↦ ν(x)` into a bipartite forest (its only directed cycles have length `2`),
  yielding a partition `I = A ∪ B` (`Disjoint A B`) with `⌈M / 2⌉ ≤ A.card` such that every `u ∈ A`
  has a nearest neighbor `ν(u) ∈ B` satisfying `w u (ν u) ≤ w u z` for all `z ∈ I \ {u}`.
* **Unified Four-Point Nearest-Neighbor Ray Inequality (`norm_sub_nearestNeighbor_ray_ge`)**:
  when `u₁, u₂ ∈ A` move distances `t₁ ∈ [0, ‖u₁ - v₁‖ - s]` and `t₂ ∈ [0, ‖u₂ - v₂‖ - s]` toward
  their respective nearest neighbors `v₁, v₂ ∈ B` (allowing both `v₁ = v₂` and `v₁ ≠ v₂`),
  the shifted points remain at distance at least `s` in every real inner product space `E`.
* **All-Scale Convex Separation Ladder (`exists_separated_refinement_of_convex`)**:
  for every convex set `Ω ⊆ E`, every finite `ρ`-separated `P ⊆ Ω` with `2 ≤ P.card`, every
  integer `L ≥ 1`, and every `s > 0` with `(L + 1) * s ≤ ρ`, `Ω` contains a finite `s`-separated
  subset `Q ⊆ Ω` of cardinality at least `P.card + L * ((P.card + 1) / 2)`.
  At `L = 1` (`2 * s ≤ ρ`) this produces `⌈3 M / 2⌉` points (versus `M + 1` in prior convex
  Neumann arguments), and across all `m = L + 1 ≥ 2` it supplies every integer scale `m * s ≤ ρ`
  rather than only odd multiples `(2 L + 1) * s ≤ ρ`.
* **Geometric Optimality at Scale `2 * s` (`card_separated_twoScale_interval_le_three`)**:
  any `s`-separated subset of the convex segment `[0, 2 * s] ⊂ ℝ` (which already contains the
  `2 * s`-separated pair `{0, 2 * s}` of size `M = 2`) has cardinality at most `3 = ⌈3 M / 2⌉`.
-/

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace TruthMines.PolyaEigenvalueConjecture

/-! ## Section 1. Functional Nearest-Neighbor Bipartition via Strict Pair-Rank Induction -/

section PairRankBipartition

variable {α : Type*} [LinearOrder α]

/-- Lexicographic key `(w x y, min x y, max x y)` on unordered distinct pairs `{x, y}` in
`ℝ ×ₗ α ×ₗ α`, depending symmetrically on `(x, y)` whenever `w x y = w y x`. -/
def symmetricPairKey (w : α → α → ℝ) (x y : α) : ℝ ×ₗ α ×ₗ α :=
  toLex (w x y, toLex (min x y, max x y))

lemma symmetricPairKey_comm {w : α → α → ℝ} (hw : ∀ x y, w x y = w y x) (x y : α) :
    symmetricPairKey w x y = symmetricPairKey w y x := by
  simp only [symmetricPairKey, hw x y, min_comm, max_comm]

lemma weight_le_of_symmetricPairKey_le {w : α → α → ℝ} {x₁ y₁ x₂ y₂ : α}
    (h : symmetricPairKey w x₁ y₁ ≤ symmetricPairKey w x₂ y₂) :
    w x₁ y₁ ≤ w x₂ y₂ := by
  rcases (Prod.Lex.le_iff.mp h) with hlt | ⟨heq, _⟩
  · exact le_of_lt hlt
  · exact le_of_eq heq

lemma symmetricPairKey_inj_right (w : α → α → ℝ) (x : α) {y₁ y₂ : α}
    (h : symmetricPairKey w x y₁ = symmetricPairKey w x y₂) : y₁ = y₂ := by
  have hpair : (min x y₁, max x y₁) = (min x y₂, max x y₂) := by
    have h1 := congrArg ofLex h
    exact congrArg ofLex (Prod.mk.inj h1).2
  have hmin : min x y₁ = min x y₂ := (Prod.mk.inj hpair).1
  have hmax : max x y₁ = max x y₂ := (Prod.mk.inj hpair).2
  rcases le_total x y₁ with hxy₁ | hy₁x <;> rcases le_total x y₂ with hxy₂ | hy₂x
  · rw [max_eq_right hxy₁, max_eq_right hxy₂] at hmax; exact hmax
  · rw [min_eq_left hxy₁, min_eq_right hy₂x] at hmin
    rw [max_eq_right hxy₁, max_eq_left hy₂x] at hmax
    exact hmax.trans hmin
  · rw [min_eq_right hy₁x, min_eq_left hxy₂] at hmin
    rw [max_eq_left hy₁x, max_eq_right hxy₂] at hmax
    exact hmin.trans hmax
  · rw [min_eq_right hy₁x, min_eq_right hy₂x] at hmin; exact hmin

/-- Unique nearest neighbor of `x` in `I.erase x` under the strict unordered-pair key
`symmetricPairKey w`. -/
noncomputable def canonicalNearest (w : α → α → ℝ) (I : Finset α) (x : α)
    (hne : (I.erase x).Nonempty) : α :=
  let keys := (I.erase x).image (symmetricPairKey w x)
  have hkne : keys.Nonempty := hne.image _
  have hmin_mem : keys.min' hkne ∈ keys := Finset.min'_mem keys hkne
  Classical.choose (Finset.mem_image.mp hmin_mem)

lemma canonicalNearest_mem_erase (w : α → α → ℝ) (I : Finset α) (x : α)
    (hne : (I.erase x).Nonempty) :
    canonicalNearest w I x hne ∈ I.erase x := by
  unfold canonicalNearest
  exact (Classical.choose_spec (Finset.mem_image.mp (Finset.min'_mem _ _))).1

lemma canonicalNearest_mem (w : α → α → ℝ) (I : Finset α) (x : α)
    (hne : (I.erase x).Nonempty) :
    canonicalNearest w I x hne ∈ I :=
  Finset.mem_of_mem_erase (canonicalNearest_mem_erase w I x hne)

lemma canonicalNearest_ne (w : α → α → ℝ) (I : Finset α) (x : α)
    (hne : (I.erase x).Nonempty) :
    canonicalNearest w I x hne ≠ x :=
  (Finset.mem_erase.mp (canonicalNearest_mem_erase w I x hne)).1

lemma symmetricPairKey_canonicalNearest_le (w : α → α → ℝ) (I : Finset α) (x : α)
    (hne : (I.erase x).Nonempty) {y : α} (hy : y ∈ I.erase x) :
    symmetricPairKey w x (canonicalNearest w I x hne) ≤ symmetricPairKey w x y := by
  unfold canonicalNearest
  dsimp only
  have hspec := (Classical.choose_spec (Finset.mem_image.mp
    (Finset.min'_mem ((I.erase x).image (symmetricPairKey w x)) (hne.image _)))).2
  rw [hspec]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hy)

lemma symmetricPairKey_canonicalNearest_lt (w : α → α → ℝ) (I : Finset α) (x : α)
    (hne : (I.erase x).Nonempty) {y : α} (hy : y ∈ I.erase x)
    (hne_y : y ≠ canonicalNearest w I x hne) :
    symmetricPairKey w x (canonicalNearest w I x hne) < symmetricPairKey w x y := by
  refine lt_of_le_of_ne (symmetricPairKey_canonicalNearest_le w I x hne hy) (fun heq => ?_)
  exact hne_y (symmetricPairKey_inj_right w x heq).symm

lemma canonicalNearest_eq_of_mem_subset (w : α → α → ℝ) {I J : Finset α}
    (hJI : J ⊆ I) (x : α) (hneJ : (J.erase x).Nonempty) (hneI : (I.erase x).Nonempty)
    (hmem : canonicalNearest w I x hneI ∈ J.erase x) :
    canonicalNearest w J x hneJ = canonicalNearest w I x hneI := by
  have hle1 : symmetricPairKey w x (canonicalNearest w J x hneJ) ≤
      symmetricPairKey w x (canonicalNearest w I x hneI) :=
    symmetricPairKey_canonicalNearest_le w J x hneJ hmem
  have hle2 : symmetricPairKey w x (canonicalNearest w I x hneI) ≤
      symmetricPairKey w x (canonicalNearest w J x hneJ) :=
    symmetricPairKey_canonicalNearest_le w I x hneI
      (Finset.erase_subset_erase x hJI (canonicalNearest_mem_erase w J x hneJ))
  exact symmetricPairKey_inj_right w x (le_antisymm hle1 hle2)

private lemma erase_nonempty_of_two_le_card {I : Finset α} (hcard : 2 ≤ I.card)
    {x : α} (hx : x ∈ I) : (I.erase x).Nonempty := by
  rw [← Finset.card_pos, Finset.card_erase_of_mem hx]
  omega

/-- Strong induction producing a proper 2-coloring `I = A ∪ B` (`Disjoint A B`) of the functional
nearest-neighbor graph `x ↦ canonicalNearest w I x`. -/
private lemma exists_bipartition_canonicalNearest {w : α → α → ℝ} (hw : ∀ x y, w x y = w y x) :
    ∀ (n : ℕ) (I : Finset α) (hcard : I.card = n) (hn2 : 2 ≤ n),
      ∃ A B : Finset α, A ∪ B = I ∧ Disjoint A B ∧
        (∀ x (hx : x ∈ I),
          let hne := erase_nonempty_of_two_le_card (by omega) hx
          (x ∈ A → canonicalNearest w I x hne ∈ B) ∧
          (x ∈ B → canonicalNearest w I x hne ∈ A)) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro I hcard hn2
  by_cases hn_eq2 : n = 2
  · have hI2 : I.card = 2 := hcard.trans hn_eq2
    obtain ⟨a, b, hab, hI_eq⟩ := Finset.card_eq_two.mp hI2
    subst hI_eq
    refine ⟨{a}, {b}, by ext z; simp, Finset.disjoint_singleton.mpr hab, ?_⟩
    intro x hx hne
    have h_ab : x = a ∨ x = b := by simpa using hx
    rcases h_ab with hxa | hxb
    · subst x
      have hmem : canonicalNearest w {a, b} a hne ∈ ({b} : Finset α) := by
        obtain ⟨hne_a, hm⟩ := Finset.mem_erase.mp (canonicalNearest_mem_erase w {a, b} a hne)
        rcases (by simpa using hm : _ = a ∨ _ = b) with h | h
        · exact absurd h hne_a
        · exact Finset.mem_singleton.mpr h
      exact ⟨fun _ => hmem, fun hb => absurd (Finset.mem_singleton.mp hb) hab⟩
    · subst x
      have hmem : canonicalNearest w {a, b} b hne ∈ ({a} : Finset α) := by
        obtain ⟨hne_b, hm⟩ := Finset.mem_erase.mp (canonicalNearest_mem_erase w {a, b} b hne)
        rcases (by simpa using hm : _ = a ∨ _ = b) with h | h
        · exact Finset.mem_singleton.mpr h
        · exact absurd h hne_b
      exact ⟨fun ha => absurd (Finset.mem_singleton.mp ha) hab.symm, fun _ => hmem⟩
  · have hn3 : 3 ≤ n := by omega
    have hI_ne : I.Nonempty := Finset.card_pos.mp (by omega)
    let keyOf : ∀ x ∈ I, ℝ ×ₗ α ×ₗ α := fun x hx =>
      symmetricPairKey w x (canonicalNearest w I x (erase_nonempty_of_two_le_card (by omega) hx))
    let allKeys : Finset (ℝ ×ₗ α ×ₗ α) := I.attach.image (fun p => keyOf p.1 p.2)
    have hkeys_ne : allKeys.Nonempty := hI_ne.attach.image _
    obtain ⟨⟨xStar, hxStar⟩, _, hxStar_max⟩ :=
      Finset.mem_image.mp (Finset.max'_mem allKeys hkeys_ne)
    have hmax_key : ∀ (z : α) (hz : z ∈ I), keyOf z hz ≤ keyOf xStar hxStar := by
      intro z hz
      rw [hxStar_max]
      exact Finset.le_max' allKeys _ (Finset.mem_image_of_mem _ (Finset.mem_attach I ⟨z, hz⟩))
    let hne_x : (I.erase xStar).Nonempty := erase_nonempty_of_two_le_card (by omega) hxStar
    let yStar : α := canonicalNearest w I xStar hne_x
    have hyStar_er : yStar ∈ I.erase xStar := canonicalNearest_mem_erase w I xStar hne_x
    have hyStar_I : yStar ∈ I := Finset.mem_of_mem_erase hyStar_er
    have hyx_ne : yStar ≠ xStar := (Finset.mem_erase.mp hyStar_er).1
    let hne_y : (I.erase yStar).Nonempty := erase_nonempty_of_two_le_card (by omega) hyStar_I
    have hno_other_to_x : ∀ (z : α) (hz : z ∈ I), z ≠ xStar → z ≠ yStar →
        canonicalNearest w I z (erase_nonempty_of_two_le_card (by omega) hz) ≠ xStar := by
      intro z hz hzx hzy h_eq
      have hz_in_erx : z ∈ I.erase xStar := Finset.mem_erase.mpr ⟨hzx, hz⟩
      have hlt : symmetricPairKey w xStar yStar < symmetricPairKey w xStar z :=
        symmetricPairKey_canonicalNearest_lt w I xStar hne_x hz_in_erx hzy
      have hkey_z : keyOf z hz = symmetricPairKey w xStar z := by
        dsimp [keyOf]; rw [h_eq, symmetricPairKey_comm hw]
      exact not_lt_of_ge (hmax_key z hz) (hkey_z.symm ▸ hlt)
    by_cases hy_back : canonicalNearest w I yStar hne_y = xStar
    · have hno_other_to_y : ∀ (z : α) (hz : z ∈ I), z ≠ xStar → z ≠ yStar →
          canonicalNearest w I z (erase_nonempty_of_two_le_card (by omega) hz) ≠ yStar := by
        intro z hz hzx hzy h_eq
        have hz_in_ery : z ∈ I.erase yStar := Finset.mem_erase.mpr ⟨hzy, hz⟩
        have hlt : symmetricPairKey w yStar (canonicalNearest w I yStar hne_y) <
            symmetricPairKey w yStar z :=
          symmetricPairKey_canonicalNearest_lt w I yStar hne_y hz_in_ery
            (by rw [hy_back]; exact hzx)
        have hkey_yx : symmetricPairKey w yStar (canonicalNearest w I yStar hne_y) =
            keyOf xStar hxStar := by
          dsimp [keyOf]; rw [hy_back, symmetricPairKey_comm hw]
        have hkey_z : keyOf z hz = symmetricPairKey w yStar z := by
          dsimp [keyOf]; rw [h_eq, symmetricPairKey_comm hw]
        exact not_lt_of_ge (hmax_key z hz) (hkey_z.symm ▸ hkey_yx ▸ hlt)
      let I2 := (I.erase xStar).erase yStar
      have hI2_card : I2.card = n - 2 := by
        dsimp [I2]
        rw [Finset.card_erase_of_mem hyStar_er, Finset.card_erase_of_mem hxStar, hcard]
        omega
      have hn4 : 4 ≤ n := by
        by_contra hlt4
        have hI2_pos : 0 < I2.card := by omega
        obtain ⟨z, hz2⟩ := Finset.card_pos.mp hI2_pos
        have hz_erx : z ∈ I.erase xStar := Finset.mem_of_mem_erase hz2
        have hz_I : z ∈ I := Finset.mem_of_mem_erase hz_erx
        have hzx : z ≠ xStar := (Finset.mem_erase.mp hz_erx).1
        have hzy : z ≠ yStar := (Finset.mem_erase.mp hz2).1
        let hne_z := erase_nonempty_of_two_le_card (by omega) hz_I
        let w_z := canonicalNearest w I z hne_z
        have hwz_I : w_z ∈ I := canonicalNearest_mem w I z hne_z
        have hwz_ne_z : w_z ≠ z := canonicalNearest_ne w I z hne_z
        have hwz_ne_x : w_z ≠ xStar := hno_other_to_x z hz_I hzx hzy
        have hwz_ne_y : w_z ≠ yStar := hno_other_to_y z hz_I hzx hzy
        have hwz_in_I2 : w_z ∈ I2 :=
          Finset.mem_erase.mpr ⟨hwz_ne_y, Finset.mem_erase.mpr ⟨hwz_ne_x, hwz_I⟩⟩
        have hI2_one : I2.card = 1 := by omega
        obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hI2_one
        rw [hu] at hz2 hwz_in_I2
        exact hwz_ne_z ((Finset.mem_singleton.mp hwz_in_I2).trans (Finset.mem_singleton.mp hz2).symm)
      have hI2_sub : I2 ⊆ I := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
      obtain ⟨A2, B2, hAB2_un, hAB2_disj, hAB2_col⟩ :=
        ih (n - 2) (by omega) I2 hI2_card (by omega)
      have hx_not_I2 : xStar ∉ I2 := fun hm =>
        (Finset.mem_erase.mp (Finset.mem_of_mem_erase hm)).1 rfl
      have hy_not_I2 : yStar ∉ I2 := fun hm => (Finset.mem_erase.mp hm).1 rfl
      have hx_not_B2 : xStar ∉ B2 := fun hm => hx_not_I2 (hAB2_un ▸ Finset.mem_union_right _ hm)
      have hy_not_A2 : yStar ∉ A2 := fun hm => hy_not_I2 (hAB2_un ▸ Finset.mem_union_left _ hm)
      refine ⟨insert xStar A2, insert yStar B2, ?_, ?_, ?_⟩
      · ext z
        simp only [Finset.mem_union, Finset.mem_insert]
        constructor
        · rintro ((rfl | hzA) | (rfl | hzB))
          · exact hxStar
          · exact hI2_sub (hAB2_un ▸ Finset.mem_union_left _ hzA)
          · exact hyStar_I
          · exact hI2_sub (hAB2_un ▸ Finset.mem_union_right _ hzB)
        · intro hzI
          by_cases hzx : z = xStar
          · exact Or.inl (Or.inl hzx)
          · by_cases hzy : z = yStar
            · exact Or.inr (Or.inl hzy)
            · have hz2 : z ∈ I2 :=
                Finset.mem_erase.mpr ⟨hzy, Finset.mem_erase.mpr ⟨hzx, hzI⟩⟩
              rw [← hAB2_un] at hz2
              rcases Finset.mem_union.mp hz2 with hzA | hzB
              · exact Or.inl (Or.inr hzA)
              · exact Or.inr (Or.inr hzB)
      · rw [Finset.disjoint_insert_left]
        refine ⟨?_, ?_⟩
        · simp only [Finset.mem_insert, not_or]
          exact ⟨hyx_ne.symm, hx_not_B2⟩
        · rw [Finset.disjoint_insert_right]
          exact ⟨hy_not_A2, hAB2_disj⟩
      · intro z hzI hne_z
        by_cases hzx : z = xStar
        · subst hzx
          have h_eq : canonicalNearest w I z hne_z = yStar := rfl
          refine ⟨fun _ => by rw [h_eq]; exact Finset.mem_insert_self _ _, fun hzB => ?_⟩
          rcases Finset.mem_insert.mp hzB with h_eq' | hzB2
          · exact absurd h_eq' hyx_ne.symm
          · exact absurd hzB2 hx_not_B2
        · by_cases hzy : z = yStar
          · subst hzy
            refine ⟨fun hzA => ?_, fun _ => by rw [hy_back]; exact Finset.mem_insert_self _ _⟩
            rcases Finset.mem_insert.mp hzA with h_eq' | hzA2
            · exact absurd h_eq' hyx_ne
            · exact absurd hzA2 hy_not_A2
          · have hz2 : z ∈ I2 :=
              Finset.mem_erase.mpr ⟨hzy, Finset.mem_erase.mpr ⟨hzx, hzI⟩⟩
            let hne2 := erase_nonempty_of_two_le_card (by omega) hz2
            have hmem_er2 : canonicalNearest w I z hne_z ∈ I2.erase z :=
              Finset.mem_erase.mpr ⟨canonicalNearest_ne w I z hne_z,
                Finset.mem_erase.mpr ⟨hno_other_to_y z hzI hzx hzy,
                  Finset.mem_erase.mpr ⟨hno_other_to_x z hzI hzx hzy,
                    canonicalNearest_mem w I z hne_z⟩⟩⟩
            have h_same : canonicalNearest w I2 z hne2 = canonicalNearest w I z hne_z :=
              canonicalNearest_eq_of_mem_subset w hI2_sub z hne2 hne_z hmem_er2
            obtain ⟨hA_to_B, hB_to_A⟩ := hAB2_col z hz2
            refine ⟨fun hzA => ?_, fun hzB => ?_⟩
            · rcases Finset.mem_insert.mp hzA with rfl | hzA2
              · exact absurd rfl hzx
              · rw [← h_same]; exact Finset.mem_insert_of_mem (hA_to_B hzA2)
            · rcases Finset.mem_insert.mp hzB with rfl | hzB2
              · exact absurd rfl hzy
              · rw [← h_same]; exact Finset.mem_insert_of_mem (hB_to_A hzB2)
    · let I1 := I.erase xStar
      have hI1_card : I1.card = n - 1 := by
        dsimp [I1]; rw [Finset.card_erase_of_mem hxStar, hcard]
      have hI1_sub : I1 ⊆ I := Finset.erase_subset _ _
      obtain ⟨A1, B1, hAB1_un, hAB1_disj, hAB1_col⟩ :=
        ih (n - 1) (by omega) I1 hI1_card (by omega)
      have hx_not_I1 : xStar ∉ I1 := Finset.notMem_erase xStar I
      have hx_not_A1 : xStar ∉ A1 := fun hm => hx_not_I1 (hAB1_un ▸ Finset.mem_union_left _ hm)
      have hx_not_B1 : xStar ∉ B1 := fun hm => hx_not_I1 (hAB1_un ▸ Finset.mem_union_right _ hm)
      have hno_to_x : ∀ (z : α) (hz1 : z ∈ I1),
          canonicalNearest w I z (erase_nonempty_of_two_le_card (by omega) (hI1_sub hz1)) ≠ xStar := by
        intro z hz1
        by_cases hzy : z = yStar
        · subst hzy; exact hy_back
        · exact hno_other_to_x z (hI1_sub hz1) (Finset.mem_erase.mp hz1).1 hzy
      have hy_in_AB1 : yStar ∈ A1 ∨ yStar ∈ B1 :=
        Finset.mem_union.mp (hAB1_un.symm ▸ hyStar_er)
      rcases hy_in_AB1 with hyA1 | hyB1
      · refine ⟨A1, insert xStar B1, ?_, ?_, ?_⟩
        · rw [Finset.union_insert, hAB1_un, Finset.insert_erase hxStar]
        · exact Finset.disjoint_insert_right.mpr ⟨hx_not_A1, hAB1_disj⟩
        · intro z hzI hne_z
          by_cases hzx : z = xStar
          · subst hzx
            exact ⟨fun hzA => absurd hzA hx_not_A1, fun _ => hyA1⟩
          · have hz1 : z ∈ I1 := Finset.mem_erase.mpr ⟨hzx, hzI⟩
            let hne1 := erase_nonempty_of_two_le_card (by omega) hz1
            have hmem_er1 : canonicalNearest w I z hne_z ∈ I1.erase z :=
              Finset.mem_erase.mpr ⟨canonicalNearest_ne w I z hne_z,
                Finset.mem_erase.mpr ⟨hno_to_x z hz1, canonicalNearest_mem w I z hne_z⟩⟩
            have h_same : canonicalNearest w I1 z hne1 = canonicalNearest w I z hne_z :=
              canonicalNearest_eq_of_mem_subset w hI1_sub z hne1 hne_z hmem_er1
            obtain ⟨hA_to_B, hB_to_A⟩ := hAB1_col z hz1
            refine ⟨fun hzA => ?_, fun hzB => ?_⟩
            · rw [← h_same]; exact Finset.mem_insert_of_mem (hA_to_B hzA)
            · rcases Finset.mem_insert.mp hzB with rfl | hzB1
              · exact absurd rfl hzx
              · rw [← h_same]; exact hB_to_A hzB1
      · refine ⟨insert xStar A1, B1, ?_, ?_, ?_⟩
        · rw [Finset.insert_union, hAB1_un, Finset.insert_erase hxStar]
        · exact Finset.disjoint_insert_left.mpr ⟨hx_not_B1, hAB1_disj⟩
        · intro z hzI hne_z
          by_cases hzx : z = xStar
          · subst hzx
            exact ⟨fun _ => hyB1, fun hzB => absurd hzB hx_not_B1⟩
          · have hz1 : z ∈ I1 := Finset.mem_erase.mpr ⟨hzx, hzI⟩
            let hne1 := erase_nonempty_of_two_le_card (by omega) hz1
            have hmem_er1 : canonicalNearest w I z hne_z ∈ I1.erase z :=
              Finset.mem_erase.mpr ⟨canonicalNearest_ne w I z hne_z,
                Finset.mem_erase.mpr ⟨hno_to_x z hz1, canonicalNearest_mem w I z hne_z⟩⟩
            have h_same : canonicalNearest w I1 z hne1 = canonicalNearest w I z hne_z :=
              canonicalNearest_eq_of_mem_subset w hI1_sub z hne1 hne_z hmem_er1
            obtain ⟨hA_to_B, hB_to_A⟩ := hAB1_col z hz1
            refine ⟨fun hzA => ?_, fun hzB => ?_⟩
            · rcases Finset.mem_insert.mp hzA with rfl | hzA1
              · exact absurd rfl hzx
              · rw [← h_same]; exact hA_to_B hzA1
            · rw [← h_same]; exact Finset.mem_insert_of_mem (hB_to_A hzB)

/-- **Functional Nearest-Neighbor Forest Bipartition Theorem**:
Every finite index set `I` with `2 ≤ I.card` and symmetric distance/weight `w` partitions into
`I = A ∪ B` (`Disjoint A B`) with `(I.card + 1) / 2 ≤ A.card` and a map `ν : α → α` sending every
`x ∈ A` to a nearest neighbor `ν x ∈ B` (`∀ y ∈ I, y ≠ x → w x (ν x) ≤ w x y`). -/
theorem exists_bipartite_nearestNeighbor_index {w : α → α → ℝ} (hw : ∀ x y, w x y = w y x)
    (I : Finset α) (hcard : 2 ≤ I.card) :
    ∃ (A B : Finset α) (ν : α → α),
      A ∪ B = I ∧ Disjoint A B ∧ (I.card + 1) / 2 ≤ A.card ∧
      ∀ x ∈ A, ν x ∈ B ∧ ∀ y ∈ I, y ≠ x → w x (ν x) ≤ w x y := by
  obtain ⟨A₀, B₀, hun, hdisj, hcol⟩ :=
    exists_bipartition_canonicalNearest hw I.card I rfl hcard
  let ν : α → α := fun x =>
    if hx : x ∈ I then canonicalNearest w I x (erase_nonempty_of_two_le_card hcard hx) else x
  have hsum : A₀.card + B₀.card = I.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hun]
  have hν_min : ∀ x (hx : x ∈ I) (y : α), y ∈ I → y ≠ x → w x (ν x) ≤ w x y := by
    intro x hx y hy hyx
    dsimp [ν]; simp only [hx, ↓reduceDIte]
    exact weight_le_of_symmetricPairKey_le
      (symmetricPairKey_canonicalNearest_le w I x (erase_nonempty_of_two_le_card hcard hx)
        (Finset.mem_erase.mpr ⟨hyx, hy⟩))
  by_cases hBA : B₀.card ≤ A₀.card
  · refine ⟨A₀, B₀, ν, hun, hdisj, by omega, fun x hxA => ?_⟩
    have hxI : x ∈ I := hun ▸ Finset.mem_union_left _ hxA
    refine ⟨?_, fun y hy hyx => hν_min x hxI y hy hyx⟩
    dsimp [ν]; simp only [hxI, ↓reduceDIte]
    exact (hcol x hxI).1 hxA
  · refine ⟨B₀, A₀, ν, Finset.union_comm A₀ B₀ ▸ hun, hdisj.symm, by omega, fun x hxB => ?_⟩
    have hxI : x ∈ I := hun ▸ Finset.mem_union_right _ hxB
    refine ⟨?_, fun y hy hyx => hν_min x hxI y hy hyx⟩
    dsimp [ν]; simp only [hxI, ↓reduceDIte]
    exact (hcol x hxI).2 hxB

end PairRankBipartition

/-! ## Section 2. Unified Four-Point Nearest-Neighbor Ray Inequality in Inner Product Spaces -/

section InnerProductGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A finite point set `P : Finset E` is `ρ`-separated if `ρ ≤ ‖x - y‖` for all `x ≠ y` in `P`. -/
def IsSeparated (ρ : ℝ) (P : Finset E) : Prop :=
  ∀ x ∈ P, ∀ y ∈ P, x ≠ y → ρ ≤ ‖x - y‖

/-- Point `u + (t / ‖v - u‖) • (v - u)` at distance `t` from `u` along the ray toward `v`. -/
noncomputable def rayStep (u v : E) (t : ℝ) : E :=
  (1 - t / ‖v - u‖) • u + (t / ‖v - u‖) • v

lemma rayStep_mem_convex {Ω : Set E} (hΩ : Convex ℝ Ω) {u v : E} (hu : u ∈ Ω) (hv : v ∈ Ω)
    {t : ℝ} (ht0 : 0 ≤ t) (htd : t ≤ ‖v - u‖) (hd : 0 < ‖v - u‖) :
    rayStep u v t ∈ Ω := by
  unfold rayStep
  have hα0 : 0 ≤ t / ‖v - u‖ := div_nonneg ht0 (le_of_lt hd)
  have hα1 : t / ‖v - u‖ ≤ 1 := (div_le_one hd).mpr htd
  exact hΩ hu hv (by linarith) hα0 (by ring)

lemma norm_rayStep_sub_source (u v : E) {t : ℝ} (ht0 : 0 ≤ t) (hd : 0 < ‖v - u‖) :
    ‖rayStep u v t - u‖ = t := by
  have hsub : rayStep u v t - u = (t / ‖v - u‖) • (v - u) := by
    unfold rayStep
    module
  rw [hsub, norm_smul, Real.norm_of_nonneg (div_nonneg ht0 (le_of_lt hd)),
    div_mul_cancel₀ t (ne_of_gt hd)]

lemma norm_rayStep_sub_same_ray (u v : E) {t₁ t₂ : ℝ} (hd : 0 < ‖v - u‖) :
    ‖rayStep u v t₁ - rayStep u v t₂‖ = |t₁ - t₂| := by
  have hsub : rayStep u v t₁ - rayStep u v t₂ = ((t₁ - t₂) / ‖v - u‖) • (v - u) := by
    unfold rayStep
    have hdiv : t₁ / ‖v - u‖ - t₂ / ‖v - u‖ = (t₁ - t₂) / ‖v - u‖ := by ring
    calc ((1 - t₁ / ‖v - u‖) • u + (t₁ / ‖v - u‖) • v) -
          ((1 - t₂ / ‖v - u‖) • u + (t₂ / ‖v - u‖) • v)
        = (t₁ / ‖v - u‖ - t₂ / ‖v - u‖) • (v - u) := by module
      _ = ((t₁ - t₂) / ‖v - u‖) • (v - u) := by rw [hdiv]
  rw [hsub, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hd,
    div_mul_cancel₀ _ (ne_of_gt hd)]

/-- Stewart–parallelogram quadratic identity for an affine combination `(1 - α) • x + α • y`. -/
lemma norm_sq_affineCombo_sub (x y z : E) (α : ℝ) :
    ‖((1 - α) • x + α • y) - z‖ ^ 2 =
      (1 - α) * ‖x - z‖ ^ 2 + α * ‖y - z‖ ^ 2 - α * (1 - α) * ‖x - y‖ ^ 2 := by
  have hsplit : ((1 - α) • x + α • y) - z = (1 - α) • (x - z) + α • (y - z) := by module
  have hxy : ‖x - y‖ ^ 2 = ‖x - z‖ ^ 2 - 2 * ⟪x - z, y - z⟫ + ‖y - z‖ ^ 2 := by
    have heq : x - y = (x - z) - (y - z) := by abel
    rw [heq, norm_sub_sq_real]
  rw [hsplit, norm_add_sq_real, hxy, norm_smul, norm_smul,
    Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs,
    inner_smul_left, inner_smul_right]
  simp only [starRingEnd_apply, star_trivial]
  ring

/-- Four-point Stewart–Euler identity for two affine combinations `(1 - α₁) u₁ + α₁ v₁` and
`(1 - α₂) u₂ + α₂ v₂` in any real inner product space. -/
lemma norm_sq_affineCombo_sub_affineCombo (u₁ v₁ u₂ v₂ : E) (α₁ α₂ : ℝ) :
    ‖((1 - α₁) • u₁ + α₁ • v₁) - ((1 - α₂) • u₂ + α₂ • v₂)‖ ^ 2 =
      (1 - α₁) * (1 - α₂) * ‖u₁ - u₂‖ ^ 2 +
      (1 - α₁) * α₂ * ‖u₁ - v₂‖ ^ 2 +
      α₁ * (1 - α₂) * ‖v₁ - u₂‖ ^ 2 +
      α₁ * α₂ * ‖v₁ - v₂‖ ^ 2 -
      α₁ * (1 - α₁) * ‖u₁ - v₁‖ ^ 2 -
      α₂ * (1 - α₂) * ‖u₂ - v₂‖ ^ 2 := by
  rw [norm_sq_affineCombo_sub u₁ v₁ ((1 - α₂) • u₂ + α₂ • v₂) α₁]
  have h1 : ‖u₁ - ((1 - α₂) • u₂ + α₂ • v₂)‖ ^ 2 =
      (1 - α₂) * ‖u₁ - u₂‖ ^ 2 + α₂ * ‖u₁ - v₂‖ ^ 2 - α₂ * (1 - α₂) * ‖u₂ - v₂‖ ^ 2 := by
    rw [norm_sub_rev u₁ _, norm_sq_affineCombo_sub u₂ v₂ u₁ α₂,
      norm_sub_rev u₂ u₁, norm_sub_rev v₂ u₁]
  have h2 : ‖v₁ - ((1 - α₂) • u₂ + α₂ • v₂)‖ ^ 2 =
      (1 - α₂) * ‖v₁ - u₂‖ ^ 2 + α₂ * ‖v₁ - v₂‖ ^ 2 - α₂ * (1 - α₂) * ‖u₂ - v₂‖ ^ 2 := by
    rw [norm_sub_rev v₁ _, norm_sq_affineCombo_sub u₂ v₂ v₁ α₂,
      norm_sub_rev u₂ v₁, norm_sub_rev v₂ v₁]
  rw [h1, h2]
  ring

private lemma ray_ordered_bound {u₁ v₁ u₂ v₂ : E} {t₁ t₂ s : ℝ}
    (hs : 0 < s) (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂)
    (hx₁ : s ≤ ‖v₁ - u₁‖ - t₁) (hx₂ : s ≤ ‖v₂ - u₂‖ - t₂)
    (hd12 : ‖v₁ - u₁‖ ≤ ‖v₂ - u₂‖)
    (huu : ‖v₂ - u₂‖ ≤ ‖u₁ - u₂‖)
    (hu1v2 : ‖v₁ - u₁‖ ≤ ‖u₁ - v₂‖)
    (hv1u2 : ‖v₂ - u₂‖ ≤ ‖v₁ - u₂‖) :
    s ≤ ‖rayStep u₁ v₁ t₁ - rayStep u₂ v₂ t₂‖ := by
  set d₁ := ‖v₁ - u₁‖
  set d₂ := ‖v₂ - u₂‖
  have hd₁_pos : 0 < d₁ := by linarith
  have hd₂_pos : 0 < d₂ := by linarith
  set α₁ := t₁ / d₁
  set α₂ := t₂ / d₂
  have hα₁_0 : 0 ≤ α₁ := div_nonneg ht₁ (le_of_lt hd₁_pos)
  have hα₂_0 : 0 ≤ α₂ := div_nonneg ht₂ (le_of_lt hd₂_pos)
  have h1α₁_0 : 0 ≤ 1 - α₁ := by
    have : t₁ ≤ d₁ := by linarith
    exact sub_nonneg.mpr ((div_le_one hd₁_pos).mpr this)
  have h1α₂_0 : 0 ≤ 1 - α₂ := by
    have : t₂ ≤ d₂ := by linarith
    exact sub_nonneg.mpr ((div_le_one hd₂_pos).mpr this)
  have hsq_eq : ‖rayStep u₁ v₁ t₁ - rayStep u₂ v₂ t₂‖ ^ 2 =
      (1 - α₁) * (1 - α₂) * ‖u₁ - u₂‖ ^ 2 +
      (1 - α₁) * α₂ * ‖u₁ - v₂‖ ^ 2 +
      α₁ * (1 - α₂) * ‖v₁ - u₂‖ ^ 2 +
      α₁ * α₂ * ‖v₁ - v₂‖ ^ 2 -
      α₁ * (1 - α₁) * d₁ ^ 2 -
      α₂ * (1 - α₂) * d₂ ^ 2 := by
    unfold rayStep
    rw [norm_sq_affineCombo_sub_affineCombo, norm_sub_rev u₁ v₁, norm_sub_rev u₂ v₂]
  have huu_sq : d₂ ^ 2 ≤ ‖u₁ - u₂‖ ^ 2 := sq_le_sq' (by linarith) huu
  have hu1v2_sq : d₁ ^ 2 ≤ ‖u₁ - v₂‖ ^ 2 := sq_le_sq' (by linarith) hu1v2
  have hv1u2_sq : d₂ ^ 2 ≤ ‖v₁ - u₂‖ ^ 2 := sq_le_sq' (by linarith) hv1u2
  have hvv_sq : 0 ≤ ‖v₁ - v₂‖ ^ 2 := sq_nonneg _
  have hstep1 : (1 - α₂) ^ 2 * d₂ ^ 2 + (1 - α₁) * α₂ * d₁ ^ 2 - α₁ * (1 - α₁) * d₁ ^ 2 ≤
      ‖rayStep u₁ v₁ t₁ - rayStep u₂ v₂ t₂‖ ^ 2 := by
    have hA : (1 - α₁) * (1 - α₂) * d₂ ^ 2 ≤ (1 - α₁) * (1 - α₂) * ‖u₁ - u₂‖ ^ 2 :=
      mul_le_mul_of_nonneg_left huu_sq (mul_nonneg h1α₁_0 h1α₂_0)
    have hB : (1 - α₁) * α₂ * d₁ ^ 2 ≤ (1 - α₁) * α₂ * ‖u₁ - v₂‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hu1v2_sq (mul_nonneg h1α₁_0 hα₂_0)
    have hC : α₁ * (1 - α₂) * d₂ ^ 2 ≤ α₁ * (1 - α₂) * ‖v₁ - u₂‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hv1u2_sq (mul_nonneg hα₁_0 h1α₂_0)
    have hD : 0 ≤ α₁ * α₂ * ‖v₁ - v₂‖ ^ 2 := mul_nonneg (mul_nonneg hα₁_0 hα₂_0) hvv_sq
    rw [hsq_eq]
    nlinarith
  set x₁ := d₁ - t₁
  set x₂ := d₂ - t₂
  set δ := d₂ - d₁
  have hδ : 0 ≤ δ := sub_nonneg.mpr hd12
  have hd₁_ne : d₁ ≠ 0 := ne_of_gt hd₁_pos
  have hd₂_ne : d₂ ≠ 0 := ne_of_gt hd₂_pos
  have hpoly : d₂ * ((1 - α₂) ^ 2 * d₂ ^ 2 + (1 - α₁) * α₂ * d₁ ^ 2 - α₁ * (1 - α₁) * d₁ ^ 2) =
      d₁ * ((x₁ - x₂) ^ 2 + x₁ * x₂) + δ * (x₁ ^ 2 + x₂ ^ 2) := by
    dsimp only [α₁, α₂, x₁, x₂, δ]
    field_simp
    ring
  have hquad1 : s ^ 2 ≤ (x₁ - x₂) ^ 2 + x₁ * x₂ := by nlinarith
  have hquad2 : s ^ 2 ≤ x₁ ^ 2 + x₂ ^ 2 := by nlinarith
  have hmul_le : d₂ * s ^ 2 ≤ d₂ * ‖rayStep u₁ v₁ t₁ - rayStep u₂ v₂ t₂‖ ^ 2 := by
    have h1 : d₂ * s ^ 2 ≤ d₁ * ((x₁ - x₂) ^ 2 + x₁ * x₂) + δ * (x₁ ^ 2 + x₂ ^ 2) := by
      have hd₂_sum : d₂ = d₁ + δ := by dsimp [δ]; ring
      rw [hd₂_sum]
      nlinarith
    have h2 : d₁ * ((x₁ - x₂) ^ 2 + x₁ * x₂) + δ * (x₁ ^ 2 + x₂ ^ 2) ≤
        d₂ * ‖rayStep u₁ v₁ t₁ - rayStep u₂ v₂ t₂‖ ^ 2 := by
      rw [← hpoly]
      exact mul_le_mul_of_nonneg_left hstep1 (le_of_lt hd₂_pos)
    exact h1.trans h2
  have hsq_ge : s ^ 2 ≤ ‖rayStep u₁ v₁ t₁ - rayStep u₂ v₂ t₂‖ ^ 2 :=
    le_of_mul_le_mul_left hmul_le hd₂_pos
  have habs := sq_le_sq.mp hsq_ge
  rw [abs_of_pos hs, abs_of_nonneg (norm_nonneg _)] at habs
  exact habs

/-- **Unified Four-Point Nearest-Neighbor Ray Inequality**:
In any real inner product space `E`, if `u₁, u₂` move distances `t₁, t₂ ≥ 0` toward their nearest
neighbors `v₁, v₂` (`v₁ = v₂` allowed) with remaining margins `‖v₁ - u₁‖ - t₁ ≥ s` and
`‖v₂ - u₂‖ - t₂ ≥ s`, and the cross-bipartition nearest-neighbor inequalities hold
(`‖vᵢ - uᵢ‖ ≤ ‖u₁ - u₂‖`, `‖v₁ - u₁‖ ≤ ‖u₁ - v₂‖`, `‖v₂ - u₂‖ ≤ ‖v₁ - u₂‖`), then the shifted
points are at distance at least `s`. -/
theorem norm_sub_nearestNeighbor_ray_ge {u₁ v₁ u₂ v₂ : E} {t₁ t₂ s : ℝ}
    (hs : 0 < s) (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂)
    (hx₁ : s ≤ ‖v₁ - u₁‖ - t₁) (hx₂ : s ≤ ‖v₂ - u₂‖ - t₂)
    (huu₁ : ‖v₁ - u₁‖ ≤ ‖u₁ - u₂‖) (huu₂ : ‖v₂ - u₂‖ ≤ ‖u₁ - u₂‖)
    (hu1v2 : ‖v₁ - u₁‖ ≤ ‖u₁ - v₂‖) (hv1u2 : ‖v₂ - u₂‖ ≤ ‖v₁ - u₂‖) :
    s ≤ ‖rayStep u₁ v₁ t₁ - rayStep u₂ v₂ t₂‖ := by
  rcases le_total ‖v₁ - u₁‖ ‖v₂ - u₂‖ with hd12 | hd21
  · exact ray_ordered_bound hs ht₁ ht₂ hx₁ hx₂ hd12 huu₂ hu1v2 hv1u2
  · rw [norm_sub_rev (rayStep u₁ v₁ t₁)]
    exact ray_ordered_bound hs ht₂ ht₁ hx₂ hx₁ hd21
      (by rwa [norm_sub_rev u₂ u₁])
      (by rwa [norm_sub_rev u₂ v₁])
      (by rwa [norm_sub_rev v₂ u₁])

/-! ## Section 3. All-Scale Convex Separation Ladder -/

/-- **All-Scale Nearest-Neighbor Forest Convex Separation Ladder**:
For every convex subset `Ω ⊆ E` of a real inner product space `E`, every finite `ρ`-separated
`P ⊆ Ω` with `2 ≤ P.card`, every integer `L ≥ 0`, and every `s > 0` with `(L + 1) * s ≤ ρ`,
there exists a finite `s`-separated `Q ⊆ Ω` (`P ⊆ Q`) of cardinality
`P.card + L * ((P.card + 1) / 2) ≤ Q.card`. -/
theorem exists_separated_refinement_of_convex [DecidableEq E]
    {Ω : Set E} (hΩ : Convex ℝ Ω) {P : Finset E} (hPΩ : (P : Set E) ⊆ Ω)
    {ρ : ℝ} (hsep : IsSeparated ρ P) (hcard : 2 ≤ P.card)
    (L : ℕ) {s : ℝ} (hs : 0 < s) (hscale : ((L : ℝ) + 1) * s ≤ ρ) :
    ∃ Q : Finset E, (Q : Set E) ⊆ Ω ∧ P ⊆ Q ∧ IsSeparated s Q ∧
      P.card + L * ((P.card + 1) / 2) ≤ Q.card := by
  classical
  by_cases hL0 : L = 0
  · subst hL0
    have hs_le_ρ : s ≤ ρ := by simpa using hscale
    refine ⟨P, hPΩ, Finset.Subset.rfl, ?_, by simp⟩
    intro x hx y hy hxy
    exact hs_le_ρ.trans (hsep x hx y hy hxy)
  have hL1 : 1 ≤ L := Nat.pos_of_ne_zero hL0
  let n := Fintype.card {x // x ∈ P}
  have hn_eq : n = P.card := Fintype.card_coe P
  let e : Fin n ≃ {x // x ∈ P} := (Fintype.equivFin {x // x ∈ P}).symm
  let pt : Fin n → E := fun i => (e i).1
  have hpt_mem : ∀ i : Fin n, pt i ∈ P := fun i => (e i).2
  have hpt_inj : Function.Injective pt := fun i j h => e.injective (Subtype.ext h)
  let w : Fin n → Fin n → ℝ := fun i j => ‖pt i - pt j‖
  have hw_symm : ∀ i j, w i j = w j i := fun i j => norm_sub_rev (pt i) (pt j)
  have hcard_univ : 2 ≤ (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin, hn_eq]; exact hcard
  obtain ⟨A, B, ν, _hAB_un, hAB_disj, hA_card, hν_spec⟩ :=
    exists_bipartite_nearestNeighbor_index hw_symm Finset.univ hcard_univ
  have hA_ge : (P.card + 1) / 2 ≤ A.card := by
    simpa [hn_eq] using hA_card
  let grid : Finset (Fin n × ℕ) := A ×ˢ Finset.Icc 1 L
  let φ : Fin n × ℕ → E := fun p => rayStep (pt p.1) (pt (ν p.1)) ((p.2 : ℝ) * s)
  have h_pt_d : ∀ i ∈ A, ((L : ℝ) + 1) * s ≤ ‖pt (ν i) - pt i‖ ∧
      ∀ j : Fin n, j ≠ i → ‖pt (ν i) - pt i‖ ≤ ‖pt i - pt j‖ := by
    intro i hiA
    obtain ⟨hνB, hmin⟩ := hν_spec i hiA
    have hν_ne_i : ν i ≠ i := fun heq =>
      Finset.disjoint_left.mp hAB_disj hiA (heq ▸ hνB)
    have hρ_le : ρ ≤ ‖pt (ν i) - pt i‖ :=
      hsep (pt (ν i)) (hpt_mem (ν i)) (pt i) (hpt_mem i) (hpt_inj.ne hν_ne_i)
    refine ⟨hscale.trans hρ_le, fun j hji => ?_⟩
    rw [norm_sub_rev (pt (ν i)) (pt i)]
    exact hmin j (Finset.mem_univ j) hji
  have h_dist_new_old : ∀ p ∈ grid, ∀ z ∈ P, s ≤ ‖φ p - z‖ := by
    rintro ⟨i, a⟩ hp z hz
    obtain ⟨hiA, haIcc⟩ := Finset.mem_product.mp hp
    obtain ⟨ha1, haL⟩ := Finset.mem_Icc.mp haIcc
    have ha1_r : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
    have haL_r : (a : ℝ) ≤ (L : ℝ) := by exact_mod_cast haL
    obtain ⟨hd_ge, hd_min⟩ := h_pt_d i hiA
    have hd_pos : 0 < ‖pt (ν i) - pt i‖ := by nlinarith
    have ht_nonneg : 0 ≤ (a : ℝ) * s := by positivity
    by_cases hzi : z = pt i
    · subst hzi
      dsimp [φ]
      rw [norm_rayStep_sub_source _ _ ht_nonneg hd_pos]
      nlinarith
    · obtain ⟨j, rfl⟩ : ∃ j : Fin n, pt j = z :=
        ⟨e.symm ⟨z, hz⟩, congrArg Subtype.val (e.apply_symm_apply ⟨z, hz⟩)⟩
      have hji : j ≠ i := fun h => hzi (h ▸ rfl)
      have hij_ge : ‖pt (ν i) - pt i‖ ≤ ‖pt i - pt j‖ := hd_min j hji
      have htri : ‖pt i - pt j‖ ≤ ‖φ (i, a) - pt i‖ + ‖φ (i, a) - pt j‖ := by
        calc ‖pt i - pt j‖ = ‖(pt i - φ (i, a)) + (φ (i, a) - pt j)‖ := by congr 1; abel
          _ ≤ ‖pt i - φ (i, a)‖ + ‖φ (i, a) - pt j‖ := norm_add_le _ _
          _ = ‖φ (i, a) - pt i‖ + ‖φ (i, a) - pt j‖ := by rw [norm_sub_rev (pt i)]
      have hsrc : ‖φ (i, a) - pt i‖ = (a : ℝ) * s :=
        norm_rayStep_sub_source _ _ ht_nonneg hd_pos
      nlinarith
  have h_dist_new_new : ∀ p₁ ∈ grid, ∀ p₂ ∈ grid, p₁ ≠ p₂ → s ≤ ‖φ p₁ - φ p₂‖ := by
    rintro ⟨i₁, a₁⟩ hp₁ ⟨i₂, a₂⟩ hp₂ hne
    obtain ⟨hi₁A, ha₁Icc⟩ := Finset.mem_product.mp hp₁
    obtain ⟨hi₂A, ha₂Icc⟩ := Finset.mem_product.mp hp₂
    obtain ⟨_ha₁_1, ha₁_L⟩ := Finset.mem_Icc.mp ha₁Icc
    obtain ⟨_ha₂_1, ha₂_L⟩ := Finset.mem_Icc.mp ha₂Icc
    have ha₁_L_r : (a₁ : ℝ) ≤ (L : ℝ) := by exact_mod_cast ha₁_L
    have ha₂_L_r : (a₂ : ℝ) ≤ (L : ℝ) := by exact_mod_cast ha₂_L
    obtain ⟨hd₁_ge, hd₁_min⟩ := h_pt_d i₁ hi₁A
    obtain ⟨hd₂_ge, hd₂_min⟩ := h_pt_d i₂ hi₂A
    by_cases hi_eq : i₁ = i₂
    · subst hi_eq
      have ha_ne : a₁ ≠ a₂ := fun ha => hne (Prod.ext rfl ha)
      have ha_diff : (1 : ℝ) ≤ |(a₁ : ℝ) - (a₂ : ℝ)| := by
        rcases lt_or_gt_of_ne ha_ne with hlt | hgt
        · have : (a₁ : ℝ) + 1 ≤ (a₂ : ℝ) := by exact_mod_cast hlt
          rw [abs_of_neg (by linarith)]; linarith
        · have : (a₂ : ℝ) + 1 ≤ (a₁ : ℝ) := by exact_mod_cast hgt
          rw [abs_of_pos (by linarith)]; linarith
      have hd₁_pos : 0 < ‖pt (ν i₁) - pt i₁‖ := by nlinarith
      dsimp [φ]
      rw [norm_rayStep_sub_same_ray _ _ hd₁_pos, ← sub_mul, abs_mul, abs_of_pos hs]
      nlinarith
    · have hν₁B : ν i₁ ∈ B := (hν_spec i₁ hi₁A).1
      have hν₂B : ν i₂ ∈ B := (hν_spec i₂ hi₂A).1
      have hi₁_ne_ν₂ : ν i₂ ≠ i₁ := fun h =>
        Finset.disjoint_left.mp hAB_disj hi₁A (h ▸ hν₂B)
      have hi₂_ne_ν₁ : ν i₁ ≠ i₂ := fun h =>
        Finset.disjoint_left.mp hAB_disj hi₂A (h ▸ hν₁B)
      dsimp [φ]
      refine norm_sub_nearestNeighbor_ray_ge hs (by positivity) (by positivity)
        (by nlinarith) (by nlinarith)
        (hd₁_min i₂ (Ne.symm hi_eq))
        (by rw [norm_sub_rev (pt i₁)]; exact hd₂_min i₁ hi_eq)
        (hd₁_min (ν i₂) hi₁_ne_ν₂)
        (by rw [norm_sub_rev (pt (ν i₁))]; exact hd₂_min (ν i₁) hi₂_ne_ν₁)
  let newPts : Finset E := grid.image φ
  have hφ_inj : Set.InjOn φ grid := by
    intro p₁ hp₁ p₂ hp₂ heq
    by_contra hne
    have hge := h_dist_new_new p₁ hp₁ p₂ hp₂ hne
    rw [heq, sub_self, norm_zero] at hge
    linarith
  have hdisj_P_new : Disjoint P newPts := by
    rw [Finset.disjoint_right]
    intro y hy hyP
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
    have hge := h_dist_new_old p hp (φ p) hyP
    rw [sub_self, norm_zero] at hge
    linarith
  let Q : Finset E := P ∪ newPts
  refine ⟨Q, ?_, Finset.subset_union_left, ?_, ?_⟩
  · intro y hy
    rcases Finset.mem_union.mp hy with hyP | hyNew
    · exact hPΩ hyP
    · obtain ⟨⟨i, a⟩, hp, rfl⟩ := Finset.mem_image.mp hyNew
      obtain ⟨hiA, haIcc⟩ := Finset.mem_product.mp hp
      obtain ⟨_, haL⟩ := Finset.mem_Icc.mp haIcc
      have haL_r : (a : ℝ) ≤ (L : ℝ) := by exact_mod_cast haL
      obtain ⟨hd_ge, _⟩ := h_pt_d i hiA
      exact rayStep_mem_convex hΩ (hPΩ (hpt_mem i)) (hPΩ (hpt_mem (ν i)))
        (by positivity) (by nlinarith) (by nlinarith)
  · intro x hx y hy hxy
    have hρ_ge_s : s ≤ ρ := by nlinarith
    rcases Finset.mem_union.mp hx with hxP | hxNew <;>
      rcases Finset.mem_union.mp hy with hyP | hyNew
    · exact hρ_ge_s.trans (hsep x hxP y hyP hxy)
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hyNew
      rw [norm_sub_rev x]
      exact h_dist_new_old p hp x hxP
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hxNew
      exact h_dist_new_old p hp y hyP
    · obtain ⟨p₁, hp₁, rfl⟩ := Finset.mem_image.mp hxNew
      obtain ⟨p₂, hp₂, rfl⟩ := Finset.mem_image.mp hyNew
      exact h_dist_new_new p₁ hp₁ p₂ hp₂ (fun h => hxy (congrArg φ h))
  · have hIcc_card : (Finset.Icc 1 L).card = L := by
      rw [Nat.card_Icc]; omega
    have hnew_card : newPts.card = A.card * L := by
      dsimp [newPts, grid]
      rw [Finset.card_image_of_injOn hφ_inj, Finset.card_product, hIcc_card]
    rw [Finset.card_union_of_disjoint hdisj_P_new, hnew_card, Nat.mul_comm A.card L]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left L hA_ge) P.card

/-- **Geometric Optimality of the `⌈3 M / 2⌉` Threshold at `ρ = 2 * s`**:
On the `1`-dimensional convex segment `[0, 2 * s] ⊂ ℝ` (which contains the `2 * s`-separated
`2`-point set `{0, 2 * s}`), every `s`-separated finite subset `Q ⊆ [0, 2 * s]` has cardinality at
most `3 = ⌈3 * 2 / 2⌉`. -/
theorem card_separated_twoScale_interval_le_three {s : ℝ} (_hs : 0 < s)
    {Q : Finset ℝ} (hQ : (Q : Set ℝ) ⊆ Set.Icc 0 (2 * s))
    (hsep : IsSeparated s Q) :
    Q.card ≤ 3 := by
  classical
  let bucket : ℝ → Fin 3 := fun x =>
    if x < s then ⟨0, by decide⟩
    else if x < 2 * s then ⟨1, by decide⟩
    else ⟨2, by decide⟩
  have hinj : Set.InjOn bucket Q := by
    intro x hx y hy hbeq
    by_contra hxy
    have hdist := hsep x hx y hy hxy
    rw [Real.norm_eq_abs] at hdist
    obtain ⟨hx0, hx2⟩ := hQ hx
    obtain ⟨hy0, hy2⟩ := hQ hy
    dsimp [bucket] at hbeq
    by_cases hxs : x < s
    · simp only [hxs, ↓reduceIte] at hbeq
      by_cases hys : y < s
      · exact absurd hdist (not_le_of_gt (abs_lt.mpr ⟨by linarith, by linarith⟩))
      · by_cases hy2s : y < 2 * s <;> simp [hys, hy2s] at hbeq
    · by_cases hx2s : x < 2 * s
      · simp only [hxs, hx2s, ↓reduceIte] at hbeq
        by_cases hys : y < s
        · simp [hys] at hbeq
        · by_cases hy2s : y < 2 * s
          · exact absurd hdist (not_le_of_gt (abs_lt.mpr ⟨by linarith, by linarith⟩))
          · simp [hys, hy2s] at hbeq
      · simp only [hxs, hx2s, ↓reduceIte] at hbeq
        by_cases hys : y < s
        · simp [hys] at hbeq
        · by_cases hy2s : y < 2 * s
          · simp [hys, hy2s] at hbeq
          · exact hxy (by linarith)
  calc Q.card = (Q.image bucket).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (Fin 3)).card := Finset.card_le_card (Finset.subset_univ _)
    _ = 3 := by simp

end InnerProductGeometry

end TruthMines.PolyaEigenvalueConjecture
