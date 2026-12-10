import Mathlib.Logic.Equiv.Fin.Basic
import TruthMines.ProjectivePlaneOrderTwelve.BarlottiExtension
import TruthMines.ProjectivePlaneOrderTwelve.ExplicitSteinerDesigns

/-!
# Witt–Möbius `S(3, 4, 10)` Rigidity of `9`- and `10`-Subplane Caps in `S(2, 4, 40)` Designs

This module proves that any Steiner system `D : SteinerFourForty V` (`S(2, 4, 40)`) admitting a
two-bounded family `S` of at least `9` order-`3` subplanes is isomorphic to `PG(3, 3)`
(`pgThreeThree`):

1. **Pure deductive uniqueness of `S(2, 3, 9)` (`AG(2, 3)`) on `Fin 9`**
   (`exists_perm_steinerTripleNine_eq_canonical`): an explicit `9`-point frame normalization sends
   six concurrent/cross triples to `{0,1,2}, {0,3,6}, {1,3,8}, {1,5,6}, {1,4,7}, {3,4,5}`, from
   which the remaining six affine lines are forced in six unit-elimination steps.
2. **Pure deductive uniqueness of `S(3, 4, 10)` (the Möbius plane `M(3)`) on `Fin 10`**
   (`exists_perm_steinerQuadrupleTen_eq_canonical`): normalizing the derived `S(2, 3, 9)` at point
   `9` leaves only `{4, 5, 7}` as candidates for the fourth point on `{0, 1, 3, d}`; two explicit
   `Aut(AG(2, 3))` permutations send `d = 5` and `d = 7` to `d = 4`, and `17` unit-elimination
   steps force all remaining `17` blocks without branching.
3. **`10`-Subplane Reconstruction and `9`-Subplane Rigidity**
   (`ten_subplanes_iso_pgThreeThree`, `nine_or_more_subplanes_iso_pgThreeThree`,
   `card_le_eight_of_not_iso_pgThreeThree`): in any `D : SteinerFourForty V`, a `10`-element
   two-bounded family `S` partitions `V` into `10` degree-`1` apex points and `30` degree-`4`
   points forming an `S(3, 4, 10)` on `S` that uniquely determines all `130` blocks of `D`.
   Combined with `nine_subplanes_extend_to_ten`, any `D` with `9 ≤ S.card` satisfies
   `Nonempty (SteinerIso D pgThreeThree)`, so every non-`PG(3, 3)` design satisfies the sharp
   bound `S.card ≤ 8`.
-/

set_option autoImplicit false

namespace TruthMines.ProjectivePlaneOrderTwelve

open scoped BigOperators

/-! ## Section I: Uniqueness of `S(2, 3, 9)` (`AG(2, 3)`) on `Fin 9` -/

/-- Predicate for a Steiner triple system `S(2, 3, 9)` on `Fin 9`. -/
def IsSteinerTripleNine (triples : Finset (Finset (Fin 9))) : Prop :=
  (∀ ⦃T : Finset (Fin 9)⦄, T ∈ triples → T.card = 3) ∧
    ∀ ⦃a b : Fin 9⦄, a ≠ b → ∃! T : Finset (Fin 9), T ∈ triples ∧ a ∈ T ∧ b ∈ T

/-- The `12` lines of the canonical affine plane `AG(2, 3)` on `Fin 9` (`(x, y) ↦ 3x + y`). -/
def canonicalAffinePlaneThree : Finset (Finset (Fin 9)) :=
  { {0, 1, 2}, {0, 3, 6}, {0, 4, 8}, {0, 5, 7},
    {1, 3, 8}, {1, 4, 7}, {1, 5, 6},
    {2, 3, 7}, {2, 4, 6}, {2, 5, 8},
    {3, 4, 5}, {6, 7, 8} }

lemma card_of_isSteinerTripleNine {triples : Finset (Finset (Fin 9))}
    (hT : IsSteinerTripleNine triples) : triples.card = 12 := by
  let ordPairs : Finset (Fin 9 × Fin 9) :=
    (Finset.univ ×ˢ Finset.univ).filter (fun p => p.1 ≠ p.2)
  let bp : Finset (Fin 9) → Finset (Fin 9 × Fin 9) := fun T =>
    (T ×ˢ T).filter (fun p => p.1 ≠ p.2)
  have hunion : triples.biUnion bp = ordPairs := by
    ext ⟨a, b⟩
    simp only [bp, ordPairs, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, -, -, hab⟩; exact hab
    · intro hab
      obtain ⟨T, ⟨hm, ha, hb⟩, -⟩ := hT.2 hab
      exact ⟨T, hm, ⟨ha, hb⟩, hab⟩
  have hdisj : Set.PairwiseDisjoint (↑triples) bp := by
    intro T₁ h1 T₂ h2 hne
    change Disjoint (bp T₁) (bp T₂)
    rw [Finset.disjoint_left]
    intro ⟨a, b⟩ hp1 hp2
    simp only [bp, Finset.mem_filter, Finset.mem_product] at hp1 hp2
    obtain ⟨T₀, -, huniq⟩ := hT.2 hp1.2
    exact hne ((huniq T₁ ⟨h1, hp1.1.1, hp1.1.2⟩).trans (huniq T₂ ⟨h2, hp2.1.1, hp2.1.2⟩).symm)
  have hlhs : (triples.biUnion bp).card = triples.card * 6 := by
    rw [Finset.card_biUnion hdisj]
    have h6 : ∀ T ∈ triples, (bp T).card = 6 := by
      intro T hm
      rw [SteinerFourForty.card_offDiagPairs, hT.1 hm]
    rw [Finset.sum_const_nat h6]
  have hrhs : ordPairs.card = 72 := by
    rw [SteinerFourForty.card_offDiagPairs, Finset.card_univ, Fintype.card_fin]
  rw [hunion, hrhs] at hlhs
  omega

lemma map_isSteinerTripleNine (σ : Equiv.Perm (Fin 9)) {triples : Finset (Finset (Fin 9))}
    (hT : IsSteinerTripleNine triples) :
    IsSteinerTripleNine (triples.image (fun T => T.image σ)) := by
  refine ⟨?_, ?_⟩
  · intro T hTm
    rcases Finset.mem_image.mp hTm with ⟨T₀, hT₀, rfl⟩
    rw [Finset.card_image_of_injective _ σ.injective, hT.1 hT₀]
  · intro a b hab
    have hab' : σ.symm a ≠ σ.symm b := fun h => hab (σ.symm.injective h)
    obtain ⟨T₀, ⟨hT₀, ha₀, hb₀⟩, huniq⟩ := hT.2 hab'
    refine ⟨T₀.image σ, ⟨Finset.mem_image.mpr ⟨T₀, hT₀, rfl⟩,
      Finset.mem_image.mpr ⟨σ.symm a, ha₀, by simp⟩,
      Finset.mem_image.mpr ⟨σ.symm b, hb₀, by simp⟩⟩, ?_⟩
    rintro T ⟨hTm, haT, hbT⟩
    rcases Finset.mem_image.mp hTm with ⟨T₁, hT₁, rfl⟩
    rcases Finset.mem_image.mp haT with ⟨x, hx, hxa⟩
    rcases Finset.mem_image.mp hbT with ⟨y, hy, hyb⟩
    have hx' : σ.symm a ∈ T₁ := by simpa [← hxa] using hx
    have hy' : σ.symm b ∈ T₁ := by simpa [← hyb] using hy
    rw [huniq T₁ ⟨hT₁, hx', hy'⟩]

lemma thirdPointOfTriple {T : Finset (Fin 9)} (hcard : T.card = 3) {a b : Fin 9}
    (ha : a ∈ T) (hb : b ∈ T) (hab : a ≠ b) :
    ∃ c : Fin 9, c ≠ a ∧ c ≠ b ∧ T = {a, b, c} := by
  have hsub : ({a, b} : Finset (Fin 9)) ⊆ T := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have hsdiff1 : (T \ {a, b}).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub, hcard, Finset.card_pair hab]
  obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hsdiff1
  have hc_mem : c ∈ T \ {a, b} := by rw [hc_eq]; simp
  rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hc_mem
  have hsub3 : ({a, b, c} : Finset (Fin 9)) ⊆ T := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc_mem.1
  have hcard3 : ({a, b, c} : Finset (Fin 9)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair (Ne.symm hc_mem.2.2)]
    simp [hab, Ne.symm hc_mem.2.1]
  refine ⟨c, hc_mem.2.1, hc_mem.2.2, (Finset.eq_of_subset_of_card_le hsub3 (by omega)).symm⟩

/-- Two distinct triples of `triples` sharing `p` cannot share any other point `r ≠ p`. -/
lemma disjoint_of_share_one {triples : Finset (Finset (Fin 9))} (hT : IsSteinerTripleNine triples)
    {T₁ T₂ : Finset (Fin 9)} (h1 : T₁ ∈ triples) (h2 : T₂ ∈ triples) (hne : T₁ ≠ T₂)
    {p r : Fin 9} (hp1 : p ∈ T₁) (hp2 : p ∈ T₂) (hr2 : r ∈ T₂) (hr_ne_p : r ≠ p) :
    r ∉ T₁ := by
  intro hr1
  obtain ⟨_, -, huniq⟩ := hT.2 (Ne.symm hr_ne_p)
  exact hne ((huniq T₁ ⟨h1, hp1, hr1⟩).trans (huniq T₂ ⟨h2, hp2, hr2⟩).symm)

/-- Unit-elimination step for `S(2, 3, 9)`: if every point `x ∉ {a, b, c}` already shares a known
triple of `triples` with `a` (excluding `b`) or with `b` (excluding `a`), then `{a, b, c} ∈ triples`. -/
lemma forced_triple_of_elimination {triples known : Finset (Finset (Fin 9))}
    (hT : IsSteinerTripleNine triples) (hsub : known ⊆ triples) {a b c : Fin 9}
    (helim : a ≠ b ∧ c ≠ a ∧ c ≠ b ∧
      ∀ x : Fin 9, x ≠ a → x ≠ b → x ≠ c →
        ∃ T' ∈ known, (a ∈ T' ∧ x ∈ T' ∧ b ∉ T') ∨ (b ∈ T' ∧ x ∈ T' ∧ a ∉ T')) :
    ({a, b, c} : Finset (Fin 9)) ∈ triples := by
  obtain ⟨T, ⟨hm, ha, hb⟩, -⟩ := hT.2 helim.1
  obtain ⟨x, hxa, hxb, rfl⟩ := thirdPointOfTriple (hT.1 hm) ha hb helim.1
  by_cases hxc : x = c
  · subst hxc; exact hm
  · exfalso
    obtain ⟨T', hT'k, hcase⟩ := helim.2.2.2 x hxa hxb hxc
    rcases hcase with ⟨ha', hx', hnb⟩ | ⟨hb', hx', hna⟩
    · obtain ⟨_, -, huniq⟩ := hT.2 (Ne.symm hxa)
      have hEq : ({a, b, x} : Finset (Fin 9)) = T' :=
        (huniq {a, b, x} ⟨hm, by simp, by simp⟩).trans (huniq T' ⟨hsub hT'k, ha', hx'⟩).symm
      exact hnb (hEq ▸ by simp)
    · obtain ⟨_, -, huniq⟩ := hT.2 (Ne.symm hxb)
      have hEq : ({a, b, x} : Finset (Fin 9)) = T' :=
        (huniq {a, b, x} ⟨hm, by simp, by simp⟩).trans (huniq T' ⟨hsub hT'k, hb', hx'⟩).symm
      exact hna (hEq ▸ by simp)

/-- Six-step unit-elimination lemma: any `S(2, 3, 9)` on `Fin 9` containing the six frame triples
`{0,1,2}, {0,3,6}, {1,3,8}, {1,5,6}, {1,4,7}, {3,4,5}` equals `canonicalAffinePlaneThree`. -/
lemma eq_canonicalAffinePlaneThree_of_six_triples {mapped : Finset (Finset (Fin 9))}
    (hmapped : IsSteinerTripleNine mapped)
    (h1 : ({0, 1, 2} : Finset (Fin 9)) ∈ mapped)
    (h2 : ({0, 3, 6} : Finset (Fin 9)) ∈ mapped)
    (h3 : ({1, 3, 8} : Finset (Fin 9)) ∈ mapped)
    (h4 : ({1, 5, 6} : Finset (Fin 9)) ∈ mapped)
    (h5 : ({1, 4, 7} : Finset (Fin 9)) ∈ mapped)
    (h6 : ({3, 4, 5} : Finset (Fin 9)) ∈ mapped) :
    mapped = canonicalAffinePlaneThree := by
  have hk₀ : ({ {0, 1, 2}, {0, 3, 6}, {1, 3, 8}, {1, 5, 6}, {1, 4, 7}, {3, 4, 5} } :
      Finset (Finset (Fin 9))) ⊆ mapped := by
    intro T hTm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hTm
    rcases hTm with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have h7 : ({2, 3, 7} : Finset (Fin 9)) ∈ mapped :=
    forced_triple_of_elimination hmapped hk₀ (by decide)
  have hk₁ := Finset.insert_subset h7 hk₀
  have h8 : ({0, 4, 8} : Finset (Fin 9)) ∈ mapped :=
    forced_triple_of_elimination hmapped hk₁ (by decide)
  have hk₂ := Finset.insert_subset h8 hk₁
  have h9 : ({2, 4, 6} : Finset (Fin 9)) ∈ mapped :=
    forced_triple_of_elimination hmapped hk₂ (by decide)
  have hk₃ := Finset.insert_subset h9 hk₂
  have h10 : ({0, 5, 7} : Finset (Fin 9)) ∈ mapped :=
    forced_triple_of_elimination hmapped hk₃ (by decide)
  have hk₄ := Finset.insert_subset h10 hk₃
  have h11 : ({2, 5, 8} : Finset (Fin 9)) ∈ mapped :=
    forced_triple_of_elimination hmapped hk₄ (by decide)
  have hk₅ := Finset.insert_subset h11 hk₄
  have h12 : ({6, 7, 8} : Finset (Fin 9)) ∈ mapped :=
    forced_triple_of_elimination hmapped hk₅ (by decide)
  have hcanon_sub : canonicalAffinePlaneThree ⊆ mapped := by
    intro T hTm
    simp only [canonicalAffinePlaneThree, Finset.mem_insert, Finset.mem_singleton] at hTm
    rcases hTm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      assumption
  have hcanon_card : canonicalAffinePlaneThree.card = 12 := by decide
  exact (Finset.eq_of_subset_of_card_le hcanon_sub
    (by rw [card_of_isSteinerTripleNine hmapped, hcanon_card])).symm

/-- Every `S(2, 3, 9)` on `Fin 9` can be mapped by a permutation `σ : Equiv.Perm (Fin 9)` onto
`canonicalAffinePlaneThree`. -/
theorem exists_perm_steinerTripleNine_eq_canonical {triples : Finset (Finset (Fin 9))}
    (hT : IsSteinerTripleNine triples) :
    ∃ σ : Equiv.Perm (Fin 9),
      triples.image (fun T => T.image σ) = canonicalAffinePlaneThree := by
  have h01 : (0 : Fin 9) ≠ 1 := by decide
  obtain ⟨Th, ⟨hTh, h0Th, h1Th⟩, -⟩ := hT.2 h01
  obtain ⟨a_two, ha2_ne0, ha2_ne1, hTh_eq⟩ := thirdPointOfTriple (hT.1 hTh) h0Th h1Th h01
  have ha2Th : a_two ∈ Th := hTh_eq ▸ by simp
  -- Pick b_one ∉ Th
  have hex_b1 : ((Finset.univ : Finset (Fin 9)) \ Th).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin, hT.1 hTh]
    omega
  obtain ⟨b_one, hb1_sd⟩ := hex_b1
  have hb1_not_Th : b_one ∉ Th := (Finset.mem_sdiff.mp hb1_sd).2
  have hb1_ne0 : b_one ≠ 0 := fun h => hb1_not_Th (h ▸ h0Th)
  have hb1_ne1 : b_one ≠ 1 := fun h => hb1_not_Th (h ▸ h1Th)
  have hb1_nea2 : b_one ≠ a_two := fun h => hb1_not_Th (h ▸ ha2Th)
  -- Vertical triple Tv = {0, b_one, b_two}
  obtain ⟨Tv, ⟨hTv, h0Tv, hb1Tv⟩, -⟩ := hT.2 (Ne.symm hb1_ne0)
  obtain ⟨b_two, hb2_ne0, hb2_neb1, hTv_eq⟩ :=
    thirdPointOfTriple (hT.1 hTv) h0Tv hb1Tv (Ne.symm hb1_ne0)
  have hb2Tv : b_two ∈ Tv := hTv_eq ▸ by simp
  have hTh_ne_Tv : Th ≠ Tv := fun h => hb1_not_Th (h ▸ hb1Tv)
  have hb2_not_Th : b_two ∉ Th :=
    disjoint_of_share_one hT hTh hTv hTh_ne_Tv h0Th h0Tv hb2Tv hb2_ne0
  have hb2_ne1 : b_two ≠ 1 := fun h => hb2_not_Th (h ▸ h1Th)
  have hb2_nea2 : b_two ≠ a_two := fun h => hb2_not_Th (h ▸ ha2Th)
  have h1_not_Tv : (1 : Fin 9) ∉ Tv :=
    disjoint_of_share_one hT hTv hTh hTh_ne_Tv.symm h0Tv h0Th h1Th (Ne.symm h01)
  -- First cross triple Tc1 = {1, b_one, u_one}
  obtain ⟨Tc1, ⟨hTc1, h1Tc1, hb1Tc1⟩, -⟩ := hT.2 (Ne.symm hb1_ne1)
  obtain ⟨u_one, hu1_ne1, hu1_neb1, hTc1_eq⟩ :=
    thirdPointOfTriple (hT.1 hTc1) h1Tc1 hb1Tc1 (Ne.symm hb1_ne1)
  have hu1Tc1 : u_one ∈ Tc1 := hTc1_eq ▸ by simp
  have hTh_ne_Tc1 : Th ≠ Tc1 := fun h => hb1_not_Th (h ▸ hb1Tc1)
  have hTv_ne_Tc1 : Tv ≠ Tc1 := fun h => h1_not_Tv (h ▸ h1Tc1)
  have hu1_not_Th : u_one ∉ Th :=
    disjoint_of_share_one hT hTh hTc1 hTh_ne_Tc1 h1Th h1Tc1 hu1Tc1 hu1_ne1
  have hu1_not_Tv : u_one ∉ Tv :=
    disjoint_of_share_one hT hTv hTc1 hTv_ne_Tc1 hb1Tv hb1Tc1 hu1Tc1 hu1_neb1
  have hu1_ne0 : u_one ≠ 0 := fun h => hu1_not_Th (h ▸ h0Th)
  have hu1_nea2 : u_one ≠ a_two := fun h => hu1_not_Th (h ▸ ha2Th)
  have hu1_neb2 : u_one ≠ b_two := fun h => hu1_not_Tv (h ▸ hb2Tv)
  have hb2_not_Tc1 : b_two ∉ Tc1 :=
    disjoint_of_share_one hT hTc1 hTv hTv_ne_Tc1.symm hb1Tc1 hb1Tv hb2Tv hb2_neb1
  -- Second cross triple Tc2 = {1, b_two, u_two}
  obtain ⟨Tc2, ⟨hTc2, h1Tc2, hb2Tc2⟩, -⟩ := hT.2 (Ne.symm hb2_ne1)
  obtain ⟨u_two, hu2_ne1, hu2_neb2, hTc2_eq⟩ :=
    thirdPointOfTriple (hT.1 hTc2) h1Tc2 hb2Tc2 (Ne.symm hb2_ne1)
  have hu2Tc2 : u_two ∈ Tc2 := hTc2_eq ▸ by simp
  have hTh_ne_Tc2 : Th ≠ Tc2 := fun h => hb2_not_Th (h ▸ hb2Tc2)
  have hTv_ne_Tc2 : Tv ≠ Tc2 := fun h => h1_not_Tv (h ▸ h1Tc2)
  have hTc1_ne_Tc2 : Tc1 ≠ Tc2 := fun h => hb2_not_Tc1 (h ▸ hb2Tc2)
  have hu2_not_Th : u_two ∉ Th :=
    disjoint_of_share_one hT hTh hTc2 hTh_ne_Tc2 h1Th h1Tc2 hu2Tc2 hu2_ne1
  have hu2_not_Tv : u_two ∉ Tv :=
    disjoint_of_share_one hT hTv hTc2 hTv_ne_Tc2 hb2Tv hb2Tc2 hu2Tc2 hu2_neb2
  have hu2_not_Tc1 : u_two ∉ Tc1 :=
    disjoint_of_share_one hT hTc1 hTc2 hTc1_ne_Tc2 h1Tc1 h1Tc2 hu2Tc2 hu2_ne1
  have hu2_ne0 : u_two ≠ 0 := fun h => hu2_not_Th (h ▸ h0Th)
  have hu2_nea2 : u_two ≠ a_two := fun h => hu2_not_Th (h ▸ ha2Th)
  have hu2_neb1 : u_two ≠ b_one := fun h => hu2_not_Tv (h ▸ hb1Tv)
  have hu2_neu1 : u_two ≠ u_one := fun h => hu2_not_Tc1 (h ▸ hu1Tc1)
  -- Residual 2-point set Finset.univ \ usedSeven
  let listSeven : List (Fin 9) := [0, 1, a_two, b_one, b_two, u_one, u_two]
  have hnodup7 : listSeven.Nodup := by
    simp only [listSeven, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨h01, Ne.symm ha2_ne0, Ne.symm hb1_ne0, Ne.symm hb2_ne0,
        Ne.symm hu1_ne0, Ne.symm hu2_ne0⟩,
      ⟨Ne.symm ha2_ne1, Ne.symm hb1_ne1, Ne.symm hb2_ne1, Ne.symm hu1_ne1, Ne.symm hu2_ne1⟩,
      ⟨Ne.symm hb1_nea2, Ne.symm hb2_nea2, Ne.symm hu1_nea2, Ne.symm hu2_nea2⟩,
      ⟨Ne.symm hb2_neb1, Ne.symm hu1_neb1, Ne.symm hu2_neb1⟩,
      ⟨Ne.symm hu1_neb2, Ne.symm hu2_neb2⟩,
      Ne.symm hu2_neu1⟩
  let usedSeven : Finset (Fin 9) := listSeven.toFinset
  have hTh_sub_used : Th ⊆ usedSeven := by
    intro z hz; rw [hTh_eq] at hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> simp [usedSeven, listSeven]
  have hTc1_sub_used : Tc1 ⊆ usedSeven := by
    intro z hz; rw [hTc1_eq] at hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> simp [usedSeven, listSeven]
  have hTc2_sub_used : Tc2 ⊆ usedSeven := by
    intro z hz; rw [hTc2_eq] at hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> simp [usedSeven, listSeven]
  have hused_card : usedSeven.card = 7 := by
    rw [List.toFinset_card_of_nodup hnodup7]; rfl
  let remTwo : Finset (Fin 9) := Finset.univ \ usedSeven
  have hrem_card : remTwo.card = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      hused_card]
  obtain ⟨r_one, r_two, hr_ne, hrem_eq⟩ := Finset.card_eq_two.mp hrem_card
  have hr1_not_used : r_one ∉ usedSeven := by
    have : r_one ∈ remTwo := by rw [hrem_eq]; simp
    exact (Finset.mem_sdiff.mp this).2
  have hr2_not_used : r_two ∉ usedSeven := by
    have : r_two ∈ remTwo := by rw [hrem_eq]; simp
    exact (Finset.mem_sdiff.mp this).2
  have hr1_not_Th : r_one ∉ Th := fun h => hr1_not_used (hTh_sub_used h)
  have hr1_not_Tc1 : r_one ∉ Tc1 := fun h => hr1_not_used (hTc1_sub_used h)
  have hr1_not_Tc2 : r_one ∉ Tc2 := fun h => hr1_not_used (hTc2_sub_used h)
  have hr1_ne1 : (1 : Fin 9) ≠ r_one := fun h => hr1_not_Th (h ▸ h1Th)
  -- Fourth triple through 1: Tr = {1, r_one, r_two}
  obtain ⟨Tr, ⟨hTr, h1Tr, hr1Tr⟩, -⟩ := hT.2 hr1_ne1
  obtain ⟨z_rem, hz_ne1, hz_ner1, hTr_eq⟩ := thirdPointOfTriple (hT.1 hTr) h1Tr hr1Tr hr1_ne1
  have hzTr : z_rem ∈ Tr := hTr_eq ▸ by simp
  have hz_not_Th : z_rem ∉ Th :=
    disjoint_of_share_one hT hTh hTr (fun h => hr1_not_Th (h ▸ hr1Tr)) h1Th h1Tr hzTr hz_ne1
  have hz_not_Tc1 : z_rem ∉ Tc1 :=
    disjoint_of_share_one hT hTc1 hTr (fun h => hr1_not_Tc1 (h ▸ hr1Tr)) h1Tc1 h1Tr hzTr hz_ne1
  have hz_not_Tc2 : z_rem ∉ Tc2 :=
    disjoint_of_share_one hT hTc2 hTr (fun h => hr1_not_Tc2 (h ▸ hr1Tr)) h1Tc2 h1Tr hzTr hz_ne1
  have hz_not_used : z_rem ∉ usedSeven := by
    simp only [usedSeven, listSeven, List.mem_toFinset, List.mem_cons, List.not_mem_nil,
      or_false, not_or]
    exact ⟨fun h => hz_not_Th (h ▸ h0Th), hz_ne1, fun h => hz_not_Th (h ▸ ha2Th),
      fun h => hz_not_Tc1 (h ▸ hb1Tc1), fun h => hz_not_Tc2 (h ▸ hb2Tc2),
      fun h => hz_not_Tc1 (h ▸ hu1Tc1), fun h => hz_not_Tc2 (h ▸ hu2Tc2)⟩
  have hz_eq_r2 : z_rem = r_two := by
    have : z_rem ∈ remTwo := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hz_not_used⟩
    rw [hrem_eq, Finset.mem_insert, Finset.mem_singleton] at this
    exact this.resolve_left hz_ner1
  have hTr_r12 : Tr = {1, r_one, r_two} := hz_eq_r2 ▸ hTr_eq
  have hr2Tr : r_two ∈ Tr := hTr_r12 ▸ by simp
  -- Diagonal selector triple Td = {b_one, u_two, u_three}
  obtain ⟨Td, ⟨hTd, hb1Td, hu2Td⟩, -⟩ := hT.2 (Ne.symm hu2_neb1)
  obtain ⟨u_three, hu3_neb1, hu3_neu2, hTd_eq⟩ :=
    thirdPointOfTriple (hT.1 hTd) hb1Td hu2Td (Ne.symm hu2_neb1)
  have hu3Td : u_three ∈ Td := hTd_eq ▸ by simp
  have hu3_not_Tv : u_three ∉ Tv :=
    disjoint_of_share_one hT hTv hTd (fun h => hu2_not_Tv (h ▸ hu2Td)) hb1Tv hb1Td hu3Td hu3_neb1
  have hu3_not_Tc1 : u_three ∉ Tc1 :=
    disjoint_of_share_one hT hTc1 hTd (fun h => hu2_not_Tc1 (h ▸ hu2Td)) hb1Tc1 hb1Td hu3Td hu3_neb1
  have hu3_nea2 : u_three ≠ a_two := by
    intro hEq_a2
    have ha2Td : a_two ∈ Td := hEq_a2 ▸ hu3Td
    have hr1_not_Tv : r_one ∉ Tv := by
      rw [hTv_eq]
      simp [show r_one ≠ 0 from fun h => hr1_not_Th (h ▸ h0Th),
        show r_one ≠ b_one from fun h => hr1_not_Tc1 (h ▸ hb1Tc1),
        show r_one ≠ b_two from fun h => hr1_not_Tc2 (h ▸ hb2Tc2)]
    have hr1_not_Td : r_one ∉ Td := by
      rw [hTd_eq, hEq_a2]
      simp [show r_one ≠ b_one from fun h => hr1_not_Tc1 (h ▸ hb1Tc1),
        show r_one ≠ u_two from fun h => hr1_not_Tc2 (h ▸ hu2Tc2),
        show r_one ≠ a_two from fun h => hr1_not_Th (h ▸ ha2Th)]
    have hb1_ner1 : b_one ≠ r_one := fun h => hr1_not_Tc1 (h ▸ hb1Tc1)
    obtain ⟨Tq, ⟨hTq, hb1Tq, hr1Tq⟩, -⟩ := hT.2 hb1_ner1
    obtain ⟨w, hw_neb1, hw_ner1, hTq_eq⟩ := thirdPointOfTriple (hT.1 hTq) hb1Tq hr1Tq hb1_ner1
    have hwTq : w ∈ Tq := hTq_eq ▸ by simp
    have hw_not_Tv : w ∉ Tv :=
      disjoint_of_share_one hT hTv hTq (fun h => hr1_not_Tv (h ▸ hr1Tq)) hb1Tv hb1Tq hwTq hw_neb1
    have hw_not_Tc1 : w ∉ Tc1 :=
      disjoint_of_share_one hT hTc1 hTq (fun h => hr1_not_Tc1 (h ▸ hr1Tq)) hb1Tc1 hb1Tq hwTq hw_neb1
    have hw_not_Td : w ∉ Td :=
      disjoint_of_share_one hT hTd hTq (fun h => hr1_not_Td (h ▸ hr1Tq)) hb1Td hb1Tq hwTq hw_neb1
    have hw_not_used : w ∉ usedSeven := by
      simp only [usedSeven, listSeven, List.mem_toFinset, List.mem_cons, List.not_mem_nil,
        or_false, not_or]
      exact ⟨fun h => hw_not_Tv (h ▸ h0Tv), fun h => hw_not_Tc1 (h ▸ h1Tc1),
        fun h => hw_not_Td (h ▸ ha2Td), hw_neb1, fun h => hw_not_Tv (h ▸ hb2Tv),
        fun h => hw_not_Tc1 (h ▸ hu1Tc1), fun h => hw_not_Td (h ▸ hu2Td)⟩
    have hw_eq_r2 : w = r_two := by
      have : w ∈ remTwo := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hw_not_used⟩
      rw [hrem_eq, Finset.mem_insert, Finset.mem_singleton] at this
      exact this.resolve_left hw_ner1
    have hr2Tq : r_two ∈ Tq := hw_eq_r2 ▸ hwTq
    have hTq_ne_Tr : Tq ≠ Tr := by
      intro hEq_qr
      have hb1Tr : b_one ∈ Tr := hEq_qr ▸ hb1Tq
      rw [hTr_r12] at hb1Tr
      simp [hb1_ne1, hb1_ner1,
        show b_one ≠ r_two from fun h => hr2_not_used (h ▸ hTc1_sub_used hb1Tc1)] at hb1Tr
    exact disjoint_of_share_one hT hTr hTq hTq_ne_Tr.symm hr1Tr hr1Tq hr2Tq (Ne.symm hr_ne) hr2Tr
  have hu3_not_used : u_three ∉ usedSeven := by
    simp only [usedSeven, listSeven, List.mem_toFinset, List.mem_cons, List.not_mem_nil,
      or_false, not_or]
    exact ⟨fun h => hu3_not_Tv (h ▸ h0Tv), fun h => hu3_not_Tc1 (h ▸ h1Tc1), hu3_nea2,
      hu3_neb1, fun h => hu3_not_Tv (h ▸ hb2Tv), fun h => hu3_not_Tc1 (h ▸ hu1Tc1), hu3_neu2⟩
  let u_four : Fin 9 := if u_three = r_one then r_two else r_one
  have hu3_in_rem : u_three = r_one ∨ u_three = r_two := by
    have : u_three ∈ remTwo := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu3_not_used⟩
    rw [hrem_eq, Finset.mem_insert, Finset.mem_singleton] at this
    exact this
  have hu4_not_used : u_four ∉ usedSeven := by
    dsimp only [u_four]
    split_ifs
    · exact hr2_not_used
    · exact hr1_not_used
  have hu3_ne_u4 : u_three ≠ u_four := by
    dsimp only [u_four]
    rcases hu3_in_rem with h31 | h32
    · rw [h31]; simp [hr_ne]
    · rw [h32]; simp [Ne.symm hr_ne]
  have hTr_u34 : ({1, u_three, u_four} : Finset (Fin 9)) = Tr := by
    rw [hTr_r12]
    dsimp only [u_four]
    rcases hu3_in_rem with h31 | h32
    · rw [h31]; simp
    · rw [h32]
      have hite : (if r_two = r_one then r_two else r_one) = r_one := by simp [Ne.symm hr_ne]
      rw [hite, Finset.pair_comm]
  let frameList : List (Fin 9) := [0, 1, a_two, b_one, u_three, u_two, b_two, u_four, u_one]
  have hnodup9 : frameList.Nodup := by
    have hu3_mem : ∀ x ∈ listSeven, u_three ≠ x :=
      fun x hx h => hu3_not_used (h ▸ List.mem_toFinset.mpr hx)
    have hu4_mem : ∀ x ∈ listSeven, u_four ≠ x :=
      fun x hx h => hu4_not_used (h ▸ List.mem_toFinset.mpr hx)
    simp only [listSeven, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hu3_mem hu4_mem
    simp only [listSeven, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true] at hnodup7
    simp only [frameList, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨hnodup7.1.1, hnodup7.1.2.1, hnodup7.1.2.2.1, Ne.symm hu3_mem.1,
        hnodup7.1.2.2.2.2.2, hnodup7.1.2.2.2.1, Ne.symm hu4_mem.1, hnodup7.1.2.2.2.2.1⟩,
      ⟨hnodup7.2.1.1, hnodup7.2.1.2.1, Ne.symm hu3_mem.2.1, hnodup7.2.1.2.2.2.2,
        hnodup7.2.1.2.2.1, Ne.symm hu4_mem.2.1, hnodup7.2.1.2.2.2.1⟩,
      ⟨hnodup7.2.2.1.1, Ne.symm hu3_mem.2.2.1, hnodup7.2.2.1.2.2.2,
        hnodup7.2.2.1.2.1, Ne.symm hu4_mem.2.2.1, hnodup7.2.2.1.2.2.1⟩,
      ⟨Ne.symm hu3_mem.2.2.2.1, hnodup7.2.2.2.1.2.2, hnodup7.2.2.2.1.1,
        Ne.symm hu4_mem.2.2.2.1, hnodup7.2.2.2.1.2.1⟩,
      ⟨hu3_mem.2.2.2.2.2.2, hu3_mem.2.2.2.2.1, hu3_ne_u4, hu3_mem.2.2.2.2.2.1⟩,
      ⟨Ne.symm hnodup7.2.2.2.2.1.2, Ne.symm hu4_mem.2.2.2.2.2.2, Ne.symm hnodup7.2.2.2.2.2⟩,
      ⟨Ne.symm hu4_mem.2.2.2.2.1, hnodup7.2.2.2.2.1.1⟩,
      hu4_mem.2.2.2.2.2.1⟩
  let frameFn : Fin 9 → Fin 9 := fun i => frameList.get ⟨i.val, by simp [frameList]⟩
  have hframe_inj : Function.Injective frameFn :=
    fun i j hij => Fin.ext (Fin.mk.inj ((hnodup9.get_inj_iff).mp hij))
  let σ : Equiv.Perm (Fin 9) :=
    (Equiv.ofBijective frameFn (Finite.injective_iff_bijective.mp hframe_inj)).symm
  have hσ_app : ∀ i : Fin 9, σ (frameFn i) = i := Equiv.symm_apply_apply _
  have hσ0 : σ 0 = 0 := hσ_app 0
  have hσ1 : σ 1 = 1 := hσ_app 1
  have hσ2 : σ a_two = 2 := hσ_app 2
  have hσ3 : σ b_one = 3 := hσ_app 3
  have hσ4 : σ u_three = 4 := hσ_app 4
  have hσ5 : σ u_two = 5 := hσ_app 5
  have hσ6 : σ b_two = 6 := hσ_app 6
  have hσ7 : σ u_four = 7 := hσ_app 7
  have hσ8 : σ u_one = 8 := hσ_app 8
  refine ⟨σ, eq_canonicalAffinePlaneThree_of_six_triples (map_isSteinerTripleNine σ hT)
    ?_ ?_ ?_ ?_ ?_ ?_⟩
  · refine Finset.mem_image.mpr ⟨Th, hTh, ?_⟩; rw [hTh_eq]; simp [hσ0, hσ1, hσ2]
  · refine Finset.mem_image.mpr ⟨Tv, hTv, ?_⟩; rw [hTv_eq]; simp [hσ0, hσ3, hσ6]
  · refine Finset.mem_image.mpr ⟨Tc1, hTc1, ?_⟩; rw [hTc1_eq]; simp [hσ1, hσ3, hσ8]
  · refine Finset.mem_image.mpr ⟨Tc2, hTc2, ?_⟩
    rw [hTc2_eq]; simp [hσ1, hσ5, hσ6, Finset.pair_comm]
  · refine Finset.mem_image.mpr ⟨Tr, hTr, ?_⟩; rw [← hTr_u34]; simp [hσ1, hσ4, hσ7]
  · refine Finset.mem_image.mpr ⟨Td, hTd, ?_⟩
    rw [hTd_eq]; simp [hσ3, hσ4, hσ5, Finset.pair_comm]

/-! ## Section II: Uniqueness of the Witt–Möbius Design `S(3, 4, 10)` on `Fin 10` -/

/-- Predicate for a Steiner quadruple system `S(3, 4, 10)` on `Fin 10`. -/
def IsSteinerQuadrupleTen (quads : Finset (Finset (Fin 10))) : Prop :=
  (∀ ⦃Q : Finset (Fin 10)⦄, Q ∈ quads → Q.card = 4) ∧
    ∀ ⦃a b c : Fin 10⦄, a ≠ b → a ≠ c → b ≠ c →
      ∃! Q : Finset (Fin 10), Q ∈ quads ∧ a ∈ Q ∧ b ∈ Q ∧ c ∈ Q

/-- Decode a `10`-bit `Nat` mask into a subset of `Fin 10`. -/
def maskTenToFinset (m : ℕ) : Finset (Fin 10) :=
  Finset.univ.filter (fun x : Fin 10 => m.testBit x.val)

@[simp]
lemma mem_maskTenToFinset {m : ℕ} {x : Fin 10} :
    x ∈ maskTenToFinset m ↔ m.testBit x.val = true := by
  simp [maskTenToFinset]

lemma maskTenToFinset_inter (m₁ m₂ : ℕ) :
    maskTenToFinset m₁ ∩ maskTenToFinset m₂ = maskTenToFinset (m₁ &&& m₂) := by
  ext x; simp [maskTenToFinset, Nat.testBit_and]

lemma card_maskTenToFinset (m : ℕ) : (maskTenToFinset m).card = countBits 10 m := by
  have himg : (maskTenToFinset m).image Fin.val =
      (Finset.range 10).filter (fun i => m.testBit i) := by
    ext i
    simp only [maskTenToFinset, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_range, Fin.exists_iff]
    exact ⟨fun ⟨a, ha, htb, hEq⟩ => hEq ▸ ⟨ha, htb⟩, fun ⟨hi, htb⟩ => ⟨i, hi, htb, rfl⟩⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, card_range_filter_testBit]

/-- The `30` `10`-bit masks of the canonical Witt–Möbius design `S(3, 4, 10)` on `Fin 10`. -/
def wittThirtyMasks : List ℕ := [
  0x207, 0x1b, 0x123, 0xc3, 0x2d, 0x95, 0x145, 0x249, 0x189, 0x71,
  0x311, 0x2a1, 0x4e, 0x36, 0x186, 0xaa, 0x30a, 0x152, 0x292, 0x262,
  0x11c, 0x28c, 0x254, 0xe4, 0x324, 0x238, 0xd8, 0x168, 0x1b0, 0x3c0
]

/-- The `12` `10`-bit masks of `AG(2, 3) ∪ {9}` inside `wittThirtyMasks`. -/
def affineWithNineMasks : List ℕ := [
  0x207, 0x249, 0x311, 0x2a1, 0x30a, 0x292, 0x262, 0x28c, 0x254, 0x324, 0x238, 0x3c0
]

/-- The canonical Witt–Möbius design `S(3, 4, 10)` on `Fin 10`. -/
def canonicalWittQuadruples : Finset (Finset (Fin 10)) :=
  wittThirtyMasks.toFinset.image maskTenToFinset

lemma map_isSteinerQuadrupleTen (π : Equiv.Perm (Fin 10)) {quads : Finset (Finset (Fin 10))}
    (hQ : IsSteinerQuadrupleTen quads) :
    IsSteinerQuadrupleTen (quads.image (fun Q => Q.image π)) := by
  refine ⟨?_, ?_⟩
  · intro Q hQm
    rcases Finset.mem_image.mp hQm with ⟨Q₀, hQ₀, rfl⟩
    rw [Finset.card_image_of_injective _ π.injective, hQ.1 hQ₀]
  · intro a b c hab hac hbc
    have hab' : π.symm a ≠ π.symm b := fun h => hab (π.symm.injective h)
    have hac' : π.symm a ≠ π.symm c := fun h => hac (π.symm.injective h)
    have hbc' : π.symm b ≠ π.symm c := fun h => hbc (π.symm.injective h)
    obtain ⟨Q₀, ⟨hQ₀, ha₀, hb₀, hc₀⟩, huniq⟩ := hQ.2 hab' hac' hbc'
    refine ⟨Q₀.image π, ⟨Finset.mem_image.mpr ⟨Q₀, hQ₀, rfl⟩,
      Finset.mem_image.mpr ⟨π.symm a, ha₀, by simp⟩,
      Finset.mem_image.mpr ⟨π.symm b, hb₀, by simp⟩,
      Finset.mem_image.mpr ⟨π.symm c, hc₀, by simp⟩⟩, ?_⟩
    rintro Q ⟨hQm, haQ, hbQ, hcQ⟩
    rcases Finset.mem_image.mp hQm with ⟨Q₁, hQ₁, rfl⟩
    rcases Finset.mem_image.mp haQ with ⟨x, hx, hxa⟩
    rcases Finset.mem_image.mp hbQ with ⟨y, hy, hyb⟩
    rcases Finset.mem_image.mp hcQ with ⟨z, hz, hzc⟩
    have hx' : π.symm a ∈ Q₁ := by simpa [← hxa] using hx
    have hy' : π.symm b ∈ Q₁ := by simpa [← hyb] using hy
    have hz' : π.symm c ∈ Q₁ := by simpa [← hzc] using hz
    rw [huniq Q₁ ⟨hQ₁, hx', hy', hz'⟩]

lemma fourthPointOfQuadruple {Q : Finset (Fin 10)} (hcard : Q.card = 4) {a b c : Fin 10}
    (ha : a ∈ Q) (hb : b ∈ Q) (hc : c ∈ Q) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ d : Fin 10, d ≠ a ∧ d ≠ b ∧ d ≠ c ∧ Q = {a, b, c, d} := by
  have hsub : ({a, b, c} : Finset (Fin 10)) ⊆ Q := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  have hcard3 : ({a, b, c} : Finset (Fin 10)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hbc]
    simp [hab, hac]
  have hsdiff1 : (Q \ {a, b, c}).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub, hcard, hcard3]
  obtain ⟨d, hd_eq⟩ := Finset.card_eq_one.mp hsdiff1
  have hd_mem : d ∈ Q \ {a, b, c} := by rw [hd_eq]; simp
  rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton,
    not_or, not_or] at hd_mem
  have hsub4 : ({a, b, c, d} : Finset (Fin 10)) ⊆ Q := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
    · exact hd_mem.1
  have hcard4 : ({a, b, c, d} : Finset (Fin 10)).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair (Ne.symm hd_mem.2.2.2)]
    · simp [hbc, Ne.symm hd_mem.2.2.1]
    · simp [hab, hac, Ne.symm hd_mem.2.1]
  refine ⟨d, hd_mem.2.1, hd_mem.2.2.1, hd_mem.2.2.2,
    (Finset.eq_of_subset_of_card_le hsub4 (by omega)).symm⟩

lemma quadMask_eq_four_finset (a b c d : Fin 10) :
    maskTenToFinset ((1 <<< a.val) ||| (1 <<< b.val) ||| (1 <<< c.val) ||| (1 <<< d.val)) =
      ({a, b, c, d} : Finset (Fin 10)) := by
  have hpow : ∀ u v : Fin 10, ((1 <<< u.val).testBit v.val = true) ↔ v = u := by
    intro u v
    rw [Nat.one_shiftLeft, Nat.testBit_two_pow]
    simp [Fin.ext_iff, eq_comm]
  ext x
  simp only [mem_maskTenToFinset, Nat.testBit_or, Bool.or_eq_true, hpow,
    Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun h => by rcases h with ((rfl | rfl) | rfl) | rfl <;> simp,
    fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp⟩

/-- Boolean check for a single `S(3, 4, 10)` unit-elimination step from `knownMasks`. -/
def checkQuadElimStep (knownMasks : List ℕ) (step : Fin 10 × Fin 10 × Fin 10 × Fin 10) : Bool :=
  let (a, b, c, d) := step
  !(a == b) && !(a == c) && !(b == c) && !(d == a) && !(d == b) && !(d == c) &&
    (List.finRange 10).all (fun x =>
      (x == a) || (x == b) || (x == c) || (x == d) ||
        let cand := (1 <<< a.val) ||| (1 <<< b.val) ||| (1 <<< c.val) ||| (1 <<< x.val)
        knownMasks.any (fun q => countBits 10 (cand &&& q) == 3))

/-- Recursive Boolean check for a chain of `S(3, 4, 10)` unit-elimination steps. -/
def checkQuadElimChain : List ℕ → List (Fin 10 × Fin 10 × Fin 10 × Fin 10) → Bool
  | _, [] => true
  | known, s :: rest =>
      let (a, b, c, d) := s
      checkQuadElimStep known s &&
        checkQuadElimChain
          (((1 <<< a.val) ||| (1 <<< b.val) ||| (1 <<< c.val) ||| (1 <<< d.val)) :: known) rest

/-- Final list of `10`-bit masks produced by `checkQuadElimChain`. -/
def evalQuadElimChain : List ℕ → List (Fin 10 × Fin 10 × Fin 10 × Fin 10) → List ℕ
  | known, [] => known
  | known, (a, b, c, d) :: rest =>
      evalQuadElimChain
        (((1 <<< a.val) ||| (1 <<< b.val) ||| (1 <<< c.val) ||| (1 <<< d.val)) :: known) rest

lemma forced_quadMask_of_step {quads : Finset (Finset (Fin 10))}
    (hQ : IsSteinerQuadrupleTen quads) {knownMasks : List ℕ}
    (hknown : ∀ m ∈ knownMasks, maskTenToFinset m ∈ quads)
    {s : Fin 10 × Fin 10 × Fin 10 × Fin 10}
    (hstep : checkQuadElimStep knownMasks s = true) :
    let (a, b, c, d) := s
    maskTenToFinset ((1 <<< a.val) ||| (1 <<< b.val) ||| (1 <<< c.val) ||| (1 <<< d.val)) ∈
      quads := by
  rcases s with ⟨a, b, c, d⟩
  dsimp only
  rw [quadMask_eq_four_finset]
  simp only [checkQuadElimStep, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne,
    List.all_eq_true, List.mem_finRange, forall_const] at hstep
  rcases hstep with ⟨⟨⟨⟨⟨⟨hab, hac⟩, hbc⟩, hda⟩, hdb⟩, hdc⟩, hall⟩
  obtain ⟨Q, ⟨hm, ha, hb, hc⟩, -⟩ := hQ.2 hab hac hbc
  obtain ⟨x, hxa, hxb, hxc, rfl⟩ := fourthPointOfQuadruple (hQ.1 hm) ha hb hc hab hac hbc
  by_cases hxd : x = d
  · subst hxd; exact hm
  · exfalso
    have hx_prop := hall x
    simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true, hxa, hxb, hxc, hxd,
      false_or] at hx_prop
    rcases hx_prop with ⟨q, hq_mem, hbits3⟩
    have hQ' : maskTenToFinset q ∈ quads := hknown q hq_mem
    have hcand : ({a, b, c, x} : Finset (Fin 10)) =
        maskTenToFinset ((1 <<< a.val) ||| (1 <<< b.val) ||| (1 <<< c.val) ||| (1 <<< x.val)) :=
      (quadMask_eq_four_finset a b c x).symm
    have hinter3 : (({a, b, c, x} : Finset (Fin 10)) ∩ maskTenToFinset q).card = 3 := by
      rw [hcand, maskTenToFinset_inter, card_maskTenToFinset, hbits3]
    have hgt2 : 2 < (({a, b, c, x} : Finset (Fin 10)) ∩ maskTenToFinset q).card := by omega
    obtain ⟨u, hu, v, hv, w, hw, huv, huw, hvw⟩ := Finset.two_lt_card.mp hgt2
    rw [Finset.mem_inter] at hu hv hw
    obtain ⟨_, -, huniq⟩ := hQ.2 huv huw hvw
    have hEq : ({a, b, c, x} : Finset (Fin 10)) = maskTenToFinset q :=
      (huniq _ ⟨hm, hu.1, hv.1, hw.1⟩).trans (huniq _ ⟨hQ', hu.2, hv.2, hw.2⟩).symm
    rw [← hEq, Finset.inter_self, hQ.1 hm] at hinter3
    omega

lemma forced_quadMasks_of_chain {quads : Finset (Finset (Fin 10))}
    (hQ : IsSteinerQuadrupleTen quads) :
    ∀ {known : List ℕ} {steps : List (Fin 10 × Fin 10 × Fin 10 × Fin 10)},
      (∀ m ∈ known, maskTenToFinset m ∈ quads) →
      checkQuadElimChain known steps = true →
      ∀ m ∈ evalQuadElimChain known steps, maskTenToFinset m ∈ quads
  | known, [], hknown, _ => hknown
  | known, (a, b, c, d) :: rest, hknown, hchain => by
      simp only [checkQuadElimChain, Bool.and_eq_true] at hchain
      have hnew := forced_quadMask_of_step hQ hknown hchain.1
      apply forced_quadMasks_of_chain hQ _ hchain.2
      intro m hm
      rcases List.mem_cons.mp hm with rfl | hmem
      · exact hnew
      · exact hknown m hmem

/-- The `17` linear unit-elimination steps extending `AG(2, 3) ∪ {9}` and `{0, 1, 3, 4}` to all
`30` blocks of `canonicalWittQuadruples`. -/
def wittElimSteps : List (Fin 10 × Fin 10 × Fin 10 × Fin 10) := [
  (0, 1, 5, 8), (0, 1, 6, 7), (0, 3, 5, 2), (0, 2, 4, 7), (0, 2, 6, 8),
  (0, 3, 7, 8), (0, 4, 5, 6), (1, 2, 3, 6), (1, 3, 5, 7), (1, 2, 5, 4),
  (1, 2, 7, 8), (1, 4, 6, 8), (2, 3, 4, 8), (2, 5, 6, 7), (3, 4, 6, 7),
  (3, 5, 6, 8), (4, 5, 7, 8)
]

/-- Any `S(3, 4, 10)` on `Fin 10` containing the `12` blocks of `affineWithNineMasks` and
`{0, 1, 3, 4}` (`0x1b`) equals `canonicalWittQuadruples`. -/
lemma eq_canonicalWittQuadruples_of_base {quads : Finset (Finset (Fin 10))}
    (hQ : IsSteinerQuadrupleTen quads)
    (haff : ∀ m ∈ affineWithNineMasks, maskTenToFinset m ∈ quads)
    (hbase : maskTenToFinset 0x1b ∈ quads) :
    quads = canonicalWittQuadruples := by
  have hinit : ∀ m ∈ (0x1b :: affineWithNineMasks), maskTenToFinset m ∈ quads := by
    intro m hm
    rcases List.mem_cons.mp hm with rfl | hmem
    · exact hbase
    · exact haff m hmem
  have hchain : checkQuadElimChain (0x1b :: affineWithNineMasks) wittElimSteps = true := by
    decide
  have hall_eval := forced_quadMasks_of_chain hQ hinit hchain
  have hwitt_in_eval :
      wittThirtyMasks.all (fun m => (evalQuadElimChain (0x1b :: affineWithNineMasks)
        wittElimSteps).elem m) = true := by decide
  have hsub : canonicalWittQuadruples ⊆ quads := by
    intro Q hQm
    rcases Finset.mem_image.mp hQm with ⟨m, hm, rfl⟩
    rw [List.mem_toFinset] at hm
    rw [List.all_eq_true] at hwitt_in_eval
    exact hall_eval m (List.mem_of_elem_eq_true (hwitt_in_eval m hm))
  -- Converse inclusion quads ⊆ canonicalWittQuadruples via 3-point coverage of wittThirtyMasks!
  have hcov3 : (List.finRange 10).all (fun a =>
      (List.finRange 10).all (fun b =>
        (List.finRange 10).all (fun c =>
          (a == b) || (a == c) || (b == c) ||
            wittThirtyMasks.any (fun m =>
              m.testBit a.val && m.testBit b.val && m.testBit c.val)))) = true := by decide
  refine Finset.Subset.antisymm ?_ hsub
  intro Q hQm
  have hgt2 : 2 < Q.card := by rw [hQ.1 hQm]; omega
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp hgt2
  rw [List.all_eq_true] at hcov3
  have ha_ok := hcov3 a (List.mem_finRange a)
  rw [List.all_eq_true] at ha_ok
  have hb_ok := ha_ok b (List.mem_finRange b)
  rw [List.all_eq_true] at hb_ok
  have hc_ok := hb_ok c (List.mem_finRange c)
  simp only [Bool.or_eq_true, beq_iff_eq, hab, hac, hbc, false_or, List.any_eq_true,
    Bool.and_eq_true] at hc_ok
  rcases hc_ok with ⟨m, hm_witt, ⟨hta, htb⟩, htc⟩
  have hm_canon : maskTenToFinset m ∈ canonicalWittQuadruples :=
    Finset.mem_image.mpr ⟨m, List.mem_toFinset.mpr hm_witt, rfl⟩
  obtain ⟨_, -, huniq⟩ := hQ.2 hab hac hbc
  have hEq : Q = maskTenToFinset m :=
    (huniq Q ⟨hQm, ha, hb, hc⟩).trans
      (huniq (maskTenToFinset m) ⟨hsub hm_canon, mem_maskTenToFinset.mpr hta,
        mem_maskTenToFinset.mpr htb, mem_maskTenToFinset.mpr htc⟩).symm
  exact hEq ▸ hm_canon

/-- Lift a permutation of `Fin 9` (`0..8`) to `Fin 10` fixing `(9 : Fin 10)`. -/
def liftPermTen (σ : Equiv.Perm (Fin 9)) : Equiv.Perm (Fin 10) where
  toFun x := if hx : x.val < 9 then (σ ⟨x.val, hx⟩).castSucc else 9
  invFun x := if hx : x.val < 9 then (σ.symm ⟨x.val, hx⟩).castSucc else 9
  left_inv x := by
    by_cases hx : x.val < 9
    · simp only [hx, ↓reduceDIte, Fin.val_castSucc, Fin.is_lt, Fin.eta, Equiv.symm_apply_apply]
      exact Fin.ext rfl
    · have hx9 : x = 9 := Fin.ext (by have := x.isLt; omega)
      subst hx9
      change (if h : (if h' : (9 : Fin 10).val < 9 then (σ ⟨9, h'⟩).castSucc else 9).val < 9
        then _ else 9) = (9 : Fin 10)
      simp
  right_inv x := by
    by_cases hx : x.val < 9
    · simp only [hx, ↓reduceDIte, Fin.val_castSucc, Fin.is_lt, Fin.eta, Equiv.apply_symm_apply]
      exact Fin.ext rfl
    · have hx9 : x = 9 := Fin.ext (by have := x.isLt; omega)
      subst hx9
      change (if h : (if h' : (9 : Fin 10).val < 9 then (σ.symm ⟨9, h'⟩).castSucc else 9).val < 9
        then _ else 9) = (9 : Fin 10)
      simp

@[simp]
lemma liftPermTen_castSucc (σ : Equiv.Perm (Fin 9)) (x : Fin 9) :
    liftPermTen σ x.castSucc = (σ x).castSucc := by
  simp [liftPermTen, x.isLt]

@[simp]
lemma liftPermTen_nine (σ : Equiv.Perm (Fin 9)) :
    liftPermTen σ 9 = 9 := by
  change (if h : (9 : Fin 10).val < 9 then (σ ⟨9, h⟩).castSucc else 9) = 9
  simp

/-- Computable `Aut(AG(2, 3))` shear sending `{0, 1, 3, 5}` to `{0, 1, 3, 4}` while fixing `9`. -/
def shearFiveToFour : Equiv.Perm (Fin 10) where
  toFun := ![0, 1, 2, 4, 5, 3, 8, 6, 7, 9]
  invFun := ![0, 1, 2, 5, 3, 4, 7, 8, 6, 9]
  left_inv := by decide
  right_inv := by decide

/-- Computable `Aut(AG(2, 3))` permutation sending `{0, 1, 3, 7}` to `{0, 1, 3, 4}` while fixing `9`. -/
def cycleSevenToFour : Equiv.Perm (Fin 10) where
  toFun := ![0, 4, 8, 1, 5, 6, 2, 3, 7, 9]
  invFun := ![0, 3, 6, 7, 1, 4, 5, 8, 2, 9]
  left_inv := by decide
  right_inv := by decide

/-- Derived `S(2, 3, 9)` on `Fin 9` obtained from the blocks of `quads` through `(9 : Fin 10)`. -/
def derivedNine (quads : Finset (Finset (Fin 10))) : Finset (Finset (Fin 9)) :=
  (quads.filter ((9 : Fin 10) ∈ ·)).image
    (fun Q => Finset.univ.filter (fun x : Fin 9 => x.castSucc ∈ Q))

lemma isSteinerTripleNine_derivedNine {quads : Finset (Finset (Fin 10))}
    (hQ : IsSteinerQuadrupleTen quads) :
    IsSteinerTripleNine (derivedNine quads) := by
  refine ⟨?_, ?_⟩
  · intro T hTm
    rcases Finset.mem_image.mp hTm with ⟨Q, hQf, rfl⟩
    rw [Finset.mem_filter] at hQf
    have himg : (Finset.univ.filter (fun x : Fin 9 => x.castSucc ∈ Q)).image Fin.castSucc =
        Q.erase 9 := by
      ext y
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      constructor
      · rintro ⟨x, hxQ, rfl⟩
        refine ⟨fun h => ?_, hxQ⟩
        have hv : x.val = 9 := congrArg Fin.val h
        have hlt := x.isLt
        omega
      · rintro ⟨hy9, hyQ⟩
        have hlt : y.val < 9 := by
          have := y.isLt
          have hne : y.val ≠ 9 := fun h => hy9 (Fin.ext h)
          omega
        exact ⟨⟨y.val, hlt⟩, hyQ, Fin.ext rfl⟩
    rw [← Finset.card_image_of_injective _ (Fin.castSucc_injective 9), himg,
      Finset.card_erase_of_mem hQf.2, hQ.1 hQf.1]
  · intro a b hab
    have hab' : a.castSucc ≠ b.castSucc := fun h => hab (Fin.castSucc_injective 9 h)
    have ha9 : a.castSucc ≠ 9 := fun h => by
      have hv : a.val = 9 := congrArg Fin.val h; have := a.isLt; omega
    have hb9 : b.castSucc ≠ 9 := fun h => by
      have hv : b.val = 9 := congrArg Fin.val h; have := b.isLt; omega
    obtain ⟨Q₀, ⟨hQ₀, ha₀, hb₀, h9₀⟩, huniq⟩ := hQ.2 hab' ha9 hb9
    let T₀ : Finset (Fin 9) := Finset.univ.filter (fun x : Fin 9 => x.castSucc ∈ Q₀)
    refine ⟨T₀, ⟨Finset.mem_image.mpr ⟨Q₀, Finset.mem_filter.mpr ⟨hQ₀, h9₀⟩, rfl⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha₀⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb₀⟩⟩, ?_⟩
    rintro T ⟨hTm, haT, hbT⟩
    rcases Finset.mem_image.mp hTm with ⟨Q₁, hQ₁f, rfl⟩
    rw [Finset.mem_filter] at hQ₁f haT hbT
    have hEq : Q₁ = Q₀ :=
      (huniq Q₁ ⟨hQ₁f.1, haT.2, hbT.2, hQ₁f.2⟩).trans (huniq Q₀ ⟨hQ₀, ha₀, hb₀, h9₀⟩).symm
    subst hEq; rfl

/-- Every `S(3, 4, 10)` on `Fin 10` can be mapped by a permutation `π : Equiv.Perm (Fin 10)` onto
`canonicalWittQuadruples`. -/
theorem exists_perm_steinerQuadrupleTen_eq_canonical {quads : Finset (Finset (Fin 10))}
    (hQ : IsSteinerQuadrupleTen quads) :
    ∃ π : Equiv.Perm (Fin 10),
      quads.image (fun Q => Q.image π) = canonicalWittQuadruples := by
  obtain ⟨σ, hσ_eq⟩ :=
    exists_perm_steinerTripleNine_eq_canonical (isSteinerTripleNine_derivedNine hQ)
  let π₁ : Equiv.Perm (Fin 10) := liftPermTen σ
  let quads₁ := quads.image (fun Q => Q.image π₁)
  have hQ₁ : IsSteinerQuadrupleTen quads₁ := map_isSteinerQuadrupleTen π₁ hQ
  -- Every block of affineWithNineMasks lies in quads₁!
  have hT_to_Q₁ : ∀ T ∈ canonicalAffinePlaneThree,
      insert (9 : Fin 10) (T.image Fin.castSucc) ∈ quads₁ := by
    intro T hT_canon
    rw [← hσ_eq] at hT_canon
    rcases Finset.mem_image.mp hT_canon with ⟨T₀, hT₀_der, rfl⟩
    rcases Finset.mem_image.mp hT₀_der with ⟨Q₀, hQ₀f, rfl⟩
    rw [Finset.mem_filter] at hQ₀f
    refine Finset.mem_image.mpr ⟨Q₀, hQ₀f.1, ?_⟩
    ext y
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, hxQ₀, rfl⟩
      by_cases hx9 : x.val < 9
      · right
        refine ⟨σ ⟨x.val, hx9⟩, ⟨⟨x.val, hx9⟩, hxQ₀, rfl⟩, ?_⟩
        have hxeq : x = (⟨x.val, hx9⟩ : Fin 9).castSucc := Fin.ext rfl
        conv_rhs => rw [hxeq]
        exact (liftPermTen_castSucc σ ⟨x.val, hx9⟩).symm
      · left
        have hxeq : x = 9 := Fin.ext (by have := x.isLt; omega)
        rw [hxeq, liftPermTen_nine]
    · rintro (rfl | ⟨a, ⟨x, hxQ₀, rfl⟩, rfl⟩)
      · exact ⟨9, hQ₀f.2, liftPermTen_nine σ⟩
      · exact ⟨x.castSucc, hxQ₀, liftPermTen_castSucc σ x⟩
  have haff₁ : ∀ m ∈ affineWithNineMasks, maskTenToFinset m ∈ quads₁ := by
    have hmatch : ∀ m ∈ affineWithNineMasks,
        ∃ T ∈ canonicalAffinePlaneThree,
          maskTenToFinset m = insert (9 : Fin 10) (T.image Fin.castSucc) := by decide
    intro m hm
    obtain ⟨T, hTm, hEq⟩ := hmatch m hm
    rw [hEq]
    exact hT_to_Q₁ T hTm
  -- Inspect the unique block Q_base ∈ quads₁ through 0, 1, 3: its 4th point d must be 4, 5, or 7!
  obtain ⟨Q_base, ⟨hQb, h0b, h1b, h3b⟩, -⟩ :=
    hQ₁.2 (by decide : (0 : Fin 10) ≠ 1) (by decide : (0 : Fin 10) ≠ 3) (by decide : (1 : Fin 10) ≠ 3)
  obtain ⟨d, hd0, hd1, hd3, rfl⟩ :=
    fourthPointOfQuadruple (hQ₁.1 hQb) h0b h1b h3b (by decide) (by decide) (by decide)
  have hd_not2 : d ≠ 2 := by
    intro rfl
    have h0129 : ({0, 1, 2, 9} : Finset (Fin 10)) ∈ quads₁ := by
      have : maskTenToFinset 0x207 = {0, 1, 2, 9} := by decide
      exact this ▸ haff₁ 0x207 (by decide)
    obtain ⟨_, -, huniq⟩ :=
      hQ₁.2 (by decide : (0 : Fin 10) ≠ 1) (by decide : (0 : Fin 10) ≠ 2) (by decide : (1 : Fin 10) ≠ 2)
    have hEq := (huniq {0, 1, 3, 2} ⟨hQb, by simp, by simp, by simp⟩).trans
      (huniq {0, 1, 2, 9} ⟨h0129, by simp, by simp, by simp⟩).symm
    have : (3 : Fin 10) ∈ ({0, 1, 2, 9} : Finset (Fin 10)) := hEq ▸ by simp
    revert this; decide
  have hd_not6 : d ≠ 6 := by
    intro rfl
    have h0369 : ({0, 3, 6, 9} : Finset (Fin 10)) ∈ quads₁ := by
      have : maskTenToFinset 0x249 = {0, 3, 6, 9} := by decide
      exact this ▸ haff₁ 0x249 (by decide)
    obtain ⟨_, -, huniq⟩ :=
      hQ₁.2 (by decide : (0 : Fin 10) ≠ 3) (by decide : (0 : Fin 10) ≠ 6) (by decide : (3 : Fin 10) ≠ 6)
    have hEq := (huniq {0, 1, 3, 6} ⟨hQb, by simp, by simp, by simp⟩).trans
      (huniq {0, 3, 6, 9} ⟨h0369, by simp, by simp, by simp⟩).symm
    have : (1 : Fin 10) ∈ ({0, 3, 6, 9} : Finset (Fin 10)) := hEq ▸ by simp
    revert this; decide
  have hd_not8 : d ≠ 8 := by
    intro rfl
    have h1389 : ({1, 3, 8, 9} : Finset (Fin 10)) ∈ quads₁ := by
      have : maskTenToFinset 0x30a = {1, 3, 8, 9} := by decide
      exact this ▸ haff₁ 0x30a (by decide)
    obtain ⟨_, -, huniq⟩ :=
      hQ₁.2 (by decide : (1 : Fin 10) ≠ 3) (by decide : (1 : Fin 10) ≠ 8) (by decide : (3 : Fin 10) ≠ 8)
    have hEq := (huniq {0, 1, 3, 8} ⟨hQb, by simp, by simp, by simp⟩).trans
      (huniq {1, 3, 8, 9} ⟨h1389, by simp, by simp, by simp⟩).symm
    have : (0 : Fin 10) ∈ ({1, 3, 8, 9} : Finset (Fin 10)) := hEq ▸ by simp
    revert this; decide
  have hd_not9 : d ≠ 9 := by
    intro rfl
    -- If {0, 1, 3, 9} ∈ quads₁, then {0, 1, 3} ∈ derivedNine quads₁ = canonicalAffinePlaneThree!
    have hmem_der : ({0, 1, 3} : Finset (Fin 9)) ∈ derivedNine quads₁ := by
      refine Finset.mem_image.mpr ⟨{0, 1, 3, 9}, Finset.mem_filter.mpr ⟨hQb, by simp⟩, ?_⟩
      decide
    have hder_eq : derivedNine quads₁ = canonicalAffinePlaneThree := by
      rw [← hσ_eq]
      ext T
      simp only [derivedNine, quads₁, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨Q', ⟨⟨Q₀, hQ₀, rfl⟩, h9'⟩, rfl⟩
        have h9₀ : (9 : Fin 10) ∈ Q₀ := by
          rcases Finset.mem_image.mp h9' with ⟨x, hx, hx9⟩
          have hxeq : x = 9 := π₁.injective (hx9.trans (liftPermTen_nine σ).symm)
          exact hxeq ▸ hx
        refine ⟨Finset.univ.filter (fun x : Fin 9 => x.castSucc ∈ Q₀),
          ⟨Q₀, ⟨hQ₀, h9₀⟩, rfl⟩, ?_⟩
        ext y
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨z, hz, rfl⟩
          exact ⟨z.castSucc, hz, liftPermTen_castSucc σ z⟩
        · rintro ⟨w, hw, hw_eq⟩
          exact ⟨σ.symm y, by
            have hweq : w = (σ.symm y).castSucc :=
              π₁.injective (hw_eq.trans ((liftPermTen_castSucc σ (σ.symm y)).trans (by simp)).symm)
            exact hweq ▸ hw, Equiv.apply_symm_apply _ _⟩
      · rintro ⟨T₀, ⟨Q₀, ⟨hQ₀, h9₀⟩, rfl⟩, rfl⟩
        refine ⟨Q₀.image π₁, ⟨⟨Q₀, hQ₀, rfl⟩,
          Finset.mem_image.mpr ⟨9, h9₀, liftPermTen_nine σ⟩⟩, ?_⟩
        ext y
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨w, hw, hw_eq⟩
          exact ⟨σ.symm y, by
            have hweq : w = (σ.symm y).castSucc :=
              π₁.injective (hw_eq.trans ((liftPermTen_castSucc σ (σ.symm y)).trans (by simp)).symm)
            exact hweq ▸ hw, Equiv.apply_symm_apply _ _⟩
        · rintro ⟨z, hz, rfl⟩
          exact ⟨z.castSucc, hz, liftPermTen_castSucc σ z⟩
    rw [hder_eq] at hmem_der
    revert hmem_der; decide
  have hd_cases : d = 4 ∨ d = 5 ∨ d = 7 := by
    fin_cases d <;> simp_all
  rcases hd_cases with rfl | rfl | rfl
  · -- Case d = 4: π₁ already works!
    refine ⟨π₁, eq_canonicalWittQuadruples_of_base hQ₁ haff₁ ?_⟩
    have : maskTenToFinset 0x1b = {0, 1, 3, 4} := by decide
    exact this ▸ hQb
  · -- Case d = 5: compose π₁ with shearFiveToFour!
    refine ⟨π₁.trans shearFiveToFour, ?_⟩
    have hcomp : quads.image (fun Q => Q.image (π₁.trans shearFiveToFour)) =
        quads₁.image (fun Q => Q.image shearFiveToFour) := by
      simp only [quads₁, Finset.image_image]
      refine Finset.image_congr (fun Q _ => ?_)
      ext y; simp
    rw [hcomp]
    refine eq_canonicalWittQuadruples_of_base (map_isSteinerQuadrupleTen shearFiveToFour hQ₁) ?_ ?_
    · have hpres : affineWithNineMasks.all (fun m =>
          affineWithNineMasks.any (fun m₀ =>
            (maskTenToFinset m₀).image shearFiveToFour == maskTenToFinset m)) = true := by decide
      intro m hm
      rw [List.all_eq_true] at hpres
      have hm_ok := hpres m hm
      rw [List.any_eq_true] at hm_ok
      rcases hm_ok with ⟨m₀, hm₀, hEq_b⟩
      rw [beq_iff_eq] at hEq_b
      exact Finset.mem_image.mpr ⟨maskTenToFinset m₀, haff₁ m₀ hm₀, hEq_b⟩
    · refine Finset.mem_image.mpr ⟨{0, 1, 3, 5}, hQb, ?_⟩
      decide
  · -- Case d = 7: compose π₁ with cycleSevenToFour!
    refine ⟨π₁.trans cycleSevenToFour, ?_⟩
    have hcomp : quads.image (fun Q => Q.image (π₁.trans cycleSevenToFour)) =
        quads₁.image (fun Q => Q.image cycleSevenToFour) := by
      simp only [quads₁, Finset.image_image]
      refine Finset.image_congr (fun Q _ => ?_)
      ext y; simp
    rw [hcomp]
    refine eq_canonicalWittQuadruples_of_base (map_isSteinerQuadrupleTen cycleSevenToFour hQ₁) ?_ ?_
    · have hpres : affineWithNineMasks.all (fun m =>
          affineWithNineMasks.any (fun m₀ =>
            (maskTenToFinset m₀).image cycleSevenToFour == maskTenToFinset m)) = true := by decide
      intro m hm
      rw [List.all_eq_true] at hpres
      have hm_ok := hpres m hm
      rw [List.any_eq_true] at hm_ok
      rcases hm_ok with ⟨m₀, hm₀, hEq_b⟩
      rw [beq_iff_eq] at hEq_b
      exact Finset.mem_image.mpr ⟨maskTenToFinset m₀, haff₁ m₀ hm₀, hEq_b⟩
    · refine Finset.mem_image.mpr ⟨{0, 1, 3, 7}, hQb, ?_⟩
      decide

/-! ## Section III: `10`-Subplane Reconstruction and `9`-Subplane Rigidity for `S(2, 4, 40)` -/

/-- Encode a subset `A : Finset (Fin 10)` as a `10`-bit `Nat` mask `< 1024`. -/
def finsetToMaskTen (A : Finset (Fin 10)) : ℕ :=
  (List.finRange 10).foldr (fun i acc => if i ∈ A then acc ||| (1 <<< i.val) else acc) 0

lemma testBit_finsetToMaskTen (A : Finset (Fin 10)) (i : Fin 10) :
    (finsetToMaskTen A).testBit i.val = decide (i ∈ A) := by
  suffices h : ∀ xs : List (Fin 10),
      (xs.foldr (fun j acc => if j ∈ A then acc ||| (1 <<< j.val) else acc) 0).testBit i.val =
        decide (i ∈ xs ∧ i ∈ A) by
    simpa [finsetToMaskTen, List.mem_finRange] using h (List.finRange 10)
  intro xs
  induction xs with
  | nil => simp [Nat.zero_testBit]
  | cons j js ih =>
      simp only [List.foldr_cons, List.mem_cons]
      by_cases hj : j ∈ A
      · simp only [hj, ↓reduceIte]
        rw [Nat.testBit_or, ih, Nat.one_shiftLeft, Nat.testBit_two_pow]
        by_cases hij : j = i
        · subst hij; simp [hj]
        · have hne_v : j.val ≠ i.val := fun h => hij (Fin.ext h)
          have hne_ij : i ≠ j := Ne.symm hij
          simp [hne_v, hne_ij]
      · simp only [hj, ↓reduceIte, ih]
        by_cases hij : i = j
        · subst hij; simp [hj]
        · simp [hij]

lemma testBit_finsetToMaskTen_ge (A : Finset (Fin 10)) {k : ℕ} (hk : 10 ≤ k) :
    (finsetToMaskTen A).testBit k = false := by
  suffices h : ∀ xs : List (Fin 10),
      (xs.foldr (fun j acc => if j ∈ A then acc ||| (1 <<< j.val) else acc) 0).testBit k = false by
    exact h (List.finRange 10)
  intro xs
  induction xs with
  | nil => exact Nat.zero_testBit k
  | cons j js ih =>
      simp only [List.foldr_cons]
      split_ifs
      · rw [Nat.testBit_or, ih, Nat.one_shiftLeft, Nat.testBit_two_pow]
        have hne : j.val ≠ k := by have := j.isLt; omega
        simp [hne]
      · exact ih

lemma finsetToMaskTen_union (A B : Finset (Fin 10)) :
    finsetToMaskTen (A ∪ B) = finsetToMaskTen A ||| finsetToMaskTen B := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_or]
  by_cases hk : k < 10
  · let i : Fin 10 := ⟨k, hk⟩
    change (finsetToMaskTen (A ∪ B)).testBit i.val =
      ((finsetToMaskTen A).testBit i.val || (finsetToMaskTen B).testBit i.val)
    rw [testBit_finsetToMaskTen, testBit_finsetToMaskTen, testBit_finsetToMaskTen]
    by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;> simp [ha, hb]
  · have hge : 10 ≤ k := by omega
    rw [testBit_finsetToMaskTen_ge _ hge, testBit_finsetToMaskTen_ge _ hge,
      testBit_finsetToMaskTen_ge _ hge]
    rfl

lemma finsetToMaskTen_singleton (i : Fin 10) : finsetToMaskTen {i} = 1 <<< i.val := by
  revert i; decide

lemma finsetToMaskTen_univ : finsetToMaskTen Finset.univ = 1023 := by
  decide

lemma finsetToMaskTen_maskTenToFinset_witt {m : ℕ} (hm : m ∈ wittThirtyMasks) :
    finsetToMaskTen (maskTenToFinset m) = m := by
  have hdec : ∀ q ∈ wittThirtyMasks, finsetToMaskTen (maskTenToFinset q) = q := by decide
  exact hdec m hm

/-- Indexed table of the `10` elliptic-ovoid tangent-plane masks in `pgThreeThree`. -/
def ovoidTenArray : Fin 10 → ℕ
  | 0 => 0x2492492492
  | 1 => 0x2a150a8a18
  | 2 => 0x4623119114
  | 3 => 0x24a4a49242
  | 4 => 0x2a28614548
  | 5 => 0x46444c48c4
  | 6 => 0x4912648922
  | 7 => 0x50952150a8
  | 8 => 0x88a30c4624
  | 9 => 0x1fff

lemma ovoidTenArray_isSubplane (i : Fin 10) :
    pgThreeThree.IsOrderThreeSubplane (maskToFinset (ovoidTenArray i)) := by
  have hok : (List.finRange 10).all (fun j =>
      validSubplaneMask pgThreeThreeBlockMasks (ovoidTenArray j)) = true := by decide
  rw [List.all_eq_true] at hok
  exact isOrderThreeSubplane_of_validSubplaneMask validSteinerMasks_pgThreeThree
    (hok i (List.mem_finRange i))

lemma ovoidTenArray_inj : Function.Injective (fun i : Fin 10 => maskToFinset (ovoidTenArray i)) := by
  have hok : (List.finRange 10).all (fun i =>
      (List.finRange 10).all (fun j =>
        (i == j) || !(((ovoidTenArray i) ^^^ (ovoidTenArray j)) == 0))) = true := by decide
  have hlt : (List.finRange 10).all (fun i => ((ovoidTenArray i) >>> 40) == 0) = true := by decide
  rw [List.all_eq_true] at hok hlt
  intro i j hij
  have hi_lt := lt_two_pow_forty_of_shiftRight (beq_iff_eq.mp (hlt i (List.mem_finRange i)))
  have hj_lt := lt_two_pow_forty_of_shiftRight (beq_iff_eq.mp (hlt j (List.mem_finRange j)))
  have hm_eq := maskToFinset_inj_of_lt hi_lt hj_lt hij
  have hrow := hok i (List.mem_finRange i)
  rw [List.all_eq_true] at hrow
  have hpair := hrow j (List.mem_finRange j)
  simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, beq_eq_false_iff_ne] at hpair
  rcases hpair with rfl | hne
  · rfl
  · exact False.elim (hne (hm_eq ▸ nat_xor_self _))

/-- `10`-bit subplane-membership signature of a point `p : Fin 40` in `pgThreeThree` relative to
`ovoidTenArray`. -/
def pgOvoidSig (p : Fin 40) : ℕ :=
  finsetToMaskTen (Finset.univ.filter (fun i : Fin 10 => (ovoidTenArray i).testBit p.val))

/-- Lookup a point `p : Fin 40` of `pgThreeThree` by its `10`-bit ovoid signature. -/
def pgPointOfSig (sig : ℕ) : Option (Fin 40) :=
  (List.finRange 40).find? (fun p => pgOvoidSig p == sig)

/-- Four-bit `Nat` mask of four points in `Fin 40`. -/
def fourPointMask (p₁ p₂ p₃ p₄ : Fin 40) : ℕ :=
  (1 <<< p₁.val) ||| (1 <<< p₂.val) ||| (1 <<< p₃.val) ||| (1 <<< p₄.val)

lemma maskToFinset_fourPointMask (p₁ p₂ p₃ p₄ : Fin 40) :
    maskToFinset (fourPointMask p₁ p₂ p₃ p₄) = ({p₁, p₂, p₃, p₄} : Finset (Fin 40)) := by
  have hpow : ∀ u v : Fin 40, ((1 <<< u.val).testBit v.val = true) ↔ v = u := by
    intro u v
    rw [Nat.one_shiftLeft, Nat.testBit_two_pow]
    simp [Fin.ext_iff, eq_comm]
  ext x
  simp only [fourPointMask, mem_maskToFinset, Nat.testBit_or, Bool.or_eq_true, hpow,
    Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun h => by rcases h with ((rfl | rfl) | rfl) | rfl <;> simp,
    fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp⟩

/-- Kernel certificate that `pgOvoidSig` bijects `Fin 40` onto the `10` singletons `(1 <<< i)` and
the `30` masks of `wittThirtyMasks`. -/
def checkOvoidSigBijection : Bool :=
  (List.finRange 10).all (fun i => (pgPointOfSig (1 <<< i.val)).isSome) &&
    wittThirtyMasks.all (fun q => (pgPointOfSig q).isSome) &&
    (List.finRange 40).all (fun p =>
      (List.finRange 40).all (fun q => (p == q) || !(pgOvoidSig p == pgOvoidSig q)))

/-- Kernel certificate that every single-apex parallel-triple block (`k = 1`) lies in `pgThreeThree`. -/
def checkSingleApexBlocksInPG : Bool :=
  (List.finRange 10).all (fun i =>
    let qs := wittThirtyMasks.filter (fun q => q.testBit i.val)
    match pgPointOfSig (1 <<< i.val) with
    | none => false
    | some p0 =>
      qs.all (fun q1 =>
        qs.all (fun q2 =>
          qs.all (fun q3 =>
            !((!(q1 == q2) && !(q1 == q3) && !(q2 == q3)) && ((q1 ||| q2 ||| q3) == 1023)) ||
            match pgPointOfSig q1, pgPointOfSig q2, pgPointOfSig q3 with
            | some p1, some p2, some p3 =>
                let m := fourPointMask p0 p1 p2 p3
                pgThreeThreeBlockMasks.any (fun b => (b ^^^ m) == 0)
            | _, _, _ => false))))

/-- Kernel certificate that every bi-apex complementary-pair block (`k = 0`) lies in `pgThreeThree`. -/
def checkBiApexBlocksInPG : Bool :=
  (List.finRange 10).all (fun i =>
    (List.finRange 10).all (fun j =>
      (i == j) ||
      let pij := (1 <<< i.val) ||| (1 <<< j.val)
      let qs := wittThirtyMasks.filter (fun q => (q &&& pij) == 0)
      match pgPointOfSig (1 <<< i.val), pgPointOfSig (1 <<< j.val) with
      | some pi, some pj =>
        qs.all (fun q1 =>
          qs.all (fun q2 =>
            !(!(q1 == q2) && ((pij ||| q1 ||| q2) == 1023)) ||
            match pgPointOfSig q1, pgPointOfSig q2 with
            | some p1, some p2 =>
                let m := fourPointMask pi pj p1 p2
                pgThreeThreeBlockMasks.any (fun b => (b ^^^ m) == 0)
            | _, _ => false))
      | _, _ => false))

theorem checkOvoidSigBijection_true : checkOvoidSigBijection = true := by decide
theorem checkSingleApexBlocksInPG_true : checkSingleApexBlocksInPG = true := by decide
theorem checkBiApexBlocksInPG_true : checkBiApexBlocksInPG = true := by decide

lemma pgOvoidSig_injective : Function.Injective pgOvoidSig := by
  have h := checkOvoidSigBijection_true
  simp only [checkOvoidSigBijection, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    forall_const, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, beq_eq_false_iff_ne] at h
  intro p q hpq
  rcases h.2 p q with rfl | hne
  · rfl
  · exact False.elim (hne hpq)

lemma pgPointOfSig_spec {sig : ℕ} {p : Fin 40} (h : pgPointOfSig sig = some p) :
    pgOvoidSig p = sig := by
  have hp := List.find?_some h
  exact beq_iff_eq.mp hp

lemma pgPointOfSig_eq_of_pgOvoidSig {p : Fin 40} {sig : ℕ} (h : pgOvoidSig p = sig) :
    pgPointOfSig sig = some p := by
  have hex : ∃ q : Fin 40, pgPointOfSig sig = some q := by
    have hnone : pgPointOfSig sig ≠ none := by
      intro hn
      rw [pgPointOfSig, List.find?_eq_none] at hn
      have hp_false := hn p (List.mem_finRange p)
      simp [h] at hp_false
    cases hopt : pgPointOfSig sig with
    | none => exact False.elim (hnone hopt)
    | some q => exact ⟨q, rfl⟩
  rcases hex with ⟨q, hq⟩
  have hq_sig := pgPointOfSig_spec hq
  have hpq : p = q := pgOvoidSig_injective (h.trans hq_sig.symm)
  exact hpq ▸ hq

/-- Ordered triples of pairwise distinct elements drawn from a finite set `A`. -/
def distinctTriplesOfFinset {α : Type*} [DecidableEq α] (A : Finset α) :
    Finset (α × α × α) :=
  A.biUnion (fun a => (A.erase a).biUnion (fun b =>
    ((A.erase a).erase b).image (fun c => (a, b, c))))

lemma mem_distinctTriplesOfFinset {α : Type*} [DecidableEq α] {A : Finset α}
    {a b c : α} :
    (a, b, c) ∈ distinctTriplesOfFinset A ↔
      a ∈ A ∧ b ∈ A ∧ c ∈ A ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  simp only [distinctTriplesOfFinset, Finset.mem_biUnion, Finset.mem_erase, Finset.mem_image,
    Prod.mk.injEq]
  constructor
  · rintro ⟨a', ha', b', ⟨hba', hb'⟩, c', ⟨hcb', hca', hc'⟩, rfl, rfl, rfl⟩
    exact ⟨ha', hb', hc', Ne.symm hba', Ne.symm hca', Ne.symm hcb'⟩
  · rintro ⟨ha, hb, hc, hab, hac, hbc⟩
    exact ⟨a, ha, b, ⟨Ne.symm hab, hb⟩, c, ⟨Ne.symm hbc, Ne.symm hac, hc⟩, rfl, rfl, rfl⟩

lemma card_distinctTriplesOfFinset {α : Type*} [DecidableEq α] (A : Finset α) :
    (distinctTriplesOfFinset A).card = A.card * (A.card - 1) * (A.card - 2) := by
  unfold distinctTriplesOfFinset
  have hdisj1 : Set.PairwiseDisjoint (↑A) (fun a : α => (A.erase a).biUnion (fun b =>
      ((A.erase a).erase b).image (fun c => (a, b, c)))) := by
    intro a₁ _ a₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro t h1 h2
    rcases Finset.mem_biUnion.mp h1 with ⟨_, -, hc1⟩
    rcases Finset.mem_image.mp hc1 with ⟨_, -, hEq1⟩
    rcases Finset.mem_biUnion.mp h2 with ⟨_, -, hc2⟩
    rcases Finset.mem_image.mp hc2 with ⟨_, -, hEq2⟩
    exact hne ((congrArg Prod.fst hEq1).trans (congrArg Prod.fst hEq2).symm)
  rw [Finset.card_biUnion hdisj1]
  have hinner : ∀ a ∈ A, ((A.erase a).biUnion (fun b =>
      ((A.erase a).erase b).image (fun c => (a, b, c)))).card =
      (A.card - 1) * (A.card - 2) := by
    intro a ha
    have hdisj2 : Set.PairwiseDisjoint (↑(A.erase a)) (fun b : α =>
        ((A.erase a).erase b).image (fun c => (a, b, c))) := by
      intro b₁ _ b₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro t h1 h2
      rcases Finset.mem_image.mp h1 with ⟨_, -, hEq1⟩
      rcases Finset.mem_image.mp h2 with ⟨_, -, hEq2⟩
      exact hne ((congrArg (fun p => p.2.1) hEq1).trans (congrArg (fun p => p.2.1) hEq2).symm)
    rw [Finset.card_biUnion hdisj2]
    have hconst : ∀ b ∈ A.erase a,
        (((A.erase a).erase b).image (fun c => (a, b, c))).card = A.card - 2 := by
      intro b hb
      rw [Finset.card_image_of_injective _
        (fun _ _ h => (Prod.mk.injEq _ _ _ _).mp ((Prod.mk.injEq _ _ _ _).mp h).2 |>.2),
        Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha]
      omega
    rw [Finset.sum_const_nat hconst, Finset.card_erase_of_mem ha]
  rw [Finset.sum_const_nat hinner, mul_assoc]

lemma isSteinerQuadrupleTen_of_thirty_four_le_two {quads : Finset (Finset (Fin 10))}
    (hcard30 : quads.card = 30)
    (hcard4 : ∀ ⦃Q : Finset (Fin 10)⦄, Q ∈ quads → Q.card = 4)
    (hle2 : ∀ ⦃Q₁ Q₂ : Finset (Fin 10)⦄, Q₁ ∈ quads → Q₂ ∈ quads → Q₁ ≠ Q₂ →
      (Q₁ ∩ Q₂).card ≤ 2) :
    IsSteinerQuadrupleTen quads := by
  refine ⟨hcard4, ?_⟩
  intro a b c hab hac hbc
  have hdisj : Set.PairwiseDisjoint (quads : Set (Finset (Fin 10))) distinctTriplesOfFinset := by
    intro Q₁ h1 Q₂ h2 hne
    rw [Finset.mem_coe] at h1 h2
    change Disjoint (distinctTriplesOfFinset Q₁) (distinctTriplesOfFinset Q₂)
    rw [Finset.disjoint_left]
    intro ⟨u, v, w⟩ ht1 ht2
    rw [mem_distinctTriplesOfFinset] at ht1 ht2
    have hsub3 : ({u, v, w} : Finset (Fin 10)) ⊆ Q₁ ∩ Q₂ := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact Finset.mem_inter.mpr ⟨ht1.1, ht2.1⟩
      · exact Finset.mem_inter.mpr ⟨ht1.2.1, ht2.2.1⟩
      · exact Finset.mem_inter.mpr ⟨ht1.2.2.1, ht2.2.2.1⟩
    have hc3 : ({u, v, w} : Finset (Fin 10)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair ht1.2.2.2.2.2]
      simp [ht1.2.2.2.1, ht1.2.2.2.2.1]
    have := (Finset.card_le_card hsub3).trans (hle2 h1 h2 hne)
    omega
  have hsub_all : quads.biUnion distinctTriplesOfFinset ⊆
      distinctTriplesOfFinset (Finset.univ : Finset (Fin 10)) := by
    intro ⟨u, v, w⟩ ht
    rcases Finset.mem_biUnion.mp ht with ⟨Q, -, htQ⟩
    rw [mem_distinctTriplesOfFinset] at htQ ⊢
    exact ⟨Finset.mem_univ _, Finset.mem_univ _, Finset.mem_univ _,
      htQ.2.2.2.1, htQ.2.2.2.2.1, htQ.2.2.2.2.2⟩
  have hlhs : (quads.biUnion distinctTriplesOfFinset).card = 720 := by
    rw [Finset.card_biUnion hdisj]
    have h24 : ∀ Q ∈ quads, (distinctTriplesOfFinset Q).card = 24 := by
      intro Q hQ
      rw [card_distinctTriplesOfFinset, hcard4 hQ]
    rw [Finset.sum_const_nat h24, hcard30]
  have hrhs : (distinctTriplesOfFinset (Finset.univ : Finset (Fin 10))).card = 720 := by
    rw [card_distinctTriplesOfFinset, Finset.card_univ, Fintype.card_fin]
  have hEq : quads.biUnion distinctTriplesOfFinset =
      distinctTriplesOfFinset (Finset.univ : Finset (Fin 10)) :=
    Finset.eq_of_subset_of_card_le hsub_all (by rw [hlhs, hrhs])
  have hmem : (a, b, c) ∈ quads.biUnion distinctTriplesOfFinset := by
    rw [hEq, mem_distinctTriplesOfFinset]
    exact ⟨Finset.mem_univ _, Finset.mem_univ _, Finset.mem_univ _, hab, hac, hbc⟩
  rcases Finset.mem_biUnion.mp hmem with ⟨Q₀, hQ₀, ht₀⟩
  rw [mem_distinctTriplesOfFinset] at ht₀
  refine ⟨Q₀, ⟨hQ₀, ht₀.1, ht₀.2.1, ht₀.2.2.1⟩, ?_⟩
  rintro Q ⟨hQm, ha, hb, hc⟩
  by_contra hne
  have hsub3 : ({a, b, c} : Finset (Fin 10)) ⊆ Q ∩ Q₀ := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact Finset.mem_inter.mpr ⟨ha, ht₀.1⟩
    · exact Finset.mem_inter.mpr ⟨hb, ht₀.2.1⟩
    · exact Finset.mem_inter.mpr ⟨hc, ht₀.2.2.1⟩
  have hc3 : ({a, b, c} : Finset (Fin 10)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hbc]
    simp [hab, hac]
  have := (Finset.card_le_card hsub3).trans (hle2 hQm hQ₀ hne)
  omega

namespace SteinerFourForty

variable {V : Type*} [Fintype V] [DecidableEq V] (D : SteinerFourForty V)

/-- **Witt–Möbius `10`-Subplane Reconstruction Theorem:**
Every Steiner system `D : SteinerFourForty V` (`S(2, 4, 40)`) admitting a two-bounded family `S` of
`10` order-`3` subplanes is isomorphic (`SteinerIso`) to `pgThreeThree` (`PG(3, 3)`). -/
theorem ten_subplanes_iso_pgThreeThree {S : Finset (Finset V)}
    (hS : D.IsTwoBoundedSubplaneFamily S) (hcard : S.card = 10) :
    Nonempty (SteinerIso D pgThreeThree) := by
  -- Step 1: Every U ∈ S has a unique degree-1 apex point lying on all 4 unused blocks of U,
  -- and its remaining 12 points all have degree 4!
  have hapex_ex : ∀ U ∈ S, ∃ t ∈ U, pointDegree S t = 1 ∧
      (∀ B ∈ D.unusedBlocks S U, t ∈ B) ∧
      (∀ y ∈ U, y ≠ t → pointDegree S y = 4) := by
    intro U hU
    have ⟨_, hunused⟩ := D.card_unusedBlocks hS hU
    have hunused4 : (D.unusedBlocks S U).card = 4 := by omega
    have hcov : ∀ y ∈ U, 1 ≤ ((D.unusedBlocks S U).filter (y ∈ ·)).card := by
      intro y hy
      have hle4 := D.pointDegree_le_four_of_six_le hS (by omega) y
      have hsum5 := D.pointDegree_add_unused_through hS hU hy
      omega
    obtain ⟨t, htU, ht4, hrest⟩ :=
      D.four_covering_internalBlocks_concurrent (hS.1 hU)
        (show D.unusedBlocks S U ⊆ D.internalBlocks U from Finset.sdiff_subset) hunused4 hcov
    have hdeg_t : pointDegree S t = 1 := by
      have := D.pointDegree_add_unused_through hS hU htU; omega
    have hall_t : ∀ B ∈ D.unusedBlocks S U, t ∈ B := by
      have hEq : (D.unusedBlocks S U).filter (t ∈ ·) = D.unusedBlocks S U :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [ht4, hunused4])
      intro B hB
      rw [← hEq, Finset.mem_filter] at hB
      exact hB.2
    refine ⟨t, htU, hdeg_t, hall_t, ?_⟩
    intro y hy hyt
    have := D.pointDegree_add_unused_through hS hU hy
    have := hrest y hy hyt
    omega
  -- Step 2: Classify all 40 points of V into 10 degree-1 points and 30 degree-4 points!
  let apexOf : ∀ U ∈ S, V := fun U hU => Classical.choose (hapex_ex U hU)
  have hapex_spec : ∀ (U : Finset V) (hU : U ∈ S),
      apexOf U hU ∈ U ∧ pointDegree S (apexOf U hU) = 1 ∧
        (∀ B ∈ D.unusedBlocks S U, apexOf U hU ∈ B) ∧
        (∀ y ∈ U, y ≠ apexOf U hU → pointDegree S y = 4) :=
    fun U hU => Classical.choose_spec (hapex_ex U hU)
  have hapex_only_U : ∀ (U : Finset V) (hU : U ∈ S) (W : Finset V),
      W ∈ S → apexOf U hU ∈ W → W = U := by
    intro U hU W hW hmemW
    have h1 : (S.filter (apexOf U hU ∈ ·)).card = 1 := (hapex_spec U hU).2.1
    obtain ⟨Z, hZ_eq⟩ := Finset.card_eq_one.mp h1
    have hU_in : U ∈ S.filter (apexOf U hU ∈ ·) := Finset.mem_filter.mpr ⟨hU, (hapex_spec U hU).1⟩
    have hW_in : W ∈ S.filter (apexOf U hU ∈ ·) := Finset.mem_filter.mpr ⟨hW, hmemW⟩
    rw [hZ_eq, Finset.mem_singleton] at hU_in hW_in
    exact hW_in.trans hU_in.symm
  let apexSet : Finset V := S.attach.image (fun U => apexOf U.1 U.2)
  have hapexSet_card : apexSet.card = 10 := by
    rw [Finset.card_image_of_injOn, Finset.card_attach, hcard]
    intro ⟨U₁, hU₁⟩ _ ⟨U₂, hU₂⟩ _ hEq
    apply Subtype.ext
    have hEq' : apexOf U₁ hU₁ = apexOf U₂ hU₂ := hEq
    exact (hapex_only_U U₁ hU₁ U₂ hU₂ (hEq' ▸ (hapex_spec U₂ hU₂).1)).symm
  have hsum_deg : ∑ x : V, pointDegree S x = 130 := by
    unfold pointDegree
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    have h13 : ∀ U ∈ S, (∑ x : V, if x ∈ U then 1 else 0) = 13 := by
      intro U hU
      rw [← Finset.card_filter, Finset.filter_univ_mem, (hS.1 hU).1]
    rw [Finset.sum_const_nat h13, hcard]
  have hsum_apex : ∑ x ∈ apexSet, pointDegree S x = 10 := by
    have h1 : ∀ x ∈ apexSet, pointDegree S x = 1 := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨⟨U, hU⟩, -, rfl⟩
      exact (hapex_spec U hU).2.1
    rw [Finset.sum_const_nat h1, hapexSet_card, mul_one]
  let quadPts : Finset V := Finset.univ \ apexSet
  have hquadPts_card : quadPts.card = 30 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, D.card_points,
      hapexSet_card]
  have hsum_quad : ∑ x ∈ quadPts, pointDegree S x = 120 := by
    have hpart : (Finset.univ : Finset V) = apexSet ∪ quadPts := by
      ext x; simp [quadPts]
    have hdisj : Disjoint apexSet quadPts := Finset.disjoint_sdiff
    have htot : ∑ x : V, pointDegree S x = ∑ x ∈ apexSet, pointDegree S x +
        ∑ x ∈ quadPts, pointDegree S x := by
      conv_lhs => rw [hpart]
      exact Finset.sum_union hdisj
    omega
  have hdeg4_on_quadPts : ∀ x ∈ quadPts, pointDegree S x = 4 := by
    have hle : ∀ x ∈ quadPts, pointDegree S x ≤ 4 :=
      fun x _ => D.pointDegree_le_four_of_six_le hS (by omega) x
    have hsum_const : ∑ x ∈ quadPts, pointDegree S x = ∑ _x ∈ quadPts, 4 := by
      rw [hsum_quad, Finset.sum_const, hquadPts_card, smul_eq_mul]
    exact (Finset.sum_eq_sum_iff_of_le hle).mp hsum_const
  -- Key two-point intersection bound: distinct points x ≠ y share at most 2 subplanes of S!
  have hshare_le2 : ∀ ⦃x y : V⦄, x ≠ y → ((S.filter (x ∈ ·)) ∩ (S.filter (y ∈ ·))).card ≤ 2 := by
    intro x y hxy
    obtain ⟨B, ⟨hB, hxB, hyB⟩, -⟩ := D.existsUnique_block hxy
    have hsub : (S.filter (x ∈ ·)) ∩ (S.filter (y ∈ ·)) ⊆ S.filter (B ⊆ ·) := by
      intro U hU
      simp only [Finset.mem_inter, Finset.mem_filter] at hU ⊢
      exact ⟨hU.1.1, (hS.1 hU.1.1).2 hU.1.2 hU.2.2 hxy hB hxB hyB⟩
    exact (Finset.card_le_card hsub).trans (hS.2 hB)
  -- Step 3: Number S via idx₀ : Fin 10 ≃ { U // U ∈ S } and normalize to canonicalWittQuadruples!
  let idx₀ : Fin 10 ≃ { U : Finset V // U ∈ S } :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard])).symm
  let sigSet : (Fin 10 ≃ { U : Finset V // U ∈ S }) → V → Finset (Fin 10) :=
    fun f x => Finset.univ.filter (fun i : Fin 10 => x ∈ (f i).1)
  have hsig_card : ∀ (f : Fin 10 ≃ { U : Finset V // U ∈ S }) (x : V),
      (sigSet f x).card = pointDegree S x := by
    intro f x
    have himg : (sigSet f x).image (fun i => (f i).1) = S.filter (x ∈ ·) := by
      ext U
      simp only [sigSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hx, rfl⟩; exact ⟨(f i).2, hx⟩
      · rintro ⟨hUS, hx⟩; exact ⟨f.symm ⟨U, hUS⟩, by simpa using hx, by simp⟩
    have hinj : Function.Injective (fun i : Fin 10 => (f i).1) :=
      fun i j h => f.injective (Subtype.ext h)
    unfold pointDegree
    rw [← himg, Finset.card_image_of_injective _ hinj]
  have hsig_apex : ∀ (f : Fin 10 ≃ { U : Finset V // U ∈ S }) (i : Fin 10),
      sigSet f (apexOf (f i).1 (f i).2) = {i} := by
    intro f i
    have h1 : (sigSet f (apexOf (f i).1 (f i).2)).card = 1 := by
      rw [hsig_card, (hapex_spec (f i).1 (f i).2).2.1]
    have hi : i ∈ sigSet f (apexOf (f i).1 (f i).2) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hapex_spec (f i).1 (f i).2).1⟩
    exact (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hi)
      (by rw [h1, Finset.card_singleton])).symm
  have hsig_inj : ∀ (f : Fin 10 ≃ { U : Finset V // U ∈ S }), Function.Injective (sigSet f) := by
    intro f x y hEq
    by_contra hne
    by_cases hx_ap : x ∈ apexSet
    · rcases Finset.mem_image.mp hx_ap with ⟨⟨U, hU⟩, -, rfl⟩
      let i := f.symm ⟨U, hU⟩
      have hfi : f i = ⟨U, hU⟩ := Equiv.apply_symm_apply f ⟨U, hU⟩
      have hsi : sigSet f (apexOf U hU) = {i} := by
        have := hsig_apex f i
        simpa [hfi] using this
      have hy_sing : sigSet f y = {i} := hEq.symm.trans hsi
      have hy_in_U : y ∈ U := by
        have : i ∈ sigSet f y := by rw [hy_sing]; simp
        have := (Finset.mem_filter.mp this).2
        rwa [hfi] at this
      have hy_deg1 : pointDegree S y = 1 := by rw [← hsig_card f y, hy_sing, Finset.card_singleton]
      have hy_ne : y ≠ apexOf U hU := Ne.symm hne
      have hy_deg4 := (hapex_spec U hU).2.2.2 y hy_in_U hy_ne
      omega
    · have hx_q : x ∈ quadPts := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx_ap⟩
      have hdeg4 : (sigSet f x).card = 4 := by rw [hsig_card, hdeg4_on_quadPts x hx_q]
      have himg_sub : (sigSet f x).image (fun i => (f i).1) ⊆
          (S.filter (x ∈ ·)) ∩ (S.filter (y ∈ ·)) := by
        intro W hW
        rcases Finset.mem_image.mp hW with ⟨i, hi, rfl⟩
        have hi' : i ∈ sigSet f y := hEq ▸ hi
        have hix : x ∈ (f i).1 := (Finset.mem_filter.mp hi).2
        have hiy : y ∈ (f i).1 := (Finset.mem_filter.mp hi').2
        exact Finset.mem_inter.mpr
          ⟨Finset.mem_filter.mpr ⟨(f i).2, hix⟩, Finset.mem_filter.mpr ⟨(f i).2, hiy⟩⟩
      have hinj_f : Function.Injective (fun i : Fin 10 => (f i).1) :=
        fun i j h => f.injective (Subtype.ext h)
      have h4_le := Finset.card_le_card himg_sub
      rw [Finset.card_image_of_injective _ hinj_f, hdeg4] at h4_le
      have hle2 := hshare_le2 hne
      omega
  have hsig_inter_le2 : ∀ (f : Fin 10 ≃ { U : Finset V // U ∈ S }) {x y : V},
      x ≠ y → (sigSet f x ∩ sigSet f y).card ≤ 2 := by
    intro f x y hxy
    have himg : (sigSet f x ∩ sigSet f y).image (fun i => (f i).1) ⊆
        (S.filter (x ∈ ·)) ∩ (S.filter (y ∈ ·)) := by
      intro W hW
      rcases Finset.mem_image.mp hW with ⟨i, hi, rfl⟩
      rw [Finset.mem_inter, Finset.mem_filter, Finset.mem_filter] at hi
      exact Finset.mem_inter.mpr
        ⟨Finset.mem_filter.mpr ⟨(f i).2, hi.1.2⟩, Finset.mem_filter.mpr ⟨(f i).2, hi.2.2⟩⟩
    have hinj_f : Function.Injective (fun i : Fin 10 => (f i).1) :=
      fun i j h => f.injective (Subtype.ext h)
    have hle := (Finset.card_le_card himg).trans (hshare_le2 hxy)
    rwa [Finset.card_image_of_injective _ hinj_f] at hle
  -- Induced S(3, 4, 10) for idx₀!
  let quads₀ : Finset (Finset (Fin 10)) := quadPts.image (sigSet idx₀)
  have hQ₀_steiner : IsSteinerQuadrupleTen quads₀ := by
    refine isSteinerQuadrupleTen_of_thirty_four_le_two ?_ ?_ ?_
    · rw [Finset.card_image_of_injective _ (hsig_inj idx₀), hquadPts_card]
    · intro Q hQ
      rcases Finset.mem_image.mp hQ with ⟨x, hx, rfl⟩
      rw [hsig_card, hdeg4_on_quadPts x hx]
    · intro Q₁ Q₂ h1 h2 hne
      rcases Finset.mem_image.mp h1 with ⟨x₁, -, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨x₂, -, rfl⟩
      exact hsig_inter_le2 idx₀ (fun h => hne (congrArg (sigSet idx₀) h))
  obtain ⟨π, hπ_eq⟩ := exists_perm_steinerQuadrupleTen_eq_canonical hQ₀_steiner
  let f : Fin 10 ≃ { U : Finset V // U ∈ S } := π.symm.trans idx₀
  have hsig_f_eq : ∀ x : V, sigSet f x = (sigSet idx₀ x).image π := by
    intro x
    ext i
    change i ∈ Finset.univ.filter (fun k : Fin 10 => x ∈ (idx₀ (π.symm k)).1) ↔
      i ∈ (Finset.univ.filter (fun j : Fin 10 => x ∈ (idx₀ j).1)).image π
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hx; exact ⟨π.symm i, hx, Equiv.apply_symm_apply _ _⟩
    · rintro ⟨j, hj, rfl⟩; simpa using hj
  have hquads_f : quadPts.image (sigSet f) = canonicalWittQuadruples := by
    rw [← hπ_eq]
    ext Q
    simp only [quads₀, Finset.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨sigSet idx₀ x, ⟨x, hx, rfl⟩, (hsig_f_eq x).symm⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, hsig_f_eq x⟩
  -- Step 4: Every x : V maps via finsetToMaskTen (sigSet f x) to a unique point of Fin 40!
  let sigMask : V → ℕ := fun x => finsetToMaskTen (sigSet f x)
  have hsigMask_inj : Function.Injective sigMask := by
    intro x y hEq
    apply hsig_inj f
    ext i
    have htb : (sigMask x).testBit i.val = (sigMask y).testBit i.val :=
      congrArg (fun m => m.testBit i.val) hEq
    rw [testBit_finsetToMaskTen, testBit_finsetToMaskTen] at htb
    simpa using htb
  have hbij_cert := checkOvoidSigBijection_true
  simp only [checkOvoidSigBijection, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    forall_const] at hbij_cert
  have hpoint_exists : ∀ x : V, ∃ p : Fin 40, pgPointOfSig (sigMask x) = some p := by
    intro x
    by_cases hx_ap : x ∈ apexSet
    · rcases Finset.mem_image.mp hx_ap with ⟨⟨U, hU⟩, -, rfl⟩
      let i := f.symm ⟨U, hU⟩
      have hfi : f i = ⟨U, hU⟩ := Equiv.apply_symm_apply f ⟨U, hU⟩
      have hsi : sigSet f (apexOf U hU) = {i} := by
        have := hsig_apex f i; simpa [hfi] using this
      have hmask : sigMask (apexOf U hU) = 1 <<< i.val := by
        dsimp only [sigMask]; rw [hsi, finsetToMaskTen_singleton]
      rw [hmask]
      exact Option.isSome_iff_exists.mp (hbij_cert.1.1 i)
    · have hx_q : x ∈ quadPts := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx_ap⟩
      have hmem_witt : sigSet f x ∈ canonicalWittQuadruples :=
        hquads_f ▸ Finset.mem_image.mpr ⟨x, hx_q, rfl⟩
      rcases Finset.mem_image.mp hmem_witt with ⟨m, hm_tf, hEq_m⟩
      rw [List.mem_toFinset] at hm_tf
      have hmask : sigMask x = m := by
        dsimp only [sigMask]
        rw [← hEq_m, finsetToMaskTen_maskTenToFinset_witt hm_tf]
      rw [hmask]
      exact Option.isSome_iff_exists.mp (hbij_cert.1.2 m hm_tf)
  let toPG : V → Fin 40 := fun x => Classical.choose (hpoint_exists x)
  have htoPG_opt : ∀ x : V, pgPointOfSig (sigMask x) = some (toPG x) :=
    fun x => Classical.choose_spec (hpoint_exists x)
  have htoPG_sig : ∀ x : V, pgOvoidSig (toPG x) = sigMask x :=
    fun x => pgPointOfSig_spec (htoPG_opt x)
  have htoPG_inj : Function.Injective toPG :=
    fun x y h => hsigMask_inj ((htoPG_sig x).symm.trans ((congrArg pgOvoidSig h).trans (htoPG_sig y)))
  have htoPG_bij : Function.Bijective toPG :=
    (Fintype.bijective_iff_injective_and_card toPG).mpr
      ⟨htoPG_inj, by rw [D.card_points, Fintype.card_fin]⟩
  let e : V ≃ Fin 40 := Equiv.ofBijective toPG htoPG_bij
  have he_sig : ∀ x : V, pgOvoidSig (e x) = sigMask x := htoPG_sig
  have he_opt : ∀ x : V, pgPointOfSig (sigMask x) = some (e x) := htoPG_opt
  -- Crucial subplane correspondence: e x ∈ maskToFinset (ovoidTenArray i) ↔ x ∈ (f i).1!
  have he_mem_ovoid : ∀ (x : V) (i : Fin 10),
      e x ∈ maskToFinset (ovoidTenArray i) ↔ x ∈ (f i).1 := by
    intro x i
    rw [mem_maskToFinset]
    have htb : (pgOvoidSig (e x)).testBit i.val = (sigMask x).testBit i.val :=
      congrArg (fun m => m.testBit i.val) (he_sig x)
    dsimp only [pgOvoidSig, sigMask, sigSet] at htb
    rw [testBit_finsetToMaskTen, testBit_finsetToMaskTen] at htb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at htb
    by_cases hP : (ovoidTenArray i).testBit (e x).val = true <;>
      by_cases hQ : x ∈ (f i).1 <;> simp_all
  -- Step 5: Verify ∀ B ∈ D.blocks, B.image e ∈ pgThreeThree.blocks across k ∈ {2, 1, 0}!
  have hmap_block : ∀ B ∈ D.blocks, B.image e ∈ pgThreeThree.blocks := by
    intro B hB
    have hle2_B := hS.2 hB
    by_cases hk2 : (S.filter (B ⊆ ·)).card = 2
    · -- Case k = 2: shared block B = (f i).1 ∩ (f j).1 maps to ovoid plane intersection!
      obtain ⟨U₁, U₂, hU_ne, hpair_eq⟩ := Finset.card_eq_two.mp hk2
      have hU₁ : U₁ ∈ S ∧ B ⊆ U₁ := Finset.mem_filter.mp (by rw [hpair_eq]; simp)
      have hU₂ : U₂ ∈ S ∧ B ⊆ U₂ := Finset.mem_filter.mp (by rw [hpair_eq]; simp)
      let i := f.symm ⟨U₁, hU₁.1⟩
      let j := f.symm ⟨U₂, hU₂.1⟩
      have hfi : (f i).1 = U₁ := congrArg Subtype.val (Equiv.apply_symm_apply f ⟨U₁, hU₁.1⟩)
      have hfj : (f j).1 = U₂ := congrArg Subtype.val (Equiv.apply_symm_apply f ⟨U₂, hU₂.1⟩)
      have hij : i ≠ j := fun h => hU_ne (hfi ▸ hfj ▸ congrArg (fun k => (f k).1) h)
      have hB_eq : B = U₁ ∩ U₂ :=
        Finset.eq_of_subset_of_card_le (Finset.subset_inter hU₁.2 hU₂.2)
          (by rw [D.block_card (D.subplane_inter_mem_blocks (hS.1 hU₁.1) (hS.1 hU₂.1) hU_ne),
            D.block_card hB])
      have himg_sub : B.image e ⊆ maskToFinset (ovoidTenArray i) ∩ maskToFinset (ovoidTenArray j) := by
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨x, hxB, rfl⟩
        rw [hB_eq, Finset.mem_inter] at hxB
        exact Finset.mem_inter.mpr
          ⟨(he_mem_ovoid x i).mpr (hfi.symm ▸ hxB.1), (he_mem_ovoid x j).mpr (hfj.symm ▸ hxB.2)⟩
      have hO_inter : maskToFinset (ovoidTenArray i) ∩ maskToFinset (ovoidTenArray j) ∈
          pgThreeThree.blocks :=
        pgThreeThree.subplane_inter_mem_blocks (ovoidTenArray_isSubplane i)
          (ovoidTenArray_isSubplane j) (fun h => hij (ovoidTenArray_inj h))
      have hEq_pg : B.image e = maskToFinset (ovoidTenArray i) ∩ maskToFinset (ovoidTenArray j) :=
        Finset.eq_of_subset_of_card_le himg_sub
          (by rw [pgThreeThree.block_card hO_inter, Finset.card_image_of_injective _ e.injective,
            D.block_card hB])
      exact hEq_pg ▸ hO_inter
    · by_cases hk1 : (S.filter (B ⊆ ·)).card = 1
      · -- Case k = 1: single-apex parallel-triple block!
        obtain ⟨U, hU_sing⟩ := Finset.card_eq_one.mp hk1
        have hU_mem : U ∈ S ∧ B ⊆ U := Finset.mem_filter.mp (by rw [hU_sing]; simp)
        let i := f.symm ⟨U, hU_mem.1⟩
        have hfi : f i = ⟨U, hU_mem.1⟩ := Equiv.apply_symm_apply f ⟨U, hU_mem.1⟩
        have hB_unused : B ∈ D.unusedBlocks S U := by
          rw [unusedBlocks, Finset.mem_sdiff]
          refine ⟨Finset.mem_filter.mpr ⟨hB, hU_mem.2⟩, ?_⟩
          intro hsh
          rcases Finset.mem_image.mp hsh with ⟨W, hW_er, hUW⟩
          rw [Finset.mem_erase] at hW_er
          have hW_filt : W ∈ S.filter (B ⊆ ·) :=
            Finset.mem_filter.mpr ⟨hW_er.2, hUW ▸ Finset.inter_subset_right⟩
          rw [hU_sing, Finset.mem_singleton] at hW_filt
          exact hW_er.1 hW_filt
        let t₀ := apexOf U hU_mem.1
        have ht₀_B : t₀ ∈ B := (hapex_spec U hU_mem.1).2.2.1 B hB_unused
        have herase3 : (B.erase t₀).card = 3 := by
          rw [Finset.card_erase_of_mem ht₀_B, D.block_card hB]
        obtain ⟨x₁, x₂, x₃, hx12, hx13, hx23, her_eq⟩ := Finset.card_eq_three.mp herase3
        have hx₁_er : x₁ ∈ B.erase t₀ := by rw [her_eq]; simp
        have hx₂_er : x₂ ∈ B.erase t₀ := by rw [her_eq]; simp
        have hx₃_er : x₃ ∈ B.erase t₀ := by rw [her_eq]; simp
        have hB_four : B = {t₀, x₁, x₂, x₃} := by
          rw [← Finset.insert_erase ht₀_B, her_eq]
        have hx_in_quad : ∀ x ∈ B.erase t₀, x ∈ quadPts ∧ (sigMask x).testBit i.val = true ∧
            sigMask x ∈ wittThirtyMasks := by
          intro x hx_e
          rw [Finset.mem_erase] at hx_e
          have hxU : x ∈ U := hU_mem.2 hx_e.2
          have hdeg4 : pointDegree S x = 4 := (hapex_spec U hU_mem.1).2.2.2 x hxU hx_e.1
          have hx_q : x ∈ quadPts := by
            refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
            intro hap
            rcases Finset.mem_image.mp hap with ⟨⟨W, hW⟩, -, hEq_ap⟩
            have h1w : pointDegree S x = 1 := hEq_ap ▸ (hapex_spec W hW).2.1
            omega
          have hmem_w : sigSet f x ∈ canonicalWittQuadruples :=
            hquads_f ▸ Finset.mem_image.mpr ⟨x, hx_q, rfl⟩
          rcases Finset.mem_image.mp hmem_w with ⟨m, hm_tf, hEq_m⟩
          rw [List.mem_toFinset] at hm_tf
          have hmx : sigMask x = m := by
            dsimp only [sigMask]; rw [← hEq_m, finsetToMaskTen_maskTenToFinset_witt hm_tf]
          have htb : (sigMask x).testBit i.val = true := by
            dsimp only [sigMask]
            rw [testBit_finsetToMaskTen, decide_eq_true_eq]
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            rwa [hfi]
          exact ⟨hx_q, htb, hmx ▸ hm_tf⟩
        -- Pairwise disjointness outside i gives sigSet f x₁ ∪ sigSet f x₂ ∪ sigSet f x₃ = univ!
        have hdisj_er : ∀ ⦃u v : V⦄, u ∈ B.erase t₀ → v ∈ B.erase t₀ → u ≠ v →
            Disjoint ((sigSet f u).erase i) ((sigSet f v).erase i) := by
          intro u v hu hv huv
          rw [Finset.disjoint_left]
          intro l hlu hlv
          rw [Finset.mem_erase, Finset.mem_filter] at hlu hlv
          rw [Finset.mem_erase] at hu hv
          obtain ⟨B₀, -, huniq⟩ := D.existsUnique_block huv
          have hB_eq₀ : B = B₀ := huniq B ⟨hB, hu.2, hv.2⟩
          have hB_sub_fl : B ⊆ (f l).1 :=
            (hS.1 (f l).2).2 hlu.2.2 hlv.2.2 huv hB hu.2 hv.2
          have hfl_in : (f l).1 ∈ S.filter (B ⊆ ·) :=
            Finset.mem_filter.mpr ⟨(f l).2, hB_sub_fl⟩
          rw [hU_sing, Finset.mem_singleton] at hfl_in
          have hfl_eq : f l = f i := Subtype.ext (hfl_in.trans (congrArg Subtype.val hfi).symm)
          exact hlu.1 (f.injective hfl_eq)
        have hunion_univ : sigSet f x₁ ∪ sigSet f x₂ ∪ sigSet f x₃ = Finset.univ := by
          have h12_disj := hdisj_er hx₁_er hx₂_er hx12
          have h13_disj := hdisj_er hx₁_er hx₃_er hx13
          have h23_disj := hdisj_er hx₂_er hx₃_er hx23
          have h12_3 : Disjoint (((sigSet f x₁).erase i) ∪ ((sigSet f x₂).erase i))
              ((sigSet f x₃).erase i) := Finset.disjoint_union_left.mpr ⟨h13_disj, h23_disj⟩
          have hc_er : ∀ x ∈ B.erase t₀, ((sigSet f x).erase i).card = 3 := by
            intro x hxe
            have hi_in : i ∈ sigSet f x :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hfi]; exact hU_mem.2 (Finset.mem_of_mem_erase hxe)⟩
            rw [Finset.card_erase_of_mem hi_in, hsig_card,
              hdeg4_on_quadPts x (hx_in_quad x hxe).1]
          let U9 := ((sigSet f x₁).erase i) ∪ ((sigSet f x₂).erase i) ∪ ((sigSet f x₃).erase i)
          have hU9_card : U9.card = 9 := by
            dsimp only [U9]
            rw [Finset.card_union_of_disjoint h12_3, Finset.card_union_of_disjoint h12_disj,
              hc_er x₁ hx₁_er, hc_er x₂ hx₂_er, hc_er x₃ hx₃_er]
          have hi_x1 : i ∈ sigSet f x₁ :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hfi]; exact hU_mem.2 (Finset.mem_of_mem_erase hx₁_er)⟩
          have hsub_u : insert i U9 ⊆ sigSet f x₁ ∪ sigSet f x₂ ∪ sigSet f x₃ := by
            intro l hl
            rcases Finset.mem_insert.mp hl with rfl | hU9
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ hi_x1)
            · simp only [U9, Finset.mem_union, Finset.mem_erase] at hU9
              rcases hU9 with ((h1 | h2) | h3)
              · exact Finset.mem_union_left _ (Finset.mem_union_left _ h1.2)
              · exact Finset.mem_union_left _ (Finset.mem_union_right _ h2.2)
              · exact Finset.mem_union_right _ h3.2
          have hi_not_U9 : i ∉ U9 := by
            simp [U9]
          have hc10 : (insert i U9).card = 10 := by
            rw [Finset.card_insert_of_notMem hi_not_U9, hU9_card]
          exact Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
            (by have hle := Finset.card_le_card hsub_u
                rw [Finset.card_univ, Fintype.card_fin]
                omega)
        have hor1023 : (sigMask x₁ ||| sigMask x₂ ||| sigMask x₃) = 1023 := by
          dsimp only [sigMask]
          rw [← finsetToMaskTen_union, ← finsetToMaskTen_union, hunion_univ, finsetToMaskTen_univ]
        have ht₀_sig : sigMask t₀ = 1 <<< i.val := by
          have hsi : sigSet f t₀ = {i} := by
            have := hsig_apex f i; simpa [hfi, t₀] using this
          dsimp only [sigMask]; rw [hsi, finsetToMaskTen_singleton]
        -- Invoke checkSingleApexBlocksInPG_true!
        have hc1 := checkSingleApexBlocksInPG_true
        simp only [checkSingleApexBlocksInPG, List.all_eq_true, List.mem_finRange,
          forall_const] at hc1
        have hci := hc1 i
        have hopt0 : pgPointOfSig (1 <<< i.val) = some (e t₀) := ht₀_sig ▸ he_opt t₀
        rw [hopt0] at hci
        dsimp only at hci
        rw [List.all_eq_true] at hci
        have h1_in : sigMask x₁ ∈ wittThirtyMasks.filter (fun q => q.testBit i.val) :=
          List.mem_filter.mpr ⟨(hx_in_quad x₁ hx₁_er).2.2, (hx_in_quad x₁ hx₁_er).2.1⟩
        have h2_in : sigMask x₂ ∈ wittThirtyMasks.filter (fun q => q.testBit i.val) :=
          List.mem_filter.mpr ⟨(hx_in_quad x₂ hx₂_er).2.2, (hx_in_quad x₂ hx₂_er).2.1⟩
        have h3_in : sigMask x₃ ∈ wittThirtyMasks.filter (fun q => q.testBit i.val) :=
          List.mem_filter.mpr ⟨(hx_in_quad x₃ hx₃_er).2.2, (hx_in_quad x₃ hx₃_er).2.1⟩
        have hci1 := hci (sigMask x₁) h1_in
        rw [List.all_eq_true] at hci1
        have hci2 := hci1 (sigMask x₂) h2_in
        rw [List.all_eq_true] at hci2
        have hci3 := hci2 (sigMask x₃) h3_in
        have hne_m12 : sigMask x₁ ≠ sigMask x₂ := fun h => hx12 (hsigMask_inj h)
        have hne_m13 : sigMask x₁ ≠ sigMask x₃ := fun h => hx13 (hsigMask_inj h)
        have hne_m23 : sigMask x₂ ≠ sigMask x₃ := fun h => hx23 (hsigMask_inj h)
        rw [he_opt x₁, he_opt x₂, he_opt x₃] at hci3
        dsimp only at hci3
        rw [Bool.or_eq_true] at hci3
        rcases hci3 with hfalse | hci3_ok
        · rw [Bool.not_eq_true'] at hfalse
          exfalso
          revert hfalse
          simp [hne_m12, hne_m13, hne_m23, hor1023]
        · have hmem_pg : maskToFinset (fourPointMask (e t₀) (e x₁) (e x₂) (e x₃)) ∈
              pgThreeThree.blocks :=
            Finset.mem_image.mpr ⟨_, List.mem_toFinset.mpr (mem_of_any_xor_zero hci3_ok), rfl⟩
          rw [maskToFinset_fourPointMask] at hmem_pg
          have himg_eq : B.image e = {e t₀, e x₁, e x₂, e x₃} := by
            rw [hB_four]; simp
          exact himg_eq ▸ hmem_pg
      · -- Case k = 0: bi-apex complementary-pair block!
        have hk0 : (S.filter (B ⊆ ·)).card = 0 := by omega
        have hnot_sub : ∀ U ∈ S, ¬ B ⊆ U := by
          intro U hU hBU
          have : U ∈ S.filter (B ⊆ ·) := Finset.mem_filter.mpr ⟨hU, hBU⟩
          have hpos := Finset.card_pos.mpr ⟨U, this⟩
          omega
        -- Every subplane (f l).1 meets B in a UNIQUE point!
        have hinter_one : ∀ l : Fin 10, (B ∩ (f l).1).card = 1 := by
          intro l
          have hpos := Finset.card_pos.mpr (D.block_inter_subplane_nonempty (hS.1 (f l).2) hB)
          have hle1 : (B ∩ (f l).1).card ≤ 1 := by
            by_contra hgt
            rw [Nat.not_le] at hgt
            obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hgt
            rw [Finset.mem_inter] at hu hv
            exact hnot_sub (f l).1 (f l).2 ((hS.1 (f l).2).2 hu.2 hv.2 huv hB hu.1 hv.1)
          omega
        have hdisj_B : Set.PairwiseDisjoint (↑B) (sigSet f) := by
          intro u hu v hv huv
          change Disjoint (sigSet f u) (sigSet f v)
          rw [Finset.disjoint_left]
          intro l hlu hlv
          simp only [sigSet, Finset.mem_filter] at hlu hlv
          have hsub2 : ({u, v} : Finset V) ⊆ B ∩ (f l).1 := by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact Finset.mem_inter.mpr ⟨hu, hlu.2⟩
            · exact Finset.mem_inter.mpr ⟨hv, hlv.2⟩
          have hc2 : ({u, v} : Finset V).card = 2 := Finset.card_pair huv
          have := (Finset.card_le_card hsub2).trans (hinter_one l).le
          omega
        have hunion_B : B.biUnion (sigSet f) = Finset.univ := by
          ext l
          simp only [Finset.mem_biUnion, sigSet, Finset.mem_filter, Finset.mem_univ, true_and,
            iff_true]
          obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [hinter_one l]; omega)
          rw [Finset.mem_inter] at hx
          exact ⟨x, hx.1, hx.2⟩
        have hsum10 : ∑ x ∈ B, (sigSet f x).card = 10 := by
          rw [← Finset.card_biUnion hdisj_B, hunion_B, Finset.card_univ, Fintype.card_fin]
        let B₁ := B.filter (fun x => x ∈ apexSet)
        let B₄ := B.filter (fun x => x ∉ apexSet)
        have hB_part : B = B₁ ∪ B₄ := by ext x; simp [B₁, B₄]; tauto
        have hB_disj : Disjoint B₁ B₄ :=
          Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
        have hB_cards : B₁.card + B₄.card = 4 := by
          have := congrArg Finset.card hB_part
          rw [D.block_card hB, Finset.card_union_of_disjoint hB_disj] at this
          omega
        have hB_deg_sum : B₁.card * 1 + B₄.card * 4 = 10 := by
          have hs1 : ∑ x ∈ B₁, (sigSet f x).card = B₁.card * 1 := by
            refine Finset.sum_const_nat (fun x hx => ?_)
            rcases Finset.mem_image.mp (Finset.mem_filter.mp hx).2 with ⟨⟨U, hU⟩, -, rfl⟩
            rw [hsig_card, (hapex_spec U hU).2.1]
          have hs4 : ∑ x ∈ B₄, (sigSet f x).card = B₄.card * 4 := by
            refine Finset.sum_const_nat (fun x hx => ?_)
            have hxq : x ∈ quadPts :=
              Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
            rw [hsig_card, hdeg4_on_quadPts x hxq]
          have htot : ∑ x ∈ B, (sigSet f x).card =
              ∑ x ∈ B₁, (sigSet f x).card + ∑ x ∈ B₄, (sigSet f x).card := by
            conv_lhs => rw [hB_part]
            exact Finset.sum_union hB_disj
          omega
        have hB₁_two : B₁.card = 2 := by omega
        have hB₄_two : B₄.card = 2 := by omega
        obtain ⟨a₁, a₂, ha_ne, hB₁_eq⟩ := Finset.card_eq_two.mp hB₁_two
        obtain ⟨x₁, x₂, hx_ne, hB₄_eq⟩ := Finset.card_eq_two.mp hB₄_two
        have ha₁_in : a₁ ∈ B₁ := by rw [hB₁_eq]; simp
        have ha₂_in : a₂ ∈ B₁ := by rw [hB₁_eq]; simp
        have hx₁_in : x₁ ∈ B₄ := by rw [hB₄_eq]; simp
        have hx₂_in : x₂ ∈ B₄ := by rw [hB₄_eq]; simp
        rcases Finset.mem_image.mp (Finset.mem_filter.mp ha₁_in).2 with ⟨⟨U₁, hU₁⟩, -, ha₁_eq⟩
        rcases Finset.mem_image.mp (Finset.mem_filter.mp ha₂_in).2 with ⟨⟨U₂, hU₂⟩, -, ha₂_eq⟩
        let i := f.symm ⟨U₁, hU₁⟩
        let j := f.symm ⟨U₂, hU₂⟩
        have hfi : f i = ⟨U₁, hU₁⟩ := Equiv.apply_symm_apply f ⟨U₁, hU₁⟩
        have hfj : f j = ⟨U₂, hU₂⟩ := Equiv.apply_symm_apply f ⟨U₂, hU₂⟩
        have hsa₁ : sigSet f a₁ = {i} := by
          rw [← ha₁_eq]; have := hsig_apex f i; simpa [hfi] using this
        have hsa₂ : sigSet f a₂ = {j} := by
          rw [← ha₂_eq]; have := hsig_apex f j; simpa [hfj] using this
        have hij : i ≠ j := fun h => ha_ne (hsig_inj f (hsa₁.trans (h ▸ hsa₂.symm)))
        have hma₁ : sigMask a₁ = 1 <<< i.val := by
          dsimp only [sigMask]; rw [hsa₁, finsetToMaskTen_singleton]
        have hma₂ : sigMask a₂ = 1 <<< j.val := by
          dsimp only [sigMask]; rw [hsa₂, finsetToMaskTen_singleton]
        have hx₁_q : x₁ ∈ quadPts :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx₁_in).2⟩
        have hx₂_q : x₂ ∈ quadPts :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx₂_in).2⟩
        have hmx₁_w : sigMask x₁ ∈ wittThirtyMasks := by
          have hm : sigSet f x₁ ∈ canonicalWittQuadruples :=
            hquads_f ▸ Finset.mem_image.mpr ⟨x₁, hx₁_q, rfl⟩
          rcases Finset.mem_image.mp hm with ⟨m, hmt, hEqm⟩
          rw [List.mem_toFinset] at hmt
          have hmx : sigMask x₁ = m := by
            dsimp only [sigMask]; rw [← hEqm, finsetToMaskTen_maskTenToFinset_witt hmt]
          exact hmx ▸ hmt
        have hmx₂_w : sigMask x₂ ∈ wittThirtyMasks := by
          have hm : sigSet f x₂ ∈ canonicalWittQuadruples :=
            hquads_f ▸ Finset.mem_image.mpr ⟨x₂, hx₂_q, rfl⟩
          rcases Finset.mem_image.mp hm with ⟨m, hmt, hEqm⟩
          rw [List.mem_toFinset] at hmt
          have hmx : sigMask x₂ = m := by
            dsimp only [sigMask]; rw [← hEqm, finsetToMaskTen_maskTenToFinset_witt hmt]
          exact hmx ▸ hmt
        have hB_four : B = {a₁, a₂, x₁, x₂} := by
          rw [hB_part, hB₁_eq, hB₄_eq]; ext z; simp; tauto
        have hdisj_pij : ∀ x ∈ B₄, (sigMask x &&& ((1 <<< i.val) ||| (1 <<< j.val))) = 0 := by
          intro x hx4
          have hxB : x ∈ B := (Finset.mem_filter.mp hx4).1
          have hxa₁ : x ≠ a₁ := fun h => (Finset.mem_filter.mp hx4).2 (h ▸ (Finset.mem_filter.mp ha₁_in).2)
          have hxa₂ : x ≠ a₂ := fun h => (Finset.mem_filter.mp hx4).2 (h ▸ (Finset.mem_filter.mp ha₂_in).2)
          have hni : i ∉ sigSet f x :=
            Finset.disjoint_left.mp (hdisj_B hxB (Finset.mem_filter.mp ha₁_in).1 hxa₁)
              |> fun hd hi => hd hi (by rw [hsa₁]; simp)
          have hnj : j ∉ sigSet f x :=
            Finset.disjoint_left.mp (hdisj_B hxB (Finset.mem_filter.mp ha₂_in).1 hxa₂)
              |> fun hd hj => hd hj (by rw [hsa₂]; simp)
          apply Nat.eq_of_testBit_eq
          intro k
          rw [Nat.zero_testBit, Nat.testBit_and, Nat.testBit_or, Nat.one_shiftLeft,
            Nat.one_shiftLeft, Nat.testBit_two_pow, Nat.testBit_two_pow]
          by_cases hki : i.val = k
          · subst hki
            have htb : (sigMask x).testBit i.val = false := by
              dsimp only [sigMask]; rw [testBit_finsetToMaskTen]; simp [hni]
            rw [htb]; rfl
          · by_cases hkj : j.val = k
            · subst hkj
              have htb : (sigMask x).testBit j.val = false := by
                dsimp only [sigMask]; rw [testBit_finsetToMaskTen]; simp [hnj]
              rw [htb]; rfl
            · simp [hki, hkj]
        have hor1023 : (((1 <<< i.val) ||| (1 <<< j.val)) ||| sigMask x₁ ||| sigMask x₂) = 1023 := by
          have hunion4 : sigSet f a₁ ∪ sigSet f a₂ ∪ sigSet f x₁ ∪ sigSet f x₂ = Finset.univ := by
            rw [← hunion_B, hB_four]
            ext l; simp
          rw [← hma₁, ← hma₂]
          dsimp only [sigMask]
          rw [← finsetToMaskTen_union, ← finsetToMaskTen_union, ← finsetToMaskTen_union,
            hunion4, finsetToMaskTen_univ]
        -- Invoke checkBiApexBlocksInPG_true!
        have hc0 := checkBiApexBlocksInPG_true
        simp only [checkBiApexBlocksInPG, List.all_eq_true, List.mem_finRange,
          forall_const] at hc0
        have hcij := hc0 i j
        simp only [Bool.or_eq_true, beq_iff_eq, hij, false_or] at hcij
        have hopt_i : pgPointOfSig (1 <<< i.val) = some (e a₁) := hma₁ ▸ he_opt a₁
        have hopt_j : pgPointOfSig (1 <<< j.val) = some (e a₂) := hma₂ ▸ he_opt a₂
        rw [hopt_i, hopt_j] at hcij
        dsimp only at hcij
        rw [List.all_eq_true] at hcij
        have h1_in : sigMask x₁ ∈ wittThirtyMasks.filter
            (fun q => (q &&& ((1 <<< i.val) ||| (1 <<< j.val))) == 0) :=
          List.mem_filter.mpr ⟨hmx₁_w, beq_iff_eq.mpr (hdisj_pij x₁ hx₁_in)⟩
        have h2_in : sigMask x₂ ∈ wittThirtyMasks.filter
            (fun q => (q &&& ((1 <<< i.val) ||| (1 <<< j.val))) == 0) :=
          List.mem_filter.mpr ⟨hmx₂_w, beq_iff_eq.mpr (hdisj_pij x₂ hx₂_in)⟩
        have hcij1 := hcij (sigMask x₁) h1_in
        rw [List.all_eq_true] at hcij1
        have hcij2 := hcij1 (sigMask x₂) h2_in
        have hne_mx : sigMask x₁ ≠ sigMask x₂ := fun h => hx_ne (hsigMask_inj h)
        rw [he_opt x₁, he_opt x₂] at hcij2
        dsimp only at hcij2
        rw [Bool.or_eq_true] at hcij2
        rcases hcij2 with hfalse | hcij2_ok
        · rw [Bool.not_eq_true'] at hfalse
          exfalso
          revert hfalse
          simp [hne_mx, hor1023]
        · have hmem_pg : maskToFinset (fourPointMask (e a₁) (e a₂) (e x₁) (e x₂)) ∈
              pgThreeThree.blocks :=
            Finset.mem_image.mpr ⟨_, List.mem_toFinset.mpr (mem_of_any_xor_zero hcij2_ok), rfl⟩
          rw [maskToFinset_fourPointMask] at hmem_pg
          have himg_eq : B.image e = {e a₁, e a₂, e x₁, e x₂} := by
            rw [hB_four]; simp
          exact himg_eq ▸ hmem_pg
  -- Step 6: Since D.blocks.image (Finset.image e) ⊆ pgThreeThree.blocks and both have card 130,
  -- they are equal, giving SteinerIso D pgThreeThree!
  have himg_blocks_sub : D.blocks.image (fun B => B.image e) ⊆ pgThreeThree.blocks := by
    intro B' hB'
    rcases Finset.mem_image.mp hB' with ⟨B, hB, rfl⟩
    exact hmap_block B hB
  have hinj_img : Function.Injective (fun B : Finset V => B.image e) := by
    intro B₁ B₂ hEq
    have hEq' : B₁.image e = B₂.image e := hEq
    ext x
    have : e x ∈ B₁.image e ↔ e x ∈ B₂.image e := by rw [hEq']
    simpa [e.injective.eq_iff] using this
  have himg_blocks_eq : D.blocks.image (fun B => B.image e) = pgThreeThree.blocks :=
    Finset.eq_of_subset_of_card_le himg_blocks_sub
      (by rw [pgThreeThree.card_blocks, Finset.card_image_of_injective _ hinj_img, D.card_blocks])
  refine ⟨⟨e, ?_⟩⟩
  intro B
  rw [← himg_blocks_eq]
  simp [hinj_img.eq_iff]

/-- **Witt–Möbius `9`-Subplane Rigidity Theorem:**
Any Steiner system `D : SteinerFourForty V` (`S(2, 4, 40)`) admitting a two-bounded family `S` of
at least `9` order-`3` subplanes is isomorphic (`SteinerIso`) to `pgThreeThree` (`PG(3, 3)`). -/
theorem nine_or_more_subplanes_iso_pgThreeThree {S : Finset (Finset V)}
    (hS : D.IsTwoBoundedSubplaneFamily S) (h9 : 9 ≤ S.card) :
    Nonempty (SteinerIso D pgThreeThree) := by
  have hle10 := D.card_le_ten_of_twoBounded hS
  by_cases h10 : S.card = 10
  · exact D.ten_subplanes_iso_pgThreeThree hS h10
  · have hEq9 : S.card = 9 := by omega
    obtain ⟨U₁₀, -, hS10, hcard10⟩ := D.nine_subplanes_extend_to_ten hS hEq9
    exact D.ten_subplanes_iso_pgThreeThree hS10 hcard10

/-- **Sharp Non-`PG(3, 3)` Threshold (`|S| ≤ 8`):**
In any Steiner system `D : SteinerFourForty V` not isomorphic to `pgThreeThree`, every two-bounded
family `S` of order-`3` subplanes has cardinality at most `8`. -/
theorem card_le_eight_of_not_iso_pgThreeThree (hnot : IsEmpty (SteinerIso D pgThreeThree))
    {S : Finset (Finset V)} (hS : D.IsTwoBoundedSubplaneFamily S) :
    S.card ≤ 8 := by
  by_contra hgt
  have h9 : 9 ≤ S.card := by omega
  obtain ⟨iso⟩ := D.nine_or_more_subplanes_iso_pgThreeThree hS h9
  exact hnot.false iso

end SteinerFourForty

end TruthMines.ProjectivePlaneOrderTwelve
