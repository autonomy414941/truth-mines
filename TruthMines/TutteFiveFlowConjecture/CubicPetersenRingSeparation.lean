import Mathlib.Algebra.BigOperators.Fin
import TruthMines.TutteFiveFlowConjecture.CubicResistanceThree
import TruthMines.TutteFiveFlowConjecture.PetersenUniversalObstruction
import TruthMines.TutteFiveFlowConjecture.SignedTwoDoubleAugmentation

/-!
# Unsubdivided Connected Bridgeless `3`-Regular Cubic High-Resistance Separation (`r_f = m + 1`)

Establishes strict high-resistance separation among direct `F = f₀ + 2h` double-augmentation
criteria on the **connected, bridgeless, loopless `3`-regular (cubic)** family `cubicPetersenRing m`
(`flowResistance (cubicPetersenRing m) = m + 1`, with **zero degree-`2` subdivisions**, so
contracting degree-`2` paths leaves the graph invariant):

1. `cubicPetersenRing_no_fourFlow_satisfies_unit_dominance`:
   for **every** `m : ℕ`, **no** integer `4`-flow (minimal or non-minimal) on `cubicPetersenRing m`
   satisfies `unit_dominance` (`∀ S, z(S) ≤ c₁(S)`).
2. `cubicPetersenRing_no_minimalFourFlow_satisfies_oddZero_dominance`:
   for **every** `m : ℕ` and **every** minimal integer `4`-flow `f` on `cubicPetersenRing m`
   (`(zeroEdges f).card = m + 1 = flowResistance (cubicPetersenRing m)`), `oddZero_dominance`
   (`∀ S, 3 * m_Z(S) ≤ z(S) + 2 * c₁(S)`) fails.
3. `cubicPetersenRing_minimalFourFlow_satisfies_directional_oddZero_dominance` &
   `hasNowhereZeroIntFlow_five_cubicPetersenRing`:
   for **every** `m : ℕ`, `directional_oddZero_dominance` holds across all cuts of
   `cubicPetersenRing m` on `ringMinimalFourFlow m`, yielding an unconditional nowhere-zero
   integer `5`-flow directly from a minimal `4`-flow at arbitrarily large cubic flow resistance.
-/

set_option autoImplicit false

namespace TruthMines.TutteFiveFlowConjecture

open scoped BigOperators
open TruthMines.TutteFiveFlowUnitVectors

/-! ### Block-`0` Cut Embedding into `cubicPetersenRing m` and Universal Ring Obstructions -/

/-- Embeds any cut `S ⊆ Fin 10` of `petersenGraph` into block `0` of `cubicPetersenRing m` by
replacing `S` with `Finset.univ \ S` when `6 ∈ S` so that `6` always lies outside the embedded cut. -/
def embedBlockZeroCut (m : ℕ) (S : Finset (Fin 10)) :
    Finset (ZMod (m + 1) × Fin 10) :=
  (if (6 : Fin 10) ∈ S then Finset.univ \ S else S).image (fun v => (0, v))

lemma cutEdges_petersenGraph_compl (S : Finset (Fin 10)) :
    cutEdges petersenGraph (Finset.univ \ S) = cutEdges petersenGraph S := by
  ext e
  simp only [mem_cutEdges_iff, CrossesCut, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
  tauto

lemma cutEdges_embedBlockZeroCut (m : ℕ) (S : Finset (Fin 10)) :
    cutEdges (cubicPetersenRing m) (embedBlockZeroCut m S) =
      (cutEdges petersenGraph S).image (fun e => (0, e)) := by
  set T : Finset (Fin 10) := if (6 : Fin 10) ∈ S then Finset.univ \ S else S
  have h6_not : (6 : Fin 10) ∉ T := by
    dsimp [T]
    split_ifs with h6
    · simp [h6]
    · exact h6
  have hcutT : cutEdges petersenGraph T = cutEdges petersenGraph S := by
    dsimp [T]
    split_ifs with h6
    · exact cutEdges_petersenGraph_compl S
    · rfl
  rw [← hcutT]
  ext ⟨j, e⟩
  rw [mem_cutEdges_iff, Finset.mem_image]
  have hmem_emb : ∀ (i : ZMod (m + 1)) (v : Fin 10),
      (i, v) ∈ embedBlockZeroCut m S ↔ i = 0 ∧ v ∈ T := by
    intro i v
    dsimp [embedBlockZeroCut]
    change (i, v) ∈ T.image (fun w => (0, w)) ↔ i = 0 ∧ v ∈ T
    rw [Finset.mem_image]
    constructor
    · rintro ⟨w, hw, heq⟩
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      exact ⟨rfl, hw⟩
    · rintro ⟨rfl, hv⟩
      exact ⟨v, hv, rfl⟩
  dsimp [CrossesCut, cubicPetersenRing]
  by_cases he7 : e = 7
  · subst he7
    simp only [↓reduceIte, hmem_emb, h6_not, and_false, not_false_eq_true, and_true, or_false]
    constructor
    · rintro ⟨rfl, h9T⟩
      refine ⟨7, ?_, rfl⟩
      rw [mem_cutEdges_iff]
      exact Or.inl ⟨h9T, h6_not⟩
    · rintro ⟨e', he'_cut, heq⟩
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      rw [mem_cutEdges_iff] at he'_cut
      rcases he'_cut with ⟨h9T, _⟩ | ⟨_, h6T⟩
      · exact ⟨rfl, h9T⟩
      · exact False.elim (h6_not h6T)
  · simp only [he7, ↓reduceIte, hmem_emb]
    constructor
    · rintro (⟨⟨rfl, hsT⟩, hnot⟩ | ⟨hnot, ⟨rfl, hdT⟩⟩)
      · refine ⟨e, ?_, rfl⟩
        rw [mem_cutEdges_iff]
        exact Or.inl ⟨hsT, fun hdT => hnot ⟨rfl, hdT⟩⟩
      · refine ⟨e, ?_, rfl⟩
        rw [mem_cutEdges_iff]
        exact Or.inr ⟨fun hsT => hnot ⟨rfl, hsT⟩, hdT⟩
    · rintro ⟨e', he'_cut, heq⟩
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      rw [mem_cutEdges_iff] at he'_cut
      rcases he'_cut with ⟨hsT, hndT⟩ | ⟨hnsT, hdT⟩
      · exact Or.inl ⟨⟨rfl, hsT⟩, fun h => hndT h.2⟩
      · exact Or.inr ⟨fun h => hnsT h.2, ⟨rfl, hdT⟩⟩

/-- **Universal Failure of `unit_dominance` Across All `4`-Flows on `cubicPetersenRing m`**:
for every `m : ℕ`, no integer `4`-flow `f` (minimal or non-minimal) on the connected bridgeless
`3`-regular cubic graph `cubicPetersenRing m` (`flowResistance = m + 1`) satisfies `unit_dominance`. -/
theorem cubicPetersenRing_no_fourFlow_satisfies_unit_dominance (m : ℕ)
    (f : ZMod (m + 1) × Fin 15 → ℤ) (hf : IsIntFourFlow (cubicPetersenRing m) f) :
    ¬ (∀ S : Finset (ZMod (m + 1) × Fin 10),
        (cutEdges (cubicPetersenRing m) S ∩ zeroEdges f).card ≤
          (cutAbsFiber (cutEdges (cubicPetersenRing m) S) f 1).card) := by
  intro hall
  let f₀ : Fin 15 → ℤ := fun e => f (0, e)
  have hf₀ : IsIntFourFlow petersenGraph f₀ :=
    isIntFourFlow_blockProj_cubicPetersenRing m hf 0
  refine petersenGraph_no_fourFlow_satisfies_unit_dominance f₀ hf₀ (fun S => ?_)
  have hS' := hall (embedBlockZeroCut m S)
  rw [cutEdges_embedBlockZeroCut] at hS'
  have hz_img :
      ((cutEdges petersenGraph S).image (fun e => ((0 : ZMod (m + 1)), e)) ∩ zeroEdges f) =
      (cutEdges petersenGraph S ∩ zeroEdges f₀).image (fun e => (0, e)) := by
    ext ⟨j, e⟩
    simp only [Finset.mem_inter, Finset.mem_image, zeroEdges, Finset.mem_filter, Finset.mem_univ,
      true_and, f₀, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨e', he', rfl, rfl⟩, hz⟩
      exact ⟨e', ⟨he', hz⟩, rfl, rfl⟩
    · rintro ⟨e', ⟨he', hz⟩, rfl, rfl⟩
      exact ⟨⟨e', he', rfl, rfl⟩, hz⟩
  have hc1_img :
      cutAbsFiber ((cutEdges petersenGraph S).image (fun e => ((0 : ZMod (m + 1)), e))) f 1 =
      (cutAbsFiber (cutEdges petersenGraph S) f₀ 1).image (fun e => (0, e)) := by
    ext ⟨j, e⟩
    simp only [cutAbsFiber, Finset.mem_filter, Finset.mem_image, f₀, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨e', he', rfl, rfl⟩, h1⟩
      exact ⟨e', ⟨he', h1⟩, rfl, rfl⟩
    · rintro ⟨e', ⟨he', h1⟩, rfl, rfl⟩
      exact ⟨⟨e', he', rfl, rfl⟩, h1⟩
  rw [hz_img, hc1_img,
    Finset.card_image_of_injective _ (fun a b h => congrArg Prod.snd h),
    Finset.card_image_of_injective _ (fun a b h => congrArg Prod.snd h)] at hS'
  exact hS'

/-- **Universal Failure of `oddZero_dominance` Across All Minimal `4`-Flows on `cubicPetersenRing m`**:
for every `m : ℕ` and **every** minimal integer `4`-flow `f` on `cubicPetersenRing m`
(`(zeroEdges f).card = m + 1 = flowResistance (cubicPetersenRing m)`), `oddZero_dominance` fails. -/
theorem cubicPetersenRing_no_minimalFourFlow_satisfies_oddZero_dominance (m : ℕ)
    (f : ZMod (m + 1) × Fin 15 → ℤ) (hf : IsIntFourFlow (cubicPetersenRing m) f)
    (hmin : (zeroEdges f).card = m + 1) :
    let G_m := cubicPetersenRing m
    ¬ (∀ S : Finset (ZMod (m + 1) × Fin 10),
        3 * min (cutEdges G_m S ∩ zeroEdges f).card
              (min (S ∩ oddZeroVerts G_m f).card ((Finset.univ \ S) ∩ oddZeroVerts G_m f).card) ≤
          (cutEdges G_m S ∩ zeroEdges f).card + 2 * (cutAbsFiber (cutEdges G_m S) f 1).card) := by
  dsimp only
  intro hall
  let G_m := cubicPetersenRing m
  let f₀ : Fin 15 → ℤ := fun e => f (0, e)
  have hf₀ : IsIntFourFlow petersenGraph f₀ :=
    isIntFourFlow_blockProj_cubicPetersenRing m hf 0
  have h1z : (zeroEdges f₀).card = 1 :=
    card_zeroEdges_blockProj_eq_one_of_minimal m hf hmin 0
  rcases petersenGraph_exists_cut_oneZero_noUnit f₀ hf₀ h1z with ⟨S, hz1_S, hc0_S⟩
  let S' := embedBlockZeroCut m S
  have hS' := hall S'
  have hz_img :
      (cutEdges G_m S' ∩ zeroEdges f) =
      (cutEdges petersenGraph S ∩ zeroEdges f₀).image (fun e => (0, e)) := by
    rw [cutEdges_embedBlockZeroCut]
    ext ⟨j, e⟩
    simp only [Finset.mem_inter, Finset.mem_image, zeroEdges, Finset.mem_filter, Finset.mem_univ,
      true_and, f₀, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨e', he', rfl, rfl⟩, hz⟩
      exact ⟨e', ⟨he', hz⟩, rfl, rfl⟩
    · rintro ⟨e', ⟨he', hz⟩, rfl, rfl⟩
      exact ⟨⟨e', he', rfl, rfl⟩, hz⟩
  have hc1_img :
      cutAbsFiber (cutEdges G_m S') f 1 =
      (cutAbsFiber (cutEdges petersenGraph S) f₀ 1).image (fun e => (0, e)) := by
    rw [cutEdges_embedBlockZeroCut]
    ext ⟨j, e⟩
    simp only [cutAbsFiber, Finset.mem_filter, Finset.mem_image, f₀, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨e', he', rfl, rfl⟩, h1⟩
      exact ⟨e', ⟨he', h1⟩, rfl, rfl⟩
    · rintro ⟨e', ⟨he', h1⟩, rfl, rfl⟩
      exact ⟨⟨e', he', rfl, rfl⟩, h1⟩
  have hz_S' : (cutEdges G_m S' ∩ zeroEdges f).card = 1 := by
    rw [hz_img, Finset.card_image_of_injective _ (fun a b h => congrArg Prod.snd h), hz1_S]
  have hc1_S' : (cutAbsFiber (cutEdges G_m S') f 1).card = 0 := by
    rw [hc1_img, Finset.card_image_of_injective _ (fun a b h => congrArg Prod.snd h), hc0_S]
  rcases Finset.card_eq_one.mp hz_S' with ⟨p₀, hp₀⟩
  have hp₀_mem : p₀ ∈ cutEdges G_m S' ∩ zeroEdges f := by
    rw [hp₀]; exact Finset.mem_singleton_self p₀
  rcases Finset.mem_inter.mp hp₀_mem with ⟨hp₀_cut, hp₀_zero⟩
  have hodd_eq := oddZeroVerts_eq_edgeEndpoints_of_cubic (isLooplessCubic_cubicPetersenRing m) hf.1
  have hsrc_odd : G_m.src p₀ ∈ oddZeroVerts G_m f := by
    rw [hodd_eq, mem_edgeEndpoints_iff]
    exact ⟨p₀, Finset.mem_inter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ p₀, Or.inr rfl⟩, hp₀_zero⟩⟩
  have hdst_odd : G_m.dst p₀ ∈ oddZeroVerts G_m f := by
    rw [hodd_eq, mem_edgeEndpoints_iff]
    exact ⟨p₀, Finset.mem_inter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ p₀, Or.inl rfl⟩, hp₀_zero⟩⟩
  have hboth_sides :
      1 ≤ (S' ∩ oddZeroVerts G_m f).card ∧
      1 ≤ ((Finset.univ \ S') ∩ oddZeroVerts G_m f).card := by
    rcases (mem_cutEdges_iff G_m S' p₀).mp hp₀_cut with ⟨hs, hnd⟩ | ⟨hns, hd⟩
    · exact ⟨Finset.card_pos.mpr ⟨G_m.src p₀, Finset.mem_inter.mpr ⟨hs, hsrc_odd⟩⟩,
        Finset.card_pos.mpr ⟨G_m.dst p₀,
          Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnd⟩, hdst_odd⟩⟩⟩
    · exact ⟨Finset.card_pos.mpr ⟨G_m.dst p₀, Finset.mem_inter.mpr ⟨hd, hdst_odd⟩⟩,
        Finset.card_pos.mpr ⟨G_m.src p₀,
          Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hns⟩, hsrc_odd⟩⟩⟩
  rcases hboth_sides with ⟨hside1, hside2⟩
  change 3 * min (cutEdges G_m S' ∩ zeroEdges f).card
      (min (S' ∩ oddZeroVerts G_m f).card ((Finset.univ \ S') ∩ oddZeroVerts G_m f).card) ≤
    (cutEdges G_m S' ∩ zeroEdges f).card + 2 * (cutAbsFiber (cutEdges G_m S') f 1).card at hS'
  rw [hz_S', hc1_S'] at hS'
  have hmin1 : min 1 (min (S' ∩ oddZeroVerts G_m f).card ((Finset.univ \ S') ∩ oddZeroVerts G_m f).card) = 1 := by
    omega
  rw [hmin1] at hS'
  omega

/-! ### `directional_oddZero_dominance` Succeeds on `ringMinimalFourFlow m` for Every `m : ℕ` -/

private def xBool (x y : Bool) : ℕ := if x != y then 1 else 0

private lemma petersen_noSeven_directional_margin_bool :
    ∀ (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool),
      let z := xBool b0 b5
      let c1 := xBool b1 b2 + xBool b3 b4 + xBool b5 b7 + xBool b7 b9 + xBool b6 b8 +
                xBool b8 b5 + xBool b1 b6 + xBool b4 b9
      let c2 := xBool b0 b1 + xBool b4 b0 + xBool b2 b7 + xBool b3 b8
      let a3 := if b3 && !b2 then 1 else 0
      let b3 := if !b3 && b2 then 1 else 0
      6 * z + 3 * b3 ≤ 2 * z + 3 * c1 + 2 * c2 + 15 * a3 := by
  decide

private lemma sum_block_filter_noSeven (m : ℕ) (P : ZMod (m + 1) × Fin 15 → Prop) [DecidablePred P]
    (hno7 : ∀ i : ZMod (m + 1), ¬ P (i, 7)) :
    (Finset.univ.filter P).card =
      ∑ i : ZMod (m + 1),
        ((Finset.univ.erase (7 : Fin 15)).filter (fun e => P (i, e))).card := by
  have heq : Finset.univ.filter P =
      Finset.univ.biUnion (fun i : ZMod (m + 1) =>
        ((Finset.univ.erase (7 : Fin 15)).filter (fun e => P (i, e))).image (fun e => (i, e))) := by
    ext ⟨i, e⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_image,
      Finset.mem_erase, Prod.mk.injEq]
    constructor
    · intro hp
      have he7 : e ≠ 7 := fun h => hno7 i (h ▸ hp)
      exact ⟨i, e, ⟨⟨he7, trivial⟩, hp⟩, rfl, rfl⟩
    · rintro ⟨j, e', ⟨_, hp⟩, rfl, rfl⟩
      exact hp
  rw [heq, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun i _ =>
      Finset.card_image_of_injective _ (fun a b h => congrArg Prod.snd h)
  · intro i _ j _ hij
    change Disjoint
      (((Finset.univ.erase (7 : Fin 15)).filter (fun e => P (i, e))).image (fun e => (i, e)))
      (((Finset.univ.erase (7 : Fin 15)).filter (fun e => P (j, e))).image (fun e => (j, e)))
    rw [Finset.disjoint_left]
    intro p hpi hpj
    rcases Finset.mem_image.mp hpi with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hpj with ⟨_, _, heq'⟩
    exact hij (congrArg Prod.fst heq').symm

/-- On `cubicPetersenRing m` for **every** `m : ℕ`, the minimal `(m + 1)`-zero `4`-flow
`ringMinimalFourFlow m` satisfies `directional_oddZero_dominance` across all vertex cuts `S`. -/
theorem cubicPetersenRing_minimalFourFlow_satisfies_directional_oddZero_dominance
    (m : ℕ) (S : Finset (ZMod (m + 1) × Fin 10)) :
    let G_m := cubicPetersenRing m
    let f := ringMinimalFourFlow m
    let D₀ := flipOrientation G_m (fourFlowFlip f (fun _ => false))
    let z := (cutEdges G_m S ∩ zeroEdges f).card
    let mZ := min z (min (S ∩ oddZeroVerts G_m f).card ((Finset.univ \ S) ∩ oddZeroVerts G_m f).card)
    let c₁ := (cutAbsFiber (cutEdges G_m S) f 1).card
    let c₂ := (cutAbsFiber (cutEdges G_m S) f 2).card
    let a₃ := (cutAbsFiber (outCutEdges D₀ S) f 3).card
    let b₃ := (cutAbsFiber (inCutEdges D₀ S) f 3).card
    3 * mZ ≤ z + 2 * c₁ ∨ 6 * mZ + 3 * b₃ ≤ 2 * z + 3 * c₁ + 2 * c₂ + 15 * a₃ := by
  dsimp only
  right
  set G_m := cubicPetersenRing m
  set f := ringMinimalFourFlow m
  set D₀ := flipOrientation G_m (fourFlowFlip f (fun _ => false))
  let sb (i : ZMod (m + 1)) (v : Fin 10) : Bool := decide ((i, v) ∈ S)
  have hcross_no7 : ∀ (i : ZMod (m + 1)) (e : Fin 15), e ≠ 7 →
      ((i, e) ∈ cutEdges G_m S ↔ (sb i (petersenSrc e) != sb i (petersenDst e)) = true) := by
    intro i e he7
    rw [mem_cutEdges_iff]
    dsimp [CrossesCut, G_m, cubicPetersenRing]
    simp only [he7, ↓reduceIte]
    by_cases hs : (i, petersenSrc e) ∈ S <;> by_cases hd : (i, petersenDst e) ∈ S <;>
      simp [sb, hs, hd]
  have hz_eq : (cutEdges G_m S ∩ zeroEdges f).card =
      ∑ i : ZMod (m + 1), xBool (sb i 0) (sb i 5) := by
    have hrew : cutEdges G_m S ∩ zeroEdges f =
        Finset.univ.filter (fun p => p ∈ cutEdges G_m S ∧ f p = 0) := by
      ext p; simp [zeroEdges]
    rw [hrew, sum_block_filter_noSeven m _ (fun i h => by
      have h7 : f (i, 7) = 0 := h.2
      dsimp [f, ringMinimalFourFlow, petersenOneZeroFlow] at h7; norm_num at h7)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hset : (Finset.univ.erase (7 : Fin 15)).filter
        (fun e => (i, e) ∈ cutEdges G_m S ∧ f (i, e) = 0) =
        if (sb i 0 != sb i 5) = true then {10} else ∅ := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, f,
        ringMinimalFourFlow]
      have hziff : petersenOneZeroFlow e = 0 ↔ e = 10 := by revert e; decide
      rw [hziff]
      by_cases he10 : e = 10
      · subst he10
        have h10_ne7 : (10 : Fin 15) ≠ 7 := by decide
        rw [hcross_no7 i 10 h10_ne7]
        by_cases hxb : (sb i 0 != sb i 5) = true <;> simp [hxb, petersenSrc, petersenDst]
      · by_cases hxb : (sb i 0 != sb i 5) = true <;> simp [he10, hxb]
    rw [hset]
    dsimp [xBool]
    split_ifs <;> simp
  have hc1_eq : (cutAbsFiber (cutEdges G_m S) f 1).card =
      ∑ i : ZMod (m + 1),
        (xBool (sb i 1) (sb i 2) + xBool (sb i 3) (sb i 4) + xBool (sb i 5) (sb i 7) +
         xBool (sb i 7) (sb i 9) + xBool (sb i 6) (sb i 8) + xBool (sb i 8) (sb i 5) +
         xBool (sb i 1) (sb i 6) + xBool (sb i 4) (sb i 9)) := by
    have hrew : cutAbsFiber (cutEdges G_m S) f 1 =
        Finset.univ.filter (fun p => p ∈ cutEdges G_m S ∧ |f p| = 1) := by
      ext p; simp [cutAbsFiber]
    rw [hrew, sum_block_filter_noSeven m _ (fun i h => by
      have h7 : |f (i, 7)| = 1 := h.2
      dsimp [f, ringMinimalFourFlow, petersenOneZeroFlow] at h7; norm_num at h7)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hset : (Finset.univ.erase (7 : Fin 15)).filter
        (fun e => (i, e) ∈ cutEdges G_m S ∧ |f (i, e)| = 1) =
        ({1, 3, 5, 6, 8, 9, 11, 14} : Finset (Fin 15)).filter
          (fun e => (sb i (petersenSrc e) != sb i (petersenDst e)) = true) := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, f,
        ringMinimalFourFlow]
      have h1iff : |petersenOneZeroFlow e| = 1 ↔
          e ∈ ({1, 3, 5, 6, 8, 9, 11, 14} : Finset (Fin 15)) := by
        revert e; decide
      rw [h1iff]
      by_cases hm : e ∈ ({1, 3, 5, 6, 8, 9, 11, 14} : Finset (Fin 15))
      · have hne7 : e ≠ 7 := by
          intro h; subst h; exact absurd hm (by decide)
        simp [hm, hne7, hcross_no7 i e hne7]
      · simp [hm]
    rw [hset, Finset.card_filter]
    have hlist : ({1, 3, 5, 6, 8, 9, 11, 14} : Finset (Fin 15)) =
        ([1, 3, 5, 6, 8, 9, 11, 14] : List (Fin 15)).toFinset := by decide
    rw [hlist, List.sum_toFinset _ (by decide)]
    simp only [List.map, List.sum_cons, List.sum_nil, add_zero]
    dsimp [xBool, petersenSrc, petersenDst]
    ac_rfl
  have hc2_ge :
      (∑ i : ZMod (m + 1),
        (xBool (sb i 0) (sb i 1) + xBool (sb i 4) (sb i 0) +
         xBool (sb i 2) (sb i 7) + xBool (sb i 3) (sb i 8))) ≤
      (cutAbsFiber (cutEdges G_m S) f 2).card := by
    let C2_no7 := Finset.univ.filter (fun p : ZMod (m + 1) × Fin 15 =>
      p.2 ≠ 7 ∧ p ∈ cutEdges G_m S ∧ |f p| = 2)
    have hsub : C2_no7 ⊆ cutAbsFiber (cutEdges G_m S) f 2 := by
      intro p hp
      rcases (Finset.mem_filter.mp hp).2 with ⟨_, hcut, h2⟩
      exact Finset.mem_filter.mpr ⟨hcut, h2⟩
    refine le_trans ?_ (Finset.card_le_card hsub)
    rw [sum_block_filter_noSeven m _ (fun i h => h.1 rfl)]
    refine le_of_eq (Finset.sum_congr rfl fun i _ => ?_)
    have hset : (Finset.univ.erase (7 : Fin 15)).filter
        (fun e => e ≠ 7 ∧ (i, e) ∈ cutEdges G_m S ∧ |f (i, e)| = 2) =
        ({0, 4, 12, 13} : Finset (Fin 15)).filter
          (fun e => (sb i (petersenSrc e) != sb i (petersenDst e)) = true) := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, f,
        ringMinimalFourFlow]
      have h2iff : (e ≠ 7 ∧ |petersenOneZeroFlow e| = 2) ↔
          e ∈ ({0, 4, 12, 13} : Finset (Fin 15)) := by
        revert e; decide
      constructor
      · rintro ⟨hne7, _, hcut, h2⟩
        have hm := h2iff.mp ⟨hne7, h2⟩
        exact ⟨hm, (hcross_no7 i e hne7).mp hcut⟩
      · rintro ⟨hm, hxb⟩
        have hne7 : e ≠ 7 := (h2iff.mpr hm).1
        exact ⟨hne7, hne7, (hcross_no7 i e hne7).mpr hxb, (h2iff.mpr hm).2⟩
    rw [hset, Finset.card_filter]
    have hlist : ({0, 4, 12, 13} : Finset (Fin 15)) =
        ([0, 4, 12, 13] : List (Fin 15)).toFinset := by decide
    rw [hlist, List.sum_toFinset _ (by decide)]
    simp only [List.map, List.sum_cons, List.sum_nil, add_zero]
    dsimp [xBool, petersenSrc, petersenDst]
    ac_rfl
  have h3_iff : ∀ e : Fin 15, |petersenOneZeroFlow e| = 3 ↔ e = 2 := by
    intro e; revert e; decide
  have ha3_eq : (cutAbsFiber (outCutEdges D₀ S) f 3).card =
      ∑ i : ZMod (m + 1), (if (sb i 3 && !sb i 2) = true then 1 else 0) := by
    have hrew : cutAbsFiber (outCutEdges D₀ S) f 3 =
        Finset.univ.filter (fun p => p ∈ outCutEdges D₀ S ∧ |f p| = 3) := by
      ext p; simp [cutAbsFiber]
    rw [hrew, sum_block_filter_noSeven m _ (fun i h => by
      have h7 : |f (i, 7)| = 3 := h.2
      dsimp [f, ringMinimalFourFlow, petersenOneZeroFlow] at h7; norm_num at h7)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hset : (Finset.univ.erase (7 : Fin 15)).filter
        (fun e => (i, e) ∈ outCutEdges D₀ S ∧ |f (i, e)| = 3) =
        if (sb i 3 && !sb i 2) = true then {2} else ∅ := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, f,
        ringMinimalFourFlow, h3_iff]
      by_cases he2 : e = 2
      · subst he2
        have hfl2 : fourFlowFlip f (fun _ => false) (i, 2) = true := by
          dsimp [fourFlowFlip]
          have hnot0 : (i, (2 : Fin 15)) ∉ zeroEdges f := by
            rw [zeroEdges, Finset.mem_filter]
            rintro ⟨_, h0⟩
            dsimp [f, ringMinimalFourFlow, petersenOneZeroFlow] at h0; norm_num at h0
          have hneg : f (i, 2) < 0 := by
            dsimp [f, ringMinimalFourFlow, petersenOneZeroFlow]; norm_num
          simp [hnot0, hneg]
        have hout2 : (i, 2) ∈ outCutEdges D₀ S ↔ (sb i 3 && !sb i 2) = true := by
          rw [outCutEdges, Finset.mem_filter]
          simp only [Finset.mem_univ, true_and, D₀, flipOrientation, hfl2, ↓reduceIte,
            G_m, cubicPetersenRing]
          have h2_ne7 : (2 : Fin 15) ≠ 7 := by decide
          simp only [h2_ne7, ↓reduceIte, petersenSrc, petersenDst]
          by_cases h3 : (i, (3 : Fin 10)) ∈ S <;> by_cases h2 : (i, (2 : Fin 10)) ∈ S <;>
            simp [sb, h3, h2]
        rw [hout2]
        have h2_ne7 : (2 : Fin 15) ≠ 7 := by decide
        by_cases hcond : (sb i 3 && !sb i 2) = true <;> simp [hcond, h2_ne7]
      · by_cases hcond : (sb i 3 && !sb i 2) = true <;> simp [he2, hcond]
    rw [hset]
    split_ifs <;> simp
  have hb3_eq : (cutAbsFiber (inCutEdges D₀ S) f 3).card =
      ∑ i : ZMod (m + 1), (if (!sb i 3 && sb i 2) = true then 1 else 0) := by
    have hrew : cutAbsFiber (inCutEdges D₀ S) f 3 =
        Finset.univ.filter (fun p => p ∈ inCutEdges D₀ S ∧ |f p| = 3) := by
      ext p; simp [cutAbsFiber]
    rw [hrew, sum_block_filter_noSeven m _ (fun i h => by
      have h7 : |f (i, 7)| = 3 := h.2
      dsimp [f, ringMinimalFourFlow, petersenOneZeroFlow] at h7; norm_num at h7)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hset : (Finset.univ.erase (7 : Fin 15)).filter
        (fun e => (i, e) ∈ inCutEdges D₀ S ∧ |f (i, e)| = 3) =
        if (!sb i 3 && sb i 2) = true then {2} else ∅ := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, f,
        ringMinimalFourFlow, h3_iff]
      by_cases he2 : e = 2
      · subst he2
        have hfl2 : fourFlowFlip f (fun _ => false) (i, 2) = true := by
          dsimp [fourFlowFlip]
          have hnot0 : (i, (2 : Fin 15)) ∉ zeroEdges f := by
            rw [zeroEdges, Finset.mem_filter]
            rintro ⟨_, h0⟩
            dsimp [f, ringMinimalFourFlow, petersenOneZeroFlow] at h0; norm_num at h0
          have hneg : f (i, 2) < 0 := by
            dsimp [f, ringMinimalFourFlow, petersenOneZeroFlow]; norm_num
          simp [hnot0, hneg]
        have hin2 : (i, 2) ∈ inCutEdges D₀ S ↔ (!sb i 3 && sb i 2) = true := by
          rw [inCutEdges, Finset.mem_filter]
          simp only [Finset.mem_univ, true_and, D₀, flipOrientation, hfl2, ↓reduceIte,
            G_m, cubicPetersenRing]
          have h2_ne7 : (2 : Fin 15) ≠ 7 := by decide
          simp only [h2_ne7, ↓reduceIte, petersenSrc, petersenDst]
          by_cases h3 : (i, (3 : Fin 10)) ∈ S <;> by_cases h2 : (i, (2 : Fin 10)) ∈ S <;>
            simp [sb, h3, h2]
        rw [hin2]
        have h2_ne7 : (2 : Fin 15) ≠ 7 := by decide
        by_cases hcond : (!sb i 3 && sb i 2) = true <;> simp [hcond, h2_ne7]
      · by_cases hcond : (!sb i 3 && sb i 2) = true <;> simp [he2, hcond]
    rw [hset]
    split_ifs <;> simp
  let C1_fn (i : ZMod (m + 1)) : ℕ :=
    xBool (sb i 1) (sb i 2) + xBool (sb i 3) (sb i 4) + xBool (sb i 5) (sb i 7) +
    xBool (sb i 7) (sb i 9) + xBool (sb i 6) (sb i 8) + xBool (sb i 8) (sb i 5) +
    xBool (sb i 1) (sb i 6) + xBool (sb i 4) (sb i 9)
  let C2_fn (i : ZMod (m + 1)) : ℕ :=
    xBool (sb i 0) (sb i 1) + xBool (sb i 4) (sb i 0) +
    xBool (sb i 2) (sb i 7) + xBool (sb i 3) (sb i 8)
  have hmZ_le :
      min (cutEdges G_m S ∩ zeroEdges f).card
        (min (S ∩ oddZeroVerts G_m f).card ((Finset.univ \ S) ∩ oddZeroVerts G_m f).card) ≤
      (cutEdges G_m S ∩ zeroEdges f).card :=
    Nat.min_le_left _ _
  have hsum_le :
      (∑ i : ZMod (m + 1),
        (6 * xBool (sb i 0) (sb i 5) +
         3 * (if (!sb i 3 && sb i 2) = true then 1 else 0))) ≤
      (∑ i : ZMod (m + 1),
        (2 * xBool (sb i 0) (sb i 5) + 3 * C1_fn i + 2 * C2_fn i +
         15 * (if (sb i 3 && !sb i 2) = true then 1 else 0))) :=
    Finset.sum_le_sum fun i _ =>
      petersen_noSeven_directional_margin_bool
        (sb i 0) (sb i 1) (sb i 2) (sb i 3) (sb i 4)
        (sb i 5) (sb i 6) (sb i 7) (sb i 8) (sb i 9)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_le
  have hc1_eq' : (cutAbsFiber (cutEdges G_m S) f 1).card = ∑ i : ZMod (m + 1), C1_fn i := hc1_eq
  have hc2_ge' : (∑ i : ZMod (m + 1), C2_fn i) ≤ (cutAbsFiber (cutEdges G_m S) f 2).card := hc2_ge
  rw [← hz_eq, ← hb3_eq, ← hc1_eq', ← ha3_eq] at hsum_le
  omega

/-- **Nowhere-Zero `5`-Flow on `cubicPetersenRing m` via Conservation-Enhanced Double Augmentation**:
for every `m : ℕ`, `hasNowhereZeroIntFlow_five_of_intFourFlow_directional_oddZero_dominance`
constructs an unconditional nowhere-zero integer `5`-flow directly from the minimal `(m + 1)`-zero
`4`-flow `ringMinimalFourFlow m` on the connected bridgeless `3`-regular cubic graph
`cubicPetersenRing m` (`flowResistance = m + 1`), where `unit_dominance` fails for every `4`-flow
and `oddZero_dominance` fails for every minimal `4`-flow. -/
theorem hasNowhereZeroIntFlow_five_cubicPetersenRing (m : ℕ) :
    HasNowhereZeroIntFlow (cubicPetersenRing m) 5 :=
  hasNowhereZeroIntFlow_five_of_intFourFlow_directional_oddZero_dominance
    (isLooplessCubic_cubicPetersenRing m).1
    (isIntFourFlow_ringMinimalFourFlow m)
    (cubicPetersenRing_minimalFourFlow_satisfies_directional_oddZero_dominance m)

end TruthMines.TutteFiveFlowConjecture
