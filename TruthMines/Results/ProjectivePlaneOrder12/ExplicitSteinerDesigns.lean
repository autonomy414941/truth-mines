module

public import Mathlib.Data.Nat.Bitwise
public import TruthMines.Results.ProjectivePlaneOrder12.DualArcCapBound

/-!
# Explicit `S(2, 4, 40)` Designs: `PG(3, 3)` (`10`-Subplane Sharpness) and a Non-`PG(3, 3)` `8`-Subplane Witness

This module constructs and kernel-verifies (via pure `decide` bitmask certificates comparing against
`0`, with zero `native_decide`) two concrete Steiner systems `S(2, 4, 40)` on `Fin 40`:

1. **`pg3_3`**: the `40`-point, `130`-line projective space `PG(3, 3)` over `𝔽₃`, identified
   with the normalized homogeneous coordinate vectors in `Fin 4 → Fin 3`, satisfying the
   Veblen–Young plane-spanning axiom (`pg3_3_satisfiesVeblenYoung`) and admitting the
   `10`-element elliptic-paraboloid tangent-plane family `ellipticOvoidSubplanes` with no block in
   three subplanes (`card_le_10_of_twoBounded` is strictly sharp at `10`).
2. **`nonProjective8Witness`**: a `130`-block Steiner system `S(2, 4, 40)` admitting an
   `8`-element two-bounded family `nonProjective8Subplanes` of order-`3` subplanes while
   violating the Veblen–Young plane-spanning axiom on `{0, 1, 2, 3}` and `{0, 22, 23, 24}`, so it
   is non-isomorphic to `pg3_3` (`IsEmpty (SteinerIso nonProjective8Witness pg3_3)`).
   Together with `WittMoebiusRigidity`, this proves that `8` is the exact maximum number of
   two-bounded order-`3` subplanes in any non-`PG(3, 3)` Steiner system `S(2, 4, 40)`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.ProjectivePlaneOrder12

open scoped BigOperators

/-! ## Veblen–Young plane-spanning property and `SteinerIso` invariance -/

namespace Steiner4_40

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A Steiner system `D : Steiner4_40 V` satisfies the Veblen–Young plane-spanning axiom if
every pair of distinct intersecting blocks lies in an order-`3` subplane of `D`. -/
def SatisfiesVeblenYoung (D : Steiner4_40 V) : Prop :=
  ∀ ⦃B₁ B₂ : Finset V⦄, B₁ ∈ D.blocks → B₂ ∈ D.blocks → B₁ ≠ B₂ → (B₁ ∩ B₂).Nonempty →
    ∃ U : Finset V, D.IsOrder3Subplane U ∧ B₁ ⊆ U ∧ B₂ ⊆ U

/-- Any `Steiner4_40` design containing `40` distinct order-`3` subplanes satisfies
`SatisfiesVeblenYoung` (`40 * (13 * 12) = 6240` ordered intersecting block pairs). -/
theorem satisfiesVeblenYoung_of_40_subplanes (D : Steiner4_40 V)
    {planes : Finset (Finset V)} (hcard : planes.card = 40)
    (hplanes : ∀ ⦃U : Finset V⦄, U ∈ planes → D.IsOrder3Subplane U) :
    D.SatisfiesVeblenYoung := by
  let interPairs : Finset (Finset V × Finset V) :=
    (D.blocks ×ˢ D.blocks).filter (fun p => p.1 ≠ p.2 ∧ (p.1 ∩ p.2).Nonempty)
  let subplanePairs : Finset V → Finset (Finset V × Finset V) := fun U =>
    (D.internalBlocks U ×ˢ D.internalBlocks U).filter (fun p => p.1 ≠ p.2)
  let pointPairs : V → Finset (Finset V × Finset V) := fun x =>
    (D.blocksThrough x ×ˢ D.blocksThrough x).filter (fun p => p.1 ≠ p.2)
  have hsub_inter : planes.biUnion subplanePairs ⊆ interPairs := by
    intro ⟨B₁, B₂⟩ hp
    rcases Finset.mem_biUnion.mp hp with ⟨U, hU, hpU⟩
    simp only [subplanePairs, Finset.mem_filter, Finset.mem_product] at hpU
    have h1 := Finset.mem_filter.mp hpU.1.1
    have h2 := Finset.mem_filter.mp hpU.1.2
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1.1, h2.1⟩, hpU.2,
      D.internalBlocks_inter_nonempty (hplanes hU) hpU.1.1 hpU.1.2⟩
  have hdisj_sub : Set.PairwiseDisjoint (↑planes) subplanePairs := by
    intro U₁ hU₁ U₂ hU₂ hne
    change Disjoint (subplanePairs U₁) (subplanePairs U₂)
    rw [Finset.disjoint_left]
    intro ⟨B₁, B₂⟩ hp₁ hp₂
    simp only [subplanePairs, internalBlocks, Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
    have hcap_mem : U₁ ∩ U₂ ∈ D.blocks :=
      D.subplane_inter_mem_blocks (hplanes hU₁) (hplanes hU₂) hne
    have hcap4 : (U₁ ∩ U₂).card = 4 := D.block_card hcap_mem
    have hB₁_eq : B₁ = U₁ ∩ U₂ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_inter hp₁.1.1.2 hp₂.1.1.2)
        (by rw [hcap4, D.block_card hp₁.1.1.1])
    have hB₂_eq : B₂ = U₁ ∩ U₂ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_inter hp₁.1.2.2 hp₂.1.2.2)
        (by rw [hcap4, D.block_card hp₁.1.2.1])
    exact hp₁.2 (hB₁_eq.trans hB₂_eq.symm)
  have hcard_lhs : (planes.biUnion subplanePairs).card = 6240 := by
    rw [Finset.card_biUnion hdisj_sub]
    have h156 : ∀ U ∈ planes, (subplanePairs U).card = 156 := by
      intro U hU
      rw [card_offDiagPairs, D.card_internalBlocks (hplanes hU)]
    rw [Finset.sum_const_nat h156, hcard]
  have hinter_sub_pts : interPairs ⊆ Finset.univ.biUnion pointPairs := by
    intro ⟨B₁, B₂⟩ hp
    simp only [interPairs, Finset.mem_filter, Finset.mem_product] at hp
    obtain ⟨x, hx⟩ := hp.2.2
    rw [Finset.mem_inter] at hx
    refine Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ x, ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨hp.1.1, hx.1⟩, Finset.mem_filter.mpr ⟨hp.1.2, hx.2⟩⟩, hp.2.1⟩
  have hcard_rhs : interPairs.card ≤ 6240 := by
    calc interPairs.card
        ≤ (Finset.univ.biUnion pointPairs).card := Finset.card_le_card hinter_sub_pts
      _ ≤ ∑ x : V, (pointPairs x).card := Finset.card_biUnion_le
      _ = 40 * 156 := by
          have h156 : ∀ x ∈ (Finset.univ : Finset V), (pointPairs x).card = 156 := by
            intro x _
            rw [card_offDiagPairs, D.card_blocksThrough x]
          rw [Finset.sum_const_nat h156, Finset.card_univ, D.card_points]
      _ = 6240 := by norm_num
  have hEq : planes.biUnion subplanePairs = interPairs :=
    Finset.eq_of_subset_of_card_le hsub_inter (by rw [hcard_lhs]; exact hcard_rhs)
  intro B₁ B₂ hB₁ hB₂ hne hnonempty
  have hmem : (B₁, B₂) ∈ planes.biUnion subplanePairs := by
    rw [hEq]
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hB₁, hB₂⟩, hne, hnonempty⟩
  rcases Finset.mem_biUnion.mp hmem with ⟨U, hU, hpU⟩
  simp only [subplanePairs, internalBlocks, Finset.mem_filter, Finset.mem_product] at hpU
  exact ⟨U, hplanes hU, hpU.1.1.2, hpU.1.2.2⟩

end Steiner4_40

namespace SteinerIso

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  {D₁ : Steiner4_40 V} {D₂ : Steiner4_40 W}

/-- Symmetric inverse of a `SteinerIso`. -/
def symm (iso : SteinerIso D₁ D₂) : SteinerIso D₂ D₁ where
  toEquiv := iso.toEquiv.symm
  map_mem_blocks := by
    intro B
    have himg : (B.image iso.toEquiv.symm).image iso.toEquiv = B := by
      ext y
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨x, ⟨z, hz, rfl⟩, rfl⟩
        exact Equiv.apply_symm_apply _ _ ▸ hz
      · intro hy
        exact ⟨iso.toEquiv.symm y, ⟨y, hy, rfl⟩, Equiv.apply_symm_apply _ _⟩
    rw [← iso.map_mem_blocks, himg]

/-- Composition of two `SteinerIso` equivalences. -/
def trans {X : Type*} [Fintype X] [DecidableEq X] {D₃ : Steiner4_40 X}
    (iso₁ : SteinerIso D₁ D₂) (iso₂ : SteinerIso D₂ D₃) : SteinerIso D₁ D₃ where
  toEquiv := iso₁.toEquiv.trans iso₂.toEquiv
  map_mem_blocks := by
    intro B
    have himg : B.image (iso₁.toEquiv.trans iso₂.toEquiv) =
        (B.image iso₁.toEquiv).image iso₂.toEquiv := by
      rw [Finset.image_image]; rfl
    rw [himg, iso₂.map_mem_blocks, iso₁.map_mem_blocks]

/-- `SteinerIso` preserves order-`3` subplanes. -/
theorem map_isOrder3Subplane (iso : SteinerIso D₁ D₂) {U : Finset V}
    (hU : D₁.IsOrder3Subplane U) :
    D₂.IsOrder3Subplane (U.image iso.toEquiv) := by
  refine ⟨?_, ?_⟩
  · rw [Finset.card_image_of_injective _ iso.toEquiv.injective, hU.1]
  · intro x y hx hy hxy B hB hxB hyB
    rcases Finset.mem_image.mp hx with ⟨x₀, hx₀, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨y₀, hy₀, rfl⟩
    have hx₀y₀ : x₀ ≠ y₀ := fun h => hxy (congrArg iso.toEquiv h)
    let B₀ : Finset V := B.image iso.toEquiv.symm
    have hB₀_img : B₀.image iso.toEquiv = B := by
      ext z
      simp only [B₀, Finset.mem_image]
      constructor
      · rintro ⟨u, ⟨w, hw, rfl⟩, rfl⟩; simpa using hw
      · intro hz; exact ⟨iso.toEquiv.symm z, ⟨z, hz, rfl⟩, Equiv.apply_symm_apply _ _⟩
    have hB₀ : B₀ ∈ D₁.blocks := iso.map_mem_blocks.mp (hB₀_img.symm ▸ hB)
    have hx₀B₀ : x₀ ∈ B₀ := Finset.mem_image.mpr ⟨iso.toEquiv x₀, hxB, by simp⟩
    have hy₀B₀ : y₀ ∈ B₀ := Finset.mem_image.mpr ⟨iso.toEquiv y₀, hyB, by simp⟩
    have hsub := hU.2 hx₀ hy₀ hx₀y₀ hB₀ hx₀B₀ hy₀B₀
    rw [← hB₀_img]
    exact Finset.image_subset_image hsub

/-- `SteinerIso` preserves the Veblen–Young plane-spanning property. -/
theorem satisfiesVeblenYoung (iso : SteinerIso D₁ D₂) (hvy : D₁.SatisfiesVeblenYoung) :
    D₂.SatisfiesVeblenYoung := by
  intro B₁ B₂ hB₁ hB₂ hne hnonempty
  let A₁ : Finset V := B₁.image iso.toEquiv.symm
  let A₂ : Finset V := B₂.image iso.toEquiv.symm
  have hA₁_img : A₁.image iso.toEquiv = B₁ := by
    ext z
    simp only [A₁, Finset.mem_image]
    constructor
    · rintro ⟨u, ⟨w, hw, rfl⟩, rfl⟩; simpa using hw
    · intro hz; exact ⟨iso.toEquiv.symm z, ⟨z, hz, rfl⟩, Equiv.apply_symm_apply _ _⟩
  have hA₂_img : A₂.image iso.toEquiv = B₂ := by
    ext z
    simp only [A₂, Finset.mem_image]
    constructor
    · rintro ⟨u, ⟨w, hw, rfl⟩, rfl⟩; simpa using hw
    · intro hz; exact ⟨iso.toEquiv.symm z, ⟨z, hz, rfl⟩, Equiv.apply_symm_apply _ _⟩
  have hA₁ : A₁ ∈ D₁.blocks := iso.map_mem_blocks.mp (hA₁_img.symm ▸ hB₁)
  have hA₂ : A₂ ∈ D₁.blocks := iso.map_mem_blocks.mp (hA₂_img.symm ▸ hB₂)
  have hAne : A₁ ≠ A₂ := fun h => hne (hA₁_img ▸ hA₂_img ▸ congrArg (Finset.image iso.toEquiv) h)
  obtain ⟨z, hz⟩ := hnonempty
  rw [Finset.mem_inter] at hz
  have hAnonempty : (A₁ ∩ A₂).Nonempty :=
    ⟨iso.toEquiv.symm z, Finset.mem_inter.mpr
      ⟨Finset.mem_image.mpr ⟨z, hz.1, rfl⟩, Finset.mem_image.mpr ⟨z, hz.2, rfl⟩⟩⟩
  obtain ⟨U, hU, hsub1, hsub2⟩ := hvy hA₁ hA₂ hAne hAnonempty
  refine ⟨U.image iso.toEquiv, iso.map_isOrder3Subplane hU, ?_, ?_⟩
  · rw [← hA₁_img]; exact Finset.image_subset_image hsub1
  · rw [← hA₂_img]; exact Finset.image_subset_image hsub2

end SteinerIso

/-! ## Kernel-certified `40`-bit `Nat` mask builder on `Fin 40` (zero `native_decide`) -/

lemma nat_eq_of_xor_eq_zero {a b : ℕ} (h : (a ^^^ b) = 0) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  have htb : (a ^^^ b).testBit i = false := by rw [h, Nat.zero_testBit]
  rw [Nat.testBit_xor] at htb
  cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp_all

lemma nat_xor_self (a : ℕ) : (a ^^^ a) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, Nat.zero_testBit]
  simp

lemma maskToFinset_subset_of_and_xor {m₁ m₂ : ℕ} (h : ((m₁ &&& m₂) ^^^ m₁) = 0) :
    maskToFinset m₁ ⊆ maskToFinset m₂ := by
  have hand : (m₁ &&& m₂) = m₁ := nat_eq_of_xor_eq_zero h
  intro x hx
  rw [mem_maskToFinset] at hx ⊢
  have htb : (m₁ &&& m₂).testBit x.val = m₁.testBit x.val := congrArg (fun n => n.testBit x.val) hand
  rw [Nat.testBit_and, hx, Bool.true_and] at htb
  exact htb

/-- Pairwise distinctness of a `List ℕ` checked solely via `(m ^^^ n) == 0`! -/
def pairwiseXorNonzero : List ℕ → Bool
  | [] => true
  | m :: ms => ms.all (fun n => !((m ^^^ n) == 0)) && pairwiseXorNonzero ms

lemma nodup_of_pairwiseXorNonzero {xs : List ℕ} (h : pairwiseXorNonzero xs = true) :
    xs.Nodup := by
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons m ms ih =>
      simp only [pairwiseXorNonzero, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
        beq_eq_false_iff_ne] at h
      refine List.Pairwise.cons ?_ (ih h.2)
      intro n hn hEq
      exact h.1 n hn (hEq ▸ nat_xor_self m)

lemma mem_of_any_xor_zero {xs : List ℕ} {c : ℕ}
    (h : xs.any (fun m => (m ^^^ c) == 0) = true) : c ∈ xs := by
  rw [List.any_eq_true] at h
  rcases h with ⟨m, hm, hxor⟩
  rw [beq_iff_eq] at hxor
  exact (nat_eq_of_xor_eq_zero hxor) ▸ hm

/-- Boolean certificate checking that `uMask` is an order-`3` subplane of
`mkSteiner4_40OfMasks blockMasks` (`== 0` comparisons only!). -/
def validSubplaneMask (blockMasks : List ℕ) (uMask : ℕ) : Bool :=
  ((uMask >>> 40) == 0) &&
    (countBits 40 uMask == 13) &&
    (13 ≤ (blockMasks.filter (fun b => ((b &&& uMask) ^^^ b) == 0)).length)

lemma isOrder3Subplane_of_validSubplaneMask {blockMasks : List ℕ}
    (hvalid : validSteinerMasks blockMasks = true) {uMask : ℕ}
    (hu : validSubplaneMask blockMasks uMask = true) :
    (mkSteiner4_40OfMasks blockMasks hvalid).IsOrder3Subplane (maskToFinset uMask) := by
  let D := mkSteiner4_40OfMasks blockMasks hvalid
  simp only [validSubplaneMask, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hu
  rcases hu with ⟨⟨_, hbits13⟩, hlen13⟩
  have hU_card : (maskToFinset uMask).card = 13 := by
    rw [card_maskToFinset, hbits13]
  refine ⟨hU_card, ?_⟩
  simp only [validSteinerMasks, Bool.and_eq_true, allTail_eq_true, beq_iff_eq] at hvalid
  rcases hvalid with ⟨⟨_, hall⟩, hpw_bool⟩
  have hpw := pairwise_of_pairwiseAtMostOne hpw_bool
  have hnodup : blockMasks.Nodup := by
    refine hpw.imp_of_mem ?_
    intro m n hm _ hand hEq
    subst hEq
    rw [Nat.and_self] at hand
    have hle1 := card_maskToFinset_le_one_of_and_pred_eq_zero hand
    rw [card_maskToFinset, (hall m hm).2] at hle1
    omega
  let subMasks := blockMasks.filter (fun b => ((b &&& uMask) ^^^ b) == 0)
  have hsub_nodup : subMasks.Nodup := hnodup.filter _
  let subBlocks : Finset (Finset (Fin 40)) := subMasks.toFinset.image maskToFinset
  have hinj : Set.InjOn maskToFinset (↑subMasks.toFinset) := by
    intro m₁ hm₁ m₂ hm₂ heq
    rw [Finset.mem_coe, List.mem_toFinset, List.mem_filter] at hm₁ hm₂
    exact maskToFinset_inj_of_lt
      (lt_two_pow_40_of_shiftRight (hall m₁ hm₁.1).1)
      (lt_two_pow_40_of_shiftRight (hall m₂ hm₂.1).1) heq
  have hsub_card : 13 ≤ subBlocks.card := by
    rw [Finset.card_image_of_injOn hinj, List.toFinset_card_of_nodup hsub_nodup]
    exact hlen13
  have hsub_in_D : ∀ B ∈ subBlocks, B ∈ D.blocks ∧ B ⊆ maskToFinset uMask := by
    intro B hB
    rcases Finset.mem_image.mp hB with ⟨b, hb, rfl⟩
    rw [List.mem_toFinset, List.mem_filter, beq_iff_eq] at hb
    refine ⟨?_, maskToFinset_subset_of_and_xor hb.2⟩
    change maskToFinset b ∈ blockMasks.toFinset.image maskToFinset
    exact Finset.mem_image.mpr ⟨b, List.mem_toFinset.mpr hb.1, rfl⟩
  let ordU : Finset (Fin 40 × Fin 40) :=
    (maskToFinset uMask ×ˢ maskToFinset uMask).filter (fun p => p.1 ≠ p.2)
  let bp : Finset (Fin 40) → Finset (Fin 40 × Fin 40) := fun B =>
    (B ×ˢ B).filter (fun p => p.1 ≠ p.2)
  have hdisj_bp : Set.PairwiseDisjoint (↑subBlocks) bp := by
    intro B₁ hB₁ B₂ hB₂ hne
    change Disjoint (bp B₁) (bp B₂)
    rw [Finset.disjoint_left]
    intro ⟨u, v⟩ h1 h2
    simp only [bp, Finset.mem_filter, Finset.mem_product] at h1 h2
    obtain ⟨B₀, -, huniq⟩ := D.existsUnique_block h1.2
    exact hne ((huniq B₁ ⟨(hsub_in_D B₁ hB₁).1, h1.1.1, h1.1.2⟩).trans
      (huniq B₂ ⟨(hsub_in_D B₂ hB₂).1, h2.1.1, h2.1.2⟩).symm)
  have hbp_sub : subBlocks.biUnion bp ⊆ ordU := by
    intro ⟨u, v⟩ huv
    rcases Finset.mem_biUnion.mp huv with ⟨B, hB, huvB⟩
    simp only [bp, ordU, Finset.mem_filter, Finset.mem_product] at huvB ⊢
    have hBU := (hsub_in_D B hB).2
    exact ⟨⟨hBU huvB.1.1, hBU huvB.1.2⟩, huvB.2⟩
  have hordU_card : ordU.card = 156 := by
    rw [Steiner4_40.card_offDiagPairs, hU_card]
  have hbp_card : 156 ≤ (subBlocks.biUnion bp).card := by
    rw [Finset.card_biUnion hdisj_bp]
    have h12 : ∀ B ∈ subBlocks, (bp B).card = 12 := by
      intro B hB
      rw [Steiner4_40.card_offDiagPairs, D.block_card (hsub_in_D B hB).1]
    rw [Finset.sum_const_nat h12]
    omega
  have hEq : subBlocks.biUnion bp = ordU :=
    Finset.eq_of_subset_of_card_le hbp_sub (by rw [hordU_card]; exact hbp_card)
  intro x y hx hy hxy B hB hxB hyB
  have hxy_in : (x, y) ∈ subBlocks.biUnion bp := by
    rw [hEq]
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hxy⟩
  rcases Finset.mem_biUnion.mp hxy_in with ⟨L, hL, hxyL⟩
  simp only [bp, Finset.mem_filter, Finset.mem_product] at hxyL
  obtain ⟨B₀, -, huniq⟩ := D.existsUnique_block hxy
  have hBL : B = L :=
    (huniq B ⟨hB, hxB, hyB⟩).trans (huniq L ⟨(hsub_in_D L hL).1, hxyL.1.1, hxyL.1.2⟩).symm
  exact hBL ▸ (hsub_in_D L hL).2

/-- Boolean certificate checking that `subMasks` encodes a duplicate-free two-bounded family of `k`
order-`3` subplanes (`== 0` comparisons on large masks only!). -/
def validTwoBoundedFamilyMasks (blockMasks subMasks : List ℕ) (k : ℕ) : Bool :=
  (subMasks.length == k) &&
    pairwiseXorNonzero subMasks &&
    subMasks.all (validSubplaneMask blockMasks) &&
    blockMasks.all (fun b => (subMasks.filter (fun u => ((b &&& u) ^^^ b) == 0)).length ≤ 2)

lemma isTwoBoundedSubplaneFamily_of_masks {blockMasks subMasks : List ℕ} {k : ℕ}
    (hvalid : validSteinerMasks blockMasks = true)
    (hfam : validTwoBoundedFamilyMasks blockMasks subMasks k = true) :
    let D := mkSteiner4_40OfMasks blockMasks hvalid
    let S := subMasks.toFinset.image maskToFinset
    D.IsTwoBoundedSubplaneFamily S ∧ S.card = k := by
  let D := mkSteiner4_40OfMasks blockMasks hvalid
  let S := subMasks.toFinset.image maskToFinset
  simp only [validTwoBoundedFamilyMasks, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    beq_iff_eq] at hfam
  rcases hfam with ⟨⟨⟨hlen, hxor_nd⟩, hall_sub⟩, hall_le2⟩
  have hnodup : subMasks.Nodup := nodup_of_pairwiseXorNonzero hxor_nd
  have hinj : Set.InjOn maskToFinset (↑subMasks.toFinset) := by
    intro u₁ hu₁ u₂ hu₂ heq
    rw [Finset.mem_coe, List.mem_toFinset] at hu₁ hu₂
    have h1 := hall_sub u₁ hu₁
    have h2 := hall_sub u₂ hu₂
    simp only [validSubplaneMask, Bool.and_eq_true, beq_iff_eq] at h1 h2
    exact maskToFinset_inj_of_lt
      (lt_two_pow_40_of_shiftRight h1.1.1)
      (lt_two_pow_40_of_shiftRight h2.1.1) heq
  have hcard : S.card = k := by
    rw [Finset.card_image_of_injOn hinj, List.toFinset_card_of_nodup hnodup, hlen]
  refine ⟨⟨?_, ?_⟩, hcard⟩
  · intro U hU
    rcases Finset.mem_image.mp hU with ⟨u, hu, rfl⟩
    rw [List.mem_toFinset] at hu
    exact isOrder3Subplane_of_validSubplaneMask hvalid (hall_sub u hu)
  · intro B hB
    change B ∈ blockMasks.toFinset.image maskToFinset at hB
    rcases Finset.mem_image.mp hB with ⟨b, hb, rfl⟩
    rw [List.mem_toFinset] at hb
    have hsub_filt : S.filter (maskToFinset b ⊆ ·) ⊆
        (subMasks.filter (fun u => ((b &&& u) ^^^ b) == 0)).toFinset.image maskToFinset := by
      intro U hU
      rw [Finset.mem_filter] at hU
      rcases Finset.mem_image.mp hU.1 with ⟨u, hu, rfl⟩
      rw [List.mem_toFinset] at hu
      refine Finset.mem_image.mpr ⟨u, ?_, rfl⟩
      rw [List.mem_toFinset, List.mem_filter, beq_iff_eq]
      refine ⟨hu, ?_⟩
      have hand : (b &&& u) = b := by
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Nat.testBit_and]
        by_cases hi : i < 40
        · by_cases hbi : b.testBit i = true
          · have hmem_u : (⟨i, hi⟩ : Fin 40) ∈ maskToFinset u :=
              hU.2 (mem_maskToFinset.mpr hbi)
            rw [mem_maskToFinset] at hmem_u
            rw [hbi, hmem_u]; rfl
          · simp [hbi]
        · have hvalid' := hvalid
          simp only [validSteinerMasks, Bool.and_eq_true, allTail_eq_true, beq_iff_eq] at hvalid'
          have hblt : b < 2 ^ 40 := lt_two_pow_40_of_shiftRight (hvalid'.1.2 b hb).1
          have hpow : 2 ^ 40 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
          rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hblt hpow)]; rfl
      rw [hand, nat_xor_self]
    calc (S.filter (maskToFinset b ⊆ ·)).card
        ≤ ((subMasks.filter (fun u => ((b &&& u) ^^^ b) == 0)).toFinset.image maskToFinset).card :=
            Finset.card_le_card hsub_filt
      _ ≤ (subMasks.filter (fun u => ((b &&& u) ^^^ b) == 0)).toFinset.card := Finset.card_image_le
      _ ≤ (subMasks.filter (fun u => ((b &&& u) ^^^ b) == 0)).length := List.toFinset_card_le _
      _ ≤ 2 := hall_le2 b hb

/-! ## `PG(3, 3)` (`pg3_3`), Veblen–Young satisfaction, and `10`-subplane sharpness -/


/-- The `40` projective plane masks of `PG(3, 3)`. -/
def pg3_3AllPlaneMasks : List ℕ := [
  0x1fff, 0x3fe00f, 0x7fc0000f, 0x381c0e071, 0x38e381c01, 0x3f0070381,
  0x1c01f80381, 0x1c0e070071, 0x1c7000fc01, 0x2492492492, 0x24a4a49242, 0x24c9124922,
  0x2a150a8a18, 0x2a28614548, 0x2a429430a8, 0x31188c5114, 0x31232228c4, 0x3144518624,
  0x4618a22624, 0x4623119114, 0x46444c48c4, 0x4912648922, 0x4924924492, 0x4949093242,
  0x50952150a8, 0x50a8542a18, 0x50c28a8548, 0x8515142548, 0x85284a90a8, 0x8542a14a18,
  0x88989188c4, 0x88a30c4624, 0x88c4623114, 0x9212525242, 0x9224892922, 0x9249248492,
  0xe001c71c01, 0xe00e00e381, 0xe070380071, 0xff8000000f
]




/-- Normalized homogeneous coordinate vector `(x₀, x₁, x₂, x₃) : Fin 4 → Fin 3` (first nonzero
coordinate equal to `1`) of a point `p : Fin 40` of `PG(3, 3)`. -/
def pgHomogeneousVec (p : Fin 40) : Fin 4 → Fin 3 :=
  if _h0 : p.val = 0 then ![0, 0, 0, 1]
  else if h1 : p.val < 4 then ![0, 0, 1, ⟨p.val - 1, by omega⟩]
  else if h2 : p.val < 13 then ![0, 1, ⟨(p.val - 4) / 3, by omega⟩, ⟨(p.val - 4) % 3, by omega⟩]
  else
    have hp : p.val < 40 := p.isLt
    ![1, ⟨(p.val - 13) / 9, by omega⟩, ⟨((p.val - 13) / 3) % 3, by omega⟩,
      ⟨(p.val - 13) % 3, by omega⟩]

/-- Two points of `Fin 40` have distinct normalized homogeneous coordinate vectors in `𝔽₃⁴`. -/
theorem pgHomogeneousVec_injective : Function.Injective pgHomogeneousVec := by
  have hdec : (List.finRange 40).all (fun p =>
      (List.finRange 40).all (fun q =>
        (p == q) || !(List.finRange 4).all (fun k =>
          pgHomogeneousVec p k == pgHomogeneousVec q k))) = true := by decide
  intro p q hpq
  rw [List.all_eq_true] at hdec
  have hp := hdec p (List.mem_finRange p)
  rw [List.all_eq_true] at hp
  have hq := hp q (List.mem_finRange q)
  simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hq
  rcases hq with rfl | hnot
  · rfl
  · exfalso
    have hall_eq : ((List.finRange 4).all fun k =>
        pgHomogeneousVec p k == pgHomogeneousVec q k) = true := by
      rw [List.all_eq_true]
      intro k _
      simp [hpq]
    rw [hall_eq] at hnot
    cases hnot

/-- Helper locating the lowest set bit of `m` in `[start, 39]`. -/
def findSetBitFrom (m : ℕ) : List (Fin 40) → Option (Fin 40)
  | [] => none
  | p :: ps => if m.testBit p.val then some p else findSetBitFrom m ps

/-- Every block `B ∈ pg3_3.blocks` is an `𝔽₃`-projective line (spanned in `Fin 4 → Fin 3` by
two distinct points `p ≠ q`). -/
theorem pg3_3_blocks_are_projectiveLines :
    ∀ B ∈ pg3_3.blocks, ∃ p q : Fin 40, p ≠ q ∧
      ∀ r ∈ B, ∃ a b : Fin 3, (a ≠ 0 ∨ b ≠ 0) ∧
        ∀ k : Fin 4, (pgHomogeneousVec r k).val =
          (a.val * (pgHomogeneousVec p k).val + b.val * (pgHomogeneousVec q k).val) % 3 := by
  have hcheck : pg3_3BlockMasks.all (fun m =>
      match findSetBitFrom m (List.finRange 40) with
      | none => false
      | some p =>
          match findSetBitFrom m ((List.finRange 40).filter (fun x => !(x == p))) with
          | none => false
          | some q =>
              !(p == q) &&
                (List.finRange 40).all (fun r =>
                  !m.testBit r.val ||
                    (List.finRange 3).any (fun a =>
                      (List.finRange 3).any (fun b =>
                        (!(a == 0) || !(b == 0)) &&
                          (List.finRange 4).all (fun k =>
                            (pgHomogeneousVec r k).val ==
                              (a.val * (pgHomogeneousVec p k).val +
                                b.val * (pgHomogeneousVec q k).val) % 3))))) = true := by decide
  intro B hB
  change B ∈ pg3_3BlockMasks.toFinset.image maskToFinset at hB
  rcases Finset.mem_image.mp hB with ⟨m, hm, rfl⟩
  rw [List.mem_toFinset] at hm
  rw [List.all_eq_true] at hcheck
  have hm_ok := hcheck m hm
  cases hp : findSetBitFrom m (List.finRange 40) with
  | none => rw [hp] at hm_ok; cases hm_ok
  | some p =>
      rw [hp] at hm_ok
      dsimp only at hm_ok
      cases hq : findSetBitFrom m ((List.finRange 40).filter (fun x => !(x == p))) with
      | none => rw [hq] at hm_ok; cases hm_ok
      | some q =>
          rw [hq] at hm_ok
          dsimp only at hm_ok
          simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true,
            List.any_eq_true, List.mem_finRange, forall_const, true_and, beq_iff_eq,
            beq_eq_false_iff_ne] at hm_ok
          refine ⟨p, q, hm_ok.1, ?_⟩
          intro r hr
          rw [mem_maskToFinset] at hr
          rcases hm_ok.2 r with hfalse | ⟨a, b, hab, hk⟩
          · rw [hr] at hfalse; cases hfalse
          · exact ⟨a, b, hab, hk⟩

/-- `pg3_3` contains all `40` projective planes of `PG(3, 3)` and therefore satisfies the
Veblen–Young plane-spanning axiom (`SatisfiesVeblenYoung`). -/
theorem pg3_3_satisfiesVeblenYoung : pg3_3.SatisfiesVeblenYoung := by
  have hplanes_ok :
      ((pg3_3AllPlaneMasks.length == 40) &&
        pairwiseXorNonzero pg3_3AllPlaneMasks &&
        pg3_3AllPlaneMasks.all (validSubplaneMask pg3_3BlockMasks)) = true := by
    decide
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hplanes_ok
  rcases hplanes_ok with ⟨⟨hlen, hxor_nd⟩, hall⟩
  have hnodup : pg3_3AllPlaneMasks.Nodup := nodup_of_pairwiseXorNonzero hxor_nd
  let planes : Finset (Finset (Fin 40)) := pg3_3AllPlaneMasks.toFinset.image maskToFinset
  have hinj : Set.InjOn maskToFinset (↑pg3_3AllPlaneMasks.toFinset) := by
    intro u₁ hu₁ u₂ hu₂ heq
    rw [Finset.mem_coe, List.mem_toFinset] at hu₁ hu₂
    have h1 := hall u₁ hu₁
    have h2 := hall u₂ hu₂
    simp only [validSubplaneMask, Bool.and_eq_true, beq_iff_eq] at h1 h2
    exact maskToFinset_inj_of_lt
      (lt_two_pow_40_of_shiftRight h1.1.1)
      (lt_two_pow_40_of_shiftRight h2.1.1) heq
  have hcard : planes.card = 40 := by
    rw [Finset.card_image_of_injOn hinj, List.toFinset_card_of_nodup hnodup, hlen]
  refine pg3_3.satisfiesVeblenYoung_of_40_subplanes hcard ?_
  intro U hU
  rcases Finset.mem_image.mp hU with ⟨u, hu, rfl⟩
  rw [List.mem_toFinset] at hu
  exact isOrder3Subplane_of_validSubplaneMask validSteinerMasks_pg3_3 (hall u hu)


/-- **Sharpness of `|S| ≤ 10` (`card_le_10_of_twoBounded`):**
`pg3_3` admits a two-bounded family of `10` order-`3` subplanes. -/
theorem ellipticOvoidSubplanes_twoBounded_and_card :
    pg3_3.IsTwoBoundedSubplaneFamily ellipticOvoidSubplanes ∧
      ellipticOvoidSubplanes.card = 10 := by
  have hfam : validTwoBoundedFamilyMasks pg3_3BlockMasks ellipticOvoidPlaneMasks 10 =
      true := by decide
  exact isTwoBoundedSubplaneFamily_of_masks validSteinerMasks_pg3_3 hfam

/-! ## Non-`PG(3, 3)` `8`-subplane witness (`nonProjective8Witness`) -/


/-- **Sharpness of `|S| ≤ 8` among non-`PG(3, 3)` designs:**
`nonProjective8Witness` admits a two-bounded family of `8` order-`3` subplanes. -/
theorem nonProjective8Subplanes_twoBounded_and_card :
    nonProjective8Witness.IsTwoBoundedSubplaneFamily nonProjective8Subplanes ∧
      nonProjective8Subplanes.card = 8 := by
  have hfam : validTwoBoundedFamilyMasks nonProjective8BlockMasks
      nonProjective8SubplaneMasks 8 = true := by decide
  exact isTwoBoundedSubplaneFamily_of_masks validSteinerMasks_nonProjective8 hfam

private lemma mask_mem_nonProjective8 {c : ℕ}
    (h : nonProjective8BlockMasks.any (fun m => (m ^^^ c) == 0) = true) :
    maskToFinset c ∈ nonProjective8Witness.blocks :=
  Finset.mem_image.mpr ⟨c, List.mem_toFinset.mpr (mem_of_any_xor_zero h), rfl⟩

/-- `nonProjective8Witness` violates the Veblen–Young plane-spanning axiom on its intersecting
blocks `{0, 1, 2, 3}` (`0xf`) and `{0, 22, 23, 24}` (`0x1c00001`), whose block closure already
reaches `14 > 13` points after four join steps. -/
theorem not_satisfiesVeblenYoung_nonProjective8Witness :
    ¬ nonProjective8Witness.SatisfiesVeblenYoung := by
  intro hvy
  let B₁ : Finset (Fin 40) := maskToFinset 0xf
  let B₂ : Finset (Fin 40) := maskToFinset 0x1c00001
  let J₁ : Finset (Fin 40) := maskToFinset 0x12400002 -- {1, 22, 25, 28}
  let J₂ : Finset (Fin 40) := maskToFinset 0x8004800002 -- {1, 23, 26, 39}
  let J₃ : Finset (Fin 40) := maskToFinset 0x49000002 -- {1, 24, 27, 30}
  let J₄ : Finset (Fin 40) := maskToFinset 0x840400004 -- {2, 22, 30, 35}
  have hmemB₁ : B₁ ∈ nonProjective8Witness.blocks := mask_mem_nonProjective8 (by decide)
  have hmemB₂ : B₂ ∈ nonProjective8Witness.blocks := mask_mem_nonProjective8 (by decide)
  have hmemJ₁ : J₁ ∈ nonProjective8Witness.blocks := mask_mem_nonProjective8 (by decide)
  have hmemJ₂ : J₂ ∈ nonProjective8Witness.blocks := mask_mem_nonProjective8 (by decide)
  have hmemJ₃ : J₃ ∈ nonProjective8Witness.blocks := mask_mem_nonProjective8 (by decide)
  have hmemJ₄ : J₄ ∈ nonProjective8Witness.blocks := mask_mem_nonProjective8 (by decide)
  have hne : B₁ ≠ B₂ := by
    intro h
    have : (22 : Fin 40) ∈ B₁ := h ▸ (by decide : (22 : Fin 40) ∈ B₂)
    exact (by decide : (22 : Fin 40) ∉ B₁) this
  have h0 : (0 : Fin 40) ∈ B₁ ∩ B₂ :=
    Finset.mem_inter.mpr ⟨by decide, by decide⟩
  obtain ⟨U, hU, hsub1, hsub2⟩ := hvy hmemB₁ hmemB₂ hne ⟨0, h0⟩
  have hJ₁_sub : J₁ ⊆ U := hU.2 (hsub1 (by decide : (1 : Fin 40) ∈ B₁))
    (hsub2 (by decide : (22 : Fin 40) ∈ B₂)) (by decide) hmemJ₁ (by decide) (by decide)
  have hJ₂_sub : J₂ ⊆ U := hU.2 (hsub1 (by decide : (1 : Fin 40) ∈ B₁))
    (hsub2 (by decide : (23 : Fin 40) ∈ B₂)) (by decide) hmemJ₂ (by decide) (by decide)
  have hJ₃_sub : J₃ ⊆ U := hU.2 (hsub1 (by decide : (1 : Fin 40) ∈ B₁))
    (hsub2 (by decide : (24 : Fin 40) ∈ B₂)) (by decide) hmemJ₃ (by decide) (by decide)
  have hJ₄_sub : J₄ ⊆ U := hU.2 (hsub1 (by decide : (2 : Fin 40) ∈ B₁))
    (hsub2 (by decide : (22 : Fin 40) ∈ B₂)) (by decide) hmemJ₄ (by decide) (by decide)
  let pts14 : Finset (Fin 40) :=
    maskToFinset (0xf ||| 0x1c00001 ||| 0x12400002 ||| 0x8004800002 ||| 0x49000002 ||| 0x840400004)
  have h14_sub : pts14 ⊆ U := by
    have hunion_eq : pts14 = B₁ ∪ B₂ ∪ J₁ ∪ J₂ ∪ J₃ ∪ J₄ := by
      ext x
      simp only [pts14, B₁, B₂, J₁, J₂, J₃, J₄, Finset.mem_union, mem_maskToFinset,
        Nat.testBit_or, Bool.or_eq_true]
    rw [hunion_eq]
    intro x hx
    simp only [Finset.mem_union] at hx
    rcases hx with (((((hx | hx) | hx) | hx) | hx) | hx)
    · exact hsub1 hx
    · exact hsub2 hx
    · exact hJ₁_sub hx
    · exact hJ₂_sub hx
    · exact hJ₃_sub hx
    · exact hJ₄_sub hx
  have h14_card : pts14.card = 14 := by
    rw [card_maskToFinset]
    decide
  have hle := Finset.card_le_card h14_sub
  rw [h14_card, hU.1] at hle
  omega

/-- `nonProjective8Witness` is not isomorphic to `pg3_3`. -/
theorem isEmpty_steinerIso_nonProjective8Witness_pg3_3 :
    IsEmpty (SteinerIso nonProjective8Witness pg3_3) :=
  ⟨fun iso => not_satisfiesVeblenYoung_nonProjective8Witness
    (iso.symm.satisfiesVeblenYoung pg3_3_satisfiesVeblenYoung)⟩

end TruthMines.Results.ProjectivePlaneOrder12
