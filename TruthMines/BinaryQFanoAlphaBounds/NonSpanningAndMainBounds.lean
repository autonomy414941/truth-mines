import TruthMines.BinaryQFanoAlphaBounds.GriesmerTransfer
import TruthMines.BinaryQFanoAlphaBounds.FarkasCertificateSoundness

/-!
# Non-Spanning Shadow-Defect Bounds (`45 ≤ |𝒳_H|`), Unconditional Section Bounds (`44 ≤ |𝒳_H|`,
`|β_H| ≤ 19`), and Global `2-(7, 3, 1)_2` Bounds (`92 ≤ |𝒩|`, `|𝒜| ≤ 35`, `1863` Non-`β`-Flats)

This module completes the non-spanning hyperplane-section theorem and all unconditional section and
global `2-(7, 3, 1)_2` consequences:

1. **Canonical Bit-Coordinate Normalization of Non-Spanning Sections**
   (`exists_canonical_m4_or_m5_coords`):
   using the rank-`4` alternating polarity `ωF` on `F = span(focalPoints 𝒦)` from
   `FarkasCertificateSoundness.lean`, eliminates `m ≤ 3` inner blocks through the radical generator
   `r` (`|𝒜'_H| ≤ 5 + 4m ≤ 17 < 19`), rules out non-TI inner blocks in `m = 4` (`|𝒜'_H| ≤ 16`)
   and mixed-TI spreads in `m = 5` (`|𝒜'_H| ≤ 7` for `≥ 4` non-TI, outer-degree `6 > 4` for `2`
   non-TI), and maps the `5` inner blocks via explicit `Sp(4, 2)` and Pattern-`t_2` automorphisms
   onto `canonicalM4InnerPlanes` or `canonicalM5InnerPlanes`.
2. **Unified Primal Shadow-Defect Double Counting & Non-Spanning Theorem**
   (`card_nonFocalPoints_ge_forty_five_of_span_ne_top`,
   `card_betaFlats_le_eighteen_of_span_ne_top`):
   double counting missed quotient pairs across the `32` outer points `H \ F` establishes the
   master inequality `64 ≤ ∑_{u=1}^{15} |HF \ (shadow(2u) ∪ shadow(2u ⊕ 1))| + 8|tr_{L_5}| +
   4|tr_{rad}| + 4|tr_{NTI}|`, refuting `m = 4` via `no_patternT2_subset_ge_nineteen` and `m = 5`
   via `no_betaFlat_profile_le_twelve`.
3. **Unconditional Section Bounds & Global `2-(7, 3, 1)_2` Bounds (Kurz 2026 Problems 8.1 & 8.2)**
   (`card_nonFocalPoints_ge_forty_four`, `card_betaFlats_le_nineteen`,
   `card_nonBetaFlats_ge_forty_four`, `max_betaFlats_bracket_fifteen_nineteen`,
   `card_nonAlphaPoints_inter_hyperplane_ge_forty_four`,
   `card_alphaPoints_inter_hyperplane_le_nineteen`, `card_nonAlphaPoints_ge_ninety_two`,
   `card_alphaPoints_le_thirty_five`, `card_nonDesignBetaFlats_ge_1863`,
   `card_designBetaFlats_le_804`).
-/

set_option autoImplicit false

namespace TruthMines.BinaryQFanoAlphaBounds

open scoped BigOperators Classical

/-! ## Section 1: Bit-Coordinate Projection on `F` and `PG(4, 2)` Plane/Line Extraction -/

private lemma xor_fin32_props :
    ∀ a b : Fin 32,
      (a.val ^^^ b.val) < 32 ∧
      ((a.val ^^^ a.val) = 0) ∧
      ((a.val ^^^ 0) = a.val) ∧
      ((0 ^^^ a.val) = a.val) ∧
      (((a.val ^^^ b.val) ^^^ b.val) = a.val) ∧
      ((a.val ^^^ b.val) = (b.val ^^^ a.val)) := by decide

private lemma xor_lt32 {x y : Nat} (hx : x < 32) (hy : y < 32) : (x ^^^ y) < 32 :=
  (xor_fin32_props ⟨x, hx⟩ ⟨y, hy⟩).1

private lemma xor_eq_zero_iff_lt32 {x y : Nat} (hx : x < 32) (hy : y < 32) :
    (x ^^^ y) = 0 ↔ x = y := by
  constructor
  · intro h0
    have h := (xor_fin32_props ⟨x, hx⟩ ⟨y, hy⟩).2.2.2.2.1
    dsimp only at h
    rw [h0, (xor_fin32_props ⟨y, hy⟩ ⟨0, by decide⟩).2.2.2.1] at h
    exact h.symm
  · rintro rfl
    exact (xor_fin32_props ⟨x, hx⟩ ⟨x, hx⟩).2.1

private lemma xor_cancel_right_lt32 {x y : Nat} (hx : x < 32) (hy : y < 32) :
    ((x ^^^ y) ^^^ y) = x :=
  (xor_fin32_props ⟨x, hx⟩ ⟨y, hy⟩).2.2.2.2.1

private lemma xor_comm_lt32 {x y : Nat} (hx : x < 32) (hy : y < 32) :
    (x ^^^ y) = (y ^^^ x) :=
  (xor_fin32_props ⟨x, hx⟩ ⟨y, hy⟩).2.2.2.2.2

private lemma xor_assoc_fin32 :
    ∀ a b c : Fin 16, ((a.val ^^^ b.val) ^^^ c.val) = (a.val ^^^ (b.val ^^^ c.val)) := by
  decide

private lemma nat_xor_assoc (x y z : Nat) : ((x ^^^ y) ^^^ z) = (x ^^^ (y ^^^ z)) := by
  apply Nat.eq_of_testBit_eq
  intro k
  simp [Nat.testBit_xor, Bool.bne_assoc]

private lemma nat_xor_self (x : Nat) : (x ^^^ x) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro k
  simp

private lemma nat_xor_comm (x y : Nat) : (x ^^^ y) = (y ^^^ x) := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_xor, Nat.testBit_xor]
  cases x.testBit k <;> cases y.testBit k <;> rfl

private lemma nat_xor_zero (x : Nat) : (x ^^^ 0) = x := by
  apply Nat.eq_of_testBit_eq
  intro k
  simp

private lemma nat_zero_xor (x : Nat) : (0 ^^^ x) = x := by
  rw [nat_xor_comm, nat_xor_zero]

private lemma nat_xor_cancel_right (x y : Nat) : ((x ^^^ y) ^^^ y) = x := by
  rw [nat_xor_assoc, nat_xor_self, nat_xor_zero]

private lemma nat_xor_cancel_left (x y : Nat) : (x ^^^ (x ^^^ y)) = y := by
  rw [← nat_xor_assoc, nat_xor_self, nat_zero_xor]

private lemma nat_xor_eq_zero_iff (x y : Nat) : (x ^^^ y) = 0 ↔ x = y := by
  constructor
  · intro h
    have hc := nat_xor_cancel_right x y
    rw [h, nat_zero_xor] at hc
    exact hc.symm
  · rintro rfl; exact nat_xor_self x

/-- Embed a bit index `p ∈ {0..31}` into `H` via `ψ : F ≃ₗ[ZMod 2] (Fin 5 → ZMod 2)`. -/
private noncomputable def ofBit {H : Type*} [AddCommGroup H] [Module (ZMod 2) H]
    {F : Submodule (ZMod 2) H} (ψ : F ≃ₗ[ZMod 2] (Fin 5 → ZMod 2)) (p : Nat) : H :=
  (ψ.symm (bit5ToVec p) : H)

private lemma ofBit_mem_F {H : Type*} [AddCommGroup H] [Module (ZMod 2) H]
    {F : Submodule (ZMod 2) H} (ψ : F ≃ₗ[ZMod 2] (Fin 5 → ZMod 2)) (p : Nat) :
    ofBit ψ p ∈ F :=
  (ψ.symm (bit5ToVec p)).2

private lemma ofBit_zero {H : Type*} [AddCommGroup H] [Module (ZMod 2) H]
    {F : Submodule (ZMod 2) H} (ψ : F ≃ₗ[ZMod 2] (Fin 5 → ZMod 2)) :
    ofBit ψ 0 = 0 := by
  have hb0 : bit5ToVec 0 = (0 : Fin 5 → ZMod 2) := by decide
  simp [ofBit, hb0]

private lemma ofBit_inj {H : Type*} [AddCommGroup H] [Module (ZMod 2) H]
    {F : Submodule (ZMod 2) H} (ψ : F ≃ₗ[ZMod 2] (Fin 5 → ZMod 2))
    {p₁ p₂ : Nat} (h1 : p₁ < 32) (h2 : p₂ < 32) (heq : ofBit ψ p₁ = ofBit ψ p₂) :
    p₁ = p₂ := by
  have hF_eq : ψ.symm (bit5ToVec p₁) = ψ.symm (bit5ToVec p₂) := F.injective_subtype heq
  have hb_eq : bit5ToVec p₁ = bit5ToVec p₂ := ψ.symm.injective hF_eq
  have hr1 := vecToBit5_roundtrip.2.1 ⟨p₁, h1⟩
  have hr2 := vecToBit5_roundtrip.2.1 ⟨p₂, h2⟩
  dsimp only at hr1 hr2
  rw [hb_eq, hr2] at hr1
  exact hr1.symm

private lemma ofBit_ne_zero {H : Type*} [AddCommGroup H] [Module (ZMod 2) H]
    {F : Submodule (ZMod 2) H} (ψ : F ≃ₗ[ZMod 2] (Fin 5 → ZMod 2))
    {p : Nat} (hp : p ∈ Finset.Icc 1 31) :
    ofBit ψ p ≠ 0 := by
  obtain ⟨hp1, hp31⟩ := Finset.mem_Icc.mp hp
  intro h0
  rw [← ofBit_zero ψ] at h0
  have heq := ofBit_inj ψ (by omega) (by decide) h0
  omega

private lemma ofBit_one {H : Type*} [AddCommGroup H] [Module (ZMod 2) H]
    {F : Submodule (ZMod 2) H} (ψ : F ≃ₗ[ZMod 2] (Fin 5 → ZMod 2))
    {r : F} (hψr : ψ r = Pi.single 0 1) :
    ofBit ψ 1 = (r : H) := by
  have hb1 : bit5ToVec 1 = Pi.single 0 (1 : ZMod 2) := by decide
  dsimp [ofBit]
  rw [hb1, ← hψr, ψ.symm_apply_apply]

private lemma ofBit_xor {H : Type*} [AddCommGroup H] [Module (ZMod 2) H]
    {F : Submodule (ZMod 2) H} (ψ : F ≃ₗ[ZMod 2] (Fin 5 → ZMod 2))
    {p₁ p₂ : Nat} (h1 : p₁ < 32) (h2 : p₂ < 32) :
    ofBit ψ (p₁ ^^^ p₂) = ofBit ψ p₁ + ofBit ψ p₂ := by
  have h12 : (p₁ ^^^ p₂) < 32 := xor_lt32 h1 h2
  have hvb : vecToBit5 (bit5ToVec p₁ + bit5ToVec p₂) = p₁ ^^^ p₂ := by
    rw [vecToBit5_roundtrip.2.2.1]
    have hr1 := vecToBit5_roundtrip.2.1 ⟨p₁, h1⟩
    have hr2 := vecToBit5_roundtrip.2.1 ⟨p₂, h2⟩
    dsimp only at hr1 hr2
    rw [hr1, hr2]
  have hb_add : bit5ToVec (p₁ ^^^ p₂) = bit5ToVec p₁ + bit5ToVec p₂ := by
    apply vecToBit5_inj
    rw [hvb]
    exact vecToBit5_roundtrip.2.1 ⟨p₁ ^^^ p₂, h12⟩
  dsimp [ofBit]
  rw [hb_add, map_add, Submodule.coe_add]

private lemma exists_ofBit_of_mem_F {H : Type*} [AddCommGroup H] [Module (ZMod 2) H]
    {F : Submodule (ZMod 2) H} (ψ : F ≃ₗ[ZMod 2] (Fin 5 → ZMod 2))
    {x : H} (hxF : x ∈ F) (hx0 : x ≠ 0) :
    ∃ p ∈ Finset.Icc 1 31, ofBit ψ p = x := by
  let p := vecToBit5 (ψ ⟨x, hxF⟩)
  have hlt : p < 32 := vecToBit5_lt32 _
  have hof : ofBit ψ p = x := by
    dsimp [ofBit, p]
    rw [vecToBit5_roundtrip.1 (ψ ⟨x, hxF⟩), ψ.symm_apply_apply]
  have hne0 : p ≠ 0 := by
    intro hp0
    rw [hp0, ofBit_zero] at hof
    exact hx0 hof.symm
  exact ⟨p, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hof⟩

/-- Nonzero bit-indices `{1..31}` whose `ofBit ψ` image lies in a subspace `S ≤ H`. -/
private noncomputable def bitSet {H : Type*} [AddCommGroup H] [Module (ZMod 2) H]
    [DecidableEq H] {F : Submodule (ZMod 2) H}
    (ψ : F ≃ₗ[ZMod 2] (Fin 5 → ZMod 2)) (S : Submodule (ZMod 2) H) : Finset Nat :=
  (Finset.Icc 1 31).filter (fun p => ofBit ψ p ∈ S)

private lemma card_bitSet {H : Type*} [AddCommGroup H] [Module (ZMod 2) H]
    [Fintype H] [DecidableEq H] {F : Submodule (ZMod 2) H}
    (ψ : F ≃ₗ[ZMod 2] (Fin 5 → ZMod 2)) (S : Submodule (ZMod 2) H) :
    (bitSet ψ S).card = 2 ^ Module.finrank (ZMod 2) (S ⊓ F : Submodule (ZMod 2) H) - 1 := by
  rw [← card_submodule_nonzero (S ⊓ F : Submodule (ZMod 2) H)]
  apply Finset.card_bij (fun p _ => ofBit ψ p)
  · intro p hp
    obtain ⟨hp_icc, hpS⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_erase.mpr ⟨ofBit_ne_zero ψ hp_icc, Finset.mem_univ _⟩,
       ⟨hpS, ofBit_mem_F ψ p⟩⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp₁).1).2
    have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp₂).1).2
    exact ofBit_inj ψ (by omega) (by omega) heq
  · intro x hx
    obtain ⟨hx_nz, hxSF⟩ := Finset.mem_filter.mp hx
    obtain ⟨p, hp_icc, rfl⟩ := exists_ofBit_of_mem_F ψ hxSF.2 (Finset.mem_erase.mp hx_nz).1
    exact ⟨p, Finset.mem_filter.mpr ⟨hp_icc, hxSF.1⟩, rfl⟩

private lemma bitSet_xor_closed {H : Type*} [AddCommGroup H] [Module (ZMod 2) H]
    [DecidableEq H] {F : Submodule (ZMod 2) H}
    (ψ : F ≃ₗ[ZMod 2] (Fin 5 → ZMod 2)) {S : Submodule (ZMod 2) H}
    {x y : Nat} (hx : x ∈ bitSet ψ S) (hy : y ∈ bitSet ψ S) (hne : x ≠ y) :
    (x ^^^ y) ∈ bitSet ψ S := by
  obtain ⟨hx_icc, hxS⟩ := Finset.mem_filter.mp hx
  obtain ⟨hy_icc, hyS⟩ := Finset.mem_filter.mp hy
  obtain ⟨hx1, hx31⟩ := Finset.mem_Icc.mp hx_icc
  obtain ⟨hy1, hy31⟩ := Finset.mem_Icc.mp hy_icc
  have hlt : (x ^^^ y) < 32 := xor_lt32 (by omega) (by omega)
  have hne0 : (x ^^^ y) ≠ 0 := fun h0 => hne ((nat_xor_eq_zero_iff x y).mp h0)
  refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
  rw [ofBit_xor ψ (by omega) (by omega)]
  exact S.add_mem hxS hyS

/-- Bit-coordinate image `AF ⊆ {1..31}` of `focalPoints 𝒦` when `focalPoints 𝒦 ⊆ F`. -/
private noncomputable def focalBitSet {H : Type*} [AddCommGroup H] [Module (ZMod 2) H]
    [Fintype H] [DecidableEq H] (𝒦 : HyperplaneSection H)
    (F : Submodule (ZMod 2) H) (ψ : F ≃ₗ[ZMod 2] (Fin 5 → ZMod 2)) : Finset Nat :=
  (Finset.Icc 1 31).filter (fun p => ofBit ψ p ∈ focalPoints 𝒦)

private lemma card_focalBitSet {H : Type*} [AddCommGroup H] [Module (ZMod 2) H]
    [Fintype H] [DecidableEq H] (𝒦 : HyperplaneSection H)
    (F : Submodule (ZMod 2) H) (hF_span : ∀ q ∈ focalPoints 𝒦, q ∈ F)
    (ψ : F ≃ₗ[ZMod 2] (Fin 5 → ZMod 2)) :
    (focalBitSet 𝒦 F ψ).card = (focalPoints 𝒦).card := by
  apply Finset.card_bij (fun p _ => ofBit ψ p)
  · intro p hp; exact (Finset.mem_filter.mp hp).2
  · intro p₁ hp₁ p₂ hp₂ heq
    have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp₁).1).2
    have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp₂).1).2
    exact ofBit_inj ψ (by omega) (by omega) heq
  · intro q hq
    have hq0 : q ≠ 0 := (Finset.mem_erase.mp (Finset.mem_filter.mp hq).1).1
    obtain ⟨p, hp_icc, rfl⟩ := exists_ofBit_of_mem_F ψ (hF_span q hq) hq0
    exact ⟨p, Finset.mem_filter.mpr ⟨hp_icc, hq⟩, rfl⟩

private lemma focalBitSet_orth_iff {H : Type*} [AddCommGroup H] [Module (ZMod 2) H]
    [Fintype H] [DecidableEq H] (𝒦 : HyperplaneSection H)
    {F : Submodule (ZMod 2) H} (hF_span : ∀ q ∈ focalPoints 𝒦, q ∈ F)
    (ωF : AltForm F)
    (horth : ∀ q (hq : q ∈ focalPoints 𝒦),
      ωF.orth ⟨q, hF_span q hq⟩ =
        (betaFlatOfFocus 𝒦 hq).comap F.subtype)
    (ψ : F ≃ₗ[ZMod 2] (Fin 5 → ZMod 2))
    (hψω : ∀ u v : F, (ωF.toFun u v).val = sympBit5 (vecToBit5 (ψ u)) (vecToBit5 (ψ v)))
    {q x : Nat} (hq_foc : ofBit ψ q ∈ focalPoints 𝒦)
    (hq_lt : q < 32) (hx_lt : x < 32) :
    ofBit ψ x ∈ betaFlatOfFocus 𝒦 hq_foc ↔ sympBit5 q x = 0 := by
  have hmem : ofBit ψ x ∈ betaFlatOfFocus 𝒦 hq_foc ↔
      (ψ.symm (bit5ToVec x)) ∈ (betaFlatOfFocus 𝒦 hq_foc).comap F.subtype := Iff.rfl
  rw [hmem, ← horth (ofBit ψ q) hq_foc, AltForm.orth, LinearMap.mem_ker]
  have hq_sub : (⟨ofBit ψ q, hF_span (ofBit ψ q) hq_foc⟩ : F) =
      ψ.symm (bit5ToVec q) := Subtype.ext rfl
  rw [hq_sub]
  have hval := hψω (ψ.symm (bit5ToVec q)) (ψ.symm (bit5ToVec x))
  rw [ψ.apply_symm_apply, ψ.apply_symm_apply] at hval
  have hrq := vecToBit5_roundtrip.2.1 ⟨q, hq_lt⟩
  have hrx := vecToBit5_roundtrip.2.1 ⟨x, hx_lt⟩
  dsimp only at hrq hrx
  rw [hrq, hrx] at hval
  rw [← hval]
  constructor
  · intro h0; rw [h0]; rfl
  · intro hv0
    rcases zmod2_smul_cases (ωF.toFun (ψ.symm (bit5ToVec q)) (ψ.symm (bit5ToVec x))) with h0 | h1
    · exact h0
    · rw [h1] at hv0; cases hv0

/-- Transporting `ψ` by a validated bit-32 automorphism `g` shifts `bitSet` and `focalBitSet` by
`p ↦ g.getD p 0`. -/
private lemma transport_bit32Aut {H : Type*} [AddCommGroup H] [Module (ZMod 2) H]
    [Fintype H] [DecidableEq H] (𝒦 : HyperplaneSection H)
    {F : Submodule (ZMod 2) H} (ωF : AltForm F) {r : F}
    (ψ : F ≃ₗ[ZMod 2] (Fin 5 → ZMod 2))
    (hψr : ψ r = Pi.single 0 1)
    (hψω : ∀ u v : F, (ωF.toFun u v).val = sympBit5 (vecToBit5 (ψ u)) (vecToBit5 (ψ v)))
    {g : List Nat} (hg : validBit32Aut g = true) :
    let ψ' : F ≃ₗ[ZMod 2] (Fin 5 → ZMod 2) := ψ.trans (equivOfBit32 hg)
    ψ' r = Pi.single 0 1 ∧
    (∀ u v : F, (ωF.toFun u v).val = sympBit5 (vecToBit5 (ψ' u)) (vecToBit5 (ψ' v))) ∧
    (∀ p ∈ Finset.Icc 1 31, g.getD p 0 ∈ Finset.Icc 1 31 ∧ ofBit ψ' (g.getD p 0) = ofBit ψ p) ∧
    (∀ S : Submodule (ZMod 2) H, bitSet ψ' S = (bitSet ψ S).image (fun p => g.getD p 0)) ∧
    focalBitSet 𝒦 F ψ' = (focalBitSet 𝒦 F ψ).image (fun p => g.getD p 0) := by
  intro ψ'
  obtain ⟨hvb, he0, hsymp⟩ := equivOfBit32_spec hg
  have hψ'r : ψ' r = Pi.single 0 1 := by
    dsimp [ψ']; rw [hψr, he0]
  have hψ'ω : ∀ u v : F, (ωF.toFun u v).val = sympBit5 (vecToBit5 (ψ' u)) (vecToBit5 (ψ' v)) := by
    intro u v
    dsimp [ψ']
    rw [hsymp (ψ u) (ψ v), hψω u v]
  have hg_icc : ∀ p ∈ Finset.Icc 1 31, g.getD p 0 ∈ Finset.Icc 1 31 := by
    intro p hp
    obtain ⟨hp1, hp31⟩ := Finset.mem_Icc.mp hp
    unfold validBit32Aut at hg
    simp only [Bool.and_eq_true, beq_iff_eq] at hg
    have hrow := List.all_eq_true.mp hg.1.2 (p - 1) (List.mem_range.mpr (by omega))
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hrow
    have hsub : p - 1 + 1 = p := by omega
    rw [hsub] at hrow
    exact Finset.mem_Icc.mpr hrow
  have hof_eq : ∀ p ∈ Finset.Icc 1 31, ofBit ψ' (g.getD p 0) = ofBit ψ p := by
    intro p hp
    have hp32 : p < 32 := by have := (Finset.mem_Icc.mp hp).2; omega
    have hv_eq : equivOfBit32 hg (bit5ToVec p) = bit5ToVec (g.getD p 0) := by
      apply vecToBit5_inj
      rw [hvb (bit5ToVec p)]
      have hrp := vecToBit5_roundtrip.2.1 ⟨p, hp32⟩
      dsimp only at hrp
      rw [hrp]
      have hgp32 : g.getD p 0 < 32 := by
        have := (Finset.mem_Icc.mp (hg_icc p hp)).2; omega
      exact (vecToBit5_roundtrip.2.1 ⟨g.getD p 0, hgp32⟩).symm
    dsimp [ofBit, ψ']
    rw [← hv_eq, LinearEquiv.symm_apply_apply]
  have hinj_on : ∀ p₁ ∈ Finset.Icc 1 31, ∀ p₂ ∈ Finset.Icc 1 31,
      g.getD p₁ 0 = g.getD p₂ 0 → p₁ = p₂ := by
    intro p₁ hp₁ p₂ hp₂ heq
    have h1 := hof_eq p₁ hp₁
    have h2 := hof_eq p₂ hp₂
    rw [heq, h2] at h1
    exact ofBit_inj ψ (by have := (Finset.mem_Icc.mp hp₁).2; omega)
      (by have := (Finset.mem_Icc.mp hp₂).2; omega) h1.symm
  have hsurj_on : ∀ q ∈ Finset.Icc 1 31, ∃ p ∈ Finset.Icc 1 31, g.getD p 0 = q := by
    intro q hq
    have himg_sub : (Finset.Icc 1 31).image (fun p => g.getD p 0) ⊆ Finset.Icc 1 31 := by
      intro y hy
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
      exact hg_icc p hp
    have himg_card : ((Finset.Icc 1 31).image (fun p => g.getD p 0)).card = (Finset.Icc 1 31).card :=
      Finset.card_image_iff.mpr (fun p₁ hp₁ p₂ hp₂ h => hinj_on p₁ hp₁ p₂ hp₂ h)
    have himg_eq : (Finset.Icc 1 31).image (fun p => g.getD p 0) = Finset.Icc 1 31 :=
      Finset.eq_of_subset_of_card_le himg_sub himg_card.ge
    rw [← himg_eq] at hq
    exact Finset.mem_image.mp hq
  refine ⟨hψ'r, hψ'ω, fun p hp => ⟨hg_icc p hp, hof_eq p hp⟩, ?_, ?_⟩
  · intro S
    ext q
    simp only [bitSet, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hq_icc, hqS⟩
      obtain ⟨p, hp_icc, rfl⟩ := hsurj_on q hq_icc
      rw [hof_eq p hp_icc] at hqS
      exact ⟨p, ⟨hp_icc, hqS⟩, rfl⟩
    · rintro ⟨p, ⟨hp_icc, hpS⟩, rfl⟩
      rw [hof_eq p hp_icc]
      exact ⟨hg_icc p hp_icc, hpS⟩
  · ext q
    simp only [focalBitSet, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hq_icc, hqFoc⟩
      obtain ⟨p, hp_icc, rfl⟩ := hsurj_on q hq_icc
      rw [hof_eq p hp_icc] at hqFoc
      exact ⟨p, ⟨hp_icc, hqFoc⟩, rfl⟩
    · rintro ⟨p, ⟨hp_icc, hpFoc⟩, rfl⟩
      rw [hof_eq p hp_icc]
      exact ⟨hg_icc p hp_icc, hpFoc⟩

/-- Every XOR-closed `3`-subset of `{1..31}` is `{t.1, t.2.1, t.2.2}` for a unique `t ∈ allLinesPG42`. -/
private lemma line_of_xor_closed_three (S : Finset Nat)
    (hsub : S ⊆ Finset.Icc 1 31) (hcard : S.card = 3)
    (hxor : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (x ^^^ y) ∈ S) :
    ∃ t ∈ allLinesPG42, ({t.1, t.2.1, t.2.2} : Finset Nat) = S := by
  have hne0 : S.Nonempty := Finset.card_pos.mp (by omega)
  let a := S.min' hne0
  have haS : a ∈ S := Finset.min'_mem S hne0
  let S₁ := S.erase a
  have hS₁_card : S₁.card = 2 := by rw [Finset.card_erase_of_mem haS]; omega
  have hne1 : S₁.Nonempty := Finset.card_pos.mp (by omega)
  let b := S₁.min' hne1
  have hbS₁ : b ∈ S₁ := Finset.min'_mem S₁ hne1
  obtain ⟨hba_ne, hbS⟩ := Finset.mem_erase.mp hbS₁
  have hab_lt : a < b := lt_of_le_of_ne (Finset.min'_le S b hbS) hba_ne.symm
  let S₂ := S₁.erase b
  have hS₂_card : S₂.card = 1 := by rw [Finset.card_erase_of_mem hbS₁]; omega
  obtain ⟨c, hS₂_eq⟩ := Finset.card_eq_one.mp hS₂_card
  have hcS₂ : c ∈ S₂ := by rw [hS₂_eq]; exact Finset.mem_singleton_self c
  obtain ⟨hcb_ne, hcS₁⟩ := Finset.mem_erase.mp hcS₂
  obtain ⟨hca_ne, hcS⟩ := Finset.mem_erase.mp hcS₁
  have hbc_lt : b < c := lt_of_le_of_ne (Finset.min'_le S₁ c hcS₁) hcb_ne.symm
  have hS_eq : ({a, b, c} : Finset Nat) = S := by
    ext z
    constructor
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (rfl | rfl | rfl) <;> assumption
    · intro hz
      by_cases hza : z = a
      · simp [hza]
      · by_cases hzb : z = b
        · simp [hzb]
        · have hz2 : z ∈ S₂ := Finset.mem_erase.mpr ⟨hzb, Finset.mem_erase.mpr ⟨hza, hz⟩⟩
          rw [hS₂_eq, Finset.mem_singleton] at hz2
          simp [hz2]
  obtain ⟨ha1, ha31⟩ := Finset.mem_Icc.mp (hsub haS)
  obtain ⟨hb1, hb31⟩ := Finset.mem_Icc.mp (hsub hbS)
  have hab_in : (a ^^^ b) ∈ S := hxor a haS b hbS (ne_of_lt hab_lt)
  rw [← hS_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hab_in
  have hab_ne_a : (a ^^^ b) ≠ a := by
    intro h
    have hc0 := nat_xor_cancel_left a b
    rw [h, nat_xor_self] at hc0
    omega
  have hab_ne_b : (a ^^^ b) ≠ b := by
    intro h
    have hc0 := nat_xor_cancel_right a b
    rw [h, nat_xor_self] at hc0
    omega
  have hc_eq : c = (a ^^^ b) := by
    rcases hab_in with h | h | h
    · exact absurd h hab_ne_a
    · exact absurd h hab_ne_b
    · exact h.symm
  refine ⟨(a, b, c), ?_, hS_eq⟩
  unfold allLinesPG42
  rw [List.mem_flatMap]
  refine ⟨a - 1, List.mem_range.mpr (by omega), ?_⟩
  rw [List.mem_filterMap]
  refine ⟨b - 1, List.mem_range.mpr (by omega), ?_⟩
  have ha_sub : a - 1 + 1 = a := by omega
  have hb_sub : b - 1 + 1 = b := by omega
  simp [ha_sub, hb_sub, ← hc_eq, hab_lt, hbc_lt]

/-- Every XOR-closed `7`-subset of `{1..31}` is `pl.toFinset` for some `pl ∈ allPlanesPG42`. -/
private lemma plane_of_xor_closed_seven (S : Finset Nat)
    (hsub : S ⊆ Finset.Icc 1 31) (hcard : S.card = 7)
    (hxor : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (x ^^^ y) ∈ S) :
    ∃ pl ∈ allPlanesPG42, pl.toFinset = S := by
  have hne0 : S.Nonempty := Finset.card_pos.mp (by omega)
  let p0 := S.min' hne0
  have hp0_S : p0 ∈ S := Finset.min'_mem S hne0
  let S₁ := S.erase p0
  have hS₁_card : S₁.card = 6 := by rw [Finset.card_erase_of_mem hp0_S]; omega
  have hne1 : S₁.Nonempty := Finset.card_pos.mp (by omega)
  let p1 := S₁.min' hne1
  have hp1_S₁ : p1 ∈ S₁ := Finset.min'_mem S₁ hne1
  obtain ⟨hp10_ne, hp1_S⟩ := Finset.mem_erase.mp hp1_S₁
  have hp01_lt : p0 < p1 := lt_of_le_of_ne (Finset.min'_le S p1 hp1_S) hp10_ne.symm
  obtain ⟨hp0_1, hp0_31⟩ := Finset.mem_Icc.mp (hsub hp0_S)
  obtain ⟨hp1_1, hp1_31⟩ := Finset.mem_Icc.mp (hsub hp1_S)
  have hp01_S : (p0 ^^^ p1) ∈ S := hxor p0 hp0_S p1 hp1_S (ne_of_lt hp01_lt)
  have hp01_ne0 : (p0 ^^^ p1) ≠ p0 := fun h => by
    have hc := nat_xor_cancel_left p0 p1; rw [h, nat_xor_self] at hc; omega
  have hp01_ne1 : (p0 ^^^ p1) ≠ p1 := fun h => by
    have hc := nat_xor_cancel_right p0 p1; rw [h, nat_xor_self] at hc; omega
  have hp01_S₁ : (p0 ^^^ p1) ∈ S₁ := Finset.mem_erase.mpr ⟨hp01_ne0, hp01_S⟩
  have hp1_lt_01 : p1 < (p0 ^^^ p1) :=
    lt_of_le_of_ne (Finset.min'_le S₁ (p0 ^^^ p1) hp01_S₁) hp01_ne1.symm
  let S₂ := (S₁.erase p1).erase (p0 ^^^ p1)
  have hS₂_card : S₂.card = 4 := by
    have hm1 : (p0 ^^^ p1) ∈ S₁.erase p1 := Finset.mem_erase.mpr ⟨hp01_ne1, hp01_S₁⟩
    rw [Finset.card_erase_of_mem hm1, Finset.card_erase_of_mem hp1_S₁]
    omega
  have hne2 : S₂.Nonempty := Finset.card_pos.mp (by omega)
  let p2 := S₂.min' hne2
  have hp2_S₂ : p2 ∈ S₂ := Finset.min'_mem S₂ hne2
  obtain ⟨hp2_ne01, hp2_S₁e⟩ := Finset.mem_erase.mp hp2_S₂
  obtain ⟨hp21_ne, hp2_S₁⟩ := Finset.mem_erase.mp hp2_S₁e
  obtain ⟨hp20_ne, hp2_S⟩ := Finset.mem_erase.mp hp2_S₁
  have hp12_lt : p1 < p2 := lt_of_le_of_ne (Finset.min'_le S₁ p2 hp2_S₁) hp21_ne.symm
  obtain ⟨hp2_1, hp2_31⟩ := Finset.mem_Icc.mp (hsub hp2_S)
  have hp02_S : (p0 ^^^ p2) ∈ S := hxor p0 hp0_S p2 hp2_S (by omega)
  have hp12_S : (p1 ^^^ p2) ∈ S := hxor p1 hp1_S p2 hp2_S (by omega)
  have hp012_S : ((p0 ^^^ p1) ^^^ p2) ∈ S := hxor (p0 ^^^ p1) hp01_S p2 hp2_S hp2_ne01.symm
  have h_in_S₂ : ∀ z ∈ S, z ≠ p0 → z ≠ p1 → z ≠ (p0 ^^^ p1) → z ≠ p2 → p2 < z := by
    intro z hz h0 h1 h01 h2
    have hz₂ : z ∈ S₂ :=
      Finset.mem_erase.mpr ⟨h01, Finset.mem_erase.mpr ⟨h1, Finset.mem_erase.mpr ⟨h0, hz⟩⟩⟩
    exact lt_of_le_of_ne (Finset.min'_le S₂ z hz₂) h2.symm
  have hp2_lt_02 : p2 < (p0 ^^^ p2) := by
    refine h_in_S₂ (p0 ^^^ p2) hp02_S ?_ ?_ ?_ ?_
    · intro h; have hc := nat_xor_cancel_left p0 p2; rw [h, nat_xor_self] at hc; omega
    · intro h
      have hc := congrArg (p0 ^^^ ·) h
      rw [nat_xor_cancel_left] at hc
      exact hp2_ne01 hc
    · intro h
      have hc := congrArg (p0 ^^^ ·) h
      rw [nat_xor_cancel_left, nat_xor_cancel_left] at hc
      omega
    · intro h; have hc := nat_xor_cancel_right p0 p2; rw [h, nat_xor_self] at hc; omega
  have hp2_lt_12 : p2 < (p1 ^^^ p2) := by
    refine h_in_S₂ (p1 ^^^ p2) hp12_S ?_ ?_ ?_ ?_
    · intro h
      have hc := congrArg (p1 ^^^ ·) h
      rw [nat_xor_cancel_left, nat_xor_comm] at hc
      exact hp2_ne01 hc
    · intro h; have hc := nat_xor_cancel_left p1 p2; rw [h, nat_xor_self] at hc; omega
    · intro h
      have hc := congrArg (p1 ^^^ ·) h
      rw [nat_xor_cancel_left, ← nat_xor_assoc, nat_xor_comm p1 p0, nat_xor_cancel_right] at hc
      omega
    · intro h; have hc := nat_xor_cancel_right p1 p2; rw [h, nat_xor_self] at hc; omega
  have hp2_lt_012 : p2 < (p0 ^^^ p1 ^^^ p2) := by
    refine h_in_S₂ ((p0 ^^^ p1) ^^^ p2) hp012_S ?_ ?_ ?_ ?_
    · intro h
      have hc := congrArg (p0 ^^^ ·) h
      rw [nat_xor_self, ← nat_xor_assoc, nat_xor_cancel_left] at hc
      have h12 := (nat_xor_eq_zero_iff p1 p2).mp hc
      omega
    · intro h
      have hc := congrArg (p1 ^^^ ·) h
      rw [nat_xor_self, ← nat_xor_assoc, nat_xor_comm p1 (p0 ^^^ p1),
        nat_xor_cancel_right] at hc
      have h02 := (nat_xor_eq_zero_iff p0 p2).mp hc
      omega
    · intro h
      have hc := nat_xor_cancel_left (p0 ^^^ p1) p2
      rw [h, nat_xor_self] at hc
      omega
    · intro h
      have hc := nat_xor_cancel_right (p0 ^^^ p1) p2
      rw [h, nat_xor_self] at hc
      have h01 := (nat_xor_eq_zero_iff p0 p1).mp hc.symm
      omega
  have hcanon : isCanonicalPlaneBasis p0 p1 p2 = true := by
    unfold isCanonicalPlaneBasis
    simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0_1, hp01_lt⟩, hp12_lt⟩, hp2_31⟩, hp2_ne01⟩, by omega⟩, by omega⟩,
      by omega⟩, by omega⟩, hp1_lt_01⟩, by omega⟩, by omega⟩, by omega⟩, hp2_lt_02⟩,
      hp2_lt_12⟩, hp2_lt_012⟩
  have hb0 := List.all_eq_true.mp canonicalPlaneBasis_in_allPlanesPG42_bool (p0 - 1)
    (List.mem_range.mpr (by omega))
  have hb1 := List.all_eq_true.mp hb0 (p1 - 1) (List.mem_range.mpr (by omega))
  have hsub0 : p0 - 1 + 1 = p0 := by omega
  have hsub1 : p1 - 1 + 1 = p1 := by omega
  rw [hsub0, hsub1] at hb1
  simp only [show ¬(p1 ≤ p0) by omega, ↓reduceIte] at hb1
  have hb2 := List.all_eq_true.mp hb1 (p2 - 1) (List.mem_range.mpr (by omega))
  have hsub2 : p2 - 1 + 1 = p2 := by omega
  rw [hsub2] at hb2
  simp only [show ¬(p2 ≤ p1) by omega, hcanon, ↓reduceIte] at hb2
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_map] at hb2
  obtain ⟨hpts_nd, ⟨⟨m, pl⟩, ⟨pl', hpl'_mem, hpair_eq⟩, ⟨_, hpts_pl⟩, hpl_pts⟩⟩ := hb2
  cases hpair_eq
  let pts := [p0, p1, p2, p0 ^^^ p1, p0 ^^^ p2, p1 ^^^ p2, p0 ^^^ p1 ^^^ p2]
  have hpl_eq_pts : pl.toFinset = pts.toFinset := by
    ext z
    simp only [List.mem_toFinset]
    exact ⟨fun hz => List.contains_iff_mem.mp (List.all_eq_true.mp hpl_pts z hz),
      fun hz => List.contains_iff_mem.mp (List.all_eq_true.mp hpts_pl z hz)⟩
  have hpts_sub : pts.toFinset ⊆ S := by
    intro z hz
    rw [List.mem_toFinset] at hz
    simp only [pts, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hpts_card : pts.toFinset.card = 7 := by
    rw [List.toFinset_card_of_nodup hpts_nd]; rfl
  refine ⟨pl, hpl'_mem, ?_⟩
  rw [hpl_eq_pts]
  exact Finset.eq_of_subset_of_card_le hpts_sub (by omega)

/-! ## Section 2: Elimination of `m ≤ 3` and Canonical Normalization onto `m ∈ {4, 5}` -/

/-- Any outer block `B ∈ outerBlocks 𝒦 F` (`finrank F = 5`) contains exactly `4` points outside `F`. -/
private lemma card_outerBlock_diff_F {H : Type*} [AddCommGroup H] [Module (ZMod 2) H]
    [Fintype H] [DecidableEq H] (𝒦 : HyperplaneSection H)
    {F B : Submodule (ZMod 2) H} (hF5 : Module.finrank (ZMod 2) F = 5)
    (hB : B ∈ outerBlocks 𝒦 F) :
    ((Finset.univ.filter (fun a : H => a ∉ F)).filter (· ∈ B)).card = 4 := by
  obtain ⟨hBk, hnot_le⟩ := Finset.mem_filter.mp hB
  have hB3 : Module.finrank (ZMod 2) B = 3 := 𝒦.block_finrank B hBk
  have hBF2 : Module.finrank (ZMod 2) (B ⊓ F : Submodule (ZMod 2) H) = 2 :=
    outerBlock_inf_finrank_eq_two 𝒦 hF5 hBk hnot_le
  have h7 := card_submodule_nonzero B
  rw [hB3] at h7
  have h3 := card_submodule_nonzero (B ⊓ F : Submodule (ZMod 2) H)
  rw [hBF2] at h3
  have hpart :
      ((Finset.univ.filter (fun a : H => a ∉ F)).filter (· ∈ B)) ∪
        ((Finset.univ.erase (0 : H)).filter (· ∈ (B ⊓ F : Submodule (ZMod 2) H))) =
      ((Finset.univ.erase (0 : H)).filter (· ∈ B)) := by
    ext a
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, and_true,
      Finset.mem_erase, Submodule.mem_inf]
    constructor
    · rintro (⟨haF, haB⟩ | ⟨ha0, haB, _⟩)
      · exact ⟨by rintro rfl; exact haF F.zero_mem, haB⟩
      · exact ⟨ha0, haB⟩
    · rintro ⟨ha0, haB⟩
      by_cases haF : a ∈ F
      · exact Or.inr ⟨ha0, haB, haF⟩
      · exact Or.inl ⟨haF, haB⟩
  have hdisj : Disjoint
      ((Finset.univ.filter (fun a : H => a ∉ F)).filter (· ∈ B))
      ((Finset.univ.erase (0 : H)).filter (· ∈ (B ⊓ F : Submodule (ZMod 2) H))) :=
    Finset.disjoint_left.mpr (fun a h1 h2 =>
      (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_filter.mp h2).2.2)
  have hu := Finset.card_union_of_disjoint hdisj
  rw [hpart, h7, h3] at hu
  omega

/-- Every `β`-flat `G ≠ F` (`finrank F = 5`, `finrank G = 5` in `6`-dim `H`) contains `16` points
outside `F`. -/
private lemma card_five_subspace_diff_F {H : Type*} [AddCommGroup H] [Module (ZMod 2) H]
    [Fintype H] [DecidableEq H] (hH6 : Module.finrank (ZMod 2) H = 6)
    {F G : Submodule (ZMod 2) H} (hF5 : Module.finrank (ZMod 2) F = 5)
    (hG5 : Module.finrank (ZMod 2) G = 5) (hne : G ≠ F) :
    ((Finset.univ.filter (fun a : H => a ∉ F)).filter (· ∈ G)).card = 16 := by
  have hnot_le : ¬ G ≤ F := fun hle => hne (Submodule.eq_of_le_of_finrank_eq hle (by rw [hG5, hF5]))
  have hsup : G ⊔ F = ⊤ := sup_eq_top_of_not_le_of_finrank_codim_one hH6 hF5 hnot_le
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq G F
  rw [hsup, finrank_top, hH6, hG5, hF5] at hgrass
  have hGF4 : Module.finrank (ZMod 2) (G ⊓ F : Submodule (ZMod 2) H) = 4 := by omega
  have h31 := card_submodule_nonzero G
  rw [hG5] at h31
  have h15 := card_submodule_nonzero (G ⊓ F : Submodule (ZMod 2) H)
  rw [hGF4] at h15
  have hpart :
      ((Finset.univ.filter (fun a : H => a ∉ F)).filter (· ∈ G)) ∪
        ((Finset.univ.erase (0 : H)).filter (· ∈ (G ⊓ F : Submodule (ZMod 2) H))) =
      ((Finset.univ.erase (0 : H)).filter (· ∈ G)) := by
    ext a
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, and_true,
      Finset.mem_erase, Submodule.mem_inf]
    constructor
    · rintro (⟨haF, haG⟩ | ⟨ha0, haG, _⟩)
      · exact ⟨by rintro rfl; exact haF F.zero_mem, haG⟩
      · exact ⟨ha0, haG⟩
    · rintro ⟨ha0, haG⟩
      by_cases haF : a ∈ F
      · exact Or.inr ⟨ha0, haG, haF⟩
      · exact Or.inl ⟨haF, haG⟩
  have hdisj : Disjoint
      ((Finset.univ.filter (fun a : H => a ∉ F)).filter (· ∈ G))
      ((Finset.univ.erase (0 : H)).filter (· ∈ (G ⊓ F : Submodule (ZMod 2) H))) :=
    Finset.disjoint_left.mpr (fun a h1 h2 =>
      (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_filter.mp h2).2.2)
  have hu := Finset.card_union_of_disjoint hdisj
  rw [hpart, h31, h15] at hu
  omega

/-- Two distinct outer blocks `B₁ ≠ B₂` sharing a nonzero point `x ∈ F` are disjoint outside `F`. -/
private lemma disjoint_outerBlocks_diff_F_of_common_F_point {H : Type*} [AddCommGroup H]
    [Module (ZMod 2) H] [Fintype H] [DecidableEq H] (𝒦 : HyperplaneSection H)
    {F B₁ B₂ : Submodule (ZMod 2) H} {x : H}
    (hxF : x ∈ F) (hx0 : x ≠ 0)
    (hB₁ : B₁ ∈ 𝒦.blocks) (hB₂ : B₂ ∈ 𝒦.blocks) (hne : B₁ ≠ B₂)
    (hx₁ : x ∈ B₁) (hx₂ : x ∈ B₂) :
    Disjoint
      ((Finset.univ.filter (fun a : H => a ∉ F)).filter (· ∈ B₁))
      ((Finset.univ.filter (fun a : H => a ∉ F)).filter (· ∈ B₂)) := by
  rw [Finset.disjoint_left]
  intro a ha₁ ha₂
  have ha_notF : a ∉ F := (Finset.mem_filter.mp (Finset.mem_filter.mp ha₁).1).2
  have ha0 : a ≠ 0 := by rintro rfl; exact ha_notF F.zero_mem
  have haB₁ : a ∈ B₁ := (Finset.mem_filter.mp ha₁).2
  have haB₂ : a ∈ B₂ := (Finset.mem_filter.mp ha₂).2
  have hinf_le1 : Module.finrank (ZMod 2) (B₁ ⊓ B₂ : Submodule (ZMod 2) H) ≤ 1 :=
    𝒦.line_at_most_one_block B₁ hB₁ B₂ hB₂ hne
  have hax := eq_of_finrank_le_one_of_ne_zero hinf_le1 ⟨haB₁, haB₂⟩ ⟨hx₁, hx₂⟩ ha0 hx0
  exact ha_notF (hax ▸ hxF)

/-- Every focal point `q ∈ focalPoints 𝒦` with `q ≠ (r : H)` has `betaFlatOfFocus 𝒦 hq ≠ F` and
lies in at least one inner block of `F`. -/
private lemma focal_ne_radical_mem_some_innerBlock {H : Type*} [AddCommGroup H]
    [Module (ZMod 2) H] [Fintype H] [DecidableEq H] (𝒦 : HyperplaneSection H)
    {F : Submodule (ZMod 2) H} (hF_span : ∀ q ∈ focalPoints 𝒦, q ∈ F)
    (hF5 : Module.finrank (ZMod 2) F = 5)
    (ωF : AltForm F) {r : F}
    (hrad : ωF.radical = Submodule.span (ZMod 2) ({r} : Set F))
    (horth : ∀ q (hq : q ∈ focalPoints 𝒦),
      ωF.orth ⟨q, hF_span q hq⟩ =
        (betaFlatOfFocus 𝒦 hq).comap F.subtype)
    {q : H} (hq : q ∈ focalPoints 𝒦) (hq_ne : q ≠ (r : H)) :
    betaFlatOfFocus 𝒦 hq ≠ F ∧ ∃ B ∈ innerBlocks 𝒦 F, q ∈ B := by
  have hGF_ne : betaFlatOfFocus 𝒦 hq ≠ F := by
    intro hGF
    have htop : ωF.orth ⟨q, hF_span q hq⟩ = ⊤ := by
      rw [horth q hq, hGF]
      ext y; simp
    have hmem_rad : (⟨q, hF_span q hq⟩ : F) ∈ ωF.radical := by
      rw [ωF.mem_radical_iff]
      intro w
      have hw : w ∈ ωF.orth ⟨q, hF_span q hq⟩ := by rw [htop]; trivial
      exact hw
    rw [hrad, mem_span_singleton_zmod2] at hmem_rad
    rcases hmem_rad with h0 | hr_eq
    · exact (betaFlatOfFocus_spec 𝒦 hq).2.1 (congrArg Subtype.val h0)
    · exact hq_ne (congrArg Subtype.val hr_eq)
  refine ⟨hGF_ne, ?_⟩
  by_contra hno_ib
  push Not at hno_ib
  have hq0 : q ≠ 0 := (betaFlatOfFocus_spec 𝒦 hq).2.1
  have hqF : q ∈ F := hF_span q hq
  let OBq := (outerBlocks 𝒦 F).filter (fun B => q ∈ B)
  have hOBq_eq : OBq = 𝒦.blocks.filter (fun B => q ∈ B) := by
    ext B
    simp only [OBq, outerBlocks, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hBk, _⟩, hqB⟩; exact ⟨hBk, hqB⟩
    · rintro ⟨hBk, hqB⟩
      refine ⟨⟨hBk, ?_⟩, hqB⟩
      intro hBF
      exact hno_ib B (Finset.mem_filter.mpr ⟨hBk, hBF⟩) hqB
  have hOBq_card : OBq.card = 5 := by
    rw [hOBq_eq]; exact 𝒦.five_blocks_through_point q hq0
  let HF := Finset.univ.filter (fun a : H => a ∉ F)
  let G := betaFlatOfFocus 𝒦 hq
  have hG5 : Module.finrank (ZMod 2) G = 5 := (betaFlatOfFocus_spec 𝒦 hq).1
  have hHFG : (HF.filter (· ∈ G)).card = 16 :=
    card_five_subspace_diff_F 𝒦.dim_eq_six hF5 hG5 hGF_ne
  have hsub_G : OBq.biUnion (fun B => HF.filter (· ∈ B)) ⊆ HF.filter (· ∈ G) := by
    intro a ha
    obtain ⟨B, hB_obq, haB_hf⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨haHF, haB⟩ := Finset.mem_filter.mp haB_hf
    obtain ⟨hB_ob, hqB⟩ := Finset.mem_filter.mp hB_obq
    have hBG : B ≤ G :=
      block_le_betaFlat_of_mem_focus 𝒦 (betaFlatOfFocus_spec 𝒦 hq) (Finset.mem_filter.mp hB_ob).1 hqB
    exact Finset.mem_filter.mpr ⟨haHF, hBG haB⟩
  have hpw_disj : (OBq : Set (Submodule (ZMod 2) H)).PairwiseDisjoint
      (fun B => HF.filter (· ∈ B)) := by
    intro B₁ hB₁ B₂ hB₂ hne
    rw [Finset.mem_coe] at hB₁ hB₂
    exact disjoint_outerBlocks_diff_F_of_common_F_point 𝒦 hqF hq0
      (Finset.mem_filter.mp (Finset.mem_filter.mp hB₁).1).1
      (Finset.mem_filter.mp (Finset.mem_filter.mp hB₂).1).1
      hne (Finset.mem_filter.mp hB₁).2 (Finset.mem_filter.mp hB₂).2
  have hbi_card : (OBq.biUnion (fun B => HF.filter (· ∈ B))).card = 20 := by
    rw [Finset.card_biUnion hpw_disj]
    have h4 : ∀ B ∈ OBq, (HF.filter (· ∈ B)).card = 4 := fun B hB =>
      card_outerBlock_diff_F 𝒦 hF5 (Finset.mem_filter.mp hB).1
    rw [Finset.sum_congr rfl h4, Finset.sum_const, hOBq_card, smul_eq_mul]
  have hle := Finset.card_le_card hsub_G
  rw [hbi_card, hHFG] at hle
  omega

private lemma bit32_reconstruct_fin32 :
    ∀ x : Fin 32,
      ((x.val &&& 1) = 0 → x.val = 2 * (x.val >>> 1)) ∧
      ((x.val &&& 1) = 1 → x.val = (2 * (x.val >>> 1)) ^^^ 1) := by decide

private lemma two_mul_and_xor_one_fin16 :
    ∀ u : Fin 16,
      2 * u.val < 32 ∧ ((2 * u.val) &&& 1) = 0 ∧ ((2 * u.val) >>> 1) = u.val ∧
      ((2 * u.val) ^^^ 1) < 32 ∧ (((2 * u.val) ^^^ 1) &&& 1) = 1 ∧
      (((2 * u.val) ^^^ 1) >>> 1) = u.val := by decide

private lemma liftPlaneOfLine32_mem_bool :
    (allLinesPG32.all (fun t =>
      (liftPlaneOfLine32 t).all (fun x => decide (x ≤ 31)) &&
      (List.range 33).all (fun p =>
        (liftPlaneOfLine32 t).contains p ==
        (p == 1 || (decide (2 ≤ p) && decide (p ≤ 31) &&
          ((p >>> 1) == t.1 || (p >>> 1) == t.2.1 || (p >>> 1) == t.2.2)))))) = true := by
  decide

private lemma liftPlaneOfLine32_mem_iff {t : Nat × Nat × Nat} (ht : t ∈ allLinesPG32) (p : Nat) :
    p ∈ (liftPlaneOfLine32 t).toFinset ↔
      p = 1 ∨ (2 ≤ p ∧ p ≤ 31 ∧ ((p >>> 1) = t.1 ∨ (p >>> 1) = t.2.1 ∨ (p >>> 1) = t.2.2)) := by
  have ht_row := List.all_eq_true.mp liftPlaneOfLine32_mem_bool t ht
  rw [Bool.and_eq_true] at ht_row
  by_cases hp32 : p ≤ 32
  · have hp_row := List.all_eq_true.mp ht_row.2 p (List.mem_range.mpr (by omega))
    rw [List.mem_toFinset, ← List.contains_iff_mem, beq_iff_eq.mp hp_row]
    simp [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, or_assoc, and_assoc]
  · have hnot_in : p ∉ (liftPlaneOfLine32 t).toFinset := by
      intro hm
      have hx := List.all_eq_true.mp ht_row.1 p (List.mem_toFinset.mp hm)
      rw [decide_eq_true_eq] at hx
      omega
    constructor
    · intro hm; exact absurd hm hnot_in
    · omega

private lemma mask_disj_of_lift_inter_one_bool :
    (allLinesPG32.all (fun t => decide (liftPlaneOfLine32 t).Nodup) &&
     allLinesPG32.all (fun t₁ =>
      allLinesPG32.all (fun t₂ =>
        if ((liftPlaneOfLine32 t₁).filter (fun x =>
            (liftPlaneOfLine32 t₂).contains x)).length == 1 then
          (tripleBitMask t₁ &&& tripleBitMask t₂) == 0
        else true))) = true := by decide

private lemma mask_disj_of_lift_inter_one {t₁ t₂ : Nat × Nat × Nat}
    (ht₁ : t₁ ∈ allLinesPG32) (ht₂ : t₂ ∈ allLinesPG32)
    (hcard1 : ((liftPlaneOfLine32 t₁).toFinset ∩ (liftPlaneOfLine32 t₂).toFinset).card = 1) :
    (tripleBitMask t₁ &&& tripleBitMask t₂) = 0 := by
  have hb := mask_disj_of_lift_inter_one_bool
  rw [Bool.and_eq_true] at hb
  have hnd₁ : (liftPlaneOfLine32 t₁).Nodup :=
    of_decide_eq_true (List.all_eq_true.mp hb.1 t₁ ht₁)
  have hrow := List.all_eq_true.mp (List.all_eq_true.mp hb.2 t₁ ht₁) t₂ ht₂
  have hlen_eq : ((liftPlaneOfLine32 t₁).filter (fun x =>
      (liftPlaneOfLine32 t₂).contains x)).length =
      ((liftPlaneOfLine32 t₁).toFinset ∩ (liftPlaneOfLine32 t₂).toFinset).card := by
    rw [← List.toFinset_card_of_nodup (List.Nodup.filter _ hnd₁)]
    congr 1; ext x; simp
  rw [hlen_eq, hcard1] at hrow
  simpa [beq_iff_eq] using hrow

private lemma allLinesPG32_meta_bool :
    ((allTILinesW2.all (allLinesPG32.contains ·)) &&
     ((canonicalW2Spread.take 4).all (allLinesPG32.contains ·)) &&
     allLinesPG32.all (fun (a, b, c) =>
      decide (1 ≤ a) && decide (a ≤ 15) &&
      decide (1 ≤ b) && decide (b ≤ 15) &&
      decide (1 ≤ c) && decide (c ≤ 15) &&
      decide [a, b, c].Nodup &&
      (sympBit4 a b == 0 || sympBit4 a b == 1)) &&
     allLinesPG32.all (fun t =>
      decide (liftPlaneOfLine32 t).Nodup &&
      (liftPlaneOfLine32 t).contains 1 &&
      (liftPlaneOfLine32 t).length == 7)) = true := by decide

private lemma mem_allLinesPG32_of_mem_allTILinesW2 {t : Nat × Nat × Nat}
    (ht : t ∈ allTILinesW2) : t ∈ allLinesPG32 := by
  have hb := allLinesPG32_meta_bool
  simp only [Bool.and_eq_true] at hb
  exact List.contains_iff_mem.mp (List.all_eq_true.mp hb.1.1.1 t ht)

private lemma mem_allLinesPG32_of_mem_take4 {t : Nat × Nat × Nat}
    (ht : t ∈ canonicalW2Spread.take 4) : t ∈ allLinesPG32 := by
  have hb := allLinesPG32_meta_bool
  simp only [Bool.and_eq_true] at hb
  exact List.contains_iff_mem.mp (List.all_eq_true.mp hb.1.1.2 t ht)

private lemma allLinesPG32_entry_bounds {t : Nat × Nat × Nat} (ht : t ∈ allLinesPG32) :
    1 ≤ t.1 ∧ t.1 ≤ 15 ∧ 1 ≤ t.2.1 ∧ t.2.1 ≤ 15 ∧ 1 ≤ t.2.2 ∧ t.2.2 ≤ 15 ∧
    [t.1, t.2.1, t.2.2].Nodup ∧ (sympBit4 t.1 t.2.1 = 0 ∨ sympBit4 t.1 t.2.1 = 1) := by
  have hb := allLinesPG32_meta_bool
  simp only [Bool.and_eq_true] at hb
  have hr := List.all_eq_true.mp hb.1.2 t ht
  rcases t with ⟨a, b, c⟩
  simpa [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc] using hr

private lemma liftPlaneOfLine32_erase_one_card {t : Nat × Nat × Nat} (ht : t ∈ allLinesPG32) :
    (((liftPlaneOfLine32 t).toFinset).erase 1).card = 6 := by
  have hb := allLinesPG32_meta_bool
  simp only [Bool.and_eq_true] at hb
  have hr := List.all_eq_true.mp hb.2 t ht
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hr
  rw [Finset.card_erase_of_mem (List.mem_toFinset.mpr (List.contains_iff_mem.mp hr.1.2)),
    List.toFinset_card_of_nodup hr.1.1, hr.2]

private lemma t2B5WitnessPerms_preserve_firstFour_bool :
    (t2B5WitnessPerms.all (fun g =>
      let mapped4 := canonicalT2InnerFirstFour.map (fun b => b.map (fun x => g.getD x 0))
      canonicalT2InnerFirstFour.all (fun b2 =>
        mapped4.any (fun img => b2.all (img.contains ·) && img.all (b2.contains ·))))) = true := by
  decide

private lemma pair_two_mul_shift_props {v : Nat} (hv1 : 1 ≤ v) (hv15 : v ≤ 15) :
    (2 * v) ≠ ((2 * v) ^^^ 1) ∧
    2 ≤ 2 * v ∧ 2 * v ≤ 31 ∧ (2 * v) >>> 1 = v ∧
    2 ≤ ((2 * v) ^^^ 1) ∧ ((2 * v) ^^^ 1) ≤ 31 ∧ ((2 * v) ^^^ 1) >>> 1 = v := by
  have hb : ((List.range 15).all (fun i =>
      let w := i + 1
      decide ((2 * w) ≠ ((2 * w) ^^^ 1)) &&
      decide (2 ≤ 2 * w) && decide (2 * w ≤ 31) && ((2 * w) >>> 1 == w) &&
      decide (2 ≤ ((2 * w) ^^^ 1)) && decide (((2 * w) ^^^ 1) ≤ 31) &&
      (((2 * w) ^^^ 1) >>> 1 == w))) = true := by decide
  have hr := List.all_eq_true.mp hb (v - 1) (List.mem_range.mpr (by omega))
  have hs : v - 1 + 1 = v := by omega
  rw [hs] at hr
  simpa [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc] using hr

private lemma sympBit4_comm_fin16 :
    ∀ x y : Fin 16, sympBit4 x.val y.val = sympBit4 y.val x.val := by decide

/-- Algebraic equivariance of `liftPlaneOfLine32` under `g := liftSp4To32 g4` (zero `360 × 35`
enumeration). -/
private lemma liftPlaneOfLine32_image_liftSp4 {g4 : List Nat}
    (hg_valid : validBit32Aut (liftSp4To32 g4) = true)
    (hg_quot : ((List.range 32).all (fun x =>
      ((liftSp4To32 g4).getD x 0) >>> 1 == g4.getD (x >>> 1) 0 &&
      (((liftSp4To32 g4).getD x 0) &&& 1) == (x &&& 1))) = true)
    {t : Nat × Nat × Nat} (ht : t ∈ allLinesPG32) :
    ((liftPlaneOfLine32 t).toFinset).image (fun p => (liftSp4To32 g4).getD p 0) =
      (liftPlaneOfLine32 (sortedTriple (g4.getD t.1 0) (g4.getD t.2.1 0) (g4.getD t.2.2 0))).toFinset := by
  let g := liftSp4To32 g4
  have hg1 : g.getD 1 0 = 1 := by
    unfold validBit32Aut at hg_valid
    simp only [Bool.and_eq_true, beq_iff_eq] at hg_valid
    exact hg_valid.1.1.2
  have hg_lt32 : ∀ x < 32, g.getD x 0 < 32 := by
    intro x hx
    unfold validBit32Aut at hg_valid
    simp only [Bool.and_eq_true] at hg_valid
    have hrow := List.all_eq_true.mp hg_valid.2 x (List.mem_range.mpr hx)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hrow
    exact hrow.1
  have h_even_odd : ∀ u : Nat, u ≤ 15 →
      g.getD (2 * u) 0 = 2 * g4.getD u 0 ∧
      g.getD ((2 * u) ^^^ 1) 0 = (2 * g4.getD u 0) ^^^ 1 := by
    intro u hu
    have htm := two_mul_and_xor_one_fin16 ⟨u, by omega⟩
    dsimp only at htm
    have hq0 := List.all_eq_true.mp hg_quot (2 * u) (List.mem_range.mpr htm.1)
    have hq1 := List.all_eq_true.mp hg_quot ((2 * u) ^^^ 1) (List.mem_range.mpr htm.2.2.2.1)
    simp only [Bool.and_eq_true, beq_iff_eq] at hq0 hq1
    rw [htm.2.2.1, htm.2.1] at hq0
    rw [htm.2.2.2.2.2, htm.2.2.2.2.1] at hq1
    have hr0 := (bit32_reconstruct_fin32 ⟨g.getD (2 * u) 0, hg_lt32 _ htm.1⟩).1 hq0.2
    have hr1 := (bit32_reconstruct_fin32 ⟨g.getD ((2 * u) ^^^ 1) 0, hg_lt32 _ htm.2.2.2.1⟩).2 hq1.2
    dsimp only at hr0 hr1
    rw [hq0.1] at hr0
    rw [hq1.1] at hr1
    exact ⟨hr0, hr1⟩
  have hb := allLinesPG32_entry_bounds ht
  obtain ⟨he1, ho1⟩ := h_even_odd t.1 hb.2.1
  obtain ⟨he2, ho2⟩ := h_even_odd t.2.1 hb.2.2.2.1
  obtain ⟨he3, ho3⟩ := h_even_odd t.2.2 hb.2.2.2.2.2.1
  let s := sortedTriple (g4.getD t.1 0) (g4.getD t.2.1 0) (g4.getD t.2.2 0)
  have hs_iff := sortedTriple_mem_iff_three (g4.getD t.1 0) (g4.getD t.2.1 0) (g4.getD t.2.2 0)
  obtain ⟨h_fwd1, h_fwd2, h_fwd3⟩ :
      (g4.getD t.1 0 = s.1 ∨ g4.getD t.1 0 = s.2.1 ∨ g4.getD t.1 0 = s.2.2) ∧
      (g4.getD t.2.1 0 = s.1 ∨ g4.getD t.2.1 0 = s.2.1 ∨ g4.getD t.2.1 0 = s.2.2) ∧
      (g4.getD t.2.2 0 = s.1 ∨ g4.getD t.2.2 0 = s.2.1 ∨ g4.getD t.2.2 0 = s.2.2) :=
    ⟨(hs_iff _).mpr (Or.inl rfl), (hs_iff _).mpr (Or.inr (Or.inl rfl)),
     (hs_iff _).mpr (Or.inr (Or.inr rfl))⟩
  obtain ⟨h_bwd1, h_bwd2, h_bwd3⟩ :
      (s.1 = g4.getD t.1 0 ∨ s.1 = g4.getD t.2.1 0 ∨ s.1 = g4.getD t.2.2 0) ∧
      (s.2.1 = g4.getD t.1 0 ∨ s.2.1 = g4.getD t.2.1 0 ∨ s.2.1 = g4.getD t.2.2 0) ∧
      (s.2.2 = g4.getD t.1 0 ∨ s.2.2 = g4.getD t.2.1 0 ∨ s.2.2 = g4.getD t.2.2 0) :=
    ⟨(hs_iff s.1).mp (Or.inl rfl), (hs_iff s.2.1).mp (Or.inr (Or.inl rfl)),
     (hs_iff s.2.2).mp (Or.inr (Or.inr rfl))⟩
  ext z
  simp only [liftPlaneOfLine32, Finset.mem_image, List.mem_toFinset, List.mem_cons,
    List.not_mem_nil, or_false]
  have h_even_in : ∀ w : Nat, (w = s.1 ∨ w = s.2.1 ∨ w = s.2.2) →
      2 * w = 1 ∨ 2 * w = 2 * s.1 ∨ 2 * w = (2 * s.1) ^^^ 1 ∨
      2 * w = 2 * s.2.1 ∨ 2 * w = (2 * s.2.1) ^^^ 1 ∨
      2 * w = 2 * s.2.2 ∨ 2 * w = (2 * s.2.2) ^^^ 1 := by
    rintro w (h | h | h)
    · exact Or.inr (Or.inl (congrArg (2 * ·) h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (congrArg (2 * ·) h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (congrArg (2 * ·) h))))))
  have h_odd_in : ∀ w : Nat, (w = s.1 ∨ w = s.2.1 ∨ w = s.2.2) →
      ((2 * w) ^^^ 1) = 1 ∨ ((2 * w) ^^^ 1) = 2 * s.1 ∨ ((2 * w) ^^^ 1) = (2 * s.1) ^^^ 1 ∨
      ((2 * w) ^^^ 1) = 2 * s.2.1 ∨ ((2 * w) ^^^ 1) = (2 * s.2.1) ^^^ 1 ∨
      ((2 * w) ^^^ 1) = 2 * s.2.2 ∨ ((2 * w) ^^^ 1) = (2 * s.2.2) ^^^ 1 := by
    rintro w (h | h | h)
    · exact Or.inr (Or.inr (Or.inl (congrArg (fun u => (2 * u) ^^^ 1) h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (congrArg (fun u => (2 * u) ^^^ 1) h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (congrArg (fun u => (2 * u) ^^^ 1) h))))))
  constructor
  · rintro ⟨p, rfl | rfl | rfl | rfl | rfl | rfl | rfl, rfl⟩
    · exact Or.inl hg1
    · rw [he1]; exact h_even_in _ h_fwd1
    · rw [ho1]; exact h_odd_in _ h_fwd1
    · rw [he2]; exact h_even_in _ h_fwd2
    · rw [ho2]; exact h_odd_in _ h_fwd2
    · rw [he3]; exact h_even_in _ h_fwd3
    · rw [ho3]; exact h_odd_in _ h_fwd3
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨1, Or.inl rfl, hg1⟩
    · rcases h_bwd1 with h | h | h <;> rw [h]
      · exact ⟨2 * t.1, by simp, he1⟩
      · exact ⟨2 * t.2.1, by simp, he2⟩
      · exact ⟨2 * t.2.2, by simp, he3⟩
    · rcases h_bwd1 with h | h | h <;> rw [h]
      · exact ⟨(2 * t.1) ^^^ 1, by simp, ho1⟩
      · exact ⟨(2 * t.2.1) ^^^ 1, by simp, ho2⟩
      · exact ⟨(2 * t.2.2) ^^^ 1, by simp, ho3⟩
    · rcases h_bwd2 with h | h | h <;> rw [h]
      · exact ⟨2 * t.1, by simp, he1⟩
      · exact ⟨2 * t.2.1, by simp, he2⟩
      · exact ⟨2 * t.2.2, by simp, he3⟩
    · rcases h_bwd2 with h | h | h <;> rw [h]
      · exact ⟨(2 * t.1) ^^^ 1, by simp, ho1⟩
      · exact ⟨(2 * t.2.1) ^^^ 1, by simp, ho2⟩
      · exact ⟨(2 * t.2.2) ^^^ 1, by simp, ho3⟩
    · rcases h_bwd3 with h | h | h <;> rw [h]
      · exact ⟨2 * t.1, by simp, he1⟩
      · exact ⟨2 * t.2.1, by simp, he2⟩
      · exact ⟨2 * t.2.2, by simp, he3⟩
    · rcases h_bwd3 with h | h | h <;> rw [h]
      · exact ⟨(2 * t.1) ^^^ 1, by simp, ho1⟩
      · exact ⟨(2 * t.2.1) ^^^ 1, by simp, ho2⟩
      · exact ⟨(2 * t.2.2) ^^^ 1, by simp, ho3⟩

/-- **Canonical Normalization Theorem (`m ∈ {4, 5}`)**:
whenever `focalPoints 𝒦` does not span `H` and `(nonFocalPoints 𝒦).card ≤ 44`, there exists a
rank-`4` alternating form `ωF` on `F = span(focalPoints 𝒦)` (`finrank F = 5`) with radical
`span {r}` (`r ≠ 0`) and a coordinate equivalence `ψ : F ≃ₗ[ZMod 2] (Fin 5 → ZMod 2)` (`ψ r = e_0`,
preserving `sympBit5`) such that the `5` inner planes `(innerBlocks 𝒦 F)` have `bitSet ψ` sets equal
to either `canonicalM4InnerPlanes` (with `1 ∉ focalBitSet 𝒦 F ψ`) or `canonicalM5InnerPlanes`
(with `1 ∈ focalBitSet 𝒦 F ψ`). -/
private theorem exists_canonical_m4_or_m5_coords {H : Type*} [AddCommGroup H]
    [Module (ZMod 2) H] [Fintype H] [DecidableEq H]
    (𝒦 : HyperplaneSection H)
    (hns : Submodule.span (ZMod 2) (focalPoints 𝒦 : Set H) ≠ ⊤)
    (hle44 : (nonFocalPoints 𝒦).card ≤ 44) :
    let F := Submodule.span (ZMod 2) (focalPoints 𝒦 : Set H)
    Module.finrank (ZMod 2) F = 5 ∧
    ∃ (ωF : AltForm F) (r : F) (ψ : F ≃ₗ[ZMod 2] (Fin 5 → ZMod 2)),
      r ≠ 0 ∧
      ωF.radical = Submodule.span (ZMod 2) ({r} : Set F) ∧
      (∀ q (hq : q ∈ focalPoints 𝒦),
        ωF.orth ⟨q, Submodule.subset_span hq⟩ =
          (betaFlatOfFocus 𝒦 hq).comap F.subtype) ∧
      ψ r = Pi.single 0 1 ∧
      (∀ u v : F, (ωF.toFun u v).val = sympBit5 (vecToBit5 (ψ u)) (vecToBit5 (ψ v))) ∧
      (((innerBlocks 𝒦 F).image (bitSet ψ) =
          (canonicalM4InnerPlanes.map List.toFinset).toFinset ∧
        1 ∉ focalBitSet 𝒦 F ψ) ∨
       ((innerBlocks 𝒦 F).image (bitSet ψ) =
          (canonicalM5InnerPlanes.map List.toFinset).toFinset ∧
        1 ∈ focalBitSet 𝒦 F ψ)) := by
  let F := Submodule.span (ZMod 2) (focalPoints 𝒦 : Set H)
  have h63 := card_nonFocalPoints_add_card_focalPoints 𝒦
  have hfoc19 : 19 ≤ (focalPoints 𝒦).card := by omega
  obtain ⟨hF5, ωF, r, hr0, hrad, horth⟩ := exists_rank_four_polarity_on_focal_span 𝒦 hns hle44
  refine ⟨hF5, ?_⟩
  obtain ⟨ψ₀, hψ₀r, hψ₀ω⟩ := equiv_fin5_sympBit5 ωF hF5 hr0 hrad
  let IB := innerBlocks 𝒦 F
  have hIB5 : IB.card = 5 := (card_inner_and_outer_blocks 𝒦 hF5).1
  -- Helper properties valid for ANY admissible `ψ`.
  have h_ib_plane : ∀ (ψ : F ≃ₗ[ZMod 2] (Fin 5 → ZMod 2)) {B : Submodule (ZMod 2) H},
      B ∈ IB → ∃ pl ∈ allPlanesPG42, pl.toFinset = bitSet ψ B := by
    intro ψ B hB
    obtain ⟨hBk, hBF⟩ := Finset.mem_filter.mp hB
    have hinf : (B ⊓ F : Submodule (ZMod 2) H) = B := inf_eq_left.mpr hBF
    have hcard7 : (bitSet ψ B).card = 7 := by
      rw [card_bitSet ψ B, hinf, 𝒦.block_finrank B hBk]; rfl
    exact plane_of_xor_closed_seven (bitSet ψ B) (Finset.filter_subset _ _) hcard7
      (fun _ hx _ hy hne => bitSet_xor_closed ψ hx hy hne)
  have h_ib_inter_one : ∀ (ψ : F ≃ₗ[ZMod 2] (Fin 5 → ZMod 2))
      {B₁ B₂ : Submodule (ZMod 2) H},
      B₁ ∈ IB → B₂ ∈ IB → B₁ ≠ B₂ → (bitSet ψ B₁ ∩ bitSet ψ B₂).card = 1 := by
    intro ψ B₁ B₂ hB₁ hB₂ hne
    have hEq : bitSet ψ B₁ ∩ bitSet ψ B₂ = bitSet ψ (B₁ ⊓ B₂) := by
      ext p
      simp [bitSet, Submodule.mem_inf, and_left_comm, and_assoc]
    rw [hEq, card_bitSet ψ (B₁ ⊓ B₂)]
    have hBF : (B₁ ⊓ B₂ : Submodule (ZMod 2) H) ≤ F :=
      inf_le_left.trans (Finset.mem_filter.mp hB₁).2
    rw [inf_eq_left.mpr hBF, innerBlocks_inf_finrank_eq_one 𝒦 hF5 hB₁ hB₂ hne]
    rfl
  have h_ib_bitSet_inj : ∀ (ψ : F ≃ₗ[ZMod 2] (Fin 5 → ZMod 2))
      {B₁ B₂ : Submodule (ZMod 2) H},
      B₁ ∈ IB → B₂ ∈ IB → bitSet ψ B₁ = bitSet ψ B₂ → B₁ = B₂ := by
    intro ψ B₁ B₂ hB₁ hB₂ heq
    by_contra hne
    have h1 := h_ib_inter_one ψ hB₁ hB₂ hne
    obtain ⟨pl, _, hpl⟩ := h_ib_plane ψ hB₁
    rw [heq, Finset.inter_self] at h1
    have h7 : (bitSet ψ B₂).card = 7 := by
      obtain ⟨hB₂k, hB₂F⟩ := Finset.mem_filter.mp hB₂
      rw [card_bitSet ψ B₂, inf_eq_left.mpr hB₂F, 𝒦.block_finrank B₂ hB₂k]; rfl
    omega
  have h_foc_orth_plane : ∀ (ψ : F ≃ₗ[ZMod 2] (Fin 5 → ZMod 2))
      (hψω : ∀ u v : F, (ωF.toFun u v).val = sympBit5 (vecToBit5 (ψ u)) (vecToBit5 (ψ v)))
      {B : Submodule (ZMod 2) H} (hB : B ∈ IB)
      {q : Nat} (hqA : q ∈ focalBitSet 𝒦 F ψ) (hqB : q ∈ bitSet ψ B),
      ∀ x ∈ bitSet ψ B, sympBit5 q x = 0 := by
    intro ψ hψω B hB q hqA hqB x hxB
    obtain ⟨hq_icc, hqFoc⟩ := Finset.mem_filter.mp hqA
    obtain ⟨hx_icc, hx_memB⟩ := Finset.mem_filter.mp hxB
    have hBG : B ≤ betaFlatOfFocus 𝒦 hqFoc :=
      block_le_betaFlat_of_mem_focus 𝒦 (betaFlatOfFocus_spec 𝒦 hqFoc)
        (Finset.mem_filter.mp hB).1 (Finset.mem_filter.mp hqB).2
    have hq32 : q < 32 := by have := (Finset.mem_Icc.mp hq_icc).2; omega
    have hx32 : x < 32 := by have := (Finset.mem_Icc.mp hx_icc).2; omega
    exact (focalBitSet_orth_iff 𝒦 (fun _ h => Submodule.subset_span h) ωF horth ψ hψω hqFoc hq32 hx32).mp (hBG hx_memB)
  -- Consequences of `allPlanesPG42_props_bool` for non-radical and radical inner blocks.
  have h_nr_foc_le_one : ∀ (ψ : F ≃ₗ[ZMod 2] (Fin 5 → ZMod 2))
      (hψω : ∀ u v : F, (ωF.toFun u v).val = sympBit5 (vecToBit5 (ψ u)) (vecToBit5 (ψ v)))
      {B : Submodule (ZMod 2) H} (hB : B ∈ IB) (h1_not : 1 ∉ bitSet ψ B),
      (focalBitSet 𝒦 F ψ ∩ bitSet ψ B).card ≤ 1 := by
    intro ψ hψω B hB h1_not
    obtain ⟨pl, hpl_mem, hpl_eq⟩ := h_ib_plane ψ hB
    have hprops := List.all_eq_true.mp allPlanesPG42_props_bool pl hpl_mem
    simp only [Bool.and_eq_true, beq_iff_eq] at hprops
    obtain ⟨⟨⟨_, hpl_nd_d⟩, _⟩, hbranch⟩ := hprops
    have hpl_nd : pl.Nodup := of_decide_eq_true hpl_nd_d
    have hc1 : pl.contains 1 = false := by
      rw [Bool.eq_false_iff]
      intro hc
      exact h1_not (hpl_eq ▸ List.mem_toFinset.mpr (List.contains_iff_mem.mp hc))
    rw [hc1] at hbranch
    simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hbranch
    let radPl := pl.filter (fun q => pl.all (fun x => sympBit5 q x == 0))
    have hrad_nd : radPl.Nodup := List.Nodup.filter _ hpl_nd
    rw [← List.toFinset_card_of_nodup hrad_nd] at hbranch
    refine (Finset.card_le_card ?_).trans hbranch
    intro q hq
    obtain ⟨hqA, hqB⟩ := Finset.mem_inter.mp hq
    rw [List.mem_toFinset, List.mem_filter]
    refine ⟨List.mem_toFinset.mp (hpl_eq.symm ▸ hqB), List.all_eq_true.mpr (fun x hx => ?_)⟩
    rw [beq_iff_eq]
    exact h_foc_orth_plane ψ hψω hB hqA hqB x (hpl_eq ▸ List.mem_toFinset.mpr hx)
  -- Split on `m := (IB.filter (fun B => 1 ∈ bitSet ψ₀ B)).card`.
  let IB_r := IB.filter (fun B => 1 ∈ bitSet ψ₀ B)
  let IB_nr := IB.filter (fun B => 1 ∉ bitSet ψ₀ B)
  have hIB_part : IB_r ∪ IB_nr = IB := by
    ext B; simp only [IB_r, IB_nr, Finset.mem_union, Finset.mem_filter]; tauto
  have hIB_disj : Disjoint IB_r IB_nr :=
    Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
  have hm_add : IB_r.card + IB_nr.card = 5 := by
    rw [← Finset.card_union_of_disjoint hIB_disj, hIB_part, hIB5]
  have hAF0_card : (focalBitSet 𝒦 F ψ₀).card = (focalPoints 𝒦).card :=
    card_focalBitSet 𝒦 F (fun _ hq => Submodule.subset_span hq) ψ₀
  have hAF0_cov : (focalBitSet 𝒦 F ψ₀).erase 1 ⊆ IB.biUnion (bitSet ψ₀) := by
    intro q hq
    obtain ⟨hq_ne1, hqA⟩ := Finset.mem_erase.mp hq
    obtain ⟨hq_icc, hqFoc⟩ := Finset.mem_filter.mp hqA
    have hq_ne_r : ofBit ψ₀ q ≠ (r : H) := by
      rw [← ofBit_one ψ₀ hψ₀r]
      intro heq
      exact hq_ne1 (ofBit_inj ψ₀ (by have := (Finset.mem_Icc.mp hq_icc).2; omega) (by decide) heq)
    obtain ⟨_, B, hB_ib, hqB⟩ :=
      focal_ne_radical_mem_some_innerBlock 𝒦 (fun _ h => Submodule.subset_span h) hF5 ωF hrad horth hqFoc hq_ne_r
    exact Finset.mem_biUnion.mpr ⟨B, hB_ib, Finset.mem_filter.mpr ⟨hq_icc, hqB⟩⟩
  -- When `IB_nr.Nonempty` (`m ≤ 4`), `1 ∉ focalBitSet 𝒦 F ψ₀`!
  have h1_not_foc_of_nr : IB_nr.Nonempty → 1 ∉ focalBitSet 𝒦 F ψ₀ := by
    intro ⟨B₀, hB₀⟩ h1A
    obtain ⟨hB₀_ib, h1_not_B₀⟩ := Finset.mem_filter.mp hB₀
    have hr_foc : (r : H) ∈ focalPoints 𝒦 := by
      rw [← ofBit_one ψ₀ hψ₀r]; exact (Finset.mem_filter.mp h1A).2
    have hGr_comap : (betaFlatOfFocus 𝒦 hr_foc).comap F.subtype = ⊤ := by
      rw [← horth (r : H) hr_foc, AltForm.orth, eq_top_iff]
      intro w _
      rw [LinearMap.mem_ker]
      have hr_rad : r ∈ ωF.radical := by
        rw [hrad]; exact Submodule.subset_span (Set.mem_singleton r)
      have hrw : (⟨(r : H), Submodule.subset_span hr_foc⟩ : F) = r := rfl
      rw [hrw]
      exact ωF.mem_radical_iff.mp hr_rad w
    have hF_le_Gr : F ≤ betaFlatOfFocus 𝒦 hr_foc := by
      intro x hxF
      have : (⟨x, hxF⟩ : F) ∈ (betaFlatOfFocus 𝒦 hr_foc).comap F.subtype := by
        rw [hGr_comap]; trivial
      exact this
    have hGr_eq_F : betaFlatOfFocus 𝒦 hr_foc = F :=
      (Submodule.eq_of_le_of_finrank_eq hF_le_Gr
        (by rw [hF5, (betaFlatOfFocus_spec 𝒦 hr_foc).1])).symm
    have hr_in_B₀ : (r : H) ∈ B₀ := by
      have hspec := (betaFlatOfFocus_spec 𝒦 hr_foc).2.2.2 B₀ (Finset.mem_filter.mp hB₀_ib).1
      rw [hGr_eq_F] at hspec
      exact hspec (Finset.mem_filter.mp hB₀_ib).2
    rw [← ofBit_one ψ₀ hψ₀r] at hr_in_B₀
    exact h1_not_B₀ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by decide, by decide⟩, hr_in_B₀⟩)
  -- Counting bound when `B₀ ∈ IB_nr`:
  -- `|AF₀| ≤ 1 + ∑_{B ∈ IB_nr.erase B₀} 1 + ∑_{B ∈ IB_r} |(AF₀.erase 1 \ bitSet B₀) ∩ bitSet B|`.
  have h_bound_with_B0 : ∀ {B₀ : Submodule (ZMod 2) H} (hB₀ : B₀ ∈ IB_nr),
      (focalBitSet 𝒦 F ψ₀).card ≤
        1 + (IB_nr.erase B₀).card +
        ∑ B ∈ IB_r, (((focalBitSet 𝒦 F ψ₀).erase 1 \ bitSet ψ₀ B₀) ∩ bitSet ψ₀ B).card := by
    intro B₀ hB₀
    have h1_not : 1 ∉ focalBitSet 𝒦 F ψ₀ := h1_not_foc_of_nr ⟨B₀, hB₀⟩
    have her1 : (focalBitSet 𝒦 F ψ₀).erase 1 = focalBitSet 𝒦 F ψ₀ :=
      Finset.erase_eq_of_notMem h1_not
    have hB₀_ib : B₀ ∈ IB := (Finset.mem_filter.mp hB₀).1
    have hB₀_le1 : (focalBitSet 𝒦 F ψ₀ ∩ bitSet ψ₀ B₀).card ≤ 1 :=
      h_nr_foc_le_one ψ₀ hψ₀ω hB₀_ib (Finset.mem_filter.mp hB₀).2
    have hsplit : focalBitSet 𝒦 F ψ₀ ⊆
        (focalBitSet 𝒦 F ψ₀ ∩ bitSet ψ₀ B₀) ∪
        (IB_nr.erase B₀).biUnion (fun B => focalBitSet 𝒦 F ψ₀ ∩ bitSet ψ₀ B) ∪
        IB_r.biUnion (fun B => ((focalBitSet 𝒦 F ψ₀).erase 1 \ bitSet ψ₀ B₀) ∩ bitSet ψ₀ B) := by
      intro q hq
      by_cases hqB₀ : q ∈ bitSet ψ₀ B₀
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
          (Or.inl (Finset.mem_inter.mpr ⟨hq, hqB₀⟩))))
      · have hq_er1 : q ∈ (focalBitSet 𝒦 F ψ₀).erase 1 := by rw [her1]; exact hq
        obtain ⟨B, hB_ib, hqB⟩ := Finset.mem_biUnion.mp (hAF0_cov hq_er1)
        by_cases h1B : 1 ∈ bitSet ψ₀ B
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr
            ⟨B, Finset.mem_filter.mpr ⟨hB_ib, h1B⟩,
             Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hq_er1, hqB₀⟩, hqB⟩⟩))
        · have hB_ne : B ≠ B₀ := fun h => hqB₀ (h ▸ hqB)
          exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr
            (Finset.mem_biUnion.mpr ⟨B, Finset.mem_erase.mpr ⟨hB_ne, Finset.mem_filter.mpr ⟨hB_ib, h1B⟩⟩,
             Finset.mem_inter.mpr ⟨hq, hqB⟩⟩))))
    calc (focalBitSet 𝒦 F ψ₀).card
        ≤ (focalBitSet 𝒦 F ψ₀ ∩ bitSet ψ₀ B₀).card +
          ((IB_nr.erase B₀).biUnion (fun B => focalBitSet 𝒦 F ψ₀ ∩ bitSet ψ₀ B)).card +
          (IB_r.biUnion (fun B => ((focalBitSet 𝒦 F ψ₀).erase 1 \ bitSet ψ₀ B₀) ∩ bitSet ψ₀ B)).card := by
          refine (Finset.card_le_card hsplit).trans ?_
          refine (Finset.card_union_le _ _).trans ?_
          exact Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ 1 + ∑ B ∈ IB_nr.erase B₀, (focalBitSet 𝒦 F ψ₀ ∩ bitSet ψ₀ B).card +
          ∑ B ∈ IB_r, (((focalBitSet 𝒦 F ψ₀).erase 1 \ bitSet ψ₀ B₀) ∩ bitSet ψ₀ B).card := by
          refine Nat.add_le_add (Nat.add_le_add hB₀_le1 Finset.card_biUnion_le) Finset.card_biUnion_le
      _ ≤ 1 + (IB_nr.erase B₀).card +
          ∑ B ∈ IB_r, (((focalBitSet 𝒦 F ψ₀).erase 1 \ bitSet ψ₀ B₀) ∩ bitSet ψ₀ B).card := by
          refine Nat.add_le_add_right (Nat.add_le_add_left ?_ 1) _
          calc ∑ B ∈ IB_nr.erase B₀, (focalBitSet 𝒦 F ψ₀ ∩ bitSet ψ₀ B).card
              ≤ ∑ _B ∈ IB_nr.erase B₀, 1 := Finset.sum_le_sum (fun B hB =>
                h_nr_foc_le_one ψ₀ hψ₀ω (Finset.mem_filter.mp (Finset.mem_of_mem_erase hB)).1
                  (Finset.mem_filter.mp (Finset.mem_of_mem_erase hB)).2)
            _ = (IB_nr.erase B₀).card := by simp
  -- Every `B ∈ IB_r` has `(((AF₀.erase 1) \ bitSet B₀) ∩ bitSet B).card ≤ 5` (when `B₀ ∈ IB_nr`),
  -- and `= 0` if `B` corresponds to a non-TI quotient line!
  have h_r_plane_info : ∀ (ψ : F ≃ₗ[ZMod 2] (Fin 5 → ZMod 2))
      (hψω : ∀ u v : F, (ωF.toFun u v).val = sympBit5 (vecToBit5 (ψ u)) (vecToBit5 (ψ v)))
      {B : Submodule (ZMod 2) H} (hB : B ∈ IB) (h1B : 1 ∈ bitSet ψ B),
      ∃ t ∈ allLinesPG32,
        bitSet ψ B = (liftPlaneOfLine32 t).toFinset ∧
        ((sympBit4 t.1 t.2.1 = 0 ∧ t ∈ allTILinesW2) ∨
         (sympBit4 t.1 t.2.1 ≠ 0 ∧ t ∈ nonTILinesPG32 ∧
           (focalBitSet 𝒦 F ψ).erase 1 ∩ bitSet ψ B = ∅)) := by
    intro ψ hψω B hB h1B
    obtain ⟨pl, hpl_mem, hpl_eq⟩ := h_ib_plane ψ hB
    have hprops := List.all_eq_true.mp allPlanesPG42_props_bool pl hpl_mem
    simp only [Bool.and_eq_true, beq_iff_eq] at hprops
    obtain ⟨_, hbranch⟩ := hprops
    have hc1 : pl.contains 1 = true :=
      List.contains_iff_mem.mpr (List.mem_toFinset.mp (hpl_eq.symm ▸ h1B))
    rw [hc1] at hbranch
    simp only [↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hbranch
    let t := (pl.getD 1 0 >>> 1, pl.getD 3 0 >>> 1, pl.getD 5 0 >>> 1)
    obtain ⟨⟨ht_mem32, hpl_lift⟩, hti_split⟩ := hbranch
    refine ⟨t, List.contains_iff_mem.mp ht_mem32, by rw [← hpl_eq, hpl_lift], ?_⟩
    by_cases hs0 : sympBit4 t.1 t.2.1 = 0
    · have hs_eq : sympBit4 (pl.getD 1 0 >>> 1) (pl.getD 3 0 >>> 1) = 0 := hs0
      simp only [hs_eq, ↓reduceIte, Bool.and_eq_true] at hti_split
      exact Or.inl ⟨hs0, List.contains_iff_mem.mp hti_split.1⟩
    · have hs_ne : ¬(sympBit4 (pl.getD 1 0 >>> 1) (pl.getD 3 0 >>> 1) = 0) := hs0
      simp only [hs_ne, ↓reduceIte, Bool.and_eq_true, List.isEmpty_iff] at hti_split
      refine Or.inr ⟨hs0, List.contains_iff_mem.mp hti_split.1, ?_⟩
      rw [Finset.eq_empty_iff_forall_notMem]
      intro q hq
      obtain ⟨hq_er1, hqB⟩ := Finset.mem_inter.mp hq
      obtain ⟨hq_ne1, hqA⟩ := Finset.mem_erase.mp hq_er1
      have hq_in_er : q ∈ pl.erase 1 :=
        (List.mem_erase_of_ne hq_ne1).mpr (List.mem_toFinset.mp (hpl_eq.symm ▸ hqB))
      have hq_in_flt : q ∈ (pl.erase 1).filter (fun q => pl.all (fun x => sympBit5 q x == 0)) := by
        rw [List.mem_filter]
        refine ⟨hq_in_er, List.all_eq_true.mpr (fun x hx => ?_)⟩
        rw [beq_iff_eq]
        exact h_foc_orth_plane ψ hψω hB hqA hqB x (hpl_eq ▸ List.mem_toFinset.mpr hx)
      rw [hti_split.2] at hq_in_flt
      cases hq_in_flt
  have h_r_cap_le5_of_B0 : ∀ {B₀ B : Submodule (ZMod 2) H},
      B₀ ∈ IB_nr → B ∈ IB_r →
      (((focalBitSet 𝒦 F ψ₀).erase 1 \ bitSet ψ₀ B₀) ∩ bitSet ψ₀ B).card ≤ 5 := by
    intro B₀ B hB₀ hB
    have hB₀_ib : B₀ ∈ IB := (Finset.mem_filter.mp hB₀).1
    have hB_ib : B ∈ IB := (Finset.mem_filter.mp hB).1
    have h1B : 1 ∈ bitSet ψ₀ B := (Finset.mem_filter.mp hB).2
    have h1_not_B₀ : 1 ∉ bitSet ψ₀ B₀ := (Finset.mem_filter.mp hB₀).2
    have hne : B ≠ B₀ := fun h => h1_not_B₀ (h ▸ h1B)
    have h1_inter : (bitSet ψ₀ B ∩ bitSet ψ₀ B₀).card = 1 :=
      h_ib_inter_one ψ₀ hB_ib hB₀_ib hne
    obtain ⟨y₀, hy₀_eq⟩ := Finset.card_eq_one.mp h1_inter
    have hy₀_mem : y₀ ∈ bitSet ψ₀ B ∩ bitSet ψ₀ B₀ := by
      rw [hy₀_eq]; exact Finset.mem_singleton_self y₀
    obtain ⟨hy₀_B, hy₀_B₀⟩ := Finset.mem_inter.mp hy₀_mem
    have hy₀_ne1 : y₀ ≠ 1 := fun h => h1_not_B₀ (h ▸ hy₀_B₀)
    have hB7 : (bitSet ψ₀ B).card = 7 := by
      obtain ⟨hBk, hBF⟩ := Finset.mem_filter.mp hB_ib
      rw [card_bitSet ψ₀ B, inf_eq_left.mpr hBF, 𝒦.block_finrank B hBk]; rfl
    have hsub : (((focalBitSet 𝒦 F ψ₀).erase 1 \ bitSet ψ₀ B₀) ∩ bitSet ψ₀ B) ⊆
        ((bitSet ψ₀ B).erase 1).erase y₀ := by
      intro q hq
      obtain ⟨hq_sd, hqB⟩ := Finset.mem_inter.mp hq
      obtain ⟨hq_er1, hq_notB₀⟩ := Finset.mem_sdiff.mp hq_sd
      have hq_ne1 : q ≠ 1 := (Finset.mem_erase.mp hq_er1).1
      have hq_ne_y : q ≠ y₀ := fun h => hq_notB₀ (h ▸ hy₀_B₀)
      exact Finset.mem_erase.mpr ⟨hq_ne_y, Finset.mem_erase.mpr ⟨hq_ne1, hqB⟩⟩
    have hc5 : (((bitSet ψ₀ B).erase 1).erase y₀).card = 5 := by
      have hy_er : y₀ ∈ (bitSet ψ₀ B).erase 1 := Finset.mem_erase.mpr ⟨hy₀_ne1, hy₀_B⟩
      rw [Finset.card_erase_of_mem hy_er, Finset.card_erase_of_mem h1B, hB7]
    exact (Finset.card_le_card hsub).trans hc5.le
  -- Rule out `IB_r.card ≤ 3`!
  have hm_ge4 : 4 ≤ IB_r.card := by
    by_contra hlt4
    have hnr_ge2 : 2 ≤ IB_nr.card := by omega
    obtain ⟨B₀, hB₀⟩ := Finset.card_pos.mp (by omega : 0 < IB_nr.card)
    have hle := h_bound_with_B0 hB₀
    have hsum_le : ∑ B ∈ IB_r,
        (((focalBitSet 𝒦 F ψ₀).erase 1 \ bitSet ψ₀ B₀) ∩ bitSet ψ₀ B).card ≤ 5 * IB_r.card := by
      calc ∑ B ∈ IB_r, (((focalBitSet 𝒦 F ψ₀).erase 1 \ bitSet ψ₀ B₀) ∩ bitSet ψ₀ B).card
          ≤ ∑ _B ∈ IB_r, 5 := Finset.sum_le_sum (fun B hB => h_r_cap_le5_of_B0 hB₀ hB)
        _ = 5 * IB_r.card := by simp [Nat.mul_comm]
    have her_nr : (IB_nr.erase B₀).card = IB_nr.card - 1 := Finset.card_erase_of_mem hB₀
    omega
  -- Hence `IB_r.card = 4 ∨ IB_r.card = 5`!
  have hm_45 : IB_r.card = 4 ∨ IB_r.card = 5 := by omega
  -- Helper: two distinct radical inner blocks have disjoint quotient lines (`tripleBitMask &&& = 0`).
  have h_quot_line_of_r : ∀ (ψ : F ≃ₗ[ZMod 2] (Fin 5 → ZMod 2))
      (hψω : ∀ u v : F, (ωF.toFun u v).val = sympBit5 (vecToBit5 (ψ u)) (vecToBit5 (ψ v)))
      {B : Submodule (ZMod 2) H} (hB : B ∈ IB) (h1B : 1 ∈ bitSet ψ B),
      Nat × Nat × Nat := fun ψ hψω _ hB h1B =>
    Classical.choose (h_r_plane_info ψ hψω hB h1B)
  have h_lift_mem_iff : ∀ t ∈ allLinesPG32, ∀ p : Nat,
      p ∈ (liftPlaneOfLine32 t).toFinset ↔
        p = 1 ∨ (2 ≤ p ∧ p ≤ 31 ∧ ((p >>> 1) = t.1 ∨ (p >>> 1) = t.2.1 ∨ (p >>> 1) = t.2.2)) :=
    fun _ ht p => liftPlaneOfLine32_mem_iff ht p
  have h_mask_disj_of_lift_inter_one :
      ∀ {t₁ t₂ : Nat × Nat × Nat},
        t₁ ∈ allLinesPG32 → t₂ ∈ allLinesPG32 →
        ((liftPlaneOfLine32 t₁).toFinset ∩ (liftPlaneOfLine32 t₂).toFinset).card = 1 →
        (tripleBitMask t₁ &&& tripleBitMask t₂) = 0 :=
    fun ht₁ ht₂ hc => mask_disj_of_lift_inter_one ht₁ ht₂ hc
  rcases hm_45 with hm4 | hm5
  · -- **Regime `m = 4`**:
    have hnr1 : IB_nr.card = 1 := by omega
    obtain ⟨B₀, hIB_nr_eq⟩ := Finset.card_eq_one.mp hnr1
    have hB₀_nr : B₀ ∈ IB_nr := by rw [hIB_nr_eq]; exact Finset.mem_singleton_self B₀
    have h1_not_AF0 : 1 ∉ focalBitSet 𝒦 F ψ₀ := h1_not_foc_of_nr ⟨B₀, hB₀_nr⟩
    -- All `4` blocks in `IB_r` MUST be TI (otherwise `|AF₀| ≤ 1 + 0 + 3 * 5 = 16 < 19`)!
    have hall4_TI : ∀ B ∈ IB_r,
        ∃ t ∈ allTILinesW2, bitSet ψ₀ B = (liftPlaneOfLine32 t).toFinset := by
      intro B hB
      have hB_ib : B ∈ IB := (Finset.mem_filter.mp hB).1
      have h1B : 1 ∈ bitSet ψ₀ B := (Finset.mem_filter.mp hB).2
      obtain ⟨t, ht32, hB_eq, hsplit⟩ := h_r_plane_info ψ₀ hψ₀ω hB_ib h1B
      rcases hsplit with ⟨_, ht_ti⟩ | ⟨_, _, hemp⟩
      · exact ⟨t, ht_ti, hB_eq⟩
      · exfalso
        have hle := h_bound_with_B0 hB₀_nr
        have her0 : (IB_nr.erase B₀).card = 0 := by rw [hIB_nr_eq]; simp
        have h0_at_B : (((focalBitSet 𝒦 F ψ₀).erase 1 \ bitSet ψ₀ B₀) ∩ bitSet ψ₀ B).card = 0 := by
          rw [Finset.card_eq_zero, ← Finset.subset_empty]
          rw [← hemp]
          exact Finset.inter_subset_inter_right (Finset.sdiff_subset)
        have hsum_er := Finset.add_sum_erase IB_r
          (fun B' => (((focalBitSet 𝒦 F ψ₀).erase 1 \ bitSet ψ₀ B₀) ∩ bitSet ψ₀ B').card) hB
        have hrest_le : ∑ B' ∈ IB_r.erase B,
            (((focalBitSet 𝒦 F ψ₀).erase 1 \ bitSet ψ₀ B₀) ∩ bitSet ψ₀ B').card ≤ 15 := by
          calc ∑ B' ∈ IB_r.erase B, (((focalBitSet 𝒦 F ψ₀).erase 1 \ bitSet ψ₀ B₀) ∩ bitSet ψ₀ B').card
              ≤ ∑ _B' ∈ IB_r.erase B, 5 :=
                Finset.sum_le_sum (fun B' hB' => h_r_cap_le5_of_B0 hB₀_nr (Finset.mem_of_mem_erase hB'))
            _ = 5 * (IB_r.erase B).card := by simp [Nat.mul_comm]
            _ = 15 := by rw [Finset.card_erase_of_mem hB, hm4]
        omega
    -- Map the `4` TI quotient lines onto `canonicalW2Spread.take 4` via `checkAllFourDisjointTI_sound`!
    let tOf : ∀ B ∈ IB_r, Nat × Nat × Nat := fun B hB => Classical.choose (hall4_TI B hB)
    have htOf_spec : ∀ B (hB : B ∈ IB_r),
        tOf B hB ∈ allTILinesW2 ∧ bitSet ψ₀ B = (liftPlaneOfLine32 (tOf B hB)).toFinset :=
      fun B hB => Classical.choose_spec (hall4_TI B hB)
    let rem4 : Finset (Nat × Nat × Nat) := IB_r.attach.image (fun ⟨B, hB⟩ => tOf B hB)
    have h_tOf_inj : ∀ (x₁ x₂ : {B // B ∈ IB_r}), tOf x₁.1 x₁.2 = tOf x₂.1 x₂.2 → x₁ = x₂ := by
      intro ⟨B₁, hB₁⟩ ⟨B₂, hB₂⟩ heq
      apply Subtype.ext
      apply h_ib_bitSet_inj ψ₀ (Finset.mem_filter.mp hB₁).1 (Finset.mem_filter.mp hB₂).1
      rw [(htOf_spec B₁ hB₁).2, (htOf_spec B₂ hB₂).2, heq]
    have hrem4_card : rem4.card = 4 := by
      rw [Finset.card_image_of_injective _ h_tOf_inj, Finset.card_attach, hm4]
    have hrem4_sub : rem4 ⊆ allTILinesW2.toFinset := by
      intro t ht
      obtain ⟨⟨B, hB⟩, _, rfl⟩ := Finset.mem_image.mp ht
      exact List.mem_toFinset.mpr (htOf_spec B hB).1
    have hrem4_disj : ∀ t₁ ∈ rem4, ∀ t₂ ∈ rem4, t₁ ≠ t₂ →
        (tripleBitMask t₁ &&& tripleBitMask t₂) = 0 := by
      intro t₁ ht₁ t₂ ht₂ hne
      obtain ⟨⟨B₁, hB₁⟩, _, rfl⟩ := Finset.mem_image.mp ht₁
      obtain ⟨⟨B₂, hB₂⟩, _, rfl⟩ := Finset.mem_image.mp ht₂
      have hB_ne : B₁ ≠ B₂ := fun h => hne (by subst h; rfl)
      have hinter1 := h_ib_inter_one ψ₀ (Finset.mem_filter.mp hB₁).1 (Finset.mem_filter.mp hB₂).1 hB_ne
      rw [(htOf_spec B₁ hB₁).2, (htOf_spec B₂ hB₂).2] at hinter1
      have hti_sub : ∀ t ∈ allTILinesW2, t ∈ allLinesPG32 := fun _ ht => mem_allLinesPG32_of_mem_allTILinesW2 ht
      exact h_mask_disj_of_lift_inter_one
        (hti_sub _ (htOf_spec B₁ hB₁).1) (hti_sub _ (htOf_spec B₂ hB₂).1) hinter1
    obtain ⟨g4, hg4_mem, hg4_map⟩ := checkAllFourDisjointTI_sound
      allTILinesW2 4 0 [] rem4 allTILinesW2_nodup hrem4_sub hrem4_card
      (fun _ _ => Nat.zero_and _) hrem4_disj w2FourDisjointTIMapToCanonical
    have hlift_row := List.all_eq_true.mp liftSp4To32_valid_and_quotient_bool g4 hg4_mem
    simp only [Bool.and_eq_true] at hlift_row
    obtain ⟨hg32_valid, hg32_quot⟩ := hlift_row
    let g32 := liftSp4To32 g4
    let ψ₁ := ψ₀.trans (equivOfBit32 hg32_valid)
    obtain ⟨hψ₁r, hψ₁ω, _, hψ₁_bs, hψ₁_foc⟩ :=
      transport_bit32Aut 𝒦 ωF ψ₀ hψ₀r hψ₀ω hg32_valid
    have h_lift_img : ∀ t ∈ allLinesPG32,
        ((liftPlaneOfLine32 t).toFinset).image (fun p => g32.getD p 0) =
          (liftPlaneOfLine32 (sortedTriple (g4.getD t.1 0) (g4.getD t.2.1 0) (g4.getD t.2.2 0))).toFinset :=
      fun _ ht => liftPlaneOfLine32_image_liftSp4 hg32_valid hg32_quot ht
    have hIB_r_img1 : IB_r.image (bitSet ψ₁) =
        (canonicalT2InnerFirstFour.map List.toFinset).toFinset := by
      have hsub_4 : IB_r.image (bitSet ψ₁) ⊆
          (canonicalT2InnerFirstFour.map List.toFinset).toFinset := by
        intro S hS
        obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hS
        rw [hψ₁_bs B, (htOf_spec B hB).2]
        have hti_sub : ∀ t ∈ allTILinesW2, t ∈ allLinesPG32 := fun _ ht => mem_allLinesPG32_of_mem_allTILinesW2 ht
        rw [h_lift_img (tOf B hB) (hti_sub _ (htOf_spec B hB).1)]
        have hmem_rem : tOf B hB ∈ ([] : List (Nat × Nat × Nat)).toFinset ∪ rem4 :=
          Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨⟨B, hB⟩, Finset.mem_attach _ _, rfl⟩))
        have hin4 := hg4_map (tOf B hB) hmem_rem
        have hc_eq : (canonicalW2Spread.take 4).map liftPlaneOfLine32 = canonicalT2InnerFirstFour := by
          have hp := canonicalM4_M5_planes_props_bool
          simp only [Bool.and_eq_true, beq_iff_eq] at hp
          exact hp.1.1.2
        rw [List.mem_toFinset, List.mem_map, ← hc_eq]
        exact ⟨liftPlaneOfLine32 _, List.mem_map.mpr ⟨_, hin4, rfl⟩, rfl⟩
      have hcard_lhs : (IB_r.image (bitSet ψ₁)).card = 4 := by
        rw [Finset.card_image_iff.mpr (fun B₁ hB₁ B₂ hB₂ h =>
          h_ib_bitSet_inj ψ₁ (Finset.mem_filter.mp hB₁).1 (Finset.mem_filter.mp hB₂).1 h), hm4]
      have hcard_rhs : ((canonicalT2InnerFirstFour.map List.toFinset).toFinset).card ≤ 4 := by
        refine (List.toFinset_card_le _).trans ?_
        have hlen4 : (canonicalT2InnerFirstFour.map List.toFinset).length = 4 := by decide
        omega
      exact Finset.eq_of_subset_of_card_le hsub_4 (by omega)
    have h1_not_AF1 : 1 ∉ focalBitSet 𝒦 F ψ₁ := by
      rw [hψ₁_foc]
      intro hm
      obtain ⟨p, hpA, hp1⟩ := Finset.mem_image.mp hm
      have hp_icc : p ∈ Finset.Icc 1 31 := (Finset.mem_filter.mp hpA).1
      have hg1 : g32.getD 1 0 = 1 := by
        unfold validBit32Aut at hg32_valid
        simp only [Bool.and_eq_true, beq_iff_eq] at hg32_valid
        exact hg32_valid.1.1.2
      rw [← hg1] at hp1
      have hp_eq1 : p = 1 := by
        have htr := (transport_bit32Aut 𝒦 ωF ψ₀ hψ₀r hψ₀ω hg32_valid).2.2.1
        have he1 := (htr p hp_icc).2
        have he2 := (htr 1 (Finset.mem_Icc.mpr ⟨by decide, by decide⟩)).2
        rw [hp1, he2] at he1
        exact ofBit_inj ψ₀ (by have := (Finset.mem_Icc.mp hp_icc).2; omega) (by decide) he1.symm
      exact h1_not_AF0 (hp_eq1 ▸ hpA)
    -- Now normalize `B₀` onto `canonicalT2B5` using `t2AllB5MapToCanonical`!
    have hB₀_ib : B₀ ∈ IB := (Finset.mem_filter.mp hB₀_nr).1
    obtain ⟨pl₀, hpl₀_mem, hpl₀_eq⟩ := h_ib_plane ψ₁ hB₀_ib
    have h1_not_B₀1 : 1 ∉ bitSet ψ₁ B₀ := by
      rw [hψ₁_bs B₀]
      intro hm
      obtain ⟨p, hpB₀, hp1⟩ := Finset.mem_image.mp hm
      have hp_icc : p ∈ Finset.Icc 1 31 := (Finset.mem_filter.mp hpB₀).1
      have hg1 : g32.getD 1 0 = 1 := by
        unfold validBit32Aut at hg32_valid
        simp only [Bool.and_eq_true, beq_iff_eq] at hg32_valid
        exact hg32_valid.1.1.2
      rw [← hg1] at hp1
      have hp_eq1 : p = 1 := by
        have htr := (transport_bit32Aut 𝒦 ωF ψ₀ hψ₀r hψ₀ω hg32_valid).2.2.1
        have he1 := (htr p hp_icc).2
        have he2 := (htr 1 (Finset.mem_Icc.mpr ⟨by decide, by decide⟩)).2
        rw [hp1, he2] at he1
        exact ofBit_inj ψ₀ (by have := (Finset.mem_Icc.mp hp_icc).2; omega) (by decide) he1.symm
      exact (Finset.mem_filter.mp hB₀_nr).2 (hp_eq1 ▸ hpB₀)
    have hpl₀_no1 : pl₀.contains 1 = false := by
      rw [Bool.eq_false_iff]
      intro hc
      exact h1_not_B₀1 (hpl₀_eq ▸ List.mem_toFinset.mpr (List.contains_iff_mem.mp hc))
    have hpl₀_len_nd : pl₀.length = 7 ∧ pl₀.Nodup := by
      have hp := List.all_eq_true.mp allPlanesPG42_props_bool pl₀ hpl₀_mem
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp
      exact ⟨hp.1.1.1, hp.1.1.2⟩
    have hpl₀_nd : pl₀.Nodup := hpl₀_len_nd.2
    have hpl₀_meets4 : (canonicalT2InnerFirstFour.all (fun b =>
        (pl₀.filter (fun x => b.contains x)).length == 1)) = true := by
      rw [List.all_eq_true]
      intro b hb
      rw [beq_iff_eq]
      have hb_in : b.toFinset ∈ IB_r.image (bitSet ψ₁) := by
        rw [hIB_r_img1, List.mem_toFinset, List.mem_map]
        exact ⟨b, hb, rfl⟩
      obtain ⟨B, hB_r, hb_eq⟩ := Finset.mem_image.mp hb_in
      have hB_ne : B₀ ≠ B := fun h => by
        subst h
        exact (Finset.mem_filter.mp hB₀_nr).2 (Finset.mem_filter.mp hB_r).2
      have hinter1 := h_ib_inter_one ψ₁ hB₀_ib (Finset.mem_filter.mp hB_r).1 hB_ne
      rw [← hpl₀_eq, hb_eq] at hinter1
      rw [← List.toFinset_card_of_nodup (List.Nodup.filter _ hpl₀_nd), ← hinter1]
      congr 1; ext x; simp
    have ht2_map := List.all_eq_true.mp t2AllB5MapToCanonical pl₀ hpl₀_mem
    simp only [hpl₀_no1, Bool.false_eq_true, ↓reduceIte, hpl₀_meets4, Bool.not_true,
      List.any_eq_true] at ht2_map
    obtain ⟨g5, hg5_mem, hg5_b5⟩ := ht2_map
    have hg5_aut : validBit32Aut g5 = true :=
      List.all_eq_true.mp t2B5WitnessPerms_bit32_valid g5 hg5_mem
    let ψ₂ := ψ₁.trans (equivOfBit32 hg5_aut)
    obtain ⟨hψ₂r, hψ₂ω, _, hψ₂_bs, hψ₂_foc⟩ :=
      transport_bit32Aut 𝒦 ωF ψ₁ hψ₁r hψ₁ω hg5_aut
    refine ⟨ωF, r, ψ₂, hr0, hrad, horth, hψ₂r, hψ₂ω, Or.inl ⟨?_, ?_⟩⟩
    · -- `(innerBlocks 𝒦 F).image (bitSet ψ₂) = (canonicalM4InnerPlanes.map List.toFinset).toFinset`
      have h_g5_props := t2B5WitnessPerms_preserve_firstFour_bool
      have hg5_fix4 := List.all_eq_true.mp h_g5_props g5 hg5_mem
      have hIB_r_img2 : IB_r.image (bitSet ψ₂) =
          (canonicalT2InnerFirstFour.map List.toFinset).toFinset := by
        have h1 : IB_r.image (bitSet ψ₂) =
            (IB_r.image (bitSet ψ₁)).image (fun S => S.image (fun p => g5.getD p 0)) := by
          ext T
          simp only [Finset.mem_image]
          constructor
          · rintro ⟨B, hB, rfl⟩
            exact ⟨bitSet ψ₁ B, ⟨B, hB, rfl⟩, (hψ₂_bs B).symm⟩
          · rintro ⟨_, ⟨B, hB, rfl⟩, rfl⟩
            exact ⟨B, hB, hψ₂_bs B⟩
        rw [h1, hIB_r_img1]
        symm
        apply Finset.eq_of_subset_of_card_le
        · intro T hT
          rw [List.mem_toFinset, List.mem_map] at hT
          obtain ⟨b2, hb2, rfl⟩ := hT
          have hex := List.all_eq_true.mp hg5_fix4 b2 hb2
          rw [List.any_eq_true] at hex
          obtain ⟨img, himg_mem, hboth⟩ := hex
          rw [Bool.and_eq_true] at hboth
          rw [List.mem_map] at himg_mem
          obtain ⟨b, hb, rfl⟩ := himg_mem
          rw [Finset.mem_image]
          refine ⟨b.toFinset, ?_, ?_⟩
          · rw [List.mem_toFinset, List.mem_map]; exact ⟨b, hb, rfl⟩
          · ext z
            simp only [Finset.mem_image, List.mem_toFinset]
            constructor
            · rintro ⟨p, hp, rfl⟩
              exact List.contains_iff_mem.mp (List.all_eq_true.mp hboth.2 _ (List.mem_map_of_mem hp))
            · intro hz
              have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hboth.1 z hz)
              exact List.mem_map.mp hm
        · refine Finset.card_image_le.trans le_rfl
      have hB₀_img2 : bitSet ψ₂ B₀ = canonicalT2B5.toFinset := by
        rw [hψ₂_bs B₀, ← hpl₀_eq]
        symm
        apply Finset.eq_of_subset_of_card_le
        · intro z hz
          rw [List.mem_toFinset] at hz
          have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hg5_b5 z hz)
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
          exact Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hp)
        · have hc7 : canonicalT2B5.toFinset.card = 7 := by decide
          rw [hc7]
          exact Finset.card_image_le.trans (by rw [List.toFinset_card_of_nodup hpl₀_nd, hpl₀_len_nd.1])
      change IB.image (bitSet ψ₂) = _
      rw [← hIB_part, Finset.image_union, hIB_r_img2, hIB_nr_eq, Finset.image_singleton, hB₀_img2]
      dsimp [canonicalM4InnerPlanes]
      rw [List.map_append, List.toFinset_append]
      rfl
    · rw [hψ₂_foc]
      intro hm
      obtain ⟨p, hpA, hp1⟩ := Finset.mem_image.mp hm
      have hp_icc : p ∈ Finset.Icc 1 31 := (Finset.mem_filter.mp hpA).1
      have hg1 : g5.getD 1 0 = 1 := by
        unfold validBit32Aut at hg5_aut
        simp only [Bool.and_eq_true, beq_iff_eq] at hg5_aut
        exact hg5_aut.1.1.2
      rw [← hg1] at hp1
      have hp_eq1 : p = 1 := by
        have htr := (transport_bit32Aut 𝒦 ωF ψ₁ hψ₁r hψ₁ω hg5_aut).2.2.1
        have he1 := (htr p hp_icc).2
        have he2 := (htr 1 (Finset.mem_Icc.mpr ⟨by decide, by decide⟩)).2
        rw [hp1, he2] at he1
        exact ofBit_inj ψ₁ (by have := (Finset.mem_Icc.mp hp_icc).2; omega) (by decide) he1.symm
      exact h1_not_AF1 (hp_eq1 ▸ hpA)
  · -- **Regime `m = 5`**:
    have hIB_r_eq : IB_r = IB :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
    have h1_in_all_IB : ∀ B ∈ IB, 1 ∈ bitSet ψ₀ B := by
      intro B hB
      rw [← hIB_r_eq] at hB
      exact (Finset.mem_filter.mp hB).2
    have hr_is_focus : IsBetaFlatWithFocus 𝒦 F (r : H) := by
      refine ⟨hF5, fun h0 => hr0 (Subtype.ext h0), r.2, ?_⟩
      intro B hBk hBF
      have h1B := h1_in_all_IB B (Finset.mem_filter.mpr ⟨hBk, hBF⟩)
      rw [← ofBit_one ψ₀ hψ₀r]
      exact (Finset.mem_filter.mp h1B).2
    have h1_in_AF0 : 1 ∈ focalBitSet 𝒦 F ψ₀ := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by decide, by decide⟩, ?_⟩
      rw [ofBit_one ψ₀ hψ₀r]
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_erase.mpr ⟨hr_is_focus.2.1, Finset.mem_univ _⟩, ⟨F, hr_is_focus⟩⟩
    -- Extract the `5`-line spread of `PG(3, 2)` from `IB`!
    let tOf5 : ∀ B ∈ IB, Nat × Nat × Nat := fun B hB =>
      Classical.choose (h_r_plane_info ψ₀ hψ₀ω hB (h1_in_all_IB B hB))
    have htOf5_spec : ∀ B (hB : B ∈ IB),
        tOf5 B hB ∈ allLinesPG32 ∧
        bitSet ψ₀ B = (liftPlaneOfLine32 (tOf5 B hB)).toFinset ∧
        ((sympBit4 (tOf5 B hB).1 (tOf5 B hB).2.1 = 0 ∧ tOf5 B hB ∈ allTILinesW2) ∨
         (sympBit4 (tOf5 B hB).1 (tOf5 B hB).2.1 ≠ 0 ∧ tOf5 B hB ∈ nonTILinesPG32 ∧
           (focalBitSet 𝒦 F ψ₀).erase 1 ∩ bitSet ψ₀ B = ∅)) :=
      fun B hB => Classical.choose_spec (h_r_plane_info ψ₀ hψ₀ω hB (h1_in_all_IB B hB))
    have h_tOf5_inj : ∀ (x₁ x₂ : {B // B ∈ IB}), tOf5 x₁.1 x₁.2 = tOf5 x₂.1 x₂.2 → x₁ = x₂ := by
      intro ⟨B₁, hB₁⟩ ⟨B₂, hB₂⟩ heq
      apply Subtype.ext
      apply h_ib_bitSet_inj ψ₀ hB₁ hB₂
      rw [(htOf5_spec B₁ hB₁).2.1, (htOf5_spec B₂ hB₂).2.1, heq]
    let rem5 : Finset (Nat × Nat × Nat) := IB.attach.image (fun ⟨B, hB⟩ => tOf5 B hB)
    have hrem5_card : rem5.card = 5 := by
      rw [Finset.card_image_of_injective _ h_tOf5_inj, Finset.card_attach, hIB5]
    have hrem5_disj : ∀ t₁ ∈ rem5, ∀ t₂ ∈ rem5, t₁ ≠ t₂ →
        (tripleBitMask t₁ &&& tripleBitMask t₂) = 0 := by
      intro t₁ ht₁ t₂ ht₂ hne
      obtain ⟨⟨B₁, hB₁⟩, _, rfl⟩ := Finset.mem_image.mp ht₁
      obtain ⟨⟨B₂, hB₂⟩, _, rfl⟩ := Finset.mem_image.mp ht₂
      have hB_ne : B₁ ≠ B₂ := fun h => hne (by subst h; rfl)
      have hinter1 := h_ib_inter_one ψ₀ hB₁ hB₂ hB_ne
      rw [(htOf5_spec B₁ hB₁).2.1, (htOf5_spec B₂ hB₂).2.1] at hinter1
      exact h_mask_disj_of_lift_inter_one (htOf5_spec B₁ hB₁).1 (htOf5_spec B₂ hB₂).1 hinter1
    have hrem5_sub : ∀ t ∈ rem5, t ∈ allLinesPG32 ∧ 1 ≤ t.1 ∧ t.1 ≤ 15 := by
      intro t ht
      obtain ⟨⟨B, hB⟩, _, rfl⟩ := Finset.mem_image.mp ht
      have hm := (htOf5_spec B hB).1
      have hb := allLinesPG32_entry_bounds hm
      exact ⟨hm, hb.1, hb.2.1⟩
    have hrem5_cov : ∀ i ∈ List.range 15, ((0 : Nat) &&& (1 <<< (i + 1))) = 0 →
        ∃ t ∈ rem5, i + 1 = t.1 ∨ i + 1 = t.2.1 ∨ i + 1 = t.2.2 := by
      intro i hi _
      have hilt : i < 15 := List.mem_range.mp hi
      let p := 2 * (i + 1)
      have hp_icc : p ∈ Finset.Icc 1 31 := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hp_ne_r : ofBit ψ₀ p ≠ (r : H) := by
        rw [← ofBit_one ψ₀ hψ₀r]
        intro heq
        have := ofBit_inj ψ₀ (by omega) (by decide) heq
        omega
      obtain ⟨B, ⟨hB_ib, hpB⟩, _⟩ :=
        betaFlat_exists_unique_innerBlock 𝒦 hr_is_focus (ofBit_mem_F ψ₀ p)
          (ofBit_ne_zero ψ₀ hp_icc) hp_ne_r
      have hp_bs : p ∈ bitSet ψ₀ B := Finset.mem_filter.mpr ⟨hp_icc, hpB⟩
      rw [(htOf5_spec B hB_ib).2.1, h_lift_mem_iff _ (htOf5_spec B hB_ib).1 p] at hp_bs
      rcases hp_bs with hp1 | ⟨_, _, hsh⟩
      · omega
      · have hsh_eq : p >>> 1 = i + 1 := by
          dsimp [p]; omega
        rw [hsh_eq] at hsh
        exact ⟨tOf5 B hB_ib, Finset.mem_image.mpr ⟨⟨B, hB_ib⟩, Finset.mem_attach _ _, rfl⟩, hsh⟩
    obtain ⟨sp, hsp_nd, hsp_eq, hsp_obs⟩ := checkAllSpreadsOf_finset_sound
      allLinesPG32 _ 6 0 [] rem5 (by omega) List.nodup_nil (by simp)
      hrem5_sub (fun _ _ => Nat.zero_and _) hrem5_disj hrem5_cov pg32MixedSpreadsObstruction
    simp only [List.toFinset_nil, Finset.empty_union] at hsp_eq
    -- Prove that `nti.length == 0` is the ONLY surviving case in `hsp_obs`!
    let ntiL := sp.filter (fun x => sympBit4 x.1 x.2.1 == 1)
    let tiL := sp.filter (fun x => sympBit4 x.1 x.2.1 == 0)
    have hsymp4_lt2 : ∀ t ∈ allLinesPG32, sympBit4 t.1 t.2.1 = 0 ∨ sympBit4 t.1 t.2.1 = 1 :=
      fun _ ht => (allLinesPG32_entry_bounds ht).2.2.2.2.2.2.2
    have hall5_TI : ∀ B (hB : B ∈ IB), tOf5 B hB ∈ allTILinesW2 := by
      dsimp only at hsp_obs
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hsp_obs
      rcases hsp_obs with (hnti0 | hnti_ge4) | ⟨⟨hnti2, hti3⟩, hany_u⟩
      · intro B hB
        rcases (htOf5_spec B hB).2.2 with ⟨_, hti⟩ | ⟨hne0, _, _⟩
        · exact hti
        · exfalso
          have h1 : sympBit4 (tOf5 B hB).1 (tOf5 B hB).2.1 = 1 := by
            rcases hsymp4_lt2 _ (htOf5_spec B hB).1 with h0 | h1
            · exact absurd h0 hne0
            · exact h1
          have hmem_sp : tOf5 B hB ∈ sp := by
            rw [← List.mem_toFinset, hsp_eq]
            exact Finset.mem_image.mpr ⟨⟨B, hB⟩, Finset.mem_attach _ _, rfl⟩
          have hmem_nti : tOf5 B hB ∈ ntiL := by
            dsimp [ntiL]
            rw [List.mem_filter]
            rcases t : tOf5 B hB with ⟨a, b, c⟩
            rw [t] at hmem_sp h1
            exact ⟨hmem_sp, beq_iff_eq.mpr h1⟩
          have hlen_pos : 0 < ntiL.length := List.length_pos_of_mem hmem_nti
          change ntiL.length = 0 at hnti0
          omega
      · exfalso
        -- `≥ 4` non-TI lines in `sp` means `≥ 4` blocks of `IB` have `(AF₀.erase 1) ∩ bitSet B = ∅`!
        let IB_nti := IB.attach.filter (fun x => sympBit4 (tOf5 x.1 x.2).1 (tOf5 x.1 x.2).2.1 == 1)
        have hnti_eq_card : ntiL.length = IB_nti.card := by
          rw [← List.toFinset_card_of_nodup (List.Nodup.filter _ hsp_nd)]
          apply Finset.card_bij (fun t ht =>
            let hrem : t ∈ rem5 := by
              rw [← hsp_eq]; exact List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp ht)).1
            Classical.choose (Finset.mem_image.mp hrem))
          · intro t ht
            have hflt := List.mem_filter.mp (List.mem_toFinset.mp ht)
            have hrem : t ∈ rem5 := by rw [← hsp_eq]; exact List.mem_toFinset.mpr hflt.1
            have hspec := Classical.choose_spec (Finset.mem_image.mp hrem)
            refine Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ?_⟩
            dsimp only
            have hEq_t : tOf5 (Classical.choose (Finset.mem_image.mp hrem)).1
                (Classical.choose (Finset.mem_image.mp hrem)).2 = t := hspec.2
            rw [hEq_t]
            exact hflt.2
          · intro t₁ ht₁ t₂ ht₂ heq
            have hrem₁ : t₁ ∈ rem5 := by
              rw [← hsp_eq]; exact List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp ht₁)).1
            have hrem₂ : t₂ ∈ rem5 := by
              rw [← hsp_eq]; exact List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp ht₂)).1
            have hs₁ := (Classical.choose_spec (Finset.mem_image.mp hrem₁)).2
            have hs₂ := (Classical.choose_spec (Finset.mem_image.mp hrem₂)).2
            rw [← hs₁, ← hs₂, heq]
          · intro x hx
            obtain ⟨_, hxs⟩ := Finset.mem_filter.mp hx
            have hmem_sp : tOf5 x.1 x.2 ∈ sp := by
              rw [← List.mem_toFinset, hsp_eq]
              exact Finset.mem_image.mpr ⟨x, Finset.mem_attach _ _, rfl⟩
            refine ⟨tOf5 x.1 x.2, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hmem_sp, hxs⟩), ?_⟩
            dsimp only
            have hrem : tOf5 x.1 x.2 ∈ rem5 := by rw [← hsp_eq]; exact List.mem_toFinset.mpr hmem_sp
            exact h_tOf5_inj _ _ (Classical.choose_spec (Finset.mem_image.mp hrem)).2
        have hti_le1 : (IB.attach \ IB_nti).card ≤ 1 := by
          have hsub_att : IB_nti ⊆ IB.attach := Finset.filter_subset _ _
          have hadd := Finset.card_sdiff_add_card_eq_card hsub_att
          rw [Finset.card_attach, hIB5] at hadd
          change 4 ≤ ntiL.length at hnti_ge4
          omega
        have her_le6 : ((focalBitSet 𝒦 F ψ₀).erase 1).card ≤ 6 := by
          have hsub_ti : (focalBitSet 𝒦 F ψ₀).erase 1 ⊆
              (IB.attach \ IB_nti).biUnion (fun x => (bitSet ψ₀ x.1).erase 1) := by
            intro q hq
            obtain ⟨B, hB_ib, hqB⟩ := Finset.mem_biUnion.mp (hAF0_cov hq)
            by_cases hs1 : (sympBit4 (tOf5 B hB_ib).1 (tOf5 B hB_ib).2.1 == 1) = true
            · rcases (htOf5_spec B hB_ib).2.2 with ⟨hs0, _⟩ | ⟨_, _, hemp⟩
              · rw [hs0] at hs1; cases hs1
              · have hm : q ∈ (focalBitSet 𝒦 F ψ₀).erase 1 ∩ bitSet ψ₀ B :=
                  Finset.mem_inter.mpr ⟨hq, hqB⟩
                rw [hemp] at hm; simp at hm
            · refine Finset.mem_biUnion.mpr ⟨⟨B, hB_ib⟩,
                Finset.mem_sdiff.mpr ⟨Finset.mem_attach _ _, fun hm => hs1 (Finset.mem_filter.mp hm).2⟩,
                Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hq).1, hqB⟩⟩
          calc ((focalBitSet 𝒦 F ψ₀).erase 1).card
              ≤ ((IB.attach \ IB_nti).biUnion (fun x => (bitSet ψ₀ x.1).erase 1)).card :=
                Finset.card_le_card hsub_ti
            _ ≤ ∑ x ∈ IB.attach \ IB_nti, ((bitSet ψ₀ x.1).erase 1).card :=
                Finset.card_biUnion_le
            _ ≤ ∑ _x ∈ IB.attach \ IB_nti, 6 := Finset.sum_le_sum (fun x _ => by
                have h7 : (bitSet ψ₀ x.1).card = 7 := by
                  obtain ⟨hBk, hBF⟩ := Finset.mem_filter.mp x.2
                  rw [card_bitSet ψ₀ x.1, inf_eq_left.mpr hBF, 𝒦.block_finrank x.1 hBk]; rfl
                rw [Finset.card_erase_of_mem (h1_in_all_IB x.1 x.2), h7])
            _ = 6 * (IB.attach \ IB_nti).card := by simp [Nat.mul_comm]
            _ ≤ 6 := by omega
        have hAF_er := Finset.card_erase_of_mem h1_in_AF0
        omega
      · exfalso
        -- `2` non-TI + `3` TI lines: all `18` points on the `3` TI inner blocks lie in `AF₀`,
        -- producing `6` distinct outer blocks through `ofBit ψ₀ (2 * u)` vs outer degree `4`!
        let tiLiftPts : Finset Nat :=
          tiL.toFinset.biUnion (fun t => ((liftPlaneOfLine32 t).toFinset).erase 1)
        have htiL_nd : tiL.Nodup := List.Nodup.filter _ hsp_nd
        have hti_sub32 : ∀ t ∈ tiL.toFinset, t ∈ allLinesPG32 := by
          intro t ht
          have hm : t ∈ rem5 := by
            rw [← hsp_eq]; exact List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp ht)).1
          exact (hrem5_sub t hm).1
        have hnti_sub32 : ∀ t ∈ ntiL.toFinset, t ∈ allLinesPG32 := by
          intro t ht
          have hm : t ∈ rem5 := by
            rw [← hsp_eq]; exact List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp ht)).1
          exact (hrem5_sub t hm).1
        have h_lift_er1_card : ∀ t ∈ allLinesPG32, (((liftPlaneOfLine32 t).toFinset).erase 1).card = 6 :=
          fun _ ht => liftPlaneOfLine32_erase_one_card ht
        have hti_pw_disj : (tiL.toFinset : Set (Nat × Nat × Nat)).PairwiseDisjoint
            (fun t => ((liftPlaneOfLine32 t).toFinset).erase 1) := by
          intro t₁ ht₁ t₂ ht₂ hne
          rw [Finset.mem_coe] at ht₁ ht₂
          have hm₁ : t₁ ∈ rem5 := by
            rw [← hsp_eq]; exact List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp ht₁)).1
          have hm₂ : t₂ ∈ rem5 := by
            rw [← hsp_eq]; exact List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp ht₂)).1
          have hmd := hrem5_disj t₁ hm₁ t₂ hm₂ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro q hq₁ hq₂
          obtain ⟨hq_ne1, hq_l₁⟩ := Finset.mem_erase.mp hq₁
          have hq_l₂ := (Finset.mem_erase.mp hq₂).2
          rw [h_lift_mem_iff t₁ (hti_sub32 t₁ ht₁) q] at hq_l₁
          rw [h_lift_mem_iff t₂ (hti_sub32 t₂ ht₂) q] at hq_l₂
          rcases hq_l₁ with rfl | ⟨_, _, hs₁⟩
          · exact hq_ne1 rfl
          · rcases hq_l₂ with rfl | ⟨_, _, hs₂⟩
            · exact hq_ne1 rfl
            · have hnz₁ := tripleBitMask_and_shift_ne_zero t₁ (q >>> 1) hs₁
              have htb : ((tripleBitMask t₁ &&& tripleBitMask t₂)).testBit (q >>> 1) = false := by
                rw [hmd]; exact Nat.zero_testBit _
              have ht1_tb : (tripleBitMask t₁).testBit (q >>> 1) = true := by
                dsimp [tripleBitMask]
                rw [Nat.testBit_or, Nat.testBit_or]
                rcases hs₁ with h | h | h <;> rw [← h, one_shift_tb_self] <;> simp
              have ht2_tb : (tripleBitMask t₂).testBit (q >>> 1) = true := by
                dsimp [tripleBitMask]
                rw [Nat.testBit_or, Nat.testBit_or]
                rcases hs₂ with h | h | h <;> rw [← h, one_shift_tb_self] <;> simp
              rw [Nat.testBit_and, ht1_tb, ht2_tb] at htb
              cases htb
        have htiLift_card : tiLiftPts.card = 18 := by
          dsimp [tiLiftPts]
          rw [Finset.card_biUnion hti_pw_disj]
          have h6 : ∀ t ∈ tiL.toFinset, (((liftPlaneOfLine32 t).toFinset).erase 1).card = 6 :=
            fun t ht => h_lift_er1_card t (hti_sub32 t ht)
          rw [Finset.sum_congr rfl h6, Finset.sum_const, List.toFinset_card_of_nodup htiL_nd,
            hti3, smul_eq_mul]
        have hAF_er_sub : (focalBitSet 𝒦 F ψ₀).erase 1 ⊆ tiLiftPts := by
          intro q hq
          obtain ⟨B, hB_ib, hqB⟩ := Finset.mem_biUnion.mp (hAF0_cov hq)
          rcases (htOf5_spec B hB_ib).2.2 with ⟨hs0, _⟩ | ⟨_, _, hemp⟩
          · refine Finset.mem_biUnion.mpr ⟨tOf5 B hB_ib, ?_, ?_⟩
            · rw [List.mem_toFinset]
              dsimp [tiL]
              rw [List.mem_filter]
              have hm : tOf5 B hB_ib ∈ sp := by
                rw [← List.mem_toFinset, hsp_eq]
                exact Finset.mem_image.mpr ⟨⟨B, hB_ib⟩, Finset.mem_attach _ _, rfl⟩
              rcases h : tOf5 B hB_ib with ⟨a, b, c⟩
              rw [h] at hm hs0
              exact ⟨hm, beq_iff_eq.mpr hs0⟩
            · rw [← (htOf5_spec B hB_ib).2.1]
              exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hq).1, hqB⟩
          · have hm : q ∈ (focalBitSet 𝒦 F ψ₀).erase 1 ∩ bitSet ψ₀ B :=
              Finset.mem_inter.mpr ⟨hq, hqB⟩
            rw [hemp] at hm; simp at hm
        have hAF_er_eq : (focalBitSet 𝒦 F ψ₀).erase 1 = tiLiftPts := by
          apply Finset.eq_of_subset_of_card_le hAF_er_sub
          have hc := Finset.card_erase_of_mem h1_in_AF0
          omega
        -- Extract the witness `u ∈ ntiPts` and the `≥ 3` points `vs` in `tiPts`!
        let ntiPts := ntiL.flatMap (fun x => [x.1, x.2.1, x.2.2])
        let tiPts := tiL.flatMap (fun x => [x.1, x.2.1, x.2.2])
        rw [List.any_eq_true] at hany_u
        obtain ⟨u, hu_nti, hvs3_d⟩ := hany_u
        rw [decide_eq_true_eq] at hvs3_d
        let vs := tiPts.filter (fun v => sympBit4 u v == 0 && !tiPts.contains (u ^^^ v))
        -- Show `tiPts.Nodup` so `vs.Nodup`!
        have htiPts_nd : tiPts.Nodup := by
          dsimp [tiPts]
          rw [List.nodup_flatMap]
          refine ⟨fun t ht => ?_, ?_⟩
          · have ht32 : t ∈ allLinesPG32 := hti_sub32 t (List.mem_toFinset.mpr ht)
            have hnd := (allLinesPG32_entry_bounds ht32).2.2.2.2.2.2.1
            rcases t with ⟨a, b, c⟩
            exact hnd
          · refine List.Pairwise.imp_of_mem ?_ htiL_nd
            intro t₁ t₂ ht₁ ht₂ hne
            rw [Function.onFun, List.disjoint_left]
            intro w hw₁ hw₂
            have hm₁ : t₁ ∈ rem5 := by
              rw [← hsp_eq]; exact List.mem_toFinset.mpr (List.mem_filter.mp ht₁).1
            have hm₂ : t₂ ∈ rem5 := by
              rw [← hsp_eq]; exact List.mem_toFinset.mpr (List.mem_filter.mp ht₂).1
            have hmd := hrem5_disj t₁ hm₁ t₂ hm₂ hne
            have hs₁ : w = t₁.1 ∨ w = t₁.2.1 ∨ w = t₁.2.2 := by
              rcases t₁ with ⟨a, b, c⟩; simpa using hw₁
            have hs₂ : w = t₂.1 ∨ w = t₂.2.1 ∨ w = t₂.2.2 := by
              rcases t₂ with ⟨a, b, c⟩; simpa using hw₂
            have htb : (tripleBitMask t₁ &&& tripleBitMask t₂).testBit w = false := by
              rw [hmd]; exact Nat.zero_testBit w
            have h1 : (tripleBitMask t₁).testBit w = true := by
              dsimp [tripleBitMask]; rw [Nat.testBit_or, Nat.testBit_or]
              rcases hs₁ with rfl | rfl | rfl <;> rw [one_shift_tb_self] <;> simp
            have h2 : (tripleBitMask t₂).testBit w = true := by
              dsimp [tripleBitMask]; rw [Nat.testBit_or, Nat.testBit_or]
              rcases hs₂ with rfl | rfl | rfl <;> rw [one_shift_tb_self] <;> simp
            rw [Nat.testBit_and, h1, h2] at htb
            cases htb
        have hvs_nd : vs.Nodup := List.Nodup.filter _ htiPts_nd
        -- `u ∈ ntiPts` has `1 ≤ u ≤ 15` and `u ∉ tiPts`!
        obtain ⟨t_u, ht_u_nti, hu_in_tu⟩ := List.mem_flatMap.mp hu_nti
        have ht_u_32 : t_u ∈ allLinesPG32 := hnti_sub32 t_u (List.mem_toFinset.mpr ht_u_nti)
        have hu_range : 1 ≤ u ∧ u ≤ 15 := by
          have hb := allLinesPG32_entry_bounds ht_u_32
          rcases t_u with ⟨a, b, c⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hu_in_tu
          rcases hu_in_tu with rfl | rfl | rfl
          · exact ⟨hb.1, hb.2.1⟩
          · exact ⟨hb.2.2.1, hb.2.2.2.1⟩
          · exact ⟨hb.2.2.2.2.1, hb.2.2.2.2.2.1⟩
        have hu_not_tiPts : u ∉ tiPts := by
          intro hu_ti
          obtain ⟨t_v, ht_v_ti, hu_in_tv⟩ := List.mem_flatMap.mp hu_ti
          have hne_tv : t_u ≠ t_v := by
            intro heq
            subst heq
            have hs1 := beq_iff_eq.mp (List.mem_filter.mp ht_u_nti).2
            have hs0 := (List.mem_filter.mp ht_v_ti).2
            rw [hs1] at hs0; cases hs0
          have hm₁ : t_u ∈ rem5 := by
            rw [← hsp_eq]; exact List.mem_toFinset.mpr (List.mem_filter.mp ht_u_nti).1
          have hm₂ : t_v ∈ rem5 := by
            rw [← hsp_eq]; exact List.mem_toFinset.mpr (List.mem_filter.mp ht_v_ti).1
          have hmd := hrem5_disj t_u hm₁ t_v hm₂ hne_tv
          have hs₁ : u = t_u.1 ∨ u = t_u.2.1 ∨ u = t_u.2.2 := by
            rcases t_u with ⟨a, b, c⟩; simpa using hu_in_tu
          have hs₂ : u = t_v.1 ∨ u = t_v.2.1 ∨ u = t_v.2.2 := by
            rcases t_v with ⟨a, b, c⟩; simpa using hu_in_tv
          have htb : (tripleBitMask t_u &&& tripleBitMask t_v).testBit u = false := by
            rw [hmd]; exact Nat.zero_testBit u
          have h1 : (tripleBitMask t_u).testBit u = true := by
            dsimp [tripleBitMask]; rw [Nat.testBit_or, Nat.testBit_or]
            rcases hs₁ with rfl | rfl | rfl <;> rw [one_shift_tb_self] <;> simp
          have h2 : (tripleBitMask t_v).testBit u = true := by
            dsimp [tripleBitMask]; rw [Nat.testBit_or, Nat.testBit_or]
            rcases hs₂ with rfl | rfl | rfl <;> rw [one_shift_tb_self] <;> simp
          rw [Nat.testBit_and, h1, h2] at htb
          cases htb
        -- Consider `p := 2 * u` (`2 ≤ p ≤ 30`): `ofBit ψ₀ p` lies on `1` inner block, hence `4` outer blocks!
        let p := 2 * u
        have hp_icc : p ∈ Finset.Icc 1 31 := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hp_ne_r : ofBit ψ₀ p ≠ (r : H) := by
          rw [← ofBit_one ψ₀ hψ₀r]
          intro heq
          have := ofBit_inj ψ₀ (by omega) (by decide) heq
          omega
        obtain ⟨Bu, ⟨hBu_ib, hpBu⟩, hBu_uniq⟩ :=
          betaFlat_exists_unique_innerBlock 𝒦 hr_is_focus (ofBit_mem_F ψ₀ p)
            (ofBit_ne_zero ψ₀ hp_icc) hp_ne_r
        have hOB_p_card : ((outerBlocks 𝒦 F).filter (fun B => ofBit ψ₀ p ∈ B)).card = 4 := by
          have htot : (𝒦.blocks.filter (fun B => ofBit ψ₀ p ∈ B)).card = 5 :=
            𝒦.five_blocks_through_point _ (ofBit_ne_zero ψ₀ hp_icc)
          have hIB_p_eq : (IB.filter (fun B => ofBit ψ₀ p ∈ B)) = {Bu} := by
            ext B
            simp only [Finset.mem_filter, Finset.mem_singleton]
            exact ⟨fun h => hBu_uniq B h, fun h => h ▸ ⟨hBu_ib, hpBu⟩⟩
          have hun : (IB.filter (fun B => ofBit ψ₀ p ∈ B)) ∪
              ((outerBlocks 𝒦 F).filter (fun B => ofBit ψ₀ p ∈ B)) =
              (𝒦.blocks.filter (fun B => ofBit ψ₀ p ∈ B)) := by
            ext B
            simp only [IB, innerBlocks, outerBlocks, Finset.mem_union, Finset.mem_filter]
            tauto
          have hdisj_io : Disjoint (IB.filter (fun B => ofBit ψ₀ p ∈ B))
              ((outerBlocks 𝒦 F).filter (fun B => ofBit ψ₀ p ∈ B)) :=
            Finset.disjoint_left.mpr (fun _ h1 h2 =>
              (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
                (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2)
          have hu_c := Finset.card_union_of_disjoint hdisj_io
          rw [hun, htot, hIB_p_eq, Finset.card_singleton] at hu_c
          omega
        -- Build the `≥ 6`-element set `candQ` of focal points `{2*v, (2*v) ^^^ 1 | v ∈ vs}`!
        let candQ : Finset Nat :=
          vs.toFinset.biUnion (fun v => ({2 * v, (2 * v) ^^^ 1} : Finset Nat))
        have hvs_range : ∀ v ∈ vs.toFinset, 1 ≤ v ∧ v ≤ 15 := by
          intro v hv
          have hv_ti : v ∈ tiPts := (List.mem_filter.mp (List.mem_toFinset.mp hv)).1
          obtain ⟨tv, htv_ti, hv_in_tv⟩ := List.mem_flatMap.mp hv_ti
          have htv32 := hti_sub32 tv (List.mem_toFinset.mpr htv_ti)
          have hb := allLinesPG32_entry_bounds htv32
          rcases tv with ⟨a, b, c⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv_in_tv
          rcases hv_in_tv with rfl | rfl | rfl
          · exact ⟨hb.1, hb.2.1⟩
          · exact ⟨hb.2.2.1, hb.2.2.2.1⟩
          · exact ⟨hb.2.2.2.2.1, hb.2.2.2.2.2.1⟩
        have h_pair_sh : ∀ v : Nat, 1 ≤ v → v ≤ 15 →
            (2 * v) ≠ ((2 * v) ^^^ 1) ∧
            2 ≤ 2 * v ∧ 2 * v ≤ 31 ∧ (2 * v) >>> 1 = v ∧
            2 ≤ ((2 * v) ^^^ 1) ∧ ((2 * v) ^^^ 1) ≤ 31 ∧ ((2 * v) ^^^ 1) >>> 1 = v :=
          fun _ hv1 hv15 => pair_two_mul_shift_props hv1 hv15
        have hcandQ_card : 6 ≤ candQ.card := by
          have hpw : (vs.toFinset : Set Nat).PairwiseDisjoint
              (fun v => ({2 * v, (2 * v) ^^^ 1} : Finset Nat)) := by
            intro v₁ hv₁ v₂ hv₂ hne
            rw [Finset.mem_coe] at hv₁ hv₂
            obtain ⟨hv₁_1, hv₁_15⟩ := hvs_range v₁ hv₁
            obtain ⟨hv₂_1, hv₂_15⟩ := hvs_range v₂ hv₂
            have hs₁ := h_pair_sh v₁ hv₁_1 hv₁_15
            have hs₂ := h_pair_sh v₂ hv₂_1 hv₂_15
            rw [Function.onFun, Finset.disjoint_left]
            intro q hq₁ hq₂
            have h1 : q >>> 1 = v₁ := by
              rcases Finset.mem_insert.mp hq₁ with rfl | hq
              · exact hs₁.2.2.2.1
              · rw [Finset.mem_singleton.mp hq]; exact hs₁.2.2.2.2.2.2
            have h2 : q >>> 1 = v₂ := by
              rcases Finset.mem_insert.mp hq₂ with rfl | hq
              · exact hs₂.2.2.2.1
              · rw [Finset.mem_singleton.mp hq]; exact hs₂.2.2.2.2.2.2
            exact hne (h1.symm.trans h2)
          dsimp [candQ]
          rw [Finset.card_biUnion hpw]
          have h2 : ∀ v ∈ vs.toFinset, ({2 * v, (2 * v) ^^^ 1} : Finset Nat).card = 2 := by
            intro v hv
            obtain ⟨hv1, hv15⟩ := hvs_range v hv
            exact Finset.card_pair (h_pair_sh v hv1 hv15).1
          rw [Finset.sum_congr rfl h2, Finset.sum_const, List.toFinset_card_of_nodup hvs_nd,
            smul_eq_mul]
          change 3 ≤ vs.length at hvs3_d
          omega
        -- Map each `q ∈ candQ` to an outer block `B_q` through `ofBit ψ₀ p` and `ofBit ψ₀ q`,
        -- and show `q ↦ B_q` is injective (`6 ≤ 4`, contradiction)!
        have hcandQ_prop : ∀ q ∈ candQ,
            q ∈ focalBitSet 𝒦 F ψ₀ ∧
            (q >>> 1) ∈ vs.toFinset ∧
            ∃ B ∈ (outerBlocks 𝒦 F).filter (fun B => ofBit ψ₀ p ∈ B), q ∈ bitSet ψ₀ B := by
          intro q hq
          obtain ⟨v, hv_vs, hqv⟩ := Finset.mem_biUnion.mp hq
          obtain ⟨hv1, hv15⟩ := hvs_range v hv_vs
          have hsh := h_pair_sh v hv1 hv15
          have hq_bounds : 2 ≤ q ∧ q ≤ 31 ∧ q >>> 1 = v := by
            rcases Finset.mem_insert.mp hqv with rfl | hq'
            · exact ⟨hsh.2.1, hsh.2.2.1, hsh.2.2.2.1⟩
            · rw [Finset.mem_singleton.mp hq']
              exact ⟨hsh.2.2.2.2.1, hsh.2.2.2.2.2.1, hsh.2.2.2.2.2.2⟩
          have hv_flt := List.mem_filter.mp (List.mem_toFinset.mp hv_vs)
          obtain ⟨tv, htv_ti, hv_in_tv⟩ := List.mem_flatMap.mp hv_flt.1
          have hq_tiLift : q ∈ tiLiftPts := by
            refine Finset.mem_biUnion.mpr ⟨tv, List.mem_toFinset.mpr htv_ti, ?_⟩
            refine Finset.mem_erase.mpr ⟨by omega, ?_⟩
            rw [h_lift_mem_iff tv (hti_sub32 tv (List.mem_toFinset.mpr htv_ti)) q]
            refine Or.inr ⟨hq_bounds.1, hq_bounds.2.1, ?_⟩
            rw [hq_bounds.2.2]
            rcases tv with ⟨a, b, c⟩; simpa using hv_in_tv
          rw [← hAF_er_eq] at hq_tiLift
          have hqA : q ∈ focalBitSet 𝒦 F ψ₀ := Finset.mem_of_mem_erase hq_tiLift
          have hqFoc : ofBit ψ₀ q ∈ focalPoints 𝒦 := (Finset.mem_filter.mp hqA).2
          have hsymp_qp : sympBit5 q p = 0 := by
            have hs_uv : sympBit4 u v = 0 := by
              have hb := hv_flt.2
              simp only [Bool.and_eq_true, beq_iff_eq] at hb
              exact hb.1
            have hsym_comm := sympBit4_comm_fin16
            change sympBit4 (q >>> 1) (p >>> 1) = 0
            have hp_sh : p >>> 1 = u := by dsimp [p]; omega
            rw [hq_bounds.2.2, hp_sh,
              hsym_comm ⟨v, by omega⟩ ⟨u, by omega⟩]
            exact hs_uv
          have hp_in_Gq : ofBit ψ₀ p ∈ betaFlatOfFocus 𝒦 hqFoc :=
            (focalBitSet_orth_iff 𝒦 (fun _ h => Submodule.subset_span h) ωF horth ψ₀ hψ₀ω hqFoc (by omega) (by omega)).mpr hsymp_qp
          rw [mem_betaFlatOfFocus_iff 𝒦 hqFoc (ofBit_ne_zero ψ₀ hp_icc)] at hp_in_Gq
          have hp_ne_q : ofBit ψ₀ p ≠ ofBit ψ₀ q := by
            intro heq
            have hpq := ofBit_inj ψ₀ (by omega) (by omega) heq
            have hp_sh : p >>> 1 = u := by dsimp [p]; omega
            rw [hpq, hq_bounds.2.2] at hp_sh
            exact hu_not_tiPts (hp_sh ▸ hv_flt.1)
          rcases hp_in_Gq with heq | ⟨B, hBk, hqB, hpB⟩
          · exact absurd heq hp_ne_q
          · have hB_not_F : ¬ B ≤ F := by
              intro hBF
              have hBeq : B = Bu := hBu_uniq B ⟨Finset.mem_filter.mpr ⟨hBk, hBF⟩, hpB⟩
              rw [hBeq] at hqB
              -- `Bu` has quotient line `tOf5 Bu hBu_ib` containing `p >>> 1 = u`, which cannot be in `tiL`
              -- and cannot contain `q >>> 1 = v ∈ tiPts`!
              have hp_bs : p ∈ bitSet ψ₀ Bu := Finset.mem_filter.mpr ⟨hp_icc, hpBu⟩
              have hq_bs : q ∈ bitSet ψ₀ Bu :=
                Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hq_bounds.2.1⟩, hqB⟩
              rw [(htOf5_spec Bu hBu_ib).2.1, h_lift_mem_iff _ (htOf5_spec Bu hBu_ib).1 p] at hp_bs
              rw [(htOf5_spec Bu hBu_ib).2.1, h_lift_mem_iff _ (htOf5_spec Bu hBu_ib).1 q] at hq_bs
              have hp_sh : p >>> 1 = u := by dsimp [p]; omega
              have hu_in_tBu : u = (tOf5 Bu hBu_ib).1 ∨ u = (tOf5 Bu hBu_ib).2.1 ∨
                  u = (tOf5 Bu hBu_ib).2.2 := by
                rcases hp_bs with hp1 | ⟨_, _, hs⟩
                · omega
                · rwa [hp_sh] at hs
              have hv_in_tBu : v = (tOf5 Bu hBu_ib).1 ∨ v = (tOf5 Bu hBu_ib).2.1 ∨
                  v = (tOf5 Bu hBu_ib).2.2 := by
                rcases hq_bs with hq1 | ⟨_, _, hs⟩
                · omega
                · rwa [hq_bounds.2.2] at hs
              have hmem_sp : tOf5 Bu hBu_ib ∈ sp := by
                rw [← List.mem_toFinset, hsp_eq]
                exact Finset.mem_image.mpr ⟨⟨Bu, hBu_ib⟩, Finset.mem_attach _ _, rfl⟩
              rcases hsymp4_lt2 _ (htOf5_spec Bu hBu_ib).1 with hs0 | hs1
              · have hm_ti : tOf5 Bu hBu_ib ∈ tiL := by
                  dsimp [tiL]; rw [List.mem_filter]
                  rcases h : tOf5 Bu hBu_ib with ⟨a, b, c⟩
                  rw [h] at hmem_sp hs0
                  exact ⟨hmem_sp, beq_iff_eq.mpr hs0⟩
                apply hu_not_tiPts
                dsimp [tiPts]; rw [List.mem_flatMap]
                refine ⟨tOf5 Bu hBu_ib, hm_ti, ?_⟩
                rcases h : tOf5 Bu hBu_ib with ⟨a, b, c⟩
                rw [h] at hu_in_tBu
                simpa using hu_in_tBu
              · -- `tOf5 Bu hBu_ib` has `sympBit4 = 1`, i.e. non-TI, so `(AF₀.erase 1) ∩ bitSet Bu = ∅`!
                rcases (htOf5_spec Bu hBu_ib).2.2 with ⟨hs0, _⟩ | ⟨_, _, hemp⟩
                · rw [hs0] at hs1; cases hs1
                · have hm : q ∈ (focalBitSet 𝒦 F ψ₀).erase 1 ∩ bitSet ψ₀ Bu :=
                    Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨by omega, hqA⟩,
                      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hq_bounds.2.1⟩, hqB⟩⟩
                  rw [hemp] at hm; simp at hm
            exact ⟨hqA, hq_bounds.2.2 ▸ hv_vs, B,
              Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hBk, hB_not_F⟩, hpB⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hq_bounds.2.1⟩, hqB⟩⟩
        let BofQ : ∀ q ∈ candQ, Submodule (ZMod 2) H := fun q hq =>
          Classical.choose (hcandQ_prop q hq).2.2
        have hBofQ_spec : ∀ q (hq : q ∈ candQ),
            BofQ q hq ∈ (outerBlocks 𝒦 F).filter (fun B => ofBit ψ₀ p ∈ B) ∧
            q ∈ bitSet ψ₀ (BofQ q hq) :=
          fun q hq => Classical.choose_spec (hcandQ_prop q hq).2.2
        have h6_le_4 : candQ.card ≤ ((outerBlocks 𝒦 F).filter (fun B => ofBit ψ₀ p ∈ B)).card := by
          apply Finset.card_le_card_of_injOn (fun q => if hq : q ∈ candQ then BofQ q hq else ⊥)
          · intro q hq
            rw [Finset.mem_coe] at hq
            simp only [hq, ↓reduceDIte]
            exact (hBofQ_spec q hq).1
          · intro q₁ hq₁ q₂ hq₂ heq
            rw [Finset.mem_coe] at hq₁ hq₂
            simp only [hq₁, hq₂, ↓reduceDIte] at heq
            let B := BofQ q₁ hq₁
            have hB_ob : B ∈ outerBlocks 𝒦 F := (Finset.mem_filter.mp (hBofQ_spec q₁ hq₁).1).1
            have hp_bs : p ∈ bitSet ψ₀ B :=
              Finset.mem_filter.mpr ⟨hp_icc, (Finset.mem_filter.mp (hBofQ_spec q₁ hq₁).1).2⟩
            have hq₁_bs : q₁ ∈ bitSet ψ₀ B := (hBofQ_spec q₁ hq₁).2
            have hq₂_bs : q₂ ∈ bitSet ψ₀ B := by
              change q₂ ∈ bitSet ψ₀ (BofQ q₁ hq₁); rw [heq]; exact (hBofQ_spec q₂ hq₂).2
            have hB_bs_card : (bitSet ψ₀ B).card = 3 := by
              obtain ⟨hBk, hnot⟩ := Finset.mem_filter.mp hB_ob
              rw [card_bitSet ψ₀ B, outerBlock_inf_finrank_eq_two 𝒦 hF5 hBk hnot]; rfl
            have hp_ne_q₁ : p ≠ q₁ := by
              intro h; subst h
              have hp_sh : p >>> 1 = u := by dsimp [p]; omega
              have hv_mem := (hcandQ_prop p hq₁).2.1
              rw [hp_sh] at hv_mem
              exact hu_not_tiPts (List.mem_filter.mp (List.mem_toFinset.mp hv_mem)).1
            have hpq₁_bs : (p ^^^ q₁) ∈ bitSet ψ₀ B := bitSet_xor_closed ψ₀ hp_bs hq₁_bs hp_ne_q₁
            have hpq₁_ne_p : (p ^^^ q₁) ≠ p := by
              intro h
              have hc := nat_xor_cancel_left p q₁; rw [h, nat_xor_self] at hc
              have hq1_lo := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq₁_bs).1).1
              omega
            have hpq₁_ne_q₁ : (p ^^^ q₁) ≠ q₁ := by
              intro h
              have hc := nat_xor_cancel_right p q₁; rw [h, nat_xor_self] at hc
              have hp_lo := (Finset.mem_Icc.mp hp_icc).1
              omega
            have h3_eq : ({p, q₁, p ^^^ q₁} : Finset Nat) = bitSet ψ₀ B := by
              apply Finset.eq_of_subset_of_card_le
              · intro z hz
                simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl | rfl <;> assumption
              · rw [hB_bs_card, Finset.card_insert_of_notMem (by simp [hp_ne_q₁, hpq₁_ne_p.symm]),
                  Finset.card_pair hpq₁_ne_q₁.symm]
            rw [← h3_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hq₂_bs
            rcases hq₂_bs with rfl | rfl | h_xor
            · exfalso
              have hp_sh : p >>> 1 = u := by dsimp [p]; omega
              have hv_mem := (hcandQ_prop p hq₂).2.1
              rw [hp_sh] at hv_mem
              exact hu_not_tiPts (List.mem_filter.mp (List.mem_toFinset.mp hv_mem)).1
            · rfl
            · exfalso
              have hv₁_vs : (q₁ >>> 1) ∈ vs.toFinset := (hcandQ_prop q₁ hq₁).2.1
              have hv₂_vs : (q₂ >>> 1) ∈ vs.toFinset := (hcandQ_prop q₂ hq₂).2.1
              have hv₁_flt := List.mem_filter.mp (List.mem_toFinset.mp hv₁_vs)
              have hsh_xor : ((p ^^^ q₁) >>> 1) = (u ^^^ (q₁ >>> 1)) := by
                have hp_sh : p >>> 1 = u := by dsimp [p]; omega
                rw [← hp_sh, Nat.shiftRight_xor_distrib]
              rw [h_xor, hsh_xor] at hv₂_vs
              have hv₂_ti : (u ^^^ (q₁ >>> 1)) ∈ tiPts :=
                (List.mem_filter.mp (List.mem_toFinset.mp hv₂_vs)).1
              have hb := hv₁_flt.2
              simp only [Bool.and_eq_true, Bool.not_eq_true'] at hb
              rw [List.contains_iff_mem.mpr hv₂_ti] at hb
              cases hb.2
        omega
    -- All `5` blocks of `IB` are TI! Take `4` of them and map onto `canonicalW2Spread.take 4`,
    -- and the 5th is forced to `(7, 9, 14)` by `fifth_disjoint_spread_line_bool`!
    obtain ⟨B₅, hB₅_ib⟩ := Finset.card_pos.mp (by omega : 0 < IB.card)
    let IB₄ := IB.erase B₅
    have hIB₄_card : IB₄.card = 4 := by rw [Finset.card_erase_of_mem hB₅_ib, hIB5]
    let rem4 : Finset (Nat × Nat × Nat) :=
      IB₄.attach.image (fun ⟨B, hB⟩ => tOf5 B (Finset.mem_of_mem_erase hB))
    have hrem4_card : rem4.card = 4 := by
      rw [Finset.card_image_of_injective _ (fun x₁ x₂ h => by
        have heq := h_tOf5_inj ⟨x₁.1, Finset.mem_of_mem_erase x₁.2⟩
          ⟨x₂.1, Finset.mem_of_mem_erase x₂.2⟩ h
        exact Subtype.ext (congrArg (fun z : {B // B ∈ IB} => z.1) heq)), Finset.card_attach, hIB₄_card]
    have hrem4_sub : rem4 ⊆ allTILinesW2.toFinset := by
      intro t ht
      obtain ⟨⟨B, hB⟩, _, rfl⟩ := Finset.mem_image.mp ht
      exact List.mem_toFinset.mpr (hall5_TI B (Finset.mem_of_mem_erase hB))
    have hrem4_sub5 : rem4 ⊆ rem5 := by
      intro t ht
      obtain ⟨⟨B, hB⟩, _, rfl⟩ := Finset.mem_image.mp ht
      exact Finset.mem_image.mpr ⟨⟨B, Finset.mem_of_mem_erase hB⟩, Finset.mem_attach _ _, rfl⟩
    obtain ⟨g4, hg4_mem, hg4_map⟩ := checkAllFourDisjointTI_sound
      allTILinesW2 4 0 [] rem4 allTILinesW2_nodup hrem4_sub hrem4_card
      (fun _ _ => Nat.zero_and _)
      (fun t₁ ht₁ t₂ ht₂ hne => hrem5_disj t₁ (hrem4_sub5 ht₁) t₂ (hrem4_sub5 ht₂) hne)
      w2FourDisjointTIMapToCanonical
    have hlift_row := List.all_eq_true.mp liftSp4To32_valid_and_quotient_bool g4 hg4_mem
    simp only [Bool.and_eq_true] at hlift_row
    obtain ⟨hg32_valid, hg32_quot⟩ := hlift_row
    let g32 := liftSp4To32 g4
    let ψ₁ := ψ₀.trans (equivOfBit32 hg32_valid)
    obtain ⟨hψ₁r, hψ₁ω, _, hψ₁_bs, hψ₁_foc⟩ :=
      transport_bit32Aut 𝒦 ωF ψ₀ hψ₀r hψ₀ω hg32_valid
    have h_lift_img : ∀ t ∈ allLinesPG32,
        ((liftPlaneOfLine32 t).toFinset).image (fun p => g32.getD p 0) =
          (liftPlaneOfLine32 (sortedTriple (g4.getD t.1 0) (g4.getD t.2.1 0) (g4.getD t.2.2 0))).toFinset :=
      fun _ ht => liftPlaneOfLine32_image_liftSp4 hg32_valid hg32_quot ht
    have hIB₄_img1 : IB₄.image (bitSet ψ₁) =
        (((canonicalW2Spread.take 4).map liftPlaneOfLine32).map List.toFinset).toFinset := by
      apply Finset.eq_of_subset_of_card_le
      · intro S hS
        obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hS
        have hB_ib := Finset.mem_of_mem_erase hB
        rw [hψ₁_bs B, (htOf5_spec B hB_ib).2.1, h_lift_img _ (htOf5_spec B hB_ib).1]
        have hin4 := hg4_map (tOf5 B hB_ib)
          (Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨⟨B, hB⟩, Finset.mem_attach _ _, rfl⟩)))
        rw [List.mem_toFinset, List.mem_map]
        exact ⟨_, List.mem_map.mpr ⟨_, hin4, rfl⟩, rfl⟩
      · have hc4 : (IB₄.image (bitSet ψ₁)).card = 4 := by
          rw [Finset.card_image_iff.mpr (fun B₁ hB₁ B₂ hB₂ h =>
            h_ib_bitSet_inj ψ₁ (Finset.mem_of_mem_erase hB₁) (Finset.mem_of_mem_erase hB₂) h),
            hIB₄_card]
        refine (List.toFinset_card_le _).trans ?_
        have hlen4 : (((canonicalW2Spread.take 4).map liftPlaneOfLine32).map List.toFinset).length = 4 := rfl
        omega
    -- The 5th block `B₅` contains `1` under `ψ₁`, so `h_r_plane_info` yields `t₅' ∈ allLinesPG32`!
    have hg1_eq : g32.getD 1 0 = 1 := by
      unfold validBit32Aut at hg32_valid
      simp only [Bool.and_eq_true, beq_iff_eq] at hg32_valid
      exact hg32_valid.1.1.2
    have h1_B₅1 : 1 ∈ bitSet ψ₁ B₅ := by
      rw [hψ₁_bs B₅, ← hg1_eq]
      exact Finset.mem_image_of_mem _ (h1_in_all_IB B₅ hB₅_ib)
    obtain ⟨t₅', ht₅'_32, hB₅_bs1, _⟩ := h_r_plane_info ψ₁ hψ₁ω hB₅_ib h1_B₅1
    have ht₅'_disj4 : ((canonicalW2Spread.take 4).all (fun s =>
        (tripleBitMask t₅' &&& tripleBitMask s) == 0)) = true := by
      rw [List.all_eq_true]
      intro s hs
      rw [beq_iff_eq]
      have hs_in : (liftPlaneOfLine32 s).toFinset ∈ IB₄.image (bitSet ψ₁) := by
        rw [hIB₄_img1, List.mem_toFinset, List.mem_map]
        exact ⟨_, List.mem_map.mpr ⟨s, hs, rfl⟩, rfl⟩
      obtain ⟨B, hB₄, hs_eq⟩ := Finset.mem_image.mp hs_in
      have hB_ne : B₅ ≠ B := (Finset.mem_erase.mp hB₄).1.symm
      have hinter1 := h_ib_inter_one ψ₁ hB₅_ib (Finset.mem_of_mem_erase hB₄) hB_ne
      rw [hB₅_bs1, hs_eq] at hinter1
      exact h_mask_disj_of_lift_inter_one ht₅'_32 (mem_allLinesPG32_of_mem_take4 hs) hinter1
    have ht₅'_eq : t₅' = (7, 9, 14) := by
      have hf := List.all_eq_true.mp fifth_disjoint_spread_line_bool t₅' ht₅'_32
      simp only [ht₅'_disj4, ↓reduceIte, beq_iff_eq] at hf
      exact hf
    refine ⟨ωF, r, ψ₁, hr0, hrad, horth, hψ₁r, hψ₁ω, Or.inr ⟨?_, ?_⟩⟩
    · have hIB_union : insert B₅ IB₄ = IB := Finset.insert_erase hB₅_ib
      change IB.image (bitSet ψ₁) = _
      rw [← hIB_union, Finset.image_insert, hIB₄_img1, hB₅_bs1, ht₅'_eq]
      have h5_set :
          insert (liftPlaneOfLine32 (7, 9, 14)).toFinset
            (((canonicalW2Spread.take 4).map liftPlaneOfLine32).map List.toFinset).toFinset =
          (canonicalM5InnerPlanes.map List.toFinset).toFinset := by decide
      exact h5_set
    · rw [hψ₁_foc]
      have hg1 : g32.getD 1 0 = 1 := by
        unfold validBit32Aut at hg32_valid
        simp only [Bool.and_eq_true, beq_iff_eq] at hg32_valid
        exact hg32_valid.1.1.2
      rw [← hg1]
      exact Finset.mem_image_of_mem _ h1_in_AF0


/-! ## Section 3: Unified Primal Shadow-Defect Double Counting and Non-Spanning `45` / `18` Bounds -/

private lemma and_one_testBit_zero (k : Nat) :
    (((k &&& 1) != 0) = k.testBit 0) ∧ (((k &&& 1) == 0) = !k.testBit 0) := by
  have hlt : (k &&& 1) < 2 ^ 1 := Nat.and_lt_two_pow k (by decide)
  have htb : (k &&& 1).testBit 0 = k.testBit 0 := by
    rw [Nat.testBit_and]
    have h1 : (1 : Nat).testBit 0 = true := by decide
    rw [h1, Bool.and_true]
  rcases (by omega : (k &&& 1) = 0 ∨ (k &&& 1) = 1) with h0 | h1
  · rw [h0] at htb ⊢; rw [← htb]; decide
  · rw [h1] at htb ⊢; rw [← htb]; decide

private lemma shift_and_one_eq_testBit (m p : Nat) :
    (((m >>> p) &&& 1) != 0) = m.testBit p ∧
    (((m >>> p) &&& 1) == 0) = !m.testBit p := by
  obtain ⟨h1, h2⟩ := and_one_testBit_zero (m >>> p)
  have hsh : (m >>> p).testBit 0 = m.testBit p := by
    rw [Nat.testBit_shiftRight, Nat.add_zero]
  rw [hsh] at h1 h2
  exact ⟨h1, h2⟩

private lemma sympBit5_self_zero {z : Nat} (hz : z < 32) : sympBit5 z z = 0 := by
  have hb : ∀ k : Fin 32, sympBit5 k.val k.val = 0 := by decide
  exact hb ⟨z, hz⟩

private lemma sympBit5_comm_lt32 {z₁ z₂ : Nat} (h1 : z₁ < 32) (h2 : z₂ < 32) :
    sympBit5 z₁ z₂ = sympBit5 z₂ z₁ :=
  sympBit4_comm_fin16 ⟨z₁ >>> 1, by omega⟩ ⟨z₂ >>> 1, by omega⟩

private lemma xor_one_ne_self (x : Nat) : (x ^^^ 1) ≠ x := by
  intro h
  have hc := nat_xor_cancel_left x 1
  rw [h, nat_xor_self] at hc
  cases hc

private lemma nodup_map_injOn {α β : Type*} (f : α → β) :
    ∀ {l : List α}, (l.map f).Nodup → ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y
  | [], _, _, hx, _, _, _ => by cases hx
  | a :: as, hnd, x, hx, y, hy, hfeq => by
      rw [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.mp hx with rfl | hxs <;>
        rcases List.mem_cons.mp hy with rfl | hys
      · rfl
      · exact absurd (hfeq ▸ List.mem_map_of_mem (f := f) hys) hnd.1
      · exact absurd (hfeq.symm ▸ List.mem_map_of_mem (f := f) hxs) hnd.1
      · exact nodup_map_injOn f hnd.2 x hxs y hys hfeq

private lemma caseB_fiber_arith_check :
    ((List.range 6).all (fun d =>
      (List.range 2).all (fun dr =>
        (List.range 6).all (fun dnti =>
          !(Nat.ble (dr + dnti) d && Nat.ble 3 d && Nat.ble d 5 &&
            ((d != 5) || (dr == 1))) ||
          Nat.ble
            (16 - (4 * (d - dr - dnti) + 2 * dnti))
            ((if d == 3 then 4 else 0) +
             (if d == 5 then 0 else 4) * dr + 2 * dnti))))) = true := by decide

private lemma caseB_fiber_arith_bool
    (d dr dnti : Fin 6)
    (hdr : dr.val ≤ 1) (hsum : dr.val + dnti.val ≤ d.val)
    (hd3 : 3 ≤ d.val) (hd5 : d.val ≤ 5) (hd5_dr : d.val = 5 → dr.val = 1) :
    16 - (4 * (d.val - dr.val - dnti.val) + 2 * dnti.val) ≤
      (if d.val == 3 then 4 else 0) +
      (if d.val == 5 then 0 else 4) * dr.val + 2 * dnti.val := by
  have h1 := List.all_eq_true.mp caseB_fiber_arith_check d.val (List.mem_range.mpr d.isLt)
  have h2 := List.all_eq_true.mp h1 dr.val (List.mem_range.mpr (by omega))
  have h3 := List.all_eq_true.mp h2 dnti.val (List.mem_range.mpr dnti.isLt)
  have hpre : (Nat.ble (dr.val + dnti.val) d.val && Nat.ble 3 d.val && Nat.ble d.val 5 &&
      ((d.val != 5) || (dr.val == 1))) = true := by
    simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, bne_iff_ne, beq_iff_eq]
    refine ⟨⟨⟨hsum, hd3⟩, hd5⟩, ?_⟩
    by_cases h5 : d.val = 5
    · exact Or.inr (hd5_dr h5)
    · exact Or.inl h5
  rw [hpre] at h3
  simp only [Bool.not_true, Bool.false_or, Nat.ble_eq] at h3
  exact h3

private lemma caseC_fiber_arith_check :
    ((List.range 6).all (fun d1 =>
      (List.range 6).all (fun d2 =>
        (List.range 2).all (fun ru =>
          (List.range 3).all (fun aA =>
            (List.range 3).all (fun aB =>
              (List.range 3).all (fun bA =>
                (List.range 3).all (fun bB =>
                  !(Nat.ble 7 (d1 + d2) &&
                    Nat.ble (ru + aA + aB) d1 &&
                    Nat.ble (ru + bA + bB) d2 &&
                    Nat.ble (aA * bA + aB * bB) ((d1 - ru) * (d2 - ru))) ||
                  Nat.ble
                    ((32 + (4 * ru + ((d1 - ru) * (d2 - ru) -
                      (aA * bA + aB * bB)))) - (4 * d1 + 4 * d2))
                    (((40 + d1 * d2) - (6 * d1 + 6 * d2)) +
                      2 * (d1 - ru - (aA + aB)) +
                      2 * (d2 - ru - (bA + bB)) + 4 * ru))))))))) = true := by decide

private lemma caseC_fiber_arith_bool
    (d1 d2 : Fin 6) (ru : Fin 2) (aA aB bA bB : Fin 3)
    (hd7 : 7 ≤ d1.val + d2.val)
    (hle1 : ru.val + aA.val + aB.val ≤ d1.val)
    (hle2 : ru.val + bA.val + bB.val ≤ d2.val)
    (hprod : aA.val * bA.val + aB.val * bB.val ≤ (d1.val - ru.val) * (d2.val - ru.val)) :
    (32 + (4 * ru.val + ((d1.val - ru.val) * (d2.val - ru.val) -
        (aA.val * bA.val + aB.val * bB.val)))) - (4 * d1.val + 4 * d2.val) ≤
      ((40 + d1.val * d2.val) - (6 * d1.val + 6 * d2.val)) +
      2 * (d1.val - ru.val - (aA.val + aB.val)) +
      2 * (d2.val - ru.val - (bA.val + bB.val)) + 4 * ru.val := by
  have h1 := List.all_eq_true.mp caseC_fiber_arith_check d1.val (List.mem_range.mpr d1.isLt)
  have h2 := List.all_eq_true.mp h1 d2.val (List.mem_range.mpr d2.isLt)
  have h3 := List.all_eq_true.mp h2 ru.val (List.mem_range.mpr ru.isLt)
  have h4 := List.all_eq_true.mp h3 aA.val (List.mem_range.mpr aA.isLt)
  have h5 := List.all_eq_true.mp h4 aB.val (List.mem_range.mpr aB.isLt)
  have h6 := List.all_eq_true.mp h5 bA.val (List.mem_range.mpr bA.isLt)
  have h7 := List.all_eq_true.mp h6 bB.val (List.mem_range.mpr bB.isLt)
  have hpre : (Nat.ble 7 (d1.val + d2.val) &&
      Nat.ble (ru.val + aA.val + aB.val) d1.val &&
      Nat.ble (ru.val + bA.val + bB.val) d2.val &&
      Nat.ble (aA.val * bA.val + aB.val * bB.val) ((d1.val - ru.val) * (d2.val - ru.val))) = true := by
    simp only [Bool.and_eq_true, Nat.ble_eq]
    exact ⟨⟨⟨hd7, hle1⟩, hle2⟩, hprod⟩
  rw [hpre] at h7
  simp only [Bool.not_true, Bool.false_or, Nat.ble_eq] at h7
  exact h7

private lemma linePG42_bounds_check :
    (allLinesPG42.all (fun t =>
      Nat.ble 1 t.1 && Nat.ble (t.1 + 1) t.2.1 && Nat.ble (t.2.1 + 1) t.2.2 &&
      Nat.ble t.2.2 31 && (t.2.2 == (t.1 ^^^ t.2.1)))) = true := by decide

private lemma linePG42_bounds_and_xor {t : Nat × Nat × Nat} (ht : t ∈ allLinesPG42) :
    1 ≤ t.1 ∧ t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 ≤ 31 ∧ t.2.2 = (t.1 ^^^ t.2.1) := by
  have h := List.all_eq_true.mp linePG42_bounds_check t ht
  simp only [Bool.and_eq_true, Nat.ble_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
  exact ⟨h1, by omega, by omega, h4, h5⟩

private lemma linePG42_rad_check :
    (allLinesPG42.all (fun t =>
      !(t.1 == 1) ||
      (isT2TraceTI t.1 t.2.1 t.2.2 &&
       (t.2.2 == (t.2.1 ^^^ 1)) &&
       (t.2.1 == 2 * (t.2.1 >>> 1)) &&
       Nat.ble 1 (t.2.1 >>> 1) &&
       Nat.ble (t.2.1 >>> 1) 15 &&
       !isT2TraceLambda10 t.1 t.2.1 t.2.2 &&
       !isT2TraceL5 t.1 t.2.1 t.2.2))) = true := by decide

private lemma linePG42_rad_info {t : Nat × Nat × Nat} (ht : t ∈ allLinesPG42) (h1 : t.1 = 1) :
    isT2TraceTI t.1 t.2.1 t.2.2 = true ∧
    t.2.2 = (t.2.1 ^^^ 1) ∧ t.2.1 = 2 * (t.2.1 >>> 1) ∧
    1 ≤ (t.2.1 >>> 1) ∧ (t.2.1 >>> 1) ≤ 15 ∧
    isT2TraceLambda10 t.1 t.2.1 t.2.2 = false ∧
    isT2TraceL5 t.1 t.2.1 t.2.2 = false := by
  have h := List.all_eq_true.mp linePG42_rad_check t ht
  have h1_b : (t.1 == 1) = true := beq_iff_eq.mpr h1
  rw [h1_b] at h
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq,
    Nat.ble_eq, Bool.not_eq_true'] at h
  rcases h with ⟨⟨⟨⟨⟨⟨hti, h22⟩, h21⟩, hlo⟩, hhi⟩, hnlam⟩, hnl5⟩
  exact ⟨hti, h22, h21, hlo, hhi, hnlam, hnl5⟩

private lemma linePG42_nti_check :
    (allLinesPG42.all (fun t =>
      isT2TraceTI t.1 t.2.1 t.2.2 ||
      ((t.1 != 1) && (t.2.1 != 1) && (t.2.2 != 1) &&
       (sympBit5 t.1 t.2.1 == 1) && (sympBit5 t.1 t.2.2 == 1) && (sympBit5 t.2.1 t.2.2 == 1) &&
       !isT2TraceLambda10 t.1 t.2.1 t.2.2 && !isT2TraceL5 t.1 t.2.1 t.2.2 &&
       nonTILinesPG32.contains (projTriple t)))) = true := by decide

private lemma linePG42_nti_info {t : Nat × Nat × Nat} (ht : t ∈ allLinesPG42)
    (hnti : isT2TraceTI t.1 t.2.1 t.2.2 = false) :
    t.1 ≠ 1 ∧ t.2.1 ≠ 1 ∧ t.2.2 ≠ 1 ∧
    sympBit5 t.1 t.2.1 = 1 ∧ sympBit5 t.1 t.2.2 = 1 ∧ sympBit5 t.2.1 t.2.2 = 1 ∧
    isT2TraceLambda10 t.1 t.2.1 t.2.2 = false ∧
    isT2TraceL5 t.1 t.2.1 t.2.2 = false ∧
    projTriple t ∈ nonTILinesPG32 := by
  have h := List.all_eq_true.mp linePG42_nti_check t ht
  simp only [hnti, Bool.false_or, Bool.and_eq_true, bne_iff_ne, beq_iff_eq, Bool.not_eq_true'] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, hs12⟩, hs13⟩, hs23⟩, hnlam⟩, hnl5⟩, hmem⟩
  exact ⟨h1, h2, h3, hs12, hs13, hs23, hnlam, hnl5, List.contains_iff_mem.mp hmem⟩

private lemma linePG42_ti_nonrad_check :
    (allLinesPG42.all (fun t =>
      !isT2TraceTI t.1 t.2.1 t.2.2 || (t.1 == 1) ||
      ((t.2.1 != 1) && (t.2.2 != 1) &&
       allTILinesW2.contains (projTriple t) &&
       (isT2TraceLambda10 t.1 t.2.1 t.2.2 == outsideSpreadTILines.contains (projTriple t)) &&
       (isT2TraceL5 t.1 t.2.1 t.2.2 == canonicalW2Spread.contains (projTriple t)) &&
       (isT2TraceLambda10 t.1 t.2.1 t.2.2 || canonicalW2Spread.contains (projTriple t))))) = true := by decide

private lemma linePG42_ti_nonrad_info {t : Nat × Nat × Nat} (ht : t ∈ allLinesPG42)
    (hti : isT2TraceTI t.1 t.2.1 t.2.2 = true) (hne1 : t.1 ≠ 1) :
    t.2.1 ≠ 1 ∧ t.2.2 ≠ 1 ∧
    projTriple t ∈ allTILinesW2 ∧
    isT2TraceLambda10 t.1 t.2.1 t.2.2 = outsideSpreadTILines.contains (projTriple t) ∧
    isT2TraceL5 t.1 t.2.1 t.2.2 = canonicalW2Spread.contains (projTriple t) ∧
    (isT2TraceLambda10 t.1 t.2.1 t.2.2 = true ∨ canonicalW2Spread.contains (projTriple t) = true) := by
  have h := List.all_eq_true.mp linePG42_ti_nonrad_check t ht
  have h1f : (t.1 == 1) = false := beq_eq_false_iff_ne.mpr hne1
  simp only [hti, Bool.not_true, h1f, Bool.false_or, Bool.and_eq_true, bne_iff_ne, beq_iff_eq,
    Bool.or_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨h2, h3⟩, hti32⟩, hlam⟩, hl5⟩, hor⟩
  exact ⟨h2, h3, List.contains_iff_mem.mp hti32, hlam, hl5, hor⟩

private lemma sorted_triple_eq_of_finset_eq {t₁ t₂ : Nat × Nat × Nat}
    (h1 : t₁.1 < t₁.2.1 ∧ t₁.2.1 < t₁.2.2)
    (h2 : t₂.1 < t₂.2.1 ∧ t₂.2.1 < t₂.2.2)
    (hset : ({t₁.1, t₁.2.1, t₁.2.2} : Finset Nat) = {t₂.1, t₂.2.1, t₂.2.2}) :
    t₁ = t₂ := by
  have ha1 : t₁.1 ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Finset Nat) := by rw [← hset]; simp
  have hb1 : t₁.2.1 ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Finset Nat) := by rw [← hset]; simp
  have hc1 : t₁.2.2 ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Finset Nat) := by rw [← hset]; simp
  have ha2 : t₂.1 ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Finset Nat) := by rw [hset]; simp
  have hc2 : t₂.2.2 ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Finset Nat) := by rw [hset]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha1 hb1 hc1 ha2 hc2
  rcases t₁ with ⟨a1, b1, c1⟩
  rcases t₂ with ⟨a2, b2, c2⟩
  dsimp only at *
  have ha_eq : a1 = a2 := by omega
  have hc_eq : c1 = c2 := by omega
  have hb_eq : b1 = b2 := by omega
  subst ha_eq hc_eq hb_eq
  rfl

private lemma allLinesPG42_extra_lines_check :
    (allLinesPG42.all (fun t =>
      (List.range 15).all (fun ui =>
        let u := ui + 1
        let p1 := 2 * u
        let p2 := (2 * u) ^^^ 1
        let hitU := (u == (t.1 >>> 1)) || (u == (t.2.1 >>> 1)) || (u == (t.2.2 >>> 1))
        let hitP1 := (p1 == t.1) || (p1 == t.2.1) || (p1 == t.2.2)
        let hitP2 := (p2 == t.1) || (p2 == t.2.1) || (p2 == t.2.2)
        (hitU == (hitP1 || hitP2)) &&
        (!(t.1 != 1) ||
          (allLinesPG32.contains (projTriple t) &&
           !(hitP1 && hitP2) &&
           (((u == (projTriple t).1) || (u == (projTriple t).2.1) || (u == (projTriple t).2.2)) ==
             (hitP1 || hitP2)) &&
           ((sympBit4 (projTriple t).1 (projTriple t).2.1 == 1) ==
             !isT2TraceTI t.1 t.2.1 t.2.2)))))) = true := by decide

private lemma allLinesPG32_lifts_share_check :
    (allLinesPG32.all (fun (a, b, c) =>
      let lifts := [(0, 0, 0), (0, 1, 1), (1, 0, 1), (1, 1, 0)].map (fun x =>
        sortedTriple ((2 * a) ^^^ x.1) ((2 * b) ^^^ x.2.1) ((2 * c) ^^^ x.2.2))
      lifts.all (fun t1 =>
        lifts.all (fun t2 =>
          (t1 == t2) ||
          [t1.1, t1.2.1, t1.2.2].any (fun z =>
            z == t2.1 || z == t2.2.1 || z == t2.2.2))))) = true := by decide

private lemma linePG42_extra_at_u {t : Nat × Nat × Nat} (ht : t ∈ allLinesPG42)
    {u : Nat} (hu : u ∈ Finset.Icc 1 15) :
    ((u = t.1 >>> 1 ∨ u = t.2.1 >>> 1 ∨ u = t.2.2 >>> 1) ↔
      ((2 * u = t.1 ∨ 2 * u = t.2.1 ∨ 2 * u = t.2.2) ∨
       (((2 * u) ^^^ 1) = t.1 ∨ ((2 * u) ^^^ 1) = t.2.1 ∨ ((2 * u) ^^^ 1) = t.2.2))) ∧
    (t.1 ≠ 1 →
      projTriple t ∈ allLinesPG32 ∧
      ¬((2 * u = t.1 ∨ 2 * u = t.2.1 ∨ 2 * u = t.2.2) ∧
        (((2 * u) ^^^ 1) = t.1 ∨ ((2 * u) ^^^ 1) = t.2.1 ∨ ((2 * u) ^^^ 1) = t.2.2)) ∧
      ((u = (projTriple t).1 ∨ u = (projTriple t).2.1 ∨ u = (projTriple t).2.2) ↔
        ((2 * u = t.1 ∨ 2 * u = t.2.1 ∨ 2 * u = t.2.2) ∨
         (((2 * u) ^^^ 1) = t.1 ∨ ((2 * u) ^^^ 1) = t.2.1 ∨ ((2 * u) ^^^ 1) = t.2.2))) ∧
      (sympBit4 (projTriple t).1 (projTriple t).2.1 = 1 ↔
        isT2TraceTI t.1 t.2.1 t.2.2 = false)) := by
  obtain ⟨hu1, hu15⟩ := Finset.mem_Icc.mp hu
  have hu_r := List.all_eq_true.mp (List.all_eq_true.mp allLinesPG42_extra_lines_check t ht)
    (u - 1) (List.mem_range.mpr (by omega))
  have hsub_u : u - 1 + 1 = u := by omega
  rw [hsub_u, Bool.and_eq_true] at hu_r
  rcases hu_r with ⟨hhitU_b, hnon1_b⟩
  rw [beq_iff_eq] at hhitU_b
  have hhitU_iff : (((u == t.1 >>> 1) || (u == t.2.1 >>> 1) || (u == t.2.2 >>> 1)) = true) ↔
      ((((2 * u == t.1) || (2 * u == t.2.1) || (2 * u == t.2.2)) ||
        ((((2 * u) ^^^ 1) == t.1) || (((2 * u) ^^^ 1) == t.2.1) || (((2 * u) ^^^ 1) == t.2.2))) = true) := by
    rw [hhitU_b]
  simp only [Bool.or_eq_true, beq_iff_eq] at hhitU_iff
  refine ⟨by simpa only [or_assoc] using hhitU_iff, fun hne1 => ?_⟩
  have hne1_b : (t.1 != 1) = true := bne_iff_ne.mpr hne1
  simp only [hne1_b, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hnon1_b
  rcases hnon1_b with ⟨⟨⟨hq32_b, hnot_both_b⟩, hhitQ_b⟩, hsym1_b⟩
  have hnot_both : ¬((((2 * u == t.1) || (2 * u == t.2.1) || (2 * u == t.2.2)) &&
      ((((2 * u) ^^^ 1) == t.1) || (((2 * u) ^^^ 1) == t.2.1) || (((2 * u) ^^^ 1) == t.2.2))) = true) := by
    rw [Bool.not_eq_true'] at hnot_both_b; rw [hnot_both_b]; simp
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hnot_both
  have hhitQ_iff : (((u == (projTriple t).1) || (u == (projTriple t).2.1) || (u == (projTriple t).2.2)) = true) ↔
      ((((2 * u == t.1) || (2 * u == t.2.1) || (2 * u == t.2.2)) ||
        ((((2 * u) ^^^ 1) == t.1) || (((2 * u) ^^^ 1) == t.2.1) || (((2 * u) ^^^ 1) == t.2.2))) = true) := by
    rw [hhitQ_b]
  simp only [Bool.or_eq_true, beq_iff_eq] at hhitQ_iff
  have hsym1_iff : ((sympBit4 (projTriple t).1 (projTriple t).2.1 == 1) = true) ↔
      ((!isT2TraceTI t.1 t.2.1 t.2.2) = true) := by rw [hsym1_b]
  simp only [beq_iff_eq, Bool.not_eq_true'] at hsym1_iff
  exact ⟨List.contains_iff_mem.mp hq32_b,
    by simpa only [or_assoc] using hnot_both,
    by simpa only [or_assoc] using hhitQ_iff,
    hsym1_iff⟩

private lemma two_nonrad_same_proj_share_vertex {t₁ t₂ : Nat × Nat × Nat}
    (ht₁ : t₁ ∈ allLinesPG42) (ht₂ : t₂ ∈ allLinesPG42)
    (h1 : t₁.1 ≠ 1) (h2 : t₂.1 ≠ 1) (hne : t₁ ≠ t₂)
    (hproj : projTriple t₁ = projTriple t₂) :
    ∃ z, (z = t₁.1 ∨ z = t₁.2.1 ∨ z = t₁.2.2) ∧ (z = t₂.1 ∨ z = t₂.2.1 ∨ z = t₂.2.2) := by
  have hq32 : projTriple t₁ ∈ allLinesPG32 :=
    ((linePG42_extra_at_u ht₁ (u := 1) (Finset.mem_Icc.mpr ⟨by decide, by decide⟩)).2 h1).1
  have hpre := List.all_eq_true.mp preimage_four_lines_of_pg32_bool (projTriple t₁) hq32
  have hsh := List.all_eq_true.mp allLinesPG32_lifts_share_check (projTriple t₁) hq32
  rcases hq_eq : projTriple t₁ with ⟨a, b, c⟩
  rw [hq_eq] at hpre hsh hproj
  dsimp only at hpre hsh
  rw [Bool.and_eq_true, beq_iff_eq] at hpre
  let lifts := [(0, 0, 0), (0, 1, 1), (1, 0, 1), (1, 1, 0)].map (fun x =>
    sortedTriple ((2 * a) ^^^ x.1) ((2 * b) ^^^ x.2.1) ((2 * c) ^^^ x.2.2))
  have ht₁_in : t₁ ∈ lifts := by
    dsimp [lifts]; rw [← hpre.2, List.mem_filter, Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
    exact ⟨ht₁, ⟨h1, hq_eq⟩⟩
  have ht₂_in : t₂ ∈ lifts := by
    dsimp [lifts]; rw [← hpre.2, List.mem_filter, Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
    exact ⟨ht₂, ⟨h2, hproj.symm⟩⟩
  have hr := List.all_eq_true.mp (List.all_eq_true.mp hsh t₁ ht₁_in) t₂ ht₂_in
  have hne_b : (t₁ == t₂) = false := beq_eq_false_iff_ne.mpr hne
  rw [hne_b, Bool.false_or, List.any_eq_true] at hr
  obtain ⟨z, hz1, hz2⟩ := hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz1
  simp only [Bool.or_eq_true, beq_iff_eq, or_assoc] at hz2
  exact ⟨z, hz1, hz2⟩

/-- **Pointwise Missed-Quotient Bound on `5` Vertex-Disjoint Lines of `PG(4, 2)`**. -/
private lemma five_disjoint_pg42_lines_miss_bound (T : Finset (Nat × Nat × Nat))
    (hsub : T ⊆ allLinesPG42.toFinset)
    (hcard5 : T.card = 5)
    (hdisj : ∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ ≠ t₂ →
      Disjoint ({t₁.1, t₁.2.1, t₁.2.2} : Finset Nat) {t₂.1, t₂.2.1, t₂.2.2}) :
    let miss := ((Finset.Icc 1 15).filter (fun u =>
      ¬ ∃ t ∈ T, u = t.1 >>> 1 ∨ u = t.2.1 >>> 1 ∨ u = t.2.2 >>> 1)).card
    let cL5 := (T.filter (fun t => isT2TraceL5 t.1 t.2.1 t.2.2 = true)).card
    let cRad := (T.filter (fun t => t.1 = 1)).card
    let cNTI := (T.filter (fun t => isT2TraceTI t.1 t.2.1 t.2.2 = false)).card
    2 ≤ miss + 2 * cL5 + cRad + cNTI := by
  intro miss cL5 cRad cNTI
  by_cases hfast : 1 ≤ cL5 ∨ 2 ≤ cNTI
  · omega
  push Not at hfast
  have hcL5_0 : cL5 = 0 := by omega
  have hcNTI_le1 : cNTI ≤ 1 := by omega
  by_cases hrad_pos : 1 ≤ cRad
  · obtain ⟨t₀, ht₀_f⟩ := Finset.card_pos.mp (by omega : 0 < cRad)
    obtain ⟨ht₀_T, ht₀_1⟩ := Finset.mem_filter.mp ht₀_f
    obtain ⟨_, h22, h21, hu_lo, hu_hi, _, _⟩ :=
      linePG42_rad_info (List.mem_toFinset.mp (hsub ht₀_T)) ht₀_1
    let u₀ := t₀.2.1 >>> 1
    have ht₀_22 : t₀.2.2 >>> 1 = u₀ := by
      have hb22 : t₀.2.2 = (2 * u₀) ^^^ 1 := h22.trans (congrArg (· ^^^ 1) h21)
      rw [hb22]
      exact (pair_two_mul_shift_props hu_lo hu_hi).2.2.2.2.2.2
    let hitSet := (Finset.Icc 1 15).filter (fun u =>
      ∃ t ∈ T, u = t.1 >>> 1 ∨ u = t.2.1 >>> 1 ∨ u = t.2.2 >>> 1)
    have hmiss_add : hitSet.card + miss = 15 := by
      have hc : hitSet.card + miss = (Finset.Icc 1 15).card :=
        Finset.card_filter_add_card_filter_not _
      have h15 : (Finset.Icc 1 15).card = 15 := by decide
      rw [h15] at hc; exact hc
    have hhit_sub : hitSet ⊆ insert u₀ ((T.erase t₀).biUnion (fun t =>
        ({t.1 >>> 1, t.2.1 >>> 1, t.2.2 >>> 1} : Finset Nat))) := by
      intro u hu
      obtain ⟨hu_icc, t, ht_T, hut⟩ := Finset.mem_filter.mp hu
      have hu1 : 1 ≤ u := (Finset.mem_Icc.mp hu_icc).1
      by_cases hteq : t = t₀
      · subst hteq
        rcases hut with h1 | h2 | h3
        · rw [ht₀_1] at h1; omega
        · exact Finset.mem_insert.mpr (Or.inl h2)
        · rw [ht₀_22] at h3; exact Finset.mem_insert.mpr (Or.inl h3)
      · refine Finset.mem_insert.mpr (Or.inr (Finset.mem_biUnion.mpr
          ⟨t, Finset.mem_erase.mpr ⟨hteq, ht_T⟩, ?_⟩))
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact hut
    have hhit_le13 : hitSet.card ≤ 13 := by
      calc hitSet.card
          ≤ (insert u₀ ((T.erase t₀).biUnion (fun t =>
              ({t.1 >>> 1, t.2.1 >>> 1, t.2.2 >>> 1} : Finset Nat)))).card :=
            Finset.card_le_card hhit_sub
        _ ≤ 1 + ((T.erase t₀).biUnion (fun t =>
              ({t.1 >>> 1, t.2.1 >>> 1, t.2.2 >>> 1} : Finset Nat))).card := by
            have h := Finset.card_insert_le u₀ ((T.erase t₀).biUnion (fun t =>
              ({t.1 >>> 1, t.2.1 >>> 1, t.2.2 >>> 1} : Finset Nat)))
            omega
        _ ≤ 1 + ∑ t ∈ T.erase t₀, ({t.1 >>> 1, t.2.1 >>> 1, t.2.2 >>> 1} : Finset Nat).card :=
            Nat.add_le_add_left Finset.card_biUnion_le 1
        _ ≤ 1 + ∑ _t ∈ T.erase t₀, 3 := Nat.add_le_add_left (Finset.sum_le_sum (fun t _ => by
            have h1 := Finset.card_insert_le (t.1 >>> 1) ({t.2.1 >>> 1, t.2.2 >>> 1} : Finset Nat)
            have h2 := Finset.card_insert_le (t.2.1 >>> 1) ({t.2.2 >>> 1} : Finset Nat)
            rw [Finset.card_singleton] at h2; omega)) 1
        _ = 13 := by rw [Finset.sum_const, Finset.card_erase_of_mem ht₀_T, hcard5]; rfl
    omega
  · have hcRad_0 : cRad = 0 := by omega
    have hno1 : ∀ t ∈ T, t.1 ≠ 1 := fun t ht h1 => by
      have hpos : 0 < cRad := Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨ht, h1⟩⟩
      omega
    have hproj_inj : ∀ t₁ ∈ T, ∀ t₂ ∈ T, projTriple t₁ = projTriple t₂ → t₁ = t₂ := by
      intro t₁ ht₁ t₂ ht₂ hp
      by_contra hne
      obtain ⟨z, hz1, hz2⟩ := two_nonrad_same_proj_share_vertex
        (List.mem_toFinset.mp (hsub ht₁)) (List.mem_toFinset.mp (hsub ht₂))
        (hno1 t₁ ht₁) (hno1 t₂ ht₂) hne hp
      exact Finset.disjoint_left.mp (hdisj t₁ ht₁ t₂ ht₂ hne)
        (show z ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Finset Nat) by simp [hz1])
        (show z ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Finset Nat) by simp [hz2])
    let Q := T.image projTriple
    have hQ5 : Q.card = 5 := by
      rw [Finset.card_image_iff.mpr (fun t₁ ht₁ t₂ ht₂ h => hproj_inj t₁ ht₁ t₂ ht₂ h), hcard5]
    have hQ_sub32 : ∀ q ∈ Q, q ∈ allLinesPG32 := by
      intro q hq
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hq
      exact ((linePG42_extra_at_u (List.mem_toFinset.mp (hsub ht))
        (u := 1) (Finset.mem_Icc.mpr ⟨by decide, by decide⟩)).2 (hno1 t ht)).1
    have ht_u_iff : ∀ u ∈ Finset.Icc 1 15, ∀ t ∈ T,
        ((u = t.1 >>> 1 ∨ u = t.2.1 >>> 1 ∨ u = t.2.2 >>> 1) ↔
          (u = (projTriple t).1 ∨ u = (projTriple t).2.1 ∨ u = (projTriple t).2.2)) ∧
        ((u = (projTriple t).1 ∨ u = (projTriple t).2.1 ∨ u = (projTriple t).2.2) ↔
          ((2 * u = t.1 ∨ 2 * u = t.2.1 ∨ 2 * u = t.2.2) ∨
           (((2 * u) ^^^ 1) = t.1 ∨ ((2 * u) ^^^ 1) = t.2.1 ∨ ((2 * u) ^^^ 1) = t.2.2))) := by
      intro u hu t ht
      have hex_u := linePG42_extra_at_u (List.mem_toFinset.mp (hsub ht)) hu
      have h2 := (hex_u.2 (hno1 t ht)).2.2.1
      exact ⟨hex_u.1.trans h2.symm, h2⟩
    have hQ_deg2 : ∀ u ∈ Finset.Icc 1 15,
        (Q.filter (fun q => u = q.1 ∨ u = q.2.1 ∨ u = q.2.2)).card ≤ 2 := by
      intro u hu
      have hcard_eq : (Q.filter (fun q => u = q.1 ∨ u = q.2.1 ∨ u = q.2.2)).card =
          (T.filter (fun t =>
            u = (projTriple t).1 ∨ u = (projTriple t).2.1 ∨ u = (projTriple t).2.2)).card := by
        dsimp [Q]; rw [Finset.filter_image]
        exact Finset.card_image_iff.mpr (fun t₁ ht₁ t₂ ht₂ h =>
          hproj_inj t₁ (Finset.mem_filter.mp ht₁).1 t₂ (Finset.mem_filter.mp ht₂).1 h)
      rw [hcard_eq]
      let T1 := T.filter (fun t => 2 * u = t.1 ∨ 2 * u = t.2.1 ∨ 2 * u = t.2.2)
      let T2 := T.filter (fun t => ((2 * u) ^^^ 1) = t.1 ∨ ((2 * u) ^^^ 1) = t.2.1 ∨ ((2 * u) ^^^ 1) = t.2.2)
      have hsub12 : T.filter (fun t =>
          u = (projTriple t).1 ∨ u = (projTriple t).2.1 ∨ u = (projTriple t).2.2) ⊆ T1 ∪ T2 := by
        intro t ht
        obtain ⟨ht_T, hq⟩ := Finset.mem_filter.mp ht
        rcases ((ht_u_iff u hu t ht_T).2.mp hq) with h1 | h2
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨ht_T, h1⟩))
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨ht_T, h2⟩))
      have hle1 : ∀ p : Nat, (T.filter (fun t => p = t.1 ∨ p = t.2.1 ∨ p = t.2.2)).card ≤ 1 := by
        intro p
        refine Finset.card_le_one.mpr (fun t₁ ht₁ t₂ ht₂ => ?_)
        by_contra hne
        have hm₁ := (Finset.mem_filter.mp ht₁).2
        have hm₂ := (Finset.mem_filter.mp ht₂).2
        exact Finset.disjoint_left.mp
          (hdisj t₁ (Finset.mem_filter.mp ht₁).1 t₂ (Finset.mem_filter.mp ht₂).1 hne)
          (show p ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Finset Nat) by simp [hm₁])
          (show p ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Finset Nat) by simp [hm₂])
      calc (T.filter (fun t =>
            u = (projTriple t).1 ∨ u = (projTriple t).2.1 ∨ u = (projTriple t).2.2)).card
          ≤ (T1 ∪ T2).card := Finset.card_le_card hsub12
        _ ≤ T1.card + T2.card := Finset.card_union_le T1 T2
        _ ≤ 1 + 1 := Nat.add_le_add (hle1 (2 * u)) (hle1 ((2 * u) ^^^ 1))
    have hmiss_eq_Q0 : miss =
        ((Finset.Icc 1 15).filter (fun u =>
          (Q.filter (fun q => u = q.1 ∨ u = q.2.1 ∨ u = q.2.2)).card = 0)).card := by
      apply congrArg Finset.card
      ext u
      simp only [Finset.mem_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Q,
        Finset.mem_image]
      refine and_congr_right (fun hu => ?_)
      constructor
      · rintro hnot q ⟨t, ht, rfl⟩ hhit
        exact hnot ⟨t, ht, (ht_u_iff u hu t ht).1.mpr hhit⟩
      · rintro hall ⟨t, ht, hhit⟩
        exact hall ⟨t, ht, rfl⟩ ((ht_u_iff u hu t ht).1.mp hhit)
    have hsum_Q15 : ∑ u ∈ Finset.Icc 1 15,
        (Q.filter (fun q => u = q.1 ∨ u = q.2.1 ∨ u = q.2.2)).card = 15 := by
      have hcomm : ∑ u ∈ Finset.Icc 1 15,
          (Q.filter (fun q => u = q.1 ∨ u = q.2.1 ∨ u = q.2.2)).card =
          ∑ q ∈ Q, ((Finset.Icc 1 15).filter (fun u => u = q.1 ∨ u = q.2.1 ∨ u = q.2.2)).card := by
        simp_rw [Finset.card_filter]; exact Finset.sum_comm
      rw [hcomm]
      have h3 : ∀ q ∈ Q, ((Finset.Icc 1 15).filter (fun u => u = q.1 ∨ u = q.2.1 ∨ u = q.2.2)).card = 3 := by
        intro q hq
        have hb := allLinesPG32_entry_bounds (hQ_sub32 q hq)
        have hEq : (Finset.Icc 1 15).filter (fun u => u = q.1 ∨ u = q.2.1 ∨ u = q.2.2) =
            ({q.1, q.2.1, q.2.2} : Finset Nat) := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · exact fun h => h.2
          · rintro (rfl | rfl | rfl)
            · exact ⟨⟨hb.1, hb.2.1⟩, Or.inl rfl⟩
            · exact ⟨⟨hb.2.2.1, hb.2.2.2.1⟩, Or.inr (Or.inl rfl)⟩
            · exact ⟨⟨hb.2.2.2.2.1, hb.2.2.2.2.2.1⟩, Or.inr (Or.inr rfl)⟩
        have hnd := hb.2.2.2.2.2.2.1
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
        rw [hEq, Finset.card_insert_of_notMem (by simp [hnd.1.1, hnd.1.2]),
          Finset.card_pair hnd.2.1]
      rw [Finset.sum_congr rfl h3, Finset.sum_const, hQ5]; rfl
    let D0 := (Finset.Icc 1 15).filter (fun u =>
      (Q.filter (fun q => u = q.1 ∨ u = q.2.1 ∨ u = q.2.2)).card = 0)
    let D1 := (Finset.Icc 1 15).filter (fun u =>
      (Q.filter (fun q => u = q.1 ∨ u = q.2.1 ∨ u = q.2.2)).card = 1)
    let D2 := (Finset.Icc 1 15).filter (fun u =>
      (Q.filter (fun q => u = q.1 ∨ u = q.2.1 ∨ u = q.2.2)).card = 2)
    have hD_part : D0 ∪ D1 ∪ D2 = Finset.Icc 1 15 := by
      ext u; simp only [D0, D1, D2, Finset.mem_union, Finset.mem_filter]
      refine ⟨fun h => by rcases h with ((⟨hu, _⟩ | ⟨hu, _⟩) | ⟨hu, _⟩) <;> exact hu, fun hu => ?_⟩
      have hle := hQ_deg2 u hu
      rcases (by omega : (Q.filter (fun q => u = q.1 ∨ u = q.2.1 ∨ u = q.2.2)).card = 0 ∨
          (Q.filter (fun q => u = q.1 ∨ u = q.2.1 ∨ u = q.2.2)).card = 1 ∨
          (Q.filter (fun q => u = q.1 ∨ u = q.2.1 ∨ u = q.2.2)).card = 2) with h0 | h1 | h2
      · exact Or.inl (Or.inl ⟨hu, h0⟩)
      · exact Or.inl (Or.inr ⟨hu, h1⟩)
      · exact Or.inr ⟨hu, h2⟩
    have hD01_disj : Disjoint D0 D1 :=
      Finset.disjoint_left.mpr (fun u h0 h1 => by
        have e0 := (Finset.mem_filter.mp h0).2; have e1 := (Finset.mem_filter.mp h1).2; omega)
    have hD01_2_disj : Disjoint (D0 ∪ D1) D2 :=
      Finset.disjoint_left.mpr (fun u h01 h2 => by
        have e2 := (Finset.mem_filter.mp h2).2
        rcases Finset.mem_union.mp h01 with h0 | h1
        · have e0 := (Finset.mem_filter.mp h0).2; omega
        · have e1 := (Finset.mem_filter.mp h1).2; omega)
    have hD_cards : D0.card + D1.card + D2.card = 15 := by
      have h15 : (Finset.Icc 1 15).card = 15 := by decide
      rw [← h15, ← hD_part, Finset.card_union_of_disjoint hD01_2_disj,
        Finset.card_union_of_disjoint hD01_disj]
    have hD_sum : D1.card + 2 * D2.card = 15 := by
      rw [← hD_part, Finset.sum_union hD01_2_disj, Finset.sum_union hD01_disj] at hsum_Q15
      have hs0 : ∑ u ∈ D0, (Q.filter (fun q => u = q.1 ∨ u = q.2.1 ∨ u = q.2.2)).card = 0 :=
        Finset.sum_eq_zero (fun u hu => (Finset.mem_filter.mp hu).2)
      have hs1 : ∑ u ∈ D1, (Q.filter (fun q => u = q.1 ∨ u = q.2.1 ∨ u = q.2.2)).card = D1.card := by
        rw [Finset.sum_congr rfl (fun u hu => (Finset.mem_filter.mp hu).2),
          Finset.sum_const, smul_eq_mul, mul_one]
      have hs2 : ∑ u ∈ D2, (Q.filter (fun q => u = q.1 ∨ u = q.2.1 ∨ u = q.2.2)).card = 2 * D2.card := by
        rw [Finset.sum_congr rfl (fun u hu => (Finset.mem_filter.mp hu).2),
          Finset.sum_const, smul_eq_mul, Nat.mul_comm]
      rw [hs0, hs1, hs2] at hsum_Q15; omega
    have hmiss_eq_D0 : miss = D0.card := hmiss_eq_Q0
    have hmiss_eq_D2 : miss = D2.card := by omega
    rcases (by omega : cNTI = 0 ∨ cNTI = 1) with hcNTI_0 | hcNTI_1
    · have hQ_out : Q ⊆ outsideSpreadTILines.toFinset := by
        intro q hq
        obtain ⟨t, ht_T, rfl⟩ := Finset.mem_image.mp hq
        have hti_t : isT2TraceTI t.1 t.2.1 t.2.2 = true := by
          cases h : isT2TraceTI t.1 t.2.1 t.2.2
          · exfalso
            have hpos : 0 < cNTI := Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨ht_T, h⟩⟩
            omega
          · rfl
        have hL5_f : isT2TraceL5 t.1 t.2.1 t.2.2 = false := by
          cases h : isT2TraceL5 t.1 t.2.1 t.2.2
          · rfl
          · exfalso
            have hpos : 0 < cL5 := Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨ht_T, h⟩⟩
            omega
        obtain ⟨_, _, _, hlam_iff, hl5_iff, hor⟩ :=
          linePG42_ti_nonrad_info (List.mem_toFinset.mp (hsub ht_T)) hti_t (hno1 t ht_T)
        rcases hor with hlam | hsp
        · rw [hlam_iff] at hlam
          exact List.mem_toFinset.mpr (List.contains_iff_mem.mp hlam)
        · rw [← hl5_iff, hL5_f] at hsp; cases hsp
      have hge2 := checkFiveOutsideLinesExcess_sound outsideSpreadTILines 5 [] Q
        outsideSpreadTILines_nodup List.nodup_nil (by simp) hQ_out hQ5
        w2FiveOutsideSpreadExcessGeTwo (by simpa using hQ_deg2)
      simp only [List.toFinset_nil, Finset.empty_union] at hge2
      have hge2' : 2 ≤ D2.card := hge2
      omega
    · have hmiss_ge1 : 1 ≤ miss := by
        by_contra h0
        have hm0 : miss = 0 := by omega
        have hD2_0 : D2.card = 0 := by omega
        have hD0_0 : D0.card = 0 := by omega
        have hD1_15 : D1.card = 15 := by omega
        have hD1_eq : D1 = Finset.Icc 1 15 :=
          Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by
            have h15 : (Finset.Icc 1 15).card = 15 := by decide
            omega)
        have hQ_sub_b : ∀ q ∈ Q, q ∈ allLinesPG32 ∧ 1 ≤ q.1 ∧ q.1 ≤ 15 := fun q hq => by
          have hm := hQ_sub32 q hq; have hb := allLinesPG32_entry_bounds hm
          exact ⟨hm, hb.1, hb.2.1⟩
        have hQ_disj : ∀ q₁ ∈ Q, ∀ q₂ ∈ Q, q₁ ≠ q₂ →
            (tripleBitMask q₁ &&& tripleBitMask q₂) = 0 := by
          intro q₁ hq₁ q₂ hq₂ hne
          apply Nat.eq_of_testBit_eq; intro u
          rw [Nat.testBit_and, Nat.zero_testBit]
          by_cases hu_tb : ((tripleBitMask q₁).testBit u && (tripleBitMask q₂).testBit u) = true
          · exfalso
            rw [Bool.and_eq_true] at hu_tb
            have h_in_q : ∀ q ∈ Q, (tripleBitMask q).testBit u = true →
                (u ∈ Finset.Icc 1 15 ∧ (u = q.1 ∨ u = q.2.1 ∨ u = q.2.2)) := by
              intro q hq htb
              have hb := allLinesPG32_entry_bounds (hQ_sub32 q hq)
              dsimp [tripleBitMask] at htb
              rw [Nat.testBit_or, Nat.testBit_or, Bool.or_eq_true, Bool.or_eq_true] at htb
              have hsh_eq : ∀ w : Nat, (1 <<< w).testBit u = true → u = w := fun w hw => by
                rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow] at hw
                exact (beq_iff_eq.mp hw).symm
              rcases htb with (h1 | h2) | h3
              · have e := hsh_eq _ h1; subst e; exact ⟨Finset.mem_Icc.mpr ⟨hb.1, hb.2.1⟩, Or.inl rfl⟩
              · have e := hsh_eq _ h2; subst e; exact ⟨Finset.mem_Icc.mpr ⟨hb.2.2.1, hb.2.2.2.1⟩, Or.inr (Or.inl rfl)⟩
              · have e := hsh_eq _ h3; subst e; exact ⟨Finset.mem_Icc.mpr ⟨hb.2.2.2.2.1, hb.2.2.2.2.2.1⟩, Or.inr (Or.inr rfl)⟩
            obtain ⟨hu_icc, hm1⟩ := h_in_q q₁ hq₁ hu_tb.1
            obtain ⟨_, hm2⟩ := h_in_q q₂ hq₂ hu_tb.2
            have hu_D1 : u ∈ D1 := by rw [hD1_eq]; exact hu_icc
            have hc1 : (Q.filter (fun q => u = q.1 ∨ u = q.2.1 ∨ u = q.2.2)).card = 1 :=
              (Finset.mem_filter.mp hu_D1).2
            exact hne (Finset.card_le_one.mp hc1.le
              q₁ (Finset.mem_filter.mpr ⟨hq₁, hm1⟩) q₂ (Finset.mem_filter.mpr ⟨hq₂, hm2⟩))
          · exact Bool.eq_false_iff.mpr hu_tb
        have hQ_cov : ∀ i ∈ List.range 15, ((0 : Nat) &&& (1 <<< (i + 1))) = 0 →
            ∃ q ∈ Q, i + 1 = q.1 ∨ i + 1 = q.2.1 ∨ i + 1 = q.2.2 := by
          intro i hi _
          have hilt : i < 15 := List.mem_range.mp hi
          have hu_D1 : i + 1 ∈ D1 := by rw [hD1_eq]; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          have hc1 := (Finset.mem_filter.mp hu_D1).2
          obtain ⟨q, hq_f⟩ := Finset.card_pos.mp (by rw [hc1]; decide)
          exact ⟨q, (Finset.mem_filter.mp hq_f).1, (Finset.mem_filter.mp hq_f).2⟩
        obtain ⟨sp, hsp_nd, hsp_eq, hsp_even⟩ := checkAllSpreadsOf_finset_sound
          allLinesPG32 _ 6 0 [] Q (by omega) List.nodup_nil (by simp)
          hQ_sub_b (fun _ _ => Nat.zero_and _) hQ_disj hQ_cov pg32AllSpreadsEvenNonTI
        simp only [List.toFinset_nil, Finset.empty_union] at hsp_eq
        rw [beq_iff_eq] at hsp_even
        let spNTI := sp.filter (fun x => sympBit4 x.1 x.2.1 == 1)
        have hspNTI_len : spNTI.length = cNTI := by
          rw [← List.toFinset_card_of_nodup (List.Nodup.filter _ hsp_nd)]
          symm
          apply Finset.card_bij (fun t _ => projTriple t)
          · intro t ht
            obtain ⟨ht_T, hnti_t⟩ := Finset.mem_filter.mp ht
            have hq_sp : projTriple t ∈ sp := List.mem_toFinset.mp
              (by rw [hsp_eq]; exact Finset.mem_image_of_mem _ ht_T)
            have hs1 := ((linePG42_extra_at_u (List.mem_toFinset.mp (hsub ht_T))
              (u := 1) (Finset.mem_Icc.mpr ⟨by decide, by decide⟩)).2 (hno1 t ht_T)).2.2.2.mpr hnti_t
            rw [List.mem_toFinset, List.mem_filter]
            exact ⟨hq_sp, beq_iff_eq.mpr hs1⟩
          · intro t₁ ht₁ t₂ ht₂ heq
            exact hproj_inj t₁ (Finset.mem_filter.mp ht₁).1 t₂ (Finset.mem_filter.mp ht₂).1 heq
          · intro q hq
            have hflt := List.mem_filter.mp (List.mem_toFinset.mp hq)
            have hq_Q : q ∈ Q := by rw [← hsp_eq]; exact List.mem_toFinset.mpr hflt.1
            obtain ⟨t, ht_T, rfl⟩ := Finset.mem_image.mp hq_Q
            refine ⟨t, Finset.mem_filter.mpr ⟨ht_T, ?_⟩, rfl⟩
            have hs1 : sympBit4 (projTriple t).1 (projTriple t).2.1 = 1 := beq_iff_eq.mp hflt.2
            exact ((linePG42_extra_at_u (List.mem_toFinset.mp (hsub ht_T))
              (u := 1) (Finset.mem_Icc.mpr ⟨by decide, by decide⟩)).2 (hno1 t ht_T)).2.2.2.mp hs1
        change spNTI.length % 2 = 0 at hsp_even
        rw [hspNTI_len, hcNTI_1] at hsp_even
        omega
      omega

private lemma canonicalM4_tf_nodup :
    (canonicalM4InnerPlanes.map List.toFinset).Nodup := by
  have h : decide (canonicalM4InnerPlanes.map List.toFinset).Nodup = true := by decide
  exact of_decide_eq_true h

private lemma canonicalM5_tf_nodup :
    (canonicalM5InnerPlanes.map List.toFinset).Nodup := by
  have h : decide (canonicalM5InnerPlanes.map List.toFinset).Nodup = true := by decide
  exact of_decide_eq_true h

private lemma t2QuotientPoints_toFinset_eq_Icc :
    t2QuotientPointsTree.toList.toFinset = Finset.Icc 1 15 := by
  have h : decide (t2QuotientPointsTree.toList.toFinset = Finset.Icc 1 15) = true := by decide
  exact of_decide_eq_true h

private lemma biUnion_quotient_pairs_eq_Icc_2_31 :
    (Finset.Icc 1 15).biUnion (fun u => ({2 * u, (2 * u) ^^^ 1} : Finset Nat)) =
      Finset.Icc 2 31 := by
  have h : decide ((Finset.Icc 1 15).biUnion (fun u => ({2 * u, (2 * u) ^^^ 1} : Finset Nat)) =
    Finset.Icc 2 31) = true := by decide
  exact of_decide_eq_true h

private lemma fiber_u_meta_check :
    ((List.range 15).all (fun ui =>
      let u := ui + 1
      let p1 := 2 * u
      let p2 := (2 * u) ^^^ 1
      let d1 := BTree.getD 0 t2PointOuterDegTree p1
      let d2 := BTree.getD 0 t2PointOuterDegTree p2
      (p1 ^^^ 1 == p2) && (p2 ^^^ 1 == p1) &&
      Nat.ble 7 (d1 + d2) &&
      (List.range 32).all (fun x => sympBit5 p1 x == sympBit5 p2 x))) = true := by decide

private lemma fiber_u_meta_props {u : Nat} (hu : u ∈ Finset.Icc 1 15) :
    ((2 * u) ^^^ 1) = ((2 * u) ^^^ 1) ∧
    (((2 * u) ^^^ 1) ^^^ 1) = 2 * u ∧
    7 ≤ BTree.getD 0 t2PointOuterDegTree (2 * u) +
        BTree.getD 0 t2PointOuterDegTree ((2 * u) ^^^ 1) ∧
    (∀ x < 32, sympBit5 (2 * u) x = sympBit5 ((2 * u) ^^^ 1) x) := by
  obtain ⟨hu1, hu15⟩ := Finset.mem_Icc.mp hu
  have hr := List.all_eq_true.mp fiber_u_meta_check (u - 1) (List.mem_range.mpr (by omega))
  have hs : u - 1 + 1 = u := by omega
  rw [hs] at hr
  simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at hr
  rcases hr with ⟨⟨⟨_, h2⟩, h7⟩, hsym⟩
  exact ⟨rfl, h2, h7, fun x hx => beq_iff_eq.mp (List.all_eq_true.mp hsym x (List.mem_range.mpr hx))⟩

private lemma outsideSpreadTI_meta_check :
    (outsideSpreadTILines.all (fun q =>
      allLinesPG32.contains q && !nonTILinesPG32.contains q && !canonicalW2Spread.contains q)) =
      true := by decide

private lemma outsideSpreadTI_meta_props {q : Nat × Nat × Nat} (hq : q ∈ outsideSpreadTILines) :
    q ∈ allLinesPG32 ∧
    nonTILinesPG32.contains q = false ∧
    canonicalW2Spread.contains q = false := by
  have hr := List.all_eq_true.mp outsideSpreadTI_meta_check q hq
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hr
  rcases hr with ⟨⟨h1, h2⟩, h3⟩
  exact ⟨List.contains_iff_mem.mp h1, h2, h3⟩

private lemma nonTILinesPG32_meta_check :
    (nonTILinesPG32.all (fun q =>
      allLinesPG32.contains q && !outsideSpreadTILines.contains q)) = true := by decide

private lemma nonTILinesPG32_meta_props {q : Nat × Nat × Nat} (hq : q ∈ nonTILinesPG32) :
    q ∈ allLinesPG32 ∧ outsideSpreadTILines.contains q = false := by
  have hr := List.all_eq_true.mp nonTILinesPG32_meta_check q hq
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hr
  exact ⟨List.contains_iff_mem.mp hr.1, hr.2⟩

private lemma outsideSpreadTI_fiber_u_check :
    ((List.range 15).all (fun ui =>
      let u := ui + 1
      let lu := outsideSpreadTILines.filter (fun (a, b, c) => u == a || u == b || u == c)
      (lu.length == 2) &&
      (lu.getD 0 (0, 0, 0) != lu.getD 1 (0, 0, 0)) &&
      lu.all (fun q =>
        Nat.ble (((allLinesPG42.filter (fun t =>
          t.1 != 1 && ((2 * u) == t.1 || (2 * u) == t.2.1 || (2 * u) == t.2.2))).filter
          (fun t => projTriple t == q)).length) 2 &&
        Nat.ble (((allLinesPG42.filter (fun t =>
          t.1 != 1 && (((2 * u) ^^^ 1) == t.1 || ((2 * u) ^^^ 1) == t.2.1 || ((2 * u) ^^^ 1) == t.2.2))).filter
          (fun t => projTriple t == q)).length) 2))) = true := by decide

private lemma outsideSpreadTI_fiber_u_props {u : Nat} (hu : u ∈ Finset.Icc 1 15) :
    let lu := outsideSpreadTILines.filter (fun (a, b, c) => u == a || u == b || u == c)
    lu.length = 2 ∧
    lu.getD 0 (0, 0, 0) ≠ lu.getD 1 (0, 0, 0) ∧
    (∀ q ∈ lu,
      ((allLinesPG42.filter (fun t =>
        t.1 != 1 && ((2 * u) == t.1 || (2 * u) == t.2.1 || (2 * u) == t.2.2))).filter
        (fun t => projTriple t == q)).length ≤ 2 ∧
      ((allLinesPG42.filter (fun t =>
        t.1 != 1 && (((2 * u) ^^^ 1) == t.1 || ((2 * u) ^^^ 1) == t.2.1 || ((2 * u) ^^^ 1) == t.2.2))).filter
        (fun t => projTriple t == q)).length ≤ 2) := by
  obtain ⟨hu1, hu15⟩ := Finset.mem_Icc.mp hu
  have hr := List.all_eq_true.mp outsideSpreadTI_fiber_u_check (u - 1) (List.mem_range.mpr (by omega))
  have hs : u - 1 + 1 = u := by omega
  rw [hs] at hr
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hr
  rcases hr with ⟨⟨hlen, hne⟩, hall⟩
  refine ⟨hlen, hne, fun q hq => ?_⟩
  have hq_r := List.all_eq_true.mp hall q hq
  simp only [Bool.and_eq_true, Nat.ble_eq] at hq_r
  exact hq_r

private lemma m4_m5_point_meta_check :
    ((List.range 31).all (fun pi =>
      let p := pi + 1
      ((5 - (canonicalM4InnerPlanes.filter (·.contains p)).length) ==
        BTree.getD 0 t2PointOuterDegTree p) &&
      ((5 - (canonicalM5InnerPlanes.filter (·.contains p)).length) ==
        (if p == 1 then 0 else 4)) &&
      (!((p != 1) && canonicalM4InnerPlanes.any (·.contains p) &&
        canonicalM4InnerPlanes.all (fun pl =>
          if pl.contains p then pl.all (fun x => sympBit5 p x == 0) else true)) ||
       t2EligiblePoints.contains p))) = true := by decide

private lemma m4_m5_point_meta_props {p : Nat} (hp : p ∈ Finset.Icc 1 31) :
    (5 - (canonicalM4InnerPlanes.filter (·.contains p)).length =
      BTree.getD 0 t2PointOuterDegTree p) ∧
    (5 - (canonicalM5InnerPlanes.filter (·.contains p)).length =
      if p = 1 then 0 else 4) ∧
    (p ≠ 1 → canonicalM4InnerPlanes.any (·.contains p) = true →
      (canonicalM4InnerPlanes.all (fun pl =>
        if pl.contains p then pl.all (fun x => sympBit5 p x == 0) else true)) = true →
      p ∈ t2EligiblePoints) := by
  obtain ⟨hp1, hp31⟩ := Finset.mem_Icc.mp hp
  have hr := List.all_eq_true.mp m4_m5_point_meta_check (p - 1) (List.mem_range.mpr (by omega))
  have hs : p - 1 + 1 = p := by omega
  rw [hs] at hr
  simp only [Bool.and_eq_true, beq_iff_eq] at hr
  rcases hr with ⟨⟨hd4, hd5⟩, helig⟩
  refine ⟨hd4, hd5, fun hne1 hany hall => ?_⟩
  have hne1_b : (p != 1) = true := bne_iff_ne.mpr hne1
  simp only [hne1_b, hany, hall, Bool.and_self, Bool.not_true, Bool.false_or] at helig
  exact List.contains_iff_mem.mp helig

private lemma m4_m5_line_meta_check :
    (allLinesPG42.all (fun t =>
      ((t.1 == 1 || t.2.1 == 1 || t.2.2 == 1) == (t.1 == 1)) &&
      (canonicalM4InnerPlanes.all (fun pl =>
        Nat.ble (([t.1, t.2.1, t.2.2].filter (pl.contains ·)).length) 1) ==
        t2CandidateTraces.toList.contains t) &&
      (canonicalM5InnerPlanes.all (fun pl =>
        Nat.ble (([t.1, t.2.1, t.2.2].filter (pl.contains ·)).length) 1) ==
        (t.1 != 1 && t.2.1 != 1 && t.2.2 != 1 &&
          !canonicalW2Spread.contains (projTriple t))))) = true := by decide

private lemma m4_m5_line_meta_props {t : Nat × Nat × Nat} (ht : t ∈ allLinesPG42) :
    ((t.1 == 1 || t.2.1 == 1 || t.2.2 == 1) = (t.1 == 1)) ∧
    (canonicalM4InnerPlanes.all (fun pl =>
      Nat.ble (([t.1, t.2.1, t.2.2].filter (pl.contains ·)).length) 1) =
      t2CandidateTraces.toList.contains t) ∧
    (canonicalM5InnerPlanes.all (fun pl =>
      Nat.ble (([t.1, t.2.1, t.2.2].filter (pl.contains ·)).length) 1) =
      (t.1 != 1 && t.2.1 != 1 && t.2.2 != 1 &&
        !canonicalW2Spread.contains (projTriple t))) := by
  have hr := List.all_eq_true.mp m4_m5_line_meta_check t ht
  simp only [Bool.and_eq_true, beq_iff_eq] at hr
  rcases hr with ⟨⟨h1, h2⟩, h3⟩
  exact ⟨h1, h2, h3⟩

private def unifiedConstFib (AF : Finset Nat) (deg : Nat → Nat) (u : Nat) : Nat :=
  let p1 := 2 * u
  let p2 := (2 * u) ^^^ 1
  if p1 ∈ AF ∧ p2 ∈ AF then 0
  else if p1 ∈ AF ∨ p2 ∈ AF then
    let pt := if p1 ∈ AF then p2 else p1
    if deg pt == 3 then 4 else 0
  else
    let d1 := deg p1
    let d2 := deg p2
    (40 + d1 * d2) - (6 * d1 + 6 * d2)

private def unifiedPtWt (AF : Finset Nat) (deg : Nat → Nat) (t : Nat × Nat × Nat) (p : Nat) : Nat :=
  if p = 0 ∨ p = 1 then 0
  else if isT2TraceLambda10 t.1 t.2.1 t.2.2 then 0
  else if isT2TraceL5 t.1 t.2.1 t.2.2 then
    if p ∉ AF ∧ (p ^^^ 1) ∉ AF then 2 else 0
  else if t.1 = 1 then
    if p ∈ AF then 0
    else if (p ^^^ 1) ∈ AF then (if deg p == 5 then 0 else 4)
    else 2
  else
    if p ∈ AF then 0 else 2

private def unifiedBaseWt (t : Nat × Nat × Nat) : Nat :=
  if isT2TraceLambda10 t.1 t.2.1 t.2.2 then 0
  else if isT2TraceL5 t.1 t.2.1 t.2.2 then 8
  else 4

private def unifiedTraceWt (AF : Finset Nat) (deg : Nat → Nat) (t : Nat × Nat × Nat) : Nat :=
  unifiedBaseWt t + unifiedPtWt AF deg t t.1 + unifiedPtWt AF deg t t.2.1 +
    unifiedPtWt AF deg t t.2.2

private lemma caseC_nonfocal_point_trace_weight
    (AF : Finset Nat) (trSet : Finset (Nat × Nat × Nat))
    (htrSet_sub42 : trSet ⊆ allLinesPG42.toFinset)
    (deg : Nat → Nat)
    (hdeg_eq : ∀ p ∈ Finset.Icc 2 31,
      (trSet.filter (fun t => p = t.1 ∨ p = t.2.1 ∨ p = t.2.2)).card = deg p ∧
      3 ≤ deg p ∧ deg p ≤ 5)
    (u ru : Nat) (lu : List (Nat × Nat × Nat))
    (hlu_def : lu = outsideSpreadTILines.filter (fun (a, b, c) => u == a || u == b || u == c))
    (qA qB : Nat × Nat × Nat) (hlu_eq : lu = [qA, qB]) (hlu_ne : qA ≠ qB) :
    ∀ (p : Nat),
    p ∈ Finset.Icc 2 31 → p ∉ AF → (p ^^^ 1) ∉ AF →
    p >>> 1 = u →
    ((trSet.filter (fun t => p = t.1 ∨ p = t.2.1 ∨ p = t.2.2)).filter
      (fun t => t.1 = 1)).card = ru →
    let tr_p := trSet.filter (fun t => p = t.1 ∨ p = t.2.1 ∨ p = t.2.2)
    let cA := (tr_p.filter (fun t => t.1 ≠ 1 ∧ projTriple t = qA)).card
    let cB := (tr_p.filter (fun t => t.1 ≠ 1 ∧ projTriple t = qB)).card
    ru + cA + cB ≤ deg p ∧
    ∑ t ∈ tr_p, unifiedPtWt AF deg t p =
      2 * (deg p - ru - (cA + cB)) + 2 * ru := by
  intro p hp_231 hp_notA hpart_notA hp_sh hr_eq tr_p cA cB
  have hp_lo_hi := Finset.mem_Icc.mp hp_231
  have h_lam_iff_qAB : ∀ t ∈ tr_p,
      isT2TraceLambda10 t.1 t.2.1 t.2.2 = true ↔
        (t.1 ≠ 1 ∧ (projTriple t = qA ∨ projTriple t = qB)) := by
    intro t ht
    obtain ⟨ht_tr, hpt_t⟩ := Finset.mem_filter.mp ht
    constructor
    · intro hlam
      unfold isT2TraceLambda10 at hlam
      simp only [Bool.and_eq_true, bne_iff_ne] at hlam
      rcases hlam with ⟨⟨⟨h1_ne, _⟩, _⟩, hout_b⟩
      have hout : projTriple t ∈ outsideSpreadTILines := List.contains_iff_mem.mp hout_b
      have hu_in_proj : u = (projTriple t).1 ∨ u = (projTriple t).2.1 ∨ u = (projTriple t).2.2 := by
        have hs := sortedTriple_mem_iff_three (t.1 >>> 1) (t.2.1 >>> 1) (t.2.2 >>> 1) u
        dsimp [projTriple]; rw [hs]
        rcases hpt_t with hp_eq | hp_eq | hp_eq
        · rw [← hp_eq]; exact Or.inl hp_sh.symm
        · rw [← hp_eq]; exact Or.inr (Or.inl hp_sh.symm)
        · rw [← hp_eq]; exact Or.inr (Or.inr hp_sh.symm)
      have hmem_lu : projTriple t ∈ lu := by
        rw [hlu_def, List.mem_filter]
        refine ⟨hout, ?_⟩
        rcases hq : projTriple t with ⟨a, b, c⟩
        rw [hq] at hu_in_proj
        dsimp only at hu_in_proj ⊢
        simp only [Bool.or_eq_true, beq_iff_eq]
        simpa only [or_assoc] using hu_in_proj
      rw [hlu_eq, List.mem_cons, List.mem_singleton] at hmem_lu
      exact ⟨h1_ne, hmem_lu⟩
    · rintro ⟨h1_ne, hqAB⟩
      have hq_lu : projTriple t ∈ lu := by
        rw [hlu_eq, List.mem_cons, List.mem_singleton]; exact hqAB
      rw [hlu_def] at hq_lu
      have hout : projTriple t ∈ outsideSpreadTILines := (List.mem_filter.mp hq_lu).1
      obtain ⟨_, h12_lt, h23_lt, _, _⟩ :=
        linePG42_bounds_and_xor (List.mem_toFinset.mp (htrSet_sub42 ht_tr))
      unfold isT2TraceLambda10
      simp only [Bool.and_eq_true, bne_iff_ne]
      exact ⟨⟨⟨h1_ne, by omega⟩, by omega⟩, List.contains_iff_mem.mpr hout⟩
  have hdisj_AB : Disjoint (tr_p.filter (fun t => t.1 ≠ 1 ∧ projTriple t = qA))
      (tr_p.filter (fun t => t.1 ≠ 1 ∧ projTriple t = qB)) :=
    Finset.disjoint_left.mpr (fun t h1 h2 =>
      hlu_ne (((Finset.mem_filter.mp h1).2.2).symm.trans (Finset.mem_filter.mp h2).2.2))
  have hlam_card : (tr_p.filter (fun t => isT2TraceLambda10 t.1 t.2.1 t.2.2 = true)).card =
      cA + cB := by
    have hEq : tr_p.filter (fun t => isT2TraceLambda10 t.1 t.2.1 t.2.2 = true) =
        tr_p.filter (fun t => t.1 ≠ 1 ∧ projTriple t = qA) ∪
        tr_p.filter (fun t => t.1 ≠ 1 ∧ projTriple t = qB) := by
      ext t; simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨ht, hlam⟩
        obtain ⟨h1, hAB⟩ := (h_lam_iff_qAB t ht).mp hlam
        rcases hAB with hA | hB
        · exact Or.inl ⟨ht, h1, hA⟩
        · exact Or.inr ⟨ht, h1, hB⟩
      · rintro (⟨ht, h1, hA⟩ | ⟨ht, h1, hB⟩)
        · exact ⟨ht, (h_lam_iff_qAB t ht).mpr ⟨h1, Or.inl hA⟩⟩
        · exact ⟨ht, (h_lam_iff_qAB t ht).mpr ⟨h1, Or.inr hB⟩⟩
    rw [hEq, Finset.card_union_of_disjoint hdisj_AB]
  have hdisj_rad_lam : Disjoint (tr_p.filter (fun t => t.1 = 1))
      (tr_p.filter (fun t => isT2TraceLambda10 t.1 t.2.1 t.2.2 = true)) :=
    Finset.disjoint_left.mpr (fun t h1 h2 =>
      ((h_lam_iff_qAB t (Finset.mem_filter.mp h1).1).mp (Finset.mem_filter.mp h2).2).1
        (Finset.mem_filter.mp h1).2)
  have hle_deg : ru + cA + cB ≤ deg p := by
    have hc_un : (tr_p.filter (fun t => t.1 = 1) ∪
        tr_p.filter (fun t => isT2TraceLambda10 t.1 t.2.1 t.2.2 = true)).card = ru + (cA + cB) := by
      rw [Finset.card_union_of_disjoint hdisj_rad_lam, hr_eq, hlam_card]
    have hle := Finset.card_le_card (Finset.union_subset
      (Finset.filter_subset (fun t => t.1 = 1) tr_p)
      (Finset.filter_subset (fun t => isT2TraceLambda10 t.1 t.2.1 t.2.2 = true) tr_p))
    rw [hc_un, (hdeg_eq p hp_231).1] at hle; omega
  have hwt_val : ∀ t ∈ tr_p, unifiedPtWt AF deg t p =
      if isT2TraceLambda10 t.1 t.2.1 t.2.2 = true then 0 else 2 := by
    intro t _; unfold unifiedPtWt
    have hne01 : ¬(p = 0 ∨ p = 1) := by omega
    simp only [hne01, ↓reduceIte, hp_notA, hpart_notA, not_false_eq_true, and_self]
    by_cases hlam : isT2TraceLambda10 t.1 t.2.1 t.2.2 = true
    · simp [hlam]
    · simp only [hlam, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> rfl
  refine ⟨hle_deg, ?_⟩
  rw [Finset.sum_congr rfl hwt_val]
  have hadd_lam : (∑ t ∈ tr_p, if isT2TraceLambda10 t.1 t.2.1 t.2.2 = true then 0 else 2) +
      2 * (cA + cB) = 2 * deg p := by
    rw [← hlam_card]
    have hs : 2 * (tr_p.filter (fun t => isT2TraceLambda10 t.1 t.2.1 t.2.2 = true)).card =
        ∑ t ∈ tr_p, if isT2TraceLambda10 t.1 t.2.1 t.2.2 = true then 2 else 0 := by
      simp only [Finset.card_filter, Finset.mul_sum, mul_ite, mul_one, mul_zero]
    rw [hs, ← Finset.sum_add_distrib]
    have h2 : ∀ t ∈ tr_p,
        ((if isT2TraceLambda10 t.1 t.2.1 t.2.2 = true then 0 else 2) +
         (if isT2TraceLambda10 t.1 t.2.1 t.2.2 = true then 2 else 0)) = 2 := by
      intro t _; split_ifs <;> rfl
    rw [Finset.sum_congr rfl h2, Finset.sum_const, (hdeg_eq p hp_231).1, smul_eq_mul, Nat.mul_comm]
  omega

private lemma unified_trace_sum_ge_sixty_four
    (AF : Finset Nat) (trSet : Finset (Nat × Nat × Nat))
    (htrSet_sub42 : trSet ⊆ allLinesPG42.toFinset)
    (shadowCard : Nat → Nat)
    (h64_shadow_sum : 64 ≤ (∑ u ∈ Finset.Icc 1 15, shadowCard u) + ∑ t ∈ trSet, unifiedBaseWt t)
    (deg : Nat → Nat)
    (hfib : ∀ u ∈ Finset.Icc 1 15,
      shadowCard u ≤ unifiedConstFib AF deg u +
        (∑ t ∈ trSet.filter (fun t => 2 * u = t.1 ∨ 2 * u = t.2.1 ∨ 2 * u = t.2.2),
          unifiedPtWt AF deg t (2 * u)) +
        (∑ t ∈ trSet.filter (fun t => ((2 * u) ^^^ 1) = t.1 ∨ ((2 * u) ^^^ 1) = t.2.1 ∨ ((2 * u) ^^^ 1) = t.2.2),
          unifiedPtWt AF deg t ((2 * u) ^^^ 1))) :
    64 ≤ (∑ u ∈ Finset.Icc 1 15, unifiedConstFib AF deg u) +
         (∑ t ∈ trSet, unifiedTraceWt AF deg t) := by
  have hbi2_31 := biUnion_quotient_pairs_eq_Icc_2_31
  have hfib_sum := Finset.sum_le_sum hfib
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hfib_sum
  have hpt_swap :
      (∑ u ∈ Finset.Icc 1 15, ∑ t ∈ trSet.filter (fun t => 2 * u = t.1 ∨ 2 * u = t.2.1 ∨ 2 * u = t.2.2),
        unifiedPtWt AF deg t (2 * u)) +
      (∑ u ∈ Finset.Icc 1 15, ∑ t ∈ trSet.filter (fun t => ((2 * u) ^^^ 1) = t.1 ∨ ((2 * u) ^^^ 1) = t.2.1 ∨ ((2 * u) ^^^ 1) = t.2.2),
        unifiedPtWt AF deg t ((2 * u) ^^^ 1)) =
      ∑ t ∈ trSet, (unifiedPtWt AF deg t t.1 + unifiedPtWt AF deg t t.2.1 + unifiedPtWt AF deg t t.2.2) := by
    have hpw_u : ((Finset.Icc 1 15 : Finset Nat) : Set Nat).PairwiseDisjoint
        (fun u => ({2 * u, (2 * u) ^^^ 1} : Finset Nat)) := by
      intro u₁ hu₁ u₂ hu₂ hne
      rw [Finset.mem_coe] at hu₁ hu₂
      obtain ⟨h1_1, h1_15⟩ := Finset.mem_Icc.mp hu₁
      obtain ⟨h2_1, h2_15⟩ := Finset.mem_Icc.mp hu₂
      have hs1 := pair_two_mul_shift_props h1_1 h1_15
      have hs2 := pair_two_mul_shift_props h2_1 h2_15
      rw [Function.onFun, Finset.disjoint_left]
      intro p hp1 hp2
      have e1 : p >>> 1 = u₁ := by
        rcases Finset.mem_insert.mp hp1 with rfl | h
        · exact hs1.2.2.2.1
        · rw [Finset.mem_singleton.mp h]; exact hs1.2.2.2.2.2.2
      have e2 : p >>> 1 = u₂ := by
        rcases Finset.mem_insert.mp hp2 with rfl | h
        · exact hs2.2.2.2.1
        · rw [Finset.mem_singleton.mp h]; exact hs2.2.2.2.2.2.2
      exact hne (e1.symm.trans e2)
    have hsum2_31 :
        (∑ u ∈ Finset.Icc 1 15, ∑ t ∈ trSet.filter (fun t => 2 * u = t.1 ∨ 2 * u = t.2.1 ∨ 2 * u = t.2.2),
          unifiedPtWt AF deg t (2 * u)) +
        (∑ u ∈ Finset.Icc 1 15, ∑ t ∈ trSet.filter (fun t => ((2 * u) ^^^ 1) = t.1 ∨ ((2 * u) ^^^ 1) = t.2.1 ∨ ((2 * u) ^^^ 1) = t.2.2),
          unifiedPtWt AF deg t ((2 * u) ^^^ 1)) =
        ∑ p ∈ Finset.Icc 2 31, ∑ t ∈ trSet.filter (fun t => p = t.1 ∨ p = t.2.1 ∨ p = t.2.2),
          unifiedPtWt AF deg t p := by
      rw [← hbi2_31, Finset.sum_biUnion hpw_u, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun u hu => ?_)
      obtain ⟨hu1, hu15⟩ := Finset.mem_Icc.mp hu
      rw [Finset.sum_pair (pair_two_mul_shift_props hu1 hu15).1]
    rw [hsum2_31]
    have hcomm : ∑ p ∈ Finset.Icc 2 31, ∑ t ∈ trSet.filter (fun t => p = t.1 ∨ p = t.2.1 ∨ p = t.2.2),
          unifiedPtWt AF deg t p =
        ∑ t ∈ trSet, ∑ p ∈ (Finset.Icc 2 31).filter (fun p => p = t.1 ∨ p = t.2.1 ∨ p = t.2.2),
          unifiedPtWt AF deg t p := by
      simp_rw [Finset.sum_filter]; exact Finset.sum_comm
    rw [hcomm]
    refine Finset.sum_congr rfl (fun t ht => ?_)
    obtain ⟨h1_ge, h12_lt, h23_lt, h3_le, _⟩ :=
      linePG42_bounds_and_xor (List.mem_toFinset.mp (htrSet_sub42 ht))
    have hwt1_0 : unifiedPtWt AF deg t 1 = 0 := by unfold unifiedPtWt; simp
    by_cases ht1_eq : t.1 = 1
    · have hflt : (Finset.Icc 2 31).filter (fun p => p = t.1 ∨ p = t.2.1 ∨ p = t.2.2) =
          {t.2.1, t.2.2} := by
        ext p; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
      rw [hflt, Finset.sum_pair (by omega), ht1_eq, hwt1_0, zero_add]
    · have hflt : (Finset.Icc 2 31).filter (fun p => p = t.1 ∨ p = t.2.1 ∨ p = t.2.2) =
          {t.1, t.2.1, t.2.2} := by
        ext p; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
      rw [hflt, Finset.sum_insert (by simp; omega), Finset.sum_pair (by omega), add_assoc]
  have htr_unfold : ∑ t ∈ trSet, unifiedTraceWt AF deg t =
      (∑ t ∈ trSet, unifiedBaseWt t) +
      ∑ t ∈ trSet, (unifiedPtWt AF deg t t.1 + unifiedPtWt AF deg t t.2.1 + unifiedPtWt AF deg t t.2.2) := by
    dsimp [unifiedTraceWt]; simp only [add_assoc, Finset.sum_add_distrib]
  omega

private lemma contradiction_of_canonical_m4_regime
    (AF : Finset Nat) (hAF_sub_elig : AF ⊆ t2EligiblePoints.toFinset) (hAF19 : 19 ≤ AF.card)
    (trSet : Finset (Nat × Nat × Nat)) (htrSet_sub42 : trSet ⊆ allLinesPG42.toFinset)
    (htr_sub_t2 : trSet ⊆ t2CandidateTraces.toList.toFinset)
    (hdeg_m4 : ∀ p ∈ Finset.Icc 1 31,
      (trSet.filter (fun t => p = t.1 ∨ p = t.2.1 ∨ p = t.2.2)).card =
        BTree.getD 0 t2PointOuterDegTree p)
    (htr_foc_TI : ∀ t ∈ trSet,
      isT2TraceTI t.1 t.2.1 t.2.2 = true ∨ (t.1 ∉ AF ∧ t.2.1 ∉ AF ∧ t.2.2 ∉ AF))
    (h_master_unified : ∀ (deg : Nat → Nat),
      (∀ p ∈ Finset.Icc 2 31,
        (trSet.filter (fun t => p = t.1 ∨ p = t.2.1 ∨ p = t.2.2)).card = deg p ∧
        3 ≤ deg p ∧ deg p ≤ 5) →
      (∀ u ∈ Finset.Icc 1 15, 7 ≤ deg (2 * u) + deg ((2 * u) ^^^ 1)) →
      64 ≤ (∑ u ∈ Finset.Icc 1 15, unifiedConstFib AF deg u) +
           (∑ t ∈ trSet, unifiedTraceWt AF deg t)) :
    False := by
  have hquot_icc := t2QuotientPoints_toFinset_eq_Icc
  let deg4 : Nat → Nat := fun p => BTree.getD 0 t2PointOuterDegTree p
  have hdeg4_2_31 : ∀ p ∈ Finset.Icc 2 31,
      (trSet.filter (fun t => p = t.1 ∨ p = t.2.1 ∨ p = t.2.2)).card = deg4 p ∧
      3 ≤ deg4 p ∧ deg4 p ≤ 5 := by
    intro p hp
    obtain ⟨hp2, hp31⟩ := Finset.mem_Icc.mp hp
    have h35_b : ((List.range 30).all (fun i =>
        let d := BTree.getD 0 t2PointOuterDegTree (i + 2)
        Nat.ble 3 d && Nat.ble d 5)) = true := by decide
    have hd_r := List.all_eq_true.mp h35_b (p - 2) (List.mem_range.mpr (by omega))
    have hs2 : p - 2 + 2 = p := by omega
    rw [hs2] at hd_r; simp only [Bool.and_eq_true, Nat.ble_eq] at hd_r
    exact ⟨hdeg_m4 p (Finset.mem_Icc.mpr ⟨by omega, hp31⟩), hd_r.1, hd_r.2⟩
  have hdeg4_sum7 : ∀ u ∈ Finset.Icc 1 15, 7 ≤ deg4 (2 * u) + deg4 ((2 * u) ^^^ 1) :=
    fun _ hu => (fiber_u_meta_props hu).2.2.1
  have h64_u := h_master_unified deg4 hdeg4_2_31 hdeg4_sum7
  refine no_patternT2_subset_ge_nineteen AF hAF_sub_elig hAF19 trSet htr_sub_t2 hdeg_m4 htr_foc_TI ?_
  intro aMask htb
  have ha_iff : ∀ q : Nat,
      (((aMask >>> q) &&& 1) != 0) = decide (q ∈ AF) ∧
      (((aMask >>> q) &&& 1) == 0) = !decide (q ∈ AF) := by
    intro q
    obtain ⟨h1, h2⟩ := shift_and_one_eq_testBit aMask q
    rw [htb q] at h1 h2; exact ⟨h1, h2⟩
  have hconst_eq : t2ConstRhs aMask = ∑ u ∈ Finset.Icc 1 15, unifiedConstFib AF deg4 u := by
    unfold t2ConstRhs
    rw [btree_sumMap_eq_finset_sum _ t2QuotientPointsTree t2QuotientPointsTree_nodup, hquot_icc]
    refine Finset.sum_congr rfl (fun u hu => ?_)
    obtain ⟨hu1, hu15⟩ := Finset.mem_Icc.mp hu
    have hsh1 : u <<< 1 = 2 * u := by rw [Nat.shiftLeft_eq]; omega
    dsimp [unifiedConstFib, deg4]
    rw [hsh1, (ha_iff (2 * u)).1, (ha_iff ((2 * u) ^^^ 1)).1]
    by_cases h1 : (2 * u) ∈ AF <;> by_cases h2 : ((2 * u) ^^^ 1) ∈ AF <;> simp [h1, h2]
  have htr_wt_eq : ∀ t ∈ trSet,
      t2TraceWeight aMask t.1 t.2.1 t.2.2 = unifiedTraceWt AF deg4 t := by
    intro t ht
    have ht1_or_eq := (m4_m5_line_meta_props (List.mem_toFinset.mp (htrSet_sub42 ht))).1
    have hp_eq : ∀ p : Nat,
        t2PointWeightL5 aMask p =
          (if p = 0 ∨ p = 1 then 0 else if p ∉ AF ∧ (p ^^^ 1) ∉ AF then 2 else 0) ∧
        t2PointWeightRad aMask p =
          (if p = 0 ∨ p = 1 then 0 else if p ∈ AF then 0
           else if (p ^^^ 1) ∈ AF then (if deg4 p == 5 then 0 else 4) else 2) ∧
        t2PointWeightNTI aMask p =
          (if p = 0 ∨ p = 1 then 0 else if p ∈ AF then 0 else 2) := by
      intro p
      unfold t2PointWeightL5 t2PointWeightRad t2PointWeightNTI
      by_cases hp01 : p = 0 ∨ p = 1
      · rcases hp01 with rfl | rfl <;> simp
      · have hp01_b : (p == 0 || p == 1) = false := by
          rw [Bool.or_eq_false_iff, beq_eq_false_iff_ne, beq_eq_false_iff_ne]
          exact ⟨by omega, by omega⟩
        simp only [hp01, hp01_b, Bool.false_eq_true, ↓reduceIte,
          (ha_iff p).1, (ha_iff p).2, (ha_iff (p ^^^ 1)).1, (ha_iff (p ^^^ 1)).2]
        by_cases hA1 : p ∈ AF <;> by_cases hA2 : (p ^^^ 1) ∈ AF <;> simp [hA1, hA2, deg4]
    unfold t2TraceWeight unifiedTraceWt unifiedBaseWt unifiedPtWt
    rw [ht1_or_eq]
    obtain ⟨hl1, hr1, hn1⟩ := hp_eq t.1
    obtain ⟨hl2, hr2, hn2⟩ := hp_eq t.2.1
    obtain ⟨hl3, hr3, hn3⟩ := hp_eq t.2.2
    cases hlam : isT2TraceLambda10 t.1 t.2.1 t.2.2
    · cases hl5 : isT2TraceL5 t.1 t.2.1 t.2.2
      · by_cases h1 : t.1 = 1
        · rw [hr1, hr2, hr3]
          simp only [h1, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, or_true, zero_add, add_assoc]
        · have h1b : (t.1 == 1) = false := beq_eq_false_iff_ne.mpr h1
          rw [hn1, hn2, hn3]
          simp only [h1, h1b, ↓reduceIte, Bool.false_eq_true, add_assoc]
      · rw [hl1, hl2, hl3]
        simp only [↓reduceIte, Bool.false_eq_true, add_assoc]
    · simp only [↓reduceIte]
      split_ifs <;> rfl
  rw [hconst_eq, Finset.sum_congr rfl htr_wt_eq]
  exact h64_u

private lemma contradiction_of_canonical_m5_regime
    (AF : Finset Nat) (hAF_sub : AF ⊆ Finset.Icc 1 31) (hAF19 : 19 ≤ AF.card) (h1_inA : 1 ∈ AF)
    (trSet : Finset (Nat × Nat × Nat)) (htrSet_sub42 : trSet ⊆ allLinesPG42.toFinset)
    (htr_40 : trSet.card = 40)
    (hdeg_m5_raw : ∀ p ∈ Finset.Icc 1 31,
      (trSet.filter (fun t => p = t.1 ∨ p = t.2.1 ∨ p = t.2.2)).card =
        5 - (canonicalM5InnerPlanes.filter (·.contains p)).length)
    (hcand_m5_raw : ∀ t ∈ trSet,
      canonicalM5InnerPlanes.all (fun pl =>
        Nat.ble (([t.1, t.2.1, t.2.2].filter (pl.contains ·)).length) 1) = true)
    (htr_foc_TI : ∀ t ∈ trSet,
      isT2TraceTI t.1 t.2.1 t.2.2 = true ∨ (t.1 ∉ AF ∧ t.2.1 ∉ AF ∧ t.2.2 ∉ AF))
    (h_master_unified : ∀ (deg : Nat → Nat),
      (∀ p ∈ Finset.Icc 2 31,
        (trSet.filter (fun t => p = t.1 ∨ p = t.2.1 ∨ p = t.2.2)).card = deg p ∧
        3 ≤ deg p ∧ deg p ≤ 5) →
      (∀ u ∈ Finset.Icc 1 15, 7 ≤ deg (2 * u) + deg ((2 * u) ^^^ 1)) →
      64 ≤ (∑ u ∈ Finset.Icc 1 15, unifiedConstFib AF deg u) +
           (∑ t ∈ trSet, unifiedTraceWt AF deg t))
    (h_missing_TI_avoids_AF : ∀ q ∈ outsideSpreadTILines,
      let lifts := ([(0, 0, 0), (0, 1, 1), (1, 0, 1), (1, 1, 0)].map (fun x =>
        sortedTriple ((2 * q.1) ^^^ x.1) ((2 * q.2.1) ^^^ x.2.1) ((2 * q.2.2) ^^^ x.2.2)))
      lifts.toFinset \ (trSet.filter (fun t => projTriple t = q)) ⊆
        lifts.toFinset.filter (fun t => t.1 ∉ AF ∧ t.2.1 ∉ AF ∧ t.2.2 ∉ AF)) :
    False := by
  have hbi2_31 := biUnion_quotient_pairs_eq_Icc_2_31
  have hdeg_m5 : ∀ p ∈ Finset.Icc 1 31,
      (trSet.filter (fun t => p = t.1 ∨ p = t.2.1 ∨ p = t.2.2)).card =
        if p = 1 then 0 else 4 := by
    intro p hp
    rw [hdeg_m5_raw p hp, (m4_m5_point_meta_props hp).2.1]
  have htr_m5_info : ∀ t ∈ trSet,
      t.1 ≠ 1 ∧ t.2.1 ≠ 1 ∧ t.2.2 ≠ 1 ∧
      projTriple t ∉ canonicalW2Spread ∧
      isT2TraceL5 t.1 t.2.1 t.2.2 = false ∧
      ((isT2TraceTI t.1 t.2.1 t.2.2 = true ∧ isT2TraceLambda10 t.1 t.2.1 t.2.2 = true ∧
          projTriple t ∈ outsideSpreadTILines) ∨
       (isT2TraceTI t.1 t.2.1 t.2.2 = false ∧ isT2TraceLambda10 t.1 t.2.1 t.2.2 = false ∧
          projTriple t ∈ nonTILinesPG32)) := by
    intro t ht
    have ht42 := List.mem_toFinset.mp (htrSet_sub42 ht)
    have hc := hcand_m5_raw t ht
    rw [(m4_m5_line_meta_props ht42).2.2] at hc
    simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hc
    rcases hc with ⟨⟨⟨h1, h2⟩, h3⟩, hsp_f⟩
    have hnot_sp : projTriple t ∉ canonicalW2Spread := fun hm => by
      rw [List.contains_iff_mem.mpr hm] at hsp_f; cases hsp_f
    cases hti : isT2TraceTI t.1 t.2.1 t.2.2
    · obtain ⟨_, _, _, _, _, _, hnlam, hnl5, hnti⟩ := linePG42_nti_info ht42 hti
      exact ⟨h1, h2, h3, hnot_sp, hnl5, Or.inr ⟨rfl, hnlam, hnti⟩⟩
    · obtain ⟨_, _, _, hlam_iff, hl5_iff, hor⟩ := linePG42_ti_nonrad_info ht42 hti h1
      have hl5_f : isT2TraceL5 t.1 t.2.1 t.2.2 = false := hl5_iff.trans hsp_f
      rcases hor with hlam | hsp_t
      · exact ⟨h1, h2, h3, hnot_sp, hl5_f,
          Or.inl ⟨rfl, hlam, List.contains_iff_mem.mp (hlam_iff.symm.trans hlam)⟩⟩
      · rw [hsp_f] at hsp_t; cases hsp_t
  let cap : Nat → Nat := fun u =>
    if 1 ≤ u ∧ u ≤ 15 then
      (if 2 * u ∈ AF then 0 else 1) + (if ((2 * u) ^^^ 1) ∈ AF then 0 else 1)
    else 0
  have h64_m5 : 64 ≤ 8 * ((Finset.Icc 1 15).filter (fun u => cap u = 2)).card +
      10 * (trSet.filter (fun t => isT2TraceTI t.1 t.2.1 t.2.2 = false)).card := by
    let deg5 : Nat → Nat := fun _ => 4
    have hdeg5_2_31 : ∀ p ∈ Finset.Icc 2 31,
        (trSet.filter (fun t => p = t.1 ∨ p = t.2.1 ∨ p = t.2.2)).card = deg5 p ∧
        3 ≤ deg5 p ∧ deg5 p ≤ 5 := by
      intro p hp
      obtain ⟨hp2, hp31⟩ := Finset.mem_Icc.mp hp
      have h := hdeg_m5 p (Finset.mem_Icc.mpr ⟨by omega, hp31⟩)
      simp only [show p ≠ 1 by omega, ↓reduceIte] at h
      exact ⟨h, by decide, by decide⟩
    have h64_u := h_master_unified deg5 hdeg5_2_31 (fun _ _ => by decide)
    have hconst5 : ∑ u ∈ Finset.Icc 1 15, unifiedConstFib AF deg5 u =
        8 * ((Finset.Icc 1 15).filter (fun u => cap u = 2)).card := by
      have h_each : ∀ u ∈ Finset.Icc 1 15,
          unifiedConstFib AF deg5 u = if cap u = 2 then 8 else 0 := by
        intro u hu
        obtain ⟨hu1, hu15⟩ := Finset.mem_Icc.mp hu
        unfold unifiedConstFib; dsimp [cap, deg5]
        simp only [hu1, hu15, and_self, ↓reduceIte]
        by_cases h1 : (2 * u) ∈ AF <;> by_cases h2 : ((2 * u) ^^^ 1) ∈ AF <;> simp [h1, h2]
      rw [Finset.sum_congr rfl h_each]
      simp only [Finset.card_filter, Finset.mul_sum, mul_ite, mul_one, mul_zero]
    have htr_wt5 : ∑ t ∈ trSet, unifiedTraceWt AF deg5 t =
        10 * (trSet.filter (fun t => isT2TraceTI t.1 t.2.1 t.2.2 = false)).card := by
      have h_each : ∀ t ∈ trSet, unifiedTraceWt AF deg5 t =
          if isT2TraceTI t.1 t.2.1 t.2.2 = false then 10 else 0 := by
        intro t ht
        obtain ⟨h1, h2, h3, _, hl5_f, hsplit⟩ := htr_m5_info t ht
        obtain ⟨h1_lo, h12, h23, _, _⟩ :=
          linePG42_bounds_and_xor (List.mem_toFinset.mp (htrSet_sub42 ht))
        have h1_gt0 : t.1 ≠ 0 := by omega
        have h2_gt0 : t.2.1 ≠ 0 := by omega
        have h3_gt0 : t.2.2 ≠ 0 := by omega
        rcases hsplit with ⟨hti_t, hlam_t, _⟩ | ⟨hti_f, hlam_f, _⟩
        · unfold unifiedTraceWt unifiedBaseWt unifiedPtWt
          simp [hti_t, hlam_t]
        · rcases htr_foc_TI t ht with hti_t | ⟨hnA1, hnA2, hnA3⟩
          · rw [hti_t] at hti_f; cases hti_f
          · unfold unifiedTraceWt unifiedBaseWt unifiedPtWt
            simp [hti_f, hlam_f, hl5_f, h1, h2, h3, h1_gt0, h2_gt0, h3_gt0, hnA1, hnA2, hnA3]
      rw [Finset.sum_congr rfl h_each]
      simp only [Finset.card_filter, Finset.mul_sum, mul_ite, mul_one, mul_zero]
    rw [hconst5, htr_wt5] at h64_u; exact h64_u
  let uCnt : (Nat × Nat × Nat) → Nat := fun q =>
    if q ∈ outsideSpreadTILines then 4 - (trSet.filter (fun t => projTriple t = q)).card else 0
  let wCnt : (Nat × Nat × Nat) → Nat := fun q =>
    if q ∈ nonTILinesPG32 then (trSet.filter (fun t => projTriple t = q)).card else 0
  have h_lifts_avoid_AF_le : ∀ q ∈ allLinesPG32,
      let lifts := ([(0, 0, 0), (0, 1, 1), (1, 0, 1), (1, 1, 0)].map (fun x =>
        sortedTriple ((2 * q.1) ^^^ x.1) ((2 * q.2.1) ^^^ x.2.1) ((2 * q.2.2) ^^^ x.2.2)))
      lifts.Nodup ∧ lifts.toFinset.card = 4 ∧
      trSet.filter (fun t => projTriple t = q) ⊆ lifts.toFinset ∧
      (lifts.toFinset.filter (fun t => t.1 ∉ AF ∧ t.2.1 ∉ AF ∧ t.2.2 ∉ AF)).card ≤
        maxPreimageLinesOver (cap q.1) (cap q.2.1) (cap q.2.2) := by
    rintro ⟨a, b, c⟩ hq32 lifts
    let lifts_abc := [(0, 0, 0), (0, 1, 1), (1, 0, 1), (1, 1, 0)].map (fun x =>
      sortedTriple ((2 * a) ^^^ x.1) ((2 * b) ^^^ x.2.1) ((2 * c) ^^^ x.2.2))
    change lifts_abc.Nodup ∧ lifts_abc.toFinset.card = 4 ∧
      trSet.filter (fun t => projTriple t = (a, b, c)) ⊆ lifts_abc.toFinset ∧
      (lifts_abc.toFinset.filter (fun t => t.1 ∉ AF ∧ t.2.1 ∉ AF ∧ t.2.2 ∉ AF)).card ≤
        maxPreimageLinesOver (cap a) (cap b) (cap c)
    have hb_q := allLinesPG32_entry_bounds hq32
    have hpre := List.all_eq_true.mp preimage_four_lines_of_pg32_bool (a, b, c) hq32
    dsimp only at hpre hb_q
    rw [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hpre
    have hlifts_card4 : lifts_abc.toFinset.card = 4 := by
      rw [List.toFinset_card_of_nodup hpre.1]; rfl
    have htr_sub_lifts : trSet.filter (fun t => projTriple t = (a, b, c)) ⊆ lifts_abc.toFinset := by
      intro t ht
      obtain ⟨ht_tr, hproj⟩ := Finset.mem_filter.mp ht
      dsimp only [lifts_abc]
      rw [List.mem_toFinset, ← hpre.2, List.mem_filter, Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
      exact ⟨List.mem_toFinset.mp (htrSet_sub42 ht_tr), ⟨(htr_m5_info t ht_tr).1, hproj⟩⟩
    let mOf : Nat → Nat := fun u =>
      (if 2 * u ∈ AF then 0 else 1) + 2 * (if ((2 * u) ^^^ 1) ∈ AF then 0 else 1)
    have hm_lt4 : ∀ u : Nat, mOf u < 4 := by intro u; dsimp [mOf]; split_ifs <;> omega
    have hm_cap : ∀ u : Nat, 1 ≤ u → u ≤ 15 →
        ((mOf u) &&& 1) + (((mOf u) >>> 1) &&& 1) = cap u ∧
        ((((mOf u) >>> 0) &&& 1) == 1) = decide (((2 * u) ^^^ 0) ∉ AF) ∧
        ((((mOf u) >>> 1) &&& 1) == 1) = decide (((2 * u) ^^^ 1) ∉ AF) := by
      intro u hu1 hu15; dsimp [mOf, cap]
      simp only [hu1, hu15, and_self, ↓reduceIte, nat_xor_zero]
      by_cases h0 : (2 * u) ∈ AF <;> by_cases h1 : ((2 * u) ^^^ 1) ∈ AF <;>
        simp [h0, h1]
    have hm_row := List.all_eq_true.mp
      (List.all_eq_true.mp (List.all_eq_true.mp mask64_preimage_bound_bool
        (mOf a) (List.mem_range.mpr (hm_lt4 a)))
        (mOf b) (List.mem_range.mpr (hm_lt4 b)))
      (mOf c) (List.mem_range.mpr (hm_lt4 c))
    dsimp only at hm_row; rw [decide_eq_true_eq] at hm_row
    obtain ⟨hca, ha0, ha1⟩ := hm_cap a hb_q.1 hb_q.2.1
    obtain ⟨hcb, hb0, hb1⟩ := hm_cap b hb_q.2.2.1 hb_q.2.2.2.1
    obtain ⟨hcc, hc0, hc1⟩ := hm_cap c hb_q.2.2.2.2.1 hb_q.2.2.2.2.2.1
    rw [hca, hcb, hcc] at hm_row
    refine ⟨hpre.1, hlifts_card4, htr_sub_lifts, ?_⟩
    let pats : List (Nat × Nat × Nat) := [(0, 0, 0), (0, 1, 1), (1, 0, 1), (1, 1, 0)]
    have hpats_nd : pats.Nodup := by decide
    let fltPats := pats.filter (fun x =>
      (((mOf a >>> x.1) &&& 1) == 1) &&
      (((mOf b >>> x.2.1) &&& 1) == 1) &&
      (((mOf c >>> x.2.2) &&& 1) == 1))
    rw [← List.toFinset_card_of_nodup (List.Nodup.filter _ hpats_nd)] at hm_row
    refine (Finset.card_le_card_of_injOn
      (fun t => if ht : t ∈ lifts_abc.toFinset then
        Classical.choose (List.mem_map.mp (List.mem_toFinset.mp ht)) else (9, 9, 9)) ?_ ?_).trans hm_row
    · intro t ht
      rw [Finset.mem_coe] at ht
      obtain ⟨ht_l, hn1, hn2, hn3⟩ := Finset.mem_filter.mp ht
      simp only [ht_l, ↓reduceDIte]
      have hspec := Classical.choose_spec (List.mem_map.mp (List.mem_toFinset.mp ht_l))
      let pat := Classical.choose (List.mem_map.mp (List.mem_toFinset.mp ht_l))
      have hpat_mem : pat ∈ pats := hspec.1
      have hst_eq : sortedTriple ((2 * a) ^^^ pat.1) ((2 * b) ^^^ pat.2.1) ((2 * c) ^^^ pat.2.2) = t := hspec.2
      have hs_iff := sortedTriple_mem_iff_three
        ((2 * a) ^^^ pat.1) ((2 * b) ^^^ pat.2.1) ((2 * c) ^^^ pat.2.2)
      rw [hst_eq] at hs_iff
      have hna : ((2 * a) ^^^ pat.1) ∉ AF := by
        rcases (hs_iff _).mpr (Or.inl rfl) with e | e | e <;> rw [e] <;> assumption
      have hnb : ((2 * b) ^^^ pat.2.1) ∉ AF := by
        rcases (hs_iff _).mpr (Or.inr (Or.inl rfl)) with e | e | e <;> rw [e] <;> assumption
      have hnc : ((2 * c) ^^^ pat.2.2) ∉ AF := by
        rcases (hs_iff _).mpr (Or.inr (Or.inr rfl)) with e | e | e <;> rw [e] <;> assumption
      change pat ∈ fltPats.toFinset
      rw [List.mem_toFinset]; dsimp [fltPats]; rw [List.mem_filter]
      refine ⟨hpat_mem, ?_⟩
      dsimp [pats] at hpat_mem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpat_mem
      rcases hpat_mem with h | h | h | h
      · rw [h] at hna hnb hnc ⊢; dsimp only at hna hnb hnc ⊢
        rw [ha0, hb0, hc0]; simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨hna, hnb⟩, hnc⟩
      · rw [h] at hna hnb hnc ⊢; dsimp only at hna hnb hnc ⊢
        rw [ha0, hb1, hc1]; simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨hna, hnb⟩, hnc⟩
      · rw [h] at hna hnb hnc ⊢; dsimp only at hna hnb hnc ⊢
        rw [ha1, hb0, hc1]; simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨hna, hnb⟩, hnc⟩
      · rw [h] at hna hnb hnc ⊢; dsimp only at hna hnb hnc ⊢
        rw [ha1, hb1, hc0]; simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨hna, hnb⟩, hnc⟩
    · intro t₁ ht₁ t₂ ht₂ heq
      rw [Finset.mem_coe] at ht₁ ht₂
      have hl₁ := (Finset.mem_filter.mp ht₁).1
      have hl₂ := (Finset.mem_filter.mp ht₂).1
      simp only [hl₁, hl₂, ↓reduceDIte] at heq
      have hs₁ := (Classical.choose_spec (List.mem_map.mp (List.mem_toFinset.mp hl₁))).2
      have hs₂ := (Classical.choose_spec (List.mem_map.mp (List.mem_toFinset.mp hl₂))).2
      rw [← hs₁, ← hs₂, heq]
  have hfeas : BetaFlatProfileFeasible cap := by
    refine ⟨?_, ?_, ?_, uCnt, wCnt, ?_, ?_, ?_, ?_⟩
    · intro i hi; dsimp [cap]
      rcases hi with rfl | hgt
      · simp
      · have hnot : ¬(1 ≤ i ∧ i ≤ 15) := by omega
        simp only [hnot, ↓reduceIte]
    · intro i hi; dsimp [cap]
      obtain ⟨h1, h15⟩ := Finset.mem_Icc.mp hi
      simp only [h1, h15, and_self, ↓reduceIte]; split_ifs <;> omega
    · have hpw_u : ((Finset.Icc 1 15 : Finset Nat) : Set Nat).PairwiseDisjoint
          (fun u => ({2 * u, (2 * u) ^^^ 1} : Finset Nat)) := by
        intro u₁ hu₁ u₂ hu₂ hne
        rw [Finset.mem_coe] at hu₁ hu₂
        obtain ⟨h1_1, h1_15⟩ := Finset.mem_Icc.mp hu₁
        obtain ⟨h2_1, h2_15⟩ := Finset.mem_Icc.mp hu₂
        have hs1 := pair_two_mul_shift_props h1_1 h1_15
        have hs2 := pair_two_mul_shift_props h2_1 h2_15
        rw [Function.onFun, Finset.disjoint_left]
        intro p hp1 hp2
        have e1 : p >>> 1 = u₁ := by
          rcases Finset.mem_insert.mp hp1 with rfl | h
          · exact hs1.2.2.2.1
          · rw [Finset.mem_singleton.mp h]; exact hs1.2.2.2.2.2.2
        have e2 : p >>> 1 = u₂ := by
          rcases Finset.mem_insert.mp hp2 with rfl | h
          · exact hs2.2.2.2.1
          · rw [Finset.mem_singleton.mp h]; exact hs2.2.2.2.2.2.2
        exact hne (e1.symm.trans e2)
      have hsum_cap : ∑ u ∈ Finset.Icc 1 15, cap u =
          ((Finset.Icc 2 31).filter (· ∉ AF)).card := by
        rw [← hbi2_31, Finset.filter_biUnion,
          Finset.card_biUnion (fun u₁ hu₁ u₂ hu₂ hne =>
            Finset.disjoint_filter_filter (hpw_u hu₁ hu₂ hne))]
        refine Finset.sum_congr rfl (fun u hu => ?_)
        obtain ⟨hu1, hu15⟩ := Finset.mem_Icc.mp hu
        dsimp [cap]; simp only [hu1, hu15, and_self, ↓reduceIte]
        have hne_p := (pair_two_mul_shift_props hu1 hu15).1
        by_cases h1 : (2 * u) ∈ AF <;> by_cases h2 : ((2 * u) ^^^ 1) ∈ AF
        · rw [show ({2 * u, (2 * u) ^^^ 1} : Finset Nat).filter (· ∉ AF) = ∅ by
            ext z; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
              Finset.notMem_empty, iff_false, not_and, not_not]
            rintro (rfl | rfl) <;> assumption]; simp [h1, h2]
        · rw [show ({2 * u, (2 * u) ^^^ 1} : Finset Nat).filter (· ∉ AF) = {(2 * u) ^^^ 1} by
            ext z; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun ⟨h, hn⟩ => by rcases h with rfl | rfl; exact absurd h1 hn; rfl,
              fun h => by subst h; exact ⟨Or.inr rfl, h2⟩⟩]; simp [h1, h2]
        · rw [show ({2 * u, (2 * u) ^^^ 1} : Finset Nat).filter (· ∉ AF) = {2 * u} by
            ext z; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun ⟨h, hn⟩ => by rcases h with rfl | rfl; rfl; exact absurd h2 hn,
              fun h => by subst h; exact ⟨Or.inl rfl, h1⟩⟩]; simp [h1, h2]
        · rw [show ({2 * u, (2 * u) ^^^ 1} : Finset Nat).filter (· ∉ AF) = {2 * u, (2 * u) ^^^ 1} by
            ext z; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun h => h.1, fun h => by rcases h with rfl | rfl <;> exact ⟨by simp, by assumption⟩⟩,
            Finset.card_pair hne_p]; simp [h1, h2]
      have hAF_er_sub : AF.erase 1 ⊆ (Finset.Icc 2 31).filter (· ∈ AF) := by
        intro p hp
        obtain ⟨hp_ne1, hpA⟩ := Finset.mem_erase.mp hp
        obtain ⟨hp1, hp31⟩ := Finset.mem_Icc.mp (hAF_sub hpA)
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hp31⟩, hpA⟩
      have hge18 : 18 ≤ ((Finset.Icc 2 31).filter (· ∈ AF)).card := by
        have h1_AF : 1 ∈ AF := h1_inA
        have hc := Finset.card_erase_of_mem h1_AF
        have hle := Finset.card_le_card hAF_er_sub
        omega
      have h30 : ((Finset.Icc 2 31).filter (· ∈ AF)).card +
          ((Finset.Icc 2 31).filter (· ∉ AF)).card = (Finset.Icc 2 31).card :=
        Finset.card_filter_add_card_filter_not (· ∈ AF)
      have hc30 : (Finset.Icc 2 31).card = 30 := by decide
      omega
    · intro q hq_out
      have hq32 : q ∈ allLinesPG32 := (outsideSpreadTI_meta_props hq_out).1
      obtain ⟨_, hl4, hsub_l, hle_max⟩ := h_lifts_avoid_AF_le q hq32
      dsimp [uCnt]; simp only [hq_out, ↓reduceIte]
      rw [← hl4, ← Finset.inter_eq_left.mpr hsub_l, ← Finset.card_sdiff]
      exact (Finset.card_le_card (h_missing_TI_avoids_AF q hq_out)).trans hle_max
    · intro q hq_nti
      have hq_m := nonTILinesPG32_meta_props hq_nti
      have hq32 : q ∈ allLinesPG32 := hq_m.1
      obtain ⟨_, _, hsub_l, hle_max⟩ := h_lifts_avoid_AF_le q hq32
      dsimp [wCnt]; simp only [hq_nti, ↓reduceIte]
      refine (Finset.card_le_card ?_).trans hle_max
      intro t ht
      refine Finset.mem_filter.mpr ⟨hsub_l ht, ?_⟩
      obtain ⟨ht_tr, hproj⟩ := Finset.mem_filter.mp ht
      rcases htr_foc_TI t ht_tr with hti_t | hdisjA
      · exfalso
        rcases (htr_m5_info t ht_tr).2.2.2.2.2 with ⟨_, _, hout⟩ | ⟨hti_f, _, _⟩
        · rw [hproj] at hout
          have hnot := hq_m.2
          rw [List.contains_iff_mem.mpr hout] at hnot; cases hnot
        · rw [hti_t] at hti_f; cases hti_f
      · exact hdisjA
    · intro u hu
      obtain ⟨hu1, hu15⟩ := Finset.mem_Icc.mp hu
      let out_u := outsideSpreadTILines.toFinset.filter (fun q => u = q.1 ∨ u = q.2.1 ∨ u = q.2.2)
      let nti_u := nonTILinesPG32.toFinset.filter (fun q => u = q.1 ∨ u = q.2.1 ∨ u = q.2.2)
      have hout_u_2 : out_u.card = 2 := by
        have hlen2 := (outsideSpreadTI_fiber_u_props hu).1
        let lu := outsideSpreadTILines.filter (fun (a, b, c) => u == a || u == b || u == c)
        have hnd_lu : lu.Nodup := List.Nodup.filter _ outsideSpreadTILines_nodup
        have hEq : out_u = lu.toFinset := by
          ext ⟨a, b, c⟩; simp only [out_u, lu, Finset.mem_filter, List.mem_toFinset,
            List.mem_filter, Bool.or_eq_true, beq_iff_eq, or_assoc]
        rw [hEq, List.toFinset_card_of_nodup hnd_lu]; exact hlen2
      have hle4_out : ∀ q ∈ out_u, (trSet.filter (fun t => projTriple t = q)).card ≤ 4 := by
        intro q hq
        have hq_out := List.mem_toFinset.mp (Finset.mem_filter.mp hq).1
        have hq32 := (outsideSpreadTI_meta_props hq_out).1
        obtain ⟨_, hl4, hsub_l, _⟩ := h_lifts_avoid_AF_le q hq32
        rw [← hl4]; exact Finset.card_le_card hsub_l
      have hu_sum_add : (∑ q ∈ out_u, uCnt q) +
          (∑ q ∈ out_u, (trSet.filter (fun t => projTriple t = q)).card) = 8 := by
        rw [← Finset.sum_add_distrib]
        have h4 : ∀ q ∈ out_u, uCnt q + (trSet.filter (fun t => projTriple t = q)).card = 4 := by
          intro q hq
          have hq_out := List.mem_toFinset.mp (Finset.mem_filter.mp hq).1
          have hle := hle4_out q hq
          dsimp [uCnt]; simp only [hq_out, ↓reduceIte]; omega
        rw [Finset.sum_congr rfl h4, Finset.sum_const, hout_u_2]; rfl
      let tr_u := trSet.filter (fun t =>
        u = (projTriple t).1 ∨ u = (projTriple t).2.1 ∨ u = (projTriple t).2.2)
      have htr_u_8 : tr_u.card = 8 := by
        let tr_p1 := trSet.filter (fun t => 2 * u = t.1 ∨ 2 * u = t.2.1 ∨ 2 * u = t.2.2)
        let tr_p2 := trSet.filter (fun t => ((2 * u) ^^^ 1) = t.1 ∨ ((2 * u) ^^^ 1) = t.2.1 ∨ ((2 * u) ^^^ 1) = t.2.2)
        have hsh := pair_two_mul_shift_props hu1 hu15
        have hc1 : tr_p1.card = 4 := by
          have h := hdeg_m5 (2 * u) (Finset.mem_Icc.mpr ⟨by omega, hsh.2.2.1⟩)
          simp only [show 2 * u ≠ 1 by omega, ↓reduceIte] at h; exact h
        have hc2 : tr_p2.card = 4 := by
          have h := hdeg_m5 ((2 * u) ^^^ 1) (Finset.mem_Icc.mpr ⟨by omega, hsh.2.2.2.2.2.1⟩)
          simp only [show ((2 * u) ^^^ 1) ≠ 1 by omega, ↓reduceIte] at h; exact h
        have hEq : tr_u = tr_p1 ∪ tr_p2 ∧ Disjoint tr_p1 tr_p2 := by
          constructor
          · ext t; simp only [tr_u, tr_p1, tr_p2, Finset.mem_union, Finset.mem_filter]
            constructor
            · rintro ⟨ht_tr, hu_q⟩
              have hex_u := (linePG42_extra_at_u (List.mem_toFinset.mp (htrSet_sub42 ht_tr)) hu).2
                (htr_m5_info t ht_tr).1
              rcases hex_u.2.2.1.mp hu_q with h1 | h2
              · exact Or.inl ⟨ht_tr, h1⟩
              · exact Or.inr ⟨ht_tr, h2⟩
            · rintro (⟨ht_tr, h1⟩ | ⟨ht_tr, h2⟩)
              · exact ⟨ht_tr, ((linePG42_extra_at_u (List.mem_toFinset.mp (htrSet_sub42 ht_tr)) hu).2
                  (htr_m5_info t ht_tr).1).2.2.1.mpr (Or.inl h1)⟩
              · exact ⟨ht_tr, ((linePG42_extra_at_u (List.mem_toFinset.mp (htrSet_sub42 ht_tr)) hu).2
                  (htr_m5_info t ht_tr).1).2.2.1.mpr (Or.inr h2)⟩
          · rw [Finset.disjoint_left]
            intro t h1 h2
            obtain ⟨ht_tr, hp1⟩ := Finset.mem_filter.mp h1
            exact ((linePG42_extra_at_u (List.mem_toFinset.mp (htrSet_sub42 ht_tr)) hu).2
              (htr_m5_info t ht_tr).1).2.1 ⟨hp1, (Finset.mem_filter.mp h2).2⟩
        rw [hEq.1, Finset.card_union_of_disjoint hEq.2, hc1, hc2]
      have hout_nti_disj : Disjoint out_u nti_u := by
        rw [Finset.disjoint_left]; intro q h1 h2
        have hq_out := List.mem_toFinset.mp (Finset.mem_filter.mp h1).1
        have hq_nti := List.mem_toFinset.mp (Finset.mem_filter.mp h2).1
        have hnot := (outsideSpreadTI_meta_props hq_out).2.1
        rw [List.contains_iff_mem.mpr hq_nti] at hnot; cases hnot
      have htr_u_bi : tr_u = (out_u ∪ nti_u).biUnion (fun q => trSet.filter (fun t => projTriple t = q)) := by
        ext t
        simp only [tr_u, out_u, nti_u, Finset.mem_biUnion, Finset.mem_union, Finset.mem_filter,
          List.mem_toFinset]
        constructor
        · rintro ⟨ht_tr, hu_q⟩
          rcases (htr_m5_info t ht_tr).2.2.2.2.2 with ⟨_, _, hout⟩ | ⟨_, _, hnti⟩
          · exact ⟨projTriple t, Or.inl ⟨hout, hu_q⟩, ht_tr, rfl⟩
          · exact ⟨projTriple t, Or.inr ⟨hnti, hu_q⟩, ht_tr, rfl⟩
        · rintro ⟨q, (⟨_, hu_q⟩ | ⟨_, hu_q⟩), ht_tr, rfl⟩ <;> exact ⟨ht_tr, hu_q⟩
      have hpw_proj : ((out_u ∪ nti_u : Finset (Nat × Nat × Nat)) : Set (Nat × Nat × Nat)).PairwiseDisjoint
          (fun q => trSet.filter (fun t => projTriple t = q)) := by
        intro q₁ _ q₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]; intro t h1 h2
        exact hne (((Finset.mem_filter.mp h1).2).symm.trans (Finset.mem_filter.mp h2).2)
      have h8_split : (∑ q ∈ out_u, (trSet.filter (fun t => projTriple t = q)).card) +
          (∑ q ∈ nti_u, wCnt q) = 8 := by
        have hw_eq : ∑ q ∈ nti_u, wCnt q =
            ∑ q ∈ nti_u, (trSet.filter (fun t => projTriple t = q)).card := by
          refine Finset.sum_congr rfl (fun q hq => ?_)
          have hq_nti := List.mem_toFinset.mp (Finset.mem_filter.mp hq).1
          dsimp [wCnt]; simp [hq_nti]
        rw [hw_eq, ← Finset.sum_union hout_nti_disj, ← Finset.card_biUnion hpw_proj, ← htr_u_bi, htr_u_8]
      change (∑ q ∈ out_u, uCnt q) = ∑ q ∈ nti_u, wCnt q
      omega
    · have hout_10 : outsideSpreadTILines.toFinset.card = 10 := by decide
      let tr_TI := trSet.filter (fun t => isT2TraceTI t.1 t.2.1 t.2.2 = true)
      let tr_NTI := trSet.filter (fun t => isT2TraceTI t.1 t.2.1 t.2.2 = false)
      have htr_part40 : tr_TI.card + tr_NTI.card = 40 := by
        have hc : tr_TI.card + (trSet.filter (fun t => ¬(isT2TraceTI t.1 t.2.1 t.2.2 = true))).card =
            trSet.card := Finset.card_filter_add_card_filter_not _
        have hEq : trSet.filter (fun t => ¬(isT2TraceTI t.1 t.2.1 t.2.2 = true)) = tr_NTI := by
          ext t; simp only [tr_NTI, Finset.mem_filter]; cases isT2TraceTI t.1 t.2.1 t.2.2 <;> simp
        rw [hEq, htr_40] at hc; exact hc
      have htr_TI_bi : tr_TI = outsideSpreadTILines.toFinset.biUnion
          (fun q => trSet.filter (fun t => projTriple t = q)) := by
        ext t
        simp only [tr_TI, Finset.mem_biUnion, Finset.mem_filter, List.mem_toFinset]
        constructor
        · rintro ⟨ht_tr, hti_t⟩
          rcases (htr_m5_info t ht_tr).2.2.2.2.2 with ⟨_, _, hout⟩ | ⟨hti_f, _, _⟩
          · exact ⟨projTriple t, hout, ht_tr, rfl⟩
          · rw [hti_t] at hti_f; cases hti_f
        · rintro ⟨q, hq_out, ht_tr, rfl⟩
          refine ⟨ht_tr, ?_⟩
          rcases (htr_m5_info t ht_tr).2.2.2.2.2 with ⟨hti_t, _, _⟩ | ⟨_, _, hnti⟩
          · exact hti_t
          · exfalso
            have hnot := (outsideSpreadTI_meta_props hq_out).2.1
            rw [List.contains_iff_mem.mpr hnti] at hnot; cases hnot
      have hpw_out : ((outsideSpreadTILines.toFinset : Finset (Nat × Nat × Nat)) : Set (Nat × Nat × Nat)).PairwiseDisjoint
          (fun q => trSet.filter (fun t => projTriple t = q)) := by
        intro q₁ _ q₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]; intro t h1 h2
        exact hne (((Finset.mem_filter.mp h1).2).symm.trans (Finset.mem_filter.mp h2).2)
      have hsum_uCnt_eq : (∑ q ∈ outsideSpreadTILines.toFinset, uCnt q) + tr_TI.card = 40 := by
        rw [htr_TI_bi, Finset.card_biUnion hpw_out, ← Finset.sum_add_distrib]
        have h4 : ∀ q ∈ outsideSpreadTILines.toFinset,
            uCnt q + (trSet.filter (fun t => projTriple t = q)).card = 4 := by
          intro q hq
          have hq_out := List.mem_toFinset.mp hq
          have hq32 := (outsideSpreadTI_meta_props hq_out).1
          obtain ⟨_, hl4, hsub_l, _⟩ := h_lifts_avoid_AF_le q hq32
          have hle : (trSet.filter (fun t => projTriple t = q)).card ≤ 4 := by
            rw [← hl4]; exact Finset.card_le_card hsub_l
          dsimp [uCnt]; simp only [hq_out, ↓reduceIte]; omega
        rw [Finset.sum_congr rfl h4, Finset.sum_const, hout_10]; rfl
      have huCnt_eq_NTI : ∑ q ∈ outsideSpreadTILines.toFinset, uCnt q = tr_NTI.card := by omega
      rw [huCnt_eq_NTI]
      dsimp [tr_NTI] at h64_m5 ⊢
      omega
  exact no_betaFlat_profile_le_twelve cap hfeas

/-- **Non-Spanning Hyperplane-Section Lower Bound (`45 ≤ |𝒳_H|`)**:
every hyperplane section `𝒦` in `PG(5, 2)` whose focal points do not span `H` has at least `45`
non-focal points, improving Kurz (`arXiv:2611.30333v1`, Proposition 6.9) from `41` to `45`. -/
theorem card_nonFocalPoints_ge_forty_five_of_span_ne_top {H : Type*} [AddCommGroup H]
    [Module (ZMod 2) H] [Fintype H] [DecidableEq H]
    (𝒦 : HyperplaneSection H)
    (hns : Submodule.span (ZMod 2) (focalPoints 𝒦 : Set H) ≠ ⊤) :
    45 ≤ (nonFocalPoints 𝒦).card := by
  by_contra hlt45
  have hle44 : (nonFocalPoints 𝒦).card ≤ 44 := by omega
  let F := Submodule.span (ZMod 2) (focalPoints 𝒦 : Set H)
  have h63 := card_nonFocalPoints_add_card_focalPoints 𝒦
  have hfoc19 : 19 ≤ (focalPoints 𝒦).card := by omega
  obtain ⟨hF5, ωF, r, ψ, hr0, hrad, horth, hψr, hψω, hcanon⟩ :=
    exists_canonical_m4_or_m5_coords 𝒦 hns hle44
  let IB := innerBlocks 𝒦 F
  let OB := outerBlocks 𝒦 F
  let AF := focalBitSet 𝒦 F ψ
  let HF := Finset.univ.filter (fun a : H => a ∉ F)
  have hOB40 : OB.card = 40 := (card_inner_and_outer_blocks 𝒦 hF5).2
  have hAF_card : AF.card = (focalPoints 𝒦).card :=
    card_focalBitSet 𝒦 F (fun _ hq => Submodule.subset_span hq) ψ
  have hAF19 : 19 ≤ AF.card := by omega
  have hHF32 : HF.card = 32 := by
    have hH64 : (Finset.univ : Finset H).card = 64 := by
      rw [Finset.card_univ, card_eq_two_pow_finrank H, 𝒦.dim_eq_six]; rfl
    have hF32 : (Finset.univ.filter (fun a : H => a ∈ F)).card = 32 := by
      have h31 := card_submodule_nonzero F
      rw [hF5] at h31
      have h0F : (0 : H) ∈ Finset.univ.filter (fun a : H => a ∈ F) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, F.zero_mem⟩
      have her : (Finset.univ.filter (fun a : H => a ∈ F)).erase 0 =
          (Finset.univ.erase (0 : H)).filter (· ∈ F) := by
        ext x; simp [Finset.mem_erase, Finset.mem_filter]
      have hc := Finset.card_erase_of_mem h0F
      rw [her] at hc; omega
    have htot : (Finset.univ.filter (fun a : H => a ∈ F)).card + HF.card =
        (Finset.univ : Finset H).card :=
      Finset.card_filter_add_card_filter_not (fun a : H => a ∈ F)
    omega
  have h_ob_trace : ∀ B ∈ OB, ∃ t ∈ allLinesPG42, ({t.1, t.2.1, t.2.2} : Finset Nat) = bitSet ψ B := by
    intro B hB
    obtain ⟨hBk, hnot⟩ := Finset.mem_filter.mp hB
    have hc3 : (bitSet ψ B).card = 3 := by
      rw [card_bitSet ψ B, outerBlock_inf_finrank_eq_two 𝒦 hF5 hBk hnot]; rfl
    exact line_of_xor_closed_three (bitSet ψ B) (Finset.filter_subset _ _) hc3
      (fun _ hx _ hy hne => bitSet_xor_closed ψ hx hy hne)
  let trOf : ∀ B ∈ OB, Nat × Nat × Nat := fun B hB => Classical.choose (h_ob_trace B hB)
  have htrOf_spec : ∀ B (hB : B ∈ OB),
      trOf B hB ∈ allLinesPG42 ∧ ({(trOf B hB).1, (trOf B hB).2.1, (trOf B hB).2.2} : Finset Nat) = bitSet ψ B :=
    fun B hB => Classical.choose_spec (h_ob_trace B hB)
  have h_blocks_bitSet_inter_le1 : ∀ {B₁ B₂ : Submodule (ZMod 2) H},
      B₁ ∈ 𝒦.blocks → B₂ ∈ 𝒦.blocks → B₁ ≠ B₂ → (bitSet ψ B₁ ∩ bitSet ψ B₂).card ≤ 1 := by
    intro B₁ B₂ h1 h2 hne
    have hEq : bitSet ψ B₁ ∩ bitSet ψ B₂ = bitSet ψ (B₁ ⊓ B₂) := by
      ext p; simp [bitSet, Submodule.mem_inf, and_left_comm, and_assoc]
    rw [hEq, card_bitSet ψ (B₁ ⊓ B₂)]
    have hle1 : Module.finrank (ZMod 2) ((B₁ ⊓ B₂) ⊓ F : Submodule (ZMod 2) H) ≤ 1 :=
      (Submodule.finrank_mono inf_le_left).trans (𝒦.line_at_most_one_block B₁ h1 B₂ h2 hne)
    rcases (by omega : Module.finrank (ZMod 2) ((B₁ ⊓ B₂) ⊓ F : Submodule (ZMod 2) H) = 0 ∨
        Module.finrank (ZMod 2) ((B₁ ⊓ B₂) ⊓ F : Submodule (ZMod 2) H) = 1) with h0 | h1'
    · rw [h0]; decide
    · rw [h1']; decide
  have htrOf_inj : ∀ (x₁ x₂ : {B // B ∈ OB}), trOf x₁.1 x₁.2 = trOf x₂.1 x₂.2 → x₁ = x₂ := by
    intro ⟨B₁, hB₁⟩ ⟨B₂, hB₂⟩ heq
    apply Subtype.ext
    by_contra hne
    have hle1 := h_blocks_bitSet_inter_le1 (Finset.mem_filter.mp hB₁).1 (Finset.mem_filter.mp hB₂).1 hne
    have hbs_eq : bitSet ψ B₁ = bitSet ψ B₂ := by
      rw [← (htrOf_spec B₁ hB₁).2, ← (htrOf_spec B₂ hB₂).2, heq]
    rw [hbs_eq, Finset.inter_self] at hle1
    obtain ⟨hBk, hnot⟩ := Finset.mem_filter.mp hB₂
    have hc3 : (bitSet ψ B₂).card = 3 := by
      rw [card_bitSet ψ B₂, outerBlock_inf_finrank_eq_two 𝒦 hF5 hBk hnot]; rfl
    omega
  let trSet : Finset (Nat × Nat × Nat) := OB.attach.image (fun x => trOf x.1 x.2)
  have htrSet_sub42 : trSet ⊆ allLinesPG42.toFinset := by
    intro t ht
    obtain ⟨⟨B, hB⟩, _, rfl⟩ := Finset.mem_image.mp ht
    exact List.mem_toFinset.mpr (htrOf_spec B hB).1
  have h_mem_bitSet_tr : ∀ (B : Submodule (ZMod 2) H) (hB : B ∈ OB) (p : Nat),
      p ∈ Finset.Icc 1 31 →
      (ofBit ψ p ∈ B ↔ (p = (trOf B hB).1 ∨ p = (trOf B hB).2.1 ∨ p = (trOf B hB).2.2)) := by
    intro B hB p hp
    have hmem : ofBit ψ p ∈ B ↔ p ∈ bitSet ψ B :=
      ⟨fun h => Finset.mem_filter.mpr ⟨hp, h⟩, fun h => (Finset.mem_filter.mp h).2⟩
    rw [hmem, ← (htrOf_spec B hB).2]; simp
  have h_ob_deg_eq_tr_deg : ∀ p ∈ Finset.Icc 1 31,
      (OB.filter (fun B => ofBit ψ p ∈ B)).card =
        (trSet.filter (fun t => p = t.1 ∨ p = t.2.1 ∨ p = t.2.2)).card := by
    intro p hp
    apply Finset.card_bij (fun B hB => trOf B (Finset.mem_filter.mp hB).1)
    · intro B hB
      obtain ⟨hB_ob, hpB⟩ := Finset.mem_filter.mp hB
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨⟨B, hB_ob⟩, Finset.mem_attach _ _, rfl⟩,
        (h_mem_bitSet_tr B hB_ob p hp).mp hpB⟩
    · intro B₁ hB₁ B₂ hB₂ heq
      exact congrArg Subtype.val
        (htrOf_inj ⟨B₁, (Finset.mem_filter.mp hB₁).1⟩ ⟨B₂, (Finset.mem_filter.mp hB₂).1⟩ heq)
    · intro t ht
      obtain ⟨ht_tr, hpt⟩ := Finset.mem_filter.mp ht
      obtain ⟨⟨B, hB_ob⟩, _, rfl⟩ := Finset.mem_image.mp ht_tr
      exact ⟨B, Finset.mem_filter.mpr ⟨hB_ob, (h_mem_bitSet_tr B hB_ob p hp).mpr hpt⟩, rfl⟩
  have htr_foc_TI : ∀ t ∈ trSet,
      isT2TraceTI t.1 t.2.1 t.2.2 = true ∨ (t.1 ∉ AF ∧ t.2.1 ∉ AF ∧ t.2.2 ∉ AF) := by
    intro t ht
    cases hti : isT2TraceTI t.1 t.2.1 t.2.2
    · refine Or.inr ?_
      obtain ⟨_, _, _, hs12, hs13, _, _, _, _⟩ :=
        linePG42_nti_info (List.mem_toFinset.mp (htrSet_sub42 ht)) hti
      obtain ⟨h1_lo, h12_lt, h23_lt, h3_hi, _⟩ :=
        linePG42_bounds_and_xor (List.mem_toFinset.mp (htrSet_sub42 ht))
      obtain ⟨⟨B, hB_ob⟩, _, rfl⟩ := Finset.mem_image.mp ht
      dsimp only at *
      have hnot_in : ∀ q y : Nat,
          (q = (trOf B hB_ob).1 ∨ q = (trOf B hB_ob).2.1 ∨ q = (trOf B hB_ob).2.2) →
          (y = (trOf B hB_ob).1 ∨ y = (trOf B hB_ob).2.1 ∨ y = (trOf B hB_ob).2.2) →
          sympBit5 q y = 1 → q ∉ AF := by
        intro q y hq_in hy_in hsym1 hqA
        obtain ⟨hq_icc, hqFoc⟩ := Finset.mem_filter.mp hqA
        have hy_bs : y ∈ bitSet ψ B := by rw [← (htrOf_spec B hB_ob).2]; simp [hy_in]
        obtain ⟨hy_icc, hyB⟩ := Finset.mem_filter.mp hy_bs
        have hq_bs : q ∈ bitSet ψ B := by rw [← (htrOf_spec B hB_ob).2]; simp [hq_in]
        have hBG : B ≤ betaFlatOfFocus 𝒦 hqFoc :=
          block_le_betaFlat_of_mem_focus 𝒦 (betaFlatOfFocus_spec 𝒦 hqFoc)
            (Finset.mem_filter.mp hB_ob).1 (Finset.mem_filter.mp hq_bs).2
        have hs0 := (focalBitSet_orth_iff 𝒦 (fun _ h => Submodule.subset_span h) ωF horth ψ hψω hqFoc
          (by have := (Finset.mem_Icc.mp hq_icc).2; omega)
          (by have := (Finset.mem_Icc.mp hy_icc).2; omega)).mp (hBG hyB)
        omega
      have hs21 : sympBit5 (trOf B hB_ob).2.1 (trOf B hB_ob).1 = 1 := by
        rw [sympBit5_comm_lt32 (by omega) (by omega)]; exact hs12
      have hs31 : sympBit5 (trOf B hB_ob).2.2 (trOf B hB_ob).1 = 1 := by
        rw [sympBit5_comm_lt32 (by omega) (by omega)]; exact hs13
      exact ⟨hnot_in _ _ (Or.inl rfl) (Or.inr (Or.inl rfl)) hs12,
        hnot_in _ _ (Or.inr (Or.inl rfl)) (Or.inl rfl) hs21,
        hnot_in _ _ (Or.inr (Or.inr rfl)) (Or.inl rfl) hs31⟩
    · exact Or.inl rfl
  let shadowHF : Nat → Finset H := fun p =>
    HF.filter (fun a => ∃ B ∈ OB, ofBit ψ p ∈ B ∧ a ∈ B)
  -- Part A: `64 ≤ ∑ u ∈ Icc 1 15, (HF \ (shadowHF (2*u) ∪ shadowHF ((2*u) ^^^ 1))).card + ∑ t ∈ trSet, unifiedBaseWt t`!
  have h64_shadow_sum :
      64 ≤ (∑ u ∈ Finset.Icc 1 15,
              (HF \ (shadowHF (2 * u) ∪ shadowHF ((2 * u) ^^^ 1))).card) +
            ∑ t ∈ trSet, unifiedBaseWt t := by
    let OBa : H → Finset (Submodule (ZMod 2) H) := fun a => OB.filter (fun B => a ∈ B)
    let Ta : H → Finset (Nat × Nat × Nat) := fun a =>
      (OBa a).attach.image (fun x => trOf x.1 (Finset.mem_filter.mp x.2).1)
    have hOBa_card5 : ∀ a ∈ HF, (OBa a).card = 5 := by
      intro a ha
      have ha_notF : a ∉ F := (Finset.mem_filter.mp ha).2
      have ha0 : a ≠ 0 := by rintro rfl; exact ha_notF F.zero_mem
      have hEq : OBa a = 𝒦.blocks.filter (fun B => a ∈ B) := by
        ext B; simp only [OBa, OB, outerBlocks, Finset.mem_filter]
        exact ⟨fun ⟨⟨hBk, _⟩, haB⟩ => ⟨hBk, haB⟩,
          fun ⟨hBk, haB⟩ => ⟨⟨hBk, fun hBF => ha_notF (hBF haB)⟩, haB⟩⟩
      rw [hEq]; exact 𝒦.five_blocks_through_point a ha0
    have hTa_props : ∀ a ∈ HF,
        Ta a ⊆ trSet ∧ (Ta a).card = 5 ∧
        (∀ t₁ ∈ Ta a, ∀ t₂ ∈ Ta a, t₁ ≠ t₂ →
          Disjoint ({t₁.1, t₁.2.1, t₁.2.2} : Finset Nat) {t₂.1, t₂.2.1, t₂.2.2}) := by
      intro a ha
      have hsub : Ta a ⊆ trSet := by
        intro t ht
        obtain ⟨⟨B, hB⟩, _, rfl⟩ := Finset.mem_image.mp ht
        exact Finset.mem_image.mpr ⟨⟨B, (Finset.mem_filter.mp hB).1⟩, Finset.mem_attach _ _, rfl⟩
      have hinj : Function.Injective (fun x : {B // B ∈ OBa a} =>
          trOf x.1 (Finset.mem_filter.mp x.2).1) := fun x₁ x₂ h =>
        Subtype.ext (congrArg (fun z : {B // B ∈ OB} => z.1)
          (htrOf_inj ⟨x₁.1, (Finset.mem_filter.mp x₁.2).1⟩ ⟨x₂.1, (Finset.mem_filter.mp x₂.2).1⟩ h))
      have hcard : (Ta a).card = 5 := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_attach, hOBa_card5 a ha]
      refine ⟨hsub, hcard, ?_⟩
      intro t₁ ht₁ t₂ ht₂ hne
      obtain ⟨⟨B₁, hB₁⟩, _, rfl⟩ := Finset.mem_image.mp ht₁
      obtain ⟨⟨B₂, hB₂⟩, _, rfl⟩ := Finset.mem_image.mp ht₂
      have hB_ne : B₁ ≠ B₂ := fun h => hne (by subst h; rfl)
      rw [(htrOf_spec B₁ (Finset.mem_filter.mp hB₁).1).2,
        (htrOf_spec B₂ (Finset.mem_filter.mp hB₂).1).2, Finset.disjoint_left]
      intro p hp₁ hp₂
      obtain ⟨hp_icc, hpB₁⟩ := Finset.mem_filter.mp hp₁
      have hpB₂ := (Finset.mem_filter.mp hp₂).2
      exact Finset.disjoint_left.mp
        (disjoint_outerBlocks_diff_F_of_common_F_point 𝒦 (ofBit_mem_F ψ p) (ofBit_ne_zero ψ hp_icc)
          (Finset.mem_filter.mp (Finset.mem_filter.mp hB₁).1).1
          (Finset.mem_filter.mp (Finset.mem_filter.mp hB₂).1).1 hB_ne hpB₁ hpB₂)
        (Finset.mem_filter.mpr ⟨ha, (Finset.mem_filter.mp hB₁).2⟩)
        (Finset.mem_filter.mpr ⟨ha, (Finset.mem_filter.mp hB₂).2⟩)
    have hmiss_iff : ∀ a ∈ HF, ∀ u ∈ Finset.Icc 1 15,
        (¬ ∃ t ∈ Ta a, u = t.1 >>> 1 ∨ u = t.2.1 >>> 1 ∨ u = t.2.2 >>> 1) ↔
        a ∈ HF \ (shadowHF (2 * u) ∪ shadowHF ((2 * u) ^^^ 1)) := by
      intro a ha u hu
      obtain ⟨hu1, hu15⟩ := Finset.mem_Icc.mp hu
      have hsh := pair_two_mul_shift_props hu1 hu15
      have hp1_icc : 2 * u ∈ Finset.Icc 1 31 := Finset.mem_Icc.mpr ⟨by omega, hsh.2.2.1⟩
      have hp2_icc : ((2 * u) ^^^ 1) ∈ Finset.Icc 1 31 := Finset.mem_Icc.mpr ⟨by omega, hsh.2.2.2.2.2.1⟩
      simp only [Finset.mem_sdiff, ha, true_and, Finset.mem_union, shadowHF, Finset.mem_filter]
      apply not_congr
      constructor
      · rintro ⟨t, ht, hut⟩
        obtain ⟨⟨B, hB_oba⟩, _, rfl⟩ := Finset.mem_image.mp ht
        obtain ⟨hB_ob, haB⟩ := Finset.mem_filter.mp hB_oba
        have hex_u := (linePG42_extra_at_u (htrOf_spec B hB_ob).1 hu).1.mp hut
        rcases hex_u with hp1 | hp2
        · exact Or.inl ⟨B, hB_ob, (h_mem_bitSet_tr B hB_ob _ hp1_icc).mpr hp1, haB⟩
        · exact Or.inr ⟨B, hB_ob, (h_mem_bitSet_tr B hB_ob _ hp2_icc).mpr hp2, haB⟩
      · rintro (⟨B, hB_ob, hp1B, haB⟩ | ⟨B, hB_ob, hp2B, haB⟩)
        · have hB_oba : B ∈ OBa a := Finset.mem_filter.mpr ⟨hB_ob, haB⟩
          have hp1' := (h_mem_bitSet_tr B hB_ob _ hp1_icc).mp hp1B
          exact ⟨trOf B hB_ob, Finset.mem_image.mpr ⟨⟨B, hB_oba⟩, Finset.mem_attach _ _, rfl⟩,
            (linePG42_extra_at_u (htrOf_spec B hB_ob).1 hu).1.mpr (Or.inl hp1')⟩
        · have hB_oba : B ∈ OBa a := Finset.mem_filter.mpr ⟨hB_ob, haB⟩
          have hp2' := (h_mem_bitSet_tr B hB_ob _ hp2_icc).mp hp2B
          exact ⟨trOf B hB_ob, Finset.mem_image.mpr ⟨⟨B, hB_oba⟩, Finset.mem_attach _ _, rfl⟩,
            (linePG42_extra_at_u (htrOf_spec B hB_ob).1 hu).1.mpr (Or.inr hp2')⟩
    have hsum_miss :
        ∑ a ∈ HF, ((Finset.Icc 1 15).filter (fun u =>
          ¬ ∃ t ∈ Ta a, u = t.1 >>> 1 ∨ u = t.2.1 >>> 1 ∨ u = t.2.2 >>> 1)).card =
        ∑ u ∈ Finset.Icc 1 15, (HF \ (shadowHF (2 * u) ∪ shadowHF ((2 * u) ^^^ 1))).card := by
      have h1 : ∀ a ∈ HF,
          ((Finset.Icc 1 15).filter (fun u =>
            ¬ ∃ t ∈ Ta a, u = t.1 >>> 1 ∨ u = t.2.1 >>> 1 ∨ u = t.2.2 >>> 1)).card =
          ((Finset.Icc 1 15).filter (fun u =>
            a ∈ HF \ (shadowHF (2 * u) ∪ shadowHF ((2 * u) ^^^ 1)))).card := by
        intro a ha; apply congrArg Finset.card; ext u
        simp only [Finset.mem_filter]
        exact and_congr_right (fun hu => hmiss_iff a ha u hu)
      rw [Finset.sum_congr rfl h1]
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [← Finset.card_filter, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr Finset.sdiff_subset]
    have hbase_pt : ∀ t ∈ allLinesPG42,
        4 * ((if isT2TraceL5 t.1 t.2.1 t.2.2 = true then 2 else 0) +
             (if t.1 = 1 then 1 else 0) +
             (if isT2TraceTI t.1 t.2.1 t.2.2 = false then 1 else 0)) =
        unifiedBaseWt t := by
      have hb : (allLinesPG42.all (fun t =>
          4 * ((if isT2TraceL5 t.1 t.2.1 t.2.2 then 2 else 0) +
               (if t.1 == 1 then 1 else 0) +
               (if !isT2TraceTI t.1 t.2.1 t.2.2 then 1 else 0)) ==
          unifiedBaseWt t)) = true := by decide
      intro t ht
      have hr := beq_iff_eq.mp (List.all_eq_true.mp hb t ht)
      have hc1 : (if t.1 = 1 then 1 else 0) = (if t.1 == 1 then 1 else 0) := by
        by_cases h : t.1 = 1 <;> simp [h]
      have hc2 : (if isT2TraceTI t.1 t.2.1 t.2.2 = false then 1 else 0) =
          (if !isT2TraceTI t.1 t.2.1 t.2.2 then 1 else 0) := by
        cases isT2TraceTI t.1 t.2.1 t.2.2 <;> rfl
      simpa [hc1, hc2] using hr
    let miniWt : (Nat × Nat × Nat) → Nat := fun t =>
      (if isT2TraceL5 t.1 t.2.1 t.2.2 = true then 2 else 0) +
      (if t.1 = 1 then 1 else 0) +
      (if isT2TraceTI t.1 t.2.1 t.2.2 = false then 1 else 0)
    have hsum_mini_a : ∀ a ∈ HF,
        2 * ((Ta a).filter (fun t => isT2TraceL5 t.1 t.2.1 t.2.2 = true)).card +
        ((Ta a).filter (fun t => t.1 = 1)).card +
        ((Ta a).filter (fun t => isT2TraceTI t.1 t.2.1 t.2.2 = false)).card =
        ∑ t ∈ Ta a, miniWt t := by
      intro a _; dsimp [miniWt]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      simp only [Finset.card_filter, Finset.mul_sum, mul_ite, mul_one, mul_zero]
    have hsum_mini_tot : ∑ a ∈ HF, ∑ t ∈ Ta a, miniWt t = ∑ t ∈ trSet, unifiedBaseWt t := by
      let gB : Submodule (ZMod 2) H → Nat := fun B =>
        if hB : B ∈ OB then miniWt (trOf B hB) else 0
      have ha_eq : ∀ a ∈ HF, ∑ t ∈ Ta a, miniWt t = ∑ B ∈ OB, if a ∈ B then gB B else 0 := by
        intro a _
        rw [← Finset.sum_filter]
        symm
        refine Finset.sum_bij (fun B hB => trOf B (Finset.mem_filter.mp hB).1) ?_ ?_ ?_ ?_
        · intro B hB
          exact Finset.mem_image.mpr ⟨⟨B, hB⟩, Finset.mem_attach _ _, rfl⟩
        · intro B₁ h1 B₂ h2 heq
          exact congrArg Subtype.val (htrOf_inj
            ⟨B₁, (Finset.mem_filter.mp h1).1⟩ ⟨B₂, (Finset.mem_filter.mp h2).1⟩ heq)
        · intro t ht
          obtain ⟨⟨B, hB⟩, _, rfl⟩ := Finset.mem_image.mp ht
          exact ⟨B, hB, rfl⟩
        · intro B hB
          have hB_ob := (Finset.mem_filter.mp hB).1
          dsimp [gB]; simp [hB_ob]
      rw [Finset.sum_congr rfl ha_eq, Finset.sum_comm]
      refine Finset.sum_bij (fun B hB => trOf B hB) ?_ ?_ ?_ ?_
      · intro B hB; exact Finset.mem_image.mpr ⟨⟨B, hB⟩, Finset.mem_attach _ _, rfl⟩
      · intro B₁ h1 B₂ h2 heq; exact congrArg Subtype.val (htrOf_inj ⟨B₁, h1⟩ ⟨B₂, h2⟩ heq)
      · intro t ht; obtain ⟨⟨B, hB⟩, _, rfl⟩ := Finset.mem_image.mp ht; exact ⟨B, hB, rfl⟩
      · intro B hB
        dsimp [gB]; simp only [hB, ↓reduceDIte]
        rw [← Finset.sum_filter, Finset.sum_const, card_outerBlock_diff_F 𝒦 hF5 hB, smul_eq_mul]
        exact hbase_pt (trOf B hB) (htrOf_spec B hB).1
    have h64_lhs : 64 ≤ ∑ a ∈ HF,
        (((Finset.Icc 1 15).filter (fun u =>
          ¬ ∃ t ∈ Ta a, u = t.1 >>> 1 ∨ u = t.2.1 >>> 1 ∨ u = t.2.2 >>> 1)).card +
         ∑ t ∈ Ta a, miniWt t) := by
      calc 64 = ∑ _a ∈ HF, 2 := by rw [Finset.sum_const, hHF32]; rfl
        _ ≤ ∑ a ∈ HF, (((Finset.Icc 1 15).filter (fun u =>
              ¬ ∃ t ∈ Ta a, u = t.1 >>> 1 ∨ u = t.2.1 >>> 1 ∨ u = t.2.2 >>> 1)).card +
             ∑ t ∈ Ta a, miniWt t) := Finset.sum_le_sum (fun a ha => by
              obtain ⟨hTa_sub, hTa_5, hTa_disj⟩ := hTa_props a ha
              have hpt := five_disjoint_pg42_lines_miss_bound (Ta a)
                (hTa_sub.trans htrSet_sub42) hTa_5 hTa_disj
              dsimp only at hpt
              rw [← hsum_mini_a a ha]
              omega)
    rw [Finset.sum_add_distrib, hsum_miss, hsum_mini_tot] at h64_lhs
    exact h64_lhs
  -- Part B: Exact characterization of `shadowHF p` when `p ∈ AF \ {1}`!
  have hshadow_focal : ∀ {p : Nat} (hpA : p ∈ AF) (hp_ne1 : p ≠ 1),
      let hpFoc : ofBit ψ p ∈ focalPoints 𝒦 := (Finset.mem_filter.mp hpA).2
      betaFlatOfFocus 𝒦 hpFoc ≠ F ∧
      shadowHF p = HF.filter (· ∈ betaFlatOfFocus 𝒦 hpFoc) ∧
      (shadowHF p).card = 16 := by
    intro p hpA hp_ne1 hpFoc
    have hp_icc : p ∈ Finset.Icc 1 31 := (Finset.mem_filter.mp hpA).1
    have hp_ne_r : ofBit ψ p ≠ (r : H) := by
      rw [← ofBit_one ψ hψr]
      intro heq
      exact hp_ne1 (ofBit_inj ψ (by have := (Finset.mem_Icc.mp hp_icc).2; omega) (by decide) heq)
    obtain ⟨hGF_ne, _⟩ :=
      focal_ne_radical_mem_some_innerBlock 𝒦 (fun _ h => Submodule.subset_span h) hF5 ωF hrad horth
        hpFoc hp_ne_r
    let G := betaFlatOfFocus 𝒦 hpFoc
    have hEq : shadowHF p = HF.filter (· ∈ G) := by
      ext a; simp only [shadowHF, Finset.mem_filter]
      constructor
      · rintro ⟨haHF, B, hB_ob, hpB, haB⟩
        exact ⟨haHF, block_le_betaFlat_of_mem_focus 𝒦 (betaFlatOfFocus_spec 𝒦 hpFoc)
          (Finset.mem_filter.mp hB_ob).1 hpB haB⟩
      · rintro ⟨haHF, haG⟩
        have ha_notF : a ∉ F := (Finset.mem_filter.mp haHF).2
        have ha0 : a ≠ 0 := by rintro rfl; exact ha_notF F.zero_mem
        have ha_ne_p : a ≠ ofBit ψ p := fun h => ha_notF (h ▸ ofBit_mem_F ψ p)
        rw [mem_betaFlatOfFocus_iff 𝒦 hpFoc ha0] at haG
        rcases haG with heq | ⟨B, hBk, hpB, haB⟩
        · exact absurd heq ha_ne_p
        · exact ⟨haHF, B, Finset.mem_filter.mpr ⟨hBk, fun hBF => ha_notF (hBF haB)⟩, hpB, haB⟩
    refine ⟨hGF_ne, hEq, ?_⟩
    rw [hEq]
    exact card_five_subspace_diff_F 𝒦.dim_eq_six hF5 (betaFlatOfFocus_spec 𝒦 hpFoc).1 hGF_ne
  have hm4_tf_nd := canonicalM4_tf_nodup
  have hm5_tf_nd := canonicalM5_tf_nodup
    -- Part C: Unified Fiber Upper Bound!
  have h_unified_fiber : ∀ (deg : Nat → Nat)
      (hdeg_eq : ∀ p ∈ Finset.Icc 2 31,
        (trSet.filter (fun t => p = t.1 ∨ p = t.2.1 ∨ p = t.2.2)).card = deg p ∧
        3 ≤ deg p ∧ deg p ≤ 5)
      (hdeg_sum7 : ∀ u ∈ Finset.Icc 1 15, 7 ≤ deg (2 * u) + deg ((2 * u) ^^^ 1)),
      ∀ u ∈ Finset.Icc 1 15,
        (HF \ (shadowHF (2 * u) ∪ shadowHF ((2 * u) ^^^ 1))).card ≤
          unifiedConstFib AF deg u +
          (∑ t ∈ trSet.filter (fun t => 2 * u = t.1 ∨ 2 * u = t.2.1 ∨ 2 * u = t.2.2),
            unifiedPtWt AF deg t (2 * u)) +
          (∑ t ∈ trSet.filter (fun t => ((2 * u) ^^^ 1) = t.1 ∨ ((2 * u) ^^^ 1) = t.2.1 ∨ ((2 * u) ^^^ 1) = t.2.2),
            unifiedPtWt AF deg t ((2 * u) ^^^ 1)) := by
    intro deg hdeg_eq hdeg_sum7 u hu
    obtain ⟨hu1, hu15⟩ := Finset.mem_Icc.mp hu
    obtain ⟨_, hp2_xor_raw, _, hsym_p12⟩ := fiber_u_meta_props hu
    let p1 := 2 * u
    let p2 := (2 * u) ^^^ 1
    have hp1_xor : p1 ^^^ 1 = p2 := rfl
    have hp2_xor : p2 ^^^ 1 = p1 := hp2_xor_raw
    have hsh := pair_two_mul_shift_props hu1 hu15
    have hp1_2_31 : p1 ∈ Finset.Icc 2 31 := Finset.mem_Icc.mpr ⟨hsh.2.1, hsh.2.2.1⟩
    have hp2_2_31 : p2 ∈ Finset.Icc 2 31 := Finset.mem_Icc.mpr ⟨hsh.2.2.2.2.1, hsh.2.2.2.2.2.1⟩
    have hp1_icc : p1 ∈ Finset.Icc 1 31 := Finset.mem_Icc.mpr ⟨by omega, hsh.2.2.1⟩
    have hp2_icc : p2 ∈ Finset.Icc 1 31 := Finset.mem_Icc.mpr ⟨by omega, hsh.2.2.2.2.2.1⟩
    -- Symmetric single-focal helper for Case B1 & Case B2
    have h_one_foc : ∀ (p' pt : Nat),
        p' ∈ Finset.Icc 2 31 → pt ∈ Finset.Icc 2 31 →
        p' ^^^ 1 = pt → pt ^^^ 1 = p' →
        (∀ x < 32, sympBit5 p' x = sympBit5 pt x) →
        p' ∈ AF → pt ∉ AF →
        (HF \ (shadowHF p' ∪ shadowHF pt)).card ≤
          (if deg pt == 3 then 4 else 0) +
          (∑ t ∈ trSet.filter (fun t => p' = t.1 ∨ p' = t.2.1 ∨ p' = t.2.2),
            unifiedPtWt AF deg t p') +
          (∑ t ∈ trSet.filter (fun t => pt = t.1 ∨ pt = t.2.1 ∨ pt = t.2.2),
            unifiedPtWt AF deg t pt) := by
      intro p' pt hp'_231 hpt_231 hpx1 hpx2 hsym_pp hp'A hpt_notA
      have hp'_1 : 2 ≤ p' ∧ p' ≤ 31 := Finset.mem_Icc.mp hp'_231
      have hpt_1 : 2 ≤ pt ∧ pt ≤ 31 := Finset.mem_Icc.mp hpt_231
      have hp'_icc' : p' ∈ Finset.Icc 1 31 := Finset.mem_Icc.mpr ⟨by omega, hp'_1.2⟩
      have hpt_icc' : pt ∈ Finset.Icc 1 31 := Finset.mem_Icc.mpr ⟨by omega, hpt_1.2⟩
      obtain ⟨_, hSp'_eq, hSp'_16⟩ := hshadow_focal hp'A (by omega)
      let hp'Foc : ofBit ψ p' ∈ focalPoints 𝒦 := (Finset.mem_filter.mp hp'A).2
      let G := betaFlatOfFocus 𝒦 hp'Foc
      change shadowHF p' = HF.filter (· ∈ G) at hSp'_eq
      have hG5 : Module.finrank (ZMod 2) G = 5 := (betaFlatOfFocus_spec 𝒦 hp'Foc).1
      let HFGc := HF.filter (· ∉ G)
      have hHFGc_16 : HFGc.card = 16 := by
        have hc : (HF.filter (· ∈ G)).card + HFGc.card = HF.card :=
          Finset.card_filter_add_card_filter_not (· ∈ G)
        rw [← hSp'_eq, hSp'_16, hHF32] at hc; omega
      let OB_pt := OB.filter (fun B => ofBit ψ pt ∈ B)
      have hOB_pt_deg : OB_pt.card = deg pt := by
        rw [h_ob_deg_eq_tr_deg pt hpt_icc', (hdeg_eq pt hpt_231).1]
      have hdiff_eq : HF \ (shadowHF p' ∪ shadowHF pt) =
          HFGc \ OB_pt.biUnion (fun B => HFGc.filter (· ∈ B)) := by
        ext a; simp only [HFGc, OB_pt, hSp'_eq, shadowHF, Finset.mem_sdiff, Finset.mem_union,
          Finset.mem_filter, Finset.mem_biUnion]
        constructor
        · rintro ⟨haHF, hnot⟩
          refine ⟨⟨haHF, fun haG => hnot (Or.inl ⟨haHF, haG⟩)⟩, ?_⟩
          rintro ⟨B, ⟨hB_ob, hptB⟩, _, haB⟩
          exact hnot (Or.inr ⟨haHF, B, hB_ob, hptB, haB⟩)
        · rintro ⟨⟨haHF, haG⟩, hnotB⟩
          refine ⟨haHF, ?_⟩
          rintro (⟨_, haG'⟩ | ⟨_, B, hB_ob, hptB, haB⟩)
          · exact haG haG'
          · exact hnotB ⟨B, ⟨hB_ob, hptB⟩, ⟨haHF, haG⟩, haB⟩
      have hbi_sub : OB_pt.biUnion (fun B => HFGc.filter (· ∈ B)) ⊆ HFGc :=
        Finset.biUnion_subset.mpr (fun _ _ => Finset.filter_subset _ _)
      have hpw_disj : (OB_pt : Set (Submodule (ZMod 2) H)).PairwiseDisjoint
          (fun B => HFGc.filter (· ∈ B)) := by
        intro B₁ hB₁ B₂ hB₂ hne
        rw [Finset.mem_coe] at hB₁ hB₂
        rw [Function.onFun, Finset.disjoint_left]
        intro a ha₁ ha₂
        exact Finset.disjoint_left.mp
          (disjoint_outerBlocks_diff_F_of_common_F_point 𝒦 (ofBit_mem_F ψ pt)
            (ofBit_ne_zero ψ hpt_icc')
            (Finset.mem_filter.mp (Finset.mem_filter.mp hB₁).1).1
            (Finset.mem_filter.mp (Finset.mem_filter.mp hB₂).1).1 hne
            (Finset.mem_filter.mp hB₁).2 (Finset.mem_filter.mp hB₂).2)
          (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp ha₁).1).1,
            (Finset.mem_filter.mp ha₁).2⟩)
          (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp ha₂).1).1,
            (Finset.mem_filter.mp ha₂).2⟩)
      have h_per_B : ∀ B (hB : B ∈ OB_pt),
          let t := trOf B (Finset.mem_filter.mp hB).1
          (HFGc.filter (· ∈ B)).card =
            if t.1 = 1 then 0
            else if isT2TraceTI t.1 t.2.1 t.2.2 = true then 4
            else 2 := by
        intro B hB t
        have hB_ob : B ∈ OB := (Finset.mem_filter.mp hB).1
        have htr_B : t ∈ allLinesPG42 ∧ ({t.1, t.2.1, t.2.2} : Finset Nat) = bitSet ψ B :=
          htrOf_spec B (Finset.mem_filter.mp hB).1
        have hBk : B ∈ 𝒦.blocks := (Finset.mem_filter.mp hB_ob).1
        have hpt_in_t : pt = t.1 ∨ pt = t.2.1 ∨ pt = t.2.2 :=
          (h_mem_bitSet_tr B (Finset.mem_filter.mp hB).1 pt hpt_icc').mp (Finset.mem_filter.mp hB).2
        by_cases ht1 : t.1 = 1
        · simp only [ht1, ↓reduceIte]
          have h1_bs : 1 ∈ bitSet ψ B := by rw [← htr_B.2]; simp [ht1]
          have hpt_bs : pt ∈ bitSet ψ B := Finset.mem_filter.mpr ⟨hpt_icc', (Finset.mem_filter.mp hB).2⟩
          have hp'_bs : p' ∈ bitSet ψ B := by
            rw [← hpx2]; exact bitSet_xor_closed ψ hpt_bs h1_bs (by omega)
          have hBG : B ≤ G := block_le_betaFlat_of_mem_focus 𝒦 (betaFlatOfFocus_spec 𝒦 hp'Foc)
            hBk (Finset.mem_filter.mp hp'_bs).2
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro a ha haB; exact (Finset.mem_filter.mp ha).2 (hBG haB)
        · simp only [ht1, ↓reduceIte]
          obtain ⟨h1_lo, h12_lt, h23_lt, h3_hi, _⟩ := linePG42_bounds_and_xor htr_B.1
          have hp'_not_B : ofBit ψ p' ∉ B := by
            intro hp'B
            have hp'_bs : p' ∈ bitSet ψ B := Finset.mem_filter.mpr ⟨hp'_icc', hp'B⟩
            have hpt_bs : pt ∈ bitSet ψ B := Finset.mem_filter.mpr ⟨hpt_icc', (Finset.mem_filter.mp hB).2⟩
            have h1_bs : 1 ∈ bitSet ψ B := by
              have h1_eq : (p' ^^^ pt) = 1 := by rw [← hpx1, nat_xor_cancel_left]
              rw [← h1_eq]; exact bitSet_xor_closed ψ hp'_bs hpt_bs (fun h => xor_one_ne_self p' (hpx1.trans h.symm))
            rw [← htr_B.2] at h1_bs
            simp only [Finset.mem_insert, Finset.mem_singleton] at h1_bs
            rcases h1_bs with h | h | h <;> omega
          have hnot_BG : ¬ B ≤ G := fun hBG =>
            hp'_not_B ((betaFlatOfFocus_spec 𝒦 hp'Foc).2.2.2 B hBk hBG)
          have hsup : B ⊔ G = ⊤ := sup_eq_top_of_not_le_of_finrank_codim_one 𝒦.dim_eq_six hG5 hnot_BG
          have hgr := Submodule.finrank_sup_add_finrank_inf_eq B G
          rw [hsup, finrank_top, 𝒦.dim_eq_six, 𝒦.block_finrank B hBk, hG5] at hgr
          have hBG_3 : ((Finset.univ.erase (0 : H)).filter (· ∈ (B ⊓ G : Submodule (ZMod 2) H))).card = 3 := by
            rw [card_submodule_nonzero (B ⊓ G : Submodule (ZMod 2) H),
              show Module.finrank (ZMod 2) (B ⊓ G : Submodule (ZMod 2) H) = 2 by omega]; rfl
          have hBG_split : ((HF.filter (· ∈ G)).filter (· ∈ B)).card +
              (bitSet ψ (B ⊓ G)).card = 3 := by
            have hbij_bs : (bitSet ψ (B ⊓ G)).card =
                (((Finset.univ.erase (0 : H)).filter (· ∈ (B ⊓ G : Submodule (ZMod 2) H))).filter (· ∈ F)).card := by
              rw [card_bitSet ψ (B ⊓ G), ← card_submodule_nonzero ((B ⊓ G) ⊓ F : Submodule (ZMod 2) H)]
              apply congrArg Finset.card; ext x
              simp only [Finset.mem_filter, Submodule.mem_inf, and_assoc]
            have hbij_hf : ((HF.filter (· ∈ G)).filter (· ∈ B)) =
                (((Finset.univ.erase (0 : H)).filter (· ∈ (B ⊓ G : Submodule (ZMod 2) H))).filter (· ∉ F)) := by
              ext a
              simp only [HF, Finset.mem_filter, Finset.mem_univ, true_and, and_true,
                Finset.mem_erase, Submodule.mem_inf]
              exact ⟨fun ⟨⟨haF, haG⟩, haB⟩ => ⟨⟨by rintro rfl; exact haF F.zero_mem, haB, haG⟩, haF⟩,
                fun ⟨⟨_, haB, haG⟩, haF⟩ => ⟨⟨haF, haG⟩, haB⟩⟩
            rw [hbij_bs, hbij_hf, add_comm]
            have hc : (((Finset.univ.erase (0 : H)).filter (· ∈ (B ⊓ G : Submodule (ZMod 2) H))).filter (· ∈ F)).card +
                (((Finset.univ.erase (0 : H)).filter (· ∈ (B ⊓ G : Submodule (ZMod 2) H))).filter (· ∉ F)).card =
                ((Finset.univ.erase (0 : H)).filter (· ∈ (B ⊓ G : Submodule (ZMod 2) H))).card :=
              Finset.card_filter_add_card_filter_not (· ∈ F)
            omega
          have hB_hf4 : ((HF.filter (· ∈ G)).filter (· ∈ B)).card +
              (HFGc.filter (· ∈ B)).card = 4 := by
            have h1 : (HF.filter (· ∈ G)).filter (· ∈ B) = (HF.filter (· ∈ B)).filter (· ∈ G) := by
              ext a; simp only [Finset.mem_filter]
              exact ⟨fun ⟨⟨ha, hG⟩, hB⟩ => ⟨⟨ha, hB⟩, hG⟩, fun ⟨⟨ha, hB⟩, hG⟩ => ⟨⟨ha, hG⟩, hB⟩⟩
            have h2 : HFGc.filter (· ∈ B) = (HF.filter (· ∈ B)).filter (· ∉ G) := by
              ext a; simp only [HFGc, Finset.mem_filter]
              exact ⟨fun ⟨⟨ha, hG⟩, hB⟩ => ⟨⟨ha, hB⟩, hG⟩, fun ⟨⟨ha, hB⟩, hG⟩ => ⟨⟨ha, hG⟩, hB⟩⟩
            rw [h1, h2]
            have hc : ((HF.filter (· ∈ B)).filter (· ∈ G)).card +
                ((HF.filter (· ∈ B)).filter (· ∉ G)).card = (HF.filter (· ∈ B)).card :=
              Finset.card_filter_add_card_filter_not (· ∈ G)
            rw [card_outerBlock_diff_F 𝒦 hF5 hB_ob] at hc; exact hc
          have hbs_BG_eq : bitSet ψ (B ⊓ G) =
              ({t.1, t.2.1, t.2.2} : Finset Nat).filter (fun x => sympBit5 p' x = 0) := by
            ext x; simp only [bitSet, Finset.mem_filter, Submodule.mem_inf]
            constructor
            · rintro ⟨hx_icc, hxB, hxG⟩
              have hx_in : x ∈ ({t.1, t.2.1, t.2.2} : Finset Nat) := by
                rw [htr_B.2]; exact Finset.mem_filter.mpr ⟨hx_icc, hxB⟩
              have hx32 : x < 32 := by have := (Finset.mem_Icc.mp hx_icc).2; omega
              exact ⟨hx_in, (focalBitSet_orth_iff 𝒦 (fun _ h => Submodule.subset_span h) ωF horth ψ hψω
                hp'Foc (by omega) hx32).mp hxG⟩
            · rintro ⟨hx_in, hs0⟩
              rw [htr_B.2] at hx_in
              obtain ⟨hx_icc, hxB⟩ := Finset.mem_filter.mp hx_in
              have hx32 : x < 32 := by have := (Finset.mem_Icc.mp hx_icc).2; omega
              exact ⟨hx_icc, hxB, (focalBitSet_orth_iff 𝒦 (fun _ h => Submodule.subset_span h) ωF horth ψ hψω
                hp'Foc (by omega) hx32).mpr hs0⟩
          cases hti : isT2TraceTI t.1 t.2.1 t.2.2
          · simp only [Bool.false_eq_true, ↓reduceIte]
            obtain ⟨_, _, _, hs12, hs13, hs23, _, _, _⟩ := linePG42_nti_info htr_B.1 hti
            have h1 : (bitSet ψ (B ⊓ G)).card = 1 := by
              have hEq : bitSet ψ (B ⊓ G) = {pt} := by
                rw [hbs_BG_eq]; ext x
                simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro ⟨hx_in, hs0⟩
                  have hx32 : x < 32 := by rcases hx_in with rfl | rfl | rfl <;> omega
                  rw [hsym_pp x hx32] at hs0
                  rcases hpt_in_t with hpt_eq | hpt_eq | hpt_eq <;> rcases hx_in with rfl | rfl | rfl
                  · exact hpt_eq.symm
                  · exfalso; rw [hpt_eq, hs12] at hs0; cases hs0
                  · exfalso; rw [hpt_eq, hs13] at hs0; cases hs0
                  · exfalso; rw [hpt_eq, sympBit5_comm_lt32 (by omega) (by omega), hs12] at hs0; cases hs0
                  · exact hpt_eq.symm
                  · exfalso; rw [hpt_eq, hs23] at hs0; cases hs0
                  · exfalso; rw [hpt_eq, sympBit5_comm_lt32 (by omega) (by omega), hs13] at hs0; cases hs0
                  · exfalso; rw [hpt_eq, sympBit5_comm_lt32 (by omega) (by omega), hs23] at hs0; cases hs0
                  · exact hpt_eq.symm
                · rintro hxeq
                  rw [hxeq, hsym_pp pt (by omega)]
                  exact ⟨hpt_in_t, sympBit5_self_zero (by omega)⟩
              rw [hEq, Finset.card_singleton]
            omega
          · simp only [↓reduceIte]
            have h3 : (bitSet ψ (B ⊓ G)).card = 3 := by
              have hEq : bitSet ψ (B ⊓ G) = bitSet ψ B := by
                rw [hbs_BG_eq, ← htr_B.2]
                apply Finset.filter_true_of_mem
                intro x hx
                have hx32 : x < 32 := by
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                  rcases hx with rfl | rfl | rfl <;> omega
                rw [hsym_pp x hx32]
                have hti_def := hti
                unfold isT2TraceTI at hti_def
                simp only [Bool.and_eq_true, beq_iff_eq] at hti_def
                rcases hti_def with ⟨⟨hs12, hs13⟩, hs23⟩
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hpt_in_t with hpt_eq | hpt_eq | hpt_eq <;>
                  rcases hx with hx_eq | hx_eq | hx_eq <;>
                  rw [hpt_eq, hx_eq]
                · exact sympBit5_self_zero (by omega)
                · exact hs12
                · exact hs13
                · rw [sympBit5_comm_lt32 (by omega) (by omega)]; exact hs12
                · exact sympBit5_self_zero (by omega)
                · exact hs23
                · rw [sympBit5_comm_lt32 (by omega) (by omega)]; exact hs13
                · rw [sympBit5_comm_lt32 (by omega) (by omega)]; exact hs23
                · exact sympBit5_self_zero (by omega)
              rw [hEq]
              obtain ⟨hBk', hnot'⟩ := Finset.mem_filter.mp hB_ob
              rw [card_bitSet ψ B, outerBlock_inf_finrank_eq_two 𝒦 hF5 hBk' hnot']; rfl
            omega
      let tr_pt := trSet.filter (fun t => pt = t.1 ∨ pt = t.2.1 ∨ pt = t.2.2)
      let dr := (tr_pt.filter (fun t => t.1 = 1)).card
      let dnti := (tr_pt.filter (fun t => isT2TraceTI t.1 t.2.1 t.2.2 = false)).card
      have hdr_le1 : dr ≤ 1 := by
        refine Finset.card_le_one.mpr (fun t₁ ht₁ t₂ ht₂ => ?_)
        obtain ⟨ht₁_f, ht₁_1⟩ := Finset.mem_filter.mp ht₁
        obtain ⟨ht₁_tr, hpt₁⟩ := Finset.mem_filter.mp ht₁_f
        obtain ⟨ht₂_f, ht₂_1⟩ := Finset.mem_filter.mp ht₂
        obtain ⟨ht₂_tr, hpt₂⟩ := Finset.mem_filter.mp ht₂_f
        have h3_eq : ∀ t ∈ trSet, t.1 = 1 → (pt = t.1 ∨ pt = t.2.1 ∨ pt = t.2.2) →
            ({t.1, t.2.1, t.2.2} : Finset Nat) = {1, pt, pt ^^^ 1} := by
          intro t ht h1 hpt_m
          obtain ⟨_, h22, _, _, _, _, _⟩ := linePG42_rad_info (List.mem_toFinset.mp (htrSet_sub42 ht)) h1
          rcases hpt_m with h | h | h
          · omega
          · rw [h1, h22, ← h]
          · have h21_eq : t.2.1 = (pt ^^^ 1) := by rw [h, h22, nat_xor_cancel_right]
            rw [h1, h21_eq, ← h]
            ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor <;> (rintro (rfl | rfl | rfl) <;> simp)
        obtain ⟨_, h12_1, h23_1, _, _⟩ := linePG42_bounds_and_xor (List.mem_toFinset.mp (htrSet_sub42 ht₁_tr))
        obtain ⟨_, h12_2, h23_2, _, _⟩ := linePG42_bounds_and_xor (List.mem_toFinset.mp (htrSet_sub42 ht₂_tr))
        exact sorted_triple_eq_of_finset_eq ⟨h12_1, h23_1⟩ ⟨h12_2, h23_2⟩
          ((h3_eq t₁ ht₁_tr ht₁_1 hpt₁).trans (h3_eq t₂ ht₂_tr ht₂_1 hpt₂).symm)
      have hdr_add_dnti : dr + dnti ≤ deg pt := by
        have hdisj_rn : Disjoint (tr_pt.filter (fun t => t.1 = 1))
            (tr_pt.filter (fun t => isT2TraceTI t.1 t.2.1 t.2.2 = false)) := by
          rw [Finset.disjoint_left]
          intro t h1 h2
          exact (linePG42_nti_info
            (List.mem_toFinset.mp (htrSet_sub42 (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1))
            (Finset.mem_filter.mp h2).2).1 (Finset.mem_filter.mp h1).2
        rw [← Finset.card_union_of_disjoint hdisj_rn, ← (hdeg_eq pt hpt_231).1]
        exact Finset.card_le_card (Finset.union_subset
          (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      have hd5_dr1 : deg pt = 5 → dr = 1 := by
        intro hd5
        have hs0 : sympBit5 p' pt = 0 := by
          rw [hsym_pp pt (by omega)]; exact sympBit5_self_zero (by omega)
        have hpt_G : ofBit ψ pt ∈ G :=
          (focalBitSet_orth_iff 𝒦 (fun _ h => Submodule.subset_span h) ωF horth ψ hψω
            hp'Foc (by omega) (by omega)).mpr hs0
        rw [mem_betaFlatOfFocus_iff 𝒦 hp'Foc (ofBit_ne_zero ψ hpt_icc')] at hpt_G
        have hpt_ne_p' : ofBit ψ pt ≠ ofBit ψ p' := fun heq =>
          xor_one_ne_self p' (hpx1.trans (ofBit_inj ψ (by omega) (by omega) heq))
        rcases hpt_G with heq | ⟨B, hBk, hp'B, hptB⟩
        · exact absurd heq hpt_ne_p'
        · have hOB_eq_all : OB_pt = 𝒦.blocks.filter (fun B' => ofBit ψ pt ∈ B') :=
            Finset.eq_of_subset_of_card_le
              (fun B' hB' => Finset.mem_filter.mpr
                ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hB').1).1, (Finset.mem_filter.mp hB').2⟩)
              (by rw [𝒦.five_blocks_through_point _ (ofBit_ne_zero ψ hpt_icc'), hOB_pt_deg, hd5])
          have hB_obpt : B ∈ OB_pt := by rw [hOB_eq_all]; exact Finset.mem_filter.mpr ⟨hBk, hptB⟩
          have hB_ob : B ∈ OB := (Finset.mem_filter.mp hB_obpt).1
          have h1_bs : 1 ∈ bitSet ψ B := by
            have h1_eq : (p' ^^^ pt) = 1 := by rw [← hpx1, nat_xor_cancel_left]
            rw [← h1_eq]
            exact bitSet_xor_closed ψ (Finset.mem_filter.mpr ⟨hp'_icc', hp'B⟩)
              (Finset.mem_filter.mpr ⟨hpt_icc', hptB⟩) (fun h => xor_one_ne_self p' (hpx1.trans h.symm))
          rw [← (htrOf_spec B hB_ob).2] at h1_bs
          obtain ⟨h1_lo, h12_lt, h23_lt, _, _⟩ := linePG42_bounds_and_xor (htrOf_spec B hB_ob).1
          have ht1_eq : (trOf B hB_ob).1 = 1 := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at h1_bs
            rcases h1_bs with h | h | h <;> omega
          have hm : trOf B hB_ob ∈ tr_pt.filter (fun t => t.1 = 1) :=
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_image.mpr ⟨⟨B, hB_ob⟩, Finset.mem_attach _ _, rfl⟩,
               (h_mem_bitSet_tr B hB_ob pt hpt_icc').mp hptB⟩, ht1_eq⟩
          have hpos : 0 < dr := Finset.card_pos.mpr ⟨_, hm⟩
          omega
      have hbi_card : (OB_pt.biUnion (fun B => HFGc.filter (· ∈ B))).card =
          4 * (deg pt - dr - dnti) + 2 * dnti := by
        rw [Finset.card_biUnion hpw_disj]
        have hsum_bij : ∑ B ∈ OB_pt, (HFGc.filter (· ∈ B)).card =
            ∑ t ∈ tr_pt, (if t.1 = 1 then 0 else if isT2TraceTI t.1 t.2.1 t.2.2 = true then 4 else 2) := by
          refine Finset.sum_bij (fun B hB => trOf B (Finset.mem_filter.mp hB).1) ?_ ?_ ?_ ?_
          · intro B hB
            obtain ⟨hB_ob, hptB⟩ := Finset.mem_filter.mp hB
            exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨⟨B, hB_ob⟩, Finset.mem_attach _ _, rfl⟩,
              (h_mem_bitSet_tr B hB_ob pt hpt_icc').mp hptB⟩
          · intro B₁ hB₁ B₂ hB₂ heq
            exact congrArg Subtype.val
              (htrOf_inj ⟨B₁, (Finset.mem_filter.mp hB₁).1⟩ ⟨B₂, (Finset.mem_filter.mp hB₂).1⟩ heq)
          · intro t ht
            obtain ⟨ht_tr, hpt_t⟩ := Finset.mem_filter.mp ht
            obtain ⟨⟨B, hB_ob⟩, _, rfl⟩ := Finset.mem_image.mp ht_tr
            exact ⟨B, Finset.mem_filter.mpr ⟨hB_ob, (h_mem_bitSet_tr B hB_ob pt hpt_icc').mpr hpt_t⟩, rfl⟩
          · intro B hB; exact h_per_B B hB
        rw [hsum_bij]
        have hpt_split : ∀ t ∈ tr_pt,
            (if t.1 = 1 then 0 else if isT2TraceTI t.1 t.2.1 t.2.2 = true then 4 else 2) +
            (4 * (if t.1 = 1 then 1 else 0) + 2 * (if isT2TraceTI t.1 t.2.1 t.2.2 = false then 1 else 0)) = 4 := by
          intro t ht
          by_cases h1 : t.1 = 1
          · have hti_t := (linePG42_rad_info
              (List.mem_toFinset.mp (htrSet_sub42 (Finset.mem_filter.mp ht).1)) h1).1
            rw [hti_t]; simp only [h1, ↓reduceIte, Bool.true_eq_false]
          · cases h : isT2TraceTI t.1 t.2.1 t.2.2 <;>
              simp only [h1, ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true]
        have hadd4 : (∑ t ∈ tr_pt, (if t.1 = 1 then 0 else if isT2TraceTI t.1 t.2.1 t.2.2 = true then 4 else 2)) +
            (4 * dr + 2 * dnti) = 4 * deg pt := by
          have hs1 : 4 * dr + 2 * dnti =
              ∑ t ∈ tr_pt, (4 * (if t.1 = 1 then 1 else 0) + 2 * (if isT2TraceTI t.1 t.2.1 t.2.2 = false then 1 else 0)) := by
            rw [Finset.sum_add_distrib]
            simp only [dr, dnti, Finset.card_filter, Finset.mul_sum, mul_ite, mul_one, mul_zero]
          rw [hs1, ← Finset.sum_add_distrib, Finset.sum_congr rfl hpt_split,
            Finset.sum_const, (hdeg_eq pt hpt_231).1, smul_eq_mul, Nat.mul_comm]
        omega
      have hlhs_eq : (HF \ (shadowHF p' ∪ shadowHF pt)).card =
          16 - (4 * (deg pt - dr - dnti) + 2 * dnti) := by
        rw [hdiff_eq, Finset.card_sdiff, Finset.inter_eq_left.mpr hbi_sub, hHFGc_16, hbi_card]
      have hp'_wt0 : ∑ t ∈ trSet.filter (fun t => p' = t.1 ∨ p' = t.2.1 ∨ p' = t.2.2),
          unifiedPtWt AF deg t p' = 0 := by
        apply Finset.sum_eq_zero; intro t _
        unfold unifiedPtWt
        have hne01 : ¬(p' = 0 ∨ p' = 1) := by omega
        simp only [hne01, ↓reduceIte, hp'A, not_true_eq_false, false_and]
        split_ifs <;> rfl
      have hpt_wt : ∑ t ∈ tr_pt, unifiedPtWt AF deg t pt =
          (if deg pt == 5 then 0 else 4) * dr + 2 * dnti := by
        have h_each : ∀ t ∈ tr_pt, unifiedPtWt AF deg t pt =
            (if deg pt == 5 then 0 else 4) * (if t.1 = 1 then 1 else 0) +
            2 * (if isT2TraceTI t.1 t.2.1 t.2.2 = false then 1 else 0) := by
          intro t ht
          have ht42 := List.mem_toFinset.mp (htrSet_sub42 (Finset.mem_filter.mp ht).1)
          unfold unifiedPtWt
          have hne01 : ¬(pt = 0 ∨ pt = 1) := by omega
          simp only [hne01, ↓reduceIte, hpt_notA, hpx2, hp'A, not_true_eq_false, and_false]
          cases hti : isT2TraceTI t.1 t.2.1 t.2.2
          · obtain ⟨hne1, _, _, _, _, _, hnlam, hnl5, _⟩ := linePG42_nti_info ht42 hti
            rw [hnlam, hnl5]; simp [hne1]
          · by_cases h1 : t.1 = 1
            · obtain ⟨_, _, _, _, _, hnlam, hnl5⟩ := linePG42_rad_info ht42 h1
              rw [hnlam, hnl5]
              simp only [h1, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, mul_one, mul_zero, add_zero]
            · obtain ⟨_, _, _, _, hl5_iff, hor⟩ := linePG42_ti_nonrad_info ht42 hti h1
              rcases hor with hlam | hsp
              · rw [hlam]; simp [h1]
              · rw [← hl5_iff] at hsp
                by_cases hlam : isT2TraceLambda10 t.1 t.2.1 t.2.2 = true
                · rw [hlam]; simp [h1]
                · rw [hsp]; simp [h1, hlam]
        rw [Finset.sum_congr rfl h_each, Finset.sum_add_distrib]
        simp only [dr, dnti, Finset.card_filter, Finset.mul_sum, mul_ite, mul_one, mul_zero]
      rw [hlhs_eq, hp'_wt0, add_zero]
      change _ ≤ (if deg pt == 3 then 4 else 0) + ∑ t ∈ tr_pt, unifiedPtWt AF deg t pt
      rw [hpt_wt]
      obtain ⟨_, hd_lo, hd_hi⟩ := hdeg_eq pt hpt_231
      have harith := caseB_fiber_arith_bool ⟨deg pt, by omega⟩ ⟨dr, by omega⟩ ⟨dnti, by omega⟩
        hdr_le1 hdr_add_dnti hd_lo hd_hi hd5_dr1
      dsimp only at harith
      omega
    by_cases ha1 : p1 ∈ AF
    · by_cases ha2 : p2 ∈ AF
      · -- Case A: both `p1, p2 ∈ AF`
        obtain ⟨hG1_neF, hS1_eq, hS1_16⟩ := hshadow_focal ha1 (by omega)
        obtain ⟨_, hS2_eq, hS2_16⟩ := hshadow_focal ha2 (by omega)
        let hp1Foc : ofBit ψ p1 ∈ focalPoints 𝒦 := (Finset.mem_filter.mp ha1).2
        let hp2Foc : ofBit ψ p2 ∈ focalPoints 𝒦 := (Finset.mem_filter.mp ha2).2
        let G1 := betaFlatOfFocus 𝒦 hp1Foc
        let G2 := betaFlatOfFocus 𝒦 hp2Foc
        have hG15 : Module.finrank (ZMod 2) G1 = 5 := (betaFlatOfFocus_spec 𝒦 hp1Foc).1
        have hG25 : Module.finrank (ZMod 2) G2 = 5 := (betaFlatOfFocus_spec 𝒦 hp2Foc).1
        have hG12_ne : G1 ≠ G2 := by
          intro hEq
          have hp2_focus1 : IsBetaFlatWithFocus 𝒦 G1 (ofBit ψ p2) := by
            rw [hEq]; exact betaFlatOfFocus_spec 𝒦 hp2Foc
          have hof_eq := betaFlat_focus_unique 𝒦 (betaFlatOfFocus_spec 𝒦 hp1Foc) hp2_focus1
          exact hsh.1 (ofBit_inj ψ (by omega) (by omega) hof_eq)
        have hG1F_eq_G2F : (G1 ⊓ F : Submodule (ZMod 2) H) = G2 ⊓ F := by
          ext x; simp only [Submodule.mem_inf]
          refine and_congr_left (fun hxF => ?_)
          by_cases hx0 : x = 0
          · subst hx0; simp [G1.zero_mem, G2.zero_mem]
          · obtain ⟨q, hq_icc, rfl⟩ := exists_ofBit_of_mem_F ψ hxF hx0
            have hq32 : q < 32 := by have := (Finset.mem_Icc.mp hq_icc).2; omega
            rw [focalBitSet_orth_iff 𝒦 (fun _ h => Submodule.subset_span h) ωF horth ψ hψω hp1Foc (by omega) hq32,
              focalBitSet_orth_iff 𝒦 (fun _ h => Submodule.subset_span h) ωF horth ψ hψω hp2Foc (by omega) hq32,
              hsym_p12 q hq32]
        have hG1F_4 : Module.finrank (ZMod 2) (G1 ⊓ F : Submodule (ZMod 2) H) = 4 := by
          have hnot_le : ¬ G1 ≤ F := fun hle => hG1_neF (Submodule.eq_of_le_of_finrank_eq hle (by rw [hG15, hF5]))
          have hsup := sup_eq_top_of_not_le_of_finrank_codim_one 𝒦.dim_eq_six hF5 hnot_le
          have hgr := Submodule.finrank_sup_add_finrank_inf_eq G1 F
          rw [hsup, finrank_top, 𝒦.dim_eq_six, hG15, hF5] at hgr; omega
        have hG12_4 : Module.finrank (ZMod 2) (G1 ⊓ G2 : Submodule (ZMod 2) H) = 4 := by
          have hnot_le : ¬ G1 ≤ G2 := fun hle => hG12_ne (Submodule.eq_of_le_of_finrank_eq hle (by rw [hG15, hG25]))
          have hsup := sup_eq_top_of_not_le_of_finrank_codim_one 𝒦.dim_eq_six hG25 hnot_le
          have hgr := Submodule.finrank_sup_add_finrank_inf_eq G1 G2
          rw [hsup, finrank_top, 𝒦.dim_eq_six, hG15, hG25] at hgr; omega
        have hG12_le_F : (G1 ⊓ G2 : Submodule (ZMod 2) H) ≤ F := by
          have hle : (G1 ⊓ F : Submodule (ZMod 2) H) ≤ G1 ⊓ G2 :=
            le_inf inf_le_left (by rw [hG1F_eq_G2F]; exact inf_le_left)
          have hEq := Submodule.eq_of_le_of_finrank_eq hle (by rw [hG1F_4, hG12_4])
          rw [← hEq]; exact inf_le_right
        have hdisj_S12 : Disjoint (shadowHF p1) (shadowHF p2) := by
          rw [hS1_eq, hS2_eq, Finset.disjoint_left]
          intro a haG1 haG2
          have ha_notF : a ∉ F := (Finset.mem_filter.mp (Finset.mem_filter.mp haG1).1).2
          exact ha_notF (hG12_le_F ⟨(Finset.mem_filter.mp haG1).2, (Finset.mem_filter.mp haG2).2⟩)
        have hS12_eq_HF : shadowHF p1 ∪ shadowHF p2 = HF := by
          apply Finset.eq_of_subset_of_card_le
          · exact Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
          · rw [Finset.card_union_of_disjoint hdisj_S12, hS1_16, hS2_16, hHF32]
        rw [hS12_eq_HF, Finset.sdiff_self, Finset.card_empty]
        exact Nat.zero_le _
      · -- Case B1: `p1 ∈ AF, p2 ∉ AF`
        have hres := h_one_foc p1 p2 hp1_2_31 hp2_2_31 hp1_xor hp2_xor hsym_p12 ha1 ha2
        unfold unifiedConstFib
        simp only [p1, p2] at *
        simp only [ha1, ha2, and_false, true_or, ↓reduceIte]
        exact hres
    · by_cases ha2 : p2 ∈ AF
      · -- Case B2: `p1 ∉ AF, p2 ∈ AF`
        have hsym_p21 : ∀ x < 32, sympBit5 p2 x = sympBit5 p1 x := fun x hx => (hsym_p12 x hx).symm
        have hres := h_one_foc p2 p1 hp2_2_31 hp1_2_31 hp2_xor hp1_xor hsym_p21 ha2 ha1
        rw [Finset.union_comm (shadowHF p1) (shadowHF p2)]
        unfold unifiedConstFib
        simp only [p1, p2] at *
        simp only [ha1, ha2, false_and, false_or, ↓reduceIte]
        omega
      · -- Case C: `p1 ∉ AF ∧ p2 ∉ AF`
        let OB1 := OB.filter (fun B => ofBit ψ p1 ∈ B)
        let OB2 := OB.filter (fun B => ofBit ψ p2 ∈ B)
        let S1 := shadowHF p1
        let S2 := shadowHF p2
        let d1 := deg p1
        let d2 := deg p2
        obtain ⟨hdeg1_tr, _, hd1_hi⟩ := hdeg_eq p1 hp1_2_31
        obtain ⟨hdeg2_tr, _, hd2_hi⟩ := hdeg_eq p2 hp2_2_31
        have hOB1_d1 : OB1.card = d1 := by rw [h_ob_deg_eq_tr_deg p1 hp1_icc, hdeg1_tr]
        have hOB2_d2 : OB2.card = d2 := by rw [h_ob_deg_eq_tr_deg p2 hp2_icc, hdeg2_tr]
        have hS_bi : ∀ (p : Nat), shadowHF p =
            (OB.filter (fun B => ofBit ψ p ∈ B)).biUnion (fun B => HF.filter (· ∈ B)) := by
          intro p; ext a; simp only [shadowHF, Finset.mem_filter, Finset.mem_biUnion]
          exact ⟨fun ⟨haHF, B, hB_ob, hpB, haB⟩ => ⟨B, ⟨hB_ob, hpB⟩, haHF, haB⟩,
            fun ⟨B, ⟨hB_ob, hpB⟩, haHF, haB⟩ => ⟨haHF, B, hB_ob, hpB, haB⟩⟩
        have hS1_card : S1.card = 4 * d1 := by
          dsimp [S1]; rw [hS_bi p1, Finset.card_biUnion]
          · rw [Finset.sum_congr rfl (fun B hB => card_outerBlock_diff_F 𝒦 hF5 (Finset.mem_filter.mp hB).1),
              Finset.sum_const, hOB1_d1, smul_eq_mul, Nat.mul_comm]
          · intro B₁ hB₁ B₂ hB₂ hne
            rw [Finset.mem_coe] at hB₁ hB₂
            exact disjoint_outerBlocks_diff_F_of_common_F_point 𝒦 (ofBit_mem_F ψ p1)
              (ofBit_ne_zero ψ hp1_icc)
              (Finset.mem_filter.mp (Finset.mem_filter.mp hB₁).1).1
              (Finset.mem_filter.mp (Finset.mem_filter.mp hB₂).1).1 hne
              (Finset.mem_filter.mp hB₁).2 (Finset.mem_filter.mp hB₂).2
        have hS2_card : S2.card = 4 * d2 := by
          dsimp [S2]; rw [hS_bi p2, Finset.card_biUnion]
          · rw [Finset.sum_congr rfl (fun B hB => card_outerBlock_diff_F 𝒦 hF5 (Finset.mem_filter.mp hB).1),
              Finset.sum_const, hOB2_d2, smul_eq_mul, Nat.mul_comm]
          · intro B₁ hB₁ B₂ hB₂ hne
            rw [Finset.mem_coe] at hB₁ hB₂
            exact disjoint_outerBlocks_diff_F_of_common_F_point 𝒦 (ofBit_mem_F ψ p2)
              (ofBit_ne_zero ψ hp2_icc)
              (Finset.mem_filter.mp (Finset.mem_filter.mp hB₁).1).1
              (Finset.mem_filter.mp (Finset.mem_filter.mp hB₂).1).1 hne
              (Finset.mem_filter.mp hB₁).2 (Finset.mem_filter.mp hB₂).2
        have hS12_ident : (HF \ (S1 ∪ S2)).card = (32 + (S1 ∩ S2).card) - (4 * d1 + 4 * d2) := by
          have hsub_u : S1 ∪ S2 ⊆ HF :=
            Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
          have h1 := Finset.card_sdiff_add_card_eq_card hsub_u
          have h2 := Finset.card_union_add_card_inter S1 S2
          rw [hHF32] at h1; rw [hS1_card, hS2_card] at h2; omega
        let ru := (OB1 ∩ OB2).card
        have hOB12_iff_rad : ∀ (B : Submodule (ZMod 2) H) (hB1 : B ∈ OB1),
            B ∈ OB2 ↔ (trOf B (Finset.mem_filter.mp hB1).1).1 = 1 := by
          intro B hB1
          have hB_ob : B ∈ OB := (Finset.mem_filter.mp hB1).1
          have hp1B : ofBit ψ p1 ∈ B := (Finset.mem_filter.mp hB1).2
          constructor
          · intro hB2
            have hp2B : ofBit ψ p2 ∈ B := (Finset.mem_filter.mp hB2).2
            have h1_bs : 1 ∈ bitSet ψ B := by
              have h1_eq : (p1 ^^^ p2) = 1 := by rw [← hp1_xor, nat_xor_cancel_left]
              rw [← h1_eq]
              exact bitSet_xor_closed ψ (Finset.mem_filter.mpr ⟨hp1_icc, hp1B⟩)
                (Finset.mem_filter.mpr ⟨hp2_icc, hp2B⟩) hsh.1
            rw [← (htrOf_spec B hB_ob).2] at h1_bs
            obtain ⟨_, h12_lt, h23_lt, _, _⟩ := linePG42_bounds_and_xor (htrOf_spec B hB_ob).1
            simp only [Finset.mem_insert, Finset.mem_singleton] at h1_bs
            rcases h1_bs with h | h | h <;> omega
          · intro ht1
            have h1_bs : 1 ∈ bitSet ψ B := by rw [← (htrOf_spec B hB_ob).2]; simp [ht1]
            have hp2_bs : p2 ∈ bitSet ψ B := by
              rw [← hp1_xor]
              exact bitSet_xor_closed ψ (Finset.mem_filter.mpr ⟨hp1_icc, hp1B⟩) h1_bs (by omega)
            exact Finset.mem_filter.mpr ⟨hB_ob, (Finset.mem_filter.mp hp2_bs).2⟩
        have hOB21_iff_rad : ∀ (B : Submodule (ZMod 2) H) (hB2 : B ∈ OB2),
            B ∈ OB1 ↔ (trOf B (Finset.mem_filter.mp hB2).1).1 = 1 := by
          intro B hB2
          have hB_ob : B ∈ OB := (Finset.mem_filter.mp hB2).1
          have hp2B : ofBit ψ p2 ∈ B := (Finset.mem_filter.mp hB2).2
          constructor
          · intro hB1; exact (hOB12_iff_rad B hB1).mp hB2
          · intro ht1
            have h1_bs : 1 ∈ bitSet ψ B := by rw [← (htrOf_spec B hB_ob).2]; simp [ht1]
            have hp1_bs : p1 ∈ bitSet ψ B := by
              rw [← hp2_xor]
              exact bitSet_xor_closed ψ (Finset.mem_filter.mpr ⟨hp2_icc, hp2B⟩) h1_bs (by omega)
            exact Finset.mem_filter.mpr ⟨hB_ob, (Finset.mem_filter.mp hp1_bs).2⟩
        have hru_le1 : ru ≤ 1 := by
          refine Finset.card_le_one.mpr (fun B₁ h1 B₂ h2 => ?_)
          obtain ⟨hB₁_1, hB₁_2⟩ := Finset.mem_inter.mp h1
          obtain ⟨hB₂_1, hB₂_2⟩ := Finset.mem_inter.mp h2
          have hB₁_ob := (Finset.mem_filter.mp hB₁_1).1
          have hB₂_ob := (Finset.mem_filter.mp hB₂_1).1
          have hset_eq : ∀ B (hB : B ∈ OB) (h_1 : B ∈ OB1) (h_2 : B ∈ OB2),
              ({(trOf B hB).1, (trOf B hB).2.1, (trOf B hB).2.2} : Finset Nat) = {1, p1, p2} := by
            intro B hB h_1 h_2
            rw [(htrOf_spec B hB).2]; symm
            apply Finset.eq_of_subset_of_card_le
            · intro z hz
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl | rfl
              · rw [← (htrOf_spec B hB).2]; simp [(hOB12_iff_rad B h_1).mp h_2]
              · exact Finset.mem_filter.mpr ⟨hp1_icc, (Finset.mem_filter.mp h_1).2⟩
              · exact Finset.mem_filter.mpr ⟨hp2_icc, (Finset.mem_filter.mp h_2).2⟩
            · obtain ⟨hBk, hnot⟩ := Finset.mem_filter.mp hB
              rw [card_bitSet ψ B, outerBlock_inf_finrank_eq_two 𝒦 hF5 hBk hnot,
                Finset.card_insert_of_notMem (by simp [show 1 ≠ p1 by omega, show 1 ≠ p2 by omega]),
                Finset.card_pair hsh.1]
              decide
          obtain ⟨_, h12_1, h23_1, _, _⟩ := linePG42_bounds_and_xor (htrOf_spec B₁ hB₁_ob).1
          obtain ⟨_, h12_2, h23_2, _, _⟩ := linePG42_bounds_and_xor (htrOf_spec B₂ hB₂_ob).1
          have htr_eq := sorted_triple_eq_of_finset_eq ⟨h12_1, h23_1⟩ ⟨h12_2, h23_2⟩
            ((hset_eq B₁ hB₁_ob hB₁_1 hB₁_2).trans (hset_eq B₂ hB₂_ob hB₂_1 hB₂_2).symm)
          exact congrArg Subtype.val (htrOf_inj ⟨B₁, hB₁_ob⟩ ⟨B₂, hB₂_ob⟩ htr_eq)
        let lu := outsideSpreadTILines.filter (fun (a, b, c) => u == a || u == b || u == c)
        have hlu_props : lu.length = 2 ∧ lu.getD 0 (0, 0, 0) ≠ lu.getD 1 (0, 0, 0) ∧
            (∀ q ∈ lu,
              ((allLinesPG42.filter (fun t =>
                t.1 != 1 && ((2 * u) == t.1 || (2 * u) == t.2.1 || (2 * u) == t.2.2))).filter
                (fun t => projTriple t == q)).length ≤ 2 ∧
              ((allLinesPG42.filter (fun t =>
                t.1 != 1 && (((2 * u) ^^^ 1) == t.1 || ((2 * u) ^^^ 1) == t.2.1 || ((2 * u) ^^^ 1) == t.2.2))).filter
                (fun t => projTriple t == q)).length ≤ 2) :=
          outsideSpreadTI_fiber_u_props hu
        obtain ⟨hlu_len2, hlu_ne, hlu_le2⟩ := hlu_props
        let qA := lu.getD 0 (0, 0, 0)
        let qB := lu.getD 1 (0, 0, 0)
        have hlu_eq : lu = [qA, qB] := by
          rcases h : lu with _ | ⟨x, _ | ⟨y, _ | _⟩⟩
          · rw [h] at hlu_len2; cases hlu_len2
          · rw [h] at hlu_len2; cases hlu_len2
          · dsimp [qA, qB]; simp [h]
          · rw [h] at hlu_len2; simp at hlu_len2
        let tr1 := trSet.filter (fun t => p1 = t.1 ∨ p1 = t.2.1 ∨ p1 = t.2.2)
        let tr2 := trSet.filter (fun t => p2 = t.1 ∨ p2 = t.2.1 ∨ p2 = t.2.2)
        let aA := (tr1.filter (fun t => t.1 ≠ 1 ∧ projTriple t = qA)).card
        let aB := (tr1.filter (fun t => t.1 ≠ 1 ∧ projTriple t = qB)).card
        let bA := (tr2.filter (fun t => t.1 ≠ 1 ∧ projTriple t = qA)).card
        let bB := (tr2.filter (fun t => t.1 ≠ 1 ∧ projTriple t = qB)).card
        have hab_le2 : aA ≤ 2 ∧ aB ≤ 2 ∧ bA ≤ 2 ∧ bB ≤ 2 := by
          have hqA_lu : qA ∈ lu := by rw [hlu_eq]; simp
          have hqB_lu : qB ∈ lu := by rw [hlu_eq]; simp
          have hrA := hlu_le2 qA hqA_lu
          have hrB := hlu_le2 qB hqB_lu
          have hbound_tr : ∀ (p : Nat) (q : Nat × Nat × Nat),
              ((trSet.filter (fun t => p = t.1 ∨ p = t.2.1 ∨ p = t.2.2)).filter
                (fun t => t.1 ≠ 1 ∧ projTriple t = q)).card ≤
              ((allLinesPG42.filter (fun t =>
                t.1 != 1 && (p == t.1 || p == t.2.1 || p == t.2.2))).filter
                (fun t => projTriple t == q)).length := by
            intro p q
            rw [← List.toFinset_card_of_nodup (List.Nodup.filter _ (List.Nodup.filter _ allLinesPG42_nodup))]
            apply Finset.card_le_card; intro t ht
            obtain ⟨ht_f, ht1, hproj⟩ := Finset.mem_filter.mp ht
            obtain ⟨ht_tr, hpt⟩ := Finset.mem_filter.mp ht_f
            rw [List.mem_toFinset, List.mem_filter, List.mem_filter]
            refine ⟨⟨List.mem_toFinset.mp (htrSet_sub42 ht_tr), ?_⟩, beq_iff_eq.mpr hproj⟩
            simp only [Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true, beq_iff_eq]
            exact ⟨ht1, by simpa only [or_assoc] using hpt⟩
          exact ⟨(hbound_tr p1 qA).trans hrA.1, (hbound_tr p1 qB).trans hrB.1,
            (hbound_tr p2 qA).trans hrA.2, (hbound_tr p2 qB).trans hrB.2⟩
        have hS12_inter_le : (S1 ∩ S2).card ≤
            4 * ru + ((d1 - ru) * (d2 - ru) - (aA * bA + aB * bB)) ∧
            aA * bA + aB * bB ≤ (d1 - ru) * (d2 - ru) := by
          let OB1_only := OB1 \ OB2
          let OB2_only := OB2 \ OB1
          have hOB1_only_card : OB1_only.card = d1 - ru := by
            dsimp [OB1_only, ru]; rw [Finset.card_sdiff, Finset.inter_comm, hOB1_d1]
          have hOB2_only_card : OB2_only.card = d2 - ru := by
            dsimp [OB2_only, ru]; rw [Finset.card_sdiff, hOB2_d2]
          have hS12_sub : S1 ∩ S2 ⊆
              (OB1 ∩ OB2).biUnion (fun B => HF.filter (· ∈ B)) ∪
              (OB1_only ×ˢ OB2_only).biUnion (fun P => (HF.filter (· ∈ P.1)) ∩ (HF.filter (· ∈ P.2))) := by
            intro a ha
            obtain ⟨ha1_s, ha2_s⟩ := Finset.mem_inter.mp ha
            rw [show S1 = shadowHF p1 from rfl, hS_bi p1] at ha1_s
            rw [show S2 = shadowHF p2 from rfl, hS_bi p2] at ha2_s
            obtain ⟨B₁, hB₁, haB₁⟩ := Finset.mem_biUnion.mp ha1_s
            obtain ⟨B₂, hB₂, haB₂⟩ := Finset.mem_biUnion.mp ha2_s
            by_cases h12 : B₁ ∈ OB2
            · exact Finset.mem_union.mpr (Or.inl (Finset.mem_biUnion.mpr
                ⟨B₁, Finset.mem_inter.mpr ⟨hB₁, h12⟩, haB₁⟩))
            · by_cases h21 : B₂ ∈ OB1
              · exact Finset.mem_union.mpr (Or.inl (Finset.mem_biUnion.mpr
                  ⟨B₂, Finset.mem_inter.mpr ⟨h21, hB₂⟩, haB₂⟩))
              · exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr
                  ⟨(B₁, B₂), Finset.mem_product.mpr ⟨Finset.mem_sdiff.mpr ⟨hB₁, h12⟩,
                    Finset.mem_sdiff.mpr ⟨hB₂, h21⟩⟩, Finset.mem_inter.mpr ⟨haB₁, haB₂⟩⟩))
          let zeroPairs :=
            (OB1_only.attach.filter (fun x =>
              projTriple (trOf x.1 (Finset.mem_filter.mp (Finset.mem_sdiff.mp x.2).1).1) = qA)).image Subtype.val ×ˢ
            (OB2_only.attach.filter (fun y =>
              projTriple (trOf y.1 (Finset.mem_filter.mp (Finset.mem_sdiff.mp y.2).1).1) = qA)).image Subtype.val ∪
            (OB1_only.attach.filter (fun x =>
              projTriple (trOf x.1 (Finset.mem_filter.mp (Finset.mem_sdiff.mp x.2).1).1) = qB)).image Subtype.val ×ˢ
            (OB2_only.attach.filter (fun y =>
              projTriple (trOf y.1 (Finset.mem_filter.mp (Finset.mem_sdiff.mp y.2).1).1) = qB)).image Subtype.val
          have hzero_sub : zeroPairs ⊆ OB1_only ×ˢ OB2_only := by
            intro P hP
            rcases Finset.mem_union.mp hP with hPA | hPB
            · obtain ⟨h1, h2⟩ := Finset.mem_product.mp hPA
              obtain ⟨x, _, hx_eq⟩ := Finset.mem_image.mp h1
              obtain ⟨y, _, hy_eq⟩ := Finset.mem_image.mp h2
              rw [← Prod.eta P, ← hx_eq, ← hy_eq]
              exact Finset.mem_product.mpr ⟨x.2, y.2⟩
            · obtain ⟨h1, h2⟩ := Finset.mem_product.mp hPB
              obtain ⟨x, _, hx_eq⟩ := Finset.mem_image.mp h1
              obtain ⟨y, _, hy_eq⟩ := Finset.mem_image.mp h2
              rw [← Prod.eta P, ← hx_eq, ← hy_eq]
              exact Finset.mem_product.mpr ⟨x.2, y.2⟩
          have hzero_disj : Disjoint
              ((OB1_only.attach.filter (fun x =>
                projTriple (trOf x.1 (Finset.mem_filter.mp (Finset.mem_sdiff.mp x.2).1).1) = qA)).image Subtype.val ×ˢ
               (OB2_only.attach.filter (fun y =>
                projTriple (trOf y.1 (Finset.mem_filter.mp (Finset.mem_sdiff.mp y.2).1).1) = qA)).image Subtype.val)
              ((OB1_only.attach.filter (fun x =>
                projTriple (trOf x.1 (Finset.mem_filter.mp (Finset.mem_sdiff.mp x.2).1).1) = qB)).image Subtype.val ×ˢ
               (OB2_only.attach.filter (fun y =>
                projTriple (trOf y.1 (Finset.mem_filter.mp (Finset.mem_sdiff.mp y.2).1).1) = qB)).image Subtype.val) := by
            rw [Finset.disjoint_left]
            intro P hPA hPB
            obtain ⟨x₁, hx₁, hEq1⟩ := Finset.mem_image.mp (Finset.mem_product.mp hPA).1
            obtain ⟨x₂, hx₂, hEq2⟩ := Finset.mem_image.mp (Finset.mem_product.mp hPB).1
            have hx_eq : x₁ = x₂ := Subtype.ext (hEq1.trans hEq2.symm)
            subst hx_eq
            exact hlu_ne (((Finset.mem_filter.mp hx₁).2).symm.trans (Finset.mem_filter.mp hx₂).2)
          have h_cnt1 : ∀ (q : Nat × Nat × Nat),
              ((OB1_only.attach.filter (fun x =>
                projTriple (trOf x.1 (Finset.mem_filter.mp (Finset.mem_sdiff.mp x.2).1).1) = q)).image Subtype.val).card =
              (tr1.filter (fun t => t.1 ≠ 1 ∧ projTriple t = q)).card := by
            intro q; rw [Finset.card_image_of_injective _ Subtype.val_injective]
            apply Finset.card_bij (fun x _ => trOf x.1 (Finset.mem_filter.mp (Finset.mem_sdiff.mp x.2).1).1)
            · intro x hx
              obtain ⟨_, hproj⟩ := Finset.mem_filter.mp hx
              obtain ⟨hB1, hnot2⟩ := Finset.mem_sdiff.mp x.2
              have hB_ob := (Finset.mem_filter.mp hB1).1
              have ht1_ne : (trOf x.1 hB_ob).1 ≠ 1 := fun h1 => hnot2 ((hOB12_iff_rad x.1 hB1).mpr h1)
              exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
                ⟨Finset.mem_image.mpr ⟨⟨x.1, hB_ob⟩, Finset.mem_attach _ _, rfl⟩,
                 (h_mem_bitSet_tr x.1 hB_ob p1 hp1_icc).mp (Finset.mem_filter.mp hB1).2⟩,
                ht1_ne, hproj⟩
            · intro x₁ _ x₂ _ heq
              exact Subtype.ext (congrArg (fun z : {B // B ∈ OB} => z.1)
                (htrOf_inj ⟨x₁.1, (Finset.mem_filter.mp (Finset.mem_sdiff.mp x₁.2).1).1⟩
                  ⟨x₂.1, (Finset.mem_filter.mp (Finset.mem_sdiff.mp x₂.2).1).1⟩ heq))
            · intro t ht
              obtain ⟨ht_f, ht1_ne, hproj⟩ := Finset.mem_filter.mp ht
              obtain ⟨ht_tr, hp1_t⟩ := Finset.mem_filter.mp ht_f
              obtain ⟨⟨B, hB_ob⟩, _, rfl⟩ := Finset.mem_image.mp ht_tr
              have hB1 : B ∈ OB1 := Finset.mem_filter.mpr ⟨hB_ob, (h_mem_bitSet_tr B hB_ob p1 hp1_icc).mpr hp1_t⟩
              have hnot2 : B ∉ OB2 := fun hB2 => ht1_ne ((hOB12_iff_rad B hB1).mp hB2)
              exact ⟨⟨B, Finset.mem_sdiff.mpr ⟨hB1, hnot2⟩⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hproj⟩, rfl⟩
          have h_cnt2 : ∀ (q : Nat × Nat × Nat),
              ((OB2_only.attach.filter (fun y =>
                projTriple (trOf y.1 (Finset.mem_filter.mp (Finset.mem_sdiff.mp y.2).1).1) = q)).image Subtype.val).card =
              (tr2.filter (fun t => t.1 ≠ 1 ∧ projTriple t = q)).card := by
            intro q; rw [Finset.card_image_of_injective _ Subtype.val_injective]
            apply Finset.card_bij (fun y _ => trOf y.1 (Finset.mem_filter.mp (Finset.mem_sdiff.mp y.2).1).1)
            · intro y hy
              obtain ⟨_, hproj⟩ := Finset.mem_filter.mp hy
              obtain ⟨hB2, hnot1⟩ := Finset.mem_sdiff.mp y.2
              have hB_ob := (Finset.mem_filter.mp hB2).1
              have ht1_ne : (trOf y.1 hB_ob).1 ≠ 1 := fun h1 => hnot1 ((hOB21_iff_rad y.1 hB2).mpr h1)
              exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
                ⟨Finset.mem_image.mpr ⟨⟨y.1, hB_ob⟩, Finset.mem_attach _ _, rfl⟩,
                 (h_mem_bitSet_tr y.1 hB_ob p2 hp2_icc).mp (Finset.mem_filter.mp hB2).2⟩,
                ht1_ne, hproj⟩
            · intro y₁ _ y₂ _ heq
              exact Subtype.ext (congrArg (fun z : {B // B ∈ OB} => z.1)
                (htrOf_inj ⟨y₁.1, (Finset.mem_filter.mp (Finset.mem_sdiff.mp y₁.2).1).1⟩
                  ⟨y₂.1, (Finset.mem_filter.mp (Finset.mem_sdiff.mp y₂.2).1).1⟩ heq))
            · intro t ht
              obtain ⟨ht_f, ht1_ne, hproj⟩ := Finset.mem_filter.mp ht
              obtain ⟨ht_tr, hp2_t⟩ := Finset.mem_filter.mp ht_f
              obtain ⟨⟨B, hB_ob⟩, _, rfl⟩ := Finset.mem_image.mp ht_tr
              have hB2 : B ∈ OB2 := Finset.mem_filter.mpr ⟨hB_ob, (h_mem_bitSet_tr B hB_ob p2 hp2_icc).mpr hp2_t⟩
              have hnot1 : B ∉ OB1 := fun hB1 => ht1_ne ((hOB21_iff_rad B hB2).mp hB1)
              exact ⟨⟨B, Finset.mem_sdiff.mpr ⟨hB2, hnot1⟩⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hproj⟩, rfl⟩
          have hzero_card : zeroPairs.card = aA * bA + aB * bB := by
            dsimp [zeroPairs]
            rw [Finset.card_union_of_disjoint hzero_disj, Finset.card_product, Finset.card_product,
              h_cnt1 qA, h_cnt2 qA, h_cnt1 qB, h_cnt2 qB]
          have hprod_le : aA * bA + aB * bB ≤ (d1 - ru) * (d2 - ru) := by
            rw [← hzero_card, ← hOB1_only_card, ← hOB2_only_card, ← Finset.card_product]
            exact Finset.card_le_card hzero_sub
          have hzero_empty : ∀ P ∈ zeroPairs,
              ((HF.filter (· ∈ P.1)) ∩ (HF.filter (· ∈ P.2))) = ∅ := by
            intro P hP
            obtain ⟨hP1, hP2⟩ := Finset.mem_product.mp (hzero_sub hP)
            obtain ⟨hB1, hnot2⟩ := Finset.mem_sdiff.mp hP1
            obtain ⟨hB2, hnot1⟩ := Finset.mem_sdiff.mp hP2
            have hB1_ob := (Finset.mem_filter.mp hB1).1
            have hB2_ob := (Finset.mem_filter.mp hB2).1
            have hB_ne : P.1 ≠ P.2 := fun h => hnot1 (h ▸ hB1)
            have ht1_ne : (trOf P.1 hB1_ob).1 ≠ 1 := fun h1 => hnot2 ((hOB12_iff_rad P.1 hB1).mpr h1)
            have ht2_ne : (trOf P.2 hB2_ob).1 ≠ 1 := fun h1 => hnot1 ((hOB21_iff_rad P.2 hB2).mpr h1)
            have htr_ne : trOf P.1 hB1_ob ≠ trOf P.2 hB2_ob := fun h =>
              hB_ne (congrArg Subtype.val (htrOf_inj ⟨P.1, hB1_ob⟩ ⟨P.2, hB2_ob⟩ h))
            have hproj_eq : projTriple (trOf P.1 hB1_ob) = projTriple (trOf P.2 hB2_ob) := by
              rcases Finset.mem_union.mp hP with hPA | hPB
              · obtain ⟨x, hx, hx_eq⟩ := Finset.mem_image.mp (Finset.mem_product.mp hPA).1
                obtain ⟨y, hy, hy_eq⟩ := Finset.mem_image.mp (Finset.mem_product.mp hPA).2
                have hx' : x = ⟨P.1, hP1⟩ := Subtype.ext hx_eq
                have hy' : y = ⟨P.2, hP2⟩ := Subtype.ext hy_eq
                subst hx' hy'
                exact ((Finset.mem_filter.mp hx).2).trans ((Finset.mem_filter.mp hy).2).symm
              · obtain ⟨x, hx, hx_eq⟩ := Finset.mem_image.mp (Finset.mem_product.mp hPB).1
                obtain ⟨y, hy, hy_eq⟩ := Finset.mem_image.mp (Finset.mem_product.mp hPB).2
                have hx' : x = ⟨P.1, hP1⟩ := Subtype.ext hx_eq
                have hy' : y = ⟨P.2, hP2⟩ := Subtype.ext hy_eq
                subst hx' hy'
                exact ((Finset.mem_filter.mp hx).2).trans ((Finset.mem_filter.mp hy).2).symm
            obtain ⟨z, hz1, hz2⟩ := two_nonrad_same_proj_share_vertex
              (htrOf_spec P.1 hB1_ob).1 (htrOf_spec P.2 hB2_ob).1 ht1_ne ht2_ne htr_ne hproj_eq
            have hz_bs1 : z ∈ bitSet ψ P.1 := by rw [← (htrOf_spec P.1 hB1_ob).2]; simp [hz1]
            have hz_bs2 : z ∈ bitSet ψ P.2 := by rw [← (htrOf_spec P.2 hB2_ob).2]; simp [hz2]
            obtain ⟨hz_icc, hzP1⟩ := Finset.mem_filter.mp hz_bs1
            have hzP2 := (Finset.mem_filter.mp hz_bs2).2
            rw [← Finset.disjoint_iff_inter_eq_empty]
            exact disjoint_outerBlocks_diff_F_of_common_F_point 𝒦 (ofBit_mem_F ψ z)
              (ofBit_ne_zero ψ hz_icc) (Finset.mem_filter.mp hB1_ob).1
              (Finset.mem_filter.mp hB2_ob).1 hB_ne hzP1 hzP2
          have hpair_le1 : ∀ P ∈ (OB1_only ×ˢ OB2_only) \ zeroPairs,
              ((HF.filter (· ∈ P.1)) ∩ (HF.filter (· ∈ P.2))).card ≤ 1 := by
            intro P hP
            obtain ⟨hP1, hP2⟩ := Finset.mem_product.mp (Finset.mem_sdiff.mp hP).1
            obtain ⟨hB1, _⟩ := Finset.mem_sdiff.mp hP1
            obtain ⟨hB2, hnot1⟩ := Finset.mem_sdiff.mp hP2
            have hB_ne : P.1 ≠ P.2 := fun h => hnot1 (h ▸ hB1)
            have hle1 := 𝒦.line_at_most_one_block P.1
              (Finset.mem_filter.mp (Finset.mem_filter.mp hB1).1).1 P.2
              (Finset.mem_filter.mp (Finset.mem_filter.mp hB2).1).1 hB_ne
            refine Finset.card_le_one.mpr (fun a₁ ha₁ a₂ ha₂ => ?_)
            have ha₁_notF : a₁ ∉ F := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_inter.mp ha₁).1).1).2
            have ha₂_notF : a₂ ∉ F := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_inter.mp ha₂).1).1).2
            exact eq_of_finrank_le_one_of_ne_zero hle1
              ⟨(Finset.mem_filter.mp (Finset.mem_inter.mp ha₁).1).2,
               (Finset.mem_filter.mp (Finset.mem_inter.mp ha₁).2).2⟩
              ⟨(Finset.mem_filter.mp (Finset.mem_inter.mp ha₂).1).2,
               (Finset.mem_filter.mp (Finset.mem_inter.mp ha₂).2).2⟩
              (by rintro rfl; exact ha₁_notF F.zero_mem)
              (by rintro rfl; exact ha₂_notF F.zero_mem)
          have hbi_drop :
              (OB1_only ×ˢ OB2_only).biUnion (fun P => (HF.filter (· ∈ P.1)) ∩ (HF.filter (· ∈ P.2))) =
              ((OB1_only ×ˢ OB2_only) \ zeroPairs).biUnion (fun P => (HF.filter (· ∈ P.1)) ∩ (HF.filter (· ∈ P.2))) := by
            ext a; simp only [Finset.mem_biUnion, Finset.mem_sdiff]
            constructor
            · rintro ⟨P, hP, ha⟩
              refine ⟨P, ⟨hP, fun hz => ?_⟩, ha⟩
              rw [hzero_empty P hz] at ha; simp at ha
            · rintro ⟨P, ⟨hP, _⟩, ha⟩; exact ⟨P, hP, ha⟩
          refine ⟨?_, hprod_le⟩
          calc (S1 ∩ S2).card
              ≤ ((OB1 ∩ OB2).biUnion (fun B => HF.filter (· ∈ B))).card +
                (((OB1_only ×ˢ OB2_only) \ zeroPairs).biUnion
                  (fun P => (HF.filter (· ∈ P.1)) ∩ (HF.filter (· ∈ P.2)))).card := by
                refine (Finset.card_le_card hS12_sub).trans ?_
                rw [hbi_drop]; exact Finset.card_union_le _ _
            _ ≤ (∑ B ∈ OB1 ∩ OB2, (HF.filter (· ∈ B)).card) +
                (∑ P ∈ (OB1_only ×ˢ OB2_only) \ zeroPairs,
                  ((HF.filter (· ∈ P.1)) ∩ (HF.filter (· ∈ P.2))).card) :=
                Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le
            _ ≤ 4 * ru + ((OB1_only ×ˢ OB2_only) \ zeroPairs).card := by
                refine Nat.add_le_add ?_ ?_
                · rw [Finset.sum_congr rfl (fun B hB =>
                    card_outerBlock_diff_F 𝒦 hF5 (Finset.mem_filter.mp (Finset.mem_inter.mp hB).1).1),
                    Finset.sum_const, smul_eq_mul, Nat.mul_comm]
                · calc ∑ P ∈ (OB1_only ×ˢ OB2_only) \ zeroPairs, _
                      ≤ ∑ _P ∈ (OB1_only ×ˢ OB2_only) \ zeroPairs, 1 := Finset.sum_le_sum hpair_le1
                    _ = ((OB1_only ×ˢ OB2_only) \ zeroPairs).card := by simp
            _ = 4 * ru + ((d1 - ru) * (d2 - ru) - (aA * bA + aB * bB)) := by
                rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hzero_sub, Finset.card_product,
                  hOB1_only_card, hOB2_only_card, hzero_card]
        have h_wt_caseC := caseC_nonfocal_point_trace_weight AF trSet htrSet_sub42 deg hdeg_eq u ru lu rfl qA qB hlu_eq hlu_ne
        have hr1_eq : (tr1.filter (fun t => t.1 = 1)).card = ru := by
          symm
          apply Finset.card_bij (fun B hB => trOf B (Finset.mem_filter.mp (Finset.mem_inter.mp hB).1).1)
          · intro B hB
            obtain ⟨hB1, hB2⟩ := Finset.mem_inter.mp hB
            have hB_ob := (Finset.mem_filter.mp hB1).1
            exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_image.mpr ⟨⟨B, hB_ob⟩, Finset.mem_attach _ _, rfl⟩,
               (h_mem_bitSet_tr B hB_ob p1 hp1_icc).mp (Finset.mem_filter.mp hB1).2⟩,
              (hOB12_iff_rad B hB1).mp hB2⟩
          · intro B₁ h1 B₂ h2 heq
            exact congrArg Subtype.val (htrOf_inj
              ⟨B₁, (Finset.mem_filter.mp (Finset.mem_inter.mp h1).1).1⟩
              ⟨B₂, (Finset.mem_filter.mp (Finset.mem_inter.mp h2).1).1⟩ heq)
          · intro t ht
            obtain ⟨ht_f, ht1⟩ := Finset.mem_filter.mp ht
            obtain ⟨ht_tr, hp1_t⟩ := Finset.mem_filter.mp ht_f
            obtain ⟨⟨B, hB_ob⟩, _, rfl⟩ := Finset.mem_image.mp ht_tr
            have hB1 : B ∈ OB1 := Finset.mem_filter.mpr ⟨hB_ob, (h_mem_bitSet_tr B hB_ob p1 hp1_icc).mpr hp1_t⟩
            have hB2 : B ∈ OB2 := (hOB12_iff_rad B hB1).mpr ht1
            exact ⟨B, Finset.mem_inter.mpr ⟨hB1, hB2⟩, rfl⟩
        have hr2_eq : (tr2.filter (fun t => t.1 = 1)).card = ru := by
          symm
          apply Finset.card_bij (fun B hB => trOf B (Finset.mem_filter.mp (Finset.mem_inter.mp hB).2).1)
          · intro B hB
            obtain ⟨hB1, hB2⟩ := Finset.mem_inter.mp hB
            have hB_ob := (Finset.mem_filter.mp hB2).1
            exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_image.mpr ⟨⟨B, hB_ob⟩, Finset.mem_attach _ _, rfl⟩,
               (h_mem_bitSet_tr B hB_ob p2 hp2_icc).mp (Finset.mem_filter.mp hB2).2⟩,
              (hOB21_iff_rad B hB2).mp hB1⟩
          · intro B₁ h1 B₂ h2 heq
            exact congrArg Subtype.val (htrOf_inj
              ⟨B₁, (Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).1⟩
              ⟨B₂, (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).1⟩ heq)
          · intro t ht
            obtain ⟨ht_f, ht1⟩ := Finset.mem_filter.mp ht
            obtain ⟨ht_tr, hp2_t⟩ := Finset.mem_filter.mp ht_f
            obtain ⟨⟨B, hB_ob⟩, _, rfl⟩ := Finset.mem_image.mp ht_tr
            have hB2 : B ∈ OB2 := Finset.mem_filter.mpr ⟨hB_ob, (h_mem_bitSet_tr B hB_ob p2 hp2_icc).mpr hp2_t⟩
            have hB1 : B ∈ OB1 := (hOB21_iff_rad B hB2).mpr ht1
            exact ⟨B, Finset.mem_inter.mpr ⟨hB1, hB2⟩, rfl⟩
        obtain ⟨hle_d1, hwt1⟩ := h_wt_caseC p1 hp1_2_31 ha1 (hp1_xor ▸ ha2) hsh.2.2.2.1 hr1_eq
        obtain ⟨hle_d2, hwt2⟩ := h_wt_caseC p2 hp2_2_31 ha2 (hp2_xor ▸ ha1) hsh.2.2.2.2.2.2 hr2_eq
        have hcf_eq : unifiedConstFib AF deg u = (40 + d1 * d2) - (6 * d1 + 6 * d2) := by
          unfold unifiedConstFib
          change (if p1 ∈ AF ∧ p2 ∈ AF then 0
            else if p1 ∈ AF ∨ p2 ∈ AF then
              if deg (if p1 ∈ AF then p2 else p1) == 3 then 4 else 0
            else (40 + d1 * d2) - (6 * d1 + 6 * d2)) = _
          simp only [ha1, ha2, and_self, or_self, ↓reduceIte]
        rw [hcf_eq]
        change (HF \ (S1 ∪ S2)).card ≤
          ((40 + d1 * d2) - (6 * d1 + 6 * d2)) + (∑ t ∈ tr1, unifiedPtWt AF deg t p1) +
            (∑ t ∈ tr2, unifiedPtWt AF deg t p2)
        rw [hS12_ident, hwt1, hwt2]
        have hmono_lhs : (32 + (S1 ∩ S2).card) - (4 * d1 + 4 * d2) ≤
            (32 + (4 * ru + ((d1 - ru) * (d2 - ru) - (aA * bA + aB * bB)))) - (4 * d1 + 4 * d2) :=
          Nat.sub_le_sub_right (Nat.add_le_add_left hS12_inter_le.1 32) _
        have harith := caseC_fiber_arith_bool
          ⟨d1, by omega⟩ ⟨d2, by omega⟩ ⟨ru, by omega⟩
          ⟨aA, by omega⟩ ⟨aB, by omega⟩ ⟨bA, by omega⟩ ⟨bB, by omega⟩
          (hdeg_sum7 u hu) hle_d1 hle_d2 hS12_inter_le.2
        dsimp only [d1, d2, tr1, tr2, aA, aB, bA, bB, p1, p2] at *
        omega
  have h_master_unified : ∀ (deg : Nat → Nat)
      (hdeg_eq : ∀ p ∈ Finset.Icc 2 31,
        (trSet.filter (fun t => p = t.1 ∨ p = t.2.1 ∨ p = t.2.2)).card = deg p ∧
        3 ≤ deg p ∧ deg p ≤ 5)
      (hdeg_sum7 : ∀ u ∈ Finset.Icc 1 15, 7 ≤ deg (2 * u) + deg ((2 * u) ^^^ 1)),
      64 ≤ (∑ u ∈ Finset.Icc 1 15, unifiedConstFib AF deg u) +
           (∑ t ∈ trSet, unifiedTraceWt AF deg t) :=
    fun deg hdeg_eq hdeg_sum7 =>
      unified_trace_sum_ge_sixty_four AF trSet htrSet_sub42
        (fun u => (HF \ (shadowHF (2 * u) ∪ shadowHF ((2 * u) ^^^ 1))).card)
        h64_shadow_sum deg (h_unified_fiber deg hdeg_eq hdeg_sum7)
  have h_canon_bridge : ∀ (canonPlanes : List (List Nat)),
      (canonPlanes.map List.toFinset).Nodup →
      IB.image (bitSet ψ) = (canonPlanes.map List.toFinset).toFinset →
      (∀ p ∈ Finset.Icc 1 31,
        (trSet.filter (fun t => p = t.1 ∨ p = t.2.1 ∨ p = t.2.2)).card =
          5 - (canonPlanes.filter (·.contains p)).length) ∧
      (∀ t ∈ trSet,
        canonPlanes.all (fun pl =>
          Nat.ble (([t.1, t.2.1, t.2.2].filter (pl.contains ·)).length) 1) = true) := by
    intro canonPlanes hnd_tf himg_eq
    have hnd_cp : canonPlanes.Nodup := List.Nodup.of_map List.toFinset hnd_tf
    have h_bs_inj_IB : ∀ B₁ ∈ IB, ∀ B₂ ∈ IB, bitSet ψ B₁ = bitSet ψ B₂ → B₁ = B₂ := by
      intro B₁ hB₁ B₂ hB₂ heq
      by_contra hne
      have hle1 := h_blocks_bitSet_inter_le1 (Finset.mem_filter.mp hB₁).1 (Finset.mem_filter.mp hB₂).1 hne
      rw [heq, Finset.inter_self] at hle1
      obtain ⟨hBk, hBF⟩ := Finset.mem_filter.mp hB₂
      have hc7 : (bitSet ψ B₂).card = 7 := by
        rw [card_bitSet ψ B₂, inf_eq_left.mpr hBF, 𝒦.block_finrank B₂ hBk]; rfl
      omega
    refine ⟨?_, ?_⟩
    · intro p hp
      rw [← h_ob_deg_eq_tr_deg p hp]
      have htot5 : (IB.filter (fun B => ofBit ψ p ∈ B)).card +
          (OB.filter (fun B => ofBit ψ p ∈ B)).card = 5 := by
        rw [← 𝒦.five_blocks_through_point _ (ofBit_ne_zero ψ hp)]
        have hun : (IB.filter (fun B => ofBit ψ p ∈ B)) ∪ (OB.filter (fun B => ofBit ψ p ∈ B)) =
            𝒦.blocks.filter (fun B => ofBit ψ p ∈ B) := by
          ext B; simp only [IB, OB, innerBlocks, outerBlocks, Finset.mem_union, Finset.mem_filter]
          by_cases hBF : B ≤ F <;> simp [hBF]
        have hdisj : Disjoint (IB.filter (fun B => ofBit ψ p ∈ B)) (OB.filter (fun B => ofBit ψ p ∈ B)) :=
          Finset.disjoint_left.mpr (fun _ h1 h2 =>
            (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
              (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2)
        rw [← Finset.card_union_of_disjoint hdisj, hun]
      have hIB_p_eq : (IB.filter (fun B => ofBit ψ p ∈ B)).card =
          (canonPlanes.filter (·.contains p)).length := by
        rw [← List.toFinset_card_of_nodup (List.Nodup.filter _ hnd_cp)]
        apply Finset.card_bij (fun B hB =>
          let hmem : bitSet ψ B ∈ (canonPlanes.map List.toFinset).toFinset := by
            rw [← himg_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_filter.mp hB).1
          Classical.choose (List.mem_map.mp (List.mem_toFinset.mp hmem)))
        · intro B hB
          obtain ⟨hB_ib, hpB⟩ := Finset.mem_filter.mp hB
          have hmem : bitSet ψ B ∈ (canonPlanes.map List.toFinset).toFinset := by
            rw [← himg_eq]; exact Finset.mem_image_of_mem _ hB_ib
          have hspec := Classical.choose_spec (List.mem_map.mp (List.mem_toFinset.mp hmem))
          rw [List.mem_toFinset, List.mem_filter]
          refine ⟨hspec.1, List.contains_iff_mem.mpr (List.mem_toFinset.mp ?_)⟩
          rw [hspec.2]; exact Finset.mem_filter.mpr ⟨hp, hpB⟩
        · intro B₁ hB₁ B₂ hB₂ heq
          have hm₁ : bitSet ψ B₁ ∈ (canonPlanes.map List.toFinset).toFinset := by
            rw [← himg_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_filter.mp hB₁).1
          have hm₂ : bitSet ψ B₂ ∈ (canonPlanes.map List.toFinset).toFinset := by
            rw [← himg_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_filter.mp hB₂).1
          have hs₁ := (Classical.choose_spec (List.mem_map.mp (List.mem_toFinset.mp hm₁))).2
          have hs₂ := (Classical.choose_spec (List.mem_map.mp (List.mem_toFinset.mp hm₂))).2
          exact h_bs_inj_IB B₁ (Finset.mem_filter.mp hB₁).1 B₂ (Finset.mem_filter.mp hB₂).1
            (hs₁.symm.trans ((congrArg List.toFinset heq).trans hs₂))
        · intro pl hpl
          obtain ⟨hpl_cp, hp_pl⟩ := List.mem_filter.mp (List.mem_toFinset.mp hpl)
          have htf_in : pl.toFinset ∈ IB.image (bitSet ψ) := by
            rw [himg_eq, List.mem_toFinset]; exact List.mem_map_of_mem hpl_cp
          obtain ⟨B, hB_ib, hB_eq⟩ := Finset.mem_image.mp htf_in
          have hp_bs : p ∈ bitSet ψ B := by
            rw [hB_eq, List.mem_toFinset]; exact List.contains_iff_mem.mp hp_pl
          refine ⟨B, Finset.mem_filter.mpr ⟨hB_ib, (Finset.mem_filter.mp hp_bs).2⟩, ?_⟩
          dsimp only
          have hm : bitSet ψ B ∈ (canonPlanes.map List.toFinset).toFinset := by
            rw [← himg_eq]; exact Finset.mem_image_of_mem _ hB_ib
          have hs := Classical.choose_spec (List.mem_map.mp (List.mem_toFinset.mp hm))
          exact nodup_map_injOn List.toFinset hnd_tf _ hs.1 _ hpl_cp (hs.2.trans hB_eq)
      omega
    · intro t ht
      obtain ⟨⟨B, hB_ob⟩, _, rfl⟩ := Finset.mem_image.mp ht
      rw [List.all_eq_true]; intro pl hpl; rw [Nat.ble_eq]
      have htf_in : pl.toFinset ∈ IB.image (bitSet ψ) := by
        rw [himg_eq, List.mem_toFinset]; exact List.mem_map_of_mem hpl
      obtain ⟨B_in, hB_in, hBin_eq⟩ := Finset.mem_image.mp htf_in
      have hB_ne : B ≠ B_in := fun h =>
        (Finset.mem_filter.mp hB_ob).2 (h ▸ (Finset.mem_filter.mp hB_in).2)
      have hle1 := h_blocks_bitSet_inter_le1 (Finset.mem_filter.mp hB_ob).1
        (Finset.mem_filter.mp hB_in).1 hB_ne
      rw [← (htrOf_spec B hB_ob).2, hBin_eq] at hle1
      obtain ⟨_, h12, h23, _, _⟩ := linePG42_bounds_and_xor (htrOf_spec B hB_ob).1
      have ht_nd : [(trOf B hB_ob).1, (trOf B hB_ob).2.1, (trOf B hB_ob).2.2].Nodup := by
        simp [List.nodup_cons]; omega
      rw [← List.toFinset_card_of_nodup (List.Nodup.filter _ ht_nd)]
      refine (Finset.card_le_card ?_).trans hle1
      intro x hx
      obtain ⟨hx_t, hx_pl⟩ := List.mem_filter.mp (List.mem_toFinset.mp hx)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx_t
      exact Finset.mem_inter.mpr ⟨by simp [hx_t], List.mem_toFinset.mpr (List.contains_iff_mem.mp hx_pl)⟩

  rcases hcanon with ⟨hIB_m4, h1_notA⟩ | ⟨hIB_m5, h1_inA⟩
  · -- **Regime `m = 4`**
    obtain ⟨hdeg_m4_raw, hcand_m4_raw⟩ := h_canon_bridge canonicalM4InnerPlanes hm4_tf_nd hIB_m4
    have hdeg_m4 : ∀ p ∈ Finset.Icc 1 31,
        (trSet.filter (fun t => p = t.1 ∨ p = t.2.1 ∨ p = t.2.2)).card =
          BTree.getD 0 t2PointOuterDegTree p := by
      intro p hp
      rw [hdeg_m4_raw p hp, (m4_m5_point_meta_props hp).1]
    have htr_sub_t2 : trSet ⊆ t2CandidateTraces.toList.toFinset := by
      intro t ht
      have hc := hcand_m4_raw t ht
      rw [(m4_m5_line_meta_props (List.mem_toFinset.mp (htrSet_sub42 ht))).2.1] at hc
      exact List.mem_toFinset.mpr (List.contains_iff_mem.mp hc)
    have hAF_sub_elig : AF ⊆ t2EligiblePoints.toFinset := by
      intro p hpA
      obtain ⟨hp_icc, hpFoc⟩ := Finset.mem_filter.mp hpA
      obtain ⟨hp1, hp31⟩ := Finset.mem_Icc.mp hp_icc
      have hp_ne1 : p ≠ 1 := fun h => h1_notA (h ▸ hpA)
      have hp_ne_r : ofBit ψ p ≠ (r : H) := by
        rw [← ofBit_one ψ hψr]
        intro heq; exact hp_ne1 (ofBit_inj ψ (by omega) (by decide) heq)
      obtain ⟨_, B_in, hBin_ib, hpBin⟩ :=
        focal_ne_radical_mem_some_innerBlock 𝒦 (fun _ h => Submodule.subset_span h) hF5 ωF hrad horth
          hpFoc hp_ne_r

      have hany_p : canonicalM4InnerPlanes.any (·.contains p) = true := by
        have hmem : bitSet ψ B_in ∈ (canonicalM4InnerPlanes.map List.toFinset).toFinset := by
          rw [← hIB_m4]; exact Finset.mem_image_of_mem _ hBin_ib
        obtain ⟨pl, hpl, hpl_eq⟩ := List.mem_map.mp (List.mem_toFinset.mp hmem)
        rw [List.any_eq_true]
        refine ⟨pl, hpl, List.contains_iff_mem.mpr (List.mem_toFinset.mp ?_)⟩
        rw [hpl_eq]; exact Finset.mem_filter.mpr ⟨hp_icc, hpBin⟩
      have hall_orth : (canonicalM4InnerPlanes.all (fun pl =>
          if pl.contains p then pl.all (fun x => sympBit5 p x == 0) else true)) = true := by
        rw [List.all_eq_true]; intro pl hpl
        by_cases hc : pl.contains p = true
        · simp only [hc, ↓reduceIte, List.all_eq_true]; intro x hx; rw [beq_iff_eq]
          have htf_in : pl.toFinset ∈ IB.image (bitSet ψ) := by
            rw [hIB_m4, List.mem_toFinset]; exact List.mem_map_of_mem hpl
          obtain ⟨B', hB'_ib, hB'_eq⟩ := Finset.mem_image.mp htf_in
          have hp_bs' : p ∈ bitSet ψ B' := by
            rw [hB'_eq, List.mem_toFinset]; exact List.contains_iff_mem.mp hc
          have hx_bs' : x ∈ bitSet ψ B' := by rw [hB'_eq, List.mem_toFinset]; exact hx
          have hBG' : B' ≤ betaFlatOfFocus 𝒦 hpFoc :=
            block_le_betaFlat_of_mem_focus 𝒦 (betaFlatOfFocus_spec 𝒦 hpFoc)
              (Finset.mem_filter.mp hB'_ib).1 (Finset.mem_filter.mp hp_bs').2
          have hx32 : x < 32 := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hx_bs').1).2; omega
          exact (focalBitSet_orth_iff 𝒦 (fun _ h => Submodule.subset_span h) ωF horth ψ hψω
            hpFoc (by omega) hx32).mp (hBG' (Finset.mem_filter.mp hx_bs').2)
        · have hcf : pl.contains p = false := Bool.eq_false_iff.mpr hc
          simp only [hcf, Bool.false_eq_true, ↓reduceIte]
      exact List.mem_toFinset.mpr ((m4_m5_point_meta_props hp_icc).2.2 hp_ne1 hany_p hall_orth)
    exact contradiction_of_canonical_m4_regime AF hAF_sub_elig hAF19 trSet htrSet_sub42 htr_sub_t2 hdeg_m4 htr_foc_TI h_master_unified
  · -- **Regime `m = 5`**
    obtain ⟨hdeg_m5_raw, hcand_m5_raw⟩ := h_canon_bridge canonicalM5InnerPlanes hm5_tf_nd hIB_m5
    have h_missing_TI_avoids_AF : ∀ q ∈ outsideSpreadTILines,
        let lifts := ([(0, 0, 0), (0, 1, 1), (1, 0, 1), (1, 1, 0)].map (fun x =>
          sortedTriple ((2 * q.1) ^^^ x.1) ((2 * q.2.1) ^^^ x.2.1) ((2 * q.2.2) ^^^ x.2.2)))
        lifts.toFinset \ (trSet.filter (fun t => projTriple t = q)) ⊆
          lifts.toFinset.filter (fun t => t.1 ∉ AF ∧ t.2.1 ∉ AF ∧ t.2.2 ∉ AF) := by
      rintro ⟨a, b, c⟩ hq_out lifts t ht_sd
      let q : Nat × Nat × Nat := (a, b, c)
      obtain ⟨ht_l, ht_not_tr⟩ := Finset.mem_sdiff.mp ht_sd
      obtain ⟨hq32, hnot_nti_b, hnot_sp_b⟩ := outsideSpreadTI_meta_props hq_out
      have hpre := List.all_eq_true.mp preimage_four_lines_of_pg32_bool (a, b, c) hq32
      have ht_in_flt : t ∈ allLinesPG42.filter (fun t' => t'.1 != 1 && projTriple t' == q) := by
        dsimp only [lifts, q] at hpre ht_l ⊢
        rw [Bool.and_eq_true, beq_iff_eq] at hpre
        rw [hpre.2]; exact List.mem_toFinset.mp ht_l
      obtain ⟨ht42, ht_b⟩ := List.mem_filter.mp ht_in_flt
      rw [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at ht_b
      obtain ⟨ht1_ne, hproj_q⟩ := ht_b
      obtain ⟨h1_lo, h12_lt, h23_lt, h3_hi, h3_xor⟩ := linePG42_bounds_and_xor ht42
      have hti_t : isT2TraceTI t.1 t.2.1 t.2.2 = true := by
        cases hti : isT2TraceTI t.1 t.2.1 t.2.2
        · exfalso
          have hnti_q : q ∈ nonTILinesPG32 := hproj_q ▸ (linePG42_nti_info ht42 hti).2.2.2.2.2.2.2.2
          rw [List.contains_iff_mem.mpr hnti_q] at hnot_nti_b; cases hnot_nti_b
        · rfl
      refine Finset.mem_filter.mpr ⟨ht_l, ?_⟩
      have hno_pt_AF : ∀ p y : Nat,
          (p = t.1 ∨ p = t.2.1 ∨ p = t.2.2) →
          (y = t.1 ∨ y = t.2.1 ∨ y = t.2.2) → p ≠ y → p ∉ AF := by
        intro p y hp_in hy_in hp_ne_y hpA
        obtain ⟨hp_icc, hpFoc⟩ := Finset.mem_filter.mp hpA
        have hy_icc : y ∈ Finset.Icc 1 31 := by
          rcases hy_in with rfl | rfl | rfl <;> exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hs_py0 : sympBit5 p y = 0 := by
          have hti_def := hti_t
          unfold isT2TraceTI at hti_def
          simp only [Bool.and_eq_true, beq_iff_eq] at hti_def
          rcases hti_def with ⟨⟨hs12, hs13⟩, hs23⟩
          rcases hp_in with rfl | rfl | rfl <;> rcases hy_in with rfl | rfl | rfl
          · exact sympBit5_self_zero (by omega)
          · exact hs12
          · exact hs13
          · rw [sympBit5_comm_lt32 (by omega) (by omega)]; exact hs12
          · exact sympBit5_self_zero (by omega)
          · exact hs23
          · rw [sympBit5_comm_lt32 (by omega) (by omega)]; exact hs13
          · rw [sympBit5_comm_lt32 (by omega) (by omega)]; exact hs23
          · exact sympBit5_self_zero (by omega)
        have hy_G : ofBit ψ y ∈ betaFlatOfFocus 𝒦 hpFoc :=
          (focalBitSet_orth_iff 𝒦 (fun _ h => Submodule.subset_span h) ωF horth ψ hψω
            hpFoc (by have := (Finset.mem_Icc.mp hp_icc).2; omega)
            (by have := (Finset.mem_Icc.mp hy_icc).2; omega)).mpr hs_py0
        rw [mem_betaFlatOfFocus_iff 𝒦 hpFoc (ofBit_ne_zero ψ hy_icc)] at hy_G
        have hy_ne_p : ofBit ψ y ≠ ofBit ψ p := fun heq =>
          hp_ne_y (ofBit_inj ψ (by have := (Finset.mem_Icc.mp hy_icc).2; omega)
            (by have := (Finset.mem_Icc.mp hp_icc).2; omega) heq).symm
        rcases hy_G with heq | ⟨B, hBk, hpB, hyB⟩
        · exact hy_ne_p heq
        · have hp_bs : p ∈ bitSet ψ B := Finset.mem_filter.mpr ⟨hp_icc, hpB⟩
          have hy_bs : y ∈ bitSet ψ B := Finset.mem_filter.mpr ⟨hy_icc, hyB⟩
          have hpy_bs : (p ^^^ y) ∈ bitSet ψ B := bitSet_xor_closed ψ hp_bs hy_bs hp_ne_y
          have ht_sub_B : ({t.1, t.2.1, t.2.2} : Finset Nat) ⊆ bitSet ψ B := by
            have h3_set : ({p, y, p ^^^ y} : Finset Nat) = {t.1, t.2.1, t.2.2} := by
              have h12_xor : t.1 ^^^ t.2.1 = t.2.2 := h3_xor.symm
              have h13_xor : t.1 ^^^ t.2.2 = t.2.1 := by rw [← h12_xor, nat_xor_cancel_left]
              have h23_xor : t.2.1 ^^^ t.2.2 = t.1 := by
                rw [← h12_xor, nat_xor_comm t.1 t.2.1, nat_xor_cancel_left]
              rcases hp_in with rfl | rfl | rfl <;> rcases hy_in with rfl | rfl | rfl
              · exact absurd rfl hp_ne_y
              · rw [h12_xor]
              · rw [h13_xor]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl) <;> simp)
              · rw [nat_xor_comm, h12_xor]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl) <;> simp)
              · exact absurd rfl hp_ne_y
              · rw [h23_xor]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl) <;> simp)
              · rw [nat_xor_comm, h13_xor]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl) <;> simp)
              · rw [nat_xor_comm, h23_xor]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl) <;> simp)
              · exact absurd rfl hp_ne_y
            rw [← h3_set]; intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl <;> assumption
          have hB_not_F : ¬ B ≤ F := by
            intro hBF
            have hpl_in : bitSet ψ B ∈ (canonicalM5InnerPlanes.map List.toFinset).toFinset := by
              rw [← hIB_m5]; exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hBk, hBF⟩)
            obtain ⟨pl, hpl_cp, hpl_eq⟩ := List.mem_map.mp (List.mem_toFinset.mp hpl_in)
            have hr_t := (m4_m5_line_meta_props ht42).2.2
            have hrhs_f : (t.1 != 1 && t.2.1 != 1 && t.2.2 != 1 &&
                !canonicalW2Spread.contains (projTriple t)) = true := by
              simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true', hproj_q]
              exact ⟨⟨⟨ht1_ne, by omega⟩, by omega⟩, hnot_sp_b⟩
            rw [hrhs_f] at hr_t
            have hle1 := Nat.ble_eq.mp (List.all_eq_true.mp hr_t pl hpl_cp)
            have h3_in_pl : ([t.1, t.2.1, t.2.2].filter (pl.contains ·)).length = 3 := by
              have hall3 : ∀ z ∈ [t.1, t.2.1, t.2.2], pl.contains z = true := by
                intro z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
                exact List.contains_iff_mem.mpr (List.mem_toFinset.mp
                  (hpl_eq.symm ▸ ht_sub_B (by simp [hz])))
              rw [List.filter_eq_self.mpr hall3]; rfl
            omega
          have hB_ob : B ∈ OB := Finset.mem_filter.mpr ⟨hBk, hB_not_F⟩
          have ht_eq_tr : t = trOf B hB_ob := by
            have hset_eq : ({t.1, t.2.1, t.2.2} : Finset Nat) = bitSet ψ B := by
              apply Finset.eq_of_subset_of_card_le ht_sub_B
              rw [card_bitSet ψ B, outerBlock_inf_finrank_eq_two 𝒦 hF5 hBk hB_not_F,
                Finset.card_insert_of_notMem (by simp; omega), Finset.card_pair (by omega)]
              decide
            obtain ⟨_, htr12, htr23, _, _⟩ := linePG42_bounds_and_xor (htrOf_spec B hB_ob).1
            exact sorted_triple_eq_of_finset_eq ⟨h12_lt, h23_lt⟩ ⟨htr12, htr23⟩
              (hset_eq.trans (htrOf_spec B hB_ob).2.symm)
          exact ht_not_tr (Finset.mem_filter.mpr
            ⟨ht_eq_tr ▸ Finset.mem_image.mpr ⟨⟨B, hB_ob⟩, Finset.mem_attach _ _, rfl⟩, hproj_q⟩)
      exact ⟨hno_pt_AF t.1 t.2.1 (Or.inl rfl) (Or.inr (Or.inl rfl)) (by omega),
        hno_pt_AF t.2.1 t.2.2 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) (by omega),
        hno_pt_AF t.2.2 t.1 (Or.inr (Or.inr rfl)) (Or.inl rfl) (by omega)⟩
    have hAF_sub : AF ⊆ Finset.Icc 1 31 := Finset.filter_subset _ _
    have htr_40 : trSet.card = 40 := by
      dsimp [trSet]; rw [Finset.card_image_of_injective _ htrOf_inj, Finset.card_attach, hOB40]
    exact contradiction_of_canonical_m5_regime AF hAF_sub hAF19 h1_inA trSet htrSet_sub42 htr_40
      hdeg_m5_raw hcand_m5_raw htr_foc_TI h_master_unified h_missing_TI_avoids_AF

/-- **Non-Spanning Hyperplane-Section `β`-Flat Upper Bound (`|β_H| ≤ 18`)**. -/
theorem card_betaFlats_le_eighteen_of_span_ne_top {H : Type*} [AddCommGroup H]
    [Module (ZMod 2) H] [Fintype H] [DecidableEq H]
    (𝒦 : HyperplaneSection H)
    (hns : Submodule.span (ZMod 2) (focalPoints 𝒦 : Set H) ≠ ⊤) :
    (betaFlats 𝒦).card ≤ 18 := by
  have h45 := card_nonFocalPoints_ge_forty_five_of_span_ne_top 𝒦 hns
  have hsum := card_nonFocalPoints_add_card_betaFlats 𝒦
  omega

/-! ## Section 4 & 5: Unconditional Section and Global `2-(7, 3, 1)_2` Transfer Infrastructure -/

/-- General hyperplane-section combine step: given the `45` non-focal bound in the non-spanning
regime, every `HyperplaneSection H` has `44 ≤ (nonFocalPoints 𝒦).card` and
`(betaFlats 𝒦).card ≤ 19`. -/
theorem section_bounds_of_nonspanning_forty_five {H : Type*} [AddCommGroup H]
    [Module (ZMod 2) H] [Fintype H] [DecidableEq H]
    (h_nonspan : ∀ 𝒦' : HyperplaneSection H,
      Submodule.span (ZMod 2) (focalPoints 𝒦' : Set H) ≠ ⊤ → 45 ≤ (nonFocalPoints 𝒦').card)
    (𝒦 : HyperplaneSection H) :
    44 ≤ (nonFocalPoints 𝒦).card ∧
    (betaFlats 𝒦).card ≤ 19 ∧
    44 ≤ (nonBetaFlats 𝒦).card := by
  have h44 : 44 ≤ (nonFocalPoints 𝒦).card := by
    by_cases htop : Submodule.span (ZMod 2) (focalPoints 𝒦 : Set H) = ⊤
    · exact card_nonFocalPoints_ge_forty_four_of_span_top 𝒦 htop
    · exact Nat.le_of_succ_le (h_nonspan 𝒦 htop)
  have hsum := card_nonFocalPoints_add_card_betaFlats 𝒦
  have hnb := card_nonBetaFlats_eq_card_nonFocalPoints 𝒦
  exact ⟨h44, by omega, by omega⟩

/-- Total number of `5`-subspaces in a `7`-dimensional `(ZMod 2)`-vector space is `2667`
(`127 · 63 / 3`). -/
lemma card_five_subspaces_dim_seven {V₇ : Type*} [AddCommGroup V₇]
    [Module (ZMod 2) V₇] [Fintype V₇] [DecidableEq V₇]
    (hV7 : Module.finrank (ZMod 2) V₇ = 7) :
    (Finset.univ.filter (fun F : Submodule (ZMod 2) V₇ => Module.finrank (ZMod 2) F = 5)).card =
      2667 := by
  let Hyps := Finset.univ.filter (fun H : Submodule (ZMod 2) V₇ => Module.finrank (ZMod 2) H = 6)
  let Fives := Finset.univ.filter (fun F : Submodule (ZMod 2) V₇ => Module.finrank (ZMod 2) F = 5)
  have hHyps : Hyps.card = 127 := by
    simpa [Hyps] using card_hyperplanes_zmod2 hV7
  have h_per_H : ∀ H ∈ Hyps, (Fives.filter (fun F => F ≤ H)).card = 63 := by
    intro H hH
    have hH6 : Module.finrank (ZMod 2) H = 6 := (Finset.mem_filter.mp hH).2
    have h63 : (Finset.univ.filter (fun F' : Submodule (ZMod 2) H =>
        Module.finrank (ZMod 2) F' = 5)).card = 63 := by
      simpa using card_hyperplanes_zmod2 hH6
    rw [← h63]
    symm
    apply Finset.card_bij (fun F' _ => F'.map H.subtype)
    · intro F' hF'
      have hF'5 : Module.finrank (ZMod 2) F' = 5 := (Finset.mem_filter.mp hF').2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        Submodule.map_subtype_le H F'⟩
      rw [H.finrank_map_subtype_eq, hF'5]
    · intro F₁' _ F₂' _ heq
      exact Submodule.map_injective_of_injective H.injective_subtype heq
    · intro F hF
      obtain ⟨hF_five, hFH⟩ := Finset.mem_filter.mp hF
      have hF5 : Module.finrank (ZMod 2) F = 5 := (Finset.mem_filter.mp hF_five).2
      refine ⟨F.comap H.subtype, ?_, map_subtype_comap_of_le hFH⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [LinearEquiv.finrank_eq (comapSubtypeLinearEquiv hFH), hF5]
  have h_per_F : ∀ F ∈ Fives, (Hyps.filter (fun H => F ≤ H)).card = 3 := by
    intro F hF
    have hF5 : Module.finrank (ZMod 2) F = 5 := (Finset.mem_filter.mp hF).2
    have hQ2 : Module.finrank (ZMod 2) (V₇ ⧸ F) = 2 := by
      have hq := Submodule.finrank_quotient_add_finrank F
      omega
    have h3 : (Finset.univ.filter (fun Q : Submodule (ZMod 2) (V₇ ⧸ F) =>
        Module.finrank (ZMod 2) Q = 1)).card = 3 := by
      simpa using card_hyperplanes_zmod2 hQ2
    rw [← h3]
    symm
    apply Finset.card_bij (fun Q _ => Q.comap (Submodule.mkQ F))
    · intro Q hQ
      have hQ1 : Module.finrank (ZMod 2) Q = 1 := (Finset.mem_filter.mp hQ).2
      have hFH : F ≤ Q.comap (Submodule.mkQ F) := by
        intro x hx
        rw [Submodule.mem_comap, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero F).mpr hx]
        exact Submodule.zero_mem Q
      have hmap_eq : (Q.comap (Submodule.mkQ F)).map (Submodule.mkQ F) = Q :=
        Submodule.map_comap_eq_self (by
          rw [Submodule.range_mkQ]
          exact le_top)
      let f : (Q.comap (Submodule.mkQ F)) →ₗ[ZMod 2] (V₇ ⧸ F) :=
        (Submodule.mkQ F).comp (Q.comap (Submodule.mkQ F)).subtype
      have hrng : LinearMap.range f = Q := by
        rw [LinearMap.range_comp, Submodule.range_subtype]
        exact hmap_eq
      have hker : LinearMap.ker f = F.comap (Q.comap (Submodule.mkQ F)).subtype := by
        ext ⟨x, hx⟩
        simp [f, Submodule.Quotient.mk_eq_zero]
      have hrn := LinearMap.finrank_range_add_finrank_ker f
      rw [hrng, hQ1, hker, LinearEquiv.finrank_eq (comapSubtypeLinearEquiv hFH), hF5] at hrn
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, hFH⟩
    · intro Q₁ _ Q₂ _ heq
      have hsurj : Function.Surjective (Submodule.mkQ F) := Submodule.Quotient.mk_surjective F
      rw [← Submodule.map_comap_eq_of_surjective hsurj Q₁,
        ← Submodule.map_comap_eq_of_surjective hsurj Q₂, heq]
    · intro H hH
      obtain ⟨hH_hyp, hFH⟩ := Finset.mem_filter.mp hH
      have hH6 : Module.finrank (ZMod 2) H = 6 := (Finset.mem_filter.mp hH_hyp).2
      let Q := H.map (Submodule.mkQ F)
      have hcom : Q.comap (Submodule.mkQ F) = H := by
        rw [Submodule.comap_map_eq, Submodule.ker_mkQ, sup_eq_left.mpr hFH]
      let f : H →ₗ[ZMod 2] (V₇ ⧸ F) := (Submodule.mkQ F).comp H.subtype
      have hrng : LinearMap.range f = Q := by
        rw [LinearMap.range_comp, Submodule.range_subtype]
      have hker : LinearMap.ker f = F.comap H.subtype := by
        ext ⟨x, hx⟩
        simp [f, Submodule.Quotient.mk_eq_zero]
      have hrn := LinearMap.finrank_range_add_finrank_ker f
      rw [hrng, hker, LinearEquiv.finrank_eq (comapSubtypeLinearEquiv hFH), hF5, hH6] at hrn
      exact ⟨Q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, hcom⟩
  have hdouble :
      ∑ H ∈ Hyps, (Fives.filter (fun F => F ≤ H)).card =
        ∑ F ∈ Fives, (Hyps.filter (fun H => F ≤ H)).card := by
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  have hlhs : ∑ H ∈ Hyps, (Fives.filter (fun F => F ≤ H)).card = 127 * 63 := by
    rw [Finset.sum_congr rfl h_per_H, Finset.sum_const, hHyps, smul_eq_mul]
  have hrhs : ∑ F ∈ Fives, (Hyps.filter (fun H => F ≤ H)).card = Fives.card * 3 := by
    rw [Finset.sum_congr rfl h_per_F, Finset.sum_const, smul_eq_mul]
  rw [hlhs, hrhs] at hdouble
  change Fives.card = 2667
  omega

theorem card_nonAlpha_add_alpha_in_hyperplane {V₇ : Type*} [AddCommGroup V₇]
    [Module (ZMod 2) V₇] [Fintype V₇] [DecidableEq V₇]
    (𝒟 : BinaryQFanoDesign V₇)
    (H : Submodule (ZMod 2) V₇) (hH : Module.finrank (ZMod 2) H = 6) :
    ((nonAlphaPoints 𝒟).filter (· ∈ H)).card +
      ((alphaPoints 𝒟).filter (· ∈ H)).card = 63 := by
  have hunion : (nonAlphaPoints 𝒟).filter (· ∈ H) ∪ (alphaPoints 𝒟).filter (· ∈ H) =
      (Finset.univ.erase (0 : V₇)).filter (· ∈ H) := by
    rw [← Finset.filter_union]
    congr 1
    exact Finset.sdiff_union_of_subset (Finset.filter_subset _ _)
  have hdisj : Disjoint ((nonAlphaPoints 𝒟).filter (· ∈ H)) ((alphaPoints 𝒟).filter (· ∈ H)) :=
    Finset.disjoint_filter_filter Finset.disjoint_sdiff.symm
  rw [← Finset.card_union_of_disjoint hdisj, hunion, card_submodule_nonzero H, hH]
  rfl

/-- Apply the binary Griesmer bound once a lower bound is known for the
number of non-`α`-points in every hyperplane. -/
theorem global_alpha_bounds_of_inter_bound {V₇ : Type*} [AddCommGroup V₇]
    [Module (ZMod 2) V₇] [Fintype V₇] [DecidableEq V₇]
    (𝒟 : BinaryQFanoDesign V₇)
    (t : ℕ) (hlocal : ∀ (H : Submodule (ZMod 2) V₇), Module.finrank (ZMod 2) H = 6 →
      t ≤ ((nonAlphaPoints 𝒟).filter (· ∈ H)).card) :
    griesmerThreshold7 t ≤ (nonAlphaPoints 𝒟).card ∧
    (alphaPoints 𝒟).card ≤ 127 - griesmerThreshold7 t := by
  obtain ⟨e⟩ : Nonempty (V₇ ≃ₗ[ZMod 2] (Fin 7 → ZMod 2)) :=
    ⟨(Module.finBasisOfFinrankEq (ZMod 2) V₇ 𝒟.dim_eq_seven).equivFun⟩
  let 𝒩7 : Finset (Fin 7 → ZMod 2) := (nonAlphaPoints 𝒟).image e
  have h𝒩7_card : 𝒩7.card = (nonAlphaPoints 𝒟).card :=
    Finset.card_image_of_injective _ e.injective
  have h0_not : (0 : Fin 7 → ZMod 2) ∉ 𝒩7 := by
    intro h0
    obtain ⟨x, hx, hex⟩ := Finset.mem_image.mp h0
    have hx0 : x = 0 := (LinearEquiv.map_eq_zero_iff e).mp hex
    exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp hx).1).1 hx0
  have hinter : ∀ u : Fin 7 → ZMod 2, u ≠ 0 →
      t ≤ (𝒩7.filter (fun y => ∑ i : Fin 7, u i * y i = 0)).card := by
    intro u hu
    let φu : V₇ →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun x => ∑ i : Fin 7, u i * e x i
        map_add' := fun x y => by simp only [map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := fun c x => by
          simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          ring }
    obtain ⟨i₀, hui₀⟩ : ∃ i : Fin 7, u i ≠ 0 := by
      by_contra hall; push Not at hall; exact hu (funext hall)
    have hsurj : Function.Surjective φu := by
      intro c
      rcases zmod2_smul_cases c with rfl | rfl
      · exact ⟨0, map_zero φu⟩
      · refine ⟨e.symm (Pi.single i₀ 1), ?_⟩
        dsimp [φu]
        rw [e.apply_symm_apply]
        simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
        rcases zmod2_smul_cases (u i₀) with h0 | h1
        · exact absurd h0 hui₀
        · exact h1
    have hrng1 : Module.finrank (ZMod 2) (LinearMap.range φu) = 1 := by
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top]
      exact Module.finrank_self (ZMod 2)
    have hHu6 : Module.finrank (ZMod 2) (LinearMap.ker φu) = 6 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker φu
      rw [hrng1, 𝒟.dim_eq_seven] at hrn
      omega
    have hcard_eq : (𝒩7.filter (fun y => ∑ i : Fin 7, u i * y i = 0)).card =
        ((nonAlphaPoints 𝒟).filter (· ∈ LinearMap.ker φu)).card := by
      symm
      apply Finset.card_bij (fun x _ => e x)
      · intro x hx
        obtain ⟨hxN, hxK⟩ := Finset.mem_filter.mp hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem e hxN, hxK⟩
      · intro x₁ _ x₂ _ heq; exact e.injective heq
      · intro y hy
        obtain ⟨hy7, hy0⟩ := Finset.mem_filter.mp hy
        obtain ⟨x, hxN, rfl⟩ := Finset.mem_image.mp hy7
        exact ⟨x, Finset.mem_filter.mpr ⟨hxN, hy0⟩, rfl⟩
    rw [hcard_eq]
    exact hlocal (LinearMap.ker φu) hHu6
  have hgries := card_ge_griesmerThreshold7_of_hyperplane_inter 𝒩7 h0_not t hinter
  rw [h𝒩7_card] at hgries
  have h127 : (nonAlphaPoints 𝒟).card + (alphaPoints 𝒟).card = 127 := by
    have hsub_α : alphaPoints 𝒟 ⊆ Finset.univ.erase 0 := Finset.filter_subset _ _
    rw [nonAlphaPoints, Finset.card_sdiff_add_card_eq_card hsub_α]
    have hc := card_eq_two_pow_finrank V₇
    rw [𝒟.dim_eq_seven] at hc
    rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : V₇)), Finset.card_univ, hc]
    rfl
  exact ⟨hgries, by omega⟩

/-- Transfer a uniform section bound to a binary Fano design using the Griesmer
bound on non-`α`-points and three hyperplanes per five-subspace. -/
theorem global_qfano_bounds_of_section_bound {V₇ : Type*} [AddCommGroup V₇]
    [Module (ZMod 2) V₇] [Fintype V₇] [DecidableEq V₇]
    (𝒟 : BinaryQFanoDesign V₇)
    (t : ℕ) (hsec : ∀ (H : Submodule (ZMod 2) V₇) (hH : Module.finrank (ZMod 2) H = 6),
      t ≤ (nonFocalPoints (𝒟.restrictToHyperplane H hH)).card) :
    (∀ (H : Submodule (ZMod 2) V₇), Module.finrank (ZMod 2) H = 6 →
      t ≤ ((nonAlphaPoints 𝒟).filter (· ∈ H)).card ∧
      ((alphaPoints 𝒟).filter (· ∈ H)).card ≤ 63 - t) ∧
    griesmerThreshold7 t ≤ (nonAlphaPoints 𝒟).card ∧
    (alphaPoints 𝒟).card ≤ 127 - griesmerThreshold7 t ∧
    (127 * t + 2) / 3 ≤ (Finset.univ.filter (fun F : Submodule (ZMod 2) V₇ =>
      Module.finrank (ZMod 2) F = 5 ∧ ¬ IsDesignBetaFlat 𝒟 F)).card ∧
    (Finset.univ.filter (fun F : Submodule (ZMod 2) V₇ =>
      IsDesignBetaFlat 𝒟 F)).card ≤ 2667 - (127 * t + 2) / 3 := by
  have hH_bounds : ∀ (H : Submodule (ZMod 2) V₇), Module.finrank (ZMod 2) H = 6 →
      t ≤ ((nonAlphaPoints 𝒟).filter (· ∈ H)).card ∧
      ((alphaPoints 𝒟).filter (· ∈ H)).card ≤ 63 - t := by
    intro H hH
    have hbound : t ≤ ((nonAlphaPoints 𝒟).filter (· ∈ H)).card :=
      (hsec H hH).trans (card_nonFocalPoints_le_nonAlphaPoints_inter_hyperplane 𝒟 H hH)
    have h63 := card_nonAlpha_add_alpha_in_hyperplane 𝒟 H hH
    exact ⟨hbound, by omega⟩
  obtain ⟨hgries, halpha⟩ := global_alpha_bounds_of_inter_bound 𝒟 t
    (fun H hH => (hH_bounds H hH).1)
  let Hyps := Finset.univ.filter (fun H : Submodule (ZMod 2) V₇ => Module.finrank (ZMod 2) H = 6)
  let NonBeta5 := Finset.univ.filter (fun F : Submodule (ZMod 2) V₇ =>
    Module.finrank (ZMod 2) F = 5 ∧ ¬ IsDesignBetaFlat 𝒟 F)
  let Beta5 := Finset.univ.filter (fun F : Submodule (ZMod 2) V₇ => IsDesignBetaFlat 𝒟 F)
  have hHyps127 : Hyps.card = 127 := by
    simpa [Hyps] using card_hyperplanes_zmod2 𝒟.dim_eq_seven
  have h_nb_per_H : ∀ H ∈ Hyps, t ≤ (NonBeta5.filter (fun F => F ≤ H)).card := by
    intro H hH
    have hH6 : Module.finrank (ZMod 2) H = 6 := (Finset.mem_filter.mp hH).2
    let 𝒦H := 𝒟.restrictToHyperplane H hH6
    have hbound_nb : t ≤ (nonBetaFlats 𝒦H).card := by
      rw [card_nonBetaFlats_eq_card_nonFocalPoints]
      exact hsec H hH6
    refine hbound_nb.trans ?_
    apply Finset.card_le_card_of_injOn (fun F' : Submodule (ZMod 2) H => F'.map H.subtype)
    · intro F' hF'
      rw [Finset.mem_coe] at hF'
      obtain ⟨hF'5_f, hnot_βH⟩ := Finset.mem_sdiff.mp hF'
      have hF'5 : Module.finrank (ZMod 2) F' = 5 := (Finset.mem_filter.mp hF'5_f).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩,
        Submodule.map_subtype_le H F'⟩
      · rw [H.finrank_map_subtype_eq, hF'5]
      · intro hβV
        have hcom := designBetaFlat_comap_mem_betaFlats 𝒟 hH6 hβV (Submodule.map_subtype_le H F')
        have hself : (F'.map H.subtype).comap H.subtype = F' :=
          Submodule.comap_map_eq_of_injective H.injective_subtype F'
        rw [hself] at hcom
        exact hnot_βH hcom
    · intro F₁' _ F₂' _ heq
      exact Submodule.map_injective_of_injective H.injective_subtype heq
  have h_le3_per_F : ∀ F ∈ NonBeta5, (Hyps.filter (fun H => F ≤ H)).card ≤ 3 := by
    intro F hF
    have hF5 : Module.finrank (ZMod 2) F = 5 := (Finset.mem_filter.mp hF).2.1
    have hle := card_hyperplanes_containing_le 𝒟.dim_eq_seven F
    rw [𝒟.dim_eq_seven, hF5] at hle
    dsimp [Hyps]
    rw [Finset.filter_filter]
    exact hle
  have hinc : 127 * t ≤ ∑ H ∈ Hyps, (NonBeta5.filter (fun F => F ≤ H)).card := by
    calc 127 * t
        = ∑ _H ∈ Hyps, t := by rw [Finset.sum_const, hHyps127, smul_eq_mul]
      _ ≤ ∑ H ∈ Hyps, (NonBeta5.filter (fun F => F ≤ H)).card :=
          Finset.sum_le_sum h_nb_per_H
  have hswap : ∑ H ∈ Hyps, (NonBeta5.filter (fun F => F ≤ H)).card =
      ∑ F ∈ NonBeta5, (Hyps.filter (fun H => F ≤ H)).card := by
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  have h3_mul : ∑ F ∈ NonBeta5, (Hyps.filter (fun H => F ≤ H)).card ≤ NonBeta5.card * 3 := by
    calc ∑ F ∈ NonBeta5, (Hyps.filter (fun H => F ≤ H)).card
        ≤ ∑ _F ∈ NonBeta5, 3 := Finset.sum_le_sum h_le3_per_F
      _ = NonBeta5.card * 3 := by simp
  have hnonBeta : (127 * t + 2) / 3 ≤ NonBeta5.card := by omega
  have h2667 : NonBeta5.card + Beta5.card = 2667 := by
    have hunion : NonBeta5 ∪ Beta5 =
        Finset.univ.filter (fun F : Submodule (ZMod 2) V₇ => Module.finrank (ZMod 2) F = 5) := by
      ext F
      simp only [NonBeta5, Beta5, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨h5, _⟩ | hβ)
        · exact h5
        · exact hβ.1
      · intro h5
        by_cases hβ : IsDesignBetaFlat 𝒟 F
        · exact Or.inr hβ
        · exact Or.inl ⟨h5, hβ⟩
    have hdisj : Disjoint NonBeta5 Beta5 :=
      Finset.disjoint_left.mpr (fun F h1 h2 => (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2)
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
    exact card_five_subspaces_dim_seven 𝒟.dim_eq_seven
  have hbeta : Beta5.card ≤ 2667 - (127 * t + 2) / 3 := by omega
  exact ⟨hH_bounds, hgries, halpha, hnonBeta, hbeta⟩

/-- Global `2-(7, 3, 1)_2` transfer from a `44` hyperplane-section lower bound to all six global
consequences (`44` non-`α` in `H`, `19` `α` in `H`, `92 ≤ |𝒩|`, `|𝒜| ≤ 35`, `≥ 1863` non-`β`-flats,
`≤ 804` design `β`-flats). -/
theorem global_qfano_bounds_of_section_forty_four {V₇ : Type*} [AddCommGroup V₇]
    [Module (ZMod 2) V₇] [Fintype V₇] [DecidableEq V₇]
    (𝒟 : BinaryQFanoDesign V₇)
    (hsec44 : ∀ (H : Submodule (ZMod 2) V₇) (hH : Module.finrank (ZMod 2) H = 6),
      44 ≤ (nonFocalPoints (𝒟.restrictToHyperplane H hH)).card) :
    (∀ (H : Submodule (ZMod 2) V₇), Module.finrank (ZMod 2) H = 6 →
      44 ≤ ((nonAlphaPoints 𝒟).filter (· ∈ H)).card ∧
      ((alphaPoints 𝒟).filter (· ∈ H)).card ≤ 19) ∧
    92 ≤ (nonAlphaPoints 𝒟).card ∧
    (alphaPoints 𝒟).card ≤ 35 ∧
    1863 ≤ (Finset.univ.filter (fun F : Submodule (ZMod 2) V₇ =>
      Module.finrank (ZMod 2) F = 5 ∧ ¬ IsDesignBetaFlat 𝒟 F)).card ∧
    (Finset.univ.filter (fun F : Submodule (ZMod 2) V₇ =>
      IsDesignBetaFlat 𝒟 F)).card ≤ 804 := by
  have hg : griesmerThreshold7 44 = 92 := by
    have hv := griesmerThresholds_valid
    simp only [Bool.and_eq_true, beq_iff_eq] at hv
    exact hv.1.1.1.2
  have h := global_qfano_bounds_of_section_bound 𝒟 44 hsec44
  rw [hg] at h
  exact h

/-- **Unconditional Hyperplane-Section Non-Focal Lower Bound (`44 ≤ |𝒳_H|`, Kurz Problem 8.1)**. -/
theorem card_nonFocalPoints_ge_forty_four {H : Type*} [AddCommGroup H]
    [Module (ZMod 2) H] [Fintype H] [DecidableEq H]
    (𝒦 : HyperplaneSection H) :
    44 ≤ (nonFocalPoints 𝒦).card :=
  (section_bounds_of_nonspanning_forty_five
    (fun 𝒦' hns => card_nonFocalPoints_ge_forty_five_of_span_ne_top 𝒦' hns) 𝒦).1

/-- **Unconditional Hyperplane-Section `β`-Flat Upper Bound (`|β_H| ≤ 19`, Kurz Problem 8.2)**. -/
theorem card_betaFlats_le_nineteen {H : Type*} [AddCommGroup H]
    [Module (ZMod 2) H] [Fintype H] [DecidableEq H]
    (𝒦 : HyperplaneSection H) :
    (betaFlats 𝒦).card ≤ 19 :=
  (section_bounds_of_nonspanning_forty_five
    (fun 𝒦' hns => card_nonFocalPoints_ge_forty_five_of_span_ne_top 𝒦' hns) 𝒦).2.1

/-- **Unconditional Hyperplane-Section Non-`β`-Flat Lower Bound (`44 ≤ |nonBetaFlats 𝒦|`)**. -/
theorem card_nonBetaFlats_ge_forty_four {H : Type*} [AddCommGroup H]
    [Module (ZMod 2) H] [Fintype H] [DecidableEq H]
    (𝒦 : HyperplaneSection H) :
    44 ≤ (nonBetaFlats 𝒦).card :=
  (section_bounds_of_nonspanning_forty_five
    (fun 𝒦' hns => card_nonFocalPoints_ge_forty_five_of_span_ne_top 𝒦' hns) 𝒦).2.2

/-- **Maximum `β`-Flat Bracket `[15, 19]` on `Fin 6 → ZMod 2` (Kurz Problem 8.2)**. -/
theorem max_betaFlats_bracket_fifteen_nineteen :
    (∃ 𝒦 : HyperplaneSection (Fin 6 → ZMod 2), (betaFlats 𝒦).card = 15) ∧
    (∀ 𝒦 : HyperplaneSection (Fin 6 → ZMod 2), (betaFlats 𝒦).card ≤ 19) :=
  ⟨⟨fortyEightHyperplaneSection, fortyEightHyperplaneSection_betaFlats_and_nonFocalPoints.1⟩,
   card_betaFlats_le_nineteen⟩

/-- **Hyperplane Non-`α`-Point Lower Bound (`44 ≤ |𝒩 ∩ H|`)** for any `2-(7, 3, 1)_2` design `𝒟`. -/
theorem card_nonAlphaPoints_inter_hyperplane_ge_forty_four {V₇ : Type*} [AddCommGroup V₇]
    [Module (ZMod 2) V₇] [Fintype V₇] [DecidableEq V₇]
    (𝒟 : BinaryQFanoDesign V₇) {H : Submodule (ZMod 2) V₇}
    (hH : Module.finrank (ZMod 2) H = 6) :
    44 ≤ ((nonAlphaPoints 𝒟).filter (· ∈ H)).card :=
  ((global_qfano_bounds_of_section_forty_four 𝒟
    (fun H' hH' => card_nonFocalPoints_ge_forty_four (𝒟.restrictToHyperplane H' hH'))).1 H hH).1

/-- **Hyperplane `α`-Point Upper Bound (`|𝒜 ∩ H| ≤ 19`)** for any `2-(7, 3, 1)_2` design `𝒟`. -/
theorem card_alphaPoints_inter_hyperplane_le_nineteen {V₇ : Type*} [AddCommGroup V₇]
    [Module (ZMod 2) V₇] [Fintype V₇] [DecidableEq V₇]
    (𝒟 : BinaryQFanoDesign V₇) {H : Submodule (ZMod 2) V₇}
    (hH : Module.finrank (ZMod 2) H = 6) :
    ((alphaPoints 𝒟).filter (· ∈ H)).card ≤ 19 :=
  ((global_qfano_bounds_of_section_forty_four 𝒟
    (fun H' hH' => card_nonFocalPoints_ge_forty_four (𝒟.restrictToHyperplane H' hH'))).1 H hH).2

/-- **Global Non-`α`-Point Lower Bound (`92 ≤ |𝒩|`)** for any `2-(7, 3, 1)_2` design `𝒟`. -/
theorem card_nonAlphaPoints_ge_ninety_two {V₇ : Type*} [AddCommGroup V₇]
    [Module (ZMod 2) V₇] [Fintype V₇] [DecidableEq V₇]
    (𝒟 : BinaryQFanoDesign V₇) :
    92 ≤ (nonAlphaPoints 𝒟).card :=
  (global_qfano_bounds_of_section_forty_four 𝒟
    (fun H' hH' => card_nonFocalPoints_ge_forty_four (𝒟.restrictToHyperplane H' hH'))).2.1

/-- **Global `α`-Point Upper Bound (`|𝒜| ≤ 35`)** for any `2-(7, 3, 1)_2` design `𝒟`. -/
theorem card_alphaPoints_le_thirty_five {V₇ : Type*} [AddCommGroup V₇]
    [Module (ZMod 2) V₇] [Fintype V₇] [DecidableEq V₇]
    (𝒟 : BinaryQFanoDesign V₇) :
    (alphaPoints 𝒟).card ≤ 35 :=
  (global_qfano_bounds_of_section_forty_four 𝒟
    (fun H' hH' => card_nonFocalPoints_ge_forty_four (𝒟.restrictToHyperplane H' hH'))).2.2.1

/-- **Global Non-`β`-Flat Lower Bound (`1863` Five-Subspaces)** for any `2-(7, 3, 1)_2` design `𝒟`. -/
theorem card_nonDesignBetaFlats_ge_1863 {V₇ : Type*} [AddCommGroup V₇]
    [Module (ZMod 2) V₇] [Fintype V₇] [DecidableEq V₇]
    (𝒟 : BinaryQFanoDesign V₇) :
    1863 ≤ (Finset.univ.filter (fun F : Submodule (ZMod 2) V₇ =>
      Module.finrank (ZMod 2) F = 5 ∧ ¬ IsDesignBetaFlat 𝒟 F)).card :=
  (global_qfano_bounds_of_section_forty_four 𝒟
    (fun H' hH' => card_nonFocalPoints_ge_forty_four (𝒟.restrictToHyperplane H' hH'))).2.2.2.1

/-- **Global Design `β`-Flat Upper Bound (`≤ 804` Five-Subspaces)** for any `2-(7, 3, 1)_2` design `𝒟`. -/
theorem card_designBetaFlats_le_804 {V₇ : Type*} [AddCommGroup V₇]
    [Module (ZMod 2) V₇] [Fintype V₇] [DecidableEq V₇]
    (𝒟 : BinaryQFanoDesign V₇) :
    (Finset.univ.filter (fun F : Submodule (ZMod 2) V₇ =>
      IsDesignBetaFlat 𝒟 F)).card ≤ 804 :=
  (global_qfano_bounds_of_section_forty_four 𝒟
    (fun H' hH' => card_nonFocalPoints_ge_forty_four (𝒟.restrictToHyperplane H' hH'))).2.2.2.2

end TruthMines.BinaryQFanoAlphaBounds
