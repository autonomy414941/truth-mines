/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.GroupTheory.PushoutI
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Subgroup.Center
public import TruthMines.Core.GroupTheory.AmalgamatedProduct.CyclicallyReduced

/-!
# Serre's Element Torsion Theorem, Torsion-Free Preservation, and Center Theorem

This module builds directly on Mathlib's `Monoid.PushoutI` and
`TruthMines.Core.GroupTheory.AmalgamatedProduct.CyclicallyReduced` to prove the classical
elementwise torsion and center theorems for amalgamated free products of groups:

* **Serre's Element Torsion Theorem** (`exists_isConj_of_isOfFinOrder`, Serre, *Trees*, Ch. I
  §1.3, Cor. 1; Lyndon & Schupp, *Combinatorial Group Theory*, Ch. IV §2, Thm. 2.7): every element
  of finite order in `Monoid.PushoutI φ` is conjugate to an element of some factor
  `(PushoutI.of i).range`.
* **Torsion-Free Preservation** (`not_isOfFinOrder_of_torsionFree`,
  `not_isOfFinOrder_of_torsionFree_general`): an amalgamated free product of torsion-free groups
  is torsion-free.
* **Center Theorem** (`center_le_range_base`, `base_mem_center_iff`, `mem_center_iff`,
  Magnus, Karrass, & Solitar, *Combinatorial Group Theory*, §4.2, Cor. 4.5): whenever at least two
  distinct factors properly contain the amalgamated subgroup, `Subgroup.center (Monoid.PushoutI φ)`
  is contained in `(base φ).range` and consists precisely of `base φ h` whose image `φ m h` is
  central in every factor `G m`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Core.GroupTheory.AmalgamatedProduct

open Monoid Monoid.CoprodI Monoid.PushoutI

section Torsion

variable {ι : Type*} {G : ι → Type*} {H : Type*}
  [∀ i, Group (G i)] [Group H] {φ : ∀ i, H →* G i}

/-- Every element of finite order in `Monoid.PushoutI φ` is conjugate either to an element of the
amalgam `(base φ).range` or to an element of some factor `(PushoutI.of i).range`. -/
theorem exists_isConj_base_or_of_of_isOfFinOrder (hφ : ∀ i, Function.Injective (φ i))
    {x : PushoutI φ} (hx : IsOfFinOrder x) :
    (∃ h : H, IsConj (base φ h) x) ∨ (∃ (i : ι) (g : G i), IsConj (PushoutI.of (φ := φ) i g) x) := by
  rcases exists_conj_base_or_of_or_cyclicallyReduced hφ x with hbase | hof | ⟨w, hw, h2, hconj⟩
  · exact Or.inl hbase
  · exact Or.inr hof
  · exfalso
    exact not_isOfFinOrder_of_cyclicallyReduced hφ hw h2 (hconj.symm.isOfFinOrder hx)

/-- **Serre's Element Torsion Theorem** (Serre, *Trees*, Ch. I §1.3, Cor. 1; Lyndon & Schupp,
Ch. IV §2, Thm. 2.7): in a nonempty amalgamated free product `Monoid.PushoutI φ`, every element of
finite order is conjugate into some factor `(PushoutI.of i).range`. -/
theorem exists_isConj_of_isOfFinOrder (hφ : ∀ i, Function.Injective (φ i)) [Nonempty ι]
    {x : PushoutI φ} (hx : IsOfFinOrder x) :
    ∃ (i : ι) (g : G i), IsConj (PushoutI.of (φ := φ) i g) x := by
  rcases exists_isConj_base_or_of_of_isOfFinOrder hφ hx with ⟨h, hconj⟩ | hof
  · rcases ‹Nonempty ι› with ⟨i⟩
    refine ⟨i, φ i h, ?_⟩
    rwa [of_apply_eq_base]
  · exact hof

/-- **Torsion-Free Preservation**: if every factor `G i` is torsion-free and `ι` is nonempty,
then `Monoid.PushoutI φ` is torsion-free. -/
theorem not_isOfFinOrder_of_torsionFree (hφ : ∀ i, Function.Injective (φ i)) [Nonempty ι]
    (htf : ∀ (i : ι) (g : G i), g ≠ 1 → ¬ IsOfFinOrder g)
    {x : PushoutI φ} (hx : x ≠ 1) :
    ¬ IsOfFinOrder x := by
  intro hfin
  rcases exists_isConj_of_isOfFinOrder hφ hfin with ⟨i, g, hconj⟩
  have hfin_of : IsOfFinOrder (PushoutI.of (φ := φ) i g) := hconj.symm.isOfFinOrder hfin
  have hfin_g : IsOfFinOrder g := (of_injective hφ i).isOfFinOrder_iff.mp hfin_of
  have hg1 : g ≠ 1 := by
    rintro rfl
    rw [map_one] at hconj
    exact hx (isConj_one_left.mp hconj.symm)
  exact htf i g hg1 hfin_g

/-- **Torsion-Free Preservation (general index type)**: without assuming `Nonempty ι`, if `H` and
every `G i` are torsion-free, then `Monoid.PushoutI φ` is torsion-free. -/
theorem not_isOfFinOrder_of_torsionFree_general (hφ : ∀ i, Function.Injective (φ i))
    (htfH : ∀ h : H, h ≠ 1 → ¬ IsOfFinOrder h)
    (htfG : ∀ (i : ι) (g : G i), g ≠ 1 → ¬ IsOfFinOrder g)
    {x : PushoutI φ} (hx : x ≠ 1) :
    ¬ IsOfFinOrder x := by
  intro hfin
  rcases exists_isConj_base_or_of_of_isOfFinOrder hφ hfin with ⟨h, hconj⟩ | ⟨i, g, hconj⟩
  · have hfin_base : IsOfFinOrder (base φ h) := hconj.symm.isOfFinOrder hfin
    have hfin_h : IsOfFinOrder h := (base_injective hφ).isOfFinOrder_iff.mp hfin_base
    have hh1 : h ≠ 1 := by
      rintro rfl
      rw [map_one] at hconj
      exact hx (isConj_one_left.mp hconj.symm)
    exact htfH h hh1 hfin_h
  · have hfin_of : IsOfFinOrder (PushoutI.of (φ := φ) i g) := hconj.symm.isOfFinOrder hfin
    have hfin_g : IsOfFinOrder g := (of_injective hφ i).isOfFinOrder_iff.mp hfin_of
    have hg1 : g ≠ 1 := by
      rintro rfl
      rw [map_one] at hconj
      exact hx (isConj_one_left.mp hconj.symm)
    exact htfG i g hg1 hfin_g

end Torsion

/-! ### Center Theorem for Amalgamated Free Products -/

section Center

variable {ι : Type*} {G : ι → Type*} {H : Type*}
  [∀ i, Group (G i)] [Group H] {φ : ∀ i, H →* G i}

private lemma exists_not_mem_range_of_lt_top {i : ι} (h : (φ i).range < ⊤) :
    ∃ g : G i, g ∉ (φ i).range := by
  by_contra hall
  push Not at hall
  exact h.ne (eq_top_iff.mpr fun g _ => hall g)

/-- **Center Theorem (containment in the amalgam)** (Magnus, Karrass, & Solitar, §4.2, Cor. 4.5):
whenever at least two distinct factors properly contain the amalgamated subgroup, every central
element of `Monoid.PushoutI φ` lies in `(base φ).range`. -/
theorem center_le_range_base (hφ : ∀ i, Function.Injective (φ i))
    (hproper : ∃ i j : ι, i ≠ j ∧ (φ i).range < ⊤ ∧ (φ j).range < ⊤) :
    Subgroup.center (PushoutI φ) ≤ (base φ).range := by
  intro z hz
  rw [← syllableLength_eq_zero_iff hφ]
  by_contra hne0
  have hpos : 0 < syllableLength hφ z := Nat.pos_of_ne_zero hne0
  rcases exists_reduced_word_of_pos_length hφ hpos with ⟨w, hw, hwz, hwlen⟩
  have hcomm : ∀ y : PushoutI φ, y * z = z * y := fun y => (Subgroup.mem_center_iff.mp hz) y
  cases hl : w.toList with
  | nil => rw [hl] at hwlen; simp at hwlen; omega
  | cons a t =>
    cases t with
    | nil =>
      -- `syllableLength z = 1`: `z = PushoutI.of a.1 a.2` with `a.2 ∉ (φ a.1).range`
      have ha_red : a.2 ∉ (φ a.1).range := hw a (hl ▸ List.mem_cons_self)
      have hz_eq : z = PushoutI.of a.1 a.2 := by
        rw [← hwz, ofCoprodI_word_prod, hl]; simp [listProd]
      -- Pick a factor `k ≠ a.1` with `(φ k).range < ⊤`
      rcases hproper with ⟨i₀, j₀, hij₀, hi₀, hj₀⟩
      have hk_ex : ∃ k : ι, k ≠ a.1 ∧ (φ k).range < ⊤ := by
        by_cases h1 : i₀ = a.1
        · exact ⟨j₀, h1 ▸ hij₀.symm, hj₀⟩
        · exact ⟨i₀, h1, hi₀⟩
      rcases hk_ex with ⟨k, hka, hk_lt⟩
      rcases exists_not_mem_range_of_lt_top hk_lt with ⟨c, hc⟩
      let w₁ : Word G := mkReducedWord [⟨k, c⟩, a]
        (by simp [hka]) (by intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg; rcases hg with rfl | rfl <;> assumption)
      let w₂ : Word G := mkReducedWord [a, ⟨k, c⟩]
        (by simp [hka.symm]) (by intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg; rcases hg with rfl | rfl <;> assumption)
      have heq : ofCoprodI (φ := φ) w₁.prod = ofCoprodI w₂.prod := by
        rw [ofCoprodI_word_prod, ofCoprodI_word_prod]
        simp only [w₁, w₂, mkReducedWord_toList, listProd_cons, listProd_nil, mul_one, ← hz_eq]
        exact hcomm (PushoutI.of k c)
      have hmap := map_fst_eq_of_prod_eq hφ (mkReducedWord_reduced _ _ _) (mkReducedWord_reduced _ _ _) heq
      simp at hmap
      exact hka hmap.1
    | cons b t' =>
      -- `syllableLength z ≥ 2`: compare the first and last letters of `w`
      have hw_ne : (a :: b :: t') ≠ [] := List.cons_ne_nil _ _
      have htail_ne : (b :: t') ≠ [] := List.cons_ne_nil _ _
      let lastW := (a :: b :: t').getLast hw_ne
      have hab : a.1 ≠ b.1 := (List.isChain_cons.mp (hl ▸ w.chain_ne)).1 b (by simp)
      have ha_red : a.2 ∉ (φ a.1).range := hw a (hl ▸ List.mem_cons_self)
      have hb_red : b.2 ∉ (φ b.1).range := hw b (hl ▸ List.mem_cons_of_mem _ List.mem_cons_self)
      by_cases h_ends : a.1 = lastW.1
      · -- First and last index coincide (`= a.1`), and second index `b.1 ≠ a.1`.
        -- Commuting with `PushoutI.of b.1 b.2` yields reduced words with head indices `b.1` vs `a.1`.
        have hch1 : (b :: w.toList).IsChain (fun u v => u.1 ≠ v.1) := by
          rw [hl]
          exact List.isChain_cons.mpr ⟨fun u hu => by
            simp only [List.head?_cons, Option.mem_def] at hu
            have hu' : a = u := Option.some.inj hu
            subst hu'; exact hab.symm, hl ▸ w.chain_ne⟩
        have hred1 : ∀ g ∈ b :: w.toList, g.2 ∉ (φ g.1).range := by
          intro g hg
          rcases List.mem_cons.mp hg with rfl | hg
          · exact hb_red
          · exact hw g hg
        have hch2 : (w.toList ++ [b]).IsChain (fun u v => u.1 ≠ v.1) := by
          refine List.isChain_append.mpr ⟨w.chain_ne, by simp, fun u hu v hv => ?_⟩
          simp only [List.head?_cons, Option.mem_def] at hv
          have hv' : b = v := Option.some.inj hv
          subst hv'
          rw [hl, List.getLast?_eq_some_getLast hw_ne, Option.mem_def] at hu
          have hu' : lastW = u := Option.some.inj hu
          subst hu'
          exact h_ends ▸ hab
        have hred2 : ∀ g ∈ w.toList ++ [b], g.2 ∉ (φ g.1).range := by
          intro g hg
          rcases List.mem_append.mp hg with hg | hg
          · exact hw g hg
          · rcases List.mem_singleton.mp hg with rfl
            exact hb_red
        let w₁ : Word G := mkReducedWord (b :: w.toList) hch1 hred1
        let w₂ : Word G := mkReducedWord (w.toList ++ [b]) hch2 hred2
        have heq : ofCoprodI (φ := φ) w₁.prod = ofCoprodI w₂.prod := by
          rw [ofCoprodI_word_prod, ofCoprodI_word_prod]
          simp only [w₁, w₂, mkReducedWord_toList, listProd_cons, listProd_append, listProd_nil,
            mul_one, ← ofCoprodI_word_prod, hwz]
          exact hcomm (PushoutI.of b.1 b.2)
        have hmap := map_fst_eq_of_prod_eq hφ (mkReducedWord_reduced _ hch1 hred1)
          (mkReducedWord_reduced _ hch2 hred2) heq
        simp [hl] at hmap
        exact hab hmap.1.symm
      · -- First index `a.1 ≠ lastW.1`: `z * of a.1 a.2` has length `L + 1`, while
        -- `of a.1 a.2 * z` has length `≤ L`.
        have hch_r : (w.toList ++ [a]).IsChain (fun u v => u.1 ≠ v.1) := by
          refine List.isChain_append.mpr ⟨w.chain_ne, by simp, fun u hu v hv => ?_⟩
          simp only [List.head?_cons, Option.mem_def] at hv
          have hv' : a = v := Option.some.inj hv
          subst hv'
          rw [hl, List.getLast?_eq_some_getLast hw_ne, Option.mem_def] at hu
          have hu' : lastW = u := Option.some.inj hu
          subst hu'
          exact Ne.symm h_ends
        have hred_r : ∀ g ∈ w.toList ++ [a], g.2 ∉ (φ g.1).range := by
          intro g hg
          rcases List.mem_append.mp hg with hg | hg
          · exact hw g hg
          · rcases List.mem_singleton.mp hg with rfl
            exact ha_red
        let wr : Word G := mkReducedWord (w.toList ++ [a]) hch_r hred_r
        have hlen_r : syllableLength hφ (z * PushoutI.of a.1 a.2) = w.toList.length + 1 := by
          have hprod : ofCoprodI (φ := φ) wr.prod = z * PushoutI.of a.1 a.2 := by
            rw [ofCoprodI_word_prod, mkReducedWord_toList, listProd_append, listProd_cons,
              listProd_nil, mul_one, ← ofCoprodI_word_prod, hwz]
          rw [← hprod, syllableLength_ofCoprodI hφ (mkReducedWord_reduced _ hch_r hred_r)]
          simp
        have htail_ch : (b :: t').IsChain (fun u v => u.1 ≠ v.1) :=
          (List.isChain_cons.mp (hl ▸ w.chain_ne)).2
        have htail_red : ∀ g ∈ (b :: t'), g.2 ∉ (φ g.1).range := fun g hg =>
          hw g (hl ▸ List.mem_cons_of_mem _ hg)
        have hlen_l : syllableLength hφ (PushoutI.of a.1 a.2 * z) ≤ w.toList.length := by
          have hl_eq : PushoutI.of a.1 a.2 * z = PushoutI.of a.1 (a.2 * a.2) * listProd (b :: t') := by
            rw [← hwz, ofCoprodI_word_prod, hl, listProd_cons, ← mul_assoc, map_mul]
          rw [hl_eq]
          by_cases haa : a.2 * a.2 ∈ (φ a.1).range
          · rcases haa with ⟨c, hc⟩
            rw [← hc, of_apply_eq_base, syllableLength_base_mul]
            let wt : Word G := mkReducedWord (b :: t') htail_ch htail_red
            have hwt : ofCoprodI (φ := φ) wt.prod = listProd (b :: t') := by
              rw [ofCoprodI_word_prod]; rfl
            rw [← hwt, syllableLength_ofCoprodI hφ (mkReducedWord_reduced _ htail_ch htail_red)]
            simp [hl]
          · have hch_l : (⟨a.1, a.2 * a.2⟩ :: b :: t' : List (Σ i, G i)).IsChain (fun u v => u.1 ≠ v.1) :=
              List.isChain_cons.mpr ⟨fun u hu => by
                simp only [List.head?_cons, Option.mem_def] at hu
                have hu' : b = u := Option.some.inj hu
                subst hu'; exact hab, htail_ch⟩
            have hred_l : ∀ g ∈ (⟨a.1, a.2 * a.2⟩ :: b :: t' : List (Σ i, G i)),
                g.2 ∉ (φ g.1).range := by
              intro g hg
              rcases List.mem_cons.mp hg with rfl | hg
              · exact haa
              · exact htail_red g hg
            let wl : Word G := mkReducedWord _ hch_l hred_l
            have hwl : ofCoprodI (φ := φ) wl.prod =
                PushoutI.of a.1 (a.2 * a.2) * listProd (b :: t') := by
              rw [ofCoprodI_word_prod]; rfl
            rw [← hwl, syllableLength_ofCoprodI hφ (mkReducedWord_reduced _ hch_l hred_l)]
            simp [hl]
        rw [hcomm (PushoutI.of a.1 a.2)] at hlen_l
        omega

/-- Characterization of which elements of `(base φ).range` lie in `Subgroup.center (PushoutI φ)`. -/
theorem base_mem_center_iff (hφ : ∀ i, Function.Injective (φ i)) [Nonempty ι] (h : H) :
    base φ h ∈ Subgroup.center (PushoutI φ) ↔ ∀ m : ι, φ m h ∈ Subgroup.center (G m) := by
  constructor
  · intro hz m
    rw [Subgroup.mem_center_iff] at hz ⊢
    intro g
    apply of_injective hφ m
    rw [map_mul, map_mul, of_apply_eq_base]
    exact hz (PushoutI.of m g)
  · intro hcent
    rw [Subgroup.mem_center_iff]
    intro y
    induction y using PushoutI.induction_on with
    | of i g =>
      rw [← of_apply_eq_base φ i h, ← map_mul, ← map_mul, (Subgroup.mem_center_iff.mp (hcent i)) g]
    | base h' =>
      rcases ‹Nonempty ι› with ⟨i⟩
      rw [← of_apply_eq_base φ i h', ← of_apply_eq_base φ i h, ← (PushoutI.of i).map_mul,
        ← (PushoutI.of i).map_mul, (Subgroup.mem_center_iff.mp (hcent i)) (φ i h')]
    | mul x₁ x₂ ih₁ ih₂ =>
      calc x₁ * x₂ * base φ h = x₁ * (x₂ * base φ h) := mul_assoc _ _ _
        _ = x₁ * (base φ h * x₂) := by rw [ih₂]
        _ = x₁ * base φ h * x₂ := (mul_assoc _ _ _).symm
        _ = base φ h * x₁ * x₂ := by rw [ih₁]
        _ = base φ h * (x₁ * x₂) := mul_assoc _ _ _

/-- **Center Theorem (full characterization)** (Magnus, Karrass, & Solitar, §4.2, Cor. 4.5):
whenever at least two distinct factors properly contain the amalgamated subgroup, an element `z`
lies in `Subgroup.center (Monoid.PushoutI φ)` if and only if `z = base φ h` for some `h : H`
whose image `φ m h` is central in every factor `G m`. -/
theorem mem_center_iff (hφ : ∀ i, Function.Injective (φ i))
    (hproper : ∃ i j : ι, i ≠ j ∧ (φ i).range < ⊤ ∧ (φ j).range < ⊤)
    (z : PushoutI φ) :
    z ∈ Subgroup.center (PushoutI φ) ↔
      ∃ h : H, base φ h = z ∧ ∀ m : ι, φ m h ∈ Subgroup.center (G m) := by
  have : Nonempty ι := by rcases hproper with ⟨i, _⟩; exact ⟨i⟩
  constructor
  · intro hz
    rcases center_le_range_base hφ hproper hz with ⟨h, rfl⟩
    exact ⟨h, rfl, (base_mem_center_iff hφ h).mp hz⟩
  · rintro ⟨h, rfl, hcent⟩
    exact (base_mem_center_iff hφ h).mpr hcent

end Center

end TruthMines.Core.GroupTheory.AmalgamatedProduct
