module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import TruthMines.Results.ErdosMatchingNearPerfect.BoardReduction

/-!
# Abstract board populations (Types F, J, D), symmetry group action, and transitive orbit averaging.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.ErdosMatchingNearPerfect

open scoped BigOperators

/-! ## Abstract Board System, Orbit Completions, and Bounds (1) & (2) -/

def mkTypeF (k : ℕ) (f : Fin k → Fin k) : Finset (BoardVert k) :=
  Finset.univ.image (fun r : Fin k => (Sum.inr (r, f r) : BoardVert k))

def TypeF (k : ℕ) : Finset (Finset (BoardVert k)) :=
  Finset.univ.image (mkTypeF k)

abbrev ParamJ (k : ℕ) : Type :=
  Fin (k - 1) × Σ r_skip : Fin k, ({r : Fin k // r ≠ r_skip} → Fin k)

def mkTypeJ (k : ℕ) (p : ParamJ k) : Finset (BoardVert k) :=
  insert (Sum.inl p.1)
    ((Finset.univ : Finset {r : Fin k // r ≠ p.2.1}).image
      (fun r => (Sum.inr (r.1, p.2.2 r) : BoardVert k)))

def TypeJ (k : ℕ) : Finset (Finset (BoardVert k)) :=
  Finset.univ.image (mkTypeJ k)

abbrev ParamD (k : ℕ) : Type :=
  Σ r_skip : Fin k,
    Σ r_dbl : {r : Fin k // r ≠ r_skip},
      {pair : Finset (Fin k) // pair ∈ (Finset.univ : Finset (Fin k)).powersetCard 2} ×
      ({r : Fin k // r ≠ r_skip ∧ r ≠ r_dbl.1} → Fin k)

def mkTypeD (k : ℕ) (p : ParamD k) : Finset (BoardVert k) :=
  p.2.2.1.1.image (fun y => (Sum.inr (p.2.1.1, y) : BoardVert k)) ∪
    (Finset.univ : Finset {r : Fin k // r ≠ p.1 ∧ r ≠ p.2.1.1}).image
      (fun r => (Sum.inr (r.1, p.2.2.2 r) : BoardVert k))

def TypeD (k : ℕ) : Finset (Finset (BoardVert k)) :=
  Finset.univ.image (mkTypeD k)

lemma mkTypeF_card (k : ℕ) (f : Fin k → Fin k) :
    (mkTypeF k f).card = k := by
  dsimp [mkTypeF]
  have hinj : Function.Injective (fun r : Fin k => (Sum.inr (r, f r) : BoardVert k)) := by
    intro r₁ r₂ h
    exact (Prod.mk.inj (Sum.inr.inj h)).1
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

lemma mkTypeF_injective (k : ℕ) : Function.Injective (mkTypeF k) := by
  intro f₁ f₂ hEq
  funext r
  have hmem : (Sum.inr (r, f₁ r) : BoardVert k) ∈ mkTypeF k f₂ := by
    rw [← hEq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ r)
  rcases Finset.mem_image.mp hmem with ⟨r', _, h⟩
  have hprod := Prod.mk.inj (Sum.inr.inj h)
  have hr : r' = r := hprod.1
  subst hr
  exact hprod.2.symm

lemma card_TypeF (k : ℕ) : (TypeF k).card = k ^ k := by
  dsimp [TypeF]
  rw [Finset.card_image_of_injective _ (mkTypeF_injective k), Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin]

lemma fin_compl_one_card {k : ℕ} (_hk : 1 ≤ k) (r₀ : Fin k) :
    Fintype.card {r : Fin k // r ≠ r₀} = k - 1 := by
  rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]

lemma fin_compl_two_card {k : ℕ} (hk : 2 ≤ k) (r₀ r₁ : Fin k) (hne : r₁ ≠ r₀) :
    Fintype.card {r : Fin k // r ≠ r₀ ∧ r ≠ r₁} = k - 2 := by
  have hEq :
      (Finset.univ.filter (fun r : Fin k => r ≠ r₀ ∧ r ≠ r₁)) =
        ((Finset.univ : Finset (Fin k)).erase r₀).erase r₁ := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    tauto
  rw [Fintype.card_subtype, hEq,
    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ r₁⟩),
    Finset.card_erase_of_mem (Finset.mem_univ r₀), Finset.card_univ, Fintype.card_fin]
  omega

lemma mkTypeJ_card {k : ℕ} (hk : 1 ≤ k) (p : ParamJ k) :
    (mkTypeJ k p).card = k := by
  dsimp [mkTypeJ]
  have hNot : (Sum.inl p.1 : BoardVert k) ∉
      (Finset.univ : Finset {r : Fin k // r ≠ p.2.1}).image
        (fun r => (Sum.inr (r.1, p.2.2 r) : BoardVert k)) := by
    simp
  have hinj : Function.Injective
      (fun r : {r : Fin k // r ≠ p.2.1} => (Sum.inr (r.1, p.2.2 r) : BoardVert k)) := by
    intro r₁ r₂ h
    exact Subtype.ext (Prod.mk.inj (Sum.inr.inj h)).1
  rw [Finset.card_insert_of_notMem hNot, Finset.card_image_of_injective _ hinj,
    Finset.card_univ, fin_compl_one_card hk p.2.1]
  omega

lemma mkTypeJ_injective {k : ℕ} (_hk : 2 ≤ k) : Function.Injective (mkTypeJ k) := by
  intro p₁ p₂ hEq
  rcases p₁ with ⟨g₁, ⟨r₁, f₁⟩⟩
  rcases p₂ with ⟨g₂, ⟨r₂, f₂⟩⟩
  have hg : g₁ = g₂ := by
    have hmem : (Sum.inl g₁ : BoardVert k) ∈ mkTypeJ k (g₂, ⟨r₂, f₂⟩) := by
      rw [← hEq]; exact Finset.mem_insert_self _ _
    rcases Finset.mem_insert.mp hmem with h | hImg
    · exact Sum.inl.inj h
    · rcases Finset.mem_image.mp hImg with ⟨_, _, h⟩; cases h
  subst hg
  have hr : r₁ = r₂ := by
    by_contra hne
    have hmem : (Sum.inr (r₂, f₁ ⟨r₂, Ne.symm hne⟩) : BoardVert k) ∈ mkTypeJ k (g₁, ⟨r₂, f₂⟩) := by
      rw [← hEq]
      exact Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (Finset.mem_univ (⟨r₂, Ne.symm hne⟩ : {r : Fin k // r ≠ r₁})))
    rcases Finset.mem_insert.mp hmem with h | hImg
    · cases h
    · rcases Finset.mem_image.mp hImg with ⟨r', _, h⟩
      exact r'.2 (Prod.mk.inj (Sum.inr.inj h)).1
  subst hr
  congr 2
  funext r
  have hmem : (Sum.inr (r.1, f₁ r) : BoardVert k) ∈ mkTypeJ k (g₁, ⟨r₁, f₂⟩) := by
    rw [← hEq]
    exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ r))
  rcases Finset.mem_insert.mp hmem with h | hImg
  · cases h
  · rcases Finset.mem_image.mp hImg with ⟨r', _, h⟩
    have hprod := Prod.mk.inj (Sum.inr.inj h)
    have hr' : r' = r := Subtype.ext hprod.1
    subst hr'
    exact hprod.2.symm

lemma card_TypeJ {k : ℕ} (hk : 2 ≤ k) : (TypeJ k).card = (k - 1) * k ^ k := by
  dsimp [TypeJ]
  rw [Finset.card_image_of_injective _ (mkTypeJ_injective hk), Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_sigma]
  have hInner : ∀ r_skip : Fin k,
      Fintype.card ({r : Fin k // r ≠ r_skip} → Fin k) = k ^ (k - 1) := by
    intro r_skip
    rw [Fintype.card_fun, Fintype.card_fin, fin_compl_one_card (by omega) r_skip]
  rw [Finset.sum_congr rfl (fun x _ => hInner x), Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hpow : k * k ^ (k - 1) = k ^ k := by
    calc
      k * k ^ (k - 1) = k ^ (k - 1) * k := Nat.mul_comm _ _
      _ = k ^ (k - 1 + 1) := (pow_succ k (k - 1)).symm
      _ = k ^ k := by rw [Nat.sub_add_cancel (by omega : 1 ≤ k)]
  rw [hpow]

lemma mkTypeD_card {k : ℕ} (hk : 2 ≤ k) (p : ParamD k) :
    (mkTypeD k p).card = k := by
  dsimp [mkTypeD]
  have hDisj : Disjoint
      (p.2.2.1.1.image (fun y => (Sum.inr (p.2.1.1, y) : BoardVert k)))
      ((Finset.univ : Finset {r : Fin k // r ≠ p.1 ∧ r ≠ p.2.1.1}).image
        (fun r => (Sum.inr (r.1, p.2.2.2 r) : BoardVert k))) := by
    rw [Finset.disjoint_left]
    intro u hu₁ hu₂
    rcases Finset.mem_image.mp hu₁ with ⟨y, _, rfl⟩
    rcases Finset.mem_image.mp hu₂ with ⟨r, _, h⟩
    exact r.2.2 (Prod.mk.inj (Sum.inr.inj h)).1
  have hinj1 : Function.Injective (fun y : Fin k => (Sum.inr (p.2.1.1, y) : BoardVert k)) := by
    intro y₁ y₂ h; exact (Prod.mk.inj (Sum.inr.inj h)).2
  have hinj2 : Function.Injective
      (fun r : {r : Fin k // r ≠ p.1 ∧ r ≠ p.2.1.1} =>
        (Sum.inr (r.1, p.2.2.2 r) : BoardVert k)) := by
    intro r₁ r₂ h; exact Subtype.ext (Prod.mk.inj (Sum.inr.inj h)).1
  have hPairCard : p.2.2.1.1.card = 2 := (Finset.mem_powersetCard.mp p.2.2.1.2).2
  rw [Finset.card_union_of_disjoint hDisj,
    Finset.card_image_of_injective _ hinj1, hPairCard,
    Finset.card_image_of_injective _ hinj2, Finset.card_univ,
    fin_compl_two_card hk p.1 p.2.1.1 p.2.1.2]
  omega

lemma slice_mkTypeD_card {k : ℕ} (p : ParamD k) (r : Fin k) :
    (mkTypeD k p ∩ boardBlock k r).card =
      if r = p.1 then 0 else if r = p.2.1.1 then 2 else 1 := by
  split_ifs with hr1 hr2
  · subst hr1
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro u hu
    rcases Finset.mem_inter.mp hu with ⟨huD, huB⟩
    rcases Finset.mem_image.mp huB with ⟨y, _, rfl⟩
    rcases Finset.mem_union.mp huD with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨_, _, h⟩
      exact p.2.1.2 (Prod.mk.inj (Sum.inr.inj h)).1
    · rcases Finset.mem_image.mp h2 with ⟨r', _, h⟩
      exact r'.2.1 (Prod.mk.inj (Sum.inr.inj h)).1
  · subst hr2
    have hEq : mkTypeD k p ∩ boardBlock k p.2.1.1 =
        p.2.2.1.1.image (fun y => (Sum.inr (p.2.1.1, y) : BoardVert k)) := by
      ext u
      simp only [mkTypeD, boardBlock, Finset.mem_inter, Finset.mem_union, Finset.mem_image,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨(⟨y, hy, h1⟩ | ⟨r', h2⟩), ⟨y', rfl⟩⟩
        · exact ⟨y, hy, h1⟩
        · exfalso; exact r'.2.2 (Prod.mk.inj (Sum.inr.inj h2)).1
      · rintro ⟨y, hy, rfl⟩
        exact ⟨Or.inl ⟨y, hy, rfl⟩, ⟨y, rfl⟩⟩
    have hinj : Function.Injective (fun y : Fin k => (Sum.inr (p.2.1.1, y) : BoardVert k)) := by
      intro y₁ y₂ h; exact (Prod.mk.inj (Sum.inr.inj h)).2
    rw [hEq, Finset.card_image_of_injective _ hinj]
    exact (Finset.mem_powersetCard.mp p.2.2.1.2).2
  · let rSub : {x : Fin k // x ≠ p.1 ∧ x ≠ p.2.1.1} := ⟨r, hr1, hr2⟩
    have hEq : mkTypeD k p ∩ boardBlock k r = {Sum.inr (r, p.2.2.2 rSub)} := by
      ext u
      simp only [mkTypeD, boardBlock, Finset.mem_inter, Finset.mem_union, Finset.mem_image,
        Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨(⟨y, _, hEq1⟩ | ⟨r', hEq2⟩), ⟨y', rfl⟩⟩
        · exfalso; exact hr2 (Prod.mk.inj (Sum.inr.inj hEq1)).1.symm
        · have hprod := Prod.mk.inj (Sum.inr.inj hEq2)
          have hr' : r' = rSub := Subtype.ext hprod.1
          subst hr'
          rw [← hprod.2]
      · rintro rfl
        exact ⟨Or.inr ⟨rSub, rfl⟩, ⟨p.2.2.2 rSub, rfl⟩⟩
    rw [hEq, Finset.card_singleton]

lemma mkTypeD_injective (k : ℕ) : Function.Injective (mkTypeD k) := by
  intro p₁ p₂ hEq
  have hSlice : ∀ r : Fin k,
      (if r = p₁.1 then 0 else if r = p₁.2.1.1 then 2 else 1) =
        (if r = p₂.1 then 0 else if r = p₂.2.1.1 then 2 else 1) := by
    intro r
    rw [← slice_mkTypeD_card p₁ r, ← slice_mkTypeD_card p₂ r, hEq]
  have hr1 : p₁.1 = p₂.1 := by
    have h0 := hSlice p₁.1
    by_cases h : p₁.1 = p₂.1
    · exact h
    · exfalso
      rw [ite_eq_left rfl, ite_eq_right h] at h0
      by_cases h2 : p₁.1 = p₂.2.1.1
      · rw [ite_eq_left h2] at h0; omega
      · rw [ite_eq_right h2] at h0; omega
  rcases p₁ with ⟨r_s1, ⟨⟨r_d1, hd1⟩, ⟨pair1, f1⟩⟩⟩
  rcases p₂ with ⟨r_s2, ⟨⟨r_d2, hd2⟩, ⟨pair2, f2⟩⟩⟩
  dsimp at hr1
  subst hr1
  have hrd : r_d1 = r_d2 := by
    have h2 := hSlice r_d1
    dsimp at h2
    by_cases h : r_d1 = r_d2
    · exact h
    · exfalso
      rw [ite_eq_right hd1, ite_eq_left rfl, ite_eq_right hd1, ite_eq_right h] at h2
      omega
  subst hrd
  congr 2
  apply Prod.ext
  · apply Subtype.ext
    ext y
    have hmem_iff :
        (Sum.inr (r_d1, y) : BoardVert k) ∈
          mkTypeD k ⟨r_s1, ⟨⟨r_d1, hd1⟩, ⟨pair1, f1⟩⟩⟩ ↔
        (Sum.inr (r_d1, y) : BoardVert k) ∈
          mkTypeD k ⟨r_s1, ⟨⟨r_d1, hd2⟩, ⟨pair2, f2⟩⟩⟩ := by
      rw [hEq]
    have hSide : ∀ (hd : r_d1 ≠ r_s1) (pair : {P : Finset (Fin k) // P ∈ Finset.univ.powersetCard 2})
        (f : {r : Fin k // r ≠ r_s1 ∧ r ≠ r_d1} → Fin k),
        ((Sum.inr (r_d1, y) : BoardVert k) ∈ mkTypeD k ⟨r_s1, ⟨⟨r_d1, hd⟩, ⟨pair, f⟩⟩⟩ ↔
          y ∈ pair.1) := by
      intro hd pair f
      simp only [mkTypeD, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨y', hy', h⟩ | ⟨r', h⟩)
        · exact (Prod.mk.inj (Sum.inr.inj h)).2 ▸ hy'
        · exfalso; exact r'.2.2 (Prod.mk.inj (Sum.inr.inj h)).1
      · intro hy; exact Or.inl ⟨y, hy, rfl⟩
    rwa [hSide hd1 pair1 f1, hSide hd2 pair2 f2] at hmem_iff
  · funext r
    have hmem :
        (Sum.inr (r.1, f1 r) : BoardVert k) ∈
          mkTypeD k ⟨r_s1, ⟨⟨r_d1, hd2⟩, ⟨pair2, f2⟩⟩⟩ := by
      rw [← hEq]
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ r))
    rcases Finset.mem_union.mp hmem with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨_, _, h⟩
      exfalso; exact r.2.2 (Prod.mk.inj (Sum.inr.inj h)).1.symm
    · rcases Finset.mem_image.mp h2 with ⟨r', _, h⟩
      have hprod := Prod.mk.inj (Sum.inr.inj h)
      have hr' : r' = r := Subtype.ext hprod.1
      subst hr'
      exact hprod.2.symm

lemma two_mul_card_TypeD {k : ℕ} (hk : 2 ≤ k) :
    2 * (TypeD k).card = (k - 1) ^ 2 * k ^ k := by
  dsimp [TypeD]
  rw [Finset.card_image_of_injective _ (mkTypeD_injective k), Finset.card_univ,
    Fintype.card_sigma]
  simp_rw [Fintype.card_sigma]
  have hInner : ∀ r_skip : Fin k,
      (∑ r_dbl : {r : Fin k // r ≠ r_skip},
        Fintype.card ({pair : Finset (Fin k) //
          pair ∈ (Finset.univ : Finset (Fin k)).powersetCard 2} ×
          ({r : Fin k // r ≠ r_skip ∧ r ≠ r_dbl.1} → Fin k))) =
      (k - 1) * (k.choose 2 * k ^ (k - 2)) := by
    intro r_skip
    have hInner2 : ∀ r_dbl : {r : Fin k // r ≠ r_skip},
        Fintype.card ({pair : Finset (Fin k) //
          pair ∈ (Finset.univ : Finset (Fin k)).powersetCard 2} ×
          ({r : Fin k // r ≠ r_skip ∧ r ≠ r_dbl.1} → Fin k)) =
        k.choose 2 * k ^ (k - 2) := by
      intro r_dbl
      rw [Fintype.card_prod, Fintype.card_coe, Finset.card_powersetCard,
        Finset.card_univ, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin,
        fin_compl_two_card hk r_skip r_dbl.1 r_dbl.2]
    rw [Finset.sum_congr rfl (fun x _ => hInner2 x), Finset.sum_const,
      Finset.card_univ, fin_compl_one_card (by omega) r_skip, smul_eq_mul]
  have hOuter :
      (∑ r_skip : Fin k,
        ∑ r_dbl : {r : Fin k // r ≠ r_skip},
          Fintype.card ({pair : Finset (Fin k) //
            pair ∈ (Finset.univ : Finset (Fin k)).powersetCard 2} ×
            ({r : Fin k // r ≠ r_skip ∧ r ≠ r_dbl.1} → Fin k))) =
      k * ((k - 1) * (k.choose 2 * k ^ (k - 2))) := by
    rw [Finset.sum_congr rfl (fun x _ => hInner x), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [hOuter]
  have hChoose2 : 2 * k.choose 2 = k * (k - 1) := by
    have h := Nat.descFactorial_eq_factorial_mul_choose k 2
    have hdesc : k.descFactorial 2 = k * (k - 1) := by
      rw [Nat.descFactorial_succ, Nat.descFactorial_one, Nat.mul_comm]
    have hfac : (2 : ℕ).factorial = 2 := rfl
    rw [hdesc, hfac] at h
    exact h.symm
  have hpow : k * (k * k ^ (k - 2)) = k ^ k := by
    calc
      k * (k * k ^ (k - 2)) = k ^ (k - 2 + 2) := by
        rw [pow_add, pow_two]; ring
      _ = k ^ k := by rw [Nat.sub_add_cancel hk]
  calc
    2 * (k * ((k - 1) * (k.choose 2 * k ^ (k - 2))))
        = (k - 1) * (2 * k.choose 2) * (k * k ^ (k - 2)) := by ring
    _ = (k - 1) * (k * (k - 1)) * (k * k ^ (k - 2)) := by rw [hChoose2]
    _ = (k - 1) ^ 2 * (k * (k * k ^ (k - 2))) := by ring
    _ = (k - 1) ^ 2 * k ^ k := by rw [hpow]

/-! ### Slice Characterizations, Widths, and Disjointness of `TypeF`, `TypeJ`, `TypeD` -/

lemma mem_TypeF_of_slices {k : ℕ} {R : Finset (BoardVert k)}
    (hcard : R.card = k)
    (hB : ∀ r : Fin k, (R ∩ boardBlock k r).card = 1) :
    R ∈ TypeF k := by
  have hEx : ∀ r : Fin k, ∃ y : Fin k, (Sum.inr (r, y) : BoardVert k) ∈ R := by
    intro r
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by rw [hB r]; exact Nat.one_pos)
    rcases Finset.mem_inter.mp hu with ⟨huR, huB⟩
    rcases Finset.mem_image.mp huB with ⟨y, _, rfl⟩
    exact ⟨y, huR⟩
  choose f hf using hEx
  have hSub : mkTypeF k f ⊆ R := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨r, _, rfl⟩
    exact hf r
  have hEq : mkTypeF k f = R :=
    Finset.eq_of_subset_of_card_le hSub (by rw [hcard, mkTypeF_card])
  exact Finset.mem_image.mpr ⟨f, Finset.mem_univ f, hEq⟩

lemma mem_TypeJ_of_slices {k : ℕ} (hk : 1 ≤ k) {R : Finset (BoardVert k)}
    (hcard : R.card = k)
    (hG0 : (R ∩ boardG0 k).card = 1)
    (r_skip : Fin k)
    (hB : ∀ r : Fin k, r ≠ r_skip → (R ∩ boardBlock k r).card = 1) :
    R ∈ TypeJ k := by
  obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (by rw [hG0]; exact Nat.one_pos)
  rcases Finset.mem_inter.mp hu₀ with ⟨hu₀R, hu₀G⟩
  rcases Finset.mem_image.mp hu₀G with ⟨g, _, rfl⟩
  have hEx : ∀ r : {r : Fin k // r ≠ r_skip},
      ∃ y : Fin k, (Sum.inr (r.1, y) : BoardVert k) ∈ R := by
    intro r
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by rw [hB r.1 r.2]; exact Nat.one_pos)
    rcases Finset.mem_inter.mp hu with ⟨huR, huB⟩
    rcases Finset.mem_image.mp huB with ⟨y, _, rfl⟩
    exact ⟨y, huR⟩
  choose f hf using hEx
  let p : ParamJ k := (g, ⟨r_skip, f⟩)
  have hSub : mkTypeJ k p ⊆ R := by
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | huImg
    · exact hu₀R
    · rcases Finset.mem_image.mp huImg with ⟨r, _, rfl⟩
      exact hf r
  have hEq : mkTypeJ k p = R :=
    Finset.eq_of_subset_of_card_le hSub (by rw [hcard, mkTypeJ_card hk])
  exact Finset.mem_image.mpr ⟨p, Finset.mem_univ p, hEq⟩

lemma mem_TypeD_of_slices {k : ℕ} (hk : 2 ≤ k) {R : Finset (BoardVert k)}
    (hcard : R.card = k)
    (r_skip r_dbl : Fin k) (hne : r_dbl ≠ r_skip)
    (hDbl : (R ∩ boardBlock k r_dbl).card = 2)
    (hRest : ∀ r : Fin k, r ≠ r_skip → r ≠ r_dbl → (R ∩ boardBlock k r).card = 1) :
    R ∈ TypeD k := by
  let pairSet : Finset (Fin k) :=
    Finset.univ.filter (fun y : Fin k => (Sum.inr (r_dbl, y) : BoardVert k) ∈ R)
  have hPairImg :
      pairSet.image (fun y => (Sum.inr (r_dbl, y) : BoardVert k)) = R ∩ boardBlock k r_dbl := by
    ext u
    simp only [pairSet, boardBlock, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_inter]
    constructor
    · rintro ⟨y, hyR, rfl⟩
      exact ⟨hyR, ⟨y, rfl⟩⟩
    · rintro ⟨huR, ⟨y, rfl⟩⟩
      exact ⟨y, huR, rfl⟩
  have hPairInj : Function.Injective (fun y : Fin k => (Sum.inr (r_dbl, y) : BoardVert k)) := by
    intro y₁ y₂ h; exact (Prod.mk.inj (Sum.inr.inj h)).2
  have hPairCard : pairSet.card = 2 := by
    have := congrArg Finset.card hPairImg
    rwa [Finset.card_image_of_injective _ hPairInj, hDbl] at this
  have hEx : ∀ r : {r : Fin k // r ≠ r_skip ∧ r ≠ r_dbl},
      ∃ y : Fin k, (Sum.inr (r.1, y) : BoardVert k) ∈ R := by
    intro r
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by rw [hRest r.1 r.2.1 r.2.2]; exact Nat.one_pos)
    rcases Finset.mem_inter.mp hu with ⟨huR, huB⟩
    rcases Finset.mem_image.mp huB with ⟨y, _, rfl⟩
    exact ⟨y, huR⟩
  choose f hf using hEx
  let p : ParamD k :=
    ⟨r_skip, ⟨⟨r_dbl, hne⟩, ⟨⟨pairSet, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hPairCard⟩⟩, f⟩⟩⟩
  have hSub : mkTypeD k p ⊆ R := by
    intro u hu
    rcases Finset.mem_union.mp hu with h1 | h2
    · have : u ∈ R ∩ boardBlock k r_dbl := hPairImg ▸ h1
      exact (Finset.mem_inter.mp this).1
    · rcases Finset.mem_image.mp h2 with ⟨r, _, rfl⟩
      exact hf r
  have hEq : mkTypeD k p = R :=
    Finset.eq_of_subset_of_card_le hSub (by rw [hcard, mkTypeD_card hk])
  exact Finset.mem_image.mpr ⟨p, Finset.mem_univ p, hEq⟩

lemma typeF_props {k : ℕ} {Y : Finset (BoardVert k)} (hY : Y ∈ TypeF k) :
    Y.card = k ∧ boardWidth k Y = k ∧ boardRes k Y = 0 := by
  rcases Finset.mem_image.mp hY with ⟨f, _, rfl⟩
  refine ⟨mkTypeF_card k f, ?_, ?_⟩
  · have hAll : Finset.univ.filter (fun r : Fin k => (mkTypeF k f ∩ boardBlock k r).Nonempty) =
        Finset.univ := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact ⟨Sum.inr (r, f r), Finset.mem_inter.mpr
        ⟨Finset.mem_image_of_mem _ (Finset.mem_univ r),
         Finset.mem_image_of_mem _ (Finset.mem_univ (f r))⟩⟩
    dsimp [boardWidth]; rw [hAll, Finset.card_univ, Fintype.card_fin]
  · dsimp [boardRes]
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro u hu
    rcases Finset.mem_inter.mp hu with ⟨huF, huG⟩
    rcases Finset.mem_image.mp huF with ⟨r, _, rfl⟩
    rcases Finset.mem_image.mp huG with ⟨x, _, h⟩
    cases h

lemma typeJ_props {k : ℕ} (hk : 1 ≤ k) {Y : Finset (BoardVert k)} (hY : Y ∈ TypeJ k) :
    Y.card = k ∧ boardWidth k Y = k - 1 ∧ boardRes k Y = 1 := by
  rcases Finset.mem_image.mp hY with ⟨p, _, rfl⟩
  refine ⟨mkTypeJ_card hk p, ?_, ?_⟩
  · have hEq : Finset.univ.filter (fun r : Fin k => (mkTypeJ k p ∩ boardBlock k r).Nonempty) =
        Finset.univ.erase p.2.1 := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      constructor
      · rintro ⟨u, hu⟩
        refine ⟨?_, trivial⟩
        intro hrEq
        subst hrEq
        rcases Finset.mem_inter.mp hu with ⟨huJ, huB⟩
        rcases Finset.mem_image.mp huB with ⟨y, _, rfl⟩
        rcases Finset.mem_insert.mp huJ with h | hImg
        · cases h
        · rcases Finset.mem_image.mp hImg with ⟨r', _, h⟩
          exact r'.2 (Prod.mk.inj (Sum.inr.inj h)).1
      · rintro ⟨hrne, _⟩
        let rSub : {x : Fin k // x ≠ p.2.1} := ⟨r, hrne⟩
        exact ⟨Sum.inr (r, p.2.2 rSub), Finset.mem_inter.mpr
          ⟨Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ rSub)),
           Finset.mem_image_of_mem _ (Finset.mem_univ (p.2.2 rSub))⟩⟩
    dsimp [boardWidth]
    rw [hEq, Finset.card_erase_of_mem (Finset.mem_univ p.2.1), Finset.card_univ, Fintype.card_fin]
  · have hEq : mkTypeJ k p ∩ boardG0 k = {Sum.inl p.1} := by
      ext u
      simp only [mkTypeJ, boardG0, Finset.mem_inter, Finset.mem_insert, Finset.mem_image,
        Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨h1 | ⟨r', h⟩, ⟨x, rfl⟩⟩
        · exact h1
        · cases h
      · rintro rfl
        exact ⟨Or.inl rfl, ⟨p.1, rfl⟩⟩
    dsimp [boardRes]; rw [hEq, Finset.card_singleton]

lemma typeD_props {k : ℕ} (hk : 2 ≤ k) {Y : Finset (BoardVert k)} (hY : Y ∈ TypeD k) :
    Y.card = k ∧ boardWidth k Y = k - 1 ∧ boardRes k Y = 0 := by
  rcases Finset.mem_image.mp hY with ⟨p, _, rfl⟩
  refine ⟨mkTypeD_card hk p, ?_, ?_⟩
  · have hEq : Finset.univ.filter (fun r : Fin k => (mkTypeD k p ∩ boardBlock k r).Nonempty) =
        Finset.univ.erase p.1 := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
        ← Finset.card_pos, slice_mkTypeD_card]
      split_ifs with h1 h2
      · subst h1; simp
      · simp [h1]
      · simp [h1]
    dsimp [boardWidth]
    rw [hEq, Finset.card_erase_of_mem (Finset.mem_univ p.1), Finset.card_univ, Fintype.card_fin]
  · dsimp [boardRes]
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro u hu
    rcases Finset.mem_inter.mp hu with ⟨huD, huG⟩
    rcases Finset.mem_image.mp huG with ⟨x, _, rfl⟩
    rcases Finset.mem_union.mp huD with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨_, _, h⟩; cases h
    · rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩; cases h

/-! ### Board Symmetry Group and Transitive Orbit Averaging -/

abbrev BoardSym (k : ℕ) : Type :=
  Equiv.Perm (Fin (k - 1)) × Equiv.Perm (Fin k) × (Fin k → Equiv.Perm (Fin k))

def symAct {k : ℕ} (γ : BoardSym k) : BoardVert k ≃ BoardVert k where
  toFun
    | Sum.inl x => Sum.inl (γ.1 x)
    | Sum.inr (r, y) => Sum.inr (γ.2.1 r, γ.2.2 r y)
  invFun
    | Sum.inl x => Sum.inl (γ.1.symm x)
    | Sum.inr (r', y') =>
        let r := γ.2.1.symm r'
        Sum.inr (r, (γ.2.2 r).symm y')
  left_inv u := by
    cases u with
    | inl x => simp
    | inr ry => simp
  right_inv u := by
    cases u with
    | inl x => simp
    | inr ry =>
      rcases ry with ⟨r', y'⟩
      dsimp
      have hr : γ.2.1 (γ.2.1.symm r') = r' := γ.2.1.apply_symm_apply r'
      have hy : γ.2.2 (γ.2.1.symm r') ((γ.2.2 (γ.2.1.symm r')).symm y') = y' :=
        (γ.2.2 _).apply_symm_apply y'
      rw [hr, hy]

def symComp {k : ℕ} (γ₁ γ₂ : BoardSym k) : BoardSym k :=
  (γ₁.1.trans γ₂.1,
   γ₁.2.1.trans γ₂.2.1,
   fun r => (γ₁.2.2 r).trans (γ₂.2.2 (γ₁.2.1 r)))

@[simp] lemma symAct_inl {k : ℕ} (γ : BoardSym k) (x : Fin (k - 1)) :
    symAct γ (Sum.inl x) = Sum.inl (γ.1 x) := rfl

@[simp] lemma symAct_inr {k : ℕ} (γ : BoardSym k) (r y : Fin k) :
    symAct γ (Sum.inr (r, y)) = Sum.inr (γ.2.1 r, γ.2.2 r y) := rfl

lemma symAct_comp {k : ℕ} (γ₁ γ₂ : BoardSym k) (u : BoardVert k) :
    symAct γ₂ (symAct γ₁ u) = symAct (symComp γ₁ γ₂) u := by
  cases u with
  | inl x => rfl
  | inr ry => rfl

lemma symComp_left_bijective {k : ℕ} (γ₀ : BoardSym k) :
    Function.Bijective (fun γ : BoardSym k => symComp γ₀ γ) := by
  let inv : BoardSym k → BoardSym k := fun η =>
    (γ₀.1.symm.trans η.1,
     γ₀.2.1.symm.trans η.2.1,
     fun r' => (γ₀.2.2 (γ₀.2.1.symm r')).symm.trans (η.2.2 (γ₀.2.1.symm r')))
  refine Function.bijective_iff_has_inverse.mpr ⟨inv, ?_, ?_⟩
  · intro γ
    rcases γ with ⟨σ, π, τ⟩
    dsimp [inv, symComp]
    congr 1
    · ext x; simp
    · congr 1
      · ext r; simp
      · funext r'; ext y; simp
  · intro η
    rcases η with ⟨σ, π, τ⟩
    dsimp [inv, symComp]
    congr 1
    · ext x; simp
    · congr 1
      · ext r; simp
      · funext r; ext y
        dsimp
        have hr : γ₀.2.1 (γ₀.2.1.symm (γ₀.2.1 r)) = γ₀.2.1 r := by simp
        -- Careful: (γ₀.2.1.symm (γ₀.2.1 r)) = r!
        simp

lemma image_symAct_comp {k : ℕ} (γ₁ γ₂ : BoardSym k) (S : Finset (BoardVert k)) :
    (S.image (symAct γ₁)).image (symAct γ₂) = S.image (symAct (symComp γ₁ γ₂)) := by
  ext u
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨v, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨w, hw, (symAct_comp γ₁ γ₂ w).symm⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨symAct γ₁ w, ⟨w, hw, rfl⟩, symAct_comp γ₁ γ₂ w⟩

lemma symAct_slice_G0 {k : ℕ} (γ : BoardSym k) (S : Finset (BoardVert k)) :
    (S.image (symAct γ) ∩ boardG0 k).card = (S ∩ boardG0 k).card := by
  have hEq : S.image (symAct γ) ∩ boardG0 k = (S ∩ boardG0 k).image (symAct γ) := by
    ext u
    simp only [Finset.mem_inter, Finset.mem_image, boardG0, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨w, hwS, rfl⟩, ⟨x', hx'⟩⟩
      cases w with
      | inl x => exact ⟨Sum.inl x, ⟨hwS, ⟨x, rfl⟩⟩, rfl⟩
      | inr ry => dsimp [symAct] at hx'; cases hx'
    · rintro ⟨w, ⟨hwS, ⟨x, rfl⟩⟩, rfl⟩
      exact ⟨⟨Sum.inl x, hwS, rfl⟩, ⟨γ.1 x, rfl⟩⟩
  rw [hEq, Finset.card_image_of_injective _ (symAct γ).injective]

lemma symAct_slice_block {k : ℕ} (γ : BoardSym k) (S : Finset (BoardVert k)) (r' : Fin k) :
    (S.image (symAct γ) ∩ boardBlock k r').card = (S ∩ boardBlock k (γ.2.1.symm r')).card := by
  let r := γ.2.1.symm r'
  have hEq : S.image (symAct γ) ∩ boardBlock k r' = (S ∩ boardBlock k r).image (symAct γ) := by
    ext u
    simp only [Finset.mem_inter, Finset.mem_image, boardBlock, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨w, hwS, rfl⟩, ⟨y', hy'⟩⟩
      cases w with
      | inl x => dsimp [symAct] at hy'; cases hy'
      | inr ry =>
        dsimp [symAct] at hy'
        have hr_eq : ry.1 = r := by
          have := (Prod.mk.inj (Sum.inr.inj hy')).1
          dsimp [r]; rw [this]; exact (γ.2.1.symm_apply_apply ry.1).symm
        rcases ry with ⟨ry1, ry2⟩
        dsimp at hr_eq
        refine ⟨Sum.inr (ry1, ry2), ⟨hwS, ⟨ry2, ?_⟩⟩, rfl⟩
        rw [hr_eq]
    · rintro ⟨w, ⟨hwS, ⟨y, rfl⟩⟩, rfl⟩
      refine ⟨⟨Sum.inr (r, y), hwS, rfl⟩, ⟨γ.2.2 r y, ?_⟩⟩
      dsimp [symAct, r]
      rw [γ.2.1.apply_symm_apply r']
  rw [hEq, Finset.card_image_of_injective _ (symAct γ).injective]

lemma symAct_preserves_width_res_card {k : ℕ} (γ : BoardSym k) (S : Finset (BoardVert k)) :
    (S.image (symAct γ)).card = S.card ∧
    boardWidth k (S.image (symAct γ)) = boardWidth k S ∧
    boardRes k (S.image (symAct γ)) = boardRes k S := by
  refine ⟨Finset.card_image_of_injective _ (symAct γ).injective, ?_, symAct_slice_G0 γ S⟩
  dsimp [boardWidth]
  have hEq :
      Finset.univ.filter (fun r' : Fin k => (S.image (symAct γ) ∩ boardBlock k r').Nonempty) =
        (Finset.univ.filter (fun r : Fin k => (S ∩ boardBlock k r).Nonempty)).image γ.2.1 := by
    ext r'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      ← Finset.card_pos, symAct_slice_block]
    constructor
    · intro hpos
      exact ⟨γ.2.1.symm r', hpos, γ.2.1.apply_symm_apply r'⟩
    · rintro ⟨r, hpos, rfl⟩
      simpa using hpos
  rw [hEq, Finset.card_image_of_injective _ γ.2.1.injective]

lemma perm_finset_of_card_eq {α : Type*} [Fintype α] [DecidableEq α]
    {s₀ s₁ : Finset α} (hcard : s₀.card = s₁.card) :
    ∃ σ : Equiv.Perm α, s₀.image σ = s₁ := by
  have hc1 : Fintype.card {x // x ∈ s₀} = Fintype.card {x // x ∈ s₁} := by
    simp [Fintype.card_coe, hcard]
  have hc2 : Fintype.card {x // x ∉ s₀} = Fintype.card {x // x ∉ s₁} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, Fintype.card_coe,
      Fintype.card_coe, hcard]
  let eIn : {x // x ∈ s₀} ≃ {x // x ∈ s₁} := Fintype.equivOfCardEq hc1
  let eOut : {x // x ∉ s₀} ≃ {x // x ∉ s₁} := Fintype.equivOfCardEq hc2
  let σ : Equiv.Perm α :=
    (Equiv.sumCompl (· ∈ s₀)).symm.trans ((Equiv.sumCongr eIn eOut).trans (Equiv.sumCompl (· ∈ s₁)))
  refine ⟨σ, ?_⟩
  ext y
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hsum : (Equiv.sumCompl (· ∈ s₀)).symm x = Sum.inl ⟨x, hx⟩ := by
      apply (Equiv.sumCompl (· ∈ s₀)).injective
      simp
    dsimp [σ]
    rw [hsum]
    exact (eIn ⟨x, hx⟩).2
  · intro hy
    let xSub := eIn.symm ⟨y, hy⟩
    refine ⟨xSub.1, xSub.2, ?_⟩
    have hsum : (Equiv.sumCompl (· ∈ s₀)).symm xSub.1 = Sum.inl xSub := by
      apply (Equiv.sumCompl (· ∈ s₀)).injective
      simp
    dsimp [σ]
    rw [hsum]
    change (eIn xSub).1 = y
    dsimp [xSub]
    rw [eIn.apply_symm_apply]

lemma transitive_orbit_sum {k : ℕ} (Orb : Finset (Finset (BoardVert k)))
    (hClosed : ∀ (γ : BoardSym k) ⦃S : Finset (BoardVert k)⦄, S ∈ Orb → S.image (symAct γ) ∈ Orb)
    (hTrans : ∀ ⦃S₁ S₂ : Finset (BoardVert k)⦄, S₁ ∈ Orb → S₂ ∈ Orb →
      ∃ γ₀ : BoardSym k, S₁.image (symAct γ₀) = S₂)
    (F : Finset (BoardVert k) → ℝ) {S₀ : Finset (BoardVert k)} (hS₀ : S₀ ∈ Orb) :
    (Orb.card : ℝ) * ∑ γ : BoardSym k, F (S₀.image (symAct γ)) =
      (Fintype.card (BoardSym k) : ℝ) * ∑ S ∈ Orb, F S := by
  have hConst : ∀ S ∈ Orb,
      ∑ γ : BoardSym k, F (S.image (symAct γ)) =
        ∑ γ : BoardSym k, F (S₀.image (symAct γ)) := by
    intro S hS
    obtain ⟨γ₀, hγ₀⟩ := hTrans hS₀ hS
    rw [← hγ₀]
    simp_rw [image_symAct_comp]
    exact Fintype.sum_bijective (fun γ => symComp γ₀ γ) (symComp_left_bijective γ₀) _ _
      (fun _ => rfl)
  have hPermOrb : ∀ γ : BoardSym k,
      ∑ S ∈ Orb, F (S.image (symAct γ)) = ∑ S ∈ Orb, F S := by
    intro γ
    have hInj : Function.Injective (fun S : Finset (BoardVert k) => S.image (symAct γ)) := by
      intro S₁ S₂ hEq
      ext u
      constructor
      · intro hu
        have hEq' : S₁.image (symAct γ) = S₂.image (symAct γ) := hEq
        have hmem : symAct γ u ∈ S₂.image (symAct γ) := by
          rw [← hEq']; exact Finset.mem_image_of_mem _ hu
        rcases Finset.mem_image.mp hmem with ⟨w, hw, hwEq⟩
        rw [← (symAct γ).injective hwEq]; exact hw
      · intro hu
        have hEq' : S₁.image (symAct γ) = S₂.image (symAct γ) := hEq
        have hmem : symAct γ u ∈ S₁.image (symAct γ) := by
          rw [hEq']; exact Finset.mem_image_of_mem _ hu
        rcases Finset.mem_image.mp hmem with ⟨w, hw, hwEq⟩
        rw [← (symAct γ).injective hwEq]; exact hw
    have hImgOrb : Orb.image (fun S => S.image (symAct γ)) = Orb := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro T hT
        rcases Finset.mem_image.mp hT with ⟨S, hS, rfl⟩
        exact hClosed γ hS
      · rw [Finset.card_image_of_injective _ hInj]
    conv_rhs => rw [← hImgOrb, Finset.sum_image (fun a _ b _ h => hInj h)]
  calc
    (Orb.card : ℝ) * ∑ γ : BoardSym k, F (S₀.image (symAct γ))
        = ∑ S ∈ Orb, ∑ γ : BoardSym k, F (S.image (symAct γ)) := by
          rw [Finset.sum_congr rfl hConst, Finset.sum_const, nsmul_eq_mul]
    _ = ∑ γ : BoardSym k, ∑ S ∈ Orb, F (S.image (symAct γ)) := Finset.sum_comm
    _ = ∑ _γ : BoardSym k, ∑ S ∈ Orb, F S :=
          Finset.sum_congr rfl (fun γ _ => hPermOrb γ)
    _ = (Fintype.card (BoardSym k) : ℝ) * ∑ S ∈ Orb, F S := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

lemma typeF_closed_and_trans (k : ℕ) :
    (∀ (γ : BoardSym k) ⦃S : Finset (BoardVert k)⦄, S ∈ TypeF k → S.image (symAct γ) ∈ TypeF k) ∧
    (∀ ⦃S₁ S₂ : Finset (BoardVert k)⦄, S₁ ∈ TypeF k → S₂ ∈ TypeF k →
      ∃ γ₀ : BoardSym k, S₁.image (symAct γ₀) = S₂) := by
  constructor
  · intro γ S hS
    rcases Finset.mem_image.mp hS with ⟨f, _, rfl⟩
    refine mem_TypeF_of_slices ?_ ?_
    · rw [Finset.card_image_of_injective _ (symAct γ).injective, mkTypeF_card]
    · intro r'
      rw [symAct_slice_block]
      let r := γ.2.1.symm r'
      have hEq : mkTypeF k f ∩ boardBlock k r = {Sum.inr (r, f r)} := by
        ext u
        simp only [mkTypeF, boardBlock, Finset.mem_inter, Finset.mem_image, Finset.mem_univ,
          true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨r₁, h1⟩, ⟨y₁, rfl⟩⟩
          have hr1 := (Prod.mk.inj (Sum.inr.inj h1)).1
          subst hr1
          rw [h1]
        · rintro rfl
          exact ⟨⟨r, rfl⟩, ⟨f r, rfl⟩⟩
      rw [hEq, Finset.card_singleton]
  · intro S₁ S₂ hS₁ hS₂
    rcases Finset.mem_image.mp hS₁ with ⟨f₁, _, rfl⟩
    rcases Finset.mem_image.mp hS₂ with ⟨f₂, _, rfl⟩
    let γ₀ : BoardSym k := (Equiv.refl _, Equiv.refl _, fun r => Equiv.swap (f₁ r) (f₂ r))
    refine ⟨γ₀, ?_⟩
    ext u
    simp only [mkTypeF, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨v, ⟨r, rfl⟩, rfl⟩
      refine ⟨r, ?_⟩
      rw [symAct_inr]
      dsimp [γ₀]
      rw [Equiv.swap_apply_left]
    · rintro ⟨r, rfl⟩
      refine ⟨Sum.inr (r, f₁ r), ⟨r, rfl⟩, ?_⟩
      rw [symAct_inr]
      dsimp [γ₀]
      rw [Equiv.swap_apply_left]

lemma typeJ_closed_and_trans {k : ℕ} (hk : 2 ≤ k) :
    (∀ (γ : BoardSym k) ⦃S : Finset (BoardVert k)⦄, S ∈ TypeJ k → S.image (symAct γ) ∈ TypeJ k) ∧
    (∀ ⦃S₁ S₂ : Finset (BoardVert k)⦄, S₁ ∈ TypeJ k → S₂ ∈ TypeJ k →
      ∃ γ₀ : BoardSym k, S₁.image (symAct γ₀) = S₂) := by
  have hk1 : 1 ≤ k := by omega
  have hSliceJ : ∀ (p : ParamJ k) (r : Fin k),
      (mkTypeJ k p ∩ boardBlock k r).card = if r = p.2.1 then 0 else 1 := by
    intro p r
    split_ifs with hr
    · subst hr
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro u hu
      rcases Finset.mem_inter.mp hu with ⟨huJ, huB⟩
      rcases Finset.mem_image.mp huB with ⟨y, _, rfl⟩
      rcases Finset.mem_insert.mp huJ with h | hImg
      · cases h
      · rcases Finset.mem_image.mp hImg with ⟨r', _, h⟩
        exact r'.2 (Prod.mk.inj (Sum.inr.inj h)).1
    · let rSub : {x : Fin k // x ≠ p.2.1} := ⟨r, hr⟩
      have hEq : mkTypeJ k p ∩ boardBlock k r = {Sum.inr (r, p.2.2 rSub)} := by
        ext u
        simp only [mkTypeJ, boardBlock, Finset.mem_inter, Finset.mem_insert, Finset.mem_image,
          Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨hInl | ⟨r', h⟩, ⟨y, rfl⟩⟩
          · cases hInl
          · have hprod := Prod.mk.inj (Sum.inr.inj h)
            have hr' : r' = rSub := Subtype.ext hprod.1
            subst hr'
            rw [← hprod.2]
        · rintro rfl
          exact ⟨Or.inr ⟨rSub, rfl⟩, ⟨p.2.2 rSub, rfl⟩⟩
      rw [hEq, Finset.card_singleton]
  constructor
  · intro γ S hS
    rcases Finset.mem_image.mp hS with ⟨p, _, rfl⟩
    refine mem_TypeJ_of_slices hk1 ?_ ?_ (γ.2.1 p.2.1) ?_
    · rw [Finset.card_image_of_injective _ (symAct γ).injective, mkTypeJ_card hk1]
    · rw [symAct_slice_G0]; exact (typeJ_props hk1 hS).2.2
    · intro r' hr'
      rw [symAct_slice_block, hSliceJ]
      split_ifs with hEq
      · exfalso
        exact hr' (by rw [← hEq, γ.2.1.apply_symm_apply])
      · rfl
  · intro S₁ S₂ hS₁ hS₂
    rcases Finset.mem_image.mp hS₁ with ⟨⟨g₁, ⟨r₁, f₁⟩⟩, _, rfl⟩
    rcases Finset.mem_image.mp hS₂ with ⟨⟨g₂, ⟨r₂, f₂⟩⟩, _, rfl⟩
    let σ₀ := Equiv.swap g₁ g₂
    let π := Equiv.swap r₁ r₂
    have hπ_ne : ∀ r : Fin k, r ≠ r₁ → π r ≠ r₂ := by
      intro r hr hEq
      have h1 : π r₁ = r₂ := Equiv.swap_apply_left r₁ r₂
      exact hr (π.injective (hEq.trans h1.symm))
    let τ : Fin k → Equiv.Perm (Fin k) := fun r =>
      if h : r = r₁ then Equiv.refl _
      else Equiv.swap (f₁ ⟨r, h⟩) (f₂ ⟨π r, hπ_ne r h⟩)
    let γ₀ : BoardSym k := (σ₀, π, τ)
    refine ⟨γ₀, ?_⟩
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro u hu
      rcases Finset.mem_image.mp hu with ⟨v, hv, rfl⟩
      rcases Finset.mem_insert.mp hv with rfl | hvImg
      · rw [symAct_inl]
        dsimp [γ₀, σ₀]
        rw [Equiv.swap_apply_left]
        exact Finset.mem_insert_self _ _
      · rcases Finset.mem_image.mp hvImg with ⟨rSub, _, rfl⟩
        rw [symAct_inr]
        have hτ : γ₀.2.2 rSub.1 (f₁ rSub) = f₂ ⟨π rSub.1, hπ_ne rSub.1 rSub.2⟩ := by
          dsimp [γ₀, τ]
          split_ifs with h
          · exact False.elim (rSub.2 h)
          · exact Equiv.swap_apply_left _ _
        change Sum.inr (π rSub.1, γ₀.2.2 rSub.1 (f₁ rSub)) ∈ mkTypeJ k (g₂, ⟨r₂, f₂⟩)
        rw [hτ]
        exact Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem _
            (Finset.mem_univ (⟨π rSub.1, hπ_ne rSub.1 rSub.2⟩ : {r : Fin k // r ≠ r₂})))
    · rw [Finset.card_image_of_injective _ (symAct γ₀).injective,
        mkTypeJ_card hk1, mkTypeJ_card hk1]

lemma typeD_closed_and_trans {k : ℕ} (hk : 2 ≤ k) :
    (∀ (γ : BoardSym k) ⦃S : Finset (BoardVert k)⦄, S ∈ TypeD k → S.image (symAct γ) ∈ TypeD k) ∧
    (∀ ⦃S₁ S₂ : Finset (BoardVert k)⦄, S₁ ∈ TypeD k → S₂ ∈ TypeD k →
      ∃ γ₀ : BoardSym k, S₁.image (symAct γ₀) = S₂) := by
  constructor
  · intro γ S hS
    rcases Finset.mem_image.mp hS with ⟨p, _, rfl⟩
    have hne' : γ.2.1 p.2.1.1 ≠ γ.2.1 p.1 := fun h => p.2.1.2 (γ.2.1.injective h)
    refine mem_TypeD_of_slices hk ?_ (γ.2.1 p.1) (γ.2.1 p.2.1.1) hne' ?_ ?_
    · rw [Finset.card_image_of_injective _ (symAct γ).injective, mkTypeD_card hk]
    · rw [symAct_slice_block, γ.2.1.symm_apply_apply, slice_mkTypeD_card]
      split_ifs with h1 h2
      · exact False.elim (p.2.1.2 h1)
      · rfl
      · exact False.elim (h2 rfl)
    · intro r' hr1' hr2'
      rw [symAct_slice_block, slice_mkTypeD_card]
      split_ifs with h1 h2
      · exfalso; exact hr1' (by rw [← h1, γ.2.1.apply_symm_apply])
      · exfalso; exact hr2' (by rw [← h2, γ.2.1.apply_symm_apply])
      · rfl
  · intro S₁ S₂ hS₁ hS₂
    rcases Finset.mem_image.mp hS₁ with ⟨p₁, _, rfl⟩
    rcases Finset.mem_image.mp hS₂ with ⟨p₂, _, rfl⟩
    -- Build π ∈ Perm (Fin k) sending p₁.1 ↦ p₂.1 and p₁.2.1.1 ↦ p₂.2.1.1
    let π_step1 := Equiv.swap p₁.1 p₂.1
    let r_mid := π_step1 p₁.2.1.1
    have hmid_ne : r_mid ≠ p₂.1 := by
      dsimp [r_mid, π_step1]
      intro h
      have := π_step1.injective (h.trans (Equiv.swap_apply_left p₁.1 p₂.1).symm)
      exact p₁.2.1.2 this
    let π_step2 := Equiv.swap r_mid p₂.2.1.1
    let π := π_step1.trans π_step2
    have hπ1 : π p₁.1 = p₂.1 := by
      dsimp [π, π_step1, π_step2]
      rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hmid_ne.symm p₂.2.1.2.symm]
    have hπ2 : π p₁.2.1.1 = p₂.2.1.1 := by
      dsimp [π, r_mid, π_step2]
      rw [Equiv.swap_apply_left]
    have hPairCards : p₁.2.2.1.1.card = p₂.2.2.1.1.card := by
      rw [(Finset.mem_powersetCard.mp p₁.2.2.1.2).2,
        (Finset.mem_powersetCard.mp p₂.2.2.1.2).2]
    obtain ⟨τ_dbl, hτ_dbl⟩ := perm_finset_of_card_eq hPairCards
    let τ : Fin k → Equiv.Perm (Fin k) := fun r =>
      if h1 : r = p₁.1 then Equiv.refl _
      else if h2 : r = p₁.2.1.1 then τ_dbl
      else
        have hπ_s : π r ≠ p₂.1 := fun h => h1 (π.injective (h.trans hπ1.symm))
        have hπ_d : π r ≠ p₂.2.1.1 := fun h => h2 (π.injective (h.trans hπ2.symm))
        Equiv.swap (p₁.2.2.2 ⟨r, h1, h2⟩) (p₂.2.2.2 ⟨π r, hπ_s, hπ_d⟩)
    let γ₀ : BoardSym k := (Equiv.refl _, π, τ)
    refine ⟨γ₀, ?_⟩
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro u hu
      rcases Finset.mem_image.mp hu with ⟨v, hv, rfl⟩
      rcases Finset.mem_union.mp hv with hvPair | hvRest
      · rcases Finset.mem_image.mp hvPair with ⟨y, hy, rfl⟩
        rw [symAct_inr]
        have hτ : γ₀.2.2 p₁.2.1.1 y = τ_dbl y := by
          dsimp [γ₀, τ]
          split_ifs with h1 h2
          · exact False.elim (p₁.2.1.2 h1)
          · rfl
          · exact False.elim (h2 rfl)
        change Sum.inr (π p₁.2.1.1, γ₀.2.2 p₁.2.1.1 y) ∈ mkTypeD k p₂
        rw [hπ2, hτ]
        have hy2 : τ_dbl y ∈ p₂.2.2.1.1 := by
          rw [← hτ_dbl]; exact Finset.mem_image_of_mem _ hy
        exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hy2)
      · rcases Finset.mem_image.mp hvRest with ⟨rSub, _, rfl⟩
        rw [symAct_inr]
        have hπ_s : π rSub.1 ≠ p₂.1 := fun h => rSub.2.1 (π.injective (h.trans hπ1.symm))
        have hπ_d : π rSub.1 ≠ p₂.2.1.1 := fun h => rSub.2.2 (π.injective (h.trans hπ2.symm))
        have hτ : γ₀.2.2 rSub.1 (p₁.2.2.2 rSub) = p₂.2.2.2 ⟨π rSub.1, hπ_s, hπ_d⟩ := by
          dsimp [γ₀, τ]
          split_ifs with h1 h2
          · exact False.elim (rSub.2.1 h1)
          · exact False.elim (rSub.2.2 h2)
          · exact Equiv.swap_apply_left _ _
        change Sum.inr (π rSub.1, γ₀.2.2 rSub.1 (p₁.2.2.2 rSub)) ∈ mkTypeD k p₂
        rw [hτ]
        exact Finset.mem_union_right _
          (Finset.mem_image_of_mem _
            (Finset.mem_univ (⟨π rSub.1, hπ_s, hπ_d⟩ : {r : Fin k // r ≠ p₂.1 ∧ r ≠ p₂.2.1.1})))
    · rw [Finset.card_image_of_injective _ (symAct γ₀).injective,
        mkTypeD_card hk, mkTypeD_card hk]

end TruthMines.Results.ErdosMatchingNearPerfect
