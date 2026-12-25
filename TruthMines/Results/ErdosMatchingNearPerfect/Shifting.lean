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
public import TruthMines.Results.ErdosMatchingNearPerfect.Defs

/-!
# Vertex shifting operators and existence of shifted extremal hypergraphs.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.ErdosMatchingNearPerfect

open scoped BigOperators

/-! ## Vertex Shifting and Extremal Shifted Hypergraphs -/

def shiftEdge {n : ℕ} (i j : Fin n) (F : Finset (Finset (Fin n)))
    (E : Finset (Fin n)) : Finset (Fin n) :=
  if j ∈ E ∧ i ∉ E ∧ E.image (Equiv.swap i j) ∉ F then
    E.image (Equiv.swap i j)
  else
    E

def shiftFamily {n : ℕ} (i j : Fin n) (F : Finset (Finset (Fin n))) :
    Finset (Finset (Fin n)) :=
  F.image (shiftEdge i j F)

lemma swap_image_involutive {n : ℕ} (i j : Fin n) (E : Finset (Fin n)) :
    (E.image (Equiv.swap i j)).image (Equiv.swap i j) = E := by
  ext v
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨u, ⟨w, hw, rfl⟩, rfl⟩
    simpa using hw
  · intro hv
    exact ⟨Equiv.swap i j v, ⟨v, hv, rfl⟩, Equiv.swap_apply_self i j v⟩

lemma swap_image_eq_erase_insert {n : ℕ} (i j : Fin n) {E : Finset (Fin n)}
    (hj : j ∈ E) (hi : i ∉ E) :
    E.image (Equiv.swap i j) = insert i (E.erase j) := by
  ext v
  simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_erase]
  constructor
  · rintro ⟨u, hu, rfl⟩
    by_cases huj : u = j
    · rw [huj]; exact Or.inl (Equiv.swap_apply_right i j)
    · right
      have hui : u ≠ i := fun h => hi (h ▸ hu)
      refine ⟨?_, ?_⟩
      · rw [Equiv.swap_apply_of_ne_of_ne hui huj]; exact huj
      · rw [Equiv.swap_apply_of_ne_of_ne hui huj]; exact hu
  · rintro (hvi_eq | ⟨hvj, hvE⟩)
    · rw [hvi_eq]; exact ⟨j, hj, Equiv.swap_apply_right i j⟩
    · have hvi : v ≠ i := fun h => hi (h ▸ hvE)
      exact ⟨v, hvE, Equiv.swap_apply_of_ne_of_ne hvi hvj⟩

lemma shiftEdge_injOn {n : ℕ} (i j : Fin n) (F : Finset (Finset (Fin n))) :
    Set.InjOn (shiftEdge i j F) (F : Set (Finset (Fin n))) := by
  intro E₁ hE₁ E₂ hE₂ hEq
  dsimp [shiftEdge] at hEq
  split_ifs at hEq with h₁ h₂ h₂
  · have := congrArg (fun S => S.image (Equiv.swap i j)) hEq
    simpa [swap_image_involutive] using this
  · exfalso; exact h₁.2.2 (hEq ▸ hE₂)
  · exfalso; exact h₂.2.2 (hEq.symm ▸ hE₁)
  · exact hEq

lemma card_shiftFamily {n : ℕ} (i j : Fin n) (F : Finset (Finset (Fin n))) :
    (shiftFamily i j F).card = F.card :=
  Finset.card_image_of_injOn (shiftEdge_injOn i j F)

lemma isUniform_shiftFamily {k n : ℕ} (i j : Fin n) {F : Finset (Finset (Fin n))}
    (hU : IsUniform k F) : IsUniform k (shiftFamily i j F) := by
  intro S hS
  rcases Finset.mem_image.mp hS with ⟨E, hEF, rfl⟩
  dsimp [shiftEdge]
  split_ifs
  · rw [Finset.card_image_of_injective _ (Equiv.swap i j).injective]
    exact hU E hEF
  · exact hU E hEF

lemma isMatchingFree_shiftFamily {t n : ℕ} (i j : Fin n) {F : Finset (Finset (Fin n))}
    (hM : IsMatchingFree t F) : IsMatchingFree t (shiftFamily i j F) := by
  rintro ⟨M', hM'sub, hM'disj, hM'card⟩
  by_cases hAll : M' ⊆ F
  · exact hM ⟨M', hAll, hM'disj, hM'card⟩
  · obtain ⟨A, hAM', hAF⟩ := Finset.not_subset.mp hAll
    rcases Finset.mem_image.mp (hM'sub hAM') with ⟨EA, hEAF, hshiftA⟩
    dsimp [shiftEdge] at hshiftA
    split_ifs at hshiftA with hAcond
    swap
    · exact False.elim (hAF (hshiftA ▸ hEAF))
    have hiA : i ∈ A := by
      rw [← hshiftA, Finset.mem_image]
      exact ⟨j, hAcond.1, Equiv.swap_apply_right i j⟩
    let σ := Equiv.swap i j
    let swapSet : Finset (Fin n) → Finset (Fin n) := fun B => B.image σ
    have hSwapInj : Function.Injective swapSet := by
      intro B₁ B₂ h
      have := congrArg swapSet h
      simpa [swapSet, σ, swap_image_involutive] using this
    refine hM ⟨M'.image swapSet, ?_, ?_, ?_⟩
    · intro S hS
      rcases Finset.mem_image.mp hS with ⟨B, hBM', rfl⟩
      by_cases hBA : B = A
      · subst hBA
        dsimp [swapSet, σ]
        rw [← hshiftA, swap_image_involutive]
        exact hEAF
      · have hDisjAB : Disjoint A B := hM'disj hAM' hBM' (Ne.symm hBA)
        have hiB : i ∉ B := Finset.disjoint_left.mp hDisjAB hiA
        rcases Finset.mem_image.mp (hM'sub hBM') with ⟨EB, hEBF, hshiftB⟩
        dsimp [shiftEdge] at hshiftB
        split_ifs at hshiftB with hBcond
        · exfalso
          have : i ∈ B := by
            rw [← hshiftB, Finset.mem_image]
            exact ⟨j, hBcond.1, Equiv.swap_apply_right i j⟩
          exact hiB this
        · subst hshiftB
          by_cases hjB : j ∈ EB
          · have hInF : EB.image σ ∈ F := by
              by_contra hNot
              exact hBcond ⟨hjB, hiB, hNot⟩
            exact hInF
          · have hEqB : EB.image σ = EB := by
              ext v
              simp only [Finset.mem_image]
              constructor
              · rintro ⟨u, hu, rfl⟩
                have hui : u ≠ i := fun h => hiB (h ▸ hu)
                have huj : u ≠ j := fun h => hjB (h ▸ hu)
                simpa [σ, Equiv.swap_apply_of_ne_of_ne hui huj] using hu
              · intro hv
                have hvi : v ≠ i := fun h => hiB (h ▸ hv)
                have hvj : v ≠ j := fun h => hjB (h ▸ hv)
                exact ⟨v, hv, Equiv.swap_apply_of_ne_of_ne hvi hvj⟩
            dsimp [swapSet]
            rw [hEqB]
            exact hEBF
    · intro S₁ hS₁ S₂ hS₂ hne
      rcases Finset.mem_image.mp hS₁ with ⟨B₁, hB₁, rfl⟩
      rcases Finset.mem_image.mp hS₂ with ⟨B₂, hB₂, rfl⟩
      have hBne : B₁ ≠ B₂ := fun h => hne (congrArg swapSet h)
      have hDisjB : Disjoint B₁ B₂ := hM'disj hB₁ hB₂ hBne
      change Disjoint (swapSet B₁) (swapSet B₂)
      rw [Finset.disjoint_left] at hDisjB ⊢
      intro v hv₁ hv₂
      rcases Finset.mem_image.mp hv₁ with ⟨u₁, hu₁, rfl⟩
      rcases Finset.mem_image.mp hv₂ with ⟨u₂, hu₂, hEqv⟩
      have : u₁ = u₂ := σ.injective hEqv.symm
      exact hDisjB hu₁ (this ▸ hu₂)
    · rw [Finset.card_image_of_injective _ hSwapInj, hM'card]

def IsShifted {n : ℕ} (F : Finset (Finset (Fin n))) : Prop :=
  ∀ ⦃i j : Fin n⦄, i < j → ∀ ⦃E : Finset (Fin n)⦄, E ∈ F →
    j ∈ E → i ∉ E → insert i (E.erase j) ∈ F

def potential {n : ℕ} (F : Finset (Finset (Fin n))) : ℕ :=
  ∑ E ∈ F, ∑ v ∈ E, v.1

lemma potential_shiftFamily_lt {n : ℕ} {i j : Fin n} (hij : i < j)
    {F : Finset (Finset (Fin n))} {E₀ : Finset (Fin n)} (hE₀ : E₀ ∈ F)
    (hj : j ∈ E₀) (hi : i ∉ E₀) (hNot : insert i (E₀.erase j) ∉ F) :
    potential (shiftFamily i j F) < potential F := by
  dsimp [potential, shiftFamily]
  rw [Finset.sum_image (fun a ha b hb h => shiftEdge_injOn i j F ha hb h)]
  refine Finset.sum_lt_sum ?_ ⟨E₀, hE₀, ?_⟩
  · intro E _hEF
    dsimp [shiftEdge]
    split_ifs with hcond
    · rw [swap_image_eq_erase_insert i j hcond.1 hcond.2.1]
      have hhi : i ∉ E.erase j := fun h => hcond.2.1 (Finset.mem_of_mem_erase h)
      rw [Finset.sum_insert hhi]
      have hsumE := Finset.add_sum_erase E (fun v : Fin n => v.1) hcond.1
      have hij_val : i.1 < j.1 := hij
      omega
    · exact le_rfl
  · have hNotImg : E₀.image (Equiv.swap i j) ∉ F := by
      rwa [swap_image_eq_erase_insert i j hj hi]
    have hshift : shiftEdge i j F E₀ = insert i (E₀.erase j) := by
      dsimp [shiftEdge]
      split_ifs with hcond
      · exact swap_image_eq_erase_insert i j hj hi
      · exact False.elim (hcond ⟨hj, hi, hNotImg⟩)
    rw [hshift]
    have hhi : i ∉ E₀.erase j := fun h => hi (Finset.mem_of_mem_erase h)
    rw [Finset.sum_insert hhi]
    have hsumE := Finset.add_sum_erase E₀ (fun v : Fin n => v.1) hj
    have hij_val : i.1 < j.1 := hij
    omega

lemma exists_shifted_of_hypergraph (k n s : ℕ)
    (F₀ : Finset (Finset (Fin n)))
    (hU₀ : IsUniform k F₀) (hM₀ : IsMatchingFree (s + 1) F₀) :
    ∃ F : Finset (Finset (Fin n)),
      IsUniform k F ∧ IsMatchingFree (s + 1) F ∧ IsShifted F ∧ F.card = F₀.card := by
  suffices ∀ p : ℕ, ∀ F : Finset (Finset (Fin n)),
      potential F = p → IsUniform k F → IsMatchingFree (s + 1) F →
      ∃ F' : Finset (Finset (Fin n)),
        IsUniform k F' ∧ IsMatchingFree (s + 1) F' ∧ IsShifted F' ∧ F'.card = F.card by
    exact this (potential F₀) F₀ rfl hU₀ hM₀
  intro p
  refine Nat.strongRecOn p fun p ih F hp hU hM => ?_
  by_cases hS : IsShifted F
  · exact ⟨F, hU, hM, hS, rfl⟩
  · unfold IsShifted at hS
    push Not at hS
    rcases hS with ⟨i, j, hij, E₀, hE₀, hj, hi, hNot⟩
    let F₁ := shiftFamily i j F
    have hlt : potential F₁ < p := hp ▸ potential_shiftFamily_lt hij hE₀ hj hi hNot
    obtain ⟨F', hU', hM', hS', hC'⟩ :=
      ih (potential F₁) hlt F₁ rfl (isUniform_shiftFamily i j hU)
        (isMatchingFree_shiftFamily i j hM)
    exact ⟨F', hU', hM', hS', hC'.trans (card_shiftFamily i j F)⟩

lemma exists_shifted_extremal (k n s : ℕ) :
    ∃ F : Finset (Finset (Fin n)),
      IsUniform k F ∧ IsMatchingFree (s + 1) F ∧ IsShifted F ∧
        F.card = erdosMatchingNum k n s := by
  obtain ⟨F₀, hU₀, hM₀, hC₀⟩ := exists_extremal_hypergraph k n s
  obtain ⟨F, hU, hM, hS, hC⟩ := exists_shifted_of_hypergraph k n s F₀ hU₀ hM₀
  exact ⟨F, hU, hM, hS, hC.trans hC₀⟩

lemma IsShifted.replace_subset {n : ℕ} {F : Finset (Finset (Fin n))}
    (hShift : IsShifted F) :
    ∀ (d : ℕ) {E K R : Finset (Fin n)},
      (R \ E).card = d → E ∈ F → K ⊆ E → Disjoint K R →
      R.card = (E \ K).card →
      (∀ x ∈ R \ E, ∀ y ∈ (E \ K) \ R, x < y) →
      K ∪ R ∈ F
  | 0, E, K, R, hd, hE, hKE, hDisj, hCard, _ => by
      have hRE : R ⊆ E := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hd)
      have hREK : R ⊆ E \ K := Finset.subset_sdiff.mpr ⟨hRE, hDisj.symm⟩
      have hEq : R = E \ K := Finset.eq_of_subset_of_card_le hREK (le_of_eq hCard.symm)
      rw [hEq, Finset.union_sdiff_of_subset hKE]
      exact hE
  | d + 1, E, K, R, hd, hE, hKE, hDisj, hCard, hLt => by
      have hRne : (R \ E).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨x, hxRE⟩ := hRne
      have hxR : x ∈ R := (Finset.mem_sdiff.mp hxRE).1
      have hxE : x ∉ E := (Finset.mem_sdiff.mp hxRE).2
      have hCardDiff : ((E \ K) \ R).card = (R \ E).card := by
        have h1 : (E \ K).card = ((E \ K) \ R).card + ((E \ K) ∩ R).card :=
          (Finset.card_sdiff_add_card_inter (E \ K) R).symm
        have h2 : R.card = (R \ E).card + (R ∩ E).card :=
          (Finset.card_sdiff_add_card_inter R E).symm
        have hInter : (E \ K) ∩ R = R ∩ E := by
          ext v
          simp only [Finset.mem_inter, Finset.mem_sdiff]
          constructor
          · rintro ⟨⟨hvE, _⟩, hvR⟩; exact ⟨hvR, hvE⟩
          · rintro ⟨hvR, hvE⟩
            exact ⟨⟨hvE, Finset.disjoint_right.mp hDisj hvR⟩, hvR⟩
        rw [hInter] at h1
        omega
      have hEKRne : ((E \ K) \ R).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨y, hyEKR⟩ := hEKRne
      have hyEK : y ∈ E \ K := (Finset.mem_sdiff.mp hyEKR).1
      have hyR : y ∉ R := (Finset.mem_sdiff.mp hyEKR).2
      have hyE : y ∈ E := (Finset.mem_sdiff.mp hyEK).1
      have hyK : y ∉ K := (Finset.mem_sdiff.mp hyEK).2
      have hxy : x < y := hLt x hxRE y hyEKR
      let E' : Finset (Fin n) := insert x (E.erase y)
      have hE' : E' ∈ F := hShift hxy hE hyE hxE
      have hKE' : K ⊆ E' := by
        intro v hv
        exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun h => hyK (h ▸ hv), hKE hv⟩)
      have hRE'_eq : R \ E' = (R \ E).erase x := by
        ext v
        simp only [E', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or, not_and]
        constructor
        · rintro ⟨hvR, hvx, hvyE⟩
          refine ⟨hvx, hvR, fun hvE => ?_⟩
          by_cases hvy : v = y
          · exact hyR (hvy ▸ hvR)
          · exact hvyE hvy hvE
        · rintro ⟨hvx, hvR, hvE⟩
          exact ⟨hvR, hvx, fun _hvy hvE' => hvE hvE'⟩
      have hE'KR_sub : (E' \ K) \ R ⊆ (E \ K) \ R := by
        intro v hv
        simp only [E', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase] at hv ⊢
        rcases hv with ⟨⟨rfl | ⟨hvy, hvE⟩, hvK⟩, hvR⟩
        · exact False.elim (hvR hxR)
        · exact ⟨⟨hvE, hvK⟩, hvR⟩
      have hCardE'K : (E' \ K).card = (E \ K).card := by
        have hxK : x ∉ K := Finset.disjoint_right.mp hDisj hxR
        have hEqE'K : E' \ K = insert x ((E \ K).erase y) := by
          ext v
          simp only [E', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro ⟨rfl | ⟨hvy, hvE⟩, hvK⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hvy, hvE, hvK⟩
          · rintro (rfl | ⟨hvy, hvE, hvK⟩)
            · exact ⟨Or.inl rfl, hxK⟩
            · exact ⟨Or.inr ⟨hvy, hvE⟩, hvK⟩
        have hxNot : x ∉ (E \ K).erase y := by
          simp only [Finset.mem_erase, Finset.mem_sdiff]
          rintro ⟨_, hxE', _⟩; exact hxE hxE'
        rw [hEqE'K, Finset.card_insert_of_notMem hxNot, Finset.card_erase_of_mem hyEK]
        have : 1 ≤ (E \ K).card := Finset.card_pos.mpr ⟨y, hyEK⟩
        omega
      exact IsShifted.replace_subset hShift d
        (by rw [hRE'_eq, Finset.card_erase_of_mem hxRE, hd]; rfl)
        hE' hKE' hDisj (hCard.trans hCardE'K.symm)
        (fun u hu w hw => hLt u (Finset.mem_of_mem_erase (hRE'_eq ▸ hu)) w (hE'KR_sub hw))

lemma IsShifted.replace_le {n : ℕ} {F : Finset (Finset (Fin n))}
    (hShift : IsShifted F) {E K R : Finset (Fin n)}
    (hE : E ∈ F) (hKE : K ⊆ E) (hDisj : Disjoint K R)
    (hCard : R.card = (E \ K).card)
    (hLe : ∀ x ∈ R, ∀ y ∈ E \ K, x ≤ y) :
    K ∪ R ∈ F := by
  refine hShift.replace_subset (R \ E).card rfl hE hKE hDisj hCard ?_
  intro x hx y hy
  have hxR : x ∈ R := (Finset.mem_sdiff.mp hx).1
  have hxE : x ∉ E := (Finset.mem_sdiff.mp hx).2
  have hyEK : y ∈ E \ K := (Finset.mem_sdiff.mp hy).1
  have hyE : y ∈ E := (Finset.mem_sdiff.mp hyEK).1
  have hne : x ≠ y := fun h => hxE (h ▸ hyE)
  exact lt_of_le_of_ne (hLe x hxR y hyEK) hne

end TruthMines.Results.ErdosMatchingNearPerfect
