import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fin.Basic
import TruthMines.ZeemanCollapsibilityConjecture.SimplicialCollapseAndRidgeDegreeBarrier

/-!
# Acyclic Morse Collapse Engine and Star-Tree Multi-Attachment Transfer Theorems

This module develops a pure-kernel discrete Morse acyclic pairing engine for
`FiniteSimplicialComplex` and proves dimension-independent cylindrical collapse
reductions for `TruthMines.ZeemanCollapsibilityConjecture` motivated by P. Dierker's
multi-branch attachment construction (*Proc. Amer. Math. Soc.* 19, 1968, 425–428):

1. **General Acyclic Pairing Collapse Engine** (`collapsesTo_of_acyclicPairing`):
   any partition of `K \ K_target` into free-face pairs `(τ, partner τ)` ordered by a
   strict coface rank function yields an explicit `CollapsesTo K K_target` derivation.
2. **Simultaneous `m`-Branch Star-Prism Complement Collapse**
   (`starPrism_collapsesTo_multiAttachment`, `singlePrism_collapsesTo_base`,
    `isCollapsible_twoSidedPrism_of_attachment`):
   for any finite simplicial complex `K` on a linearly ordered vertex set `[LinearOrder V]`
   and any `m` arbitrarily overlapping downward-closed subcomplexes
   `Λ : Fin m → Finset (Finset V)`, the `m`-ray star prism `starPrism K m` collapses
   simplicially onto `multiAttachmentPrism K m Λ hΛ_down`. In particular, whenever
   `multiAttachmentPrism K 2 Λ` is collapsible, the two-sided single-interval prism
   `starPrism K 2` is collapsible (`isCollapsible_twoSidedPrism_of_attachment`).
3. **Minimum-Apex Product Collapse & Fan-Disk to Star-Tree Factor Reduction**
   (`chainProduct_collapsesTo_of_minApexStep`, `fanDisk_minApexCollapsesTo_starTree`,
    `chainProduct_fanDisk_collapsesTo_starTree`):
   for `m ≥ 1`, our `2m`-triangle fan triangulation `fanDisk m` of the 2-disk `[0, 1]²`
   (degenerate `1`-edge at `m = 0`; `2`-triangle square `[0, 1]²` at `m = 1`) collapses
   simplicially onto the `m`-ray star tree `fanStarSubcomplex m` via minimum-apex steps,
   and every step lifts to the Eilenberg–Zilber order-chain product `chainProduct K ·`
   (defined relative to `[LinearOrder V]`). Unlike Dierker's `K × I^m` induction across
   `m` independent interval coordinates, this collapses the second factor `[0, 1]² ↘ S_m`
   inside `2` interval dimensions, reducing collapsibility of `chainProduct K (fanDisk m)`
   to collapsibility of `chainProduct K (fanStarSubcomplex m)` (and, via star-prism
   identification, to `multiAttachmentPrism K m Λ` when the latter is collapsible).
4. **Sharp `r = 1` Normal-Multiplicity Obstruction at Triple Overlap (`m ≥ 3`)**
   (`baseIncidentTetrahedra_twoSided_card_le_two`,
    `card_le_baseIncidentTetrahedra_multiAttachment`):
   in any single-interval two-sided prism `starPrism K 2` over a 2-dimensional complex `K`,
   every base triangle lies in at most `2` tetrahedra, whereas `m` overlapping attachments
   sharing a base triangle create at least `m` distinct incident tetrahedra in
   `multiAttachmentPrism K m Λ`.
-/

set_option autoImplicit false

namespace TruthMines.ZeemanCollapsibilityConjecture

namespace FiniteSimplicialComplex

private lemma dpos {α : Type*} {P : Prop} [Decidable P] (h : P) (t : P → α) (e : ¬ P → α) :
    dite P t e = t h := by
  split_ifs
  rfl

section AcyclicPairing

variable {U : Type*} [DecidableEq U]

/-- Simplicial complex isomorphism induced by a bijection `e : U ≃ U'` on vertices. -/
def mapEquiv {U' : Type*} [DecidableEq U'] (K : FiniteSimplicialComplex U) (e : U ≃ U') :
    FiniteSimplicialComplex U' where
  simplices := K.simplices.image (fun σ => σ.image e)
  nonempty_of_mem h := by
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp h
    exact (K.nonempty_of_mem hσ).image e
  down_closed {σ' τ'} hσ' hτ'_ne hsub := by
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hσ'
    let τ : Finset U := τ'.image e.symm
    have hτ_ne : τ.Nonempty := hτ'_ne.image e.symm
    have hτ_sub : τ ⊆ σ := by
      intro u hu
      obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨v, hv, hv_eq⟩ := Finset.mem_image.mp (hsub hu')
      have : e.symm u' = v := by rw [← hv_eq, Equiv.symm_apply_apply]
      rwa [this]
    refine Finset.mem_image.mpr ⟨τ, K.down_closed hσ hτ_ne hτ_sub, ?_⟩
    ext u'
    simp only [τ, Finset.mem_image]
    constructor
    · rintro ⟨u, ⟨w, hw, rfl⟩, rfl⟩; simpa using hw
    · intro hu'; exact ⟨e.symm u', ⟨u', hu', rfl⟩, Equiv.apply_symm_apply e u'⟩

lemma mapEquiv_collapsesTo {U' : Type*} [DecidableEq U']
    {K K' : FiniteSimplicialComplex U} (e : U ≃ U') (h : K.CollapsesTo K') :
    (K.mapEquiv e).CollapsesTo (K'.mapEquiv e) := by
  have himg_inj : Function.Injective (fun σ : Finset U => σ.image e) := by
    intro σ₁ σ₂ hEq
    ext u
    have : e u ∈ σ₁.image e ↔ e u ∈ σ₂.image e := by dsimp at hEq; rw [hEq]
    simpa [e.injective.eq_iff] using this
  induction h with
  | refl _ => exact CollapsesTo.refl _
  | @step Ka Kb Kc τ σ hstep _ ih =>
    refine CollapsesTo.step (τ := τ.image e) (σ := σ.image e) ⟨?_, ?_⟩ ih
    · rcases hstep.1 with ⟨hτ, hσ, hsub, hcard, huniq⟩
      refine ⟨Finset.mem_image_of_mem _ hτ, Finset.mem_image_of_mem _ hσ,
        Finset.image_subset_image hsub, ?_, ?_⟩
      · rw [Finset.card_image_of_injective _ e.injective,
            Finset.card_image_of_injective _ e.injective, hcard]
      · intro η' hη' hsub'
        obtain ⟨η, hη, rfl⟩ := Finset.mem_image.mp hη'
        have hsub_u : τ ⊆ η := by
          intro u hu
          have : e u ∈ η.image e := hsub' (Finset.mem_image_of_mem _ hu)
          simpa [e.injective.eq_iff] using this
        rcases huniq η hη hsub_u with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
    · simp only [mapEquiv]
      rw [hstep.2, Finset.image_erase himg_inj, Finset.image_erase himg_inj]

/-- Removing a free-face pair `(τ, σ)` from `K` produces a valid `FiniteSimplicialComplex`. -/
def eraseFreeFaceComplex (K : FiniteSimplicialComplex U) {τ σ : Finset U}
    (hfree : K.IsFreeFacePair τ σ) : FiniteSimplicialComplex U where
  simplices := (K.simplices.erase σ).erase τ
  nonempty_of_mem h := K.nonempty_of_mem (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
  down_closed {α β} hα hβ_ne hβα := by
    have hα_ne_τ : α ≠ τ := (Finset.mem_erase.mp hα).1
    have hα_er : α ∈ K.simplices.erase σ := (Finset.mem_erase.mp hα).2
    have hα_ne_σ : α ≠ σ := (Finset.mem_erase.mp hα_er).1
    have hαK : α ∈ K.simplices := (Finset.mem_erase.mp hα_er).2
    have hβK : β ∈ K.simplices := K.down_closed hαK hβ_ne hβα
    rw [Finset.mem_erase, Finset.mem_erase]
    refine ⟨?_, ?_, hβK⟩
    · intro hEq
      subst hEq
      rcases hfree.2.2.2.2 α hαK hβα with hEq | hEq
      · exact hα_ne_τ hEq
      · exact hα_ne_σ hEq
    · intro hEq
      subst hEq
      have hτ_sub_α : τ ⊆ α := hfree.2.2.1.trans hβα
      rcases hfree.2.2.2.2 α hαK hτ_sub_α with hEq | hEq
      · exact hα_ne_τ hEq
      · exact hα_ne_σ hEq

lemma elementaryCollapse_eraseFreeFaceComplex (K : FiniteSimplicialComplex U) {τ σ : Finset U}
    (hfree : K.IsFreeFacePair τ σ) :
    K.ElementaryCollapse (K.eraseFreeFaceComplex hfree) τ σ :=
  ⟨hfree, rfl⟩

/-- **Discrete Morse Acyclic Pairing Collapse Theorem**: if `K \ K_target` is partitioned
by `Low` and `partner : Finset U → Finset U` with strict rank growth on proper cofaces,
then `K` collapses simplicially to `K_target`. -/
theorem collapsesTo_of_acyclicPairing
    (K K_target : FiniteSimplicialComplex U)
    (Low : Finset (Finset U))
    (partner : Finset U → Finset U)
    (rank : Finset U → ℕ)
    (h_sub : K_target.simplices ⊆ K.simplices)
    (h_low_sub : Low ⊆ K.simplices \ K_target.simplices)
    (h_partner_mem : ∀ τ ∈ Low, partner τ ∈ K.simplices \ K_target.simplices)
    (h_partner_not_low : ∀ τ ∈ Low, partner τ ∉ Low)
    (h_partner_sub : ∀ τ ∈ Low, τ ⊆ partner τ)
    (h_partner_card : ∀ τ ∈ Low, (partner τ).card = τ.card + 1)
    (h_partner_inj : ∀ τ₁ ∈ Low, ∀ τ₂ ∈ Low, partner τ₁ = partner τ₂ → τ₁ = τ₂)
    (h_cover : ∀ η ∈ K.simplices \ K_target.simplices,
      η ∈ Low ∨ ∃ τ ∈ Low, η = partner τ)
    (h_coface_not_target : ∀ τ ∈ Low, ∀ μ ∈ K.simplices, τ ⊆ μ → μ ∉ K_target.simplices)
    (h_rank_low : ∀ τ ∈ Low, ∀ μ ∈ Low, τ ⊆ μ → μ ≠ τ → rank τ < rank μ)
    (h_rank_high : ∀ τ ∈ Low, ∀ τ' ∈ Low, τ ⊆ partner τ' → τ' ≠ τ → rank τ < rank τ') :
    K.CollapsesTo K_target := by
  classical
  suffices hgen : ∀ (n : ℕ) (Low : Finset (Finset U)) (K : FiniteSimplicialComplex U),
      (K_target.simplices ⊆ K.simplices) →
      (Low ⊆ K.simplices \ K_target.simplices) →
      (∀ τ ∈ Low, partner τ ∈ K.simplices \ K_target.simplices) →
      (∀ τ ∈ Low, partner τ ∉ Low) →
      (∀ τ ∈ Low, τ ⊆ partner τ) →
      (∀ τ ∈ Low, (partner τ).card = τ.card + 1) →
      (∀ τ₁ ∈ Low, ∀ τ₂ ∈ Low, partner τ₁ = partner τ₂ → τ₁ = τ₂) →
      (∀ η ∈ K.simplices \ K_target.simplices, η ∈ Low ∨ ∃ τ ∈ Low, η = partner τ) →
      (∀ τ ∈ Low, ∀ μ ∈ K.simplices, τ ⊆ μ → μ ∉ K_target.simplices) →
      (∀ τ ∈ Low, ∀ μ ∈ Low, τ ⊆ μ → μ ≠ τ → rank τ < rank μ) →
      (∀ τ ∈ Low, ∀ τ' ∈ Low, τ ⊆ partner τ' → τ' ≠ τ → rank τ < rank τ') →
      Low.card = n →
      K.CollapsesTo K_target by
    exact hgen Low.card Low K h_sub h_low_sub h_partner_mem h_partner_not_low h_partner_sub
      h_partner_card h_partner_inj h_cover h_coface_not_target h_rank_low h_rank_high rfl
  clear h_sub h_low_sub h_partner_mem h_partner_not_low h_partner_sub
    h_partner_card h_partner_inj h_cover h_coface_not_target h_rank_low h_rank_high K Low
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro Low K h_sub h_low_sub h_partner_mem h_partner_not_low h_partner_sub
      h_partner_card h_partner_inj h_cover h_coface_not_target h_rank_low h_rank_high hcard_eq
    by_cases hLow : Low.Nonempty
    · obtain ⟨τ_m, hτ_m_low, hτ_m_max⟩ := Low.exists_max_image rank hLow
      let σ_m := partner τ_m
      have hτ_m_diff : τ_m ∈ K.simplices \ K_target.simplices := h_low_sub hτ_m_low
      have hσ_m_diff : σ_m ∈ K.simplices \ K_target.simplices := h_partner_mem τ_m hτ_m_low
      have hτ_m_K : τ_m ∈ K.simplices := (Finset.mem_sdiff.mp hτ_m_diff).1
      have hτ_m_not_T : τ_m ∉ K_target.simplices := (Finset.mem_sdiff.mp hτ_m_diff).2
      have hσ_m_K : σ_m ∈ K.simplices := (Finset.mem_sdiff.mp hσ_m_diff).1
      have hσ_m_not_T : σ_m ∉ K_target.simplices := (Finset.mem_sdiff.mp hσ_m_diff).2
      have hfree : K.IsFreeFacePair τ_m σ_m := by
        refine ⟨hτ_m_K, hσ_m_K, h_partner_sub τ_m hτ_m_low, h_partner_card τ_m hτ_m_low, ?_⟩
        intro μ hμK hτ_sub_μ
        have hμ_not_T : μ ∉ K_target.simplices :=
          h_coface_not_target τ_m hτ_m_low μ hμK hτ_sub_μ
        have hμ_diff : μ ∈ K.simplices \ K_target.simplices :=
          Finset.mem_sdiff.mpr ⟨hμK, hμ_not_T⟩
        rcases h_cover μ hμ_diff with hμ_low | ⟨τ', hτ'_low, rfl⟩
        · by_cases hEq : μ = τ_m
          · exact Or.inl hEq
          · exfalso
            exact Nat.lt_irrefl _ (lt_of_lt_of_le
              (h_rank_low τ_m hτ_m_low μ hμ_low hτ_sub_μ hEq)
              (hτ_m_max μ hμ_low))
        · by_cases hEq : τ' = τ_m
          · subst hEq; exact Or.inr rfl
          · exfalso
            exact Nat.lt_irrefl _ (lt_of_lt_of_le
              (h_rank_high τ_m hτ_m_low τ' hτ'_low hτ_sub_μ hEq)
              (hτ_m_max τ' hτ'_low))
      let K' := K.eraseFreeFaceComplex hfree
      let Low' := Low.erase τ_m
      have hstep : K.ElementaryCollapse K' τ_m σ_m :=
        K.elementaryCollapse_eraseFreeFaceComplex hfree
      refine CollapsesTo.step hstep ?_
      have hcard' : Low'.card < n := by
        rw [← hcard_eq]
        exact Finset.card_erase_lt_of_mem hτ_m_low
      refine ih Low'.card hcard' Low' K' ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ rfl
      · intro η hηT
        change η ∈ (K.simplices.erase σ_m).erase τ_m
        rw [Finset.mem_erase, Finset.mem_erase]
        exact ⟨fun h => hτ_m_not_T (h ▸ hηT), fun h => hσ_m_not_T (h ▸ hηT), h_sub hηT⟩
      · intro τ hτ'
        have hτ_ne : τ ≠ τ_m := (Finset.mem_erase.mp hτ').1
        have hτ_low : τ ∈ Low := (Finset.mem_erase.mp hτ').2
        have hτ_diff := h_low_sub hτ_low
        rw [Finset.mem_sdiff] at hτ_diff ⊢
        refine ⟨?_, hτ_diff.2⟩
        change τ ∈ (K.simplices.erase σ_m).erase τ_m
        rw [Finset.mem_erase, Finset.mem_erase]
        exact ⟨hτ_ne, fun hEq => h_partner_not_low τ_m hτ_m_low (by dsimp [σ_m] at hEq; rw [← hEq]; exact hτ_low), hτ_diff.1⟩
      · intro τ hτ'
        have hτ_ne : τ ≠ τ_m := (Finset.mem_erase.mp hτ').1
        have hτ_low : τ ∈ Low := (Finset.mem_erase.mp hτ').2
        have hp_diff := h_partner_mem τ hτ_low
        rw [Finset.mem_sdiff] at hp_diff ⊢
        refine ⟨?_, hp_diff.2⟩
        change partner τ ∈ (K.simplices.erase σ_m).erase τ_m
        rw [Finset.mem_erase, Finset.mem_erase]
        refine ⟨?_, ?_, hp_diff.1⟩
        · intro hEq
          exact h_partner_not_low τ hτ_low (hEq.symm ▸ hτ_m_low)
        · intro hEq
          exact hτ_ne (h_partner_inj τ hτ_low τ_m hτ_m_low hEq)
      · intro τ hτ' hp
        exact h_partner_not_low τ (Finset.mem_of_mem_erase hτ') (Finset.mem_of_mem_erase hp)
      · intro τ hτ'; exact h_partner_sub τ (Finset.mem_of_mem_erase hτ')
      · intro τ hτ'; exact h_partner_card τ (Finset.mem_of_mem_erase hτ')
      · intro τ₁ h₁ τ₂ h₂; exact h_partner_inj τ₁ (Finset.mem_of_mem_erase h₁)
          τ₂ (Finset.mem_of_mem_erase h₂)
      · intro η hη'
        rw [Finset.mem_sdiff] at hη'
        have hη_er : η ∈ (K.simplices.erase σ_m).erase τ_m := hη'.1
        have hη_ne_τ : η ≠ τ_m := (Finset.mem_erase.mp hη_er).1
        have hη_ne_σ : η ≠ σ_m := (Finset.mem_erase.mp (Finset.mem_erase.mp hη_er).2).1
        have hηK : η ∈ K.simplices := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hη_er)
        rcases h_cover η (Finset.mem_sdiff.mpr ⟨hηK, hη'.2⟩) with hη_low | ⟨τ, hτ_low, rfl⟩
        · exact Or.inl (Finset.mem_erase.mpr ⟨hη_ne_τ, hη_low⟩)
        · refine Or.inr ⟨τ, Finset.mem_erase.mpr ⟨?_, hτ_low⟩, rfl⟩
          intro hEq; subst hEq; exact hη_ne_σ rfl
      · intro τ hτ' μ hμ' hsub_μ
        exact h_coface_not_target τ (Finset.mem_of_mem_erase hτ') μ
          (simplices_subset_of_elementaryCollapse hstep hμ') hsub_μ
      · intro τ hτ' μ hμ'
        exact h_rank_low τ (Finset.mem_of_mem_erase hτ') μ (Finset.mem_of_mem_erase hμ')
      · intro τ hτ' τ' hτ''
        exact h_rank_high τ (Finset.mem_of_mem_erase hτ') τ' (Finset.mem_of_mem_erase hτ'')
    · have hLow_empty : Low = ∅ := Finset.not_nonempty_iff_eq_empty.mp hLow
      have hDiff_empty : K.simplices \ K_target.simplices = ∅ := by
        ext η
        simp only [Finset.notMem_empty, iff_false]
        intro hη
        rcases h_cover η hη with h1 | ⟨τ, h2, _⟩
        · rw [hLow_empty] at h1; exact Finset.notMem_empty η h1
        · rw [hLow_empty] at h2; exact Finset.notMem_empty τ h2
      have hEq_K : K = K_target := by
        cases K with | mk sK neK dcK =>
        cases K_target with | mk sT neT dcT =>
        congr
        apply Finset.Subset.antisymm
        · exact Finset.sdiff_eq_empty_iff_subset.mp hDiff_empty
        · exact h_sub
      rw [hEq_K]
      exact CollapsesTo.refl K_target

end AcyclicPairing

/-! ### Star-Prism Multi-Attachment Transfer (`m = 1`, `m = 2`, and general `m`) -/

section StarPrism

variable {V : Type*} [LinearOrder V]

/-- First-coordinate projection of a simplex in `V × W`. -/
def projFirst {W : Type*} [DecidableEq W] (η : Finset (V × W)) : Finset V :=
  η.image Prod.fst

/-- Second-coordinate projection of a simplex in `V × W`. -/
def projSecond {W : Type*} [DecidableEq W] (η : Finset (V × W)) : Finset W :=
  η.image Prod.snd

/-- Outer-branch vertices `{v : (v, some j) ∈ η}` of a star-prism simplex. -/
def outerVertices {m : ℕ} (η : Finset (V × Option (Fin m))) : Finset V :=
  (η.filter (fun p => p.2.isSome)).image Prod.fst

/-- Well-formedness predicate for a simplex `η` of the `m`-ray star prism over `K`,
expressed with bounded quantifiers over `η` for automatic decidability. -/
def IsStarPrismSimplex (K : FiniteSimplicialComplex V) (m : ℕ)
    (η : Finset (V × Option (Fin m))) : Prop :=
  η.Nonempty ∧
  projFirst η ∈ K.simplices ∧
  (∀ p ∈ η, ∀ q ∈ η, ∀ i j : Fin m, p.2 = some i → q.2 = some j → i = j) ∧
  (∀ p ∈ η, ∀ q ∈ η, p.2 = none → q.2.isSome = true → p.1 ≤ q.1)

instance instDecidableIsStarPrismSimplex (K : FiniteSimplicialComplex V) (m : ℕ)
    (η : Finset (V × Option (Fin m))) : Decidable (IsStarPrismSimplex K m η) := by
  unfold IsStarPrismSimplex
  infer_instance

/-- Candidate ambient powerset generating all star-prism simplices over `K`. -/
def starPrismSimplices (K : FiniteSimplicialComplex V) (m : ℕ) :
    Finset (Finset (V × Option (Fin m))) :=
  K.simplices.biUnion fun σ =>
    ((σ.product (Finset.univ : Finset (Option (Fin m)))).powerset).filter
      (IsStarPrismSimplex K m)

lemma mem_starPrismSimplices_iff (K : FiniteSimplicialComplex V) (m : ℕ)
    (η : Finset (V × Option (Fin m))) :
    η ∈ starPrismSimplices K m ↔ IsStarPrismSimplex K m η := by
  unfold starPrismSimplices
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨_, _, _, h⟩; exact h
  · intro h
    refine ⟨projFirst η, h.2.1, ?_, h⟩
    intro p hp
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem Prod.fst hp, Finset.mem_univ p.2⟩

/-- The `m`-ray star prism `K boxtimes S_m` over `K`. -/
def starPrism (K : FiniteSimplicialComplex V) (m : ℕ) :
    FiniteSimplicialComplex (V × Option (Fin m)) where
  simplices := starPrismSimplices K m
  nonempty_of_mem h := ((mem_starPrismSimplices_iff K m _).mp h).1
  down_closed {σ τ} hσ hτ_ne hτσ := by
    rw [mem_starPrismSimplices_iff] at hσ ⊢
    refine ⟨hτ_ne, ?_, ?_, ?_⟩
    · refine K.down_closed hσ.2.1 (hτ_ne.image Prod.fst) ?_
      exact Finset.image_subset_image hτσ
    · intro p hp q hq i j hi hj
      exact hσ.2.2.1 p (hτσ hp) q (hτσ hq) i j hi hj
    · intro p hp q hq hp2 hq2
      exact hσ.2.2.2 p (hτσ hp) q (hτσ hq) hp2 hq2

/-- Subcomplex predicate for `multiAttachmentPrism K m Λ`. -/
def IsMultiAttachmentSimplex (K : FiniteSimplicialComplex V) (m : ℕ)
    (Λ : Fin m → Finset (Finset V)) (η : Finset (V × Option (Fin m))) : Prop :=
  IsStarPrismSimplex K m η ∧
  ∀ p ∈ η, ∀ j : Fin m, p.2 = some j → projFirst η ∈ Λ j

instance instDecidableIsMultiAttachmentSimplex (K : FiniteSimplicialComplex V) (m : ℕ)
    (Λ : Fin m → Finset (Finset V)) (η : Finset (V × Option (Fin m))) :
    Decidable (IsMultiAttachmentSimplex K m Λ η) := by
  unfold IsMultiAttachmentSimplex
  infer_instance

/-- The `m`-fold base-anchored cylinder attachment `(K × {none}) ∪ ⋃_j (Λ_j boxtimes e_j)`. -/
def multiAttachmentPrism (K : FiniteSimplicialComplex V) (m : ℕ)
    (Λ : Fin m → Finset (Finset V))
    (hΛ_down : ∀ j {σ τ : Finset V}, σ ∈ Λ j → τ.Nonempty → τ ⊆ σ → τ ∈ Λ j) :
    FiniteSimplicialComplex (V × Option (Fin m)) where
  simplices := (starPrismSimplices K m).filter (IsMultiAttachmentSimplex K m Λ)
  nonempty_of_mem h := ((mem_starPrismSimplices_iff K m _).mp (Finset.mem_of_mem_filter _ h)).1
  down_closed {σ τ} hσ hτ_ne hτσ := by
    rw [Finset.mem_filter, mem_starPrismSimplices_iff] at hσ ⊢
    have hτ_sp : IsStarPrismSimplex K m τ := by
      rw [← mem_starPrismSimplices_iff]
      exact (starPrism K m).down_closed ((mem_starPrismSimplices_iff K m σ).mpr hσ.1) hτ_ne hτσ
    refine ⟨hτ_sp, hτ_sp, ?_⟩
    intro p hp j hj
    exact hΛ_down j (hσ.2.2 p (hτσ hp) j hj) (hτ_ne.image Prod.fst) (Finset.image_subset_image hτσ)

lemma mem_multiAttachmentPrism_iff (K : FiniteSimplicialComplex V) (m : ℕ)
    (Λ : Fin m → Finset (Finset V))
    (hΛ_down : ∀ j {σ τ : Finset V}, σ ∈ Λ j → τ.Nonempty → τ ⊆ σ → τ ∈ Λ j)
    (η : Finset (V × Option (Fin m))) :
    η ∈ (multiAttachmentPrism K m Λ hΛ_down).simplices ↔ IsMultiAttachmentSimplex K m Λ η := by
  simp only [multiAttachmentPrism, Finset.mem_filter, mem_starPrismSimplices_iff,
    and_iff_right_iff_imp]
  exact And.left

private lemma outerVertices_nonempty_of_diff {K : FiniteSimplicialComplex V} {m : ℕ}
    {Λ : Fin m → Finset (Finset V)}
    {hΛ_down : ∀ j {σ τ : Finset V}, σ ∈ Λ j → τ.Nonempty → τ ⊆ σ → τ ∈ Λ j}
    {η : Finset (V × Option (Fin m))}
    (hη : η ∈ (starPrism K m).simplices \ (multiAttachmentPrism K m Λ hΛ_down).simplices) :
    (outerVertices η).Nonempty := by
  rw [Finset.mem_sdiff] at hη
  have hsp : IsStarPrismSimplex K m η := (mem_starPrismSimplices_iff K m η).mp hη.1
  have hnot : ¬ IsMultiAttachmentSimplex K m Λ η :=
    (mem_multiAttachmentPrism_iff K m Λ hΛ_down η).not.mp hη.2
  by_contra h_empty
  rw [Finset.not_nonempty_iff_eq_empty] at h_empty
  apply hnot
  refine ⟨hsp, ?_⟩
  intro p hp j hj
  exfalso
  have hv_out : p.1 ∈ outerVertices η :=
    Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, by simp [hj]⟩, rfl⟩
  rw [h_empty] at hv_out
  exact Finset.notMem_empty p.1 hv_out

private lemma mem_diff_starPrism_iff {K : FiniteSimplicialComplex V} {m : ℕ}
    {Λ : Fin m → Finset (Finset V)}
    {hΛ_down : ∀ j {σ τ : Finset V}, σ ∈ Λ j → τ.Nonempty → τ ⊆ σ → τ ∈ Λ j}
    (η : Finset (V × Option (Fin m))) :
    η ∈ (starPrism K m).simplices \ (multiAttachmentPrism K m Λ hΛ_down).simplices ↔
      IsStarPrismSimplex K m η ∧ ∃ v j, (v, some j) ∈ η ∧ projFirst η ∉ Λ j := by
  rw [Finset.mem_sdiff]
  change η ∈ starPrismSimplices K m ∧ η ∉ (multiAttachmentPrism K m Λ hΛ_down).simplices ↔ _
  rw [mem_starPrismSimplices_iff, mem_multiAttachmentPrism_iff]
  unfold IsMultiAttachmentSimplex
  constructor
  · rintro ⟨hsp, hnot⟩
    by_contra hall
    apply hnot
    refine ⟨hsp, ?_⟩
    intro p hp j hj
    by_contra hnotΛ
    apply hall
    exact ⟨hsp, p.1, j, by simpa [← hj] using hp, hnotΛ⟩
  · rintro ⟨hsp, v, j, hv, hnot⟩
    refine ⟨hsp, fun h => hnot (h.2 (v, some j) hv j rfl)⟩

/-- **Simultaneous `m`-Branch Star-Prism Complement Collapse Theorem**:
for any finite simplicial complex `K` on a linearly ordered vertex set and any `m`
arbitrarily overlapping downward-closed subcomplexes `Λ : Fin m → Finset (Finset V)`,
`starPrism K m` collapses simplicially onto `multiAttachmentPrism K m Λ`. -/
theorem starPrism_collapsesTo_multiAttachment
    (K : FiniteSimplicialComplex V) (m : ℕ)
    (Λ : Fin m → Finset (Finset V))
    (hΛ_down : ∀ j {σ τ : Finset V}, σ ∈ Λ j → τ.Nonempty → τ ⊆ σ → τ ∈ Λ j) :
    (starPrism K m).CollapsesTo (multiAttachmentPrism K m Λ hΛ_down) := by
  classical
  let P := starPrism K m
  let T := multiAttachmentPrism K m Λ hΛ_down
  let R := P.simplices \ T.simplices
  let Low : Finset (Finset (V × Option (Fin m))) :=
    R.filter fun η =>
      if hne : (outerVertices η).Nonempty then
        ((outerVertices η).min' hne, none) ∉ η
      else
        False
  let partner : Finset (V × Option (Fin m)) → Finset (V × Option (Fin m)) := fun τ =>
    if hne : (outerVertices τ).Nonempty then
      insert ((outerVertices τ).min' hne, none) τ
    else
      τ
  let B : ℕ := P.simplices.sup Finset.card + 2
  let rank : Finset (V × Option (Fin m)) → ℕ := fun η =>
    η.card * B + (outerVertices η).card
  have h_outer_insert_none : ∀ (η : Finset (V × Option (Fin m))) (w : V),
      outerVertices (insert (w, none) η) = outerVertices η := by
    intro η w
    unfold outerVertices
    rw [Finset.filter_insert]
    simp
  have h_outer_erase_none : ∀ (η : Finset (V × Option (Fin m))) (w : V),
      outerVertices (η.erase (w, none)) = outerVertices η := by
    intro η w
    ext x
    simp only [outerVertices, Finset.mem_image, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨p, ⟨⟨_, hp⟩, hs⟩, rfl⟩; exact ⟨p, ⟨hp, hs⟩, rfl⟩
    · rintro ⟨p, ⟨hp, hs⟩, rfl⟩
      refine ⟨p, ⟨⟨?_, hp⟩, hs⟩, rfl⟩
      intro hEq; rw [hEq] at hs; simp at hs
  have h_low_char : ∀ τ, τ ∈ Low ↔
      ∃ hτR : τ ∈ R,
        (((outerVertices τ).min' (outerVertices_nonempty_of_diff hτR), none) ∉ τ) := by
    intro τ
    simp only [Low, Finset.mem_filter]
    constructor
    · rintro ⟨hτR, hif⟩
      have hne := outerVertices_nonempty_of_diff hτR
      rw [dpos hne _ _] at hif
      exact ⟨hτR, hif⟩
    · rintro ⟨hτR, hnot⟩
      have hne := outerVertices_nonempty_of_diff hτR
      exact ⟨hτR, by rw [dpos hne _ _]; exact hnot⟩
  apply collapsesTo_of_acyclicPairing P T Low partner rank
  · intro η hη; exact Finset.mem_of_mem_filter η hη
  · exact Finset.filter_subset _ R
  · intro τ hτ_low
    obtain ⟨hτR, hnot⟩ := (h_low_char τ).mp hτ_low
    have hne := outerVertices_nonempty_of_diff hτR
    let vmin := (outerVertices τ).min' hne
    have hp_eq : partner τ = insert (vmin, none) τ := dpos hne _ _
    rw [hp_eq]
    obtain ⟨hsp, v₀, j₀, hv₀, hproj_not⟩ := (mem_diff_starPrism_iff τ).mp hτR
    have hvmin_mem : vmin ∈ outerVertices τ := Finset.min'_mem _ hne
    obtain ⟨⟨v', opt'⟩, hflt, hv'_eq⟩ := Finset.mem_image.mp hvmin_mem
    simp only [Finset.mem_filter] at hflt
    dsimp at hv'_eq
    rw [hv'_eq] at hflt
    cases opt' with
    | none => simp at hflt
    | some jmin =>
      have hproj_eq : projFirst (insert (vmin, none) τ) = projFirst τ := by
        unfold projFirst
        rw [Finset.image_insert, Finset.insert_eq_of_mem]
        simpa using Finset.mem_image_of_mem Prod.fst hflt.1
      rw [mem_diff_starPrism_iff]
      refine ⟨⟨Finset.insert_nonempty _ _, ?_, ?_, ?_⟩,
        v₀, j₀, Finset.mem_insert_of_mem hv₀, by rwa [hproj_eq]⟩
      · rw [hproj_eq]; exact hsp.2.1
      · intro p hp q hq i j hi hj
        rcases Finset.mem_insert.mp hp with rfl | hp'
        · simp at hi
        · rcases Finset.mem_insert.mp hq with rfl | hq'
          · simp at hj
          · exact hsp.2.2.1 p hp' q hq' i j hi hj
      · intro p hp q hq hp2 hq2
        rcases Finset.mem_insert.mp hq with rfl | hq'
        · simp at hq2
        · rcases Finset.mem_insert.mp hp with rfl | hp'
          · have hq_out : q.1 ∈ outerVertices τ :=
              Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hq', hq2⟩, rfl⟩
            exact Finset.min'_le _ q.1 hq_out
          · exact hsp.2.2.2 p hp' q hq' hp2 hq2
  · intro τ hτ_low hp_low
    obtain ⟨hτR, _⟩ := (h_low_char τ).mp hτ_low
    have hne := outerVertices_nonempty_of_diff hτR
    let vmin := (outerVertices τ).min' hne
    have hp_eq : partner τ = insert (vmin, none) τ := dpos hne _ _
    obtain ⟨hpR, hnot'⟩ := (h_low_char (partner τ)).mp hp_low
    have hmin_eq : (outerVertices (partner τ)).min' (outerVertices_nonempty_of_diff hpR) = vmin := by
      congr 1; simp [hp_eq, h_outer_insert_none]
    rw [hmin_eq, hp_eq] at hnot'
    exact hnot' (Finset.mem_insert_self _ _)
  · intro τ hτ_low
    obtain ⟨hτR, _⟩ := (h_low_char τ).mp hτ_low
    have hne := outerVertices_nonempty_of_diff hτR
    rw [show partner τ = insert ((outerVertices τ).min' hne, none) τ from dpos hne _ _]
    exact Finset.subset_insert _ _
  · intro τ hτ_low
    obtain ⟨hτR, hnot⟩ := (h_low_char τ).mp hτ_low
    have hne := outerVertices_nonempty_of_diff hτR
    rw [show partner τ = insert ((outerVertices τ).min' hne, none) τ from dpos hne _ _]
    exact Finset.card_insert_of_notMem hnot
  · intro τ₁ h₁ τ₂ h₂ hEq
    obtain ⟨hR₁, hnot₁⟩ := (h_low_char τ₁).mp h₁
    obtain ⟨hR₂, hnot₂⟩ := (h_low_char τ₂).mp h₂
    have hne₁ := outerVertices_nonempty_of_diff hR₁
    have hne₂ := outerVertices_nonempty_of_diff hR₂
    let v₁ := (outerVertices τ₁).min' hne₁
    let v₂ := (outerVertices τ₂).min' hne₂
    have hp₁ : partner τ₁ = insert (v₁, none) τ₁ := dpos hne₁ _ _
    have hp₂ : partner τ₂ = insert (v₂, none) τ₂ := dpos hne₂ _ _
    rw [hp₁, hp₂] at hEq
    have hout : outerVertices τ₁ = outerVertices τ₂ := by
      have := congrArg outerVertices hEq
      rwa [h_outer_insert_none, h_outer_insert_none] at this
    have hv_eq : v₁ = v₂ := by
      dsimp [v₁, v₂]; congr 1
    change (v₁, none) ∉ τ₁ at hnot₁
    rw [hv_eq] at hEq hnot₁
    have her₁ : (insert (v₂, none) τ₁).erase (v₂, none) = τ₁ := Finset.erase_insert hnot₁
    have her₂ : (insert (v₂, none) τ₂).erase (v₂, none) = τ₂ := Finset.erase_insert hnot₂
    rw [← her₁, ← her₂, hEq]
  · intro η hηR
    have hne := outerVertices_nonempty_of_diff hηR
    let vmin := (outerVertices η).min' hne
    by_cases hmem : (vmin, none) ∈ η
    · right
      let τ := η.erase (vmin, none)
      have hout_τ : outerVertices τ = outerVertices η := h_outer_erase_none η vmin
      have hvmin_out : vmin ∈ outerVertices η := Finset.min'_mem _ hne
      obtain ⟨⟨v', opt'⟩, hflt, hv'_eq⟩ := Finset.mem_image.mp hvmin_out
      simp only [Finset.mem_filter] at hflt
      dsimp at hv'_eq
      rw [hv'_eq] at hflt
      cases opt' with
      | none => simp at hflt
      | some jmin =>
        have hτ_ne : τ.Nonempty := ⟨(vmin, some jmin),
          Finset.mem_erase.mpr ⟨by simp, hflt.1⟩⟩
        have hproj_τ : projFirst τ = projFirst η := by
          apply Finset.Subset.antisymm
          · exact Finset.image_subset_image (Finset.erase_subset _ _)
          · intro x hx
            obtain ⟨⟨x', o'⟩, hx'_mem, hx_eq⟩ := Finset.mem_image.mp hx
            dsimp at hx_eq; subst hx_eq
            by_cases hEq : (x', o') = (vmin, none)
            · injection hEq with hx_eq' _
              subst hx_eq'
              exact Finset.mem_image_of_mem Prod.fst
                (Finset.mem_erase.mpr ⟨by simp, hflt.1⟩)
            · exact Finset.mem_image_of_mem Prod.fst (Finset.mem_erase.mpr ⟨hEq, hx'_mem⟩)
        obtain ⟨_, v₀, j₀, hv₀, hproj_not⟩ := (mem_diff_starPrism_iff η).mp hηR
        have hτP : τ ∈ P.simplices :=
          P.down_closed (Finset.mem_sdiff.mp hηR).1 hτ_ne (Finset.erase_subset _ _)
        have hτR : τ ∈ R := by
          rw [mem_diff_starPrism_iff]
          exact ⟨(mem_starPrismSimplices_iff K m τ).mp hτP, v₀, j₀,
            Finset.mem_erase.mpr ⟨by simp, hv₀⟩, by rwa [hproj_τ]⟩
        have hne_τ := outerVertices_nonempty_of_diff hτR
        have hmin_τ : (outerVertices τ).min' hne_τ = vmin := by
          dsimp [vmin]; congr 1
        refine ⟨τ, (h_low_char τ).mpr ⟨hτR, ?_⟩, ?_⟩
        · rw [hmin_τ]; exact Finset.notMem_erase _ _
        · rw [show partner τ = insert ((outerVertices τ).min' hne_τ, none) τ from dpos hne_τ _ _,
              hmin_τ, Finset.insert_erase hmem]
    · left
      exact (h_low_char η).mpr ⟨hηR, hmem⟩
  · intro τ hτ_low μ hμP hsub hμT
    obtain ⟨hτR, _⟩ := (h_low_char τ).mp hτ_low
    obtain ⟨hsp_τ, v₀, j₀, hv₀, hproj_not⟩ := (mem_diff_starPrism_iff τ).mp hτR
    have hμ_att := (mem_multiAttachmentPrism_iff K m Λ hΛ_down μ).mp hμT
    have hproj_μ : projFirst μ ∈ Λ j₀ := hμ_att.2 (v₀, some j₀) (hsub hv₀) j₀ rfl
    exact hproj_not (hΛ_down j₀ hproj_μ (hsp_τ.1.image Prod.fst) (Finset.image_subset_image hsub))
  · intro τ hτ_low μ hμ_low hsub hne
    have hlt_card : τ.card < μ.card := Finset.card_lt_card (lt_of_le_of_ne hsub hne.symm)
    have hμP : μ ∈ P.simplices := (Finset.mem_sdiff.mp ((h_low_char μ).mp hμ_low).1).1
    have hsup : μ.card ≤ P.simplices.sup Finset.card := Finset.le_sup hμP
    have h1 : (outerVertices τ).card ≤ τ.card :=
      le_trans Finset.card_image_le (Finset.card_filter_le _ _)
    dsimp [rank, B]
    have : τ.card + 1 ≤ μ.card := hlt_card
    nlinarith
  · intro τ hτ_low τ' hτ'_low hsub hne
    obtain ⟨hτR, hnot⟩ := (h_low_char τ).mp hτ_low
    obtain ⟨hτ'R, hnot'⟩ := (h_low_char τ').mp hτ'_low
    have hne_τ := outerVertices_nonempty_of_diff hτR
    have hne_τ' := outerVertices_nonempty_of_diff hτ'R
    let vmin := (outerVertices τ).min' hne_τ
    let vmin' := (outerVertices τ').min' hne_τ'
    have hp_eq : partner τ' = insert (vmin', none) τ' := dpos hne_τ' _ _
    rw [hp_eq] at hsub
    have hcard_le : τ.card ≤ τ'.card := by
      have hlt : τ.card < (insert (vmin', none) τ').card := by
        apply Finset.card_lt_card
        refine lt_of_le_of_ne hsub ?_
        intro hEq
        have hout_eq : outerVertices τ = outerVertices τ' := by
          have := congrArg outerVertices hEq
          rwa [h_outer_insert_none] at this
        have hv_eq : vmin = vmin' := by dsimp [vmin, vmin']; congr 1
        have hmem_in : (vmin, none) ∈ τ := by
          rw [hEq, hv_eq]; exact Finset.mem_insert_self _ _
        exact hnot hmem_in
      rw [Finset.card_insert_of_notMem hnot'] at hlt
      omega
    by_cases hcard_lt : τ.card < τ'.card
    · have h1 : (outerVertices τ).card ≤ τ.card :=
        le_trans Finset.card_image_le (Finset.card_filter_le _ _)
      have hτP : τ ∈ P.simplices := (Finset.mem_sdiff.mp hτR).1
      have hsup : τ.card ≤ P.simplices.sup Finset.card := Finset.le_sup hτP
      dsimp [rank, B]
      have : τ.card + 1 ≤ τ'.card := hcard_lt
      nlinarith
    · have hcard_eq : τ.card = τ'.card := le_antisymm hcard_le (not_lt.mp hcard_lt)
      have hmem_vmin'_τ : (vmin', none) ∈ τ := by
        by_contra h_not_in
        have hsub' : τ ⊆ τ' := by
          intro p hp
          rcases Finset.mem_insert.mp (hsub hp) with rfl | hp'
          · exact (h_not_in hp).elim
          · exact hp'
        exact hne (Finset.eq_of_subset_of_card_le hsub' (by omega)).symm
      have hv_ne : vmin' ≠ vmin := by intro h; change (vmin, none) ∉ τ at hnot; rw [← h] at hnot; exact hnot hmem_vmin'_τ
      have hout_sub : outerVertices τ ⊆ outerVertices τ' := by
        rw [← h_outer_insert_none τ' vmin']
        unfold outerVertices
        exact Finset.image_subset_image (Finset.filter_subset_filter _ hsub)
      have hvmin'_in_out' : vmin' ∈ outerVertices τ' := Finset.min'_mem _ hne_τ'
      have hvmin'_not_out : vmin' ∉ outerVertices τ := by
        intro hin
        have hsp_τ : IsStarPrismSimplex K m τ :=
          (mem_starPrismSimplices_iff K m τ).mp (Finset.mem_sdiff.mp hτR).1
        have hvmin_in_out : vmin ∈ outerVertices τ := Finset.min'_mem _ hne_τ
        obtain ⟨q, hf₁, heq₁⟩ := Finset.mem_image.mp hvmin_in_out
        simp only [Finset.mem_filter] at hf₁
        have hle₁ : vmin' ≤ vmin := by
          rw [← heq₁]
          exact hsp_τ.2.2.2 (vmin', none) hmem_vmin'_τ q hf₁.1 rfl hf₁.2
        have hle₂ : vmin ≤ vmin' := Finset.min'_le _ vmin' hin
        exact hv_ne (le_antisymm hle₁ hle₂)
      have hout_lt : (outerVertices τ).card < (outerVertices τ').card :=
        Finset.card_lt_card (lt_of_le_of_ne hout_sub
          (fun hEq => hvmin'_not_out (hEq ▸ hvmin'_in_out')))
      dsimp [rank]
      rw [hcard_eq]
      omega

/-- **Single-Branch Prism Collapse to Base (`m = 1`, `Λ = ∅`)**. -/
theorem singlePrism_collapsesTo_base (K : FiniteSimplicialComplex V) :
    (starPrism K 1).CollapsesTo
      (multiAttachmentPrism K 1 (fun _ => ∅) (by intro _ _ _ h; simp at h)) :=
  starPrism_collapsesTo_multiAttachment K 1 (fun _ => ∅) (by intro _ _ _ h; simp at h)

/-- **Two-Sided Single-Interval Collapsibility Transfer (`r = 1`, `m = 2`)**. -/
theorem isCollapsible_twoSidedPrism_of_attachment
    (K : FiniteSimplicialComplex V)
    (L_pos L_neg : Finset (Finset V))
    (h_pos : ∀ {σ τ : Finset V}, σ ∈ L_pos → τ.Nonempty → τ ⊆ σ → τ ∈ L_pos)
    (h_neg : ∀ {σ τ : Finset V}, σ ∈ L_neg → τ.Nonempty → τ ⊆ σ → τ ∈ L_neg)
    (hcol : (multiAttachmentPrism K 2 (fun j => if j.1 = 0 then L_pos else L_neg)
      (by
        intro j σ τ h1 h2 h3
        by_cases hj : j.1 = 0
        · simp only [hj, ↓reduceIte] at h1 ⊢; exact h_pos h1 h2 h3
        · simp only [hj, ↓reduceIte] at h1 ⊢; exact h_neg h1 h2 h3)).IsCollapsible) :
    (starPrism K 2).IsCollapsible := by
  rcases hcol with ⟨v, Kpt, hKpt, hsteps⟩
  exact ⟨v, Kpt, hKpt, CollapsesTo.trans
    (starPrism_collapsesTo_multiAttachment K 2 _ _) hsteps⟩

/-- Set of tetrahedra (`4`-element simplices) containing `τ × {none}`. -/
def baseIncidentTetrahedra {m : ℕ}
    (X : FiniteSimplicialComplex (V × Option (Fin m))) (τ : Finset V) :
    Finset (Finset (V × Option (Fin m))) :=
  X.simplices.filter fun η => η.card = 4 ∧ τ.image (fun v => (v, (none : Option (Fin m)))) ⊆ η

/-- In a 2-dimensional complex `K`, every base triangle `τ` lies in **at most `2`**
tetrahedra of the two-sided single-interval prism `starPrism K 2`. -/
theorem baseIncidentTetrahedra_twoSided_card_le_two
    (K : FiniteSimplicialComplex V)
    (hdim : ∀ σ ∈ K.simplices, σ.card ≤ 3)
    {τ : Finset V} (hτ_card : τ.card = 3) :
    (baseIncidentTetrahedra (starPrism K 2) τ).card ≤ 2 := by
  have hτ_ne : τ.Nonempty := Finset.card_pos.mp (by omega)
  let vmax : V := τ.max' hτ_ne
  let τ₀ : Finset (V × Option (Fin 2)) := τ.image (fun v => (v, none))
  have hτ₀_card : τ₀.card = 3 := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), hτ_card]
  have hsub : baseIncidentTetrahedra (starPrism K 2) τ ⊆
      ({insert (vmax, some 0) τ₀, insert (vmax, some 1) τ₀} :
        Finset (Finset (V × Option (Fin 2)))) := by
    intro η hη
    simp only [baseIncidentTetrahedra, Finset.mem_filter] at hη
    rcases hη with ⟨hη_mem, hη_card, hτ₀_sub⟩
    have hsp : IsStarPrismSimplex K 2 η := (mem_starPrismSimplices_iff K 2 η).mp hη_mem
    change τ₀ ⊆ η at hτ₀_sub
    have hdiff_card : (η \ τ₀).card = 1 := by
      have hadd := Finset.card_sdiff_add_card_eq_card hτ₀_sub
      omega
    obtain ⟨⟨w, opt⟩, hw_eq⟩ := Finset.card_eq_one.mp hdiff_card
    have hw_in_diff : (w, opt) ∈ η \ τ₀ := by rw [hw_eq]; simp
    have hw_in_η : (w, opt) ∈ η := (Finset.mem_sdiff.mp hw_in_diff).1
    have hw_not_τ₀ : (w, opt) ∉ τ₀ := (Finset.mem_sdiff.mp hw_in_diff).2
    have hη_eq : η = insert (w, opt) τ₀ := by
      rw [← Finset.sdiff_union_of_subset hτ₀_sub, hw_eq, Finset.singleton_union]
    have hproj_τ_sub : τ ⊆ projFirst η := by
      intro x hx
      exact Finset.mem_image_of_mem Prod.fst (hτ₀_sub (Finset.mem_image_of_mem _ hx))
    have hproj_eq : projFirst η = τ :=
      (Finset.eq_of_subset_of_card_le hproj_τ_sub
        (le_trans (hdim _ hsp.2.1) (by omega))).symm
    have hw_in_τ : w ∈ τ := by
      rw [← hproj_eq]; exact Finset.mem_image_of_mem Prod.fst hw_in_η
    cases opt with
    | none =>
      exfalso
      exact hw_not_τ₀ (Finset.mem_image_of_mem _ hw_in_τ)
    | some j =>
      have hw_le : w ≤ vmax := Finset.le_max' τ w hw_in_τ
      have hvmax_le : vmax ≤ w :=
        hsp.2.2.2 (vmax, none)
          (hτ₀_sub (Finset.mem_image_of_mem _ (Finset.max'_mem τ hτ_ne)))
          (w, some j) hw_in_η rfl rfl
      have hw_vmax : w = vmax := le_antisymm hw_le hvmax_le
      rw [hw_vmax] at hη_eq
      match j with
      | ⟨0, _⟩ =>
        rw [hη_eq]; exact Finset.mem_insert_self _ _
      | ⟨1, _⟩ =>
        rw [hη_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  calc (baseIncidentTetrahedra (starPrism K 2) τ).card
      ≤ ({insert (vmax, some 0) τ₀, insert (vmax, some 1) τ₀} :
          Finset (Finset (V × Option (Fin 2)))).card := Finset.card_le_card hsub
    _ ≤ ({insert (vmax, some 1) τ₀} : Finset _).card + 1 := Finset.card_insert_le _ _
    _ = 2 := by simp

/-- When `m` subcomplexes `Λ : Fin m → Finset (Finset V)` all contain a triangle `τ ∈ K`,
`multiAttachmentPrism K m Λ` has **at least `m`** distinct tetrahedra containing `τ × {none}`. -/
theorem card_le_baseIncidentTetrahedra_multiAttachment
    (K : FiniteSimplicialComplex V) (m : ℕ)
    (Λ : Fin m → Finset (Finset V))
    (hΛ_down : ∀ j {σ τ : Finset V}, σ ∈ Λ j → τ.Nonempty → τ ⊆ σ → τ ∈ Λ j)
    {τ : Finset V} (hτK : τ ∈ K.simplices) (hτ_card : τ.card = 3)
    (hτΛ : ∀ j : Fin m, τ ∈ Λ j) :
    m ≤ (baseIncidentTetrahedra (multiAttachmentPrism K m Λ hΛ_down) τ).card := by
  have hτ_ne : τ.Nonempty := Finset.card_pos.mp (by omega)
  let vmax : V := τ.max' hτ_ne
  let τ₀ : Finset (V × Option (Fin m)) := τ.image (fun v => (v, none))
  have hτ₀_card : τ₀.card = 3 := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), hτ_card]
  let tet : Fin m → Finset (V × Option (Fin m)) := fun j => insert (vmax, some j) τ₀
  have htet_inj : Function.Injective tet := by
    intro i j hEq
    have hmem : (vmax, some i) ∈ tet j := by
      rw [← hEq]; exact Finset.mem_insert_self _ _
    rcases Finset.mem_insert.mp hmem with h1 | h2
    · exact Option.some.inj (Prod.mk.inj h1).2
    · obtain ⟨_, _, h3⟩ := Finset.mem_image.mp h2
      cases (Prod.mk.inj h3).2
  have htet_sub : (Finset.univ : Finset (Fin m)).image tet ⊆
      baseIncidentTetrahedra (multiAttachmentPrism K m Λ hΛ_down) τ := by
    intro η hη
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hη
    simp only [baseIncidentTetrahedra, Finset.mem_filter]
    have hnot : (vmax, some j) ∉ τ₀ := by
      intro hmem
      obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp hmem
      cases (Prod.mk.inj hEq).2
    have hproj : projFirst (tet j) = τ := by
      ext x
      simp only [tet, projFirst, Finset.mem_image, Finset.mem_insert]
      constructor
      · rintro ⟨p, rfl | hp, rfl⟩
        · exact Finset.max'_mem τ hτ_ne
        · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hp; exact hy
      · intro hx
        exact ⟨(x, none), Or.inr (Finset.mem_image_of_mem _ hx), rfl⟩
    have hsp : IsStarPrismSimplex K m (tet j) := by
      refine ⟨Finset.insert_nonempty _ _, by rw [hproj]; exact hτK, ?_, ?_⟩
      · intro p hp q hq i₁ i₂ hi₁ hi₂
        rcases Finset.mem_insert.mp hp with rfl | hp'
        · rcases Finset.mem_insert.mp hq with rfl | hq'
          · rw [← Option.some.inj hi₁, ← Option.some.inj hi₂]
          · obtain ⟨_, _, h3⟩ := Finset.mem_image.mp hq'
            rw [← h3] at hi₂; simp at hi₂
        · obtain ⟨_, _, h3⟩ := Finset.mem_image.mp hp'
          rw [← h3] at hi₁; simp at hi₁
      · intro p hp q hq hp2 hq2
        rcases Finset.mem_insert.mp hq with rfl | hq'
        · rcases Finset.mem_insert.mp hp with rfl | hp'
          · simp at hp2
          · obtain ⟨y, hy, hy_eq⟩ := Finset.mem_image.mp hp'
            rw [← hy_eq]; exact Finset.le_max' τ y hy
        · obtain ⟨_, _, h3⟩ := Finset.mem_image.mp hq'
          rw [← h3] at hq2; simp at hq2
    refine ⟨?_, ?_, Finset.subset_insert _ _⟩
    · rw [mem_multiAttachmentPrism_iff]
      refine ⟨hsp, ?_⟩
      intro p hp i hi
      rcases Finset.mem_insert.mp hp with rfl | hp'
      · have hij : j = i := Option.some.inj hi
        rw [← hij, hproj]; exact hτΛ j
      · obtain ⟨_, _, h2⟩ := Finset.mem_image.mp hp'
        rw [← h2] at hi; simp at hi
    · dsimp [tet]
      rw [Finset.card_insert_of_notMem hnot, hτ₀_card]
  calc m = (Finset.univ : Finset (Fin m)).card := by simp
    _ = ((Finset.univ : Finset (Fin m)).image tet).card :=
        (Finset.card_image_of_injective _ htet_inj).symm
    _ ≤ (baseIncidentTetrahedra (multiAttachmentPrism K m Λ hΛ_down) τ).card :=
        Finset.card_le_card htet_sub

end StarPrism

/-! ### Fan-Disk Product Collapse (`K × I² ↘ K × S_m`, Uniform `r = 2` Theorem) -/

section ChainProductAndFanDisk

/-- General Eilenberg–Zilber order-chain simplicial product `K boxtimes B` on `V × W`. -/
def IsChainProductSimplex {V W : Type*} [LinearOrder V] [LinearOrder W]
    (K : FiniteSimplicialComplex V) (B : FiniteSimplicialComplex W)
    (η : Finset (V × W)) : Prop :=
  η.Nonempty ∧
  projFirst η ∈ K.simplices ∧
  projSecond η ∈ B.simplices ∧
  ∀ p ∈ η, ∀ q ∈ η, (p.1 ≤ q.1 ∧ p.2 ≤ q.2) ∨ (q.1 ≤ p.1 ∧ q.2 ≤ p.2)

instance instDecidableIsChainProductSimplex {V W : Type*} [LinearOrder V] [LinearOrder W]
    (K : FiniteSimplicialComplex V) (B : FiniteSimplicialComplex W)
    (η : Finset (V × W)) : Decidable (IsChainProductSimplex K B η) := by
  unfold IsChainProductSimplex
  infer_instance

def chainProductSimplices {V W : Type*} [LinearOrder V] [LinearOrder W]
    (K : FiniteSimplicialComplex V) (B : FiniteSimplicialComplex W) :
    Finset (Finset (V × W)) :=
  K.simplices.biUnion fun σ =>
    B.simplices.biUnion fun β =>
      ((σ.product β).powerset).filter (IsChainProductSimplex K B)

lemma mem_chainProductSimplices_iff {V W : Type*} [LinearOrder V] [LinearOrder W]
    (K : FiniteSimplicialComplex V) (B : FiniteSimplicialComplex W)
    (η : Finset (V × W)) :
    η ∈ chainProductSimplices K B ↔ IsChainProductSimplex K B η := by
  unfold chainProductSimplices
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨_, _, _, _, _, h⟩; exact h
  · intro h
    refine ⟨projFirst η, h.2.1, projSecond η, h.2.2.1, ?_, h⟩
    intro p hp
    exact Finset.mem_product.mpr
      ⟨Finset.mem_image_of_mem Prod.fst hp, Finset.mem_image_of_mem Prod.snd hp⟩

/-- Eilenberg–Zilber order-chain simplicial product `K boxtimes B`. -/
def chainProduct {V W : Type*} [LinearOrder V] [LinearOrder W]
    (K : FiniteSimplicialComplex V) (B : FiniteSimplicialComplex W) :
    FiniteSimplicialComplex (V × W) where
  simplices := chainProductSimplices K B
  nonempty_of_mem h := ((mem_chainProductSimplices_iff K B _).mp h).1
  down_closed {σ τ} hσ hτ_ne hτσ := by
    rw [mem_chainProductSimplices_iff] at hσ ⊢
    refine ⟨hτ_ne,
      K.down_closed hσ.2.1 (hτ_ne.image Prod.fst) (Finset.image_subset_image hτσ),
      B.down_closed hσ.2.2.1 (hτ_ne.image Prod.snd) (Finset.image_subset_image hτσ), ?_⟩
    intro p hp q hq
    exact hσ.2.2.2 p (hτσ hp) q (hτσ hq)

/-- **Minimum-Apex Product Collapse Lifting Theorem**: if `B` collapses to `B'` via a
single elementary collapse `(τ_B, insert w_min τ_B)` whose apex `w_min` is strictly
smaller than every vertex of `τ_B`, then `chainProduct K B` collapses simplicially
onto `chainProduct K B'`. -/
theorem chainProduct_collapsesTo_of_minApexStep
    {V W : Type*} [LinearOrder V] [LinearOrder W]
    (K : FiniteSimplicialComplex V) {B B' : FiniteSimplicialComplex W}
    {τ_B : Finset W} {w_min : W}
    (hmin : ∀ w ∈ τ_B, w_min < w)
    (hstep : B.ElementaryCollapse B' τ_B (insert w_min τ_B)) :
    (chainProduct K B).CollapsesTo (chainProduct K B') := by
  classical
  have hw_not_τB : w_min ∉ τ_B := fun h => lt_irrefl w_min (hmin w_min h)
  let σ_B := insert w_min τ_B
  let P := chainProduct K B
  let T := chainProduct K B'
  let R := P.simplices \ T.simplices
  let fiberPairs : Finset (V × W) → Finset (V × W) :=
    fun η => η.filter (fun p => p.2 ∈ τ_B)
  let fiberVerts : Finset (V × W) → Finset V :=
    fun η => (fiberPairs η).image Prod.fst
  have h_mem_R_iff : ∀ η, η ∈ R ↔
      IsChainProductSimplex K B η ∧ (projSecond η = τ_B ∨ projSecond η = σ_B) := by
    intro η
    simp only [R, P, T, Finset.mem_sdiff]
    change η ∈ chainProductSimplices K B ∧ η ∉ chainProductSimplices K B' ↔ _
    rw [mem_chainProductSimplices_iff, mem_chainProductSimplices_iff]
    constructor
    · rintro ⟨hKB, hnotB'⟩
      refine ⟨hKB, ?_⟩
      by_contra h_neither
      apply hnotB'
      refine ⟨hKB.1, hKB.2.1, ?_, hKB.2.2.2⟩
      rw [hstep.2, Finset.mem_erase, Finset.mem_erase]
      exact ⟨fun h => h_neither (Or.inl h), fun h => h_neither (Or.inr h), hKB.2.2.1⟩
    · rintro ⟨hKB, h_or⟩
      refine ⟨hKB, ?_⟩
      intro hKB'
      have hmem' := hKB'.2.2.1
      rw [hstep.2, Finset.mem_erase, Finset.mem_erase] at hmem'
      rcases h_or with h1 | h2
      · exact hmem'.1 h1
      · exact hmem'.2.1 h2
  have h_fiber_ne : ∀ {η}, η ∈ R → (fiberVerts η).Nonempty := by
    intro η hηR
    obtain ⟨_, h_or⟩ := (h_mem_R_iff η).mp hηR
    have hτB_ne : τ_B.Nonempty := B.nonempty_of_mem hstep.1.1
    rcases hτB_ne with ⟨w₁, hw₁⟩
    have hw₁_in : w₁ ∈ projSecond η := by
      rcases h_or with h1 | h2
      · rw [h1]; exact hw₁
      · rw [h2]; exact Finset.mem_insert_of_mem hw₁
    obtain ⟨⟨v₁, w₁'⟩, hmem, hw_eq⟩ := Finset.mem_image.mp hw₁_in
    dsimp at hw_eq; subst hw_eq
    exact ⟨v₁, Finset.mem_image_of_mem Prod.fst (Finset.mem_filter.mpr ⟨hmem, hw₁⟩)⟩
  let Low : Finset (Finset (V × W)) :=
    R.filter fun η =>
      if hne : (fiberVerts η).Nonempty then
        ((fiberVerts η).min' hne, w_min) ∉ η
      else
        False
  let partner : Finset (V × W) → Finset (V × W) := fun τ =>
    if hne : (fiberVerts τ).Nonempty then
      insert ((fiberVerts τ).min' hne, w_min) τ
    else
      τ
  let M : ℕ := P.simplices.sup Finset.card + 2
  let rank : Finset (V × W) → ℕ := fun η => η.card * M + (fiberPairs η).card
  have h_fp_insert : ∀ (η : Finset (V × W)) (v : V),
      fiberPairs (insert (v, w_min) η) = fiberPairs η := by
    intro η v
    unfold fiberPairs
    rw [Finset.filter_insert]
    simp only [hw_not_τB, ↓reduceIte]
  have h_fv_insert : ∀ (η : Finset (V × W)) (v : V),
      fiberVerts (insert (v, w_min) η) = fiberVerts η := by
    intro η v; unfold fiberVerts; rw [h_fp_insert]
  have h_fp_erase : ∀ (η : Finset (V × W)) (v : V),
      fiberPairs (η.erase (v, w_min)) = fiberPairs η := by
    intro η v
    ext p
    simp only [fiberPairs, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨⟨_, hp⟩, hw⟩; exact ⟨hp, hw⟩
    · rintro ⟨hp, hw⟩
      refine ⟨⟨?_, hp⟩, hw⟩
      intro hEq; rw [hEq] at hw; exact hw_not_τB hw
  have h_low_char : ∀ τ, τ ∈ Low ↔
      ∃ hτR : τ ∈ R, (((fiberVerts τ).min' (h_fiber_ne hτR), w_min) ∉ τ) := by
    intro τ
    simp only [Low, Finset.mem_filter]
    constructor
    · rintro ⟨hτR, hif⟩
      have hne := h_fiber_ne hτR
      rw [dpos hne _ _] at hif
      exact ⟨hτR, hif⟩
    · rintro ⟨hτR, hnot⟩
      have hne := h_fiber_ne hτR
      exact ⟨hτR, by rw [dpos hne _ _]; exact hnot⟩
  apply collapsesTo_of_acyclicPairing P T Low partner rank
  · intro η hη
    change η ∈ chainProductSimplices K B' at hη
    change η ∈ chainProductSimplices K B
    rw [mem_chainProductSimplices_iff] at hη ⊢
    exact ⟨hη.1, hη.2.1, simplices_subset_of_elementaryCollapse hstep hη.2.2.1, hη.2.2.2⟩
  · exact Finset.filter_subset _ R
  · intro τ hτ_low
    obtain ⟨hτR, _⟩ := (h_low_char τ).mp hτ_low
    have hne := h_fiber_ne hτR
    let vmin := (fiberVerts τ).min' hne
    obtain ⟨hKB, h_or⟩ := (h_mem_R_iff τ).mp hτR
    have hp_eq : partner τ = insert (vmin, w_min) τ := dpos hne _ _
    rw [hp_eq, h_mem_R_iff]
    have hvmin_fv : vmin ∈ fiberVerts τ := Finset.min'_mem _ hne
    obtain ⟨⟨v', w₁⟩, hfp, hv_eq⟩ := Finset.mem_image.mp hvmin_fv
    dsimp at hv_eq; rw [hv_eq] at hfp
    have hfp' := Finset.mem_filter.mp hfp
    have hproj1 : projFirst (insert (vmin, w_min) τ) = projFirst τ := by
      unfold projFirst
      rw [Finset.image_insert, Finset.insert_eq_of_mem]
      simpa using Finset.mem_image_of_mem Prod.fst hfp'.1
    have hproj2 : projSecond (insert (vmin, w_min) τ) = σ_B := by
      unfold projSecond
      rw [Finset.image_insert]
      change insert w_min (projSecond τ) = σ_B
      rcases h_or with h1 | h2
      · rw [h1]
      · rw [h2]; exact Finset.insert_idem _ _
    refine ⟨⟨Finset.insert_nonempty _ _, by rw [hproj1]; exact hKB.2.1,
      by rw [hproj2]; exact hstep.1.2.1, ?_⟩, Or.inr hproj2⟩
    have h_other_le : ∀ p ∈ τ, (vmin ≤ p.1 ∧ w_min ≤ p.2) ∨ (p.1 ≤ vmin ∧ p.2 ≤ w_min) := by
      intro p hp
      have hp_w : p.2 = w_min ∨ p.2 ∈ τ_B := by
        have hp2 : p.2 ∈ projSecond τ := Finset.mem_image_of_mem Prod.snd hp
        rcases h_or with h1 | h2
        · right; rwa [h1] at hp2
        · rw [h2] at hp2; exact Finset.mem_insert.mp hp2
      rcases hp_w with hw_eq | hw_in
      · rw [hw_eq]
        rcases le_total vmin p.1 with hle | hle
        · exact Or.inl ⟨hle, le_refl _⟩
        · exact Or.inr ⟨hle, le_refl _⟩
      · left
        have hp_fv : p.1 ∈ fiberVerts τ :=
          Finset.mem_image_of_mem Prod.fst (Finset.mem_filter.mpr ⟨hp, hw_in⟩)
        exact ⟨Finset.min'_le _ p.1 hp_fv, le_of_lt (hmin p.2 hw_in)⟩
    intro p hp q hq
    rcases Finset.mem_insert.mp hp with rfl | hp'
    · rcases Finset.mem_insert.mp hq with rfl | hq'
      · exact Or.inl ⟨le_refl _, le_refl _⟩
      · exact h_other_le q hq'
    · rcases Finset.mem_insert.mp hq with rfl | hq'
      · exact (h_other_le p hp').symm
      · exact hKB.2.2.2 p hp' q hq'
  · intro τ hτ_low hp_low
    obtain ⟨hτR, _⟩ := (h_low_char τ).mp hτ_low
    have hne := h_fiber_ne hτR
    let vmin := (fiberVerts τ).min' hne
    have hp_eq : partner τ = insert (vmin, w_min) τ := dpos hne _ _
    obtain ⟨hpR, hnot'⟩ := (h_low_char (partner τ)).mp hp_low
    have hmin_eq : (fiberVerts (partner τ)).min' (h_fiber_ne hpR) = vmin := by
      dsimp [vmin]; congr 1; rw [hp_eq, h_fv_insert]
    rw [hmin_eq, hp_eq] at hnot'
    exact hnot' (Finset.mem_insert_self _ _)
  · intro τ hτ_low
    obtain ⟨hτR, _⟩ := (h_low_char τ).mp hτ_low
    have hne := h_fiber_ne hτR
    rw [show partner τ = insert ((fiberVerts τ).min' hne, w_min) τ from dpos hne _ _]
    exact Finset.subset_insert _ _
  · intro τ hτ_low
    obtain ⟨hτR, hnot⟩ := (h_low_char τ).mp hτ_low
    have hne := h_fiber_ne hτR
    rw [show partner τ = insert ((fiberVerts τ).min' hne, w_min) τ from dpos hne _ _]
    exact Finset.card_insert_of_notMem hnot
  · intro τ₁ h₁ τ₂ h₂ hEq
    obtain ⟨hR₁, hnot₁⟩ := (h_low_char τ₁).mp h₁
    obtain ⟨hR₂, hnot₂⟩ := (h_low_char τ₂).mp h₂
    have hne₁ := h_fiber_ne hR₁
    have hne₂ := h_fiber_ne hR₂
    let v₁ := (fiberVerts τ₁).min' hne₁
    let v₂ := (fiberVerts τ₂).min' hne₂
    have hp₁ : partner τ₁ = insert (v₁, w_min) τ₁ := dpos hne₁ _ _
    have hp₂ : partner τ₂ = insert (v₂, w_min) τ₂ := dpos hne₂ _ _
    rw [hp₁, hp₂] at hEq
    have hfv : fiberVerts τ₁ = fiberVerts τ₂ := by
      have := congrArg fiberVerts hEq
      rwa [h_fv_insert, h_fv_insert] at this
    have hv_eq : v₁ = v₂ := by dsimp [v₁, v₂]; congr 1
    change (v₁, w_min) ∉ τ₁ at hnot₁
    rw [hv_eq] at hEq hnot₁
    have her₁ : (insert (v₂, w_min) τ₁).erase (v₂, w_min) = τ₁ := Finset.erase_insert hnot₁
    have her₂ : (insert (v₂, w_min) τ₂).erase (v₂, w_min) = τ₂ := Finset.erase_insert hnot₂
    rw [← her₁, ← her₂, hEq]
  · intro η hηR
    have hne := h_fiber_ne hηR
    let vmin := (fiberVerts η).min' hne
    by_cases hmem : (vmin, w_min) ∈ η
    · right
      let τ := η.erase (vmin, w_min)
      have hfp_τ : fiberPairs τ = fiberPairs η := h_fp_erase η vmin
      have hfv_τ : fiberVerts τ = fiberVerts η := by unfold fiberVerts; rw [hfp_τ]
      have hvmin_fv : vmin ∈ fiberVerts η := Finset.min'_mem _ hne
      obtain ⟨⟨v', w₁⟩, hfp, hv_eq⟩ := Finset.mem_image.mp hvmin_fv
      dsimp at hv_eq; rw [hv_eq] at hfp
      have hfp' := Finset.mem_filter.mp hfp
      have hw₁_ne : w₁ ≠ w_min := fun h => hw_not_τB (h ▸ hfp'.2)
      have hτ_ne : τ.Nonempty := ⟨(vmin, w₁),
        Finset.mem_erase.mpr ⟨fun h => hw₁_ne (Prod.mk.inj h).2, hfp'.1⟩⟩
      have hτP : τ ∈ P.simplices :=
        P.down_closed (Finset.mem_sdiff.mp hηR).1 hτ_ne (Finset.erase_subset _ _)
      have hτ_sub_p2 : τ_B ⊆ projSecond τ := by
        intro w₀ hw₀
        obtain ⟨_, h_or⟩ := (h_mem_R_iff η).mp hηR
        have hw_in : w₀ ∈ projSecond η := by
          rcases h_or with h1 | h2
          · rw [h1]; exact hw₀
          · rw [h2]; exact Finset.mem_insert_of_mem hw₀
        obtain ⟨⟨u, w'⟩, hu_mem, hw_eq⟩ := Finset.mem_image.mp hw_in
        dsimp at hw_eq; subst hw_eq
        have hw_ne : w' ≠ w_min := fun h => hw_not_τB (h ▸ hw₀)
        exact Finset.mem_image_of_mem Prod.snd
          (Finset.mem_erase.mpr ⟨fun h => hw_ne (Prod.mk.inj h).2, hu_mem⟩)
      have hKB_τ := (mem_chainProductSimplices_iff K B τ).mp hτP
      have hτR : τ ∈ R :=
        (h_mem_R_iff τ).mpr ⟨hKB_τ, hstep.1.2.2.2.2 (projSecond τ) hKB_τ.2.2.1 hτ_sub_p2⟩
      have hne_τ := h_fiber_ne hτR
      have hmin_τ : (fiberVerts τ).min' hne_τ = vmin := by dsimp [vmin]; congr 1
      refine ⟨τ, (h_low_char τ).mpr ⟨hτR, ?_⟩, ?_⟩
      · rw [hmin_τ]; exact Finset.notMem_erase _ _
      · rw [show partner τ = insert ((fiberVerts τ).min' hne_τ, w_min) τ from dpos hne_τ _ _,
            hmin_τ, Finset.insert_erase hmem]
    · left
      exact (h_low_char η).mpr ⟨hηR, hmem⟩
  · intro τ hτ_low μ hμP hsub hμT
    obtain ⟨hτR, _⟩ := (h_low_char τ).mp hτ_low
    obtain ⟨_, h_or⟩ := (h_mem_R_iff τ).mp hτR
    have hτB_sub_μ : τ_B ⊆ projSecond μ := by
      have hp_sub : projSecond τ ⊆ projSecond μ := Finset.image_subset_image hsub
      rcases h_or with h1 | h2
      · rw [← h1]; exact hp_sub
      · rw [h2] at hp_sub
        exact (Finset.subset_insert w_min τ_B).trans hp_sub
    have hKB_μ := (mem_chainProductSimplices_iff K B μ).mp hμP
    have h_μ_or := hstep.1.2.2.2.2 (projSecond μ) hKB_μ.2.2.1 hτB_sub_μ
    exact (Finset.mem_sdiff.mp ((h_mem_R_iff μ).mpr ⟨hKB_μ, h_μ_or⟩)).2 hμT
  · intro τ hτ_low μ hμ_low hsub hne
    have hlt_card : τ.card < μ.card := Finset.card_lt_card (lt_of_le_of_ne hsub hne.symm)
    have hμP : μ ∈ P.simplices := (Finset.mem_sdiff.mp ((h_low_char μ).mp hμ_low).1).1
    have hsup : μ.card ≤ P.simplices.sup Finset.card := Finset.le_sup hμP
    have hfp_le : (fiberPairs τ).card ≤ τ.card := Finset.card_filter_le _ _
    dsimp [rank, M]
    have : τ.card + 1 ≤ μ.card := hlt_card
    nlinarith
  · intro τ hτ_low τ' hτ'_low hsub hne
    obtain ⟨hτR, hnot⟩ := (h_low_char τ).mp hτ_low
    obtain ⟨hτ'R, hnot'⟩ := (h_low_char τ').mp hτ'_low
    have hne_τ := h_fiber_ne hτR
    have hne_τ' := h_fiber_ne hτ'R
    let vmin := (fiberVerts τ).min' hne_τ
    let vmin' := (fiberVerts τ').min' hne_τ'
    have hp_eq : partner τ' = insert (vmin', w_min) τ' := dpos hne_τ' _ _
    rw [hp_eq] at hsub
    have hcard_le : τ.card ≤ τ'.card := by
      have hlt : τ.card < (insert (vmin', w_min) τ').card := by
        apply Finset.card_lt_card
        refine lt_of_le_of_ne hsub ?_
        intro hEq
        have hfv_eq : fiberVerts τ = fiberVerts τ' := by
          have := congrArg fiberVerts hEq
          rwa [h_fv_insert] at this
        have hv_eq : vmin = vmin' := by dsimp [vmin, vmin']; congr 1
        have hmem_in : (vmin, w_min) ∈ τ := by
          rw [hEq, hv_eq]; exact Finset.mem_insert_self _ _
        exact hnot hmem_in
      rw [Finset.card_insert_of_notMem hnot'] at hlt
      omega
    by_cases hcard_lt : τ.card < τ'.card
    · have hτP : τ ∈ P.simplices := (Finset.mem_sdiff.mp hτR).1
      have hsup : τ.card ≤ P.simplices.sup Finset.card := Finset.le_sup hτP
      have hfp_le : (fiberPairs τ).card ≤ τ.card := Finset.card_filter_le _ _
      dsimp [rank, M]
      have : τ.card + 1 ≤ τ'.card := hcard_lt
      nlinarith
    · have hcard_eq : τ.card = τ'.card := le_antisymm hcard_le (not_lt.mp hcard_lt)
      have hmem_vmin'_τ : (vmin', w_min) ∈ τ := by
        by_contra h_not_in
        have hsub' : τ ⊆ τ' := by
          intro p hp
          rcases Finset.mem_insert.mp (hsub hp) with rfl | hp'
          · exact (h_not_in hp).elim
          · exact hp'
        exact hne (Finset.eq_of_subset_of_card_le hsub' (by omega)).symm
      have hfp_sub : fiberPairs τ ⊆ fiberPairs τ' := by
        rw [← h_fp_insert τ' vmin']
        exact Finset.filter_subset_filter _ hsub
      have hfp_ne : fiberPairs τ ≠ fiberPairs τ' := by
        intro hfp_eq
        have hfv_eq : fiberVerts τ = fiberVerts τ' := by unfold fiberVerts; rw [hfp_eq]
        have hv_eq : vmin = vmin' := by dsimp [vmin, vmin']; congr 1
        rw [← hv_eq] at hmem_vmin'_τ
        exact hnot hmem_vmin'_τ
      have hfp_lt : (fiberPairs τ).card < (fiberPairs τ').card :=
        Finset.card_lt_card (lt_of_le_of_ne hfp_sub hfp_ne)
      dsimp [rank]
      rw [hcard_eq]
      omega

/-- Multi-step collapse sequence on `W` where every elementary collapse has apex `< τ_B`. -/
inductive MinApexCollapsesTo {W : Type*} [LinearOrder W] :
    FiniteSimplicialComplex W → FiniteSimplicialComplex W → Prop
  | refl (B : FiniteSimplicialComplex W) : MinApexCollapsesTo B B
  | step {B B' B'' : FiniteSimplicialComplex W} {τ_B : Finset W} {w_min : W} :
      (∀ w ∈ τ_B, w_min < w) →
      B.ElementaryCollapse B' τ_B (insert w_min τ_B) →
      MinApexCollapsesTo B' B'' →
      MinApexCollapsesTo B B''

theorem chainProduct_collapsesTo_of_minApexCollapsesTo
    {V W : Type*} [LinearOrder V] [LinearOrder W]
    (K : FiniteSimplicialComplex V) {B B' : FiniteSimplicialComplex W}
    (h : MinApexCollapsesTo B B') :
    (chainProduct K B).CollapsesTo (chainProduct K B') := by
  induction h with
  | refl _ => exact CollapsesTo.refl _
  | step hmin hstep _ ih =>
      exact CollapsesTo.trans (chainProduct_collapsesTo_of_minApexStep K hmin hstep) ih

/-- Vertex set `Fin (1 + m + (m + 1))` of the `2m`-triangle fan disk `fanDisk m` (`[0, 1]²`). -/
abbrev FanVertex (m : ℕ) := Fin (1 + m + (m + 1))

def fanCenter (m : ℕ) : FanVertex m := ⟨0, by omega⟩

def fanRay {m : ℕ} (j : Fin m) : FanVertex m := ⟨1 + j.1, by omega⟩

def fanDiv {m : ℕ} (k : Fin (m + 1)) : FanVertex m := ⟨1 + m + k.1, by omega⟩

/-- Downward closure of a finite collection of facet vertex sets. -/
def ofFacets {U : Type*} [DecidableEq U] (facets : Finset (Finset U)) :
    FiniteSimplicialComplex U where
  simplices := facets.biUnion (fun σ => σ.powerset.erase ∅)
  nonempty_of_mem h := by
    obtain ⟨_, _, h'⟩ := Finset.mem_biUnion.mp h
    exact Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp h').1
  down_closed {σ τ} hσ hτ_ne hτσ := by
    obtain ⟨γ, hγ, hσγ⟩ := Finset.mem_biUnion.mp hσ
    have hσ_sub : σ ⊆ γ := Finset.mem_powerset.mp (Finset.mem_erase.mp hσγ).2
    exact Finset.mem_biUnion.mpr ⟨γ, hγ,
      Finset.mem_erase.mpr ⟨hτ_ne.ne_empty, Finset.mem_powerset.mpr (hτσ.trans hσ_sub)⟩⟩

/-- For `m ≥ 1`, the `2m`-triangle fan triangulation of `[0, 1]²` around `fanCenter m`
(at `m = 1`, a `2`-triangle triangulated `2`-disk modeling `I²`; at `m = 0`, a degenerate
single `1`-simplex `{fanCenter 0, fanDiv 0}`). -/
def fanDisk (m : ℕ) : FiniteSimplicialComplex (FanVertex m) :=
  ofFacets (insert ({fanCenter m, fanDiv ⟨0, by omega⟩} : Finset (FanVertex m))
    ((Finset.univ : Finset (Fin m)).biUnion fun j =>
      {({fanCenter m, fanRay j, fanDiv j.castSucc} : Finset (FanVertex m)),
       ({fanCenter m, fanRay j, fanDiv j.succ} : Finset (FanVertex m))}))

/-- The `m`-ray star tree `S_m` embedded inside `FanVertex m` on `{0} ∪ {1 .. m}`. -/
def fanStarSubcomplex (m : ℕ) : FiniteSimplicialComplex (FanVertex m) :=
  ofFacets (insert ({fanCenter m} : Finset (FanVertex m))
    ((Finset.univ : Finset (Fin m)).image fun j =>
      ({fanCenter m, fanRay j} : Finset (FanVertex m))))

/-- **Fan-Disk to Star-Tree Minimum-Apex Collapse Theorem**: for every `m : ℕ`,
`fanDisk m` collapses simplicially onto `fanStarSubcomplex m` via minimum-apex steps
anchored at `fanCenter m = 0`. -/
theorem fanDisk_minApexCollapsesTo_starTree (m : ℕ) :
    MinApexCollapsesTo (fanDisk m) (fanStarSubcomplex m) := by
  classical
  let D := fanDisk m
  let S := fanStarSubcomplex m
  have hS_sub : S.simplices ⊆ D.simplices := by
    intro β hβ
    simp only [S, fanStarSubcomplex, ofFacets, Finset.mem_biUnion, Finset.mem_erase,
      Finset.mem_powerset, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hβ
    rcases hβ with ⟨γ, rfl | ⟨j, rfl⟩, hne, hsub⟩
    · refine Finset.mem_biUnion.mpr ⟨{fanCenter m, fanDiv ⟨0, by omega⟩},
        Finset.mem_insert_self _ _, Finset.mem_erase.mpr ⟨hne, Finset.mem_powerset.mpr ?_⟩⟩
      intro x hx
      rw [Finset.mem_singleton.mp (hsub hx)]
      exact Finset.mem_insert_self _ _
    · refine Finset.mem_biUnion.mpr ⟨{fanCenter m, fanRay j, fanDiv j.castSucc},
        Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, by simp⟩),
        Finset.mem_erase.mpr ⟨hne, Finset.mem_powerset.mpr ?_⟩⟩
      refine hsub.trans ?_
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl
      · left; rfl
      · right; left; rfl
  let Low : Finset (Finset (FanVertex m)) :=
    (D.simplices \ S.simplices).filter (fun τ => fanCenter m ∉ τ)
  have h_has_div : ∀ β, β ∈ D.simplices \ S.simplices ↔
      β ∈ D.simplices ∧ ∃ k : Fin (m + 1), fanDiv k ∈ β := by
    intro β
    rw [Finset.mem_sdiff]
    constructor
    · rintro ⟨hβD, hβ_notS⟩
      refine ⟨hβD, ?_⟩
      by_contra hno_div
      apply hβ_notS
      obtain ⟨γ, hγ, hβγ⟩ := Finset.mem_biUnion.mp hβD
      have hne : β ≠ ∅ := (Finset.mem_erase.mp hβγ).1
      have hsub : β ⊆ γ := Finset.mem_powerset.mp (Finset.mem_erase.mp hβγ).2
      rcases Finset.mem_insert.mp hγ with rfl | hγ_rest
      · have hsub' : β ⊆ {fanCenter m} := by
          intro x hx
          rcases Finset.mem_insert.mp (hsub hx) with rfl | hx'
          · exact Finset.mem_singleton_self _
          · rw [Finset.mem_singleton] at hx'
            exfalso; exact hno_div ⟨⟨0, by omega⟩, hx' ▸ hx⟩
        exact Finset.mem_biUnion.mpr ⟨{fanCenter m}, Finset.mem_insert_self _ _,
          Finset.mem_erase.mpr ⟨hne, Finset.mem_powerset.mpr hsub'⟩⟩
      · obtain ⟨j, _, hγj⟩ := Finset.mem_biUnion.mp hγ_rest
        rcases Finset.mem_insert.mp hγj with rfl | hγj'
        · have hsub' : β ⊆ {fanCenter m, fanRay j} := by
            intro x hx
            have hx_in := hsub hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx_in ⊢
            rcases hx_in with rfl | rfl | hdiv
            · left; rfl
            · right; rfl
            · exfalso; exact hno_div ⟨j.castSucc, hdiv ▸ hx⟩
          exact Finset.mem_biUnion.mpr ⟨{fanCenter m, fanRay j},
            Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j)),
            Finset.mem_erase.mpr ⟨hne, Finset.mem_powerset.mpr hsub'⟩⟩
        · rw [Finset.mem_singleton] at hγj'
          subst hγj'
          have hsub' : β ⊆ {fanCenter m, fanRay j} := by
            intro x hx
            have hx_in := hsub hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx_in ⊢
            rcases hx_in with rfl | rfl | hdiv
            · left; rfl
            · right; rfl
            · exfalso; exact hno_div ⟨j.succ, hdiv ▸ hx⟩
          exact Finset.mem_biUnion.mpr ⟨{fanCenter m, fanRay j},
            Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j)),
            Finset.mem_erase.mpr ⟨hne, Finset.mem_powerset.mpr hsub'⟩⟩
    · rintro ⟨hβD, k, hk⟩
      refine ⟨hβD, ?_⟩
      intro hβS
      simp only [S, fanStarSubcomplex, ofFacets, Finset.mem_biUnion, Finset.mem_erase,
        Finset.mem_powerset, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hβS
      rcases hβS with ⟨γ, rfl | ⟨j, rfl⟩, _, hsub⟩
      · have := Finset.mem_singleton.mp (hsub hk)
        simp [fanDiv, fanCenter] at this
      · rcases Finset.mem_insert.mp (hsub hk) with h1 | h2
        · simp [fanDiv, fanCenter] at h1
        · have h2' := Finset.mem_singleton.mp h2
          simp [fanDiv, fanRay] at h2'
          omega
  have h_insert_center_D : ∀ τ ∈ Low, insert (fanCenter m) τ ∈ D.simplices := by
    intro τ hτ
    have hτD : τ ∈ D.simplices := (Finset.mem_sdiff.mp (Finset.mem_of_mem_filter _ hτ)).1
    simp only [D, fanDisk, ofFacets, Finset.mem_biUnion, Finset.mem_erase,
      Finset.mem_powerset] at hτD ⊢
    rcases hτD with ⟨γ, hγ, _, hsub⟩
    have hc_in_γ : fanCenter m ∈ γ := by
      rcases Finset.mem_insert.mp hγ with rfl | hγ_rest
      · exact Finset.mem_insert_self _ _
      · obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hγ_rest
        rcases Finset.mem_insert.mp hj with rfl | hj'
        · exact Finset.mem_insert_self _ _
        · rw [Finset.mem_singleton] at hj'; rw [hj']; exact Finset.mem_insert_self _ _
    exact ⟨γ, hγ, (Finset.insert_nonempty _ _).ne_empty, Finset.insert_subset hc_in_γ hsub⟩
  suffices hgen : ∀ (n : ℕ) (L : Finset (Finset (FanVertex m)))
      (B : FiniteSimplicialComplex (FanVertex m)),
      S.simplices ⊆ B.simplices →
      B.simplices ⊆ D.simplices →
      (∀ τ ∈ L, fanCenter m ∉ τ) →
      (∀ η, η ∈ B.simplices \ S.simplices ↔
        η ∈ L ∨ (∃ τ ∈ L, η = insert (fanCenter m) τ)) →
      L.card = n →
      MinApexCollapsesTo B S by
    refine hgen Low.card Low D hS_sub (Finset.Subset.refl _)
      (fun τ hτ => (Finset.mem_filter.mp hτ).2) ?_ rfl
    intro η
    constructor
    · intro hη
      by_cases hc : fanCenter m ∈ η
      · right
        let τ := η.erase (fanCenter m)
        obtain ⟨hηD, k, hk⟩ := (h_has_div η).mp hη
        have hk_ne : fanDiv k ≠ fanCenter m := by simp [fanDiv, fanCenter]
        have hk_τ : fanDiv k ∈ τ := Finset.mem_erase.mpr ⟨hk_ne, hk⟩
        have hτD : τ ∈ D.simplices := D.down_closed hηD ⟨fanDiv k, hk_τ⟩ (Finset.erase_subset _ _)
        have hτ_diff : τ ∈ D.simplices \ S.simplices := (h_has_div τ).mpr ⟨hτD, k, hk_τ⟩
        exact ⟨τ, Finset.mem_filter.mpr ⟨hτ_diff, Finset.notMem_erase _ _⟩,
          (Finset.insert_erase hc).symm⟩
      · left; exact Finset.mem_filter.mpr ⟨hη, hc⟩
    · rintro (hL | ⟨τ, hL, rfl⟩)
      · exact (Finset.mem_filter.mp hL).1
      · obtain ⟨_, k, hk⟩ := (h_has_div τ).mp (Finset.mem_filter.mp hL).1
        exact (h_has_div _).mpr ⟨h_insert_center_D τ hL, k, Finset.mem_insert_of_mem hk⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro L B hSB hBD hL_no_c hpart hcard_eq
    by_cases hL_ne : L.Nonempty
    · obtain ⟨τ_m, hτ_m_L, hτ_m_max⟩ := L.exists_max_image Finset.card hL_ne
      let σ_m := insert (fanCenter m) τ_m
      have hτ_not_c : fanCenter m ∉ τ_m := hL_no_c τ_m hτ_m_L
      have hτ_B : τ_m ∈ B.simplices :=
        (Finset.mem_sdiff.mp ((hpart τ_m).mpr (Or.inl hτ_m_L))).1
      have hσ_B : σ_m ∈ B.simplices :=
        (Finset.mem_sdiff.mp ((hpart σ_m).mpr (Or.inr ⟨τ_m, hτ_m_L, rfl⟩))).1
      have hmin : ∀ w ∈ τ_m, fanCenter m < w := by
        intro w hw
        have hw_ne : w ≠ fanCenter m := fun h => hτ_not_c (h ▸ hw)
        exact Fin.pos_iff_ne_zero.mpr hw_ne
      have hfree : B.IsFreeFacePair τ_m σ_m := by
        refine ⟨hτ_B, hσ_B, Finset.subset_insert _ _,
          Finset.card_insert_of_notMem hτ_not_c, ?_⟩
        intro μ hμB hsub_μ
        obtain ⟨_, k, hk⟩ := (h_has_div τ_m).mp
          (Finset.mem_sdiff.mpr ⟨hBD hτ_B,
            (Finset.mem_sdiff.mp ((hpart τ_m).mpr (Or.inl hτ_m_L))).2⟩)
        have hμ_diff_D : μ ∈ D.simplices \ S.simplices :=
          (h_has_div μ).mpr ⟨hBD hμB, k, hsub_μ hk⟩
        have hμ_diff_B : μ ∈ B.simplices \ S.simplices :=
          Finset.mem_sdiff.mpr ⟨hμB, (Finset.mem_sdiff.mp hμ_diff_D).2⟩
        rcases (hpart μ).mp hμ_diff_B with hμL | ⟨τ', hτ'L, rfl⟩
        · left
          exact (Finset.eq_of_subset_of_card_le hsub_μ (hτ_m_max μ hμL)).symm
        · right
          have hsub' : τ_m ⊆ τ' := by
            intro x hx
            rcases Finset.mem_insert.mp (hsub_μ hx) with rfl | hx'
            · exact (hτ_not_c hx).elim
            · exact hx'
          have hEq : τ_m = τ' :=
            Finset.eq_of_subset_of_card_le hsub' (hτ_m_max τ' hτ'L)
          dsimp [σ_m]; rw [hEq]
      let B' := B.eraseFreeFaceComplex hfree
      let L' := L.erase τ_m
      refine MinApexCollapsesTo.step hmin (B.elementaryCollapse_eraseFreeFaceComplex hfree) ?_
      refine ih L'.card (by rw [← hcard_eq]; exact Finset.card_erase_lt_of_mem hτ_m_L)
        L' B' ?_ ?_ ?_ ?_ rfl
      · intro η hηS
        change η ∈ (B.simplices.erase σ_m).erase τ_m
        rw [Finset.mem_erase, Finset.mem_erase]
        have hτ_not_S := (Finset.mem_sdiff.mp ((hpart τ_m).mpr (Or.inl hτ_m_L))).2
        have hσ_not_S := (Finset.mem_sdiff.mp ((hpart σ_m).mpr (Or.inr ⟨τ_m, hτ_m_L, rfl⟩))).2
        exact ⟨fun h => hτ_not_S (h ▸ hηS), fun h => hσ_not_S (h ▸ hηS), hSB hηS⟩
      · exact (simplices_subset_of_elementaryCollapse
          (B.elementaryCollapse_eraseFreeFaceComplex hfree)).trans hBD
      · intro τ hτ'; exact hL_no_c τ (Finset.mem_of_mem_erase hτ')
      · intro η
        constructor
        · intro hη'
          have hη_er : η ∈ (B.simplices.erase σ_m).erase τ_m := (Finset.mem_sdiff.mp hη').1
          have hne_τ : η ≠ τ_m := (Finset.mem_erase.mp hη_er).1
          have hne_σ : η ≠ σ_m := (Finset.mem_erase.mp (Finset.mem_erase.mp hη_er).2).1
          have hηB : η ∈ B.simplices := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hη_er)
          rcases (hpart η).mp (Finset.mem_sdiff.mpr ⟨hηB, (Finset.mem_sdiff.mp hη').2⟩) with
            hL | ⟨τ', hτ'L, rfl⟩
          · exact Or.inl (Finset.mem_erase.mpr ⟨hne_τ, hL⟩)
          · refine Or.inr ⟨τ', Finset.mem_erase.mpr ⟨?_, hτ'L⟩, rfl⟩
            intro hEq; subst hEq; exact hne_σ rfl
        · rintro (hL' | ⟨τ', hL', rfl⟩)
          · have hne_τ : η ≠ τ_m := (Finset.mem_erase.mp hL').1
            have hL : η ∈ L := (Finset.mem_erase.mp hL').2
            have hdiff := (hpart η).mpr (Or.inl hL)
            refine Finset.mem_sdiff.mpr ⟨?_, (Finset.mem_sdiff.mp hdiff).2⟩
            change η ∈ (B.simplices.erase σ_m).erase τ_m
            rw [Finset.mem_erase, Finset.mem_erase]
            refine ⟨hne_τ, ?_, (Finset.mem_sdiff.mp hdiff).1⟩
            intro hEq
            exact hL_no_c η hL (hEq ▸ Finset.mem_insert_self _ _)
          · have hne_τ' : τ' ≠ τ_m := (Finset.mem_erase.mp hL').1
            have hL : τ' ∈ L := (Finset.mem_erase.mp hL').2
            have hdiff := (hpart _).mpr (Or.inr ⟨τ', hL, rfl⟩)
            refine Finset.mem_sdiff.mpr ⟨?_, (Finset.mem_sdiff.mp hdiff).2⟩
            change insert (fanCenter m) τ' ∈ (B.simplices.erase σ_m).erase τ_m
            rw [Finset.mem_erase, Finset.mem_erase]
            refine ⟨?_, ?_, (Finset.mem_sdiff.mp hdiff).1⟩
            · intro hEq
              exact hτ_not_c (hEq ▸ Finset.mem_insert_self _ _)
            · intro hEq
              have her₁ : (insert (fanCenter m) τ').erase (fanCenter m) = τ' :=
                Finset.erase_insert (hL_no_c τ' hL)
              have her₂ : σ_m.erase (fanCenter m) = τ_m := Finset.erase_insert hτ_not_c
              apply hne_τ'
              rw [← her₁, ← her₂, hEq]
    · have hL_empty : L = ∅ := Finset.not_nonempty_iff_eq_empty.mp hL_ne
      have hDiff_empty : B.simplices \ S.simplices = ∅ := by
        ext η
        simp only [Finset.notMem_empty, iff_false]
        intro hη
        rcases (hpart η).mp hη with h1 | ⟨τ, h2, _⟩
        · rw [hL_empty] at h1; exact Finset.notMem_empty η h1
        · rw [hL_empty] at h2; exact Finset.notMem_empty τ h2
      have hEq_s : B.simplices = S.simplices :=
        Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hDiff_empty) hSB
      have hEq : B = S := by
        rcases B with ⟨bs, _, _⟩
        dsimp at hEq_s
        have hS_eta : S = ⟨S.simplices, S.nonempty_of_mem, S.down_closed⟩ := rfl
        rw [hS_eta]
        congr
      rw [hEq]
      exact MinApexCollapsesTo.refl S

/-- **Uniform `r = 2` Product Collapse `K × I² ↘ K × S_m` (`chainProduct K (fanDisk m)`)**:
for every finite simplicial complex `K` on a linearly ordered vertex set and every `m : ℕ`,
`chainProduct K (fanDisk m)` collapses simplicially onto `chainProduct K (fanStarSubcomplex m)`. -/
theorem chainProduct_fanDisk_collapsesTo_starTree
    {V : Type*} [LinearOrder V] (K : FiniteSimplicialComplex V) (m : ℕ) :
    (chainProduct K (fanDisk m)).CollapsesTo (chainProduct K (fanStarSubcomplex m)) :=
  chainProduct_collapsesTo_of_minApexCollapsesTo K (fanDisk_minApexCollapsesTo_starTree m)

end ChainProductAndFanDisk

end FiniteSimplicialComplex

end TruthMines.ZeemanCollapsibilityConjecture
