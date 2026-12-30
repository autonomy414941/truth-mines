module

public import TruthMines.Results.GaleExterior.Statement

/-! The smallest exterior index, including the zero threshold. -/

public section

namespace TruthMines.Results.GaleExterior

open Finset Module exteriorPower

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
  [LinearOrder ι] [Fintype ι] {d h c : ℕ}

omit [Fintype ι] in
lemma mem_cut (b : Basis ι K V) (B : Finset ι) (x : ⋀[K]^d V) :
    x ∈ cut b B d c ↔ ∀ I : Set.powersetCard ι d,
      #(B ∩ I.val) < c → (b.exteriorPower d).repr x I = 0 :=
  Iff.rfl

omit [Fintype ι] in
lemma basis_mem_cut (b : Basis ι K V) (B : Finset ι) (I : Set.powersetCard ι d) :
    b.exteriorPower d I ∈ cut b B d c ↔ c ≤ #(B ∩ I.val) := by
  rw [mem_cut]
  constructor
  · intro hI
    by_contra! h
    simpa using hI I h
  · intro hi J hJ
    have hne : I ≠ J := by
      rintro rfl
      omega
    simp [hne]

lemma exact_min (B : Finset ι) (e : d + h = Fintype.card ι) :
    ∃ I : Set.powersetCard ι d, #(B ∩ I.val) = #B - h := by
  have he : ∃ L : Finset ι, #L = h ∧ #(B ∩ L) = min #B h := by
    rcases le_total #B h with hl | hl
    · obtain ⟨L, hL, hcard⟩ := exists_superset_card_eq hl (by omega)
      exact ⟨L, hcard, by rw [inter_eq_left.mpr hL, min_eq_left hl]⟩
    · obtain ⟨L, _, hL, hcard⟩ := exists_subsuperset_card_eq
        (empty_subset B) (by simp) hl
      exact ⟨L, hcard, by rw [inter_eq_right.mpr hL, hcard, min_eq_right hl]⟩
  obtain ⟨L,hL,hint⟩ := he
  have hc : #(Lᶜ) = d := by rw [card_compl]; omega
  refine ⟨⟨Lᶜ, hc⟩, ?_⟩
  have hs := card_inter_add_card_sdiff B L
  rw [sdiff_eq_inter_compl] at hs
  change #(B ∩ Lᶜ) = #B - h
  omega

lemma cut_eq_top (b : Basis ι K V) (B : Finset ι)
    (e : d + h = Fintype.card ι) :
    cut b B d c = ⊤ ↔ c ≤ #B - h := by
  rw [Submodule.eq_top_iff']
  constructor
  · intro hall
    obtain ⟨I, hI⟩ := exact_min B e
    rw [← hI, ← basis_mem_cut b]
    exact hall _
  · intro hc x
    rw [mem_cut]
    intro I hI
    have hs := card_inter_add_card_union B I.val
    have hu := card_le_univ (B ∪ I.val)
    have hcard : #I.val = d := I.property
    omega

end TruthMines.Results.GaleExterior
