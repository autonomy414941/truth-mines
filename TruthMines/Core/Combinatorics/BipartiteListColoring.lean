module

public import TruthMines.Core.LinearAlgebra.RegularMatrixDecomposition
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card

/-!
# König's Line-Coloring Theorem and Galvin's List-Edge-Coloring Theorem for Bipartite Multigraphs

Self-contained proofs for arbitrary finite bipartite multigraphs `(E, src : E → A, dst : E → B)`
(allowing parallel edges):
* `konig_bipartite_edge_coloring`: every bipartite multigraph of maximum degree at most `D` admits
  a proper `Fin D`-edge-coloring (proved by padding multiplicity matrices to `D`-regularity and
  extracting `D` bijections via Hall's marriage theorem).
* `exists_stable_matching`: Gale–Shapley stable matching on parallel-edge contract subsets `U ⊆ E`
  with respect to opposite endpoint rank orders induced by a proper `D`-edge-coloring.
* `galvin_bipartite_list_edge_coloring`: Galvin's 1995 list-chromatic index theorem — every
  bipartite multigraph of maximum degree at most `D` is properly edge-colorable from any edge-list
  assignment of size at least `D`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.Combinatorics.BipartiteListColoring

open Finset

section Konig

/-- Padding a nonnegative integer matrix `M₀ : Fin N → Fin N → ℕ` with row and column sums at most
`D` to a `D`-regular matrix `M ≥ M₀`. -/
private lemma exists_regular_matrix_ge {N D : ℕ} (M₀ : Fin N → Fin N → ℕ)
    (hrow₀ : ∀ i : Fin N, ∑ j : Fin N, M₀ i j ≤ D)
    (hcol₀ : ∀ j : Fin N, ∑ i : Fin N, M₀ i j ≤ D) :
    ∃ M : Fin N → Fin N → ℕ,
      (∀ i j : Fin N, M₀ i j ≤ M i j) ∧
      (∀ i : Fin N, ∑ j : Fin N, M i j = D) ∧
      (∀ j : Fin N, ∑ i : Fin N, M i j = D) := by
  have step : ∀ (rem : ℕ) (M : Fin N → Fin N → ℕ),
      N * D - ∑ i : Fin N, ∑ j : Fin N, M i j = rem →
      (∀ i j : Fin N, M₀ i j ≤ M i j) →
      (∀ i : Fin N, ∑ j : Fin N, M i j ≤ D) →
      (∀ j : Fin N, ∑ i : Fin N, M i j ≤ D) →
      ∃ M' : Fin N → Fin N → ℕ,
        (∀ i j : Fin N, M₀ i j ≤ M' i j) ∧
        (∀ i : Fin N, ∑ j : Fin N, M' i j = D) ∧
        (∀ j : Fin N, ∑ i : Fin N, M' i j = D) := by
    intro rem
    induction rem with
    | zero =>
      intro M hrem hge hrow hcol
      have htot_le : ∑ i : Fin N, ∑ j : Fin N, M i j ≤ N * D := by
        calc ∑ i : Fin N, ∑ j : Fin N, M i j ≤ ∑ _i : Fin N, D :=
              Finset.sum_le_sum fun i _ => hrow i
          _ = N * D := by simp
      have htot_eq : ∑ i : Fin N, ∑ j : Fin N, M i j = N * D := by omega
      have hrow_eq : ∀ i : Fin N, ∑ j : Fin N, M i j = D := by
        intro i₀
        by_contra hne
        have hlt : ∑ j : Fin N, M i₀ j < D := lt_of_le_of_ne (hrow i₀) hne
        have hsum_lt : ∑ i : Fin N, ∑ j : Fin N, M i j < ∑ _i : Fin N, D :=
          Finset.sum_lt_sum (fun i _ => hrow i) ⟨i₀, Finset.mem_univ i₀, hlt⟩
        have hconst : ∑ _i : Fin N, D = N * D := by simp
        rw [hconst] at hsum_lt
        omega
      have htot_col : ∑ j : Fin N, ∑ i : Fin N, M i j = N * D := by
        rw [Finset.sum_comm, htot_eq]
      have hcol_eq : ∀ j : Fin N, ∑ i : Fin N, M i j = D := by
        intro j₀
        by_contra hne
        have hlt : ∑ i : Fin N, M i j₀ < D := lt_of_le_of_ne (hcol j₀) hne
        have hsum_lt : ∑ j : Fin N, ∑ i : Fin N, M i j < ∑ _j : Fin N, D :=
          Finset.sum_lt_sum (fun j _ => hcol j) ⟨j₀, Finset.mem_univ j₀, hlt⟩
        have hconst : ∑ _j : Fin N, D = N * D := by simp
        rw [hconst] at hsum_lt
        omega
      exact ⟨M, hge, hrow_eq, hcol_eq⟩
    | succ k ih =>
      intro M hrem hge hrow hcol
      have htot_lt : ∑ i : Fin N, ∑ j : Fin N, M i j < N * D := by omega
      have hex_row : ∃ i₀ : Fin N, ∑ j : Fin N, M i₀ j < D := by
        by_contra h
        push Not at h
        have hge_tot : N * D ≤ ∑ i : Fin N, ∑ j : Fin N, M i j := by
          calc N * D = ∑ _i : Fin N, D := by simp
            _ ≤ ∑ i : Fin N, ∑ j : Fin N, M i j := Finset.sum_le_sum fun i _ => h i
        omega
      have hex_col : ∃ j₀ : Fin N, ∑ i : Fin N, M i j₀ < D := by
        by_contra h
        push Not at h
        have hge_tot : N * D ≤ ∑ i : Fin N, ∑ j : Fin N, M i j := by
          rw [Finset.sum_comm]
          calc N * D = ∑ _j : Fin N, D := by simp
            _ ≤ ∑ j : Fin N, ∑ i : Fin N, M i j := Finset.sum_le_sum fun j _ => h j
        omega
      obtain ⟨i₀, hi₀⟩ := hex_row
      obtain ⟨j₀, hj₀⟩ := hex_col
      let M₁ : Fin N → Fin N → ℕ := fun i j =>
        if i = i₀ ∧ j = j₀ then M i j + 1 else M i j
      have hrow_sum : ∀ i : Fin N,
          ∑ j : Fin N, M₁ i j = (∑ j : Fin N, M i j) + if i = i₀ then 1 else 0 := by
        intro i
        by_cases hi : i = i₀
        · subst hi
          simp only [ ↓reduceIte, M₁, true_and]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
          conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
          have heq : ∑ x ∈ Finset.univ.erase j₀, (if x = j₀ then M i x + 1 else M i x) =
              ∑ x ∈ Finset.univ.erase j₀, M i x := by
            refine Finset.sum_congr rfl fun x hx => ?_
            have hne : x ≠ j₀ := (Finset.mem_erase.mp hx).1
            simp [hne]
          simp only [↓reduceIte, heq]
          omega
        · simp [M₁, hi]
      have hcol_sum : ∀ j : Fin N,
          ∑ i : Fin N, M₁ i j = (∑ i : Fin N, M i j) + if j = j₀ then 1 else 0 := by
        intro j
        by_cases hj : j = j₀
        · subst hj
          simp only [↓reduceIte, M₁, and_true]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
          conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
          have heq : ∑ x ∈ Finset.univ.erase i₀, (if x = i₀ then M x j + 1 else M x j) =
              ∑ x ∈ Finset.univ.erase i₀, M x j := by
            refine Finset.sum_congr rfl fun x hx => ?_
            have hne : x ≠ i₀ := (Finset.mem_erase.mp hx).1
            simp [hne]
          simp only [↓reduceIte, heq]
          omega
        · simp [M₁, hj]
      have htot₁ : ∑ i : Fin N, ∑ j : Fin N, M₁ i j = (∑ i : Fin N, ∑ j : Fin N, M i j) + 1 := by
        simp_rw [hrow_sum]
        rw [Finset.sum_add_distrib]
        simp
      have hrem₁ : N * D - ∑ i : Fin N, ∑ j : Fin N, M₁ i j = k := by omega
      have hge₁ : ∀ i j : Fin N, M₀ i j ≤ M₁ i j := by
        intro i j
        dsimp [M₁]
        split_ifs <;> [exact le_trans (hge i j) (Nat.le_succ _); exact hge i j]
      have hrow₁ : ∀ i : Fin N, ∑ j : Fin N, M₁ i j ≤ D := by
        intro i
        rw [hrow_sum]
        split_ifs with hi
        · subst hi; omega
        · exact le_trans (by omega) (hrow i)
      have hcol₁ : ∀ j : Fin N, ∑ i : Fin N, M₁ i j ≤ D := by
        intro j
        rw [hcol_sum]
        split_ifs with hj
        · subst hj; omega
        · exact le_trans (by omega) (hcol j)
      exact ih M₁ hrem₁ hge₁ hrow₁ hcol₁
  exact step (N * D - ∑ i : Fin N, ∑ j : Fin N, M₀ i j) M₀ rfl (fun _ _ => le_rfl) hrow₀ hcol₀

/-- **König's Line-Coloring Theorem** for finite bipartite multigraphs: any bipartite multigraph
`(E, src : E → A, dst : E → B)` of maximum degree at most `D` admits a proper `Fin D`-edge-coloring. -/
theorem konig_bipartite_edge_coloring {E A B : Type*} [Fintype E] [DecidableEq E]
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (src : E → A) (dst : E → B) (D : ℕ)
    (hdegL : ∀ a : A, (Finset.univ.filter (fun e : E => src e = a)).card ≤ D)
    (hdegR : ∀ b : B, (Finset.univ.filter (fun e : E => dst e = b)).card ≤ D) :
    ∃ rank : E → Fin D,
      ∀ ⦃e₁ e₂ : E⦄, e₁ ≠ e₂ →
        (src e₁ = src e₂ → rank e₁ ≠ rank e₂) ∧
        (dst e₁ = dst e₂ → rank e₁ ≠ rank e₂) := by
  classical
  let N : ℕ := max (Fintype.card A) (Fintype.card B)
  let eqA : A ≃ Fin (Fintype.card A) := Fintype.equivFin A
  let eqB : B ≃ Fin (Fintype.card B) := Fintype.equivFin B
  let embA : A → Fin N := fun a => Fin.castLE (le_max_left _ _) (eqA a)
  let embB : B → Fin N := fun b => Fin.castLE (le_max_right _ _) (eqB b)
  have hembA_inj : Function.Injective embA :=
    (Fin.castLE_injective _).comp eqA.injective
  have hembB_inj : Function.Injective embB :=
    (Fin.castLE_injective _).comp eqB.injective
  let fiber : Fin N → Fin N → Finset E := fun i j =>
    Finset.univ.filter (fun e : E => embA (src e) = i ∧ embB (dst e) = j)
  let M₀ : Fin N → Fin N → ℕ := fun i j => (fiber i j).card
  have hrow₀ : ∀ i : Fin N, ∑ j : Fin N, M₀ i j ≤ D := by
    intro i
    by_cases hex : ∃ a : A, embA a = i
    · obtain ⟨a, rfl⟩ := hex
      have hpart : ∑ j : Fin N, (fiber (embA a) j).card =
          (Finset.univ.filter (fun e : E => src e = a)).card := by
        rw [← Finset.card_biUnion]
        · congr 1
          ext e
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, fiber, Finset.mem_filter,
            hembA_inj.eq_iff]
          exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨embB (dst e), h, rfl⟩⟩
        · intro j₁ _ j₂ _ hne
          dsimp [Function.onFun]
          rw [Finset.disjoint_left]
          intro e h₁ h₂
          exact hne ((Finset.mem_filter.mp h₁).2.2.symm.trans (Finset.mem_filter.mp h₂).2.2)
      dsimp [M₀]
      rw [hpart]
      exact hdegL a
    · push Not at hex
      have hzero : ∀ j : Fin N, M₀ i j = 0 := by
        intro j
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro e _ h
        exact hex (src e) h.1
      simp [hzero]
  have hcol₀ : ∀ j : Fin N, ∑ i : Fin N, M₀ i j ≤ D := by
    intro j
    by_cases hex : ∃ b : B, embB b = j
    · obtain ⟨b, rfl⟩ := hex
      have hpart : ∑ i : Fin N, (fiber i (embB b)).card =
          (Finset.univ.filter (fun e : E => dst e = b)).card := by
        rw [← Finset.card_biUnion]
        · congr 1
          ext e
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, fiber, Finset.mem_filter,
            hembB_inj.eq_iff]
          exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨embA (src e), rfl, h⟩⟩
        · intro i₁ _ i₂ _ hne
          dsimp [Function.onFun]
          rw [Finset.disjoint_left]
          intro e h₁ h₂
          exact hne ((Finset.mem_filter.mp h₁).2.1.symm.trans (Finset.mem_filter.mp h₂).2.1)
      dsimp [M₀]
      rw [hpart]
      exact hdegR b
    · push Not at hex
      have hzero : ∀ i : Fin N, M₀ i j = 0 := by
        intro i
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro e _ h
        exact hex (dst e) h.2
      simp [hzero]
  obtain ⟨M, hMge, hMrow, hMcol⟩ := exists_regular_matrix_ge M₀ hrow₀ hcol₀
  obtain ⟨σ, hσ_cnt⟩ := LinearAlgebra.koenig_regular_decomp D rfl M hMrow hMcol
  let colorsAt : Fin N → Fin N → Finset (Fin D) := fun i j =>
    Finset.univ.filter (fun c : Fin D => σ c i = j)
  have hcard_le : ∀ i j : Fin N,
      Fintype.card { e // e ∈ fiber i j } ≤ Fintype.card { c // c ∈ colorsAt i j } := by
    intro i j
    rw [Fintype.card_coe, Fintype.card_coe]
    calc (fiber i j).card = M₀ i j := rfl
      _ ≤ M i j := hMge i j
      _ = (colorsAt i j).card := (hσ_cnt i j).symm
  have hex_inj : ∀ i j : Fin N,
      ∃ f : { e // e ∈ fiber i j } → { c // c ∈ colorsAt i j }, Function.Injective f :=
    fun i j => (Function.Embedding.nonempty_of_card_le (hcard_le i j)).elim
      fun f => ⟨f, f.injective⟩
  rcases isEmpty_or_nonempty E with hE | hNE
  · exact ⟨fun e => (IsEmpty.false e).elim, fun e₁ => (IsEmpty.false e₁).elim⟩
  have hDpos : 0 < D := by
    let e₀ : E := Classical.arbitrary E
    have hpos : 0 < (Finset.univ.filter (fun e : E => src e = src e₀)).card :=
      Finset.card_pos.mpr ⟨e₀, Finset.mem_filter.mpr ⟨Finset.mem_univ e₀, rfl⟩⟩
    exact lt_of_lt_of_le hpos (hdegL (src e₀))
  let φ : Fin N → Fin N → E → Fin D := fun i j e =>
    if hm : e ∈ fiber i j then (Classical.choose (hex_inj i j) ⟨e, hm⟩).1 else ⟨0, hDpos⟩
  have hφ_mem : ∀ (i j : Fin N) {e : E}, e ∈ fiber i j → σ (φ i j e) i = j := by
    intro i j e hm
    have hspec : (Classical.choose (hex_inj i j) ⟨e, hm⟩).1 ∈ colorsAt i j :=
      (Classical.choose (hex_inj i j) ⟨e, hm⟩).2
    simp only [φ, hm, ↓reduceDIte]
    exact (Finset.mem_filter.mp hspec).2
  have hφ_inj : ∀ (i j : Fin N) {e₁ e₂ : E},
      e₁ ∈ fiber i j → e₂ ∈ fiber i j → φ i j e₁ = φ i j e₂ → e₁ = e₂ := by
    intro i j e₁ e₂ hm₁ hm₂ hEq
    have hinj := Classical.choose_spec (hex_inj i j)
    have hsub : Classical.choose (hex_inj i j) ⟨e₁, hm₁⟩ =
        Classical.choose (hex_inj i j) ⟨e₂, hm₂⟩ := by
      apply Subtype.ext
      simpa only [φ, hm₁, hm₂, ↓reduceDIte] using hEq
    exact congrArg Subtype.val (hinj hsub)
  have hmem_fiber : ∀ e : E, e ∈ fiber (embA (src e)) (embB (dst e)) :=
    fun e => Finset.mem_filter.mpr ⟨Finset.mem_univ e, rfl, rfl⟩
  let rank : E → Fin D := fun e => φ (embA (src e)) (embB (dst e)) e
  have hrank_eq : ∀ e : E, σ (rank e) (embA (src e)) = embB (dst e) :=
    fun e => hφ_mem _ _ (hmem_fiber e)
  refine ⟨rank, ?_⟩
  intro e₁ e₂ hne
  constructor
  · intro hsrc hEq
    have hdst : embB (dst e₁) = embB (dst e₂) := by
      rw [← hrank_eq e₁, ← hrank_eq e₂, hsrc, hEq]
    have hm₁ : e₁ ∈ fiber (embA (src e₁)) (embB (dst e₁)) := hmem_fiber e₁
    have hm₂ : e₂ ∈ fiber (embA (src e₁)) (embB (dst e₁)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ e₂, by rw [hsrc], hdst.symm⟩
    have hr₂ : rank e₂ = φ (embA (src e₁)) (embB (dst e₁)) e₂ := by
      dsimp [rank]; rw [hsrc, hdst]
    exact hne (hφ_inj _ _ hm₁ hm₂ (hEq.trans hr₂))
  · intro hdst hEq
    have hσ_eq : σ (rank e₁) (embA (src e₁)) = σ (rank e₁) (embA (src e₂)) := by
      rw [hrank_eq e₁, hdst, ← hrank_eq e₂, hEq]
    have hsrc : embA (src e₁) = embA (src e₂) := (σ (rank e₁)).injective hσ_eq
    have hm₁ : e₁ ∈ fiber (embA (src e₁)) (embB (dst e₁)) := hmem_fiber e₁
    have hm₂ : e₂ ∈ fiber (embA (src e₁)) (embB (dst e₁)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ e₂, hsrc.symm, by rw [hdst]⟩
    have hr₂ : rank e₂ = φ (embA (src e₁)) (embB (dst e₁)) e₂ := by
      dsimp [rank]; rw [hsrc, hdst]
    exact hne (hφ_inj _ _ hm₁ hm₂ (hEq.trans hr₂))

end Konig

section GaleShapleyAndGalvin

/-- Gale–Shapley stable matching on a contract subset `U ⊆ E` under opposite endpoint rank
preferences (left endpoints prefer smaller `rank`, right endpoints prefer larger `rank`), where
`rank` is proper at both endpoints. -/
lemma exists_stable_matching {E A B : Type*} [DecidableEq E] [DecidableEq A] [DecidableEq B]
    {D : ℕ} (src : E → A) (dst : E → B) (rank : E → Fin D)
    (hrank : ∀ ⦃e₁ e₂ : E⦄, e₁ ≠ e₂ →
      (src e₁ = src e₂ → rank e₁ ≠ rank e₂) ∧
      (dst e₁ = dst e₂ → rank e₁ ≠ rank e₂))
    (U : Finset E) :
    ∃ M : Finset E,
      M ⊆ U ∧
      (∀ ⦃e₁ e₂ : E⦄, e₁ ∈ M → e₂ ∈ M → e₁ ≠ e₂ → src e₁ ≠ src e₂ ∧ dst e₁ ≠ dst e₂) ∧
      (∀ e ∈ U \ M,
        (∃ e' ∈ M, src e' = src e ∧ rank e' < rank e) ∨
        (∃ e' ∈ M, dst e' = dst e ∧ rank e < rank e')) := by
  let propSet : Finset E → Finset E := fun P =>
    P.filter (fun e => ∀ e' ∈ P, src e' = src e → rank e ≤ rank e')
  let keepProp : Finset E → Finset E := fun P =>
    (propSet P).filter (fun e => ∀ e' ∈ propSet P, dst e' = dst e → rank e' ≤ rank e)
  have hprop_src_inj : ∀ (P : Finset E) ⦃e₁ e₂ : E⦄,
      e₁ ∈ propSet P → e₂ ∈ propSet P → src e₁ = src e₂ → e₁ = e₂ := by
    intro P e₁ e₂ h₁ h₂ hsrc
    by_contra hne
    rcases Finset.mem_filter.mp h₁ with ⟨he₁P, hmin₁⟩
    rcases Finset.mem_filter.mp h₂ with ⟨he₂P, hmin₂⟩
    have hle₁ : rank e₁ ≤ rank e₂ := hmin₁ e₂ he₂P hsrc.symm
    have hle₂ : rank e₂ ≤ rank e₁ := hmin₂ e₁ he₁P hsrc
    exact (hrank hne).1 hsrc (le_antisymm hle₁ hle₂)
  have hkeep_dst_inj : ∀ (P : Finset E) ⦃e₁ e₂ : E⦄,
      e₁ ∈ keepProp P → e₂ ∈ keepProp P → dst e₁ = dst e₂ → e₁ = e₂ := by
    intro P e₁ e₂ h₁ h₂ hdst
    by_contra hne
    rcases Finset.mem_filter.mp h₁ with ⟨he₁P, hmax₁⟩
    rcases Finset.mem_filter.mp h₂ with ⟨he₂P, hmax₂⟩
    have hle₁ : rank e₂ ≤ rank e₁ := hmax₁ e₂ he₂P hdst.symm
    have hle₂ : rank e₁ ≤ rank e₂ := hmax₂ e₁ he₁P hdst
    exact (hrank hne).2 hdst (le_antisymm hle₂ hle₁)
  -- For every `e ∈ P \ propSet P`, there is `e* ∈ propSet P` with `src e* = src e` and `rank e* < rank e`
  have hprop_dom : ∀ (P : Finset E) {e : E}, e ∈ P → e ∉ propSet P →
      ∃ e' ∈ propSet P, src e' = src e ∧ rank e' < rank e := by
    intro P e heP heNot
    let fiber : Finset E := P.filter (fun x => src x = src e)
    have hne : fiber.Nonempty := ⟨e, Finset.mem_filter.mpr ⟨heP, rfl⟩⟩
    obtain ⟨e', he'fib, he'min⟩ := fiber.exists_min_image rank hne
    rcases Finset.mem_filter.mp he'fib with ⟨he'P, hsrc_eq⟩
    have he'prop : e' ∈ propSet P := by
      refine Finset.mem_filter.mpr ⟨he'P, fun x hxP hsrc_x => ?_⟩
      exact he'min x (Finset.mem_filter.mpr ⟨hxP, hsrc_x.trans hsrc_eq⟩)
    have hle : rank e' ≤ rank e := he'min e (Finset.mem_filter.mpr ⟨heP, rfl⟩)
    have hne_e : e' ≠ e := fun hEq => heNot (hEq ▸ he'prop)
    have hlt : rank e' < rank e := lt_of_le_of_ne hle ((hrank hne_e).1 hsrc_eq)
    exact ⟨e', he'prop, hsrc_eq, hlt⟩
  -- For every `e ∈ propSet P`, there is `e* ∈ keepProp P` with `dst e* = dst e` and `rank e ≤ rank e*`
  have hkeep_dom : ∀ (P : Finset E) {e : E}, e ∈ propSet P →
      ∃ e' ∈ keepProp P, dst e' = dst e ∧ rank e ≤ rank e' := by
    intro P e heProp
    let fiber : Finset E := (propSet P).filter (fun x => dst x = dst e)
    have hne : fiber.Nonempty := ⟨e, Finset.mem_filter.mpr ⟨heProp, rfl⟩⟩
    obtain ⟨e', he'fib, he'max⟩ := fiber.exists_max_image rank hne
    rcases Finset.mem_filter.mp he'fib with ⟨he'Prop, hdst_eq⟩
    have he'keep : e' ∈ keepProp P := by
      refine Finset.mem_filter.mpr ⟨he'Prop, fun x hxProp hdst_x => ?_⟩
      exact he'max x (Finset.mem_filter.mpr ⟨hxProp, hdst_x.trans hdst_eq⟩)
    exact ⟨e', he'keep, hdst_eq, he'max e (Finset.mem_filter.mpr ⟨heProp, rfl⟩)⟩
  -- Gale-Shapley loop by strong induction on `P.card`, carrying the invariant on already-rejected `U \ P`
  have loop : ∀ (n : ℕ) (P : Finset E), P.card ≤ n → P ⊆ U →
      (∀ e ∈ U \ P, ∃ e₀ ∈ keepProp P, dst e₀ = dst e ∧ rank e < rank e₀) →
      ∃ M : Finset E,
        M ⊆ U ∧
        (∀ ⦃e₁ e₂ : E⦄, e₁ ∈ M → e₂ ∈ M → e₁ ≠ e₂ → src e₁ ≠ src e₂ ∧ dst e₁ ≠ dst e₂) ∧
        (∀ e ∈ U \ M,
          (∃ e' ∈ M, src e' = src e ∧ rank e' < rank e) ∨
          (∃ e' ∈ M, dst e' = dst e ∧ rank e < rank e')) := by
    intro n
    induction n with
    | zero =>
      intro P hcard hPU hinv
      have hPemp : P = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      subst hPemp
      refine ⟨∅, Finset.empty_subset U, by simp, fun e he => ?_⟩
      obtain ⟨e₀, he₀, _⟩ := hinv e (by simpa using he)
      simp [keepProp, propSet] at he₀
    | succ k ih =>
      intro P hcard hPU hinv
      let rej : Finset E := propSet P \ keepProp P
      by_cases hrej : rej.Nonempty
      · let P' : Finset E := P \ rej
        have hrej_sub : rej ⊆ P :=
          Finset.sdiff_subset.trans (Finset.filter_subset _ P)
        have hP'_sub : P' ⊆ P := Finset.sdiff_subset
        have hcard_lt : P'.card < P.card := by
          obtain ⟨r, hr⟩ := hrej
          exact Finset.card_lt_card
            ⟨hP'_sub, fun hsub => (Finset.mem_sdiff.mp (hsub (hrej_sub hr))).2 hr⟩
        -- Crucial monotonicity: `keepProp P ⊆ propSet P'`!
        have hkeep_to_prop' : keepProp P ⊆ propSet P' := by
          intro e₀ he₀
          have he₀Prop : e₀ ∈ propSet P := (Finset.mem_filter.mp he₀).1
          have he₀P : e₀ ∈ P := (Finset.mem_filter.mp he₀Prop).1
          have he₀NotRej : e₀ ∉ rej := fun h => (Finset.mem_sdiff.mp h).2 he₀
          have he₀P' : e₀ ∈ P' := Finset.mem_sdiff.mpr ⟨he₀P, he₀NotRej⟩
          refine Finset.mem_filter.mpr ⟨he₀P', fun x hxP' hsrc => ?_⟩
          exact (Finset.mem_filter.mp he₀Prop).2 x (hP'_sub hxP') hsrc
        have hinv' : ∀ e ∈ U \ P', ∃ e₁ ∈ keepProp P', dst e₁ = dst e ∧ rank e < rank e₁ := by
          intro e heUP'
          rcases Finset.mem_sdiff.mp heUP' with ⟨heU, heNotP'⟩
          by_cases heP : e ∈ P
          · have heRej : e ∈ rej := by
              by_contra hnot
              exact heNotP' (Finset.mem_sdiff.mpr ⟨heP, hnot⟩)
            rcases Finset.mem_sdiff.mp heRej with ⟨heProp, heNotKeep⟩
            obtain ⟨e₀, he₀Keep, hdst₀, hle₀⟩ := hkeep_dom P heProp
            have hne₀ : e ≠ e₀ := fun hEq => heNotKeep (hEq ▸ he₀Keep)
            have hlt₀ : rank e < rank e₀ := lt_of_le_of_ne hle₀ ((hrank hne₀).2 hdst₀.symm)
            obtain ⟨e₁, he₁Keep', hdst₁, hle₁⟩ := hkeep_dom P' (hkeep_to_prop' he₀Keep)
            exact ⟨e₁, he₁Keep', hdst₁.trans hdst₀, lt_of_lt_of_le hlt₀ hle₁⟩
          · obtain ⟨e₀, he₀Keep, hdst₀, hlt₀⟩ := hinv e (Finset.mem_sdiff.mpr ⟨heU, heP⟩)
            obtain ⟨e₁, he₁Keep', hdst₁, hle₁⟩ := hkeep_dom P' (hkeep_to_prop' he₀Keep)
            exact ⟨e₁, he₁Keep', hdst₁.trans hdst₀, lt_of_lt_of_le hlt₀ hle₁⟩
        exact ih P' (by omega) (hP'_sub.trans hPU) hinv'
      · have hrej_emp : rej = ∅ := Finset.not_nonempty_iff_eq_empty.mp hrej
        have hsub_pk : propSet P ⊆ keepProp P := Finset.sdiff_eq_empty_iff_subset.mp hrej_emp
        have heq_pk : propSet P = keepProp P :=
          Finset.Subset.antisymm hsub_pk (Finset.filter_subset _ _)
        let M : Finset E := keepProp P
        have hMP : M ⊆ P := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
        refine ⟨M, hMP.trans hPU, ?_, ?_⟩
        · intro e₁ e₂ h₁ h₂ hne
          exact ⟨fun hs => hne (hprop_src_inj P (heq_pk ▸ h₁) (heq_pk ▸ h₂) hs),
            fun hd => hne (hkeep_dst_inj P h₁ h₂ hd)⟩
        · intro e heUM
          rcases Finset.mem_sdiff.mp heUM with ⟨heU, heNotM⟩
          by_cases heP : e ∈ P
          · have heNotProp : e ∉ propSet P := by rw [heq_pk]; exact heNotM
            obtain ⟨e', he'Prop, hsrc', hlt'⟩ := hprop_dom P heP heNotProp
            rw [heq_pk] at he'Prop
            exact Or.inl ⟨e', he'Prop, hsrc', hlt'⟩
          · obtain ⟨e₀, he₀Keep, hdst₀, hlt₀⟩ := hinv e (Finset.mem_sdiff.mpr ⟨heU, heP⟩)
            exact Or.inr ⟨e₀, he₀Keep, hdst₀, hlt₀⟩
  exact loop U.card U le_rfl (Finset.Subset.refl U) (by simp)

/-- **Galvin's List-Edge-Coloring Theorem** for finite bipartite multigraphs: any bipartite
multigraph `(E, src : E → A, dst : E → B)` of maximum degree at most `D` admits a proper edge
coloring from any edge-list assignment `L : E → Finset C` with `∀ e, D ≤ (L e).card`. -/
theorem galvin_bipartite_list_edge_coloring {E A B C : Type*} [Fintype E] [DecidableEq E]
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (src : E → A) (dst : E → B) (D : ℕ)
    (hdegL : ∀ a : A, (Finset.univ.filter (fun e : E => src e = a)).card ≤ D)
    (hdegR : ∀ b : B, (Finset.univ.filter (fun e : E => dst e = b)).card ≤ D)
    (L : E → Finset C) (hL : ∀ e : E, D ≤ (L e).card) :
    ∃ col : E → C,
      (∀ e : E, col e ∈ L e) ∧
      (∀ ⦃e₁ e₂ : E⦄, e₁ ≠ e₂ →
        (src e₁ = src e₂ → col e₁ ≠ col e₂) ∧
        (dst e₁ = dst e₂ → col e₁ ≠ col e₂)) := by
  classical
  rcases isEmpty_or_nonempty E with hE | hNE
  · exact ⟨fun e => (IsEmpty.false e).elim, fun e => (IsEmpty.false e).elim,
      fun e₁ => (IsEmpty.false e₁).elim⟩
  have hDpos : 0 < D := by
    let e₀ : E := Classical.arbitrary E
    have hpos : 0 < (Finset.univ.filter (fun e : E => src e = src e₀)).card :=
      Finset.card_pos.mpr ⟨e₀, Finset.mem_filter.mpr ⟨Finset.mem_univ e₀, rfl⟩⟩
    exact lt_of_lt_of_le hpos (hdegL (src e₀))
  obtain ⟨rank, hrank⟩ := konig_bipartite_edge_coloring src dst D hdegL hdegR
  -- Preferred rivals of an edge `e`: smaller rank at `src e`, or larger rank at `dst e`
  let rivals : Finset E → E → Finset E := fun U e =>
    U.filter (fun e' => (src e' = src e ∧ rank e' < rank e) ∨ (dst e' = dst e ∧ rank e < rank e'))
  have hrivals_init : ∀ e : E, (rivals Finset.univ e).card < (L e).card := by
    intro e
    let rL : Finset E := Finset.univ.filter (fun e' => src e' = src e ∧ rank e' < rank e)
    let rR : Finset E := Finset.univ.filter (fun e' => dst e' = dst e ∧ rank e < rank e')
    have hsub_u : rivals Finset.univ e ⊆ rL ∪ rR := by
      intro e' he'
      simp only [rivals, rL, rR, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and] at he' ⊢
      exact he'
    have hrL_card : rL.card ≤ (rank e).1 := by
      have himg : rL.card = (rL.image rank).card := by
        symm
        refine Finset.card_image_of_injOn fun e₁ he₁ e₂ he₂ hEq => ?_
        by_contra hne
        have hs₁ := (Finset.mem_filter.mp he₁).2.1
        have hs₂ := (Finset.mem_filter.mp he₂).2.1
        exact (hrank hne).1 (hs₁.trans hs₂.symm) hEq
      have hsub : rL.image rank ⊆ Finset.univ.filter (fun k : Fin D => k.1 < (rank e).1) := by
        intro k hk
        rcases Finset.mem_image.mp hk with ⟨e', he', rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he').2.2⟩
      have hfilt_card : (Finset.univ.filter (fun k : Fin D => k.1 < (rank e).1)).card = (rank e).1 := by
        let emb : Fin (rank e).1 ↪ Fin D :=
          ⟨fun i => ⟨i.1, lt_trans i.2 (rank e).2⟩, fun i j h => Fin.ext (Fin.mk.inj h)⟩
        have heq : Finset.univ.filter (fun k : Fin D => k.1 < (rank e).1) =
            Finset.univ.map emb := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
          exact ⟨fun hk => ⟨⟨k.1, hk⟩, rfl⟩, fun ⟨i, hi⟩ => hi ▸ i.2⟩
        rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
      rw [himg, ← hfilt_card]
      exact Finset.card_le_card hsub
    have hrR_card : rR.card ≤ D - 1 - (rank e).1 := by
      have himg : rR.card = (rR.image rank).card := by
        symm
        refine Finset.card_image_of_injOn fun e₁ he₁ e₂ he₂ hEq => ?_
        by_contra hne
        have hd₁ := (Finset.mem_filter.mp he₁).2.1
        have hd₂ := (Finset.mem_filter.mp he₂).2.1
        exact (hrank hne).2 (hd₁.trans hd₂.symm) hEq
      have hsub : rR.image rank ⊆ Finset.univ.filter (fun k : Fin D => (rank e).1 < k.1) := by
        intro k hk
        rcases Finset.mem_image.mp hk with ⟨e', he', rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he').2.2⟩
      have hfilt_card :
          (Finset.univ.filter (fun k : Fin D => (rank e).1 < k.1)).card = D - 1 - (rank e).1 := by
        let emb : Fin (D - 1 - (rank e).1) ↪ Fin D :=
          ⟨fun i => ⟨(rank e).1 + 1 + i.1, by have hk := (rank e).2; have hi := i.2; omega⟩,
           fun i j h => Fin.ext (by have h' := Fin.mk.inj h; omega)⟩
        have heq : Finset.univ.filter (fun k : Fin D => (rank e).1 < k.1) =
            Finset.univ.map emb := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
          constructor
          · intro hk
            have hlt : k.1 - ((rank e).1 + 1) < D - 1 - (rank e).1 := by
              have hk2 := k.2; omega
            refine ⟨⟨k.1 - ((rank e).1 + 1), hlt⟩, ?_⟩
            apply Fin.ext
            show (rank e).1 + 1 + (k.1 - ((rank e).1 + 1)) = k.1
            omega
          · rintro ⟨i, hi⟩
            have hval : (rank e).1 + 1 + i.1 = k.1 := congrArg Fin.val hi
            omega
        rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
      rw [himg, ← hfilt_card]
      exact Finset.card_le_card hsub
    have hltD : (rivals Finset.univ e).card < D := by
      have hcard_u : (rivals Finset.univ e).card ≤ rL.card + rR.card :=
        (Finset.card_le_card hsub_u).trans (Finset.card_union_le rL rR)
      have hrk := (rank e).2
      omega
    exact lt_of_lt_of_le hltD (hL e)
  -- Induct over the finite union palette `palette : Finset C` to color any remaining pool `U`
  let fullPalette : Finset C := Finset.univ.biUnion L
  have colorLoop : ∀ (P : Finset C) (U : Finset E),
      (∀ e ∈ U, (rivals U e).card < (L e ∩ P).card) →
      ∃ col : E → C,
        (∀ e ∈ U, col e ∈ L e ∩ P) ∧
        (∀ ⦃e₁ e₂ : E⦄, e₁ ∈ U → e₂ ∈ U → e₁ ≠ e₂ →
          (src e₁ = src e₂ → col e₁ ≠ col e₂) ∧
          (dst e₁ = dst e₂ → col e₁ ≠ col e₂)) := by
    intro P
    induction P using Finset.induction_on with
    | empty =>
      intro U hinv
      have hUemp : U = ∅ := by
        ext e
        simp only [Finset.notMem_empty, iff_false]
        intro heU
        have hlt := hinv e heU
        simp at hlt
      subst hUemp
      have hc₀ : C := by
        let e₀ : E := Classical.arbitrary E
        have hpos : 0 < (L e₀).card := lt_of_lt_of_le hDpos (hL e₀)
        exact (Finset.card_pos.mp hpos).choose
      exact ⟨fun _ => hc₀, by simp, by simp⟩
    | @insert c P hcNotP ih =>
      intro U hinv
      let Uc : Finset E := U.filter (fun e => c ∈ L e)
      obtain ⟨M, hMUc, hMmatch, hMstab⟩ := exists_stable_matching src dst rank hrank Uc
      have hMU : M ⊆ U := hMUc.trans (Finset.filter_subset _ U)
      let U' : Finset E := U \ M
      have hinv' : ∀ e ∈ U', (rivals U' e).card < (L e ∩ P).card := by
        intro e heU'
        rcases Finset.mem_sdiff.mp heU' with ⟨heU, heNotM⟩
        have hsub_riv : rivals U' e ⊆ rivals U e :=
          Finset.filter_subset_filter _ Finset.sdiff_subset
        by_cases hcLe : c ∈ L e
        · have heUc : e ∈ Uc := Finset.mem_filter.mpr ⟨heU, hcLe⟩
          have heDiff : e ∈ Uc \ M := Finset.mem_sdiff.mpr ⟨heUc, heNotM⟩
          have hex_riv : ∃ e' ∈ M, e' ∈ rivals U e := by
            rcases hMstab e heDiff with ⟨e', he'M, hs, hlt⟩ | ⟨e', he'M, hd, hlt⟩
            · exact ⟨e', he'M, Finset.mem_filter.mpr ⟨hMU he'M, Or.inl ⟨hs, hlt⟩⟩⟩
            · exact ⟨e', he'M, Finset.mem_filter.mpr ⟨hMU he'M, Or.inr ⟨hd, hlt⟩⟩⟩
          obtain ⟨e', he'M, he'RivU⟩ := hex_riv
          have he'NotRivU' : e' ∉ rivals U' e := by
            intro hm
            exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hm).1).2 he'M
          have hriv_lt : (rivals U' e).card < (rivals U e).card :=
            Finset.card_lt_card ⟨hsub_riv, fun h => he'NotRivU' (h he'RivU)⟩
          have hLP_eq : L e ∩ insert c P = insert c (L e ∩ P) := by
            ext x
            simp only [Finset.mem_inter, Finset.mem_insert]
            constructor
            · rintro ⟨hxL, rfl | hxP⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨hxL, hxP⟩
            · rintro (rfl | ⟨hxL, hxP⟩)
              · exact ⟨hcLe, Or.inl rfl⟩
              · exact ⟨hxL, Or.inr hxP⟩
          have hcNotLP : c ∉ L e ∩ P := fun h => hcNotP (Finset.mem_inter.mp h).2
          have hcard_ins : (L e ∩ insert c P).card = (L e ∩ P).card + 1 := by
            rw [hLP_eq, Finset.card_insert_of_notMem hcNotLP]
          have hprev := hinv e heU
          omega
        · have hLP_eq : L e ∩ insert c P = L e ∩ P := by
            ext x
            simp only [Finset.mem_inter, Finset.mem_insert]
            constructor
            · rintro ⟨hxL, rfl | hxP⟩
              · exact (hcLe hxL).elim
              · exact ⟨hxL, hxP⟩
            · rintro ⟨hxL, hxP⟩
              exact ⟨hxL, Or.inr hxP⟩
          have hriv_le : (rivals U' e).card ≤ (rivals U e).card :=
            Finset.card_le_card hsub_riv
          have hprev := hinv e heU
          rw [hLP_eq] at hprev
          exact lt_of_le_of_lt hriv_le hprev
      obtain ⟨col', hcol'mem, hcol'prop⟩ := ih U' hinv'
      let col : E → C := fun e => if e ∈ M then c else col' e
      refine ⟨col, ?_, ?_⟩
      · intro e heU
        by_cases heM : e ∈ M
        · simp only [col, heM, ↓reduceIte]
          have hcLe : c ∈ L e := (Finset.mem_filter.mp (hMUc heM)).2
          exact Finset.mem_inter.mpr ⟨hcLe, Finset.mem_insert_self c P⟩
        · simp only [col, heM, ↓reduceIte]
          have hm := hcol'mem e (Finset.mem_sdiff.mpr ⟨heU, heM⟩)
          rcases Finset.mem_inter.mp hm with ⟨h1, h2⟩
          exact Finset.mem_inter.mpr ⟨h1, Finset.mem_insert_of_mem h2⟩
      · intro e₁ e₂ he₁U he₂U hne
        by_cases h₁M : e₁ ∈ M <;> by_cases h₂M : e₂ ∈ M
        · have hm := hMmatch h₁M h₂M hne
          exact ⟨fun hs => (hm.1 hs).elim, fun hd => (hm.2 hd).elim⟩
        · have he₂U' : e₂ ∈ U' := Finset.mem_sdiff.mpr ⟨he₂U, h₂M⟩
          have hne_c : c ≠ col' e₂ := by
            intro hEq
            have hm := hcol'mem e₂ he₂U'
            rw [← hEq] at hm
            exact hcNotP (Finset.mem_inter.mp hm).2
          simp only [col, h₁M, h₂M, ↓reduceIte]
          exact ⟨fun _ => hne_c, fun _ => hne_c⟩
        · have he₁U' : e₁ ∈ U' := Finset.mem_sdiff.mpr ⟨he₁U, h₁M⟩
          have hne_c : col' e₁ ≠ c := by
            intro hEq
            have hm := hcol'mem e₁ he₁U'
            rw [hEq] at hm
            exact hcNotP (Finset.mem_inter.mp hm).2
          simp only [col, h₁M, h₂M, ↓reduceIte]
          exact ⟨fun _ => hne_c, fun _ => hne_c⟩
        · simp only [col, h₁M, h₂M, ↓reduceIte]
          exact hcol'prop (Finset.mem_sdiff.mpr ⟨he₁U, h₁M⟩) (Finset.mem_sdiff.mpr ⟨he₂U, h₂M⟩) hne
  have hinit : ∀ e ∈ (Finset.univ : Finset E),
      (rivals Finset.univ e).card < (L e ∩ fullPalette).card := by
    intro e _
    have hsub : L e ⊆ fullPalette := fun c hc =>
      Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ e, hc⟩
    rw [Finset.inter_eq_left.mpr hsub]
    exact hrivals_init e
  obtain ⟨col, hcol_mem, hcol_prop⟩ := colorLoop fullPalette Finset.univ hinit
  exact ⟨col, fun e => (Finset.mem_inter.mp (hcol_mem e (Finset.mem_univ e))).1,
    fun e₁ e₂ hne => hcol_prop (Finset.mem_univ e₁) (Finset.mem_univ e₂) hne⟩

end GaleShapleyAndGalvin

end TruthMines.Core.Combinatorics.BipartiteListColoring
