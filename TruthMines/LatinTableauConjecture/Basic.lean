import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Order.Lattice.Nat

/-!
# The Latin Tableau Conjecture for Shapes with at Most Two Part Sizes

Formalization in Lean 4 + Mathlib (`v4.35.0`) of all main theorems of
`experiments/latin-tableau-conjecture/README.md`.
-/

set_option autoImplicit false

open scoped BigOperators

namespace TruthMines.LatinTableauConjecture

/-! ## Section 1: Integer Box-Sum Allocation & König Matrix Decomposition -/

/-- Integer box-sum interpolation: if `l i ≤ u i` for all `i : Fin n` and `∑ l ≤ S ≤ ∑ u`,
then there is an integer vector `x : Fin n → ℕ` with `l i ≤ x i ≤ u i` and `∑ x = S`. -/
lemma exists_fin_sum_eq :
    ∀ (n : ℕ) (l u : Fin n → ℕ) (S : ℕ),
      (∀ i, l i ≤ u i) →
      (∑ i, l i) ≤ S →
      S ≤ (∑ i, u i) →
      ∃ x : Fin n → ℕ, (∀ i, l i ≤ x i ∧ x i ≤ u i) ∧ (∑ i, x i) = S
  | 0, _, _, S, _, hlo, hhi => by
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hlo hhi
    refine ⟨Fin.elim0, fun i => Fin.elim0 i, ?_⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    omega
  | n + 1, l, u, S, hlu, hlo, hhi => by
    rw [Fin.sum_univ_succ] at hlo hhi
    have hLU : (∑ i : Fin n, l i.succ) ≤ ∑ i : Fin n, u i.succ :=
      Finset.sum_le_sum fun i _ => hlu i.succ
    have hl0 : l 0 ≤ u 0 := hlu 0
    let x₀ : ℕ := min (u 0) (l 0 + (S - (l 0 + ∑ i : Fin n, l i.succ)))
    have hx₀_def : x₀ = min (u 0) (l 0 + (S - (l 0 + ∑ i : Fin n, l i.succ))) := rfl
    have hx₀_lo : l 0 ≤ x₀ := by omega
    have hx₀_hi : x₀ ≤ u 0 := min_le_left _ _
    have hS_lo : (∑ i : Fin n, l i.succ) ≤ S - x₀ := by omega
    have hS_hi : S - x₀ ≤ ∑ i : Fin n, u i.succ := by omega
    obtain ⟨x', hx'b, hx's⟩ :=
      exists_fin_sum_eq n (fun i => l i.succ) (fun i => u i.succ) (S - x₀)
        (fun i => hlu i.succ) hS_lo hS_hi
    refine ⟨Fin.cases x₀ x', ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ ?_ i
      · exact ⟨hx₀_lo, hx₀_hi⟩
      · intro j; exact hx'b j
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cases_zero, Fin.cases_succ]
      rw [hx's]
      omega

/-- Splitting a nonnegative vector `w : Fin L → ℕ` summing to `k * m` into `m` columns
`M : Fin L → Fin m → ℕ` each summing to `k`. -/
lemma exists_copy_split :
    ∀ (m : ℕ) (L k : ℕ) (w : Fin L → ℕ),
      (∑ c, w c) = k * m →
      ∃ M : Fin L → Fin m → ℕ,
        (∀ c, ∑ t, M c t = w c) ∧
        (∀ t, ∑ c, M c t = k)
  | 0, _, k, w, hw => by
    simp only [Nat.mul_zero] at hw
    refine ⟨fun _ t => Fin.elim0 t, ?_, fun t => Fin.elim0 t⟩
    intro c
    have hc : w c = 0 := by
      have hle : w c ≤ ∑ c', w c' :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)
      omega
    simp [hc]
  | m + 1, L, k, w, hw => by
    have hlo : (∑ _c : Fin L, (0 : ℕ)) ≤ k := by simp
    have hhi : k ≤ ∑ c, w c := by
      have : k * (m + 1) = k * m + k := Nat.mul_succ k m
      omega
    obtain ⟨col₀, hcol₀_b, hcol₀_s⟩ :=
      exists_fin_sum_eq L (fun _ => 0) w k (fun _ => Nat.zero_le _) hlo hhi
    let w' : Fin L → ℕ := fun c => w c - col₀ c
    have hw'_add : ∀ c : Fin L, w' c + col₀ c = w c := fun c =>
      Nat.sub_add_cancel (hcol₀_b c).2
    have hw'_sum : (∑ c, w' c) = k * m := by
      have hsum : (∑ c, w' c) + (∑ c, col₀ c) = ∑ c, w c := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun c _ => hw'_add c
      have : k * (m + 1) = k * m + k := Nat.mul_succ k m
      omega
    obtain ⟨M', hM'row, hM'col⟩ := exists_copy_split m L k w' hw'_sum
    refine ⟨fun c => Fin.cases (col₀ c) (M' c), ?_, ?_⟩
    · intro c
      rw [Fin.sum_univ_succ]
      simp only [Fin.cases_zero, Fin.cases_succ, hM'row c]
      have := hw'_add c
      omega
    · intro t
      refine Fin.cases ?_ ?_ t
      · simpa using hcol₀_s
      · intro j; simpa using hM'col j

/-- Regular Birkhoff–König decomposition: any `D`-regular nonnegative integer matrix between
equinumerous finite types decomposes into `D` bijections. -/
lemma koenig_regular_decomp :
    ∀ (D : ℕ) {γ δ : Type*} [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ],
      Fintype.card γ = Fintype.card δ →
      ∀ (R : γ → δ → ℕ),
        (∀ u, ∑ v, R u v = D) →
        (∀ v, ∑ u, R u v = D) →
        ∃ e : Fin D → (γ ≃ δ),
          ∀ u v, (Finset.univ.filter (fun k : Fin D => e k u = v)).card = R u v
  | 0, _, _, _, _, _, _, _, R, hrow, _ => by
    refine ⟨fun k => Fin.elim0 k, fun u v => ?_⟩
    have h0 : R u v = 0 := by
      have hle : R u v ≤ ∑ v', R u v' :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
      have := hrow u
      omega
    simp [h0]
  | D + 1, γ, δ, _, _, _, _, hcard, R, hrow, hcol => by
    let t : γ → Finset δ := fun u => Finset.univ.filter (fun v => 0 < R u v)
    have hHall : ∀ S : Finset γ, S.card ≤ (S.biUnion t).card := by
      intro S
      have h1 : (D + 1) * S.card = ∑ u ∈ S, ∑ v : δ, R u v := by
        rw [Finset.sum_const_nat (fun u _ => hrow u), mul_comm]
      have h2 : ∀ u ∈ S, (∑ v : δ, R u v) = ∑ v ∈ S.biUnion t, R u v := by
        intro u hu
        symm
        refine Finset.sum_subset (Finset.subset_univ _) ?_
        intro v _ hv
        simp only [Finset.mem_biUnion, t, Finset.mem_filter, Finset.mem_univ, true_and,
          not_exists, not_and, not_lt, Nat.le_zero] at hv
        exact hv u hu
      have h3 : (∑ u ∈ S, ∑ v ∈ S.biUnion t, R u v) ≤ (D + 1) * (S.biUnion t).card := by
        rw [Finset.sum_comm]
        calc
          (∑ v ∈ S.biUnion t, ∑ u ∈ S, R u v)
              ≤ ∑ v ∈ S.biUnion t, ∑ u : γ, R u v := by
                refine Finset.sum_le_sum fun v _ => ?_
                exact Finset.sum_le_sum_of_subset (Finset.subset_univ S)
          _ = (D + 1) * (S.biUnion t).card := by
                rw [Finset.sum_const_nat (fun v _ => hcol v), mul_comm]
      have h4 : (D + 1) * S.card ≤ (D + 1) * (S.biUnion t).card := by
        calc
          (D + 1) * S.card = ∑ u ∈ S, ∑ v : δ, R u v := h1
          _ = ∑ u ∈ S, ∑ v ∈ S.biUnion t, R u v := Finset.sum_congr rfl h2
          _ ≤ (D + 1) * (S.biUnion t).card := h3
      exact Nat.le_of_mul_le_mul_left h4 (Nat.succ_pos D)
    obtain ⟨f, hf_inj, hf_mem⟩ :=
      (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hHall
    have hf_bij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard⟩
    let e₀ : γ ≃ δ := Equiv.ofBijective f hf_bij
    have he₀_pos : ∀ u, 0 < R u (e₀ u) := by
      intro u
      have hm := hf_mem u
      simp only [t, Finset.mem_filter, Finset.mem_univ, true_and] at hm
      exact hm
    let R' : γ → δ → ℕ := fun u v => R u v - if e₀ u = v then 1 else 0
    have hR'_add : ∀ u v, R' u v + (if e₀ u = v then 1 else 0) = R u v := by
      intro u v
      dsimp only [R']
      split_ifs with h
      · subst h
        have := he₀_pos u
        omega
      · omega
    have hR'_row : ∀ u, ∑ v, R' u v = D := by
      intro u
      have hs : (∑ v, R' u v) + (∑ v, if e₀ u = v then 1 else 0) = ∑ v, R u v := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun v _ => hR'_add u v
      have h1 : (∑ v : δ, if e₀ u = v then (1 : ℕ) else 0) = 1 := by simp
      have hr := hrow u
      omega
    have hR'_col : ∀ v, ∑ u, R' u v = D := by
      intro v
      have hs : (∑ u, R' u v) + (∑ u, if e₀ u = v then 1 else 0) = ∑ u, R u v := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun u _ => hR'_add u v
      have h1 : (∑ u : γ, if e₀ u = v then (1 : ℕ) else 0) = 1 := by
        have hiff : ∀ u : γ, (e₀ u = v) ↔ (u = e₀.symm v) := fun _ => e₀.eq_symm_apply.symm
        simp [hiff]
      have hc := hcol v
      omega
    obtain ⟨e', he'⟩ := koenig_regular_decomp D hcard R' hR'_row hR'_col
    refine ⟨Fin.cases e₀ e', fun u v => ?_⟩
    have hcard_split :
        (Finset.univ.filter (fun k : Fin (D + 1) => (Fin.cases e₀ e' k : γ ≃ δ) u = v)).card =
          (if e₀ u = v then 1 else 0) +
            (Finset.univ.filter (fun k : Fin D => e' k u = v)).card := by
      simp only [Finset.card_filter, Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ]
      rfl
    rw [hcard_split, he' u v, add_comm, hR'_add u v]

/-- **T1 (König Bipartite Matrix Edge-Colouring)**: any nonnegative integer matrix `M : α → β → ℕ`
with all row sums `≤ D` and all column sums `≤ D` decomposes into `D` partial `0-1` matchings. -/
theorem koenig_matrix_decomp {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (D : ℕ) (M : α → β → ℕ)
    (hrow : ∀ a, ∑ b, M a b ≤ D)
    (hcol : ∀ b, ∑ a, M a b ≤ D) :
    ∃ X : Fin D → α → β → ℕ,
      (∀ k a, ∑ b, X k a b ≤ 1) ∧
      (∀ k b, ∑ a, X k a b ≤ 1) ∧
      (∀ a b, ∑ k, X k a b = M a b) := by
  let R : α ⊕ β → β ⊕ α → ℕ
    | Sum.inl a, Sum.inl b => M a b
    | Sum.inl a, Sum.inr a' => if a = a' then D - ∑ b, M a b else 0
    | Sum.inr b', Sum.inl b => if b' = b then D - ∑ a, M a b else 0
    | Sum.inr b', Sum.inr a' => M a' b'
  have hcard : Fintype.card (α ⊕ β) = Fintype.card (β ⊕ α) := by
    simp [Fintype.card_sum, Nat.add_comm]
  have hR_row : ∀ u : α ⊕ β, ∑ v : β ⊕ α, R u v = D := by
    rintro (a | b')
    · simp only [Fintype.sum_sum_type, R, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      have := hrow a
      omega
    · simp only [Fintype.sum_sum_type, R, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      have := hcol b'
      omega
  have hR_col : ∀ v : β ⊕ α, ∑ u : α ⊕ β, R u v = D := by
    rintro (b | a')
    · simp only [Fintype.sum_sum_type, R, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have := hcol b
      omega
    · simp only [Fintype.sum_sum_type, R, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have := hrow a'
      omega
  obtain ⟨e, he⟩ := koenig_regular_decomp D hcard R hR_row hR_col
  let X : Fin D → α → β → ℕ := fun k a b => if e k (Sum.inl a) = Sum.inl b then 1 else 0
  refine ⟨X, ?_, ?_, ?_⟩
  · intro k a
    rcases h : e k (Sum.inl a) with b₀ | a₀
    · have : (∑ b : β, X k a b) = ∑ b : β, if b₀ = b then 1 else 0 := by
        refine Finset.sum_congr rfl fun b _ => ?_
        simp [X, h, Sum.inl.injEq]
      rw [this]
      simp
    · have : (∑ b : β, X k a b) = 0 := by
        refine Finset.sum_eq_zero fun b _ => ?_
        simp [X, h]
      omega
  · intro k b
    rcases h : (e k).symm (Sum.inl b) with a₀ | b₀
    · have : (∑ a : α, X k a b) = ∑ a : α, if a = a₀ then 1 else 0 := by
        refine Finset.sum_congr rfl fun a _ => ?_
        have hiff : (e k (Sum.inl a) = Sum.inl b) ↔ (Sum.inl a = (e k).symm (Sum.inl b)) :=
          (e k).eq_symm_apply.symm
        simp [X, hiff, h, Sum.inl.injEq]
      rw [this]
      simp
    · have : (∑ a : α, X k a b) = 0 := by
        refine Finset.sum_eq_zero fun a _ => ?_
        have hiff : (e k (Sum.inl a) = Sum.inl b) ↔ (Sum.inl a = (e k).symm (Sum.inl b)) :=
          (e k).eq_symm_apply.symm
        simp [X, hiff, h]
      omega
  · intro a b
    have : (∑ k : Fin D, X k a b) =
        (Finset.univ.filter (fun k : Fin D => e k (Sum.inl a) = Sum.inl b)).card := by
      simp [X, Finset.sum_boole]
    rw [this, he (Sum.inl a) (Sum.inl b)]

/-- Typed wrapper of `koenig_matrix_decomp` indexed by any finite colour type `κ`. -/
lemma koenig_typed_decomp {κ α β : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (M : α → β → ℕ)
    (hrow : ∀ a, ∑ b, M a b ≤ Fintype.card κ)
    (hcol : ∀ b, ∑ a, M a b ≤ Fintype.card κ) :
    ∃ X : κ → α → β → ℕ,
      (∀ k a, ∑ b, X k a b ≤ 1) ∧
      (∀ k b, ∑ a, X k a b ≤ 1) ∧
      (∀ a b, ∑ k, X k a b = M a b) := by
  let e : κ ≃ Fin (Fintype.card κ) := Fintype.equivFin κ
  obtain ⟨X', hX'row, hX'col, hX'sum⟩ := koenig_matrix_decomp (Fintype.card κ) M hrow hcol
  refine ⟨fun k => X' (e k), fun k => hX'row (e k), fun k => hX'col (e k), fun a b => ?_⟩
  rw [Equiv.sum_comp e (fun i => X' i a b), hX'sum a b]

/-! ## Section 2: Finite 0-1 Sum Helpers & Latin Tableau Core Definitions -/

lemma single_le_one_of_sum_le_one {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → ℕ) (h : ∑ a, f a ≤ 1) (a : α) : f a ≤ 1 :=
  (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)).trans h

lemma eq_one_of_le_one_of_sum_eq_card {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → ℕ) (hle : ∀ a, f a ≤ 1) (hsum : (∑ a, f a) = Fintype.card α) (a : α) :
    f a = 1 := by
  by_contra hne
  have h0 : f a = 0 := by have := hle a; omega
  have hlt : (∑ x, f x) < Fintype.card α := by
    rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ a), h0, zero_add]
    calc
      (∑ x ∈ Finset.univ.erase a, f x)
          ≤ ∑ _x ∈ Finset.univ.erase a, 1 := Finset.sum_le_sum fun x _ => hle x
      _ = (Finset.univ.erase a).card := by simp
      _ < Fintype.card α := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]
        have : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨a⟩
        omega
  omega

lemma eq_of_pos_of_sum_le_one {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → ℕ) (hsum : ∑ a, f a ≤ 1) {a₁ a₂ : α} (h₁ : 0 < f a₁) (h₂ : 0 < f a₂) :
    a₁ = a₂ := by
  by_contra hne
  have hsub : f a₁ + f a₂ ≤ ∑ a, f a := by
    have : ({a₁, a₂} : Finset α) ⊆ Finset.univ := Finset.subset_univ _
    have hs := Finset.sum_le_sum_of_subset (f := f) this
    rwa [Finset.sum_pair hne] at hs
  omega

lemma exists_unique_of_le_one_of_sum_eq_one {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → ℕ) (hle : ∀ a, f a ≤ 1) (hsum : (∑ a, f a) = 1) :
    ∃ c : α, f c = 1 ∧ ∀ c', f c' = 1 → c' = c := by
  have hex : ∃ c : α, f c ≠ 0 := by
    by_contra hall
    have hzero : ∀ a, f a = 0 := fun a => Classical.not_not.mp (fun h => hall ⟨a, h⟩)
    have : (∑ a, f a) = 0 := Finset.sum_eq_zero fun a _ => hzero a
    omega
  obtain ⟨c, hc0⟩ := hex
  have hc1 : f c = 1 := by have := hle c; omega
  refine ⟨c, hc1, fun c' hc'1 => ?_⟩
  exact eq_of_pos_of_sum_le_one f (le_of_eq hsum) (by omega) (by omega)

/-- A *Latin tableau* of shape `yd : YoungDiagram` fills the boxes of `yd` with colours in `ℕ`
so that no colour repeats in any row or in any column of `yd`. -/
structure LatinTableau (yd : YoungDiagram) where
  color : ℕ × ℕ → ℕ
  row_inj : ∀ {i j₁ j₂ : ℕ}, (i, j₁) ∈ yd → (i, j₂) ∈ yd →
    color (i, j₁) = color (i, j₂) → j₁ = j₂
  col_inj : ∀ {i₁ i₂ j : ℕ}, (i₁, j) ∈ yd → (i₂, j) ∈ yd →
    color (i₁, j) = color (i₂, j) → i₁ = i₂

/-- The finite set of active colours used on `yd.cells`. -/
def LatinTableau.colors {yd : YoungDiagram} (T : LatinTableau yd) : Finset ℕ :=
  yd.cells.image T.color

/-- The box set of `yd` occupied by colour `c`. -/
def LatinTableau.colorClass {yd : YoungDiagram} (T : LatinTableau yd) (c : ℕ) :
    Finset (ℕ × ℕ) :=
  yd.cells.filter (fun x => T.color x = c)

/-- The *type* of a Latin tableau `T` of shape `yd`, as a genuine Mathlib `Nat.Partition yd.card`
formed by the sizes of its nonempty colour classes. -/
def LatinTableau.type {yd : YoungDiagram} (T : LatinTableau yd) : Nat.Partition yd.card where
  parts := T.colors.val.map (fun c => (T.colorClass c).card)
  parts_pos := by
    intro m hm
    rcases Multiset.mem_map.mp hm with ⟨c, hc, rfl⟩
    have hc' : c ∈ T.colors := hc
    rcases Finset.mem_image.mp hc' with ⟨x, hx, rfl⟩
    exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
  parts_sum := by
    change (∑ c ∈ T.colors, (T.colorClass c).card) = yd.cells.card
    symm
    exact Finset.card_eq_sum_card_fiberwise (fun x hx => Finset.mem_image_of_mem T.color hx)

/-- Existence of a Latin tableau of shape `yd` and type `μ`. -/
def HasLatinTableau (yd : YoungDiagram) (μ : Nat.Partition yd.card) : Prop :=
  ∃ T : LatinTableau yd, T.type = μ

/-! ## Section 3: Lemma 1 (The General Block Lemma) -/

/-- Step 1 of Lemma 1 for a single row block `RI`: distributes `cntI c J` across `(C J).card`
copies and edge-colours with `{r // r ∈ RI}` to obtain `0-1` row-colour-block indicators. -/
lemma block_step1 {n L : ℕ} (RI : Finset ℕ) (C : Fin n → Finset ℕ)
    (rectI : Fin n → Bool) (cntI : Fin L → Fin n → ℕ)
    (hzero : ∀ c J, rectI J = false → cntI c J = 0)
    (harea : ∀ J, rectI J = true → ∑ c : Fin L, cntI c J = RI.card * (C J).card)
    (hrow : ∀ c : Fin L, ∑ J : Fin n, cntI c J ≤ RI.card) :
    ∃ x : {r // r ∈ RI} → Fin L → Fin n → ℕ,
      (∀ r c, ∑ J : Fin n, x r c J ≤ 1) ∧
      (∀ r J, rectI J = true → ∑ c : Fin L, x r c J = (C J).card) ∧
      (∀ r c J, rectI J = false → x r c J = 0) ∧
      (∀ c J, ∑ r : {r // r ∈ RI}, x r c J = cntI c J) := by
  have hsplit : ∀ J : Fin n,
      ∃ M : Fin L → Fin (C J).card → ℕ,
        (∀ c, ∑ t, M c t = cntI c J) ∧
        (∀ t, (rectI J = true → ∑ c, M c t = RI.card) ∧
              (rectI J = false → ∀ c, M c t = 0)) := by
    intro J
    by_cases hJ : rectI J = true
    · obtain ⟨M, hM1, hM2⟩ :=
        exists_copy_split (C J).card L RI.card (fun c => cntI c J) (harea J hJ)
      refine ⟨M, hM1, fun t => ⟨fun _ => hM2 t, fun hf => by simp [hJ] at hf⟩⟩
    · have hf : rectI J = false := Bool.eq_false_iff.mpr hJ
      refine ⟨fun _ _ => 0, fun c => by simp [hzero c J hf],
        fun _ => ⟨fun ht => absurd ht hJ, fun _ _ => rfl⟩⟩
  choose M hM_sum hM_deg using hsplit
  let Copy := Σ J : Fin n, Fin (C J).card
  let Mat : Fin L → Copy → ℕ := fun c q => M q.1 c q.2
  have hcard_RI : Fintype.card {r // r ∈ RI} = RI.card := Fintype.card_coe RI
  have hMat_row : ∀ c : Fin L, ∑ q : Copy, Mat c q ≤ Fintype.card {r // r ∈ RI} := by
    intro c
    rw [hcard_RI]
    change (∑ p : (Σ J : Fin n, Fin (C J).card), M p.1 c p.2) ≤ RI.card
    rw [Fintype.sum_sigma]
    have : (∑ J : Fin n, ∑ t : Fin (C J).card, M J c t) = ∑ J : Fin n, cntI c J :=
      Finset.sum_congr rfl fun J _ => hM_sum J c
    rw [this]
    exact hrow c
  have hMat_col : ∀ q : Copy, ∑ c : Fin L, Mat c q ≤ Fintype.card {r // r ∈ RI} := by
    rintro ⟨J, t⟩
    rw [hcard_RI]
    by_cases hJ : rectI J = true
    · exact le_of_eq ((hM_deg J t).1 hJ)
    · have hf : rectI J = false := Bool.eq_false_iff.mpr hJ
      dsimp only [Mat]
      have : (∑ c : Fin L, M J c t) = 0 :=
        Finset.sum_eq_zero fun c _ => (hM_deg J t).2 hf c
      omega
  obtain ⟨X, hX_row, hX_col, hX_sum⟩ :=
    koenig_typed_decomp (κ := {r // r ∈ RI}) Mat hMat_row hMat_col
  have hX_col_eq : ∀ (r : {r // r ∈ RI}) (J : Fin n) (t : Fin (C J).card),
      rectI J = true → ∑ c : Fin L, X r c ⟨J, t⟩ = 1 := by
    intro r J t hJ
    refine eq_one_of_le_one_of_sum_eq_card (fun r' : {r // r ∈ RI} => ∑ c : Fin L, X r' c ⟨J, t⟩)
      (fun r' => hX_col r' ⟨J, t⟩) ?_ r
    rw [Finset.sum_comm]
    calc
      (∑ c : Fin L, ∑ r' : {r // r ∈ RI}, X r' c ⟨J, t⟩)
          = ∑ c : Fin L, M J c t := Finset.sum_congr rfl fun c _ => hX_sum c ⟨J, t⟩
      _ = RI.card := (hM_deg J t).1 hJ
      _ = Fintype.card {r // r ∈ RI} := hcard_RI.symm
  let x : {r // r ∈ RI} → Fin L → Fin n → ℕ :=
    fun r c J => ∑ t : Fin (C J).card, X r c ⟨J, t⟩
  refine ⟨x, ?_, ?_, ?_, ?_⟩
  · intro r c
    have : (∑ J : Fin n, x r c J) = ∑ q : Copy, X r c q := by
      dsimp only [x, Copy]
      rw [Fintype.sum_sigma]
    rw [this]
    exact hX_row r c
  · intro r J hJ
    dsimp only [x]
    rw [Finset.sum_comm]
    calc
      (∑ t : Fin (C J).card, ∑ c : Fin L, X r c ⟨J, t⟩)
          = ∑ _t : Fin (C J).card, 1 := Finset.sum_congr rfl fun t _ => hX_col_eq r J t hJ
      _ = (C J).card := by simp
  · intro r c J hf
    dsimp only [x]
    refine Finset.sum_eq_zero fun t _ => ?_
    have hsum0 : (∑ r' : {r // r ∈ RI}, X r' c ⟨J, t⟩) = 0 := by
      rw [hX_sum c ⟨J, t⟩]
      exact (hM_deg J t).2 hf c
    have hle := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ r) (f := fun r' => X r' c ⟨J, t⟩)
    omega
  · intro c J
    dsimp only [x]
    rw [Finset.sum_comm]
    calc
      (∑ t : Fin (C J).card, ∑ r : {r // r ∈ RI}, X r c ⟨J, t⟩)
          = ∑ t : Fin (C J).card, M J c t := Finset.sum_congr rfl fun t _ => hX_sum c ⟨J, t⟩
      _ = cntI c J := hM_sum J c

/-- **Lemma 1 (The Block Lemma, `README.md`)**: there is a Latin tableau of shape `yd` with colours
in `0 .. L-1` occupying `cnt c I J` boxes of `R I × C J` if and only if `(a)`, `(b)`, `(c)` hold. -/
theorem block_lemma {m n L : ℕ} (yd : YoungDiagram)
    (R : Fin m → Finset ℕ) (C : Fin n → Finset ℕ)
    (rect : Fin m → Fin n → Bool) (cnt : Fin L → Fin m → Fin n → ℕ)
    (hR_disj : ∀ I₁ I₂, I₁ ≠ I₂ → Disjoint (R I₁) (R I₂))
    (hC_disj : ∀ J₁ J₂, J₁ ≠ J₂ → Disjoint (C J₁) (C J₂))
    (hcells : ∀ i j, (i, j) ∈ yd ↔ ∃ I J, rect I J = true ∧ i ∈ R I ∧ j ∈ C J)
    (hcnt_zero : ∀ c I J, rect I J = false → cnt c I J = 0) :
    (∃ T : LatinTableau yd,
      (∀ z ∈ yd.cells, T.color z < L) ∧
      (∀ (c : Fin L) (I : Fin m) (J : Fin n),
        ((R I ×ˢ C J).filter (fun z => z ∈ yd.cells ∧ T.color z = c.val)).card = cnt c I J)) ↔
    ((∀ I J, rect I J = true → ∑ c : Fin L, cnt c I J = (R I).card * (C J).card) ∧
     (∀ (c : Fin L) I, ∑ J : Fin n, cnt c I J ≤ (R I).card) ∧
     (∀ (c : Fin L) J, ∑ I : Fin m, cnt c I J ≤ (C J).card)) := by
  have hrect_sub : ∀ I J, rect I J = true → R I ×ˢ C J ⊆ yd.cells := by
    intro I J hIJ z hz
    rcases Finset.mem_product.mp hz with ⟨hi, hj⟩
    rw [YoungDiagram.mem_cells, hcells]
    exact ⟨I, J, hIJ, hi, hj⟩
  have hrect_disj : ∀ I J, rect I J = false →
      ∀ z ∈ R I ×ˢ C J, z ∉ yd.cells := by
    intro I J hIJ z hz hmem
    rcases Finset.mem_product.mp hz with ⟨hi, hj⟩
    rw [YoungDiagram.mem_cells, hcells] at hmem
    rcases hmem with ⟨I', J', hIJ', hi', hj'⟩
    have hIeq : I = I' := by
      by_contra hne
      exact Finset.disjoint_left.mp (hR_disj I I' hne) hi hi'
    have hJeq : J = J' := by
      by_contra hne
      exact Finset.disjoint_left.mp (hC_disj J J' hne) hj hj'
    subst hIeq; subst hJeq
    rw [hIJ] at hIJ'
    cases hIJ'
  constructor
  · -- Necessity
    rintro ⟨T, hTL, hTcnt⟩
    refine ⟨?_, ?_, ?_⟩
    · intro I J hIJ
      simp only [← hTcnt _ I J]
      have hfib :
          (∑ c : Fin L, ((R I ×ˢ C J).filter (fun z => z ∈ yd.cells ∧ T.color z = c.val)).card) =
            (R I ×ˢ C J).card := by
        have hrew : ∀ c : Fin L,
            (R I ×ˢ C J).filter (fun z => z ∈ yd.cells ∧ T.color z = c.val) =
              (R I ×ˢ C J).filter (fun z => T.color z = c.val) := by
          intro c; ext z; simp only [Finset.mem_filter]
          exact ⟨fun ⟨h1, _, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨h1, hrect_sub I J hIJ h1, h3⟩⟩
        simp only [hrew]
        rcases (R I ×ˢ C J).eq_empty_or_nonempty with hemp | ⟨z₀, hz₀⟩
        · simp [hemp]
        · have hLpos : 0 < L := Nat.zero_lt_of_lt (hTL z₀ (hrect_sub I J hIJ hz₀))
          let g : ℕ × ℕ → Fin L := fun z =>
            if h : T.color z < L then ⟨T.color z, h⟩ else ⟨0, hLpos⟩
          rw [Finset.card_eq_sum_card_fiberwise (f := g) (t := Finset.univ)
            (fun _ _ => Finset.mem_univ _)]
          refine Finset.sum_congr rfl fun c _ => congr_arg Finset.card ?_
          ext z
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hz, hc⟩
            refine ⟨hz, ?_⟩
            ext
            simp [g, hc]
          · rintro ⟨hz, hg⟩
            refine ⟨hz, ?_⟩
            have hlt : T.color z < L := hTL z (hrect_sub I J hIJ hz)
            have hg' : (g z).val = c.val := congr_arg Fin.val hg
            simpa [g, hlt] using hg'
      rw [hfib, Finset.card_product]
    · intro c I
      simp only [← hTcnt c I _]
      -- Disjoint union over J : Fin n into {z ∈ yd.cells | z.1 ∈ R I ∧ T.color z = c.val}
      let S := yd.cells.filter (fun z => z.1 ∈ R I ∧ T.color z = c.val)
      have h1 : (∑ J : Fin n,
          ((R I ×ˢ C J).filter (fun z => z ∈ yd.cells ∧ T.color z = c.val)).card) ≤ S.card := by
        rw [← Finset.card_biUnion]
        · refine Finset.card_le_card fun z hz => ?_
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter,
            Finset.mem_product] at hz
          rcases hz with ⟨J, ⟨hri, _⟩, hmem, hcol⟩
          exact Finset.mem_filter.mpr ⟨hmem, hri, hcol⟩
        · intro J₁ _ J₂ _ hne
          refine Finset.disjoint_left.mpr fun z hz₁ hz₂ => ?_
          simp only [Finset.mem_filter, Finset.mem_product] at hz₁ hz₂
          exact Finset.disjoint_left.mp (hC_disj J₁ J₂ hne) hz₁.1.2 hz₂.1.2
      have h2 : S.card ≤ (R I).card := by
        have hinj : Set.InjOn Prod.fst (S : Set (ℕ × ℕ)) := by
          intro z₁ hz₁ z₂ hz₂ hfst
          simp only [Finset.mem_coe, S, Finset.mem_filter, YoungDiagram.mem_cells] at hz₁ hz₂
          rcases z₁ with ⟨i₁, j₁⟩; rcases z₂ with ⟨i₂, j₂⟩
          dsimp only at hfst
          subst hfst
          congr 1
          exact T.row_inj hz₁.1 hz₂.1 (hz₁.2.2.trans hz₂.2.2.symm)
        calc
          S.card = (S.image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ (R I).card := Finset.card_le_card fun i hi => by
            rcases Finset.mem_image.mp hi with ⟨z, hz, rfl⟩
            exact (Finset.mem_filter.mp hz).2.1
      exact h1.trans h2
    · intro c J
      simp only [← hTcnt c _ J]
      let S := yd.cells.filter (fun z => z.2 ∈ C J ∧ T.color z = c.val)
      have h1 : (∑ I : Fin m,
          ((R I ×ˢ C J).filter (fun z => z ∈ yd.cells ∧ T.color z = c.val)).card) ≤ S.card := by
        rw [← Finset.card_biUnion]
        · refine Finset.card_le_card fun z hz => ?_
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter,
            Finset.mem_product] at hz
          rcases hz with ⟨I, ⟨_, hcj⟩, hmem, hcol⟩
          exact Finset.mem_filter.mpr ⟨hmem, hcj, hcol⟩
        · intro I₁ _ I₂ _ hne
          refine Finset.disjoint_left.mpr fun z hz₁ hz₂ => ?_
          simp only [Finset.mem_filter, Finset.mem_product] at hz₁ hz₂
          exact Finset.disjoint_left.mp (hR_disj I₁ I₂ hne) hz₁.1.1 hz₂.1.1
      have h2 : S.card ≤ (C J).card := by
        have hinj : Set.InjOn Prod.snd (S : Set (ℕ × ℕ)) := by
          intro z₁ hz₁ z₂ hz₂ hsnd
          simp only [Finset.mem_coe, S, Finset.mem_filter, YoungDiagram.mem_cells] at hz₁ hz₂
          rcases z₁ with ⟨i₁, j₁⟩; rcases z₂ with ⟨i₂, j₂⟩
          dsimp only at hsnd
          subst hsnd
          congr 1
          exact T.col_inj hz₁.1 hz₂.1 (hz₁.2.2.trans hz₂.2.2.symm)
        calc
          S.card = (S.image Prod.snd).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ (C J).card := Finset.card_le_card fun j hj => by
            rcases Finset.mem_image.mp hj with ⟨z, hz, rfl⟩
            exact (Finset.mem_filter.mp hz).2.1
      exact h1.trans h2
  · -- Sufficiency
    rintro ⟨harea, hrow, hcol⟩
    have hstep1 : ∀ I : Fin m,
        ∃ x : {r // r ∈ R I} → Fin L → Fin n → ℕ,
          (∀ r c, ∑ J : Fin n, x r c J ≤ 1) ∧
          (∀ r J, rect I J = true → ∑ c : Fin L, x r c J = (C J).card) ∧
          (∀ r c J, rect I J = false → x r c J = 0) ∧
          (∀ c J, ∑ r : {r // r ∈ R I}, x r c J = cnt c I J) :=
      fun I => block_step1 (R I) C (rect I) (fun c J => cnt c I J)
        (fun c J => hcnt_zero c I J) (fun J => harea I J) (fun c => hrow c I)
    choose x hx_row hx_deg hx_zero hx_sum using hstep1
    let AllRows := Σ I : Fin m, {r // r ∈ R I}
    have hstep2 : ∀ J : Fin n,
        ∃ Y : {s // s ∈ C J} → AllRows → Fin L → ℕ,
          (∀ s c, ∑ p : AllRows, Y s p c ≤ 1) ∧
          (∀ s p, ∑ c : Fin L, Y s p c ≤ 1) ∧
          (∀ p c, ∑ s : {s // s ∈ C J}, Y s p c = x p.1 p.2 c J) := by
      intro J
      let HJ : AllRows → Fin L → ℕ := fun p c => x p.1 p.2 c J
      have hcard_CJ : Fintype.card {s // s ∈ C J} = (C J).card := Fintype.card_coe (C J)
      have hHJ_row : ∀ p : AllRows, ∑ c : Fin L, HJ p c ≤ Fintype.card {s // s ∈ C J} := by
        rintro ⟨I, r⟩
        rw [hcard_CJ]
        by_cases hIJ : rect I J = true
        · exact le_of_eq (hx_deg I r J hIJ)
        · have hf : rect I J = false := Bool.eq_false_iff.mpr hIJ
          dsimp only [HJ]
          have : (∑ c : Fin L, x I r c J) = 0 :=
            Finset.sum_eq_zero fun c _ => hx_zero I r c J hf
          omega
      have hHJ_col : ∀ c : Fin L, ∑ p : AllRows, HJ p c ≤ Fintype.card {s // s ∈ C J} := by
        intro c
        rw [hcard_CJ]
        change (∑ p : (Σ I : Fin m, {r // r ∈ R I}), x p.1 p.2 c J) ≤ (C J).card
        rw [Fintype.sum_sigma]
        have : (∑ I : Fin m, ∑ r : {r // r ∈ R I}, x I r c J) = ∑ I : Fin m, cnt c I J :=
          Finset.sum_congr rfl fun I _ => hx_sum I c J
        rw [this]
        exact hcol c J
      obtain ⟨Y, hY1, hY2, hY3⟩ :=
        koenig_typed_decomp (κ := {s // s ∈ C J}) HJ hHJ_row hHJ_col
      exact ⟨Y, hY2, hY1, hY3⟩
    choose Y hY_col hY_cell hY_sum using hstep2
    have hY_cell_eq : ∀ (I : Fin m) (J : Fin n) (r : {r // r ∈ R I}) (s : {s // s ∈ C J}),
        rect I J = true →
        ∃ c : Fin L, Y J s ⟨I, r⟩ c = 1 ∧ ∀ c', Y J s ⟨I, r⟩ c' = 1 → c' = c := by
      intro I J r s hIJ
      have hsum1 : ∑ c : Fin L, Y J s ⟨I, r⟩ c = 1 := by
        refine eq_one_of_le_one_of_sum_eq_card
          (fun s' : {s // s ∈ C J} => ∑ c : Fin L, Y J s' ⟨I, r⟩ c)
          (fun s' => hY_cell J s' ⟨I, r⟩) ?_ s
        rw [Finset.sum_comm]
        calc
          (∑ c : Fin L, ∑ s' : {s // s ∈ C J}, Y J s' ⟨I, r⟩ c)
              = ∑ c : Fin L, x I r c J := Finset.sum_congr rfl fun c _ => hY_sum J ⟨I, r⟩ c
          _ = (C J).card := hx_deg I r J hIJ
          _ = Fintype.card {s // s ∈ C J} := (Fintype.card_coe (C J)).symm
      exact exists_unique_of_le_one_of_sum_eq_one
        (fun c => Y J s ⟨I, r⟩ c)
        (fun c => single_le_one_of_sum_le_one _ (hY_cell J s ⟨I, r⟩) c)
        hsum1
    -- Define colouring on `yd` via Classical.choose of the unique block & colour
    classical
    let colorFn : ℕ × ℕ → ℕ := fun z =>
      if hz : z ∈ yd then
        let hEx := (hcells z.1 z.2).mp hz
        let I := Classical.choose hEx
        let hExJ := Classical.choose_spec hEx
        let J := Classical.choose hExJ
        let hSpec := Classical.choose_spec hExJ
        (Classical.choose (hY_cell_eq I J ⟨z.1, hSpec.2.1⟩ ⟨z.2, hSpec.2.2⟩ hSpec.1)).val
      else 0
    have hcolor_spec : ∀ (i j : ℕ) (I : Fin m) (J : Fin n)
        (hIJ : rect I J = true) (hi : i ∈ R I) (hj : j ∈ C J),
        ∃ c : Fin L, colorFn (i, j) = c.val ∧ Y J ⟨j, hj⟩ ⟨I, ⟨i, hi⟩⟩ c = 1 := by
      intro i j I J hIJ hi hj
      have hz : (i, j) ∈ yd := (hcells i j).mpr ⟨I, J, hIJ, hi, hj⟩
      have hcfn : colorFn (i, j) =
          let hEx := (hcells i j).mp hz
          let I' := Classical.choose hEx
          let hExJ := Classical.choose_spec hEx
          let J' := Classical.choose hExJ
          let hSpec := Classical.choose_spec hExJ
          (Classical.choose (hY_cell_eq I' J' ⟨i, hSpec.2.1⟩ ⟨j, hSpec.2.2⟩ hSpec.1)).val := by
        simp [colorFn, hz]
      rw [hcfn]
      set hEx := (hcells i j).mp hz
      set I' := Classical.choose hEx
      set hExJ := Classical.choose_spec hEx
      set J' := Classical.choose hExJ
      set hSpec := Classical.choose_spec hExJ
      have hIeq : I' = I := by
        by_contra hne
        exact Finset.disjoint_left.mp (hR_disj I' I hne) hSpec.2.1 hi
      have hJeq : J' = J := by
        by_contra hne
        exact Finset.disjoint_left.mp (hC_disj J' J hne) hSpec.2.2 hj
      let c := Classical.choose (hY_cell_eq I' J' ⟨i, hSpec.2.1⟩ ⟨j, hSpec.2.2⟩ hSpec.1)
      have hc : Y J' ⟨j, hSpec.2.2⟩ ⟨I', ⟨i, hSpec.2.1⟩⟩ c = 1 :=
        (Classical.choose_spec (hY_cell_eq I' J' ⟨i, hSpec.2.1⟩ ⟨j, hSpec.2.2⟩ hSpec.1)).1
      refine ⟨c, rfl, ?_⟩
      subst hIeq; subst hJeq
      exact hc
    let T : LatinTableau yd :=
      { color := colorFn
        row_inj := by
          intro i j₁ j₂ h₁ h₂ heq
          rcases (hcells i j₁).mp h₁ with ⟨I₁, J₁, hIJ₁, hi₁, hj₁⟩
          rcases (hcells i j₂).mp h₂ with ⟨I₂, J₂, hIJ₂, hi₂, hj₂⟩
          have hI : I₁ = I₂ := by
            by_contra hne
            exact Finset.disjoint_left.mp (hR_disj I₁ I₂ hne) hi₁ hi₂
          cases hI
          obtain ⟨c₁, hc₁_val, hc₁_Y⟩ := hcolor_spec i j₁ I₁ J₁ hIJ₁ hi₁ hj₁
          obtain ⟨c₂, hc₂_val, hc₂_Y⟩ := hcolor_spec i j₂ I₁ J₂ hIJ₂ hi₁ hj₂
          have hceq : c₁ = c₂ := Fin.ext (hc₁_val.symm.trans (heq.trans hc₂_val))
          cases hceq
          have hx₁ : 0 < x I₁ ⟨i, hi₁⟩ c₁ J₁ := by
            rw [← hY_sum J₁ ⟨I₁, ⟨i, hi₁⟩⟩ c₁]
            have := Finset.single_le_sum (fun _ _ => Nat.zero_le _)
              (Finset.mem_univ (⟨j₁, hj₁⟩ : {s // s ∈ C J₁}))
              (f := fun s => Y J₁ s ⟨I₁, ⟨i, hi₁⟩⟩ c₁)
            omega
          have hx₂ : 0 < x I₁ ⟨i, hi₁⟩ c₁ J₂ := by
            rw [← hY_sum J₂ ⟨I₁, ⟨i, hi₁⟩⟩ c₁]
            have := Finset.single_le_sum (fun _ _ => Nat.zero_le _)
              (Finset.mem_univ (⟨j₂, hj₂⟩ : {s // s ∈ C J₂}))
              (f := fun s => Y J₂ s ⟨I₁, ⟨i, hi₁⟩⟩ c₁)
            omega
          have hJ : J₁ = J₂ :=
            eq_of_pos_of_sum_le_one (fun J => x I₁ ⟨i, hi₁⟩ c₁ J) (hx_row I₁ ⟨i, hi₁⟩ c₁) hx₁ hx₂
          cases hJ
          have hsum_le1 : ∑ s : {s // s ∈ C J₁}, Y J₁ s ⟨I₁, ⟨i, hi₁⟩⟩ c₁ ≤ 1 := by
            rw [hY_sum J₁ ⟨I₁, ⟨i, hi₁⟩⟩ c₁]
            exact single_le_one_of_sum_le_one _ (hx_row I₁ ⟨i, hi₁⟩ c₁) J₁
          have hs_eq : (⟨j₁, hj₁⟩ : {s // s ∈ C J₁}) = ⟨j₂, hj₂⟩ :=
            eq_of_pos_of_sum_le_one _ hsum_le1 (by omega) (by omega)
          exact congr_arg Subtype.val hs_eq
        col_inj := by
          intro i₁ i₂ j h₁ h₂ heq
          rcases (hcells i₁ j).mp h₁ with ⟨I₁, J₁, hIJ₁, hi₁, hj₁⟩
          rcases (hcells i₂ j).mp h₂ with ⟨I₂, J₂, hIJ₂, hi₂, hj₂⟩
          have hJ : J₁ = J₂ := by
            by_contra hne
            exact Finset.disjoint_left.mp (hC_disj J₁ J₂ hne) hj₁ hj₂
          cases hJ
          obtain ⟨c₁, hc₁_val, hc₁_Y⟩ := hcolor_spec i₁ j I₁ J₁ hIJ₁ hi₁ hj₁
          obtain ⟨c₂, hc₂_val, hc₂_Y⟩ := hcolor_spec i₂ j I₂ J₁ hIJ₂ hi₂ hj₁
          have hceq : c₁ = c₂ := Fin.ext (hc₁_val.symm.trans (heq.trans hc₂_val))
          cases hceq
          have hp_eq : (⟨I₁, ⟨i₁, hi₁⟩⟩ : AllRows) = ⟨I₂, ⟨i₂, hi₂⟩⟩ :=
            eq_of_pos_of_sum_le_one (fun p : AllRows => Y J₁ ⟨j, hj₁⟩ p c₁)
              (hY_col J₁ ⟨j, hj₁⟩ c₁) (by omega) (by omega)
          have hI : I₁ = I₂ := congr_arg Sigma.fst hp_eq
          cases hI
          have hr : (⟨i₁, hi₁⟩ : {r // r ∈ R I₁}) = ⟨i₂, hi₂⟩ := eq_of_heq (Sigma.mk.inj hp_eq).2
          exact congr_arg Subtype.val hr }
    refine ⟨T, ?_, ?_⟩
    · intro z hz
      have hz' : z ∈ yd := hz
      rcases (hcells z.1 z.2).mp hz' with ⟨I, J, hIJ, hi, hj⟩
      obtain ⟨c, hc_val, _⟩ := hcolor_spec z.1 z.2 I J hIJ hi hj
      change colorFn (z.1, z.2) < L
      rw [hc_val]
      exact c.isLt
    · intro c I J
      by_cases hIJ : rect I J = true
      · have hiff : ∀ (r : {r // r ∈ R I}) (s : {s // s ∈ C J}),
            (T.color (r.1, s.1) = c.val) ↔ Y J s ⟨I, r⟩ c = 1 := by
          intro r s
          obtain ⟨c₀, hc₀_val, hc₀_Y⟩ := hcolor_spec r.1 s.1 I J hIJ r.2 s.2
          constructor
          · intro hcol_eq
            have : c₀ = c := Fin.ext (hc₀_val.symm.trans hcol_eq)
            rwa [← this]
          · intro hY1
            obtain ⟨cStar, _, hcStar_u⟩ := hY_cell_eq I J r s hIJ
            have h1 : c₀ = cStar := hcStar_u c₀ hc₀_Y
            have h2 : c = cStar := hcStar_u c hY1
            change colorFn (r.1, s.1) = c.val
            rw [hc₀_val, h1, h2]
        have hcard_eq :
            ((R I ×ˢ C J).filter (fun z => z ∈ yd.cells ∧ T.color z = c.val)).card =
              ∑ r : {r // r ∈ R I}, ∑ s : {s // s ∈ C J}, Y J s ⟨I, r⟩ c := by
          rw [Finset.card_filter]
          have hprod :
              (∑ z ∈ R I ×ˢ C J, if z ∈ yd.cells ∧ T.color z = c.val then 1 else 0) =
                ∑ r ∈ R I, ∑ s ∈ C J, if T.color (r, s) = c.val then 1 else 0 := by
            rw [Finset.sum_product]
            refine Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl fun s hs => ?_
            have hmem : (r, s) ∈ yd.cells :=
              hrect_sub I J hIJ (Finset.mem_product.mpr ⟨hr, hs⟩)
            simp [hmem]
          rw [hprod, ← Finset.sum_coe_sort (R I)]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [← Finset.sum_coe_sort (C J)]
          refine Finset.sum_congr rfl fun s _ => ?_
          simp only [hiff r s]
          have hle1 : Y J s ⟨I, r⟩ c ≤ 1 :=
            single_le_one_of_sum_le_one _ (hY_cell J s ⟨I, r⟩) c
          split_ifs <;> omega
        rw [hcard_eq]
        calc
          (∑ r : {r // r ∈ R I}, ∑ s : {s // s ∈ C J}, Y J s ⟨I, r⟩ c)
              = ∑ r : {r // r ∈ R I}, x I r c J :=
                Finset.sum_congr rfl fun r _ => hY_sum J ⟨I, r⟩ c
          _ = cnt c I J := hx_sum I c J
      · have hf : rect I J = false := Bool.eq_false_iff.mpr hIJ
        rw [hcnt_zero c I J hf]
        refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr ?_)
        intro z hz
        simp only [not_and]
        intro hmem
        exact absurd hmem (hrect_disj I J hf z hz)

/-- Packaging `block_lemma` into `HasLatinTableau yd μ`: if per-block counts sum to `(μ.parts.sort (· ≥ ·))[c]`
and satisfy `(a)`, `(b)`, `(c)`, then a Latin tableau of shape `yd` and type `μ` exists. -/
lemma hasLatinTableau_of_blockCounts {m n : ℕ} (yd : YoungDiagram) (μ : Nat.Partition yd.card)
    (R : Fin m → Finset ℕ) (C : Fin n → Finset ℕ) (rect : Fin m → Fin n → Bool)
    (cnt : Fin (μ.parts.sort (· ≥ ·)).length → Fin m → Fin n → ℕ)
    (hR_disj : ∀ I₁ I₂, I₁ ≠ I₂ → Disjoint (R I₁) (R I₂))
    (hC_disj : ∀ J₁ J₂, J₁ ≠ J₂ → Disjoint (C J₁) (C J₂))
    (hcells : ∀ i j, (i, j) ∈ yd ↔ ∃ I J, rect I J = true ∧ i ∈ R I ∧ j ∈ C J)
    (hcnt_zero : ∀ c I J, rect I J = false → cnt c I J = 0)
    (harea : ∀ I J, rect I J = true → ∑ c, cnt c I J = (R I).card * (C J).card)
    (hrow : ∀ c I, ∑ J, cnt c I J ≤ (R I).card)
    (hcol : ∀ c J, ∑ I, cnt c I J ≤ (C J).card)
    (hpart : ∀ c : Fin (μ.parts.sort (· ≥ ·)).length,
      (∑ I : Fin m, ∑ J : Fin n, cnt c I J) = (μ.parts.sort (· ≥ ·))[c.val]) :
    HasLatinTableau yd μ := by
  let ms : List ℕ := μ.parts.sort (· ≥ ·)
  let L : ℕ := ms.length
  obtain ⟨T, hTL, hTcnt⟩ :=
    (block_lemma yd R C rect cnt hR_disj hC_disj hcells hcnt_zero).mpr ⟨harea, hrow, hcol⟩
  have hcc_card : ∀ c : Fin L, (T.colorClass c.val).card = ms[c.val] := by
    intro c
    have hbi :
        T.colorClass c.val =
          (Finset.univ : Finset (Fin m × Fin n)).biUnion
            (fun p => (R p.1 ×ˢ C p.2).filter (fun z => z ∈ yd.cells ∧ T.color z = c.val)) := by
      ext ⟨i, j⟩
      simp only [LatinTableau.colorClass, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ,
        true_and, Finset.mem_product, Prod.exists]
      constructor
      · rintro ⟨hmem, hcol_eq⟩
        have hmem' : (i, j) ∈ yd := hmem
        rcases (hcells i j).mp hmem' with ⟨I, J, _, hi, hj⟩
        exact ⟨I, J, ⟨hi, hj⟩, hmem, hcol_eq⟩
      · rintro ⟨_, _, _, hmem, hcol_eq⟩
        exact ⟨hmem, hcol_eq⟩
    rw [hbi, Finset.card_biUnion]
    · rw [Fintype.sum_prod_type]
      calc
        (∑ I : Fin m, ∑ J : Fin n,
            ((R I ×ˢ C J).filter (fun z => z ∈ yd.cells ∧ T.color z = c.val)).card)
            = ∑ I : Fin m, ∑ J : Fin n, cnt c I J :=
              Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => hTcnt c I J
        _ = ms[c.val] := hpart c
    · intro p₁ _ p₂ _ hne
      refine Finset.disjoint_left.mpr fun z hz₁ hz₂ => ?_
      simp only [Finset.mem_filter, Finset.mem_product] at hz₁ hz₂
      by_cases h1 : p₁.1 = p₂.1
      · have h2 : p₁.2 ≠ p₂.2 := fun h2 => hne (Prod.ext h1 h2)
        exact Finset.disjoint_left.mp (hC_disj p₁.2 p₂.2 h2) hz₁.1.2 hz₂.1.2
      · exact Finset.disjoint_left.mp (hR_disj p₁.1 p₂.1 h1) hz₁.1.1 hz₂.1.1
  have hcolors : T.colors = Finset.range L := by
    ext k
    simp only [LatinTableau.colors, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hTL z hz
    · intro hk
      let c : Fin L := ⟨k, hk⟩
      have hmem_ms : ms[c.val] ∈ μ.parts := by
        have hm : ms[c.val] ∈ ms := List.getElem_mem hk
        rwa [Multiset.mem_sort] at hm
      have hpos : 0 < (T.colorClass k).card := by
        change 0 < (T.colorClass c.val).card
        rw [hcc_card c]
        exact μ.parts_pos hmem_ms
      rcases Finset.card_pos.mp hpos with ⟨z, hz⟩
      rcases Finset.mem_filter.mp hz with ⟨hz_mem, hz_col⟩
      exact ⟨z, hz_mem, hz_col⟩
  refine ⟨T, ?_⟩
  apply Nat.Partition.ext
  change (T.colors.val.map (fun k => (T.colorClass k).card)) = μ.parts
  rw [hcolors]
  have hlist : (List.range L).map (fun k => (T.colorClass k).card) = ms := by
    refine List.ext_getElem (by simp [L]) fun i hi₁ hi₂ => ?_
    simp only [List.getElem_map, List.getElem_range]
    exact hcc_card ⟨i, hi₂⟩
  calc
    (Finset.range L).val.map (fun k => (T.colorClass k).card)
        = ↑((List.range L).map (fun k => (T.colorClass k).card)) := rfl
    _ = (ms : Multiset ℕ) := congr_arg _ hlist
    _ = μ.parts := μ.parts.sort_eq (· ≥ ·)

/-! ## Section 4: Partial Latin Fillings, CDS (`α_r`, `δ_r`), Dominance & Necessity -/

/-- A subset `S` of boxes of `yd` can be filled with `r` colours under the Latin rule
(no colour repeats in any row or column). -/
def IsPartialLatin (yd : YoungDiagram) (r : ℕ) (S : Finset (ℕ × ℕ)) : Prop :=
  S ⊆ yd.cells ∧
  ∃ f : {z // z ∈ S} → Fin r,
    (∀ u v : {z // z ∈ S}, u.1.1 = v.1.1 → f u = f v → u = v) ∧
    (∀ u v : {z // z ∈ S}, u.1.2 = v.1.2 → f u = f v → u = v)

lemma isPartialLatin_empty (yd : YoungDiagram) (r : ℕ) : IsPartialLatin yd r ∅ :=
  ⟨Finset.empty_subset _, fun u => False.elim (Finset.notMem_empty u.1 u.2),
   fun u => False.elim (Finset.notMem_empty u.1 u.2),
   fun u => False.elim (Finset.notMem_empty u.1 u.2)⟩

/-- `α_r(yd)`: the largest number of boxes of `yd` that `r` colours can fill under the Latin rule. -/
noncomputable def alpha (yd : YoungDiagram) (r : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ S : Finset (ℕ × ℕ), IsPartialLatin yd r S ∧ S.card = k}

lemma alpha_bddAbove (yd : YoungDiagram) (r : ℕ) :
    BddAbove {k : ℕ | ∃ S : Finset (ℕ × ℕ), IsPartialLatin yd r S ∧ S.card = k} := by
  refine ⟨yd.card, ?_⟩
  rintro k ⟨S, hS, rfl⟩
  exact Finset.card_le_card hS.1

lemma alpha_nonempty (yd : YoungDiagram) (r : ℕ) :
    ({k : ℕ | ∃ S : Finset (ℕ × ℕ), IsPartialLatin yd r S ∧ S.card = k}).Nonempty :=
  ⟨0, ∅, isPartialLatin_empty yd r, Finset.card_empty⟩

lemma card_le_alpha {yd : YoungDiagram} {r : ℕ} {S : Finset (ℕ × ℕ)}
    (hS : IsPartialLatin yd r S) : S.card ≤ alpha yd r :=
  le_csSup (alpha_bddAbove yd r) ⟨S, hS, rfl⟩

lemma alpha_le_iff {yd : YoungDiagram} {r M : ℕ} :
    alpha yd r ≤ M ↔ ∀ S : Finset (ℕ × ℕ), IsPartialLatin yd r S → S.card ≤ M := by
  constructor
  · intro h S hS
    exact (card_le_alpha hS).trans h
  · intro h
    refine csSup_le (alpha_nonempty yd r) ?_
    rintro k ⟨S, hS, rfl⟩
    exact h S hS

@[simp]
lemma alpha_zero (yd : YoungDiagram) : alpha yd 0 = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [alpha_le_iff]
  rintro S ⟨_, f, _, _⟩
  have hemp : S = ∅ := by
    ext z
    simp only [Finset.notMem_empty, iff_false]
    intro hz
    exact Fin.elim0 (f ⟨z, hz⟩)
  simp [hemp]

lemma alpha_mono (yd : YoungDiagram) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    alpha yd r₁ ≤ alpha yd r₂ := by
  rw [alpha_le_iff]
  rintro S ⟨hsub, f, hrow, hcol⟩
  refine card_le_alpha ⟨hsub, fun u => Fin.castLE hr (f u), ?_, ?_⟩
  · intro u v hfst heq
    exact hrow u v hfst (Fin.ext (by simpa using congr_arg Fin.val heq))
  · intro u v hsnd heq
    exact hcol u v hsnd (Fin.ext (by simpa using congr_arg Fin.val heq))

lemma alpha_le_card (yd : YoungDiagram) (r : ℕ) : alpha yd r ≤ yd.card := by
  rw [alpha_le_iff]
  intro S hS
  exact Finset.card_le_card hS.1

/-- `δ_{r+1}(yd) = α_{r+1}(yd) − α_r(yd)`: the chromatic difference sequence (CDS), 0-indexed. -/
noncomputable def cds (yd : YoungDiagram) (r : ℕ) : ℕ :=
  alpha yd (r + 1) - alpha yd r

@[simp]
lemma sum_cds_range (yd : YoungDiagram) :
    ∀ k : ℕ, (∑ i ∈ Finset.range k, cds yd i) = alpha yd k
  | 0 => by simp
  | k + 1 => by
    rw [Finset.sum_range_succ, sum_cds_range yd k, cds]
    have hle : alpha yd k ≤ alpha yd (k + 1) := alpha_mono yd (Nat.le_succ k)
    omega

/-- Weakly decreasing list of parts of a partition `μ`. -/
def sortedParts {N : ℕ} (μ : Nat.Partition N) : List ℕ :=
  μ.parts.sort (· ≥ ·)

/-- `δ(yd) ≽ μ`: the chromatic difference sequence of `yd` dominates `μ`. -/
def cdsDominates (yd : YoungDiagram) (μ : Nat.Partition yd.card) : Prop :=
  ∀ k : ℕ, ((sortedParts μ).take k).sum ≤ ∑ i ∈ Finset.range k, cds yd i

/-- **The Latin Tableau Conjecture for shape `yd`**: a Latin tableau of shape `yd` and type `μ`
exists if and only if the chromatic difference sequence of `yd` dominates `μ`. -/
def LatinTableauConjectureFor (yd : YoungDiagram) : Prop :=
  ∀ μ : Nat.Partition yd.card, HasLatinTableau yd μ ↔ cdsDominates yd μ

/-- **Universal Necessity**: for every Young diagram `yd` and partition `μ`, if a Latin tableau of
shape `yd` and type `μ` exists, then `δ(yd) ≽ μ`. -/
theorem cdsDominates_of_hasLatinTableau (yd : YoungDiagram) (μ : Nat.Partition yd.card)
    (h : HasLatinTableau yd μ) : cdsDominates yd μ := by
  rcases h with ⟨T, rfl⟩
  intro k
  rw [sum_cds_range]
  rcases k with _ | k
  · simp
  · let r := k + 1
    let rel : ℕ → ℕ → Prop := fun c₁ c₂ => (T.colorClass c₁).card ≥ (T.colorClass c₂).card
    let cs : List ℕ := T.colors.toList.mergeSort (fun c₁ c₂ => decide (rel c₁ c₂))
    have hcs_perm : cs.Perm T.colors.toList := List.mergeSort_perm _ _
    have hcs_nodup : cs.Nodup := hcs_perm.nodup_iff.mpr T.colors.nodup_toList
    have hcs_pair : cs.Pairwise rel := by
      have hp := List.pairwise_mergeSort' rel T.colors.toList
      simpa [cs] using hp
    let ws : List ℕ := cs.map (fun c => (T.colorClass c).card)
    have hws_pair : ws.Pairwise (· ≥ ·) := hcs_pair.map (fun c => (T.colorClass c).card) fun _ _ h => h
    have hws_perm : ws.Perm (sortedParts T.type) := by
      rw [← Multiset.coe_eq_coe]
      calc
        (ws : Multiset ℕ)
            = (cs : Multiset ℕ).map (fun c => (T.colorClass c).card) := rfl
        _ = (T.colors.toList : Multiset ℕ).map (fun c => (T.colorClass c).card) := by
              rw [Multiset.coe_eq_coe.mpr hcs_perm]
        _ = T.colors.val.map (fun c => (T.colorClass c).card) := by simp
        _ = (sortedParts T.type : Multiset ℕ) := (T.type.parts.sort_eq (· ≥ ·)).symm
    have hws_eq : ws = sortedParts T.type :=
      hws_perm.eq_of_pairwise' hws_pair (Multiset.pairwise_sort T.type.parts (· ≥ ·))
    rw [← hws_eq, ← List.map_take]
    let csk : List ℕ := cs.take r
    have hcsk_nodup : csk.Nodup := hcs_nodup.sublist (List.take_sublist r cs)
    have hcsk_len : csk.length ≤ r := List.length_take_le r cs
    let S : Finset (ℕ × ℕ) := csk.toFinset.biUnion T.colorClass
    have hS_sub : S ⊆ yd.cells := by
      intro z hz
      rcases Finset.mem_biUnion.mp hz with ⟨c, _, hzc⟩
      exact (Finset.mem_filter.mp hzc).1
    have hS_card : S.card = (csk.map (fun c => (T.colorClass c).card)).sum := by
      rw [Finset.card_biUnion]
      · rw [List.sum_toFinset _ hcsk_nodup]
      · intro c₁ _ c₂ _ hne
        refine Finset.disjoint_left.mpr fun z hz₁ hz₂ => hne ?_
        have h1 := (Finset.mem_filter.mp hz₁).2
        have h2 := (Finset.mem_filter.mp hz₂).2
        exact h1.symm.trans h2
    rw [← hS_card]
    refine card_le_alpha ⟨hS_sub, ?_⟩
    have hmem_csk : ∀ u : {z // z ∈ S}, T.color u.1 ∈ csk := by
      intro u
      rcases Finset.mem_biUnion.mp u.2 with ⟨c, hc_mem, huc⟩
      have heq : T.color u.1 = c := (Finset.mem_filter.mp huc).2
      rw [heq]
      exact List.mem_toFinset.mp hc_mem
    let f : {z // z ∈ S} → Fin r := fun u =>
      ⟨csk.idxOf (T.color u.1), (List.idxOf_lt_length_of_mem (hmem_csk u)).trans_le hcsk_len⟩
    refine ⟨f, ?_, ?_⟩
    · intro u v hfst heq
      have hidx : csk.idxOf (T.color u.1) = csk.idxOf (T.color v.1) := congr_arg Fin.val heq
      have hcol_eq : T.color u.1 = T.color v.1 := by
        have h1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem (hmem_csk u))
        have h2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem (hmem_csk v))
        exact h1.symm.trans ((by simp [hidx] : csk[csk.idxOf (T.color u.1)]'(List.idxOf_lt_length_of_mem (hmem_csk u)) = csk[csk.idxOf (T.color v.1)]'(List.idxOf_lt_length_of_mem (hmem_csk v))).trans h2)
      ext1
      rcases u with ⟨⟨i₁, j₁⟩, hu⟩
      rcases v with ⟨⟨i₂, j₂⟩, hv⟩
      dsimp only at hfst hcol_eq ⊢
      subst hfst
      have hm₁ : (i₁, j₁) ∈ yd := hS_sub hu
      have hm₂ : (i₁, j₂) ∈ yd := hS_sub hv
      congr 1
      exact T.row_inj hm₁ hm₂ hcol_eq
    · intro u v hsnd heq
      have hidx : csk.idxOf (T.color u.1) = csk.idxOf (T.color v.1) := congr_arg Fin.val heq
      have hcol_eq : T.color u.1 = T.color v.1 := by
        have h1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem (hmem_csk u))
        have h2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem (hmem_csk v))
        exact h1.symm.trans ((by simp [hidx] : csk[csk.idxOf (T.color u.1)]'(List.idxOf_lt_length_of_mem (hmem_csk u)) = csk[csk.idxOf (T.color v.1)]'(List.idxOf_lt_length_of_mem (hmem_csk v))).trans h2)
      ext1
      rcases u with ⟨⟨i₁, j₁⟩, hu⟩
      rcases v with ⟨⟨i₂, j₂⟩, hv⟩
      dsimp only at hsnd hcol_eq ⊢
      subst hsnd
      have hm₁ : (i₁, j₁) ∈ yd := hS_sub hu
      have hm₂ : (i₂, j₁) ∈ yd := hS_sub hv
      congr 1
      exact T.col_inj hm₁ hm₂ hcol_eq

/-- **Universal Corner Upper Bound**: for any Young diagram `yd`, `r ≥ 0`, and `(i₀, j₀)`,
`α_r(yd) ≤ r(i₀ + j₀) + |{z ∈ yd | i₀ ≤ z.1 ∧ j₀ ≤ z.2}|`. -/
lemma alpha_le_corner (yd : YoungDiagram) (r i₀ j₀ : ℕ) :
    alpha yd r ≤ r * (i₀ + j₀) + (yd.cells.filter (fun z => i₀ ≤ z.1 ∧ j₀ ≤ z.2)).card := by
  rw [alpha_le_iff]
  rintro S ⟨hS_sub, f, hrow, hcol⟩
  let S₁ := S.filter (fun z => z.1 < i₀)
  let S₂ := S.filter (fun z => i₀ ≤ z.1 ∧ z.2 < j₀)
  let S₃ := S.filter (fun z => i₀ ≤ z.1 ∧ j₀ ≤ z.2)
  have hcov : S ⊆ S₁ ∪ (S₂ ∪ S₃) := by
    intro z hz
    simp only [Finset.mem_union, S₁, S₂, S₃, Finset.mem_filter]
    by_cases hi : z.1 < i₀
    · exact Or.inl ⟨hz, hi⟩
    · right
      by_cases hj : z.2 < j₀
      · exact Or.inl ⟨hz, Nat.le_of_not_lt hi, hj⟩
      · exact Or.inr ⟨hz, Nat.le_of_not_lt hi, Nat.le_of_not_lt hj⟩
  have hS₁ : S₁.card ≤ r * i₀ := by
    let g₁ : {z // z ∈ S₁} → Finset.range i₀ × Fin r := fun u =>
      ⟨⟨u.1.1, Finset.mem_range.mpr (Finset.mem_filter.mp u.2).2⟩,
       f ⟨u.1, (Finset.mem_filter.mp u.2).1⟩⟩
    have hg₁ : Function.Injective g₁ := by
      intro u v heq
      have hfst : u.1.1 = v.1.1 := congr_arg (fun p => p.1.1) heq
      have hf : f ⟨u.1, (Finset.mem_filter.mp u.2).1⟩ = f ⟨v.1, (Finset.mem_filter.mp v.2).1⟩ :=
        congr_arg Prod.snd heq
      have huv := hrow _ _ hfst hf
      exact Subtype.ext (congr_arg (fun w : {z // z ∈ S} => w.1) huv)
    have hcard := Fintype.card_le_of_injective g₁ hg₁
    simpa [Fintype.card_prod, Fintype.card_coe, mul_comm] using hcard
  have hS₂ : S₂.card ≤ r * j₀ := by
    let g₂ : {z // z ∈ S₂} → Finset.range j₀ × Fin r := fun u =>
      ⟨⟨u.1.2, Finset.mem_range.mpr (Finset.mem_filter.mp u.2).2.2⟩,
       f ⟨u.1, (Finset.mem_filter.mp u.2).1⟩⟩
    have hg₂ : Function.Injective g₂ := by
      intro u v heq
      have hsnd : u.1.2 = v.1.2 := congr_arg (fun p => p.1.1) heq
      have hf : f ⟨u.1, (Finset.mem_filter.mp u.2).1⟩ = f ⟨v.1, (Finset.mem_filter.mp v.2).1⟩ :=
        congr_arg Prod.snd heq
      have huv := hcol _ _ hsnd hf
      exact Subtype.ext (congr_arg (fun w : {z // z ∈ S} => w.1) huv)
    have hcard := Fintype.card_le_of_injective g₂ hg₂
    simpa [Fintype.card_prod, Fintype.card_coe, mul_comm] using hcard
  have hS₃ : S₃.card ≤ (yd.cells.filter (fun z => i₀ ≤ z.1 ∧ j₀ ≤ z.2)).card :=
    Finset.card_le_card (Finset.filter_subset_filter _ hS_sub)
  have hunion : S.card ≤ S₁.card + S₂.card + S₃.card := by
    calc
      S.card ≤ (S₁ ∪ (S₂ ∪ S₃)).card := Finset.card_le_card hcov
      _ ≤ S₁.card + (S₂ ∪ S₃).card := Finset.card_union_le _ _
      _ ≤ S₁.card + (S₂.card + S₃.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ = S₁.card + S₂.card + S₃.card := by omega
  have : r * i₀ + r * j₀ = r * (i₀ + j₀) := (Nat.mul_add r i₀ j₀).symm
  omega

/-- **Sorted Tail Majorization**: for any weakly decreasing list `w : List ℕ` and threshold `t`,
there exists `k ≤ w.length` such that `(w.map (· - t)).sum + k * t = (w.take k).sum`. -/
lemma exists_take_eq_sum_sub_add :
    ∀ (w : List ℕ), w.Pairwise (· ≥ ·) → ∀ (t : ℕ),
      ∃ k : ℕ, (w.map (· - t)).sum + k * t = (w.take k).sum
  | [], _, _ => ⟨0, by simp⟩
  | x :: xs, hw, t => by
    rcases List.pairwise_cons.mp hw with ⟨hx_ge, hxs⟩
    by_cases htx : t < x
    · obtain ⟨k', hk'⟩ := exists_take_eq_sum_sub_add xs hxs t
      refine ⟨k' + 1, ?_⟩
      simp only [List.map_cons, List.sum_cons, List.take_succ_cons]
      have : (k' + 1) * t = k' * t + t := Nat.succ_mul k' t
      omega
    · refine ⟨0, ?_⟩
      have hzero : ∀ y ∈ x :: xs, y - t = 0 := by
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hmem
        · omega
        · have := hx_ge y hmem
          omega
      have hmap0 : ((x :: xs).map (· - t)).sum = 0 := by
        rw [List.sum_eq_zero_iff]
        intro z hz
        rcases List.mem_map.mp hz with ⟨y, hy, rfl⟩
        exact hzero y hy
      rw [hmap0]
      simp

lemma list_sum_min_add_sum_sub (w : List ℕ) (t : ℕ) :
    (w.map (fun m => min m t)).sum + (w.map (fun m => m - t)).sum = w.sum := by
  induction w with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    omega

/-! ## Section 5: Partition Helpers, Empty Diagram & Rectangular Shapes `(a^p)` -/

lemma sortedParts_pairwise {N : ℕ} (μ : Nat.Partition N) :
    (sortedParts μ).Pairwise (· ≥ ·) :=
  Multiset.pairwise_sort μ.parts (· ≥ ·)

@[simp]
lemma sortedParts_sum {N : ℕ} (μ : Nat.Partition N) :
    (sortedParts μ).sum = N := by
  calc
    (sortedParts μ).sum = ((sortedParts μ : Multiset ℕ)).sum := (Multiset.sum_coe _).symm
    _ = μ.parts.sum := by rw [sortedParts, μ.parts.sort_eq (· ≥ ·)]
    _ = N := μ.parts_sum

lemma sortedParts_pos {N : ℕ} (μ : Nat.Partition N) {m : ℕ} (hm : m ∈ sortedParts μ) :
    0 < m :=
  μ.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp hm)

lemma le_headD_of_mem_sortedParts {N : ℕ} (μ : Nat.Partition N) {m : ℕ}
    (hm : m ∈ sortedParts μ) : m ≤ (sortedParts μ).headD 0 := by
  have hp := sortedParts_pairwise μ
  cases h : sortedParts μ with
  | nil =>
    rw [h] at hm
    cases hm
  | cons x xs =>
    rw [h] at hm hp
    simp only [List.headD_cons]
    rcases List.mem_cons.mp hm with rfl | hmem
    · exact le_rfl
    · exact (List.pairwise_cons.mp hp).1 m hmem

lemma headD_sortedParts_eq_take_one {N : ℕ} (μ : Nat.Partition N) :
    (sortedParts μ).headD 0 = ((sortedParts μ).take 1).sum := by
  cases sortedParts μ <;> simp

lemma headD_sortedParts_le_alpha_one {yd : YoungDiagram} {μ : Nat.Partition yd.card}
    (h : cdsDominates yd μ) : (sortedParts μ).headD 0 ≤ alpha yd 1 := by
  rw [headD_sortedParts_eq_take_one]
  have h1 := h 1
  rwa [sum_cds_range] at h1

/-- Build a `Nat.Partition M` from a weakly decreasing list `w` of positive naturals summing to `M`. -/
def partitionOfSortedList {M : ℕ} (w : List ℕ) (hpos : ∀ x ∈ w, 0 < x) (hsum : w.sum = M) :
    Nat.Partition M where
  parts := (w : Multiset ℕ)
  parts_pos := fun {x} hx => hpos x (Multiset.mem_coe.mp hx)
  parts_sum := by rw [Multiset.sum_coe, hsum]

@[simp]
lemma sortedParts_partitionOfSortedList {M : ℕ} (w : List ℕ)
    (hw : w.Pairwise (· ≥ ·)) (hpos : ∀ x ∈ w, 0 < x) (hsum : w.sum = M) :
    sortedParts (partitionOfSortedList w hpos hsum) = w := by
  have hperm : (sortedParts (partitionOfSortedList w hpos hsum)).Perm w := by
    rw [← Multiset.coe_eq_coe]
    exact (w : Multiset ℕ).sort_eq (· ≥ ·)
  exact hperm.eq_of_pairwise' (Multiset.pairwise_sort _ (· ≥ ·)) hw

private lemma sum_fin_getElem : ∀ (l : List ℕ), (∑ i : Fin l.length, l[i.val]) = l.sum
  | [] => by simp
  | x :: xs => by
    simp only [List.length_cons, List.sum_cons]
    rw [Fin.sum_univ_succ]
    simp [sum_fin_getElem xs]

private lemma pairwise_ge_replicate (a : ℕ) : ∀ p : ℕ, (List.replicate p a).Pairwise (· ≥ ·)
  | 0 => List.Pairwise.nil
  | p + 1 =>
    List.pairwise_cons.mpr
      ⟨fun _ hx => by rw [(List.mem_replicate.mp hx).2], pairwise_ge_replicate a p⟩

/-- **Theorem A (Empty Young Diagram `⊥`)**: the Latin Tableau Conjecture holds for `⊥`. -/
theorem theoremA_bot : LatinTableauConjectureFor ⊥ := by
  intro μ
  constructor
  · exact cdsDominates_of_hasLatinTableau ⊥ μ
  · intro _
    let T : LatinTableau ⊥ :=
      { color := fun _ => 0
        row_inj := fun {_ _ _} hm => by simp at hm
        col_inj := fun {_ _ _} hm => by simp at hm }
    refine ⟨T, ?_⟩
    apply Nat.Partition.ext
    have hT : T.type.parts = 0 := by
      have hc : T.colors = ∅ := by
        ext k
        simp [LatinTableau.colors]
      simp [LatinTableau.type, hc]
    have hμ : μ.parts = 0 := by
      have hsum : μ.parts.sum = 0 := by
        simpa [YoungDiagram.card] using μ.parts_sum
      rw [Multiset.eq_zero_iff_forall_notMem]
      intro x hx
      have hpos : 0 < x := μ.parts_pos hx
      have hle : x ≤ μ.parts.sum := Multiset.le_sum_of_mem hx
      omega
    rw [hT, hμ]

/-- The rectangular Young diagram `(a^p)` with `p` rows of length `a`. -/
def rectDiagram (a p : ℕ) : YoungDiagram :=
  YoungDiagram.ofRowLens (List.replicate p a) ((pairwise_ge_replicate a p).sortedGE)

lemma mem_rectDiagram {a p : ℕ} {z : ℕ × ℕ} :
    z ∈ rectDiagram a p ↔ z.1 < p ∧ z.2 < a := by
  rw [rectDiagram, YoungDiagram.mem_ofRowLens]
  constructor
  · rintro ⟨h1, h2⟩
    simp only [List.length_replicate] at h1
    simpa [List.getElem_replicate] using And.intro h1 h2
  · rintro ⟨h1, h2⟩
    refine ⟨by simpa using h1, ?_⟩
    simpa [List.getElem_replicate] using h2

lemma rectDiagram_cells (a p : ℕ) :
    (rectDiagram a p).cells = Finset.range p ×ˢ Finset.range a := by
  ext z
  simp [YoungDiagram.mem_cells, mem_rectDiagram]

@[simp]
lemma rectDiagram_card (a p : ℕ) : (rectDiagram a p).card = p * a := by
  simp [YoungDiagram.card, rectDiagram_cells]

lemma alpha_rect_le (a p k : ℕ) :
    alpha (rectDiagram a p) k ≤ min (p * a) (k * min a p) := by
  have hcard : alpha (rectDiagram a p) k ≤ p * a := by
    simpa [rectDiagram_card] using alpha_le_card (rectDiagram a p) k
  have ha : alpha (rectDiagram a p) k ≤ k * a := by
    have h := alpha_le_corner (rectDiagram a p) k 0 a
    have hemp : ((rectDiagram a p).cells.filter (fun z => 0 ≤ z.1 ∧ a ≤ z.2)) = ∅ := by
      ext z
      simp only [Finset.mem_filter, YoungDiagram.mem_cells, mem_rectDiagram,
        Finset.notMem_empty, iff_false]
      omega
    rw [hemp] at h
    simpa using h
  have hp : alpha (rectDiagram a p) k ≤ k * p := by
    have h := alpha_le_corner (rectDiagram a p) k p 0
    have hemp : ((rectDiagram a p).cells.filter (fun z => p ≤ z.1 ∧ 0 ≤ z.2)) = ∅ := by
      ext z
      simp only [Finset.mem_filter, YoungDiagram.mem_cells, mem_rectDiagram,
        Finset.notMem_empty, iff_false]
      omega
    rw [hemp] at h
    simpa using h
  rcases le_total a p with hap | hpa
  · rw [Nat.min_eq_left hap]
    exact le_min hcard ha
  · rw [Nat.min_eq_right hpa]
    exact le_min hcard hp

theorem hasLatinTableau_rect_of_headD_le (a p : ℕ)
    (μ : Nat.Partition (rectDiagram a p).card)
    (hmax : (sortedParts μ).headD 0 ≤ min a p) :
    HasLatinTableau (rectDiagram a p) μ := by
  let ms := sortedParts μ
  have hmem_le : ∀ c : Fin ms.length, ms[c.val] ≤ min a p := fun c =>
    (le_headD_of_mem_sortedParts μ (List.getElem_mem c.isLt)).trans hmax
  refine hasLatinTableau_of_blockCounts (rectDiagram a p) μ
    (fun _ : Fin 1 => Finset.range p)
    (fun _ : Fin 1 => Finset.range a)
    (fun _ _ => true)
    (fun c _ _ => ms[c.val])
    (fun I J hne => False.elim (hne (Subsingleton.elim I J)))
    (fun I J hne => False.elim (hne (Subsingleton.elim I J)))
    ?_
    (fun _ _ _ h => False.elim (Bool.noConfusion h))
    ?_ ?_ ?_ ?_
  · intro i j
    rw [mem_rectDiagram]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨0, 0, rfl, Finset.mem_range.mpr h1, Finset.mem_range.mpr h2⟩
    · rintro ⟨_, _, _, h1, h2⟩
      exact ⟨Finset.mem_range.mp h1, Finset.mem_range.mp h2⟩
  · intro _ _ _
    change (∑ c : Fin ms.length, ms[c.val]) = (Finset.range p).card * (Finset.range a).card
    rw [sum_fin_getElem, sortedParts_sum, rectDiagram_card, Finset.card_range, Finset.card_range]
  · intro c _
    have hc := hmem_le c
    simp only [Fin.sum_univ_one, Finset.card_range]
    omega
  · intro c _
    have hc := hmem_le c
    simp only [Fin.sum_univ_one, Finset.card_range]
    omega
  · intro c
    simp only [Fin.sum_univ_one]
    rfl

/-- Characterization of feasible types for a rectangular shape `(a^p)`: a Latin tableau of shape
`(a^p)` and type `μ` exists if and only if `μ₁ ≤ min(a, p)`. -/
theorem hasLatinTableau_rect_iff (a p : ℕ) (μ : Nat.Partition (rectDiagram a p).card) :
    HasLatinTableau (rectDiagram a p) μ ↔ (sortedParts μ).headD 0 ≤ min a p := by
  constructor
  · intro h
    have hdom := cdsDominates_of_hasLatinTableau (rectDiagram a p) μ h
    have h1 := headD_sortedParts_le_alpha_one hdom
    have h2 := alpha_rect_le a p 1
    omega
  · exact hasLatinTableau_rect_of_headD_le a p μ

/-- **Theorem A (Rectangular Shapes `(a^p)`)**: the Latin Tableau Conjecture holds for every
rectangular Young diagram `(a^p)`. -/
theorem theoremA_rect (a p : ℕ) : LatinTableauConjectureFor (rectDiagram a p) := by
  intro μ
  constructor
  · exact cdsDominates_of_hasLatinTableau (rectDiagram a p) μ
  · intro hdom
    have h1 := headD_sortedParts_le_alpha_one hdom
    have h2 := alpha_rect_le a p 1
    exact hasLatinTableau_rect_of_headD_le a p μ (by omega)

/-- Exact chromatic capacity `α_k` for rectangular shapes `(a^p)`. -/
theorem alpha_rect_eq (a p k : ℕ) :
    alpha (rectDiagram a p) k = min (p * a) (k * min a p) := by
  apply le_antisymm (alpha_rect_le a p k)
  by_cases hpa : p * a = 0
  · simp [hpa]
  · have hp_pos : 0 < p := Nat.pos_of_ne_zero fun hp0 => hpa (by simp [hp0])
    have ha_pos : 0 < a := Nat.pos_of_ne_zero fun ha0 => hpa (by simp [ha0])
    let d := min a p
    have hd_pos : 0 < d := lt_min ha_pos hp_pos
    let N := (rectDiagram a p).card
    have hN : N = p * a := rectDiagram_card a p
    let q := N / d
    let r := N % d
    have hr_lt : r < d := Nat.mod_lt N hd_pos
    let tail : List ℕ := if r = 0 then [] else [r]
    let w : List ℕ := List.replicate q d ++ tail
    have hw_pair : w.Pairwise (· ≥ ·) := by
      refine List.pairwise_append.mpr ⟨pairwise_ge_replicate d q, ?_, ?_⟩
      · by_cases hr0 : r = 0 <;> simp [tail, hr0]
      · intro x hx y hy
        rw [(List.mem_replicate.mp hx).2]
        by_cases hr0 : r = 0
        · simp [tail, hr0] at hy
        · simp only [tail, hr0, ↓reduceIte, List.mem_singleton] at hy
          omega
    have hw_pos : ∀ x ∈ w, 0 < x := by
      intro x hx
      rcases List.mem_append.mp hx with hx1 | hx2
      · rw [(List.mem_replicate.mp hx1).2]
        exact hd_pos
      · by_cases hr0 : r = 0
        · simp [tail, hr0] at hx2
        · simp only [tail, hr0, ↓reduceIte, List.mem_singleton] at hx2
          omega
    have hw_sum : w.sum = N := by
      have hdiv : d * (N / d) + N % d = N := Nat.div_add_mod N d
      by_cases hr0 : r = 0
      · simp only [w, tail, hr0, ↓reduceIte, List.append_nil, List.sum_replicate, smul_eq_mul]
        have : N % d = 0 := hr0
        have : q * d = d * (N / d) := Nat.mul_comm q d
        omega
      · simp only [w, tail, hr0, ↓reduceIte, List.sum_append, List.sum_replicate, smul_eq_mul,
          List.sum_singleton]
        have : q * d = d * (N / d) := Nat.mul_comm q d
        omega
    let μ : Nat.Partition N := partitionOfSortedList w hw_pos hw_sum
    have hsorted : sortedParts μ = w := sortedParts_partitionOfSortedList w hw_pair hw_pos hw_sum
    have hhead : (sortedParts μ).headD 0 ≤ min a p := by
      rw [hsorted]
      cases h : w with
      | nil => simp
      | cons x xs =>
        have hx : x ∈ w := by rw [h]; exact List.mem_cons_self
        rcases List.mem_append.mp hx with hx1 | hx2
        · rw [(List.mem_replicate.mp hx1).2]
          exact le_rfl
        · by_cases hr0 : r = 0
          · simp [tail, hr0] at hx2
          · simp only [tail, hr0, ↓reduceIte, List.mem_singleton] at hx2
            simp only [List.headD_cons]
            omega
    have htab := hasLatinTableau_rect_of_headD_le a p μ hhead
    have hdom := cdsDominates_of_hasLatinTableau (rectDiagram a p) μ htab
    have hk_dom : (w.take k).sum ≤ alpha (rectDiagram a p) k := by
      have h := hdom k
      rwa [hsorted, sum_cds_range] at h
    refine le_trans ?_ hk_dom
    by_cases hkq : k ≤ q
    · have htake : w.take k = List.replicate k d := by
        rw [List.take_append_of_le_length (by simpa using hkq), List.take_replicate,
          Nat.min_eq_left hkq]
      rw [htake, List.sum_replicate, smul_eq_mul]
      exact min_le_right (p * a) (k * d)
    · have hlen : w.length ≤ k := by
        by_cases hr0 : r = 0 <;> simp [w, tail, hr0] <;> omega
      rw [List.take_of_length_le hlen, hw_sum, hN]
      exact min_le_left (p * a) (k * d)

/-! ## Section 6: Two-Part Shapes `(a^p, b^q)` — Theorem B, Lemma 5 & Theorem A -/

private lemma pairwise_ge_twoPart {a b : ℕ} (p q : ℕ) (hab : b ≤ a) :
    (List.replicate p a ++ List.replicate q b).Pairwise (· ≥ ·) :=
  List.pairwise_append.mpr
    ⟨pairwise_ge_replicate a p, pairwise_ge_replicate b q, fun x hx y hy => by
      rw [(List.mem_replicate.mp hx).2, (List.mem_replicate.mp hy).2]
      exact hab⟩

/-- The two-part Young diagram `(a^p, b^q)` with `p` rows of length `a` followed by `q` rows of
length `b` (`b ≤ a`). -/
def twoPartDiagram (a b p q : ℕ) (hab : b ≤ a) : YoungDiagram :=
  YoungDiagram.ofRowLens (List.replicate p a ++ List.replicate q b)
    ((pairwise_ge_twoPart p q hab).sortedGE)

lemma mem_twoPartDiagram {a b p q : ℕ} {hab : b ≤ a} {z : ℕ × ℕ} :
    z ∈ twoPartDiagram a b p q hab ↔
      (z.1 < p ∧ z.2 < a) ∨ (p ≤ z.1 ∧ z.1 < p + q ∧ z.2 < b) := by
  rw [twoPartDiagram, YoungDiagram.mem_ofRowLens]
  constructor
  · rintro ⟨h1, h2⟩
    simp only [List.length_append, List.length_replicate] at h1
    by_cases hlt : z.1 < p
    · left
      rw [List.getElem_append_left (by simpa using hlt), List.getElem_replicate] at h2
      exact ⟨hlt, h2⟩
    · right
      have hge : p ≤ z.1 := Nat.le_of_not_lt hlt
      rw [List.getElem_append_right (by simpa using hge), List.getElem_replicate] at h2
      exact ⟨hge, h1, h2⟩
  · rintro (⟨h1, h2⟩ | ⟨hge, h1, h2⟩)
    · refine ⟨by simp; omega, ?_⟩
      rw [List.getElem_append_left (by simpa using h1), List.getElem_replicate]
      exact h2
    · refine ⟨by simp; omega, ?_⟩
      rw [List.getElem_append_right (by simpa using hge), List.getElem_replicate]
      exact h2

lemma twoPartDiagram_cells (a b p q : ℕ) (hab : b ≤ a) :
    (twoPartDiagram a b p q hab).cells =
      (Finset.range p ×ˢ Finset.range a) ∪ (Finset.Ico p (p + q) ×ˢ Finset.range b) := by
  ext z
  simp only [YoungDiagram.mem_cells, mem_twoPartDiagram, Finset.mem_union, Finset.mem_product,
    Finset.mem_range, Finset.mem_Ico]
  tauto

@[simp]
lemma twoPartDiagram_card (a b p q : ℕ) (hab : b ≤ a) :
    (twoPartDiagram a b p q hab).card = p * a + q * b := by
  rw [YoungDiagram.card, twoPartDiagram_cells]
  rw [Finset.card_union_of_disjoint]
  · simp
  · refine Finset.disjoint_left.mpr fun z hz1 hz2 => ?_
    simp only [Finset.mem_product, Finset.mem_range, Finset.mem_Ico] at hz1 hz2
    omega

/-- Closed-form chromatic capacity formula for `(a^p, b^q)` (Lemma 5):
`min(pa + qb, p(a − b) + kb, ka, kp + qb, k(p + b), k(p + q))`. -/
def alphaTwoPartFormula (a b p q k : ℕ) : ℕ :=
  min (p * a + q * b)
    (min (p * (a - b) + k * b)
      (min (k * a)
        (min (k * p + q * b)
          (min (k * (p + b)) (k * (p + q))))))

/-- Upper bound half of Lemma 5 via `alpha_le_corner` at the six corners
`(0, 0), (0, b), (0, a), (p, 0), (p, b), (p + q, 0)`. -/
lemma alpha_twoPart_le (a b p q : ℕ) (hab : b ≤ a) (k : ℕ) :
    alpha (twoPartDiagram a b p q hab) k ≤ alphaTwoPartFormula a b p q k := by
  let yd := twoPartDiagram a b p q hab
  have h1 : alpha yd k ≤ p * a + q * b := by
    simpa [yd, twoPartDiagram_card] using alpha_le_card yd k
  have h2 : alpha yd k ≤ p * (a - b) + k * b := by
    have h := alpha_le_corner yd k 0 b
    have hfil : yd.cells.filter (fun z => 0 ≤ z.1 ∧ b ≤ z.2) =
        Finset.range p ×ˢ Finset.Ico b a := by
      ext z
      simp only [yd, Finset.mem_filter, YoungDiagram.mem_cells, mem_twoPartDiagram,
        Finset.mem_product, Finset.mem_range, Finset.mem_Ico]
      omega
    rw [hfil] at h
    simp only [Finset.card_product, Finset.card_range, Nat.card_Ico, zero_add] at h
    omega
  have h3 : alpha yd k ≤ k * a := by
    have h := alpha_le_corner yd k 0 a
    have hfil : yd.cells.filter (fun z => 0 ≤ z.1 ∧ a ≤ z.2) = ∅ := by
      ext z
      simp only [yd, Finset.mem_filter, YoungDiagram.mem_cells, mem_twoPartDiagram,
        Finset.notMem_empty, iff_false]
      omega
    rw [hfil] at h
    simpa using h
  have h4 : alpha yd k ≤ k * p + q * b := by
    have h := alpha_le_corner yd k p 0
    have hfil : yd.cells.filter (fun z => p ≤ z.1 ∧ 0 ≤ z.2) =
        Finset.Ico p (p + q) ×ˢ Finset.range b := by
      ext z
      simp only [yd, Finset.mem_filter, YoungDiagram.mem_cells, mem_twoPartDiagram,
        Finset.mem_product, Finset.mem_Ico, Finset.mem_range]
      omega
    rw [hfil] at h
    simpa using h
  have h5 : alpha yd k ≤ k * (p + b) := by
    have h := alpha_le_corner yd k p b
    have hfil : yd.cells.filter (fun z => p ≤ z.1 ∧ b ≤ z.2) = ∅ := by
      ext z
      simp only [yd, Finset.mem_filter, YoungDiagram.mem_cells, mem_twoPartDiagram,
        Finset.notMem_empty, iff_false]
      omega
    rw [hfil] at h
    simpa using h
  have h6 : alpha yd k ≤ k * (p + q) := by
    have h := alpha_le_corner yd k (p + q) 0
    have hfil : yd.cells.filter (fun z => p + q ≤ z.1 ∧ 0 ≤ z.2) = ∅ := by
      ext z
      simp only [yd, Finset.mem_filter, YoungDiagram.mem_cells, mem_twoPartDiagram,
        Finset.notMem_empty, iff_false]
      omega
    rw [hfil] at h
    simpa using h
  exact le_min h1 (le_min h2 (le_min h3 (le_min h4 (le_min h5 h6))))

/-- The six explicit inequalities `(C0)–(C5)` of **Theorem B** characterizing feasible types `μ`
for the two-part shape `(a^p, b^q)`. Note that in `ℕ`, `m - b` is `(m - b)⁺ = max(m - b, 0)`. -/
def TwoPartConditions (a b p q : ℕ) {N : ℕ} (μ : Nat.Partition N) : Prop :=
  (sortedParts μ).headD 0 ≤ min a (min (p + q) (p + b)) ∧
  ((sortedParts μ).map (fun m => m - b)).sum ≤ p * (a - b) ∧
  ((sortedParts μ).map (fun m => m - p)).sum ≤ q * b ∧
  p * (a - b) ≤ ((sortedParts μ).map (fun m => min m (min p (a - b)))).sum ∧
  q * b ≤ ((sortedParts μ).map (fun m => min m (min q b))).sum ∧
  p * (a - b) + q * b ≤ ((sortedParts μ).map (fun m => min m (a - b + q))).sum

/-- Proposition 7 linear upper bounds on `alphaTwoPartFormula a b p q k` for all `k : ℕ`. -/
private lemma alphaTwoPartFormula_linear_bounds (a b p q : ℕ) (hab : b ≤ a) (k : ℕ) :
    alphaTwoPartFormula a b p q k ≤ k * b + p * (a - b) ∧
    alphaTwoPartFormula a b p q k ≤ k * p + q * b ∧
    alphaTwoPartFormula a b p q k ≤ k * min p (a - b) + (p * b + q * b) ∧
    alphaTwoPartFormula a b p q k ≤ k * min q b + p * a ∧
    alphaTwoPartFormula a b p q k ≤ k * (a - b + q) + p * b := by
  have hpa_split : p * (a - b) + p * b = p * a := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hab]
  have hka_split : k * (a - b) + k * b = k * a := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hab]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [alphaTwoPartFormula]
    omega
  · simp only [alphaTwoPartFormula]
    omega
  · rcases le_total p (a - b) with hpab | habp
    · rw [Nat.min_eq_left hpab]
      simp only [alphaTwoPartFormula]
      omega
    · rw [Nat.min_eq_right habp]
      rcases le_total k p with hkp | hpk
      · have hkb : k * b ≤ p * b := Nat.mul_le_mul_right b hkp
        simp only [alphaTwoPartFormula]
        omega
      · have hpab' : p * (a - b) ≤ k * (a - b) := Nat.mul_le_mul_right (a - b) hpk
        simp only [alphaTwoPartFormula]
        omega
  · rcases le_total q b with hqb | hbq
    · rw [Nat.min_eq_left hqb]
      rcases le_total k b with hkb | hbk
      · have hka : k ≤ a := hkb.trans hab
        have hkp : k * p ≤ p * a := by
          calc
            k * p ≤ a * p := Nat.mul_le_mul_right p hka
            _ = p * a := Nat.mul_comm a p
        have hkpq : k * (p + q) = k * p + k * q := Nat.mul_add k p q
        simp only [alphaTwoPartFormula]
        omega
      · have hqbk : q * b ≤ k * q := by
          calc
            q * b = b * q := Nat.mul_comm q b
            _ ≤ k * q := Nat.mul_le_mul_right q hbk
        simp only [alphaTwoPartFormula]
        omega
    · rw [Nat.min_eq_right hbq]
      simp only [alphaTwoPartFormula]
      omega
  · have hk_add : k * (a - b + q) = k * (a - b) + k * q := Nat.mul_add k (a - b) q
    rcases le_total k b with hkb | hbk
    · have hkp : k * p ≤ p * b := by
        calc
          k * p ≤ b * p := Nat.mul_le_mul_right p hkb
          _ = p * b := Nat.mul_comm b p
      have hkpq : k * (p + q) = k * p + k * q := Nat.mul_add k p q
      simp only [alphaTwoPartFormula]
      omega
    · rcases le_total k p with hkp | hpk
      · have hkb' : k * b ≤ p * b := Nat.mul_le_mul_right b hkp
        simp only [alphaTwoPartFormula]
        omega
      · have hpab' : p * (a - b) ≤ k * (a - b) := Nat.mul_le_mul_right (a - b) hpk
        have hqbk : q * b ≤ k * q := by
          calc
            q * b = b * q := Nat.mul_comm q b
            _ ≤ k * q := Nat.mul_le_mul_right q hbk
        simp only [alphaTwoPartFormula]
        omega

/-- Any partition `μ` of `pa + qb` whose prefix sums are bounded by `alphaTwoPartFormula`
satisfies `(C0)–(C5)`. -/
lemma twoPartConditions_of_forall_take_le (a b p q : ℕ) (hab : b ≤ a) {N : ℕ}
    (hN : N = p * a + q * b) (μ : Nat.Partition N)
    (hle : ∀ k : ℕ, ((sortedParts μ).take k).sum ≤ alphaTwoPartFormula a b p q k) :
    TwoPartConditions a b p q μ := by
  let w := sortedParts μ
  have hw_pair : w.Pairwise (· ≥ ·) := sortedParts_pairwise μ
  have hw_sum : w.sum = p * a + q * b := (sortedParts_sum μ).trans hN
  have hpa_split : p * (a - b) + p * b = p * a := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hab]
  have hthresh : ∀ t B : ℕ, (∀ k : ℕ, alphaTwoPartFormula a b p q k ≤ k * t + B) →
      (w.map (fun m => m - t)).sum ≤ B ∧
      (p * a + q * b) - B ≤ (w.map (fun m => min m t)).sum := by
    intro t B hB
    obtain ⟨k, hk⟩ := exists_take_eq_sum_sub_add w hw_pair t
    have htk : (w.take k).sum ≤ k * t + B := (hle k).trans (hB k)
    have hsub : (w.map (fun m => m - t)).sum ≤ B := by omega
    have hmin_add := list_sum_min_add_sum_sub w t
    refine ⟨hsub, ?_⟩
    omega
  have hc0 : w.headD 0 ≤ min a (min (p + q) (p + b)) := by
    rw [headD_sortedParts_eq_take_one]
    have h1 := hle 1
    simp only [alphaTwoPartFormula, one_mul] at h1
    omega
  have hb1 := (hthresh b (p * (a - b))
    (fun k => (alphaTwoPartFormula_linear_bounds a b p q hab k).1)).1
  have hb2 := (hthresh p (q * b)
    (fun k => (alphaTwoPartFormula_linear_bounds a b p q hab k).2.1)).1
  have hb3 := (hthresh (min p (a - b)) (p * b + q * b)
    (fun k => (alphaTwoPartFormula_linear_bounds a b p q hab k).2.2.1)).2
  have hb4 := (hthresh (min q b) (p * a)
    (fun k => (alphaTwoPartFormula_linear_bounds a b p q hab k).2.2.2.1)).2
  have hb5 := (hthresh (a - b + q) (p * b)
    (fun k => (alphaTwoPartFormula_linear_bounds a b p q hab k).2.2.2.2)).2
  dsimp only [w] at hc0 hb1 hb2 hb3 hb4 hb5
  refine ⟨hc0, hb1, hb2, ?_, ?_, ?_⟩ <;> omega

/-- Dominance `δ ≽ μ` implies `(C0)–(C5)` for `(a^p, b^q)`. -/
theorem twoPartConditions_of_cdsDominates (a b p q : ℕ) (hab : b ≤ a)
    (μ : Nat.Partition (twoPartDiagram a b p q hab).card)
    (hdom : cdsDominates (twoPartDiagram a b p q hab) μ) :
    TwoPartConditions a b p q μ := by
  refine twoPartConditions_of_forall_take_le a b p q hab (twoPartDiagram_card a b p q hab) μ ?_
  intro k
  calc
    ((sortedParts μ).take k).sum
        ≤ ∑ i ∈ Finset.range k, cds (twoPartDiagram a b p q hab) i := hdom k
    _ = alpha (twoPartDiagram a b p q hab) k := sum_cds_range _ k
    _ ≤ alphaTwoPartFormula a b p q k := alpha_twoPart_le a b p q hab k

private lemma sum_fin_map_getElem (f : ℕ → ℕ) :
    ∀ (l : List ℕ), (∑ i : Fin l.length, f l[i.val]) = (l.map f).sum
  | [] => by simp
  | x :: xs => by
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    rw [Fin.sum_univ_succ]
    simp [sum_fin_map_getElem f xs]

private lemma fin2_cases (I : Fin 2) : I = 0 ∨ I = 1 := by
  by_cases h0 : I.val = 0
  · exact Or.inl (Fin.ext h0)
  · have h1 : I.val = 1 := by
      have := I.isLt
      omega
    exact Or.inr (Fin.ext h1)

/-- Sufficiency in **Theorem B**: if `μ` satisfies `(C0)–(C5)`, then a Latin tableau of shape
`(a^p, b^q)` and type `μ` exists. -/
theorem hasLatinTableau_of_twoPartConditions (a b p q : ℕ) (hab : b ≤ a)
    (μ : Nat.Partition (twoPartDiagram a b p q hab).card)
    (hcond : TwoPartConditions a b p q μ) :
    HasLatinTableau (twoPartDiagram a b p q hab) μ := by
  rcases hcond with ⟨hc0, hc1, hc2, hc3, hc4, hc5⟩
  let ms : List ℕ := μ.parts.sort (· ≥ ·)
  let L : ℕ := ms.length
  have hms_eq : sortedParts μ = ms := rfl
  rw [hms_eq] at hc0 hc1 hc2 hc3 hc4 hc5
  have hm_le : ∀ c : Fin L, ms[c.val] ≤ min a (min (p + q) (p + b)) := fun c =>
    (le_headD_of_mem_sortedParts μ (List.getElem_mem c.isLt)).trans hc0
  let l : Fin L → ℕ := fun c => ms[c.val] - b
  let u : Fin L → ℕ := fun c => min ms[c.val] (min p (a - b))
  let M : Fin L → ℕ := fun c => max (l c) (min (u c) (ms[c.val] - q))
  let l' : Fin L → ℕ := fun c => ms[c.val] - p
  let v : Fin L → ℕ := fun c => min ms[c.val] (min q b)
  have hlM : ∀ c : Fin L, l c ≤ M c := fun c => le_max_left _ _
  have hMu : ∀ c : Fin L, M c ≤ u c := by
    intro c
    have h0 := hm_le c
    dsimp only [M, l, u]
    omega
  have hsum_l : (∑ c : Fin L, l c) ≤ p * (a - b) := by
    dsimp only [l]
    rw [sum_fin_map_getElem (fun m => m - b) ms]
    exact hc1
  have hsum_u : p * (a - b) ≤ (∑ c : Fin L, u c) := by
    dsimp only [u]
    rw [sum_fin_map_getElem (fun m => min m (min p (a - b))) ms]
    exact hc3
  have hsum_l' : (∑ c : Fin L, l' c) ≤ q * b := by
    dsimp only [l']
    rw [sum_fin_map_getElem (fun m => m - p) ms]
    exact hc2
  have hsum_v : q * b ≤ (∑ c : Fin L, v c) := by
    dsimp only [v]
    rw [sum_fin_map_getElem (fun m => min m (min q b)) ms]
    exact hc4
  have hsum_c5 : p * (a - b) + q * b ≤ ∑ c : Fin L, min ms[c.val] (a - b + q) := by
    rw [sum_fin_map_getElem (fun m => min m (a - b + q)) ms]
    exact hc5
  have hy_exists :
      ∃ y : Fin L → ℕ,
        (∀ c, l c ≤ y c ∧ y c ≤ u c) ∧
        (∑ c, y c) = p * (a - b) ∧
        q * b ≤ ∑ c, min (v c) (ms[c.val] - y c) := by
    by_cases hcase : p * (a - b) ≤ ∑ c, M c
    · obtain ⟨y, hy_bds, hy_sum⟩ := exists_fin_sum_eq L l M (p * (a - b)) hlM hsum_l hcase
      refine ⟨y, fun c => ⟨(hy_bds c).1, (hy_bds c).2.trans (hMu c)⟩, hy_sum, ?_⟩
      have hmin_eq : ∀ c : Fin L, min (v c) (ms[c.val] - y c) = v c := by
        intro c
        have h1 := (hy_bds c).2
        have h2 := hMu c
        dsimp only [v, M, l, u] at h1 h2 ⊢
        omega
      calc
        q * b ≤ ∑ c, v c := hsum_v
        _ = ∑ c, min (v c) (ms[c.val] - y c) :=
          Finset.sum_congr rfl fun c _ => (hmin_eq c).symm
    · have hM_le : (∑ c, M c) ≤ p * (a - b) := Nat.le_of_not_le hcase
      obtain ⟨y, hy_bds, hy_sum⟩ := exists_fin_sum_eq L M u (p * (a - b)) hMu hM_le hsum_u
      refine ⟨y, fun c => ⟨(hlM c).trans (hy_bds c).1, (hy_bds c).2⟩, hy_sum, ?_⟩
      have hadd_eq : ∀ c : Fin L,
          y c + min (v c) (ms[c.val] - y c) = min ms[c.val] (a - b + q) := by
        intro c
        have h0 := hm_le c
        have h1 := (hy_bds c).1
        have h2 := (hy_bds c).2
        dsimp only [v, M, l, u] at h1 h2 ⊢
        omega
      have hsum_add :
          p * (a - b) + (∑ c, min (v c) (ms[c.val] - y c)) =
            ∑ c : Fin L, min ms[c.val] (a - b + q) := by
        rw [← hy_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun c _ => hadd_eq c
      omega
  obtain ⟨y, hy_bds, hy_sum, hy_rem⟩ := hy_exists
  let w' : Fin L → ℕ := fun c => min (v c) (ms[c.val] - y c)
  have hl'w' : ∀ c : Fin L, l' c ≤ w' c := by
    intro c
    have h0 := hm_le c
    have h1 := (hy_bds c).2
    dsimp only [l', w', v, u] at h1 ⊢
    omega
  obtain ⟨z, hz_bds, hz_sum⟩ := exists_fin_sum_eq L l' w' (q * b) hl'w' hsum_l' hy_rem
  let x : Fin L → ℕ := fun c => ms[c.val] - y c - z c
  have hxyz : ∀ c : Fin L, x c + y c + z c = ms[c.val] := by
    intro c
    have h1 := (hy_bds c).2
    have h2 := (hz_bds c).2
    dsimp only [x, w', u] at h1 h2 ⊢
    omega
  have htot : (∑ c : Fin L, x c) + (∑ c : Fin L, y c) + (∑ c : Fin L, z c) = p * a + q * b := by
    calc
      (∑ c, x c) + (∑ c, y c) + (∑ c, z c)
          = ∑ c : Fin L, (x c + y c + z c) := by
            rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      _ = ∑ c : Fin L, ms[c.val] := Finset.sum_congr rfl fun c _ => hxyz c
      _ = ms.sum := sum_fin_getElem ms
      _ = p * a + q * b := (sortedParts_sum μ).trans (twoPartDiagram_card a b p q hab)
  have hpa_split : p * (a - b) + p * b = p * a := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hab]
  have hx_sum : (∑ c : Fin L, x c) = p * b := by omega
  let R : Fin 2 → Finset ℕ := fun I =>
    if I.val = 0 then Finset.range p else Finset.Ico p (p + q)
  let C : Fin 2 → Finset ℕ := fun J =>
    if J.val = 0 then Finset.range b else Finset.Ico b a
  let rect : Fin 2 → Fin 2 → Bool := fun I J =>
    if I.val = 1 ∧ J.val = 1 then false else true
  let cnt : Fin L → Fin 2 → Fin 2 → ℕ := fun c I J =>
    if I.val = 0 then (if J.val = 0 then x c else y c) else (if J.val = 0 then z c else 0)
  refine hasLatinTableau_of_blockCounts (twoPartDiagram a b p q hab) μ R C rect cnt
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro I₁ I₂ hne
    rcases fin2_cases I₁ with rfl | rfl <;> rcases fin2_cases I₂ with rfl | rfl
    · exact absurd rfl hne
    · refine Finset.disjoint_left.mpr fun i hi1 hi2 => ?_
      change i ∈ Finset.range p at hi1
      change i ∈ Finset.Ico p (p + q) at hi2
      rw [Finset.mem_range] at hi1
      rw [Finset.mem_Ico] at hi2
      omega
    · refine Finset.disjoint_left.mpr fun i hi1 hi2 => ?_
      change i ∈ Finset.Ico p (p + q) at hi1
      change i ∈ Finset.range p at hi2
      rw [Finset.mem_Ico] at hi1
      rw [Finset.mem_range] at hi2
      omega
    · exact absurd rfl hne
  · intro J₁ J₂ hne
    rcases fin2_cases J₁ with rfl | rfl <;> rcases fin2_cases J₂ with rfl | rfl
    · exact absurd rfl hne
    · refine Finset.disjoint_left.mpr fun j hj1 hj2 => ?_
      change j ∈ Finset.range b at hj1
      change j ∈ Finset.Ico b a at hj2
      rw [Finset.mem_range] at hj1
      rw [Finset.mem_Ico] at hj2
      omega
    · refine Finset.disjoint_left.mpr fun j hj1 hj2 => ?_
      change j ∈ Finset.Ico b a at hj1
      change j ∈ Finset.range b at hj2
      rw [Finset.mem_Ico] at hj1
      rw [Finset.mem_range] at hj2
      omega
    · exact absurd rfl hne
  · intro i j
    rw [mem_twoPartDiagram]
    constructor
    · rintro (⟨hip, hja⟩ | ⟨hpi, hipq, hjb⟩)
      · by_cases hjb : j < b
        · exact ⟨0, 0, rfl, Finset.mem_range.mpr hip, Finset.mem_range.mpr hjb⟩
        · refine ⟨0, 1, rfl, Finset.mem_range.mpr hip, ?_⟩
          change j ∈ Finset.Ico b a
          rw [Finset.mem_Ico]
          omega
      · refine ⟨1, 0, rfl, ?_, Finset.mem_range.mpr hjb⟩
        change i ∈ Finset.Ico p (p + q)
        exact Finset.mem_Ico.mpr ⟨hpi, hipq⟩
    · rintro ⟨I, J, hrect, hi, hj⟩
      rcases fin2_cases I with rfl | rfl <;> rcases fin2_cases J with rfl | rfl
      · change i ∈ Finset.range p at hi
        change j ∈ Finset.range b at hj
        exact Or.inl ⟨Finset.mem_range.mp hi, (Finset.mem_range.mp hj).trans_le hab⟩
      · change i ∈ Finset.range p at hi
        change j ∈ Finset.Ico b a at hj
        exact Or.inl ⟨Finset.mem_range.mp hi, (Finset.mem_Ico.mp hj).2⟩
      · change i ∈ Finset.Ico p (p + q) at hi
        change j ∈ Finset.range b at hj
        rcases Finset.mem_Ico.mp hi with ⟨h1, h2⟩
        exact Or.inr ⟨h1, h2, Finset.mem_range.mp hj⟩
      · simp [rect] at hrect
  · intro c I J hfalse
    rcases fin2_cases I with rfl | rfl <;> rcases fin2_cases J with rfl | rfl
    · simp [rect] at hfalse
    · simp [rect] at hfalse
    · simp [rect] at hfalse
    · simp [cnt]
  · intro I J htrue
    rcases fin2_cases I with rfl | rfl <;> rcases fin2_cases J with rfl | rfl
    · simp only [cnt, R, C, Fin.val_zero, ↓reduceIte, Finset.card_range]
      exact hx_sum
    · simp only [cnt, R, C, Fin.val_zero, Fin.val_one, one_ne_zero, ↓reduceIte,
        Finset.card_range, Nat.card_Ico]
      exact hy_sum
    · simp only [cnt, R, C, Fin.val_zero, Fin.val_one, one_ne_zero, ↓reduceIte,
        Nat.card_Ico, Nat.add_sub_cancel_left, Finset.card_range]
      exact hz_sum
    · simp [rect] at htrue
  · intro c I
    rcases fin2_cases I with rfl | rfl
    · rw [Fin.sum_univ_two]
      change x c + y c ≤ (Finset.range p).card
      rw [Finset.card_range]
      have h1 := (hz_bds c).1
      have h2 := hxyz c
      dsimp only [l'] at h1
      omega
    · rw [Fin.sum_univ_two]
      change z c + 0 ≤ (Finset.Ico p (p + q)).card
      rw [Nat.card_Ico, Nat.add_sub_cancel_left]
      have h1 := (hz_bds c).2
      dsimp only [w', v] at h1
      omega
  · intro c J
    rcases fin2_cases J with rfl | rfl
    · simp only [Fin.sum_univ_two]
      change x c + z c ≤ (Finset.range b).card
      rw [Finset.card_range]
      have h1 := (hy_bds c).1
      have h2 := hxyz c
      dsimp only [l] at h1
      omega
    · simp only [Fin.sum_univ_two]
      change y c + 0 ≤ (Finset.Ico b a).card
      rw [Nat.card_Ico]
      have h1 := (hy_bds c).2
      dsimp only [u] at h1
      omega
  · intro c
    simp only [Fin.sum_univ_two]
    change (x c + y c) + (z c + 0) = ms[c.val]
    have := hxyz c
    omega

/-- **Theorem B (Explicit Feasibility Characterization for `(a^p, b^q)`)**: a Latin tableau of
shape `(a^p, b^q)` and type `μ` exists if and only if `μ` satisfies `(C0)–(C5)`. -/
theorem theoremB_twoPart_iff (a b p q : ℕ) (hab : b ≤ a)
    (μ : Nat.Partition (twoPartDiagram a b p q hab).card) :
    HasLatinTableau (twoPartDiagram a b p q hab) μ ↔ TwoPartConditions a b p q μ :=
  ⟨fun h => twoPartConditions_of_cdsDominates a b p q hab μ
    (cdsDominates_of_hasLatinTableau _ μ h),
   hasLatinTableau_of_twoPartConditions a b p q hab μ⟩

/-- **Theorem B (Equivalence with Dominance `δ ≽ μ`)**: conditions `(C0)–(C5)` hold if and only if
the chromatic difference sequence of `(a^p, b^q)` dominates `μ`. -/
theorem twoPartConditions_iff_cdsDominates (a b p q : ℕ) (hab : b ≤ a)
    (μ : Nat.Partition (twoPartDiagram a b p q hab).card) :
    TwoPartConditions a b p q μ ↔ cdsDominates (twoPartDiagram a b p q hab) μ :=
  ⟨fun h => cdsDominates_of_hasLatinTableau _ μ
    (hasLatinTableau_of_twoPartConditions a b p q hab μ h),
   twoPartConditions_of_cdsDominates a b p q hab μ⟩

/-- **Theorem A (Two-Part Shapes `(a^p, b^q)`)**: the Latin Tableau Conjecture holds for every
two-part Young diagram `(a^p, b^q)` (`b ≤ a`). -/
theorem theoremA_twoPart (a b p q : ℕ) (hab : b ≤ a) :
    LatinTableauConjectureFor (twoPartDiagram a b p q hab) := fun μ =>
  (theoremB_twoPart_iff a b p q hab μ).trans (twoPartConditions_iff_cdsDominates a b p q hab μ)

private lemma min_concave {g0 g1 g2 h0 h1 h2 : ℕ}
    (hg : g2 + g0 ≤ 2 * g1) (hh : h2 + h0 ≤ 2 * h1) :
    min g2 h2 + min g0 h0 ≤ 2 * min g1 h1 := by
  omega

private lemma sum_take_filter_pos_of_pairwise :
    ∀ (l : List ℕ), l.Pairwise (· ≥ ·) → ∀ (k : ℕ),
      ((l.filter (fun x => decide (0 < x))).take k).sum = (l.take k).sum
  | [], _, _ => by simp
  | _, _, 0 => by simp
  | x :: xs, hl, k + 1 => by
    rcases List.pairwise_cons.mp hl with ⟨hx, hxs⟩
    by_cases hpos : 0 < x
    · simp [List.filter, hpos, sum_take_filter_pos_of_pairwise xs hxs k]
    · have hx0 : x = 0 := by omega
      have hall0 : ∀ y ∈ xs, y = 0 := fun y hy => by have := hx y hy; omega
      have hfil : (x :: xs).filter (fun z => decide (0 < z)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hmem
        · simp [hx0]
        · simp [hall0 z hmem]
      have htk0 : (xs.take k).sum = 0 := by
        rw [List.sum_eq_zero_iff]
        intro z hz
        exact hall0 z (List.mem_of_mem_take hz)
      rw [hfil]
      simp [hx0, htk0]

private lemma take_range_of_le :
    ∀ (n k : ℕ), k ≤ n → (List.range n).take k = List.range k
  | 0, k, hk => by
    have : k = 0 := by omega
    subst this
    rfl
  | n + 1, k, hk => by
    by_cases hkn : k ≤ n
    · rw [List.range_succ, List.take_append_of_le_length (by simpa using hkn),
        take_range_of_le n k hkn]
    · have hkeq : k = n + 1 := by omega
      rw [hkeq, List.take_of_length_le (by simp)]

/-- **Lemma 5 (Exact Chromatic Capacity `α_k` for Two-Part Shapes `(a^p, b^q)`)**:
for every `k ≥ 0`,
`α_k(a^p, b^q) = min(pa + qb, p(a − b) + kb, ka, kp + qb, k(p + b), k(p + q))`. -/
theorem alpha_twoPart_eq (a b p q : ℕ) (hab : b ≤ a) (k : ℕ) :
    alpha (twoPartDiagram a b p q hab) k = alphaTwoPartFormula a b p q k := by
  apply le_antisymm (alpha_twoPart_le a b p q hab k)
  let F : ℕ → ℕ := alphaTwoPartFormula a b p q
  have hF0 : F 0 = 0 := by simp [F, alphaTwoPartFormula]
  have hF_step : ∀ i : ℕ, F i ≤ F (i + 1) := by
    intro i
    dsimp only [F, alphaTwoPartFormula]
    simp only [Nat.succ_mul]
    omega
  have hF_mono : ∀ {i j : ℕ}, i ≤ j → F i ≤ F j := by
    intro i j hij
    induction j with
    | zero =>
      have : i = 0 := by omega
      subst this
      exact le_rfl
    | succ j ih =>
      by_cases hij' : i ≤ j
      · exact (ih hij').trans (hF_step j)
      · have : i = j + 1 := by omega
        subst this
        exact le_rfl
  have hF_concave : ∀ i : ℕ, F (i + 2) - F (i + 1) ≤ F (i + 1) - F i := by
    intro i
    have hFc : F (i + 2) + F i ≤ 2 * F (i + 1) := by
      dsimp only [F, alphaTwoPartFormula]
      refine min_concave (by omega) ?_
      refine min_concave (by simp only [Nat.succ_mul]; omega) ?_
      refine min_concave (by simp only [Nat.succ_mul]; omega) ?_
      refine min_concave (by simp only [Nat.succ_mul]; omega) ?_
      exact min_concave (by simp only [Nat.succ_mul]; omega)
        (by simp only [Nat.succ_mul]; omega)
    have h1 := hF_step i
    have h2 := hF_step (i + 1)
    omega
  let K : ℕ := a + p + q
  have hFK : F K = p * a + q * b := by
    apply le_antisymm
    · dsimp only [F, alphaTwoPartFormula]
      omega
    · have hpa_split : p * (a - b) + p * b = p * a := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hab]
      have h2 : p * a + q * b ≤ p * (a - b) + K * b := by
        have h1 : (p + q) * b ≤ K * b := Nat.mul_le_mul_right b (by omega)
        rw [Nat.add_mul] at h1
        omega
      have h3 : p * a + q * b ≤ K * a := by
        have hqb : q * b ≤ q * a := Nat.mul_le_mul_left q hab
        have h1 : (p + q) * a ≤ K * a := Nat.mul_le_mul_right a (by omega)
        rw [Nat.add_mul] at h1
        omega
      have h4 : p * a + q * b ≤ K * p + q * b := by
        have h1 : a * p ≤ K * p := Nat.mul_le_mul_right p (by omega)
        rw [Nat.mul_comm a p] at h1
        omega
      have h5 : p * a + q * b ≤ K * (p + b) := by
        have h1 : (a + q) * (p + b) ≤ K * (p + b) := Nat.mul_le_mul_right (p + b) (by omega)
        have h2' : a * p + q * b ≤ (a + q) * (p + b) := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
          omega
        rw [Nat.mul_comm a p] at h2'
        omega
      have h6 : p * a + q * b ≤ K * (p + q) := by
        have hqb : q * b ≤ a * q := by
          calc
            q * b ≤ q * a := Nat.mul_le_mul_left q hab
            _ = a * q := Nat.mul_comm q a
        have h1 : a * (p + q) ≤ K * (p + q) := Nat.mul_le_mul_right (p + q) (by omega)
        rw [Nat.mul_add, Nat.mul_comm a p] at h1
        omega
      exact le_min le_rfl (le_min h2 (le_min h3 (le_min h4 (le_min h5 h6))))
  have hF_top : ∀ m : ℕ, K ≤ m → F m = p * a + q * b := by
    intro m hm
    apply le_antisymm
    · dsimp only [F, alphaTwoPartFormula]
      omega
    · rw [← hFK]
      exact hF_mono hm
  let d : ℕ → ℕ := fun i => F (i + 1) - F i
  have hd_anti : ∀ {i j : ℕ}, i ≤ j → d j ≤ d i := by
    intro i j hij
    induction j with
    | zero =>
      have : i = 0 := by omega
      subst this
      exact le_rfl
    | succ j ih =>
      by_cases hij' : i ≤ j
      · exact (hF_concave j).trans (ih hij')
      · have : i = j + 1 := by omega
        subst this
        exact le_rfl
  have hsum_d : ∀ m : ℕ, ((List.range m).map d).sum = F m := by
    intro m
    induction m with
    | zero => simp [hF0]
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, d]
      have := hF_step m
      omega
  have hpair_d : ∀ m : ℕ, ((List.range m).map d).Pairwise (· ≥ ·) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.map_append]
      refine List.pairwise_append.mpr ⟨ih, by simp, ?_⟩
      intro x hx y hy
      rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
      simp only [List.map_singleton, List.mem_singleton] at hy
      subst hy
      exact hd_anti (Nat.le_of_lt (List.mem_range.mp hi))
  let raw : List ℕ := (List.range K).map d
  have hraw_pair : raw.Pairwise (· ≥ ·) := hpair_d K
  let w : List ℕ := raw.filter (fun x => decide (0 < x))
  have hw_pair : w.Pairwise (· ≥ ·) := hraw_pair.filter _
  have hw_pos : ∀ x ∈ w, 0 < x := by
    intro x hx
    simpa using (List.mem_filter.mp hx).2
  have hw_take : ∀ m : ℕ, (w.take m).sum = F m := by
    intro m
    by_cases hmK : m ≤ K
    · rw [sum_take_filter_pos_of_pairwise raw hraw_pair m]
      dsimp only [raw]
      rw [← List.map_take, take_range_of_le K m hmK, hsum_d m]
    · have hK_le : K ≤ m := by omega
      have hlen : w.length ≤ m := by
        calc
          w.length ≤ raw.length := List.length_filter_le _ raw
          _ = K := by simp [raw]
          _ ≤ m := hK_le
      rw [List.take_of_length_le hlen]
      have hsum_w : w.sum = F K := by
        have h1 := sum_take_filter_pos_of_pairwise raw hraw_pair raw.length
        rw [List.take_of_length_le (List.length_filter_le _ raw),
          List.take_of_length_le le_rfl] at h1
        exact h1.trans (hsum_d K)
      rw [hsum_w, hFK, hF_top m hK_le]
  let yd := twoPartDiagram a b p q hab
  have hw_sum : w.sum = yd.card := by
    have h1 := hw_take K
    have hlen : w.length ≤ K := by
      calc
        w.length ≤ raw.length := List.length_filter_le _ raw
        _ = K := by simp [raw]
    rw [List.take_of_length_le hlen, hFK] at h1
    exact h1.trans (twoPartDiagram_card a b p q hab).symm
  let μStar : Nat.Partition yd.card := partitionOfSortedList w hw_pos hw_sum
  have hsorted : sortedParts μStar = w :=
    sortedParts_partitionOfSortedList w hw_pair hw_pos hw_sum
  have hcond : TwoPartConditions a b p q μStar := by
    refine twoPartConditions_of_forall_take_le a b p q hab
      (twoPartDiagram_card a b p q hab) μStar ?_
    intro m
    rw [hsorted, hw_take m]
  have htab : HasLatinTableau yd μStar :=
    hasLatinTableau_of_twoPartConditions a b p q hab μStar hcond
  have hdom : cdsDominates yd μStar :=
    cdsDominates_of_hasLatinTableau yd μStar htab
  have hk_dom := hdom k
  rwa [hsorted, hw_take k, sum_cds_range] at hk_dom

private lemma eq_replicate_of_forall_eq {a : ℕ} :
    ∀ (l : List ℕ), (∀ x ∈ l, x = a) → l = List.replicate l.length a
  | [], _ => rfl
  | x :: xs, h => by
    have hx : x = a := h x List.mem_cons_self
    have hxs : xs = List.replicate xs.length a :=
      eq_replicate_of_forall_eq xs fun y hy => h y (List.mem_cons_of_mem x hy)
    rw [List.length_cons, List.replicate_succ, hx, ← hxs]

private lemma eq_replicate_of_card_toFinset_le_one :
    ∀ (w : List ℕ), w.toFinset.card ≤ 1 → ∃ a p : ℕ, w = List.replicate p a
  | [], _ => ⟨0, 0, rfl⟩
  | x :: xs, hcard => by
    refine ⟨x, (x :: xs).length, eq_replicate_of_forall_eq (x :: xs) ?_⟩
    intro y hy
    by_contra hne
    have hsub : ({x, y} : Finset ℕ) ⊆ (x :: xs).toFinset := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact List.mem_toFinset.mpr List.mem_cons_self
      · rw [Finset.mem_singleton.mp hz']
        exact List.mem_toFinset.mpr hy
    have h2 : 2 ≤ (x :: xs).toFinset.card := by
      have hp : ({x, y} : Finset ℕ).card = 2 := Finset.card_pair (Ne.symm hne)
      rw [← hp]
      exact Finset.card_le_card hsub
    omega

private lemma eq_twoPart_list_of_pairwise_card_le_two :
    ∀ (w : List ℕ), w.Pairwise (· ≥ ·) → w.toFinset.card ≤ 2 →
      ∃ a b p q : ℕ, b ≤ a ∧ w = List.replicate p a ++ List.replicate q b
  | [], _, _ => ⟨0, 0, 0, 0, le_rfl, rfl⟩
  | x :: xs, hw, hcard => by
    rcases List.pairwise_cons.mp hw with ⟨hx_ge, hxs⟩
    by_cases hmem : x ∈ xs.toFinset
    · have hxs_card : xs.toFinset.card ≤ 2 := by
        have hsub : xs.toFinset ⊆ (x :: xs).toFinset := by
          intro z hz
          simp only [List.toFinset_cons, Finset.mem_insert]
          exact Or.inr hz
        exact (Finset.card_le_card hsub).trans hcard
      obtain ⟨a, b, p, q, hab, hxs_eq⟩ :=
        eq_twoPart_list_of_pairwise_card_le_two xs hxs hxs_card
      have hx_in_xs : x ∈ xs := List.mem_toFinset.mp hmem
      rcases Nat.eq_zero_or_pos p with rfl | hp_pos
      · simp only [List.replicate_zero, List.nil_append] at hxs_eq
        rw [hxs_eq] at hx_in_xs
        have hxb : x = b := (List.mem_replicate.mp hx_in_xs).2
        refine ⟨b, b, q + 1, 0, le_rfl, ?_⟩
        simp [hxs_eq, hxb, List.replicate_succ]
      · have ha_in_xs : a ∈ xs := by
          rw [hxs_eq]
          exact List.mem_append_left _ (List.mem_replicate.mpr ⟨Nat.ne_of_gt hp_pos, rfl⟩)
        have hax : a ≤ x := hx_ge a ha_in_xs
        have hxa : x ≤ a := by
          rw [hxs_eq] at hx_in_xs
          rcases List.mem_append.mp hx_in_xs with h1 | h2
          · rw [(List.mem_replicate.mp h1).2]
          · rw [(List.mem_replicate.mp h2).2]
            exact hab
        have hxa_eq : x = a := le_antisymm hxa hax
        refine ⟨a, b, p + 1, q, hab, ?_⟩
        simp [hxs_eq, hxa_eq, List.replicate_succ]
    · have hxs_card : xs.toFinset.card ≤ 1 := by
        have hins : (x :: xs).toFinset.card = xs.toFinset.card + 1 := by
          rw [List.toFinset_cons, Finset.card_insert_of_notMem hmem]
        omega
      obtain ⟨b, q, hxs_eq⟩ := eq_replicate_of_card_toFinset_le_one xs hxs_card
      rcases Nat.eq_zero_or_pos q with rfl | hq_pos
      · refine ⟨x, x, 1, 0, le_rfl, ?_⟩
        simp [hxs_eq]
      · have hb_in_xs : b ∈ xs := by
          rw [hxs_eq]
          exact List.mem_replicate.mpr ⟨Nat.ne_of_gt hq_pos, rfl⟩
        have hbx : b ≤ x := hx_ge b hb_in_xs
        refine ⟨x, b, 1, q, hbx, ?_⟩
        simp [hxs_eq]

/-- **Master Theorem A (All Young Diagrams with at Most Two Distinct Part Sizes)**:
for every Young diagram `yd` whose row lengths take at most two distinct values
(`yd.rowLens.toFinset.card ≤ 2`, encompassing `⊥`, all rectangles `(a^p)`, and all two-part shapes
`(a^p, b^q)` with `a > b ≥ 1` and `p, q ≥ 1`), the Latin Tableau Conjecture holds for `yd`:
a Latin tableau of shape `yd` and type `μ` exists if and only if `δ(yd) ≽ μ`. -/
theorem theoremA_at_most_two_part_sizes (yd : YoungDiagram)
    (h : yd.rowLens.toFinset.card ≤ 2) :
    LatinTableauConjectureFor yd := by
  have hpair : yd.rowLens.Pairwise (· ≥ ·) :=
    List.pairwise_le_range.map _ yd.rowLen_anti
  obtain ⟨a, b, p, q, hab, hw_eq⟩ :=
    eq_twoPart_list_of_pairwise_card_le_two yd.rowLens hpair h
  have hyd_eq : yd = twoPartDiagram a b p q hab := by
    rw [← yd.ofRowLens_to_rowLens_eq_self]
    ext z
    simp [twoPartDiagram, YoungDiagram.mem_ofRowLens, hw_eq]
  rw [hyd_eq]
  exact theoremA_twoPart a b p q hab

end TruthMines.LatinTableauConjecture
