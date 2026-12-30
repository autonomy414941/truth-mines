module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card

/-! # Regular integer matrices as sums of permutation matrices -/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.LinearAlgebra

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

end TruthMines.Core.LinearAlgebra
