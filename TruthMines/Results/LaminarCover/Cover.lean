module

public import TruthMines.Results.LaminarCover.Statement
import TruthMines.Results.LaminarCover.Packing

/-! Existence of a minimum and extraction of a tight cover. -/

public section

namespace TruthMines.Results.LaminarCover

open Finset


variable {ι α : Type*} {S : ι → Finset α} {w : ι → ℤ} {x : α → ℕ}

/-- A constant assignment meeting all the demands supplies a starting point. -/
theorem exists_cover [Fintype ι] (h : Nested S) (w : ι → ℤ) :
    ∃ x, Covers S w x := by
  let t := ∑ i, (w i).toNat
  refine ⟨fun _ => t, ?_⟩
  intro i
  have hi : (w i).toNat ≤ t :=
    single_le_sum (f := fun j => (w j).toNat) (fun _ _ => Nat.zero_le _) (mem_univ i)
  obtain ⟨a, ha⟩ := h.1 i
  have ht : t ≤ ∑ _a ∈ S i, t :=
    single_le_sum (f := fun _ => t) (fun _ _ => Nat.zero_le _) ha
  have hw : w i ≤ ((w i).toNat : ℤ) := by omega
  exact hw.trans (Int.ofNat_le.mpr (hi.trans ht))

variable [Fintype α]

/-- The well-ordering argument also covers the empty ground set. -/
theorem exists_optimal [Fintype ι] (h : Nested S) (w : ι → ℤ) :
    ∃ x, Optimal S w x := by
  classical
  have hcost : ∃ t : ℕ, ∃ x, Covers S w x ∧ ∑ a, x a = t := by
    obtain ⟨x, hx⟩ := exists_cover h w
    exact ⟨_, x, hx, rfl⟩
  obtain ⟨x, hx, he⟩ := Nat.find_spec hcost
  refine ⟨x, hx, fun y hy => ?_⟩
  rw [he]
  exact Nat.find_min' hcost ⟨y, hy, rfl⟩

/-- A minimum cannot be decreased at a positive coordinate, so this
coordinate occurs in at least one tight constraint. -/
theorem tight_at (hx : Optimal S w x) (a : α) (ha : 0 < x a) :
    ∃ i, a ∈ S i ∧ w i = ((∑ b ∈ S i, x b : ℕ) : ℤ) := by
  classical
  by_contra hn
  let y := fun b => if b = a then x b - 1 else x b
  have hya : y a = x a - 1 := by simp [y]
  have hyne : ∀ b, b ≠ a → y b = x b := fun b hb => by simp [y, hb]
  have hy : Covers S w y := by
    intro i
    have hw := hx.1 i
    by_cases hi : a ∈ S i
    · have hne : w i ≠ ((∑ b ∈ S i, x b : ℕ) : ℤ) :=
        fun he => hn ⟨i, hi, he⟩
      have he : (∑ b ∈ (S i).erase a, y b) = ∑ b ∈ (S i).erase a, x b :=
        sum_congr rfl (fun b hb => hyne b (mem_erase.mp hb).1)
      have h₁ := sum_erase_add (S i) y hi
      have h₂ := sum_erase_add (S i) x hi
      omega
    · have he : (∑ b ∈ S i, y b) = ∑ b ∈ S i, x b := by
        refine sum_congr rfl (fun b hb => hyne b ?_)
        exact fun he => hi (he ▸ hb)
      rw [he]
      exact hw
  have hlt : (∑ b, y b) < ∑ b, x b := by
    apply sum_lt_sum
    · intro b _
      by_cases hb : b = a
      · subst b
        omega
      · exact (hyne b hb).le
    · exact ⟨a, mem_univ a, by omega⟩
  exact hlt.not_ge (hx.2 y hy)

/-- A disjoint family of tight sets accounts for the entire minimum. -/
theorem extract_certificate [Fintype ι] (h : Nested S) (hx : Optimal S w x) :
    ∃ D, Certifies S w x D := by
  classical
  let F := univ.filter (fun i => w i = ((∑ b ∈ S i, x b : ℕ) : ℤ))
  obtain ⟨D, hs, hd, hc⟩ := extract_cut h F
  refine ⟨D, hd, fun i hi => (mem_filter.mp (hs hi)).2, ?_⟩
  intro a ha
  obtain ⟨i, hi, he⟩ := tight_at hx a ha
  obtain ⟨j, hj, hsub⟩ := hc i (mem_filter.mpr ⟨mem_univ _, he⟩)
  exact ⟨j, hj, hsub hi⟩

end TruthMines.Results.LaminarCover
