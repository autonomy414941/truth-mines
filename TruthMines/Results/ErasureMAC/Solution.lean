module

public import TruthMines.Results.ErasureMAC.Statement
import TruthMines.Results.ErasureMAC.Product

/-!
# Proofs for the erasure MAC capacity conjecture and all maximizing independent inputs
-/

noncomputable section

namespace TruthMines.Results.ErasureMAC

open Finset Function Real
open scoped Classical

section

variable {I : Type} [Fintype I] {s : ℕ} {x : ℝ} {i j : I}

private theorem two_sum (h : i ≠ j) (x : ℝ) (r : ℝ → ℝ) (hr : r 0 = 0) :
    ∑ k, r (two x i j k) = r x + r (1-x) := by
  have he : ∑ k ∈ ({i,j} : Finset I), r (two x i j k) = ∑ k, r (two x i j k) := by
    refine sum_subset (subset_univ _) ?_
    intro k _ hk
    simp only [mem_insert, mem_singleton,not_or] at hk
    simp [two,hk.1,hk.2,hr]
  rw [← he,sum_pair h]
  simp [two,h.symm]

private theorem two_law (h : i ≠ j) (hs : 2 ≤ s) (hx : Bias s x) : IsLaw (two x i j) := by
  have he := (hx.best hs).1
  constructor
  · intro k
    unfold two
    split_ifs <;> linarith [he.1,he.2]
  simpa using two_sum h x id rfl

end

public theorem optimal_bias : Claim.optimal_bias := by
  intro s hs
  obtain ⟨x,h⟩ := best_exists s
  exact ⟨x,h.bias hs,fun _ hy ↦ hy.unique (h.bias hs)⟩

/-- Among all independent inputs, including non-identical marginals,
equality holds exactly for a common binary optimizer on two letters. -/
public theorem erasure_maximizers : Claim.erasure_maximizers := by
  intro I _ s x hs hx p hp
  have hh := product_bound hs (hx.best hs) hp
  refine ⟨hh.1,hh.2,?_⟩
  rintro ⟨i,j,hij,he⟩
  have hn : s ≠ 0 := by omega
  have ha (k) : ∏ u, p u k = two x i j k ^ s := by simp [he]
  simp only [entropy,ha]
  rw [two_sum hij x (fun t ↦ t^s) (by simp [hn]),
    two_sum hij x (fun t ↦ negMulLog (t^s)) (by simp [hn]), binary,add_assoc]

public theorem maximum : Claim.maximum := by
  intro s q x hs hq hx
  let i : Fin q := ⟨0,by omega⟩
  let j : Fin q := ⟨1,by omega⟩
  have hij : i ≠ j := by simp [i,j]
  constructor
  · have hl := two_law hij hs hx
    refine ⟨two x i j,hl,?_⟩
    rw [((erasure_maximizers hs hx (fun _ ↦ hl)).2.mpr ⟨i,j,hij,fun _ ↦ rfl⟩)]
  · rintro z ⟨p,hp,rfl⟩
    exact div_le_div_of_nonneg_right (erasure_maximizers hs hx (fun _ ↦ hp)).1
      (Nat.cast_nonneg _)

/-- D’yachkov et al., Section III.C. The capacity is independent of
the input alphabet size as soon as two symbols are available. -/
public theorem erasure_capacity : Claim.erasure_capacity := by
  intro s q hs hq
  obtain ⟨x,hx,_⟩ := optimal_bias hs
  exact (maximum hs hq hx).csSup_eq.trans (maximum hs le_rfl hx).csSup_eq.symm

end TruthMines.Results.ErasureMAC
