module

public import TruthMines.Results.AlternatingRank.Descent
public import TruthMines.Results.AlternatingRank.Vanishing
public import TruthMines.Results.AlternatingRank.RankBound

/-! A single binary subspace lowers the degree on every coset. -/

@[expose] public section

open Module

namespace TruthMines.AlternatingRank

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem degree_drop (f : Bits ι → Bit) (k b : ℕ) (h : Degree f (k+2))
    (hb : (xorTable f).rank ≤ 2^b) :
    ∃ U : Submodule Bit (Bits ι), Fintype.card ι ≤ finrank Bit U + charge b k ∧
      ∀ P : Bits ι →ₗ[Bit] Bits ι, (∀ x, P x ∈ U) →
        ∀ a, Degree (fun x => f (P x + a)) (k+1) := by
  let : Infinite Ext := ext_infinite
  let : CharP Ext 2 := ext_char
  have hr (l : List (ι → Ext)) (hl : l.length = k) :
      (gram (base ∘ f) l).rank ≤ charge b k := by
    rw [← hl] at h ⊢
    exact extended_rank f l base h b hb
  obtain ⟨V,hV,hz⟩ := vanish_subspace (base ∘ f) k (charge b k) hr
  refine ⟨reduceSpace V, hV.trans (Nat.add_le_add_right (residue_dimension V) _), ?_⟩
  intro P hp a l hl
  have hk : (l.map P).length = k+2 := by rw [List.length_map]; exact hl
  have hc : Degree (diff (l.map P) f) 0 :=
    Degree.diff (k := 0) (d := k+2) (by rwa [zero_add]) _ hk
  funext x
  rw [diff_affine, constant_of_degree_zero hc, ← top_eq _ _ (by rwa [hk])]
  apply descend_zero f V (k+2) hz _ hk
  intro y hy
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp hy
  exact hp w

end TruthMines.AlternatingRank
