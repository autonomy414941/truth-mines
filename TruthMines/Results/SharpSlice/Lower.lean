module

public import TruthMines.Results.SharpSlice.Mass
public import TruthMines.Results.SharpSlice.Projection
public import TruthMines.Results.CyclicCover.GroundCount

/-! A tensor in the output span with large ground-field slice rank. -/

@[expose] public section

namespace TruthMines.Results.SharpSlice
open Finset Module TruthMines.Core.Algebra.SliceRank
open scoped Classical
noncomputable section

variable {F I S O K : Type} [Field F] [Fintype F] [Fintype I] [Fintype S] [DecidableEq S]
  [Fintype O] [Field K] [Fintype K] [Algebra F K] {d n L : ℕ}

theorem projection_rank [Nontrivial S] (B : O → (S → I) → F) {m : ℕ}
    (h : Fintype.card {x : S → I → F // ∀ o, CyclicCover.contract B x o = 0} ≤
      Fintype.card F ^ m) :
    ∃ c : O → F, Fintype.card S * Fintype.card I ≤ m + sliceRank (project B c) := by
  obtain ⟨c,hc⟩ := average B
  obtain ⟨U,hu,hr⟩ := optimal (project B c)
  have he := (mass_le _ U).trans hc
  rw [volume hu] at he
  have hh := le_of_mul_le_mul_right he (weight_pos F)
  have hp : Fintype.card F ^ dimension U ≤
      Fintype.card {x : S → I → F // ∀ o, CyclicCover.contract B x o = 0} := by exact_mod_cast hh
  have hd : dimension U ≤ m := le_of_not_gt fun h' =>
    (hp.trans h).not_gt (Nat.pow_lt_pow_right Fintype.one_lt_card h')
  exact ⟨c, by rw [← dimension_cost U]; exact Nat.add_le_add hd hr⟩

private theorem same_card {X : Type} (a b : Fintype X) :
    @Fintype.card X a = @Fintype.card X b := congrArg (@Fintype.card X) (Subsingleton.elim a b)

theorem lower [NeZero d] (hL : finrank F K = L) (b : Basis (Fin L) F K) (hp : L = d*n) (hd : 2 ≤ d) :
    ∃ c : CyclicCover.Output d n L → F,
      L^2 ≤ d*L + sliceRank (project (CyclicCover.tensor d n b) c) := by
  let : Nontrivial (Fin d) := Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin]; omega)
  have hh := CyclicCover.ground_count F hL b hp
    (by rw [finrank_self]; exact Nat.coprime_one_right L)
  have he : CyclicCover.extend F (CyclicCover.tensor d n b) = CyclicCover.tensor d n b := by
    funext o j
    simp [CyclicCover.extend]
  rw [he] at hh
  have hu := hh.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
    (show 2 ≤ Fintype.card F from Fintype.one_lt_card) (d*L)))
  rw [← pow_add] at hu
  obtain ⟨c,hc⟩ := projection_rank (CyclicCover.tensor d n b) (m := d*L+(d*L^2-L^2))
    (by refine le_trans ?_ hu; exact (same_card _ _).le)
  refine ⟨c,?_⟩
  simp only [CyclicCover.Input,Fintype.card_fin,Fintype.card_prod,← sq] at hc
  have := Nat.le_mul_of_pos_left (L^2) (by omega : 0 < d)
  omega

end
end TruthMines.Results.SharpSlice
