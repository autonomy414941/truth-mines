module

public import TruthMines.Results.CompressionRate.Cover

/-!
# Joining the two decoders

Use the covering table exactly on special messages. With few large
domains the ordinary message is cheap. With many large domains the
covering theorem applies. Neither the split into cases nor a value of
the cost parameter is transmitted.
-/

@[expose] public section

namespace TruthMines.Results.CompressionRate

open Finset Real

open Filter

noncomputable section

variable {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ} {F : Finset (Finset X)}
    {r a b δ : ℝ}

private theorem few_cost (s : Fin n → Obs F) (ha : (F.vcDim : ℝ) ≤ a)
    (hδ : δ * Fintype.card X ≤ b) (hs : (large s).card < n * δ)
    {u : Word X n} (hu : cost u ≤ n * F.vcDim + (large s).card * Fintype.card X) :
    (cost u : ℝ) ≤ n * (a + b) := by
  have hh : (cost u : ℝ) ≤
      (n : ℝ) * F.vcDim + (large s).card * (Fintype.card X : ℝ) := by exact_mod_cast hu
  rw [mul_add]
  apply hh.trans
  apply add_le_add (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg _))
  apply (mul_le_mul_of_nonneg_right hs.le (Nat.cast_nonneg _)).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hδ (Nat.cast_nonneg _)

/-- The upper bound above any rate that passes the single-copy test
and is at least the VC dimension. -/
theorem Test.eventually_size_le (h : Test F r) (hF : F.Nonempty) (hr : F.vcDim ≤ r)
    {u : ℝ} (hu : r < u) : ∀ᶠ n : ℕ in atTop, (size F n : ℝ) ≤ n * u := by
  classical
  obtain ⟨a, ha, hau⟩ := exists_between hu
  let b := u - a
  have hb : 0 < b := sub_pos.2 hau
  have ha' : 0 ≤ a := (Nat.cast_nonneg _).trans (hr.trans ha.le)
  let δ := b / ((Fintype.card X : ℝ) + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hd : δ * Fintype.card X ≤ b := by
    apply (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hδ.le).trans
    exact (div_mul_cancel₀ _ (by positivity)).le
  obtain ⟨c, hc, hm⟩ := h.margin hF hr ha
  have he : u = a + b := by unfold b; ring
  rw [he]
  filter_upwards [hm.cover_many ha' hc hb hδ] with n hn
  obtain ⟨D, hD⟩ := hn
  let decode : Word X n → Word X n := fun v => if Special F v then D v else ordinary F v
  apply le_trans _ (Nat.floor_le (by positivity))
  apply Nat.cast_le.2
  apply size_le_of_table decode
  intro s
  rcases le_or_gt ((n : ℝ) * δ) (large s).card with hs | hs
  · obtain ⟨v, hspec, hv, hit⟩ := hD s hs
    exact ⟨v, Nat.le_floor hv, by simpa [decode, hspec]⟩
  · obtain ⟨v, hspec, hv, hit⟩ := ordinary_covers s
    exact ⟨v, Nat.le_floor (few_cost s (hr.trans ha.le) hd hs hv), by simpa [decode, hspec]⟩

end

end TruthMines.Results.CompressionRate
