module

public import TruthMines.Results.UnitLengths.Correlation

/-!
# Detecting equality of the two prime degrees

Double-count a nonempty proper level set of an invariant matrix.
Every row has the same number of marked entries, as does every column.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.UnitLengths
open MulAction

variable {G X Y : Type*} [Group G] [Fintype X] [Fintype Y]
    [MulAction G X] [MulAction G Y] [IsPretransitive G X] [IsPretransitive G Y]

lemma prime_degrees (hX : (Fintype.card X).Prime) (hY : (Fintype.card Y).Prime)
    (B : X → Y → ℚ) (hi : ∀ g : G, ∀ x y, B (g • x) (g • y) = B x y)
    (x : X) (y z : Y) (hz : B x y ≠ B x z) : Fintype.card Y = Fintype.card X := by
  classical
  let c (i : X) (j : Y) : ℕ := if B i j = B x y then 1 else 0
  have inv (g : G) (i : X) (j : Y) : c (g • i) (g • j) = c i j := by simp [c,hi]
  have hr (i : X) : ∑ j, c i j = ∑ j, c x j := by
    obtain ⟨g,rfl⟩ := exists_smul_eq G x i
    exact (Fintype.sum_equiv (toPerm g) _ _ (fun j => (inv g x j).symm)).symm
  have hc (j : Y) : ∑ i, c i j = ∑ i, c i y := by
    obtain ⟨g,rfl⟩ := exists_smul_eq G y j
    exact (Fintype.sum_equiv (toPerm g) _ _ (fun i => (inv g i y).symm)).symm
  have h : Fintype.card X * (∑ j, c x j) = Fintype.card Y * (∑ i, c i y) := by
    calc
      _ = ∑ i, ∑ j, c i j := by simp only [hr,Finset.sum_const,Finset.card_univ,smul_eq_mul]
      _ = ∑ j, ∑ i, c i j := Finset.sum_comm
      _ = _ := by simp only [hc,Finset.sum_const,Finset.card_univ,smul_eq_mul]
  have hd : Fintype.card Y ∣ Fintype.card X * (∑ j, c x j) := ⟨_,h⟩
  have hn : ¬ Fintype.card Y ∣ ∑ j, c x j := by
    let s := Finset.univ.filter fun j => B x j = B x y
    have hs : ∑ j, c x j = s.card := by simp [s,c]
    rw [hs]
    exact Nat.not_dvd_of_pos_of_lt
      (Finset.card_pos.mpr ⟨y,by simp [s]⟩)
      (Finset.card_lt_univ_of_notMem (show z ∉ s by simp [s,hz.symm]))
  exact ((Nat.dvd_prime hX).mp ((hY.dvd_mul.mp hd).resolve_right hn)).resolve_left hY.ne_one

end TruthMines.Results.UnitLengths
