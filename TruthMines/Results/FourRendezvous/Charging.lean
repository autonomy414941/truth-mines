module

public import TruthMines.Results.FourRendezvous.PriceAccounts
public import TruthMines.Results.FourRendezvous.LevelFees

/-!
# Charging an increment to many short prefixes

All cells use the same list of prefixes. This allows us to sum the
losses for each prefix before bounding them by the gross increases.
-/

@[expose] public section

open Finset TruthMines.Core.Automata
open TruthMines.Results.TripleRendezvous.Pricing

namespace TruthMines.Results.FourRendezvous.Cover

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {L : ℝ} {A : Automaton Q α}
    {b D : ℕ} {u : Q → List α} {p r : Finset Q → ℝ} {F : Finset Q}

/-- A positive increment of `r` is paid by a drop of the subtotal `p`
under at least `D` of the prefixes. -/
def Pays (A : Automaton Q α) (b D : ℕ) (u : Q → List α)
    (r p : Finset Q → ℝ) (F : Finset Q) :=
  ∀ a, r F < r (A.preimage F [a]) →
    b * (r (A.preimage F [a]) - r F) ≤ 1 + r F ∧
    ∃ S : Finset Q, D ≤ S.card ∧ ∀ x ∈ S, r F ≤ p F - p (A.preimage F (u x))

lemma Pays.bound (h : Pays A b D u r p F) (hr : 0 ≤ r F) (a : α) :
    (D:ℝ) * b * rise A r F a ≤ D + ∑ x, drop A p F (u x) := by
  by_cases hh : r F < r (A.preimage F [a])
  · obtain ⟨hl,S,hS,he⟩ := h a hh
    have hm : (D : ℝ) * r F ≤ ∑ x, drop A p F (u x) := by
      have hh' := sum_le_sum (s := S) fun x hx =>
        (he x hx).trans (le_max_left _ (0:ℝ))
      rw [sum_const,nsmul_eq_mul] at hh'
      exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hS) hr).trans
        (hh'.trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
          (fun x _ _ => le_max_right _ _)))
    rw [rise,max_eq_left (sub_nonneg.mpr hh.le),mul_assoc]
    exact (mul_le_mul_of_nonneg_left hl (by positivity : (0:ℝ) ≤ D)).trans
      (by rw [mul_add,mul_one]; exact add_le_add le_rfl hm)
  · rw [rise,max_eq_right (sub_nonpos.mpr (le_of_not_gt hh)),mul_zero]
    exact add_nonneg (by positivity) (sum_nonneg fun _ _ => le_max_right _ _)

namespace Book

variable {c : Charges Q L} (B : Book L c.cost)

lemma charge {M : ℝ} (w : List α) (a : α)
    (hp : c.Account p) (hr : ∀ F, 0 ≤ r F)
    (h : ∀ i, Pays A b D u r p (A.preimage (B.cell i) w))
    (hw : ∀ x, B.Small A (u x ++ w))
    (hm : ∀ x, B.gross A (u x ++ w) ≤ M) :
    (D:ℝ) * b * B.delta A r w a ≤ D + (Fintype.card Q:ℝ) * M := by
  have he (i : Idx Q) :
      (D:ℝ) * b * (B.wt i * rise A r (A.preimage (B.cell i) w) a) ≤
      B.wt i * D + ∑ x, B.wt i * drop A p (A.preimage (B.cell i) w) (u x) := by
    rw [mul_left_comm,← Finset.mul_sum,← mul_add]
    exact mul_le_mul_of_nonneg_left ((h i).bound (hr _) a) (B.nonneg i)
  have hs := sum_le_sum (s := univ) (fun i _ => he i)
  rw [← Finset.mul_sum,sum_add_distrib,← sum_mul,sum_comm (s := univ) (t := univ)] at hs
  have ha := sum_le_sum (s := univ) fun x _ => (B.drops hp (hw x)).trans (hm x)
  rw [sum_const,card_univ,nsmul_eq_mul] at ha
  exact hs.trans (add_le_add (mul_le_of_le_one_left (by positivity) B.mass) ha)

/-- For the third fee it is sometimes useful to charge its entire
initial value, using even a single short prefix per cell. -/
lemma initial_fee {M : ℝ} (u : Q → List α)
    (he : ∀ i, 0 < c.z (B.cell i) → ∃ x, c.z (A.preimage (B.cell i) (u x)) = 0)
    (hw : ∀ x, B.Small A (u x)) (hm : ∀ x, B.gross A (u x) ≤ M) :
    ∑ i, B.wt i * c.z (B.cell i) ≤ Fintype.card Q * M := by
  have h (i : Idx Q) : c.z (B.cell i) ≤ ∑ x, drop A c.z (B.cell i) (u x) := by
    by_cases hz : 0 < c.z (B.cell i)
    · obtain ⟨x,hx⟩ := he i hz
      have hl := single_le_sum (f := fun y => drop A c.z (B.cell i) (u y))
        (fun _ _ => le_max_right _ _) (mem_univ x)
      exact le_trans (by rw [drop,hx,sub_zero,max_eq_left hz.le]) hl
    exact (le_of_not_gt hz).trans (sum_nonneg fun _ _ => le_max_right _ _)
  have ht := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (h i) (B.nonneg i)
  simp only [Finset.mul_sum] at ht
  rw [sum_comm (s := univ) (t := univ)] at ht
  have hdrop (x : Q) : ∑ i, B.wt i * drop A c.z (B.cell i) (u x) ≤ M := by
    have hd := B.drops (p := c.z) (Or.inr (Or.inr (Or.inl rfl))) (u := u x) (w := [])
      (A := A) (by simpa using hw x)
    simpa using hd.trans (by simpa using hm x : B.gross A (u x ++ []) ≤ M)
  exact ht.trans (by simpa using sum_le_sum (s := univ) (fun x _ => hdrop x))

lemma third_growth {M : ℝ} (h : ∑ i, B.wt i * c.z (B.cell i) ≤ M)
    (w : List α) (a : α)
    (hg : ∀ i, b * rise A c.z (A.preimage (B.cell i) w) a ≤ 2 * (1 + c.z (B.cell i))) :
    b * B.delta A c.z w a ≤ 2 * (1+M) := by
  unfold delta
  rw [Finset.mul_sum]
  have hle (i : Idx Q) : (b:ℝ) * (B.wt i * rise A c.z (A.preimage (B.cell i) w) a)
      ≤ 2 * (B.wt i + B.wt i * c.z (B.cell i)) := by
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left (hg i) (B.nonneg i)).trans_eq (by ring)
  refine (sum_le_sum (s := univ) (fun i _ => hle i)).trans ?_
  rw [← Finset.mul_sum,sum_add_distrib]
  exact mul_le_mul_of_nonneg_left (add_le_add B.mass h) (by norm_num)

end Book
end TruthMines.Results.FourRendezvous.Cover
