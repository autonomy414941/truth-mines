module

public import TruthMines.Results.FractionalDP.Fluctuation

/-!
# A sequence of supported decisions with bounded total loss
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TruthMines.Results.FractionalDP

variable {V : Type*}

variable {t d : ℕ} {S : Scheme V t d} {A : Rates t d}
    {w : V → ℝ} {P I : Finset V} {x y : V}

namespace State

variable {U : State V}

variable [Fintype V] {J : Type*} [Fintype J] {D goal : ℝ} {F : J → Finset V}

omit [Fintype V] in
def cost (U : State V) (A : Rates t d) (S : Scheme V t d)
    (F : J → Finset V) (goal : ℝ) :=
  ∑ j, loss goal (U.total A S (F j))

private theorem branch {p u v z : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ 1-p)
    (h : p*u+(1-p)*v ≤ z) :
    ∃ b : Bool, (b = true → 0 < p) ∧ (if b then u else v) ≤ z := by
  by_cases hv : v ≤ z
  · exact ⟨false, by simp, hv⟩
  have good : 0 < p := by
    rcases hp.eq_or_lt with he | lt
    · rw [← he] at h
      linarith
    exact lt
  refine ⟨true, fun _ => good, ?_⟩
  change u ≤ z
  by_contra! h'
  nlinarith [mul_neg_of_pos_of_neg good (sub_neg.mpr h'),
    mul_nonpos_of_nonneg_of_nonpos hr (sub_nonpos.mpr (le_of_not_ge hv))]

theorem Valid.choose (h : U.Valid A S) (first : S.First U.past x)
    (limit : (#(S.zone x) : ℝ) ≤ D) (F : J → Finset V) (goal : ℝ) :
    ∃ b : Bool, (U.next A S x b).Valid A S ∧
      (U.next A S x b).cost A S F goal ≤
        U.cost A S F goal + Fintype.card J * D^2 := by
  have avg :
      A.prob (U.w x) * (U.next A S x true).cost A S F goal +
      (1-A.prob (U.w x)) * (U.next A S x false).cost A S F goal ≤
        U.cost A S F goal + Fintype.card J * D^2 := by
    unfold cost
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply (sum_le_sum fun j _ => h.loss_avg first (F j) goal limit).trans
    rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
  obtain ⟨b, hb, bound⟩ := branch (A.prob_nn (h.good.nn x))
    (A.rest_pos (A.prob_cap _)).le avg
  exact ⟨b, h.next first b hb, by cases b <;> exact bound⟩

theorem Valid.finish {U : State V} (h : U.Valid A S) (limit : ∀ i, (#(S.zone i) : ℝ) ≤ D)
    (F : J → Finset V) (goal : ℝ) :
    ∃ Z : State V, Z.Valid A S ∧ Z.past = univ ∧
      Z.cost A S F goal ≤
        U.cost A S F goal + (#U.pastᶜ : ℝ) * (Fintype.card J * D^2) := by
  by_cases hn : U.pastᶜ.Nonempty
  · obtain ⟨x, hx, lt⟩ := exists_min_image U.pastᶜ S.time hn
    have first : S.First U.past x :=
      ⟨mem_compl.mp hx, fun {j} hj => lt j (mem_compl.mpr hj)⟩
    obtain ⟨b, valid, bound⟩ := h.choose first (limit x) F goal
    have e : (U.next A S x b).pastᶜ = U.pastᶜ.erase x := by
      ext z
      simp only [State.next, mem_compl, mem_insert, mem_erase, not_or]
    have eq : #((U.next A S x b).pastᶜ) + 1 = #U.pastᶜ := by
      rw [e, card_erase_add_one hx]
    obtain ⟨Z,hz,all,le⟩ := valid.finish limit F goal
    refine ⟨Z,hz,all,le.trans ?_⟩
    rw [← eq, Nat.cast_add, Nat.cast_one]
    linarith
  have eq := not_nonempty_iff_eq_empty.mp hn
  exact ⟨U, h, by simpa using congrArg (fun T : Finset V => Tᶜ) eq, by simp [eq]⟩
termination_by #U.pastᶜ
decreasing_by omega

end State

end TruthMines.Results.FractionalDP
