module

public import TruthMines.Results.FractionalDP.Iteration

/-!
# Hitting all blocks of prescribed size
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
theorem total_start (A : Rates t d) (S : Scheme V t d) (F : Finset V) :
    (#F : ℝ) * A.target ≤ (start A).total A S F := by
  calc
    _ = ∑ _y ∈ F, A.target := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      refine sum_le_sum fun y _ => ?_
      simpa only [value, start, notMem_empty, ite_false] using A.score_start S.G (S.size y) y

theorem total_end (A : Rates t d) (S : Scheme V t d) (F : Finset V)
    (all : U.past = univ) :
    U.total A S F = (#(F ∩ U.selected) : ℝ) := by
  have he : F.filter (fun y => y ∈ U.selected) = F ∩ U.selected := by
    ext y
    simp
  simp only [total, value, all, mem_univ, ite_true]
  rw [← sum_filter, he, sum_const, nsmul_eq_mul, mul_one]

/-- Every block meets one common independent set in the required
proportion. There is no assumption of independence between blocks. -/
theorem select (A : Rates t d) (S : Scheme V t d) (limit : ∀ i, (#(S.zone i) : ℝ) ≤ D)
    {q : ℕ} (size : ∀ j, #(F j) = q) {η : ℝ} (slack : η ≤ A.target)
    (large : (Fintype.card V : ℝ) * (Fintype.card J * D^2) ≤ (q*(A.target-η))^2) :
    ∃ I : Finset V, S.G.IsIndepSet I ∧ ∀ j, (q : ℝ)*η ≤ #(F j ∩ I) := by
  let goal := (q : ℝ)*A.target
  have start_eq : (start A).cost A S F goal = 0 := by
    apply sum_eq_zero
    intro j _
    have h := total_start A S (F j)
    rw [size] at h
    simp only [loss, max_eq_left (sub_nonpos.mpr h), ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, goal]
  obtain ⟨Z,hz,all,le⟩ := (valid_start A S).finish limit F goal
  rw [start_eq, zero_add] at le
  have bound : Z.cost A S F goal ≤ (q*(A.target-η))^2 := by
    refine le_trans le ?_
    simpa [start] using large
  refine ⟨Z.selected, hz.indep, fun j => ?_⟩
  have one : loss goal (Z.total A S (F j)) ≤ Z.cost A S F goal :=
    single_le_sum (f := fun i => loss goal (Z.total A S (F i)))
      (fun i _ => sq_nonneg _) (mem_univ j)
  rw [total_end A S (F j) all, loss] at one
  have nn := mul_nonneg (Nat.cast_nonneg (α := ℝ) q) (sub_nonneg.mpr slack)
  have he : max 0 (goal - (#(F j ∩ Z.selected) : ℝ)) ≤ q*(A.target-η) := by
    nlinarith [one.trans bound]
  have e := (le_max_right _ _).trans he
  unfold goal at e
  linarith

end State

end TruthMines.Results.FractionalDP
