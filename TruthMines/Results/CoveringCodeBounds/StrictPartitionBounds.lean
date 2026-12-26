module

public import TruthMines.Results.CoveringCodeBounds.RoundedEquality

/-!
# Strictness throughout the range between the linear and square thresholds

When `n ≥ 4` and `n-1 < q < (n-1)²`, at least one required order is
between two and `n-2`, so its array cannot have `n` columns.
-/

@[expose] public section

namespace TruthMines.Results.CoveringCodeBounds

/-- The sum of squares in the balanced split of `q` into `n-1` parts. -/
def partitionBound (q n : ℕ) :=
  let a := q / (n-1)
  let p := q % (n-1)
  a*a*(n-1-p)+(a+1)*(a+1)*p

theorem strict_partition_bound {q n : ℕ} (hn : 4 ≤ n) (hl : n-1 < q)
    (hu : q < (n-1)^2) : ¬ HasCoveringBound q n (n-2) (partitionBound q n) := by
  let a := q / (n-1)
  let p := q % (n-1)
  let b := n-1-p
  have hd : 0 < n-1 := by omega
  have ha : 0 < a := Nat.div_pos hl.le hd
  have ha' : a < n-1 := (Nat.div_lt_iff_lt_mul hd).mpr (by rwa [← pow_two])
  have hp : p < n-1 := Nat.mod_lt _ hd
  have hb : 0 < b := Nat.sub_pos_of_lt hp
  have he : b+p = n-1 := Nat.sub_add_cancel hp.le
  have hq : q = a*b+(a+1)*p := by
    calc
      q = (n-1)*a+p := (Nat.div_add_mod _ _).symm
      _ = (b+p)*a+p := by rw [he]
      _ = _ := by ring
  by_cases h : 2 ≤ a
  · exact strict_rounded_lower h hb (by omega) (by omega) hq
  · have eq : a = 1 := by omega
    have pos : 0 < p := by
      rw [eq, one_mul, Nat.succ_mul, one_mul] at hq
      omega
    intro H
    have A := (arrays_of_rounded_bound ha hb (by omega) (by omega) hq H).2 pos
    have := A.columns_le (by omega)
    omega

/-- Triples `(q,n,M)` from the alphabet-size 6–21 tables where the strict
bound rules out the listed lower endpoint `M` at radius `n-2`. -/
def partitionEndpoints : List (ℕ × ℕ × ℕ) :=
  [(7,4,17), (8,4,22),
   (9,5,21), (10,5,26), (11,5,31), (13,5,43), (14,5,50), (15,5,57),
   (11,6,25), (12,6,30), (13,6,35), (14,6,40), (16,6,52), (17,6,59),
   (18,6,66), (19,6,73), (21,6,89),
   (13,7,29), (14,7,34), (15,7,39), (16,7,44), (17,7,49), (19,7,61),
   (20,7,68), (21,7,75),
   (13,8,25), (15,8,33), (16,8,38), (17,8,43), (18,8,48), (19,8,53), (20,8,58)]

theorem excluded_partition_endpoints {q n M : ℕ} (h : (q,n,M) ∈ partitionEndpoints) :
    ¬ HasCoveringBound q n (n-2) M := by
  have check : partitionEndpoints.all (fun ⟨x,y,t⟩ =>
      decide (4 ≤ y ∧ y-1 < x ∧ x < (y-1)^2 ∧ partitionBound x y = t)) = true := by
    decide +kernel
  have H := List.all_eq_true.mp check _ h
  change decide (4 ≤ n ∧ n-1 < q ∧ q < (n-1)^2 ∧ partitionBound q n = M) = true at H
  obtain ⟨hn,hl,hu,rfl⟩ := of_decide_eq_true H
  exact strict_partition_bound hn hl hu

end TruthMines.Results.CoveringCodeBounds
