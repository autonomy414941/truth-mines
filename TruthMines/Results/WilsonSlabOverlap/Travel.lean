module

public import TruthMines.Results.WilsonSlabOverlap.Coarse

@[expose] public section

noncomputable section

namespace TruthMines.Results.WilsonSlabOverlap

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {n : ℕ} {o : Plane} {p : ℝ} {f : Ω → Site n → Bool}

theorem majority_left (a b : Bool) : majority a a b = a := by
  cases a <;> cases b <;> rfl

theorem change_level (z : Site n) {k : ℕ} {a : ℝ}
    (h : Joint μ (distant o k) (errs o f k) a) :
    discrepancy μ (readAt o f k z) (readAt o f (k+1) z) ≤ 32*a := by
  let y := reach z (o.dir true) (16*stride k)
  let w := grid o z true (stride k) 16 16
  have hi : discrepancy μ (readAt o f k z) (readAt o f k w) ≤ 32*a := by
    refine (discrepancy_tri _ (readAt o f k y) _).trans
      ((add_le_add (straight true z h 16) (straight false y h 16)).trans_eq ?_)
    norm_num
    ring
  refine (measureReal_mono ?_).trans hi
  intro x hx he
  apply hx
  change label o (f x) k z = label o (f x) (k+1) z
  change label o (f x) k z = label o (f x) k (grid o z true (stride k) 16 16) at he
  simp only [label,diagonal,zero_add,show grid o z true (stride k) 0 0 = z by simp [grid],
    ← he,majority_left]

variable [NeZero n]

/-- Travel by base-64 digits. After the short initial segment, the
distance at the next level is the quotient by 64. -/
theorem travel (hp : 0 ≤ p) (hc : cost*p ≤ 1/2) (h : Joint μ (separate o) (errs o f 0) p)
    (s : Bool) (z : Site n) (k d : ℕ) (hn : 8*stride k ≤ n) (hd : d*stride k ≤ n) :
    discrepancy μ (readAt o f k z)
      (readAt o f k (reach z (o.dir s) (d*stride k))) ≤ 512*allowance p k := by
  induction d using Nat.strong_induction_on generalizing k z with
  | h d ih =>
    have hh := coarse_joint hp hc h k hn
    have ha := allowance_nonneg hp k
    rcases le_or_gt d 512 with hl|hl
    · exact (straight s z hh d).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hl) ha)
    let i := d % 64
    let j := d / 64
    have hi : i < 64 := Nat.mod_lt _ (by decide)
    have he : i + 64*j = d := Nat.mod_add_div _ _
    have hn' : 8*stride (k+1) ≤ n := by
      rw [stride_next,← Nat.mul_assoc]
      exact (Nat.mul_le_mul_right _ hl.le).trans hd
    have he' : i*stride k + j*stride (k+1) = d*stride k := by
      rw [stride_next,← Nat.mul_assoc j,Nat.mul_comm j,← Nat.add_mul,he]
    let x := reach z (o.dir s) (i*stride k)
    let y := reach x (o.dir s) (j*stride (k+1))
    have hw : reach z (o.dir s) (d*stride k) = y := by
      unfold y x
      rw [reach_add,he']
    have hind := ih j (by omega) x (k+1) hn' (by omega)
    rw [hw]
    have hback : discrepancy μ (readAt o f (k+1) y) (readAt o f k y) ≤
        32*allowance p k := by rw [discrepancy_symm]; exact change_level y hh
    refine (discrepancy_tri _ (readAt o f k x) _).trans
      ((add_le_add (straight s z hh i)
        ((discrepancy_tri _ (readAt o f (k+1) x) _).trans
          (add_le_add (change_level x hh)
            ((discrepancy_tri _ (readAt o f (k+1) y) _).trans
              (add_le_add hind hback))))).trans ?_)
    have hi' : (i : ℝ) ≤ 64 := by exact_mod_cast hi.le
    rw [allowance_next]
    linarith [mul_le_mul_of_nonneg_right hi' ha]

theorem travel_axis (hp : 0 ≤ p) (hc : cost*p ≤ 1/2)
    (h : Joint μ (separate o) (errs o f 0) p) (hn : 8 ≤ n)
    (s : Bool) (z : Site n) (d : ℕ) (hd : d ≤ n) :
    discrepancy μ (fun x => f x z) (fun x => f x (reach z (o.dir s) d)) ≤ 512*p := by
  have ht := travel hp hc h s z 0 d (by simpa [stride]) (by simpa [stride])
  simp only [stride,pow_zero,allowance,mul_one] at ht
  exact ht

end TruthMines.Results.WilsonSlabOverlap
