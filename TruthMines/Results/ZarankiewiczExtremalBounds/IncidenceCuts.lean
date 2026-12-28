module

public import TruthMines.Results.ZarankiewiczExtremalBounds.HighRows

/-!
# Propagating mixed-moment inequalities between the two sides

A cut has two roles. It certifies a pointwise inequality for every column
of degree `d` meeting `x` high rows, and uses the resulting sum to exclude
pairs `(h,P)` of high-row count and excess. The opposite side contributes
`L Q - U j` to this sum, where `(j,Q)` is its own pair. The bound `w` on
this contribution must follow from earlier cuts alone. Both sides start
with the same constraints, so each new cut applies symmetrically.

For each count we check only the first excess that would violate the
proposed bound. Monotonicity then rules out every larger excess.
-/

@[expose] public section

namespace TruthMines.Results.ZarankiewiczExtremalBounds

open Finset

/-- Coefficients in the column inequality and the budget from the opposite side. -/
structure IncidenceCut where
  A : ℕ
  B : ℕ
  C : ℕ
  F : ℕ
  L : ℕ
  U : ℕ
  R : ℕ
  w : ℕ

namespace IncidenceCut

variable (b : IncidenceCut) (n k E : ℕ)

/-- Pointwise dual for the incidence count, neighbourhood load, pair count and coverage. -/
def column (k d x : ℕ) : Bool :=
  decide ((b.A + b.B*k)*x + b.U*(if k < d then 1 else 0) + b.R*(x*(if d < k then 1 else 0)) ≤
    b.C*(x*(x-1)) + b.F + b.L*(k-d) + b.B*(x*d))

/-- For `d ≥ k+1`, checking at `k+1` suffices since the right side increases with `d`. -/
def valid : Bool :=
  (List.range (k+2)).all fun d =>
    (List.range ((if k < d then n else d) + 1)).all fun x => b.column k d x

theorem column_of_valid (hv : b.valid n k = true) {d x : ℕ} (hxd : x ≤ d) (hd : d ≤ n) :
    (b.A + b.B*k)*x + b.U*(if k < d then 1 else 0) + b.R*(x*(if d < k then 1 else 0)) ≤
      b.C*(x*(x-1)) + b.F + b.L*(k-d) + b.B*(x*d) := by
  simp only [valid, List.all_eq_true, List.mem_range, column, decide_eq_true_eq] at hv
  by_cases hk : k < d
  · have h := hv (k+1) (by omega) x (by simp; omega)
    simp [hk, not_lt.mpr hk.le, Nat.sub_eq_zero_of_le hk.le] at h ⊢
    exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hk)) _)
  · exact hv d (by omega) x (by simp [hk]; omega)

/-- A cut excludes the indicated high count and excess. -/
def excludes (n k E h P : ℕ) : Bool :=
  decide (b.C*(h*(h-1)) + b.F*n + b.w + b.B*((n-1)*h) <
    (b.A + b.B*(k-1))*(k*h+P) + b.L*E + b.R*(if n < k^2 then h else 0))

theorem excludes_mono {h P Q : ℕ} (hp : P ≤ Q) (hx : b.excludes n k E h P = true) :
    b.excludes n k E h Q = true := by
  simp only [excludes, decide_eq_true_eq] at hx ⊢
  exact lt_of_lt_of_le hx (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left hp _)) _) _)

variable {n k E} {M : BinaryMatrix n}

/-- Summing the pointwise test uses the same restricted degrees for both moments. -/
theorem admits (hM : RectangleFree M) (hk : 0 < k) (hw : k*n + E ≤ totalOnes M)
    (hv : b.valid n k = true)
    (hb : b.L * excess (transposeMatrix M) k ≤ b.w + b.U * highCount (transposeMatrix M) k) :
    b.excludes n k E (highCount M k) (excess M k) = false := by
  have ht := sum_le_sum (s := univ) (fun c _ =>
    b.column_of_valid n k hv (highInc_le M k c) (colDeg_le M c))
  have hd : (∑ c, (k - colDeg M c)) = deficit (transposeMatrix M) k := rfl
  simp only [sum_add_distrib, ← mul_sum, sum_highInc, sum_const, card_univ,
    Fintype.card_fin, sum_high_columns, hd] at ht
  have hs : n • b.F = b.F*n := by simp [mul_comm]
  rw [hs] at ht
  have he := excess_balance (transposeMatrix M) k
  rw [totalOnes_transposeMatrix] at he
  have hl := Nat.mul_le_mul_left b.L
    (show E + deficit (transposeMatrix M) k ≤ excess (transposeMatrix M) k by omega)
  have hc := Nat.mul_le_mul_left b.C (highInc_pairs k hM)
  have hr := Nat.mul_le_mul_left b.R (highInc_cover k hM hk)
  have hm := Nat.mul_le_mul_left b.B (highInc_load k hM)
  simp only [excludes, decide_eq_false_iff_not, not_lt]
  zify [hk] at ht hb hl hc hm hr ⊢
  linarith only [ht, hb, hl, hc, hm, hr]

/-- Some previous cut already excludes this pair. -/
def ruledOut (n k E : ℕ) (prior : List IncidenceCut) (h P : ℕ) : Bool :=
  prior.any fun b => b.excludes n k E h P

/-- The budget `L P ≤ w + U h` follows from the preceding cuts. -/
def budget (n k E : ℕ) (prior : List IncidenceCut) (b : IncidenceCut) : Bool :=
  b.L == 0 || (List.range n).all fun i =>
    let h := i + 1
    ruledOut n k E prior h (max (max h E) ((b.w + b.U*h) / b.L + 1))

/-- The list order is significant. The final test must rule out every count. -/
def check (n k E : ℕ) (prior : List IncidenceCut) : List IncidenceCut → Bool
  | [] => (List.range n).all fun i => ruledOut n k E prior (i+1) (max (i+1) E)
  | b :: rest => b.valid n k && budget n k E prior b && check n k E (b :: prior) rest

variable {prior : List IncidenceCut}

private def Compatible (k E : ℕ) (prior : List IncidenceCut) (M : BinaryMatrix n) : Prop :=
  ∀ b ∈ prior, b.excludes n k E (highCount M k) (excess M k) = false

private theorem not_ruledOut (hc : Compatible k E prior M)
    {P : ℕ} (hp : P ≤ excess M k) :
    ruledOut n k E prior (highCount M k) P ≠ true := by
  intro hx
  obtain ⟨b, hb, he⟩ := List.any_eq_true.mp hx
  have h := b.excludes_mono n k E hp he
  rw [hc b hb] at h
  contradiction

private theorem basic_bounds (he : 0 < E) (hw : k*n + E ≤ totalOnes M) :
    0 < highCount M k ∧ max (highCount M k) E ≤ excess M k := by
  have hb := excess_balance M k
  exact ⟨highCount_pos_of_excess_pos M k (by omega),
    max_le (highCount_le_excess M k) (by omega)⟩

private theorem budget_sound (hc : Compatible k E prior M)
    (he : 0 < E) (hw : k*n + E ≤ totalOnes M) {b : IncidenceCut}
    (hb : budget n k E prior b = true) :
    b.L * excess M k ≤ b.w + b.U * highCount M k := by
  simp only [budget, Bool.or_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hb
  rcases hb with hl | ht
  · simp [hl]
  by_contra! h
  obtain ⟨hh, hp⟩ := basic_bounds he hw
  have h₁ := highCount_le M k
  have hv := ht (highCount M k - 1) (by omega)
  rw [Nat.sub_add_cancel hh] at hv
  have hl : 0 < b.L := by by_contra! hz; rw [Nat.eq_zero_of_le_zero hz, zero_mul] at h; omega
  exact not_ruledOut hc (max_le hp ((Nat.div_lt_iff_lt_mul hl).mpr (by rwa [mul_comm (excess M k)]))) hv

private theorem check_sound (hM : RectangleFree M) (hk : 0 < k)
    (he : 0 < E) (hw : k*n + E ≤ totalOnes M) (cuts : List IncidenceCut)
    (hc : Compatible k E prior M) (ht : Compatible k E prior (transposeMatrix M))
    (hv : check n k E prior cuts = true) : False := by
  induction cuts generalizing prior with
  | nil =>
    obtain ⟨hh, hp⟩ := basic_bounds he hw
    have h₁ := highCount_le M k
    simp only [check, List.all_eq_true, List.mem_range] at hv
    have h := hv (highCount M k - 1) (by omega)
    rw [Nat.sub_add_cancel hh] at h
    exact not_ruledOut hc hp h
  | cons b rest ih =>
    simp only [check, Bool.and_eq_true] at hv
    have hw' : k*n + E ≤ totalOnes (transposeMatrix M) := by rwa [totalOnes_transposeMatrix]
    refine ih (prior := b :: prior) ?_ ?_ hv.2
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact a.admits hM hk hw hv.1.1 (budget_sound ht he hw' hv.1.2)
      · exact hc a ha
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact a.admits (transposeMatrix_rectangleFree hM) hk hw' hv.1.1
          (budget_sound hc he hw hv.1.2)
      · exact ht a ha

/-- A successful check certifies a bound for unrestricted rectangle-free matrices. -/
theorem upper (hk : 0 < k) (he : 0 < E) (cuts : List IncidenceCut)
    (hv : check n k E [] cuts = true) : ZarankiewiczRectangleFreeUpper n (k*n + E - 1) := by
  intro M hM
  by_contra! hw
  exact check_sound hM hk he (by omega) cuts (by simp [Compatible]) (by simp [Compatible]) hv

end IncidenceCut

end TruthMines.Results.ZarankiewiczExtremalBounds
