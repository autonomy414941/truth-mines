module

public import TruthMines.Results.WilsonSlabOverlap.Witness

@[expose] public section

noncomputable section

namespace TruthMines.Results.WilsonSlabOverlap

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory

open Set

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {n : ℕ} {o : Plane} {p : ℝ} {f : Ω → Site n → Bool}

def errs (o : Plane) (f : Ω → Site n → Bool) (k : ℕ) (z : Site n) :=
  {x | mismatch o k z (f x)}

def allowance (p : ℝ) (k : ℕ) := p * (1/2 : ℝ)^k

theorem allowance_nonneg (hp : 0 ≤ p) (k : ℕ) : 0 ≤ allowance p k := by
  unfold allowance
  positivity

theorem allowance_next (p : ℝ) (k : ℕ) :
    allowance p (k+1) = allowance p k * (1/2) := by rw [allowance,allowance,pow_succ,mul_assoc]

theorem cost_bound (hp : 0 ≤ p) (hc : cost*p ≤ 1/2) (k : ℕ) :
    cost * allowance p k ^ 2 ≤ allowance p (k+1) := by
  have hq : 0 ≤ cost := Nat.cast_nonneg _
  have ha : allowance p k ≤ p := mul_le_of_le_one_right hp (pow_le_one₀ (by norm_num)
    (by norm_num))
  rw [allowance_next,mul_comm (allowance p k),sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left ha hq).trans hc)
    (allowance_nonneg hp _)

/-- The simultaneous error bound squares before paying for witnesses. -/
theorem coarse_joint [NeZero n] (hp : 0 ≤ p) (hc : cost*p ≤ 1/2)
    (h : Joint μ (separate o) (errs o f 0) p)
    (k : ℕ) (hn : 8*stride k ≤ n) :
    Joint μ (distant o k) (errs o f k) (allowance p k) := by
  induction k with
  | zero =>
    rw [show allowance p 0 = p by simp [allowance]]
    exact h
  | succ k ih =>
    let _ : Fintype Fork := Fintype.ofFinite _
    let _ := fork_inhabited
    have hn' := hn
    rw [stride_next] at hn'
    have hu := (ih (by omega)).branch (distant_irrefl o k) (child o k)
      (siblings o k hn) (cousins o k) (A:=errs o f (k+1))
      (fun z x hx => witness o k z (f x) hx)
    refine hu.raise (by positivity) ?_
    rw [← Nat.card_eq_fintype_card]
    exact cost_bound hp hc k

/-- Outer probability of disagreeing labels; only the triangle inequality is needed. -/
def discrepancy (μ : Measure Ω) (f g : Ω → Bool) := μ.real {x | f x ≠ g x}

omit [IsFiniteMeasure μ] in
theorem discrepancy_symm (u v : Ω → Bool) : discrepancy μ u v = discrepancy μ v u := by
  unfold discrepancy
  congr 1
  ext x
  exact ne_comm

omit [IsFiniteMeasure μ] in
@[simp] theorem discrepancy_self (u : Ω → Bool) : discrepancy μ u u = 0 := by
  simp [discrepancy]

theorem discrepancy_tri (u v w : Ω → Bool) :
    discrepancy μ u w ≤ discrepancy μ u v + discrepancy μ v w := by
  refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
  intro x hx
  exact or_iff_not_imp_left.mpr fun he h' => hx ((not_not.mp he).trans h')

def readAt (o : Plane) (f : Ω → Site n → Bool) (k : ℕ) (z : Site n) :=
  fun x => label o (f x) k z

theorem straight (s : Bool) (z : Site n) {k : ℕ} {a : ℝ}
    (h : Joint μ (distant o k) (errs o f k) a) (d : ℕ) :
    discrepancy μ (readAt o f k z)
      (readAt o f k (reach z (o.dir s) (d*stride k))) ≤ d*a := by
  induction d with
  | zero => simp
  | succ d ih =>
    let y := reach z (o.dir s) (d*stride k)
    have he : discrepancy μ (readAt o f k y) (readAt o f k (reach y (o.dir s) (stride k))) ≤ a :=
      by
        refine (measureReal_mono ?_).trans (h.one y)
        intro x hx
        exact ⟨s,hx⟩
    rw [Nat.succ_mul,← reach_add,Nat.cast_succ,add_mul,one_mul]
    exact (discrepancy_tri _ _ _).trans (add_le_add ih he)

end TruthMines.Results.WilsonSlabOverlap
