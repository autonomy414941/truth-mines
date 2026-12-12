import TruthMines.HadwigerNelson.Comparison

/-!
# Assembly of a sector certificate

An unpaired slab contributes a baseline bound and may fund angular
overlap. A pair of slabs contributes an improved bound at a cost in
overlap. Adding the inequalities before using nonnegativity of the
overlap allows these contributions to cancel across different heights.
-/

noncomputable section

open MeasureTheory Set Real Function

namespace TruthMines.HadwigerNelson.Grid

/-- All four quantities have the common grid scale. The baseline uses
twice this scale to allow for trapezoidal integration. -/
structure Account where
  ok : Bool
  baseline : ℕ
  gain : ℕ
  funding : ℕ
  debt : ℕ

namespace Account

def empty : Account := ⟨true, 0, 0, 0, 0⟩

def add (a b : Account) : Account :=
  ⟨a.ok && b.ok, a.baseline + b.baseline, a.gain + b.gain,
    a.funding + b.funding, a.debt + b.debt⟩

def amount (a : Account) (S : Finset ℝ) (L : ℕ) : ℝ :=
  S.card * (val a.baseline / 2 - val a.gain) +
    (val a.debt - val a.funding) * overlap S (val L)

theorem amount_add (a b : Account) (S : Finset ℝ) (L : ℕ) :
    (add a b).amount S L = a.amount S L + b.amount S L := by
  simp only [add, amount, val_add]
  ring

theorem amount_empty (S : Finset ℝ) (L : ℕ) : empty.amount S L = 0 := by
  simp [amount, empty]

def sum (start step : ℕ) (f : ℕ → Account) : ℕ → Account
  | 0 => empty
  | n + 1 => add (sum start step f n) (f (start + n * step))

/-- The summation lemma uses additivity for either one interval or a
pair of intervals at a fixed offset. -/
theorem sum_sound (S : Finset ℝ) (L start step : ℕ) (f : ℕ → Account) (g : ℕ → ℕ → ℝ)
    (hg : ∀ a b c, g a b + g b c = g a c)
    (hf : ∀ a, (f a).ok = true → g a (a + step) ≤ val step * (f a).amount S L)
    (n : ℕ) (hn : (sum start step f n).ok = true) :
    g start (start + n * step) ≤ val step * (sum start step f n).amount S L := by
  induction n with
  | zero =>
    simp only [Nat.zero_mul, Nat.add_zero, sum, amount_empty, mul_zero]
    linarith [hg start start start]
  | succ n ih =>
    rw [sum] at hn ⊢
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hn
    rw [Nat.succ_mul, ← Nat.add_assoc, ← hg start (start + n * step) (start + n * step + step),
      amount_add, mul_add]
    exact add_le_add (ih ha) (hf _ hb)

end Account

/-- The choice of cuts and bands is completely arbitrary. The checker
validates them whenever they are used. -/
structure Plan where
  w : ℕ
  step : ℕ
  length : ℕ
  cut : ℕ → ℕ
  bands : Profile → Profile → ℕ → Pair

namespace Plan

def cell (z : Plan) (a : ℕ) : Profile :=
  ⟨a, a + z.step, z.cut a, z.cut (a + z.step)⟩

def single (z : Plan) (a : ℕ) : Account :=
  let p := z.cell a
  ⟨p.check z.w, p.total z.w, 0, p.funding z.w z.length, 0⟩

def paired (z : Plan) (h a : ℕ) : Account :=
  let p := z.cell a
  let q := z.cell (a + h)
  let c := z.bands p q h
  ⟨p.check z.w && q.check z.w && c.check p q z.w z.length h,
    p.total z.w + q.total z.w + 2 * c.charge, c.gross z.length, 0, c.debt⟩

def area (z : Plan) (S : Finset ℝ) (a b : ℕ) : ℝ :=
  ∫ t in val a..val b, row S (val z.w) t

variable (z : Plan) (S : Finset ℝ)

theorem area_add (a b c : ℕ) :
    z.area S a b + z.area S b c = z.area S a c :=
  intervalIntegral.integral_add_adjacent_intervals (ii_row S _ _ _) (ii_row S _ _ _)

theorem area_cell (a : ℕ) :
    z.area S a (a + z.step) = val z.step *
      (S.card * (val ((z.cell a).total z.w) / 2) - (z.cell a).reserve z.w S) := by
  have he := Profile.area_eq S (z.cell a) z.w
  change _ = (val (a + z.step) - val a) * _ at he
  rw [val_add, add_sub_cancel_left] at he
  exact he

theorem single_sound (a : ℕ) (h : (z.single a).ok = true) :
    z.area S a (a + z.step) ≤ val z.step * (z.single a).amount S z.length := by
  have hp := Profile.slab_of_check (p := z.cell a) (w := z.w) h
  rw [area_cell]
  apply mul_le_mul_of_nonneg_left _ (val_nonneg _)
  simp only [single, Account.amount, val_zero]
  linarith [Profile.reserve_funding S hp z.length]

theorem paired_sound (h a : ℕ) (hc : (z.paired h a).ok = true) :
    z.area S a (a + z.step) + z.area S (a + h) (a + z.step + h) ≤
      val z.step * (z.paired h a).amount S z.length := by
  let p := z.cell a
  let q := z.cell (a + h)
  let c := z.bands p q h
  change (p.check z.w && q.check z.w && c.check p q z.w z.length h) = true at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨ha, hb⟩, hh⟩ := hc
  have he := Pair.reserve_pair S (Profile.slab_of_check ha) (Profile.slab_of_check hb) hh
  rw [add_right_comm a z.step h, area_cell, area_cell, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (val_nonneg _)
  change S.card * (val (p.total z.w) / 2) - p.reserve z.w S +
    (S.card * (val (q.total z.w) / 2) - q.reserve z.w S) ≤
    S.card * (val (p.total z.w + q.total z.w + 2 * c.charge) / 2 - val (c.gross z.length)) +
      (val c.debt - val 0) * overlap S (val z.length)
  rw [val_add, val_add, val_mul, val_zero]
  push_cast
  linarith

/-- `pairs n` matches the next `n` cells to the following `n` cells. -/
inductive Block
  | singles (n : ℕ)
  | pairs (n : ℕ)

def advance (b : Block) : ℕ :=
  match b with
  | .singles n => n * z.step
  | .pairs n => n * z.step + n * z.step

def block (a : ℕ) (b : Block) : Account :=
  match b with
  | .singles n => Account.sum a z.step z.single n
  | .pairs n => Account.sum a z.step (z.paired (n * z.step)) n

theorem block_sound (a : ℕ) (b : Block) (hc : (z.block a b).ok = true) :
    z.area S a (a + z.advance b) ≤ val z.step * (z.block a b).amount S z.length := by
  cases b with
  | singles n =>
    exact Account.sum_sound S z.length a z.step z.single (z.area S) (z.area_add S)
      (z.single_sound S) n hc
  | pairs n =>
    let h := n * z.step
    have he := Account.sum_sound S z.length a z.step (z.paired h)
      (fun x y => z.area S x y + z.area S (x + h) (y + h))
      (fun x y t => by
        rw [add_add_add_comm, area_add, area_add]) (z.paired_sound S h) n hc
    change z.area S a (a + h) + z.area S (a + h) (a + h + h) ≤ _ at he
    rw [area_add, add_assoc] at he
    exact he

def stop (z : Plan) (a : ℕ) : List Block → ℕ
  | [] => a
  | b :: bs => stop z (a + z.advance b) bs

def tally (z : Plan) (a : ℕ) : List Block → Account
  | [] => Account.empty
  | b :: bs => Account.add (z.block a b) (tally z (a + z.advance b) bs)

theorem tally_sound (a : ℕ) (bs : List Block) (hc : (z.tally a bs).ok = true) :
    z.area S a (z.stop a bs) ≤ val z.step * (z.tally a bs).amount S z.length := by
  induction bs generalizing a with
  | nil => simp [stop, tally, area, Account.amount_empty]
  | cons b bs ih =>
    rw [tally] at hc ⊢
    obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp hc
    rw [stop, ← area_add z S a (a + z.advance b), Account.amount_add, mul_add]
    exact add_le_add (z.block_sound S a b hl) (ih _ hr)

/-- The debt is expressed in units of overlap. -/
def accepts (bs : List Block) (budget debt : ℕ) : Bool :=
  let a := z.tally quarter bs
  a.ok && decide (z.stop quarter bs = threeEighths ∧ a.debt ≤ a.funding + debt ∧
    a.baseline ≤ budget + 2 * a.gain)

theorem sector_le {bs : List Block} {budget debt : ℕ} (h : z.accepts bs budget debt = true) :
    sector S (val z.w) ≤ S.card * (val z.step * val budget / 2) +
      val z.step * val debt * overlap S (val z.length) := by
  let a := z.tally quarter bs
  simp only [accepts, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hok, hstop, hfund, hbase⟩ := h
  have he := z.tally_sound S quarter bs hok
  rw [hstop, area, val_quarter, val_threeEighths] at he
  refine he.trans ?_
  have h₁ : val a.debt - val a.funding ≤ val debt := by
    have hv := val_mono hfund
    rw [val_add] at hv
    unfold a
    linarith
  have h₂ : val a.baseline ≤ val budget + 2 * val a.gain := by
    have hv := val_mono hbase
    rw [val_add, val_mul] at hv
    push_cast at hv
    exact hv
  calc
    _ ≤ val z.step * (S.card * (val budget / 2) + val debt * overlap S (val z.length)) := by
      apply mul_le_mul_of_nonneg_left _ (val_nonneg _)
      exact add_le_add (mul_le_mul_of_nonneg_left (by change val a.baseline / 2 - val a.gain ≤ _; linarith)
        (Nat.cast_nonneg (α := ℝ) S.card)) (mul_le_mul_of_nonneg_right h₁
        (overlap_nonneg _ (val_nonneg _)))
    _ = _ := by ring

end Plan
end TruthMines.HadwigerNelson.Grid
