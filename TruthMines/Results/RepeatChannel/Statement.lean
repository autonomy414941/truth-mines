module

public import TruthMines.Results.LargeAlphabetDeletion.Statement
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Statements for sharp large-alphabet synchronization loss for iid repeat channels

Declares `Experiment`, `input`, `info`, `rate`, `cap`, `thin`, `Durations`, `Family`,
`Runs`, `joinRun`, `runs`, `emit`, `medium`, `repeatCapacity`, `Copies`,
`Copies.Confusable`, `Copies.extra`, `Copies.draw`, `Copies.lengths`,
`Copies.capacity`, `Copies.poisson`, and the headline claims
`Claim.capacity_expansion` and `Claim.poisson_expansion`.
-/

@[expose] public section

namespace TruthMines.Results.RepeatChannel

noncomputable section

open Finset Real Filter Topology LargeAlphabetDeletion

/-- A finitely supported expectation, including its action on arbitrary tests. -/
structure Experiment (α : Type) where
  E : (α → ℝ) → ℝ
  const (c : ℝ) : E (fun _ => c) = c
  mono {f g : α → ℝ} : (∀ x, f x ≤ g x) → E f ≤ E g
  add (f g : α → ℝ) : E (fun a => f a + g a) = E f + E g
  mul (c : ℝ) (f : α → ℝ) : E (fun a => c * f a) = c * E f
  finite : ∃ s : Finset α, ∀ f g : α → ℝ, (∀ a ∈ s, f a = g a) → E f = E g

namespace Experiment

variable {α β : Type} (P : Experiment α)

def point (x : α) : Experiment α where
  E f := f x
  const _ := rfl
  mono h := h x
  add _ _ := rfl
  mul _ _ := rfl
  finite := ⟨{x}, fun _ _ h => h x (by simp)⟩

def bind (F : α → Experiment β) : Experiment β where
  E h := P.E fun a => (F a).E h
  const c := by simp only [const]
  mono h := P.mono fun a => (F a).mono h
  add _ _ := by simp only [add]
  mul _ _ := by simp only [mul]
  finite := by
    classical
    obtain ⟨s,hs⟩ := P.finite
    choose t ht using (fun a => (F a).finite)
    exact ⟨s.biUnion t, fun f g h => hs _ _ fun a ha =>
      ht a f g fun b hb => h b (mem_biUnion.mpr ⟨a,ha,hb⟩)⟩

open scoped Classical in
def mass (a : α) : ℝ := P.E fun b => if a = b then 1 else 0

end Experiment

variable {q n : ℕ} {d : ℝ} {β : Type}

def input (P : Law q n) : Experiment (Word q) where
  E f := ∑ x ∈ words q n, P.p x * f x
  const c := by rw [← sum_mul, P.total, one_mul]
  mono h := sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (h x) (P.nonneg _ hx)
  add _ _ := by simp [mul_add, sum_add_distrib]
  mul c _ := by simp only [mul_sum, mul_left_comm]
  finite := ⟨words q n, fun _ _ h => sum_congr rfl fun x hx => by rw [h x hx]⟩

/-- Expected log likelihood ratio between the channel and output marginal. -/
def info (W : Word q → Experiment β) (P : Law q n) : ℝ :=
  (input P).E fun x => (W x).E fun y =>
    log ((W x).mass y / ((input P).bind W).mass y)

/-- Per-letter supremum over input laws and finite observation resolutions. -/
def rate (V : ℕ → Word q → Experiment β) (n : ℕ) : ℝ :=
  sSup (Set.range fun t : ℕ × Law q n => info (V t.1) t.2 / n)

def cap (V : ℕ → Word q → Experiment β) : ℝ :=
  sInf (Set.range fun n : ℕ => rate V (n+1))

def thin (hd : 0 < d) (hd' : d < 1) (x : Word q) : Experiment (Word q) where
  E := avg d x
  const r := by
    have hzero : ∀ {u v : Word q}, u.length < v.length → channel d u v = 0 := by
      intro u v h
      induction u generalizing v with
      | nil => cases v <;> simp_all [channel]
      | cons a u ih =>
        cases v with
        | nil => simp at h
        | cons b v =>
          simp only [List.length_cons, Nat.succ_lt_succ_iff] at h
          rw [channel, ih h, ih (by simp; omega)]
          simp
    have hmem : ∀ (y : Word q) (m : ℕ), y ∈ traces q m ↔ y.length ≤ m := by
      intro y m
      induction m generalizing y with
      | zero => simp [traces]
      | succ m ih => cases y <;> simp [traces, ih, extend]
    have htsum : ∀ (m : ℕ) (f : Word q → ℝ),
        ∑ y ∈ traces q (m+1), f y = f [] + ∑ a : Fin q, ∑ y ∈ traces q m, f (a :: y) := by
      intro m f
      rw [traces, sum_insert, extend, sum_image, sum_product]
      · intro p _ t _
        cases p; cases t; simp
      · simp [extend]
    induction x with
    | nil => simp [avg, traces, channel]
    | cons a x ih =>
      have hext : avg d x (fun _ => r) = ∑ y ∈ traces q (x.length + 1), channel d x y * r := by
        apply sum_subset
        · intro y hy; exact (hmem y _).mpr ((hmem y _).mp hy |>.trans (Nat.le_succ _))
        · intro y _ hy; rw [hzero (by simpa [hmem] using hy), zero_mul]
      have hcons : avg d (a :: x) (fun _ => r) =
          d * avg d x (fun _ => r) + (1 - d) * avg d x (fun _ => r) := by
        nth_rw 1 [hext]
        unfold avg
        rw [List.length_cons, htsum, htsum]
        simp only [channel, add_mul, sum_add_distrib, ite_mul, zero_mul,
          sum_ite_irrel, sum_const_zero, sum_ite_eq', mem_univ, ite_true, mul_add, mul_sum,
          mul_assoc, add_assoc]
      rw [hcons, ih]; ring
  mono h := by
    have hnn : ∀ u v : Word q, 0 ≤ channel d u v := by
      intro u v
      have hp := sub_pos.mpr hd'
      induction u generalizing v with
      | nil => cases v <;> simp [channel]
      | cons a u ih =>
        cases v with
        | nil => rw [channel]; exact mul_nonneg hd.le (ih [])
        | cons b v =>
          rw [channel]
          exact add_nonneg (mul_nonneg hd.le (ih _))
            (ite_nonneg (mul_nonneg hp.le (ih _)) le_rfl)
    exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h y) (hnn x y)
  add _ _ := by simp [avg, mul_add, sum_add_distrib]
  mul _ _ := by simp only [avg, mul_sum, mul_left_comm]
  finite := ⟨traces q x.length, fun _ _ h => sum_congr rfl fun y hy => by rw [h y hy]⟩

abbrev Durations := ℕ → Experiment ℕ
abbrev Family := ℕ → Durations

abbrev Runs (q : ℕ) := List (Fin q × ℕ)

/-- Internal run lengths are stored less one. -/
def joinRun (a : Fin q) : Runs q → Runs q
  | [] => [(a,0)]
  | (b,k) :: w => if a = b then (a,k+1) :: w else (a,0) :: (b,k) :: w

def runs : Word q → Runs q
  | [] => []
  | a :: y => joinRun a (runs y)

/-- The output records each run label and its observed positive length. -/
def emit (R : Durations) : Runs q → Experiment (Runs q)
  | [] => .point []
  | (a,k) :: w => (R k).bind fun j =>
      (emit R w).bind fun z => .point ((a,j) :: z)

def medium (R : Durations) (hd : 0 < d) (hd' : d < 1) (x : Word q) :
    Experiment (Runs q) := (thin hd hd' x).bind fun y => emit R (runs y)

/-- Dobrushin's block information formula, in nats per input symbol. -/
def repeatCapacity (q : ℕ) (V : Family) (hd : 0 < d) (hd' : d < 1) : ℝ :=
  cap (fun m => medium (q := q) (V m) hd hd')

structure Copies where
  prob : ℕ → ℝ
  nonneg : ∀ j, 0 ≤ prob j
  total : HasSum prob 1
  deletes : 0 < prob 0
  survives : prob 0 < 1

namespace Copies

variable (P : Copies)

/-- The positive support intersects its sumset. -/
def Confusable : Prop :=
  ∃ a b : ℕ, 0 < P.prob (a+1) ∧ 0 < P.prob (b+1) ∧ 0 < P.prob (a+b+2)

def extra (i : ℕ) := P.prob (i+1) / (1 - P.prob 0)

lemma extra_nn (i : ℕ) : 0 ≤ P.extra i :=
  div_nonneg (P.nonneg _) (sub_nonneg.mpr P.survives.le)

lemma remaining (m : ℕ) : ∑ i ∈ range m, P.extra i ≤ 1 := by
  have he := (P.total.summable.sum_le_tsum (range (m+1))
    (fun i _ => P.nonneg i)).trans P.total.tsum_eq.le
  rw [sum_range_succ'] at he
  unfold extra
  simp only [div_eq_mul_inv]
  rw [← sum_mul, ← div_eq_mul_inv, div_le_iff₀ (sub_pos.mpr P.survives), one_mul]
  linarith only [he]

/-- Draw of the excess above one, censored at m. -/
def draw (m : ℕ) : Experiment ℕ where
  E f := (∑ i ∈ range m, P.extra i * f i) + (1 - ∑ i ∈ range m, P.extra i)*f m
  const c := by rw [← sum_mul]; ring
  mono h := add_le_add (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (P.extra_nn i))
    (mul_le_mul_of_nonneg_left (h m) (sub_nonneg.mpr (P.remaining m)))
  add f g := by simp only [mul_add,sum_add_distrib]; ring
  mul c f := by
    simp_rw [mul_left_comm _ c]
    rw [← mul_sum, mul_add]
  finite := by
    refine ⟨insert m (range m), fun f g h => ?_⟩
    rw [h m (mem_insert_self _ _)]
    congr 1
    exact sum_congr rfl fun i hi => by rw [h i (mem_insert_of_mem hi)]

/-- Total positive length of a run of k+1 survivors, reported at resolution m. -/
def lengths (m : ℕ) : Durations
  | 0 => (P.draw m).bind fun j => .point (j+1)
  | k+1 => (P.draw m).bind fun j => (lengths m k).bind fun l =>
      .point (min (j+1+l) (m+1))

/-- Supremum over finite observation resolutions inside each block. -/
def capacity (q : ℕ) : ℝ := repeatCapacity q P.lengths P.deletes P.survives

/-- Every input letter independently produces Poisson λ copies. -/
def poisson {s : ℝ} (hs : 0 < s) : Copies where
  prob k := exp (-s) * (s^k / k.factorial)
  nonneg _ := by positivity
  total := by
    have h := (NormedSpace.expSeries_div_hasSum_exp s).mul_left (exp (-s))
    rw [← Real.exp_eq_exp_ℝ, ← exp_add,neg_add_cancel,exp_zero] at h
    exact h
  deletes := by simp [exp_pos]
  survives := by simpa using hs

end Copies

/-- At fixed copy law the coefficient of log log q / q is universal. -/
def Claim.capacity_expansion : Prop :=
  ∀ (P : Copies), P.Confusable →
    Tendsto (fun q : ℕ => q * (benchmark q (P.prob 0) - P.capacity q) / log (log q))
      atTop (𝓝 ((1-P.prob 0)^2 / (-log (P.prob 0))))

/-- Specialization of `Claim.capacity_expansion` to Poisson repetition. -/
def Claim.poisson_expansion : Prop :=
  ∀ {s : ℝ} (hs : 0 < s),
    Tendsto (fun q : ℕ =>
        q * (benchmark q (exp (-s)) - (Copies.poisson hs).capacity q) / log (log q))
      atTop (𝓝 ((1-exp (-s))^2 / s))

end

end TruthMines.Results.RepeatChannel
