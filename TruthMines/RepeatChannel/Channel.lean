module

public import TruthMines.RepeatChannel.Information

/-!
# The iid repeat channel in run-length coordinates

The duration kernel at k is the observed length of a run of k+1 survivors.
It can depend on the resolution. There are no marks at the original symbol
boundaries. The independent repetition model is instantiated in Copies.
-/

@[expose] public section

namespace TruthMines.RepeatChannel

noncomputable section

open Finset Real LargeAlphabetDeletion

variable {q : ℕ} {d : ℝ}

def thin (hd : 0 < d) (hd' : d < 1) (x : Word q) : Experiment (Word q) where
  E := avg d x
  const := avg_const x
  mono h := sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h y) (channel_nonneg hd hd' x y)
  add := avg_add x
  mul := avg_mul x
  finite := ⟨traces q x.length, fun _ _ h => sum_congr rfl fun y hy => by rw [h y hy]⟩

lemma avg_le (hd : 0 < d) (hd' : d < 1) (x : Word q) {f g : Word q → ℝ}
    (h : ∀ y, y.length ≤ x.length → f y ≤ g y) : avg d x f ≤ avg d x g :=
  sum_le_sum fun y hy => mul_le_mul_of_nonneg_left
    (h y ((mem_traces ..).mp hy)) (channel_nonneg hd hd' x y)

lemma avg_sub (x : Word q) (f g : Word q → ℝ) :
    avg d x (fun y => f y - g y) = avg d x f - avg d x g := by
  simp [avg, mul_sub, sum_sub_distrib]

abbrev Durations := ℕ → Experiment ℕ
abbrev Family := ℕ → Durations

/-- At every resolution some length can come from either one or two
identical survivors. Its two probabilities are uniformly bounded below. -/
def Overlap (V : Family) : Prop :=
  ∃ a p : ℝ, 0 < a ∧ 0 < p ∧ ∀ m : ℕ, ∃ j : ℕ,
    a ≤ (V m 0).mass j ∧ p ≤ (V m 1).mass j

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

def labels (w : Runs q) : Word q := w.map Prod.fst

/-- Collapse equal consecutive symbols, continuing a possible preceding run. -/
def collapse (b : Option (Fin q)) : Word q → Word q
  | [] => []
  | a :: y => if b = some a then collapse (some a) y else a :: collapse (some a) y

def dups : Word q → ℝ
  | [] => 0
  | a :: y => hit a 0 y + dups y

lemma runs_cons (a : Fin q) (y : Word q) :
    ∃ k w, runs (a::y) = (a,k) :: w ∧ labels w = collapse (some a) y := by
  induction y generalizing a with
  | nil => exact ⟨0, [], rfl, rfl⟩
  | cons b y ih =>
    obtain ⟨k,w,hw,he⟩ := ih b
    rw [runs, hw, joinRun, collapse]
    by_cases h : a = b
    · subst b
      exact ⟨k+1, w, by simp, by simp [he]⟩
    exact ⟨0, (b,k)::w, by simp [h], by simpa [h, labels] using he⟩

lemma labels_runs (y : Word q) : labels (runs y) = collapse none y := by
  cases y with
  | nil => rfl
  | cons a y =>
    obtain ⟨k,w,h,e⟩ := runs_cons a y
    rw [h]
    exact congrArg (List.cons a) e

lemma emit_labels (R : Durations) (w : Runs q) (f : Word q → ℝ) :
    (emit R w).E (fun z => f (labels z)) = f (labels w) := by
  induction w generalizing f with
  | nil => rfl
  | cons p w ih =>
    obtain ⟨a,k⟩ := p
    rw [emit, Experiment.bind_eval]
    change (R k).E (fun _ => (emit R w).E (fun z => f (a :: labels z))) = _
    rw [Experiment.const]
    exact ih (fun y => f (a::y))

lemma medium_labels (R : Durations) (hd : 0 < d) (hd' : d < 1)
    (x : Word q) (f : Word q → ℝ) :
    (medium R hd hd' x).E (fun z => f (labels z)) =
      avg d x (fun y => f (collapse none y)) := by
  rw [medium, Experiment.bind_eval]
  simp_rw [emit_labels, labels_runs]
  rfl

end

end TruthMines.RepeatChannel
