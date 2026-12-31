module

public import TruthMines.Results.RepeatChannel.Overlap

/-!
# Charging the observed run lengths to adjacent matches
-/

@[expose] public section

namespace TruthMines.Results.RepeatChannel

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Words Finset Real LargeAlphabetDeletion

variable {q n : ℕ} {R : Durations} {δ : ℝ}

def count : Runs q → ℕ
  | [] => 0
  | (_,k) :: t => (k+1) + count t

def merges : Runs q → ℝ
  | [] => 0
  | (_,k) :: t => k + merges t

lemma count_join (a : Fin q) (w : Runs q) :
    count (joinRun a w) = count w + 1 := by
  cases w with
  | nil => rfl
  | cons p w =>
    obtain ⟨b,k⟩ := p
    rw [joinRun]
    split <;> simp only [count] <;> omega

lemma count_runs (y : Word q) : count (runs y) = y.length := by
  induction y with
  | nil => rfl
  | cons a y ih => rw [runs, count_join, ih, List.length_cons]

lemma merges_runs (y : Word q) : merges (runs y) = dups y := by
  induction y with
  | nil => rfl
  | cons a y ih =>
    rw [dups, ← ih, runs]
    cases y with
    | nil => simp [runs, joinRun, merges, hit]
    | cons b y =>
      obtain ⟨k,w,h,_⟩ := runs_cons b y
      rw [h, joinRun]
      by_cases he : a = b
      · subst b
        simp [merges, hit]
        ring
      simp [merges, hit, he, Ne.symm he]

lemma size_runs (y : Word q) :
    (collapse none y).length + dups y = (y.length:ℝ) := by
  have he (w : Runs q) : (labels w).length + merges w = (count w:ℝ) := by
    induction w with
    | nil => simp [labels, merges, count]
    | cons p w ih =>
      obtain ⟨a,k⟩ := p
      simp only [labels, List.length_map, List.length_cons, merges, count, Nat.cast_add,
        Nat.cast_one] at *
      linarith
  simpa only [labels_runs, merges_runs, count_runs] using he (runs y)

/-- Conditional reference distribution given the list of run labels. -/
def simulate (R : Durations) (hq : 2 ≤ q) (n : ℕ) : Word q → Experiment (Runs q)
  | [] => .point []
  | a :: y => (surrogate R hq n).bind fun i =>
      (simulate R hq n y).bind fun z => .point ((a,i)::z)

def Discount (R : Durations) (hq : 2 ≤ q) (δ : ℝ) : Prop :=
  ∀ n k : ℕ, k ≤ n → ∀ f : ℕ → ℝ, (R k).E f ≤
        log ((surrogate R hq n).E (fun i => exp (f i))) + 2/q + (1-δ)*log q*k

lemma run_cost {hq : 2 ≤ q} (hc : Discount R hq δ) (w : Runs q) (hw : count w ≤ n)
    (f : Runs q → ℝ) :
    (emit R w).E f ≤
      log ((simulate R hq n (labels w)).E (fun z => exp (f z))) +
      (count w:ℝ)*(2/q) + (1-δ)*log q*merges w := by
  induction w generalizing f with
  | nil => simp [emit, count, merges, labels, simulate]
  | cons p w ih =>
    obtain ⟨a,k⟩ := p
    rw [count] at hw
    let T := simulate R hq n (labels w)
    let g (i : ℕ) := log (T.E (fun z => exp (f ((a,i)::z))))
    have he (i : ℕ) : exp (g i) = T.E (fun z => exp (f ((a,i)::z))) :=
      exp_log (T.pos (fun _ => exp_pos _))
    have h := hc n k (by omega) g
    simp_rw [he] at h
    have hu := (R k).mono (fun i => ih (by omega) (fun z => f ((a,i)::z)))
    rw [Experiment.add, Experiment.add, Experiment.const, Experiment.const] at hu
    change (R k).E _ ≤ (R k).E g + _ + _ at hu
    rw [emit, Experiment.bind_eval, count, merges, Nat.cast_add, Nat.cast_add, Nat.cast_one]
    change (R k).E (fun i => (emit R w).E (fun z => f ((a,i)::z))) ≤
      log ((surrogate R hq n).E (fun i => T.E (fun z => exp (f ((a,i)::z))))) + _ + _
    have ht := mul_nonneg (Nat.cast_nonneg (α := ℝ) k)
      (by positivity : 0 ≤ (2:ℝ)/q)
    linarith only [hu,h,ht]

lemma labels_cost {d : ℝ} (hd : 0 < d) (hd' : d < 1)
    {hq : 2 ≤ q} (hc : Discount R hq δ) {x : Word q} (hx : x.length = n)
    (f : Runs q → ℝ) :
    (medium R hd hd' x).E f ≤
      avg d x (fun y => log ((simulate R hq n (collapse none y)).E (fun z => exp (f z)))) +
      (1-d)*x.length*(2/q) + (1-δ)*log q*avg d x dups := by
  have he (y : Word q) (hy : y.length ≤ x.length) :=
    run_cost hc (runs y) (show count (runs y) ≤ n by rw [count_runs, ← hx]; exact hy) f
  simp only [labels_runs, count_runs, merges_runs] at he
  have hu := avg_le hd hd' x he
  rw [avg_add, avg_add, avg_mul] at hu
  simp_rw [mul_comm (Nat.cast _ : ℝ) (2/(q:ℝ))] at hu
  rw [avg_mul, avg_length, mul_comm (2/(q:ℝ))] at hu
  exact hu

end

end TruthMines.Results.RepeatChannel
