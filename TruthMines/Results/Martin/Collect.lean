module

public import TruthMines.Results.Martin.Machines
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! # Passing from partial column computations to a single reduction -/

@[expose] public noncomputable section

open scoped Classical ENNReal NNReal
open Set Filter Topology MeasureTheory
namespace TruthMines.Results.Martin


def collect (l : List (Option Letter)) : Tape :=
  l.foldr (fun v w => Option.casesOn v [] (fun a => a :: w)) []

theorem collect_pr : Primrec collect := by
  let f (z : Option Letter × Tape) : Tape := Option.casesOn z.1 ([] : Tape) (fun a => a :: z.2)
  have hf : Primrec f :=
    Primrec.option_casesOn Primrec.fst (Primrec.const [])
      (Primrec.list_cons.comp₂ Primrec₂.right (Primrec.snd.comp₂ Primrec₂.left))
  exact Primrec.list_foldr Primrec.id (Primrec.const []) (h:=fun _ => f) (hf.comp₂ Primrec₂.right)

theorem collect_get (l : List (Option Letter)) (i : ℕ) (h : i < (collect l).length) :
    l[i]? = some (some (collect l)[i]) := by
  induction l generalizing i with
  | nil => simp [collect] at h
  | cons a l ih =>
    cases a with
    | none => simp [collect] at h
    | some a =>
      have he : collect (some a :: l) = a :: collect l := rfl
      simp only [he,List.length_cons] at h ⊢
      cases i with
      | zero => rfl
      | succ i => exact ih i (by omega)

theorem collect_long (l : List (Option Letter)) (m : ℕ)
    (h : ∀ i < m, ∃ a, l[i]? = some (some a)) : m ≤ (collect l).length := by
  induction m generalizing l with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    obtain ⟨a,ha⟩ := h 0 (Nat.zero_lt_succ _)
    cases l with
    | nil => simp at ha
    | cons b l =>
      have he : b = some a := Option.some.inj ha
      subst b
      change m+1 ≤ (a :: collect l).length
      exact Nat.succ_le_succ (ih l (fun i hi => h (i+1) (Nat.succ_lt_succ hi)))

def Produces {α : Type} (f : ℕ → Option α) (a : α) : Prop :=
  (∀ n, f n = none ∨ f n = some a) ∧ ∀ᶠ n in atTop, f n = some a

def compile (f : Tape → ℕ → Option Letter) (w : Tape) :=
  collect ((List.range w.length).map (f w))

theorem below_of_columns {x y : X} {f : Tape → ℕ → Option Letter}
    (hf : Primrec₂ f) (h : ∀ i, Produces (fun n => f (read x n) i) (col y i)) :
    Below y x := by
  have hp : Primrec (compile f) :=
    collect_pr.comp (Primrec.list_map (Primrec.list_range.comp Primrec.list_length) hf)
  refine ⟨⟨compile f,hp⟩,?_⟩
  constructor
  · intro n
    apply List.ext_getElem (by simp)
    intro i hi _
    rw [read_get]
    have hc := collect_get _ _ hi
    by_cases hn : i < n
    · have hq : f (read x n) i = some ((compile f (read x n))[i]) := by
        simpa [compile,hn] using hc
      have hh := (h i).1 n
      simp only [hq,reduceCtorEq,Option.some.injEq,false_or] at hh
      exact hh
    · simp [hn] at hc
  · apply tendsto_atTop.2
    intro m
    have hh : ∀ᶠ n in atTop, ∀ i : Fin m, f (read x n) i = some (col y i) :=
      eventually_all.mpr fun i => (h i).2
    filter_upwards [eventually_ge_atTop m,hh] with n hn hv
    apply collect_long
    intro i hi
    refine ⟨col y i,?_⟩
    simp [hi.trans_le hn,hv ⟨i,hi⟩]

end TruthMines.Results.Martin
