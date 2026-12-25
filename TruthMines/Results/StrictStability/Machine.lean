module

public import TruthMines.Results.StrictStability.Wall
public import TruthMines.Core.NumberTheory.SingleFold.CounterMachine

/-! Running a finite register machine on the rows. The first n rows
initRun the input. All later rows perform one instruction apiece. -/

@[expose] public noncomputable section

namespace TruthMines.Results.StrictStability.Rows

open TruthMines.Core.NumberTheory.SingleFold

variable {Q J : Type} [DecidableEq Q] [DecidableEq J]

def act (q : Q) (i : Counter.Instr Q J) (bits : J → Bool) : Action Q J :=
  match i with
  | .halt => ⟨q,fun _ => false,fun _ => false⟩
  | .inc j p => ⟨p,fun l => decide (l=j),fun _ => false⟩
  | .test j p₀ p₁ =>
      if bits j then ⟨p₁,fun _ => false,fun l => decide (l=j)⟩
      else ⟨p₀,fun _ => false,fun _ => false⟩

def process (M : Counter.Machine Q J) (input : J → Bool) : Process Q J where
  initial := M.start
  action init q b := if init then ⟨M.start,input,fun _ => false⟩ else act q (M.instr q) b
  live init q := init = false → q ≠ M.halt

def initial (input : J → Bool) (n : ℕ) (j : J) := if input j then n else 0

def config (P : Process Q J) (n r : ℕ) : Counter.Cfg Q J :=
  ⟨(rows P n r).state, val P n r⟩

variable (M : Counter.Machine Q J) (input : J → Bool) (n : ℕ)

omit [DecidableEq Q] in
theorem initRun (r : ℕ) (hr : r ≤ n) :
    config (process M input) n r = ⟨M.start, initial input r⟩ := by
  induction r with
  | zero =>
    unfold config
    congr 1
    funext j
    simp [initial,val_zero]
  | succ r ih =>
    have hv := congrArg Counter.Cfg.value (ih (by omega))
    have step : stepAt (process M input) n r = ⟨M.start,input,fun _ => false⟩ := by
      rw [stepAt_eq]
      simp [process,active,show r<n by omega]
    change Counter.Cfg.mk (stepAt (process M input) n r).dest
      (val (process M input) n (r+1)) = _
    rw [step]
    congr 1
    funext j
    rw [val_step,step,show val (process M input) n r j=initial input r j from congrFun hv j]
    cases he : input j <;> simp [initial,he]

omit [DecidableEq Q] in
theorem running (r : ℕ) (hr : n ≤ r) :
    config (process M input) n (r+1) = Counter.next M (config (process M input) n r) := by
  let P := process M input
  let a := config P n r
  let b := fun j => decide (0 < a.value j)
  have he : stepAt P n r = act a.state (M.instr a.state) b := by
    rw [stepAt_eq]
    change (if active n r then _ else _) = _
    rw [show active n r=false by simp [active,not_lt.mpr hr]]
    rfl
  change Counter.Cfg.mk (stepAt P n r).dest (val P n (r+1)) = Counter.next M a
  have hw : val P n (r+1) = fun j =>
      a.value j - ((stepAt P n r).dec j).toNat + ((stepAt P n r).inc j).toNat :=
    funext (val_step _ _ _)
  rw [hw,he,Counter.next]
  cases M.instr a.state with
  | halt =>
    simp [act]
  | inc j p =>
    simp only [act,Nat.sub_zero,Bool.toNat_false]
    congr 1
    funext l
    by_cases h : l=j <;> simp [h]
  | test j p₀ p₁ =>
    by_cases h : a.value j=0
    · simp [act,b,h]
    · simp only [act,b,show 0<a.value j by omega,decide_true,↓reduceIte,h,
        Bool.toNat_false,Nat.add_zero]
      congr 1
      funext l
      by_cases hl : l=j <;> simp [hl]

omit [DecidableEq Q] in
theorem simulation (r : ℕ) :
    config (process M input) n (n+r) = Counter.run M (initial input n) r := by
  induction r with
  | zero => exact initRun M input n n le_rfl
  | succ r ih =>
    rw [←add_assoc, running M input n _ (by omega),ih,Counter.run_succ]

theorem forever_iff :
    Forever (process M input) n ↔ ¬Counter.Halts M (initial input n) := by
  have hs (r : ℕ) : (rows (process M input) n (n+r)).state =
      (Counter.run M (initial input n) r).state :=
    congrArg Counter.Cfg.state (simulation M input n r)
  constructor
  · intro h
    rintro ⟨r,hr,_⟩
    exact h (n+r) (by simp [active]) ((hs r).trans hr)
  · intro h r hr
    change active n r=false at hr
    have hu : n ≤ r := by simpa [active] using hr
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hu
    change (rows (process M input) n (n+i)).state ≠ M.halt
    rw [hs]
    intro he
    have ex : ∃ t, (Counter.run M (initial input n) t).state = M.halt := ⟨i,he⟩
    exact h ⟨Nat.find ex,Nat.find_spec ex,fun _ => Nat.find_min ex⟩

end TruthMines.Results.StrictStability.Rows
