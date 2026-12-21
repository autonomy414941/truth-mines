import Mathlib.Tactic

/-!
# Carry states for angular sections at three and five

A state records which of the three arguments have already had a nonzero
digit, the two arithmetic carries, and one digit of lookahead per argument.
The terminal digit is read after all active arguments have started.
-/

set_option autoImplicit false
namespace TruthMines.RadoBoundedness.TerminalSection

/-- An absent argument contributes zero; a fresh argument copies the
auxiliary digit until the first nonzero input digit. -/
inductive Flag | absent | fresh | seen
  deriving DecidableEq, Repr

def Flag.advance (f : Flag) (d : ℤ) : Flag :=
  if f = .fresh ∧ d ≠ 0 then .seen else f


/-- Each base has a fixed terminal modulus and one extra input digit
available at every internal step. -/
inductive Base | ternary | quinary deriving DecidableEq

def Base.p : Base → ℤ | .ternary => 3 | .quinary => 5
def Base.q : Base → ℤ | .ternary => 9 | .quinary => 5
def Base.extra : Base → ℕ | .ternary => 2 | .quinary => 1

def digits (m : ℤ) : List ℤ := (List.range m.toNat).map (↑)

theorem in_digits {d m : ℤ} (h₀ : 0≤d) (hm : d<m) : d∈digits m := by
  exact List.mem_map.mpr ⟨d.toNat,List.mem_range.mpr (by omega),by omega⟩

private def firstThree (i : ℤ) : ℤ :=
  (#[0, 2, 1, 0, 2, 1, 0, 2, 2, 0, 2, 2, 0, 2, 2, 0, 0, 0, 0, 1, 2, 0, 2, 2, 0, 2, 1] : Array ℤ)[i.toNat]?.getD 0

private def laterThree (i : ℤ) : ℤ :=
  (#[1, 2, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 1, 0, 0, 0, 1, 0, 2, 2, 2, 1, 0, 0, 2, 2, 0] : Array ℤ)[i.toNat]?.getD 0

private def lastThree (i : ℤ) : ℤ :=
  (#[1, 1, 8, 8, 8, 8, 4, 2, 0] : Array ℤ)[i.toNat]?.getD 0


private def five (last : Bool) (f : Flag) (d next : ℤ) : ℤ :=
  if f=.fresh then
    if d=1 then 4 else if d=2 ∧ next=4 then 2 else 3
  else if last then if d≤1 then 4 else if d≤3 then 3 else 0
  else if d=0 then if next=1 then 2 else 4
  else if d=1 then 4
  else if d=2 then if next=0 then 2 else 3
  else if d=3 then if next=0 ∨ next=2 then 2 else 3
  else if next=0 then 4 else 0

/-- In a fresh fibre, lower auxiliary digits are copied until the first
nonzero input digit. An entirely fresh terminal block copies the auxiliary
residue modulo the full terminal modulus. -/
def output (b : Base) (last : Bool) (f : Flag) (d ext aux : ℤ) : ℤ :=
  if f=.absent then 0
  else if f=.fresh ∧ (last=true ∨ d%b.p=0) then aux
  else
    let m := if last then b.q else b.p
    (match b with
    | .quinary => five last f d ext
    | .ternary => if last then lastThree d else if f=.fresh then firstThree (d+9*ext)
                  else laterThree (d+9*ext)) % m

def options (b : Base) (last : Bool) (f : Flag) (d ext : ℤ) : List ℤ :=
  if f=.fresh ∧ (last=true ∨ d%b.p=0) then digits (if last then b.q else b.p)
  else [output b last f d ext 0]

theorem output_mem (b : Base) (last : Bool) (f : Flag) (d ext a : ℤ)
    (ha : a∈digits (if last then b.q else b.p)) :
    output b last f d ext a ∈ options b last f d ext := by
  unfold options
  split
  · rename_i h
    unfold output
    rw [ite_eq_right (show f≠.absent by rw [h.1]; decide), ite_eq_left h]
    exact ha
  · rename_i h
    cases f <;> simp_all [output]

theorem output_bounds (b : Base) (last : Bool) (f : Flag) (d ext a : ℤ)
    (ha : 0≤a) (ha' : a<(if last then b.q else b.p)) :
    0≤output b last f d ext a ∧ output b last f d ext a < (if last then b.q else b.p) := by
  have pos : 0 < (if last then b.q else b.p) := by cases b <;> cases last <;> decide
  unfold output
  split
  · exact ⟨le_rfl,pos⟩
  split
  · exact ⟨ha,ha'⟩
  · exact ⟨Int.emod_nonneg _ pos.ne', Int.emod_lt_of_pos _ pos⟩

structure Layer where
  a : Flag
  b : Flag
  c : Flag
  k : ℤ
  h : ℤ
  deriving DecidableEq

structure LowDigits where
  x : ℤ
  y : ℤ
  z : ℤ
  deriving DecidableEq

abbrev Groups := List (Layer × List LowDigits)

private def threeGroups : Groups := [
  (⟨.absent, .fresh, .fresh, 0, 0⟩, [⟨0,0,0⟩, ⟨0,1,1⟩, ⟨0,2,2⟩, ⟨0,3,3⟩, ⟨0,4,4⟩, ⟨0,5,5⟩, ⟨0,6,6⟩, ⟨0,7,7⟩, ⟨0,8,8⟩]),
  (⟨.fresh, .absent, .fresh, 0, 1⟩, [⟨0,0,0⟩]),
  (⟨.fresh, .absent, .fresh, 1, 1⟩, [⟨1,0,8⟩, ⟨2,0,7⟩, ⟨3,0,6⟩, ⟨4,0,5⟩, ⟨5,0,4⟩, ⟨6,0,3⟩, ⟨7,0,2⟩, ⟨8,0,1⟩]),
  (⟨.fresh, .fresh, .fresh, 0, 0⟩, [⟨0,0,0⟩, ⟨0,1,1⟩, ⟨0,2,2⟩, ⟨0,3,3⟩, ⟨0,4,4⟩, ⟨0,5,5⟩, ⟨0,6,6⟩, ⟨0,7,7⟩, ⟨0,8,8⟩, ⟨1,1,0⟩, ⟨1,2,1⟩, ⟨1,3,2⟩, ⟨1,4,3⟩, ⟨1,5,4⟩, ⟨1,6,5⟩, ⟨1,7,6⟩, ⟨1,8,7⟩, ⟨2,2,0⟩, ⟨2,3,1⟩, ⟨2,4,2⟩, ⟨2,5,3⟩, ⟨2,6,4⟩, ⟨2,7,5⟩, ⟨2,8,6⟩, ⟨3,3,0⟩, ⟨3,4,1⟩, ⟨3,5,2⟩, ⟨3,6,3⟩, ⟨3,7,4⟩, ⟨3,8,5⟩, ⟨4,4,0⟩, ⟨4,5,1⟩, ⟨4,6,2⟩, ⟨4,7,3⟩, ⟨4,8,4⟩, ⟨5,5,0⟩, ⟨5,6,1⟩, ⟨5,7,2⟩, ⟨5,8,3⟩, ⟨6,6,0⟩, ⟨6,7,1⟩, ⟨6,8,2⟩, ⟨7,7,0⟩, ⟨7,8,1⟩, ⟨8,8,0⟩]),
  (⟨.fresh, .fresh, .fresh, 0, 1⟩, [⟨0,0,0⟩, ⟨0,1,1⟩, ⟨0,2,2⟩, ⟨0,3,3⟩, ⟨0,4,4⟩, ⟨0,5,5⟩, ⟨0,6,6⟩, ⟨0,7,7⟩, ⟨0,8,8⟩, ⟨1,1,0⟩, ⟨1,2,1⟩, ⟨1,3,2⟩, ⟨1,4,3⟩, ⟨1,5,4⟩, ⟨1,6,5⟩, ⟨1,7,6⟩, ⟨1,8,7⟩, ⟨2,2,0⟩, ⟨2,3,1⟩, ⟨2,4,2⟩, ⟨2,5,3⟩, ⟨2,6,4⟩, ⟨2,7,5⟩, ⟨2,8,6⟩, ⟨3,3,0⟩, ⟨3,4,1⟩, ⟨3,5,2⟩, ⟨3,6,3⟩, ⟨3,7,4⟩, ⟨3,8,5⟩, ⟨4,4,0⟩, ⟨4,5,1⟩, ⟨4,6,2⟩, ⟨4,7,3⟩, ⟨4,8,4⟩, ⟨5,5,0⟩, ⟨5,6,1⟩, ⟨5,7,2⟩, ⟨5,8,3⟩, ⟨6,6,0⟩, ⟨6,7,1⟩, ⟨6,8,2⟩, ⟨7,7,0⟩, ⟨7,8,1⟩, ⟨8,8,0⟩]),
  (⟨.fresh, .fresh, .fresh, 1, 0⟩, [⟨1,0,8⟩, ⟨2,0,7⟩, ⟨2,1,8⟩, ⟨3,0,6⟩, ⟨3,1,7⟩, ⟨3,2,8⟩, ⟨4,0,5⟩, ⟨4,1,6⟩, ⟨4,2,7⟩, ⟨4,3,8⟩, ⟨5,0,4⟩, ⟨5,1,5⟩, ⟨5,2,6⟩, ⟨5,3,7⟩, ⟨5,4,8⟩, ⟨6,0,3⟩, ⟨6,1,4⟩, ⟨6,2,5⟩, ⟨6,3,6⟩, ⟨6,4,7⟩, ⟨6,5,8⟩, ⟨7,0,2⟩, ⟨7,1,3⟩, ⟨7,2,4⟩, ⟨7,3,5⟩, ⟨7,4,6⟩, ⟨7,5,7⟩, ⟨7,6,8⟩, ⟨8,0,1⟩, ⟨8,1,2⟩, ⟨8,2,3⟩, ⟨8,3,4⟩, ⟨8,4,5⟩, ⟨8,5,6⟩, ⟨8,6,7⟩, ⟨8,7,8⟩]),
  (⟨.fresh, .fresh, .fresh, 1, 1⟩, [⟨1,0,8⟩, ⟨2,0,7⟩, ⟨2,1,8⟩, ⟨3,0,6⟩, ⟨3,1,7⟩, ⟨3,2,8⟩, ⟨4,0,5⟩, ⟨4,1,6⟩, ⟨4,2,7⟩, ⟨4,3,8⟩, ⟨5,0,4⟩, ⟨5,1,5⟩, ⟨5,2,6⟩, ⟨5,3,7⟩, ⟨5,4,8⟩, ⟨6,0,3⟩, ⟨6,1,4⟩, ⟨6,2,5⟩, ⟨6,3,6⟩, ⟨6,4,7⟩, ⟨6,5,8⟩, ⟨7,0,2⟩, ⟨7,1,3⟩, ⟨7,2,4⟩, ⟨7,3,5⟩, ⟨7,4,6⟩, ⟨7,5,7⟩, ⟨7,6,8⟩, ⟨8,0,1⟩, ⟨8,1,2⟩, ⟨8,2,3⟩, ⟨8,3,4⟩, ⟨8,4,5⟩, ⟨8,5,6⟩, ⟨8,6,7⟩, ⟨8,7,8⟩]),
  (⟨.fresh, .seen, .seen, 0, 0⟩, [⟨1,1,0⟩, ⟨1,2,1⟩, ⟨1,3,2⟩, ⟨1,6,5⟩, ⟨1,7,6⟩, ⟨1,8,7⟩, ⟨2,2,0⟩, ⟨2,3,1⟩, ⟨2,6,4⟩, ⟨2,7,5⟩, ⟨2,8,6⟩, ⟨3,3,0⟩, ⟨3,8,5⟩, ⟨4,4,0⟩, ⟨4,6,2⟩, ⟨4,8,4⟩, ⟨5,6,1⟩, ⟨5,8,3⟩, ⟨6,6,0⟩, ⟨7,7,0⟩, ⟨7,8,1⟩, ⟨8,8,0⟩]),
  (⟨.fresh, .seen, .seen, 0, 1⟩, [⟨0,0,0⟩, ⟨0,1,1⟩, ⟨0,2,2⟩, ⟨0,3,3⟩, ⟨0,4,4⟩, ⟨0,5,5⟩, ⟨0,6,6⟩, ⟨0,7,7⟩, ⟨0,8,8⟩, ⟨1,1,0⟩, ⟨1,2,1⟩, ⟨1,3,2⟩, ⟨1,4,3⟩, ⟨1,5,4⟩, ⟨1,6,5⟩, ⟨1,7,6⟩, ⟨1,8,7⟩, ⟨2,2,0⟩, ⟨2,3,1⟩, ⟨2,4,2⟩, ⟨2,5,3⟩, ⟨2,6,4⟩, ⟨2,7,5⟩, ⟨2,8,6⟩, ⟨3,3,0⟩, ⟨3,4,1⟩, ⟨3,5,2⟩, ⟨3,6,3⟩, ⟨3,7,4⟩, ⟨3,8,5⟩, ⟨4,4,0⟩, ⟨4,5,1⟩, ⟨4,6,2⟩, ⟨4,7,3⟩, ⟨4,8,4⟩, ⟨5,5,0⟩, ⟨5,6,1⟩, ⟨5,7,2⟩, ⟨5,8,3⟩, ⟨6,6,0⟩, ⟨6,7,1⟩, ⟨6,8,2⟩, ⟨7,7,0⟩, ⟨7,8,1⟩, ⟨8,8,0⟩]),
  (⟨.fresh, .seen, .seen, 0, 2⟩, [⟨1,1,0⟩, ⟨1,4,3⟩, ⟨1,5,4⟩, ⟨1,7,6⟩, ⟨1,8,7⟩, ⟨2,4,2⟩, ⟨2,5,3⟩, ⟨2,7,5⟩, ⟨2,8,6⟩, ⟨3,4,1⟩, ⟨3,5,2⟩, ⟨4,4,0⟩, ⟨4,5,1⟩, ⟨4,7,3⟩, ⟨4,8,4⟩, ⟨5,5,0⟩, ⟨5,7,2⟩, ⟨5,8,3⟩, ⟨6,7,1⟩, ⟨6,8,2⟩, ⟨7,7,0⟩, ⟨7,8,1⟩, ⟨8,8,0⟩]),
  (⟨.fresh, .seen, .seen, 1, 0⟩, [⟨2,0,7⟩, ⟨3,0,6⟩, ⟨4,0,5⟩, ⟨4,1,6⟩, ⟨4,2,7⟩, ⟨4,3,8⟩, ⟨5,0,4⟩, ⟨5,1,5⟩, ⟨5,2,6⟩, ⟨5,3,7⟩, ⟨6,2,5⟩, ⟨6,3,6⟩, ⟨7,2,4⟩, ⟨7,3,5⟩, ⟨7,4,6⟩, ⟨7,6,8⟩, ⟨8,2,3⟩, ⟨8,3,4⟩, ⟨8,4,5⟩, ⟨8,6,7⟩]),
  (⟨.fresh, .seen, .seen, 1, 1⟩, [⟨1,0,8⟩, ⟨2,0,7⟩, ⟨2,1,8⟩, ⟨3,0,6⟩, ⟨3,1,7⟩, ⟨3,2,8⟩, ⟨4,0,5⟩, ⟨4,1,6⟩, ⟨4,2,7⟩, ⟨4,3,8⟩, ⟨5,0,4⟩, ⟨5,1,5⟩, ⟨5,2,6⟩, ⟨5,3,7⟩, ⟨5,4,8⟩, ⟨6,0,3⟩, ⟨6,1,4⟩, ⟨6,2,5⟩, ⟨6,3,6⟩, ⟨6,4,7⟩, ⟨6,5,8⟩, ⟨7,0,2⟩, ⟨7,1,3⟩, ⟨7,2,4⟩, ⟨7,3,5⟩, ⟨7,4,6⟩, ⟨7,5,7⟩, ⟨7,6,8⟩, ⟨8,0,1⟩, ⟨8,1,2⟩, ⟨8,2,3⟩, ⟨8,3,4⟩, ⟨8,4,5⟩, ⟨8,5,6⟩, ⟨8,6,7⟩, ⟨8,7,8⟩]),
  (⟨.fresh, .seen, .seen, 1, 2⟩, [⟨2,0,7⟩, ⟨3,0,6⟩, ⟨3,1,7⟩, ⟨4,1,6⟩, ⟨5,0,4⟩, ⟨5,2,6⟩, ⟨5,4,8⟩, ⟨6,0,3⟩, ⟨6,1,4⟩, ⟨6,5,8⟩, ⟨7,0,2⟩, ⟨7,1,3⟩, ⟨7,4,6⟩, ⟨7,5,7⟩, ⟨8,0,1⟩, ⟨8,1,2⟩, ⟨8,2,3⟩, ⟨8,4,5⟩, ⟨8,5,6⟩, ⟨8,7,8⟩]),
  (⟨.seen, .absent, .seen, 1, 1⟩, [⟨1,0,7⟩, ⟨3,0,5⟩, ⟨5,0,3⟩, ⟨7,0,1⟩]),
  (⟨.seen, .fresh, .seen, 0, 0⟩, [⟨0,1,0⟩, ⟨0,2,1⟩, ⟨0,5,4⟩, ⟨0,6,5⟩, ⟨0,7,6⟩, ⟨0,8,7⟩, ⟨1,2,0⟩, ⟨1,3,1⟩, ⟨1,6,4⟩, ⟨1,7,5⟩, ⟨1,8,6⟩, ⟨2,7,4⟩, ⟨2,8,5⟩, ⟨3,8,4⟩, ⟨4,5,0⟩, ⟨4,6,1⟩, ⟨4,7,2⟩, ⟨4,8,3⟩, ⟨5,6,0⟩, ⟨5,7,1⟩, ⟨5,8,2⟩, ⟨6,7,0⟩, ⟨6,8,1⟩, ⟨7,8,0⟩]),
  (⟨.seen, .fresh, .seen, 0, 1⟩, [⟨0,1,0⟩, ⟨0,2,1⟩, ⟨0,3,2⟩, ⟨0,4,3⟩, ⟨0,5,4⟩, ⟨0,6,5⟩, ⟨0,7,6⟩, ⟨0,8,7⟩, ⟨1,2,0⟩, ⟨1,3,1⟩, ⟨1,4,2⟩, ⟨1,5,3⟩, ⟨1,6,4⟩, ⟨1,7,5⟩, ⟨1,8,6⟩, ⟨2,3,0⟩, ⟨2,4,1⟩, ⟨2,5,2⟩, ⟨2,6,3⟩, ⟨2,7,4⟩, ⟨2,8,5⟩, ⟨3,4,0⟩, ⟨3,5,1⟩, ⟨3,6,2⟩, ⟨3,7,3⟩, ⟨3,8,4⟩, ⟨4,5,0⟩, ⟨4,6,1⟩, ⟨4,7,2⟩, ⟨4,8,3⟩, ⟨5,6,0⟩, ⟨5,7,1⟩, ⟨5,8,2⟩, ⟨6,7,0⟩, ⟨6,8,1⟩, ⟨7,8,0⟩]),
  (⟨.seen, .fresh, .seen, 1, 0⟩, [⟨0,0,8⟩, ⟨1,0,7⟩, ⟨1,1,8⟩, ⟨2,1,7⟩, ⟨2,2,8⟩, ⟨3,0,5⟩, ⟨3,2,7⟩, ⟨3,3,8⟩, ⟨4,0,4⟩, ⟨4,1,5⟩, ⟨4,2,6⟩, ⟨4,3,7⟩, ⟨4,4,8⟩, ⟨5,0,3⟩, ⟨5,1,4⟩, ⟨5,2,5⟩, ⟨5,3,6⟩, ⟨5,4,7⟩, ⟨5,5,8⟩, ⟨6,2,4⟩, ⟨6,3,5⟩, ⟨6,5,7⟩, ⟨6,6,8⟩, ⟨7,0,1⟩, ⟨7,1,2⟩, ⟨7,2,3⟩, ⟨7,3,4⟩, ⟨7,4,5⟩, ⟨7,5,6⟩, ⟨7,6,7⟩, ⟨7,7,8⟩, ⟨8,0,0⟩, ⟨8,1,1⟩, ⟨8,2,2⟩, ⟨8,3,3⟩, ⟨8,4,4⟩, ⟨8,5,5⟩, ⟨8,6,6⟩, ⟨8,7,7⟩, ⟨8,8,8⟩]),
  (⟨.seen, .fresh, .seen, 1, 1⟩, [⟨0,0,8⟩, ⟨1,0,7⟩, ⟨1,1,8⟩, ⟨2,0,6⟩, ⟨2,1,7⟩, ⟨2,2,8⟩, ⟨3,0,5⟩, ⟨3,1,6⟩, ⟨3,2,7⟩, ⟨3,3,8⟩, ⟨4,0,4⟩, ⟨4,1,5⟩, ⟨4,2,6⟩, ⟨4,3,7⟩, ⟨4,4,8⟩, ⟨5,0,3⟩, ⟨5,1,4⟩, ⟨5,2,5⟩, ⟨5,3,6⟩, ⟨5,4,7⟩, ⟨5,5,8⟩, ⟨6,0,2⟩, ⟨6,1,3⟩, ⟨6,2,4⟩, ⟨6,3,5⟩, ⟨6,4,6⟩, ⟨6,5,7⟩, ⟨6,6,8⟩, ⟨7,0,1⟩, ⟨7,1,2⟩, ⟨7,2,3⟩, ⟨7,3,4⟩, ⟨7,4,5⟩, ⟨7,5,6⟩, ⟨7,6,7⟩, ⟨7,7,8⟩, ⟨8,0,0⟩, ⟨8,1,1⟩, ⟨8,2,2⟩, ⟨8,3,3⟩, ⟨8,4,4⟩, ⟨8,5,5⟩, ⟨8,6,6⟩, ⟨8,7,7⟩, ⟨8,8,8⟩]),
  (⟨.seen, .seen, .fresh, 0, 0⟩, [⟨0,1,1⟩, ⟨0,2,2⟩, ⟨0,3,3⟩, ⟨0,4,4⟩, ⟨0,6,6⟩, ⟨0,7,7⟩, ⟨0,8,8⟩, ⟨1,2,1⟩, ⟨1,3,2⟩, ⟨1,6,5⟩, ⟨1,8,7⟩, ⟨2,3,1⟩, ⟨2,6,4⟩, ⟨3,8,5⟩, ⟨4,6,2⟩, ⟨4,8,4⟩, ⟨5,6,1⟩, ⟨5,7,2⟩, ⟨5,8,3⟩, ⟨6,7,1⟩, ⟨6,8,2⟩, ⟨7,8,1⟩]),
  (⟨.seen, .seen, .fresh, 0, 1⟩, [⟨0,0,0⟩, ⟨0,1,1⟩, ⟨0,2,2⟩, ⟨0,3,3⟩, ⟨0,4,4⟩, ⟨0,5,5⟩, ⟨0,6,6⟩, ⟨0,7,7⟩, ⟨0,8,8⟩, ⟨1,1,0⟩, ⟨1,2,1⟩, ⟨1,3,2⟩, ⟨1,4,3⟩, ⟨1,5,4⟩, ⟨1,6,5⟩, ⟨1,7,6⟩, ⟨1,8,7⟩, ⟨2,2,0⟩, ⟨2,3,1⟩, ⟨2,4,2⟩, ⟨2,5,3⟩, ⟨2,6,4⟩, ⟨2,7,5⟩, ⟨2,8,6⟩, ⟨3,3,0⟩, ⟨3,4,1⟩, ⟨3,5,2⟩, ⟨3,6,3⟩, ⟨3,7,4⟩, ⟨3,8,5⟩, ⟨4,4,0⟩, ⟨4,5,1⟩, ⟨4,6,2⟩, ⟨4,7,3⟩, ⟨4,8,4⟩, ⟨5,5,0⟩, ⟨5,6,1⟩, ⟨5,7,2⟩, ⟨5,8,3⟩, ⟨6,6,0⟩, ⟨6,7,1⟩, ⟨6,8,2⟩, ⟨7,7,0⟩, ⟨7,8,1⟩, ⟨8,8,0⟩]),
  (⟨.seen, .seen, .fresh, 0, 2⟩, [⟨0,1,1⟩, ⟨0,4,4⟩, ⟨0,5,5⟩, ⟨0,7,7⟩, ⟨0,8,8⟩, ⟨1,4,3⟩, ⟨1,5,4⟩, ⟨1,7,6⟩, ⟨1,8,7⟩, ⟨2,4,2⟩, ⟨2,5,3⟩, ⟨2,7,5⟩, ⟨2,8,6⟩, ⟨3,4,1⟩, ⟨3,5,2⟩, ⟨3,7,4⟩, ⟨3,8,5⟩, ⟨4,5,1⟩, ⟨4,8,4⟩, ⟨5,7,2⟩, ⟨6,7,1⟩, ⟨6,8,2⟩, ⟨7,8,1⟩]),
  (⟨.seen, .seen, .fresh, 1, 0⟩, [⟨3,2,8⟩, ⟨4,0,5⟩, ⟨4,2,7⟩, ⟨4,3,8⟩, ⟨5,0,4⟩, ⟨5,1,5⟩, ⟨5,2,6⟩, ⟨5,3,7⟩, ⟨5,4,8⟩, ⟨6,0,3⟩, ⟨6,1,4⟩, ⟨6,2,5⟩, ⟨6,3,6⟩, ⟨6,4,7⟩, ⟨7,0,2⟩, ⟨7,2,4⟩, ⟨7,3,5⟩, ⟨7,6,8⟩, ⟨8,3,4⟩, ⟨8,6,7⟩]),
  (⟨.seen, .seen, .fresh, 1, 1⟩, [⟨1,0,8⟩, ⟨2,0,7⟩, ⟨2,1,8⟩, ⟨3,0,6⟩, ⟨3,1,7⟩, ⟨3,2,8⟩, ⟨4,0,5⟩, ⟨4,1,6⟩, ⟨4,2,7⟩, ⟨4,3,8⟩, ⟨5,0,4⟩, ⟨5,1,5⟩, ⟨5,2,6⟩, ⟨5,3,7⟩, ⟨5,4,8⟩, ⟨6,0,3⟩, ⟨6,1,4⟩, ⟨6,2,5⟩, ⟨6,3,6⟩, ⟨6,4,7⟩, ⟨6,5,8⟩, ⟨7,0,2⟩, ⟨7,1,3⟩, ⟨7,2,4⟩, ⟨7,3,5⟩, ⟨7,4,6⟩, ⟨7,5,7⟩, ⟨7,6,8⟩, ⟨8,0,1⟩, ⟨8,1,2⟩, ⟨8,2,3⟩, ⟨8,3,4⟩, ⟨8,4,5⟩, ⟨8,5,6⟩, ⟨8,6,7⟩, ⟨8,7,8⟩]),
  (⟨.seen, .seen, .fresh, 1, 2⟩, [⟨1,0,8⟩, ⟨2,0,7⟩, ⟨2,1,8⟩, ⟨3,0,6⟩, ⟨3,1,7⟩, ⟨3,2,8⟩, ⟨4,0,5⟩, ⟨4,1,6⟩, ⟨5,4,8⟩, ⟨6,0,3⟩, ⟨6,1,4⟩, ⟨6,2,5⟩, ⟨6,4,7⟩, ⟨6,5,8⟩, ⟨7,0,2⟩, ⟨7,1,3⟩, ⟨7,5,7⟩, ⟨8,4,5⟩, ⟨8,5,6⟩, ⟨8,7,8⟩]),
  (⟨.seen, .seen, .seen, 0, 0⟩, [⟨0,2,1⟩, ⟨0,6,5⟩, ⟨0,7,6⟩, ⟨0,8,7⟩, ⟨1,2,0⟩, ⟨1,3,1⟩, ⟨1,6,4⟩, ⟨1,6,5⟩, ⟨1,7,5⟩, ⟨1,8,6⟩, ⟨2,8,5⟩, ⟨3,8,4⟩, ⟨4,6,1⟩, ⟨4,8,3⟩, ⟨5,6,0⟩, ⟨5,6,1⟩, ⟨5,7,1⟩, ⟨5,8,2⟩, ⟨6,7,0⟩, ⟨6,8,1⟩, ⟨7,8,0⟩]),
  (⟨.seen, .seen, .seen, 0, 1⟩, [⟨0,0,0⟩, ⟨0,1,0⟩, ⟨0,1,1⟩, ⟨0,2,1⟩, ⟨0,2,2⟩, ⟨0,3,2⟩, ⟨0,3,3⟩, ⟨0,4,3⟩, ⟨0,5,4⟩, ⟨0,5,5⟩, ⟨0,6,5⟩, ⟨0,6,6⟩, ⟨0,7,6⟩, ⟨0,8,7⟩, ⟨0,8,8⟩, ⟨1,1,0⟩, ⟨1,2,0⟩, ⟨1,2,1⟩, ⟨1,3,1⟩, ⟨1,3,2⟩, ⟨1,4,2⟩, ⟨1,4,3⟩, ⟨1,5,3⟩, ⟨1,5,4⟩, ⟨1,6,4⟩, ⟨1,6,5⟩, ⟨1,7,5⟩, ⟨1,7,6⟩, ⟨1,8,6⟩, ⟨1,8,7⟩, ⟨2,2,0⟩, ⟨2,3,0⟩, ⟨2,3,1⟩, ⟨2,4,1⟩, ⟨2,6,3⟩, ⟨2,6,4⟩, ⟨2,7,4⟩, ⟨2,7,5⟩, ⟨2,8,5⟩, ⟨2,8,6⟩, ⟨3,3,0⟩, ⟨3,4,0⟩, ⟨3,4,1⟩, ⟨3,5,1⟩, ⟨3,6,2⟩, ⟨3,6,3⟩, ⟨3,7,3⟩, ⟨3,7,4⟩, ⟨3,8,4⟩, ⟨3,8,5⟩, ⟨4,5,0⟩, ⟨4,5,1⟩, ⟨4,6,1⟩, ⟨4,6,2⟩, ⟨4,7,2⟩, ⟨4,7,3⟩, ⟨4,8,3⟩, ⟨4,8,4⟩, ⟨5,5,0⟩, ⟨5,6,0⟩, ⟨5,6,1⟩, ⟨5,7,1⟩, ⟨5,7,2⟩, ⟨5,8,2⟩, ⟨5,8,3⟩, ⟨6,6,0⟩, ⟨6,7,0⟩, ⟨6,7,1⟩, ⟨6,8,1⟩, ⟨6,8,2⟩, ⟨7,8,0⟩, ⟨7,8,1⟩, ⟨8,8,0⟩]),
  (⟨.seen, .seen, .seen, 0, 2⟩, [⟨0,0,0⟩, ⟨0,1,1⟩, ⟨0,2,2⟩, ⟨0,4,3⟩, ⟨0,4,4⟩, ⟨0,5,5⟩, ⟨0,7,6⟩, ⟨0,7,7⟩, ⟨0,8,8⟩, ⟨1,1,0⟩, ⟨1,4,2⟩, ⟨1,4,3⟩, ⟨1,5,3⟩, ⟨1,5,4⟩, ⟨1,7,6⟩, ⟨1,8,6⟩, ⟨1,8,7⟩, ⟨2,2,0⟩, ⟨2,4,1⟩, ⟨2,4,2⟩, ⟨2,5,2⟩, ⟨2,5,3⟩, ⟨2,6,4⟩, ⟨2,7,4⟩, ⟨2,7,5⟩, ⟨2,8,6⟩, ⟨3,4,0⟩, ⟨3,4,1⟩, ⟨3,5,1⟩, ⟨3,5,2⟩, ⟨3,6,3⟩, ⟨3,7,3⟩, ⟨3,7,4⟩, ⟨3,8,5⟩, ⟨4,4,0⟩, ⟨4,5,1⟩, ⟨4,6,2⟩, ⟨4,7,2⟩, ⟨4,7,3⟩, ⟨4,8,4⟩, ⟨5,5,0⟩, ⟨5,7,2⟩, ⟨5,8,3⟩, ⟨6,7,0⟩, ⟨6,7,1⟩, ⟨6,8,1⟩, ⟨6,8,2⟩, ⟨7,7,0⟩, ⟨7,8,1⟩, ⟨8,8,0⟩]),
  (⟨.seen, .seen, .seen, 1, 0⟩, [⟨1,0,7⟩, ⟨1,1,8⟩, ⟨2,2,8⟩, ⟨3,2,7⟩, ⟨4,0,4⟩, ⟨4,0,5⟩, ⟨4,1,5⟩, ⟨4,2,6⟩, ⟨4,3,7⟩, ⟨4,4,8⟩, ⟨5,0,4⟩, ⟨5,1,4⟩, ⟨5,1,5⟩, ⟨5,2,5⟩, ⟨5,2,6⟩, ⟨5,3,6⟩, ⟨5,3,7⟩, ⟨5,4,7⟩, ⟨5,5,8⟩, ⟨6,2,4⟩, ⟨6,2,5⟩, ⟨6,3,5⟩, ⟨6,6,8⟩, ⟨7,0,1⟩, ⟨7,2,3⟩, ⟨7,3,4⟩, ⟨7,3,5⟩, ⟨7,4,5⟩, ⟨7,6,7⟩, ⟨7,7,8⟩, ⟨8,1,1⟩, ⟨8,2,2⟩, ⟨8,4,4⟩, ⟨8,5,5⟩, ⟨8,6,6⟩, ⟨8,7,7⟩, ⟨8,8,8⟩]),
  (⟨.seen, .seen, .seen, 1, 1⟩, [⟨0,0,8⟩, ⟨1,0,7⟩, ⟨1,0,8⟩, ⟨1,1,8⟩, ⟨2,0,6⟩, ⟨2,0,7⟩, ⟨2,1,7⟩, ⟨2,2,8⟩, ⟨3,0,5⟩, ⟨3,0,6⟩, ⟨3,1,6⟩, ⟨3,1,7⟩, ⟨3,2,7⟩, ⟨3,2,8⟩, ⟨3,3,8⟩, ⟨4,0,4⟩, ⟨4,0,5⟩, ⟨4,1,5⟩, ⟨4,1,6⟩, ⟨4,2,6⟩, ⟨4,2,7⟩, ⟨4,3,7⟩, ⟨4,3,8⟩, ⟨4,4,8⟩, ⟨5,0,3⟩, ⟨5,0,4⟩, ⟨5,1,4⟩, ⟨5,1,5⟩, ⟨5,2,6⟩, ⟨5,3,6⟩, ⟨5,3,7⟩, ⟨5,4,7⟩, ⟨5,4,8⟩, ⟨5,5,8⟩, ⟨6,0,2⟩, ⟨6,0,3⟩, ⟨6,1,3⟩, ⟨6,1,4⟩, ⟨6,2,4⟩, ⟨6,2,5⟩, ⟨6,3,5⟩, ⟨6,3,6⟩, ⟨6,4,6⟩, ⟨6,4,7⟩, ⟨6,5,7⟩, ⟨6,5,8⟩, ⟨6,6,8⟩, ⟨7,0,1⟩, ⟨7,0,2⟩, ⟨7,1,2⟩, ⟨7,1,3⟩, ⟨7,2,3⟩, ⟨7,2,4⟩, ⟨7,3,4⟩, ⟨7,3,5⟩, ⟨7,4,5⟩, ⟨7,4,6⟩, ⟨7,5,6⟩, ⟨7,5,7⟩, ⟨7,6,8⟩, ⟨7,7,8⟩, ⟨8,0,0⟩, ⟨8,0,1⟩, ⟨8,1,1⟩, ⟨8,2,2⟩, ⟨8,2,3⟩, ⟨8,3,3⟩, ⟨8,3,4⟩, ⟨8,4,4⟩, ⟨8,4,5⟩, ⟨8,5,5⟩, ⟨8,5,6⟩, ⟨8,6,6⟩, ⟨8,6,7⟩, ⟨8,7,7⟩]),
  (⟨.seen, .seen, .seen, 1, 2⟩, [⟨1,0,8⟩, ⟨2,0,6⟩, ⟨2,0,7⟩, ⟨2,1,7⟩, ⟨2,1,8⟩, ⟨3,0,6⟩, ⟨3,1,6⟩, ⟨3,1,7⟩, ⟨3,2,8⟩, ⟨4,0,5⟩, ⟨4,1,6⟩, ⟨4,3,8⟩, ⟨5,0,4⟩, ⟨5,4,8⟩, ⟨6,0,2⟩, ⟨6,0,3⟩, ⟨6,1,3⟩, ⟨6,1,4⟩, ⟨6,3,6⟩, ⟨6,4,6⟩, ⟨6,4,7⟩, ⟨6,5,7⟩, ⟨6,5,8⟩, ⟨7,0,2⟩, ⟨7,1,2⟩, ⟨7,1,3⟩, ⟨7,4,6⟩, ⟨7,5,6⟩, ⟨7,5,7⟩, ⟨7,6,8⟩, ⟨8,0,1⟩, ⟨8,1,2⟩, ⟨8,2,3⟩, ⟨8,3,4⟩, ⟨8,4,5⟩, ⟨8,5,6⟩, ⟨8,6,7⟩, ⟨8,7,8⟩])]

private def fiveGroups : Groups := [
  (⟨.absent, .fresh, .fresh, 0, 0⟩, [⟨0,0,0⟩, ⟨0,1,1⟩, ⟨0,2,2⟩, ⟨0,3,3⟩, ⟨0,4,4⟩]),
  (⟨.fresh, .absent, .fresh, 0, 1⟩, [⟨0,0,0⟩]),
  (⟨.fresh, .absent, .fresh, 1, 1⟩, [⟨1,0,4⟩, ⟨2,0,3⟩, ⟨3,0,2⟩, ⟨4,0,1⟩]),
  (⟨.fresh, .fresh, .fresh, 0, 0⟩, [⟨0,0,0⟩, ⟨0,1,1⟩, ⟨0,2,2⟩, ⟨0,3,3⟩, ⟨0,4,4⟩, ⟨1,1,0⟩, ⟨1,2,1⟩, ⟨1,3,2⟩, ⟨1,4,3⟩, ⟨2,2,0⟩, ⟨2,3,1⟩, ⟨2,4,2⟩, ⟨3,3,0⟩, ⟨3,4,1⟩, ⟨4,4,0⟩]),
  (⟨.fresh, .fresh, .fresh, 0, 1⟩, [⟨0,0,0⟩, ⟨0,1,1⟩, ⟨0,2,2⟩, ⟨0,3,3⟩, ⟨0,4,4⟩, ⟨1,1,0⟩, ⟨1,2,1⟩, ⟨1,3,2⟩, ⟨1,4,3⟩, ⟨2,2,0⟩, ⟨2,3,1⟩, ⟨2,4,2⟩, ⟨3,3,0⟩, ⟨3,4,1⟩, ⟨4,4,0⟩]),
  (⟨.fresh, .fresh, .fresh, 1, 0⟩, [⟨1,0,4⟩, ⟨2,0,3⟩, ⟨2,1,4⟩, ⟨3,0,2⟩, ⟨3,1,3⟩, ⟨3,2,4⟩, ⟨4,0,1⟩, ⟨4,1,2⟩, ⟨4,2,3⟩, ⟨4,3,4⟩]),
  (⟨.fresh, .fresh, .fresh, 1, 1⟩, [⟨1,0,4⟩, ⟨2,0,3⟩, ⟨2,1,4⟩, ⟨3,0,2⟩, ⟨3,1,3⟩, ⟨3,2,4⟩, ⟨4,0,1⟩, ⟨4,1,2⟩, ⟨4,2,3⟩, ⟨4,3,4⟩]),
  (⟨.fresh, .seen, .seen, 0, 0⟩, [⟨1,2,1⟩, ⟨2,3,1⟩, ⟨3,4,1⟩]),
  (⟨.fresh, .seen, .seen, 0, 1⟩, [⟨0,0,0⟩, ⟨0,1,1⟩, ⟨0,2,2⟩, ⟨0,3,3⟩, ⟨0,4,4⟩, ⟨1,1,0⟩, ⟨1,2,1⟩, ⟨1,3,2⟩, ⟨1,4,3⟩, ⟨2,2,0⟩, ⟨2,3,1⟩, ⟨2,4,2⟩, ⟨3,3,0⟩, ⟨3,4,1⟩, ⟨4,4,0⟩]),
  (⟨.fresh, .seen, .seen, 0, 2⟩, [⟨1,1,0⟩, ⟨2,2,0⟩, ⟨3,3,0⟩, ⟨4,4,0⟩]),
  (⟨.fresh, .seen, .seen, 1, 0⟩, [⟨4,0,1⟩]),
  (⟨.fresh, .seen, .seen, 1, 1⟩, [⟨1,0,4⟩, ⟨2,0,3⟩, ⟨2,1,4⟩, ⟨3,0,2⟩, ⟨3,1,3⟩, ⟨3,2,4⟩, ⟨4,0,1⟩, ⟨4,1,2⟩, ⟨4,2,3⟩, ⟨4,3,4⟩]),
  (⟨.seen, .fresh, .seen, 0, 0⟩, [⟨1,3,1⟩, ⟨1,4,2⟩, ⟨2,4,1⟩]),
  (⟨.seen, .fresh, .seen, 0, 1⟩, [⟨0,1,0⟩, ⟨0,2,1⟩, ⟨0,3,2⟩, ⟨0,4,3⟩, ⟨1,2,0⟩, ⟨1,3,1⟩, ⟨1,4,2⟩, ⟨2,3,0⟩, ⟨2,4,1⟩, ⟨3,4,0⟩]),
  (⟨.seen, .fresh, .seen, 1, 0⟩, [⟨1,0,3⟩, ⟨1,1,4⟩, ⟨3,0,1⟩, ⟨4,1,1⟩]),
  (⟨.seen, .fresh, .seen, 1, 1⟩, [⟨0,0,4⟩, ⟨1,0,3⟩, ⟨1,1,4⟩, ⟨2,0,2⟩, ⟨2,1,3⟩, ⟨2,2,4⟩, ⟨3,0,1⟩, ⟨3,1,2⟩, ⟨3,2,3⟩, ⟨3,3,4⟩, ⟨4,0,0⟩, ⟨4,1,1⟩, ⟨4,2,2⟩, ⟨4,3,3⟩, ⟨4,4,4⟩]),
  (⟨.seen, .seen, .fresh, 0, 0⟩, [⟨1,2,1⟩, ⟨1,3,2⟩, ⟨1,4,3⟩]),
  (⟨.seen, .seen, .fresh, 0, 1⟩, [⟨0,0,0⟩, ⟨0,1,1⟩, ⟨0,2,2⟩, ⟨0,3,3⟩, ⟨0,4,4⟩, ⟨1,1,0⟩, ⟨1,2,1⟩, ⟨1,3,2⟩, ⟨1,4,3⟩, ⟨2,2,0⟩, ⟨2,3,1⟩, ⟨2,4,2⟩, ⟨3,3,0⟩, ⟨3,4,1⟩, ⟨4,4,0⟩]),
  (⟨.seen, .seen, .fresh, 0, 2⟩, [⟨0,1,1⟩, ⟨0,2,2⟩, ⟨0,3,3⟩, ⟨0,4,4⟩]),
  (⟨.seen, .seen, .fresh, 1, 0⟩, [⟨1,0,4⟩]),
  (⟨.seen, .seen, .fresh, 1, 1⟩, [⟨1,0,4⟩, ⟨2,0,3⟩, ⟨2,1,4⟩, ⟨3,0,2⟩, ⟨3,1,3⟩, ⟨3,2,4⟩, ⟨4,0,1⟩, ⟨4,1,2⟩, ⟨4,2,3⟩, ⟨4,3,4⟩]),
  (⟨.seen, .seen, .seen, 0, 1⟩, [⟨0,1,0⟩, ⟨0,1,1⟩, ⟨0,2,1⟩, ⟨0,3,2⟩, ⟨0,4,3⟩, ⟨1,1,0⟩, ⟨1,2,0⟩, ⟨1,2,1⟩, ⟨1,3,1⟩, ⟨1,3,2⟩, ⟨1,4,2⟩, ⟨1,4,3⟩, ⟨2,3,0⟩, ⟨2,3,1⟩, ⟨2,4,1⟩, ⟨3,4,0⟩, ⟨3,4,1⟩]),
  (⟨.seen, .seen, .seen, 0, 2⟩, [⟨0,0,0⟩, ⟨0,1,0⟩, ⟨0,1,1⟩, ⟨0,2,2⟩, ⟨0,3,3⟩, ⟨1,1,0⟩, ⟨1,2,1⟩, ⟨1,3,2⟩, ⟨1,4,3⟩, ⟨2,2,0⟩, ⟨2,3,1⟩, ⟨3,3,0⟩, ⟨3,4,1⟩]),
  (⟨.seen, .seen, .seen, 1, 0⟩, [⟨1,0,3⟩, ⟨1,1,4⟩, ⟨2,0,2⟩, ⟨2,2,4⟩, ⟨3,0,1⟩, ⟨3,3,4⟩, ⟨4,1,1⟩, ⟨4,2,2⟩, ⟨4,3,3⟩, ⟨4,4,4⟩]),
  (⟨.seen, .seen, .seen, 1, 1⟩, [⟨0,0,4⟩, ⟨1,0,3⟩, ⟨1,0,4⟩, ⟨1,1,4⟩, ⟨2,0,2⟩, ⟨2,1,3⟩, ⟨2,2,4⟩, ⟨3,0,1⟩, ⟨3,1,2⟩, ⟨3,2,3⟩, ⟨3,3,4⟩, ⟨4,0,0⟩, ⟨4,0,1⟩, ⟨4,1,1⟩, ⟨4,2,2⟩, ⟨4,3,3⟩, ⟨4,3,4⟩]),
  (⟨.seen, .seen, .seen, 1, 2⟩, [⟨1,0,4⟩, ⟨2,0,3⟩, ⟨2,1,4⟩, ⟨3,0,2⟩, ⟨3,2,4⟩, ⟨4,0,1⟩, ⟨4,1,2⟩, ⟨4,2,3⟩, ⟨4,3,4⟩])]


private def groups : Base → Groups | .ternary => threeGroups | .quinary => fiveGroups

def reachable (b : Base) (l : Layer) (d : LowDigits) : Bool :=
  (groups b).any fun row => row.1 == l && row.2.contains d

def newLayer (b : Base) (l : Layer) (d : LowDigits) (k h : ℤ) : Layer :=
  ⟨l.a.advance (d.x%b.p),l.b.advance (d.y%b.p),l.c.advance (d.z%b.p),k,h⟩

def shift (b : Base) (old ext : ℤ) : ℤ := old/b.p+(b.q/b.p)*ext

private def testOutput (b : Base) (last : Bool) (l : Layer) (d : LowDigits) (x y z k : ℤ) : Bool :=
  let m := if last then b.q else b.p
  (options b last l.a d.x x).all fun u =>
    (options b last l.c d.z z).all fun v =>
      let t := l.h+d.y%m+u+v
      if (options b last l.b d.y y).contains (t%m) then
        !last && reachable b (newLayer b l d k (t/m)) ⟨shift b d.x x,shift b d.y y,shift b d.z z⟩
      else true

private def test (b : Base) (l : Layer) (d : LowDigits) : Bool :=
  (if l.a≠.fresh ∧ l.b≠.fresh ∧ l.c≠.fresh then testOutput b true l d 0 0 0 0 else true) &&
  (digits b.p).all fun x => (digits b.p).all fun z =>
    let y := (l.k+x+z)%b.p
    if (l.a=.absent → x=0) ∧ (l.b=.absent → y=0) ∧ (l.c=.absent → z=0)
    then testOutput b false l d x y z ((l.k+x+z)/b.p) else true

private def validLow (q : ℕ) (d : LowDigits) : Bool :=
  decide (0 ≤ d.x ∧ d.x < q ∧ 0 ≤ d.y ∧ d.y < q ∧ 0 ≤ d.z ∧ d.z < q)

private def idxOf (q : ℕ) (d : LowDigits) : ℕ :=
  d.x.toNat * q * q + d.y.toNat * q + d.z.toNat

private theorem idxOf_inj {q : ℕ} {d₁ d₂ : LowDigits}
    (h₁ : validLow q d₁ = true) (h₂ : validLow q d₂ = true)
    (heq : idxOf q d₁ = idxOf q d₂) : d₁ = d₂ := by
  simp only [validLow, decide_eq_true_eq] at h₁ h₂
  unfold idxOf at heq
  have hx1 : d₁.x.toNat < q := by omega
  have hy1 : d₁.y.toNat < q := by omega
  have hz1 : d₁.z.toNat < q := by omega
  have hx2 : d₂.x.toNat < q := by omega
  have hy2 : d₂.y.toNat < q := by omega
  have hz2 : d₂.z.toNat < q := by omega
  have hz : d₁.z.toNat = d₂.z.toNat := by
    have h1 : (d₁.x.toNat * q * q + d₁.y.toNat * q + d₁.z.toNat) % q = d₁.z.toNat := by
      have : d₁.x.toNat * q * q + d₁.y.toNat * q + d₁.z.toNat =
          d₁.z.toNat + q * (d₁.x.toNat * q + d₁.y.toNat) := by ring
      rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hz1]
    have h2 : (d₂.x.toNat * q * q + d₂.y.toNat * q + d₂.z.toNat) % q = d₂.z.toNat := by
      have : d₂.x.toNat * q * q + d₂.y.toNat * q + d₂.z.toNat =
          d₂.z.toNat + q * (d₂.x.toNat * q + d₂.y.toNat) := by ring
      rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hz2]
    rw [← h1, heq, h2]
  have hxy : d₁.x.toNat * q + d₁.y.toNat = d₂.x.toNat * q + d₂.y.toNat := by nlinarith
  have hy : d₁.y.toNat = d₂.y.toNat := by
    have h1 : (d₁.x.toNat * q + d₁.y.toNat) % q = d₁.y.toNat := by
      have : d₁.x.toNat * q + d₁.y.toNat = d₁.y.toNat + q * d₁.x.toNat := by ring
      rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy1]
    have h2 : (d₂.x.toNat * q + d₂.y.toNat) % q = d₂.y.toNat := by
      have : d₂.x.toNat * q + d₂.y.toNat = d₂.y.toNat + q * d₂.x.toNat := by ring
      rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy2]
    rw [← h1, hxy, h2]
  have hx : d₁.x.toNat = d₂.x.toNat := by nlinarith
  cases d₁ with | mk x₁ y₁ z₁ =>
  cases d₂ with | mk x₂ y₂ z₂ =>
  simp only [LowDigits.mk.injEq]
  have ex1 : (x₁.toNat : ℤ) = x₁ := Int.toNat_of_nonneg h₁.1
  have ey1 : (y₁.toNat : ℤ) = y₁ := Int.toNat_of_nonneg h₁.2.2.1
  have ez1 : (z₁.toNat : ℤ) = z₁ := Int.toNat_of_nonneg h₁.2.2.2.2.1
  have ex2 : (x₂.toNat : ℤ) = x₂ := Int.toNat_of_nonneg h₂.1
  have ey2 : (y₂.toNat : ℤ) = y₂ := Int.toNat_of_nonneg h₂.2.2.1
  have ez2 : (z₂.toNat : ℤ) = z₂ := Int.toNat_of_nonneg h₂.2.2.2.2.1
  dsimp only at hx hy hz
  omega

private def rowMask (q : ℕ) : List LowDigits → ℕ
  | [] => 0
  | d :: ds => rowMask q ds ||| (1 <<< idxOf q d)

private theorem rowMask_sound {q : ℕ} {ds : List LowDigits} {d : LowDigits}
    (hds : ds.all (validLow q) = true) (hd : validLow q d = true)
    (hb : (rowMask q ds).testBit (idxOf q d) = true) : ds.contains d = true := by
  induction ds with
  | nil => simp [rowMask] at hb
  | cons d' ds ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hds
    simp only [rowMask, Nat.testBit_or, Bool.or_eq_true] at hb
    rcases hb with h1 | h2
    · have := ih hds.2 h1
      simp only [List.contains_iff_mem] at this ⊢
      exact List.mem_cons_of_mem d' this
    · rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      have hsub : idxOf q d - idxOf q d' = 0 := by
        by_contra hne
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hne
        have hlt : 1 < 2 ^ (k + 1) := by
          have : 2 ≤ 2 ^ (k + 1) := by
            calc 2 = 2 ^ 1 := by decide
              _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        have hdiv : 1 / 2 ^ (k + 1) = 0 := Nat.div_eq_of_lt hlt
        have h0 : (1 : ℕ).testBit (k + 1) = false := by
          simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
        rw [hk, h0] at h2
        exact Bool.noConfusion h2.2
      have heq : idxOf q d = idxOf q d' := by omega
      have := idxOf_inj hd hds.1 heq
      subst this
      simp

private def threeMask : Flag → Flag → Flag → ℕ → ℕ → ℕ
  | .absent, .fresh, .fresh, 0, 0 => 0x100401004010040100401
  | .fresh, .absent, .fresh, 0, 1 => 0x1
  | .fresh, .absent, .fresh, 1, 1 => 0x2000000000000000000020000000000000000000200000000000000000002000000000000000000020000000000000000000200000000000000000002000000000000000000020000000000000000000000
  | .fresh, .fresh, .fresh, 0, 0 => 0x1000000000000000000010040000000000000000100401000000000000001004010040000000000010040100401000000000100401004010040000001004010040100401000010040100401004010040100401004010040100401
  | .fresh, .fresh, .fresh, 0, 1 => 0x1000000000000000000010040000000000000000100401000000000000001004010040000000000010040100401000000000100401004010040000001004010040100401000010040100401004010040100401004010040100401
  | .fresh, .fresh, .fresh, 1, 0 => 0x802008020080200802000020080200802008020000000802008020080200000000020080200802000000000000802008020000000000000020080200000000000000000802000000000000000000020000000000000000000000
  | .fresh, .fresh, .fresh, 1, 1 => 0x802008020080200802000020080200802008020000000802008020080200000000020080200802000000000000802008020000000000000020080200000000000000000802000000000000000000020000000000000000000000
  | .fresh, .seen, .seen, 0, 0 => 0x1000000000000000000010040000000000000000000001000000000000001000010000000000000010000100001000000000100000000000040000001004010000000401000010040100000004010040000000000000000000000
  | .fresh, .seen, .seen, 0, 1 => 0x1000000000000000000010040000000000000000100401000000000000001004010040000000000010040100401000000000100401004010040000001004010040100401000010040100401004010040100401004010040100401
  | .fresh, .seen, .seen, 0, 2 => 0x1000000000000000000010040000000000000000100400000000000000001004000040000000000010040000401000000000000000004010000000001004000040100000000010040000401000000040000000000000000000000
  | .fresh, .seen, .seen, 1, 0 => 0x2000020080200000000020000200802000000000000000008020000000000000000080200802000000000000802008020000000000000000000200000000000000000002000000000000000000000000000000000000000000
  | .fresh, .seen, .seen, 1, 1 => 0x802008020080200802000020080200802008020000000802008020080200000000020080200802000000000000802008020000000000000020080200000000000000000802000000000000000000020000000000000000000000
  | .fresh, .seen, .seen, 1, 2 => 0x800008020000200802000000080200000008020000000800000000080200000000020000200002000000000000000008000000000000000000080200000000000000000002000000000000000000000000000000000000000000
  | .seen, .absent, .seen, 1, 1 => 0x10000000000000000000000000000000000000001000000000000000000000000000000000000000100000000000000000000000000000000000000010000000000000000000000
  | .seen, .fresh, .seen, 0, 0 => 0x8000000000000000000080200000000000000000802008000000000000008020080200000000000080000000000000000000802000000000000000008020080000002008000080200802000000080200
  | .seen, .fresh, .seen, 0, 1 => 0x8000000000000000000080200000000000000000802008000000000000008020080200000000000080200802008000000000802008020080200000008020080200802008000080200802008020080200
  | .seen, .fresh, .seen, 1, 0 => 0x100401004010040100401004010040100401004010000100400004010000000000004010040100401000000000100401004010000000000004010000100000000000000100400000000000000000004010000000000000000000100
  | .seen, .fresh, .seen, 1, 1 => 0x100401004010040100401004010040100401004010000100401004010040100000004010040100401000000000100401004010000000000004010040100000000000000100401000000000000000004010000000000000000000100
  | .seen, .seen, .fresh, 0, 0 => 0x10000000000000000000100400000000000000001004010000000000000010000100000000000000100000000000000000000000010000000400000010000100000004010000100401000010040100400
  | .seen, .seen, .fresh, 0, 1 => 0x1000000000000000000010040000000000000000100401000000000000001004010040000000000010040100401000000000100401004010040000001004010040100401000010040100401004010040100401004010040100401
  | .seen, .seen, .fresh, 0, 2 => 0x10000000000000000000100400000000000000000004000000000000000010000000400000000000100400004010000000001004000040100000000010040000401000000000100400004010000000400
  | .seen, .seen, .fresh, 1, 0 => 0x2000000080000000000020000000802000020000000002008020080200000000020080200802000000000000802000020000000000000020000000000000000000000000000000000000000000000000000000000000000000
  | .seen, .seen, .fresh, 1, 1 => 0x802008020080200802000020080200802008020000000802008020080200000000020080200802000000000000802008020000000000000020080200000000000000000802000000000000000000020000000000000000000000
  | .seen, .seen, .fresh, 1, 2 => 0x800008020000000000000000080000000008020000000802000020080200000000020000000000000000000000000008020000000000000020080200000000000000000802000000000000000000020000000000000000000000
  | .seen, .seen, .seen, 0, 0 => 0x8000000000000000000080200000000000000000802018000000000000008000080000000000000080000000000000000000800000000000000000008020180000002008000080200800000000080000
  | .seen, .seen, .seen, 0, 1 => 0x1000000000000000000018000000000000000000180601000000000000001806018040000000000018060180600000000000180601802018040000001806018000080601000018060180601806018040180201806008060180601
  | .seen, .seen, .seen, 0, 2 => 0x1000000000000000000010040000000000000000180600000000000000001004000040000000000010060100401000000000100601006018000000001006010060180001000018040000601800000040100600004018000100401
  | .seen, .seen, .seen, 1, 0 => 0x100401004010000100400004010000100c010000100001000000040300000000000040100c0300c02000000000100401004030000000000000010000000000000000000100000000000000000000004010000000000000000000000
  | .seen, .seen, .seen, 1, 1 => 0x40300c0300c03004030040200c0300c0300c030000100c0300c0300c03000000040300c0200c03000000000100c0300c0300000000000040300c0300000000000000100403000000000000000004030000000000000000000100
  | .seen, .seen, .seen, 1, 2 => 0x8020080200802008020000200c020000000c020000000c030080000c03000000000200000000020000000000008000080200000000000000200c0200000000000000000c03000000000000000000020000000000000000000000
  | _, _, _, _, _ => 0

private def fiveMask : Flag → Flag → Flag → ℕ → ℕ → ℕ
  | .absent, .fresh, .fresh, 0, 0 => 0x1041041
  | .fresh, .absent, .fresh, 0, 1 => 0x1
  | .fresh, .absent, .fresh, 1, 1 => 0x20000020000020000020000000
  | .fresh, .fresh, .fresh, 0, 0 => 0x1000001040001041001041041041041
  | .fresh, .fresh, .fresh, 0, 1 => 0x1000001040001041001041041041041
  | .fresh, .fresh, .fresh, 1, 0 => 0x820820020820000820000020000000
  | .fresh, .fresh, .fresh, 1, 1 => 0x820820020820000820000020000000
  | .fresh, .seen, .seen, 0, 0 => 0x1000000040000001000000000
  | .fresh, .seen, .seen, 0, 1 => 0x1000001040001041001041041041041
  | .fresh, .seen, .seen, 0, 2 => 0x1000000040000001000000040000000
  | .fresh, .seen, .seen, 1, 0 => 0x20000000000000000000000000
  | .fresh, .seen, .seen, 1, 1 => 0x820820020820000820000020000000
  | .seen, .fresh, .seen, 0, 0 => 0x800000820000000000
  | .seen, .fresh, .seen, 0, 1 => 0x800000820000820800820820
  | .seen, .fresh, .seen, 1, 0 => 0x400000010000000000410000000
  | .seen, .fresh, .seen, 1, 1 => 0x10410410410410010410000410000010
  | .seen, .seen, .fresh, 0, 0 => 0x1041000000000
  | .seen, .seen, .fresh, 0, 1 => 0x1000001040001041001041041041041
  | .seen, .seen, .fresh, 0, 2 => 0x1041040
  | .seen, .seen, .fresh, 1, 0 => 0x20000000
  | .seen, .seen, .fresh, 1, 1 => 0x820820020820000820000020000000
  | .seen, .seen, .seen, 0, 1 => 0x1800000860001861840820860
  | .seen, .seen, .seen, 0, 2 => 0x1040000041001041040041061
  | .seen, .seen, .seen, 1, 0 => 0x10410400400010010010000410000000
  | .seen, .seen, .seen, 1, 1 => 0xc10430410410010410000430000010
  | .seen, .seen, .seen, 1, 2 => 0x820820020020000820000020000000
  | _, _, _, _, _ => 0

private def layerMask (b : Base) (l : Layer) : ℕ :=
  if l.k == 0 || l.k == 1 then
    if l.h == 0 || l.h == 1 || l.h == 2 then
      match b with
      | .ternary => threeMask l.a l.b l.c l.k.toNat l.h.toNat
      | .quinary => fiveMask l.a l.b l.c l.k.toNat l.h.toNat
    else 0
  else 0

private def allFlags : List Flag := [.absent, .fresh, .seen]

private def allLayers : List Layer :=
  allFlags.flatMap fun a => allFlags.flatMap fun b => allFlags.flatMap fun c =>
    ([0, 1] : List ℤ).flatMap fun k => ([0, 1, 2] : List ℤ).map fun h => ⟨a, b, c, k, h⟩

private theorem mem_allLayers {l : Layer}
    (hk : l.k = 0 ∨ l.k = 1) (hh : l.h = 0 ∨ l.h = 1 ∨ l.h = 2) : l ∈ allLayers := by
  rcases l with ⟨a, b, c, k, h⟩
  simp only [allLayers, allFlags, List.mem_flatMap, List.mem_map, List.mem_cons, List.not_mem_nil,
    or_false]
  refine ⟨a, by cases a <;> simp, b, by cases b <;> simp, c, by cases c <;> simp,
    k, hk, h, hh, rfl⟩

private theorem allLayers_mask_ok (b : Base) :
    (allLayers.all fun l =>
      let m := layerMask b l
      m == 0 || (groups b).any fun row =>
        row.1 == l && row.2.all (validLow b.q.toNat) && rowMask b.q.toNat row.2 == m) = true := by
  cases b <;> decide +kernel

private def fastReachable (b : Base) (l : Layer) (d : LowDigits) : Bool :=
  let q := b.q.toNat
  validLow q d && (layerMask b l).testBit (idxOf q d)

private theorem fastReachable_sound {b : Base} {l : Layer} {d : LowDigits}
    (hr : fastReachable b l d = true) : reachable b l d = true := by
  simp only [fastReachable, Bool.and_eq_true] at hr
  obtain ⟨hv, hb⟩ := hr
  have hm0 : layerMask b l ≠ 0 := by
    intro h0; rw [h0] at hb; simp at hb
  have hkh : (l.k = 0 ∨ l.k = 1) ∧ (l.h = 0 ∨ l.h = 1 ∨ l.h = 2) := by
    by_contra hnot
    apply hm0
    unfold layerMask
    by_cases hk : l.k == 0 || l.k == 1
    · simp only [hk, ↓reduceIte]
      have hh : (l.h == 0 || l.h == 1 || l.h == 2) = false := by
        simp only [Bool.or_eq_true, beq_iff_eq] at hk
        by_contra hh'
        have hh'' : (l.h == 0 || l.h == 1 || l.h == 2) = true := Bool.eq_true_of_not_eq_false hh'
        simp only [Bool.or_eq_true, beq_iff_eq] at hh''
        exact hnot ⟨hk, by tauto⟩
      simp [hh]
    · simp [hk]
  have hmem := mem_allLayers hkh.1 hkh.2
  have hok := List.all_eq_true.mp (allLayers_mask_ok b) l hmem
  simp only [Bool.or_eq_true, beq_iff_eq] at hok
  have hany := hok.resolve_left hm0
  obtain ⟨row, hrm, hcond⟩ := List.any_eq_true.mp hany
  simp only [Bool.and_eq_true, beq_iff_eq] at hcond
  obtain ⟨⟨hr1, hval⟩, hmask⟩ := hcond
  rw [← hmask] at hb
  have hcont := rowMask_sound hval hv hb
  unfold reachable
  exact List.any_eq_true.mpr ⟨row, hrm, by simp [hr1, List.contains_iff_mem.mp hcont]⟩

private def fastTestOutput (b : Base) (last : Bool) (l : Layer) (d : LowDigits) (x y z k : ℤ) : Bool :=
  let m := if last then b.q else b.p
  (options b last l.a d.x x).all fun u =>
    (options b last l.c d.z z).all fun v =>
      let t := l.h+d.y%m+u+v
      if (options b last l.b d.y y).contains (t%m) then
        !last && fastReachable b (newLayer b l d k (t/m)) ⟨shift b d.x x,shift b d.y y,shift b d.z z⟩
      else true

private theorem fastTestOutput_sound {b : Base} {last : Bool} {l : Layer} {d : LowDigits} {x y z k : ℤ}
    (h : fastTestOutput b last l d x y z k = true) : testOutput b last l d x y z k = true := by
  simp only [fastTestOutput, testOutput, List.all_eq_true] at h ⊢
  intro u hu v hv
  have hv' := h u hu v hv
  by_cases hc : (options b last l.b d.y y).contains ((l.h + d.y % (if last then b.q else b.p) + u + v) % (if last then b.q else b.p)) = true
  · simp only [hc, ↓reduceIte, Bool.and_eq_true] at hv' ⊢
    exact ⟨hv'.1, fastReachable_sound hv'.2⟩
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]

private def fastTest (b : Base) (l : Layer) (d : LowDigits) : Bool :=
  (if l.a≠.fresh ∧ l.b≠.fresh ∧ l.c≠.fresh then fastTestOutput b true l d 0 0 0 0 else true) &&
  (digits b.p).all fun x => (digits b.p).all fun z =>
    let y := (l.k+x+z)%b.p
    if (l.a=.absent → x=0) ∧ (l.b=.absent → y=0) ∧ (l.c=.absent → z=0)
    then fastTestOutput b false l d x y z ((l.k+x+z)/b.p) else true

private theorem fastTest_sound {b : Base} {l : Layer} {d : LowDigits}
    (h : fastTest b l d = true) : test b l d = true := by
  simp only [fastTest, test, Bool.and_eq_true, List.all_eq_true] at h ⊢
  refine ⟨?_, fun x hx z hz => ?_⟩
  · have h1 := h.1
    split_ifs at h1 ⊢
    · exact fastTestOutput_sound h1
    · rfl
  · have h2 := h.2 x hx z hz
    split_ifs at h2 ⊢
    · exact fastTestOutput_sound h2
    · rfl

private theorem three_checked_0 :
    ((threeGroups.take 8).all fun row => row.2.all (fastTest .ternary row.1)) = true := by
  decide +kernel

private theorem three_checked_1 :
    (((threeGroups.drop 8).take 8).all fun row => row.2.all (fastTest .ternary row.1)) = true := by
  decide +kernel

private theorem three_checked_2 :
    (((threeGroups.drop 16).take 7).all fun row => row.2.all (fastTest .ternary row.1)) = true := by
  decide +kernel

private theorem three_checked_3 :
    ((threeGroups.drop 23).all fun row => row.2.all (fastTest .ternary row.1)) = true := by
  decide +kernel

private theorem five_checked :
    (fiveGroups.all fun row => row.2.all (fastTest .quinary row.1)) = true := by
  decide +kernel

private theorem table_checked (b : Base) : ((groups b).all fun row => row.2.all (test b row.1)) = true := by
  have hfast : ((groups b).all fun row => row.2.all (fastTest b row.1)) = true := by
    cases b with
    | quinary => exact five_checked
    | ternary =>
      have hsplit : threeGroups =
          threeGroups.take 8 ++ ((threeGroups.drop 8).take 8 ++
            ((threeGroups.drop 16).take 7 ++ threeGroups.drop 23)) := by
        have h23 : threeGroups.drop 23 = (threeGroups.drop 16).drop 7 := by simp [List.drop_drop]
        have h16 : threeGroups.drop 16 = (threeGroups.drop 8).drop 8 := by simp [List.drop_drop]
        rw [h23, List.take_append_drop, h16, List.take_append_drop, List.take_append_drop]
      change (threeGroups.all fun row => row.2.all (fastTest .ternary row.1)) = true
      rw [hsplit]
      simp [three_checked_0, three_checked_1, three_checked_2, three_checked_3]
  simp only [List.all_eq_true] at hfast ⊢
  intro row hrow d hd
  exact fastTest_sound (hfast row hrow d hd)

private theorem checked {b : Base} {l : Layer} {d : LowDigits} (hr : reachable b l d=true) : test b l d=true := by
  obtain ⟨row,hm,hy⟩ := List.any_eq_true.mp hr
  simp only [Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] at hy
  have H := List.all_eq_true.mp (table_checked b) row hm
  rw [hy.1] at H
  exact List.all_eq_true.mp H d hy.2

private theorem output_result {b : Base} {last : Bool} {l : Layer} {d : LowDigits} {x y z k u v w : ℤ}
    (H : testOutput b last l d x y z k=true)
    (hu : u∈options b last l.a d.x x) (hv : v∈options b last l.c d.z z) (hw : w∈options b last l.b d.y y)
    (m : ℤ) (hm : m=if last then b.q else b.p) (eqn : (l.h+d.y%m+u+v)%m=w) :
    last=false ∧ reachable b (newLayer b l d k ((l.h+d.y%m+u+v)/m))
      ⟨shift b d.x x,shift b d.y y,shift b d.z z⟩=true := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp H u hu) v hv
  simp only [←hm,eqn,List.contains_iff_mem.mpr hw,ite_true,Bool.and_eq_true,Bool.not_eq_true'] at h
  exact h

theorem terminal {b : Base} {l : Layer} {d : LowDigits} {u v w : ℤ}
    (hr : reachable b l d=true) (ha : l.a≠.fresh) (hb : l.b≠.fresh) (hc : l.c≠.fresh)
    (hu : u∈options b true l.a d.x 0) (hv : v∈options b true l.c d.z 0) (hw : w∈options b true l.b d.y 0) :
    (l.h+d.y%b.q+u+v)%b.q≠w := by
  have H := checked hr
  simp only [test,Bool.and_eq_true,ite_eq_left (And.intro ha (And.intro hb hc))] at H
  intro eqn
  exact Bool.noConfusion (output_result H.1 hu hv hw b.q rfl eqn).1

theorem step {b : Base} {l : Layer} {d : LowDigits} {x y z u v w : ℤ}
    (hr : reachable b l d=true) (hx : x∈digits b.p) (hz : z∈digits b.p)
    (hy : (l.k+x+z)%b.p=y) (ax : l.a=.absent → x=0)
    (ay : l.b=.absent → y=0) (az : l.c=.absent → z=0)
    (hu : u∈options b false l.a d.x x) (hv : v∈options b false l.c d.z z) (hw : w∈options b false l.b d.y y)
    (eqn : (l.h+d.y%b.p+u+v)%b.p=w) :
    reachable b (newLayer b l d ((l.k+x+z)/b.p) ((l.h+d.y%b.p+u+v)/b.p))
      ⟨shift b d.x x,shift b d.y y,shift b d.z z⟩=true := by
  have H := checked hr
  simp only [test,Bool.and_eq_true] at H
  have h := List.all_eq_true.mp (List.all_eq_true.mp H.2 x hx) z hz
  simp only [hy,ite_eq_left (And.intro ax (And.intro ay az))] at h
  exact (output_result h hu hv hw b.p rfl eqn).2

def initial (B : Base) (a b : Flag) (h x z : ℤ) : Bool :=
  let y := (x+z)%B.q
  if (a=.absent → x=0) ∧ (b=.absent → y=0) then
    reachable B ⟨a,b,.fresh,(x+z)/B.q,h⟩ ⟨x,y,z⟩ else true

theorem start {B : Base} {a b : Flag} {h x y z : ℤ} (hx : x∈digits B.q) (hz : z∈digits B.q)
    (hy : (x+z)%B.q=y) (ax : a=.absent → x=0) (ay : b=.absent → y=0)
    (mode : (a=.absent ∧ b=.fresh ∧ h=0) ∨ (a=.fresh ∧ b=.absent ∧ h=1) ∨
      (a=.fresh ∧ b=.fresh ∧ (h=0 ∨ h=1))) :
    reachable B ⟨a,b,.fresh,(x+z)/B.q,h⟩ ⟨x,y,z⟩=true := by
  have H : ((digits B.q).all fun x => (digits B.q).all (initial B a b h x))=true := by
    cases B <;> rcases mode with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl|rfl⟩ <;> decide +kernel
  have ht := List.all_eq_true.mp (List.all_eq_true.mp H x hx) z hz
  simpa only [initial,hy,ite_eq_left (And.intro ax ay)] using ht

end TruthMines.RadoBoundedness.TerminalSection
