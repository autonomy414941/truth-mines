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
    rw [if_neg (show f≠.absent by rw [h.1]; decide),if_pos h]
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem table_checked (b : Base) : ((groups b).all fun row => row.2.all (test b row.1)) = true := by
  cases b <;> decide +kernel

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
  simp only [test,Bool.and_eq_true,if_pos (And.intro ha (And.intro hb hc))] at H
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
  simp only [hy,if_pos (And.intro ax (And.intro ay az))] at h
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
  simpa only [initial,hy,if_pos (And.intro ax ay)] using ht

end TruthMines.RadoBoundedness.TerminalSection
