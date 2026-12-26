module

public import TruthMines.Results.StrictStability.Jet

/-! A local version of Du's Table 1. The corrections to the two longer
potentials charge excluded cases at the first bit of each conflict.
Consequently the inequalities can be summed on arbitrary open intervals.
-/

@[expose] public section

namespace TruthMines.Results.StrictStability

def hit (w : Word) (i : ℕ) : Bool := w[i]? == w[i+2]?

def pairHit (w : Word) (d : ℕ) : Bool := hit w 0 && hit w d

def flatHit (w : Word) : Bool :=
  !hit w 1 && !hit w 3 && !hit w 5 && (hit w 0 == hit w 2) && (hit w 0 == hit w 4)

def lastHit (w : Word) : Bool := pairHit w 5 || flatHit w

def fault (w : Word) : Bool := pairHit w 1 || pairHit w 3 || lastHit w

def mark (b : Bool) : ℤ := if b then 1 else 0

def pot3 (w : Word) := 4 * spin (w[0]?.getD false) * spin (w[1]?.getD false)
def pot4 (w : Word) := 8 * mark (hit w 0)

def codeD (w : Word) : ℕ → ℕ
  | 0 => 0
  | n+1 => 2 * codeD w n + if hit w n then 1 else 0

def aux6 : ℕ → ℤ
  | 0 | 1 => 8
  | 8 | 9 => 34
  | 10 => 42
  | _ => 0

def aux8 : ℕ → ℤ
  | 0 | 1 => 8
  | 8 | 20 | 21 => 30
  | 10 | 16 | 17 => 22
  | 32 | 33 => 169
  | 34 => 161
  | 40 => 291
  | 42 => 299
  | _ => 0

def carry (w : Word) (d : ℕ) : ℕ → ℤ
  | 0 => 0
  | n+1 => carry w.tail d n + (n+1 : ℤ) * mark (pairHit w d)

def pot6 (w : Word) := -aux6 (codeD w 4) + 100000 * carry w 1 4

def pot8 (w : Word) := aux8 (codeD w 6) + 100000 * (carry w 1 5 + carry w 3 3)

def goodWindow (a : Bool) (t : Word) : Prop :=
  let w := a::t
  let j := Jet.mix a t
  j.a0 = 0 ∧ j.a1 = 0 ∧ j.a2 = 0 ∧
  -j.a3 = 1680 * (pot3 t - pot3 w) ∧
  j.a4 = 3360 * (pot4 t - pot4 w - 32 * mark (pairHit w 1)) ∧
  -j.a6 ≤ 13440 * (pot6 t - pot6 w - 32 * mark (pairHit w 3)
    + 1000000 * mark (pairHit w 1)) ∧
  j.a8 ≤ 53760 * (pot8 t - pot8 w - 8 * mark (lastHit w)
    + 1000000 * (mark (pairHit w 1) + mark (pairHit w 3)))

instance (a : Bool) (t : Word) : Decidable (goodWindow a t) := by
  unfold goodWindow
  dsimp only
  infer_instance

set_option Elab.async false
set_option maxHeartbeats 1500000

private theorem batch0 :
    ∀ e f g h i : Bool, goodWindow false [false,false,false,e,f,g,h,i] := by
  decide +kernel

private theorem batch1 :
    ∀ e f g h i : Bool, goodWindow false [false,false,true,e,f,g,h,i] := by
  decide +kernel

private theorem batch2 :
    ∀ e f g h i : Bool, goodWindow false [false,true,false,e,f,g,h,i] := by
  decide +kernel

private theorem batch3 :
    ∀ e f g h i : Bool, goodWindow false [false,true,true,e,f,g,h,i] := by
  decide +kernel

private theorem batch4 :
    ∀ e f g h i : Bool, goodWindow false [true,false,false,e,f,g,h,i] := by
  decide +kernel

private theorem batch5 :
    ∀ e f g h i : Bool, goodWindow false [true,false,true,e,f,g,h,i] := by
  decide +kernel

private theorem batch6 :
    ∀ e f g h i : Bool, goodWindow false [true,true,false,e,f,g,h,i] := by
  decide +kernel

private theorem batch7 :
    ∀ e f g h i : Bool, goodWindow false [true,true,true,e,f,g,h,i] := by
  decide +kernel

private theorem batch8 :
    ∀ e f g h i : Bool, goodWindow true [false,false,false,e,f,g,h,i] := by
  decide +kernel

private theorem batch9 :
    ∀ e f g h i : Bool, goodWindow true [false,false,true,e,f,g,h,i] := by
  decide +kernel

private theorem batch10 :
    ∀ e f g h i : Bool, goodWindow true [false,true,false,e,f,g,h,i] := by
  decide +kernel

private theorem batch11 :
    ∀ e f g h i : Bool, goodWindow true [false,true,true,e,f,g,h,i] := by
  decide +kernel

private theorem batch12 :
    ∀ e f g h i : Bool, goodWindow true [true,false,false,e,f,g,h,i] := by
  decide +kernel

private theorem batch13 :
    ∀ e f g h i : Bool, goodWindow true [true,false,true,e,f,g,h,i] := by
  decide +kernel

private theorem batch14 :
    ∀ e f g h i : Bool, goodWindow true [true,true,false,e,f,g,h,i] := by
  decide +kernel

private theorem batch15 :
    ∀ e f g h i : Bool, goodWindow true [true,true,true,e,f,g,h,i] := by
  decide +kernel

theorem window_certificate (a b c d e f g h i : Bool) : goodWindow a [b,c,d,e,f,g,h,i] := by
  cases a <;> cases b <;> cases c <;> cases d
  · exact batch0 e f g h i
  · exact batch1 e f g h i
  · exact batch2 e f g h i
  · exact batch3 e f g h i
  · exact batch4 e f g h i
  · exact batch5 e f g h i
  · exact batch6 e f g h i
  · exact batch7 e f g h i
  · exact batch8 e f g h i
  · exact batch9 e f g h i
  · exact batch10 e f g h i
  · exact batch11 e f g h i
  · exact batch12 e f g h i
  · exact batch13 e f g h i
  · exact batch14 e f g h i
  · exact batch15 e f g h i

end TruthMines.Results.StrictStability
