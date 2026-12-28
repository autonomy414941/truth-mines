module
public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.StrictCover

/-! # Streaming a bisection recipe

Each three-bit instruction selects an axis bisection or a direct leaf test. The recipe is untrusted:
only an actual interval test on every leaf is accepted, the stack must empty,
and an exhausted budget rejects. No tests are redone at the internal nodes.
-/
@[expose] public section
namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Enclosure

def splitAxis (i : Nat) (b : Box) : Box × Box :=
  if i=1 then ({b with p := (halves b.p).1},{b with p := (halves b.p).2})
  else if i=2 then ({b with a := (halves b.a).1},{b with a := (halves b.a).2})
  else if i=3 then ({b with z := (halves b.z).1},{b with z := (halves b.z).2})
  else ({b with r := (halves b.r).1},{b with r := (halves b.r).2})

def replay (sgn : Bool) : Nat → Nat → List Box → Bool
  | 0, _, xs => xs.isEmpty
  | fuel+1, bits, b::bs =>
    if bits%8=0 then strictTest sgn b && replay sgn fuel (bits/8) bs
    else withBox (splitAxis (bits%8) b).1 fun lo => withBox (splitAxis (bits%8) b).2 fun hi =>
      replay sgn fuel (bits/8) (lo::hi::bs)
  | _+1, _, [] => true

/-- A geometric proof tree has only two constructors: accepted pointwise
interval inequalities and covering midpoint bisection. -/
inductive Verified (sgn : Bool) : Box → Prop
  | leaf {b : Box} : test sgn b = true → Verified sgn b
  | bisect {b : Box} (axis : Nat) : Verified sgn (splitAxis axis b).1 →
      Verified sgn (splitAxis axis b).2 → Verified sgn b

theorem replay_sound {sgn : Bool} (fuel bits : Nat) (bs : List Box)
    (ok : replay sgn fuel bits bs=true) : ∀ b ∈ bs, Verified sgn b := by
  induction fuel generalizing bits bs with
  | zero =>
    cases bs with
    | nil => simp
    | cons b bs => contradiction
  | succ fuel ih =>
    cases bs with
    | nil => simp
    | cons b bs =>
      unfold replay at ok
      split at ok
      next =>
        have z := Bool.and_eq_true_iff.mp ok
        intro x hx
        rcases List.mem_cons.mp hx with rfl|h
        · exact .leaf ((strictTest_eq _ _) ▸ z.1)
        · exact ih _ _ z.2 _ h
      next =>
        simp only [withBox_eq] at ok
        have z := ih _ _ ok
        intro x hx
        rcases List.mem_cons.mp hx with rfl|h
        · exact .bisect (bits%8) (z _ (by simp)) (z _ (by simp))
        · exact z _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))

theorem replay_one {sgn : Bool} {b : Box} {fuel bits : Nat}
    (h : replay sgn fuel bits [b]=true) : Verified sgn b :=
  replay_sound fuel bits [b] h b (by simp)

end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Enclosure
