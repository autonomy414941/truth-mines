module

public import TruthMines.Core.Complexity.ArithmeticCircuit.Prefix.Batch
import Init.Data.List.Scan.Lemmas

/-!
# Splitting and reconstructing all ordered prefixes

The tight split concatenates a complete left word to each right prefix.
The relaxed split groups consecutive pairs and carries an odd final
singleton unchanged. Its reconstruction uses a recursive prefix already
available at each pair boundary; no commutativity is assumed.
-/

@[expose] public section
set_option autoImplicit false

namespace TruthMines.Core.Complexity.DivisionFree.Prefix

variable {R V : Type*}

/-- Inclusive prefixes after an existing ordered word; the initial
accumulator is not itself an output port. -/
def scanFrom (a : List V) : List (List V) → List (List V)
  | [] => []
  | x::xs => (a++x) :: scanFrom (a++x) xs

theorem scanFrom_standard (a : List V) (xs : List (List V)) :
    a :: scanFrom a xs = xs.scanl (·++·) a := by
  induction xs generalizing a with
  | nil => simp [scanFrom]
  | cons x xs ih => rw [List.scanl_cons,← ih]; rfl

@[simp] theorem length_scanFrom (a : List V) (xs : List (List V)) :
    (scanFrom a xs).length=xs.length := by
  have h := congrArg List.length (scanFrom_standard a xs)
  simpa only [List.length_cons,List.length_scanl,Nat.add_left_inj] using h

theorem scanFrom_append (a : List V) (xs ys : List (List V)) :
    scanFrom a (xs++ys) = scanFrom a xs ++ scanFrom (a++xs.flatten) ys := by
  induction xs generalizing a with
  | nil => simp [scanFrom]
  | cons x xs ih => simp [scanFrom,ih,List.append_assoc]

theorem scanFrom_left (a b : List V) (xs : List (List V)) :
    scanFrom (a++b) xs = (scanFrom b xs).map (a++·) := by
  induction xs generalizing a b with
  | nil => rfl
  | cons x xs ih => simp only [scanFrom,List.map_cons,List.append_assoc]; rw [ih]

theorem scanFrom_last (a : List V) (xs : List (List V)) (hx : xs≠[]) :
    (scanFrom a xs).getLast? = some (a++xs.flatten) := by
  induction xs generalizing a with
  | nil => contradiction
  | cons x xs ih =>
    cases xs with
    | nil => simp [scanFrom]
    | cons y ys => simpa [scanFrom,List.append_assoc] using ih (a++x) (by simp)

/-- Requests for the pair-products in their actual order. Only the last
input at odd width is carried by an unchanged wire. -/
def pairRequests : List R → List (Request R)
  | [] => []
  | [x] => [.pass x]
  | x::y::xs => .prod x y :: pairRequests xs

@[simp] theorem pair_length : ∀ xs : List R, (pairRequests xs).length=(xs.length+1)/2
  | [] => by simp [pairRequests]
  | [_] => by simp [pairRequests]
  | x::y::xs => by have h := pair_length xs; simp [pairRequests]; omega

@[simp] theorem pair_cost : ∀ xs : List R, ((pairRequests xs).map Request.cost).sum=xs.length/2
  | [] => by simp [pairRequests]
  | [_] => by simp [pairRequests,Request.cost]
  | x::y::xs => by have h := pair_cost xs; simp [pairRequests,Request.cost]; omega

/-- Fill a missing prefix from the preceding pair prefix and the next raw
input. At the very beginning even this multiplication is unnecessary. -/
def fillRequests (prev : Option R) : List R → List R → List (Request R)
  | [], _ => []
  | _::_, [] => []
  | [_], y::_ => [.pass y]
  | x::_::xs, y::ys =>
      (match prev with | none => .pass x | some a => .prod a x) ::
      .pass y :: fillRequests (some y) xs ys

def initialWord (w : R → List V) (p : Option R) : List V := (p.map w).getD []

/-- Reconstruct every prefix from a real grouped scan, preserving the
left-to-right order even for products which do not commute. -/
theorem fill_words (w : R → List V) : ∀ (xs ys : List R) (prev : Option R),
    ys.map w = scanFrom (initialWord w prev)
      ((pairRequests xs).map (Request.read w (·++·))) →
    (fillRequests prev xs ys).map (Request.read w (·++·)) =
      scanFrom (initialWord w prev) (xs.map w)
  | [], ys, p, _ => rfl
  | [x], [], p, h => by simp [pairRequests,scanFrom,Request.read] at h
  | [x], y::ys, p, h => by
    simp [pairRequests,scanFrom,Request.read] at h
    simp [fillRequests,Request.read,scanFrom,h.1]
  | x::z::xs, [], p, h => by simp [pairRequests,scanFrom] at h
  | x::z::xs, y::ys, p, h => by
    simp only [List.map_cons,pairRequests,Request.read,scanFrom,List.cons.injEq] at h
    have tailEq := fill_words w xs ys (some y) (by simpa [initialWord,h.1] using h.2)
    cases p <;> simp [fillRequests,Request.read,scanFrom,initialWord,tailEq,h.1,List.append_assoc] at *

/-- Exact number of operations to fill the missing prefixes. -/
theorem fill_cost : ∀ (xs ys : List R) (p : Option R), ys.length=(xs.length+1)/2 →
    ((fillRequests p xs ys).map Request.cost).sum =
      if p.isSome then xs.length/2 else xs.length/2-1
  | [], ys, p, _ => by cases p <;> simp [fillRequests]
  | [x], [], p, h => by simp at h
  | [x], y::ys, p, h => by cases p <;> simp [fillRequests,Request.cost]
  | x::z::xs, [], p, h => by simp at h; omega
  | x::z::xs, y::ys, p, h => by
    have hl : ys.length=(xs.length+1)/2 := by simp only [List.length_cons] at h; omega
    have tailEq := fill_cost xs ys (some y) hl
    cases p <;> simp [fillRequests,Request.cost] at * <;> omega

/-- The last reported request is exactly the last grouped prefix, not a
newly combined result at the slower general deadline. -/
theorem fill_last : ∀ (xs ys : List R) (p : Option R), ys.length=(xs.length+1)/2 → xs≠[] →
    (fillRequests p xs ys).getLast? = (ys.getLast?).map Request.pass
  | [], _, _, _, h => (h rfl).elim
  | [x], [], _, h, _ => by simp at h
  | [x], y::ys, p, h, _ => by
    have he : ys=[] := by apply List.length_eq_zero_iff.mp; simpa using h
    subst ys; rfl
  | x::z::xs, [], _, h, _ => by simp at h; omega
  | x::z::xs, y::ys, p, h, _ => by
    have hl : ys.length=(xs.length+1)/2 := by simp only [List.length_cons] at h; omega
    cases xs with
    | nil =>
      have he : ys=[] := by apply List.length_eq_zero_iff.mp; simpa using hl
      subst ys; rfl
    | cons t ts =>
      have hy : ys≠[] := by intro hz; subst ys; simp at hl; omega
      have tailEq := fill_last (t::ts) ys (some y) hl (by simp)
      cases hY : ys.getLast? with
      | none => exact False.elim (hy (List.getLast?_eq_none_iff.mp hY))
      | some v =>
        rw [hY] at tailEq
        have hfill : fillRequests (some y) (t::ts) ys ≠ [] := by intro e; simp [e] at tailEq
        simpa [fillRequests,List.getLast?_cons_of_ne_nil,hfill,hy,hY] using tailEq

end TruthMines.Core.Complexity.DivisionFree.Prefix
