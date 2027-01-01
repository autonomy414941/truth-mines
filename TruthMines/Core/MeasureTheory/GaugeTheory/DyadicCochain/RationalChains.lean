/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.DyadicCochain
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.List.Sort
public import Mathlib.Tactic.FinCases

/-!
# Finite rational chain certificates on the infinite lattice

A list of integer numerators represents an actual compactly supported
rational cochain after division by its common denominator. There is no
truncation of the ambient lattice: the pairing and boundary identities
hold against arbitrary lattice functions. The sorting/cancellation
checker is proved sound in the kernel before any particular witness is
checked.
-/

@[expose] public section

open scoped BigOperators

namespace TruthMines.Core.MeasureTheory.GaugeTheory.DyadicCochain

abbrev Terms (E : Type*) := List (E × ℤ)

/-- Pair the integer numerators with an arbitrary rational test field. -/
def pair {E : Type*} (t : Terms E) (f : E → ℚ) : ℚ :=
  (t.map fun p => (p.2 : ℚ) * f p.1).sum

@[simp] theorem pair_nil {E : Type*} (f : E → ℚ) : pair [] f = 0 := rfl

@[simp] theorem pair_cons {E : Type*} (p : E × ℤ) (t : Terms E) (f : E → ℚ) :
    pair (p::t) f = (p.2 : ℚ) * f p.1 + pair t f := rfl

@[simp] theorem pair_append {E : Type*} (s t : Terms E) (f : E → ℚ) :
    pair (s ++ t) f = pair s f + pair t f := by
  simp [pair, List.sum_append]

theorem pair_perm {E : Type*} {s t : Terms E} (h : s.Perm t) (f : E → ℚ) :
    pair s f = pair t f := by
  unfold pair
  exact (h.map _).sum_eq

theorem pair_ofFn {E : Type*} {n : ℕ} (t : Fin n → E × ℤ) (f : E → ℚ) :
    pair (List.ofFn t) f = ∑ i, (t i).2 * f (t i).1 := by
  simp [pair, List.sum_ofFn]

theorem pair_flatMap {E T : Type*} (l : List T) (g : T → Terms E)
    (f : E → ℚ) :
    pair (l.flatMap g) f = (l.map fun x => pair (g x) f).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, ih]

def scaleTerms {E : Type*} (n : ℤ) (t : Terms E) : Terms E :=
  t.map fun p => (p.1, n * p.2)

@[simp] theorem pair_scaleTerms {E : Type*} (n : ℤ) (t : Terms E) (f : E → ℚ) :
    pair (scaleTerms n t) f = (n : ℚ) * pair t f := by
  induction t with
  | nil => simp [scaleTerms]
  | cons p t ih =>
    change pair ((p.1, n * p.2)::scaleTerms n t) f = _
    rw [pair_cons,pair_cons,ih,Int.cast_mul]
    ring

theorem pair_sub {E : Type*} (t : Terms E) (f g : E → ℚ) :
    pair t (fun x => f x-g x) = pair t f - pair t g := by
  induction t with
  | nil => simp
  | cons p t ih => simp only [pair_cons, ih]; ring

section CompactSupport

variable {E : Type*} [DecidableEq E]

/-- Evaluation on a basis vector gives the actual cochain coefficient. -/
def coefficient (t : Terms E) (e : E) : ℚ :=
  pair t (fun e' => if e' = e then 1 else 0)

def cochain (t : Terms E) (den : ℚ) : E → ℚ :=
  fun e => coefficient t e / den

theorem coefficient_eq_zero_of_notMem (t : Terms E) (e : E)
    (h : e ∉ t.map Prod.fst) : coefficient t e = 0 := by
  induction t with
  | nil => rfl
  | cons p t ih =>
    have hp : p.1 ≠ e := fun hp => h (by simp [hp])
    have ht : e ∉ t.map Prod.fst := fun ht => h (by simp [ht])
    simp [coefficient, hp, show pair t (fun e' => if e'=e then 1 else 0) = 0 from ih ht]

theorem cochain_supported (t : Terms E) (den : ℚ) :
    Function.support (cochain t den) ⊆ (t.map Prod.fst).toFinset := by
  intro e he
  by_contra hh
  have hz : coefficient t e = 0 :=
    coefficient_eq_zero_of_notMem t e (by simpa using hh)
  exact he (by simp [cochain,hz])

/-- Combine adjacent equal keys, dropping zero sums. The order is
irrelevant to soundness; sorting only makes exact cancellation fast. -/
def collectStep (s : Terms E) (p : E × ℤ) : Terms E :=
  if p.2 = 0 then s else
    match s with
    | [] => [p]
    | q::qs =>
      if q.1 = p.1 then
        if q.2 + p.2 = 0 then qs else (q.1, q.2 + p.2)::qs
      else p::q::qs

theorem pair_collectStep (s : Terms E) (p : E × ℤ) (f : E → ℚ) :
    pair (collectStep s p) f = pair s f + (p.2 : ℚ) * f p.1 := by
  by_cases hp : p.2 = 0
  · simp [collectStep,hp]
  · cases s with
    | nil => simp [collectStep,hp]
    | cons q qs =>
      by_cases hkey : q.1 = p.1
      · by_cases hsum : q.2 + p.2 = 0
        · have hc : ((q.2 : ℚ) + (p.2 : ℚ)) = 0 := by exact_mod_cast hsum
          simp only [collectStep,hp,ite_false,hkey,ite_true,hsum,pair_cons]
          calc
            _ = pair qs f + 0 * f p.1 := by ring
            _ = _ := by rw [← hc]; ring
        · simp only [collectStep,hp,ite_false,hkey,ite_true,hsum,pair_cons,Int.cast_add]
          ring
      · simp only [collectStep,hp,ite_false,hkey,pair_cons]; ring

theorem pair_collect (s t : Terms E) (f : E → ℚ) :
    pair (t.foldl collectStep s) f = pair s f + pair t f := by
  induction t generalizing s with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, ih, pair_collectStep, pair_cons]
    ring

omit [DecidableEq E] in
/-- The two Boolean-filtered parts preserve the exact pairing. -/
theorem pair_filter_partition (b : E × ℤ → Bool) (t : Terms E) (f : E → ℚ) :
    pair (t.filter fun p => !(b p)) f + pair (t.filter b) f = pair t f := by
  induction t with
  | nil => simp
  | cons p t ih =>
    cases h : b p <;> simp [h,pair_cons] <;> rw [← ih] <;> ring

/-- Structural binary radix grouping. Even outside the intended finite
box, collisions cannot compromise soundness: the exact key equality is
still checked by `collectStep`. -/
def radixTerms (key : E → Nat) : Nat → Terms E → Terms E
  | 0,t => t
  | n+1,t =>
    radixTerms key n (t.filter fun p => !(Nat.testBit (key p.1) n)) ++
      radixTerms key n (t.filter fun p => Nat.testBit (key p.1) n)

omit [DecidableEq E] in
theorem pair_radixTerms (key : E → Nat) (n : Nat) (t : Terms E) (f : E → ℚ) :
    pair (radixTerms key n t) f = pair t f := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    simp only [radixTerms,pair_append,ih]
    exact pair_filter_partition _ _ _

omit [DecidableEq E] in
theorem pair_filter_nonzero (t : Terms E) (f : E → ℚ) :
    pair (t.filter fun p => p.2 != 0) f = pair t f := by
  induction t with
  | nil => rfl
  | cons p t ih =>
    by_cases h : p.2 = 0 <;> simp [h,ih,pair_cons]

def normalizeTerms (key : E → Nat) (n : Nat) (t : Terms E) : Terms E :=
  (radixTerms key n (t.filter fun p => p.2 != 0)).foldl collectStep []

theorem pair_normalizeTerms (key : E → Nat) (n : Nat)
    (t : Terms E) (f : E → ℚ) :
    pair (normalizeTerms key n t) f = pair t f := by
  rw [normalizeTerms,pair_collect,pair_nil,zero_add,pair_radixTerms,pair_filter_nonzero]

/-- A kernel-checkable zero test implies exact vanishing against all
test fields, without making any claim based on finite sampling. -/
theorem pair_eq_zero_of_normalize (key : E → Nat) (n : Nat)
    (t : Terms E) (h : normalizeTerms key n t = []) (f : E → ℚ) :
    pair t f = 0 := by
  rw [← pair_normalizeTerms key n t f,h,pair_nil]

theorem cochain_eq_of_normalize_sub (key : E → Nat) (n : Nat)
    (s t : Terms E) (h : normalizeTerms key n (s ++ scaleTerms (-1) t) = [])
    (den : ℚ) : cochain s den = cochain t den := by
  funext e
  have hh := pair_eq_zero_of_normalize key n _ h (fun e' => if e'=e then (1:ℚ) else 0)
  simp only [pair_append,pair_scaleTerms,Int.cast_neg,Int.cast_one,neg_one_mul] at hh
  exact congrArg (fun x : ℚ => x / den) (eq_of_sub_eq_zero (by
    simpa [coefficient, ← sub_eq_add_neg] using hh))

end CompactSupport

/-- The four oriented links in the boundary of a positively oriented face. -/
def boundaryTerm (p : FaceZ4 × ℤ) : Terms LinkZ4 :=
  let x := p.1.1
  let i := p.1.2.val.1
  let j := p.1.2.val.2
  let n := p.2
  [((x,i),n),((shiftSiteZ4 x i,j),n),((shiftSiteZ4 x j,i),-n),((x,j),-n)]

/-- Integer-numerator transpose of the actual oriented cubical differential. -/
def boundary (t : Terms FaceZ4) : Terms LinkZ4 := t.flatMap boundaryTerm

theorem pair_boundaryTerm (p : FaceZ4 × ℤ) (a : LinkField ℚ) :
    pair (boundaryTerm p) a = (p.2 : ℚ) * d₁ a p.1 := by
  simp [boundaryTerm,d₁,axisDiff]
  ring

/-- No restriction on the test field or ambient lattice is needed. -/
theorem pair_boundary (t : Terms FaceZ4) (a : LinkField ℚ) :
    pair (boundary t) a = pair t (d₁ a) := by
  rw [boundary,pair_flatMap]
  unfold pair
  congr 1
  apply List.map_congr_left
  intro p _
  exact pair_boundaryTerm p a

/-- Explicit transpose on finitely supported cochains. This formula
agrees with the signed cubical boundary, and vanishes off its finite support. -/
def d₁Transpose (t : Terms FaceZ4) (den : ℚ) : LinkField ℚ :=
  cochain (boundary t) den

theorem d₁Transpose_supported (t : Terms FaceZ4) (den : ℚ) :
    Function.support (d₁Transpose t den) ⊆ ((boundary t).map Prod.fst).toFinset :=
  cochain_supported _ _

/-- Lexicographic key for sorting physical links; the checker soundness
does not depend on any ordering property. -/
def linkCode (p : LinkZ4) : List ℤ :=
  [p.1 0,p.1 1,p.1 2,p.1 3,p.2.val]

/-- The physical key is injective, so concrete equality can be evaluated
by comparison of five integers rather than by an abstract finite-function
decidability proof. -/
theorem linkCode_injective : Function.Injective linkCode := by
  intro p q h
  rcases p with ⟨x,i⟩
  rcases q with ⟨y,j⟩
  simp only [linkCode,List.cons.injEq,Int.ofNat_inj] at h
  rcases h with ⟨h0,h1,h2,h3,hij⟩
  apply Prod.ext
  · funext k
    fin_cases k
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  · exact Fin.ext hij.1

def linkDecEq (p q : LinkZ4) : Decidable (p=q) :=
  decidable_of_iff (linkCode p=linkCode q)
    ⟨(fun h => linkCode_injective h),congrArg linkCode⟩

/-- A compact radix key for the relevant physical box. Its equality
is not trusted outside the box; full equality is always checked. -/
def linkKey (p : LinkZ4) : Nat :=
  let d := fun i : Fin 4 => ((p.1 i + 1) % 8).toNat
  (((d 0 * 8 + d 1) * 8 + d 2) * 8 + d 3) * 4 + p.2.val

def normalizeLinkTerms (t : Terms LinkZ4) : Terms LinkZ4 :=
  @normalizeTerms LinkZ4 linkDecEq linkKey 14 t

theorem pair_normalizeLinkTerms (t : Terms LinkZ4) (f : LinkField ℚ) :
    pair (normalizeLinkTerms t) f = pair t f :=
  @pair_normalizeTerms LinkZ4 linkDecEq linkKey 14 t f

theorem pair_eq_zero_of_normalizeLink (t : Terms LinkZ4)
    (h : normalizeLinkTerms t = []) (f : LinkField ℚ) :
    pair t f = 0 :=
  @pair_eq_zero_of_normalize LinkZ4 linkDecEq linkKey 14 t h f

end TruthMines.Core.MeasureTheory.GaugeTheory.DyadicCochain
