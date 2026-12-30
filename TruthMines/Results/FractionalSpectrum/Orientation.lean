module

public import TruthMines.Results.FractionalSpectrum.Marked
public import TruthMines.Results.FractionalSpectrum.Pullback
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Within each fiber of the output and the input site word,
orient the pairs toward the common token, when one is forced. -/

@[expose] public noncomputable section

open scoped Classical Matrix
open Finset Matrix
open TruthMines.Core.LinearAlgebra.PSDProducts TruthMines.Core.Combinatorics.Pentagon TruthMines.Core.Combinatorics.PentagonKernel
namespace TruthMines.Results.FractionalSpectrum

variable {d n a b : ℕ}

def forced (s : Finset (Pair d)) (t : Token d) :=
  ∀ q, (∀ p ∈ s, Meet p q) → Has q t

def orient (s : Finset (Pair d)) (p : Pair d) : Oriented d :=
  if forced s p.val.1 then p.val else p.val.swap

theorem orient_cases (s : Finset (Pair d)) (p : Pair d) :
    orient s p = p.val ∨ orient s p = p.val.swap := by
  unfold orient
  split <;> simp

theorem orient_ne (s : Finset (Pair d)) (p : Pair d) :
    (orient s p).1 ≠ (orient s p).2 := by
  rcases orient_cases s p with e|e <;> rw [e]
  · exact p.property
  · exact Ne.symm p.property

theorem orient_has (s : Finset (Pair d)) {p : Pair d} {t : Token d} (h : Has p t) :
    (orient s p).1 = t ∨ (orient s p).2 = t := by
  rcases orient_cases s p with e|e <;> rw [e]
  · exact h
  · exact h.symm

def Cross (s t : Finset (Pair d)) := ∀ p ∈ s, ∀ q ∈ t, Meet p q

theorem orient_forced {s : Finset (Pair d)} (hs : 8 < #s) (hi : Cross s s)
    {p : Pair d} (hp : p ∈ s) : forced s (orient s p).1 := by
  unfold orient
  split
  next h => exact h
  next h =>
    obtain ⟨i,hi'⟩ := center hs hi
    have e : p.val.2 = i := (hi' p (fun q hq => hi q hq p hp)).resolve_left
      (fun he => h (he.symm ▸ hi'))
    change forced s p.val.2
    rw [e]
    exact hi'

theorem orient_agree {s t : Finset (Pair d)} (hs : 8 < #s) (ht : 8 < #t)
    (hi : Cross s s) (hj : Cross t t) (h : Cross s t)
    {p q : Pair d} (hp : p ∈ s) (hq : q ∈ t) :
    (orient s p).1 = (orient t q).1 := by
  have a := orient_forced hs hi hp
  have b := orient_forced ht hj hq
  by_contra hn
  have sub : t.image Subtype.val ⊆ both (orient s p).1 (orient t q).1 := by
    intro x hx
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hx
    exact mem_both hn (a r (fun u hu => h u hu r hr)) (b r (fun u hu => hj u hu r hr))
  have p' := (card_le_card sub).trans (both_le _ _)
  rw [card_image_of_injective _ Subtype.val_injective] at p'
  omega

def penalty (s : Finset (Pair d)) : ℝ := if 8 < #s then 1 else 100

theorem penalty_ge (s : Finset (Pair d)) : 1 ≤ penalty s := by
  unfold penalty
  split <;> norm_num

theorem orient_bound {s t : Finset (Pair d)}
    (hi : Cross s s) (hj : Cross t t) (h : Cross s t)
    {p q : Pair d} (hp : p ∈ s) (hq : q ∈ t) :
    1 ≤ penalty s * hitsMatrix d (orient s p) (orient t q) * penalty t := by
  obtain ⟨i,hpi,hqi⟩ := h p hp q hq
  have hb := hits_meet (orient_has s hpi) (orient_has t hqi)
  unfold penalty
  split_ifs with hs ht
  · simpa only [one_mul,mul_one] using hits_agree (orient_agree hs ht hi hj h hp hq)
  all_goals linarith

abbrev Key (d b n : ℕ) := Output d b n × Word Site n

variable (f : Input d a n → Output d b n)

def key (x : Input d a n) : Key d b n := (f x,outer x)
def fiber (z : Key d b n) := univ.filter (fun x => key f x = z)
def family (z : Key d b n) (i : Fin n) := (fiber f z).image (fun x => inner x i)

theorem inner_mem (x : Input d a n) (i : Fin n) : inner x i ∈ family f (key f x) i :=
  mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,rfl⟩)

theorem family_cross (hf : Reflects f) {z w : Key d b n} (h : Compatible z.1 w.1)
    {i : Fin n} (he : z.2 i = w.2 i) : Cross (family f z i) (family f w i) := by
  intro p hp q hq
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hq
  have a := (mem_filter.mp hx).2
  have b := (mem_filter.mp hy).2
  subst z w
  exact hf.same h he

theorem family_self (hf : Reflects f) (z : Key d b n) (i : Fin n) :
    Cross (family f z i) (family f z i) := family_cross f hf (.self _) rfl

def mark (x : Input d a n) : Word (Marked d) n := fun i =>
  (outer x i, orient (family f (key f x) i) (inner x i))

def fine (z : Key d b n) := ∏ i, penalty (family f z i)

def weight (x : Input d a n) := fine f (key f x)

theorem weight_ge (x : Input d a n) : 1 ≤ weight f x := by
  unfold weight fine
  exact one_le_prod₀ fun i _ => penalty_ge (family f (key f x) i)

theorem matching_letters (hf : Reflects f) {x y : Input d a n} (h : Compatible (f x) (f y))
    (i : Fin n) :
    (if outer x i = outer y i then 1 else beta / d) ≤
      penalty (family f (key f x) i) * test d (mark f x i) (mark f y i) *
        penalty (family f (key f y) i) := by
  split
  next he =>
    rw [test_eq _ _ he]
    exact orient_bound (family_self f hf _ _) (family_self f hf _ _)
      (family_cross f hf h he) (inner_mem f _ _) (inner_mem f _ _)
  next hn =>
    have hn' := ((hf x y h).2 i).resolve_left fun e => hn e.1
    rw [test_near _ _ hn']
    have hp : 0 ≤ beta / d := div_nonneg beta_pos.le (Nat.cast_nonneg _)
    have h₁ := le_mul_of_one_le_left hp (penalty_ge (family f (key f x) i))
    exact h₁.trans (le_mul_of_one_le_right (hp.trans h₁) (penalty_ge _))

end TruthMines.Results.FractionalSpectrum
