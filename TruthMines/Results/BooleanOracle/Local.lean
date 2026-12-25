-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.BooleanOracle.Switching

/-!
# From two-sided certificates to low degree

The standard product bound can be proved without a decision-tree datatype.
Read a positive certificate. Whatever the answers, every previously valid
negative certificate must have involved at least one of these variables.
-/

@[expose] public section
namespace TruthMines.Results.BooleanOracle
open Finset
noncomputable section

namespace LocalSum
variable {A : Type} {V : A → Type} {p q : ℕ} {f g : Board V → ℝ}

lemma const (V : A → Type) (p : ℕ) (c : ℝ) : LocalSum V p (fun _ ↦ c) :=
  .atom _ ∅ (by simp) fun _ _ _ ↦ rfl

lemma mono (h : LocalSum V p f) (hp : p ≤ q) : LocalSum V q f := by
  induction h with
  | atom f s hs hf => exact .atom f s (hs.trans hp) hf
  | add _ _ ih ig => exact ih.add ig

lemma sum {U : Type} (s : Finset U) (F : U → Board V → ℝ)
    (h : ∀ u, LocalSum V p (F u)) : LocalSum V p (fun x ↦ ∑ u ∈ s, F u x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using const V p 0
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    exact (h a).add ih

lemma mul_atom (h : LocalSum V q g) (s : Finset A) (hs : s.card ≤ p)
    (hf : ∀ x y : Board V, (∀ a ∈ s, x a = y a) → f x = f y) :
    LocalSum V (p+q) (fun x ↦ f x * g x) := by
  classical
  induction h with
  | atom g t ht hg =>
    refine .atom _ (s ∪ t) ((card_union_le _ _).trans (Nat.add_le_add hs ht)) ?_
    intro x y he
    rw [hf x y (fun a ha ↦ he a (mem_union_left _ ha)),
      hg x y (fun a ha ↦ he a (mem_union_right _ ha))]
  | add _ _ ih ig =>
    simp only [mul_add]
    exact ih.add ig

end LocalSum

namespace Switch

variable {A : Type} [DecidableEq A] {p q : ℕ} {f : Cube A → Bool}

abbrev Local (p : ℕ) (f : Cube A → ℝ) := LocalSum (fun _ : A ↦ Bool) p f

def NegativeQuery (q : ℕ) (f : Cube A → Bool) : Prop :=
  ∀ y, f y = false → WitnessAt q f y

def inside (s : Finset A) (u : ↥s → Bool) (y : Cube A) : Cube A :=
  fun a ↦ if h : a ∈ s then u ⟨a,h⟩ else y a

lemma positive_inside (hp : PositiveQuery p f) (s : Finset A) (u : ↥s → Bool) :
    PositiveQuery p (fun y ↦ f (inside s u y)) := by
  intro y hy
  obtain ⟨t,ht,hc⟩ := hp _ hy
  refine ⟨t,ht,fun z hz ↦ hc _ ?_⟩
  intro a ha
  simp [inside,hz a ha]

lemma negative_inside (hq : NegativeQuery (q+1) f) {s : Finset A} {x : Cube A}
    (hx : f x = true) (hs : ∀ z, (∀ a ∈ s, x a = z a) → f x = f z)
    (u : ↥s → Bool) : NegativeQuery q (fun y ↦ f (inside s u y)) := by
  intro y hy
  obtain ⟨t,ht,hc⟩ := hq _ hy
  have hn : ¬ Disjoint t s := by
    intro hd
    let z : Cube A := fun a ↦ if a ∈ s then x a else inside s u y a
    have hh := hs z (fun a ha ↦ by simp [z,ha])
    have hh' := hc z (fun a ha ↦ by simp [z,disjoint_left.mp hd ha])
    exact Bool.noConfusion (hx.symm.trans (hh.trans (hh'.symm.trans hy)))
  have hlt : (t \ s).card < t.card := by
    apply card_lt_card
    refine ⟨sdiff_subset,fun h ↦ hn (disjoint_left.mpr ?_)⟩
    intro a ha hs'
    exact (mem_sdiff.mp (h ha)).2 hs'
  refine ⟨t \ s,by omega,fun z hz ↦ hc _ ?_⟩
  intro a ha
  by_cases he : a ∈ s
  · simp [inside,he]
  · simp [inside,he,hz a (mem_sdiff.mpr ⟨ha,he⟩)]

lemma local_split {s : Finset A} (hs : s.card ≤ p)
    (h : ∀ u : ↥s → Bool, Local q (fun x ↦ yes (f (inside s u x)))) :
    Local (p+q) (fun x ↦ yes (f x)) := by
  classical
  let proj (x : Cube A) (a : ↥s) := x a.val
  let g (u : ↥s → Bool) (x : Cube A) : ℝ := if proj x = u then 1 else 0
  have he : (fun x ↦ yes (f x)) =
      fun x ↦ ∑ u : ↥s → Bool, g u x * yes (f (inside s u x)) := by
    funext x
    have hp : inside s (proj x) x = x := by
      funext a
      by_cases ha : a ∈ s <;> simp [inside,ha,proj]
    simp [g,ite_mul,hp]
  rw [he]
  apply LocalSum.sum
  intro u
  apply (h u).mul_atom s hs
  intro x y hy
  have ep : proj x = proj y := funext (fun a ↦ hy a a.property)
  simp only [g,ep]

theorem cert_local (hp : PositiveQuery p f) (hq : NegativeQuery q f) :
    Local (p*q) (fun x ↦ yes (f x)) := by
  induction q generalizing f with
  | zero =>
    by_cases he : ∃ y, f y = false
    · obtain ⟨y,hy⟩ := he
      obtain ⟨s,hs,hc⟩ := hq y hy
      have hh : s = ∅ := card_eq_zero.mp (by omega)
      refine .atom _ ∅ (by simp) ?_
      intro a b _
      rw [← hc a (by simp [hh]), ← hc b (by simp [hh])]
    · push Not at he
      have htrue (x : Cube A) : f x = true := by simpa using he x
      simp only [htrue]
      exact LocalSum.const _ _ _
  | succ q ih =>
    by_cases he : ∃ x, f x = true
    · obtain ⟨x,hx⟩ := he
      obtain ⟨s,hs,hc⟩ := hp x hx
      rw [Nat.mul_succ, Nat.add_comm]
      exact local_split hs (fun u ↦ ih (positive_inside hp s u) (negative_inside hq hx hc u))
    · push Not at he
      have hfalse (x : Cube A) : f x = false := by simpa using he x
      simp only [hfalse]
      exact LocalSum.const _ _ _

end Switch
end
end TruthMines.Results.BooleanOracle
