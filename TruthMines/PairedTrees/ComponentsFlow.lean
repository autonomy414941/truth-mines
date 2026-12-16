module

public import TruthMines.PairedTrees.Flux

/-! Component balance implies the existence of an antisymmetric edge flow.
No tree or girth assumption is made on the actual finite matchings. -/

@[expose] public noncomputable section

open scoped Classical
open Finset Matrix
namespace TruthMines.PairedTrees

open scoped ComplexOrder

namespace Population
variable {T A B X Y : Type} {P S : T → Type} [Fintype A] [Fintype B]
  {a : Model A P} {b : Model B S}
variable [Fintype T] [Fintype X] [Fintype Y]

variable (d : Population a b X Y) (ω : d.Config)

/-- Adjacency in the graph of simultaneous steps. -/
def edge (x y : X × Y) : Prop := ∃ s, d.live x s ∧ d.query ω (x, s) = y

/-- The synchronized component of a pair of vertices. -/
def component (x : X × Y) : Finset (X × Y) :=
  univ.filter (Relation.EqvGen (d.edge ω) x)

def divergences : AddSubgroup (X × Y → ℂ) where
  carrier := {f | ∃ F : X × Y → Letter T → ℂ,
    (∀ x s, ¬d.live x s → F x s = 0) ∧
    (∀ x s, d.live x s → F x s + F (d.query ω (x, s)) (rev s) = 0) ∧
    ∀ x, ∑ s, F x s = f x}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro f g ⟨F, hF, kF, tF⟩ ⟨G, hG, kG, tG⟩
    refine ⟨F + G, fun x s hn => ?_, fun x s hx => ?_, fun x => ?_⟩
    · simp [hF _ _ hn, hG _ _ hn]
    · simp only [Pi.add_apply, add_add_add_comm (F x s) (G x s), kF _ _ hx, kG _ _ hx, zero_add]
    · simp [Finset.sum_add_distrib, tF, tG]
  neg_mem' := by
    rintro f ⟨F, hF, kF, tF⟩
    refine ⟨-F, fun x s hn => ?_, fun x s hx => ?_, fun x => ?_⟩
    · simp [hF _ _ hn]
    · simp only [Pi.neg_apply, ← neg_add, kF _ _ hx, neg_zero]
    · simp [tF]

variable {d ω}

def pointMass (x : X × Y) (c : ℂ) : X × Y → ℂ := fun z => if z = x then c else 0

omit [Fintype X] [Fintype Y] in
theorem send_edge {x y : X × Y} (h : d.edge ω x y) (c : ℂ) :
    pointMass x c - pointMass y c ∈ d.divergences ω := by
  obtain ⟨t, ht, rfl⟩ := h
  let y := d.query ω (x, t)
  have hy : d.live y (rev t) := by
    obtain ⟨i, j, h⟩ := ht
    exact ⟨i, j, opposite ω h⟩
  let F : X × Y → Letter T → ℂ := fun z s =>
    (if z = x ∧ s = t then c else 0) - (if z = y ∧ s = rev t then c else 0)
  refine ⟨F, ?_, ?_, ?_⟩
  · intro z s hn
    have ha : ¬ (z = x ∧ s = t) := by rintro ⟨rfl, rfl⟩; exact hn ht
    have hb : ¬ (z = y ∧ s = rev t) := by rintro ⟨rfl, rfl⟩; exact hn hy
    simp [F, ha, hb]
  · intro z s hz
    have h₁ : (d.query ω (z, s) = x ∧ rev s = t) ↔ z = y ∧ s = rev t := by
      constructor
      · rintro ⟨e, he⟩
        refine ⟨?_, by rw [← he, rev_rev]⟩
        unfold y
        rw [← he, ← e, back ω hz]
      · rintro ⟨rfl, rfl⟩
        exact ⟨back ω ht, rev_rev t⟩
    have h₂ : (d.query ω (z, s) = y ∧ rev s = rev t) ↔ z = x ∧ s = t := by
      constructor
      · rintro ⟨e, he⟩
        have hst := congrArg rev he
        rw [rev_rev, rev_rev] at hst
        subst s
        rw [← back ω hz, e, show d.query ω (y, rev t) = x from back ω ht]
        simp
      · rintro ⟨rfl, rfl⟩
        exact ⟨rfl, rfl⟩
    simp only [F, h₁, h₂, sub_add_sub_cancel, sub_self]
  · intro z
    simp [F, pointMass, Finset.sum_sub_distrib, ite_and, y]

end Population

namespace Population
variable {T A B X Y : Type} {P S : T → Type} [Fintype A] [Fintype B]
  {a : Model A P} {b : Model B S}
variable [Fintype T] [Fintype X] [Fintype Y]

variable {d : Population a b X Y} {ω : d.Config}

omit [Fintype X] [Fintype Y] in
theorem send_path {x y : X × Y} (h : Relation.EqvGen (d.edge ω) x y) (c : ℂ) :
    pointMass x c - pointMass y c ∈ d.divergences ω := by
  induction h with
  | rel _ _ he => exact send_edge he c
  | refl => simp
  | symm _ _ _ ih => simpa only [neg_sub] using (d.divergences ω).neg_mem ih
  | trans _ _ _ _ _ ha hb =>
    simpa only [sub_add_sub_cancel] using (d.divergences ω).add_mem ha hb

theorem balance_mem {f : X × Y → ℂ}
    (h : ∀ x, ∑ z ∈ d.component ω x, f z = 0) : f ∈ d.divergences ω := by
  let root := fun x => (Quot.mk (d.edge ω) x).out
  have he (x : X × Y) : Quot.mk (d.edge ω) (root x) = Quot.mk (d.edge ω) x := Quot.out_eq _
  have hsum : ∑ x, pointMass (root x) (f x) = 0 := by
    funext y
    simp only [Finset.sum_apply, pointMass, Pi.zero_apply]
    by_cases hr : root y = y
    · have hiff (x : X × Y) : y = root x ↔ Relation.EqvGen (d.edge ω) y x := by
        constructor
        · intro hy
          apply Quot.eqvGen_exact
          exact (congrArg (Quot.mk (d.edge ω)) hy).trans (he x)
        · intro hp
          exact hr.symm.trans (congrArg Quot.out (Quot.eqvGen_sound hp))
      simp_rw [hiff]
      rw [← Finset.sum_filter]
      exact h y
    · refine sum_eq_zero fun x _ => ite_eq_right ?_
      intro hy
      exact hr ((congrArg Quot.out ((congrArg (Quot.mk (d.edge ω)) hy).trans (he x))).trans hy.symm)
  have hk : ∑ x, pointMass x (f x) = f := by
    funext y
    simp [pointMass]
  have hp := (d.divergences ω).sum_mem (t := univ) (f := fun x => pointMass x (f x) - pointMass (root x) (f x))
    (fun x _ => send_path (Relation.EqvGen.symm _ _ (Quot.eqvGen_exact (he x))) (f x))
  rwa [sum_sub_distrib, hsum, sub_zero, hk] at hp

/-- Summing to zero on every synchronized component suffices to
supply the arbitrary flow used in the analysis of tree exposures. -/
theorem flux_of_balance (α : A → ℂ) (β : B → ℂ)
    (h : ∀ x, ∑ z ∈ d.component ω x, α (d.left z.1) * β (d.right z.2) = 0) :
    ∃ F, d.Flux ω α β F := by
  have hb := balance_mem (f := fun z => α (d.left z.1) * β (d.right z.2)) h
  obtain ⟨F, hi, ho, ht⟩ := (d.divergences ω).neg_mem hb
  refine ⟨F, hi, ho, fun x => ?_⟩
  rw [ht, Pi.neg_apply, add_neg_cancel]

end Population

end TruthMines.PairedTrees
