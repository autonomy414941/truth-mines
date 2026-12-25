module

public import TruthMines.Results.SevenQuadratics.ModSpan
public import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
public import Mathlib.Tactic.Abel

/-!
# Counting collisions of sums of three rank-one matrices

The three columns of differences satisfy two linear vector relations.
A large scalar annihilator increases the multiplicity over each second
vector, but decreases the number of possible second vectors.
-/

@[expose] public section

open Finset
open scoped Classical Pointwise
noncomputable section

namespace TruthMines.Results.SevenQuadratics

variable {q K H : ℕ} [NeZero q] {Q : Form} {S : I → Finset (Plane (ZMod q))}

abbrev Triple (R : Type) := Param R × Param R × Param R

def Spaced (H : ℕ) (r s t : ZMod q) : Prop :=
  cost (s-t) ≤ H ∧ cost (t-r) ≤ H ∧ cost (s-r) ≤ H

def Vanishes (x y z : Param (ZMod q)) : Prop :=
  x.2 + y.2 + z.2 = 0 ∧ x.1 • x.2 + y.1 • y.2 + z.1 • z.2 = 0

omit [NeZero q] in
lemma Vanishes.relations {x y z : Param (ZMod q)} (h : Vanishes x y z) :
    (y.1 - z.1) • y.2 = (z.1 - x.1) • x.2 ∧
    (z.1 - y.1) • z.2 = (y.1 - x.1) • x.2 := by
  constructor
  · have hh := congrArg (fun v ↦ z.1 • v) h.1
    simp only [smul_add, smul_zero] at hh
    simp only [sub_smul]
    calc
      _ = (x.1 • x.2 + y.1 • y.2 + z.1 • z.2) -
            (z.1 • x.2 + z.1 • y.2 + z.1 • z.2) + (z.1 • x.2 - x.1 • x.2) := by abel
      _ = _ := by rw [h.2, hh]; simp
  · have hh := congrArg (fun v ↦ y.1 • v) h.1
    simp only [smul_add, smul_zero] at hh
    simp only [sub_smul]
    calc
      _ = (x.1 • x.2 + y.1 • y.2 + z.1 • z.2) -
            (y.1 • x.2 + y.1 • y.2 + y.1 • z.2) + (y.1 • x.2 - x.1 • x.2) := by abel
      _ = _ := by rw [h.2, hh]; simp

lemma count_at_vector (hQ : Q.Generic) (hS : ∀ i, Thin (S i) K)
    {α : Type} (f : α → Param (ZMod q)) {u : Finset α}
    (hu : ∀ p ∈ u, Allowed Q S (f p)) (v : V (ZMod q))
    (hv : ∀ p ∈ u, (f p).2 = v) :
    #(u.image f) ≤ ann v * (Q.height * K ^ 3) := by
  have ha (p) (hp : p ∈ u.image f) : p.2 = v := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    exact hv x hx
  refine le_trans (count_inj Prod.fst (t := (u.image f).image Prod.fst)
    (fun p hp ↦ mem_image_of_mem _ hp) (fun p hp w hw he ↦ Prod.ext he
      ((ha p hp).trans (ha w hw).symm))) ?_
  apply numerator_count hQ hS
  intro r hr
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hr
  rw [← ha p hp, Prod.mk.eta]
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
  exact hu x hx

lemma two_directions (hQ : Q.Generic) (hS : ∀ i, Thin (S i) K)
    (x : Param (ZMod q)) {u : Finset (Param (ZMod q) × Param (ZMod q))}
    (hy : ∀ p ∈ u, Allowed Q S p.1) (hz : ∀ p ∈ u, Allowed Q S p.2)
    (hg : ∀ p ∈ u, Spaced H x.1 p.1.1 p.2.1)
    (hv : ∀ p ∈ u, Vanishes x p.1 p.2) :
    #u ≤ H ^ 8 * (Q.height * K ^ 3) ^ 2 * q * ann x.2 := by
  let T := u.image fun p ↦ p.1.2
  have hT : #T ≤ H ^ 6 * #(line x.2) := by
    apply near_line
    intro e he
    obtain ⟨p,hp,rfl⟩ := mem_image.mp he
    exact ⟨_, (hg p hp).1, mem_image.mpr
      ⟨_, mem_univ _, (hv p hp).relations.1.symm⟩⟩
  let c := H * ann x.2 * (Q.height * K ^ 3)
  have hc : #u ≤ c ^ 2 * #T := by
    apply count (s := u) (t := T) (fun p ↦ p.1.2) (fun p hp ↦ mem_image_of_mem (fun z ↦ z.1.2) hp)
    intro e _ w hw he
    obtain h|⟨p,hp⟩ := w.eq_empty_or_nonempty
    · simp [h]
    have hrel := (hv p (hw hp)).relations
    have hgap := hg p (hw hp)
    have h1 : #(w.image Prod.fst) ≤ c := by
      refine le_trans (count_at_vector hQ hS Prod.fst
        (fun a ha ↦ hy a (hw ha)) p.1.2 ?_) ?_
      · exact fun a ha ↦ (he a ha).trans (he p hp).symm
      exact Nat.mul_le_mul_right _ (ann_compare hrel.1 hgap.2.1)
    have h2 : #(w.image Prod.snd) ≤ c := by
      refine le_trans (count_at_vector hQ hS Prod.snd
        (fun a ha ↦ hz a (hw ha)) p.2.2 ?_) ?_
      · intro a ha
        have h1' := (hv a (hw ha)).1
        rw [he a ha, ← he p hp] at h1'
        exact add_left_cancel (h1'.trans (hv p (hw hp)).1.symm)
      exact Nat.mul_le_mul_right _ (ann_compare hrel.2 hgap.2.2)
    calc
      _ ≤ #(w.image Prod.fst ×ˢ w.image Prod.snd) :=
        card_le_card fun a ha ↦ mem_product.mpr ⟨mem_image_of_mem _ ha, mem_image_of_mem _ ha⟩
      _ ≤ c ^ 2 := by rw [card_product, sq]; exact Nat.mul_le_mul h1 h2
  calc
    _ ≤ c ^ 2 * (H ^ 6 * #(line x.2)) := hc.trans (Nat.mul_le_mul_left _ hT)
    _ = H ^ 8 * (Q.height * K ^ 3) ^ 2 * (ann x.2 * #(line x.2)) * ann x.2 := by
      unfold c; ring
    _ ≤ _ := by gcongr; exact ann_line x.2

lemma count_directions (hQ : Q.Generic) (hS : ∀ i, Thin (S i) K)
    {u : Finset (Triple (ZMod q))} (hx : ∀ p ∈ u, Allowed Q S p.1)
    (hy : ∀ p ∈ u, Allowed Q S p.2.1) (hz : ∀ p ∈ u, Allowed Q S p.2.2)
    (hg : ∀ p ∈ u, Spaced H p.1.1 p.2.1.1 p.2.2.1)
    (hv : ∀ p ∈ u, Vanishes p.1 p.2.1 p.2.2) :
    #u ≤ H ^ 8 * (Q.height * K ^ 3) ^ 2 * (K * Q.height * #q.divisors) ^ 2 * q ^ 3 := by
  let m := H ^ 8 * (Q.height * K ^ 3) ^ 2 * q
  let T := u.image Prod.fst
  have hT (x) (hx' : x ∈ T) : Allowed Q S x := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx'
    exact hx p hp
  have hb : ∑ x ∈ T, ann x.2 ≤ (K * Q.height * #q.divisors) ^ 2 * q ^ 2 :=
    weighted_pair hQ (show (0 : I) ≠ 1 by decide) (fun p hp ↦ (hT p hp).1) (hS 0)
      (fun p hp ↦ (hT p hp).2 0) (hS 1) (fun p hp ↦ (hT p hp).2 1)
  calc
    _ = ∑ _ ∈ u, (1 : ℕ) := by simp
    _ ≤ ∑ x ∈ T, m * ann x.2 := by
      apply sum_count Prod.fst (fun p hp ↦ mem_image_of_mem _ hp)
      intro x _ v hv' he
      simp only [sum_const, smul_eq_mul, mul_one]
      refine le_trans (count_inj Prod.snd (t := v.image Prod.snd)
        (fun p hp ↦ mem_image_of_mem _ hp) (fun p hp w hw ↦
          Prod.ext ((he p hp).trans (he w hw).symm))) ?_
      apply two_directions hQ hS
      · intro z h
        obtain ⟨p,hp,rfl⟩ := mem_image.mp h
        exact hy p (hv' hp)
      · intro z h
        obtain ⟨p,hp,rfl⟩ := mem_image.mp h
        exact hz p (hv' hp)
      · intro z h
        obtain ⟨p,hp,rfl⟩ := mem_image.mp h
        rw [← he p hp]
        exact hg p (hv' hp)
      · intro z h
        obtain ⟨p,hp,rfl⟩ := mem_image.mp h
        rw [← he p hp]
        exact hv p (hv' hp)
    _ ≤ m * ((K * Q.height * #q.divisors) ^ 2 * q ^ 2) := by
      rw [← mul_sum]; exact Nat.mul_le_mul_left _ hb
    _ = _ := by unfold m; ring

end TruthMines.Results.SevenQuadratics
