-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.BooleanOracle.Finite
public import TruthMines.Results.BooleanOracle.Approximation

/-!
# Wires for the reference computation

Keep a bundle of direct answers and a copy of all location comparisons.
Each round first appends every existential test, then updates one layer of
direct answers. Unwritten cells read as zero. At every boundary the probe
may be any existential test or the negation of any header.
-/

@[expose] public section
namespace TruthMines.Results.BooleanOracle
open Finset Switch
noncomputable section

section Queries
variable {U V : Type} {f g : Cube U → Bool} {k m : ℕ}

lemma FullQuery.up (h : FullQuery k f) (hk : k ≤ m) : FullQuery m f := by
  intro x
  obtain ⟨s,hs,hc⟩ := h x
  exact ⟨s,hs.trans hk,hc⟩

lemma PositiveQuery.up (h : PositiveQuery k f) (hk : k ≤ m) : PositiveQuery m f := by
  intro x hx
  obtain ⟨s,hs,hc⟩ := h x hx
  exact ⟨s,hs.trans hk,hc⟩

lemma FullQuery.pos (h : FullQuery k f) : PositiveQuery k f := fun x _ ↦ h x

lemma projection (a : U) : FullQuery 1 (fun x : Cube U ↦ x a) := by
  intro x
  exact ⟨{a},by simp,fun y hy ↦ hy a (by simp)⟩

lemma FullQuery.map (h : FullQuery k f) (b : Bool → Bool) :
    FullQuery k (fun x ↦ b (f x)) := by
  intro x
  obtain ⟨s,hs,hc⟩ := h x
  exact ⟨s,hs,fun y hy ↦ congrArg b (hc y hy)⟩

lemma FullQuery.and (h : FullQuery k f) (hg : FullQuery m g) :
    FullQuery (k+m) (fun x ↦ f x && g x) := by
  classical
  intro x
  obtain ⟨s,hs,hc⟩ := h x
  obtain ⟨t,ht,hd⟩ := hg x
  refine ⟨s ∪ t,(card_union_le _ _).trans (Nat.add_le_add hs ht),fun y hy ↦ ?_⟩
  change (f x && g x) = (f y && g y)
  rw [hc y (fun a ha ↦ hy a (mem_union_left _ ha)),hd y (fun a ha ↦ hy a (mem_union_right _ ha))]

lemma FullQuery.wire (h : FullQuery k f) (a : U → V) :
    FullQuery k (fun x : Cube V ↦ f (fun u ↦ x (a u))) := by
  intro x
  have h1 := (h (fun u ↦ x (a u))).substitute
    (D := fun u z ↦ z (a u)) (x := x) (fun u ↦ projection (a u) x)
  simpa only [mul_one] using h1

lemma PositiveQuery.wire (h : PositiveQuery k f) (a : U → V) :
    PositiveQuery k (fun x : Cube V ↦ f (fun u ↦ x (a u))) := by
  have h1 := compose_positive (D := fun u (z : Cube V) ↦ z (a u)) h (fun u ↦ projection (a u))
  simpa only [mul_one] using! h1

end Queries

namespace Wires
variable {I H W Q : Type} {T : ℕ} {C : Checks I H W Q} {G : Headers I H W Q}

abbrev Bundle (I H W : Type) := Addr I H W ⊕ Addr I H W
abbrev Port (I H W Q : Type) := Bundle I H W ⊕ Q

def extend (C : Checks I H W Q) : Gates (Bundle I H W) (Port I H W Q)
  | .inl a => fun v ↦ v a
  | .inr q => fun v ↦ C q (fun a ↦ v (.inl a))

def port : Addr I H W ⊕ Q → Port I H W Q
  | .inl a => .inl (.inl a)
  | .inr q => .inr q

def header (G : Headers I H W Q) (h : H) (v : Cube (Port I H W Q)) :=
  G h (fun a ↦ v (port a))

def update (r : H → ℕ) (n : ℕ) (G : Headers I H W Q) :
    Gates (Port I H W Q) (Bundle I H W)
  | .inr a => fun v ↦ v (.inl (.inr a))
  | .inl a => match a.1 with
    | .inl _ => fun v ↦ v (.inl (.inl a))
    | .inr (h,q) => if r h = n then
        fun v ↦ refSlot (header G h v) q && v (.inl (.inr a))
      else fun v ↦ v (.inl (.inl a))

def readout (G : Headers I H W Q) : Q ⊕ H → Cube (Port I H W Q) → Bool
  | .inl q => fun v ↦ v (.inr q)
  | .inr h => fun v ↦ !header G h v

lemma short_extend (hu : Short T C G) (a : Port I H W Q) :
    PositiveQuery (T+1) (extend C a) := by
  cases a with
  | inl a => exact ((projection a).up (Nat.succ_pos T)).pos
  | inr q => exact ((hu.checks q).wire Sum.inl).up (Nat.le_succ T)

lemma short_header (hu : Short T C G) (h : H) : FullQuery T (header G h) :=
  (hu.headers h).wire port

lemma short_update (hu : Short T C G) (r : H → ℕ) (n : ℕ) (a : Bundle I H W) :
    PositiveQuery (T+1) (update r n G a) := by
  rcases a with ⟨j|⟨h,q⟩,w⟩|a
  · exact ((projection _).up (Nat.succ_pos T)).pos
  · by_cases he : r h = n
    · simp only [update,he,ite_true]
      exact (((short_header hu h).map (fun b ↦ refSlot b q)).and (projection _)).pos
    · simp only [update,he,ite_false]
      exact ((projection _).up (Nat.succ_pos T)).pos
  · exact ((projection _).up (Nat.succ_pos T)).pos

lemma short_readout (hu : Short T C G) (a : Q ⊕ H) :
    FullQuery (T+1) (readout G a) := by
  cases a with
  | inl q => exact (projection _).up (Nat.succ_pos T)
  | inr h => exact ((short_header hu h).map Bool.not).up (Nat.le_succ T)

def run (r : H → ℕ) (C : Checks I H W Q) (G : Headers I H W Q) :
    ℕ → Cube (Bundle I H W) → Cube (Bundle I H W)
  | 0 => id
  | n+1 => fun x a ↦ update r n G a (fun u ↦ extend C u (run r C G n x))

def output (r : H → ℕ) (C : Checks I H W Q) (G : Headers I H W Q)
    (j : ℕ) (a : Q ⊕ H) (x : Cube (Bundle I H W)) :=
  readout G a (fun u ↦ extend C u (run r C G j x))

variable [Fintype I] [Fintype H] [Fintype W] [Fintype Q]

lemma through (hu : Short T C G) (r : H → ℕ) (n : ℕ)
    {m : ℕ} {g : Cube (Bundle I H W) → Bool}
    (h : Shallow (T+1) (Fintype.card (Port I H W Q)) m g) :
    Shallow (T+1) (Fintype.card (Port I H W Q)) (2*n+m)
      (fun x ↦ g (run r C G n x)) := by
  induction n generalizing m g with
  | zero => simpa only [Nat.mul_zero,zero_add,run,id_eq] using h
  | succ n ih =>
    have hb : Fintype.card (Bundle I H W) ≤ Fintype.card (Port I H W Q) := by
      unfold Port
      rw [Fintype.card_sum (α := Bundle I H W) (β := Q)]; omega
    have h2 := Shallow.step (F := extend C) le_rfl (short_extend hu)
      (Shallow.step hb (short_update hu r n) h)
    rw [show 2*(n+1)+m = 2*n+(m+1+1) by omega]
    exact ih h2

lemma shallow (hu : Short T C G) (r : H → ℕ) {J : ℕ} (j : Test J Q H) :
    Shallow (T+1) (Fintype.card (Port I H W Q)) (2*J+1) (output r C G j.1.val j.2) := by
  have hh := Shallow.step (n := 0) (M := Fintype.card (Port I H W Q))
    le_rfl (short_extend hu) (.out (short_readout hu j.2))
  exact (through hu r j.1.val hh).mono (by omega)

end Wires
end
end TruthMines.Results.BooleanOracle
