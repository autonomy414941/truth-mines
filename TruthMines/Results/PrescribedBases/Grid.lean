module

public import TruthMines.Results.PrescribedBases.Safe
public import TruthMines.Results.FixedOrderBases.LiftColumns

/-! # A matching on each full bucket -/

@[expose] public section

open Finset TruthMines.Results.FixedOrderBases TruthMines.Results.CyclicTripleBasis
open scoped Classical

namespace TruthMines.Results.PrescribedBases

variable {V S H T : Type} {q h b : ℕ}

noncomputable def base (b : ℕ) (r : ZMod q) : ZMod q := ↑(r.val * b)

def FullBucket (P : ZMod q → Prop) (b : ℕ) (r : ZMod q) : Prop :=
  r.val * b + b ≤ q ∧ ∀ j : Fin b, P (base b r + j.val)

lemma cell_val [NeZero q] {P : ZMod q → Prop} {r : ZMod q} (hr : FullBucket P b r)
    (j : Fin b) : (base b r + j.val).val = r.val * b + j.val := by
  rw [base, ← Nat.cast_add, ZMod.val_natCast, Nat.mod_eq_of_lt]
  exact (Nat.add_lt_add_left j.isLt _).trans_le hr.1

lemma same_bucket [NeZero q] {P : ZMod q → Prop} {r s : ZMod q}
    (hr : FullBucket P b r) (hs : FullBucket P b s) {i j : Fin b}
    (he : base b r + i.val = base b s + j.val) : r = s := by
  have ha := congrArg ZMod.val he
  rw [cell_val hr, cell_val hs] at ha
  apply ZMod.val_injective
  have hh (a c : ℕ) (k l : Fin b) (h : a * b + k.val = c * b + l.val) : a ≤ c := by
    by_contra! h'
    have hm := Nat.mul_le_mul_right b (Nat.succ_le_of_lt h')
    rw [Nat.succ_mul] at hm
    omega
  exact le_antisymm (hh _ _ _ _ ha) (hh _ _ _ _ ha.symm)

structure Grid (V S H : Type) [Fintype H] (q b : ℕ) where
  ok : ZMod q → Prop
  point : V → ZMod q
  edge : ZMod q → Fin b × S → H ↪ V
  represents : ∀ r, FullBucket ok b r → ∀ e, ∑ i, point (edge r e i) = base b r + e.1.val
  matching : ∀ r, FullBucket ok b r → Function.Injective (fun y : (Fin b × S) × H =>
    edge r y.1 y.2)
  unique : ∀ s, FullBucket ok b s → ∀ e r, FullBucket ok b r →
    (∀ i, ∃ f j, edge s e i = edge r f j) → s = r

namespace Buckets

theorem grid [Fintype H] (hh : 2 ≤ h) (b : ℕ) (B : Layer T h) (t : Choice B)
    (e : H ≃ Fin h) :
    ∃ D : Grid (B.join B).Vertex (Band T h) H (B.q * B.q) b, D.ok = usable B b t := by
  let C := B.join B
  let P := usable B b t
  have hu (s : Marks B) (p : Tag T h b) :
      ∃ x, FullBucket P b s → place B t p.2 x = base b s + p.1.val ∧ ¬fails B b t (p.2,x) := by
    by_cases hs : FullBucket P b s
    · obtain ⟨x, hx⟩ := hs.2 p.1 p.2
      exact ⟨x, fun _ => hx⟩
    · exact ⟨Classical.arbitrary _, fun h => (hs h).elim⟩
  choose y hy using hu
  refine ⟨⟨P, fun v => step (-t.2) * C.point t.1 v,
    fun s p => C.edge e p.2 (y s p), ?_, ?_, ?_⟩, rfl⟩
  · intro s hs p
    rw [← mul_sum, C.represents]
    exact (hy s p hs).1
  · rintro s hs ⟨p, i⟩ ⟨p', j⟩ he
    have hp : p = p' := matching hh (r := p) (q := p') (y := y s)
      (hy s p hs).2 (fun a => (hy s a hs).1) e he
    subst p'
    exact Prod.ext rfl ((C.edge e p.2 (y s p)).injective he)
  · intro s hs p r hr hedge
    obtain ⟨j, hj⟩ := unique hh (r := p) (y := y r) (hy s p hs).2
      (fun a => (hy r a hr).1) e hedge
    exact same_bucket hs hr ((hy s p hs).1.symm.trans hj)

end Buckets

end TruthMines.Results.PrescribedBases
