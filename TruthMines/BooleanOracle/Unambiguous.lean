-- SPDX-License-Identifier: MIT
module

public import TruthMines.BooleanOracle.Paths

/-!
# Differences of unambiguous predicates

Use the certificates of the complete bounded problem, with the actual
binary input and its length guard. A reduction to this problem is
unambiguous when there is at most one accepting certificate on its image.
The row predicate is considered on pairs of arbitrary binary strings.
-/

@[expose] public section
namespace TruthMines.BooleanOracle.Oracle.Stack
noncomputable section

def cert (A : Table) (x w : Key) : Prop :=
  (Request.parse x).need ≤ x.1 ∧ witness A (Request.parse x) w

def Unambiguous (p : Key → Prop) : Prop := ∀ u v, p u → p v → u = v

/-- Unambiguity concerns the fixed verifier on the image of the reduction.
For program requests it requires a zero at each unused choice position.
The correspondence with ordinary machine paths is discussed in Details.md. -/
def UP (A : Table) : Family := {X | ∃ e : MapExpr, ∀ x,
  X x = K A (e.apply seeds x) ∧ Unambiguous (cert A (e.apply seeds x))}

def OneProjection (A : Table) (X : Language) : Prop :=
  ∃ b : Bool, ∀ x : Key,
    (∀ y, Unambiguous (cert A (Request.row b x y).encode)) ∧
    (X x = true ↔ ∃ y : Key, y.1 ≤ x.1 ∧ K A (Request.row b x y).encode = false) ∧
    Unambiguous (fun y ↦ K A (Request.row b x y).encode = false)

variable {A : Table}

theorem cert_bounded {w x : Key} (h : cert A x w) : w.1 ≤ x.1 :=
  (witness_length A _ h.2).trans h.1

theorem cert_iff (ha : Valid (tagged universal) A) (x : Key) :
    K A x = true ↔ ∃ w : Key, w.1 ≤ x.1 ∧ cert A x w := by
  change inner universal x A = true ↔ _
  unfold inner
  split
  · rename_i h
    rw [witness_iff ha]
    exact ⟨fun ⟨w,hw⟩ ↦ ⟨w,cert_bounded ⟨h,hw⟩,h,hw⟩,fun ⟨w,_,hw⟩ ↦ ⟨w,hw.2⟩⟩
  · rename_i h
    simp [cert,h]

lemma cert_at (A : Table) (q : Request) (w : Key) : cert A q.encode w ↔ witness A q w := by
  simp [cert,q.enough]

lemma slot_unambiguous (ha : Valid (tagged universal) A) (z : Key) (b : Bool) :
    Unambiguous (cert A (Request.cell z b).encode) := by
  intro u v hu hv
  rw [cert_at,witness] at hu hv
  exact serial_eq (hu.1.trans hv.1.symm) ((ha.orderly _).2 _ _ hu.2 hv.2)

lemma row_unambiguous (ha : Valid (tagged universal) A) (b : Bool) (x y : Key) :
    Unambiguous (cert A (Request.row b x y).encode) := by
  intro u v hu hv
  rw [cert_at,witness] at hu hv
  exact serial_eq (hu.1.trans hv.1.symm) ((ha.row_accept b x y).2.2 _ _ hu.2 hv.2)

lemma slots_UP (ha : Valid (tagged universal) A) : slots seeds A ⊆ UP A := by
  rintro X ⟨e,b,he⟩
  refine ⟨.cell e b,fun x ↦ ⟨?_,slot_unambiguous ha _ _⟩⟩
  exact (he x).trans (inner_cell universal A _ _).symm

lemma UP_inner (A : Table) : UP A ⊆ innerClass seeds universal A := by
  rintro X ⟨e,he⟩
  exact ⟨e,fun x ↦ (he x).1⟩

theorem difference_UP (ha : Valid (tagged universal) A) :
    Difference (UP A) = headerClass seeds universal A :=
  ha.intermediate seeds (slots_UP ha) (UP_inner A)

theorem projection_bit (ha : Valid (tagged universal) A) {X : Language} (b : Bool)
    (h : ∀ x, X x = true ↔ b = tally A x) : OneProjection A X := by
  refine ⟨b,fun x ↦ ⟨row_unambiguous ha b x,(h x).trans (ha.tally_test x b),?_⟩⟩
  obtain ⟨u,_,hu⟩ := ha.suffix x
  intro y z hy hz
  change inner universal (Request.row b x y).encode A = false at hy
  change inner universal (Request.row b x z).encode A = false at hz
  rw [inner_row,hu] at hy hz
  exact hy.2.trans hz.2.symm

theorem projections (ha : Valid (tagged universal) A) :
    OneProjection A (tally A) ∧ OneProjection A (complement (tally A)) :=
  ⟨projection_bit ha true (fun _ ↦ eq_comm),
    projection_bit ha false (fun x ↦ by cases h : tally A x <;> simp [complement,h])⟩

end
end TruthMines.BooleanOracle.Oracle.Stack
