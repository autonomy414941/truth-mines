module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SheetSwitch

/-!
# An obstruction to switching is a closed walk of odd sheet parity

The definition permits non-nearest-neighbor interactions, hyperedges,
and a one-step obstruction at two occurrences of a single site.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory.SheetSwitch.System

variable {I J X : Type*} {E : J → Type*} (A : System X I J E) (S : Finset J)

inductive Walk : I → I → Bool → Prop
  | refl (i : I) : Walk i i false
  | step (j : J) (hj : j ∈ S) (u v : E j) :
      Walk (A.atSite j u) (A.atSite j v) (xor (A.twist j u) (A.twist j v))
  | join {i k l : I} {a b : Bool} : Walk i k a → Walk k l b → Walk i l (xor a b)

def Winding : Prop := ∃ i, A.Walk S i i true

variable {A S} {i k : I} {a b : Bool}

theorem Walk.back (h : A.Walk S i k a) : A.Walk S k i a := by
  induction h with
  | refl j => exact .refl j
  | step j hj u v => rw [Bool.xor_comm]; exact .step j hj v u
  | join _ _ ih ig => rw [Bool.xor_comm]; exact ig.join ih

theorem Walk.unique (h : A.Walk S i k a) (g : A.Walk S i k b) (hw : ¬A.Winding S) :
    a = b := by
  have hh := h.join g.back
  cases a <;> cases b
  · rfl
  · exact (hw ⟨i,hh⟩).elim
  · exact (hw ⟨i,hh⟩).elim
  · rfl

theorem Walk.labels {s : I → Bool} (h : A.Walk S i k a)
    (hs : ∀ j ∈ S, ∃ c, ∀ u, xor (s (A.atSite j u)) (A.twist j u) = c) :
    xor (s i) (s k) = a := by
  induction h with
  | refl j => exact Bool.xor_self _
  | step j hj u v =>
    obtain ⟨c,hc⟩ := hs j hj
    have e := (hc u).trans (hc v).symm
    revert e
    generalize s (A.atSite j u) = r
    generalize s (A.atSite j v) = t
    generalize A.twist j u = a
    generalize A.twist j v = b
    cases r <;> cases t <;> cases a <;> cases b <;> decide
  | join _ _ ih ig =>
    rw [← ih, ← ig, ← Bool.xor_assoc, Bool.xor_assoc (s _) (s _) (s _),
      Bool.xor_self, Bool.xor_false]

variable (A S)

private def reach (i : I) := {k : I | ∃ a, A.Walk S i k a}

private theorem has_root (i : I) : (A.reach S i).Nonempty :=
  ⟨i,false,.refl i⟩

private noncomputable def root (i : I) := (A.has_root S i).some

variable {A S}

private theorem same_root (h : A.Walk S i k a) : A.root S i = A.root S k := by
  have e : A.reach S i = A.reach S k := by
    ext j
    exact ⟨fun ⟨b,hb⟩ => ⟨_,h.back.join hb⟩,fun ⟨b,hb⟩ => ⟨_,h.join hb⟩⟩
  unfold root
  congr 1

theorem consistent_iff : A.Consistent S ↔ ¬A.Winding S := by
  constructor
  · rintro ⟨s,hs⟩ ⟨i,hi⟩
    have h := hi.labels hs
    simp at h
  intro hw
  have h (i : I) : ∃ a, A.Walk S i (A.root S i) a := (A.has_root S i).some_mem
  choose s hs using h
  refine ⟨s, ?_⟩
  intro j hj
  by_cases hn : ¬Nonempty (E j)
  · exact ⟨false, fun u => (hn ⟨u⟩).elim⟩
  obtain ⟨v⟩ := not_not.mp hn
  refine ⟨xor (s (A.atSite j v)) (A.twist j v), ?_⟩
  intro u
  have e := Walk.step (A := A) j hj u v
  have g := hs (A.atSite j u)
  rw [same_root e] at g
  have hh := g.unique (e.join (hs (A.atSite j v))) hw
  rw [hh]
  generalize A.twist j u = a
  generalize A.twist j v = b
  generalize s (A.atSite j v) = r
  cases a <;> cases b <;> cases r <;> rfl

end TruthMines.Core.MeasureTheory.GaugeTheory.SheetSwitch.System
