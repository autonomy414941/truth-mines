module

public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import TruthMines.Results.TriangleFreeToroidalDyadicCycles.TriangleFreeSurfaceDirectSlots
public import TruthMines.Results.TriangleFreeToroidalDyadicCycles.TriangleFreeSurfaceHexRotation

/-!
# Counting the dart orbits

The local vertex rotation period is exactly the graph degree. Face
boundary lengths count their facial dart fibers, so their total is
twice the number of edges.
-/

@[expose] public section

namespace TruthMines.Results.TriangleFreeToroidalDyadicCycles

theorem perm_period_positive {D : Type*} [Finite D] (f : Equiv.Perm D) (d : D) :
    0 < Function.minimalPeriod (⇑f) d := by
  have hFin : 0 < orderOf f := orderOf_pos f
  have hp : Function.IsPeriodicPt (⇑f) (orderOf f) d := by
    change (⇑f)^[orderOf f] d = d
    rw [← perm_pow_apply_eq_iterate, pow_orderOf_eq_one]
    rfl
  exact hp.minimalPeriod_pos hFin

noncomputable def permOrbitEquiv {D : Type*} [Finite D] (f : Equiv.Perm D) (d : D) :
    Fin (Function.minimalPeriod (⇑f) d) ≃ {e : D // f.SameCycle d e} := by
  classical
  refine Equiv.ofBijective (fun i => ⟨(f ^ i.val) d, (⟨(i.val : ℤ), by rw [zpow_natCast]⟩)⟩)
    ⟨?_, ?_⟩
  · intro i j h
    have he : (f ^ i.val) d = (f ^ j.val) d := congrArg Subtype.val h
    rw [perm_pow_apply_eq_iterate, perm_pow_apply_eq_iterate] at he
    exact Fin.ext (le_antisymm (Function.le_of_lt_minimalPeriod_of_iterate_eq i.isLt he)
      (Function.le_of_lt_minimalPeriod_of_iterate_eq j.isLt he.symm))
  · rintro ⟨e, he⟩
    obtain ⟨k, _, hk⟩ := he.exists_pow_eq'
    let i : Fin (Function.minimalPeriod (⇑f) d) :=
      ⟨k % Function.minimalPeriod (⇑f) d, Nat.mod_lt _ (perm_period_positive f d)⟩
    refine ⟨i, Subtype.ext ?_⟩
    change (f ^ (k % Function.minimalPeriod (⇑f) d)) d = e
    rwa [perm_pow_apply_eq_iterate, Function.iterate_mod_minimalPeriod_eq, ← perm_pow_apply_eq_iterate]

namespace CyclicNeighbors

variable {V : Type*} {G : SimpleGraph V} (R : CyclicNeighbors G)

theorem next_pow_preservesTail (k : ℕ) (d : G.Dart) : ((R.next ^ k) d).fst = d.fst := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, R.preservesTail, ih]

section Finite

variable [Fintype V] [DecidableRel G.Adj]

theorem sameCycle_next_iff_tail {d e : G.Dart} : R.next.SameCycle d e ↔ d.fst = e.fst := by
  constructor
  · intro h
    obtain ⟨k, _, hk⟩ := h.exists_pow_eq'
    exact (R.next_pow_preservesTail k d).symm.trans (congrArg (fun w : G.Dart => w.fst) hk)
  · exact R.orbitOnTail d e

noncomputable def nextOrbitEquiv (d : G.Dart) :
    Fin (Function.minimalPeriod (⇑R.next) d) ≃ G.neighborSet d.fst :=
  (permOrbitEquiv R.next d).trans
    { toFun := fun e => ⟨e.val.snd, by
        change G.Adj d.fst e.val.snd
        rw [R.sameCycle_next_iff_tail.1 e.property]
        exact e.val.adj⟩
      invFun := fun v => ⟨⟨(d.fst, v.val), v.property⟩, R.orbitOnTail _ _ rfl⟩
      left_inv := by
        intro e
        apply Subtype.ext
        apply SimpleGraph.Dart.ext
        exact Prod.ext (R.sameCycle_next_iff_tail (d := d) (e := e.val) |>.1 e.property) rfl
      right_inv := by intro v; rfl }

theorem next_period_eq_degree (d : G.Dart) : Function.minimalPeriod (⇑R.next) d = G.degree d.fst := by
  simpa only [Fintype.card_fin, G.card_neighborSet_eq_degree] using
    Fintype.card_congr (R.nextOrbitEquiv d)

theorem isCubicFace_iff_degrees (d : G.Dart) :
    R.IsCubicFace d ↔ ∀ v, R.faceHasVertex d v → G.degree v = 3 := by
  constructor
  · rintro h v ⟨e, hcycle, rfl⟩
    exact (R.next_period_eq_degree e).symm.trans (h e hcycle)
  · intro h e he
    exact (R.next_period_eq_degree e).trans (h e.fst ⟨e, he, rfl⟩)

theorem cubic_hexagon_faces_has_short_dyadic (d : G.Dart) (hDegree : ∀ v, G.degree v = 3)
    (hFace : ∀ e, R.faceSize e = 6) : HasShortDyadicCycle G :=
  R.has_short_dyadic_of_cubic_hexagon_orbits d
    (fun e => (R.next_period_eq_degree e).trans (hDegree e.fst)) hFace

def faceDartClass (d : G.Dart) : R.Face := Quotient.mk _ d

noncomputable def classFaceLength (f : R.Face) : ℕ :=
  Quotient.liftOn f R.faceSize (fun _ _ h => R.faceSize_sameCycle h)

noncomputable def faceClassFiberEquiv (d : G.Dart) :
    Fin (R.faceSize d) ≃ {e : G.Dart // R.faceDartClass e = R.faceDartClass d} :=
  (permOrbitEquiv R.faceStep d).trans
    { toFun := fun e => ⟨e.val, Quotient.sound e.property.symm⟩
      invFun := fun e => ⟨e.val, (Quotient.exact e.property).symm⟩
      left_inv := by intro e; exact Subtype.ext rfl
      right_inv := by intro e; exact Subtype.ext rfl }

theorem classFaceLength_eq_card (f : R.Face) :
    R.classFaceLength f = Nat.card {e : G.Dart // R.faceDartClass e = f} := by
  refine Quotient.inductionOn f ?_
  intro d
  have h := Nat.card_congr (R.faceClassFiberEquiv d)
  rwa [Nat.card_fin] at h

def faceFiberEquiv : (Σ f : R.Face, {d : G.Dart // R.faceDartClass d = f}) ≃ G.Dart where
  toFun w := w.2.val
  invFun d := ⟨R.faceDartClass d, ⟨d, rfl⟩⟩
  left_inv := by rintro ⟨f, d, rfl⟩; rfl
  right_inv := by intro d; rfl

open scoped BigOperators in
theorem sum_classFaceLength [Fintype R.Face] :
    (∑ f : R.Face, R.classFaceLength f) = 2 * G.edgeFinset.card := by
  classical
  trans Fintype.card (Σ f : R.Face, {d : G.Dart // R.faceDartClass d = f})
  · rw [Fintype.card_sigma]
    apply Finset.sum_congr rfl
    intro f _
    rw [R.classFaceLength_eq_card, Nat.card_eq_fintype_card]
  · exact (Fintype.card_congr R.faceFiberEquiv).trans G.dart_card_eq_twice_card_edges

end Finite
end CyclicNeighbors
end TruthMines.Results.TriangleFreeToroidalDyadicCycles
