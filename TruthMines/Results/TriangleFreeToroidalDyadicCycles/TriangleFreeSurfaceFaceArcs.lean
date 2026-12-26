module

public import Mathlib.Data.List.FinRange
public import Mathlib.Dynamics.PeriodicPts.Defs
public import TruthMines.Results.TriangleFreeToroidalDyadicCycles.TriangleFreeSurfaceBoundaries

/-!
# Simple arcs along polyhedral face boundaries

Deleting the first one or two edges of a facial orbit gives an actual
simple walk between the remaining endpoints. This connects geometric face
patches to graph-cycle lemmas.
-/

@[expose] public section

namespace TruthMines.Results.TriangleFreeToroidalDyadicCycles
namespace CyclicNeighbors

variable {V : Type*} {G : SimpleGraph V} (R : CyclicNeighbors G)

def faceDart : ℕ → G.Dart → G.Dart
  | 0, d => d
  | k + 1, d => faceDart k (R.faceStep d)

theorem faceDart_eq_pow (k : ℕ) (d : G.Dart) : R.faceDart k d = (R.faceStep ^ k) d := by
  induction k generalizing d with
  | zero => simp [faceDart]
  | succ k ih => rw [faceDart, pow_succ, Equiv.Perm.mul_apply, ih]

theorem faceDart_eq_iterate (k : ℕ) (d : G.Dart) : R.faceDart k d = (⇑R.faceStep)^[k] d := by
  induction k generalizing d with
  | zero => simp [faceDart]
  | succ k ih => rw [faceDart, Function.iterate_succ_apply, ih]

theorem faceDart_add (i j : ℕ) (d : G.Dart) :
    R.faceDart j (R.faceDart i d) = R.faceDart (i + j) d := by
  simp only [faceDart_eq_pow]
  rw [add_comm i j, pow_add, Equiv.Perm.mul_apply]

noncomputable def faceSize (d : G.Dart) : ℕ := Function.minimalPeriod (⇑R.faceStep) d

theorem faceDart_close (d : G.Dart) : R.faceDart (R.faceSize d) d = d := by
  rw [faceDart_eq_iterate]
  exact Function.iterate_minimalPeriod

theorem faceDart_sameCycle (k : ℕ) (d : G.Dart) : R.faceStep.SameCycle d (R.faceDart k d) := by
  refine ⟨(k : ℤ), ?_⟩
  rw [zpow_natCast, faceDart_eq_pow]

theorem faceIndex_eq_of_vertex_eq (hR : R.IsPolyhedral) (d : G.Dart)
    {i j : ℕ} (hi : i < R.faceSize d) (hj : j < R.faceSize d)
    (he : (R.faceDart i d).fst = (R.faceDart j d).fst) : i = j := by
  have hc := (R.faceDart_sameCycle i d).symm.trans (R.faceDart_sameCycle j d)
  have hd := hR.1 _ _ hc he
  rw [faceDart_eq_iterate, faceDart_eq_iterate] at hd
  exact le_antisymm (Function.le_of_lt_minimalPeriod_of_iterate_eq hi hd)
    (Function.le_of_lt_minimalPeriod_of_iterate_eq hj hd.symm)

def facePrefix : (k : ℕ) → (d : G.Dart) → G.Walk d.fst (R.faceDart k d).fst
  | 0, _ => .nil
  | k + 1, d => .cons (by simpa only [R.faceStep_fst] using d.adj) (facePrefix k (R.faceStep d))

@[simp] theorem facePrefix_length (k : ℕ) (d : G.Dart) : (R.facePrefix k d).length = k := by
  induction k generalizing d with
  | zero => rfl
  | succ k ih =>
    change (R.facePrefix k (R.faceStep d)).length + 1 = k + 1
    rw [ih]

theorem facePrefix_support (k : ℕ) (d : G.Dart) :
    (R.facePrefix k d).support = List.ofFn (fun i : Fin (k + 1) => (R.faceDart i.val d).fst) := by
  induction k generalizing d with
  | zero => simp [facePrefix, faceDart, List.ofFn_succ]
  | succ k ih => simp [facePrefix, ih, faceDart, List.ofFn_succ]

theorem facePrefix_isPath (hR : R.IsPolyhedral) (d : G.Dart) (k : ℕ) (hk : k < R.faceSize d) :
    (R.facePrefix k d).IsPath := by
  apply SimpleGraph.Walk.IsPath.mk'
  rw [R.facePrefix_support, List.nodup_ofFn]
  intro i j h
  have hi := i.isLt
  have hj := j.isLt
  exact Fin.ext (R.faceIndex_eq_of_vertex_eq hR d (by omega) (by omega) h)

theorem faceSize_faceDart (d : G.Dart) (hd : 0 < R.faceSize d) (i : ℕ) :
    R.faceSize (R.faceDart i d) = R.faceSize d := by
  rw [faceSize, faceDart_eq_iterate]
  exact Function.minimalPeriod_apply_iterate (Function.minimalPeriod_pos_iff_mem_periodicPts.1 hd) i

noncomputable def faceArc (d : G.Dart) (off : ℕ) (hoff : off ≤ R.faceSize d) :
    G.Walk (R.faceDart off d).fst d.fst :=
  (R.facePrefix (R.faceSize d - off) (R.faceDart off d)).copy rfl
    (by rw [faceDart_add, Nat.add_sub_of_le hoff, faceDart_close])

theorem faceArc_length (d : G.Dart) (off : ℕ) (hoff : off ≤ R.faceSize d) :
    (R.faceArc d off hoff).length = R.faceSize d - off := by
  rw [faceArc, SimpleGraph.Walk.length_copy, facePrefix_length]

theorem faceArc_support (d : G.Dart) (off : ℕ) (hoff : off ≤ R.faceSize d) :
    (R.faceArc d off hoff).support = List.ofFn
      (fun i : Fin (R.faceSize d - off + 1) => (R.faceDart (off + i.val) d).fst) := by
  rw [faceArc, SimpleGraph.Walk.support_copy, R.facePrefix_support]
  simp only [R.faceDart_add]

theorem faceArc_isPath (hR : R.IsPolyhedral) (d : G.Dart) (off : ℕ)
    (hoff : off ≤ R.faceSize d) (hpos : 0 < off) :
    (R.faceArc d off hoff).IsPath := by
  apply SimpleGraph.Walk.IsPath.mk'
  rw [faceArc, SimpleGraph.Walk.support_copy]
  exact (R.facePrefix_isPath hR (R.faceDart off d) _ (by
    rw [R.faceSize_faceDart d (by omega)]
    omega)).support_nodup

theorem faceArc_mem_face (d : G.Dart) (off : ℕ) (hoff : off ≤ R.faceSize d)
    {x : V} (hx : x ∈ (R.faceArc d off hoff).support) : R.faceHasVertex d x := by
  rw [faceArc_support, List.mem_ofFn] at hx
  obtain ⟨i, hi⟩ := hx
  exact ⟨R.faceDart (off + i.val) d, R.faceDart_sameCycle _ _, hi⟩

theorem faceArc_avoids_skipped (hR : R.IsPolyhedral) (d : G.Dart) (off t : ℕ)
    (hoff : off ≤ R.faceSize d) (ht : 0 < t) (htoff : t < off) :
    (R.faceDart t d).fst ∉ (R.faceArc d off hoff).support := by
  intro hx
  rw [faceArc_support, List.mem_ofFn] at hx
  obtain ⟨i, hi⟩ := hx
  have hI := i.isLt
  have hn : off + i.val ≤ R.faceSize d := by omega
  by_cases hN : off + i.val = R.faceSize d
  · rw [hN, faceDart_close] at hi
    have he := R.faceIndex_eq_of_vertex_eq hR d (i := 0) (j := t) (by omega) (by omega) hi
    omega
  · have he := R.faceIndex_eq_of_vertex_eq hR d (i := off + i.val) (j := t)
      (by omega) (by omega) hi
    omega

end CyclicNeighbors
end TruthMines.Results.TriangleFreeToroidalDyadicCycles
