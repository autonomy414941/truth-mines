module

public import TruthMines.Results.TriangleFreeToroidalDyadicCycles.TriangleFreeSurfaceFaceArcs

/-!
# Intervals in a facial orbit

An interval shorter than its facial period determines a simple path. The
indexed support lets gluing arguments identify intersections through face
positions, not through an external embedding certificate.
-/

@[expose] public section

namespace TruthMines.Results.TriangleFreeToroidalDyadicCycles
namespace CyclicNeighbors

variable {V : Type*} {G : SimpleGraph V} (R : CyclicNeighbors G)

theorem faceDart_mod (t : ℕ) (d : G.Dart) :
    R.faceDart (t % R.faceSize d) d = R.faceDart t d := by
  rw [faceDart_eq_iterate, faceDart_eq_iterate]
  exact Function.iterate_mod_minimalPeriod_eq

theorem faceIndex_mod_eq_of_vertex_eq (hR : R.IsPolyhedral) (d : G.Dart)
    (hpos : 0 < R.faceSize d) {i j : ℕ}
    (he : (R.faceDart i d).fst = (R.faceDart j d).fst) :
    i % R.faceSize d = j % R.faceSize d := by
  exact R.faceIndex_eq_of_vertex_eq hR d (Nat.mod_lt _ hpos) (Nat.mod_lt _ hpos)
    (by simpa only [R.faceDart_mod] using he)

theorem exists_faceDart_of_sameCycle {d e : G.Dart}
    (hpos : 0 < R.faceSize d) (h : R.faceStep.SameCycle d e) :
    ∃ i : Fin (R.faceSize d), R.faceDart i.val d = e := by
  let _ : MulAction (Equiv.Perm G.Dart) G.Dart :=
    { smul := fun f a => f a
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl }
  obtain ⟨k, hk⟩ := h
  let n := R.faceSize d
  have hn : 0 < (n : ℤ) := by omega
  have hf0 : 0 ≤ k % (n : ℤ) := Int.emod_nonneg _ (by omega)
  have hf1 : k % (n : ℤ) < n := Int.emod_lt_of_pos _ hn
  let i : Fin n := ⟨(k % (n : ℤ)).toNat, by omega⟩
  refine ⟨i, ?_⟩
  rw [R.faceDart_eq_pow, ← zpow_natCast]
  change (R.faceStep ^ ((k % (n : ℤ)).toNat : ℤ)) d = e
  rw [Int.toNat_of_nonneg hf0]
  have he : (R.faceStep ^ (k % (n : ℤ))) d = (R.faceStep ^ k) d :=
    MulAction.zpow_smul_mod_minimalPeriod R.faceStep d k
  exact he.trans hk

def faceInterval (d : G.Dart) (start len : ℕ) :
    G.Walk (R.faceDart start d).fst (R.faceDart (start + len) d).fst :=
  (R.facePrefix len (R.faceDart start d)).copy rfl
    (congrArg (fun d : G.Dart => d.fst) (R.faceDart_add start len d))

theorem faceInterval_length (d : G.Dart) (start len : ℕ) : (R.faceInterval d start len).length = len := by
  rw [faceInterval, SimpleGraph.Walk.length_copy, R.facePrefix_length]

theorem faceInterval_support (d : G.Dart) (start len : ℕ) :
    (R.faceInterval d start len).support =
      List.ofFn (fun i : Fin (len + 1) => (R.faceDart (start + i.val) d).fst) := by
  rw [faceInterval, SimpleGraph.Walk.support_copy, R.facePrefix_support]
  simp only [R.faceDart_add]

theorem faceInterval_isPath (hR : R.IsPolyhedral) (d : G.Dart) (start len : ℕ)
    (hLen : len < R.faceSize d) : (R.faceInterval d start len).IsPath := by
  apply SimpleGraph.Walk.IsPath.mk'
  rw [faceInterval, SimpleGraph.Walk.support_copy]
  exact (R.facePrefix_isPath hR (R.faceDart start d) len
    (by rw [R.faceSize_faceDart d (by omega)]; exact hLen)).support_nodup

theorem faceInterval_mem_face (d : G.Dart) (start len : ℕ) {x : V}
    (hx : x ∈ (R.faceInterval d start len).support) : R.faceHasVertex d x := by
  rw [faceInterval_support, List.mem_ofFn] at hx
  obtain ⟨i, hi⟩ := hx
  exact ⟨R.faceDart (start + i.val) d, R.faceDart_sameCycle _ _, hi⟩

theorem disjoint_faceIntervals (hR : R.IsPolyhedral) (d : G.Dart)
    (hpos : 0 < R.faceSize d) (s t m n : ℕ)
    (hDisj : ∀ i : Fin (m + 1), ∀ j : Fin (n + 1),
      (s + i.val) % R.faceSize d ≠ (t + j.val) % R.faceSize d) :
    (R.faceInterval d s m).support.Disjoint (R.faceInterval d t n).support := by
  rw [List.disjoint_left]
  intro x hp hq
  rw [faceInterval_support, List.mem_ofFn] at hp hq
  obtain ⟨i, hi⟩ := hp
  obtain ⟨j, hj⟩ := hq
  exact hDisj i j (R.faceIndex_mod_eq_of_vertex_eq hR d hpos (hi.trans hj.symm))

end CyclicNeighbors
end TruthMines.Results.TriangleFreeToroidalDyadicCycles
