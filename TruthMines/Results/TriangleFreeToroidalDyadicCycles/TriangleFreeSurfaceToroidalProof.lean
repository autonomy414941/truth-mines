module

public import TruthMines.Results.TriangleFreeToroidalDyadicCycles.TriangleFreeSurfaceHubApplication

/-!
# The minimum-degree-three polyhedral surface theorem

For a proper orientable rotation system of nonnegative Euler
characteristic, a finite triangle-free graph of minimum degree three
has a simple cycle of length four, eight or sixteen. This includes the
full stated polyhedral toroidal target at arbitrary vertex degrees.
-/

@[expose] public section

namespace TruthMines.Results.TriangleFreeToroidalDyadicCycles
namespace CyclicNeighbors

open scoped BigOperators

variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] [DecidableEq V]
    (R : CyclicNeighbors G)

theorem polyhedral_nonnegative_euler_has_dyadic (d : G.Dart) (hR : R.IsPolyhedral)
    (hMin : ∀ v, 3 ≤ G.degree v) (hNo3 : ¬ HasCycleLength G 3)
    (hEuler : 0 ≤ R.eulerCharacteristic) : HasShortDyadicCycle G := by
  classical
  let _ : Finite R.Face := Finite.of_surjective R.faceDartClass
    (fun f => ⟨R.repFaceDart f, R.repFaceDart_class f⟩)
  let _ : Fintype R.Face := Fintype.ofFinite _
  by_contra hNo
  have hAll := R.finalCharge_all_nonpositive hR hMin hNo3 hNo
  have hSum := R.sum_finalCharge
  have hTotal : (∑ x, R.finalCharge x) ≤ 0 := Finset.sum_nonpos (fun x _ => hAll x)
  have hZ := nonpositive_all_zero_of_total_zero R.finalCharge hAll (by omega)
  have hCubic (v : V) : G.degree v = 3 := by
    by_contra hn
    have h : 4 ≤ G.degree v := by have := hMin v; omega
    obtain ⟨e, _, hp, hs, hc⟩ := R.neutral_high_vertex_alternating_hub hR hMin hNo3 hNo hZ h
    exact hNo (R.neutral_alternating_hub_has_dyadic hR hMin hNo3 hZ e hp hs hc)
  exact hNo (R.cubic_polyhedral_nonnegative_euler_has_dyadic d hR hCubic hNo3 hEuler)

end CyclicNeighbors

theorem toroidal_target_theorem : Claim.toroidal_target := by
  intro n G _ hn _ hMin hNo3
  rintro ⟨R, hEuler, hR⟩
  let v : Fin n := ⟨0, hn⟩
  have hDeg := hMin v
  have hPos : 0 < (G.neighborFinset v).card := by
    rw [G.card_neighborFinset_eq_degree]
    omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hPos
  exact R.polyhedral_nonnegative_euler_has_dyadic ⟨(v, w), (G.mem_neighborFinset v w).mp hw⟩
    hR hMin hNo3 hEuler.ge

end TruthMines.Results.TriangleFreeToroidalDyadicCycles
