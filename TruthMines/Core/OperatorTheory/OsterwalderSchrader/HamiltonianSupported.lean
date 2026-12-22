module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.HamiltonianFibers
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances

/-!
# Global self-adjoint logarithm of a positive contraction on its support

The bounded transform produces one resolvent on the original Hilbert space.
On the orthogonal complement of the transfer kernel its restriction is injective.
The maximal inverse graph provides the unique (possibly unbounded) Hamiltonian,
and the preserved spectral fiber at one identifies the entire zero-energy space.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.LogHamiltonian

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem graph_nonnegative (R : H →L[ℂ] H) (hi : Function.Injective R)
    (hp : R.IsPositive) (hl : R ≤ 1) (v : (fromResolvent R hi).domain) :
    0 ≤ (inner ℂ (v:H) (fromResolvent R hi v)).re := by
  obtain ⟨u,hu⟩ := v.property
  have hv : v = ⟨R u,resolvent_mem R hi u⟩ := Subtype.ext hu.symm
  rw [hv, fromResolvent_apply]
  have hprod : 0 ≤ R*(1-R) := Commute.mul_nonneg
    (ContinuousLinearMap.nonneg_iff_isPositive.mpr hp) (sub_nonneg.mpr hl)
    ((Commute.one_right R).sub_right (Commute.refl R))
  calc
    0 ≤ (inner ℂ u ((R*(1-R)) u)).re :=
      (ContinuousLinearMap.nonneg_iff_isPositive.mp hprod).re_inner_nonneg_right u
    _ = _ := congrArg Complex.re (hp.inner_left_eq_inner_right u (u-R u)).symm

/-- Unique nonnegative self-adjoint logarithm on the entire positive transfer support,
with exact maximal graph and recovery of the transfer by bounded continuous calculus. -/
theorem global_log_hamiltonian (T : H →L[ℂ] H) (hT : T.IsPositive) (hn : ‖T‖ ≤ 1) :
    HasGlobalLogHamiltonian T hT hn := by
  let R := boundedLogResolvent T hT hn
  let S := T.kerᗮ
  have hR := boundedLogResolvent_positive T hT hn
  have hL := boundedLogResolvent_le_one T hT hn
  have hk : R.ker = T.ker := boundedLogResolvent_ker T hT hn
  refine ⟨⟨hR,norm_boundedLogResolvent T hT hn,recoverHeat_boundedLogResolvent T hT hn,hk⟩,?_⟩
  have hm (x : H) (_ : x ∈ S) : R x ∈ S := by
    intro v hv
    have hvR : R v = 0 := by
      change v ∈ R.ker
      rwa [hk]
    calc
      _ = inner ℂ (R v) x := (hR.inner_left_eq_inner_right v x).symm
      _ = 0 := by rw [hvR]; simp
  let P : S →L[ℂ] S := R.restrict hm
  have pos : P.IsPositive := ⟨fun x y => hR.inner_left_eq_inner_right (x:H) (y:H),
    fun x => hR.re_inner_nonneg_left (x:H)⟩
  have posD : (1-P).IsPositive := by
    have d := ContinuousLinearMap.nonneg_iff_isPositive.mp (sub_nonneg.mpr hL)
    exact ⟨fun x y => d.inner_left_eq_inner_right (x:H) (y:H), fun x => d.re_inner_nonneg_left (x:H)⟩
  have inj : Function.Injective P := by
    intro a b he
    apply Subtype.ext
    apply sub_eq_zero.mp
    have ha : R ((a:H)-(b:H)) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr (congrArg (fun q:S => (q:H)) he)
    have hker : (a:H)-(b:H) ∈ T.ker := by rw [← hk]; exact ha
    exact inner_self_eq_zero.mp ((S.sub_mem a.property b.property) _ hker)
  let A := fromResolvent P inj
  have sa : IsSelfAdjoint A := fromResolvent_selfAdjoint P inj pos.isSelfAdjoint
  have graph (y z : S) : (y,z) ∈ A.graph ↔ R ((y:H)+(z:H)) = (y:H) := by
    apply (mem_graph_iff P inj y z).trans
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  have dom (y : S) : y ∈ A.domain ↔ ∃ u : S, R (u:H) = (y:H) := by
    change (∃ u : S, P u = y) ↔ _
    exact ⟨fun ⟨u,hu⟩ => ⟨u, congrArg Subtype.val hu⟩,
      fun ⟨u,hu⟩ => ⟨u,Subtype.ext hu⟩⟩
  have ground (y : S) : (y,0) ∈ A.graph ↔ T (y:H) = (y:H) := by
    rw [graph]
    change R ((y:H)+0) = (y:H) ↔ _
    rw [add_zero]
    exact boundedLogResolvent_fixed T hT hn (y:H)
  refine ⟨A,⟨sa,sa.isClosed,sa.dense_domain,?_,graph,dom,ground⟩,?_⟩
  · exact graph_nonnegative P inj pos (sub_nonneg.mp (ContinuousLinearMap.nonneg_iff_isPositive.mpr posD))
  · intro B hB
    obtain ⟨_,_,_,_,hGraph,_,_⟩ := hB
    have e : B.graph = A.graph := by
      ext yz
      obtain ⟨y,z⟩ := yz
      exact (hGraph y z).trans (graph y z).symm
    exact le_antisymm (LinearPMap.le_graph_iff.mp e.le) (LinearPMap.le_graph_iff.mp e.ge)

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.LogHamiltonian
