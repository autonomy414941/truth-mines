module

public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.ThetaChart
public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.Segre
public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.PeriodLattice

/-!
# Projective structure on the polarized comparison tori
-/

@[expose] public section

namespace TruthMines.MixedRamification

noncomputable section

namespace KS.Frame

open Theta Graph TruthMines.Core.Geometry.Hodge
open scoped TensorProduct

variable {X : Type} [AddCommGroup X] [Module ℚ X]
variable {J : Module.End ℝ (ℝ ⊗[ℚ] X)}
variable (F : Frame X J)

theorem quotient_map : QuotientMap F.lattice F.quotient := by
  exact ⟨fun t => QuotientAddGroup.mk_surjective t,fun _ =>
    QuotientAddGroup.eq_zero_iff _⟩

theorem covered : Covered F.lattice := by
  obtain ⟨s,hs,ht⟩ := F.compact_parameter
  refine ⟨s,hs,fun x => ?_⟩
  obtain ⟨y,hy,he⟩ := ht (F.quotient x)
  exact ⟨y,hy,(F.quotient_map.ker _).mp (by rw [map_sub,he,sub_self])⟩

theorem projective (K : HermitianPolarization F.lattice) : Nonempty F.Presentation := by
  have := discrete_pair F.lattice
  obtain ⟨m,hm⟩ := exists_large K
  obtain ⟨l,hl⟩ := exists_large (triple K)
  obtain ⟨n,hn,hm',hl'⟩ := ((eventually_sharp K).and
    ((Filter.eventually_ge_atTop m).and (Filter.eventually_ge_atTop l))).exists
  have hd := hm.mono hm'
  obtain ⟨k,P,a,o,hP,hc⟩ := with_chart K F.covered hd hn
  obtain ⟨Q,hQ⟩ := hP.descend hd F.quotient_map
  exact ⟨k,Q,hQ.group hP hd (hl.mono hl') F.quotient_map F.covered,
    hQ.holomorphic hP hd.1,a,o,hQ.projects hP hd.1 hc⟩

end KS.Frame

end

end TruthMines.MixedRamification
