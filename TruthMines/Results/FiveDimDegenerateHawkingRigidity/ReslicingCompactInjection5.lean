/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public noncomputable section

open Filter Function Metric Set
open scoped Topology

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace UnadaptedReslicing

/-- Uniform injectivity on a small two-sided neighborhood of a compact
level set. Local injectivity and injectivity on the level set suffice;
the disjoint bad-pair set is compact after removing diagonal
neighborhoods. -/
theorem compact_level_injOn {E F : Type*} [TopologicalSpace E] [T2Space E]
    [TopologicalSpace F] [T2Space F] {D : Set E} (hD : IsCompact D)
    {r : E→ℝ} (hr : ContinuousOn r D) {f : E→F} (hf : ContinuousOn f D)
    (hK : InjOn f {x∈D | r x=0})
    (hloc : ∀ x∈D, r x=0 → ∃ V : Set E, IsOpen V ∧ x∈V ∧ InjOn f V) :
    ∃ δ>0, InjOn f {x∈D | |r x|<δ} := by
  classical
  let K := {x∈D | r x=0}
  have hl (x : K) := hloc x.1 x.2.1 x.2.2
  choose V hV hmem hinj using hl
  let W : Set (E×E) := ⋃ x : K, V x×ˢ V x
  have hW : IsOpen W := isOpen_iUnion fun x => (hV x).prod (hV x)
  let bad : Set (E×E) := {p∈D×ˢ D | f p.1=f p.2} ∩ Wᶜ
  have heq : IsClosed {p∈D×ˢ D | f p.1=f p.2} :=
    ((hf.comp continuousOn_fst (fun _ h => h.1)).prodMk
      (hf.comp continuousOn_snd (fun _ h => h.2))).preimage_isClosed_of_isClosed
      (hD.isClosed.prod hD.isClosed) isClosed_diagonal
  have hbad : IsCompact bad := (hD.prod hD).of_isClosed_subset (heq.inter hW.isClosed_compl)
    (fun _ h => h.1.1)
  let R := fun p : E×E => |r p.1|+|r p.2|
  have hR : ContinuousOn R bad :=
    (((hr.comp continuousOn_fst (fun p (h : p∈D×ˢ D) => h.1)).abs).add
      ((hr.comp continuousOn_snd (fun p (h : p∈D×ˢ D) => h.2)).abs)).mono (fun _ h => h.1.1)
  have hpos (p : E×E) (hp : p∈bad) : 0<R p := by
    by_contra hn
    have hr0 : r p.1=0 := by
      have hh := abs_nonneg (r p.2)
      change ¬ 0 < |r p.1| + |r p.2| at hn
      exact abs_eq_zero.mp (le_antisymm (by linarith) (abs_nonneg _))
    have hr1 : r p.2=0 := by
      have hh := abs_nonneg (r p.1)
      change ¬ 0 < |r p.1| + |r p.2| at hn
      exact abs_eq_zero.mp (le_antisymm (by linarith) (abs_nonneg _))
    have he : p.1=p.2 := hK ⟨hp.1.1.1,hr0⟩ ⟨hp.1.1.2,hr1⟩ hp.1.2
    apply hp.2
    let z : K := ⟨p.1,⟨hp.1.1.1,hr0⟩⟩
    exact mem_iUnion.mpr ⟨z,⟨hmem z,he ▸ hmem z⟩⟩
  by_cases hb : bad.Nonempty
  · obtain ⟨p,hp,hmin⟩ := hbad.exists_isMinOn hb hR
    let δ := R p/2
    refine ⟨δ,half_pos (hpos p hp),?_⟩
    intro x hx y hy he
    by_cases hw : (x,y)∈W
    · obtain ⟨z,hz⟩ := mem_iUnion.mp hw
      exact hinj z hz.1 hz.2 he
    · have hbadxy : (x,y)∈bad := ⟨⟨⟨hx.1,hy.1⟩,he⟩,hw⟩
      have hh := hmin hbadxy
      change R p≤|r x|+|r y| at hh
      have hx' : |r x|<R p/2 := hx.2
      have hy' : |r y|<R p/2 := hy.2
      linarith [hx',hy']
  · refine ⟨1,zero_lt_one,?_⟩
    intro x hx y hy he
    have hw : (x,y)∈W := by
      by_contra h
      exact hb ⟨(x,y),⟨⟨⟨hx.1,hy.1⟩,he⟩,h⟩⟩
    obtain ⟨z,hz⟩ := mem_iUnion.mp hw
    exact hinj z hz.1 hz.2 he

end UnadaptedReslicing
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
