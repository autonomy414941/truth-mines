module

public import TruthMines.Results.NikodymNeighborhoods.Graph

/-!
# Separation in the space of line parameters
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal

noncomputable section

namespace TruthMines.Results.NikodymNeighborhoods

variable {z : Plane → ℝ} {K : Set Flag}

lemma uniform_height (hK : IsCompact K)
    (h : ∀ a ∈ K, ∀ b ∈ K, a.2 = b.2 → a.1.2 = b.1.2)
    {η : ℝ} (hη : 0 < η) :
    ∃ d > 0, ∀ a ∈ K, ∀ b ∈ K, dist a.2 b.2 < d → |a.1.2-b.1.2| ≤ η := by
  let L : Set (Flag × Flag) := (K ×ˢ K) ∩ {u | η ≤ |u.1.1.2-u.2.1.2|}
  have hL : IsCompact L := (hK.prod hK).inter_right
    (isClosed_le continuous_const (by fun_prop))
  by_cases hn : L.Nonempty
  · obtain ⟨u,hu,hm⟩ := hL.exists_isMinOn hn
      (f := fun u => dist u.1.2 u.2.2) (by fun_prop)
    have hd : 0 < dist u.1.2 u.2.2 := by
      apply dist_pos.mpr
      intro he
      have he' := h _ hu.1.1 _ hu.1.2 he
      have hh : η ≤ |u.1.1.2 - u.2.1.2| := hu.2
      simp [he',hη.not_ge] at hh
    refine ⟨_,hd,?_⟩
    intro a ha b hb hab
    by_contra! hlt
    exact (hm (show (a,b) ∈ L from ⟨⟨ha,hb⟩,hlt.le⟩)).not_gt hab
  refine ⟨1,one_pos,?_⟩
  intro a ha b hb _
  by_contra! hlt
  exact hn ⟨(a,b),⟨ha,hb⟩,hlt.le⟩

structure Family (z : Plane → ℝ) where
  S : Set Plane
  meas : MeasurableSet S
  sub : S ⊆ square
  pos : 0 < volume S
  v : Plane → ℝ
  measurable : Measurable v
  agrees : ∀ p ∈ S, z p = v p
  height : ∀ η > 0, ∃ d > 0, ∀ p ∈ S, ∀ q ∈ S,
    dist (param v p) (param v q) < d → |p.2-q.2| ≤ η

theorem has_family (hz : IsNikodym z) : Nonempty (Family z) := by
  obtain ⟨v,K,hv,hK,hvol,h⟩ := compact_graph hz
  have hh : ∀ a ∈ K, ∀ b ∈ K, a.2 = b.2 → a.1.2 = b.1.2 := by
    intro a ha b hb he
    obtain ⟨ha1,ha2,_,ha3⟩ := h a ha
    obtain ⟨hb1,hb2,_,hb3⟩ := h b hb
    exact same_height ha1 hb1 ha2 hb2 (ha3.symm.trans (he.trans hb3))
  refine ⟨flag v ⁻¹' K, hK.measurableSet.preimage (flag_measurable hv),
    fun p hp => (h (flag v p) hp).1,hvol,v,hv,fun p hp => (h (flag v p) hp).2.2.1,?_⟩
  intro η hη
  obtain ⟨d,hd,H⟩ := uniform_height hK hh hη
  exact ⟨d,hd,fun p hp q hq => H (flag v p) hp (flag v q) hq⟩

namespace Family

variable (F : Family z)

def μ := volume.restrict F.S

instance : IsFiniteMeasure F.μ :=
  ⟨by
    rw [μ,Measure.restrict_apply_univ]
    exact (measure_mono F.sub).trans_lt (by rw [square_volume]; simp)⟩

lemma mass : 0 < F.μ univ := (Measure.restrict_apply_univ F.S).symm ▸ F.pos

lemma supported : ∀ᵐ p ∂F.μ, p ∈ F.S := ae_restrict_mem F.meas

end Family

end TruthMines.Results.NikodymNeighborhoods
