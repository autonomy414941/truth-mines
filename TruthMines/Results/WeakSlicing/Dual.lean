module

public import TruthMines.Results.WeakSlicing.Budget

/-!
# Mixed transport estimates for every admissible cost
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.WeakSlicing

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar

open TruthMines.Core.Analysis.TransportDual

namespace Profile

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {m : ℕ}

lemma zero_bound (hd : ∀ x y : X, dist x y ≤ 2)
    (u v : C(X,ℝ)) (h : ∀ x y, u x + v y ≤ 0) :
    (∫ x, u x ∂μ) + (∫ y, v y ∂ν) ≤ 0 := by
  let c : Charge := ⟨fun _ => 0,by fun_prop,fun _ _ => le_rfl,0,fun _ _ _ => le_rfl⟩
  let p : Potentials X c := ⟨u,v,h⟩
  exact payoff_le μ ν (X := id) continuous_id hd p

theorem dual_of_positive {K : ℝ} (hd : ∀ x y : X, dist x y ≤ 2)
    (he : ∀ B : Profile m, 0 < B.budget → ∀ u v : C(X,ℝ),
      (∀ x y, u x + v y ≤ B.cost (dist x y)) →
      (∫ x, u x ∂μ) + (∫ y, v y ∂ν) ≤ B.budget * K) : (moments X m K).Dual μ ν := by
  rintro _ _ ⟨B,rfl,rfl⟩ u v h
  change ∀ x y, u x + v y ≤ B.cost (dist x y) at h
  rcases B.nonneg.eq_or_lt with hB|hB
  · rw [← hB,zero_mul]
    refine zero_bound μ ν hd u v fun x y => (h x y).trans ?_
    have hb := B.ceiling (dist_nonneg (x := x) (y := y))
    rwa [← hB,zero_mul] at hb
  exact he B hB u v h

omit [CompactSpace X] [BorelSpace X] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem of_power {K : ℝ} (B : Profile m) (hb : 0 < B.budget)
    (u v : C(X,ℝ)) (h : ∀ x y, u x + v y ≤ B.cost (dist x y))
    (he : ∀ f g : C(X,ℝ), (∀ x y, f x + g y ≤ dist x y ^ (m+1)) →
      (∫ x, f x ∂μ) + (∫ y, g y ∂ν) ≤ K) :
    (∫ x, u x ∂μ) + (∫ y, v y ∂ν) ≤ B.budget * K := by
  have e := he ⟨fun x => u x / B.budget,by fun_prop⟩ ⟨fun y => v y / B.budget,by fun_prop⟩
    (fun x y => by
      change u x / B.budget + v y / B.budget ≤ dist x y ^ (m+1)
      rw [← add_div,div_le_iff₀ hb,mul_comm]
      exact (h x y).trans (B.ceiling dist_nonneg))
  simp only [ContinuousMap.coe_mk,integral_div,← add_div] at e
  exact ((div_le_iff₀ hb).mp e).trans_eq (mul_comm ..)

end Profile

variable {d m : ℕ} (μ ν : Measure (Disk d)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

lemma trivial_dual (u v : C(Disk d,ℝ)) (h : ∀ x y, u x + v y ≤ 0) :
    (∫ x, u x ∂μ) + (∫ y, v y ∂ν) ≤ 0 :=
  Profile.zero_bound μ ν (fun _ _ => disk_diam ..) u v h

lemma even_bound {j : ℕ} [NeZero d] (A : Slice d j) (B : Profile (2*j))
    (hb : 0 < B.budget) (u v : C(Disk d,ℝ)) (h : ∀ x y, u x + v y ≤ B.cost (dist x y)) :
    (∫ x, u x ∂μ) + (∫ y, v y ∂ν) ≤
      B.budget * (Slice.comparisonConstant^(2*j+1) * sliced μ ν A.V) := by
  apply B.of_power μ ν hb u v h
  intro f g hg
  let p : Potentials (Disk d) (power (2*j+1)) := ⟨f,g,hg⟩
  have e : payoff μ ν id p ≤ full μ ν (2*j+1) :=
    le_ciSup (payoff_bdd μ ν continuous_id (fun _ _ => disk_diam ..)) p
  exact e.trans (A.comparison μ ν)

lemma retained_unit (V : Submodule ℝ (Space d)) (hd : Module.finrank ℝ V < d) :
    ∃ e : Space d, e ∈ Vᗮ ∧ ‖e‖ = 1 := by
  have he := V.finrank_add_finrank_orthogonal
  rw [finrank_euclideanSpace, Fintype.card_fin] at he
  have : Nontrivial Vᗮ := Module.finrank_pos_iff.mp
    (show 0 < Module.finrank ℝ Vᗮ by omega)
  obtain ⟨z,hz⟩ := exists_ne (0 : Vᗮ)
  refine ⟨‖(z : Space d)‖⁻¹ • (z : Space d), Vᗮ.smul_mem _ z.property, ?_⟩
  have hz' : (z : Space d) ≠ 0 := fun h => hz (Subtype.ext h)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz')]

def constant := max Slice.comparisonConstant Slab.uniformCost

lemma constant_pos : 0 < constant := lt_max_of_lt_left Slice.comparisonConstant_pos

theorem dual (hm : 0 < m) (hd : m < d) (V : Submodule ℝ (Space d))
    (hv : Module.finrank ℝ V = m) :
    (Profile.constraints d m (constant^(m+1) * sliced μ ν V)).Dual μ ν := by
  have : NeZero d := ⟨by omega⟩
  apply Profile.dual_of_positive μ ν (fun _ _ => disk_diam ..)
  intro B hB u v h
  rcases Nat.even_or_odd m with ⟨j,hj⟩|⟨n,rfl⟩
  · have hmj : m = 2*j := by omega
    subst hmj
    let A : Slice d j := ⟨V,by omega,hv,hd⟩
    refine (even_bound μ ν A B hB u v h).trans (mul_le_mul_of_nonneg_left ?_ hB.le)
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ Slice.comparisonConstant_pos.le (le_max_left ..) _) (sliced_nn ..)
  · obtain ⟨e,he,hu⟩ := retained_unit V (hv.trans_lt hd)
    let A : Slab d n := ⟨V,hv,e,he,hu⟩
    refine (A.odd_bound μ ν B hB u v h).trans (mul_le_mul_of_nonneg_left ?_ hB.le)
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (zero_le_one.trans Slab.uniformCost_ge) (le_max_right ..) _) (sliced_nn ..)

end TruthMines.WeakSlicing
