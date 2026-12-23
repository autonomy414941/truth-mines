module

public import TruthMines.ThermalPressure.Iterate
public import TruthMines.ThermalPressure.BandFloor

/-!
# Local witnesses for the ordinary magnetic spectral band
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.ThermalPressure

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory
open MeasureTheory WilsonTransfer SU2WilsonBessel WilsonWeakCoupling CompactHarmonic WilsonThermal
open scoped ENNReal InnerProductSpace ComplexConjugate

open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open Filter Topology

private theorem select_depth {q ε : ℝ} (hq : 0 < q) (h : q < 1) (he : 0 < ε) :
    ∃ u : ℝ, 0 < u ∧ ∃ k : ℕ, 2 * (loss u q * growth u)^k < ε := by
  have h0 : loss 0 q * growth 0 < 1 := by
    simp only [loss, growth, add_zero, one_mul, one_pow, mul_one]
    nlinarith
  obtain ⟨u,hu,ha⟩ := choose_small (f := fun u => loss u q * growth u)
    (by unfold loss growth; fun_prop) h0
  have hb : 0 ≤ loss u q * growth u := by unfold loss growth; positivity
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hb ha).const_mul (2:ℝ)
  rw [mul_zero] at ht
  exact ⟨u,hu,(ht.eventually (gt_mem_nhds he)).exists⟩

/-- The local operators are chosen before the period and the lower
ratio cutoff. The uniform statement uses ordinary plaquettes on the left. -/
theorem local_witness {β q ε : ℝ} (hβ : 0 < β) (hq : 0 < q) (h : q < 1) (he : 0 < ε) :
    ∃ k p₀ : ℕ, ∃ M d η : ℝ, 0 < M ∧ 0 < d ∧ 0 < η ∧
      ∀ (L : ℕ) [NeZero L] (f : Face L),
        ∃ W : Op L, Inside (region k (sides f)) W ∧ ‖W‖ ≤ M ∧
          ∀ p : ℕ, p₀ ≤ p → ∀ r : ℝ,
            let T := transfer 2 (cube L) hβ.le
            intervalMass T p r q (loop f).M ≤
              ε/3 + d * (band T p r (star W) - 2 * thermalSq T p W - η) := by
  have he' : 0 < ε/9 := by positivity
  obtain ⟨u,hu,k,hk⟩ := select_depth hq h he'
  obtain ⟨M,hm,p₀,hs⟩ := iterate_step hβ hu q k 4 8 he'
  let d := loss u q ^ k
  have hd : 0 < d := by unfold d loss; positivity
  let η := ε/9/d
  have heta : d*η = ε/9 := by unfold η; field_simp
  refine ⟨k,max 1 p₀,M,d,η,zero_lt_one.trans_le hm,hd,by unfold η; positivity,?_⟩
  intro L inst f
  obtain ⟨W,hw,hn,ht⟩ := hs L (sides f) (loop f).M (sides_card f)
    (Inside.loop_mem f) (Tame.plaquette f)
  refine ⟨W,hw,hn,?_⟩
  intro p hp r
  let T := transfer 2 (cube L) hβ.le
  have h1 := ht p (by omega) r
  dsimp only at h1 ⊢
  rw [dress_loop, loop_star] at h1
  have h2 : thermalSq T p (loop f).M ≤ 1 :=
    (thermalSq_le T (by omega) _).trans (pow_le_one₀ (norm_nonneg _) (loop_bound _))
  have h3 := mul_le_mul_of_nonneg_left h2
    (by unfold loss growth; positivity : 0 ≤ 2 * (loss u q * growth u)^k)
  unfold d at heta ⊢
  linarith

end TruthMines.ThermalPressure
