module

public import TruthMines.Core.Probability.StatMech.Potts.Lattice
public import TruthMines.Core.Probability.StatMech.RandomCluster.Sharpness

/-!
# Sharpness of the phase transition for the Potts model

Let `G` be a connected, locally finite, vertex-transitive graph with countably many vertices, and
consider the Potts model on `G` with a finite set `S` of `q ≥ 2` spin values. If the spontaneous
magnetization vanishes at the inverse temperature `β'`, then for every `0 ≤ β < β'` the influence of
the constant boundary condition `i` decays exponentially: for the measure on the ball of radius `n`
around `o`,

`0 ≤ P (σ o = i) - 1 / q ≤ exp (-c n)`

(`pottsMeasure_exp_decay`). On `ℤ^d`, `d ≥ 2`, this holds for all `β` below the critical inverse
temperature `β_c`, with the cube `[-n, n]^d` in place of the ball. For `β > β_c` the spontaneous
magnetization is at least `(1 - 1 / q) (1 - exp (-(exp (-β_c) - exp (-β)) / 2))`
(`integerLattice_potts_sharpness`). For `q = 2` this is the Ising model without external field,
where the exponential decay is due to Aizenman, Barsky and Fernández.

The proof uses the Fortuin–Kasteleyn representation and the sharpness theorem for the random-cluster
model in which all vertices off the volume are identified.

Reference: H. Duminil-Copin, A. Raoufi and V. Tassion, *Sharp phase transition for the
random-cluster and Potts models via decision trees*, Ann. of Math. 189 (2019) 75–99, Theorem 1.6.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech

open MeasureTheory

variable {S : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S] {β β' : ℝ}

section Transitive

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {Λ : Finset V} {x : V}

/-- The influence of the constant boundary condition is the probability of a connection to the
outside, up to a factor. -/
theorem measureReal_pottsMeasure_sub_eq (hβ : 0 ≤ β) (i : S) (hx : x ∈ Λ) :
    (pottsMeasure G Λ β fun _ ↦ i).real {σ | σ x = i} - 1 / Fintype.card S =
      (1 - 1 / Fintype.card S) *
        escapeProbability G Λ x (bondProbability β) (Fintype.card S) := by
  rw [measureReal_pottsMeasure_eq hβ i i hx, ite_eq_left rfl, escapeProbability]
  ring

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
private theorem one_sub_inv_card_mem [Nontrivial S] :
    1 - 1 / (Fintype.card S : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := by
  have h : (1 : ℝ) < Fintype.card S := by exact_mod_cast Fintype.one_lt_card (α := S)
  exact ⟨sub_pos.2 ((div_lt_one (by linarith)).2 h), sub_le_self _ (by positivity)⟩

theorem bondProbability_strictMonoOn : StrictMonoOn bondProbability (Set.Ici 0) :=
  fun β₁ h₁ β₂ h₂ h ↦ by
    rw [← Subtype.coe_lt_coe, coe_bondProbability h₁, coe_bondProbability h₂]
    gcongr

variable [Countable V]

/-- **Exponential decay for the Potts model** (Duminil-Copin–Raoufi–Tassion). If the spontaneous
magnetization vanishes at `β'`, then for `0 ≤ β < β'` the influence on the spin at `o` of the
boundary condition `i` on the ball of radius `n` is at most `exp (-c n)`. -/
theorem pottsMeasure_exp_decay [Nontrivial S] (hconn : G.Connected)
    (htrans : ∀ x y : V, ∃ φ : G ≃g G, φ x = y) (hβ : 0 ≤ β) (hββ' : β < β') (i : S) (o : V)
    (h₀ : spontaneousMagnetization G β' i o = 0) :
    ∃ c > 0, ∀ n : ℕ, 1 ≤ n → ∀ Λ : Finset V, graphBall G o n ⊆ Λ →
      (pottsMeasure G Λ β fun _ ↦ i).real {σ | σ o = i} - 1 / Fintype.card S ∈
        Set.Icc 0 (Real.exp (-c * n)) := by
  have hS := one_sub_inv_card_mem (S := S)
  have hq : (1 : ℝ) ≤ Fintype.card S := by exact_mod_cast Fintype.card_pos (α := S)
  rw [spontaneousMagnetization_eq (hβ.trans hββ'.le)] at h₀
  obtain ⟨c, hc, h⟩ := exists_escape_le_exp isWiring_wiredGraph hconn htrans hq o
    (bondProbability_strictMonoOn hβ (hβ.trans hββ'.le) hββ')
    ((mul_eq_zero.1 h₀).resolve_left hS.1.ne')
  refine ⟨c, hc, fun n hn Λ hΛ ↦ ?_⟩
  have ho : o ∈ Λ := hΛ (mem_graphBall.2 (by simpa using (show 0 < n from hn)))
  rw [measureReal_pottsMeasure_sub_eq hβ i ho]
  refine ⟨mul_nonneg hS.1.le escapeProbability_nonneg,
    (mul_le_of_le_one_left escapeProbability_nonneg hS.2).trans ?_⟩
  exact (antitone_volumeMeasure_escapes isWiring_wiredGraph hq o _ hΛ).trans (h n hn)

end Transitive

/-- **Sharpness of the phase transition for the Potts model on `ℤ^d`**, `d ≥ 2`, with `q ≥ 2` spin
values (Duminil-Copin–Raoufi–Tassion, Theorem 1.6). Below the critical inverse temperature the
influence of the boundary condition `i` on the cube `[-n, n]^d` decays exponentially in `n`. Above
it the spontaneous magnetization has an explicit positive lower bound. -/
theorem integerLattice_potts_sharpness {ι : Type*} [Fintype ι] [Nontrivial ι] [Nontrivial S]
    (i : S) :
    (∀ β, 0 ≤ β → β < pottsCriticalBeta ι S → ∃ c > 0, ∀ n : ℕ,
      (pottsMeasure (integerLattice ι) (cube ι n) β fun _ ↦ i).real {σ | σ 0 = i} -
        1 / Fintype.card S ∈ Set.Icc 0 (Real.exp (-c * n))) ∧
    (∀ β, pottsCriticalBeta ι S < β →
      (1 - 1 / Fintype.card S) *
          (1 - Real.exp (-((Real.exp (-pottsCriticalBeta ι S) - Real.exp (-β)) / 2))) ≤
        spontaneousMagnetization (integerLattice ι) β i 0) := by
  have hq : (1 : ℝ) ≤ Fintype.card S := by exact_mod_cast Fintype.card_pos (α := S)
  refine ⟨fun β hβ h ↦ ?_, fun β h ↦ ?_⟩
  · obtain ⟨β', h₁, h₂⟩ := exists_between h
    obtain ⟨c, hc, h⟩ := pottsMeasure_exp_decay integerLattice_connected integerLattice_transitive
      hβ h₁ i 0 (spontaneousMagnetization_eq_zero_of_lt (hβ.trans h₁.le) h₂ i)
    refine ⟨c, hc, fun n ↦ ?_⟩
    have h := h (n + 1) (Nat.le_add_left 1 n) _ (graphBall_subset_cube n)
    refine ⟨h.1, h.2.trans (Real.exp_le_exp.2 ?_)⟩
    push_cast
    linarith
  · have hβ : 0 ≤ β := pottsCriticalBeta_pos.le.trans h.le
    have hc := integerLattice_randomClusterCriticalProbability_mem_Ioo (ι := ι) hq (.inr rfl)
    have hexp : Real.exp (-pottsCriticalBeta ι S) = 1 - randomClusterCriticalProbability
        (integerLattice ι) (integerLattice ι).edgeSet 0 (Fintype.card S) := by
      rw [pottsCriticalBeta, neg_neg, Real.exp_log (sub_pos.2 hc.2)]
    have hlt : Real.exp (-β) < Real.exp (-pottsCriticalBeta ι S) :=
      Real.exp_lt_exp.2 (neg_lt_neg h)
    rw [integerLattice_spontaneousMagnetization_eq hβ]
    refine mul_le_mul_of_nonneg_left ?_ one_sub_inv_card_mem.1.le
    have key := one_sub_exp_le_randomClusterTheta (p := bondProbability β)
      integerLattice_connected integerLattice_transitive hq (0 : ι → ℤ) (by
        rw [coe_bondProbability hβ]
        linarith)
    rw [coe_bondProbability hβ] at key
    convert key using 5
    rw [hexp]
    ring

end TruthMines.Core.Probability.StatMech
