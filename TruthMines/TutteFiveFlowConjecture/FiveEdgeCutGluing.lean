import TruthMines.TutteFiveFlowConjecture.FiveEdgeCutFarkas

/-!
# Degree-`5` Paired-Flow Gluing Compatibility Theorem over `ZMod 5`

Combines the universal `11`-parameter partition-weight formula (`exists_degreeFive_partition_weights`
in `FiveEdgeCutOrbit.lean`) with the `51`-ray Farkas positivity cone theorem
(`exists_common_ray5_of_tripod_pos` in `FiveEdgeCutFarkas.lean`) to prove
`exists_common_degreeFive_ray_of_paired_flows`.
-/

set_option autoImplicit false

namespace TruthMines.TutteFiveFlowConjecture

open scoped BigOperators
open TruthMines.TutteFiveFlowUnitVectors

private def negRepRay5 (r : Fin 51) (i : Fin 5) : ZMod 5 := -repRay5 r i

private lemma repRay5_nz : ∀ (r : Fin 51) (i : Fin 5), repRay5 r i ≠ 0 := by decide

private lemma repRay5_sum :
    ∀ r : Fin 51, repRay5 r 0 + repRay5 r 1 + repRay5 r 2 + repRay5 r 3 + repRay5 r 4 = 0 := by
  decide

private lemma negRepRay5_nz : ∀ (r : Fin 51) (i : Fin 5), negRepRay5 r i ≠ 0 := by decide

private lemma negRepRay5_sum :
    ∀ r : Fin 51,
      negRepRay5 r 0 + negRepRay5 r 1 + negRepRay5 r 2 + negRepRay5 r 3 + negRepRay5 r 4 = 0 := by
  decide

private lemma negRepRay5_pair_zero_iff :
    ∀ (r : Fin 51) (p : Fin 10),
      (negRepRay5 r (pairFst p) + negRepRay5 r (pairSnd p) = 0) ↔
      (repRay5 r (pairFst p) + repRay5 r (pairSnd p) = 0) := by
  decide

private lemma exists_repRay5_of_zeroSum_tuple :
    ∀ x₀ x₁ x₂ x₃ x₄ : ZMod 5,
      x₀ ≠ 0 → x₁ ≠ 0 → x₂ ≠ 0 → x₃ ≠ 0 → x₄ ≠ 0 →
      x₀ + x₁ + x₂ + x₃ + x₄ = 0 →
      ∃ r : Fin 51, ∀ i : Fin 5,
        (match i.1 with | 0 => x₀ | 1 => x₁ | 2 => x₂ | 3 => x₃ | _ => x₄) = x₀ * repRay5 r i := by
  decide

/-- **Degree-`5` Paired-Flow Gluing Compatibility Theorem**:
if `(H₁, w₁, e₁)` and `(H₂, w₂, e₂)` each admit nowhere-zero `(ZMod 5)`-circulations realizing
`x_i + x_j = 0` for every one of the `10` unordered pairs `{pairFst p, pairSnd p} ⊂ Fin 5`,
then there exists a nowhere-zero zero-sum boundary vector `r : Fin 5 → ZMod 5` simultaneously
realized by `(-r)` on `(H₁, w₁, e₁)` and by `r` on `(H₂, w₂, e₂)`. -/
theorem exists_common_degreeFive_ray_of_paired_flows
    {V₁ E₁ V₂ E₂ : Type}
    [Fintype V₁] [Fintype E₁] [DecidableEq V₁] [DecidableEq E₁]
    [Fintype V₂] [Fintype E₂] [DecidableEq V₂] [DecidableEq E₂]
    (H₁ : OrientedGraph V₁ E₁) (w₁ : V₁) (e₁ : Fin 5 → E₁)
    (he₁_inj : Function.Injective e₁)
    (hinc₁ : incidentEdges H₁ w₁ = {e₁ 0, e₁ 1, e₁ 2, e₁ 3, e₁ 4})
    (hloop₁ : ∀ i : Fin 5, H₁.src (e₁ i) ≠ H₁.dst (e₁ i))
    (H₂ : OrientedGraph V₂ E₂) (w₂ : V₂) (e₂ : Fin 5 → E₂)
    (he₂_inj : Function.Injective e₂)
    (hinc₂ : incidentEdges H₂ w₂ = {e₂ 0, e₂ 1, e₂ 2, e₂ 3, e₂ 4})
    (hloop₂ : ∀ i : Fin 5, H₂.src (e₂ i) ≠ H₂.dst (e₂ i))
    (hpair₁ : ∀ p : Fin 10,
      ∃ φ : E₁ → ZMod 5, IsCirculation H₁ φ ∧ (∀ d : E₁, φ d ≠ 0) ∧
        outFromVertex H₁ w₁ φ (e₁ (pairFst p)) + outFromVertex H₁ w₁ φ (e₁ (pairSnd p)) = 0)
    (hpair₂ : ∀ p : Fin 10,
      ∃ ψ : E₂ → ZMod 5, IsCirculation H₂ ψ ∧ (∀ d : E₂, ψ d ≠ 0) ∧
        outFromVertex H₂ w₂ ψ (e₂ (pairFst p)) + outFromVertex H₂ w₂ ψ (e₂ (pairSnd p)) = 0) :
    ∃ (r : Fin 5 → ZMod 5) (φ : E₁ → ZMod 5) (ψ : E₂ → ZMod 5),
      (∀ i : Fin 5, r i ≠ 0) ∧
      IsCirculation H₁ φ ∧ (∀ d : E₁, φ d ≠ 0) ∧
      IsCirculation H₂ ψ ∧ (∀ d : E₂, ψ d ≠ 0) ∧
      (∀ i : Fin 5, outFromVertex H₁ w₁ φ (e₁ i) = -r i) ∧
      (∀ i : Fin 5, outFromVertex H₂ w₂ ψ (e₂ i) = r i) := by
  rcases exists_degreeFive_partition_weights H₁ w₁ e₁ he₁_inj hinc₁ hloop₁ with ⟨a₀, a, hform₁⟩
  rcases exists_degreeFive_partition_weights H₂ w₂ e₂ he₂_inj hinc₂ hloop₂ with ⟨b₀, b, hform₂⟩
  have hcard₁ : ∀ r : Fin 51, ((rayFlows5 H₁ w₁ e₁ (negRepRay5 r)).card : ℤ) = rayVal5 a₀ a r := by
    intro r
    rw [hform₁ (negRepRay5 r) (negRepRay5_nz r) (negRepRay5_sum r)]
    dsimp [rayVal5]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : repRay5 r (pairFst p) + repRay5 r (pairSnd p) = 0
    · have hp' : negRepRay5 r (pairFst p) + negRepRay5 r (pairSnd p) = 0 :=
        (negRepRay5_pair_zero_iff r p).mpr hp
      simp [hp, hp']
    · have hp' : negRepRay5 r (pairFst p) + negRepRay5 r (pairSnd p) ≠ 0 :=
        mt (negRepRay5_pair_zero_iff r p).mp hp
      simp [hp, hp']
  have hcard₂ : ∀ r : Fin 51, ((rayFlows5 H₂ w₂ e₂ (repRay5 r)).card : ℤ) = rayVal5 b₀ b r := by
    intro r
    exact hform₂ (repRay5 r) (repRay5_nz r) (repRay5_sum r)
  have ha_nn : ∀ r : Fin 51, 0 ≤ rayVal5 a₀ a r := fun r => by
    rw [← hcard₁ r]; exact Nat.cast_nonneg _
  have hb_nn : ∀ r : Fin 51, 0 ≤ rayVal5 b₀ b r := fun r => by
    rw [← hcard₂ r]; exact Nat.cast_nonneg _
  have hnorm_ray : ∀ x : Fin 5 → ZMod 5,
      (∀ i : Fin 5, x i ≠ 0) → x 0 + x 1 + x 2 + x 3 + x 4 = 0 →
      ∃ r : Fin 51, ∀ p : Fin 10,
        (x (pairFst p) + x (pairSnd p) = 0) ↔
        (repRay5 r (pairFst p) + repRay5 r (pairSnd p) = 0) := by
    intro x hx_nz hx_sum
    rcases exists_repRay5_of_zeroSum_tuple (x 0) (x 1) (x 2) (x 3) (x 4)
        (hx_nz 0) (hx_nz 1) (hx_nz 2) (hx_nz 3) (hx_nz 4) hx_sum with ⟨r, hr⟩
    have hx_eq : ∀ i : Fin 5, x i = x 0 * repRay5 r i := by
      have hf5 : ∀ k : Fin 5, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by decide
      intro i
      rcases hf5 i with rfl | rfl | rfl | rfl | rfl
      · simpa using hr 0
      · simpa using hr 1
      · simpa using hr 2
      · simpa using hr 3
      · simpa using hr 4
    refine ⟨r, fun p => ?_⟩
    rw [hx_eq (pairFst p), hx_eq (pairSnd p), ← mul_add]
    have hmul_z : ∀ u v : ZMod 5, u ≠ 0 → (u * v = 0 ↔ v = 0) := by decide
    exact hmul_z (x 0) _ (hx_nz 0)
  have ha_tr : ∀ p : Fin 10, 1 ≤ tripodVal5 a₀ a p := by
    intro p
    rcases hpair₁ p with ⟨φ, hφ_c, hφ_nz, hφ_p⟩
    let x : Fin 5 → ZMod 5 := fun i => outFromVertex H₁ w₁ φ (e₁ i)
    have hx_nz : ∀ i : Fin 5, x i ≠ 0 := fun i => by
      dsimp [x, outFromVertex]; split_ifs <;> simp [hφ_nz]
    have hx_sum := sum_outFromVertex_degreeFive_eq_zero he₁_inj hinc₁ hloop₁ hφ_c
    rcases hnorm_ray x hx_nz hx_sum with ⟨r₀, hr₀⟩
    have hr₀_mem : r₀ ∈ tripodRays5 p := by
      rw [tripodRays5, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, (hr₀ p).mp hφ_p⟩
    have hpos : (1 : ℤ) ≤ ((rayFlows5 H₁ w₁ e₁ x).card : ℤ) :=
      Nat.cast_le.mpr (Finset.card_pos.mpr ⟨φ, by simp [rayFlows5, hφ_c, hφ_nz, x]⟩)
    have heq_val : ((rayFlows5 H₁ w₁ e₁ x).card : ℤ) = rayVal5 a₀ a r₀ := by
      rw [hform₁ x hx_nz hx_sum]
      dsimp [rayVal5]
      congr 1
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases hq : repRay5 r₀ (pairFst q) + repRay5 r₀ (pairSnd q) = 0
      · simp [hq, (hr₀ q).mpr hq]
      · simp [hq, mt (hr₀ q).mp hq]
    rw [heq_val] at hpos
    dsimp [tripodVal5]
    have hle := Finset.single_le_sum (fun r _ => ha_nn r) hr₀_mem
    linarith
  have hb_tr : ∀ p : Fin 10, 1 ≤ tripodVal5 b₀ b p := by
    intro p
    rcases hpair₂ p with ⟨ψ, hψ_c, hψ_nz, hψ_p⟩
    let x : Fin 5 → ZMod 5 := fun i => outFromVertex H₂ w₂ ψ (e₂ i)
    have hx_nz : ∀ i : Fin 5, x i ≠ 0 := fun i => by
      dsimp [x, outFromVertex]; split_ifs <;> simp [hψ_nz]
    have hx_sum := sum_outFromVertex_degreeFive_eq_zero he₂_inj hinc₂ hloop₂ hψ_c
    rcases hnorm_ray x hx_nz hx_sum with ⟨r₀, hr₀⟩
    have hr₀_mem : r₀ ∈ tripodRays5 p := by
      rw [tripodRays5, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, (hr₀ p).mp hψ_p⟩
    have hpos : (1 : ℤ) ≤ ((rayFlows5 H₂ w₂ e₂ x).card : ℤ) :=
      Nat.cast_le.mpr (Finset.card_pos.mpr ⟨ψ, by simp [rayFlows5, hψ_c, hψ_nz, x]⟩)
    have heq_val : ((rayFlows5 H₂ w₂ e₂ x).card : ℤ) = rayVal5 b₀ b r₀ := by
      rw [hform₂ x hx_nz hx_sum]
      dsimp [rayVal5]
      congr 1
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases hq : repRay5 r₀ (pairFst q) + repRay5 r₀ (pairSnd q) = 0
      · simp [hq, (hr₀ q).mpr hq]
      · simp [hq, mt (hr₀ q).mp hq]
    rw [heq_val] at hpos
    dsimp [tripodVal5]
    have hle := Finset.single_le_sum (fun r _ => hb_nn r) hr₀_mem
    linarith
  rcases exists_common_ray5_of_tripod_pos ha_nn ha_tr hb_nn hb_tr with ⟨r, har, hbr⟩
  rw [← hcard₁ r] at har
  rw [← hcard₂ r] at hbr
  have hp₁ : 0 < (rayFlows5 H₁ w₁ e₁ (negRepRay5 r)).card := by omega
  have hp₂ : 0 < (rayFlows5 H₂ w₂ e₂ (repRay5 r)).card := by omega
  rcases Finset.card_pos.mp hp₁ with ⟨φ, hφ_mem⟩
  rcases Finset.card_pos.mp hp₂ with ⟨ψ, hψ_mem⟩
  have hφ_p : IsCirculation H₁ φ ∧ (∀ d : E₁, φ d ≠ 0) ∧
      ∀ i : Fin 5, outFromVertex H₁ w₁ φ (e₁ i) = negRepRay5 r i := by
    simpa [rayFlows5] using hφ_mem
  have hψ_p : IsCirculation H₂ ψ ∧ (∀ d : E₂, ψ d ≠ 0) ∧
      ∀ i : Fin 5, outFromVertex H₂ w₂ ψ (e₂ i) = repRay5 r i := by
    simpa [rayFlows5] using hψ_mem
  exact ⟨repRay5 r, φ, ψ, repRay5_nz r, hφ_p.1, hφ_p.2.1, hψ_p.1, hψ_p.2.1, hφ_p.2.2, hψ_p.2.2⟩

end TruthMines.TutteFiveFlowConjecture
