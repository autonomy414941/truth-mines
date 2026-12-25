module

public import TruthMines.Results.CubicStrength.Statement
import TruthMines.Results.CubicStrength.Descent
import TruthMines.Results.CubicStrength.Pairing

/-!
# Proofs for Cubic Strength Under Scalar Extension
-/

open Module MvPolynomial
open TruthMines.Core.Algebra.TensorStrength TruthMines.Core.FieldTheory.InseparableGeneration

namespace TruthMines.Results.CubicStrength

noncomputable section

public theorem bounds : Claim.bounds := by
  intro K _ p _ _ hp h m
  let E := AlgebraicClosure K
  obtain ⟨t, ht, hd⟩ := independent_roots (E := E) h (3 * m)
  let L := IntermediateField.adjoin K (Set.range t)
  have he : finrank K L = p ^ (3 * m) := hd
  have : FiniteDimensional K L := FiniteDimensional.of_finrank_pos (he.symm ▸
    (show 0 < p ^ (3 * m) from pow_pos (by omega) _))
  let b := (finBasis K L).reindex (finCongr he)
  obtain ⟨D, hD⟩ := Projective.exists_dual_eq_one K (one_ne_zero : (1 : E) ≠ 0)
  let T := table D (fun i => (b i : E))
  refine ⟨cubic T, homogeneous T, ?_, ?_⟩
  · simpa only [Fintype.card_fin] using half hp L D hD b
  · obtain ⟨U, hc, hu⟩ := extension t ht D (fun i => (b i : E)) (fun i => (b i).property)
    rw [geometric, map_cubic]
    have hv (x) (hx : x ∈ U) : eval x (cubic (changeField T)) = 0 :=
      (eval_cubic _ _).trans (hu _ hx _ hx _ hx)
    exact (Nat.mul_le_mul_right _ ((strength_le hp (homogeneous _) U hv).trans hc)).trans
      (tail_bound m p (by omega))

private theorem failure {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    (hp : 3 < p) (h : ¬ ∃ b : List K, Generates p b) (C : ℕ) :
    ∃ (N : ℕ) (P : MvPolynomial (Fin N) K), P.IsHomogeneous 3 ∧ C * geometric P < strength P := by
  let k := 2 * C
  let m := 5 * k
  have he : k * 27 ^ m < 32 ^ m := exp_gap_27_32 k
  obtain ⟨P, hP, hg, hu⟩ := bounds hp h m
  refine ⟨_, P, hP, ?_⟩
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le 2)
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le (32 ^ m))
  calc
    _ = k * (geometric P * 32 ^ m) := by unfold k; simp only [mul_assoc]
    _ ≤ k * (p ^ (3 * m) * 27 ^ m) := Nat.mul_le_mul_left _ hu
    _ = p ^ (3 * m) * (k * 27 ^ m) := mul_left_comm _ _ _
    _ < p ^ (3 * m) * 32 ^ m := Nat.mul_lt_mul_of_pos_left he (pow_pos (by omega) _)
    _ ≤ _ := Nat.mul_le_mul_right _ hg

public theorem classification : Claim.classification := by
  intro K _ p _ _ hp
  constructor
  · rintro ⟨C, hC⟩
    by_contra h
    obtain ⟨_, P, hP, he⟩ := failure hp h C
    exact he.not_ge (hC _ P hP)
  · rintro ⟨b, hb⟩
    exact ⟨3 ^ (b.length + 1), fun _ _ _ h => comparison hp b hb h⟩

public theorem counterexample : Claim.counterexample := by
  intro p _ hp C
  obtain ⟨N, P, hP, he⟩ := failure hp (not_generated p) C
  exact ⟨N, P, hP, he, fun _ hr G hd ha => he.not_ge ((generators_bound hp hP G hd ha).trans hr)⟩

end

end TruthMines.Results.CubicStrength
