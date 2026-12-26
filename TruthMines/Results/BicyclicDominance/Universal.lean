module

public import TruthMines.Results.BicyclicDominance.Perturb
public import TruthMines.Results.BicyclicCoinvariants.Solution

/-!
# Eliminating both regularity hypotheses
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.BicyclicDominance

open Finset TruthMines.Results.BicyclicCoinvariants
open scoped Classical Matrix PowerSeries

variable {p s : ℕ} [Fact p.Prime]

variable {d a b n : ℕ}

theorem normalized_order (hp : 3 ≤ p) (H C : Mat p s) (E : Fin d → Mat p s)
    (hh : IsUnit (H^p-H)) (hba : b ≤ a) (n : ℕ) :
    size 1 H C E a b n = bound C a b n := by
  have he (a b n : ℕ) : size 1 H C E a b n =
      presented (Y p s*H + (p : Mat p s)*C) E a b n := by
    unfold size operator
    rw [map_one]
    rfl
  rw [bound_as 1 H C E, he, he]
  exact (bicyclic p hp s H C hh d E a b n hba).2

private theorem second_bound (hp : 3 ≤ p) (H C : Mat p s) (E : Fin d → Mat p s)
    (hba : b ≤ a) (n : ℕ) : bound C a b n ≤ size 1 H C E a b n := by
  apply eliminate_loss (size_positive ..) p (Nat.card (Columns p s a b n))
  intro m hm
  obtain ⟨S,hs,hu⟩ := good_second H m hm
  have he := second_estimate 1 H C E hs a b n
  rw [map_one, normalized_order hp _ _ _ hu hba n, repeat_bound] at he
  exact he

private theorem left_op (V A H C : Mat p s) (E : Fin d → Mat p s) (a b n : ℕ) :
    operator (V*A) (V*H) (V*C) (fun i ↦ V*E i) a b n =
      blocks a b n V * operator A H C E a b n := by
  have hy : Commute (Y p s) V := Algebra.commutes _ _
  have he : Y p s * (V*H) + (p : Mat p s)*(V*C) = V * (Y p s*H + (p : Mat p s)*C) := by
    rw [mul_add, ← mul_assoc V, ← hy.eq, mul_assoc, ← mul_assoc V _ C,
      ← Nat.cast_comm p V, mul_assoc (p : Mat p s)]
  unfold operator
  apply AddMonoid.End.ext
  intro f
  simp only [he, map_mul, end_sub, end_add, end_sum, end_mul, map_sub, map_add, map_sum]

theorem left_size (V A H C : Mat p s) (E : Fin d → Mat p s) (hv : IsUnit V)
    (a b n : ℕ) :
    size (V*A) (V*H) (V*C) (fun i ↦ V*E i) a b n = size A H C E a b n := by
  rw [size_ker, size_ker, left_op]
  let D := operator A H C E a b n
  have he : (blocks a b n V * D).ker = D.ker := by
    ext x
    change blocks a b n V (D x) = 0 ↔ D x = 0
    exact ⟨fun h ↦ unit_end (hv.map (blocks a b n)) (h.trans (map_zero _).symm),
      fun h ↦ by rw [h, map_zero]⟩
  exact congrArg (fun U : AddSubgroup (Columns p s a b n) ↦ Nat.card U) he

private theorem first_unit (hp : 3 ≤ p) (A H C : Mat p s) (E : Fin d → Mat p s)
    (ha : IsUnit A) (hba : b ≤ a) (n : ℕ) : bound C a b n ≤ size A H C E a b n := by
  obtain ⟨u,rfl⟩ := ha
  let V : Mat p s := ↑(u⁻¹)
  have hv : IsUnit V := u⁻¹.isUnit
  have he := second_bound hp (V*H) (V*C) (fun i ↦ V*E i) hba n
  rw [bound_as (V*(u : Mat p s)) (V*H) (V*C) (fun i ↦ V*E i), left_size V _ _ _ _ hv,
    ← bound_as (↑u) H C E] at he
  rw [← left_size V (↑u) H C E hv, show V*(u : Mat p s)=1 from u.inv_mul]
  exact he

theorem universal_bound (hp : 3 ≤ p) (A H C : Mat p s) (E : Fin d → Mat p s)
    (hba : b ≤ a) (n : ℕ) : bound C a b n ≤ size A H C E a b n := by
  apply eliminate_loss (size_positive ..) 0 (Nat.card (Columns p s a b n))
  intro m _
  obtain ⟨S, hs, hu⟩ := good_first A m
  rw [← repeat_bound]
  exact (first_unit hp _ _ _ _ hu hba n).trans (first_estimate A H C E hs a b n)

end TruthMines.Results.BicyclicDominance
