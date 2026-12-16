module

public import TruthMines.ErasureMAC.Deficit
public import Mathlib.Analysis.MeanInequalities

/-!
# Reduction of arbitrary independent inputs by the geometric mean
-/

@[expose] public section

noncomputable section

namespace TruthMines.ErasureMAC

open Finset Function Real
open scoped Classical

variable {I : Type} [Fintype I] {s : ℕ} {x : ℝ}

/-- The non-erased output masses are the products of the marginal
probabilities. The remaining probability belongs to one erasure symbol. -/
def entropy (p : Fin s → I → ℝ) :=
  negMulLog (1-∑ i, ∏ u, p u i) + ∑ i, negMulLog (∏ u, p u i)

def geometric (p : Fin s → I → ℝ) (i : I) := ∏ u, (p u i)^((s:ℝ)⁻¹)

def arithmetic (p : Fin s → I → ℝ) (i : I) := ∑ u, (s:ℝ)⁻¹ * p u i

variable {p : Fin s → I → ℝ}

theorem as_score (hs : 2 ≤ s) (hp : ∀ u, IsLaw (p u)) :
    entropy p = score s univ (geometric p) := by
  have he (i : I) : geometric p i ^ s = ∏ u, p u i := by
    unfold geometric
    rw [← prod_pow]
    exact prod_congr rfl (fun u _ ↦ rpow_inv_natCast_pow ((hp u).1 _) (by omega))
  simp only [score,entropy,he]

theorem uniform_sum (hs : 2 ≤ s) : ∑ _u : Fin s, (s:ℝ)⁻¹ = 1 := by
  have hn : (s:ℝ) ≠ 0 := by exact_mod_cast (show s ≠ 0 by omega)
  simp [hn]

theorem arithmetic_sum (hs : 2 ≤ s) (hp : ∀ u, IsLaw (p u)) :
    ∑ i, arithmetic p i = 1 := by
  unfold arithmetic
  rw [sum_comm]
  refine (sum_congr rfl ?_).trans (uniform_sum hs)
  intro u _
  rw [← mul_sum,(hp u).2,mul_one]

theorem means (hs : 2 ≤ s) (hp : ∀ u, IsLaw (p u)) (i : I) :
    geometric p i ≤ arithmetic p i :=
  geom_mean_le_arith_mean_weighted univ (fun _ ↦ (s:ℝ)⁻¹) (fun u ↦ p u i)
    (fun _ _ ↦ by positivity) (uniform_sum hs) (fun u _ ↦ (hp u).1 i)

theorem identical (hs : 2 ≤ s) (hp : ∀ u, IsLaw (p u)) (he : ∑ i, geometric p i = 1)
    (u : Fin s) : p u = geometric p := by
  have hh := (sum_eq_sum_iff_of_le (s := univ) (fun i _ ↦ means hs hp i)).mp
    (he.trans (arithmetic_sum hs hp).symm)
  have hn : (0:ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  funext i
  have ha := hh i (mem_univ i)
  have h := (geom_mean_eq_arith_mean_weighted_iff_of_pos univ
    (fun _ ↦ (s:ℝ)⁻¹) (fun v ↦ p v i) (fun _ _ ↦ by positivity) (uniform_sum hs)
    (fun v _ ↦ (hp v).1 i)).mp ha
  rw [ha]
  unfold arithmetic
  simp_rw [fun v ↦ h v (mem_univ _) u (mem_univ _), ← sum_mul, uniform_sum hs,one_mul]

theorem product_bound (hs : 2 ≤ s) (h : Best s x) (hp : ∀ u, IsLaw (p u)) :
    entropy p ≤ binary s x ∧
    (entropy p = binary s x → ∃ i j : I, i ≠ j ∧ ∀ u, p u = two x i j) := by
  have hh : ∑ i, geometric p i ≤ 1 :=
    (sum_le_sum (fun i _ ↦ means hs hp i)).trans_eq (arithmetic_sum hs hp)
  have hn (i) : 0 ≤ geometric p i :=
    prod_nonneg (fun u _ ↦ rpow_nonneg ((hp u).1 i) _)
  have ha := sub_bound hs h hn hh
  rw [as_score hs hp]
  refine ⟨ha.1,fun hg ↦ ?_⟩
  obtain ⟨h0,i,j,hij,he⟩ := ha.2 hg
  exact ⟨i,j,hij,fun u ↦ (identical hs hp h0 u).trans he⟩

end TruthMines.ErasureMAC
