module

public import TruthMines.Results.SparseSeries.Extension
public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.BetaExpansion.Powers

/-!
# Power shifts as monomials in a prescribed range

The base contracts at the specified embedding. Its positive height
therefore bounds the actual exponents in any moderate power shift.
This yields a uniform band for every finite linear combination.
-/

@[expose] public section
noncomputable section

namespace TruthMines.BetaDistance

open TruthMines.Core.NumberTheory.Arith TruthMines.Core.NumberTheory.Transcendence
open TruthMines.MahlerPeriods TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.BetaExpansion
open TruthMines.Core.Combinatorics.Words (Sampling along)
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables
open Filter Real Finset
open scoped Classical Topology

open SparseSeries

variable {K T : Type} [Field K] [NumberField K] [Sampling] {α : K}
  {x : T → ℕ → K} {v : T → ℕ → ℂ} {p : ℕ → K}

private theorem indices (hα : 0 < height α) {s : ℕ → K} (hs : s ∈ powers α) :
    ∃ (k : ℕ → ℕ) (D : ℕ), (∀ n, s n = α ^ k n) ∧ ∀ᶠ n in along, k n ≤ D*n := by
  choose k hk using hs.2
  obtain ⟨B,hB,h⟩ := moderate_iff.mp hs.1.1
  obtain ⟨D,hD⟩ := exists_nat_gt (B / height α)
  refine ⟨k,D,hk,?_⟩
  filter_upwards [h] with n hn
  rw [hk,height_pow] at hn
  have he := hn.trans (mul_le_mul_of_nonneg_right ((div_lt_iff₀ hα).mp hD).le
    (Nat.cast_nonneg _))
  rw [mul_right_comm _ (height α)] at he
  exact_mod_cast (le_of_mul_le_mul_right he hα)

theorem write_shifts [Fintype T] (σ : K →ₐ[ℚ] ℂ)
    (hα : 0 < height α) (hp : p ∈ shiftedBy (powers α) x)
    (hv : ∀ t, v t =ᶠ[along] fun n => σ (x t n)) (A : ℕ) :
    ∃ (J : Type) (_ : Fintype J) (c : ℕ → J → K) (u : ℕ → J → Unit → ℕ) (f : J → T),
      Light c ∧ Band A u ∧ ∀ᶠ n in along,
        (∑ j, v (f j) * term σ (fun _ : Unit => α) c u j) n = σ (α^(A*n) * p n) := by
  obtain ⟨R,hr,s,hs,h⟩ := finite_shifts x (fun _ : Unit => p) (fun _ => hp)
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp (h ())
  choose k D hk hD using fun r => indices hα (hs r)
  obtain ⟨W,hW⟩ := Finite.exists_le D
  let u (n : ℕ) (j : T × R) (_ : Unit) := A*n + k j.2 n
  refine ⟨T × R,inferInstance,fun _ => c,u,Prod.fst,?_,⟨A+W,?_⟩,?_⟩
  · intro j
    exact tendsto_const_nhds.div_atTop scale_tendsto
  · filter_upwards [eventually_all.mpr hD] with n hn j
    simp only [weight,u,Fintype.sum_unique,add_mul]
    exact ⟨Nat.le_add_right _ _, Nat.add_le_add_left
      ((hn j.2).trans (Nat.mul_le_mul_right _ (hW j.2))) _⟩
  filter_upwards [eventually_all.mpr hv] with n hn
  have he : p n = ∑ j : T × R, c j * (x j.1 n * α ^ k j.2 n) := by
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,hk]
      using (congrFun hc n).symm
  rw [Finset.sum_apply,he,mul_sum,map_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [Pi.mul_apply,hn,term,mon,Fintype.prod_unique,u,pow_add,map_mul]
  ring

end TruthMines.BetaDistance
