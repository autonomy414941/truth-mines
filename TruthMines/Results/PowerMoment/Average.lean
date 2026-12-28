module

public import TruthMines.Results.PowerMoment.Factors
public import TruthMines.Results.PowerMoment.Unweighted
public import TruthMines.Results.UniformSquarefree.Costs

/-! # An average estimate over diagonal conics -/

@[expose] public section

open Finset Real
open scoped Classical
noncomputable section
namespace PowerMoment

lemma presentation_cost {δ : ℝ} (hd : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {B U n : ℕ}, U ≤ B → n ∈ Icc 1 (U^3) →
      (#n.divisors:ℝ)^2 * cost B U n ≤ C * (B:ℝ)^(9*δ) * bare B U n := by
  obtain ⟨A,hA,h⟩ := UniformSquarefree.divisor_cost hd
  obtain ⟨D,hD,g⟩ := UniformSquarefree.prime_cost (B := 2) (by norm_num) hd
  refine ⟨A^2*2*D,by positivity,?_⟩
  intro B U n hu hn
  obtain ⟨hn,hb⟩ := mem_Icc.mp hn
  have hn' : 0 < n := hn
  have ht : (n:ℝ)^δ ≤ (B:ℝ)^(3*δ) := by
    have le : n ≤ B^3 := hb.trans (Nat.pow_le_pow_left hu 3)
    rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,rpow_natCast_mul (by positivity)]
    exact rpow_le_rpow (by positivity) (by exact_mod_cast le) hd.le
  have hx := (h n hn').trans (mul_le_mul_of_nonneg_left ht hA.le)
  have hy : (2:ℝ)^#n.primeFactors ≤ D*(B:ℝ)^(3*δ) :=
    (g n hn').trans (mul_le_mul_of_nonneg_left ht hD.le)
  have hq : 0 < bare B U n := by unfold bare rate; positivity
  change _ * (2 * _ * bare B U n) ≤ _
  calc
    _ ≤ (A*(B:ℝ)^(3*δ))^2 * (2 * (D*(B:ℝ)^(3*δ)) * bare B U n) := by gcongr
    _ = _ := by
      rw [show 9*δ = (3*δ)*((3:ℕ):ℝ) by push_cast; ring,rpow_mul_natCast (by positivity)]
      ring

theorem cost_sum {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {B U : ℕ}, 0 < U → U ≤ B →
      ∑ w ∈ forms U, cost B U (prod w) ≤ C * (B:ℝ)^(1+ε) * U^2 := by
  let δ := ε/12
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨A,hA,h⟩ := presentation_cost hd
  let M := ∑' w, major δ w
  have hm : 0 ≤ M := tsum_nonneg (major_nn _)
  refine ⟨A*(2*M+1),by positivity,?_⟩
  intro B U hu hb
  have hB := hu.trans_le hb
  apply (forms_cost B U).trans
  calc
    _ ≤ ∑ n ∈ Icc 1 (U^3), A*(B:ℝ)^(9*δ)*bare B U n :=
      sum_le_sum fun _ hn => h hb hn
    _ ≤ A*(B:ℝ)^(9*δ) * ((2*M+1)*B*U^2*(B:ℝ)^(3*δ)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (bare_sum hd hu hb) (by positivity)
    _ = _ := by
      rw [rpow_add (by positivity),rpow_one,
        show ε = 9*δ+3*δ by unfold δ; ring,rpow_add (by positivity)]
      ring

end PowerMoment
