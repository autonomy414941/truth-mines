module

public import TruthMines.Results.TruncatedRank.Balance
import Mathlib.Tactic.FieldSimp

/-! Fractional matchings on the integer simplex with uniform marginals. -/

@[expose] public section


open Finset Module MvPolynomial

namespace TruthMines.Results.TruncatedRank
noncomputable section

variable {I : Type} [Fintype I]

variable {D : ℕ} {h : I → ℕ} {P : Poly I}

private def mass (h : I → ℕ) (P : Poly I) (e : I →₀ ℕ) : ℝ :=
  P.coeff e * P.coeff e * weight h e

private theorem mass_pos (hp : Balanced D h P) (e : I →₀ ℕ) (he : e ∈ P.support) :
    0 < mass h P e :=
  mul_pos (mul_self_pos.mpr (mem_support_iff.mp he)) (weight_pos (hp.inside e he))

private theorem total_pos (hp : Balanced D h P) : 0 < ∑ e ∈ P.support, mass h P e := by
  apply sum_pos (mass_pos hp)
  by_contra! hz
  apply hp.ne
  ext e
  have he : e ∉ P.support := by simp [hz]
  simpa using not_ne_iff.mp (mt mem_support_iff.mpr he)

def prefixSum (w : ℕ → ℝ) (q : ℕ) := ∑ a ∈ range (q+1), w a

private theorem marginal (hp : Balanced D h P) (i : I) (w : ℕ → ℝ) :
    ∑ e ∈ P.support, mass h P e * w (e i) =
      pairing h P (part i 0 P) * prefixSum w (h i) := by
  unfold prefixSum
  rw [mul_sum]
  have he := sum_congr (s₁ := range (h i+1)) rfl (fun q hq =>
    congrArg (· * w q) (equal_parts hp i q (Nat.le_of_lt_succ (mem_range.mp hq))))
  rw [← he]
  simp only [pairing,part_coeff,sum_mul]
  rw [sum_comm (s := range (h i+1))]
  apply sum_congr rfl
  intro e hm
  have hb : e i ∈ range (h i+1) := mem_range.mpr (Nat.lt_succ_of_le (hp.inside e hm i))
  simp [mul_ite,ite_mul,hb,mass]

private theorem uniform (hp : Balanced D h P) (i : I) (w : ℕ → ℝ) :
    ∑ e ∈ P.support, mass h P e * w (e i) =
      (∑ e ∈ P.support, mass h P e) * (prefixSum w (h i) / (h i+1 : ℝ)) := by
  have he := marginal hp i (fun _ => 1)
  simp [prefixSum] at he
  rw [marginal hp,he]
  have hn : (h i : ℝ)+1 ≠ 0 := by positivity
  field_simp

def Covers (D : ℕ) (w : I → ℕ → ℝ) : Prop :=
  ∀ a : I → ℕ, ∑ i, a i = D → 1 ≤ ∑ i, w i (a i)

theorem uniform_bound (hm : 2 ≤ Fintype.card I) (hw : Widths D h)
    {w : I → ℕ → ℝ} (hc : Covers D w) :
    1 ≤ ∑ i, prefixSum (w i) (h i) / (h i + 1 : ℝ) := by
  obtain ⟨P,hp⟩ := balanced_exists hm hw
  apply le_of_mul_le_mul_left _ (total_pos hp)
  rw [mul_one,mul_sum]
  simp_rw [← uniform hp]
  rw [sum_comm (s := univ)]
  refine sum_le_sum fun e he => ?_
  rw [← mul_sum]
  exact le_mul_of_one_le_right (mass_pos hp e he).le (hc e (hp.total e he))

def objective (C : I → ℝ) (h : I → ℕ) := ∑ i, C i / (h i + 1 : ℝ)

theorem objective_bound (hm : 2 ≤ Fintype.card I) (hw : Widths D h)
    {w : I → ℕ → ℝ} (hn : ∀ i j, 0 ≤ w i j) (hc : Covers D w) :
    1 ≤ objective (fun i => prefixSum (w i) D) h := by
  refine (uniform_bound hm hw hc).trans (sum_le_sum fun i _ =>
    div_le_div_of_nonneg_right ?_ (by positivity))
  exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ (hw.1 i)))
    fun j _ _ => hn i j

end
end TruthMines.Results.TruncatedRank
