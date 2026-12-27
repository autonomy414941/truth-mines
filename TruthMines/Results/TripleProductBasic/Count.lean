/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.OrdersBound

/-!
# Geometric summation over all orders

Push forward the product of an absolutely summable table family
and a two-sided geometric progression into the shell decomposition.
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open Finset
open scoped Classical

variable {θ : ℝ}

private lemma length_series (ht : 0 < θ) (hθ : θ < 1) :
    Summable (fun a : Atom => θ ^ a.val.1.length) := by
  have hh (a : Letter) : ‖rates θ (fun _ => θ) (fun _ => θ) a‖ < 1 := by
    rcases a with a | (a|a) <;> simpa [rates,Real.norm_of_nonneg ht.le] using hθ
  have hs : Summable (fun t : Table => θ ^ t.length) := by
    apply (table_sum _ hh).summable.congr
    intro t
    rw [prod_rates,frequency,prod_mul_distrib,prod_pow_eq_pow_sum,prod_pow_eq_pow_sum,
      Table.length,size,size,pow_add,pow_add,mul_assoc]
  have hw : Summable (fun _ : Weyl => (1 : ℝ)) := (hasSum_fintype _).summable
  have ha : Summable (fun r : Raw => θ ^ r.1.length) := by
    simpa using hs.mul_of_nonneg hw (fun _ => (pow_pos ht _).le) (fun _ => zero_le_one)
  exact ha.comp_injective (Subtype.val_injective (p := Raw.anchor))

public lemma pooled_series (ht : 0 < θ) (hθ : θ < 1) :
    Summable (fun t : Base × ℤ =>
      ∑ a ∈ pool t.1, θ ^ a.val.1.length * θ ^ t.2.natAbs) := by
  have hp : Summable (fun p : ℤ => θ ^ p.natAbs) := by
    rw [summable_int_iff_summable_nat_and_neg]
    simp only [Int.natAbs_natCast,Int.natAbs_neg,and_self]
    exact summable_geometric_of_lt_one ht.le hθ
  let f : (Base × ℤ) × Atom → ℝ := fun d =>
    if d.2 ∈ pool d.1.1 then θ ^ d.2.val.1.length * θ ^ d.1.2.natAbs else 0
  let g : Atom × ℤ → (Base × ℤ) × Atom := fun d => ((d.1.val.point,d.2),d.1)
  have hg : Function.Injective g := by
    intro a b he
    exact Prod.ext (congrArg (fun t => t.2) he) (congrArg (fun t => t.1.2) he)
  have hf : Summable f := by
    apply (hg.summable_iff _).mp
    · apply ((length_series ht hθ).mul_of_nonneg hp (fun _ => (pow_pos ht _).le)
        (fun _ => (pow_pos ht _).le)).congr
      intro d
      simp only [Function.comp_apply,g,f,mem_pool,ite_true]
    · rintro ⟨⟨x,p⟩,a⟩ hn
      have h : a.val.point ≠ x := fun h => hn ⟨(a,p),Prod.ext
        (Prod.ext h rfl) rfl⟩
      simp only [f,mem_pool,ite_eq_right h]
  apply hf.prod.congr
  intro t
  rw [tsum_eq_sum (s := pool t.1)]
  · apply sum_congr rfl
    intro a ha
    simp only [f,ite_eq_left ha]
  · intro a ha
    simp only [f,ite_eq_right ha]

end TruthMines.Results.TripleProductBasic
