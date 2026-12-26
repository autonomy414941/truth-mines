module

public import TruthMines.Results.TwistDivisors.Local.Roots
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Factoring the reciprocal blocks into linear factors -/

@[expose] public section
noncomputable section

namespace TruthMines.Results.TwistDivisors.Selberg

open TruthMines.Results.HybridDensity
open Complex Filter Set Topology
open scoped ComplexConjugate

open Polynomial LocalTheory

def poly (m : ℕ) (t : ℝ) : ℂ[X] :=
  1 - C (t:ℂ) * X - C (t:ℂ) * X^(m-1) + X^m

lemma eval_poly (m : ℕ) (t : ℝ) (z : ℂ) : (poly m t).eval z = block m t z := by
  simp [poly,block]

lemma poly_props {m : ℕ} (hm : 2 ≤ m) (t : ℝ) :
    (poly m t).Monic ∧ (poly m t).natDegree = m := by
  let g : ℂ[X] := 1-C (t:ℂ)*X-C (t:ℂ)*X^(m-1)
  have hg : g.natDegree < m := by
    refine (natDegree_sub_le _ _).trans_lt (max_lt ?_ ?_)
    · apply (natDegree_sub_le _ _).trans_lt
      exact max_lt (by simp;omega) ((natDegree_C_mul_le _ _).trans_lt (by simp;omega))
    exact (natDegree_C_mul_X_pow_le _ _).trans_lt (by omega)
  have hl : g.natDegree < (X^m : ℂ[X]).natDegree := by rwa [natDegree_X_pow]
  have hd : g.degree < (X^m : ℂ[X]).degree :=
    degree_lt_degree (by simpa using hl)
  exact ⟨(monic_X_pow m).add_of_right hd,
    (natDegree_add_eq_right_of_natDegree_lt hl).trans (natDegree_X_pow _)⟩

lemma list_roots {f : ℂ[X]} {m : ℕ} (h : f.Monic) (hd : f.natDegree = m) :
    ∃ a : Fin m → ℂ, (∀ j, f.eval (a j) = 0) ∧ ∀ z, f.eval z = ∏ j, (z - a j) := by
  let l := f.roots.toList
  have hs := IsAlgClosed.splits f
  have he : l.length = m := by
    rw [← hd,hs.natDegree_eq_card_roots]
    exact Multiset.length_toList _
  rw [← he]
  refine ⟨l.get,fun j => (mem_roots h.ne_zero).mp ?_,fun z => ?_⟩
  · simpa only [l,Multiset.mem_toList] using l.get_mem j
  rw [hs.eval_eq_prod_roots,h,one_mul,← Multiset.prod_map_toList]
  change (l.map _).prod = _
  conv_lhs => rw [← List.ofFn_get l,List.map_ofFn,List.prod_ofFn]
  rfl

lemma reciprocal {m : ℕ} (hm : 2 ≤ m) (t : ℝ) {z : ℂ} (hz : z ≠ 0) :
    z^m * block m t z⁻¹ = block m t z := by
  have he : z^m = z^(m-1)*z := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  rw [block,block,inv_pow,inv_pow,he]
  field_simp
  ring

lemma spectrum {m : ℕ} (hm : 2 ≤ m) {t : ℝ} (ht : |t| < 1) :
    ∃ a : Fin m → ℂ, (∀ j, ‖a j‖ = 1) ∧ ∀ z, block m t z = ∏ j, (1 - a j * z) := by
  obtain ⟨h,h'⟩ := poly_props hm t
  obtain ⟨a,h₁,h₂⟩ := list_roots h h'
  refine ⟨a, fun j => norm_root (by omega : 1 ≤ m) ht (by rw [← eval_poly];exact h₁ j),
    fun z => ?_⟩
  by_cases hz : z = 0
  · simp [hz,block,show m - 1 ≠ 0 by omega,show m ≠ 0 by omega]
  rw [← reciprocal hm t hz,← eval_poly,h₂,show z^m = ∏ _ : Fin m, z by simp,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => by rw [mul_sub,mul_inv_cancel₀ hz,mul_comm]

end TruthMines.Results.TwistDivisors.Selberg
