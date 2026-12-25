module

public import TruthMines.Results.UniformCantor.Packing

/-!
# Uniform integer relations up to coefficient error less than one
-/

@[expose] public noncomputable section

namespace TruthMines.Results.UniformCantor

open scoped Classical
open Finset

open PowerSeries Real

variable {S : Finset ℕ} {q : ℕ}

def joint (G H : PowerSeries ℝ) (i : ℕ) := (coeff i H)^2 + (coeff i G)^2

private def vector (S : Finset ℕ) (G H : PowerSeries ℝ) (n : ℕ) : S ⊕ S → ℝ :=
  Sum.elim (fun i => offset H n i.val) (fun i => -offset G n i.val)

private def left (x : Words (S ⊕ S) q) := pack (S := S) (x ∘ Sum.inl)
private def right (x : Words (S ⊕ S) q) := pack (S := S) (x ∘ Sum.inr)

private theorem separate {x y : Words (S ⊕ S) q} (hne : x ≠ y) :
    left x - left y ≠ 0 ∨ right x - right y ≠ 0 := by
  by_contra! h
  have hx := pack_inj (sub_eq_zero.mp h.1)
  have hy := pack_inj (sub_eq_zero.mp h.2)
  exact hne (funext fun i => Sum.rec (fun j => congrFun hx j) (fun j => congrFun hy j) i)

private theorem eval_vector (G H : PowerSeries ℝ) (n : ℕ) (x : Words (S ⊕ S) q) :
    lin univ (vector S G H n) x =
      coeff n (castSeries ↑(left x) * H - castSeries ↑(right x) * G) := by
  rw [map_sub]
  simp only [lin,vector,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,neg_mul,
    sum_neg_distrib,left,right,pack_mul,Function.comp_apply,sub_eq_add_neg]

private theorem vector_weight (G H : PowerSeries ℝ) (n : ℕ) :
    weight univ (vector S G H n) = spread S (joint G H) n := by
  rw [weight,Fintype.sum_sum_type,← sum_add_distrib,spread,
    sum_subtype S (fun _ => Iff.rfl)]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : i.val ≤ n <;> simp [vector,joint,offset,h]

private theorem alphabet (B : ℝ) : ∃ q : ℕ, 1 ≤ q ∧ 18*B + 9 < log q := by
  obtain ⟨q,hq⟩ := exists_nat_gt (exp (18*B+9))
  have hp := (exp_pos _).trans hq
  exact ⟨q,Nat.cast_pos.mp hp,(lt_log_iff_exp_lt hp).mpr hq⟩

theorem approximate (B : ℝ) :
    ∃ K : ℕ, ∀ G H : PowerSeries ℝ, Bounded (joint G H) B →
      ∃ U V : Polynomial ℤ, (U ≠ 0 ∨ V ≠ 0) ∧ length U + length V ≤ K ∧
        ∀ n, |coeff n (castSeries ↑U * H - castSeries ↑V * G)| < 1 := by
  obtain ⟨q,hq,hl⟩ := alphabet B
  have ht : 0 < threshold q := by have : 0 < q := hq; unfold threshold; positivity
  obtain ⟨D,hD⟩ := cover B ht
  refine ⟨D*(2*q) + D*(2*q),?_⟩
  intro G H h
  obtain ⟨S,T,hS,hd,hc,hs⟩ := hD _ h
  obtain ⟨x,y,hne,hxy⟩ := collision (a := vector S G H) (card_pos.mpr hS)
    (by simp [two_mul]) hq hl hc (by simpa only [vector_weight] using hs)
    (by intro U; simp only [vector_weight]; exact spread_sum h S U)
  refine ⟨left x-left y,right x-right y,separate hne,?_,?_⟩
  · exact Nat.add_le_add ((length_sub ..).trans (Nat.mul_le_mul_right _ hd))
      ((length_sub ..).trans (Nat.mul_le_mul_right _ hd))
  · intro n
    have hh := hxy n
    rw [eval_vector,eval_vector,← map_sub] at hh
    rw [Polynomial.coe_sub,Polynomial.coe_sub,map_sub castSeries,map_sub castSeries,
      show (castSeries ↑(left x) - castSeries ↑(left y))*H -
          (castSeries ↑(right x) - castSeries ↑(right y))*G =
        (castSeries ↑(left x)*H - castSeries ↑(right x)*G) -
          (castSeries ↑(left y)*H - castSeries ↑(right y)*G) by ring]
    exact hh

end TruthMines.Results.UniformCantor
