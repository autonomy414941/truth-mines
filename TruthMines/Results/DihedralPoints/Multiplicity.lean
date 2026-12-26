module

public import TruthMines.Results.DihedralPoints.Lifts

/-!
# Exact multiplicity of the integral parametrization

A fiber is a torsor under the roots of unity of order dividing k.
The denominator lemma puts every element of this torsor back in the
same integer lattice.
-/

@[expose] public section

open TruthMines.Core.NumberTheory.Campana Finset Polynomial
open scoped Classical

noncomputable section

namespace DihedralPoints

variable {f : Form} {k A : ℕ} {α F v : O f} {B : ℝ}

def multiplicity (f : Form) (k : ℕ) := #(nthRootsFinset k (1 : K f))

lemma multiplicity_pos (f : Form) (hk : 0 < k) : 0 < multiplicity f k :=
  card_pos.mpr ⟨1, (mem_nthRootsFinset hk _).mpr (one_pow _)⟩

lemma lift_surj (hk : 0 < k) {θ : K f} (h : embed f F * θ^k = embed f α) :
    ∃ v, Lift k F v α ∧ embed f v = denom f F * θ := by
  obtain ⟨v,hv⟩ := lift_integral f hk h
  refine ⟨v,embed_injective f ?_,hv⟩
  rw [map_mul,map_mul,map_pow,map_pow,map_natCast,hv,mul_pow,← h]
  ring

def fiber (k : ℕ) (B : ℝ) (F α : O f) : Finset (O f) :=
  (lifts k B F).filter (fun v => Lift k F v α)

lemma card_fiber (hk : 0 < k) (hF : Admissible k F A) (ha : α ∈ points k B F) :
    #(fiber k B F α) = multiplicity f k := by
  obtain ⟨hα,θ,hθ⟩ := mem_points.mp ha
  have hn := embed_ne hF.ne_zero
  have ht : θ^k ≠ 0 :=
    right_ne_zero_of_mul (hθ ▸ embed_ne hα.ne_zero : embed f F * θ^k ≠ 0)
  have hθ0 : θ ≠ 0 := fun e => ht (by rw [e,zero_pow hk.ne'])
  have hd : (denom f F : K f) ≠ 0 := Nat.cast_ne_zero.mpr (denom_pos _ hF.ne_zero).ne'
  apply card_bij (fun v _ => (embed f v / denom f F) / θ)
  · intro v hv
    have hl := (mem_filter.mp hv).2
    rw [mem_nthRootsFinset hk,div_pow,div_eq_iff ht,one_mul]
    exact mul_left_cancel₀ hn ((hl.rational hF.ne_zero).trans hθ.symm)
  · intro v _ w _ e
    exact embed_injective f ((div_left_inj' hd).mp ((div_left_inj' hθ0).mp e))
  · intro ξ hξ
    have he : embed f F * (ξ * θ)^k = embed f α := by
      rw [mul_pow,(mem_nthRootsFinset hk _).mp hξ,one_mul,hθ]
    obtain ⟨v,hv,hvh⟩ := lift_surj hk he
    exact ⟨v,mem_filter.mpr ⟨(mem_lifts hk hF).mpr ⟨α,hα,hv⟩,hv⟩,
      by rw [hvh,mul_div_cancel_left₀ _ hd,mul_div_cancel_right₀ _ hθ0]⟩

theorem lifts_count (hk : 0 < k) (hF : Admissible k F A) (B : ℝ) :
    #(lifts k B F) = #(points k B F) * multiplicity f k := by
  have he : lifts k B F = (points k B F).biUnion (fiber k B F) := by
    ext v
    rw [mem_biUnion]
    refine ⟨fun h => ?_,fun ⟨_,_,hv⟩ => (mem_filter.mp hv).1⟩
    obtain ⟨α,hα,hv⟩ := (mem_lifts hk hF).mp h
    exact ⟨α,mem_points.mpr ⟨hα,_,hv.rational hF.ne_zero⟩,mem_filter.mpr ⟨h,hv⟩⟩
  have hd : (↑(points k B F) : Set (O f)).PairwiseDisjoint (fiber k B F) := by
    intro α _ β _ he
    refine disjoint_left.mpr ?_
    intro u hu hv
    exact he (Lift.unique (mem_filter.mp hu).2 (mem_filter.mp hv).2 hF.ne_zero)
  rw [he,card_biUnion hd,sum_congr rfl (fun _ ha => card_fiber hk hF ha),sum_const,smul_eq_mul]

end DihedralPoints
