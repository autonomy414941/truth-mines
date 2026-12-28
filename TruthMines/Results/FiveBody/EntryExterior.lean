module

public import TruthMines.Results.FiveBody.EntryErrors

/-!
# Exterior distances and speeds at the start of reversed time
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

open PhaseChange Real TruthMines.FiveBody.System

variable {m : Masses} {X : System} {d r R : ℝ}
variable {ι : Type*} [Fintype ι] {M : ι → ℝ} {hm : ∀ i, 0 < M i}
    {p : Fin 5 ≃ ι} {q u : ℝ → Config ι} {t T A B U E C F K v k : ℝ}

namespace System

lemma reversed_data (X : System) (m : Masses) (Z : Motion) (t : ℝ) :
    (Z.reverse t).q 0 = Z.q t ∧ (Z.reverse t).u 0 = -Z.u t ∧
    ((X.reverse t).binary m).q 0 = (X.binary m).q t ∧
    ((X.reverse t).binary m).u 0 = -(X.binary m).u t ∧
    ((X.reverse t).cluster m).q 0 = (X.cluster m).q t := by
  simp only [cluster,binary,Motion.bary,reverse,Motion.reverse,sub_zero,
    PairMass.center_neg,and_self]

lemma reverse_out_data (X : System) (t : ℝ) :
    (X.reverse t).out.q 0 = X.out.q t ∧ ‖(X.reverse t).out.u 0‖ = ‖X.out.u t‖ := by
  simp only [out,Motion.sub_q,Motion.sub_u,reverse,Motion.reverse,sub_zero,neg_sub_neg]
  exact ⟨trivial,norm_sub_rev _ _⟩

lemma reversed_single {Z : Motion}
    (hz : Z ∈ ({(X.reverse t).left,(X.reverse t).right} : Set Motion)) :
    ∃ Y ∈ ({X.left,X.right} : Set Motion), Z = Y.reverse t := by
  rcases hz with h|h
  · exact ⟨_,Or.inl rfl,h⟩
  · exact ⟨_,Or.inr rfl,h⟩

lemma single_gap {Z : Motion} (hz : Z ∈ ({X.left,X.right} : Set Motion)) :
    X.clearance₃ m t ≤ ‖Z.q t-(X.cluster m).q t‖ := by
  rcases hz with h|h
  · change Z = X.left at h
    subst Z
    exact (min_le_right _ _).trans (min_le_left _ _)
  · change Z = X.right at h
    subst Z
    exact (min_le_right _ _).trans (min_le_right _ _)

lemma reversed_apart (hs : UnitSlab X m t F k r) (hi : X.Isolated m (k^800) t) :
    (X.reverse t).Apart m r (1/r) 0 := by
  have ha := hs.dims
  have hk := ha.large
  have he : r ≤ k^800/2 := by
    rw [le_div_iff₀' (by norm_num)]
    exact (mul_le_mul hk.two ha.upper ha.pos.le hk.kpos.le).trans
      ((pow_succ' k 101).symm.le.trans (hk.power (by decide)))
  have hb : 1/r ≤ k^800 :=
    ((div_le_one ha.pos).mpr ha.one).trans (one_le_pow₀ hk.base)
  refine ⟨by rw [(X.reverse_out_data t).1]; exact hb.trans (hi.gap.trans (min_le_left _ _)),?_⟩
  intro Z hz
  obtain ⟨Y,hy,rfl⟩ := reversed_single hz
  obtain ⟨h₁,_,_,_,h₃⟩ := X.reversed_data m Y t
  have hc : ‖(Y.reverse t-(X.reverse t).cluster m).q 0 - (Y.reverse t-(X.reverse t).binary m).q 0‖
      ≤ m.extent ∧
      ‖(Y.reverse t-(X.reverse t).cluster m).q 0 - (Y.reverse t-(X.reverse t).third).q 0‖
      ≤ m.extent :=
    (X.reverse t).exterior_center_gap m (Y.reverse t)
      (by rw [(X.reverse_y m t).1]; exact (extent_bound hi.size).2)
  have hf := hi.gap.trans (single_gap hy)
  have hg : k^800 ≤ ‖(Y.reverse t-(X.reverse t).cluster m).q 0‖ := by
    rw [Motion.sub_q,h₁,h₃]
    exact hf
  constructor
  · change r ≤ ‖(Y.reverse t-(X.reverse t).binary m).q 0‖
    linarith only [he,hi.large,m.extent_pos,hg,hc.1,norm_sub_norm_le ((Y.reverse t-(X.reverse t).cluster m).q 0)
      ((Y.reverse t-(X.reverse t).binary m).q 0)]
  · change r ≤ ‖(Y.reverse t-(X.reverse t).third).q 0‖
    linarith only [he,hi.large,m.extent_pos,hg,hc.2,norm_sub_norm_le ((Y.reverse t-(X.reverse t).cluster m).q 0)
      ((Y.reverse t-(X.reverse t).third).q 0)]

end System
end TruthMines.FiveBody
