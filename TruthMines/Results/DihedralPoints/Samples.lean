module

public import TruthMines.Results.DihedralPoints.Charts

/-!
# Coordinates on the open quadrants of each parameter ellipse
-/

@[expose] public section

open TruthMines.Core.NumberTheory.Campana Finset
open scoped Classical

noncomputable section

namespace DihedralPoints

variable {f : Form} {k d A : ℕ} {F v : O f} {X : ℝ} {i j : Chart k F} {u w : ℕ × ℕ}

def samples (k : ℕ) (F : O f) (A : ℕ) (X : ℝ) (i : Chart k F) :=
  (shape f).primitive (scale k F A i.1 * X) i.2.2

def vector (k : ℕ) (F : O f) (i : Chart k F) (w : ℕ × ℕ) :=
  (i.1 : O f) * orient f i.2.1 w

lemma mem_samples (hF : Admissible k F A) (hX : 0 < X) (hi : Allowed k F i) :
    w ∈ samples k F A X i ↔
      ((N f (orient f i.2.1 w) : ℝ) ≤ (scale k F A i.1 * X)^2 ∧ 0 < w.1 ∧ 0 < w.2) ∧
      residue (modulus k F) w = i.2.2 ∧ Nat.Coprime w.1 w.2 := by
  rw [samples,Form.primitive,mem_filter,Form.cell,mem_filter,
    Form.mem_disc _ (mul_pos (scale_pos hF hi.pos) hX).le,orient_N,and_assoc]

lemma vector_lift (hk : 0 < k) (hF : Admissible k F A) (hX : 0 < X)
    (hi : Allowed k F i) (hw : w ∈ samples k F A X i) :
    vector k F i w ∈ lifts k (X^(2*k)) F ∧ Regular (vector k F i w) := by
  obtain ⟨⟨he,hp⟩,hr,hc⟩ := (mem_samples hF hX hi).mp hw
  rw [mem_lifts hk hF,vector,lifted_iff hk hF hi.pos,regular_scale hi.pos,orient_regular]
  exact ⟨⟨hi.parameter hk hF hc hr,he⟩,hp⟩

lemma vector_inj (hF : Admissible k F A) (hX : 0 < X)
    (hi : Allowed k F i) (hu : u ∈ samples k F A X i)
    (hj : Allowed k F j) (hw : w ∈ samples k F A X j)
    (he : vector k F i u = vector k F j w) : i = j ∧ u = w := by
  obtain ⟨⟨_,hp⟩,hr,hc⟩ := (mem_samples hF hX hi).mp hu
  obtain ⟨_,hs,hd⟩ := (mem_samples hF hX hj).mp hw
  obtain ⟨ht,hv⟩ := factor_unique ((orient_primitive f i.2.1 u).mpr hc)
    ((orient_primitive f j.2.1 w).mpr hd) hi.pos he
  obtain ⟨hb,rfl⟩ := orient_inj f hp hv
  exact ⟨Prod.ext ht (Prod.ext hb (hr.symm.trans hs)),rfl⟩

lemma vector_surj (hk : 0 < k) (hF : Admissible k F A) (hX : 0 < X)
    (hv : v ∈ lifts k (X^(2*k)) F) (hr : Regular v) :
    ∃ i ∈ charts k F, ∃ w ∈ samples k F A X i, vector k F i w = v := by
  have hh := (mem_lifts hk hF).mp hv
  have hn := hh.ne_zero hk hF.ne_zero
  have hd := content_pos hn
  obtain ⟨w,hw,he⟩ := factor hn
  rw [he] at hh
  rw [he,regular_scale hd] at hr
  have hi := hh.chart hk hd hw
  refine ⟨_,(mem_charts hF.ne_zero).mpr hi,pair f w,(mem_samples hF hX hi).mpr ?_,?_⟩
  · dsimp only
    rw [orient_pair]
    exact ⟨⟨((lifted_iff hk hF hd X).mp hh).2,(regular_pair ..).mp hr⟩,rfl,hw⟩
  · simpa only [vector,orient_pair] using he.symm

end DihedralPoints
