module

public import TruthMines.Results.RationalTwists.Tiles
public import TruthMines.Results.RationalTwists.Cells

/-!
# Density for stable tests in a bounded window

Fix the mesh first, discarding the exceptional cells. Each remaining
cell and residue class is either entirely accepted or entirely rejected.
The error divided by X² tends uniformly to zero as the mesh shrinks.
-/

@[expose] public section

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree TruthMines.Core.NumberTheory.PowerFree.BinaryForms TruthMines.Core.NumberTheory.PowerFree.FiniteCounting
open scoped Classical Topology

noncomputable section

namespace RationalTwists

open TruthMines.Core.NumberTheory.PowerFree.IntegerBoxes (box mem_box)

def selected (L : ℝ) (P : Test) (X : ℝ) := (square (L*X)).filter (P X)

lemma mem_selected {L X : ℝ} {P : Test} {p : Point} :
    p ∈ selected L P X ↔ ht p ≤ L*X ∧ P X p := by
  rw [selected,mem_filter,mem_square]

variable {L X d : ℝ} {P : Test}

private lemma index_mem (hd : 0 < d) (hx : 0 < X) {p : Point} (hp : ht p ≤ L*X) :
    location d (scaled X p) ∈ square (L/d+1) := by
  have hh (a : ℤ) (ha : |(a : ℝ)| ≤ L*X) : ⌊X⁻¹*(a : ℝ)/d⌋ ∈ box (L/d+1) := by
    have h : |X⁻¹*(a : ℝ)/d| ≤ L/d := by
      rw [abs_div,abs_of_pos hd,abs_mul,abs_inv,abs_of_pos hx]
      apply div_le_div_of_nonneg_right _ hd.le
      rw [inv_mul_le_iff₀ hx,mul_comm]
      exact ha
    rw [mem_box,abs_le]
    have h₀ := abs_le.mp h
    constructor <;> linarith [Int.floor_le (X⁻¹*(a : ℝ)/d),Int.lt_floor_add_one (X⁻¹*(a : ℝ)/d)]
  exact mem_product.mpr ⟨hh _ (max_le_iff.mp hp).1,hh _ (max_le_iff.mp hp).2⟩

private lemma mesh_size (hl : 1 ≤ L) (K : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ (K : ℝ) * #(box (L/d+1)) * (16*d^2) ≤ ε := by
  have hp := zero_lt_one.trans_le hl
  let A := 48*((K:ℝ)+1)*(L+1)
  have ha : 0 < A := by unfold A; positivity
  let d := min 1 (ε/A)
  have hd : 0 < d := lt_min one_pos (by positivity)
  have h₁ : d ≤ 1 := min_le_left ..
  have hh : A*d ≤ ε := (le_div_iff₀' ha).mp (min_le_right ..)
  refine ⟨d,hd,?_⟩
  have hb := box_bound (show 1 ≤ L/d+1 by linarith [show 0 ≤ L/d by positivity])
  calc
    _ ≤ (K : ℝ) * (3*(L/d+1)) * (16*d^2) := by gcongr
    _ = 48*(K:ℝ)*(L+d)*d := by field_simp; ring
    _ ≤ A*d := by unfold A; gcongr; linarith
    _ ≤ _ := hh

theorem Stable.density (h : Stable P) (hl : 1 ≤ L)
    (hb : ∀ X : ℝ, 0 < X → ∀ p : Point, P X p → ht p ≤ L*X) :
    HasDensity (fun X => #(selected L P X)) := by
  obtain ⟨m,K,hm,h⟩ := h
  apply HasDensity.approx
  intro ε he
  obtain ⟨d,hd,hsize⟩ := mesh_size hl K he
  let r := box (L/d+1)
  obtain ⟨E,hE,h'⟩ := h r d hd
  let A (i : Point × Point) := i.1 ∉ E ∧
    ∃ (X : ℝ) (p : Point), 0 < X ∧ location d (scaled X p) = i.1 ∧ residue m p = i.2 ∧ P X p
  let s := ((r ×ˢ r) ×ˢ square (2*m)).filter A
  have hr (i : Point × Point) (hi : i ∈ s) : residue m i.2 = i.2 := by
    obtain ⟨_,_,p,_,_,hp,_⟩ := (mem_filter.mp hi).2
    rw [← hp]
    exact same_residue.mpr (residue_congr m p)
  refine ⟨_,tiles_density hm hd s hr,?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ),eventually_ge_atTop (1/d)] with X hx hX
  let t := s.biUnion (tile m d X)
  have ht : t ⊆ selected L P X := by
    intro p hp
    obtain ⟨i,hi,ht⟩ := mem_biUnion.mp hp
    obtain ⟨h₁,h₂⟩ := (mem_tile hm hd hx i p).mp ht
    obtain ⟨h₀,he,Y,q,hy,h₃,h₄,hq⟩ := mem_filter.mp hi
    have ha := location_cell hd (scaled X p)
    have hc := location_cell hd (scaled Y q)
    rw [h₁] at ha
    rw [h₃] at hc
    have hpq : congr m p q := same_residue.mp ((same_residue.mpr h₂).trans
      ((hr _ hi).trans h₄.symm))
    have hh := (h' i.1 (mem_product.mp h₀).1 he X Y hx hy p q ha hc hpq).mpr hq
    exact mem_selected.mpr ⟨hb X hx _ hh,hh⟩
  have hx' : 1 ≤ d*X := (div_le_iff₀' hd).mp hX
  have hk := Bound.uniform (t := E) (fun z _ => location_count hd hx hx' z)
  have hh : (#(selected L P X) : ℝ) ≤ #t + #E*(16*(d*X)^2) := by
    apply compare_count hk
    intro p hp ht'
    obtain ⟨h₁,h₂⟩ := mem_selected.mp hp
    let i := (location d (scaled X p),residue m p)
    refine ⟨i.1,by_contra ?_,rfl⟩
    intro h₀
    apply ht'
    have hi : i ∈ s := mem_filter.mpr ⟨mem_product.mpr ⟨index_mem hd hx h₁,
      mem_square.mpr (residue_bound hm p)⟩,h₀,X,p,hx,rfl,rfl,h₂⟩
    have hc := residue_congr m p
    exact mem_biUnion.mpr ⟨i,hi,(mem_tile hm hd hx i p).mpr ⟨rfl,hc.1.symm,hc.2.symm⟩⟩
  change |(#(selected L P X) : ℝ) - #t| ≤ ε*X^2
  rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (card_le_card ht)))]
  have he' : (#E : ℝ)* (16*d^2) ≤ ε :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hE : (#E : ℝ) ≤ (K:ℝ) * #r)
      (by positivity : 0 ≤ 16*d^2)).trans hsize
  linarith [mul_le_mul_of_nonneg_right he' (sq_nonneg X)]

end RationalTwists
