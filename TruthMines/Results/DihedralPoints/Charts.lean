module

public import TruthMines.Results.DihedralPoints.Orientation

/-!
# A finite list of sectors, contents and residue classes

An axial witness is allowed here. Its residue class gives a positive
main term in an open quadrant too.
-/

@[expose] public section

open TruthMines.Core.NumberTheory.Campana Finset
open scoped Classical

noncomputable section

namespace DihedralPoints

variable {f : Form} {k d A : ℕ} {F v : O f} {B : ℝ}

abbrev Chart (k : ℕ) (F : O f) := ℕ × Signs × ClassPair (modulus k F)

structure Allowed (k : ℕ) (F : O f) (i : Chart k F) : Prop where
  pos : 0 < i.1
  dvd : i.1 ∣ denom f F
  witness : ∃ w : ℕ × ℕ, Nat.Coprime w.1 w.2 ∧ residue (modulus k F) w = i.2.2 ∧
    Parameter k F ((i.1 : O f) * orient f i.2.1 w)

def charts (k : ℕ) (F : O f) : Finset (Chart k F) :=
  if _h : NeZero (modulus k F) then
    ((denom f F).divisors ×ˢ (univ : Finset (Signs × ClassPair (modulus k F)))).filter
      (Allowed k F)
  else ∅

lemma mem_charts {i : Chart k F} (hF : F ≠ 0) :
    i ∈ charts k F ↔ Allowed k F i := by
  let : NeZero (modulus k F) := ⟨(modulus_pos k hF).ne'⟩
  rw [charts,dite_eq_left (inferInstance : NeZero (modulus k F)),mem_filter]
  exact and_iff_right_of_imp fun h => mem_product.mpr
    ⟨Nat.mem_divisors.mpr ⟨h.dvd,(denom_pos _ hF).ne'⟩,mem_univ _⟩

lemma card_charts (k : ℕ) (hF : F ≠ 0) :
    #(charts k F) ≤ denom f F * (4 * modulus k F ^ 2) := by
  let : NeZero (modulus k F) := ⟨(modulus_pos k hF).ne'⟩
  rw [charts,dite_eq_left (inferInstance : NeZero (modulus k F))]
  apply (card_filter_le _ _).trans
  rw [card_product,card_univ]
  exact Nat.mul_le_mul (Nat.card_divisors_le_self _) (by
    simp only [Fintype.card_prod,Fintype.card_bool,ZMod.card,sq]; norm_num)

lemma Allowed.coprime {i : Chart k F} (h : Allowed k F i) :
    IsCoprime i.2.2.1 i.2.2.2 := by
  obtain ⟨w,hw,he,_⟩ := h.witness
  rw [← he]
  exact primitive_residue _ hw

lemma Allowed.parameter (hk : 0 < k) (hF : Admissible k F A)
    {i : Chart k F} (h : Allowed k F i) {w : ℕ × ℕ}
    (hw : Nat.Coprime w.1 w.2) (he : residue (modulus k F) w = i.2.2) :
    Parameter k F ((i.1 : O f) * orient f i.2.1 w) := by
  obtain ⟨u,_,hu,hp⟩ := h.witness
  exact hp.shift hk hF h.dvd ((orient_primitive ..).mpr hw)
    (orient_mod _ _ (he.trans hu.symm))

lemma Lifted.chart (hk : 0 < k) (h : Lifted k B F ((d : O f) * v))
    (hd : 0 < d) (hv : Primitive v) :
    Allowed k F (d,sector f v,residue (modulus k F) (pair f v)) := by
  refine ⟨hd,h.divisor hk (dvd_mul_right ..),pair f v,hv,rfl,?_⟩
  obtain ⟨_,⟨x,y,z,hp,_,rfl⟩,hl⟩ := h
  dsimp only
  rw [orient_pair]
  exact ⟨x,y,z,hp,hl⟩

lemma chart_exists (hk : 0 < k) (hF : Admissible k F A) (h : (lifts k B F).Nonempty) :
    (charts k F).Nonempty := by
  obtain ⟨v,hv⟩ := h
  have hh := (mem_lifts hk hF).mp hv
  have hn := hh.ne_zero hk hF.ne_zero
  obtain ⟨w,hw,he⟩ := factor hn
  rw [he] at hh
  exact ⟨_,(mem_charts hF.ne_zero).mpr (hh.chart hk (content_pos hn) hw)⟩

end DihedralPoints
