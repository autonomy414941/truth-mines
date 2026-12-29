module

public import TruthMines.Results.WeylBlackLens.Kernel
public import TruthMines.Results.WeylBlackLens.Rational
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Metric formula on the approach to any cut
-/

@[expose] public section

namespace TruthMines.Results.WeylBlackLens

noncomputable section

open Set Filter Topology
open scoped Matrix Matrix.Norms.Frobenius
open Matrix
open TruthMines.Results.VacuumLens

namespace End

@[simp] theorem time_label (d : End) : d.labels 0 = 0 := by cases d <;> rfl

@[simp] theorem free_label (d : End) : d.labels 1 = d.other.index := by cases d <;> rfl

@[simp] theorem axis_label (d : End) : d.labels 2 = d.index := by cases d <;> rfl

@[simp] theorem labels_invol (d : End) (i : Fin 3) : d.labels (d.labels i) = i := by
  cases d <;> fin_cases i <;> rfl

end End

namespace Exterior

variable {w : Weyl} {c : Line} {e : Rods} {x i : ℝ} {d : End}

theorem symmetric (h : Exterior w c e) (d : End) (hx : x ∉ d.cuts e) :
    (spectral c e d x)ᵀ = spectral c e d x := by
  have hk := mt (d.locate e x).mp hx
  rw [spectral,End.view,transpose_submatrix,Line.matrix_symm h.regular hk]

theorem below_cut (h : Exterior w c e) (hi : i ∈ d.cuts e) :
    ∀ᶠ x in 𝓝[<] i, d.height e.h x ∉ cuts e ∧
      (c.beside d.other (d.height e.h i)).Regular w (d.height e.h x) ∧
      c.atRod (d.height e.h x) = c.beside d.other (d.height e.h i) ∧
      d.side (cuts e) (d.height e.h x) =
        insert (d.height e.h i) (d.side (cuts e) (d.height e.h i)) := by
  have hi' := (d.locate e i).mpr hi
  have ht := d.to_in e.h i
  filter_upwards [ht.eventually (d.other.nearby hi'),ht.eventually
    (h.regular.side d.other _ hi')] with x hx hg
  rw [End.other_other] at hx
  exact ⟨hx.1,hg ▸ h.regular.rod _ hx.1,hg,hx.2.2⟩

theorem above_cut (h : Exterior w c e) (hi : i ∈ d.cuts e) :
    ∀ᶠ x in 𝓝[>] i, d.height e.h x ∉ cuts e ∧
      (c.beside d (d.height e.h i)).Regular w (d.height e.h x) ∧
      c.atRod (d.height e.h x) = c.beside d (d.height e.h i) ∧
      d.side (cuts e) (d.height e.h x) = d.side (cuts e) (d.height e.h i) := by
  have hi' := (d.locate e i).mpr hi
  have ht := d.to_out e.h i
  filter_upwards [ht.eventually (d.nearby hi'),ht.eventually
    (h.regular.side d _ hi')] with x hx hg
  exact ⟨hx.1,hg ▸ h.regular.rod _ hx.1,hg,hx.2.1⟩

theorem above_value (h : Exterior w c e) (hi : i ∈ d.cuts e) :
    ∀ᶠ x in 𝓝[>] i, let k := d.height e.h x
                     let T := d.side (cuts e) (d.height e.h i)
                     let Y := c.walk d T k
                     c.matrix d (cuts e) k =
                       Y * (c.beside d (d.height e.h i)).value w k * Yᵀ := by
  filter_upwards [h.above_cut hi] with x hx
  dsimp only
  rw [Line.reconstruction h.regular hx.1,Line.crossed,hx.2.2.1,hx.2.2.2]

theorem horizon_zero (h : Exterior w c e) (d : End) : 0 ∈ d.cuts e :=
  Side.zero (h.axes d.other).endpt

theorem cut_at (h : Exterior w c e) (d : End) :
    (d.chain e).tip ∈ d.cuts e := Side.near (h.axes d).last

end Exterior

/-! ## Ordering the angular generators in the exterior -/

variable {w : Weyl} {c : Line} {e : Rods} {i j : ℝ} {d : End}

theorem Axes.preceding (h : Axes w c e d) (hl : e.h < i) :
    ∃ t ∈ d.sites e, adjacent (d.sites e) t i := by
  let T := (d.sites e).filter (· < i)
  have ht : T.Nonempty := ⟨e.h,Finset.mem_filter.mpr ⟨h.endpt,hl⟩⟩
  obtain ⟨hm,hh⟩ := Finset.mem_filter.mp (T.max'_mem ht)
  refine ⟨_,hm,hh,fun x hx => ?_⟩
  rcases le_or_gt i x with hs | hs
  · exact Or.inr hs
  · exact Or.inl (T.le_max' _ (Finset.mem_filter.mpr ⟨hx,hs⟩))

namespace Exterior

theorem outer_site (H : Exterior w c e) (hl : e.h ≤ i)
    (hj : j ∈ d.side (cuts e) (d.height e.h i)) :
    d.height e.h j ∈ d.sites e ∧ i < d.height e.h j := by
  obtain ⟨hj,ho⟩ := End.mem_side.mp hj
  have ht := (d.before_height e.h (d.height e.h j) i).mp (by rwa [d.height_twice])
  refine ⟨?_,ht⟩
  rcases (d.mem_cuts e _).mp ((d.locate' e _).mpr hj) with h|h
  · exact h
  · have hy := ((H.axes d.other).bounds _ h).1
    linarith [H.horizon.length]

theorem tip_empty (H : Exterior w c e) (d : End) :
    d.side (cuts e) (d.height e.h (d.chain e).tip) = ∅ := by
  have hs := H.axes d
  apply Finset.eq_empty_of_forall_notMem
  intro j hj
  obtain ⟨he,ht⟩ := H.outer_site (hs.bounds _ hs.last).1 hj
  exact ht.not_ge (hs.bounds _ he).2

theorem tip_outer (H : Exterior w c e) (d : End) :
    ∀ᶠ x in 𝓝[>] (d.chain e).tip, spectral c e d x =
      d.view ((c.outer d).value w (d.height e.h x)) ∧
      (c.outer d).Regular w (d.height e.h x) := by
  filter_upwards [H.above_value (H.cut_at d),H.above_cut (H.cut_at d)] with x hx hg
  have hu := hg.2.1
  rw [(H.axes d).outer] at hu
  refine ⟨?_,hu⟩
  rw [spectral,hx,H.tip_empty,(H.axes d).outer,Line.walk_empty,transpose_one,one_mul,mul_one]

theorem far_outer (H : Exterior w c e) (d : End) :
    ∀ᶠ x in atTop, spectral c e d x =
      d.view ((c.outer d).value w (d.height e.h x)) ∧
      (c.outer d).Regular w (d.height e.h x) := by
  have ht := d.to_infinity e.h
  filter_upwards [ht.eventually (d.beyond (cuts e)),ht.eventually (H.regular.endRod d)]
    with x hx he
  have hu := H.regular.rod _ hx.1
  rw [he] at hu
  refine ⟨?_,hu⟩
  rw [spectral,Line.reconstruction H.regular hx.1,Line.crossed,hx.2,he,
    Line.walk_empty,transpose_one,one_mul,mul_one]

theorem one_corner (H : Exterior w c e) (hi : i ∈ d.sites e)
    (ha : adjacent (d.sites e) i (d.chain e).tip) :
    d.side (cuts e) (d.height e.h i) = {d.height e.h (d.chain e).tip} := by
  ext j
  rw [Finset.mem_singleton]
  constructor
  · intro hj
    obtain ⟨he,ht⟩ := H.outer_site ((H.axes d).bounds _ hi).1 hj
    have hu := le_antisymm ((H.axes d).bounds _ he).2 ((ha.2 _ he).resolve_left ht.not_ge)
    rw [← hu,d.height_twice]
  · rintro rfl
    exact End.mem_side.mpr ⟨d.at_site (H.axes d).last,(d.before_height _ _ _).mpr ha.1⟩

end Exterior

end

end TruthMines.Results.WeylBlackLens
