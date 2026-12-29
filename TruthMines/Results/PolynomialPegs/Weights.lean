module

public import TruthMines.Results.PolynomialPegs.Certificate

@[expose] public noncomputable section

namespace TruthMines.PolynomialPegs
variable {ι : Type} [Fintype ι] [DecidableEq ι]

open Finset

/-- Two positive sample weights are reserved for the extreme time intervals.
Changing the sign of the whole dependence is harmless. -/
structure Weights (ι : Type) [Fintype ι] where
  w : ι → ℝ
  a : ι
  first : 0 < w a
  second : ∃ j, j ≠ a ∧ 0 < w j
  full : ∀ i, w i ≠ 0
  total : ∑ i, w i = 0

namespace Weights

omit [DecidableEq ι] in
theorem choose (h : 3 ≤ Fintype.card ι) (w : ι → ℝ) (hw : ∀ i, w i ≠ 0)
    (ht : ∑ i, w i = 0) :
    ∃ B : Weights ι, B.w = w ∨ B.w = -w := by
  let e := (Fin.castLEEmb h).trans (Fintype.equivFin ι).symm.toEmbedding
  have he : Function.Injective (fun i : Fin 3 => (e i)) := e.injective
  obtain ⟨i,j,hij,heq⟩ : ∃ i j, i ≠ j ∧ (0 < w (e i) ↔ 0 < w (e j)) := by
    by_cases h₁ : 0 < w (e 0) ↔ 0 < w (e 1)
    · exact ⟨0,1,by decide,h₁⟩
    by_cases h₂ : 0 < w (e 0) ↔ 0 < w (e 2)
    · exact ⟨0,2,by decide,h₂⟩
    exact ⟨1,2,by decide,by tauto⟩
  have hn := he.ne hij.symm
  by_cases hh : 0 < w (e i)
  · exact ⟨⟨w,_,hh,⟨_,hn,heq.mp hh⟩,hw,ht⟩,Or.inl rfl⟩
  · have h1 := lt_of_le_of_ne (le_of_not_gt hh) (hw (e i))
    have h2 := lt_of_le_of_ne (le_of_not_gt (mt heq.mpr hh)) (hw (e j))
    exact ⟨⟨-w, e i,neg_pos.mpr h1,⟨_,hn,neg_pos.mpr h2⟩,fun k => neg_ne_zero.mpr (hw k),
      by simp [ht]⟩,Or.inr rfl⟩

variable (B : Weights ι)

def mass : ℝ := ∑ i, max (B.w i) 0

theorem mass_large : B.w B.a < B.mass := by
  obtain ⟨j,hj,hpos⟩ := B.second
  have hl : B.w B.a + B.w j ≤ B.mass := by
    have hh := sum_le_sum_of_subset_of_nonneg
      (show ({B.a,j} : Finset ι) ⊆ univ from subset_univ _)
      (fun i _ _ => le_max_right (B.w i) 0)
    simpa [sum_pair hj.symm, max_eq_left B.first.le, max_eq_left hpos.le,mass] using hh
  linarith

def p := B.w B.a / B.mass

def q := 1 - B.p

theorem mass_pos : 0 < B.mass := B.first.trans B.mass_large
theorem p_pos : 0 < B.p := div_pos B.first B.mass_pos
theorem q_pos : 0 < B.q := sub_pos.mpr ((div_lt_one B.mass_pos).mpr B.mass_large)
omit [DecidableEq ι] in
theorem pq : B.p+B.q = 1 := by unfold q; ring

def pick (X Y Z : ℝ) (i : ι) :=
  if 0 < B.w i then if i = B.a then X else Y else Z

def value (y : ι → ℝ) := ∑ i, B.w i * y i

theorem pick_value (X Y Z : ℝ) :
    B.value (B.pick X Y Z) = B.mass * (B.p * X + B.q * Y - Z) := by
  have hi (i : ι) :
      B.w i * B.pick X Y Z i =
      (if i = B.a then B.w B.a * (X-Y) else 0) +
      max (B.w i) 0 * (Y-Z) + B.w i * Z := by
    by_cases hx : i = B.a
    · subst i
      simp [pick, B.first, max_eq_left B.first.le]
      ring
    rcases (B.full i).lt_or_gt with he|he
    · simp [pick,hx,he.not_gt,max_eq_right he.le]
    · simp [pick,hx,he,max_eq_left he.le]
      ring
  unfold value
  simp_rw [hi]
  rw [sum_add_distrib,sum_add_distrib,← sum_mul,← sum_mul,B.total]
  simp only [sum_ite_eq',mem_univ,ite_true]
  change B.w B.a * (X-Y) + B.mass * (Y-Z) + 0*Z = _
  unfold q p
  have hm := B.mass_pos.ne'
  field_simp
  ring

end Weights

end TruthMines.PolynomialPegs
