module

public import TruthMines.ThermalPressure.Inside
public import TruthMines.ThermalPressure.Factor

/-!
# Moving local words through one transfer step
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.ThermalPressure

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory
open MeasureTheory WilsonTransfer SU2WilsonBessel WilsonWeakCoupling CompactHarmonic WilsonThermal
open scoped ENNReal InnerProductSpace ComplexConjugate

variable {L : ℕ} [NeZero L]

/-- Conjugation giving the local word seen from the kinetic part of the
transfer. Opposite parameters give inverse maps. -/
def dress (β : ℝ) (X : Op L) : Op L :=
  (wall Finset.univ (-β)).M * X * (wall Finset.univ β).M

theorem dress_add (β γ : ℝ) (X : Op L) : dress β (dress γ X) = dress (β+γ) X := by
  unfold dress
  simp only [← mul_assoc, wall_add]
  have h : (wall (L := L) Finset.univ γ).M * (wall Finset.univ β).M =
      (wall Finset.univ (β+γ)).M := by rw [wall_add, add_comm γ β]
  rw [← neg_add, mul_assoc ((wall (L := L) Finset.univ (-(β+γ))).M * X), h]

theorem undress (β : ℝ) (X : Op L) : dress β (dress (-β) X) = X := by
  rw [dress_add, add_neg_cancel, dress, neg_zero, wall_zero, one_mul, mul_one]

private theorem strip {E : Type*} [Monoid E] (a b c d x : E)
    (hc : Commute b x) (he : b*c=1) : a*b*x*(c*d) = a*x*d := by
  rw [mul_assoc a b, hc.eq]
  simp only [mul_assoc]
  rw [← mul_assoc b c, he, one_mul]

/-- Exterior weights cancel exactly. No bound on the norm of the
inverse weight of the entire spatial slice is used. -/
theorem dress_local {s : Finset (Edge L)} {X : Op L} (hx : Inside s X) (β : ℝ) :
    dress β X = (wall (touched s) (-β)).M * X * (wall (touched s) β).M := by
  let t := touched s
  have hc := (hx.commute (Inside.outside s (-β)) disjoint_compl_right).symm
  have ha : (wall Finset.univ (-β)).M = (wall t (-β)).M * (wall tᶜ (-β)).M := by
    rw [← wall_union disjoint_compl_right, Finset.union_compl]
  have hb : (wall Finset.univ β).M = (wall tᶜ β).M * (wall t β).M := by
    rw [← wall_union disjoint_compl_left, Finset.union_comm, Finset.union_compl]
  unfold dress
  rw [ha, hb]
  exact strip (wall t (-β)).M (wall tᶜ (-β)).M (wall tᶜ β).M (wall t β).M X hc
    (by rw [wall_add, neg_add_cancel, wall_zero])

/-- The resulting word is supported on at most one additional layer. -/
theorem inside_dress {s : Finset (Edge L)} {X : Op L} (hx : Inside s X) (β : ℝ) :
    Inside (shell s) (dress β X) := by
  rw [dress_local hx]
  exact ((Inside.nearby _ _).mul (hx.mono Finset.subset_union_left)).mul (Inside.nearby _ _)

def forward (s : Finset (Edge L)) (β : ℝ) {q : LinkFn} (hq : Central q) (X : Op L) : Op L :=
  dress (-β) (layer s (stepK_central β) * X * layer s hq)

def smoothed (s : Finset (Edge L)) (β : ℝ) {q : LinkFn} (hq : Central q) (X : Op L) : Op L :=
  dress β (X * layer s (hq.smooth β))

theorem next_dress (s : Finset (Edge L)) (β : ℝ) {q : LinkFn} (hq : Central q) (X : Op L) :
    dress β (dress (-(2*β)) (layer s (stepK_central β) * X * layer s hq)) =
      forward s β hq X := by
  rw [dress_add, show β + -(2*β) = -β by ring]
  rfl

private theorem slide {E : Type*} [Monoid E] (k c x d : E)
    (hk : Commute k c) (hc : Commute x c) (hd : Commute d (k*c)) :
    k*x*d*(k*c) = (k*c)*(x*(k*d)) := by
  have h : k * x * (k*c) = k*c*x*k := by
    conv_lhs => rw [hk.eq, mul_assoc k x, ← mul_assoc x, hc.eq]
    simp only [mul_assoc]
  rw [mul_assoc, hd.eq, ← mul_assoc, h]
  simp only [mul_assoc]

private theorem factor_slide {E : Type*} [Monoid E] (w i k x y : E)
    (h1 : i*w=1) (h2 : w*i=1) (h : x*k=k*y) :
    w*x*i*(w*k*w) = w*k*w*(i*y*w) := by
  simp only [mul_assoc]
  rw [← mul_assoc i w, h1, one_mul, ← mul_assoc x k, h, mul_assoc k y,
    ← mul_assoc w i, h2, one_mul]

set_option maxHeartbeats 550000 in
/-- A single adjoint transport through the *actual* Wilson transfer.
The support assumption belongs to X, the conjugated insertion. -/
theorem forward_transfer {s : Finset (Edge L)} {X : Op L} (hx : Inside s X)
    {β : ℝ} (hβ : 0 ≤ β) {q : LinkFn} (hq : Central q) :
    forward s β hq X * (transfer 2 (cube L) hβ).op =
      (transfer 2 (cube L) hβ).op * smoothed s β hq X := by
  rw [factor_transfer L hβ]
  simp only [forward, smoothed, dress, neg_neg]
  refine factor_slide (wall (L := L) Finset.univ β).M (wall Finset.univ (-β)).M
    (layer Finset.univ (stepK_central β)) _ _ ?_ ?_ ?_
  · rw [wall_add, neg_add_cancel, wall_zero]
  · rw [wall_add, add_neg_cancel, wall_zero]
  rw [← layer_smooth, layer_split s]
  refine slide _ _ _ _ (layer_commute ..) ?_ ?_
  · exact hx.commute (Inside.layer_mem _ _) disjoint_compl_right
  · rw [← layer_split]
    exact layer_commute ..

end TruthMines.ThermalPressure
