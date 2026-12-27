module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonThermal.Test
public import TruthMines.Core.MeasureTheory.GaugeTheory.FiniteVolumeWilsonMeasure

/-!
# Bounds for physical Wilson slab moments

Use products of the supremum norms in a spatial word and the absolute
sum over a finite linear combination. These bounds do not involve the
spatial size, the inverse partition function or the norm of the transfer.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonThermal

open WilsonTransfer _root_.MeasureTheory

variable {N w : ℕ} {S : Fin 3 → ℕ} [∀ j, NeZero (S j)]

namespace SliceObs

def cap (F : SliceObs S N) : ℝ := ‖F.1‖

theorem cap_nonneg (F : SliceObs S N) : 0 ≤ F.cap := norm_nonneg _

@[simp] theorem cap_one : (1 : SliceObs S N).cap = 1 := by
  change ‖(1 : C(SliceSpace S N, ℂ))‖ = 1
  exact norm_one

theorem cap_mul (F G : SliceObs S N) : (F*G).cap ≤ F.cap * G.cap :=
  norm_mul_le F.1 G.1

@[simp] theorem cap_star (F : SliceObs S N) : (star F).cap = F.cap := norm_star _

end SliceObs

namespace Word

open SliceObs

def cap (X : Word S N) : ℝ := (X.front.map SliceObs.cap).prod * X.last.cap

private theorem nonneg_front (l : List (SliceObs S N)) :
    0 ≤ (l.map SliceObs.cap).prod := by
  induction l with
  | nil => exact zero_le_one
  | cons f l ih => exact mul_nonneg f.cap_nonneg ih

theorem cap_nonneg (X : Word S N) : 0 ≤ X.cap :=
  mul_nonneg (nonneg_front X.front) X.last.cap_nonneg

@[simp] theorem cap_free (n : ℕ) : (free (S := S) (N := N) n).cap = 1 := by
  simp [free, cap, List.map_replicate, List.prod_replicate]

@[simp] theorem cap_reflect (X : Word S N) : X.reflect.cap = X.cap := by
  obtain ⟨l,g⟩ := X
  induction l with
  | nil => simp [reflect, cap]
  | cons f l ih =>
    change (Word.mk ((Word.mk l g).reflect.front ++ [(Word.mk l g).reflect.last])
      (star f)).cap = _
    simp only [cap, List.map_append, List.prod_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, cap_star] at ih ⊢
    rw [ih]
    ring

theorem cap_join (X Y : Word S N) : (X.join Y).cap ≤ X.cap * Y.cap := by
  obtain ⟨_ | ⟨f,l⟩,g⟩ := Y
  · simp only [join, cap, List.map_nil, List.prod_nil, one_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (cap_mul _ _) (nonneg_front _)
  · simp only [join, cap, List.map_append, List.prod_append, List.map_cons, List.prod_cons]
    apply le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (cap_mul _ _) (nonneg_front _))
        (nonneg_front _)) g.cap_nonneg)
    exact le_of_eq (by ring)

variable {p : ℕ} [NeZero p]

theorem caps_slices (X : Word S N) (h : X.width < p) :
    ∏ u : ZMod p, (X.slice p u).cap = X.cap := by
  rw [← (ZMod.finEquiv p).prod_comp (fun u => (X.slice p u).cap)]
  have he := congrArg (fun l => (List.map SliceObs.cap l).prod) (X.slices h)
  simp only [List.map_ofFn, List.prod_ofFn, Function.comp_apply, pad, List.map_append,
    List.map_cons, List.map_replicate, List.prod_append, List.prod_cons, List.prod_replicate,
    cap_one, one_pow, mul_one] at he
  exact he

theorem expectation_bound (β : ℝ) (X : Word S N) (h : X.width < p) :
    ‖X.expectation β p‖ ≤ X.cap := by
  rw [expectation, ← integral_wilsonMeasure_complex]
  apply le_trans (norm_integral_le_of_norm_le_const (C := X.cap) _) (by simp)
  filter_upwards with U
  change ‖∏ t : ZMod p, (X.slice p t).1 (spatialSliceAt U t)‖ ≤ X.cap
  rw [norm_prod, ← X.caps_slices h]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    (fun _ _ => ContinuousMap.norm_coe_le_norm _ _)

end Word

namespace SpatialTest

/-- An explicit, deterministic observable bound that respects shared
endpoints, centering and reflection. -/
def cap (X : SpatialTest S N w) : ℝ := ∑ i, ‖X.coef i‖ * (X.word i).cap

theorem cap_nonneg (X : SpatialTest S N w) : 0 ≤ X.cap :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (Word.cap_nonneg _)

theorem cap_pair (X : SpatialTest S N w) (n : ℕ) :
    (X.pair n).cap ≤ X.cap^2 := by
  rw [cap, show X.cap^2 = X.cap * X.cap by ring, cap, Finset.sum_mul_sum]
  unfold pair
  simp only [Fintype.sum_prod_type, norm_mul, norm_star]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  let A := (X.word i).reflect.join (Word.free n)
  have h : A.cap ≤ (X.word i).cap := by
    simpa using (X.word i).reflect.cap_join (Word.free n)
  have h' := (A.cap_join (X.word j)).trans (mul_le_mul_of_nonneg_right h (Word.cap_nonneg _))
  exact (mul_le_mul_of_nonneg_left h' (by positivity : 0 ≤ ‖X.coef i‖ * ‖X.coef j‖)).trans_eq
    (by ring)

variable {p : ℕ} [NeZero p]

theorem expect_le (β : ℝ) (X : SpatialTest S N w) (h : w < p) :
    ‖X.expect β p‖ ≤ X.cap := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left ((X.word i).expectation_bound β (by rwa [X.width]))
    (norm_nonneg _)

theorem cap_center (β : ℝ) (X : SpatialTest S N w) (h : w < p) :
    (X.center β p).cap ≤ 2*X.cap := by
  refine le_trans (le_of_eq (Fintype.sum_option (fun i : Option X.Index =>
    ‖i.elim (-X.expect β p) X.coef‖ * (i.elim (Word.free w) X.word).cap))) ?_
  simp only [Option.elim_none, Option.elim_some, norm_neg, Word.cap_free, mul_one]
  exact (add_le_add (X.expect_le β h) (le_refl X.cap)).trans_eq (two_mul _).symm

theorem connected_bound (β : ℝ) (X : SpatialTest S N w) {n : ℕ} (h : 2*w+n < p) :
    ‖X.connectedMoment β p n‖ ≤ 2*X.cap^2 := by
  apply (norm_sub_le _ _).trans
  rw [norm_pow, Complex.norm_of_nonneg (norm_nonneg _), two_mul (X.cap^2)]
  exact add_le_add (((X.pair n).expect_le β h).trans (X.cap_pair n))
    (pow_le_pow_left₀ (norm_nonneg _) (X.expect_le β (by omega)) _)

theorem fourth_bound (β : ℝ) (X : SpatialTest S N w) (h : 4*w < p) :
    X.fourthMoment β p ≤ (2*X.cap)^4 := by
  let Y := X.center β p
  have h₁ := (Y.pair 0).cap_pair 0
  have h₂ := (Y.cap_pair 0).trans
    (pow_le_pow_left₀ Y.cap_nonneg (X.cap_center β (by omega : w < p)) _)
  have h₃ := h₁.trans (pow_le_pow_left₀ (Y.pair 0).cap_nonneg h₂ _)
  rw [← pow_mul] at h₃
  exact (((Y.pair 0).pair 0).expect_le β (by omega : 2*(2*w+0)+0 < p)).trans h₃

end SpatialTest

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonThermal
