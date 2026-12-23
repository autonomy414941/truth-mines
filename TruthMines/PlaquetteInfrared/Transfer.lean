module

public import TruthMines.PlaquetteInfrared.Moment

/-!
# Open-chain transfers and comparison in the positive order
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace TruthMines.PlaquetteInfrared

open MeasureTheory Filter Topology

variable {X : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]

theorem positive_integral {Y : Type} [MeasurableSpace Y] [TopologicalSpace Y]
    [CompactSpace Y] [OpensMeasurableSpace Y] {μ : Measure Y} [IsProbabilityMeasure μ]
    {f : Y → ℝ} (hf : Continuous f) (hp : ∀ x, 0 < f x) : 0 < ∫ x, f x ∂μ := by
  rw [integral_pos_iff_support_of_nonneg (fun x => (hp x).le) (int_of_cont hf),
    show Function.support f = Set.univ from Set.eq_univ_of_forall fun x => (hp x).ne',
    measure_univ]
  exact zero_lt_one

/-- Real, strictly positive Boltzmann kernel with positive quadratic form. -/
structure Step (X : Type) [TopologicalSpace X] where
  k : X → X → ℝ
  cont : Continuous (Function.uncurry k)
  pos : ∀ x y, 0 < k x y
  gram : Gram k

namespace Step

variable (μ : Measure X) [IsProbabilityMeasure μ] (S T : Step X)

/-- Real bilinear pairing, without completing the space of continuous functions. -/
def pair : C(X, ℝ) →ₗ[ℝ] C(X, ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun f g : C(X, ℝ) => ∫ x, f x * g x ∂μ)
    (fun f g u => by
      simp only [ContinuousMap.add_apply, add_mul]
      exact integral_add (int_of_cont (f.continuous.mul u.continuous))
        (int_of_cont (g.continuous.mul u.continuous)))
    (fun c f g => by simp only [ContinuousMap.smul_apply, smul_eq_mul, mul_assoc,
      integral_const_mul])
    (fun f g u => by
      simp only [ContinuousMap.add_apply, mul_add]
      exact integral_add (int_of_cont (f.continuous.mul g.continuous))
        (int_of_cont (f.continuous.mul u.continuous)))
    (fun c f g => by
      simp only [ContinuousMap.smul_apply, smul_eq_mul, mul_left_comm (f _) c,
        integral_const_mul])

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem continuous {Y : Type} [TopologicalSpace Y] {x y : Y → X}
    (hx : Continuous x) (hy : Continuous y) : Continuous fun z => S.k (x z) (y z) :=
  S.cont.comp (hx.prodMk hy)

def op : Module.End ℝ C(X, ℝ) where
  toFun f := ⟨fun x => ∫ y, S.k x y * f y ∂μ,
    cont_int μ (S.cont.mul (f.continuous.comp continuous_snd))⟩
  map_add' f g := by
    ext x
    simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply, mul_add]
    have h : Continuous (S.k x) := S.continuous continuous_const continuous_id
    exact integral_add (int_of_cont (h.mul f.continuous)) (int_of_cont (h.mul g.continuous))
  map_smul' c f := by
    ext x
    simp only [ContinuousMap.coe_mk, ContinuousMap.smul_apply, RingHom.id_apply,
      smul_eq_mul, mul_left_comm (S.k x _) c, integral_const_mul]

theorem pair_apply (f g : C(X, ℝ)) : pair μ f g = ∫ x, f x * g x ∂μ := rfl

theorem op_apply (f : C(X, ℝ)) (x : X) :
    S.op μ f x = ∫ y, S.k x y * f y ∂μ := rfl

theorem pair_op (f g : C(X, ℝ)) :
    pair μ f (S.op μ g) = ∫ x, ∫ y, S.k x y * (f x * g y) ∂μ ∂μ := by
  simp only [pair_apply, op_apply, ← integral_const_mul, mul_left_comm (f _) (S.k _ _)]

section

variable [T2Space X] [SecondCountableTopology X]

theorem positive : Moment.Positive (pair μ) (S.op μ) where
  sym f g := by
    rw [show pair μ (S.op μ f) g = pair μ g (S.op μ f) from
      integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _), pair_op, pair_op]
    have h : Continuous (fun p : X × X => S.k p.1 p.2 * (g p.1 * f p.2)) :=
      S.cont.mul ((g.continuous.comp continuous_fst).mul (f.continuous.comp continuous_snd))
    rw [integral_integral_swap (int_of_cont h)]
    exact integral_congr_ae (Eventually.of_forall fun x =>
      integral_congr_ae (Eventually.of_forall fun y => by dsimp only; rw [S.gram.symm y x, mul_comm (g y)]))
  zero f := integral_nonneg fun x => mul_self_nonneg (f x)
  one f := by
    rw [pair_op]
    exact (S.gram.weight f).integral_nonneg μ
      (S.cont.mul ((f.continuous.comp continuous_fst).mul (f.continuous.comp continuous_snd)))

theorem ordered (h : Gram fun x y => T.k x y - S.k x y) (f : C(X, ℝ)) :
    pair μ f (S.op μ f) ≤ pair μ f (T.op μ f) := by
  let F (R : Step X) (x y : X) := R.k x y * (f x * f y)
  have hf (R : Step X) : Continuous (fun p : X × X => F R p.1 p.2) :=
    R.cont.mul ((f.continuous.comp continuous_fst).mul (f.continuous.comp continuous_snd))
  have he (R : Step X) : pair μ f (R.op μ f) =
      ∫ p : X × X, F R p.1 p.2 ∂μ.prod μ := by
    rw [integral_prod _ (int_of_cont (hf R))]
    exact R.pair_op μ f f
  rw [he,he,← sub_nonneg, ← integral_sub (int_of_cont (hf T)) (int_of_cont (hf S)),
    integral_prod (fun p : X × X => F T p.1 p.2 - F S p.1 p.2) (int_of_cont ((hf T).sub (hf S)))]
  exact ((h.weight f).congr (L := fun x y => F T x y - F S x y) fun x y =>
    sub_mul ..).integral_nonneg μ ((hf T).sub (hf S))

end

theorem op_pos {f : C(X, ℝ)} (hf : ∀ x, 0 < f x) (x : X) :
    0 < S.op μ f x :=
  positive_integral ((S.continuous continuous_const continuous_id).mul f.continuous)
    fun y => mul_pos (S.pos x y) (hf y)

theorem pow_pos {f : C(X, ℝ)} (hf : ∀ x, 0 < f x) (n : ℕ) (x : X) :
    0 < ((S.op μ)^n) f x := by
  induction n generalizing x with
  | zero => simpa using hf x
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact S.op_pos μ ih x

theorem m_pos {f : C(X, ℝ)} (hf : ∀ x, 0 < f x) (n : ℕ) :
    0 < Moment.m (pair μ) (S.op μ) f n :=
  positive_integral (f.continuous.mul (ContinuousMap.continuous _))
    fun x => mul_pos (hf x) (S.pow_pos μ hf n x)

end Step

end TruthMines.PlaquetteInfrared
