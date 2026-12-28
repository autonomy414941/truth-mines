module

public import TruthMines.Results.ThermalPressure.Approximation
public import TruthMines.Results.WilsonWeakCoupling.Gauss
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonThermal.SliceObs

/-!
# Single-link convolution before and after the physical projection
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.ThermalPressure

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory
open MeasureTheory WilsonTransfer SU2WilsonBessel WilsonWeakCoupling CompactHarmonic WilsonThermal
open scoped ENNReal InnerProductSpace ComplexConjugate

/-!
## One-link translations in the full slice Hilbert space
-/

section

variable {L : ℕ} [NeZero L]

abbrev Edge (L : ℕ) := SliceLink (cube L)
abbrev All (L : ℕ) [NeZero L] := WilsonLinkL2 2 (Edge L)
abbrev Op (L : ℕ) [NeZero L] := State L →L[ℂ] State L

omit [NeZero L] in
theorem continuous_single (e : Edge L) :
    Continuous (fun h : Spin => (Pi.mulSingle e h : Slice L)) := by
  refine continuous_pi fun i => ?_
  by_cases hi : i = e
  · subst i
    simp only [Pi.mulSingle_eq_same]
    exact continuous_id
  simp only [Pi.mulSingle_eq_of_ne hi]
  exact continuous_const

theorem on_dense {E : Type*} [TopologicalSpace E] [T2Space E]
    {f h : All L → E} (hf : Continuous f) (hh : Continuous h)
    (he : ∀ X : C(Slice L, ℂ), f (sliceToLp X) = h (sliceToLp X)) (v : All L) :
    f v = h v := by
  have hd := ContinuousMap.toLp_denseRange ℂ (law L) ℂ (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
  exact congrFun (hd.equalizer hf hh (funext he)) v

/-- Right translation of one link in the full kinematic Hilbert space. -/
def turn (e : Edge L) (h : Spin) : All L →L[ℂ] All L :=
  (rightRegular (law L) (Pi.mulSingle e h)).toContinuousLinearMap

theorem turn_norm (e : Edge L) (h : Spin) (v : All L) : ‖turn e h v‖ = ‖v‖ :=
  (rightRegular (law L) (Pi.mulSingle e h)).norm_map _

theorem turn_continuous (e : Edge L) (v : All L) :
    Continuous (fun h => turn e h v) :=
  (continuous_rightRegular (law L) v).comp (continuous_single e)

theorem turn_on (e : Edge L) (h : Spin) (F : C(Slice L, ℂ)) :
    turn e h (sliceToLp F) = sliceToLp (rightTranslate (Pi.mulSingle e h) F) := rfl

theorem right_mul (g h : Slice L) (v : All L) :
    rightRegular (law L) g (rightRegular (law L) h v) = rightRegular (law L) (g*h) v := by
  refine on_dense (f := fun v => rightRegular (law L) g (rightRegular (law L) h v))
    ((rightRegular _ _).continuous.comp (rightRegular _ _).continuous)
    (rightRegular _ _).continuous ?_ v
  intro F
  change sliceToLp (rightTranslate g (rightTranslate h F)) = sliceToLp (rightTranslate (g*h) F)
  congr 1
  ext U : 1
  exact congrArg F (mul_assoc U g h)

theorem turn_mul (e : Edge L) (x y : Spin) (v : All L) :
    turn e x (turn e y v) = turn e (x*y) v := by
  unfold turn
  rw [Pi.mulSingle_mul]
  exact right_mul _ _ _

theorem turn_one (e : Edge L) (v : All L) : turn e 1 v = v := by
  refine on_dense (f := turn e 1) (h := id) (turn e 1).continuous continuous_id ?_ v
  intro F
  rw [turn_on, Pi.mulSingle_one, id_eq]
  congr 1
  ext U : 1
  exact congrArg F (mul_one U)

theorem turn_pair {e f : Edge L} (h : e ≠ f) (x y : Spin) (v : All L) :
    turn e x (turn f y v) = turn f y (turn e x v) := by
  have hc := Pi.mulSingle_commute (f := fun _ : Edge L => Spin) h x y
  exact (right_mul _ _ _).trans ((congrArg (fun g => rightRegular (law L) g v) hc.eq).trans
    (right_mul _ _ _).symm)

theorem turn_inner (e : Edge L) (x : Spin) (v w : All L) :
    ⟪v, turn e x w⟫_ℂ = ⟪turn e x⁻¹ v, w⟫_ℂ := by
  have hi : ⟪turn e x⁻¹ v, turn e x⁻¹ (turn e x w)⟫_ℂ = ⟪v, turn e x w⟫_ℂ :=
    (rightRegular (law L) (Pi.mulSingle e x⁻¹)).inner_map_map _ _
  rwa [turn_mul, inv_mul_cancel, turn_one, eq_comm] at hi

theorem turn_gauge (e : Edge L) (x : Spin) (g : Gauge L) (v : All L) :
    gaugePullLp g (turn e x v) =
      turn e ((g (sliceGraphTarget e))⁻¹ * x * ((g (sliceGraphTarget e))⁻¹)⁻¹) (gaugePullLp g v) := by
  let y := (g (sliceGraphTarget e))⁻¹ * x * ((g (sliceGraphTarget e))⁻¹)⁻¹
  refine on_dense (f := fun v => gaugePullLp g (turn e x v))
    (h := fun v => turn e y (gaugePullLp g v)) ((gaugePullLp g).continuous.comp
      (turn e x).continuous) ((turn e y).continuous.comp (gaugePullLp g).continuous) ?_ v
  intro F
  rw [turn_on, gaugePullLp_toLp, gaugePullLp_toLp, turn_on]
  congr 1
  ext U : 1
  change F (sliceGauge g U * Pi.mulSingle e x) = F (sliceGauge g (U * Pi.mulSingle e y))
  congr 1
  funext i
  rw [Pi.mul_apply, sliceGauge_apply, sliceGauge_apply, Pi.mul_apply]
  by_cases hi : i = e
  · subst i
    rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_same]
    unfold y sliceGraphTarget
    rw [inv_inv]
    group
  rw [Pi.mulSingle_eq_of_ne hi, Pi.mulSingle_eq_of_ne hi, mul_one, mul_one]

end

/-!
## Physical convolution at a single spatial link
-/

section

variable {L : ℕ} [NeZero L]

theorem compact_int {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [NormedAddCommGroup Y]
    {μ : Measure X} [IsFiniteMeasure μ] {f : X → Y} (hf : Continuous f) :
    Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- This integral is the same on every slice. -/
def size (q : LinkFn) : ℝ := ∫ h, ‖q h‖ ∂linkHaar

theorem size_nonneg (q : LinkFn) : 0 ≤ size q :=
  integral_nonneg fun _ => norm_nonneg _

theorem turn_integrable (e : Edge L) (q : LinkFn) (v : All L) :
    Integrable (fun h => q h • turn e h v) linkHaar :=
  compact_int (q.continuous.smul (turn_continuous e v))

theorem turn_bound (e : Edge L) (q : LinkFn) (v : All L) :
    ‖∫ h, q h • turn e h v ∂linkHaar‖ ≤ size q * ‖v‖ := by
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [norm_smul, turn_norm, integral_mul_const, size, le_refl]

/-- Single-link convolution, integrated strongly at each vector. -/
def convolve (e : Edge L) (q : LinkFn) : All L →L[ℂ] All L :=
  LinearMap.mkContinuous
    { toFun := fun v => ∫ h, q h • turn e h v ∂linkHaar
      map_add' := fun v w => by
        simp only [map_add, smul_add]
        exact integral_add (turn_integrable e q v) (turn_integrable e q w)
      map_smul' := fun c v => by
        simp only [map_smul, RingHom.id_apply]
        simp_rw [smul_comm (q _) c, integral_smul] }
    (size q) (turn_bound e q)

theorem convolve_apply (e : Edge L) (q : LinkFn) (v : All L) :
    convolve e q v = ∫ h, q h • turn e h v ∂linkHaar := rfl

theorem convolve_gauge (e : Edge L) {q : LinkFn} (hq : Central q) (g : Gauge L) (v : All L) :
    gaugePullLp g (convolve e q v) = convolve e q (gaugePullLp g v) := by
  let a := (g (sliceGraphTarget e))⁻¹
  rw [convolve_apply, ← (gaugePullLp g).integral_comp_comm, convolve_apply,
    ← integral_conjugate a (fun h => q h • turn e h (gaugePullLp g v))]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun h => ?_
  dsimp only
  rw [map_smul, turn_gauge, hq a h]

theorem convolve_mem (e : Edge L) {q : LinkFn} (hq : Central q) :
    ∀ v ∈ gaugeFixed (S := cube L) (N := 2), convolve e q v ∈ gaugeFixed := by
  intro v hv
  exact mem_gaugeFixed.mpr fun g => by rw [convolve_gauge e hq, mem_gaugeFixed.mp hv g]

/-- Gauge-invariant single-link operator, on the physical Hilbert space. -/
def linkOp (e : Edge L) {q : LinkFn} (hq : Central q) : Op L :=
  (convolve e q).restrict (convolve_mem e hq)

theorem linkOp_apply (e : Edge L) {q : LinkFn} (hq : Central q) (v : State L) :
    (linkOp e hq v).1 = convolve e q v.1 := rfl

theorem linkOp_bound (e : Edge L) {q : LinkFn} (hq : Central q) :
    ‖linkOp e hq‖ ≤ size q :=
  ContinuousLinearMap.opNorm_le_bound _ (size_nonneg q) fun v => turn_bound e q v.1

end

/-!
## Composition, adjoint and gauge compatibility of central convolutions
-/

section

variable {L : ℕ} [NeZero L]

theorem convolve_turn (e f : Edge L) {q : LinkFn} (hq : Central q) (x : Spin) (v : All L) :
    turn f x (convolve e q v) = convolve e q (turn f x v) := by
  rw [convolve_apply, ← (turn f x).integral_comp_comm (turn_integrable e q v), convolve_apply]
  by_cases h : f = e
  · subst f
    conv_rhs => rw [← integral_conjugate x (fun y => q y • turn e y (turn e x v))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [map_smul, hq x y, turn_mul, inv_mul_cancel_right]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [map_smul, turn_pair h]

theorem linkOp_commute (e f : Edge L) {q d : LinkFn} (hq : Central q) (hd : Central d) :
    Commute (linkOp e hq) (linkOp f hd) := by
  apply ContinuousLinearMap.ext
  intro v
  apply Subtype.ext
  change convolve e q (convolve f d v.1) = convolve f d (convolve e q v.1)
  rw [convolve_apply f, ← (convolve e q).integral_comp_comm (turn_integrable f d v.1),
    convolve_apply f]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [map_smul, convolve_turn e f hq]

def flipLink (q : LinkFn) : LinkFn :=
  ⟨fun x => conj (q x⁻¹), Complex.continuous_conj.comp (q.continuous.comp continuous_inv)⟩

theorem Central.flip {q : LinkFn} (hq : Central q) : Central (flipLink q) := by
  intro g x
  simp only [flipLink, ContinuousMap.coe_mk, mul_inv_rev, inv_inv, ← mul_assoc, hq g x⁻¹]

theorem linkOp_star (e : Edge L) {q : LinkFn} (hq : Central q) :
    star (linkOp e hq) = linkOp e hq.flip := by
  apply ContinuousLinearMap.ext
  intro v
  refine ext_inner_right ℂ fun w => ?_
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
  change ⟪v.1, convolve e q w.1⟫_ℂ = ⟪convolve e (flipLink q) v.1, w.1⟫_ℂ
  rw [← inner_conj_symm (convolve e (flipLink q) v.1) w.1, convolve_apply, convolve_apply,
    ← integral_inner (turn_integrable e q w.1), ← integral_inner (turn_integrable e _ v.1),
    ← integral_conj]
  conv_rhs => rw [← integral_inv_eq_self]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [flipLink, ContinuousMap.coe_mk, inv_inv, inner_smul_right, map_mul,
    starRingEnd_self_apply, inner_conj_symm, turn_inner e x v.1]

theorem linkOp_smooth (e : Edge L) (β : ℝ) {q : LinkFn} (hq : Central q) :
    linkOp e (stepK_central β) * linkOp e hq = linkOp e (hq.smooth β) := by
  apply ContinuousLinearMap.ext
  intro v
  apply Subtype.ext
  change convolve e (stepK β) (convolve e q v.1) = convolve e (smooth β q) v.1
  have h1 : convolve e (stepK β) (convolve e q v.1) =
      ∫ x, ∫ y, (stepK β x * q y) • turn e (x*y) v.1 ∂linkHaar ∂linkHaar := by
    rw [convolve_apply, convolve_apply]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [← (turn e x).integral_comp_comm (turn_integrable e q v.1), ← integral_smul]
    simp only [map_smul, smul_smul, turn_mul]
  have h2 : convolve e (smooth β q) v.1 =
      ∫ z, ∫ y, (stepK β (z*y⁻¹) * q y) • turn e z v.1 ∂linkHaar ∂linkHaar := by
    rw [convolve_apply]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    dsimp only
    rw [smooth_apply, integral_smul_const]
  have hi : Continuous (Function.uncurry (fun x y =>
      (stepK β x * q y) • turn e (x*y) v.1)) :=
    (((stepK β).continuous.comp continuous_fst).mul (q.continuous.comp continuous_snd)).smul
      ((turn_continuous e v.1).comp (continuous_fst.mul continuous_snd))
  have hj : Continuous (Function.uncurry (fun z y =>
      (stepK β (z*y⁻¹) * q y) • turn e z v.1)) :=
    (((stepK β).continuous.comp (continuous_fst.mul continuous_snd.inv)).mul
      (q.continuous.comp continuous_snd)).smul ((turn_continuous e v.1).comp continuous_fst)
  rw [h1, h2, integral_integral_swap (compact_int hi), integral_integral_swap (compact_int hj)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  dsimp only
  conv_rhs => rw [← integral_mul_right_eq_self (fun z =>
    (stepK β (z*y⁻¹) * q y) • turn e z v.1) y]
  simp only [mul_inv_cancel_right]

end

end TruthMines.ThermalPressure
