module

public import TruthMines.ThermalPressure.Turn

/-!
# Physical convolution at a single spatial link
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.ThermalPressure

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory
open MeasureTheory WilsonTransfer SU2WilsonBessel WilsonWeakCoupling CompactHarmonic WilsonThermal
open scoped ENNReal InnerProductSpace ComplexConjugate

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

end TruthMines.ThermalPressure
