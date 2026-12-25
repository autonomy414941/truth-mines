module

public import TruthMines.Results.Unlinking.Extreme
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! # Orthogonal coordinates adapted to the two peaks -/

@[expose] public noncomputable section

open scoped Classical RealInnerProductSpace ENNReal NNReal
open Set Filter Topology MeasureTheory ProbabilityTheory WithLp
namespace TruthMines.Results.Unlinking


open scoped InnerProductSpace

structure Frame (v u w : V) : Prop where
  nv : ‖v‖ = 1
  nu : ‖u‖ = 1
  nw : ‖w‖ = 1
  vu : ⟪v, u⟫ = 0
  vw : ⟪v, w⟫ = 0
  uw : ⟪u, w⟫ = 0

variable {v u w : V}

theorem extend_pair (hv : ‖v‖ = 1) (hu : ‖u‖ = 1) (h : ⟪v, u⟫ = 0) :
    ∃ w, Frame v u w := by
  let s : Finset V := {v, u}
  let K := Submodule.span ℝ (s : Set V)
  have hc : Module.finrank ℝ K ≤ 2 :=
    (finrank_span_finset_le_card s).trans (by
      exact (Finset.card_insert_le v {u}).trans (by simp))
  have hn : Kᗮ ≠ ⊥ := by
    intro he
    have hh := K.finrank_add_finrank_orthogonal
    rw [he] at hh
    have hh' : Module.finrank ℝ K = 3 := by simpa [V] using hh
    omega
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  have hh := (K.mem_orthogonal z).mp hz
  have h1 : ⟪v, z⟫ = 0 := hh v (Submodule.subset_span (by simp [s]))
  have h2 : ⟪u, z⟫ = 0 := hh u (Submodule.subset_span (by simp [s]))
  refine ⟨‖z‖⁻¹ • z, hv, hu, ?_, h, ?_, ?_⟩
  · simp [norm_smul, hz0]
  · simp [real_inner_smul_right, h1]
  · simp [real_inner_smul_right, h2]

def coords (v u w z : V) := z 1 • v + (z 2 • u + z 0 • w)

theorem Frame.norm (h : Frame v u w) (z : V) : ‖coords v u w z‖ = ‖z‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [coords, norm_add_sq_real, norm_add_sq_real, EuclideanSpace.real_norm_sq_eq z,
    Fin.sum_univ_three]
  simp [norm_smul, h.nv, h.nu, h.nw, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, h.vu, h.vw, h.uw]
  ring

def Frame.isom (h : Frame v u w) : V ≃ₗᵢ[ℝ] V :=
  LinearIsometry.toLinearIsometryEquiv (E₁ := V) (F := V)
    { toFun := coords v u w
      map_add' := by intro x y; simp [coords, add_smul]; abel
      map_smul' := by intro r x; simp [coords, smul_add, smul_smul]
      norm_map' := h.norm } rfl

theorem Frame.distribution (h : Frame v u w) :
    MeasurePreserving (fun p : Triple => p.2.1 • v + (p.2.2 • u + p.1 • w)) (triple γ) μ :=
  (show MeasurePreserving h.isom μ μ from
    ⟨h.isom.continuous.measurable, stdGaussian_map _⟩).comp vector_gaussian

theorem pullback {f g : V → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hi : IndepFun f g μ) {a : Triple → V} (ha : MeasurePreserving a (triple γ) μ) :
    IndepFun (f ∘ a) (g ∘ a) (triple γ) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul] at hi ⊢
  intro s t hs ht
  rw [preimage_comp, preimage_comp, ← preimage_inter,
    ha.measure_preimage ((hf hs).inter (hg ht)).nullMeasurableSet,
    ha.measure_preimage (hf hs).nullMeasurableSet, ha.measure_preimage (hg ht).nullMeasurableSet]
  exact hi s t hs ht

end TruthMines.Results.Unlinking
