module

public import TruthMines.LacunarySeries.SharedRay
public import TruthMines.LacunarySeries.CollisionTransfer
public import TruthMines.LacunarySeries.Offsets
public import TruthMines.LacunarySeries.Minimal
public import TruthMines.LacunarySeries.Rays

/-!
# Local linear constraints from a relation of least degree

At every scale, for each positive normalized exponent, the surviving
powers on an exposed ray must cancel against the gradient. This gives
exact cancellations against the individual coefficients of the partial
derivatives, with the same coefficients for all scales.
-/

@[expose] public section
noncomputable section

namespace TruthMines.LacunarySeries

open TruthMines.Core.NumberTheory
open Arith Transcendence.CurvePeriods
open Filter Real MvPolynomial
open scoped Classical Topology

variable {K ι : Type} [Field K] [NumberField K] {S : Marks K} {s : Scale}
  {f : Frame S s} {σ : K →+* ℂ}

theorem algebraic_period {z : ℂ} (ha : IsAlgebraic ℚ z) : z ∈ PeriodComplex :=
  Transcendence.Curves.periodField.algebraMap_mem ⟨_,mem_algebraicClosure_iff.mpr ha⟩

theorem point_mem (σ : K →+* ℂ) (β : K) : σ β ∈ PeriodComplex :=
  algebraic_period (IsAlgebraic.algHom σ.toRatAlgHom (Algebra.IsAlgebraic.isAlgebraic β))

variable [Fintype ι] {α : ι → K} {β : K} {u : ι → ℕ → ℕ} {ρ : ι → ℝ}
  {y : ι → ℂ} {p : MvPolynomial ι PeriodComplex}

/-- Shifting a supported exponent by any fixed amount eventually has
no effect on the multiplier. -/
def ShiftStable (s : Scale) (u : ι → ℕ → ℕ) (M : ℕ → ℕ → ℂ) : Prop :=
  ∀ i k, ∀ᶠ n in s.along, ∀ l, M n (u i l + k) = M n (u i l)

/-- On every scale the powers at each label cancel exactly, even after
weighting by a multiplier that is stable under bounded shifts. -/
def Balanced (z : ℂ) (u : ι → ℕ → ℕ) (c : ι → PeriodComplex) : Prop :=
  ∀ (s : Scale) (r : ℝ), r ∈ labels u s →
    ∀ M, ShiftStable s u M → ∀ᶠ n in s.along,
      ∑ i, (if r ∈ profile (u i) s then
        z ^ exponent (u i) s r n * (c i : ℂ) * M n (exponent (u i) s r n) else 0) = 0

private def active (s : Scale) (α : ι → K) (β : K) (u : ι → ℕ → ℕ) (r : ℝ) :=
  Finset.univ.filter fun i => α i = β ∧ r ∈ profile (u i) s

private def direction (s : Scale) (σ : K →+* ℂ) (α : ι → K) (β : K) (u : ι → ℕ → ℕ)
    (r : ℝ) (i : ι) := component s σ β (α i) (u i) r

omit [NumberField K] in
private theorem component_sum (s : Scale) (σ : K →+* ℂ) (α : ι → K) (β : K)
    (u : ι → ℕ → ℕ) (r : ℝ) (a : ι → s.Residue) :
    ∑ i, direction s σ α β u r i * a i =
      ∑ i ∈ active s α β u r, s.red (residualPower s (σ β) r
        (exponent (u i) s r)) * a i := by
  simp only [active, Finset.sum_filter, direction, component, ite_mul, zero_mul]

private theorem gradient_test (hp : LeastRelation y p) (hβ : σ β ≠ 0)
    (h : ‖σ β‖ < 1) {r : ℝ}
    (hv : response s.fromPeriods (fun i => algebraMap ℂ s.Residue (y i))
      (direction s σ α β u) p {r} = 0) (m : ι →₀ ℕ)
    (M : ℕ → ℕ → ℂ) (hM : ShiftStable s (fun i : {i // α i = β} => u i) M) :
    ∀ᶠ n in s.along, ∑ i ∈ active s α β u r,
      σ β ^ exponent (u i) s r n * ((pderiv i p).coeff m : ℂ) * M n (exponent (u i) s r n) = 0 := by
  have hh : eval₂Hom s.fromPeriods (fun i => algebraMap ℂ s.Residue (y i)) =
      (algebraMap ℂ s.Residue).comp (aeval y : MvPolynomial ι PeriodComplex →ₐ[PeriodComplex] ℂ).toRingHom := by
    apply MvPolynomial.ringHom_ext <;> intro i <;> simp [Scale.fromPeriods]
  rw [response_singleton, component_sum, hh] at hv
  exact rigidity (a := fun i => aeval y (pderiv i p)) hβ h (point_mem σ β)
    (fun i hi => normalized (Finset.mem_filter.mp hi).2.2) hv (fun w h => hp.coefficients w h m)
    M (fun i hi k => (hM ⟨i,(Finset.mem_filter.mp hi).2.1⟩ k).mono fun _ hn => hn _)

theorem balanced_of_exposed (hu : ∀ i, Hadamard (u i) (ρ i))
    (hα : ∀ i, Supported S (α i)) (h : ∀ i, ‖σ (α i)‖ < 1)
    (hp : LeastRelation (fun i => gapValue (σ (α i)) (u i)) p)
    (j : ι) {F : (S → ℝ) →L[ℝ] ℝ} (hF : F (vector S (α j)) = 0)
    {C : ℝ} (hC : 0 ≤ C)
    (hcone : ∀ i, α i ≠ α j → ‖vector S (α i)‖ ≤ C * F (vector S (α i)))
    (m : ι →₀ ℕ) :
    Balanced (σ (α j)) (fun i : {i // α i = α j} => u i)
      (fun i => (pderiv i.val p).coeff m) := by
  let β := α j
  intro s r hr M hM
  have hr' : r ∈ labels u s := by
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hr
    exact Set.mem_iUnion.mpr ⟨i.val,hi⟩
  let y (i : ι) := gapValue (σ (α i)) (u i)
  have hz : σ β ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr (hα j).ne
  have hn : vector S β ≠ 0 := by
    intro he
    have hh := vector_neg S σ (hα j).ne (h j)
    change vector S β _ < 0 at hh
    simp [he] at hh
  let f : Frame S s := {
    σ := σ
    E := labels u s
    V := vector S β
    ne := hn
    F := F
    kills := hF
    c := C
    nonneg := hC
    factor := magnitude s (log ‖σ β‖)
    nz := fun r _ => magnitude_ne s _ r
  }
  have g : DiscreteProfile f.E := labels_discrete hu s
  have hc : Cancellation f.E p.totalDegree
      (response s.fromPeriods (fun i => algebraMap ℂ s.Residue (y i))
        (direction s σ α β u) p) := by
    refine cancellation_of_expansions (f := f) g (log_neg (norm_pos_iff.mpr hz) (h j))
      rfl hp.vanishes ?_
    intro a _ i
    exact expand_component (β := β) (hu i) (hα i) (h i) (Set.subset_iUnion (fun j => profile (u j) s) i)
      rfl rfl (hcone i) a
  have hv := hc.singletons g hp.pos (by
    intro t _ ht l
    rw [component_sum]
    exact residual_relation (a := fun i => ((pderiv i p).coeff l : ℂ)) hz
      (fun i hi => normalized (Finset.mem_filter.mp hi).2.2) (by
        simpa using gradient_test hp hz (h j) ht l (fun _ _ => 1) (fun _ _ => .of_forall fun _ _ => rfl))) r hr'
  filter_upwards [gradient_test hp hz (h j) hv m M hM] with n he
  let I := Finset.univ.filter fun i => α i = α j
  have hi (i : ι) : i ∈ I ↔ α i = α j := by simp [I]
  have hi' : active s α β u r = I.filter (fun i => r ∈ profile (u i) s) := by
    ext i
    simp [active,I,β]
  rw [hi', Finset.sum_filter, Finset.sum_subtype I hi] at he
  exact he

end TruthMines.LacunarySeries
