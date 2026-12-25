module

public import TruthMines.Core.Probability.StatMech.Ising.LeeYang
public import TruthMines.Core.Probability.StatMech.Potts.Specification

/-!
# The Ising model in a magnetic field

Let `G` be a locally finite graph. The spins have the values `±1`, represented by `Bool`
(`isingSpin`). The ferromagnetic Ising model in a finite volume `Λ`, at the inverse temperature
`β ≥ 0` and in the magnetic field `h`, with a boundary condition `η`, is the measure
`isingMeasure G Λ β h η` with the weight `exp (β ∑ σ x σ y + h ∑ σ x)`. The first sum is over the
edges which meet `Λ`, and the second one over the sites in `Λ`. The field `h` already contains the
factor `β`, so it is `β` times the field in the energy.

* `isSpecification_isingMeasure`: these measures form a specification.
* `isingMeasure_zero`: for `h = 0` this is the Potts model with two spins at the inverse temperature
  `2 β`.
* `integral_isingMeasure_mono`: the mean of an increasing function increases with the boundary
  condition. This is Holley's inequality for the lattice condition `isingWeight_mul_le`.

References: S. Friedli and Y. Velenik, *Statistical Mechanics of Lattice Systems*, Cambridge
University Press, 2017, Chapter 3; R. Holley, *Remarks on the FKG inequalities*, Comm. Math. Phys.
36 (1974) 227–231.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech

open MeasureTheory Filter Topology

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {Λ Λ' : Finset V} {β h : ℝ}

/-! ## The weight -/

variable (G) in
/-- The Boltzmann weight of the Ising model at the inverse temperature `β` in the magnetic field
`h`. The energy of a configuration in `Λ` consists of the products of the spins along the edges
which meet `Λ`, and of the spins in `Λ`. -/
noncomputable def isingWeight (Λ : Finset V) (β h : ℝ) (σ : V → Bool) : ℝ :=
  Real.exp (β * ∑ e ∈ edgesMeeting G Λ, (e.map fun x ↦ isingSpin (σ x)).mul +
    h * ∑ x ∈ Λ, isingSpin (σ x))

theorem isingWeight_pos (Λ : Finset V) (β h : ℝ) (σ : V → Bool) : 0 < isingWeight G Λ β h σ :=
  Real.exp_pos _

/-- The Ising model is the Potts model with two spins, at twice the inverse temperature, with a
magnetic field. -/
theorem isingWeight_eq (Λ : Finset V) (β h : ℝ) (σ : V → Bool) : isingWeight G Λ β h σ =
    Real.exp (-β * (edgesMeeting G Λ).card) *
      (pottsWeight G Λ (2 * β) σ * Real.exp (h * ∑ x ∈ Λ, isingSpin (σ x))) := by
  classical
  have h₁ (e : Sym2 V) : (e.map fun x ↦ isingSpin (σ x)).mul =
      2 * (if (e.map σ).IsDiag then 1 else 0) - 1 := by
    split_ifs with h <;> revert h <;> induction e with | _ x y <;>
      simp only [Sym2.map_mk, Sym2.mul_mk, Sym2.mk_isDiag_iff] <;>
      cases σ x <;> cases σ y <;> norm_num [isingSpin]
  have h₂ : pottsWeight G Λ (2 * β) σ = Real.exp (2 * β *
      ∑ e ∈ edgesMeeting G Λ, if (e.map σ).IsDiag then (1 : ℝ) else 0) := by
    rw [pottsWeight, Finset.sum_boole]
    congr!
  rw [isingWeight, h₂, ← Real.exp_add, ← Real.exp_add]
  simp only [h₁, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  congr 1
  ring

theorem measurable_isingSpin_apply (x : V) : Measurable fun σ : V → Bool ↦ isingSpin (σ x) :=
  (measurable_of_countable isingSpin).comp (measurable_pi_apply x)

theorem measurable_isingWeight (Λ : Finset V) (β h : ℝ) : Measurable (isingWeight G Λ β h) := by
  have h₁ : isingWeight G Λ β h = fun σ ↦ Real.exp (-β * (edgesMeeting G Λ).card) *
      (pottsWeight G Λ (2 * β) σ * Real.exp (h * ∑ x ∈ Λ, isingSpin (σ x))) :=
    funext (isingWeight_eq Λ β h)
  rw [h₁]
  exact ((measurable_pottsWeight Λ _).mul
    ((Finset.measurable_sum _ fun x _ ↦ measurable_isingSpin_apply x).const_mul h).exp).const_mul _

theorem dependsOn_isingWeight [DecidableEq V] (Λ : Finset V) (β h : ℝ) :
    DependsOn (isingWeight G Λ β h)
      ((endpoints_finite (edgesMeeting G Λ)).toFinset ∪ Λ : Finset V) := fun σ σ' hσ ↦ by
  have h₁ : pottsWeight G Λ (2 * β) σ = pottsWeight G Λ (2 * β) σ' :=
    dependsOn_pottsWeight Λ _ fun x hx ↦ hσ x (by simp [hx])
  have h₂ : ∑ x ∈ Λ, isingSpin (σ x) = ∑ x ∈ Λ, isingSpin (σ' x) :=
    Finset.sum_congr rfl fun x hx ↦ by rw [hσ x (by simp [hx])]
  rw [isingWeight_eq, isingWeight_eq, h₁, h₂]

/-- The lattice condition for a ferromagnetic interaction. -/
theorem isingWeight_mul_le (hβ : 0 ≤ β) (Λ : Finset V) (h : ℝ) (σ σ' : V → Bool) :
    isingWeight G Λ β h σ * isingWeight G Λ β h σ' ≤
      isingWeight G Λ β h (σ ⊓ σ') * isingWeight G Λ β h (σ ⊔ σ') := by
  have h₁ : ∑ e ∈ edgesMeeting G Λ, (e.map fun x ↦ isingSpin (σ x)).mul +
      ∑ e ∈ edgesMeeting G Λ, (e.map fun x ↦ isingSpin (σ' x)).mul ≤
        ∑ e ∈ edgesMeeting G Λ, (e.map fun x ↦ isingSpin ((σ ⊓ σ') x)).mul +
          ∑ e ∈ edgesMeeting G Λ, (e.map fun x ↦ isingSpin ((σ ⊔ σ') x)).mul := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    induction e with | _ x y
    simp only [Sym2.map_mk, Sym2.mul_mk, Pi.inf_apply, Pi.sup_apply]
    cases σ x <;> cases σ y <;> cases σ' x <;> cases σ' y <;> norm_num [isingSpin]
  have h₂ : ∑ x ∈ Λ, isingSpin (σ x) + ∑ x ∈ Λ, isingSpin (σ' x) =
      ∑ x ∈ Λ, isingSpin ((σ ⊓ σ') x) + ∑ x ∈ Λ, isingSpin ((σ ⊔ σ') x) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [Pi.inf_apply, Pi.sup_apply]
    cases σ x <;> cases σ' x <;> norm_num [isingSpin]
  rw [isingWeight, isingWeight, isingWeight, isingWeight, ← Real.exp_add, ← Real.exp_add,
    Real.exp_le_exp]
  have h₃ := mul_le_mul_of_nonneg_left h₁ hβ
  linear_combination h₃ + h * h₂

/-- The weight does not change under an automorphism of the graph. -/
theorem isingWeight_map (φ : G ≃g G) (Λ : Finset V) (β h : ℝ) (σ : V → Bool) :
    isingWeight G (Λ.map φ.toEquiv.toEmbedding) β h (σ ∘ φ.toEquiv.symm) =
      isingWeight G Λ β h σ := by
  obtain ⟨φ, hφ⟩ := φ
  change isingWeight G (Λ.map φ.toEmbedding) β h (σ ∘ φ.symm) = _
  have h₁ : edgesMeeting G (Λ.map φ.toEmbedding) =
      (edgesMeeting G Λ).map φ.toEmbedding.sym2Map := by
    ext e
    induction e with | _ x y
    obtain ⟨x, rfl⟩ := φ.surjective x
    obtain ⟨y, rfl⟩ := φ.surjective y
    have h₂ : s(φ x, φ y) = φ.toEmbedding.sym2Map s(x, y) := rfl
    have h₃ : G.Adj (φ x) (φ y) ↔ G.Adj x y := hφ
    rw [h₂, Finset.mem_map' φ.toEmbedding.sym2Map, ← h₂, mem_edgesMeeting, mem_edgesMeeting,
      SimpleGraph.mem_edgeSet, SimpleGraph.mem_edgeSet, h₃]
    refine and_congr_right fun _ ↦ ?_
    simp [and_or_left, exists_or]
  rw [isingWeight, isingWeight, h₁, Finset.sum_map, Finset.sum_map]
  congr 3
  · refine Finset.sum_congr rfl fun e _ ↦ ?_
    induction e with | _ x y
    simp
  · simp

/-! ## The measures in finite volume -/

variable (G) in
/-- **The Ising model** in the finite volume `Λ` with the boundary condition `η`, at the inverse
temperature `β` and in the magnetic field `h`. -/
noncomputable def isingMeasure (Λ : Finset V) (β h : ℝ) (η : V → Bool) : Measure (V → Bool) :=
  weightMeasure (isingWeight G Λ β h) Λ η

theorem isProbabilityMeasure_isingMeasure (Λ : Finset V) (β h : ℝ) (η : V → Bool) :
    IsProbabilityMeasure (isingMeasure G Λ β h η) :=
  isProbabilityMeasure_weightMeasure (isingWeight_pos Λ β h) Λ η

/-- Without a magnetic field, the Ising model is the Potts model with two spins, at twice the
inverse temperature. -/
theorem isingMeasure_zero (Λ : Finset V) (β : ℝ) (η : V → Bool) :
    isingMeasure G Λ β 0 η = pottsMeasure G Λ (2 * β) η := by
  classical
  simp only [isingMeasure, pottsMeasure, weightMeasure, isingWeight_eq, zero_mul, Real.exp_zero,
    mul_one, ← Finset.mul_sum, mul_div_mul_left _ _ (Real.exp_pos _).ne']

/-- **The Ising measures in finite volume form a specification.** -/
theorem isSpecification_isingMeasure (β h : ℝ) :
    IsSpecification fun (Λ : Finset V) (η : V → Bool) ↦ isingMeasure G Λ β h η := by
  classical
  refine isSpecification_weightMeasure (fun Λ ↦ isingWeight_pos Λ β h)
    (measurable_isingWeight · β h) fun {Λ Λ'} hΛ σ ρ ↦ ?_
  have h₁ := pottsWeight_mul_comm (G := G) hΛ (2 * β) σ ρ
  have h₂ : ∑ x ∈ Λ', isingSpin (extendSpin Λ σ ρ x) + ∑ x ∈ Λ, isingSpin (σ x) =
      ∑ x ∈ Λ', isingSpin (σ x) + ∑ x ∈ Λ, isingSpin (extendSpin Λ σ ρ x) := by
    rw [← Finset.sum_sdiff hΛ, ← Finset.sum_sdiff hΛ (f := fun x ↦ isingSpin (σ x)),
      Finset.sum_congr rfl fun x hx ↦ by rw [extendSpin_of_notMem (Finset.mem_sdiff.1 hx).2]]
    ring
  have h₃ := congrArg (fun t ↦ Real.exp (h * t)) h₂
  simp only [mul_add, Real.exp_add] at h₃
  simp only [isingWeight_eq]
  calc _ = Real.exp (-β * (edgesMeeting G Λ').card) * Real.exp (-β * (edgesMeeting G Λ).card) *
        (pottsWeight G Λ' (2 * β) (extendSpin Λ σ ρ) * pottsWeight G Λ (2 * β) σ) *
          (Real.exp (h * ∑ x ∈ Λ', isingSpin (extendSpin Λ σ ρ x)) *
            Real.exp (h * ∑ x ∈ Λ, isingSpin (σ x))) := by ring
    _ = _ := by rw [h₁, h₃]; ring

theorem continuous_isingMeasure_real (β h : ℝ) (Λ F : Finset V) (A : Set (V → Bool))
    (hA : DependsOn (· ∈ A) (F : Set V)) :
    Continuous fun η ↦ (isingMeasure G Λ β h η).real A := by
  classical
  exact continuous_of_dependsOn (dependsOn_weightMeasure_real (isingWeight_pos Λ β h) Λ F
    (dependsOn_isingWeight Λ β h) (measurableSet_of_local hA) hA)

/-- **The ferromagnetic Ising model is monotone in the boundary condition.** -/
theorem integral_isingMeasure_mono (hβ : 0 ≤ β) (Λ : Finset V) (h : ℝ) {η η' : V → Bool}
    (hη : η ≤ η') {f : (V → Bool) → ℝ} (hf : Monotone f) (hfm : Measurable f) :
    ∫ σ, f σ ∂isingMeasure G Λ β h η ≤ ∫ σ, f σ ∂isingMeasure G Λ β h η' :=
  integral_weightMeasure_mono (isingWeight_pos Λ β h) (isingWeight_mul_le hβ Λ h) Λ hη hf hfm

/-! ## The mean of a spin -/

theorem monotone_isingSpin : Monotone isingSpin := fun a b hab ↦ by
  revert hab
  cases a <;> cases b <;> simp [isingSpin]

theorem abs_isingSpin (b : Bool) : |isingSpin b| = 1 := by cases b <;> simp [isingSpin]

theorem measurableSet_apply_eq_true (x : V) : MeasurableSet {σ : V → Bool | σ x = true} :=
  (measurable_pi_apply (X := fun _ : V ↦ Bool) x) (measurableSet_singleton true)

/-- The mean of a spin in terms of the probability of the spin `true`. -/
theorem integral_isingSpin (ν : Measure (V → Bool)) [IsProbabilityMeasure ν] (x : V) :
    ∫ σ, isingSpin (σ x) ∂ν = 2 * ν.real {σ | σ x = true} - 1 := by
  have h₁ (σ : V → Bool) : isingSpin (σ x) =
      2 * {σ : V → Bool | σ x = true}.indicator (fun _ ↦ 1) σ - 1 := by
    by_cases hσ : σ x = true <;> norm_num [isingSpin, Set.indicator, hσ]
  have hA := measurableSet_apply_eq_true x
  simp only [h₁]
  rw [integral_sub (((integrable_const _).indicator hA).const_mul 2) (integrable_const _),
    integral_const_mul, integral_indicator_const _ hA]
  simp

end TruthMines.Core.Probability.StatMech
