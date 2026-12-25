module

public import TruthMines.Core.NumberTheory.Arith.Thesis.Psi
public import TruthMines.Core.NumberTheory.Arith.Place.IntegerUniformizer

/-!
# Dual cutoffs in a finite-place row space

On the compact space of integral columns, two row characters agree exactly
on a translate of the scaled annihilator of the unit ball. These open
sets shrink to a neighborhood basis without changing the additive
character already used in Core.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.Automorphic.Whittaker

open NumberField Filter Topology
open TruthMines.Core.NumberTheory.Arith

variable {K : Type*} [Field K] [NumberField K] (v : FinPlace K) {n : ℕ}

local notation "Fv" => Place.Completion (Place.fin v)
local notation "Ov" => Place.subring (Place.fin v)

/-- Evaluate a scaled row on an integral column. -/
noncomputable def integerColumnPairing (c : Fv) (x : Fin n → Fv) (b : Fin n → Ov) : Fv :=
  ∑ i, (x i * c) * (b i : Fv)

/-- The actual column character at a given row and scale. -/
noncomputable def integerColumnCharacter (c : Fv) (x : Fin n → Fv) :
    Multiplicative (Fin n → Ov) →* ℂˣ where
  toFun b := Units.mk0 ((Place.fin v).psi (integerColumnPairing v c x b.toAdd))
    ((Place.fin v).psi_ne_zero _)
  map_one' := by
    apply Units.ext
    change (Place.fin v).psi (integerColumnPairing v c x 0) = 1
    simp [integerColumnPairing]
  map_mul' b b' := by
    apply Units.ext
    change (Place.fin v).psi (integerColumnPairing v c x (b.toAdd + b'.toAdd)) =
      (Place.fin v).psi (integerColumnPairing v c x b.toAdd) *
      (Place.fin v).psi (integerColumnPairing v c x b'.toAdd)
    simp only [integerColumnPairing, Pi.add_apply, Subring.coe_add, mul_add, Finset.sum_add_distrib,
      AddChar.map_add_eq_mul]

theorem integerColumnCharacter_kernel_open (c : Fv) (x : Fin n → Fv) :
    IsOpen ((integerColumnCharacter v c x).ker : Set (Multiplicative (Fin n → Ov))) := by
  have he : ((integerColumnCharacter v c x).ker : Set (Multiplicative (Fin n → Ov))) =
      (fun b => integerColumnPairing v c x (Multiplicative.toAdd b)) ⁻¹'
        {z | (Place.fin v).psi z = 1} := by
    ext b
    change integerColumnCharacter v c x b = 1 ↔ _
    exact ⟨fun h => congrArg Units.val h, fun h => Units.ext h⟩
  rw [he]
  apply ((Place.locallyConstant_psi_fin v).isClopen_fiber 1).2.preimage
  change Continuous (integerColumnPairing v c x)
  unfold integerColumnPairing
  apply continuous_finsetSum
  intro i _
  exact continuous_const.mul (continuous_subtype_val.comp (continuous_apply i))

private theorem integerColumnPairing_sub (c : Fv) (x y : Fin n → Fv) (b : Fin n → Ov) :
    integerColumnPairing v c (y - x) b =
      integerColumnPairing v c y b - integerColumnPairing v c x b := by
  simp [integerColumnPairing, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

/-- Equal column characters are exactly the translated dual integral ball,
in each row coordinate. -/
theorem integerColumnCharacter_eq_iff (c : Fv) (x y : Fin n → Fv) :
    integerColumnCharacter v c y = integerColumnCharacter v c x ↔
      ∀ i, (y i - x i) * c ∈ (Place.fin v).dualBall := by
  classical
  have he (b : Fin n → Ov) :
      (integerColumnCharacter v c y (Multiplicative.ofAdd b)).val =
          (integerColumnCharacter v c x (Multiplicative.ofAdd b)).val ↔
        (Place.fin v).psi (integerColumnPairing v c (y - x) b) = 1 := by
    change (Place.fin v).psi (integerColumnPairing v c y b) =
          (Place.fin v).psi (integerColumnPairing v c x b) ↔ _
    have h :=
      (Place.fin v).psi.map_add_eq_mul (integerColumnPairing v c (y - x) b)
        (integerColumnPairing v c x b)
    have hsum : integerColumnPairing v c (y - x) b + integerColumnPairing v c x b =
        integerColumnPairing v c y b := by rw [integerColumnPairing_sub, sub_add_cancel]
    rw [hsum] at h
    rw [h]
    exact ⟨fun hh => mul_right_cancel₀ ((Place.fin v).psi_ne_zero (integerColumnPairing v c x b))
      (by simpa only [one_mul] using hh), fun hh => by rw [hh, one_mul]⟩
  constructor
  · intro h i z hz
    let b : Fin n → Ov := Pi.single i ⟨z, (Place.mem_subring_fin v z).2 hz⟩
    have hb : integerColumnPairing v c (y - x) b = ((y i - x i) * c) * z := by
      unfold integerColumnPairing
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
      · simp [b]
      · intro j _ hj
        simp [b, Pi.single_eq_of_ne hj]
    rw [← hb]
    exact (he b).1 (congrArg (fun ξ => (ξ (Multiplicative.ofAdd b)).val) h)
  · intro h
    apply MonoidHom.ext
    intro b
    apply Units.ext
    apply (he b.toAdd).2
    unfold integerColumnPairing
    have hterm (i : Fin n) :
        (Place.fin v).psi (((y - x) i * c) * (b.toAdd i : Fv)) = 1 :=
      h i _ ((Place.mem_subring_fin _ _).1 (b.toAdd i).prop)
    generalize (Finset.univ : Finset (Fin n)) = s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => rw [Finset.sum_insert hi, AddChar.map_add_eq_mul, hterm, ih, mul_one]

/-- The arithmetic annihilator of the unit ball, with its additive subgroup structure. -/
noncomputable def integerColumnAnnihilator : AddSubgroup Fv where
  carrier := (Place.fin v).dualBall
  zero_mem' := by
    intro z hz
    simp
  add_mem' {x y} hx hy := by
    intro z hz
    rw [add_mul, AddChar.map_add_eq_mul, hx z hz, hy z hz, mul_one]
  neg_mem' {x} hx := by
    intro z hz
    have hh := (Place.fin v).psi.map_add_eq_mul ((-x) * z) (x * z)
    rw [neg_mul, neg_add_cancel, hx z hz, mul_one] at hh
    simpa only [neg_mul, AddChar.map_zero_eq_one] using hh.symm

theorem integerColumnAnnihilator_isOpen :
    IsOpen (integerColumnAnnihilator v : Set Fv) := by
  apply (integerColumnAnnihilator v).isOpen_of_mem_nhds (g := (0 : Fv))
  exact Filter.mem_of_superset (Metric.closedBall_mem_nhds 0 zero_lt_one)
    (Place.closedBall_subset_dualBall v)

theorem integerColumnCharacter_fiber_open (c : Fv) (x : Fin n → Fv) :
    IsOpen {y : Fin n → Fv | integerColumnCharacter v c y = integerColumnCharacter v c x} := by
  have he : {y : Fin n → Fv | integerColumnCharacter v c y = integerColumnCharacter v c x} =
      ⋂ i, (fun y : Fin n → Fv => (y i - x i) * c) ⁻¹'
        (integerColumnAnnihilator v : Set Fv) := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage]
    exact integerColumnCharacter_eq_iff v c x y
  rw [he]
  exact isOpen_iInter_of_finite fun i =>
    (integerColumnAnnihilator_isOpen v).preimage
      (((continuous_apply i).sub continuous_const).mul continuous_const)

/-- Increasing compact column lattices give arbitrarily small open
character fibers at every row. -/
theorem exists_integerColumnCharacter_fiber_subset (x : Fin n → Fv) {U : Set (Fin n → Fv)}
    (hU : U ∈ 𝓝 x) :
    ∃ c : Fv, {y | integerColumnCharacter v c y = integerColumnCharacter v c x} ⊆ U := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
  have hπ : ‖(v.uniformizer : Fv)‖ = v.step⁻¹ := by
    simpa only [v.ord_uniformizer, _root_.zpow_neg_one] using v.norm_eq v.uniformizer
  have hstep : 0 < v.step := v.step_pos
  obtain ⟨d, hd⟩ := Place.exists_dual_radius v
  have ht : Tendsto (fun k : ℕ => ‖d.val‖ * (v.step⁻¹)^k) atTop (𝓝 0) := by
    have hh := tendsto_pow_atTop_nhds_zero_of_norm_lt_one
      (x := v.step⁻¹) (by
        rw [Real.norm_of_nonneg (inv_nonneg.mpr hstep.le)]
        exact inv_lt_one_of_one_lt₀ v.one_lt_step)
    simpa only [mul_zero] using hh.const_mul ‖d.val‖
  obtain ⟨k, hk⟩ := (ht.eventually (Iio_mem_nhds hε)).exists
  let c : Fv := ((v.uniformizer : Fv)⁻¹)^k
  have hc : ‖c‖ = v.step^k := by
    simp [c, norm_pow, norm_inv, hπ]
  refine ⟨c, fun y hy => hball ?_⟩
  rw [Metric.mem_ball, dist_eq_norm]
  refine lt_of_le_of_lt ?_ hk
  apply (pi_norm_le_iff_of_nonneg
    (mul_nonneg (norm_nonneg d.val) (pow_nonneg (inv_nonneg.mpr hstep.le) k))).2
  intro i
  have he := (integerColumnCharacter_eq_iff v c x y).1 hy i
  rw [hd, Metric.mem_closedBall, dist_zero_right, norm_mul, hc] at he
  rw [Pi.sub_apply, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hstep k)]
  exact he

end TruthMines.Core.NumberTheory.Automorphic.Whittaker
