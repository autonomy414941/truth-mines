module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt

/-!
# The Real Grothendieck Constant: Definitions, Hilbert-Space Fidelity, and Base Bounds

For a finite real `m × n` matrix `M : Fin m → Fin n → ℝ`, this module defines:

* `signValues M` and `signOpt M`: the sign optimum
  `S(M) = sup { |∑ i, ∑ j, M i j * (ε i * δ j)| : |ε i| = |δ j| = 1 }`;
* `vectorValues M` and `vectorOpt M`: the real Hilbert-space vector optimum
  `V(M) = sup { |∑ i, ∑ j, M i j * ⟪x i, y j⟫_ℝ| : ‖x i‖ = ‖y j‖ = 1 }` over all finite-dimensional
  Euclidean spaces `EuclideanSpace ℝ ι`;
* `IsRealGrothendieckBound K`: `∀ m n M, vectorOpt M ≤ K * signOpt M`;
* `realGrothendieckConstant`: `K_G^ℝ = sInf { K : ℝ | IsRealGrothendieckBound K }`.

We prove:

* boundedness and nonemptiness of `signValues M` and `vectorValues M`, together with
  `0 ≤ signOpt M ≤ vectorOpt M`;
* `abs_sum_inner_le_vectorOpt_of_norm_le_one`: for any universe-polymorphic real inner product
  space `H` (possibly infinite-dimensional) and closed-unit-ball vectors `x_i, y_j ∈ H`
  (`‖x_i‖, ‖y_j‖ ≤ 1`), `|∑ i, ∑ j, M i j * ⟪x i, y j⟫_ℝ| ≤ vectorOpt M`;
* `abs_sum_le_signOpt_of_abs_le_one` (**multilinear box-to-sign extremality**): for arbitrary
  vectors `u : Fin m → ℝ` and `v : Fin n → ℝ` satisfying `|u i| ≤ 1` and `|v j| ≤ 1`,
  `|∑ i, ∑ j, M i j * (u i * v j)| ≤ signOpt M`;
* universal lower-bound witness transfer `div_le_of_isRealGrothendieckBound` and
  `div_le_realGrothendieckConstant`;
* `one_le_of_isRealGrothendieckBound` and the explicit `2 × 2` CHSH witness bound
  `sqrt_two_le_of_isRealGrothendieckBound` (`√2 ≤ K` for every real Grothendieck bound `K`).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.Analysis.Grothendieck

noncomputable section

/-- Values `|∑ i, ∑ j, M i j * (ε i * δ j)|` achieved by `±1` signs (`|ε i| = |δ j| = 1`). -/
def signValues {m n : ℕ} (M : Fin m → Fin n → ℝ) : Set ℝ :=
  {r | ∃ (ε : Fin m → ℝ) (δ : Fin n → ℝ),
    (∀ i, |ε i| = 1) ∧ (∀ j, |δ j| = 1) ∧
      r = |∑ i, ∑ j, M i j * (ε i * δ j)|}

/-- The sign optimum `S(M) = sup_{|ε_i|=|δ_j|=1} |∑_{i,j} M_{ij} ε_i δ_j|`. -/
def signOpt {m n : ℕ} (M : Fin m → Fin n → ℝ) : ℝ :=
  sSup (signValues M)

/-- Values `|∑ i, ∑ j, M i j * ⟪x i, y j⟫|` achieved by unit vectors in `EuclideanSpace ℝ ι`
over any finite index type `ι`. -/
def vectorValues {m n : ℕ} (M : Fin m → Fin n → ℝ) : Set ℝ :=
  {r | ∃ (ι : Type) (_ : Fintype ι)
      (x : Fin m → EuclideanSpace ℝ ι) (y : Fin n → EuclideanSpace ℝ ι),
    (∀ i, ‖x i‖ = 1) ∧ (∀ j, ‖y j‖ = 1) ∧
      r = |∑ i, ∑ j, M i j * inner ℝ (x i) (y j)|}

/-- The Hilbert-space vector optimum `V(M) = sup_{‖x_i‖=‖y_j‖=1} |∑_{i,j} M_{ij} ⟪x_i, y_j⟫|`. -/
def vectorOpt {m n : ℕ} (M : Fin m → Fin n → ℝ) : ℝ :=
  sSup (vectorValues M)

/-- `K` is a real Grothendieck bound if `V(M) ≤ K · S(M)` for every finite real matrix `M`. -/
def IsRealGrothendieckBound (K : ℝ) : Prop :=
  ∀ (m n : ℕ) (M : Fin m → Fin n → ℝ), vectorOpt M ≤ K * signOpt M

/-- The real Grothendieck constant `K_G^ℝ`: the infimum of all real Grothendieck bounds. -/
def realGrothendieckConstant : ℝ :=
  sInf {K | IsRealGrothendieckBound K}

/-! ## Boundedness, Nonemptiness, and Order Properties of `signOpt` and `vectorOpt` -/

/-- Absolute entry sum `∑ i, ∑ j, |M i j|`, an explicit upper bound on both `S(M)` and `V(M)`. -/
def entryL1Norm {m n : ℕ} (M : Fin m → Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, |M i j|

theorem entryL1Norm_nonneg {m n : ℕ} (M : Fin m → Fin n → ℝ) :
    0 ≤ entryL1Norm M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem signValues_nonempty {m n : ℕ} (M : Fin m → Fin n → ℝ) :
    (signValues M).Nonempty := by
  refine ⟨|∑ i, ∑ j, M i j * ((1 : ℝ) * 1)|, fun _ => 1, fun _ => 1, ?_, ?_, rfl⟩
  · intro _; simp
  · intro _; simp

theorem signValues_bddAbove {m n : ℕ} (M : Fin m → Fin n → ℝ) :
    BddAbove (signValues M) := by
  refine ⟨entryL1Norm M, ?_⟩
  rintro r ⟨ε, δ, hε, hδ, rfl⟩
  calc
    |∑ i, ∑ j, M i j * (ε i * δ j)|
        ≤ ∑ i, |∑ j, M i j * (ε i * δ j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |M i j * (ε i * δ j)| :=
        Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, ∑ j, |M i j| := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [abs_mul, abs_mul, hε i, hδ j, mul_one, mul_one]
    _ = entryL1Norm M := rfl

theorem le_signOpt_of_signs {m n : ℕ} (M : Fin m → Fin n → ℝ)
    (ε : Fin m → ℝ) (δ : Fin n → ℝ) (hε : ∀ i, |ε i| = 1) (hδ : ∀ j, |δ j| = 1) :
    |∑ i, ∑ j, M i j * (ε i * δ j)| ≤ signOpt M :=
  le_csSup (signValues_bddAbove M) ⟨ε, δ, hε, hδ, rfl⟩

theorem signOpt_nonneg {m n : ℕ} (M : Fin m → Fin n → ℝ) :
    0 ≤ signOpt M := by
  have h := le_signOpt_of_signs M (fun _ => 1) (fun _ => 1) (fun _ => by simp) (fun _ => by simp)
  exact (abs_nonneg _).trans h

theorem signOpt_le_entryL1Norm {m n : ℕ} (M : Fin m → Fin n → ℝ) :
    signOpt M ≤ entryL1Norm M := by
  refine csSup_le (signValues_nonempty M) ?_
  rintro r ⟨ε, δ, hε, hδ, rfl⟩
  calc
    |∑ i, ∑ j, M i j * (ε i * δ j)|
        ≤ ∑ i, ∑ j, |M i j * (ε i * δ j)| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
    _ = entryL1Norm M := by
        unfold entryL1Norm
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [abs_mul, abs_mul, hε i, hδ j, mul_one, mul_one]

/-- Scalar embedding into `1`-dimensional Euclidean space `EuclideanSpace ℝ Unit`. -/
def unitScalarVec (c : ℝ) : EuclideanSpace ℝ Unit :=
  WithLp.toLp 2 (fun _ : Unit => c)

theorem norm_unitScalarVec (c : ℝ) : ‖unitScalarVec c‖ = |c| := by
  rw [EuclideanSpace.norm_eq]
  simp [unitScalarVec, Real.sqrt_sq_eq_abs]

theorem inner_unitScalarVec (a b : ℝ) :
    inner ℝ (unitScalarVec a) (unitScalarVec b) = a * b := by
  rw [PiLp.inner_apply]
  simp [unitScalarVec, mul_comm]

theorem signValues_subset_vectorValues {m n : ℕ} (M : Fin m → Fin n → ℝ) :
    signValues M ⊆ vectorValues M := by
  rintro r ⟨ε, δ, hε, hδ, rfl⟩
  refine ⟨Unit, inferInstance, fun i => unitScalarVec (ε i), fun j => unitScalarVec (δ j),
    ?_, ?_, ?_⟩
  · intro i; rw [norm_unitScalarVec, hε i]
  · intro j; rw [norm_unitScalarVec, hδ j]
  · simp only [inner_unitScalarVec]

theorem vectorValues_nonempty {m n : ℕ} (M : Fin m → Fin n → ℝ) :
    (vectorValues M).Nonempty :=
  (signValues_nonempty M).mono (signValues_subset_vectorValues M)

theorem vectorValues_bddAbove {m n : ℕ} (M : Fin m → Fin n → ℝ) :
    BddAbove (vectorValues M) := by
  refine ⟨entryL1Norm M, ?_⟩
  rintro r ⟨ι, hι, x, y, hx, hy, rfl⟩
  let _ : Fintype ι := hι
  calc
    |∑ i, ∑ j, M i j * inner ℝ (x i) (y j)|
        ≤ ∑ i, ∑ j, |M i j * inner ℝ (x i) (y j)| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i, ∑ j, |M i j| := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul]
        have hcs : |inner ℝ (x i) (y j)| ≤ 1 := by
          calc
            |inner ℝ (x i) (y j)| ≤ ‖x i‖ * ‖y j‖ := abs_real_inner_le_norm (x i) (y j)
            _ = 1 := by rw [hx i, hy j, mul_one]
        exact mul_le_of_le_one_right (abs_nonneg _) hcs
    _ = entryL1Norm M := rfl

theorem le_vectorOpt_of_unit_vectors {m n : ℕ} (M : Fin m → Fin n → ℝ)
    {ι : Type} [Fintype ι] (x : Fin m → EuclideanSpace ℝ ι) (y : Fin n → EuclideanSpace ℝ ι)
    (hx : ∀ i, ‖x i‖ = 1) (hy : ∀ j, ‖y j‖ = 1) :
    |∑ i, ∑ j, M i j * inner ℝ (x i) (y j)| ≤ vectorOpt M :=
  le_csSup (vectorValues_bddAbove M) ⟨ι, inferInstance, x, y, hx, hy, rfl⟩

theorem signOpt_le_vectorOpt {m n : ℕ} (M : Fin m → Fin n → ℝ) :
    signOpt M ≤ vectorOpt M :=
  csSup_le_csSup (vectorValues_bddAbove M) (signValues_nonempty M)
    (signValues_subset_vectorValues M)

theorem vectorOpt_nonneg {m n : ℕ} (M : Fin m → Fin n → ℝ) :
    0 ≤ vectorOpt M :=
  (signOpt_nonneg M).trans (signOpt_le_vectorOpt M)

/-! ## General Real Hilbert-Space Closed-Unit-Ball Fidelity -/

universe u

/-- **General Hilbert-Space Closed-Unit-Ball Fidelity**: for any real inner product space `H`
(in any universe `u`, possibly infinite-dimensional) and any vectors `x : Fin m → H`,
`y : Fin n → H` in the closed unit ball (`‖x i‖ ≤ 1`, `‖y j‖ ≤ 1`),
`|∑ i, ∑ j, M i j * ⟪x i, y j⟫_ℝ| ≤ vectorOpt M`. -/
theorem abs_sum_inner_le_vectorOpt_of_norm_le_one {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {m n : ℕ} (M : Fin m → Fin n → ℝ)
    (x : Fin m → H) (y : Fin n → H)
    (hx : ∀ i, ‖x i‖ ≤ 1) (hy : ∀ j, ‖y j‖ ≤ 1) :
    |∑ i, ∑ j, M i j * inner ℝ (x i) (y j)| ≤ vectorOpt M := by
  let S : Set H := Set.range x ∪ Set.range y
  have hS_fin : S.Finite := (Set.finite_range x).union (Set.finite_range y)
  let W : Submodule ℝ H := Submodule.span ℝ S
  have : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ hS_fin
  let d : ℕ := Module.finrank ℝ W
  let b := stdOrthonormalBasis ℝ W
  let xW : Fin m → W := fun i => ⟨x i, Submodule.subset_span (Or.inl ⟨i, rfl⟩)⟩
  let yW : Fin n → W := fun j => ⟨y j, Submodule.subset_span (Or.inr ⟨j, rfl⟩)⟩
  let x' : Fin m → EuclideanSpace ℝ (Fin d) := fun i => b.repr (xW i)
  let y' : Fin n → EuclideanSpace ℝ (Fin d) := fun j => b.repr (yW j)
  have hx' : ∀ i, ‖x' i‖ ≤ 1 := by
    intro i
    change ‖b.repr (xW i)‖ ≤ 1
    rw [b.repr.norm_map]
    exact hx i
  have hy' : ∀ j, ‖y' j‖ ≤ 1 := by
    intro j
    change ‖b.repr (yW j)‖ ≤ 1
    rw [b.repr.norm_map]
    exact hy j
  have hinner' : ∀ i j, inner ℝ (x' i) (y' j) = inner ℝ (x i) (y j) := by
    intro i j
    change inner ℝ (b.repr (xW i)) (b.repr (yW j)) = inner ℝ (x i) (y j)
    rw [b.repr.inner_map_map]
    rfl
  let u : Fin m → EuclideanSpace ℝ (Fin d ⊕ Bool) := fun i =>
    WithLp.toLp 2 fun k =>
      match k with
      | Sum.inl r => (x' i).ofLp r
      | Sum.inr true => Real.sqrt (1 - ‖x' i‖ ^ 2)
      | Sum.inr false => 0
  let v : Fin n → EuclideanSpace ℝ (Fin d ⊕ Bool) := fun j =>
    WithLp.toLp 2 fun k =>
      match k with
      | Sum.inl r => (y' j).ofLp r
      | Sum.inr true => 0
      | Sum.inr false => Real.sqrt (1 - ‖y' j‖ ^ 2)
  have hu : ∀ i, ‖u i‖ = 1 := by
    intro i
    have hsub : 0 ≤ 1 - ‖x' i‖ ^ 2 := by
      have h1 : ‖x' i‖ ^ 2 ≤ 1 := by nlinarith [hx' i, norm_nonneg (x' i)]
      linarith
    have hsq : ‖u i‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fintype.sum_sum_type, Fintype.sum_bool]
      have hleft :
          (∑ r : Fin d, inner ℝ ((u i).ofLp (Sum.inl r)) ((u i).ofLp (Sum.inl r))) =
            ‖x' i‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
      have hright :
          inner ℝ ((u i).ofLp (Sum.inr true)) ((u i).ofLp (Sum.inr true)) +
            inner ℝ ((u i).ofLp (Sum.inr false)) ((u i).ofLp (Sum.inr false)) =
              1 - ‖x' i‖ ^ 2 := by
        dsimp [u]
        simp only [conj_trivial, mul_zero, add_zero]
        exact Real.mul_self_sqrt hsub
      rw [hleft, hright]
      ring
    have hnn : 0 ≤ ‖u i‖ := norm_nonneg (u i)
    nlinarith [sq_nonneg (‖u i‖ - 1)]
  have hv : ∀ j, ‖v j‖ = 1 := by
    intro j
    have hsub : 0 ≤ 1 - ‖y' j‖ ^ 2 := by
      have h1 : ‖y' j‖ ^ 2 ≤ 1 := by nlinarith [hy' j, norm_nonneg (y' j)]
      linarith
    have hsq : ‖v j‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fintype.sum_sum_type, Fintype.sum_bool]
      have hleft :
          (∑ r : Fin d, inner ℝ ((v j).ofLp (Sum.inl r)) ((v j).ofLp (Sum.inl r))) =
            ‖y' j‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
      have hright :
          inner ℝ ((v j).ofLp (Sum.inr true)) ((v j).ofLp (Sum.inr true)) +
            inner ℝ ((v j).ofLp (Sum.inr false)) ((v j).ofLp (Sum.inr false)) =
              1 - ‖y' j‖ ^ 2 := by
        dsimp [v]
        simp only [conj_trivial, mul_zero, zero_add]
        exact Real.mul_self_sqrt hsub
      rw [hleft, hright]
      ring
    have hnn : 0 ≤ ‖v j‖ := norm_nonneg (v j)
    nlinarith [sq_nonneg (‖v j‖ - 1)]
  have hinner_uv : ∀ i j, inner ℝ (u i) (v j) = inner ℝ (x i) (y j) := by
    intro i j
    rw [← hinner' i j, PiLp.inner_apply, PiLp.inner_apply, Fintype.sum_sum_type, Fintype.sum_bool]
    have hslack :
        inner ℝ ((u i).ofLp (Sum.inr true)) ((v j).ofLp (Sum.inr true)) +
          inner ℝ ((u i).ofLp (Sum.inr false)) ((v j).ofLp (Sum.inr false)) = 0 := by
      simp [u, v]
    rw [hslack, add_zero]
  have hrew :
      (∑ i, ∑ j, M i j * inner ℝ (x i) (y j)) =
        ∑ i, ∑ j, M i j * inner ℝ (u i) (v j) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hinner_uv i j]
  rw [hrew]
  exact le_vectorOpt_of_unit_vectors M u v hu hv

/-! ## Multilinear Box-to-Sign Extremality (`[-1, 1]^m × [-1, 1]^n` vs `{-1, 1}^m × {-1, 1}^n`) -/

private lemma abs_affine_step (C a u : ℝ) (hu : |u| ≤ 1) :
    ∃ s : ℝ, |s| = 1 ∧ |C + a * u| ≤ |C + a * s| := by
  by_cases hCa : 0 ≤ C * a
  · refine ⟨1, by simp, ?_⟩
    have hsame : |C + a * 1| = |C| + |a| := by
      rw [mul_one]
      have hmul : 0 ≤ C * a := hCa
      rcases le_total 0 C with hC | hC
      · by_cases hC0 : C = 0
        · subst hC0; simp
        · have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
          have ha : 0 ≤ a := nonneg_of_mul_nonneg_right hmul hCpos
          rw [abs_of_nonneg (add_nonneg hC ha), abs_of_nonneg hC, abs_of_nonneg ha]
      · by_cases hC0 : C = 0
        · subst hC0; simp
        · have hCneg : C < 0 := lt_of_le_of_ne hC hC0
          have ha : a ≤ 0 := nonpos_of_mul_nonneg_right hmul hCneg
          rw [abs_of_nonpos (add_nonpos hC ha), abs_of_nonpos hC, abs_of_nonpos ha]
          ring
    calc
      |C + a * u| ≤ |C| + |a * u| := abs_add_le C (a * u)
      _ = |C| + |a| * |u| := by rw [abs_mul]
      _ ≤ |C| + |a| * 1 := by gcongr
      _ = |C + a * 1| := by rw [mul_one, hsame]
  · refine ⟨-1, by simp, ?_⟩
    have hCa_neg : C * a < 0 := lt_of_not_ge hCa
    have hopp : |C + a * (-1)| = |C| + |a| := by
      have hmul : 0 ≤ C * (-a) := by linarith
      rcases le_total 0 C with hC | hC
      · have hCpos : 0 < C := lt_of_le_of_ne hC (by rintro rfl; simp at hCa_neg)
        have hna : 0 ≤ -a := nonneg_of_mul_nonneg_right hmul hCpos
        have ha : a ≤ 0 := neg_nonneg.mp hna
        have hadd : 0 ≤ C + a * (-1) := by linarith
        rw [abs_of_nonneg hadd, abs_of_nonneg hC, abs_of_nonpos ha]
        ring
      · have hCneg : C < 0 := lt_of_le_of_ne hC (by rintro rfl; simp at hCa_neg)
        have hna : -a ≤ 0 := nonpos_of_mul_nonneg_right hmul hCneg
        have ha : 0 ≤ a := neg_nonpos.mp hna
        have hadd : C + a * (-1) ≤ 0 := by linarith
        rw [abs_of_nonpos hadd, abs_of_nonpos hC, abs_of_nonneg ha]
        ring
    calc
      |C + a * u| ≤ |C| + |a * u| := abs_add_le C (a * u)
      _ = |C| + |a| * |u| := by rw [abs_mul]
      _ ≤ |C| + |a| * 1 := by gcongr
      _ = |C + a * (-1)| := by rw [mul_one, hopp]

private lemma exists_signs_abs_linear_le {α : Type*} [DecidableEq α]
    (S : Finset α) (c : ℝ) (a u : α → ℝ) (hu : ∀ i ∈ S, |u i| ≤ 1) :
    ∃ ε : α → ℝ, (∀ i, |ε i| = 1) ∧
      |c + ∑ i ∈ S, a i * u i| ≤ |c + ∑ i ∈ S, a i * ε i| := by
  induction S using Finset.induction_on generalizing c with
  | empty =>
    refine ⟨fun _ => 1, fun _ => by simp, by simp⟩
  | @insert i₀ S hi₀ ih =>
    have hu_S : ∀ i ∈ S, |u i| ≤ 1 := fun i hi => hu i (Finset.mem_insert_of_mem hi)
    have hu₀ : |u i₀| ≤ 1 := hu i₀ (Finset.mem_insert_self i₀ S)
    rcases ih (c + a i₀ * u i₀) hu_S with ⟨ε, hε, hstep1⟩
    rcases abs_affine_step (c + ∑ i ∈ S, a i * ε i) (a i₀) (u i₀) hu₀ with ⟨s, hs, hstep2⟩
    refine ⟨Function.update ε i₀ s, ?_, ?_⟩
    · intro i
      by_cases h : i = i₀
      · subst h; simpa using hs
      · simpa [Function.update_of_ne h] using hε i
    · have hsum_eq : ∑ i ∈ S, a i * Function.update ε i₀ s i = ∑ i ∈ S, a i * ε i := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hne : i ≠ i₀ := fun h => hi₀ (h ▸ hi)
        rw [Function.update_of_ne hne]
      rw [Finset.sum_insert hi₀, Finset.sum_insert hi₀, Function.update_self, hsum_eq]
      have h1 : c + (a i₀ * u i₀ + ∑ i ∈ S, a i * u i) =
          (c + a i₀ * u i₀) + ∑ i ∈ S, a i * u i := by ring
      have h2 : (c + a i₀ * u i₀) + ∑ i ∈ S, a i * ε i =
          (c + ∑ i ∈ S, a i * ε i) + a i₀ * u i₀ := by ring
      have h3 : (c + ∑ i ∈ S, a i * ε i) + a i₀ * s =
          c + (a i₀ * s + ∑ i ∈ S, a i * ε i) := by ring
      calc
        |c + (a i₀ * u i₀ + ∑ i ∈ S, a i * u i)|
            = |(c + a i₀ * u i₀) + ∑ i ∈ S, a i * u i| := by rw [h1]
        _ ≤ |(c + a i₀ * u i₀) + ∑ i ∈ S, a i * ε i| := hstep1
        _ = |(c + ∑ i ∈ S, a i * ε i) + a i₀ * u i₀| := by rw [h2]
        _ ≤ |(c + ∑ i ∈ S, a i * ε i) + a i₀ * s| := hstep2
        _ = |c + (a i₀ * s + ∑ i ∈ S, a i * ε i)| := by rw [h3]

/-- **Multilinear Box-to-Sign Extremality**: every bilinear evaluation on `[-1, 1]^m × [-1, 1]^n`
is bounded above by `signOpt M`. Consequently, both randomized `±1` rounding schemes and
deterministic soft-sign maps `f, g : Ω → [-1, 1]` never exceed `S(M)`. -/
theorem abs_sum_le_signOpt_of_abs_le_one {m n : ℕ} (M : Fin m → Fin n → ℝ)
    (u : Fin m → ℝ) (v : Fin n → ℝ) (hu : ∀ i, |u i| ≤ 1) (hv : ∀ j, |v j| ≤ 1) :
    |∑ i, ∑ j, M i j * (u i * v j)| ≤ signOpt M := by
  have hrew_u : (∑ i, ∑ j, M i j * (u i * v j)) =
      0 + ∑ i ∈ Finset.univ, (∑ j, M i j * v j) * u i := by
    rw [zero_add]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  rcases exists_signs_abs_linear_le Finset.univ 0 (fun i => ∑ j, M i j * v j) u
      (fun i _ => hu i) with ⟨ε, hε, hstep_u⟩
  have hrew_v : (0 + ∑ i ∈ Finset.univ, (∑ j, M i j * v j) * ε i) =
      0 + ∑ j ∈ Finset.univ, (∑ i, M i j * ε i) * v j := by
    rw [zero_add, zero_add]
    calc
      ∑ i, (∑ j, M i j * v j) * ε i
          = ∑ i, ∑ j, M i j * v j * ε i :=
            Finset.sum_congr rfl fun i _ => Finset.sum_mul _ _ _
      _ = ∑ j, ∑ i, M i j * v j * ε i := Finset.sum_comm
      _ = ∑ j, (∑ i, M i j * ε i) * v j := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => by ring
  rcases exists_signs_abs_linear_le Finset.univ 0 (fun j => ∑ i, M i j * ε i) v
      (fun j _ => hv j) with ⟨δ, hδ, hstep_v⟩
  have hfinal : (0 + ∑ j ∈ Finset.univ, (∑ i, M i j * ε i) * δ j) =
      ∑ i, ∑ j, M i j * (ε i * δ j) := by
    rw [zero_add]
    calc
      ∑ j, (∑ i, M i j * ε i) * δ j
          = ∑ j, ∑ i, M i j * ε i * δ j :=
            Finset.sum_congr rfl fun j _ => Finset.sum_mul _ _ _
      _ = ∑ i, ∑ j, M i j * (ε i * δ j) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ =>
              Finset.sum_congr rfl fun j _ => by ring
  calc
    |∑ i, ∑ j, M i j * (u i * v j)|
        = |0 + ∑ i ∈ Finset.univ, (∑ j, M i j * v j) * u i| := by rw [hrew_u]
    _ ≤ |0 + ∑ i ∈ Finset.univ, (∑ j, M i j * v j) * ε i| := hstep_u
    _ = |0 + ∑ j ∈ Finset.univ, (∑ i, M i j * ε i) * v j| := by rw [hrew_v]
    _ ≤ |0 + ∑ j ∈ Finset.univ, (∑ i, M i j * ε i) * δ j| := hstep_v
    _ = |∑ i, ∑ j, M i j * (ε i * δ j)| := by rw [hfinal]
    _ ≤ signOpt M := le_signOpt_of_signs M ε δ hε hδ

/-! ## Universal Witness Transfer and Explicit Base Lower Bounds (`1` and `√2`) -/

/-- The `1 × 1` identity matrix shows `1 ≤ K` for every real Grothendieck bound `K`. -/
theorem one_le_of_isRealGrothendieckBound {K : ℝ} (hK : IsRealGrothendieckBound K) :
    1 ≤ K := by
  let M : Fin 1 → Fin 1 → ℝ := fun _ _ => 1
  have hS_le : signOpt M ≤ 1 := by
    refine (signOpt_le_entryL1Norm M).trans ?_
    simp [entryL1Norm, M]
  have hV_ge : 1 ≤ vectorOpt M := by
    have h := le_signOpt_of_signs M (fun _ => 1) (fun _ => 1) (fun _ => by simp) (fun _ => by simp)
    have h1 : (1 : ℝ) ≤ signOpt M := by simpa [M] using h
    exact h1.trans (signOpt_le_vectorOpt M)
  have hS_ge : 1 ≤ signOpt M := by
    have h := le_signOpt_of_signs M (fun _ => 1) (fun _ => 1) (fun _ => by simp) (fun _ => by simp)
    simpa [M] using h
  have hS_eq : signOpt M = 1 := le_antisymm hS_le hS_ge
  have hbound := hK 1 1 M
  rw [hS_eq, mul_one] at hbound
  exact hV_ge.trans hbound

theorem nonneg_of_isRealGrothendieckBound {K : ℝ} (hK : IsRealGrothendieckBound K) :
    0 ≤ K :=
  le_trans zero_le_one (one_le_of_isRealGrothendieckBound hK)

theorem bddBelow_realGrothendieckBounds :
    BddBelow {K : ℝ | IsRealGrothendieckBound K} :=
  ⟨1, fun _ hK => one_le_of_isRealGrothendieckBound hK⟩

theorem realGrothendieckConstant_le_of_isBound {K : ℝ} (hK : IsRealGrothendieckBound K) :
    realGrothendieckConstant ≤ K :=
  csInf_le bddBelow_realGrothendieckBounds hK

/-- Universal finite-matrix lower-bound witness transfer: if unit vectors achieve `V₀` on `M`
while `signOpt M ≤ S₀` (`0 < S₀`), then `V₀ / S₀ ≤ K` for every real Grothendieck bound `K`. -/
theorem div_le_of_isRealGrothendieckBound {m n : ℕ} (M : Fin m → Fin n → ℝ)
    {V₀ S₀ K : ℝ} (hS₀ : 0 < S₀) (hV : V₀ ≤ vectorOpt M) (hS : signOpt M ≤ S₀)
    (hK : IsRealGrothendieckBound K) :
    V₀ / S₀ ≤ K := by
  rw [div_le_iff₀ hS₀]
  have hK_nn : 0 ≤ K := nonneg_of_isRealGrothendieckBound hK
  calc
    V₀ ≤ vectorOpt M := hV
    _ ≤ K * signOpt M := hK m n M
    _ ≤ K * S₀ := mul_le_mul_of_nonneg_left hS hK_nn

/-- If at least one finite real Grothendieck bound exists, any finite-matrix witness ratio
`V₀ / S₀` bounds `realGrothendieckConstant` from below. -/
theorem div_le_realGrothendieckConstant {m n : ℕ} (M : Fin m → Fin n → ℝ)
    {V₀ S₀ : ℝ} (hS₀ : 0 < S₀) (hV : V₀ ≤ vectorOpt M) (hS : signOpt M ≤ S₀)
    (hne : ({K : ℝ | IsRealGrothendieckBound K}).Nonempty) :
    V₀ / S₀ ≤ realGrothendieckConstant :=
  le_csInf hne fun _ hK => div_le_of_isRealGrothendieckBound M hS₀ hV hS hK

/-- The `2 × 2` CHSH / Hadamard matrix `[[1, 1], [1, -1]]` proves `√2 ≤ K` for every real
Grothendieck bound `K`. -/
theorem sqrt_two_le_of_isRealGrothendieckBound {K : ℝ} (hK : IsRealGrothendieckBound K) :
    Real.sqrt 2 ≤ K := by
  let M : Fin 2 → Fin 2 → ℝ := fun i j =>
    if i.1 = 1 ∧ j.1 = 1 then -1 else 1
  have hS : signOpt M ≤ 2 := by
    refine csSup_le (signValues_nonempty M) ?_
    rintro r ⟨ε, δ, hε, hδ, rfl⟩
    have h0 : ε 0 = 1 ∨ ε 0 = -1 := (abs_eq (by norm_num)).mp (hε 0)
    have h1 : ε 1 = 1 ∨ ε 1 = -1 := (abs_eq (by norm_num)).mp (hε 1)
    have g0 : δ 0 = 1 ∨ δ 0 = -1 := (abs_eq (by norm_num)).mp (hδ 0)
    have g1 : δ 1 = 1 ∨ δ 1 = -1 := (abs_eq (by norm_num)).mp (hδ 1)
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    dsimp [M]
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;>
      rcases g0 with g0 | g0 <;> rcases g1 with g1 | g1 <;>
      norm_num [h0, h1, g0, g1]
  let invs2 : ℝ := 1 / Real.sqrt 2
  let x : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i =>
    if i.1 = 0 then WithLp.toLp 2 ![1, 0] else WithLp.toLp 2 ![0, 1]
  let y : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun j =>
    if j.1 = 0 then WithLp.toLp 2 ![invs2, invs2] else WithLp.toLp 2 ![invs2, -invs2]
  have hinvs2_sq : invs2 ^ 2 = 1 / 2 := by
    dsimp [invs2]
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hx : ∀ i, ‖x i‖ = 1 := by
    intro i
    fin_cases i <;>
      · rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
        simp [x]
  have hy : ∀ j, ‖y j‖ = 1 := by
    intro j
    fin_cases j <;>
      · rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
        simp [y, Real.norm_eq_abs, sq_abs, hinvs2_sq]
        norm_num
  have hV : 2 * Real.sqrt 2 ≤ vectorOpt M := by
    refine le_trans ?_ (le_vectorOpt_of_unit_vectors M x y hx hy)
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [PiLp.inner_apply, Fin.sum_univ_two, M, x, y]
    norm_num [invs2]
    have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have h4 : |(4 : ℝ) * (Real.sqrt 2)⁻¹| = 2 * Real.sqrt 2 := by
      rw [abs_of_pos (by positivity)]
      have hne : Real.sqrt 2 ≠ 0 := ne_of_gt hs2_pos
      apply mul_right_cancel₀ hne
      calc
        4 * (Real.sqrt 2)⁻¹ * Real.sqrt 2 = 4 * ((Real.sqrt 2)⁻¹ * Real.sqrt 2) := by ring
        _ = 4 := by rw [inv_mul_cancel₀ hne, mul_one]
        _ = 2 * (Real.sqrt 2 * Real.sqrt 2) := by rw [Real.mul_self_sqrt (by norm_num)]; norm_num
        _ = 2 * Real.sqrt 2 * Real.sqrt 2 := by ring
    have hsum4 : (Real.sqrt 2)⁻¹ + (Real.sqrt 2)⁻¹ + ((Real.sqrt 2)⁻¹ + (Real.sqrt 2)⁻¹) =
        4 * (Real.sqrt 2)⁻¹ := by ring
    rw [hsum4, h4]
  have hdiv := div_le_of_isRealGrothendieckBound M (by norm_num : (0 : ℝ) < 2) hV hS hK
  have heq : 2 * Real.sqrt 2 / 2 = Real.sqrt 2 := by ring
  rwa [heq] at hdiv

end

end TruthMines.Core.Analysis.Grothendieck
