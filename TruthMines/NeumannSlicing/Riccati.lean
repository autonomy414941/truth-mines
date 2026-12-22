import TruthMines.NeumannSlicing.Angle
import TruthMines.NeumannSlicing.Copies

/-!
# Negative subspaces of a discrete path energy

For a path `a₀, a₁, …` in a finite dimensional complex space consider
`∑ (h⁻¹ ‖a_{j+1} - a_j‖² - ⟨a_j, P_j a_j⟩)` over `m` steps with free endpoints.
Let `r` be the dimension of the space and `0 < h ≤ 1`. If every `P_j` is symmetric, satisfies
`⟨v, P_j v⟩ ≤ h ‖v‖²` and has norm at most `B h`, then the index is at least
`π⁻¹ (∑ tr P_j - (11 + B²) h² r m) - r` (`path_index`). The norm bound is a separate hypothesis for
indefinite operators and controls the second order error. The operators need not commute.
The proof eliminates the last node. This is a Riccati step for the boundary
operator, whose angle controls the number of negative directions gained.
-/

open Finset ComplexConjugate Module
open scoped Real InnerProductSpace

noncomputable section
namespace TruthMines.NeumannSlicing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- Energy of a path with `m` steps and free endpoints. -/
def pathEnergy (h : ℝ) (P : ℕ → E →ₗ[ℂ] E) (m : ℕ) (a : ℕ → E) : ℝ :=
  ∑ j ∈ range m, (h⁻¹ * ‖a (j + 1) - a j‖^2 - (⟪a j, P j (a j)⟫_ℂ).re)

/-- Real part of the trace. -/
def reTrace (T : E →ₗ[ℂ] E) : ℝ := (LinearMap.trace ℂ E T).re

omit [FiniteDimensional ℂ E] in
theorem reTrace_eq {ι : Type*} [Fintype ι] (T : E →ₗ[ℂ] E) (u : OrthonormalBasis ι ℂ E) :
    reTrace T = ∑ i, (⟪u i, T (u i)⟫_ℂ).re := by
  rw [reTrace, T.trace_eq_sum_inner u, Complex.re_sum]

private def negSpace {n : ℕ} (u : OrthonormalBasis (Fin n) ℂ E) (l : Fin n → ℝ) :
    Submodule ℂ E :=
  Submodule.span ℂ (Set.range fun i : {i // l i < 0} => u i)

omit [FiniteDimensional ℂ E] in
private lemma negSpace_finrank {n : ℕ} (u : OrthonormalBasis (Fin n) ℂ E) (l : Fin n → ℝ) :
    (finrank ℂ (negSpace u l) : ℝ) = ∑ i, if l i < 0 then (1:ℝ) else 0 := by
  classical
  have h := finrank_span_eq_card
    (u.toBasis.linearIndependent.comp (fun i : {i // l i < 0} => i.1) Subtype.val_injective)
  have h' : finrank ℂ (negSpace u l) = Fintype.card {i // l i < 0} := by
    rw [← h]
    unfold negSpace
    congr 2
  rw [h', Fintype.card_subtype, card_eq_sum_ones, Nat.cast_sum, sum_filter]
  simp

omit [FiniteDimensional ℂ E] in
private lemma negSpace_neg {n : ℕ} (u : OrthonormalBasis (Fin n) ℂ E) (l : Fin n → ℝ)
    {z : E} (hz : z ∈ negSpace u l) (h0 : z ≠ 0) :
    ∑ i, l i * ‖⟪u i, z⟫_ℂ‖^2 < 0 := by
  have hv (i) (hi : ¬ l i < 0) : ⟪u i, z⟫_ℂ = 0 := by
    have hle : negSpace u l ≤ LinearMap.ker (innerₛₗ ℂ (u i)) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨j, rfl⟩
      have : i ≠ j := fun h => hi (h ▸ j.2)
      simpa using u.orthonormal.2 this
    simpa using hle hz
  obtain ⟨i, hi⟩ : ∃ i, ⟪u i, z⟫_ℂ ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h := u.sum_sq_norm_inner_right z
    simp only [hcon, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      sum_const_zero] at h
    exact h0 (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h.symm))
  have hli : l i < 0 := by
    by_contra h
    exact hi (hv i h)
  refine sum_neg' (fun j _ => ?_) ⟨i, mem_univ _, ?_⟩
  · by_cases h : l j < 0
    · exact mul_nonpos_of_nonpos_of_nonneg h.le (sq_nonneg _)
    · simp [hv j h]
  · exact mul_neg_of_neg_of_pos hli (by positivity)

/-- A diagonal operator in an orthonormal basis. -/
private def diagOp {n : ℕ} (u : OrthonormalBasis (Fin n) ℂ E) (l : Fin n → ℝ) : E →ₗ[ℂ] E :=
  u.toBasis.constr ℂ fun i => (l i : ℂ) • u i

omit [FiniteDimensional ℂ E] in
private lemma diagOp_basis {n : ℕ} (u : OrthonormalBasis (Fin n) ℂ E) (l : Fin n → ℝ) (i) :
    diagOp u l (u i) = (l i : ℂ) • u i := by
  simp [diagOp]

omit [FiniteDimensional ℂ E] in
private lemma diagOp_inner {n : ℕ} (u : OrthonormalBasis (Fin n) ℂ E) (l : Fin n → ℝ) (i)
    (x : E) : ⟪u i, diagOp u l x⟫_ℂ = (l i : ℂ) * ⟪u i, x⟫_ℂ := by
  classical
  conv_lhs => rw [← u.sum_repr x, map_sum]
  simp only [map_smul, diagOp_basis, inner_sum, inner_smul_right, u.repr_apply_apply]
  rw [sum_eq_single i]
  · rw [orthonormal_iff_ite.mp u.orthonormal]
    simp [mul_comm]
  · intro j _ hj
    rw [orthonormal_iff_ite.mp u.orthonormal]
    simp [hj.symm]
  · simp

omit [FiniteDimensional ℂ E] in
private lemma diagOp_symm {n : ℕ} (u : OrthonormalBasis (Fin n) ℂ E) (l : Fin n → ℝ) :
    (diagOp u l).IsSymmetric := by
  intro x y
  rw [← u.sum_inner_mul_inner, ← u.sum_inner_mul_inner]
  refine sum_congr rfl fun i _ => ?_
  rw [diagOp_inner, ← inner_conj_symm (diagOp u l x), diagOp_inner, map_mul, inner_conj_symm,
    Complex.conj_ofReal]
  ring

omit [FiniteDimensional ℂ E] in
private lemma diagOp_form {n : ℕ} (u : OrthonormalBasis (Fin n) ℂ E) (l : Fin n → ℝ) (x : E) :
    (⟪x, diagOp u l x⟫_ℂ).re = ∑ i, l i * ‖⟪u i, x⟫_ℂ‖^2 := by
  rw [← u.sum_inner_mul_inner, Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [diagOp_inner, ← inner_conj_symm x]
  have : conj ⟪u i, x⟫_ℂ * ((l i : ℂ) * ⟪u i, x⟫_ℂ) = ((l i * ‖⟪u i, x⟫_ℂ‖^2 : ℝ) : ℂ) := by
    push_cast
    rw [← Complex.conj_mul']
    ring
  rw [this, Complex.ofReal_re]

/-- Completing the square at the last node, coefficient by coefficient. -/
private lemma square {h l : ℝ} (hh : h ≠ 0) (hl : 1 + h * l ≠ 0) (x z : ℂ) :
    h⁻¹ * ‖((1 + h * l)⁻¹ : ℝ) * x + z - x‖^2 + l * ‖((1 + h * l)⁻¹ : ℝ) * x + z‖^2 =
      l / (1 + h * l) * ‖x‖^2 + h⁻¹ * ((1 + h * l) * ‖z‖^2) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.sub_re,
    Complex.add_im, Complex.sub_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  field_simp
  ring

private lemma avoid {n : ℕ} (h : ℝ) (l : Fin n → ℝ) (hh : 0 < h) :
    ∃ e, 0 ≤ e ∧ e ≤ h^2 ∧ ∀ i, 1 + h * (l i + e) ≠ 0 := by
  classical
  let bad : Finset ℝ := univ.image fun i => -h⁻¹ - l i
  obtain ⟨e, he, hb⟩ := (Set.Ioo_infinite (show (0:ℝ) < h^2 by positivity)).exists_notMem_finset bad
  refine ⟨e, he.1.le, he.2.le, fun i hi => hb ?_⟩
  refine mem_image.mpr ⟨i, mem_univ _, ?_⟩
  field_simp
  linarith

variable {h B : ℝ} {P : ℕ → E →ₗ[ℂ] E}

private lemma riccati (hh : 0 < h) (h1 : h ≤ 1) (hs : ∀ j, (P j).IsSymmetric)
    (hu : ∀ j v, (⟪v, P j v⟫_ℂ).re ≤ h * ‖v‖^2) (hn : ∀ j v, ‖P j v‖ ≤ B * h * ‖v‖) (m : ℕ) :
    ∀ (R : E →ₗ[ℂ] E) (hR : R.IsSymmetric), ∃ S : Submodule ℂ (ℕ → E),
      Negative (fun a => pathEnergy h P m a + (⟪a m, R (a m)⟫_ℂ).re) S ∧
      ∑ j ∈ range m, reTrace (P j) ≤ π * finrank ℂ S + angle hR +
        finrank ℂ E * (π / 2) + (11 + B^2) * h^2 * finrank ℂ E * m := by
  classical
  induction m with
  | zero =>
    intro R hR
    let u := hR.eigenvectorBasis rfl
    let l := hR.eigenvalues rfl
    let ν : E →ₗ[ℂ] (ℕ → E) := LinearMap.single ℂ (fun _ : ℕ => E) 0
    have hν : Function.Injective ν := fun x y hxy => by
      simpa [ν] using congrFun hxy 0
    refine ⟨(negSpace u l).map ν, ⟨inferInstance, ?_⟩, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩ h0
      have hz0 : z ≠ 0 := fun h => h0 (by simp [h])
      have hR' : R = diagOp u l := u.toBasis.ext fun i => by
        rw [u.coe_toBasis, diagOp_basis]
        exact hR.apply_eigenvectorBasis rfl i
      have : ν z 0 = z := by simp [ν]
      simp only [pathEnergy, range_zero, sum_empty, zero_add, this]
      rw [hR', diagOp_form]
      exact negSpace_neg u l hz hz0
    · rw [← (Submodule.equivMapOfInjective ν hν _).finrank_eq, negSpace_finrank]
      simp only [range_zero, sum_empty, Nat.cast_zero, mul_zero, add_zero, angle]
      have : (finrank ℂ E : ℝ) * (π / 2) = ∑ _i : Fin (finrank ℂ E), π / 2 := by simp
      rw [this, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_nonneg fun i _ => ?_
      have h2 := Real.neg_pi_div_two_lt_arctan (l i)
      split_ifs with hc
      · linarith [Real.pi_pos]
      · have := Real.arctan_nonneg.mpr (not_lt.mp hc)
        change 0 ≤ π * 0 + Real.arctan (l i) + π / 2
        linarith [Real.pi_pos]
  | succ m ih =>
    intro R hR
    let u := hR.eigenvectorBasis rfl
    let l := hR.eigenvalues rfl
    obtain ⟨e, he0, he1, he⟩ := avoid h l hh
    let d : Fin (finrank ℂ E) → ℝ := fun i => 1 + h * (l i + e)
    let α : Fin (finrank ℂ E) → ℝ := fun i => (l i + e) / d i
    let R' := diagOp u α - P m
    have hR' : R'.IsSymmetric := (diagOp_symm u α).sub (hs m)
    obtain ⟨S, hS, hb⟩ := ih R' hR'
    have := hS.1
    let N := negSpace u d
    let G := diagOp u fun i => (d i)⁻¹
    let Φ : (S × N) →ₗ[ℂ] (ℕ → E) := LinearMap.pi fun j =>
      if j = m + 1 then (G ∘ₗ LinearMap.proj m ∘ₗ S.subtype).coprod N.subtype
      else (LinearMap.proj j ∘ₗ S.subtype) ∘ₗ LinearMap.fst ℂ S N
    have hlast (x : S × N) : Φ x (m + 1) = G ((x.1 : ℕ → E) m) + (x.2 : E) := by
      simp [Φ]
    have hrest (x : S × N) (j : ℕ) (hj : j ≤ m) : Φ x j = (x.1 : ℕ → E) j := by
      simp [Φ, show j ≠ m + 1 by omega]
    have hRd : R = diagOp u l := u.toBasis.ext fun i => by
      rw [u.coe_toBasis, diagOp_basis]
      exact hR.apply_eigenvectorBasis rfl i
    have hval (x : S × N) : pathEnergy h P (m + 1) (Φ x) +
        (⟪Φ x (m + 1), R (Φ x (m + 1))⟫_ℂ).re + e * ‖Φ x (m + 1)‖^2 =
        (pathEnergy h P m (x.1 : ℕ → E) + (⟪(x.1 : ℕ → E) m, R' ((x.1 : ℕ → E) m)⟫_ℂ).re) +
          h⁻¹ * ∑ i, d i * ‖⟪u i, (x.2 : E)⟫_ℂ‖^2 := by
      have hp : pathEnergy h P m (Φ x) = pathEnergy h P m (x.1 : ℕ → E) := by
        refine sum_congr rfl fun j hj => ?_
        have hj' := mem_range.mp hj
        rw [hrest x j (by omega), hrest x (j + 1) (by omega)]
      have hsum : h⁻¹ * ‖Φ x (m + 1) - (x.1 : ℕ → E) m‖^2 +
          (⟪Φ x (m + 1), R (Φ x (m + 1))⟫_ℂ).re + e * ‖Φ x (m + 1)‖^2 =
          (⟪(x.1 : ℕ → E) m, diagOp u α ((x.1 : ℕ → E) m)⟫_ℂ).re +
          h⁻¹ * ∑ i, d i * ‖⟪u i, (x.2 : E)⟫_ℂ‖^2 := by
        rw [hRd, diagOp_form, diagOp_form, ← u.sum_sq_norm_inner_right (Φ x (m+1) - _),
          ← u.sum_sq_norm_inner_right (Φ x (m+1)), mul_sum, mul_sum, mul_sum,
          ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
        refine sum_congr rfl fun i _ => ?_
        have hsq := square hh.ne' (he i) ⟪u i, (x.1 : ℕ → E) m⟫_ℂ ⟪u i, (x.2 : E)⟫_ℂ
        have hG : ⟪u i, G ((x.1 : ℕ → E) m)⟫_ℂ =
          (((1 + h * (l i + e))⁻¹ : ℝ) : ℂ) * ⟪u i, (x.1 : ℕ → E) m⟫_ℂ := diagOp_inner u _ i _
        rw [hlast, inner_sub_right, inner_add_right, hG]
        change _ = (l i + e) / (1 + h * (l i + e)) * _ + h⁻¹ * ((1 + h * (l i + e)) * _)
        rw [← hsq]
        ring
      unfold pathEnergy at hp ⊢
      rw [sum_range_succ, hp, hrest x m le_rfl]
      simp only [R', LinearMap.sub_apply, inner_sub_right, Complex.sub_re]
      linarith
    have hneg (x : S × N) (hx : x ≠ 0) : pathEnergy h P (m + 1) (Φ x) +
        (⟪Φ x (m + 1), R (Φ x (m + 1))⟫_ℂ).re < 0 := by
      have h2 : 0 ≤ e * ‖Φ x (m + 1)‖^2 := by positivity
      have h3 : pathEnergy h P m (x.1 : ℕ → E) +
          (⟪(x.1 : ℕ → E) m, R' ((x.1 : ℕ → E) m)⟫_ℂ).re ≤ 0 := by
        by_cases hc : (x.1 : ℕ → E) = 0
        · simp [hc, pathEnergy]
        · exact (hS.2 _ x.1.2 hc).le
      have h4 : ∑ i, d i * ‖⟪u i, (x.2 : E)⟫_ℂ‖^2 ≤ 0 := by
        by_cases hc : (x.2 : E) = 0
        · simp [hc]
        · exact (negSpace_neg u d x.2.2 hc).le
      have hi : 0 < h⁻¹ := inv_pos.mpr hh
      have h5 : h⁻¹ * ∑ i, d i * ‖⟪u i, (x.2 : E)⟫_ℂ‖^2 ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hi.le h4
      have hv := hval x
      by_cases hc : (x.1 : ℕ → E) = 0
      · have hc2 : (x.2 : E) ≠ 0 := by
          intro h0
          exact hx (Prod.ext (Subtype.ext hc) (Subtype.ext h0))
        have := mul_neg_of_pos_of_neg hi (negSpace_neg u d x.2.2 hc2)
        linarith
      · have := hS.2 _ x.1.2 hc
        linarith
    have hinj : Function.Injective Φ := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro x hx
      by_contra h0
      have := hneg x h0
      rw [hx] at this
      simp [pathEnergy] at this
    refine ⟨LinearMap.range Φ, ⟨inferInstance, ?_⟩, ?_⟩
    · rintro _ ⟨x, rfl⟩ h0
      exact hneg x fun h => h0 (by simp [h])
    · rw [LinearMap.finrank_range_of_inj hinj, finrank_prod, Nat.cast_add, negSpace_finrank,
        sum_range_succ]
      have hk := angle_klein hR' u α (P m) fun i => by
        simp [R', diagOp_basis]
      have hstep : ∑ i, (Real.arctan (α i) - (⟪u i, P m (u i)⟫_ℂ).re / (1 + α i^2) +
          ‖P m (u i)‖^2) + reTrace (P m) ≤
          π * (∑ i, if d i < 0 then (1:ℝ) else 0) + angle hR + (11 + B^2) * h^2 * finrank ℂ E := by
        have hc : (11 + B^2) * h^2 * (finrank ℂ E : ℝ) = ∑ _i : Fin (finrank ℂ E), (11 + B^2) * h^2 := by
          simp [mul_comm]
        rw [reTrace_eq (P m) u, hc, angle, mul_sum, ← sum_add_distrib, ← sum_add_distrib,
          ← sum_add_distrib]
        refine sum_le_sum fun i _ => ?_
        have ha := free_step hh h1 (he i)
        have ht := arctan_taylor (l i) (l i + e)
        have hp := hu m (u i)
        have hq := hn m (u i)
        rw [u.norm_eq_one] at hp hq
        have hq2 : ‖P m (u i)‖^2 ≤ B^2 * h^2 := by nlinarith [norm_nonneg (P m (u i))]
        have hh2 : h^2 ≤ 1 := by nlinarith
        have ht2 : (l i + e - l i) / (1 + l i^2) + (l i + e - l i)^2 ≤ 2 * h^2 := by
          have : (l i + e - l i) / (1 + l i^2) ≤ e := by
            rw [div_le_iff₀ (by positivity)]
            nlinarith [mul_nonneg he0 (sq_nonneg (l i))]
          nlinarith
        have hr : (⟪u i, P m (u i)⟫_ℂ).re - (⟪u i, P m (u i)⟫_ℂ).re / (1 + α i^2) ≤
            h * (α i^2 / (1 + α i^2)) := by
          have hpos : 0 < 1 + α i^2 := by positivity
          have : (⟪u i, P m (u i)⟫_ℂ).re - (⟪u i, P m (u i)⟫_ℂ).re / (1 + α i^2) =
              (⟪u i, P m (u i)⟫_ℂ).re * (α i^2 / (1 + α i^2)) := by
            field_simp
            ring
          rw [this]
          refine mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        change Real.arctan (α i) ≤ (if d i < 0 then π else 0) + Real.arctan (l i + e) -
          h * (α i^2 / (1 + α i^2)) + 9 * h^2 at ha
        have hite : (if d i < 0 then π else 0) = π * (if d i < 0 then (1:ℝ) else 0) := by
          split_ifs <;> simp
        rw [hite] at ha
        change _ ≤ π * _ + Real.arctan (l i) + _
        linarith
      push_cast
      linarith

/-- **Index of the discrete path energy.** -/
theorem path_index (hh : 0 < h) (h1 : h ≤ 1) (hs : ∀ j, (P j).IsSymmetric)
    (hu : ∀ j v, (⟪v, P j v⟫_ℂ).re ≤ h * ‖v‖^2) (hn : ∀ j v, ‖P j v‖ ≤ B * h * ‖v‖) (m : ℕ) :
    ∃ S : Submodule ℂ (ℕ → E), Negative (pathEnergy h P m) S ∧
      ∑ j ∈ range m, reTrace (P j) ≤ π * (finrank ℂ S + finrank ℂ E) +
        (11 + B^2) * h^2 * finrank ℂ E * m := by
  obtain ⟨S, hS, hb⟩ := riccati hh h1 hs hu hn m 0 LinearMap.IsSymmetric.zero
  refine ⟨S, ⟨hS.1, fun v hv h0 => by simpa using hS.2 v hv h0⟩, hb.trans ?_⟩
  have := angle_le (LinearMap.IsSymmetric.zero (𝕜 := ℂ) (E := E))
  linarith

end TruthMines.NeumannSlicing
