module

public import TruthMines.Results.NeumannSlicing.Cell
public import TruthMines.Results.NeumannSlicing.Riccati

/-!
# The count for a fixed set of transverse frequencies

If the energy form has no negative subspace of dimension above `k`, then neither has it on
`J` copies of the domain above `J k`. The index of the discrete path energy bounds this
from below. The dimension of the coefficient space enters once and not `J` times, so it
disappears for many copies, and the mesh error disappears for a fine mesh.
-/

open MeasureTheory Finset ComplexConjugate Module
open scoped Real InnerProductSpace

@[expose] public noncomputable section
namespace TruthMines.Results.NeumannSlicing

open NeumannCount

variable {n : ℕ} {ι : Type*} [Fintype ι] {Ω : Set (Space (n+1))}

namespace Mesh

variable {M : Mesh} {N : ℝ} {m : ℕ} {q : ι → Fin n → ℝ}

theorem piece_memLp (hΩ : M.Covers N m Ω) (j : ℕ) {f : Space (n+1) → ℂ}
    (hf : Continuous f) : MemLp f 2 (volume.restrict (Ω ∩ M.cell n j)) := by
  rw [memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable]
  exact piece_integrable hΩ j (by fun_prop)

private lemma cell_disjoint : Pairwise fun i j => Disjoint (Ω ∩ M.cell n i) (Ω ∩ M.cell n j) := by
  intro i j hij
  wlog h : i < j generalizing i j
  · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp h) hij.symm)).symm
  refine Set.disjoint_left.mpr fun x hi hj => ?_
  have h1 : ((i:ℝ) + 1) * M.step ≤ j * M.step :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast h) M.step_pos.le
  linarith [hi.2.2, hj.2.1]

private lemma cell_union (hΩ : M.Covers N m Ω) :
    ⋃ j ∈ range m, Ω ∩ M.cell n j = Ω := by
  ext x
  simp only [Set.mem_iUnion, mem_range, exists_prop, Set.mem_inter_iff]
  refine ⟨fun ⟨_, _, h, _⟩ => h, fun hx => ?_⟩
  obtain ⟨⟨h0, h1⟩, -⟩ := hΩ x hx
  have hs := M.step_pos
  let y := (x 0 - M.origin) / M.step
  have hy0 : 0 < y := div_pos (by linarith) hs
  have hy : x 0 = M.origin + y * M.step := by
    simp only [y]
    rw [div_mul_cancel₀ _ hs.ne']
    ring
  have hym : y ≤ m := by
    rw [div_le_iff₀ hs]
    linarith
  have hc0 : 0 < ⌈y⌉₊ := Nat.ceil_pos.mpr hy0
  have hcm : ⌈y⌉₊ ≤ m := Nat.ceil_le.mpr hym
  have hcast : ((⌈y⌉₊ - 1 : ℕ) : ℝ) = ⌈y⌉₊ - 1 := by
    rw [Nat.cast_sub hc0, Nat.cast_one]
  refine ⟨⌈y⌉₊ - 1, by omega, hx, ?_, ?_⟩
  · rw [hy, hcast]
    have := Nat.ceil_lt_add_one hy0.le
    have h : ((⌈y⌉₊:ℝ) - 1) * M.step < y * M.step := mul_lt_mul_of_pos_right (by linarith) hs
    linarith
  · rw [hy, hcast]
    have := Nat.le_ceil y
    have h : y * M.step ≤ ((⌈y⌉₊:ℝ) - 1 + 1) * M.step :=
      mul_le_mul_of_nonneg_right (by linarith) hs.le
    linarith

theorem integral_pieces (hm : MeasurableSet Ω) (hΩ : M.Covers N m Ω) {f : Space (n+1) → ℝ}
    (hf : Continuous f) :
    ∫ x in Ω, f x = ∑ j ∈ range m, ∫ x in Ω ∩ M.cell n j, f x := by
  rw [← integral_biUnion_finset _ (fun j _ => hm.inter (M.cell_measurable j))
    (fun i _ j _ h => cell_disjoint h) (fun j _ => piece_integrable hΩ j hf), cell_union hΩ]

theorem volume_pieces (hm : MeasurableSet Ω) (hΩ : M.Covers N m Ω) :
    volume.real Ω = ∑ j ∈ range m, volume.real (Ω ∩ M.cell n j) := by
  have h := integral_pieces hm hΩ (f := fun _ => 1) continuous_const
  simpa using h

theorem domain_integrable (hΩ : M.Covers N m Ω) {f : Space (n+1) → ℝ}
    (hf : Continuous f) : IntegrableOn f Ω := by
  rw [← cell_union hΩ, integrableOn_finset_iUnion]
  exact fun j _ => piece_integrable hΩ j hf

theorem domain_memLp (hΩ : M.Covers N m Ω) {f : Space (n+1) → ℂ}
    (hf : Continuous f) : MemLp f 2 (volume.restrict Ω) := by
  rw [memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable]
  exact domain_integrable hΩ (by fun_prop)

/-- Trial functions with differentiated coefficients. -/
def trialDiff (M : Mesh) (q : ι → Fin n → ℝ) (m : ℕ) (i : Fin n) :
    (ℕ → EuclideanSpace ℂ ι) →ₗ[ℂ] (Space (n+1) → ℂ) :=
  M.trial q m ∘ₗ (diffCoef q i).compLeft ℕ

/-- Dirichlet form minus mass, on paths. -/
def form (hΩ : M.Covers N m Ω) (q : ι → Fin n → ℝ) :
    (ℕ → EuclideanSpace ℂ ι) →ₗ⋆[ℂ] (ℕ → EuclideanSpace ℂ ι) →ₗ[ℂ] ℂ :=
  gram (μ := volume.restrict Ω) (M.trialSlope q m)
      (fun a => domain_memLp hΩ (M.trialSlope_cont q m a)) +
    (∑ i, gram (μ := volume.restrict Ω) (M.trialDiff q m i)
      (fun _ => domain_memLp hΩ (M.trial_smooth q m _).continuous)) -
    gram (μ := volume.restrict Ω) (M.trial q m)
      (fun a => domain_memLp hΩ (M.trial_smooth q m a).continuous)

theorem form_conj (hΩ : M.Covers N m Ω)
    (a b : ℕ → EuclideanSpace ℂ ι) : conj (form hΩ q a b) = form hΩ q b a := by
  simp only [form, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.sum_apply, map_sub,
    map_add, map_sum, gram_conj]

theorem form_self (hΩ : M.Covers N m Ω) (a : ℕ → EuclideanSpace ℂ ι) :
    (form hΩ q a a).re = (∫ x in Ω, ‖M.trialSlope q m a x‖^2) +
      (∑ i, ∫ x in Ω, ‖M.trial q m (fun l => diffCoef q i (a l)) x‖^2) -
      ∫ x in Ω, ‖M.trial q m a x‖^2 := by
  simp only [form, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.sum_apply,
    Complex.sub_re, Complex.add_re, Complex.re_sum, gram_self]
  rfl

/-- Transverse potential of a piece of the domain. -/
def potential (hΩ : M.Covers N m Ω) (q : ι → Fin n → ℝ) (j : ℕ) :
    EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι :=
  gramOp (μ := volume.restrict (Ω ∩ M.cell n j)) (field q)
      (fun z => piece_memLp hΩ j (field_cont q z)) -
    ∑ i, gramOp (μ := volume.restrict (Ω ∩ M.cell n j)) (field q ∘ₗ diffCoef q i)
      (fun _ => piece_memLp hΩ j (field_cont q _))

theorem potential_symm (hΩ : M.Covers N m Ω) (j : ℕ) : (potential hΩ q j).IsSymmetric := by
  refine (gramOp_symm _ _).sub ?_
  intro x y
  simp only [LinearMap.sum_apply, sum_inner, inner_sum]
  exact sum_congr rfl fun i _ => gramOp_symm _ _ x y

theorem potential_form (hΩ : M.Covers N m Ω) (j : ℕ) (z : EuclideanSpace ℂ ι) :
    (⟪z, potential hΩ q j z⟫_ℂ).re = (∫ x in Ω ∩ M.cell n j, ‖field q z x‖^2) -
      ∑ i, ∫ x in Ω ∩ M.cell n j, ‖field q (diffCoef q i z) x‖^2 := by
  simp only [potential, LinearMap.sub_apply, LinearMap.sum_apply, inner_sub_right, inner_sum,
    gramOp_inner, Complex.sub_re, Complex.re_sum, gram_self]
  rfl

theorem potential_trace (hΩ : M.Covers N m Ω) (j : ℕ) :
    reTrace (potential hΩ q j) =
      volume.real (Ω ∩ M.cell n j) * ∑ c, (1 - ∑ i, q c i ^ 2) := by
  classical
  rw [reTrace_eq _ (EuclideanSpace.basisFun ι ℂ), mul_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [EuclideanSpace.basisFun_apply, potential_form]
  have h1 (x : Space (n+1)) : ‖field q (EuclideanSpace.single c (1:ℂ)) x‖^2 = 1 := by
    rw [field_apply, sum_eq_single c]
    · simp [mode_norm]
    · intro d _ hd
      simp [hd]
    · simp
  have h2 (i : Fin n) (x : Space (n+1)) :
      ‖field q (diffCoef q i (EuclideanSpace.single c (1:ℂ))) x‖^2 = q c i ^ 2 := by
    rw [field_apply, sum_eq_single c]
    · rw [diffCoef_apply]
      simp [mode_norm]
    · intro d _ hd
      rw [diffCoef_apply]
      simp [hd]
    · simp
  simp_rw [h1, h2]
  simp only [setIntegral_const, smul_eq_mul, mul_one]
  rw [← mul_sum]
  ring

/-- Reciprocal of the kinetic coefficient after all errors. -/
def height (M : Mesh) : ℝ := (M.step⁻¹ + 4)⁻¹

/-- Shift which absorbs the errors of a cell. -/
def shift (M : Mesh) : ℝ := 2 * M.step^2 + (M.step - M.height)

theorem height_eq : M.height = M.step / (1 + 4 * M.step) := by
  have := M.step_pos
  unfold height
  field_simp

theorem height_pos : 0 < M.height := by
  have := M.step_pos
  unfold height
  positivity

theorem height_le : M.height ≤ M.step := by
  have := M.step_pos
  rw [height_eq, div_le_iff₀ (by positivity)]
  nlinarith

theorem shift_nonneg : 0 ≤ M.shift := by
  have := M.height_le
  have := sq_nonneg M.step
  unfold shift
  linarith

theorem shift_le : M.shift ≤ 6 * M.step^2 := by
  have := M.step_pos
  have h : M.step - M.height ≤ 4 * M.step^2 := by
    rw [height_eq, sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
    nlinarith [pow_pos this 3]
  unfold shift
  linarith

/-- Normalised potential of a cell, lowered by the shift. -/
def cellOp (hΩ : M.Covers N m Ω) (q : ι → Fin n → ℝ) (j : ℕ) :
    EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι :=
  ((((2 * π * N)^n)⁻¹ : ℝ) : ℂ) • potential hΩ q j - ((M.shift : ℝ) : ℂ) • LinearMap.id

private lemma real_smul_symm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {T : E →ₗ[ℂ] E} (hT : T.IsSymmetric) (c : ℝ) : ((c : ℂ) • T).IsSymmetric := by
  intro x y
  simp only [LinearMap.smul_apply, inner_smul_left, inner_smul_right, Complex.conj_ofReal, hT x y]

theorem cellOp_symm (hΩ : M.Covers N m Ω) (j : ℕ) : (cellOp hΩ q j).IsSymmetric :=
  (real_smul_symm (potential_symm hΩ j) _).sub (real_smul_symm LinearMap.IsSymmetric.id _)

theorem cellOp_form (hΩ : M.Covers N m Ω) (j : ℕ) (z : EuclideanSpace ℂ ι) :
    (⟪z, cellOp hΩ q j z⟫_ℂ).re =
      ((2 * π * N)^n)⁻¹ * (⟪z, potential hΩ q j z⟫_ℂ).re - M.shift * ‖z‖^2 := by
  simp only [cellOp, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    inner_sub_right, inner_smul_right, Complex.sub_re, Complex.re_ofReal_mul]
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ) z]
  rfl

theorem cellOp_trace (hΩ : M.Covers N m Ω) (j : ℕ) :
    reTrace (cellOp hΩ q j) = ((2 * π * N)^n)⁻¹ *
      (volume.real (Ω ∩ M.cell n j) * ∑ c, (1 - ∑ i, q c i ^ 2)) -
        M.shift * Fintype.card ι := by
  rw [← potential_trace hΩ j]
  simp only [cellOp, reTrace, map_sub, map_smul, LinearMap.trace_id, smul_eq_mul,
    Complex.sub_re, Complex.re_ofReal_mul, finrank_euclideanSpace, Complex.natCast_re]

theorem cellOp_upper (hN : 0 < N) (hq : OnLattice N q) (hΩ : M.Covers N m Ω) (j : ℕ)
    (z : EuclideanSpace ℂ ι) : (⟪z, cellOp hΩ q j z⟫_ℂ).re ≤ M.height * ‖z‖^2 := by
  have hV : 0 < (2 * π * N)^n := by positivity
  rw [cellOp_form, potential_form]
  have h1 := piece_mass_le hN hq hΩ j z
  have h2 : 0 ≤ ∑ i, ∫ x in Ω ∩ M.cell n j, ‖field q (diffCoef q i z) x‖^2 :=
    sum_nonneg fun i _ => integral_nonneg fun x => sq_nonneg _
  have h3 : ((2 * π * N)^n)⁻¹ * ((∫ x in Ω ∩ M.cell n j, ‖field q z x‖^2) -
      ∑ i, ∫ x in Ω ∩ M.cell n j, ‖field q (diffCoef q i z) x‖^2) ≤ M.step * ‖z‖^2 := by
    rw [inv_mul_le_iff₀ hV]
    linarith
  have h4 : 0 ≤ M.step^2 * ‖z‖^2 := by positivity
  unfold shift
  linarith

theorem cellOp_norm (hN : 0 < N) (hq : OnLattice N q) (hb : ∀ c, ∑ i, q c i ^ 2 ≤ 1)
    (hΩ : M.Covers N m Ω) (hs : M.step ≤ 1/12) (j : ℕ) (z : EuclideanSpace ℂ ι) :
    ‖cellOp hΩ q j z‖ ≤ 2 * M.height * ‖z‖ := by
  refine norm_le_of_form (cellOp_symm hΩ j) (fun v => ?_) z
  have hV : 0 < (2 * π * N)^n := by positivity
  have hp := M.step_pos
  have hh := M.height_pos
  have hu := cellOp_upper hN hq hΩ j v
  have hlow : -(2 * M.height * ‖v‖^2) ≤ (⟪v, cellOp hΩ q j v⟫_ℂ).re := by
    rw [cellOp_form, potential_form]
    have h1 := piece_grad_le hN hq hb hΩ j v
    have h2 : 0 ≤ ∫ x in Ω ∩ M.cell n j, ‖field q v x‖^2 :=
      integral_nonneg fun x => sq_nonneg _
    have h3 : -(M.step * ‖v‖^2) ≤ ((2 * π * N)^n)⁻¹ *
        ((∫ x in Ω ∩ M.cell n j, ‖field q v x‖^2) -
        ∑ i, ∫ x in Ω ∩ M.cell n j, ‖field q (diffCoef q i v) x‖^2) := by
      rw [le_inv_mul_iff₀ hV]
      linarith
    have h4 : M.step + M.shift ≤ 2 * M.height := by
      have h5 : 2 * M.height = 2 * M.step / (1 + 4 * M.step) := by rw [height_eq]; ring
      have h6 : M.step + 6 * M.step^2 ≤ 2 * M.step / (1 + 4 * M.step) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hs), pow_pos hp 2, pow_pos hp 3,
          mul_nonneg (pow_pos hp 2).le (sub_nonneg.mpr hs)]
      linarith [M.shift_le]
    have h7 := mul_le_mul_of_nonneg_right h4 (sq_nonneg ‖v‖)
    linarith
  refine abs_le.mpr ⟨hlow, hu.trans ?_⟩
  have : 0 ≤ M.height * ‖v‖^2 := by positivity
  linarith

/-- The energy form is dominated by a discrete path energy. -/
theorem form_le (hN : 0 < N) (hq : OnLattice N q) (hb : ∀ c, ∑ i, q c i ^ 2 ≤ 1)
    (hm : MeasurableSet Ω) (hΩ : M.Covers N m Ω)
    (hθ : ∫ t in (0:ℝ)..1, M.θ.slope t ^ 2 ≤ 1 + M.step) (hs : M.step ≤ 1/12)
    (a : ℕ → EuclideanSpace ℂ ι) :
    (form hΩ q a a).re ≤ (2 * π * N)^n * pathEnergy M.height (cellOp hΩ q) m a := by
  have hV : 0 < (2 * π * N)^n := by positivity
  have c1 := M.trialSlope_cont q m a
  have c2 := (M.trial_smooth q m a).continuous
  have c3 (i : Fin n) := (M.trial_smooth q m fun l => diffCoef q i (a l)).continuous
  rw [form_self, integral_pieces hm hΩ (by fun_prop), integral_pieces hm hΩ (by fun_prop)]
  have h3 : ∑ i, ∫ x in Ω, ‖M.trial q m (fun l => diffCoef q i (a l)) x‖^2 =
      ∑ j ∈ range m, ∑ i, ∫ x in Ω ∩ M.cell n j,
        ‖M.trial q m (fun l => diffCoef q i (a l)) x‖^2 := by
    rw [sum_comm]
    refine sum_congr rfl fun i _ => integral_pieces hm hΩ ?_
    have := c3 i
    fun_prop
  rw [h3, ← sum_add_distrib, ← sum_sub_distrib, pathEnergy, mul_sum]
  refine sum_le_sum fun j hj => ?_
  have hj' := mem_range.mp hj
  have e1 := slope_piece hN hq hΩ hθ hj' hm a
  have e2 := mass_piece hN hq hΩ hj' hm a
  have e3 := grad_piece hN hq hb hΩ hj' hm a
  rw [cellOp_form, mul_sub, mul_sub, ← mul_assoc _ (((2 * π * N)^n)⁻¹),
    mul_inv_cancel₀ hV.ne', one_mul, potential_form]
  have hh : M.height⁻¹ = M.step⁻¹ + 4 := by rw [height, inv_inv]
  rw [hh]
  have h5 : 0 ≤ (2 * π * N)^n * ((1 - M.step) * ‖a (j+1) - a j‖^2) :=
    mul_nonneg hV.le (mul_nonneg (by linarith) (sq_nonneg _))
  have h6 : 0 ≤ (2 * π * N)^n * ((M.step - M.height) * ‖a j‖^2) :=
    mul_nonneg hV.le (mul_nonneg (by linarith [M.height_le]) (sq_nonneg _))
  unfold shift
  linarith

end Mesh

private lemma sum_blocks (f : ℕ → ℝ) (m J : ℕ) :
    ∑ j ∈ range (J * m), f j = ∑ c ∈ range J, ∑ j ∈ range m, f (c * m + j) := by
  induction J with
  | zero => simp
  | succ J ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

open Mesh in
/-- Rates along a path which dominates the energy form, for `J` copies of the domain. -/
theorem copies_path {M : Mesh} {N : ℝ} {m k : ℕ} {q : ι → Fin n → ℝ} (hΩ : M.Covers N m Ω)
    (hk : ∀ S, Negative (fun a => (form hΩ q a a).re) S → finrank ℂ S ≤ k)
    {R : ℕ → EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι} {h B C : ℝ} (hh : 0 < h) (h1 : h ≤ 1)
    (A : Phase) {c : ℕ → ℝ} (hs : ∀ j, (R j).IsSymmetric) (hr : ∀ j, Rate A h (R j) (c j))
    (hn : ∀ j v, ‖R j v‖ ≤ B * h * ‖v‖) (hC : 0 < C)
    (hle : ∀ a, (form hΩ q a a).re ≤ C * pathEnergy h R m a) (J : ℕ) :
    J * ∑ j ∈ range m, c j ≤ 2 * A.c * (J * k + Fintype.card ι) +
      (1 + 2 * A.K + A.K * B^2) * h^2 * Fintype.card ι * (J * m) := by
  let P : ℕ → EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι := fun j => R (j % m)
  obtain ⟨S, hS, hb'⟩ := path_index (P := P) (c := fun j => c (j % m)) A hh h1 (fun j => hs _)
    (fun j => hr _)
    (fun j v => hn _ v) (J * m)
  let σ : ℕ → (ℕ → EuclideanSpace ℂ ι) →ₗ[ℂ] (ℕ → EuclideanSpace ℂ ι) := fun c =>
    LinearMap.funLeft ℂ _ fun j => c * m + j
  have hmod (c j : ℕ) (hj : j ∈ range m) : (c * m + j) % m = j := by
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (mem_range.mp hj)]
  have hneg : Negative (fun a => ∑ c ∈ range J, (form hΩ q (σ c a) (σ c a)).re) S := by
    refine ⟨hS.1, fun a ha h0 => ?_⟩
    have h1 := hS.2 a ha h0
    have h2 : ∑ c ∈ range J, (form hΩ q (σ c a) (σ c a)).re ≤
        C * pathEnergy h P (J * m) a := by
      rw [pathEnergy, sum_blocks, mul_sum]
      refine sum_le_sum fun c _ => (hle _).trans (le_of_eq ?_)
      congr 1
      refine sum_congr rfl fun j hj => ?_
      simp only [P, hmod c j hj]
      rfl
    exact h2.trans_lt (mul_neg_of_pos_of_neg hC h1)
  have hdim := copies_index (form hΩ q) (form_conj hΩ) hk σ hneg
  have hdim' : (finrank ℂ S : ℝ) ≤ J * k := by exact_mod_cast hdim
  have htr : ∑ j ∈ range (J * m), c (j % m) = J * ∑ j ∈ range m, c j := by
    rw [sum_blocks]
    have h1 (b : ℕ) : ∑ j ∈ range m, c ((b * m + j) % m) = ∑ j ∈ range m, c j :=
      sum_congr rfl fun j hj => by rw [hmod b j hj]
    simp_rw [h1]
    rw [sum_const, card_range, nsmul_eq_mul]
  rw [htr, finrank_euclideanSpace] at hb'
  have e4 : 2 * A.c * (finrank ℂ S + Fintype.card ι) ≤ 2 * A.c * (J * k + Fintype.card ι) := by
    have := A.c_nonneg
    gcongr
  push_cast at hb'
  linarith

open Mesh in
theorem cellOp_trace_sum {M : Mesh} {N : ℝ} {m : ℕ} {q : ι → Fin n → ℝ}
    (hm : MeasurableSet Ω) (hΩ : M.Covers N m Ω) :
    ∑ j ∈ range m, reTrace (cellOp hΩ q j) =
      ((2 * π * N)^n)⁻¹ * (volume.real Ω * ∑ c, (1 - ∑ i, q c i ^ 2)) -
        m * (M.shift * Fintype.card ι) := by
  rw [volume_pieces hm hΩ, sum_mul, mul_sum]
  have h2 : (m : ℝ) * (M.shift * Fintype.card ι) =
      ∑ _j ∈ range m, M.shift * Fintype.card ι := by simp
  rw [h2, ← sum_sub_distrib]
  exact sum_congr rfl fun j _ => cellOp_trace hΩ j

open Mesh in
/-- One mesh and `J` copies. -/
theorem copies_level {M : Mesh} {N : ℝ} {m k : ℕ} {q : ι → Fin n → ℝ} (hN : 0 < N)
    (hq : OnLattice N q) (hb : ∀ c, ∑ i, q c i ^ 2 ≤ 1)
    (hm : MeasurableSet Ω) (hΩ : M.Covers N m Ω)
    (hθ : ∫ t in (0:ℝ)..1, M.θ.slope t ^ 2 ≤ 1 + M.step) (hs : M.step ≤ 1/12)
    (hk : ∀ S, Negative (fun a => (form hΩ q a a).re) S → finrank ℂ S ≤ k) (J : ℕ) :
    J * (((2 * π * N)^n)⁻¹ * (volume.real Ω * ∑ c, (1 - ∑ i, q c i ^ 2))) ≤
      π * (J * k + Fintype.card ι) + 13 * M.step^2 * Fintype.card ι * (J * m) := by
  have h := copies_path hΩ hk (B := 2) M.height_pos (by linarith [M.height_le]) arctanPhase
    (cellOp_symm hΩ) (fun j => trace_rate (cellOp_upper hN hq hΩ j))
    (cellOp_norm hN hq hb hΩ hs)
    (show 0 < (2 * π * N)^n by positivity) (form_le hN hq hb hm hΩ hθ hs) J
  rw [cellOp_trace_sum hm hΩ] at h
  change _ ≤ 2 * (π / 2) * _ + (1 + 2 * 1 + 1 * 2^2) * _ * _ * _ at h
  have hr : (0:ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have e1 : M.height^2 ≤ M.step^2 := pow_le_pow_left₀ M.height_pos.le M.height_le 2
  have e2 : (1 + 2 * 1 + 1 * 2^2) * M.height^2 * Fintype.card ι * (J * m) ≤
      7 * M.step^2 * Fintype.card ι * (J * m) := by
    have := mul_le_mul_of_nonneg_right e1 (show 0 ≤ (Fintype.card ι : ℝ) * (J * m) by positivity)
    linarith
  have e3 : M.shift * Fintype.card ι * (J * m) ≤
      6 * M.step^2 * Fintype.card ι * (J * m) := by
    have := M.shift_le
    gcongr
  linarith

end TruthMines.Results.NeumannSlicing
