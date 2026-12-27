module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTriangleContrast

/-!
# Two balanced seam replacements

All unchanged factors go into the base measure. Each gate replaces its
current factor by the mean of the two allowed ones. Separate positive
rescalings of the gates leave the relative covariance unchanged. The
four masses can come from slabs of unequal lengths.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.BalancedSeam

open _root_.MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {L R L' R' : X → ℝ} {a b c d : ℝ}

/-- The two equalities between diagonal and off-diagonal masses
arise by interchanging sheets in the common part of the two slabs. -/
structure Four (μ : Measure X) (L R L' R' : X → ℝ) (a b : ℝ) : Prop where
  left : ∀ᵐ x ∂μ, 0 < L x
  right : ∀ᵐ x ∂μ, 0 < R x
  otherLeft : ∀ᵐ x ∂μ, 0 < L' x
  otherRight : ∀ᵐ x ∂μ, 0 < R' x
  pos : 0 < a
  pos' : 0 < b
  same : (∫ x, L x * R x ∂μ) = a
  both : (∫ x, L' x * R' x ∂μ) = a
  one : (∫ x, L' x * R x ∂μ) = b
  two : (∫ x, L x * R' x ∂μ) = b

/-- Gate from F to the arithmetic mean of F and G. -/
def gate (F G : X → ℝ) (c : ℝ) (x : X) : ℝ :=
  c * (F x + G x) / (2 * F x)

/-- Relative covariance in the probability tilted by the product L R. -/
def relative (μ : Measure X) (L R F G : X → ℝ) : ℝ :=
  ((∫ x, L x * R x * (F x * G x) ∂μ) * (∫ x, L x * R x ∂μ)) /
    ((∫ x, L x * R x * F x ∂μ) * (∫ x, L x * R x * G x ∂μ)) - 1

omit [MeasurableSpace X] in
theorem gate_bounds {x : X} (hl : 0 < L x) (hl' : 0 < L' x)
    (hc : 0 < c) (hb : c * (L x + L' x) ≤ 2 * L x) :
    0 < gate L L' c x ∧ gate L L' c x ≤ 1 :=
  ⟨div_pos (mul_pos hc (add_pos hl hl')) (by positivity),
    (div_le_one (by positivity : 0 < 2 * L x)).mpr hb⟩

omit [MeasurableSpace X] in
theorem bounded_gate [TopologicalSpace X] [CompactSpace X]
    (hl : Continuous L) (hl' : Continuous L')
    (hp : ∀ x, 0 < L x) (hp' : ∀ x, 0 < L' x) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, 0 < gate L L' c x ∧ gate L L' c x ≤ 1 := by
  have hc : Continuous (fun x => (L x + L' x) / (2 * L x)) :=
    (hl.add hl').div (continuous_const.mul hl) (fun x => (mul_pos (by norm_num) (hp x)).ne')
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  have hd : 0 < max 1 M := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨(max 1 M)⁻¹, inv_pos.mpr hd, fun x => gate_bounds (hp x) (hp' x) (inv_pos.mpr hd) ?_⟩
  have h := (le_abs_self ((L x + L' x) / (2 * L x))).trans ((hM x (Set.mem_univ x)).trans (le_max_right 1 M))
  rw [inv_mul_le_iff₀ hd]
  exact (div_le_iff₀ (mul_pos (by norm_num : (0:ℝ) < 2) (hp x))).mp h

namespace Four

theorem reverse (h : Four μ L R L' R' a b) : Four μ L R' L' R b a :=
  ⟨h.left, h.otherRight, h.otherLeft, h.right, h.pos', h.pos, h.two, h.one, h.both, h.same⟩

private theorem finite_mass {f : X → ℝ} (hp : 0 < a) (h : (∫ x, f x ∂μ) = a) :
    Integrable f μ := by
  by_contra hn
  exact hp.ne' (h.symm.trans (integral_undef hn))

theorem masses (h : Four μ L R L' R' a b) (c d : ℝ) :
    (∫ x, L x * R x * gate L L' c x ∂μ) = c / 2 * (a+b) ∧
    (∫ x, L x * R x * gate R R' d x ∂μ) = d / 2 * (a+b) ∧
    (∫ x, L x * R x * (gate L L' c x * gate R R' d x) ∂μ) = c*d/4 * ((a+b)+(b+a)) := by
  have i₀ := finite_mass h.pos h.same
  have i₁ := finite_mass h.pos' h.one
  have i₂ := finite_mass h.pos' h.two
  have i₃ := finite_mass h.pos h.both
  refine ⟨?_, ?_, ?_⟩
  · rw [← h.same, ← h.one, ← integral_add i₀ i₁, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [h.left] with x hx
    dsimp only [gate]
    field_simp
  · rw [← h.same, ← h.two, ← integral_add i₀ i₂, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [h.right] with x hx
    dsimp only [gate]
    field_simp
  · conv =>
      rhs
      rw [show (a+b)+(b+a) =
        ((∫ x, L x * R x ∂μ) + (∫ x, L' x * R x ∂μ)) +
        ((∫ x, L x * R' x ∂μ) + (∫ x, L' x * R' x ∂μ)) by
          rw [h.same, h.one, h.two, h.both]]
    rw [← integral_add i₀ i₁, ← integral_add i₂ i₃,
      ← integral_add (show Integrable (fun x => L x * R x + L' x * R x) μ from i₀.add i₁)
        (show Integrable (fun x => L x * R' x + L' x * R' x) μ from i₂.add i₃),
      ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [h.left, h.right] with x hx hy
    dsimp only [gate]
    field_simp
    ring

theorem identity (h : Four μ L R L' R' a b) (hc : 0 < c) (hd : 0 < d) :
    relative μ L R (gate L L' c) (gate R R' d) = (a-b)/(a+b) := by
  obtain ⟨h₁, h₂, h₃⟩ := h.masses c d
  have hp := add_pos h.pos h.pos'
  rw [relative, h₁, h₂, h₃, h.same]
  field_simp
  ring

theorem opposite (h : Four μ L R L' R' a b) (hc : 0 < c) (hd : 0 < d) :
    relative μ L R' (gate L L' c) (gate R' R d) =
      -relative μ L R (gate L L' c) (gate R R' d) := by
  rw [h.identity hc hd, h.reverse.identity hc hd, add_comm b a, ← neg_div, neg_sub]

end Four

end TruthMines.Core.MeasureTheory.GaugeTheory.BalancedSeam
