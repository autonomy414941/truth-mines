module

public import TruthMines.Results.SpherePackingArc.Cells

/-!
# A periodic arc bound or a strictly larger one-sided gap

There is no restriction on the number of translates per period. The second
alternative produces actual positive measures. Along a sequence with gap
tending to 2/π, that alternative is excluded in large dimensions by the
external Peng–Wu one-sided gap theorem, as explained in the README.
-/

public section
noncomputable section
open Real Filter Topology
namespace SpherePackingArc

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] {d : ℕ}

private lemma average_identity (P : Indices d →+ E) (X : ι → E) (z : ℂ) (k : ℕ) :
    boxAverage k (cellSum P X (complexGauss z)) - (Fintype.card ι : ℂ) =
      ((cube d k).card : ℝ)⁻¹ •
      (theta (copies P X k) z - (Fintype.card (↥(cube d k) × ι) : ℂ)) := by
  rw [cell_average, smul_sub, Fintype.card_prod, Fintype.card_coe, Nat.cast_mul]
  have hc : ((cube d k).card : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by rw [card_cube]; positivity)
  simp only [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast, inv_mul_cancel_left₀ hc]
  rfl

omit [Fintype ι] in
private lemma copies_separated (P : Indices d →+ E) (X : ι → E) {m : ℕ} {q : ℝ}
    (hsep : ∀ a b, a ≠ b → m * q ≤ π * ‖centers P X a - centers P X b‖ ^ 2) (k : ℕ) :
    ∀ i j, i ≠ j → m * q ≤ π * ‖copies P X k i - copies P X k j‖ ^ 2 := by
  intro i j hij
  exact hsep (i.1.val,i.2) (j.1.val,j.2) fun h =>
    hij (Prod.ext (Subtype.ext (congrArg (fun a : Indices d × ι => a.1) h))
      (congrArg (fun a : Indices d × ι => a.2) h))

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Uniform cancellation of the per-cell sum on the fixed open window, or
a positive normalized crossing pair with gap enlarged by a fixed factor.
The sum includes all cells, including the cell of the reference motif.
For a nonempty motif, separation of indexed centers forces the period map
to be injective. No basis conditioning or cap on the motif size is needed. -/
theorem periodic_arc_or_larger_gap (P : Indices d →+ E) (X : ι → E)
    {m : ℕ} (hm : 0 < m) (hd : Module.finrank ℝ E = 2*m) {q : ℝ} (hq : 0 < q)
    (hsep : ∀ a b, a ≠ b → m * q ≤ π * ‖centers P X a - centers P X b‖ ^ 2) :
    (∀ z ∈ window,
      Summable (cellSum P X (gauss z.re)) ∧
      Summable (cellSum P X (complexGauss z)) ∧
      z.re ^ m * ‖(∑' g, cellSum P X (complexGauss z) g) - (Fintype.card ι : ℂ)‖ ≤
        3 * Fintype.card ι * Real.exp (-(m : ℝ) * (saving/2))) ∨
    attainable m (Real.exp (saving/2) * q) := by
  refine or_iff_not_imp_right.mpr fun hgap z hz => ?_
  have hx : 0 < z.re := lt_trans (by norm_num) hz.1
  have hb (k : ℕ) : control (copies P X k) m ≤ Real.exp (saving/2) ^ m := by
    exact le_of_not_gt fun H => hgap (large_control_gap _ hm hd hq
      (Real.one_le_exp (half_pos saving_pos).le) (copies_separated P X hsep k) H)
  have hr := real_cell_summable P X hb hx
  have hnorm := hr.of_nonneg_of_le (fun g => norm_nonneg _) (cell_norm P X z)
  refine ⟨hr, hr.of_norm_bounded (cell_norm P X z), ?_⟩
  have hlim := boxAverage_tendsto hnorm
  refine le_of_tendsto
    (((hlim.sub_const (Fintype.card ι : ℂ)).norm).const_mul (z.re ^ m)) ?_
  refine Eventually.of_forall fun k => ?_
  have he := (arc_or_larger_gap _ hm hd hq (copies_separated P X hsep k)).resolve_right
    hgap z hz
  rw [average_identity, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (cube_pos d k)),
    mul_left_comm]
  apply (inv_mul_le_iff₀ (cube_pos d k)).mpr
  refine he.trans (le_of_eq ?_)
  rw [Fintype.card_prod, Fintype.card_coe, Nat.cast_mul]
  ring

end SpherePackingArc
