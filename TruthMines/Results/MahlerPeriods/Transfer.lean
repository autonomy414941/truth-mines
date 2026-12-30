module

public import TruthMines.Results.MahlerPeriods.Approximation
import TruthMines.Results.MahlerPeriods.RationalPencil
import TruthMines.Core.NumberTheory.Transcendence.Proofs.CurvePeriodSubspace
import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Projective.Integer

/-!
# Independence transfer for rational residue families

A dependence forces linear dimension growth over the field of
approximation coefficients, up to a fixed factor. We first choose the
number of multiplication steps, then the
ordinary degree and precision. This fixes the residue family. Only
now do we choose the multiplicity cutoff on their residue box so that
the extra dimensions cost at most a factor of two. This last choice
does not increase the height or the required precision.
-/

public section
noncomputable section

open TruthMines.Core.NumberTheory.Transcendence.ExponentialApproximation

open TruthMines.Core.NumberTheory.Arith

namespace TruthMines.MahlerPeriods

open Module Core.NumberTheory.Transcendence

variable [Sampling] {ι I : Type} [Fintype ι] [Fintype I] {x : ι → ℕ → ℚ}
    {B : Finset Radix} {y : I → ℂ}
    {d D : ℕ} {w H W A : ℝ} {R : ResidueFamily A}

variable {F : IntermediateField ℚ ℂ} {E : Type} [Field E] [Algebra E ℂ] {C : ℕ}

/-- The factor C allows rational dimensions to be measured on
approximants written over a fixed number field. -/
private def RankStep (F : IntermediateField ℚ ℂ) (E : Type) [Field E] [Algebra E ℂ]
    (C : ℕ) (y : I → ℂ) : Prop :=
  ∀ (w : ℝ) (U V : Submodule F (Sample w)) [Module.Finite F U] [Module.Finite F V],
    (∀ i, ∀ u ∈ U, y i • u ∈ V) →
    Module.Finite E (Submodule.span E (V : Set (Sample w))) ∧
    finrank E (Submodule.span E (V : Set (Sample w))) + C * finrank F U ≤ C * finrank F V

omit [Fintype I] in
private theorem lower_steps (hsub : ProductBound E) (hstep : RankStep F E C y)
    (hD : 0 < D) (hH : 0 < H)
    (hw : 3 * (D * H + A) ≤ w)
    (hb : ∀ n : ℕ, HeightBound (fun a : Box ι n => monomial x a) (n * H))
    (ha : ∀ i, Acts F x R W d 1 (fun _ => y i)) (r m : ℕ)
    (hW : w + ((Fintype.card ι * D + m * d : ℕ) : ℝ) * H ≤ W) :
    m * boxRank R x D r ≤ 2 * (C * finrank F
      (observed F R x w (Fintype.card ι * D + m * d) (r + m))) := by
  induction m with
  | zero => simp
  | succ m ih =>
    let k := Fintype.card ι * D + m * d
    rw [Nat.succ_mul, ← Nat.add_assoc] at hW
    have hh : w + k * H ≤ W := by
      exact (add_le_add_right
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_right k d)) hH.le) w).trans hW
    have hg := generators_growth (F := F) hb
    have hu := observed_finite hg R w k (r + m)
    have hv := observed_finite hg R w (k + d) (r + m + 1)
    obtain ⟨hf, hinc⟩ := hstep w (observed F R x w k (r + m))
      (observed F R x w (k + d) (r + m + 1)) (fun i => (ha i).sampled hg hh)
    have hlo := observed_lower (F := F) (R := R) hsub hH hD hw
      (show Fintype.card ι * D ≤ k + d by unfold k; omega)
      (show r ≤ r + m + 1 by omega) hb hf
    have hil : m * boxRank R x D r ≤ 2 * (C * finrank F (observed F R x w k (r + m))) := ih hh
    rw [Nat.succ_mul m, Nat.succ_mul m d, ← Nat.add_assoc]
    change m * boxRank R x D r + _ ≤
      2 * (C * finrank F (observed F R x w (k + d) (r + m + 1)))
    omega

omit [Fintype I] in
private theorem transfer (hsub : ProductBound E) (hstep : RankStep F E C y)
    (hx : ∀ i, LinearHeight (x i))
    (hA : 0 ≤ A)
    (ha : ∀ W, ∃ R : ResidueFamily A, ∀ i, Acts F x R W d 1 (fun _ => y i)) : False := by
  classical
  obtain ⟨H, hH, hb⟩ := height_monomials hx
  let M := Fintype.card ι + 1
  obtain ⟨J, hJ⟩ := exists_nat_ge (M * H + 3 * (H + A))
  let L := M + J
  let N := 4 * C * Fintype.card (Box ι L) + 1
  let D := N * d + 1
  let w := 3 * (D * H + A)
  let k := Fintype.card ι * D + N * d
  have hD : 0 < D := Nat.succ_pos _
  obtain ⟨R, hS⟩ := ha (w + k * H)
  obtain ⟨r, hr⟩ := boxRank_slow R x D N
  have hp := boxRank_pos R x D r
  have hl : N * boxRank R x D r ≤ 2 * (C * finrank F (observed F R x w k (r + N))) :=
    lower_steps hsub hstep hD hH le_rfl hb hS r N le_rfl
  have hk : k ≤ M * D := by
    unfold k M
    rw [Nat.succ_mul (Fintype.card ι) D]
    exact Nat.add_le_add_left (Nat.le_succ _) _
  have hj : k * H + w ≤ ((J * D : ℕ) : ℝ) := by
    have hkr : (k : ℝ) ≤ M * (D : ℝ) := by exact_mod_cast hk
    have hd : (1 : ℝ) ≤ D := by exact_mod_cast hD
    unfold w
    rw [Nat.cast_mul]
    nlinarith [mul_le_mul_of_nonneg_right hJ (Nat.cast_nonneg D),
      mul_le_mul_of_nonneg_right hkr hH.le, le_mul_of_one_le_right hA hd]
  have hb' : k + J * D ≤ L * D := by
    rw [show L = M + J from rfl, Nat.add_mul]
    exact Nat.add_le_add_right hk _
  have hu := observed_upper (R := R) (m := r + N) hD (generators_growth (F := F) hb)
    (J * D) L hj hb'
  have hle := hl.trans (Nat.mul_le_mul_left 2
    (Nat.mul_le_mul_left C (hu.trans (Nat.mul_le_mul_left _ hr))))
  rw [show 2 * (C * (Fintype.card (Box ι L) * (2 * boxRank R x D r))) =
    4 * C * Fintype.card (Box ι L) * boxRank R x D r by ring] at hle
  exact (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hp).not_ge hle

theorem digit_actions (hx : ∀ i, LinearHeight (x i))
    (ha : ∀ i, ShiftApprox F B x d (y i)) :
    ∃ (ι' : Type) (_ : Fintype ι') (z : ι' → ℕ → ℚ), (∀ i, LinearHeight (z i)) ∧
      ∀ W, ∃ R : ResidueFamily (∑ b ∈ B, b.cost), ∀ i, Acts F z R W d 1 (fun _ => y i) := by
  classical
  let z : ι ⊕ B → ℕ → ℚ := Sum.elim x (fun b => b.val.clock)
  have hz : ∀ i, LinearHeight (z i) := by
    rintro (i | b)
    · exact hx i
    · exact b.val.controlled
  have ht (b : Radix) (hb : b ∈ B) : complexify b.clock ∈ parameters F z :=
    ⟨mem_generators z (.inr ⟨b, hb⟩), b.small⟩
  have hh : ∀ i, ShiftApprox F B z d (y i) := by
    intro i
    apply (ha i).mono (Finset.Subset.refl _) _ le_rfl
    rintro _ ⟨j, rfl⟩
    exact ⟨.inl j, rfl⟩
  obtain ⟨H, _, hb⟩ := height_monomials hz
  refine ⟨_, inferInstance, z, hz, ?_⟩
  intro W
  obtain ⟨S, hS⟩ := common_positions hh W
  exact ⟨_, fun i => (hS i).acts (generators_growth hb) ht⟩

omit [Sampling] in
private theorem finite_span {R L V : Type} [Field R] [Field L] [AddCommGroup V]
    [Algebra R L] [Module R V] [Module L V] [IsScalarTower R L V]
    (W : Submodule R V) [Module.Finite R W] : Module.Finite L (Submodule.span L (W : Set V)) := by
  let b := finBasis R W
  have hh : Submodule.span R (Set.range (W.subtype ∘ b)) = W := by
    rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top, Submodule.range_subtype]
  rw [← hh, Submodule.span_span_of_tower]
  exact Module.Finite.span_of_finite _ (Set.finite_range _)

/-- Linear independence over the algebraic numbers persists over the
field of iterated curve periods for simultaneous approximations of bounded
filtered degree with arbitrary shifts in finitely many bases. -/
theorem independent_of_approximates (hx : ∀ i, LinearHeight (x i))
    (ha : ∀ i, ShiftApprox qbar B x d (y i)) (hy : LinearIndependent qbar y) :
    LinearIndependent Curves.periodField y := by
  refine Fintype.linearIndependent_iff.mpr fun c he => ?_
  suffices c = 0 by simp [this]
  by_contra hc
  have hsub : ProductBound Curves.periodField := productBound_of_integer
    (CurvePeriods.IQComplex.assemblyStep CurvePeriods.IntegerTheorem.assembled)
    (fun z => z.property)
  obtain ⟨ι', fi, z, hz, hm⟩ := digit_actions hx ha
  refine transfer (C := 1) hsub ?_ hz (cost_nonneg B) hm
  intro w U V _ _ h
  exact ⟨finite_span V, by simpa only [one_mul] using rank_increment hy hc he U V h⟩

theorem independent_of_actions [Module.Finite ℚ F]
    [CharZero E] (hsub : ProductBound E) (hx : ∀ i, LinearHeight (x i))
    (hA : 0 ≤ A) (ha : ∀ W, ∃ R : ResidueFamily A, ∀ i, Acts F x R W d 1 (fun _ => y i))
    (hy : LinearIndependent qbar y) : LinearIndependent E y := by
  refine Fintype.linearIndependent_iff.mpr fun c he => ?_
  suffices c = 0 by simp [this]
  by_contra hc
  refine transfer (C := finrank ℚ F) hsub ?_ hx hA ha
  intro w U V _ _ h
  have hu' : Module.Finite F (U.restrictScalars ℚ) :=
    Module.Finite.equiv (Submodule.restrictScalarsEquiv ℚ F _ U).symm
  have hv' : Module.Finite F (V.restrictScalars ℚ) :=
    Module.Finite.equiv (Submodule.restrictScalarsEquiv ℚ F _ V).symm
  have hu : Module.Finite ℚ (U.restrictScalars ℚ) := Module.Finite.trans F (U.restrictScalars ℚ)
  have hv : Module.Finite ℚ (V.restrictScalars ℚ) := Module.Finite.trans F (V.restrictScalars ℚ)
  refine ⟨finite_span (L := E) (V.restrictScalars ℚ), ?_⟩
  rw [finrank_mul_finrank, finrank_mul_finrank]
  exact rational_rank_increment hy hc he (U.restrictScalars ℚ) (V.restrictScalars ℚ) h

/-- Over a fixed number field of approximation coefficients the transfer
works for every Archimedean product bound, including fields that omit
algebraic numbers. -/
theorem independent_of_finite_approximates [Module.Finite ℚ F]
    [CharZero E] (hsub : ProductBound E) (hx : ∀ i, LinearHeight (x i))
    (ha : ∀ i, ShiftApprox F B x d (y i)) (hy : LinearIndependent qbar y) :
    LinearIndependent E y := by
  obtain ⟨ι', fi, z, hz, hm⟩ := digit_actions hx ha
  exact independent_of_actions hsub hz (cost_nonneg B) hm hy

end TruthMines.MahlerPeriods
