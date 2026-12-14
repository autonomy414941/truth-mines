module

public import TruthMines.MahlerPeriods.Approximation
import TruthMines.MahlerPeriods.RationalPencil
import TruthMines.Core.NumberTheory.Transcendence.Proofs.CurvePeriodSubspace
import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Projective.Integer

/-!
# Independence transfer with unrestricted digit positions

A dependence forces linear dimension growth over the field of
approximation coefficients, up to a fixed factor. We first choose the
number of multiplication steps, then the
ordinary degree and precision. This fixes finitely many positions. Only
now do we choose the multiplicity cutoff on their residue box so that
the extra dimensions cost at most a factor of two. This last choice
does not increase the height or the required precision.
-/

public section
noncomputable section

namespace TruthMines.MahlerPeriods

open Module Core.NumberTheory.Transcendence

variable [Sampling] {ι κ I : Type} [Fintype ι] [Fintype κ] [Fintype I] {x : ι → ℕ → ℚ}
    {B : Finset Radix} {f : κ → Positions} {y : I → ℂ}
    {d D : ℕ} {w H W : ℝ}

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
    (hw : 3 * (D * H + ∑ b ∈ B, b.cost) ≤ w)
    (hb : ∀ n : ℕ, HeightBound (fun a : Box ι n => monomial x a) (n * H))
    (ht : ∀ b ∈ B, complexify b.clock ∈ parameters F x)
    (ha : ∀ i, ApproxAt F B x f d (y i) W) (r m : ℕ)
    (hW : w + ((Fintype.card ι * D + m * d : ℕ) : ℝ) * H ≤ W) :
    m * boxRank B x f D r ≤ 2 * (C * finrank F
      (observed F B x f w (Fintype.card ι * D + m * d) (r + m))) := by
  induction m with
  | zero => simp
  | succ m ih =>
    let k := Fintype.card ι * D + m * d
    rw [Nat.succ_mul, ← Nat.add_assoc] at hW
    have hh : w + k * H ≤ W := by
      exact (add_le_add_right
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_right k d)) hH.le) w).trans hW
    have hg := generators_growth (F := F) hb
    have hu := observed_finite hg B f w k (r + m)
    have hv := observed_finite hg B f w (k + d) (r + m + 1)
    obtain ⟨hf, hinc⟩ := hstep w (observed F B x f w k (r + m))
      (observed F B x f w (k + d) (r + m + 1)) (fun i => (ha i).acts hg ht hh)
    have hlo := observed_lower (F := F) (f := f) hsub hH hD hw
      (show Fintype.card ι * D ≤ k + d by unfold k; omega)
      (show r ≤ r + m + 1 by omega) hb hf
    have hil : m * boxRank B x f D r ≤ 2 * (C * finrank F (observed F B x f w k (r + m))) := ih hh
    rw [Nat.succ_mul m, Nat.succ_mul m d, ← Nat.add_assoc]
    change m * boxRank B x f D r + _ ≤
      2 * (C * finrank F (observed F B x f w (k + d) (r + m + 1)))
    omega

omit [Fintype κ] in
private theorem transfer (hsub : ProductBound E) (hstep : RankStep F E C y)
    (hx : ∀ i, Controlled (x i))
    (ht : ∀ b ∈ B, complexify b.clock ∈ parameters F x)
    (ha : ∀ i, ShiftApprox F B x d (y i)) : False := by
  classical
  obtain ⟨H, hH, hb⟩ := height_monomials hx
  let M := Fintype.card ι + 1
  let R := ∑ b ∈ B, b.cost
  obtain ⟨J, hJ⟩ := exists_nat_ge (M * H + 3 * (H + R))
  let L := M + J
  let N := 4 * C * Fintype.card (Box ι L) + 1
  let D := N * d + 1
  let w := 3 * (D * H + R)
  let k := Fintype.card ι * D + N * d
  have hD : 0 < D := Nat.succ_pos _
  obtain ⟨S, hS⟩ := common_positions ha (w + k * H)
  let f (j : S) : Positions := j.val
  obtain ⟨r, hr⟩ := boxRank_slow B x f D N
  have hp := boxRank_pos B x f D r
  have hl : N * boxRank B x f D r ≤ 2 * (C * finrank F (observed F B x f w k (r + N))) :=
    lower_steps hsub hstep hD hH le_rfl hb ht hS r N le_rfl
  have hk : k ≤ M * D := by
    unfold k M
    rw [Nat.succ_mul (Fintype.card ι) D]
    exact Nat.add_le_add_left (Nat.le_succ _) _
  have hj : k * H + w ≤ ((J * D : ℕ) : ℝ) := by
    have hkr : (k : ℝ) ≤ M * (D : ℝ) := by exact_mod_cast hk
    have hd : (1 : ℝ) ≤ D := by exact_mod_cast hD
    have hr' : 0 ≤ R := cost_nonneg B
    unfold w
    rw [Nat.cast_mul]
    nlinarith [mul_le_mul_of_nonneg_right hJ (Nat.cast_nonneg D),
      mul_le_mul_of_nonneg_right hkr hH.le, le_mul_of_one_le_right hr' hd]
  have hb' : k + J * D ≤ L * D := by
    rw [show L = M + J from rfl, Nat.add_mul]
    exact Nat.add_le_add_right hk _
  have hu := observed_upper (B := B) (f := f) (m := r + N) hD (generators_growth (F := F) hb)
    (J * D) L hj hb'
  have hle := hl.trans (Nat.mul_le_mul_left 2
    (Nat.mul_le_mul_left C (hu.trans (Nat.mul_le_mul_left _ hr))))
  rw [show 2 * (C * (Fintype.card (Box ι L) * (2 * boxRank B x f D r))) =
    4 * C * Fintype.card (Box ι L) * boxRank B x f D r by ring] at hle
  exact (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hp).not_ge hle

omit [Fintype κ] in
private theorem no_rank_step (hsub : ProductBound E) (hstep : RankStep F E C y)
    (hx : ∀ i, Controlled (x i)) (ha : ∀ i, ShiftApprox F B x d (y i)) : False := by
  classical
  let z : ι ⊕ B → ℕ → ℚ := Sum.elim x (fun b => b.val.clock)
  have hz : ∀ i, Controlled (z i) := by
    rintro (i | b)
    · exact hx i
    · exact b.val.controlled
  have ht (b : Radix) (hb : b ∈ B) : complexify b.clock ∈ parameters F z :=
    ⟨mem_generators z (.inr ⟨b, hb⟩), b.small⟩
  apply transfer hsub hstep hz ht (d := d)
  intro i
  apply (ha i).mono (Finset.Subset.refl _) _ le_rfl
  rintro _ ⟨j, rfl⟩
  exact ⟨.inl j, rfl⟩

omit [Sampling] in
private theorem finite_span {R L V : Type} [Field R] [Field L] [AddCommGroup V]
    [Algebra R L] [Module R V] [Module L V] [IsScalarTower R L V]
    (W : Submodule R V) [Module.Finite R W] : Module.Finite L (Submodule.span L (W : Set V)) := by
  let b := finBasis R W
  have hh : Submodule.span R (Set.range (W.subtype ∘ b)) = W := by
    rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top, Submodule.range_subtype]
  rw [← hh, Submodule.span_span_of_tower]
  exact Module.Finite.span_of_finite _ (Set.finite_range _)

omit [Fintype κ] in
/-- Linear independence over the algebraic numbers persists over the
field of iterated curve periods for simultaneous approximations of bounded
filtered degree with arbitrary shifts in finitely many bases. -/
theorem independent_of_approximates (hx : ∀ i, Controlled (x i))
    (ha : ∀ i, ShiftApprox qbar B x d (y i)) (hy : LinearIndependent qbar y) :
    LinearIndependent Curves.periodField y := by
  refine Fintype.linearIndependent_iff.mpr fun c he => ?_
  suffices c = 0 by simp [this]
  by_contra hc
  have hsub : ProductBound Curves.periodField := productBound_of_integer
    (CurvePeriods.IQComplex.assemblyStep CurvePeriods.IntegerTheorem.assembled)
    (fun z => z.property)
  refine no_rank_step (C := 1) hsub ?_ hx ha
  intro w U V _ _ h
  exact ⟨finite_span V, by simpa only [one_mul] using rank_increment hy hc he U V h⟩

omit [Fintype κ] in
/-- Over a fixed number field of approximation coefficients the transfer
works for every Archimedean product bound, including fields that omit
algebraic numbers. -/
theorem independent_of_finite_approximates [Module.Finite ℚ F]
    [CharZero E] (hsub : ProductBound E) (hx : ∀ i, Controlled (x i))
    (ha : ∀ i, ShiftApprox F B x d (y i)) (hy : LinearIndependent qbar y) :
    LinearIndependent E y := by
  refine Fintype.linearIndependent_iff.mpr fun c he => ?_
  suffices c = 0 by simp [this]
  by_contra hc
  refine no_rank_step (C := finrank ℚ F) hsub ?_ hx ha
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

end TruthMines.MahlerPeriods
