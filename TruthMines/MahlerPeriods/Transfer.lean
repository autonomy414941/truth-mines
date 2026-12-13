module

public import TruthMines.MahlerPeriods.Approximation
import TruthMines.MahlerPeriods.Pencil
import TruthMines.Core.NumberTheory.Transcendence.Proofs.CurvePeriodSubspace
import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Projective.Integer

/-!
# Independence transfer with unrestricted digit positions

A period dependence forces linear dimension growth over the algebraic
numbers. We first choose the number of multiplication steps, then the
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
    {B : Finset Radix} {f : κ → Positions} {y : I → ℂ} {c : I → Curves.periodField}
    {d D : ℕ} {w H W : ℝ}

private theorem lower_steps (hD : 0 < D) (hH : 0 < H)
    (hw : 3 * (D * H + ∑ b ∈ B, b.cost) ≤ w)
    (hb : ∀ n : ℕ, HeightBound (fun a : Box ι n => monomial x a) (n * H))
    (ht : ∀ b ∈ B, complexify b.clock ∈ parameters x)
    (ha : ∀ i, ApproxAt B x f d (y i) W) (hy : LinearIndependent qbar y)
    (hc : c ≠ 0) (he : ∑ i, c i • y i = 0) (r m : ℕ)
    (hW : w + ((Fintype.card ι * D + m * d : ℕ) : ℝ) * H ≤ W) :
    m * boxRank B x f D r ≤ 2 * finrank qbar
      (observed B x f w (Fintype.card ι * D + m * d) (r + m)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    let k := Fintype.card ι * D + m * d
    rw [Nat.succ_mul, ← Nat.add_assoc] at hW
    have hh : w + k * H ≤ W := by
      exact (add_le_add_right
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_right k d)) hH.le) w).trans hW
    have hg := generators_growth hb
    have hu := observed_finite hg B f w k (r + m)
    have hv := observed_finite hg B f w (k + d) (r + m + 1)
    have hinc := rank_increment hy hc he (observed B x f w k (r + m))
      (observed B x f w (k + d) (r + m + 1)) (fun i => (ha i).acts hg ht hh)
    have hsub := CurvePeriods.IQComplex.assemblyStep CurvePeriods.IntegerTheorem.assembled
    have hlo := observed_lower (f := f) hsub hH hD hw
      (show Fintype.card ι * D ≤ k + d by unfold k; omega)
      (show r ≤ r + m + 1 by omega) hb
    have hil : m * boxRank B x f D r ≤ 2 * finrank qbar (observed B x f w k (r + m)) := ih hh
    rw [Nat.succ_mul m, Nat.succ_mul m d, ← Nat.add_assoc]
    change m * boxRank B x f D r + _ ≤
      2 * finrank qbar (observed B x f w (k + d) (r + m + 1))
    omega

omit [Fintype κ] in
private theorem transfer (hx : ∀ i, Controlled (x i))
    (ht : ∀ b ∈ B, complexify b.clock ∈ parameters x)
    (ha : ∀ i, ShiftApprox B x d (y i)) (hy : LinearIndependent qbar y) :
    LinearIndependent Curves.periodField y := by
  classical
  refine Fintype.linearIndependent_iff.mpr fun c he => ?_
  suffices c = 0 by simp [this]
  by_contra hc
  obtain ⟨H, hH, hb⟩ := height_monomials hx
  let M := Fintype.card ι + 1
  let R := ∑ b ∈ B, b.cost
  obtain ⟨J, hJ⟩ := exists_nat_ge (M * H + 3 * (H + R))
  let L := M + J
  let N := 4 * Fintype.card (Box ι L) + 1
  let D := N * d + 1
  let w := 3 * (D * H + R)
  let k := Fintype.card ι * D + N * d
  have hD : 0 < D := Nat.succ_pos _
  obtain ⟨S, hS⟩ := common_positions ha (w + k * H)
  let f (j : S) : Positions := j.val
  obtain ⟨r, hr⟩ := boxRank_slow B x f D N
  have hp := boxRank_pos B x f D r
  have hl : N * boxRank B x f D r ≤ 2 * finrank qbar (observed B x f w k (r + N)) :=
    lower_steps hD hH le_rfl hb ht hS hy hc he r N le_rfl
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
  have hu := observed_upper (B := B) (f := f) (m := r + N) hD (generators_growth hb)
    (J * D) L hj hb'
  have hle := hl.trans (Nat.mul_le_mul_left 2 (hu.trans (Nat.mul_le_mul_left _ hr)))
  rw [show 2 * (Fintype.card (Box ι L) * (2 * boxRank B x f D r)) =
    4 * Fintype.card (Box ι L) * boxRank B x f D r by ring] at hle
  exact (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hp).not_ge hle

omit [Fintype κ] in
/-- Linear independence over the algebraic numbers persists over the
field of iterated curve periods for simultaneous approximations of bounded
filtered degree with arbitrary shifts in finitely many bases. -/
theorem independent_of_approximates (hx : ∀ i, Controlled (x i))
    (ha : ∀ i, ShiftApprox B x d (y i)) (hy : LinearIndependent qbar y) :
    LinearIndependent Curves.periodField y := by
  classical
  let z : ι ⊕ B → ℕ → ℚ := Sum.elim x (fun b => b.val.clock)
  have hz : ∀ i, Controlled (z i) := by
    rintro (i | b)
    · exact hx i
    · exact b.val.controlled
  have ht (b : Radix) (hb : b ∈ B) : complexify b.clock ∈ parameters z :=
    ⟨mem_generators z (.inr ⟨b, hb⟩), b.small⟩
  apply transfer hz ht (d := d) _ hy
  intro i
  apply (ha i).mono (Finset.Subset.refl _) _ le_rfl
  rintro _ ⟨j, rfl⟩
  exact ⟨.inl j, rfl⟩

end TruthMines.MahlerPeriods
