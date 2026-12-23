module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
public import Mathlib.Analysis.CStarAlgebra.Projection
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Topology.Compactness.Compact
public import TruthMines.Core.OperatorTheory.OperatorAlgebras.CStarKTheory.MatrixBasic

/-!
# Projections, Murray–von Neumann equivalence, unitary equivalence, and homotopy

Reusing Mathlib's `IsStarProjection p` (`IsIdempotentElem p ∧ IsSelfAdjoint p`), this file
develops the standard equivalence relations on projections in unital C*-algebras and in matrix
algebras `Mat n A`:

* `MvNEq p q` (`p ∼ q`): Murray–von Neumann equivalence `∃ v, star v * v = p ∧ v * star v = q`.
* `UnitaryEq p q` (`p ∼_u q`): unitary equivalence `∃ u : unitary B, u * p * star u = q`.
* `ProjHomotopic p q` (`p ∼_h q`): path of projections from `p` to `q`.
* Closeness lemma (`exists_unitary_pathComponentOne_conj_of_norm_sub_lt_one`,
  `proj_unitaryEq_of_norm_sub_lt_one`, `proj_homotopic_of_norm_sub_lt_one`): in any unital
  C*-algebra, projections with `‖p - q‖ < 1` are unitarily equivalent via a unitary in the path
  component of `1`, and hence homotopic.
* `ProjHomotopic.exists_unitary_pathComponentOne` and `ProjHomotopic.mvNEq`: homotopic
  projections are unitarily equivalent (via a unitary in the path component of `1`) and
  Murray–von Neumann equivalent.
* `MvNEq.unitaryEq_diagSum_zero`: if `p ∼ q` in `Mat n C`, then `p ⊕ 0 ∼_u q ⊕ 0` in
  `Mat (n + n) C`.
* `ProjZeroEq`: stabilization-invariant Murray–von Neumann equivalence across matrix sizes
  via rectangular partial isometries `v : Matrix (Fin n) (Fin m) A`.

## References

* M. Rørdam, F. Larsen, N. J. Laustsen, *An Introduction to K-Theory for C*-Algebras*,
  Cambridge University Press, 2000, Ch. 2 (Definitions 2.2.1, Propositions 2.2.2–2.2.7).
* B. Blackadar, *K-Theory for Operator Algebras*, 2nd ed., Cambridge University Press, 1998,
  Section 4.2–4.3.
-/

@[expose] public section

open scoped Matrix

namespace TruthMines.Core.OperatorTheory.OperatorAlgebras.CStarKTheory

section GeneralCStar

variable {B : Type*}

/-- Murray–von Neumann equivalence in a `⋆`-ring: `∃ v, star v * v = p ∧ v * star v = q`. -/
def MvNEq [Mul B] [Star B] (p q : B) : Prop :=
  ∃ v : B, star v * v = p ∧ v * star v = q

/-- Unitary equivalence in a unital `⋆`-ring: `∃ u : unitary B, u * p * star u = q`. -/
def UnitaryEq [Monoid B] [StarMul B] (p q : B) : Prop :=
  ∃ u : unitary B, (u : B) * p * star (u : B) = q

/-- Homotopy equivalence of projections in a topological unital `⋆`-ring. -/
def ProjHomotopic [Ring B] [StarRing B] [TopologicalSpace B] (p q : B) : Prop :=
  ∃ γ : Path p q, ∀ t, IsStarProjection (γ t)

lemma MvNEq.refl [Mul B] [Star B] {p : B} (hp : IsStarProjection p) : MvNEq p p :=
  ⟨p, by rw [hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq],
      by rw [hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq]⟩

lemma MvNEq.symm [InvolutiveStar B] [Mul B] {p q : B} (h : MvNEq p q) : MvNEq q p := by
  obtain ⟨v, hv1, hv2⟩ := h
  exact ⟨star v, by rw [star_star, hv2], by rw [star_star, hv1]⟩

lemma MvNEq.trans [Semigroup B] [StarMul B] {p q r : B}
    (hp : IsStarProjection p) (hr : IsStarProjection r)
    (h1 : MvNEq p q) (h2 : MvNEq q r) : MvNEq p r := by
  obtain ⟨v, hv1, hv2⟩ := h1
  obtain ⟨w, hw1, hw2⟩ := h2
  refine ⟨w * v, ?_, ?_⟩
  · calc star (w * v) * (w * v) = star v * (star w * w) * v := by simp [star_mul, mul_assoc]
      _ = star v * (v * star v) * v := by rw [hw1, hv2]
      _ = (star v * v) * (star v * v) := by simp [mul_assoc]
      _ = p * p := by rw [hv1]
      _ = p := hp.isIdempotentElem.eq
  · calc (w * v) * star (w * v) = w * (v * star v) * star w := by simp [star_mul, mul_assoc]
      _ = w * (star w * w) * star w := by rw [hv2, hw1]
      _ = (w * star w) * (w * star w) := by simp [mul_assoc]
      _ = r * r := by rw [hw2]
      _ = r := hr.isIdempotentElem.eq

lemma UnitaryEq.refl [Monoid B] [StarMul B] (p : B) : UnitaryEq p p :=
  ⟨1, by simp⟩

lemma UnitaryEq.symm [Monoid B] [StarMul B] {p q : B} (h : UnitaryEq p q) : UnitaryEq q p := by
  obtain ⟨u, rfl⟩ := h
  refine ⟨star u, ?_⟩
  have h1 : star (u : B) * (u : B) = 1 := (Unitary.mem_iff.mp u.2).1
  calc (star u : B) * ((u : B) * p * star (u : B)) * star (star (u : B))
      = (star (u : B) * (u : B)) * p * (star (u : B) * (u : B)) := by
          simp only [star_star, mul_assoc]
    _ = p := by rw [h1, one_mul, mul_one]

lemma UnitaryEq.trans [Monoid B] [StarMul B] {p q r : B}
    (h1 : UnitaryEq p q) (h2 : UnitaryEq q r) : UnitaryEq p r := by
  obtain ⟨u, hu⟩ := h1
  obtain ⟨v, hv⟩ := h2
  refine ⟨v * u, ?_⟩
  calc (v * u : B) * p * star (v * u : B)
      = v * (u * p * star (u : B)) * star (v : B) := by simp [star_mul, mul_assoc]
    _ = r := by rw [hu, hv]

lemma UnitaryEq.mvNEq [Monoid B] [StarMul B] {p q : B}
    (hp : IsStarProjection p) (h : UnitaryEq p q) : MvNEq p q := by
  obtain ⟨u, rfl⟩ := h
  have h1 : star (u : B) * (u : B) = 1 := (Unitary.mem_iff.mp u.2).1
  refine ⟨(u : B) * p, ?_, ?_⟩
  · calc star ((u : B) * p) * ((u : B) * p)
        = star p * (star (u : B) * (u : B)) * p := by simp only [star_mul, mul_assoc]
      _ = star p * p := by rw [h1, mul_one]
      _ = p := by rw [hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq]
  · calc ((u : B) * p) * star ((u : B) * p)
        = (u : B) * (p * star p) * star (u : B) := by simp [star_mul, mul_assoc]
      _ = (u : B) * p * star (u : B) := by rw [hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq]

lemma isStarProjection_conj_unitary [Ring B] [StarRing B] {p : B} (hp : IsStarProjection p)
    (u : unitary B) : IsStarProjection ((u : B) * p * star (u : B)) := by
  rw [isStarProjection_iff]
  have h1 : star (u : B) * (u : B) = 1 := (Unitary.mem_iff.mp u.2).1
  refine ⟨?_, ?_⟩
  · show ((u : B) * p * star (u : B)) * ((u : B) * p * star (u : B)) =
      (u : B) * p * star (u : B)
    calc ((u : B) * p * star (u : B)) * ((u : B) * p * star (u : B))
        = (u : B) * p * (star (u : B) * (u : B)) * (p * star (u : B)) := by simp only [mul_assoc]
      _ = (u : B) * (p * p) * star (u : B) := by rw [h1, mul_one]; simp only [mul_assoc]
      _ = (u : B) * p * star (u : B) := by rw [hp.isIdempotentElem.eq]
  · show star ((u : B) * p * star (u : B)) = (u : B) * p * star (u : B)
    rw [star_mul, star_mul, star_star, hp.isSelfAdjoint.star_eq, mul_assoc]

lemma isStarProjection_map {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [Ring B] [StarRing B] [Algebra ℂ B]
    (φ : A →⋆ₐ[ℂ] B) {p : A} (hp : IsStarProjection p) : IsStarProjection (φ p) := by
  rw [isStarProjection_iff] at hp ⊢
  exact ⟨show φ p * φ p = φ p by rw [← map_mul, hp.1.eq],
         show star (φ p) = φ p by rw [← map_star, hp.2.star_eq]⟩

lemma isStarProjection_one_sub [Ring B] [StarRing B] {p : B} (hp : IsStarProjection p) :
    IsStarProjection (1 - p) := by
  rw [isStarProjection_iff]
  refine ⟨?_, show star (1 - p) = 1 - p by rw [star_sub, star_one, hp.isSelfAdjoint.star_eq]⟩
  show (1 - p) * (1 - p) = 1 - p
  rw [mul_sub, sub_mul, sub_mul, one_mul, mul_one, one_mul, hp.isIdempotentElem.eq]
  abel

private lemma norm_one_le_one [CStarAlgebra B] : ‖(1 : B)‖ ≤ 1 := by
  by_cases hB : Nontrivial B
  · exact norm_one.le
  · have : Subsingleton B := not_nontrivial_iff_subsingleton.mp hB
    rw [show (1 : B) = 0 from Subsingleton.elim _ _, norm_zero]
    exact zero_le_one

lemma norm_one_sub_two_mul_proj_le_one [CStarAlgebra B] {p : B} (hp : IsStarProjection p) :
    ‖(1 - 2 * p : B)‖ ≤ 1 := by
  have hsa : IsSelfAdjoint (1 - 2 * p : B) := by
    show star (1 - 2 * p : B) = 1 - 2 * p
    rw [star_sub, star_one, star_mul, hp.isSelfAdjoint.star_eq,
      show (2 : B) = 1 + 1 from one_add_one_eq_two.symm, star_add, star_one]
    noncomm_ring
  have hsq : (1 - 2 * p : B) * (1 - 2 * p) = 1 := by
    have h2 : (2 : B) * p = p + p := two_mul p
    rw [h2]
    have hp2 := hp.isIdempotentElem.eq
    calc (1 - (p + p)) * (1 - (p + p))
        = 1 - (p + p) - (p + p) + (p * p + p * p + p * p + p * p) := by noncomm_ring
      _ = 1 - (p + p) - (p + p) + (p + p + p + p) := by rw [hp2]
      _ = 1 := by abel
  have hnorm : ‖(1 - 2 * p : B)‖ * ‖(1 - 2 * p : B)‖ = ‖(1 : B)‖ := by
    rw [← CStarRing.norm_star_mul_self (x := (1 - 2 * p : B)), hsa.star_eq, hsq]
  nlinarith [norm_nonneg (1 - 2 * p : B), norm_one_le_one (B := B)]

/-- Key polar-part unitary lemma for nearby projections (Rørdam Prop. 2.2.4 / 2.2.7):
in any unital C*-algebra, if `p` and `q` are projections with `‖p - q‖ < 1`, then there is a
unitary `u` in the path component of `1` with `u * p * star u = q`. -/
theorem exists_unitary_pathComponentOne_conj_of_norm_sub_lt_one [CStarAlgebra B]
    {p q : B} (hp : IsStarProjection p) (hq : IsStarProjection q) (h : ‖p - q‖ < 1) :
    ∃ u : unitary B, u ∈ pathComponent (1 : unitary B) ∧ (u : B) * p * star (u : B) = q := by
  let _ : PartialOrder B := CStarAlgebra.spectralOrder B
  let _ : StarOrderedRing B := CStarAlgebra.spectralOrderedRing B
  by_cases hB : Subsingleton B
  · refine ⟨1, mem_pathComponent_self 1, Subsingleton.elim _ _⟩
  have : Nontrivial B := not_subsingleton_iff_nontrivial.mp hB
  set r : ℝ := ‖p - q‖
  set z : B := q * p + (1 - q) * (1 - p)
  have h1z : 1 - z = (q - p) * (1 - 2 * p) := by
    dsimp [z]
    have hp2 := hp.isIdempotentElem.eq
    have h2 : (2 : B) * p = p + p := two_mul p
    rw [h2]
    calc 1 - (q * p + (1 - q) * (1 - p))
        = q + p - q * p - q * p := by noncomm_ring
      _ = q + p - q * p - q * p + (p * p - p) + (p * p - p) := by rw [hp2]; abel
      _ = (q - p) * (1 - (p + p)) := by noncomm_ring
  have hnorm1z : ‖1 - z‖ ≤ r := by
    rw [h1z]
    calc ‖(q - p) * (1 - 2 * p)‖
        ≤ ‖q - p‖ * ‖1 - 2 * p‖ := norm_mul_le _ _
      _ ≤ ‖q - p‖ * 1 := by
          gcongr; exact norm_one_sub_two_mul_proj_le_one hp
      _ = r := by rw [mul_one, norm_sub_rev]
  have hzp : z * p = q * z := by
    dsimp [z]
    have hp2 := hp.isIdempotentElem.eq
    have hq2 := hq.isIdempotentElem.eq
    calc (q * p + (1 - q) * (1 - p)) * p
        = q * (p * p) + (1 - q) * (p - p * p) := by noncomm_ring
      _ = q * p := by rw [hp2]; simp
      _ = (q * q) * p + (q - q * q) * (1 - p) := by rw [hq2]; simp
      _ = q * (q * p + (1 - q) * (1 - p)) := by noncomm_ring
  let zt : unitInterval → B := fun t => 1 - ((t : ℝ) • (1 - z))
  have hzt_cont : Continuous zt :=
    continuous_const.sub (continuous_subtype_val.smul continuous_const)
  have hzt_unit : ∀ t : unitInterval, IsUnit (zt t) := by
    intro t
    have hlt : ‖(t : ℝ) • (1 - z)‖ < 1 := by
      rw [norm_smul, Real.norm_of_nonneg t.2.1]
      calc (t : ℝ) * ‖1 - z‖ ≤ 1 * r := by gcongr; exact t.2.2
        _ < 1 := by simpa using h
    exact isUnit_one_sub_of_norm_lt_one hlt
  have hzt_pos_unit : ∀ t : unitInterval, IsUnit (star (zt t) * zt t) := fun t =>
    (hzt_unit t).star.mul (hzt_unit t)
  have hzt_pos_nonneg : ∀ t : unitInterval, 0 ≤ star (zt t) * zt t := fun t =>
    star_mul_self_nonneg (zt t)
  let st : unitInterval → B := fun t => cfc Real.sqrt (star (zt t) * zt t)
  have hst_sq : ∀ t : unitInterval, st t * st t = star (zt t) * zt t := by
    intro t
    have hnn : ∀ x ∈ spectrum ℝ (star (zt t) * zt t), 0 ≤ x :=
      fun x hx => spectrum_nonneg_of_nonneg (hzt_pos_nonneg t) hx
    calc cfc Real.sqrt (star (zt t) * zt t) * cfc Real.sqrt (star (zt t) * zt t)
        = cfc (fun x => Real.sqrt x * Real.sqrt x) (star (zt t) * zt t) :=
            (cfc_mul Real.sqrt Real.sqrt (star (zt t) * zt t)
              Real.continuous_sqrt.continuousOn Real.continuous_sqrt.continuousOn).symm
      _ = cfc id (star (zt t) * zt t) := cfc_congr fun x hx => Real.mul_self_sqrt (hnn x hx)
      _ = star (zt t) * zt t := cfc_id ℝ _ (IsSelfAdjoint.star_mul_self (zt t))
  have hst_sa : ∀ t : unitInterval, IsSelfAdjoint (st t) := fun t =>
    cfc_predicate Real.sqrt (star (zt t) * zt t)
  have hst_unit : ∀ t : unitInterval, IsUnit (st t) := by
    intro t
    have hsq_u : IsUnit (st t * st t) := by rw [hst_sq t]; exact hzt_pos_unit t
    obtain ⟨w, hw⟩ := hsq_u
    have hcomm : Commute (st t) (↑w⁻¹ : B) := by
      have hcw : Commute (st t) (w : B) := by
        show st t * w = w * st t
        rw [hw]; simp [mul_assoc]
      exact hcw.units_inv_right
    exact ⟨⟨st t, st t * ↑w⁻¹,
      by rw [← mul_assoc, ← hw, Units.mul_inv],
      by rw [hcomm.eq, mul_assoc, ← hw, Units.inv_mul]⟩, rfl⟩
  have hst_cont : Continuous st := by
    set M : ℝ := (1 + r) ^ 2
    have hspec : ∀ t : unitInterval, spectrum ℝ (star (zt t) * zt t) ⊆ Set.Icc 0 M := by
      intro t x hx
      refine ⟨spectrum_nonneg_of_nonneg (hzt_pos_nonneg t) hx, ?_⟩
      have hnorm_zt : ‖zt t‖ ≤ 1 + r := by
        calc ‖1 - (t : ℝ) • (1 - z)‖
            ≤ ‖(1 : B)‖ + ‖(t : ℝ) • (1 - z)‖ := norm_sub_le _ _
          _ ≤ 1 + (t : ℝ) * ‖1 - z‖ := by
              gcongr
              · exact norm_one_le_one
              · rw [norm_smul, Real.norm_of_nonneg t.2.1]
          _ ≤ 1 + 1 * r := by gcongr; exact t.2.2
          _ = 1 + r := by ring
      have hnorm_prod : ‖star (zt t) * zt t‖ ≤ M := by
        rw [CStarRing.norm_star_mul_self, ← sq]
        exact pow_le_pow_left₀ (norm_nonneg _) hnorm_zt 2
      have hle : ‖x‖ ≤ ‖star (zt t) * zt t‖ := spectrum.norm_le_norm_of_mem hx
      exact (le_abs_self x).trans (by simpa [Real.norm_eq_abs] using hle.trans hnorm_prod)
    exact Continuous.cfc' isCompact_Icc Real.sqrt
      (by fun_prop)
      hspec
      Real.continuous_sqrt.continuousOn
      (fun t => IsSelfAdjoint.star_mul_self (zt t))
  let stInv : unitInterval → B := fun t => Ring.inverse (st t)
  have hstInv_cont : Continuous stInv := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    have hinv := NormedRing.inverse_continuousAt (hst_unit t).unit
    rw [IsUnit.unit_spec] at hinv
    exact hinv.comp hst_cont.continuousAt
  have hstInv_mul_st : ∀ t : unitInterval, stInv t * st t = 1 := fun t =>
    Ring.inverse_mul_cancel _ (hst_unit t)
  have hst_mul_stInv : ∀ t : unitInterval, st t * stInv t = 1 := fun t =>
    Ring.mul_inverse_cancel _ (hst_unit t)
  have hstInv_sa : ∀ t : unitInterval, IsSelfAdjoint (stInv t) := by
    intro t
    show star (stInv t) = stInv t
    have h1 : star (stInv t) * st t = 1 := by
      rw [← (hst_sa t).star_eq, ← star_mul, hst_mul_stInv t, star_one]
    exact (hst_unit t).mul_right_cancel (by rw [h1, hstInv_mul_st t])
  have hstInv_unit : ∀ t : unitInterval, IsUnit (stInv t) := fun t =>
    ⟨⟨stInv t, st t, hstInv_mul_st t, hst_mul_stInv t⟩, rfl⟩
  let ut_val : unitInterval → B := fun t => zt t * stInv t
  have hut_mem : ∀ t : unitInterval, ut_val t ∈ unitary B := by
    intro t
    rw [Unitary.mem_iff]
    have hsu : star (ut_val t) * ut_val t = 1 := by
      calc star (zt t * stInv t) * (zt t * stInv t)
          = stInv t * (star (zt t) * zt t) * stInv t := by
              rw [star_mul, (hstInv_sa t).star_eq]; simp [mul_assoc]
        _ = stInv t * (st t * st t) * stInv t := by rw [hst_sq t]
        _ = (stInv t * st t) * (st t * stInv t) := by simp [mul_assoc]
        _ = 1 := by rw [hstInv_mul_st t, hst_mul_stInv t, one_mul]
    have hunit_ut : IsUnit (ut_val t) := (hzt_unit t).mul (hstInv_unit t)
    refine ⟨hsu, ?_⟩
    obtain ⟨w, hw⟩ := hunit_ut
    have hw_star : star (ut_val t) = ↑w⁻¹ :=
      w.isUnit.mul_right_cancel (by rw [hw, hsu, ← hw, Units.inv_mul])
    rw [hw_star, ← hw, Units.mul_inv]
  let ut : unitInterval → unitary B := fun t => ⟨ut_val t, hut_mem t⟩
  have hut_cont : Continuous ut :=
    Continuous.subtype_mk (hzt_cont.mul hstInv_cont) _
  have hut_zero : ut 0 = 1 := by
    apply Subtype.ext
    change zt 0 * stInv 0 = 1
    have hz0 : zt 0 = 1 := by simp [zt]
    have hs0 : st 0 = 1 := by simp [st, hz0]
    simp [hz0, stInv, hs0]
  have hut_one_conj : (ut 1 : B) * p * star (ut 1 : B) = q := by
    have hz1 : zt 1 = z := by simp [zt]
    have hcomm_zzp : Commute (star z * z) p := by
      change star z * z * p = p * (star z * z)
      calc star z * z * p = star z * (z * p) := by simp [mul_assoc]
        _ = star z * (q * z) := by rw [hzp]
        _ = star (q * z) * z := by
            simp [star_mul, hq.isSelfAdjoint.star_eq, mul_assoc]
        _ = star (z * p) * z := by rw [hzp]
        _ = p * (star z * z) := by simp [star_mul, hp.isSelfAdjoint.star_eq, mul_assoc]
    have hcomm_sp : Commute (st 1) p := by
      have hs1 : st 1 = cfc Real.sqrt (star z * z) := by simp [st, hz1]
      rw [hs1]
      exact hcomm_zzp.cfc_real Real.sqrt
    have hcomm_sinvp : Commute (stInv 1) p := by
      change stInv 1 * p = p * stInv 1
      calc stInv 1 * p = stInv 1 * p * (st 1 * stInv 1) := by rw [hst_mul_stInv 1, mul_one]
        _ = stInv 1 * (p * st 1) * stInv 1 := by simp [mul_assoc]
        _ = stInv 1 * (st 1 * p) * stInv 1 := by rw [hcomm_sp.eq]
        _ = (stInv 1 * st 1) * p * stInv 1 := by simp [mul_assoc]
        _ = p * stInv 1 := by rw [hstInv_mul_st 1, one_mul]
    have hup : (ut 1 : B) * p = q * (ut 1 : B) := by
      change zt 1 * stInv 1 * p = q * (zt 1 * stInv 1)
      rw [hz1, mul_assoc, hcomm_sinvp.eq, ← mul_assoc, hzp, mul_assoc]
    calc (ut 1 : B) * p * star (ut 1 : B)
        = q * ((ut 1 : B) * star (ut 1 : B)) := by rw [hup, mul_assoc]
      _ = q := by rw [(Unitary.mem_iff.mp (ut 1).2).2, mul_one]
  refine ⟨ut 1, ?_, hut_one_conj⟩
  exact ⟨{ toFun := ut, continuous_toFun := hut_cont, source' := hut_zero, target' := rfl }⟩

/-- Nearby projections in a unital C*-algebra are unitarily equivalent. -/
theorem proj_unitaryEq_of_norm_sub_lt_one [CStarAlgebra B]
    {p q : B} (hp : IsStarProjection p) (hq : IsStarProjection q) (h : ‖p - q‖ < 1) :
    UnitaryEq p q := by
  obtain ⟨u, _, hu⟩ := exists_unitary_pathComponentOne_conj_of_norm_sub_lt_one hp hq h
  exact ⟨u, hu⟩

/-- Nearby projections in a unital C*-algebra are homotopic. -/
theorem proj_homotopic_of_norm_sub_lt_one [CStarAlgebra B]
    {p q : B} (hp : IsStarProjection p) (hq : IsStarProjection q) (h : ‖p - q‖ < 1) :
    ProjHomotopic p q := by
  obtain ⟨u, ⟨γ⟩, hu⟩ := exists_unitary_pathComponentOne_conj_of_norm_sub_lt_one hp hq h
  refine ⟨{
    toFun := fun t => (γ t : B) * p * star (γ t : B)
    continuous_toFun :=
      ((continuous_subtype_val.comp γ.continuous).mul continuous_const).mul
        (continuous_star.comp (continuous_subtype_val.comp γ.continuous))
    source' := by simp
    target' := by simpa using hu }, fun t => isStarProjection_conj_unitary hp (γ t)⟩

/-- Homotopic projections in a unital C*-algebra are unitarily equivalent via a unitary in the
path component of `1`. -/
theorem ProjHomotopic.exists_unitary_pathComponentOne [CStarAlgebra B]
    {p q : B} (h : ProjHomotopic p q) :
    ∃ u : unitary B, u ∈ pathComponent (1 : unitary B) ∧ (u : B) * p * star (u : B) = q := by
  obtain ⟨γ, hγ⟩ := h
  have hunif : UniformContinuous γ :=
    CompactSpace.uniformContinuous_of_continuous γ.continuous
  obtain ⟨δ, hδpos, hδ⟩ := Metric.uniformContinuous_iff.mp hunif 1 zero_lt_one
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hNpos : 0 < N := by
    by_contra h0
    push Not at h0
    have : N = 0 := Nat.eq_zero_of_le_zero h0
    subst this
    have : (0 : ℝ) < 1 / δ := div_pos zero_lt_one hδpos
    linarith
  have hstep : ∀ k : ℕ, (hk : k ≤ N) →
      ∃ u : unitary B, u ∈ pathComponent (1 : unitary B) ∧
        (u : B) * p * star (u : B) = γ ⟨(k : ℝ) / N,
          ⟨by positivity, (div_le_one (Nat.cast_pos.mpr hNpos)).mpr (Nat.cast_le.mpr hk)⟩⟩ := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨1, mem_pathComponent_self 1, ?_⟩
      simp
    | succ k ih =>
      intro hk
      obtain ⟨u, hu_path, hu_eq⟩ := ih (Nat.le_of_succ_le hk)
      let t₁ : unitInterval := ⟨(k : ℝ) / N,
        ⟨by positivity, (div_le_one (Nat.cast_pos.mpr hNpos)).mpr
          (Nat.cast_le.mpr (Nat.le_of_succ_le hk))⟩⟩
      let t₂ : unitInterval := ⟨((k + 1 : ℕ) : ℝ) / N,
        ⟨by positivity, (div_le_one (Nat.cast_pos.mpr hNpos)).mpr (Nat.cast_le.mpr hk)⟩⟩
      have hdist : dist t₁ t₂ < δ := by
        change |(k : ℝ) / N - ((k + 1 : ℕ) : ℝ) / N| < δ
        have hcalc : (k : ℝ) / N - ((k + 1 : ℕ) : ℝ) / N = -(1 / (N : ℝ)) := by
          push_cast; field_simp; ring
        rw [hcalc, abs_neg, abs_of_pos (div_pos zero_lt_one (Nat.cast_pos.mpr hNpos))]
        have hNposR : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
        rw [div_lt_iff₀ hNposR]
        have := (div_lt_iff₀ hδpos).mp hN
        linarith
      have hnorm : ‖γ t₁ - γ t₂‖ < 1 := by
        simpa [dist_eq_norm] using hδ hdist
      obtain ⟨v, hv_path, hv_eq⟩ :=
        exists_unitary_pathComponentOne_conj_of_norm_sub_lt_one (hγ t₁) (hγ t₂) hnorm
      refine ⟨v * u, ?_, ?_⟩
      · obtain ⟨α⟩ := hu_path
        obtain ⟨β⟩ := hv_path
        exact ⟨{
          toFun := fun s => β s * α s
          continuous_toFun := β.continuous.mul α.continuous
          source' := by simp
          target' := by simp }⟩
      · calc (v * u : B) * p * star (v * u : B)
            = (v : B) * ((u : B) * p * star (u : B)) * star (v : B) := by
                simp [star_mul, mul_assoc]
          _ = (v : B) * γ t₁ * star (v : B) := by rw [hu_eq]
          _ = γ t₂ := hv_eq
  obtain ⟨u, hu_path, hu_eq⟩ := hstep N le_rfl
  refine ⟨u, hu_path, ?_⟩
  have h1 : (⟨(N : ℝ) / N,
      ⟨by positivity, (div_le_one (Nat.cast_pos.mpr hNpos)).mpr le_rfl⟩⟩ : unitInterval) = 1 := by
    ext; exact div_self (Nat.cast_ne_zero.mpr hNpos.ne')
  rw [h1, γ.target] at hu_eq
  exact hu_eq

/-- Homotopic projections in a unital C*-algebra are Murray–von Neumann equivalent. -/
theorem ProjHomotopic.mvNEq [CStarAlgebra B] {p q : B} (hp : IsStarProjection p)
    (h : ProjHomotopic p q) : MvNEq p q := by
  obtain ⟨u, _, hu⟩ := h.exists_unitary_pathComponentOne
  exact UnitaryEq.mvNEq hp ⟨u, hu⟩

/-- In a non-unital C*-algebra, if `star v * v` is a projection, then `v * (star v * v) = v`. -/
lemma mul_star_mul_self_eq_self {C : Type*} [NonUnitalCStarAlgebra C] {v : C}
    (hp : IsStarProjection (star v * v)) : v * (star v * v) = v := by
  set x : C := v - v * (star v * v)
  have hx : star x * x = 0 := by
    have hp2 : (star v * v) * (star v * v) = star v * v := hp.isIdempotentElem.eq
    have hps : star (star v * v) = star v * v := hp.isSelfAdjoint.star_eq
    have h1 : star x * x =
        star v * v - (star v * v) * (star v * v) - (star v * v) * (star v * v) +
        (star v * v) * (star v * v) * (star v * v) := by
      dsimp [x]
      simp only [star_sub, star_mul, hps]
      noncomm_ring
    rw [h1, hp2, hp2]
    abel
  have hx0 : x = 0 := by
    have hsq := CStarRing.norm_star_mul_self (x := x)
    rw [hx, norm_zero] at hsq
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg x])
  exact (sub_eq_zero.mp hx0).symm

end GeneralCStar

section MatrixProjections

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]

omit [Algebra ℂ A] in
lemma isStarProjection_diagSum {m n : ℕ} {p : Mat m A} {q : Mat n A}
    (hp : IsStarProjection p) (hq : IsStarProjection q) :
    IsStarProjection (diagSum p q) := by
  rw [isStarProjection_iff] at hp hq ⊢
  exact ⟨show diagSum p q * diagSum p q = diagSum p q by rw [← diagSum_mul, hp.1.eq, hq.1.eq],
         show star (diagSum p q) = diagSum p q by rw [diagSum_star, hp.2.star_eq, hq.2.star_eq]⟩

lemma isStarProjection_castMat {m n : ℕ} (h : m = n) {p : Mat m A} (hp : IsStarProjection p) :
    IsStarProjection (castMat h p) :=
  isStarProjection_map (castMat (A := A) h).toStarAlgHom hp

/-- If `p ∼ q` in `Mat n C` over a unital C*-algebra `C`, then `p ⊕ 0 ∼_u q ⊕ 0` in `Mat (n + n) C`
via the explicit unitary `[[v, 1 - q], [1 - p, star v]]` (Rørdam Prop. 2.2.2). -/
theorem MvNEq.unitaryEq_diagSum_zero {C : Type*} [CStarAlgebra C] {n : ℕ} {p q : Mat n C}
    (hp : IsStarProjection p) (hq : IsStarProjection q) (h : MvNEq p q) :
    UnitaryEq (diagSum p (0 : Mat n C)) (diagSum q (0 : Mat n C)) := by
  let _ : PartialOrder C := CStarAlgebra.spectralOrder C
  let _ : StarOrderedRing C := CStarAlgebra.spectralOrderedRing C
  obtain ⟨v, hv1, hv2⟩ := h
  have hvp : v * p = v := by
    have hv' : toCStarMatrix v * (star (toCStarMatrix v) * toCStarMatrix v) = toCStarMatrix v :=
      mul_star_mul_self_eq_self (by
        have := isStarProjection_map (toCStarMatrix (n := n) (A := C)).toStarAlgHom hp
        simpa [← hv1, map_mul, map_star] using this)
    simpa [← hv1, map_mul, map_star] using
      congrArg (toCStarMatrix (n := n) (A := C)).symm hv'
  have hqv : q * v = v := by
    have hv' : star (toCStarMatrix v) * (star (star (toCStarMatrix v)) * star (toCStarMatrix v)) =
        star (toCStarMatrix v) :=
      mul_star_mul_self_eq_self (by
        have := isStarProjection_map (toCStarMatrix (n := n) (A := C)).toStarAlgHom hq
        simpa [← hv2, star_star, map_mul, map_star] using this)
    have hst := congrArg star hv'
    simp only [star_mul, star_star] at hst
    simpa [← hv2, map_mul, map_star] using
      congrArg (toCStarMatrix (n := n) (A := C)).symm hst
  have hps : star p = p := hp.isSelfAdjoint.star_eq
  have hqs : star q = q := hq.isSelfAdjoint.star_eq
  have hp2 : p * p = p := hp.isIdempotentElem.eq
  have h1p_v : (1 - p) * star v = 0 := by
    have : star (v * (1 - p)) = 0 := by rw [mul_sub, mul_one, hvp, sub_self, star_zero]
    simpa [star_mul, hps] using this
  have hv_1p : v * (1 - p) = 0 := by rw [mul_sub, mul_one, hvp, sub_self]
  have h1q_v : (1 - q) * v = 0 := by rw [sub_mul, one_mul, hqv, sub_self]
  have hvs_1q : star v * (1 - q) = 0 := by
    have : star ((1 - q) * v) = 0 := by rw [h1q_v, star_zero]
    simpa [star_mul, hqs] using this
  have h1p_sq : (1 - p) * (1 - p) = 1 - p := (isStarProjection_one_sub hp).isIdempotentElem.eq
  have h1q_sq : (1 - q) * (1 - q) = 1 - q := (isStarProjection_one_sub hq).isIdempotentElem.eq
  have h1p_s : star (1 - p) = 1 - p := (isStarProjection_one_sub hp).isSelfAdjoint.star_eq
  have h1q_s : star (1 - q) = 1 - q := (isStarProjection_one_sub hq).isSelfAdjoint.star_eq
  let U : Mat (n + n) C :=
    (Matrix.fromBlocks v (1 - q) (1 - p) (star v)).reindex finSumFinEquiv finSumFinEquiv
  have hUstar : star U =
      (Matrix.fromBlocks (star v) (1 - p) (1 - q) v).reindex finSumFinEquiv finSumFinEquiv := by
    ext i j
    cases h1 : finSumFinEquiv.symm i <;> cases h2 : finSumFinEquiv.symm j <;>
      simp [U, Matrix.reindex_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_apply, h1, h2]
    · simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply] using
        congrFun (congrFun h1p_s _) _
    · simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply] using
        congrFun (congrFun h1q_s _) _
  have hUmem : U ∈ unitary (Mat (n + n) C) := by
    rw [Unitary.mem_iff, hUstar, reindex_finSumFinEquiv_mul, reindex_finSumFinEquiv_mul]
    constructor
    · rw [Matrix.fromBlocks_multiply]
      simp [hv1, hv2, h1p_v, hv_1p, h1q_v, hvs_1q, h1p_sq, h1q_sq, Matrix.fromBlocks_one]
    · rw [Matrix.fromBlocks_multiply]
      simp [hv1, hv2, h1p_v, hv_1p, h1q_v, hvs_1q, h1p_sq, h1q_sq, Matrix.fromBlocks_one]
  refine ⟨⟨U, hUmem⟩, ?_⟩
  change U * diagSum p 0 * star U = diagSum q 0
  rw [hUstar, diagSum, diagSum, reindex_finSumFinEquiv_mul, reindex_finSumFinEquiv_mul]
  congr 1
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  have h1pp : (1 - p) * p = 0 := by rw [sub_mul, one_mul, hp2, sub_self]
  have hp1p : p * (1 - p) = 0 := by rw [mul_sub, mul_one, hp2, sub_self]
  simp [hvp, hv2, h1pp, hv_1p]

/-- Infinitely stabilized projections `⋃_n P_n(A)`. -/
abbrev ProjInf (A : Type*) [Ring A] [StarRing A] :=
  Σ n : ℕ, { p : Mat n A // IsStarProjection p }

/-- Murray–von Neumann equivalence across matrix sizes (Rørdam Def. 2.2.1):
`p ∈ P_m(A)` and `q ∈ P_n(A)` satisfy `p ∼_0 q` iff there exists a rectangular matrix
`v ∈ M_{n, m}(A)` with `vᴴ * v = p` and `v * vᴴ = q`. -/
def ProjZeroEq {A : Type*} [Ring A] [StarRing A] (p q : ProjInf A) : Prop :=
  ∃ v : Matrix (Fin q.1) (Fin p.1) A,
    vᴴ * v = p.2.1 ∧ v * vᴴ = q.2.1

omit [Algebra ℂ A] in
lemma ProjZeroEq.refl (p : ProjInf A) : ProjZeroEq p p :=
  ⟨p.2.1,
    by rw [← Matrix.star_eq_conjTranspose, p.2.2.isSelfAdjoint.star_eq, p.2.2.isIdempotentElem.eq],
    by rw [← Matrix.star_eq_conjTranspose, p.2.2.isSelfAdjoint.star_eq, p.2.2.isIdempotentElem.eq]⟩

omit [Algebra ℂ A] in
lemma ProjZeroEq.symm {p q : ProjInf A} (h : ProjZeroEq p q) : ProjZeroEq q p := by
  obtain ⟨v, hv1, hv2⟩ := h
  exact ⟨vᴴ, by simpa [Matrix.conjTranspose_conjTranspose] using hv2,
             by simpa [Matrix.conjTranspose_conjTranspose] using hv1⟩

omit [Algebra ℂ A] in
lemma ProjZeroEq.trans {p q r : ProjInf A} (h1 : ProjZeroEq p q) (h2 : ProjZeroEq q r) :
    ProjZeroEq p r := by
  obtain ⟨v, hv1, hv2⟩ := h1
  obtain ⟨w, hw1, hw2⟩ := h2
  refine ⟨w * v, ?_, ?_⟩
  · calc (w * v)ᴴ * (w * v)
        = vᴴ * (wᴴ * w) * v := by simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = vᴴ * (v * vᴴ) * v := by rw [hw1, hv2]
      _ = (vᴴ * v) * (vᴴ * v) := by simp [Matrix.mul_assoc]
      _ = p.2.1 * p.2.1 := by rw [hv1]
      _ = p.2.1 := p.2.2.isIdempotentElem.eq
  · calc (w * v) * (w * v)ᴴ
        = w * (v * vᴴ) * wᴴ := by simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = w * (wᴴ * w) * wᴴ := by rw [hv2, hw1]
      _ = (w * wᴴ) * (w * wᴴ) := by simp [Matrix.mul_assoc]
      _ = r.2.1 * r.2.1 := by rw [hw2]
      _ = r.2.1 := r.2.2.isIdempotentElem.eq

omit [Algebra ℂ A] in
lemma ProjZeroEq.of_mvNEq {n : ℕ} {p q : Mat n A} (hp : IsStarProjection p)
    (hq : IsStarProjection q) (h : MvNEq p q) :
    ProjZeroEq ⟨n, p, hp⟩ ⟨n, q, hq⟩ := by
  obtain ⟨v, hv1, hv2⟩ := h
  exact ⟨v, by simpa [Matrix.star_eq_conjTranspose] using hv1,
            by simpa [Matrix.star_eq_conjTranspose] using hv2⟩

lemma ProjZeroEq.of_projHomotopic {C : Type*} [CStarAlgebra C] {n : ℕ} {p q : Mat n C}
    (hp : IsStarProjection p) (hq : IsStarProjection q) (h : ProjHomotopic p q) :
    ProjZeroEq ⟨n, p, hp⟩ ⟨n, q, hq⟩ := by
  let _ : PartialOrder C := CStarAlgebra.spectralOrder C
  let _ : StarOrderedRing C := CStarAlgebra.spectralOrderedRing C
  obtain ⟨γ, hγ⟩ := h
  let φ : Mat n C →⋆ₐ[ℂ] CStarMatrix (Fin n) (Fin n) C := (toCStarMatrix (n := n) (A := C)).toStarAlgHom
  have h' : ProjHomotopic (φ p) (φ q) :=
    ⟨{ toFun := fun t => φ (γ t)
       continuous_toFun := continuous_toCStarMatrix.comp γ.continuous
       source' := by simp [φ]
       target' := by simp [φ] },
     fun t => isStarProjection_map φ (hγ t)⟩
  obtain ⟨v, hv1, hv2⟩ := h'.mvNEq (isStarProjection_map φ hp)
  refine ProjZeroEq.of_mvNEq hp hq ⟨(toCStarMatrix (n := n) (A := C)).symm v, ?_, ?_⟩
  · simpa [φ, map_mul, map_star] using congrArg (toCStarMatrix (n := n) (A := C)).symm hv1
  · simpa [φ, map_mul, map_star] using congrArg (toCStarMatrix (n := n) (A := C)).symm hv2

/-- `ProjZeroEq` is an equivalence relation on `ProjInf A`. -/
def projZeroSetoid (A : Type*) [Ring A] [StarRing A] [Algebra ℂ A] : Setoid (ProjInf A) where
  r := ProjZeroEq
  iseqv := ⟨ProjZeroEq.refl, ProjZeroEq.symm, ProjZeroEq.trans⟩

end MatrixProjections

end TruthMines.Core.OperatorTheory.OperatorAlgebras.CStarKTheory
