module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import TruthMines.Core.OperatorTheory.OperatorAlgebras.Nuclearity.CPAP

/-!
# Operator systems, positive functional extension, and Arveson's Extension Theorem

This module proves Arveson's Extension Theorem (Arveson 1969, Theorem 1.2.3) for completely
positive maps from an arbitrary operator system `S` inside a unital C*-algebra `A` into bounded
operators on an arbitrary (possibly infinite-dimensional) complex Hilbert space `H`:

1. **Operator systems** (`OperatorSystem A`, `OperatorSystem.ofStarSubalgebra`) and positivity /
   complete positivity relative to `S` (`IsPositiveOnSystem`, `IsCPOnSystem`).
2. **Hahn–Banach positive functional extension** (`exists_positiveLinearMap_extension`): every
   positive linear functional on an operator system `S ⊆ A` extends to a positive linear functional
   `F : A →ₚ[ℂ] ℂ` with `F 1 = f 1`, reusing `exists_extension_norm_eq` and
   `ContinuousLinearMap.monotone_iff_opNorm_eq_map_one`.
3. **Finite-dimensional Arveson Extension Theorem** (`arveson_extension_matrix` and
   `arveson_extension_matrix_of_subalgebra`): via Choi's correspondence between CP maps
   `S → M_n(ℂ)` and positive linear functionals on `M_n(S) ⊆ M_n(A)`, every CP map
   `φ : S →ₗ[ℂ] CStarMatrix (Fin n) (Fin n) ℂ` extends to `Φ : A →CP CStarMatrix (Fin n) (Fin n) ℂ`
   with `Φ 1 = φ 1` (preserving both UCP and CPC).
4. **General Arveson Extension Theorem** (`arveson_extension`): for every complex Hilbert space `H`,
   every CP map `φ : S →ₗ[ℂ] (H →L[ℂ] H)` extends to `Φ : A →CP (H →L[ℂ] H)` with `Φ 1 = φ 1`
   (preserving both UCP and CPC), via finite-dimensional compressions,
   `arveson_extension_matrix`, Tychonoff compactness (`exists_clusterPt_of_compactSpace`), Riesz
   representation (`InnerProductSpace.toDual`), and `isCompletelyPositive_iff_sum_inner_nonneg`.

## References

* W. Arveson, *Subalgebras of C*-algebras*, Acta Math. 123 (1969), 141–224, Theorem 1.2.3.
* V. Paulsen, *Completely Bounded Maps and Operator Algebras*, Cambridge Univ. Press, 2002,
  Proposition 2.11, Theorem 6.1, and Theorem 7.5.
* N. P. Brown and N. Ozawa, *C*-Algebras and Finite-Dimensional Approximations*, Grad. Stud. Math.
  88, AMS, 2008, Theorem 1.5.10, Lemma 1.5.11, and Theorem 1.6.1.
-/

@[expose] public section

noncomputable section

open Complex Filter Topology
open scoped BigOperators ComplexOrder InnerProductSpace CStarAlgebra

namespace TruthMines.Core.OperatorTheory.OperatorAlgebras.Nuclearity

section OperatorSystemDef

/-- An **operator system** in a unital C*-algebra `A` is a `ℂ`-linear subspace containing `1` and
closed under the involution `star`. -/
structure OperatorSystem (A : Type*) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] where
  toSubmodule : Submodule ℂ A
  one_mem' : (1 : A) ∈ toSubmodule
  star_mem' : ∀ {a : A}, a ∈ toSubmodule → star a ∈ toSubmodule

namespace OperatorSystem

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

instance : SetLike (OperatorSystem A) A where
  coe S := S.toSubmodule
  coe_injective S T h := by
    cases S; cases T; congr; exact SetLike.coe_injective h

theorem one_mem (S : OperatorSystem A) : (1 : A) ∈ S.toSubmodule := S.one_mem'

theorem star_mem (S : OperatorSystem A) {a : A} (ha : a ∈ S.toSubmodule) :
    star a ∈ S.toSubmodule := S.star_mem' ha

/-- View a unital `*`-subalgebra of `A` as an operator system. -/
def ofStarSubalgebra (B : StarSubalgebra ℂ A) : OperatorSystem A where
  toSubmodule := B.toSubmodule
  one_mem' := B.one_mem
  star_mem' ha := B.star_mem' ha

/-- The `n × n` matrix amplification `M_n(S)` of an operator system `S ⊆ A`. -/
def matrix (n : ℕ) (S : OperatorSystem A) : OperatorSystem (CStarMatrix (Fin n) (Fin n) A) where
  toSubmodule :=
    { carrier := {M | ∀ i j : Fin n, M i j ∈ S.toSubmodule}
      add_mem' := fun hM hN i j => S.toSubmodule.add_mem (hM i j) (hN i j)
      zero_mem' := fun _ _ => S.toSubmodule.zero_mem
      smul_mem' := fun c _ hM i j => S.toSubmodule.smul_mem c (hM i j) }
  one_mem' i j := by
    rw [CStarMatrix.one_apply]
    split_ifs
    · exact S.one_mem
    · exact S.toSubmodule.zero_mem
  star_mem' hM i j := by
    rw [CStarMatrix.star_apply]
    exact S.star_mem (hM j i)

end OperatorSystem

end OperatorSystemDef

section PositiveExtension

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- A linear functional on an operator system `S ⊆ A` is **positive** if it sends elements that
are nonnegative in `A` to nonnegative complex numbers. -/
def IsPositiveOnSystem (S : OperatorSystem A) (f : S.toSubmodule →ₗ[ℂ] ℂ) : Prop :=
  ∀ x : S.toSubmodule, 0 ≤ (x : A) → 0 ≤ f x

private theorem selfAdjoint_bounds_in_cstar {h : A} (hh : IsSelfAdjoint h) :
    0 ≤ (‖h‖ : ℂ) • (1 : A) - h ∧ 0 ≤ (‖h‖ : ℂ) • (1 : A) + h := by
  have hsub_sa : IsSelfAdjoint ((‖h‖ : ℂ) • (1 : A) - h) := by
    rw [IsSelfAdjoint, star_sub, star_smul, star_one, hh.star_eq]
    simp
  have hadd_sa : IsSelfAdjoint ((‖h‖ : ℂ) • (1 : A) + h) := by
    rw [IsSelfAdjoint, star_add, star_smul, star_one, hh.star_eq]
    simp
  rcases subsingleton_or_nontrivial A with _ | _
  · exact ⟨by rw [Subsingleton.elim ((‖h‖ : ℂ) • (1 : A) - h) 0],
      by rw [Subsingleton.elim ((‖h‖ : ℂ) • (1 : A) + h) 0]⟩
  have hbound : ∀ μ ∈ spectrum ℝ h, |μ| ≤ ‖h‖ := fun μ hμ => by
    simpa [Real.norm_eq_abs] using spectrum.norm_le_norm_of_mem hμ
  constructor
  · rw [StarOrderedRing.nonneg_iff_spectrum_nonneg (R := ℝ) _ hsub_sa]
    intro r hr
    have hmem : ‖h‖ - r ∈ spectrum ℝ h := by
      rw [spectrum.mem_iff] at hr ⊢
      have heq : algebraMap ℝ A r - ((‖h‖ : ℂ) • (1 : A) - h) =
          -(algebraMap ℝ A (‖h‖ - r) - h) := by
        simp only [Algebra.algebraMap_eq_smul_one, sub_smul, Complex.coe_smul]
        abel
      rwa [heq, IsUnit.neg_iff] at hr
    linarith [(abs_le.mp (hbound (‖h‖ - r) hmem)).2]
  · rw [StarOrderedRing.nonneg_iff_spectrum_nonneg (R := ℝ) _ hadd_sa]
    intro r hr
    have hmem : r - ‖h‖ ∈ spectrum ℝ h := by
      rw [spectrum.mem_iff] at hr ⊢
      have heq : algebraMap ℝ A r - ((‖h‖ : ℂ) • (1 : A) + h) =
          algebraMap ℝ A (r - ‖h‖) - h := by
        simp only [Algebra.algebraMap_eq_smul_one, sub_smul, Complex.coe_smul]
        abel
      rwa [heq] at hr
    linarith [(abs_le.mp (hbound (r - ‖h‖) hmem)).1]

private theorem isPositiveOnSystem_selfAdjoint_real {S : OperatorSystem A}
    {f : S.toSubmodule →ₗ[ℂ] ℂ} (hf : IsPositiveOnSystem S f)
    (h : S.toSubmodule) (hh : IsSelfAdjoint (h : A)) :
    (f h).im = 0 ∧ |(f h).re| ≤ (f ⟨1, S.one_mem⟩).re * ‖(h : A)‖ := by
  obtain ⟨hpos1, hpos2⟩ := selfAdjoint_bounds_in_cstar hh
  let u1 : S.toSubmodule := (‖(h : A)‖ : ℂ) • ⟨1, S.one_mem⟩ - h
  let u2 : S.toSubmodule := (‖(h : A)‖ : ℂ) • ⟨1, S.one_mem⟩ + h
  have hf1 : 0 ≤ f u1 := hf u1 hpos1
  have hf2 : 0 ≤ f u2 := hf u2 hpos2
  have hf_one : 0 ≤ f ⟨1, S.one_mem⟩ := hf ⟨1, S.one_mem⟩ zero_le_one
  have h1_im : (f ⟨1, S.one_mem⟩).im = 0 := (Complex.nonneg_iff.mp hf_one).2.symm
  have hu1_eq : f u1 = ((‖(h : A)‖ : ℂ) * f ⟨1, S.one_mem⟩) - f h := by
    change f ((‖(h : A)‖ : ℂ) • ⟨1, S.one_mem⟩ - h) = _
    rw [map_sub, map_smul, smul_eq_mul]
  have hu2_eq : f u2 = ((‖(h : A)‖ : ℂ) * f ⟨1, S.one_mem⟩) + f h := by
    change f ((‖(h : A)‖ : ℂ) • ⟨1, S.one_mem⟩ + h) = _
    rw [map_add, map_smul, smul_eq_mul]
  have him1 := (Complex.nonneg_iff.mp hf1).2.symm
  have him2 := (Complex.nonneg_iff.mp hf2).2.symm
  have hre1 := (Complex.nonneg_iff.mp hf1).1
  have hre2 := (Complex.nonneg_iff.mp hf2).1
  rw [hu1_eq, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, h1_im] at him1
  rw [hu1_eq, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] at hre1
  rw [hu2_eq, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] at hre2
  refine ⟨by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩

private theorem isPositiveOnSystem_map_star {S : OperatorSystem A}
    {f : S.toSubmodule →ₗ[ℂ] ℂ} (hf : IsPositiveOnSystem S f) (x : S.toSubmodule) :
    f ⟨star (x : A), S.star_mem x.2⟩ = star (f x) := by
  let xs : S.toSubmodule := ⟨star (x : A), S.star_mem x.2⟩
  let h1 : S.toSubmodule := ((2⁻¹ : ℝ) : ℂ) • (x + xs)
  let h2 : S.toSubmodule := ((-Complex.I * (2⁻¹ : ℝ)) : ℂ) • (x - xs)
  have hh1_sa : IsSelfAdjoint (h1 : A) := by
    rw [IsSelfAdjoint]
    change star (((2⁻¹ : ℝ) : ℂ) • ((x : A) + star (x : A))) =
      ((2⁻¹ : ℝ) : ℂ) • ((x : A) + star (x : A))
    rw [star_smul, star_add, star_star, add_comm]
    simp
  have hh2_sa : IsSelfAdjoint (h2 : A) := by
    rw [IsSelfAdjoint]
    change star (((-Complex.I * (2⁻¹ : ℝ)) : ℂ) • ((x : A) - star (x : A))) =
      ((-Complex.I * (2⁻¹ : ℝ)) : ℂ) • ((x : A) - star (x : A))
    rw [star_smul, star_sub, star_star]
    simp [sub_eq_add_neg]; abel
  have hx_eq : x = h1 + Complex.I • h2 := by
    apply Subtype.ext
    change (x : A) = ((2⁻¹ : ℝ) : ℂ) • ((x : A) + star (x : A)) +
      Complex.I • (((-Complex.I * (2⁻¹ : ℝ)) : ℂ) • ((x : A) - star (x : A)))
    rw [smul_smul]
    have hc : Complex.I * (-Complex.I * (2⁻¹ : ℝ)) = ((2⁻¹ : ℝ) : ℂ) := by
      rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
    rw [hc, ← smul_add]
    have hadd : ((x : A) + star (x : A)) + ((x : A) - star (x : A)) = (2 : ℂ) • (x : A) := by
      rw [two_smul]; abel
    rw [hadd, smul_smul]
    norm_num
  have hxs_eq : xs = h1 - Complex.I • h2 := by
    apply Subtype.ext
    change star (x : A) = ((2⁻¹ : ℝ) : ℂ) • ((x : A) + star (x : A)) -
      Complex.I • (((-Complex.I * (2⁻¹ : ℝ)) : ℂ) • ((x : A) - star (x : A)))
    rw [smul_smul]
    have hc : Complex.I * (-Complex.I * (2⁻¹ : ℝ)) = ((2⁻¹ : ℝ) : ℂ) := by
      rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
    rw [hc, ← smul_sub]
    have hsub : ((x : A) + star (x : A)) - ((x : A) - star (x : A)) = (2 : ℂ) • star (x : A) := by
      rw [two_smul]; abel
    rw [hsub, smul_smul]
    norm_num
  have h1_im := (isPositiveOnSystem_selfAdjoint_real hf h1 hh1_sa).1
  have h2_im := (isPositiveOnSystem_selfAdjoint_real hf h2 hh2_sa).1
  have h1_star : star (f h1) = f h1 := Complex.conj_eq_iff_im.mpr h1_im
  have h2_star : star (f h2) = f h2 := Complex.conj_eq_iff_im.mpr h2_im
  have hx_f : f x = f h1 + Complex.I * f h2 := by
    rw [hx_eq, map_add]; congr 1; rw [map_smul, smul_eq_mul]
  have hxs_f : f xs = f h1 - Complex.I * f h2 := by
    rw [hxs_eq, map_sub]; congr 1; rw [map_smul, smul_eq_mul]
  change f xs = star (f x)
  rw [hxs_f, hx_f, star_add, star_mul', h1_star, h2_star]
  simp only [Complex.star_def, Complex.conj_I]
  ring

private theorem norm_map_le_of_isPositiveOnSystem {S : OperatorSystem A}
    {f : S.toSubmodule →ₗ[ℂ] ℂ} (hf : IsPositiveOnSystem S f) (x : S.toSubmodule) :
    ‖f x‖ ≤ (f ⟨1, S.one_mem⟩).re * ‖(x : A)‖ := by
  by_cases hfx : f x = 0
  · rw [hfx, norm_zero]
    exact mul_nonneg (Complex.nonneg_iff.mp (hf ⟨1, S.one_mem⟩ zero_le_one)).1 (norm_nonneg _)
  · have hpos : 0 < ‖f x‖ := norm_pos_iff.mpr hfx
    let θ : ℂ := star (f x) / (‖f x‖ : ℂ)
    have hθ_norm : ‖θ‖ = 1 := by
      simp only [θ, norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg hpos.le]
      exact div_self hpos.ne'
    have hθ_mul : θ * f x = (‖f x‖ : ℂ) := by
      simp only [θ, div_mul_eq_mul_div, Complex.star_def, Complex.conj_mul']
      have hne : (‖f x‖ : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
      rw [sq, mul_div_cancel_right₀ _ hne]
    let y : S.toSubmodule := θ • x
    let ys : S.toSubmodule := ⟨star (y : A), S.star_mem y.2⟩
    let h : S.toSubmodule := ((2⁻¹ : ℝ) : ℂ) • (y + ys)
    have hh_sa : IsSelfAdjoint (h : A) := by
      rw [IsSelfAdjoint]
      change star (((2⁻¹ : ℝ) : ℂ) • ((y : A) + star (y : A))) =
        ((2⁻¹ : ℝ) : ℂ) • ((y : A) + star (y : A))
      rw [star_smul, star_add, star_star, add_comm]
      simp
    have hfh : f h = (‖f x‖ : ℂ) := by
      have hfy : f y = (‖f x‖ : ℂ) := by
        simp only [y, map_smul, smul_eq_mul, hθ_mul]
      have hfys : f ys = (‖f x‖ : ℂ) := by
        rw [isPositiveOnSystem_map_star hf y, hfy]
        simp
      simp only [h, map_smul, map_add, smul_eq_mul, hfy, hfys]
      push_cast; ring
    have hh_norm : ‖(h : A)‖ ≤ ‖(x : A)‖ := by
      have hy_norm : ‖(y : A)‖ = ‖(x : A)‖ := by
        change ‖θ • (x : A)‖ = ‖(x : A)‖
        rw [norm_smul, hθ_norm, one_mul]
      change ‖((2⁻¹ : ℝ) : ℂ) • ((y : A) + star (y : A))‖ ≤ ‖(x : A)‖
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      calc (2⁻¹ : ℝ) * ‖(y : A) + star (y : A)‖
          ≤ (2⁻¹ : ℝ) * (‖(y : A)‖ + ‖star (y : A)‖) :=
            mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
        _ = (2⁻¹ : ℝ) * (‖(x : A)‖ + ‖(x : A)‖) := by rw [norm_star, hy_norm]
        _ = ‖(x : A)‖ := by ring
    have hbd := (isPositiveOnSystem_selfAdjoint_real hf h hh_sa).2
    rw [hfh, Complex.ofReal_re, abs_of_nonneg hpos.le] at hbd
    exact hbd.trans (mul_le_mul_of_nonneg_left hh_norm
      (Complex.nonneg_iff.mp (hf ⟨1, S.one_mem⟩ zero_le_one)).1)

/-- **Hahn–Banach positive functional extension** (Paulsen Proposition 2.11 / Brown–Ozawa
Lemma 1.5.11): every positive linear functional on an operator system `S ⊆ A` extends to a
positive linear functional `F : A →ₚ[ℂ] ℂ` with `F 1 = f 1`. -/
theorem exists_positiveLinearMap_extension (S : OperatorSystem A)
    (f : S.toSubmodule →ₗ[ℂ] ℂ) (hf : IsPositiveOnSystem S f) :
    ∃ F : A →ₚ[ℂ] ℂ, ∀ x : S.toSubmodule, F x = f x := by
  let fCLM : S.toSubmodule →L[ℂ] ℂ :=
    f.mkContinuous (f ⟨1, S.one_mem⟩).re (norm_map_le_of_isPositiveOnSystem hf)
  obtain ⟨G, hG_ext, hG_norm⟩ := exists_extension_norm_eq S.toSubmodule fCLM
  have hf1_nn : 0 ≤ f ⟨1, S.one_mem⟩ := hf ⟨1, S.one_mem⟩ zero_le_one
  have hG1 : G 1 = f ⟨1, S.one_mem⟩ := by
    exact hG_ext ⟨1, S.one_mem⟩
  have hnorm_eq : (‖G‖ : ℂ) = G 1 := by
    rcases subsingleton_or_nontrivial A with _ | _
    · have hG0 : G = 0 := Subsingleton.elim _ _
      simp [hG0]
    · have hle : ‖G‖ ≤ (f ⟨1, S.one_mem⟩).re :=
        hG_norm.le.trans (LinearMap.mkContinuous_norm_le _
          (Complex.nonneg_iff.mp hf1_nn).1 _)
      have hge : (f ⟨1, S.one_mem⟩).re ≤ ‖G‖ := by
        have h := G.le_opNorm 1
        rw [hG1, norm_one, mul_one] at h
        have hre_eq : (f ⟨1, S.one_mem⟩).re = ‖f ⟨1, S.one_mem⟩‖ := by
          have : f ⟨1, S.one_mem⟩ = ((f ⟨1, S.one_mem⟩).re : ℂ) :=
            Complex.ext rfl (by simp [(Complex.nonneg_iff.mp hf1_nn).2.symm])
          conv_rhs => rw [this]
          rw [Complex.norm_real, Real.norm_of_nonneg (Complex.nonneg_iff.mp hf1_nn).1]
        linarith
      have hn : ‖G‖ = (f ⟨1, S.one_mem⟩).re := le_antisymm hle hge
      rw [hG1, hn]
      exact Complex.ext rfl (by simp [(Complex.nonneg_iff.mp hf1_nn).2.symm])
  have hmono : Monotone G :=
    (ContinuousLinearMap.monotone_iff_opNorm_eq_map_one (f := G)).mpr hnorm_eq
  exact ⟨toPositiveLinearMap hmono, fun x => hG_ext x⟩

end PositiveExtension

section ArvesonTheorem

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- A linear map `φ : S →ₗ[ℂ] B` from an operator system `S ⊆ A` into a unital C*-algebra `B` is
**completely positive on `S`** if every matrix amplification preserves positivity of matrices with
entries in `S`. -/
def IsCPOnSystem {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (S : OperatorSystem A) (φ : S.toSubmodule →ₗ[ℂ] B) : Prop :=
  ∀ (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) A) (hM : ∀ i j, M i j ∈ S.toSubmodule),
    0 ≤ M → 0 ≤ CStarMatrix.ofMatrix (fun i j => φ ⟨M i j, hM i j⟩)

/-- **Finite-dimensional Arveson Extension Theorem** (Arveson 1969, Theorem 1.2.3; Paulsen
Theorem 6.1; Brown–Ozawa Theorem 1.5.10 & Proposition 1.5.12): every completely positive linear map
`φ : S →ₗ[ℂ] M_n(ℂ)` on an operator system `S ⊆ A` extends to a completely positive map
`Φ : A →CP M_n(ℂ)` (hence automatically preserving `Φ 1 = φ 1`, UCP, and CPC). -/
theorem arveson_extension_matrix (S : OperatorSystem A) (n : ℕ)
    (φ : S.toSubmodule →ₗ[ℂ] CStarMatrix (Fin n) (Fin n) ℂ)
    (hφ : IsCPOnSystem S φ) :
    ∃ Φ : A →CP CStarMatrix (Fin n) (Fin n) ℂ, ∀ x : S.toSubmodule, Φ x = φ x := by
  by_cases hn : n = 0
  · subst hn
    have hsub0 : Subsingleton (CStarMatrix (Fin 0) (Fin 0) ℂ) :=
      ⟨fun M N => CStarMatrix.ext fun i _ => i.elim0⟩
    exact ⟨cpZero A _, fun _ => hsub0.elim _ _⟩
  let s₀ : (S.matrix n).toSubmodule →ₗ[ℂ] ℂ :=
    { toFun := fun M => ∑ i : Fin n, ∑ j : Fin n, φ ⟨M.1 i j, M.2 i j⟩ i j
      map_add' := fun M N => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        have harg : (⟨(M + N).1 i j, (M + N).2 i j⟩ : S.toSubmodule) =
            ⟨M.1 i j, M.2 i j⟩ + ⟨N.1 i j, N.2 i j⟩ := Subtype.ext rfl
        rw [harg, map_add]; rfl
      map_smul' := fun c M => by
        simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        have harg : (⟨(c • M).1 i j, (c • M).2 i j⟩ : S.toSubmodule) =
            c • ⟨M.1 i j, M.2 i j⟩ := Subtype.ext rfl
        rw [harg, map_smul]; rfl }
  have hs₀_pos : IsPositiveOnSystem (S.matrix n) s₀ := by
    intro M hM
    have hN : 0 ≤ CStarMatrix.ofMatrix (fun i j => φ ⟨M.1 i j, M.2 i j⟩) := hφ n M.1 M.2 hM
    let N' : CStarMatrix (Fin n × Fin n) (Fin n × Fin n) ℂ :=
      cstarMatrixNestedEquiv n n ℂ (CStarMatrix.ofMatrix fun i j => φ ⟨M.1 i j, M.2 i j⟩)
    have hN' : 0 ≤ N' := map_nonneg _ hN
    let peq := cstarMatrixProdEquiv n n
    have hN'' : 0 ≤ peq.symm N' := map_nonneg _ hN'
    let e : Fin n × Fin n → ℂ := fun p => if p.1 = p.2 then 1 else 0
    have hquad' := (cstarMatrix_complex_nonneg_iff (peq.symm N')).mp hN'' (e ∘ finProdFinEquiv.symm)
    have hquad : 0 ≤ ∑ p : Fin n × Fin n, ∑ q : Fin n × Fin n, star (e p) * N' p q * e q := by
      have hre : ∑ a : Fin (n * n), ∑ b : Fin (n * n),
          star (e (finProdFinEquiv.symm a)) * (peq.symm N') a b * e (finProdFinEquiv.symm b) =
          ∑ p : Fin n × Fin n, ∑ q : Fin n × Fin n, star (e p) * N' p q * e q := by
        rw [← Equiv.sum_comp finProdFinEquiv.symm]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [← Equiv.sum_comp finProdFinEquiv.symm]
        refine Finset.sum_congr rfl fun q _ => ?_
        have hmat : (peq.symm N') p q = N' (finProdFinEquiv.symm p) (finProdFinEquiv.symm q) := by
          simp [peq, cstarMatrixProdEquiv]
          rfl
        rw [hmat]
      exact hre ▸ hquad'
    have hrew : ∑ p : Fin n × Fin n, ∑ q : Fin n × Fin n, star (e p) * N' p q * e q = s₀ M := by
      simp only [Fintype.sum_prod_type, s₀, LinearMap.coe_mk, AddHom.coe_mk]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_eq_single j]
        · simp only [e, ite_true, star_one, one_mul, mul_one]
          rfl
        · intro s _ hs; simp [e, Ne.symm hs]
        · intro h; exact absurd (Finset.mem_univ j) h
      · intro r _ hr
        exact Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun s _ => by simp [e, Ne.symm hr]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [← hrew]
    exact hquad
  obtain ⟨s, hs_ext⟩ := exists_positiveLinearMap_extension (S.matrix n) s₀ hs₀_pos
  let Φlin : A →ₗ[ℂ] CStarMatrix (Fin n) (Fin n) ℂ :=
    { toFun := fun a => CStarMatrix.ofMatrix fun i j =>
        s (CStarMatrix.ofMatrix (Matrix.single i j a))
      map_add' := fun a b => by
        ext i j
        have h : CStarMatrix.ofMatrix (Matrix.single i j (a + b)) =
            CStarMatrix.ofMatrix (Matrix.single i j a) +
            CStarMatrix.ofMatrix (Matrix.single i j b) := by
          ext p q; simp [Matrix.single_apply]; split_ifs <;> simp
        change s _ = s _ + s _
        rw [h, map_add]
      map_smul' := fun c a => by
        ext i j
        have h : CStarMatrix.ofMatrix (Matrix.single i j (c • a)) =
            c • CStarMatrix.ofMatrix (Matrix.single i j a) := by
          ext p q; simp [Matrix.single_apply]
        change s _ = c * s _
        rw [h, map_smul, smul_eq_mul] }
  have hΦ_cp : ∀ (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) A), 0 ≤ M → 0 ≤ M.map Φlin := by
    intro k M hM
    let e := cstarMatrixNestedEquiv k n ℂ
    let peq := (cstarMatrixProdEquiv k n).symm
    rw [← starAlgHom_map_nonneg_iff_of_injective (peq.toStarAlgHom.comp e.toStarAlgHom)
      (peq.injective.comp e.injective), cstarMatrix_complex_nonneg_iff]
    intro z'
    let z : Fin k × Fin n → ℂ := fun p => z' (finProdFinEquiv p)
    suffices hgoal : 0 ≤ ∑ p : Fin k × Fin n, ∑ q : Fin k × Fin n,
        star (z p) * e (M.map Φlin) p q * z q by
      have hre : ∑ a : Fin (k * n), ∑ b : Fin (k * n),
          star (z' a) * peq (e (M.map Φlin)) a b * z' b =
          ∑ p : Fin k × Fin n, ∑ q : Fin k × Fin n,
            star (z p) * e (M.map Φlin) p q * z q := by
        rw [← Equiv.sum_comp finProdFinEquiv]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [← Equiv.sum_comp finProdFinEquiv]
        refine Finset.sum_congr rfl fun q _ => ?_
        have hmat : (peq (e (M.map Φlin))) (finProdFinEquiv p) (finProdFinEquiv q) =
            e (M.map Φlin) p q := by
          change (e (M.map Φlin)) (finProdFinEquiv.symm (finProdFinEquiv p))
            (finProdFinEquiv.symm (finProdFinEquiv q)) = e (M.map Φlin) p q
          simp
        rw [hmat]
      exact hre.symm ▸ hgoal
    have hcl : M ∈ AddSubmonoid.closure
        (Set.range fun R : CStarMatrix (Fin k) (Fin k) A => star R * R) :=
      StarOrderedRing.nonneg_iff.mp hM
    have hrew_sum : ∀ N : CStarMatrix (Fin k) (Fin k) A,
        ∑ p : Fin k × Fin n, ∑ q : Fin k × Fin n,
          star (z p) * e (N.map Φlin) p q * z q =
        s (CStarMatrix.ofMatrix fun i j =>
          ∑ p : Fin k, ∑ q : Fin k, (star (z (p, i)) * z (q, j)) • N p q) := by
      intro N
      have hs_eq : CStarMatrix.ofMatrix (fun i j : Fin n =>
          ∑ p : Fin k, ∑ q : Fin k, (star (z (p, i)) * z (q, j)) • N p q) =
          ∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin k, ∑ q : Fin k,
            (star (z (p, i)) * z (q, j)) • CStarMatrix.ofMatrix (Matrix.single i j (N p q)) := by
        ext r t
        have hsum_mat : ∀ {ι : Type} (S : Finset ι) (f : ι → CStarMatrix (Fin n) (Fin n) A),
            (∑ x ∈ S, f x) r t = ∑ x ∈ S, f x r t := by
          intro ι S f
          induction S using Finset.cons_induction with
          | empty => rfl
          | cons a S ha ih =>
            rw [Finset.sum_cons, Finset.sum_cons]
            exact congr_arg (f a r t + ·) ih
        refine Eq.symm ?_
        change (∑ i, ∑ j, ∑ p, ∑ q, (star (z (p, i)) * z (q, j)) •
            CStarMatrix.ofMatrix (Matrix.single i j (N p q))) r t =
          ∑ p, ∑ q, (star (z (p, r)) * z (q, t)) • N p q
        simp only [hsum_mat, CStarMatrix.smul_apply]
        rw [Finset.sum_eq_single r]
        · rw [Finset.sum_eq_single t]
          · simp
          · intro j _ hj
            exact Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => by
              simp [hj]
          · intro h; exact absurd (Finset.mem_univ t) h
        · intro i _ hi
          exact Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun p _ =>
            Finset.sum_eq_zero fun q _ => by simp [hi]
        · intro h; exact absurd (Finset.mem_univ r) h
      rw [hs_eq, map_sum]
      simp_rw [map_sum, map_smul, smul_eq_mul, Fintype.sum_prod_type]
      calc ∑ p : Fin k, ∑ i : Fin n, ∑ q : Fin k, ∑ j : Fin n,
            star (z (p, i)) * s (CStarMatrix.ofMatrix (Matrix.single i j (N p q))) * z (q, j)
          = ∑ i : Fin n, ∑ p : Fin k, ∑ q : Fin k, ∑ j : Fin n,
            star (z (p, i)) * s (CStarMatrix.ofMatrix (Matrix.single i j (N p q))) * z (q, j) :=
            Finset.sum_comm
        _ = ∑ i : Fin n, ∑ p : Fin k, ∑ j : Fin n, ∑ q : Fin k,
            star (z (p, i)) * s (CStarMatrix.ofMatrix (Matrix.single i j (N p q))) * z (q, j) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin k, ∑ q : Fin k,
            star (z (p, i)) * s (CStarMatrix.ofMatrix (Matrix.single i j (N p q))) * z (q, j) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin k, ∑ q : Fin k,
            star (z (p, i)) * z (q, j) * s (CStarMatrix.ofMatrix (Matrix.single i j (N p q))) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [hrew_sum M]
    refine map_nonneg s ?_
    let i0 : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
    clear hM
    induction hcl using AddSubmonoid.closure_induction with
    | mem _ hmem =>
      obtain ⟨R, rfl⟩ := hmem
      let Crow : Fin k → CStarMatrix (Fin n) (Fin n) A := fun l =>
        CStarMatrix.ofMatrix fun r i =>
          if r = i0 then ∑ p : Fin k, z (p, i) • R l p else 0
      have hmat : CStarMatrix.ofMatrix (fun i j : Fin n =>
          ∑ p : Fin k, ∑ q : Fin k, (star (z (p, i)) * z (q, j)) • (star R * R) p q) =
          ∑ l : Fin k, star (Crow l) * Crow l := by
        ext i j
        have hlhs : (CStarMatrix.ofMatrix (fun i j : Fin n =>
            ∑ p : Fin k, ∑ q : Fin k, (star (z (p, i)) * z (q, j)) • (star R * R) p q)) i j =
            ∑ p : Fin k, ∑ q : Fin k, (star (z (p, i)) * z (q, j)) • (star R * R) p q :=
          congr_fun CStarMatrix.ofMatrix_apply j
        rw [hlhs]
        have hsum_rhs : (∑ l : Fin k, star (Crow l) * Crow l) i j =
            ∑ l : Fin k, (star (Crow l) * Crow l) i j := by
          induction (Finset.univ : Finset (Fin k)) using Finset.cons_induction with
          | empty => rfl
          | cons a S ha ih =>
            rw [Finset.sum_cons, Finset.sum_cons]
            exact congr_arg ((star (Crow a) * Crow a) i j + ·) ih
        rw [hsum_rhs]
        have hterm : ∀ l : Fin k,
            (star (Crow l) * Crow l) i j =
            ∑ p : Fin k, ∑ q : Fin k,
              (star (z (p, i)) * z (q, j)) • (star (R l p) * R l q) := by
          intro l
          rw [CStarMatrix.mul_apply, Finset.sum_eq_single i0]
          · change star (if i0 = i0 then ∑ p : Fin k, z (p, i) • R l p else 0) *
              (if i0 = i0 then ∑ q : Fin k, z (q, j) • R l q else 0) = _
            simp only [ite_true, star_sum, Finset.sum_mul, Finset.mul_sum, star_smul,
              smul_mul_assoc, mul_smul_comm]
            simp_rw [Finset.smul_sum, smul_smul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
            rw [mul_comm]
          · intro r _ hr
            change star (if r = i0 then _ else 0) * (if r = i0 then _ else 0) = 0
            simp [hr]
          · intro h; exact absurd (Finset.mem_univ i0) h
        simp_rw [hterm]
        have hmul : ∀ p q : Fin k, (star R * R) p q = ∑ l : Fin k, star (R l p) * R l q :=
          fun p q => by
            rw [CStarMatrix.mul_apply]
            exact Finset.sum_congr rfl fun l _ => by rw [CStarMatrix.star_apply]
        simp_rw [hmul, Finset.smul_sum]
        calc ∑ p : Fin k, ∑ q : Fin k, ∑ l : Fin k,
              (star (z (p, i)) * z (q, j)) • (star (R l p) * R l q)
            = ∑ p : Fin k, ∑ l : Fin k, ∑ q : Fin k,
              (star (z (p, i)) * z (q, j)) • (star (R l p) * R l q) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ l : Fin k, ∑ p : Fin k, ∑ q : Fin k,
              (star (z (p, i)) * z (q, j)) • (star (R l p) * R l q) := Finset.sum_comm
      rw [hmat]
      exact Finset.sum_nonneg fun l _ => star_mul_self_nonneg _
    | zero =>
      have : CStarMatrix.ofMatrix (fun i j : Fin n =>
          ∑ p : Fin k, ∑ q : Fin k, (star (z (p, i)) * z (q, j)) • (0 : CStarMatrix (Fin k) (Fin k) A) p q) = 0 := by
        ext i j; change ∑ p : Fin k, ∑ q : Fin k,
          (star (z (p, i)) * z (q, j)) • (0 : A) = 0; simp
      rw [this]
    | add X Y _ _ hX hY =>
      have hadd : CStarMatrix.ofMatrix (fun i j : Fin n =>
          ∑ p : Fin k, ∑ q : Fin k, (star (z (p, i)) * z (q, j)) • (X + Y) p q) =
          CStarMatrix.ofMatrix (fun i j : Fin n =>
            ∑ p : Fin k, ∑ q : Fin k, (star (z (p, i)) * z (q, j)) • X p q) +
          CStarMatrix.ofMatrix (fun i j : Fin n =>
            ∑ p : Fin k, ∑ q : Fin k, (star (z (p, i)) * z (q, j)) • Y p q) := by
        ext i j
        change ∑ p : Fin k, ∑ q : Fin k, (star (z (p, i)) * z (q, j)) • (X p q + Y p q) =
          (∑ p : Fin k, ∑ q : Fin k, (star (z (p, i)) * z (q, j)) • X p q) +
          (∑ p : Fin k, ∑ q : Fin k, (star (z (p, i)) * z (q, j)) • Y p q)
        simp [smul_add, Finset.sum_add_distrib]
      rw [hadd]
      exact add_nonneg hX hY
  refine ⟨{ toLinearMap := Φlin, map_cstarMatrix_nonneg' := hΦ_cp }, fun x => ?_⟩
  ext i j
  change s (CStarMatrix.ofMatrix (Matrix.single i j x.1)) = φ x i j
  have hmem : CStarMatrix.ofMatrix (Matrix.single i j x.1) ∈ (S.matrix n).toSubmodule := by
    intro p q
    change Matrix.single i j x.1 p q ∈ S.toSubmodule
    simp only [Matrix.single_apply]
    split_ifs
    · exact x.2
    · exact S.toSubmodule.zero_mem
  rw [hs_ext ⟨CStarMatrix.ofMatrix (Matrix.single i j x.1), hmem⟩]
  change ∑ p : Fin n, ∑ q : Fin n, φ ⟨Matrix.single i j x.1 p q, hmem p q⟩ p q = φ x i j
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · have : (⟨Matrix.single i j x.1 i j, hmem i j⟩ : S.toSubmodule) = x :=
        Subtype.ext (by simp)
      rw [this]
    · intro q _ hq
      have : (⟨Matrix.single i j x.1 i q, hmem i q⟩ : S.toSubmodule) = 0 :=
        Subtype.ext (by simp [Matrix.single, hq.symm])
      rw [this, map_zero]; rfl
    · intro h; exact absurd (Finset.mem_univ j) h
  · intro p _ hp
    exact Finset.sum_eq_zero fun q _ => by
      have : (⟨Matrix.single i j x.1 p q, hmem p q⟩ : S.toSubmodule) = 0 :=
        Subtype.ext (by simp [Matrix.single, hp.symm])
      rw [this, map_zero]; rfl
  · intro h; exact absurd (Finset.mem_univ i) h

/-- Corollary of `arveson_extension_matrix` for a unital `*`-subalgebra `B ⊆ A`. -/
theorem arveson_extension_matrix_of_subalgebra (B : StarSubalgebra ℂ A)
    [IsClosed (B : Set A)] [PartialOrder B] [StarOrderedRing B] (n : ℕ)
    (φ : B →CP CStarMatrix (Fin n) (Fin n) ℂ) :
    ∃ Φ : A →CP CStarMatrix (Fin n) (Fin n) ℂ, ∀ b : B, Φ b = φ b := by
  let S := OperatorSystem.ofStarSubalgebra B
  have hcp : IsCPOnSystem S φ.toLinearMap := by
    intro k M hM hM_nonneg
    let MB : CStarMatrix (Fin k) (Fin k) B := CStarMatrix.ofMatrix fun i j => ⟨M i j, hM i j⟩
    have hMB_nonneg : 0 ≤ MB :=
      (starAlgHom_map_nonneg_iff_of_injective
        (cstarMatrixMapStarAlgHom k B.subtype) (fun X Y h => by
          exact CStarMatrix.ext fun i j => Subtype.ext (congr_arg (fun N => N i j) h))).mp hM_nonneg
    exact φ.map_cstarMatrix_nonneg' k MB hMB_nonneg
  exact arveson_extension_matrix S n φ.toLinearMap hcp

private def complexMatrixToCLM (d : ℕ) :
    CStarMatrix (Fin d) (Fin d) ℂ ≃⋆ₐ[ℂ]
      (PiLp 2 (fun _ : Fin d => ℂ) →L[ℂ] PiLp 2 (fun _ : Fin d => ℂ)) :=
  (StarAlgEquiv.ofBijective
    (cstarMatrixMapStarAlgHom d complexToCLMStarAlgHom)
    ⟨fun M₁ M₂ h => by
        ext i j
        have := congr_arg (fun N => N i j (1 : ℂ)) h
        simpa [complexToCLMStarAlgHom] using this,
      fun T => ⟨CStarMatrix.ofMatrix fun i j => T i j 1, by
        apply CStarMatrix.ext; intro i j
        apply ContinuousLinearMap.ext; intro z
        change T i j 1 * z = T i j z
        rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]⟩⟩).trans
    (cstarMatrixCLMEquiv d ℂ)

private theorem finiteDimExtension (S : OperatorSystem A)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (φ : S.toSubmodule →ₗ[ℂ] (H →L[ℂ] H)) (hφ : IsCPOnSystem S φ)
    (F : {F : Submodule ℂ H // FiniteDimensional ℂ F}) :
    ∃ Ψ : A →CP (H →L[ℂ] H),
      (∀ (a : A), ‖Ψ a‖ ≤ ‖φ ⟨1, S.one_mem⟩‖ * ‖a‖) ∧
      (∀ (a : S.toSubmodule) (x y : H), x ∈ F.1 → y ∈ F.1 →
        ⟪x, Ψ a y⟫_ℂ = ⟪x, φ a y⟫_ℂ) := by
  have : FiniteDimensional ℂ F.1 := F.2
  have : CompleteSpace F.1 := FiniteDimensional.complete ℂ F.1
  let d : ℕ := Module.finrank ℂ F.1
  let bF : OrthonormalBasis (Fin d) ℂ F.1 := stdOrthonormalBasis ℂ F.1
  let U : PiLp 2 (fun _ : Fin d => ℂ) ≃ₗᵢ[ℂ] F.1 := bF.repr.symm
  let V : PiLp 2 (fun _ : Fin d => ℂ) →L[ℂ] H := F.1.subtypeL.comp U.toContinuousLinearMap
  have hV_iso : Isometry V := F.1.subtypeₗᵢ.isometry.comp U.isometry
  have hV_norm : ‖V‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound V zero_le_one fun v => by
    rw [one_mul, hV_iso.norm_map_of_map_zero (map_zero V)]
  have hV_mem : ∀ v, V v ∈ F.1 := fun v => (U v).2
  have hproj_eq : ∀ w : H, V (V.adjoint w) = F.1.starProjection w := by
    intro w
    refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero (hV_mem _) ?_).symm
    intro z hz
    let u := U.symm ⟨z, hz⟩
    have hu : V u = z := by simp [V, u]
    have hV_inner : ∀ a b, ⟪V a, V b⟫_ℂ = ⟪a, b⟫_ℂ := fun a b =>
      (F.1.subtypeₗᵢ.comp U.toLinearIsometry).inner_map_map a b
    rw [← hu, inner_sub_left, hV_inner (V.adjoint w) u,
      ContinuousLinearMap.adjoint_inner_left, sub_self]
  let compress : S.toSubmodule →ₗ[ℂ]
      (PiLp 2 (fun _ : Fin d => ℂ) →L[ℂ] PiLp 2 (fun _ : Fin d => ℂ)) :=
    { toFun := fun a => V.adjoint.comp ((φ a).comp V)
      map_add' := fun a b => by apply ContinuousLinearMap.ext; intro v; simp
      map_smul' := fun c a => by apply ContinuousLinearMap.ext; intro v; simp }
  let φF : S.toSubmodule →ₗ[ℂ] CStarMatrix (Fin d) (Fin d) ℂ :=
    (complexMatrixToCLM d).symm.toAlgEquiv.toLinearMap.comp compress
  have hφF_cp : IsCPOnSystem S φF := by
    intro k M hM hM_nonneg
    have hpos : 0 ≤ (CStarMatrix.ofMatrix fun i j => φ ⟨M i j, hM i j⟩) := hφ k M hM hM_nonneg
    rw [← starAlgHom_map_nonneg_iff_of_injective
      (cstarMatrixMapStarAlgHom k (complexMatrixToCLM d).toStarAlgHom)
      (fun X Y h =>
        CStarMatrix.ext fun i j =>
          (complexMatrixToCLM d).injective (congr_arg (fun N => N i j) h))]
    rw [cstarMatrix_clm_nonneg_iff]
    intro v
    have hquad := (cstarMatrix_clm_nonneg_iff _).mp hpos (fun i => V (v i))
    convert hquad using 2 with i
    refine Finset.sum_congr rfl fun j _ => ?_
    have heval : (cstarMatrixMapStarAlgHom k (complexMatrixToCLM d).toStarAlgHom
        (CStarMatrix.ofMatrix fun r s => φF ⟨M r s, hM r s⟩)) i j =
        V.adjoint.comp ((φ ⟨M i j, hM i j⟩).comp V) := by
      change (complexMatrixToCLM d) ((complexMatrixToCLM d).symm _) = _
      exact (complexMatrixToCLM d).apply_symm_apply _
    rw [heval, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_right]
    rfl
  obtain ⟨ΦF, hΦF_ext⟩ := arveson_extension_matrix S d φF hφF_cp
  let Ψ : A →CP (H →L[ℂ] H) :=
    cpComp (cpOfStarAlgHom (StarAlgHom.id ℂ _))
      { toLinearMap :=
          { toFun := fun a => V.comp ((complexMatrixToCLM d (ΦF a)).comp V.adjoint)
            map_add' := fun a b => by ext w; simp
            map_smul' := fun c a => by ext w; simp }
        map_cstarMatrix_nonneg' := fun k M hM => by
          rw [cstarMatrix_clm_nonneg_iff]
          intro v
          have h1 : 0 ≤ cstarMatrixMapStarAlgHom k (complexMatrixToCLM d).toStarAlgHom (M.map ΦF) :=
            map_nonneg _ (ΦF.map_cstarMatrix_nonneg' k M hM)
          have hquad := (cstarMatrix_clm_nonneg_iff _).mp h1 (fun i => V.adjoint (v i))
          convert hquad using 2 with i
          refine Finset.sum_congr rfl fun j _ => ?_
          change ⟪v i, V ((complexMatrixToCLM d (ΦF (M i j))) (V.adjoint (v j)))⟫_ℂ =
            ⟪V.adjoint (v i), (complexMatrixToCLM d (ΦF (M i j))) (V.adjoint (v j))⟫_ℂ
          exact (ContinuousLinearMap.adjoint_inner_left V _ (v i)).symm }
  refine ⟨Ψ, ?_, ?_⟩
  · intro a
    have h1 := cpMap_norm_apply_le_norm_one_mul Ψ a
    have hΨ1_norm : ‖Ψ 1‖ ≤ ‖φ ⟨1, S.one_mem⟩‖ := by
      have hΨ1 : Ψ 1 = V.comp (V.adjoint.comp ((φ ⟨1, S.one_mem⟩).comp (V.comp V.adjoint))) := by
        change V.comp ((complexMatrixToCLM d (ΦF 1)).comp V.adjoint) = _
        rw [hΦF_ext ⟨1, S.one_mem⟩]
        change V.comp (((complexMatrixToCLM d) ((complexMatrixToCLM d).symm _)).comp V.adjoint) = _
        rw [(complexMatrixToCLM d).apply_symm_apply]
        ext w; rfl
      rw [hΨ1]
      have hVa_norm : ‖V.adjoint‖ ≤ 1 := by
        rwa [LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint]
      calc ‖V.comp (V.adjoint.comp ((φ ⟨1, S.one_mem⟩).comp (V.comp V.adjoint)))‖
          ≤ ‖V‖ * ‖V.adjoint.comp ((φ ⟨1, S.one_mem⟩).comp (V.comp V.adjoint))‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ 1 * (‖V.adjoint‖ * (‖φ ⟨1, S.one_mem⟩‖ * (‖V‖ * ‖V.adjoint‖))) := by
            gcongr
            exact (ContinuousLinearMap.opNorm_comp_le _ _).trans <| by
              gcongr
              exact (ContinuousLinearMap.opNorm_comp_le _ _).trans <| by
                gcongr
                exact ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ 1 * (1 * (‖φ ⟨1, S.one_mem⟩‖ * (1 * 1))) := by gcongr
        _ = ‖φ ⟨1, S.one_mem⟩‖ := by ring
    exact h1.trans (mul_le_mul_of_nonneg_right hΨ1_norm (norm_nonneg a))
  · intro a x y hx hy
    change ⟪x, V ((complexMatrixToCLM d (ΦF a.1)) (V.adjoint y))⟫_ℂ = ⟪x, φ a y⟫_ℂ
    rw [hΦF_ext a]
    change ⟪x, V (((complexMatrixToCLM d) ((complexMatrixToCLM d).symm _)) (V.adjoint y))⟫_ℂ = _
    rw [(complexMatrixToCLM d).apply_symm_apply]
    change ⟪x, V (V.adjoint (φ a (V (V.adjoint y))))⟫_ℂ = ⟪x, φ a y⟫_ℂ
    rw [hproj_eq, hproj_eq, Submodule.starProjection_eq_self_iff.mpr hy,
      show ⟪x, F.1.starProjection (φ a y)⟫_ℂ = ⟪F.1.starProjection x, φ a y⟫_ℂ by
        exact (Submodule.inner_starProjection_left_eq_right F.1 x (φ a y)).symm,
      Submodule.starProjection_eq_self_iff.mpr hx]

/-- **Arveson's Extension Theorem** (Arveson 1969, Theorem 1.2.3; Paulsen Theorem 7.5;
Brown–Ozawa Theorem 1.6.1): for every unital C*-algebra `A`, operator system `S ⊆ A`, and complex
Hilbert space `H` (finite- or infinite-dimensional), every completely positive linear map
`φ : S →ₗ[ℂ] (H →L[ℂ] H)` extends to a completely positive map `Φ : A →CP (H →L[ℂ] H)` (automatically
preserving `Φ 1 = φ 1`, hence extending UCP to UCP and CPC to CPC). -/
theorem arveson_extension (S : OperatorSystem A)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (φ : S.toSubmodule →ₗ[ℂ] (H →L[ℂ] H)) (hφ : IsCPOnSystem S φ) :
    ∃ Φ : A →CP (H →L[ℂ] H), ∀ x : S.toSubmodule, Φ x = φ x := by
  let ι := {F : Submodule ℂ H // FiniteDimensional ℂ F}
  let : SemilatticeSup ι :=
    { sup := fun F G => ⟨F.1 ⊔ G.1, by have := F.2; have := G.2; exact Submodule.finiteDimensional_sup F.1 G.1⟩
      le := fun F G => F.1 ≤ G.1
      le_refl := fun _ => le_rfl
      le_trans := fun _ _ _ h1 h2 => h1.trans h2
      le_antisymm := fun _ _ h1 h2 => Subtype.ext (le_antisymm h1 h2)
      le_sup_left := fun _ _ => le_sup_left
      le_sup_right := fun _ _ => le_sup_right
      sup_le := fun _ _ _ h1 h2 => sup_le h1 h2 }
  let : Nonempty ι := ⟨⟨⊥, inferInstance⟩⟩
  let C : ℝ := ‖φ ⟨1, S.one_mem⟩‖
  have hΨ : ∀ F : ι, ∃ Ψ : A →CP (H →L[ℂ] H),
      (∀ a : A, ‖Ψ a‖ ≤ C * ‖a‖) ∧
      (∀ (a : S.toSubmodule) (x y : H), x ∈ F.1 → y ∈ F.1 →
        ⟪x, Ψ a y⟫_ℂ = ⟪x, φ a y⟫_ℂ) := fun F => finiteDimExtension S φ hφ F
  choose Ψ hΨ_norm hΨ_eq using hΨ
  let K : Set (A × H × H → ℂ) :=
    Set.univ.pi fun p => Metric.closedBall (0 : ℂ) (C * ‖p.1‖ * ‖p.2.1‖ * ‖p.2.2‖)
  have hK_compact : IsCompact K :=
    isCompact_univ_pi fun p => isCompact_closedBall (0 : ℂ) _
  let g : ι → A × H × H → ℂ := fun F p => ⟪p.2.1, Ψ F p.1 p.2.2⟫_ℂ
  have hg_mem : ∀ F : ι, g F ∈ K := fun F p _ => by
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖⟪p.2.1, Ψ F p.1 p.2.2⟫_ℂ‖
        ≤ ‖p.2.1‖ * ‖Ψ F p.1 p.2.2‖ := norm_inner_le_norm _ _
      _ ≤ ‖p.2.1‖ * (‖Ψ F p.1‖ * ‖p.2.2‖) :=
          mul_le_mul_of_nonneg_left ((Ψ F p.1).le_opNorm _) (norm_nonneg _)
      _ ≤ ‖p.2.1‖ * ((C * ‖p.1‖) * ‖p.2.2‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hΨ_norm F p.1) (norm_nonneg _)) (norm_nonneg _)
      _ = C * ‖p.1‖ * ‖p.2.1‖ * ‖p.2.2‖ := by ring
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK_compact
  let gK : ι → K := fun F => ⟨g F, hg_mem F⟩
  obtain ⟨⟨B, hB_mem⟩, hclust⟩ := exists_clusterPt_of_compactSpace (Filter.map gK Filter.atTop)
  have hbound : ∀ (a : A) (x y : H), ‖B (a, x, y)‖ ≤ C * ‖a‖ * ‖x‖ * ‖y‖ := fun a x y => by
    have := hB_mem (a, x, y) (Set.mem_univ _)
    rwa [Metric.mem_closedBall, dist_zero_right] at this
  have hB_eq_zero_of_ev : ∀ {f : (A × H × H → ℂ) → ℂ}, Continuous f →
      (∀ᶠ F in Filter.atTop, f (g F) = 0) → f B = 0 := by
    intro f hcont hev
    have hcontK : Continuous (fun q : K => f q.1) := hcont.comp continuous_subtype_val
    have hmap : ClusterPt (f B) (Filter.map (fun F => f (g F)) Filter.atTop) := by
      have h1 := ClusterPt.map hclust hcontK.continuousAt Filter.tendsto_map
      rw [Filter.map_map] at h1
      exact h1
    have ht : Filter.map (fun F => f (g F)) Filter.atTop ≤ 𝓝 0 := by
      have : (fun F => f (g F)) =ᶠ[Filter.atTop] fun _ => (0 : ℂ) := hev
      exact tendsto_const_nhds.congr' (this.mono fun _ h => h.symm)
    by_contra hne
    have hdisj : Metric.ball (f B) (‖f B‖ / 2) ∩ Metric.ball (0 : ℂ) (‖f B‖ / 2) = ∅ := by
      ext z
      simp only [Set.mem_inter_iff, Metric.mem_ball, Set.mem_empty_iff_false, iff_false, not_and]
      intro h1 h2
      have := dist_triangle (f B) z 0
      rw [dist_zero_right, dist_comm (f B) z] at this
      linarith
    have hmem1 : Metric.ball (f B) (‖f B‖ / 2) ∈ 𝓝 (f B) :=
      Metric.ball_mem_nhds _ (by positivity)
    have hmem2 : Metric.ball (0 : ℂ) (‖f B‖ / 2) ∈ Filter.map (fun F => f (g F)) Filter.atTop :=
      ht (Metric.ball_mem_nhds _ (by positivity))
    have hne_inter := hmap.neBot.nonempty_of_mem (Filter.inter_mem_inf hmem1 hmem2)
    rw [hdisj] at hne_inter
    exact Set.not_nonempty_empty hne_inter
  have hB_add_r : ∀ a x y₁ y₂, B (a, x, y₁ + y₂) = B (a, x, y₁) + B (a, x, y₂) := fun a x y₁ y₂ =>
    sub_eq_zero.mp <| hB_eq_zero_of_ev
      ((continuous_apply _).sub ((continuous_apply _).add (continuous_apply _)))
      (Eventually.of_forall fun F => by simp [g])
  have hB_smul_r : ∀ a x c y, B (a, x, c • y) = c * B (a, x, y) := fun a x c y =>
    sub_eq_zero.mp <| hB_eq_zero_of_ev
      ((continuous_apply _).sub (continuous_const.mul (continuous_apply _)))
      (Eventually.of_forall fun F => by simp [g])
  have hB_add_l : ∀ a x₁ x₂ y, B (a, x₁ + x₂, y) = B (a, x₁, y) + B (a, x₂, y) := fun a x₁ x₂ y =>
    sub_eq_zero.mp <| hB_eq_zero_of_ev
      ((continuous_apply _).sub ((continuous_apply _).add (continuous_apply _)))
      (Eventually.of_forall fun F => by simp [g])
  have hB_smul_l : ∀ a c x y, B (a, c • x, y) = starRingEnd ℂ c * B (a, x, y) := fun a c x y =>
    sub_eq_zero.mp <| hB_eq_zero_of_ev
      ((continuous_apply _).sub (continuous_const.mul (continuous_apply _)))
      (Eventually.of_forall fun F => by simp [g, mul_comm])
  have hB_add_a : ∀ a₁ a₂ x y, B (a₁ + a₂, x, y) = B (a₁, x, y) + B (a₂, x, y) := fun a₁ a₂ x y =>
    sub_eq_zero.mp <| hB_eq_zero_of_ev
      ((continuous_apply _).sub ((continuous_apply _).add (continuous_apply _)))
      (Eventually.of_forall fun F => by simp [g, map_add])
  have hB_smul_a : ∀ c a x y, B (c • a, x, y) = c * B (a, x, y) := fun c a x y =>
    sub_eq_zero.mp <| hB_eq_zero_of_ev
      ((continuous_apply _).sub (continuous_const.mul (continuous_apply _)))
      (Eventually.of_forall fun F => by simp [g, map_smul])
  -- Build `Φ a : H →L[ℂ] H` from `B (a, ·, ·)` via Riesz representation.
  let dualInv := (InnerProductSpace.toDual ℂ H).symm
  let form : A → H → (H →L[ℂ] ℂ) := fun a y =>
    LinearMap.mkContinuous
      { toFun := fun x => starRingEnd ℂ (B (a, x, y))
        map_add' := fun x₁ x₂ => by rw [hB_add_l, map_add]
        map_smul' := fun c x => by rw [hB_smul_l, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]; rfl }
      (C * ‖a‖ * ‖y‖) fun x => by
        change ‖starRingEnd ℂ (B (a, x, y))‖ ≤ C * ‖a‖ * ‖y‖ * ‖x‖
        rw [Complex.norm_conj]
        calc ‖B (a, x, y)‖ ≤ C * ‖a‖ * ‖x‖ * ‖y‖ := hbound a x y
          _ = C * ‖a‖ * ‖y‖ * ‖x‖ := by ring
  let Φlin : A →ₗ[ℂ] (H →L[ℂ] H) :=
    { toFun := fun a =>
        LinearMap.mkContinuous
          { toFun := fun y => dualInv (form a y)
            map_add' := fun y₁ y₂ => by
              have hf : form a (y₁ + y₂) = form a y₁ + form a y₂ := by
                ext x; simp [form, hB_add_r]
              rw [hf, map_add]
            map_smul' := fun c y => by
              have hf : form a (c • y) = starRingEnd ℂ c • form a y := by
                ext x; simp [form, hB_smul_r]
              rw [hf, map_smulₛₗ, RingHomCompTriple.comp_apply, RingHom.id_apply] }
          (C * ‖a‖) fun y => by
            change ‖dualInv (form a y)‖ ≤ C * ‖a‖ * ‖y‖
            rw [LinearIsometryEquiv.norm_map]
            exact LinearMap.mkContinuous_norm_le _ (by positivity) _
      map_add' := fun a₁ a₂ => by
        ext y
        have hf : form (a₁ + a₂) y = form a₁ y + form a₂ y := by
          ext x; simp [form, hB_add_a]
        change dualInv (form (a₁ + a₂) y) = dualInv (form a₁ y) + dualInv (form a₂ y)
        rw [hf, map_add]
      map_smul' := fun c a => by
        ext y
        have hf : form (c • a) y = starRingEnd ℂ c • form a y := by
          ext x; simp [form, hB_smul_a]
        change dualInv (form (c • a) y) = c • dualInv (form a y)
        rw [hf, map_smulₛₗ, RingHomCompTriple.comp_apply, RingHom.id_apply] }
  have hΦ_inner : ∀ a x y, ⟪x, Φlin a y⟫_ℂ = B (a, x, y) := fun a x y => by
    rw [← inner_conj_symm]
    change starRingEnd ℂ ⟪dualInv (form a y), x⟫_ℂ = B (a, x, y)
    rw [InnerProductSpace.toDual_symm_apply]
    change starRingEnd ℂ (starRingEnd ℂ (B (a, x, y))) = B (a, x, y)
    simp
  have hΦ_cp : IsCompletelyPositive Φlin := by
    rw [isCompletelyPositive_iff_sum_inner_nonneg]
    intro k a v
    simp_rw [hΦ_inner]
    let fsum : (A × H × H → ℂ) → ℂ := fun q =>
      ∑ i : Fin k, ∑ j : Fin k, q (star (a i) * a j, v i, v j)
    have hfsum_cont : Continuous fsum :=
      continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => continuous_apply _
    have hmap : ClusterPt (fsum B) (Filter.map (fun F => fsum (g F)) Filter.atTop) := by
      have h1 := ClusterPt.map hclust (hfsum_cont.comp continuous_subtype_val).continuousAt
        Filter.tendsto_map
      rw [Filter.map_map] at h1
      exact h1
    have hnonneg : ∀ F : ι, fsum (g F) ∈ {z : ℂ | 0 ≤ z} := fun F =>
      cpMap_sum_inner_nonneg (Ψ F) k a v
    have hclosed : IsClosed {z : ℂ | 0 ≤ z} := by
      have : {z : ℂ | 0 ≤ z} = (Complex.re ⁻¹' Set.Ici 0) ∩ (Complex.im ⁻¹' {0}) := by
        ext z; simp [Complex.nonneg_iff, eq_comm]
      rw [this]
      exact (isClosed_Ici.preimage Complex.continuous_re).inter
        (isClosed_singleton.preimage Complex.continuous_im)
    exact hclosed.mem_of_mapClusterPt (by
      exact hmap) (Eventually.of_forall hnonneg)
  refine ⟨{ toLinearMap := Φlin, map_cstarMatrix_nonneg' := hΦ_cp }, fun a => ?_⟩
  ext y
  apply ext_inner_left ℂ
  intro x
  change ⟪x, Φlin a y⟫_ℂ = ⟪x, φ a y⟫_ℂ
  rw [hΦ_inner]
  refine sub_eq_zero.mp (hB_eq_zero_of_ev ((continuous_apply _).sub continuous_const) ?_)
  let F0 : ι := ⟨Submodule.span ℂ ({x, y} : Set H),
    Module.Finite.span_of_finite ℂ (Set.toFinite _)⟩
  filter_upwards [Filter.eventually_ge_atTop F0] with F hF
  have hxF : x ∈ F.1 := hF (Submodule.subset_span (by simp))
  have hyF : y ∈ F.1 := hF (Submodule.subset_span (by simp))
  exact sub_eq_zero.mpr (hΨ_eq F a x y hxF hyF)

end ArvesonTheorem

end TruthMines.Core.OperatorTheory.OperatorAlgebras.Nuclearity
