/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylCharacter.MassPartitionBessel
public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNWilsonCharacter.Toeplitz
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # The equal-mass fixed-charge Toeplitz determinant

The determinant-one Weyl torus expansion gives every integer charge
sector. Averaging over the genuine rank-one unitary phase selects the
single desired sector. This proves Balantekin §V eq. (5.4) without a
limit prescription at the fully confluent mass spectrum.
-/

@[expose] public noncomputable section
set_option autoImplicit false
namespace TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylCharacter
open BigOperators Matrix Finset _root_.MeasureTheory Classical
open scoped Matrix
open SUNWeylIntegration CompactGraph CompactHarmonic SU2WilsonBessel SUNWilsonCharacter
variable {N : ℕ}

private theorem qcdMassPartition_equal_phase [NeZero N] (ν : ℤ) (m : ℝ) :
    qcdMassPartition ν (massDiagonal (fun _ : Fin N => m)) =
      ∫ z : UN 1, un1Entry z^((N:ℤ)*ν)*
        (∫ g : SUN N, phaseWilsonUnshifted (un1Entry z) (m*N) g ∂sunHaar N) ∂unHaar 1 := by
  let H := massDiagonal (fun _ : Fin N => m)
  let f (U : UN N) := U.val.det^ν*Complex.exp ((1/2:ℂ)*((Hᴴ*U.val).trace+(U.valᴴ*H).trace))
  have hdet (U : UN N) : U.val.det≠0 := by
    have h := CStarRing.norm_of_mem_unitary (Matrix.det_of_mem_unitary U.prop)
    intro he
    rw [he,norm_zero] at h
    norm_num at h
  have hd : Continuous (fun U : UN N => U.val.det^ν) :=
    continuous_subtype_val.matrix_det.zpow₀ _ (fun U => Or.inl (hdet U))
  have hf : Continuous f := hd.mul (Complex.continuous_exp.comp
    (continuous_const.mul (((continuous_const.mul continuous_subtype_val).matrix_trace).add
      ((continuous_subtype_val.star.mul continuous_const).matrix_trace))))
  have hH : H = (m:ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
    ext i j
    by_cases h : i=j <;> simp [H,massDiagonal,Matrix.diagonal,h]
  have he (z : UN 1) (g : SUN N) : f (unPhaseProductHom N (z,g)) =
      un1Entry z^((N:ℤ)*ν)*phaseWilsonUnshifted (un1Entry z) (m*N) g := by
    dsimp only [f]
    rw [unPhaseProduct_det,← zpow_natCast,← _root_.zpow_mul]
    congr 1
    change Complex.exp ((1/2:ℂ)*((Hᴴ*(un1Entry z • g.val)).trace+
      ((un1Entry z • g.val)ᴴ*H).trace)) = _
    rw [hH,Matrix.conjTranspose_smul,Matrix.conjTranspose_one,Complex.star_def,Complex.conj_ofReal,
      Matrix.smul_mul,one_mul,Matrix.mul_smul,mul_one,Matrix.trace_smul,Matrix.trace_smul]
    rw [Matrix.conjTranspose_smul]
    simp only [Matrix.trace_smul,Matrix.trace_conjTranspose,smul_eq_mul]
    rw [phaseWilsonUnshifted_apply]
    let w := un1Entry z*g.val.trace
    have hn : (N:ℝ)≠0 := by exact_mod_cast (NeZero.ne N)
    have hw : (1/2:ℂ)*((m:ℂ)*w+(m:ℂ)*star w) = ((m*w.re:ℝ):ℂ) := by
      apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
      ring
    have hh : (1/2:ℂ)*((m:ℂ)*(un1Entry z*g.val.trace)+
      (m:ℂ)*(star (un1Entry z)*star g.val.trace)) = ((m*w.re:ℝ):ℂ) := by
      rw [← hw]
      dsimp [w]
      rw [map_mul]
    rw [hh,← Complex.ofReal_exp]
    congr 2
    dsimp [w]
    field_simp
  change (∫ U, f U ∂unHaar N) = _
  rw [integral_unPhaseProduct f hf]
  simp_rw [he,integral_const_mul]

/-- Leutwyler–Smilga equal-mass formula, for every integer charge and
every real mass including zero. A genuine scalar Haar moment selects
the one required Toeplitz determinant. -/
theorem qcdMassPartition_equal_toeplitz [NeZero N] (ν : ℤ) (m : ℝ) :
    qcdMassPartition ν (massDiagonal (fun _ : Fin N => m)) =
      (Matrix.of fun i j : Fin N => (modifiedBesselI (ν+(i.val:ℤ)-(j.val:ℤ)).natAbs m:ℂ)).det := by
  let Q (q : ℤ) := toeplitzSector (m*N) (trivialIndex N) q
  let F (q : ℤ) (z : UN 1) := Q q * un1Entry z^((N:ℤ)*(ν+q))
  have hQ : Summable (fun q => ‖Q q‖) :=
    (wilson_coefficient_toeplitz (NeZero.pos N) (m*N) (trivialIndex N)).2
  have hi (q : ℤ) : Integrable (F q) (unHaar 1) :=
    (continuous_const.mul (continuous_un1Entry.zpow₀ _ (fun z => Or.inl (un1Entry_ne_zero z)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hnorm (q : ℤ) (z : UN 1) : ‖F q z‖=‖Q q‖ := by
    simp only [F,norm_mul,norm_zpow,un1Entry_norm,_root_.one_zpow,mul_one]
  have hni : Summable (fun q => ∫ z, ‖F q z‖ ∂unHaar 1) := by
    simpa only [hnorm,integral_const,probReal_univ,one_smul] using hQ
  have h := hasSum_integral_of_summable_integral_norm hi hni
  have hs (z : UN 1) : (∑' q, F q z) =
      un1Entry z^((N:ℤ)*ν)*
        (∫ g : SUN N, phaseWilsonUnshifted (un1Entry z) (m*N) g ∂sunHaar N) := by
    have hh := (hasSum_phaseWilson_trivial_toeplitz (NeZero.pos N) (un1Entry_norm z) (m*N)).1.mul_left
      (un1Entry z^((N:ℤ)*ν))
    have he (q : ℤ) : F q z =
        un1Entry z^((N:ℤ)*ν)*(un1Entry z^((N:ℤ)*q)*Q q) := by
      dsimp only [F]
      rw [mul_add,zpow_add₀ (un1Entry_ne_zero z)]
      ring
    simp_rw [he]
    exact hh.tsum_eq
  simp_rw [hs] at h
  have hk : (N:ℤ)≠0 := by exact_mod_cast (NeZero.ne N)
  have hI (q : ℤ) : (∫ z, F q z ∂unHaar 1)=if q= -ν then Q (-ν) else 0 := by
    change (∫ z, Q q*un1Entry z^((N:ℤ)*(ν+q)) ∂unHaar 1) = _
    rw [integral_const_mul,integral_un1Entry_zpow]
    by_cases he : q= -ν
    · subst q
      simp
    · have hn : (N:ℤ)*(ν+q)≠0 := mul_ne_zero hk (by omega)
      simp [he,hn]
  simp_rw [hI] at h
  have hsum := h.unique (hasSum_ite_eq (-ν) (Q (-ν)))
  rw [qcdMassPartition_equal_phase ν m,hsum]
  change toeplitzSector (m*N) (trivialIndex N) (-ν) = _
  rw [toeplitzSector,← Matrix.det_transpose]
  congr 1
  ext i j
  simp only [Matrix.transpose_apply,Matrix.of_apply,trivialIndex]
  have he : -ν+(j.val:ℤ)-(i.val:ℤ) = -(ν+(i.val:ℤ)-(j.val:ℤ)) := by ring
  rw [he,Int.natAbs_neg]
  congr 2
  have hn : (N:ℝ)≠0 := by exact_mod_cast (NeZero.ne N)
  field_simp

end TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylCharacter
