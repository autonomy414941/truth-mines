/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Absolute
public import TruthMines.Results.TripleProductBasic.CellEnergy
public import TruthMines.Results.TripleProductBasic.PeriodDescent
import Mathlib.Tactic.FinCases

/-!
# The full matrix period as an absolutely convergent series
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open MeasureTheory Finset
open Geometry
open scoped Classical ENNReal

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

namespace Fourier

/-!
## The affine shift of the three Whittaker parameters and the oscillatory phase
-/

section

open Whittaker.Spherical

namespace Level

variable (x : Base) (p : ℤ)

public lemma chart_gap (i : B) : (fromChart x p).gap i = -(p + x.κ i) := by
  rw [gap,chart_R,chart_P,high]
  abel

public lemma chart_linear (z : Free v) :
    entry v p 1 * joint v x 1 (change v (fromChart x p).gap (fromChart x p).w z).1
      (change v (fromChart x p).gap (fromChart x p).w z).2 = linear z := by
  simp only [linear,joint,fiber,change,chart_w,chart_gap,entry,Subgroup.coe_one,
    Units.val_one,Pi.one_apply,mul_one]
  rw [mul_add,mul_sum,← mul_assoc,← power_add,add_neg_cancel,power_zero,one_mul]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [← mul_assoc,← mul_assoc,← power_add,← power_add,add_neg_cancel,power_zero,one_mul]

public lemma chart_long (i : B) :
    (fromChart x p).L i = x.orders p i + (fun _ => low x i) := by
  funext j
  fin_cases j <;> simp [fromChart,Base.diagonal,Base.orders,low,high] <;> ring

variable {v} {χ : Scale v} {α : Satake} {W : Functions v}

public lemma central_twist (hw : unramified v χ α W) (i : B) :
    W i (iwasawaDiagonal v ((fromChart x p).L i)) =
      centralMonomial (α i) (-(x.T i : ℤ)) * W i (iwasawaDiagonal v (x.orders p i)) := by
  have hh (j : ℤ) :
      torusHalf v (x.orders p i + fun _ => j) = torusHalf v (x.orders p i) := by
    rw [torusHalf_three,torusHalf_three,Pi.add_apply,Pi.add_apply,add_sub_add_right_eq_sub]
  rw [chart_long,eigenTorus_value_eq v (W i),(hw i).1.uniform_shift v (α i) (hw i).2,
    hh,eigenTorus_value_eq v (W i),low]
  ring

end Level

end

/-!
## The grading and the auxiliary zeta character on all integral orders
-/

namespace Level

variable (x : Base) (p : ℤ)

public lemma chart_exp : (fromChart x p).t - (fromChart x p).aux = p + size x.T := by
  rw [aux,sum_add_distrib]
  change ((∑ i, high x p i) + p) -
    ((∑ i, low x i) + (∑ i, high x p i)) = _
  simp only [low,size,sum_neg_distrib,Nat.cast_sum]
  abel

public lemma chart_Y (i : B) :
    (fromChart x p).aux - (fromChart x p).t -
        v.ord (Gn.det (((fromChart x p).torus v).2.1 i)) =
      x.κ i + 2 * (x.T i : ℤ) - size x.T := by
  rw [← neg_sub (fromChart x p).t,chart_exp]
  simp only [torus,iwasawaDiagonal,Gn.det_diag,Fin.prod_univ_two,FinPlace.ord_mul,
    FinPlace.ord_zpow,FinPlace.ord_uniformizer,mul_one]
  change -(p + size x.T) - (low x i + high x p i) = _
  rw [high,low]
  ring

public lemma chart_degree : (fromChart x p).degree = -3 * (x.mass : ℤ) - 5 * p := by
  simp only [degree,aux,chart_k,chart_P,chart_R]
  change ((∑ i, high x p i) + p) + _ - _ = _
  simp only [high,low,Base.mass,Nat.cast_add,Fin.sum_univ_three]
  ring

variable {P : Parameters}

public lemma joint_parameter {S : ℂ} (hc : P.cone S) (hs : S ≠ 0) :
    P.X ^ (p + size x.T) *
      (∏ i, P.Y i ^ (x.κ i + 2 * (x.T i : ℤ) - size x.T)) * S ^ (total x + p) =
    P.X ^ p * (∏ i, P.Y i ^ x.κ i * P.Z S i ^ x.T i) * S ^ (p + x.mass) := by
  have ht : p + (x.mass : ℤ) = total x + p + size x.T := by
    simp only [Base.mass_eq,Nat.cast_add,total,size,Nat.cast_sum]
    abel
  have he (i) : P.Y i ^ (x.κ i + 2 * (x.T i : ℤ) - size x.T) =
      P.Y i ^ x.κ i * (P.Y i ^ 2) ^ x.T i / P.Y i ^ size x.T := by
    rw [zpow_sub₀ (hc.2.1 i),zpow_add₀ (hc.2.1 i),zpow_mul,zpow_natCast,
      zpow_natCast,zpow_ofNat,zpow_natCast]
  simp_rw [he]
  rw [ht,zpow_add₀ hc.1 p,zpow_add₀ hs (total x + p),zpow_natCast,zpow_natCast]
  simp only [Parameters.Z,div_pow,mul_pow,prod_div_distrib,prod_mul_distrib,prod_pow,
    prod_pow_eq_pow_sum,size]
  have hn : (∏ i, P.Y i) ≠ 0 := prod_ne_zero_iff.mpr fun i _ => hc.2.1 i
  field_simp

public lemma chart_eta (hc : P.cone (rootQ v)) :
    eta v P ((fromChart x p).torus v) =
      P.X ^ p * (∏ i, P.Y i ^ x.κ i * P.Z (rootQ v) i ^ x.T i) *
        (rootQ v : ℂ) ^ (p + x.mass) := by
  have ht : ((fromChart x p).torus v).2.2.toAdd = (fromChart x p).t := rfl
  simp only [eta,ht,order_torus,chart_exp,chart_Y,grade_torus,chart_index]
  exact joint_parameter x p hc (Complex.ofReal_ne_zero.mpr (zero_lt_one.trans (rootQ_pos v)).ne')

end Level

/-!
## Simultaneous cancellation of the grading, modulus and change of measure
-/

namespace Level

variable (m : Level)

@[expose] public def jacobian := (∑ i, m.gap i) + m.w

@[expose] public def coefficient (P : Parameters) (W : Functions v) :=
  eta v P (m.torus v) * (rootQ v : ℂ) ^ m.degree * ∏ i, W i (iwasawaDiagonal v (m.L i))

variable (x : Base) (p : ℤ)

private def radialPower (i : B) : ℤ :=
  -3 * ((x.a i : ℤ) + x.b i) + x.a i - x.b i + x.T i + p + x.κ i

private lemma rate :
    q v ^ (fromChart x p).modulus * q v ^ (fromChart x p).jacobian *
      ((rootQ v : ℂ) ^ (p + x.mass) * (rootQ v : ℂ) ^ (fromChart x p).degree) =
        ∏ i, q v ^ radialPower x p i := by
  have hs : (rootQ v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans (rootQ_pos v)).ne'
  have he := (fromChart x p).root_identity (chart_valid x p)
  rw [chart_base,chart_degree,← jacobian] at he
  have hx : radialPower x p 0 + radialPower x p 1 + radialPower x p 2 =
      2 * (x.mass : ℤ) + 3 * p - cost x := by
    simp only [radialPower,cost,Base.mass,Fin.sum_univ_three,Nat.cast_add]
    ring
  have hj : p + (x.mass : ℤ) + (fromChart x p).degree = 2 * (-x.mass - 2 * p : ℤ) := by
    rw [chart_degree]
    ring
  rw [← zpow_add₀ hs,hj,zpow_mul,zpow_ofNat,rootQ_sq,Fin.prod_univ_three,
    ← zpow_add₀ (q_ne_zero v),← zpow_add₀ (q_ne_zero v),← zpow_add₀ (q_ne_zero v),
    ← zpow_add₀ (q_ne_zero v),hx]
  congr 1
  omega

variable {v} {χ : Scale v} {α : Satake} {W : Functions v} {P : Parameters}

public lemma chart_coefficient (hw : unramified v χ α W) (hc : P.cone (rootQ v)) :
    q v ^ (fromChart x p).modulus * q v ^ (fromChart x p).jacobian *
      (fromChart x p).coefficient v P W = weight v P α W x p := by
  rw [coefficient,chart_eta v x p hc]
  simp_rw [central_twist x p hw]
  simp only [weight,radial,prod_mul_distrib]
  have he := rate v x p
  unfold radialPower at he
  rw [← he]
  ring

public lemma layer_chart (P : Parameters) (χ : Scale v) (W : Functions v)
    (f : Section v) (z : Free v) :
    (fromChart x p).layer P χ W f z = (fromChart x p).coefficient v P W *
      localWave (opposite v χ) f x p 1 1
        (change v (fromChart x p).gap (fromChart x p).w z) := by
  rw [layer,amplitude,ite_eq_left (chart_valid x p),chart_base,coefficient,
    localWave,oscillator,chart_linear]
  ring

end Level

/-!
## Evaluation and absolute values with the entire measure normalization
-/

section

public lemma Q_complex (n : ℤ) : ((Q v n).toReal : ℂ) = q v ^ n := by
  rw [Q,ENNReal.toReal_ofReal (zpow_pos (residue_pos v) _).le,Complex.ofReal_zpow,
    Complex.ofReal_natCast,q]

public lemma Q_norm (n : ℤ) : ‖q v ^ n‖ = (Q v n).toReal := by
  rw [← Q_complex,Complex.norm_of_nonneg ENNReal.toReal_nonneg]

namespace Level

variable {v} (P : Parameters) (χ : Scale v) (W : Functions v) {f : Section v}

public lemma layer_int (hu : supported v f) (hm : smooth v f) (m : Level) :
    Integrable (fun z => m.layer P χ W f z) (freeMeasure v) := by
  by_cases h : m.valid
  · rw [← chart_back h]
    let x := m.base
    let p := -m.w
    let n := fromChart x p
    have hi := local_integrable x 1 1 (opposite v χ) p hu hm
    have hj := ((change_measure v n.gap n.w).integrable_comp_emb
      (change_embedding v n.gap n.w)).mpr (hi.smul_measure ENNReal.ofReal_ne_top)
    simp only [layer_chart]
    exact hj.const_mul (n.coefficient v P W)
  · simp only [layer,amplitude,ite_eq_right h,mul_zero,zero_mul]
    exact integrable_zero _ _ _

@[expose] public def cellIntegral (f : Section v) (m : Level) : ℂ :=
  q v ^ m.modulus * ∫ z, m.layer P χ W f z ∂freeMeasure v

@[expose] public def cellNorm (f : Section v) (m : Level) : ℝ :=
  (Q v m.modulus).toReal * ∫ z, ‖m.layer P χ W f z‖ ∂freeMeasure v

public lemma cell_invalid (m : Level) (h : ¬m.valid) :
    cellIntegral P χ W f m = 0 ∧ cellNorm P χ W f m = 0 := by
  simp [cellIntegral,cellNorm,layer,amplitude,h]

variable {P χ W} {α : Satake}
  (hu : supported v f) (hm : smooth v f) (hs : spherical v f)
  (hw : unramified v (opposite v χ) α W) (hc : P.cone (rootQ v)) (x : Base) (p : ℤ)
include hu hm hs hw hc

public lemma cell_eval :
    cellIntegral P χ W f (fromChart x p) = zeta v (opposite v χ) f P α W (x,p) := by
  let m := fromChart x p
  have he := (change_measure v m.gap m.w).integral_comp (change_embedding v m.gap m.w)
    (localWave (opposite v χ) f x p 1 1)
  rw [integral_smul_measure,Complex.real_smul,Q_complex] at he
  simp only [cellIntegral,layer_chart,zeta,integral_const_mul]
  rw [he,orbital_free x (opposite v χ) p hu hm hs,← chart_coefficient x p hw hc]
  unfold jacobian
  dsimp only [m]
  ring

public lemma cell_absolute :
    cellNorm P χ W f (fromChart x p) = ‖weight v P α W x p‖ * fiberNorm v f x := by
  let m := fromChart x p
  have he := (change_measure v m.gap m.w).integral_comp (change_embedding v m.gap m.w)
    (fun z : Free v => ‖f x 1 z.1 z.2‖)
  rw [integral_smul_measure,smul_eq_mul] at he
  simp only [cellNorm,layer_chart,localWave,norm_mul,oscillator,phase_norm,
    mul_one,integral_const_mul]
  rw [he,fiber_free x hu hm hs,← chart_coefficient x p hw hc,norm_mul,norm_mul,Q_norm,Q_norm]
  unfold jacobian
  dsimp only [m]
  ring

end Level

end

/-!
## From cell integrals to the integral over the full unipotent quotient
-/

section

attribute [local instance] countableGL countableT free_sigma flag_sigmaFinite

variable {v} {G : Coordinates v → ℂ} {L : Level → Free v → ℂ}
  (he : ∀ m : Level, ∀ u h k z, G (m.frame u h k,z) = L m (z + free u h))

include he

private lemma period_total
    (hg : Continuous G) (hi : ∀ m, Integrable (L m) (freeMeasure v)) :
    (∫⁻ c, ‖G c‖ₑ ∂density v) =
      ∑' m : Level, ENNReal.ofReal
        ((Q v m.modulus).toReal * ∫ z, ‖L m z‖ ∂freeMeasure v) := by
  rw [density,lintegral_prod _ hg.measurable.enorm.aemeasurable]
  have h := lintegral_iUnion (μ := flagMeasure v) (fun m => Level.cell_measurable v m)
    (cell_partition v).1 (f := fun g => ∫⁻ z, ‖G (g,z)‖ₑ ∂freeMeasure v)
  rw [(cell_partition v).2,Measure.restrict_univ] at h
  refine h.trans (tsum_congr fun m => ?_)
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal
    (show Q v m.modulus ≠ ⊤ from ENNReal.ofReal_ne_top),
    ofReal_integral_norm_eq_lintegral_enorm (hi m),mul_comm,← m.cell_mass,
    ← setLIntegral_const]
  apply setLIntegral_congr_fun (m.cell_measurable v)
  intro g hg'
  obtain ⟨u,s,a,k,rfl⟩ := decompose v g
  obtain rfl := (a.mem_cell v u s k m).mp hg'
  unfold Level.frame at he
  simp only [he]
  exact (free_add v (free u s)).lintegral_comp_emb (measurableEmbedding_addRight _)
    (fun z => ‖L a z‖ₑ)

public lemma period_integrable (hg : Continuous G) (hi : ∀ m, Integrable (L m) (freeMeasure v))
    (hs : Summable (fun m : Level =>
      (Q v m.modulus).toReal * ∫ z, ‖L m z‖ ∂freeMeasure v)) :
    Integrable G (density v) := by
  refine ⟨hg.aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_enorm,period_total he hg hi]
  exact hs.tsum_ofReal_lt_top

public lemma period_hasSum (hg : Integrable G (density v)) :
    HasSum (fun m : Level => q v ^ m.modulus * ∫ z, L m z ∂freeMeasure v)
      (∫ c, G c ∂density v) := by
  unfold density at *
  rw [integral_prod _ hg]
  have hi := hg.integral_prod_left
  have h := hasSum_integral_iUnion (μ := flagMeasure v) (fun m => Level.cell_measurable v m)
    (cell_partition v).1 hi.integrableOn
  rw [(cell_partition v).2,Measure.restrict_univ] at h
  refine h.congr_fun (fun m => ?_)
  rw [← Q_complex,← Complex.real_smul,← m.cell_mass,← Measure.real,← setIntegral_const]
  apply setIntegral_congr_fun (m.cell_measurable v)
  intro g hg'
  obtain ⟨u,s,a,k,rfl⟩ := decompose v g
  obtain rfl := (a.mem_cell v u s k m).mp hg'
  unfold Level.frame at he
  simp only [he]
  exact ((free_add v (free u s)).integral_comp (measurableEmbedding_addRight _) (L a)).symm

end

end Fourier

end TruthMines.Results.TripleProductBasic
