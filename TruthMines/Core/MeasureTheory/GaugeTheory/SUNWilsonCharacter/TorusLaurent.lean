module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNWilsonCharacter.BesselLaurent
public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylCharacter.WeylCharacterFormula
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
import TruthMines.Core.Analysis.FiniteProductSum

/-! # The Wilson Fourier coefficients on the determinant-one torus

A finite product of genuine Bessel Laurent series is absolutely
convergent. In torus Haar integration only the constant exponent
vectors contribute, producing a genuine sum over all integer
determinant-charge sectors rather than a single U(N) sector.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped BigOperators Matrix
open Finset MeasureTheory Complex
namespace TruthMines.Core.MeasureTheory.GaugeTheory.SUNWilsonCharacter

open TruthMines.Core.LinearAlgebra

open SUNWeylIntegration SUNWeylCharacter CompactGraph CompactHarmonic SU2WilsonBessel
variable {N : ℕ}

/-- Unshifted one-plaquette Wilson weight on the true group; the native
lattice action includes an additional factor exp(-β) per plaquette. -/
def wilsonUnshifted (β : ℝ) : C(SUN N,ℂ) :=
  ⟨fun g => (Real.exp (β * g.val.trace.re / N):ℂ),by
    apply Complex.continuous_ofReal.comp
    apply Real.continuous_exp.comp
    apply Continuous.div_const
    apply continuous_const.mul
    apply Complex.continuous_re.comp
    change Continuous (fun g : SUN N => ∑ i : Fin N, g.val i i)
    exact continuous_finsetSum _ fun i _ =>
      (continuous_apply i).comp ((continuous_apply i).comp continuous_subtype_val)⟩

@[simp] theorem wilsonUnshifted_apply (β : ℝ) (g : SUN N) :
    wilsonUnshifted β g = (Real.exp (β*g.val.trace.re/N):ℂ) := rfl

theorem wilsonUnshifted_central (β : ℝ) : IsCentral (wilsonUnshifted (N := N) β) := by
  rw [isCentral_iff_conj_apply]
  intro g v
  simp only [wilsonUnshifted_apply]
  change (Real.exp (β*(v.val*g.val*v.valᴴ).trace.re/N):ℂ) = _
  rw [Matrix.trace_mul_cycle,show v.valᴴ*v.val=1 from
    Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp v.prop).1,one_mul]

/-- The unshifted central Wilson weight with a fixed scalar phase in the
actual matrix trace. The ordinary weight is the phase-one specialization. -/
def phaseWilsonUnshifted (z : ℂ) (β : ℝ) : C(SUN N,ℂ) :=
  ⟨fun g => (Real.exp (β*(z*g.val.trace).re/N):ℂ),by
    exact Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      ((continuous_const.mul (Complex.continuous_re.comp
        (continuous_const.mul continuous_subtype_val.matrix_trace))).div_const _))⟩

@[simp] theorem phaseWilsonUnshifted_apply (z : ℂ) (β : ℝ) (g : SUN N) :
    phaseWilsonUnshifted z β g = (Real.exp (β*(z*g.val.trace).re/N):ℂ) := rfl

@[simp] theorem phaseWilsonUnshifted_one (β : ℝ) :
    phaseWilsonUnshifted (N:=N) 1 β = wilsonUnshifted β := by
  ext g
  simp

theorem phaseWilsonUnshifted_central (z : ℂ) (β : ℝ) :
    IsCentral (phaseWilsonUnshifted (N := N) z β) := by
  rw [isCentral_iff_conj_apply]
  intro g v
  simp only [phaseWilsonUnshifted_apply]
  change (Real.exp (β*(z*(v.val*g.val*v.valᴴ).trace).re/N):ℂ) = _
  rw [Matrix.trace_mul_cycle,show v.valᴴ*v.val=1 from
    Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp v.prop).1,one_mul]

/-- Product of the standard Bessel coefficients for a signed torus
exponent vector. -/
def besselProduct (α : ℝ) (m : Fin N → ℤ) : ℂ :=
  ∏ i, (modifiedBesselI (m i).natAbs α:ℂ)

theorem besselProduct_norm_summable (α : ℝ) :
    Summable (fun m : Fin N → ℤ => ‖besselProduct α m‖) := by
  change Summable (fun m : Fin N → ℤ => ‖∏ i, (modifiedBesselI (m i).natAbs α:ℂ)‖)
  exact (TruthMines.Core.Analysis.summable_norm_prod_and_tsum
    (fun (_ : Fin N) (m : ℤ) => (modifiedBesselI m.natAbs α:ℂ))
    (fun _ => by simpa only [Complex.norm_real] using summable_modifiedBesselI_norm α)).1

private theorem torusMonomial_norm (m : Fin N → ℤ) (t : Torus N) :
    ‖torusMonomial m t‖ = 1 := by
  simp only [torusMonomial_apply,norm_prod,norm_zpow,coord_norm,one_zpow,Finset.prod_const_one]

private theorem unit_complex_add_inv {w : ℂ} (hw : ‖w‖=1) : w+w⁻¹=2*w.re := by
  have hn : w≠0 := by intro h; rw [h,norm_zero] at hw; norm_num at hw
  have he : w*star w=1 := by rw [complex_mul_star_eq_norm_sq,hw]; norm_num
  rw [← ((mul_eq_one_iff_inv_eq₀ hn).mp he).symm]
  apply Complex.ext
  · simp [Complex.mul_re]; ring
  · simp [Complex.mul_im]

private theorem phase_prod_zpow {z : ℂ} (hz : z≠0) (m : Fin N → ℤ) :
    (∏ i,z^(m i)) = z^(∑ i,m i) := by
  classical
  have h (S : Finset (Fin N)) : (∏ i ∈ S,z^(m i)) = z^(∑ i ∈ S,m i) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      rw [Finset.prod_insert hi,Finset.sum_insert hi,ih,zpow_add₀ hz]
  exact h Finset.univ

/-- Exact Laurent expansion of the phase-shifted actual Wilson weight
on the determinant-one torus. -/
theorem hasSum_phase_wilson_torus {z : ℂ} (hz : ‖z‖=1) (β : ℝ) (t : Torus N) :
    HasSum (fun m : Fin N → ℤ => besselProduct (β/N) m *
      z^(∑ i,m i)*torusMonomial m t) (phaseWilsonUnshifted z β t.val) := by
  let α := β/(N:ℝ)
  let f (i : Fin N) (q : ℤ) := (modifiedBesselI q.natAbs α:ℂ)*(z*coord t i)^q
  have hz0 : z≠0 := by intro h; rw [h,norm_zero] at hz; norm_num at hz
  have hzc (i : Fin N) : ‖z*coord t i‖=1 := by rw [norm_mul,hz,coord_norm,one_mul]
  have hs (i : Fin N) : Summable (fun q => ‖f i q‖) := by
    simpa only [f,norm_mul,Complex.norm_real,norm_zpow,hzc,one_zpow,mul_one]
      using summable_modifiedBesselI_norm α
  obtain ⟨hab,hprod⟩ := TruthMines.Core.Analysis.summable_norm_prod_and_tsum f hs
  have h : HasSum (fun m : Fin N → ℤ => ∏ i, f i (m i))
      (∏ i : Fin N, Complex.exp ((α/2:ℝ)*(z*coord t i+(z*coord t i)⁻¹))) := by
    have hp (i : Fin N) : (∑' q : ℤ, f i q) =
        Complex.exp ((α/2:ℝ)*(z*coord t i+(z*coord t i)⁻¹)) :=
      (hasSum_modifiedBesselI_laurent α (hzc i)).tsum_eq
    simp_rw [hp] at hprod
    exact hprod ▸ hab.of_norm.hasSum
  have he :
      (∏ i : Fin N, Complex.exp ((α/2:ℝ)*(z*coord t i+(z*coord t i)⁻¹))) =
        phaseWilsonUnshifted z β t.val := by
    simp_rw [unit_complex_add_inv (hzc _),show ∀ x : ℝ, ((α/2:ℝ):ℂ)*(2*(x:ℂ)) = ((α*x:ℝ):ℂ) by
      intro x; push_cast; ring,← Complex.ofReal_exp]
    rw [← Complex.ofReal_prod,← Real.exp_sum,phaseWilsonUnshifted_apply]
    congr 2
    rw [matrix_eq_diagonal t,Matrix.trace_diagonal,Finset.mul_sum,Complex.re_sum,← Finset.mul_sum]
    dsimp [α]
    ring
  rw [he] at h
  convert h using 1
  funext m
  simp only [f,mul_zpow,Finset.prod_mul_distrib,besselProduct,torusMonomial_apply,α]
  rw [phase_prod_zpow hz0]
  ring

/-- Exact product Laurent series for the true Wilson weight on its
determinant-one torus. -/
theorem hasSum_wilson_torus (β : ℝ) (t : Torus N) :
    HasSum (fun m : Fin N → ℤ => besselProduct (β/N) m * torusMonomial m t)
      (wilsonUnshifted β t.val) := by
  simpa using hasSum_phase_wilson_torus (z:=1) (by norm_num) β t

private def constantShiftEquiv (hN : 0<N) (n : Fin N → ℤ) :
    ℤ ≃ {m : Fin N → ℤ // ∃ q : ℤ, ∀ i, (m+n) i=q} :=
  Equiv.ofBijective (fun q => ⟨fun i => q-n i,⟨q,by intro i; change q-n i+n i=q; ring⟩⟩) (by
    constructor
    · intro q r he
      let i0 : Fin N := ⟨0,hN⟩
      have h := congrFun (congrArg Subtype.val he) i0
      change q-n i0 = r-n i0 at h
      omega
    · rintro ⟨m,⟨q,hq⟩⟩
      refine ⟨q,Subtype.ext (funext fun i => ?_)⟩
      have h := hq i
      change m i+n i=q at h
      change q-n i=m i
      omega)

/-- The full phase-shifted Laurent moment, with absolute convergence
over all integer charge sectors. -/
theorem hasSum_phase_wilson_torus_moment (hN : 0<N) {z : ℂ} (hz : ‖z‖=1)
    (β : ℝ) (n : Fin N → ℤ) :
    HasSum (fun q : ℤ => besselProduct (β/N) (fun i => q-n i) *
      z^(∑ i : Fin N,(q-n i)))
      (∫ t, phaseWilsonUnshifted z β t.val * torusMonomial n t ∂torusHaar N) ∧
    Summable (fun q : ℤ => ‖besselProduct (β/N) (fun i => q-n i)‖) := by
  classical
  let α := β/(N:ℝ)
  let C := {m : Fin N → ℤ | ∃ q : ℤ, ∀ i, (m+n) i=q}
  let L (m : Fin N → ℤ) := besselProduct α m*z^(∑ i,m i)
  let F (m : Fin N → ℤ) (t : Torus N) := L m * torusMonomial (m+n) t
  have hL (m : Fin N → ℤ) : ‖L m‖=‖besselProduct α m‖ := by
    simp [L,norm_zpow,hz]
  have hi (m : Fin N → ℤ) : Integrable (F m) (torusHaar N) :=
    (continuous_const.mul (torusMonomial (m+n)).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hn (m : Fin N → ℤ) : (∫ t, ‖F m t‖ ∂torusHaar N) = ‖besselProduct α m‖ := by
    simp only [F,norm_mul,torusMonomial_norm,mul_one,integral_const,probReal_univ,one_smul,hL]
  have hs : Summable (fun m => ∫ t, ‖F m t‖ ∂torusHaar N) := by
    simpa only [hn] using besselProduct_norm_summable (N := N) α
  have h := hasSum_integral_of_summable_integral_norm hi hs
  have hsum (t : Torus N) : (∑' m, F m t) = phaseWilsonUnshifted z β t.val * torusMonomial n t := by
    simpa only [F,L,torusMonomial_add,ContinuousMap.mul_apply,← mul_assoc] using
      ((hasSum_phase_wilson_torus hz β t).mul_right (torusMonomial n t)).tsum_eq
  simp_rw [hsum] at h
  have he (m : Fin N → ℤ) : (∫ t, F m t ∂torusHaar N) = C.indicator L m := by
    change (∫ t, L m * torusMonomial (m+n) t ∂torusHaar N) = _
    rw [integral_const_mul,integral_monomial hN]
    change L m * (if m∈C then 1 else 0) = _
    rw [Set.indicator_apply]
    split_ifs <;> simp
  simp_rw [he] at h
  have hq := (besselProduct_norm_summable (N := N) α).comp_injective
    (Subtype.val_injective.comp (constantShiftEquiv hN n).injective)
  change Summable (fun q : ℤ => ‖besselProduct α (fun i => q-n i)‖) at hq
  have hq' : Summable (fun q : ℤ => ‖L (fun i => q-n i)‖) := by simpa only [hL] using hq
  refine ⟨?_,hq⟩
  have hz' := h.tsum_eq
  rw [← _root_.tsum_subtype] at hz'
  have hz'' := ((constantShiftEquiv hN n).tsum_eq (fun m : C => L m.val)).trans hz'
  exact hz'' ▸ hq'.of_norm.hasSum

/-- The full shifted moment of the unshifted Wilson weight: the
integer sector sum converges absolutely, not just conditionally.
No Dirac-comb distribution is used. -/
theorem hasSum_wilson_torus_moment (hN : 0<N) (β : ℝ) (n : Fin N → ℤ) :
    HasSum (fun q : ℤ => besselProduct (β/N) (fun i => q-n i))
      (∫ t, wilsonUnshifted β t.val * torusMonomial n t ∂torusHaar N) ∧
    Summable (fun q : ℤ => ‖besselProduct (β/N) (fun i => q-n i)‖) := by
  simpa using hasSum_phase_wilson_torus_moment hN (z:=1) (by norm_num) β n

end TruthMines.Core.MeasureTheory.GaugeTheory.SUNWilsonCharacter
