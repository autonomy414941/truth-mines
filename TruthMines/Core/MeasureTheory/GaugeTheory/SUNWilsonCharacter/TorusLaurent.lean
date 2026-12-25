module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNWilsonCharacter.BesselLaurent
public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylCharacter.WeylCharacterFormula
public import Mathlib.Analysis.Normed.Ring.InfiniteSum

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

private theorem finProduct_norm_summable {α : Type*} {n : ℕ} (f : Fin n → α → ℂ)
    (hf : ∀ i, Summable (fun a => ‖f i a‖)) :
    Summable (fun m : Fin n → α => ‖∏ i, f i (m i)‖) := by
  classical
  induction n with
  | zero => exact (hasSum_fintype _).summable
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n+1) => α)
    have h := (hf 0).mul_norm (ih (fun i => f i.succ) (fun i => hf i.succ))
    apply e.summable_iff.mp
    simpa only [Function.comp_def,e,Fin.consEquiv_apply,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ] using h

private theorem finProduct_hasSum {α : Type*} {n : ℕ} (f : Fin n → α → ℂ)
    (b : Fin n → ℂ) (h : ∀ i, HasSum (f i) (b i))
    (hf : ∀ i, Summable (fun a => ‖f i a‖)) :
    HasSum (fun m : Fin n → α => ∏ i, f i (m i)) (∏ i, b i) := by
  classical
  induction n with
  | zero => simp
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n+1) => α)
    have ht := ih (fun i => f i.succ) (fun i => b i.succ)
      (fun i => h i.succ) (fun i => hf i.succ)
    have hs := summable_mul_of_summable_norm (hf 0)
      (finProduct_norm_summable (fun i => f i.succ) (fun i => hf i.succ))
    rw [Fin.prod_univ_succ]
    apply e.hasSum_iff.mp
    simpa only [Function.comp_def,e,Fin.consEquiv_apply,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ] using
      (h 0).mul ht hs

theorem fintype_product_norm_summable {α I : Type*} [Fintype I] (f : I → α → ℂ)
    (hf : ∀ i, Summable (fun a => ‖f i a‖)) :
    Summable (fun m : I → α => ‖∏ i, f i (m i)‖) := by
  classical
  let e := (Fintype.equivFin I).symm
  let E := Equiv.arrowCongr e (Equiv.refl α)
  apply E.summable_iff.mp
  convert finProduct_norm_summable (fun i => f (e i)) (fun i => hf (e i)) using 1
  funext m
  change ‖∏ j : I, f j (E m j)‖ = ‖∏ i, f (e i) (m i)‖
  apply congrArg norm
  symm
  exact Fintype.prod_equiv e _ _ fun i => by simp [E]

theorem fintype_product_hasSum {α I : Type*} [Fintype I] (f : I → α → ℂ) (b : I → ℂ)
    (h : ∀ i, HasSum (f i) (b i)) (hf : ∀ i, Summable (fun a => ‖f i a‖)) :
    HasSum (fun m : I → α => ∏ i, f i (m i)) (∏ i, b i) := by
  classical
  let e := (Fintype.equivFin I).symm
  let E := Equiv.arrowCongr e (Equiv.refl α)
  apply E.hasSum_iff.mp
  convert finProduct_hasSum (fun i => f (e i)) (fun i => b (e i))
    (fun i => h (e i)) (fun i => hf (e i)) using 1
  · funext m
    symm
    exact Fintype.prod_equiv e _ _ fun i => by simp [E]
  · exact (Fintype.prod_equiv e _ _ fun _ => rfl).symm

/-- Product of the standard Bessel coefficients for a signed torus
exponent vector. -/
def besselProduct (α : ℝ) (m : Fin N → ℤ) : ℂ :=
  ∏ i, (modifiedBesselI (m i).natAbs α:ℂ)

theorem besselProduct_norm_summable (α : ℝ) :
    Summable (fun m : Fin N → ℤ => ‖besselProduct α m‖) := by
  change Summable (fun m : Fin N → ℤ => ‖∏ i, (modifiedBesselI (m i).natAbs α:ℂ)‖)
  apply finProduct_norm_summable (fun (_ : Fin N) (m : ℤ) => (modifiedBesselI m.natAbs α:ℂ))
  intro i
  simpa only [Complex.norm_real] using summable_modifiedBesselI_norm α

private theorem torusMonomial_norm (m : Fin N → ℤ) (t : Torus N) :
    ‖torusMonomial m t‖ = 1 := by
  simp only [torusMonomial_apply,norm_prod,norm_zpow,coord_norm,one_zpow,Finset.prod_const_one]

private theorem coord_add_inv (t : Torus N) (i : Fin N) :
    coord t i+(coord t i)⁻¹ = 2*(coord t i).re := by
  rw [← coord_star]
  apply Complex.ext
  · simp [Complex.mul_re]; ring
  · simp [Complex.mul_im]

/-- Exact product Laurent series for the true Wilson weight on its
determinant-one torus. -/
theorem hasSum_wilson_torus (β : ℝ) (t : Torus N) :
    HasSum (fun m : Fin N → ℤ => besselProduct (β/N) m * torusMonomial m t)
      (wilsonUnshifted β t.val) := by
  let α := β/(N:ℝ)
  let f (i : Fin N) (q : ℤ) := (modifiedBesselI q.natAbs α:ℂ)*coord t i^q
  have hs (i : Fin N) : Summable (fun q => ‖f i q‖) := by
    simpa only [f,norm_mul,Complex.norm_real,norm_zpow,coord_norm,one_zpow,mul_one]
      using summable_modifiedBesselI_norm α
  have h := finProduct_hasSum f _ (fun i => hasSum_modifiedBesselI_laurent α (coord_norm t i)) hs
  have he :
      (∏ i : Fin N, Complex.exp ((α/2:ℝ)*(coord t i+(coord t i)⁻¹))) =
        wilsonUnshifted β t.val := by
    simp_rw [coord_add_inv,show ∀ x : ℝ, ((α/2:ℝ):ℂ)*(2*(x:ℂ)) = ((α*x:ℝ):ℂ) by
      intro x; push_cast; ring,← Complex.ofReal_exp]
    rw [← Complex.ofReal_prod,← Real.exp_sum,wilsonUnshifted_apply]
    congr 2
    rw [matrix_eq_diagonal t,Matrix.trace_diagonal,Complex.re_sum,← Finset.mul_sum]
    dsimp [α]
    ring
  rw [he] at h
  convert h using 1
  funext m
  simp only [f,Finset.prod_mul_distrib,besselProduct,torusMonomial_apply,α]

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

/-- The full shifted moment of the unshifted Wilson weight: the
integer sector sum converges absolutely, not just conditionally.
No Dirac-comb distribution is used. -/
theorem hasSum_wilson_torus_moment (hN : 0<N) (β : ℝ) (n : Fin N → ℤ) :
    HasSum (fun q : ℤ => besselProduct (β/N) (fun i => q-n i))
      (∫ t, wilsonUnshifted β t.val * torusMonomial n t ∂torusHaar N) ∧
    Summable (fun q : ℤ => ‖besselProduct (β/N) (fun i => q-n i)‖) := by
  classical
  let α := β/(N:ℝ)
  let C := {m : Fin N → ℤ | ∃ q : ℤ, ∀ i, (m+n) i=q}
  let F (m : Fin N → ℤ) (t : Torus N) := besselProduct α m * torusMonomial (m+n) t
  have hi (m : Fin N → ℤ) : Integrable (F m) (torusHaar N) :=
    (continuous_const.mul (torusMonomial (m+n)).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hn (m : Fin N → ℤ) : (∫ t, ‖F m t‖ ∂torusHaar N) = ‖besselProduct α m‖ := by
    simp only [F,norm_mul,torusMonomial_norm,mul_one,integral_const,probReal_univ,one_smul]
  have hs : Summable (fun m => ∫ t, ‖F m t‖ ∂torusHaar N) := by
    simpa only [hn] using besselProduct_norm_summable (N := N) α
  have h := hasSum_integral_of_summable_integral_norm hi hs
  have hsum (t : Torus N) : (∑' m, F m t) = wilsonUnshifted β t.val * torusMonomial n t := by
    simpa only [F,torusMonomial_add,ContinuousMap.mul_apply,← mul_assoc] using
      ((hasSum_wilson_torus β t).mul_right (torusMonomial n t)).tsum_eq
  simp_rw [hsum] at h
  have he (m : Fin N → ℤ) : (∫ t, F m t ∂torusHaar N) = C.indicator (besselProduct α) m := by
    change (∫ t, besselProduct α m * torusMonomial (m+n) t ∂torusHaar N) = _
    rw [integral_const_mul,integral_monomial hN]
    change besselProduct α m * (if m∈C then 1 else 0) = _
    rw [Set.indicator_apply]
    split_ifs <;> simp
  simp_rw [he] at h
  have hq := (besselProduct_norm_summable (N := N) α).comp_injective
    (Subtype.val_injective.comp (constantShiftEquiv hN n).injective)
  change Summable (fun q : ℤ => ‖besselProduct α (fun i => q-n i)‖) at hq
  refine ⟨?_,hq⟩
  have hz := h.tsum_eq
  rw [← _root_.tsum_subtype] at hz
  have hz' := ((constantShiftEquiv hN n).tsum_eq (fun m : C => besselProduct α m.val)).trans hz
  exact hz' ▸ hq.of_norm.hasSum

end TruthMines.Core.MeasureTheory.GaugeTheory.SUNWilsonCharacter
