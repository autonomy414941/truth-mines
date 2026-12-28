/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Analytic.LandauAbscissa
public import Mathlib.Analysis.Meromorphic.NormalForm
public import Mathlib.Analysis.Complex.Convex

/-! # Singularity of the exponential of a nonnegative Dirichlet series -/

@[expose] public noncomputable section
set_option autoImplicit false
open Complex Set Filter Topology
open scoped Classical ComplexOrder
namespace TruthMines.Core.NumberTheory.Analytic

/-- A genuine meromorphic exponential of a nonnegative Dirichlet
series cannot be regular at the finite real abscissa of convergence.
The logarithmic derivative avoids any choice of logarithm. -/
theorem not_analyticAt_of_meromorphic_exp_LSeries
    (a : ℕ→ℝ) (ha : ∀ n,0≤a n) (ha0 : a 0=0) (σ T : ℝ)
    (hσ : LSeries.abscissaOfAbsConv (fun n=>(a n:ℂ))=(σ:EReal))
    (hT : σ≤T) (D : ℂ→ℂ) (hD : MeromorphicNFOn D univ)
    (hEq : ∀ s : ℂ,T<s.re→D s=Complex.exp (LSeries (fun n=>(a n:ℂ)) s)) :
    ¬AnalyticAt ℂ D (σ:ℂ) := by
  intro hd
  let A (n : ℕ) := (a n:ℂ)
  let L := LSeries A
  let E (s : ℂ) := Complex.exp (L s)
  let H : Set ℂ := {s|σ<s.re}
  have hH : IsOpen H := isOpen_lt continuous_const Complex.continuous_re
  have hE (s : ℂ) (hs : s∈H) : AnalyticAt ℂ E s := by
    apply AnalyticAt.cexp
    exact LSeries_analyticOnNhd A s (by rw [hσ]; exact_mod_cast hs)
  have hmer : MeromorphicOn (D-E) H := by
    intro s hs
    exact (hD (mem_univ s)).meromorphicAt.sub (hE s hs).meromorphicAt
  let z₀ : ℂ := (T+1:ℝ)
  have hz₀ : z₀∈H := by change σ<((T+1:ℝ):ℂ).re; rw [Complex.ofReal_re]; linarith
  have hz' : T<z₀.re := by change T<((T+1:ℝ):ℂ).re; rw [Complex.ofReal_re]; linarith
  have hzero : meromorphicOrderAt (D-E) z₀=⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    apply eventually_nhdsWithin_of_eventually_nhds
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz'] with z hz
    exact sub_eq_zero.mpr (hEq z hz)
  have hEqH : ∀ s∈H,D s=E s := by
    intro s hs
    have hord := hmer.meromorphicOrderAt_eq_top_of_isPreconnected
      (convex_halfSpace_re_gt σ).isPreconnected hz₀ hs hzero
    have hg : D=ᶠ[𝓝[≠] s] E := by
      filter_upwards [meromorphicOrderAt_eq_top_iff.mp hord] with z hz
      exact sub_eq_zero.mp hz
    exact (((hD (mem_univ s)).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
      (hE s hs).meromorphicNFAt).mp hg).eq_of_nhds
  have hpos (r : ℝ) (hr : σ<r) : 1≤(D (r:ℂ)).re := by
    have hnonneg : 0≤L (r:ℂ) := by
      unfold L LSeries
      apply tsum_nonneg
      intro n
      apply LSeries.term_nonneg _ r
      rw [Complex.nonneg_iff]
      exact ⟨by simpa [A] using ha n,by simp [A]⟩
    rw [hEqH (r:ℂ) (by simpa [H] using hr)]
    have him := (Complex.nonneg_iff.mp hnonneg)
    change 1≤(Complex.exp (L (r:ℂ))).re
    rw [←Complex.re_add_im (L (r:ℂ)),him.2.symm,ofReal_zero,zero_mul,add_zero,
      ←Complex.ofReal_exp,Complex.ofReal_re]
    exact Real.one_le_exp him.1
  have hlim : Tendsto (fun r : ℝ=>(D (r:ℂ)).re) (𝓝[>] σ) (𝓝 (D (σ:ℂ)).re) :=
    ((Complex.continuous_re.continuousAt.comp (hd.continuousAt.comp
      Complex.continuous_ofReal.continuousAt)).tendsto).mono_left nhdsWithin_le_nhds
  have hDpos : 1≤(D (σ:ℂ)).re :=
    ge_of_tendsto hlim (by filter_upwards [self_mem_nhdsWithin] with r hr; exact hpos r hr)
  have hDne : D (σ:ℂ)≠0 := by
    intro hz; rw [hz,Complex.zero_re] at hDpos; exact one_pos.not_ge hDpos
  let b (n : ℕ) := a n*Real.log n
  have hb : ∀ n,0≤b n := fun n=>mul_nonneg (ha n) (Real.log_natCast_nonneg n)
  have hb0 : b 0=0 := by simp [b,ha0]
  have hbcast : (fun n=>(b n:ℂ))=LSeries.logMul A := by
    funext n
    simp [b,A,LSeries.logMul,Complex.natCast_log,Complex.ofReal_mul,mul_comm]
  have hba : LSeries.abscissaOfAbsConv (fun n=>(b n:ℂ))=(σ:EReal) := by
    rw [hbcast,LSeries.abscissaOfAbsConv_logMul,hσ]
  let F (s : ℂ) := -deriv D s/D s
  have hF : AnalyticAt ℂ F (σ:ℂ) := hd.deriv.neg.div hd hDne
  have hFL (s : ℂ) (hs : σ<s.re) : F s=LSeries (fun n=>(b n:ℂ)) s := by
    have hsH : s∈H := hs
    have hmem : ∀ᶠ z in 𝓝 s,z∈H := hH.mem_nhds hsH
    have heq : D=ᶠ[𝓝 s] E := hmem.mono (fun z hz=>hEqH z hz)
    have hderiv : deriv D s=E s*(-LSeries (LSeries.logMul A) s) := by
      rw [heq.deriv_eq]
      exact ((LSeries_hasDerivAt (show LSeries.abscissaOfAbsConv A<s.re by
        rw [hσ]; exact_mod_cast hs)).cexp).deriv
    rw [show F s= -deriv D s/D s from rfl,hderiv,hEqH s hsH,hbcast]
    have hne : E s≠0 := Complex.exp_ne_zero _
    field_simp
  exact (not_analyticAt_of_eq_LSeries_at_abscissa b hb hb0 σ hba F hFL) hF

end TruthMines.Core.NumberTheory.Analytic
end
