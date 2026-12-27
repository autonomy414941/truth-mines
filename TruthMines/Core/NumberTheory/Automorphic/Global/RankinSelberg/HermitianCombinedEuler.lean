/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.HermitianEulerAbscissa
public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.CuspidalPartialContinuation
public import TruthMines.Core.Analysis.Meromorphic.HermitianReflection

/-! # The genuine four-pair Hermitian Euler product -/

@[expose] public noncomputable section
set_option autoImplicit false
open Matrix NumberField Filter Topology Set
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet
open TruthMines.Core.RepresentationTheory
open TruthMines.Core.NumberTheory.Automorphic.Spherical
open TruthMines.Core.Analysis.Meromorphic
open MeasureTheory
open scoped Classical ENNReal ComplexConjugate
namespace TruthMines.Core.NumberTheory.Automorphic.Global

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

private theorem satake_conj_bound {m : ℕ} (F : Finset (FinPlace K))
    (a : FinPlace K→SatakeParameter m) (σ : ℝ)
    (ha : ∀ v∉F,∀ z∈(a v).eigenvalues,‖(z:ℂ)‖≤(v.asIdeal.absNorm:ℝ)^σ) :
    ∀ v∉F,∀ z∈(a v).conj.eigenvalues,‖(z:ℂ)‖≤(v.asIdeal.absNorm:ℝ)^σ := by
  intro v hv z hz
  obtain ⟨u,hu,rfl⟩ := Multiset.mem_map.mp hz
  change ‖star (u:ℂ)‖≤_
  rw [norm_star]
  exact ha v hv u hu

private theorem satake_det_norm {m : ℕ} (a : SatakeParameter m) (ha : a.conj=a.reciprocal) :
    ‖a.complexEigenvalues.prod‖=1 := by
  let m := a.complexEigenvalues
  have h₁ : a.conj.complexEigenvalues=m.map (starRingEnd ℂ) := by
    change (a.eigenvalues.map (Units.map (starRingEnd ℂ).toMonoidHom)).map Units.val =
      (a.eigenvalues.map Units.val).map (starRingEnd ℂ)
    rw [Multiset.map_map,Multiset.map_map]
    rfl
  have h₂ : a.reciprocal.complexEigenvalues=m.map Inv.inv := by
    change (a.eigenvalues.map (fun u => u⁻¹)).map Units.val =
      (a.eigenvalues.map Units.val).map Inv.inv
    rw [Multiset.map_map,Multiset.map_map]
    exact Multiset.map_congr rfl (fun u _ => Units.val_inv_eq_inv_val u)
  have hm := congrArg SatakeParameter.complexEigenvalues ha
  rw [h₁,h₂] at hm
  have h := congrArg Multiset.prod hm
  rw [m.prod_hom (starRingEnd ℂ),Multiset.prod_map_inv'] at h
  have hn : ‖m.prod‖=‖m.prod‖⁻¹ := by
    have he := congrArg norm h
    simpa only [starRingEnd_apply,norm_star,norm_inv] using he
  have hne : m.prod≠0 := by
    apply Multiset.prod_ne_zero
    intro hz
    change 0 ∈ a.eigenvalues.map Units.val at hz
    obtain ⟨u,_,he⟩ := Multiset.mem_map.mp hz
    exact Units.ne_zero u he
  have hs : ‖m.prod‖*‖m.prod‖=1 := by
    nth_rw 2 [hn]
    exact mul_inv_cancel₀ (norm_ne_zero_iff.mpr hne)
  nlinarith [norm_nonneg m.prod]

/-- The standard isobaric sum of the two underlying Satake systems. -/
def hermitianPairParameter (a b : SatakeParameter (n+1)) :
    SatakeParameter (2*(n+1)) :=
  (SatakeParameter.finsetDirectSum (Finset.univ:Finset (Fin 2)) ![a,b]).cast (by simp)

private theorem hermitianPairParameter_eigenvalues (a b : SatakeParameter (n+1)) :
    (hermitianPairParameter a b).eigenvalues=a.eigenvalues+b.eigenvalues := by
  rw [hermitianPairParameter,SatakeParameter.eigenvalues_cast]
  unfold SatakeParameter.finsetDirectSum SatakeParameter.eigenvalues
  simp [Fin.univ_succ,Finset.cons_val]

private theorem hermitianPairParameter_complexEigenvalues (a b : SatakeParameter (n+1)) :
    (hermitianPairParameter a b).complexEigenvalues=a.complexEigenvalues+b.complexEigenvalues := by
  unfold SatakeParameter.complexEigenvalues
  rw [hermitianPairParameter_eigenvalues,Multiset.map_add]

private theorem hermitianPairParameter_bound (F : Finset (FinPlace K))
    (a b : FinPlace K→SatakeParameter (n+1)) (σ : ℝ)
    (ha : ∀ v∉F,∀ z∈(a v).eigenvalues,‖(z:ℂ)‖≤(v.asIdeal.absNorm:ℝ)^σ)
    (hb : ∀ v∉F,∀ z∈(b v).eigenvalues,‖(z:ℂ)‖≤(v.asIdeal.absNorm:ℝ)^σ) :
    ∀ v∉F,∀ z∈(hermitianPairParameter (a v) (b v)).eigenvalues,‖(z:ℂ)‖≤(v.asIdeal.absNorm:ℝ)^σ := by
  intro v hv z hz
  rw [hermitianPairParameter_eigenvalues,Multiset.mem_add] at hz
  exact hz.elim (ha v hv z) (hb v hv z)

private theorem hermitianPairParameter_det (a b : SatakeParameter (n+1))
    (ha : a.conj=a.reciprocal) (hb : b.conj=b.reciprocal) :
    ‖(hermitianPairParameter a b).complexEigenvalues.prod‖=1 := by
  rw [hermitianPairParameter_complexEigenvalues,Multiset.prod_add,norm_mul,
    satake_det_norm a ha,satake_det_norm b hb,mul_one]

private theorem hermitianPair_eulerDen (a b : SatakeParameter (n+1)) (v : FinPlace K) (s : ℂ) :
    ((hermitianPairParameter a b).tensor (hermitianPairParameter a b).conj).eulerDen v s=
      (a.tensor a.conj).eulerDen v s*(b.tensor b.conj).eulerDen v s*
      (a.tensor b.conj).eulerDen v s*(b.tensor a.conj).eulerDen v s := by
  simp only [eulerDen_tensor_conj_eval_eq_prod,hermitianPairParameter_complexEigenvalues,
    eigenProducts,Multiset.add_product,Multiset.product_add,Multiset.map_add,Multiset.prod_add]
  ring

theorem partialRankinSelbergL_four_pair
    (F : Finset (FinPlace K)) (a b : FinPlace K→SatakeParameter (n+1)) (σ : ℝ)
    (ha : ∀ v∉F,∀ z∈(a v).eigenvalues,‖(z:ℂ)‖≤(v.asIdeal.absNorm:ℝ)^σ)
    (hb : ∀ v∉F,∀ z∈(b v).eigenvalues,‖(z:ℂ)‖≤(v.asIdeal.absNorm:ℝ)^σ)
    (s : ℂ) (hs : 2*σ+1<s.re) :
    partialRankinSelbergL F (fun v=>hermitianPairParameter (a v) (b v))
      (fun v=>(hermitianPairParameter (a v) (b v)).conj) s=
      partialRankinSelbergL F a (fun v=>(a v).conj) s*
      partialRankinSelbergL F b (fun v=>(b v).conj) s*
      partialRankinSelbergL F a (fun v=>(b v).conj) s*
      partialRankinSelbergL F b (fun v=>(a v).conj) s := by
  have hσ : σ+σ+1<s.re := by linarith
  have hAc := satake_conj_bound F a σ ha
  have hBc := satake_conj_bound F b σ hb
  have hAA := (partialRankinSelbergL_hasProd_and_ne_zero F a (fun v=>(a v).conj) ha hAc hσ).1
  have hBB := (partialRankinSelbergL_hasProd_and_ne_zero F b (fun v=>(b v).conj) hb hBc hσ).1
  have hAB := (partialRankinSelbergL_hasProd_and_ne_zero F a (fun v=>(b v).conj) ha hBc hσ).1
  have hBA := (partialRankinSelbergL_hasProd_and_ne_zero F b (fun v=>(a v).conj) hb hAc hσ).1
  have h := ((hAA.mul hBB).mul hAB).mul hBA
  rw [←h.tprod_eq]
  unfold partialRankinSelbergL
  apply tprod_congr
  intro v
  rw [hermitianPair_eulerDen]
  simp [_root_.mul_inv_rev,mul_assoc,mul_comm,mul_left_comm]

private theorem spectralUnit_reflect (v : FinPlace K) (s : ℂ) :
    conj (spectralUnit v (conj s):ℂ)=(spectralUnit v s:ℂ) := by
  simp only [spectralUnit_val]
  have he : (v.asIdeal.absNorm:ℂ).arg≠Real.pi := by simp [Real.pi_ne_zero.symm]
  simpa only [map_natCast,map_neg] using (Complex.conj_cpow (v.asIdeal.absNorm:ℂ) (-s) he).symm

private theorem eulerDen_reflect (a b : SatakeParameter (n+1)) (v : FinPlace K) (s : ℂ) :
    conj ((a.tensor b.conj).eulerDen v (conj s))=(b.tensor a.conj).eulerDen v s := by
  rw [eulerDen_tensor_conj_eval_eq_prod,eulerDen_tensor_conj_eval_eq_prod]
  rw [←Multiset.prod_hom _ (starRingEnd ℂ)]
  unfold eigenProducts
  rw [←Multiset.map_swap_product a.complexEigenvalues b.complexEigenvalues]
  simp only [Multiset.map_map,Function.comp_def]
  apply congrArg Multiset.prod
  apply Multiset.map_congr rfl
  intro p _
  have hs : star (spectralUnit v (star s):ℂ)=(spectralUnit v s:ℂ) := by
    simpa only [starRingEnd_apply] using spectralUnit_reflect v s
  simp only [map_sub,map_one,map_mul,starRingEnd_apply,star_star,hs,Prod.fst_swap,Prod.snd_swap]
  ring

/-- The true reflected cross Euler product equals the reverse pair. -/
theorem partialRankinSelbergL_reflect
    (F : Finset (FinPlace K)) (a b : FinPlace K→SatakeParameter (n+1)) (σ : ℝ)
    (ha : ∀ v∉F,∀ z∈(a v).eigenvalues,‖(z:ℂ)‖≤(v.asIdeal.absNorm:ℝ)^σ)
    (hb : ∀ v∉F,∀ z∈(b v).eigenvalues,‖(z:ℂ)‖≤(v.asIdeal.absNorm:ℝ)^σ)
    (s : ℂ) (hs : 2*σ+1<s.re) :
    conj (partialRankinSelbergL F a (fun v=>(b v).conj) (conj s))=
      partialRankinSelbergL F b (fun v=>(a v).conj) s := by
  have hσ : σ+σ+1<(conj s).re := by simp; linarith
  have hAB := (partialRankinSelbergL_hasProd_and_ne_zero F a (fun v=>(b v).conj) ha
    (satake_conj_bound F b σ hb) hσ).1
  have hlim := Complex.continuous_conj.tendsto _ |>.comp hAB
  have hEq (S : Finset {v : FinPlace K//v∉F}) :
      conj (∏ v∈S,(((a v.val).tensor (b v.val).conj).eulerDen v.val (conj s))⁻¹)=
        ∏ v∈S,(((b v.val).tensor (a v.val).conj).eulerDen v.val s)⁻¹ := by
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro v _
    rw [map_inv₀,eulerDen_reflect]
  have hprod : HasProd (fun v : {v : FinPlace K//v∉F}=>(((b v.val).tensor (a v.val).conj).eulerDen v.val s)⁻¹)
      (conj (partialRankinSelbergL F a (fun v=>(b v).conj) (conj s))) := by
    simpa only [HasProd,Function.comp_def,hEq] using hlim
  exact hprod.tprod_eq.symm

private theorem order_one_le_of_analytic_zero {f : ℂ→ℂ}
    (hf : AnalyticAt ℂ f 1) (hz : f 1=0) :
    (1:WithTop ℤ)≤meromorphicOrderAt f 1 := by
  have he : meromorphicOrderAt f 1≠0 :=
    fun he => (hf.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mp he) hz
  have hpos := lt_of_le_of_ne hf.meromorphicOrderAt_nonneg (Ne.symm he)
  cases h : meromorphicOrderAt f 1 with
  | top => simp
  | coe k =>
    rw [h] at hpos
    change (0:WithTop ℤ)<(k:WithTop ℤ) at hpos
    exact_mod_cast (show 1≤k from by exact Int.add_one_le_iff.mpr (by exact_mod_cast hpos))

section Actual
variable (μ : Measure (normOneGL (n+1) K)) [μ.IsHaarMeasure]
variable (χ₁ χ₂ : Multiplicative ℝ→*Circle)
variable (S₁ S₂ : ClosedSubmodule ℂ (cuspHilbert μ))
variable (hS₁ : IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ₁) S₁)
variable (hS₂ : IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ₂) S₂)

/-- The equal-rank real-one case of Shahidi's nonvanishing conclusion
(Jacquet--Shalika II, section 3.7), by the four-pair positive-product
argument in Sarnak, Nonvanishing of L-functions on Re(s)=1, section 1,
equation (5), rather than the Eisenstein-series proof. Both true diagonal
simple poles and the off-diagonal continuation are on the same
finite exclusion set; all local determinant and root conditions
are deduced from the actual unitary cuspidal representations. -/
theorem CuspidalPartialRSSystems.cross_ne_zero
    (R : CuspidalPartialRSSystems (n:=n) μ χ₁ χ₂ S₁ S₂ hS₁ hS₂)
    (hdiff : χ₁≠χ₂∨S₁≠S₂) : R.cross.value 1≠0 := by
  intro hzero
  let σ : ℝ := ((n+1+(n+1)*(n+1)+1:ℕ):ℝ)
  let F := R.excluded
  let a := R.a
  let b := R.b
  let P := fun v=>hermitianPairParameter (a v) (b v)
  have hu₁ := closedAction_unitary (cuspHilbertAction μ (Nat.succ_pos n) χ₁) S₁ hS₁
    (cuspHilbertAction_unitary μ (Nat.succ_pos n) χ₁)
  have hu₂ := closedAction_unitary (cuspHilbertAction μ (Nat.succ_pos n) χ₂) S₂ hS₂
    (cuspHilbertAction_unitary μ (Nat.succ_pos n) χ₂)
  have ha (v : FinPlace K) (hv : v∉F) (z : ℂˣ) (hz : z∈(a v).eigenvalues) :
      ‖(z:ℂ)‖≤(v.asIdeal.absNorm:ℝ)^σ := by
    simpa only [σ,Real.rpow_natCast] using (R.satake₁ v hv).eigenvalue_growth hu₁ hz
  have hb (v : FinPlace K) (hv : v∉F) (z : ℂˣ) (hz : z∈(b v).eigenvalues) :
      ‖(z:ℂ)‖≤(v.asIdeal.absNorm:ℝ)^σ := by
    simpa only [σ,Real.rpow_natCast] using (R.satake₂ v hv).eigenvalue_growth hu₂ hz
  have hac (v : FinPlace K) (hv : v∉F) : (a v).conj=(a v).reciprocal :=
    (R.satake₁ v hv).conj_eq_reciprocal hu₁
  have hbc (v : FinPlace K) (hv : v∉F) : (b v).conj=(b v).reciprocal :=
    (R.satake₂ v hv).conj_eq_reciprocal hu₂
  have hP := hermitianPairParameter_bound F a b σ ha hb
  have hdet (v : FinPlace K) (hv : v∉F) : ‖(P v).complexEigenvalues.prod‖=1 :=
    hermitianPairParameter_det (a v) (b v) (hac v hv) (hbc v hv)
  let f := R.self₁.value
  let g := R.self₂.value
  let h := R.cross.value
  let k := hermitianReflect h
  let X := f*g*h*k
  have hf : MeromorphicOn f univ := R.self₁.nf.meromorphicOn
  have hg : MeromorphicOn g univ := R.self₂.nf.meromorphicOn
  have hh : MeromorphicOn h univ := R.cross.nf.meromorphicOn
  have hk : MeromorphicOn k univ := hermitianReflect_meromorphicOn hh
  have hX : MeromorphicOn X univ := ((hf.mul hg).mul hh).mul hk
  let D := toMeromorphicNFOn X univ
  have hD : MeromorphicNFOn D univ := meromorphicNFOn_toMeromorphicNFOn _ _
  have hDX (s : ℂ) : D=ᶠ[𝓝[≠] s] X := hX.toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ s)
  have hregular (r : ℝ) (hr : 0<r) : AnalyticAt ℂ D (r:ℂ) := by
    apply (hD (mem_univ _)).meromorphicOrderAt_nonneg_iff_analyticAt.mp
    rw [meromorphicOrderAt_congr (hDX _)]
    by_cases hr1 : r=1
    · subst r
      simp only [Complex.ofReal_one]
      have hh₁ := R.cross_regular hdiff
      have hk₁ : AnalyticAt ℂ k 1 := by simpa using hermitianReflect_analyticAt_real (f:=h) 1 hh₁
      have hk0 : k 1=0 := by simp [k,h,hermitianReflect,hzero]
      have h₁ := order_one_le_of_analytic_zero hh₁ hzero
      have h₂ := order_one_le_of_analytic_zero hk₁ hk0
      unfold X
      rw [meromorphicOrderAt_mul (((hf.mul hg).mul hh) _ (mem_univ _)) (hk _ (mem_univ _)),
        meromorphicOrderAt_mul ((hf.mul hg) _ (mem_univ _)) (hh _ (mem_univ _)),
        meromorphicOrderAt_mul (hf _ (mem_univ _)) (hg _ (mem_univ _))]
      change 0≤meromorphicOrderAt R.self₁.value 1+meromorphicOrderAt R.self₂.value 1+
        meromorphicOrderAt h 1+meromorphicOrderAt k 1
      rw [R.self₁_simple,R.self₂_simple]
      calc 0=(-1:WithTop ℤ)+(-1)+1+1 := by norm_num
           _≤_ := add_le_add (add_le_add_right h₁ _) h₂
    · have hx := ((R.self₁.regularReal r hr.ne' hr1).mul (R.self₂.regularReal r hr.ne' hr1)).mul
        (R.cross.regularReal r hr.ne' hr1)
      exact (hx.mul (hermitianReflect_analyticAt_real r (R.cross.regularReal r hr.ne' hr1))).meromorphicOrderAt_nonneg
  have hEqX (s : ℂ) (hs : 2*σ+1<s.re) :
      X s=partialRankinSelbergL F P (fun v=>(P v).conj) s := by
    have hconjA : partialRankinSelbergL F a (fun v=>(a v).reciprocal)=
        partialRankinSelbergL F a (fun v=>(a v).conj) :=
      partialRankinSelbergL_eq_of_eq_outside F (fun _ _=>rfl) (fun v hv=>(hac v hv).symm)
    have hconjB : partialRankinSelbergL F b (fun v=>(b v).reciprocal)=
        partialRankinSelbergL F b (fun v=>(b v).conj) :=
      partialRankinSelbergL_eq_of_eq_outside F (fun _ _=>rfl) (fun v hv=>(hbc v hv).symm)
    have hconjAB : partialRankinSelbergL F a (fun v=>(b v).reciprocal)=
        partialRankinSelbergL F a (fun v=>(b v).conj) :=
      partialRankinSelbergL_eq_of_eq_outside F (fun _ _=>rfl) (fun v hv=>(hbc v hv).symm)
    have hs' : 2*σ+1<(conj s).re := by simpa using hs
    change R.self₁.value s*R.self₂.value s*R.cross.value s*
      conj (R.cross.value (conj s))=_
    rw [R.self₁.agrees s hs,R.self₂.agrees s hs,R.cross.agrees s hs,R.cross.agrees _ hs',
      hconjA,hconjB,hconjAB,partialRankinSelbergL_reflect F a b σ ha hb s hs]
    exact (partialRankinSelbergL_four_pair F a b σ ha hb s hs).symm
  have hEqD (s : ℂ) (hs : 2*σ+1<s.re) :
      D s=partialRankinSelbergL F P (fun v=>(P v).conj) s := by
    have hP' := satake_conj_bound F P σ hP
    have han := partialRankinSelbergL_analyticAt F P (fun v=>(P v).conj) hP hP'
      (s:=s) (by linarith)
    have hnear : ∀ᶠ z in 𝓝 s,2*σ+1<z.re :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs
    have he : D=ᶠ[𝓝[≠] s] partialRankinSelbergL F P (fun v=>(P v).conj) :=
      (hDX s).trans (eventually_nhdsWithin_of_eventually_nhds
        (hnear.mono (fun z hz=>hEqX z hz)))
    exact (((hD (mem_univ s)).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds han.meromorphicNFAt).mp he).eq_of_nhds
  obtain ⟨r,hr,hn⟩ := hermitianPartialL_exists_positive_singularity F P (by omega) σ hP hdet D hD hEqD
  exact hn (hregular r hr)

end Actual

end TruthMines.Core.NumberTheory.Automorphic.Global
end
