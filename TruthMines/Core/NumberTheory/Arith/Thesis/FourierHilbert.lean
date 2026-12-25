/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Arith.Thesis.FourierSeries
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-! # Compact quotient Fourier--Plancherel

A complete separating character system on an actual compact Hausdorff
additive quotient forms an orthonormal Hilbert basis with its normalized
fundamental-domain measure. In particular the mixed Fourier coefficient
pairing is absolutely summable and satisfies Parseval.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Filter MeasureTheory MeasureTheory.Measure Set Topology
open scoped Classical Topology Pointwise InnerProductSpace ENNReal
namespace TruthMines.Core.NumberTheory.Arith.Thesis
section
variable {G : Type*} [AddCommGroup G] [TopologicalSpace G]
  [IsTopologicalAddGroup G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [μ.IsAddHaarMeasure]

/-- Suppose an actual compact quotient of an additive group is supplied with
a separating character system which is nontrivial at each nonzero label.
With normalized quotient measure these characters form a Hilbert basis of
the actual L² space. Specializing to the additive adeles and their finite
products yields ordinary Fourier–Parseval without an absolute-summability
assumption. The same quotient character system is used by quotient_series. -/
lemma quotient_characterHilbertBasis [SecondCountableTopology G] [T2Space G]
    {H : AddSubgroup G} [IsClosed (H : Set G)] [Countable H]
    [CompactSpace (G ⧸ H)] {Γ : Type*} [AddCommGroup Γ]
    {s : Set G} (hs : IsAddFundamentalDomain H s μ) (hvol : μ s = 1)
    (χ : Γ → AddChar G ℂ) (hc : ∀ i,Continuous (χ i))
    (h0 : ∀ x,χ 0 x=1)
    (hadd : ∀ i j x,χ (i+j) x=χ i x*χ j x)
    (hn : ∀ i x,‖χ i x‖=1)
    (hper : ∀ i (g : H),χ i g=1)
    (hsep : ∀ x,(∀ i,χ i x=1)→x∈H)
    (hne : ∀ i,i≠0→∃ x,χ i x≠1) :
    let _ : MeasurableSpace (G ⧸ H) := borel _
    have _ : BorelSpace (G ⧸ H) := ⟨rfl⟩
    let ν := (μ.restrict s).map (QuotientAddGroup.mk' H)
    let _ : IsProbabilityMeasure ν := ⟨by
      change ((μ.restrict s).map (QuotientAddGroup.mk' H)) univ = 1
      have hq : Measurable (QuotientAddGroup.mk' H) := (QuotientAddGroup.continuous_mk (N:=H)).measurable
      rw [Measure.map_apply hq MeasurableSet.univ,
        Set.preimage_univ,Measure.restrict_apply_univ,hvol]⟩
    ∃ (P : Γ→C(G ⧸ H,ℂ)) (b : HilbertBasis Γ ℂ (Lp ℂ 2 ν)),
      (∀ i (x : G),P i ↑x=χ i x) ∧ (∀ i,b i=ContinuousMap.toLp 2 ν ℂ (P i)) := by
  classical
  let : MeasurableSpace (G ⧸ H) := borel _
  have : BorelSpace (G ⧸ H) := ⟨rfl⟩
  let q := QuotientAddGroup.mk' H
  have hq : Topology.IsQuotientMap q := QuotientAddGroup.isQuotientMap_mk H
  let ν := (μ.restrict s).map q
  have hv : ν univ=1 := by simp [ν,Measure.map_apply hq.continuous.measurable,hvol]
  have : IsProbabilityMeasure ν := ⟨hv⟩
  have : ν.IsOpenPosMeasure := quotient_pos hs
  have : T3Space (G ⧸ H) := inferInstance
  have : SecondCountableTopology (G ⧸ H) :=
    Topology.IsOpenQuotientMap.secondCountableTopology
      ⟨QuotientAddGroup.mk_surjective,hq.continuous,QuotientAddGroup.isOpenMap_coe⟩
  have : TopologicalSpace.MetrizableSpace (G ⧸ H) :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable _
  have : ν.WeaklyRegular := inferInstance
  obtain ⟨P,hP,hP0,hPa,hPn,hPs,hPint⟩ :=
    quotient_characterSystem hs χ hc h0 hadd hn hper hsep hne
  let u : C(G⧸H,ℂ) →L[ℂ] Lp ℂ 2 ν := ContinuousMap.toLp 2 ν ℂ
  have hPconj (i : Γ) (z : G⧸H) : starRingEnd ℂ (P i z)=P (-i) z := by
    rw [←Complex.inv_eq_conj (hPn i z)]
    symm
    apply eq_inv_of_mul_eq_one_left
    change (P (-i)*P i) z=1
    rw [←hPa,neg_add_cancel,hP0]
    rfl
  have horth : Orthonormal ℂ (fun i=>u (P i)) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [ContinuousMap.inner_toLp ν (P i) (P j)]
    simp_rw [hPconj]
    have he : (fun z=>P j z*P (-i) z) = P (j-i) := by
      funext z
      rw [sub_eq_add_neg,hPa]
      rfl
    rw [he]
    by_cases hij : i=j
    · subst j
      rw [sub_self,hP0,ite_eq_left rfl]
      change (∫ _ : G⧸H,(1:ℂ) ∂ν)=1
      simp
    · rw [ite_eq_right hij]
      exact hPint _ (sub_ne_zero.mpr (Ne.symm hij))
  have hbot : (Submodule.span ℂ (Set.range fun i=>u (P i)))ᗮ=⊥ := by
    rw [Submodule.eq_bot_iff]
    intro y hy
    have honP (i : Γ) : ⟪y,u (P i)⟫_ℂ=0 :=
      inner_eq_zero_symm.mp (hy _ (Submodule.subset_span ⟨i,rfl⟩))
    have hcont (f : C(G⧸H,ℂ)) : ⟪y,u f⟫_ℂ=0 :=
      closure_minimal (t:={f : C(G⧸H,ℂ)|⟪y,u f⟫_ℂ=0}) (fun g hg=>by
        change ⟪y,u g⟫_ℂ=0
        induction hg using Submodule.span_induction with
        | mem _ hm=>obtain ⟨i,rfl⟩:=hm;exact honP i
        | zero=>simp
        | add _ _ _ _ ha hb=>rw [map_add,inner_add_right,ha,hb,add_zero]
        | smul _ _ _ ha=>rw [map_smul,inner_smul_right,ha,mul_zero])
        (isClosed_eq (by fun_prop) continuous_const)
        (span_dense P hP0 hPa hPn hPs f)
    have hL2 (z : Lp ℂ 2 ν) : ⟪y,z⟫_ℂ=0 := by
      have hdense : Dense (Set.range u) :=
        ContinuousMap.toLp_denseRange (α:=G⧸H) (E:=ℂ) (p:=2) (μ:=ν) ℂ ENNReal.ofNat_ne_top
      exact closure_minimal (t:={z : Lp ℂ 2 ν|⟪y,z⟫_ℂ=0})
        (by rintro _ ⟨f,rfl⟩;exact hcont f)
        (isClosed_eq (by fun_prop) continuous_const) (hdense z)
    exact inner_self_eq_zero.mp (hL2 y)
  let b : HilbertBasis Γ ℂ (Lp ℂ 2 ν) := HilbertBasis.mkOfOrthogonalEqBot horth hbot
  refine ⟨P,b,hP,fun i=>?_⟩
  exact congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot horth hbot) i


/-- The full compact additive Fourier–Parseval pairing. The mixed
coefficient series is absolutely summable without separate smoothness
or summability hypotheses on the continuous functions. -/
lemma quotient_characterParseval [SecondCountableTopology G] [T2Space G]
    {H : AddSubgroup G} [IsClosed (H : Set G)] [Countable H]
    [CompactSpace (G ⧸ H)] {Γ : Type*} [AddCommGroup Γ]
    {s : Set G} (hs : IsAddFundamentalDomain H s μ) (hvol : μ s = 1)
    (χ : Γ → AddChar G ℂ) (hc : ∀ i,Continuous (χ i))
    (h0 : ∀ x,χ 0 x=1)
    (hadd : ∀ i j x,χ (i+j) x=χ i x*χ j x)
    (hn : ∀ i x,‖χ i x‖=1)
    (hper : ∀ i (g : H),χ i g=1)
    (hsep : ∀ x,(∀ i,χ i x=1)→x∈H)
    (hne : ∀ i,i≠0→∃ x,χ i x≠1)
    (f g : G→ℂ) (hf : Continuous f) (hg : Continuous g)
    (hpf : ∀ (a : H) x,f (a +ᵥ x)=f x)
    (hpg : ∀ (a : H) x,g (a +ᵥ x)=g x) :
    let cf (f : G→ℂ) (i : Γ) := ∫ x in s,f x*χ (-i) x ∂μ
    Summable (fun i=>‖cf f i‖*‖cf g i‖) ∧
    HasSum (fun i=>cf f i * starRingEnd ℂ (cf g i))
      (∫ x in s,f x*starRingEnd ℂ (g x) ∂μ) := by
  classical
  let : MeasurableSpace (G ⧸ H) := borel _
  have : BorelSpace (G ⧸ H) := ⟨rfl⟩
  let q := QuotientAddGroup.mk' H
  have hq : Continuous q := QuotientAddGroup.continuous_mk
  let ν := (μ.restrict s).map q
  have hv : ν univ=1 := by simp [ν,Measure.map_apply hq.measurable,hvol]
  have : IsProbabilityMeasure ν := ⟨hv⟩
  obtain ⟨P,b,hP,hb⟩ := quotient_characterHilbertBasis hs hvol χ hc h0 hadd hn hper hsep hne
  obtain ⟨F,hF⟩ := lift_periodic f hf hpf
  obtain ⟨G',hG⟩ := lift_periodic g hg hpg
  let u : C(G⧸H,ℂ) →L[ℂ] Lp ℂ 2 ν := ContinuousMap.toLp 2 ν ℂ
  have hi_eq (v : G⧸H→ℂ) (hc : Continuous v) :
      ∫ z,v z ∂ν = ∫ x in s,v (q x) ∂μ :=
    integral_map hq.measurable.aemeasurable hc.aestronglyMeasurable
  have hχneg (i : Γ) (x : G) : starRingEnd ℂ (χ i x)=χ (-i) x := by
    rw [←Complex.inv_eq_conj (hn i x)]
    symm
    apply eq_inv_of_mul_eq_one_left
    rw [←hadd,neg_add_cancel,h0]
  let cf (f : G→ℂ) (i : Γ) := ∫ x in s,f x*χ (-i) x ∂μ
  have hcoeff (V : C(G⧸H,ℂ)) (v : G→ℂ) (hV : ∀ x : G,V ↑x=v x) (i : Γ) :
      ⟪b i,u V⟫_ℂ=cf v i := by
    rw [hb,ContinuousMap.inner_toLp ν (P i) V,
        hi_eq (fun z=>V z*starRingEnd ℂ (P i z)) (V.continuous.mul (continuous_star.comp (P i).continuous))]
    unfold cf
    apply integral_congr_ae
    filter_upwards [] with x
    rw [show V (q x)=v x from hV x,show P i (q x)=χ i x from hP i x,hχneg]
  have hpair : ⟪u G',u F⟫_ℂ=∫ x in s,f x*starRingEnd ℂ (g x) ∂μ := by
    rw [ContinuousMap.inner_toLp ν G' F,
      hi_eq (fun z=>F z*starRingEnd ℂ (G' z)) (F.continuous.mul (continuous_star.comp G'.continuous))]
    apply integral_congr_ae
    filter_upwards [] with x
    rw [show F (q x)=f x from hF x,show G' (q x)=g x from hG x]
  change Summable (fun i=>‖cf f i‖*‖cf g i‖) ∧
    HasSum (fun i=>cf f i*starRingEnd ℂ (cf g i)) _
  constructor
  · have h := lp.summable_mul (by rw [ENNReal.toReal_ofNat, Real.holderConjugate_iff]; norm_num)
        (b.repr (u F)) (b.repr (u G'))
    simpa only [HilbertBasis.repr_apply_apply,hcoeff F f hF,hcoeff G' g hG] using h
  · have h := b.hasSum_inner_mul_inner (u G') (u F)
    rw [hpair] at h
    convert h using 1
    funext i
    rw [hcoeff F f hF,←inner_conj_symm (u G') (b i),hcoeff G' g hG,mul_comm]



variable {H : AddSubgroup G} [Countable H] [CompactSpace (G ⧸ H)]
  {Γ : Type*} [AddCommGroup Γ] {s : Set G}

theorem quotient_zero_of_fourier_zero (hs : IsAddFundamentalDomain H s μ)
    (hvol : μ s = 1) (χ : Γ → AddChar G ℂ) (hc : ∀ i, Continuous (χ i))
    (h0 : ∀ x, χ 0 x = 1)
    (hadd : ∀ i j x, χ (i+j) x = χ i x * χ j x)
    (hn : ∀ i x, ‖χ i x‖ = 1) (hper : ∀ i (h : H), χ i h = 1)
    (hsep : ∀ x, (∀ i, χ i x = 1) → x ∈ H)
    (hne : ∀ i, i ≠ 0 → ∃ x, χ i x ≠ 1)
    (f : G → ℂ) (hf : Continuous f) (hp : ∀ (h : H) x, f (h +ᵥ x) = f x)
    (hz : ∀ i, ∫ x in s, f x * χ (-i) x ∂μ = 0) :
    f = 0 := by
  funext x
  let g : G → ℂ := fun y => f (x+y)
  have hg : Continuous g := hf.comp (continuous_const.add continuous_id)
  have hgp (q : H) (y : G) : g (q+ᵥy) = g y := by
    change f (x+(q.val+y)) = f (x+y)
    rw [show x+(q.val+y) = q.val+(x+y) by abel]
    exact hp q (x+y)
  have hg0 (a : Γ) : (∫ y in s, g y * χ (-a) y ∂μ) = 0 := by
    let F : G → ℂ := fun y => f y * χ (-a) y
    have hFp (q : H) (y : G) : F (q+ᵥy) = F y := by
      change f (q+ᵥy) * χ (-a) (q.val+y) = f y * χ (-a) y
      rw [hp,AddChar.map_add_eq_mul,hper,one_mul]
    have hshift := (shift_add hs F hFp x).2
    have he (y : G) : g y * χ (-a) y = χ (-a) (-x) * F (x+y) := by
      have hχ : χ (-a) (-x) * χ (-a) (x+y) = χ (-a) y := by
        rw [← AddChar.map_add_eq_mul,neg_add_cancel_left]
      simp only [g,F]
      rw [← hχ]
      ring
    simp_rw [he]
    rw [integral_const_mul,hshift]
    change χ (-a) (-x) * (∫ y in s, f y * χ (-a) y ∂μ) = 0
    rw [hz,mul_zero]
  have hmeas : μ s ≠ ⊤ := by rw [hvol]; exact ENNReal.one_ne_top
  have he := quotient_series hs hmeas χ hc h0 hadd hn hper hsep hne g hg hgp
    (fun _ => 0) (by simp) hg0
  simpa [g,Measure.real,hvol] using he.symm

end
end TruthMines.Core.NumberTheory.Arith.Thesis
end
