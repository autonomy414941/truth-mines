/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Topology.UniformSpace.UniformApproximation
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingClosedRangeEstimate5

@[expose] public noncomputable section

open Filter Finset Function Matrix Metric Real Set
open scoped ContDiff Real Topology

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace UnadaptedReslicing

lemma uniformCauchySeqOn_norm_iff {E : Type*} [NormedAddCommGroup E]
    {U : Set Vec4} {F : ℕ→Vec4→E} :
    UniformCauchySeqOn F atTop U ↔ ∀ ε>0, ∃ N : ℕ, ∀ m≥N, ∀ n≥N, ∀ x∈U,
      ‖F m x-F n x‖<ε := by
  rw [Metric.uniformCauchySeqOn_iff]
  simp only [dist_eq_norm]

lemma tendstoUniformlyOn_norm_iff {E : Type*} [NormedAddCommGroup E]
    {U : Set Vec4} {F : ℕ→Vec4→E} {f : Vec4→E} :
    TendstoUniformlyOn F f atTop U ↔ ∀ ε>0, ∀ᶠ n in atTop, ∀ x∈U, ‖F n x-f x‖<ε := by
  rw [Metric.tendstoUniformlyOn_iff]
  simp only [dist_eq_norm,norm_sub_rev]

lemma exists_uniformLimit_of_cauchy {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {U : Set Vec4} {F : ℕ→Vec4→E}
    (hF : UniformCauchySeqOn F atTop U) :
    ∃ f : Vec4→E, TendstoUniformlyOn F f atTop U := by
  have hh (x : Vec4) (hx : x∈U) : ∃ v : E, Tendsto (fun n => F n x) atTop (𝓝 v) := by
    apply cauchySeq_tendsto_of_complete
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.uniformCauchySeqOn_iff.mp hF ε hε
    exact ⟨N,fun m hm n hn => hN m hm n hn x hx⟩
  classical
  let f := fun x => if hx : x∈U then Classical.choose (hh x hx) else 0
  refine ⟨f,hF.tendstoUniformlyOn_of_tendsto fun x hx => ?_⟩
  simpa only [f,dite_eq_left hx] using Classical.choose_spec (hh x hx)

lemma fderiv_radial_comp {U K : Set Vec4} (hU : IsOpen U) (hKU : K⊆U)
    {r : Vec4→Vec4} (hr : MapsTo r U K) (hrs : ContDiffOn ℝ (⊤ : ℕ∞) r U)
    {f : Vec4→ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (heq : ∀ x∈U, f (r x)=f x) {x : Vec4} (hx : x∈U) :
    fderiv ℝ f x=(fderiv ℝ f (r x)).comp (fderiv ℝ r x) := by
  have hd := ((hf.contDiffAt (hU.mem_nhds (hKU (hr hx)))).differentiableAt (by simp))
  have hdR := ((hrs.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))
  have hh := hd.hasFDerivAt.comp x hdR.hasFDerivAt
  have hev : f=ᶠ[𝓝 x] f ∘ r := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact (heq y hy).symm
  rw [hev.fderiv_eq (𝕜:=ℝ),hh.fderiv]

/-- Cauchy source bounds force Cauchy values and first derivatives
of the normalized radial-constant solutions. -/
lemma hessianSolution_difference_bound {U K : Set Vec4} (hU : IsOpen U) (hKU : K⊆U)
    (hK : IsCompact K) {p₀ : Vec4} (hp₀ : p₀∈K)
    {r : Vec4→Vec4} (hr : MapsTo r U K) (hrs : ContDiffOn ℝ (⊤ : ℕ∞) r U)
    {L c cr δ : ℝ} (hL : 0≤L) (hc : 0≤c) (_hcr : 0≤cr) (hδ : 0≤δ)
    (hrb : ∀ x∈U, ‖fderiv ℝ r x‖≤cr)
    (hpath : ∀ p∈K, ∀ q∈K, Nonempty (ThreePaths4 K L p q))
    {C : Vec4→Grad4→L[ℝ] Hess4}
    (hC : ∀ x∈U, ∀ v : Grad4, ‖C x v‖≤c*‖v‖)
    {f g : Vec4→ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U)
    (hfr : ∀ x∈U, f (r x)=f x) (hgr : ∀ x∈U, g (r x)=g x)
    (hf0 : f p₀=0) (hg0 : g p₀=0)
    {R S : Vec4→Hess4}
    (hR : ∀ x∈U, ‖R x-S x‖≤δ)
    (hfe : ∀ x∈K, fderiv ℝ (fderiv ℝ f) x=C x (fderiv ℝ f x)+R x)
    (hge : ∀ x∈K, fderiv ℝ (fderiv ℝ g) x=C x (fderiv ℝ g x)+S x) :
    let b₁ := gronwallBound 0 (c*L) L 1
    let b₂ := gronwallBound b₁ (c*L) L 1
    let B := |gronwallBound b₂ (c*L) L 1|+1
    ∀ x∈U, ‖f x-g x‖≤3*B*L*δ ∧
      ‖fderiv ℝ f x-fderiv ℝ g x‖≤B*cr*δ := by
  let u := fun x => f x-g x
  have hu : ContDiffOn ℝ (⊤ : ℕ∞) u U := hf.sub hg
  have hur (x : Vec4) (hx : x∈U) : u (r x)=u x := by simp [u,hfr x hx,hgr x hx]
  have hu0 : u p₀=0 := by simp [u,hf0,hg0]
  have hd (x : Vec4) (hx : x∈U) :
      fderiv ℝ u x=fderiv ℝ f x-fderiv ℝ g x := by
    have hh := ((hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt.sub
      ((hg.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
    change HasFDerivAt u _ x at hh
    exact hh.fderiv
  have hdf : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ f) U := hf.fderiv_of_isOpen hU (by simp)
  have hdg : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ g) U := hg.fderiv_of_isOpen hU (by simp)
  have he (x : Vec4) (hx : x∈K) :
      fderiv ℝ (fderiv ℝ u) x=C x (fderiv ℝ u x)+(R x-S x) := by
    have hev : fderiv ℝ u=ᶠ[𝓝 x] fun y => fderiv ℝ f y-fderiv ℝ g y := by
      filter_upwards [hU.mem_nhds (hKU hx)] with y hy
      exact hd y hy
    rw [hev.fderiv_eq (𝕜:=ℝ)]
    have hh := ((hdf.contDiffAt (hU.mem_nhds (hKU hx))).differentiableAt (by simp)).hasFDerivAt.sub
      ((hdg.contDiffAt (hU.mem_nhds (hKU hx))).differentiableAt (by simp)).hasFDerivAt
    change HasFDerivAt (fun y => fderiv ℝ f y-fderiv ℝ g y) _ x at hh
    rw [hh.fderiv,hfe x hx,hge x hx,hd x (hKU hx),map_sub]
    abel
  let b₁ := gronwallBound 0 (c*L) L 1
  let b₂ := gronwallBound b₁ (c*L) L 1
  let b₃ := gronwallBound b₂ (c*L) L 1
  let B := |b₃|+1
  have hB : 0≤B := by positivity
  have hgrad : ∀ q∈K, ‖fderiv ℝ u q‖≤B*δ := by
    intro q hq
    have hh := pathGradient_global_bound hU hKU hK ⟨p₀,hp₀⟩ hr hu hur hc hδ hL
      (fun x hx => hC x (hKU hx)) (fun x hx => hR x (hKU hx))
      he hpath q hq
    exact hh.trans (mul_le_mul_of_nonneg_right (by dsimp [B]; linarith [le_abs_self b₃]) hδ)
  change ∀ x∈U, ‖f x-g x‖≤3*B*L*δ ∧ ‖fderiv ℝ f x-fderiv ℝ g x‖≤B*cr*δ
  intro x hx
  have hq := hr hx
  constructor
  · have hh := pathValue_global_bound hU hKU hu (mul_nonneg hB hδ) hgrad
      (Classical.choice (hpath p₀ hp₀ (r x) hq))
    rw [hu0,sub_zero,hur x hx] at hh
    change ‖u x‖≤3*B*L*δ
    linarith [hh]
  · rw [←hd x hx,fderiv_radial_comp hU hKU hr hrs hu hur hx]
    calc
      ‖(fderiv ℝ u (r x)).comp (fderiv ℝ r x)‖≤
          ‖fderiv ℝ u (r x)‖*‖fderiv ℝ r x‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _≤(B*δ)*cr := mul_le_mul (hgrad _ hq) (hrb x hx) (norm_nonneg _) (mul_nonneg hB hδ)
      _=B*cr*δ := by ring

/-- The normalized overdetermined Hessian system has closed image under
uniform convergence of its sources, provided the source limit is smooth.
Only the first-derivative path estimate is needed; the exact Hessian system
bootstraps the limit to all orders. -/
theorem normalizedHessian_closedRange {U K : Set Vec4} (hU : IsOpen U) (hKU : K⊆U)
    (hK : IsCompact K) {p₀ : Vec4} (hp₀ : p₀∈K)
    {r : Vec4→Vec4} (hr : MapsTo r U K) (hrs : ContDiffOn ℝ (⊤ : ℕ∞) r U)
    {L c cr : ℝ} (hL : 0≤L) (hc : 0≤c) (hcr : 0≤cr)
    (hrb : ∀ x∈U, ‖fderiv ℝ r x‖≤cr)
    (hpath : ∀ p∈K, ∀ q∈K, Nonempty (ThreePaths4 K L p q))
    {C : Vec4→Grad4→L[ℝ] Hess4}
    (hC : ∀ x∈U, ∀ v : Grad4, ‖C x v‖≤c*‖v‖)
    (hCs : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : Vec4×Grad4 => C p.1 p.2) (U×ˢ univ))
    {R : ℕ→Vec4→Hess4} {H : Vec4→Hess4}
    (hR : TendstoUniformlyOn R H atTop U) (hHs : ContDiffOn ℝ (⊤ : ℕ∞) H U)
    {F : ℕ→Vec4→ℝ} (hF : ∀ n, ContDiffOn ℝ (⊤ : ℕ∞) (F n) U)
    (hFr : ∀ n x, x∈U → F n (r x)=F n x) (hF0 : ∀ n, F n p₀=0)
    (hFe : ∀ n x, x∈U →
      fderiv ℝ (fderiv ℝ (F n)) x=C x (fderiv ℝ (F n) (r x))+R n x)
    (hretract : ∀ x∈K, r x=x) :
    ∃ f : Vec4→ℝ, ContDiffOn ℝ (⊤ : ℕ∞) f U ∧
      TendstoUniformlyOn F f atTop U ∧
      TendstoUniformlyOn (fun n => fderiv ℝ (F n)) (fderiv ℝ f) atTop U ∧
      (∀ x∈U, f (r x)=f x) ∧ f p₀=0 ∧
      ∀ x∈U, fderiv ℝ (fderiv ℝ f) x=C x (fderiv ℝ f (r x))+H x := by
  let b₁ := gronwallBound 0 (c*L) L 1
  let b₂ := gronwallBound b₁ (c*L) L 1
  let B := |gronwallBound b₂ (c*L) L 1|+1
  have hB : 0≤B := by positivity
  let D := 1+3*B*L+B*cr
  have hD : 0<D := by positivity
  have hm (ε : ℝ) (hε : 0<ε) : ∃ N : ℕ, ∀ m≥N, ∀ n≥N, ∀ x∈U,
      dist (F m x) (F n x)<ε ∧ dist (fderiv ℝ (F m) x) (fderiv ℝ (F n) x)<ε := by
    let δ := ε/D
    have hδ : 0<δ := div_pos hε hD
    obtain ⟨N,hN⟩ := (uniformCauchySeqOn_norm_iff (F:=R) (U:=U)).mp hR.uniformCauchySeqOn δ hδ
    refine ⟨N,fun m hm n hn x hx => ?_⟩
    have he (n x) (hx : x∈K) := (hFe n x (hKU hx)).trans (by rw [hretract x hx])
    have hh := hessianSolution_difference_bound hU hKU hK hp₀ hr hrs hL hc hcr hδ.le hrb hpath hC
      (hF m) (hF n) (hFr m) (hFr n) (hF0 m) (hF0 n)
      (fun y hy => (hN m hm n hn y hy).le)
      (he m) (he n) x hx
    change ‖F m x-F n x‖≤3*B*L*δ ∧ ‖fderiv ℝ (F m) x-fderiv ℝ (F n) x‖≤B*cr*δ at hh
    have heq : D*δ=ε := by dsimp [δ]; field_simp
    have h1 : 3*B*L<D := by dsimp [D]; linarith [mul_nonneg hB hcr]
    have h2 : B*cr<D := by dsimp [D]; linarith [mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤3) hB) hL]
    exact ⟨by rw [dist_eq_norm]; exact hh.1.trans_lt ((mul_lt_mul_of_pos_right h1 hδ).trans_eq heq),
      by rw [dist_eq_norm]; exact hh.2.trans_lt ((mul_lt_mul_of_pos_right h2 hδ).trans_eq heq)⟩
  have hcF : UniformCauchySeqOn F atTop U := Metric.uniformCauchySeqOn_iff.mpr fun ε hε =>
    let ⟨N,hN⟩ := hm ε hε
    ⟨N,fun m hm n hn x hx => (hN m hm n hn x hx).1⟩
  let G := fun n => fderiv ℝ (F n)
  have hcG : UniformCauchySeqOn G atTop U := Metric.uniformCauchySeqOn_iff.mpr fun ε hε =>
    let ⟨N,hN⟩ := hm ε hε
    ⟨N,fun m hm n hn x hx => (hN m hm n hn x hx).2⟩
  obtain ⟨f,hflim⟩ := exists_uniformLimit_of_cauchy hcF
  obtain ⟨g,hglim⟩ := exists_uniformLimit_of_cauchy hcG
  let Q := fun n => fderiv ℝ (G n)
  let h := fun x => C x (g (r x))+H x
  have hqlim : TendstoUniformlyOn Q h atTop U := by
    apply (tendstoUniformlyOn_norm_iff (F:=Q) (f:=h) (U:=U)).mpr
    intro ε hε
    have hd : 0<c+1 := by linarith
    have hδ : 0<ε/(2*(c+1)) := div_pos hε (by positivity)
    have hG := (tendstoUniformlyOn_norm_iff (F:=G) (f:=g) (U:=U)).mp hglim (ε/(2*(c+1))) hδ
    have hR' := (tendstoUniformlyOn_norm_iff (F:=R) (f:=H) (U:=U)).mp hR (ε/2) (half_pos hε)
    filter_upwards [hG,hR'] with n hnG hnR x hx
    have h1 := hnG (r x) (hKU (hr hx))
    have h2 := hnR x hx
    change ‖Q n x-h x‖<ε
    change ‖fderiv ℝ (fderiv ℝ (F n)) x-h x‖<ε
    rw [hFe n x hx]
    change ‖C x (G n (r x))+R n x-(C x (g (r x))+H x)‖<ε
    rw [show C x (G n (r x))+R n x-(C x (g (r x))+H x)=
        C x (G n (r x)-g (r x))+(R n x-H x) by rw [map_sub]; abel]
    calc
      ‖C x (G n (r x)-g (r x))+(R n x-H x)‖≤
          ‖C x (G n (r x)-g (r x))‖+‖R n x-H x‖ :=
          norm_add_le (C x (G n (r x)-g (r x))) (R n x-H x)
      _≤ c*‖G n (r x)-g (r x)‖+‖R n x-H x‖ := add_le_add (hC x hx _) le_rfl
      _<c*(ε/(2*(c+1)))+ε/2 := add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h1.le hc) h2
      _≤ε := by
        have hle : c*(ε/(2*(c+1)))≤ε/2 := by
          rw [←mul_div_assoc]
          apply (div_le_iff₀ (show (0:ℝ)<2*(c+1) by positivity)).mpr
          nlinarith
        linarith
  have hfd (x : Vec4) (hx : x∈U) : HasFDerivAt f (g x) x :=
    hasFDerivAt_of_tendstoUniformlyOn hU hglim
      (fun n y hy => ((hF n).contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp) |>.hasFDerivAt)
      (fun y hy => hflim.tendsto_at hy) hx
  have hGn (n : ℕ) : ContDiffOn ℝ (⊤ : ℕ∞) (G n) U := (hF n).fderiv_of_isOpen hU (by simp)
  have hgd (x : Vec4) (hx : x∈U) : HasFDerivAt g (h x) x :=
    hasFDerivAt_of_tendstoUniformlyOn (f:=G) (f':=Q) hU hqlim
      (fun n y hy => ((hGn n).contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp) |>.hasFDerivAt)
      (fun y hy => hglim.tendsto_at hy) hx
  have hgi (k : ℕ) : ContDiffOn ℝ k g U := by
    induction k with
    | zero => exact contDiffOn_zero.mpr (hglim.continuousOn
          (Eventually.of_forall (fun n => (hGn n).continuousOn)).frequently)
    | succ k ih =>
      rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen hU]
      refine ⟨fun x hx => (hgd x hx).differentiableAt.differentiableWithinAt,by simp,?_⟩
      have hcomp : ContDiffOn ℝ k (fun x => g (r x)) U :=
        ih.comp (hrs.of_le (by simp)) fun x hx => hKU (hr hx)
      have hprod : ContDiffOn ℝ k (fun x => (x,g (r x))) U := contDiffOn_id.prodMk hcomp
      have hh : ContDiffOn ℝ k h U :=
        ((hCs.of_le (by simp)).comp hprod (fun x hx => ⟨hx,mem_univ _⟩)).add (hHs.of_le (by simp))
      exact hh.congr fun x hx => (hgd x hx).fderiv
  have hgsm : ContDiffOn ℝ (⊤ : ℕ∞) g U := contDiffOn_infty.mpr hgi
  have hfs : ContDiffOn ℝ (⊤ : ℕ∞) f U :=
    (contDiffOn_infty_iff_fderiv_of_isOpen hU).mpr
      ⟨fun x hx => (hfd x hx).differentiableAt.differentiableWithinAt,hgsm.congr fun x hx => (hfd x hx).fderiv⟩
  have hfdlim : TendstoUniformlyOn G (fderiv ℝ f) atTop U :=
    hglim.congr_right (fun x hx => (hfd x hx).fderiv.symm)
  refine ⟨f,hfs,hflim,hfdlim,?_,?_,?_⟩
  · intro x hx
    exact tendsto_nhds_unique (hflim.tendsto_at (hKU (hr hx)))
      ((hflim.tendsto_at hx).congr (fun n => (hFr n x hx).symm))
  · exact tendsto_nhds_unique (hflim.tendsto_at (hKU hp₀))
      (tendsto_const_nhds.congr (fun n => (hF0 n).symm))
  · intro x hx
    have hev : fderiv ℝ f=ᶠ[𝓝 x] g := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact (hfd y hy).fderiv
    rw [hev.fderiv_eq (𝕜:=ℝ),(hgd x hx).fderiv,(hfd (r x) (hKU (hr hx))).fderiv]

end UnadaptedReslicing
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
