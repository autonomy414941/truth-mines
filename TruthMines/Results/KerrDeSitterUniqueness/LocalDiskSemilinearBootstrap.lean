/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskSemilinearInitial

/-! # Local smoothness of an actual weak semilinear system

Having obtained a local bounded C² Hölder representative, the
iteration is entirely in the adopted canonical bounded Hölder spaces.
The actual first jet loses exactly one derivative. A compact smooth
target extension and compact spatial cutoff give a bounded Hölder
right hand side for the genuine shifted Laplacian. The native
resolvent raises the order by two, and componentwise weak uniqueness
identifies its solution with the cutoff. Shrinking neighborhoods at
each finite stage yields actual smoothness.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Analysis.EllipticRegularity.Schauder
namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

private theorem shifted_strong_test {a g:Plane→ℝ} (ha:ContDiff ℝ 2 a)
    (he:∀x,a x-Laplacian.laplacian a x=g x)
    (φ:Plane→ℝ) (hφ:IsSmoothTestOn (univ:Set Plane) φ) :
    (∫x,a x*(φ x-Laplacian.laplacian φ x))=∫x,g x*φ x := by
  have φ2 : ContDiff ℝ 2 φ := hφ.1.of_le (by simp)
  have i₁ : Integrable (fun x=>a x*φ x) :=
    (ha.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hφ.2.1.mul_left
  have i₂ : Integrable (fun x=>a x*Laplacian.laplacian φ x) :=
    (ha.continuous.mul (weakSchauder_laplacian_continuous φ2)).integrable_of_hasCompactSupport
      (weakSchauder_laplacian_compact hφ.2.1).mul_left
  have i₃ : Integrable (fun x=>Laplacian.laplacian a x*φ x) :=
    ((weakSchauder_laplacian_continuous ha).mul hφ.continuous).integrable_of_hasCompactSupport hφ.2.1.mul_left
  simp_rw [mul_sub]
  rw [integral_sub i₁ i₂,weakSchauder_integral_green_second ha φ2 hφ.2.1,←integral_sub i₁ i₃]
  apply integral_congr_ae
  filter_upwards with x
  rw [←sub_mul,he x]

private theorem weak_cutoff_identify {a χ f v:Plane→ℝ}
    (ha:ContDiff ℝ 1 a) (hχ:ContDiff ℝ ∞ χ) (hfχ:Continuous (fun x=>χ x*f x))
    (hv:ContDiff ℝ 2 v)
    (hweak:∀φ,IsSmoothTestOn (univ:Set Plane) φ→
      (∫x,a x*Laplacian.laplacian (fun y=>χ y*φ y) x)=∫x,(χ x*f x)*φ x)
    (he:∀x,v x-Laplacian.laplacian v x=weakSchauderCutoffRhs χ a f x)
    {C:ℝ} (hC:0≤C) (hb:∀x,|χ x*a x-v x|≤C) (x:Plane) : v x=χ x*a x := by
  let w (y:Plane) := χ y*a y-v y
  have hw : Continuous w := (hχ.continuous.mul ha.continuous).sub hv.continuous
  have hweakw (φ:Plane→ℝ) (hφ:IsSmoothTestOn (univ:Set Plane) φ) :
      (∫y,w y*(φ y-Laplacian.laplacian φ y))=0 := by
    have H := weakSchauder_cutoff_identity ha hχ hfχ hweak φ hφ
    have H' := shifted_strong_test hv he φ hφ
    have hc : Continuous (fun y=>φ y-Laplacian.laplacian φ y) :=
      hφ.continuous.sub (weakSchauder_laplacian_continuous (hφ.1.of_le (by simp)))
    have hcs : HasCompactSupport (fun y=>φ y-Laplacian.laplacian φ y) :=
      hφ.2.1.sub (weakSchauder_laplacian_compact hφ.2.1)
    have hi : Integrable (fun y=>(χ y*a y)*(φ y-Laplacian.laplacian φ y)) :=
      ((hχ.continuous.mul ha.continuous).mul hc).integrable_of_hasCompactSupport hcs.mul_left
    have hj : Integrable (fun y=>v y*(φ y-Laplacian.laplacian φ y)) :=
      (hv.continuous.mul hc).integrable_of_hasCompactSupport hcs.mul_left
    simp_rw [w,sub_mul]
    rw [integral_sub hi hj,H,H',sub_self]
  have hz := bounded_weak_shifted_poisson_zero hw hC hb hweakw x
  exact (sub_eq_zero.mp hz).symm

/-- A single higher-order gain for the actual local semilinear weak
system, from a local bounded Holder representative of order m+1
to a local representative of order m+2. -/
theorem local_semilinear_holder_succ {n m:ℕ} (hm:0<m) {α:ℝ≥0} (hα:0<α) (hα₁:α<1)
    {Ω:Set Plane} {V:Set (SemilinearJet n)} (hV:IsOpen V)
    {F:SemilinearJet n→SemilinearField n} (hF:ContDiffOn ℝ ∞ F V)
    {u:Plane→SemilinearField n}
    (hmap:∀z∈Ω,actualSemilinearJet u z∈V)
    (hw:∀i:Fin n,∀φ,IsSmoothTestOn Ω φ→
      (∫x,u x i*Laplacian.laplacian φ x)=∫x,F (actualSemilinearJet u x) i*φ x)
    {z:Plane} {r:ℝ} (hr:0<r) (hrΩ:ball z r⊆Ω)
    (U:BoundedHolder Plane (SemilinearField n) (m+1) α)
    (hU:EqOn (U:Plane→SemilinearField n) u (ball z r)) :
    ∃ s>0,ball z s⊆Ω∧∃ U':BoundedHolder Plane (SemilinearField n) (m+2) α,
      EqOn (U':Plane→SemilinearField n) u (ball z s) := by
  let Z := SemilinearField n
  let J := holderPair (BoundedHolder.lowerCLM (Nat.le_succ m) hα₁.le U) (BoundedHolder.fderivCLM U)
  have hJ (x:Plane) : J x=actualSemilinearJet (U:Plane→Z) x := by
    simp [J,actualSemilinearJet]
  have hJU (x:Plane) (hx:x∈ball z r) : J x=actualSemilinearJet u x := by
    have e : (U:Plane→Z)=ᶠ[𝓝 x] u := by
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy
      exact hU hy
    rw [hJ,actualSemilinearJet,actualSemilinearJet,hU hx,e.fderiv_eq]
  have hJz : J z∈V := by rw [hJU z (mem_ball_self hr)]; exact hmap z (hrΩ (mem_ball_self hr))
  obtain ⟨t,ht,htV⟩ := Metric.isOpen_iff.mp hV (J z) hJz
  let Kt:=closedBall (J z) (t/2)
  have hKt:Kt⊆V := (closedBall_subset_ball (by linarith : t/2<t)).trans htV
  let : FiniteDimensional ℝ (Plane→L[ℝ]Z) := ContinuousLinearMap.finiteDimensional
  obtain ⟨Fext,hFt,hFc,hFe⟩ := exists_compact_smooth_extension (isCompact_closedBall (J z) (t/2))
    hV hKt (fun p hp=>hF.contDiffAt (hV.mem_nhds hp))
  obtain ⟨fH,hfH⟩ := exists_holder_compact_postcomposition hm hα₁.le J hFt hFc
  obtain ⟨δ,hδ,hδJ⟩ := Metric.continuousAt_iff.mp J.contDiff.continuous.continuousAt (t/2) (by positivity)
  let s:=min (r/4) (δ/4)
  have hs:0<s := by dsimp [s]; positivity
  have hsr:s≤r/4 := min_le_left _ _
  have hsδ:s≤δ/4 := min_le_right _ _
  have hsU : ball z (2*s)⊆ball z r := ball_subset_ball (by linarith)
  let b : ContDiffBump z := ⟨s,3*s/2,hs,by linarith⟩
  let χ : Plane→ℝ := b
  have hχ : ContDiff ℝ ∞ χ := b.contDiff
  have hχs : tsupport χ⊆closedBall z (3*s/2) := by change tsupport b⊆_; rw [b.tsupport_eq]
  have hχr : tsupport χ⊆ball z r := hχs.trans (closedBall_subset_ball (by linarith))
  have hχΩ : tsupport χ⊆Ω := hχr.trans hrΩ
  have hχc : HasCompactSupport χ := (isCompact_closedBall z (3*s/2)).of_isClosed_subset isClosed_closure hχs
  have hFeq (x:Plane) (hx:x∈closedBall z (3*s/2)) : fH x=F (actualSemilinearJet u x) := by
    have hxin : x∈ball z r := closedBall_subset_ball (by linarith) hx
    have hxt : J x∈Kt := (hδJ ((mem_closedBall.mp hx).trans_lt (by linarith : 3*s/2<δ))).le
    rw [show fH x=Fext (J x) from congrFun hfH x,(hFe _ hxt).eq_of_nhds,hJU x hxin]
  let χB : BoundedHolder Plane ℝ m α := BoundedHolder.ofFun χ
    (hasBoundedHolder_of_compactSupport hα₁.le hχ hχc)
  let dχB (j:Fin 2) : BoundedHolder Plane ℝ m α := BoundedHolder.ofFun (partialDeriv j χ)
    (hasBoundedHolder_of_compactSupport hα₁.le (partialDeriv_smooth hχ j) (hχc.fderiv_apply ℝ (stdBasis j)))
  have hΔχ : ContDiff ℝ ∞ (Laplacian.laplacian χ) := by
    rw [show Laplacian.laplacian χ=(fun x=>∑ i:Fin 2,partialDeriv i (partialDeriv i χ) x) from
      funext (weakSchauder_laplacian_eq_sum (hχ.of_le (by simp)))]
    exact ContDiff.sum (fun i _=>partialDeriv_smooth (partialDeriv_smooth hχ i) i)
  let ΔχB : BoundedHolder Plane ℝ m α := BoundedHolder.ofFun (Laplacian.laplacian χ)
    (hasBoundedHolder_of_compactSupport hα₁.le hΔχ (weakSchauder_laplacian_compact hχc))
  let A (i:Fin n) := holderFieldComponent U i
  let A₀ (i:Fin n) := BoundedHolder.lowerCLM (Nat.le_succ m) hα₁.le (A i)
  let Gᵢ (i:Fin n) : BoundedHolder Plane ℝ m α :=
    BoundedHolder.mulHolder hα₁.le χB (A₀ i)-BoundedHolder.mulHolder hα₁.le χB (holderFieldComponent fH i)-
      (2:ℝ) • (∑ j:Fin 2,BoundedHolder.mulHolder hα₁.le (dχB j) (BoundedHolder.directionalCLM (stdBasis j) (A i)))-
      BoundedHolder.mulHolder hα₁.le (A₀ i) ΔχB
  have hA (i:Fin n) : (A i:Plane→ℝ)=(fun x=>U x i) := funext (holderFieldComponent_apply U i)
  have heG (i:Fin n) (x:Plane) : Gᵢ i x=weakSchauderCutoffRhs χ (fun y=>U y i) (fun y=>fH y i) x := by
    change (BoundedHolder.evalCLM (m:=m) (α:=α) x) (Gᵢ i)=_
    unfold Gᵢ
    simp only [map_sub,map_smul,map_sum,BoundedHolder.evalCLM_apply,BoundedHolder.mulHolder_apply,
      BoundedHolder.directionalCLM_apply,holderFieldComponent_apply]
    have e (j:Fin 2) : fderiv ℝ (A i:Plane→ℝ) x (stdBasis j)=partialDeriv j (fun y=>U y i) x := by
      rw [hA i]; rfl
    simp [e,A₀,A,χB,dχB,ΔχB,weakSchauderCutoffRhs,smul_eq_mul]
  let G := assembleHolderField Gᵢ
  let e := euclideanSchauderEquiv (E:=Plane) (F:=Z) (m:=m) (lam:=1) one_pos hα hα₁
  let U' : BoundedHolder Plane Z (m+2) α := e.symm G
  have hEq (x:Plane) : U' x-Laplacian.laplacian (U':Plane→Z) x=G x := by
    have H := congrArg (fun A:BoundedHolder Plane Z m α=>A x) (e.apply_symm_apply G)
    change e U' x=G x at H
    rw [show e U' x=(1:ℝ) • U' x-Laplacian.laplacian (U':Plane→Z) x from
      euclideanSchauderEquiv_apply one_pos hα hα₁ U' x,one_smul] at H
    exact H
  have hU'₂ : ContDiff ℝ 2 (U':Plane→Z) := U'.contDiff.of_le (by exact_mod_cast (show 2≤m+2 by omega))
  have hc (x:Plane) (hx:x∈ball z s) : U' x=U x := by
    ext i
    let a (y:Plane) := U y i
    let v (y:Plane) := U' y i
    let f (y:Plane) := fH y i
    have ha : ContDiff ℝ 1 a := by
      change ContDiff ℝ 1 (fun y=>U y i)
      rw [←hA i]
      exact (A i).contDiff.of_le (by exact_mod_cast (show 1≤m+1 by omega))
    have hv : ContDiff ℝ 2 v := (EuclideanSpace.proj (𝕜:=ℝ) i).contDiff.comp hU'₂
    have hfχ : Continuous (fun y=>χ y*f y) := hχ.continuous.mul
      ((holderFieldComponent fH i).contDiff.continuous.congr (fun y=>holderFieldComponent_apply fH i y))
    have hweak_i (φ:Plane→ℝ) (hφ:IsSmoothTestOn (univ:Set Plane) φ) :
        (∫y,a y*Laplacian.laplacian (fun p=>χ p*φ p) y)=∫y,(χ y*f y)*φ y := by
      let ψ (y:Plane) := χ y*φ y
      have hψs : tsupport ψ⊆tsupport χ := tsupport_mul_subset_left (f:=χ) (g:=φ)
      have hψ : IsSmoothTestOn Ω ψ := ⟨hχ.mul hφ.1,hφ.2.1.mul_left,hψs.trans hχΩ⟩
      have H := hw i ψ hψ
      have e₀ : (∫y,a y*Laplacian.laplacian ψ y)=∫y,u y i*Laplacian.laplacian ψ y := by
        apply integral_congr_ae
        filter_upwards with y
        by_cases hy:y∈ball z r
        · rw [show a y=u y i from congrArg (fun p:Z=>p i) (hU hy)]
        · have hzero : Laplacian.laplacian ψ y=0 :=
            image_eq_zero_of_notMem_tsupport (fun h=>hy (hχr (hψs (weakSchauder_laplacian_tsupport_subset ψ h))))
          rw [hzero,mul_zero,mul_zero]
      have e₁ : (∫y,F (actualSemilinearJet u y) i*ψ y)=∫y,(χ y*f y)*φ y := by
        apply integral_congr_ae
        filter_upwards with y
        by_cases hy:y∈closedBall z (3*s/2)
        · have hh := congrArg (fun p:Z=>p i) (hFeq y hy)
          dsimp [ψ,f]
          rw [hh]
          ring
        · have hzχ : χ y=0 := image_eq_zero_of_notMem_tsupport (fun h=>hy (hχs h))
          simp [ψ,hzχ]
      rw [←e₀,e₁] at H
      exact H
    have he (y:Plane) : v y-Laplacian.laplacian v y=weakSchauderCutoffRhs χ a f y := by
      have H := congrArg (fun p:Z=>p i) (hEq y)
      change U' y i-(Laplacian.laplacian (U':Plane→Z) y) i=G y i at H
      have hproj := (hU'₂.contDiffAt (x:=y)).laplacian_CLM_comp_left
        (l:=EuclideanSpace.proj (𝕜:=ℝ) i)
      change Laplacian.laplacian v y=(Laplacian.laplacian (U':Plane→Z) y) i at hproj
      rw [hproj]
      change _=weakSchauderCutoffRhs χ a f y
      rw [←heG i y]
      simpa [v,G] using H
    let C := ‖χB‖*‖A i‖+‖holderFieldComponent U' i‖
    have hC:0≤C := by dsimp [C]; positivity
    have hb (y:Plane) : |χ y*a y-v y|≤C := by
      have bχ : |χ y|≤‖χB‖ := by simpa [χB,Real.norm_eq_abs] using χB.norm_apply_le y
      have ba : |a y|≤‖A i‖ := by
        rw [show a y=A i y from (congrFun (hA i) y).symm]
        simpa only [Real.norm_eq_abs] using (A i).norm_apply_le y
      have bv : |v y|≤‖holderFieldComponent U' i‖ := by
        simpa [v,Real.norm_eq_abs] using (holderFieldComponent U' i).norm_apply_le y
      rw [sub_eq_add_neg]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_neg]
      exact add_le_add (mul_le_mul bχ ba (abs_nonneg _) (norm_nonneg _)) bv
    have H := weak_cutoff_identify ha hχ hfχ hv hweak_i he hC hb x
    have h1 : χ x=1 := b.one_of_mem_closedBall (ball_subset_closedBall hx)
    rw [h1,one_mul] at H
    exact H
  refine ⟨s,hs,(ball_subset_ball (by linarith : s≤r)).trans hrΩ,U',?_⟩
  intro x hx
  exact (hc x hx).trans (hU (ball_subset_ball (by linarith : s≤r) hx))

/-- Local smooth regularity for the actual finite Euclidean semilinear
weak Poisson system with a locally Hölder first derivative. The source
is smooth on an open set of actual value/derivative pairs. -/
theorem local_semilinear_weak_contDiffOn {n:ℕ} {Ω:Set Plane} (hΩ:IsOpen Ω)
    {V:Set (SemilinearJet n)} (hV:IsOpen V) {F:SemilinearJet n→SemilinearField n}
    (hF:ContDiffOn ℝ ∞ F V) {α:ℝ≥0} (hα:0<α) (hα₁:α<1)
    {u:Plane→SemilinearField n} (hu:ContDiffOn ℝ 1 u Ω)
    (hlocal:∀z∈Ω,∃r>0,closedBall z r⊆Ω∧∃ C:ℝ≥0,
      HolderOnWith C α (fderiv ℝ u) (closedBall z r))
    (hmap:∀z∈Ω,actualSemilinearJet u z∈V)
    (hw:∀i:Fin n,∀φ,IsSmoothTestOn Ω φ→
      (∫x,u x i*Laplacian.laplacian φ x)=∫x,F (actualSemilinearJet u x) i*φ x) :
    ContDiffOn ℝ ∞ u Ω := by
  intro z hz
  have P (k:ℕ) : ∃ r>0,ball z r⊆Ω∧∃ U:BoundedHolder Plane (SemilinearField n) (k+2) α,
      EqOn (U:Plane→SemilinearField n) u (ball z r) := by
    induction k with
    | zero => exact local_semilinear_initial_holder hΩ hV hF hα hα₁ hu hlocal hmap hw hz
    | succ k ih =>
      obtain ⟨r,hr,hrΩ,U,hU⟩ := ih
      exact local_semilinear_holder_succ (m:=k+1) (by omega) hα hα₁ hV hF hmap hw hr hrΩ U hU
  apply ContDiffAt.contDiffWithinAt
  rw [contDiffAt_infty]
  intro k
  obtain ⟨r,hr,_,U,hU⟩ := P k
  have e : u=ᶠ[𝓝 z] (U:Plane→SemilinearField n) := by
    filter_upwards [Metric.ball_mem_nhds z hr] with x hx
    exact (hU hx).symm
  exact ((U.contDiff.of_le (by exact_mod_cast (show k≤k+2 by omega))).contDiffAt).congr_of_eventuallyEq e

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
end
