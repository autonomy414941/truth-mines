/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskMollifiedCompactness
public import Mathlib.Topology.MetricSpace.Holder
import Mathlib.Tactic

/-! # Actual local C¹ compactness from bounded Hölder first jets

The value functions are uniformly Lipschitz on the convex closed disk.
Arzelà–Ascoli applied to their actual value/Fréchet derivative pairs
and the derivative-of-uniform-limit theorem identify the limiting jet.
There is no assumed second derivative or PDE bound.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric ContinuousLinearMap
open scoped Topology ContDiff BoundedContinuousFunction NNReal
namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

private theorem all_holder_C1_disk_subseq {R M : ℝ} (hR : 0<R) (hM : 0≤M)
    {C : ℝ≥0} (c : Plane) (q : ℕ→Plane→ℝ)
    (hq : ∀ n, ContDiffOn ℝ ∞ (q n) (ball c (2*R)))
    (hb : ∀ n x, x∈closedBall c R → |q n x|≤M ∧ ‖fderiv ℝ (q n) x‖≤M)
    (hH : ∀ n, HolderOnWith C (1/3:ℝ≥0) (fderiv ℝ (q n)) (closedBall c R)) :
    ∃ ψ : ℕ→ℕ, StrictMono ψ ∧ ∃ (v : Plane→ℝ) (g : Plane→DiskJet1),
      ContinuousOn v (closedBall c R) ∧ ContinuousOn g (closedBall c R) ∧
      (∀ x∈ball c R, HasFDerivAt v (g x) x) ∧
      TendstoUniformlyOn (fun n=>q (ψ n)) v atTop (closedBall c R) ∧
      TendstoUniformlyOn (fun n=>fderiv ℝ (q (ψ n))) g atTop (closedBall c R) := by
  classical
  let K := closedBall c R
  let : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall c R)
  let : FiniteDimensional ℝ DiskJet1 := ContinuousLinearMap.finiteDimensional
  let : ProperSpace DiskJet1 := FiniteDimensional.proper_real DiskJet1
  let Y := ℝ × DiskJet1
  have hK : K⊆ball c (2*R) := closedBall_subset_ball (by linarith)
  have hdif (n : ℕ) (x : Plane) (hx : x∈K) : DifferentiableAt ℝ (q n) x :=
    ((hq n).contDiffAt (isOpen_ball.mem_nhds (hK hx))).differentiableAt (by simp)
  have hqc (n : ℕ) : ContinuousOn (q n) K := (hq n).continuousOn.mono hK
  have hdc (n : ℕ) : ContinuousOn (fderiv ℝ (q n)) K :=
    (hH n).continuousOn (by norm_num)
  let F₀ (n : ℕ) : C(K,Y) := ⟨fun x=>(q n x,fderiv ℝ (q n) x),
    ((hqc n).prodMk (hdc n)).domRestrict⟩
  let F (n : ℕ) : K→ᵇY := BoundedContinuousFunction.mkOfCompact (F₀ n)
  let A : Set (K→ᵇY) := range F
  have hrange : ∀ f : K→ᵇY, ∀ x : K, f∈A → f x∈closedBall 0 M := by
    intro f x hf
    obtain ⟨n,rfl⟩ := hf
    change dist (q n x,fderiv ℝ (q n) x) (0:Y)≤M
    rw [dist_zero_right]
    change max ‖q n x‖ ‖fderiv ℝ (q n) x‖≤M
    rw [Real.norm_eq_abs,max_le_iff]
    exact hb n x x.property
  let mod (d : ℝ) := M*d+(C:ℝ)*d^((1/3:ℝ≥0):ℝ)
  have hmodc : Continuous mod :=
    (continuous_const.mul continuous_id).add
      (continuous_const.mul (Real.continuous_rpow_const (by positivity)))
  have hmod0 : mod 0=0 := by simp [mod]
  have hequi : Equicontinuous ((↑):A→K→Y) := by
    apply UniformEquicontinuous.equicontinuous
    apply (Filter.HasBasis.uniformEquicontinuous_iff
      (Metric.uniformity_basis_dist (α:=K)) (Metric.uniformity_basis_dist (α:=Y))).2
    intro ε he
    obtain ⟨δ,hδ,hmod⟩ := Metric.continuousAt_iff.mp (hmodc.continuousAt (x:=0)) ε he
    refine ⟨δ,hδ,?_⟩
    intro x z hd a
    obtain ⟨n,hn⟩ := a.property
    change dist (a.val x) (a.val z)<ε
    rw [←hn]
    change dist (q n x,fderiv ℝ (q n) x) (q n z,fderiv ℝ (q n) z)<ε
    have hv : dist (q n x) (q n z) ≤ M*dist x z := by
      simp only [dist_eq_norm]
      exact (convex_closedBall c R).norm_image_sub_le_of_norm_fderiv_le
        (hdif n) (fun p hp=>(hb n p hp).2) z.property x.property
    have hd' : dist (fderiv ℝ (q n) x) (fderiv ℝ (q n) z) ≤
        (C:ℝ)*(dist x z)^((1/3:ℝ≥0):ℝ) :=
      (hH n).dist_le x.property z.property
    have hh := hmod (show dist (dist x z) 0<δ by
      simpa [Real.dist_eq, abs_of_nonneg dist_nonneg] using hd)
    have hnon : 0≤mod (dist x z) := by dsimp [mod]; positivity
    rw [hmod0,Real.dist_eq,sub_zero,abs_of_nonneg hnon] at hh
    rw [Prod.dist_eq,max_lt_iff]
    have hn₁ : 0≤M*dist x z := mul_nonneg hM dist_nonneg
    have hn₂ : 0≤(C:ℝ)*(dist x z)^((1/3:ℝ≥0):ℝ) := by positivity
    change M*dist x z+(C:ℝ)*(dist x z)^((1/3:ℝ≥0):ℝ)<ε at hh
    exact ⟨hv.trans_lt ((le_add_of_nonneg_right hn₂).trans_lt hh),
      hd'.trans_lt ((le_add_of_nonneg_left hn₁).trans_lt hh)⟩
  have hc := BoundedContinuousFunction.arzela_ascoli (closedBall (0:Y) M)
    (isCompact_closedBall _ _) A hrange hequi
  obtain ⟨L,_,ψ,hψ,hlim⟩ := hc.tendsto_subseq (x:=F) (fun n=>subset_closure (mem_range_self n))
  let H (x : Plane) : Y := if hx:x∈K then L ⟨x,hx⟩ else 0
  have hHc : ContinuousOn H K := by
    rw [continuousOn_iff_continuous_domRestrict]
    have he : K.domRestrict H = (L:K→Y) := by
      funext x
      exact dite_eq_left x.property
    rw [he]
    exact L.continuous
  have hunif : TendstoUniformlyOn (fun n x=>(q (ψ n) x,fderiv ℝ (q (ψ n)) x)) H atTop K := by
    have ht := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hlim
    rw [Metric.tendstoUniformly_iff] at ht
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε he
    filter_upwards [ht ε he] with n hn x hx
    have heq : H x=L ⟨x,hx⟩ := dite_eq_left hx
    rw [heq]
    exact hn ⟨x,hx⟩
  let v (x : Plane) := (H x).1
  let g (x : Plane) := (H x).2
  have hv : TendstoUniformlyOn (fun n=>q (ψ n)) v atTop K := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε he
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif ε he] with n hn x hx
    have Hn := hn x hx
    rw [Prod.dist_eq,max_lt_iff] at Hn
    exact Hn.1
  have hg : TendstoUniformlyOn (fun n=>fderiv ℝ (q (ψ n))) g atTop K := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε he
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif ε he] with n hn x hx
    have Hn := hn x hx
    rw [Prod.dist_eq,max_lt_iff] at Hn
    exact Hn.2
  have hder (x : Plane) (hx : x∈ball c R) : HasFDerivAt v (g x) x :=
    hasFDerivAt_of_tendstoUniformlyOn isOpen_ball (hg.mono ball_subset_closedBall)
      (fun n y hy=>(hdif (ψ n) y (ball_subset_closedBall hy)).hasFDerivAt)
      (fun y hy=>hv.tendsto_at (ball_subset_closedBall hy)) hx
  exact ⟨ψ,hψ,v,g,hHc.fst,hHc.snd,hder,hv,hg⟩

/-- One true C¹ limit on a disk from eventual bounds of the values and
Fréchet first derivatives, with the latter uniformly Hölder continuous.
The derivative limit is identified on the open disk, including when the
input smoothness only holds eventually on a larger neighborhood. -/
theorem local_holder_C1_disk_subseq {R M : ℝ} (hR : 0<R) (hM : 0≤M)
    {C : ℝ≥0} (c : Plane) (q : ℕ→Plane→ℝ)
    (hlocal : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (q n) (ball c (2*R)) ∧
      (∀ x∈closedBall c R, |q n x|≤M ∧ ‖fderiv ℝ (q n) x‖≤M) ∧
      HolderOnWith C (1/3:ℝ≥0) (fderiv ℝ (q n)) (closedBall c R)) :
    ∃ ψ : ℕ→ℕ, StrictMono ψ ∧ ∃ (v : Plane→ℝ) (g : Plane→DiskJet1),
      ContinuousOn v (closedBall c R) ∧ ContinuousOn g (closedBall c R) ∧
      (∀ x∈ball c R, HasFDerivAt v (g x) x) ∧
      TendstoUniformlyOn (fun n=>q (ψ n)) v atTop (closedBall c R) ∧
      TendstoUniformlyOn (fun n=>fderiv ℝ (q (ψ n))) g atTop (closedBall c R) := by
  obtain ⟨k,hk⟩ := eventually_atTop.1 hlocal
  let shift : ℕ→ℕ := fun n=>k+n
  have hshift : StrictMono shift := fun a b hab=>Nat.add_lt_add_left hab k
  have hs (n : ℕ) := hk (shift n) (Nat.le_add_right k n)
  obtain ⟨ψ,hψ,v,g,hv,hg,hder,hval,hgrad⟩ :=
    all_holder_C1_disk_subseq hR hM c (q∘shift)
      (fun n=>(hs n).1) (fun n=>(hs n).2.1) (fun n=>(hs n).2.2)
  exact ⟨shift∘ψ,hshift.comp hψ,v,g,hv,hg,hder,hval,hgrad⟩

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
end
