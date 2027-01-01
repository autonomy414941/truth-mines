/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskPoissonC1Local
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskHarmonicDiagonal
import Mathlib.Tactic

/-! # Signed Poisson compactness on expanding disks

Each finite disk is localized by the actual smooth extension.
The same subsequence of the original fields has both value and
first derivative convergence on every closed disk. Limits agree
on overlaps by pointwise uniqueness, and the glued function is
harmonic and analytic.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
open Set Filter MeasureTheory Metric InnerProductSpace
open scoped Topology ContDiff ENNReal
namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

structure SignedPoissonDiskLimit (q:ℕ→Plane→ℝ) (r:ℝ) (f:ℕ→ℕ) where
  h : Plane→ℝ
  analytic : AnalyticOnNhd ℝ h (ball 0 r)
  harmonic : HarmonicOnNhd h (ball 0 r)
  valueLimit : TendstoUniformlyOn (fun n=>q (f n)) h atTop (closedBall 0 r)
  derivativeLimit : TendstoUniformlyOn (fun n=>fderiv ℝ (q (f n))) (fderiv ℝ h) atTop (closedBall 0 r)

/-- The uniform variant of the actual subsequence diagonal transfer. -/
theorem harmonic_diagonal_uniform {Y : Type*} [PseudoMetricSpace Y]
    (F : ℕ→Plane→Y) {h : Plane→Y} {K : Set Plane} {f ψ : ℕ→ℕ}
    (hf : StrictMono f) (hψ : StrictMono ψ)
    (hsub : ∀ᶠ n in atTop, ψ n∈range f)
    (hlim : TendstoUniformlyOn (fun n=>F (f n)) h atTop K) :
    TendstoUniformlyOn (fun n=>F (ψ n)) h atTop K := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε he
  obtain ⟨k,hk⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.mp hlim ε he)
  have hp : ∀ᶠ n in atTop,f k≤ψ n :=
    hψ.tendsto_atTop.eventually (eventually_ge_atTop (f k))
  filter_upwards [hsub,hp] with n hn hg x hx
  obtain ⟨i,hi⟩ := hn
  have hki : k ≤ i := by
    by_contra! h
    have hlt := hf h
    rw [hi] at hlt
    exact (not_lt_of_ge hg) hlt
  rw [← hi]
  exact hk i hki x hx

section Local

variable (q : ℕ→Plane→ℝ)
  (hlocal : ∀ R:ℝ,0<R→∃M:ℝ,0≤M∧∀ᶠ n in atTop,
    ContDiffOn ℝ ∞ (q n) (ball 0 (3*R))∧
    ∀ x∈closedBall (0:Plane) (2*R),|q n x|≤M)
  (hmem : ∀R:ℝ,0<R→∀ᶠ n in atTop,
    MemLp (Laplacian.laplacian (q n)) 4 (volume.restrict (ball (0:Plane) (2*R))))
  (hsource : ∀R:ℝ,0<R→Tendsto
    (fun n=>lpNorm (Laplacian.laplacian (q n)) 4 (volume.restrict (ball (0:Plane) (2*R))))
    atTop (𝓝 0))

include hlocal hmem hsource in
theorem exists_signed_poisson_disk_subsequence {r:ℝ} (hr:0<r) (f:ℕ→ℕ) (hf:StrictMono f) :
    ∃ g:ℕ→ℕ,StrictMono g∧Nonempty (SignedPoissonDiskLimit q r (f∘g)) := by
  let R := 4*r
  have hR : 0<R := by dsimp [R]; positivity
  have hr2 : R/4=r := by dsimp [R]; ring
  have hr' : r<R/2 := by dsimp [R]; linarith
  obtain ⟨M,hM,he⟩ := hlocal R hR
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hf.tendsto_atTop.eventually (he.and (hmem R hR)))
  let shift : ℕ→ℕ := fun n=>N+n
  have hshift : StrictMono shift := fun a b hab=>Nat.add_lt_add_left hab N
  let u (n : ℕ) := q (f (shift n))
  have hu (n : ℕ) : ContDiffOn ℝ ∞ (u n) (ball 0 (3*R))∧
      (∀ x∈closedBall (0:Plane) (2*R),|u n x|≤M)∧
      MemLp (Laplacian.laplacian (u n)) 4 (volume.restrict (ball (0:Plane) (2*R))) := by
    have H := hN (shift n) (Nat.le_add_right N n)
    exact ⟨H.1.1,H.1.2,H.2⟩
  choose v hv heq hlap using fun n=>exists_smooth_disk_extension
    (by positivity : 0<2*R) (by linarith : 2*R<3*R) (hu n).1
  have hvs (n : ℕ) (x : Plane) (hx : x∈closedBall 0 (2*R)) : |v n x|≤M := by
    rw [heq n hx]
    exact (hu n).2.1 _ hx
  have hE : Tendsto (fun n=>diskFourthNorm (Laplacian.laplacian (v n)) 0 (2*R)) atTop (𝓝 0) := by
    have eq (n : ℕ) : diskFourthNorm (Laplacian.laplacian (v n)) 0 (2*R)=
        lpNorm (Laplacian.laplacian (u n)) 4 (volume.restrict (ball (0:Plane) (2*R))) := by
      rw [← diskFourthNorm_eq_lpNorm (hu n).2.2.aestronglyMeasurable]
      unfold diskFourthNorm
      congr 1
      apply setIntegral_congr_fun measurableSet_ball
      intro x hx
      change |Laplacian.laplacian (v n) x|^(4:ℝ)=|Laplacian.laplacian (u n) x|^(4:ℝ)
      rw [hlap n hx]
    simp_rw [eq]
    exact (hsource R hR).comp (hf.comp hshift).tendsto_atTop
  obtain ⟨ψ,hψ,h,ha,hh,hvlim,hdlim⟩ :=
    local_signed_poisson_harmonic_C1_limit hR hM 0 v hv hvs hE
  let g := shift∘ψ
  have valEq (n : ℕ) (x : Plane) (hx : x∈closedBall 0 r) : v (ψ n) x=q ((f∘g) n) x :=
    heq _ (closedBall_subset_closedBall (by dsimp [R]; linarith) hx)
  have derEq (n : ℕ) (x : Plane) (hx : x∈closedBall 0 r) :
      fderiv ℝ (v (ψ n)) x=fderiv ℝ (q ((f∘g) n)) x := by
    have hx' : x∈ball (0:Plane) (2*R) := closedBall_subset_ball (by dsimp [R];linarith) hx
    have e : v (ψ n)=ᶠ[𝓝 x] q ((f∘g) n) := by
      filter_upwards [isOpen_ball.mem_nhds hx'] with y hy
      exact heq _ (ball_subset_closedBall hy)
    exact e.fderiv_eq
  refine ⟨g,hshift.comp hψ,⟨⟨h,ha.mono (ball_subset_ball hr'.le),
    hh.mono (ball_subset_ball hr'.le),?_,?_⟩⟩⟩
  · apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε he
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hvlim ε he] with n hn x hx
    rw [←valEq n x hx]
    exact hn x (closedBall_subset_closedBall hr'.le hx)
  · rw [hr2] at hdlim
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε he
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hdlim ε he] with n hn x hx
    rw [←derEq n x hx]
    exact hn x hx

/-- A single subsequence with actual uniform value and first-derivative
convergence on all closed disks, for signed Poisson fields whose
local fourth-power source norms tend to zero. -/
include hlocal hmem hsource in
theorem exists_global_signed_poisson_harmonic_C1_limit :
    ∃ ψ:ℕ→ℕ,StrictMono ψ∧∃ h:Plane→ℝ,
      ContDiff ℝ ∞ h∧AnalyticOnNhd ℝ h univ∧HarmonicOnNhd h univ∧
      ∀ R:ℝ,0<R→
        TendstoUniformlyOn (fun n=>q (ψ n)) h atTop (closedBall 0 R)∧
        TendstoUniformlyOn (fun n=>fderiv ℝ (q (ψ n))) (fderiv ℝ h) atTop (closedBall 0 R) := by
  let r (m : ℕ) : ℝ := (m:ℝ)+1
  have rp (m : ℕ) : 0<r m := by dsimp [r]; positivity
  have rm : Monotone r := by
    intro a b hab
    dsimp [r]
    exact add_le_add (by exact_mod_cast hab : (a:ℝ)≤(b:ℝ)) (le_refl _)
  let P (m : ℕ) (f : ℕ→ℕ) := Nonempty (SignedPoissonDiskLimit q (r m) f)
  have hP (m : ℕ) (f : ℕ→ℕ) (hf : StrictMono f) :
      ∃ g:ℕ→ℕ,StrictMono g∧P m (f∘g) :=
    exists_signed_poisson_disk_subsequence q hlocal hmem hsource (rp m) f hf
  obtain ⟨ψ,hψ,hloc⟩ := exists_harmonic_diagonal P hP
  choose f hf hd hsub using hloc
  let d (m : ℕ) : SignedPoissonDiskLimit q (r m) (f m) := Classical.choice (hd m)
  have val (m : ℕ) : TendstoUniformlyOn (fun n=>q (ψ n)) (d m).h atTop (closedBall 0 (r m)) :=
    harmonic_diagonal_uniform q (hf m) hψ (hsub m) (d m).valueLimit
  have der (m : ℕ) : TendstoUniformlyOn (fun n=>fderiv ℝ (q (ψ n))) (fderiv ℝ (d m).h)
      atTop (closedBall 0 (r m)) :=
    harmonic_diagonal_uniform (fun n=>fderiv ℝ (q n)) (hf m) hψ (hsub m) (d m).derivativeLimit
  have agree (m n : ℕ) (hmn : m≤n) : EqOn (d m).h (d n).h (ball 0 (r m)) := by
    intro x hx
    exact tendsto_nhds_unique ((val m).tendsto_at (ball_subset_closedBall hx))
      ((val n).tendsto_at (closedBall_subset_closedBall (rm hmn) (ball_subset_closedBall hx)))
  have cover (x : Plane) : ∃ m:ℕ,x∈ball 0 (r m) := by
    obtain ⟨m,hm⟩ := exists_nat_gt ‖x‖
    refine ⟨m,?_⟩
    rw [mem_ball,dist_zero_right]
    dsimp [r]
    linarith
  let idx (x : Plane) := Classical.choose (cover x)
  have hidx (x : Plane) : x∈ball 0 (r (idx x)) := Classical.choose_spec (cover x)
  let h (x : Plane) := (d (idx x)).h x
  have glue (m : ℕ) : EqOn h (d m).h (ball 0 (r m)) := by
    intro x hx
    rcases le_total (idx x) m with l|l
    · exact agree (idx x) m l (hidx x)
    · exact (agree m (idx x) l hx).symm
  have locEq (m : ℕ) (x : Plane) (hx : x∈ball 0 (r m)) : h=ᶠ[𝓝 x](d m).h := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    exact glue m hy
  have han : AnalyticOnNhd ℝ h univ := fun x _=>
    ((d (idx x)).analytic x (hidx x)).congr (locEq (idx x) x (hidx x)).symm
  have hh : HarmonicOnNhd h univ := fun x _=>
    (harmonicAt_congr_nhds (locEq (idx x) x (hidx x))).2 ((d (idx x)).harmonic x (hidx x))
  have hcd : ContDiff ℝ ∞ h := by
    rw [contDiff_iff_contDiffAt]
    intro x
    exact (han x (mem_univ x)).contDiffAt
  refine ⟨ψ,hψ,h,hcd,han,hh,?_⟩
  intro R hR
  obtain ⟨m,hm⟩ := exists_nat_gt R
  have hRr : R<r m := by dsimp [r]; linarith
  have hs : closedBall (0:Plane) R⊆ball 0 (r m) := closedBall_subset_ball hRr
  constructor
  · apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε he
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (val m) ε he] with n hn x hx
    rw [glue m (hs hx)]
    exact hn x (ball_subset_closedBall (hs hx))
  · apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε he
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (der m) ε he] with n hn x hx
    rw [(locEq m x (hs hx)).fderiv_eq]
    exact hn x (ball_subset_closedBall (hs hx))

end Local

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
end
