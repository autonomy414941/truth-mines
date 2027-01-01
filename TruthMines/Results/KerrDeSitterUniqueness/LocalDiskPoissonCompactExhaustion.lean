/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskPoissonCompactLocal
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskPoissonC1Exhaustion

/-! # Bounded Poisson C¹ compactness on expanding disks

Local compactness on each disk and the existing subsequence diagonal
construction give a single subsequence with actual value and derivative
convergence on every compact disk. Pointwise uniqueness glues the limits.
No limiting elliptic equation is asserted.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff ENNReal
namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

structure BoundedPoissonDiskLimit (q:ℕ→Plane→ℝ) (r:ℝ) (f:ℕ→ℕ) where
  h : Plane→ℝ
  regular : ContDiffOn ℝ 1 h (ball 0 r)
  valueLimit : TendstoUniformlyOn (fun n=>q (f n)) h atTop (closedBall 0 r)
  derivativeLimit : TendstoUniformlyOn (fun n=>fderiv ℝ (q (f n))) (fderiv ℝ h) atTop (closedBall 0 r)

section
variable (q : ℕ→Plane→ℝ)
  (hlocal : ∀ R:ℝ,0<R→∃M N:ℝ,0≤M∧0≤N∧∀ᶠ n in atTop,
      ContDiffOn ℝ ∞ (q n) (ball 0 (4*R))∧
      (∀ x∈closedBall (0:Plane) (3*R),|q n x|≤M)∧
      MemLp (Laplacian.laplacian (q n)) 4 (volume.restrict (ball (0:Plane) (3*R)))∧
      lpNorm (Laplacian.laplacian (q n)) 4 (volume.restrict (ball (0:Plane) (3*R)))≤N)

include hlocal
private theorem exists_bounded_poisson_disk_subsequence {r:ℝ} (hr:0<r) (f:ℕ→ℕ) (hf:StrictMono f) :
    ∃ g:ℕ→ℕ,StrictMono g∧Nonempty (BoundedPoissonDiskLimit q r (f∘g)) := by
  let R := 2*r
  have hR : 0<R := by dsimp [R]; positivity
  have hr₂ : R/2=r := by dsimp [R]; ring
  obtain ⟨M,N,hM,hN,he⟩ := hlocal R hR
  obtain ⟨k,hk⟩ := eventually_atTop.1 (hf.tendsto_atTop.eventually he)
  let shift : ℕ→ℕ := fun n=>k+n
  have hshift : StrictMono shift := fun a b hab=>Nat.add_lt_add_left hab k
  let u (n : ℕ) := q (f (shift n))
  have hu (n : ℕ) : ContDiffOn ℝ ∞ (u n) (ball 0 (4*R))∧
      (∀ x∈closedBall (0:Plane) (3*R),|u n x|≤M)∧
      MemLp (Laplacian.laplacian (u n)) 4 (volume.restrict (ball (0:Plane) (3*R)))∧
      lpNorm (Laplacian.laplacian (u n)) 4 (volume.restrict (ball (0:Plane) (3*R)))≤N :=
    hk (shift n) (Nat.le_add_right k n)
  obtain ⟨ψ,hψ,h,hreg,hval,hder⟩ := local_bounded_poisson_C1_precompact hR hM hN 0 u
    (fun n=>(hu n).1) (fun n=>(hu n).2.1) (fun n=>(hu n).2.2)
  rw [hr₂] at hval hder
  exact ⟨shift∘ψ,hshift.comp hψ,⟨⟨h,hreg.mono (ball_subset_ball (by dsimp [R]; linarith)),
    hval,hder⟩⟩⟩

/-- A single actual C¹ limit along a subsequence on every closed disk,
assuming only eventual local smoothness and local value/L⁴ source bounds. -/
theorem exists_global_bounded_poisson_C1_limit :
    ∃ ψ:ℕ→ℕ,StrictMono ψ∧∃ h:Plane→ℝ,ContDiff ℝ 1 h∧
      ∀ R:ℝ,0<R→
        TendstoUniformlyOn (fun n=>q (ψ n)) h atTop (closedBall 0 R)∧
        TendstoUniformlyOn (fun n=>fderiv ℝ (q (ψ n))) (fderiv ℝ h) atTop (closedBall 0 R) := by
  let r (m : ℕ) : ℝ := (m:ℝ)+1
  have rp (m : ℕ) : 0<r m := by dsimp [r]; positivity
  have rm : Monotone r := by
    intro a b hab
    dsimp [r]
    exact add_le_add (by exact_mod_cast hab : (a:ℝ)≤(b:ℝ)) (le_refl _)
  let P (m : ℕ) (f : ℕ→ℕ) := Nonempty (BoundedPoissonDiskLimit q (r m) f)
  have hP (m : ℕ) (f : ℕ→ℕ) (hf : StrictMono f) :
      ∃ g:ℕ→ℕ,StrictMono g∧P m (f∘g) :=
    exists_bounded_poisson_disk_subsequence q hlocal (rp m) f hf
  obtain ⟨ψ,hψ,hloc⟩ := exists_harmonic_diagonal P hP
  choose f hf hd hsub using hloc
  let d (m : ℕ) : BoundedPoissonDiskLimit q (r m) (f m) := Classical.choice (hd m)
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
  have hcd : ContDiff ℝ 1 h := by
    rw [contDiff_iff_contDiffAt]
    intro x
    exact ((d (idx x)).regular.contDiffAt (isOpen_ball.mem_nhds (hidx x))).congr_of_eventuallyEq
      (locEq (idx x) x (hidx x))
  refine ⟨ψ,hψ,h,hcd,?_⟩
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

end
end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
end
