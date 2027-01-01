/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskHolderC1Compactness
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskPoissonC1Exhaustion
import Mathlib.Tactic

/-! # A single true C¹ limit on a countable family of disks

Local actual first-jet compactness and the existing countable diagonal
subsequence theorem give uniform convergence on every closed disk.
Pointwise uniqueness glues both jet components, including on overlapping
boundaries, and true differentiability is identified on the open union.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric
open scoped Topology ContDiff NNReal
namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

/-- Countably many disks can share one first-jet subsequence, even if
they are not nested. Eventual local smoothness and the uniform
value, derivative and derivative Hölder bounds are actual inputs. -/
theorem exists_holder_C1_disk_exhaustion (q : ℕ→Plane→ℝ)
    (c : ℕ→Plane) (R : ℕ→ℝ) (hR : ∀ j, 0<R j)
    (hlocal : ∀ j, ∃ (M : ℝ) (C : ℝ≥0), 0≤M ∧
      ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (q n) (ball (c j) (2*R j)) ∧
        (∀ x∈closedBall (c j) (R j), |q n x|≤M ∧ ‖fderiv ℝ (q n) x‖≤M) ∧
        HolderOnWith C (1/3:ℝ≥0) (fderiv ℝ (q n)) (closedBall (c j) (R j))) :
    ∃ ψ : ℕ→ℕ, StrictMono ψ ∧ ∃ (v : Plane→ℝ) (g : Plane→DiskJet1),
      ContDiffOn ℝ 1 v (⋃ j, ball (c j) (R j)) ∧
      (∀ x∈⋃ j, ball (c j) (R j), HasFDerivAt v (g x) x) ∧
      ∀ j, ContinuousOn v (closedBall (c j) (R j)) ∧
        ContinuousOn g (closedBall (c j) (R j)) ∧
        TendstoUniformlyOn (fun n=>q (ψ n)) v atTop (closedBall (c j) (R j)) ∧
        TendstoUniformlyOn (fun n=>fderiv ℝ (q (ψ n))) g atTop (closedBall (c j) (R j)) := by
  classical
  let K (j : ℕ) := closedBall (c j) (R j)
  let U (j : ℕ) := ball (c j) (R j)
  let P (j : ℕ) (f : ℕ→ℕ) := ∃ (v : Plane→ℝ) (g : Plane→DiskJet1),
    ContinuousOn v (K j) ∧ ContinuousOn g (K j) ∧
    (∀ x∈U j, HasFDerivAt v (g x) x) ∧
    TendstoUniformlyOn (fun n=>q (f n)) v atTop (K j) ∧
    TendstoUniformlyOn (fun n=>fderiv ℝ (q (f n))) g atTop (K j)
  have hP (j : ℕ) (f : ℕ→ℕ) (hf : StrictMono f) :
      ∃ k : ℕ→ℕ, StrictMono k ∧ P j (f∘k) := by
    obtain ⟨M,C,hM,h⟩ := hlocal j
    exact local_holder_C1_disk_subseq (hR j) hM (C:=C) (c j) (q∘f)
      (hf.tendsto_atTop.eventually h)
  obtain ⟨ψ,hψ,hloc⟩ := exists_harmonic_diagonal P hP
  choose f hf hloc hsub using hloc
  choose v g hv hg hder hval hgrad using hloc
  have val (j : ℕ) : TendstoUniformlyOn (fun n=>q (ψ n)) (v j) atTop (K j) :=
    harmonic_diagonal_uniform q (hf j) hψ (hsub j) (hval j)
  have der (j : ℕ) : TendstoUniformlyOn (fun n=>fderiv ℝ (q (ψ n))) (g j) atTop (K j) :=
    harmonic_diagonal_uniform (fun n=>fderiv ℝ (q n)) (hf j) hψ (hsub j) (hgrad j)
  have agreeV (i j : ℕ) (x : Plane) (hi : x∈K i) (hj : x∈K j) :
      v i x=v j x :=
    tendsto_nhds_unique ((val i).tendsto_at hi) ((val j).tendsto_at hj)
  have agreeG (i j : ℕ) (x : Plane) (hi : x∈K i) (hj : x∈K j) :
      g i x=g j x :=
    tendsto_nhds_unique ((der i).tendsto_at hi) ((der j).tendsto_at hj)
  let v₀ (x : Plane) := if h : ∃ j, x∈K j then v (Classical.choose h) x else 0
  let g₀ (x : Plane) := if h : ∃ j, x∈K j then g (Classical.choose h) x else 0
  have glueV (j : ℕ) : EqOn v₀ (v j) (K j) := by
    intro x hx
    have he : ∃ i, x∈K i := ⟨j,hx⟩
    dsimp only [v₀]
    rw [dite_eq_left he]
    exact agreeV _ _ _ (Classical.choose_spec he) hx
  have glueG (j : ℕ) : EqOn g₀ (g j) (K j) := by
    intro x hx
    have he : ∃ i, x∈K i := ⟨j,hx⟩
    dsimp only [g₀]
    rw [dite_eq_left he]
    exact agreeG _ _ _ (Classical.choose_spec he) hx
  have hv₀ (j : ℕ) : ContinuousOn v₀ (K j) := (hv j).congr (glueV j)
  have hg₀ (j : ℕ) : ContinuousOn g₀ (K j) := (hg j).congr (glueG j)
  have hdiff (j : ℕ) (x : Plane) (hx : x∈U j) : HasFDerivAt v₀ (g₀ x) x := by
    have e : v₀ =ᶠ[𝓝 x] v j := by
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy
      exact glueV j (ball_subset_closedBall hy)
    rw [glueG j (ball_subset_closedBall hx)]
    exact (hder j x hx).congr_of_eventuallyEq e
  have hcd (j : ℕ) : ContDiffOn ℝ 1 v₀ (U j) := by
    rw [show (1:ℕ∞ω)=0+1 by simp,contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
    refine ⟨fun x hx=>(hdiff j x hx).differentiableAt.differentiableWithinAt,by simp,?_⟩
    exact (contDiffOn_zero.mpr ((hg₀ j).mono ball_subset_closedBall)).congr
      (fun x hx=>(hdiff j x hx).fderiv)
  refine ⟨ψ,hψ,v₀,g₀,ContDiffOn.iUnion_of_isOpen hcd (fun _=>isOpen_ball),?_,?_⟩
  · intro x hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    exact hdiff j x hj
  · intro j
    refine ⟨hv₀ j,hg₀ j,?_,?_⟩
    · apply Metric.tendstoUniformlyOn_iff.mpr
      intro ε he
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp (val j) ε he] with n hn x hx
      rw [glueV j hx]
      exact hn x hx
    · apply Metric.tendstoUniformlyOn_iff.mpr
      intro ε he
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp (der j) ε he] with n hn x hx
      rw [glueG j hx]
      exact hn x hx

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
end
