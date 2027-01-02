/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskGradientExhaustion
public import Mathlib.Logic.Equiv.Nat

/-! # A single actual common gradient limit on two countable families of disks

Extract twice using the genuine Poisson-gradient compactness theorem,
and keep the composition of the two strictly increasing subsequences.
The actual gradient defects from both sequences to the common smooth
sequence go to zero in L1 on their respective disks. Triangle
inequalities give both families a common L1 limit, so the genuine
a.e. overlap uniqueness and native measurable gluing apply.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Set Metric Filter MeasureTheory
open scoped Topology ContDiff
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency

namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

/-- Transfer a true local gradient L1 limit to a common smooth sequence,
provided their actual vector-gradient difference tends to zero in L1.
Smoothness of the common sequence supplies the Bochner measurability
needed for comparison of the error integrals. -/
theorem commonGradient_L1_limit_on (q sigma : ℕ → Plane → ℝ)
    (hSigma : ∀ n, ContDiff ℝ ∞ (sigma n)) (c : Plane) (R : ℝ)
    {g : Plane → Plane} (hg : IntegrableOn g (ball c R))
    (hqi : ∀ᶠ n in atTop, IntegrableOn
      (fun x => ‖planarGradient (q n) x-g x‖) (ball c R))
    (hqL : Tendsto (fun n=>∫x in ball c R,‖planarGradient (q n) x-g x‖) atTop (𝓝 0))
    (hdi : ∀ᶠ n in atTop, IntegrableOn
      (fun x => ‖planarGradient (q n) x-planarGradient (sigma n) x‖) (ball c R))
    (hdL : Tendsto (fun n=>∫x in ball c R,
      ‖planarGradient (q n) x-planarGradient (sigma n) x‖) atTop (𝓝 0)) :
    (∀ n, IntegrableOn (fun x => ‖planarGradient (sigma n) x-g x‖) (ball c R)) ∧
    Tendsto (fun n=>∫x in ball c R,‖planarGradient (sigma n) x-g x‖) atTop (𝓝 0) := by
  have hi (n : ℕ) : IntegrableOn (planarGradient (sigma n)) (ball c R) :=
    (((planarGradient_smooth (hSigma n)).continuous.continuousOn.integrableOn_compact
      (isCompact_closedBall c R))).mono_set ball_subset_closedBall
  have hErr (n : ℕ) : IntegrableOn
      (fun x=>‖planarGradient (sigma n) x-g x‖) (ball c R) := ((hi n).sub hg).norm
  refine ⟨hErr,?_⟩
  have hlim : Tendsto (fun n => (∫x in ball c R,
      ‖planarGradient (q n) x-planarGradient (sigma n) x‖) +
      (∫x in ball c R,‖planarGradient (q n) x-g x‖)) atTop (𝓝 0) := by
    simpa only [add_zero] using hdL.add hqL
  apply squeeze_zero' (Eventually.of_forall fun n=>setIntegral_nonneg measurableSet_ball
    (fun _ _=>norm_nonneg _)) _ hlim
  filter_upwards [hqi,hdi] with n hn hm
  have h := setIntegral_mono_on (hErr n) (hm.add hn) measurableSet_ball (fun x _ => by
    change ‖planarGradient (sigma n) x-g x‖ ≤
      ‖planarGradient (q n) x-planarGradient (sigma n) x‖+
        ‖planarGradient (q n) x-g x‖
    simpa only [dist_eq_norm, norm_sub_rev (planarGradient (sigma n) x)
      (planarGradient (q n) x)] using dist_triangle (planarGradient (sigma n) x)
        (planarGradient (q n) x) (g x))
  rw [← integral_add hm hn]
  exact h

/-- The ordinary patch gradient and the actual common gradient both
converge to the same measurable L1 vector on the named disk. -/
structure CommonGradientDiskLimit (q sigma : ℕ → Plane → ℝ)
    (ψ : ℕ → ℕ) (g : Plane → Plane) (c : Plane) (R : ℝ) : Prop where
  integrable : IntegrableOn g (ball c R)
  patchIntegrable : ∀ᶠ n in atTop, IntegrableOn
    (fun x=>‖planarGradient (q (ψ n)) x-g x‖) (ball c R)
  patchLimit : Tendsto (fun n=>∫x in ball c R,
    ‖planarGradient (q (ψ n)) x-g x‖) atTop (𝓝 0)
  commonIntegrable : ∀ n, IntegrableOn
    (fun x=>‖planarGradient (sigma (ψ n)) x-g x‖) (ball c R)
  commonLimit : Tendsto (fun n=>∫x in ball c R,
    ‖planarGradient (sigma (ψ n)) x-g x‖) atTop (𝓝 0)

/-- Two local Poisson-gradient families on arbitrary countable disk
covers, with genuinely vanishing common gradient defects, admit a
single common strong L1 subsequence and measurable limit. The ordinary
patch and common-gradient L1 errors both converge to zero on each
smaller disk. No assumption about existence of a global limit,
normalization in geometric charts, or a scalar potential of the limit. -/
theorem exists_two_patch_commonGradient_L1_exhaustion
    (q w sigma : ℕ → Plane → ℝ) (hSigma : ∀ n, ContDiff ℝ ∞ (sigma n))
    (cQ cW : ℕ → Plane) (RQ RW : ℕ → ℝ)
    (hRQ : ∀ j, 0<RQ j) (hRW : ∀ j, 0<RW j)
    (hlocalQ : ∀ j, ∃ M N : ℝ, 0≤M ∧ 0≤N ∧ ∀ᶠ n in atTop,
      ContDiffOn ℝ ∞ (q n) (ball (cQ j) (4*RQ j)) ∧
      (∫y in ball (cQ j) (3*RQ j),|Laplacian.laplacian (q n) y|)≤M ∧
      (∫y in ball (cQ j) (3*RQ j),‖planarGradient (q n) y‖)≤N)
    (hlocalW : ∀ j, ∃ M N : ℝ, 0≤M ∧ 0≤N ∧ ∀ᶠ n in atTop,
      ContDiffOn ℝ ∞ (w n) (ball (cW j) (4*RW j)) ∧
      (∫y in ball (cW j) (3*RW j),|Laplacian.laplacian (w n) y|)≤M ∧
      (∫y in ball (cW j) (3*RW j),‖planarGradient (w n) y‖)≤N)
    (hdefQ : ∀ j, (∀ᶠ n in atTop, IntegrableOn
      (fun x=>‖planarGradient (q n) x-planarGradient (sigma n) x‖) (ball (cQ j) (RQ j))) ∧
      Tendsto (fun n=>∫x in ball (cQ j) (RQ j),
        ‖planarGradient (q n) x-planarGradient (sigma n) x‖) atTop (𝓝 0))
    (hdefW : ∀ j, (∀ᶠ n in atTop, IntegrableOn
      (fun x=>‖planarGradient (w n) x-planarGradient (sigma n) x‖) (ball (cW j) (RW j))) ∧
      Tendsto (fun n=>∫x in ball (cW j) (RW j),
        ‖planarGradient (w n) x-planarGradient (sigma n) x‖) atTop (𝓝 0)) :
    ∃ψ : ℕ → ℕ, StrictMono ψ ∧ ∃g : Plane → Plane, Measurable g ∧
      (∀j, CommonGradientDiskLimit q sigma ψ g (cQ j) (RQ j)) ∧
      (∀j, CommonGradientDiskLimit w sigma ψ g (cW j) (RW j)) := by
  classical
  obtain ⟨f,hf,gQ,_,hQ⟩:=exists_gradient_L1_disk_exhaustion q cQ RQ hRQ hlocalQ
  let w' (n : ℕ) := w (f n)
  have hw' (j : ℕ) : ∃ M N : ℝ, 0≤M ∧ 0≤N ∧ ∀ᶠ n in atTop,
      ContDiffOn ℝ ∞ (w' n) (ball (cW j) (4*RW j)) ∧
      (∫y in ball (cW j) (3*RW j),|Laplacian.laplacian (w' n) y|)≤M ∧
      (∫y in ball (cW j) (3*RW j),‖planarGradient (w' n) y‖)≤N := by
    obtain ⟨M,N,hM,hN,hj⟩:=hlocalW j
    exact ⟨M,N,hM,hN,hf.tendsto_atTop.eventually hj⟩
  obtain ⟨k,hk,gW,_,hW⟩:=exists_gradient_L1_disk_exhaustion w' cW RW hRW hw'
  let ψ := f∘k
  have hψ : StrictMono ψ := hf.comp hk
  let sQ (j : ℕ):=ball (cQ j) (RQ j)
  let sW (j : ℕ):=ball (cW j) (RW j)
  let u (n : ℕ) := planarGradient (sigma (ψ n))
  have Qi (j : ℕ) : ∀ᶠ n in atTop, IntegrableOn
      (fun x=>‖planarGradient (q (ψ n)) x-gQ x‖) (sQ j) :=
    hk.tendsto_atTop.eventually (hQ j).2.1
  have QL (j : ℕ) : Tendsto (fun n=>∫x in sQ j,
      ‖planarGradient (q (ψ n)) x-gQ x‖) atTop (𝓝 0) :=
    (hQ j).2.2.comp hk.tendsto_atTop
  have Wi (j : ℕ) : ∀ᶠ n in atTop, IntegrableOn
      (fun x=>‖planarGradient (w (ψ n)) x-gW x‖) (sW j) := (hW j).2.1
  have WL (j : ℕ) : Tendsto (fun n=>∫x in sW j,
      ‖planarGradient (w (ψ n)) x-gW x‖) atTop (𝓝 0) := (hW j).2.2
  have CQ (j : ℕ) : (∀ n, IntegrableOn (fun x=>‖u n x-gQ x‖) (sQ j)) ∧
      Tendsto (fun n=>∫x in sQ j,‖u n x-gQ x‖) atTop (𝓝 0) :=
    commonGradient_L1_limit_on (q∘ψ) (sigma∘ψ) (fun n=>hSigma (ψ n))
      (cQ j) (RQ j) (hQ j).1 (Qi j) (QL j)
      (hψ.tendsto_atTop.eventually (hdefQ j).1) ((hdefQ j).2.comp hψ.tendsto_atTop)
  have CW (j : ℕ) : (∀ n, IntegrableOn (fun x=>‖u n x-gW x‖) (sW j)) ∧
      Tendsto (fun n=>∫x in sW j,‖u n x-gW x‖) atTop (𝓝 0) :=
    commonGradient_L1_limit_on (w∘ψ) (sigma∘ψ) (fun n=>hSigma (ψ n))
      (cW j) (RW j) (hW j).1 (Wi j) (WL j)
      (hψ.tendsto_atTop.eventually (hdefW j).1) ((hdefW j).2.comp hψ.tendsto_atTop)
  -- Use the native countable reindexing of the two families of disks.
  let e := Equiv.natSumNatEquivNat
  let s (j : ℕ) : Set Plane := Sum.elim sQ sW (e.symm j)
  let v (j : ℕ) : Plane→Plane := Sum.elim (fun _ : ℕ=>gQ) (fun _ : ℕ=>gW) (e.symm j)
  have sm (j : ℕ) : MeasurableSet (s j) := by
    dsimp only [s]
    cases e.symm j <;> exact measurableSet_ball
  have vi (j : ℕ) : IntegrableOn (v j) (s j) := by
    dsimp only [v,s]
    cases h : e.symm j with
    | inl i => exact (hQ i).1
    | inr i => exact (hW i).1
  have ci (j : ℕ) : ∀ n, IntegrableOn (fun x=>‖u n x-v j x‖) (s j) := by
    dsimp only [v,s]
    cases h : e.symm j with
    | inl i => exact (CQ i).1
    | inr i => exact (CW i).1
  have cL (j : ℕ) : Tendsto (fun n=>∫x in s j,‖u n x-v j x‖) atTop (𝓝 0) := by
    dsimp only [v,s]
    cases h : e.symm j with
    | inl i => exact (CQ i).2
    | inr i => exact (CW i).2
  have agree (j l : ℕ) : v j =ᵐ[volume.restrict (s j∩s l)] v l :=
    vector_l1_limit_ae_unique ((sm j).inter (sm l))
      ((vi j).mono_set inter_subset_left) ((vi l).mono_set inter_subset_right)
      (Eventually.of_forall fun n=>(ci j n).mono_set inter_subset_left)
      (Eventually.of_forall fun n=>(ci l n).mono_set inter_subset_right)
      (vector_l1_limit_subset ((sm j).inter (sm l)) inter_subset_left
        (Eventually.of_forall (ci j)) (cL j))
      (vector_l1_limit_subset ((sm j).inter (sm l)) inter_subset_right
        (Eventually.of_forall (ci l)) (cL l))
  obtain ⟨g,hgm,hg⟩:=measurable_local_vector_glue s sm v vi agree
  have hgaQ (j : ℕ) : g =ᵐ[volume.restrict (sQ j)] gQ := by
    simpa only [s,v,e.symm_apply_apply,Sum.elim_inl] using hg (e (Sum.inl j))
  have hgaW (j : ℕ) : g =ᵐ[volume.restrict (sW j)] gW := by
    simpa only [s,v,e.symm_apply_apply,Sum.elim_inr] using hg (e (Sum.inr j))
  have finish (a : ℕ→Plane→ℝ) (v' : Plane→Plane) (c : Plane) (r : ℝ)
      (ha : g =ᵐ[volume.restrict (ball c r)] v')
      (hgi : IntegrableOn v' (ball c r))
      (hai : ∀ᶠ n in atTop, IntegrableOn
        (fun x=>‖planarGradient (a (ψ n)) x-v' x‖) (ball c r))
      (haL : Tendsto (fun n=>∫x in ball c r,
        ‖planarGradient (a (ψ n)) x-v' x‖) atTop (𝓝 0))
      (hci : ∀ n, IntegrableOn (fun x=>‖u n x-v' x‖) (ball c r))
      (hcL : Tendsto (fun n=>∫x in ball c r,‖u n x-v' x‖) atTop (𝓝 0)) :
      CommonGradientDiskLimit a sigma ψ g c r := by
    refine ⟨hgi.congr ha.symm,?_,?_,?_,?_⟩
    · filter_upwards [hai] with n hn
      exact hn.congr (by filter_upwards [ha] with x hx; rw [hx])
    · refine haL.congr fun n=>?_
      exact integral_congr_ae (by filter_upwards [ha] with x hx; rw [hx])
    · intro n
      exact (hci n).congr (by filter_upwards [ha] with x hx; rw [hx])
    · refine hcL.congr fun n=>?_
      exact integral_congr_ae (by filter_upwards [ha] with x hx; rw [hx])
  exact ⟨ψ,hψ,g,hgm,
    fun j=>finish q gQ (cQ j) (RQ j) (hgaQ j) (hQ j).1 (Qi j) (QL j) (CQ j).1 (CQ j).2,
    fun j=>finish w gW (cW j) (RW j) (hgaW j) (hW j).1 (Wi j) (WL j) (CW j).1 (CW j).2⟩

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
