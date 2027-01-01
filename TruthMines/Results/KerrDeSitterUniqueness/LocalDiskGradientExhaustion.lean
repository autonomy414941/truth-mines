/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskGradientCompactness
public import TruthMines.Results.KerrDeSitterUniqueness.LocalGradientMeasurableGlue

/-!
# A single local L¹ gradient subsequence on a countable disk cover

The genuine local Poisson-gradient compactness theorem is used on each
named disk after discarding the finite inadmissible prefix. The existing
diagonal subsequence theorem transfers both the actual local integrability
and error integrals. The resulting local L¹ limits glue a.e. into one
measurable vector, on all the smaller disks of the prescribed cover.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Set Metric Filter MeasureTheory
open scoped Topology ContDiff
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency

namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

/-- The genuine local limit of a named Poisson-gradient subsequence. -/
structure GradientDiskLimit (q : ℕ → Plane → ℝ) (c : Plane) (R : ℝ)
    (f : ℕ → ℕ) where
  g : Plane → Plane
  integrable : IntegrableOn g (ball c R)
  errorIntegrable : ∀ n, IntegrableOn (fun x => ‖planarGradient (q (f n)) x-g x‖) (ball c R)
  errorLimit : Tendsto (fun n => ∫x in ball c R, ‖planarGradient (q (f n)) x-g x‖)
    atTop (𝓝 0)

/-- Local compactness holds on a further strict subsequence of any
given strict subsequence under the actual eventual hypotheses. -/
theorem gradient_disk_subsequence (q : ℕ → Plane → ℝ) (c : Plane)
    {R M N : ℝ} (hR : 0<R) (hM : 0≤M) (hN : 0≤N)
    (hlocal : ∀ᶠ n in atTop,
      ContDiffOn ℝ ∞ (q n) (ball c (4*R)) ∧
      (∫y in ball c (3*R),|Laplacian.laplacian (q n) y|)≤M ∧
      (∫y in ball c (3*R),‖planarGradient (q n) y‖)≤N)
    (f : ℕ → ℕ) (hf : StrictMono f) :
    ∃k : ℕ → ℕ, StrictMono k ∧ Nonempty (GradientDiskLimit q c R (f∘k)) := by
  obtain ⟨K,hK⟩:=eventually_atTop.1 (hf.tendsto_atTop.eventually hlocal)
  let shift : ℕ → ℕ := fun n => K+n
  have hs : StrictMono shift := fun a b hab => Nat.add_lt_add_left hab K
  let q' : ℕ → Plane → ℝ := fun n => q (f (shift n))
  have Q (n : ℕ) : ContDiffOn ℝ ∞ (q' n) (ball c (4*R)) ∧
      (∫y in ball c (3*R),|Laplacian.laplacian (q' n) y|)≤M ∧
      (∫y in ball c (3*R),‖planarGradient (q' n) y‖)≤N :=
    hK (shift n) (Nat.le_add_right K n)
  obtain ⟨ψ,hψ,g,hgi,herr,hlim⟩ := gradient_local_L1_compact q' c hR hM hN
    (fun n=>(Q n).1) (fun n=>(Q n).2.1) (fun n=>(Q n).2.2)
  exact ⟨shift∘ψ, hs.comp hψ, ⟨⟨g,hgi,herr,hlim⟩⟩⟩

/-- Local-to-global strong L¹ compactness for actual planar gradients
on a prescribed countable family of disks. All smoothness and mass
hypotheses are local and eventual; the compactness proof does not
assume a preexisting limit, compatibility, or a global source bound. -/
theorem exists_gradient_L1_disk_exhaustion
    (q : ℕ → Plane → ℝ) (c : ℕ → Plane) (R : ℕ → ℝ)
    (hR : ∀ j, 0<R j)
    (hlocal : ∀ j, ∃ M N : ℝ, 0≤M ∧ 0≤N ∧ ∀ᶠ n in atTop,
      ContDiffOn ℝ ∞ (q n) (ball (c j) (4*R j)) ∧
      (∫y in ball (c j) (3*R j),|Laplacian.laplacian (q n) y|)≤M ∧
      (∫y in ball (c j) (3*R j),‖planarGradient (q n) y‖)≤N) :
    ∃ψ : ℕ → ℕ, StrictMono ψ ∧ ∃g : Plane → Plane, Measurable g ∧
      ∀j, IntegrableOn g (ball (c j) (R j)) ∧
        (∀ᶠ n in atTop, IntegrableOn
          (fun x=>‖planarGradient (q (ψ n)) x-g x‖) (ball (c j) (R j))) ∧
        Tendsto (fun n=>∫x in ball (c j) (R j),‖planarGradient (q (ψ n)) x-g x‖)
          atTop (𝓝 0) := by
  classical
  let P (j : ℕ) (f : ℕ → ℕ) := Nonempty (GradientDiskLimit q (c j) (R j) f)
  have hP (j : ℕ) (f : ℕ → ℕ) (hf : StrictMono f) :
      ∃k : ℕ → ℕ, StrictMono k ∧ P j (f∘k) := by
    obtain ⟨M,N,hM,hN,hj⟩ := hlocal j
    exact gradient_disk_subsequence q (c j) (hR j) hM hN hj f hf
  obtain ⟨ψ,hψ,hloc⟩ := exists_harmonic_diagonal P hP
  choose f hf hD hsub using hloc
  let d (j : ℕ) : GradientDiskLimit q (c j) (R j) (f j) := Classical.choice (hD j)
  let u (n : ℕ) := planarGradient (q (ψ n))
  let s (j : ℕ) := ball (c j) (R j)
  have gi (j : ℕ) : IntegrableOn (d j).g (s j) := (d j).integrable
  have ai (j : ℕ) : ∀ᶠ n in atTop, IntegrableOn (fun x=>‖u n x-(d j).g x‖) (s j) := by
    filter_upwards [hsub j] with n hn
    obtain ⟨k,hk⟩:=hn
    change IntegrableOn (fun x=>‖planarGradient (q (ψ n)) x-(d j).g x‖) (s j)
    rw [←hk]
    exact (d j).errorIntegrable k
  have aL (j : ℕ) : Tendsto (fun n=>∫x in s j,‖u n x-(d j).g x‖) atTop (𝓝 0) :=
    harmonic_diagonal_tendsto (fun n=>∫x in s j,‖planarGradient (q n) x-(d j).g x‖)
      (hf j) hψ (hsub j) (d j).errorLimit
  have sm (j : ℕ) : MeasurableSet (s j) := measurableSet_ball
  have agree (j k : ℕ) : (d j).g =ᵐ[volume.restrict (s j∩s k)] (d k).g := by
    exact vector_l1_limit_ae_unique ((sm j).inter (sm k))
      ((gi j).mono_set inter_subset_left) ((gi k).mono_set inter_subset_right)
      ((ai j).mono fun _ h=>h.mono_set inter_subset_left)
      ((ai k).mono fun _ h=>h.mono_set inter_subset_right)
      (vector_l1_limit_subset ((sm j).inter (sm k)) inter_subset_left (ai j) (aL j))
      (vector_l1_limit_subset ((sm j).inter (sm k)) inter_subset_right (ai k) (aL k))
  obtain ⟨g,hgm,hga⟩:=measurable_local_vector_glue s sm (fun j=>(d j).g) gi agree
  refine ⟨ψ,hψ,g,hgm,fun j=>⟨(gi j).congr (hga j).symm,?_,?_⟩⟩
  · filter_upwards [ai j] with n hn
    exact hn.congr (by filter_upwards [hga j] with x hx; rw [hx])
  · refine (aL j).congr fun n=>?_
    exact integral_congr_ae (by filter_upwards [hga j] with x hx; rw [hx])

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
