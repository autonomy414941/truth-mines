module

public import TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence.Algebra
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Tactic.Linarith

/-!
# Local Euclidean and half-space divergence theorems

Specializes Mathlib's box divergence theorem
`MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable` to compactly supported `C¹`
vector fields on `ℝ^n` and on the closed half-space `{y : ℝ^{m+1} | 0 ≤ y 0}`, matching
Mathlib's model space `EuclideanHalfSpace (m + 1)`.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open Set MeasureTheory
open scoped BigOperators ContDiff Topology

namespace TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence

/-- The closed upper half-space `{y ∈ ℝ^{m+1} | 0 ≤ y 0}`, equal to `range (𝓡∂ (m + 1))`. -/
def halfSpaceSet (m : ℕ) : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
  { y | 0 ≤ y 0 }

/-- The open upper half-space `{y ∈ ℝ^{m+1} | 0 < y 0}`, equal to `interior (range (𝓡∂ (m + 1)))`. -/
def openHalfSpaceSet (m : ℕ) : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
  { y | 0 < y 0 }

lemma isClosed_halfSpaceSet (m : ℕ) : IsClosed (halfSpaceSet m) :=
  isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin (m + 1))).continuous

lemma isOpen_openHalfSpaceSet (m : ℕ) : IsOpen (openHalfSpaceSet m) :=
  isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin (m + 1))).continuous

lemma interior_halfSpaceSet (m : ℕ) : interior (halfSpaceSet m) = openHalfSpaceSet m := by
  let f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun y => y 0
  change interior (f ⁻¹' Ici 0) = f ⁻¹' Ioi 0
  rw [← (PiLp.isOpenMap_apply 2 _ 0).preimage_interior_eq_interior_preimage, interior_Ici]
  exact (EuclideanSpace.proj (0 : Fin (m + 1))).continuous

lemma frontier_halfSpaceSet (m : ℕ) :
    frontier (halfSpaceSet m) = { y : EuclideanSpace ℝ (Fin (m + 1)) | y 0 = 0 } := by
  rw [frontier, (isClosed_halfSpaceSet m).closure_eq, interior_halfSpaceSet]
  ext y
  simp only [mem_sdiff, halfSpaceSet, openHalfSpaceSet, mem_ofPred_eq, not_lt]
  exact ⟨fun ⟨h1, h2⟩ => le_antisymm h2 h1, fun h => ⟨h.ge, h.le⟩⟩

lemma volume_frontier_halfSpaceSet (m : ℕ) : volume (frontier (halfSpaceSet m)) = 0 := by
  rw [frontier_halfSpaceSet]
  exact volume_hyperplane_zero_eq_zero m

lemma uniqueDiffOn_halfSpaceSet (m : ℕ) : UniqueDiffOn ℝ (halfSpaceSet m) :=
  uniqueDiffOn_convex (fun _ hx _ hy _ _ _ _ _ => by dsimp [halfSpaceSet] at hx hy ⊢; positivity)
    ⟨EuclideanSpace.single 0 1, by
      rw [interior_halfSpaceSet]
      change (0 : ℝ) < (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)) 0
      simp⟩

private lemma toLp_single {n : ℕ} (i : Fin n) :
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm (Pi.single i (1 : ℝ)) =
      EuclideanSpace.single i (1 : ℝ) := by
  ext j
  simp [EuclideanSpace.single]

/-- Coordinate divergence theorem on `ℝ^n` for a compactly supported `C¹` vector field. -/
theorem integral_divergence_eq_zero_of_hasCompactSupport {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hF : ContDiff ℝ 1 F) (hsupp : HasCompactSupport F) :
    ∫ y, ∑ i : Fin n, fderiv ℝ (fun z => F z i) y (EuclideanSpace.single i 1) = 0 := by
  cases n with
  | zero => simp
  | succ m =>
    obtain ⟨R, hR⟩ :=
      hsupp.isCompact.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin (m + 1)))
    set M : ℝ := max R 0 + 1
    have hM : 0 < M := by positivity
    let a : Fin (m + 1) → ℝ := fun _ => -M
    let b : Fin (m + 1) → ℝ := fun _ => M
    have hle : a ≤ b := fun _ => by simp only [a, b]; linarith
    let e : (Fin (m + 1) → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m + 1) => ℝ)).symm
    have hvanish : ∀ x : Fin (m + 1) → ℝ, (∃ i, |x i| ≥ M) → F (e x) = 0 := by
      intro x ⟨i, hi⟩
      apply image_eq_zero_of_notMem_tsupport
      intro hx
      have hnorm : ‖e x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hx
      have hcoord : |x i| ≤ ‖e x‖ := by
        simpa [Real.norm_eq_abs, e] using PiLp.norm_apply_le (e x) i
      have : R < M := lt_of_le_of_lt (le_max_left R 0) (by linarith)
      linarith
    let f : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ) := fun x => (F (e x)).ofLp
    let f' : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ) →L[ℝ] (Fin (m + 1) → ℝ) :=
      fun x => (e.symm.toContinuousLinearMap.comp (fderiv ℝ F (e x))).comp e.toContinuousLinearMap
    have hf_cont : Continuous f := e.symm.continuous.comp (hF.continuous.comp e.continuous)
    have hf_diff : ∀ x, HasFDerivAt f (f' x) x := fun x => by
      have h1 : HasFDerivAt F (fderiv ℝ F (e x)) (e x) :=
        (hF.differentiable one_ne_zero (e x)).hasFDerivAt
      exact e.symm.toContinuousLinearMap.hasFDerivAt.comp x (h1.comp x e.hasFDerivAt)
    have hdiv_eq : ∀ x : Fin (m + 1) → ℝ,
        ∑ i : Fin (m + 1), f' x (Pi.single i 1) i =
        ∑ i : Fin (m + 1), fderiv ℝ (fun z => F z i) (e x) (EuclideanSpace.single i 1) := by
      intro x
      refine Finset.sum_congr rfl fun i _ => ?_
      have hcoord : HasFDerivAt (fun z => F z i)
          ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ F (e x))) (e x) :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp (e x)
          (hF.differentiable one_ne_zero (e x)).hasFDerivAt
      rw [hcoord.fderiv]
      change (fderiv ℝ F (e x) (e (Pi.single i 1))) i =
        (fderiv ℝ F (e x) (EuclideanSpace.single i 1)) i
      exact congrArg (fun v => (fderiv ℝ F (e x) v) i) (toLp_single i)
    have hbox_int : IntegrableOn (fun x => ∑ i : Fin (m + 1), f' x (Pi.single i 1) i) (Icc a b) := by
      refine Continuous.integrableOn_Icc ?_
      refine continuous_finsetSum _ fun i _ => ?_
      have heq_i : (fun x => f' x (Pi.single i 1) i) =
          fun x => ((fderiv ℝ F (e x)) (EuclideanSpace.single i 1)) i := by
        funext x
        change (fderiv ℝ F (e x) (e (Pi.single i 1))) i = _
        exact congrArg (fun v => (fderiv ℝ F (e x) v) i) (toLp_single i)
      rw [heq_i]
      exact (EuclideanSpace.proj i).continuous.comp
        (((ContinuousLinearMap.apply ℝ _ (EuclideanSpace.single i 1)).continuous).comp
          ((hF.continuous_fderiv one_ne_zero).comp e.continuous))
    have hdiv_box := integral_divergence_of_hasFDerivAt_off_countable a b hle f f' ∅ countable_empty
      hf_cont.continuousOn (fun x _ => hf_diff x) hbox_int
    have hfaces : ∑ i : Fin (m + 1),
        ((∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), f (i.insertNth (b i) x) i) -
         (∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), f (i.insertNth (a i) x) i)) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have hf1 : ∀ x, f (i.insertNth (b i) x) i = 0 := fun x => by
        have := hvanish (i.insertNth (b i) x) ⟨i, by simp [b, abs_of_pos hM]⟩
        exact congrFun (congrArg WithLp.ofLp this) i
      have hf2 : ∀ x, f (i.insertNth (a i) x) i = 0 := fun x => by
        have := hvanish (i.insertNth (a i) x) ⟨i, by simp [a, abs_of_pos hM]⟩
        exact congrFun (congrArg WithLp.ofLp this) i
      simp [hf1, hf2]
    rw [hfaces] at hdiv_box
    have hset_eq : ∫ x in Icc a b,
        ∑ i : Fin (m + 1), fderiv ℝ (fun z => F z i) (e x) (EuclideanSpace.single i 1) =
        ∫ x, ∑ i : Fin (m + 1), fderiv ℝ (fun z => F z i) (e x) (EuclideanSpace.single i 1) := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
      have houtside : ∃ i, |x i| > M := by
        by_contra hall
        push Not at hall
        apply hx
        exact ⟨fun i => by have := (abs_le.mp (hall i)).1; simpa [a] using this,
               fun i => by have := (abs_le.mp (hall i)).2; simpa [b] using this⟩
      obtain ⟨i, hi⟩ := houtside
      have hnot : e x ∉ tsupport F := by
        intro hmem
        have hnorm : ‖e x‖ ≤ R := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hR hmem
        have hcoord : |x i| ≤ ‖e x‖ := by
          simpa [Real.norm_eq_abs, e] using PiLp.norm_apply_le (e x) i
        have : R < M := lt_of_le_of_lt (le_max_left R 0) (by linarith)
        linarith
      have hev : F =ᶠ[𝓝 (e x)] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
      refine Finset.sum_eq_zero fun j _ => ?_
      have hevj : (fun z => F z j) =ᶠ[𝓝 (e x)] 0 :=
        hev.mono fun z hz => by simp [hz]
      rw [hevj.fderiv_eq]
      simp
    have hvp : MeasurePreserving e volume volume := PiLp.volume_preserving_toLp (Fin (m + 1))
    have hchg : ∫ y, ∑ i : Fin (m + 1), fderiv ℝ (fun z => F z i) y (EuclideanSpace.single i 1) =
        ∫ x, ∑ i : Fin (m + 1), fderiv ℝ (fun z => F z i) (e x) (EuclideanSpace.single i 1) := by
      have := hvp.setIntegral_preimage_emb e.toHomeomorph.measurableEmbedding
        (fun y => ∑ i : Fin (m + 1), fderiv ℝ (fun z => F z i) y (EuclideanSpace.single i 1))
        univ
      simpa using this.symm
    rw [hchg, ← hset_eq]
    simpa only [hdiv_eq] using hdiv_box

/-- Coordinate divergence theorem on the closed half-space `{y ∈ ℝ^{m+1} | 0 ≤ y 0}` for a
compactly supported `C¹` vector field. The outward direction is `-e₀`, producing the minus sign
on the boundary integral. -/
theorem integral_halfSpace_divergence_of_hasCompactSupport {m : ℕ}
    (F : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)))
    (hF : ContDiffOn ℝ 1 F (halfSpaceSet m))
    (hsupp : ∃ K : Set (EuclideanSpace ℝ (Fin (m + 1))),
      IsCompact K ∧ ∀ y ∈ halfSpaceSet m, y ∉ K → F y = 0) :
    ∫ y in halfSpaceSet m,
      ∑ i : Fin (m + 1), fderivWithin ℝ (fun z => F z i) (halfSpaceSet m) y
        (EuclideanSpace.single i 1) =
      -∫ y' : EuclideanSpace ℝ (Fin m), F (halfSpaceEmbedding m y') 0 := by
  obtain ⟨K, hK, hKvan⟩ := hsupp
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin (m + 1)))
  set M : ℝ := max R 0 + 1
  have hM : 0 < M := by positivity
  let a : Fin (m + 1) → ℝ := fun i => if i = 0 then 0 else -M
  let b : Fin (m + 1) → ℝ := fun _ => M
  have hle : a ≤ b := fun i => by
    simp only [a, b]
    split_ifs <;> linarith
  let e : (Fin (m + 1) → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m + 1) => ℝ)).symm
  let H : Set (Fin (m + 1) → ℝ) := { x | 0 ≤ x 0 }
  have he_pre : e ⁻¹' halfSpaceSet m = H := by ext x; rfl
  have hIcc_sub : Icc a b ⊆ H := fun x hx => by
    have := hx.1 0
    simpa [a, H] using this
  have hvanish : ∀ x : Fin (m + 1) → ℝ, 0 ≤ x 0 → (∃ i, |x i| > M - 1 / 2) → F (e x) = 0 := by
    intro x hx0 ⟨i, hi⟩
    apply hKvan (e x) hx0
    intro hmem
    have hnorm : ‖e x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hmem
    have hcoord : |x i| ≤ ‖e x‖ := by
      simpa [Real.norm_eq_abs, e] using PiLp.norm_apply_le (e x) i
    have : R ≤ max R 0 := le_max_left R 0
    linarith
  let f : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ) := fun x => (F (e x)).ofLp
  let df : EuclideanSpace ℝ (Fin (m + 1)) →
      EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
    fun y => fderivWithin ℝ F (halfSpaceSet m) y
  let f' : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ) →L[ℝ] (Fin (m + 1) → ℝ) :=
    fun x => (e.symm.toContinuousLinearMap.comp (df (e x))).comp e.toContinuousLinearMap
  have hf_cont : ContinuousOn f (Icc a b) :=
    e.symm.continuous.comp_continuousOn
      (hF.continuousOn.comp e.continuous.continuousOn (fun x hx => hIcc_sub hx))
  have hf_diff : ∀ x ∈ (Set.pi Set.univ fun i => Ioo (a i) (b i)) \ (∅ : Set _),
      HasFDerivAt f (f' x) x := by
    intro x ⟨hx, _⟩
    have hx0 : 0 < x 0 := by
      have := (hx 0 (Set.mem_univ 0)).1
      simpa [a] using this
    have hopen : halfSpaceSet m ∈ 𝓝 (e x) :=
      Filter.mem_of_superset ((isOpen_openHalfSpaceSet m).mem_nhds hx0)
        (fun z hz => show (0 : ℝ) ≤ z 0 from le_of_lt hz)
    have hdiff_within : HasFDerivWithinAt F (df (e x)) (halfSpaceSet m) (e x) :=
      (hF.differentiableOn one_ne_zero (e x) hx0.le).hasFDerivWithinAt
    have hdiff_at : HasFDerivAt F (df (e x)) (e x) := hdiff_within.hasFDerivAt hopen
    exact e.symm.toContinuousLinearMap.hasFDerivAt.comp x (hdiff_at.comp x e.hasFDerivAt)
  have hdf_cont : ContinuousOn df (halfSpaceSet m) :=
    hF.continuousOn_fderivWithin (uniqueDiffOn_halfSpaceSet m) (by simp)
  have hdiv_eq : ∀ y ∈ halfSpaceSet m,
      ∑ i : Fin (m + 1), fderivWithin ℝ (fun z => F z i) (halfSpaceSet m) y
        (EuclideanSpace.single i 1) =
      ∑ i : Fin (m + 1), (df y (EuclideanSpace.single i 1)) i := by
    intro y hy
    refine Finset.sum_congr rfl fun i _ => ?_
    have hcoord : HasFDerivWithinAt (fun z => F z i)
        ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (df y)) (halfSpaceSet m) y :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasFDerivWithinAt y
        (hF.differentiableOn one_ne_zero y hy).hasFDerivWithinAt
    rw [hcoord.fderivWithin (uniqueDiffOn_halfSpaceSet m y hy)]
    rfl
  have hf'_eq : ∀ x : Fin (m + 1) → ℝ,
      ∑ i : Fin (m + 1), f' x (Pi.single i 1) i =
      ∑ i : Fin (m + 1), (df (e x) (EuclideanSpace.single i 1)) i := by
    intro x
    refine Finset.sum_congr rfl fun i _ => ?_
    change (df (e x) (e (Pi.single i 1))) i = (df (e x) (EuclideanSpace.single i 1)) i
    exact congrArg (fun v => (df (e x) v) i) (toLp_single i)
  have hbox_int : IntegrableOn (fun x => ∑ i : Fin (m + 1), f' x (Pi.single i 1) i) (Icc a b) := by
    refine ContinuousOn.integrableOn_Icc ?_
    have heq_sum : (fun x => ∑ i : Fin (m + 1), f' x (Pi.single i 1) i) =
        fun x => ∑ i : Fin (m + 1), (df (e x) (EuclideanSpace.single i 1)) i :=
      funext hf'_eq
    rw [heq_sum]
    refine continuousOn_finsetSum _ fun i _ => ?_
    exact (EuclideanSpace.proj i).continuous.comp_continuousOn
      (((ContinuousLinearMap.apply ℝ _ (EuclideanSpace.single i 1)).continuous).comp_continuousOn
        (hdf_cont.comp e.continuous.continuousOn (fun x hx => hIcc_sub hx)))
  have hdiv_box := integral_divergence_of_hasFDerivAt_off_countable a b hle f f' ∅ countable_empty
    hf_cont hf_diff hbox_int
  have hfaces : ∑ i : Fin (m + 1),
      ((∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), f (i.insertNth (b i) x) i) -
       (∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), f (i.insertNth (a i) x) i)) =
      -∫ x' : Fin m → ℝ, f (Fin.cons (α := fun _ => ℝ) 0 x') 0 := by
    rw [Finset.sum_eq_single (0 : Fin (m + 1))]
    · have hfront : ∀ x' : Fin m → ℝ,
          f ((0 : Fin (m + 1)).insertNth (α := fun _ => ℝ) (b 0) x') 0 = 0 := fun x' => by
        have h0 : 0 ≤ (0 : Fin (m + 1)).insertNth (α := fun _ => ℝ) (b 0) x' 0 := by simp [b, hM.le]
        have := hvanish ((0 : Fin (m + 1)).insertNth (α := fun _ => ℝ) (b 0) x') h0
          ⟨0, by simp [b, abs_of_pos hM]⟩
        exact congrFun (congrArg WithLp.ofLp this) 0
      have hback_eq : ∀ x' : Fin m → ℝ,
          f ((0 : Fin (m + 1)).insertNth (α := fun _ => ℝ) (a 0) x') 0 =
          f (Fin.cons (α := fun _ => ℝ) 0 x') 0 := fun x' => by
        simp [a, Fin.insertNth_zero']
      have hback_set : ∫ x' in Icc (a ∘ (0 : Fin (m + 1)).succAbove)
            (b ∘ (0 : Fin (m + 1)).succAbove), f (Fin.cons (α := fun _ => ℝ) 0 x') 0 =
          ∫ x' : Fin m → ℝ, f (Fin.cons (α := fun _ => ℝ) 0 x') 0 := by
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x' hx' => ?_
        have houtside : ∃ j : Fin m, |x' j| > M := by
          by_contra hall
          push Not at hall
          apply hx'
          exact ⟨fun j => by
                  have := (abs_le.mp (hall j)).1
                  simpa [a, Fin.succAbove_zero, Fin.succ_ne_zero] using this,
                 fun j => by
                  have := (abs_le.mp (hall j)).2
                  simpa [b, Fin.succAbove_zero] using this⟩
        obtain ⟨j, hj⟩ := houtside
        have h0 : 0 ≤ (Fin.cons (α := fun _ => ℝ) (0 : ℝ) x') 0 := by simp
        have := hvanish (Fin.cons (α := fun _ => ℝ) 0 x') h0
          ⟨j.succ, by simpa using lt_trans (by linarith) hj⟩
        exact congrFun (congrArg WithLp.ofLp this) 0
      simp only [hfront, integral_zero, zero_sub, hback_eq, hback_set]
    · intro i _ hi
      rcases Fin.eq_succ_of_ne_zero hi with ⟨j, rfl⟩
      have hfront_int : ∫ x' in Icc (a ∘ j.succ.succAbove) (b ∘ j.succ.succAbove),
          f (j.succ.insertNth (α := fun _ => ℝ) (b j.succ) x') j.succ = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun x' hx' => ?_
        have hx0 : 0 ≤ j.succ.insertNth (α := fun _ => ℝ) (b j.succ) x' 0 := by
          let z0 : Fin m := ⟨0, Nat.zero_lt_of_lt j.isLt⟩
          have := hx'.1 z0
          have h0 : j.succ.succAbove z0 = 0 := by simp [Fin.succAbove, z0, Fin.lt_def]
          rw [← h0, Fin.insertNth_apply_succAbove]; simpa [a, h0] using this
        have := hvanish (j.succ.insertNth (α := fun _ => ℝ) (b j.succ) x') hx0
          ⟨j.succ, by simp [b, abs_of_pos hM]⟩
        exact congrFun (congrArg WithLp.ofLp this) j.succ
      have hback_int : ∫ x' in Icc (a ∘ j.succ.succAbove) (b ∘ j.succ.succAbove),
          f (j.succ.insertNth (α := fun _ => ℝ) (a j.succ) x') j.succ = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun x' hx' => ?_
        have hx0 : 0 ≤ j.succ.insertNth (α := fun _ => ℝ) (a j.succ) x' 0 := by
          let z0 : Fin m := ⟨0, Nat.zero_lt_of_lt j.isLt⟩
          have := hx'.1 z0
          have h0 : j.succ.succAbove z0 = 0 := by simp [Fin.succAbove, z0, Fin.lt_def]
          rw [← h0, Fin.insertNth_apply_succAbove]; simpa [a, h0] using this
        have := hvanish (j.succ.insertNth (α := fun _ => ℝ) (a j.succ) x') hx0
          ⟨j.succ, by simp [a, Fin.succ_ne_zero, abs_of_pos hM]⟩
        exact congrFun (congrArg WithLp.ofLp this) j.succ
      rw [hfront_int, hback_int, sub_self]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hfaces] at hdiv_box
  have hrhs : ∫ x' : Fin m → ℝ, f (Fin.cons (α := fun _ => ℝ) 0 x') 0 =
      ∫ y' : EuclideanSpace ℝ (Fin m), F (halfSpaceEmbedding m y') 0 := by
    let e' : (Fin m → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin m) :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m => ℝ)).symm
    have hvp' : MeasurePreserving e' volume volume := PiLp.volume_preserving_toLp (Fin m)
    have := hvp'.setIntegral_preimage_emb e'.toHomeomorph.measurableEmbedding
      (fun y' : EuclideanSpace ℝ (Fin m) => F (halfSpaceEmbedding m y') 0) univ
    simpa [f, e, e', halfSpaceEmbedding] using this
  have hvp : MeasurePreserving e volume volume := PiLp.volume_preserving_toLp (Fin (m + 1))
  have hlhs_change :
      ∫ y in halfSpaceSet m,
        ∑ i : Fin (m + 1), fderivWithin ℝ (fun z => F z i) (halfSpaceSet m) y
          (EuclideanSpace.single i 1) =
      ∫ x in H, ∑ i : Fin (m + 1), (df (e x) (EuclideanSpace.single i 1)) i := by
    rw [setIntegral_congr_fun (isClosed_halfSpaceSet m).measurableSet hdiv_eq]
    rw [← hvp.setIntegral_preimage_emb e.toHomeomorph.measurableEmbedding _ (halfSpaceSet m),
      he_pre]
  have hH_eq_box :
      ∫ x in H, ∑ i : Fin (m + 1), (df (e x) (EuclideanSpace.single i 1)) i =
      ∫ x in Icc a b, ∑ i : Fin (m + 1), (df (e x) (EuclideanSpace.single i 1)) i := by
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
      (isClosed_le continuous_const (continuous_apply 0)).measurableSet.nullMeasurableSet
      hIcc_sub ?_
    refine Filter.Eventually.of_forall fun x ⟨hxH, hxnot⟩ => ?_
    have houtside : ∃ i, |x i| > M - 1 / 2 := by
      by_contra hall
      push Not at hall
      apply hxnot
      refine ⟨fun i => ?_, fun i => ?_⟩
      · simp only [a]
        split_ifs with hi
        · subst hi; exact hxH
        · linarith [(abs_le.mp (hall i)).1]
      · simp only [b]
        linarith [(abs_le.mp (hall i)).2]
    have hU : IsOpen { z : EuclideanSpace ℝ (Fin (m + 1)) | ∃ i, |z i| > M - 1 / 2 } := by
      have : { z : EuclideanSpace ℝ (Fin (m + 1)) | ∃ i, |z i| > M - 1 / 2 } =
          ⋃ i, (fun z => |z i|) ⁻¹' Ioi (M - 1 / 2) := by ext z; simp
      rw [this]
      exact isOpen_iUnion fun i =>
        isOpen_Ioi.preimage (continuous_abs.comp (EuclideanSpace.proj i).continuous)
    have hzero_on : EqOn F 0 (halfSpaceSet m ∩ { z | ∃ i, |z i| > M - 1 / 2 }) := by
      intro z ⟨hzH, hzO⟩
      obtain ⟨i, hi⟩ := hzO
      exact hvanish z.ofLp hzH ⟨i, hi⟩
    have hnhds : F =ᶠ[𝓝[halfSpaceSet m] (e x)] 0 := by
      filter_upwards [nhdsWithin_le_nhds (hU.mem_nhds houtside), self_mem_nhdsWithin]
        with z hzO hzH
      exact hzero_on ⟨hzH, hzO⟩
    have hxH' : e x ∈ halfSpaceSet m := hxH
    have hdf_zero : df (e x) = 0 := by
      have hh : HasFDerivWithinAt F (0 : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1))) (halfSpaceSet m) (e x) :=
        (hasFDerivWithinAt_const (0 : EuclideanSpace ℝ (Fin (m + 1))) (e x) (halfSpaceSet m)).congr_of_eventuallyEq
          hnhds (hzero_on ⟨hxH', houtside⟩)
      exact hh.fderivWithin (uniqueDiffOn_halfSpaceSet m (e x) hxH')
    simp [hdf_zero]
  rw [hlhs_change, hH_eq_box, ← hrhs]
  simpa only [hf'_eq] using hdiv_box

end TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence
