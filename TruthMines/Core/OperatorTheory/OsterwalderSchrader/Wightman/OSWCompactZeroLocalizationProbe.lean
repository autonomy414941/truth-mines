module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwingerPhysicalCut
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWSmoothCutoffForCovarianceProbe
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

@[expose] public section

noncomputable section
open Set Filter Complex
open scoped Topology SchwartzMap ContDiff
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open OSWCompactCutoff

namespace OSWCompactZeroLocalization
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

structure ZeroPatch (D : 𝓢(E,ℂ)→L[ℂ]ℂ) where
  small : Set E
  large : Set E
  open_small : IsOpen small
  χ : 𝓢(E,ℂ)
  compact : HasCompactSupport (χ : E→ℂ)
  support : tsupport (χ : E→ℂ) ⊆ large
  one : EqOn (χ : E→ℂ) (fun _=>1) small
  zero : ∀ g : 𝓢(E,ℂ),HasCompactSupport (g : E→ℂ) → tsupport (g : E→ℂ) ⊆ large → D g=0

private theorem finite_zero_localization {D : 𝓢(E,ℂ)→L[ℂ]ℂ}
    (patches : List (ZeroPatch D)) (f : 𝓢(E,ℂ)) (hC : HasCompactSupport (f : E→ℂ))
    (hCover : ∀ x∈tsupport (f : E→ℂ), ∃ p∈patches,x∈p.small) : D f=0 := by
  induction patches generalizing f with
  | nil =>
    have h0 : f=0 := by
      ext x
      by_contra hn
      obtain ⟨p,hp,_⟩ := hCover x (subset_tsupport (f : E→ℂ) hn)
      exact List.not_mem_nil hp
    simp [h0]
  | cons a as ih =>
    let g := SchwartzMap.smulLeftCLM ℂ (a.χ : E→ℂ) f
    let r := f-g
    have he (x : E) : g x=a.χ x*f x :=
      SchwartzMap.smulLeftCLM_apply_apply a.χ.hasTemperateGrowth f x
    have hgSupp : tsupport (g : E→ℂ) ⊆ tsupport (a.χ : E→ℂ) := by
      apply closure_minimal ?_ isClosed_closure
      intro x hx
      apply subset_tsupport
      intro h
      apply hx
      rw [he,h,zero_mul]
    have hrSupp : tsupport (r : E→ℂ) ⊆ tsupport (f : E→ℂ) ∩ a.smallᶜ := by
      apply closure_minimal ?_ (isClosed_closure.inter a.open_small.isClosed_compl)
      intro x hx
      have hr : r x=f x-a.χ x*f x := by change f x-g x=_; rw [he]
      refine ⟨subset_tsupport (f : E→ℂ) ?_,?_⟩
      · intro h
        apply hx
        rw [hr,h,mul_zero,sub_zero]
      · intro h
        apply hx
        rw [hr,a.one h,one_mul,sub_self]
    have hgC : HasCompactSupport (g : E→ℂ) := a.compact.of_isClosed_subset (isClosed_tsupport _) hgSupp
    have hrC : HasCompactSupport (r : E→ℂ) :=
      hC.of_isClosed_subset (isClosed_tsupport _) (fun _ hx=>(hrSupp hx).1)
    have hg := a.zero g hgC (hgSupp.trans a.support)
    have hr := ih r hrC (fun x hx=>by
      obtain ⟨p,hp,hxP⟩ := hCover x (hrSupp hx).1
      rcases List.mem_cons.1 hp with e | hIn
      · subst p
        exact False.elim ((hrSupp hx).2 hxP)
      · exact ⟨p,hIn,hxP⟩)
    have hsum : g+r=f := by dsimp [r]; abel
    rw [←hsum,map_add,hg,hr,zero_add]

/-- A continuous Schwartz distribution vanishes on every test supported in
an open set if it vanishes on locally supported compact smooth tests. -/
theorem zero_of_local_compact_tests (D : 𝓢(E,ℂ)→L[ℂ]ℂ) {U : Set E}
    (hLocal : ∀ x∈U, ∃ V : Set E,IsOpen V ∧ x∈V ∧
      ∀ g : 𝓢(E,ℂ),HasCompactSupport (g : E→ℂ) → tsupport (g : E→ℂ) ⊆ V → D g=0)
    (f : 𝓢(E,ℂ)) (hf : tsupport (f : E→ℂ) ⊆ U) : D f=0 := by
  classical
  have hCompact (g : 𝓢(E,ℂ)) (hg : HasCompactSupport (g : E→ℂ))
      (hG : tsupport (g : E→ℂ) ⊆ U) : D g=0 := by
    let X := tsupport (g : E→ℂ)
    have hPatch (x : X) : ∃ P : ZeroPatch D,x.val∈P.small := by
      obtain ⟨V,hVo,hVx,hVT⟩ := hLocal x.val (hG x.property)
      obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (hVo.mem_nhds hVx)
      have hS : Metric.closedBall x.val (r/2) ⊆ V :=
        (Metric.closedBall_subset_ball (by linarith)).trans hball
      obtain ⟨a,ha,haV,ha1⟩ := exists_schwartz_mask (isCompact_closedBall x.val (r/2)) hVo hS
      exact ⟨⟨Metric.ball x.val (r/2),V,Metric.isOpen_ball,a,ha,haV,
        fun y hy=>ha1 (Metric.ball_subset_closedBall hy),hVT⟩,Metric.mem_ball_self (by positivity)⟩
    choose Q hQ using hPatch
    have hC : X ⊆ ⋃ i : X,(Q i).small := fun x hx=>mem_iUnion.mpr ⟨⟨x,hx⟩,hQ ⟨x,hx⟩⟩
    obtain ⟨s,hs⟩ := hg.elim_finite_subcover (fun i : X=>(Q i).small) (fun i=>(Q i).open_small) hC
    apply finite_zero_localization (s.toList.map Q) g hg
    intro x hx
    obtain ⟨i,hi,hsmall⟩ := mem_iUnion₂.mp (hs hx)
    exact ⟨Q i,List.mem_map.mpr ⟨i,Finset.mem_toList.mpr hi,rfl⟩,hsmall⟩
  let b : ContDiffBump (0:E) := ⟨1,2,by norm_num,by norm_num⟩
  let g (x : E) : ℂ := b x
  have hg : HasCompactSupport g := b.hasCompactSupport.comp_left Complex.ofReal_zero
  have hCg : ContDiff ℝ ∞ g := Complex.ofRealCLM.contDiff.comp b.contDiff
  have hg0 : g 0=1 := by
    show (b 0:ℂ)=1
    rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le),Complex.ofReal_one]
  let a := dilationSchwartzCutoff g hg hCg f
  have ha : Tendsto a (𝓝[>] (0:ℝ)) (𝓝 f) :=
    (dilationSchwartzCutoff_tendsto g hg hCg hg0 f).mono_left nhdsWithin_le_nhds
  have hZ : ∀ᶠ t : ℝ in 𝓝[>] 0, D (a t)=0 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0<t := ht
    apply hCompact (a t) (compactSupport_dilationSchwartzCutoff g hg hCg f ht'.ne')
    apply (show tsupport (a t : E→ℂ) ⊆ tsupport (f : E→ℂ) from ?_).trans hf
    apply closure_minimal ?_ isClosed_closure
    intro x hx
    apply subset_tsupport
    intro h0
    apply hx
    change dilationSchwartzCutoff g hg hCg f t x=0
    simp [dilationSchwartzCutoff,ht'.ne',Pi.mul_apply,h0]
  exact tendsto_nhds_unique ((D.continuous.tendsto f).comp ha)
    (tendsto_const_nhds.congr' (hZ.mono (fun _ ht=>ht.symm)))

end OSWCompactZeroLocalization
