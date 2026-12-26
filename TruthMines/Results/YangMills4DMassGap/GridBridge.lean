/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.Witness
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwingerPhysicalCut
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwartzIntegration.CompactCutoff
public import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Fixed-time convergence, moving lattice grids and the OS mass gap

The fixed-time limit and the lattice estimate need not be given at the same arguments.
A Baire argument transfers a continuous bound without assuming convergence at rounded
times. Translate each slot into the open time chamber, then use compact Schwartz
cutoffs. The resulting single words span a dense subspace. A common physical rate
on their individual diagonal correlations gives the spectral bound for both gap
clauses in the statement. This file does not establish the lattice estimate.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.YangMills4DMassGap

open Filter Set MeasureTheory
open TruthMines.Core.MeasureTheory.GaugeTheory TruthMines.Core.OperatorTheory.OsterwalderSchrader
open Schwinger Schwinger.Cut.Wick
open scoped Topology NNReal SchwartzMap

/-- If a moving grid approaches every point and the estimate holds frequently along
each approximating sequence, then the pointwise continuous limit satisfies it everywhere.
The sampling indices need not be simultaneous for different points. -/
theorem le_zero_of_moving_grid {X : Type*} [TopologicalSpace X] [BaireSpace X]
    {f : ℕ → X → ℝ} {g : X → ℝ} (hf : ∀ k, Continuous (f k)) (hg : Continuous g)
    (hl : ∀ x, Tendsto (fun k => f k x) atTop (𝓝 (g x)))
    (hs : ∀ x, ∃ y : ℕ → X, Tendsto y atTop (𝓝 x) ∧ ∃ᶠ k in atTop, f k (y k) ≤ 0) :
    ∀ x, g x ≤ 0 := by
  intro x
  by_contra! hx
  obtain ⟨r, hr, hxr⟩ := exists_between hx
  let U (m : ℕ) := ⋃ k ≥ m, {z | f k z < r}
  have ho (m : ℕ) : IsOpen (U m) :=
    isOpen_iUnion fun k => isOpen_iUnion fun _ => isOpen_lt (hf k) continuous_const
  have hd (m : ℕ) : Dense (U m) := by
    intro z
    obtain ⟨y, hy, hfreq⟩ := hs z
    apply mem_closure_of_frequently_of_tendsto _ hy
    exact (hfreq.and_eventually (eventually_ge_atTop m)).mono fun k hk =>
      mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨hk.2, hk.1.trans_lt hr⟩⟩
  have hs' : (⋂ m, U m) ⊆ {z | g z ≤ r} := by
    intro z hz
    apply le_of_tendsto_of_frequently (hl z)
    refine frequently_atTop.mpr fun m => ?_
    obtain ⟨k, hk⟩ := mem_iUnion.mp (mem_iInter.mp hz m)
    obtain ⟨hkm, hz'⟩ := mem_iUnion.mp hk
    exact ⟨k, hkm, le_of_lt hz'⟩
  exact hxr.not_ge (closure_minimal hs' (isClosed_le hg continuous_const)
    (dense_iInter_of_isOpen ho hd x))

variable {L : Type} {n : ℕ}

/-- A compact test in the open chamber with a positive margin between slots
and from the time-zero plane. The margin can be different for each word. -/
def InteriorWord (w : PositiveWord L) : Prop :=
  HasCompactSupport (w.test : _ → ℂ) ∧ ∃ δ : ℝ, 0 < δ ∧
    (∀ x ∈ tsupport (w.test : _ → ℂ), ∀ i, δ ≤ x i 0) ∧
    (∀ x ∈ tsupport (w.test : _ → ℂ), ∀ i j, i < j → δ ≤ x j 0 - x i 0)

private lemma InteriorWord.separated {w : PositiveWord L} (hw : InteriorWord w) :
    ∃ δ : ℝ, 0 < δ ∧ (∀ x ∈ tsupport (w.test : _ → ℂ), ∀ i, δ ≤ x i 0) ∧
      ∀ x ∈ tsupport (w.test : _ → ℂ), ∀ i j, i ≠ j → δ ≤ ‖x i - x j‖ := by
  obtain ⟨_, δ, hd, hp, hs⟩ := hw
  refine ⟨δ, hd, hp, fun x hx i j hij => ?_⟩
  have h {i j} (hij : i < j) : δ ≤ ‖x j - x i‖ :=
    (hs x hx i j hij).trans ((le_abs_self _).trans (PiLp.norm_apply_le (x j - x i) 0))
  rcases lt_or_gt_of_ne hij with h' | h'
  · rw [norm_sub_rev]; exact h h'
  · exact h h'

private lemma pair_wordPolynomial (F : Family L) (x y : PositiveWord L) :
    schwingerPair F (wordPolynomial x) (wordPolynomial y) = schwingerKernel F x y := by
  simp only [wordPolynomial, schwingerPair, realizePolynomial_single, one_smul, star_star]

/-- The word norm uses joint Schwartz continuity of the tensor product. No
boundedness of the scale-dependent lattice distributions is assumed. -/

private lemma continuous_quantize_word {F : Family L} (hF : ReflectionPositiveSchwinger F)
    (a : Fin n → L) : Continuous (fun f : {f : Test n // PositiveOrdered f} =>
      FormDomain.quantize (schwingerForm F hF) (wordPolynomial ⟨n,a,f.val,f.property⟩)) := by
  let W := {f : Test n // PositiveOrdered f}
  let v := fun f : W => FormDomain.quantize (schwingerForm F hF)
    (wordPolynomial ⟨n,a,f.val,f.property⟩)
  have hk : Continuous (fun p : W × W => inner ℂ (v p.1) (v p.2)) := by
    let w := fun f : W => (⟨n,a,f.val,f.property⟩ : PositiveWord L)
    have hker (p : W × W) : inner ℂ (v p.1) (v p.2) = schwingerKernel F (w p.1) (w p.2) := by
      unfold v
      rw [FormDomain.inner_quantize]
      exact pair_wordPolynomial _ _ _
    simp_rw [hker]
    have ha : Continuous (fun f : Test n => reflectedAdjoint timeFlip f) :=
      (SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap).continuous.comp
        ((rotateTest n timeFlip).continuous.comp (permutationTest n Fin.revPerm).continuous)
    have ht : Continuous (fun p : W × W => outerTest (reflectedAdjoint timeFlip p.1.val)
        p.2.val) := by
      rw [continuous_iff_continuousAt]
      exact fun p => outerTest_tendsto
        ((ha.comp (continuous_subtype_val.comp continuous_fst)).tendsto p)
        ((continuous_subtype_val.comp continuous_snd).tendsto p)
    exact (F (n+n) (Fin.append (a ∘ Fin.rev) a)).continuous.comp
      ((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (splitArguments n n)).continuous.comp ht)
  change Continuous v
  rw [continuous_iff_continuousAt]
  intro f
  have hsq : Continuous (fun g => ‖v g - v f‖ ^ 2) := by
    simp_rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_sub_left, inner_sub_right]
    have cc : Continuous (fun _ : W => f) := continuous_const
    have c0 : Continuous (fun _ : W => inner ℂ (v f) (v f)) := continuous_const
    exact Complex.continuous_re.comp (((hk.comp (continuous_id.prodMk continuous_id)).sub
      (hk.comp (continuous_id.prodMk cc))).sub
      ((hk.comp (cc.prodMk continuous_id)).sub c0))
  have hc : Continuous (fun g => ‖v g - v f‖) := by simpa using hsq.sqrt
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa using hc.tendsto f

private def slotDelays (n : ℕ) (i : Fin n) := timeVector ((i.val : ℝ) + 1)

private lemma slotDelays_time (x : Fin n → Euclidean4) (r : ℝ≥0) (j : Fin n) :
    (x - (r : ℝ) • slotDelays n) j 0 = x j 0 - (r : ℝ) * (j.val + 1 : ℝ) := by
  simp [slotDelays, PiLp.smul_apply, smul_eq_mul]

private lemma staggered_chamber {x : Fin n → Euclidean4} (r : ℝ≥0)
    (hx : PositiveTimeChamber (x - (r : ℝ) • slotDelays n)) :
    (∀ i, (r : ℝ) < x i 0) ∧
    (∀ i j : Fin n, i < j → (r : ℝ) < x j 0 - x i 0) := by
  constructor
  · intro i
    have h := hx.1 i
    rw [slotDelays_time] at h
    rw [mul_add, mul_one] at h
    exact lt_of_le_of_lt (le_add_of_nonneg_left (mul_nonneg
      (show (0:ℝ) ≤ r from r.property) (Nat.cast_nonneg (α := ℝ) i.val))) (sub_pos.mp h)
  · intro i j hij
    have h := hx.2 hij
    simp only [slotDelays_time] at h
    have hl : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val + 1 ≤ j.val from hij)
    have hb := mul_le_mul_of_nonneg_left hl (show (0:ℝ) ≤ r from r.property)
    rw [mul_add, mul_one] at hb
    rw [mul_add (r : ℝ) (j.val : ℝ), mul_one] at h
    linarith only [h, hb]

private lemma mem_of_interior_word {F : Family L} {hF : ReflectionPositiveSchwinger F}
    {M : Submodule ℂ (FormDomain.PhysicalHilbert (schwingerForm F hF))} (hc : IsClosed (SetLike.coe M))
    (hi : ∀ w, InteriorWord w → FormDomain.quantize (schwingerForm F hF) (wordPolynomial w) ∈ M)
    (w : PositiveWord L) : FormDomain.quantize (schwingerForm F hF) (wordPolynomial w) ∈ M := by
  obtain ⟨n, a, f, hf⟩ := w
  obtain ⟨S, hS, e⟩ := isClosed_induced_iff.mp (hc.preimage (continuous_quantize_word hF a))
  have hs (g : Test n) (hg : PositiveOrdered g) :
      g ∈ S ↔ FormDomain.quantize (schwingerForm F hF) (wordPolynomial ⟨n,a,g,hg⟩) ∈ M := by
    exact Set.ext_iff.mp e ⟨g,hg⟩
  apply (hs f hf).mp
  have hv : Tendsto (fun r : ℝ≥0 => (r : ℝ) • slotDelays n) (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous (fun r : ℝ≥0 => (r : ℝ) • slotDelays n) := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  refine hS.mem_of_tendsto ((translation_parameter_at_zero f).comp hv) ?_
  filter_upwards [eventually_mem_nhdsWithin] with r hr
  let g := f.compSubConstCLM ℂ ((r : ℝ) • slotDelays n)
  have h0 : (0 : ℝ) < r := hr
  have hx {x} (h : x ∈ Function.support (g : _ → ℂ)) :
      PositiveTimeChamber (x - (r : ℝ) • slotDelays n) :=
    Classical.byContradiction fun hn => h (hf _ hn).1
  have ct (i : Fin n) : Continuous (fun x : Fin n → Euclidean4 => x i 0) :=
    (EuclideanSpace.proj 0).continuous.comp (continuous_apply _)
  have hp (x) (h : x ∈ tsupport (g : _ → ℂ)) (i) : (r : ℝ) ≤ x i 0 :=
    closure_minimal (s := Function.support (g : _ → ℂ)) (t := {y | (r : ℝ) ≤ y i 0})
      (fun _ hy => ((staggered_chamber r (hx hy)).1 i).le)
      (isClosed_le continuous_const (ct i)) h
  have hd (x) (h : x ∈ tsupport (g : _ → ℂ)) (i j) (hij : i < j) : (r : ℝ) ≤ x j 0 - x i 0 :=
    closure_minimal (s := Function.support (g : _ → ℂ)) (t := {y | (r : ℝ) ≤ y j 0 - y i 0})
      (fun _ hy => ((staggered_chamber r (hx hy)).2 i j hij).le)
      (isClosed_le continuous_const ((ct j).sub (ct i))) h
  obtain ⟨u, hu, huC, huS, _⟩ :=
    SchwartzIntegration.CompactCutoff.exists_compactSchwartzApprox g
  refine hS.mem_of_tendsto (hu.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' := Cut.positiveOrdered_of_tsupport (u t) fun x h =>
    ⟨fun i => h0.trans_le (hp x (huS t h) i),
      fun i j hij => sub_pos.mp (h0.trans_le (hd x (huS t h) i j hij))⟩
  exact (hs _ ht').mpr (hi _ ⟨huC t ht, r, h0, fun x h => hp x (huS t h),
    fun x h => hd x (huS t h)⟩)

/-- The closed linear span of the individual compact interior words is the
full physical Hilbert space, including the vacuum. -/
theorem dense_of_interior_words {F : Family L} {hF : ReflectionPositiveSchwinger F}
    (M : Submodule ℂ (FormDomain.PhysicalHilbert (schwingerForm F hF)))
    (hi : ∀ w, InteriorWord w → FormDomain.quantize (schwingerForm F hF) (wordPolynomial w) ∈ M) :
    Dense (SetLike.coe M) := by
  have hw := mem_of_interior_word (hF := hF) M.isClosed_topologicalClosure
    (fun w h => M.le_topologicalClosure (hi w h))
  intro x
  refine (FormDomain.denseRange_quantize (schwingerForm F hF)).induction_on x
    M.isClosed_topologicalClosure ?_
  intro p
  change FormDomain.quantize _ p ∈ M.topologicalClosure
  induction p using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact M.topologicalClosure.zero_mem
  | add p q hp hq => rw [map_add]; exact M.topologicalClosure.add_mem hp hq
  | single w c =>
      have he : Finsupp.single w c = c • wordPolynomial w := by simp [wordPolynomial, Finsupp.smul_single]
      rw [he, map_smul]
      exact M.topologicalClosure.smul_mem c (hw w)

/-- The connected pairing at a real physical time uses original observables in
both blocks and reflects the first test function. -/
def originalConnected (F : Family L) (p : TestPolynomial L) (t : ℝ≥0) : ℂ :=
  let vac := wordPolynomial (vacuumWord L)
  schwingerPair F p (advancePolynomial t p) - star (schwingerPair F vac p) * schwingerPair F vac p

private theorem continuous_originalConnected (F : Family L) (p : TestPolynomial L) :
    Continuous (originalConnected F p) :=
  (schwingerPair_continuous_advance F p p).sub continuous_const

private theorem originalConnected_eq {F : Family L} (hOS : ScalarOSTimeData F)
    (p : TestPolynomial L) (t : ℝ≥0) :
    originalConnected F p t =
      PhysicalScaleLimit.connected (intrinsicT hOS) (intrinsicVacuum hOS)
        (FormDomain.quantize (schwingerForm F hOS.reflected) p) t := by
  rw [PhysicalScaleLimit.connected, intrinsicT_q, intrinsicVacuum,
    FormDomain.inner_quantize, FormDomain.inner_quantize]
  rfl

private theorem tendsto_interior_connected {S : ℕ → Family L} {F : Family L}
    (h : ∀ n w (f : Test n), UniformlyNonCoincident f →
      Tendsto (fun k => S k n w f) atTop (𝓝 (F n w f)))
    {w : PositiveWord L} (hw : InteriorWord w) (t : ℝ≥0) :
    Tendsto (fun k => originalConnected (S k) (wordPolynomial w) t) atTop
      (𝓝 (originalConnected F (wordPolynomial w) t)) := by
  obtain ⟨δ, hd, hp, hs⟩ := hw.separated
  have hl (z : PositiveWord L)
      (hz : ∀ x ∈ tsupport (z.test : _ → ℂ), ∀ i, δ ≤ x i 0)
      (he : ∀ x ∈ tsupport (z.test : _ → ℂ), ∀ i j, i ≠ j → δ ≤ ‖x i - x j‖)
      (s : ℝ≥0) : Tendsto (fun k => schwingerPair (S k) (wordPolynomial z)
        (advancePolynomial s (wordPolynomial w))) atTop
        (𝓝 (schwingerPair F (wordPolynomial z) (advancePolynomial s (wordPolynomial w)))) := by
    have ha : advancePolynomial s (wordPolynomial w) = wordPolynomial (advanceWord s w) := by
      simp only [wordPolynomial, advancePolynomial, realizePolynomial_single, one_smul]
    simp only [ha, pair_wordPolynomial]
    exact h _ _ _ (reflectedTestPair_uniformlyNonCoincident z.test w.test hd hz he hp hs s)
  have hv := hl (vacuumWord L) (fun _ _ i => Fin.elim0 i) (fun _ _ i => Fin.elim0 i) 0
  rw [advancePolynomial_zero] at hv
  exact (hl w hp hs t).sub (hv.star.mul hv)

/-- Rounding is needed only for the upper estimate. Convergence at each fixed
real time suffices. -/

private theorem pass_grid_bound {S : ℕ → Family L} {F : Family L} {p : TestPolynomial L}
    (hlim : ∀ t, Tendsto (fun k => originalConnected (S k) p t)
      atTop (𝓝 (originalConnected F p t))) {a : ℕ → ℝ}
    (ha : ∀ k, 0 < a k) (h0 : Tendsto a atTop (𝓝 0)) {Δ C : ℝ}
    (hgrid : ∀ t : ℝ≥0, ∃ᶠ k in atTop,
      ‖originalConnected (S k) p (Real.toNNReal (PhysicalScaleLimit.latticeElapsed (a k) t))‖ ≤
        C * Real.exp (-Δ * PhysicalScaleLimit.latticeElapsed (a k) t)) :
    ∀ t : ℝ≥0, ‖originalConnected F p t‖ ≤ C * Real.exp (-Δ * (t : ℝ)) := by
  let b (t : ℝ≥0) := C * Real.exp (-Δ * (t : ℝ))
  have hb : Continuous b := by unfold b; fun_prop
  have aux (t : ℝ≥0) : ∃ y : ℕ → ℝ≥0, Tendsto y atTop (𝓝 t) ∧
      ∃ᶠ k in atTop, ‖originalConnected (S k) p (y k)‖ - b (y k) ≤ 0 := by
    refine ⟨fun k => Real.toNNReal (PhysicalScaleLimit.latticeElapsed (a k) t), ?_, ?_⟩
    · simpa [Function.comp_def] using (continuous_real_toNNReal.tendsto (t : ℝ)).comp
        (PhysicalScaleLimit.latticeElapsed_tendsto ha t.property h0)
    · refine (hgrid t).mono fun k hk => sub_nonpos.mpr ?_
      have hp : 0 ≤ PhysicalScaleLimit.latticeElapsed (a k) t :=
        mul_nonneg (ha k).le (Nat.cast_nonneg _)
      simpa only [b, Real.coe_toNNReal _ hp] using hk
  exact fun t => sub_nonpos.mp (le_zero_of_moving_grid
    (fun k => (continuous_originalConnected (S k) p).norm.sub hb)
    ((continuous_originalConnected F p).norm.sub hb)
    (fun t => (hlim t).norm.sub tendsto_const_nhds) aux t)

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] {d : ℕ}

/-- The doubled limit identifies the original-label continuum observables. -/
theorem HasReflectedDoubleOffDiagLimit.original
    {ρ : G →* Matrix.unitaryGroup (Fin d) ℂ} {hρ : Continuous ρ}
    {a β : ℕ → ℝ} {M : ℕ → Fin 4 → ℕ} {b₀ : ℝ} {hTr : YangMillsScalingTrajectory a β M b₀}
    {O : ℕ → L → C(LinkField G, ℂ)} {φ : ℕ → ℕ} {F : Family L}
    (hd : HasReflectedDoubleOffDiagLimit ρ hρ hTr O φ F) :
    let _ := hTr.neZero
    let _ : Fact (Continuous ρ) := ⟨hρ⟩
    ∀ n w (f : Test n), UniformlyNonCoincident f →
      Tendsto (fun k => latticeSchwinger (periodicWilsonLaw ρ (M (φ k)) (β (φ k)))
        (O (φ k)) (a (φ k)) n w f) atTop (𝓝 (F n w f)) := by
  let _ := hTr.neZero
  let _ : Fact (Continuous ρ) := ⟨hρ⟩
  obtain ⟨F₂, he, hl⟩ := hd
  intro _ _ n w f hf
  rw [← he n w f hf]
  refine (hl n (Sum.inl ∘ w) f hf).congr (fun k => ?_)
  rw [latticeSchwinger_apply, latticeSchwinger_apply]
  rfl

/-- The centered vectors with a specified exponential rate form a linear
subspace. Their constants need not be uniform in the test. -/

private def decayingOrbits {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : H →L[ℂ] H) (Ω : H) (r : ℝ) : Submodule ℂ H where
  carrier := {x | ∃ C : ℝ, ∀ n : ℕ, ‖(vacuumRestriction T Ω ^ n)
    ((vacuumOrthogonal Ω).orthogonalProjectionOnto x)‖ ≤ C * r ^ n}
  zero_mem' := ⟨0, fun n => by simp⟩
  add_mem' := by
    rintro x y ⟨C,hx⟩ ⟨D,hy⟩
    refine ⟨C+D, fun n => ?_⟩
    rw [map_add, map_add, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hx n) (hy n))
  smul_mem' := by
    rintro c x ⟨C,hx⟩
    refine ⟨‖c‖ * C, fun n => ?_⟩
    rw [map_smul, map_smul, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hx n) (norm_nonneg _)

/-- Diagonal bounds on individual words suffice. Polarization or uniform control
on all finite linear combinations at finite lattice spacing is unnecessary. -/
theorem gap_of_interior_decay {F : Family L} (hOS : ScalarOSTimeData F) {Δ : ℝ}
    (hb : ∀ w, InteriorWord w → ∃ C : ℝ, ∀ t : ℝ≥0,
      ‖originalConnected F (wordPolynomial w) t‖ ≤ C * Real.exp (-Δ * (t : ℝ))) :
    HasOSTimeMassGap hOS Δ := by
  obtain ⟨h₀, hAdd, hPos, _, hΩunit, hΩ⟩ := intrinsic_time_semigroup_quantization hOS
  intro u
  let Ω := intrinsicVacuum hOS
  let P := (vacuumOrthogonal Ω).orthogonalProjectionOnto
  let T := intrinsicT hOS u
  let A := vacuumRestriction T Ω
  let r := Real.exp (-Δ * (u : ℝ))
  have hr : 0 < r := Real.exp_pos _
  let M := decayingOrbits T Ω r
  have hd : Dense (SetLike.coe M) := by
    apply dense_of_interior_words (hF := hOS.reflected)
    intro w hw
    obtain ⟨C,hC⟩ := hb w hw
    let x := FormDomain.quantize (schwingerForm F hOS.reflected) (wordPolynomial w)
    refine ⟨Real.sqrt C, fun n => ?_⟩
    have h := hC ((n+n) • u)
    rw [originalConnected_eq hOS, PhysicalScaleLimit.connected,
      PhysicalScaleLimit.time_semigroup_nsmul _ h₀ hAdd u,
      ← centered_coefficient T (hPos u).1.isSelfAdjoint Ω hΩunit (hΩ u)] at h
    have he : -Δ * (((n+n) • u : ℝ≥0) : ℝ) = ((n+n : ℕ) : ℝ) * (-Δ * (u : ℝ)) := by
      simp [nsmul_eq_mul, mul_left_comm]
    rw [he, Real.exp_nat_mul] at h
    have hp := (hPos u).1.orthogonalProjectionOnto_comp (vacuumOrthogonal Ω)
    have hsq : ‖(A^n) (P x)‖ ^ 2 ≤ C * r ^ (n+n) := by
      rw [squared_norm_eq_even_coefficient A hp.isSelfAdjoint]
      exact h
    rw [pow_add, ← sq] at hsq
    have hn := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul' _ (sq_nonneg _),
      Real.sqrt_sq (pow_nonneg hr.le n)] at hn
  have hd' : DenseRange (fun x : M => x.val) := denseRange_subtype_val.mpr hd
  apply (vacuum_spectrum_iff_connected_decay T (hPos u).1 Ω (hΩ u) hΩunit _ hd' hr).mpr
  rintro ⟨x,hx⟩
  obtain ⟨C,hC⟩ := hx
  refine ⟨‖P x‖ * C, fun n => ?_⟩
  rw [← centered_coefficient T (hPos u).1.isSelfAdjoint Ω hΩunit (hΩ u), mul_assoc]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hC n) (norm_nonneg _))

/-- The common rate is in physical units. The constant may depend on a single
compactly supported word. No two times have to use the same sampling indices. -/
def FrequentGridBound (S : ℕ → Family L) (a : ℕ → ℝ) (Δ : ℝ) : Prop :=
  ∀ w, InteriorWord w → ∃ C : ℝ, ∀ t : ℝ≥0, ∃ᶠ k in atTop,
    ‖originalConnected (S k) (wordPolynomial w)
      (Real.toNNReal (PhysicalScaleLimit.latticeElapsed (a k) t))‖ ≤
        C * Real.exp (-Δ * PhysicalScaleLimit.latticeElapsed (a k) t)

/-- Fixed-test convergence and bounds on a moving time grid imply the OS spectral
bound on the entire vacuum complement. -/
theorem gap_of_frequent_grid_bound {S : ℕ → Family L} {F : Family L}
    (hOS : ScalarOSTimeData F) {a : ℕ → ℝ} (ha : ∀ k, 0 < a k)
    (h0 : Tendsto a atTop (𝓝 0))
    (hlim : ∀ n w (f : Test n), UniformlyNonCoincident f →
      Tendsto (fun k => S k n w f) atTop (𝓝 (F n w f)))
    {Δ : ℝ} (hb : FrequentGridBound S a Δ) :
    HasOSTimeMassGap hOS Δ := by
  apply gap_of_interior_decay hOS
  intro w hw
  obtain ⟨C,hC⟩ := hb w hw
  exact ⟨C, pass_grid_bound (tendsto_interior_connected hlim hw) ha h0 hC⟩

variable {ρ : G →* Matrix.unitaryGroup (Fin d) ℂ} {hρ : Continuous ρ}
  {a β : ℕ → ℝ} {M : ℕ → Fin 4 → ℕ} {b₀ : ℝ} {hTr : YangMillsScalingTrajectory a β M b₀}
  {O : ℕ → L → C(LinkField G, ℂ)} {F : Family L} {Δ : ℝ}

/-- Main family. Only the original off-diagonal limits in the curvature data are used. -/
theorem FixedStencilCurvatureLimit.gap {l₀ : L}
    (hc : FixedStencilCurvatureLimit ρ hρ hTr l₀ O F) (hOS : ScalarOSTimeData F)
    (hb : let _ := hTr.neZero
      let _ : Fact (Continuous ρ) := ⟨hρ⟩
      FrequentGridBound (fun k => latticeSchwinger (periodicWilsonLaw ρ (M k) (β k))
        (O k) (a k)) a Δ) : HasOSTimeMassGap hOS Δ := by
  let _ := hTr.neZero
  let _ : Fact (Continuous ρ) := ⟨hρ⟩
  exact gap_of_frequent_grid_bound hOS hTr.mesh_pos hTr.mesh_zero
    (fun n w f hf => hc.offDiag_limit n w f hf) hb

/-- Universal clause. The doubled limit identifies the original labels on
both sides. No equality between mixed and original label limits is needed. -/
theorem HasReflectedDoubleOffDiagLimit.gap {φ : ℕ → ℕ}
    (hd : HasReflectedDoubleOffDiagLimit ρ hρ hTr O φ F) (hφ : StrictMono φ)
    (hOS : ScalarOSTimeData F)
    (hb : let _ := hTr.neZero
      let _ : Fact (Continuous ρ) := ⟨hρ⟩
      FrequentGridBound (fun k => latticeSchwinger (periodicWilsonLaw ρ (M (φ k)) (β (φ k)))
        (O (φ k)) (a (φ k))) (a ∘ φ) Δ) : HasOSTimeMassGap hOS Δ := by
  let _ := hTr.neZero
  let _ : Fact (Continuous ρ) := ⟨hρ⟩
  exact gap_of_frequent_grid_bound hOS (fun _ => hTr.mesh_pos _)
    (hTr.mesh_zero.comp hφ.tendsto_atTop) hd.original hb
end TruthMines.Results.YangMills4DMassGap
