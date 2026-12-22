module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.WickEnergyWords
public import Mathlib.Analysis.Distribution.Support
public import Mathlib.Analysis.Distribution.TemperedDistribution

/-! # The joint temporal spectral condition for bounded ordered correlations

At every order, the real-time coefficient for an arbitrary positive transfer
contraction defines a unique tempered distribution with positive inverse Fourier
support. Damping and bounded Bernstein modes give two dominated limits in the
full product of time variables. The vacuum reduction removes the absolute first
time without restricting a distribution to a face.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick.TemporalSpectrum

open ComplexTime CyclicSpectrum _root_.MeasureTheory Filter FourierTransform
open scoped SchwartzMap FourierTransform Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : H →L[ℂ] H) (hT : T.IsPositive) (hn : ‖T‖ ≤ 1)

theorem damped_vanish (a : ℝ) (ha : 0 < a) (u v : H) (n : ℕ) (A : Fin n → H →L[ℂ] H)
    (m : 𝓢(EuclideanSpace ℝ (Fin n),ℂ))
    (hm : ∀ p : Fin n → ℝ, (∀ i, 0 ≤ p i) → m (WithLp.toLp 2 p) = 0) :
    (∫ t : EuclideanSpace ℝ (Fin n), (𝓕⁻ m) t * inner ℂ u
      (wordVector (fun r : ℝ => evolution T hT hn ((a:ℂ)+(r:ℂ)*Complex.I)) v n A
        (fun i => t i))) = 0 := by
  let z := fun t : ℝ => (a:ℂ)+(t:ℂ)*Complex.I
  have hz (t : ℝ) : 0 < (z t).re := by simpa [z] using ha
  let B := fun k (t : ℝ) => finiteEvolution T hT hn k (z t) (hz t)
  let C := fun t : ℝ => evolution T hT hn (z t)
  have hB (k : ℕ) (t : ℝ) : ‖B k t‖ ≤ 1 := finiteEvolution_contracts T hT hn k _ _
  have hcoeff (k : ℕ) : PosModes (wordVector (fun t => B k t) v n A) := by
    obtain ⟨K,hK⟩ := finiteEvolution_modes (T:=T) (hT:=hT) (hn:=hn) k a ha
    have e : B k = fun t => ∑ j, energyCharacter t (frequency (bernstein.z j)) • K j := funext hK
    rw [e]
    exact finite_word_modes _ (fun j => frequency_nonneg _) K v n A
  have hbc (r : ℝ) (x : H) : Tendsto (fun k => B k r x) atTop (𝓝 (C r x)) :=
    (ContinuousLinearMap.apply ℂ H x).continuous.continuousAt.tendsto.comp (finiteEvolution_converges T hT hn (z r) (hz r))
  apply limit_zero_pairing (𝓕⁻ m)
    (fun k t => inner ℂ u (wordVector (fun r => B k r) v n A (fun i => t i)))
    (fun t => inner ℂ u (wordVector (fun r => C r) v n A (fun i => t i))) (‖u‖*((∏ i, ‖A i‖)*‖v‖))
  · exact fun k => (modes_test m hm u (hcoeff k)).1
  · exact fun k => (modes_test m hm u (hcoeff k)).2
  · exact fun k t => matrix_word_bound (B k) u v n A _ (fun _ => hB _ _)
  · intro t
    exact (innerSL ℂ u).continuous.continuousAt.tendsto.comp (word_tendsto_strong B C hB hbc v n A (fun i => t i))

omit [CompleteSpace H] in
theorem word_reparam {D E : Type*} (B : E → H →L[ℂ] H) (f : D → E)
    (v : H) (n : ℕ) (O : Fin n → H →L[ℂ] H) (t : Fin n → D) :
    wordVector (fun s => B (f s)) v n O t =
      wordVector (fun s => B s) v n O (fun i => f (t i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change B _ (O 0 _) = B _ (O 0 _)
    exact congrArg (fun x => B (f (t 0)) (O 0 x)) (ih (fun i => O i.succ) (fun i => t i.succ))

def coefficient (a : ℝ) (u v : H) (n : ℕ) (O : Fin n → H →L[ℂ] H)
    (t : EuclideanSpace ℝ (Fin n)) : ℂ :=
  inner ℂ u (wordVector (fun r : ℝ => evolution T hT hn ((a:ℂ)+(r:ℂ)*Complex.I)) v n O
    (fun i => t i))

theorem coefficient_continuous (a : ℝ) (ha : 0 ≤ a) (u v : H) (n : ℕ)
    (O : Fin n → H →L[ℂ] H) : Continuous (coefficient T hT hn a u v n O) := by
  let z := fun (t : EuclideanSpace ℝ (Fin n)) (i : Fin n) => (a:ℂ)+(t i:ℂ)*Complex.I
  have hc : Continuous z := by dsimp [z]; fun_prop
  have hz (t) : z t ∈ tube closedHalf n := by
    intro i
    change 0 ≤ ((a:ℂ)+(t i:ℂ)*Complex.I).re
    simpa using ha
  have h := (vector_word_continuous _ (global_supported_evolution T hT hn) v n O).comp_continuous hc hz
  refine ((innerSL ℂ u).continuous.comp h).congr ?_
  intro t
  exact congrArg (inner ℂ u) (word_reparam (evolution T hT hn) (fun r : ℝ => (a:ℂ)+(r:ℂ)*Complex.I)
    v n O (fun i => t i)).symm

theorem coefficient_bound (a : ℝ) (ha : 0 ≤ a) (u v : H) (n : ℕ) (O : Fin n → H →L[ℂ] H)
    (t : EuclideanSpace ℝ (Fin n)) : ‖coefficient T hT hn a u v n O t‖ ≤ ‖u‖*((∏ i, ‖O i‖)*‖v‖) := by
  apply matrix_word_bound
  intro i
  apply evolution_contracts
  change 0 ≤ ((a:ℂ)+(t i:ℂ)*Complex.I).re
  simpa using ha

theorem boundary_vanish (u v : H) (n : ℕ) (O : Fin n → H →L[ℂ] H)
    (m : 𝓢(EuclideanSpace ℝ (Fin n),ℂ))
    (hm : ∀ p : Fin n → ℝ, (∀ i, 0 ≤ p i) → m (WithLp.toLp 2 p) = 0) :
    (∫ t, (𝓕⁻ m) t * coefficient T hT hn 0 u v n O t) = 0 := by
  let a := fun k : ℕ => 1 / ((k:ℝ)+1)
  have ha (k : ℕ) : 0 < a k := by dsimp [a]; positivity
  let B := fun k (r : ℝ) => evolution T hT hn (((a k:ℝ):ℂ)+(r:ℂ)*Complex.I)
  let C := fun r : ℝ => evolution T hT hn ((0:ℂ)+(r:ℂ)*Complex.I)
  have hb (k) (r : ℝ) : ‖B k r‖ ≤ 1 := by
    apply evolution_contracts
    change 0 ≤ (((a k:ℝ):ℂ)+(r:ℂ)*Complex.I).re
    simpa using (ha k).le
  have hbc (r : ℝ) (x : H) : Tendsto (fun k => B k r x) atTop (𝓝 (C r x)) := by
    let z := (0:ℂ)+(r:ℂ)*Complex.I
    have hza : z ∈ closedHalf := by change 0 ≤ ((0:ℂ)+(r:ℂ)*Complex.I).re; simp
    have ht : Tendsto (fun k : ℕ => ((a k:ℝ):ℂ)+(r:ℂ)*Complex.I) atTop (𝓝 z) :=
      (Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))).add tendsto_const_nhds
    apply ((evolution_strong T hT hn x) z hza).tendsto.comp
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht (Filter.Eventually.of_forall fun k => ?_)
    change 0 ≤ (((a k:ℝ):ℂ)+(r:ℂ)*Complex.I).re
    simpa using (ha k).le
  apply limit_zero_pairing (𝓕⁻ m) (fun k => coefficient T hT hn (a k) u v n O)
    (coefficient T hT hn 0 u v n O) (‖u‖*((∏ i, ‖O i‖)*‖v‖))
  · intro k
    exact (𝓕⁻ m).integrable.mul_bdd (coefficient_continuous T hT hn _ (ha k).le _ _ _ _).aestronglyMeasurable
      (Filter.Eventually.of_forall (coefficient_bound T hT hn _ (ha k).le u v n O))
  · exact fun k => damped_vanish T hT hn (a k) (ha k) u v n O m hm
  · exact fun k => coefficient_bound T hT hn _ (ha k).le u v n O
  · intro t
    exact (innerSL ℂ u).continuous.continuousAt.tendsto.comp (word_tendsto_strong B C hb hbc v n O (fun i => t i))

open scoped ENNReal
/-- Actual distributional temporal spectral condition, not just scalar analyticity
or finiteness of the vacuum two-point spectral measure. -/
def PositiveEnergyBoundary (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℂ) : Prop :=
  (∀ q : 𝓢(EuclideanSpace ℝ (Fin n),ℂ), Integrable (fun t => q t * f t)) ∧
  ∃! W : 𝓢'(EuclideanSpace ℝ (Fin n),ℂ),
    (∀ q : 𝓢(EuclideanSpace ℝ (Fin n),ℂ), W q = ∫ t, q t * f t) ∧
    Distribution.dsupport (fun q : 𝓢(EuclideanSpace ℝ (Fin n),ℂ) => (𝓕⁻ W) q) ⊆ {t | ∀ i, 0 ≤ t i}

theorem actual_temporal_spectral_condition (u v : H) (n : ℕ) (O : Fin n → H →L[ℂ] H) :
    PositiveEnergyBoundary n (coefficient T hT hn 0 u v n O) := by
  let f := coefficient T hT hn 0 u v n O
  refine ⟨fun q => q.integrable.mul_bdd
    (coefficient_continuous T hT hn 0 le_rfl u v n O).aestronglyMeasurable
    (Filter.Eventually.of_forall (coefficient_bound T hT hn 0 le_rfl u v n O)),?_⟩
  have hf : MemLp f ∞ volume := memLp_top_of_bound
    (coefficient_continuous T hT hn 0 le_rfl u v n O).aestronglyMeasurable _
    (Filter.Eventually.of_forall (coefficient_bound T hT hn 0 le_rfl u v n O))
  let W : 𝓢'(EuclideanSpace ℝ (Fin n),ℂ) := _root_.MeasureTheory.Lp.toTemperedDistribution (hf.toLp f)
  have hW (q : 𝓢(EuclideanSpace ℝ (Fin n),ℂ)) : W q = ∫ t, q t * f t := by
    rw [show W q = _ from Lp.toTemperedDistribution_apply _ q]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx,smul_eq_mul]
  refine ⟨W,⟨hW,?_⟩,?_⟩
  · apply Set.sInter_subset_of_mem
    refine ⟨?_,?_⟩
    · intro q hq
      change W (𝓕⁻ q) = 0
      rw [hW]
      apply boundary_vanish
      intro p hp
      apply image_eq_zero_of_notMem_tsupport
      exact fun h => hq h hp
    · simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_le continuous_const (PiLp.continuous_apply 2 _ i)
  · intro V hV
    ext q
    exact (hV.1 q).trans (hW q).symm

theorem evolution_fixes {u : H} (hu : T u = u) {z : ℂ} (hz : z ∈ closedHalf) :
    evolution T hT hn z u = u := by
  have hn' (k : ℕ) : (T^k) u = u := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ' T]; change T ((T^k) u) = u; rw [ih,hu]
  apply vectors_eq_on_closed (f:=fun w => evolution T hT hn w u) (g:=fun _ => u)
    (evolution_orbit_hol T hT hn u) (differentiableOn_const u) (evolution_strong T hT hn u) continuousOn_const
    (C:=‖u‖) (D:=‖u‖) ?_ (fun _ _ => le_rfl) ?_ hz
  · intro w hw
    exact ((evolution T hT hn w).le_opNorm u).trans (mul_le_of_le_one_left (norm_nonneg _)
      (evolution_contracts T hT hn (show 0 ≤ w.re from le_of_lt hw)))
  · intro k hk
    cases k with
    | zero => omega
    | succ k => rw [evolution_sample]; exact hn' _

theorem remove_initial_gap {u : H} (hu : T u = u) (v : H) (n : ℕ)
    (O : Fin (n+1) → H →L[ℂ] H) (τ : ℝ) (t : EuclideanSpace ℝ (Fin n)) :
    coefficient T hT hn 0 u v (n+1) O
      (WithLp.toLp 2 (Fin.cons (α:=fun _ : Fin (n+1) => ℝ) τ (fun i => t i))) =
    coefficient T hT hn 0 ((O 0).adjoint u) v n (fun i => O i.succ) t := by
  let z := ((0:ℝ):ℂ)+(τ:ℂ)*Complex.I
  have hz : z ∈ closedHalf := by change 0 ≤ (((0:ℝ):ℂ)+(τ:ℂ)*Complex.I).re; simp
  have adj : (evolution T hT hn z).adjoint u = u := by
    rw [← ContinuousLinearMap.star_eq_adjoint,evolution_star T hT hn hz]
    exact evolution_fixes T hT hn hu (star_mem_half hz)
  unfold coefficient
  simp only [wordVector,Fin.cons_zero,Fin.cons_succ]
  rw [← ContinuousLinearMap.adjoint_inner_left (evolution T hT hn z),adj,
    ContinuousLinearMap.adjoint_inner_left (O 0)]

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick.TemporalSpectrum
