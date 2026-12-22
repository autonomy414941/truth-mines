import TruthMines.NeumannCount.Fourier
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Transverse exponentials and orthogonality on a box

Points of `ℝ^{n+1}` are split into the first coordinate and `n` transverse ones. The
exponentials with frequencies in `N⁻¹ ℤⁿ` depend only on the transverse coordinates and
are orthogonal on a cube of side `2πN`.
-/

open MeasureTheory ComplexConjugate Finset
open scoped Real

noncomputable section
namespace TruthMines.NeumannSlicing

open NeumannCount

variable {n : ℕ} {ι : Type*} [Fintype ι]

/-- Transverse exponential. -/
def mode (q : Fin n → ℝ) (x : Space (n+1)) : ℂ :=
  Complex.exp ((∑ i, q i * x i.succ : ℝ) * Complex.I)

theorem mode_norm (q : Fin n → ℝ) (x : Space (n+1)) : ‖mode q x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

/-- Finite combination of transverse exponentials. -/
def field (q : ι → Fin n → ℝ) : EuclideanSpace ℂ ι →ₗ[ℂ] (Space (n+1) → ℂ) where
  toFun z x := ∑ c, z c * mode (q c) x
  map_add' z w := by
    funext x
    simp [add_mul, sum_add_distrib]
  map_smul' a z := by
    funext x
    simp [mul_sum, mul_assoc]

theorem field_apply (q : ι → Fin n → ℝ) (z : EuclideanSpace ℂ ι) (x : Space (n+1)) :
    field q z x = ∑ c, z c * mode (q c) x := rfl

theorem field_cont (q : ι → Fin n → ℝ) (z : EuclideanSpace ℂ ι) : Continuous (field q z) := by
  change Continuous fun x => ∑ c, z c * mode (q c) x
  unfold mode
  fun_prop

/-- Slab of a transverse cube. -/
def box (n : ℕ) (N s t : ℝ) : Set (Space (n+1)) :=
  {x | (s < x 0 ∧ x 0 ≤ t) ∧ ∀ i : Fin n, -(π * N) < x i.succ ∧ x i.succ ≤ π * N}

private def sides (n : ℕ) (N s t : ℝ) : Fin (n+1) → Set ℝ :=
  Fin.cons (Set.Ioc s t) fun _ => Set.Ioc (-(π * N)) (π * N)

private lemma box_eq (N s t : ℝ) :
    box n N s t = (MeasurableEquiv.toLp 2 (Fin (n+1) → ℝ)).symm ⁻¹'
      Set.pi Set.univ (sides n N s t) := by
  ext x
  simp only [box, sides, Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies,
    Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
  rfl

theorem box_measurable (N s t : ℝ) : MeasurableSet (box n N s t) := by
  rw [box_eq]
  refine (MeasurableEquiv.measurable _) (MeasurableSet.univ_pi fun i => ?_)
  refine Fin.cases measurableSet_Ioc (fun _ => measurableSet_Ioc) i

private lemma box_prod (N s t : ℝ) (f : Fin (n+1) → ℝ → ℂ) :
    ∫ x in box n N s t, ∏ i, f i (x i) =
      (∫ y in Set.Ioc s t, f 0 y) *
        ∏ i : Fin n, ∫ y in Set.Ioc (-(π * N)) (π * N), f i.succ y := by
  have h := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (n+1))
  rw [box_eq]
  have h1 := h.setIntegral_preimage_emb (MeasurableEquiv.measurableEmbedding _)
    (fun y : Fin (n+1) → ℝ => ∏ i, f i (y i)) (Set.pi Set.univ (sides n N s t))
  refine Eq.trans h1 ?_
  rw [volume_pi, Measure.restrict_pi_pi, integral_fintype_prod_eq_prod, Fin.prod_univ_succ]
  rfl

private lemma line_orthogonal {N : ℝ} (hN : 0 < N) {k : ℤ} :
    ∫ y in Set.Ioc (-(π * N)) (π * N), Complex.exp ((k / N * y : ℝ) * Complex.I) =
      if k = 0 then ((2 * π * N : ℝ) : ℂ) else 0 := by
  have hle : -(π * N) ≤ π * N := by
    have : 0 < π * N := by positivity
    linarith
  rw [← intervalIntegral.integral_of_le hle]
  split_ifs with hk
  · subst hk
    simp only [Int.cast_zero, zero_div, zero_mul, Complex.ofReal_zero, Complex.exp_zero,
      intervalIntegral.integral_const]
    rw [show π * N - -(π * N) = 2 * π * N by ring]
    simp
  · have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
    have hc : (k / N * Complex.I : ℂ) ≠ 0 :=
      mul_ne_zero (div_ne_zero hk' hN') Complex.I_ne_zero
    have he (y : ℝ) : Complex.exp ((k / N * y : ℝ) * Complex.I) =
        Complex.exp ((k / N * Complex.I : ℂ) * y) := by
      congr 1
      push_cast
      ring
    simp_rw [he]
    rw [integral_exp_mul_complex hc]
    have h1 : Complex.exp ((k / N * Complex.I : ℂ) * (π * N : ℝ)) =
        Complex.exp ((k / N * Complex.I : ℂ) * (-(π * N) : ℝ)) := by
      rw [Complex.exp_eq_exp_iff_exists_int]
      refine ⟨k, ?_⟩
      push_cast
      field_simp
      ring
    rw [h1, sub_self, zero_div]

private lemma mode_pair (p q : Fin n → ℝ) (x : Space (n+1)) :
    conj (mode p x) * mode q x =
      ∏ i : Fin n, Complex.exp (((q i - p i) * x i.succ : ℝ) * Complex.I) := by
  rw [mode, mode, ← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_sum]
  congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I, ← sum_mul, ← Complex.ofReal_sum]
  simp only [sub_mul, sum_sub_distrib, Complex.ofReal_sub]
  ring

/-- Frequencies are distinct points of the lattice `N⁻¹ ℤⁿ`. -/
structure OnLattice (N : ℝ) (q : ι → Fin n → ℝ) : Prop where
  inj : Function.Injective q
  coord : ∀ c, ∃ k : Fin n → ℤ, ∀ i, q c i = k i / N

omit [Fintype ι] in
private lemma pair_integral {N : ℝ} (hN : 0 < N) {q : ι → Fin n → ℝ} (hq : OnLattice N q)
    [DecidableEq ι] (s t : ℝ) (g : ℝ → ℝ) (c d : ι) :
    ∫ x in box n N s t, (g (x 0) : ℂ) * (conj (mode (q c) x) * mode (q d) x) =
      if c = d then (((∫ y in Set.Ioc s t, g y) * (2 * π * N)^n : ℝ) : ℂ) else 0 := by
  let f : Fin (n+1) → ℝ → ℂ := Fin.cons (fun y => (g y : ℂ))
    fun i y => Complex.exp (((q d i - q c i) * y : ℝ) * Complex.I)
  have hf (x : Space (n+1)) : (g (x 0) : ℂ) * (conj (mode (q c) x) * mode (q d) x) =
      ∏ i, f i (x i) := by
    rw [mode_pair, Fin.prod_univ_succ]
    simp [f]
  simp_rw [hf]
  rw [box_prod]
  obtain ⟨k, hk⟩ := hq.coord c
  obtain ⟨l, hl⟩ := hq.coord d
  have h1 (i : Fin n) : ∫ y in Set.Ioc (-(π * N)) (π * N), f i.succ y =
      if l i - k i = 0 then ((2 * π * N : ℝ) : ℂ) else 0 := by
    rw [← line_orthogonal hN]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [f, Fin.cons_succ, hk, hl]
    congr 3
    push_cast
    ring
  have h0 : ∫ y in Set.Ioc s t, f 0 y = ((∫ y in Set.Ioc s t, g y : ℝ) : ℂ) := by
    simp only [f, Fin.cons_zero]
    exact integral_ofReal
  simp_rw [h1]
  rw [h0]
  split_ifs with hcd
  · subst hcd
    have : k = l := by
      funext i
      have := (hk i).symm.trans (hl i)
      rw [div_left_inj' hN.ne'] at this
      exact_mod_cast this
    subst this
    simp
  · obtain ⟨i, hi⟩ : ∃ i, l i - k i ≠ 0 := by
      by_contra hcon
      push Not at hcon
      refine hcd (hq.inj (funext fun i => ?_))
      rw [hk, hl, sub_eq_zero.mp (hcon i)]
    rw [prod_eq_zero (mem_univ i) (by simp [hi]), mul_zero]

private lemma field_sq (q : ι → Fin n → ℝ) (z : EuclideanSpace ℂ ι) (x : Space (n+1)) :
    ((‖field q z x‖^2 : ℝ) : ℂ) =
      ∑ c, ∑ d, conj (z c) * z d * (conj (mode (q c) x) * mode (q d) x) := by
  push_cast
  rw [← Complex.conj_mul', field_apply, map_sum, sum_mul_sum]
  refine sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_
  rw [map_mul]
  ring

private lemma box_finite (N s t : ℝ) : volume (box n N s t) < ⊤ := by
  have h := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (n+1))
  rw [box_eq, h.measure_preimage_equiv, volume_pi, Measure.pi_pi]
  refine ENNReal.prod_lt_top fun i _ => ?_
  refine Fin.cases ?_ (fun i => ?_) i <;> simp [sides]

theorem box_integrable (N s t : ℝ) {f : Space (n+1) → ℂ} (hf : Continuous f) :
    IntegrableOn f (box n N s t) := by
  have hb : Bornology.IsBounded (box n N s t) := by
    rw [box_eq]
    let e := (EuclideanSpace.equiv (Fin (n+1)) ℝ)
    have h : Bornology.IsBounded (Set.pi Set.univ (sides n N s t)) := by
      refine Bornology.IsBounded.pi fun i => ?_
      refine Fin.cases ?_ (fun i => ?_) i
      · exact Metric.isBounded_Ioc _ _
      · exact Metric.isBounded_Ioc _ _
    have h' := (e.symm : (Fin (n+1) → ℝ) →L[ℝ] Space (n+1)).lipschitzWith.isBounded_image h
    refine h'.subset fun x hx => ⟨e x, hx, e.symm_apply_apply x⟩
  exact (hf.continuousOn.integrableOn_compact hb.isCompact_closure).mono_set subset_closure

/-- Parseval on a slab, with a weight in the first coordinate. -/
theorem box_parseval {N : ℝ} (hN : 0 < N) {q : ι → Fin n → ℝ} (hq : OnLattice N q)
    (s t : ℝ) {g : ℝ → ℝ} (hg : Continuous g) (z : EuclideanSpace ℂ ι) :
    ∫ x in box n N s t, g (x 0) * ‖field q z x‖^2 =
      (∫ y in Set.Ioc s t, g y) * (2 * π * N)^n * ‖z‖^2 := by
  classical
  have hc : ((∫ x in box n N s t, g (x 0) * ‖field q z x‖^2 : ℝ) : ℂ) =
      (((∫ y in Set.Ioc s t, g y) * (2 * π * N)^n * ‖z‖^2 : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    have he (x : Space (n+1)) : ((g (x 0) * ‖field q z x‖^2 : ℝ) : ℂ) =
        ∑ c, ∑ d, conj (z c) * z d * ((g (x 0) : ℂ) * (conj (mode (q c) x) * mode (q d) x)) := by
      rw [Complex.ofReal_mul, field_sq, mul_sum]
      refine sum_congr rfl fun c _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun d _ => by ring
    have hi (c d : ι) : IntegrableOn (fun x : Space (n+1) =>
        conj (z c) * z d * ((g (x 0) : ℂ) * (conj (mode (q c) x) * mode (q d) x)))
        (box n N s t) := by
      refine box_integrable N s t ?_
      unfold mode
      fun_prop
    simp_rw [he]
    rw [integral_finsetSum _ fun c _ => integrable_finsetSum _ fun d _ => hi c d]
    simp_rw [fun c => integral_finsetSum (μ := volume.restrict (box n N s t)) univ
      fun d (_ : d ∈ univ) => hi c d, integral_const_mul, pair_integral hN hq]
    simp only [mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
    rw [← sum_mul, EuclideanSpace.norm_sq_eq]
    push_cast
    simp_rw [Complex.conj_mul']
    ring
  exact_mod_cast hc

end TruthMines.NeumannSlicing
