module

public import TruthMines.Core.MeasureTheory.GaugeTheory.DobrushinComparison

/-!
# Causal comparison over a finite number of parallel updates

The input to comparison is a family of *couplings* of the ends of one macrostep.
A coupling can depend on both initial configurations. Its two marginals need only be
correct on the chosen observable class, so representatives may be changed by gauge
transformations before charging disagreements. A single disagreement event for an
entire cone and distinct events for successive shells are both allowed.
-/

@[expose] public section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.CausalMixing

open _root_.MeasureTheory Filter
open scoped BigOperators
open scoped Classical

variable {ι X Ω : Type*} [Fintype ι] [DecidableEq ι] [Nonempty X] [MeasurableSpace Ω]

abbrev Obs (ι X : Type*) := (ι → X) → ℝ

/-- An endpoint pairing on a common noise space. There is no requirement that the
intermediate updates themselves be coupled in chronological order. -/
structure Pairing (μ : Measure Ω) (K : Obs ι X → Obs ι X) (allowed : Obs ι X → Prop)
    (c : ι → ι → ℝ) (i : ι) (x : ι → X) (t : X) where
  left : Ω → ι → X
  right : Ω → ι → X
  charge : ι → Ω → ℝ
  cost : ∀ j, Integrable (charge j) μ
  major : ∀ j ω, (if left ω j = right ω j then (0 : ℝ) else 1) ≤ charge j ω
  budget : ∀ j, ∫ ω, charge j ω ∂μ ≤ c i j
  difference : ∀ F, allowed F →
    Integrable (fun ω => F (left ω) - F (right ω)) μ ∧
    K F (Function.update x i t) - K F x = ∫ ω, F (left ω) - F (right ω) ∂μ

variable {K : Obs ι X → Obs ι X} {allowed : Obs ι X → Prop} {c : ι → ι → ℝ}
  {μ : Measure Ω} {F G : Obs ι X} {a b : ι → ℝ} {q : ℝ}

theorem transport
    (pair : ∀ i x t, Nonempty (Pairing μ K allowed c i x t))
    (hF : allowed F) (ha : OscillationBound F a) :
    OscillationBound (K F) (fun i => ∑ j, c i j * a j) := by
  classical
  intro i x t
  let P := Classical.choice (pair i x t)
  obtain ⟨_, heq⟩ := P.difference F hF
  rw [heq]
  have hi (j : ι) := (P.cost j).mul_const (a j)
  refine (norm_integral_le_of_norm_le
    (integrable_finsetSum Finset.univ fun j _ => hi j) (.of_forall fun ω => ?_)).trans ?_
  · let V : Set ι := {j | P.left ω j ≠ P.right ω j}
    have hd : DependsOn F (↑(Finset.univ : Finset ι)) :=
      fun _ _ h => congrArg F (funext fun j => h j (Finset.mem_univ _))
    refine (ha.norm_sub_le_sum hd (V := V) (x := P.left ω) (y := P.right ω)
      (fun j hj => by simpa [V] using hj)).trans ?_
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun j _ => ?_
    have hh := mul_le_mul_of_nonneg_right (P.major j ω) (ha.nonneg j)
    by_cases h : P.left ω j = P.right ω j <;> simpa [V, h] using hh
  · rw [integral_finsetSum _ fun j _ => hi j]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right (P.budget j) (ha.nonneg j)

theorem transport_iterate
    (pair : ∀ i x t, Nonempty (Pairing μ K allowed c i x t))
    (pres : ∀ f, allowed f → allowed (K f))
    (col : ∀ j, ∑ i, c i j ≤ q) (hq : 0 ≤ q)
    (hF : allowed F) (ha : OscillationBound F a) (n : ℕ) :
    allowed (K^[n] F) ∧ ∃ d, OscillationBound (K^[n] F) d ∧
      ∑ i, d i ≤ q ^ n * ∑ i, a i := by
  induction n with
  | zero => exact ⟨hF, a, ha, by simp⟩
  | succ n ih =>
    obtain ⟨hf, d, hd, hs⟩ := ih
    rw [Function.iterate_succ_apply']
    refine ⟨pres _ hf, _, transport pair hf hd, ?_⟩
    rw [Finset.sum_comm, pow_succ', mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hs hq)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (col j) (hd.nonneg j)

variable [MeasurableSpace X] {ν : Measure (ι → X)} [IsProbabilityMeasure ν]

noncomputable def connected (ν : Measure (ι → X)) (F G : Obs ι X) : ℝ :=
  (∫ x, F x * G x ∂ν) - (∫ x, F x ∂ν) * ∫ x, G x ∂ν

omit [Nonempty X] in
private theorem centered (hf : Integrable F ν) (ha : OscillationBound F a) (x : ι → X) :
    ‖F x - ∫ y, F y ∂ν‖ ≤ ∑ i, a i := by
  have h : DependsOn F (↑(Finset.univ : Finset ι)) :=
    fun _ _ he => congrArg F (funext fun j => he j (Finset.mem_univ _))
  have ht : F x - (∫ y, F y ∂ν) = ∫ y, F x - F y ∂ν := by
    rw [integral_sub (integrable_const _) hf]; simp
  rw [ht]
  refine (norm_integral_le_of_norm_le (integrable_const (∑ i, a i))
    (.of_forall fun y => ?_)).trans (by simp)
  simpa using ha.norm_sub_le_sum h (V := Set.univ) (x := x) (y := y) (by simp)

theorem connected_le (hf : Integrable F ν) (hg : Integrable G ν)
    (hfg : Integrable (fun x => F x * G x) ν)
    (ha : OscillationBound F a) (hb : OscillationBound G b) :
    |connected ν F G| ≤ (∑ i, a i) * ∑ i, b i := by
  let u := ∫ x, F x ∂ν
  let v := ∫ x, G x ∂ν
  have he : connected ν F G = ∫ x, (F x - u) * (G x - v) ∂ν := by
    simp only [mul_sub, sub_mul]
    have h1 : Integrable (fun x => F x * G x - u * G x) ν := hfg.sub (hg.const_mul u)
    have h2 : Integrable (fun x => F x * v - u * v) ν :=
      (hf.mul_const v).sub (integrable_const (u*v))
    rw [integral_sub h1 h2, integral_sub hfg (hg.const_mul u),
      integral_sub (hf.mul_const v) (integrable_const _), integral_const_mul, integral_mul_const]
    simp [connected, u, v]
  rw [he, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (integrable_const ((∑ i, a i) * ∑ i, b i))
    (.of_forall fun x => ?_)).trans (by simp)
  rw [norm_mul]
  exact mul_le_mul (centered hf ha x) (centered hg hb x) (norm_nonneg _)
    (Finset.sum_nonneg fun i _ => ha.nonneg i)

/-- Local facts about one macrostep. Independence is only used for disjoint
backward cones, and no condition on a gap of any finite box is built in. -/
structure LocalStep (ν : Measure (ι → X)) (K : Obs ι X → Obs ι X)
    (allowed : Obs ι X → Prop) (grow : Set ι → Set ι) : Prop where
  pres : ∀ f, allowed f → allowed (K f)
  product : ∀ f g, allowed f → allowed g → allowed (f * g)
  finite : ∀ f, allowed f → Integrable f ν
  stationary : ∀ f, allowed f → (∫ x, K f x ∂ν) = ∫ x, f x ∂ν
  support : ∀ f S, allowed f → DependsOn f S → DependsOn (K f) (grow S)
  separate : ∀ f g S T, allowed f → allowed g → DependsOn f S → DependsOn g T →
    Disjoint (grow S) (grow T) → K (f * g) = K f * K g

variable {grow : Set ι → Set ι} {S T : Set ι}

omit [Fintype ι] [DecidableEq ι] [Nonempty X] [IsProbabilityMeasure ν] in
theorem LocalStep.move (step : LocalStep ν K allowed grow)
    (hF : allowed F) (hG : allowed G) (hS : DependsOn F S) (hT : DependsOn G T)
    (n : ℕ) (sep : ∀ k : ℕ, k < n → Disjoint (grow^[k+1] S) (grow^[k+1] T)) :
    connected ν F G = connected ν (K^[n] F) (K^[n] G) := by
  induction n generalizing S T F G with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply K n G]
    refine Eq.trans ?_ (ih (step.pres _ hF) (step.pres _ hG)
      (step.support _ _ hF hS) (step.support _ _ hG hT) (fun k hk => sep (k+1) (by omega)))
    have hp := step.stationary _ (step.product _ _ hF hG)
    rw [step.separate _ _ _ _ hF hG hS hT (sep 0 (by omega))] at hp
    unfold connected
    rw [step.stationary _ hF, step.stationary _ hG]
    simpa only [Pi.mul_apply] using congrArg
      (fun z => z - (∫ x, F x ∂ν) * ∫ x, G x ∂ν) hp.symm

/-- Volume-free covariance estimate. Each observable contributes a factor q^n. -/
theorem covariance (step : LocalStep ν K allowed grow)
    (pair : ∀ i x t, Nonempty (Pairing μ K allowed c i x t))
    (col : ∀ j, ∑ i, c i j ≤ q) (hq : 0 ≤ q)
    (hF : allowed F) (hG : allowed G) (hS : DependsOn F S) (hT : DependsOn G T)
    (ha : OscillationBound F a) (hb : OscillationBound G b)
    (n : ℕ) (sep : ∀ k : ℕ, k < n → Disjoint (grow^[k+1] S) (grow^[k+1] T)) :
    |connected ν F G| ≤ q ^ (2*n) * (∑ i, a i) * ∑ i, b i := by
  obtain ⟨hf, d, hd, hd'⟩ := transport_iterate pair step.pres col hq hF ha n
  obtain ⟨hg, e, he, he'⟩ := transport_iterate pair step.pres col hq hG hb n
  rw [step.move hF hG hS hT n sep]
  refine (connected_le (step.finite _ hf) (step.finite _ hg)
    (step.finite _ (step.product _ _ hf hg)) hd he).trans ?_
  have hd0 := Finset.sum_nonneg (s := Finset.univ) fun i _ => hd.nonneg i
  refine (mul_le_mul hd' he' (Finset.sum_nonneg fun i _ => he.nonneg i)
    (hd0.trans hd')).trans_eq ?_
  rw [two_mul, pow_add]
  ring

/-- Passage to any limit of connected correlations with common bounds. -/
theorem limit_bound {α : Type*} {l : Filter α} [NeBot l] {u : α → ℝ} {z A B : ℝ}
    {n : ℕ} (hu : Tendsto u l (nhds z))
    (h : ∀ᶠ i in l, |u i| ≤ q ^ (2*n) * A * B) :
    |z| ≤ q ^ (2*n) * A * B :=
  le_of_tendsto hu.abs h

/-- Log-convexity of positive transfer moments upgrades observable-dependent prefactors
to a common Rayleigh bound. D is the time stride, e.g. twice the propagation radius
plus one. Taking moments at D*n removes any rounding convention. -/
theorem transfer {m : ℕ → ℝ} {D : ℕ} {A : ℝ}
    (h0 : 0 < m 0) (hp : ∀ k, 0 ≤ m k)
    (hl : ∀ k, m (k+1) ^ 2 ≤ m k * m (k+2))
    (decay : ∀ n : ℕ, m (D*n) ≤ q ^ (2*n) * A) :
    (m 1 / m 0) ^ D ≤ q ^ 2 := by
  let r := m 1 / m 0
  have hr : 0 ≤ r := div_nonneg (hp _) h0.le
  by_contra! bad
  have hb : q^2 < r^D := bad
  have hrD : 0 < r^D := lt_of_le_of_lt (sq_nonneg _) hb
  have lower (k : ℕ) : r^k * m 0 ≤ m k := by
    by_cases hz : r = 0
    · cases k with
      | zero => simp
      | succ k => simpa [hz] using hp (k+1)
    have hpos := lt_of_le_of_ne hr (Ne.symm hz)
    have aux (j : ℕ) : 0 < m j ∧ r * m j ≤ m (j+1) := by
      induction j with
      | zero => exact ⟨h0, (div_mul_cancel₀ _ h0.ne').le⟩
      | succ j ih =>
        have hj := lt_of_lt_of_le (mul_pos hpos ih.1) ih.2
        refine ⟨hj, (mul_le_mul_iff_right₀ ih.1).mp ?_⟩
        calc
          m j * (r * m (j+1)) = r * m j * m (j+1) := by ring
          _ ≤ m (j+1)^2 := by rw [sq]; exact mul_le_mul_of_nonneg_right ih.2 hj.le
          _ ≤ _ := hl j
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_assoc]
      exact (mul_le_mul_of_nonneg_left ih hr).trans (aux k).2
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg (sq_nonneg q) hrD.le) ((div_lt_one hrD).mpr hb)).mul_const A
  have h := ge_of_tendsto ht (.of_forall fun n => show m 0 ≤ (q^2 / r^D)^n * A from by
    rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hrD n), mul_comm (m 0),
      ← pow_mul, ← pow_mul]
    exact (lower _).trans (decay n))
  exact h0.not_ge (by simpa using h)

end TruthMines.Core.MeasureTheory.GaugeTheory.CausalMixing
