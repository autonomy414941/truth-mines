module

public import Mathlib.Topology.TietzeExtension
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import TruthMines.Results.YauMinimalHypersurfaceEigenvalue.Statement.CauchyRiemann

/-!
# Inductive Spherical Riemannian Measure and Coarea Identities
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.YauMinimalHypersurfaceEigenvalue

open scoped BigOperators

lemma continuous_vecNormSq_of_coord {Sigma : Type*} [TopologicalSpace Sigma] {m : ℕ}
    {v : Sigma → Fin m → ℝ} (hv : ∀ i : Fin m, Continuous (fun p => v p i)) :
    Continuous (fun p => vecNormSq (v p)) :=
  continuous_finsetSum Finset.univ (fun i _ => (hv i).pow 2)

/-- Compact carrier type `S^d = {y : Fin (d + 1) → ℝ // vecNormSq y = 1}`. -/
abbrev UnitSphere (d : ℕ) : Type :=
  {y : Fin (d + 1) → ℝ // vecNormSq y = 1}

/-- Pointwise continuity helpers on any topological space `X` into `ℝ` avoiding Pi-algebra drift. -/
lemma pcont_const {X : Type*} [TopologicalSpace X] (c : ℝ) :
    Continuous (fun _ : X => c) := continuous_const

lemma pcont_add {X : Type*} [TopologicalSpace X] {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => f x + g x) := hf.add hg

lemma pcont_sub {X : Type*} [TopologicalSpace X] {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => f x - g x) := hf.sub hg

lemma pcont_mul {X : Type*} [TopologicalSpace X] {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => f x * g x) := hf.mul hg

lemma pcont_const_mul {X : Type*} [TopologicalSpace X] (c : ℝ) {f : X → ℝ}
    (hf : Continuous f) :
    Continuous (fun x => c * f x) := continuous_const.mul hf

lemma pcont_sq {X : Type*} [TopologicalSpace X] {f : X → ℝ}
    (hf : Continuous f) :
    Continuous (fun x => (f x) ^ 2) := hf.pow 2

/-- Evaluating any `SurfaceIntegralFunctional` on a constant function `c`. -/
lemma SurfaceIntegralFunctional.eval_const {Sigma : Type*} [TopologicalSpace Sigma]
    [CompactSpace Sigma]
    (I : SurfaceIntegralFunctional Sigma) (c : ℝ)
    (hc : Continuous (fun _ : Sigma => c)) :
    I.eval (fun _ => c) hc = c * I.eval (fun _ => (1 : ℝ)) (pcont_const 1) := by
  rw [I.eval_congr hc (pcont_const_mul c (pcont_const 1)) (fun _ => (mul_one c).symm)]
  exact I.map_const_mul c (fun _ => 1) (pcont_const 1) (hcf := pcont_const_mul c (pcont_const 1))

lemma isCompact_unitSphereSet (d : ℕ) :
    IsCompact {y : Fin (d + 1) → ℝ | vecNormSq y = 1} := by
  let cube : Set (Fin (d + 1) → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (-1 : ℝ) 1)
  have hcube : IsCompact cube := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hnorm_cont : Continuous (fun y : Fin (d + 1) → ℝ => vecNormSq y) :=
    continuous_finsetSum Finset.univ (fun i _ => (continuous_apply i).pow 2)
  have hclosed : IsClosed {y : Fin (d + 1) → ℝ | vecNormSq y = 1} :=
    isClosed_eq hnorm_cont continuous_const
  refine hcube.of_isClosed_subset hclosed (fun y hy i _ => ?_)
  have hyEq : vecNormSq y = 1 := hy
  have hyi_sq : (y i) ^ 2 ≤ 1 := by
    have hle : (y i) ^ 2 ≤ vecNormSq y :=
      Finset.single_le_sum (fun j _ => sq_nonneg (y j)) (Finset.mem_univ i)
    linarith [hyEq]
  have habs : |y i| ≤ 1 := by
    have h1 : |y i| ^ 2 ≤ (1 : ℝ) ^ 2 := by simpa [sq_abs] using hyi_sq
    nlinarith [abs_nonneg (y i)]
  exact abs_le.mp habs

instance UnitSphere.instCompactSpace (d : ℕ) : CompactSpace (UnitSphere d) :=
  isCompact_iff_compactSpace.mp (isCompact_unitSphereSet d)


lemma continuous_unitSphere_val (d : ℕ) :
    Continuous (fun p : UnitSphere d => p.1) :=
  continuous_subtype_val

lemma continuous_unitSphere_coord (d : ℕ) (i : Fin (d + 1)) :
    Continuous (fun p : UnitSphere d => p.1 i) :=
  (continuous_apply i).comp (continuous_unitSphere_val d)

/-- North pole `(1, 0, ..., 0)` on `UnitSphere d`. -/
def unitSphereNorthPole (d : ℕ) : UnitSphere d :=
  ⟨Fin.cons 1 (fun _ : Fin d => (0 : ℝ)), by
    unfold vecNormSq
    simp [Fin.sum_univ_succ]⟩

/-- Circle parametrization `θ ↦ (cos θ, sin θ)` of `UnitSphere 1` (`S^1 ⊂ ℝ^2`). -/
noncomputable def circleParam (θ : ℝ) : UnitSphere 1 :=
  ⟨Fin.cons (Real.cos θ) (fun _ : Fin 1 => Real.sin θ), by
    unfold vecNormSq
    rw [Fin.sum_univ_two]
    simp only [Fin.cons_zero, Fin.cons_one]
    exact Real.cos_sq_add_sin_sq θ⟩

lemma continuous_circleParam : Continuous circleParam := by
  refine Continuous.subtype_mk (continuous_pi (fun i => ?_)) _
  refine Fin.cases ?_ (fun _ => ?_) i
  · simpa using Real.continuous_cos
  · simpa using Real.continuous_sin

/-- Warped spherical suspension `(φ, ω) ↦ (cos φ, sin φ • ω)` from `ℝ × UnitSphere (n + 1)` into
`UnitSphere (n + 2)` (`S^{n+2} ⊂ ℝ^{n+3}`). -/
noncomputable def sphereSusp (n : ℕ) (φ : ℝ) (ω : UnitSphere (n + 1)) : UnitSphere (n + 2) :=
  ⟨Fin.cons (Real.cos φ) (fun j : Fin (n + 2) => Real.sin φ * ω.1 j), by
    unfold vecNormSq
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    have hpull :
        (∑ j : Fin (n + 2), (Real.sin φ * ω.1 j) ^ 2) =
          (Real.sin φ) ^ 2 * vecNormSq ω.1 := by
      unfold vecNormSq
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    rw [hpull, ω.2, mul_one]
    exact Real.cos_sq_add_sin_sq φ⟩

lemma continuous_sphereSusp (n : ℕ) :
    Continuous (fun q : ℝ × UnitSphere (n + 1) => sphereSusp n q.1 q.2) := by
  refine Continuous.subtype_mk (continuous_pi (fun i => ?_)) _
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.cons_zero]
    exact Real.continuous_cos.comp continuous_fst
  · simp only [Fin.cons_succ]
    exact (Real.continuous_sin.comp continuous_fst).mul
      ((continuous_unitSphere_coord (n + 1) j).comp continuous_snd)

lemma continuous_sphereSusp_slice (n : ℕ) {g : UnitSphere (n + 2) → ℝ} (hg : Continuous g)
    (φ : ℝ) : Continuous (fun ω : UnitSphere (n + 1) => g (sphereSusp n φ ω)) :=
  (hg.comp (continuous_sphereSusp n)).comp (continuous_const.prodMk continuous_id)

lemma continuous_sphereSusp_integral (n : ℕ)
    (I : SurfaceIntegralFunctional (UnitSphere (n + 1)))
    {g : UnitSphere (n + 2) → ℝ} (hg : Continuous g) :
    Continuous (fun φ : ℝ =>
      I.eval (fun ω => g (sphereSusp n φ ω)) (continuous_sphereSusp_slice n hg φ)) :=
  I.continuous_param (F := fun q : ℝ × UnitSphere (n + 1) => g (sphereSusp n q.1 q.2))
    (hg.comp (continuous_sphereSusp n))

/-- Base `S^1` Riemannian arc-length functional `∫_0^{2 π} f(cos θ, sin θ) dθ`. -/
noncomputable def sphereCircleIntegral : SurfaceIntegralFunctional (UnitSphere 1) where
  int := fun f => cInt 0 (2 * Real.pi) (fun θ => f.1 (circleParam θ))
  map_add_sub := fun f g => by
    have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    exact cInt_add h2pi
      (f.2.comp continuous_circleParam).continuousOn
      (g.2.comp continuous_circleParam).continuousOn
  map_const_mul_sub := fun c f => by
    have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    exact cInt_const_mul h2pi c (f.2.comp continuous_circleParam).continuousOn
  nonneg_of_pointwise_sub := fun f hf => by
    have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    exact cInt_nonneg h2pi (f.2.comp continuous_circleParam).continuousOn
      (fun θ _ => hf (circleParam θ))

@[simp] lemma sphereCircleIntegral_eval (g : UnitSphere 1 → ℝ) (hg : Continuous g) :
    sphereCircleIntegral.eval g hg = cInt 0 (2 * Real.pi) (fun θ => g (circleParam θ)) := rfl

/-- Non-recursive warped-suspension step combinator turning any surface-integral functional `I` on
`S^{n+1}` into `(sin φ)^{n+1} dφ ⊗ I` on `S^{n+2}`. -/
noncomputable def sphereSuspIntegralStep (n : ℕ)
    (I : SurfaceIntegralFunctional (UnitSphere (n + 1))) :
    SurfaceIntegralFunctional (UnitSphere (n + 2)) where
  int := fun f =>
    cInt 0 Real.pi (fun φ =>
      (Real.sin φ) ^ (n + 1) *
        I.eval (fun ω => f.1 (sphereSusp n φ ω)) (continuous_sphereSusp_slice n f.2 φ))
  map_add_sub := fun f g => by
    have hpi : (0 : ℝ) ≤ Real.pi := le_of_lt Real.pi_pos
    have hfI := continuous_sphereSusp_integral n I f.2
    have hgI := continuous_sphereSusp_integral n I g.2
    have hsc : ContinuousOn (fun φ : ℝ => (Real.sin φ) ^ (n + 1)) (Set.Icc 0 Real.pi) :=
      contOn_pt_pow Real.continuous_sin.continuousOn (n + 1)
    have hcongr :
        cInt 0 Real.pi (fun φ =>
          (Real.sin φ) ^ (n + 1) *
            I.eval (fun ω => f.1 (sphereSusp n φ ω) + g.1 (sphereSusp n φ ω))
              (continuous_sphereSusp_slice n (f.2.add g.2) φ)) =
        cInt 0 Real.pi (fun φ =>
          (Real.sin φ) ^ (n + 1) *
            I.eval (fun ω => f.1 (sphereSusp n φ ω)) (continuous_sphereSusp_slice n f.2 φ) +
          (Real.sin φ) ^ (n + 1) *
            I.eval (fun ω => g.1 (sphereSusp n φ ω)) (continuous_sphereSusp_slice n g.2 φ)) := by
      refine cInt_congr hpi (fun φ _ => ?_)
      have hcf := continuous_sphereSusp_slice n f.2 φ
      have hcg := continuous_sphereSusp_slice n g.2 φ
      rw [I.eval_congr _ (pcont_add hcf hcg) (fun _ => rfl),
        I.map_add _ _ hcf hcg (hab := pcont_add hcf hcg), mul_add]
    rw [hcongr]
    exact cInt_add hpi (contOn_pt_mul hsc hfI.continuousOn) (contOn_pt_mul hsc hgI.continuousOn)
  map_const_mul_sub := fun c f => by
    have hpi : (0 : ℝ) ≤ Real.pi := le_of_lt Real.pi_pos
    have hfI := continuous_sphereSusp_integral n I f.2
    have hsc : ContinuousOn (fun φ : ℝ => (Real.sin φ) ^ (n + 1)) (Set.Icc 0 Real.pi) :=
      contOn_pt_pow Real.continuous_sin.continuousOn (n + 1)
    have hcongr :
        cInt 0 Real.pi (fun φ =>
          (Real.sin φ) ^ (n + 1) *
            I.eval (fun ω => c * f.1 (sphereSusp n φ ω))
              (continuous_sphereSusp_slice n (continuous_const.mul f.2) φ)) =
        cInt 0 Real.pi (fun φ =>
          c * ((Real.sin φ) ^ (n + 1) *
            I.eval (fun ω => f.1 (sphereSusp n φ ω))
              (continuous_sphereSusp_slice n f.2 φ))) := by
      refine cInt_congr hpi (fun φ _ => ?_)
      have hcf := continuous_sphereSusp_slice n f.2 φ
      rw [I.eval_congr _ (pcont_const_mul c hcf) (fun _ => rfl),
        I.map_const_mul c _ hcf (hcf := pcont_const_mul c hcf)]; ring
    rw [hcongr]
    exact cInt_const_mul hpi c (contOn_pt_mul hsc hfI.continuousOn)
  nonneg_of_pointwise_sub := fun f hf => by
    have hpi : (0 : ℝ) ≤ Real.pi := le_of_lt Real.pi_pos
    have hfI := continuous_sphereSusp_integral n I f.2
    have hsc : ContinuousOn (fun φ : ℝ => (Real.sin φ) ^ (n + 1)) (Set.Icc 0 Real.pi) :=
      contOn_pt_pow Real.continuous_sin.continuousOn (n + 1)
    refine cInt_nonneg hpi (contOn_pt_mul hsc hfI.continuousOn) (fun φ hφ => ?_)
    refine mul_nonneg (pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hφ.1 hφ.2) _) ?_
    exact I.nonneg_of_pointwise _ _ (fun ω => hf (sphereSusp n φ ω))

@[simp] lemma sphereSuspIntegralStep_eval (n : ℕ)
    (I : SurfaceIntegralFunctional (UnitSphere (n + 1)))
    (g : UnitSphere (n + 2) → ℝ) (hg : Continuous g) :
    (sphereSuspIntegralStep n I).eval g hg =
      cInt 0 Real.pi (fun φ =>
        (Real.sin φ) ^ (n + 1) *
          I.eval (fun ω => g (sphereSusp n φ ω)) (continuous_sphereSusp_slice n hg φ)) := rfl

/-- Inductive construction of the true Riemannian surface-integral functional on `S^{n+1}` (`n : ℕ`):
- `n = 0` (`S^1`): `∫_0^{2 π} f(cos θ, sin θ) dθ`,
- `n + 1` (`S^{n+2}`): `∫_0^π (sin φ)^{n + 1} (∫_{S^{n+1}} f(cos φ, sin φ • ω) dω) dφ`. -/
noncomputable def sphereRiemannianIntegral :
    ∀ n : ℕ, SurfaceIntegralFunctional (UnitSphere (n + 1))
  | 0 => sphereCircleIntegral
  | n + 1 => sphereSuspIntegralStep n (sphereRiemannianIntegral n)

/-- Surjectivity of `circleParam : [0, 2 π] → UnitSphere 1`. -/
lemma exists_circleParam_eq (p₀ : UnitSphere 1) :
    ∃ θ₀ ∈ Set.Icc 0 (2 * Real.pi), circleParam θ₀ = p₀ := by
  have hnorm : (p₀.1 0) ^ 2 + (p₀.1 1) ^ 2 = 1 := by
    have := p₀.2; unfold vecNormSq at this
    rwa [Fin.sum_univ_two] at this
  have hx0_le : -1 ≤ p₀.1 0 ∧ p₀.1 0 ≤ 1 := by
    have hsq : (p₀.1 0) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (p₀.1 1)]
    have habs : |p₀.1 0| ≤ 1 := by
      have : |p₀.1 0| ^ 2 ≤ (1 : ℝ) ^ 2 := by simpa [sq_abs] using hsq
      nlinarith [abs_nonneg (p₀.1 0)]
    exact abs_le.mp habs
  let α : ℝ := Real.arccos (p₀.1 0)
  have hα_mem : α ∈ Set.Icc 0 Real.pi :=
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  have hcos_α : Real.cos α = p₀.1 0 := Real.cos_arccos hx0_le.1 hx0_le.2
  have hsin_α : Real.sin α = |p₀.1 1| := by
    rw [Real.sin_arccos]
    have : 1 - (p₀.1 0) ^ 2 = (p₀.1 1) ^ 2 := by linarith
    rw [this, Real.sqrt_sq_eq_abs]
  rcases le_or_gt 0 (p₀.1 1) with hy_nn | hy_neg
  · refine ⟨α, ⟨hα_mem.1, by linarith [hα_mem.2, Real.pi_pos]⟩, ?_⟩
    apply Subtype.ext; funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [circleParam, hcos_α]
    · rw [Subsingleton.elim j 0]
      change Real.sin α = p₀.1 1
      rw [hsin_α, abs_of_nonneg hy_nn]
  · refine ⟨2 * Real.pi - α, ⟨by linarith [hα_mem.2, Real.pi_pos], by linarith [hα_mem.1]⟩, ?_⟩
    apply Subtype.ext; funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [circleParam, Fin.cons_zero]
      have hc : Real.cos (2 * Real.pi - α) = Real.cos α := by
        have : 2 * Real.pi - α = -α + 2 * Real.pi := by ring
        rw [this, Real.cos_add_two_pi, Real.cos_neg]
      rw [hc, hcos_α]
    · rw [Subsingleton.elim j 0]
      change Real.sin (2 * Real.pi - α) = p₀.1 1
      have hs : Real.sin (2 * Real.pi - α) = -Real.sin α := by
        have : 2 * Real.pi - α = -α + 2 * Real.pi := by ring
        rw [this, Real.sin_add_two_pi, Real.sin_neg]
      rw [hs, hsin_α, abs_of_neg hy_neg]; ring

private lemma sphereSuspIntegralStep_pos_of_pos_at (n : ℕ)
    (I : SurfaceIntegralFunctional (UnitSphere (n + 1)))
    (hIH : ∀ {h : UnitSphere (n + 1) → ℝ} (hh : Continuous h),
      (∀ ω : UnitSphere (n + 1), 0 ≤ h ω) →
      (∃ ω₀ : UnitSphere (n + 1), 0 < h ω₀) →
      0 < I.eval h hh)
    {g : UnitSphere (n + 2) → ℝ} (hg : Continuous g)
    (hnn : ∀ p : UnitSphere (n + 2), 0 ≤ g p)
    (hex : ∃ p₀ : UnitSphere (n + 2), 0 < g p₀) :
    0 < (sphereSuspIntegralStep n I).eval g hg := by
  obtain ⟨p₀, hp₀⟩ := hex
  obtain ⟨p₁, hp₁_pos, hp₁_lt1⟩ :
      ∃ p₁ : UnitSphere (n + 2), 0 < g p₁ ∧ |p₁.1 0| < 1 := by
    have h0_sq_le : (p₀.1 0) ^ 2 ≤ 1 := by
      have hle : (p₀.1 0) ^ 2 ≤ vecNormSq p₀.1 :=
        Finset.single_le_sum (fun i _ => sq_nonneg (p₀.1 i)) (Finset.mem_univ 0)
      linarith [p₀.2]
    have h0_abs_le : |p₀.1 0| ≤ 1 := by
      have : |p₀.1 0| ^ 2 ≤ (1 : ℝ) ^ 2 := by simpa [sq_abs] using h0_sq_le
      nlinarith [abs_nonneg (p₀.1 0)]
    rcases lt_or_eq_of_le h0_abs_le with hlt | heq_pole
    · exact ⟨p₀, hp₀, hlt⟩
    · have hsq1 : (p₀.1 0) ^ 2 = 1 := by
        have : |p₀.1 0| ^ 2 = 1 := by rw [heq_pole]; norm_num
        rwa [sq_abs] at this
      have hrest_zero : ∀ j : Fin (n + 2), p₀.1 j.succ = 0 := by
        intro j
        have hsum : (p₀.1 0) ^ 2 + ∑ k : Fin (n + 2), (p₀.1 k.succ) ^ 2 = 1 := by
          have := p₀.2; unfold vecNormSq at this
          rwa [Fin.sum_univ_succ] at this
        have hrest0 : (∑ k : Fin (n + 2), (p₀.1 k.succ) ^ 2) = 0 := by linarith
        have hj_le : (p₀.1 j.succ) ^ 2 ≤ ∑ k : Fin (n + 2), (p₀.1 k.succ) ^ 2 :=
          Finset.single_le_sum (f := fun k : Fin (n + 2) => (p₀.1 k.succ) ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
        nlinarith [sq_nonneg (p₀.1 j.succ)]
      let ω_eq : UnitSphere (n + 1) := unitSphereNorthPole (n + 1)
      let rotCurve : ℝ → UnitSphere (n + 2) := fun δ =>
        ⟨Fin.cons (Real.cos δ * p₀.1 0) (fun j => Real.sin δ * ω_eq.1 j), by
          unfold vecNormSq
          rw [Fin.sum_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ]
          have hpull :
              (∑ j : Fin (n + 2), (Real.sin δ * ω_eq.1 j) ^ 2) =
                (Real.sin δ) ^ 2 * vecNormSq ω_eq.1 := by
            unfold vecNormSq; rw [Finset.mul_sum]
            exact Finset.sum_congr rfl (fun _ _ => by ring)
          rw [hpull, ω_eq.2, mul_one]
          have : (Real.cos δ * p₀.1 0) ^ 2 = (Real.cos δ) ^ 2 * (p₀.1 0) ^ 2 := by ring
          rw [this, hsq1, mul_one]
          exact Real.cos_sq_add_sin_sq δ⟩
      have hrot0 : rotCurve 0 = p₀ := by
        apply Subtype.ext; funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp [rotCurve]
        · simp [rotCurve, hrest_zero j]
      have hrot_cont : Continuous (fun δ : ℝ => g (rotCurve δ)) := by
        refine hg.comp (Continuous.subtype_mk (continuous_pi (fun i => ?_)) _)
        refine Fin.cases ?_ (fun j => ?_) i
        · simp only [Fin.cons_zero]
          exact Real.continuous_cos.mul continuous_const
        · simp only [Fin.cons_succ]
          exact Real.continuous_sin.mul continuous_const
      have hc0 := hrot_cont.continuousAt (x := (0 : ℝ))
      rw [Metric.continuousAt_iff] at hc0
      obtain ⟨η, hη_pos, hη⟩ := hc0 (g p₀ / 2) (half_pos hp₀)
      set δ₀ : ℝ := min (η / 2) (Real.pi / 4)
      have hδ₀_pos : 0 < δ₀ := lt_min (half_pos hη_pos) (by positivity [Real.pi_pos])
      have hδ₀_lt_η : dist δ₀ 0 < η := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hδ₀_pos]
        exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hη_pos)
      have hgp : 0 < g (rotCurve δ₀) := by
        have hd := hη hδ₀_lt_η
        rw [hrot0, Real.dist_eq] at hd
        linarith [(abs_lt.mp hd).1]
      refine ⟨rotCurve δ₀, hgp, ?_⟩
      change |Real.cos δ₀ * p₀.1 0| < 1
      rw [abs_mul, heq_pole, mul_one]
      have hδ₀_le : δ₀ ≤ Real.pi / 4 := min_le_right _ _
      have hsin_pos : 0 < Real.sin δ₀ :=
        Real.sin_pos_of_pos_of_lt_pi hδ₀_pos (by linarith [Real.pi_pos])
      have hcos_sq_lt : (Real.cos δ₀) ^ 2 < 1 := by
        have := Real.sin_sq_add_cos_sq δ₀
        nlinarith [sq_pos_of_pos hsin_pos]
      have hcos_pos : 0 < Real.cos δ₀ :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      rw [abs_of_pos hcos_pos]
      nlinarith
  have hp₁_bounds : -1 < p₁.1 0 ∧ p₁.1 0 < 1 := abs_lt.mp hp₁_lt1
  let φ₀ : ℝ := Real.arccos (p₁.1 0)
  have hcos_φ₀ : Real.cos φ₀ = p₁.1 0 :=
    Real.cos_arccos (le_of_lt hp₁_bounds.1) (le_of_lt hp₁_bounds.2)
  have hsin_φ₀_pos : 0 < Real.sin φ₀ := by
    rw [Real.sin_arccos]
    exact Real.sqrt_pos.mpr (by nlinarith [hp₁_bounds.1, hp₁_bounds.2])
  have hsin_φ₀_sq : (Real.sin φ₀) ^ 2 = 1 - (p₁.1 0) ^ 2 := by
    rw [Real.sin_arccos]
    exact Real.sq_sqrt (by nlinarith [hp₁_bounds.1, hp₁_bounds.2])
  let ω₀ : UnitSphere (n + 1) :=
    ⟨fun j => p₁.1 j.succ / Real.sin φ₀, by
      unfold vecNormSq
      have hsum_p₁ : (p₁.1 0) ^ 2 + ∑ j : Fin (n + 2), (p₁.1 j.succ) ^ 2 = 1 := by
        have := p₁.2; unfold vecNormSq at this
        rwa [Fin.sum_univ_succ] at this
      simp_rw [div_pow, div_eq_mul_inv, ← Finset.sum_mul, hsin_φ₀_sq]
      have h1 : (∑ j : Fin (n + 2), (p₁.1 j.succ) ^ 2) = 1 - (p₁.1 0) ^ 2 := by linarith
      rw [h1, mul_inv_cancel₀ (by nlinarith [sq_pos_of_pos hsin_φ₀_pos])]⟩
  have hsusp_eq : sphereSusp n φ₀ ω₀ = p₁ := by
    apply Subtype.ext; funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [sphereSusp, hcos_φ₀]
    · simp only [sphereSusp, Fin.cons_succ, ω₀]
      exact mul_div_cancel₀ _ (ne_of_gt hsin_φ₀_pos)
  have hφ₀_mem : φ₀ ∈ Set.Icc 0 Real.pi :=
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  have hfI := continuous_sphereSusp_integral n I hg
  have hslice_pos :
      0 < I.eval (fun ω => g (sphereSusp n φ₀ ω)) (continuous_sphereSusp_slice n hg φ₀) :=
    hIH _ (fun ω => hnn (sphereSusp n φ₀ ω)) ⟨ω₀, by rwa [hsusp_eq]⟩
  rw [sphereSuspIntegralStep_eval]
  refine cInt_pos_of_pos_at Real.pi_pos
    (contOn_pt_mul (contOn_pt_pow Real.continuous_sin.continuousOn (n + 1)) hfI.continuousOn)
    (fun φ hφ => mul_nonneg (pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hφ.1 hφ.2) _)
      (I.nonneg_of_pointwise _ _ (fun ω => hnn (sphereSusp n φ ω))))
    hφ₀_mem
    (mul_pos (pow_pos hsin_φ₀_pos _) hslice_pos)

/-- **Faithfulness of `sphereRiemannianIntegral n` on `UnitSphere (n + 1)` (`∀ n : ℕ`)**:
Every nonnegative continuous function `g : UnitSphere (n + 1) → ℝ` that is strictly positive at
some point `p₀ : UnitSphere (n + 1)` has strictly positive spherical integral. -/
theorem sphereRiemannianIntegral_pos_of_pos_at :
    ∀ (n : ℕ) {g : UnitSphere (n + 1) → ℝ} (hg : Continuous g),
      (∀ p : UnitSphere (n + 1), 0 ≤ g p) →
      (∃ p₀ : UnitSphere (n + 1), 0 < g p₀) →
      0 < (sphereRiemannianIntegral n).eval g hg
  | 0, g, hg, hnn, ⟨p₀, hp₀⟩ => by
      obtain ⟨θ₀, hθ₀_mem, hθ₀_eq⟩ := exists_circleParam_eq p₀
      change 0 < cInt 0 (2 * Real.pi) (fun θ => g (circleParam θ))
      refine cInt_pos_of_pos_at (by positivity [Real.pi_pos])
        (hg.comp continuous_circleParam).continuousOn
        (fun θ _ => hnn (circleParam θ)) hθ₀_mem ?_
      rwa [hθ₀_eq]
  | n + 1, g, hg, hnn, hex =>
      sphereSuspIntegralStep_pos_of_pos_at n (sphereRiemannianIntegral n)
        (fun hh h1 h2 => sphereRiemannianIntegral_pos_of_pos_at n hh h1 h2)
        hg hnn hex

lemma sphereRiemannianIntegral_vol_pos (n : ℕ) :
    0 < (sphereRiemannianIntegral n).eval (fun _ => (1 : ℝ)) (pcont_const 1) :=
  sphereRiemannianIntegral_pos_of_pos_at n (pcont_const 1)
    (fun _ => zero_le_one) ⟨unitSphereNorthPole (n + 1), zero_lt_one⟩

def sphereProj {k : ℕ} (y : Fin k → ℝ) (i j : Fin k) : ℝ :=
  (if i = j then 1 else 0) - y i * y j

/-- Spherical tangential divergence `∑_{i, j} ∂_j W_i(y) (I - y yᵀ)_{j i}`. -/
def sphereDiv {k : ℕ} (DW : (Fin k → ℝ) → Fin k → Fin k → ℝ) (y : Fin k → ℝ) : ℝ :=
  ∑ i : Fin k, ∑ j : Fin k, DW y i j * sphereProj y j i

lemma continuous_sphereProj_entry (d : ℕ) (a b : Fin (d + 1)) :
    Continuous (fun ω : UnitSphere d => sphereProj ω.1 a b) := by
  unfold sphereProj
  exact pcont_sub (pcont_const (if a = b then (1 : ℝ) else 0))
    (pcont_mul (continuous_unitSphere_coord d a) (continuous_unitSphere_coord d b))

lemma continuous_sphereDiv {n : ℕ}
    {U : Set (Fin (n + 2) → ℝ)}
    (hsub : ∀ p : UnitSphere (n + 1), p.1 ∈ U)
    {W : (Fin (n + 2) → ℝ) → Fin (n + 2) → ℝ}
    {DW : (Fin (n + 2) → ℝ) → Fin (n + 2) → Fin (n + 2) → ℝ}
    (hDW : ∀ i : Fin (n + 2), HasContPartialsOn U (fun y => W y i) (fun y j => DW y i j)) :
    Continuous (fun p : UnitSphere (n + 1) => sphereDiv DW p.1) := by
  unfold sphereDiv
  refine continuous_finsetSum Finset.univ (fun i _ =>
    continuous_finsetSum Finset.univ (fun j _ => ?_))
  have h1 : Continuous (fun p : UnitSphere (n + 1) => DW p.1 i j) :=
    ((hDW i).grad_contOn j).comp_continuous (continuous_unitSphere_val (n + 1)) hsub
  exact pcont_mul h1 (continuous_sphereProj_entry (n + 1) j i)

/-- Base `S^1` tangential Stokes theorem. -/
private lemma sphereCircleIntegral_stokes
    {U : Set (Fin 2 → ℝ)} (hU : IsOpen U)
    (hsub : ∀ p : UnitSphere 1, p.1 ∈ U)
    {W : (Fin 2 → ℝ) → Fin 2 → ℝ}
    {DW : (Fin 2 → ℝ) → Fin 2 → Fin 2 → ℝ}
    (hDW : ∀ i : Fin 2, HasContPartialsOn U (fun y => W y i) (fun y j => DW y i j))
    (hTan : ∀ p : UnitSphere 1, (∑ i : Fin 2, W p.1 i * p.1 i) = 0) :
    sphereCircleIntegral.eval (fun p => sphereDiv DW p.1)
      (continuous_sphereDiv (n := 0) hsub hDW) = 0 := by
  let F : ℝ → ℝ := fun θ =>
    W (circleParam θ).1 0 * (-Real.sin θ) + W (circleParam θ).1 1 * Real.cos θ
  let f : ℝ → ℝ := fun θ => sphereDiv DW (circleParam θ).1
  have hγ_d : ∀ θ : ℝ, ∀ k : Fin 2,
      HasDerivAt (fun s => (circleParam s).1 k)
        ((Fin.cons (-Real.sin θ) (fun _ : Fin 1 => Real.cos θ) : Fin 2 → ℝ) k) θ := by
    intro θ k
    refine Fin.cases ?_ (fun j => ?_) k
    · simpa [circleParam] using Real.hasDerivAt_cos θ
    · rw [Subsingleton.elim j 0]
      simpa [circleParam] using Real.hasDerivAt_sin θ
  have hF_deriv : ∀ θ ∈ Set.Icc 0 (2 * Real.pi), HasDerivAt F (f θ) θ := by
    intro θ _
    have hd0 := (hDW 0).hasDerivAt_curve hU (hsub (circleParam θ)) (hγ_d θ)
    have hd1 := (hDW 1).hasDerivAt_curve hU (hsub (circleParam θ)) (hγ_d θ)
    have h1 := hasDerivAt_pt_mul hd0 (Real.hasDerivAt_sin θ).neg
    have h2 := hasDerivAt_pt_mul hd1 (Real.hasDerivAt_cos θ)
    refine (h1.add h2).congr_deriv ?_
    have htan_θ := hTan (circleParam θ)
    set y : Fin 2 → ℝ := (circleParam θ).1
    have hy0 : y 0 = Real.cos θ := rfl
    have hy1 : y 1 = Real.sin θ := rfl
    have hcs := Real.cos_sq_add_sin_sq θ
    change ((∑ j : Fin 2, DW y 0 j *
        (Fin.cons (-Real.sin θ) (fun _ : Fin 1 => Real.cos θ) : Fin 2 → ℝ) j) * (-Real.sin θ) +
      W y 0 * (-Real.cos θ)) +
      ((∑ j : Fin 2, DW y 1 j *
        (Fin.cons (-Real.sin θ) (fun _ : Fin 1 => Real.cos θ) : Fin 2 → ℝ) j) * Real.cos θ +
      W y 1 * (-Real.sin θ)) = sphereDiv DW y
    change (∑ i : Fin 2, W y i * y i) = 0 at htan_θ
    unfold sphereDiv sphereProj
    simp only [Fin.sum_univ_two, Fin.cons_zero, Fin.cons_one, hy0, hy1, Fin.isValue,
      ↓reduceIte, zero_ne_one, one_ne_zero] at htan_θ ⊢
    linear_combination -htan_θ + (DW y 0 0 + DW y 1 1) * hcs
  have hf_cont : ContinuousOn f (Set.Icc 0 (2 * Real.pi)) :=
    ((continuous_sphereDiv (n := 0) hsub hDW).comp continuous_circleParam).continuousOn
  have hper_γ : circleParam (2 * Real.pi) = circleParam 0 := by
    apply Subtype.ext; funext i
    refine Fin.cases ?_ (fun _ => ?_) i <;> simp [circleParam]
  have hF_per : F (2 * Real.pi) = F 0 := by
    dsimp [F]; rw [hper_γ]; simp
  rw [sphereCircleIntegral_eval]
  change cInt 0 (2 * Real.pi) f = 0
  rw [cInt_deriv_eq_sub (by positivity [Real.pi_pos]) hf_cont hF_deriv, hF_per, sub_self]

/-- Opaque-`I` suspension step for spherical tangential Stokes (avoids unfolding recursion). -/
private lemma sphereStokes_susp_step (n : ℕ)
    (I : SurfaceIntegralFunctional (UnitSphere (n + 1)))
    (hIH :
      ∀ {Uφ : Set (Fin (n + 2) → ℝ)} (_ : IsOpen Uφ)
        (hsubφ : ∀ ω : UnitSphere (n + 1), ω.1 ∈ Uφ)
        {V : (Fin (n + 2) → ℝ) → Fin (n + 2) → ℝ}
        {DV : (Fin (n + 2) → ℝ) → Fin (n + 2) → Fin (n + 2) → ℝ}
        (_ : ∀ a : Fin (n + 2), ContinuousOn (fun z => V z a) Uφ)
        (hDV : ∀ a : Fin (n + 2), HasContPartialsOn Uφ (fun z => V z a) (fun z j => DV z a j))
        (_ : ∀ ω : UnitSphere (n + 1), (∑ a : Fin (n + 2), V ω.1 a * ω.1 a) = 0),
        I.eval (fun ω => sphereDiv DV ω.1) (continuous_sphereDiv hsubφ hDV) = 0)
    {U : Set (Fin (n + 3) → ℝ)} (hU : IsOpen U)
    (hsub : ∀ p : UnitSphere (n + 2), p.1 ∈ U)
    {W : (Fin (n + 3) → ℝ) → Fin (n + 3) → ℝ}
    {DW : (Fin (n + 3) → ℝ) → Fin (n + 3) → Fin (n + 3) → ℝ}
    (hW_cont : ∀ i : Fin (n + 3), ContinuousOn (fun y => W y i) U)
    (hDW : ∀ i : Fin (n + 3), HasContPartialsOn U (fun y => W y i) (fun y j => DW y i j))
    (hTan : ∀ p : UnitSphere (n + 2), (∑ i : Fin (n + 3), W p.1 i * p.1 i) = 0) :
    (sphereSuspIntegralStep n I).eval (fun p => sphereDiv DW p.1)
      (continuous_sphereDiv (n := n + 1) hsub hDW) = 0 := by
  have hpi : (0 : ℝ) ≤ Real.pi := le_of_lt Real.pi_pos
  let Frad : ℝ × UnitSphere (n + 1) → ℝ := fun q =>
    -Real.sin q.1 * W (sphereSusp n q.1 q.2).1 0 +
      Real.cos q.1 * ∑ a : Fin (n + 2), W (sphereSusp n q.1 q.2).1 a.succ * q.2.1 a
  have hW_susp_cont : ∀ i : Fin (n + 3),
      Continuous (fun q : ℝ × UnitSphere (n + 1) => W (sphereSusp n q.1 q.2).1 i) :=
    fun i => (hW_cont i).comp_continuous
      ((continuous_unitSphere_val (n + 2)).comp (continuous_sphereSusp n))
      (fun q => hsub (sphereSusp n q.1 q.2))
  have hDW_susp_cont : ∀ i j : Fin (n + 3),
      Continuous (fun q : ℝ × UnitSphere (n + 1) => DW (sphereSusp n q.1 q.2).1 i j) :=
    fun i j => ((hDW i).grad_contOn j).comp_continuous
      ((continuous_unitSphere_val (n + 2)).comp (continuous_sphereSusp n))
      (fun q => hsub (sphereSusp n q.1 q.2))
  have hFrad_cont : Continuous Frad := by
    dsimp [Frad]
    exact pcont_add
      (pcont_mul (Real.continuous_sin.comp continuous_fst).neg (hW_susp_cont 0))
      (pcont_mul (Real.continuous_cos.comp continuous_fst)
        (continuous_finsetSum Finset.univ (fun a _ =>
          pcont_mul (hW_susp_cont a.succ)
            ((continuous_unitSphere_coord (n + 1) a).comp continuous_snd))))
  let Fslice : ℝ × UnitSphere (n + 1) → ℝ := fun q =>
    (Real.sin q.1) ^ (n + 1) * Frad q
  have hFslice_cont : Continuous Fslice :=
    pcont_mul ((Real.continuous_sin.pow (n + 1)).comp continuous_fst) hFrad_cont
  let dPsi : ℝ → UnitSphere (n + 1) → Fin (n + 3) → ℝ := fun φ ω =>
    Fin.cons (-Real.sin φ) (fun a => Real.cos φ * ω.1 a)
  let Fslice' : ℝ × UnitSphere (n + 1) → ℝ := fun q =>
    ((n + 1 : ℕ) : ℝ) * (Real.sin q.1) ^ n * Real.cos q.1 * Frad q +
      (Real.sin q.1) ^ (n + 1) *
        ∑ i : Fin (n + 3), ∑ j : Fin (n + 3),
          DW (sphereSusp n q.1 q.2).1 i j * dPsi q.1 q.2 j * dPsi q.1 q.2 i
  have hdPsi_cont : ∀ i : Fin (n + 3),
      Continuous (fun q : ℝ × UnitSphere (n + 1) => dPsi q.1 q.2 i) := by
    intro i
    refine Fin.cases ?_ (fun a => ?_) i
    · simp only [dPsi, Fin.cons_zero]
      exact (Real.continuous_sin.comp continuous_fst).neg
    · simp only [dPsi, Fin.cons_succ]
      exact (Real.continuous_cos.comp continuous_fst).mul
        ((continuous_unitSphere_coord (n + 1) a).comp continuous_snd)
  have hFslice'_cont : Continuous Fslice' := by
    dsimp [Fslice']
    refine pcont_add
      (pcont_mul
        (pcont_mul
          (pcont_const_mul ((n + 1 : ℕ) : ℝ) ((Real.continuous_sin.pow n).comp continuous_fst))
          (Real.continuous_cos.comp continuous_fst))
        hFrad_cont)
      (pcont_mul ((Real.continuous_sin.pow (n + 1)).comp continuous_fst)
        (continuous_finsetSum Finset.univ (fun i _ =>
          continuous_finsetSum Finset.univ (fun j _ =>
            pcont_mul (pcont_mul (hDW_susp_cont i j) (hdPsi_cont j)) (hdPsi_cont i)))))
  have hsusp_d : ∀ (φ : ℝ) (ω : UnitSphere (n + 1)) (k : Fin (n + 3)),
      HasDerivAt (fun s => (sphereSusp n s ω).1 k) (dPsi φ ω k) φ := by
    intro φ ω k
    refine Fin.cases ?_ (fun a => ?_) k
    · simpa [sphereSusp, dPsi] using Real.hasDerivAt_cos φ
    · simp only [sphereSusp, dPsi, Fin.cons_succ]
      exact (Real.hasDerivAt_sin φ).mul_const (ω.1 a)
  have hFslice_deriv :
      ∀ (φ : ℝ) (ω : UnitSphere (n + 1)),
        HasDerivAt (fun s => Fslice (s, ω)) (Fslice' (φ, ω)) φ := by
    intro φ ω
    have hW_d : ∀ i : Fin (n + 3),
        HasDerivAt (fun s => W (sphereSusp n s ω).1 i)
          (∑ j : Fin (n + 3), DW (sphereSusp n φ ω).1 i j * dPsi φ ω j) φ :=
      fun i => (hDW i).hasDerivAt_curve hU (hsub (sphereSusp n φ ω)) (hsusp_d φ ω)
    have hsum_d :
        HasDerivAt (fun s => ∑ a : Fin (n + 2), W (sphereSusp n s ω).1 a.succ * ω.1 a)
          (∑ a : Fin (n + 2),
            (∑ j : Fin (n + 3), DW (sphereSusp n φ ω).1 a.succ j * dPsi φ ω j) * ω.1 a) φ := by
      have hd := HasDerivAt.sum (u := (Finset.univ : Finset (Fin (n + 2))))
        (fun a _ => (hW_d a.succ).mul_const (ω.1 a))
      have hfn : (∑ a : Fin (n + 2), fun s : ℝ => W (sphereSusp n s ω).1 a.succ * ω.1 a) =
          (fun s : ℝ => ∑ a : Fin (n + 2), W (sphereSusp n s ω).1 a.succ * ω.1 a) := by
        funext s; simp
      rwa [hfn] at hd
    have hFrad_d :
        HasDerivAt (fun s => Frad (s, ω))
          (∑ i : Fin (n + 3), ∑ j : Fin (n + 3),
            DW (sphereSusp n φ ω).1 i j * dPsi φ ω j * dPsi φ ω i) φ := by
      have h1 := hasDerivAt_pt_mul (Real.hasDerivAt_sin φ).neg (hW_d 0)
      have h2 := hasDerivAt_pt_mul (Real.hasDerivAt_cos φ) hsum_d
      refine (h1.add h2).congr_deriv ?_
      have htan_y := hTan (sphereSusp n φ ω)
      set y : Fin (n + 3) → ℝ := (sphereSusp n φ ω).1
      have hy0 : y 0 = Real.cos φ := rfl
      have hysucc : ∀ a : Fin (n + 2), y a.succ = Real.sin φ * ω.1 a := fun _ => rfl
      change (∑ i : Fin (n + 3), W y i * y i) = 0 at htan_y
      rw [Fin.sum_univ_succ, hy0] at htan_y
      have hmul_sin :
          (∑ a : Fin (n + 2), W y a.succ * y a.succ) =
            Real.sin φ * (∑ a : Fin (n + 2), W y a.succ * ω.1 a) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun a _ => by rw [hysucc a]; ring)
      rw [hmul_sin] at htan_y
      change ((-Real.cos φ) * W y 0 +
          (-Real.sin φ) * (∑ j : Fin (n + 3), DW y 0 j * dPsi φ ω j)) +
        ((-Real.sin φ) * (∑ a : Fin (n + 2), W y a.succ * ω.1 a) +
          Real.cos φ * (∑ a : Fin (n + 2),
            (∑ j : Fin (n + 3), DW y a.succ j * dPsi φ ω j) * ω.1 a)) =
        ∑ i : Fin (n + 3), ∑ j : Fin (n + 3), DW y i j * dPsi φ ω j * dPsi φ ω i
      conv_rhs => rw [Fin.sum_univ_succ]
      have hd0 : dPsi φ ω 0 = -Real.sin φ := rfl
      have hdsucc : ∀ a : Fin (n + 2), dPsi φ ω a.succ = Real.cos φ * ω.1 a := fun _ => rfl
      have h0_rew :
          (-Real.sin φ) * (∑ j : Fin (n + 3), DW y 0 j * dPsi φ ω j) =
            ∑ j : Fin (n + 3), DW y 0 j * dPsi φ ω j * dPsi φ ω 0 := by
        rw [hd0, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun _ _ => by ring)
      have hsum_rew :
          Real.cos φ * (∑ a : Fin (n + 2),
            (∑ j : Fin (n + 3), DW y a.succ j * dPsi φ ω j) * ω.1 a) =
          ∑ a : Fin (n + 2), ∑ j : Fin (n + 3),
            DW y a.succ j * dPsi φ ω j * dPsi φ ω a.succ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [hdsucc a, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun _ _ => by ring)
      rw [h0_rew, hsum_rew]
      linarith [htan_y]
    have hsin_pow := hasDerivAt_pt_pow (Real.hasDerivAt_sin φ) n
    exact (hasDerivAt_pt_mul hsin_pow hFrad_d).congr_deriv (by dsimp [Fslice'])
  have hslice_stokes :
      ∀ φ ∈ Set.Icc 0 Real.pi,
        I.eval
          (fun ω : UnitSphere (n + 1) => Fslice' (φ, ω))
          (hFslice'_cont.comp (continuous_const.prodMk continuous_id)) =
        (Real.sin φ) ^ (n + 1) *
          I.eval
            (fun ω : UnitSphere (n + 1) => sphereDiv DW (sphereSusp n φ ω).1)
            (continuous_sphereSusp_slice n (continuous_sphereDiv (n := n + 1) hsub hDW) φ) := by
    intro φ _
    let c_aff : Fin (n + 3) → ℝ := Fin.cons (Real.cos φ) (fun _ => 0)
    let M_aff : Fin (n + 3) → Fin (n + 2) → ℝ :=
      Fin.cons (fun _ => 0) (fun a b => if a = b then Real.sin φ else 0)
    let A_aff : (Fin (n + 2) → ℝ) → Fin (n + 3) → ℝ := fun z k =>
      c_aff k + ∑ b : Fin (n + 2), M_aff k b * z b
    have hA_cont : Continuous A_aff :=
      continuous_pi (fun k => continuous_const.add
        (continuous_finsetSum Finset.univ (fun b _ => continuous_const.mul (continuous_apply b))))
    have hA_on_sphere : ∀ ω : UnitSphere (n + 1), A_aff ω.1 = (sphereSusp n φ ω).1 := by
      intro ω; funext k
      refine Fin.cases ?_ (fun a => ?_) k
      · simp [A_aff, c_aff, M_aff, sphereSusp]
      · simp only [A_aff, c_aff, M_aff, sphereSusp, Fin.cons_succ, zero_add]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
        have hoff : ∑ b ∈ Finset.univ.erase a,
            (if a = b then Real.sin φ else 0) * ω.1 b = 0 :=
          Finset.sum_eq_zero (fun b hb => by simp [Ne.symm (Finset.ne_of_mem_erase hb)])
        rw [hoff, add_zero]; simp
    let Uφ : Set (Fin (n + 2) → ℝ) := A_aff ⁻¹' U
    have hUφ_open : IsOpen Uφ := hU.preimage hA_cont
    have hUφ_sub : ∀ ω : UnitSphere (n + 1), ω.1 ∈ Uφ := by
      intro ω; show A_aff ω.1 ∈ U; rw [hA_on_sphere ω]; exact hsub (sphereSusp n φ ω)
    let Wa : Fin (n + 2) → (Fin (n + 2) → ℝ) → ℝ := fun a z => W (A_aff z) a.succ
    let dWa : Fin (n + 2) → (Fin (n + 2) → ℝ) → Fin (n + 2) → ℝ := fun a z j =>
      ∑ k : Fin (n + 3), DW (A_aff z) a.succ k * M_aff k j
    have hdWa : ∀ a : Fin (n + 2), HasContPartialsOn Uφ (Wa a) (dWa a) :=
      fun a => (hDW a.succ).comp_affine c_aff M_aff (fun _ hz => hz)
    have hWa_c : ∀ a : Fin (n + 2), ContinuousOn (Wa a) Uφ :=
      fun a => (hW_cont a.succ).comp hA_cont.continuousOn (fun _ hz => hz)
    let dotW : (Fin (n + 2) → ℝ) → ℝ := fun z => ∑ b : Fin (n + 2), Wa b z * z b
    let dDotW : (Fin (n + 2) → ℝ) → Fin (n + 2) → ℝ := fun z j =>
      ∑ b : Fin (n + 2), (dWa b z j * z b + Wa b z * (if j = b then 1 else 0))
    have hdDotW : HasContPartialsOn Uφ dotW dDotW :=
      HasContPartialsOn.finsetSum Finset.univ (fun b _ =>
        (hdWa b).mul (hWa_c b) (continuous_apply b).continuousOn (HasContPartialsOn.coord Uφ b))
    have hdotW_c : ContinuousOn dotW Uφ :=
      continuousOn_finsetSum Finset.univ (fun b _ => (hWa_c b).mul (continuous_apply b).continuousOn)
    let Vφ : (Fin (n + 2) → ℝ) → Fin (n + 2) → ℝ := fun z a => Wa a z - dotW z * z a
    let DVφ : (Fin (n + 2) → ℝ) → Fin (n + 2) → Fin (n + 2) → ℝ := fun z a j =>
      dWa a z j - (dDotW z j * z a + dotW z * (if j = a then 1 else 0))
    have hDVφ : ∀ a : Fin (n + 2), HasContPartialsOn Uφ (fun z => Vφ z a) (fun z j => DVφ z a j) :=
      fun a => (hdWa a).sub (hdDotW.mul hdotW_c (continuous_apply a).continuousOn
        (HasContPartialsOn.coord Uφ a))
    have hVφ_c : ∀ a : Fin (n + 2), ContinuousOn (fun z => Vφ z a) Uφ :=
      fun a => (hWa_c a).sub (hdotW_c.mul (continuous_apply a).continuousOn)
    have hVφ_tan : ∀ ω : UnitSphere (n + 1), (∑ a : Fin (n + 2), Vφ ω.1 a * ω.1 a) = 0 := by
      intro ω
      dsimp [Vφ, dotW]
      have hpt : ∀ a : Fin (n + 2),
          (Wa a ω.1 - (∑ b : Fin (n + 2), Wa b ω.1 * ω.1 b) * ω.1 a) * ω.1 a =
            Wa a ω.1 * ω.1 a - (∑ b : Fin (n + 2), Wa b ω.1 * ω.1 b) * (ω.1 a) ^ 2 :=
        fun _ => by ring
      simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
      change (∑ a, Wa a ω.1 * ω.1 a) - (∑ b, Wa b ω.1 * ω.1 b) * vecNormSq ω.1 = 0
      rw [ω.2, mul_one, sub_self]
    have hstokes_sub := hIH hUφ_open hUφ_sub hVφ_c hDVφ hVφ_tan
    have hpt_div :
        ∀ ω : UnitSphere (n + 1),
          Fslice' (φ, ω) + (Real.sin φ) ^ n * sphereDiv DVφ ω.1 =
            (Real.sin φ) ^ (n + 1) * sphereDiv DW (sphereSusp n φ ω).1 := by
      intro ω
      set y : Fin (n + 3) → ℝ := (sphereSusp n φ ω).1
      have hy0 : y 0 = Real.cos φ := rfl
      have hysucc : ∀ a : Fin (n + 2), y a.succ = Real.sin φ * ω.1 a := fun _ => rfl
      have hd0 : dPsi φ ω 0 = -Real.sin φ := rfl
      have hdsucc : ∀ a : Fin (n + 2), dPsi φ ω a.succ = Real.cos φ * ω.1 a := fun _ => rfl
      have hM_simp : ∀ (a j : Fin (n + 2)),
          dWa a ω.1 j = Real.sin φ * DW y a.succ j.succ := by
        intro a j
        dsimp [dWa]
        rw [hA_on_sphere ω, Fin.sum_univ_succ]
        simp only [M_aff, Fin.cons_zero, Fin.cons_succ, mul_zero, zero_add]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
        have hoff : ∑ b ∈ Finset.univ.erase j,
            DW y a.succ b.succ * (if b = j then Real.sin φ else 0) = 0 :=
          Finset.sum_eq_zero (fun b hb => by simp [Finset.ne_of_mem_erase hb])
        rw [hoff, add_zero]; simp; ring
      have hP_orth : ∀ j : Fin (n + 2),
          (∑ a : Fin (n + 2), ω.1 a * sphereProj ω.1 j a) = 0 := by
        intro j
        unfold sphereProj
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        have h1 : (∑ a : Fin (n + 2), ω.1 a * (if j = a then (1 : ℝ) else 0)) = ω.1 j := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
          have hoff : ∑ a ∈ Finset.univ.erase j, ω.1 a * (if j = a then 1 else 0) = 0 :=
            Finset.sum_eq_zero (fun a ha => by simp [Ne.symm (Finset.ne_of_mem_erase ha)])
          rw [hoff, add_zero]; simp
        have h2 : (∑ a : Fin (n + 2), ω.1 a * (ω.1 j * ω.1 a)) = ω.1 j := by
          have : ∀ a : Fin (n + 2), ω.1 a * (ω.1 j * ω.1 a) = ω.1 j * (ω.1 a) ^ 2 :=
            fun _ => by ring
          simp_rw [this, ← Finset.mul_sum]
          change ω.1 j * vecNormSq ω.1 = ω.1 j
          rw [ω.2, mul_one]
        rw [h1, h2, sub_self]
      have hP_tr : (∑ a : Fin (n + 2), sphereProj ω.1 a a) = ((n + 1 : ℕ) : ℝ) := by
        unfold sphereProj
        simp only [↓reduceIte, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one]
        simp_rw [← sq]
        change ((n + 2 : ℕ) : ℝ) - vecNormSq ω.1 = ((n + 1 : ℕ) : ℝ)
        rw [ω.2]; push_cast; ring
      have hdiv_Vφ :
          sphereDiv DVφ ω.1 =
            Real.sin φ * (∑ a : Fin (n + 2), ∑ j : Fin (n + 2),
              DW y a.succ j.succ * sphereProj ω.1 j a) -
            ((n + 1 : ℕ) : ℝ) * dotW ω.1 := by
        unfold sphereDiv
        simp_rw [DVφ, hM_simp, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        have hmid :
            (∑ a : Fin (n + 2), ∑ j : Fin (n + 2),
              dDotW ω.1 j * ω.1 a * sphereProj ω.1 j a) = 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_eq_zero (fun j _ => ?_)
          have : ∀ a : Fin (n + 2), dDotW ω.1 j * ω.1 a * sphereProj ω.1 j a =
              dDotW ω.1 j * (ω.1 a * sphereProj ω.1 j a) := fun _ => by ring
          simp_rw [this, ← Finset.mul_sum, hP_orth j, mul_zero]
        have hlast :
            (∑ a : Fin (n + 2), ∑ j : Fin (n + 2),
              dotW ω.1 * (if j = a then (1 : ℝ) else 0) * sphereProj ω.1 j a) =
            ((n + 1 : ℕ) : ℝ) * dotW ω.1 := by
          have ha : ∀ a : Fin (n + 2),
              (∑ j : Fin (n + 2),
                dotW ω.1 * (if j = a then (1 : ℝ) else 0) * sphereProj ω.1 j a) =
              dotW ω.1 * sphereProj ω.1 a a := by
            intro a
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
            have hoff : ∑ j ∈ Finset.univ.erase a,
                dotW ω.1 * (if j = a then (1 : ℝ) else 0) * sphereProj ω.1 j a = 0 :=
              Finset.sum_eq_zero (fun j hj => by simp [Finset.ne_of_mem_erase hj])
            rw [hoff, add_zero]; simp
          simp_rw [ha, ← Finset.mul_sum, hP_tr, mul_comm]
        have hlead :
            (∑ a : Fin (n + 2), ∑ j : Fin (n + 2),
              Real.sin φ * DW y a.succ j.succ * sphereProj ω.1 j a) =
            Real.sin φ * (∑ a : Fin (n + 2), ∑ j : Fin (n + 2),
              DW y a.succ j.succ * sphereProj ω.1 j a) := by
          simp_rw [mul_assoc, ← Finset.mul_sum]
        rw [hmid, hlast, hlead]; ring
      have hdot_eq : dotW ω.1 = Real.cos φ * Frad (φ, ω) := by
        have htan_y := hTan (sphereSusp n φ ω)
        change (∑ i : Fin (n + 3), W y i * y i) = 0 at htan_y
        rw [Fin.sum_univ_succ, hy0] at htan_y
        have h1 : dotW ω.1 = ∑ a : Fin (n + 2), W y a.succ * ω.1 a := by
          dsimp [dotW, Wa]; rw [hA_on_sphere ω]
        have htan_simp : W y 0 * Real.cos φ + Real.sin φ * dotW ω.1 = 0 := by
          rw [h1]
          have hmul : Real.sin φ * (∑ a : Fin (n + 2), W y a.succ * ω.1 a) =
              ∑ x : Fin (n + 2), W y x.succ * y x.succ := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl (fun a _ => by rw [hysucc a]; ring)
          rw [hmul]; exact htan_y
        have hFrad_eq : Frad (φ, ω) = -Real.sin φ * W y 0 + Real.cos φ * dotW ω.1 := by
          dsimp [Frad]; rw [h1]
        have hcs := Real.cos_sq_add_sin_sq φ
        rw [hFrad_eq]
        linear_combination Real.sin φ * htan_simp - dotW ω.1 * hcs
      have hproj_decomp :
          sphereDiv DW y =
            (∑ i : Fin (n + 3), ∑ j : Fin (n + 3), DW y i j * dPsi φ ω j * dPsi φ ω i) +
            (∑ a : Fin (n + 2), ∑ b : Fin (n + 2), DW y a.succ b.succ * sphereProj ω.1 b a) := by
        unfold sphereDiv
        have hcs := Real.cos_sq_add_sin_sq φ
        have h0 :
            (∑ j : Fin (n + 3), DW y 0 j * sphereProj y j 0) =
              ∑ j : Fin (n + 3), DW y 0 j * dPsi φ ω j * dPsi φ ω 0 := by
          conv_lhs => rw [Fin.sum_univ_succ]
          conv_rhs => rw [Fin.sum_univ_succ]
          congr 1
          · unfold sphereProj
            simp only [↓reduceIte, hy0, hd0]
            linear_combination -DW y 0 0 * hcs
          · refine Finset.sum_congr rfl (fun b _ => ?_)
            unfold sphereProj
            simp only [Fin.succ_ne_zero, ↓reduceIte, hy0, hysucc b, hd0, hdsucc b]
            ring
        have hsucc :
            ∀ a : Fin (n + 2),
              (∑ j : Fin (n + 3), DW y a.succ j * sphereProj y j a.succ) =
                (∑ j : Fin (n + 3), DW y a.succ j * dPsi φ ω j * dPsi φ ω a.succ) +
                (∑ b : Fin (n + 2), DW y a.succ b.succ * sphereProj ω.1 b a) := by
          intro a
          conv_lhs => rw [Fin.sum_univ_succ]
          conv_rhs => rw [Fin.sum_univ_succ]
          have h0a :
              DW y a.succ 0 * sphereProj y 0 a.succ =
                DW y a.succ 0 * dPsi φ ω 0 * dPsi φ ω a.succ := by
            have hne0 : (0 : Fin (n + 3)) ≠ a.succ := (Fin.succ_ne_zero a).symm
            unfold sphereProj
            simp only [hne0, ↓reduceIte, hy0, hysucc a, hd0, hdsucc a]
            ring
          have hba :
              (∑ b : Fin (n + 2), DW y a.succ b.succ * sphereProj y b.succ a.succ) =
                (∑ b : Fin (n + 2), DW y a.succ b.succ * dPsi φ ω b.succ * dPsi φ ω a.succ) +
                (∑ b : Fin (n + 2), DW y a.succ b.succ * sphereProj ω.1 b a) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl (fun b _ => ?_)
            unfold sphereProj
            simp only [Fin.succ_inj, hysucc a, hysucc b, hdsucc a, hdsucc b]
            by_cases hba_eq : b = a
            · subst hba_eq
              simp only [↓reduceIte]
              linear_combination -DW y b.succ b.succ * (ω.1 b) ^ 2 * hcs
            · simp only [hba_eq, ↓reduceIte]
              linear_combination -DW y a.succ b.succ * ω.1 b * ω.1 a * hcs
          rw [h0a, hba]; ring
        rw [Fin.sum_univ_succ, h0]
        conv_rhs => rw [Fin.sum_univ_succ]
        simp_rw [hsucc, Finset.sum_add_distrib]
        ring
      change (((n + 1 : ℕ) : ℝ) * (Real.sin φ) ^ n * Real.cos φ * Frad (φ, ω) +
          (Real.sin φ) ^ (n + 1) *
            ∑ i : Fin (n + 3), ∑ j : Fin (n + 3), DW y i j * dPsi φ ω j * dPsi φ ω i) +
        (Real.sin φ) ^ n * sphereDiv DVφ ω.1 =
        (Real.sin φ) ^ (n + 1) * sphereDiv DW y
      rw [hproj_decomp, hdiv_Vφ, hdot_eq]
      have hp1 : (Real.sin φ) ^ (n + 1) = (Real.sin φ) ^ n * Real.sin φ := pow_succ _ _
      rw [hp1]; ring
    have hcA : Continuous (fun ω : UnitSphere (n + 1) => Fslice' (φ, ω)) :=
      hFslice'_cont.comp (continuous_const.prodMk continuous_id)
    have hcB : Continuous (fun ω : UnitSphere (n + 1) => sphereDiv DVφ ω.1) :=
      continuous_sphereDiv hUφ_sub hDVφ
    have hcC : Continuous (fun ω : UnitSphere (n + 1) => sphereDiv DW (sphereSusp n φ ω).1) :=
      continuous_sphereSusp_slice n (continuous_sphereDiv (n := n + 1) hsub hDW) φ
    have hint_eq :=
      I.eval_congr (pcont_add hcA (pcont_const_mul ((Real.sin φ) ^ n) hcB))
        (pcont_const_mul ((Real.sin φ) ^ (n + 1)) hcC) hpt_div
    rw [I.map_add _ _ hcA (pcont_const_mul ((Real.sin φ) ^ n) hcB)
          (hab := pcont_add hcA (pcont_const_mul ((Real.sin φ) ^ n) hcB)),
      I.map_const_mul ((Real.sin φ) ^ n) _ hcB (hcf := pcont_const_mul _ hcB),
      I.map_const_mul ((Real.sin φ) ^ (n + 1)) _ hcC (hcf := pcont_const_mul _ hcC),
      hstokes_sub, mul_zero, add_zero] at hint_eq
    exact hint_eq
  let G : ℝ → ℝ := fun φ =>
    I.eval (fun ω => Fslice (φ, ω))
      (hFslice_cont.comp (continuous_const.prodMk continuous_id))
  let G' : ℝ → ℝ := fun φ =>
    I.eval (fun ω => Fslice' (φ, ω))
      (hFslice'_cont.comp (continuous_const.prodMk continuous_id))
  have hG_deriv : ∀ φ ∈ Set.Icc 0 Real.pi, HasDerivAt G (G' φ) φ :=
    fun φ _ => I.hasDerivAt_param hFslice_cont hFslice'_cont hFslice_deriv φ
  have hG'_cont : ContinuousOn G' (Set.Icc 0 Real.pi) :=
    (I.continuous_param hFslice'_cont).continuousOn
  have hG0 : G 0 = 0 := by
    dsimp [G, Fslice]
    rw [I.eval_congr _ (pcont_const 0) (fun ω => by simp), I.map_zero]
  have hGpi : G Real.pi = 0 := by
    dsimp [G, Fslice]
    rw [I.eval_congr _ (pcont_const 0) (fun ω => by simp), I.map_zero]
  rw [sphereSuspIntegralStep_eval]
  rw [← cInt_congr hpi hslice_stokes,
    cInt_deriv_eq_sub hpi hG'_cont hG_deriv, hGpi, hG0, sub_self]

/-- **Inductive Spherical Tangential Stokes Theorem (`∫_{S^{n+1}} div_{S^{n+1}} W = 0`, `∀ n : ℕ`)**. -/
theorem sphereRiemannianIntegral_stokes (n : ℕ) :
    ∀ {U : Set (Fin (n + 2) → ℝ)} (_ : IsOpen U)
      (hsub : ∀ p : UnitSphere (n + 1), p.1 ∈ U)
      {W : (Fin (n + 2) → ℝ) → Fin (n + 2) → ℝ}
      {DW : (Fin (n + 2) → ℝ) → Fin (n + 2) → Fin (n + 2) → ℝ}
      (_ : ∀ i : Fin (n + 2), ContinuousOn (fun y => W y i) U)
      (hDW : ∀ i : Fin (n + 2), HasContPartialsOn U (fun y => W y i) (fun y j => DW y i j))
      (_ : ∀ p : UnitSphere (n + 1), (∑ i : Fin (n + 2), W p.1 i * p.1 i) = 0),
      (sphereRiemannianIntegral n).eval (fun p => sphereDiv DW p.1)
        (continuous_sphereDiv hsub hDW) = 0 := by
  induction n with
  | zero =>
      intro U hU hsub W DW _ hDW hTan
      exact sphereCircleIntegral_stokes hU hsub hDW hTan
  | succ n ih =>
      intro U hU hsub W DW hW_cont hDW hTan
      exact sphereStokes_susp_step n (sphereRiemannianIntegral n) ih hU hsub hW_cont hDW hTan

lemma sum_ite_eq_val {n : ℕ} (i₀ : Fin n) (c : ℝ) :
    (∑ i : Fin n, if i = i₀ then c else 0) = c := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
  have hoff : ∑ i ∈ Finset.univ.erase i₀, (if i = i₀ then c else 0) = 0 :=
    Finset.sum_eq_zero (fun i hi => by simp [Finset.ne_of_mem_erase hi])
  rw [hoff, add_zero]; simp

/-- **Pointwise Normal Coarea Divergence Identity on `S^{m+1} ∩ regularOpenSet Φ`**. -/
theorem pointwise_coarea_normal_div_eq {m : ℕ}
    (Phi : TwiceDiffAmbientFunction (m + 2))
    {x : Fin (m + 2) → ℝ} (_hx1 : vecNormSq x = 1)
    (hreg : 0 < vecNormSq (sphereGradientVec Phi x))
    (u : ℝ) (du : Fin (m + 2) → ℝ) (psi dpsi : ℝ) :
    let G := Real.sqrt (vecNormSq (sphereGradientVec Phi x))
    let nu := sphereUnitNormalVec Phi x
    let dnu := ambientUnitNormalDeriv Phi x
    let Dunu : Fin (m + 2) → Fin (m + 2) → ℝ := fun a b => du b * nu a + u * dnu a b
    let DN : Fin (m + 2) → Fin (m + 2) → ℝ :=
      fun a b => dpsi * Phi.grad x b * u * nu a + psi * Dunu a b
    (∑ a : Fin (m + 2), ∑ b : Fin (m + 2), DN a b * sphereProj x b a) =
      dpsi * G * u +
        psi * (∑ a : Fin (m + 2), ∑ b : Fin (m + 2), Dunu a b * sphereProj x b a) := by
  intro G nu dnu Dunu DN
  have hG_pos : 0 < G := Real.sqrt_pos.mpr hreg
  have hG_sq : G ^ 2 = vecNormSq (sphereGradientVec Phi x) := Real.sq_sqrt (le_of_lt hreg)
  have hsplit :
      (∑ a : Fin (m + 2), ∑ b : Fin (m + 2), DN a b * sphereProj x b a) =
        dpsi * u * (∑ a : Fin (m + 2), nu a *
          (∑ b : Fin (m + 2), Phi.grad x b * sphereProj x b a)) +
        psi * (∑ a : Fin (m + 2), ∑ b : Fin (m + 2), Dunu a b * sphereProj x b a) := by
    dsimp [DN]
    simp_rw [add_mul, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun b _ => by ring)
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun b _ => by ring)
  rw [hsplit]
  have hproj_grad :
      ∀ a : Fin (m + 2),
        (∑ b : Fin (m + 2), Phi.grad x b * sphereProj x b a) = sphereGradientVec Phi x a := by
    intro a
    unfold sphereProj sphereGradientVec
    have hp : ∀ b : Fin (m + 2),
        Phi.grad x b * ((if b = a then (1 : ℝ) else 0) - x b * x a) =
          (if b = a then Phi.grad x a else 0) - (Phi.grad x b * x b) * x a := by
      intro b; by_cases hba : b = a
      · subst hba; simp; ring
      · simp [hba]; ring
    simp_rw [hp, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_ite_eq_val a (Phi.grad x a)]
  simp_rw [hproj_grad]
  have hdot :
      (∑ a : Fin (m + 2), nu a * sphereGradientVec Phi x a) = G := by
    dsimp [nu]; unfold sphereUnitNormalVec
    have hp : ∀ a : Fin (m + 2),
        (sphereGradientVec Phi x a / G) * sphereGradientVec Phi x a =
          (sphereGradientVec Phi x a) ^ 2 * G⁻¹ := fun _ => by rw [div_eq_mul_inv]; ring
    change (∑ a : Fin (m + 2), (sphereGradientVec Phi x a / G) * sphereGradientVec Phi x a) = G
    simp_rw [hp, ← Finset.sum_mul]
    change vecNormSq (sphereGradientVec Phi x) * G⁻¹ = G
    rw [← hG_sq, sq, mul_assoc, mul_inv_cancel₀ (ne_of_gt hG_pos), mul_one]
  rw [hdot]; ring

end TruthMines.Results.YauMinimalHypersurfaceEigenvalue

end
