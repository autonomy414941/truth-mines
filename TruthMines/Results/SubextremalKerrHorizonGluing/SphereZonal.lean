module

public import TruthMines.Results.SubextremalKerrHorizonGluing.SphereIntegration

@[expose] public section

noncomputable section

open Filter Finset Function Matrix MeasureTheory Real Set Topology
open scoped BoundedContinuousFunction ContDiff Topology

namespace TruthMines.SubextremalKerrHorizonGluing

open TruthMines.BlackHoleUniqueness

set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

/-! #### Polynomial Zonal Smoothing Operators `zonalSmoothOp N` on `S²` -/

instance : IsScalarTower ℝ SmoothSphereFn SmoothSphereFn where
  smul_assoc c f g := by ext b p; simp [mul_assoc]

instance : SMulCommClass ℝ SmoothSphereFn SmoothSphereFn where
  smul_comm c f g := by ext b p; simp [mul_left_comm]

@[simp] lemma SmoothSphereFn.pow_chart (f : SmoothSphereFn) (n : ℕ) (b : Bool) (p : Pt2) :
    (f ^ n).chart b p = (f.chart b p) ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pow_succ, ih]

/-- Left multiplication by `g ∈ SmoothSphereFn` as an `ℝ`-linear endomorphism. -/
def SmoothSphereFn.mulLeftLM (g : SmoothSphereFn) : SmoothSphereFn →ₗ[ℝ] SmoothSphereFn where
  toFun f := g * f
  map_add' f₁ f₂ := mul_add g f₁ f₂
  map_smul' c f := by simp [mul_smul_comm]

@[simp] lemma SmoothSphereFn.mulLeftLM_apply (g f : SmoothSphereFn) :
    SmoothSphereFn.mulLeftLM g f = g * f := rfl

lemma sphereLap_one : sphereLap (1 : SmoothSphereFn) = 0 := by
  simp [sphereLap_apply, killL_one]

lemma killL_pow_succ (j : Fin 3) (g : SmoothSphereFn) (m : ℕ) :
    killL j (g ^ (m + 1)) = ((m : ℝ) + 1) • (g ^ m * killL j g) := by
  induction m with
  | zero =>
    simp only [Nat.zero_eq, pow_one, pow_zero, Nat.cast_zero, zero_add, one_smul, one_mul]
  | succ m ih =>
    have hpow : g ^ (m + 2) = g * g ^ (m + 1) := by ring
    rw [hpow, killL_mul, ih]
    ext b p
    simp only [SmoothSphereFn.add_chart, SmoothSphereFn.mul_chart, SmoothSphereFn.smul_chart,
      SmoothSphereFn.pow_chart, Nat.cast_succ]
    ring

/-- The 4-element polynomial factor family `(1, ω₀, ω₁, ω₂)` generating zonal polynomials on `S²`. -/
def zonalBasisFactor : Fin 4 → SmoothSphereFn
  | 0 => 1
  | 1 => SmoothSphereFn.sphereOmega 0
  | 2 => SmoothSphereFn.sphereOmega 1
  | 3 => SmoothSphereFn.sphereOmega 2

/-- Finite set of monomials of degree `≤ N` in `(1, ω₀, ω₁, ω₂)` inside `SmoothSphereFn`. -/
def zonalPolySet : ℕ → Set SmoothSphereFn
  | 0 => {(1 : SmoothSphereFn)}
  | N + 1 => ⋃ k : Fin 4, (fun φ => zonalBasisFactor k * φ) '' zonalPolySet N

lemma finite_zonalPolySet (N : ℕ) : (zonalPolySet N).Finite := by
  induction N with
  | zero => exact Set.finite_singleton _
  | succ N ih =>
    exact Set.finite_iUnion fun k => ih.image _

lemma zonalPolySet_mono (N : ℕ) : zonalPolySet N ⊆ zonalPolySet (N + 1) := by
  intro φ hφ
  simp only [zonalPolySet, Set.mem_iUnion, Set.mem_image]
  exact ⟨0, φ, hφ, by simp [zonalBasisFactor]⟩

/-- Finite-dimensional subspace `V_N ≤ SmoothSphereFn` of spherical polynomials of degree `≤ N`. -/
def zonalPolySubspace (N : ℕ) : Submodule ℝ SmoothSphereFn :=
  Submodule.span ℝ (zonalPolySet N)

instance finiteDimensional_zonalPolySubspace (N : ℕ) :
    FiniteDimensional ℝ (zonalPolySubspace N) :=
  FiniteDimensional.span_of_finite ℝ (finite_zonalPolySet N)

lemma zonalPolySubspace_mono (N : ℕ) :
    zonalPolySubspace N ≤ zonalPolySubspace (N + 1) :=
  Submodule.span_mono (zonalPolySet_mono N)

lemma killL_zonalBasisFactor_mem_span (j : Fin 3) (k : Fin 4) :
    killL j (zonalBasisFactor k) ∈ zonalPolySubspace 1 := by
  have hmem : ∀ l : Fin 4, zonalBasisFactor l ∈ zonalPolySubspace 1 := by
    intro l
    apply Submodule.subset_span
    simp only [zonalPolySet, Set.mem_iUnion, Set.mem_image, Set.mem_singleton_iff]
    exact ⟨l, 1, rfl, mul_one _⟩
  obtain ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩ := killL_sphereOmega
  fin_cases j <;> fin_cases k <;>
    simp only [zonalBasisFactor, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      killL_one, h00, h01, h02, h10, h11, h12, h20, h21, h22]
  · exact Submodule.zero_mem _
  · exact Submodule.zero_mem _
  · exact Submodule.neg_mem _ (hmem 3)
  · exact hmem 2
  · exact Submodule.zero_mem _
  · exact hmem 3
  · exact Submodule.zero_mem _
  · exact Submodule.neg_mem _ (hmem 1)
  · exact Submodule.zero_mem _
  · exact Submodule.neg_mem _ (hmem 2)
  · exact hmem 1
  · exact Submodule.zero_mem _

lemma mul_zonalPolySubspace_le (k : Fin 4) (N : ℕ) {φ : SmoothSphereFn}
    (hφ : φ ∈ zonalPolySubspace N) :
    zonalBasisFactor k * φ ∈ zonalPolySubspace (N + 1) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hφ
  · intro ψ hψ
    apply Submodule.subset_span
    simp only [zonalPolySet, Set.mem_iUnion, Set.mem_image]
    exact ⟨k, ψ, hψ, rfl⟩
  · simp [mul_zero]
  · intro x y _ _ hx hy
    rw [mul_add]; exact Submodule.add_mem _ hx hy
  · intro c x _ hx
    rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx

lemma mul_zonalPolySubspace_one_left (N : ℕ) {ψ φ : SmoothSphereFn}
    (hψ : ψ ∈ zonalPolySubspace 1) (hφ : φ ∈ zonalPolySubspace N) :
    ψ * φ ∈ zonalPolySubspace (N + 1) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hψ
  · intro w hw
    simp only [zonalPolySet, Set.mem_iUnion, Set.mem_image, Set.mem_singleton_iff] at hw
    rcases hw with ⟨k, _, rfl, rfl⟩
    rw [mul_one]
    exact mul_zonalPolySubspace_le k N hφ
  · simp [zero_mul]
  · intro x y _ _ hx hy
    rw [add_mul]; exact Submodule.add_mem _ hx hy
  · intro c x _ hx
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx

/-- Every `SO(3)` generator `killL j` preserves the finite-dimensional polynomial subspace `V_N`. -/
lemma killL_mem_zonalPolySubspace (j : Fin 3) (N : ℕ) {f : SmoothSphereFn}
    (hf : f ∈ zonalPolySubspace N) :
    killL j f ∈ zonalPolySubspace N := by
  induction N generalizing f with
  | zero =>
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
    · intro w hw
      simp only [zonalPolySet, Set.mem_singleton_iff] at hw
      subst hw; rw [killL_one]; exact Submodule.zero_mem _
    · simp
    · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
    · intro c x _ hx; rw [map_smul]; exact Submodule.smul_mem _ c hx
  | succ N ih =>
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
    · intro w hw
      simp only [zonalPolySet, Set.mem_iUnion, Set.mem_image] at hw
      rcases hw with ⟨k, φ, hφ, rfl⟩
      rw [killL_mul]
      have hφ_mem : φ ∈ zonalPolySubspace N := Submodule.subset_span hφ
      have h1 : killL j (zonalBasisFactor k) * φ ∈ zonalPolySubspace (N + 1) :=
        mul_zonalPolySubspace_one_left N (killL_zonalBasisFactor_mem_span j k) hφ_mem
      have h2 : zonalBasisFactor k * killL j φ ∈ zonalPolySubspace (N + 1) :=
        mul_zonalPolySubspace_le k N (ih hφ_mem)
      exact Submodule.add_mem _ h1 h2
    · simp
    · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
    · intro c x _ hx; rw [map_smul]; exact Submodule.smul_mem _ c hx

lemma oneSubSphereLap_mem_zonalPolySubspace (N : ℕ) {f : SmoothSphereFn}
    (hf : f ∈ zonalPolySubspace N) :
    f - sphereLap f ∈ zonalPolySubspace N := by
  refine Submodule.sub_mem _ hf ?_
  rw [sphereLap_apply]
  exact Submodule.sum_mem _ fun j _ =>
    killL_mem_zonalPolySubspace j N (killL_mem_zonalPolySubspace j N hf)

/-- Unnormalized recursive zonal polynomial operator `B_N : SmoothSphereFn →ₗ[ℝ] SmoothSphereFn`:
`B_0 f = (∫_{S²} f) • 1` and `B_{N+1} f = ∑_{k=0}^3 ω̃_k * B_N(ω̃_k * f)`. -/
def zonalUnnormOp : ℕ → SmoothSphereFn →ₗ[ℝ] SmoothSphereFn
  | 0 =>
    { toFun := fun f => (sphereIntegral f) • (1 : SmoothSphereFn)
      map_add' := fun f g => by
        change (sphereIntegralLM (f + g)) • (1 : SmoothSphereFn) = _
        rw [map_add, add_smul]; rfl
      map_smul' := fun c f => by
        change (sphereIntegralLM (c • f)) • (1 : SmoothSphereFn) = _
        rw [map_smul, smul_eq_mul, mul_smul]; rfl }
  | N + 1 =>
    ∑ k : Fin 4,
      (SmoothSphereFn.mulLeftLM (zonalBasisFactor k)).comp
        ((zonalUnnormOp N).comp (SmoothSphereFn.mulLeftLM (zonalBasisFactor k)))

/-- Normalized polynomial zonal smoothing operator
`T_N f = ((N + 1) / (2^N * ∫_{S²} 1)) • B_N f` on `SmoothSphereFn`. -/
noncomputable def zonalSmoothOp (N : ℕ) : SmoothSphereFn →ₗ[ℝ] SmoothSphereFn :=
  (((N : ℝ) + 1) / ((2 : ℝ) ^ N * sphereIntegral 1)) • zonalUnnormOp N

lemma zonalUnnormOp_mem_zonalPolySubspace (N : ℕ) (f : SmoothSphereFn) :
    zonalUnnormOp N f ∈ zonalPolySubspace N := by
  induction N generalizing f with
  | zero =>
    dsimp [zonalUnnormOp]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton 1))
  | succ N ih =>
    simp only [zonalUnnormOp, LinearMap.sum_apply, LinearMap.comp_apply,
      SmoothSphereFn.mulLeftLM_apply]
    exact Submodule.sum_mem _ fun k _ => mul_zonalPolySubspace_le k N (ih _)

lemma zonalSmoothOp_mem_zonalPolySubspace (N : ℕ) (f : SmoothSphereFn) :
    zonalSmoothOp N f ∈ zonalPolySubspace N :=
  Submodule.smul_mem _ _ (zonalUnnormOp_mem_zonalPolySubspace N f)

/-- **Exact `SO(3)` Commutation `L_j (T_N f) = T_N (L_j f)`** for every `j ∈ Fin 3` and `N ∈ ℕ`. -/
theorem killL_zonalUnnormOp_comm (j : Fin 3) (N : ℕ) (f : SmoothSphereFn) :
    killL j (zonalUnnormOp N f) = zonalUnnormOp N (killL j f) := by
  induction N generalizing f with
  | zero =>
    dsimp [zonalUnnormOp]
    rw [map_smul, killL_one, smul_zero, sphereIntegral_killL_eq_zero, zero_smul]
  | succ N ih =>
    simp only [zonalUnnormOp, Fin.sum_univ_four, LinearMap.add_apply, LinearMap.comp_apply,
      SmoothSphereFn.mulLeftLM_apply, map_add, killL_mul, ih]
    obtain ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩ := killL_sphereOmega
    have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
    rcases hj with rfl | rfl | rfl
    · simp only [zonalBasisFactor, killL_one, h00, h01, h02,
        zero_mul, map_zero, mul_zero, neg_mul, map_neg, mul_neg, neg_one_smul]
      ring
    · simp only [zonalBasisFactor, killL_one, h10, h11, h12,
        zero_mul, map_zero, mul_zero, neg_mul, map_neg, mul_neg, neg_one_smul]
      ring
    · simp only [zonalBasisFactor, killL_one, h20, h21, h22,
        zero_mul, map_zero, mul_zero, neg_mul, map_neg, mul_neg, neg_one_smul]
      ring

theorem killL_zonalSmoothOp_comm (j : Fin 3) (N : ℕ) (f : SmoothSphereFn) :
    killL j (zonalSmoothOp N f) = zonalSmoothOp N (killL j f) := by
  simp only [zonalSmoothOp, LinearMap.smul_apply, map_smul, killL_zonalUnnormOp_comm]

lemma sphereLap_zonalSmoothOp_comm (N : ℕ) (f : SmoothSphereFn) :
    sphereLap (zonalSmoothOp N f) = zonalSmoothOp N (sphereLap f) := by
  simp only [sphereLap_apply, map_sum, killL_zonalSmoothOp_comm]

/-- `L²(S²)` symmetry of `zonalUnnormOp N` and `zonalSmoothOp N`. -/
lemma sphereIntegral_zonalUnnormOp_symm (N : ℕ) (f g : SmoothSphereFn) :
    sphereIntegral ((zonalUnnormOp N f) * g) = sphereIntegral (f * (zonalUnnormOp N g)) := by
  induction N generalizing f g with
  | zero =>
    dsimp [zonalUnnormOp]
    have h1 : ((sphereIntegral f) • (1 : SmoothSphereFn)) * g = (sphereIntegral f) • g := by
      rw [smul_mul_assoc, one_mul]
    have h2 : f * ((sphereIntegral g) • (1 : SmoothSphereFn)) = (sphereIntegral g) • f := by
      rw [mul_smul_comm, mul_one]
    rw [h1, h2]
    change sphereIntegralLM ((sphereIntegral f) • g) = sphereIntegralLM ((sphereIntegral g) • f)
    rw [map_smul, map_smul]; simp [mul_comm]
  | succ N ih =>
    simp only [zonalUnnormOp, LinearMap.sum_apply, LinearMap.comp_apply,
      SmoothSphereFn.mulLeftLM_apply, Finset.sum_mul, mul_sum]
    change sphereIntegralLM _ = sphereIntegralLM _
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [sphereIntegralLM_apply]
    have ha1 : zonalBasisFactor k * zonalUnnormOp N (zonalBasisFactor k * f) * g =
        zonalUnnormOp N (zonalBasisFactor k * f) * (zonalBasisFactor k * g) := by ring
    have ha2 : f * (zonalBasisFactor k * zonalUnnormOp N (zonalBasisFactor k * g)) =
        (zonalBasisFactor k * f) * zonalUnnormOp N (zonalBasisFactor k * g) := by ring
    rw [ha1, ha2, ih]

lemma sphereIntegral_zonalSmoothOp_symm (N : ℕ) (f g : SmoothSphereFn) :
    sphereIntegral ((zonalSmoothOp N f) * g) = sphereIntegral (f * (zonalSmoothOp N g)) := by
  simp only [zonalSmoothOp, LinearMap.smul_apply, smul_mul_assoc, mul_smul_comm]
  change sphereIntegralLM _ = sphereIntegralLM _
  rw [map_smul, map_smul, sphereIntegralLM_apply, sphereIntegralLM_apply,
      sphereIntegral_zonalUnnormOp_symm]

/-- Normalized half-chord cosine kernel `u_{b, p}(q') = (1 + ∑_{a=0}^2 ω_a(b, p) ω_a(q')) / 2`. -/
def zonalCosine (b : Bool) (p : Pt2) : SmoothSphereFn :=
  (1 / 2 : ℝ) • (1 + ∑ a : Fin 3,
    ((SmoothSphereFn.sphereOmega a).chart b p) • SmoothSphereFn.sphereOmega a)

/-- Pointwise zonal probability kernel `K_{N, b, p}(q') = ((N + 1) / ∫_{S²} 1) u_{b, p}(q')^N`. -/
noncomputable def zonalKernel (N : ℕ) (b : Bool) (p : Pt2) : SmoothSphereFn :=
  (((N : ℝ) + 1) / sphereIntegral 1) • (zonalCosine b p) ^ N

lemma two_smul_zonalCosine (b : Bool) (p : Pt2) :
    (2 : ℝ) • zonalCosine b p =
      ∑ k : Fin 4, ((zonalBasisFactor k).chart b p) • zonalBasisFactor k := by
  ext b' p'
  simp [zonalCosine, zonalBasisFactor, Fin.sum_univ_four, Fin.sum_univ_three]
  ring

lemma zonalUnnormOp_chart_eq (N : ℕ) (f : SmoothSphereFn) (b : Bool) (p : Pt2) :
    (zonalUnnormOp N f).chart b p =
      sphereIntegral ((((2 : ℝ) ^ N) • (zonalCosine b p) ^ N) * f) := by
  induction N generalizing f with
  | zero =>
    simp [zonalUnnormOp]
  | succ N ih =>
    simp only [zonalUnnormOp, LinearMap.sum_apply, LinearMap.comp_apply,
      SmoothSphereFn.mulLeftLM_apply]
    have hsum_chart :
        (∑ k : Fin 4, zonalBasisFactor k * zonalUnnormOp N (zonalBasisFactor k * f)).chart b p =
        ∑ k : Fin 4, (zonalBasisFactor k).chart b p *
          (zonalUnnormOp N (zonalBasisFactor k * f)).chart b p := by
      simp [Fin.sum_univ_four]
    rw [hsum_chart]
    simp_rw [ih]
    have hpull :
        (∑ k : Fin 4, (zonalBasisFactor k).chart b p *
          sphereIntegral ((((2 : ℝ) ^ N) • (zonalCosine b p) ^ N) * (zonalBasisFactor k * f))) =
        sphereIntegralLM (∑ k : Fin 4, ((zonalBasisFactor k).chart b p) •
          ((((2 : ℝ) ^ N) • (zonalCosine b p) ^ N) * (zonalBasisFactor k * f))) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul]; rfl
    rw [hpull, sphereIntegralLM_apply]
    congr 1
    have hfactor :
        (∑ k : Fin 4, ((zonalBasisFactor k).chart b p) •
          ((((2 : ℝ) ^ N) • (zonalCosine b p) ^ N) * (zonalBasisFactor k * f))) =
        ((∑ k : Fin 4, ((zonalBasisFactor k).chart b p) • zonalBasisFactor k) *
          (((2 : ℝ) ^ N) • (zonalCosine b p) ^ N)) * f := by
      ext b' p'
      simp [Fin.sum_univ_four]
      ring
    rw [hfactor, ← two_smul_zonalCosine b p]
    ext b' p'
    simp only [SmoothSphereFn.mul_chart, SmoothSphereFn.smul_chart, SmoothSphereFn.pow_chart,
      pow_succ]
    ring

lemma zonalSmoothOp_chart_eq (N : ℕ) (f : SmoothSphereFn) (b : Bool) (p : Pt2) :
    (zonalSmoothOp N f).chart b p = sphereIntegral ((zonalKernel N b p) * f) := by
  simp only [zonalSmoothOp, LinearMap.smul_apply, SmoothSphereFn.smul_chart,
    zonalUnnormOp_chart_eq]
  change (((N : ℝ) + 1) / ((2 : ℝ) ^ N * sphereIntegral 1)) *
      sphereIntegralLM ((((2 : ℝ) ^ N) • (zonalCosine b p) ^ N) * f) =
    sphereIntegralLM ((zonalKernel N b p) * f)
  rw [← smul_eq_mul, ← map_smul]
  congr 1
  ext b' p'
  simp only [zonalKernel, SmoothSphereFn.smul_chart, SmoothSphereFn.mul_chart]
  have h2 : (2 : ℝ) ^ N ≠ 0 := pow_ne_zero N (by norm_num)
  have hV : sphereIntegral 1 ≠ 0 := ne_of_gt sphereIntegral_one_pos
  field_simp [h2, hV]

lemma zonalCosine_nonneg_and_one_sub (b : Bool) (p : Pt2) (b' : Bool) (p' : Pt2) :
    0 ≤ (zonalCosine b p).chart b' p' ∧
    (1 - zonalCosine b p).chart b' p' =
      (1 / 4 : ℝ) * ∑ a : Fin 3,
        ((SmoothSphereFn.sphereOmega a).chart b p -
         (SmoothSphereFn.sphereOmega a).chart b' p') ^ 2 := by
  have hv :
      ((SmoothSphereFn.sphereOmega 0).chart b p) ^ 2 +
      ((SmoothSphereFn.sphereOmega 1).chart b p) ^ 2 +
      ((SmoothSphereFn.sphereOmega 2).chart b p) ^ 2 = 1 := by
    have h := congrArg (fun g : SmoothSphereFn => g.chart b p) SmoothSphereFn.sphereOmega_sum_sq
    simpa [sq] using h
  have hw :
      ((SmoothSphereFn.sphereOmega 0).chart b' p') ^ 2 +
      ((SmoothSphereFn.sphereOmega 1).chart b' p') ^ 2 +
      ((SmoothSphereFn.sphereOmega 2).chart b' p') ^ 2 = 1 := by
    have h := congrArg (fun g : SmoothSphereFn => g.chart b' p') SmoothSphereFn.sphereOmega_sum_sq
    simpa [sq] using h
  constructor
  · simp only [zonalCosine, SmoothSphereFn.smul_chart, SmoothSphereFn.add_chart,
      SmoothSphereFn.one_chart, Fin.sum_univ_three]
    have hsum_sq :
        0 ≤ ((SmoothSphereFn.sphereOmega 0).chart b p + (SmoothSphereFn.sphereOmega 0).chart b' p') ^ 2 +
            ((SmoothSphereFn.sphereOmega 1).chart b p + (SmoothSphereFn.sphereOmega 1).chart b' p') ^ 2 +
            ((SmoothSphereFn.sphereOmega 2).chart b p + (SmoothSphereFn.sphereOmega 2).chart b' p') ^ 2 :=
      by positivity
    linarith
  · simp only [SmoothSphereFn.sub_chart, SmoothSphereFn.one_chart, zonalCosine,
      SmoothSphereFn.smul_chart, SmoothSphereFn.add_chart, Fin.sum_univ_three]
    linear_combination -(1 / 4 : ℝ) * hv - (1 / 4 : ℝ) * hw

lemma zonalKernel_nonneg (N : ℕ) (b : Bool) (p : Pt2) (b' : Bool) (p' : Pt2) :
    0 ≤ (zonalKernel N b p).chart b' p' := by
  simp only [zonalKernel, SmoothSphereFn.smul_chart, SmoothSphereFn.pow_chart]
  have hV : 0 < sphereIntegral 1 := sphereIntegral_one_pos
  have hu : 0 ≤ (zonalCosine b p).chart b' p' := (zonalCosine_nonneg_and_one_sub b p b' p').1
  positivity

lemma sphereLap_zonalCosine_pow_succ (b : Bool) (p : Pt2) (n : ℕ) :
    sphereLap ((zonalCosine b p) ^ (n + 1)) =
      ((n : ℝ) + 1) • (((n : ℝ) + 1) • (zonalCosine b p) ^ n -
        ((n : ℝ) + 2) • (zonalCosine b p) ^ (n + 1)) := by
  obtain ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩ := killL_sphereOmega
  have hlap_u : sphereLap (zonalCosine b p) = 1 - (2 : ℝ) • zonalCosine b p := by
    simp only [zonalCosine, sphereLap_apply, Fin.sum_univ_three, map_smul, map_add,
      killL_one, h00, h01, h02, h10, h11, h12, h20, h21, h22, map_neg, smul_zero, smul_neg]
    ext b' p'
    simp; ring
  have hgrad_u :
      (∑ j : Fin 3, (killL j (zonalCosine b p)) ^ 2) =
      zonalCosine b p * (1 - zonalCosine b p) := by
    have hv :
        ((SmoothSphereFn.sphereOmega 0).chart b p) ^ 2 +
        ((SmoothSphereFn.sphereOmega 1).chart b p) ^ 2 +
        ((SmoothSphereFn.sphereOmega 2).chart b p) ^ 2 = 1 := by
      have h := congrArg (fun g : SmoothSphereFn => g.chart b p) SmoothSphereFn.sphereOmega_sum_sq
      simpa [sq] using h
    ext b' p'
    have hw :
        ((SmoothSphereFn.sphereOmega 0).chart b' p') ^ 2 +
        ((SmoothSphereFn.sphereOmega 1).chart b' p') ^ 2 +
        ((SmoothSphereFn.sphereOmega 2).chart b' p') ^ 2 = 1 := by
      have h := congrArg (fun g : SmoothSphereFn => g.chart b' p') SmoothSphereFn.sphereOmega_sum_sq
      simpa [sq] using h
    have hvw :
        (((SmoothSphereFn.sphereOmega 0).chart b p) ^ 2 +
         ((SmoothSphereFn.sphereOmega 1).chart b p) ^ 2 +
         ((SmoothSphereFn.sphereOmega 2).chart b p) ^ 2) *
        (((SmoothSphereFn.sphereOmega 0).chart b' p') ^ 2 +
         ((SmoothSphereFn.sphereOmega 1).chart b' p') ^ 2 +
         ((SmoothSphereFn.sphereOmega 2).chart b' p') ^ 2) = 1 := by
      rw [hv, hw]; norm_num
    simp only [zonalCosine, Fin.sum_univ_three, map_smul, map_add,
      killL_one, h00, h01, h02, h10, h11, h12, h20, h21, h22, smul_zero, smul_neg,
      SmoothSphereFn.add_chart, SmoothSphereFn.sub_chart, SmoothSphereFn.mul_chart,
      SmoothSphereFn.pow_chart, SmoothSphereFn.smul_chart, SmoothSphereFn.neg_chart,
      SmoothSphereFn.one_chart, SmoothSphereFn.zero_chart]
    linear_combination (1 / 4 : ℝ) * hvw
  cases n with
  | zero =>
    simp only [Nat.zero_eq, zero_add, pow_one, pow_zero, Nat.cast_zero, one_smul, hlap_u]
  | succ k =>
    have h2 : ∀ j : Fin 3,
        killL j (killL j ((zonalCosine b p) ^ (k + 2))) =
        (((k : ℝ) + 2) * ((k : ℝ) + 1)) •
          ((zonalCosine b p) ^ k * (killL j (zonalCosine b p)) ^ 2) +
        ((k : ℝ) + 2) •
          ((zonalCosine b p) ^ (k + 1) * killL j (killL j (zonalCosine b p))) := by
      intro j
      rw [killL_pow_succ j (zonalCosine b p) (k + 1), map_smul,
          killL_mul, killL_pow_succ j (zonalCosine b p) k]
      ext b' p'
      simp [Nat.cast_succ, sq]
      ring
    rw [sphereLap_apply]
    simp_rw [h2]
    have hsum_eq :
        (∑ j : Fin 3,
          ((((k : ℝ) + 2) * ((k : ℝ) + 1)) •
            ((zonalCosine b p) ^ k * (killL j (zonalCosine b p)) ^ 2) +
          ((k : ℝ) + 2) •
            ((zonalCosine b p) ^ (k + 1) * killL j (killL j (zonalCosine b p))))) =
        (((k : ℝ) + 2) * ((k : ℝ) + 1)) •
          ((zonalCosine b p) ^ k * ∑ j : Fin 3, (killL j (zonalCosine b p)) ^ 2) +
        ((k : ℝ) + 2) •
          ((zonalCosine b p) ^ (k + 1) * sphereLap (zonalCosine b p)) := by
      ext b' p'
      simp [sphereLap_apply, Fin.sum_univ_three]
      ring
    rw [hsum_eq, hgrad_u, hlap_u]
    ext b' p'
    simp [Nat.cast_succ, pow_succ]
    ring

/-- **Exact Telescoping Identity for Zonal Polynomial Operators**:
`T_n f - T_{n+1} f = -(1 / ((n + 1)(n + 2))) • T_{n+1} (Δ_γ f)` — wait: let's check sign:
`Δ_γ(u^{n+1}) = (n + 1)((n + 1) u^n - (n + 2) u^{n+1})`, so
`T_n f - T_{n+1} f = (1 / ((n + 1)(n + 2))) • T_{n+1} (Δ_γ f)`. -/
theorem zonalSmoothOp_telescoping (n : ℕ) (f : SmoothSphereFn) :
    zonalSmoothOp n f - zonalSmoothOp (n + 1) f =
      (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) • zonalSmoothOp (n + 1) (sphereLap f) := by
  ext b p
  simp only [SmoothSphereFn.sub_chart, SmoothSphereFn.smul_chart, zonalSmoothOp_chart_eq]
  rw [← sphereIntegral_sphereLap_symm (zonalKernel (n + 1) b p) f]
  have hker :
      zonalKernel n b p - zonalKernel (n + 1) b p =
        (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) • sphereLap (zonalKernel (n + 1) b p) := by
    simp only [zonalKernel, Nat.cast_succ, map_smul, sphereLap_zonalCosine_pow_succ]
    have hV : sphereIntegral 1 ≠ 0 := ne_of_gt sphereIntegral_one_pos
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have hn2 : (n : ℝ) + 1 + 1 ≠ 0 := by positivity
    ext b' p'
    simp only [SmoothSphereFn.sub_chart, SmoothSphereFn.smul_chart]
    field_simp [hV, hn1, hn2]
    ring
  change sphereIntegralLM ((zonalKernel n b p) * f) -
      sphereIntegralLM ((zonalKernel (n + 1) b p) * f) =
    (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) *
      sphereIntegralLM ((sphereLap (zonalKernel (n + 1) b p)) * f)
  rw [← map_sub, ← sub_mul, hker, smul_mul_assoc, map_smul, smul_eq_mul]

/-- **Mass Normalization `T_N 1 = 1` for All `N ∈ ℕ`** (zero trig integration!). -/
theorem zonalSmoothOp_one (N : ℕ) : zonalSmoothOp N 1 = 1 := by
  induction N with
  | zero =>
    ext b p
    simp only [zonalSmoothOp, Nat.cast_zero, zero_add, pow_zero, one_mul,
      LinearMap.smul_apply, zonalUnnormOp, LinearMap.coe_mk, AddHom.coe_mk, smul_smul]
    have hV : sphereIntegral 1 ≠ 0 := ne_of_gt sphereIntegral_one_pos
    rw [div_mul_cancel₀ 1 hV, one_smul]
  | succ n ih =>
    have htel := zonalSmoothOp_telescoping n 1
    rw [sphereLap_one, map_zero, smul_zero, sub_eq_zero] at htel
    rw [← htel, ih]

/-- Pointwise Jensen inequality `(T_N f)² ≤ T_N (f²)` on `S²`. -/
lemma sq_zonalSmoothOp_le (N : ℕ) (f : SmoothSphereFn) (b : Bool) (p : Pt2) :
    ((zonalSmoothOp N f).chart b p) ^ 2 ≤ (zonalSmoothOp N (f * f)).chart b p := by
  let B : ℝ := (zonalSmoothOp N f).chart b p
  let C : ℝ := (zonalSmoothOp N (f * f)).chart b p
  have h1 : sphereIntegral (zonalKernel N b p * 1) = 1 := by
    rw [← zonalSmoothOp_chart_eq N 1 b p, zonalSmoothOp_one]; rfl
  rw [mul_one] at h1
  let g : SmoothSphereFn := f - B • (1 : SmoothSphereFn)
  have hnn : 0 ≤ sphereIntegral (zonalKernel N b p * (g * g)) := by
    refine sphereIntegral_nonneg fun b' p' => mul_nonneg (zonalKernel_nonneg N b p b' p') ?_
    simp only [SmoothSphereFn.mul_chart]; exact mul_self_nonneg _
  have hexp :
      zonalKernel N b p * (g * g) =
        zonalKernel N b p * (f * f) - ((2 * B) • (zonalKernel N b p * f)) +
        (B ^ 2) • zonalKernel N b p := by
    ext b' p'; simp [g]; ring
  rw [hexp] at hnn
  have hlin :
      sphereIntegral (zonalKernel N b p * (f * f) - ((2 * B) • (zonalKernel N b p * f)) +
        (B ^ 2) • zonalKernel N b p) =
      C - 2 * B * B + B ^ 2 * 1 := by
    change sphereIntegralLM _ = _
    rw [map_add, map_sub, map_smul, map_smul]
    simp only [sphereIntegralLM_apply, smul_eq_mul, h1]
    dsimp [B, C]
    rw [zonalSmoothOp_chart_eq, zonalSmoothOp_chart_eq]
  linarith

/-- **`H^s(S²)` Contraction `⟨T_N f, T_N f⟩_s ≤ ⟨f, f⟩_s` for All `s, N ∈ ℕ`**. -/
theorem sphereSobolevInner_zonalSmoothOp_le (s N : ℕ) (f : SmoothSphereFn) :
    sphereSobolevInner s (zonalSmoothOp N f) (zonalSmoothOp N f) ≤
      sphereSobolevInner s f f := by
  induction s generalizing f with
  | zero =>
    simp only [sphereSobolevInner]
    have hpt : sphereIntegral ((zonalSmoothOp N f) * (zonalSmoothOp N f)) ≤
        sphereIntegral (zonalSmoothOp N (f * f)) := by
      have hdiff : 0 ≤ sphereIntegral
          (zonalSmoothOp N (f * f) - (zonalSmoothOp N f) * (zonalSmoothOp N f)) := by
        refine sphereIntegral_nonneg fun b p => ?_
        have h := sq_zonalSmoothOp_le N f b p
        simp only [SmoothSphereFn.sub_chart, SmoothSphereFn.mul_chart]
        linarith
      have hsub : sphereIntegral (zonalSmoothOp N (f * f) - (zonalSmoothOp N f) * (zonalSmoothOp N f)) =
          sphereIntegral (zonalSmoothOp N (f * f)) -
            sphereIntegral ((zonalSmoothOp N f) * (zonalSmoothOp N f)) :=
        map_sub sphereIntegralLM _ _
      linarith
    have hmass : sphereIntegral (zonalSmoothOp N (f * f)) = sphereIntegral (f * f) := by
      rw [← mul_one (zonalSmoothOp N (f * f)), sphereIntegral_zonalSmoothOp_symm,
          zonalSmoothOp_one, mul_one]
    linarith
  | succ s ih =>
    simp only [sphereSobolevInner, killL_zonalSmoothOp_comm]
    refine add_le_add (ih f) (Finset.sum_le_sum fun j _ => ih (killL j f))

lemma one_sub_zonalCosine_same_chart (b : Bool) (q₁ q₂ : Pt2) :
    (1 - zonalCosine b q₁).chart b q₂ =
      ((q₁.1 - q₂.1) ^ 2 + (q₁.2 - q₂.2) ^ 2) / ((1 + normSq2 q₁) * (1 + normSq2 q₂)) := by
  have h1 : 1 + normSq2 q₁ ≠ 0 := one_add_normSq2_ne_zero q₁
  have h2 : 1 + normSq2 q₂ ≠ 0 := one_add_normSq2_ne_zero q₂
  cases b <;>
    (simp only [SmoothSphereFn.sub_chart, SmoothSphereFn.one_chart, zonalCosine,
       SmoothSphereFn.smul_chart, SmoothSphereFn.add_chart, Fin.sum_univ_three]
     dsimp [SmoothSphereFn.sphereOmega, poleSign]
     apply eq_of_sub_eq_zero
     field_simp [h1, h2]
     unfold normSq2; ring)

lemma mem_box2_of_normSq2_le_four {q : Pt2} (hq : normSq2 q ≤ 4) :
    q ∈ Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2 := by
  unfold normSq2 at hq
  exact ⟨⟨by nlinarith [sq_nonneg q.2], by nlinarith [sq_nonneg q.2]⟩,
         ⟨by nlinarith [sq_nonneg q.1], by nlinarith [sq_nonneg q.1]⟩⟩

lemma norm_pt2_sq_le_sum_sq (q₁ q₂ : Pt2) :
    ‖q₁ - q₂‖ ^ 2 ≤ (q₁.1 - q₂.1) ^ 2 + (q₁.2 - q₂.2) ^ 2 := by
  have hdef : ‖q₁ - q₂‖ = max |q₁.1 - q₂.1| |q₁.2 - q₂.2| := rfl
  rw [hdef]
  rcases le_total |q₁.1 - q₂.1| |q₁.2 - q₂.2| with h | h
  · rw [max_eq_right h, sq_abs]
    nlinarith [sq_nonneg (q₁.1 - q₂.1)]
  · rw [max_eq_left h, sq_abs]
    nlinarith [sq_nonneg (q₁.2 - q₂.2)]

lemma exists_sq_sub_le_one_sub_zonalCosine (f : SmoothSphereFn) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (b b' : Bool) (p p' : Pt2),
      normSq2 p ≤ 2 → normSq2 p' ≤ 2 →
        (f.chart b p - f.chart b' p') ^ 2 ≤
          C * (1 - zonalCosine b p).chart b' p' := by
  let K : Set Pt2 := Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2
  have hK_cpt : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_conv : Convex ℝ K := (convex_Icc (-2 : ℝ) 2).prod (convex_Icc (-2 : ℝ) 2)
  have hdf_cont : ∀ b : Bool, Continuous (fun q : Pt2 => ‖fderiv ℝ (f.chart b) q‖) := fun b =>
    ((f.smooth b).continuous_fderiv (by simp [smoothOrder])).norm
  obtain ⟨L_t, hL_t⟩ := hK_cpt.exists_bound_of_continuousOn (hdf_cont true).continuousOn
  obtain ⟨L_f, hL_f⟩ := hK_cpt.exists_bound_of_continuousOn (hdf_cont false).continuousOn
  obtain ⟨B_t, hB_t⟩ := hK_cpt.exists_bound_of_continuousOn (f.continuous_chart true).continuousOn
  obtain ⟨B_f, hB_f⟩ := hK_cpt.exists_bound_of_continuousOn (f.continuous_chart false).continuousOn
  let L : ℝ := max 0 (max L_t L_f)
  let B : ℝ := max 0 (max B_t B_f)
  have hL_nn : 0 ≤ L := le_max_left 0 _
  have hB_nn : 0 ≤ B := le_max_left 0 _
  have hL_bound : ∀ (b : Bool), ∀ q ∈ K, ‖fderiv ℝ (f.chart b) q‖ ≤ L := by
    intro b q hq
    cases b
    · have h1 := hL_f q hq
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h1
      exact h1.trans ((le_max_right L_t L_f).trans (le_max_right 0 _))
    · have h1 := hL_t q hq
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h1
      exact h1.trans ((le_max_left L_t L_f).trans (le_max_right 0 _))
  have hB_bound : ∀ (b : Bool), ∀ q ∈ K, |f.chart b q| ≤ B := by
    intro b q hq
    cases b
    · have h1 := hB_f q hq
      rw [Real.norm_eq_abs] at h1
      exact h1.trans ((le_max_right B_t B_f).trans (le_max_right 0 _))
    · have h1 := hB_t q hq
      rw [Real.norm_eq_abs] at h1
      exact h1.trans ((le_max_left B_t B_f).trans (le_max_right 0 _))
  have hlip : ∀ (b : Bool) {q₁ q₂ : Pt2}, q₁ ∈ K → q₂ ∈ K →
      (f.chart b q₁ - f.chart b q₂) ^ 2 ≤
        L ^ 2 * ((q₁.1 - q₂.1) ^ 2 + (q₁.2 - q₂.2) ^ 2) := by
    intro b q₁ q₂ hq₁ hq₂
    have hmvt : ‖f.chart b q₁ - f.chart b q₂‖ ≤ L * ‖q₁ - q₂‖ :=
      hK_conv.norm_image_sub_le_of_norm_fderiv_le
        (fun z _ => f.differentiable_chart b z) (fun z hz => hL_bound b z hz) hq₂ hq₁
    rw [Real.norm_eq_abs] at hmvt
    have hsq1 : (f.chart b q₁ - f.chart b q₂) ^ 2 ≤ (L * ‖q₁ - q₂‖) ^ 2 := by
      rw [← sq_abs (f.chart b q₁ - f.chart b q₂)]
      exact pow_le_pow_left₀ (abs_nonneg _) hmvt 2
    refine hsq1.trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (norm_pt2_sq_le_sum_sq q₁ q₂) (sq_nonneg L)
  refine ⟨15 * L ^ 2 + 256 * B ^ 2, by positivity, ?_⟩
  intro b b' p p' hp hp'
  have hpK : p ∈ K := mem_box2_of_normSq2_le_four (by linarith)
  have hp'K : p' ∈ K := mem_box2_of_normSq2_le_four (by linarith)
  have hu_nn : 0 ≤ (1 - zonalCosine b p).chart b' p' := by
    rw [(zonalCosine_nonneg_and_one_sub b p b' p').2]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun a _ => sq_nonneg _)
  by_cases hbb : b = b'
  · subst hbb
    have h1 := hlip b hpK hp'K
    have hsame := one_sub_zonalCosine_same_chart b p p'
    have hden_pos : 0 < (1 + normSq2 p) * (1 + normSq2 p') :=
      mul_pos (one_add_normSq2_pos p) (one_add_normSq2_pos p')
    have hden_le : (1 + normSq2 p) * (1 + normSq2 p') ≤ 15 := by
      nlinarith [normSq2_nonneg p, normSq2_nonneg p']
    have hmul : ((p.1 - p'.1) ^ 2 + (p.2 - p'.2) ^ 2) / ((1 + normSq2 p) * (1 + normSq2 p')) *
        ((1 + normSq2 p) * (1 + normSq2 p')) = (p.1 - p'.1) ^ 2 + (p.2 - p'.2) ^ 2 :=
      div_mul_cancel₀ _ (ne_of_gt hden_pos)
    rw [← hsame] at hmul
    have hdist_le : (p.1 - p'.1) ^ 2 + (p.2 - p'.2) ^ 2 ≤
        15 * (1 - zonalCosine b p).chart b p' := by nlinarith
    nlinarith [sq_nonneg L, sq_nonneg B]
  · have hb' : b' = !b := by cases b <;> cases b' <;> simp at hbb ⊢
    subst hb'
    by_cases hlow : (1 / 4 : ℝ) ≤ normSq2 p'
    · have hne : normSq2 p' ≠ 0 := ne_of_gt (by linarith)
      let q₂ : Pt2 := stereoTransition2 p'
      have hq₂_norm : normSq2 q₂ ≤ 4 := by
        dsimp [q₂]
        rw [normSq2_stereoTransition2 hne, div_le_iff₀ (by linarith : 0 < normSq2 p')]
        linarith
      have hq₂K : q₂ ∈ K := mem_box2_of_normSq2_le_four hq₂_norm
      have hf_tr : f.chart (!b) p' = f.chart b q₂ := by
        dsimp [q₂]
        have h := f.transition_bool (!b) hne
        simpa using h.symm
      have hu_tr : (1 - zonalCosine b p).chart (!b) p' = (1 - zonalCosine b p).chart b q₂ := by
        dsimp [q₂]
        have h := (1 - zonalCosine b p).transition_bool (!b) hne
        simpa using h.symm
      rw [hf_tr, hu_tr]
      have h1 := hlip b hpK hq₂K
      have hsame := one_sub_zonalCosine_same_chart b p q₂
      have hden_pos : 0 < (1 + normSq2 p) * (1 + normSq2 q₂) :=
        mul_pos (one_add_normSq2_pos p) (one_add_normSq2_pos q₂)
      have hden_le : (1 + normSq2 p) * (1 + normSq2 q₂) ≤ 15 := by
        nlinarith [normSq2_nonneg p, normSq2_nonneg q₂]
      have hmul : ((p.1 - q₂.1) ^ 2 + (p.2 - q₂.2) ^ 2) / ((1 + normSq2 p) * (1 + normSq2 q₂)) *
          ((1 + normSq2 p) * (1 + normSq2 q₂)) = (p.1 - q₂.1) ^ 2 + (p.2 - q₂.2) ^ 2 :=
        div_mul_cancel₀ _ (ne_of_gt hden_pos)
      rw [← hsame] at hmul
      have hdist_le : (p.1 - q₂.1) ^ 2 + (p.2 - q₂.2) ^ 2 ≤
          15 * (1 - zonalCosine b p).chart b q₂ := by nlinarith
      nlinarith [sq_nonneg L, sq_nonneg B]
    · have hlt : normSq2 p' < 1 / 4 := not_le.mp hlow
      have hu_eq := (zonalCosine_nonneg_and_one_sub b p (!b) p').2
      have hu_ge_z :
          (1 / 4 : ℝ) * ((SmoothSphereFn.sphereOmega 2).chart b p -
            (SmoothSphereFn.sphereOmega 2).chart (!b) p') ^ 2 ≤
          (1 - zonalCosine b p).chart (!b) p' := by
        rw [hu_eq, Fin.sum_univ_three]
        nlinarith [sq_nonneg ((SmoothSphereFn.sphereOmega 0).chart b p -
                    (SmoothSphereFn.sphereOmega 0).chart (!b) p'),
                   sq_nonneg ((SmoothSphereFn.sphereOmega 1).chart b p -
                    (SmoothSphereFn.sphereOmega 1).chart (!b) p')]
      have hz_gap :
          (1 / 16 : ℝ) ≤ ((SmoothSphereFn.sphereOmega 2).chart b p -
            (SmoothSphereFn.sphereOmega 2).chart (!b) p') ^ 2 := by
        have hd1 : 0 < 1 + normSq2 p := one_add_normSq2_pos p
        have hd2 : 0 < 1 + normSq2 p' := one_add_normSq2_pos p'
        have hr1 : (-1 / 3 : ℝ) ≤ (1 - normSq2 p) / (1 + normSq2 p) := by
          rw [le_div_iff₀ hd1]; linarith
        have hr2 : (3 / 5 : ℝ) ≤ (1 - normSq2 p') / (1 + normSq2 p') := by
          rw [le_div_iff₀ hd2]; linarith
        cases b <;>
          (dsimp [SmoothSphereFn.sphereOmega, poleSign]
           ring_nf at hr1 hr2 ⊢
           nlinarith)
      have hu_lb : (1 / 64 : ℝ) ≤ (1 - zonalCosine b p).chart (!b) p' := by linarith
      have hf1 : |f.chart b p| ≤ B := hB_bound b p hpK
      have hf2 : |f.chart (!b) p'| ≤ B := hB_bound (!b) p' hp'K
      have hdiff_abs : |f.chart b p - f.chart (!b) p'| ≤ 2 * B := by
        have htri := abs_sub (f.chart b p) (f.chart (!b) p')
        linarith
      have hdiff_sq : (f.chart b p - f.chart (!b) p') ^ 2 ≤ 4 * B ^ 2 := by
        have h := pow_le_pow_left₀ (abs_nonneg _) hdiff_abs 2
        rw [sq_abs] at h
        linarith
      nlinarith [sq_nonneg L, sq_nonneg B]

lemma sphereIntegral_zonalKernel_one_sub_zonalCosine (M : ℕ) (b : Bool) (p : Pt2) :
    sphereIntegral (zonalKernel M b p * (1 - zonalCosine b p)) = 1 / ((M : ℝ) + 2) := by
  have h1 : sphereIntegral (zonalKernel M b p) = 1 := by
    have h := zonalSmoothOp_chart_eq M 1 b p
    rw [zonalSmoothOp_one, mul_one] at h
    exact h.symm
  have h2 : sphereIntegral (zonalKernel (M + 1) b p) = 1 := by
    have h := zonalSmoothOp_chart_eq (M + 1) 1 b p
    rw [zonalSmoothOp_one, mul_one] at h
    exact h.symm
  have hrel :
      zonalKernel M b p * zonalCosine b p =
        (((M : ℝ) + 1) / ((M : ℝ) + 2)) • zonalKernel (M + 1) b p := by
    ext b' p'
    simp only [zonalKernel, SmoothSphereFn.mul_chart, SmoothSphereFn.smul_chart,
      SmoothSphereFn.pow_chart, Nat.cast_succ, pow_succ]
    have hV : sphereIntegral 1 ≠ 0 := ne_of_gt sphereIntegral_one_pos
    have hM2 : (M : ℝ) + 1 + 1 ≠ 0 := by positivity
    have hM2' : (M : ℝ) + 2 ≠ 0 := by positivity
    field_simp [hV, hM2, hM2']
    ring
  have hexp :
      zonalKernel M b p * (1 - zonalCosine b p) =
        zonalKernel M b p - (((M : ℝ) + 1) / ((M : ℝ) + 2)) • zonalKernel (M + 1) b p := by
    rw [mul_sub, mul_one, hrel]
  rw [hexp]
  change sphereIntegralLM _ = _
  rw [map_sub, map_smul, sphereIntegralLM_apply, sphereIntegralLM_apply, smul_eq_mul, h1, h2]
  have hM2 : (M : ℝ) + 2 ≠ 0 := by positivity
  field_simp [hM2]; ring

/-- Individual `H^s(S²)` convergence `⟨T_M f - f, T_M f - f⟩_s ≤ D_{f, s} / (M + 2)` for fixed `f`. -/
lemma exists_zonalSmoothOp_sub_self_bound (s : ℕ) (f : SmoothSphereFn) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ M : ℕ,
      sphereSobolevInner s (zonalSmoothOp M f - f) (zonalSmoothOp M f - f) ≤
        D / ((M : ℝ) + 2) := by
  induction s generalizing f with
  | zero =>
    obtain ⟨C, hC_nn, hC⟩ := exists_sq_sub_le_one_sub_zonalCosine f
    refine ⟨sphereIntegral 1 * C, mul_nonneg (le_of_lt sphereIntegral_one_pos) hC_nn, fun M => ?_⟩
    simp only [sphereSobolevInner]
    have hpt : ∀ (b : Bool) (p : Pt2), normSq2 p ≤ 2 →
        ((zonalSmoothOp M f - f).chart b p) ^ 2 ≤ C / ((M : ℝ) + 2) := by
      intro b p hp
      let c : ℝ := f.chart b p
      let g : SmoothSphereFn := f - c • (1 : SmoothSphereFn)
      have hTg : (zonalSmoothOp M g).chart b p = (zonalSmoothOp M f - f).chart b p := by
        dsimp [g, c]
        rw [map_sub, map_smul, zonalSmoothOp_one]
        simp
      rw [← hTg]
      have hcs : ((zonalSmoothOp M g).chart b p) ^ 2 ≤ (zonalSmoothOp M (g * g)).chart b p :=
        sq_zonalSmoothOp_le M g b p
      refine hcs.trans ?_
      rw [zonalSmoothOp_chart_eq]
      have hrew : C / ((M : ℝ) + 2) =
          C * sphereIntegral (zonalKernel M b p * (1 - zonalCosine b p)) := by
        rw [sphereIntegral_zonalKernel_one_sub_zonalCosine]; ring
      rw [hrew]
      have hpull : C * sphereIntegral (zonalKernel M b p * (1 - zonalCosine b p)) -
          sphereIntegral (zonalKernel M b p * (g * g)) =
          sphereIntegral (C • (zonalKernel M b p * (1 - zonalCosine b p)) -
            zonalKernel M b p * (g * g)) := by
        change C * sphereIntegralLM _ - sphereIntegralLM _ = sphereIntegralLM _
        rw [map_sub, map_smul, smul_eq_mul]
      suffices hge : 0 ≤ C * sphereIntegral (zonalKernel M b p * (1 - zonalCosine b p)) -
          sphereIntegral (zonalKernel M b p * (g * g)) by linarith
      rw [hpull]
      unfold sphereIntegral
      refine Finset.sum_nonneg fun b' _ => MeasureTheory.integral_nonneg fun p' => ?_
      by_cases hp' : normSq2 p' ≤ 2
      · refine mul_nonneg (mul_nonneg (psiStereo2_nonneg p') ?_)
          (le_of_lt (roundAreaWeight2_pos p'))
        simp only [SmoothSphereFn.sub_chart, SmoothSphereFn.smul_chart,
          SmoothSphereFn.mul_chart, g, c, SmoothSphereFn.one_chart, mul_one]
        have hK_nn : 0 ≤ (zonalKernel M b p).chart b' p' := zonalKernel_nonneg M b p b' p'
        have hbd := hC b b' p p' hp hp'
        simp only [SmoothSphereFn.sub_chart, SmoothSphereFn.one_chart] at hbd
        have hsym : (f.chart b' p' - f.chart b p) ^ 2 = (f.chart b p - f.chart b' p') ^ 2 := by ring
        rw [← sq, hsym]
        nlinarith
      · have hge2 : 2 ≤ normSq2 p' := le_of_not_ge hp'
        rw [psiStereo2_eq_zero_of_ge hge2]; simp
    have hint_le :
        sphereIntegral ((zonalSmoothOp M f - f) * (zonalSmoothOp M f - f)) ≤
        sphereIntegral ((C / ((M : ℝ) + 2)) • (1 : SmoothSphereFn)) := by
      suffices hnn : 0 ≤ sphereIntegral
          ((C / ((M : ℝ) + 2)) • (1 : SmoothSphereFn) -
            (zonalSmoothOp M f - f) * (zonalSmoothOp M f - f)) by
        have hsub : sphereIntegral ((C / ((M : ℝ) + 2)) • (1 : SmoothSphereFn) -
            (zonalSmoothOp M f - f) * (zonalSmoothOp M f - f)) =
          sphereIntegral ((C / ((M : ℝ) + 2)) • (1 : SmoothSphereFn)) -
            sphereIntegral ((zonalSmoothOp M f - f) * (zonalSmoothOp M f - f)) :=
          map_sub sphereIntegralLM _ _
        linarith
      unfold sphereIntegral
      refine Finset.sum_nonneg fun b _ => MeasureTheory.integral_nonneg fun p => ?_
      by_cases hp : normSq2 p ≤ 2
      · have h1 := hpt b p hp
        simp only [SmoothSphereFn.sub_chart, sq] at h1
        have h2 : 0 ≤ psiStereo2 p := psiStereo2_nonneg p
        have h3 : 0 ≤ roundAreaWeight2 p := le_of_lt (roundAreaWeight2_pos p)
        simp only [SmoothSphereFn.sub_chart, SmoothSphereFn.smul_chart,
          SmoothSphereFn.one_chart, SmoothSphereFn.mul_chart, mul_one]
        exact mul_nonneg (mul_nonneg h2 (by linarith)) h3
      · rw [psiStereo2_eq_zero_of_ge (le_of_not_ge hp)]; simp
    have hrhs : sphereIntegral ((C / ((M : ℝ) + 2)) • (1 : SmoothSphereFn)) =
        (sphereIntegral 1 * C) / ((M : ℝ) + 2) := by
      change sphereIntegralLM _ = _
      rw [map_smul, sphereIntegralLM_apply, smul_eq_mul]; ring
    linarith
  | succ s ih =>
    obtain ⟨D₀, hD₀_nn, hD₀⟩ := ih f
    obtain ⟨D₁, hD₁_nn, hD₁⟩ := ih (killL 0 f)
    obtain ⟨D₂, hD₂_nn, hD₂⟩ := ih (killL 1 f)
    obtain ⟨D₃, hD₃_nn, hD₃⟩ := ih (killL 2 f)
    refine ⟨D₀ + D₁ + D₂ + D₃, by positivity, fun M => ?_⟩
    simp only [sphereSobolevInner, Fin.sum_univ_three, map_sub, killL_zonalSmoothOp_comm]
    have b0 := hD₀ M
    have b1 := hD₁ M
    have b2 := hD₂ M
    have b3 := hD₃ M
    have hsplit : (D₀ + D₁ + D₂ + D₃) / ((M : ℝ) + 2) =
        D₀ / ((M : ℝ) + 2) + D₁ / ((M : ℝ) + 2) + D₂ / ((M : ℝ) + 2) + D₃ / ((M : ℝ) + 2) := by
      ring
    linarith

lemma sqrt_sphereSobolevInner_triangle (s : ℕ) (u v : SmoothSphereFn) :
    Real.sqrt (sphereSobolevInner s (u + v) (u + v)) ≤
      Real.sqrt (sphereSobolevInner s u u) + Real.sqrt (sphereSobolevInner s v v) := by
  have hu := sphereSobolevInner_self_nonneg s u
  have hv := sphereSobolevInner_self_nonneg s v
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [add_sq, Real.sq_sqrt hu, Real.sq_sqrt hv,
      sphereSobolevInner_add_left, sphereSobolevInner_add_right, sphereSobolevInner_add_right,
      sphereSobolevInner_comm s v u]
  have hcs := sphereSobolevInner_cauchy_schwarz s u v
  have habs : sphereSobolevInner s u v ≤
      Real.sqrt (sphereSobolevInner s u u) * Real.sqrt (sphereSobolevInner s v v) := by
    rw [← Real.sqrt_mul hu]
    exact (le_abs_self _).trans (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hcs)
  linarith

/-- Finite-horizon telescoping bound
`√⟨T_N f - T_{N+K} f, T_N f - T_{N+K} f⟩_s ≤ (1/(N+1) - 1/(N+K+1)) √⟨Δ_γ f, Δ_γ f⟩_s`. -/
lemma sqrt_sphereSobolevInner_zonalSmoothOp_telescoping (s N K : ℕ) (f : SmoothSphereFn) :
    Real.sqrt (sphereSobolevInner s
      (zonalSmoothOp N f - zonalSmoothOp (N + K) f)
      (zonalSmoothOp N f - zonalSmoothOp (N + K) f)) ≤
    (1 / ((N : ℝ) + 1) - 1 / ((N : ℝ) + (K : ℝ) + 1)) *
      Real.sqrt (sphereSobolevInner s (sphereLap f) (sphereLap f)) := by
  induction K with
  | zero =>
    simp
  | succ K ih =>
    have hsplit :
        zonalSmoothOp N f - zonalSmoothOp (N + (K + 1)) f =
        (zonalSmoothOp N f - zonalSmoothOp (N + K) f) +
        (zonalSmoothOp (N + K) f - zonalSmoothOp (N + K + 1) f) := by
      have : N + (K + 1) = N + K + 1 := by omega
      rw [this]; abel
    rw [hsplit]
    refine (sqrt_sphereSobolevInner_triangle s _ _).trans ?_
    have htel := zonalSmoothOp_telescoping (N + K) f
    rw [htel]
    let c : ℝ := 1 / ((((N + K : ℕ) : ℝ) + 1) * (((N + K : ℕ) : ℝ) + 2))
    have hc_pos : 0 ≤ c := by dsimp [c]; positivity
    have hterm :
        Real.sqrt (sphereSobolevInner s
          (c • zonalSmoothOp (N + K + 1) (sphereLap f))
          (c • zonalSmoothOp (N + K + 1) (sphereLap f))) ≤
        c * Real.sqrt (sphereSobolevInner s (sphereLap f) (sphereLap f)) := by
      rw [sphereSobolevInner_smul_left, sphereSobolevInner_smul_right, ← mul_assoc, ← sq,
          Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc_pos]
      exact mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (sphereSobolevInner_zonalSmoothOp_le s (N + K + 1) (sphereLap f)))
        hc_pos
    have hfrac :
        (1 / ((N : ℝ) + 1) - 1 / ((N : ℝ) + (K : ℝ) + 1)) + c =
        1 / ((N : ℝ) + 1) - 1 / ((N : ℝ) + ((K + 1 : ℕ) : ℝ) + 1) := by
      dsimp [c]
      push_cast
      have h1 : (N : ℝ) + 1 ≠ 0 := by positivity
      have h2 : (N : ℝ) + (K : ℝ) + 1 ≠ 0 := by positivity
      have h3 : (N : ℝ) + (K : ℝ) + 2 ≠ 0 := by positivity
      have h4 : (N : ℝ) + ((K : ℝ) + 1) + 1 ≠ 0 := by positivity
      field_simp [h1, h2, h3, h4]
      ring
    calc Real.sqrt (sphereSobolevInner s (zonalSmoothOp N f - zonalSmoothOp (N + K) f) _) +
            Real.sqrt (sphereSobolevInner s (c • zonalSmoothOp (N + K + 1) (sphereLap f)) _)
        ≤ (1 / ((N : ℝ) + 1) - 1 / ((N : ℝ) + (K : ℝ) + 1)) *
            Real.sqrt (sphereSobolevInner s (sphereLap f) (sphereLap f)) +
          c * Real.sqrt (sphereSobolevInner s (sphereLap f) (sphereLap f)) :=
          add_le_add ih hterm
      _ = ((1 / ((N : ℝ) + 1) - 1 / ((N : ℝ) + (K : ℝ) + 1)) + c) *
            Real.sqrt (sphereSobolevInner s (sphereLap f) (sphereLap f)) := by ring
      _ = (1 / ((N : ℝ) + 1) - 1 / ((N : ℝ) + ((K + 1 : ℕ) : ℝ) + 1)) *
            Real.sqrt (sphereSobolevInner s (sphereLap f) (sphereLap f)) := by rw [hfrac]

/-- **Uniform Quantitative Zonal Polynomial Approximation Bound**:
For ALL `s, N ∈ ℕ` and ALL `f ∈ SmoothSphereFn` (uniformly in `f`!),
`⟨T_N f - f, T_N f - f⟩_s ≤ (4 / (N + 1)²) ⟨f, f⟩_{s+2}`. -/
theorem sphereSobolevInner_zonalSmoothOp_sub_le (s N : ℕ) (f : SmoothSphereFn) :
    sphereSobolevInner s (zonalSmoothOp N f - f) (zonalSmoothOp N f - f) ≤
      (4 / ((N : ℝ) + 1) ^ 2) * sphereSobolevInner (s + 2) f f := by
  have hsqrt_le :
      Real.sqrt (sphereSobolevInner s (zonalSmoothOp N f - f) (zonalSmoothOp N f - f)) ≤
        (1 / ((N : ℝ) + 1)) * Real.sqrt (sphereSobolevInner s (sphereLap f) (sphereLap f)) := by
    obtain ⟨D, hD_nn, hD⟩ := exists_zonalSmoothOp_sub_self_bound s f
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨K, hK⟩ := exists_nat_gt (D / ε ^ 2)
    have hsplit :
        zonalSmoothOp N f - f =
        (zonalSmoothOp N f - zonalSmoothOp (N + K) f) + (zonalSmoothOp (N + K) f - f) := by
      abel
    calc Real.sqrt (sphereSobolevInner s (zonalSmoothOp N f - f) (zonalSmoothOp N f - f))
        ≤ Real.sqrt (sphereSobolevInner s
            (zonalSmoothOp N f - zonalSmoothOp (N + K) f)
            (zonalSmoothOp N f - zonalSmoothOp (N + K) f)) +
          Real.sqrt (sphereSobolevInner s
            (zonalSmoothOp (N + K) f - f)
            (zonalSmoothOp (N + K) f - f)) := by
            conv_lhs => rw [hsplit]
            exact sqrt_sphereSobolevInner_triangle s _ _
      _ ≤ (1 / ((N : ℝ) + 1)) * Real.sqrt (sphereSobolevInner s (sphereLap f) (sphereLap f)) +
          ε := by
          refine add_le_add ?_ ?_
          · refine (sqrt_sphereSobolevInner_zonalSmoothOp_telescoping s N K f).trans ?_
            refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
            have hpos : 0 ≤ 1 / ((N : ℝ) + (K : ℝ) + 1) := by positivity
            linarith
          · refine (Real.sqrt_le_sqrt (hD (N + K))).trans ?_
            refine Real.sqrt_le_iff.mpr ⟨le_of_lt hε, ?_⟩
            have hden_pos : 0 < ((N + K : ℕ) : ℝ) + 2 := by positivity
            rw [div_le_iff₀ hden_pos]
            have hK_lt : D < (K : ℝ) * ε ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hε)).mp hK
            push_cast
            nlinarith [sq_pos_of_pos hε]
  have hsq :
      sphereSobolevInner s (zonalSmoothOp N f - f) (zonalSmoothOp N f - f) ≤
        (1 / ((N : ℝ) + 1) ^ 2) * sphereSobolevInner s (sphereLap f) (sphereLap f) := by
    have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
    rw [Real.sq_sqrt (sphereSobolevInner_self_nonneg s _), mul_pow,
        Real.sq_sqrt (sphereSobolevInner_self_nonneg s _)] at h1
    simpa [one_div] using h1
  have hlap_le :
      sphereSobolevInner s (sphereLap f) (sphereLap f) ≤ 4 * sphereSobolevInner (s + 2) f f := by
    have hrew : sphereLap f = f - (f - sphereLap f) := by abel
    have hsum_nn := sphereSobolevInner_self_nonneg s (f + (f - sphereLap f))
    have h1 : sphereSobolevInner s (f - (f - sphereLap f)) (f - (f - sphereLap f)) +
        sphereSobolevInner s (f + (f - sphereLap f)) (f + (f - sphereLap f)) =
        2 * sphereSobolevInner s f f + 2 * sphereSobolevInner s (f - sphereLap f) (f - sphereLap f) := by
      simp only [sphereSobolevInner_sub_left, sphereSobolevInner_sub_right,
        sphereSobolevInner_add_left, sphereSobolevInner_add_right]
      ring
    rw [sphereSobolevInner_oneSubLap_isometry s f f] at h1
    have hmono := sphereSobolevInner_mono (by omega : s ≤ s + 2) f
    rw [hrew]
    linarith
  calc sphereSobolevInner s (zonalSmoothOp N f - f) (zonalSmoothOp N f - f)
      ≤ (1 / ((N : ℝ) + 1) ^ 2) * sphereSobolevInner s (sphereLap f) (sphereLap f) := hsq
    _ ≤ (1 / ((N : ℝ) + 1) ^ 2) * (4 * sphereSobolevInner (s + 2) f f) :=
        mul_le_mul_of_nonneg_left hlap_le (by positivity)
    _ = (4 / ((N : ℝ) + 1) ^ 2) * sphereSobolevInner (s + 2) f f := by ring

end TruthMines.SubextremalKerrHorizonGluing
