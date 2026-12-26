module

public import TruthMines.Results.SubextremalKerrHorizonGluing.SphereZonal

@[expose] public section

noncomputable section

open Filter Finset Function Matrix MeasureTheory Real Set Topology
open scoped BoundedContinuousFunction ContDiff Topology

namespace TruthMines.SubextremalKerrHorizonGluing

open TruthMines.BlackHoleUniqueness

set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

/-! ### 3. Global `S²` Sobolev Hilbert Scale `SphereH s`, Rellich–Kondrachov Compactness, and Elliptic Shift -/

/-- Pre-Hilbert wrapper around `SmoothSphereFn` equipped with the `s`-th `SO(3)` Sobolev inner
product `sphereSobolevInner s`. -/
@[ext]
structure SpherePreH (s : ℕ) where
  /-- Underlying global smooth function on `S²`. -/
  val : SmoothSphereFn

namespace SpherePreH

instance (s : ℕ) : Zero (SpherePreH s) := ⟨⟨0⟩⟩
instance (s : ℕ) : Add (SpherePreH s) := ⟨fun u v => ⟨u.val + v.val⟩⟩
instance (s : ℕ) : Neg (SpherePreH s) := ⟨fun u => ⟨-u.val⟩⟩
instance (s : ℕ) : Sub (SpherePreH s) := ⟨fun u v => ⟨u.val - v.val⟩⟩
instance (s : ℕ) : SMul ℕ (SpherePreH s) := ⟨fun n u => ⟨n • u.val⟩⟩
instance (s : ℕ) : SMul ℤ (SpherePreH s) := ⟨fun z u => ⟨z • u.val⟩⟩
instance (s : ℕ) : SMul ℝ (SpherePreH s) := ⟨fun c u => ⟨c • u.val⟩⟩

@[simp] lemma zero_val (s : ℕ) : (0 : SpherePreH s).val = 0 := rfl
@[simp] lemma add_val (s : ℕ) (u v : SpherePreH s) : (u + v).val = u.val + v.val := rfl
@[simp] lemma neg_val (s : ℕ) (u : SpherePreH s) : (-u).val = -u.val := rfl
@[simp] lemma sub_val (s : ℕ) (u v : SpherePreH s) : (u - v).val = u.val - v.val := rfl
@[simp] lemma smul_val (s : ℕ) (c : ℝ) (u : SpherePreH s) : (c • u).val = c • u.val := rfl

instance (s : ℕ) : AddCommGroup (SpherePreH s) where
  add_assoc u v w := SpherePreH.ext (add_assoc u.val v.val w.val)
  zero_add u := SpherePreH.ext (zero_add u.val)
  add_zero u := SpherePreH.ext (add_zero u.val)
  nsmul n u := ⟨n • u.val⟩
  nsmul_zero u := SpherePreH.ext (zero_smul ℕ u.val)
  nsmul_succ n u := SpherePreH.ext (succ_nsmul u.val n)
  neg_add_cancel u := SpherePreH.ext (neg_add_cancel u.val)
  sub_eq_add_neg u v := SpherePreH.ext (sub_eq_add_neg u.val v.val)
  zsmul z u := ⟨z • u.val⟩
  zsmul_zero' u := SpherePreH.ext (zero_zsmul u.val)
  zsmul_succ' n u := SpherePreH.ext (SubNegMonoid.zsmul_succ' n u.val)
  zsmul_neg' n u := SpherePreH.ext (SubNegMonoid.zsmul_neg' n u.val)
  add_comm u v := SpherePreH.ext (add_comm u.val v.val)

instance (s : ℕ) : Module ℝ (SpherePreH s) where
  one_smul u := SpherePreH.ext (one_smul ℝ u.val)
  mul_smul a b u := SpherePreH.ext (mul_smul a b u.val)
  smul_zero a := SpherePreH.ext (smul_zero a)
  smul_add a u v := SpherePreH.ext (smul_add a u.val v.val)
  add_smul a b u := SpherePreH.ext (add_smul a b u.val)
  zero_smul u := SpherePreH.ext (zero_smul ℝ u.val)

/-- `InnerProductSpace.Core` structure on `SpherePreH s` from `sphereSobolevInner s`. -/
@[instance_reducible]
def innerCore (s : ℕ) : InnerProductSpace.Core ℝ (SpherePreH s) where
  inner u v := sphereSobolevInner s u.val v.val
  conj_inner_symm u v := by
    simp only [starRingEnd_apply, star_trivial]
    exact sphereSobolevInner_comm s v.val u.val
  re_inner_nonneg u := by
    simp only [RCLike.re_to_real]
    exact sphereSobolevInner_self_nonneg s u.val
  add_left u v w := sphereSobolevInner_add_left s u.val v.val w.val
  smul_left u v c := by
    simp only [starRingEnd_apply, star_trivial]
    exact sphereSobolevInner_smul_left s c u.val v.val
  definite u hu := SpherePreH.ext ((sphereSobolevInner_self_eq_zero_iff s u.val).mp hu)

noncomputable instance (s : ℕ) : NormedAddCommGroup (SpherePreH s) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℝ (SpherePreH s) _ _ _ (innerCore s)

noncomputable instance (s : ℕ) : InnerProductSpace ℝ (SpherePreH s) :=
  InnerProductSpace.ofCore (innerCore s).toCore

lemma inner_def (s : ℕ) (u v : SpherePreH s) :
    inner ℝ u v = sphereSobolevInner s u.val v.val := rfl

lemma norm_sq_eq (s : ℕ) (u : SpherePreH s) :
    ‖u‖ ^ 2 = sphereSobolevInner s u.val u.val := by
  rw [← real_inner_self_eq_norm_sq]
  rfl

lemma norm_eq_sqrt (s : ℕ) (u : SpherePreH s) :
    ‖u‖ = Real.sqrt (sphereSobolevInner s u.val u.val) := by
  rw [← Real.sqrt_sq (norm_nonneg u), norm_sq_eq]

/-- Linear packaging `SmoothSphereFn →ₗ[ℝ] SpherePreH s`. -/
def ofSmoothLM (s : ℕ) : SmoothSphereFn →ₗ[ℝ] SpherePreH s where
  toFun f := ⟨f⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end SpherePreH

/-- **Global `S²` Sobolev Hilbert Space `H^s(S²)` (`s ∈ ℕ`)**, defined as the uniform/metric
Hilbert-space completion of `(SmoothSphereFn, sphereSobolevInner s)`. -/
abbrev SphereH (s : ℕ) : Type :=
  UniformSpace.Completion (SpherePreH s)

/-- Canonical linear isometry `SpherePreH s →ₗᵢ[ℝ] SphereH s` with dense range. -/
noncomputable def preToSphereHLI (s : ℕ) : SpherePreH s →ₗᵢ[ℝ] SphereH s :=
  UniformSpace.Completion.toComplₗᵢ

/-- Canonical linear embedding `SmoothSphereFn →ₗ[ℝ] SphereH s` with dense range. -/
noncomputable def smoothToSphereHLM (s : ℕ) : SmoothSphereFn →ₗ[ℝ] SphereH s :=
  (preToSphereHLI s).toLinearMap.comp (SpherePreH.ofSmoothLM s)

/-- Shorthand coercion `SmoothSphereFn → SphereH s`. -/
noncomputable def smoothToSphereH (s : ℕ) (f : SmoothSphereFn) : SphereH s :=
  smoothToSphereHLM s f

@[simp] lemma smoothToSphereHLM_apply (s : ℕ) (f : SmoothSphereFn) :
    smoothToSphereHLM s f = smoothToSphereH s f := rfl

lemma smoothToSphereH_add (s : ℕ) (f g : SmoothSphereFn) :
    smoothToSphereH s (f + g) = smoothToSphereH s f + smoothToSphereH s g :=
  map_add (smoothToSphereHLM s) f g

lemma smoothToSphereH_sub (s : ℕ) (f g : SmoothSphereFn) :
    smoothToSphereH s (f - g) = smoothToSphereH s f - smoothToSphereH s g :=
  map_sub (smoothToSphereHLM s) f g

lemma smoothToSphereH_smul (s : ℕ) (c : ℝ) (f : SmoothSphereFn) :
    smoothToSphereH s (c • f) = c • smoothToSphereH s f :=
  map_smul (smoothToSphereHLM s) c f

@[simp] lemma smoothToSphereH_zero (s : ℕ) :
    smoothToSphereH s 0 = 0 :=
  map_zero (smoothToSphereHLM s)

lemma inner_smoothToSphereH (s : ℕ) (f g : SmoothSphereFn) :
    inner ℝ (smoothToSphereH s f) (smoothToSphereH s g) = sphereSobolevInner s f g := by
  unfold smoothToSphereH smoothToSphereHLM
  simp only [LinearMap.comp_apply, LinearIsometry.coe_toLinearMap, SpherePreH.ofSmoothLM,
    LinearMap.coe_mk, AddHom.coe_mk, (preToSphereHLI s).inner_map_map]
  rfl

lemma norm_smoothToSphereH (s : ℕ) (f : SmoothSphereFn) :
    ‖smoothToSphereH s f‖ = Real.sqrt (sphereSobolevInner s f f) := by
  unfold smoothToSphereH smoothToSphereHLM
  simp only [LinearMap.comp_apply, LinearIsometry.coe_toLinearMap, SpherePreH.ofSmoothLM,
    LinearMap.coe_mk, AddHom.coe_mk, (preToSphereHLI s).norm_map, SpherePreH.norm_eq_sqrt]

lemma norm_sq_smoothToSphereH (s : ℕ) (f : SmoothSphereFn) :
    ‖smoothToSphereH s f‖ ^ 2 = sphereSobolevInner s f f := by
  rw [norm_smoothToSphereH, Real.sq_sqrt (sphereSobolevInner_self_nonneg s f)]

lemma smoothToSphereH_injective (s : ℕ) : Function.Injective (smoothToSphereH s) := by
  intro f g hfg
  have h0 : ‖smoothToSphereH s (f - g)‖ ^ 2 = 0 := by
    rw [smoothToSphereH_sub, hfg, sub_self, norm_zero, sq, mul_zero]
  rw [norm_sq_smoothToSphereH, sphereSobolevInner_self_eq_zero_iff] at h0
  exact sub_eq_zero.mp h0

lemma denseRange_smoothToSphereH (s : ℕ) : DenseRange (smoothToSphereH s) := by
  have hd : DenseRange (UniformSpace.Completion.coe' : SpherePreH s → SphereH s) :=
    UniformSpace.Completion.denseRange_coe
  have hsurj : Function.Surjective (SpherePreH.mk : SmoothSphereFn → SpherePreH s) :=
    fun u => ⟨u.val, rfl⟩
  exact hd.comp hsurj.denseRange (UniformSpace.Completion.continuous_coe (SpherePreH s))

/-- Two continuous maps out of `SphereH s` into a Hausdorff space agree everywhere as soon as
they agree on `smoothToSphereH s f` for all `f ∈ SmoothSphereFn`. -/
lemma eq_of_smoothToSphereH_eq {F : Type*} [TopologicalSpace F] [T2Space F] {s : ℕ}
    {Φ₁ Φ₂ : SphereH s → F} (h₁ : Continuous Φ₁) (h₂ : Continuous Φ₂)
    (heq : ∀ f : SmoothSphereFn, Φ₁ (smoothToSphereH s f) = Φ₂ (smoothToSphereH s f)) :
    Φ₁ = Φ₂ :=
  (denseRange_smoothToSphereH s).equalizer h₁ h₂ (funext heq)

lemma clm_eq_of_smoothToSphereH_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {s : ℕ}
    {L₁ L₂ : SphereH s →L[ℝ] F}
    (heq : ∀ f : SmoothSphereFn, L₁ (smoothToSphereH s f) = L₂ (smoothToSphereH s f)) :
    L₁ = L₂ :=
  DFunLike.coe_injective (eq_of_smoothToSphereH_eq L₁.continuous L₂.continuous heq)

/-- If a continuous map `Φ : SphereH s → ℝ` is `≤ 0` on `smoothToSphereH s f` for all
`f ∈ SmoothSphereFn`, it is `≤ 0` on all of `SphereH s`. -/
lemma le_of_smoothToSphereH_le {s : ℕ} {Φ₁ Φ₂ : SphereH s → ℝ}
    (h₁ : Continuous Φ₁) (h₂ : Continuous Φ₂)
    (hle : ∀ f : SmoothSphereFn, Φ₁ (smoothToSphereH s f) ≤ Φ₂ (smoothToSphereH s f)) :
    ∀ u : SphereH s, Φ₁ u ≤ Φ₂ u := by
  have hcl : IsClosed {u : SphereH s | Φ₁ u ≤ Φ₂ u} := isClosed_le h₁ h₂
  have hsub : Set.range (smoothToSphereH s) ⊆ {u : SphereH s | Φ₁ u ≤ Φ₂ u} := by
    rintro _ ⟨f, rfl⟩; exact hle f
  have huniv : closure (Set.range (smoothToSphereH s)) = Set.univ :=
    (denseRange_smoothToSphereH s).closure_eq
  intro u
  have hmem : u ∈ closure (Set.range (smoothToSphereH s)) := by rw [huniv]; trivial
  exact (closure_minimal hsub hcl) hmem

/-- Universal continuous linear extension of an `ℝ`-linear operator
`T : SmoothSphereFn →ₗ[ℝ] SmoothSphereFn` satisfying
`⟨T f, T f⟩_r ≤ C² ⟨f, f⟩_s` (`C ≥ 0`) to `SphereH s →L[ℝ] SphereH r` with operator norm `≤ C`. -/
noncomputable def extendSmoothCLM (s r : ℕ) (T : SmoothSphereFn →ₗ[ℝ] SmoothSphereFn)
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ f : SmoothSphereFn,
      sphereSobolevInner r (T f) (T f) ≤ C ^ 2 * sphereSobolevInner s f f) :
    SphereH s →L[ℝ] SphereH r :=
  let valLM : SpherePreH s →ₗ[ℝ] SmoothSphereFn :=
    { toFun := SpherePreH.val, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let T_pre_lin : SpherePreH s →ₗ[ℝ] SphereH r :=
    (smoothToSphereHLM r).comp (T.comp valLM)
  let T_pre : SpherePreH s →L[ℝ] SphereH r :=
    T_pre_lin.mkContinuous C fun u => by
      have hsq : ‖T_pre_lin u‖ ^ 2 ≤ (C * ‖u‖) ^ 2 := by
        change ‖smoothToSphereH r (T u.val)‖ ^ 2 ≤ (C * ‖u‖) ^ 2
        rw [norm_sq_smoothToSphereH, mul_pow, SpherePreH.norm_sq_eq]
        exact hbound u.val
      have habs := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (mul_nonneg hC (norm_nonneg u))] at habs
  T_pre.extend (UniformSpace.Completion.toComplL : SpherePreH s →L[ℝ] SphereH s)

@[simp] lemma extendSmoothCLM_smooth (s r : ℕ) (T : SmoothSphereFn →ₗ[ℝ] SmoothSphereFn)
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ f : SmoothSphereFn,
      sphereSobolevInner r (T f) (T f) ≤ C ^ 2 * sphereSobolevInner s f f)
    (f : SmoothSphereFn) :
    extendSmoothCLM s r T C hC hbound (smoothToSphereH s f) = smoothToSphereH r (T f) := by
  unfold extendSmoothCLM
  dsimp only
  have hd : DenseRange (UniformSpace.Completion.toComplL : SpherePreH s →L[ℝ] SphereH s) :=
    UniformSpace.Completion.denseRange_coe
  have hui : IsUniformInducing (UniformSpace.Completion.toComplL : SpherePreH s →L[ℝ] SphereH s) :=
    UniformSpace.Completion.isUniformInducing_coe (SpherePreH s)
  have hcoe :
      smoothToSphereH s f =
      (UniformSpace.Completion.toComplL : SpherePreH s →L[ℝ] SphereH s) ⟨f⟩ := rfl
  rw [hcoe, ContinuousLinearMap.extend_eq _ hd hui]
  rfl

lemma norm_extendSmoothCLM_apply_le (s r : ℕ) (T : SmoothSphereFn →ₗ[ℝ] SmoothSphereFn)
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ f : SmoothSphereFn,
      sphereSobolevInner r (T f) (T f) ≤ C ^ 2 * sphereSobolevInner s f f)
    (u : SphereH s) :
    ‖extendSmoothCLM s r T C hC hbound u‖ ≤ C * ‖u‖ := by
  let L := extendSmoothCLM s r T C hC hbound
  refine le_of_smoothToSphereH_le (continuous_norm.comp L.continuous)
    (continuous_const.mul continuous_norm) (fun f => ?_) u
  dsimp [L]
  rw [extendSmoothCLM_smooth]
  have hsq : ‖smoothToSphereH r (T f)‖ ^ 2 ≤ (C * ‖smoothToSphereH s f‖) ^ 2 := by
    rw [norm_sq_smoothToSphereH, mul_pow, norm_sq_smoothToSphereH]
    exact hbound f
  have habs := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (mul_nonneg hC (norm_nonneg _))] at habs

lemma opNorm_extendSmoothCLM_le (s r : ℕ) (T : SmoothSphereFn →ₗ[ℝ] SmoothSphereFn)
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ f : SmoothSphereFn,
      sphereSobolevInner r (T f) (T f) ≤ C ^ 2 * sphereSobolevInner s f f) :
    ‖extendSmoothCLM s r T C hC hbound‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC
    (norm_extendSmoothCLM_apply_le s r T C hC hbound)

/-! #### Canonical Sobolev Embeddings `sphereIncl`, `killLH`, `sphereLapH`, and `oneSubSphereLapEquiv` -/

/-- Canonical continuous Sobolev inclusion `H^s(S²) →L[ℝ] H^r(S²)` for `r ≤ s`. -/
noncomputable def sphereIncl (s r : ℕ) (hrs : r ≤ s) : SphereH s →L[ℝ] SphereH r :=
  extendSmoothCLM s r LinearMap.id 1 zero_le_one fun f => by
    simpa using sphereSobolevInner_mono hrs f

@[simp] lemma sphereIncl_smooth (s r : ℕ) (hrs : r ≤ s) (f : SmoothSphereFn) :
    sphereIncl s r hrs (smoothToSphereH s f) = smoothToSphereH r f :=
  extendSmoothCLM_smooth s r LinearMap.id 1 zero_le_one _ f

lemma norm_sphereIncl_le (s r : ℕ) (hrs : r ≤ s) (u : SphereH s) :
    ‖sphereIncl s r hrs u‖ ≤ ‖u‖ := by
  unfold sphereIncl
  simpa using norm_extendSmoothCLM_apply_le s r LinearMap.id 1 zero_le_one _ u

lemma opNorm_sphereIncl_le (s r : ℕ) (hrs : r ≤ s) :
    ‖sphereIncl s r hrs‖ ≤ 1 :=
  opNorm_extendSmoothCLM_le s r LinearMap.id 1 zero_le_one _

@[simp] lemma sphereIncl_self (s : ℕ) :
    sphereIncl s s (le_refl s) = ContinuousLinearMap.id ℝ (SphereH s) := by
  apply clm_eq_of_smoothToSphereH_eq; intro f; simp

lemma sphereIncl_comp (s r t : ℕ) (hrs : r ≤ s) (htr : t ≤ r) :
    (sphereIncl r t htr).comp (sphereIncl s r hrs) = sphereIncl s t (htr.trans hrs) := by
  apply clm_eq_of_smoothToSphereH_eq; intro f; simp

@[simp] lemma sphereIncl_comp_apply (s r t : ℕ) (hrs : r ≤ s) (htr : t ≤ r) (u : SphereH s) :
    sphereIncl r t htr (sphereIncl s r hrs u) = sphereIncl s t (htr.trans hrs) u := by
  rw [← ContinuousLinearMap.comp_apply, sphereIncl_comp]

/-- **Injectivity of `sphereIncl s r` for All `r ≤ s`**:
Proved via the duality identity `⟨u, g⟩_{r+1} = ⟨incl u, (1 - Δ_γ) g⟩_r` against dense smooth `g`. -/
theorem sphereIncl_injective (s r : ℕ) (hrs : r ≤ s) :
    Function.Injective (sphereIncl s r hrs) := by
  have hstep : ∀ m : ℕ, Function.Injective (sphereIncl (m + 1) m (Nat.le_succ m)) := by
    intro m u₁ u₂ hu_eq
    let u := u₁ - u₂
    have hu : sphereIncl (m + 1) m (Nat.le_succ m) u = 0 := by
      dsimp [u]; rw [map_sub, hu_eq, sub_self]
    have hshift : ∀ g : SmoothSphereFn,
        inner ℝ u (smoothToSphereH (m + 1) g) =
          inner ℝ (sphereIncl (m + 1) m (Nat.le_succ m) u)
            (smoothToSphereH m (g - sphereLap g)) := by
      intro g
      let Φ₁ : SphereH (m + 1) → ℝ := fun v => inner ℝ v (smoothToSphereH (m + 1) g)
      let Φ₂ : SphereH (m + 1) → ℝ := fun v =>
        inner ℝ (sphereIncl (m + 1) m (Nat.le_succ m) v) (smoothToSphereH m (g - sphereLap g))
      have h1 : Continuous Φ₁ := continuous_id.inner continuous_const
      have h2 : Continuous Φ₂ := (sphereIncl (m + 1) m _).continuous.inner continuous_const
      exact congrFun (eq_of_smoothToSphereH_eq h1 h2 fun f => by
        dsimp [Φ₁, Φ₂]
        rw [sphereIncl_smooth, inner_smoothToSphereH, inner_smoothToSphereH]
        exact sphereSobolevInner_succ_eq_right m f g) u
    have horth : ∀ v : SphereH (m + 1), inner ℝ u v = 0 := by
      let Ψ : SphereH (m + 1) → ℝ := fun v => inner ℝ u v
      have hΨ : Continuous Ψ := continuous_const.inner continuous_id
      intro v
      exact congrFun (eq_of_smoothToSphereH_eq hΨ continuous_const fun g => by
        dsimp [Ψ]
        rw [hshift g, hu, inner_zero_left]) v
    have hu0 : u = 0 := inner_self_eq_zero.mp (horth u)
    exact sub_eq_zero.mp hu0
  induction hrs with
  | refl =>
    intro u₁ u₂ h
    simpa [sphereIncl_self] using h
  | @step m hrm ih =>
    have hcomp : (sphereIncl (m + 1) r (Nat.le_succ_of_le hrm) : SphereH (m + 1) → SphereH r) =
        (sphereIncl m r hrm) ∘ (sphereIncl (m + 1) m (Nat.le_succ m)) := by
      rw [← ContinuousLinearMap.coe_comp, sphereIncl_comp]
    rw [hcomp]
    exact ih.comp (hstep m)

/-- Continuous Killing derivation `L_j : H^{s+1}(S²) →L[ℝ] H^s(S²)` (`j ∈ Fin 3`). -/
noncomputable def killLH (j : Fin 3) (s : ℕ) : SphereH (s + 1) →L[ℝ] SphereH s :=
  extendSmoothCLM (s + 1) s (killL j) 1 zero_le_one fun f => by
    simpa using sphereSobolevInner_killL_le_succ s j f

@[simp] lemma killLH_smooth (j : Fin 3) (s : ℕ) (f : SmoothSphereFn) :
    killLH j s (smoothToSphereH (s + 1) f) = smoothToSphereH s (killL j f) :=
  extendSmoothCLM_smooth (s + 1) s (killL j) 1 zero_le_one _ f

lemma norm_killLH_le (j : Fin 3) (s : ℕ) (u : SphereH (s + 1)) :
    ‖killLH j s u‖ ≤ ‖u‖ := by
  unfold killLH
  simpa using norm_extendSmoothCLM_apply_le (s + 1) s (killL j) 1 zero_le_one _ u

lemma killLH_comp_sphereIncl (j : Fin 3) (s r : ℕ) (hrs : r ≤ s) :
    (killLH j r).comp (sphereIncl (s + 1) (r + 1) (Nat.succ_le_succ hrs)) =
      (sphereIncl s r hrs).comp (killLH j s) := by
  apply clm_eq_of_smoothToSphereH_eq; intro f; simp

/-- All-order skew-symmetry `⟨L_j u, incl v⟩_s = -⟨incl u, L_j v⟩_s` for `u, v ∈ H^{s+1}(S²)`. -/
theorem inner_killLH_skew (j : Fin 3) (s : ℕ) (u v : SphereH (s + 1)) :
    inner ℝ (killLH j s u) (sphereIncl (s + 1) s (Nat.le_succ s) v) =
      -inner ℝ (sphereIncl (s + 1) s (Nat.le_succ s) u) (killLH j s v) := by
  have h_smooth_v : ∀ g : SmoothSphereFn,
      inner ℝ (killLH j s u) (sphereIncl (s + 1) s (Nat.le_succ s) (smoothToSphereH (s + 1) g)) =
        -inner ℝ (sphereIncl (s + 1) s (Nat.le_succ s) u)
          (killLH j s (smoothToSphereH (s + 1) g)) := by
    intro g
    let Φ₁ : SphereH (s + 1) → ℝ := fun w =>
      inner ℝ (killLH j s w) (sphereIncl (s + 1) s (Nat.le_succ s) (smoothToSphereH (s + 1) g))
    let Φ₂ : SphereH (s + 1) → ℝ := fun w =>
      -inner ℝ (sphereIncl (s + 1) s (Nat.le_succ s) w) (killLH j s (smoothToSphereH (s + 1) g))
    refine congrFun (eq_of_smoothToSphereH_eq
      ((killLH j s).continuous.inner continuous_const)
      (((sphereIncl (s + 1) s _).continuous.inner continuous_const).neg) fun f => ?_) u
    dsimp [Φ₁, Φ₂]
    simp only [killLH_smooth, sphereIncl_smooth, inner_smoothToSphereH]
    exact sphereSobolevInner_killL_skew s j f g
  let Ψ₁ : SphereH (s + 1) → ℝ := fun w =>
    inner ℝ (killLH j s u) (sphereIncl (s + 1) s (Nat.le_succ s) w)
  let Ψ₂ : SphereH (s + 1) → ℝ := fun w =>
    -inner ℝ (sphereIncl (s + 1) s (Nat.le_succ s) u) (killLH j s w)
  exact congrFun (eq_of_smoothToSphereH_eq
    (continuous_const.inner (sphereIncl (s + 1) s _).continuous)
    ((continuous_const.inner (killLH j s).continuous).neg) h_smooth_v) v

/-- Norm decomposition `‖u‖_{H^{s+1}}² = ‖incl u‖_{H^s}² + ∑_{j=0}^2 ‖L_j u‖_{H^s}²` on `SphereH (s + 1)`. -/
theorem norm_sq_sphereH_succ (s : ℕ) (u : SphereH (s + 1)) :
    ‖u‖ ^ 2 = ‖sphereIncl (s + 1) s (Nat.le_succ s) u‖ ^ 2 +
      ∑ j : Fin 3, ‖killLH j s u‖ ^ 2 := by
  let Φ₁ : SphereH (s + 1) → ℝ := fun w => ‖w‖ ^ 2
  let Φ₂ : SphereH (s + 1) → ℝ := fun w =>
    ‖sphereIncl (s + 1) s (Nat.le_succ s) w‖ ^ 2 + ∑ j : Fin 3, ‖killLH j s w‖ ^ 2
  have h1 : Continuous Φ₁ := continuous_norm.pow 2
  have h2 : Continuous Φ₂ :=
    ((continuous_norm.comp (sphereIncl (s + 1) s _).continuous).pow 2).add
      (continuous_finsetSum _ fun j _ => (continuous_norm.comp (killLH j s).continuous).pow 2)
  exact congrFun (eq_of_smoothToSphereH_eq h1 h2 fun f => by
    dsimp [Φ₁, Φ₂]
    simp only [sphereIncl_smooth, killLH_smooth, norm_sq_smoothToSphereH]
    rfl) u

/-- Continuous spherical Laplacian `Δ_γ = ∑_{j=0}^2 L_j² : H^{s+2}(S²) →L[ℝ] H^s(S²)`. -/
noncomputable def sphereLapH (s : ℕ) : SphereH (s + 2) →L[ℝ] SphereH s :=
  ∑ j : Fin 3, (killLH j s).comp (killLH j (s + 1))

@[simp] lemma sphereLapH_smooth (s : ℕ) (f : SmoothSphereFn) :
    sphereLapH s (smoothToSphereH (s + 2) f) = smoothToSphereH s (sphereLap f) := by
  rw [sphereLapH, sphereLap_apply, ← smoothToSphereHLM_apply s (∑ j : Fin 3, killL j (killL j f)),
      map_sum]
  simp

/-- Continuous elliptic shift `1 - Δ_γ : H^{s+2}(S²) →L[ℝ] H^s(S²)`. -/
noncomputable def oneSubSphereLapCLM (s : ℕ) : SphereH (s + 2) →L[ℝ] SphereH s :=
  sphereIncl (s + 2) s (by omega) - sphereLapH s

@[simp] lemma oneSubSphereLapCLM_smooth (s : ℕ) (f : SmoothSphereFn) :
    oneSubSphereLapCLM s (smoothToSphereH (s + 2) f) = smoothToSphereH s (f - sphereLap f) := by
  simp [oneSubSphereLapCLM, smoothToSphereH_sub]

/-- **Exact Norm Isometry `‖(1 - Δ_γ) u‖_{H^s} = ‖u‖_{H^{s+2}}` on `SphereH (s + 2)`**. -/
theorem norm_oneSubSphereLapCLM (s : ℕ) (u : SphereH (s + 2)) :
    ‖oneSubSphereLapCLM s u‖ = ‖u‖ := by
  exact congrFun (eq_of_smoothToSphereH_eq
    (continuous_norm.comp (oneSubSphereLapCLM s).continuous)
    continuous_norm fun f => by
      have hsq : ‖oneSubSphereLapCLM s (smoothToSphereH (s + 2) f)‖ ^ 2 =
          ‖smoothToSphereH (s + 2) f‖ ^ 2 := by
        rw [oneSubSphereLapCLM_smooth, norm_sq_smoothToSphereH, norm_sq_smoothToSphereH,
            sphereSobolevInner_oneSubLap_isometry]
      have h := congrArg Real.sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h) u

/-- **Surjective Linear Isometry `(1 - Δ_γ) : SphereH (s + 2) ≃ₗᵢ[ℝ] SphereH s`**. -/
noncomputable def oneSubSphereLapLIE (s : ℕ) : SphereH (s + 2) ≃ₗᵢ[ℝ] SphereH s := by
  let L_iso : SphereH (s + 2) →ₗᵢ[ℝ] SphereH s :=
    { toLinearMap := (oneSubSphereLapCLM s).toLinearMap
      norm_map' := norm_oneSubSphereLapCLM s }
  refine LinearIsometryEquiv.ofSurjective L_iso ?_
  have hclosed : IsClosed (Set.range L_iso) := L_iso.isometry.isClosedEmbedding.isClosed_range
  have hdense_range : Dense (Set.range L_iso) := by
    rw [dense_iff_closure_eq]
    apply Set.eq_univ_of_univ_subset
    rw [← (denseRange_smoothToSphereH s).closure_eq]
    refine closure_minimal ?_ isClosed_closure
    rintro _ ⟨g, rfl⟩
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt ((2 * ‖smoothToSphereH (s + 2) g‖) / ε)
    let T_fin : zonalPolySubspace N →ₗ[ℝ] zonalPolySubspace N :=
      { toFun := fun x => ⟨x.1 - sphereLap x.1, oneSubSphereLap_mem_zonalPolySubspace N x.2⟩
        map_add' := fun x y => by ext; simp [map_add]; abel
        map_smul' := fun c x => by ext; simp [map_smul, smul_sub] }
    have hT_inj : Function.Injective T_fin := by
      intro x y hxy
      have hval : (x.1 - y.1) - sphereLap (x.1 - y.1) = 0 := by
        have h1 := congrArg Subtype.val hxy
        dsimp [T_fin] at h1
        rw [map_sub]
        ext b p; have h2 := congrArg (fun u => u.chart b p) h1; simp at h2 ⊢; linarith
      have hiso := sphereSobolevInner_oneSubLap_isometry 0 (x.1 - y.1) (x.1 - y.1)
      rw [hval, sphereSobolevInner_zero_left] at hiso
      have h0 := (sphereSobolevInner_self_eq_zero_iff 2 (x.1 - y.1)).mp hiso.symm
      exact Subtype.ext (sub_eq_zero.mp h0)
    have hT_surj : Function.Surjective T_fin :=
      LinearMap.injective_iff_surjective.mp hT_inj
    obtain ⟨⟨f_N, hf_N_mem⟩, hf_N_eq⟩ :=
      hT_surj ⟨zonalSmoothOp N g, zonalSmoothOp_mem_zonalPolySubspace N g⟩
    have hf_eq : f_N - sphereLap f_N = zonalSmoothOp N g := congrArg Subtype.val hf_N_eq
    refine ⟨L_iso (smoothToSphereH (s + 2) f_N), ⟨smoothToSphereH (s + 2) f_N, rfl⟩, ?_⟩
    have hL_val : L_iso (smoothToSphereH (s + 2) f_N) = smoothToSphereH s (zonalSmoothOp N g) := by
      change oneSubSphereLapCLM s (smoothToSphereH (s + 2) f_N) = _
      rw [oneSubSphereLapCLM_smooth, hf_eq]
    rw [hL_val, dist_eq_norm, ← smoothToSphereH_sub]
    have hbd_sq : ‖smoothToSphereH s (g - zonalSmoothOp N g)‖ ^ 2 ≤
        ((2 / ((N : ℝ) + 1)) * ‖smoothToSphereH (s + 2) g‖) ^ 2 := by
      have hneg : smoothToSphereH s (g - zonalSmoothOp N g) =
          -smoothToSphereH s (zonalSmoothOp N g - g) := by
        rw [smoothToSphereH_sub, smoothToSphereH_sub]; abel
      rw [hneg, norm_neg, norm_sq_smoothToSphereH, mul_pow, norm_sq_smoothToSphereH]
      have h1 := sphereSobolevInner_zonalSmoothOp_sub_le s N g
      have hfrac : (2 / ((N : ℝ) + 1)) ^ 2 = 4 / ((N : ℝ) + 1) ^ 2 := by
        rw [div_pow]; norm_num
      rw [hfrac]; exact h1
    have hbd := Real.sqrt_le_sqrt hbd_sq
    rw [Real.sqrt_sq (norm_nonneg _),
        Real.sqrt_sq (mul_nonneg (by positivity) (norm_nonneg _))] at hbd
    refine lt_of_le_of_lt hbd ?_
    have hN1_pos : 0 < (N : ℝ) + 1 := by positivity
    have hmul : 2 * ‖smoothToSphereH (s + 2) g‖ < (N : ℝ) * ε :=
      (div_lt_iff₀ hε).mp hN
    rw [div_mul_eq_mul_div, div_lt_iff₀ hN1_pos]
    nlinarith
  intro y
  have hy : y ∈ Set.range L_iso := by
    rw [← hclosed.closure_eq, hdense_range.closure_eq]; trivial
  exact hy

/-- **Continuous Linear Equivalence `(1 - Δ_γ) : SphereH (s + 2) ≃L[ℝ] SphereH s`**. -/
noncomputable def oneSubSphereLapEquiv (s : ℕ) : SphereH (s + 2) ≃L[ℝ] SphereH s :=
  (oneSubSphereLapLIE s).toContinuousLinearEquiv

@[simp] lemma oneSubSphereLapEquiv_toCLM (s : ℕ) :
    (oneSubSphereLapEquiv s).toContinuousLinearMap = oneSubSphereLapCLM s := rfl

@[simp] lemma oneSubSphereLapEquiv_apply (s : ℕ) (u : SphereH (s + 2)) :
    oneSubSphereLapEquiv s u = oneSubSphereLapCLM s u := rfl

/-! #### Rellich–Kondrachov Compactness `IsCompactOperator (sphereIncl s r)` for All `r < s` -/

/-- Any continuous linear operator between real normed spaces whose range is contained in a
finite-dimensional submodule is compact. -/
lemma isCompactOperator_of_mem_finiteDimensional {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E →L[ℝ] F) (W : Submodule ℝ F) [FiniteDimensional ℝ W]
    (hW : ∀ x : E, T x ∈ W) :
    IsCompactOperator T := by
  let T₀ : E →L[ℝ] W := T.codRestrict W hW
  have hcpt : IsCompactOperator T₀ := by
    have hiff := isCompactOperator_iff_isCompact_closure_image_closedBall T₀.toLinearMap zero_lt_one
    change IsCompactOperator T₀ ↔ _ at hiff
    rw [hiff]
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : W) (‖T₀‖ * 1))
      isClosed_closure ?_
    refine closure_minimal ?_ Metric.isClosed_closedBall
    rintro _ ⟨x, hx, rfl⟩
    simp only [Metric.mem_closedBall, dist_zero_right] at hx ⊢
    exact (T₀.le_opNorm x).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg T₀))
  exact hcpt.clm_comp W.subtypeL

/-- Extended polynomial zonal smoothing operator `T_N : H^{s+2}(S²) →L[ℝ] H^s(S²)`. -/
noncomputable def zonalSmoothOpH (s N : ℕ) : SphereH (s + 2) →L[ℝ] SphereH s :=
  extendSmoothCLM (s + 2) s (zonalSmoothOp N) 1 zero_le_one fun f => by
    simpa using (sphereSobolevInner_zonalSmoothOp_le s N f).trans
      (sphereSobolevInner_mono (by omega : s ≤ s + 2) f)

@[simp] lemma zonalSmoothOpH_smooth (s N : ℕ) (f : SmoothSphereFn) :
    zonalSmoothOpH s N (smoothToSphereH (s + 2) f) = smoothToSphereH s (zonalSmoothOp N f) :=
  extendSmoothCLM_smooth (s + 2) s (zonalSmoothOp N) 1 zero_le_one _ f

lemma isCompactOperator_zonalSmoothOpH (s N : ℕ) :
    IsCompactOperator (zonalSmoothOpH s N) := by
  let W : Submodule ℝ (SphereH s) :=
    (Submodule.map (smoothToSphereHLM s) (zonalPolySubspace N))
  have : FiniteDimensional ℝ W := Module.Finite.map (zonalPolySubspace N) (smoothToSphereHLM s)
  have hW_closed : IsClosed (W : Set (SphereH s)) := W.closed_of_finiteDimensional
  refine isCompactOperator_of_mem_finiteDimensional (zonalSmoothOpH s N) W ?_
  intro u
  change u ∈ (zonalSmoothOpH s N) ⁻¹' (W : Set (SphereH s))
  have hcl : IsClosed ((zonalSmoothOpH s N) ⁻¹' (W : Set (SphereH s))) :=
    hW_closed.preimage (zonalSmoothOpH s N).continuous
  have hsub : Set.range (smoothToSphereH (s + 2)) ⊆
      (zonalSmoothOpH s N) ⁻¹' (W : Set (SphereH s)) := by
    rintro _ ⟨f, rfl⟩
    simp only [Set.mem_preimage, zonalSmoothOpH_smooth, SetLike.mem_coe]
    exact Submodule.mem_map_of_mem (zonalSmoothOp_mem_zonalPolySubspace N f)
  have huniv : closure (Set.range (smoothToSphereH (s + 2))) = Set.univ :=
    (denseRange_smoothToSphereH (s + 2)).closure_eq
  have hmem : u ∈ closure (Set.range (smoothToSphereH (s + 2))) := by rw [huniv]; trivial
  exact (closure_minimal hsub hcl) hmem

lemma isCompactOperator_of_norm_sub_tendsto_zero {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {T : ℕ → E →L[ℝ] F} {L : E →L[ℝ] F}
    (htend : Filter.Tendsto (fun n => ‖T n - L‖) Filter.atTop (𝓝 (0 : ℝ)))
    (hcpt : ∀ n : ℕ, IsCompactOperator (T n)) :
    IsCompactOperator L :=
  isCompactOperator_of_tendsto (tendsto_iff_norm_sub_tendsto_zero.mpr htend)
    (Filter.Eventually.of_forall hcpt)

lemma isCompactOperator_sphereIncl_add_two (s : ℕ) :
    IsCompactOperator (sphereIncl (s + 2) s (by omega)) := by
  have hdiff : ∀ N : ℕ,
      ‖zonalSmoothOpH s N - sphereIncl (s + 2) s (by omega)‖ ≤ 2 / ((N : ℝ) + 1) := by
    intro N
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
    refine le_of_smoothToSphereH_le
      (continuous_norm.comp (zonalSmoothOpH s N - sphereIncl (s + 2) s _).continuous)
      (continuous_const.mul continuous_norm) (fun f => ?_) u
    dsimp only [Function.comp_apply, Pi.mul_apply]
    rw [_root_.sub_apply, zonalSmoothOpH_smooth, sphereIncl_smooth, ← smoothToSphereH_sub]
    have hsq : ‖smoothToSphereH s (zonalSmoothOp N f - f)‖ ^ 2 ≤
        ((2 / ((N : ℝ) + 1)) * ‖smoothToSphereH (s + 2) f‖) ^ 2 := by
      rw [norm_sq_smoothToSphereH, mul_pow, norm_sq_smoothToSphereH]
      have hfrac : (2 / ((N : ℝ) + 1)) ^ 2 = 4 / ((N : ℝ) + 1) ^ 2 := by
        rw [div_pow]; norm_num
      rw [hfrac]
      exact sphereSobolevInner_zonalSmoothOp_sub_le s N f
    have h := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _),
         Real.sqrt_sq (mul_nonneg (by positivity) (norm_nonneg _))] at h
  set L : SphereH (s + 2) →L[ℝ] SphereH s := sphereIncl (s + 2) s (by omega)
  let F : ℕ → SphereH (s + 2) →L[ℝ] SphereH s := fun N => zonalSmoothOpH s N
  have htend : Filter.Tendsto (fun N : ℕ => ‖F N - L‖) Filter.atTop (𝓝 (0 : ℝ)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 / ε)
    refine ⟨N₀, fun N hN => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg (F N - L))]
    refine lt_of_le_of_lt (hdiff N) ?_
    have hN1_pos : 0 < (N : ℝ) + 1 := by positivity
    rw [div_lt_iff₀ hN1_pos]
    have h1 : 2 < (N₀ : ℝ) * ε := (div_lt_iff₀ hε).mp hN₀
    have h2 : (N₀ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
    nlinarith
  exact isCompactOperator_of_norm_sub_tendsto_zero htend (isCompactOperator_zonalSmoothOpH s)

/-- Log-convex Sobolev interpolation `‖incl_{s+2, s+1} u‖² ≤ ‖incl_{s+2, s} u‖ * ‖u‖` on `SphereH (s + 2)`. -/
theorem norm_sphereIncl_interp (s : ℕ) (u : SphereH (s + 2)) :
    ‖sphereIncl (s + 2) (s + 1) (by omega) u‖ ^ 2 ≤
      ‖sphereIncl (s + 2) s (by omega) u‖ * ‖u‖ := by
  refine le_of_smoothToSphereH_le
    ((continuous_norm.comp (sphereIncl (s + 2) (s + 1) _).continuous).pow 2)
    ((continuous_norm.comp (sphereIncl (s + 2) s _).continuous).mul continuous_norm)
    (fun f => ?_) u
  dsimp only [Function.comp_apply, Pi.mul_apply, Pi.pow_apply]
  rw [sphereIncl_smooth, sphereIncl_smooth, norm_sq_smoothToSphereH,
      norm_smoothToSphereH, norm_smoothToSphereH]
  rw [← Real.sqrt_mul (sphereSobolevInner_self_nonneg s f)]
  have h := Real.sqrt_le_sqrt (sphereSobolevInner_interp s f)
  rwa [Real.sqrt_sq (sphereSobolevInner_self_nonneg (s + 1) f)] at h

lemma isCompactOperator_sphereIncl_succ (m : ℕ) :
    IsCompactOperator (sphereIncl (m + 1) m (Nat.le_succ m)) := by
  have hge1 : ∀ r : ℕ, IsCompactOperator (sphereIncl (r + 2) (r + 1) (by omega)) := by
    intro r
    have hiff := isCompactOperator_iff_isCompact_closure_image_closedBall
      (sphereIncl (r + 2) (r + 1) (by omega)).toLinearMap zero_lt_one
    change IsCompactOperator (sphereIncl (r + 2) (r + 1) (by omega)) ↔ _ at hiff
    rw [hiff]
    refine IsSeqCompact.isCompact fun x hx => ?_
    have hcpt2 : IsCompact (closure ((sphereIncl (r + 2) r (by omega)) ''
        Metric.closedBall (0 : SphereH (r + 2)) 1)) := by
      have h2 := isCompactOperator_sphereIncl_add_two r
      have hiff2 := isCompactOperator_iff_isCompact_closure_image_closedBall
        (sphereIncl (r + 2) r (by omega)).toLinearMap zero_lt_one
      change IsCompactOperator (sphereIncl (r + 2) r (by omega)) ↔ _ at hiff2
      exact hiff2.mp h2
    have happrox : ∀ n : ℕ, ∃ w : SphereH (r + 2),
        w ∈ Metric.closedBall 0 1 ∧
        dist (x n) (sphereIncl (r + 2) (r + 1) (by omega) w) < 1 / ((n : ℝ) + 1) := by
      intro n
      have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
      obtain ⟨y, ⟨w, hw, rfl⟩, hy⟩ := Metric.mem_closure_iff.mp (hx n) _ hpos
      exact ⟨w, hw, hy⟩
    choose w hw_ball hw_dist using happrox
    have hw_im : ∀ n : ℕ, sphereIncl (r + 2) r (by omega) (w n) ∈
        closure ((sphereIncl (r + 2) r (by omega)) '' Metric.closedBall 0 1) :=
      fun n => subset_closure ⟨w n, hw_ball n, rfl⟩
    obtain ⟨z₀, _, φ, hφ_mono, hφ_tend⟩ := hcpt2.isSeqCompact hw_im
    have hφ_cauchy0 : CauchySeq (fun k => sphereIncl (r + 2) r (by omega) (w (φ k))) :=
      hφ_tend.cauchySeq
    have hφ_cauchy1 : CauchySeq (fun k => sphereIncl (r + 2) (r + 1) (by omega) (w (φ k))) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      have hδ_pos : 0 < ε ^ 2 / 2 := by positivity
      obtain ⟨K, hK⟩ := Metric.cauchySeq_iff.mp hφ_cauchy0 (ε ^ 2 / 2) hδ_pos
      refine ⟨K, fun k₁ hk₁ k₂ hk₂ => ?_⟩
      rw [dist_eq_norm, ← map_sub]
      have hnorm_diff : ‖w (φ k₁) - w (φ k₂)‖ ≤ 2 := by
        have h1 : ‖w (φ k₁)‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hw_ball (φ k₁)
        have h2 : ‖w (φ k₂)‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hw_ball (φ k₂)
        calc ‖w (φ k₁) - w (φ k₂)‖ ≤ ‖w (φ k₁)‖ + ‖w (φ k₂)‖ := norm_sub_le _ _
          _ ≤ 1 + 1 := add_le_add h1 h2
          _ = 2 := by norm_num
      have hint := norm_sphereIncl_interp r (w (φ k₁) - w (φ k₂))
      have hd0 : ‖sphereIncl (r + 2) r (by omega) (w (φ k₁) - w (φ k₂))‖ < ε ^ 2 / 2 := by
        rw [map_sub, ← dist_eq_norm]
        exact hK k₁ hk₁ k₂ hk₂
      have hsq_lt : ‖sphereIncl (r + 2) (r + 1) (by omega) (w (φ k₁) - w (φ k₂))‖ ^ 2 < ε ^ 2 := by
        by_cases hw0 : ‖w (φ k₁) - w (φ k₂)‖ = 0
        · have hsub0 : w (φ k₁) - w (φ k₂) = 0 := norm_eq_zero.mp hw0
          rw [hsub0, map_zero, norm_zero]; nlinarith [sq_pos_of_pos hε]
        · have hw_pos : 0 < ‖w (φ k₁) - w (φ k₂)‖ :=
            lt_of_le_of_ne (norm_nonneg _) (Ne.symm hw0)
          calc ‖sphereIncl (r + 2) (r + 1) (by omega) (w (φ k₁) - w (φ k₂))‖ ^ 2
              ≤ ‖sphereIncl (r + 2) r (by omega) (w (φ k₁) - w (φ k₂))‖ *
                  ‖w (φ k₁) - w (φ k₂)‖ := hint
            _ < (ε ^ 2 / 2) * ‖w (φ k₁) - w (φ k₂)‖ :=
                mul_lt_mul_of_pos_right hd0 hw_pos
            _ ≤ (ε ^ 2 / 2) * 2 :=
                mul_le_mul_of_nonneg_left hnorm_diff (by positivity)
            _ = ε ^ 2 := by ring
      have hsqrt := Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (le_of_lt hε)] at hsqrt
    obtain ⟨y₁, hy₁_tend⟩ := cauchySeq_tendsto_of_complete hφ_cauchy1
    have hx_tend : Filter.Tendsto (x ∘ φ) Filter.atTop (𝓝 y₁) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hy₁_tend (ε / 2) (half_pos hε)
      obtain ⟨K₂, hK₂⟩ := exists_nat_gt (2 / ε)
      refine ⟨max K₁ K₂, fun k hk => ?_⟩
      have hk1 : K₁ ≤ k := (le_max_left K₁ K₂).trans hk
      have hk2 : K₂ ≤ φ k := ((le_max_right K₁ K₂).trans hk).trans (hφ_mono.id_le k)
      have hd1 := hw_dist (φ k)
      have hd2 := hK₁ k hk1
      have hbound1 : 1 / ((φ k : ℝ) + 1) < ε / 2 := by
        have hpos : 0 < (φ k : ℝ) + 1 := by positivity
        rw [div_lt_iff₀ hpos]
        have h1 : 2 < (K₂ : ℝ) * ε := (div_lt_iff₀ hε).mp hK₂
        have h2 : (K₂ : ℝ) ≤ (φ k : ℝ) := Nat.cast_le.mpr hk2
        nlinarith
      calc dist (x (φ k)) y₁
          ≤ dist (x (φ k)) (sphereIncl (r + 2) (r + 1) (by omega) (w (φ k))) +
            dist (sphereIncl (r + 2) (r + 1) (by omega) (w (φ k))) y₁ := dist_triangle _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add (lt_trans hd1 hbound1) hd2
        _ = ε := add_halves ε
    have hy₁_mem : y₁ ∈ closure ((sphereIncl (r + 2) (r + 1) (by omega)) ''
        Metric.closedBall 0 1) :=
      isClosed_closure.mem_of_tendsto hx_tend (Filter.Eventually.of_forall fun k => hx (φ k))
    exact ⟨y₁, hy₁_mem, φ, hφ_mono, hx_tend⟩
  cases m with
  | zero =>
    have hfactor :
        sphereIncl 1 0 (by omega) =
          (oneSubSphereLapCLM 0).comp
            ((sphereIncl 3 2 (by omega)).comp (oneSubSphereLapEquiv 1).symm.toContinuousLinearMap) := by
      have hcomm :
          (oneSubSphereLapCLM 0).comp (sphereIncl 3 2 (by omega)) =
            (sphereIncl 1 0 (by omega)).comp (oneSubSphereLapCLM 1) := by
        apply clm_eq_of_smoothToSphereH_eq
        intro f; simp
      ext u
      simp only [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply (oneSubSphereLapCLM 0),
        hcomm, ContinuousLinearEquiv.coe_coe]
      rw [← oneSubSphereLapEquiv_apply, ContinuousLinearEquiv.apply_symm_apply]
    rw [hfactor]
    have hc1 : IsCompactOperator
        ((sphereIncl 3 2 (by omega)).comp (oneSubSphereLapEquiv 1).symm.toContinuousLinearMap) :=
      (hge1 1).comp_clm (oneSubSphereLapEquiv 1).symm.toContinuousLinearMap
    exact hc1.clm_comp (oneSubSphereLapCLM 0)
  | succ r => exact hge1 r

/-- **Full Rellich–Kondrachov Compactness Theorem on `S²`**:
For all `r < s`, `sphereIncl s r : SphereH s →L[ℝ] SphereH r` is a compact operator. -/
theorem isCompactOperator_sphereIncl {r s : ℕ} (hrs : r < s) :
    IsCompactOperator (sphereIncl s r (le_of_lt hrs)) := by
  have hcomp : sphereIncl s r (le_of_lt hrs) =
      (sphereIncl (r + 1) r (Nat.le_succ r)).comp (sphereIncl s (r + 1) hrs) :=
    (sphereIncl_comp s (r + 1) r hrs (Nat.le_succ r)).symm
  rw [hcomp]
  exact (isCompactOperator_sphereIncl_succ r).comp_clm (sphereIncl s (r + 1) hrs)

/-! #### `R_π` Half-Turn Involution and Parity Subspaces `SphereEvenH s` / `SphereOddH s` -/

/-- Isometric half-turn involution `R_π : SphereH s →L[ℝ] SphereH s`. -/
noncomputable def halfTurnCLM (s : ℕ) : SphereH s →L[ℝ] SphereH s :=
  extendSmoothCLM s s SmoothSphereFn.halfTurnLinear 1 zero_le_one fun f => by
    rw [sphereSobolevInner_halfTurnLinear]; linarith

@[simp] lemma halfTurnCLM_smooth (s : ℕ) (f : SmoothSphereFn) :
    halfTurnCLM s (smoothToSphereH s f) = smoothToSphereH s (SmoothSphereFn.halfTurnLinear f) :=
  extendSmoothCLM_smooth s s SmoothSphereFn.halfTurnLinear 1 zero_le_one _ f

@[simp] lemma halfTurnCLM_comp_self (s : ℕ) :
    (halfTurnCLM s).comp (halfTurnCLM s) = ContinuousLinearMap.id ℝ (SphereH s) := by
  apply clm_eq_of_smoothToSphereH_eq; intro f; simp

@[simp] lemma halfTurnCLM_involutive (s : ℕ) (u : SphereH s) :
    halfTurnCLM s (halfTurnCLM s u) = u := by
  rw [← ContinuousLinearMap.comp_apply, halfTurnCLM_comp_self]; rfl

/-- `R_π` half-turn equivalence `SphereH s ≃L[ℝ] SphereH s`. -/
noncomputable def halfTurnEquiv (s : ℕ) : SphereH s ≃L[ℝ] SphereH s :=
  ContinuousLinearEquiv.equivOfInverse (halfTurnCLM s) (halfTurnCLM s)
    (halfTurnCLM_involutive s) (halfTurnCLM_involutive s)

/-- Orthogonal `R_π`-even projection `P_+ = (1 + R_π) / 2 : SphereH s →L[ℝ] SphereH s`. -/
noncomputable def evenProjH (s : ℕ) : SphereH s →L[ℝ] SphereH s :=
  (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ (SphereH s) + halfTurnCLM s)

/-- Orthogonal `R_π`-odd projection `P_- = (1 - R_π) / 2 : SphereH s →L[ℝ] SphereH s`. -/
noncomputable def oddProjH (s : ℕ) : SphereH s →L[ℝ] SphereH s :=
  (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ (SphereH s) - halfTurnCLM s)

lemma evenProjH_add_oddProjH (s : ℕ) (u : SphereH s) :
    evenProjH s u + oddProjH s u = u := by
  simp only [evenProjH, oddProjH, _root_.smul_apply, _root_.add_apply,
    _root_.sub_apply, ContinuousLinearMap.id_apply]
  module

lemma halfTurnCLM_evenProjH (s : ℕ) (u : SphereH s) :
    halfTurnCLM s (evenProjH s u) = evenProjH s u := by
  simp only [evenProjH, _root_.smul_apply, _root_.add_apply,
    ContinuousLinearMap.id_apply, map_smul, map_add, halfTurnCLM_involutive, add_comm]

lemma halfTurnCLM_oddProjH (s : ℕ) (u : SphereH s) :
    halfTurnCLM s (oddProjH s u) = -oddProjH s u := by
  simp only [oddProjH, _root_.smul_apply, _root_.sub_apply,
    ContinuousLinearMap.id_apply, map_smul, map_sub, halfTurnCLM_involutive]
  module

/-- Closed `R_π`-even closed Hilbert subspace `{u ∈ SphereH s | R_π u = u}` (mode parity `m ∈ 2ℤ`). -/
noncomputable def SphereEvenSubmodule (s : ℕ) : Submodule ℝ (SphereH s) :=
  LinearMap.ker ((halfTurnCLM s - ContinuousLinearMap.id ℝ (SphereH s)).toLinearMap)

/-- Closed `R_π`-odd closed Hilbert subspace `{u ∈ SphereH s | R_π u = -u}` (mode parity `m ∈ 2ℤ + 1`). -/
noncomputable def SphereOddSubmodule (s : ℕ) : Submodule ℝ (SphereH s) :=
  LinearMap.ker ((halfTurnCLM s + ContinuousLinearMap.id ℝ (SphereH s)).toLinearMap)

/-- Type alias for the `R_π`-even `H^s(S²)` Banach/Hilbert space. -/
abbrev SphereEvenH (s : ℕ) : Type := ↥(SphereEvenSubmodule s)

/-- Type alias for the `R_π`-odd `H^s(S²)` Banach/Hilbert space. -/
abbrev SphereOddH (s : ℕ) : Type := ↥(SphereOddSubmodule s)

instance (s : ℕ) : CompleteSpace (SphereEvenH s) := by
  have hcl : IsClosed (SphereEvenSubmodule s : Set (SphereH s)) :=
    (halfTurnCLM s - ContinuousLinearMap.id ℝ (SphereH s)).isClosed_ker
  exact hcl.completeSpace_coe

instance (s : ℕ) : CompleteSpace (SphereOddH s) := by
  have hcl : IsClosed (SphereOddSubmodule s : Set (SphereH s)) :=
    (halfTurnCLM s + ContinuousLinearMap.id ℝ (SphereH s)).isClosed_ker
  exact hcl.completeSpace_coe

lemma mem_sphereEvenSubmodule_iff (s : ℕ) (u : SphereH s) :
    u ∈ SphereEvenSubmodule s ↔ halfTurnCLM s u = u := by
  simp [SphereEvenSubmodule, sub_eq_zero]

lemma mem_sphereOddSubmodule_iff (s : ℕ) (u : SphereH s) :
    u ∈ SphereOddSubmodule s ↔ halfTurnCLM s u = -u := by
  simp [SphereOddSubmodule, add_eq_zero_iff_eq_neg]

end TruthMines.SubextremalKerrHorizonGluing
