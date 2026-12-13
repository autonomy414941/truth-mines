import TruthMines.YauMinimalHypersurfaceEigenvalue.GeneralMinimalSurfaceRiemannianMeasure

/-!
# Coarea Riemannian Surface Measure, Tangential Stokes, and True Variational First Eigenvalue

Completes the pure-kernel coarea surface-integral construction on **every** closed connected
embedded minimal hypersurface `S : EmbeddedMinimalSphereHypersurface m` (`Σ^m ⊂ S^{m+1}`, `m ≥ 2`):

1. **Tubular collar regularity & `C²` warped-sigmoid coarea kernel `(coareaSigmoid, coareaBump)`**:
   - Proves the global comparison `|F̃_δ(s) - F̃_ε(s)| ≤ 2 δ₀² δ χ̃_δ(s)` for all `0 < ε ≤ δ` and
     all `s ∈ ℝ`, together with `O(δ²)` uniform decay of `χ̃_δ(s)` on `{|s| ≥ s₀ > 0}`.
2. **`C¹` product-cube mollification on `ℝ^{m+2}`**:
   - Approximates any continuous `u : ℝ^{m+2} → ℝ` uniformly on `S^{m+1}` by globally `C¹`
     functions `mollify r u`.
3. **`minimalSurfaceRiemannianIntegral S` and `trueFirstEigenvalue S`**:
   - Passes to the `δ → 0⁺` tubular coarea limit on `sphereRiemannianIntegral m` via Tietze
     extension, proving positive volume, faithfulness, tangential Stokes on `S`, and the
     variational Rayleigh-Ritz inequality and Takahashi upper bound `0 ≤ trueFirstEigenvalue S ≤ m`.
-/

set_option autoImplicit false

namespace TruthMines.YauMinimalHypersurfaceEigenvalue

open scoped BigOperators

/-! ## Section 1: Tubular Collar Width `collarHalfWidth S` and Gradient Floor `collarGradMin S` -/

lemma SurfaceIntegralFunctional.abs_eval_le {Sigma : Type*} [TopologicalSpace Sigma]
    [CompactSpace Sigma] (I : SurfaceIntegralFunctional Sigma)
    {f g : Sigma → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hfg : ∀ p : Sigma, |f p| ≤ g p) :
    |I.eval f hf| ≤ I.eval g hg := by
  rw [abs_le]
  constructor
  · have hlo : I.eval (fun p => -g p) hg.neg ≤ I.eval f hf :=
      I.mono hg.neg hf (fun p => (abs_le.mp (hfg p)).1)
    rw [I.map_neg g hg] at hlo
    exact hlo
  · exact I.mono hf hg (fun p => (abs_le.mp (hfg p)).2)

lemma pcont_comp {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {g : Y → ℝ} {h : X → Y} (hg : Continuous g) (hh : Continuous h) :
    Continuous (fun x => g (h x)) := hg.comp hh

lemma pcont_div_const {X : Type*} [TopologicalSpace X] {f : X → ℝ}
    (hf : Continuous f) (c : ℝ) :
    Continuous (fun x => f x / c) := hf.div_const c

lemma pcont_finsetProd {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∏ i ∈ s, f i x) :=
  continuous_finsetProd s hf

lemma phd_add {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t => f t + g t) (f' + g') x := hf.add hg

lemma phd_sub {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t => f t - g t) (f' - g') x := hf.sub hg

lemma phd_mul {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t => f t * g t) (f' * g x + f x * g') x := hf.mul hg

lemma phd_const_mul (c : ℝ) {f : ℝ → ℝ} {f' x : ℝ}
    (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t => c * f t) (c * f') x := hf.const_mul c

lemma phd_div_const {f : ℝ → ℝ} {f' x : ℝ}
    (hf : HasDerivAt f f' x) (c : ℝ) :
    HasDerivAt (fun t => f t / c) (f' / c) x := hf.div_const c

lemma phd_sq {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t => (f t) ^ 2) (2 * f x * f') x := by
  have h1 : (fun t => (f t) ^ 2) = (fun t => f t * f t) := by funext t; ring
  rw [h1]
  exact (phd_mul hf hf).congr_deriv (by ring)

lemma isClosed_carrierSet_of_minimal {m : ℕ} (S : EmbeddedMinimalSphereHypersurface m) :
    IsClosed S.carrierSet := by
  have hnorm_cont : Continuous (fun x : Fin (m + 2) → ℝ => vecNormSq x) :=
    continuous_finsetSum Finset.univ (fun i _ => (continuous_apply i).pow 2)
  exact (isClosed_eq hnorm_cont continuous_const).inter
    (isClosed_eq S.Phi.continuous_val continuous_const)

lemma continuous_sphereGradNormSq_ambient {m : ℕ} (Phi : TwiceDiffAmbientFunction (m + 2)) :
    Continuous (fun y : Fin (m + 2) → ℝ => vecNormSq (sphereGradientVec Phi y)) := by
  have hsG : ∀ a : Fin (m + 2), Continuous (fun y : Fin (m + 2) → ℝ => sphereGradientVec Phi y a) := by
    intro a; unfold sphereGradientVec
    exact ((continuous_apply a).comp Phi.grad_continuous).sub
      ((continuous_finsetSum Finset.univ (fun k _ =>
        ((continuous_apply k).comp Phi.grad_continuous).mul (continuous_apply k))).mul
        (continuous_apply a))
  exact continuous_vecNormSq_of_coord hsG

/-- Existence of a tubular level-set half-width `δ₀ ∈ (0, 1/2]` and positive spherical-gradient
floor `g_min > 0` such that every `p ∈ S^{m+1}` with `|Φ(p)| ≤ δ₀` satisfies
`p ∈ regularOpenSet Φ` and `g_min ≤ |∇^S Φ(p)|`. -/
lemma exists_tubular_collar_floor {m : ℕ} (S : EmbeddedMinimalSphereHypersurface m) :
    ∃ (δ₀ g_min : ℝ), 0 < δ₀ ∧ δ₀ ≤ 1 / 2 ∧ 0 < g_min ∧
      ∀ p : UnitSphere (m + 1), |S.Phi.val p.1| ≤ δ₀ →
        p.1 ∈ regularOpenSet S.Phi ∧
        g_min ≤ Real.sqrt (vecNormSq (sphereGradientVec S.Phi p.1)) := by
  let K_irreg : Set (UnitSphere (m + 1)) :=
    {p : UnitSphere (m + 1) | vecNormSq (sphereGradientVec S.Phi p.1) ≤ 0}
  have hK_closed : IsClosed K_irreg :=
    isClosed_le ((continuous_sphereGradNormSq_ambient S.Phi).comp (continuous_unitSphere_val (m + 1)))
      continuous_const
  have hK_compact : IsCompact K_irreg := hK_closed.isCompact
  have hPhi_abs_cont : Continuous (fun p : UnitSphere (m + 1) => |S.Phi.val p.1|) :=
    (S.Phi.continuous_val.comp (continuous_unitSphere_val (m + 1))).abs
  have hδ_ex : ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 / 2 ∧
      ∀ p : UnitSphere (m + 1), |S.Phi.val p.1| ≤ δ₀ → p.1 ∈ regularOpenSet S.Phi := by
    by_cases hKne : K_irreg.Nonempty
    · obtain ⟨q₀, hq₀_mem, hq₀_min⟩ := hK_compact.exists_isMinOn hKne hPhi_abs_cont.continuousOn
      have hq₀_ne : S.Phi.val q₀.1 ≠ 0 := by
        intro h0
        have hreg := S.hRegular q₀.1 q₀.2 h0
        have hle : vecNormSq (sphereGradientVec S.Phi q₀.1) ≤ 0 := hq₀_mem
        linarith
      have hq₀_pos : 0 < |S.Phi.val q₀.1| := abs_pos.mpr hq₀_ne
      let δ₀ : ℝ := min (1 / 2) (|S.Phi.val q₀.1| / 2)
      refine ⟨δ₀, lt_min (by norm_num) (half_pos hq₀_pos), min_le_left _ _, fun p hp => ?_⟩
      change 0 < vecNormSq (sphereGradientVec S.Phi p.1)
      by_contra hnot
      rw [not_lt] at hnot
      have hp_mem : p ∈ K_irreg := hnot
      have hmin_le : |S.Phi.val q₀.1| ≤ |S.Phi.val p.1| := hq₀_min hp_mem
      have hp_le : |S.Phi.val p.1| ≤ |S.Phi.val q₀.1| / 2 := le_trans hp (min_le_right _ _)
      linarith
    · refine ⟨1 / 2, by norm_num, le_refl _, fun p _ => ?_⟩
      change 0 < vecNormSq (sphereGradientVec S.Phi p.1)
      by_contra hnot
      rw [not_lt] at hnot
      exact hKne ⟨p, hnot⟩
  rcases hδ_ex with ⟨δ₀, hδ₀_pos, hδ₀_le, hδ₀_reg⟩
  let C_col : Set (UnitSphere (m + 1)) := {p : UnitSphere (m + 1) | |S.Phi.val p.1| ≤ δ₀}
  have hC_closed : IsClosed C_col := isClosed_le hPhi_abs_cont continuous_const
  have hC_compact : IsCompact C_col := hC_closed.isCompact
  obtain ⟨x₀, hx₀⟩ := S.hConnected.nonempty
  let p₀ : UnitSphere (m + 1) := ⟨x₀, hx₀.1⟩
  have hp₀_mem : p₀ ∈ C_col := by
    show |S.Phi.val x₀| ≤ δ₀
    rw [hx₀.2, abs_zero]; exact le_of_lt hδ₀_pos
  have hG_cont : Continuous (fun p : UnitSphere (m + 1) =>
      Real.sqrt (vecNormSq (sphereGradientVec S.Phi p.1))) :=
    Real.continuous_sqrt.comp
      ((continuous_sphereGradNormSq_ambient S.Phi).comp (continuous_unitSphere_val (m + 1)))
  obtain ⟨p_min, hp_min_mem, hp_min⟩ :=
    hC_compact.exists_isMinOn ⟨p₀, hp₀_mem⟩ hG_cont.continuousOn
  have hg_pos : 0 < Real.sqrt (vecNormSq (sphereGradientVec S.Phi p_min.1)) :=
    Real.sqrt_pos.mpr (hδ₀_reg p_min hp_min_mem)
  refine ⟨δ₀, Real.sqrt (vecNormSq (sphereGradientVec S.Phi p_min.1)),
    hδ₀_pos, hδ₀_le, hg_pos, fun p hp => ⟨hδ₀_reg p hp, hp_min hp⟩⟩

/-- Canonical tubular half-width `δ₀(S) ∈ (0, 1/2]` around `S.carrier`. -/
noncomputable def collarHalfWidth {m : ℕ} (S : EmbeddedMinimalSphereHypersurface m) : ℝ :=
  Classical.choose (exists_tubular_collar_floor S)

/-- Canonical positive floor `g_min(S) > 0` for `|∇^S Φ|` on `{p ∈ S^{m+1} | |Φ(p)| ≤ δ₀(S)}`. -/
noncomputable def collarGradMin {m : ℕ} (S : EmbeddedMinimalSphereHypersurface m) : ℝ :=
  Classical.choose (Classical.choose_spec (exists_tubular_collar_floor S))

lemma collarHalfWidth_spec {m : ℕ} (S : EmbeddedMinimalSphereHypersurface m) :
    0 < collarHalfWidth S ∧ collarHalfWidth S ≤ 1 / 2 ∧ 0 < collarGradMin S ∧
      ∀ p : UnitSphere (m + 1), |S.Phi.val p.1| ≤ collarHalfWidth S →
        p.1 ∈ regularOpenSet S.Phi ∧
        collarGradMin S ≤ Real.sqrt (vecNormSq (sphereGradientVec S.Phi p.1)) :=
  Classical.choose_spec (Classical.choose_spec (exists_tubular_collar_floor S))

/-! ## Section 2: `C²` Warped-Sigmoid Coarea Kernel `(coareaSigmoid, coareaBump)` -/

/-- Elementary polynomial lower bound `(v / k) ^ k ≤ Real.exp v` for all `v ≥ 0` and `k : ℕ`. -/
lemma pow_div_le_exp {v : ℝ} (hv : 0 ≤ v) (k : ℕ) :
    (v / (k : ℝ)) ^ k ≤ Real.exp v := by
  by_cases hk : k = 0
  · subst hk; rw [pow_zero]; exact Real.one_le_exp hv
  · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    have h1 : v / (k : ℝ) ≤ Real.exp (v / (k : ℝ)) := by
      have := Real.add_one_le_exp (v / (k : ℝ))
      linarith
    have hpow : (v / (k : ℝ)) ^ k ≤ (Real.exp (v / (k : ℝ))) ^ k :=
      pow_le_pow_left₀ (div_nonneg hv (le_of_lt hk_pos)) h1 k
    have hexp_pow : (Real.exp (v / (k : ℝ))) ^ k = Real.exp v := by
      rw [← Real.exp_nat_mul, mul_div_cancel₀ v (ne_of_gt hk_pos)]
    rwa [hexp_pow] at hpow

/-- Standard logistic function `σ(u) = 1 / (1 + exp(-u))` and its first two derivatives. -/
noncomputable def logisticFn (u : ℝ) : ℝ :=
  1 / (1 + Real.exp (-u))

noncomputable def logisticDeriv (u : ℝ) : ℝ :=
  Real.exp (-u) / (1 + Real.exp (-u)) ^ 2

noncomputable def logisticDeriv2 (u : ℝ) : ℝ :=
  logisticDeriv u * (1 - 2 * logisticFn u)

lemma logistic_denom_pos (u : ℝ) : 0 < 1 + Real.exp (-u) := by
  linarith [Real.exp_pos (-u)]

lemma logisticFn_bounds (u : ℝ) : 0 < logisticFn u ∧ logisticFn u < 1 := by
  unfold logisticFn
  have hd := logistic_denom_pos u
  constructor
  · exact div_pos zero_lt_one hd
  · rw [div_lt_one hd]; linarith [Real.exp_pos (-u)]

lemma logisticDeriv_eq_prod (u : ℝ) :
    logisticDeriv u = logisticFn u * (1 - logisticFn u) := by
  unfold logisticDeriv logisticFn
  have hd : 1 + Real.exp (-u) ≠ 0 := ne_of_gt (logistic_denom_pos u)
  field_simp [hd]; ring

lemma logisticDeriv_pos (u : ℝ) : 0 < logisticDeriv u := by
  rw [logisticDeriv_eq_prod]
  obtain ⟨h0, h1⟩ := logisticFn_bounds u
  nlinarith

lemma logisticDeriv_le_exp_neg_abs (u : ℝ) :
    logisticDeriv u ≤ Real.exp (-|u|) := by
  unfold logisticDeriv
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu]
    have hd : (1 : ℝ) ≤ (1 + Real.exp (-u)) ^ 2 := by nlinarith [Real.exp_pos (-u)]
    exact div_le_self (le_of_lt (Real.exp_pos (-u))) hd
  · rw [abs_of_nonpos hu, neg_neg]
    have hexp : Real.exp (-u) * Real.exp u = 1 := by
      rw [← Real.exp_add]; simp
    have h1 : Real.exp (-u) ≤ Real.exp u * (1 + Real.exp (-u)) ^ 2 := by
      have : Real.exp u * (1 + Real.exp (-u)) ^ 2 =
          Real.exp u + 2 + Real.exp (-u) := by
        calc Real.exp u * (1 + Real.exp (-u)) ^ 2
            = Real.exp u + 2 * (Real.exp (-u) * Real.exp u) +
                (Real.exp (-u) * Real.exp u) * Real.exp (-u) := by ring
          _ = Real.exp u + 2 + Real.exp (-u) := by rw [hexp]; ring
      linarith [Real.exp_pos u]
    exact (div_le_iff₀ (sq_pos_of_pos (logistic_denom_pos u))).mpr h1

lemma logisticFn_le_exp_of_nonpos {u : ℝ} (_hu : u ≤ 0) :
    logisticFn u ≤ Real.exp u := by
  unfold logisticFn
  have hexp : Real.exp (-u) * Real.exp u = 1 := by rw [← Real.exp_add]; simp
  have h1 : (1 : ℝ) ≤ Real.exp u * (1 + Real.exp (-u)) := by
    calc (1 : ℝ) ≤ Real.exp u + 1 := by linarith [Real.exp_pos u]
      _ = Real.exp u + Real.exp (-u) * Real.exp u := by rw [hexp]
      _ = Real.exp u * (1 + Real.exp (-u)) := by ring
  exact (div_le_iff₀ (logistic_denom_pos u)).mpr h1

lemma one_sub_logisticFn_eq (u : ℝ) :
    1 - logisticFn u = logisticFn (-u) := by
  unfold logisticFn
  have hd1 : 1 + Real.exp (-u) ≠ 0 := ne_of_gt (logistic_denom_pos u)
  have hd2 : 1 + Real.exp (- -u) ≠ 0 := ne_of_gt (logistic_denom_pos (-u))
  have hexp : Real.exp (-u) * Real.exp u = 1 := by rw [← Real.exp_add]; simp
  rw [neg_neg]
  have hd2' : 1 + Real.exp u ≠ 0 := by simpa using hd2
  field_simp [hd1, hd2']
  nlinarith [hexp]

lemma abs_logisticDeriv2_le (u : ℝ) :
    |logisticDeriv2 u| ≤ logisticDeriv u := by
  unfold logisticDeriv2
  rw [abs_mul, abs_of_pos (logisticDeriv_pos u)]
  obtain ⟨h0, h1⟩ := logisticFn_bounds u
  have habs : |1 - 2 * logisticFn u| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith
  nlinarith [logisticDeriv_pos u]

lemma pow_mul_exp_neg_abs_le (u : ℝ) (k : ℕ) :
    |u| ^ k * Real.exp (-|u|) ≤ (k : ℝ) ^ k := by
  have hpow := pow_div_le_exp (abs_nonneg u) k
  have hexp : Real.exp (-|u|) * Real.exp |u| = 1 := by rw [← Real.exp_add]; simp
  by_cases hk : k = 0
  · subst hk
    rw [pow_zero, pow_zero, one_mul, Real.exp_le_one_iff]
    linarith [abs_nonneg u]
  · have hk_pos : (0 : ℝ) < (k : ℝ) ^ k :=
      pow_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)) k
    rw [div_pow] at hpow
    have h1 : |u| ^ k ≤ (k : ℝ) ^ k * Real.exp |u| := by
      have := (div_le_iff₀ hk_pos).mp hpow
      linarith
    calc |u| ^ k * Real.exp (-|u|)
        ≤ ((k : ℝ) ^ k * Real.exp |u|) * Real.exp (-|u|) :=
          mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos (-|u|)))
      _ = (k : ℝ) ^ k * (Real.exp (-|u|) * Real.exp |u|) := by ring
      _ = (k : ℝ) ^ k := by rw [hexp, mul_one]

lemma hasDerivAt_logisticFn (u : ℝ) :
    HasDerivAt logisticFn (logisticDeriv u) u := by
  unfold logisticFn logisticDeriv
  have hexp_d : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-u)) u := by
    have h1 : HasDerivAt (fun x : ℝ => -x) (-1) u := (hasDerivAt_id u).neg
    have h2 := HasDerivAt.comp u (Real.hasDerivAt_exp (-u)) h1
    exact h2.congr_deriv (by ring)
  have hd1 : HasDerivAt (fun x : ℝ => 1 + Real.exp (-x)) (-Real.exp (-u)) u :=
    (phd_add (hasDerivAt_const u (1 : ℝ)) hexp_d).congr_deriv (by ring)
  have hq := (hasDerivAt_const u (1 : ℝ)).div hd1 (ne_of_gt (logistic_denom_pos u))
  exact hq.congr_deriv (by ring)

lemma hasDerivAt_logisticDeriv (u : ℝ) :
    HasDerivAt logisticDeriv (logisticDeriv2 u) u := by
  have hprod : logisticDeriv = fun x => logisticFn x * (1 - logisticFn x) := by
    funext x; exact logisticDeriv_eq_prod x
  rw [hprod]
  have hd1 := hasDerivAt_logisticFn u
  have hd2 : HasDerivAt (fun x => 1 - logisticFn x) (-logisticDeriv u) u :=
    (phd_sub (hasDerivAt_const u (1 : ℝ)) hd1).congr_deriv (by ring)
  refine (phd_mul hd1 hd2).congr_deriv ?_
  unfold logisticDeriv2
  ring

lemma continuous_logisticFn : Continuous logisticFn :=
  continuous_iff_continuousAt.mpr (fun u => (hasDerivAt_logisticFn u).continuousAt)

lemma continuous_logisticDeriv : Continuous logisticDeriv :=
  continuous_iff_continuousAt.mpr (fun u => (hasDerivAt_logisticDeriv u).continuousAt)

lemma continuous_logisticDeriv2 : Continuous logisticDeriv2 :=
  continuous_logisticDeriv.mul (continuous_const.sub (continuous_const.mul continuous_logisticFn))

lemma logisticFn_mono {u v : ℝ} (huv : u ≤ v) :
    logisticFn u ≤ logisticFn v := by
  unfold logisticFn
  have h1 : Real.exp (-v) ≤ Real.exp (-u) := Real.exp_le_exp.mpr (by linarith)
  exact one_div_le_one_div_of_le (logistic_denom_pos v) (by linarith)

/-- Global comparison `|σ(τ / δ) - σ(τ / ε)| ≤ 2 * σ'(τ / δ)` for all `0 < ε ≤ δ` and `τ ∈ ℝ`. -/
lemma abs_logisticFn_scale_sub_le {ε δ : ℝ} (hε : 0 < ε) (hεδ : ε ≤ δ) (τ : ℝ) :
    |logisticFn (τ / δ) - logisticFn (τ / ε)| ≤ 2 * logisticDeriv (τ / δ) := by
  have hδ : 0 < δ := lt_of_lt_of_le hε hεδ
  rcases le_total 0 τ with hτ | hτ
  · have hle_arg : τ / δ ≤ τ / ε :=
      div_le_div_of_nonneg_left hτ hε hεδ
    have hmono := logisticFn_mono hle_arg
    obtain ⟨_, hlt1⟩ := logisticFn_bounds (τ / ε)
    have hge_half : (1 / 2 : ℝ) ≤ logisticFn (τ / δ) := by
      have h0 : logisticFn 0 = 1 / 2 := by unfold logisticFn; simp; norm_num
      rw [← h0]; exact logisticFn_mono (div_nonneg hτ (le_of_lt hδ))
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hmono), logisticDeriv_eq_prod]
    obtain ⟨_, hlt_δ⟩ := logisticFn_bounds (τ / δ)
    nlinarith
  · have hle_arg : τ / ε ≤ τ / δ := by
      have : (-τ) / δ ≤ (-τ) / ε := div_le_div_of_nonneg_left (by linarith) hε hεδ
      linarith [neg_div δ τ, neg_div ε τ]
    have hmono := logisticFn_mono hle_arg
    obtain ⟨hgt0, _⟩ := logisticFn_bounds (τ / ε)
    have hle_half : logisticFn (τ / δ) ≤ 1 / 2 := by
      have h0 : logisticFn 0 = 1 / 2 := by unfold logisticFn; simp; norm_num
      rw [← h0]; exact logisticFn_mono (div_nonpos_of_nonpos_of_nonneg hτ (le_of_lt hδ))
    rw [abs_of_nonneg (sub_nonneg.mpr hmono), logisticDeriv_eq_prod]
    obtain ⟨hgt_δ, _⟩ := logisticFn_bounds (τ / δ)
    nlinarith

/-- Warped coordinate `τ(s) = s / (δ₀² - s²)` and its first two derivatives on `(-δ₀, δ₀)`. -/
noncomputable def collarWarp (δ₀ s : ℝ) : ℝ :=
  s / (δ₀ ^ 2 - s ^ 2)

noncomputable def collarWarpDeriv (δ₀ s : ℝ) : ℝ :=
  (δ₀ ^ 2 + s ^ 2) / (δ₀ ^ 2 - s ^ 2) ^ 2

noncomputable def collarWarpDeriv2 (δ₀ s : ℝ) : ℝ :=
  2 * s * (3 * δ₀ ^ 2 + s ^ 2) / (δ₀ ^ 2 - s ^ 2) ^ 3

/-- Compactly transitioned `C²` warped-sigmoid step function `F̃_δ(s)` equal to `0` on `(-∞, -δ₀]`
and `1` on `[δ₀, ∞)`. -/
noncomputable def coareaSigmoid (δ₀ δ s : ℝ) : ℝ :=
  if s ≤ -δ₀ then 0
  else if δ₀ ≤ s then 1
  else logisticFn (collarWarp δ₀ s / δ)

/-- Compactly supported `C¹` coarea approximate delta `χ̃_δ(s) = F̃_δ'(s)` supported in `[-δ₀, δ₀]`. -/
noncomputable def coareaBump (δ₀ δ s : ℝ) : ℝ :=
  if |s| < δ₀ then (1 / δ) * logisticDeriv (collarWarp δ₀ s / δ) * collarWarpDeriv δ₀ s else 0

/-- Continuous derivative `χ̃_δ'(s) = F̃_δ''(s)` supported in `[-δ₀, δ₀]`. -/
noncomputable def coareaBumpDeriv (δ₀ δ s : ℝ) : ℝ :=
  if |s| < δ₀ then
    (1 / δ ^ 2) * logisticDeriv2 (collarWarp δ₀ s / δ) * (collarWarpDeriv δ₀ s) ^ 2 +
      (1 / δ) * logisticDeriv (collarWarp δ₀ s / δ) * collarWarpDeriv2 δ₀ s
  else 0

lemma collarWarp_denom_pos {δ₀ s : ℝ} (hs : |s| < δ₀) :
    0 < δ₀ ^ 2 - s ^ 2 := by
  have h1 : s ^ 2 < δ₀ ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_pos (lt_of_le_of_lt (abs_nonneg s) hs)])
  linarith

lemma hasDerivAt_collarWarp {δ₀ s : ℝ} (hs : |s| < δ₀) :
    HasDerivAt (collarWarp δ₀) (collarWarpDeriv δ₀ s) s := by
  unfold collarWarp collarWarpDeriv
  have h2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * s) s := by
    simpa [mul_one] using phd_sq (hasDerivAt_id' s)
  have hd_denom : HasDerivAt (fun x : ℝ => δ₀ ^ 2 - x ^ 2) (-(2 * s)) s :=
    (phd_sub (hasDerivAt_const s (δ₀ ^ 2)) h2).congr_deriv (by ring)
  have hne : δ₀ ^ 2 - s ^ 2 ≠ 0 := ne_of_gt (collarWarp_denom_pos hs)
  refine ((hasDerivAt_id' s).div hd_denom hne).congr_deriv ?_
  field_simp [hne]; ring

lemma hasDerivAt_collarWarpDeriv {δ₀ s : ℝ} (hs : |s| < δ₀) :
    HasDerivAt (collarWarpDeriv δ₀) (collarWarpDeriv2 δ₀ s) s := by
  unfold collarWarpDeriv collarWarpDeriv2
  have h2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * s) s := by
    simpa [mul_one] using phd_sq (hasDerivAt_id' s)
  have hd_num : HasDerivAt (fun x : ℝ => δ₀ ^ 2 + x ^ 2) (2 * s) s :=
    (phd_add (hasDerivAt_const s (δ₀ ^ 2)) h2).congr_deriv (by ring)
  have hd_base : HasDerivAt (fun x : ℝ => δ₀ ^ 2 - x ^ 2) (-(2 * s)) s :=
    (phd_sub (hasDerivAt_const s (δ₀ ^ 2)) h2).congr_deriv (by ring)
  have hd_denom : HasDerivAt (fun x : ℝ => (δ₀ ^ 2 - x ^ 2) ^ 2)
      (2 * (δ₀ ^ 2 - s ^ 2) * (-(2 * s))) s :=
    phd_sq hd_base
  have hpos := collarWarp_denom_pos hs
  have hne2 : (δ₀ ^ 2 - s ^ 2) ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hpos)
  have hne1 : δ₀ ^ 2 - s ^ 2 ≠ 0 := ne_of_gt hpos
  refine (hd_num.div hd_denom hne2).congr_deriv ?_
  have hpow4 : ((δ₀ ^ 2 - s ^ 2) ^ 2) ^ 2 = (δ₀ ^ 2 - s ^ 2) * (δ₀ ^ 2 - s ^ 2) ^ 3 := by ring
  rw [hpow4]
  field_simp [hne1]
  ring

lemma coareaBump_nonneg {δ₀ δ : ℝ} (hδ : 0 < δ) (s : ℝ) :
    0 ≤ coareaBump δ₀ δ s := by
  unfold coareaBump
  split_ifs with hs
  · have hw : 0 ≤ collarWarpDeriv δ₀ s := by
      unfold collarWarpDeriv; positivity
    exact mul_nonneg (mul_nonneg (by positivity) (le_of_lt (logisticDeriv_pos _))) hw
  · exact le_refl 0

lemma coareaBump_zero_val {δ₀ δ : ℝ} (hδ₀ : 0 < δ₀) :
    coareaBump δ₀ δ 0 = 1 / (4 * δ * δ₀ ^ 2) := by
  unfold coareaBump
  rw [abs_zero, if_pos hδ₀]
  have hw0 : collarWarp δ₀ 0 = 0 := by unfold collarWarp; simp
  have hwd0 : collarWarpDeriv δ₀ 0 = 1 / δ₀ ^ 2 := by
    unfold collarWarpDeriv
    have hne : δ₀ ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hδ₀)
    field_simp [hne]; ring
  have hld0 : logisticDeriv 0 = 1 / 4 := by
    unfold logisticDeriv; simp; norm_num
  rw [hw0, zero_div, hld0, hwd0]
  ring

lemma coareaBump_eq_zero_of_ge {δ₀ δ s : ℝ} (hs : δ₀ ≤ |s|) :
    coareaBump δ₀ δ s = 0 := by
  unfold coareaBump
  rw [if_neg (not_lt.mpr hs)]

lemma coareaBumpDeriv_eq_zero_of_ge {δ₀ δ s : ℝ} (hs : δ₀ ≤ |s|) :
    coareaBumpDeriv δ₀ δ s = 0 := by
  unfold coareaBumpDeriv
  rw [if_neg (not_lt.mpr hs)]

lemma coareaSigmoid_sub_eq_zero_of_ge {δ₀ δ ε s : ℝ} (hδ₀ : 0 < δ₀) (hs : δ₀ ≤ |s|) :
    coareaSigmoid δ₀ δ s - coareaSigmoid δ₀ ε s = 0 := by
  unfold coareaSigmoid
  rcases le_abs.mp hs with hpos | hneg
  · have hnot : ¬ (s ≤ -δ₀) := by linarith
    simp [hnot, hpos]
  · have hle : s ≤ -δ₀ := by linarith
    simp [hle]

/-- **Master Global Coarea Sigmoid-to-Bump Inequality**:
For every `0 < δ₀`, `0 < ε ≤ δ`, and `s ∈ ℝ`,
`|F̃_δ(s) - F̃_ε(s)| ≤ 2 * δ₀^2 * δ * χ̃_δ(s)`. -/
theorem abs_coareaSigmoid_sub_le {δ₀ ε δ : ℝ}
    (hδ₀ : 0 < δ₀) (hε : 0 < ε) (hεδ : ε ≤ δ) (s : ℝ) :
    |coareaSigmoid δ₀ δ s - coareaSigmoid δ₀ ε s| ≤
      2 * δ₀ ^ 2 * δ * coareaBump δ₀ δ s := by
  have hδ : 0 < δ := lt_of_lt_of_le hε hεδ
  by_cases hs : |s| < δ₀
  · have hs_bounds := abs_lt.mp hs
    have hnot1 : ¬ (s ≤ -δ₀) := by linarith [hs_bounds.1]
    have hnot2 : ¬ (δ₀ ≤ s) := by linarith [hs_bounds.2]
    unfold coareaSigmoid coareaBump
    rw [if_neg hnot1, if_neg hnot2, if_neg hnot1, if_neg hnot2, if_pos hs]
    have hlog := abs_logisticFn_scale_sub_le hε hεδ (collarWarp δ₀ s)
    have hw_lower : 1 ≤ δ₀ ^ 2 * collarWarpDeriv δ₀ s := by
      unfold collarWarpDeriv
      have hpos := collarWarp_denom_pos hs
      rw [mul_div_assoc', le_div_iff₀ (sq_pos_of_pos hpos)]
      have hle_d : δ₀ ^ 2 - s ^ 2 ≤ δ₀ ^ 2 := by nlinarith [sq_nonneg s]
      have hsq_le : (δ₀ ^ 2 - s ^ 2) ^ 2 ≤ (δ₀ ^ 2) ^ 2 :=
        pow_le_pow_left₀ (le_of_lt hpos) hle_d 2
      nlinarith [sq_nonneg s, sq_nonneg δ₀]
    have hld_pos := logisticDeriv_pos (collarWarp δ₀ s / δ)
    have hδ_ne : δ ≠ 0 := ne_of_gt hδ
    have hprod :
        2 * logisticDeriv (collarWarp δ₀ s / δ) ≤
          2 * δ₀ ^ 2 * δ * ((1 / δ) * logisticDeriv (collarWarp δ₀ s / δ) * collarWarpDeriv δ₀ s) := by
      have : 2 * δ₀ ^ 2 * δ * ((1 / δ) * logisticDeriv (collarWarp δ₀ s / δ) * collarWarpDeriv δ₀ s) =
          (2 * logisticDeriv (collarWarp δ₀ s / δ)) * (δ₀ ^ 2 * collarWarpDeriv δ₀ s) := by
        calc 2 * δ₀ ^ 2 * δ * ((1 / δ) * logisticDeriv (collarWarp δ₀ s / δ) * collarWarpDeriv δ₀ s)
            = (δ * (1 / δ)) * (2 * logisticDeriv (collarWarp δ₀ s / δ)) * (δ₀ ^ 2 * collarWarpDeriv δ₀ s) := by ring
          _ = (2 * logisticDeriv (collarWarp δ₀ s / δ)) * (δ₀ ^ 2 * collarWarpDeriv δ₀ s) := by
              rw [mul_one_div_cancel hδ_ne, one_mul]
      rw [this]
      nlinarith
    exact le_trans hlog hprod
  · rw [not_lt] at hs
    rw [coareaSigmoid_sub_eq_zero_of_ge hδ₀ hs, abs_zero]
    have hnn := coareaBump_nonneg (δ₀ := δ₀) hδ s
    positivity

private lemma warped_boundary_decay_bounds {δ₀ δ : ℝ} (hδ₀ : 0 < δ₀) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ s : ℝ, δ₀ / 2 ≤ |s| → |s| < δ₀ →
        (s < 0 → |coareaSigmoid δ₀ δ s| ≤ C * (δ₀ ^ 2 - s ^ 2) ^ 2) ∧
        (0 < s → |coareaSigmoid δ₀ δ s - 1| ≤ C * (δ₀ ^ 2 - s ^ 2) ^ 2) ∧
        |coareaBump δ₀ δ s| ≤ C * (δ₀ ^ 2 - s ^ 2) ^ 2 ∧
        |coareaBumpDeriv δ₀ δ s| ≤ C * (δ₀ ^ 2 - s ^ 2) := by
  let R0 : ℝ := 2 * δ / δ₀
  generalize hR_def : R0 = R
  have hR_val : R = 2 * δ / δ₀ := hR_def.symm
  have hR_pos : 0 < R := by rw [hR_val]; positivity
  let C1 : ℝ := (4 : ℝ) ^ 4 * R ^ 2
  let C2 : ℝ := (1 / δ) * (4 : ℝ) ^ 4 * (2 * δ₀ ^ 2) * R ^ 4
  let C3 : ℝ := (1 / δ ^ 2) * (6 : ℝ) ^ 6 * (4 * δ₀ ^ 4) * R ^ 6 * (1 + δ₀ ^ 2)
  let C4 : ℝ := (1 / δ) * (6 : ℝ) ^ 6 * (8 * δ₀ ^ 3) * R ^ 5 * (1 + δ₀ ^ 2)
  have hC1_nn : 0 ≤ C1 := by dsimp [C1]; positivity
  have hC2_nn : 0 ≤ C2 := by dsimp [C2]; positivity
  have hC3_nn : 0 ≤ C3 := by dsimp [C3]; positivity
  have hC4_nn : 0 ≤ C4 := by dsimp [C4]; positivity
  let C : ℝ := 1 + C1 + C2 + C3 + C4
  have hC_pos : 0 < C := by dsimp [C]; linarith
  have hC1_le : C1 ≤ C := by dsimp [C]; linarith
  have hC2_le : C2 ≤ C := by dsimp [C]; linarith
  have hC34_le : C3 + C4 ≤ C := by dsimp [C]; linarith
  refine ⟨C, hC_pos, ?_⟩
  intro s hs_lo hs_hi
  have hs_bounds := abs_lt.mp hs_hi
  have hnot1 : ¬ (s ≤ -δ₀) := by linarith [hs_bounds.1]
  have hnot2 : ¬ (δ₀ ≤ s) := by linarith [hs_bounds.2]
  have hD_pos : 0 < δ₀ ^ 2 - s ^ 2 := collarWarp_denom_pos hs_hi
  have hD_le : δ₀ ^ 2 - s ^ 2 ≤ δ₀ ^ 2 := by nlinarith [sq_nonneg s]
  generalize hD_def : δ₀ ^ 2 - s ^ 2 = D
  rw [hD_def] at hD_pos hD_le
  let u : ℝ := collarWarp δ₀ s / δ
  have hu_inv : D⁻¹ ≤ R * |u| := by
    have habs_u : |u| = |s| / (D * δ) := by
      dsimp [u]; unfold collarWarp
      rw [hD_def, div_div, abs_div, abs_of_pos (mul_pos hD_pos hδ)]
    have h1 : (δ₀ / 2) / (D * δ) ≤ |u| := by
      rw [habs_u]
      exact div_le_div_of_nonneg_right hs_lo (le_of_lt (mul_pos hD_pos hδ))
    have h2 : D⁻¹ = R * ((δ₀ / 2) / (D * δ)) := by
      rw [hR_val]
      have hD_ne : D ≠ 0 := ne_of_gt hD_pos
      have hδ_ne : δ ≠ 0 := ne_of_gt hδ
      have hδ₀_ne : δ₀ ≠ 0 := ne_of_gt hδ₀
      field_simp [hD_ne, hδ_ne, hδ₀_ne]
    rw [h2]
    exact mul_le_mul_of_nonneg_left h1 (le_of_lt hR_pos)
  have hu_pos : 0 < |u| := by
    have : 0 < D⁻¹ := inv_pos.mpr hD_pos
    nlinarith
  have hD_inv_pow : ∀ k : ℕ, 1 ≤ k → (|u| ^ k)⁻¹ ≤ R ^ k * D ^ k := by
    intro k _
    have hp : (D⁻¹) ^ k ≤ (R * |u|) ^ k :=
      pow_le_pow_left₀ (le_of_lt (inv_pos.mpr hD_pos)) hu_inv k
    rw [inv_pow, mul_pow] at hp
    have hDk_pos : 0 < D ^ k := pow_pos hD_pos k
    have huk_pos : 0 < |u| ^ k := pow_pos hu_pos k
    rw [inv_eq_one_div, div_le_iff₀ huk_pos]
    have hmul := mul_le_mul_of_nonneg_right hp (le_of_lt hDk_pos)
    rw [inv_mul_cancel₀ (ne_of_gt hDk_pos)] at hmul
    linarith [show R ^ k * |u| ^ k * D ^ k = R ^ k * D ^ k * |u| ^ k by ring]
  have hexp_D2 : Real.exp (-|u|) ≤ C1 * D ^ 2 := by
    have h2 : Real.exp (-|u|) ≤ (4 : ℝ) ^ 4 * (|u| ^ 2)⁻¹ := by
      have := pow_mul_exp_neg_abs_le u 2
      have h16 : (2 : ℝ) ^ 2 ≤ (4 : ℝ) ^ 4 := by norm_num
      have hle := le_trans this h16
      have hdiv := (le_div_iff₀' (pow_pos hu_pos 2)).mpr hle
      rwa [div_eq_mul_inv] at hdiv
    have hd2 := hD_inv_pow 2 (by omega)
    calc Real.exp (-|u|) ≤ (4 : ℝ) ^ 4 * (|u| ^ 2)⁻¹ := h2
      _ ≤ (4 : ℝ) ^ 4 * (R ^ 2 * D ^ 2) := mul_le_mul_of_nonneg_left hd2 (by norm_num)
      _ = C1 * D ^ 2 := by dsimp [C1]; ring
  have hexp_D4 : Real.exp (-|u|) ≤ (4 : ℝ) ^ 4 * R ^ 4 * D ^ 4 := by
    have h4 : Real.exp (-|u|) ≤ (4 : ℝ) ^ 4 * (|u| ^ 4)⁻¹ := by
      have hdiv := (le_div_iff₀' (pow_pos hu_pos 4)).mpr (pow_mul_exp_neg_abs_le u 4)
      rwa [div_eq_mul_inv] at hdiv
    have hd4 := hD_inv_pow 4 (by omega)
    calc Real.exp (-|u|) ≤ (4 : ℝ) ^ 4 * (|u| ^ 4)⁻¹ := h4
      _ ≤ (4 : ℝ) ^ 4 * (R ^ 4 * D ^ 4) := mul_le_mul_of_nonneg_left hd4 (by norm_num)
      _ = (4 : ℝ) ^ 4 * R ^ 4 * D ^ 4 := by ring
  have hexp_D6 : Real.exp (-|u|) ≤ (6 : ℝ) ^ 6 * R ^ 6 * D ^ 6 := by
    have h6 : Real.exp (-|u|) ≤ (6 : ℝ) ^ 6 * (|u| ^ 6)⁻¹ := by
      have hdiv := (le_div_iff₀' (pow_pos hu_pos 6)).mpr (pow_mul_exp_neg_abs_le u 6)
      rwa [div_eq_mul_inv] at hdiv
    have hd6 := hD_inv_pow 6 (by omega)
    calc Real.exp (-|u|) ≤ (6 : ℝ) ^ 6 * (|u| ^ 6)⁻¹ := h6
      _ ≤ (6 : ℝ) ^ 6 * (R ^ 6 * D ^ 6) := mul_le_mul_of_nonneg_left hd6 (by norm_num)
      _ = (6 : ℝ) ^ 6 * R ^ 6 * D ^ 6 := by ring
  have hexp_D5 : Real.exp (-|u|) ≤ (6 : ℝ) ^ 6 * R ^ 5 * D ^ 5 := by
    have h5 : Real.exp (-|u|) ≤ (6 : ℝ) ^ 6 * (|u| ^ 5)⁻¹ := by
      have := pow_mul_exp_neg_abs_le u 5
      have h56 : (5 : ℝ) ^ 5 ≤ (6 : ℝ) ^ 6 := by norm_num
      have hdiv := (le_div_iff₀' (pow_pos hu_pos 5)).mpr (le_trans this h56)
      rwa [div_eq_mul_inv] at hdiv
    have hd5 := hD_inv_pow 5 (by omega)
    calc Real.exp (-|u|) ≤ (6 : ℝ) ^ 6 * (|u| ^ 5)⁻¹ := h5
      _ ≤ (6 : ℝ) ^ 6 * (R ^ 5 * D ^ 5) := mul_le_mul_of_nonneg_left hd5 (by norm_num)
      _ = (6 : ℝ) ^ 6 * R ^ 5 * D ^ 5 := by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hs_neg
    have hcs : coareaSigmoid δ₀ δ s = logisticFn u := by
      unfold coareaSigmoid; simp [hnot1, hnot2, u]
    rw [hcs, abs_of_pos (logisticFn_bounds u).1]
    have hu_neg : u ≤ 0 := by
      dsimp [u]; unfold collarWarp
      rw [hD_def]
      exact div_nonpos_of_nonpos_of_nonneg
        (div_nonpos_of_nonpos_of_nonneg (le_of_lt hs_neg) (le_of_lt hD_pos)) (le_of_lt hδ)
    have h1 : logisticFn u ≤ Real.exp (-|u|) := by
      rw [abs_of_nonpos hu_neg, neg_neg]
      exact logisticFn_le_exp_of_nonpos hu_neg
    exact le_trans (le_trans h1 hexp_D2) (mul_le_mul_of_nonneg_right hC1_le (sq_nonneg D))
  · intro hs_pos
    have hcs : coareaSigmoid δ₀ δ s = logisticFn u := by
      unfold coareaSigmoid; simp [hnot1, hnot2, u]
    rw [hcs]
    have hu_pos' : 0 ≤ u := by
      dsimp [u]; rw [collarWarp, hD_def]
      exact div_nonneg (div_nonneg (le_of_lt hs_pos) (le_of_lt hD_pos)) (le_of_lt hδ)
    have hsub : |logisticFn u - 1| = logisticFn (-u) := by
      rw [abs_sub_comm, abs_of_pos (by linarith [(logisticFn_bounds u).2]), one_sub_logisticFn_eq]
    rw [hsub]
    have h1 : logisticFn (-u) ≤ Real.exp (-|u|) := by
      rw [abs_of_nonneg hu_pos']
      exact logisticFn_le_exp_of_nonpos (by linarith)
    exact le_trans (le_trans h1 hexp_D2) (mul_le_mul_of_nonneg_right hC1_le (sq_nonneg D))
  · have hcb : coareaBump δ₀ δ s = (1 / δ) * logisticDeriv u * collarWarpDeriv δ₀ s := by
      unfold coareaBump; simp [hs_hi, u]
    rw [hcb]
    have hwd_le : |collarWarpDeriv δ₀ s| ≤ 2 * δ₀ ^ 2 / D ^ 2 := by
      unfold collarWarpDeriv; rw [hD_def]
      rw [abs_of_nonneg (by positivity)]
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg D)
      have hs2 : s ^ 2 ≤ δ₀ ^ 2 := by nlinarith [hs_bounds.1, hs_bounds.2]
      linarith
    rw [abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr hδ), abs_of_pos (logisticDeriv_pos u)]
    have hld := le_trans (logisticDeriv_le_exp_neg_abs u) hexp_D4
    have hprod :
        (1 / δ) * logisticDeriv u * |collarWarpDeriv δ₀ s| ≤
          (1 / δ) * ((4 : ℝ) ^ 4 * R ^ 4 * D ^ 4) * (2 * δ₀ ^ 2 / D ^ 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hld (le_of_lt (one_div_pos.mpr hδ)))
        hwd_le (abs_nonneg _) (by positivity)
    have hsimp :
        (1 / δ) * ((4 : ℝ) ^ 4 * R ^ 4 * D ^ 4) * (2 * δ₀ ^ 2 / D ^ 2) = C2 * D ^ 2 := by
      dsimp [C2]
      have hD2_ne : D ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hD_pos)
      calc (1 / δ) * ((4 : ℝ) ^ 4 * R ^ 4 * D ^ 4) * (2 * δ₀ ^ 2 / D ^ 2)
          = ((1 / δ) * (4 : ℝ) ^ 4 * (2 * δ₀ ^ 2) * R ^ 4 * D ^ 2) * (D ^ 2 / D ^ 2) := by ring
        _ = ((1 / δ) * (4 : ℝ) ^ 4 * (2 * δ₀ ^ 2) * R ^ 4) * D ^ 2 := by
            rw [div_self hD2_ne]; ring
    rw [hsimp] at hprod
    exact le_trans hprod (mul_le_mul_of_nonneg_right hC2_le (sq_nonneg D))
  · have hcbd : coareaBumpDeriv δ₀ δ s =
        (1 / δ ^ 2) * logisticDeriv2 u * (collarWarpDeriv δ₀ s) ^ 2 +
          (1 / δ) * logisticDeriv u * collarWarpDeriv2 δ₀ s := by
      unfold coareaBumpDeriv; simp [hs_hi, u]
    rw [hcbd]
    have hs2 : s ^ 2 ≤ δ₀ ^ 2 := by nlinarith [hs_bounds.1, hs_bounds.2]
    have hwd2_le : (collarWarpDeriv δ₀ s) ^ 2 ≤ 4 * δ₀ ^ 4 / D ^ 4 := by
      unfold collarWarpDeriv; rw [hD_def]
      rw [div_pow]
      have hnum : (δ₀ ^ 2 + s ^ 2) ^ 2 ≤ 4 * δ₀ ^ 4 := by nlinarith [sq_nonneg δ₀, sq_nonneg s]
      have hd4 : (D ^ 2) ^ 2 = D ^ 4 := by ring
      rw [hd4]
      exact div_le_div_of_nonneg_right hnum (by positivity)
    have hwdd_le : |collarWarpDeriv2 δ₀ s| ≤ 8 * δ₀ ^ 3 / D ^ 3 := by
      unfold collarWarpDeriv2; rw [hD_def]
      rw [abs_div, abs_of_pos (pow_pos hD_pos 3)]
      refine div_le_div_of_nonneg_right ?_ (le_of_lt (pow_pos hD_pos 3))
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos (by positivity : 0 < 3 * δ₀ ^ 2 + s ^ 2)]
      have habs_s : |s| ≤ δ₀ := le_of_lt hs_hi
      nlinarith [abs_nonneg s]
    have htri := abs_add_le
      ((1 / δ ^ 2) * logisticDeriv2 u * (collarWarpDeriv δ₀ s) ^ 2)
      ((1 / δ) * logisticDeriv u * collarWarpDeriv2 δ₀ s)
    have hD2_le : D ^ 2 ≤ (1 + δ₀ ^ 2) * D := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (by linarith [hD_le]) (le_of_lt hD_pos)
    have ht1 :
        |(1 / δ ^ 2) * logisticDeriv2 u * (collarWarpDeriv δ₀ s) ^ 2| ≤ C3 * D := by
      rw [abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr (sq_pos_of_pos hδ)),
        abs_of_nonneg (sq_nonneg (collarWarpDeriv δ₀ s))]
      have hld2 := le_trans (abs_logisticDeriv2_le u)
        (le_trans (logisticDeriv_le_exp_neg_abs u) hexp_D6)
      have h1 : (1 / δ ^ 2) * |logisticDeriv2 u| * (collarWarpDeriv δ₀ s) ^ 2 ≤
          (1 / δ ^ 2) * ((6 : ℝ) ^ 6 * R ^ 6 * D ^ 6) * (4 * δ₀ ^ 4 / D ^ 4) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hld2 (by positivity))
          hwd2_le (sq_nonneg _) (by positivity)
      have hD4_ne : D ^ 4 ≠ 0 := ne_of_gt (pow_pos hD_pos 4)
      have hsimp :
          (1 / δ ^ 2) * ((6 : ℝ) ^ 6 * R ^ 6 * D ^ 6) * (4 * δ₀ ^ 4 / D ^ 4) =
            ((1 / δ ^ 2) * (6 : ℝ) ^ 6 * (4 * δ₀ ^ 4) * R ^ 6) * D ^ 2 := by
        calc (1 / δ ^ 2) * ((6 : ℝ) ^ 6 * R ^ 6 * D ^ 6) * (4 * δ₀ ^ 4 / D ^ 4)
            = ((1 / δ ^ 2) * (6 : ℝ) ^ 6 * (4 * δ₀ ^ 4) * R ^ 6 * D ^ 2) * (D ^ 4 / D ^ 4) := by ring
          _ = ((1 / δ ^ 2) * (6 : ℝ) ^ 6 * (4 * δ₀ ^ 4) * R ^ 6) * D ^ 2 := by
              rw [div_self hD4_ne]; ring
      rw [hsimp] at h1
      have hK_nn : 0 ≤ (1 / δ ^ 2) * (6 : ℝ) ^ 6 * (4 * δ₀ ^ 4) * R ^ 6 := by positivity
      calc (1 / δ ^ 2) * |logisticDeriv2 u| * (collarWarpDeriv δ₀ s) ^ 2
          ≤ ((1 / δ ^ 2) * (6 : ℝ) ^ 6 * (4 * δ₀ ^ 4) * R ^ 6) * ((1 + δ₀ ^ 2) * D) :=
            le_trans h1 (mul_le_mul_of_nonneg_left hD2_le hK_nn)
        _ = C3 * D := by dsimp [C3]; ring
    have ht2 :
        |(1 / δ) * logisticDeriv u * collarWarpDeriv2 δ₀ s| ≤ C4 * D := by
      rw [abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr hδ),
        abs_of_pos (logisticDeriv_pos u)]
      have hld := le_trans (logisticDeriv_le_exp_neg_abs u) hexp_D5
      have h1 : (1 / δ) * logisticDeriv u * |collarWarpDeriv2 δ₀ s| ≤
          (1 / δ) * ((6 : ℝ) ^ 6 * R ^ 5 * D ^ 5) * (8 * δ₀ ^ 3 / D ^ 3) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hld (by positivity))
          hwdd_le (abs_nonneg _) (by positivity)
      have hD3_ne : D ^ 3 ≠ 0 := ne_of_gt (pow_pos hD_pos 3)
      have hsimp :
          (1 / δ) * ((6 : ℝ) ^ 6 * R ^ 5 * D ^ 5) * (8 * δ₀ ^ 3 / D ^ 3) =
            ((1 / δ) * (6 : ℝ) ^ 6 * (8 * δ₀ ^ 3) * R ^ 5) * D ^ 2 := by
        calc (1 / δ) * ((6 : ℝ) ^ 6 * R ^ 5 * D ^ 5) * (8 * δ₀ ^ 3 / D ^ 3)
            = ((1 / δ) * (6 : ℝ) ^ 6 * (8 * δ₀ ^ 3) * R ^ 5 * D ^ 2) * (D ^ 3 / D ^ 3) := by ring
          _ = ((1 / δ) * (6 : ℝ) ^ 6 * (8 * δ₀ ^ 3) * R ^ 5) * D ^ 2 := by
              rw [div_self hD3_ne]; ring
      rw [hsimp] at h1
      have hK_nn : 0 ≤ (1 / δ) * (6 : ℝ) ^ 6 * (8 * δ₀ ^ 3) * R ^ 5 := by positivity
      calc (1 / δ) * logisticDeriv u * |collarWarpDeriv2 δ₀ s|
          ≤ ((1 / δ) * (6 : ℝ) ^ 6 * (8 * δ₀ ^ 3) * R ^ 5) * ((1 + δ₀ ^ 2) * D) :=
            le_trans h1 (mul_le_mul_of_nonneg_left hD2_le hK_nn)
        _ = C4 * D := by dsimp [C4]; ring
    have hCD : (C3 + C4) * D ≤ C * D := mul_le_mul_of_nonneg_right hC34_le (le_of_lt hD_pos)
    linarith

/-- Helper turning a quadratic decay bound `|f(x₀ + t) - f(x₀)| ≤ M * t²` near `t = 0` into
`HasDerivAt f 0 x₀`. -/
lemma hasDerivAt_zero_of_sq_bound {f : ℝ → ℝ} {x₀ r M : ℝ}
    (hr : 0 < r) (hM : 0 ≤ M)
    (hbound : ∀ t : ℝ, |t| < r → |f (x₀ + t) - f x₀| ≤ M * t ^ 2) :
    HasDerivAt f 0 x₀ := by
  rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhds]
  intro ε hε
  let η : ℝ := min r (ε / (M + 1))
  have hη : 0 < η := lt_min hr (div_pos hε (by linarith))
  have hmem : Metric.ball (0 : ℝ) η ∈ nhdsWithin (0 : ℝ) ({0}ᶜ) :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hη)
  filter_upwards [hmem, self_mem_nhdsWithin] with t ht ht_ne
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
  rw [Real.dist_eq, sub_zero, smul_eq_mul, abs_mul]
  have ht_r : |t| < r := lt_of_lt_of_le ht (min_le_left _ _)
  have ht_ε : |t| < ε / (M + 1) := lt_of_lt_of_le ht (min_le_right _ _)
  have ht_pos : 0 < |t| := abs_pos.mpr ht_ne
  have hb := hbound t ht_r
  calc |t⁻¹| * |f (x₀ + t) - f x₀|
      = |t|⁻¹ * |f (x₀ + t) - f x₀| := by rw [abs_inv]
    _ ≤ |t|⁻¹ * (M * t ^ 2) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = M * |t| := by
        have : t ^ 2 = |t| * |t| := by rw [← sq_abs, sq]
        rw [this]; field_simp [ne_of_gt ht_pos]
    _ ≤ (M + 1) * |t| := by nlinarith
    _ < (M + 1) * (ε / (M + 1)) := mul_lt_mul_of_pos_left ht_ε (by linarith)
    _ = ε := mul_div_cancel₀ ε (by linarith)

theorem hasDerivAt_coareaSigmoid {δ₀ δ : ℝ} (hδ₀ : 0 < δ₀) (hδ : 0 < δ) (s : ℝ) :
    HasDerivAt (coareaSigmoid δ₀ δ) (coareaBump δ₀ δ s) s := by
  obtain ⟨C, hC_pos, hdecay⟩ := warped_boundary_decay_bounds hδ₀ hδ
  rcases lt_trichotomy (|s|) δ₀ with hs_in | hs_bd | hs_out
  · have hs_b := abs_lt.mp hs_in
    have hmem : Set.Ioo (-δ₀) δ₀ ∈ nhds s := Ioo_mem_nhds hs_b.1 hs_b.2
    have hev : coareaSigmoid δ₀ δ =ᶠ[nhds s]
        (fun x => logisticFn (collarWarp δ₀ x / δ)) := by
      filter_upwards [hmem] with x hx
      unfold coareaSigmoid
      rw [if_neg (by linarith [hx.1]), if_neg (by linarith [hx.2])]
    have hd_in : HasDerivAt (fun x => logisticFn (collarWarp δ₀ x / δ))
        (coareaBump δ₀ δ s) s := by
      have h1 := (hasDerivAt_collarWarp hs_in).div_const δ
      have h2 := HasDerivAt.comp s (hasDerivAt_logisticFn (collarWarp δ₀ s / δ)) h1
      refine h2.congr_deriv ?_
      unfold coareaBump
      rw [if_pos hs_in]; ring
    exact hd_in.congr_of_eventuallyEq hev
  · have hbump0 : coareaBump δ₀ δ s = 0 := coareaBump_eq_zero_of_ge (le_of_eq hs_bd.symm)
    rw [hbump0]
    rcases eq_or_eq_neg_of_abs_eq hs_bd with hs_eq | hs_eq
    · rw [hs_eq]
      have hval : coareaSigmoid δ₀ δ δ₀ = 1 := by
        unfold coareaSigmoid
        rw [if_neg (by linarith), if_pos (le_refl _)]
      refine hasDerivAt_zero_of_sq_bound (r := δ₀ / 2) (M := C * (9 * δ₀ ^ 2))
        (half_pos hδ₀) (by positivity) (fun t ht => ?_)
      rw [hval]
      by_cases ht0 : 0 ≤ t
      · have hge : δ₀ ≤ δ₀ + t := by linarith
        have hv : coareaSigmoid δ₀ δ (δ₀ + t) = 1 := by
          unfold coareaSigmoid
          rw [if_neg (by linarith), if_pos hge]
        rw [hv, sub_self, abs_zero]; positivity
      · rw [not_le] at ht0
        have hlt_abs := abs_lt.mp ht
        have hpos_x : 0 < δ₀ + t := by linarith [hlt_abs.1]
        have hlo_x : δ₀ / 2 ≤ |δ₀ + t| := by rw [abs_of_pos hpos_x]; linarith [hlt_abs.1]
        have hhi_x : |δ₀ + t| < δ₀ := by rw [abs_of_pos hpos_x]; linarith
        have hb := (hdecay (δ₀ + t) hlo_x hhi_x).2.1 hpos_x
        have hD_le : (δ₀ ^ 2 - (δ₀ + t) ^ 2) ^ 2 ≤ (9 * δ₀ ^ 2) * t ^ 2 := by
          have : δ₀ ^ 2 - (δ₀ + t) ^ 2 = (-t) * (2 * δ₀ + t) := by ring
          rw [this, mul_pow]
          have h2d : (2 * δ₀ + t) ^ 2 ≤ 9 * δ₀ ^ 2 := by nlinarith [hlt_abs.1]
          nlinarith [sq_nonneg t]
        calc |coareaSigmoid δ₀ δ (δ₀ + t) - 1| ≤ C * (δ₀ ^ 2 - (δ₀ + t) ^ 2) ^ 2 := hb
          _ ≤ C * ((9 * δ₀ ^ 2) * t ^ 2) := mul_le_mul_of_nonneg_left hD_le (le_of_lt hC_pos)
          _ = C * (9 * δ₀ ^ 2) * t ^ 2 := by ring
    · rw [hs_eq]
      have hval : coareaSigmoid δ₀ δ (-δ₀) = 0 := by
        unfold coareaSigmoid; rw [if_pos (le_refl _)]
      refine hasDerivAt_zero_of_sq_bound (r := δ₀ / 2) (M := C * (9 * δ₀ ^ 2))
        (half_pos hδ₀) (by positivity) (fun t ht => ?_)
      rw [hval, sub_zero]
      by_cases ht0 : t ≤ 0
      · have hv : coareaSigmoid δ₀ δ (-δ₀ + t) = 0 := by
          unfold coareaSigmoid; rw [if_pos (by linarith)]
        rw [hv, abs_zero]; positivity
      · rw [not_le] at ht0
        have hlt_abs := abs_lt.mp ht
        have hneg_x : -δ₀ + t < 0 := by linarith [hlt_abs.2]
        have hlo_x : δ₀ / 2 ≤ |-δ₀ + t| := by rw [abs_of_neg hneg_x]; linarith [hlt_abs.2]
        have hhi_x : |-δ₀ + t| < δ₀ := by rw [abs_of_neg hneg_x]; linarith
        have hb := (hdecay (-δ₀ + t) hlo_x hhi_x).1 hneg_x
        have hD_le : (δ₀ ^ 2 - (-δ₀ + t) ^ 2) ^ 2 ≤ (9 * δ₀ ^ 2) * t ^ 2 := by
          have : δ₀ ^ 2 - (-δ₀ + t) ^ 2 = t * (2 * δ₀ - t) := by ring
          rw [this, mul_pow]
          have h2d : (2 * δ₀ - t) ^ 2 ≤ 9 * δ₀ ^ 2 := by nlinarith [hlt_abs.2]
          nlinarith [sq_nonneg t]
        calc |coareaSigmoid δ₀ δ (-δ₀ + t)| ≤ C * (δ₀ ^ 2 - (-δ₀ + t) ^ 2) ^ 2 := hb
          _ ≤ C * ((9 * δ₀ ^ 2) * t ^ 2) := mul_le_mul_of_nonneg_left hD_le (le_of_lt hC_pos)
          _ = C * (9 * δ₀ ^ 2) * t ^ 2 := by ring
  · have hbump0 : coareaBump δ₀ δ s = 0 := coareaBump_eq_zero_of_ge (le_of_lt hs_out)
    rw [hbump0]
    rcases lt_abs.mp hs_out with hs_pos | hs_neg
    · have hmem : Set.Ioi δ₀ ∈ nhds s := Ioi_mem_nhds hs_pos
      have hev : coareaSigmoid δ₀ δ =ᶠ[nhds s] (fun _ => (1 : ℝ)) := by
        filter_upwards [hmem] with x hx
        unfold coareaSigmoid
        rw [if_neg (by linarith [Set.mem_Ioi.mp hx]), if_pos (le_of_lt hx)]
      exact (hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq hev
    · have hs_lt : s < -δ₀ := by linarith
      have hmem : Set.Iio (-δ₀) ∈ nhds s := Iio_mem_nhds hs_lt
      have hev : coareaSigmoid δ₀ δ =ᶠ[nhds s] (fun _ => (0 : ℝ)) := by
        filter_upwards [hmem] with x hx
        unfold coareaSigmoid
        rw [if_pos (le_of_lt hx)]
      exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev

theorem hasDerivAt_coareaBump {δ₀ δ : ℝ} (hδ₀ : 0 < δ₀) (hδ : 0 < δ) (s : ℝ) :
    HasDerivAt (coareaBump δ₀ δ) (coareaBumpDeriv δ₀ δ s) s := by
  obtain ⟨C, hC_pos, hdecay⟩ := warped_boundary_decay_bounds hδ₀ hδ
  rcases lt_trichotomy (|s|) δ₀ with hs_in | hs_bd | hs_out
  · have hs_b := abs_lt.mp hs_in
    have hmem : Set.Ioo (-δ₀) δ₀ ∈ nhds s := Ioo_mem_nhds hs_b.1 hs_b.2
    have hev : coareaBump δ₀ δ =ᶠ[nhds s]
        (fun x => (1 / δ) * logisticDeriv (collarWarp δ₀ x / δ) * collarWarpDeriv δ₀ x) := by
      filter_upwards [hmem] with x hx
      unfold coareaBump
      rw [if_pos (abs_lt.mpr hx)]
    have hd_arg : HasDerivAt (fun x => collarWarp δ₀ x / δ) (collarWarpDeriv δ₀ s / δ) s :=
      phd_div_const (hasDerivAt_collarWarp hs_in) δ
    have hd_comp := HasDerivAt.comp s (hasDerivAt_logisticDeriv (collarWarp δ₀ s / δ)) hd_arg
    have hd_log : HasDerivAt (fun x => (1 / δ) * logisticDeriv (collarWarp δ₀ x / δ))
        ((1 / δ) * (logisticDeriv2 (collarWarp δ₀ s / δ) * (collarWarpDeriv δ₀ s / δ))) s :=
      phd_const_mul (1 / δ) hd_comp
    have hd_prod := phd_mul hd_log (hasDerivAt_collarWarpDeriv hs_in)
    refine (hd_prod.congr_deriv ?_).congr_of_eventuallyEq hev
    unfold coareaBumpDeriv
    simp only [hs_in, ↓reduceIte]
    ring
  · have hderiv0 : coareaBumpDeriv δ₀ δ s = 0 :=
      coareaBumpDeriv_eq_zero_of_ge (le_of_eq hs_bd.symm)
    rw [hderiv0]
    rcases eq_or_eq_neg_of_abs_eq hs_bd with hs_eq | hs_eq
    · rw [hs_eq]
      have hbd0 : coareaBump δ₀ δ δ₀ = 0 :=
        coareaBump_eq_zero_of_ge (by rw [abs_of_pos hδ₀])
      refine hasDerivAt_zero_of_sq_bound (r := δ₀ / 2) (M := C * (9 * δ₀ ^ 2))
        (half_pos hδ₀) (by positivity) (fun t ht => ?_)
      rw [hbd0, sub_zero]
      by_cases ht0 : 0 ≤ t
      · rw [coareaBump_eq_zero_of_ge (by rw [abs_of_pos (by linarith)]; linarith), abs_zero]
        positivity
      · rw [not_le] at ht0
        have hlt_abs := abs_lt.mp ht
        have hpos_x : 0 < δ₀ + t := by linarith [hlt_abs.1]
        have hlo_x : δ₀ / 2 ≤ |δ₀ + t| := by rw [abs_of_pos hpos_x]; linarith [hlt_abs.1]
        have hhi_x : |δ₀ + t| < δ₀ := by rw [abs_of_pos hpos_x]; linarith
        have hb := (hdecay (δ₀ + t) hlo_x hhi_x).2.2.1
        have hD_le : (δ₀ ^ 2 - (δ₀ + t) ^ 2) ^ 2 ≤ (9 * δ₀ ^ 2) * t ^ 2 := by
          have : δ₀ ^ 2 - (δ₀ + t) ^ 2 = (-t) * (2 * δ₀ + t) := by ring
          rw [this, mul_pow]
          have h2d : (2 * δ₀ + t) ^ 2 ≤ 9 * δ₀ ^ 2 := by nlinarith [hlt_abs.1]
          nlinarith [sq_nonneg t]
        calc |coareaBump δ₀ δ (δ₀ + t)| ≤ C * (δ₀ ^ 2 - (δ₀ + t) ^ 2) ^ 2 := hb
          _ ≤ C * ((9 * δ₀ ^ 2) * t ^ 2) := mul_le_mul_of_nonneg_left hD_le (le_of_lt hC_pos)
          _ = C * (9 * δ₀ ^ 2) * t ^ 2 := by ring
    · rw [hs_eq]
      have hbd0 : coareaBump δ₀ δ (-δ₀) = 0 :=
        coareaBump_eq_zero_of_ge (by rw [abs_neg, abs_of_pos hδ₀])
      refine hasDerivAt_zero_of_sq_bound (r := δ₀ / 2) (M := C * (9 * δ₀ ^ 2))
        (half_pos hδ₀) (by positivity) (fun t ht => ?_)
      rw [hbd0, sub_zero]
      by_cases ht0 : t ≤ 0
      · rw [coareaBump_eq_zero_of_ge (by rw [abs_of_neg (by linarith)]; linarith), abs_zero]
        positivity
      · rw [not_le] at ht0
        have hlt_abs := abs_lt.mp ht
        have hneg_x : -δ₀ + t < 0 := by linarith [hlt_abs.2]
        have hlo_x : δ₀ / 2 ≤ |-δ₀ + t| := by rw [abs_of_neg hneg_x]; linarith [hlt_abs.2]
        have hhi_x : |-δ₀ + t| < δ₀ := by rw [abs_of_neg hneg_x]; linarith
        have hb := (hdecay (-δ₀ + t) hlo_x hhi_x).2.2.1
        have hD_le : (δ₀ ^ 2 - (-δ₀ + t) ^ 2) ^ 2 ≤ (9 * δ₀ ^ 2) * t ^ 2 := by
          have : δ₀ ^ 2 - (-δ₀ + t) ^ 2 = t * (2 * δ₀ - t) := by ring
          rw [this, mul_pow]
          have h2d : (2 * δ₀ - t) ^ 2 ≤ 9 * δ₀ ^ 2 := by nlinarith [hlt_abs.2]
          nlinarith [sq_nonneg t]
        calc |coareaBump δ₀ δ (-δ₀ + t)| ≤ C * (δ₀ ^ 2 - (-δ₀ + t) ^ 2) ^ 2 := hb
          _ ≤ C * ((9 * δ₀ ^ 2) * t ^ 2) := mul_le_mul_of_nonneg_left hD_le (le_of_lt hC_pos)
          _ = C * (9 * δ₀ ^ 2) * t ^ 2 := by ring
  · rw [coareaBumpDeriv_eq_zero_of_ge (le_of_lt hs_out)]
    have hopen : IsOpen {x : ℝ | δ₀ < |x|} := isOpen_lt continuous_const continuous_abs
    have hmem : {x : ℝ | δ₀ < |x|} ∈ nhds s := hopen.mem_nhds hs_out
    have hev : coareaBump δ₀ δ =ᶠ[nhds s] (fun _ => (0 : ℝ)) := by
      filter_upwards [hmem] with x hx
      exact coareaBump_eq_zero_of_ge (le_of_lt hx)
    exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev

lemma continuous_coareaSigmoid {δ₀ δ : ℝ} (hδ₀ : 0 < δ₀) (hδ : 0 < δ) :
    Continuous (coareaSigmoid δ₀ δ) :=
  continuous_iff_continuousAt.mpr (fun s => (hasDerivAt_coareaSigmoid hδ₀ hδ s).continuousAt)

lemma continuous_coareaBump {δ₀ δ : ℝ} (hδ₀ : 0 < δ₀) (hδ : 0 < δ) :
    Continuous (coareaBump δ₀ δ) :=
  continuous_iff_continuousAt.mpr (fun s => (hasDerivAt_coareaBump hδ₀ hδ s).continuousAt)

lemma continuous_coareaBumpDeriv {δ₀ δ : ℝ} (hδ₀ : 0 < δ₀) (hδ : 0 < δ) :
    Continuous (coareaBumpDeriv δ₀ δ) := by
  rw [continuous_iff_continuousAt]
  intro s
  obtain ⟨C, hC_pos, hdecay⟩ := warped_boundary_decay_bounds hδ₀ hδ
  rcases lt_trichotomy (|s|) δ₀ with hs_in | hs_bd | hs_out
  · have hs_b := abs_lt.mp hs_in
    have hmem : Set.Ioo (-δ₀) δ₀ ∈ nhds s := Ioo_mem_nhds hs_b.1 hs_b.2
    have hev : coareaBumpDeriv δ₀ δ =ᶠ[nhds s]
        (fun x => (1 / δ ^ 2) * logisticDeriv2 (collarWarp δ₀ x / δ) * (collarWarpDeriv δ₀ x) ^ 2 +
          (1 / δ) * logisticDeriv (collarWarp δ₀ x / δ) * collarWarpDeriv2 δ₀ x) := by
      filter_upwards [hmem] with x hx
      unfold coareaBumpDeriv; rw [if_pos (abs_lt.mpr hx)]
    have hne : δ₀ ^ 2 - s ^ 2 ≠ 0 := ne_of_gt (collarWarp_denom_pos hs_in)
    have hc_warp : ContinuousAt (collarWarp δ₀) s :=
      (hasDerivAt_collarWarp hs_in).continuousAt
    have hc_wd : ContinuousAt (collarWarpDeriv δ₀) s :=
      (hasDerivAt_collarWarpDeriv hs_in).continuousAt
    have hc_wdd : ContinuousAt (collarWarpDeriv2 δ₀) s := by
      unfold collarWarpDeriv2
      exact (((continuousAt_const.mul continuousAt_id).mul
        (continuousAt_const.add (continuousAt_id.pow 2))).div
        ((continuousAt_const.sub (continuousAt_id.pow 2)).pow 3)
        (pow_ne_zero 3 hne))
    have hc1 : ContinuousAt
        (fun x => (1 / δ ^ 2) * logisticDeriv2 (collarWarp δ₀ x / δ) * (collarWarpDeriv δ₀ x) ^ 2) s :=
      (continuousAt_const.mul
        (continuous_logisticDeriv2.continuousAt.comp (hc_warp.div_const δ))).mul (hc_wd.pow 2)
    have hc2 : ContinuousAt
        (fun x => (1 / δ) * logisticDeriv (collarWarp δ₀ x / δ) * collarWarpDeriv2 δ₀ x) s :=
      (continuousAt_const.mul
        (continuous_logisticDeriv.continuousAt.comp (hc_warp.div_const δ))).mul hc_wdd
    exact (hc1.add hc2).congr_of_eventuallyEq hev
  · rw [ContinuousAt, coareaBumpDeriv_eq_zero_of_ge (le_of_eq hs_bd.symm), Metric.tendsto_nhds]
    intro ε hε
    let η : ℝ := min (δ₀ / 2) (ε / ((C + 1) * (3 * δ₀ + 1)))
    have hη : 0 < η := lt_min (half_pos hδ₀) (by positivity)
    filter_upwards [Metric.ball_mem_nhds s hη] with x hx
    rw [Metric.mem_ball, Real.dist_eq] at hx
    rw [Real.dist_eq, sub_zero]
    by_cases hx_in : |x| < δ₀
    · have hx_lo : δ₀ / 2 ≤ |x| := by
        have htri := abs_sub_abs_le_abs_sub s x
        rw [hs_bd] at htri
        have hx_lt : |x - s| < δ₀ / 2 := lt_of_lt_of_le hx (min_le_left _ _)
        rw [abs_sub_comm] at htri
        linarith
      have hb := (hdecay x hx_lo hx_in).2.2.2
      have hD_le : δ₀ ^ 2 - x ^ 2 ≤ (3 * δ₀ + 1) * |x - s| := by
        have hx_b := abs_lt.mp hx_in
        rcases eq_or_eq_neg_of_abs_eq hs_bd with hs_eq | hs_eq
        · rw [hs_eq]
          have h1 : δ₀ ^ 2 - x ^ 2 = (δ₀ + x) * |x - δ₀| := by
            have : |x - δ₀| = δ₀ - x := by rw [abs_sub_comm, abs_of_pos (by linarith [hx_b.2])]
            rw [this]; ring
          rw [h1]
          exact mul_le_mul_of_nonneg_right (by linarith [hx_b.2]) (abs_nonneg _)
        · rw [hs_eq]
          have h1 : δ₀ ^ 2 - x ^ 2 = (δ₀ - x) * |x - (-δ₀)| := by
            have : |x - (-δ₀)| = x + δ₀ := by
              rw [sub_neg_eq_add, abs_of_pos (by linarith [hx_b.1])]
            rw [this]; ring
          rw [h1]
          exact mul_le_mul_of_nonneg_right (by linarith [hx_b.1]) (abs_nonneg _)
      have hx_ε : |x - s| < ε / ((C + 1) * (3 * δ₀ + 1)) :=
        lt_of_lt_of_le hx (min_le_right _ _)
      calc |coareaBumpDeriv δ₀ δ x| ≤ C * (δ₀ ^ 2 - x ^ 2) := hb
        _ ≤ (C + 1) * ((3 * δ₀ + 1) * |x - s|) := by
            nlinarith [collarWarp_denom_pos hx_in, hD_le]
        _ = ((C + 1) * (3 * δ₀ + 1)) * |x - s| := by ring
        _ < ((C + 1) * (3 * δ₀ + 1)) * (ε / ((C + 1) * (3 * δ₀ + 1))) :=
            mul_lt_mul_of_pos_left hx_ε (by positivity)
        _ = ε := mul_div_cancel₀ ε (by positivity)
    · rw [not_lt] at hx_in
      rw [coareaBumpDeriv_eq_zero_of_ge hx_in, abs_zero]
      exact hε
  · have hopen : IsOpen {x : ℝ | δ₀ < |x|} := isOpen_lt continuous_const continuous_abs
    have hmem : {x : ℝ | δ₀ < |x|} ∈ nhds s := hopen.mem_nhds hs_out
    have hev : coareaBumpDeriv δ₀ δ =ᶠ[nhds s] (fun _ => (0 : ℝ)) := by
      filter_upwards [hmem] with x hx
      exact coareaBumpDeriv_eq_zero_of_ge (le_of_lt hx)
    exact continuousAt_const.congr_of_eventuallyEq hev

/-- Uniform `O(δ²)` decay of `coareaBump δ₀ δ s` away from `{s = 0}`:
for every `0 < δ₀`, `0 < δ`, `0 < s₀`, and `s ∈ ℝ` with `s₀ ≤ |s|`,
`coareaBump δ₀ δ s ≤ (54 * δ₀ ^ 4 / s₀ ^ 3) * δ ^ 2`. -/
theorem coareaBump_le_outside_band {δ₀ δ s₀ s : ℝ}
    (_hδ₀ : 0 < δ₀) (hδ : 0 < δ) (hs₀ : 0 < s₀) (hs : s₀ ≤ |s|) :
    coareaBump δ₀ δ s ≤ (54 * δ₀ ^ 4 / s₀ ^ 3) * δ ^ 2 := by
  by_cases hs_in : |s| < δ₀
  · unfold coareaBump
    rw [if_pos hs_in]
    have hD_pos := collarWarp_denom_pos hs_in
    let D : ℝ := δ₀ ^ 2 - s ^ 2
    have hD_le : D ≤ δ₀ ^ 2 := by dsimp [D]; nlinarith [sq_nonneg s]
    let u : ℝ := collarWarp δ₀ s / δ
    have habs_u : |u| = |s| / (D * δ) := by
      dsimp [u, D]; unfold collarWarp
      rw [div_div, abs_div, abs_of_pos (mul_pos hD_pos hδ)]
    have hu_pos : 0 < |u| := by
      rw [habs_u]; exact div_pos (lt_of_lt_of_le hs₀ hs) (mul_pos hD_pos hδ)
    have hld : logisticDeriv u ≤ (3 : ℝ) ^ 3 / |u| ^ 3 := by
      have h1 := logisticDeriv_le_exp_neg_abs u
      have h2 : Real.exp (-|u|) ≤ (3 : ℝ) ^ 3 / |u| ^ 3 :=
        (le_div_iff₀' (pow_pos hu_pos 3)).mpr (pow_mul_exp_neg_abs_le u 3)
      exact le_trans h1 h2
    have hwd : collarWarpDeriv δ₀ s ≤ 2 * δ₀ ^ 2 / D ^ 2 := by
      unfold collarWarpDeriv
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg D)
      have hs_b := abs_lt.mp hs_in
      nlinarith [hs_b.1, hs_b.2]
    have hwd_nn : 0 ≤ collarWarpDeriv δ₀ s := by unfold collarWarpDeriv; positivity
    have hprod :
        (1 / δ) * logisticDeriv u * collarWarpDeriv δ₀ s ≤
          (1 / δ) * ((3 : ℝ) ^ 3 / |u| ^ 3) * (2 * δ₀ ^ 2 / D ^ 2) := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left hld (by positivity))
        hwd hwd_nn (by positivity)
    have hsimp :
        (1 / δ) * ((3 : ℝ) ^ 3 / |u| ^ 3) * (2 * δ₀ ^ 2 / D ^ 2) =
          (54 * δ₀ ^ 2 * D / |s| ^ 3) * δ ^ 2 := by
      rw [habs_u]
      have hs_ne : |s| ≠ 0 := ne_of_gt (lt_of_lt_of_le hs₀ hs)
      have hD_ne : D ≠ 0 := ne_of_gt hD_pos
      have hδ_ne : δ ≠ 0 := ne_of_gt hδ
      field_simp [hs_ne, hD_ne, hδ_ne]; ring
    rw [hsimp] at hprod
    have hs3 : s₀ ^ 3 ≤ |s| ^ 3 := pow_le_pow_left₀ (le_of_lt hs₀) hs 3
    have hfrac : 54 * δ₀ ^ 2 * D / |s| ^ 3 ≤ 54 * δ₀ ^ 4 / s₀ ^ 3 := by
      have hnum : 54 * δ₀ ^ 2 * D ≤ 54 * δ₀ ^ 4 := by nlinarith [sq_nonneg δ₀]
      exact le_trans (div_le_div_of_nonneg_right hnum (by positivity))
        (div_le_div_of_nonneg_left (by positivity) (pow_pos hs₀ 3) hs3)
    exact le_trans hprod (mul_le_mul_of_nonneg_right hfrac (sq_nonneg δ))
  · rw [not_lt] at hs_in
    rw [coareaBump_eq_zero_of_ge hs_in]
    positivity

/-! ## Section 3: Compact Cube Integral `cubeIntegral k` and `C¹` Product-Bell Mollification -/

abbrev CubeBox (k : ℕ) : Type :=
  Fin k → Set.Icc (-3 : ℝ) 3

def clampThree (t : ℝ) : Set.Icc (-3 : ℝ) 3 :=
  ⟨max (-3) (min 3 t), ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩

lemma continuous_clampThree : Continuous clampThree :=
  Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _

lemma clampThree_val_of_mem {t : ℝ} (ht : t ∈ Set.Icc (-3 : ℝ) 3) :
    (clampThree t).1 = t := by
  dsimp [clampThree]
  rw [min_eq_right ht.2, max_eq_right ht.1]

def cubeCons {k : ℕ} (t : ℝ) (z : CubeBox k) : CubeBox (k + 1) :=
  Fin.cons (clampThree t) z

lemma continuous_cubeCons (k : ℕ) :
    Continuous (fun q : ℝ × CubeBox k => cubeCons q.1 q.2) := by
  refine continuous_pi (fun i => ?_)
  refine Fin.cases ?_ (fun j => ?_) i
  · change Continuous (fun q : ℝ × CubeBox k => clampThree q.1)
    exact continuous_clampThree.comp continuous_fst
  · change Continuous (fun q : ℝ × CubeBox k => q.2 j)
    exact (continuous_apply j).comp continuous_snd

lemma continuous_cubeCons_slice (k : ℕ) {g : CubeBox (k + 1) → ℝ} (hg : Continuous g) (t : ℝ) :
    Continuous (fun z : CubeBox k => g (cubeCons t z)) :=
  (hg.comp (continuous_cubeCons k)).comp (continuous_const.prodMk continuous_id)

def cubeIntegralZero : SurfaceIntegralFunctional (CubeBox 0) where
  int := fun f => f.1 (fun i => Fin.elim0 i)
  map_add_sub := fun _ _ => rfl
  map_const_mul_sub := fun _ _ => rfl
  nonneg_of_pointwise_sub := fun _ hf => hf _

noncomputable def cubeIntegralStep (k : ℕ) (I : SurfaceIntegralFunctional (CubeBox k)) :
    SurfaceIntegralFunctional (CubeBox (k + 1)) where
  int := fun f =>
    cInt (-3) 3 (fun t =>
      I.eval (fun z => f.1 (cubeCons t z)) (continuous_cubeCons_slice k f.2 t))
  map_add_sub := fun f g => by
    have hle : (-3 : ℝ) ≤ 3 := by norm_num
    have hfI : Continuous (fun t : ℝ =>
        I.eval (fun z => f.1 (cubeCons t z)) (continuous_cubeCons_slice k f.2 t)) :=
      I.continuous_param (f.2.comp (continuous_cubeCons k))
    have hgI : Continuous (fun t : ℝ =>
        I.eval (fun z => g.1 (cubeCons t z)) (continuous_cubeCons_slice k g.2 t)) :=
      I.continuous_param (g.2.comp (continuous_cubeCons k))
    have hcongr :
        cInt (-3) 3 (fun t =>
          I.eval (fun z => f.1 (cubeCons t z) + g.1 (cubeCons t z))
            (continuous_cubeCons_slice k (f.2.add g.2) t)) =
        cInt (-3) 3 (fun t =>
          I.eval (fun z => f.1 (cubeCons t z)) (continuous_cubeCons_slice k f.2 t) +
          I.eval (fun z => g.1 (cubeCons t z)) (continuous_cubeCons_slice k g.2 t)) := by
      refine cInt_congr hle (fun t _ => ?_)
      have hcf := continuous_cubeCons_slice k f.2 t
      have hcg := continuous_cubeCons_slice k g.2 t
      rw [I.eval_congr _ (pcont_add hcf hcg) (fun _ => rfl),
        I.map_add _ _ hcf hcg (hab := pcont_add hcf hcg)]
    rw [hcongr]
    exact cInt_add hle hfI.continuousOn hgI.continuousOn
  map_const_mul_sub := fun c f => by
    have hle : (-3 : ℝ) ≤ 3 := by norm_num
    have hfI : Continuous (fun t : ℝ =>
        I.eval (fun z => f.1 (cubeCons t z)) (continuous_cubeCons_slice k f.2 t)) :=
      I.continuous_param (f.2.comp (continuous_cubeCons k))
    have hcongr :
        cInt (-3) 3 (fun t =>
          I.eval (fun z => c * f.1 (cubeCons t z))
            (continuous_cubeCons_slice k (continuous_const.mul f.2) t)) =
        cInt (-3) 3 (fun t =>
          c * I.eval (fun z => f.1 (cubeCons t z)) (continuous_cubeCons_slice k f.2 t)) := by
      refine cInt_congr hle (fun t _ => ?_)
      have hcf := continuous_cubeCons_slice k f.2 t
      rw [I.eval_congr _ (pcont_const_mul c hcf) (fun _ => rfl),
        I.map_const_mul c _ hcf (hcf := pcont_const_mul c hcf)]
    rw [hcongr]
    exact cInt_const_mul hle c hfI.continuousOn
  nonneg_of_pointwise_sub := fun f hf => by
    have hle : (-3 : ℝ) ≤ 3 := by norm_num
    have hfI : Continuous (fun t : ℝ =>
        I.eval (fun z => f.1 (cubeCons t z)) (continuous_cubeCons_slice k f.2 t)) :=
      I.continuous_param (f.2.comp (continuous_cubeCons k))
    exact cInt_nonneg hle hfI.continuousOn
      (fun t _ => I.nonneg_of_pointwise _ _ (fun z => hf (cubeCons t z)))

noncomputable def cubeIntegral : ∀ k : ℕ, SurfaceIntegralFunctional (CubeBox k)
  | 0 => cubeIntegralZero
  | k + 1 => cubeIntegralStep k (cubeIntegral k)

lemma cubeIntegral_prod :
    ∀ (k : ℕ) (h : Fin k → ℝ → ℝ) (hh : ∀ i : Fin k, Continuous (h i)),
      (cubeIntegral k).eval (fun z => ∏ i : Fin k, h i (z i).1)
        (continuous_finsetProd Finset.univ (fun i _ =>
          (hh i).comp (continuous_subtype_val.comp (continuous_apply i)))) =
      ∏ i : Fin k, cInt (-3) 3 (h i)
  | 0, h, _ => by
      simp [cubeIntegral, cubeIntegralZero, SurfaceIntegralFunctional.eval]
  | k + 1, h, hh => by
      have hle : (-3 : ℝ) ≤ 3 := by norm_num
      let htail : Fin k → ℝ → ℝ := fun j => h j.succ
      have hhtail : ∀ j : Fin k, Continuous (htail j) := fun j => hh j.succ
      have hc_tail : Continuous (fun z : CubeBox k => ∏ j : Fin k, htail j (z j).1) :=
        continuous_finsetProd Finset.univ (fun j _ =>
          (hhtail j).comp (continuous_subtype_val.comp (continuous_apply j)))
      have hih := cubeIntegral_prod k htail hhtail
      change cInt (-3) 3 (fun t =>
        (cubeIntegral k).eval (fun z => ∏ i : Fin (k + 1), h i ((cubeCons t z) i).1) _) = _
      have hslice_eq : ∀ t ∈ Set.Icc (-3 : ℝ) 3,
          (cubeIntegral k).eval (fun z => ∏ i : Fin (k + 1), h i ((cubeCons t z) i).1)
            (continuous_cubeCons_slice k
              (continuous_finsetProd Finset.univ (fun i _ =>
                (hh i).comp (continuous_subtype_val.comp (continuous_apply i)))) t) =
          h 0 t * (∏ j : Fin k, cInt (-3) 3 (htail j)) := by
        intro t ht
        have hcongr_z : ∀ z : CubeBox k,
            (∏ i : Fin (k + 1), h i ((cubeCons t z) i).1) =
              h 0 t * (∏ j : Fin k, htail j (z j).1) := by
          intro z
          rw [Fin.prod_univ_succ]
          have h0 : ((cubeCons t z) 0).1 = t := clampThree_val_of_mem ht
          rw [h0]; rfl
        rw [(cubeIntegral k).eval_congr _ (pcont_const_mul (h 0 t) hc_tail) hcongr_z,
          (cubeIntegral k).map_const_mul (h 0 t) _ hc_tail (hcf := pcont_const_mul _ hc_tail), hih]
      rw [cInt_congr hle hslice_eq]
      let C_tail : ℝ := ∏ j : Fin k, cInt (-3) 3 (htail j)
      have hrw : (fun t : ℝ => h 0 t * C_tail) = (fun t : ℝ => C_tail * h 0 t) := by
        funext t; ring
      change cInt (-3) 3 (fun t => h 0 t * C_tail) = _
      rw [hrw, cInt_const_mul hle C_tail (hh 0).continuousOn, Fin.prod_univ_succ]
      dsimp [C_tail, htail]; ring

/-- Elementary `C¹` 1D quartic bell `bell1D(u) = (15 / 16) (1 - u²)²` on `(-1, 1)` with unit integral. -/
noncomputable def bell1D (u : ℝ) : ℝ :=
  if |u| < 1 then (15 / 16 : ℝ) * (1 - u ^ 2) ^ 2 else 0

noncomputable def bell1DDeriv (u : ℝ) : ℝ :=
  if |u| < 1 then (15 / 16 : ℝ) * (-4 * u * (1 - u ^ 2)) else 0

noncomputable def bell1DPrim (u : ℝ) : ℝ :=
  if u ≤ -1 then 0
  else if 1 ≤ u then 1
  else (1 / 2 : ℝ) + (15 / 16 : ℝ) * (u - 2 * u ^ 3 / 3 + u ^ 5 / 5)

lemma bell1D_nonneg (u : ℝ) : 0 ≤ bell1D u := by
  unfold bell1D; split_ifs <;> positivity

lemma bell1D_eq_zero_of_ge {u : ℝ} (hu : 1 ≤ |u|) : bell1D u = 0 := by
  unfold bell1D; rw [if_neg (not_lt.mpr hu)]

lemma hasDerivAt_bell1D (u : ℝ) : HasDerivAt bell1D (bell1DDeriv u) u := by
  rcases lt_trichotomy (|u|) 1 with hin | hbd | hout
  · have hb := abs_lt.mp hin
    have hmem : Set.Ioo (-1 : ℝ) 1 ∈ nhds u := Ioo_mem_nhds hb.1 hb.2
    have hev : bell1D =ᶠ[nhds u] (fun x => (15 / 16 : ℝ) * (1 - x ^ 2) ^ 2) := by
      filter_upwards [hmem] with x hx
      unfold bell1D; rw [if_pos (abs_lt.mpr hx)]
    have h2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * u) u := by
      simpa [mul_one] using phd_sq (hasDerivAt_id' u)
    have hbase : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-(2 * u)) u :=
      (phd_sub (hasDerivAt_const u (1 : ℝ)) h2).congr_deriv (by ring)
    have hsq : HasDerivAt (fun x : ℝ => (1 - x ^ 2) ^ 2) (2 * (1 - u ^ 2) * (-(2 * u))) u :=
      phd_sq hbase
    refine ((phd_const_mul (15 / 16 : ℝ) hsq).congr_deriv ?_).congr_of_eventuallyEq hev
    unfold bell1DDeriv; rw [if_pos hin]; ring
  · have hd0 : bell1DDeriv u = 0 := by
      unfold bell1DDeriv; rw [if_neg (by linarith)]
    have hv0 : bell1D u = 0 := bell1D_eq_zero_of_ge (le_of_eq hbd.symm)
    rw [hd0]
    refine hasDerivAt_zero_of_sq_bound (r := 1) (M := 9) zero_lt_one (by norm_num) (fun t ht => ?_)
    rw [hv0, sub_zero]
    by_cases h_in : |u + t| < 1
    · unfold bell1D; rw [if_pos h_in, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 15 / 16),
        abs_of_nonneg (sq_nonneg _)]
      have ht_b := abs_lt.mp ht
      rcases eq_or_eq_neg_of_abs_eq hbd with rfl | rfl
      · have : (1 - (1 + t) ^ 2) ^ 2 = t ^ 2 * (2 + t) ^ 2 := by ring
        rw [this]
        have h2t : (2 + t) ^ 2 ≤ 9 := by nlinarith [ht_b.1, ht_b.2]
        nlinarith [sq_nonneg t]
      · have : (1 - (-1 + t) ^ 2) ^ 2 = t ^ 2 * (2 - t) ^ 2 := by ring
        rw [this]
        have h2t : (2 - t) ^ 2 ≤ 9 := by nlinarith [ht_b.1, ht_b.2]
        nlinarith [sq_nonneg t]
    · rw [not_lt] at h_in
      rw [bell1D_eq_zero_of_ge h_in, abs_zero]; positivity
  · have hd0 : bell1DDeriv u = 0 := by
      unfold bell1DDeriv; rw [if_neg (by linarith)]
    rw [hd0]
    have hopen : IsOpen {x : ℝ | (1 : ℝ) < |x|} := isOpen_lt continuous_const continuous_abs
    have hev : bell1D =ᶠ[nhds u] (fun _ => (0 : ℝ)) := by
      filter_upwards [hopen.mem_nhds hout] with x hx
      exact bell1D_eq_zero_of_ge (le_of_lt hx)
    exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hev

lemma continuous_bell1D : Continuous bell1D :=
  continuous_iff_continuousAt.mpr (fun u => (hasDerivAt_bell1D u).continuousAt)

lemma continuous_bell1DDeriv : Continuous bell1DDeriv := by
  have heq : bell1DDeriv = fun u =>
      if u ≤ -1 then 0
      else if u ≤ 1 then (15 / 16 : ℝ) * (-4 * u * (1 - u ^ 2))
      else 0 := by
    funext u; unfold bell1DDeriv
    rcases lt_trichotomy u (-1) with h1 | rfl | h1
    · have : ¬ (|u| < 1) := by rw [abs_of_neg (by linarith)]; linarith
      simp [this, le_of_lt h1]
    · simp
    · rcases lt_trichotomy u 1 with h2 | rfl | h2
      · have : |u| < 1 := abs_lt.mpr ⟨h1, h2⟩
        simp [this, not_le.mpr h1, le_of_lt h2]
      · simp
      · have : ¬ (|u| < 1) := by rw [abs_of_pos (by linarith)]; linarith
        simp [this, not_le.mpr h1, not_le.mpr h2]
  rw [heq]
  have hc_poly : Continuous (fun u : ℝ => (15 / 16 : ℝ) * (-4 * u * (1 - u ^ 2))) :=
    continuous_const.mul ((continuous_const.mul continuous_id).mul
      (continuous_const.sub (continuous_id.pow 2)))
  have hc_inner : Continuous (fun u : ℝ =>
      if u ≤ 1 then (15 / 16 : ℝ) * (-4 * u * (1 - u ^ 2)) else 0) :=
    Continuous.if_le hc_poly continuous_const continuous_id continuous_const
      (fun u hu => by subst hu; ring)
  refine Continuous.if_le continuous_const hc_inner continuous_id continuous_const (fun u hu => ?_)
  subst hu; norm_num

lemma hasDerivAt_bell1DPrim (u : ℝ) : HasDerivAt bell1DPrim (bell1D u) u := by
  let P : ℝ → ℝ := fun x => (1 / 2 : ℝ) + (15 / 16 : ℝ) * (x - 2 * x ^ 3 / 3 + x ^ 5 / 5)
  have hP_d : ∀ x : ℝ, HasDerivAt P ((15 / 16 : ℝ) * (1 - x ^ 2) ^ 2) x := by
    intro x; dsimp [P]
    have hd3 : HasDerivAt (fun y : ℝ => y ^ 3) (3 * x ^ 2) x := by simpa using hasDerivAt_pow 3 x
    have hd5 : HasDerivAt (fun y : ℝ => y ^ 5) (5 * x ^ 4) x := by simpa using hasDerivAt_pow 5 x
    have hfull := (hasDerivAt_const x (1 / 2 : ℝ)).add
      (((hasDerivAt_id x).sub ((hd3.const_mul 2).div_const 3) |>.add
        (hd5.div_const 5)).const_mul (15 / 16 : ℝ))
    exact hfull.congr_deriv (by ring)
  rcases lt_trichotomy (|u|) 1 with hin | hbd | hout
  · have hb := abs_lt.mp hin
    have hev : bell1DPrim =ᶠ[nhds u] P := by
      filter_upwards [Ioo_mem_nhds hb.1 hb.2] with x hx
      unfold bell1DPrim
      rw [if_neg (by linarith [hx.1]), if_neg (by linarith [hx.2])]
    refine ((hP_d u).congr_deriv ?_).congr_of_eventuallyEq hev
    unfold bell1D; rw [if_pos hin]
  · rw [bell1D_eq_zero_of_ge (le_of_eq hbd.symm)]
    rcases eq_or_eq_neg_of_abs_eq hbd with rfl | rfl
    · have hv1 : bell1DPrim 1 = 1 := by
        unfold bell1DPrim; rw [if_neg (by norm_num), if_pos (le_refl _)]
      refine hasDerivAt_zero_of_sq_bound (r := 1) (M := 9) zero_lt_one (by norm_num) (fun t ht => ?_)
      rw [hv1]
      by_cases ht0 : 0 ≤ t
      · have hv : bell1DPrim (1 + t) = 1 := by
          unfold bell1DPrim; rw [if_neg (by linarith), if_pos (by linarith)]
        rw [hv, sub_self, abs_zero]; positivity
      · rw [not_le] at ht0
        have ht_b := abs_lt.mp ht
        have hv : bell1DPrim (1 + t) = P (1 + t) := by
          unfold bell1DPrim; rw [if_neg (by linarith [ht_b.1]), if_neg (by linarith)]
        rw [hv]
        have hpoly : P (1 + t) - 1 = (15 / 16 : ℝ) * t ^ 3 * (4 / 3 + t + t ^ 2 / 5) := by
          dsimp [P]; ring
        rw [hpoly, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 15 / 16)]
        have ht3 : |t ^ 3| = t ^ 2 * (-t) := by
          rw [abs_pow, show |t| ^ 3 = |t| ^ 2 * |t| by ring, sq_abs, abs_of_neg ht0]
        rw [ht3]
        have hfac : |4 / 3 + t + t ^ 2 / 5| ≤ 3 := by
          rw [abs_le]; constructor <;> nlinarith [ht_b.1, ht_b.2, sq_nonneg t]
        have hneg_t : 0 ≤ -t ∧ -t ≤ 1 := ⟨by linarith, by linarith [ht_b.1]⟩
        have hcoef : (15 / 16 : ℝ) * (-t) * |4 / 3 + t + t ^ 2 / 5| ≤ 9 := by
          nlinarith [abs_nonneg (4 / 3 + t + t ^ 2 / 5)]
        calc (15 / 16 : ℝ) * (t ^ 2 * (-t)) * |4 / 3 + t + t ^ 2 / 5|
            = ((15 / 16 : ℝ) * (-t) * |4 / 3 + t + t ^ 2 / 5|) * t ^ 2 := by ring
          _ ≤ 9 * t ^ 2 := mul_le_mul_of_nonneg_right hcoef (sq_nonneg t)
    · have hv1 : bell1DPrim (-1) = 0 := by
        unfold bell1DPrim; rw [if_pos (le_refl _)]
      refine hasDerivAt_zero_of_sq_bound (r := 1) (M := 9) zero_lt_one (by norm_num) (fun t ht => ?_)
      rw [hv1, sub_zero]
      by_cases ht0 : t ≤ 0
      · have hv : bell1DPrim (-1 + t) = 0 := by
          unfold bell1DPrim; rw [if_pos (by linarith)]
        rw [hv, abs_zero]; positivity
      · rw [not_le] at ht0
        have ht_b := abs_lt.mp ht
        have hv : bell1DPrim (-1 + t) = P (-1 + t) := by
          unfold bell1DPrim; rw [if_neg (by linarith), if_neg (by linarith [ht_b.2])]
        rw [hv]
        have hpoly : P (-1 + t) = (15 / 16 : ℝ) * t ^ 3 * (4 / 3 - t + t ^ 2 / 5) := by
          dsimp [P]; ring
        rw [hpoly, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 15 / 16)]
        have ht3 : |t ^ 3| = t ^ 2 * t := by
          rw [abs_pow, show |t| ^ 3 = |t| ^ 2 * |t| by ring, sq_abs, abs_of_pos ht0]
        rw [ht3]
        have hfac : |4 / 3 - t + t ^ 2 / 5| ≤ 3 := by
          rw [abs_le]; constructor <;> nlinarith [ht_b.1, ht_b.2, sq_nonneg t]
        have hpos_t : 0 ≤ t ∧ t ≤ 1 := ⟨le_of_lt ht0, by linarith [ht_b.2]⟩
        have hcoef : (15 / 16 : ℝ) * t * |4 / 3 - t + t ^ 2 / 5| ≤ 9 := by
          nlinarith [abs_nonneg (4 / 3 - t + t ^ 2 / 5)]
        calc (15 / 16 : ℝ) * (t ^ 2 * t) * |4 / 3 - t + t ^ 2 / 5|
            = ((15 / 16 : ℝ) * t * |4 / 3 - t + t ^ 2 / 5|) * t ^ 2 := by ring
          _ ≤ 9 * t ^ 2 := mul_le_mul_of_nonneg_right hcoef (sq_nonneg t)
  · rw [bell1D_eq_zero_of_ge (le_of_lt hout)]
    rcases lt_abs.mp hout with hpos | hneg
    · have hev : bell1DPrim =ᶠ[nhds u] (fun _ => (1 : ℝ)) := by
        filter_upwards [Ioi_mem_nhds hpos] with x hx
        unfold bell1DPrim
        rw [if_neg (by linarith [Set.mem_Ioi.mp hx]), if_pos (le_of_lt hx)]
      exact (hasDerivAt_const u (1 : ℝ)).congr_of_eventuallyEq hev
    · have hlt : u < -1 := by linarith
      have hev : bell1DPrim =ᶠ[nhds u] (fun _ => (0 : ℝ)) := by
        filter_upwards [Iio_mem_nhds hlt] with x hx
        unfold bell1DPrim; rw [if_pos (le_of_lt hx)]
      exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hev

lemma cInt_scaled_bell1D_eq_one {w r : ℝ} (hw : |w| ≤ 1) (hr0 : 0 < r) (hr1 : r ≤ 1) :
    cInt (-3) 3 (fun z => (1 / r) * bell1D ((w - z) / r)) = 1 := by
  have hle : (-3 : ℝ) ≤ 3 := by norm_num
  have hw_b := abs_le.mp hw
  let F : ℝ → ℝ := fun z => -bell1DPrim ((w - z) / r)
  have hF_d : ∀ z ∈ Set.Icc (-3 : ℝ) 3,
      HasDerivAt F ((1 / r) * bell1D ((w - z) / r)) z := by
    intro z _
    have h1 : HasDerivAt (fun x : ℝ => (w - x) / r) (-(1 / r)) z := by
      have := ((hasDerivAt_const z w).sub (hasDerivAt_id z)).div_const r
      exact this.congr_deriv (by ring)
    have h2 := (HasDerivAt.comp z (hasDerivAt_bell1DPrim ((w - z) / r)) h1).neg
    exact h2.congr_deriv (by ring)
  have hf_c : ContinuousOn (fun z => (1 / r) * bell1D ((w - z) / r)) (Set.Icc (-3) 3) :=
    (continuous_const.mul (continuous_bell1D.comp
      ((continuous_const.sub continuous_id).div_const r))).continuousOn
  rw [cInt_deriv_eq_sub hle hf_c hF_d]
  have hF3 : F 3 = 0 := by
    dsimp [F]; unfold bell1DPrim
    have harg : (w - 3) / r ≤ -1 := by
      rw [div_le_iff₀ hr0]; linarith [hw_b.2]
    rw [if_pos harg, neg_zero]
  have hFm3 : F (-3) = -1 := by
    dsimp [F]; unfold bell1DPrim
    have harg : 1 ≤ (w - (-3)) / r := by
      rw [le_div_iff₀ hr0]; linarith [hw_b.1]
    rw [if_neg (by linarith), if_pos harg]
  rw [hF3, hFm3]; ring

/-- Product bell kernel `∏_i (1 / r) bell1D((y_i - z_i) / r)` and its `j`-th partial on `CubeBox k`. -/
noncomputable def bellKernel {k : ℕ} (r : ℝ) (y : Fin k → ℝ) (z : CubeBox k) : ℝ :=
  ∏ i : Fin k, ((1 / r) * bell1D ((y i - (z i).1) / r))

noncomputable def bellKernelPartial {k : ℕ} (r : ℝ) (j : Fin k) (y : Fin k → ℝ) (z : CubeBox k) : ℝ :=
  ((1 / r ^ 2) * bell1DDeriv ((y j - (z j).1) / r)) *
    ∏ i ∈ Finset.univ.erase j, ((1 / r) * bell1D ((y i - (z i).1) / r))

lemma continuous_bellKernel_uncurry (k : ℕ) (r : ℝ) :
    Continuous (fun q : (Fin k → ℝ) × CubeBox k => bellKernel r q.1 q.2) := by
  unfold bellKernel
  refine pcont_finsetProd Finset.univ (fun i _ => ?_)
  have hc1 : Continuous (fun q : (Fin k → ℝ) × CubeBox k => q.1 i) :=
    (continuous_apply i).comp continuous_fst
  have hc2 : Continuous (fun q : (Fin k → ℝ) × CubeBox k => (q.2 i).1) :=
    continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd)
  exact pcont_const_mul (1 / r) (continuous_bell1D.comp (pcont_div_const (pcont_sub hc1 hc2) r))

lemma continuous_bellKernelPartial_uncurry (k : ℕ) (r : ℝ) (j : Fin k) :
    Continuous (fun q : (Fin k → ℝ) × CubeBox k => bellKernelPartial r j q.1 q.2) := by
  unfold bellKernelPartial
  have hcj1 : Continuous (fun q : (Fin k → ℝ) × CubeBox k => q.1 j) :=
    (continuous_apply j).comp continuous_fst
  have hcj2 : Continuous (fun q : (Fin k → ℝ) × CubeBox k => (q.2 j).1) :=
    continuous_subtype_val.comp ((continuous_apply j).comp continuous_snd)
  have hhead : Continuous (fun q : (Fin k → ℝ) × CubeBox k =>
      (1 / r ^ 2) * bell1DDeriv ((q.1 j - (q.2 j).1) / r)) :=
    pcont_const_mul (1 / r ^ 2)
      (continuous_bell1DDeriv.comp (pcont_div_const (pcont_sub hcj1 hcj2) r))
  refine pcont_mul hhead (pcont_finsetProd (Finset.univ.erase j) (fun i _ => ?_))
  have hci1 : Continuous (fun q : (Fin k → ℝ) × CubeBox k => q.1 i) :=
    (continuous_apply i).comp continuous_fst
  have hci2 : Continuous (fun q : (Fin k → ℝ) × CubeBox k => (q.2 i).1) :=
    continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd)
  exact pcont_const_mul (1 / r) (continuous_bell1D.comp (pcont_div_const (pcont_sub hci1 hci2) r))

lemma hasDerivAt_finset_prod_real {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {g g' : ι → ℝ → ℝ} {t : ℝ}
    (hd : ∀ i ∈ s, HasDerivAt (g i) (g' i t) t) :
    HasDerivAt (fun x => ∏ i ∈ s, g i x)
      (∑ j ∈ s, g' j t * ∏ i ∈ s.erase j, g i t) t := by
  induction s using Finset.induction_on with
  | empty =>
      simpa using hasDerivAt_const t (1 : ℝ)
  | @insert a s ha ih =>
      have hd_a : HasDerivAt (g a) (g' a t) t := hd a (Finset.mem_insert_self a s)
      have hd_s := ih (fun i hi => hd i (Finset.mem_insert_of_mem hi))
      have hprod_fn : (fun x => ∏ i ∈ insert a s, g i x) =
          (fun x => g a x * ∏ i ∈ s, g i x) := by
        funext x; exact Finset.prod_insert ha
      rw [hprod_fn]
      refine (phd_mul hd_a hd_s).congr_deriv ?_
      rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have haj : a ≠ j := fun h => ha (h ▸ hj)
      rw [Finset.erase_insert_of_ne haj, Finset.prod_insert ((fun h => ha (Finset.mem_of_mem_erase h)))]
      ring

lemma continuous_bellKernel_slice (k : ℕ) (r : ℝ) (y : Fin k → ℝ) :
    Continuous (fun z : CubeBox k => bellKernel r y z) := by
  unfold bellKernel
  refine pcont_finsetProd Finset.univ (fun i _ => ?_)
  have hc : Continuous (fun z : CubeBox k => (z i).1) :=
    continuous_subtype_val.comp (continuous_apply i)
  exact pcont_const_mul (1 / r)
    (continuous_bell1D.comp (pcont_div_const (pcont_sub (pcont_const (y i)) hc) r))

lemma continuous_bellKernelPartial_slice (k : ℕ) (r : ℝ) (j : Fin k) (y : Fin k → ℝ) :
    Continuous (fun z : CubeBox k => bellKernelPartial r j y z) := by
  unfold bellKernelPartial
  have hcj : Continuous (fun z : CubeBox k => (z j).1) :=
    continuous_subtype_val.comp (continuous_apply j)
  have hhead : Continuous (fun z : CubeBox k =>
      (1 / r ^ 2) * bell1DDeriv ((y j - (z j).1) / r)) :=
    pcont_const_mul (1 / r ^ 2)
      (continuous_bell1DDeriv.comp (pcont_div_const (pcont_sub (pcont_const (y j)) hcj) r))
  refine pcont_mul hhead (pcont_finsetProd (Finset.univ.erase j) (fun i _ => ?_))
  have hci : Continuous (fun z : CubeBox k => (z i).1) :=
    continuous_subtype_val.comp (continuous_apply i)
  exact pcont_const_mul (1 / r)
    (continuous_bell1D.comp (pcont_div_const (pcont_sub (pcont_const (y i)) hci) r))

lemma continuous_u_on_cubeBox {k : ℕ} {u : (Fin k → ℝ) → ℝ} (hu : Continuous u) :
    Continuous (fun z : CubeBox k => u (fun i => (z i).1)) :=
  hu.comp (continuous_pi (fun i => continuous_subtype_val.comp (continuous_apply i)))

/-- Globally `C¹` mollified function `mollify r u hu : (Fin k → ℝ) → ℝ` and its explicit gradient. -/
noncomputable def mollify {k : ℕ} (r : ℝ) (u : (Fin k → ℝ) → ℝ) (hu : Continuous u)
    (y : Fin k → ℝ) : ℝ :=
  (cubeIntegral k).eval
    (fun z : CubeBox k => u (fun i => (z i).1) * bellKernel r y z)
    (pcont_mul (continuous_u_on_cubeBox hu) (continuous_bellKernel_slice k r y))

noncomputable def mollifyGrad {k : ℕ} (r : ℝ) (u : (Fin k → ℝ) → ℝ) (hu : Continuous u)
    (y : Fin k → ℝ) (j : Fin k) : ℝ :=
  (cubeIntegral k).eval
    (fun z : CubeBox k => u (fun i => (z i).1) * bellKernelPartial r j y z)
    (pcont_mul (continuous_u_on_cubeBox hu) (continuous_bellKernelPartial_slice k r j y))

theorem mollify_hasContPartialsOn {k : ℕ} {r : ℝ} (hr : r ≠ 0)
    {u : (Fin k → ℝ) → ℝ} (hu : Continuous u) :
    Continuous (mollify r u hu) ∧
    HasContPartialsOn Set.univ (mollify r u hu) (mollifyGrad r u hu) := by
  have hu_box : Continuous (fun z : CubeBox k => u (fun i => (z i).1)) :=
    continuous_u_on_cubeBox hu
  have hu_snd : Continuous (fun q : (Fin k → ℝ) × CubeBox k => u (fun i => (q.2 i).1)) :=
    hu_box.comp continuous_snd
  have hu_line_snd : Continuous (fun q : ℝ × CubeBox k => u (fun i => (q.2 i).1)) :=
    hu_box.comp continuous_snd
  have hcont : Continuous (mollify r u hu) := by
    have hG0 : Continuous (fun q : (Fin k → ℝ) × CubeBox k =>
        u (fun i => (q.2 i).1) * bellKernel r q.1 q.2) :=
      pcont_mul hu_snd (continuous_bellKernel_uncurry k r)
    have hpar := (cubeIntegral k).continuous_param hG0
    have heq : mollify r u hu = fun y =>
        (cubeIntegral k).eval (fun z => u (fun i => (z i).1) * bellKernel r y z)
          (hG0.comp (continuous_const.prodMk continuous_id)) := by
      funext y; unfold mollify; exact (cubeIntegral k).eval_congr _ _ (fun _ => rfl)
    rw [heq]; exact hpar
  refine ⟨hcont, ?_⟩
  refine ⟨fun j => ?_, fun y _ v => ?_⟩
  · have hGj : Continuous (fun q : (Fin k → ℝ) × CubeBox k =>
        u (fun i => (q.2 i).1) * bellKernelPartial r j q.1 q.2) :=
      pcont_mul hu_snd (continuous_bellKernelPartial_uncurry k r j)
    have hpar := (cubeIntegral k).continuous_param hGj
    have heq : (fun y => mollifyGrad r u hu y j) = fun y =>
        (cubeIntegral k).eval (fun z => u (fun i => (z i).1) * bellKernelPartial r j y z)
          (hGj.comp (continuous_const.prodMk continuous_id)) := by
      funext y; unfold mollifyGrad; exact (cubeIntegral k).eval_congr _ _ (fun _ => rfl)
    rw [heq]; exact hpar.continuousOn
  · have hker_line : Continuous (fun q : ℝ × CubeBox k =>
        bellKernel r (fun i => y i + q.1 * v i) q.2) := by
      unfold bellKernel
      refine pcont_finsetProd Finset.univ (fun i _ => ?_)
      have hc1 : Continuous (fun q : ℝ × CubeBox k => y i + q.1 * v i) :=
        pcont_add (pcont_const (y i)) (pcont_mul continuous_fst (pcont_const (v i)))
      have hc2 : Continuous (fun q : ℝ × CubeBox k => (q.2 i).1) :=
        continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd)
      exact pcont_const_mul (1 / r) (continuous_bell1D.comp (pcont_div_const (pcont_sub hc1 hc2) r))
    have hkerP_line : ∀ j : Fin k, Continuous (fun q : ℝ × CubeBox k =>
        bellKernelPartial r j (fun i => y i + q.1 * v i) q.2) := by
      intro j; unfold bellKernelPartial
      have hcj1 : Continuous (fun q : ℝ × CubeBox k => y j + q.1 * v j) :=
        pcont_add (pcont_const (y j)) (pcont_mul continuous_fst (pcont_const (v j)))
      have hcj2 : Continuous (fun q : ℝ × CubeBox k => (q.2 j).1) :=
        continuous_subtype_val.comp ((continuous_apply j).comp continuous_snd)
      have hhead := pcont_const_mul (1 / r ^ 2)
        (continuous_bell1DDeriv.comp (pcont_div_const (pcont_sub hcj1 hcj2) r))
      refine pcont_mul hhead (pcont_finsetProd (Finset.univ.erase j) (fun i _ => ?_))
      have hci1 : Continuous (fun q : ℝ × CubeBox k => y i + q.1 * v i) :=
        pcont_add (pcont_const (y i)) (pcont_mul continuous_fst (pcont_const (v i)))
      have hci2 : Continuous (fun q : ℝ × CubeBox k => (q.2 i).1) :=
        continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd)
      exact pcont_const_mul (1 / r)
        (continuous_bell1D.comp (pcont_div_const (pcont_sub hci1 hci2) r))
    let F : ℝ × CubeBox k → ℝ :=
      fun q => u (fun i => (q.2 i).1) * bellKernel r (fun i => y i + q.1 * v i) q.2
    let F' : ℝ × CubeBox k → ℝ :=
      fun q => ∑ j : Fin k,
        (u (fun i => (q.2 i).1) * bellKernelPartial r j (fun i => y i + q.1 * v i) q.2) * v j
    have hF_c : Continuous F := pcont_mul hu_line_snd hker_line
    have hF'_c : Continuous F' :=
      continuous_finsetSum Finset.univ (fun j _ =>
        pcont_mul (pcont_mul hu_line_snd (hkerP_line j)) (pcont_const (v j)))
    have hF_d : ∀ (t : ℝ) (z : CubeBox k), HasDerivAt (fun s => F (s, z)) (F' (t, z)) t := by
      intro t z
      have hd_prod := hasDerivAt_finset_prod_real (s := Finset.univ)
        (g := fun i s => (1 / r) * bell1D (((y i + s * v i) - (z i).1) / r))
        (g' := fun i s => (1 / r ^ 2) * bell1DDeriv (((y i + s * v i) - (z i).1) / r) * v i)
        (t := t) (fun i _ => by
          have hlin : HasDerivAt (fun s : ℝ => ((y i + s * v i) - (z i).1) / r) (v i / r) t := by
            have h1 : HasDerivAt (fun s : ℝ => y i + s * v i) (v i) t :=
              (phd_add (hasDerivAt_const t (y i)) ((hasDerivAt_id' t).mul_const (v i))).congr_deriv (by ring)
            have h2 : HasDerivAt (fun s : ℝ => (y i + s * v i) - (z i).1) (v i) t :=
              (phd_sub h1 (hasDerivAt_const t (z i).1)).congr_deriv (by ring)
            exact phd_div_const h2 r
          have hcomp := phd_const_mul (1 / r) (HasDerivAt.comp t
            (hasDerivAt_bell1D (((y i + t * v i) - (z i).1) / r)) hlin)
          refine hcomp.congr_deriv ?_
          field_simp [hr])
      refine (phd_const_mul (u (fun i => (z i).1)) hd_prod).congr_deriv ?_
      dsimp [F']; unfold bellKernelPartial
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    have hparam := (cubeIntegral k).hasDerivAt_param hF_c hF'_c hF_d 0
    have hF_eq : (fun t : ℝ => mollify r u hu (fun i => y i + t * v i)) =
        (fun t : ℝ => (cubeIntegral k).eval (fun z => F (t, z))
          (hF_c.comp (continuous_const.prodMk continuous_id))) := by
      funext t; unfold mollify
      exact (cubeIntegral k).eval_congr _ _ (fun _ => rfl)
    rw [hF_eq]
    refine hparam.congr_deriv ?_
    have h0_pt : (fun i : Fin k => y i + (0 : ℝ) * v i) = y := by funext i; simp
    let term : Fin k → CubeBox k → ℝ :=
      fun j z => (u (fun i => (z i).1) * bellKernelPartial r j y z) * v j
    have hterm_c : ∀ j : Fin k, Continuous (term j) := fun j =>
      pcont_mul (pcont_mul hu_box (continuous_bellKernelPartial_slice k r j y)) (pcont_const (v j))
    have hF'0 : ∀ z : CubeBox k, F' (0, z) = ∑ j : Fin k, term j z := by
      intro z; dsimp [F', term]; rw [h0_pt]
    rw [(cubeIntegral k).eval_congr _ (continuous_finsetSum Finset.univ (fun j _ => hterm_c j)) hF'0]
    have hsum_eval :
        ∀ (s : Finset (Fin k)),
          (cubeIntegral k).eval (fun z => ∑ j ∈ s, term j z)
            (continuous_finsetSum s (fun j _ => hterm_c j)) =
          ∑ j ∈ s, (cubeIntegral k).eval (term j) (hterm_c j) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
          rw [(cubeIntegral k).eval_congr _ (pcont_const 0) (fun _ => by simp),
            (cubeIntegral k).map_zero, Finset.sum_empty]
      | @insert a s ha ih =>
          have hcs : Continuous (fun z => ∑ j ∈ s, term j z) :=
            continuous_finsetSum s (fun j _ => hterm_c j)
          rw [(cubeIntegral k).eval_congr _ (pcont_add (hterm_c a) hcs)
            (fun z => Finset.sum_insert ha),
            (cubeIntegral k).map_add _ _ (hterm_c a) hcs (hab := pcont_add (hterm_c a) hcs),
            ih, Finset.sum_insert ha]
    rw [hsum_eval Finset.univ]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    unfold mollifyGrad
    have hbase_c : Continuous (fun z : CubeBox k => u (fun i => (z i).1) * bellKernelPartial r j y z) :=
      pcont_mul hu_box (continuous_bellKernelPartial_slice k r j y)
    rw [(cubeIntegral k).eval_congr _ (pcont_const_mul (v j) hbase_c) (fun z => by dsimp [term]; ring),
      (cubeIntegral k).map_const_mul (v j) _ hbase_c (hcf := pcont_const_mul (v j) hbase_c)]
    ring

/-- Uniform approximation on `UnitSphere (m + 1)` of any continuous `u : ℝ^{m+2} → ℝ` by `C¹`
mollifications `mollify r u hu`. -/
theorem mollify_uniform_approx_on_unitSphere {m : ℕ}
    {u : (Fin (m + 2) → ℝ) → ℝ} (hu : Continuous u)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧
      ∀ p : UnitSphere (m + 1), |mollify r u hu p.1 - u p.1| ≤ ε := by
  let box3 : Set (Fin (m + 2) → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (-3 : ℝ) 3)
  have hbox_compact : IsCompact box3 := isCompact_univ_pi (fun _ => isCompact_Icc)
  have huc := hbox_compact.uniformContinuousOn_of_continuous hu.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨η, hη_pos, hη⟩ := huc ε hε
  let r : ℝ := min 1 (η / 2)
  have hr_pos : 0 < r := lt_min zero_lt_one (half_pos hη_pos)
  have hr_le1 : r ≤ 1 := min_le_left _ _
  refine ⟨r, hr_pos, hr_le1, fun p => ?_⟩
  have hp_coord : ∀ i : Fin (m + 2), |p.1 i| ≤ 1 := by
    intro i
    have hsq : (p.1 i) ^ 2 ≤ 1 := by
      have hle : (p.1 i) ^ 2 ≤ vecNormSq p.1 :=
        Finset.single_le_sum (fun j _ => sq_nonneg (p.1 j)) (Finset.mem_univ i)
      linarith [p.2]
    have : |p.1 i| ^ 2 ≤ (1 : ℝ) ^ 2 := by simpa [sq_abs] using hsq
    nlinarith [abs_nonneg (p.1 i)]
  have hker_c : Continuous (fun z : CubeBox (m + 2) => bellKernel r p.1 z) :=
    (continuous_bellKernel_uncurry (m + 2) r).comp (continuous_const.prodMk continuous_id)
  have hker_int : (cubeIntegral (m + 2)).eval (fun z => bellKernel r p.1 z) hker_c = 1 := by
    let h1d : Fin (m + 2) → ℝ → ℝ := fun i t => (1 / r) * bell1D ((p.1 i - t) / r)
    have hh1d : ∀ i : Fin (m + 2), Continuous (h1d i) := fun i =>
      pcont_const_mul (1 / r)
        (continuous_bell1D.comp (pcont_div_const (pcont_sub (pcont_const (p.1 i)) continuous_id) r))
    have hprod := cubeIntegral_prod (m + 2) h1d hh1d
    have hcongr_p :
        (cubeIntegral (m + 2)).eval (fun z => bellKernel r p.1 z) hker_c =
        (cubeIntegral (m + 2)).eval (fun z => ∏ i : Fin (m + 2), h1d i (z i).1)
          (continuous_finsetProd Finset.univ (fun i _ =>
            (hh1d i).comp (continuous_subtype_val.comp (continuous_apply i)))) :=
      (cubeIntegral (m + 2)).eval_congr _ _ (fun _ => rfl)
    rw [hcongr_p, hprod]
    have h1 : ∀ i : Fin (m + 2), cInt (-3) 3 (h1d i) = 1 :=
      fun i => cInt_scaled_bell1D_eq_one (hp_coord i) hr_pos hr_le1
    simp_rw [h1, Finset.prod_const_one]
  have hker_nn : ∀ z : CubeBox (m + 2), 0 ≤ bellKernel r p.1 z := by
    intro z; unfold bellKernel
    exact Finset.prod_nonneg (fun i _ => mul_nonneg (by positivity) (bell1D_nonneg _))
  have hpt_bound : ∀ z : CubeBox (m + 2),
      |u (fun i => (z i).1) - u p.1| * bellKernel r p.1 z ≤ ε * bellKernel r p.1 z := by
    intro z
    by_cases hclose : ∀ i : Fin (m + 2), |p.1 i - (z i).1| < r
    · have hz_mem : (fun i => (z i).1) ∈ box3 := fun i _ => (z i).2
      have hp_mem : p.1 ∈ box3 := fun i _ => by
        have hb := abs_le.mp (hp_coord i); constructor <;> linarith
      have hdist : dist (fun i => (z i).1) p.1 < η := by
        rw [dist_pi_lt_iff hη_pos]
        intro i; rw [Real.dist_eq, abs_sub_comm]
        exact lt_of_lt_of_le (hclose i) (le_trans (min_le_right _ _) (by linarith))
      have hu_lt : |u (fun i => (z i).1) - u p.1| ≤ ε := by
        rw [← Real.dist_eq]; exact le_of_lt (hη _ hz_mem _ hp_mem hdist)
      exact mul_le_mul_of_nonneg_right hu_lt (hker_nn z)
    · push Not at hclose
      rcases hclose with ⟨i₀, hi₀⟩
      have hzero : bellKernel r p.1 z = 0 := by
        unfold bellKernel
        refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
        have h1 : 1 ≤ |(p.1 i₀ - (z i₀).1) / r| := by
          rw [abs_div, abs_of_pos hr_pos, one_le_div hr_pos]; exact hi₀
        rw [bell1D_eq_zero_of_ge h1, mul_zero]
      rw [hzero, mul_zero, mul_zero]
  have hu_box : Continuous (fun z : CubeBox (m + 2) => u (fun i => (z i).1)) :=
    continuous_u_on_cubeBox hu
  have hslice_c : Continuous (fun z : CubeBox (m + 2) => bellKernel r p.1 z) :=
    continuous_bellKernel_slice (m + 2) r p.1
  have hdiff_c : Continuous (fun z : CubeBox (m + 2) => (u (fun i => (z i).1) - u p.1) * bellKernel r p.1 z) :=
    pcont_mul (pcont_sub hu_box (pcont_const (u p.1))) hslice_c
  have hdiff_eq :
      mollify r u hu p.1 - u p.1 =
        (cubeIntegral (m + 2)).eval
          (fun z => (u (fun i => (z i).1) - u p.1) * bellKernel r p.1 z) hdiff_c := by
    unfold mollify
    have hker_int' : (cubeIntegral (m + 2)).eval (fun z => bellKernel r p.1 z) hslice_c = 1 := by
      rw [(cubeIntegral (m + 2)).eval_congr hslice_c hker_c (fun _ => rfl)]; exact hker_int
    have h1 : u p.1 = (cubeIntegral (m + 2)).eval
        (fun z => u p.1 * bellKernel r p.1 z) (pcont_const_mul (u p.1) hslice_c) := by
      rw [(cubeIntegral (m + 2)).map_const_mul (u p.1) _ hslice_c (hcf := pcont_const_mul _ hslice_c),
        hker_int', mul_one]
    have hmul_c := pcont_mul hu_box hslice_c
    have hconst_c := pcont_const_mul (u p.1) hslice_c
    have hsub_eq := (cubeIntegral (m + 2)).map_sub
      (fun z => u (fun i => (z i).1) * bellKernel r p.1 z)
      (fun z => u p.1 * bellKernel r p.1 z)
      hmul_c hconst_c (hs := pcont_sub hmul_c hconst_c)
    have hcongr_sub :
        (cubeIntegral (m + 2)).eval
          (fun z => u (fun i => (z i).1) * bellKernel r p.1 z - u p.1 * bellKernel r p.1 z)
          (pcont_sub hmul_c hconst_c) =
        (cubeIntegral (m + 2)).eval
          (fun z => (u (fun i => (z i).1) - u p.1) * bellKernel r p.1 z) hdiff_c :=
      (cubeIntegral (m + 2)).eval_congr _ _ (fun z => by ring)
    change (cubeIntegral (m + 2)).eval (fun z => u (fun i => (z i).1) * bellKernel r p.1 z) hmul_c - u p.1 = _
    linarith
  rw [hdiff_eq]
  have habs := (cubeIntegral (m + 2)).abs_eval_le hdiff_c (pcont_const_mul ε hker_c)
    (fun z => by
      rw [abs_mul, abs_of_nonneg (hker_nn z)]
      exact hpt_bound z)
  rw [(cubeIntegral (m + 2)).map_const_mul ε _ hker_c (hcf := pcont_const_mul ε hker_c),
    hker_int, mul_one] at habs
  exact habs

end TruthMines.YauMinimalHypersurfaceEigenvalue
