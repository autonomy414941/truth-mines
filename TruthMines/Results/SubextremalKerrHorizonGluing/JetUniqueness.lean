module

public import TruthMines.Results.SubextremalKerrHorizonGluing.VacuumTransport

@[expose] public section

noncomputable section

open Filter Finset Function Matrix MeasureTheory Real Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing

open TruthMines.BlackHoleUniqueness

set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

/-! ### 3. Ray-Open Jet Uniqueness, Two-Chart / `R_π` Symmetries, and Two-Jet Collar Matching -/

/-- Locality of `ricci4` and its partial derivatives `pderiv4 α (ricci4 · μ ν)` on open sets. -/
lemma ricci4_and_pderiv4_eq_on_open {h₁ h₂ : Sym2Field4} {Ω : Set Vec4}
    (hΩ : IsOpen Ω) (heq : ∀ y ∈ Ω, h₁ y = h₂ y) :
    (∀ w ∈ Ω, ∀ μ ν : Fin 4, ricci4 h₁ w μ ν = ricci4 h₂ w μ ν) ∧
    (∀ w ∈ Ω, ∀ α μ ν : Fin 4,
      pderiv4 α (fun y => ricci4 h₁ y μ ν) w =
        pderiv4 α (fun y => ricci4 h₂ y μ ν) w) := by
  have hp1 : ∀ y ∈ Ω, ∀ m p q : Fin 4,
      pderiv4 m (fun u => h₁ u p q) y = pderiv4 m (fun u => h₂ u p q) y := by
    intro y hy m p q
    refine pderiv4_eq_of_eventuallyEq ?_ m
    filter_upwards [hΩ.mem_nhds hy] with u hu using congr_fun (congr_fun (heq u hu) p) q
  have hchr : ∀ y ∈ Ω, ∀ σ a b : Fin 4, christoffel4 h₁ y σ a b = christoffel4 h₂ y σ a b := by
    intro y hy σ a b
    unfold christoffel4
    rw [heq y hy]
    congr 1
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [hp1 y hy a b ρ, hp1 y hy b a ρ, hp1 y hy ρ a b]
  have hp_chr : ∀ y ∈ Ω, ∀ m σ a b : Fin 4,
      pderiv4 m (fun u => christoffel4 h₁ u σ a b) y =
        pderiv4 m (fun u => christoffel4 h₂ u σ a b) y := by
    intro y hy m σ a b
    refine pderiv4_eq_of_eventuallyEq ?_ m
    filter_upwards [hΩ.mem_nhds hy] with u hu using hchr u hu σ a b
  have hriem : ∀ y ∈ Ω, ∀ r p s q : Fin 4, riemann4 h₁ y r p s q = riemann4 h₂ y r p s q := by
    intro y hy r p s q
    unfold riemann4
    rw [hp_chr y hy s r q p, hp_chr y hy q r s p]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hchr y hy r s m, hchr y hy m q p, hchr y hy r q m, hchr y hy m s p]
  have hric : ∀ w ∈ Ω, ∀ μ ν : Fin 4, ricci4 h₁ w μ ν = ricci4 h₂ w μ ν := by
    intro w hw μ ν
    unfold ricci4
    exact Finset.sum_congr rfl fun m _ => hriem w hw m μ m ν
  refine ⟨hric, fun w hw α μ ν => ?_⟩
  refine pderiv4_eq_of_eventuallyEq ?_ α
  filter_upwards [hΩ.mem_nhds hw] with y hy using hric y hy μ ν

/-- **Ray-Open Linear `v`-Transport Uniqueness**:
On any open subset `W ⊆ Vec4`, if `y₁, y₂ : Vec4 → (Fin n → ℝ)` are `C^1` on `W`, `u`-independent
on `W`, agree at `{w ∈ W | w 0 = 0 ∧ w 1 = v₀}`, and satisfy the same linear `v`-ODE
`pderiv4 1 (y · i) w = A w (y w) i + F w i` along `{w ∈ W | w 0 = 0}`, then `y₁ z = y₂ z` at every
point `z ∈ W` whose `{u = 0}` `v`-ray `s ∈ [0, 1] ↦ rayToZ4 v₀ s z` lies in `W`. -/
theorem unique_linear_v_ode_on_ray_open {n : ℕ} {v₀ : ℝ} {W : Set Vec4}
    (hW_open : IsOpen W)
    {A : Vec4 → ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ))} (hA : ContinuousOn A W)
    {F : Vec4 → (Fin n → ℝ)}
    {y₁ y₂ : Vec4 → (Fin n → ℝ)}
    (hy₁_cd : ContDiffOn ℝ 1 y₁ W)
    (hy₂_cd : ContDiffOn ℝ 1 y₂ W)
    (hy₁_proj : ∀ w ∈ W, y₁ (projH4 w) = y₁ w)
    (hy₂_proj : ∀ w ∈ W, y₂ (projH4 w) = y₂ w)
    (hinit : ∀ w ∈ W, w 0 = 0 → w 1 = v₀ → y₁ w = y₂ w)
    (hode₁ : ∀ w ∈ W, w 0 = 0 → ∀ i : Fin n,
      pderiv4 1 (fun u => y₁ u i) w = A w (y₁ w) i + F w i)
    (hode₂ : ∀ w ∈ W, w 0 = 0 → ∀ i : Fin n,
      pderiv4 1 (fun u => y₂ u i) w = A w (y₂ w) i + F w i)
    {z : Vec4} (hz : z ∈ W)
    (hray_W : ∀ s ∈ Icc (0 : ℝ) 1, rayToZ4 v₀ s z ∈ W) :
    y₁ z = y₂ z := by
  let γ : ℝ → Vec4 := fun s => rayToZ4 v₀ s z
  have hγ_eq : ∀ s : ℝ, γ s = mkVec4 0 v₀ (z 2) (z 3) + s • ((z 1 - v₀) • basisVec4 1) := by
    intro s; ext j; fin_cases j <;> simp [γ, rayToZ4_eq_mkVec4, basisVec4_apply]; ring
  have hγ_cont : Continuous γ := by
    rw [show γ = fun s : ℝ => mkVec4 0 v₀ (z 2) (z 3) + s • ((z 1 - v₀) • basisVec4 1) from
      funext hγ_eq]
    exact continuous_const.add (continuous_id.smul continuous_const)
  have hγ_zero : ∀ s : ℝ, (γ s) 0 = 0 := fun s => by simp [γ, rayToZ4_eq_mkVec4]
  let g : ℝ → (Fin n → ℝ) := fun s => y₁ (γ s) - y₂ (γ s)
  have hg0 : g 0 = 0 := by
    dsimp [g, γ]
    have h0W : rayToZ4 v₀ 0 z ∈ W := hray_W 0 ⟨le_rfl, zero_le_one⟩
    have h01 : (rayToZ4 v₀ 0 z) 1 = v₀ := by simp [rayToZ4_eq_mkVec4]
    rw [hinit _ h0W (hγ_zero 0) h01, sub_self]
  -- Bound `‖A (γ s)‖` on the compact interval `[0, 1]`:
  have hAγ_cont : ContinuousOn (fun s : ℝ => ‖A (γ s)‖) (Icc 0 1) :=
    continuous_norm.comp_continuousOn (hA.comp hγ_cont.continuousOn hray_W)
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hAγ_cont
  let M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right M₀ 0
  have hM_bd : ∀ s ∈ Icc (0 : ℝ) 1, ‖A (γ s)‖ ≤ M := fun s hs =>
    le_trans (le_trans (le_abs_self _) (by simpa [Real.norm_eq_abs] using hM₀ s hs))
      (le_max_left M₀ 0)
  let E : ℝ → ℝ := fun s => ∑ i : Fin n, (g s i) ^ 2
  have hE_nn : ∀ s : ℝ, 0 ≤ E s := fun s => Finset.sum_nonneg fun i _ => sq_nonneg (g s i)
  have hnorm_sq : ∀ v : Fin n → ℝ, ‖v‖ ≤ Real.sqrt (∑ j : Fin n, (v j) ^ 2) := by
    intro v
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun j => ?_
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt
      (Finset.single_le_sum (fun k _ => sq_nonneg (v k)) (Finset.mem_univ j))
  have hg_deriv : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i : Fin n,
      HasDerivAt (fun r => g r i) ((z 1 - v₀) * (A (γ s) (g s) i)) s := by
    intro s hs i
    have hws : γ s ∈ W := hray_W s hs
    let proj_i : (Fin n → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i
    have hy1_d : DifferentiableAt ℝ (fun u => y₁ u i) (γ s) :=
      ((proj_i.contDiff.comp_contDiffOn hy₁_cd).contDiffAt (hW_open.mem_nhds hws)).differentiableAt
        one_ne_zero
    have hy2_d : DifferentiableAt ℝ (fun u => y₂ u i) (γ s) :=
      ((proj_i.contDiff.comp_contDiffOn hy₂_cd).contDiffAt (hW_open.mem_nhds hws)).differentiableAt
        one_ne_zero
    have hd_d : DifferentiableAt ℝ (fun u => y₁ u i - y₂ u i) (γ s) := hy1_d.sub hy2_d
    have hray_fd : HasFDerivAt γ
        (ContinuousLinearMap.toSpanSingleton ℝ ((z 1 - v₀) • basisVec4 1)) s := by
      rw [show γ = fun r : ℝ => mkVec4 0 v₀ (z 2) (z 3) + id r • ((z 1 - v₀) • basisVec4 1) from
        funext hγ_eq]
      have h1 := ((hasDerivAt_id s).smul_const ((z 1 - v₀) • basisVec4 1)).hasFDerivAt.const_add
        (mkVec4 0 v₀ (z 2) (z 3))
      rwa [one_smul] at h1
    have hcomp := (hd_d.hasFDerivAt.comp s hray_fd).hasDerivAt
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      one_smul, map_smul, smul_eq_mul] at hcomp
    have hp_eq : fderiv ℝ (fun u => y₁ u i - y₂ u i) (γ s) (basisVec4 1) = A (γ s) (g s) i := by
      change pderiv4 1 (fun u => y₁ u i - y₂ u i) (γ s) = _
      rw [pderiv4_sub hy1_d hy2_d 1, hode₁ _ hws (hγ_zero s) i, hode₂ _ hws (hγ_zero s) i]
      have hmap : A (γ s) (y₁ (γ s) - y₂ (γ s)) i =
          A (γ s) (y₁ (γ s)) i - A (γ s) (y₂ (γ s)) i := by
        rw [map_sub]; rfl
      dsimp [g]; rw [hmap]; ring
    rwa [hp_eq] at hcomp
  let L : ℝ := 2 * |z 1 - v₀| * (n : ℝ) * M
  let φ : ℝ → ℝ := fun s => Real.exp (-L * s) * E s
  have hφ_deriv : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt φ
        (Real.exp (-L * s) *
          ((∑ i : Fin n, 2 * g s i * ((z 1 - v₀) * A (γ s) (g s) i)) - L * E s)) s := by
    intro s hs
    have hE_d : HasDerivAt E
        (∑ i : Fin n, 2 * g s i * ((z 1 - v₀) * A (γ s) (g s) i)) s := by
      dsimp [E]
      have hsum := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => (hg_deriv s hs i).pow 2
      simpa [Nat.cast_ofNat, pow_one] using hsum
    have hexp_d : HasDerivAt (fun r : ℝ => Real.exp (-L * r))
        (Real.exp (-L * s) * (-L)) s := by
      simpa using ((hasDerivAt_id s).const_mul (-L)).exp
    exact (hexp_d.mul hE_d).congr_deriv (by ring)
  have hφ_anti : AntitoneOn φ (Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) ?_ ?_ ?_
    · exact fun s hs => (hφ_deriv s hs).continuousAt.continuousWithinAt
    · exact fun s hs => (hφ_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      have hs_cc : s ∈ Icc (0 : ℝ) 1 := interior_subset hs
      rw [(hφ_deriv s hs_cc).deriv]
      refine mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _)) (sub_nonpos.mpr ?_)
      have hterm : ∀ i : Fin n,
          2 * g s i * ((z 1 - v₀) * A (γ s) (g s) i) ≤ 2 * |z 1 - v₀| * M * E s := by
        intro i
        have h1 : |g s i| ≤ Real.sqrt (E s) := by
          have h0 := le_trans (norm_le_pi_norm (g s) i) (hnorm_sq (g s))
          simpa [Real.norm_eq_abs] using h0
        have h2 : |A (γ s) (g s) i| ≤ M * Real.sqrt (E s) := by
          have ha1 : |A (γ s) (g s) i| ≤ ‖A (γ s) (g s)‖ := by
            simpa [Real.norm_eq_abs] using norm_le_pi_norm (A (γ s) (g s)) i
          have ha2 : ‖A (γ s) (g s)‖ ≤ M * Real.sqrt (E s) :=
            le_trans (ContinuousLinearMap.le_opNorm (A (γ s)) (g s))
              (mul_le_mul (hM_bd s hs_cc) (hnorm_sq (g s)) (norm_nonneg _) hM_nn)
          exact le_trans ha1 ha2
        have habs : |2 * g s i * ((z 1 - v₀) * A (γ s) (g s) i)| ≤
            2 * |z 1 - v₀| * (M * (Real.sqrt (E s) * Real.sqrt (E s))) := by
          calc |2 * g s i * ((z 1 - v₀) * A (γ s) (g s) i)|
              = 2 * |z 1 - v₀| * (|g s i| * |A (γ s) (g s) i|) := by
                rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
            _ ≤ 2 * |z 1 - v₀| * (Real.sqrt (E s) * (M * Real.sqrt (E s))) := by
                refine mul_le_mul_of_nonneg_left
                  (mul_le_mul h1 h2 (abs_nonneg _) (Real.sqrt_nonneg _))
                  (mul_nonneg (by norm_num) (abs_nonneg _))
            _ = 2 * |z 1 - v₀| * (M * (Real.sqrt (E s) * Real.sqrt (E s))) := by ring
        rw [Real.mul_self_sqrt (hE_nn s)] at habs
        exact le_trans (le_abs_self _) (by linarith [habs])
      calc (∑ i : Fin n, 2 * g s i * ((z 1 - v₀) * A (γ s) (g s) i))
          ≤ ∑ _i : Fin n, (2 * |z 1 - v₀| * M * E s) :=
            Finset.sum_le_sum fun i _ => hterm i
        _ = L * E s := by simp [L]; ring
  have hφ1_le : φ 1 ≤ φ 0 :=
    hφ_anti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have hφ0 : φ 0 = 0 := by simp [φ, E, hg0]
  have hφ1_nn : 0 ≤ φ 1 := mul_nonneg (le_of_lt (Real.exp_pos _)) (hE_nn 1)
  have hφ1_zero : φ 1 = 0 := le_antisymm (hφ0 ▸ hφ1_le) hφ1_nn
  have hE1_zero : E 1 = 0 :=
    (mul_eq_zero.mp hφ1_zero).resolve_left (ne_of_gt (Real.exp_pos _))
  have hg1_zero : ∀ i : Fin n, g 1 i = 0 := by
    intro i
    have hsq0 : (g 1 i) ^ 2 = 0 :=
      le_antisymm
        (hE1_zero ▸ Finset.single_le_sum (fun j _ => sq_nonneg (g 1 j)) (Finset.mem_univ i))
        (sq_nonneg _)
    exact sq_eq_zero_iff.mp hsq0
  have hγ1 : γ 1 = projH4 z := by
    ext j; fin_cases j <;> simp [γ, rayToZ4_eq_mkVec4, projH4_eq_mkVec4]
  ext i
  have hgi := hg1_zero i
  dsimp [g] at hgi
  rw [hγ1, hy₁_proj z hz, hy₂_proj z hz] at hgi
  exact sub_eq_zero.mp hgi

/-! #### 3.2 Stage-by-Stage Two-Jet (`toStage6`) and Three-Jet Uniqueness on Ray-Open Sets -/

/-- `u`-independence (`f (projH4 w) = f w`) of all 19 coefficient fields of `J` on `W`. -/
def JetDataProjInvOn4 (W : Set Vec4) (J : DoubleNullJetData4) : Prop :=
  ∀ w ∈ W,
    J.Ω₀ (projH4 w) = J.Ω₀ w ∧ J.g22 (projH4 w) = J.g22 w ∧
    J.g23 (projH4 w) = J.g23 w ∧ J.g33 (projH4 w) = J.g33 w ∧
    J.b12 (projH4 w) = J.b12 w ∧ J.b13 (projH4 w) = J.b13 w ∧
    J.k22 (projH4 w) = J.k22 w ∧ J.k23 (projH4 w) = J.k23 w ∧ J.k33 (projH4 w) = J.k33 w ∧
    J.w1 (projH4 w) = J.w1 w ∧
    J.b22 (projH4 w) = J.b22 w ∧ J.b23 (projH4 w) = J.b23 w ∧
    J.h22 (projH4 w) = J.h22 w ∧ J.h23 (projH4 w) = J.h23 w ∧ J.h33 (projH4 w) = J.h33 w ∧
    J.w2 (projH4 w) = J.w2 w ∧
    J.b32 (projH4 w) = J.b32 w ∧ J.b33 (projH4 w) = J.b33 w ∧ J.tau3 (projH4 w) = J.tau3 w

/-- Agreement of the 16 two-jet (`toStage6`) fields of `J₁` and `J₂` on `W`. -/
def JetDataEqOnStage6_4 (W : Set Vec4) (J₁ J₂ : DoubleNullJetData4) : Prop :=
  ∀ w ∈ W,
    J₁.Ω₀ w = J₂.Ω₀ w ∧ J₁.g22 w = J₂.g22 w ∧ J₁.g23 w = J₂.g23 w ∧ J₁.g33 w = J₂.g33 w ∧
    J₁.b12 w = J₂.b12 w ∧ J₁.b13 w = J₂.b13 w ∧
    J₁.k22 w = J₂.k22 w ∧ J₁.k23 w = J₂.k23 w ∧ J₁.k33 w = J₂.k33 w ∧
    J₁.w1 w = J₂.w1 w ∧
    J₁.b22 w = J₂.b22 w ∧ J₁.b23 w = J₂.b23 w ∧
    J₁.h22 w = J₂.h22 w ∧ J₁.h23 w = J₂.h23 w ∧ J₁.h33 w = J₂.h33 w ∧
    J₁.w2 w = J₂.w2 w

/-- Agreement of all 19 three-jet fields of `J₁` and `J₂` on `W`. -/
def JetDataEqOn4 (W : Set Vec4) (J₁ J₂ : DoubleNullJetData4) : Prop :=
  ∀ w ∈ W,
    J₁.Ω₀ w = J₂.Ω₀ w ∧ J₁.g22 w = J₂.g22 w ∧ J₁.g23 w = J₂.g23 w ∧ J₁.g33 w = J₂.g33 w ∧
    J₁.b12 w = J₂.b12 w ∧ J₁.b13 w = J₂.b13 w ∧
    J₁.k22 w = J₂.k22 w ∧ J₁.k23 w = J₂.k23 w ∧ J₁.k33 w = J₂.k33 w ∧
    J₁.w1 w = J₂.w1 w ∧
    J₁.b22 w = J₂.b22 w ∧ J₁.b23 w = J₂.b23 w ∧
    J₁.h22 w = J₂.h22 w ∧ J₁.h23 w = J₂.h23 w ∧ J₁.h33 w = J₂.h33 w ∧
    J₁.w2 w = J₂.w2 w ∧
    J₁.b32 w = J₂.b32 w ∧ J₁.b33 w = J₂.b33 w ∧ J₁.tau3 w = J₂.tau3 w

lemma jetDoubleNullMetric4_eq_on_of_jetDataEqOn4 {W : Set Vec4}
    (hW_proj : ∀ u ∈ W, projH4 u ∈ W)
    {J₁ J₂ : DoubleNullJetData4} (heq : JetDataEqOn4 W J₁ J₂) :
    ∀ u ∈ W, jetDoubleNullMetric4 J₁ u = jetDoubleNullMetric4 J₂ u := by
  intro u hu
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ :=
    heq (projH4 u) (hW_proj u hu)
  ext μ ν
  simp only [jetDoubleNullMetric4, doubleNullMetric4, jetOmega4, jetBeta2, jetBeta3,
    jetGamma22, jetGamma23, jetGamma33,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19]

/-- The normal constraint recovers the missing trace once the lower stages agree. -/
def TraceDeterminesCut (A B : DoubleNullJetData4) (w : Vec4) : Prop :=
  A.g33 w * (A.h22 w - B.h22 w) - 2 * A.g23 w * (A.h23 w - B.h23 w) +
    A.g22 w * (A.h33 w - B.h33 w) = 0 →
  A.h22 w = B.h22 w ∧ A.h23 w = B.h23 w

lemma TraceDeterminesCut.of_pure {A B : DoubleNullJetData4} {w : Vec4}
    (hd : 0 < A.g22 w * A.g33 w - A.g23 w ^ 2) {t : ℝ}
    (h₁ : A.h22 w - B.h22 w = t * A.g22 w) (h₂ : A.h23 w - B.h23 w = t * A.g23 w)
    (h₃ : A.h33 w - B.h33 w = t * A.g33 w) : TraceDeterminesCut A B w := by
  intro h
  rw [h₁,h₂,h₃] at h
  have ht : t = 0 := (mul_eq_zero.mp
    (show t * (A.g22 w * A.g33 w - A.g23 w ^ 2) = 0 by linarith only [h])).resolve_right hd.ne'
  subst t
  exact ⟨sub_eq_zero.mp (h₁.trans (zero_mul _)),sub_eq_zero.mp (h₂.trans (zero_mul _))⟩

/-- **Master Ray-Open Two-Jet (`toStage6`, 16-Field) Uniqueness**:
If `J₁, J₂` are `C^3` on `cylH4 v_lo v_hi` with positive Stage-0 `(Ω₀, g22, Δ₀)`, and on a
`projH4`-closed, ray-closed open set `W ⊆ cylH4 v_lo v_hi` they are `u`-independent, share Stage-0
`(Ω₀, g22, g23, g33)`, agree on `(b12, b13, k22, k23, k33, w1, w2)` and the trace-free part of `h` at `{u = 0, v = v₀}`,
and satisfy `Ric = 0` and `∂_u Ric_{2 2} = ∂_u Ric_{2 3} = ∂_u Ric_{0 1} = 0` along `{w ∈ W | w 0 = 0}`,
then all 16 two-jet fields (`toStage6`) of `J₁` and `J₂` coincide everywhere on `W`. -/
theorem unique_twoJet_of_trace {v_lo v_hi v₀ : ℝ}
    {W : Set Vec4} (hW_open : IsOpen W) (hW_sub : W ⊆ cylH4 v_lo v_hi)
    (hW_proj : ∀ u ∈ W, projH4 u ∈ W)
    (hW_ray : ∀ z ∈ W, ∀ s ∈ Icc (0 : ℝ) 1, rayToZ4 v₀ s z ∈ W)
    {J₁ J₂ : DoubleNullJetData4}
    (hJ₁_3 : JetDataContDiffOn4 3 v_lo v_hi J₁)
    (hJ₂_3 : JetDataContDiffOn4 3 v_lo v_hi J₂)
    (hΩ₁_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J₁.Ω₀ w)
    (hg22₁_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J₁.g22 w)
    (hdet₁_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J₁.g22 w * J₁.g33 w - (J₁.g23 w) ^ 2)
    (hΩ₂_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J₂.Ω₀ w)
    (hg22₂_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J₂.g22 w)
    (hdet₂_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J₂.g22 w * J₂.g33 w - (J₂.g23 w) ^ 2)
    (hproj₁ : JetDataProjInvOn4 W J₁)
    (hproj₂ : JetDataProjInvOn4 W J₂)
    (hstage0 : ∀ w ∈ W,
      J₁.Ω₀ w = J₂.Ω₀ w ∧ J₁.g22 w = J₂.g22 w ∧ J₁.g23 w = J₂.g23 w ∧ J₁.g33 w = J₂.g33 w)
    (hinit : ∀ w ∈ W, w 0 = 0 → w 1 = v₀ →
      J₁.b12 w = J₂.b12 w ∧ J₁.b13 w = J₂.b13 w ∧
      J₁.k22 w = J₂.k22 w ∧ J₁.k23 w = J₂.k23 w ∧ J₁.k33 w = J₂.k33 w ∧
      J₁.w1 w = J₂.w1 w ∧
      TraceDeterminesCut J₁ J₂ w ∧
      J₁.w2 w = J₂.w2 w)
    (hRic₁ : ∀ w ∈ W, w 0 = 0 → ∀ μ ν : Fin 4, ricci4 (jetDoubleNullMetric4 J₁) w μ ν = 0)
    (hRic₂ : ∀ w ∈ W, w 0 = 0 → ∀ μ ν : Fin 4, ricci4 (jetDoubleNullMetric4 J₂) w μ ν = 0)
    (hdRic₁ : ∀ w ∈ W, w 0 = 0 →
      pderiv4 0 (fun u => ricci4 (jetDoubleNullMetric4 J₁) u 2 2) w = 0 ∧
      pderiv4 0 (fun u => ricci4 (jetDoubleNullMetric4 J₁) u 2 3) w = 0 ∧
      pderiv4 0 (fun u => ricci4 (jetDoubleNullMetric4 J₁) u 0 1) w = 0)
    (hdRic₂ : ∀ w ∈ W, w 0 = 0 →
      pderiv4 0 (fun u => ricci4 (jetDoubleNullMetric4 J₂) u 2 2) w = 0 ∧
      pderiv4 0 (fun u => ricci4 (jetDoubleNullMetric4 J₂) u 2 3) w = 0 ∧
      pderiv4 0 (fun u => ricci4 (jetDoubleNullMetric4 J₂) u 0 1) w = 0) :
    JetDataEqOnStage6_4 W J₁ J₂ := by
  have hJ₁_2 : JetDataContDiffOn4 2 v_lo v_hi J₁ := hJ₁_3.of_le (by norm_num)
  have hJ₂_2 : JetDataContDiffOn4 2 v_lo v_hi J₂ := hJ₂_3.of_le (by norm_num)
  have hJ₁_1 : JetDataContDiffOn4 1 v_lo v_hi J₁ := hJ₁_3.of_le (by norm_num)
  have hJ₂_1 : JetDataContDiffOn4 1 v_lo v_hi J₂ := hJ₂_3.of_le (by norm_num)
  -- Helper: Stage-0 derivatives `pderiv4 1` of `(Ω₀, g22, g23, g33)` agree on `W`:
  have hp_s0 : ∀ w ∈ W,
      pderiv4 1 J₁.Ω₀ w = pderiv4 1 J₂.Ω₀ w ∧
      pderiv4 1 J₁.g22 w = pderiv4 1 J₂.g22 w ∧
      pderiv4 1 J₁.g23 w = pderiv4 1 J₂.g23 w ∧
      pderiv4 1 J₁.g33 w = pderiv4 1 J₂.g33 w := by
    intro w hw
    refine ⟨pderiv4_eq_of_eventuallyEq (by filter_upwards [hW_open.mem_nhds hw] with u hu using (hstage0 u hu).1) 1,
            pderiv4_eq_of_eventuallyEq (by filter_upwards [hW_open.mem_nhds hw] with u hu using (hstage0 u hu).2.1) 1,
            pderiv4_eq_of_eventuallyEq (by filter_upwards [hW_open.mem_nhds hw] with u hu using (hstage0 u hu).2.2.1) 1,
            pderiv4_eq_of_eventuallyEq (by filter_upwards [hW_open.mem_nhds hw] with u hu using (hstage0 u hu).2.2.2) 1⟩
  -- Stage 0 metrics agree on `W`:
  have hmet0 : ∀ u ∈ W,
      jetDoubleNullMetric4 J₁.toStage0 u = jetDoubleNullMetric4 J₂.toStage0 u :=
    jetDoubleNullMetric4_eq_on_of_jetDataEqOn4 hW_proj fun w hw => by
      obtain ⟨h1, h2, h3, h4⟩ := hstage0 w hw
      exact ⟨h1, h2, h3, h4, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hR0_eq := (ricci4_and_pderiv4_eq_on_open hW_open hmet0).1
  -- Stage 1 (`b12, b13`) via `y(w) = (stage1P2 J w, stage1P3 J w)`:
  have hb1_eq : ∀ z ∈ W, J₁.b12 z = J₂.b12 z ∧ J₁.b13 z = J₂.b13 z := by
    let y₁ : Vec4 → (Fin 2 → ℝ) := fun w i => if i = 0 then stage1P2 J₁ w else stage1P3 J₁ w
    let y₂ : Vec4 → (Fin 2 → ℝ) := fun w i => if i = 0 then stage1P2 J₂ w else stage1P3 J₂ w
    have hy₁_cd : ContDiffOn ℝ 1 y₁ W :=
      (contDiffOn_pi.mpr fun i => by
        fin_cases i <;> simp only [y₁, stage1P2, stage1P3, Fin.zero_eta, Fin.mk_one, Fin.isValue,
          Fin.reduceEq, ↓reduceIte]
        · exact ((hJ₁_1.hg22.mul hJ₁_1.hb12).add (hJ₁_1.hg23.mul hJ₁_1.hb13)).neg
        · exact ((hJ₁_1.hg23.mul hJ₁_1.hb12).add (hJ₁_1.hg33.mul hJ₁_1.hb13)).neg).mono hW_sub
    have hy₂_cd : ContDiffOn ℝ 1 y₂ W :=
      (contDiffOn_pi.mpr fun i => by
        fin_cases i <;> simp only [y₂, stage1P2, stage1P3, Fin.zero_eta, Fin.mk_one, Fin.isValue,
          Fin.reduceEq, ↓reduceIte]
        · exact ((hJ₂_1.hg22.mul hJ₂_1.hb12).add (hJ₂_1.hg23.mul hJ₂_1.hb13)).neg
        · exact ((hJ₂_1.hg23.mul hJ₂_1.hb12).add (hJ₂_1.hg33.mul hJ₂_1.hb13)).neg).mono hW_sub
    have hA1_c : ContinuousOn (stage1ODE_A4 J₁.Ω₀ J₁.g22 J₁.g23 J₁.g33) W :=
      (contDiffOn_stage1ODE_A4 0 (hJ₁_2.hΩ₀.of_le (by norm_num)) (hJ₁_2.hg22.of_le (by norm_num))
        (hJ₁_2.hg23.of_le (by norm_num)) (hJ₁_2.hg33.of_le (by norm_num))
        hΩ₁_pos hdet₁_pos).continuousOn.mono hW_sub
    have hy_eq : ∀ z ∈ W, y₁ z = y₂ z := fun z hz =>
      unique_linear_v_ode_on_ray_open hW_open hA1_c (F := stage1ODE_F4 J₁.toStage0)
        hy₁_cd hy₂_cd
        (fun w hw => by
          obtain ⟨_, hg22, hg23, hg33, hb12, hb13, _⟩ := hproj₁ w hw
          ext i; fin_cases i <;> simp [y₁, stage1P2, stage1P3, hg22, hg23, hg33, hb12, hb13])
        (fun w hw => by
          obtain ⟨_, hg22, hg23, hg33, hb12, hb13, _⟩ := hproj₂ w hw
          ext i; fin_cases i <;> simp [y₂, stage1P2, stage1P3, hg22, hg23, hg33, hb12, hb13])
        (fun w hw hw0 hw1 => by
          obtain ⟨h1, h2, h3, h4⟩ := hstage0 w hw
          obtain ⟨hb12, hb13, _⟩ := hinit w hw hw0 hw1
          ext i; fin_cases i <;> simp [y₁, y₂, stage1P2, stage1P3, h2, h3, h4, hb12, hb13])
        (fun w hw hw0 i => by
          have hwc := hW_sub hw
          have hΩ_ne : J₁.Ω₀ w ≠ 0 := ne_of_gt (hΩ₁_pos w hwc)
          have h4Ω_ne : 4 * (J₁.Ω₀ w) ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hΩ_ne)
          obtain ⟨_, hE12, hE13⟩ :=
            ricci4_jet_toStage1_sub_toStage0 hJ₁_2 hΩ₁_pos hg22₁_pos hdet₁_pos hwc hw0
          have h12 : ricci4 (jetDoubleNullMetric4 J₁.toStage1) w 1 2 = 0 := by
            have h2 := ricci4_jet_toStage2_sub_toStage1 hJ₁_2 hΩ₁_pos hg22₁_pos hdet₁_pos
              hwc hw0 (μ := 1) (ν := 2) (by decide) (by decide)
            have h3 := (ricci4_jet_toStage3_sub_toStage2 hJ₁_2 hΩ₁_pos hg22₁_pos hdet₁_pos
              hwc hw0).1 (μ := 1) (ν := 2) (by decide) (by decide)
            have h4 := ricci4_jet_sub_toStage3 hJ₁_2 hΩ₁_pos hg22₁_pos hdet₁_pos hwc hw0 1 2
            simp only [stage2RicOp, Fin.isValue, Fin.reduceEq, and_false, false_and, or_self,
              ↓reduceIte] at h2 h4
            linarith [h2, h3, h4, hRic₁ w hw hw0 1 2]
          have h13 : ricci4 (jetDoubleNullMetric4 J₁.toStage1) w 1 3 = 0 := by
            have h2 := ricci4_jet_toStage2_sub_toStage1 hJ₁_2 hΩ₁_pos hg22₁_pos hdet₁_pos
              hwc hw0 (μ := 1) (ν := 3) (by decide) (by decide)
            have h3 := (ricci4_jet_toStage3_sub_toStage2 hJ₁_2 hΩ₁_pos hg22₁_pos hdet₁_pos
              hwc hw0).1 (μ := 1) (ν := 3) (by decide) (by decide)
            have h4 := ricci4_jet_sub_toStage3 hJ₁_2 hΩ₁_pos hg22₁_pos hdet₁_pos hwc hw0 1 3
            simp only [stage2RicOp, Fin.isValue, Fin.reduceEq, and_false, false_and, or_self,
              ↓reduceIte] at h2 h4
            linarith [h2, h3, h4, hRic₁ w hw hw0 1 3]
          rw [h12] at hE12; rw [h13] at hE13
          have hpz : projH4 w = w := projH4_eq_self hw0
          have hΩ0 : J₁.toStage0.Ω₀ = J₁.Ω₀ := rfl
          fin_cases i <;>
            simp only [y₁, stage1ODE_A4, matFinCLMField_apply, Fin.sum_univ_two, stage1Drift4,
              stage1ODE_F4, hΩ0, Fin.zero_eta, Fin.mk_one, Fin.isValue,
              Fin.reduceEq, ↓reduceIte, hpz, mul_zero, zero_mul, add_zero, zero_add]
          · change pderiv4 1 (stage1P2 J₁) w = _
            have hmul := congr_arg (fun x => (4 * (J₁.Ω₀ w) ^ 2) * x) hE12
            rw [← mul_assoc, mul_one_div_cancel h4Ω_ne, one_mul] at hmul
            linear_combination -hmul
          · change pderiv4 1 (stage1P3 J₁) w = _
            have hmul := congr_arg (fun x => (4 * (J₁.Ω₀ w) ^ 2) * x) hE13
            rw [← mul_assoc, mul_one_div_cancel h4Ω_ne, one_mul] at hmul
            linear_combination -hmul)
        (fun w hw hw0 i => by
          have hwc := hW_sub hw
          obtain ⟨hsΩ, hsg22, hsg23, hsg33⟩ := hstage0 w hw
          obtain ⟨hdΩ, hdg22, hdg23, hdg33⟩ := hp_s0 w hw
          have hΩ_ne : J₂.Ω₀ w ≠ 0 := ne_of_gt (hΩ₂_pos w hwc)
          have h4Ω_ne : 4 * (J₂.Ω₀ w) ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hΩ_ne)
          obtain ⟨_, hE12, hE13⟩ :=
            ricci4_jet_toStage1_sub_toStage0 hJ₂_2 hΩ₂_pos hg22₂_pos hdet₂_pos hwc hw0
          have h12 : ricci4 (jetDoubleNullMetric4 J₂.toStage1) w 1 2 = 0 := by
            have h2 := ricci4_jet_toStage2_sub_toStage1 hJ₂_2 hΩ₂_pos hg22₂_pos hdet₂_pos
              hwc hw0 (μ := 1) (ν := 2) (by decide) (by decide)
            have h3 := (ricci4_jet_toStage3_sub_toStage2 hJ₂_2 hΩ₂_pos hg22₂_pos hdet₂_pos
              hwc hw0).1 (μ := 1) (ν := 2) (by decide) (by decide)
            have h4 := ricci4_jet_sub_toStage3 hJ₂_2 hΩ₂_pos hg22₂_pos hdet₂_pos hwc hw0 1 2
            simp only [stage2RicOp, Fin.isValue, Fin.reduceEq, and_false, false_and, or_self,
              ↓reduceIte] at h2 h4
            linarith [h2, h3, h4, hRic₂ w hw hw0 1 2]
          have h13 : ricci4 (jetDoubleNullMetric4 J₂.toStage1) w 1 3 = 0 := by
            have h2 := ricci4_jet_toStage2_sub_toStage1 hJ₂_2 hΩ₂_pos hg22₂_pos hdet₂_pos
              hwc hw0 (μ := 1) (ν := 3) (by decide) (by decide)
            have h3 := (ricci4_jet_toStage3_sub_toStage2 hJ₂_2 hΩ₂_pos hg22₂_pos hdet₂_pos
              hwc hw0).1 (μ := 1) (ν := 3) (by decide) (by decide)
            have h4 := ricci4_jet_sub_toStage3 hJ₂_2 hΩ₂_pos hg22₂_pos hdet₂_pos hwc hw0 1 3
            simp only [stage2RicOp, Fin.isValue, Fin.reduceEq, and_false, false_and, or_self,
              ↓reduceIte] at h2 h4
            linarith [h2, h3, h4, hRic₂ w hw hw0 1 3]
          rw [h12, ← hR0_eq w hw 1 2] at hE12
          rw [h13, ← hR0_eq w hw 1 3] at hE13
          have hpz : projH4 w = w := projH4_eq_self hw0
          have hΩ0 : J₁.toStage0.Ω₀ = J₁.Ω₀ := rfl
          fin_cases i <;>
            simp only [y₂, stage1ODE_A4, matFinCLMField_apply, Fin.sum_univ_two, stage1Drift4,
              stage1ODE_F4, hΩ0, Fin.zero_eta, Fin.mk_one, Fin.isValue,
              Fin.reduceEq, ↓reduceIte, hpz, mul_zero, zero_mul, add_zero, zero_add,
              hsΩ, hsg22, hsg23, hsg33, hdΩ, hdg22, hdg23, hdg33]
          · change pderiv4 1 (stage1P2 J₂) w = _
            have hmul := congr_arg (fun x => (4 * (J₂.Ω₀ w) ^ 2) * x) hE12
            rw [← mul_assoc, mul_one_div_cancel h4Ω_ne, one_mul] at hmul
            linear_combination -hmul
          · change pderiv4 1 (stage1P3 J₂) w = _
            have hmul := congr_arg (fun x => (4 * (J₂.Ω₀ w) ^ 2) * x) hE13
            rw [← mul_assoc, mul_one_div_cancel h4Ω_ne, one_mul] at hmul
            linear_combination -hmul)
        hz (hW_ray z hz)
    intro z hz
    have h0 := congr_fun (hy_eq z hz) 0
    have h1 := congr_fun (hy_eq z hz) 1
    dsimp [y₁, y₂, stage1P2, stage1P3] at h0 h1
    obtain ⟨_, hg22, hg23, hg33⟩ := hstage0 z hz
    rw [hg22, hg23] at h0; rw [hg23, hg33] at h1
    have hdet_ne : J₂.g22 z * J₂.g33 z - (J₂.g23 z) ^ 2 ≠ 0 := ne_of_gt (hdet₂_pos z (hW_sub hz))
    have hb12_mul : (J₂.g22 z * J₂.g33 z - (J₂.g23 z) ^ 2) * (J₁.b12 z - J₂.b12 z) = 0 := by
      linear_combination -(J₂.g33 z) * h0 + (J₂.g23 z) * h1
    have hb13_mul : (J₂.g22 z * J₂.g33 z - (J₂.g23 z) ^ 2) * (J₁.b13 z - J₂.b13 z) = 0 := by
      linear_combination (J₂.g23 z) * h0 - (J₂.g22 z) * h1
    exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp hb12_mul).resolve_left hdet_ne),
           sub_eq_zero.mp ((mul_eq_zero.mp hb13_mul).resolve_left hdet_ne)⟩
  -- Stage 1 metrics agree on `W`:
  have hmet1 : ∀ u ∈ W,
      jetDoubleNullMetric4 J₁.toStage1 u = jetDoubleNullMetric4 J₂.toStage1 u :=
    jetDoubleNullMetric4_eq_on_of_jetDataEqOn4 hW_proj fun w hw => by
      obtain ⟨h1, h2, h3, h4⟩ := hstage0 w hw
      obtain ⟨h5, h6⟩ := hb1_eq w hw
      exact ⟨h1, h2, h3, h4, h5, h6, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hR1_eq := (ricci4_and_pderiv4_eq_on_open hW_open hmet1).1
  -- Stage 2 (`k22, k23, k33`):
  have hk_eq : ∀ z ∈ W, J₁.k22 z = J₂.k22 z ∧ J₁.k23 z = J₂.k23 z ∧ J₁.k33 z = J₂.k33 z := by
    let y₁ : Vec4 → (Fin 3 → ℝ) := fun w i =>
      if i = 0 then J₁.k22 w else if i = 1 then J₁.k23 w else J₁.k33 w
    let y₂ : Vec4 → (Fin 3 → ℝ) := fun w i =>
      if i = 0 then J₂.k22 w else if i = 1 then J₂.k23 w else J₂.k33 w
    have hy₁_cd : ContDiffOn ℝ 1 y₁ W :=
      (contDiffOn_pi.mpr fun i => by
        fin_cases i <;> simp only [y₁, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
          Fin.reduceEq, ↓reduceIte]
        · exact hJ₁_1.hk22
        · exact hJ₁_1.hk23
        · exact hJ₁_1.hk33).mono hW_sub
    have hy₂_cd : ContDiffOn ℝ 1 y₂ W :=
      (contDiffOn_pi.mpr fun i => by
        fin_cases i <;> simp only [y₂, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
          Fin.reduceEq, ↓reduceIte]
        · exact hJ₂_1.hk22
        · exact hJ₂_1.hk23
        · exact hJ₂_1.hk33).mono hW_sub
    have hA2_c : ContinuousOn (stage2ODE_A4 J₁.g22 J₁.g23 J₁.g33) W :=
      (contDiffOn_stage2ODE_A4 0 (hJ₁_2.hg22.of_le (by norm_num)) (hJ₁_2.hg23.of_le (by norm_num))
        (hJ₁_2.hg33.of_le (by norm_num)) hdet₁_pos).continuousOn.mono hW_sub
    have hy_eq : ∀ z ∈ W, y₁ z = y₂ z := fun z hz =>
      unique_linear_v_ode_on_ray_open hW_open hA2_c (F := stage2ODE_F4 J₁.toStage1)
        hy₁_cd hy₂_cd
        (fun w hw => by
          obtain ⟨_, _, _, _, _, _, hk22, hk23, hk33, _⟩ := hproj₁ w hw
          ext i; fin_cases i <;> simp [y₁, hk22, hk23, hk33])
        (fun w hw => by
          obtain ⟨_, _, _, _, _, _, hk22, hk23, hk33, _⟩ := hproj₂ w hw
          ext i; fin_cases i <;> simp [y₂, hk22, hk23, hk33])
        (fun w hw hw0 hw1 => by
          obtain ⟨_, _, hk22, hk23, hk33, _⟩ := hinit w hw hw0 hw1
          ext i; fin_cases i <;> simp [y₁, y₂, hk22, hk23, hk33])
        (fun w hw hw0 i => by
          have hwc := hW_sub hw
          have hpz : projH4 w = w := projH4_eq_self hw0
          have hΩ_ne : J₁.Ω₀ w ≠ 0 := ne_of_gt (hΩ₁_pos w hwc)
          have hdet_ne : J₁.g22 w * J₁.g33 w - (J₁.g23 w) ^ 2 ≠ 0 := ne_of_gt (hdet₁_pos w hwc)
          have h8ΔΩ_ne : 8 * (J₁.g22 w * J₁.g33 w - (J₁.g23 w) ^ 2) * (J₁.Ω₀ w) ^ 2 ≠ 0 :=
            mul_ne_zero (mul_ne_zero (by norm_num) hdet_ne) (pow_ne_zero 2 hΩ_ne)
          have h4Δ_ne : 4 * (J₁.g22 w * J₁.g33 w - (J₁.g23 w) ^ 2) ≠ 0 :=
            mul_ne_zero (by norm_num) hdet_ne
          have hR2_zero : ∀ {a b : Fin 4}, a ≠ 0 → b ≠ 0 →
              ricci4 (jetDoubleNullMetric4 J₁.toStage2) w a b = 0 := by
            intro a b ha hb
            have h3 := (ricci4_jet_toStage3_sub_toStage2 hJ₁_2 hΩ₁_pos hg22₁_pos hdet₁_pos
              hwc hw0).1 ha hb
            have h4 := ricci4_jet_sub_toStage3 hJ₁_2 hΩ₁_pos hg22₁_pos hdet₁_pos hwc hw0 a b
            have hne00 : ¬(a = 0 ∧ b = 0) := fun h => ha h.1
            have hne02 : ¬((a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0)) := by
              rintro (⟨rfl, _⟩ | ⟨_, rfl⟩); exact ha rfl; exact hb rfl
            have hne03 : ¬((a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0)) := by
              rintro (⟨rfl, _⟩ | ⟨_, rfl⟩); exact ha rfl; exact hb rfl
            simp only [hne00, hne02, hne03, ↓reduceIte] at h4
            linarith [h3, h4, hRic₁ w hw hw0 a b]
          have hΩ1 : J₁.toStage1.Ω₀ = J₁.Ω₀ := rfl
          fin_cases i
          · have hD1 := ricci4_jet_toStage2_sub_toStage1 hJ₁_2 hΩ₁_pos hg22₁_pos hdet₁_pos
              hwc hw0 (μ := 2) (ν := 2) (by decide) (by decide)
            rw [hR2_zero (by decide) (by decide)] at hD1
            dsimp only [stage2RicOp, DoubleNullJetData4.toStage2] at hD1
            simp only [Fin.isValue, and_self, ↓reduceIte] at hD1
            rw [eq_div_iff h8ΔΩ_ne] at hD1
            simp only [y₁, stage2ODE_A4, matFinCLMField_apply, Fin.sum_univ_three,
              stage2ODE_Mat4, stage2ODE_F4, hΩ1,
              Fin.zero_eta, Fin.isValue, Fin.reduceEq, Fin.val_zero, Fin.val_one, Fin.val_two,
              ↓reduceIte, hpz]
            change pderiv4 1 J₁.k22 w = _
            apply mul_left_cancel₀ h4Δ_ne
            field_simp [hdet_ne, h4Δ_ne]
            linear_combination -hD1
          · have hD1 := ricci4_jet_toStage2_sub_toStage1 hJ₁_2 hΩ₁_pos hg22₁_pos hdet₁_pos
              hwc hw0 (μ := 2) (ν := 3) (by decide) (by decide)
            rw [hR2_zero (by decide) (by decide)] at hD1
            dsimp only [stage2RicOp, DoubleNullJetData4.toStage2] at hD1
            simp only [Fin.isValue, Fin.reduceEq, and_false, and_self, true_or, ↓reduceIte] at hD1
            rw [eq_div_iff h8ΔΩ_ne] at hD1
            simp only [y₁, stage2ODE_A4, matFinCLMField_apply, Fin.sum_univ_three,
              stage2ODE_Mat4, stage2ODE_F4, hΩ1,
              Fin.mk_one, Fin.isValue, Fin.reduceEq, Fin.val_zero, Fin.val_one, Fin.val_two,
              ↓reduceIte, hpz]
            change pderiv4 1 J₁.k23 w = _
            apply mul_left_cancel₀ h4Δ_ne
            field_simp [hdet_ne, h4Δ_ne]
            linear_combination -hD1
          · have hD1 := ricci4_jet_toStage2_sub_toStage1 hJ₁_2 hΩ₁_pos hg22₁_pos hdet₁_pos
              hwc hw0 (μ := 3) (ν := 3) (by decide) (by decide)
            rw [hR2_zero (by decide) (by decide)] at hD1
            dsimp only [stage2RicOp, DoubleNullJetData4.toStage2] at hD1
            simp only [Fin.isValue, Fin.reduceEq, false_and, and_false, or_false, false_or,
              or_self, and_self, ↓reduceIte] at hD1
            rw [eq_div_iff h8ΔΩ_ne] at hD1
            simp only [y₁, stage2ODE_A4, matFinCLMField_apply, Fin.sum_univ_three,
              stage2ODE_Mat4, stage2ODE_F4, hΩ1,
              Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, Fin.val_zero, Fin.val_one, Fin.val_two,
              ↓reduceIte, hpz]
            change pderiv4 1 J₁.k33 w = _
            apply mul_left_cancel₀ h4Δ_ne
            field_simp [hdet_ne, h4Δ_ne]
            linear_combination -hD1)
        (fun w hw hw0 i => by
          have hwc := hW_sub hw
          have hpz : projH4 w = w := projH4_eq_self hw0
          obtain ⟨hsΩ, hsg22, hsg23, hsg33⟩ := hstage0 w hw
          obtain ⟨_, hdg22, hdg23, hdg33⟩ := hp_s0 w hw
          have hΩ_ne : J₂.Ω₀ w ≠ 0 := ne_of_gt (hΩ₂_pos w hwc)
          have hdet_ne : J₂.g22 w * J₂.g33 w - (J₂.g23 w) ^ 2 ≠ 0 := ne_of_gt (hdet₂_pos w hwc)
          have h8ΔΩ_ne : 8 * (J₂.g22 w * J₂.g33 w - (J₂.g23 w) ^ 2) * (J₂.Ω₀ w) ^ 2 ≠ 0 :=
            mul_ne_zero (mul_ne_zero (by norm_num) hdet_ne) (pow_ne_zero 2 hΩ_ne)
          have h4Δ_ne : 4 * (J₂.g22 w * J₂.g33 w - (J₂.g23 w) ^ 2) ≠ 0 :=
            mul_ne_zero (by norm_num) hdet_ne
          have hR2_zero : ∀ {a b : Fin 4}, a ≠ 0 → b ≠ 0 →
              ricci4 (jetDoubleNullMetric4 J₂.toStage2) w a b = 0 := by
            intro a b ha hb
            have h3 := (ricci4_jet_toStage3_sub_toStage2 hJ₂_2 hΩ₂_pos hg22₂_pos hdet₂_pos
              hwc hw0).1 ha hb
            have h4 := ricci4_jet_sub_toStage3 hJ₂_2 hΩ₂_pos hg22₂_pos hdet₂_pos hwc hw0 a b
            have hne00 : ¬(a = 0 ∧ b = 0) := fun h => ha h.1
            have hne02 : ¬((a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0)) := by
              rintro (⟨rfl, _⟩ | ⟨_, rfl⟩); exact ha rfl; exact hb rfl
            have hne03 : ¬((a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0)) := by
              rintro (⟨rfl, _⟩ | ⟨_, rfl⟩); exact ha rfl; exact hb rfl
            simp only [hne00, hne02, hne03, ↓reduceIte] at h4
            linarith [h3, h4, hRic₂ w hw hw0 a b]
          have hΩ1 : J₁.toStage1.Ω₀ = J₁.Ω₀ := rfl
          fin_cases i
          · have hD1 := ricci4_jet_toStage2_sub_toStage1 hJ₂_2 hΩ₂_pos hg22₂_pos hdet₂_pos
              hwc hw0 (μ := 2) (ν := 2) (by decide) (by decide)
            rw [hR2_zero (by decide) (by decide), ← hR1_eq w hw 2 2] at hD1
            dsimp only [stage2RicOp, DoubleNullJetData4.toStage2] at hD1
            simp only [Fin.isValue, and_self, ↓reduceIte] at hD1
            rw [eq_div_iff h8ΔΩ_ne] at hD1
            simp only [y₂, stage2ODE_A4, matFinCLMField_apply, Fin.sum_univ_three,
              stage2ODE_Mat4, stage2ODE_F4, hΩ1,
              Fin.zero_eta, Fin.isValue, Fin.reduceEq, Fin.val_zero, Fin.val_one, Fin.val_two,
              ↓reduceIte, hpz, hsΩ, hsg22, hsg23, hsg33, hdg22, hdg23, hdg33]
            change pderiv4 1 J₂.k22 w = _
            apply mul_left_cancel₀ h4Δ_ne
            field_simp [hdet_ne, h4Δ_ne]
            linear_combination -hD1
          · have hD1 := ricci4_jet_toStage2_sub_toStage1 hJ₂_2 hΩ₂_pos hg22₂_pos hdet₂_pos
              hwc hw0 (μ := 2) (ν := 3) (by decide) (by decide)
            rw [hR2_zero (by decide) (by decide), ← hR1_eq w hw 2 3] at hD1
            dsimp only [stage2RicOp, DoubleNullJetData4.toStage2] at hD1
            simp only [Fin.isValue, Fin.reduceEq, and_false, and_self, true_or, ↓reduceIte] at hD1
            rw [eq_div_iff h8ΔΩ_ne] at hD1
            simp only [y₂, stage2ODE_A4, matFinCLMField_apply, Fin.sum_univ_three,
              stage2ODE_Mat4, stage2ODE_F4, hΩ1,
              Fin.mk_one, Fin.isValue, Fin.reduceEq, Fin.val_zero, Fin.val_one, Fin.val_two,
              ↓reduceIte, hpz, hsΩ, hsg22, hsg23, hsg33, hdg22, hdg23, hdg33]
            change pderiv4 1 J₂.k23 w = _
            apply mul_left_cancel₀ h4Δ_ne
            field_simp [hdet_ne, h4Δ_ne]
            linear_combination -hD1
          · have hD1 := ricci4_jet_toStage2_sub_toStage1 hJ₂_2 hΩ₂_pos hg22₂_pos hdet₂_pos
              hwc hw0 (μ := 3) (ν := 3) (by decide) (by decide)
            rw [hR2_zero (by decide) (by decide), ← hR1_eq w hw 3 3] at hD1
            dsimp only [stage2RicOp, DoubleNullJetData4.toStage2] at hD1
            simp only [Fin.isValue, Fin.reduceEq, false_and, and_false, or_false, false_or,
              or_self, and_self, ↓reduceIte] at hD1
            rw [eq_div_iff h8ΔΩ_ne] at hD1
            simp only [y₂, stage2ODE_A4, matFinCLMField_apply, Fin.sum_univ_three,
              stage2ODE_Mat4, stage2ODE_F4, hΩ1,
              Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, Fin.val_zero, Fin.val_one, Fin.val_two,
              ↓reduceIte, hpz, hsΩ, hsg22, hsg23, hsg33, hdg22, hdg23, hdg33]
            change pderiv4 1 J₂.k33 w = _
            apply mul_left_cancel₀ h4Δ_ne
            field_simp [hdet_ne, h4Δ_ne]
            linear_combination -hD1)
        hz (hW_ray z hz)
    intro z hz
    exact ⟨congr_fun (hy_eq z hz) 0, congr_fun (hy_eq z hz) 1, congr_fun (hy_eq z hz) 2⟩
  -- Stage 2 metrics agree on `W`:
  have hmet2 : ∀ u ∈ W,
      jetDoubleNullMetric4 J₁.toStage2 u = jetDoubleNullMetric4 J₂.toStage2 u :=
    jetDoubleNullMetric4_eq_on_of_jetDataEqOn4 hW_proj fun w hw => by
      obtain ⟨h1, h2, h3, h4⟩ := hstage0 w hw
      obtain ⟨h5, h6⟩ := hb1_eq w hw
      obtain ⟨h7, h8, h9⟩ := hk_eq w hw
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hR2_eq := (ricci4_and_pderiv4_eq_on_open hW_open hmet2).1
  -- Stage 3 (`w1`):
  have hw1_eq : ∀ z ∈ W, J₁.w1 z = J₂.w1 z := by
    let y₁ : Vec4 → (Fin 1 → ℝ) := fun w _ => J₁.w1 w
    let y₂ : Vec4 → (Fin 1 → ℝ) := fun w _ => J₂.w1 w
    have hy_eq : ∀ z ∈ W, y₁ z = y₂ z := fun z hz =>
      unique_linear_v_ode_on_ray_open hW_open
        (A := fun _ => (0 : (Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ))) (hA := continuousOn_const)
        (F := stage3ODE_F4 J₁.toStage2)
        ((contDiffOn_pi.mpr fun _ => hJ₁_1.hw1).mono hW_sub)
        ((contDiffOn_pi.mpr fun _ => hJ₂_1.hw1).mono hW_sub)
        (fun w hw => by ext _; exact (hproj₁ w hw).2.2.2.2.2.2.2.2.2.1)
        (fun w hw => by ext _; exact (hproj₂ w hw).2.2.2.2.2.2.2.2.2.1)
        (fun w hw hw0 hw1 => by ext _; exact (hinit w hw hw0 hw1).2.2.2.2.2.1)
        (fun w hw hw0 _ => by
          have hwc := hW_sub hw
          have hC1 := (ricci4_jet_toStage3_sub_toStage2 hJ₁_2 hΩ₁_pos hg22₁_pos hdet₁_pos
            hwc hw0).2
          have hA := ricci4_jet_sub_toStage3 hJ₁_2 hΩ₁_pos hg22₁_pos hdet₁_pos hwc hw0 0 1
          simp only [Fin.isValue, Fin.reduceEq, and_false, false_and, or_self, ↓reduceIte] at hA
          simp only [y₁, _root_.zero_apply, Pi.zero_apply, zero_add,
            stage3ODE_F4, projH4_eq_self hw0]
          change pderiv4 1 J₁.w1 w = _
          linarith [hC1, hA, hRic₁ w hw hw0 0 1])
        (fun w hw hw0 _ => by
          have hwc := hW_sub hw
          have hC1 := (ricci4_jet_toStage3_sub_toStage2 hJ₂_2 hΩ₂_pos hg22₂_pos hdet₂_pos
            hwc hw0).2
          have hA := ricci4_jet_sub_toStage3 hJ₂_2 hΩ₂_pos hg22₂_pos hdet₂_pos hwc hw0 0 1
          simp only [Fin.isValue, Fin.reduceEq, and_false, false_and, or_self, ↓reduceIte] at hA
          rw [← hR2_eq w hw 0 1] at hC1
          simp only [y₂, _root_.zero_apply, Pi.zero_apply, zero_add,
            stage3ODE_F4, projH4_eq_self hw0]
          change pderiv4 1 J₂.w1 w = _
          linarith [hC1, hA, hRic₂ w hw hw0 0 1])
        hz (hW_ray z hz)
    exact fun z hz => congr_fun (hy_eq z hz) 0
  -- Stage 3 metrics agree on `W`:
  have hmet3 : ∀ u ∈ W,
      jetDoubleNullMetric4 J₁.toStage3 u = jetDoubleNullMetric4 J₂.toStage3 u :=
    jetDoubleNullMetric4_eq_on_of_jetDataEqOn4 hW_proj fun w hw => by
      obtain ⟨h1, h2, h3, h4⟩ := hstage0 w hw
      obtain ⟨h5, h6⟩ := hb1_eq w hw
      obtain ⟨h7, h8, h9⟩ := hk_eq w hw
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hw1_eq w hw,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hR3_eq := (ricci4_and_pderiv4_eq_on_open hW_open hmet3).1
  -- Stage 4 (`b22, b23` algebraic on `{u = 0}`, extended via `projH4`) & `h33` relation:
  have hb2_on_H : ∀ w ∈ W, w 0 = 0 → J₁.b22 w = J₂.b22 w ∧ J₁.b23 w = J₂.b23 w := by
    intro w hw hw0
    have hwc := hW_sub hw
    obtain ⟨hsΩ, hsg22, hsg23, hsg33⟩ := hstage0 w hw
    have hΩ_ne : J₂.Ω₀ w ≠ 0 := ne_of_gt (hΩ₂_pos w hwc)
    have h4Ω_ne : 4 * (J₂.Ω₀ w) ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hΩ_ne)
    have hdet_ne : J₂.g22 w * J₂.g33 w - (J₂.g23 w) ^ 2 ≠ 0 := ne_of_gt (hdet₂_pos w hwc)
    have hA1_02 := ricci4_jet_sub_toStage3 hJ₁_2 hΩ₁_pos hg22₁_pos hdet₁_pos hwc hw0 0 2
    have hA2_02 := ricci4_jet_sub_toStage3 hJ₂_2 hΩ₂_pos hg22₂_pos hdet₂_pos hwc hw0 0 2
    have hA1_03 := ricci4_jet_sub_toStage3 hJ₁_2 hΩ₁_pos hg22₁_pos hdet₁_pos hwc hw0 0 3
    have hA2_03 := ricci4_jet_sub_toStage3 hJ₂_2 hΩ₂_pos hg22₂_pos hdet₂_pos hwc hw0 0 3
    simp only [Fin.isValue, Fin.reduceEq, and_false, and_self, true_or, false_or, or_self,
      ↓reduceIte, hsΩ, hsg22, hsg23, hsg33,
      hRic₁ w hw hw0 0 2, hRic₂ w hw hw0 0 2, hRic₁ w hw hw0 0 3, hRic₂ w hw hw0 0 3,
      hR3_eq w hw 0 2, hR3_eq w hw 0 3] at hA1_02 hA2_02 hA1_03 hA2_03
    have heq02 : J₂.g22 w * (J₁.b22 w - J₂.b22 w) + J₂.g23 w * (J₁.b23 w - J₂.b23 w) = 0 := by
      have hm : (J₂.g22 w * J₁.b22 w + J₂.g23 w * J₁.b23 w) / (4 * (J₂.Ω₀ w) ^ 2) =
          (J₂.g22 w * J₂.b22 w + J₂.g23 w * J₂.b23 w) / (4 * (J₂.Ω₀ w) ^ 2) := by
        linarith [hA1_02, hA2_02]
      have hm' := congr_arg (fun x => x * (4 * (J₂.Ω₀ w) ^ 2)) hm
      rw [div_mul_cancel₀ _ h4Ω_ne, div_mul_cancel₀ _ h4Ω_ne] at hm'
      linarith [hm']
    have heq03 : J₂.g23 w * (J₁.b22 w - J₂.b22 w) + J₂.g33 w * (J₁.b23 w - J₂.b23 w) = 0 := by
      have hm : (J₂.g23 w * J₁.b22 w + J₂.g33 w * J₁.b23 w) / (4 * (J₂.Ω₀ w) ^ 2) =
          (J₂.g23 w * J₂.b22 w + J₂.g33 w * J₂.b23 w) / (4 * (J₂.Ω₀ w) ^ 2) := by
        linarith [hA1_03, hA2_03]
      have hm' := congr_arg (fun x => x * (4 * (J₂.Ω₀ w) ^ 2)) hm
      rw [div_mul_cancel₀ _ h4Ω_ne, div_mul_cancel₀ _ h4Ω_ne] at hm'
      linarith [hm']
    have hm22 : (J₂.g22 w * J₂.g33 w - (J₂.g23 w) ^ 2) * (J₁.b22 w - J₂.b22 w) = 0 := by
      linear_combination (J₂.g33 w) * heq02 - (J₂.g23 w) * heq03
    have hm23 : (J₂.g22 w * J₂.g33 w - (J₂.g23 w) ^ 2) * (J₁.b23 w - J₂.b23 w) = 0 := by
      linear_combination -(J₂.g23 w) * heq02 + (J₂.g22 w) * heq03
    exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp hm22).resolve_left hdet_ne),
           sub_eq_zero.mp ((mul_eq_zero.mp hm23).resolve_left hdet_ne)⟩
  have hb2_eq : ∀ z ∈ W, J₁.b22 z = J₂.b22 z ∧ J₁.b23 z = J₂.b23 z := by
    intro z hz
    obtain ⟨h1, h2⟩ := hb2_on_H (projH4 z) (hW_proj z hz) (projH4_zero z)
    rw [(hproj₁ z hz).2.2.2.2.2.2.2.2.2.2.1, (hproj₂ z hz).2.2.2.2.2.2.2.2.2.2.1] at h1
    rw [(hproj₁ z hz).2.2.2.2.2.2.2.2.2.2.2.1, (hproj₂ z hz).2.2.2.2.2.2.2.2.2.2.2.1] at h2
    exact ⟨h1, h2⟩
  -- Stage 4 metrics agree on `W`:
  have hmet4 : ∀ u ∈ W,
      jetDoubleNullMetric4 J₁.toStage4 u = jetDoubleNullMetric4 J₂.toStage4 u :=
    jetDoubleNullMetric4_eq_on_of_jetDataEqOn4 hW_proj fun w hw => by
      obtain ⟨h1, h2, h3, h4⟩ := hstage0 w hw
      obtain ⟨h5, h6⟩ := hb1_eq w hw
      obtain ⟨h7, h8, h9⟩ := hk_eq w hw
      obtain ⟨h11, h12⟩ := hb2_eq w hw
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hw1_eq w hw, h11, h12,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hdR4_eq := (ricci4_and_pderiv4_eq_on_open hW_open hmet4).2
  -- Algebraic formula for `h33` on `{w ∈ W | w 0 = 0}` from `Ric_{0 0} = 0`:
  have hh33_alg₁ : ∀ w ∈ W, w 0 = 0 →
      J₁.h33 w =
        (2 * (J₁.g22 w * J₁.g33 w - (J₁.g23 w) ^ 2) * ricci4 (jetDoubleNullMetric4 J₁.toStage3) w 0 0 -
          J₁.g33 w * J₁.h22 w + 2 * J₁.g23 w * J₁.h23 w) / J₁.g22 w := by
    intro w hw hw0
    have hwc := hW_sub hw
    have hg22_ne : J₁.g22 w ≠ 0 := ne_of_gt (hg22₁_pos w hwc)
    have hdet_ne : J₁.g22 w * J₁.g33 w - (J₁.g23 w) ^ 2 ≠ 0 := ne_of_gt (hdet₁_pos w hwc)
    have hA := ricci4_jet_sub_toStage3 hJ₁_2 hΩ₁_pos hg22₁_pos hdet₁_pos hwc hw0 0 0
    simp only [and_self, ↓reduceIte, hRic₁ w hw hw0 0 0, zero_sub] at hA
    rw [eq_div_iff hdet_ne] at hA
    rw [eq_div_iff hg22_ne]
    linarith [hA]
  have hh33_alg₂ : ∀ w ∈ W, w 0 = 0 →
      J₂.h33 w =
        (2 * (J₂.g22 w * J₂.g33 w - (J₂.g23 w) ^ 2) * ricci4 (jetDoubleNullMetric4 J₂.toStage3) w 0 0 -
          J₂.g33 w * J₂.h22 w + 2 * J₂.g23 w * J₂.h23 w) / J₂.g22 w := by
    intro w hw hw0
    have hwc := hW_sub hw
    have hg22_ne : J₂.g22 w ≠ 0 := ne_of_gt (hg22₂_pos w hwc)
    have hdet_ne : J₂.g22 w * J₂.g33 w - (J₂.g23 w) ^ 2 ≠ 0 := ne_of_gt (hdet₂_pos w hwc)
    have hA := ricci4_jet_sub_toStage3 hJ₂_2 hΩ₂_pos hg22₂_pos hdet₂_pos hwc hw0 0 0
    simp only [and_self, ↓reduceIte, hRic₂ w hw hw0 0 0, zero_sub] at hA
    rw [eq_div_iff hdet_ne] at hA
    rw [eq_div_iff hg22_ne]
    linarith [hA]
  -- Stage 5 (`h22, h23`, hence `h33`):
  have hh_eq : ∀ z ∈ W, J₁.h22 z = J₂.h22 z ∧ J₁.h23 z = J₂.h23 z ∧ J₁.h33 z = J₂.h33 z := by
    let y₁ : Vec4 → (Fin 2 → ℝ) := fun w i => if i = 0 then J₁.h22 w else J₁.h23 w
    let y₂ : Vec4 → (Fin 2 → ℝ) := fun w i => if i = 0 then J₂.h22 w else J₂.h23 w
    have hy₁_cd : ContDiffOn ℝ 1 y₁ W :=
      (contDiffOn_pi.mpr fun i => by
        fin_cases i <;> simp only [y₁, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceEq,
          ↓reduceIte]
        · exact hJ₁_1.hh22
        · exact hJ₁_1.hh23).mono hW_sub
    have hy₂_cd : ContDiffOn ℝ 1 y₂ W :=
      (contDiffOn_pi.mpr fun i => by
        fin_cases i <;> simp only [y₂, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceEq,
          ↓reduceIte]
        · exact hJ₂_1.hh22
        · exact hJ₂_1.hh23).mono hW_sub
    have hA5_c : ContinuousOn (stage5ODE_A4 J₁.g22 J₁.g23 J₁.g33) W :=
      (contDiffOn_stage5ODE_A4 0 (hJ₁_2.hg22.of_le (by norm_num)) (hJ₁_2.hg23.of_le (by norm_num))
        (hJ₁_2.hg33.of_le (by norm_num)) hg22₁_pos hdet₁_pos).continuousOn.mono hW_sub
    have hy_eq : ∀ z ∈ W, y₁ z = y₂ z := fun z hz =>
      unique_linear_v_ode_on_ray_open hW_open hA5_c (F := stage5ODE_F4 J₁.toStage3 J₁.toStage4)
        hy₁_cd hy₂_cd
        (fun w hw => by
          have hh22 := (hproj₁ w hw).2.2.2.2.2.2.2.2.2.2.2.2.1
          have hh23 := (hproj₁ w hw).2.2.2.2.2.2.2.2.2.2.2.2.2.1
          ext i; fin_cases i <;> simp [y₁, hh22, hh23])
        (fun w hw => by
          have hh22 := (hproj₂ w hw).2.2.2.2.2.2.2.2.2.2.2.2.1
          have hh23 := (hproj₂ w hw).2.2.2.2.2.2.2.2.2.2.2.2.2.1
          ext i; fin_cases i <;> simp [y₂, hh22, hh23])
        (fun w hw hw0 hw1 => by
          have ht := (hinit w hw hw0 hw1).2.2.2.2.2.2.1
          have htr : J₁.g33 w * (J₁.h22 w - J₂.h22 w) - 2 * J₁.g23 w * (J₁.h23 w - J₂.h23 w) +
              J₁.g22 w * (J₁.h33 w - J₂.h33 w) = 0 := by
            obtain ⟨_,ha,hb,hc⟩ := hstage0 w hw
            have hl := (eq_div_iff (hg22₁_pos w (hW_sub hw)).ne').mp (hh33_alg₁ w hw hw0)
            have hr := (eq_div_iff (hg22₂_pos w (hW_sub hw)).ne').mp (hh33_alg₂ w hw hw0)
            rw [← ha,← hb,← hc,← hR3_eq w hw 0 0] at hr
            linarith only [hl,hr]
          obtain ⟨hh22,hh23⟩ := ht htr
          ext i; fin_cases i <;> simp [y₁, y₂, hh22, hh23])
        (fun w hw hw0 i => by
          have hwc := hW_sub hw
          have hpz : projH4 w = w := projH4_eq_self hw0
          have hΩ_ne : J₁.Ω₀ w ≠ 0 := ne_of_gt (hΩ₁_pos w hwc)
          have hg22_ne : J₁.g22 w ≠ 0 := ne_of_gt (hg22₁_pos w hwc)
          have hdet_ne : J₁.g22 w * J₁.g33 w - (J₁.g23 w) ^ 2 ≠ 0 := ne_of_gt (hdet₁_pos w hwc)
          have h8ΔΩ_ne : 8 * (J₁.g22 w * J₁.g33 w - (J₁.g23 w) ^ 2) * (J₁.Ω₀ w) ^ 2 ≠ 0 :=
            mul_ne_zero (mul_ne_zero (by norm_num) hdet_ne) (pow_ne_zero 2 hΩ_ne)
          have h4Δ_ne : 4 * (J₁.g22 w * J₁.g33 w - (J₁.g23 w) ^ 2) ≠ 0 :=
            mul_ne_zero (by norm_num) hdet_ne
          have hdR5_zero : ∀ {a b : Fin 4}, a ≠ 0 → b ≠ 0 →
              (a = 2 ∧ b = 2) ∨ (a = 2 ∧ b = 3) →
              pderiv4 0 (fun u => ricci4 (jetDoubleNullMetric4 J₁.toStage5) u a b) w = 0 := by
            intro a b ha hb hab
            have h6 := (pderiv4_zero_ricci4_jet_toStage6_sub_toStage5 hJ₁_3 hΩ₁_pos hg22₁_pos
              hdet₁_pos hwc hw0).1 ha hb
            have h7 := pderiv4_zero_ricci4_jet_sub_toStage6 hJ₁_3 hΩ₁_pos hg22₁_pos hdet₁_pos
              hwc hw0 a b
            rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · simp only [Fin.isValue, Fin.reduceEq, and_false, false_and, or_self, ↓reduceIte] at h7
              linarith [h6, h7, (hdRic₁ w hw hw0).1]
            · simp only [Fin.isValue, Fin.reduceEq, and_false, false_and, or_self, ↓reduceIte] at h7
              linarith [h6, h7, (hdRic₁ w hw hw0).2.1]
          fin_cases i
          · have hD2 := pderiv4_zero_ricci4_jet_toStage5_sub_toStage4 hJ₁_3 hΩ₁_pos hg22₁_pos
              hdet₁_pos hwc hw0 (μ := 2) (ν := 2) (by decide) (by decide)
            rw [hdR5_zero (by decide) (by decide) (Or.inl ⟨rfl, rfl⟩)] at hD2
            dsimp only [stage2RicOp, DoubleNullJetData4.toStage5] at hD2
            simp only [Fin.isValue, and_self, ↓reduceIte, hh33_alg₁ w hw hw0] at hD2
            rw [eq_div_iff h8ΔΩ_ne] at hD2
            have hs4 : J₁.toStage4.Ω₀ = J₁.Ω₀ ∧ J₁.toStage4.g22 = J₁.g22 ∧
                J₁.toStage4.g23 = J₁.g23 := ⟨rfl, rfl, rfl⟩
            simp only [y₁, stage5ODE_A4, matFinCLMField_apply, Fin.sum_univ_two,
              stage5ODE_Mat4, stage5ODE_F4, stage4Tau2, hs4.1, hs4.2.1, hs4.2.2,
              Fin.zero_eta, Fin.isValue, Fin.reduceEq, Fin.val_zero, Fin.val_one, ↓reduceIte, hpz]
            change pderiv4 1 J₁.h22 w = _
            have h0 := sub_eq_zero.mpr hD2.symm
            apply sub_eq_zero.mp
            apply mul_left_cancel₀ h4Δ_ne
            rw [mul_zero, ← h0]
            field_simp [hg22_ne, hdet_ne, h4Δ_ne]
            ring
          · have hD2 := pderiv4_zero_ricci4_jet_toStage5_sub_toStage4 hJ₁_3 hΩ₁_pos hg22₁_pos
              hdet₁_pos hwc hw0 (μ := 2) (ν := 3) (by decide) (by decide)
            rw [hdR5_zero (by decide) (by decide) (Or.inr ⟨rfl, rfl⟩)] at hD2
            dsimp only [stage2RicOp, DoubleNullJetData4.toStage5] at hD2
            simp only [Fin.isValue, Fin.reduceEq, and_false, and_self, true_or, ↓reduceIte,
              hh33_alg₁ w hw hw0] at hD2
            rw [eq_div_iff h8ΔΩ_ne] at hD2
            have hs4 : J₁.toStage4.Ω₀ = J₁.Ω₀ ∧ J₁.toStage4.g22 = J₁.g22 ∧
                J₁.toStage4.g23 = J₁.g23 := ⟨rfl, rfl, rfl⟩
            simp only [y₁, stage5ODE_A4, matFinCLMField_apply, Fin.sum_univ_two,
              stage5ODE_Mat4, stage5ODE_F4, stage4Tau2, hs4.1, hs4.2.1, hs4.2.2,
              Fin.mk_one, Fin.isValue, Fin.reduceEq, Fin.val_zero, Fin.val_one, ↓reduceIte, hpz]
            change pderiv4 1 J₁.h23 w = _
            have h0 := sub_eq_zero.mpr hD2.symm
            apply sub_eq_zero.mp
            apply mul_left_cancel₀ h4Δ_ne
            rw [mul_zero, ← h0]
            field_simp [hg22_ne, hdet_ne, h4Δ_ne]
            ring)
        (fun w hw hw0 i => by
          have hwc := hW_sub hw
          have hpz : projH4 w = w := projH4_eq_self hw0
          obtain ⟨hsΩ, hsg22, hsg23, hsg33⟩ := hstage0 w hw
          obtain ⟨_, hdg22, hdg23, hdg33⟩ := hp_s0 w hw
          have hΩ_ne : J₂.Ω₀ w ≠ 0 := ne_of_gt (hΩ₂_pos w hwc)
          have hg22_ne : J₂.g22 w ≠ 0 := ne_of_gt (hg22₂_pos w hwc)
          have hdet_ne : J₂.g22 w * J₂.g33 w - (J₂.g23 w) ^ 2 ≠ 0 := ne_of_gt (hdet₂_pos w hwc)
          have h8ΔΩ_ne : 8 * (J₂.g22 w * J₂.g33 w - (J₂.g23 w) ^ 2) * (J₂.Ω₀ w) ^ 2 ≠ 0 :=
            mul_ne_zero (mul_ne_zero (by norm_num) hdet_ne) (pow_ne_zero 2 hΩ_ne)
          have h4Δ_ne : 4 * (J₂.g22 w * J₂.g33 w - (J₂.g23 w) ^ 2) ≠ 0 :=
            mul_ne_zero (by norm_num) hdet_ne
          have hdR5_zero : ∀ {a b : Fin 4}, a ≠ 0 → b ≠ 0 →
              (a = 2 ∧ b = 2) ∨ (a = 2 ∧ b = 3) →
              pderiv4 0 (fun u => ricci4 (jetDoubleNullMetric4 J₂.toStage5) u a b) w = 0 := by
            intro a b ha hb hab
            have h6 := (pderiv4_zero_ricci4_jet_toStage6_sub_toStage5 hJ₂_3 hΩ₂_pos hg22₂_pos
              hdet₂_pos hwc hw0).1 ha hb
            have h7 := pderiv4_zero_ricci4_jet_sub_toStage6 hJ₂_3 hΩ₂_pos hg22₂_pos hdet₂_pos
              hwc hw0 a b
            rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · simp only [Fin.isValue, Fin.reduceEq, and_false, false_and, or_self, ↓reduceIte] at h7
              linarith [h6, h7, (hdRic₂ w hw hw0).1]
            · simp only [Fin.isValue, Fin.reduceEq, and_false, false_and, or_self, ↓reduceIte] at h7
              linarith [h6, h7, (hdRic₂ w hw hw0).2.1]
          fin_cases i
          · have hD2 := pderiv4_zero_ricci4_jet_toStage5_sub_toStage4 hJ₂_3 hΩ₂_pos hg22₂_pos
              hdet₂_pos hwc hw0 (μ := 2) (ν := 2) (by decide) (by decide)
            rw [hdR5_zero (by decide) (by decide) (Or.inl ⟨rfl, rfl⟩), ← hdR4_eq w hw 0 2 2] at hD2
            dsimp only [stage2RicOp, DoubleNullJetData4.toStage5] at hD2
            simp only [Fin.isValue, and_self, ↓reduceIte, hh33_alg₂ w hw hw0, ← hR3_eq w hw 0 0] at hD2
            rw [eq_div_iff h8ΔΩ_ne] at hD2
            have hs4 : J₁.toStage4.Ω₀ = J₁.Ω₀ ∧ J₁.toStage4.g22 = J₁.g22 ∧
                J₁.toStage4.g23 = J₁.g23 := ⟨rfl, rfl, rfl⟩
            simp only [y₂, stage5ODE_A4, matFinCLMField_apply, Fin.sum_univ_two,
              stage5ODE_Mat4, stage5ODE_F4, stage4Tau2, hs4.1, hs4.2.1, hs4.2.2,
              Fin.zero_eta, Fin.isValue, Fin.reduceEq, Fin.val_zero, Fin.val_one, ↓reduceIte, hpz,
              hsΩ, hsg22, hsg23, hsg33, hdg22, hdg23, hdg33]
            change pderiv4 1 J₂.h22 w = _
            have h0 := sub_eq_zero.mpr hD2.symm
            apply sub_eq_zero.mp
            apply mul_left_cancel₀ h4Δ_ne
            rw [mul_zero, ← h0]
            field_simp [hg22_ne, hdet_ne, h4Δ_ne]
            ring
          · have hD2 := pderiv4_zero_ricci4_jet_toStage5_sub_toStage4 hJ₂_3 hΩ₂_pos hg22₂_pos
              hdet₂_pos hwc hw0 (μ := 2) (ν := 3) (by decide) (by decide)
            rw [hdR5_zero (by decide) (by decide) (Or.inr ⟨rfl, rfl⟩), ← hdR4_eq w hw 0 2 3] at hD2
            dsimp only [stage2RicOp, DoubleNullJetData4.toStage5] at hD2
            simp only [Fin.isValue, Fin.reduceEq, and_false, and_self, true_or, ↓reduceIte,
              hh33_alg₂ w hw hw0, ← hR3_eq w hw 0 0] at hD2
            rw [eq_div_iff h8ΔΩ_ne] at hD2
            have hs4 : J₁.toStage4.Ω₀ = J₁.Ω₀ ∧ J₁.toStage4.g22 = J₁.g22 ∧
                J₁.toStage4.g23 = J₁.g23 := ⟨rfl, rfl, rfl⟩
            simp only [y₂, stage5ODE_A4, matFinCLMField_apply, Fin.sum_univ_two,
              stage5ODE_Mat4, stage5ODE_F4, stage4Tau2, hs4.1, hs4.2.1, hs4.2.2,
              Fin.mk_one, Fin.isValue, Fin.reduceEq, Fin.val_zero, Fin.val_one, ↓reduceIte, hpz,
              hsΩ, hsg22, hsg23, hsg33, hdg22, hdg23, hdg33]
            change pderiv4 1 J₂.h23 w = _
            have h0 := sub_eq_zero.mpr hD2.symm
            apply sub_eq_zero.mp
            apply mul_left_cancel₀ h4Δ_ne
            rw [mul_zero, ← h0]
            field_simp [hg22_ne, hdet_ne, h4Δ_ne]
            ring)
        hz (hW_ray z hz)
    intro z hz
    have hh22_z : J₁.h22 z = J₂.h22 z := congr_fun (hy_eq z hz) 0
    have hh23_z : J₁.h23 z = J₂.h23 z := congr_fun (hy_eq z hz) 1
    have hp_mem : projH4 z ∈ W := hW_proj z hz
    have hh33_p : J₁.h33 (projH4 z) = J₂.h33 (projH4 z) := by
      rw [hh33_alg₁ _ hp_mem (projH4_zero z), hh33_alg₂ _ hp_mem (projH4_zero z)]
      obtain ⟨_, hg22, hg23, hg33⟩ := hstage0 (projH4 z) hp_mem
      have hh22_pz : J₁.h22 (projH4 z) = J₂.h22 (projH4 z) := congr_fun (hy_eq (projH4 z) hp_mem) 0
      have hh23_pz : J₁.h23 (projH4 z) = J₂.h23 (projH4 z) := congr_fun (hy_eq (projH4 z) hp_mem) 1
      rw [hg22, hg23, hg33, hR3_eq (projH4 z) hp_mem 0 0, hh22_pz, hh23_pz]
    rw [(hproj₁ z hz).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        (hproj₂ z hz).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hh33_p
    exact ⟨hh22_z, hh23_z, hh33_p⟩
  -- Stage 5 metrics agree on `W`:
  have hmet5 : ∀ u ∈ W,
      jetDoubleNullMetric4 J₁.toStage5 u = jetDoubleNullMetric4 J₂.toStage5 u :=
    jetDoubleNullMetric4_eq_on_of_jetDataEqOn4 hW_proj fun w hw => by
      obtain ⟨h1, h2, h3, h4⟩ := hstage0 w hw
      obtain ⟨h5, h6⟩ := hb1_eq w hw
      obtain ⟨h7, h8, h9⟩ := hk_eq w hw
      obtain ⟨h11, h12⟩ := hb2_eq w hw
      obtain ⟨h13, h14, h15⟩ := hh_eq w hw
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hw1_eq w hw, h11, h12, h13, h14, h15,
        rfl, rfl, rfl, rfl⟩
  have hdR5_eq := (ricci4_and_pderiv4_eq_on_open hW_open hmet5).2
  -- Stage 6 (`w2`):
  have hw2_eq : ∀ z ∈ W, J₁.w2 z = J₂.w2 z := by
    let y₁ : Vec4 → (Fin 1 → ℝ) := fun w _ => J₁.w2 w
    let y₂ : Vec4 → (Fin 1 → ℝ) := fun w _ => J₂.w2 w
    have hy_eq : ∀ z ∈ W, y₁ z = y₂ z := fun z hz =>
      unique_linear_v_ode_on_ray_open hW_open
        (A := fun _ => (0 : (Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ))) (hA := continuousOn_const)
        (F := stage6ODE_F4 J₁.toStage5)
        ((contDiffOn_pi.mpr fun _ => hJ₁_1.hw2).mono hW_sub)
        ((contDiffOn_pi.mpr fun _ => hJ₂_1.hw2).mono hW_sub)
        (fun w hw => by ext _; exact (hproj₁ w hw).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
        (fun w hw => by ext _; exact (hproj₂ w hw).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
        (fun w hw hw0 hw1 => by ext _; exact (hinit w hw hw0 hw1).2.2.2.2.2.2.2)
        (fun w hw hw0 _ => by
          have hwc := hW_sub hw
          have hC2 := (pderiv4_zero_ricci4_jet_toStage6_sub_toStage5 hJ₁_3 hΩ₁_pos hg22₁_pos
            hdet₁_pos hwc hw0).2
          have hB := pderiv4_zero_ricci4_jet_sub_toStage6 hJ₁_3 hΩ₁_pos hg22₁_pos hdet₁_pos
            hwc hw0 0 1
          simp only [Fin.isValue, Fin.reduceEq, and_false, false_and, or_self, ↓reduceIte] at hB
          simp only [y₁, _root_.zero_apply, Pi.zero_apply, zero_add,
            stage6ODE_F4, projH4_eq_self hw0]
          change pderiv4 1 J₁.w2 w = _
          linarith [hC2, hB, (hdRic₁ w hw hw0).2.2])
        (fun w hw hw0 _ => by
          have hwc := hW_sub hw
          have hC2 := (pderiv4_zero_ricci4_jet_toStage6_sub_toStage5 hJ₂_3 hΩ₂_pos hg22₂_pos
            hdet₂_pos hwc hw0).2
          have hB := pderiv4_zero_ricci4_jet_sub_toStage6 hJ₂_3 hΩ₂_pos hg22₂_pos hdet₂_pos
            hwc hw0 0 1
          simp only [Fin.isValue, Fin.reduceEq, and_false, false_and, or_self, ↓reduceIte] at hB
          rw [← hdR5_eq w hw 0 0 1] at hC2
          simp only [y₂, _root_.zero_apply, Pi.zero_apply, zero_add,
            stage6ODE_F4, projH4_eq_self hw0]
          change pderiv4 1 J₂.w2 w = _
          linarith [hC2, hB, (hdRic₂ w hw hw0).2.2])
        hz (hW_ray z hz)
    exact fun z hz => congr_fun (hy_eq z hz) 0
  intro w hw
  obtain ⟨h1, h2, h3, h4⟩ := hstage0 w hw
  obtain ⟨h5, h6⟩ := hb1_eq w hw
  obtain ⟨h7, h8, h9⟩ := hk_eq w hw
  obtain ⟨h11, h12⟩ := hb2_eq w hw
  obtain ⟨h13, h14, h15⟩ := hh_eq w hw
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hw1_eq w hw, h11, h12, h13, h14, h15, hw2_eq w hw⟩

theorem unique_doubleNullJet_toStage6_on_ray_open {v_lo v_hi v₀ : ℝ}
    {W : Set Vec4} (hW_open : IsOpen W) (hW_sub : W ⊆ cylH4 v_lo v_hi)
    (hW_proj : ∀ u ∈ W, projH4 u ∈ W)
    (hW_ray : ∀ z ∈ W, ∀ s ∈ Icc (0 : ℝ) 1, rayToZ4 v₀ s z ∈ W)
    {J₁ J₂ : DoubleNullJetData4}
    (hJ₁_3 : JetDataContDiffOn4 3 v_lo v_hi J₁)
    (hJ₂_3 : JetDataContDiffOn4 3 v_lo v_hi J₂)
    (hΩ₁_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J₁.Ω₀ w)
    (hg22₁_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J₁.g22 w)
    (hdet₁_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J₁.g22 w * J₁.g33 w - (J₁.g23 w) ^ 2)
    (hΩ₂_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J₂.Ω₀ w)
    (hg22₂_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J₂.g22 w)
    (hdet₂_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J₂.g22 w * J₂.g33 w - (J₂.g23 w) ^ 2)
    (hproj₁ : JetDataProjInvOn4 W J₁)
    (hproj₂ : JetDataProjInvOn4 W J₂)
    (hstage0 : ∀ w ∈ W,
      J₁.Ω₀ w = J₂.Ω₀ w ∧ J₁.g22 w = J₂.g22 w ∧ J₁.g23 w = J₂.g23 w ∧ J₁.g33 w = J₂.g33 w)
    (hinit : ∀ w ∈ W, w 0 = 0 → w 1 = v₀ →
      J₁.b12 w = J₂.b12 w ∧ J₁.b13 w = J₂.b13 w ∧
      J₁.k22 w = J₂.k22 w ∧ J₁.k23 w = J₂.k23 w ∧ J₁.k33 w = J₂.k33 w ∧
      J₁.w1 w = J₂.w1 w ∧
      J₁.h22 w = J₂.h22 w ∧ J₁.h23 w = J₂.h23 w ∧
      J₁.w2 w = J₂.w2 w)
    (hRic₁ : ∀ w ∈ W, w 0 = 0 → ∀ μ ν : Fin 4, ricci4 (jetDoubleNullMetric4 J₁) w μ ν = 0)
    (hRic₂ : ∀ w ∈ W, w 0 = 0 → ∀ μ ν : Fin 4, ricci4 (jetDoubleNullMetric4 J₂) w μ ν = 0)
    (hdRic₁ : ∀ w ∈ W, w 0 = 0 →
      pderiv4 0 (fun u => ricci4 (jetDoubleNullMetric4 J₁) u 2 2) w = 0 ∧
      pderiv4 0 (fun u => ricci4 (jetDoubleNullMetric4 J₁) u 2 3) w = 0 ∧
      pderiv4 0 (fun u => ricci4 (jetDoubleNullMetric4 J₁) u 0 1) w = 0)
    (hdRic₂ : ∀ w ∈ W, w 0 = 0 →
      pderiv4 0 (fun u => ricci4 (jetDoubleNullMetric4 J₂) u 2 2) w = 0 ∧
      pderiv4 0 (fun u => ricci4 (jetDoubleNullMetric4 J₂) u 2 3) w = 0 ∧
      pderiv4 0 (fun u => ricci4 (jetDoubleNullMetric4 J₂) u 0 1) w = 0) :
    JetDataEqOnStage6_4 W J₁ J₂ := by
  refine unique_twoJet_of_trace hW_open hW_sub hW_proj hW_ray
    hJ₁_3 hJ₂_3 hΩ₁_pos hg22₁_pos hdet₁_pos hΩ₂_pos hg22₂_pos hdet₂_pos
    hproj₁ hproj₂ hstage0 ?_ hRic₁ hRic₂ hdRic₁ hdRic₂
  intro w hw hw0 hw1
  obtain ⟨ha,hb,hc,hd,he,hf,hg,hh,hi⟩ := hinit w hw hw0 hw1
  exact ⟨ha,hb,hc,hd,he,hf,fun _ => ⟨hg,hh⟩,hi⟩

/-- **Master Ray-Open Full Three-Jet (19-Field) Uniqueness**:
When in addition `∂_u Ric_{0 2} = ∂_u Ric_{0 3} = ∂_u Ric_{0 0} = 0` along `{w ∈ W | w 0 = 0}`, all
19 three-jet fields (`JetDataEqOn4 W J₁ J₂`) coincide on `W`, so `jetDoubleNullMetric4 J₁` and
`jetDoubleNullMetric4 J₂` coincide identically on `W`. -/
theorem unique_doubleNullJet_on_ray_open {v_lo v_hi v₀ : ℝ}
    {W : Set Vec4} (hW_open : IsOpen W) (hW_sub : W ⊆ cylH4 v_lo v_hi)
    (hW_proj : ∀ u ∈ W, projH4 u ∈ W)
    (hW_ray : ∀ z ∈ W, ∀ s ∈ Icc (0 : ℝ) 1, rayToZ4 v₀ s z ∈ W)
    {J₁ J₂ : DoubleNullJetData4}
    (hJ₁_3 : JetDataContDiffOn4 3 v_lo v_hi J₁)
    (hJ₂_3 : JetDataContDiffOn4 3 v_lo v_hi J₂)
    (hΩ₁_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J₁.Ω₀ w)
    (hg22₁_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J₁.g22 w)
    (hdet₁_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J₁.g22 w * J₁.g33 w - (J₁.g23 w) ^ 2)
    (hΩ₂_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J₂.Ω₀ w)
    (hg22₂_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J₂.g22 w)
    (hdet₂_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J₂.g22 w * J₂.g33 w - (J₂.g23 w) ^ 2)
    (hproj₁ : JetDataProjInvOn4 W J₁)
    (hproj₂ : JetDataProjInvOn4 W J₂)
    (hstage0 : ∀ w ∈ W,
      J₁.Ω₀ w = J₂.Ω₀ w ∧ J₁.g22 w = J₂.g22 w ∧ J₁.g23 w = J₂.g23 w ∧ J₁.g33 w = J₂.g33 w)
    (hinit : ∀ w ∈ W, w 0 = 0 → w 1 = v₀ →
      J₁.b12 w = J₂.b12 w ∧ J₁.b13 w = J₂.b13 w ∧
      J₁.k22 w = J₂.k22 w ∧ J₁.k23 w = J₂.k23 w ∧ J₁.k33 w = J₂.k33 w ∧
      J₁.w1 w = J₂.w1 w ∧
      J₁.h22 w = J₂.h22 w ∧ J₁.h23 w = J₂.h23 w ∧
      J₁.w2 w = J₂.w2 w)
    (hRic₁ : ∀ w ∈ W, w 0 = 0 → ∀ μ ν : Fin 4, ricci4 (jetDoubleNullMetric4 J₁) w μ ν = 0)
    (hRic₂ : ∀ w ∈ W, w 0 = 0 → ∀ μ ν : Fin 4, ricci4 (jetDoubleNullMetric4 J₂) w μ ν = 0)
    (hdRic₁ : ∀ w ∈ W, w 0 = 0 → ∀ μ ν : Fin 4,
      pderiv4 0 (fun u => ricci4 (jetDoubleNullMetric4 J₁) u μ ν) w = 0)
    (hdRic₂ : ∀ w ∈ W, w 0 = 0 → ∀ μ ν : Fin 4,
      pderiv4 0 (fun u => ricci4 (jetDoubleNullMetric4 J₂) u μ ν) w = 0) :
    JetDataEqOn4 W J₁ J₂ := by
  have heq6 := unique_doubleNullJet_toStage6_on_ray_open hW_open hW_sub hW_proj hW_ray
    hJ₁_3 hJ₂_3 hΩ₁_pos hg22₁_pos hdet₁_pos hΩ₂_pos hg22₂_pos hdet₂_pos
    hproj₁ hproj₂ hstage0 hinit hRic₁ hRic₂
    (fun w hw hw0 => ⟨hdRic₁ w hw hw0 2 2, hdRic₁ w hw hw0 2 3, hdRic₁ w hw hw0 0 1⟩)
    (fun w hw hw0 => ⟨hdRic₂ w hw hw0 2 2, hdRic₂ w hw hw0 2 3, hdRic₂ w hw hw0 0 1⟩)
  have hmet6 : ∀ u ∈ W,
      jetDoubleNullMetric4 J₁.toStage6 u = jetDoubleNullMetric4 J₂.toStage6 u :=
    jetDoubleNullMetric4_eq_on_of_jetDataEqOn4 hW_proj fun w hw => by
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ := heq6 w hw
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, rfl, rfl, rfl⟩
  have hdR6_eq := (ricci4_and_pderiv4_eq_on_open hW_open hmet6).2
  have h78_on_H : ∀ w ∈ W, w 0 = 0 →
      J₁.b32 w = J₂.b32 w ∧ J₁.b33 w = J₂.b33 w ∧ J₁.tau3 w = J₂.tau3 w := by
    intro w hw hw0
    have hwc := hW_sub hw
    obtain ⟨hsΩ, hsg22, hsg23, hsg33⟩ := hstage0 w hw
    have hΩ_ne : J₂.Ω₀ w ≠ 0 := ne_of_gt (hΩ₂_pos w hwc)
    have h4Ω_ne : 4 * (J₂.Ω₀ w) ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hΩ_ne)
    have hdet_ne : J₂.g22 w * J₂.g33 w - (J₂.g23 w) ^ 2 ≠ 0 := ne_of_gt (hdet₂_pos w hwc)
    have hB1_00 := pderiv4_zero_ricci4_jet_sub_toStage6 hJ₁_3 hΩ₁_pos hg22₁_pos hdet₁_pos hwc hw0 0 0
    have hB2_00 := pderiv4_zero_ricci4_jet_sub_toStage6 hJ₂_3 hΩ₂_pos hg22₂_pos hdet₂_pos hwc hw0 0 0
    have hB1_02 := pderiv4_zero_ricci4_jet_sub_toStage6 hJ₁_3 hΩ₁_pos hg22₁_pos hdet₁_pos hwc hw0 0 2
    have hB2_02 := pderiv4_zero_ricci4_jet_sub_toStage6 hJ₂_3 hΩ₂_pos hg22₂_pos hdet₂_pos hwc hw0 0 2
    have hB1_03 := pderiv4_zero_ricci4_jet_sub_toStage6 hJ₁_3 hΩ₁_pos hg22₁_pos hdet₁_pos hwc hw0 0 3
    have hB2_03 := pderiv4_zero_ricci4_jet_sub_toStage6 hJ₂_3 hΩ₂_pos hg22₂_pos hdet₂_pos hwc hw0 0 3
    simp only [Fin.isValue, Fin.reduceEq, and_self, and_false, true_or, false_or, or_self,
      ↓reduceIte, hsΩ, hsg22, hsg23, hsg33,
      hdRic₁ w hw hw0 0 0, hdRic₂ w hw hw0 0 0,
      hdRic₁ w hw hw0 0 2, hdRic₂ w hw hw0 0 2,
      hdRic₁ w hw hw0 0 3, hdRic₂ w hw hw0 0 3,
      hdR6_eq w hw 0 0 0, hdR6_eq w hw 0 0 2, hdR6_eq w hw 0 0 3] at hB1_00 hB2_00 hB1_02 hB2_02 hB1_03 hB2_03
    have htau : J₁.tau3 w = J₂.tau3 w := by linarith [hB1_00, hB2_00]
    have heq02 : J₂.g22 w * (J₁.b32 w - J₂.b32 w) + J₂.g23 w * (J₁.b33 w - J₂.b33 w) = 0 := by
      have hm : (J₂.g22 w * J₁.b32 w + J₂.g23 w * J₁.b33 w) / (4 * (J₂.Ω₀ w) ^ 2) =
          (J₂.g22 w * J₂.b32 w + J₂.g23 w * J₂.b33 w) / (4 * (J₂.Ω₀ w) ^ 2) := by
        linarith [hB1_02, hB2_02]
      have hm' := congr_arg (fun x => x * (4 * (J₂.Ω₀ w) ^ 2)) hm
      rw [div_mul_cancel₀ _ h4Ω_ne, div_mul_cancel₀ _ h4Ω_ne] at hm'
      linarith [hm']
    have heq03 : J₂.g23 w * (J₁.b32 w - J₂.b32 w) + J₂.g33 w * (J₁.b33 w - J₂.b33 w) = 0 := by
      have hm : (J₂.g23 w * J₁.b32 w + J₂.g33 w * J₁.b33 w) / (4 * (J₂.Ω₀ w) ^ 2) =
          (J₂.g23 w * J₂.b32 w + J₂.g33 w * J₂.b33 w) / (4 * (J₂.Ω₀ w) ^ 2) := by
        linarith [hB1_03, hB2_03]
      have hm' := congr_arg (fun x => x * (4 * (J₂.Ω₀ w) ^ 2)) hm
      rw [div_mul_cancel₀ _ h4Ω_ne, div_mul_cancel₀ _ h4Ω_ne] at hm'
      linarith [hm']
    have hm32 : (J₂.g22 w * J₂.g33 w - (J₂.g23 w) ^ 2) * (J₁.b32 w - J₂.b32 w) = 0 := by
      linear_combination (J₂.g33 w) * heq02 - (J₂.g23 w) * heq03
    have hm33 : (J₂.g22 w * J₂.g33 w - (J₂.g23 w) ^ 2) * (J₁.b33 w - J₂.b33 w) = 0 := by
      linear_combination -(J₂.g23 w) * heq02 + (J₂.g22 w) * heq03
    exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp hm32).resolve_left hdet_ne),
           sub_eq_zero.mp ((mul_eq_zero.mp hm33).resolve_left hdet_ne), htau⟩
  intro z hz
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ := heq6 z hz
  obtain ⟨hb32_p, hb33_p, htau_p⟩ := h78_on_H (projH4 z) (hW_proj z hz) (projH4_zero z)
  rw [(hproj₁ z hz).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      (hproj₂ z hz).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hb32_p
  rw [(hproj₁ z hz).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      (hproj₂ z hz).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hb33_p
  rw [(hproj₁ z hz).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
      (hproj₂ z hz).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2] at htau_p
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16,
    hb32_p, hb33_p, htau_p⟩

end TruthMines.SubextremalKerrHorizonGluing
