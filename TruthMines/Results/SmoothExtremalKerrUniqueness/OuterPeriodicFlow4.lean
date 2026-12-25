module

public import TruthMines.Results.SmoothExtremalKerrUniqueness.AxisAndOrbitPositivity4

/-!
# Global `2π`-Periodic Outer Killing Flow from Kaluza–Klein Speed Conservation and Collar Trapping

Proves that any smooth `T`-commuting Killing vector field `Z` on the full exterior spacetime
`E = ℝ × S.toExterior.Q` of `S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4` agreeing on
`stationaryCylinder4 G.W_ext` with `G : GlobalErgoregionKillingExtension4 S.toExterior` generates a
complete smooth effective `2π`-periodic Killing flow `Φ : ℝ → Vec4 → Vec4` on `E` (without requiring
any asymptotic Killing expansion or real analyticity):

1. **Kaluza–Klein Schur-Complement Coercivity (`schur_complement_quadForm_identity4`,
   `asymptotic_end_schur_coercive4`)**:
   Completes the square in `V 0` to express the `3 × 3` spatial quotient quadratic form as
   `quadForm4 M V - (bilinForm4 M (basisVec4 0) V)² / M 0 0`, and uses `O(r⁻¹)` asymptotic flatness
   to establish `(1/2) ‖w‖² ≤ h_end(w, w)` and `g_end 0 0 ≤ -1/2` for `‖y‖ ≥ R_spd`.
2. **Conservation of Killing Invariants & End-Chart Speed Bound
   (`killing_invariants_constant_along_trajectory4`,
   `end_chart_spatial_speed_bound_along_killing_trajectory4`)**:
   Proves constancy of `g(Z, Z)`, `g(T, Z)`, and `g(T, T)` along integral curves of `Z`, bounding
   the Euclidean speed `‖y'(s)‖` in the asymptotic end chart uniformly across compact initial sets.
3. **Inner Collar Trapping, Compact Shell Exhaustion, and Global `2π`-Periodicity
   (`exists_outer_periodic_killing_flow4`)**:
   Combines `G.Φ`-orbit trapping at an inner collar sphere `‖u‖ = r_barrier ∈ (1, R_init)` with the
   outer end-chart speed bound to trap trajectories uniformly inside compact shells
   `exhaustShell3 S N₀ ⊆ S.toExterior.Q`, stitches the cutoff flows of
   `exists_global_stationary_cutoff_flow4` into a global `C^∞` flow `Φ`, and deduces
   `Φ (2π) = id` on `E` by `isometry_eq_id_on_connected_of_fix_and_jacobian_one4`.
-/

@[expose] public section

noncomputable section

open Filter Finset Function Matrix Metric Set Topology
open scoped ContDiff

namespace TruthMines.Results.SmoothExtremalKerrUniqueness.Internal

open TruthMines.DegenerateErgoregionKillingExtension

/-! ### 1. Kaluza–Klein Schur-complement identity and asymptotic end coercivity -/

/-- Exact Kaluza–Klein Schur-complement completion of the square for any symmetric `4 × 4` matrix
`M` with `M 0 0 ≠ 0`:
`∑_{i,j=1}^3 (M_{ij} - M_{0i} M_{0j} / M_{00}) V_i V_j = M(V, V) - (M(e_0, V))² / M_{00}`. -/
lemma schur_complement_quadForm_identity4
    {M : Matrix (Fin 4) (Fin 4) ℝ} (hM : M.IsSymm) (hM00 : M 0 0 ≠ 0) (V : Vec4) :
    (∑ i : Fin 3, ∑ j : Fin 3,
      (M i.succ j.succ - M 0 i.succ * M 0 j.succ / M 0 0) * V i.succ * V j.succ) =
      quadForm4 M V - (bilinForm4 M (basisVec4 0) V) ^ 2 / M 0 0 := by
  have h10 : M 1 0 = M 0 1 := by
    have := congr_fun (congr_fun hM 0) 1; simpa [Matrix.transpose_apply] using this
  have h20 : M 2 0 = M 0 2 := by
    have := congr_fun (congr_fun hM 0) 2; simpa [Matrix.transpose_apply] using this
  have h30 : M 3 0 = M 0 3 := by
    have := congr_fun (congr_fun hM 0) 3; simpa [Matrix.transpose_apply] using this
  unfold quadForm4 bilinForm4
  simp only [Fin.sum_univ_four, Fin.sum_univ_three, Fin.succ, basisVec4_apply]
  norm_num
  rw [h10, h20, h30]
  field_simp [hM00]
  ring

/-- Outer radius threshold `R_spd = max (S.R_end + 1) (36 * S.C_af + 1)` beyond which the
pulled-back metric `g_end` in the stationary asymptotic end chart has `g_end 0 0 ≤ -1/2` and
`(1/2)`-Euclidean coercive spatial Schur complement. -/
def asymptoticSchurRadius (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4) : ℝ :=
  max (S.R_end + 1) (36 * S.C_af + 1)

lemma asymptoticSchurRadius_gt_R_end
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4) :
    S.R_end < asymptoticSchurRadius S := by
  unfold asymptoticSchurRadius
  linarith [le_max_left (S.R_end + 1) (36 * S.C_af + 1)]

lemma isSymm_pullbackSym2_4
    {Φ : Vec4 → Vec4} {g : Sym2Field4} {x : Vec4} (hg : (g (Φ x)).IsSymm) :
    (pullbackSym2_4 Φ g x).IsSymm := by
  ext a b
  rw [Matrix.transpose_apply, pullbackSym2_4_apply, pullbackSym2_4_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
  have hmn : g (Φ x) n m = g (Φ x) m n := by
    have := congr_fun (congr_fun hg m) n
    simpa [Matrix.transpose_apply] using this
  rw [hmn]
  ring

/-- Coercivity of the Kaluza–Klein spatial Schur complement of `g_end` on
`{x_end | euclidNorm3 (spatialProj4 x_end) ≥ asymptoticSchurRadius S}`:
`g_end 0 0 ≤ -1/2` and `(1/2) ‖spatialProj4 V‖² ≤ M(V, V) - (M(e₀, V))² / M_{00}`. -/
lemma asymptotic_end_schur_coercive4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    {x_end : Vec4}
    (hr : asymptoticSchurRadius S ≤ euclidNorm3 (spatialProj4 x_end)) :
    let g_end : Sym2Field4 :=
      pullbackSym2_4 (stationaryEndMap4 S.τ_end S.Φ_end) S.toExterior.g
    g_end x_end 0 0 ≤ -(1 / 2 : ℝ) ∧
      ∀ V : Vec4,
        (1 / 2 : ℝ) * euclidNormSq3 (spatialProj4 V) ≤
          quadForm4 (g_end x_end) V -
            (bilinForm4 (g_end x_end) (basisVec4 0) V) ^ 2 / (g_end x_end 0 0) := by
  intro g_end
  let y : Vec3 := spatialProj4 x_end
  let r : ℝ := euclidNorm3 y
  have hr_gt_end : S.R_end < r := lt_of_lt_of_le (asymptoticSchurRadius_gt_R_end S) hr
  have hy_mem : y ∈ exteriorBall3 S.R_end := by
    change S.R_end ^ 2 < euclidNormSq3 y
    have h1 : 0 < S.R_end := S.R_end_pos
    have h2 : r ^ 2 = euclidNormSq3 y := Real.sq_sqrt (euclidNormSq3_nonneg y)
    nlinarith
  have hx_mem : x_end ∈ stationaryCylinder4 (exteriorBall3 S.R_end) := hy_mem
  have hCaf_pos : 0 < S.C_af := S.C_af_pos
  have hr_ge_36 : 36 * S.C_af + 1 ≤ r :=
    le_trans (le_max_right (S.R_end + 1) (36 * S.C_af + 1)) hr
  have hr_pos : 0 < r := by linarith
  have hdiv_le : S.C_af / r ≤ 1 / 36 := by
    rw [div_le_div_iff₀ hr_pos (by norm_num : (0 : ℝ) < 36)]
    linarith
  have hdecay := (S.asymptotic_flatness_decay x_end hx_mem).1
  have h00_abs : |g_end x_end 0 0 - (-1)| ≤ 1 / 36 := by
    have h := hdecay 0 0
    have hmink00 : minkowskiMat4 0 0 = -1 := rfl
    rw [hmink00] at h
    exact le_trans h hdiv_le
  have h00_le : g_end x_end 0 0 ≤ -(1 / 2 : ℝ) := by
    linarith [(abs_le.mp h00_abs).2]
  have h00_neg : g_end x_end 0 0 < 0 := by linarith
  have h00_ne : g_end x_end 0 0 ≠ 0 := ne_of_lt h00_neg
  have h00_abs_ge : (1 / 2 : ℝ) ≤ |g_end x_end 0 0| := by
    rw [abs_of_neg h00_neg]; linarith
  -- Symmetry of `g_end x_end`
  have hΦx_in_Ω : stationaryEndMap4 S.τ_end S.Φ_end x_end ∈
      stationaryCylinder4 S.toExterior.Ω₃ :=
    S.toExterior.Q_sub_Ω₃ (S.Q_end_sub_Q (S.Φ_end_maps hy_mem))
  have hsymm : (g_end x_end).IsSymm :=
    isSymm_pullbackSym2_4 (S.toExterior.vacuum.lorentzian _ hΦx_in_Ω).symm
  refine ⟨h00_le, fun V => ?_⟩
  rw [← schur_complement_quadForm_identity4 hsymm h00_ne V]
  -- Bound each Schur perturbation `δ_{ij}` by `1 / 18`.
  have h0i : ∀ i : Fin 3, |g_end x_end 0 i.succ| ≤ 1 / 36 := by
    intro i
    have h := hdecay 0 i.succ
    have hmink : minkowskiMat4 0 i.succ = 0 := by
      fin_cases i <;> rfl
    rw [hmink, sub_zero] at h
    exact le_trans h hdiv_le
  have hij : ∀ i j : Fin 3,
      |g_end x_end i.succ j.succ - (if i = j then (1 : ℝ) else 0)| ≤ 1 / 36 := by
    intro i j
    have h := hdecay i.succ j.succ
    have hmink : minkowskiMat4 i.succ j.succ = (if i = j then (1 : ℝ) else 0) := by
      fin_cases i <;> fin_cases j <;> rfl
    rw [hmink] at h
    exact le_trans h hdiv_le
  let H : Fin 3 → Fin 3 → ℝ := fun i j =>
    g_end x_end i.succ j.succ - g_end x_end 0 i.succ * g_end x_end 0 j.succ / g_end x_end 0 0
  let Δ : Fin 3 → Fin 3 → ℝ := fun i j => H i j - (if i = j then (1 : ℝ) else 0)
  have hΔ_le : ∀ i j : Fin 3, |Δ i j| ≤ 1 / 18 := by
    intro i j
    dsimp only [Δ, H]
    have h1 := hij i j
    have h2 : |g_end x_end 0 i.succ * g_end x_end 0 j.succ / g_end x_end 0 0| ≤ 1 / 36 := by
      rw [abs_div, abs_mul]
      have hnum : |g_end x_end 0 i.succ| * |g_end x_end 0 j.succ| ≤ (1 / 36) * (1 / 36) :=
        mul_le_mul (h0i i) (h0i j) (abs_nonneg _) (by norm_num)
      have hdiv1 : |g_end x_end 0 i.succ| * |g_end x_end 0 j.succ| / |g_end x_end 0 0| ≤
          ((1 / 36 : ℝ) * (1 / 36)) / (1 / 2) :=
        div_le_div₀ (by norm_num) hnum (by norm_num) h00_abs_ge
      linarith
    have htri : |(g_end x_end i.succ j.succ - (if i = j then (1 : ℝ) else 0)) -
        g_end x_end 0 i.succ * g_end x_end 0 j.succ / g_end x_end 0 0| ≤
        |g_end x_end i.succ j.succ - (if i = j then (1 : ℝ) else 0)| +
        |g_end x_end 0 i.succ * g_end x_end 0 j.succ / g_end x_end 0 0| := abs_sub _ _
    have heq : g_end x_end i.succ j.succ -
        g_end x_end 0 i.succ * g_end x_end 0 j.succ / g_end x_end 0 0 -
        (if i = j then (1 : ℝ) else 0) =
        (g_end x_end i.succ j.succ - (if i = j then (1 : ℝ) else 0)) -
        g_end x_end 0 i.succ * g_end x_end 0 j.succ / g_end x_end 0 0 := by ring
    rw [heq]
    linarith
  let w : Vec3 := spatialProj4 V
  have hterm : ∀ i j : Fin 3,
      -(1 / 36 : ℝ) * (w i ^ 2 + w j ^ 2) ≤ Δ i j * w i * w j := by
    intro i j
    have habs : |Δ i j * w i * w j| ≤ (1 / 18 : ℝ) * (|w i| * |w j|) := by
      rw [abs_mul, abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_right (hΔ_le i j) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    have hamgm : 2 * (|w i| * |w j|) ≤ w i ^ 2 + w j ^ 2 := by
      have hsq : 0 ≤ (|w i| - |w j|) ^ 2 := sq_nonneg _
      have hwi : |w i| ^ 2 = w i ^ 2 := sq_abs _
      have hwj : |w j| ^ 2 = w j ^ 2 := sq_abs _
      linarith
    have hle : |Δ i j * w i * w j| ≤ (1 / 36 : ℝ) * (w i ^ 2 + w j ^ 2) := by linarith
    linarith [(abs_le.mp hle).1]
  have hsum_Δ :
      -(1 / 6 : ℝ) * euclidNormSq3 w ≤ ∑ i : Fin 3, ∑ j : Fin 3, Δ i j * w i * w j := by
    have h1 : (∑ i : Fin 3, ∑ j : Fin 3, -(1 / 36 : ℝ) * (w i ^ 2 + w j ^ 2)) ≤
        ∑ i : Fin 3, ∑ j : Fin 3, Δ i j * w i * w j :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
    have h2 : (∑ i : Fin 3, ∑ j : Fin 3, -(1 / 36 : ℝ) * (w i ^ 2 + w j ^ 2)) =
        -(1 / 6 : ℝ) * euclidNormSq3 w := by
      unfold euclidNormSq3
      simp only [Fin.sum_univ_three]
      ring
    rwa [h2] at h1
  have hsum_H :
      (∑ i : Fin 3, ∑ j : Fin 3, H i j * w i * w j) =
        euclidNormSq3 w + ∑ i : Fin 3, ∑ j : Fin 3, Δ i j * w i * w j := by
    have hH_eq : ∀ i j : Fin 3,
        H i j * w i * w j = (if i = j then (1 : ℝ) else 0) * w i * w j + Δ i j * w i * w j := by
      intro i j; dsimp only [Δ]; ring
    simp_rw [hH_eq, Finset.sum_add_distrib]
    congr 1
    unfold euclidNormSq3
    simp only [Fin.sum_univ_three]
    norm_num
    ring
  have hw_nn : 0 ≤ euclidNormSq3 w := euclidNormSq3_nonneg w
  change (1 / 2 : ℝ) * euclidNormSq3 w ≤ ∑ i : Fin 3, ∑ j : Fin 3, H i j * w i * w j
  linarith

/-! ### 2. Conservation of Killing inner products and asymptotic end speed bound -/

/-- If `Z` is Killing at `x` (`lieDerivMetric4 Z g x = 0`) and commutes with `X` and `Y` at `x`
(`lieBracket4 Z X x = 0`, `lieBracket4 Z Y x = 0`), then `Z` differentiates `g(X, Y)` to `0` at `x`. -/
lemma dirDeriv4_bilinForm4_eq_zero_of_killing_comm4
    {g : Sym2Field4} {X Y Z : VecField4} {x : Vec4}
    (hg_d : ∀ α β : Fin 4, DifferentiableAt ℝ (fun z => g z α β) x)
    (hX_d : ∀ α : Fin 4, DifferentiableAt ℝ (fun z => X z α) x)
    (hY_d : ∀ α : Fin 4, DifferentiableAt ℝ (fun z => Y z α) x)
    (_hZ_d : ∀ α : Fin 4, DifferentiableAt ℝ (fun z => Z z α) x)
    (hkill : ∀ α β : Fin 4, lieDerivMetric4 Z g x α β = 0)
    (hZX : lieBracket4 Z X x = 0)
    (hZY : lieBracket4 Z Y x = 0) :
    dirDeriv4 (fun z => bilinForm4 (g z) (X z) (Y z)) x (Z x) = 0 := by
  have hpderiv_bilin : ∀ μ : Fin 4,
      pderiv4 μ (fun z => bilinForm4 (g z) (X z) (Y z)) x =
        ∑ α : Fin 4, ∑ β : Fin 4,
          (pderiv4 μ (fun z => X z α) x * g x α β * Y x β +
           X x α * pderiv4 μ (fun z => g z α β) x * Y x β +
           X x α * g x α β * pderiv4 μ (fun z => Y z β) x) := by
    intro μ
    unfold bilinForm4
    rw [pderiv4_sum univ (fun α _ => DifferentiableAt.fun_sum fun β _ =>
      ((hX_d α).fun_mul (hg_d α β)).fun_mul (hY_d β)) μ]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [pderiv4_sum univ (fun β _ => ((hX_d α).fun_mul (hg_d α β)).fun_mul (hY_d β)) μ]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [pderiv4_mul ((hX_d α).fun_mul (hg_d α β)) (hY_d β) μ,
        pderiv4_mul (hX_d α) (hg_d α β) μ]
    ring
  have hZX_eq : ∀ α : Fin 4,
      (∑ μ : Fin 4, Z x μ * pderiv4 μ (fun z => X z α) x) =
      (∑ ρ : Fin 4, X x ρ * pderiv4 ρ (fun z => Z z α) x) := by
    intro α
    have h := congr_fun hZX α
    unfold lieBracket4 at h
    simp only [Pi.zero_apply, Finset.sum_sub_distrib] at h
    exact sub_eq_zero.mp h
  have hZY_eq : ∀ β : Fin 4,
      (∑ μ : Fin 4, Z x μ * pderiv4 μ (fun z => Y z β) x) =
      (∑ ρ : Fin 4, Y x ρ * pderiv4 ρ (fun z => Z z β) x) := by
    intro β
    have h := congr_fun hZY β
    unfold lieBracket4 at h
    simp only [Pi.zero_apply, Finset.sum_sub_distrib] at h
    exact sub_eq_zero.mp h
  unfold dirDeriv4
  simp_rw [hpderiv_bilin]
  have halg :
      (∑ μ : Fin 4, Z x μ *
        ∑ α : Fin 4, ∑ β : Fin 4,
          (pderiv4 μ (fun z => X z α) x * g x α β * Y x β +
           X x α * pderiv4 μ (fun z => g z α β) x * Y x β +
           X x α * g x α β * pderiv4 μ (fun z => Y z β) x)) =
      (∑ α : Fin 4, ∑ β : Fin 4,
        ((∑ μ : Fin 4, Z x μ * pderiv4 μ (fun z => X z α) x) * g x α β * Y x β +
         X x α * (∑ μ : Fin 4, Z x μ * pderiv4 μ (fun z => g z α β) x) * Y x β +
         X x α * g x α β * (∑ μ : Fin 4, Z x μ * pderiv4 μ (fun z => Y z β) x))) := by
    simp only [Fin.sum_univ_four]
    ring
  rw [halg]
  simp_rw [hZX_eq, hZY_eq]
  have hlie_eq :
      (∑ α : Fin 4, ∑ β : Fin 4,
        ((∑ ρ : Fin 4, X x ρ * pderiv4 ρ (fun z => Z z α) x) * g x α β * Y x β +
         X x α * (∑ μ : Fin 4, Z x μ * pderiv4 μ (fun z => g z α β) x) * Y x β +
         X x α * g x α β * (∑ ρ : Fin 4, Y x ρ * pderiv4 ρ (fun z => Z z β) x))) =
      ∑ α : Fin 4, ∑ β : Fin 4, X x α * Y x β * lieDerivMetric4 Z g x α β := by
    unfold lieDerivMetric4
    simp only [Fin.sum_univ_four]
    ring
  rw [hlie_eq]
  simp_rw [hkill, mul_zero, Finset.sum_const_zero]

/-- Constancy of `g(Z, Z)`, `g(T, Z)`, and `g(T, T)` along any integral curve `γ` of a `T`-commuting
Killing vector field `Z` on an open domain `U ⊆ ℝ⁴`. -/
lemma killing_invariants_constant_along_trajectory4
    {g : Sym2Field4} {U : Set Vec4}
    (hg : IsSmoothLorentzianMetric4 g U)
    {Z : VecField4}
    (hZ_kill : IsKillingField4 Z g U)
    (hZ_comm : ∀ x ∈ U, lieBracket4 stationaryVec4 Z x = 0)
    (hT_kill : IsKillingField4 stationaryVec4 g U)
    {γ : ℝ → Vec4} {a b t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b)
    (hγ_mem : ∀ s ∈ Icc a b, γ s ∈ U)
    (hγ_ode : ∀ s ∈ Icc a b, ∀ μ : Fin 4, HasDerivAt (fun τ => γ τ μ) (Z (γ s) μ) s) :
    ∀ s ∈ Icc a b,
      quadForm4 (g (γ s)) (Z (γ s)) = quadForm4 (g (γ t₀)) (Z (γ t₀)) ∧
      bilinForm4 (g (γ s)) (stationaryVec4 (γ s)) (Z (γ s)) =
        bilinForm4 (g (γ t₀)) (stationaryVec4 (γ t₀)) (Z (γ t₀)) ∧
      quadForm4 (g (γ s)) (stationaryVec4 (γ s)) =
        quadForm4 (g (γ t₀)) (stationaryVec4 (γ t₀)) := by
  have hU_open : IsOpen U := hg.open_domain
  have hconst_pair : ∀ (X Y : VecField4),
      (∀ α : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => X z α) U) →
      (∀ α : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => Y z α) U) →
      (∀ x ∈ U, lieBracket4 Z X x = 0) →
      (∀ x ∈ U, lieBracket4 Z Y x = 0) →
      ∀ s ∈ Icc a b,
        bilinForm4 (g (γ s)) (X (γ s)) (Y (γ s)) =
          bilinForm4 (g (γ t₀)) (X (γ t₀)) (Y (γ t₀)) := by
    intro X Y hX_cd hY_cd hZX hZY
    let φ : Vec4 → ℝ := fun z => bilinForm4 (g z) (X z) (Y z)
    have hφ_cd : ContDiffOn ℝ (⊤ : ℕ∞) φ U := by
      unfold φ bilinForm4
      exact ContDiffOn.sum fun α _ => ContDiffOn.sum fun β _ =>
        ((hX_cd α).mul (hg.smooth α β)).mul (hY_cd β)
    have hd_zero : ∀ s ∈ Icc a b, HasDerivAt (fun τ => φ (γ τ)) 0 s := by
      intro s hs
      have hxU : γ s ∈ U := hγ_mem s hs
      have hφ_d : DifferentiableAt ℝ φ (γ s) :=
        (((hφ_cd.contDiffAt (hU_open.mem_nhds hxU)).of_le (by simp)).differentiableAt one_ne_zero)
      have hγ_vec_hd : HasDerivAt γ (Z (γ s)) s := by
        have hsum : HasDerivAt (fun τ : ℝ => ∑ μ : Fin 4, (γ τ μ) • basisVec4 μ)
            (∑ μ : Fin 4, (Z (γ s) μ) • basisVec4 μ) s :=
          HasDerivAt.fun_sum fun μ _ => (hγ_ode s hs μ).smul_const (basisVec4 μ)
        have hf : (fun τ : ℝ => ∑ μ : Fin 4, (γ τ μ) • basisVec4 μ) = γ := by
          ext τ ν; simp [basisVec4_apply]
        have hw : (∑ μ : Fin 4, (Z (γ s) μ) • basisVec4 μ) = Z (γ s) := by
          ext ν; simp [basisVec4_apply]
        rwa [hf, hw] at hsum
      have hcomp := hφ_d.hasFDerivAt.comp_hasDerivAt s hγ_vec_hd
      have hdd : (fderiv ℝ φ (γ s)) (Z (γ s)) = dirDeriv4 φ (γ s) (Z (γ s)) :=
        fderiv_apply_eq_sum_pderiv4 φ (γ s) (Z (γ s))
      have hz0 : dirDeriv4 φ (γ s) (Z (γ s)) = 0 :=
        dirDeriv4_bilinForm4_eq_zero_of_killing_comm4
          (fun α β => (((hg.smooth α β).contDiffAt (hU_open.mem_nhds hxU)).of_le
            (by simp)).differentiableAt one_ne_zero)
          (fun α => (((hX_cd α).contDiffAt (hU_open.mem_nhds hxU)).of_le
            (by simp)).differentiableAt one_ne_zero)
          (fun α => (((hY_cd α).contDiffAt (hU_open.mem_nhds hxU)).of_le
            (by simp)).differentiableAt one_ne_zero)
          (fun α => (((hZ_kill.smooth α).contDiffAt (hU_open.mem_nhds hxU)).of_le
            (by simp)).differentiableAt one_ne_zero)
          (hZ_kill.killing (γ s) hxU)
          (hZX (γ s) hxU) (hZY (γ s) hxU)
      rw [hdd, hz0] at hcomp
      simpa [Function.comp_def] using hcomp
    intro s hs
    have hsub : ∀ u ∈ Icc a b, φ (γ u) - φ (γ t₀) = 0 :=
      linear_ode_zero_on_Icc (f := fun u : ℝ => φ (γ u) - φ (γ t₀))
        (df := fun _ : ℝ => (0 : ℝ)) (c := fun _ : ℝ => (0 : ℝ)) ht₀ continuousOn_const
        (fun u hu => by simpa using (hd_zero u hu).sub_const (φ (γ t₀)))
        (fun _ _ => by ring)
        (sub_self (φ (γ t₀)))
    exact sub_eq_zero.mp (hsub s hs)
  have hZZ : ∀ x ∈ U, lieBracket4 Z Z x = 0 := fun x _ => by
    ext μ; unfold lieBracket4; simp
  have hZT : ∀ x ∈ U, lieBracket4 Z stationaryVec4 x = 0 := fun x hx => by
    ext μ
    have h := congr_fun (hZ_comm x hx) μ
    unfold lieBracket4 at h ⊢
    simp only [Pi.zero_apply, Finset.sum_sub_distrib] at h ⊢
    exact sub_eq_zero.mpr (sub_eq_zero.mp h).symm
  intro s hs
  exact ⟨hconst_pair Z Z hZ_kill.smooth hZ_kill.smooth hZZ hZZ s hs,
         hconst_pair stationaryVec4 Z hT_kill.smooth hZ_kill.smooth hZT hZZ s hs,
         hconst_pair stationaryVec4 stationaryVec4 hT_kill.smooth hT_kill.smooth hZT hZT s hs⟩

/-- Cauchy–Schwarz inequality in `ℝ³` (`Vec3`). -/
lemma cauchy_schwarz_vec3 (a b : Vec3) :
    (∑ i : Fin 3, a i * b i) ^ 2 ≤ euclidNormSq3 a * euclidNormSq3 b := by
  unfold euclidNormSq3
  simp only [Fin.sum_univ_three]
  nlinarith [sq_nonneg (a 0 * b 1 - a 1 * b 0),
             sq_nonneg (a 0 * b 2 - a 2 * b 0),
             sq_nonneg (a 1 * b 2 - a 2 * b 1)]

/-- Triangle inequality for `euclidNorm3` on `Vec3`. -/
lemma euclidNorm3_add_le (a b : Vec3) :
    euclidNorm3 (a + b) ≤ euclidNorm3 a + euclidNorm3 b := by
  have ha_nn : 0 ≤ euclidNorm3 a := euclidNorm3_nonneg a
  have hb_nn : 0 ≤ euclidNorm3 b := euclidNorm3_nonneg b
  have hsum_nn : 0 ≤ euclidNorm3 a + euclidNorm3 b := add_nonneg ha_nn hb_nn
  rw [← Real.sqrt_sq hsum_nn]
  apply Real.sqrt_le_sqrt
  have hcs := cauchy_schwarz_vec3 a b
  have hcs_sqrt : (∑ i : Fin 3, a i * b i) ≤ euclidNorm3 a * euclidNorm3 b := by
    have h1 : |∑ i : Fin 3, a i * b i| ≤ Real.sqrt (euclidNormSq3 a * euclidNormSq3 b) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hcs
    rw [Real.sqrt_mul (euclidNormSq3_nonneg a)] at h1
    exact (le_abs_self _).trans h1
  have hexp : euclidNormSq3 (a + b) =
      euclidNormSq3 a + 2 * (∑ i : Fin 3, a i * b i) + euclidNormSq3 b := by
    unfold euclidNormSq3
    simp only [Pi.add_apply, Fin.sum_univ_three]
    ring
  have hsq_a : (euclidNorm3 a) ^ 2 = euclidNormSq3 a := sq_euclidNorm3 a
  have hsq_b : (euclidNorm3 b) ^ 2 = euclidNormSq3 b := sq_euclidNorm3 b
  linarith

/-- Mean-value displacement bound for a `Vec3`-valued curve `y : ℝ → Vec3` on `[s₀, s₁]` with
squared speed `euclidNormSq3 (v s) ≤ V_max ^ 2` (`0 ≤ V_max`). -/
lemma euclidNorm3_le_add_mul_of_sq_speed_le3
    {y v : ℝ → Vec3} {s₀ s₁ V_max : ℝ} (hs : s₀ ≤ s₁) (hV : 0 ≤ V_max)
    (hy_hd : ∀ s ∈ Icc s₀ s₁, ∀ i : Fin 3, HasDerivAt (fun τ => y τ i) (v s i) s)
    (hv_le : ∀ s ∈ Icc s₀ s₁, euclidNormSq3 (v s) ≤ V_max ^ 2) :
    euclidNorm3 (y s₁) ≤ euclidNorm3 (y s₀) + V_max * (s₁ - s₀) := by
  let Δ : Vec3 := y s₁ - y s₀
  have hΔ_bound : euclidNorm3 Δ ≤ V_max * (s₁ - s₀) := by
    by_cases hΔ0 : euclidNorm3 Δ = 0
    · rw [hΔ0]; exact mul_nonneg hV (sub_nonneg.mpr hs)
    · have hΔ_pos : 0 < euclidNorm3 Δ :=
        lt_of_le_of_ne (euclidNorm3_nonneg Δ) (Ne.symm hΔ0)
      let φ : ℝ → ℝ := fun τ => ∑ i : Fin 3, Δ i * y τ i
      have hφ_hd : ∀ s ∈ Icc s₀ s₁,
          HasDerivWithinAt φ (∑ i : Fin 3, Δ i * v s i) (Icc s₀ s₁) s := by
        intro s hmem
        exact (HasDerivAt.fun_sum fun i _ =>
          (hy_hd s hmem i).const_mul (Δ i)).hasDerivWithinAt
      have hφ'_le : ∀ s ∈ Icc s₀ s₁, ‖∑ i : Fin 3, Δ i * v s i‖ ≤ euclidNorm3 Δ * V_max := by
        intro s hmem
        rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
        have h1 := (cauchy_schwarz_vec3 Δ (v s)).trans
          (mul_le_mul_of_nonneg_left (hv_le s hmem) (euclidNormSq3_nonneg Δ))
        have h2 : Real.sqrt (euclidNormSq3 Δ * V_max ^ 2) = euclidNorm3 Δ * V_max := by
          rw [Real.sqrt_mul (euclidNormSq3_nonneg Δ), Real.sqrt_sq hV]
          rfl
        rw [← h2]
        exact Real.sqrt_le_sqrt h1
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        hφ_hd hφ'_le (convex_Icc s₀ s₁) ⟨le_rfl, hs⟩ ⟨hs, le_rfl⟩
      have hφ_diff : φ s₁ - φ s₀ = (euclidNorm3 Δ) ^ 2 := by
        rw [sq_euclidNorm3]
        dsimp only [φ, Δ]
        unfold euclidNormSq3
        simp only [Pi.sub_apply, Fin.sum_univ_three]
        ring
      rw [hφ_diff, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
          Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hs)] at hmvt
      nlinarith
  have heq : y s₁ = y s₀ + Δ := by dsimp [Δ]; abel
  rw [heq]
  exact (euclidNorm3_add_le (y s₀) Δ).trans (add_le_add_right hΔ_bound _)

/-- Along any integral curve `γ` of a `T`-commuting Killing vector field `Z` in
`S.toExterior.exteriorDomain` on `[a, b]` (`t₀ ∈ [a, b]`), at every `s ∈ [a, b]` where
`spatialProj4 (γ s) ∈ S.Q_end` and `asymptoticSchurRadius S ≤ euclidNorm3 (S.Φ_end_inv (spatialProj4 (γ s)))`,
the end-chart spatial curve `τ ↦ S.Φ_end_inv (spatialProj4 (γ τ))` is differentiable at `s` with
squared Euclidean velocity bounded by `2 * (|c_Z| + 2 * c_{TZ}²)`. -/
lemma end_chart_spatial_speed_bound_along_killing_trajectory4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    {Z : VecField4}
    (hZ_kill : IsKillingField4 Z S.toExterior.g S.toExterior.exteriorDomain)
    (hZ_comm : ∀ x ∈ S.toExterior.exteriorDomain, lieBracket4 stationaryVec4 Z x = 0)
    {γ : ℝ → Vec4} {a b t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b)
    (hγ_mem : ∀ s ∈ Icc a b, γ s ∈ S.toExterior.exteriorDomain)
    (hγ_ode : ∀ s ∈ Icc a b, ∀ μ : Fin 4, HasDerivAt (fun τ => γ τ μ) (Z (γ s) μ) s)
    {s : ℝ} (hs : s ∈ Icc a b)
    (hq_end : spatialProj4 (γ s) ∈ S.Q_end)
    (hr_ge : asymptoticSchurRadius S ≤ euclidNorm3 (S.Φ_end_inv (spatialProj4 (γ s)))) :
    let c_Z : ℝ := quadForm4 (S.toExterior.g (γ t₀)) (Z (γ t₀))
    let c_TZ : ℝ := bilinForm4 (S.toExterior.g (γ t₀)) (stationaryVec4 (γ t₀)) (Z (γ t₀))
    ∃ v_y : Vec3,
      (∀ i : Fin 3, HasDerivAt (fun τ => S.Φ_end_inv (spatialProj4 (γ τ)) i) (v_y i) s) ∧
      euclidNormSq3 v_y ≤ 2 * (|c_Z| + 2 * c_TZ ^ 2) := by
  intro c_Z c_TZ
  let E : Set Vec4 := S.toExterior.exteriorDomain
  have hE_open : IsOpen E := isOpen_stationaryCylinder4 S.toExterior.isOpen_Q
  have hE_sub_Ω : E ⊆ stationaryCylinder4 S.toExterior.Ω₃ :=
    fun _ hx => S.toExterior.Q_sub_Ω₃ hx
  have hgΩ := S.toExterior.vacuum.toIsSmoothLorentzianMetric4
  have hgE : IsSmoothLorentzianMetric4 S.toExterior.g E :=
    ⟨hE_open, fun μ ν => (hgΩ.smooth μ ν).mono hE_sub_Ω,
     fun x hx => hgΩ.lorentzian x (hE_sub_Ω hx)⟩
  have hT_kill_E : IsKillingField4 stationaryVec4 S.toExterior.g E :=
    ⟨fun μ => (S.toExterior.stationary_killing.smooth μ).mono hE_sub_Ω,
     fun x hx μ ν => S.toExterior.stationary_killing.killing x (hE_sub_Ω hx) μ ν⟩
  obtain ⟨hcZ_eq, hcTZ_eq, _⟩ :=
    killing_invariants_constant_along_trajectory4 hgE hZ_kill hZ_comm hT_kill_E
      ht₀ hγ_mem hγ_ode s hs
  -- Differentiate `y_end τ = S.Φ_end_inv (spatialProj4 (γ τ))` and `x_end τ` at `τ = s`.
  let q_γ : ℝ → Vec3 := fun τ => spatialProj4 (γ τ)
  let y_end : ℝ → Vec3 := fun τ => S.Φ_end_inv (q_γ τ)
  let x_end : ℝ → Vec4 := fun τ => spacetimePoint4 (γ τ 0 - S.τ_end (y_end τ)) (y_end τ)
  have hq_vec_hd : HasDerivAt q_γ (spatialProj4 (Z (γ s))) s := by
    have hsum : HasDerivAt (fun τ : ℝ => ∑ i : Fin 3, (q_γ τ i) • (Pi.single i (1 : ℝ) : Vec3))
        (∑ i : Fin 3, (Z (γ s) i.succ) • (Pi.single i (1 : ℝ) : Vec3)) s :=
      HasDerivAt.fun_sum fun i _ => (hγ_ode s hs i.succ).smul_const _
    have hf : (fun τ : ℝ => ∑ i : Fin 3, (q_γ τ i) • (Pi.single i (1 : ℝ) : Vec3)) = q_γ := by
      ext τ j; simp [Pi.single_apply]
    have hw : (∑ i : Fin 3, (Z (γ s) i.succ) • (Pi.single i (1 : ℝ) : Vec3)) =
        spatialProj4 (Z (γ s)) := by
      ext j; simp [Pi.single_apply, spatialProj4]
    rwa [hf, hw] at hsum
  have hΦinv_cd : ContDiffOn ℝ (⊤ : ℕ∞) S.Φ_end_inv S.Q_end :=
    contDiffOn_pi.mpr S.Φ_end_inv_smooth
  have hΦinv_d : DifferentiableAt ℝ S.Φ_end_inv (q_γ s) :=
    (((hΦinv_cd.contDiffAt (S.Q_end_open.mem_nhds hq_end)).of_le (by simp)).differentiableAt
      one_ne_zero)
  let v_y : Vec3 := (fderiv ℝ S.Φ_end_inv (q_γ s)) (spatialProj4 (Z (γ s)))
  have hy_vec_hd : HasDerivAt y_end v_y s :=
    hΦinv_d.hasFDerivAt.comp_hasDerivAt s hq_vec_hd
  have hy_coord_hd : ∀ i : Fin 3, HasDerivAt (fun τ => y_end τ i) (v_y i) s := fun i => by
    let clm_i : Vec3 →L[ℝ] ℝ := ContinuousLinearMap.proj i
    exact clm_i.hasFDerivAt.comp_hasDerivAt s hy_vec_hd
  have hy_in_ball : y_end s ∈ exteriorBall3 S.R_end := S.Φ_end_inv_maps hq_end
  have hτ_d : DifferentiableAt ℝ S.τ_end (y_end s) :=
    (((S.τ_end_smooth.contDiffAt ((isOpen_exteriorBall3 S.R_end).mem_nhds hy_in_ball)).of_le
      (by simp)).differentiableAt one_ne_zero)
  let v_0 : ℝ := Z (γ s) 0 - (fderiv ℝ S.τ_end (y_end s)) v_y
  let v_end : Vec4 := spacetimePoint4 v_0 v_y
  have hsp_vend : spatialProj4 v_end = v_y := spatialProj4_spacetimePoint4 v_0 v_y
  have hxend_coord_hd : ∀ μ : Fin 4, HasDerivAt (fun τ => x_end τ μ) (v_end μ) s := by
    intro μ
    refine Fin.cases ?_ ?_ μ
    · dsimp only [x_end, v_end, spacetimePoint4]
      exact (hγ_ode s hs 0).sub (hτ_d.hasFDerivAt.comp_hasDerivAt s hy_vec_hd)
    · intro i
      simpa [x_end, v_end, spacetimePoint4] using hy_coord_hd i
  have hxend_vec_hd : HasDerivAt x_end v_end s := by
    have hsum : HasDerivAt (fun τ : ℝ => ∑ μ : Fin 4, (x_end τ μ) • basisVec4 μ)
        (∑ μ : Fin 4, (v_end μ) • basisVec4 μ) s :=
      HasDerivAt.fun_sum fun μ _ => (hxend_coord_hd μ).smul_const (basisVec4 μ)
    have hf : (fun τ : ℝ => ∑ μ : Fin 4, (x_end τ μ) • basisVec4 μ) = x_end := by
      ext τ ν; simp [Finset.sum_apply, basisVec4_apply]
    have hw : (∑ μ : Fin 4, (v_end μ) • basisVec4 μ) = v_end := by
      ext ν; simp [Finset.sum_apply, basisVec4_apply]
    rwa [hf, hw] at hsum
  -- `stationaryEndMap4 S.τ_end S.Φ_end` maps `x_end τ` to `γ τ` near `s`.
  let Ψ_end : Vec4 → Vec4 := stationaryEndMap4 S.τ_end S.Φ_end
  have hΨ_cd : ContDiffOn ℝ (⊤ : ℕ∞) Ψ_end (stationaryCylinder4 (exteriorBall3 S.R_end)) := by
    rw [contDiffOn_pi]
    intro μ
    refine Fin.cases ?_ ?_ μ
    · have h0 : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec4 => z 0)
          (stationaryCylinder4 (exteriorBall3 S.R_end)) := (coordCLM4 0).contDiff.contDiffOn
      have hτ : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec4 => S.τ_end (spatialProj4 z))
          (stationaryCylinder4 (exteriorBall3 S.R_end)) :=
        S.τ_end_smooth.comp contDiff_spatialProj4.contDiffOn fun _ hz => hz
      exact (h0.add hτ).congr fun _ _ => rfl
    · intro i
      exact ((S.Φ_end_smooth i).comp contDiff_spatialProj4.contDiffOn fun _ hz => hz).congr
        fun _ _ => rfl
  have hxend_mem : x_end s ∈ stationaryCylinder4 (exteriorBall3 S.R_end) := by
    change spatialProj4 (x_end s) ∈ exteriorBall3 S.R_end
    rw [spatialProj4_spacetimePoint4]; exact hy_in_ball
  have hΨ_d : DifferentiableAt ℝ Ψ_end (x_end s) :=
    (((hΨ_cd.contDiffAt
      ((isOpen_stationaryCylinder4 (isOpen_exteriorBall3 S.R_end)).mem_nhds hxend_mem)).of_le
        (by simp)).differentiableAt one_ne_zero)
  have hev_Ψγ : (fun τ => Ψ_end (x_end τ)) =ᶠ[nhds s] γ := by
    have hq_cont : ContinuousAt q_γ s := hq_vec_hd.continuousAt
    filter_upwards [hq_cont.preimage_mem_nhds (S.Q_end_open.mem_nhds hq_end)] with τ hτ_end
    dsimp only [Ψ_end, stationaryEndMap4, x_end, y_end]
    rw [spatialProj4_spacetimePoint4, S.Φ_end_right_inv _ hτ_end]
    dsimp only [q_γ]
    ext μ; refine Fin.cases ?_ ?_ μ <;> simp [spacetimePoint4, spatialProj4]
  have hΨ_xend : Ψ_end (x_end s) = γ s := hev_Ψγ.self_of_nhds
  -- Pushforward `jacobianMat4 Ψ_end (x_end s) *ᵥ v_end = Z (γ s)` and `*ᵥ basisVec4 0 = stationaryVec4 (γ s)`.
  have hJ_vend : (fun k : Fin 4 =>
      ∑ a : Fin 4, jacobianMat4 Ψ_end (x_end s) k a * v_end a) = Z (γ s) := by
    ext k
    have hd_comp : HasDerivAt (fun τ => Ψ_end (x_end τ) k)
        (((coordCLM4 k).comp (fderiv ℝ Ψ_end (x_end s))) v_end) s :=
      ((coordCLM4 k).hasFDerivAt.comp (x_end s) hΨ_d.hasFDerivAt).comp_hasDerivAt s hxend_vec_hd
    have hd_γ : HasDerivAt (fun τ => Ψ_end (x_end τ) k) (Z (γ s) k) s :=
      (hγ_ode s hs k).congr_of_eventuallyEq (hev_Ψγ.mono fun τ hτ => congr_fun hτ k)
    have heq := hd_comp.unique hd_γ
    rw [← heq]
    dsimp only [ContinuousLinearMap.comp_apply, coordCLM4_apply]
    have hlin : fderiv ℝ Ψ_end (x_end s) v_end =
        ∑ a : Fin 4, (v_end a) • fderiv ℝ Ψ_end (x_end s) (basisVec4 a) := by
      conv_lhs => rw [vec4_eq_sum_basisVec4 v_end]
      simp [map_sum, map_smul]
    rw [hlin]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [jacobianMat4_eq_fderiv_apply hΨ_d k a, mul_comm]
  have hJ_e0 : (fun k : Fin 4 =>
      ∑ a : Fin 4, jacobianMat4 Ψ_end (x_end s) k a * basisVec4 0 a) = stationaryVec4 (γ s) := by
    have hray_hd : HasDerivAt (fun t : ℝ => x_end s + t • basisVec4 0) (basisVec4 0) 0 :=
      hasDerivAt_shift_basisVec4 (x_end s) 0 0
    have hx0_ray : x_end s + (0 : ℝ) • basisVec4 0 = x_end s := by simp
    have hsp_ray : ∀ t : ℝ, spatialProj4 (x_end s + t • basisVec4 0) = spatialProj4 (x_end s) := by
      intro t; ext i; simp [spatialProj4, basisVec4_apply]
    have hd_lhs : ∀ k : Fin 4,
        HasDerivAt (fun t : ℝ => Ψ_end (x_end s + t • basisVec4 0) k)
          (fderiv ℝ Ψ_end (x_end s) (basisVec4 0) k) 0 := by
      intro k
      have h1 : HasFDerivAt (fun z => Ψ_end z k)
          ((coordCLM4 k).comp (fderiv ℝ Ψ_end (x_end s))) (x_end s + (0 : ℝ) • basisVec4 0) := by
        rw [hx0_ray]
        exact (coordCLM4 k).hasFDerivAt.comp (x_end s) hΨ_d.hasFDerivAt
      simpa [Function.comp_def] using h1.comp_hasDerivAt 0 hray_hd
    ext k
    simp only [basisVec4_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, stationaryVec4]
    rw [jacobianMat4_eq_fderiv_apply hΨ_d k 0]
    refine Fin.cases ?_ ?_ k
    · have hfn : (fun t : ℝ => Ψ_end (x_end s + t • basisVec4 0) 0) =
          fun t : ℝ => (x_end s 0 + S.τ_end (spatialProj4 (x_end s))) + t := by
        ext t
        dsimp only [Ψ_end, stationaryEndMap4, spacetimePoint4]
        rw [hsp_ray t]
        simp [basisVec4_apply]
        ring
      have hd_rhs : HasDerivAt (fun t : ℝ => Ψ_end (x_end s + t • basisVec4 0) 0) 1 0 := by
        rw [hfn]
        simpa using (hasDerivAt_id (0 : ℝ)).const_add (x_end s 0 + S.τ_end (spatialProj4 (x_end s)))
      simpa using (hd_lhs 0).unique hd_rhs
    · intro i
      have hfn : (fun t : ℝ => Ψ_end (x_end s + t • basisVec4 0) i.succ) =
          fun _ : ℝ => S.Φ_end (spatialProj4 (x_end s)) i := by
        ext t
        dsimp only [Ψ_end, stationaryEndMap4, spacetimePoint4]
        rw [hsp_ray t]
        rfl
      have hd_rhs : HasDerivAt (fun t : ℝ => Ψ_end (x_end s + t • basisVec4 0) i.succ) 0 0 := by
        rw [hfn]; exact hasDerivAt_const 0 _
      simpa [Fin.succ_ne_zero] using (hd_lhs i.succ).unique hd_rhs
  -- Apply `asymptotic_end_schur_coercive4` at `x_end s`.
  have hr_xend : asymptoticSchurRadius S ≤ euclidNorm3 (spatialProj4 (x_end s)) := by
    rwa [spatialProj4_spacetimePoint4]
  obtain ⟨h00_le, hcoerc⟩ := asymptotic_end_schur_coercive4 S hr_xend
  let g_end : Sym2Field4 := pullbackSym2_4 Ψ_end S.toExterior.g
  have hquad_eq : quadForm4 (g_end (x_end s)) v_end = c_Z := by
    dsimp only [g_end]
    rw [quadForm4_pullbackSym2_4, hΨ_xend, hJ_vend, hcZ_eq]
  have hbilin_eq : bilinForm4 (g_end (x_end s)) (basisVec4 0) v_end = c_TZ := by
    dsimp only [g_end]
    rw [bilinForm4_pullbackSym2_4, hΨ_xend, hJ_e0, hJ_vend, hcTZ_eq]
  have h00_neg : g_end (x_end s) 0 0 < 0 := by linarith
  have h00_abs : (1 / 2 : ℝ) ≤ |g_end (x_end s) 0 0| := by
    rw [abs_of_neg h00_neg]; linarith
  have hcoerc_v := hcoerc v_end
  rw [hsp_vend] at hcoerc_v
  change (1 / 2 : ℝ) * euclidNormSq3 v_y ≤
    quadForm4 (g_end (x_end s)) v_end -
      (bilinForm4 (g_end (x_end s)) (basisVec4 0) v_end) ^ 2 / (g_end (x_end s) 0 0) at hcoerc_v
  rw [hquad_eq, hbilin_eq] at hcoerc_v
  have hdiv_bound : -(c_TZ ^ 2 / g_end (x_end s) 0 0) ≤ 2 * c_TZ ^ 2 := by
    let g00 : ℝ := g_end (x_end s) 0 0
    have h00_neg' : g00 < 0 := h00_neg
    have h00_abs' : (1 / 2 : ℝ) ≤ |g00| := h00_abs
    have h1 : -(c_TZ ^ 2 / g00) = c_TZ ^ 2 / |g00| := by
      rw [abs_of_neg h00_neg', div_neg]
    have h2 : c_TZ ^ 2 / |g00| ≤ c_TZ ^ 2 / (1 / 2 : ℝ) :=
      div_le_div_of_nonneg_left (sq_nonneg c_TZ) (by norm_num) h00_abs'
    change -(c_TZ ^ 2 / g00) ≤ 2 * c_TZ ^ 2
    linarith
  have hcZ_le : c_Z ≤ |c_Z| := le_abs_self c_Z
  exact ⟨v_y, hy_coord_hd, by linarith⟩

/-! ### 3. Inner collar trapping and outer asymptotic speed trapping in compact shells -/

/-- Reverse-direction mean-value displacement bound on `[s₀, s₁]` for a `Vec3` curve with
squared speed `≤ V_max ^ 2`: `euclidNorm3 (y s₀) ≤ euclidNorm3 (y s₁) + V_max * (s₁ - s₀)`. -/
lemma euclidNorm3_left_le_add_mul_of_sq_speed_le3
    {y v : ℝ → Vec3} {s₀ s₁ V_max : ℝ} (hs : s₀ ≤ s₁) (hV : 0 ≤ V_max)
    (hy_hd : ∀ s ∈ Icc s₀ s₁, ∀ i : Fin 3, HasDerivAt (fun τ => y τ i) (v s i) s)
    (hv_le : ∀ s ∈ Icc s₀ s₁, euclidNormSq3 (v s) ≤ V_max ^ 2) :
    euclidNorm3 (y s₀) ≤ euclidNorm3 (y s₁) + V_max * (s₁ - s₀) := by
  let y_rev : ℝ → Vec3 := fun τ => y (s₀ + s₁ - τ)
  let v_rev : ℝ → Vec3 := fun τ i => -v (s₀ + s₁ - τ) i
  have hrev_mem : ∀ τ ∈ Icc s₀ s₁, s₀ + s₁ - τ ∈ Icc s₀ s₁ := fun τ hτ =>
    ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  have hrev_hd : ∀ τ ∈ Icc s₀ s₁, ∀ i : Fin 3,
      HasDerivAt (fun u => y_rev u i) (v_rev τ i) τ := by
    intro τ hτ i
    have hlin : HasDerivAt (fun u : ℝ => s₀ + s₁ - u) (-1) τ := by
      simpa [sub_eq_add_neg] using (hasDerivAt_id τ).neg.const_add (s₀ + s₁)
    have hcomp := (hy_hd (s₀ + s₁ - τ) (hrev_mem τ hτ) i).comp τ hlin
    simpa [y_rev, v_rev, Function.comp_def] using hcomp
  have hrev_le : ∀ τ ∈ Icc s₀ s₁, euclidNormSq3 (v_rev τ) ≤ V_max ^ 2 := by
    intro τ hτ
    have hneg : euclidNormSq3 (v_rev τ) = euclidNormSq3 (v (s₀ + s₁ - τ)) := by
      unfold euclidNormSq3; dsimp [v_rev]; simp
    rw [hneg]
    exact hv_le _ (hrev_mem τ hτ)
  have h := euclidNorm3_le_add_mul_of_sq_speed_le3 hs hV hrev_hd hrev_le
  have h0 : y_rev s₀ = y s₁ := by dsimp [y_rev]; ring_nf
  have h1 : y_rev s₁ = y s₀ := by dsimp [y_rev]; ring_nf
  rwa [h0, h1] at h

/-- Last-crossing lemma on `[a, b]`: if `f` is continuous on `[a, b]`, `a ≤ b`, `B ≤ f a`, and
`f b < B`, there exists `s₀ ∈ [a, b]` with `s₀ < b`, `f s₀ = B`, and `∀ τ ∈ Ioc s₀ b, f τ < B`. -/
private lemma exists_last_ge_on_Icc
    {f : ℝ → ℝ} {a b B : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (ha : B ≤ f a) (hb : f b < B) :
    ∃ s₀ ∈ Icc a b, s₀ < b ∧ f s₀ = B ∧ ∀ τ ∈ Ioc s₀ b, f τ < B := by
  let A : Set ℝ := Icc a b ∩ f ⁻¹' Ici B
  have hA_closed : IsClosed A := hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have ha_mem : a ∈ A := ⟨⟨le_rfl, hab⟩, ha⟩
  have hA_bdd : BddAbove A := ⟨b, fun _ hx => hx.1.2⟩
  let s₀ : ℝ := sSup A
  have hs₀_mem : s₀ ∈ A := hA_closed.csSup_mem ⟨a, ha_mem⟩ hA_bdd
  have hs₀_Icc : s₀ ∈ Icc a b := hs₀_mem.1
  have hs₀_ge : B ≤ f s₀ := hs₀_mem.2
  have hs₀_ne_b : s₀ ≠ b := fun heq => by
    rw [heq] at hs₀_ge; linarith
  have hs₀_lt_b : s₀ < b := lt_of_le_of_ne hs₀_Icc.2 hs₀_ne_b
  have hlt_right : ∀ τ ∈ Ioc s₀ b, f τ < B := by
    intro τ hτ
    by_contra hnot_lt
    have hge : B ≤ f τ := not_lt.mp hnot_lt
    have hτ_mem : τ ∈ A := ⟨⟨le_trans hs₀_Icc.1 (le_of_lt hτ.1), hτ.2⟩, hge⟩
    have hτ_le : τ ≤ s₀ := le_csSup hA_bdd hτ_mem
    linarith [hτ.1]
  have hs₀_le : f s₀ ≤ B := by
    let seq : ℕ → ℝ := fun n => s₀ + (b - s₀) / ((n : ℝ) + 2)
    have hseq_mem : ∀ n : ℕ, seq n ∈ Ioc s₀ b := by
      intro n
      have hpos : 0 < b - s₀ := sub_pos.mpr hs₀_lt_b
      have hden : (1 : ℝ) < (n : ℝ) + 2 := by
        have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        linarith
      have hdiv_pos : 0 < (b - s₀) / ((n : ℝ) + 2) := div_pos hpos (by linarith)
      have hdiv_le : (b - s₀) / ((n : ℝ) + 2) ≤ b - s₀ :=
        div_le_self (le_of_lt hpos) (le_of_lt hden)
      exact ⟨by dsimp [seq]; linarith, by dsimp [seq]; linarith⟩
    have hseq_Icc : ∀ n : ℕ, seq n ∈ Icc a b := fun n =>
      ⟨le_trans hs₀_Icc.1 (le_of_lt (hseq_mem n).1), (hseq_mem n).2⟩
    have hseq_tend : Tendsto seq atTop (nhds s₀) := by
      have h0 : Tendsto (fun n : ℕ => (b - s₀) / ((n : ℝ) + 2)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop)
      simpa [seq] using tendsto_const_nhds.add h0
    have hseq_nhdsW : Tendsto seq atTop (nhdsWithin s₀ (Icc a b)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hseq_tend, Eventually.of_forall hseq_Icc⟩
    have hf_tend : Tendsto (f ∘ seq) atTop (nhds (f s₀)) :=
      (hf s₀ hs₀_Icc).tendsto.comp hseq_nhdsW
    exact le_of_tendsto hf_tend (Eventually.of_forall fun n =>
      le_of_lt (hlt_right (seq n) (hseq_mem n)))
  exact ⟨s₀, hs₀_Icc, hs₀_lt_b, le_antisymm hs₀_le hs₀_ge, hlt_right⟩

/-- First-crossing lemma on `[a, b]`: if `f` is continuous on `[a, b]`, `a ≤ b`, `f a < B`, and
`B ≤ f b`, there exists `s₀ ∈ [a, b]` with `a < s₀`, `f s₀ = B`, and `∀ τ ∈ Ico a s₀, f τ < B`. -/
private lemma exists_first_ge_on_Icc
    {f : ℝ → ℝ} {a b B : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (ha : f a < B) (hb : B ≤ f b) :
    ∃ s₀ ∈ Icc a b, a < s₀ ∧ f s₀ = B ∧ ∀ τ ∈ Ico a s₀, f τ < B := by
  let g : ℝ → ℝ := fun u => f (a + b - u)
  have hmap : MapsTo (fun u : ℝ => a + b - u) (Icc a b) (Icc a b) := fun u hu =>
    ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hg : ContinuousOn g (Icc a b) :=
    hf.comp ((continuous_const.sub continuous_id).continuousOn) hmap
  have hga : B ≤ g a := by dsimp [g]; ring_nf; exact hb
  have hgb : g b < B := by dsimp [g]; ring_nf; exact ha
  obtain ⟨u₀, hu₀_Icc, hu₀_lt, hgu₀, hlt⟩ := exists_last_ge_on_Icc hab hg hga hgb
  let s₀ : ℝ := a + b - u₀
  refine ⟨s₀, hmap hu₀_Icc, by dsimp [s₀]; linarith, by simpa [g, s₀] using hgu₀, ?_⟩
  intro τ hτ
  have hu_mem : a + b - τ ∈ Ioc u₀ b :=
    ⟨by dsimp [s₀] at hτ; linarith [hτ.2], by linarith [hτ.1]⟩
  have h := hlt (a + b - τ) hu_mem
  dsimp [g] at h
  have : a + b - (a + b - τ) = τ := by ring
  rwa [this] at h

/-- Last-crossing upward lemma on `[a, b]`: if `f` is continuous on `[a, b]`, `a ≤ b`, `f a ≤ B`,
and `B < f b`, there exists `s₀ ∈ [a, b]` with `s₀ < b`, `f s₀ = B`, and `∀ τ ∈ Ioc s₀ b, B < f τ`. -/
private lemma exists_last_le_on_Icc
    {f : ℝ → ℝ} {a b B : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (ha : f a ≤ B) (hb : B < f b) :
    ∃ s₀ ∈ Icc a b, s₀ < b ∧ f s₀ = B ∧ ∀ τ ∈ Ioc s₀ b, B < f τ := by
  obtain ⟨s₀, hs₀, hlt, heq, hgt⟩ :=
    exists_last_ge_on_Icc (f := fun u => -f u) (B := -B) hab hf.neg
      (neg_le_neg ha) (neg_lt_neg hb)
  exact ⟨s₀, hs₀, hlt, neg_inj.mp heq, fun τ hτ => neg_lt_neg_iff.mp (hgt τ hτ)⟩

/-- First-crossing upward lemma on `[a, b]`: if `f` is continuous on `[a, b]`, `a ≤ b`, `B < f a`,
and `f b ≤ B`, there exists `s₀ ∈ [a, b]` with `a < s₀`, `f s₀ = B`, and `∀ τ ∈ Ico a s₀, B < f τ`. -/
private lemma exists_first_le_on_Icc
    {f : ℝ → ℝ} {a b B : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (ha : B < f a) (hb : f b ≤ B) :
    ∃ s₀ ∈ Icc a b, a < s₀ ∧ f s₀ = B ∧ ∀ τ ∈ Ico a s₀, B < f τ := by
  obtain ⟨s₀, hs₀, hgt, heq, hlt⟩ :=
    exists_first_ge_on_Icc (f := fun u => -f u) (B := -B) hab hf.neg
      (neg_lt_neg ha) (neg_le_neg hb)
  exact ⟨s₀, hs₀, hgt, neg_inj.mp heq, fun τ hτ => neg_lt_neg_iff.mp (hlt τ hτ)⟩

/-- Closed spherical shell `{u ∈ ℝ³ | r₁² ≤ ‖u‖² ≤ r₂²}`. -/
abbrev closedShell3 (r₁ r₂ : ℝ) : Set Vec3 :=
  {u : Vec3 | r₁ ^ 2 ≤ euclidNormSq3 u ∧ euclidNormSq3 u ≤ r₂ ^ 2}

/-- Inner radius `1 + 1 / (N + 2)` of the `N`-th compact exhaustion shell of `Q`. -/
def innerShellRadius (N : ℕ) : ℝ :=
  1 + 1 / ((N : ℝ) + 2)

/-- Outer radius `N + 2` of the `N`-th compact exhaustion shell of `Q`. -/
def outerShellRadius (N : ℕ) : ℝ :=
  (N : ℝ) + 2

lemma innerShellRadius_gt_one (N : ℕ) : 1 < innerShellRadius N := by
  unfold innerShellRadius
  have hpos : (0 : ℝ) < 1 / ((N : ℝ) + 2) := by positivity
  linarith

lemma outerShellRadius_ge_two (N : ℕ) : (2 : ℝ) ≤ outerShellRadius N := by
  unfold outerShellRadius
  have : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  linarith

lemma innerShellRadius_lt_outerShellRadius (N : ℕ) :
    innerShellRadius N < outerShellRadius N := by
  unfold innerShellRadius outerShellRadius
  have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have h1 : 1 / ((N : ℝ) + 2) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  linarith

/-- The `N`-th compact exhaustion shell `Ψ₃(closedShell3 (1 + 1/(N+2)) (N+2)) ⊆ S.Q`. -/
def exhaustShell3 (S : RotatingDegenerateVacuumExterior4) (N : ℕ) : Set Vec3 :=
  S.Ψ₃ '' closedShell3 (innerShellRadius N) (outerShellRadius N)

lemma closedShell3_sub_exteriorBall3_one {r₁ r₂ : ℝ} (hr₁ : 1 < r₁) :
    closedShell3 r₁ r₂ ⊆ exteriorBall3 1 := by
  intro u hu
  change (1 : ℝ) ^ 2 < euclidNormSq3 u
  have h1 : 1 < r₁ ^ 2 := by nlinarith
  linarith [hu.1]

lemma isCompact_exhaustShell3 (S : RotatingDegenerateVacuumExterior4) (N : ℕ) :
    IsCompact (exhaustShell3 S N) := by
  have hsub : closedShell3 (innerShellRadius N) (outerShellRadius N) ⊆ exteriorBall3 S.r_in :=
    (closedShell3_sub_exteriorBall3_one (innerShellRadius_gt_one N)).trans
      S.exteriorBall3_one_sub_r_in
  exact (isCompact_closedShell3 (innerShellRadius N) (outerShellRadius N)).image_of_continuousOn
    (S.continuousOn_Ψ₃.mono hsub)

lemma exhaustShell3_sub_Q (S : RotatingDegenerateVacuumExterior4) (N : ℕ) :
    exhaustShell3 S N ⊆ S.Q := by
  rw [S.Q_eq_image]
  exact Set.image_mono
    (closedShell3_sub_exteriorBall3_one (r₂ := outerShellRadius N) (innerShellRadius_gt_one N))

lemma exhaustShell3_mono (S : RotatingDegenerateVacuumExterior4) {N₁ N₂ : ℕ} (h : N₁ ≤ N₂) :
    exhaustShell3 S N₁ ⊆ exhaustShell3 S N₂ := by
  apply Set.image_mono
  intro u hu
  have hN : (N₁ : ℝ) ≤ (N₂ : ℝ) := Nat.cast_le.mpr h
  have h1 : innerShellRadius N₂ ≤ innerShellRadius N₁ := by
    unfold innerShellRadius
    have : 1 / ((N₂ : ℝ) + 2) ≤ 1 / ((N₁ : ℝ) + 2) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith
  have h2 : outerShellRadius N₁ ≤ outerShellRadius N₂ := by
    unfold outerShellRadius; linarith
  have hin2 : 1 < innerShellRadius N₂ := innerShellRadius_gt_one N₂
  have hout1 : 2 ≤ outerShellRadius N₁ := outerShellRadius_ge_two N₁
  exact ⟨le_trans (by nlinarith) hu.1, le_trans hu.2 (by nlinarith)⟩

/-- Every compact subset `K ⊆ S.Q` is contained in some compact shell `exhaustShell3 S N`. -/
lemma exists_exhaustShell3_superset_of_compact
    (S : RotatingDegenerateVacuumExterior4) {K : Set Vec3}
    (hK_cpt : IsCompact K) (hK_sub : K ⊆ S.Q) :
    ∃ N : ℕ, K ⊆ exhaustShell3 S N := by
  by_cases hK_ne : K.Nonempty
  · let r_fn : Vec3 → ℝ := fun q => euclidNorm3 (S.Ψ₃_inv q)
    have hr_cont : ContinuousOn r_fn S.Q :=
      (Real.continuous_sqrt.comp continuous_euclidNormSq3).comp_continuousOn
        (S.continuousOn_Ψ₃_inv.mono S.Q_sub_Ω₃)
    obtain ⟨q_min, hq_min, hmin⟩ := hK_cpt.exists_isMinOn hK_ne (hr_cont.mono hK_sub)
    obtain ⟨q_max, hq_max, hmax⟩ := hK_cpt.exists_isMaxOn hK_ne (hr_cont.mono hK_sub)
    have hq_min_Q : q_min ∈ S.Q := hK_sub hq_min
    have hr_min_gt : 1 < r_fn q_min := by
      have hQ : S.Ψ₃_inv q_min ∈ exteriorBall3 1 := by
        rw [S.Q_eq_image] at hq_min_Q
        obtain ⟨u, hu, rfl⟩ := hq_min_Q
        rwa [S.Ψ₃_left_inv u (S.exteriorBall3_one_sub_r_in hu)]
      change 1 < Real.sqrt (euclidNormSq3 (S.Ψ₃_inv q_min))
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one (by simpa [exteriorBall3] using hQ)
    obtain ⟨N, hN⟩ := exists_nat_gt (max (1 / (r_fn q_min - 1)) (r_fn q_max))
    have hN_min : 1 / (r_fn q_min - 1) < (N : ℝ) + 2 :=
      lt_trans (le_max_left _ _ |>.trans_lt hN) (by linarith)
    have hN_max : r_fn q_max < (N : ℝ) + 2 :=
      lt_trans (le_max_right _ _ |>.trans_lt hN) (by linarith)
    have hin_lt : innerShellRadius N < r_fn q_min := by
      unfold innerShellRadius
      have hpos1 : 0 < r_fn q_min - 1 := by linarith
      have hpos2 : (0 : ℝ) < (N : ℝ) + 2 := by positivity
      have hdiv : 1 / ((N : ℝ) + 2) < r_fn q_min - 1 := by
        rw [div_lt_iff₀ hpos2]
        rw [div_lt_iff₀ hpos1] at hN_min
        linarith
      linarith
    refine ⟨N, fun q hq => ?_⟩
    have hq_Q : q ∈ S.Q := hK_sub hq
    refine ⟨S.Ψ₃_inv q, ?_, S.Ψ₃_right_inv q (S.Q_sub_Ω₃ hq_Q)⟩
    have hle1 : innerShellRadius N ≤ r_fn q := le_trans (le_of_lt hin_lt) (hmin hq)
    have hle2 : r_fn q ≤ outerShellRadius N :=
      le_trans (hmax hq) (le_of_lt (by simpa [outerShellRadius] using hN_max))
    have hin_pos : 0 < innerShellRadius N := lt_trans zero_lt_one (innerShellRadius_gt_one N)
    have hsq : (r_fn q) ^ 2 = euclidNormSq3 (S.Ψ₃_inv q) := sq_euclidNorm3 _
    exact ⟨by nlinarith, by nlinarith⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hK_ne
    exact ⟨0, by rw [hK_ne]; exact Set.empty_subset _⟩

/-- Every `u ∈ exteriorBall3 1` maps into `S.Q` with `S.Ψ₃_inv (S.Ψ₃ u) = u`. -/
private lemma mem_Q_and_Ψ₃_left_inv_of_gt_one
    (S : RotatingDegenerateVacuumExterior4) {u : Vec3} (hu : 1 < euclidNormSq3 u) :
    S.Ψ₃ u ∈ S.Q ∧ S.Ψ₃_inv (S.Ψ₃ u) = u := by
  have hu_ext : u ∈ exteriorBall3 1 := by simpa [exteriorBall3] using hu
  exact ⟨by rw [S.Q_eq_image]; exact ⟨u, hu_ext, rfl⟩,
    S.Ψ₃_left_inv u (S.exteriorBall3_one_sub_r_in hu_ext)⟩

/-- Every `q ∈ S.Q` satisfies `1 < euclidNorm3 (S.Ψ₃_inv q)` and `S.Ψ₃ (S.Ψ₃_inv q) = q`. -/
private lemma euclidNorm3_Ψ₃_inv_gt_one_of_mem_Q
    (S : RotatingDegenerateVacuumExterior4) {q : Vec3} (hq : q ∈ S.Q) :
    1 < euclidNorm3 (S.Ψ₃_inv q) ∧ S.Ψ₃ (S.Ψ₃_inv q) = q := by
  refine ⟨?_, S.Ψ₃_right_inv q (S.Q_sub_Ω₃ hq)⟩
  rw [S.Q_eq_image] at hq
  obtain ⟨u, hu, rfl⟩ := hq
  rw [S.Ψ₃_left_inv u (S.exteriorBall3_one_sub_r_in hu)]
  change 1 < Real.sqrt (euclidNormSq3 u)
  rw [← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt zero_le_one (by simpa [exteriorBall3] using hu)

/-- **Uniform Compact Shell Trapping for Outer Killing Trajectories**:
given any compact initial spatial set `K_init ⊆ S.toExterior.Q` and any time horizon `T_max > 0`,
there exists a shell index `N_trap : ℕ` containing `K_init` such that every integral curve `γ`
of `Z` in `S.toExterior.exteriorDomain` on `[a, b] ⊆ [-T_max, T_max]` (`0 ∈ [a, b]`) with
`spatialProj4 (γ 0) ∈ K_init` satisfies `spatialProj4 (γ s) ∈ exhaustShell3 S.toExterior N_trap`
for all `s ∈ [a, b]`. -/
lemma killing_trajectory_trapped_in_shell4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (G : GlobalErgoregionKillingExtension4 S.toExterior)
    {Z : VecField4}
    (hZ_kill : IsKillingField4 Z S.toExterior.g S.toExterior.exteriorDomain)
    (hZ_comm : ∀ x ∈ S.toExterior.exteriorDomain, lieBracket4 stationaryVec4 Z x = 0)
    (hZ_agree : ∀ x ∈ stationaryCylinder4 G.W_ext, Z x = G.Z x)
    {K_init : Set Vec3} (hK_cpt : IsCompact K_init) (hK_sub : K_init ⊆ S.toExterior.Q)
    {T_max : ℝ} (hT_max : 0 < T_max) :
    ∃ N_trap : ℕ,
      K_init ⊆ exhaustShell3 S.toExterior N_trap ∧
      ∀ (γ : ℝ → Vec4) (a b : ℝ),
        -T_max ≤ a → a ≤ 0 → 0 ≤ b → b ≤ T_max →
        spatialProj4 (γ 0) ∈ K_init →
        (∀ s ∈ Icc a b, γ s ∈ S.toExterior.exteriorDomain) →
        (∀ s ∈ Icc a b, ∀ μ : Fin 4, HasDerivAt (fun τ => γ τ μ) (Z (γ s) μ) s) →
        ∀ s ∈ Icc a b, spatialProj4 (γ s) ∈ exhaustShell3 S.toExterior N_trap := by
  let S₀ := S.toExterior
  let r_Ψ : Vec3 → ℝ := fun q => euclidNorm3 (S₀.Ψ₃_inv q)
  have hr_Ψ_cont_Q : ContinuousOn r_Ψ S₀.Q :=
    (Real.continuous_sqrt.comp continuous_euclidNormSq3).comp_continuousOn
      (S₀.continuousOn_Ψ₃_inv.mono S₀.Q_sub_Ω₃)
  -- Step 1: Inner collar barrier radius `r_bar ∈ (1, R_init)` and `G.Φ`-orbit floor `r_floor > 1`.
  obtain ⟨R_init, hR_init_gt1, _, hR_init_sub⟩ :=
    exists_inner_annulus_sub_collar4 S₀ G.W_col'_open G.horizon_sub_W_col'
  obtain ⟨r_init_min, hr_init_gt1, hr_init_le⟩ :
      ∃ r_init_min : ℝ, 1 < r_init_min ∧ ∀ q ∈ K_init, r_init_min ≤ r_Ψ q := by
    by_cases hne : K_init.Nonempty
    · obtain ⟨q_m, hq_m, hmin⟩ := hK_cpt.exists_isMinOn hne (hr_Ψ_cont_Q.mono hK_sub)
      exact ⟨r_Ψ q_m, (euclidNorm3_Ψ₃_inv_gt_one_of_mem_Q S₀ (hK_sub hq_m)).1, fun _ hq => hmin hq⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨3 / 2, by norm_num, fun _ hq => by rw [hne] at hq; exact hq.elim⟩
  let r_bar : ℝ := min ((1 + R_init) / 2) ((1 + r_init_min) / 2)
  have hr_bar_gt1 : 1 < r_bar := lt_min (by linarith) (by linarith)
  have hr_bar_lt_R : r_bar < R_init :=
    lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hr_bar_lt_init : r_bar < r_init_min :=
    lt_of_le_of_lt (min_le_right _ _) (by linarith)
  let S_bar : Set Vec3 := S₀.Ψ₃ '' closedShell3 r_bar r_bar
  have hS_bar_cpt : IsCompact S_bar :=
    (isCompact_closedShell3 r_bar r_bar).image_of_continuousOn
      (S₀.continuousOn_Ψ₃.mono
        ((closedShell3_sub_exteriorBall3_one hr_bar_gt1).trans S₀.exteriorBall3_one_sub_r_in))
  have hS_bar_ne : S_bar.Nonempty := by
    let u₀ : Vec3 := ![r_bar, 0, 0]
    have hu₀ : u₀ ∈ closedShell3 r_bar r_bar := by
      have hsq : euclidNormSq3 u₀ = r_bar ^ 2 := by
        unfold euclidNormSq3; simp [u₀, Fin.sum_univ_three]
      exact ⟨by rw [hsq], by rw [hsq]⟩
    exact ⟨S₀.Ψ₃ u₀, u₀, hu₀, rfl⟩
  have hS_bar_W : S_bar ⊆ G.W_ext := by
    rintro _ ⟨u, hu, rfl⟩
    have hsq : euclidNormSq3 u = r_bar ^ 2 := le_antisymm hu.2 hu.1
    have h1 : 1 < euclidNormSq3 u := by rw [hsq]; nlinarith
    have h2 : euclidNormSq3 u < R_init ^ 2 := by rw [hsq]; nlinarith
    exact G.collar_sub_ext (hR_init_sub u h1 h2)
  let F_orb : ℝ × Vec3 → Vec3 := fun p => spatialProj4 (G.Φ p.1 (spacetimePoint4 0 p.2))
  let D_orb : Set (ℝ × Vec3) := Icc (-T_max) T_max ×ˢ S_bar
  have hD_orb_cpt : IsCompact D_orb := isCompact_Icc.prod hS_bar_cpt
  have hIcc_ne : (Icc (-T_max) T_max).Nonempty := ⟨0, by linarith, by linarith⟩
  have hF_orb_cont : ContinuousOn F_orb (Set.univ ×ˢ G.W_ext) := by
    have hΦ_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => G.Φ p.1 p.2)
        (Set.univ ×ˢ stationaryCylinder4 G.W_ext) :=
      contDiffOn_pi.mpr G.periodic_flow.flow_smooth
    have hin_cont : Continuous (fun p : ℝ × Vec3 => (p.1, spacetimePoint4 0 p.2)) :=
      continuous_fst.prodMk
        (contDiff_spacetimePoint4.continuous.comp (continuous_const.prodMk continuous_snd))
    have hin_maps : MapsTo (fun p : ℝ × Vec3 => (p.1, spacetimePoint4 0 p.2))
        (Set.univ ×ˢ G.W_ext) (Set.univ ×ˢ stationaryCylinder4 G.W_ext) :=
      fun p hp => ⟨trivial, (mem_stationaryCylinder4_spacetimePoint4 G.W_ext 0 p.2).mpr hp.2⟩
    exact contDiff_spatialProj4.continuous.comp_continuousOn
      (hΦ_cd.continuousOn.comp hin_cont.continuousOn hin_maps)
  let K_orb : Set Vec3 := F_orb '' D_orb
  have hD_sub : D_orb ⊆ Set.univ ×ˢ G.W_ext :=
    fun p hp => ⟨trivial, hS_bar_W hp.2⟩
  have hK_orb_cpt : IsCompact K_orb :=
    hD_orb_cpt.image_of_continuousOn (hF_orb_cont.mono hD_sub)
  have hK_orb_ne : K_orb.Nonempty := (hIcc_ne.prod hS_bar_ne).image F_orb
  have hK_orb_sub_Q : K_orb ⊆ S₀.Q := by
    rintro _ ⟨p, hp, rfl⟩
    have hxW : spacetimePoint4 0 p.2 ∈ stationaryCylinder4 G.W_ext :=
      (mem_stationaryCylinder4_spacetimePoint4 G.W_ext 0 p.2).mpr (hS_bar_W hp.2)
    exact G.W_ext_sub_Q (G.periodic_flow.flow_maps p.1 _ hxW)
  obtain ⟨q_orb_m, hq_orb_m, horb_min⟩ :=
    hK_orb_cpt.exists_isMinOn hK_orb_ne (hr_Ψ_cont_Q.mono hK_orb_sub_Q)
  have hr_orb_gt1 : 1 < r_Ψ q_orb_m :=
    (euclidNorm3_Ψ₃_inv_gt_one_of_mem_Q S₀ (hK_orb_sub_Q hq_orb_m)).1
  let r_floor : ℝ := (1 + min r_bar (r_Ψ q_orb_m)) / 2
  have hr_floor_gt1 : 1 < r_floor := by
    have : 1 < min r_bar (r_Ψ q_orb_m) := lt_min hr_bar_gt1 hr_orb_gt1
    dsimp [r_floor]; linarith
  have hr_floor_lt_bar : r_floor < r_bar := by
    have : min r_bar (r_Ψ q_orb_m) ≤ r_bar := min_le_left _ _
    dsimp [r_floor]; linarith
  have hr_floor_lt_orb : r_floor < r_Ψ q_orb_m := by
    have : min r_bar (r_Ψ q_orb_m) ≤ r_Ψ q_orb_m := min_le_right _ _
    dsimp [r_floor]; linarith
  -- Step 2: Outer asymptotic barrier `R_ceil` using uniform conserved speed over `K_init`.
  obtain ⟨R_cov, hR_cov_gt1, hR_cov_sub⟩ := S.end_covers_outer
  let S_cov : Set Vec3 := S₀.Ψ₃ '' closedShell3 (R_cov + 1) (R_cov + 1)
  have hR_cov1_gt1 : 1 < R_cov + 1 := by linarith
  have hS_cov_cpt : IsCompact S_cov :=
    (isCompact_closedShell3 (R_cov + 1) (R_cov + 1)).image_of_continuousOn
      (S₀.continuousOn_Ψ₃.mono
        ((closedShell3_sub_exteriorBall3_one hR_cov1_gt1).trans S₀.exteriorBall3_one_sub_r_in))
  have hS_cov_ne : S_cov.Nonempty := by
    let u₁ : Vec3 := ![R_cov + 1, 0, 0]
    have hu₁ : u₁ ∈ closedShell3 (R_cov + 1) (R_cov + 1) := by
      have hsq : euclidNormSq3 u₁ = (R_cov + 1) ^ 2 := by
        unfold euclidNormSq3; simp [u₁, Fin.sum_univ_three]
      exact ⟨by rw [hsq], by rw [hsq]⟩
    exact ⟨S₀.Ψ₃ u₁, u₁, hu₁, rfl⟩
  have hS_cov_end : S_cov ⊆ S.Q_end := by
    rintro _ ⟨u, hu, rfl⟩
    have hsq : euclidNormSq3 u = (R_cov + 1) ^ 2 := le_antisymm hu.2 hu.1
    obtain ⟨hQ, hinv⟩ := mem_Q_and_Ψ₃_left_inv_of_gt_one S₀ (by rw [hsq]; nlinarith)
    apply hR_cov_sub _ hQ
    rw [hinv]
    change R_cov < Real.sqrt (euclidNormSq3 u)
    rw [hsq, Real.sqrt_sq (by linarith)]
    linarith
  let r_end_fn : Vec3 → ℝ := fun q => euclidNorm3 (S.Φ_end_inv q)
  have hr_end_cont : ContinuousOn r_end_fn S.Q_end :=
    (Real.continuous_sqrt.comp continuous_euclidNormSq3).comp_continuousOn
      (contDiffOn_pi.mpr S.Φ_end_inv_smooth).continuousOn
  obtain ⟨q_cov_M, _, hcov_max⟩ :=
    hS_cov_cpt.exists_isMaxOn hS_cov_ne (hr_end_cont.mono hS_cov_end)
  -- Upper bound `B_init` of `r_end_fn` on `K_init_outer = {q ∈ K_init | R_cov + 1 ≤ r_Ψ q}`.
  let K_init_outer : Set Vec3 := K_init ∩ r_Ψ ⁻¹' Ici (R_cov + 1)
  have hK_outer_closed : IsClosed K_init_outer :=
    (hr_Ψ_cont_Q.mono hK_sub).preimage_isClosed_of_isClosed hK_cpt.isClosed isClosed_Ici
  have hK_outer_cpt : IsCompact K_init_outer :=
    hK_cpt.of_isClosed_subset hK_outer_closed Set.inter_subset_left
  have hK_outer_end : K_init_outer ⊆ S.Q_end :=
    fun q hq => hR_cov_sub q (hK_sub hq.1) (lt_of_lt_of_le (by linarith) hq.2)
  obtain ⟨B_init, hB_init_le⟩ :
      ∃ B_init : ℝ, ∀ q ∈ K_init_outer, r_end_fn q ≤ B_init := by
    by_cases hne : K_init_outer.Nonempty
    · obtain ⟨q_M, _, hmax⟩ := hK_outer_cpt.exists_isMaxOn hne (hr_end_cont.mono hK_outer_end)
      exact ⟨r_end_fn q_M, fun _ hq => hmax hq⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨0, fun _ hq => by rw [hne] at hq; exact hq.elim⟩
  let B_thr : ℝ := max (asymptoticSchurRadius S) (max (r_end_fn q_cov_M) B_init) + 1
  have hB_thr_gt_schur : asymptoticSchurRadius S < B_thr := by
    have : asymptoticSchurRadius S ≤ max (asymptoticSchurRadius S) (max (r_end_fn q_cov_M) B_init) :=
      le_max_left _ _
    dsimp [B_thr]; linarith
  have hB_thr_gt_cov : ∀ q ∈ S_cov, r_end_fn q < B_thr := fun q hq => by
    have h1 : r_end_fn q ≤ r_end_fn q_cov_M := hcov_max hq
    have h2 : r_end_fn q_cov_M ≤ max (asymptoticSchurRadius S) (max (r_end_fn q_cov_M) B_init) :=
      le_trans (le_max_left _ _) (le_max_right _ _)
    dsimp [B_thr]; linarith
  have hB_thr_gt_init : ∀ q ∈ K_init_outer, r_end_fn q < B_thr := fun q hq => by
    have h1 : r_end_fn q ≤ B_init := hB_init_le q hq
    have h2 : B_init ≤ max (asymptoticSchurRadius S) (max (r_end_fn q_cov_M) B_init) :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    dsimp [B_thr]; linarith
  -- Uniform speed bound `V_max` over `K_init` using time-invariance of `g` and `Z`.
  have hg_stat : ∀ q ∈ S₀.Q, ∀ t : ℝ,
      S₀.g (spacetimePoint4 t q) = S₀.g (spacetimePoint4 0 q) := by
    intro q hq t
    ext α β
    refine scalar_spacetimePoint4_eq_of_stationary S₀.isOpen_Ω₃
      ((S₀.vacuum.smooth α β).of_le (by simp)) ?_ (S₀.Q_sub_Ω₃ hq) t
    intro x hx
    have hk := S₀.stationary_killing.killing x hx α β
    unfold lieDerivMetric4 stationaryVec4 at hk
    unfold dirDeriv4 stationaryVec4
    simpa [pderiv4_const] using hk
  have hZ_stat : ∀ q ∈ S₀.Q, ∀ t : ℝ,
      Z (spacetimePoint4 t q) = Z (spacetimePoint4 0 q) := fun q hq t =>
    vecField_spacetimePoint4_eq_of_commutes_stationary S₀.isOpen_Q
      (fun μ => (hZ_kill.smooth μ).of_le (by simp)) hZ_comm hq t
  let spdSq_fn : Vec3 → ℝ := fun q =>
    let x0 := spacetimePoint4 0 q
    2 * (|quadForm4 (S₀.g x0) (Z x0)| + 2 * (bilinForm4 (S₀.g x0) (stationaryVec4 x0) (Z x0)) ^ 2)
  have hspd_cont : ContinuousOn spdSq_fn S₀.Q := by
    have hpt_cont : Continuous (spacetimePoint4 0) :=
      contDiff_spacetimePoint4.continuous.comp (continuous_const.prodMk continuous_id)
    have hpt_maps : MapsTo (spacetimePoint4 0) S₀.Q S₀.exteriorDomain :=
      fun q hq => (mem_stationaryCylinder4_spacetimePoint4 S₀.Q 0 q).mpr hq
    have hg_c : ∀ α β : Fin 4, ContinuousOn (fun q => S₀.g (spacetimePoint4 0 q) α β) S₀.Q :=
      fun α β => ((S₀.vacuum.smooth α β).continuousOn.mono
        (fun _ hx => S₀.Q_sub_Ω₃ hx)).comp hpt_cont.continuousOn hpt_maps
    have hZ_c : ∀ α : Fin 4, ContinuousOn (fun q => Z (spacetimePoint4 0 q) α) S₀.Q :=
      fun α => (hZ_kill.smooth α).continuousOn.comp hpt_cont.continuousOn hpt_maps
    have hqZ_c : ContinuousOn (fun q => quadForm4 (S₀.g (spacetimePoint4 0 q))
        (Z (spacetimePoint4 0 q))) S₀.Q := by
      unfold quadForm4 bilinForm4
      exact continuousOn_finsetSum Finset.univ fun α _ =>
        continuousOn_finsetSum Finset.univ fun β _ =>
          ((hZ_c α).mul (hg_c α β)).mul (hZ_c β)
    have hbTZ_c : ContinuousOn (fun q => bilinForm4 (S₀.g (spacetimePoint4 0 q))
        (stationaryVec4 (spacetimePoint4 0 q)) (Z (spacetimePoint4 0 q))) S₀.Q := by
      unfold bilinForm4 stationaryVec4
      exact continuousOn_finsetSum Finset.univ fun α _ =>
        continuousOn_finsetSum Finset.univ fun β _ =>
          (continuousOn_const.mul (hg_c α β)).mul (hZ_c β)
    exact continuousOn_const.mul (hqZ_c.abs.add (continuousOn_const.mul (hbTZ_c.pow 2)))
  obtain ⟨V_max, hV_max_pos, hV_max_sq⟩ :
      ∃ V_max : ℝ, 0 < V_max ∧ ∀ q ∈ K_init, spdSq_fn q ≤ V_max ^ 2 := by
    by_cases hne : K_init.Nonempty
    · obtain ⟨q_M, _, hmax⟩ := hK_cpt.exists_isMaxOn hne (hspd_cont.mono hK_sub)
      let V : ℝ := Real.sqrt (max 0 (spdSq_fn q_M)) + 1
      refine ⟨V, by positivity, fun q hq => ?_⟩
      have h1 : spdSq_fn q ≤ max 0 (spdSq_fn q_M) :=
        le_trans (hmax hq) (le_max_right _ _)
      have h2 : max 0 (spdSq_fn q_M) ≤ (Real.sqrt (max 0 (spdSq_fn q_M))) ^ 2 :=
        le_of_eq (Real.sq_sqrt (le_max_left 0 _)).symm
      have h3 : 0 ≤ Real.sqrt (max 0 (spdSq_fn q_M)) := Real.sqrt_nonneg _
      dsimp [V]
      nlinarith
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨1, zero_lt_one, fun _ hq => by rw [hne] at hq; exact hq.elim⟩
  let B_ceil : ℝ := B_thr + V_max * T_max + 1
  have hB_ceil_gt_end : S.R_end < B_ceil := by
    have h1 := asymptoticSchurRadius_gt_R_end S
    have h2 : 0 < V_max * T_max := mul_pos hV_max_pos hT_max
    dsimp [B_ceil]; linarith
  obtain ⟨R_B, hR_B_gt1, hR_B_bound⟩ := S.end_proper_at_infinity B_ceil hB_ceil_gt_end
  let R_ceil : ℝ := max (R_cov + 1) R_B
  -- Step 3: Pick `N_trap` so `innerShellRadius N_trap ≤ r_floor`, `R_ceil ≤ outerShellRadius N_trap`,
  -- and `K_init ⊆ exhaustShell3 S₀ N_trap`.
  obtain ⟨N₀, hN₀_init⟩ := exists_exhaustShell3_superset_of_compact S₀ hK_cpt hK_sub
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (max (1 / (r_floor - 1)) R_ceil)
  let N_trap : ℕ := max N₀ N₁
  have hN_trap_init : K_init ⊆ exhaustShell3 S₀ N_trap :=
    hN₀_init.trans (exhaustShell3_mono S₀ (le_max_left N₀ N₁))
  have hin_le_floor : innerShellRadius N_trap ≤ r_floor := by
    unfold innerShellRadius
    have hpos1 : 0 < r_floor - 1 := by linarith
    have hN_ge : (N₁ : ℝ) ≤ (N_trap : ℝ) := Nat.cast_le.mpr (le_max_right N₀ N₁)
    have hpos2 : (0 : ℝ) < (N_trap : ℝ) + 2 := by positivity
    have hlt : 1 / (r_floor - 1) < (N_trap : ℝ) + 2 :=
      lt_of_lt_of_le (le_max_left _ _ |>.trans_lt hN₁) (by linarith)
    have hdiv : 1 / ((N_trap : ℝ) + 2) ≤ r_floor - 1 := by
      rw [div_le_iff₀ hpos2]
      rw [div_lt_iff₀ hpos1] at hlt
      linarith
    linarith
  have hceil_le_out : R_ceil ≤ outerShellRadius N_trap := by
    unfold outerShellRadius
    have hN_ge : (N₁ : ℝ) ≤ (N_trap : ℝ) := Nat.cast_le.mpr (le_max_right N₀ N₁)
    have hlt : R_ceil < (N₁ : ℝ) := le_max_right _ _ |>.trans_lt hN₁
    linarith
  refine ⟨N_trap, hN_trap_init, ?_⟩
  -- Step 4: Verify every trajectory `γ` on `[a, b] ⊆ [-T_max, T_max]` stays in `[r_floor, R_ceil]`.
  intro γ a b ha_ge ha_le0 hb_ge0 hb_le hγ0_K hγ_mem hγ_ode
  have h0_mem : (0 : ℝ) ∈ Icc a b := ⟨ha_le0, hb_ge0⟩
  have hγ_cont : ContinuousOn γ (Icc a b) :=
    continuousOn_pi.mpr fun μ s hs => (hγ_ode s hs μ).continuousAt.continuousWithinAt
  have hspγ_cont : ContinuousOn (fun τ => spatialProj4 (γ τ)) (Icc a b) :=
    contDiff_spatialProj4.continuous.comp_continuousOn hγ_cont
  have hspγ_Q : MapsTo (fun τ => spatialProj4 (γ τ)) (Icc a b) S₀.Q :=
    fun τ hτ => hγ_mem τ hτ
  have hrγ_cont : ContinuousOn (fun τ => r_Ψ (spatialProj4 (γ τ))) (Icc a b) :=
    hr_Ψ_cont_Q.comp hspγ_cont hspγ_Q
  -- Auxiliary: any sub-interval `[u₀, u₁] ⊆ [a, b]` on which `r_Ψ < R_init` lies in `G.W_ext`,
  -- so `γ` coincides with `τ ↦ G.Φ (τ - t_ref) (γ t_ref)` for any `t_ref ∈ [u₀, u₁]`.
  have hW_unique : ∀ {u₀ u₁ t_ref : ℝ},
      a ≤ u₀ → u₁ ≤ b → t_ref ∈ Icc u₀ u₁ →
      (∀ τ ∈ Icc u₀ u₁, r_Ψ (spatialProj4 (γ τ)) < R_init) →
      ∀ τ ∈ Icc u₀ u₁, γ τ = G.Φ (τ - t_ref) (γ t_ref) := by
    intro u₀ u₁ t_ref hu₀ hu₁ ht_ref hr_lt
    have hsub : Icc u₀ u₁ ⊆ Icc a b := fun τ hτ => ⟨le_trans hu₀ hτ.1, le_trans hτ.2 hu₁⟩
    have hγ_W : ∀ τ ∈ Icc u₀ u₁, γ τ ∈ stationaryCylinder4 G.W_ext := by
      intro τ hτ
      have hqQ : spatialProj4 (γ τ) ∈ S₀.Q := hγ_mem τ (hsub hτ)
      obtain ⟨hgt1, hright⟩ := euclidNorm3_Ψ₃_inv_gt_one_of_mem_Q S₀ hqQ
      have hltR : r_Ψ (spatialProj4 (γ τ)) < R_init := hr_lt τ hτ
      have hsq : euclidNormSq3 (S₀.Ψ₃_inv (spatialProj4 (γ τ))) =
          (r_Ψ (spatialProj4 (γ τ))) ^ 2 := (sq_euclidNorm3 _).symm
      have h1 : 1 < euclidNormSq3 (S₀.Ψ₃_inv (spatialProj4 (γ τ))) := by
        rw [hsq]; nlinarith
      have h2 : euclidNormSq3 (S₀.Ψ₃_inv (spatialProj4 (γ τ))) < R_init ^ 2 := by
        rw [hsq]; nlinarith
      have hin := G.collar_sub_ext (hR_init_sub _ h1 h2)
      rw [hright] at hin
      exact hin
    let η : ℝ → Vec4 := fun τ => G.Φ (τ - t_ref) (γ t_ref)
    have hx_ref_W : γ t_ref ∈ stationaryCylinder4 G.W_ext := hγ_W t_ref ht_ref
    have hUW_open : IsOpen (stationaryCylinder4 G.W_ext) := isOpen_stationaryCylinder4 G.W_ext_open
    have hGZ_cd : ContDiffOn ℝ 1 G.Z (stationaryCylinder4 G.W_ext) :=
      contDiffOn_pi.mpr fun μ => (G.periodic_flow.killing.smooth μ).of_le (by simp)
    have hη_W : ∀ τ ∈ Icc u₀ u₁, η τ ∈ stationaryCylinder4 G.W_ext :=
      fun τ _ => G.periodic_flow.flow_maps (τ - t_ref) _ hx_ref_W
    have hη_hd : ∀ τ ∈ Icc u₀ u₁, ∀ μ : Fin 4,
        HasDerivAt (fun v => η v μ) (G.Z (η τ) μ) τ := by
      intro τ _ μ
      have hd_flow := G.periodic_flow.toIsPeriodicKillingFlow4.hasDerivAt_flow
        hUW_open hx_ref_W (τ - t_ref) μ
      have hd_shift : HasDerivAt (fun v : ℝ => v - t_ref) 1 τ := by
        simpa using (hasDerivAt_id τ).sub_const t_ref
      simpa [η, Function.comp_def] using hd_flow.comp τ hd_shift
    have hγ_GZ_hd : ∀ τ ∈ Icc u₀ u₁, ∀ μ : Fin 4,
        HasDerivAt (fun v => γ v μ) (G.Z (γ τ) μ) τ := by
      intro τ hτ μ
      rw [← hZ_agree (γ τ) (hγ_W τ hτ)]
      exact hγ_ode τ (hsub hτ) μ
    exact ode_unique_on_Icc hUW_open hGZ_cd ht_ref hγ_W hη_W hγ_GZ_hd hη_hd
      (by simp only [sub_self, G.periodic_flow.flow_zero _ hx_ref_W])
  -- Inner lower bound `r_floor ≤ r_Ψ (spatialProj4 (γ s))` for all `s ∈ [a, b]`.
  have hinner_bound : ∀ s ∈ Icc a b, r_floor ≤ r_Ψ (spatialProj4 (γ s)) := by
    intro s₁ hs₁
    by_contra hnot_ge
    have hlt_floor : r_Ψ (spatialProj4 (γ s₁)) < r_floor := not_le.mp hnot_ge
    have hlt_bar : r_Ψ (spatialProj4 (γ s₁)) < r_bar := lt_trans hlt_floor hr_floor_lt_bar
    have hr0_ge : r_bar ≤ r_Ψ (spatialProj4 (γ 0)) :=
      le_trans (le_of_lt hr_bar_lt_init) (hr_init_le _ hγ0_K)
    rcases le_total 0 s₁ with h0s₁ | hs₁0
    · have hsub01 : Icc 0 s₁ ⊆ Icc a b := fun τ hτ => ⟨le_trans ha_le0 hτ.1, le_trans hτ.2 hs₁.2⟩
      obtain ⟨s₀, hs₀, hs₀_lt, hrs₀_eq, hlt_on⟩ :=
        exists_last_ge_on_Icc h0s₁ (hrγ_cont.mono hsub01) hr0_ge hlt_bar
      have hr_lt_R : ∀ τ ∈ Icc s₀ s₁, r_Ψ (spatialProj4 (γ τ)) < R_init := by
        intro τ hτ
        rcases eq_or_lt_of_le hτ.1 with rfl | hgt
        · rw [hrs₀_eq]; exact hr_bar_lt_R
        · exact lt_trans (hlt_on τ ⟨hgt, hτ.2⟩) hr_bar_lt_R
      have heq_Φ := hW_unique (le_trans ha_le0 hs₀.1) hs₁.2 ⟨le_rfl, le_of_lt hs₀_lt⟩ hr_lt_R
        s₁ ⟨le_of_lt hs₀_lt, le_rfl⟩
      have hq0_bar : spatialProj4 (γ s₀) ∈ S_bar := by
        have hqQ : spatialProj4 (γ s₀) ∈ S₀.Q := hγ_mem s₀ (hsub01 hs₀)
        obtain ⟨_, hright⟩ := euclidNorm3_Ψ₃_inv_gt_one_of_mem_Q S₀ hqQ
        refine ⟨S₀.Ψ₃_inv (spatialProj4 (γ s₀)), ?_, hright⟩
        have hsq : euclidNormSq3 (S₀.Ψ₃_inv (spatialProj4 (γ s₀))) = r_bar ^ 2 := by
          rw [← sq_euclidNorm3]; change (r_Ψ (spatialProj4 (γ s₀))) ^ 2 = r_bar ^ 2
          rw [hrs₀_eq]
        exact ⟨by rw [hsq], by rw [hsq]⟩
      have hdecomp : γ s₀ = stationaryFlow4 (γ s₀ 0) (spacetimePoint4 0 (spatialProj4 (γ s₀))) := by
        ext μ; refine Fin.cases ?_ ?_ μ <;> simp [stationaryFlow4, spacetimePoint4, spatialProj4]
      have hx0W : spacetimePoint4 0 (spatialProj4 (γ s₀)) ∈ stationaryCylinder4 G.W_ext :=
        (mem_stationaryCylinder4_spacetimePoint4 G.W_ext 0 _).mpr (hS_bar_W hq0_bar)
      have hsp_eq : spatialProj4 (γ s₁) = F_orb (s₁ - s₀, spatialProj4 (γ s₀)) := by
        rw [heq_Φ, hdecomp, G.periodic_flow.flow_stationary _ _ _ hx0W]
        ext i; simp [F_orb, stationaryFlow4, spacetimePoint4, spatialProj4]
      have hθ_mem : s₁ - s₀ ∈ Icc (-T_max) T_max :=
        ⟨by linarith [hs₀.1, hs₁.2, hT_max], by linarith [hs₀.1, hs₁.2, hb_le]⟩
      have hin_orb : spatialProj4 (γ s₁) ∈ K_orb :=
        ⟨(s₁ - s₀, spatialProj4 (γ s₀)), ⟨hθ_mem, hq0_bar⟩, hsp_eq.symm⟩
      have hge_orb : r_Ψ q_orb_m ≤ r_Ψ (spatialProj4 (γ s₁)) := horb_min hin_orb
      linarith
    · have hsub10 : Icc s₁ 0 ⊆ Icc a b := fun τ hτ => ⟨le_trans hs₁.1 hτ.1, le_trans hτ.2 hb_ge0⟩
      obtain ⟨s₀, hs₀, hs₀_gt, hrs₀_eq, hlt_on⟩ :=
        exists_first_ge_on_Icc hs₁0 (hrγ_cont.mono hsub10) hlt_bar hr0_ge
      have hr_lt_R : ∀ τ ∈ Icc s₁ s₀, r_Ψ (spatialProj4 (γ τ)) < R_init := by
        intro τ hτ
        rcases lt_or_eq_of_le hτ.2 with hlt | rfl
        · exact lt_trans (hlt_on τ ⟨hτ.1, hlt⟩) hr_bar_lt_R
        · rw [hrs₀_eq]; exact hr_bar_lt_R
      have heq_Φ := hW_unique hs₁.1 (le_trans hs₀.2 hb_ge0) ⟨le_of_lt hs₀_gt, le_rfl⟩ hr_lt_R
        s₁ ⟨le_rfl, le_of_lt hs₀_gt⟩
      have hq0_bar : spatialProj4 (γ s₀) ∈ S_bar := by
        have hqQ : spatialProj4 (γ s₀) ∈ S₀.Q := hγ_mem s₀ (hsub10 hs₀)
        obtain ⟨_, hright⟩ := euclidNorm3_Ψ₃_inv_gt_one_of_mem_Q S₀ hqQ
        refine ⟨S₀.Ψ₃_inv (spatialProj4 (γ s₀)), ?_, hright⟩
        have hsq : euclidNormSq3 (S₀.Ψ₃_inv (spatialProj4 (γ s₀))) = r_bar ^ 2 := by
          rw [← sq_euclidNorm3]; change (r_Ψ (spatialProj4 (γ s₀))) ^ 2 = r_bar ^ 2
          rw [hrs₀_eq]
        exact ⟨by rw [hsq], by rw [hsq]⟩
      have hdecomp : γ s₀ = stationaryFlow4 (γ s₀ 0) (spacetimePoint4 0 (spatialProj4 (γ s₀))) := by
        ext μ; refine Fin.cases ?_ ?_ μ <;> simp [stationaryFlow4, spacetimePoint4, spatialProj4]
      have hx0W : spacetimePoint4 0 (spatialProj4 (γ s₀)) ∈ stationaryCylinder4 G.W_ext :=
        (mem_stationaryCylinder4_spacetimePoint4 G.W_ext 0 _).mpr (hS_bar_W hq0_bar)
      have hsp_eq : spatialProj4 (γ s₁) = F_orb (s₁ - s₀, spatialProj4 (γ s₀)) := by
        rw [heq_Φ, hdecomp, G.periodic_flow.flow_stationary _ _ _ hx0W]
        ext i; simp [F_orb, stationaryFlow4, spacetimePoint4, spatialProj4]
      have hθ_mem : s₁ - s₀ ∈ Icc (-T_max) T_max :=
        ⟨by linarith [hs₁.1, hs₀.2, ha_ge], by linarith [hs₁.1, hs₀.2, hT_max]⟩
      have hin_orb : spatialProj4 (γ s₁) ∈ K_orb :=
        ⟨(s₁ - s₀, spatialProj4 (γ s₀)), ⟨hθ_mem, hq0_bar⟩, hsp_eq.symm⟩
      have hge_orb : r_Ψ q_orb_m ≤ r_Ψ (spatialProj4 (γ s₁)) := horb_min hin_orb
      linarith
  -- Uniform speed bound `2 * (|c_Z| + 2 * c_{TZ}²) ≤ V_max ^ 2` for `γ` starting in `K_init`.
  have hspd_γ0 :
      2 * (|quadForm4 (S₀.g (γ 0)) (Z (γ 0))| +
        2 * (bilinForm4 (S₀.g (γ 0)) (stationaryVec4 (γ 0)) (Z (γ 0))) ^ 2) ≤ V_max ^ 2 := by
    have hq0_Q : spatialProj4 (γ 0) ∈ S₀.Q := hK_sub hγ0_K
    have hdecomp0 : γ 0 = spacetimePoint4 (γ 0 0) (spatialProj4 (γ 0)) := by
      ext μ; refine Fin.cases ?_ ?_ μ <;> simp [spacetimePoint4, spatialProj4]
    have hg0 : S₀.g (γ 0) = S₀.g (spacetimePoint4 0 (spatialProj4 (γ 0))) := by
      conv_lhs => rw [hdecomp0]
      exact hg_stat _ hq0_Q (γ 0 0)
    have hZ0 : Z (γ 0) = Z (spacetimePoint4 0 (spatialProj4 (γ 0))) := by
      conv_lhs => rw [hdecomp0]
      exact hZ_stat _ hq0_Q (γ 0 0)
    have hT0 : stationaryVec4 (γ 0) = stationaryVec4 (spacetimePoint4 0 (spatialProj4 (γ 0))) := rfl
    rw [hg0, hZ0, hT0]
    exact hV_max_sq _ hγ0_K
  -- Outer upper bound `r_Ψ (spatialProj4 (γ s)) ≤ R_ceil` for all `s ∈ [a, b]`.
  have houter_bound : ∀ s ∈ Icc a b, r_Ψ (spatialProj4 (γ s)) ≤ R_ceil := by
    intro s₁ hs₁
    by_contra hnot_le
    have hgt_ceil : R_ceil < r_Ψ (spatialProj4 (γ s₁)) := not_le.mp hnot_le
    have hgt_cov1 : R_cov + 1 < r_Ψ (spatialProj4 (γ s₁)) :=
      lt_of_le_of_lt (le_max_left _ _) hgt_ceil
    have hgt_RB : R_B < r_Ψ (spatialProj4 (γ s₁)) :=
      lt_of_le_of_lt (le_max_right _ _) hgt_ceil
    have hq1_end : spatialProj4 (γ s₁) ∈ S.Q_end :=
      hR_cov_sub _ (hγ_mem s₁ hs₁) (lt_trans (by linarith) hgt_cov1)
    have hrend1_gt_ceil : B_ceil < r_end_fn (spatialProj4 (γ s₁)) := by
      by_contra hle
      have := hR_B_bound _ hq1_end (not_lt.mp hle)
      linarith
    have hrend1_gt_thr : B_thr < r_end_fn (spatialProj4 (γ s₁)) :=
      lt_trans (by dsimp [B_ceil]; linarith [mul_pos hV_max_pos hT_max]) hrend1_gt_ceil
    rcases le_total 0 s₁ with h0s₁ | hs₁0
    · have hsub01 : Icc 0 s₁ ⊆ Icc a b := fun τ hτ => ⟨le_trans ha_le0 hτ.1, le_trans hτ.2 hs₁.2⟩
      -- Find `s_cov ∈ [0, s₁]` with `R_cov + 1 ≤ r_Ψ` on `[s_cov, s₁]` and `r_end (s_cov) < B_thr`.
      obtain ⟨s_cov, hs_cov_Icc, hcov_ge_on, hrend_scov_lt⟩ :
          ∃ s_cov ∈ Icc 0 s₁,
            (∀ τ ∈ Icc s_cov s₁, R_cov + 1 ≤ r_Ψ (spatialProj4 (γ τ))) ∧
            r_end_fn (spatialProj4 (γ s_cov)) < B_thr := by
        by_cases hall : ∀ τ ∈ Icc 0 s₁, R_cov + 1 ≤ r_Ψ (spatialProj4 (γ τ))
        · refine ⟨0, ⟨le_rfl, h0s₁⟩, hall, ?_⟩
          exact hB_thr_gt_init _ ⟨hγ0_K, hall 0 ⟨le_rfl, h0s₁⟩⟩
        · push Not at hall
          obtain ⟨t_low, ht_low, ht_low_lt⟩ := hall
          have hsub_t1 : Icc t_low s₁ ⊆ Icc a b :=
            fun τ hτ => hsub01 ⟨le_trans ht_low.1 hτ.1, hτ.2⟩
          obtain ⟨s_cov, hs_cov, hs_cov_lt, hrs_cov_eq, hgt_on⟩ :=
            exists_last_le_on_Icc ht_low.2 (hrγ_cont.mono hsub_t1) (le_of_lt ht_low_lt) hgt_cov1
          have hq_scov : spatialProj4 (γ s_cov) ∈ S_cov := by
            have hqQ : spatialProj4 (γ s_cov) ∈ S₀.Q := hγ_mem s_cov (hsub_t1 hs_cov)
            obtain ⟨_, hright⟩ := euclidNorm3_Ψ₃_inv_gt_one_of_mem_Q S₀ hqQ
            refine ⟨S₀.Ψ₃_inv (spatialProj4 (γ s_cov)), ?_, hright⟩
            have hsq : euclidNormSq3 (S₀.Ψ₃_inv (spatialProj4 (γ s_cov))) = (R_cov + 1) ^ 2 := by
              rw [← sq_euclidNorm3]
              change (r_Ψ (spatialProj4 (γ s_cov))) ^ 2 = (R_cov + 1) ^ 2
              rw [hrs_cov_eq]
            exact ⟨by rw [hsq], by rw [hsq]⟩
          refine ⟨s_cov, ⟨le_trans ht_low.1 hs_cov.1, hs_cov.2⟩, ?_, hB_thr_gt_cov _ hq_scov⟩
          intro τ hτ
          rcases eq_or_lt_of_le hτ.1 with rfl | hgt
          · exact le_of_eq hrs_cov_eq.symm
          · exact le_of_lt (hgt_on τ ⟨hgt, hτ.2⟩)
      have hsub_c1 : Icc s_cov s₁ ⊆ Icc a b :=
        fun τ hτ => hsub01 ⟨le_trans hs_cov_Icc.1 hτ.1, hτ.2⟩
      have hmaps_end : MapsTo (fun τ => spatialProj4 (γ τ)) (Icc s_cov s₁) S.Q_end :=
        fun τ hτ => hR_cov_sub _ (hγ_mem τ (hsub_c1 hτ))
          (lt_of_lt_of_le (by linarith) (hcov_ge_on τ hτ))
      have hrend_cont_c1 : ContinuousOn (fun τ => r_end_fn (spatialProj4 (γ τ))) (Icc s_cov s₁) :=
        hr_end_cont.comp (hspγ_cont.mono hsub_c1) hmaps_end
      obtain ⟨s₀, hs₀, hs₀_lt, hrend_s₀, hgt_thr_on⟩ :=
        exists_last_le_on_Icc hs_cov_Icc.2 hrend_cont_c1 (le_of_lt hrend_scov_lt) hrend1_gt_thr
      have hsub_0s1 : Icc s₀ s₁ ⊆ Icc s_cov s₁ := fun τ hτ => ⟨le_trans hs₀.1 hτ.1, hτ.2⟩
      have hschur_on : ∀ τ ∈ Icc s₀ s₁,
          ∃ v_y : Vec3,
            (∀ i : Fin 3, HasDerivAt (fun u => S.Φ_end_inv (spatialProj4 (γ u)) i) (v_y i) τ) ∧
            euclidNormSq3 v_y ≤ V_max ^ 2 := by
        intro τ hτ
        have hτ_ab : τ ∈ Icc a b := hsub_c1 (hsub_0s1 hτ)
        have hq_end : spatialProj4 (γ τ) ∈ S.Q_end := hmaps_end (hsub_0s1 hτ)
        have hr_ge : asymptoticSchurRadius S ≤ r_end_fn (spatialProj4 (γ τ)) := by
          rcases eq_or_lt_of_le hτ.1 with rfl | hgt
          · rw [hrend_s₀]; exact le_of_lt hB_thr_gt_schur
          · exact le_of_lt (lt_trans hB_thr_gt_schur (hgt_thr_on τ ⟨hgt, hτ.2⟩))
        obtain ⟨v_y, hv_hd, hv_sq⟩ :=
          end_chart_spatial_speed_bound_along_killing_trajectory4 S hZ_kill hZ_comm
            h0_mem hγ_mem hγ_ode hτ_ab hq_end hr_ge
        exact ⟨v_y, hv_hd, le_trans hv_sq hspd_γ0⟩
      let v_fn : ℝ → Vec3 := fun τ =>
        if hτ : τ ∈ Icc s₀ s₁ then Classical.choose (hschur_on τ hτ) else 0
      have hv_hd : ∀ τ ∈ Icc s₀ s₁, ∀ i : Fin 3,
          HasDerivAt (fun u => S.Φ_end_inv (spatialProj4 (γ u)) i) (v_fn τ i) τ := by
        intro τ hτ i
        simp only [v_fn, hτ, ↓reduceDIte]
        exact (Classical.choose_spec (hschur_on τ hτ)).1 i
      have hv_le : ∀ τ ∈ Icc s₀ s₁, euclidNormSq3 (v_fn τ) ≤ V_max ^ 2 := by
        intro τ hτ
        simp only [v_fn, hτ, ↓reduceDIte]
        exact (Classical.choose_spec (hschur_on τ hτ)).2
      have hdisp := euclidNorm3_le_add_mul_of_sq_speed_le3 (le_of_lt hs₀_lt)
        (le_of_lt hV_max_pos) hv_hd hv_le
      change r_end_fn (spatialProj4 (γ s₁)) ≤
        r_end_fn (spatialProj4 (γ s₀)) + V_max * (s₁ - s₀) at hdisp
      rw [hrend_s₀] at hdisp
      have hdt : s₁ - s₀ ≤ T_max := by linarith [hs_cov_Icc.1, hs₀.1, hs₁.2, hb_le]
      have hVdt : V_max * (s₁ - s₀) ≤ V_max * T_max :=
        mul_le_mul_of_nonneg_left hdt (le_of_lt hV_max_pos)
      dsimp [B_ceil] at hrend1_gt_ceil
      linarith
    · have hsub10 : Icc s₁ 0 ⊆ Icc a b := fun τ hτ => ⟨le_trans hs₁.1 hτ.1, le_trans hτ.2 hb_ge0⟩
      obtain ⟨s_cov, hs_cov_Icc, hcov_ge_on, hrend_scov_lt⟩ :
          ∃ s_cov ∈ Icc s₁ 0,
            (∀ τ ∈ Icc s₁ s_cov, R_cov + 1 ≤ r_Ψ (spatialProj4 (γ τ))) ∧
            r_end_fn (spatialProj4 (γ s_cov)) < B_thr := by
        by_cases hall : ∀ τ ∈ Icc s₁ 0, R_cov + 1 ≤ r_Ψ (spatialProj4 (γ τ))
        · refine ⟨0, ⟨hs₁0, le_rfl⟩, hall, ?_⟩
          exact hB_thr_gt_init _ ⟨hγ0_K, hall 0 ⟨hs₁0, le_rfl⟩⟩
        · push Not at hall
          obtain ⟨t_low, ht_low, ht_low_lt⟩ := hall
          have hsub_1t : Icc s₁ t_low ⊆ Icc a b :=
            fun τ hτ => hsub10 ⟨hτ.1, le_trans hτ.2 ht_low.2⟩
          obtain ⟨s_cov, hs_cov, hs_cov_gt, hrs_cov_eq, hgt_on⟩ :=
            exists_first_le_on_Icc ht_low.1 (hrγ_cont.mono hsub_1t) hgt_cov1 (le_of_lt ht_low_lt)
          have hq_scov : spatialProj4 (γ s_cov) ∈ S_cov := by
            have hqQ : spatialProj4 (γ s_cov) ∈ S₀.Q := hγ_mem s_cov (hsub_1t hs_cov)
            obtain ⟨_, hright⟩ := euclidNorm3_Ψ₃_inv_gt_one_of_mem_Q S₀ hqQ
            refine ⟨S₀.Ψ₃_inv (spatialProj4 (γ s_cov)), ?_, hright⟩
            have hsq : euclidNormSq3 (S₀.Ψ₃_inv (spatialProj4 (γ s_cov))) = (R_cov + 1) ^ 2 := by
              rw [← sq_euclidNorm3]
              change (r_Ψ (spatialProj4 (γ s_cov))) ^ 2 = (R_cov + 1) ^ 2
              rw [hrs_cov_eq]
            exact ⟨by rw [hsq], by rw [hsq]⟩
          refine ⟨s_cov, ⟨hs_cov.1, le_trans hs_cov.2 ht_low.2⟩, ?_, hB_thr_gt_cov _ hq_scov⟩
          intro τ hτ
          rcases lt_or_eq_of_le hτ.2 with hlt | rfl
          · exact le_of_lt (hgt_on τ ⟨hτ.1, hlt⟩)
          · exact le_of_eq hrs_cov_eq.symm
      have hsub_1c : Icc s₁ s_cov ⊆ Icc a b :=
        fun τ hτ => hsub10 ⟨hτ.1, le_trans hτ.2 hs_cov_Icc.2⟩
      have hmaps_end : MapsTo (fun τ => spatialProj4 (γ τ)) (Icc s₁ s_cov) S.Q_end :=
        fun τ hτ => hR_cov_sub _ (hγ_mem τ (hsub_1c hτ))
          (lt_of_lt_of_le (by linarith) (hcov_ge_on τ hτ))
      have hrend_cont_1c : ContinuousOn (fun τ => r_end_fn (spatialProj4 (γ τ))) (Icc s₁ s_cov) :=
        hr_end_cont.comp (hspγ_cont.mono hsub_1c) hmaps_end
      obtain ⟨s₀, hs₀, hs₀_gt, hrend_s₀, hgt_thr_on⟩ :=
        exists_first_le_on_Icc hs_cov_Icc.1 hrend_cont_1c hrend1_gt_thr (le_of_lt hrend_scov_lt)
      have hsub_s10 : Icc s₁ s₀ ⊆ Icc s₁ s_cov := fun τ hτ => ⟨hτ.1, le_trans hτ.2 hs₀.2⟩
      have hschur_on : ∀ τ ∈ Icc s₁ s₀,
          ∃ v_y : Vec3,
            (∀ i : Fin 3, HasDerivAt (fun u => S.Φ_end_inv (spatialProj4 (γ u)) i) (v_y i) τ) ∧
            euclidNormSq3 v_y ≤ V_max ^ 2 := by
        intro τ hτ
        have hτ_ab : τ ∈ Icc a b := hsub_1c (hsub_s10 hτ)
        have hq_end : spatialProj4 (γ τ) ∈ S.Q_end := hmaps_end (hsub_s10 hτ)
        have hr_ge : asymptoticSchurRadius S ≤ r_end_fn (spatialProj4 (γ τ)) := by
          rcases lt_or_eq_of_le hτ.2 with hlt | rfl
          · exact le_of_lt (lt_trans hB_thr_gt_schur (hgt_thr_on τ ⟨hτ.1, hlt⟩))
          · rw [hrend_s₀]; exact le_of_lt hB_thr_gt_schur
        obtain ⟨v_y, hv_hd, hv_sq⟩ :=
          end_chart_spatial_speed_bound_along_killing_trajectory4 S hZ_kill hZ_comm
            h0_mem hγ_mem hγ_ode hτ_ab hq_end hr_ge
        exact ⟨v_y, hv_hd, le_trans hv_sq hspd_γ0⟩
      let v_fn : ℝ → Vec3 := fun τ =>
        if hτ : τ ∈ Icc s₁ s₀ then Classical.choose (hschur_on τ hτ) else 0
      have hv_hd : ∀ τ ∈ Icc s₁ s₀, ∀ i : Fin 3,
          HasDerivAt (fun u => S.Φ_end_inv (spatialProj4 (γ u)) i) (v_fn τ i) τ := by
        intro τ hτ i
        simp only [v_fn, hτ, ↓reduceDIte]
        exact (Classical.choose_spec (hschur_on τ hτ)).1 i
      have hv_le : ∀ τ ∈ Icc s₁ s₀, euclidNormSq3 (v_fn τ) ≤ V_max ^ 2 := by
        intro τ hτ
        simp only [v_fn, hτ, ↓reduceDIte]
        exact (Classical.choose_spec (hschur_on τ hτ)).2
      have hdisp := euclidNorm3_left_le_add_mul_of_sq_speed_le3 (le_of_lt hs₀_gt)
        (le_of_lt hV_max_pos) hv_hd hv_le
      change r_end_fn (spatialProj4 (γ s₁)) ≤
        r_end_fn (spatialProj4 (γ s₀)) + V_max * (s₀ - s₁) at hdisp
      rw [hrend_s₀] at hdisp
      have hdt : s₀ - s₁ ≤ T_max := by linarith [hs_cov_Icc.2, hs₀.2, hs₁.1, ha_ge]
      have hVdt : V_max * (s₀ - s₁) ≤ V_max * T_max :=
        mul_le_mul_of_nonneg_left hdt (le_of_lt hV_max_pos)
      dsimp [B_ceil] at hrend1_gt_ceil
      linarith
  -- Combine `r_floor ≤ r_Ψ ≤ R_ceil` to conclude `spatialProj4 (γ s) ∈ exhaustShell3 S₀ N_trap`.
  intro s hs
  have hqQ : spatialProj4 (γ s) ∈ S₀.Q := hγ_mem s hs
  obtain ⟨_, hright⟩ := euclidNorm3_Ψ₃_inv_gt_one_of_mem_Q S₀ hqQ
  refine ⟨S₀.Ψ₃_inv (spatialProj4 (γ s)), ?_, hright⟩
  have hle1 : innerShellRadius N_trap ≤ r_Ψ (spatialProj4 (γ s)) :=
    le_trans hin_le_floor (hinner_bound s hs)
  have hle2 : r_Ψ (spatialProj4 (γ s)) ≤ outerShellRadius N_trap :=
    le_trans (houter_bound s hs) hceil_le_out
  have hin_pos : 0 < innerShellRadius N_trap :=
    lt_trans zero_lt_one (innerShellRadius_gt_one N_trap)
  have hsq : (r_Ψ (spatialProj4 (γ s))) ^ 2 =
      euclidNormSq3 (S₀.Ψ₃_inv (spatialProj4 (γ s))) := sq_euclidNorm3 _
  exact ⟨by nlinarith, by nlinarith⟩

/-! ### 4. Global complete smooth `2π`-periodic outer Killing flow -/

/-- **Global `2π`-Periodic Outer Killing Flow**:
any smooth `T`-commuting Killing vector field `Z` on `S.toExterior.exteriorDomain` agreeing with
`G.Z` on `stationaryCylinder4 G.W_ext` integrates to a complete smooth effective `2π`-periodic
Killing flow `Φ : ℝ → Vec4 → Vec4` on `S.toExterior.exteriorDomain` agreeing with `G.Φ` on
`stationaryCylinder4 G.W_ext`. -/
theorem exists_outer_periodic_killing_flow4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (G : GlobalErgoregionKillingExtension4 S.toExterior)
    {Z : VecField4}
    (hZ_kill : IsKillingField4 Z S.toExterior.g S.toExterior.exteriorDomain)
    (hZ_comm : ∀ x ∈ S.toExterior.exteriorDomain, lieBracket4 stationaryVec4 Z x = 0)
    (hZ_agree : ∀ x ∈ stationaryCylinder4 G.W_ext, Z x = G.Z x) :
    ∃ Φ : ℝ → Vec4 → Vec4,
      IsEffectivePeriodicKillingFlow4 Z Φ S.toExterior.g S.toExterior.exteriorDomain ∧
      ∀ θ : ℝ, ∀ x ∈ stationaryCylinder4 G.W_ext, Φ θ x = G.Φ θ x := by
  classical
  let S₀ := S.toExterior
  let E : Set Vec4 := S₀.exteriorDomain
  have hQ_open : IsOpen S₀.Q := S₀.isOpen_Q
  have hE_open : IsOpen E := isOpen_stationaryCylinder4 hQ_open
  have hE_conn : IsConnected E := isConnected_exteriorDomain4 S₀
  have hE_sub_Ω : E ⊆ stationaryCylinder4 S₀.Ω₃ := fun _ hx => S₀.Q_sub_Ω₃ hx
  have hgΩ : IsSmoothLorentzianMetric4 S₀.g (stationaryCylinder4 S₀.Ω₃) :=
    S₀.vacuum.toIsSmoothLorentzianMetric4
  have hgE : IsSmoothLorentzianMetric4 S₀.g E :=
    ⟨hE_open, fun μ ν => (hgΩ.smooth μ ν).mono hE_sub_Ω,
     fun x hx => hgΩ.lorentzian x (hE_sub_Ω hx)⟩
  have hZ_time : ∀ q ∈ S₀.Q, ∀ t : ℝ,
      Z (spacetimePoint4 t q) = Z (spacetimePoint4 0 q) := fun q hq t =>
    vecField_spacetimePoint4_eq_of_commutes_stationary hQ_open
      (fun μ => (hZ_kill.smooth μ).of_le (by simp)) hZ_comm hq t
  have hZ_cd1 : ContDiffOn ℝ 1 Z E :=
    contDiffOn_pi.mpr fun μ => (hZ_kill.smooth μ).of_le (by simp)
  -- For each `k : ℕ`, choose a trapping shell `N_trap k` for initial shell `k` and horizon `k + 1`,
  -- then a global stationary cutoff flow `(V₁_k, Z_cut_k, Φ_cut_k)` agreeing with `Z` on `V₁_k`.
  have htrap_ex : ∀ k : ℕ,
      ∃ N_k : ℕ,
        exhaustShell3 S₀ k ⊆ exhaustShell3 S₀ N_k ∧
        ∀ (γ : ℝ → Vec4) (a b : ℝ),
          -((k : ℝ) + 1) ≤ a → a ≤ 0 → 0 ≤ b → b ≤ (k : ℝ) + 1 →
          spatialProj4 (γ 0) ∈ exhaustShell3 S₀ k →
          (∀ s ∈ Icc a b, γ s ∈ E) →
          (∀ s ∈ Icc a b, ∀ μ : Fin 4, HasDerivAt (fun τ => γ τ μ) (Z (γ s) μ) s) →
          ∀ s ∈ Icc a b, spatialProj4 (γ s) ∈ exhaustShell3 S₀ N_k := fun k =>
    killing_trajectory_trapped_in_shell4 S G hZ_kill hZ_comm hZ_agree
      (isCompact_exhaustShell3 S₀ k) (exhaustShell3_sub_Q S₀ k) (by positivity)
  let N_trap : ℕ → ℕ := fun k => Classical.choose (htrap_ex k)
  have hN_trap_spec : ∀ k : ℕ,
      exhaustShell3 S₀ k ⊆ exhaustShell3 S₀ (N_trap k) ∧
      ∀ (γ : ℝ → Vec4) (a b : ℝ),
        -((k : ℝ) + 1) ≤ a → a ≤ 0 → 0 ≤ b → b ≤ (k : ℝ) + 1 →
        spatialProj4 (γ 0) ∈ exhaustShell3 S₀ k →
        (∀ s ∈ Icc a b, γ s ∈ E) →
        (∀ s ∈ Icc a b, ∀ μ : Fin 4, HasDerivAt (fun τ => γ τ μ) (Z (γ s) μ) s) →
        ∀ s ∈ Icc a b, spatialProj4 (γ s) ∈ exhaustShell3 S₀ (N_trap k) :=
    fun k => Classical.choose_spec (htrap_ex k)
  have hcut_ex : ∀ k : ℕ,
      ∃ (V₁ : Set Vec3) (Z_cut : VecField4) (Φ_cut : ℝ → Vec4 → Vec4),
        IsOpen V₁ ∧ exhaustShell3 S₀ (N_trap k) ⊆ V₁ ∧ V₁ ⊆ S₀.Q ∧
        ContDiff ℝ (⊤ : ℕ∞) Z_cut ∧
        (∀ s : ℝ, ∀ x : Vec4, Z_cut (stationaryFlow4 s x) = Z_cut x) ∧
        (∀ x ∈ stationaryCylinder4 V₁, Z_cut x = Z x) ∧
        ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => Φ_cut p.1 p.2) ∧
        (∀ x : Vec4, Φ_cut 0 x = x) ∧
        (∀ θ₁ θ₂ : ℝ, ∀ x : Vec4, Φ_cut (θ₁ + θ₂) x = Φ_cut θ₁ (Φ_cut θ₂ x)) ∧
        (∀ θ s : ℝ, ∀ x : Vec4, Φ_cut θ (stationaryFlow4 s x) = stationaryFlow4 s (Φ_cut θ x)) ∧
        (∀ θ : ℝ, ∀ x : Vec4, ∀ μ : Fin 4,
          HasDerivAt (fun τ => Φ_cut τ x μ) (Z_cut (Φ_cut θ x) μ) θ) := fun k =>
    exists_global_stationary_cutoff_flow4 hQ_open
      (isCompact_exhaustShell3 S₀ (N_trap k)) (exhaustShell3_sub_Q S₀ (N_trap k))
      hZ_kill.smooth hZ_time
  let V₁_k : ℕ → Set Vec3 := fun k => Classical.choose (hcut_ex k)
  let Z_cut_k : ℕ → VecField4 := fun k => Classical.choose (Classical.choose_spec (hcut_ex k))
  let Φ_cut_k : ℕ → ℝ → Vec4 → Vec4 := fun k =>
    Classical.choose (Classical.choose_spec (Classical.choose_spec (hcut_ex k)))
  have hcut_spec : ∀ k : ℕ,
      IsOpen (V₁_k k) ∧ exhaustShell3 S₀ (N_trap k) ⊆ V₁_k k ∧ V₁_k k ⊆ S₀.Q ∧
      ContDiff ℝ (⊤ : ℕ∞) (Z_cut_k k) ∧
      (∀ s : ℝ, ∀ x : Vec4, Z_cut_k k (stationaryFlow4 s x) = Z_cut_k k x) ∧
      (∀ x ∈ stationaryCylinder4 (V₁_k k), Z_cut_k k x = Z x) ∧
      ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => Φ_cut_k k p.1 p.2) ∧
      (∀ x : Vec4, Φ_cut_k k 0 x = x) ∧
      (∀ θ₁ θ₂ : ℝ, ∀ x : Vec4, Φ_cut_k k (θ₁ + θ₂) x = Φ_cut_k k θ₁ (Φ_cut_k k θ₂ x)) ∧
      (∀ θ s : ℝ, ∀ x : Vec4,
        Φ_cut_k k θ (stationaryFlow4 s x) = stationaryFlow4 s (Φ_cut_k k θ x)) ∧
      (∀ θ : ℝ, ∀ x : Vec4, ∀ μ : Fin 4,
        HasDerivAt (fun τ => Φ_cut_k k τ x μ) (Z_cut_k k (Φ_cut_k k θ x) μ) θ) :=
    fun k => Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hcut_ex k)))
  -- Key trapping consequence: for `spatialProj4 x₀ ∈ exhaustShell3 S₀ k` and `|θ| ≤ k + 1`,
  -- `Φ_cut_k k τ x₀` stays in `stationaryCylinder4 (V₁_k k)` throughout `[min 0 θ, max 0 θ]`
  -- (and in `stationaryCylinder4 (exhaustShell3 S₀ (N_trap k))`).
  have hcut_stays_in_V₁ : ∀ (k : ℕ) {x₀ : Vec4} {a b : ℝ},
      -((k : ℝ) + 1) ≤ a → a ≤ 0 → 0 ≤ b → b ≤ (k : ℝ) + 1 →
      spatialProj4 x₀ ∈ exhaustShell3 S₀ k →
      (∀ τ ∈ Icc a b, Φ_cut_k k τ x₀ ∈ stationaryCylinder4 (V₁_k k)) ∧
      (∀ τ ∈ Icc a b, spatialProj4 (Φ_cut_k k τ x₀) ∈ exhaustShell3 S₀ (N_trap k)) := by
    intro k x₀ a b ha_ge ha_le0 hb_ge0 hb_le hx₀_k
    obtain ⟨hV₁_open, hshell_V₁, hV₁_Q, _, _, hZcut_eq, hΦ_cd, hΦ_zero, _, _, hΦ_ode⟩ :=
      hcut_spec k
    have hUV₁_open : IsOpen (stationaryCylinder4 (V₁_k k)) := isOpen_stationaryCylinder4 hV₁_open
    have hshell_closed : IsClosed (exhaustShell3 S₀ (N_trap k)) :=
      (isCompact_exhaustShell3 S₀ (N_trap k)).isClosed
    have hx₀_V₁ : x₀ ∈ stationaryCylinder4 (V₁_k k) :=
      hshell_V₁ ((hN_trap_spec k).1 hx₀_k)
    have hγ_cont : Continuous (fun τ : ℝ => Φ_cut_k k τ x₀) :=
      hΦ_cd.continuous.comp (continuous_id.prodMk continuous_const)
    have hsp_cont : Continuous (fun τ : ℝ => spatialProj4 (Φ_cut_k k τ x₀)) :=
      contDiff_spatialProj4.continuous.comp hγ_cont
    -- Forward interval `[0, b]`:
    have hfwd : ∀ τ ∈ Icc 0 b, Φ_cut_k k τ x₀ ∈ stationaryCylinder4 (V₁_k k) := by
      by_contra hnot
      push Not at hnot
      obtain ⟨t_bad, ht_bad_Icc, ht_bad_out⟩ := hnot
      let B_out : Set ℝ := Icc 0 b ∩ (fun τ => Φ_cut_k k τ x₀) ⁻¹' (stationaryCylinder4 (V₁_k k))ᶜ
      have hB_closed : IsClosed B_out :=
        isClosed_Icc.inter (hUV₁_open.isClosed_compl.preimage hγ_cont)
      have hB_ne : B_out.Nonempty := ⟨t_bad, ht_bad_Icc, ht_bad_out⟩
      have hB_bdd : BddBelow B_out := ⟨0, fun _ h => h.1.1⟩
      let s_star : ℝ := sInf B_out
      have hs_mem : s_star ∈ B_out := hB_closed.csInf_mem hB_ne hB_bdd
      have hs_pos : 0 < s_star := lt_of_le_of_ne hs_mem.1.1 fun heq =>
        hs_mem.2 (by dsimp; rw [← heq, hΦ_zero]; exact hx₀_V₁)
      have hs_not_shell : spatialProj4 (Φ_cut_k k s_star x₀) ∉ exhaustShell3 S₀ (N_trap k) :=
        fun hin => hs_mem.2 (hshell_V₁ hin)
      have hev_out : ∀ᶠ τ in nhds s_star,
          spatialProj4 (Φ_cut_k k τ x₀) ∉ exhaustShell3 S₀ (N_trap k) :=
        hsp_cont.continuousAt.preimage_mem_nhds (hshell_closed.isOpen_compl.mem_nhds hs_not_shell)
      obtain ⟨δ, hδ_pos, hδ_out⟩ := Metric.eventually_nhds_iff.mp hev_out
      let s₁ : ℝ := s_star - min (s_star / 2) (δ / 2)
      have hs₁_ge0 : 0 ≤ s₁ := by
        have : min (s_star / 2) (δ / 2) ≤ s_star / 2 := min_le_left _ _
        dsimp [s₁]; linarith
      have hs₁_lt : s₁ < s_star := by
        have : 0 < min (s_star / 2) (δ / 2) := lt_min (half_pos hs_pos) (half_pos hδ_pos)
        dsimp [s₁]; linarith
      have hs₁_dist : dist s₁ s_star < δ := by
        have hpos : 0 < min (s_star / 2) (δ / 2) := lt_min (half_pos hs_pos) (half_pos hδ_pos)
        have hle : min (s_star / 2) (δ / 2) ≤ δ / 2 := min_le_right _ _
        rw [Real.dist_eq, show s₁ - s_star = -min (s_star / 2) (δ / 2) by dsimp [s₁]; ring,
            abs_neg, abs_of_pos hpos]
        linarith
      have hs₁_in_V₁ : ∀ τ ∈ Icc 0 s₁, Φ_cut_k k τ x₀ ∈ stationaryCylinder4 (V₁_k k) := by
        intro τ hτ
        by_contra hout
        have hτ_B : τ ∈ B_out := ⟨⟨hτ.1, le_trans hτ.2 (le_trans (le_of_lt hs₁_lt) hs_mem.1.2)⟩, hout⟩
        have : s_star ≤ τ := csInf_le hB_bdd hτ_B
        linarith [hτ.2]
      have hs₁_in_E : ∀ τ ∈ Icc 0 s₁, Φ_cut_k k τ x₀ ∈ E :=
        fun τ hτ => hV₁_Q (hs₁_in_V₁ τ hτ)
      have hs₁_ode : ∀ τ ∈ Icc 0 s₁, ∀ μ : Fin 4,
          HasDerivAt (fun u => Φ_cut_k k u x₀ μ) (Z (Φ_cut_k k τ x₀) μ) τ := by
        intro τ hτ μ
        rw [← hZcut_eq _ (hs₁_in_V₁ τ hτ)]
        exact hΦ_ode τ x₀ μ
      have htrapped := (hN_trap_spec k).2 (fun τ => Φ_cut_k k τ x₀) 0 s₁
        (by linarith) le_rfl hs₁_ge0 (le_trans (le_of_lt hs₁_lt) (le_trans hs_mem.1.2 hb_le))
        (by rw [hΦ_zero]; exact hx₀_k) hs₁_in_E hs₁_ode s₁ ⟨hs₁_ge0, le_rfl⟩
      exact hδ_out hs₁_dist htrapped
    -- Backward interval `[a, 0]`:
    have hbwd : ∀ τ ∈ Icc a 0, Φ_cut_k k τ x₀ ∈ stationaryCylinder4 (V₁_k k) := by
      by_contra hnot
      push Not at hnot
      obtain ⟨t_bad, ht_bad_Icc, ht_bad_out⟩ := hnot
      let B_out : Set ℝ := Icc a 0 ∩ (fun τ => Φ_cut_k k τ x₀) ⁻¹' (stationaryCylinder4 (V₁_k k))ᶜ
      have hB_closed : IsClosed B_out :=
        isClosed_Icc.inter (hUV₁_open.isClosed_compl.preimage hγ_cont)
      have hB_ne : B_out.Nonempty := ⟨t_bad, ht_bad_Icc, ht_bad_out⟩
      have hB_bdd : BddAbove B_out := ⟨0, fun _ h => h.1.2⟩
      let s_star : ℝ := sSup B_out
      have hs_mem : s_star ∈ B_out := hB_closed.csSup_mem hB_ne hB_bdd
      have hs_neg : s_star < 0 := lt_of_le_of_ne hs_mem.1.2 fun heq =>
        hs_mem.2 (by dsimp; rw [heq, hΦ_zero]; exact hx₀_V₁)
      have hs_not_shell : spatialProj4 (Φ_cut_k k s_star x₀) ∉ exhaustShell3 S₀ (N_trap k) :=
        fun hin => hs_mem.2 (hshell_V₁ hin)
      have hev_out : ∀ᶠ τ in nhds s_star,
          spatialProj4 (Φ_cut_k k τ x₀) ∉ exhaustShell3 S₀ (N_trap k) :=
        hsp_cont.continuousAt.preimage_mem_nhds (hshell_closed.isOpen_compl.mem_nhds hs_not_shell)
      obtain ⟨δ, hδ_pos, hδ_out⟩ := Metric.eventually_nhds_iff.mp hev_out
      let s₁ : ℝ := s_star + min ((-s_star) / 2) (δ / 2)
      have hs₁_le0 : s₁ ≤ 0 := by
        have : min ((-s_star) / 2) (δ / 2) ≤ (-s_star) / 2 := min_le_left _ _
        dsimp [s₁]; linarith
      have hs₁_gt : s_star < s₁ := by
        have : 0 < min ((-s_star) / 2) (δ / 2) := lt_min (by linarith) (half_pos hδ_pos)
        dsimp [s₁]; linarith
      have hs₁_dist : dist s₁ s_star < δ := by
        have hpos : 0 < min ((-s_star) / 2) (δ / 2) := lt_min (by linarith) (half_pos hδ_pos)
        have hle : min ((-s_star) / 2) (δ / 2) ≤ δ / 2 := min_le_right _ _
        rw [Real.dist_eq, show s₁ - s_star = min ((-s_star) / 2) (δ / 2) by dsimp [s₁]; ring,
            abs_of_pos hpos]
        linarith
      have hs₁_in_V₁ : ∀ τ ∈ Icc s₁ 0, Φ_cut_k k τ x₀ ∈ stationaryCylinder4 (V₁_k k) := by
        intro τ hτ
        by_contra hout
        have hτ_B : τ ∈ B_out := ⟨⟨le_trans hs_mem.1.1 (le_trans (le_of_lt hs₁_gt) hτ.1), hτ.2⟩, hout⟩
        have : τ ≤ s_star := le_csSup hB_bdd hτ_B
        linarith [hτ.1]
      have hs₁_in_E : ∀ τ ∈ Icc s₁ 0, Φ_cut_k k τ x₀ ∈ E :=
        fun τ hτ => hV₁_Q (hs₁_in_V₁ τ hτ)
      have hs₁_ode : ∀ τ ∈ Icc s₁ 0, ∀ μ : Fin 4,
          HasDerivAt (fun u => Φ_cut_k k u x₀ μ) (Z (Φ_cut_k k τ x₀) μ) τ := by
        intro τ hτ μ
        rw [← hZcut_eq _ (hs₁_in_V₁ τ hτ)]
        exact hΦ_ode τ x₀ μ
      have htrapped := (hN_trap_spec k).2 (fun τ => Φ_cut_k k τ x₀) s₁ 0
        (le_trans ha_ge (le_trans hs_mem.1.1 (le_of_lt hs₁_gt))) hs₁_le0 le_rfl (by positivity)
        (by rw [hΦ_zero]; exact hx₀_k) hs₁_in_E hs₁_ode s₁ ⟨le_rfl, hs₁_le0⟩
      exact hδ_out hs₁_dist htrapped
    have hall_V₁ : ∀ τ ∈ Icc a b, Φ_cut_k k τ x₀ ∈ stationaryCylinder4 (V₁_k k) := by
      intro τ hτ
      rcases le_total 0 τ with h0 | h0
      · exact hfwd τ ⟨h0, hτ.2⟩
      · exact hbwd τ ⟨hτ.1, h0⟩
    refine ⟨hall_V₁, ?_⟩
    exact (hN_trap_spec k).2 (fun τ => Φ_cut_k k τ x₀) a b ha_ge ha_le0 hb_ge0 hb_le
      (by rw [hΦ_zero]; exact hx₀_k) (fun τ hτ => hV₁_Q (hall_V₁ τ hτ))
      (fun τ hτ μ => by rw [← hZcut_eq _ (hall_V₁ τ hτ)]; exact hΦ_ode τ x₀ μ)
  -- Coherence: any two admissible indices `k₁, k₂` produce the exact same value `Φ_cut_k kᵢ θ x₀`.
  have hcut_coherent : ∀ {k₁ k₂ : ℕ} {θ : ℝ} {x₀ : Vec4},
      spatialProj4 x₀ ∈ exhaustShell3 S₀ k₁ → |θ| ≤ (k₁ : ℝ) + 1 →
      spatialProj4 x₀ ∈ exhaustShell3 S₀ k₂ → |θ| ≤ (k₂ : ℝ) + 1 →
      Φ_cut_k k₁ θ x₀ = Φ_cut_k k₂ θ x₀ := by
    intro k₁ k₂ θ x₀ hx₁ hθ₁ hx₂ hθ₂
    let a : ℝ := min 0 θ
    let b : ℝ := max 0 θ
    have ha_le0 : a ≤ 0 := min_le_left 0 θ
    have hb_ge0 : 0 ≤ b := le_max_left 0 θ
    have h0_ab : (0 : ℝ) ∈ Icc a b := ⟨ha_le0, hb_ge0⟩
    have hθ_ab : θ ∈ Icc a b := ⟨min_le_right 0 θ, le_max_right 0 θ⟩
    obtain ⟨habs1_l, habs1_r⟩ := abs_le.mp hθ₁
    obtain ⟨habs2_l, habs2_r⟩ := abs_le.mp hθ₂
    have hk1_nn : (0 : ℝ) ≤ (k₁ : ℝ) + 1 := by positivity
    have hk2_nn : (0 : ℝ) ≤ (k₂ : ℝ) + 1 := by positivity
    have ha1 : -((k₁ : ℝ) + 1) ≤ a := le_min (by linarith) habs1_l
    have hb1 : b ≤ (k₁ : ℝ) + 1 := max_le hk1_nn habs1_r
    have ha2 : -((k₂ : ℝ) + 1) ≤ a := le_min (by linarith) habs2_l
    have hb2 : b ≤ (k₂ : ℝ) + 1 := max_le hk2_nn habs2_r
    have hstay1 := (hcut_stays_in_V₁ k₁ ha1 ha_le0 hb_ge0 hb1 hx₁).1
    have hstay2 := (hcut_stays_in_V₁ k₂ ha2 ha_le0 hb_ge0 hb2 hx₂).1
    obtain ⟨_, _, hV₁1_Q, _, _, hZ1_eq, _, hΦ1_zero, _, _, hΦ1_ode⟩ := hcut_spec k₁
    obtain ⟨_, _, hV₁2_Q, _, _, hZ2_eq, _, hΦ2_zero, _, _, hΦ2_ode⟩ := hcut_spec k₂
    exact ode_unique_on_Icc hE_open hZ_cd1 h0_ab
      (fun τ hτ => hV₁1_Q (hstay1 τ hτ))
      (fun τ hτ => hV₁2_Q (hstay2 τ hτ))
      (fun τ hτ μ => by rw [← hZ1_eq _ (hstay1 τ hτ)]; exact hΦ1_ode τ x₀ μ)
      (fun τ hτ μ => by rw [← hZ2_eq _ (hstay2 τ hτ)]; exact hΦ2_ode τ x₀ μ)
      (by rw [hΦ1_zero, hΦ2_zero]) θ hθ_ab
  -- Existence of an admissible index `k` for any `(θ, x)` with `x ∈ E` (and on neighborhoods).
  have hex_idx : ∀ (θ : ℝ) {x : Vec4}, x ∈ E →
      ∃ k : ℕ, spatialProj4 x ∈ exhaustShell3 S₀ k ∧ |θ| ≤ (k : ℝ) + 1 := by
    intro θ x hx
    obtain ⟨k₀, hk₀⟩ := exists_exhaustShell3_superset_of_compact S₀
      isCompact_singleton (Set.singleton_subset_iff.mpr hx)
    obtain ⟨k₁, hk₁⟩ := exists_nat_gt |θ|
    refine ⟨max k₀ k₁, exhaustShell3_mono S₀ (le_max_left k₀ k₁) (hk₀ rfl), ?_⟩
    have : (k₁ : ℝ) ≤ ((max k₀ k₁ : ℕ) : ℝ) := Nat.cast_le.mpr (le_max_right k₀ k₁)
    linarith
  let Φ : ℝ → Vec4 → Vec4 := fun θ x =>
    if hx : x ∈ E then
      Φ_cut_k (Classical.choose (hex_idx θ hx)) θ x
    else x
  have hΦ_eq_cut : ∀ (k : ℕ) (θ : ℝ) {x : Vec4} (hx : x ∈ E),
      spatialProj4 x ∈ exhaustShell3 S₀ k → |θ| ≤ (k : ℝ) + 1 →
      Φ θ x = Φ_cut_k k θ x := by
    intro k θ x hx hxk hθk
    simp only [Φ, hx, ↓reduceDIte]
    have hspec := Classical.choose_spec (hex_idx θ hx)
    exact hcut_coherent hspec.1 hspec.2 hxk hθk
  -- Local neighborhood representation of `Φ` by a single `Φ_cut_k k`.
  have hΦ_nhds_eq : ∀ (θ₀ : ℝ) {x₀ : Vec4} (hx₀ : x₀ ∈ E),
      ∃ (k : ℕ) (r₀ : ℝ), 0 < r₀ ∧
        closedBall (spatialProj4 x₀) r₀ ⊆ exhaustShell3 S₀ k ∧
        ball (spatialProj4 x₀) r₀ ⊆ S₀.Q ∧
        |θ₀| + 1 ≤ (k : ℝ) + 1 ∧
        ∀ θ ∈ Ioo (θ₀ - 1) (θ₀ + 1),
          ∀ x ∈ stationaryCylinder4 (ball (spatialProj4 x₀) r₀),
            Φ θ x = Φ_cut_k k θ x := by
    intro θ₀ x₀ hx₀
    obtain ⟨R, hR_pos, hR_sub⟩ := Metric.isOpen_iff.mp hQ_open (spatialProj4 x₀) hx₀
    let r₀ : ℝ := R / 2
    have hr₀_pos : 0 < r₀ := half_pos hR_pos
    have hcb_Q : closedBall (spatialProj4 x₀) r₀ ⊆ S₀.Q :=
      (closedBall_subset_ball (half_lt_self hR_pos)).trans hR_sub
    obtain ⟨k₀, hk₀⟩ := exists_exhaustShell3_superset_of_compact S₀
      (isCompact_closedBall _ r₀) hcb_Q
    obtain ⟨k₁, hk₁⟩ := exists_nat_gt |θ₀|
    let k : ℕ := max k₀ k₁
    have hcb_k : closedBall (spatialProj4 x₀) r₀ ⊆ exhaustShell3 S₀ k :=
      hk₀.trans (exhaustShell3_mono S₀ (le_max_left k₀ k₁))
    have hθ₀_le : |θ₀| + 1 ≤ (k : ℝ) + 1 := by
      have : (k₁ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (le_max_right k₀ k₁)
      linarith
    refine ⟨k, r₀, hr₀_pos, hcb_k, ball_subset_closedBall.trans hcb_Q, hθ₀_le, ?_⟩
    intro θ hθ x hx_ball
    have hx_E : x ∈ E := (ball_subset_closedBall.trans hcb_Q) hx_ball
    have hxk : spatialProj4 x ∈ exhaustShell3 S₀ k := hcb_k (ball_subset_closedBall hx_ball)
    have hθ_abs : |θ| ≤ (k : ℝ) + 1 := by
      have hθ_l : θ₀ - 1 < θ := hθ.1
      have hθ_r : θ < θ₀ + 1 := hθ.2
      have h1 : |θ - θ₀| < 1 := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
      have h2 : |θ| ≤ |θ - θ₀| + |θ₀| := by
        simpa [sub_add_cancel] using abs_add_le (θ - θ₀) θ₀
      linarith
    exact hΦ_eq_cut k θ hx_E hxk hθ_abs
  -- Verify `flow_maps`, `flow_zero`, `flow_add`, `flow_stationary`, `flow_smooth`, `flow_generator`.
  have hΦ_maps : ∀ θ : ℝ, ∀ x ∈ E, Φ θ x ∈ E := by
    intro θ x hx
    obtain ⟨k, hxk, hθk⟩ := hex_idx θ hx
    rw [hΦ_eq_cut k θ hx hxk hθk]
    obtain ⟨habs_l, habs_r⟩ := abs_le.mp hθk
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
    have hstay := (hcut_stays_in_V₁ k (a := min 0 θ) (b := max 0 θ)
      (le_min (by linarith) habs_l) (min_le_left 0 θ)
      (le_max_left 0 θ) (max_le hk_nn habs_r) hxk).1 θ
      ⟨min_le_right 0 θ, le_max_right 0 θ⟩
    exact (hcut_spec k).2.2.1 hstay
  have hΦ_zero : ∀ x ∈ E, Φ 0 x = x := by
    intro x hx
    obtain ⟨k, hxk, h0k⟩ := hex_idx 0 hx
    rw [hΦ_eq_cut k 0 hx hxk h0k, (hcut_spec k).2.2.2.2.2.2.2.1]
  have hΦ_stationary : ∀ θ s : ℝ, ∀ x ∈ E,
      Φ θ (stationaryFlow4 s x) = stationaryFlow4 s (Φ θ x) := by
    intro θ s x hx
    have hsp : spatialProj4 (stationaryFlow4 s x) = spatialProj4 x := by
      ext i; simp [stationaryFlow4, spacetimePoint4, spatialProj4]
    have hxs : stationaryFlow4 s x ∈ E := by change spatialProj4 _ ∈ S₀.Q; rwa [hsp]
    obtain ⟨k, hxk, hθk⟩ := hex_idx θ hx
    have hxsk : spatialProj4 (stationaryFlow4 s x) ∈ exhaustShell3 S₀ k := by rwa [hsp]
    rw [hΦ_eq_cut k θ hxs hxsk hθk, hΦ_eq_cut k θ hx hxk hθk,
        (hcut_spec k).2.2.2.2.2.2.2.2.2.1]
  have hΦ_add : ∀ θ₁ θ₂ : ℝ, ∀ x ∈ E, Φ (θ₁ + θ₂) x = Φ θ₁ (Φ θ₂ x) := by
    intro θ₁ θ₂ x hx
    have hy : Φ θ₂ x ∈ E := hΦ_maps θ₂ x hx
    obtain ⟨k_x, hkx, hθx⟩ := hex_idx (|θ₁| + |θ₂|) hx
    obtain ⟨k_y, hky, _⟩ := hex_idx 0 hy
    let k : ℕ := max k_x k_y
    have hxk : spatialProj4 x ∈ exhaustShell3 S₀ k :=
      exhaustShell3_mono S₀ (le_max_left k_x k_y) hkx
    have hyk : spatialProj4 (Φ θ₂ x) ∈ exhaustShell3 S₀ k :=
      exhaustShell3_mono S₀ (le_max_right k_x k_y) hky
    have hsum_le : |θ₁| + |θ₂| ≤ (k : ℝ) + 1 := by
      have h1 : |(|θ₁| + |θ₂|)| = |θ₁| + |θ₂| := abs_of_nonneg (by positivity)
      have h2 : (k_x : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (le_max_left k_x k_y)
      linarith
    have h12_le : |θ₁ + θ₂| ≤ (k : ℝ) + 1 := (abs_add_le θ₁ θ₂).trans hsum_le
    have h1_le : |θ₁| ≤ (k : ℝ) + 1 := by linarith [abs_nonneg θ₂]
    have h2_le : |θ₂| ≤ (k : ℝ) + 1 := by linarith [abs_nonneg θ₁]
    rw [hΦ_eq_cut k (θ₁ + θ₂) hx hxk h12_le,
        hΦ_eq_cut k θ₁ hy hyk h1_le,
        hΦ_eq_cut k θ₂ hx hxk h2_le,
        (hcut_spec k).2.2.2.2.2.2.2.2.1]
  have hΦ_smooth : ∀ μ : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => Φ p.1 p.2 μ) (Set.univ ×ˢ E) := by
    intro μ
    refine contDiffOn_of_locally_contDiffOn fun p hp => ?_
    obtain ⟨k, r₀, hr₀_pos, _, _hball_Q, _, heq_on⟩ := hΦ_nhds_eq p.1 hp.2
    let U_loc : Set (ℝ × Vec4) :=
      Ioo (p.1 - 1) (p.1 + 1) ×ˢ stationaryCylinder4 (ball (spatialProj4 p.2) r₀)
    have hU_loc_open : IsOpen U_loc :=
      isOpen_Ioo.prod (isOpen_stationaryCylinder4 isOpen_ball)
    have hp_U : p ∈ U_loc :=
      ⟨⟨by linarith, by linarith⟩, mem_ball_self hr₀_pos⟩
    have hcut_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × Vec4 => Φ_cut_k k q.1 q.2 μ)
        ((Set.univ ×ˢ E) ∩ U_loc) :=
      ((coordCLM4 μ).contDiff.comp (hcut_spec k).2.2.2.2.2.2.1).contDiffOn
    refine ⟨U_loc, hU_loc_open, hp_U, hcut_cd.congr fun q hq => ?_⟩
    exact congr_fun (heq_on q.1 hq.2.1 q.2 hq.2.2) μ
  have hΦ_gen : ∀ x ∈ E, ∀ μ : Fin 4, deriv (fun θ => Φ θ x μ) 0 = Z x μ := by
    intro x hx μ
    obtain ⟨k, r₀, hr₀_pos, hcb_k, _, _, heq_on⟩ := hΦ_nhds_eq 0 hx
    have hev : (fun θ : ℝ => Φ θ x μ) =ᶠ[nhds (0 : ℝ)] (fun θ : ℝ => Φ_cut_k k θ x μ) := by
      filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) - 1 < 0)
        (by norm_num : (0 : ℝ) < 0 + 1)] with θ hθ
      exact congr_fun (heq_on θ hθ x (mem_ball_self hr₀_pos)) μ
    rw [hev.deriv_eq]
    have hx_V₁ : x ∈ stationaryCylinder4 (V₁_k k) :=
      (hcut_spec k).2.1 ((hN_trap_spec k).1 (hcb_k (mem_closedBall_self (le_of_lt hr₀_pos))))
    have hd := (hcut_spec k).2.2.2.2.2.2.2.2.2.2 0 x μ
    rw [(hcut_spec k).2.2.2.2.2.2.2.1, (hcut_spec k).2.2.2.2.2.1 x hx_V₁] at hd
    exact hd.deriv
  -- Agreement with `G.Φ` on `stationaryCylinder4 G.W_ext`:
  have hΦ_agree_W : ∀ θ : ℝ, ∀ x ∈ stationaryCylinder4 G.W_ext, Φ θ x = G.Φ θ x := by
    intro θ x hxW
    have hxE : x ∈ E := G.W_ext_sub_Q hxW
    obtain ⟨k, hxk, hθk⟩ := hex_idx θ hxE
    rw [hΦ_eq_cut k θ hxE hxk hθk]
    let a : ℝ := min 0 θ
    let b : ℝ := max 0 θ
    have ha_le0 : a ≤ 0 := min_le_left 0 θ
    have hb_ge0 : 0 ≤ b := le_max_left 0 θ
    have h0_ab : (0 : ℝ) ∈ Icc a b := ⟨ha_le0, hb_ge0⟩
    have hθ_ab : θ ∈ Icc a b := ⟨min_le_right 0 θ, le_max_right 0 θ⟩
    obtain ⟨habs_l, habs_r⟩ := abs_le.mp hθk
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
    have hstay := (hcut_stays_in_V₁ k (le_min (by linarith) habs_l) ha_le0
      hb_ge0 (max_le hk_nn habs_r) hxk).1
    obtain ⟨_, _, hV₁_Q, _, _, hZcut_eq, _, hΦcut_zero, _, _, hΦcut_ode⟩ := hcut_spec k
    have hUW_open : IsOpen (stationaryCylinder4 G.W_ext) :=
      isOpen_stationaryCylinder4 G.W_ext_open
    exact ode_unique_on_Icc hE_open hZ_cd1 h0_ab
      (fun τ hτ => hV₁_Q (hstay τ hτ))
      (fun τ _ => G.W_ext_sub_Q (G.periodic_flow.flow_maps τ x hxW))
      (fun τ hτ μ => by rw [← hZcut_eq _ (hstay τ hτ)]; exact hΦcut_ode τ x μ)
      (fun τ _ μ => by
        rw [hZ_agree _ (G.periodic_flow.flow_maps τ x hxW)]
        exact G.periodic_flow.toIsPeriodicKillingFlow4.hasDerivAt_flow hUW_open hxW τ μ)
      (by rw [hΦcut_zero, G.periodic_flow.flow_zero x hxW]) θ hθ_ab
  -- Global `2π`-periodicity `Φ (2π) = id` on connected `E` via Lorentzian isometry rigidity:
  have hΦ_period : ∀ x ∈ E, Φ (2 * Real.pi) x = x := by
    have h2pi_nn : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    -- First show `Φ (2 * Real.pi)` is a `C²` isometry of `(E, S₀.g)`.
    have hΦ2pi_cd : ∀ m : Fin 4, ContDiffOn ℝ 2 (fun x => Φ (2 * Real.pi) x m) E := fun m =>
      ((hΦ_smooth m).comp (contDiffOn_const.prodMk contDiffOn_id)
        (fun x hx => ⟨trivial, hx⟩)).of_le (by simp)
    have hΦ2pi_maps : MapsTo (Φ (2 * Real.pi)) E (stationaryCylinder4 S₀.Ω₃) :=
      fun x hx => hE_sub_Ω (hΦ_maps (2 * Real.pi) x hx)
    have hΦ2pi_iso : ∀ x₀ ∈ E, pullbackSym2_4 (Φ (2 * Real.pi)) S₀.g x₀ = S₀.g x₀ := by
      intro x₀ hx₀
      obtain ⟨k, r₀, hr₀_pos, hcb_k, hball_Q, h2pi_le_1, heq_on⟩ := hΦ_nhds_eq (2 * Real.pi) hx₀
      have h2pi_abs : |2 * Real.pi| ≤ (k : ℝ) + 1 := by linarith
      have hev_eq : Φ (2 * Real.pi) =ᶠ[nhds x₀] Φ_cut_k k (2 * Real.pi) := by
        have hopen_ball : IsOpen (stationaryCylinder4 (ball (spatialProj4 x₀) r₀)) :=
          isOpen_stationaryCylinder4 isOpen_ball
        filter_upwards [hopen_ball.mem_nhds (mem_ball_self hr₀_pos)] with y hy
        exact heq_on (2 * Real.pi) ⟨by linarith, by linarith⟩ y hy
      have hpb_eq : pullbackSym2_4 (Φ (2 * Real.pi)) S₀.g x₀ =
          pullbackSym2_4 (Φ_cut_k k (2 * Real.pi)) S₀.g x₀ := by
        ext a b
        simp only [pullbackSym2_4_apply, hev_eq.self_of_nhds]
        refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
        have hJm : jacobianMat4 (Φ (2 * Real.pi)) x₀ m a =
            jacobianMat4 (Φ_cut_k k (2 * Real.pi)) x₀ m a :=
          pderiv4_eq_of_eventuallyEq (hev_eq.mono fun y hy => congr_fun hy m) a
        have hJn : jacobianMat4 (Φ (2 * Real.pi)) x₀ n b =
            jacobianMat4 (Φ_cut_k k (2 * Real.pi)) x₀ n b :=
          pderiv4_eq_of_eventuallyEq (hev_eq.mono fun y hy => congr_fun hy n) b
        rw [hJm, hJn]
      rw [hpb_eq]
      obtain ⟨_habs_l, habs_r⟩ := abs_le.mp h2pi_abs
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
      have hstay := (hcut_stays_in_V₁ k (a := 0) (b := 2 * Real.pi)
        (by linarith) le_rfl h2pi_nn habs_r
        (hcb_k (mem_closedBall_self (le_of_lt hr₀_pos)))).1
      obtain ⟨hV₁_open, _, hV₁_Q, _, _, hZcut_eq, hΦcut_cd, hΦcut_zero, hΦcut_add, _, hΦcut_ode⟩ :=
        hcut_spec k
      have hUV₁_open : IsOpen (stationaryCylinder4 (V₁_k k)) := isOpen_stationaryCylinder4 hV₁_open
      have hkill_cut : ∀ y ∈ stationaryCylinder4 (V₁_k k), ∀ μ ν : Fin 4,
          lieDerivMetric4 (Z_cut_k k) S₀.g y μ ν = 0 := by
        intro y hy μ ν
        have hev_Z : Z_cut_k k =ᶠ[nhds y] Z := by
          filter_upwards [hUV₁_open.mem_nhds hy] with w hw
          exact hZcut_eq w hw
        have hlie_eq : lieDerivMetric4 (Z_cut_k k) S₀.g y μ ν =
            lieDerivMetric4 Z S₀.g y μ ν := by
          unfold lieDerivMetric4
          have hp_eq : ∀ ρ σ : Fin 4,
              pderiv4 ρ (fun w => Z_cut_k k w σ) y = pderiv4 ρ (fun w => Z w σ) y :=
            fun ρ σ => pderiv4_eq_of_eventuallyEq (hev_Z.mono fun w hw => congr_fun hw σ) ρ
          simp_rw [hev_Z.self_of_nhds, hp_eq]
        rw [hlie_eq]
        exact hZ_kill.killing y (hV₁_Q hy) μ ν
      exact pullbackSym2_4_eq_of_killing_trajectory4 hgΩ
        (fun y hy => hE_sub_Ω (hV₁_Q hy)) hΦcut_cd hΦcut_zero hΦcut_add hΦcut_ode
        hkill_cut h2pi_nn hstay
    -- Pick a basepoint `p₀ ∈ stationaryCylinder4 G.W_ext ⊆ E`, where `Φ (2π) = G.Φ (2π) = id`.
    obtain ⟨q₀, hq₀⟩ := G.W_ext_connected.nonempty
    let p₀ : Vec4 := spacetimePoint4 0 q₀
    have hp₀W : p₀ ∈ stationaryCylinder4 G.W_ext :=
      (mem_stationaryCylinder4_spacetimePoint4 G.W_ext 0 q₀).mpr hq₀
    have hp₀E : p₀ ∈ E := G.W_ext_sub_Q hp₀W
    have hUW_open : IsOpen (stationaryCylinder4 G.W_ext) :=
      isOpen_stationaryCylinder4 G.W_ext_open
    have hev_id : Φ (2 * Real.pi) =ᶠ[nhds p₀] (fun y : Vec4 => y) := by
      filter_upwards [hUW_open.mem_nhds hp₀W] with y hy
      rw [hΦ_agree_W (2 * Real.pi) y hy, G.periodic_flow.flow_period y hy]
    have hfix₀ : Φ (2 * Real.pi) p₀ = p₀ := hev_id.self_of_nhds
    have hjac₀ : jacobianMat4 (Φ (2 * Real.pi)) p₀ = 1 := by
      ext m b
      simp only [jacobianMat4, Matrix.of_apply, Matrix.one_apply]
      rw [pderiv4_eq_of_eventuallyEq (hev_id.mono fun y hy => congr_fun hy m), pderiv4_coord]
    exact isometry_eq_id_on_connected_of_fix_and_jacobian_one4 hgΩ
      hE_open hE_conn.isPreconnected hE_sub_Ω hΦ2pi_cd hΦ2pi_maps hΦ2pi_iso hp₀E hfix₀ hjac₀
  -- Effective period `0 < θ < 2π → ∃ x ∈ E, Φ θ x ≠ x`:
  have hΦ_eff : ∀ θ : ℝ, 0 < θ → θ < 2 * Real.pi → ∃ x ∈ E, Φ θ x ≠ x := by
    intro θ hθ_pos hθ_lt
    obtain ⟨x₁, hx₁W, hne⟩ := G.periodic_flow.effective_period θ hθ_pos hθ_lt
    refine ⟨x₁, G.W_ext_sub_Q hx₁W, ?_⟩
    rwa [hΦ_agree_W θ x₁ hx₁W]
  exact ⟨Φ,
    { killing := hZ_kill
      commutes_stationary := hZ_comm
      flow_smooth := hΦ_smooth
      flow_maps := hΦ_maps
      flow_zero := hΦ_zero
      flow_add := hΦ_add
      flow_stationary := hΦ_stationary
      flow_generator := hΦ_gen
      flow_period := hΦ_period
      effective_period := hΦ_eff },
    hΦ_agree_W⟩

end TruthMines.Results.SmoothExtremalKerrUniqueness.Internal
