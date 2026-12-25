module

public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import TruthMines.DegenerateErgoregionKillingExtension.ErgoregionOpticalBounds4

/-!
# Uniform Complete-Orbit Bounds and Euclidean-Arclength Null Geodesic Estimates under `NT`

Formalizes Section 3.2 (Lemma 3.3 and Proposition 3.4) of Radu (`arXiv:2609.23872v3`, pages 26–30)
for any smooth (`C^∞`, non-analytic) 4D stationary pure-vacuum exterior
`S : RotatingDegenerateVacuumExterior4` carrying `P : DegenerateCollarConvexityPackage4 S`:

1. **Polymorphic Cutoff ODE Flow, Endpoint Continuation & Compact-Box Sequential Limits**:
   Any `C^∞` autonomous ODE `z' = F(z)` on an open subset `U ⊆ (Fin d → ℝ)` admits a global
   `C^∞` cutoff flow agreeing with `F` near any compact subset `K ⊆ U`, yielding smooth
   continuation past finite endpoints trapped in `K` and global `ℝ`-solutions from sequences of
   increasing-interval trajectories trapped in nested compact boxes.
2. **Euclidean-Arclength `T`-Orthogonal Null Geodesic Continuation & Length Bound (Lemma 3.3)**:
   Using the flat background Euclidean metric `g_+ = δ_{μν}` on `E = ℝ × S.Q ⊆ ℝ⁴`, `T`-orthogonal
   null geodesics continue smoothly past finite endpoints over compact `K ⊆ S.Q`, and under
   `S.orthogonal_nontrapping` every `T`-orthogonal null pregeodesic projecting into `K` has
   Euclidean length uniformly bounded by `C_K < ∞`.
3. **Uniform Complete-Orbit `C¹` Bounds on `Z₃ / ρ` and `C⁰` Bounds on `d log ρ` (Proposition 3.4)**:
   Combining the Geroch quotient covariant derivative identities `(3.27)` and `(3.34)` with
   Lemma 3.3(ii) yields a uniform `(W, Z)`-independent constant `C̃_K ≥ 1` bounding `Z₃ / ρ`
   together with its coordinate and `h`-covariant first derivatives (`C¹` bound) and the components
   of `d log ρ` (`C⁰` bound `|∂_j ρ / ρ| ≤ C̃_K`) along every complete `Z`-orbit projecting into a
   compact subset `K ⊆ S.openErgoregion3`.
-/

@[expose] public section

noncomputable section

open Filter Function Finset Matrix Metric Set
open scoped ContDiff Topology

namespace TruthMines.DegenerateErgoregionKillingExtension

/-! ### 1. Polymorphic smooth compact cutoff flow and compact-box ODE limit on `Fin d → ℝ` -/

/-- Squared Euclidean norm `∑_{i : Fin d} (x i)²` on `Fin d → ℝ`. -/
def euclidSqFin (d : ℕ) (x : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, (x i) ^ 2

lemma euclidSqFin_nonneg (d : ℕ) (x : Fin d → ℝ) : 0 ≤ euclidSqFin d x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma contDiff_euclidSqFin_sub (d : ℕ) (c : Fin d → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : Fin d → ℝ => euclidSqFin d (x - c)) := by
  unfold euclidSqFin
  refine ContDiff.sum fun i _ => ?_
  have hpr : ContDiff ℝ (⊤ : ℕ∞) (fun x : Fin d → ℝ => x i) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).contDiff
  simpa only [Pi.sub_apply] using (hpr.sub contDiff_const).pow 2

private lemma iterate_comm_comp_fin {α : Type*} {f g : α → α}
    (hcomm : ∀ x, f (g x) = g (f x)) (n : ℕ) (x : α) :
    (f^[n]) ((g^[n]) x) = ((fun y => f (g y))^[n]) x := by
  have h_fn_g : ∀ m : ℕ, ∀ y : α, (f^[m]) (g y) = g ((f^[m]) y) := by
    intro m
    induction m with
    | zero => intro y; rfl
    | succ m ihm =>
      intro y; simp only [Function.iterate_succ_apply', ihm, hcomm]
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply', h_fn_g n, ih]

/-- Smooth compactly supported cutoff `χ : (Fin d → ℝ) → ℝ` equal to `1` on an open neighborhood
`V₁` of a compact set `K ⊆ U` (`U` open) and `0` outside a compact set `K_supp ⊆ U`. -/
lemma exists_smooth_compact_cutoff_fin {d : ℕ}
    {U K : Set (Fin d → ℝ)} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ (V₁ K_supp : Set (Fin d → ℝ)) (χ : (Fin d → ℝ) → ℝ),
      IsOpen V₁ ∧ IsCompact K_supp ∧ K ⊆ V₁ ∧ V₁ ⊆ K_supp ∧ K_supp ⊆ U ∧
      ContDiff ℝ (⊤ : ℕ∞) χ ∧
      (∀ x ∈ V₁, χ x = 1) ∧
      (∀ x, x ∉ K_supp → χ x = 0) := by
  have hrad : ∀ c : K, ∃ r > 0, ball (c : Fin d → ℝ) r ⊆ U :=
    fun c => Metric.isOpen_iff.mp hU c.1 (hKU c.2)
  choose r_c hr_c hball_c using hrad
  let R_c : K → ℝ := fun c => r_c c / 4
  have hR_c : ∀ c : K, 0 < R_c c := fun c => by dsimp [R_c]; linarith [hr_c c]
  have h2R_lt : ∀ c : K, 2 * R_c c < r_c c := fun c => by dsimp [R_c]; linarith [hr_c c]
  let E_open : K → Set (Fin d → ℝ) :=
    fun c => {x | euclidSqFin d (x - c.1) < (R_c c) ^ 2}
  let E_closed : K → Set (Fin d → ℝ) :=
    fun c => {x | euclidSqFin d (x - c.1) ≤ 2 * (R_c c) ^ 2}
  have hE_open : ∀ c : K, IsOpen (E_open c) :=
    fun c => isOpen_lt (contDiff_euclidSqFin_sub d c.1).continuous continuous_const
  have hE_closed_sub_ball : ∀ c : K, E_closed c ⊆ closedBall (c : Fin d → ℝ) (2 * R_c c) := by
    intro c x hx
    rw [mem_closedBall, dist_eq_norm]
    have h2R_nn : 0 ≤ 2 * R_c c := by linarith [hR_c c]
    rw [pi_norm_le_iff_of_nonneg h2R_nn]
    intro i
    rw [Pi.sub_apply, Real.norm_eq_abs]
    have hi : (x i - c.1 i) ^ 2 ≤ euclidSqFin d (x - c.1) :=
      Finset.single_le_sum (f := fun j : Fin d => (x j - c.1 j) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    have hsq : (x i - c.1 i) ^ 2 ≤ (2 * R_c c) ^ 2 :=
      hi.trans (hx.trans (by nlinarith [hR_c c]))
    have habs := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq h2R_nn] at habs
    exact habs
  have hE_closed_cpt : ∀ c : K, IsCompact (E_closed c) := fun c =>
    (isCompact_closedBall (c : Fin d → ℝ) (2 * R_c c)).of_isClosed_subset
      (isClosed_le (contDiff_euclidSqFin_sub d c.1).continuous continuous_const)
      (hE_closed_sub_ball c)
  have hK_cov : K ⊆ ⋃ c : K, E_open c := by
    intro x hx
    refine mem_iUnion.mpr ⟨⟨x, hx⟩, ?_⟩
    show euclidSqFin d (x - x) < (R_c ⟨x, hx⟩) ^ 2
    have h0 : euclidSqFin d (x - x) = 0 := by unfold euclidSqFin; simp
    rw [h0]; exact sq_pos_of_pos (hR_c ⟨x, hx⟩)
  obtain ⟨S_fin, hS_cov⟩ := hK.elim_finite_subcover E_open hE_open hK_cov
  let V₁ : Set (Fin d → ℝ) := ⋃ c ∈ S_fin, E_open c
  let K_supp : Set (Fin d → ℝ) := ⋃ c ∈ S_fin, E_closed c
  have hV₁_open : IsOpen V₁ := isOpen_biUnion fun c _ => hE_open c
  have hK_cpt : IsCompact K_supp := S_fin.isCompact_biUnion fun c _ => hE_closed_cpt c
  have hV₁_sub_K : V₁ ⊆ K_supp := by
    refine iUnion₂_mono fun c _ x hx => ?_
    show euclidSqFin d (x - c.1) ≤ 2 * (R_c c) ^ 2
    have : euclidSqFin d (x - c.1) < (R_c c) ^ 2 := hx
    nlinarith [hR_c c]
  have hK_sub_U : K_supp ⊆ U :=
    iUnion₂_subset fun c _ =>
      (hE_closed_sub_ball c).trans ((closedBall_subset_ball (h2R_lt c)).trans (hball_c c))
  let bump : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let β : K → (Fin d → ℝ) → ℝ :=
    fun c x => bump (euclidSqFin d (x - c.1) / (2 * (R_c c) ^ 2))
  let χ : (Fin d → ℝ) → ℝ := fun x => 1 - ∏ c ∈ S_fin, (1 - β c x)
  have hβ_cd : ∀ c : K, ContDiff ℝ (⊤ : ℕ∞) (β c) := fun c =>
    (bump.contDiff (n := (⊤ : ℕ∞))).comp
      ((contDiff_euclidSqFin_sub d c.1).div_const (2 * (R_c c) ^ 2))
  have hprod_cd : ∀ s : Finset K, ContDiff ℝ (⊤ : ℕ∞) (fun x => ∏ c ∈ s, (1 - β c x)) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simpa using (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) fun _ : Fin d → ℝ => (1 : ℝ))
    | @insert c s hc ih =>
      have heq : (fun x => ∏ c' ∈ insert c s, (1 - β c' x)) =
          fun x => (1 - β c x) * ∏ c' ∈ s, (1 - β c' x) := by
        ext x; exact Finset.prod_insert hc
      rw [heq]
      exact (contDiff_const.sub (hβ_cd c)).mul ih
  have hχ_cd : ContDiff ℝ (⊤ : ℕ∞) χ := contDiff_const.sub (hprod_cd S_fin)
  have hχ_one : ∀ x ∈ V₁, χ x = 1 := by
    intro x hx
    obtain ⟨c₀, hc₀_mem, hx_c₀⟩ := mem_iUnion₂.mp hx
    have hβ1 : β c₀ x = 1 := by
      apply bump.one_of_mem_closedBall
      have hden : 0 < 2 * (R_c c₀) ^ 2 := by have := hR_c c₀; positivity
      rw [mem_closedBall, Real.dist_eq, sub_zero,
          abs_of_nonneg (div_nonneg (euclidSqFin_nonneg d _) (le_of_lt hden))]
      change euclidSqFin d (x - c₀.1) / (2 * (R_c c₀) ^ 2) ≤ 1 / 2
      rw [div_le_iff₀ hden]
      have : euclidSqFin d (x - c₀.1) < (R_c c₀) ^ 2 := hx_c₀
      linarith
    have hprod0 : (∏ c ∈ S_fin, (1 - β c x)) = 0 :=
      Finset.prod_eq_zero hc₀_mem (by rw [hβ1, sub_self])
    dsimp [χ]; rw [hprod0, sub_zero]
  have hχ_zero : ∀ x, x ∉ K_supp → χ x = 0 := by
    intro x hx_not
    have hprod1 : (∏ c ∈ S_fin, (1 - β c x)) = 1 := by
      refine Finset.prod_eq_one fun c hc => ?_
      have hnot_c : x ∉ E_closed c := fun hxc => hx_not (mem_iUnion₂.mpr ⟨c, hc, hxc⟩)
      have hgt : 2 * (R_c c) ^ 2 < euclidSqFin d (x - c.1) := lt_of_not_ge hnot_c
      have hβ0 : β c x = 0 := by
        apply bump.zero_of_le_dist
        have hden : 0 < 2 * (R_c c) ^ 2 := by have := hR_c c; positivity
        rw [Real.dist_eq, sub_zero,
            abs_of_nonneg (div_nonneg (euclidSqFin_nonneg d _) (le_of_lt hden))]
        change (1 : ℝ) ≤ euclidSqFin d (x - c.1) / (2 * (R_c c) ^ 2)
        rw [le_div_iff₀ hden]; linarith
      rw [hβ0, sub_zero]
    dsimp [χ]; rw [hprod1, sub_self]
  exact ⟨V₁, K_supp, χ, hV₁_open, hK_cpt, hS_cov, hV₁_sub_K, hK_sub_U, hχ_cd, hχ_one, hχ_zero⟩

/-- Global complete `C^∞` flow `Φ_cut : ℝ → (Fin d → ℝ) → (Fin d → ℝ)` of a cutoff vector field
`F_cut` agreeing with `F` on an open neighborhood `V₁ ⊆ U` of a compact set `K ⊆ U`. -/
lemma exists_global_cutoff_ode_flow_fin {d : ℕ}
    {U K : Set (Fin d → ℝ)} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {F : (Fin d → ℝ) → (Fin d → ℝ)} (hF : ContDiffOn ℝ (⊤ : ℕ∞) F U) :
    ∃ (V₁ : Set (Fin d → ℝ)) (F_cut : (Fin d → ℝ) → (Fin d → ℝ))
      (Φ_cut : ℝ → (Fin d → ℝ) → (Fin d → ℝ)),
      IsOpen V₁ ∧ K ⊆ V₁ ∧ V₁ ⊆ U ∧
      ContDiff ℝ (⊤ : ℕ∞) F_cut ∧
      (∀ x ∈ V₁, F_cut x = F x) ∧
      ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin d → ℝ) => Φ_cut p.1 p.2) ∧
      (∀ x : Fin d → ℝ, Φ_cut 0 x = x) ∧
      (∀ t₁ t₂ : ℝ, ∀ x : Fin d → ℝ, Φ_cut (t₁ + t₂) x = Φ_cut t₁ (Φ_cut t₂ x)) ∧
      (∀ t : ℝ, ∀ x : Fin d → ℝ, ∀ i : Fin d,
        HasDerivAt (fun τ => Φ_cut τ x i) (F_cut (Φ_cut t x) i) t) := by
  obtain ⟨V₁, K_supp, χ, hV₁_open, hK_cpt, hK_V₁, hV₁_K, hK_U, hχ_cd, hχ_one, hχ_zero⟩ :=
    exists_smooth_compact_cutoff_fin hU hK hKU
  let F_cut : (Fin d → ℝ) → (Fin d → ℝ) := fun x => χ x • F x
  have hF_cut_zero : ∀ x : Fin d → ℝ, x ∉ K_supp → F_cut x = 0 := by
    intro x hx; dsimp [F_cut]; rw [hχ_zero x hx, zero_smul]
  have hF_cut_V₁ : ∀ x ∈ V₁, F_cut x = F x := by
    intro x hx; dsimp [F_cut]; rw [hχ_one x hx, one_smul]
  have hF_cut_cd : ContDiff ℝ (⊤ : ℕ∞) F_cut := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hxK : x ∈ K_supp
    · exact (hχ_cd.contDiffOn.smul hF).contDiffAt (hU.mem_nhds (hK_U hxK))
    · have hev : F_cut =ᶠ[𝓝 x] fun _ => (0 : Fin d → ℝ) := by
        filter_upwards [hK_cpt.isClosed.isOpen_compl.mem_nhds hxK] with y hy
        exact hF_cut_zero y hy
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hF_cd1 : ContDiffOn ℝ 1 F_cut Set.univ := (hF_cut_cd.of_le (by simp)).contDiffOn
  -- Uniform short-time flow `Ψ_step` around `K_supp`
  have hloc : ∀ c : K_supp,
      ∃ (r ε : ℝ) (ψ : (Fin d → ℝ) → ℝ → (Fin d → ℝ)),
        0 < r ∧ 0 < ε ∧
        ContDiffOn ℝ (⊤ : ℕ∞) (uncurry ψ) (ball c.1 r ×ˢ Ioo (-ε) ε) ∧
        (∀ x ∈ ball c.1 r, ψ x 0 = x) ∧
        (∀ x ∈ ball c.1 r, ∀ t ∈ Ioo (-ε) ε,
          HasDerivAt (ψ x) (F_cut (ψ x t)) t) := by
    intro c
    obtain ⟨r, ε, ψ, hr, hε, _, hcd, h0, hode⟩ :=
      exists_smooth_ode_flow isOpen_univ hF_cut_cd.contDiffOn c.1 trivial
    exact ⟨r, ε, ψ, hr, hε, hcd, h0, fun x hx t ht => (hode x hx t ht).2⟩
  choose r_c ε_c ψ_c hr_c hε_c hψ_cd hψ0 hψ_ode using hloc
  obtain ⟨S_fin, hS_cov⟩ := hK_cpt.elim_finite_subcover
    (fun c : K_supp => ball c.1 (r_c c))
    (fun _ => isOpen_ball)
    (fun c hc => mem_iUnion.mpr ⟨⟨c, hc⟩, mem_ball_self (hr_c ⟨c, hc⟩)⟩)
  let ε_min : ℝ := S_fin.fold min 1 ε_c
  have hε_min_pos : 0 < ε_min := by
    dsimp [ε_min]; rw [Finset.lt_fold_min]
    exact ⟨zero_lt_one, fun c _ => hε_c c⟩
  have hε_min_le : ∀ c ∈ S_fin, ε_min ≤ ε_c c := by
    intro c hc
    by_contra hlt; push Not at hlt
    have h1 : ε_c c < ε_min := hlt
    dsimp [ε_min] at h1; rw [Finset.lt_fold_min] at h1
    exact lt_irrefl _ (h1.2 c hc)
  have hψ_ode_coord : ∀ (c : K_supp) {x : Fin d → ℝ},
      x ∈ ball c.1 (r_c c) →
      ∀ τ ∈ Ioo (-ε_c c) (ε_c c), ∀ i : Fin d,
        HasDerivAt (fun t => ψ_c c x t i) (F_cut (ψ_c c x τ) i) τ := by
    intro c x hx τ hτ i
    have hc := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).hasFDerivAt.comp_hasDerivAt
      τ (hψ_ode c x hx τ hτ)
    convert hc using 1 <;> rfl
  have hψ_cd_swap : ∀ c : K_supp,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin d → ℝ) => ψ_c c p.2 p.1)
        (Ioo (-ε_c c) (ε_c c) ×ˢ ball c.1 (r_c c)) := by
    intro c
    have hsw : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin d → ℝ) => (p.2, p.1)) :=
      contDiff_snd.prodMk contDiff_fst
    exact (hψ_cd c).comp hsw.contDiffOn fun p hp => ⟨hp.2, hp.1⟩
  classical
  let Ψ_step : ℝ → (Fin d → ℝ) → (Fin d → ℝ) := fun τ x =>
    if h : ∃ c ∈ S_fin, x ∈ ball c.1 (r_c c) then
      ψ_c (Classical.choose h) x τ
    else
      x
  have hΨ_eq_ψ : ∀ c ∈ S_fin, ∀ {x : Fin d → ℝ},
      x ∈ ball c.1 (r_c c) →
      ∀ τ ∈ Ioo (-ε_min) ε_min, Ψ_step τ x = ψ_c c x τ := by
    intro c hcS x hx τ hτ
    have hex : ∃ c' ∈ S_fin, x ∈ ball c'.1 (r_c c') := ⟨c, hcS, hx⟩
    have hdite : Ψ_step τ x = ψ_c (Classical.choose hex) x τ := by
      dsimp [Ψ_step]; split_ifs; rfl
    rw [hdite]
    let c₁ := Classical.choose hex
    obtain ⟨hc₁S, hx₁⟩ := Classical.choose_spec hex
    let a : ℝ := min 0 τ
    let b : ℝ := max 0 τ
    have ha_gt : -ε_min < a := lt_min (neg_lt_zero.mpr hε_min_pos) hτ.1
    have hb_lt : b < ε_min := max_lt hε_min_pos hτ.2
    have hsub_c : Icc a b ⊆ Ioo (-ε_c c) (ε_c c) := fun s hs =>
      ⟨lt_of_le_of_lt (neg_le_neg (hε_min_le c hcS)) (lt_of_lt_of_le ha_gt hs.1),
       lt_of_le_of_lt hs.2 (lt_of_lt_of_le hb_lt (hε_min_le c hcS))⟩
    have hsub_c₁ : Icc a b ⊆ Ioo (-ε_c c₁) (ε_c c₁) := fun s hs =>
      ⟨lt_of_le_of_lt (neg_le_neg (hε_min_le c₁ hc₁S)) (lt_of_lt_of_le ha_gt hs.1),
       lt_of_le_of_lt hs.2 (lt_of_lt_of_le hb_lt (hε_min_le c₁ hc₁S))⟩
    exact ode_unique_on_Icc isOpen_univ hF_cd1
      ⟨min_le_left 0 τ, le_max_left 0 τ⟩
      (fun _ _ => trivial) (fun _ _ => trivial)
      (fun s hs i => hψ_ode_coord c₁ hx₁ s (hsub_c₁ hs) i)
      (fun s hs i => hψ_ode_coord c hx s (hsub_c hs) i)
      (by rw [hψ0 c₁ x hx₁, hψ0 c x hx])
      τ ⟨min_le_right 0 τ, le_max_right 0 τ⟩
  have hΨ_eq_const : ∀ {x : Fin d → ℝ},
      x ∉ K_supp →
      ∀ τ ∈ Ioo (-ε_min) ε_min, Ψ_step τ x = x := by
    intro x hx_not τ hτ
    dsimp [Ψ_step]
    split_ifs with hex
    · let c₁ := Classical.choose hex
      obtain ⟨hc₁S, hx₁⟩ := Classical.choose_spec hex
      let a : ℝ := min 0 τ
      let b : ℝ := max 0 τ
      have ha_gt : -ε_min < a := lt_min (neg_lt_zero.mpr hε_min_pos) hτ.1
      have hb_lt : b < ε_min := max_lt hε_min_pos hτ.2
      have hsub_c₁ : Icc a b ⊆ Ioo (-ε_c c₁) (ε_c c₁) := fun s hs =>
        ⟨lt_of_le_of_lt (neg_le_neg (hε_min_le c₁ hc₁S)) (lt_of_lt_of_le ha_gt hs.1),
         lt_of_le_of_lt hs.2 (lt_of_lt_of_le hb_lt (hε_min_le c₁ hc₁S))⟩
      exact ode_unique_on_Icc isOpen_univ hF_cd1
        ⟨min_le_left 0 τ, le_max_left 0 τ⟩
        (fun _ _ => trivial) (fun _ _ => trivial)
        (fun s hs i => hψ_ode_coord c₁ hx₁ s (hsub_c₁ hs) i)
        (fun s _ i => by rw [hF_cut_zero x hx_not]; exact hasDerivAt_const s (x i))
        (hψ0 c₁ x hx₁)
        τ ⟨min_le_right 0 τ, le_max_right 0 τ⟩
    · rfl
  have hΨ_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin d → ℝ) => Ψ_step p.1 p.2)
      (Ioo (-ε_min) ε_min ×ˢ Set.univ) := by
    intro p hp
    by_cases hK : p.2 ∈ K_supp
    · obtain ⟨c, hcS, hxp⟩ := mem_iUnion₂.mp (hS_cov hK)
      let U_chart : Set (ℝ × (Fin d → ℝ)) := Ioo (-ε_min) ε_min ×ˢ ball c.1 (r_c c)
      have hUc_open : IsOpen U_chart := isOpen_Ioo.prod isOpen_ball
      have hp_chart : p ∈ U_chart := ⟨hp.1, hxp⟩
      have hsub_chart : U_chart ⊆ Ioo (-ε_c c) (ε_c c) ×ˢ ball c.1 (r_c c) :=
        fun z hz => ⟨⟨lt_of_le_of_lt (neg_le_neg (hε_min_le c hcS)) hz.1.1,
                      lt_of_lt_of_le hz.1.2 (hε_min_le c hcS)⟩, hz.2⟩
      have hev : (fun z : ℝ × (Fin d → ℝ) => Ψ_step z.1 z.2) =ᶠ[𝓝 p]
          (fun z : ℝ × (Fin d → ℝ) => ψ_c c z.2 z.1) := by
        filter_upwards [hUc_open.mem_nhds hp_chart] with z hz
        exact hΨ_eq_ψ c hcS hz.2 z.1 hz.1
      exact (((hψ_cd_swap c).mono hsub_chart).contDiffAt
        (hUc_open.mem_nhds hp_chart) |>.congr_of_eventuallyEq hev).contDiffWithinAt
    · let U_out : Set (ℝ × (Fin d → ℝ)) := Ioo (-ε_min) ε_min ×ˢ K_suppᶜ
      have hUo_open : IsOpen U_out := isOpen_Ioo.prod hK_cpt.isClosed.isOpen_compl
      have hp_out : p ∈ U_out := ⟨hp.1, hK⟩
      have hev : (fun z : ℝ × (Fin d → ℝ) => Ψ_step z.1 z.2) =ᶠ[𝓝 p]
          (fun z : ℝ × (Fin d → ℝ) => z.2) := by
        filter_upwards [hUo_open.mem_nhds hp_out] with z hz
        exact hΨ_eq_const hz.2 z.1 hz.1
      exact (contDiff_snd.contDiffAt.congr_of_eventuallyEq hev).contDiffWithinAt
  have hΨ0 : ∀ x : Fin d → ℝ, Ψ_step 0 x = x := by
    intro x; dsimp [Ψ_step]
    split_ifs with hex
    · exact hψ0 (Classical.choose hex) x (Classical.choose_spec hex).2
    · rfl
  have hΨ_ode : ∀ x : Fin d → ℝ, ∀ τ ∈ Ioo (-ε_min) ε_min, ∀ i : Fin d,
      HasDerivAt (fun t => Ψ_step t x i) (F_cut (Ψ_step τ x) i) τ := by
    intro x τ hτ i
    by_cases hK : x ∈ K_supp
    · obtain ⟨c, hcS, hxp⟩ := mem_iUnion₂.mp (hS_cov hK)
      have hev : (fun t => Ψ_step t x i) =ᶠ[𝓝 τ] (fun t => ψ_c c x t i) := by
        filter_upwards [isOpen_Ioo.mem_nhds hτ] with t ht
        rw [hΨ_eq_ψ c hcS hxp t ht]
      rw [hΨ_eq_ψ c hcS hxp τ hτ]
      have hτ_c : τ ∈ Ioo (-ε_c c) (ε_c c) :=
        ⟨lt_of_le_of_lt (neg_le_neg (hε_min_le c hcS)) hτ.1,
         lt_of_lt_of_le hτ.2 (hε_min_le c hcS)⟩
      exact (hψ_ode_coord c hxp τ hτ_c i).congr_of_eventuallyEq hev
    · have hev : (fun t => Ψ_step t x i) =ᶠ[𝓝 τ] (fun _ => x i) := by
        filter_upwards [isOpen_Ioo.mem_nhds hτ] with t ht
        rw [hΨ_eq_const hK t ht]
      rw [hΨ_eq_const hK τ hτ, hF_cut_zero x hK]
      exact (hasDerivAt_const τ (x i)).congr_of_eventuallyEq hev
  have hΨ_add : ∀ {τ₁ τ₂ : ℝ},
      |τ₁| < ε_min → |τ₂| < ε_min → |τ₁ + τ₂| < ε_min →
      ∀ x : Fin d → ℝ, Ψ_step (τ₁ + τ₂) x = Ψ_step τ₁ (Ψ_step τ₂ x) := by
    intro τ₁ τ₂ h1 h2 h12 x
    let a : ℝ := min 0 τ₁
    let b : ℝ := max 0 τ₁
    have hsub1 : ∀ s ∈ Icc a b, s ∈ Ioo (-ε_min) ε_min := fun s hs => by
      obtain ⟨h1l, h1u⟩ := abs_lt.mp h1
      exact ⟨lt_of_lt_of_le (lt_min (neg_lt_zero.mpr hε_min_pos) h1l) hs.1,
             lt_of_le_of_lt hs.2 (max_lt hε_min_pos h1u)⟩
    have hsub12 : ∀ s ∈ Icc a b, s + τ₂ ∈ Ioo (-ε_min) ε_min := fun s hs => by
      obtain ⟨h2l, h2u⟩ := abs_lt.mp h2
      obtain ⟨h12l, h12u⟩ := abs_lt.mp h12
      rcases le_total 0 τ₁ with h01 | h10
      · have hsa : 0 ≤ s := by have h' := hs.1; dsimp [a] at h'; rwa [min_eq_left h01] at h'
        have hsb : s ≤ τ₁ := by have h' := hs.2; dsimp [b] at h'; rwa [max_eq_right h01] at h'
        exact ⟨by linarith, by linarith⟩
      · have hsa : τ₁ ≤ s := by have h' := hs.1; dsimp [a] at h'; rwa [min_eq_right h10] at h'
        have hsb : s ≤ 0 := by have h' := hs.2; dsimp [b] at h'; rwa [max_eq_left h10] at h'
        exact ⟨by linarith, by linarith⟩
    exact ode_unique_on_Icc isOpen_univ hF_cd1
      ⟨min_le_left 0 τ₁, le_max_left 0 τ₁⟩
      (fun _ _ => trivial) (fun _ _ => trivial)
      (fun s hs i => by
        have hsh : HasDerivAt (fun u : ℝ => u + τ₂) 1 s := by
          simpa using (hasDerivAt_id s).add_const τ₂
        have hc := HasDerivAt.comp s (hΨ_ode x (s + τ₂) (hsub12 s hs) i) hsh
        simpa only [Function.comp_def, mul_one] using hc)
      (fun s hs i => hΨ_ode (Ψ_step τ₂ x) s (hsub1 s hs) i)
      (by rw [zero_add, hΨ0 (Ψ_step τ₂ x)])
      τ₁ ⟨min_le_right 0 τ₁, le_max_right 0 τ₁⟩
  have hΨ_iter_small : ∀ (k : ℕ) {τ : ℝ},
      ((k + 1 : ℕ) : ℝ) * |τ| < ε_min →
      ∀ x : Fin d → ℝ, ((Ψ_step τ)^[k + 1]) x = Ψ_step (((k + 1 : ℕ) : ℝ) * τ) x := by
    intro k
    induction k with
    | zero => intro τ _ x; simp
    | succ k ih =>
      intro τ hlt x
      have hk1 : ((k + 1 : ℕ) : ℝ) * |τ| < ε_min := by
        have : ((k + 1 : ℕ) : ℝ) * |τ| ≤ ((k + 1 + 1 : ℕ) : ℝ) * |τ| := by
          push_cast; nlinarith [abs_nonneg τ]
        exact lt_of_le_of_lt this hlt
      have hτ1 : |τ| < ε_min := by
        have : 1 * |τ| ≤ ((k + 1 : ℕ) : ℝ) * |τ| := by push_cast; nlinarith [abs_nonneg τ]
        linarith
      have hsum_abs : |τ + ((k + 1 : ℕ) : ℝ) * τ| < ε_min := by
        have hrew : τ + ((k + 1 : ℕ) : ℝ) * τ = ((k + 1 + 1 : ℕ) : ℝ) * τ := by push_cast; ring
        rw [hrew, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ((k + 1 + 1 : ℕ) : ℝ))]
        exact hlt
      have hkt_abs : |((k + 1 : ℕ) : ℝ) * τ| < ε_min := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ))]
        exact hk1
      rw [Function.iterate_succ_apply', ih hk1 x, ← hΨ_add hτ1 hkt_abs hsum_abs x]
      congr 1; push_cast; ring
  have hΨ_subdiv_eq : ∀ {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) {θ : ℝ},
      |θ / (m : ℝ)| < ε_min → |θ / (k : ℝ)| < ε_min →
      ∀ x : Fin d → ℝ, ((Ψ_step (θ / (m : ℝ)))^[m]) x = ((Ψ_step (θ / (k : ℝ)))^[k]) x := by
    have h_mul : ∀ {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) {θ : ℝ},
        |θ / (m : ℝ)| < ε_min →
        ∀ x : Fin d → ℝ,
          ((Ψ_step (θ / (m : ℝ)))^[m]) x = ((Ψ_step (θ / ((m * k : ℕ) : ℝ)))^[m * k]) x := by
      intro m k hm hk θ hm_lt x
      obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
      have hk_pos : (0 : ℝ) < ((k' + 1 : ℕ) : ℝ) := by positivity
      have hk_step_lt : ((k' + 1 : ℕ) : ℝ) * |θ / ((m * (k' + 1) : ℕ) : ℝ)| < ε_min := by
        have hdiv : ((k' + 1 : ℕ) : ℝ) * |θ / ((m * (k' + 1) : ℕ) : ℝ)| = |θ / (m : ℝ)| := by
          rw [Nat.cast_mul, abs_div, abs_div, abs_mul, abs_of_pos hm_pos, abs_of_pos hk_pos]
          field_simp [ne_of_gt hm_pos, ne_of_gt hk_pos]
        rw [hdiv]; exact hm_lt
      have hinner : Ψ_step (θ / (m : ℝ)) = (Ψ_step (θ / ((m * (k' + 1) : ℕ) : ℝ)))^[k' + 1] := by
        ext y i
        rw [hΨ_iter_small k' hk_step_lt y]
        have hmul_div : ((k' + 1 : ℕ) : ℝ) * (θ / ((m * (k' + 1) : ℕ) : ℝ)) = θ / (m : ℝ) := by
          rw [Nat.cast_mul]; field_simp [ne_of_gt hm_pos, ne_of_gt hk_pos]
        rw [hmul_div]
      rw [hinner, ← Function.iterate_mul, Nat.mul_comm]
    intro m k hm hk θ hm_lt hk_lt x
    rw [h_mul hm hk hm_lt x, h_mul hk hm hk_lt x, Nat.mul_comm]
  let δ : ℝ := ε_min / 4
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  let n_step : ℝ → ℕ := fun θ => Nat.floor (|θ| / δ) + 1
  let Φ_cut : ℝ → (Fin d → ℝ) → (Fin d → ℝ) :=
    fun θ x => ((Ψ_step (θ / (n_step θ : ℝ)))^[n_step θ]) x
  have hn_ge1 : ∀ θ : ℝ, 1 ≤ n_step θ := fun _ => Nat.le_add_left 1 _
  have hn_div_lt_δ : ∀ θ : ℝ, |θ / (n_step θ : ℝ)| < δ := by
    intro θ
    have hn_pos : (0 : ℝ) < (n_step θ : ℝ) := by dsimp [n_step]; positivity
    have hgt : |θ| / δ < (n_step θ : ℝ) := by
      dsimp [n_step]; push_cast; exact Nat.lt_floor_add_one (|θ| / δ)
    rw [abs_div, abs_of_pos hn_pos, div_lt_iff₀ hn_pos]
    have := (div_lt_iff₀ hδ_pos).mp hgt
    linarith
  have hΦ_eq_M : ∀ {M : ℕ} (hM : 1 ≤ M) {θ : ℝ},
      |θ / (M : ℝ)| < ε_min →
      ∀ x : Fin d → ℝ, Φ_cut θ x = ((Ψ_step (θ / (M : ℝ)))^[M]) x := by
    intro M hM θ hM_lt x
    dsimp [Φ_cut]
    exact hΨ_subdiv_eq (hn_ge1 θ) hM
      (lt_trans (hn_div_lt_δ θ) (by dsimp [δ]; linarith)) hM_lt x
  have hiter_cd : ∀ (M : ℕ),
      ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : ℝ × (Fin d → ℝ) => ((Ψ_step (p.1 / (M : ℝ)))^[M]) p.2)
        {p : ℝ × (Fin d → ℝ) | |p.1 / (M : ℝ)| < ε_min} := by
    intro M
    induction M with
    | zero => exact contDiff_snd.contDiffOn
    | succ M _ =>
      let Dom : Set (ℝ × (Fin d → ℝ)) :=
        {p : ℝ × (Fin d → ℝ) | |p.1 / ((M + 1 : ℕ) : ℝ)| < ε_min}
      have h_k : ∀ k : ℕ,
          ContDiffOn ℝ (⊤ : ℕ∞)
            (fun p : ℝ × (Fin d → ℝ) => ((Ψ_step (p.1 / ((M + 1 : ℕ) : ℝ)))^[k]) p.2) Dom := by
        intro k
        induction k with
        | zero => exact contDiff_snd.contDiffOn
        | succ k ihk =>
          have hstep_cd : ContDiffOn ℝ (⊤ : ℕ∞)
              (fun p : ℝ × (Fin d → ℝ) =>
                (p.1 / ((M + 1 : ℕ) : ℝ),
                 ((Ψ_step (p.1 / ((M + 1 : ℕ) : ℝ)))^[k]) p.2)) Dom :=
            ((contDiff_fst.div_const ((M + 1 : ℕ) : ℝ)).contDiffOn).prodMk ihk
          have hmaps : MapsTo
              (fun p : ℝ × (Fin d → ℝ) =>
                (p.1 / ((M + 1 : ℕ) : ℝ),
                 ((Ψ_step (p.1 / ((M + 1 : ℕ) : ℝ)))^[k]) p.2))
              Dom (Ioo (-ε_min) ε_min ×ˢ Set.univ) :=
            fun p hp => ⟨abs_lt.mp hp, trivial⟩
          simpa only [Function.iterate_succ_apply', Function.comp_def] using
            hΨ_cd.comp hstep_cd hmaps
      exact h_k (M + 1)
  have hΦ_cut_cd : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin d → ℝ) => Φ_cut p.1 p.2) := by
    rw [contDiff_iff_contDiffAt]
    intro p₀
    let M : ℕ := Nat.floor ((|p₀.1| + 1) / δ) + 1
    have hM_ge1 : 1 ≤ M := Nat.le_add_left 1 _
    have hM_pos : (0 : ℝ) < (M : ℝ) := by dsimp [M]; positivity
    let U_p : Set (ℝ × (Fin d → ℝ)) := {p : ℝ × (Fin d → ℝ) | |p.1| < |p₀.1| + 1}
    have hUp_open : IsOpen U_p :=
      isOpen_lt (continuous_abs.comp continuous_fst) continuous_const
    have hp₀_U : p₀ ∈ U_p := by show |p₀.1| < |p₀.1| + 1; linarith
    have hUp_sub : U_p ⊆ {p : ℝ × (Fin d → ℝ) | |p.1 / (M : ℝ)| < ε_min} := by
      intro p hp
      have hgt : (|p₀.1| + 1) / δ < (M : ℝ) := by
        dsimp [M]; push_cast; exact Nat.lt_floor_add_one _
      have h1 : |p.1| < (M : ℝ) * δ := by
        have := (div_lt_iff₀ hδ_pos).mp hgt
        have hp' : |p.1| < |p₀.1| + 1 := hp
        linarith
      have h2 : |p.1 / (M : ℝ)| < δ := by
        rw [abs_div, abs_of_pos hM_pos, div_lt_iff₀ hM_pos]; linarith
      exact lt_trans h2 (by dsimp [δ]; linarith)
    have hev : (fun p : ℝ × (Fin d → ℝ) => Φ_cut p.1 p.2) =ᶠ[𝓝 p₀]
        (fun p : ℝ × (Fin d → ℝ) => ((Ψ_step (p.1 / (M : ℝ)))^[M]) p.2) := by
      filter_upwards [hUp_open.mem_nhds hp₀_U] with p hp
      exact hΦ_eq_M hM_ge1 (hUp_sub hp) p.2
    exact ((hiter_cd M).contDiffAt
      ((isOpen_lt (continuous_abs.comp (continuous_fst.div_const _))
        continuous_const).mem_nhds (hUp_sub hp₀_U)) |>.congr_of_eventuallyEq hev)
  have hΦ_zero : ∀ x : Fin d → ℝ, Φ_cut 0 x = x := by
    intro x
    rw [hΦ_eq_M le_rfl (by simp [hε_min_pos]) x]
    simp [hΨ0]
  have hΦ_step_add : ∀ (t : ℝ) {h : ℝ}, |h| < δ → ∀ x : Fin d → ℝ,
      Φ_cut (t + h) x = Ψ_step h (Φ_cut t x) := by
    intro t h hh x
    let M : ℕ := Nat.floor ((|t| + δ) / δ) + 1
    have hM_ge1 : 1 ≤ M := Nat.le_add_left 1 _
    obtain ⟨M', hM_eq⟩ := Nat.exists_eq_add_of_le' hM_ge1
    have hM_pos : (0 : ℝ) < (M : ℝ) := by dsimp [M]; positivity
    have hM_gt : (|t| + δ) / δ < (M : ℝ) := by
      dsimp [M]; push_cast; exact Nat.lt_floor_add_one _
    have ht_div_δ : |t / (M : ℝ)| < δ := by
      rw [abs_div, abs_of_pos hM_pos, div_lt_iff₀ hM_pos]
      have := (div_lt_iff₀ hδ_pos).mp hM_gt; linarith
    have hh_div_δ : |h / (M : ℝ)| < δ := by
      rw [abs_div, abs_of_pos hM_pos, div_lt_iff₀ hM_pos]
      have : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge1
      nlinarith
    have hth_div_ε : |(t + h) / (M : ℝ)| < ε_min := by
      rw [add_div]
      have htri := abs_add_le (t / (M : ℝ)) (h / (M : ℝ))
      dsimp [δ] at ht_div_δ hh_div_δ; linarith
    have hh_M_lt : ((M' + 1 : ℕ) : ℝ) * |h / (M : ℝ)| < ε_min := by
      rw [← hM_eq, abs_div, abs_of_pos hM_pos, mul_div_cancel₀ _ (ne_of_gt hM_pos)]
      dsimp [δ] at hh; linarith
    have hΨ_h_iter : ∀ y : Fin d → ℝ, Ψ_step h y = ((Ψ_step (h / (M : ℝ)))^[M]) y := by
      intro y
      have hiter := hΨ_iter_small M' hh_M_lt y
      rw [← hM_eq, mul_div_cancel₀ _ (ne_of_gt hM_pos)] at hiter
      exact hiter.symm
    have hcomm_ht : ∀ y : Fin d → ℝ,
        Ψ_step (h / (M : ℝ)) (Ψ_step (t / (M : ℝ)) y) =
        Ψ_step (t / (M : ℝ)) (Ψ_step (h / (M : ℝ)) y) := by
      intro y
      have h1 : |h / (M : ℝ)| < ε_min := lt_trans hh_div_δ (by dsimp [δ]; linarith)
      have h2 : |t / (M : ℝ)| < ε_min := lt_trans ht_div_δ (by dsimp [δ]; linarith)
      have h12 : |h / (M : ℝ) + t / (M : ℝ)| < ε_min := by rw [add_comm, ← add_div]; exact hth_div_ε
      have h21 : |t / (M : ℝ) + h / (M : ℝ)| < ε_min := by rw [← add_div]; exact hth_div_ε
      rw [← hΨ_add h1 h2 h12 y, ← hΨ_add h2 h1 h21 y, add_comm]
    have hcomp_ht : (fun y => Ψ_step (h / (M : ℝ)) (Ψ_step (t / (M : ℝ)) y)) =
        Ψ_step ((t + h) / (M : ℝ)) := by
      ext y i
      have h1 : |h / (M : ℝ)| < ε_min := lt_trans hh_div_δ (by dsimp [δ]; linarith)
      have h2 : |t / (M : ℝ)| < ε_min := lt_trans ht_div_δ (by dsimp [δ]; linarith)
      have h12 : |h / (M : ℝ) + t / (M : ℝ)| < ε_min := by rw [add_comm, ← add_div]; exact hth_div_ε
      rw [← hΨ_add h1 h2 h12 y, add_comm (h / _) (t / _), ← add_div]
    rw [hΦ_eq_M hM_ge1 (lt_trans ht_div_δ (by dsimp [δ]; linarith)) x,
        hΨ_h_iter, iterate_comm_comp_fin hcomm_ht M x, hcomp_ht,
        ← hΦ_eq_M hM_ge1 hth_div_ε x]
  have hΦ_ode : ∀ θ : ℝ, ∀ x : Fin d → ℝ, ∀ i : Fin d,
      HasDerivAt (fun τ => Φ_cut τ x i) (F_cut (Φ_cut θ x) i) θ := by
    intro θ x i
    let y : Fin d → ℝ := Φ_cut θ x
    have h0 : HasDerivAt (fun h : ℝ => Ψ_step h y i) (F_cut y i) 0 := by
      simpa [hΨ0 y] using hΨ_ode y 0 ⟨neg_lt_zero.mpr hε_min_pos, hε_min_pos⟩ i
    let g_sub : ℝ → ℝ := fun τ : ℝ => τ - θ
    have hsub : HasDerivAt g_sub 1 θ := by
      simpa [g_sub] using (hasDerivAt_id θ).sub_const θ
    have h0' : HasDerivAt (fun h : ℝ => Ψ_step h y i) (F_cut y i) (g_sub θ) := by
      dsimp [g_sub]; rw [sub_self]; exact h0
    have hcomp := HasDerivAt.comp θ h0' hsub
    rw [mul_one] at hcomp
    have hev : ((fun h : ℝ => Ψ_step h y i) ∘ g_sub) =ᶠ[𝓝 θ] (fun τ : ℝ => Φ_cut τ x i) := by
      filter_upwards [Metric.ball_mem_nhds θ hδ_pos] with τ hτ
      have hh : |τ - θ| < δ := by simpa [Real.dist_eq] using mem_ball.mp hτ
      dsimp [Function.comp_def, g_sub, y]
      have := hΦ_step_add θ hh x
      have hrew : θ + (τ - θ) = τ := by ring
      rw [hrew] at this; rw [this]
    exact hcomp.congr_of_eventuallyEq hev.symm
  have hΦ_add : ∀ θ₁ θ₂ : ℝ, ∀ x : Fin d → ℝ, Φ_cut (θ₁ + θ₂) x = Φ_cut θ₁ (Φ_cut θ₂ x) := by
    intro θ₁ θ₂ x
    let a : ℝ := min 0 θ₁
    let b : ℝ := max 0 θ₁
    exact ode_unique_on_Icc isOpen_univ hF_cd1
      ⟨min_le_left 0 θ₁, le_max_left 0 θ₁⟩
      (fun _ _ => trivial) (fun _ _ => trivial)
      (fun s _ i => by
        have hsh : HasDerivAt (fun u : ℝ => u + θ₂) 1 s := by
          simpa using (hasDerivAt_id s).add_const θ₂
        have hc := HasDerivAt.comp s (hΦ_ode (s + θ₂) x i) hsh
        simpa only [Function.comp_def, mul_one] using hc)
      (fun s _ i => hΦ_ode s (Φ_cut θ₂ x) i)
      (by rw [zero_add, hΦ_zero (Φ_cut θ₂ x)])
      θ₁ ⟨min_le_right 0 θ₁, le_max_right 0 θ₁⟩
  exact ⟨V₁, F_cut, Φ_cut, hV₁_open, hK_V₁, hV₁_K.trans hK_U,
    hF_cut_cd, hF_cut_V₁, hΦ_cut_cd, hΦ_zero, hΦ_add, hΦ_ode⟩

/-- Right-endpoint continuation for `C^∞` autonomous ODEs on `Fin d → ℝ`: if `z` solves `z' = F(z)`
on `(a, s₀)` (`a < s₁ < s₀`) and `z([s₁, s₀)) ⊆ K` for a compact set `K ⊆ U`, then `z` extends to
a solution `z_ext` on `(a, s₀ + ε)` (`ε > 0`) with `z_ext s₀ ∈ K` and
`Tendsto z (𝓝[<] s₀) (𝓝 (z_ext s₀))`. -/
lemma ode_continue_past_right_endpoint_fin {d : ℕ}
    {U K : Set (Fin d → ℝ)} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {F : (Fin d → ℝ) → (Fin d → ℝ)} (hF : ContDiffOn ℝ (⊤ : ℕ∞) F U)
    {a s₁ s₀ : ℝ} (has₁ : a < s₁) (hs₁s₀ : s₁ < s₀)
    {z : ℝ → (Fin d → ℝ)}
    (hz_U : ∀ s ∈ Ioo a s₀, z s ∈ U)
    (hz_ode : ∀ s ∈ Ioo a s₀, ∀ i : Fin d, HasDerivAt (fun t => z t i) (F (z s) i) s)
    (hz_K : ∀ s ∈ Ico s₁ s₀, z s ∈ K) :
    ∃ (ε : ℝ) (z_ext : ℝ → (Fin d → ℝ)),
      0 < ε ∧
      (∀ s ∈ Ioo a s₀, z_ext s = z s) ∧
      z_ext s₀ ∈ K ∧
      Tendsto z (𝓝[<] s₀) (𝓝 (z_ext s₀)) ∧
      (∀ s ∈ Ioo a (s₀ + ε), z_ext s ∈ U) ∧
      (∀ s ∈ Ioo a (s₀ + ε), ∀ i : Fin d,
        HasDerivAt (fun t => z_ext t i) (F (z_ext s) i) s) := by
  obtain ⟨V₁, F_cut, Φ_cut, hV₁_open, hK_V₁, hV₁_U, hF_cut_cd, hF_cut_V₁,
    hΦ_cd, hΦ_zero, _, hΦ_ode⟩ := exists_global_cutoff_ode_flow_fin hU hK hKU hF
  have hF_cd1 : ContDiffOn ℝ 1 F_cut Set.univ := (hF_cut_cd.of_le (by simp)).contDiffOn
  let γ_cut : ℝ → (Fin d → ℝ) := fun t => Φ_cut (t - s₁) (z s₁)
  have hγ_cd : ContDiff ℝ (⊤ : ℕ∞) γ_cut :=
    hΦ_cd.comp ((contDiff_id.sub contDiff_const).prodMk contDiff_const)
  have hγ_ode : ∀ t : ℝ, ∀ i : Fin d,
      HasDerivAt (fun u => γ_cut u i) (F_cut (γ_cut t) i) t := by
    intro t i
    have hsh : HasDerivAt (fun u : ℝ => u - s₁) 1 t := by
      simpa using (hasDerivAt_id t).sub_const s₁
    have hc := HasDerivAt.comp t (hΦ_ode (t - s₁) (z s₁) i) hsh
    simpa only [γ_cut, Function.comp_def, mul_one] using hc
  have hz_eq_γ : ∀ s ∈ Ico s₁ s₀, z s = γ_cut s := by
    intro s hs
    refine ode_unique_on_Icc isOpen_univ hF_cd1 ⟨le_refl s₁, hs.1⟩
      (fun _ _ => trivial) (fun _ _ => trivial)
      (fun u hu i => ?_)
      (fun u _ i => hγ_ode u i)
      (by dsimp [γ_cut]; rw [sub_self, hΦ_zero])
      s ⟨hs.1, le_refl s⟩
    have hu_Ioo : u ∈ Ioo a s₀ := ⟨lt_of_lt_of_le has₁ hu.1, lt_of_le_of_lt hu.2 hs.2⟩
    have hu_V₁ : z u ∈ V₁ := hK_V₁ (hz_K u ⟨hu.1, lt_of_le_of_lt hu.2 hs.2⟩)
    rw [hF_cut_V₁ (z u) hu_V₁]
    exact hz_ode u hu_Ioo i
  have hne : (𝓝[<] s₀).NeBot := nhdsWithin_Iio_neBot' ⟨s₁, hs₁s₀⟩ le_rfl
  have htend_γ : Tendsto γ_cut (𝓝[<] s₀) (𝓝 (γ_cut s₀)) :=
    hγ_cd.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hev_eq : γ_cut =ᶠ[𝓝[<] s₀] z := by
    filter_upwards [Ioo_mem_nhdsLT hs₁s₀] with s hs
    exact (hz_eq_γ s ⟨le_of_lt hs.1, hs.2⟩).symm
  have htend_z : Tendsto z (𝓝[<] s₀) (𝓝 (γ_cut s₀)) := htend_γ.congr' hev_eq
  have hγ_s₀_K : γ_cut s₀ ∈ K := by
    refine hK.isClosed.mem_of_tendsto htend_z ?_
    filter_upwards [Ioo_mem_nhdsLT hs₁s₀] with s hs
    exact hz_K s ⟨le_of_lt hs.1, hs.2⟩
  have hopen_pre : IsOpen (γ_cut ⁻¹' V₁) := hV₁_open.preimage hγ_cd.continuous
  obtain ⟨ε₀, hε₀_pos, hball_V₁⟩ := Metric.isOpen_iff.mp hopen_pre s₀ (hK_V₁ hγ_s₀_K)
  let ε : ℝ := min (ε₀ / 2) ((s₀ - s₁) / 2)
  have hε_pos : 0 < ε := lt_min (half_pos hε₀_pos) (by linarith)
  have hγ_in_V₁ : ∀ s ∈ Ico s₁ (s₀ + ε), γ_cut s ∈ V₁ := by
    intro s hs
    rcases lt_or_ge s s₀ with hlt | hge
    · rw [← hz_eq_γ s ⟨hs.1, hlt⟩]
      exact hK_V₁ (hz_K s ⟨hs.1, hlt⟩)
    · apply hball_V₁
      rw [mem_ball, Real.dist_eq, abs_of_nonneg (by linarith)]
      have : ε ≤ ε₀ / 2 := min_le_left _ _
      linarith [hs.2]
  classical
  let z_ext : ℝ → (Fin d → ℝ) := fun t => if t < s₀ then z t else γ_cut t
  have hz_ext_lt : ∀ s < s₀, z_ext s = z s := fun s hs => by simp [z_ext, hs]
  have hz_ext_s₀ : z_ext s₀ = γ_cut s₀ := by simp [z_ext]
  have hz_ext_eq_γ : ∀ s ∈ Ioo s₁ (s₀ + ε), z_ext s = γ_cut s := by
    intro s hs
    dsimp [z_ext]
    split_ifs with hlt
    · exact hz_eq_γ s ⟨le_of_lt hs.1, hlt⟩
    · rfl
  refine ⟨ε, z_ext, hε_pos, fun s hs => hz_ext_lt s hs.2, ?_, ?_, ?_, ?_⟩
  · rw [hz_ext_s₀]; exact hγ_s₀_K
  · rw [hz_ext_s₀]; exact htend_z
  · intro s hs
    by_cases hlt : s < s₀
    · rw [hz_ext_lt s hlt]; exact hz_U s ⟨hs.1, hlt⟩
    · have hs_gt : s₁ < s := lt_of_lt_of_le hs₁s₀ (not_lt.mp hlt)
      rw [hz_ext_eq_γ s ⟨hs_gt, hs.2⟩]
      exact hV₁_U (hγ_in_V₁ s ⟨le_of_lt hs_gt, hs.2⟩)
  · intro s hs i
    by_cases hlt : s < s₀
    · have hs_Ioo : s ∈ Ioo a s₀ := ⟨hs.1, hlt⟩
      have hev : (fun t => z_ext t i) =ᶠ[𝓝 s] (fun t => z t i) := by
        filter_upwards [isOpen_Ioo.mem_nhds hs_Ioo] with t ht
        rw [hz_ext_lt t ht.2]
      rw [hz_ext_lt s hlt]
      exact (hz_ode s hs_Ioo i).congr_of_eventuallyEq hev
    · have hs_gt : s₁ < s := lt_of_lt_of_le hs₁s₀ (not_lt.mp hlt)
      have hs_Ioo : s ∈ Ioo s₁ (s₀ + ε) := ⟨hs_gt, hs.2⟩
      have hev : (fun t => z_ext t i) =ᶠ[𝓝 s] (fun t => γ_cut t i) := by
        filter_upwards [isOpen_Ioo.mem_nhds hs_Ioo] with t ht
        rw [hz_ext_eq_γ t ht]
      have hV : γ_cut s ∈ V₁ := hγ_in_V₁ s ⟨le_of_lt hs_gt, hs.2⟩
      rw [hz_ext_eq_γ s hs_Ioo, ← hF_cut_V₁ (γ_cut s) hV]
      exact (hγ_ode s i).congr_of_eventuallyEq hev

/-- Sequential compact-box global ODE limit on `Fin d → ℝ`: given trajectories `z_seq k` of
`z' = F(z)` on `[-L_seq k, L_seq k]` (`L_seq k ≥ k + 1`) with `z_seq k 0 ∈ K₀` (`K₀ ⊆ U` compact)
and `z_seq k ([-N, N]) ⊆ K_box N` (`K_box N ⊆ U` compact) for `k ≥ N`, a subsequence converges
pointwise on `ℝ` to a global `C^∞` solution `z_lim : ℝ → (Fin d → ℝ)` of `z' = F(z)`. -/
lemma exists_global_ode_limit_of_compact_boxes_fin {d : ℕ}
    {U : Set (Fin d → ℝ)} (hU : IsOpen U)
    {F : (Fin d → ℝ) → (Fin d → ℝ)} (hF : ContDiffOn ℝ (⊤ : ℕ∞) F U)
    {L_seq : ℕ → ℝ} {z_seq : ℕ → ℝ → (Fin d → ℝ)}
    {K₀ : Set (Fin d → ℝ)} (hK₀ : IsCompact K₀) (_hK₀U : K₀ ⊆ U)
    {K_box : ℕ → Set (Fin d → ℝ)}
    (hK_box : ∀ N : ℕ, IsCompact (K_box N) ∧ K_box N ⊆ U)
    (hL : ∀ k : ℕ, (k : ℝ) + 1 ≤ L_seq k)
    (hz0 : ∀ k : ℕ, z_seq k 0 ∈ K₀)
    (hz_ode : ∀ k : ℕ, ∀ s ∈ Icc (-L_seq k) (L_seq k),
      z_seq k s ∈ U ∧ ∀ i : Fin d, HasDerivAt (fun t => z_seq k t i) (F (z_seq k s) i) s)
    (hz_box : ∀ (N k : ℕ), N ≤ k → ∀ s ∈ Icc (-(N : ℝ)) (N : ℝ), z_seq k s ∈ K_box N) :
    ∃ (φ : ℕ → ℕ) (z_lim : ℝ → (Fin d → ℝ)),
      StrictMono φ ∧
      z_lim 0 ∈ K₀ ∧
      ContDiff ℝ (⊤ : ℕ∞) z_lim ∧
      (∀ s : ℝ, z_lim s ∈ U) ∧
      (∀ s : ℝ, ∀ i : Fin d, HasDerivAt (fun t => z_lim t i) (F (z_lim s) i) s) ∧
      (∀ s : ℝ, Tendsto (fun m => z_seq (φ m) s) atTop (𝓝 (z_lim s))) := by
  obtain ⟨z_init, hz_init_K₀, φ, hφ_mono, hφ_tend0⟩ := hK₀.tendsto_subseq hz0
  have hflow_N : ∀ N : ℕ,
      ∃ (V₁ : Set (Fin d → ℝ)) (F_cut : (Fin d → ℝ) → (Fin d → ℝ))
        (Φ_cut : ℝ → (Fin d → ℝ) → (Fin d → ℝ)),
        IsOpen V₁ ∧ K_box N ⊆ V₁ ∧ V₁ ⊆ U ∧
        ContDiff ℝ (⊤ : ℕ∞) F_cut ∧
        (∀ x ∈ V₁, F_cut x = F x) ∧
        ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin d → ℝ) => Φ_cut p.1 p.2) ∧
        (∀ x : Fin d → ℝ, Φ_cut 0 x = x) ∧
        (∀ t : ℝ, ∀ x : Fin d → ℝ, ∀ i : Fin d,
          HasDerivAt (fun τ => Φ_cut τ x i) (F_cut (Φ_cut t x) i) t) := by
    intro N
    obtain ⟨V₁, F_cut, Φ_cut, h1, h2, h3, h4, h5, h6, h7, _, h9⟩ :=
      exists_global_cutoff_ode_flow_fin hU (hK_box N).1 (hK_box N).2 hF
    exact ⟨V₁, F_cut, Φ_cut, h1, h2, h3, h4, h5, h6, h7, h9⟩
  choose V₁ F_cut Φ_cut hV₁_open hK_V₁ hV₁_U hF_cut_cd hF_cut_V₁ hΦ_cd hΦ_zero hΦ_ode using hflow_N
  have h_on_N : ∀ (N : ℕ), ∀ s ∈ Icc (-(N : ℝ)) (N : ℝ),
      Tendsto (fun m => z_seq (φ m) s) atTop (𝓝 (Φ_cut N s z_init)) ∧
      Φ_cut N s z_init ∈ K_box N := by
    intro N s hs
    have hF_cd1 : ContDiffOn ℝ 1 (F_cut N) Set.univ := ((hF_cut_cd N).of_le (by simp)).contDiffOn
    have h0_mem : (0 : ℝ) ∈ Icc (-(N : ℝ)) (N : ℝ) := by
      have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      exact ⟨by linarith, hN_nn⟩
    have heq_m : ∀ m ≥ N, z_seq (φ m) s = Φ_cut N s (z_seq (φ m) 0) := by
      intro m hm
      have hN_φ : N ≤ φ m := le_trans hm (hφ_mono.id_le m)
      have hN_le_L : (N : ℝ) ≤ L_seq (φ m) := by
        have h1 : (N : ℝ) ≤ (φ m : ℝ) := by exact_mod_cast hN_φ
        linarith [hL (φ m)]
      refine ode_unique_on_Icc isOpen_univ hF_cd1 h0_mem
        (fun _ _ => trivial) (fun _ _ => trivial)
        (fun u hu i => ?_)
        (fun u _ i => hΦ_ode N u (z_seq (φ m) 0) i)
        (by rw [hΦ_zero N])
        s hs
      have hu_L : u ∈ Icc (-L_seq (φ m)) (L_seq (φ m)) :=
        ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hu_V₁ : z_seq (φ m) u ∈ V₁ N := hK_V₁ N (hz_box N (φ m) hN_φ u hu)
      rw [hF_cut_V₁ N _ hu_V₁]
      exact (hz_ode (φ m) u hu_L).2 i
    have hcont_s : Continuous (fun x : Fin d → ℝ => Φ_cut N s x) :=
      (hΦ_cd N).continuous.comp (continuous_const.prodMk continuous_id)
    have htend_Φ : Tendsto (fun m => Φ_cut N s (z_seq (φ m) 0)) atTop (𝓝 (Φ_cut N s z_init)) :=
      hcont_s.continuousAt.tendsto.comp hφ_tend0
    have hev : (fun m => Φ_cut N s (z_seq (φ m) 0)) =ᶠ[atTop] (fun m => z_seq (φ m) s) := by
      filter_upwards [eventually_ge_atTop N] with m hm
      exact (heq_m m hm).symm
    have htend_z : Tendsto (fun m => z_seq (φ m) s) atTop (𝓝 (Φ_cut N s z_init)) :=
      htend_Φ.congr' hev
    have hmem_K : Φ_cut N s z_init ∈ K_box N := by
      refine (hK_box N).1.isClosed.mem_of_tendsto htend_z ?_
      filter_upwards [eventually_ge_atTop N] with m hm
      exact hz_box N (φ m) (le_trans hm (hφ_mono.id_le m)) s hs
    exact ⟨htend_z, hmem_K⟩
  let N_of : ℝ → ℕ := fun s => Nat.ceil |s| + 1
  let z_lim : ℝ → (Fin d → ℝ) := fun s => Φ_cut (N_of s) s z_init
  have hs_in_N_of : ∀ s : ℝ, s ∈ Icc (-(N_of s : ℝ)) (N_of s : ℝ) := by
    intro s
    have hle : |s| ≤ (N_of s : ℝ) := by
      dsimp [N_of]; push_cast
      linarith [Nat.le_ceil |s|]
    exact ⟨by linarith [(abs_le.mp hle).1], (abs_le.mp hle).2⟩
  have hz_lim_eq : ∀ (N : ℕ), ∀ s ∈ Icc (-(N : ℝ)) (N : ℝ), z_lim s = Φ_cut N s z_init := by
    intro N s hs
    exact tendsto_nhds_unique (h_on_N (N_of s) s (hs_in_N_of s)).1 (h_on_N N s hs).1
  have hz_lim_cd : ContDiff ℝ (⊤ : ℕ∞) z_lim := by
    rw [contDiff_iff_contDiffAt]
    intro s₀
    let N : ℕ := Nat.ceil |s₀| + 2
    have hN_gt : |s₀| < (N : ℝ) := by
      dsimp [N]; push_cast
      linarith [Nat.le_ceil |s₀|]
    have hs₀_Ioo : s₀ ∈ Ioo (-(N : ℝ)) (N : ℝ) := abs_lt.mp hN_gt
    have hev : z_lim =ᶠ[𝓝 s₀] fun s => Φ_cut N s z_init := by
      filter_upwards [isOpen_Ioo.mem_nhds hs₀_Ioo] with s hs
      exact hz_lim_eq N s ⟨le_of_lt hs.1, le_of_lt hs.2⟩
    have hΦ_s_cd : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => Φ_cut N s z_init) :=
      (hΦ_cd N).comp (contDiff_id.prodMk contDiff_const)
    exact hΦ_s_cd.contDiffAt.congr_of_eventuallyEq hev
  refine ⟨φ, z_lim, hφ_mono, ?_, hz_lim_cd, ?_, ?_, ?_⟩
  · have h0 : z_lim 0 = z_init := by
      rw [hz_lim_eq 0 0 (by simp), hΦ_zero 0]
    rw [h0]; exact hz_init_K₀
  · intro s
    rw [hz_lim_eq (N_of s) s (hs_in_N_of s)]
    exact (hK_box (N_of s)).2 (h_on_N (N_of s) s (hs_in_N_of s)).2
  · intro s₀ i
    let N : ℕ := Nat.ceil |s₀| + 2
    have hN_gt : |s₀| < (N : ℝ) := by dsimp [N]; push_cast; linarith [Nat.le_ceil |s₀|]
    have hs₀_Ioo : s₀ ∈ Ioo (-(N : ℝ)) (N : ℝ) := abs_lt.mp hN_gt
    have hs₀_Icc : s₀ ∈ Icc (-(N : ℝ)) (N : ℝ) := ⟨le_of_lt hs₀_Ioo.1, le_of_lt hs₀_Ioo.2⟩
    have hev : (fun t => z_lim t i) =ᶠ[𝓝 s₀] (fun t => Φ_cut N t z_init i) := by
      filter_upwards [isOpen_Ioo.mem_nhds hs₀_Ioo] with t ht
      rw [hz_lim_eq N t ⟨le_of_lt ht.1, le_of_lt ht.2⟩]
    have hV : Φ_cut N s₀ z_init ∈ V₁ N := hK_V₁ N (h_on_N N s₀ hs₀_Icc).2
    rw [hz_lim_eq N s₀ hs₀_Icc, ← hF_cut_V₁ N _ hV]
    exact (hΦ_ode N s₀ z_init i).congr_of_eventuallyEq hev
  · intro s
    exact (h_on_N (N_of s) s (hs_in_N_of s)).1

/-! ### 2. Radu Lemma 3.3: Euclidean-arclength `T`-orthogonal null geodesics and length bound -/

/-- Homogeneous linear 1D ODE uniqueness on `[a, b]`: if `f' = c * f` with continuous `c` on `[a, b]`
and `f s₀ = 0` at some `s₀ ∈ [a, b]`, then `f = 0` throughout `[a, b]`. -/
lemma linear_ode_zero_on_Icc {f df c : ℝ → ℝ} {a b s₀ : ℝ}
    (hs₀ : s₀ ∈ Icc a b) (hc : ContinuousOn c (Icc a b))
    (hf_hd : ∀ s ∈ Icc a b, HasDerivAt f (df s) s)
    (hf_eq : ∀ s ∈ Icc a b, df s = c s * f s)
    (hf0 : f s₀ = 0) :
    ∀ s ∈ Icc a b, f s = 0 := by
  obtain ⟨s_m, _, hmax_c⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨s₀, hs₀⟩ (continuous_abs.comp_continuousOn hc)
  let M : ℝ := |c s_m|
  have hc_le : ∀ u ∈ Icc a b, |c u| ≤ M := fun u hu => hmax_c hu
  intro s hs
  rcases le_total s₀ s with hle | hle
  · let T : ℝ := b - s₀
    have hT : 0 ≤ T := sub_nonneg.mpr hs₀.2
    let e : ℝ → ℝ := fun t => (f (s₀ + t)) ^ 2
    let de : ℝ → ℝ := fun t => 2 * f (s₀ + t) * df (s₀ + t)
    have hzero := gronwall_zero_on_Icc (e := e) (de := de) (C := 2 * M) hT
      (fun t _ => sq_nonneg _)
      (fun t ht => by
        have hu : s₀ + t ∈ Icc a b := ⟨by linarith [hs₀.1, ht.1], by dsimp [T] at ht; linarith [ht.2]⟩
        have hsh : HasDerivAt (fun r : ℝ => s₀ + r) 1 t := by
          simpa using (hasDerivAt_id t).const_add s₀
        have hc1 : HasDerivAt (fun r : ℝ => f (s₀ + r)) (df (s₀ + t)) t := by
          simpa only [Function.comp_def, mul_one] using (hf_hd (s₀ + t) hu).comp t hsh
        have hmul := hc1.fun_mul hc1
        have heq_e : e = fun r => f (s₀ + r) * f (s₀ + r) := by ext r; dsimp [e]; ring
        rw [heq_e]
        exact hmul.congr_deriv (by dsimp [de]; ring))
      (fun t ht => by
        have hu : s₀ + t ∈ Icc a b := ⟨by linarith [hs₀.1, ht.1], by dsimp [T] at ht; linarith [ht.2]⟩
        dsimp [de, e]
        rw [hf_eq (s₀ + t) hu]
        have h1 : c (s₀ + t) ≤ M := (le_abs_self _).trans (hc_le (s₀ + t) hu)
        have h2 : 0 ≤ (f (s₀ + t)) ^ 2 := sq_nonneg _
        nlinarith)
      (by dsimp [e]; rw [add_zero, hf0]; ring)
      (s - s₀) ⟨sub_nonneg.mpr hle, by dsimp [T]; linarith [hs.2]⟩
    have hsq0 : (f s) ^ 2 = 0 := by
      have hrew : s₀ + (s - s₀) = s := by ring
      dsimp [e] at hzero; rwa [hrew] at hzero
    exact sq_eq_zero_iff.mp hsq0
  · let T : ℝ := s₀ - a
    have hT : 0 ≤ T := sub_nonneg.mpr hs₀.1
    let e : ℝ → ℝ := fun t => (f (s₀ - t)) ^ 2
    let de : ℝ → ℝ := fun t => -2 * f (s₀ - t) * df (s₀ - t)
    have hzero := gronwall_zero_on_Icc (e := e) (de := de) (C := 2 * M) hT
      (fun t _ => sq_nonneg _)
      (fun t ht => by
        have hu : s₀ - t ∈ Icc a b := ⟨by dsimp [T] at ht; linarith [ht.2], by linarith [hs₀.2, ht.1]⟩
        have hsh : HasDerivAt (fun r : ℝ => s₀ - r) (-1) t := by
          simpa using (hasDerivAt_id t).const_sub s₀
        have hc1 : HasDerivAt (fun r : ℝ => f (s₀ - r)) (-df (s₀ - t)) t := by
          simpa only [Function.comp_def, mul_neg, mul_one] using (hf_hd (s₀ - t) hu).comp t hsh
        have hmul := hc1.fun_mul hc1
        have heq_e : e = fun r => f (s₀ - r) * f (s₀ - r) := by ext r; dsimp [e]; ring
        rw [heq_e]
        exact hmul.congr_deriv (by dsimp [de]; ring))
      (fun t ht => by
        have hu : s₀ - t ∈ Icc a b := ⟨by dsimp [T] at ht; linarith [ht.2], by linarith [hs₀.2, ht.1]⟩
        dsimp [de, e]
        rw [hf_eq (s₀ - t) hu]
        have h1 : -c (s₀ - t) ≤ M := (neg_le_abs _).trans (hc_le (s₀ - t) hu)
        have h2 : 0 ≤ (f (s₀ - t)) ^ 2 := sq_nonneg _
        nlinarith)
      (by dsimp [e]; rw [sub_zero, hf0]; ring)
      (s₀ - s) ⟨sub_nonneg.mpr hle, by dsimp [T]; linarith [hs.1]⟩
    have hsq0 : (f s) ^ 2 = 0 := by
      have hrew : s₀ - (s₀ - s) = s := by ring
      dsimp [e] at hzero; rwa [hrew] at hzero
    exact sq_eq_zero_iff.mp hsq0

abbrev euclidSq4 (v : Vec4) : ℝ :=
  euclidSqFin 4 v

/-- Phase-space packing `(Vec4 × Vec4) ≃ (Fin 8 → ℝ)`. -/
def pack44 (x v : Vec4) : Fin 8 → ℝ :=
  fun k => if h : k.1 < 4 then x ⟨k.1, h⟩ else v ⟨k.1 - 4, by omega⟩

def unpackX44 (z : Fin 8 → ℝ) : Vec4 :=
  fun μ => z ⟨μ.1, by omega⟩

def unpackV44 (z : Fin 8 → ℝ) : Vec4 :=
  fun μ => z ⟨μ.1 + 4, by omega⟩

@[simp] lemma unpackX44_pack44 (x v : Vec4) : unpackX44 (pack44 x v) = x := by
  ext μ; dsimp [unpackX44, pack44]
  split_ifs with h
  · rfl
  · exfalso; exact h μ.2

@[simp] lemma unpackV44_pack44 (x v : Vec4) : unpackV44 (pack44 x v) = v := by
  ext μ
  unfold unpackV44 pack44
  dsimp only
  split_ifs with h
  · omega
  · rfl

@[simp] lemma pack44_unpack (z : Fin 8 → ℝ) : pack44 (unpackX44 z) (unpackV44 z) = z := by
  ext k; dsimp [pack44, unpackX44, unpackV44]
  split_ifs with h
  · rfl
  · congr 1; ext; dsimp; omega

lemma contDiff_pack44 : ContDiff ℝ (⊤ : ℕ∞) (fun p : Vec4 × Vec4 => pack44 p.1 p.2) := by
  rw [contDiff_pi]
  intro k; dsimp [pack44]
  split_ifs with h
  · exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) ⟨k.1, h⟩).contDiff).comp
      contDiff_fst
  · exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ)
      ⟨k.1 - 4, by omega⟩).contDiff).comp contDiff_snd

lemma contDiff_unpackX44 : ContDiff ℝ (⊤ : ℕ∞) unpackX44 :=
  contDiff_pi.mpr fun μ =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 8 => ℝ) ⟨μ.1, by omega⟩).contDiff

lemma contDiff_unpackV44 : ContDiff ℝ (⊤ : ℕ∞) unpackV44 :=
  contDiff_pi.mpr fun μ =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 8 => ℝ) ⟨μ.1 + 4, by omega⟩).contDiff

lemma hasDerivAt_pack44_iff {γ v : ℝ → Vec4} {dγ dv : Vec4} {s : ℝ} :
    (∀ k : Fin 8, HasDerivAt (fun t => pack44 (γ t) (v t) k) (pack44 dγ dv k) s) ↔
    (∀ μ : Fin 4, HasDerivAt (fun t => γ t μ) (dγ μ) s) ∧
    (∀ μ : Fin 4, HasDerivAt (fun t => v t μ) (dv μ) s) := by
  constructor
  · intro h
    refine ⟨fun μ => ?_, fun μ => ?_⟩
    · have hk := h ⟨μ.1, by omega⟩
      have hfn : (fun t => pack44 (γ t) (v t) ⟨μ.1, by omega⟩) = fun t => γ t μ := by
        ext t; exact congr_fun (unpackX44_pack44 (γ t) (v t)) μ
      have hval : pack44 dγ dv ⟨μ.1, by omega⟩ = dγ μ :=
        congr_fun (unpackX44_pack44 dγ dv) μ
      rwa [hfn, hval] at hk
    · have hk := h ⟨μ.1 + 4, by omega⟩
      have hfn : (fun t => pack44 (γ t) (v t) ⟨μ.1 + 4, by omega⟩) = fun t => v t μ := by
        ext t; exact congr_fun (unpackV44_pack44 (γ t) (v t)) μ
      have hval : pack44 dγ dv ⟨μ.1 + 4, by omega⟩ = dv μ :=
        congr_fun (unpackV44_pack44 dγ dv) μ
      rwa [hfn, hval] at hk
  · rintro ⟨hγ, hv⟩ k
    dsimp [pack44]
    split_ifs with h
    · exact hγ ⟨k.1, h⟩
    · exact hv ⟨k.1 - 4, by omega⟩

/-- Euclidean-arclength geodesic scale factor `μ(x, v) = ∑_{σ, μ, ν} v^σ Γ^σ_{μν}(x) v^μ v^ν`
representing `-(1/2)(D_v g_+)(v, v)` for the flat background metric `g_+ = δ_{μν}`
(Radu `arXiv:2609.23872v3`, eq. `(3.19)`). -/
def euclidGeodScale4 (g : Sym2Field4) (x v : Vec4) : ℝ :=
  ∑ σ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4, v σ * christoffel4 g x σ μ ν * v μ * v ν

/-- Coordinate acceleration `v' = μ(x, v) v - Γ(x)(v, v)` of a `g_+`-arclength geodesic `(3.19)`. -/
def euclidGeodAccelVec4 (g : Sym2Field4) (x v : Vec4) : Vec4 :=
  fun σ =>
    euclidGeodScale4 g x v * v σ -
    ∑ μ : Fin 4, ∑ ν : Fin 4, christoffel4 g x σ μ ν * v μ * v ν

def euclidGeodVec8 (g : Sym2Field4) (z : Fin 8 → ℝ) : Fin 8 → ℝ :=
  pack44 (unpackV44 z) (euclidGeodAccelVec4 g (unpackX44 z) (unpackV44 z))

lemma contDiffOn_euclidGeodVec8 (S : RotatingDegenerateVacuumExterior4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (euclidGeodVec8 S.g)
      {z : Fin 8 → ℝ | unpackX44 z ∈ stationaryCylinder4 S.Ω₃} := by
  let U8 : Set (Fin 8 → ℝ) := {z | unpackX44 z ∈ stationaryCylinder4 S.Ω₃}
  have hΩ_open : IsOpen (stationaryCylinder4 S.Ω₃) := isOpen_stationaryCylinder4 S.isOpen_Ω₃
  have hdet : ∀ x ∈ stationaryCylinder4 S.Ω₃, (S.g x).det ≠ 0 :=
    fun x hx => ne_of_lt (S.vacuum.lorentzian x hx).det_neg
  have hX : ContDiffOn ℝ (⊤ : ℕ∞) unpackX44 U8 := contDiff_unpackX44.contDiffOn
  have hV : ContDiffOn ℝ (⊤ : ℕ∞) unpackV44 U8 := contDiff_unpackV44.contDiffOn
  have hmapsX : MapsTo unpackX44 U8 (stationaryCylinder4 S.Ω₃) := fun _ hz => hz
  have hchris : ∀ σ μ ν : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Fin 8 → ℝ => christoffel4 S.g (unpackX44 z) σ μ ν) U8 :=
    fun σ μ ν => (contDiffOn_christoffel4 hΩ_open S.vacuum.smooth hdet σ μ ν).comp hX hmapsX
  have hvc : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Fin 8 → ℝ => unpackV44 z μ) U8 :=
    fun μ => ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) μ).contDiff.comp
      contDiff_unpackV44).contDiffOn
  have hscale : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : Fin 8 → ℝ => euclidGeodScale4 S.g (unpackX44 z) (unpackV44 z)) U8 :=
    ContDiffOn.sum fun σ _ => ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
      (((hvc σ).mul (hchris σ μ ν)).mul (hvc μ)).mul (hvc ν)
  have hacc : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : Fin 8 → ℝ => euclidGeodAccelVec4 S.g (unpackX44 z) (unpackV44 z)) U8 := by
    refine contDiffOn_pi.mpr fun σ => ?_
    exact (hscale.mul (hvc σ)).sub
      (ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
        ((hchris σ μ ν).mul (hvc μ)).mul (hvc ν))
  exact contDiff_pack44.comp_contDiffOn (hV.prodMk hacc)

lemma euclidGeodAccelVec4_stationaryFlow4 (S : RotatingDegenerateVacuumExterior4)
    (τ : ℝ) {x : Vec4} (hx : x ∈ stationaryCylinder4 S.Ω₃) (v : Vec4) :
    euclidGeodAccelVec4 S.g (stationaryFlow4 τ x) v = euclidGeodAccelVec4 S.g x v := by
  have hchr : ∀ σ μ ν : Fin 4,
      christoffel4 S.g (stationaryFlow4 τ x) σ μ ν = christoffel4 S.g x σ μ ν := by
    intro σ μ ν
    have h1 : stationaryFlow4 τ x = spacetimePoint4 (x 0 + τ) (spatialProj4 x) := by
      ext α; refine Fin.cases ?_ ?_ α <;> simp [stationaryFlow4, spacetimePoint4, spatialProj4, add_comm]
    have h2 : x = spacetimePoint4 (x 0) (spatialProj4 x) := (spacetimePoint4_eta x).symm
    have hq : spatialProj4 x ∈ S.Ω₃ := hx
    rw [h1, S.christoffel4_spacetimePoint4_eq hq (x 0 + τ)]
    conv_rhs => rw [h2, S.christoffel4_spacetimePoint4_eq hq (x 0)]
  ext σ
  dsimp [euclidGeodAccelVec4, euclidGeodScale4]
  simp_rw [hchr]

lemma hasDerivAt_comp_vec4 {φ : Vec4 → ℝ} {γ : ℝ → Vec4} {v : Vec4} {s : ℝ}
    (hφ : DifferentiableAt ℝ φ (γ s))
    (hγ : ∀ μ : Fin 4, HasDerivAt (fun t => γ t μ) (v μ) s) :
    HasDerivAt (fun t => φ (γ t)) (dirDeriv4 φ (γ s) v) s := by
  have hγ_vec : HasDerivAt γ v s := by
    have heq : γ = fun t => ∑ μ : Fin 4, (γ t μ) • basisVec4 μ := by
      ext t ν; exact congr_fun (vec4_eq_sum_basisVec4 (γ t)) ν
    rw [heq, vec4_eq_sum_basisVec4 v]
    exact HasDerivAt.fun_sum fun μ _ => (hγ μ).smul_const (basisVec4 μ)
  refine (hφ.hasFDerivAt.comp_hasDerivAt s hγ_vec).congr_deriv ?_
  unfold dirDeriv4 pderiv4
  conv_lhs => rw [vec4_eq_sum_basisVec4 v]
  rw [map_sum]
  exact Finset.sum_congr rfl fun μ _ => by rw [map_smul, smul_eq_mul]

/-- Radu eq. `(3.22)`: the Euclidean-arclength geodesic equation `(3.19)` preserves the three
algebraic constraints `euclidSq4 v = 1`, `g(v, v) = 0`, and `g(T, v) = 0` on `[a, b]`. -/
lemma euclidGeod_preserves_constraints4 (S : RotatingDegenerateVacuumExterior4)
    {a b s₀ : ℝ} (hs₀ : s₀ ∈ Icc a b)
    {γ v : ℝ → Vec4}
    (hγ_dom : ∀ s ∈ Icc a b, γ s ∈ stationaryCylinder4 S.Ω₃)
    (hγ_hd : ∀ s ∈ Icc a b, ∀ μ : Fin 4, HasDerivAt (fun t => γ t μ) (v s μ) s)
    (hv_hd : ∀ s ∈ Icc a b, ∀ μ : Fin 4,
      HasDerivAt (fun t => v t μ) (euclidGeodAccelVec4 S.g (γ s) (v s) μ) s)
    (h_unit0 : euclidSq4 (v s₀) = 1)
    (h_null0 : quadForm4 (S.g (γ s₀)) (v s₀) = 0)
    (h_orth0 : bilinForm4 (S.g (γ s₀)) (stationaryVec4 (γ s₀)) (v s₀) = 0) :
    ∀ s ∈ Icc a b,
      euclidSq4 (v s) = 1 ∧
      quadForm4 (S.g (γ s)) (v s) = 0 ∧
      bilinForm4 (S.g (γ s)) (stationaryVec4 (γ s)) (v s) = 0 := by
  have hΩ_open : IsOpen (stationaryCylinder4 S.Ω₃) := isOpen_stationaryCylinder4 S.isOpen_Ω₃
  have hgΩ : IsSmoothLorentzianMetric4 S.g (stationaryCylinder4 S.Ω₃) :=
    S.vacuum.toIsSmoothLorentzianMetric4
  have hdet : ∀ x ∈ stationaryCylinder4 S.Ω₃, (S.g x).det ≠ 0 :=
    fun x hx => ne_of_lt (S.vacuum.lorentzian x hx).det_neg
  have hγ_cont : ContinuousOn γ (Icc a b) :=
    continuousOn_pi.mpr fun μ s hs => (hγ_hd s hs μ).continuousAt.continuousWithinAt
  have hv_cont : ContinuousOn v (Icc a b) :=
    continuousOn_pi.mpr fun μ s hs => (hv_hd s hs μ).continuousAt.continuousWithinAt
  let μ_s : ℝ → ℝ := fun s => euclidGeodScale4 S.g (γ s) (v s)
  have hμ_cont : ContinuousOn μ_s (Icc a b) := by
    dsimp only [μ_s, euclidGeodScale4]
    refine continuousOn_finsetSum univ fun σ _ =>
      continuousOn_finsetSum univ fun α _ =>
      continuousOn_finsetSum univ fun β _ => ?_
    have hchr_c : ContinuousOn (fun s => christoffel4 S.g (γ s) σ α β) (Icc a b) :=
      ((contDiffOn_christoffel4 hΩ_open S.vacuum.smooth hdet σ α β).continuousOn).comp
        hγ_cont hγ_dom
    have hvc : ∀ m : Fin 4, ContinuousOn (fun s => v s m) (Icc a b) :=
      fun m => (continuous_apply m).comp_continuousOn hv_cont
    exact (((hvc σ).mul hchr_c).mul (hvc α)).mul (hvc β)
  -- 1. `euclidSq4 (v s) = 1`
  have h_unit : ∀ s ∈ Icc a b, euclidSq4 (v s) = 1 := by
    let f₁ : ℝ → ℝ := fun s => euclidSq4 (v s) - 1
    let df₁ : ℝ → ℝ := fun s =>
      ∑ μ : Fin 4, 2 * v s μ * euclidGeodAccelVec4 S.g (γ s) (v s) μ
    have hf₁_zero := linear_ode_zero_on_Icc (f := f₁) (df := df₁) (c := fun s => 2 * μ_s s) hs₀
      (continuousOn_const.mul hμ_cont)
      (fun s hs => by
        have hsum : HasDerivAt (fun t => ∑ μ : Fin 4, (v t μ) ^ 2)
            (∑ μ : Fin 4, 2 * v s μ * euclidGeodAccelVec4 S.g (γ s) (v s) μ) s := by
          refine HasDerivAt.fun_sum fun μ _ => ?_
          exact ((hv_hd s hs μ).pow 2).congr_deriv (by ring)
        exact hsum.sub_const (1 : ℝ))
      (fun s _ => by
        dsimp only [df₁, f₁, euclidGeodAccelVec4, euclidGeodScale4, euclidSq4, euclidSqFin, μ_s]
        simp only [Fin.sum_univ_four]; ring)
      (by dsimp [f₁]; rw [h_unit0, sub_self])
    intro s hs
    have h0 : euclidSq4 (v s) - 1 = 0 := hf₁_zero s hs
    linarith
  -- 2. `quadForm4 (S.g (γ s)) (v s) = 0`
  have hg_hd : ∀ s ∈ Icc a b, ∀ α β : Fin 4,
      HasDerivAt (fun t => S.g (γ t) α β)
        (∑ δ : Fin 4, v s δ *
          ∑ ρ : Fin 4, (christoffel4 S.g (γ s) ρ δ α * S.g (γ s) ρ β +
                        christoffel4 S.g (γ s) ρ δ β * S.g (γ s) α ρ)) s := by
    intro s hs α β
    have hgd : DifferentiableAt ℝ (fun y => S.g y α β) (γ s) :=
      (((S.vacuum.smooth α β).contDiffAt (hΩ_open.mem_nhds (hγ_dom s hs))).of_le
        (by simp)).differentiableAt one_ne_zero
    have hc := hasDerivAt_comp_vec4 hgd (hγ_hd s hs)
    convert hc using 1
    unfold dirDeriv4
    refine Finset.sum_congr rfl fun δ _ => ?_
    rw [pderiv4_metric_eq_christoffel_sum hgΩ (hγ_dom s hs) δ α β]
  have h_null : ∀ s ∈ Icc a b, quadForm4 (S.g (γ s)) (v s) = 0 := by
    let f₂ : ℝ → ℝ := fun s => quadForm4 (S.g (γ s)) (v s)
    let df₂ : ℝ → ℝ := fun s =>
      ∑ α : Fin 4, ∑ β : Fin 4,
        ((euclidGeodAccelVec4 S.g (γ s) (v s) α * S.g (γ s) α β +
          v s α * (∑ δ : Fin 4, v s δ *
            ∑ ρ : Fin 4, (christoffel4 S.g (γ s) ρ δ α * S.g (γ s) ρ β +
                          christoffel4 S.g (γ s) ρ δ β * S.g (γ s) α ρ))) * v s β +
         (v s α * S.g (γ s) α β) * euclidGeodAccelVec4 S.g (γ s) (v s) β)
    refine linear_ode_zero_on_Icc (c := fun s => 2 * μ_s s) hs₀
      (continuousOn_const.mul hμ_cont)
      (fun s hs => by
        dsimp only [f₂, quadForm4, bilinForm4, df₂]
        exact HasDerivAt.fun_sum fun α _ => HasDerivAt.fun_sum fun β _ =>
          (((hv_hd s hs α).fun_mul (hg_hd s hs α β)).fun_mul (hv_hd s hs β)))
      (fun s hs => by
        have hgs : ∀ p q : Fin 4, S.g (γ s) p q = S.g (γ s) q p := fun p q => by
          have := congr_fun (congr_fun (S.vacuum.lorentzian (γ s) (hγ_dom s hs)).symm q) p
          simpa [Matrix.transpose_apply] using this
        dsimp only [df₂, f₂, quadForm4, bilinForm4, euclidGeodAccelVec4, μ_s]
        simp only [Fin.sum_univ_four]
        rw [hgs 1 0, hgs 2 0, hgs 3 0, hgs 2 1, hgs 3 1, hgs 3 2]
        ring)
      h_null0
  -- 3. `bilinForm4 (S.g (γ s)) (stationaryVec4 (γ s)) (v s) = 0`
  have h_orth : ∀ s ∈ Icc a b, bilinForm4 (S.g (γ s)) (stationaryVec4 (γ s)) (v s) = 0 := by
    let f₃ : ℝ → ℝ := fun s => bilinForm4 (S.g (γ s)) (stationaryVec4 (γ s)) (v s)
    have hf₃_eq : ∀ t : ℝ, f₃ t = ∑ β : Fin 4, S.g (γ t) 0 β * v t β := by
      intro t; dsimp [f₃, bilinForm4, stationaryVec4, basisVec4]
      simp only [Fin.sum_univ_four, Fin.isValue, ↓reduceIte, one_mul]
      norm_num
    let df₃ : ℝ → ℝ := fun s =>
      ∑ β : Fin 4,
        ((∑ δ : Fin 4, v s δ *
            ∑ ρ : Fin 4, (christoffel4 S.g (γ s) ρ δ 0 * S.g (γ s) ρ β +
                          christoffel4 S.g (γ s) ρ δ β * S.g (γ s) 0 ρ)) * v s β +
         S.g (γ s) 0 β * euclidGeodAccelVec4 S.g (γ s) (v s) β)
    refine linear_ode_zero_on_Icc (f := f₃) (df := df₃) (c := μ_s) hs₀ hμ_cont
      (fun s hs => by
        have hfn : f₃ = fun t => ∑ β : Fin 4, S.g (γ t) 0 β * v t β := funext hf₃_eq
        rw [hfn]
        exact HasDerivAt.fun_sum fun β _ => (hg_hd s hs 0 β).fun_mul (hv_hd s hs β))
      (fun s hs => by
        rw [hf₃_eq s]
        -- Use `covDerivCovec4_killing_skew` for `T = stationaryVec4`
        have hT_low : ∀ y ∈ stationaryCylinder4 S.Ω₃, ∀ β : Fin 4,
            covectorLower4 S.g stationaryVec4 y β = S.g y β 0 := by
          intro y _ β
          dsimp [covectorLower4, stationaryVec4, basisVec4]
          simp only [Fin.sum_univ_four, Fin.isValue, ↓reduceIte, mul_one]
          norm_num
        have hT_cov : ∀ δ β : Fin 4,
            covDerivCovec4 S.g stationaryVec4 (γ s) δ β =
              ∑ ρ : Fin 4, christoffel4 S.g (γ s) ρ δ 0 * S.g (γ s) ρ β := by
          intro δ β
          dsimp only [covDerivCovec4]
          have hev : (fun y => covectorLower4 S.g stationaryVec4 y β) =ᶠ[𝓝 (γ s)]
              fun y => S.g y 0 β := by
            filter_upwards [hΩ_open.mem_nhds (hγ_dom s hs)] with y hy
            rw [hT_low y hy β]
            have := congr_fun (congr_fun (S.vacuum.lorentzian y hy).symm 0) β
            simpa [Matrix.transpose_apply] using this
          rw [pderiv4_eq_of_eventuallyEq hev δ,
              pderiv4_metric_eq_christoffel_sum hgΩ (hγ_dom s hs) δ 0 β]
          have hlow_s : ∀ ρ : Fin 4,
              covectorLower4 S.g stationaryVec4 (γ s) ρ = S.g (γ s) 0 ρ := by
            intro ρ
            rw [hT_low (γ s) (hγ_dom s hs) ρ]
            have := congr_fun (congr_fun (S.vacuum.lorentzian (γ s) (hγ_dom s hs)).symm 0) ρ
            simpa [Matrix.transpose_apply] using this
          simp_rw [hlow_s]
          simp only [Fin.sum_univ_four]; ring
        have hskew_quad :
            (∑ δ : Fin 4, ∑ β : Fin 4,
              v s δ * v s β * covDerivCovec4 S.g stationaryVec4 (γ s) δ β) = 0 := by
          have hs00 := covDerivCovec4_killing_skew hgΩ S.stationary_killing (hγ_dom s hs) 0 0
          have hs11 := covDerivCovec4_killing_skew hgΩ S.stationary_killing (hγ_dom s hs) 1 1
          have hs22 := covDerivCovec4_killing_skew hgΩ S.stationary_killing (hγ_dom s hs) 2 2
          have hs33 := covDerivCovec4_killing_skew hgΩ S.stationary_killing (hγ_dom s hs) 3 3
          have hs01 := covDerivCovec4_killing_skew hgΩ S.stationary_killing (hγ_dom s hs) 0 1
          have hs02 := covDerivCovec4_killing_skew hgΩ S.stationary_killing (hγ_dom s hs) 0 2
          have hs03 := covDerivCovec4_killing_skew hgΩ S.stationary_killing (hγ_dom s hs) 0 3
          have hs12 := covDerivCovec4_killing_skew hgΩ S.stationary_killing (hγ_dom s hs) 1 2
          have hs13 := covDerivCovec4_killing_skew hgΩ S.stationary_killing (hγ_dom s hs) 1 3
          have hs23 := covDerivCovec4_killing_skew hgΩ S.stationary_killing (hγ_dom s hs) 2 3
          simp only [Fin.sum_univ_four]
          rw [hs01, hs02, hs03, hs12, hs13, hs23]
          have hd0 : covDerivCovec4 S.g stationaryVec4 (γ s) 0 0 = 0 := by linarith
          have hd1 : covDerivCovec4 S.g stationaryVec4 (γ s) 1 1 = 0 := by linarith
          have hd2 : covDerivCovec4 S.g stationaryVec4 (γ s) 2 2 = 0 := by linarith
          have hd3 : covDerivCovec4 S.g stationaryVec4 (γ s) 3 3 = 0 := by linarith
          rw [hd0, hd1, hd2, hd3]; ring
        simp_rw [hT_cov] at hskew_quad
        dsimp only [df₃, euclidGeodAccelVec4, μ_s]
        simp only [Fin.sum_univ_four] at hskew_quad ⊢
        linear_combination hskew_quad)
      h_orth0
  exact fun s hs => ⟨h_unit s hs, h_null s hs, h_orth s hs⟩

/-- Euclidean unit sphere `{v ∈ ℝ⁴ | euclidSq4 v = 1}`. -/
def euclidSphere4 : Set Vec4 :=
  {v : Vec4 | euclidSq4 v = 1}

lemma isCompact_euclidSphere4 : IsCompact euclidSphere4 := by
  have hcont : Continuous euclidSq4 := by
    simpa [sub_zero] using (contDiff_euclidSqFin_sub 4 0).continuous
  refine (isCompact_closedBall (0 : Vec4) 1).of_isClosed_subset
    (isClosed_eq hcont continuous_const) fun v hv => ?_
  rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro μ
  rw [Real.norm_eq_abs]
  have hle : (v μ) ^ 2 ≤ (1 : ℝ) ^ 2 := by
    have h1 : (v μ) ^ 2 ≤ euclidSq4 v :=
      Finset.single_le_sum (f := fun ν : Fin 4 => (v ν) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ μ)
    have hv' : euclidSq4 v = 1 := hv
    linarith
  have habs := Real.sqrt_le_sqrt hle
  rwa [Real.sqrt_sq_eq_abs, one_pow, Real.sqrt_one] at habs

lemma abs_coord_le_one_of_mem_euclidSphere4 {v : Vec4} (hv : euclidSq4 v = 1) (μ : Fin 4) :
    |v μ| ≤ 1 := by
  have h1 : (v μ) ^ 2 ≤ (1 : ℝ) ^ 2 := by
    have hle : (v μ) ^ 2 ≤ euclidSq4 v :=
      Finset.single_le_sum (f := fun ν : Fin 4 => (v ν) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ μ)
    linarith
  have habs := Real.sqrt_le_sqrt h1
  rwa [Real.sqrt_sq_eq_abs, one_pow, Real.sqrt_one] at habs

/-- **Radu Lemma 3.3(i)** (`arXiv:2609.23872v3`, eq. `(3.20)`):
if `(γ, v)` solves the Euclidean-arclength `T`-orthogonal null geodesic system `(3.19)` on
`(a, s₀)` (`a < s₀`) with `π(γ((a, s₀))) ⊆ K` for a compact set `K ⊆ S.Q`, then `(γ(s), v(s))`
converges as `s ↑ s₀` and continues smoothly to `(a, s₀ + ε)` (`ε > 0`) as a solution of `(3.19)`. -/
theorem euclidUnitTOrthNullGeod_continue_right (S : RotatingDegenerateVacuumExterior4)
    {K : Set Vec3} (hK : IsCompact K) (hKQ : K ⊆ S.Q)
    {a s₀ : ℝ} (has₀ : a < s₀)
    {γ v : ℝ → Vec4}
    (hγ_hd : ∀ s ∈ Ioo a s₀, ∀ μ : Fin 4, HasDerivAt (fun t => γ t μ) (v s μ) s)
    (hv_hd : ∀ s ∈ Ioo a s₀, ∀ μ : Fin 4,
      HasDerivAt (fun t => v t μ) (euclidGeodAccelVec4 S.g (γ s) (v s) μ) s)
    (h_constr : ∀ s ∈ Ioo a s₀,
      euclidSq4 (v s) = 1 ∧
      quadForm4 (S.g (γ s)) (v s) = 0 ∧
      bilinForm4 (S.g (γ s)) (stationaryVec4 (γ s)) (v s) = 0)
    (hγ_K : ∀ s ∈ Ioo a s₀, spatialProj4 (γ s) ∈ K) :
    ∃ (ε : ℝ) (γ_ext v_ext : ℝ → Vec4),
      0 < ε ∧
      (∀ s ∈ Ioo a s₀, γ_ext s = γ s ∧ v_ext s = v s) ∧
      spatialProj4 (γ_ext s₀) ∈ K ∧
      Tendsto γ (𝓝[<] s₀) (𝓝 (γ_ext s₀)) ∧
      Tendsto v (𝓝[<] s₀) (𝓝 (v_ext s₀)) ∧
      (∀ s ∈ Ioo a (s₀ + ε), γ_ext s ∈ stationaryCylinder4 S.Q) ∧
      (∀ s ∈ Ioo a (s₀ + ε), ∀ μ : Fin 4, HasDerivAt (fun t => γ_ext t μ) (v_ext s μ) s) ∧
      (∀ s ∈ Ioo a (s₀ + ε), ∀ μ : Fin 4,
        HasDerivAt (fun t => v_ext t μ) (euclidGeodAccelVec4 S.g (γ_ext s) (v_ext s) μ) s) ∧
      (∀ s ∈ Ioo a (s₀ + ε),
        euclidSq4 (v_ext s) = 1 ∧
        quadForm4 (S.g (γ_ext s)) (v_ext s) = 0 ∧
        bilinForm4 (S.g (γ_ext s)) (stationaryVec4 (γ_ext s)) (v_ext s) = 0) := by
  let s₁ : ℝ := (a + s₀) / 2
  have has₁ : a < s₁ := by dsimp [s₁]; linarith
  have hs₁s₀ : s₁ < s₀ := by dsimp [s₁]; linarith
  have hs₁_Ioo : s₁ ∈ Ioo a s₀ := ⟨has₁, hs₁s₀⟩
  let L : ℝ := s₀ - s₁
  have hL_pos : 0 < L := sub_pos.mpr hs₁s₀
  have ht0_bound : ∀ s ∈ Ico s₁ s₀, γ s 0 ∈ Icc (γ s₁ 0 - L) (γ s₁ 0 + L) := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with rfl | hlt
    · constructor <;> linarith
    · have hmvt : ‖γ s 0 - γ s₁ 0‖ ≤ 1 * ‖s - s₁‖ :=
        Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f' := fun u => v u 0)
          (fun u hu => (hγ_hd u ⟨lt_of_lt_of_le has₁ hu.1, lt_of_le_of_lt hu.2 hs.2⟩ 0).hasDerivWithinAt)
          (fun u hu => by
            rw [Real.norm_eq_abs]
            exact abs_coord_le_one_of_mem_euclidSphere4
              (h_constr u ⟨lt_of_lt_of_le has₁ hu.1, lt_of_le_of_lt hu.2 hs.2⟩).1 0)
          (convex_Icc s₁ s)
          (left_mem_Icc.mpr (le_of_lt hlt))
          (right_mem_Icc.mpr (le_of_lt hlt))
      rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_of_pos (sub_pos.mpr hlt), abs_le] at hmvt
      dsimp [L]
      constructor <;> linarith [hs.2, hmvt.1, hmvt.2]
  let U8 : Set (Fin 8 → ℝ) := {z | unpackX44 z ∈ stationaryCylinder4 S.Q}
  have hU8_open : IsOpen U8 :=
    (isOpen_stationaryCylinder4 S.isOpen_Q).preimage contDiff_unpackX44.continuous
  have hF8_cd : ContDiffOn ℝ (⊤ : ℕ∞) (euclidGeodVec8 S.g) U8 :=
    (contDiffOn_euclidGeodVec8 S).mono fun z hz => S.Q_sub_Ω₃ hz
  let K_x : Set Vec4 :=
    (fun p : ℝ × Vec3 => spacetimePoint4 p.1 p.2) ''
      (Icc (γ s₁ 0 - L) (γ s₁ 0 + L) ×ˢ K)
  have hKx_cpt : IsCompact K_x :=
    (isCompact_Icc.prod hK).image continuous_spacetimePoint4
  let K8 : Set (Fin 8 → ℝ) :=
    (fun p : Vec4 × Vec4 => pack44 p.1 p.2) '' (K_x ×ˢ euclidSphere4)
  have hK8_cpt : IsCompact K8 :=
    (hKx_cpt.prod isCompact_euclidSphere4).image contDiff_pack44.continuous
  have hK8_sub : K8 ⊆ U8 := by
    rintro _ ⟨⟨x, w⟩, ⟨⟨⟨t, q⟩, ⟨_, hqK⟩, rfl⟩, _⟩, rfl⟩
    show unpackX44 (pack44 (spacetimePoint4 t q) w) ∈ stationaryCylinder4 S.Q
    rw [unpackX44_pack44]
    exact (mem_stationaryCylinder4_spacetimePoint4 S.Q t q).mpr (hKQ hqK)
  let z : ℝ → (Fin 8 → ℝ) := fun s => pack44 (γ s) (v s)
  obtain ⟨ε, z_ext, hε_pos, hz_eq, hz_s₀_K8, hz_tend, hz_U8, hz_ode⟩ :=
    ode_continue_past_right_endpoint_fin hU8_open hK8_cpt hK8_sub hF8_cd has₁ hs₁s₀
      (fun s hs => by
        show unpackX44 (pack44 (γ s) (v s)) ∈ stationaryCylinder4 S.Q
        rw [unpackX44_pack44]; exact hKQ (hγ_K s hs))
      (fun s hs k => by
        have hiff := (hasDerivAt_pack44_iff (γ := γ) (v := v)
          (dγ := v s) (dv := euclidGeodAccelVec4 S.g (γ s) (v s)) (s := s)).mpr
          ⟨hγ_hd s hs, hv_hd s hs⟩ k
        simpa [z, euclidGeodVec8] using hiff)
      (fun s hs => by
        refine ⟨(γ s, v s), ⟨?_, (h_constr s ⟨lt_of_lt_of_le has₁ hs.1, hs.2⟩).1⟩, rfl⟩
        refine ⟨(γ s 0, spatialProj4 (γ s)),
          ⟨ht0_bound s hs, hγ_K s ⟨lt_of_lt_of_le has₁ hs.1, hs.2⟩⟩, ?_⟩
        exact spacetimePoint4_eta (γ s))
  let γ_ext : ℝ → Vec4 := fun s => unpackX44 (z_ext s)
  let v_ext : ℝ → Vec4 := fun s => unpackV44 (z_ext s)
  have h_ext_lt : ∀ s ∈ Ioo a s₀, γ_ext s = γ s ∧ v_ext s = v s := by
    intro s hs
    dsimp [γ_ext, v_ext]; rw [hz_eq s hs]; simp
  have h_ode_ext : ∀ s ∈ Ioo a (s₀ + ε),
      (∀ μ : Fin 4, HasDerivAt (fun t => γ_ext t μ) (v_ext s μ) s) ∧
      (∀ μ : Fin 4,
        HasDerivAt (fun t => v_ext t μ) (euclidGeodAccelVec4 S.g (γ_ext s) (v_ext s) μ) s) := by
    intro s hs
    refine (hasDerivAt_pack44_iff (γ := γ_ext) (v := v_ext)
      (dγ := v_ext s) (dv := euclidGeodAccelVec4 S.g (γ_ext s) (v_ext s)) (s := s)).mp fun k => ?_
    have hk := hz_ode s hs k
    simpa [γ_ext, v_ext, euclidGeodVec8] using hk
  refine ⟨ε, γ_ext, v_ext, hε_pos, h_ext_lt, ?_, ?_, ?_, hz_U8,
    fun s hs => (h_ode_ext s hs).1, fun s hs => (h_ode_ext s hs).2, ?_⟩
  · obtain ⟨⟨x, w⟩, ⟨⟨⟨t, q⟩, ⟨_, hqK⟩, rfl⟩, _⟩, heq⟩ := hz_s₀_K8
    have hx_eq : γ_ext s₀ = spacetimePoint4 t q := by
      dsimp [γ_ext]; rw [← heq, unpackX44_pack44]
    rw [hx_eq]
    have hsp : spatialProj4 (spacetimePoint4 t q) = q := by ext i; simp [spacetimePoint4, spatialProj4]
    rw [hsp]; exact hqK
  · have ht := contDiff_unpackX44.continuous.continuousAt.tendsto.comp hz_tend
    refine ht.congr fun s => ?_
    dsimp [Function.comp_def, z]; rw [unpackX44_pack44]
  · have ht := contDiff_unpackV44.continuous.continuousAt.tendsto.comp hz_tend
    refine ht.congr fun s => ?_
    dsimp [Function.comp_def, z]; rw [unpackV44_pack44]
  · intro s hs
    rcases lt_or_ge s s₀ with hlt | hge
    · rw [(h_ext_lt s ⟨hs.1, hlt⟩).1, (h_ext_lt s ⟨hs.1, hlt⟩).2]
      exact h_constr s ⟨hs.1, hlt⟩
    · have hs₁_le : s₁ ≤ s := le_trans (le_of_lt hs₁s₀) hge
      have hsub : Icc s₁ s ⊆ Ioo a (s₀ + ε) := fun u hu =>
        ⟨lt_of_lt_of_le has₁ hu.1, lt_of_le_of_lt hu.2 hs.2⟩
      exact euclidGeod_preserves_constraints4 S (γ := γ_ext) (v := v_ext)
        ⟨le_refl s₁, hs₁_le⟩
        (fun u hu => S.Q_sub_Ω₃ (hz_U8 u (hsub hu)))
        (fun u hu => (h_ode_ext u (hsub hu)).1)
        (fun u hu => (h_ode_ext u (hsub hu)).2)
        (by rw [(h_ext_lt s₁ hs₁_Ioo).2]; exact (h_constr s₁ hs₁_Ioo).1)
        (by rw [(h_ext_lt s₁ hs₁_Ioo).1, (h_ext_lt s₁ hs₁_Ioo).2]; exact (h_constr s₁ hs₁_Ioo).2.1)
        (by rw [(h_ext_lt s₁ hs₁_Ioo).1, (h_ext_lt s₁ hs₁_Ioo).2]; exact (h_constr s₁ hs₁_Ioo).2.2)
        s ⟨hs₁_le, le_refl s⟩

/-- **Radu Lemma 3.3(ii) (Euclidean-Arclength Form)** (`arXiv:2609.23872v3`, eq. `(3.21)`):
under `S.orthogonal_nontrapping`, for every compact set `K ⊆ S.Q` there exists `C_K > 0` such that
every Euclidean-arclength `T`-orthogonal null geodesic segment `(γ, v)` on `[a, b]` (`a ≤ b`)
with `π(γ([a, b])) ⊆ K` satisfies `b - a ≤ C_K`. -/
theorem euclidUnitTOrthNullGeod_length_bound_of_compact
    (S : RotatingDegenerateVacuumExterior4)
    {K : Set Vec3} (hK : IsCompact K) (hKQ : K ⊆ S.Q) :
    ∃ C_K : ℝ, 0 < C_K ∧
      ∀ {a b : ℝ}, a ≤ b →
        ∀ (γ v : ℝ → Vec4),
          (∀ s ∈ Icc a b, ∀ μ : Fin 4, HasDerivAt (fun t => γ t μ) (v s μ) s) →
          (∀ s ∈ Icc a b, ∀ μ : Fin 4,
            HasDerivAt (fun t => v t μ) (euclidGeodAccelVec4 S.g (γ s) (v s) μ) s) →
          (∀ s ∈ Icc a b,
            euclidSq4 (v s) = 1 ∧
            quadForm4 (S.g (γ s)) (v s) = 0 ∧
            bilinForm4 (S.g (γ s)) (stationaryVec4 (γ s)) (v s) = 0) →
          (∀ s ∈ Icc a b, spatialProj4 (γ s) ∈ K) →
          b - a ≤ C_K := by
  by_contra hnot
  push Not at hnot
  have hseq : ∀ k : ℕ,
      ∃ (a b : ℝ) (γ v : ℝ → Vec4),
        a ≤ b ∧
        2 * ((k : ℝ) + 1) < b - a ∧
        (∀ s ∈ Icc a b, ∀ μ : Fin 4, HasDerivAt (fun t => γ t μ) (v s μ) s) ∧
        (∀ s ∈ Icc a b, ∀ μ : Fin 4,
          HasDerivAt (fun t => v t μ) (euclidGeodAccelVec4 S.g (γ s) (v s) μ) s) ∧
        (∀ s ∈ Icc a b,
          euclidSq4 (v s) = 1 ∧
          quadForm4 (S.g (γ s)) (v s) = 0 ∧
          bilinForm4 (S.g (γ s)) (stationaryVec4 (γ s)) (v s) = 0) ∧
        (∀ s ∈ Icc a b, spatialProj4 (γ s) ∈ K) := by
    intro k
    obtain ⟨a, b, hab, γ, v, h1, h2, h3, h4, h5⟩ := hnot (2 * ((k : ℝ) + 1)) (by positivity)
    exact ⟨a, b, γ, v, hab, h5, h1, h2, h3, h4⟩
  choose a_k b_k γ_raw v_raw hab_k hlen_k hγ_raw_hd hv_raw_hd hconstr_raw hK_raw using hseq
  let L_k : ℕ → ℝ := fun k => (b_k k - a_k k) / 2
  let m_k : ℕ → ℝ := fun k => (a_k k + b_k k) / 2
  have hL_ge : ∀ k : ℕ, (k : ℝ) + 1 ≤ L_k k := fun k => by dsimp [L_k]; linarith [hlen_k k]
  let γ_k : ℕ → ℝ → Vec4 :=
    fun k s => stationaryFlow4 (-γ_raw k (m_k k) 0) (γ_raw k (m_k k + s))
  let v_k : ℕ → ℝ → Vec4 :=
    fun k s => v_raw k (m_k k + s)
  have h_in_ab : ∀ (k : ℕ) {s : ℝ}, s ∈ Icc (-L_k k) (L_k k) → m_k k + s ∈ Icc (a_k k) (b_k k) :=
    fun k s hs => ⟨by dsimp [m_k, L_k] at *; linarith [hs.1],
                   by dsimp [m_k, L_k] at *; linarith [hs.2]⟩
  have hγ_k_hd : ∀ (k : ℕ), ∀ s ∈ Icc (-L_k k) (L_k k), ∀ μ : Fin 4,
      HasDerivAt (fun t => γ_k k t μ) (v_k k s μ) s := by
    intro k s hs μ
    have hsh : HasDerivAt (fun t : ℝ => m_k k + t) 1 s := by
      simpa using (hasDerivAt_id s).const_add (m_k k)
    refine Fin.cases ?_ ?_ μ
    · have hc := (hγ_raw_hd k (m_k k + s) (h_in_ab k hs) 0).comp s hsh
      rw [mul_one] at hc
      have hc0 := hc.add_const (-γ_raw k (m_k k) 0)
      convert hc0 using 1
      ext t; simp [γ_k, stationaryFlow4, add_comm]
    · intro j
      have hc := (hγ_raw_hd k (m_k k + s) (h_in_ab k hs) j.succ).comp s hsh
      rw [mul_one] at hc
      exact hc
  have hv_k_hd : ∀ (k : ℕ), ∀ s ∈ Icc (-L_k k) (L_k k), ∀ μ : Fin 4,
      HasDerivAt (fun t => v_k k t μ) (euclidGeodAccelVec4 S.g (γ_k k s) (v_k k s) μ) s := by
    intro k s hs μ
    have hsh : HasDerivAt (fun t : ℝ => m_k k + t) 1 s := by
      simpa using (hasDerivAt_id s).const_add (m_k k)
    have hc := (hv_raw_hd k (m_k k + s) (h_in_ab k hs) μ).comp s hsh
    rw [mul_one] at hc
    have hxΩ : γ_raw k (m_k k + s) ∈ stationaryCylinder4 S.Ω₃ :=
      S.Q_sub_Ω₃ (hKQ (hK_raw k (m_k k + s) (h_in_ab k hs)))
    dsimp only [γ_k, v_k]
    rw [euclidGeodAccelVec4_stationaryFlow4 S (-γ_raw k (m_k k) 0) hxΩ]
    exact hc
  have hγ_k_K : ∀ (k : ℕ), ∀ s ∈ Icc (-L_k k) (L_k k), spatialProj4 (γ_k k s) ∈ K := by
    intro k s hs
    have hsp : spatialProj4 (γ_k k s) = spatialProj4 (γ_raw k (m_k k + s)) := by
      ext i; simp [γ_k, stationaryFlow4, spatialProj4]
    rw [hsp]; exact hK_raw k _ (h_in_ab k hs)
  have hγ_k_00 : ∀ k : ℕ, γ_k k 0 0 = 0 := by
    intro k
    dsimp [γ_k, stationaryFlow4, spacetimePoint4]
    rw [add_zero]; ring
  have hγ_k_t_bound : ∀ (N k : ℕ), N ≤ k → ∀ s ∈ Icc (-(N : ℝ)) (N : ℝ),
      γ_k k s 0 ∈ Icc (-(N : ℝ)) (N : ℝ) := by
    intro N k hNk s hs
    have hNL : (N : ℝ) ≤ L_k k := by
      have h1 : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hNk
      linarith [hL_ge k]
    have hsub_L : Icc (-(N : ℝ)) (N : ℝ) ⊆ Icc (-L_k k) (L_k k) :=
      fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have h0_N : (0 : ℝ) ∈ Icc (-(N : ℝ)) (N : ℝ) := by
      have : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      exact ⟨by linarith, this⟩
    have hmvt : ‖γ_k k s 0 - γ_k k 0 0‖ ≤ 1 * ‖s - 0‖ :=
      Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f' := fun u => v_k k u 0)
        (fun u hu => (hγ_k_hd k u (hsub_L hu) 0).hasDerivWithinAt)
        (fun u hu => by
          rw [Real.norm_eq_abs]
          exact abs_coord_le_one_of_mem_euclidSphere4
            (hconstr_raw k (m_k k + u) (h_in_ab k (hsub_L hu))).1 0)
        (convex_Icc (-(N : ℝ)) (N : ℝ))
        h0_N hs
    rw [hγ_k_00 k, sub_zero, sub_zero, one_mul, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
    have hs_abs : |s| ≤ (N : ℝ) := abs_le.mpr hs
    exact abs_le.mp (hmvt.trans hs_abs)
  let U8 : Set (Fin 8 → ℝ) := {z | unpackX44 z ∈ stationaryCylinder4 S.Q}
  have hU8_open : IsOpen U8 :=
    (isOpen_stationaryCylinder4 S.isOpen_Q).preimage contDiff_unpackX44.continuous
  have hF8_cd : ContDiffOn ℝ (⊤ : ℕ∞) (euclidGeodVec8 S.g) U8 :=
    (contDiffOn_euclidGeodVec8 S).mono fun z hz => S.Q_sub_Ω₃ hz
  let K_box : ℕ → Set (Fin 8 → ℝ) := fun N =>
    (fun p : Vec4 × Vec4 => pack44 p.1 p.2) ''
      (((fun p : ℝ × Vec3 => spacetimePoint4 p.1 p.2) ''
        (Icc (-(N : ℝ)) (N : ℝ) ×ˢ K)) ×ˢ euclidSphere4)
  have hK_box : ∀ N : ℕ, IsCompact (K_box N) ∧ K_box N ⊆ U8 := by
    intro N
    refine ⟨(((isCompact_Icc.prod hK).image continuous_spacetimePoint4).prod
      isCompact_euclidSphere4).image contDiff_pack44.continuous, ?_⟩
    rintro _ ⟨⟨x, w⟩, ⟨⟨⟨t, q⟩, ⟨_, hqK⟩, rfl⟩, _⟩, rfl⟩
    show unpackX44 (pack44 (spacetimePoint4 t q) w) ∈ stationaryCylinder4 S.Q
    rw [unpackX44_pack44]
    exact (mem_stationaryCylinder4_spacetimePoint4 S.Q t q).mpr (hKQ hqK)
  let z_seq : ℕ → ℝ → (Fin 8 → ℝ) := fun k s => pack44 (γ_k k s) (v_k k s)
  obtain ⟨φ, z_lim, hφ_mono, _, hz_lim_cd, hz_lim_U8, hz_lim_ode, hz_lim_tend⟩ :=
    exists_global_ode_limit_of_compact_boxes_fin (z_seq := z_seq) hU8_open hF8_cd
      (hK_box 0).1 (hK_box 0).2 hK_box hL_ge
      (fun k => by
        have h0_L : (0 : ℝ) ∈ Icc (-L_k k) (L_k k) := by
          have := hL_ge k; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) k]
        refine ⟨(γ_k k 0, v_k k 0), ⟨?_, (hconstr_raw k (m_k k + 0) (h_in_ab k h0_L)).1⟩, rfl⟩
        refine ⟨(0, spatialProj4 (γ_k k 0)), ⟨by simp, hγ_k_K k 0 h0_L⟩, ?_⟩
        conv_rhs => rw [← spacetimePoint4_eta (γ_k k 0), hγ_k_00 k])
      (fun k s hs => by
        refine ⟨?_, fun j => ?_⟩
        · show unpackX44 (pack44 (γ_k k s) (v_k k s)) ∈ stationaryCylinder4 S.Q
          rw [unpackX44_pack44]; exact hKQ (hγ_k_K k s hs)
        · have hiff := (hasDerivAt_pack44_iff (γ := γ_k k) (v := v_k k)
            (dγ := v_k k s) (dv := euclidGeodAccelVec4 S.g (γ_k k s) (v_k k s)) (s := s)).mpr
            ⟨hγ_k_hd k s hs, hv_k_hd k s hs⟩ j
          simpa [z_seq, euclidGeodVec8] using hiff)
      (fun N k hNk s hs => by
        have hNL : (N : ℝ) ≤ L_k k := by
          have h1 : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hNk
          linarith [hL_ge k]
        have hs_L : s ∈ Icc (-L_k k) (L_k k) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
        refine ⟨(γ_k k s, v_k k s), ⟨?_, (hconstr_raw k (m_k k + s) (h_in_ab k hs_L)).1⟩, rfl⟩
        refine ⟨(γ_k k s 0, spatialProj4 (γ_k k s)),
          ⟨hγ_k_t_bound N k hNk s hs, hγ_k_K k s hs_L⟩, ?_⟩
        exact spacetimePoint4_eta (γ_k k s))
  let γ_inf : ℝ → Vec4 := fun s => unpackX44 (z_lim s)
  let v_inf : ℝ → Vec4 := fun s => unpackV44 (z_lim s)
  have hγ_inf_cd : ContDiff ℝ (⊤ : ℕ∞) γ_inf := contDiff_unpackX44.comp hz_lim_cd
  have hv_inf_cd : ContDiff ℝ (⊤ : ℕ∞) v_inf := contDiff_unpackV44.comp hz_lim_cd
  have hγ_inf_Q : ∀ s : ℝ, γ_inf s ∈ stationaryCylinder4 S.Q := hz_lim_U8
  have hode_inf : ∀ s : ℝ,
      (∀ μ : Fin 4, HasDerivAt (fun t => γ_inf t μ) (v_inf s μ) s) ∧
      (∀ μ : Fin 4,
        HasDerivAt (fun t => v_inf t μ) (euclidGeodAccelVec4 S.g (γ_inf s) (v_inf s) μ) s) := by
    intro s
    refine (hasDerivAt_pack44_iff (γ := γ_inf) (v := v_inf)
      (dγ := v_inf s) (dv := euclidGeodAccelVec4 S.g (γ_inf s) (v_inf s)) (s := s)).mp fun j => ?_
    simpa [γ_inf, v_inf, euclidGeodVec8] using hz_lim_ode s j
  have hγ_tend : ∀ s : ℝ, Tendsto (fun m => γ_k (φ m) s) atTop (𝓝 (γ_inf s)) := by
    intro s
    have ht := contDiff_unpackX44.continuous.continuousAt.tendsto.comp (hz_lim_tend s)
    refine ht.congr fun m => ?_
    dsimp [Function.comp_def, z_seq]; rw [unpackX44_pack44]
  have hv_tend : ∀ s : ℝ, Tendsto (fun m => v_k (φ m) s) atTop (𝓝 (v_inf s)) := by
    intro s
    have ht := contDiff_unpackV44.continuous.continuousAt.tendsto.comp (hz_lim_tend s)
    refine ht.congr fun m => ?_
    dsimp [Function.comp_def, z_seq]; rw [unpackV44_pack44]
  have hγ_inf_K : ∀ s : ℝ, spatialProj4 (γ_inf s) ∈ K := by
    intro s
    let N : ℕ := Nat.ceil |s|
    have hs_N : s ∈ Icc (-(N : ℝ)) (N : ℝ) := abs_le.mp (Nat.le_ceil |s|)
    refine hK.isClosed.mem_of_tendsto
      (continuous_spatialProj4.continuousAt.tendsto.comp (hγ_tend s)) ?_
    filter_upwards [eventually_ge_atTop N] with m hm
    have hNL : (N : ℝ) ≤ L_k (φ m) := by
      have h1 : (N : ℝ) ≤ (φ m : ℝ) := by exact_mod_cast le_trans hm (hφ_mono.id_le m)
      linarith [hL_ge (φ m)]
    exact hγ_k_K (φ m) s ⟨by linarith [hs_N.1], by linarith [hs_N.2]⟩
  have hconstr_inf : ∀ s : ℝ,
      euclidSq4 (v_inf s) = 1 ∧
      quadForm4 (S.g (γ_inf s)) (v_inf s) = 0 ∧
      bilinForm4 (S.g (γ_inf s)) (stationaryVec4 (γ_inf s)) (v_inf s) = 0 := by
    intro s
    let N : ℕ := Nat.ceil |s|
    have hs_N : s ∈ Icc (-(N : ℝ)) (N : ℝ) := abs_le.mp (Nat.le_ceil |s|)
    have hΩ_open : IsOpen (stationaryCylinder4 S.Ω₃) := isOpen_stationaryCylinder4 S.isOpen_Ω₃
    have hg_tend : ∀ a b : Fin 4,
        Tendsto (fun m => S.g (γ_k (φ m) s) a b) atTop (𝓝 (S.g (γ_inf s) a b)) := by
      intro a b
      have hga : ContinuousAt (fun y => S.g y a b) (γ_inf s) :=
        ((S.vacuum.smooth a b).contDiffAt
          (hΩ_open.mem_nhds (S.Q_sub_Ω₃ (hγ_inf_Q s)))).continuousAt
      exact hga.tendsto.comp (hγ_tend s)
    have h1 : euclidSq4 (v_inf s) = 1 := by
      have hcont : Continuous euclidSq4 := by
        simpa [sub_zero] using (contDiff_euclidSqFin_sub 4 0).continuous
      have ht := hcont.continuousAt.tendsto.comp (hv_tend s)
      have hev : (euclidSq4 ∘ fun m => v_k (φ m) s) =ᶠ[atTop] fun _ => (1 : ℝ) := by
        filter_upwards [eventually_ge_atTop N] with m hm
        have hNL : (N : ℝ) ≤ L_k (φ m) := by
          have : (N : ℝ) ≤ (φ m : ℝ) := by exact_mod_cast le_trans hm (hφ_mono.id_le m)
          linarith [hL_ge (φ m)]
        exact (hconstr_raw (φ m) _ (h_in_ab (φ m) ⟨by linarith [hs_N.1], by linarith [hs_N.2]⟩)).1
      exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' hev.symm)
    have h2 : quadForm4 (S.g (γ_inf s)) (v_inf s) = 0 := by
      have ht : Tendsto (fun m => quadForm4 (S.g (γ_k (φ m) s)) (v_k (φ m) s)) atTop
          (𝓝 (quadForm4 (S.g (γ_inf s)) (v_inf s))) := by
        unfold quadForm4 bilinForm4
        exact tendsto_finsetSum univ fun α _ => tendsto_finsetSum univ fun β _ =>
          (((continuous_apply α).continuousAt.tendsto.comp (hv_tend s)).mul (hg_tend α β)).mul
            ((continuous_apply β).continuousAt.tendsto.comp (hv_tend s))
      have hev : (fun m => quadForm4 (S.g (γ_k (φ m) s)) (v_k (φ m) s)) =ᶠ[atTop] fun _ => (0 : ℝ) := by
        filter_upwards [eventually_ge_atTop N] with m hm
        have hNL : (N : ℝ) ≤ L_k (φ m) := by
          have : (N : ℝ) ≤ (φ m : ℝ) := by exact_mod_cast le_trans hm (hφ_mono.id_le m)
          linarith [hL_ge (φ m)]
        have hs_L : s ∈ Icc (-L_k (φ m)) (L_k (φ m)) := ⟨by linarith [hs_N.1], by linarith [hs_N.2]⟩
        have hpt : S.g (γ_k (φ m) s) = S.g (γ_raw (φ m) (m_k (φ m) + s)) := by
          have hxΩ : γ_raw (φ m) (m_k (φ m) + s) ∈ stationaryCylinder4 S.Ω₃ :=
            S.Q_sub_Ω₃ (hKQ (hK_raw (φ m) _ (h_in_ab (φ m) hs_L)))
          have h1' : γ_k (φ m) s =
              spacetimePoint4 (γ_k (φ m) s 0) (spatialProj4 (γ_raw (φ m) (m_k (φ m) + s))) := by
            ext ν; refine Fin.cases ?_ ?_ ν <;>
              simp [γ_k, stationaryFlow4, spacetimePoint4, spatialProj4]
          have h2' := (spacetimePoint4_eta (γ_raw (φ m) (m_k (φ m) + s))).symm
          rw [h1', S.metric_spacetimePoint4_eq hxΩ]
          conv_rhs => rw [h2', S.metric_spacetimePoint4_eq hxΩ]
        rw [hpt]
        exact (hconstr_raw (φ m) _ (h_in_ab (φ m) hs_L)).2.1
      exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' hev.symm)
    have h3 : bilinForm4 (S.g (γ_inf s)) (stationaryVec4 (γ_inf s)) (v_inf s) = 0 := by
      have ht : Tendsto
          (fun m => bilinForm4 (S.g (γ_k (φ m) s)) (stationaryVec4 (γ_k (φ m) s)) (v_k (φ m) s))
          atTop (𝓝 (bilinForm4 (S.g (γ_inf s)) (stationaryVec4 (γ_inf s)) (v_inf s))) := by
        unfold bilinForm4 stationaryVec4
        exact tendsto_finsetSum univ fun α _ => tendsto_finsetSum univ fun β _ =>
          (tendsto_const_nhds.mul (hg_tend α β)).mul
            ((continuous_apply β).continuousAt.tendsto.comp (hv_tend s))
      have hev :
          (fun m => bilinForm4 (S.g (γ_k (φ m) s)) (stationaryVec4 (γ_k (φ m) s)) (v_k (φ m) s))
          =ᶠ[atTop] fun _ => (0 : ℝ) := by
        filter_upwards [eventually_ge_atTop N] with m hm
        have hNL : (N : ℝ) ≤ L_k (φ m) := by
          have : (N : ℝ) ≤ (φ m : ℝ) := by exact_mod_cast le_trans hm (hφ_mono.id_le m)
          linarith [hL_ge (φ m)]
        have hs_L : s ∈ Icc (-L_k (φ m)) (L_k (φ m)) := ⟨by linarith [hs_N.1], by linarith [hs_N.2]⟩
        have hpt : S.g (γ_k (φ m) s) = S.g (γ_raw (φ m) (m_k (φ m) + s)) := by
          have hxΩ : γ_raw (φ m) (m_k (φ m) + s) ∈ stationaryCylinder4 S.Ω₃ :=
            S.Q_sub_Ω₃ (hKQ (hK_raw (φ m) _ (h_in_ab (φ m) hs_L)))
          have h1' : γ_k (φ m) s =
              spacetimePoint4 (γ_k (φ m) s 0) (spatialProj4 (γ_raw (φ m) (m_k (φ m) + s))) := by
            ext ν; refine Fin.cases ?_ ?_ ν <;>
              simp [γ_k, stationaryFlow4, spacetimePoint4, spatialProj4]
          have h2' := (spacetimePoint4_eta (γ_raw (φ m) (m_k (φ m) + s))).symm
          rw [h1', S.metric_spacetimePoint4_eq hxΩ]
          conv_rhs => rw [h2', S.metric_spacetimePoint4_eq hxΩ]
        change bilinForm4 (S.g (γ_k (φ m) s)) (basisVec4 0) (v_k (φ m) s) = 0
        rw [hpt]
        exact (hconstr_raw (φ m) _ (h_in_ab (φ m) hs_L)).2.2
      exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' hev.symm)
    exact ⟨h1, h2, h3⟩
  -- Temporal lower bound `|ϑ(γ_inf s) - ϑ(γ_inf 0)| ≥ c_K * |s|` (Radu eq. `(3.23)`)
  obtain ⟨ϑ, hϑ_cd, _, _, hϑ_pderiv_eq, hϑ_causal_ne⟩ := S.exists_equivariant_temporal_function
  have hUQ_open : IsOpen (stationaryCylinder4 S.Q) := isOpen_stationaryCylinder4 S.isOpen_Q
  have hp_ϑ_cd : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (pderiv4 μ ϑ) (stationaryCylinder4 S.Q) := by
    intro μ x hx
    unfold pderiv4
    exact ((ContinuousLinearMap.apply ℝ ℝ (basisVec4 μ)).contDiff.contDiffAt.comp x
      ((hϑ_cd.contDiffAt (hUQ_open.mem_nhds hx)).fderiv_right (by simp))).contDiffWithinAt
  let dϑ_fn : Vec3 × Vec4 → ℝ :=
    fun pw => |dirDeriv4 ϑ (spacetimePoint4 0 pw.1) pw.2|
  have hdϑ_cont : ContinuousOn dϑ_fn (K ×ˢ euclidSphere4) := by
    refine continuous_abs.comp_continuousOn ?_
    unfold dirDeriv4
    refine continuousOn_finsetSum univ fun μ _ => ?_
    have hw_c : ContinuousOn (fun pw : Vec3 × Vec4 => pw.2 μ) (K ×ˢ euclidSphere4) :=
      ((continuous_apply μ).comp continuous_snd).continuousOn
    have hin_c : ContinuousOn (fun pw : Vec3 × Vec4 => spacetimePoint4 0 pw.1) (K ×ˢ euclidSphere4) :=
      (continuous_spacetimePoint4.comp (continuous_const.prodMk continuous_fst)).continuousOn
    have hin_maps : MapsTo (fun pw : Vec3 × Vec4 => spacetimePoint4 0 pw.1)
        (K ×ˢ euclidSphere4) (stationaryCylinder4 S.Q) :=
      fun pw hpw => (mem_stationaryCylinder4_spacetimePoint4 S.Q 0 pw.1).mpr (hKQ hpw.1)
    exact hw_c.mul ((hp_ϑ_cd μ).continuousOn.comp hin_c hin_maps)
  let K_causal : Set (Vec3 × Vec4) :=
    {pw ∈ K ×ˢ euclidSphere4 | quadForm4 (S.g (spacetimePoint4 0 pw.1)) pw.2 = 0}
  have hKc_cpt : IsCompact K_causal := by
    refine (hK.prod isCompact_euclidSphere4).of_isClosed_subset ?_ fun _ h => h.1
    -- `K_causal = (K ×ˢ euclidSphere4) ∩ {quadForm4 = 0}`, use closedness on the compact product
    have hΩ_open : IsOpen (stationaryCylinder4 S.Ω₃) := isOpen_stationaryCylinder4 S.isOpen_Ω₃
    have hq_cont : ContinuousOn
        (fun pw : Vec3 × Vec4 => quadForm4 (S.g (spacetimePoint4 0 pw.1)) pw.2)
        (K ×ˢ euclidSphere4) := by
      unfold quadForm4 bilinForm4
      refine continuousOn_finsetSum univ fun α _ => continuousOn_finsetSum univ fun β _ => ?_
      have hga : ContinuousOn (fun pw : Vec3 × Vec4 => S.g (spacetimePoint4 0 pw.1) α β)
          (K ×ˢ euclidSphere4) :=
        (S.vacuum.smooth α β).continuousOn.comp
          (continuous_spacetimePoint4.comp (continuous_const.prodMk continuous_fst)).continuousOn
          fun pw hpw => (mem_stationaryCylinder4_spacetimePoint4 S.Ω₃ 0 pw.1).mpr
            (S.Q_sub_Ω₃ (hKQ hpw.1))
      exact ((((continuous_apply α).comp continuous_snd).continuousOn).mul hga).mul
        (((continuous_apply β).comp continuous_snd).continuousOn)
    exact hq_cont.preimage_isClosed_of_isClosed
      (hK.isClosed.prod isCompact_euclidSphere4.isClosed) isClosed_singleton
  have h0_Kc : (spatialProj4 (γ_inf 0), v_inf 0) ∈ K_causal := by
    refine ⟨⟨hγ_inf_K 0, (hconstr_inf 0).1⟩, ?_⟩
    have hxΩ : γ_inf 0 ∈ stationaryCylinder4 S.Ω₃ := S.Q_sub_Ω₃ (hγ_inf_Q 0)
    have hpt : S.g (spacetimePoint4 0 (spatialProj4 (γ_inf 0))) = S.g (γ_inf 0) := by
      conv_rhs => rw [← spacetimePoint4_eta (γ_inf 0), S.metric_spacetimePoint4_eq hxΩ]
    dsimp; rw [hpt]; exact (hconstr_inf 0).2.1
  obtain ⟨pw_min, hpw_min_Kc, hmin_dϑ⟩ :=
    hKc_cpt.exists_isMinOn ⟨_, h0_Kc⟩ (hdϑ_cont.mono fun _ h => h.1)
  let c_K : ℝ := dϑ_fn pw_min
  have hc_K_pos : 0 < c_K := by
    dsimp [c_K, dϑ_fn]
    rw [abs_pos]
    have hne0 : pw_min.2 ≠ 0 := by
      intro h0
      have h1 : euclidSq4 pw_min.2 = 1 := hpw_min_Kc.1.2
      rw [h0] at h1; unfold euclidSq4 euclidSqFin at h1; simp at h1
    exact hϑ_causal_ne (spacetimePoint4 0 pw_min.1)
      ((mem_stationaryCylinder4_spacetimePoint4 S.Q 0 pw_min.1).mpr (hKQ hpw_min_Kc.1.1))
      pw_min.2 hne0 (le_of_eq hpw_min_Kc.2)
  have hϑ_γ_hd : ∀ s : ℝ, HasDerivAt (fun t => ϑ (γ_inf t)) (dirDeriv4 ϑ (γ_inf s) (v_inf s)) s := by
    intro s
    have hd : DifferentiableAt ℝ ϑ (γ_inf s) :=
      ((hϑ_cd.contDiffAt (hUQ_open.mem_nhds (hγ_inf_Q s))).of_le
        (by simp)).differentiableAt one_ne_zero
    exact hasDerivAt_comp_vec4 hd (hode_inf s).1
  have hdϑ_ge_cK : ∀ s : ℝ, c_K ≤ |dirDeriv4 ϑ (γ_inf s) (v_inf s)| := by
    intro s
    have hs_Kc : (spatialProj4 (γ_inf s), v_inf s) ∈ K_causal := by
      refine ⟨⟨hγ_inf_K s, (hconstr_inf s).1⟩, ?_⟩
      have hxΩ : γ_inf s ∈ stationaryCylinder4 S.Ω₃ := S.Q_sub_Ω₃ (hγ_inf_Q s)
      have hpt : S.g (spacetimePoint4 0 (spatialProj4 (γ_inf s))) = S.g (γ_inf s) := by
        conv_rhs => rw [← spacetimePoint4_eta (γ_inf s), S.metric_spacetimePoint4_eq hxΩ]
      dsimp; rw [hpt]; exact (hconstr_inf s).2.1
    have hdir_eq : dirDeriv4 ϑ (γ_inf s) (v_inf s) =
        dirDeriv4 ϑ (spacetimePoint4 0 (spatialProj4 (γ_inf s))) (v_inf s) := by
      unfold dirDeriv4
      refine Finset.sum_congr rfl fun μ _ => ?_
      conv_lhs => rw [← spacetimePoint4_eta (γ_inf s),
        hϑ_pderiv_eq (γ_inf s 0) (spatialProj4 (γ_inf s)) (hγ_inf_Q s) μ]
    rw [hdir_eq]
    exact hmin_dϑ hs_Kc
  have hdϑ_cont_s : Continuous (fun s : ℝ => dirDeriv4 ϑ (γ_inf s) (v_inf s)) := by
    unfold dirDeriv4
    refine continuous_finsetSum univ fun μ _ => ?_
    have hp_c : Continuous (fun s : ℝ => pderiv4 μ ϑ (γ_inf s)) :=
      continuous_iff_continuousAt.mpr fun s =>
        ((hp_ϑ_cd μ).contDiffAt (hUQ_open.mem_nhds (hγ_inf_Q s))).continuousAt.comp
          hγ_inf_cd.continuous.continuousAt
    exact ((continuous_apply μ).comp hv_inf_cd.continuous).mul hp_c
  have hϑ_growth : ∀ s : ℝ, c_K * |s| ≤ |ϑ (γ_inf s) - ϑ (γ_inf 0)| := by
    -- `dirDeriv4 ϑ (γ_inf s) (v_inf s)` never vanishes on `ℝ`, so it has the same sign as at `0`
    have hne0_0 : c_K ≤ |dirDeriv4 ϑ (γ_inf 0) (v_inf 0)| := hdϑ_ge_cK 0
    have hsign_const :
        (∀ s : ℝ, c_K ≤ dirDeriv4 ϑ (γ_inf s) (v_inf s)) ∨
        (∀ s : ℝ, dirDeriv4 ϑ (γ_inf s) (v_inf s) ≤ -c_K) := by
      rcases le_abs.mp hne0_0 with hpos0 | hneg0
      · left
        intro s
        rcases le_abs.mp (hdϑ_ge_cK s) with hposs | hnegs
        · exact hposs
        · exfalso
          have hivt : (0 : ℝ) ∈ (fun u => dirDeriv4 ϑ (γ_inf u) (v_inf u)) '' Set.uIcc 0 s := by
            rcases le_total 0 s with h0s | hs0
            · rw [Set.uIcc_of_le h0s]
              exact intermediate_value_Icc' h0s hdϑ_cont_s.continuousOn
                ⟨by linarith, by linarith⟩
            · rw [Set.uIcc_of_ge hs0]
              exact intermediate_value_Icc hs0 hdϑ_cont_s.continuousOn
                ⟨by linarith, by linarith⟩
          obtain ⟨u, _, hu0⟩ := hivt
          dsimp only at hu0
          have := hdϑ_ge_cK u
          rw [hu0, abs_zero] at this
          linarith
      · right
        intro s
        rcases le_abs.mp (hdϑ_ge_cK s) with hposs | hnegs
        · exfalso
          have hivt : (0 : ℝ) ∈ (fun u => dirDeriv4 ϑ (γ_inf u) (v_inf u)) '' Set.uIcc 0 s := by
            rcases le_total 0 s with h0s | hs0
            · rw [Set.uIcc_of_le h0s]
              exact intermediate_value_Icc h0s hdϑ_cont_s.continuousOn
                ⟨by linarith, by linarith⟩
            · rw [Set.uIcc_of_ge hs0]
              exact intermediate_value_Icc' hs0 hdϑ_cont_s.continuousOn
                ⟨by linarith, by linarith⟩
          obtain ⟨u, _, hu0⟩ := hivt
          dsimp only at hu0
          have := hdϑ_ge_cK u
          rw [hu0, abs_zero] at this
          linarith
        · linarith
    intro s
    have hftc : ϑ (γ_inf s) - ϑ (γ_inf 0) =
        ∫ u in (0 : ℝ)..s, dirDeriv4 ϑ (γ_inf u) (v_inf u) :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u _ => hϑ_γ_hd u) (hdϑ_cont_s.intervalIntegrable 0 s)).symm
    rw [hftc]
    rcases hsign_const with hpos | hneg
    · rcases le_total 0 s with h0s | hs0
      · have hm := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) h0s
          (continuous_const.intervalIntegrable 0 s) (hdϑ_cont_s.intervalIntegrable 0 s)
          fun u _ => hpos u
        simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hm
        rw [abs_of_nonneg h0s]
        exact ( by linarith : c_K * s ≤ _ ).trans (le_abs_self _)
      · rw [intervalIntegral.integral_symm, abs_neg]
        have hm := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hs0
          (continuous_const.intervalIntegrable s 0) (hdϑ_cont_s.intervalIntegrable s 0)
          fun u _ => hpos u
        simp only [intervalIntegral.integral_const, smul_eq_mul, zero_sub] at hm
        rw [abs_of_nonpos hs0]
        exact ( by linarith : c_K * (-s) ≤ _ ).trans (le_abs_self _)
    · rcases le_total 0 s with h0s | hs0
      · have hm := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) h0s
          (hdϑ_cont_s.intervalIntegrable 0 s) (continuous_const.intervalIntegrable 0 s)
          fun u _ => hneg u
        simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hm
        rw [abs_of_nonneg h0s]
        exact ( by linarith : c_K * s ≤ - _ ).trans (neg_le_abs _)
      · rw [intervalIntegral.integral_symm, abs_neg]
        have hm := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hs0
          (hdϑ_cont_s.intervalIntegrable s 0) (continuous_const.intervalIntegrable s 0)
          fun u _ => hneg u
        simp only [intervalIntegral.integral_const, smul_eq_mul, zero_sub] at hm
        rw [abs_of_nonpos hs0]
        exact ( by linarith : c_K * (-s) ≤ - _ ).trans (neg_le_abs _)
  -- Reparametrize `γ_inf` to a maximal affine `T`-orthogonal null geodesic `γ_aff : I_aff → E`
  let μ_fn : ℝ → ℝ := fun s => euclidGeodScale4 S.g (γ_inf s) (v_inf s)
  have hμ_cd : ContDiff ℝ (⊤ : ℕ∞) μ_fn := by
    rw [contDiff_iff_contDiffAt]
    intro s
    have hΩ_open : IsOpen (stationaryCylinder4 S.Ω₃) := isOpen_stationaryCylinder4 S.isOpen_Ω₃
    have hdet : ∀ x ∈ stationaryCylinder4 S.Ω₃, (S.g x).det ≠ 0 :=
      fun x hx => ne_of_lt (S.vacuum.lorentzian x hx).det_neg
    dsimp only [μ_fn, euclidGeodScale4]
    refine ContDiffAt.sum fun σ _ => ContDiffAt.sum fun α _ => ContDiffAt.sum fun β _ => ?_
    have hchr : ContDiffAt ℝ (⊤ : ℕ∞) (fun t => christoffel4 S.g (γ_inf t) σ α β) s :=
      ((contDiffOn_christoffel4 hΩ_open S.vacuum.smooth hdet σ α β).contDiffAt
        (hΩ_open.mem_nhds (S.Q_sub_Ω₃ (hγ_inf_Q s)))).comp s hγ_inf_cd.contDiffAt
    have hvc : ∀ m : Fin 4, ContDiffAt ℝ (⊤ : ℕ∞) (fun t => v_inf t m) s :=
      fun m => ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) m).contDiff.comp
        hv_inf_cd).contDiffAt
    exact (((hvc σ).mul hchr).mul (hvc α)).mul (hvc β)
  let M_int : ℝ → ℝ := fun s => ∫ r in (0 : ℝ)..s, μ_fn r
  have hM_hd : ∀ s : ℝ, HasDerivAt M_int (μ_fn s) s :=
    fun s => (hμ_cd.continuous.integral_hasStrictDerivAt 0 s).hasDerivAt
  have hM_cd : ContDiff ℝ (⊤ : ℕ∞) M_int := by
    rw [contDiff_infty_iff_deriv]
    refine ⟨fun s => (hM_hd s).differentiableAt, ?_⟩
    have hder : deriv M_int = μ_fn := funext fun s => (hM_hd s).deriv
    rwa [hder]
  let dτ_fn : ℝ → ℝ := fun s => Real.exp (M_int s)
  have hdτ_cd : ContDiff ℝ (⊤ : ℕ∞) dτ_fn := Real.contDiff_exp.comp hM_cd
  have hdτ_pos : ∀ s : ℝ, 0 < dτ_fn s := fun s => Real.exp_pos _
  have hdτ_hd : ∀ s : ℝ, HasDerivAt dτ_fn (μ_fn s * dτ_fn s) s := by
    intro s
    exact ((hM_hd s).exp).congr_deriv (mul_comm _ _)
  let τ_fn : ℝ → ℝ := fun s => ∫ u in (0 : ℝ)..s, dτ_fn u
  have hτ_hd : ∀ s : ℝ, HasDerivAt τ_fn (dτ_fn s) s :=
    fun s => (hdτ_cd.continuous.integral_hasStrictDerivAt 0 s).hasDerivAt
  have hτ_cd : ContDiff ℝ (⊤ : ℕ∞) τ_fn := by
    rw [contDiff_infty_iff_deriv]
    refine ⟨fun s => (hτ_hd s).differentiableAt, ?_⟩
    have hder : deriv τ_fn = dτ_fn := funext fun s => (hτ_hd s).deriv
    rwa [hder]
  have hτ_0 : τ_fn 0 = 0 := intervalIntegral.integral_same
  have hτ_mono : StrictMono τ_fn :=
    strictMono_of_deriv_pos fun s => by rw [(hτ_hd s).deriv]; exact hdτ_pos s
  let I_aff : Set ℝ := Set.range τ_fn
  let s_inv : ℝ → ℝ := Function.invFun τ_fn
  have hs_inv_left : ∀ s : ℝ, s_inv (τ_fn s) = s := Function.leftInverse_invFun hτ_mono.injective
  have hs_inv_right : ∀ y ∈ I_aff, τ_fn (s_inv y) = y := by
    rintro y ⟨s, rfl⟩; rw [hs_inv_left]
  -- Local inverse theorem gives `IsOpen I_aff`, `ContDiffOn ℝ (⊤ : ℕ∞) s_inv I_aff`, and `HasDerivAt s_inv`
  have hloc_inv : ∀ s : ℝ,
      (∃ U_y ∈ 𝓝 (τ_fn s), U_y ⊆ I_aff) ∧
      ContDiffAt ℝ (⊤ : ℕ∞) s_inv (τ_fn s) ∧
      HasDerivAt s_inv ((dτ_fn s)⁻¹) (τ_fn s) := by
    intro s
    let f'_equiv : ℝ ≃L[ℝ] ℝ :=
      ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (dτ_fn s) (ne_of_gt (hdτ_pos s)))
    have hf' : HasFDerivAt τ_fn (f'_equiv : ℝ →L[ℝ] ℝ) s := by
      have h1 := (hτ_hd s).hasFDerivAt
      convert h1 using 1
      ext; simp [f'_equiv, ContinuousLinearEquiv.unitsEquivAut]
    have hcd_at : ContDiffAt ℝ (⊤ : ℕ∞) τ_fn s := hτ_cd.contDiffAt
    let e := hcd_at.toOpenPartialHomeomorph τ_fn hf' (by simp)
    have h_tgt_nhds : e.target ∈ 𝓝 (τ_fn s) :=
      e.open_target.mem_nhds (hcd_at.image_mem_toOpenPartialHomeomorph_target hf' (by simp))
    have h_tgt_sub : e.target ⊆ I_aff := by
      intro y hy
      exact ⟨e.symm y, e.right_inv hy⟩
    have hev_inv : s_inv =ᶠ[𝓝 (τ_fn s)] hcd_at.localInverse hf' (by simp) := by
      filter_upwards [h_tgt_nhds] with y hy
      apply hτ_mono.injective
      rw [hs_inv_right y (h_tgt_sub hy)]
      exact (e.right_inv hy).symm
    have hcd_inv : ContDiffAt ℝ (⊤ : ℕ∞) s_inv (τ_fn s) :=
      (hcd_at.to_localInverse hf' (by simp)).congr_of_eventuallyEq hev_inv
    have hhd_inv : HasDerivAt s_inv ((dτ_fn s)⁻¹) (τ_fn s) :=
      HasDerivAt.of_local_left_inverse (f := τ_fn) hcd_inv.continuousAt
        (by rw [hs_inv_left s]; exact hτ_hd s)
        (ne_of_gt (hdτ_pos s))
        (by filter_upwards [h_tgt_nhds] with y hy; exact hs_inv_right y (h_tgt_sub hy))
    exact ⟨⟨e.target, h_tgt_nhds, h_tgt_sub⟩, hcd_inv, hhd_inv⟩
  have hI_open : IsOpen I_aff := by
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨s, rfl⟩
    obtain ⟨⟨U_y, hU_nhds, hU_sub⟩, _, _⟩ := hloc_inv s
    exact mem_of_superset hU_nhds hU_sub
  have hI_ord : OrdConnected I_aff := by
    refine ⟨?_⟩
    rintro _ ⟨s₁, rfl⟩ _ ⟨s₂, rfl⟩ y hy
    rcases le_total s₁ s₂ with h12 | h21
    · exact Set.image_subset_range τ_fn (Icc s₁ s₂)
        (intermediate_value_Icc h12 hτ_cd.continuous.continuousOn hy)
    · rcases lt_or_eq_of_le h21 with hlt | rfl
      · exfalso
        have := hτ_mono hlt
        linarith [hy.1, hy.2]
      · exact ⟨s₂, (le_antisymm hy.2 hy.1).symm⟩
  let γ_aff : ℝ → Vec4 := fun y => γ_inf (s_inv y)
  have hγ_aff_cd : ∀ μ : Fin 4, ContDiffOn ℝ 2 (fun y => γ_aff y μ) I_aff := by
    intro μ y hy
    obtain ⟨s, rfl⟩ := hy
    have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun z => γ_aff z μ) (τ_fn s) :=
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) μ).contDiff.comp
        hγ_inf_cd).contDiffAt).comp (τ_fn s) (hloc_inv s).2.1
    exact (h1.of_le (by simp)).contDiffWithinAt
  have hγ_aff_hd : ∀ s : ℝ, ∀ μ : Fin 4,
      HasDerivAt (fun y => γ_aff y μ) ((dτ_fn s)⁻¹ * v_inf s μ) (τ_fn s) := by
    intro s μ
    have hc := HasDerivAt.comp (τ_fn s)
      (by rw [hs_inv_left s]; exact (hode_inf s).1 μ) (hloc_inv s).2.2
    simpa only [γ_aff, Function.comp_def, mul_comm] using hc
  have hγ_aff_deriv : ∀ s : ℝ, ∀ μ : Fin 4,
      deriv (fun y => γ_aff y μ) (τ_fn s) = (dτ_fn s)⁻¹ * v_inf s μ :=
    fun s μ => (hγ_aff_hd s μ).deriv
  have hγ_aff_accel : ∀ y ∈ I_aff, geodesicAccel4 S.g γ_aff y = 0 := by
    rintro _ ⟨s, rfl⟩
    ext σ
    dsimp only [geodesicAccel4, Pi.zero_apply]
    have hinv_hd : HasDerivAt (fun u => (dτ_fn u)⁻¹ * v_inf u σ)
        ((-(μ_fn s * dτ_fn s) / (dτ_fn s) ^ 2) * v_inf s σ +
         (dτ_fn s)⁻¹ * euclidGeodAccelVec4 S.g (γ_inf s) (v_inf s) σ) s :=
      ((hdτ_hd s).inv (ne_of_gt (hdτ_pos s))).fun_mul ((hode_inf s).2 σ)
    have hcomp_hd := HasDerivAt.comp (τ_fn s)
      (by rw [hs_inv_left s]; exact hinv_hd) (hloc_inv s).2.2
    have hev_d : (fun z => deriv (fun y => γ_aff y σ) z) =ᶠ[𝓝 (τ_fn s)]
        fun z => (dτ_fn (s_inv z))⁻¹ * v_inf (s_inv z) σ := by
      have hs_mem : τ_fn s ∈ I_aff := ⟨s, rfl⟩
      filter_upwards [hI_open.mem_nhds hs_mem] with z ⟨u, hu⟩
      rw [← hu, hγ_aff_deriv u σ, hs_inv_left u]
    have hd2 : deriv (fun z => deriv (fun y => γ_aff y σ) z) (τ_fn s) =
        ((( -(μ_fn s * dτ_fn s) / (dτ_fn s) ^ 2) * v_inf s σ +
          (dτ_fn s)⁻¹ * euclidGeodAccelVec4 S.g (γ_inf s) (v_inf s) σ) * (dτ_fn s)⁻¹) :=
      (hcomp_hd.congr_of_eventuallyEq hev_d).deriv
    rw [hd2]
    simp_rw [hγ_aff_deriv s]
    have hpt : γ_aff (τ_fn s) = γ_inf s := by dsimp [γ_aff]; rw [hs_inv_left]
    rw [hpt]
    dsimp only [euclidGeodAccelVec4, μ_fn]
    have hdτ_ne : dτ_fn s ≠ 0 := ne_of_gt (hdτ_pos s)
    simp only [Fin.sum_univ_four]
    field_simp [hdτ_ne]; ring
  have hgeo_aff : IsAffineGeodesicOn4 S.g (stationaryCylinder4 S.Q) I_aff γ_aff :=
    { open_interval := hI_open
      connected_interval := hI_ord
      nonempty_interval := ⟨0, ⟨0, hτ_0⟩⟩
      smooth_curve := hγ_aff_cd
      in_domain := by rintro _ ⟨s, rfl⟩; dsimp [γ_aff]; rw [hs_inv_left]; exact hγ_inf_Q s
      nonconstant := by
        refine ⟨τ_fn 0, ⟨0, rfl⟩, ?_⟩
        intro h0
        have h1 : euclidSq4 (v_inf 0) = 1 := (hconstr_inf 0).1
        have hv0 : v_inf 0 = 0 := by
          ext μ
          have hm := congr_fun h0 μ
          dsimp at hm
          rw [hγ_aff_deriv 0 μ] at hm
          exact (mul_eq_zero.mp hm).resolve_left (inv_ne_zero (ne_of_gt (hdτ_pos 0)))
        rw [hv0] at h1; unfold euclidSq4 euclidSqFin at h1; simp at h1
      accel_zero := hγ_aff_accel }
  have hmax_aff : IsMaximalAffineGeodesicOn4 S.g (stationaryCylinder4 S.Q) I_aff γ_aff := by
    refine ⟨hgeo_aff, fun I' γ' hgeo' hsub hagree => ?_⟩
    apply Set.Subset.antisymm _ hsub
    intro y₁ hy₁
    by_contra hy₁_not
    have h0_I_aff : (0 : ℝ) ∈ I_aff := ⟨0, hτ_0⟩
    have h0_I' : (0 : ℝ) ∈ I' := hsub h0_I_aff
    have hγ'_cont : ContinuousOn γ' I' :=
      continuousOn_pi.mpr fun μ => (hgeo'.smooth_curve μ).continuousOn
    rcases lt_trichotomy 0 y₁ with h0y₁ | rfl | hy₁0
    · have hbdd : ∀ s : ℝ, τ_fn s < y₁ := by
        intro s
        by_contra hge; push Not at hge
        rcases le_or_gt 0 (τ_fn s) with h0τ | hτ0
        · exact hy₁_not (hI_ord.out h0_I_aff ⟨s, rfl⟩ ⟨le_of_lt h0y₁, hge⟩)
        · linarith
      have hbdd_range : BddAbove I_aff := ⟨y₁, by rintro _ ⟨s, rfl⟩; exact le_of_lt (hbdd s)⟩
      let b : ℝ := sSup I_aff
      have hb_ge0 : 0 ≤ b := le_csSup hbdd_range h0_I_aff
      have hb_le : b ≤ y₁ := csSup_le ⟨0, h0_I_aff⟩ (by rintro _ ⟨s, rfl⟩; exact le_of_lt (hbdd s))
      have hb_I' : b ∈ I' := hgeo'.connected_interval.out h0_I' hy₁ ⟨hb_ge0, hb_le⟩
      have hτ_tend : Tendsto τ_fn atTop (𝓝 b) :=
        tendsto_atTop_ciSup hτ_mono.monotone hbdd_range
      have hγ'_at : ContinuousAt γ' b :=
        hγ'_cont.continuousAt (hgeo'.open_interval.mem_nhds hb_I')
      have hϑ_at : ContinuousAt ϑ (γ' b) :=
        (hϑ_cd.contDiffAt (hUQ_open.mem_nhds (hgeo'.in_domain b hb_I'))).continuousAt
      have hϑ_tend : Tendsto (fun s : ℝ => ϑ (γ_inf s)) atTop (𝓝 (ϑ (γ' b))) := by
        have ht := (hϑ_at.comp hγ'_at).tendsto.comp hτ_tend
        refine ht.congr fun s => ?_
        dsimp [Function.comp_def]
        rw [hagree (τ_fn s) ⟨s, rfl⟩]
        dsimp [γ_aff]; rw [hs_inv_left]
      have hlim_sub : Tendsto (fun s : ℝ => |ϑ (γ_inf s) - ϑ (γ_inf 0)|) atTop
          (𝓝 |ϑ (γ' b) - ϑ (γ_inf 0)|) :=
        (hϑ_tend.sub tendsto_const_nhds).abs
      let s_big : ℝ := (|ϑ (γ' b) - ϑ (γ_inf 0)| + 2) / c_K
      have hs_big_pos : 0 < s_big := div_pos (by positivity) hc_K_pos
      obtain ⟨s, hs_lt, hs_ge⟩ :=
        ((tendsto_order.mp hlim_sub).2 (|ϑ (γ' b) - ϑ (γ_inf 0)| + 1)
          (by linarith)).and (eventually_ge_atTop s_big) |>.exists
      have hgr := hϑ_growth s
      rw [abs_of_pos (lt_of_lt_of_le hs_big_pos hs_ge)] at hgr
      have hmul : |ϑ (γ' b) - ϑ (γ_inf 0)| + 2 ≤ c_K * s := by
        have := mul_le_mul_of_nonneg_left hs_ge (le_of_lt hc_K_pos)
        dsimp [s_big] at this
        rwa [mul_div_cancel₀ _ (ne_of_gt hc_K_pos)] at this
      linarith
    · exact hy₁_not h0_I_aff
    · have hbdd : ∀ s : ℝ, y₁ < τ_fn s := by
        intro s
        by_contra hle; push Not at hle
        rcases le_or_gt (τ_fn s) 0 with hτ0 | h0τ
        · exact hy₁_not (hI_ord.out ⟨s, rfl⟩ h0_I_aff ⟨hle, le_of_lt hy₁0⟩)
        · linarith
      let neg_τ : ℝ → ℝ := fun u => -τ_fn (-u)
      have hneg_mono : Monotone neg_τ := fun u₁ u₂ hu =>
        neg_le_neg (hτ_mono.monotone (neg_le_neg hu))
      have hneg_bdd : BddAbove (Set.range neg_τ) :=
        ⟨-y₁, by rintro _ ⟨u, rfl⟩; exact neg_le_neg (le_of_lt (hbdd (-u)))⟩
      let B : ℝ := sSup (Set.range neg_τ)
      let a : ℝ := -B
      have hB_ge0 : 0 ≤ B := le_csSup hneg_bdd ⟨0, by dsimp [neg_τ]; simp [hτ_0]⟩
      have hB_le : B ≤ -y₁ :=
        csSup_le ⟨0, ⟨0, by dsimp [neg_τ]; simp [hτ_0]⟩⟩
          (by rintro _ ⟨u, rfl⟩; exact neg_le_neg (le_of_lt (hbdd (-u))))
      have ha_I' : a ∈ I' :=
        hgeo'.connected_interval.out hy₁ h0_I' ⟨by dsimp [a]; linarith, by dsimp [a]; linarith⟩
      have hneg_tend : Tendsto neg_τ atTop (𝓝 B) :=
        tendsto_atTop_ciSup hneg_mono hneg_bdd
      have hτ_neg_tend : Tendsto (fun u : ℝ => τ_fn (-u)) atTop (𝓝 a) := by
        simpa [neg_τ, a] using hneg_tend.neg
      have hγ'_at : ContinuousAt γ' a :=
        hγ'_cont.continuousAt (hgeo'.open_interval.mem_nhds ha_I')
      have hϑ_at : ContinuousAt ϑ (γ' a) :=
        (hϑ_cd.contDiffAt (hUQ_open.mem_nhds (hgeo'.in_domain a ha_I'))).continuousAt
      have hϑ_tend : Tendsto (fun u : ℝ => ϑ (γ_inf (-u))) atTop (𝓝 (ϑ (γ' a))) := by
        have ht := (hϑ_at.comp hγ'_at).tendsto.comp hτ_neg_tend
        refine ht.congr fun u => ?_
        dsimp [Function.comp_def]
        rw [hagree (τ_fn (-u)) ⟨-u, rfl⟩]
        dsimp [γ_aff]; rw [hs_inv_left]
      have hlim_sub : Tendsto (fun u : ℝ => |ϑ (γ_inf (-u)) - ϑ (γ_inf 0)|) atTop
          (𝓝 |ϑ (γ' a) - ϑ (γ_inf 0)|) :=
        (hϑ_tend.sub tendsto_const_nhds).abs
      let u_big : ℝ := (|ϑ (γ' a) - ϑ (γ_inf 0)| + 2) / c_K
      have hu_big_pos : 0 < u_big := div_pos (by positivity) hc_K_pos
      obtain ⟨u, hu_lt, hu_ge⟩ :=
        ((tendsto_order.mp hlim_sub).2 (|ϑ (γ' a) - ϑ (γ_inf 0)| + 1)
          (by linarith)).and (eventually_ge_atTop u_big) |>.exists
      have hgr := hϑ_growth (-u)
      rw [abs_neg, abs_of_pos (lt_of_lt_of_le hu_big_pos hu_ge)] at hgr
      have hmul : |ϑ (γ' a) - ϑ (γ_inf 0)| + 2 ≤ c_K * u := by
        have := mul_le_mul_of_nonneg_left hu_ge (le_of_lt hc_K_pos)
        dsimp [u_big] at this
        rwa [mul_div_cancel₀ _ (ne_of_gt hc_K_pos)] at this
      linarith
  have hmax_null : IsMaximalTOrthogonalNullGeodesicOn4 S.g
      (stationaryCylinder4 S.Q) stationaryVec4 I_aff γ_aff :=
    { maximal_geodesic := hmax_aff
      null_tangent := by
        rintro _ ⟨s, rfl⟩
        have hvel : (fun μ : Fin 4 => deriv (fun u => γ_aff u μ) (τ_fn s)) =
            (dτ_fn s)⁻¹ • v_inf s := funext fun μ => hγ_aff_deriv s μ
        have hpt : γ_aff (τ_fn s) = γ_inf s := by dsimp [γ_aff]; rw [hs_inv_left]
        rw [hvel, hpt]
        unfold quadForm4
        rw [bilinForm4_smul_left, bilinForm4_smul_right]
        change (dτ_fn s)⁻¹ * ((dτ_fn s)⁻¹ * quadForm4 (S.g (γ_inf s)) (v_inf s)) = 0
        rw [(hconstr_inf s).2.1]; ring
      orthogonal_T := by
        rintro _ ⟨s, rfl⟩
        have hvel : (fun μ : Fin 4 => deriv (fun u => γ_aff u μ) (τ_fn s)) =
            (dτ_fn s)⁻¹ • v_inf s := funext fun μ => hγ_aff_deriv s μ
        have hpt : γ_aff (τ_fn s) = γ_inf s := by dsimp [γ_aff]; rw [hs_inv_left]
        rw [hvel, hpt, bilinForm4_smul_right, (hconstr_inf s).2.2, mul_zero] }
  exact S.orthogonal_nontrapping I_aff γ_aff hmax_null
    ⟨K, hK, hKQ, by rintro _ ⟨s, rfl⟩; dsimp [γ_aff]; rw [hs_inv_left]; exact hγ_inf_K s⟩

/-! ### 3. Quotient null pregeodesic lifting, 3D Lorentzian algebra, and Radu Proposition 3.4 -/

lemma hasDerivAt_comp_vec3 {f : Vec3 → ℝ} {γ : ℝ → Vec3} {v : Vec3} {s : ℝ}
    (hf : DifferentiableAt ℝ f (γ s))
    (hγ : ∀ i : Fin 3, HasDerivAt (fun t => γ t i) (v i) s) :
    HasDerivAt (fun t => f (γ t)) (dirDeriv3 f (γ s) v) s := by
  have hγ_vec : HasDerivAt γ v s := by
    have heq : γ = fun t => ∑ i : Fin 3, (γ t i) • basisVec3 i := by
      ext t j; exact congr_fun (vec3_eq_sum_basisVec3 (γ t)) j
    have hv_eq : v = ∑ i : Fin 3, (v i) • basisVec3 i := vec3_eq_sum_basisVec3 v
    rw [heq, hv_eq]
    exact HasDerivAt.fun_sum fun i _ => (hγ i).smul_const (basisVec3 i)
  have hc := hf.hasFDerivAt.comp_hasDerivAt s hγ_vec
  refine hc.congr_deriv ?_
  unfold dirDeriv3 pderiv3
  conv_lhs => rw [vec3_eq_sum_basisVec3 v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul]

lemma contDiffOn_pderiv3_top (u : Fin 3) {Ω : Set Vec3} (hΩ : IsOpen Ω)
    {f : Vec3 → ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f Ω) :
    ContDiffOn ℝ (⊤ : ℕ∞) (pderiv3 u f) Ω := by
  intro q hq
  unfold pderiv3
  have hat : ContDiffAt ℝ (⊤ : ℕ∞) f q := hf.contDiffAt (hΩ.mem_nhds hq)
  exact ((ContinuousLinearMap.apply ℝ ℝ (basisVec3 u)).contDiff.contDiffAt.comp q
    (hat.fderiv_right (by simp))).contDiffWithinAt

lemma contDiffAt_matrix_det3 {n : ℕ∞ω} {M : Vec3 → Matrix (Fin 3) (Fin 3) ℝ} {q : Vec3}
    (hM : ∀ a b : Fin 3, ContDiffAt ℝ n (fun z => M z a b) q) :
    ContDiffAt ℝ n (fun z => (M z).det) q := by
  have heq : (fun z => (M z).det) =
      fun z =>
        M z 0 0 * (M z 1 1 * M z 2 2 - M z 1 2 * M z 2 1) -
        M z 0 1 * (M z 1 0 * M z 2 2 - M z 1 2 * M z 2 0) +
        M z 0 2 * (M z 1 0 * M z 2 1 - M z 1 1 * M z 2 0) := by
    ext z; rw [Matrix.det_fin_three]; ring
  rw [heq]
  exact (((hM 0 0).mul (((hM 1 1).mul (hM 2 2)).sub ((hM 1 2).mul (hM 2 1)))).sub
    ((hM 0 1).mul (((hM 1 0).mul (hM 2 2)).sub ((hM 1 2).mul (hM 2 0))))).add
    ((hM 0 2).mul (((hM 1 0).mul (hM 2 1)).sub ((hM 1 1).mul (hM 2 0))))

lemma contDiffAt_matrix_inv_entry3 {n : ℕ∞ω} {M : Vec3 → Matrix (Fin 3) (Fin 3) ℝ} {q : Vec3}
    (hM : ∀ a b : Fin 3, ContDiffAt ℝ n (fun z => M z a b) q)
    (hdet : (M q).det ≠ 0) (i j : Fin 3) :
    ContDiffAt ℝ n (fun z => (M z)⁻¹ i j) q := by
  have heq : (fun z => (M z)⁻¹ i j) =
      fun z => ((M z).det)⁻¹ * ((M z).updateRow j (Pi.single i 1)).det := by
    ext z; simp [Matrix.inv_def, Matrix.adjugate_apply]
  rw [heq]
  have hdet1 : ContDiffAt ℝ n (fun z => (M z).det) q := contDiffAt_matrix_det3 hM
  have hdet2 : ContDiffAt ℝ n (fun z => ((M z).updateRow j (Pi.single i 1)).det) q := by
    refine contDiffAt_matrix_det3 fun a b => ?_
    by_cases ha : a = j
    · subst ha; simp only [Matrix.updateRow_self]; exact contDiffAt_const
    · simp only [Matrix.updateRow_ne ha]; exact hM a b
  exact (hdet1.inv hdet).mul hdet2

lemma contDiffOn_christoffel3 {h : Sym2Field3} {Ω : Set Vec3}
    (hΩ : IsOpen Ω)
    (hh : ∀ i j : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun q => h q i j) Ω)
    (hdet : ∀ q ∈ Ω, (h q).det ≠ 0) (k i j : Fin 3) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun q => christoffel3 h q k i j) Ω := by
  intro q hq
  have hhat : ∀ a b : Fin 3, ContDiffAt ℝ (⊤ : ℕ∞) (fun z => h z a b) q :=
    fun a b => (hh a b).contDiffAt (hΩ.mem_nhds hq)
  have hdh : ∀ u a b : Fin 3, ContDiffAt ℝ (⊤ : ℕ∞) (pderiv3 u (fun z => h z a b)) q :=
    fun u a b => (contDiffOn_pderiv3_top u hΩ (hh a b)).contDiffAt (hΩ.mem_nhds hq)
  unfold christoffel3
  refine (contDiffAt_const.mul (ContDiffAt.sum fun s _ => ?_)).contDiffWithinAt
  exact (contDiffAt_matrix_inv_entry3 hhat (hdet q hq) k s).mul
    (((hdh i j s).add (hdh j i s)).sub (hdh s i j))

lemma contDiffOn_christoffel3_quotientMetric3
    (S : RotatingDegenerateVacuumExterior4) (k i j : Fin 3) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun q => christoffel3 (quotientMetric3 S) q k i j)
      S.openErgoregion3 := by
  refine contDiffOn_christoffel3 S.isOpen_openErgoregion3
    (fun a b => (contDiffOn_quotientMetric3 S a b).mono fun q hq => S.Q_sub_Ω₃ hq.1)
    (fun q hq => ne_of_lt (isLorentzianMatrix3_quotientMetric3 S hq).det_neg) k i j

lemma pderiv3_quotientMetric3_eq_christoffel_sum
    (S : RotatingDegenerateVacuumExterior4) {q : Vec3} (hq : q ∈ S.openErgoregion3)
    (u a b : Fin 3) :
    let h := quotientMetric3 S
    pderiv3 u (fun y => h y a b) q =
      ∑ s : Fin 3, (christoffel3 h q s u a * h q s b + christoffel3 h q s u b * h q a s) := by
  intro h
  have hlor : IsLorentzianMatrix3 (h q) := isLorentzianMatrix3_quotientMetric3 S hq
  have hu : IsUnit (h q).det := isUnit_iff_ne_zero.mpr (ne_of_lt hlor.det_neg)
  have hsym : ∀ i j : Fin 3, h q i j = h q j i := fun i j => by
    have := congr_fun (congr_fun hlor.symm j) i
    simpa [Matrix.transpose_apply] using this
  have hH_mul_inv : ∀ i j : Fin 3,
      (∑ s : Fin 3, h q i s * (h q)⁻¹ s j) = if i = j then 1 else 0 := fun i j => by
    have := congr_fun (congr_fun (Matrix.mul_nonsing_inv (h q) hu) i) j
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  have hlow : ∀ m i j : Fin 3,
      (∑ s : Fin 3, h q m s * christoffel3 h q s i j) =
        (1 / 2 : ℝ) *
          (pderiv3 i (fun y => h y j m) q +
           pderiv3 j (fun y => h y i m) q -
           pderiv3 m (fun y => h y i j) q) := by
    intro m i j
    unfold christoffel3
    have hrw :
        (∑ s : Fin 3, h q m s *
          ((1 / 2 : ℝ) * ∑ r : Fin 3, (h q)⁻¹ s r *
            (pderiv3 i (fun y => h y j r) q +
             pderiv3 j (fun y => h y i r) q -
             pderiv3 r (fun y => h y i j) q))) =
        (1 / 2 : ℝ) * ∑ r : Fin 3, (∑ s : Fin 3, h q m s * (h q)⁻¹ s r) *
          (pderiv3 i (fun y => h y j r) q +
           pderiv3 j (fun y => h y i r) q -
           pderiv3 r (fun y => h y i j) q) := by
      simp only [Fin.sum_univ_three]; ring
    rw [hrw]; simp [hH_mul_inv]
  have hp_sym : ∀ m i j : Fin 3,
      pderiv3 m (fun y => h y j i) q = pderiv3 m (fun y => h y i j) q := by
    intro m i j
    refine pderiv3_eq_of_eventuallyEq ?_ m
    filter_upwards [S.isOpen_openErgoregion3.mem_nhds hq] with y hy
    have := congr_fun (congr_fun (isLorentzianMatrix3_quotientMetric3 S hy).symm i) j
    simpa [Matrix.transpose_apply] using this
  have hrw :
      (∑ s : Fin 3, (christoffel3 h q s u a * h q s b + christoffel3 h q s u b * h q a s)) =
        (∑ s : Fin 3, h q b s * christoffel3 h q s u a) +
        (∑ s : Fin 3, h q a s * christoffel3 h q s u b) := by
    rw [Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun s _ => ?_; rw [hsym s b, mul_comm]
    · refine Finset.sum_congr rfl fun s _ => ?_; rw [mul_comm]
  rw [hrw, hlow b u a, hlow a u b, hp_sym b a u, hp_sym a b u, hp_sym u b a]
  ring

/-- In any 3D Lorentzian inner product space `(ℝ³, M)`, if `v ≠ 0` is `M`-null and `a` is `M`-null
and `M`-orthogonal to `v`, then `a` is a scalar multiple of `v`. -/
lemma lorentzian3_null_orth_null_collinear {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : IsLorentzianMatrix3 M) {v a : Vec3}
    (hv_ne : v ≠ 0) (hv_null : quadForm3 M v = 0)
    (ha_null : quadForm3 M a = 0) (hva_orth : bilinForm3 M v a = 0) :
    ∃ b : ℝ, a = b • v := by
  obtain ⟨t, _, ht_pos⟩ := hM.timelike_split
  have hsym : ∀ x y : Vec3, bilinForm3 M x y = bilinForm3 M y x := by
    intro x y
    have hMs : ∀ i j : Fin 3, M j i = M i j := fun i j => by
      have := congr_fun (congr_fun hM.symm i) j
      simpa [Matrix.transpose_apply] using this
    unfold bilinForm3
    simp only [Fin.sum_univ_three]
    rw [hMs 1 0, hMs 2 0, hMs 2 1]; ring
  have htv_ne : bilinForm3 M t v ≠ 0 := by
    intro h0
    have := ht_pos v h0 hv_ne
    linarith [hv_null]
  let b : ℝ := bilinForm3 M t a / bilinForm3 M t v
  let w : Vec3 := a - b • v
  have htw_orth : bilinForm3 M t w = 0 := by
    have hlin : bilinForm3 M t w = bilinForm3 M t a - b * bilinForm3 M t v := by
      dsimp [w]; unfold bilinForm3
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
    rw [hlin]
    dsimp [b]; field_simp [htv_ne]; ring
  have hw_null : quadForm3 M w = 0 := by
    have hquad : quadForm3 M w =
        quadForm3 M a - b * (bilinForm3 M a v + bilinForm3 M v a) + b ^ 2 * quadForm3 M v := by
      dsimp [w]; unfold quadForm3 bilinForm3
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
    rw [hquad, hsym a v, ha_null, hva_orth, hv_null]; ring
  have hw_zero : w = 0 := by
    by_contra hw_ne
    have := ht_pos w htw_orth hw_ne
    linarith [hw_null]
  refine ⟨b, ?_⟩
  ext i
  have hi := congr_fun hw_zero i
  dsimp [w] at hi ⊢
  linarith

/-- In any 3D Lorentzian inner product space `(ℝ³, M)`, the `M`-orthogonal complement of ANY
unit timelike vector `u` (`M(u, u) = -1`) is strictly positive definite. -/
lemma lorentzian3_pos_on_orth_unit_timelike {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : IsLorentzianMatrix3 M) {u w : Vec3}
    (hu_unit : quadForm3 M u = -1) (huw_orth : bilinForm3 M u w = 0) (hw_ne : w ≠ 0) :
    0 < quadForm3 M w := by
  obtain ⟨t, _, ht_pos⟩ := hM.timelike_split
  have hMs : ∀ i j : Fin 3, M j i = M i j := fun i j => by
    have := congr_fun (congr_fun hM.symm i) j
    simpa [Matrix.transpose_apply] using this
  by_cases htw : bilinForm3 M t w = 0
  · exact ht_pos w htw hw_ne
  · let α : ℝ := bilinForm3 M t u
    let β : ℝ := bilinForm3 M t w
    let z : Vec3 := α • w - β • u
    have htz : bilinForm3 M t z = 0 := by
      dsimp [z, α, β]; unfold bilinForm3
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
    have hz_ne : z ≠ 0 := by
      intro hz0
      have huz : bilinForm3 M u z = 0 := by
        rw [hz0]; unfold bilinForm3; simp
      have huz_exp : bilinForm3 M u z = α * bilinForm3 M u w - β * quadForm3 M u := by
        dsimp [z]; unfold quadForm3 bilinForm3
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
      rw [huz_exp, huw_orth, hu_unit] at huz
      apply htw; dsimp [β] at huz; linarith
    have hz_pos : 0 < quadForm3 M z := ht_pos z htz hz_ne
    have hwu : bilinForm3 M w u = 0 := by
      have hsym : bilinForm3 M w u = bilinForm3 M u w := by
        unfold bilinForm3; simp only [Fin.sum_univ_three]
        rw [hMs 1 0, hMs 2 0, hMs 2 1]; ring
      rw [hsym, huw_orth]
    have hz_quad : quadForm3 M z =
        α ^ 2 * quadForm3 M w - α * β * (bilinForm3 M w u + bilinForm3 M u w) +
        β ^ 2 * quadForm3 M u := by
      dsimp [z]; unfold quadForm3 bilinForm3
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
    rw [hz_quad, hwu, huw_orth, hu_unit] at hz_pos
    have hβ_pos : 0 < β ^ 2 := sq_pos_of_ne_zero htw
    have hαw_pos : 0 < α ^ 2 * quadForm3 M w := by linarith
    by_contra hnot
    push Not at hnot
    have : α ^ 2 * quadForm3 M w ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg α) hnot
    linarith

/-- Uniform Euclidean coercivity of `quotientMetric3 S` on `u^{⊥_h}` over a compact subset
`K ⊆ S.openErgoregion3` for unit `h`-timelike vectors `u` of bounded Euclidean norm. -/
lemma quotientMetric3_orth_unit_timelike_coercive_of_compact
    (S : RotatingDegenerateVacuumExterior4)
    {K : Set Vec3} (hK : IsCompact K) (hK_erg : K ⊆ S.openErgoregion3) (C_u : ℝ) :
    ∃ c_orth : ℝ, 0 < c_orth ∧
      ∀ q ∈ K, ∀ u w : Vec3,
        quadForm3 (quotientMetric3 S q) u = -1 →
        euclidSqFin 3 u ≤ C_u ^ 2 →
        bilinForm3 (quotientMetric3 S q) u w = 0 →
        c_orth * euclidSqFin 3 w ≤ quadForm3 (quotientMetric3 S q) w := by
  let h := quotientMetric3 S
  let R_u : ℝ := |C_u| + 1
  have hRu_nn : 0 ≤ R_u := by dsimp [R_u]; positivity
  let B_u : Set Vec3 := closedBall (0 : Vec3) R_u
  let S_w : Set Vec3 := {w : Vec3 | euclidSqFin 3 w = 1}
  have hSw_sub : S_w ⊆ closedBall (0 : Vec3) 1 := by
    intro w hw
    have hw' : euclidSqFin 3 w = 1 := hw
    rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i; rw [Real.norm_eq_abs]
    have hi : (w i) ^ 2 ≤ euclidSqFin 3 w :=
      Finset.single_le_sum (f := fun j : Fin 3 => (w j) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    have hsq : (w i) ^ 2 ≤ 1 ^ 2 := by nlinarith [hi, hw']
    have habs := Real.sqrt_le_sqrt hsq
    simpa [Real.sqrt_sq_eq_abs] using habs
  have hSw_closed : IsClosed S_w := by
    have hc : Continuous (euclidSqFin 3) := by
      simpa using (contDiff_euclidSqFin_sub 3 0).continuous
    exact isClosed_eq hc continuous_const
  have hSw_cpt : IsCompact S_w := (isCompact_closedBall 0 1).of_isClosed_subset hSw_closed hSw_sub
  let Amb : Set (Vec3 × Vec3 × Vec3) := K ×ˢ (B_u ×ˢ S_w)
  have hAmb_cpt : IsCompact Amb := hK.prod ((isCompact_closedBall 0 R_u).prod hSw_cpt)
  have hh_cont : ∀ i j : Fin 3, ContinuousOn (fun q => h q i j) K :=
    fun i j => ((contDiffOn_quotientMetric3 S i j).continuousOn).mono
      fun q hq => S.Q_sub_Ω₃ (hK_erg hq).1
  have hbil_cont : ContinuousOn
      (fun p : Vec3 × Vec3 × Vec3 => bilinForm3 (h p.1) p.2.1 p.2.2) Amb := by
    unfold bilinForm3
    refine continuousOn_finsetSum univ fun i _ => continuousOn_finsetSum univ fun j _ => ?_
    have h1 : ContinuousOn (fun p : Vec3 × Vec3 × Vec3 => p.2.1 i) Amb :=
      ((continuous_apply i).comp (continuous_fst.comp continuous_snd)).continuousOn
    have h2 : ContinuousOn (fun p : Vec3 × Vec3 × Vec3 => h p.1 i j) Amb :=
      (hh_cont i j).comp continuous_fst.continuousOn (fun p hp => hp.1)
    have h3 : ContinuousOn (fun p : Vec3 × Vec3 × Vec3 => p.2.2 j) Amb :=
      ((continuous_apply j).comp (continuous_snd.comp continuous_snd)).continuousOn
    exact (h1.mul h2).mul h3
  have hquad_u_cont : ContinuousOn
      (fun p : Vec3 × Vec3 × Vec3 => quadForm3 (h p.1) p.2.1) Amb := by
    unfold quadForm3 bilinForm3
    refine continuousOn_finsetSum univ fun i _ => continuousOn_finsetSum univ fun j _ => ?_
    have h1 : ContinuousOn (fun p : Vec3 × Vec3 × Vec3 => p.2.1 i) Amb :=
      ((continuous_apply i).comp (continuous_fst.comp continuous_snd)).continuousOn
    have h2 : ContinuousOn (fun p : Vec3 × Vec3 × Vec3 => h p.1 i j) Amb :=
      (hh_cont i j).comp continuous_fst.continuousOn (fun p hp => hp.1)
    have h3 : ContinuousOn (fun p : Vec3 × Vec3 × Vec3 => p.2.1 j) Amb :=
      ((continuous_apply j).comp (continuous_fst.comp continuous_snd)).continuousOn
    exact (h1.mul h2).mul h3
  have hquad_w_cont : ContinuousOn
      (fun p : Vec3 × Vec3 × Vec3 => quadForm3 (h p.1) p.2.2) Amb := by
    unfold quadForm3 bilinForm3
    refine continuousOn_finsetSum univ fun i _ => continuousOn_finsetSum univ fun j _ => ?_
    have h1 : ContinuousOn (fun p : Vec3 × Vec3 × Vec3 => p.2.2 i) Amb :=
      ((continuous_apply i).comp (continuous_snd.comp continuous_snd)).continuousOn
    have h2 : ContinuousOn (fun p : Vec3 × Vec3 × Vec3 => h p.1 i j) Amb :=
      (hh_cont i j).comp continuous_fst.continuousOn (fun p hp => hp.1)
    have h3 : ContinuousOn (fun p : Vec3 × Vec3 × Vec3 => p.2.2 j) Amb :=
      ((continuous_apply j).comp (continuous_snd.comp continuous_snd)).continuousOn
    exact (h1.mul h2).mul h3
  let S_orth : Set (Vec3 × Vec3 × Vec3) :=
    {p ∈ Amb | quadForm3 (h p.1) p.2.1 = -1 ∧ bilinForm3 (h p.1) p.2.1 p.2.2 = 0}
  have hS_orth_cpt : IsCompact S_orth := by
    have hcl_A : IsClosed Amb := hAmb_cpt.isClosed
    have h1 : IsClosed {p ∈ Amb | quadForm3 (h p.1) p.2.1 = -1} :=
      hquad_u_cont.preimage_isClosed_of_isClosed hcl_A isClosed_singleton
    have h2 : IsClosed {p ∈ Amb | bilinForm3 (h p.1) p.2.1 p.2.2 = 0} :=
      hbil_cont.preimage_isClosed_of_isClosed hcl_A isClosed_singleton
    have hS_eq : S_orth =
        {p ∈ Amb | quadForm3 (h p.1) p.2.1 = -1} ∩
        {p ∈ Amb | bilinForm3 (h p.1) p.2.1 p.2.2 = 0} := by
      ext p; simp only [S_orth, mem_inter_iff, Set.mem_ofPred_eq]; tauto
    refine hAmb_cpt.of_isClosed_subset (hS_eq ▸ (h1.inter h2)) ?_
    intro p hp; exact hp.1
  by_cases hne : S_orth.Nonempty
  · obtain ⟨p₀, hp₀_mem, hp₀_min⟩ :=
      hS_orth_cpt.exists_isMinOn hne (hquad_w_cont.mono fun _ hp => hp.1)
    let c_orth : ℝ := quadForm3 (h p₀.1) p₀.2.2
    have hw₀_ne : p₀.2.2 ≠ 0 := by
      intro h0
      have h1 : euclidSqFin 3 p₀.2.2 = 1 := hp₀_mem.1.2.2
      rw [h0] at h1; unfold euclidSqFin at h1; simp at h1
    have hc_pos : 0 < c_orth :=
      lorentzian3_pos_on_orth_unit_timelike
        (isLorentzianMatrix3_quotientMetric3 S (hK_erg hp₀_mem.1.1))
        hp₀_mem.2.1 hp₀_mem.2.2 hw₀_ne
    refine ⟨c_orth, hc_pos, ?_⟩
    intro q hqK u w hu_unit hu_bdd huw_orth
    have hu_Bu : u ∈ B_u := by
      rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hRu_nn]
      intro i; rw [Real.norm_eq_abs]
      have hi : (u i) ^ 2 ≤ euclidSqFin 3 u :=
        Finset.single_le_sum (f := fun j : Fin 3 => (u j) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      have hsq : (u i) ^ 2 ≤ R_u ^ 2 :=
        hi.trans (hu_bdd.trans (by dsimp [R_u]; nlinarith [abs_nonneg C_u, sq_abs C_u]))
      have habs := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq hRu_nn] at habs
    by_cases hw0 : euclidSqFin 3 w = 0
    · rw [hw0, mul_zero]
      by_cases hw_vec0 : w = 0
      · rw [hw_vec0]; unfold quadForm3 bilinForm3; simp
      · exact le_of_lt (lorentzian3_pos_on_orth_unit_timelike
          (isLorentzianMatrix3_quotientMetric3 S (hK_erg hqK)) hu_unit huw_orth hw_vec0)
    · have hw_pos : 0 < euclidSqFin 3 w :=
        lt_of_le_of_ne (euclidSqFin_nonneg 3 w) (Ne.symm hw0)
      let nw : ℝ := Real.sqrt (euclidSqFin 3 w)
      have hnw_pos : 0 < nw := Real.sqrt_pos.mpr hw_pos
      have hnw_sq : nw ^ 2 = euclidSqFin 3 w := Real.sq_sqrt (le_of_lt hw_pos)
      let w₁ : Vec3 := nw⁻¹ • w
      have hw₁_Sw : w₁ ∈ S_w := by
        show euclidSqFin 3 (nw⁻¹ • w) = 1
        have hsc : euclidSqFin 3 (nw⁻¹ • w) = (nw⁻¹) ^ 2 * euclidSqFin 3 w := by
          unfold euclidSqFin; simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
        rw [hsc, ← hnw_sq]; field_simp [ne_of_gt hnw_pos]
      have huw₁_orth : bilinForm3 (h q) u w₁ = 0 := by
        have hsc : bilinForm3 (h q) u w₁ = nw⁻¹ * bilinForm3 (h q) u w := by
          dsimp [w₁]; unfold bilinForm3
          simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
        rw [hsc, huw_orth, mul_zero]
      have hmin := hp₀_min (a := (q, u, w₁)) ⟨⟨hqK, hu_Bu, hw₁_Sw⟩, hu_unit, huw₁_orth⟩
      have hqw₁ : quadForm3 (h q) w₁ = (nw⁻¹) ^ 2 * quadForm3 (h q) w := by
        dsimp [w₁]; unfold quadForm3 bilinForm3
        simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
      change c_orth ≤ quadForm3 (h q) w₁ at hmin
      rw [hqw₁] at hmin
      have hmul := mul_le_mul_of_nonneg_right hmin (le_of_lt hw_pos)
      rw [← hnw_sq] at hmul ⊢
      have hrw : (nw⁻¹) ^ 2 * quadForm3 (h q) w * nw ^ 2 = quadForm3 (h q) w := by
        field_simp [ne_of_gt hnw_pos]
      rwa [hrw] at hmul
  · refine ⟨1, zero_lt_one, ?_⟩
    intro q hqK u w hu_unit hu_bdd huw_orth
    have hu_Bu : u ∈ B_u := by
      rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hRu_nn]
      intro i; rw [Real.norm_eq_abs]
      have hi : (u i) ^ 2 ≤ euclidSqFin 3 u :=
        Finset.single_le_sum (f := fun j : Fin 3 => (u j) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      have hsq : (u i) ^ 2 ≤ R_u ^ 2 :=
        hi.trans (hu_bdd.trans (by dsimp [R_u]; nlinarith [abs_nonneg C_u, sq_abs C_u]))
      have habs := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq hRu_nn] at habs
    by_cases hw0 : euclidSqFin 3 w = 0
    · rw [hw0, mul_zero]
      have hw_vec0 : w = 0 := by
        ext i
        have hi : (w i) ^ 2 ≤ 0 := by
          rw [← hw0]
          exact Finset.single_le_sum (f := fun j : Fin 3 => (w j) ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
        exact sq_eq_zero_iff.mp (le_antisymm hi (sq_nonneg _))
      rw [hw_vec0]; unfold quadForm3 bilinForm3; simp
    · exfalso; apply hne
      have hw_pos : 0 < euclidSqFin 3 w :=
        lt_of_le_of_ne (euclidSqFin_nonneg 3 w) (Ne.symm hw0)
      let nw : ℝ := Real.sqrt (euclidSqFin 3 w)
      have hnw_pos : 0 < nw := Real.sqrt_pos.mpr hw_pos
      have hnw_sq : nw ^ 2 = euclidSqFin 3 w := Real.sq_sqrt (le_of_lt hw_pos)
      let w₁ : Vec3 := nw⁻¹ • w
      have hw₁_Sw : w₁ ∈ S_w := by
        show euclidSqFin 3 (nw⁻¹ • w) = 1
        have hsc : euclidSqFin 3 (nw⁻¹ • w) = (nw⁻¹) ^ 2 * euclidSqFin 3 w := by
          unfold euclidSqFin; simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
        rw [hsc, ← hnw_sq]; field_simp [ne_of_gt hnw_pos]
      have huw₁_orth : bilinForm3 (h q) u w₁ = 0 := by
        have hsc : bilinForm3 (h q) u w₁ = nw⁻¹ * bilinForm3 (h q) u w := by
          dsimp [w₁]; unfold bilinForm3
          simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
        rw [hsc, huw_orth, mul_zero]
      exact ⟨(q, u, w₁), ⟨hqK, hu_Bu, hw₁_Sw⟩, hu_unit, huw₁_orth⟩

set_option maxHeartbeats 800000 in
/-- Every smooth 3D `quotientMetric3 S`-null pregeodesic `γ : (a', b') → S.openErgoregion3` lifts
and reparametrizes on any closed subinterval `[a, b] ⊆ (a', b')` (`a' < a ≤ b < b'`) to a 4D
Euclidean-arclength `T`-orthogonal null geodesic `(γ_euc, v_euc)` on `[0, S_len]` whose spatial
projection traces `γ([a, b])` and whose length `S_len` majorizes the 3D Euclidean length of `γ`. -/
lemma lift_quotientNullPregeodesic3_to_euclidUnitTOrthNullGeod4
    (S : RotatingDegenerateVacuumExterior4)
    {a' a b b' : ℝ} (ha' : a' < a) (hab : a ≤ b) (hb' : b < b')
    {γ V A_raw : ℝ → Vec3}
    (hγ_cd : ContDiffOn ℝ (⊤ : ℕ∞) γ (Ioo a' b'))
    (hγ_erg : ∀ t ∈ Ioo a' b', γ t ∈ S.openErgoregion3)
    (hγ_hd : ∀ t ∈ Ioo a' b', ∀ i : Fin 3, HasDerivAt (fun r => γ r i) (V t i) t)
    (hV_hd : ∀ t ∈ Ioo a' b', ∀ i : Fin 3, HasDerivAt (fun r => V r i) (A_raw t i) t)
    (hV_ne : ∀ t ∈ Ioo a' b', V t ≠ 0)
    (hV_null : ∀ t ∈ Ioo a' b', quadForm3 (quotientMetric3 S (γ t)) (V t) = 0)
    (hV_pre : ∀ t ∈ Ioo a' b', ∃ κ : ℝ, ∀ k : Fin 3,
      A_raw t k +
        ∑ i : Fin 3, ∑ j : Fin 3,
          christoffel3 (quotientMetric3 S) (γ t) k i j * V t i * V t j =
        κ * V t k) :
    let X₄ : ℝ → Vec4 := fun t => horLift4 S (γ t) (V t)
    let S_len : ℝ := ∫ t in a..b, Real.sqrt (euclidSq4 (X₄ t))
    0 ≤ S_len ∧
    (∫ t in a..b, Real.sqrt (euclidSqFin 3 (V t))) ≤ S_len ∧
    ∃ (γ_euc v_euc : ℝ → Vec4),
      spatialProj4 (γ_euc 0) = γ a ∧
      spatialProj4 (γ_euc S_len) = γ b ∧
      (∀ s ∈ Icc 0 S_len, ∃ t ∈ Icc a b, spatialProj4 (γ_euc s) = γ t) ∧
      (∀ t ∈ Icc a b, ∃ s ∈ Icc 0 S_len, spatialProj4 (γ_euc s) = γ t) ∧
      (∀ s ∈ Icc 0 S_len, ∀ μ : Fin 4, HasDerivAt (fun r => γ_euc r μ) (v_euc s μ) s) ∧
      (∀ s ∈ Icc 0 S_len, ∀ μ : Fin 4,
        HasDerivAt (fun r => v_euc r μ) (euclidGeodAccelVec4 S.g (γ_euc s) (v_euc s) μ) s) ∧
      (∀ s ∈ Icc 0 S_len,
        euclidSq4 (v_euc s) = 1 ∧
        quadForm4 (S.g (γ_euc s)) (v_euc s) = 0 ∧
        bilinForm4 (S.g (γ_euc s)) (stationaryVec4 (γ_euc s)) (v_euc s) = 0) := by
  intro X₄ S_len
  have hV_cd : ContDiffOn ℝ (⊤ : ℕ∞) V (Ioo a' b') := by
    rw [contDiffOn_pi]
    intro i t ht
    have hγi : ContDiffAt ℝ (⊤ : ℕ∞) (fun r => γ r i) t :=
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).contDiff.comp_contDiffOn
        hγ_cd).contDiffAt (isOpen_Ioo.mem_nhds ht))
    have hfd_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun r => fderiv ℝ (fun u => γ u i) r 1) t :=
      (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp t
        (hγi.fderiv_right (by simp))
    have hev : (fun r => V r i) =ᶠ[𝓝 t] fun r => fderiv ℝ (fun u => γ u i) r 1 := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
      rw [(hγ_hd r hr i).hasFDerivAt.fderiv]
      simp
    exact (hfd_cd.congr_of_eventuallyEq hev).contDiffWithinAt
  have hpt0_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun t => spacetimePoint4 0 (γ t)) (Ioo a' b') :=
    contDiff_spacetimePoint4.comp_contDiffOn (contDiffOn_const.prodMk hγ_cd)
  have hmaps_Ω : MapsTo (fun t => spacetimePoint4 0 (γ t)) (Ioo a' b')
      (stationaryCylinder4 S.Ω₃) :=
    fun t ht => (mem_stationaryCylinder4_spacetimePoint4 S.Ω₃ 0 (γ t)).mpr
      (S.Q_sub_Ω₃ (hγ_erg t ht).1)
  have hg00_pos : ∀ t ∈ Ioo a' b', 0 < S.g (spacetimePoint4 0 (γ t)) 0 0 := by
    intro t ht
    have := (hγ_erg t ht).2
    rwa [S.killingNorm_stationary_eq_g00] at this
  have hX₄_cd : ContDiffOn ℝ (⊤ : ℕ∞) X₄ (Ioo a' b') := by
    have hg_comp : ∀ μ ν : Fin 4,
        ContDiffOn ℝ (⊤ : ℕ∞) (fun t => S.g (spacetimePoint4 0 (γ t)) μ ν) (Ioo a' b') :=
      fun μ ν => (S.vacuum.smooth μ ν).comp hpt0_cd hmaps_Ω
    have hnum : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun t => -(∑ i : Fin 3, S.g (spacetimePoint4 0 (γ t)) 0 i.succ * V t i)) (Ioo a' b') :=
      (ContDiffOn.sum fun i _ => (hg_comp 0 i.succ).mul
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).contDiff).comp_contDiffOn
          hV_cd)).neg
    have ht0 : ContDiffOn ℝ (⊤ : ℕ∞) (fun t => X₄ t 0) (Ioo a' b') := by
      have hdiv := hnum.div (hg_comp 0 0) fun t ht => ne_of_gt (hg00_pos t ht)
      exact hdiv.congr fun t _ => rfl
    exact contDiff_spacetimePoint4.comp_contDiffOn (ht0.prodMk hV_cd)
  have hX₄_sp : ∀ t : ℝ, spatialProj4 (X₄ t) = V t :=
    fun t => spatialProj4_horLift4 S (γ t) (V t)
  have hV_sq_pos : ∀ t ∈ Ioo a' b', 0 < euclidSqFin 3 (V t) := by
    intro t ht
    by_contra hnot
    push Not at hnot
    have h0 : euclidSqFin 3 (V t) = 0 := le_antisymm hnot (euclidSqFin_nonneg 3 (V t))
    apply hV_ne t ht
    ext i
    have hi : (V t i) ^ 2 ≤ 0 := by
      rw [← h0]
      exact Finset.single_le_sum (f := fun j : Fin 3 => (V t j) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp (le_antisymm hi (sq_nonneg _))
  have hV_le_X₄ : ∀ t : ℝ, euclidSqFin 3 (V t) ≤ euclidSq4 (X₄ t) := by
    intro t
    have hsp := hX₄_sp t
    have h1 : (0 : Fin 3).succ = (1 : Fin 4) := rfl
    have h2 : (1 : Fin 3).succ = (2 : Fin 4) := rfl
    have h3 : (2 : Fin 3).succ = (3 : Fin 4) := rfl
    have hv0 : V t 0 = X₄ t 1 := by rw [← hsp]; rfl
    have hv1 : V t 1 = X₄ t 2 := by rw [← hsp]; rfl
    have hv2 : V t 2 = X₄ t 3 := by rw [← hsp]; rfl
    unfold euclidSq4 euclidSqFin
    simp only [Fin.sum_univ_three, Fin.sum_univ_four, Fin.isValue, hv0, hv1, hv2]
    nlinarith [sq_nonneg (X₄ t 0)]
  have hX₄_sq_pos : ∀ t ∈ Ioo a' b', 0 < euclidSq4 (X₄ t) :=
    fun t ht => lt_of_lt_of_le (hV_sq_pos t ht) (hV_le_X₄ t)
  let n₄ : ℝ → ℝ := fun t => Real.sqrt (euclidSq4 (X₄ t))
  have hn₄_pos : ∀ t ∈ Ioo a' b', 0 < n₄ t :=
    fun t ht => Real.sqrt_pos.mpr (hX₄_sq_pos t ht)
  have hn₄_cd : ContDiffOn ℝ (⊤ : ℕ∞) n₄ (Ioo a' b') := by
    intro t ht
    have hsq_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun r => euclidSq4 (X₄ r)) t := by
      have hc : ContDiff ℝ (⊤ : ℕ∞) (euclidSqFin 4) := by
        simpa using contDiff_euclidSqFin_sub 4 0
      exact hc.contDiffAt.comp t (hX₄_cd.contDiffAt (isOpen_Ioo.mem_nhds ht))
    exact ((Real.contDiffAt_sqrt (ne_of_gt (hX₄_sq_pos t ht))).comp t hsq_cd).contDiffWithinAt
  have hsub_ab : Icc a b ⊆ Ioo a' b' :=
    fun t ht => ⟨lt_of_lt_of_le ha' ht.1, lt_of_le_of_lt ht.2 hb'⟩
  have hn₃_cont_ab : ContinuousOn (fun t => Real.sqrt (euclidSqFin 3 (V t))) (Icc a b) := by
    have hc : ContDiff ℝ (⊤ : ℕ∞) (euclidSqFin 3) := by
      simpa using contDiff_euclidSqFin_sub 3 0
    exact Real.continuous_sqrt.comp_continuousOn
      ((hc.comp_contDiffOn hV_cd).continuousOn.mono hsub_ab)
  have hn₄_cont_ab : ContinuousOn n₄ (Icc a b) := hn₄_cd.continuousOn.mono hsub_ab
  have hS_len_nn : 0 ≤ S_len :=
    intervalIntegral.integral_nonneg hab fun t _ => Real.sqrt_nonneg _
  have h3_le_S_len : (∫ t in a..b, Real.sqrt (euclidSqFin 3 (V t))) ≤ S_len := by
    have hi1 : IntervalIntegrable (fun t => Real.sqrt (euclidSqFin 3 (V t)))
        MeasureTheory.volume a b := by
      have hc : ContinuousOn (fun t => Real.sqrt (euclidSqFin 3 (V t))) (Set.uIcc a b) := by
        rwa [Set.uIcc_of_le hab]
      exact hc.intervalIntegrable
    have hi2 : IntervalIntegrable n₄ MeasureTheory.volume a b := by
      have hc : ContinuousOn n₄ (Set.uIcc a b) := by
        rwa [Set.uIcc_of_le hab]
      exact hc.intervalIntegrable
    exact intervalIntegral.integral_mono_on hab hi1 hi2
      fun t _ => Real.sqrt_le_sqrt (hV_le_X₄ t)
  -- Cut off `X₄ · 0` and `n₄` outside `[c₁, c₂] ⊆ (a', b')` to obtain global `C^∞` primitives
  let c₁ : ℝ := (a' + a) / 2
  let c₂ : ℝ := (b + b') / 2
  have ha'c₁ : a' < c₁ := by dsimp [c₁]; linarith
  have hc₁a : c₁ < a := by dsimp [c₁]; linarith
  have hbc₂ : b < c₂ := by dsimp [c₂]; linarith
  have hc₂b' : c₂ < b' := by dsimp [c₂]; linarith
  let U1 : Set (Fin 1 → ℝ) := {x | x 0 ∈ Ioo a' b'}
  let K1 : Set (Fin 1 → ℝ) := (fun r : ℝ => (fun _ : Fin 1 => r)) '' Icc c₁ c₂
  have hU1_open : IsOpen U1 := isOpen_Ioo.preimage (continuous_apply 0)
  have hK1_cpt : IsCompact K1 :=
    isCompact_Icc.image (continuous_pi fun _ => continuous_id)
  have hK1_U1 : K1 ⊆ U1 := by
    rintro _ ⟨r, hr, rfl⟩
    exact ⟨lt_of_lt_of_le ha'c₁ hr.1, lt_of_le_of_lt hr.2 hc₂b'⟩
  obtain ⟨W1_fin, K_supp_fin, χ_fin, hW1_fin_open, hKsupp_cpt, hK1_W1, hW1_Ksupp, hKsupp_U1,
    hχ_fin_cd, hχ_fin_one, hχ_fin_zero⟩ :=
    exists_smooth_compact_cutoff_fin hU1_open hK1_cpt hK1_U1
  let emb1 : ℝ → (Fin 1 → ℝ) := fun r _ => r
  have hemb1_cd : ContDiff ℝ (⊤ : ℕ∞) emb1 := contDiff_pi.mpr fun _ => contDiff_id
  let W₁ : Set ℝ := emb1 ⁻¹' W1_fin
  let K_supp : Set ℝ := emb1 ⁻¹' K_supp_fin
  let χ₁ : ℝ → ℝ := fun r => χ_fin (emb1 r)
  have hW₁_open : IsOpen W₁ := hW1_fin_open.preimage hemb1_cd.continuous
  have hKsupp_closed : IsClosed K_supp := hKsupp_cpt.isClosed.preimage hemb1_cd.continuous
  have hIcc_c_W₁ : Icc c₁ c₂ ⊆ W₁ := fun r hr => hK1_W1 ⟨r, hr, rfl⟩
  have hW₁_Ioo : W₁ ⊆ Ioo a' b' := fun r hr => hKsupp_U1 (hW1_Ksupp hr)
  have hKsupp_Ioo : K_supp ⊆ Ioo a' b' := fun r hr => hKsupp_U1 hr
  have hχ₁_cd : ContDiff ℝ (⊤ : ℕ∞) χ₁ := hχ_fin_cd.comp hemb1_cd
  have hχ₁_one : ∀ r ∈ W₁, χ₁ r = 1 := fun r hr => hχ_fin_one (emb1 r) hr
  have hχ₁_zero : ∀ r, r ∉ K_supp → χ₁ r = 0 := fun r hr => hχ_fin_zero (emb1 r) hr
  let x₀_glob : ℝ → ℝ := fun r => χ₁ r * X₄ r 0
  let n_glob : ℝ → ℝ := fun r => χ₁ r * (n₄ r - 1) + 1
  have hx₀_glob_cd : ContDiff ℝ (⊤ : ℕ∞) x₀_glob := by
    rw [contDiff_iff_contDiffAt]
    intro r₀
    by_cases hr₀ : r₀ ∈ Ioo a' b'
    · have hX0_at : ContDiffAt ℝ (⊤ : ℕ∞) (fun r => X₄ r 0) r₀ :=
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).contDiff.comp_contDiffOn
          hX₄_cd).contDiffAt (isOpen_Ioo.mem_nhds hr₀))
      exact hχ₁_cd.contDiffAt.mul hX0_at
    · have hr₀_not : r₀ ∈ K_suppᶜ := fun h => hr₀ (hKsupp_Ioo h)
      have hev : x₀_glob =ᶠ[𝓝 r₀] fun _ => 0 := by
        filter_upwards [hKsupp_closed.isOpen_compl.mem_nhds hr₀_not] with r hr
        dsimp [x₀_glob]; rw [hχ₁_zero r hr, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hn_glob_cd : ContDiff ℝ (⊤ : ℕ∞) n_glob := by
    rw [contDiff_iff_contDiffAt]
    intro r₀
    by_cases hr₀ : r₀ ∈ Ioo a' b'
    · have hn_at : ContDiffAt ℝ (⊤ : ℕ∞) n₄ r₀ := hn₄_cd.contDiffAt (isOpen_Ioo.mem_nhds hr₀)
      exact (hχ₁_cd.contDiffAt.mul (hn_at.sub contDiffAt_const)).add contDiffAt_const
    · have hr₀_not : r₀ ∈ K_suppᶜ := fun h => hr₀ (hKsupp_Ioo h)
      have hev : n_glob =ᶠ[𝓝 r₀] fun _ => 1 := by
        filter_upwards [hKsupp_closed.isOpen_compl.mem_nhds hr₀_not] with r hr
        dsimp [n_glob]; rw [hχ₁_zero r hr, zero_mul, zero_add]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  let θ₄ : ℝ → ℝ := fun t => ∫ r in a..t, x₀_glob r
  let s_fn : ℝ → ℝ := fun t => ∫ r in a..t, n_glob r
  have hθ₄_hd : ∀ t : ℝ, HasDerivAt θ₄ (x₀_glob t) t :=
    fun t => (hx₀_glob_cd.continuous.integral_hasStrictDerivAt a t).hasDerivAt
  have hs_fn_hd : ∀ t : ℝ, HasDerivAt s_fn (n_glob t) t :=
    fun t => (hn_glob_cd.continuous.integral_hasStrictDerivAt a t).hasDerivAt
  have hs_fn_cd : ContDiff ℝ (⊤ : ℕ∞) s_fn := by
    rw [contDiff_infty_iff_deriv]
    refine ⟨fun t => (hs_fn_hd t).differentiableAt, ?_⟩
    have hder : deriv s_fn = n_glob := funext fun t => (hs_fn_hd t).deriv
    rwa [hder]
  have hx₀_eq : ∀ t ∈ W₁, x₀_glob t = X₄ t 0 := fun t ht => by
    dsimp [x₀_glob]; rw [hχ₁_one t ht, one_mul]
  have hn_eq : ∀ t ∈ W₁, n_glob t = n₄ t := fun t ht => by
    dsimp [n_glob]; rw [hχ₁_one t ht, one_mul, sub_add_cancel]
  have hsub_ab_c : Icc a b ⊆ Ioo c₁ c₂ :=
    fun t ht => ⟨lt_of_lt_of_le hc₁a ht.1, lt_of_le_of_lt ht.2 hbc₂⟩
  have hsub_c_W₁ : Ioo c₁ c₂ ⊆ W₁ :=
    fun t ht => hIcc_c_W₁ ⟨le_of_lt ht.1, le_of_lt ht.2⟩
  have hs_fn_a : s_fn a = 0 := intervalIntegral.integral_same
  have hs_fn_b : s_fn b = S_len := by
    dsimp [s_fn, S_len]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hab] at ht
    exact hn_eq t (hsub_c_W₁ (hsub_ab_c ht))
  -- 4D horizontal lift `γ₄` and its 4D pregeodesic equation on `W₁`
  let γ₄ : ℝ → Vec4 := fun t => spacetimePoint4 (θ₄ t) (γ t)
  let W₄ : ℝ → Vec4 := fun t μ => deriv (fun r => X₄ r μ) t
  have hγ₄_sp : ∀ t : ℝ, spatialProj4 (γ₄ t) = γ t := by
    intro t; ext i; simp [γ₄, spatialProj4]
  have hγ₄_hd : ∀ t ∈ W₁, ∀ μ : Fin 4, HasDerivAt (fun r => γ₄ r μ) (X₄ t μ) t := by
    intro t ht μ
    refine Fin.cases ?_ ?_ μ
    · simpa [γ₄, spacetimePoint4, hx₀_eq t ht] using hθ₄_hd t
    · intro i
      simpa [γ₄, spacetimePoint4, X₄, horLift4] using hγ_hd t (hW₁_Ioo ht) i
  have hX₄_hd : ∀ t ∈ Ioo a' b', ∀ μ : Fin 4, HasDerivAt (fun r => X₄ r μ) (W₄ t μ) t := by
    intro t ht μ
    have hat : ContDiffAt ℝ (⊤ : ℕ∞) (fun r => X₄ r μ) t :=
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) μ).contDiff.comp_contDiffOn
        hX₄_cd).contDiffAt (isOpen_Ioo.mem_nhds ht))
    exact ((hat.of_le (by simp)).differentiableAt one_ne_zero).hasDerivAt
  have hW₄_succ : ∀ t ∈ Ioo a' b', ∀ k : Fin 3, W₄ t k.succ = A_raw t k := by
    intro t ht k
    exact (hX₄_hd t ht k.succ).unique (hV_hd t ht k)
  have horthT₄ : ∀ t ∈ Ioo a' b',
      bilinForm4 (S.g (γ₄ t)) (stationaryVec4 (γ₄ t)) (X₄ t) = 0 := by
    intro t ht
    have hgm : S.g (γ₄ t) = S.g (spacetimePoint4 0 (γ t)) := by
      dsimp [γ₄]; exact S.metric_spacetimePoint4_eq (S.Q_sub_Ω₃ (hγ_erg t ht).1) (θ₄ t)
    rw [hgm]
    exact bilinForm4_stationary_horLift4 S (hγ_erg t ht) (V t)
  have hnull₄ : ∀ t ∈ Ioo a' b', quadForm4 (S.g (γ₄ t)) (X₄ t) = 0 := by
    intro t ht
    have hgm : S.g (γ₄ t) = S.g (spacetimePoint4 0 (γ t)) := by
      dsimp [γ₄]; exact S.metric_spacetimePoint4_eq (S.Q_sub_Ω₃ (hγ_erg t ht).1) (θ₄ t)
    rw [hgm]
    have hpull := bilinForm3_quotientMetric3_horLift4 S (hγ_erg t ht) (V t) (V t)
    change bilinForm3 (quotientMetric3 S (γ t)) (V t) (V t) =
      killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 (γ t)) *
        quadForm4 (S.g (spacetimePoint4 0 (γ t))) (X₄ t) at hpull
    change quadForm3 (quotientMetric3 S (γ t)) (V t) = _ at hpull
    rw [hV_null t ht] at hpull
    exact (mul_eq_zero.mp hpull.symm).resolve_left (ne_of_gt (hγ_erg t ht).2)
  have hpre₄ : ∀ t ∈ W₁, ∃ κ₄ : ℝ, ∀ σ : Fin 4,
      W₄ t σ + ∑ α : Fin 4, ∑ β : Fin 4, christoffel4 S.g (γ₄ t) σ α β * X₄ t α * X₄ t β =
        κ₄ * X₄ t σ := by
    intro t ht
    have ht_Ioo : t ∈ Ioo a' b' := hW₁_Ioo ht
    have hq_erg : γ t ∈ S.openErgoregion3 := hγ_erg t ht_Ioo
    have hqΩ : γ t ∈ S.Ω₃ := S.Q_sub_Ω₃ hq_erg.1
    have hxΩ : γ₄ t ∈ stationaryCylinder4 S.Ω₃ :=
      (mem_stationaryCylinder4_spacetimePoint4 S.Ω₃ (θ₄ t) (γ t)).mpr hqΩ
    obtain ⟨κ₃, hκ₃⟩ := hV_pre t ht_Ioo
    let κ₄ : ℝ :=
      κ₃ - dirDeriv3 (fun y => S.g (spacetimePoint4 0 y) 0 0) (γ t) (V t) /
        S.g (spacetimePoint4 0 (γ t)) 0 0
    refine ⟨κ₄, ?_⟩
    have hchr_eq : ∀ σ α β : Fin 4,
        christoffel4 S.g (γ₄ t) σ α β = christoffel4 S.g (spacetimePoint4 0 (γ t)) σ α β :=
      fun σ α β => S.christoffel4_spacetimePoint4_eq hqΩ (θ₄ t) σ α β
    have hsucc : ∀ k : Fin 3,
        W₄ t k.succ +
          ∑ α : Fin 4, ∑ β : Fin 4, christoffel4 S.g (γ₄ t) k.succ α β * X₄ t α * X₄ t β =
          κ₄ * X₄ t k.succ := by
      intro k
      simp_rw [hchr_eq k.succ]
      have hgm : S.g (spacetimePoint4 0 (γ t)) = S.g (γ₄ t) :=
        (S.metric_spacetimePoint4_eq hqΩ (θ₄ t)).symm
      have hnull0 : quadForm4 (S.g (spacetimePoint4 0 (γ t))) (X₄ t) = 0 := by
        rw [hgm]; exact hnull₄ t ht_Ioo
      have horth0 : bilinForm4 (S.g (spacetimePoint4 0 (γ t)))
          (stationaryVec4 (spacetimePoint4 0 (γ t))) (X₄ t) = 0 :=
        bilinForm4_stationary_horLift4 S hq_erg (V t)
      have hq3 := quotientMetric3_christoffel_quad_eq S hq_erg hnull0 horth0 k
      dsimp only at hq3
      rw [hX₄_sp t] at hq3
      have hXk : X₄ t k.succ = V t k := rfl
      rw [hW₄_succ t ht_Ioo k, hXk]
      dsimp only [κ₄]
      linarith [hκ₃ k, hq3]
    intro σ
    refine Fin.cases ?_ hsucc σ
    -- `0`-th component from differentiating `g(T, X₄) = 0` along `γ₄`
    let f_T : ℝ → ℝ := fun r => ∑ β : Fin 4, S.g (γ₄ r) 0 β * X₄ r β
    have hf_T_zero : f_T =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [isOpen_Ioo.mem_nhds ht_Ioo] with r hr
      have h0 := horthT₄ r hr
      unfold bilinForm4 stationaryVec4 at h0
      simp only [basisVec4_apply, Fin.sum_univ_four, Fin.isValue, ↓reduceIte, one_mul] at h0
      norm_num at h0
      dsimp [f_T]; simp only [Fin.sum_univ_four]
      linarith
    have hUΩ : IsOpen (stationaryCylinder4 S.Ω₃) := isOpen_stationaryCylinder4 S.isOpen_Ω₃
    have hg_hd : ∀ β : Fin 4,
        HasDerivAt (fun r => S.g (γ₄ r) 0 β)
          (dirDeriv4 (fun y => S.g y 0 β) (γ₄ t) (X₄ t)) t := fun β =>
      hasDerivAt_comp_vec4
        ((((S.vacuum.smooth 0 β).contDiffAt (hUΩ.mem_nhds hxΩ)).of_le
          (by simp)).differentiableAt one_ne_zero)
        (hγ₄_hd t ht)
    have hf_T_hd : HasDerivAt f_T
        (∑ β : Fin 4, (dirDeriv4 (fun y => S.g y 0 β) (γ₄ t) (X₄ t) * X₄ t β +
          S.g (γ₄ t) 0 β * W₄ t β)) t :=
      HasDerivAt.fun_sum fun β _ => (hg_hd β).fun_mul (hX₄_hd t ht_Ioo β)
    have hdf0 :
        (∑ β : Fin 4, (dirDeriv4 (fun y => S.g y 0 β) (γ₄ t) (X₄ t) * X₄ t β +
          S.g (γ₄ t) 0 β * W₄ t β)) = 0 :=
      hf_T_hd.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hf_T_zero)
    have hlow0 :
        (∑ ρ : Fin 4, S.g (γ₄ t) 0 ρ *
          (∑ α : Fin 4, ∑ β : Fin 4, christoffel4 S.g (γ₄ t) ρ α β * X₄ t α * X₄ t β)) =
        ∑ β : Fin 4, dirDeriv4 (fun y => S.g y 0 β) (γ₄ t) (X₄ t) * X₄ t β := by
      have hu4 : IsUnit (S.g (γ₄ t)).det :=
        isUnit_iff_ne_zero.mpr (ne_of_lt (S.vacuum.lorentzian (γ₄ t) hxΩ).det_neg)
      have hGinv : ∀ τ : Fin 4,
          (∑ ρ : Fin 4, S.g (γ₄ t) 0 ρ * (S.g (γ₄ t))⁻¹ ρ τ) = if (0 : Fin 4) = τ then 1 else 0 :=
        fun τ => by
          have := congr_fun (congr_fun (Matrix.mul_nonsing_inv (S.g (γ₄ t)) hu4) 0) τ
          simpa [Matrix.mul_apply, Matrix.one_apply] using this
      unfold christoffel4 dirDeriv4
      have hpull :
          (∑ ρ : Fin 4, S.g (γ₄ t) 0 ρ *
            ∑ α : Fin 4, ∑ β : Fin 4,
              ((1 / 2 : ℝ) * ∑ τ : Fin 4, (S.g (γ₄ t))⁻¹ ρ τ *
                (pderiv4 α (fun y => S.g y β τ) (γ₄ t) +
                 pderiv4 β (fun y => S.g y α τ) (γ₄ t) -
                 pderiv4 τ (fun y => S.g y α β) (γ₄ t))) * X₄ t α * X₄ t β) =
          (1 / 2 : ℝ) * ∑ τ : Fin 4, (∑ ρ : Fin 4, S.g (γ₄ t) 0 ρ * (S.g (γ₄ t))⁻¹ ρ τ) *
            (∑ α : Fin 4, ∑ β : Fin 4,
              (pderiv4 α (fun y => S.g y β τ) (γ₄ t) +
               pderiv4 β (fun y => S.g y α τ) (γ₄ t) -
               pderiv4 τ (fun y => S.g y α β) (γ₄ t)) * X₄ t α * X₄ t β) := by
        simp only [Fin.sum_univ_four]; ring
      rw [hpull]; simp only [hGinv, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]
      have hp0 : ∀ α β : Fin 4, pderiv4 0 (fun y => S.g y α β) (γ₄ t) = 0 :=
        fun α β => S.pderiv4_zero_metric hxΩ α β
      have hps : ∀ μ β : Fin 4,
          pderiv4 μ (fun y => S.g y β 0) (γ₄ t) = pderiv4 μ (fun y => S.g y 0 β) (γ₄ t) :=
        fun μ β => pderiv4_metric_symm S hxΩ μ 0 β
      simp_rw [hp0, hps]
      simp only [Fin.sum_univ_four]; ring
    let D₄ : Vec4 := fun ρ =>
      W₄ t ρ + (∑ α : Fin 4, ∑ β : Fin 4, christoffel4 S.g (γ₄ t) ρ α β * X₄ t α * X₄ t β) -
        κ₄ * X₄ t ρ
    have hD_succ : ∀ k : Fin 3, D₄ k.succ = 0 := fun k => by
      dsimp [D₄]; linarith [hsucc k]
    have horth_sum : (∑ ρ : Fin 4, S.g (γ₄ t) 0 ρ * X₄ t ρ) = 0 := by
      have h0 := horthT₄ t ht_Ioo
      unfold bilinForm4 stationaryVec4 at h0
      simp only [basisVec4_apply, Fin.sum_univ_four, Fin.isValue, ↓reduceIte, one_mul] at h0
      norm_num at h0
      simp only [Fin.sum_univ_four]; linarith
    have hsum_D : (∑ ρ : Fin 4, S.g (γ₄ t) 0 ρ * D₄ ρ) = 0 := by
      have hexp :
          (∑ ρ : Fin 4, S.g (γ₄ t) 0 ρ * D₄ ρ) =
            (∑ β : Fin 4, S.g (γ₄ t) 0 β * W₄ t β) +
            (∑ ρ : Fin 4, S.g (γ₄ t) 0 ρ *
              (∑ α : Fin 4, ∑ β : Fin 4, christoffel4 S.g (γ₄ t) ρ α β * X₄ t α * X₄ t β)) -
            κ₄ * (∑ ρ : Fin 4, S.g (γ₄ t) 0 ρ * X₄ t ρ) := by
        dsimp [D₄]; simp only [Fin.sum_univ_four]; ring
      rw [hexp, hlow0, horth_sum, mul_zero, sub_zero]
      have hsplit :
          (∑ β : Fin 4, (dirDeriv4 (fun y => S.g y 0 β) (γ₄ t) (X₄ t) * X₄ t β +
            S.g (γ₄ t) 0 β * W₄ t β)) =
          (∑ β : Fin 4, dirDeriv4 (fun y => S.g y 0 β) (γ₄ t) (X₄ t) * X₄ t β) +
          (∑ β : Fin 4, S.g (γ₄ t) 0 β * W₄ t β) := Finset.sum_add_distrib
      linarith [hdf0, hsplit]
    have hg00_γ₄ : 0 < S.g (γ₄ t) 0 0 := by
      have hgm : S.g (γ₄ t) = S.g (spacetimePoint4 0 (γ t)) :=
        S.metric_spacetimePoint4_eq hqΩ (θ₄ t)
      rw [hgm]; exact hg00_pos t ht_Ioo
    have hD0_mul : S.g (γ₄ t) 0 0 * D₄ 0 = 0 := by
      have h1 : (0 : Fin 3).succ = (1 : Fin 4) := rfl
      have h2 : (1 : Fin 3).succ = (2 : Fin 4) := rfl
      have h3 : (2 : Fin 3).succ = (3 : Fin 4) := rfl
      have hd1 : D₄ 1 = 0 := hD_succ 0
      have hd2 : D₄ 2 = 0 := hD_succ 1
      have hd3 : D₄ 3 = 0 := hD_succ 2
      simp only [Fin.sum_univ_four, Fin.isValue, hd1, hd2, hd3, mul_zero, add_zero] at hsum_D
      exact hsum_D
    have hD0 : D₄ 0 = 0 := (mul_eq_zero.mp hD0_mul).resolve_left (ne_of_gt hg00_γ₄)
    dsimp [D₄] at hD0; linarith
  -- Unit-speed velocity `v_raw t = (n₄ t)⁻¹ • X₄ t` satisfies `v_raw' = n₄ * euclidGeodAccelVec4`
  let v_raw : ℝ → Vec4 := fun t => (n₄ t)⁻¹ • X₄ t
  have hv_raw_unit : ∀ t ∈ Ioo a' b', euclidSq4 (v_raw t) = 1 := by
    intro t ht
    have hsc : euclidSq4 (v_raw t) = ((n₄ t)⁻¹) ^ 2 * euclidSq4 (X₄ t) := by
      dsimp [v_raw]; unfold euclidSq4 euclidSqFin
      simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_four]; ring
    rw [hsc]
    have hnsq : (n₄ t) ^ 2 = euclidSq4 (X₄ t) := Real.sq_sqrt (le_of_lt (hX₄_sq_pos t ht))
    rw [← hnsq]; field_simp [ne_of_gt (hn₄_pos t ht)]
  have hv_raw_hd : ∀ t ∈ W₁, ∀ μ : Fin 4,
      HasDerivAt (fun r => v_raw r μ)
        (n₄ t * euclidGeodAccelVec4 S.g (γ₄ t) (v_raw t) μ) t := by
    intro t ht μ
    have ht_Ioo : t ∈ Ioo a' b' := hW₁_Ioo ht
    obtain ⟨κ₄, hκ₄⟩ := hpre₄ t ht
    have hsq_hd : HasDerivAt (fun r => euclidSq4 (X₄ r))
        (2 * ∑ α : Fin 4, X₄ t α * W₄ t α) t := by
      have hsum : HasDerivAt (fun r => ∑ α : Fin 4, X₄ r α * X₄ r α)
          (∑ α : Fin 4, (W₄ t α * X₄ t α + X₄ t α * W₄ t α)) t :=
        HasDerivAt.fun_sum fun α _ => (hX₄_hd t ht_Ioo α).fun_mul (hX₄_hd t ht_Ioo α)
      have hfn : (fun r => euclidSq4 (X₄ r)) = fun r => ∑ α : Fin 4, X₄ r α * X₄ r α := by
        ext r; unfold euclidSq4 euclidSqFin; simp [sq]
      rw [hfn]
      exact hsum.congr_deriv (by simp only [Fin.sum_univ_four]; ring)
    have hn₄_hd : HasDerivAt n₄ ((∑ α : Fin 4, X₄ t α * W₄ t α) / n₄ t) t := by
      have hs := hsq_hd.sqrt (ne_of_gt (hX₄_sq_pos t ht_Ioo))
      exact hs.congr_deriv (by dsimp [n₄]; ring)
    have hn_ne : n₄ t ≠ 0 := ne_of_gt (hn₄_pos t ht_Ioo)
    have hnsq : (n₄ t) ^ 2 = ∑ α : Fin 4, (X₄ t α) ^ 2 :=
      Real.sq_sqrt (le_of_lt (hX₄_sq_pos t ht_Ioo))
    have hX_eq : ∀ α : Fin 4, X₄ t α = n₄ t * v_raw t α := by
      intro α; dsimp [v_raw]; field_simp [hn_ne]
    have hW_eq : ∀ α : Fin 4,
        W₄ t α = κ₄ * (n₄ t * v_raw t α) -
          (n₄ t) ^ 2 * ∑ β : Fin 4, ∑ δ : Fin 4,
            christoffel4 S.g (γ₄ t) α β δ * v_raw t β * v_raw t δ := by
      intro α
      have h1 := hκ₄ α
      simp_rw [hX_eq] at h1
      have hrw :
          (∑ β : Fin 4, ∑ δ : Fin 4,
            christoffel4 S.g (γ₄ t) α β δ * (n₄ t * v_raw t β) * (n₄ t * v_raw t δ)) =
          (n₄ t) ^ 2 * ∑ β : Fin 4, ∑ δ : Fin 4,
            christoffel4 S.g (γ₄ t) α β δ * v_raw t β * v_raw t δ := by
        simp only [Fin.sum_univ_four]; ring
      rw [hrw] at h1; linarith
    have hv_unit_sum : (∑ α : Fin 4, (v_raw t α) ^ 2) = 1 := hv_raw_unit t ht_Ioo
    have hdot_XW :
        (∑ α : Fin 4, X₄ t α * W₄ t α) =
          κ₄ * (n₄ t) ^ 2 - (n₄ t) ^ 3 * euclidGeodScale4 S.g (γ₄ t) (v_raw t) := by
      simp_rw [hW_eq, hX_eq]
      unfold euclidGeodScale4
      have hrw :
          (∑ α : Fin 4, (n₄ t * v_raw t α) *
            (κ₄ * (n₄ t * v_raw t α) -
              (n₄ t) ^ 2 * ∑ β : Fin 4, ∑ δ : Fin 4,
                christoffel4 S.g (γ₄ t) α β δ * v_raw t β * v_raw t δ)) =
          κ₄ * (n₄ t) ^ 2 * (∑ α : Fin 4, (v_raw t α) ^ 2) -
            (n₄ t) ^ 3 * ∑ α : Fin 4, ∑ β : Fin 4, ∑ δ : Fin 4,
              v_raw t α * christoffel4 S.g (γ₄ t) α β δ * v_raw t β * v_raw t δ := by
        simp only [Fin.sum_univ_four]; ring
      rw [hrw, hv_unit_sum]; ring
    have hd_prod := (hn₄_hd.inv hn_ne).fun_mul (hX₄_hd t ht_Ioo μ)
    change HasDerivAt (fun r => (n₄ r)⁻¹ * X₄ r μ) _ t
    refine hd_prod.congr_deriv ?_
    simp only [Pi.inv_apply]
    rw [hdot_XW, hW_eq μ, hX_eq μ]
    unfold euclidGeodAccelVec4
    field_simp [hn_ne]; ring
  -- Strict monotonicity & smooth inverse of `s_fn` on `J = Ioo c₁ c₂`
  let J : Set ℝ := Ioo c₁ c₂
  have hs_mono_J : StrictMonoOn s_fn J := by
    intro t₁ ht₁ t₂ ht₂ hlt
    have hsub : Icc t₁ t₂ ⊆ J := fun u hu => ⟨lt_of_lt_of_le ht₁.1 hu.1, lt_of_le_of_lt hu.2 ht₂.2⟩
    obtain ⟨ξ, hξ_Ioo, hξ_eq⟩ := exists_hasDerivAt_eq_slope s_fn (fun u => n_glob u) hlt
      hs_fn_cd.continuous.continuousOn
      (fun u hu => hs_fn_hd u)
    have hξ_pos : 0 < n_glob ξ := by
      rw [hn_eq ξ (hsub_c_W₁ (hsub ⟨le_of_lt hξ_Ioo.1, le_of_lt hξ_Ioo.2⟩))]
      exact hn₄_pos ξ (hW₁_Ioo (hsub_c_W₁ (hsub ⟨le_of_lt hξ_Ioo.1, le_of_lt hξ_Ioo.2⟩)))
    have hpos_diff : 0 < t₂ - t₁ := sub_pos.mpr hlt
    have := (lt_div_iff₀ hpos_diff).mp (by rwa [← hξ_eq])
    linarith
  have hinj_J : InjOn s_fn J := hs_mono_J.injOn
  let t_inv : ℝ → ℝ := Function.invFunOn s_fn J
  have ht_inv_left : ∀ t ∈ J, t_inv (s_fn t) = t := fun t ht => hinj_J.leftInvOn_invFunOn ht
  have ht_inv_hd : ∀ t ∈ J, HasDerivAt t_inv ((n₄ t)⁻¹) (s_fn t) := by
    intro t ht
    have ht_W₁ : t ∈ W₁ := hsub_c_W₁ ht
    have hn_pos_t : 0 < n₄ t := hn₄_pos t (hW₁_Ioo ht_W₁)
    let f'_equiv : ℝ ≃L[ℝ] ℝ :=
      ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (n₄ t) (ne_of_gt hn_pos_t))
    have hf' : HasFDerivAt s_fn (f'_equiv : ℝ →L[ℝ] ℝ) t := by
      have h1 := ((hs_fn_hd t).congr_deriv (hn_eq t ht_W₁)).hasFDerivAt
      convert h1 using 1
      ext; simp [f'_equiv, ContinuousLinearEquiv.unitsEquivAut]
    have hcd_at : ContDiffAt ℝ (⊤ : ℕ∞) s_fn t := hs_fn_cd.contDiffAt
    let e := hcd_at.toOpenPartialHomeomorph s_fn hf' (by simp)
    have ht_src : t ∈ e.source := hcd_at.mem_toOpenPartialHomeomorph_source hf' (by simp)
    have h_tgt_nhds : e.target ∈ 𝓝 (s_fn t) :=
      e.open_target.mem_nhds (hcd_at.image_mem_toOpenPartialHomeomorph_target hf' (by simp))
    have h_symm_J : e.symm ⁻¹' J ∈ 𝓝 (s_fn t) := by
      have hcont_symm : ContinuousAt e.symm (s_fn t) :=
        (hcd_at.to_localInverse hf' (by simp)).continuousAt
      have heq_t : e.symm (s_fn t) = t := e.left_inv ht_src
      exact hcont_symm.preimage_mem_nhds (isOpen_Ioo.mem_nhds (by rwa [heq_t]))
    have hev_inv : t_inv =ᶠ[𝓝 (s_fn t)] e.symm := by
      filter_upwards [h_tgt_nhds, h_symm_J] with y hy_tgt hy_J
      have hy_img : y ∈ s_fn '' J := ⟨e.symm y, hy_J, e.right_inv hy_tgt⟩
      have ht_mem : t_inv y ∈ J := Function.invFunOn_mem hy_img
      have hs_eq : s_fn (t_inv y) = y := Function.invFunOn_eq hy_img
      exact hinj_J ht_mem hy_J (hs_eq.trans (e.right_inv hy_tgt).symm)
    have hev_right : (fun y => s_fn (t_inv y)) =ᶠ[𝓝 (s_fn t)] id := by
      filter_upwards [h_tgt_nhds, h_symm_J] with y hy_tgt hy_J
      have hy_img : y ∈ s_fn '' J := ⟨e.symm y, hy_J, e.right_inv hy_tgt⟩
      exact Function.invFunOn_eq hy_img
    have hcont_inv : ContinuousAt t_inv (s_fn t) :=
      ((hcd_at.to_localInverse hf' (by simp)).congr_of_eventuallyEq hev_inv).continuousAt
    exact HasDerivAt.of_local_left_inverse (f := s_fn) hcont_inv
      (by rw [ht_inv_left t ht]; exact (hs_fn_hd t).congr_deriv (hn_eq t ht_W₁))
      (ne_of_gt hn_pos_t)
      hev_right
  have hsurj_ab : ∀ s ∈ Icc 0 S_len, ∃ t ∈ Icc a b, s_fn t = s := by
    intro s hs
    have hs' : s ∈ Icc (s_fn a) (s_fn b) := by rwa [hs_fn_a, hs_fn_b]
    exact intermediate_value_Icc hab hs_fn_cd.continuous.continuousOn hs'
  let γ_euc : ℝ → Vec4 := fun s => γ₄ (t_inv s)
  let v_euc : ℝ → Vec4 := fun s => v_raw (t_inv s)
  refine ⟨hS_len_nn, h3_le_S_len, γ_euc, v_euc, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [γ_euc]
    rw [← hs_fn_a, ht_inv_left a (hsub_ab_c ⟨le_refl a, hab⟩), hγ₄_sp]
  · dsimp [γ_euc]
    rw [← hs_fn_b, ht_inv_left b (hsub_ab_c ⟨hab, le_refl b⟩), hγ₄_sp]
  · intro s hs
    obtain ⟨t, ht_ab, rfl⟩ := hsurj_ab s hs
    exact ⟨t, ht_ab, by dsimp [γ_euc]; rw [ht_inv_left t (hsub_ab_c ht_ab), hγ₄_sp]⟩
  · intro t ht_ab
    refine ⟨s_fn t, ?_, by dsimp [γ_euc]; rw [ht_inv_left t (hsub_ab_c ht_ab), hγ₄_sp]⟩
    rw [← hs_fn_a, ← hs_fn_b]
    constructor
    · rcases eq_or_lt_of_le ht_ab.1 with rfl | hlt
      · exact le_rfl
      · exact le_of_lt (hs_mono_J (hsub_ab_c ⟨le_refl a, hab⟩) (hsub_ab_c ht_ab) hlt)
    · rcases eq_or_lt_of_le ht_ab.2 with rfl | hlt
      · exact le_rfl
      · exact le_of_lt (hs_mono_J (hsub_ab_c ht_ab) (hsub_ab_c ⟨hab, le_refl b⟩) hlt)
  · intro s hs μ
    obtain ⟨t, ht_ab, rfl⟩ := hsurj_ab s hs
    have ht_J : t ∈ J := hsub_ab_c ht_ab
    have ht_W₁ : t ∈ W₁ := hsub_c_W₁ ht_J
    have hc := HasDerivAt.comp (s_fn t)
      (by rw [ht_inv_left t ht_J]; exact hγ₄_hd t ht_W₁ μ)
      (ht_inv_hd t ht_J)
    refine hc.congr_deriv ?_
    dsimp [v_euc, v_raw]
    rw [ht_inv_left t ht_J]; ring
  · intro s hs μ
    obtain ⟨t, ht_ab, rfl⟩ := hsurj_ab s hs
    have ht_J : t ∈ J := hsub_ab_c ht_ab
    have ht_W₁ : t ∈ W₁ := hsub_c_W₁ ht_J
    have hn_ne : n₄ t ≠ 0 := ne_of_gt (hn₄_pos t (hW₁_Ioo ht_W₁))
    have hc := HasDerivAt.comp (s_fn t)
      (by rw [ht_inv_left t ht_J]; exact hv_raw_hd t ht_W₁ μ)
      (ht_inv_hd t ht_J)
    refine hc.congr_deriv ?_
    dsimp [γ_euc, v_euc]
    rw [ht_inv_left t ht_J]
    field_simp [hn_ne]
  · intro s hs
    obtain ⟨t, ht_ab, rfl⟩ := hsurj_ab s hs
    have ht_J : t ∈ J := hsub_ab_c ht_ab
    have ht_Ioo : t ∈ Ioo a' b' := hsub_ab ht_ab
    have hn_ne : n₄ t ≠ 0 := ne_of_gt (hn₄_pos t ht_Ioo)
    dsimp [γ_euc, v_euc]
    rw [ht_inv_left t ht_J]
    refine ⟨hv_raw_unit t ht_Ioo, ?_, ?_⟩
    · dsimp [v_raw]; unfold quadForm4
      rw [bilinForm4_smul_left, bilinForm4_smul_right]
      change (n₄ t)⁻¹ * ((n₄ t)⁻¹ * quadForm4 (S.g (γ₄ t)) (X₄ t)) = 0
      rw [hnull₄ t ht_Ioo]; ring
    · dsimp [v_raw]
      rw [bilinForm4_smul_right, horthT₄ t ht_Ioo, mul_zero]

/-- Uniform 3D Euclidean length bound for `quotientMetric3 S`-null pregeodesics trapped in a
compact subset `K ⊆ S.openErgoregion3` under `S.orthogonal_nontrapping`. -/
theorem quotientNullPregeodesic3_length_bound_of_compact
    (S : RotatingDegenerateVacuumExterior4)
    {K : Set Vec3} (hK : IsCompact K) (hK_erg : K ⊆ S.openErgoregion3) :
    ∃ L_K : ℝ, 0 < L_K ∧
      ∀ {a' a b b' : ℝ}, a' < a → a ≤ b → b < b' →
        ∀ (γ V A_raw : ℝ → Vec3),
          ContDiffOn ℝ (⊤ : ℕ∞) γ (Ioo a' b') →
          (∀ t ∈ Ioo a' b', γ t ∈ K) →
          (∀ t ∈ Ioo a' b', ∀ i : Fin 3, HasDerivAt (fun r => γ r i) (V t i) t) →
          (∀ t ∈ Ioo a' b', ∀ i : Fin 3, HasDerivAt (fun r => V r i) (A_raw t i) t) →
          (∀ t ∈ Ioo a' b', V t ≠ 0) →
          (∀ t ∈ Ioo a' b', quadForm3 (quotientMetric3 S (γ t)) (V t) = 0) →
          (∀ t ∈ Ioo a' b', ∃ κ : ℝ, ∀ k : Fin 3,
            A_raw t k +
              ∑ i : Fin 3, ∑ j : Fin 3,
                christoffel3 (quotientMetric3 S) (γ t) k i j * V t i * V t j =
              κ * V t k) →
          (∫ t in a..b, Real.sqrt (euclidSqFin 3 (V t))) ≤ L_K := by
  obtain ⟨C_K, hC_K_pos, hC_K⟩ :=
    euclidUnitTOrthNullGeod_length_bound_of_compact S hK (fun q hq => (hK_erg hq).1)
  refine ⟨C_K, hC_K_pos, ?_⟩
  intro a' a b b' ha' hab hb' γ V A_raw hγ_cd hγ_K hγ_hd hV_hd hV_ne hV_null hV_pre
  obtain ⟨hS_nn, h3_le, γ_euc, v_euc, _, _, hproj_in, _, hγ_euc_hd, hv_euc_hd, hconstr⟩ :=
    lift_quotientNullPregeodesic3_to_euclidUnitTOrthNullGeod4 S ha' hab hb'
      hγ_cd (fun t ht => hK_erg (hγ_K t ht)) hγ_hd hV_hd hV_ne hV_null hV_pre
  have hS_le : (∫ t in a..b, Real.sqrt (euclidSq4 (horLift4 S (γ t) (V t)))) - 0 ≤ C_K :=
    hC_K hS_nn γ_euc v_euc hγ_euc_hd hv_euc_hd hconstr fun s hs => by
      obtain ⟨t, ht_ab, heq⟩ := hproj_in s hs
      rw [heq]
      exact hγ_K t ⟨lt_of_lt_of_le ha' ht_ab.1, lt_of_le_of_lt ht_ab.2 hb'⟩
  rw [sub_zero] at hS_le
  exact h3_le.trans hS_le

/-- Elementary second-derivative test at a global maximum `t = 0`: if `f t ≤ f 0` for all `t ∈ ℝ`,
`f' = df`, `df' = ddf` everywhere, and `ddf` is continuous at `0`, then `ddf 0 ≤ 0`. -/
private lemma deriv2_nonpos_of_global_max {f df ddf : ℝ → ℝ}
    (hf_max : ∀ t : ℝ, f t ≤ f 0)
    (hf_hd : ∀ t : ℝ, HasDerivAt f (df t) t)
    (hdf_hd : ∀ t : ℝ, HasDerivAt df (ddf t) t)
    (hddf_cont : ContinuousAt ddf 0) :
    ddf 0 ≤ 0 := by
  have hdf_cont : Continuous df := continuous_iff_continuousAt.mpr fun t => (hdf_hd t).continuousAt
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun t => (hf_hd t).continuousAt
  let h_seq : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hh_pos : ∀ n : ℕ, 0 < h_seq n := fun n => by dsimp [h_seq]; positivity
  have hh_tend : Tendsto h_seq atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hdf0_le : df 0 ≤ 0 := by
    have hex : ∀ n : ℕ, ∃ ξ ∈ Ioo 0 (h_seq n), df ξ ≤ 0 := by
      intro n
      obtain ⟨ξ, hξ, heq⟩ := exists_hasDerivAt_eq_slope f df (hh_pos n)
        hf_cont.continuousOn (fun u _ => hf_hd u)
      refine ⟨ξ, hξ, ?_⟩
      rw [heq]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith [hf_max (h_seq n), sub_zero (h_seq n)])
        (le_of_lt (by linarith [hh_pos n]))
    choose ξ hξ hdf_ξ using hex
    have hξ_tend : Tendsto ξ atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh_tend
        (fun n => le_of_lt (hξ n).1) (fun n => le_of_lt (hξ n).2)
    exact le_of_tendsto (hdf_cont.continuousAt.tendsto.comp hξ_tend)
      (Eventually.of_forall hdf_ξ)
  have hdf0_ge : 0 ≤ df 0 := by
    have hex : ∀ n : ℕ, ∃ ξ ∈ Ioo (-h_seq n) 0, 0 ≤ df ξ := by
      intro n
      have hneg : -h_seq n < 0 := by linarith [hh_pos n]
      obtain ⟨ξ, hξ, heq⟩ := exists_hasDerivAt_eq_slope f df hneg
        hf_cont.continuousOn (fun u _ => hf_hd u)
      refine ⟨ξ, hξ, ?_⟩
      rw [heq]
      exact div_nonneg (by linarith [hf_max (-h_seq n)]) (le_of_lt (by linarith [hh_pos n]))
    choose ξ hξ hdf_ξ using hex
    have hξ_tend : Tendsto ξ atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using hh_tend.neg) tendsto_const_nhds
        (fun n => le_of_lt (hξ n).1) (fun n => le_of_lt (hξ n).2)
    exact ge_of_tendsto (hdf_cont.continuousAt.tendsto.comp hξ_tend)
      (Eventually.of_forall hdf_ξ)
  have hdf0 : df 0 = 0 := le_antisymm hdf0_le hdf0_ge
  have hex2 : ∀ n : ℕ, ∃ η ∈ Ioo 0 (h_seq n), ddf η ≤ 0 := by
    intro n
    obtain ⟨ξ, hξ, heq₁⟩ := exists_hasDerivAt_eq_slope f df (hh_pos n)
      hf_cont.continuousOn (fun u _ => hf_hd u)
    have hdf_ξ_le : df ξ ≤ 0 := by
      rw [heq₁]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith [hf_max (h_seq n)])
        (le_of_lt (by linarith [hh_pos n]))
    obtain ⟨η, hη, heq₂⟩ := exists_hasDerivAt_eq_slope df ddf hξ.1
      hdf_cont.continuousOn (fun u _ => hdf_hd u)
    refine ⟨η, ⟨hη.1, lt_trans hη.2 hξ.2⟩, ?_⟩
    rw [heq₂, hdf0, sub_zero, sub_zero]
    exact div_nonpos_of_nonpos_of_nonneg hdf_ξ_le (le_of_lt hξ.1)
  choose η hη hddf_η using hex2
  have hη_tend : Tendsto η atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh_tend
      (fun n => le_of_lt (hη n).1) (fun n => le_of_lt (hη n).2)
  exact le_of_tendsto (hddf_cont.tendsto.comp hη_tend) (Eventually.of_forall hddf_η)

/-- 10D phase-space packing `(q, V, A, ν) ∈ Vec3 × Vec3 × Vec3 × ℝ ≃ (Fin 10 → ℝ)` for `(3.32)`. -/
def pack10 (q v a : Vec3) (ν : ℝ) : Fin 10 → ℝ :=
  fun k =>
    if h1 : k.1 < 3 then q ⟨k.1, h1⟩
    else if h2 : k.1 < 6 then v ⟨k.1 - 3, by omega⟩
    else if h3 : k.1 < 9 then a ⟨k.1 - 6, by omega⟩
    else ν

def unpackQ10 (z : Fin 10 → ℝ) : Vec3 := fun i => z ⟨i.1, by omega⟩
def unpackV10 (z : Fin 10 → ℝ) : Vec3 := fun i => z ⟨i.1 + 3, by omega⟩
def unpackA10 (z : Fin 10 → ℝ) : Vec3 := fun i => z ⟨i.1 + 6, by omega⟩
def unpackNu10 (z : Fin 10 → ℝ) : ℝ := z ⟨9, by omega⟩

@[simp] lemma unpackQ10_pack10 (q v a : Vec3) (ν : ℝ) : unpackQ10 (pack10 q v a ν) = q := by
  ext i; unfold unpackQ10 pack10; dsimp only
  split_ifs <;> first | omega | rfl

@[simp] lemma unpackV10_pack10 (q v a : Vec3) (ν : ℝ) : unpackV10 (pack10 q v a ν) = v := by
  ext i; unfold unpackV10 pack10; dsimp only
  split_ifs <;> first | omega | rfl

@[simp] lemma unpackA10_pack10 (q v a : Vec3) (ν : ℝ) : unpackA10 (pack10 q v a ν) = a := by
  ext i; unfold unpackA10 pack10; dsimp only
  split_ifs <;> first | omega | rfl

@[simp] lemma unpackNu10_pack10 (q v a : Vec3) (ν : ℝ) : unpackNu10 (pack10 q v a ν) = ν := by
  unfold unpackNu10 pack10; dsimp only
  split_ifs <;> first | omega | rfl

lemma contDiff_pack10 :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : Vec3 × Vec3 × Vec3 × ℝ => pack10 p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  rw [contDiff_pi]
  intro k; unfold pack10
  split_ifs with h1 h2 h3
  · exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) ⟨k.1, h1⟩).contDiff).comp
      contDiff_fst
  · exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ)
      ⟨k.1 - 3, by omega⟩).contDiff).comp (contDiff_fst.comp contDiff_snd)
  · exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ)
      ⟨k.1 - 6, by omega⟩).contDiff).comp (contDiff_fst.comp (contDiff_snd.comp contDiff_snd))
  · exact contDiff_snd.comp (contDiff_snd.comp contDiff_snd)

lemma contDiff_unpackQ10 : ContDiff ℝ (⊤ : ℕ∞) unpackQ10 :=
  contDiff_pi.mpr fun i =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 10 => ℝ) ⟨i.1, by omega⟩).contDiff

lemma contDiff_unpackV10 : ContDiff ℝ (⊤ : ℕ∞) unpackV10 :=
  contDiff_pi.mpr fun i =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 10 => ℝ) ⟨i.1 + 3, by omega⟩).contDiff

lemma contDiff_unpackA10 : ContDiff ℝ (⊤ : ℕ∞) unpackA10 :=
  contDiff_pi.mpr fun i =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 10 => ℝ) ⟨i.1 + 6, by omega⟩).contDiff

lemma contDiff_unpackNu10 : ContDiff ℝ (⊤ : ℕ∞) unpackNu10 :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 10 => ℝ) ⟨9, by omega⟩).contDiff

lemma hasDerivAt_pack10_iff {γ v a : ℝ → Vec3} {ν : ℝ → ℝ}
    {dγ dv da : Vec3} {dν : ℝ} {s : ℝ} :
    (∀ k : Fin 10, HasDerivAt (fun t => pack10 (γ t) (v t) (a t) (ν t) k)
      (pack10 dγ dv da dν k) s) ↔
    (∀ i : Fin 3, HasDerivAt (fun t => γ t i) (dγ i) s) ∧
    (∀ i : Fin 3, HasDerivAt (fun t => v t i) (dv i) s) ∧
    (∀ i : Fin 3, HasDerivAt (fun t => a t i) (da i) s) ∧
    HasDerivAt ν dν s := by
  constructor
  · intro h
    refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, ?_⟩
    · have hk := h ⟨i.1, by omega⟩
      have hfn : (fun t => pack10 (γ t) (v t) (a t) (ν t) ⟨i.1, by omega⟩) = fun t => γ t i := by
        ext t; exact congr_fun (unpackQ10_pack10 (γ t) (v t) (a t) (ν t)) i
      have hval : pack10 dγ dv da dν ⟨i.1, by omega⟩ = dγ i :=
        congr_fun (unpackQ10_pack10 dγ dv da dν) i
      rwa [hfn, hval] at hk
    · have hk := h ⟨i.1 + 3, by omega⟩
      have hfn : (fun t => pack10 (γ t) (v t) (a t) (ν t) ⟨i.1 + 3, by omega⟩) =
          fun t => v t i := by
        ext t; exact congr_fun (unpackV10_pack10 (γ t) (v t) (a t) (ν t)) i
      have hval : pack10 dγ dv da dν ⟨i.1 + 3, by omega⟩ = dv i :=
        congr_fun (unpackV10_pack10 dγ dv da dν) i
      rwa [hfn, hval] at hk
    · have hk := h ⟨i.1 + 6, by omega⟩
      have hfn : (fun t => pack10 (γ t) (v t) (a t) (ν t) ⟨i.1 + 6, by omega⟩) =
          fun t => a t i := by
        ext t; exact congr_fun (unpackA10_pack10 (γ t) (v t) (a t) (ν t)) i
      have hval : pack10 dγ dv da dν ⟨i.1 + 6, by omega⟩ = da i :=
        congr_fun (unpackA10_pack10 dγ dv da dν) i
      rwa [hfn, hval] at hk
    · have hk := h ⟨9, by omega⟩
      have hfn : (fun t => pack10 (γ t) (v t) (a t) (ν t) ⟨9, by omega⟩) = ν := by
        ext t; exact unpackNu10_pack10 (γ t) (v t) (a t) (ν t)
      have hval : pack10 dγ dv da dν ⟨9, by omega⟩ = dν := unpackNu10_pack10 dγ dv da dν
      rwa [hfn, hval] at hk
  · rintro ⟨hγ, hv, ha, hν⟩ k
    unfold pack10
    split_ifs with h1 h2 h3
    · exact hγ ⟨k.1, h1⟩
    · exact hv ⟨k.1 - 3, by omega⟩
    · exact ha ⟨k.1 - 6, by omega⟩
    · exact hν

/-- Autonomous 10D ODE vector field for Radu eq. `(3.32)`. -/
def orbitFlowVec10 (h : Sym2Field3) (z : Fin 10 → ℝ) : Fin 10 → ℝ :=
  pack10
    (unpackV10 z)
    (fun i =>
      unpackA10 z i -
        ∑ k : Fin 3, ∑ l : Fin 3,
          christoffel3 h (unpackQ10 z) i k l * unpackV10 z k * unpackV10 z l)
    (fun i =>
      (unpackNu10 z) ^ 2 * unpackV10 z i -
        ∑ k : Fin 3, ∑ l : Fin 3,
          christoffel3 h (unpackQ10 z) i k l * unpackV10 z k * unpackA10 z l)
    0

lemma contDiffOn_orbitFlowVec10 (S : RotatingDegenerateVacuumExterior4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (orbitFlowVec10 (quotientMetric3 S))
      {z : Fin 10 → ℝ | unpackQ10 z ∈ S.openErgoregion3} := by
  let U10 : Set (Fin 10 → ℝ) := {z | unpackQ10 z ∈ S.openErgoregion3}
  have hQ : ContDiffOn ℝ (⊤ : ℕ∞) unpackQ10 U10 := contDiff_unpackQ10.contDiffOn
  have hV : ContDiffOn ℝ (⊤ : ℕ∞) unpackV10 U10 := contDiff_unpackV10.contDiffOn
  have hA : ContDiffOn ℝ (⊤ : ℕ∞) unpackA10 U10 := contDiff_unpackA10.contDiffOn
  have hNu : ContDiffOn ℝ (⊤ : ℕ∞) unpackNu10 U10 := contDiff_unpackNu10.contDiffOn
  have hmapsQ : MapsTo unpackQ10 U10 S.openErgoregion3 := fun _ hz => hz
  have hchr : ∀ i k l : Fin 3,
      ContDiffOn ℝ (⊤ : ℕ∞)
        (fun z : Fin 10 → ℝ => christoffel3 (quotientMetric3 S) (unpackQ10 z) i k l) U10 :=
    fun i k l => (contDiffOn_christoffel3_quotientMetric3 S i k l).comp hQ hmapsQ
  have hvc : ∀ k : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Fin 10 → ℝ => unpackV10 z k) U10 :=
    fun k => ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k).contDiff.comp
      contDiff_unpackV10).contDiffOn
  have hac : ∀ k : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Fin 10 → ℝ => unpackA10 z k) U10 :=
    fun k => ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k).contDiff.comp
      contDiff_unpackA10).contDiffOn
  have hdV : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : Fin 10 → ℝ => fun i : Fin 3 =>
        unpackA10 z i -
          ∑ k : Fin 3, ∑ l : Fin 3,
            christoffel3 (quotientMetric3 S) (unpackQ10 z) i k l *
              unpackV10 z k * unpackV10 z l) U10 :=
    contDiffOn_pi.mpr fun i => (hac i).sub
      (ContDiffOn.sum fun k _ => ContDiffOn.sum fun l _ =>
        ((hchr i k l).mul (hvc k)).mul (hvc l))
  have hdA : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : Fin 10 → ℝ => fun i : Fin 3 =>
        (unpackNu10 z) ^ 2 * unpackV10 z i -
          ∑ k : Fin 3, ∑ l : Fin 3,
            christoffel3 (quotientMetric3 S) (unpackQ10 z) i k l *
              unpackV10 z k * unpackA10 z l) U10 :=
    contDiffOn_pi.mpr fun i => ((hNu.pow 2).mul (hvc i)).sub
      (ContDiffOn.sum fun k _ => ContDiffOn.sum fun l _ =>
        ((hchr i k l).mul (hvc k)).mul (hac l))
  exact contDiff_pack10.comp_contDiffOn (hV.prodMk (hdV.prodMk (hdA.prodMk contDiffOn_const)))

set_option maxHeartbeats 800000 in
/-- Uniform rescaled complete-orbit extraction and second-derivative / Gronwall bounds
(Radu eqs. `(3.28)`, `(3.29)`, `(3.32)`) for any complete `Z`-orbit in a compact set
`K ⊆ S.openErgoregion3`. -/
private lemma admissible_ext_rescaled_orbit_data
    (S : RotatingDegenerateVacuumExterior4)
    (P : DegenerateCollarConvexityPackage4 S)
    {K : Set Vec3} (_hK : IsCompact K) (hK_erg : K ⊆ S.openErgoregion3)
    {M_Γ M_dΓ : ℝ} (hM_Γ_nn : 0 ≤ M_Γ) (hM_dΓ_nn : 0 ≤ M_dΓ)
    (hΓ_bdd : ∀ q ∈ K, ∀ i k l : Fin 3,
      |christoffel3 (quotientMetric3 S) q i k l| ≤ M_Γ)
    (hdΓ_bdd : ∀ q ∈ K, ∀ r i k l : Fin 3,
      |pderiv3 r (fun y => christoffel3 (quotientMetric3 S) y i k l) q| ≤ M_dΓ)
    {W : Set Vec3} {Z : VecField4} {Φ : ℝ → Vec4 → Vec4}
    (hadm : IsAdmissibleErgoregionKillingExt4 S P W Z Φ)
    {p : Vec3} (hpW : p ∈ W)
    (horb_K : ∀ θ : ℝ, spatialProj4 (Φ θ (spacetimePoint4 0 p)) ∈ K) :
    let h := quotientMetric3 S
    let Z₃ : VecField3 := fun q => spatialProj4 (Z (spacetimePoint4 0 q))
    let ρ : Vec3 → ℝ := fun q =>
      Real.sqrt (orbitAreaInvariant4 stationaryVec4 Z S.g (spacetimePoint4 0 q))
    let C_init : ℝ := 3524 * M_Γ ^ 2 + 81 * M_dΓ + 1
    let C_gron : ℝ := 3 * C_init + 18 * M_Γ + 1
    ∃ (m_orb ν_orb : ℝ) (γ_orb V_orb A_orb : ℝ → Vec3),
      0 < m_orb ∧
      0 ≤ ν_orb ∧
      Real.sqrt (euclidSqFin 3 (Z₃ p)) ≤ m_orb ∧
      ν_orb ^ 2 = quadForm3 (h p) (gradVec3 h ρ p) / m_orb ^ 2 ∧
      (1 / 2 : ℝ) * euclidSqFin 3 (A_orb 0) + ν_orb ^ 2 ≤ C_init ∧
      euclidSqFin 3 (V_orb 0) = 1 ∧
      (∀ t : ℝ, γ_orb t ∈ K ∧ euclidSqFin 3 (V_orb t) ≤ 1) ∧
      (∀ t : ℝ,
        quadForm3 (h (γ_orb t)) (V_orb t) = -(ρ p / m_orb) ^ 2 ∧
        bilinForm3 (h (γ_orb t)) (V_orb t) (A_orb t) = 0 ∧
        quadForm3 (h (γ_orb t)) (A_orb t) = (ρ p / m_orb) ^ 2 * ν_orb ^ 2) ∧
      (∀ t : ℝ, ∀ k : Fin 10,
        HasDerivAt (fun r => pack10 (γ_orb r) (V_orb r) (A_orb r) ν_orb k)
          (orbitFlowVec10 h (pack10 (γ_orb t) (V_orb t) (A_orb t) ν_orb) k) t) ∧
      (∀ (N : ℕ), ∀ t ∈ Icc (-(N : ℝ)) (N : ℝ),
        euclidSqFin 3 (A_orb t) ≤ Real.exp (C_gron * (N : ℝ)) * (2 * C_init + 1)) := by
  intro h Z₃ ρ C_init C_gron
  have hC_init_pos : 0 < C_init := by dsimp [C_init]; positivity
  have hC_gron_pos : 0 < C_gron := by dsimp [C_gron]; positivity
  have hpflow := hadm.periodic_flow.toIsPeriodicKillingFlow4
  have hUW_open : IsOpen (stationaryCylinder4 W) := isOpen_stationaryCylinder4 hadm.W_open
  have hW_plus_open : IsOpen (W ∩ S.openErgoregion3) :=
    hadm.W_open.inter S.isOpen_openErgoregion3
  obtain ⟨hρ_cd, hρ_props, _, h327⟩ := admissible_ext_quotient_covDeriv3 S P hadm
  have hZ₃_cd : ∀ i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun q => Z₃ q i) W := by
    intro i
    have hpt : ContDiffOn ℝ (⊤ : ℕ∞) (spacetimePoint4 0) W :=
      (contDiff_spacetimePoint4.comp (contDiff_const.prodMk contDiff_id)).contDiffOn
    exact (hpflow.killing.smooth i.succ).comp hpt fun q hq => hq
  have hZ_time_indep : ∀ q ∈ W, ∀ t : ℝ, Z (spacetimePoint4 t q) = Z (spacetimePoint4 0 q) :=
    fun q hq t => vecField_spacetimePoint4_eq_of_commutes_stationary hadm.W_open
      (fun μ => (hpflow.killing.smooth μ).of_le (by simp)) hpflow.commutes_stationary hq t
  -- Projected `2π`-periodic orbit `σ(θ) = spatialProj4 (Φ θ (0, p))`
  let x₀ : Vec4 := spacetimePoint4 0 p
  have hx₀_W : x₀ ∈ stationaryCylinder4 W := hpW
  let σ : ℝ → Vec3 := fun θ => spatialProj4 (Φ θ x₀)
  have hσ_0 : σ 0 = p := by
    dsimp [σ]; rw [hpflow.flow_zero x₀ hx₀_W]
    ext i; simp [x₀, spatialProj4]
  have hσ_W : ∀ θ : ℝ, σ θ ∈ W := fun θ => hpflow.flow_maps θ x₀ hx₀_W
  have hσ_K : ∀ θ : ℝ, σ θ ∈ K := horb_K
  have hσ_Wp : ∀ θ : ℝ, σ θ ∈ W ∩ S.openErgoregion3 :=
    fun θ => ⟨hσ_W θ, hK_erg (hσ_K θ)⟩
  have hσ_per : ∀ θ : ℝ, σ (θ + 2 * Real.pi) = σ θ := by
    intro θ
    dsimp [σ]
    rw [hpflow.flow_add θ (2 * Real.pi) x₀ hx₀_W, hpflow.flow_period x₀ hx₀_W]
  have hσ_hd : ∀ θ : ℝ, ∀ i : Fin 3, HasDerivAt (fun τ => σ τ i) (Z₃ (σ θ) i) θ := by
    intro θ i
    have h4 := hpflow.hasDerivAt_flow hUW_open hx₀_W θ i.succ
    have hZ_eq : Z (Φ θ x₀) i.succ = Z₃ (σ θ) i := by
      have heta := spacetimePoint4_eta (Φ θ x₀)
      conv_lhs => rw [← heta]
      rw [hZ_time_indep (σ θ) (hσ_W θ) (Φ θ x₀ 0)]
      rfl
    rwa [hZ_eq] at h4
  have hσ_cont : Continuous σ :=
    continuous_pi fun i => continuous_iff_continuousAt.mpr fun θ => (hσ_hd θ i).continuousAt
  -- `ρ(σ θ) = ρ p` is constant along the orbit
  have hρ_const : ∀ θ : ℝ, ρ (σ θ) = ρ p := by
    have hρ_hd : ∀ θ : ℝ, HasDerivAt (fun τ => ρ (σ τ)) 0 θ := by
      intro θ
      have hd : DifferentiableAt ℝ ρ (σ θ) :=
        ((hρ_cd.contDiffAt (hW_plus_open.mem_nhds (hσ_Wp θ))).of_le
          (by simp)).differentiableAt one_ne_zero
      have hc := hasDerivAt_comp_vec3 hd (hσ_hd θ)
      rwa [(hρ_props (σ θ) (hσ_Wp θ)).2.2] at hc
    intro θ
    have hdiff : ∀ τ : ℝ, deriv (fun r => ρ (σ r)) τ = 0 := fun τ => (hρ_hd τ).deriv
    have hc := is_const_of_deriv_eq_zero (fun τ => (hρ_hd τ).differentiableAt) hdiff θ 0
    rwa [hσ_0] at hc
  -- `gradVec3 h ρ` is `C^∞` on `W ∩ S.openErgoregion3` and `h(gradVec3 h ρ, gradVec3 h ρ)` is constant along `σ`
  have hgrad_cd : ∀ i : Fin 3,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun q => gradVec3 h ρ q i) (W ∩ S.openErgoregion3) := by
    intro i q hq
    have hhat : ∀ a b : Fin 3, ContDiffAt ℝ (⊤ : ℕ∞) (fun y => h y a b) q :=
      fun a b => (contDiffOn_quotientMetric3 S a b).contDiffAt
        (S.isOpen_Ω₃.mem_nhds (S.Q_sub_Ω₃ hq.2.1))
    have hdet : (h q).det ≠ 0 := ne_of_lt (isLorentzianMatrix3_quotientMetric3 S hq.2).det_neg
    unfold gradVec3
    refine (ContDiffAt.sum fun k _ => ?_).contDiffWithinAt
    exact (contDiffAt_matrix_inv_entry3 hhat hdet i k).mul
      ((contDiffOn_pderiv3_top k hW_plus_open hρ_cd).contDiffAt (hW_plus_open.mem_nhds hq))
  have hgrad_orth_Z₃ : ∀ q ∈ W ∩ S.openErgoregion3,
      bilinForm3 (h q) (Z₃ q) (gradVec3 h ρ q) = 0 := by
    intro q hq
    have hu : IsUnit (h q).det :=
      isUnit_iff_ne_zero.mpr (ne_of_lt (isLorentzianMatrix3_quotientMetric3 S hq.2).det_neg)
    have hmul : (h q) * (h q)⁻¹ = 1 := Matrix.mul_nonsing_inv (h q) hu
    have hlow : ∀ a : Fin 3, (∑ b : Fin 3, h q a b * gradVec3 h ρ q b) = pderiv3 a ρ q := by
      intro a; unfold gradVec3
      calc
        (∑ b : Fin 3, h q a b * ∑ k : Fin 3, (h q)⁻¹ b k * pderiv3 k ρ q) =
          ∑ k : Fin 3, ((h q * (h q)⁻¹) a k) * pderiv3 k ρ q := by
            simp only [Matrix.mul_apply, Fin.sum_univ_three]; ring
        _ = pderiv3 a ρ q := by rw [hmul]; simp [Matrix.one_apply]
    unfold bilinForm3
    have hrw : (∑ a : Fin 3, ∑ b : Fin 3, Z₃ q a * h q a b * gradVec3 h ρ q b) =
        ∑ a : Fin 3, Z₃ q a * (∑ b : Fin 3, h q a b * gradVec3 h ρ q b) := by
      simp only [Fin.sum_univ_three]; ring
    rw [hrw]; simp_rw [hlow]
    exact (hρ_props q hq).2.2
  have hgrad_sq_eq_inv : ∀ q ∈ W ∩ S.openErgoregion3,
      quadForm3 (h q) (gradVec3 h ρ q) = invQuadForm3 (h q) (fun k => pderiv3 k ρ q) := by
    intro q hq
    have hu : IsUnit (h q).det :=
      isUnit_iff_ne_zero.mpr (ne_of_lt (isLorentzianMatrix3_quotientMetric3 S hq.2).det_neg)
    have hmul : (h q) * (h q)⁻¹ = 1 := Matrix.mul_nonsing_inv (h q) hu
    have hlow : ∀ a : Fin 3, (∑ b : Fin 3, h q a b * gradVec3 h ρ q b) = pderiv3 a ρ q := by
      intro a; unfold gradVec3
      calc
        (∑ b : Fin 3, h q a b * ∑ k : Fin 3, (h q)⁻¹ b k * pderiv3 k ρ q) =
          ∑ k : Fin 3, ((h q * (h q)⁻¹) a k) * pderiv3 k ρ q := by
            simp only [Matrix.mul_apply, Fin.sum_univ_three]; ring
        _ = pderiv3 a ρ q := by rw [hmul]; simp [Matrix.one_apply]
    unfold quadForm3 bilinForm3
    have hrw : (∑ a : Fin 3, ∑ b : Fin 3, gradVec3 h ρ q a * h q a b * gradVec3 h ρ q b) =
        ∑ a : Fin 3, gradVec3 h ρ q a * (∑ b : Fin 3, h q a b * gradVec3 h ρ q b) := by
      simp only [Fin.sum_univ_three]; ring
    rw [hrw]; simp_rw [hlow]
    unfold gradVec3 invQuadForm3
    simp only [Fin.sum_univ_three]; ring
  have hgrad_sq_const : ∀ θ : ℝ,
      quadForm3 (h (σ θ)) (gradVec3 h ρ (σ θ)) = quadForm3 (h p) (gradVec3 h ρ p) := by
    have hhd : ∀ θ : ℝ, HasDerivAt (fun τ => quadForm3 (h (σ τ)) (gradVec3 h ρ (σ τ))) 0 θ := by
      intro θ
      have hq_Wp := hσ_Wp θ
      have hqΩ : σ θ ∈ S.Ω₃ := S.Q_sub_Ω₃ hq_Wp.2.1
      have hgd : ∀ a : Fin 3, DifferentiableAt ℝ (fun y => gradVec3 h ρ y a) (σ θ) := fun a =>
        (((hgrad_cd a).contDiffAt (hW_plus_open.mem_nhds hq_Wp)).of_le
          (by simp)).differentiableAt one_ne_zero
      have hhd_g : ∀ a : Fin 3,
          HasDerivAt (fun τ => gradVec3 h ρ (σ τ) a)
            (dirDeriv3 (fun y => gradVec3 h ρ y a) (σ θ) (Z₃ (σ θ))) θ :=
        fun a => hasDerivAt_comp_vec3 (hgd a) (hσ_hd θ)
      have hhd_h : ∀ a b : Fin 3,
          HasDerivAt (fun τ => h (σ τ) a b)
            (∑ u : Fin 3, Z₃ (σ θ) u *
              ∑ s : Fin 3, (christoffel3 h (σ θ) s u a * h (σ θ) s b +
                            christoffel3 h (σ θ) s u b * h (σ θ) a s)) θ := by
        intro a b
        have hd : DifferentiableAt ℝ (fun y => h y a b) (σ θ) :=
          (((contDiffOn_quotientMetric3 S a b).contDiffAt (S.isOpen_Ω₃.mem_nhds hqΩ)).of_le
            (by simp)).differentiableAt one_ne_zero
        have hc := hasDerivAt_comp_vec3 hd (hσ_hd θ)
        refine hc.congr_deriv ?_
        unfold dirDeriv3
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [pderiv3_quotientMetric3_eq_christoffel_sum S hq_Wp.2 u a b]
      unfold quadForm3 bilinForm3
      refine (HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ =>
        (((hhd_g a).fun_mul (hhd_h a b)).fun_mul (hhd_g b))).congr_deriv ?_
      have hhs : ∀ a b : Fin 3, h (σ θ) a b = h (σ θ) b a := fun a b => by
        have := congr_fun (congr_fun (isLorentzianMatrix3_quotientMetric3 S hq_Wp.2).symm b) a
        simpa [Matrix.transpose_apply] using this
      have hcov_eq :
          2 * bilinForm3 (h (σ θ))
            (covDerivAlongVec3 h (Z₃ (σ θ)) (gradVec3 h ρ) (σ θ))
            (gradVec3 h ρ (σ θ)) = 0 := by
        rw [(h327 (σ θ) hq_Wp).2.1]
        have hlin :
            bilinForm3 (h (σ θ))
              ((invQuadForm3 (h (σ θ)) (fun k => pderiv3 k ρ (σ θ)) / ρ (σ θ)) • Z₃ (σ θ))
              (gradVec3 h ρ (σ θ)) =
            (invQuadForm3 (h (σ θ)) (fun k => pderiv3 k ρ (σ θ)) / ρ (σ θ)) *
              bilinForm3 (h (σ θ)) (Z₃ (σ θ)) (gradVec3 h ρ (σ θ)) := by
          unfold bilinForm3
          simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
        rw [hlin, hgrad_orth_Z₃ (σ θ) hq_Wp, mul_zero, mul_zero]
      unfold bilinForm3 covDerivAlongVec3 at hcov_eq
      unfold dirDeriv3
      simp only [Fin.sum_univ_three] at hcov_eq ⊢
      rw [hhs 0 1, hhs 0 2, hhs 1 2] at hcov_eq ⊢
      linarith
    intro θ
    have hdiff : ∀ τ : ℝ, deriv (fun r => quadForm3 (h (σ r)) (gradVec3 h ρ (σ r))) τ = 0 :=
      fun τ => (hhd τ).deriv
    have hc := is_const_of_deriv_eq_zero (fun τ => (hhd τ).differentiableAt) hdiff θ 0
    rwa [hσ_0] at hc
  have hp_Wp : p ∈ W ∩ S.openErgoregion3 := by rw [← hσ_0]; exact hσ_Wp 0
  have hgrad_sq_nn : 0 ≤ quadForm3 (h p) (gradVec3 h ρ p) := by
    by_cases hg0 : gradVec3 h ρ p = 0
    · rw [hg0]; unfold quadForm3 bilinForm3; simp
    · let u_p : Vec3 := (ρ p)⁻¹ • Z₃ p
      have hρp_ne : ρ p ≠ 0 := ne_of_gt (hρ_props p hp_Wp).1
      have hu_unit : quadForm3 (h p) u_p = -1 := by
        have hsc : quadForm3 (h p) u_p = ((ρ p)⁻¹) ^ 2 * quadForm3 (h p) (Z₃ p) := by
          dsimp [u_p]; unfold quadForm3 bilinForm3
          simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
        have hp_quad : quadForm3 (h p) (Z₃ p) = -(ρ p) ^ 2 := (hρ_props p hp_Wp).2.1
        rw [hsc, hp_quad]; field_simp [hρp_ne]
      have hu_orth : bilinForm3 (h p) u_p (gradVec3 h ρ p) = 0 := by
        have hsc : bilinForm3 (h p) u_p (gradVec3 h ρ p) =
            (ρ p)⁻¹ * bilinForm3 (h p) (Z₃ p) (gradVec3 h ρ p) := by
          dsimp [u_p]; unfold bilinForm3
          simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
        rw [hsc, hgrad_orth_Z₃ p hp_Wp, mul_zero]
      exact le_of_lt (lorentzian3_pos_on_orth_unit_timelike
        (isLorentzianMatrix3_quotientMetric3 S hp_Wp.2) hu_unit hu_orth hg0)
  -- Maximum `m_orb = max_{θ ∈ [0, 2π]} |Z₃(σ θ)|` attained at `θ_max ∈ [0, 2π]`
  let norm_orb : ℝ → ℝ := fun θ => Real.sqrt (euclidSqFin 3 (Z₃ (σ θ)))
  have hnorm_cont : Continuous norm_orb := by
    have hc_Z : Continuous (fun θ => Z₃ (σ θ)) := by
      refine continuous_pi fun i => continuous_iff_continuousAt.mpr fun θ => ?_
      exact (((hZ₃_cd i).contDiffAt (hadm.W_open.mem_nhds (hσ_W θ))).continuousAt).comp
        hσ_cont.continuousAt
    have hc_sq : Continuous (euclidSqFin 3) := by
      simpa using (contDiff_euclidSqFin_sub 3 0).continuous
    exact Real.continuous_sqrt.comp (hc_sq.comp hc_Z)
  have h0_2pi : (0 : ℝ) ∈ Icc 0 (2 * Real.pi) := ⟨le_rfl, by positivity⟩
  obtain ⟨θ_max, hθ_max_mem, hθ_max_isMax⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨0, h0_2pi⟩ hnorm_cont.continuousOn
  let m_orb : ℝ := norm_orb θ_max
  have hm_orb_ge_all : ∀ θ : ℝ, norm_orb θ ≤ m_orb := by
    intro θ
    let T_per : ℝ := 2 * Real.pi
    have hT_pos : 0 < T_per := by dsimp [T_per]; positivity
    let k_int : ℤ := Int.floor (θ / T_per)
    let θ_red : ℝ := θ - (k_int : ℝ) * T_per
    have hθ_red_Icc : θ_red ∈ Icc 0 (2 * Real.pi) := by
      constructor
      · have hle := Int.floor_le (θ / T_per)
        have := (le_div_iff₀ hT_pos).mp hle
        dsimp [θ_red, k_int, T_per] at *; linarith
      · have hlt := Int.lt_floor_add_one (θ / T_per)
        have := (div_lt_iff₀ hT_pos).mp hlt
        dsimp [θ_red, k_int, T_per] at *; linarith
    have hσ_eq : σ θ = σ θ_red := by
      have hflow_int := hpflow.flow_add_int_mul_period hx₀_W θ_red k_int
      have hsum : θ_red + (k_int : ℝ) * (2 * Real.pi) = θ := by
        dsimp [θ_red, T_per]; ring
      rw [← hsum]
      dsimp [σ]
      rw [hflow_int]
    have hnorm_eq : norm_orb θ = norm_orb θ_red := by dsimp [norm_orb]; rw [hσ_eq]
    rw [hnorm_eq]
    exact hθ_max_isMax hθ_red_Icc
  have hm_orb_ge_p : Real.sqrt (euclidSqFin 3 (Z₃ p)) ≤ m_orb := by
    simpa [norm_orb, hσ_0] using hm_orb_ge_all 0
  have hm_orb_pos : 0 < m_orb := by
    have hZp_ne : Z₃ p ≠ 0 := by
      intro h0
      have h1 : quadForm3 (h p) (Z₃ p) = -(ρ p) ^ 2 := (hρ_props p hp_Wp).2.1
      have h2 : 0 < ρ p := (hρ_props p hp_Wp).1
      rw [h0] at h1; unfold quadForm3 bilinForm3 at h1; simp at h1
      nlinarith
    have hsq_pos : 0 < euclidSqFin 3 (Z₃ p) := by
      by_contra hnot; push Not at hnot
      have h0 : euclidSqFin 3 (Z₃ p) = 0 := le_antisymm hnot (euclidSqFin_nonneg 3 _)
      apply hZp_ne; ext i
      have hi : (Z₃ p i) ^ 2 ≤ 0 := by
        rw [← h0]
        exact Finset.single_le_sum (f := fun j : Fin 3 => (Z₃ p j) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp (le_antisymm hi (sq_nonneg _))
    exact lt_of_lt_of_le (Real.sqrt_pos.mpr hsq_pos) hm_orb_ge_p
  have hm_orb_ne : m_orb ≠ 0 := ne_of_gt hm_orb_pos
  have hm_sq : m_orb ^ 2 = euclidSqFin 3 (Z₃ (σ θ_max)) :=
    Real.sq_sqrt (euclidSqFin_nonneg 3 _)
  -- Rescaled trajectory `(γ_orb, V_orb, A_orb, ν_orb)` centered at `θ_max`
  let ν_orb : ℝ := Real.sqrt (quadForm3 (h p) (gradVec3 h ρ p)) / m_orb
  have hν_nn : 0 ≤ ν_orb := div_nonneg (Real.sqrt_nonneg _) (le_of_lt hm_orb_pos)
  have hν_sq : ν_orb ^ 2 = quadForm3 (h p) (gradVec3 h ρ p) / m_orb ^ 2 := by
    dsimp [ν_orb]
    rw [div_pow, Real.sq_sqrt hgrad_sq_nn]
  let θ_of : ℝ → ℝ := fun t => θ_max + t / m_orb
  let γ_orb : ℝ → Vec3 := fun t => σ (θ_of t)
  let V_orb : ℝ → Vec3 := fun t => m_orb⁻¹ • Z₃ (γ_orb t)
  let A_orb : ℝ → Vec3 := fun t => (ρ p / m_orb ^ 2) • gradVec3 h ρ (γ_orb t)
  have hγ_K : ∀ t : ℝ, γ_orb t ∈ K := fun t => hσ_K (θ_of t)
  have hγ_Wp : ∀ t : ℝ, γ_orb t ∈ W ∩ S.openErgoregion3 := fun t => hσ_Wp (θ_of t)
  have hV_sq_le1 : ∀ t : ℝ, euclidSqFin 3 (V_orb t) ≤ 1 := by
    intro t
    have hsc : euclidSqFin 3 (V_orb t) = (m_orb⁻¹) ^ 2 * euclidSqFin 3 (Z₃ (γ_orb t)) := by
      dsimp [V_orb]; unfold euclidSqFin
      simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
    have hle := hm_orb_ge_all (θ_of t)
    have hsq_le : euclidSqFin 3 (Z₃ (γ_orb t)) ≤ m_orb ^ 2 := by
      have := mul_self_le_mul_self (Real.sqrt_nonneg _) hle
      rwa [← sq, ← sq, Real.sq_sqrt (euclidSqFin_nonneg 3 _)] at this
    rw [hsc]
    have := mul_le_mul_of_nonneg_left hsq_le (sq_nonneg m_orb⁻¹)
    have h1 : (m_orb⁻¹) ^ 2 * m_orb ^ 2 = 1 := by field_simp [hm_orb_ne]
    rwa [h1] at this
  have hV0_sq : euclidSqFin 3 (V_orb 0) = 1 := by
    have h0 : γ_orb 0 = σ θ_max := by dsimp [γ_orb, θ_of]; simp
    have hsc : euclidSqFin 3 (V_orb 0) = (m_orb⁻¹) ^ 2 * euclidSqFin 3 (Z₃ (σ θ_max)) := by
      dsimp [V_orb]; rw [h0]; unfold euclidSqFin
      simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
    rw [hsc, ← hm_sq]; field_simp [hm_orb_ne]
  have hquads : ∀ t : ℝ,
      quadForm3 (h (γ_orb t)) (V_orb t) = -(ρ p / m_orb) ^ 2 ∧
      bilinForm3 (h (γ_orb t)) (V_orb t) (A_orb t) = 0 ∧
      quadForm3 (h (γ_orb t)) (A_orb t) = (ρ p / m_orb) ^ 2 * ν_orb ^ 2 := by
    intro t
    have hρ_t : ρ (γ_orb t) = ρ p := hρ_const (θ_of t)
    refine ⟨?_, ?_, ?_⟩
    · have hsc : quadForm3 (h (γ_orb t)) (V_orb t) =
          (m_orb⁻¹) ^ 2 * quadForm3 (h (γ_orb t)) (Z₃ (γ_orb t)) := by
        dsimp [V_orb]; unfold quadForm3 bilinForm3
        simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
      have hq_γ : quadForm3 (h (γ_orb t)) (Z₃ (γ_orb t)) = -(ρ (γ_orb t)) ^ 2 :=
        (hρ_props (γ_orb t) (hγ_Wp t)).2.1
      rw [hsc, hq_γ, hρ_t]
      field_simp [hm_orb_ne]
    · have hsc : bilinForm3 (h (γ_orb t)) (V_orb t) (A_orb t) =
          (m_orb⁻¹ * (ρ p / m_orb ^ 2)) *
            bilinForm3 (h (γ_orb t)) (Z₃ (γ_orb t)) (gradVec3 h ρ (γ_orb t)) := by
        dsimp [V_orb, A_orb]; unfold bilinForm3
        simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
      rw [hsc, hgrad_orth_Z₃ (γ_orb t) (hγ_Wp t), mul_zero]
    · have hsc : quadForm3 (h (γ_orb t)) (A_orb t) =
          (ρ p / m_orb ^ 2) ^ 2 * quadForm3 (h (γ_orb t)) (gradVec3 h ρ (γ_orb t)) := by
        dsimp [A_orb]; unfold quadForm3 bilinForm3
        simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
      rw [hsc, hgrad_sq_const (θ_of t), hν_sq]
      field_simp [hm_orb_ne]
  -- Verify ODE system `(3.32)` along `(γ_orb, V_orb, A_orb, ν_orb)`
  have hγ_hd : ∀ t : ℝ, ∀ i : Fin 3, HasDerivAt (fun r => γ_orb r i) (V_orb t i) t := by
    intro t i
    have hθ_hd : HasDerivAt θ_of (m_orb⁻¹) t := by
      have h1 := ((hasDerivAt_id t).div_const m_orb).const_add θ_max
      exact h1.congr_deriv (by ring)
    have hc := (hσ_hd (θ_of t) i).comp t hθ_hd
    exact hc.congr_deriv (by dsimp [V_orb, γ_orb]; ring)
  have hV_hd : ∀ t : ℝ, ∀ i : Fin 3,
      HasDerivAt (fun r => V_orb r i)
        (A_orb t i -
          ∑ k : Fin 3, ∑ l : Fin 3,
            christoffel3 h (γ_orb t) i k l * V_orb t k * V_orb t l) t := by
    intro t i
    have hZd : DifferentiableAt ℝ (fun y => Z₃ y i) (γ_orb t) :=
      (((hZ₃_cd i).contDiffAt (hadm.W_open.mem_nhds (hγ_Wp t).1)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hc := (hasDerivAt_comp_vec3 hZd (hγ_hd t)).const_mul (m_orb⁻¹)
    change HasDerivAt (fun r => m_orb⁻¹ * Z₃ (γ_orb r) i) _ t
    refine hc.congr_deriv ?_
    have hcov1 := congr_fun (h327 (γ_orb t) (hγ_Wp t)).1 i
    dsimp -zeta only [covDerivVec3, covDerivAlongVec3, dirDeriv3] at hcov1
    change (∑ k : Fin 3, Z₃ (γ_orb t) k * pderiv3 k (fun y => Z₃ y i) (γ_orb t)) +
      (∑ k : Fin 3, ∑ l : Fin 3,
        christoffel3 h (γ_orb t) i k l * Z₃ (γ_orb t) k * Z₃ (γ_orb t) l) =
      ρ (γ_orb t) * gradVec3 h ρ (γ_orb t) i at hcov1
    rw [hρ_const (θ_of t)] at hcov1
    dsimp only [dirDeriv3, V_orb, A_orb, Pi.smul_apply, smul_eq_mul]
    have hdir :
        m_orb⁻¹ * (∑ k : Fin 3, (m_orb⁻¹ * Z₃ (γ_orb t) k) *
          pderiv3 k (fun y => Z₃ y i) (γ_orb t)) =
        (m_orb ^ 2)⁻¹ * (∑ k : Fin 3, Z₃ (γ_orb t) k *
          pderiv3 k (fun y => Z₃ y i) (γ_orb t)) := by
      simp only [Fin.sum_univ_three]; field_simp [hm_orb_ne]
    have hchr :
        (∑ k : Fin 3, ∑ l : Fin 3,
          christoffel3 h (γ_orb t) i k l * (m_orb⁻¹ * Z₃ (γ_orb t) k) *
            (m_orb⁻¹ * Z₃ (γ_orb t) l)) =
        (m_orb ^ 2)⁻¹ * (∑ k : Fin 3, ∑ l : Fin 3,
          christoffel3 h (γ_orb t) i k l * Z₃ (γ_orb t) k * Z₃ (γ_orb t) l) := by
      simp only [Fin.sum_univ_three]; field_simp [hm_orb_ne]
    rw [hdir, hchr]
    have := congr_arg ((m_orb ^ 2)⁻¹ * ·) hcov1
    field_simp [hm_orb_ne] at this ⊢
    linarith
  have hA_hd : ∀ t : ℝ, ∀ i : Fin 3,
      HasDerivAt (fun r => A_orb r i)
        (ν_orb ^ 2 * V_orb t i -
          ∑ k : Fin 3, ∑ l : Fin 3,
            christoffel3 h (γ_orb t) i k l * V_orb t k * A_orb t l) t := by
    intro t i
    have hgd : DifferentiableAt ℝ (fun y => gradVec3 h ρ y i) (γ_orb t) :=
      (((hgrad_cd i).contDiffAt (hW_plus_open.mem_nhds (hγ_Wp t))).of_le
        (by simp)).differentiableAt one_ne_zero
    have hc := (hasDerivAt_comp_vec3 hgd (hγ_hd t)).const_mul (ρ p / m_orb ^ 2)
    change HasDerivAt (fun r => (ρ p / m_orb ^ 2) * gradVec3 h ρ (γ_orb r) i) _ t
    refine hc.congr_deriv ?_
    have hcov2 := congr_fun (h327 (γ_orb t) (hγ_Wp t)).2.1 i
    dsimp -zeta only [covDerivAlongVec3, dirDeriv3] at hcov2
    change (∑ k : Fin 3, Z₃ (γ_orb t) k * pderiv3 k (fun y => gradVec3 h ρ y i) (γ_orb t)) +
      (∑ k : Fin 3, ∑ l : Fin 3,
        christoffel3 h (γ_orb t) i k l * Z₃ (γ_orb t) k * gradVec3 h ρ (γ_orb t) l) =
      (invQuadForm3 (h (γ_orb t)) (fun k => pderiv3 k ρ (γ_orb t)) / ρ (γ_orb t)) *
        Z₃ (γ_orb t) i at hcov2
    rw [← hgrad_sq_eq_inv (γ_orb t) (hγ_Wp t), hgrad_sq_const (θ_of t), hρ_const (θ_of t)] at hcov2
    have hρp_ne : ρ p ≠ 0 := ne_of_gt (hρ_props p hp_Wp).1
    dsimp only [dirDeriv3, V_orb, A_orb, Pi.smul_apply, smul_eq_mul]
    rw [hν_sq]
    have hdir :
        (ρ p / m_orb ^ 2) * (∑ k : Fin 3, (m_orb⁻¹ * Z₃ (γ_orb t) k) *
          pderiv3 k (fun y => gradVec3 h ρ y i) (γ_orb t)) =
        (ρ p / m_orb ^ 3) * (∑ k : Fin 3, Z₃ (γ_orb t) k *
          pderiv3 k (fun y => gradVec3 h ρ y i) (γ_orb t)) := by
      simp only [Fin.sum_univ_three]; field_simp [hm_orb_ne]
    have hchr :
        (∑ k : Fin 3, ∑ l : Fin 3,
          christoffel3 h (γ_orb t) i k l * (m_orb⁻¹ * Z₃ (γ_orb t) k) *
            ((ρ p / m_orb ^ 2) * gradVec3 h ρ (γ_orb t) l)) =
        (ρ p / m_orb ^ 3) * (∑ k : Fin 3, ∑ l : Fin 3,
          christoffel3 h (γ_orb t) i k l * Z₃ (γ_orb t) k * gradVec3 h ρ (γ_orb t) l) := by
      simp only [Fin.sum_univ_three]; field_simp [hm_orb_ne]
    rw [hdir, hchr]
    have := congr_arg ((ρ p / m_orb ^ 3) * ·) hcov2
    field_simp [hm_orb_ne, hρp_ne] at this ⊢
    linarith
  have hpack_ode : ∀ t : ℝ, ∀ k : Fin 10,
      HasDerivAt (fun r => pack10 (γ_orb r) (V_orb r) (A_orb r) ν_orb k)
        (orbitFlowVec10 h (pack10 (γ_orb t) (V_orb t) (A_orb t) ν_orb) k) t := by
    intro t k
    have H := (hasDerivAt_pack10_iff (γ := γ_orb) (v := V_orb) (a := A_orb)
      (ν := fun _ => ν_orb) (dγ := V_orb t)
      (dv := fun i => A_orb t i - ∑ k, ∑ l, christoffel3 h (γ_orb t) i k l * V_orb t k * V_orb t l)
      (da := fun i => ν_orb ^ 2 * V_orb t i -
        ∑ k, ∑ l, christoffel3 h (γ_orb t) i k l * V_orb t k * A_orb t l)
      (dν := 0) (s := t)).mpr ⟨hγ_hd t, hV_hd t, hA_hd t, hasDerivAt_const t ν_orb⟩ k
    dsimp only [orbitFlowVec10]
    rw [unpackQ10_pack10, unpackV10_pack10, unpackA10_pack10, unpackNu10_pack10]
    exact H
  -- Second-derivative estimate `(3.29)` at `t = 0`: `(1/2) |A_orb 0|² + ν_orb² ≤ C_init`
  have hV_abs_le1 : ∀ t : ℝ, ∀ k : Fin 3, |V_orb t k| ≤ 1 := by
    intro t k
    have hk : (V_orb t k) ^ 2 ≤ 1 ^ 2 := by
      have h1 : (V_orb t k) ^ 2 ≤ euclidSqFin 3 (V_orb t) :=
        Finset.single_le_sum (f := fun j : Fin 3 => (V_orb t j) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
      nlinarith [h1, hV_sq_le1 t]
    simpa [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hk
  let dV_orb : ℝ → Vec3 := fun t i =>
    A_orb t i - ∑ k : Fin 3, ∑ l : Fin 3, christoffel3 h (γ_orb t) i k l * V_orb t k * V_orb t l
  let ddV_orb : ℝ → Vec3 := fun t i =>
    (ν_orb ^ 2 * V_orb t i -
      ∑ k : Fin 3, ∑ l : Fin 3, christoffel3 h (γ_orb t) i k l * V_orb t k * A_orb t l) -
    ∑ k : Fin 3, ∑ l : Fin 3,
      (((∑ r : Fin 3, V_orb t r *
          pderiv3 r (fun y => christoffel3 h y i k l) (γ_orb t)) * V_orb t k +
        christoffel3 h (γ_orb t) i k l * dV_orb t k) * V_orb t l +
       (christoffel3 h (γ_orb t) i k l * V_orb t k) * dV_orb t l)
  have hddV_hd : ∀ t : ℝ, ∀ i : Fin 3, HasDerivAt (fun r => dV_orb r i) (ddV_orb t i) t := by
    intro t i
    have hchr_hd : ∀ k l : Fin 3,
        HasDerivAt (fun r => christoffel3 h (γ_orb r) i k l)
          (∑ u : Fin 3, V_orb t u *
            pderiv3 u (fun y => christoffel3 h y i k l) (γ_orb t)) t := by
      intro k l
      have hd : DifferentiableAt ℝ (fun y => christoffel3 h y i k l) (γ_orb t) :=
        (((contDiffOn_christoffel3_quotientMetric3 S i k l).contDiffAt
          (S.isOpen_openErgoregion3.mem_nhds (hγ_Wp t).2)).of_le
          (by simp)).differentiableAt one_ne_zero
      exact hasDerivAt_comp_vec3 hd (hγ_hd t)
    dsimp only [dV_orb, ddV_orb]
    refine (hA_hd t i).sub ?_
    exact HasDerivAt.fun_sum fun k _ => HasDerivAt.fun_sum fun l _ =>
      (((hchr_hd k l).fun_mul (hV_hd t k)).fun_mul (hV_hd t l))
  let f_sq : ℝ → ℝ := fun t => ∑ i : Fin 3, V_orb t i * V_orb t i
  let df_sq : ℝ → ℝ := fun t => 2 * ∑ i : Fin 3, V_orb t i * dV_orb t i
  let ddf_sq : ℝ → ℝ := fun t =>
    2 * ∑ i : Fin 3, (dV_orb t i * dV_orb t i + V_orb t i * ddV_orb t i)
  have hf_sq_max : ∀ t : ℝ, f_sq t ≤ f_sq 0 := by
    intro t
    have hft : f_sq t = euclidSqFin 3 (V_orb t) := by
      dsimp [f_sq]; unfold euclidSqFin; simp [sq]
    have hf0 : f_sq 0 = 1 := by rw [← hV0_sq]; dsimp [f_sq]; unfold euclidSqFin; simp [sq]
    rw [hft, hf0]; exact hV_sq_le1 t
  have hf_sq_hd : ∀ t : ℝ, HasDerivAt f_sq (df_sq t) t := by
    intro t
    dsimp only [f_sq]
    refine (HasDerivAt.fun_sum fun i _ => (hV_hd t i).fun_mul (hV_hd t i)).congr_deriv ?_
    dsimp [df_sq, dV_orb]; simp only [Fin.sum_univ_three]; ring
  have hdf_sq_hd : ∀ t : ℝ, HasDerivAt df_sq (ddf_sq t) t := by
    intro t
    dsimp only [df_sq]
    exact ((HasDerivAt.fun_sum fun i _ =>
      (hV_hd t i).fun_mul (hddV_hd t i)).const_mul 2).congr_deriv rfl
  have hddf_cont0 : ContinuousAt ddf_sq 0 := by
    have hγ_c : ContinuousAt γ_orb 0 :=
      continuousAt_pi.mpr fun i => (hγ_hd 0 i).continuousAt
    have hV_c : ∀ i : Fin 3, ContinuousAt (fun t => V_orb t i) 0 :=
      fun i => (hV_hd 0 i).continuousAt
    have hA_c : ∀ i : Fin 3, ContinuousAt (fun t => A_orb t i) 0 :=
      fun i => (hA_hd 0 i).continuousAt
    have hdV_c : ∀ i : Fin 3, ContinuousAt (fun t => dV_orb t i) 0 :=
      fun i => (hddV_hd 0 i).continuousAt
    have hchr_c : ∀ i k l : Fin 3, ContinuousAt (fun t => christoffel3 h (γ_orb t) i k l) 0 :=
      fun i k l => (((contDiffOn_christoffel3_quotientMetric3 S i k l).contDiffAt
        (S.isOpen_openErgoregion3.mem_nhds (hγ_Wp 0).2)).continuousAt).comp hγ_c
    have hdchr_c : ∀ r i k l : Fin 3,
        ContinuousAt (fun t => pderiv3 r (fun y => christoffel3 h y i k l) (γ_orb t)) 0 :=
      fun r i k l => (((contDiffOn_pderiv3_top r S.isOpen_openErgoregion3
        (contDiffOn_christoffel3_quotientMetric3 S i k l)).contDiffAt
        (S.isOpen_openErgoregion3.mem_nhds (hγ_Wp 0).2)).continuousAt).comp hγ_c
    have hddV_c : ∀ i : Fin 3, ContinuousAt (fun t => ddV_orb t i) 0 := by
      intro i
      rw [ContinuousAt]
      dsimp only [ddV_orb]
      refine ((continuousAt_const.mul (hV_c i)).tendsto.sub
        (tendsto_finsetSum univ fun k _ => tendsto_finsetSum univ fun l _ =>
          (((hchr_c i k l).mul (hV_c k)).mul (hA_c l)).tendsto)).sub ?_
      exact tendsto_finsetSum univ fun k _ => tendsto_finsetSum univ fun l _ =>
        ((((tendsto_finsetSum univ fun r _ => ((hV_c r).mul (hdchr_c r i k l)).tendsto).mul
          (hV_c k).tendsto).add ((hchr_c i k l).mul (hdV_c k)).tendsto).mul
          (hV_c l).tendsto).add
        (((hchr_c i k l).mul (hV_c k)).mul (hdV_c l)).tendsto
    rw [ContinuousAt]
    dsimp only [ddf_sq]
    exact tendsto_const_nhds.mul (tendsto_finsetSum univ fun i _ =>
      (((hdV_c i).mul (hdV_c i)).add ((hV_c i).mul (hddV_c i))).tendsto)
  have hddf_nonpos : ddf_sq 0 ≤ 0 :=
    deriv2_nonpos_of_global_max hf_sq_max hf_sq_hd hdf_sq_hd hddf_cont0
  have hinit_bound : (1 / 2 : ℝ) * euclidSqFin 3 (A_orb 0) + ν_orb ^ 2 ≤ C_init := by
    let Γ_V0 : Vec3 := fun i =>
      ∑ k : Fin 3, ∑ l : Fin 3, christoffel3 h (γ_orb 0) i k l * V_orb 0 k * V_orb 0 l
    have hΓ_V0_bdd : ∀ i : Fin 3, |Γ_V0 i| ≤ 9 * M_Γ := by
      intro i; dsimp [Γ_V0]
      have h1 : |∑ k : Fin 3, ∑ l : Fin 3,
          christoffel3 h (γ_orb 0) i k l * V_orb 0 k * V_orb 0 l| ≤
          ∑ k : Fin 3, ∑ l : Fin 3, M_Γ * 1 * 1 := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
        rw [abs_mul, abs_mul]
        exact mul_le_mul (mul_le_mul (hΓ_bdd (γ_orb 0) (hγ_K 0) i k l)
          (hV_abs_le1 0 k) (abs_nonneg _) hM_Γ_nn)
          (hV_abs_le1 0 l) (abs_nonneg _) (by positivity)
      have hconst : (∑ _k : Fin 3, ∑ _l : Fin 3, M_Γ * 1 * 1) = 9 * M_Γ := by
        simp only [Fin.sum_univ_three]; ring
      exact h1.trans (le_of_eq hconst)
    have hhalf :
        euclidSqFin 3 (A_orb 0) + ν_orb ^ 2 ≤
          2 * ∑ i : Fin 3, A_orb 0 i * Γ_V0 i +
          ∑ i : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
            V_orb 0 i * christoffel3 h (γ_orb 0) i k l * V_orb 0 k * A_orb 0 l +
          2 * ∑ i : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
            V_orb 0 i * christoffel3 h (γ_orb 0) i k l * A_orb 0 k * V_orb 0 l -
          2 * ∑ i : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
            V_orb 0 i * christoffel3 h (γ_orb 0) i k l * Γ_V0 k * V_orb 0 l +
          ∑ i : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, ∑ r : Fin 3,
            V_orb 0 i * pderiv3 r (fun y => christoffel3 h y i k l) (γ_orb 0) *
              V_orb 0 r * V_orb 0 k * V_orb 0 l := by
      have hv0_1 : ∑ i : Fin 3, (V_orb 0 i) ^ 2 = 1 := hV0_sq
      have hsq_nonneg : 0 ≤ ∑ i : Fin 3, (Γ_V0 i) ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hterm_i : ∀ i : Fin 3,
          dV_orb 0 i * dV_orb 0 i + V_orb 0 i * ddV_orb 0 i =
            (A_orb 0 i) ^ 2 - 2 * (A_orb 0 i * Γ_V0 i) + (Γ_V0 i) ^ 2 +
            ν_orb ^ 2 * (V_orb 0 i) ^ 2 -
            (∑ k : Fin 3, ∑ l : Fin 3,
              V_orb 0 i * christoffel3 h (γ_orb 0) i k l * V_orb 0 k * A_orb 0 l +
             2 * ∑ k : Fin 3, ∑ l : Fin 3,
              V_orb 0 i * christoffel3 h (γ_orb 0) i k l * A_orb 0 k * V_orb 0 l -
             2 * ∑ k : Fin 3, ∑ l : Fin 3,
              V_orb 0 i * christoffel3 h (γ_orb 0) i k l * Γ_V0 k * V_orb 0 l +
             ∑ k : Fin 3, ∑ l : Fin 3, ∑ r : Fin 3,
              V_orb 0 i * pderiv3 r (fun y => christoffel3 h y i k l) (γ_orb 0) *
                V_orb 0 r * V_orb 0 k * V_orb 0 l) := by
        intro i
        have hdV_i : dV_orb 0 i = A_orb 0 i - Γ_V0 i := rfl
        have hdV_all : ∀ a : Fin 3, dV_orb 0 a = A_orb 0 a - Γ_V0 a := fun _ => rfl
        have hddV_i :
            V_orb 0 i * ddV_orb 0 i =
              ν_orb ^ 2 * (V_orb 0 i) ^ 2 -
              ∑ k : Fin 3, ∑ l : Fin 3,
                V_orb 0 i * christoffel3 h (γ_orb 0) i k l * V_orb 0 k * A_orb 0 l -
              ∑ k : Fin 3, ∑ l : Fin 3,
                ((∑ r : Fin 3,
                    V_orb 0 i * pderiv3 r (fun y => christoffel3 h y i k l) (γ_orb 0) *
                      V_orb 0 r * V_orb 0 k * V_orb 0 l) +
                 V_orb 0 i * christoffel3 h (γ_orb 0) i k l * (A_orb 0 k - Γ_V0 k) * V_orb 0 l +
                 V_orb 0 i * christoffel3 h (γ_orb 0) i k l * V_orb 0 k * (A_orb 0 l - Γ_V0 l)) := by
          dsimp only [ddV_orb]
          simp_rw [hdV_all]
          have h1 : V_orb 0 i * (∑ k : Fin 3, ∑ l : Fin 3,
              christoffel3 h (γ_orb 0) i k l * V_orb 0 k * A_orb 0 l) =
              ∑ k : Fin 3, ∑ l : Fin 3,
                V_orb 0 i * christoffel3 h (γ_orb 0) i k l * V_orb 0 k * A_orb 0 l := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
          have h2 : V_orb 0 i * (∑ k : Fin 3, ∑ l : Fin 3,
              (((∑ r : Fin 3, V_orb 0 r * pderiv3 r (fun y => christoffel3 h y i k l) (γ_orb 0)) *
                  V_orb 0 k + christoffel3 h (γ_orb 0) i k l * (A_orb 0 k - Γ_V0 k)) * V_orb 0 l +
                christoffel3 h (γ_orb 0) i k l * V_orb 0 k * (A_orb 0 l - Γ_V0 l))) =
              ∑ k : Fin 3, ∑ l : Fin 3,
                ((∑ r : Fin 3,
                    V_orb 0 i * pderiv3 r (fun y => christoffel3 h y i k l) (γ_orb 0) *
                      V_orb 0 r * V_orb 0 k * V_orb 0 l) +
                 V_orb 0 i * christoffel3 h (γ_orb 0) i k l * (A_orb 0 k - Γ_V0 k) * V_orb 0 l +
                 V_orb 0 i * christoffel3 h (γ_orb 0) i k l * V_orb 0 k * (A_orb 0 l - Γ_V0 l)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => ?_
            have hr : V_orb 0 i * ((∑ r : Fin 3,
                V_orb 0 r * pderiv3 r (fun y => christoffel3 h y i k l) (γ_orb 0)) *
                V_orb 0 k * V_orb 0 l) =
                ∑ r : Fin 3,
                  V_orb 0 i * pderiv3 r (fun y => christoffel3 h y i k l) (γ_orb 0) *
                    V_orb 0 r * V_orb 0 k * V_orb 0 l := by
              rw [← mul_assoc, ← mul_assoc, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
              refine Finset.sum_congr rfl fun r _ => by ring
            linarith [hr]
          linarith [h1, h2]
        have hsym_kl :
            (∑ k : Fin 3, ∑ l : Fin 3,
              V_orb 0 i * christoffel3 h (γ_orb 0) i k l * V_orb 0 k * (A_orb 0 l - Γ_V0 l)) =
            ∑ k : Fin 3, ∑ l : Fin 3,
              V_orb 0 i * christoffel3 h (γ_orb 0) i k l * (A_orb 0 k - Γ_V0 k) * V_orb 0 l := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
          have hcs : christoffel3 h (γ_orb 0) i k l = christoffel3 h (γ_orb 0) i l k := by
            unfold christoffel3
            refine congr_arg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun m _ => ?_)
            have hev_kl : (fun y => h y k l) =ᶠ[𝓝 (γ_orb 0)] fun y => h y l k := by
              filter_upwards [S.isOpen_openErgoregion3.mem_nhds (hγ_Wp 0).2] with y hy
              have := congr_fun (congr_fun (isLorentzianMatrix3_quotientMetric3 S hy).symm l) k
              simpa [Matrix.transpose_apply] using this
            rw [pderiv3_eq_of_eventuallyEq hev_kl m]; ring
          rw [hcs]; ring
        rw [hdV_i, hddV_i]
        have hsplit :
            (∑ k : Fin 3, ∑ l : Fin 3,
              ((∑ r : Fin 3,
                  V_orb 0 i * pderiv3 r (fun y => christoffel3 h y i k l) (γ_orb 0) *
                    V_orb 0 r * V_orb 0 k * V_orb 0 l) +
               V_orb 0 i * christoffel3 h (γ_orb 0) i k l * (A_orb 0 k - Γ_V0 k) * V_orb 0 l +
               V_orb 0 i * christoffel3 h (γ_orb 0) i k l * V_orb 0 k * (A_orb 0 l - Γ_V0 l))) =
            (∑ k : Fin 3, ∑ l : Fin 3, ∑ r : Fin 3,
              V_orb 0 i * pderiv3 r (fun y => christoffel3 h y i k l) (γ_orb 0) *
                V_orb 0 r * V_orb 0 k * V_orb 0 l) +
            2 * ∑ k : Fin 3, ∑ l : Fin 3,
              V_orb 0 i * christoffel3 h (γ_orb 0) i k l * A_orb 0 k * V_orb 0 l -
            2 * ∑ k : Fin 3, ∑ l : Fin 3,
              V_orb 0 i * christoffel3 h (γ_orb 0) i k l * Γ_V0 k * V_orb 0 l := by
          simp_rw [Finset.sum_add_distrib]
          rw [hsym_kl]
          have hsub_kl :
              (∑ k : Fin 3, ∑ l : Fin 3,
                V_orb 0 i * christoffel3 h (γ_orb 0) i k l * (A_orb 0 k - Γ_V0 k) * V_orb 0 l) =
              (∑ k : Fin 3, ∑ l : Fin 3,
                V_orb 0 i * christoffel3 h (γ_orb 0) i k l * A_orb 0 k * V_orb 0 l) -
              ∑ k : Fin 3, ∑ l : Fin 3,
                V_orb 0 i * christoffel3 h (γ_orb 0) i k l * Γ_V0 k * V_orb 0 l := by
            simp_rw [mul_sub, sub_mul, Finset.sum_sub_distrib]
          rw [hsub_kl]; ring
        rw [hsplit]; ring
      have hexp : (1 / 2 : ℝ) * ddf_sq 0 =
          euclidSqFin 3 (A_orb 0) - 2 * ∑ i : Fin 3, A_orb 0 i * Γ_V0 i +
          (∑ i : Fin 3, (Γ_V0 i) ^ 2) +
          ν_orb ^ 2 * (∑ i : Fin 3, (V_orb 0 i) ^ 2) -
          (∑ i : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
            V_orb 0 i * christoffel3 h (γ_orb 0) i k l * V_orb 0 k * A_orb 0 l +
           2 * ∑ i : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
            V_orb 0 i * christoffel3 h (γ_orb 0) i k l * A_orb 0 k * V_orb 0 l -
           2 * ∑ i : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
            V_orb 0 i * christoffel3 h (γ_orb 0) i k l * Γ_V0 k * V_orb 0 l +
           ∑ i : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, ∑ r : Fin 3,
            V_orb 0 i * pderiv3 r (fun y => christoffel3 h y i k l) (γ_orb 0) *
              V_orb 0 r * V_orb 0 k * V_orb 0 l) := by
        have hd0 : (1 / 2 : ℝ) * ddf_sq 0 =
            ∑ i : Fin 3, (dV_orb 0 i * dV_orb 0 i + V_orb 0 i * ddV_orb 0 i) := by
          dsimp only [ddf_sq]; ring
        rw [hd0]
        simp_rw [hterm_i, sub_eq_add_neg, neg_add_rev, neg_neg,
          Finset.sum_add_distrib, Finset.sum_neg_distrib,
          ← Finset.mul_sum, ← Finset.sum_mul]
        unfold euclidSqFin
        ring
      rw [hv0_1, mul_one] at hexp
      linarith [hddf_nonpos, hsq_nonneg, hexp]
    have ht1 : 2 * ∑ i : Fin 3, A_orb 0 i * Γ_V0 i ≤ 18 * M_Γ * ∑ i : Fin 3, |A_orb 0 i| := by
      have h1 : ∑ i : Fin 3, A_orb 0 i * Γ_V0 i ≤ ∑ i : Fin 3, |A_orb 0 i| * (9 * M_Γ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hΓ_V0_bdd i) (abs_nonneg _)
      simp only [Fin.sum_univ_three] at h1 ⊢; linarith
    have ht2 :
        ∑ i : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
          V_orb 0 i * christoffel3 h (γ_orb 0) i k l * V_orb 0 k * A_orb 0 l ≤
        9 * M_Γ * ∑ l : Fin 3, |A_orb 0 l| := by
      have h1 :
          ∑ i : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
            V_orb 0 i * christoffel3 h (γ_orb 0) i k l * V_orb 0 k * A_orb 0 l ≤
          ∑ i : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, 1 * M_Γ * 1 * |A_orb 0 l| := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ =>
          Finset.sum_le_sum fun l _ => ?_
        refine (le_abs_self _).trans ?_
        rw [abs_mul, abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (mul_le_mul (hV_abs_le1 0 i) (hΓ_bdd (γ_orb 0) (hγ_K 0) i k l)
            (abs_nonneg _) zero_le_one) (hV_abs_le1 0 k) (abs_nonneg _) (by positivity))
          (abs_nonneg _)
      simp only [Fin.sum_univ_three] at h1 ⊢; linarith
    have ht3 :
        2 * ∑ i : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
          V_orb 0 i * christoffel3 h (γ_orb 0) i k l * A_orb 0 k * V_orb 0 l ≤
        18 * M_Γ * ∑ k : Fin 3, |A_orb 0 k| := by
      have h1 :
          ∑ i : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
            V_orb 0 i * christoffel3 h (γ_orb 0) i k l * A_orb 0 k * V_orb 0 l ≤
          ∑ i : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, 1 * M_Γ * |A_orb 0 k| * 1 := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ =>
          Finset.sum_le_sum fun l _ => ?_
        refine (le_abs_self _).trans ?_
        rw [abs_mul, abs_mul, abs_mul]
        exact mul_le_mul
          (mul_le_mul (mul_le_mul (hV_abs_le1 0 i) (hΓ_bdd (γ_orb 0) (hγ_K 0) i k l)
            (abs_nonneg _) zero_le_one) le_rfl (abs_nonneg _) (by positivity))
          (hV_abs_le1 0 l) (abs_nonneg _) (mul_nonneg (by positivity) (abs_nonneg _))
      simp only [Fin.sum_univ_three] at h1 ⊢; linarith
    have ht4 :
        -(2 * ∑ i : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
          V_orb 0 i * christoffel3 h (γ_orb 0) i k l * Γ_V0 k * V_orb 0 l) ≤
        486 * M_Γ ^ 2 := by
      have h1 :
          |∑ i : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
            V_orb 0 i * christoffel3 h (γ_orb 0) i k l * Γ_V0 k * V_orb 0 l| ≤
          ∑ i : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, 1 * M_Γ * (9 * M_Γ) * 1 := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
        rw [abs_mul, abs_mul, abs_mul]
        exact mul_le_mul
          (mul_le_mul (mul_le_mul (hV_abs_le1 0 i) (hΓ_bdd (γ_orb 0) (hγ_K 0) i k l)
            (abs_nonneg _) zero_le_one) (hΓ_V0_bdd k) (abs_nonneg _) (by positivity))
          (hV_abs_le1 0 l) (abs_nonneg _) (by positivity)
      have h2 := neg_le_abs (∑ i : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
        V_orb 0 i * christoffel3 h (γ_orb 0) i k l * Γ_V0 k * V_orb 0 l)
      simp only [Fin.sum_univ_three] at h1 h2 ⊢; nlinarith
    have ht5 :
        ∑ i : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, ∑ r : Fin 3,
          V_orb 0 i * pderiv3 r (fun y => christoffel3 h y i k l) (γ_orb 0) *
            V_orb 0 r * V_orb 0 k * V_orb 0 l ≤
        81 * M_dΓ := by
      have h1 :
          ∑ i : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, ∑ r : Fin 3,
            V_orb 0 i * pderiv3 r (fun y => christoffel3 h y i k l) (γ_orb 0) *
              V_orb 0 r * V_orb 0 k * V_orb 0 l ≤
          ∑ i : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, ∑ r : Fin 3, 1 * M_dΓ * 1 * 1 * 1 := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ =>
          Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun r _ => ?_
        refine (le_abs_self _).trans ?_
        rw [abs_mul, abs_mul, abs_mul, abs_mul]
        exact mul_le_mul
          (mul_le_mul
            (mul_le_mul
              (mul_le_mul (hV_abs_le1 0 i) (hdΓ_bdd (γ_orb 0) (hγ_K 0) r i k l)
                (abs_nonneg _) zero_le_one)
              (hV_abs_le1 0 r) (abs_nonneg _) (by positivity))
            (hV_abs_le1 0 k) (abs_nonneg _) (by positivity))
          (hV_abs_le1 0 l) (abs_nonneg _) (by positivity)
      simp only [Fin.sum_univ_three] at h1 ⊢; linarith
    have hcomb :
        euclidSqFin 3 (A_orb 0) + ν_orb ^ 2 ≤
          45 * M_Γ * (∑ j : Fin 3, |A_orb 0 j|) + 486 * M_Γ ^ 2 + 81 * M_dΓ := by
      linarith [hhalf, ht1, ht2, ht3, ht4, ht5]
    have hyoung : ∀ j : Fin 3,
        45 * M_Γ * |A_orb 0 j| ≤ (1 / 2 : ℝ) * (A_orb 0 j) ^ 2 + 1012.5 * M_Γ ^ 2 := by
      intro j
      have hsq : 0 ≤ (|A_orb 0 j| - 45 * M_Γ) ^ 2 := sq_nonneg _
      have habs2 : |A_orb 0 j| ^ 2 = (A_orb 0 j) ^ 2 := sq_abs _
      nlinarith
    have hy_sum :
        45 * M_Γ * (∑ j : Fin 3, |A_orb 0 j|) ≤
          (1 / 2 : ℝ) * euclidSqFin 3 (A_orb 0) + 3037.5 * M_Γ ^ 2 := by
      have hy0 := hyoung 0
      have hy1 := hyoung 1
      have hy2 := hyoung 2
      unfold euclidSqFin
      simp only [Fin.sum_univ_three]
      linarith
    dsimp only [C_init]
    linarith [hcomb, hy_sum, sq_nonneg M_Γ]
  -- Uniform Gronwall bound on `euclidSqFin 3 (A_orb t)` over `[-N, N]`
  have hA_box : ∀ (N : ℕ), ∀ t ∈ Icc (-(N : ℝ)) (N : ℝ),
      euclidSqFin 3 (A_orb t) ≤ Real.exp (C_gron * (N : ℝ)) * (2 * C_init + 1) := by
    let E_A : ℝ → ℝ := fun t => (∑ i : Fin 3, A_orb t i * A_orb t i) + 1
    let dE_A : ℝ → ℝ := fun t =>
      2 * ∑ i : Fin 3, A_orb t i *
        (ν_orb ^ 2 * V_orb t i -
          ∑ k : Fin 3, ∑ l : Fin 3, christoffel3 h (γ_orb t) i k l * V_orb t k * A_orb t l)
    have hE_eq : ∀ t : ℝ, E_A t = euclidSqFin 3 (A_orb t) + 1 := by
      intro t; dsimp [E_A]; unfold euclidSqFin; simp [sq]
    have hE_pos : ∀ t : ℝ, 0 < E_A t := by
      intro t; rw [hE_eq]; linarith [euclidSqFin_nonneg 3 (A_orb t)]
    have hE0_le : E_A 0 ≤ 2 * C_init + 1 := by
      rw [hE_eq]; linarith [hinit_bound, sq_nonneg ν_orb]
    have hE_hd : ∀ t : ℝ, HasDerivAt E_A (dE_A t) t := by
      intro t
      dsimp only [E_A]
      refine ((HasDerivAt.fun_sum fun i _ =>
        (hA_hd t i).fun_mul (hA_hd t i)).add_const 1).congr_deriv ?_
      dsimp [dE_A]; simp only [Fin.sum_univ_three]; ring
    have hdE_abs : ∀ t : ℝ, |dE_A t| ≤ C_gron * E_A t := by
      intro t
      have hν_le : ν_orb ^ 2 ≤ C_init := by
        linarith [hinit_bound, euclidSqFin_nonneg 3 (A_orb 0)]
      have h1 : |∑ i : Fin 3, A_orb t i * (ν_orb ^ 2 * V_orb t i)| ≤
          C_init * ∑ i : Fin 3, |A_orb t i| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hs : (∑ i : Fin 3, |A_orb t i * (ν_orb ^ 2 * V_orb t i)|) ≤
            ∑ i : Fin 3, |A_orb t i| * (C_init * 1) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ν_orb)]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul hν_le (hV_abs_le1 t i) (abs_nonneg _) (le_of_lt hC_init_pos))
            (abs_nonneg _)
        have hconst : (∑ i : Fin 3, |A_orb t i| * (C_init * 1)) =
            C_init * ∑ i : Fin 3, |A_orb t i| := by
          simp only [Fin.sum_univ_three]; ring
        exact hs.trans (le_of_eq hconst)
      have h2 : |∑ i : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
            A_orb t i * (christoffel3 h (γ_orb t) i k l * V_orb t k * A_orb t l)| ≤
          3 * M_Γ * (∑ i : Fin 3, |A_orb t i|) ^ 2 := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hs :
            (∑ i : Fin 3, |∑ k : Fin 3, ∑ l : Fin 3,
              A_orb t i * (christoffel3 h (γ_orb t) i k l * V_orb t k * A_orb t l)|) ≤
            ∑ i : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
              |A_orb t i| * (M_Γ * 1 * |A_orb t l|) := by
          refine Finset.sum_le_sum fun i _ =>
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ =>
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_))
          rw [abs_mul, abs_mul, abs_mul]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right
              (mul_le_mul (hΓ_bdd (γ_orb t) (hγ_K t) i k l) (hV_abs_le1 t k)
                (abs_nonneg _) hM_Γ_nn)
              (abs_nonneg _))
            (abs_nonneg _)
        simp only [Fin.sum_univ_three] at hs ⊢
        linarith
      have hsplit :
          dE_A t =
            2 * (∑ i : Fin 3, A_orb t i * (ν_orb ^ 2 * V_orb t i)) -
            2 * (∑ i : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
              A_orb t i * (christoffel3 h (γ_orb t) i k l * V_orb t k * A_orb t l)) := by
        dsimp [dE_A]; simp only [Fin.sum_univ_three]; ring
      have habs_sub : |dE_A t| ≤
          2 * |∑ i : Fin 3, A_orb t i * (ν_orb ^ 2 * V_orb t i)| +
          2 * |∑ i : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
            A_orb t i * (christoffel3 h (γ_orb t) i k l * V_orb t k * A_orb t l)| := by
        rw [hsplit]
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2)]
      have hsum_abs_le : (∑ i : Fin 3, |A_orb t i|) ≤ (3 + euclidSqFin 3 (A_orb t)) / 2 := by
        unfold euclidSqFin; simp only [Fin.sum_univ_three]
        have h0 : 0 ≤ (|A_orb t 0| - 1) ^ 2 := sq_nonneg _
        have h1' : 0 ≤ (|A_orb t 1| - 1) ^ 2 := sq_nonneg _
        have h2' : 0 ≤ (|A_orb t 2| - 1) ^ 2 := sq_nonneg _
        nlinarith [sq_abs (A_orb t 0), sq_abs (A_orb t 1), sq_abs (A_orb t 2)]
      have hsum_sq_le : (∑ i : Fin 3, |A_orb t i|) ^ 2 ≤ 3 * euclidSqFin 3 (A_orb t) := by
        unfold euclidSqFin; simp only [Fin.sum_univ_three]
        have h01 : 0 ≤ (|A_orb t 0| - |A_orb t 1|) ^ 2 := sq_nonneg _
        have h02 : 0 ≤ (|A_orb t 0| - |A_orb t 2|) ^ 2 := sq_nonneg _
        have h12 : 0 ≤ (|A_orb t 1| - |A_orb t 2|) ^ 2 := sq_nonneg _
        nlinarith [sq_abs (A_orb t 0), sq_abs (A_orb t 1), sq_abs (A_orb t 2)]
      rw [hE_eq]; dsimp only [C_gron]
      nlinarith [habs_sub, h1, h2, hsum_abs_le, hsum_sq_le, hC_init_pos, hM_Γ_nn,
        euclidSqFin_nonneg 3 (A_orb t)]
    intro N t ht
    have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    rcases le_or_gt 0 t with ht_nn | ht_neg
    · let g_pos : ℝ → ℝ := fun u => Real.exp (-C_gron * u) * E_A u
      have hg_hd : ∀ u : ℝ,
          HasDerivAt g_pos
            (Real.exp (-C_gron * u) * (-C_gron * E_A u + dE_A u)) u := by
        intro u
        have hexp_hd : HasDerivAt (fun r => Real.exp (-C_gron * r))
            (-C_gron * Real.exp (-C_gron * u)) u := by
          have h1 := ((hasDerivAt_id u).const_mul (-C_gron)).exp
          exact h1.congr_deriv (by dsimp only [id]; ring)
        exact (hexp_hd.fun_mul (hE_hd u)).congr_deriv (by ring)
      have hg_anti : AntitoneOn g_pos (Icc 0 (N : ℝ)) :=
        antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 (N : ℝ))
          (fun u _ => (hg_hd u).continuousAt.continuousWithinAt)
          (fun u _ => (hg_hd u).hasDerivWithinAt)
          (fun u _ => mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _))
            (by linarith [(abs_le.mp (hdE_abs u)).2]))
      have hle0 : g_pos t ≤ g_pos 0 :=
        hg_anti ⟨le_rfl, hN_nn⟩ ⟨ht_nn, ht.2⟩ ht_nn
      dsimp [g_pos] at hle0
      rw [mul_zero, Real.exp_zero, one_mul] at hle0
      have hmul := mul_le_mul_of_nonneg_left hle0 (le_of_lt (Real.exp_pos (C_gron * t)))
      have hexp_cancel : Real.exp (C_gron * t) * (Real.exp (-C_gron * t) * E_A t) = E_A t := by
        rw [← mul_assoc, ← Real.exp_add]
        have : C_gron * t + -C_gron * t = 0 := by ring
        rw [this, Real.exp_zero, one_mul]
      rw [hexp_cancel] at hmul
      have hexp_mono : Real.exp (C_gron * t) ≤ Real.exp (C_gron * (N : ℝ)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (le_of_lt hC_gron_pos))
      have hE_le : E_A t ≤ Real.exp (C_gron * (N : ℝ)) * (2 * C_init + 1) :=
        hmul.trans (mul_le_mul hexp_mono hE0_le (le_of_lt (hE_pos 0)) (le_of_lt (Real.exp_pos _)))
      rw [hE_eq] at hE_le; linarith
    · let g_neg : ℝ → ℝ := fun u => Real.exp (-C_gron * u) * E_A (-u)
      have hg_hd : ∀ u : ℝ,
          HasDerivAt g_neg
            (Real.exp (-C_gron * u) * (-C_gron * E_A (-u) - dE_A (-u))) u := by
        intro u
        have hexp_hd : HasDerivAt (fun r => Real.exp (-C_gron * r))
            (-C_gron * Real.exp (-C_gron * u)) u := by
          have h1 := ((hasDerivAt_id u).const_mul (-C_gron)).exp
          exact h1.congr_deriv (by dsimp only [id]; ring)
        have hE_neg : HasDerivAt (fun r => E_A (-r)) (-dE_A (-u)) u := by
          have hc := (hE_hd (-u)).comp u (hasDerivAt_neg u)
          exact hc.congr_deriv (by ring)
        exact (hexp_hd.fun_mul hE_neg).congr_deriv (by ring)
      have hg_anti : AntitoneOn g_neg (Icc 0 (N : ℝ)) :=
        antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 (N : ℝ))
          (fun u _ => (hg_hd u).continuousAt.continuousWithinAt)
          (fun u _ => (hg_hd u).hasDerivWithinAt)
          (fun u _ => mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _))
            (by linarith [(abs_le.mp (hdE_abs (-u))).1]))
      have hu_Icc : -t ∈ Icc 0 (N : ℝ) := ⟨by linarith, by linarith [ht.1]⟩
      have hle0 : g_neg (-t) ≤ g_neg 0 :=
        hg_anti ⟨le_rfl, hN_nn⟩ hu_Icc (by linarith)
      dsimp [g_neg] at hle0
      rw [neg_neg, mul_zero, neg_zero, Real.exp_zero, one_mul] at hle0
      have hmul := mul_le_mul_of_nonneg_left hle0 (le_of_lt (Real.exp_pos (C_gron * (-t))))
      have hexp_cancel :
          Real.exp (C_gron * (-t)) * (Real.exp (-C_gron * (-t)) * E_A t) = E_A t := by
        rw [← mul_assoc, ← Real.exp_add]
        have : C_gron * (-t) + -C_gron * (-t) = 0 := by ring
        rw [this, Real.exp_zero, one_mul]
      rw [hexp_cancel] at hmul
      have hexp_mono : Real.exp (C_gron * (-t)) ≤ Real.exp (C_gron * (N : ℝ)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu_Icc.2 (le_of_lt hC_gron_pos))
      have hE_le : E_A t ≤ Real.exp (C_gron * (N : ℝ)) * (2 * C_init + 1) :=
        hmul.trans (mul_le_mul hexp_mono hE0_le (le_of_lt (hE_pos 0)) (le_of_lt (Real.exp_pos _)))
      rw [hE_eq] at hE_le; linarith
  exact ⟨m_orb, ν_orb, γ_orb, V_orb, A_orb, hm_orb_pos, hν_nn, hm_orb_ge_p, hν_sq,
    hinit_bound, hV0_sq, fun t => ⟨hγ_K t, hV_sq_le1 t⟩, hquads, hpack_ode, hA_box⟩

set_option maxHeartbeats 1200000 in
/-- **Radu Proposition 3.4** (`arXiv:2609.23872v3`, eq. `(3.25)`):
for every compact subset `K ⊆ S.openErgoregion3`, there exists a constant `C_K ≥ 1`, independent
of the admissible periodic Killing extension `(W, Z, Φ)`, such that at every point `p ∈ W` whose
complete `Z`-orbit projects into `K`, the unit `h`-timelike vector field `V_unit = (ρ)⁻¹ • Z₃`
satisfies uniform Euclidean and `h`-covariant `C¹` bounds while the logarithmic derivative
components `∂_j ρ / ρ = (d log ρ)_j` satisfy a uniform `C⁰` bound `≤ C_K`. -/
theorem admissible_ext_complete_orbit_C1_bound
    (S : RotatingDegenerateVacuumExterior4)
    (P : DegenerateCollarConvexityPackage4 S)
    {K : Set Vec3} (hK : IsCompact K) (hK_erg : K ⊆ S.openErgoregion3) :
    ∃ C_K : ℝ, 1 ≤ C_K ∧
      ∀ {W : Set Vec3} {Z : VecField4} {Φ : ℝ → Vec4 → Vec4},
        IsAdmissibleErgoregionKillingExt4 S P W Z Φ →
        ∀ p ∈ W,
          (∀ θ : ℝ, spatialProj4 (Φ θ (spacetimePoint4 0 p)) ∈ K) →
          let h := quotientMetric3 S
          let Z₃ : VecField3 := fun q => spatialProj4 (Z (spacetimePoint4 0 q))
          let ρ : Vec3 → ℝ := fun q =>
            Real.sqrt (orbitAreaInvariant4 stationaryVec4 Z S.g (spacetimePoint4 0 q))
          let V_unit : VecField3 := fun q => (ρ q)⁻¹ • Z₃ q
          euclidSqFin 3 (V_unit p) ≤ C_K ^ 2 ∧
          (∀ i j : Fin 3, |pderiv3 j (fun y => V_unit y i) p| ≤ C_K) ∧
          (∀ i j : Fin 3, |covDerivAlongVec3 h (basisVec3 j) V_unit p i| ≤ C_K) ∧
          (∀ j : Fin 3, |pderiv3 j ρ p / ρ p| ≤ C_K) := by
  by_cases hK_ne : K.Nonempty
  swap
  · refine ⟨1, le_rfl, ?_⟩
    intro W Z Φ _ p _ horb
    exact False.elim (hK_ne ⟨_, horb 0⟩)
  let h := quotientMetric3 S
  -- Uniform `(W, Z, Φ)`-independent bounds on `h`, `Γ(h)`, and `∂Γ(h)` over compact `K`
  have hh_sum_cont : ContinuousOn (fun q => ∑ i : Fin 3, ∑ j : Fin 3, |h q i j|) K :=
    continuousOn_finsetSum univ fun i _ => continuousOn_finsetSum univ fun j _ =>
      continuous_abs.comp_continuousOn
        (((contDiffOn_quotientMetric3 S i j).continuousOn).mono fun q hq =>
          S.Q_sub_Ω₃ (hK_erg hq).1)
  obtain ⟨q_h, hqh_K, hqh_max⟩ := hK.exists_isMaxOn hK_ne hh_sum_cont
  let M_h : ℝ := ∑ i : Fin 3, ∑ j : Fin 3, |h q_h i j|
  have hM_h_nn : 0 ≤ M_h := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hh_bdd : ∀ q ∈ K, ∀ i j : Fin 3, |h q i j| ≤ M_h := by
    intro q hq i j
    have h1 : |h q i j| ≤ ∑ a : Fin 3, |h q a j| :=
      Finset.single_le_sum (f := fun a : Fin 3 => |h q a j|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    have h2 : (∑ a : Fin 3, |h q a j|) ≤ ∑ a : Fin 3, ∑ b : Fin 3, |h q a b| := by
      rw [Finset.sum_comm (s := univ) (t := univ)]
      exact Finset.single_le_sum (f := fun b : Fin 3 => ∑ a : Fin 3, |h q a b|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    exact (h1.trans h2).trans (hqh_max hq)
  have hΓ_sum_cont :
      ContinuousOn (fun q => ∑ i : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, |christoffel3 h q i k l|) K :=
    continuousOn_finsetSum univ fun i _ =>
      continuousOn_finsetSum univ fun k _ =>
        continuousOn_finsetSum univ fun l _ =>
          continuous_abs.comp_continuousOn
            (((contDiffOn_christoffel3_quotientMetric3 S i k l).continuousOn).mono hK_erg)
  obtain ⟨q_Γ, _, hqΓ_max⟩ := hK.exists_isMaxOn hK_ne hΓ_sum_cont
  let M_Γ : ℝ := ∑ i : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, |christoffel3 h q_Γ i k l|
  have hM_Γ_nn : 0 ≤ M_Γ :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hΓ_bdd : ∀ q ∈ K, ∀ i k l : Fin 3, |christoffel3 h q i k l| ≤ M_Γ := by
    intro q hq i k l
    have h1 : |christoffel3 h q i k l| ≤ ∑ c : Fin 3, |christoffel3 h q i k c| :=
      Finset.single_le_sum (f := fun c : Fin 3 => |christoffel3 h q i k c|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ l)
    have h2 : (∑ c : Fin 3, |christoffel3 h q i k c|) ≤
        ∑ b : Fin 3, ∑ c : Fin 3, |christoffel3 h q i b c| :=
      Finset.single_le_sum (f := fun b : Fin 3 => ∑ c : Fin 3, |christoffel3 h q i b c|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ k)
    have h3 : (∑ b : Fin 3, ∑ c : Fin 3, |christoffel3 h q i b c|) ≤
        ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, |christoffel3 h q a b c| :=
      Finset.single_le_sum
        (f := fun a : Fin 3 => ∑ b : Fin 3, ∑ c : Fin 3, |christoffel3 h q a b c|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (Finset.mem_univ i)
    exact ((h1.trans h2).trans h3).trans (hqΓ_max hq)
  have hdΓ_sum_cont :
      ContinuousOn (fun q =>
        ∑ r : Fin 3, ∑ i : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
          |pderiv3 r (fun y => christoffel3 h y i k l) q|) K :=
    continuousOn_finsetSum univ fun r _ =>
      continuousOn_finsetSum univ fun i _ =>
        continuousOn_finsetSum univ fun k _ =>
          continuousOn_finsetSum univ fun l _ =>
            continuous_abs.comp_continuousOn
              (((contDiffOn_pderiv3_top r S.isOpen_openErgoregion3
                (contDiffOn_christoffel3_quotientMetric3 S i k l)).continuousOn).mono hK_erg)
  obtain ⟨q_dΓ, _, hqdΓ_max⟩ := hK.exists_isMaxOn hK_ne hdΓ_sum_cont
  let M_dΓ : ℝ :=
    ∑ r : Fin 3, ∑ i : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
      |pderiv3 r (fun y => christoffel3 h y i k l) q_dΓ|
  have hM_dΓ_nn : 0 ≤ M_dΓ :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hdΓ_bdd : ∀ q ∈ K, ∀ r i k l : Fin 3,
      |pderiv3 r (fun y => christoffel3 h y i k l) q| ≤ M_dΓ := by
    intro q hq r i k l
    have h1 : |pderiv3 r (fun y => christoffel3 h y i k l) q| ≤
        ∑ d : Fin 3, |pderiv3 r (fun y => christoffel3 h y i k d) q| :=
      Finset.single_le_sum (f := fun d : Fin 3 => |pderiv3 r (fun y => christoffel3 h y i k d) q|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ l)
    have h2 : (∑ d : Fin 3, |pderiv3 r (fun y => christoffel3 h y i k d) q|) ≤
        ∑ c : Fin 3, ∑ d : Fin 3, |pderiv3 r (fun y => christoffel3 h y i c d) q| :=
      Finset.single_le_sum
        (f := fun c : Fin 3 => ∑ d : Fin 3, |pderiv3 r (fun y => christoffel3 h y i c d) q|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ k)
    have h3 : (∑ c : Fin 3, ∑ d : Fin 3, |pderiv3 r (fun y => christoffel3 h y i c d) q|) ≤
        ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3, |pderiv3 r (fun y => christoffel3 h y b c d) q| :=
      Finset.single_le_sum
        (f := fun b : Fin 3 => ∑ c : Fin 3, ∑ d : Fin 3,
          |pderiv3 r (fun y => christoffel3 h y b c d) q|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (Finset.mem_univ i)
    have h4 : (∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
          |pderiv3 r (fun y => christoffel3 h y b c d) q|) ≤
        ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
          |pderiv3 a (fun y => christoffel3 h y b c d) q| :=
      Finset.single_le_sum
        (f := fun a : Fin 3 => ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
          |pderiv3 a (fun y => christoffel3 h y b c d) q|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (Finset.mem_univ r)
    exact (((h1.trans h2).trans h3).trans h4).trans (hqdΓ_max hq)
  let C_init : ℝ := 3524 * M_Γ ^ 2 + 81 * M_dΓ + 1
  let C_gron : ℝ := 3 * C_init + 18 * M_Γ + 1
  have hC_init_pos : 0 < C_init := by dsimp [C_init]; positivity
  -- Step 1: Uniform bound `m_orb ≤ C_ratio * ρ p` across all complete orbits in `K`
  obtain ⟨L_K, hL_K_pos, hL_K⟩ := quotientNullPregeodesic3_length_bound_of_compact S hK hK_erg
  have hex_ratio :
      ∃ C_ratio : ℝ, 1 ≤ C_ratio ∧
        ∀ {W : Set Vec3} {Z : VecField4} {Φ : ℝ → Vec4 → Vec4},
          IsAdmissibleErgoregionKillingExt4 S P W Z Φ →
          ∀ p ∈ W,
            (∀ θ : ℝ, spatialProj4 (Φ θ (spacetimePoint4 0 p)) ∈ K) →
            Real.sqrt (euclidSqFin 3 (spatialProj4 (Z (spacetimePoint4 0 p)))) ≤
              C_ratio *
                Real.sqrt (orbitAreaInvariant4 stationaryVec4 Z S.g (spacetimePoint4 0 p)) ∧
            quadForm3 (h p)
              (gradVec3 h
                (fun q => Real.sqrt
                  (orbitAreaInvariant4 stationaryVec4 Z S.g (spacetimePoint4 0 q))) p) ≤
              C_init * C_ratio ^ 2 *
                (Real.sqrt
                  (orbitAreaInvariant4 stationaryVec4 Z S.g (spacetimePoint4 0 p))) ^ 2 := by
    by_contra hnot
    push Not at hnot
    -- Extract a sequence of complete orbits with `ρ_j / m_j < 1 / (j + 1)`
    have hseq : ∀ j : ℕ,
        ∃ (W : Set Vec3) (Z : VecField4) (Φ : ℝ → Vec4 → Vec4)
          (hadm : IsAdmissibleErgoregionKillingExt4 S P W Z Φ) (p : Vec3),
          p ∈ W ∧
          (∀ θ : ℝ, spatialProj4 (Φ θ (spacetimePoint4 0 p)) ∈ K) ∧
          ∃ (m_orb ν_orb : ℝ) (γ_orb V_orb A_orb : ℝ → Vec3),
            0 < m_orb ∧
            0 ≤ ν_orb ∧
            ((j : ℝ) + 1) *
              Real.sqrt (orbitAreaInvariant4 stationaryVec4 Z S.g (spacetimePoint4 0 p)) <
              m_orb ∧
            (1 / 2 : ℝ) * euclidSqFin 3 (A_orb 0) + ν_orb ^ 2 ≤ C_init ∧
            euclidSqFin 3 (V_orb 0) = 1 ∧
            (∀ t : ℝ, γ_orb t ∈ K ∧ euclidSqFin 3 (V_orb t) ≤ 1) ∧
            (∀ t : ℝ,
              quadForm3 (h (γ_orb t)) (V_orb t) =
                -(Real.sqrt (orbitAreaInvariant4 stationaryVec4 Z S.g (spacetimePoint4 0 p)) /
                  m_orb) ^ 2 ∧
              bilinForm3 (h (γ_orb t)) (V_orb t) (A_orb t) = 0 ∧
              quadForm3 (h (γ_orb t)) (A_orb t) =
                (Real.sqrt (orbitAreaInvariant4 stationaryVec4 Z S.g (spacetimePoint4 0 p)) /
                  m_orb) ^ 2 * ν_orb ^ 2) ∧
            (∀ t : ℝ, ∀ k : Fin 10,
              HasDerivAt (fun r => pack10 (γ_orb r) (V_orb r) (A_orb r) ν_orb k)
                (orbitFlowVec10 h (pack10 (γ_orb t) (V_orb t) (A_orb t) ν_orb) k) t) ∧
            (∀ (N : ℕ), ∀ t ∈ Icc (-(N : ℝ)) (N : ℝ),
              euclidSqFin 3 (A_orb t) ≤ Real.exp (C_gron * (N : ℝ)) * (2 * C_init + 1)) := by
      intro j
      let C_j : ℝ := (j : ℝ) + 1
      have hCj_ge1 : 1 ≤ C_j := by dsimp [C_j]; linarith [Nat.cast_nonneg (α := ℝ) j]
      obtain ⟨W, Z, Φ, hadm, p, hpW, horb, hfail⟩ := hnot C_j hCj_ge1
      obtain ⟨m_orb, ν_orb, γ_orb, V_orb, A_orb, hm_pos, hν_nn, hm_ge_Z, hν_sq,
        hinit, hV0, hKV, hquads, hode, hA_box⟩ :=
        admissible_ext_rescaled_orbit_data S P hK hK_erg hM_Γ_nn hM_dΓ_nn hΓ_bdd hdΓ_bdd
          hadm hpW horb
      have hm_gt :
          C_j * Real.sqrt (orbitAreaInvariant4 stationaryVec4 Z S.g (spacetimePoint4 0 p)) <
            m_orb := by
        by_contra hle; push Not at hle
        have h1 : Real.sqrt (euclidSqFin 3 (spatialProj4 (Z (spacetimePoint4 0 p)))) ≤
            C_j * Real.sqrt (orbitAreaInvariant4 stationaryVec4 Z S.g (spacetimePoint4 0 p)) :=
          hm_ge_Z.trans hle
        have hν_le : ν_orb ^ 2 ≤ C_init := by
          linarith [hinit, euclidSqFin_nonneg 3 (A_orb 0)]
        have hq_eq :
            quadForm3 (h p)
              (gradVec3 h
                (fun q => Real.sqrt
                  (orbitAreaInvariant4 stationaryVec4 Z S.g (spacetimePoint4 0 q))) p) =
              ν_orb ^ 2 * m_orb ^ 2 := by
          dsimp only [h]
          rw [hν_sq]; field_simp [ne_of_gt hm_pos]
        have hm_sq_le :
            m_orb ^ 2 ≤
              C_j ^ 2 *
                (Real.sqrt
                  (orbitAreaInvariant4 stationaryVec4 Z S.g (spacetimePoint4 0 p))) ^ 2 := by
          have := mul_self_le_mul_self (le_of_lt hm_pos) hle
          nlinarith
        have h2 :
            quadForm3 (h p)
              (gradVec3 h
                (fun q => Real.sqrt
                  (orbitAreaInvariant4 stationaryVec4 Z S.g (spacetimePoint4 0 q))) p) ≤
              C_init * C_j ^ 2 *
                (Real.sqrt
                  (orbitAreaInvariant4 stationaryVec4 Z S.g (spacetimePoint4 0 p))) ^ 2 := by
          rw [hq_eq]
          have := mul_le_mul hν_le hm_sq_le (sq_nonneg m_orb) (le_of_lt hC_init_pos)
          linarith
        exact not_le_of_gt (hfail h1) h2
      exact ⟨W, Z, Φ, hadm, p, hpW, horb, m_orb, ν_orb, γ_orb, V_orb, A_orb,
        hm_pos, hν_nn, hm_gt, hinit, hV0, hKV, hquads, hode, hA_box⟩
    choose W_j Z_j Φ_j hadm_j p_j hpW_j horb_j m_j ν_j γ_j V_j A_j
      hm_j_pos hν_j_nn hm_j_gt hinit_j hV0_j hKV_j hquads_j hode_j hA_box_j using hseq
    let r_j : ℕ → ℝ := fun j =>
      Real.sqrt (orbitAreaInvariant4 stationaryVec4 (Z_j j) S.g (spacetimePoint4 0 (p_j j))) /
        m_j j
    have hr_j_nn : ∀ j : ℕ, 0 ≤ r_j j :=
      fun j => div_nonneg (Real.sqrt_nonneg _) (le_of_lt (hm_j_pos j))
    have hr_j_lt : ∀ j : ℕ, r_j j < 1 / ((j : ℝ) + 1) := by
      intro j
      have hj_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      dsimp [r_j]
      rw [div_lt_iff₀ (hm_j_pos j), one_div_mul_eq_div, lt_div_iff₀ hj_pos, mul_comm]
      exact hm_j_gt j
    have hr_j_tend : Tendsto r_j atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        tendsto_one_div_add_atTop_nhds_zero_nat
        hr_j_nn (fun j => le_of_lt (hr_j_lt j))
    -- Compact 10D boxes `K_box N ⊆ U10` trapping `z_seq j` on `[-N, N]`
    let U10 : Set (Fin 10 → ℝ) := {z | unpackQ10 z ∈ S.openErgoregion3}
    have hU10_open : IsOpen U10 :=
      S.isOpen_openErgoregion3.preimage contDiff_unpackQ10.continuous
    let R_A : ℕ → ℝ := fun N => Real.sqrt (Real.exp (C_gron * (N : ℝ)) * (2 * C_init + 1))
    let R_ν : ℝ := Real.sqrt C_init
    let K_box : ℕ → Set (Fin 10 → ℝ) := fun N =>
      (fun w : Vec3 × Vec3 × Vec3 × ℝ => pack10 w.1 w.2.1 w.2.2.1 w.2.2.2) ''
        (K ×ˢ (closedBall (0 : Vec3) 1 ×ˢ (closedBall (0 : Vec3) (R_A N) ×ˢ Icc 0 R_ν)))
    have hK_box : ∀ N : ℕ, IsCompact (K_box N) ∧ K_box N ⊆ U10 := by
      intro N
      refine ⟨(hK.prod ((isCompact_closedBall 0 1).prod
        ((isCompact_closedBall 0 (R_A N)).prod isCompact_Icc))).image contDiff_pack10.continuous,
        ?_⟩
      rintro _ ⟨⟨q, v, a, ν⟩, ⟨hqK, _⟩, rfl⟩
      show unpackQ10 (pack10 q v a ν) ∈ S.openErgoregion3
      rw [unpackQ10_pack10]; exact hK_erg hqK
    let z_seq : ℕ → ℝ → (Fin 10 → ℝ) := fun j t => pack10 (γ_j j t) (V_j j t) (A_j j t) (ν_j j)
    have hz_in_box : ∀ (N j : ℕ), ∀ t ∈ Icc (-(N : ℝ)) (N : ℝ), z_seq j t ∈ K_box N := by
      intro N j t ht
      refine ⟨(γ_j j t, V_j j t, A_j j t, ν_j j), ⟨(hKV_j j t).1, ?_, ?_, ?_⟩, rfl⟩
      · rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
        intro i; rw [Real.norm_eq_abs]
        have hi : (V_j j t i) ^ 2 ≤ 1 ^ 2 := by
          have h1 : (V_j j t i) ^ 2 ≤ euclidSqFin 3 (V_j j t) :=
            Finset.single_le_sum (f := fun k : Fin 3 => (V_j j t k) ^ 2)
              (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
          nlinarith [h1, (hKV_j j t).2]
        simpa [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hi
      · have hRA_nn : 0 ≤ R_A N := Real.sqrt_nonneg _
        rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hRA_nn]
        intro i; rw [Real.norm_eq_abs]
        have hi : (A_j j t i) ^ 2 ≤ euclidSqFin 3 (A_j j t) :=
          Finset.single_le_sum (f := fun k : Fin 3 => (A_j j t k) ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
        have habs := Real.sqrt_le_sqrt (hi.trans (hA_box_j j N t ht))
        rwa [Real.sqrt_sq_eq_abs] at habs
      · refine ⟨hν_j_nn j, ?_⟩
        have hν_sq_le : (ν_j j) ^ 2 ≤ C_init := by
          linarith [hinit_j j, euclidSqFin_nonneg 3 (A_j j 0)]
        have habs := Real.sqrt_le_sqrt hν_sq_le
        rwa [Real.sqrt_sq (hν_j_nn j)] at habs
    obtain ⟨φ_sub, z_lim, hφ_mono, _, hz_lim_cd, hz_lim_U10, hz_lim_ode, hz_lim_tend⟩ :=
      exists_global_ode_limit_of_compact_boxes_fin (L_seq := fun j => (j : ℝ) + 1)
        (z_seq := z_seq) hU10_open (contDiffOn_orbitFlowVec10 S)
        (hK_box 0).1 (hK_box 0).2 hK_box (fun _ => le_rfl)
        (fun j => hz_in_box 0 j 0 (by simp))
        (fun j t _ => ⟨by
          show unpackQ10 (z_seq j t) ∈ S.openErgoregion3
          dsimp [z_seq]; rw [unpackQ10_pack10]; exact hK_erg (hKV_j j t).1,
          fun k => hode_j j t k⟩)
        (fun N j _ t ht => hz_in_box N j t ht)
    let γ_raw : ℝ → Vec3 := fun t => unpackQ10 (z_lim t)
    let V_raw : ℝ → Vec3 := fun t => unpackV10 (z_lim t)
    let A_raw : ℝ → Vec3 := fun t => unpackA10 (z_lim t)
    let ν_fn : ℝ → ℝ := fun t => unpackNu10 (z_lim t)
    have hγ_raw_cd : ContDiff ℝ (⊤ : ℕ∞) γ_raw := contDiff_unpackQ10.comp hz_lim_cd
    have hV_raw_cd : ContDiff ℝ (⊤ : ℕ∞) V_raw := contDiff_unpackV10.comp hz_lim_cd
    have hA_raw_cd : ContDiff ℝ (⊤ : ℕ∞) A_raw := contDiff_unpackA10.comp hz_lim_cd
    have hpack_lim : ∀ t : ℝ, pack10 (γ_raw t) (V_raw t) (A_raw t) (ν_fn t) = z_lim t := by
      intro t
      ext k; unfold pack10 γ_raw V_raw A_raw ν_fn unpackQ10 unpackV10 unpackA10 unpackNu10
      dsimp only
      split_ifs with h1 h2 h3
      · rfl
      · congr 1; ext; dsimp; omega
      · congr 1; ext; dsimp; omega
      · congr 1; ext; dsimp; omega
    have hlim_ode_all : ∀ t : ℝ,
        (∀ i : Fin 3, HasDerivAt (fun r => γ_raw r i) (V_raw t i) t) ∧
        (∀ i : Fin 3, HasDerivAt (fun r => V_raw r i)
          (A_raw t i -
            ∑ k : Fin 3, ∑ l : Fin 3,
              christoffel3 h (γ_raw t) i k l * V_raw t k * V_raw t l) t) ∧
        (∀ i : Fin 3, HasDerivAt (fun r => A_raw r i)
          ((ν_fn t) ^ 2 * V_raw t i -
            ∑ k : Fin 3, ∑ l : Fin 3,
              christoffel3 h (γ_raw t) i k l * V_raw t k * A_raw t l) t) ∧
        HasDerivAt ν_fn 0 t := by
      intro t
      refine (hasDerivAt_pack10_iff (γ := γ_raw) (v := V_raw) (a := A_raw) (ν := ν_fn)
        (dγ := V_raw t)
        (dv := fun i => A_raw t i -
          ∑ k, ∑ l, christoffel3 h (γ_raw t) i k l * V_raw t k * V_raw t l)
        (da := fun i => (ν_fn t) ^ 2 * V_raw t i -
          ∑ k, ∑ l, christoffel3 h (γ_raw t) i k l * V_raw t k * A_raw t l)
        (dν := 0) (s := t)).mp fun k => ?_
      have hk := hz_lim_ode t k
      simpa only [hpack_lim, orbitFlowVec10, γ_raw, V_raw, A_raw, ν_fn] using hk
    let ν : ℝ := ν_fn 0
    have hν_const : ∀ t : ℝ, ν_fn t = ν :=
      fun t => is_const_of_deriv_eq_zero (fun r => (hlim_ode_all r).2.2.2.differentiableAt)
        (fun r => (hlim_ode_all r).2.2.2.deriv) t 0
    have hγ_tend : ∀ t : ℝ, Tendsto (fun m => γ_j (φ_sub m) t) atTop (𝓝 (γ_raw t)) := by
      intro t
      have ht := contDiff_unpackQ10.continuous.continuousAt.tendsto.comp (hz_lim_tend t)
      exact ht.congr fun m => by dsimp [Function.comp_def, z_seq]; rw [unpackQ10_pack10]
    have hV_tend : ∀ t : ℝ, Tendsto (fun m => V_j (φ_sub m) t) atTop (𝓝 (V_raw t)) := by
      intro t
      have ht := contDiff_unpackV10.continuous.continuousAt.tendsto.comp (hz_lim_tend t)
      exact ht.congr fun m => by dsimp [Function.comp_def, z_seq]; rw [unpackV10_pack10]
    have hA_tend : ∀ t : ℝ, Tendsto (fun m => A_j (φ_sub m) t) atTop (𝓝 (A_raw t)) := by
      intro t
      have ht := contDiff_unpackA10.continuous.continuousAt.tendsto.comp (hz_lim_tend t)
      exact ht.congr fun m => by dsimp [Function.comp_def, z_seq]; rw [unpackA10_pack10]
    have hν_tend : Tendsto (fun m => ν_j (φ_sub m)) atTop (𝓝 ν) := by
      have ht := contDiff_unpackNu10.continuous.continuousAt.tendsto.comp (hz_lim_tend 0)
      exact ht.congr fun m => by dsimp [Function.comp_def, z_seq]; rw [unpackNu10_pack10]
    have hν_nn : 0 ≤ ν :=
      ge_of_tendsto hν_tend (Eventually.of_forall fun m => hν_j_nn (φ_sub m))
    have hγ_raw_K : ∀ t : ℝ, γ_raw t ∈ K :=
      fun t => hK.isClosed.mem_of_tendsto (hγ_tend t)
        (Eventually.of_forall fun m => (hKV_j (φ_sub m) t).1)
    have hV_raw_0_sq : euclidSqFin 3 (V_raw 0) = 1 := by
      have hc : Continuous (euclidSqFin 3) := by
        simpa using (contDiff_euclidSqFin_sub 3 0).continuous
      have ht := hc.continuousAt.tendsto.comp (hV_tend 0)
      have hev : (euclidSqFin 3 ∘ fun m => V_j (φ_sub m) 0) = fun _ => (1 : ℝ) := by
        ext m; exact hV0_j (φ_sub m)
      rw [hev] at ht
      exact tendsto_nhds_unique ht tendsto_const_nhds
    have hr_sub_tend : Tendsto (fun m => r_j (φ_sub m)) atTop (𝓝 0) :=
      hr_j_tend.comp hφ_mono.tendsto_atTop
    have hbil_lim : ∀ (t : ℝ) {x_seq y_seq : ℕ → Vec3} {x_l y_l : Vec3},
        Tendsto x_seq atTop (𝓝 x_l) →
        Tendsto y_seq atTop (𝓝 y_l) →
        Tendsto (fun m => bilinForm3 (h (γ_j (φ_sub m) t)) (x_seq m) (y_seq m))
          atTop (𝓝 (bilinForm3 (h (γ_raw t)) x_l y_l)) := by
      intro t x_seq y_seq x_l y_l hx hy
      unfold bilinForm3
      refine tendsto_finsetSum univ fun a _ => tendsto_finsetSum univ fun b _ => ?_
      have h1 : Tendsto (fun m => x_seq m a) atTop (𝓝 (x_l a)) :=
        ((continuous_apply a).tendsto x_l).comp hx
      have h2 : Tendsto (fun m => h (γ_j (φ_sub m) t) a b) atTop (𝓝 (h (γ_raw t) a b)) :=
        (((contDiffOn_quotientMetric3 S a b).contDiffAt
          (S.isOpen_Ω₃.mem_nhds (S.Q_sub_Ω₃ (hK_erg (hγ_raw_K t)).1))).continuousAt.tendsto).comp
          (hγ_tend t)
      have h3 : Tendsto (fun m => y_seq m b) atTop (𝓝 (y_l b)) :=
        ((continuous_apply b).tendsto y_l).comp hy
      exact (h1.mul h2).mul h3
    have hV_raw_null : ∀ t : ℝ, quadForm3 (h (γ_raw t)) (V_raw t) = 0 := by
      intro t
      have ht1 := hbil_lim t (hV_tend t) (hV_tend t)
      change Tendsto (fun m => quadForm3 (h (γ_j (φ_sub m) t)) (V_j (φ_sub m) t))
        atTop (𝓝 (quadForm3 (h (γ_raw t)) (V_raw t))) at ht1
      have hrw : (fun m => quadForm3 (h (γ_j (φ_sub m) t)) (V_j (φ_sub m) t)) =
          fun m => -(r_j (φ_sub m)) ^ 2 := by
        ext m; exact (hquads_j (φ_sub m) t).1
      rw [hrw] at ht1
      have ht2 : Tendsto (fun m => -(r_j (φ_sub m)) ^ 2) atTop (𝓝 0) := by
        simpa using (hr_sub_tend.pow 2).neg
      exact tendsto_nhds_unique ht1 ht2
    have hVA_raw_orth0 : bilinForm3 (h (γ_raw 0)) (V_raw 0) (A_raw 0) = 0 := by
      have ht1 := hbil_lim 0 (hV_tend 0) (hA_tend 0)
      have hrw : (fun m => bilinForm3 (h (γ_j (φ_sub m) 0)) (V_j (φ_sub m) 0) (A_j (φ_sub m) 0)) =
          fun _ => (0 : ℝ) := by
        ext m; exact (hquads_j (φ_sub m) 0).2.1
      rw [hrw] at ht1
      exact tendsto_nhds_unique ht1 tendsto_const_nhds
    have hA_raw_null0 : quadForm3 (h (γ_raw 0)) (A_raw 0) = 0 := by
      have ht1 := hbil_lim 0 (hA_tend 0) (hA_tend 0)
      change Tendsto (fun m => quadForm3 (h (γ_j (φ_sub m) 0)) (A_j (φ_sub m) 0))
        atTop (𝓝 (quadForm3 (h (γ_raw 0)) (A_raw 0))) at ht1
      have hrw : (fun m => quadForm3 (h (γ_j (φ_sub m) 0)) (A_j (φ_sub m) 0)) =
          fun m => (r_j (φ_sub m)) ^ 2 * (ν_j (φ_sub m)) ^ 2 := by
        ext m; exact (hquads_j (φ_sub m) 0).2.2
      rw [hrw] at ht1
      have ht2 : Tendsto (fun m => (r_j (φ_sub m)) ^ 2 * (ν_j (φ_sub m)) ^ 2) atTop (𝓝 0) := by
        simpa using (hr_sub_tend.pow 2).mul (hν_tend.pow 2)
      exact tendsto_nhds_unique ht1 ht2
    -- Null collinearity `A_raw 0 = b • V_raw 0` in 3D Lorentzian `(ℝ³, h(γ_raw 0))`
    have hV_raw0_ne : V_raw 0 ≠ 0 := by
      intro h0
      rw [h0] at hV_raw_0_sq; unfold euclidSqFin at hV_raw_0_sq; simp at hV_raw_0_sq
    obtain ⟨b, hb_eq⟩ := lorentzian3_null_orth_null_collinear
      (isLorentzianMatrix3_quotientMetric3 S (hK_erg (hγ_raw_K 0)))
      hV_raw0_ne (hV_raw_null 0) hA_raw_null0 hVA_raw_orth0
    -- Orient `t ↦ ±t` so `A 0 = b₀ • V 0` with `b₀ = |b| ≥ 0`
    have hex_oriented :
        ∃ (γ V A : ℝ → Vec3) (b₀ : ℝ),
          0 ≤ b₀ ∧
          ContDiff ℝ (⊤ : ℕ∞) γ ∧
          ContDiff ℝ (⊤ : ℕ∞) V ∧
          (∀ t : ℝ, γ t ∈ K) ∧
          euclidSqFin 3 (V 0) = 1 ∧
          A 0 = b₀ • V 0 ∧
          (∀ t : ℝ, quadForm3 (h (γ t)) (V t) = 0) ∧
          (∀ t : ℝ, ∀ i : Fin 3, HasDerivAt (fun r => γ r i) (V t i) t) ∧
          (∀ t : ℝ, ∀ i : Fin 3,
            HasDerivAt (fun r => V r i)
              (A t i - ∑ k : Fin 3, ∑ l : Fin 3, christoffel3 h (γ t) i k l * V t k * V t l) t) ∧
          (∀ t : ℝ, ∀ i : Fin 3,
            HasDerivAt (fun r => A r i)
              (ν ^ 2 * V t i -
                ∑ k : Fin 3, ∑ l : Fin 3, christoffel3 h (γ t) i k l * V t k * A t l) t) := by
      rcases le_or_gt 0 b with hb_nn | hb_neg
      · refine ⟨γ_raw, V_raw, A_raw, b, hb_nn, hγ_raw_cd, hV_raw_cd, hγ_raw_K, hV_raw_0_sq,
          hb_eq, hV_raw_null, fun t => (hlim_ode_all t).1, fun t => (hlim_ode_all t).2.1, ?_⟩
        intro t i
        have h1 := (hlim_ode_all t).2.2.1 i
        rwa [hν_const t] at h1
      · refine ⟨fun t => γ_raw (-t), fun t => -V_raw (-t), fun t => A_raw (-t), -b,
          by linarith, hγ_raw_cd.comp contDiff_neg, (hV_raw_cd.comp contDiff_neg).neg,
          fun t => hγ_raw_K (-t), ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [neg_zero]
          have hsc : euclidSqFin 3 (-V_raw 0) = euclidSqFin 3 (V_raw 0) := by
            unfold euclidSqFin; simp
          rw [hsc, hV_raw_0_sq]
        · ext i
          have hi := congr_fun hb_eq i
          simp only [neg_zero, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
          linarith
        · intro t
          have hsc : quadForm3 (h (γ_raw (-t))) (-V_raw (-t)) =
              quadForm3 (h (γ_raw (-t))) (V_raw (-t)) := by
            unfold quadForm3 bilinForm3; simp
          rw [hsc, hV_raw_null (-t)]
        · intro t i
          have hc := ((hlim_ode_all (-t)).1 i).comp t (hasDerivAt_neg t)
          exact hc.congr_deriv (by simp)
        · intro t i
          have hc := (((hlim_ode_all (-t)).2.1 i).comp t (hasDerivAt_neg t)).neg
          exact hc.congr_deriv (by simp [Fin.sum_univ_three])
        · intro t i
          have h1 := (hlim_ode_all (-t)).2.2.1 i
          rw [hν_const (-t)] at h1
          have hc := h1.comp t (hasDerivAt_neg t)
          exact hc.congr_deriv (by simp [Fin.sum_univ_three]; ring)
    obtain ⟨γ, V, A, b₀, hb₀_nn, hγ_cd, hV_cd, hγ_K, hV0_sq, hA0_eq, hV_null,
      hγ_hd, hV_hd, hA_hd⟩ := hex_oriented
    -- Explicit scalar factor `φ(t)` solving `φ'' = ν² φ`, `φ(0) = 1`, `φ'(0) = b₀`, `φ(t) ≥ 1` on `[0, ∞)`
    let φ : ℝ → ℝ :=
      if ν = 0 then fun t => 1 + b₀ * t
      else fun t =>
        (Real.exp (ν * t) + Real.exp (-(ν * t))) / 2 +
        (b₀ / ν) * ((Real.exp (ν * t) - Real.exp (-(ν * t))) / 2)
    let dφ : ℝ → ℝ :=
      if ν = 0 then fun _ => b₀
      else fun t =>
        ν * ((Real.exp (ν * t) - Real.exp (-(ν * t))) / 2) +
        b₀ * ((Real.exp (ν * t) + Real.exp (-(ν * t))) / 2)
    have hφ_0 : φ 0 = 1 := by
      dsimp [φ]; split_ifs <;> simp
    have hdφ_0 : dφ 0 = b₀ := by
      dsimp [dφ]; split_ifs <;> simp
    have hφ_cont : Continuous φ := by
      dsimp [φ]; split_ifs
      · exact continuous_const.add (continuous_const.mul continuous_id)
      · exact (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).add
          (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg)).div_const 2).add
          (continuous_const.mul
            (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub
              (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg)).div_const 2))
    have hφ_hd : ∀ t : ℝ, HasDerivAt φ (dφ t) t := by
      intro t
      by_cases hν0 : ν = 0
      · have hfn : φ = fun r => 1 + b₀ * r := by dsimp [φ]; simp [hν0]
        have hdf : dφ t = b₀ := by dsimp [dφ]; simp [hν0]
        rw [hfn, hdf]
        simpa using ((hasDerivAt_id t).const_mul b₀).const_add 1
      · have hfn : φ = fun r =>
            (Real.exp (ν * r) + Real.exp (-(ν * r))) / 2 +
            (b₀ / ν) * ((Real.exp (ν * r) - Real.exp (-(ν * r))) / 2) := by
          dsimp [φ]; simp [hν0]
        have hdf : dφ t =
            ν * ((Real.exp (ν * t) - Real.exp (-(ν * t))) / 2) +
            b₀ * ((Real.exp (ν * t) + Real.exp (-(ν * t))) / 2) := by
          dsimp [dφ]; simp [hν0]
        rw [hfn, hdf]
        have he1 : HasDerivAt (fun r => Real.exp (ν * r)) (ν * Real.exp (ν * t)) t :=
          (((hasDerivAt_id t).const_mul ν).exp).congr_deriv (by dsimp only [id]; ring)
        have he2 : HasDerivAt (fun r => Real.exp (-(ν * r))) (-ν * Real.exp (-(ν * t))) t :=
          ((((hasDerivAt_id t).const_mul ν).neg).exp).congr_deriv (by dsimp only [id]; simp; ring)
        have h1 := ((he1.add he2).div_const 2).add (((he1.sub he2).div_const 2).const_mul (b₀ / ν))
        refine h1.congr_deriv ?_
        field_simp [hν0]; ring
    have hdφ_hd : ∀ t : ℝ, HasDerivAt dφ (ν ^ 2 * φ t) t := by
      intro t
      by_cases hν0 : ν = 0
      · have hfn : dφ = fun _ => b₀ := by dsimp [dφ]; simp [hν0]
        rw [hfn, hν0]; simpa using hasDerivAt_const t b₀
      · have hfn : dφ = fun r =>
            ν * ((Real.exp (ν * r) - Real.exp (-(ν * r))) / 2) +
            b₀ * ((Real.exp (ν * r) + Real.exp (-(ν * r))) / 2) := by
          dsimp [dφ]; simp [hν0]
        have hφt : φ t =
            (Real.exp (ν * t) + Real.exp (-(ν * t))) / 2 +
            (b₀ / ν) * ((Real.exp (ν * t) - Real.exp (-(ν * t))) / 2) := by
          dsimp [φ]; simp [hν0]
        rw [hfn, hφt]
        have he1 : HasDerivAt (fun r => Real.exp (ν * r)) (ν * Real.exp (ν * t)) t :=
          (((hasDerivAt_id t).const_mul ν).exp).congr_deriv (by dsimp only [id]; ring)
        have he2 : HasDerivAt (fun r => Real.exp (-(ν * r))) (-ν * Real.exp (-(ν * t))) t :=
          ((((hasDerivAt_id t).const_mul ν).neg).exp).congr_deriv (by dsimp only [id]; simp; ring)
        have h1 := (((he1.sub he2).div_const 2).const_mul ν).add
          (((he1.add he2).div_const 2).const_mul b₀)
        refine h1.congr_deriv ?_
        field_simp [hν0]; ring
    have hφ_ge1 : ∀ t ≥ 0, 1 ≤ φ t := by
      intro t ht
      by_cases hν0 : ν = 0
      · dsimp [φ]; simp only [hν0, ↓reduceIte]
        nlinarith
      · have hν_pos : 0 < ν := lt_of_le_of_ne hν_nn (Ne.symm hν0)
        dsimp [φ]; simp only [hν0, ↓reduceIte]
        let E : ℝ := Real.exp (ν * t)
        have hE_inv : Real.exp (-(ν * t)) = E⁻¹ := Real.exp_neg (ν * t)
        have hE_pos : 0 < E := Real.exp_pos _
        have hE_ge1 : 1 ≤ E := Real.one_le_exp (mul_nonneg (le_of_lt hν_pos) ht)
        have hprod : E * E⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hE_pos)
        have hcosh_ge : 2 ≤ E + E⁻¹ := by
          have hsq : 0 ≤ (E - 1) ^ 2 := sq_nonneg _
          have := mul_nonneg hsq (le_of_lt (inv_pos.mpr hE_pos))
          nlinarith
        have hsinh_nn : 0 ≤ E - E⁻¹ := by
          have : E⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hE_ge1
          linarith
        have hcoeff_nn : 0 ≤ b₀ / ν := div_nonneg hb₀_nn (le_of_lt hν_pos)
        change 1 ≤ (E + Real.exp (-(ν * t))) / 2 + (b₀ / ν) * ((E - Real.exp (-(ν * t))) / 2)
        rw [hE_inv]
        nlinarith
    -- `Z_err(t) = dφ(t) • V(t) - φ(t) • A(t)` vanishes identically on `ℝ`
    let Z_err : ℝ → Vec3 := fun t => dφ t • V t - φ t • A t
    have hZ_err_0 : Z_err 0 = 0 := by
      dsimp [Z_err]; rw [hφ_0, hdφ_0, one_smul, hA0_eq, sub_self]
    have hZ_err_hd : ∀ t : ℝ, ∀ i : Fin 3,
        HasDerivAt (fun r => Z_err r i)
          (- ∑ k : Fin 3, ∑ l : Fin 3, christoffel3 h (γ t) i k l * V t k * Z_err t l) t := by
      intro t i
      have h1 := ((hdφ_hd t).fun_mul (hV_hd t i)).sub ((hφ_hd t).fun_mul (hA_hd t i))
      change HasDerivAt (fun r => dφ r * V r i - φ r * A r i) _ t
      refine h1.congr_deriv ?_
      dsimp [Z_err]; simp only [Fin.sum_univ_three]; ring
    have hV_cont : Continuous V := hV_cd.continuous
    have hZ_err_zero : ∀ t : ℝ, Z_err t = 0 := by
      intro t
      let R : ℝ := |t| + 1
      have hR_pos : 0 < R := by dsimp [R]; positivity
      have hV_sum_cont : ContinuousOn (fun r => ∑ k : Fin 3, |V r k|) (Icc (-R) R) :=
        continuousOn_finsetSum univ fun k _ =>
          (continuous_abs.comp ((continuous_apply k).comp hV_cont)).continuousOn
      obtain ⟨r_m, _, hr_max⟩ :=
        isCompact_Icc.exists_isMaxOn ⟨0, ⟨by linarith, by linarith⟩⟩ hV_sum_cont
      let M_VR : ℝ := (∑ k : Fin 3, |V r_m k|) + 1
      have hM_VR_pos : 0 < M_VR := by
        dsimp [M_VR]
        have : 0 ≤ ∑ k : Fin 3, |V r_m k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
        linarith
      have hV_R_bdd : ∀ r ∈ Icc (-R) R, ∀ k : Fin 3, |V r k| ≤ M_VR := by
        intro r hr k
        have hk : |V r k| ≤ ∑ j : Fin 3, |V r j| :=
          Finset.single_le_sum (f := fun j : Fin 3 => |V r j|)
            (fun _ _ => abs_nonneg _) (Finset.mem_univ k)
        have h2 : (∑ j : Fin 3, |V r j|) ≤ ∑ j : Fin 3, |V r_m j| := hr_max hr
        dsimp [M_VR]; linarith
      let C_ZR : ℝ := 18 * M_Γ * M_VR + 1
      let eZ : ℝ → ℝ := fun r => ∑ i : Fin 3, Z_err r i * Z_err r i
      let deZ : ℝ → ℝ := fun r =>
        -2 * ∑ i : Fin 3, Z_err r i *
          (∑ k : Fin 3, ∑ l : Fin 3, christoffel3 h (γ r) i k l * V r k * Z_err r l)
      have heZ_hd : ∀ r : ℝ, HasDerivAt eZ (deZ r) r := by
        intro r
        dsimp only [eZ]
        refine (HasDerivAt.fun_sum fun i _ =>
          (hZ_err_hd r i).fun_mul (hZ_err_hd r i)).congr_deriv ?_
        dsimp [deZ]; simp only [Fin.sum_univ_three]; ring
      have hdeZ_abs : ∀ r ∈ Icc (-R) R, |deZ r| ≤ C_ZR * eZ r := by
        intro r hr
        have hs :
            |∑ i : Fin 3, Z_err r i *
              (∑ k : Fin 3, ∑ l : Fin 3, christoffel3 h (γ r) i k l * V r k * Z_err r l)| ≤
            3 * M_Γ * M_VR * (∑ i : Fin 3, |Z_err r i|) ^ 2 := by
          have h1 :
              |∑ i : Fin 3, Z_err r i *
                (∑ k : Fin 3, ∑ l : Fin 3, christoffel3 h (γ r) i k l * V r k * Z_err r l)| ≤
              ∑ i : Fin 3, |Z_err r i| *
                ∑ k : Fin 3, ∑ l : Fin 3, M_Γ * M_VR * |Z_err r l| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
            rw [abs_mul]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
            rw [abs_mul, abs_mul]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul (hΓ_bdd (γ r) (hγ_K r) i k l) (hV_R_bdd r hr k)
                (abs_nonneg _) hM_Γ_nn)
              (abs_nonneg _)
          simp only [Fin.sum_univ_three] at h1 ⊢; linarith
        have hsq3 : (∑ i : Fin 3, |Z_err r i|) ^ 2 ≤ 3 * eZ r := by
          dsimp [eZ]; simp only [Fin.sum_univ_three]
          have h01 : 0 ≤ (|Z_err r 0| - |Z_err r 1|) ^ 2 := sq_nonneg _
          have h02 : 0 ≤ (|Z_err r 0| - |Z_err r 2|) ^ 2 := sq_nonneg _
          have h12 : 0 ≤ (|Z_err r 1| - |Z_err r 2|) ^ 2 := sq_nonneg _
          nlinarith [sq_abs (Z_err r 0), sq_abs (Z_err r 1), sq_abs (Z_err r 2)]
        have habs2 : |deZ r| =
            2 * |∑ i : Fin 3, Z_err r i *
              (∑ k : Fin 3, ∑ l : Fin 3, christoffel3 h (γ r) i k l * V r k * Z_err r l)| := by
          dsimp [deZ]; rw [abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2)]
        have heZ_nn : 0 ≤ eZ r := Finset.sum_nonneg fun i _ => mul_self_nonneg _
        have hmul3 : 3 * M_Γ * M_VR * (∑ i : Fin 3, |Z_err r i|) ^ 2 ≤
            9 * M_Γ * M_VR * eZ r := by
          have := mul_le_mul_of_nonneg_left hsq3 (by positivity : 0 ≤ 3 * M_Γ * M_VR)
          linarith
        rw [habs2]; dsimp [C_ZR]
        linarith [hs, hmul3, heZ_nn]
      have heZ_t0 : eZ t = 0 := by
        rcases le_or_gt 0 t with ht_nn | ht_neg
        · exact gronwall_zero_on_Icc (e := eZ) (de := deZ) (C := C_ZR) (le_of_lt hR_pos)
            (fun r _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
            (fun r _ => heZ_hd r)
            (fun r hr => (le_abs_self _).trans (hdeZ_abs r ⟨by linarith [hr.1], hr.2⟩))
            (by dsimp [eZ]; simp [hZ_err_0])
            t ⟨ht_nn, by dsimp [R]; linarith [le_abs_self t]⟩
        · let e_neg : ℝ → ℝ := fun u => eZ (-u)
          let de_neg : ℝ → ℝ := fun u => -deZ (-u)
          have h0 := gronwall_zero_on_Icc (e := e_neg) (de := de_neg) (C := C_ZR)
            (le_of_lt hR_pos)
            (fun u _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
            (fun u _ => by
              have hc := (heZ_hd (-u)).comp u (hasDerivAt_neg u)
              exact hc.congr_deriv (by dsimp [de_neg]; ring))
            (fun u hu => by
              dsimp [de_neg, e_neg]
              exact (neg_le_abs _).trans (hdeZ_abs (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩))
            (by dsimp [e_neg, eZ]; simp [hZ_err_0])
            (-t) ⟨by linarith, by dsimp [R]; linarith [neg_le_abs t]⟩
          dsimp [e_neg] at h0; rwa [neg_neg] at h0
      ext i
      have hi : (Z_err t i) ^ 2 ≤ 0 := by
        have hrw : eZ t = ∑ j : Fin 3, (Z_err t j) ^ 2 := by dsimp [eZ]; simp [sq]
        rw [hrw] at heZ_t0
        rw [← heZ_t0]
        exact Finset.single_le_sum (f := fun j : Fin 3 => (Z_err t j) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp (le_antisymm hi (sq_nonneg _))
    -- Pick `δ > 0` so `0 < φ t` on `(-δ, ∞)`
    have hopen_φ : IsOpen {t : ℝ | (1 / 2 : ℝ) < φ t} :=
      isOpen_lt continuous_const hφ_cont
    obtain ⟨δ, hδ_pos, hball_φ⟩ :=
      Metric.isOpen_iff.mp hopen_φ 0 (by show (1 / 2 : ℝ) < φ 0; rw [hφ_0]; norm_num)
    have hφ_pos : ∀ t : ℝ, -δ < t → 0 < φ t := by
      intro t ht
      rcases lt_or_ge t 0 with hlt | hge
      · have hmem : t ∈ ball (0 : ℝ) δ := by
          rw [mem_ball, Real.dist_eq, sub_zero, abs_of_neg hlt]; linarith
        have : (1 / 2 : ℝ) < φ t := hball_φ hmem
        linarith
      · linarith [hφ_ge1 t hge]
    -- `h`-parallel rescaled velocity `Y(t) = (φ t)⁻¹ • V t` on `(-δ, ∞)`
    let Y : ℝ → Vec3 := fun t => (φ t)⁻¹ • V t
    have hY0_sq : euclidSqFin 3 (Y 0) = 1 := by
      dsimp [Y]; rw [hφ_0, inv_one, one_smul]; exact hV0_sq
    have hY_hd : ∀ t : ℝ, -δ < t → ∀ i : Fin 3,
        HasDerivAt (fun r => Y r i)
          (- ∑ k : Fin 3, ∑ l : Fin 3, christoffel3 h (γ t) i k l * V t k * Y t l) t := by
      intro t ht i
      have hφ_ne : φ t ≠ 0 := ne_of_gt (hφ_pos t ht)
      have h1 := ((hφ_hd t).inv hφ_ne).fun_mul (hV_hd t i)
      change HasDerivAt (fun r => (φ r)⁻¹ * V r i) _ t
      refine h1.congr_deriv ?_
      simp only [Pi.inv_apply]
      have hz_i := congr_fun (hZ_err_zero t) i
      dsimp [Z_err] at hz_i
      have hAi : dφ t * V t i = φ t * A t i := by linarith
      dsimp [Y]
      simp only [Fin.sum_univ_three]
      field_simp [hφ_ne]
      linear_combination -hAi
    have hY_ne : ∀ t : ℝ, -δ < t → Y t ≠ 0 := by
      intro t₁ ht₁ hY_t₁
      let R : ℝ := |t₁| + 1
      have hV_sum_cont : ContinuousOn (fun r => ∑ k : Fin 3, |V r k|) (Icc (-R) R) :=
        continuousOn_finsetSum univ fun k _ =>
          (continuous_abs.comp ((continuous_apply k).comp hV_cont)).continuousOn
      obtain ⟨r_m, _, hr_max⟩ :=
        isCompact_Icc.exists_isMaxOn
          ⟨0, ⟨by dsimp [R]; linarith [abs_nonneg t₁], by dsimp [R]; positivity⟩⟩
          hV_sum_cont
      let M_VR : ℝ := (∑ k : Fin 3, |V r_m k|) + 1
      have hM_VR_pos : 0 < M_VR := by
        dsimp [M_VR]
        have : 0 ≤ ∑ k : Fin 3, |V r_m k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
        linarith
      have hV_R_bdd : ∀ r ∈ Icc (-R) R, ∀ k : Fin 3, |V r k| ≤ M_VR := by
        intro r hr k
        have hk : |V r k| ≤ ∑ j : Fin 3, |V r j| :=
          Finset.single_le_sum (f := fun j : Fin 3 => |V r j|)
            (fun _ _ => abs_nonneg _) (Finset.mem_univ k)
        have h2 : (∑ j : Fin 3, |V r j|) ≤ ∑ j : Fin 3, |V r_m j| := hr_max hr
        dsimp [M_VR]; linarith
      let C_YR : ℝ := 18 * M_Γ * M_VR + 1
      let eY : ℝ → ℝ := fun r => ∑ i : Fin 3, Y r i * Y r i
      let deY : ℝ → ℝ := fun r =>
        -2 * ∑ i : Fin 3, Y r i *
          (∑ k : Fin 3, ∑ l : Fin 3, christoffel3 h (γ r) i k l * V r k * Y r l)
      have heY_hd : ∀ r : ℝ, -δ < r → HasDerivAt eY (deY r) r := by
        intro r hr
        dsimp only [eY]
        refine (HasDerivAt.fun_sum fun i _ =>
          (hY_hd r hr i).fun_mul (hY_hd r hr i)).congr_deriv ?_
        dsimp [deY]; simp only [Fin.sum_univ_three]; ring
      have hdeY_abs : ∀ r ∈ Icc (-R) R, |deY r| ≤ C_YR * eY r := by
        intro r hr
        have hs :
            |∑ i : Fin 3, Y r i *
              (∑ k : Fin 3, ∑ l : Fin 3, christoffel3 h (γ r) i k l * V r k * Y r l)| ≤
            3 * M_Γ * M_VR * (∑ i : Fin 3, |Y r i|) ^ 2 := by
          have h1 :
              |∑ i : Fin 3, Y r i *
                (∑ k : Fin 3, ∑ l : Fin 3, christoffel3 h (γ r) i k l * V r k * Y r l)| ≤
              ∑ i : Fin 3, |Y r i| *
                ∑ k : Fin 3, ∑ l : Fin 3, M_Γ * M_VR * |Y r l| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
            rw [abs_mul]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
            rw [abs_mul, abs_mul]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul (hΓ_bdd (γ r) (hγ_K r) i k l) (hV_R_bdd r hr k)
                (abs_nonneg _) hM_Γ_nn)
              (abs_nonneg _)
          simp only [Fin.sum_univ_three] at h1 ⊢; linarith
        have hsq3 : (∑ i : Fin 3, |Y r i|) ^ 2 ≤ 3 * eY r := by
          dsimp [eY]; simp only [Fin.sum_univ_three]
          have h01 : 0 ≤ (|Y r 0| - |Y r 1|) ^ 2 := sq_nonneg _
          have h02 : 0 ≤ (|Y r 0| - |Y r 2|) ^ 2 := sq_nonneg _
          have h12 : 0 ≤ (|Y r 1| - |Y r 2|) ^ 2 := sq_nonneg _
          nlinarith [sq_abs (Y r 0), sq_abs (Y r 1), sq_abs (Y r 2)]
        have habs2 : |deY r| =
            2 * |∑ i : Fin 3, Y r i *
              (∑ k : Fin 3, ∑ l : Fin 3, christoffel3 h (γ r) i k l * V r k * Y r l)| := by
          dsimp [deY]; rw [abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2)]
        have heY_nn : 0 ≤ eY r := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
        have hmul3 : 3 * M_Γ * M_VR * (∑ i : Fin 3, |Y r i|) ^ 2 ≤
            9 * M_Γ * M_VR * eY r := by
          have := mul_le_mul_of_nonneg_left hsq3 (by positivity : 0 ≤ 3 * M_Γ * M_VR)
          linarith
        rw [habs2]; dsimp [C_YR]
        linarith [hs, hmul3, heY_nn]
      have heY_0 : eY 0 = 0 := by
        rcases le_or_gt 0 t₁ with ht₁_nn | ht₁_neg
        · let e_sh : ℝ → ℝ := fun u => eY (t₁ - u)
          let de_sh : ℝ → ℝ := fun u => -deY (t₁ - u)
          have h0 := gronwall_zero_on_Icc (e := e_sh) (de := de_sh) (C := C_YR) ht₁_nn
            (fun u _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
            (fun u hu => by
              have hc := (heY_hd (t₁ - u) (by linarith [hu.2, hδ_pos])).comp u
                ((hasDerivAt_id u).const_sub t₁)
              exact hc.congr_deriv (by dsimp [de_sh]; ring))
            (fun u hu => by
              dsimp [de_sh, e_sh]
              exact (neg_le_abs _).trans (hdeY_abs (t₁ - u)
                ⟨by dsimp [R]; linarith [hu.2, le_abs_self t₁],
                 by dsimp [R]; linarith [hu.1, le_abs_self t₁]⟩))
            (by dsimp [e_sh, eY]; rw [sub_zero, hY_t₁]; simp)
            t₁ ⟨ht₁_nn, le_rfl⟩
          dsimp [e_sh] at h0; rwa [sub_self] at h0
        · let e_sh : ℝ → ℝ := fun u => eY (t₁ + u)
          let de_sh : ℝ → ℝ := fun u => deY (t₁ + u)
          have h0 := gronwall_zero_on_Icc (e := e_sh) (de := de_sh) (C := C_YR)
            (by linarith : 0 ≤ -t₁)
            (fun u _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
            (fun u hu => by
              have hc := (heY_hd (t₁ + u) (by linarith [hu.1, ht₁])).comp u
                ((hasDerivAt_id u).const_add t₁)
              exact hc.congr_deriv (by dsimp [de_sh]; ring))
            (fun u hu => by
              dsimp [de_sh, e_sh]
              exact (le_abs_self _).trans (hdeY_abs (t₁ + u)
                ⟨by dsimp [R]; linarith [hu.1, neg_le_abs t₁],
                 by dsimp [R]; linarith [hu.2, neg_le_abs t₁]⟩))
            (by dsimp [e_sh, eY]; rw [add_zero, hY_t₁]; simp)
            (-t₁) ⟨by linarith, le_rfl⟩
          dsimp [e_sh] at h0; rwa [add_neg_cancel] at h0
      have hrw : eY 0 = euclidSqFin 3 (Y 0) := by dsimp [eY]; unfold euclidSqFin; simp [sq]
      rw [hrw, hY0_sq] at heY_0; norm_num at heY_0
    have hV_ne : ∀ t : ℝ, -δ < t → V t ≠ 0 := by
      intro t ht hV0
      apply hY_ne t ht
      dsimp [Y]; rw [hV0, smul_zero]
    -- Apply `quotientNullPregeodesic3_length_bound_of_compact` on `Ioo (-δ) (T + 1) ⊇ Icc 0 T`
    let n₃ : ℝ → ℝ := fun t => Real.sqrt (euclidSqFin 3 (V t))
    have hn₃_cont : Continuous n₃ := by
      have hc : Continuous (euclidSqFin 3) := by
        simpa using (contDiff_euclidSqFin_sub 3 0).continuous
      exact Real.continuous_sqrt.comp (hc.comp hV_cont)
    let ℓ₃ : ℝ → ℝ := fun t => ∫ r in (0 : ℝ)..t, n₃ r
    have hℓ₃_hd : ∀ t : ℝ, HasDerivAt ℓ₃ (n₃ t) t :=
      fun t => (hn₃_cont.integral_hasStrictDerivAt 0 t).hasDerivAt
    have hℓ₃_0 : ℓ₃ 0 = 0 := intervalIntegral.integral_same
    have hℓ₃_le_LK : ∀ T ≥ 0, ℓ₃ T ≤ L_K := by
      intro T hT
      let A_der : ℝ → Vec3 := fun t i =>
        A t i - ∑ k : Fin 3, ∑ l : Fin 3, christoffel3 h (γ t) i k l * V t k * V t l
      exact hL_K (by linarith : -δ < 0) hT (by linarith : T < T + 1)
        γ V A_der hγ_cd.contDiffOn (fun t _ => hγ_K t)
        (fun t _ i => hγ_hd t i)
        (fun t _ i => hV_hd t i)
        (fun t ht => hV_ne t ht.1)
        (fun t _ => hV_null t)
        (fun t ht => by
          refine ⟨dφ t / φ t, fun k => ?_⟩
          have hφ_ne : φ t ≠ 0 := ne_of_gt (hφ_pos t ht.1)
          have hz_k := congr_fun (hZ_err_zero t) k
          dsimp [Z_err] at hz_k
          dsimp [A_der]
          rw [sub_add_cancel]
          field_simp [hφ_ne]; linarith)
    -- Lower bound `n₃(t) ≥ exp(-(C_Y / 2) * L_K)` on `[0, ∞)` contradicts `ℓ₃(T) ≤ L_K`
    let C_Y : ℝ := 18 * M_Γ + 1
    have hC_Y_pos : 0 < C_Y := by dsimp [C_Y]; positivity
    let eY_pos : ℝ → ℝ := fun t => ∑ i : Fin 3, Y t i * Y t i
    let deY_pos : ℝ → ℝ := fun t =>
      -2 * ∑ i : Fin 3, Y t i *
        (∑ k : Fin 3, ∑ l : Fin 3, christoffel3 h (γ t) i k l * V t k * Y t l)
    have heY_pos_eq : ∀ t : ℝ, eY_pos t = euclidSqFin 3 (Y t) := by
      intro t; dsimp [eY_pos]; unfold euclidSqFin; simp [sq]
    have heY_pos_hd : ∀ t ≥ 0, HasDerivAt eY_pos (deY_pos t) t := by
      intro t ht
      dsimp only [eY_pos]
      refine (HasDerivAt.fun_sum fun i _ =>
        (hY_hd t (by linarith) i).fun_mul (hY_hd t (by linarith) i)).congr_deriv ?_
      dsimp [deY_pos]; simp only [Fin.sum_univ_three]; ring
    have hdeY_ge : ∀ t ≥ 0, -C_Y * n₃ t * eY_pos t ≤ deY_pos t := by
      intro t _
      have hV_le_n₃ : ∀ k : Fin 3, |V t k| ≤ n₃ t := by
        intro k
        have hk : (V t k) ^ 2 ≤ euclidSqFin 3 (V t) :=
          Finset.single_le_sum (f := fun j : Fin 3 => (V t j) ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
        have habs := Real.sqrt_le_sqrt hk
        rwa [Real.sqrt_sq_eq_abs] at habs
      have hs :
          |∑ i : Fin 3, Y t i *
            (∑ k : Fin 3, ∑ l : Fin 3, christoffel3 h (γ t) i k l * V t k * Y t l)| ≤
          3 * M_Γ * n₃ t * (∑ i : Fin 3, |Y t i|) ^ 2 := by
        have h1 :
            |∑ i : Fin 3, Y t i *
              (∑ k : Fin 3, ∑ l : Fin 3, christoffel3 h (γ t) i k l * V t k * Y t l)| ≤
            ∑ i : Fin 3, |Y t i| *
              ∑ k : Fin 3, ∑ l : Fin 3, M_Γ * n₃ t * |Y t l| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
          rw [abs_mul, abs_mul]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul (hΓ_bdd (γ t) (hγ_K t) i k l) (hV_le_n₃ k)
              (abs_nonneg _) hM_Γ_nn)
            (abs_nonneg _)
        simp only [Fin.sum_univ_three] at h1 ⊢; linarith
      have hsq3 : (∑ i : Fin 3, |Y t i|) ^ 2 ≤ 3 * eY_pos t := by
        dsimp [eY_pos]; simp only [Fin.sum_univ_three]
        have h01 : 0 ≤ (|Y t 0| - |Y t 1|) ^ 2 := sq_nonneg _
        have h02 : 0 ≤ (|Y t 0| - |Y t 2|) ^ 2 := sq_nonneg _
        have h12 : 0 ≤ (|Y t 1| - |Y t 2|) ^ 2 := sq_nonneg _
        nlinarith [sq_abs (Y t 0), sq_abs (Y t 1), sq_abs (Y t 2)]
      have hn₃_nn : 0 ≤ n₃ t := Real.sqrt_nonneg _
      have heY_nn : 0 ≤ eY_pos t := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
      have habs_le : |deY_pos t| ≤ C_Y * n₃ t * eY_pos t := by
        have habs2 : |deY_pos t| =
            2 * |∑ i : Fin 3, Y t i *
              (∑ k : Fin 3, ∑ l : Fin 3, christoffel3 h (γ t) i k l * V t k * Y t l)| := by
          dsimp [deY_pos]; rw [abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2)]
        have hmul3 : 3 * M_Γ * n₃ t * (∑ i : Fin 3, |Y t i|) ^ 2 ≤
            9 * M_Γ * n₃ t * eY_pos t := by
          have := mul_le_mul_of_nonneg_left hsq3 (by positivity : 0 ≤ 3 * M_Γ * n₃ t)
          linarith
        rw [habs2]; dsimp [C_Y]
        have hprod_nn : 0 ≤ n₃ t * eY_pos t := mul_nonneg hn₃_nn heY_nn
        linarith [hs, hmul3, hprod_nn]
      linarith [(abs_le.mp habs_le).1]
    let g_Y : ℝ → ℝ := fun t => Real.exp (C_Y * ℓ₃ t) * eY_pos t
    have hg_Y_mono : ∀ t ≥ 0, g_Y 0 ≤ g_Y t := by
      intro t ht
      have hg_hd : ∀ u ∈ Icc 0 t,
          HasDerivAt g_Y (Real.exp (C_Y * ℓ₃ u) * (C_Y * n₃ u * eY_pos u + deY_pos u)) u := by
        intro u hu
        have hexp : HasDerivAt (fun r => Real.exp (C_Y * ℓ₃ r))
            (C_Y * n₃ u * Real.exp (C_Y * ℓ₃ u)) u :=
          (((hℓ₃_hd u).const_mul C_Y).exp).congr_deriv (by ring)
        exact (hexp.fun_mul (heY_pos_hd u hu.1)).congr_deriv (by ring)
      have hmono : MonotoneOn g_Y (Icc 0 t) :=
        monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t)
          (fun u hu => (hg_hd u hu).continuousAt.continuousWithinAt)
          (fun u hu => (hg_hd u (interior_subset hu)).hasDerivWithinAt)
          (fun u hu => mul_nonneg (le_of_lt (Real.exp_pos _))
            (by linarith [hdeY_ge u (interior_subset hu).1]))
      exact hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
    let c₀ : ℝ := Real.exp (-(C_Y * L_K) / 2)
    have hc₀_pos : 0 < c₀ := Real.exp_pos _
    have hn₃_ge_c₀ : ∀ t ≥ 0, c₀ ≤ n₃ t := by
      intro t ht
      have h1 := hg_Y_mono t ht
      dsimp [g_Y] at h1
      rw [hℓ₃_0, mul_zero, Real.exp_zero, one_mul, heY_pos_eq 0, hY0_sq, heY_pos_eq t] at h1
      have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt (Real.exp_pos (-C_Y * ℓ₃ t)))
      rw [mul_one, ← mul_assoc, ← Real.exp_add] at hmul
      have hsum0 : -C_Y * ℓ₃ t + C_Y * ℓ₃ t = 0 := by ring
      rw [hsum0, Real.exp_zero, one_mul] at hmul
      have hℓ_le : ℓ₃ t ≤ L_K := hℓ₃_le_LK t ht
      have hexp_le : Real.exp (-C_Y * L_K) ≤ Real.exp (-C_Y * ℓ₃ t) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have hY_le_V : euclidSqFin 3 (Y t) ≤ euclidSqFin 3 (V t) := by
        have hφ_ge : 1 ≤ φ t := hφ_ge1 t ht
        have hV_eq : V t = φ t • Y t := by
          dsimp [Y]; rw [smul_smul, mul_inv_cancel₀ (ne_of_gt (hφ_pos t (by linarith))), one_smul]
        rw [hV_eq]
        have hsc : euclidSqFin 3 (φ t • Y t) = (φ t) ^ 2 * euclidSqFin 3 (Y t) := by
          unfold euclidSqFin
          simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
        rw [hsc]
        have hφ2 : 1 ≤ (φ t) ^ 2 := by nlinarith
        nlinarith [euclidSqFin_nonneg 3 (Y t)]
      have hV_ge : (c₀) ^ 2 ≤ euclidSqFin 3 (V t) := by
        have hc₀_sq : c₀ ^ 2 = Real.exp (-C_Y * L_K) := by
          dsimp [c₀]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        rw [hc₀_sq]
        exact (hexp_le.trans hmul).trans hY_le_V
      have habs := Real.sqrt_le_sqrt hV_ge
      rwa [Real.sqrt_sq (le_of_lt hc₀_pos)] at habs
    let T_big : ℝ := (L_K + 1) / c₀
    have hT_big_pos : 0 < T_big := div_pos (by linarith) hc₀_pos
    have hUpper : ℓ₃ T_big ≤ L_K := hℓ₃_le_LK T_big (le_of_lt hT_big_pos)
    have hLower : L_K + 1 ≤ ℓ₃ T_big := by
      have hi1 : IntervalIntegrable (fun _ : ℝ => c₀) MeasureTheory.volume 0 T_big :=
        continuous_const.intervalIntegrable 0 T_big
      have hi2 : IntervalIntegrable n₃ MeasureTheory.volume 0 T_big :=
        hn₃_cont.intervalIntegrable 0 T_big
      have hm := intervalIntegral.integral_mono_on (le_of_lt hT_big_pos) hi1 hi2
        fun t ht => hn₃_ge_c₀ t ht.1
      simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hm
      have hprod : T_big * c₀ = L_K + 1 := div_mul_cancel₀ _ (ne_of_gt hc₀_pos)
      rwa [hprod] at hm
    linarith
  -- Step 2: Deduce uniform bounds on `V_unit`, `d log ρ`, `∂ V_unit`, and `∇^h V_unit`
  obtain ⟨C_ratio, hC_ratio_ge1, hC_ratio⟩ := hex_ratio
  obtain ⟨c_orth, hc_orth_pos, hc_orth⟩ :=
    quotientMetric3_orth_unit_timelike_coercive_of_compact S hK hK_erg C_ratio
  let C_grad : ℝ := Real.sqrt ((C_init * C_ratio ^ 2) / c_orth)
  let C_dlog : ℝ := 3 * M_h * C_grad
  let C_covV : ℝ := 3 * M_h * C_ratio * C_grad
  let C_pderV : ℝ := C_covV + 3 * M_Γ * C_ratio
  let C_K : ℝ := C_ratio + C_grad + C_dlog + C_covV + C_pderV + 1
  have hC_grad_nn : 0 ≤ C_grad := Real.sqrt_nonneg _
  have hC_dlog_nn : 0 ≤ C_dlog := by dsimp [C_dlog]; positivity
  have hC_covV_nn : 0 ≤ C_covV := by dsimp [C_covV]; positivity
  have hC_pderV_nn : 0 ≤ C_pderV := by dsimp [C_pderV]; positivity
  have hC_K_ge1 : 1 ≤ C_K := by dsimp [C_K]; linarith
  refine ⟨C_K, hC_K_ge1, ?_⟩
  intro W Z Φ hadm p hpW horb _ Z₃ ρ V_unit
  have hp_K : p ∈ K := by
    have h0 := horb 0
    rw [hadm.periodic_flow.flow_zero (spacetimePoint4 0 p) hpW] at h0
    simpa [spatialProj4] using h0
  have hp_Wp : p ∈ W ∩ S.openErgoregion3 := ⟨hpW, hK_erg hp_K⟩
  have hW_plus_open : IsOpen (W ∩ S.openErgoregion3) :=
    hadm.W_open.inter S.isOpen_openErgoregion3
  obtain ⟨hρ_cd, hρ_props, hcov_Z₃, _⟩ := admissible_ext_quotient_covDeriv3 S P hadm
  obtain ⟨hZ_le_ratio, hgrad_quad_le⟩ := hC_ratio hadm p hpW horb
  have hρ_pos : 0 < ρ p := (hρ_props p hp_Wp).1
  have hρ_ne : ρ p ≠ 0 := ne_of_gt hρ_pos
  -- 1. `euclidSqFin 3 (V_unit p) ≤ C_ratio ^ 2 ≤ C_K ^ 2`
  have hV_unit_sq_le_ratio : euclidSqFin 3 (V_unit p) ≤ C_ratio ^ 2 := by
    have hsc : euclidSqFin 3 (V_unit p) = ((ρ p)⁻¹) ^ 2 * euclidSqFin 3 (Z₃ p) := by
      dsimp [V_unit]; unfold euclidSqFin
      simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
    have hZ_sq : euclidSqFin 3 (Z₃ p) ≤ (C_ratio * ρ p) ^ 2 := by
      have := mul_self_le_mul_self (Real.sqrt_nonneg _) hZ_le_ratio
      rwa [← sq, ← sq, Real.sq_sqrt (euclidSqFin_nonneg 3 _)] at this
    rw [hsc]
    have hmul := mul_le_mul_of_nonneg_left hZ_sq (sq_nonneg (ρ p)⁻¹)
    have hrw : ((ρ p)⁻¹) ^ 2 * (C_ratio * ρ p) ^ 2 = C_ratio ^ 2 := by
      field_simp [hρ_ne]
    rwa [hrw] at hmul
  have hV_unit_abs : ∀ l : Fin 3, |V_unit p l| ≤ C_ratio := by
    intro l
    have hl : (V_unit p l) ^ 2 ≤ C_ratio ^ 2 := by
      have h1 : (V_unit p l) ^ 2 ≤ euclidSqFin 3 (V_unit p) :=
        Finset.single_le_sum (f := fun j : Fin 3 => (V_unit p j) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ l)
      exact h1.trans hV_unit_sq_le_ratio
    have habs := Real.sqrt_le_sqrt hl
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by linarith)] at habs
  have hV_unit_sq_le_CK : euclidSqFin 3 (V_unit p) ≤ C_K ^ 2 := by
    have hle : C_ratio ≤ C_K := by dsimp [C_K]; linarith
    exact hV_unit_sq_le_ratio.trans (by nlinarith)
  -- 2. Euclidean bound on `(ρ p)⁻¹ • gradVec3 h ρ p` and `d log ρ`
  let G_log : Vec3 := (ρ p)⁻¹ • gradVec3 h ρ p
  have hρ_quad_Z₃ : quadForm3 (h p) (Z₃ p) = -(ρ p) ^ 2 := (hρ_props p hp_Wp).2.1
  have hρ_dir_Z₃ : dirDeriv3 ρ p (Z₃ p) = 0 := (hρ_props p hp_Wp).2.2
  have hV_unit_norm : quadForm3 (h p) (V_unit p) = -1 := by
    have hsc : quadForm3 (h p) (V_unit p) = ((ρ p)⁻¹) ^ 2 * quadForm3 (h p) (Z₃ p) := by
      dsimp only [V_unit]; unfold quadForm3 bilinForm3
      simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
    rw [hsc, hρ_quad_Z₃]; field_simp [hρ_ne]
  have hVG_orth : bilinForm3 (h p) (V_unit p) G_log = 0 := by
    have hu : IsUnit (h p).det :=
      isUnit_iff_ne_zero.mpr (ne_of_lt (isLorentzianMatrix3_quotientMetric3 S hp_Wp.2).det_neg)
    have hmul : (h p) * (h p)⁻¹ = 1 := Matrix.mul_nonsing_inv (h p) hu
    have hlow : ∀ a : Fin 3, (∑ b : Fin 3, h p a b * gradVec3 h ρ p b) = pderiv3 a ρ p := by
      intro a; unfold gradVec3
      calc
        (∑ b : Fin 3, h p a b * ∑ k : Fin 3, (h p)⁻¹ b k * pderiv3 k ρ p) =
          ∑ k : Fin 3, ((h p * (h p)⁻¹) a k) * pderiv3 k ρ p := by
            simp only [Matrix.mul_apply, Fin.sum_univ_three]; ring
        _ = pderiv3 a ρ p := by rw [hmul]; simp [Matrix.one_apply]
    dsimp only [V_unit, G_log]; unfold bilinForm3
    have hrw :
        (∑ a : Fin 3, ∑ b : Fin 3,
          ((ρ p)⁻¹ * Z₃ p a) * h p a b * ((ρ p)⁻¹ * gradVec3 h ρ p b)) =
        ((ρ p)⁻¹) ^ 2 * ∑ a : Fin 3, Z₃ p a * (∑ b : Fin 3, h p a b * gradVec3 h ρ p b) := by
      simp only [Fin.sum_univ_three]; ring
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hrw]; simp_rw [hlow]
    have hdir0 : (∑ a : Fin 3, Z₃ p a * pderiv3 a ρ p) = 0 := hρ_dir_Z₃
    rw [hdir0, mul_zero]
  have hG_log_sq : euclidSqFin 3 G_log ≤ C_grad ^ 2 := by
    have hcoerc := hc_orth p hp_K (V_unit p) G_log hV_unit_norm hV_unit_sq_le_ratio hVG_orth
    have hsc : quadForm3 (h p) G_log = ((ρ p)⁻¹) ^ 2 * quadForm3 (h p) (gradVec3 h ρ p) := by
      dsimp only [G_log]; unfold quadForm3 bilinForm3
      simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
    have hqG_le : quadForm3 (h p) G_log ≤ C_init * C_ratio ^ 2 := by
      rw [hsc]
      have hgrad_quad_le' : quadForm3 (h p) (gradVec3 h ρ p) ≤ C_init * C_ratio ^ 2 * (ρ p) ^ 2 :=
        hgrad_quad_le
      have hmul := mul_le_mul_of_nonneg_left hgrad_quad_le' (sq_nonneg (ρ p)⁻¹)
      have hrw : ((ρ p)⁻¹) ^ 2 * (C_init * C_ratio ^ 2 * (ρ p) ^ 2) = C_init * C_ratio ^ 2 := by
        field_simp [hρ_ne]
      rwa [hrw] at hmul
    have h1 : euclidSqFin 3 G_log ≤ (C_init * C_ratio ^ 2) / c_orth :=
      (le_div_iff₀ hc_orth_pos).mpr (by linarith)
    have h2 : C_grad ^ 2 = (C_init * C_ratio ^ 2) / c_orth :=
      Real.sq_sqrt (div_nonneg (by positivity) (le_of_lt hc_orth_pos))
    rwa [h2]
  have hG_log_abs : ∀ i : Fin 3, |G_log i| ≤ C_grad := by
    intro i
    have hi : (G_log i) ^ 2 ≤ C_grad ^ 2 := by
      have h1 : (G_log i) ^ 2 ≤ euclidSqFin 3 G_log :=
        Finset.single_le_sum (f := fun j : Fin 3 => (G_log j) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      exact h1.trans hG_log_sq
    have habs := Real.sqrt_le_sqrt hi
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq hC_grad_nn] at habs
  have hdlog_le : ∀ j : Fin 3, |pderiv3 j ρ p / ρ p| ≤ C_K := by
    intro j
    have hu : IsUnit (h p).det :=
      isUnit_iff_ne_zero.mpr (ne_of_lt (isLorentzianMatrix3_quotientMetric3 S hp_Wp.2).det_neg)
    have hmul : (h p) * (h p)⁻¹ = 1 := Matrix.mul_nonsing_inv (h p) hu
    have hlow : pderiv3 j ρ p / ρ p = ∑ k : Fin 3, h p j k * G_log k := by
      dsimp only [G_log]; unfold gradVec3
      simp only [Pi.smul_apply, smul_eq_mul]
      have hrw :
          (∑ k : Fin 3, h p j k * ((ρ p)⁻¹ * ∑ a : Fin 3, (h p)⁻¹ k a * pderiv3 a ρ p)) =
          (ρ p)⁻¹ * ∑ a : Fin 3, ((h p * (h p)⁻¹) j a) * pderiv3 a ρ p := by
        simp only [Matrix.mul_apply, Fin.sum_univ_three]; ring
      rw [hrw, hmul]; simp [Matrix.one_apply, div_eq_inv_mul]
    rw [hlow]
    have h1 : |∑ k : Fin 3, h p j k * G_log k| ≤ ∑ k : Fin 3, M_h * C_grad := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [abs_mul]
      exact mul_le_mul (hh_bdd p hp_K j k) (hG_log_abs k) (abs_nonneg _) hM_h_nn
    have h2 : (∑ _k : Fin 3, M_h * C_grad) = C_dlog := by
      dsimp only [C_dlog]; simp only [Fin.sum_univ_three]; ring
    rw [h2] at h1
    exact h1.trans (by dsimp only [C_K]; linarith)
  -- 3. `(3.34)` formulas for `pderiv3 j (V_unit · i) p` and `covDerivAlongVec3 h (basisVec3 j) V_unit p i`
  have hpder_V_formula : ∀ i j : Fin 3,
      pderiv3 j (fun y => V_unit y i) p =
        -(∑ l : Fin 3, h p j l * V_unit p l) * G_log i -
        ∑ l : Fin 3, christoffel3 h p i j l * V_unit p l := by
    intro i j
    have hρ_d : DifferentiableAt ℝ ρ p :=
      ((hρ_cd.contDiffAt (hW_plus_open.mem_nhds hp_Wp)).of_le (by simp)).differentiableAt one_ne_zero
    have hZ₃_d : DifferentiableAt ℝ (fun y => Z₃ y i) p := by
      have hpt : ContDiffOn ℝ (⊤ : ℕ∞) (spacetimePoint4 0) W :=
        (contDiff_spacetimePoint4.comp (contDiff_const.prodMk contDiff_id)).contDiffOn
      have hcd : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => Z₃ y i) W :=
        (hadm.periodic_flow.killing.smooth i.succ).comp hpt fun q hq => hq
      exact ((hcd.contDiffAt (hadm.W_open.mem_nhds hpW)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hinv_d : DifferentiableAt ℝ (fun y => (ρ y)⁻¹) p := hρ_d.inv hρ_ne
    have hp_inv : pderiv3 j (fun y => (ρ y)⁻¹) p = -(pderiv3 j ρ p / (ρ p) ^ 2) := by
      let line_j : ℝ → Vec3 := fun t => p + t • basisVec3 j
      have hline_0 : line_j 0 = p := by dsimp only [line_j]; simp
      have hline_hd : ∀ k : Fin 3, HasDerivAt (fun t => line_j t k) (basisVec3 j k) 0 := by
        intro k
        dsimp only [line_j, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have h1 := ((hasDerivAt_id (0 : ℝ)).mul_const (basisVec3 j k)).const_add (p k)
        exact h1.congr_deriv (by ring)
      have hρ_line : HasDerivAt (fun t => ρ (line_j t)) (pderiv3 j ρ p) 0 := by
        have hc := hasDerivAt_comp_vec3 (hline_0 ▸ hρ_d : DifferentiableAt ℝ ρ (line_j 0)) hline_hd
        rw [hline_0] at hc
        exact hc.congr_deriv (by unfold dirDeriv3; simp [basisVec3_apply])
      have hinv_line : HasDerivAt (fun t => (ρ (line_j t))⁻¹) (-(pderiv3 j ρ p / (ρ p) ^ 2)) 0 := by
        rw [← hline_0] at hρ_ne
        have hi := hρ_line.inv hρ_ne
        rw [hline_0] at hi
        exact hi.congr_deriv (by ring)
      have hinv_comp : HasDerivAt (fun t => (ρ (line_j t))⁻¹)
          (pderiv3 j (fun y => (ρ y)⁻¹) p) 0 := by
        have hc := hasDerivAt_comp_vec3
          (hline_0 ▸ hinv_d : DifferentiableAt ℝ (fun y => (ρ y)⁻¹) (line_j 0)) hline_hd
        rw [hline_0] at hc
        exact hc.congr_deriv (by unfold dirDeriv3; simp [basisVec3_apply])
      exact hinv_comp.unique hinv_line
    have hp_prod : pderiv3 j (fun y => V_unit y i) p =
        pderiv3 j (fun y => (ρ y)⁻¹) p * Z₃ p i + (ρ p)⁻¹ * pderiv3 j (fun y => Z₃ y i) p := by
      have h1 := pderiv3_mul hinv_d hZ₃_d j
      dsimp only [V_unit]; simpa [mul_comm] using h1
    have hcov_Z₃_p : covDerivAlongVec3 h (basisVec3 j) Z₃ p =
        (dirDeriv3 ρ p (basisVec3 j) / ρ p) • Z₃ p -
        (bilinForm3 (h p) (basisVec3 j) (Z₃ p) / ρ p) • gradVec3 h ρ p :=
      hcov_Z₃ p hp_Wp (basisVec3 j)
    have hcov_j := congr_fun hcov_Z₃_p i
    dsimp -zeta only [covDerivAlongVec3] at hcov_j
    have hdir_ρ : dirDeriv3 ρ p (basisVec3 j) = pderiv3 j ρ p := by
      unfold dirDeriv3; simp [basisVec3_apply]
    have hdir_Z : dirDeriv3 (fun y => Z₃ y i) p (basisVec3 j) =
        pderiv3 j (fun y => Z₃ y i) p := by
      unfold dirDeriv3; simp [basisVec3_apply]
    have hchr_b :
        (∑ a : Fin 3, ∑ l : Fin 3, christoffel3 h p i a l * basisVec3 j a * Z₃ p l) =
        ∑ l : Fin 3, christoffel3 h p i j l * Z₃ p l := by
      simp [basisVec3_apply]
    have hbil_b : bilinForm3 (h p) (basisVec3 j) (Z₃ p) = ∑ l : Fin 3, h p j l * Z₃ p l := by
      unfold bilinForm3; simp [basisVec3_apply]
    change dirDeriv3 (fun y => Z₃ y i) p (basisVec3 j) +
      (∑ a : Fin 3, ∑ l : Fin 3, christoffel3 h p i a l * basisVec3 j a * Z₃ p l) =
      (dirDeriv3 ρ p (basisVec3 j) / ρ p) * Z₃ p i -
      (bilinForm3 (h p) (basisVec3 j) (Z₃ p) / ρ p) * gradVec3 h ρ p i at hcov_j
    rw [hdir_Z, hchr_b, hdir_ρ, hbil_b] at hcov_j
    rw [hp_prod, hp_inv]
    have hsum_hV :
        (∑ l : Fin 3, h p j l * V_unit p l) = (ρ p)⁻¹ * ∑ l : Fin 3, h p j l * Z₃ p l := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      change h p j l * ((ρ p)⁻¹ * Z₃ p l) = (ρ p)⁻¹ * (h p j l * Z₃ p l)
      ring
    have hsum_cV :
        (∑ l : Fin 3, christoffel3 h p i j l * V_unit p l) =
        (ρ p)⁻¹ * ∑ l : Fin 3, christoffel3 h p i j l * Z₃ p l := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      change christoffel3 h p i j l * ((ρ p)⁻¹ * Z₃ p l) =
        (ρ p)⁻¹ * (christoffel3 h p i j l * Z₃ p l)
      ring
    have hG_def : G_log i = (ρ p)⁻¹ * gradVec3 h ρ p i := rfl
    rw [hsum_hV, hsum_cV, hG_def]
    have halg : ∀ {r dz sc dr zi sh gr : ℝ}, r ≠ 0 →
        dz + sc = (dr / r) * zi - (sh / r) * gr →
        -(dr / r ^ 2) * zi + r⁻¹ * dz = -(r⁻¹ * sh) * (r⁻¹ * gr) - r⁻¹ * sc := by
      intro r dz sc dr zi sh gr hr h1
      have hdz : dz = (dr / r) * zi - (sh / r) * gr - sc := by linarith
      rw [hdz]
      field_simp [hr]
      ring
    exact halg hρ_ne hcov_j
  have hcov_V_formula : ∀ i j : Fin 3,
      covDerivAlongVec3 h (basisVec3 j) V_unit p i =
        -(∑ l : Fin 3, h p j l * V_unit p l) * G_log i := by
    intro i j
    dsimp -zeta only [covDerivAlongVec3]
    have hdir : dirDeriv3 (fun y => V_unit y i) p (basisVec3 j) =
        pderiv3 j (fun y => V_unit y i) p := by
      unfold dirDeriv3; simp [basisVec3_apply]
    have hchr :
        (∑ a : Fin 3, ∑ l : Fin 3, christoffel3 h p i a l * basisVec3 j a * V_unit p l) =
        ∑ l : Fin 3, christoffel3 h p i j l * V_unit p l := by
      simp [basisVec3_apply]
    change dirDeriv3 (fun y => V_unit y i) p (basisVec3 j) +
      (∑ a : Fin 3, ∑ l : Fin 3, christoffel3 h p i a l * basisVec3 j a * V_unit p l) = _
    rw [hdir, hchr, hpder_V_formula i j]
    ring
  have hcov_V_le : ∀ i j : Fin 3, |covDerivAlongVec3 h (basisVec3 j) V_unit p i| ≤ C_covV := by
    intro i j
    rw [hcov_V_formula i j, neg_mul, abs_neg, abs_mul]
    have h1 : |∑ l : Fin 3, h p j l * V_unit p l| ≤ 3 * M_h * C_ratio := by
      have hs : |∑ l : Fin 3, h p j l * V_unit p l| ≤ ∑ _l : Fin 3, M_h * C_ratio := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
        rw [abs_mul]
        exact mul_le_mul (hh_bdd p hp_K j l) (hV_unit_abs l) (abs_nonneg _) hM_h_nn
      have hconst : (∑ _l : Fin 3, M_h * C_ratio) = 3 * M_h * C_ratio := by
        simp only [Fin.sum_univ_three]; ring
      exact hs.trans (le_of_eq hconst)
    dsimp only [C_covV]
    have hprod := mul_le_mul h1 (hG_log_abs i) (abs_nonneg _) (by positivity)
    linarith
  have hpder_V_le : ∀ i j : Fin 3, |pderiv3 j (fun y => V_unit y i) p| ≤ C_K := by
    intro i j
    have hrw : pderiv3 j (fun y => V_unit y i) p =
        covDerivAlongVec3 h (basisVec3 j) V_unit p i -
        ∑ l : Fin 3, christoffel3 h p i j l * V_unit p l := by
      rw [hpder_V_formula i j, hcov_V_formula i j]
    rw [hrw]
    have hchr_le : |∑ l : Fin 3, christoffel3 h p i j l * V_unit p l| ≤ 3 * M_Γ * C_ratio := by
      have hs : |∑ l : Fin 3, christoffel3 h p i j l * V_unit p l| ≤
          ∑ _l : Fin 3, M_Γ * C_ratio := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
        rw [abs_mul]
        exact mul_le_mul (hΓ_bdd p hp_K i j l) (hV_unit_abs l) (abs_nonneg _) hM_Γ_nn
      have hconst : (∑ _l : Fin 3, M_Γ * C_ratio) = 3 * M_Γ * C_ratio := by
        simp only [Fin.sum_univ_three]; ring
      exact hs.trans (le_of_eq hconst)
    have hsub := (abs_sub _ _).trans (add_le_add (hcov_V_le i j) hchr_le)
    exact hsub.trans (by dsimp only [C_K, C_pderV]; linarith)
  exact ⟨hV_unit_sq_le_CK, hpder_V_le,
    fun i j => (hcov_V_le i j).trans (by dsimp only [C_K]; linarith), hdlog_le⟩

end TruthMines.DegenerateErgoregionKillingExtension
