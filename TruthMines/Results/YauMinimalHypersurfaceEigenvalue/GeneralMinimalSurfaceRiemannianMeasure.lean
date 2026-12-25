module

public import TruthMines.Results.YauMinimalHypersurfaceEigenvalue.CauchyRiemannAndParametricIntegral
public import Mathlib.Topology.TietzeExtension
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import TruthMines.Results.YauMinimalHypersurfaceEigenvalue.Statement.RiemannianMeasure

/-!
# General Coarea Riemannian Surface Measure, Tangential Stokes, and Variational First Eigenvalue

Constructs the genuine Riemannian surface-integral functional
`minimalSurfaceRiemannianIntegral S Phi3 hPhi3 : SurfaceIntegralFunctional S.carrier` and true
variational first eigenvalue `trueFirstEigenvalue S Phi3 hPhi3 : ℝ` for **every** `C³`-defined
closed connected embedded minimal hypersurface `S : EmbeddedMinimalSphereHypersurface m`
(`Σ^m ⊂ S^{m+1}`, `m ≥ 2`), with zero unproved measure, Stokes, or Rayleigh-Ritz axioms:

1. **Inductive Riemannian surface measure `sphereRiemannianIntegral n` on `S^{n+1}`**:
   - Positive volume, faithfulness, polynomial lower bounds on spherical metric balls, and the
     inductive spherical tangential Stokes theorem `sphereRiemannianIntegral_stokes`.
2. **Exact pointwise coarea divergence identities**:
   - Proves pointwise on `S^{m+1} ∩ regularOpenSet S.Phi` that
     `div_{S^{m+1}}(χ(Φ) |∇^S Φ| P_Φ W) = χ(Φ) |∇^S Φ| div_{Σ_Φ}(P_Φ W)` and
     `div_{S^{m+1}}(Ψ(Φ) u ν_Φ) = Ψ'(Φ) |∇^S Φ| u + Ψ(Φ) div_{S^{m+1}}(u ν_Φ)`,
     and that `div_Σ(P_Φ W) = div_Σ W` on `S.carrier` for every vector field `W` tangent to `S`.
3. **Coarea Riemannian surface measure `minimalSurfaceRiemannianIntegral` & `trueFirstEigenvalue`**:
   - Passes to the tubular coarea limit on `sphereRiemannianIntegral m` via a smooth warped-sigmoid
     kernel and Tietze/mollifier extension to all `g ∈ C⁰(S.carrier)`, proving positive volume,
     faithfulness (`minimalSurfaceRiemannianIntegral_faithful`), tangential Stokes
     (`minimalSurfaceRiemannianIntegral_stokes`), and the variational Rayleigh-Ritz inequality for
     `trueFirstEigenvalue S Phi3 hPhi3`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.YauMinimalHypersurfaceEigenvalue

open scoped BigOperators

lemma sphereRiemannianIntegral_faithful (n : ℕ)
    {g : UnitSphere (n + 1) → ℝ} (hg : Continuous g)
    (hnn : ∀ p : UnitSphere (n + 1), 0 ≤ g p)
    (hzero : (sphereRiemannianIntegral n).eval g hg = 0) :
    ∀ p : UnitSphere (n + 1), g p = 0 := by
  intro p
  rcases eq_or_lt_of_le (hnn p) with heq | hpos
  · exact heq.symm
  · exfalso
    have := sphereRiemannianIntegral_pos_of_pos_at n hg hnn ⟨p, hpos⟩
    linarith

lemma continuous_sphereGradNormSq {n : ℕ}
    {U : Set (Fin (n + 2) → ℝ)}
    (hsub : ∀ p : UnitSphere (n + 1), p.1 ∈ U)
    {u : (Fin (n + 2) → ℝ) → ℝ} {du : (Fin (n + 2) → ℝ) → Fin (n + 2) → ℝ}
    (hdu : HasContPartialsOn U u du) :
    Continuous (fun p : UnitSphere (n + 1) =>
      vecNormSq (fun i => ∑ j : Fin (n + 2), sphereProj p.1 i j * du p.1 j)) := by
  refine continuous_vecNormSq_of_coord (fun i =>
    continuous_finsetSum Finset.univ (fun j _ => ?_))
  have h1 : Continuous (fun p : UnitSphere (n + 1) => du p.1 j) :=
    (hdu.grad_contOn j).comp_continuous (continuous_unitSphere_val (n + 1)) hsub
  exact pcont_mul (continuous_sphereProj_entry (n + 1) i j) h1

/-- Right-anchored dyadic midpoint lower bound `(1 / 2) * c * (b - u) ≤ cInt a b h`. -/
private lemma cInt_right_anchored_lower_aux :
    ∀ (N : ℕ) {a b u c : ℝ} (_hau : a ≤ u) (_hub : u < b) (_hc : 0 ≤ c)
      (_hscale : b - a ≤ (2 : ℝ) ^ N * (b - u))
      {h : ℝ → ℝ} (_hh : ContinuousOn h (Set.Icc a b))
      (_hnn : ∀ t ∈ Set.Icc a b, 0 ≤ h t)
      (_hsub : ∀ t ∈ Set.Icc u b, c ≤ h t),
      (1 / 2 : ℝ) * c * (b - u) ≤ cInt a b h := by
  intro N
  induction N with
  | zero =>
      intro a b u c hau hub hc hscale h hh hnn hsub
      have hua : u ≤ a := by linarith
      have hu_eq : u = a := le_antisymm hua hau
      subst hu_eq
      have hab : u ≤ b := le_of_lt hub
      have hconst : c * (b - u) ≤ cInt u b h := by
        rw [← cInt_const u b c]
        exact cInt_mono hab continuousOn_const hh hsub
      nlinarith [sub_pos.mpr hub]
  | succ N ih =>
      intro a b u c hau hub hc hscale h hh hnn hsub
      have hab : a ≤ b := le_trans hau (le_of_lt hub)
      let M : ℝ := (a + b) / 2
      have haM : a ≤ M := by dsimp [M]; linarith
      have hMb : M ≤ b := by dsimp [M]; linarith
      rw [cInt_midpoint_split hab hh]
      have hleft_nn : 0 ≤ cInt a M h :=
        cInt_nonneg haM (hh.mono (Set.Icc_subset_Icc_right hMb))
          (fun t ht => hnn t ⟨ht.1, le_trans ht.2 hMb⟩)
      by_cases huM : u ≤ M
      · have hright : c * (b - M) ≤ cInt M b h := by
          rw [← cInt_const M b c]
          exact cInt_mono hMb continuousOn_const
            (hh.mono (Set.Icc_subset_Icc_left haM))
            (fun t ht => hsub t ⟨le_trans huM ht.1, ht.2⟩)
        have hbM : (1 / 2 : ℝ) * (b - u) ≤ b - M := by dsimp [M]; linarith
        nlinarith
      · rw [not_le] at huM
        have hscale' : b - M ≤ (2 : ℝ) ^ N * (b - u) := by
          have : b - M = (b - a) / 2 := by dsimp [M]; ring
          rw [this]; rw [pow_succ] at hscale; linarith
        have hright := ih (le_of_lt huM) hub hc hscale'
          (hh.mono (Set.Icc_subset_Icc_left haM))
          (fun t ht => hnn t ⟨le_trans haM ht.1, ht.2⟩)
          hsub
        linarith

/-- Left-anchored dyadic midpoint lower bound `(1 / 2) * c * (v - a) ≤ cInt a b h`. -/
private lemma cInt_left_anchored_lower_aux :
    ∀ (N : ℕ) {a b v c : ℝ} (_hav : a < v) (_hvb : v ≤ b) (_hc : 0 ≤ c)
      (_hscale : b - a ≤ (2 : ℝ) ^ N * (v - a))
      {h : ℝ → ℝ} (_hh : ContinuousOn h (Set.Icc a b))
      (_hnn : ∀ t ∈ Set.Icc a b, 0 ≤ h t)
      (_hsub : ∀ t ∈ Set.Icc a v, c ≤ h t),
      (1 / 2 : ℝ) * c * (v - a) ≤ cInt a b h := by
  intro N
  induction N with
  | zero =>
      intro a b v c hav hvb hc hscale h hh hnn hsub
      have hbv : b ≤ v := by linarith
      have hv_eq : v = b := le_antisymm hvb hbv
      subst hv_eq
      have hab : a ≤ v := le_of_lt hav
      have hconst : c * (v - a) ≤ cInt a v h := by
        rw [← cInt_const a v c]
        exact cInt_mono hab continuousOn_const hh hsub
      nlinarith [sub_pos.mpr hav]
  | succ N ih =>
      intro a b v c hav hvb hc hscale h hh hnn hsub
      have hab : a ≤ b := le_trans (le_of_lt hav) hvb
      let M : ℝ := (a + b) / 2
      have haM : a ≤ M := by dsimp [M]; linarith
      have hMb : M ≤ b := by dsimp [M]; linarith
      rw [cInt_midpoint_split hab hh]
      have hright_nn : 0 ≤ cInt M b h :=
        cInt_nonneg hMb (hh.mono (Set.Icc_subset_Icc_left haM))
          (fun t ht => hnn t ⟨le_trans haM ht.1, ht.2⟩)
      by_cases hMv : M ≤ v
      · have hleft : c * (M - a) ≤ cInt a M h := by
          rw [← cInt_const a M c]
          exact cInt_mono haM continuousOn_const
            (hh.mono (Set.Icc_subset_Icc_right hMb))
            (fun t ht => hsub t ⟨ht.1, le_trans ht.2 hMv⟩)
        have hMa : (1 / 2 : ℝ) * (v - a) ≤ M - a := by dsimp [M]; linarith
        nlinarith
      · rw [not_le] at hMv
        have hscale' : M - a ≤ (2 : ℝ) ^ N * (v - a) := by
          have : M - a = (b - a) / 2 := by dsimp [M]; ring
          rw [this]; rw [pow_succ] at hscale; linarith
        have hleft := ih hav (le_of_lt hMv) hc hscale'
          (hh.mono (Set.Icc_subset_Icc_right hMb))
          (fun t ht => hnn t ⟨ht.1, le_trans ht.2 hMb⟩)
          hsub
        linarith

/-- General dyadic midpoint subinterval lower bound `(1 / 2) * c * (v - u) ≤ cInt a b h`. -/
private lemma cInt_subinterval_lower_aux :
    ∀ (N : ℕ) {a b u v c : ℝ} (_hau : a ≤ u) (_huv : u < v) (_hvb : v ≤ b) (_hc : 0 ≤ c)
      (_hscale : b - a ≤ (2 : ℝ) ^ N * (v - u))
      {h : ℝ → ℝ} (_hh : ContinuousOn h (Set.Icc a b))
      (_hnn : ∀ t ∈ Set.Icc a b, 0 ≤ h t)
      (_hsub : ∀ t ∈ Set.Icc u v, c ≤ h t),
      (1 / 2 : ℝ) * c * (v - u) ≤ cInt a b h := by
  intro N
  induction N with
  | zero =>
      intro a b u v c hau huv hvb hc hscale h hh hnn hsub
      have hu_eq : u = a := by linarith
      have hv_eq : v = b := by linarith
      subst hu_eq; subst hv_eq
      have hab : u ≤ v := le_of_lt huv
      have hconst : c * (v - u) ≤ cInt u v h := by
        rw [← cInt_const u v c]
        exact cInt_mono hab continuousOn_const hh hsub
      nlinarith [sub_pos.mpr huv]
  | succ N ih =>
      intro a b u v c hau huv hvb hc hscale h hh hnn hsub
      have hab : a ≤ b := le_trans hau (le_trans (le_of_lt huv) hvb)
      let M : ℝ := (a + b) / 2
      have haM : a ≤ M := by dsimp [M]; linarith
      have hMb : M ≤ b := by dsimp [M]; linarith
      rw [cInt_midpoint_split hab hh]
      by_cases hvM : v ≤ M
      · have hright_nn : 0 ≤ cInt M b h :=
          cInt_nonneg hMb (hh.mono (Set.Icc_subset_Icc_left haM))
            (fun t ht => hnn t ⟨le_trans haM ht.1, ht.2⟩)
        have hscale' : M - a ≤ (2 : ℝ) ^ N * (v - u) := by
          have : M - a = (b - a) / 2 := by dsimp [M]; ring
          rw [this]; rw [pow_succ] at hscale; linarith
        have hleft := ih hau huv hvM hc hscale'
          (hh.mono (Set.Icc_subset_Icc_right hMb))
          (fun t ht => hnn t ⟨ht.1, le_trans ht.2 hMb⟩) hsub
        linarith
      · rw [not_le] at hvM
        by_cases hMu : M ≤ u
        · have hleft_nn : 0 ≤ cInt a M h :=
            cInt_nonneg haM (hh.mono (Set.Icc_subset_Icc_right hMb))
              (fun t ht => hnn t ⟨ht.1, le_trans ht.2 hMb⟩)
          have hscale' : b - M ≤ (2 : ℝ) ^ N * (v - u) := by
            have : b - M = (b - a) / 2 := by dsimp [M]; ring
            rw [this]; rw [pow_succ] at hscale; linarith
          have hright := ih hMu huv hvb hc hscale'
            (hh.mono (Set.Icc_subset_Icc_left haM))
            (fun t ht => hnn t ⟨le_trans haM ht.1, ht.2⟩) hsub
          linarith
        · rw [not_le] at hMu
          obtain ⟨N1, hN1⟩ := exists_nat_gt ((M - a) / (M - u))
          have hsc1 : M - a ≤ (2 : ℝ) ^ N1 * (M - u) := by
            have h1 : (M - a) / (M - u) ≤ (N1 : ℝ) := le_of_lt hN1
            have h2 : (N1 : ℝ) ≤ (2 : ℝ) ^ N1 := by
              exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self (n := N1))
            exact (div_le_iff₀ (sub_pos.mpr hMu)).mp (le_trans h1 h2)
          obtain ⟨N2, hN2⟩ := exists_nat_gt ((b - M) / (v - M))
          have hsc2 : b - M ≤ (2 : ℝ) ^ N2 * (v - M) := by
            have h1 : (b - M) / (v - M) ≤ (N2 : ℝ) := le_of_lt hN2
            have h2 : (N2 : ℝ) ≤ (2 : ℝ) ^ N2 := by
              exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self (n := N2))
            exact (div_le_iff₀ (sub_pos.mpr hvM)).mp (le_trans h1 h2)
          have h1 := cInt_right_anchored_lower_aux N1 hau hMu hc hsc1
            (hh.mono (Set.Icc_subset_Icc_right hMb))
            (fun t ht => hnn t ⟨ht.1, le_trans ht.2 hMb⟩)
            (fun t ht => hsub t ⟨ht.1, le_trans ht.2 (le_of_lt hvM)⟩)
          have h2 := cInt_left_anchored_lower_aux N2 hvM hvb hc hsc2
            (hh.mono (Set.Icc_subset_Icc_left haM))
            (fun t ht => hnn t ⟨le_trans haM ht.1, ht.2⟩)
            (fun t ht => hsub t ⟨le_trans (le_of_lt hMu) ht.1, ht.2⟩)
          linarith

/-- Any continuous `h ≥ 0` on `[a, b]` bounded below by `c ≥ 0` on `[u, v] ⊆ [a, b]` (`u < v`)
    satisfies `(1 / 2) * c * (v - u) ≤ cInt a b h`. -/
lemma cInt_subinterval_lower_bound {a b u v c : ℝ}
    (hau : a ≤ u) (huv : u < v) (hvb : v ≤ b) (hc : 0 ≤ c)
    {h : ℝ → ℝ} (hh : ContinuousOn h (Set.Icc a b))
    (hnn : ∀ t ∈ Set.Icc a b, 0 ≤ h t)
    (hsub : ∀ t ∈ Set.Icc u v, c ≤ h t) :
    (1 / 2 : ℝ) * c * (v - u) ≤ cInt a b h := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / (v - u))
  have hscale : b - a ≤ (2 : ℝ) ^ N * (v - u) := by
    have h1 : (b - a) / (v - u) ≤ (N : ℝ) := le_of_lt hN
    have h2 : (N : ℝ) ≤ (2 : ℝ) ^ N := by
      exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self (n := N))
    exact (div_le_iff₀ (sub_pos.mpr huv)).mp (le_trans h1 h2)
  exact cInt_subinterval_lower_aux N hau huv hvb hc hscale hh hnn hsub

private lemma abs_sin_sub_sin_le_abs (x y : ℝ) :
    |Real.sin x - Real.sin y| ≤ |x - y| := by
  have hle : ∀ u v : ℝ, u ≤ v → |Real.sin v - Real.sin u| ≤ v - u := by
    intro u v huv
    have hd : Real.sin v - Real.sin u = cInt u v Real.cos :=
      (cInt_deriv_eq_sub huv Real.continuous_cos.continuousOn
        (fun t _ => Real.hasDerivAt_sin t)).symm
    have hup : cInt u v Real.cos ≤ 1 * (v - u) := by
      rw [← cInt_const u v 1]
      exact cInt_mono huv Real.continuous_cos.continuousOn continuousOn_const
        (fun t _ => Real.cos_le_one t)
    have hlo : (-1 : ℝ) * (v - u) ≤ cInt u v Real.cos := by
      rw [← cInt_const u v (-1)]
      exact cInt_mono huv continuousOn_const Real.continuous_cos.continuousOn
        (fun t _ => Real.neg_one_le_cos t)
    rw [hd, abs_le]; constructor <;> linarith
  rcases le_total y x with hyx | hxy
  · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]; exact hle y x hyx
  · rw [abs_sub_comm, abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)]; exact hle x y hxy

private lemma abs_cos_sub_cos_le_abs (x y : ℝ) :
    |Real.cos x - Real.cos y| ≤ |x - y| := by
  have hle : ∀ u v : ℝ, u ≤ v → |Real.cos v - Real.cos u| ≤ v - u := by
    intro u v huv
    have hd : Real.cos v - Real.cos u = cInt u v (fun t => -Real.sin t) :=
      (cInt_deriv_eq_sub huv (Real.continuous_sin.neg).continuousOn
        (fun t _ => Real.hasDerivAt_cos t)).symm
    have hup : cInt u v (fun t => -Real.sin t) ≤ 1 * (v - u) := by
      rw [← cInt_const u v 1]
      exact cInt_mono huv (Real.continuous_sin.neg).continuousOn continuousOn_const
        (fun t _ => by linarith [Real.neg_one_le_sin t])
    have hlo : (-1 : ℝ) * (v - u) ≤ cInt u v (fun t => -Real.sin t) := by
      rw [← cInt_const u v (-1)]
      exact cInt_mono huv continuousOn_const (Real.continuous_sin.neg).continuousOn
        (fun t _ => by linarith [Real.sin_le_one t])
    rw [hd, abs_le]; constructor <;> linarith
  rcases le_total y x with hyx | hxy
  · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]; exact hle y x hyx
  · rw [abs_sub_comm, abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)]; exact hle x y hxy

private lemma three_le_pi : (3 : ℝ) ≤ Real.pi := by
  have h := abs_sin_sub_sin_le_abs (Real.pi / 6) 0
  rw [Real.sin_pi_div_six, Real.sin_zero, sub_zero, sub_zero,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
    abs_of_pos (by positivity [Real.pi_pos] : (0 : ℝ) < Real.pi / 6)] at h
  linarith

private lemma half_delta_le_sin_on_collar {δ φ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 4)
    (hφ_lo : δ ≤ φ) (hφ_hi : φ ≤ Real.pi - δ) :
    (1 / 2 : ℝ) * δ ≤ Real.sin φ := by
  have hpi : (3 : ℝ) ≤ Real.pi := three_le_pi
  by_cases h1 : φ ≤ Real.pi / 3
  · have := half_mul_le_sin (le_trans hδ0 hφ_lo) h1
    linarith
  · rw [not_le] at h1
    by_cases h2 : Real.pi - φ ≤ Real.pi / 3
    · have := half_mul_le_sin (by linarith) h2
      rw [Real.sin_pi_sub] at this
      linarith
    · rw [not_le] at h2
      have hmid : Real.sin (Real.pi / 3) ≤ Real.sin φ := by
        by_cases hhalf : φ ≤ Real.pi / 2
        · have hd : Real.sin φ - Real.sin (Real.pi / 3) = cInt (Real.pi / 3) φ Real.cos :=
            (cInt_deriv_eq_sub (le_of_lt h1) Real.continuous_cos.continuousOn
              (fun t _ => Real.hasDerivAt_sin t)).symm
          have hnn : 0 ≤ cInt (Real.pi / 3) φ Real.cos :=
            cInt_nonneg (le_of_lt h1) Real.continuous_cos.continuousOn
              (fun t ht => Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1], le_trans ht.2 hhalf⟩)
          linarith
        · rw [not_le] at hhalf
          have hd : Real.sin (Real.pi - φ) - Real.sin (Real.pi / 3) =
              cInt (Real.pi / 3) (Real.pi - φ) Real.cos :=
            (cInt_deriv_eq_sub (le_of_lt h2) Real.continuous_cos.continuousOn
              (fun t _ => Real.hasDerivAt_sin t)).symm
          have hnn : 0 ≤ cInt (Real.pi / 3) (Real.pi - φ) Real.cos :=
            cInt_nonneg (le_of_lt h2) Real.continuous_cos.continuousOn
              (fun t ht => Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1], by linarith [ht.2]⟩)
          rw [Real.sin_pi_sub] at hd
          linarith
      have hsin_pi3 : Real.pi / 3 / 2 ≤ Real.sin (Real.pi / 3) :=
        half_mul_le_sin (by linarith) (le_refl _)
      linarith

/-- Polynomial metric-ball lower bound for `sphereRiemannianIntegral n` on `UnitSphere (n + 1)`:
    for every `n : ℕ`, there exist constants `C_n > 0` and `K_n : ℕ` (`1 ≤ K_n`) depending ONLY
    on the dimension `n` such that every continuous `g ≥ 0` on `S^{n+1}` satisfying `g ≥ c` on the
    Euclidean ball `{p ∈ S^{n+1} | |p - p₀|² ≤ ρ²}` (`0 < ρ ≤ 1`, `0 ≤ c`) obeys
    `C_n * c * ρ^{K_n} ≤ ∫_{S^{n+1}} g dσ`. -/
theorem sphereRiemannianIntegral_ball_lower_bound (n : ℕ) :
    ∃ (C : ℝ) (K : ℕ), 0 < C ∧ 1 ≤ K ∧
      ∀ (p₀ : UnitSphere (n + 1)) {ρ c : ℝ} (_hρ0 : 0 < ρ) (_hρ1 : ρ ≤ 1) (_hc : 0 ≤ c)
        {g : UnitSphere (n + 1) → ℝ} (hg : Continuous g)
        (_hnn : ∀ p : UnitSphere (n + 1), 0 ≤ g p)
        (_hball : ∀ p : UnitSphere (n + 1),
          vecNormSq (fun i => p.1 i - p₀.1 i) ≤ ρ ^ 2 → c ≤ g p),
        C * c * ρ ^ K ≤ (sphereRiemannianIntegral n).eval g hg := by
  induction n with
  | zero =>
      refine ⟨1 / 4, 1, by norm_num, le_refl 1, ?_⟩
      intro p₀ ρ c hρ0 hρ1 hc g hg hnn hball
      obtain ⟨θ₀, hθ₀_mem, hθ₀_eq⟩ := exists_circleParam_eq p₀
      have hθ₀_lo : 0 ≤ θ₀ := hθ₀_mem.1
      have hθ₀_hi : θ₀ ≤ 2 * Real.pi := hθ₀_mem.2
      have hpi : (3 : ℝ) ≤ Real.pi := three_le_pi
      have hdist_θ : ∀ θ : ℝ, |θ - θ₀| ≤ ρ / 2 →
          vecNormSq (fun i : Fin 2 => (circleParam θ).1 i - p₀.1 i) ≤ ρ ^ 2 := by
        intro θ hθ
        rw [← hθ₀_eq]
        unfold vecNormSq
        rw [Fin.sum_univ_two]
        have hc0 : ∀ s : ℝ, (circleParam s).1 0 = Real.cos s := fun _ => rfl
        have hc1 : ∀ s : ℝ, (circleParam s).1 1 = Real.sin s := fun _ => rfl
        dsimp only
        rw [hc0 θ, hc0 θ₀, hc1 θ, hc1 θ₀]
        have h1sq : (Real.cos θ - Real.cos θ₀) ^ 2 ≤ (ρ / 2) ^ 2 := by
          have := le_trans (abs_cos_sub_cos_le_abs θ θ₀) hθ
          nlinarith [sq_abs (Real.cos θ - Real.cos θ₀), abs_nonneg (Real.cos θ - Real.cos θ₀)]
        have h2sq : (Real.sin θ - Real.sin θ₀) ^ 2 ≤ (ρ / 2) ^ 2 := by
          have := le_trans (abs_sin_sub_sin_le_abs θ θ₀) hθ
          nlinarith [sq_abs (Real.sin θ - Real.sin θ₀), abs_nonneg (Real.sin θ - Real.sin θ₀)]
        nlinarith
      let f : ℝ → ℝ := fun θ => g (circleParam θ)
      have hf_cont : Continuous f := hg.comp continuous_circleParam
      change (1 / 4 : ℝ) * c * ρ ^ 1 ≤ cInt 0 (2 * Real.pi) f
      by_cases hroom : θ₀ + ρ / 2 ≤ 2 * Real.pi
      · have hsub := cInt_subinterval_lower_bound hθ₀_lo (by linarith) hroom hc
          hf_cont.continuousOn (fun t _ => hnn (circleParam t))
          (fun t ht => hball (circleParam t) (hdist_θ t (by rw [abs_le]; constructor <;> linarith [ht.1, ht.2])))
        linarith
      · rw [not_le] at hroom
        have hlo : 0 ≤ θ₀ - ρ / 2 := by linarith
        have hsub := cInt_subinterval_lower_bound hlo (by linarith) hθ₀_hi hc
          hf_cont.continuousOn (fun t _ => hnn (circleParam t))
          (fun t ht => hball (circleParam t) (hdist_θ t (by rw [abs_le]; constructor <;> linarith [ht.1, ht.2])))
        linarith
  | succ n ih =>
      rcases ih with ⟨Cn, Kn, hCn_pos, hKn1, hIH⟩
      refine ⟨Cn / (8 * (8 : ℝ) ^ (n + 1) * (2 : ℝ) ^ Kn), Kn + n + 2, by positivity, by omega, ?_⟩
      intro p₀ ρ c hρ0 hρ1 hc g hg hnn hball
      let z₀ : ℝ := p₀.1 0
      let w₀ : Fin (n + 2) → ℝ := fun j => p₀.1 j.succ
      have hnorm : z₀ ^ 2 + vecNormSq w₀ = 1 := by
        have h1 := p₀.2; unfold vecNormSq at h1 ⊢
        rw [Fin.sum_univ_succ] at h1; exact h1
      have hw_nn : 0 ≤ vecNormSq w₀ :=
        Finset.sum_nonneg (fun j _ => sq_nonneg (w₀ j))
      have hz_le : -1 ≤ z₀ ∧ z₀ ≤ 1 := by
        constructor <;> nlinarith
      let φ₀ : ℝ := Real.arccos z₀
      have hφ₀_lo : 0 ≤ φ₀ := Real.arccos_nonneg z₀
      have hφ₀_hi : φ₀ ≤ Real.pi := Real.arccos_le_pi z₀
      have hcos_φ₀ : Real.cos φ₀ = z₀ := Real.cos_arccos hz_le.1 hz_le.2
      have hsin_φ₀ : Real.sin φ₀ = Real.sqrt (vecNormSq w₀) := by
        dsimp [φ₀]; rw [Real.sin_arccos]
        congr 1; linarith
      let ω₀ : UnitSphere (n + 1) :=
        if hw_pos : 0 < vecNormSq w₀ then
          ⟨fun j => w₀ j / Real.sqrt (vecNormSq w₀), by
            change (∑ j : Fin (n + 2), (w₀ j / Real.sqrt (vecNormSq w₀)) ^ 2) = 1
            have hsq : (Real.sqrt (vecNormSq w₀)) ^ 2 = vecNormSq w₀ :=
              Real.sq_sqrt (le_of_lt hw_pos)
            have hp : ∀ j : Fin (n + 2),
                (w₀ j / Real.sqrt (vecNormSq w₀)) ^ 2 = (w₀ j) ^ 2 * (vecNormSq w₀)⁻¹ := by
              intro j; rw [div_pow, hsq, div_eq_mul_inv]
            simp_rw [hp, ← Finset.sum_mul]
            exact mul_inv_cancel₀ (ne_of_gt hw_pos)⟩
        else
          unitSphereNorthPole (n + 1)
      have hsin_ω₀ : ∀ j : Fin (n + 2), Real.sin φ₀ * ω₀.1 j = w₀ j := by
        intro j; rw [hsin_φ₀]; dsimp [ω₀]
        split_ifs with hw_pos
        · exact mul_div_cancel₀ (w₀ j) (ne_of_gt (Real.sqrt_pos.mpr hw_pos))
        · have hw0 : vecNormSq w₀ = 0 := le_antisymm (not_lt.mp hw_pos) hw_nn
          have hj0 : (w₀ j) ^ 2 ≤ 0 := by
            have hle : (w₀ j) ^ 2 ≤ vecNormSq w₀ :=
              Finset.single_le_sum (fun k _ => sq_nonneg (w₀ k)) (Finset.mem_univ j)
            linarith
          have hj_eq : w₀ j = 0 := by nlinarith [sq_nonneg (w₀ j)]
          rw [hw0, Real.sqrt_zero, zero_mul, hj_eq]
      have hdist_susp : ∀ (φ : ℝ) (ω : UnitSphere (n + 1)),
          0 ≤ φ → φ ≤ Real.pi → |φ - φ₀| ≤ ρ / 2 →
          vecNormSq (fun j => ω.1 j - ω₀.1 j) ≤ (ρ / 2) ^ 2 →
          vecNormSq (fun i => (sphereSusp n φ ω).1 i - p₀.1 i) ≤ ρ ^ 2 := by
        intro φ ω hφ0 hφpi hφd hωd
        unfold vecNormSq at hωd ⊢
        rw [Fin.sum_univ_succ]
        have h0 : (sphereSusp n φ ω).1 0 - p₀.1 0 = Real.cos φ - Real.cos φ₀ := by
          change Real.cos φ - z₀ = _; rw [hcos_φ₀]
        have hsucc : ∀ j : Fin (n + 2),
            (sphereSusp n φ ω).1 j.succ - p₀.1 j.succ =
              Real.sin φ * ω.1 j - Real.sin φ₀ * ω₀.1 j := by
          intro j; change Real.sin φ * ω.1 j - w₀ j = _; rw [← hsin_ω₀ j]
        dsimp only
        rw [h0]; simp_rw [hsucc]
        have hω_sq : (∑ j : Fin (n + 2), (ω.1 j) ^ 2) = 1 := ω.2
        have hω₀_sq : (∑ j : Fin (n + 2), (ω₀.1 j) ^ 2) = 1 := ω₀.2
        have halg :
            (Real.cos φ - Real.cos φ₀) ^ 2 +
              (∑ j : Fin (n + 2), (Real.sin φ * ω.1 j - Real.sin φ₀ * ω₀.1 j) ^ 2) =
            (Real.cos φ - Real.cos φ₀) ^ 2 + (Real.sin φ - Real.sin φ₀) ^ 2 +
              Real.sin φ * Real.sin φ₀ * (∑ j : Fin (n + 2), (ω.1 j - ω₀.1 j) ^ 2) := by
          have hp1 : ∀ j : Fin (n + 2),
              (Real.sin φ * ω.1 j - Real.sin φ₀ * ω₀.1 j) ^ 2 =
                (Real.sin φ) ^ 2 * (ω.1 j) ^ 2 -
                  2 * Real.sin φ * Real.sin φ₀ * (ω.1 j * ω₀.1 j) +
                  (Real.sin φ₀) ^ 2 * (ω₀.1 j) ^ 2 := fun _ => by ring
          have hp2 : ∀ j : Fin (n + 2),
              (ω.1 j - ω₀.1 j) ^ 2 =
                (ω.1 j) ^ 2 - 2 * (ω.1 j * ω₀.1 j) + (ω₀.1 j) ^ 2 := fun _ => by ring
          simp_rw [hp1, hp2, Finset.sum_add_distrib, Finset.sum_sub_distrib,
            ← Finset.mul_sum, hω_sq, hω₀_sq]
          have hc1 := Real.cos_sq_add_sin_sq φ
          have hc2 := Real.cos_sq_add_sin_sq φ₀
          linarith
        rw [halg]
        have hsin_prod : 0 ≤ Real.sin φ * Real.sin φ₀ ∧ Real.sin φ * Real.sin φ₀ ≤ 1 := by
          have hs1 : 0 ≤ Real.sin φ := Real.sin_nonneg_of_nonneg_of_le_pi hφ0 hφpi
          have hs2 : 0 ≤ Real.sin φ₀ := Real.sin_nonneg_of_nonneg_of_le_pi hφ₀_lo hφ₀_hi
          exact ⟨mul_nonneg hs1 hs2,
            by nlinarith [Real.sin_le_one φ, Real.sin_le_one φ₀]⟩
        have hc_sq : (Real.cos φ - Real.cos φ₀) ^ 2 ≤ (ρ / 2) ^ 2 := by
          have := le_trans (abs_cos_sub_cos_le_abs φ φ₀) hφd
          nlinarith [sq_abs (Real.cos φ - Real.cos φ₀), abs_nonneg (Real.cos φ - Real.cos φ₀)]
        have hs_sq : (Real.sin φ - Real.sin φ₀) ^ 2 ≤ (ρ / 2) ^ 2 := by
          have := le_trans (abs_sin_sub_sin_le_abs φ φ₀) hφd
          nlinarith [sq_abs (Real.sin φ - Real.sin φ₀), abs_nonneg (Real.sin φ - Real.sin φ₀)]
        have hprod_le :
            Real.sin φ * Real.sin φ₀ * (∑ j : Fin (n + 2), (ω.1 j - ω₀.1 j) ^ 2) ≤ (ρ / 2) ^ 2 := by
          have hsum_nn : 0 ≤ ∑ j : Fin (n + 2), (ω.1 j - ω₀.1 j) ^ 2 :=
            Finset.sum_nonneg (fun j _ => sq_nonneg _)
          nlinarith [hsin_prod.1, hsin_prod.2, hωd]
        nlinarith
      let δ : ℝ := ρ / 4
      have hδ_pos : 0 < δ := by dsimp [δ]; linarith
      have hδ1 : δ ≤ 1 / 4 := by dsimp [δ]; linarith
      let slice : ℝ → ℝ := fun φ =>
        (Real.sin φ) ^ (n + 1) *
          (sphereRiemannianIntegral n).eval (fun ω => g (sphereSusp n φ ω))
            (continuous_sphereSusp_slice n hg φ)
      have hslice_cont : Continuous slice := by
        dsimp [slice]
        exact pcont_mul ((Real.continuous_sin).pow (n + 1))
          (continuous_sphereSusp_integral n (sphereRiemannianIntegral n) hg)
      have hslice_nn : ∀ φ ∈ Set.Icc 0 Real.pi, 0 ≤ slice φ := by
        intro φ hφ; dsimp [slice]
        exact mul_nonneg (pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hφ.1 hφ.2) (n + 1))
          ((sphereRiemannianIntegral n).nonneg_of_pointwise _ _ (fun ω => hnn _))
      let c_slice : ℝ := (ρ / 8) ^ (n + 1) * (Cn * c * (ρ / 2) ^ Kn)
      have hc_slice_nn : 0 ≤ c_slice := by dsimp [c_slice]; positivity
      have hslice_collar : ∀ φ : ℝ,
          δ ≤ φ → φ ≤ Real.pi - δ → |φ - φ₀| ≤ ρ / 2 →
          c_slice ≤ slice φ := by
        intro φ hφ_lo hφ_hi hφd
        have hφ0 : 0 ≤ φ := le_trans (le_of_lt hδ_pos) hφ_lo
        have hφpi : φ ≤ Real.pi := by linarith
        have hsin_lo : ρ / 8 ≤ Real.sin φ := by
          have := half_delta_le_sin_on_collar (le_of_lt hδ_pos) hδ1 hφ_lo hφ_hi
          dsimp [δ] at this; linarith
        have hpow_lo : (ρ / 8) ^ (n + 1) ≤ (Real.sin φ) ^ (n + 1) :=
          pow_le_pow_left₀ (by positivity) hsin_lo (n + 1)
        have hω_int : Cn * c * (ρ / 2) ^ Kn ≤
            (sphereRiemannianIntegral n).eval (fun ω => g (sphereSusp n φ ω))
              (continuous_sphereSusp_slice n hg φ) :=
          hIH ω₀ (by linarith) (by linarith) hc _
            (fun ω => hnn _)
            (fun ω hω => hball _ (hdist_susp φ ω hφ0 hφpi hφd hω))
        dsimp [slice, c_slice]
        exact mul_le_mul hpow_lo hω_int (by positivity)
          (pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hφ0 hφpi) (n + 1))
      have heval_step : (sphereRiemannianIntegral (n + 1)).eval g hg = cInt 0 Real.pi slice := by
        change (sphereSuspIntegralStep n (sphereRiemannianIntegral n)).eval g hg = _
        rfl
      rw [heval_step]
      have hpi : (3 : ℝ) ≤ Real.pi := three_le_pi
      have halg_end :
          (1 / 2 : ℝ) * c_slice * δ =
            Cn / (8 * (8 : ℝ) ^ (n + 1) * (2 : ℝ) ^ Kn) * c * ρ ^ (Kn + n + 2) := by
        dsimp [c_slice, δ]
        rw [div_pow, div_pow]
        have h8 : (8 : ℝ) ^ (n + 1) ≠ 0 := by positivity
        have h2 : (2 : ℝ) ^ Kn ≠ 0 := by positivity
        have hp : ρ ^ (Kn + n + 2) = ρ ^ (n + 1) * ρ ^ Kn * ρ := by
          rw [show Kn + n + 2 = (n + 1) + Kn + 1 by omega, pow_add, pow_add, pow_one]
        rw [hp]
        field_simp [h8, h2]
        ring
      by_cases hhalf : φ₀ ≤ Real.pi / 2
      · have hau : 0 ≤ φ₀ + δ := by linarith
        have huv : φ₀ + δ < φ₀ + 2 * δ := by linarith
        have hvb : φ₀ + 2 * δ ≤ Real.pi := by dsimp [δ]; linarith
        have hsub := cInt_subinterval_lower_bound hau huv hvb hc_slice_nn
          hslice_cont.continuousOn hslice_nn
          (fun φ hφ => hslice_collar φ (by linarith [hφ.1]) (by dsimp [δ] at *; linarith [hφ.2])
            (by rw [abs_le]; dsimp [δ] at *; constructor <;> linarith [hφ.1, hφ.2]))
        have hlen : (φ₀ + 2 * δ) - (φ₀ + δ) = δ := by ring
        rw [hlen, halg_end] at hsub
        exact hsub
      · rw [not_le] at hhalf
        have hau : 0 ≤ φ₀ - 2 * δ := by dsimp [δ] at *; linarith
        have huv : φ₀ - 2 * δ < φ₀ - δ := by linarith
        have hvb : φ₀ - δ ≤ Real.pi := by linarith
        have hsub := cInt_subinterval_lower_bound hau huv hvb hc_slice_nn
          hslice_cont.continuousOn hslice_nn
          (fun φ hφ => hslice_collar φ (by dsimp [δ] at *; linarith [hφ.1]) (by linarith [hφ.2])
            (by rw [abs_le]; dsimp [δ] at *; constructor <;> linarith [hφ.1, hφ.2]))
        have hlen : (φ₀ - δ) - (φ₀ - 2 * δ) = δ := by ring
        rw [hlen, halg_end] at hsub
        exact hsub

private lemma sum_ite_eq_fn {n : ℕ} (i₀ : Fin n) (f : Fin n → ℝ) :
    (∑ i : Fin n, if i = i₀ then f i else 0) = f i₀ := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
  have hoff : ∑ i ∈ Finset.univ.erase i₀, (if i = i₀ then f i else 0) = 0 :=
    Finset.sum_eq_zero (fun i hi => by simp [Finset.ne_of_mem_erase hi])
  rw [hoff, add_zero]; simp

/-- Helper unpacking `ambientSphereGradDeriv` into explicit sums. -/
private lemma ambientSphereGradDeriv_eq {m : ℕ}
    (Phi : TwiceDiffAmbientFunction (m + 2))
    (x : Fin (m + 2) → ℝ) (a b : Fin (m + 2)) :
    ambientSphereGradDeriv Phi x a b =
      Phi.hess x a b -
        ((∑ k : Fin (m + 2), Phi.hess x k b * x k) + Phi.grad x b) * x a -
        (if a = b then (∑ k : Fin (m + 2), Phi.grad x k * x k) else 0) := by
  unfold ambientSphereGradDeriv
  have hsum : (∑ r : Fin (m + 2), (Phi.hess x r b * x r +
      Phi.grad x r * if b = r then 1 else 0)) =
      (∑ k : Fin (m + 2), Phi.hess x k b * x k) + Phi.grad x b := by
    have hp : ∀ r : Fin (m + 2),
        Phi.hess x r b * x r + Phi.grad x r * (if b = r then (1 : ℝ) else 0) =
          Phi.hess x r b * x r + (if r = b then Phi.grad x r else 0) := by
      intro r; by_cases hr : r = b
      · subst hr; simp
      · have hbr : b ≠ r := Ne.symm hr; simp [hr, hbr]
    simp_rw [hp, Finset.sum_add_distrib, sum_ite_eq_fn b (Phi.grad x)]
  rw [hsum]
  by_cases hab : a = b
  · subst hab; simp; ring
  · have hba : b ≠ a := Ne.symm hab; simp [hab, hba]

/-- **Pointwise Tangential Coarea Divergence Identity on `S^{m+1} ∩ regularOpenSet Φ`**. -/
theorem pointwise_coarea_tangential_div_eq {m : ℕ}
    (Phi : TwiceDiffAmbientFunction (m + 2))
    {x : Fin (m + 2) → ℝ} (hx1 : vecNormSq x = 1)
    (hreg : 0 < vecNormSq (sphereGradientVec Phi x))
    (W : Fin (m + 2) → ℝ) (DW : Fin (m + 2) → Fin (m + 2) → ℝ)
    (chi dchi : ℝ) :
    let sg := sphereGradientVec Phi x
    let dsg := ambientSphereGradDeriv Phi x
    let G := Real.sqrt (vecNormSq sg)
    let dG : Fin (m + 2) → ℝ := fun b =>
      (∑ r : Fin (m + 2), 2 * sg r * dsg r b) / (2 * G)
    let P := tangentialProjectorEntry Phi x
    let dP := ambientProjectorDeriv Phi x
    let V : Fin (m + 2) → ℝ := fun a => ∑ c : Fin (m + 2), P a c * W c
    let DV : Fin (m + 2) → Fin (m + 2) → ℝ :=
      fun a b => ∑ c : Fin (m + 2), (dP a c b * W c + P a c * DW c b)
    let DF : Fin (m + 2) → Fin (m + 2) → ℝ :=
      fun a b => (dchi * Phi.grad x b * G + chi * dG b) * V a + chi * G * DV a b
    (∑ a : Fin (m + 2), ∑ b : Fin (m + 2), DF a b * sphereProj x b a) =
      chi * G * (∑ a : Fin (m + 2), ∑ b : Fin (m + 2), P a b * DV a b) := by
  intro sg dsg G dG P dP V DV DF
  have hG_pos : 0 < G := Real.sqrt_pos.mpr hreg
  have hG_ne : G ≠ 0 := ne_of_gt hG_pos
  have hG_sq : G ^ 2 = vecNormSq sg := Real.sq_sqrt (le_of_lt hreg)
  set nu := sphereUnitNormalVec Phi x
  obtain ⟨hPsym0, hPx0, hPnu0, _, _⟩ := tangentialProjector_basic_props Phi hx1 hreg
  have hPsym : ∀ i j : Fin (m + 2), P i j = P j i := hPsym0
  have hPx : ∀ i : Fin (m + 2), (∑ j : Fin (m + 2), P i j * x j) = 0 := hPx0
  have hPnu : ∀ i : Fin (m + 2), (∑ j : Fin (m + 2), P i j * nu j) = 0 := hPnu0
  have hnu_x : (∑ a : Fin (m + 2), nu a * x a) = 0 :=
    (sphereUnitNormal_normSq_and_orth Phi hx1 hreg).2
  have hnu_norm : vecNormSq nu = 1 :=
    (sphereUnitNormal_normSq_and_orth Phi hx1 hreg).1
  have hVx : (∑ a : Fin (m + 2), V a * x a) = 0 := by
    dsimp [V]; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    have hp : ∀ c : Fin (m + 2), (∑ a : Fin (m + 2), P a c * W c * x a) =
        W c * (∑ a : Fin (m + 2), P c a * x a) := fun c => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun a _ => by rw [hPsym a c]; ring)
    simp_rw [hp, hPx, mul_zero, Finset.sum_const_zero]
  have hVnu : (∑ a : Fin (m + 2), V a * nu a) = 0 := by
    dsimp [V]; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    have hp : ∀ c : Fin (m + 2), (∑ a : Fin (m + 2), P a c * W c * nu a) =
        W c * (∑ a : Fin (m + 2), P c a * nu a) := fun c => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun a _ => by rw [hPsym a c]; ring)
    simp_rw [hp, hPnu, mul_zero, Finset.sum_const_zero]
  have hVsg : (∑ a : Fin (m + 2), V a * sg a) = 0 := by
    have hsg_eq : ∀ a : Fin (m + 2), sg a = G * nu a := by
      intro a; dsimp [nu]; unfold sphereUnitNormalVec
      exact (mul_div_cancel₀ _ hG_ne).symm
    simp_rw [hsg_eq]
    have : (∑ a : Fin (m + 2), V a * (G * nu a)) = G * (∑ a : Fin (m + 2), V a * nu a) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [this, hVnu, mul_zero]
  have hS_decomp : ∀ b a : Fin (m + 2), sphereProj x b a = P b a + nu b * nu a := by
    intro b a; dsimp [P, nu]; unfold sphereProj tangentialProjectorEntry; ring
  have hproj_grad :
      ∀ a : Fin (m + 2),
        (∑ b : Fin (m + 2), Phi.grad x b * sphereProj x b a) = sg a := by
    intro a
    dsimp [sg]; unfold sphereProj sphereGradientVec
    have hp : ∀ b : Fin (m + 2),
        Phi.grad x b * ((if b = a then (1 : ℝ) else 0) - x b * x a) =
          (if b = a then Phi.grad x a else 0) - (Phi.grad x b * x b) * x a := by
      intro b; by_cases hba : b = a
      · subst hba; simp; ring
      · simp [hba]; ring
    simp_rw [hp, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_ite_eq_val a (Phi.grad x a)]
  have hterm_dchi :
      (∑ a : Fin (m + 2), ∑ b : Fin (m + 2),
        (dchi * Phi.grad x b * G * V a) * sphereProj x b a) = 0 := by
    have ha : ∀ a : Fin (m + 2),
        (∑ b : Fin (m + 2), (dchi * Phi.grad x b * G * V a) * sphereProj x b a) =
          dchi * G * (V a * (∑ b : Fin (m + 2), Phi.grad x b * sphereProj x b a)) := by
      intro a; rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun b _ => by ring)
    simp_rw [ha, hproj_grad, ← Finset.mul_sum, hVsg, mul_zero]
  have hterm_dG :
      (∑ a : Fin (m + 2), ∑ b : Fin (m + 2),
        (chi * dG b * V a) * sphereProj x b a) =
        chi * (∑ a : Fin (m + 2), V a * dG a) := by
    have hproj_V : ∀ b : Fin (m + 2),
        (∑ a : Fin (m + 2), V a * sphereProj x b a) = V b := by
      intro b; unfold sphereProj
      have hp : ∀ a : Fin (m + 2),
          V a * ((if b = a then (1 : ℝ) else 0) - x b * x a) =
            (if a = b then V b else 0) - x b * (V a * x a) := by
        intro a; by_cases hab : a = b
        · subst hab; simp; ring
        · have hba : b ≠ a := Ne.symm hab; simp [hab, hba]; ring
      simp_rw [hp, Finset.sum_sub_distrib, ← Finset.mul_sum, hVx, sum_ite_eq_val b (V b)]
      ring
    rw [Finset.sum_comm]
    have hb : ∀ b : Fin (m + 2),
        (∑ a : Fin (m + 2), (chi * dG b * V a) * sphereProj x b a) =
          chi * (dG b * (∑ a : Fin (m + 2), V a * sphereProj x b a)) := by
      intro b; rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun a _ => by ring)
    simp_rw [hb, hproj_V, ← Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl (fun b _ => mul_comm _ _)
  -- Note the off-sphere radial term in `∑ a, dnu a b * x a` is `-nu b - (2 * (grad · x) / G) * x b`,
  -- which vanishes when contracted with `nu b` (`∑ b, x b * nu b = 0`)!
  have hd_orth_nu :
      (∑ b : Fin (m + 2), (∑ a : Fin (m + 2), ambientUnitNormalDeriv Phi x a b * V a) * nu b) +
        (∑ b : Fin (m + 2), (∑ a : Fin (m + 2), nu a * DV a b) * nu b) = 0 := by
    have hdG_eq : ∀ b : Fin (m + 2), dG b = (∑ r : Fin (m + 2), sg r * dsg r b) / G := by
      intro b; dsimp [dG]
      have h2 : (∑ r : Fin (m + 2), 2 * sg r * dsg r b) =
          2 * (∑ r : Fin (m + 2), sg r * dsg r b) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
      rw [h2, mul_div_mul_left _ _ (by norm_num)]
    have hdnu_def : ∀ a b : Fin (m + 2),
        ambientUnitNormalDeriv Phi x a b = (dsg a b * G - sg a * dG b) / G ^ 2 := fun _ _ => rfl
    have hnu_norm_d :
        ∀ b : Fin (m + 2), (∑ a : Fin (m + 2), nu a * ambientUnitNormalDeriv Phi x a b) = 0 := by
      intro b
      have hterm : ∀ a : Fin (m + 2),
          nu a * ambientUnitNormalDeriv Phi x a b =
            (sg a * dsg a b) * (G ^ 2)⁻¹ - (sg a) ^ 2 * (dG b * (G ^ 3)⁻¹) := by
        intro a; rw [hdnu_def a b]; dsimp [nu]; unfold sphereUnitNormalVec
        change (sg a / G) * ((dsg a b * G - sg a * dG b) / G ^ 2) = _
        field_simp [hG_ne]
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul]
      change (∑ a, sg a * dsg a b) * (G ^ 2)⁻¹ - vecNormSq sg * (dG b * (G ^ 3)⁻¹) = 0
      rw [← hG_sq, hdG_eq b]; field_simp [hG_ne]; ring
    have hnu_P : ∀ c : Fin (m + 2), (∑ a : Fin (m + 2), nu a * P a c) = 0 := by
      intro c
      have : (∑ a : Fin (m + 2), nu a * P a c) = ∑ a : Fin (m + 2), P c a * nu a :=
        Finset.sum_congr rfl (fun a _ => by rw [hPsym a c]; ring)
      rw [this, hPnu c]
    have hnu_dP :
        ∀ c b : Fin (m + 2),
          (∑ a : Fin (m + 2), nu a * dP a c b) =
            -(x c * nu b) - ambientUnitNormalDeriv Phi x c b := by
      intro c b
      have hp : ∀ a : Fin (m + 2),
          nu a * dP a c b =
          -((if a = b then x c * nu b else 0) +
            (if c = b then (1 : ℝ) else 0) * (nu a * x a) +
            (nu a * ambientUnitNormalDeriv Phi x a b) * nu c +
            (nu a) ^ 2 * ambientUnitNormalDeriv Phi x c b) := by
        intro a
        change nu a * (0 - ((if b = a then (1 : ℝ) else 0) * x c + x a * (if b = c then 1 else 0)) -
            (ambientUnitNormalDeriv Phi x a b * nu c +
              nu a * ambientUnitNormalDeriv Phi x c b)) = _
        by_cases hab : a = b <;> by_cases hcb : c = b
        · subst hab; subst hcb; simp; ring
        · subst hab; have hac : a ≠ c := Ne.symm hcb; simp [hcb, hac]; ring
        · subst hcb; have hca : c ≠ a := Ne.symm hab; simp [hab, hca]; ring
        · have hba : b ≠ a := Ne.symm hab; have hbc : b ≠ c := Ne.symm hcb
          simp [hab, hba, hcb, hbc]; ring
      simp_rw [hp]
      rw [Finset.sum_neg_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_add_distrib, sum_ite_eq_val b (x c * nu b),
        ← Finset.mul_sum, hnu_x, mul_zero,
        ← Finset.sum_mul, hnu_norm_d b, zero_mul,
        ← Finset.sum_mul]
      have h2 : (∑ a : Fin (m + 2), (nu a) ^ 2) = vecNormSq nu := rfl
      rw [h2, hnu_norm]; ring
    have hnu_DV :
        ∀ b : Fin (m + 2),
          (∑ a : Fin (m + 2), nu a * DV a b) =
            -(nu b * (∑ c : Fin (m + 2), x c * W c)) -
              (∑ c : Fin (m + 2), ambientUnitNormalDeriv Phi x c b * W c) := by
      intro b; dsimp [DV]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      have hc : ∀ c : Fin (m + 2),
          (∑ a : Fin (m + 2), nu a * (dP a c b * W c + P a c * DW c b)) =
            (∑ a : Fin (m + 2), nu a * dP a c b) * W c +
              (∑ a : Fin (m + 2), nu a * P a c) * DW c b := by
        intro c
        have hpt : ∀ a : Fin (m + 2),
            nu a * (dP a c b * W c + P a c * DW c b) =
              (nu a * dP a c b) * W c + (nu a * P a c) * DW c b := fun _ => by ring
        simp_rw [hpt, Finset.sum_add_distrib, ← Finset.sum_mul]
      simp_rw [hc, hnu_P, zero_mul, add_zero, hnu_dP]
      have hp : ∀ c : Fin (m + 2),
          (-(x c * nu b) - ambientUnitNormalDeriv Phi x c b) * W c =
            -(nu b * (x c * W c)) - ambientUnitNormalDeriv Phi x c b * W c :=
        fun _ => by ring
      simp_rw [hp]
      rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
    have hV_exp : ∀ a : Fin (m + 2),
        V a = W a - (∑ c : Fin (m + 2), x c * W c) * x a -
          (∑ c : Fin (m + 2), nu c * W c) * nu a := by
      intro a
      change (∑ c : Fin (m + 2), ((if a = c then (1 : ℝ) else 0) - x a * x c - nu a * nu c) * W c) = _
      have hp : ∀ c : Fin (m + 2),
          ((if a = c then (1 : ℝ) else 0) - x a * x c - nu a * nu c) * W c =
            (if c = a then W a else 0) - x a * (x c * W c) - nu a * (nu c * W c) := by
        intro c; by_cases hac : c = a
        · subst hac; simp; ring
        · have hca : a ≠ c := Ne.symm hac; simp [hac, hca]; ring
      simp_rw [hp]
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, sum_ite_eq_val a (W a),
        ← Finset.mul_sum, ← Finset.mul_sum]
      ring
    have hdnu_x :
        ∀ b : Fin (m + 2),
          (∑ a : Fin (m + 2), ambientUnitNormalDeriv Phi x a b * x a) =
            -nu b - (2 * (∑ k : Fin (m + 2), Phi.grad x k * x k) * G⁻¹) * x b := by
      intro b
      have hsg_x : (∑ a : Fin (m + 2), sg a * x a) = 0 :=
        sphereGradient_dot_self_of_unit Phi hx1
      have hdsg_x : (∑ a : Fin (m + 2), dsg a b * x a) =
          -sg b - 2 * (∑ k : Fin (m + 2), Phi.grad x k * x k) * x b := by
        have hp : ∀ a : Fin (m + 2),
            dsg a b * x a =
              Phi.hess x a b * x a -
                ((∑ k : Fin (m + 2), Phi.hess x k b * x k) + Phi.grad x b) * (x a) ^ 2 -
                (if a = b then (∑ k : Fin (m + 2), Phi.grad x k * x k) * x b else 0) := by
          intro a; dsimp [dsg]; rw [ambientSphereGradDeriv_eq]
          by_cases hab : a = b
          · subst hab; simp; ring
          · simp [hab]; ring
        simp_rw [hp, Finset.sum_sub_distrib, ← Finset.mul_sum,
          sum_ite_eq_val b ((∑ k, Phi.grad x k * x k) * x b)]
        have h1 : (∑ a : Fin (m + 2), (x a) ^ 2) = vecNormSq x := rfl
        rw [h1, hx1]
        dsimp [sg]; unfold sphereGradientVec
        have hsym_sum : (∑ a : Fin (m + 2), Phi.hess x a b * x a) =
            ∑ k : Fin (m + 2), Phi.hess x k b * x k := rfl
        rw [hsym_sum]; ring
      have hterm : ∀ a : Fin (m + 2),
          ambientUnitNormalDeriv Phi x a b * x a =
            (dsg a b * x a) * G⁻¹ - (sg a * x a) * (dG b * (G ^ 2)⁻¹) := by
        intro a; rw [hdnu_def a b]; field_simp [hG_ne]
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, hdsg_x, hsg_x, zero_mul, sub_zero]
      dsimp [nu]; unfold sphereUnitNormalVec
      change (-sg b - 2 * (∑ k, Phi.grad x k * x k) * x b) * G⁻¹ =
        -(sg b / G) - (2 * (∑ k, Phi.grad x k * x k) * G⁻¹) * x b
      rw [div_eq_mul_inv]; ring
    have hdnu_V :
        ∀ b : Fin (m + 2),
          (∑ a : Fin (m + 2), ambientUnitNormalDeriv Phi x a b * V a) =
            (∑ c : Fin (m + 2), ambientUnitNormalDeriv Phi x c b * W c) +
              nu b * (∑ c : Fin (m + 2), x c * W c) +
              ((∑ c : Fin (m + 2), x c * W c) *
                (2 * (∑ k : Fin (m + 2), Phi.grad x k * x k) * G⁻¹)) * x b := by
      intro b; simp_rw [hV_exp]
      have hp : ∀ a : Fin (m + 2),
          ambientUnitNormalDeriv Phi x a b *
            (W a - (∑ c, x c * W c) * x a - (∑ c, nu c * W c) * nu a) =
          ambientUnitNormalDeriv Phi x a b * W a -
            (∑ c, x c * W c) * (ambientUnitNormalDeriv Phi x a b * x a) -
            (∑ c, nu c * W c) * (nu a * ambientUnitNormalDeriv Phi x a b) :=
        fun _ => by ring
      simp_rw [hp, Finset.sum_sub_distrib, ← Finset.mul_sum, hdnu_x b, hnu_norm_d b]; ring
    simp_rw [hdnu_V, hnu_DV, ← Finset.sum_add_distrib]
    have hpt : ∀ b : Fin (m + 2),
        ((∑ c, ambientUnitNormalDeriv Phi x c b * W c) +
            nu b * (∑ c, x c * W c) +
            ((∑ c, x c * W c) * (2 * (∑ k, Phi.grad x k * x k) * G⁻¹)) * x b) * nu b +
          (-(nu b * (∑ c, x c * W c)) - (∑ c, ambientUnitNormalDeriv Phi x c b * W c)) * nu b =
        ((∑ c, x c * W c) * (2 * (∑ k, Phi.grad x k * x k) * G⁻¹)) * (nu b * x b) :=
      fun _ => by ring
    simp_rw [hpt, ← Finset.mul_sum, hnu_x, mul_zero]
  have hdnu_sym :
      G * (∑ b : Fin (m + 2), ∑ a : Fin (m + 2),
        ambientUnitNormalDeriv Phi x a b * V a * nu b) =
      ∑ a : Fin (m + 2), V a * dG a := by
    have hdG_simp : ∀ a : Fin (m + 2),
        dG a = (∑ r : Fin (m + 2), sg r * dsg r a) / G := by
      intro a; dsimp [dG]
      have h2 : (∑ r : Fin (m + 2), 2 * sg r * dsg r a) =
          2 * (∑ r : Fin (m + 2), sg r * dsg r a) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
      rw [h2, mul_div_mul_left _ _ (by norm_num)]
    have h1_full :
        (∑ b : Fin (m + 2), ∑ a : Fin (m + 2), dsg a b * V a * nu b) =
          ∑ a : Fin (m + 2), ∑ b : Fin (m + 2), Phi.hess x a b * V a * nu b := by
      have hb : ∀ b : Fin (m + 2),
          (∑ a : Fin (m + 2), dsg a b * V a * nu b) =
            (∑ a : Fin (m + 2), Phi.hess x a b * V a * nu b) -
              (∑ k, Phi.grad x k * x k) * (V b * nu b) := by
        intro b
        have hp : ∀ a : Fin (m + 2),
            dsg a b * V a * nu b =
              Phi.hess x a b * V a * nu b -
                (((∑ k, Phi.hess x k b * x k) + Phi.grad x b) * nu b) * (V a * x a) -
                (if a = b then (∑ k, Phi.grad x k * x k) * (V b * nu b) else 0) := by
          intro a; dsimp [dsg]; rw [ambientSphereGradDeriv_eq]
          by_cases hab : a = b
          · subst hab; simp; ring
          · simp [hab]; ring
        simp_rw [hp, Finset.sum_sub_distrib, ← Finset.mul_sum, hVx, mul_zero, sub_zero,
          sum_ite_eq_val b ((∑ k, Phi.grad x k * x k) * (V b * nu b))]
      simp_rw [hb, Finset.sum_sub_distrib, ← Finset.mul_sum, hVnu, mul_zero, sub_zero]
      exact Finset.sum_comm
    have h2_full :
        (∑ a : Fin (m + 2), V a * (∑ r : Fin (m + 2), nu r * dsg r a)) =
          ∑ a : Fin (m + 2), ∑ r : Fin (m + 2), Phi.hess x r a * V a * nu r := by
      have ha : ∀ a : Fin (m + 2),
          V a * (∑ r : Fin (m + 2), nu r * dsg r a) =
            (∑ r : Fin (m + 2), Phi.hess x r a * V a * nu r) -
              (∑ k, Phi.grad x k * x k) * (V a * nu a) := by
        intro a; rw [Finset.mul_sum]
        have hp : ∀ r : Fin (m + 2),
            V a * (nu r * dsg r a) =
              Phi.hess x r a * V a * nu r -
                (((∑ k, Phi.hess x k a * x k) + Phi.grad x a) * V a) * (nu r * x r) -
                (if r = a then (∑ k, Phi.grad x k * x k) * (V a * nu a) else 0) := by
          intro r; dsimp [dsg]; rw [ambientSphereGradDeriv_eq]
          by_cases hra : r = a
          · subst hra; simp; ring
          · simp [hra]; ring
        simp_rw [hp, Finset.sum_sub_distrib, ← Finset.mul_sum, hnu_x, mul_zero, sub_zero,
          sum_ite_eq_val a ((∑ k, Phi.grad x k * x k) * (V a * nu a))]
      simp_rw [ha, Finset.sum_sub_distrib, ← Finset.mul_sum, hVnu, mul_zero, sub_zero]
    have hV_dsg_nu :
        (∑ b : Fin (m + 2), ∑ a : Fin (m + 2), dsg a b * V a * nu b) =
          (∑ a : Fin (m + 2), V a * (∑ r : Fin (m + 2), nu r * dsg r a)) := by
      rw [h1_full, h2_full]
      exact Finset.sum_congr rfl (fun a _ =>
        Finset.sum_congr rfl (fun b _ => by rw [Phi.hess_symm x a b]))
    have hdnu_V_term :
        ∀ b : Fin (m + 2),
          (∑ a : Fin (m + 2), ambientUnitNormalDeriv Phi x a b * V a * nu b) =
            (1 / G) * (∑ a : Fin (m + 2), dsg a b * V a * nu b) := by
      intro b
      have hp : ∀ a : Fin (m + 2),
          ambientUnitNormalDeriv Phi x a b * V a * nu b =
            (1 / G) * (dsg a b * V a * nu b) -
              (dG b * nu b / G ^ 2) * (V a * sg a) := by
        intro a
        have hd : ambientUnitNormalDeriv Phi x a b = (dsg a b * G - sg a * dG b) / G ^ 2 := rfl
        rw [hd]; field_simp [hG_ne]
      simp_rw [hp, Finset.sum_sub_distrib, ← Finset.mul_sum, hVsg, mul_zero, sub_zero]
    simp_rw [hdnu_V_term, ← Finset.mul_sum]
    rw [← mul_assoc, mul_one_div_cancel hG_ne, one_mul, hV_dsg_nu]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [hdG_simp a]
    have hnu_sg : ∀ r : Fin (m + 2), nu r * dsg r a = (sg r * dsg r a) * G⁻¹ := by
      intro r; dsimp [nu]; unfold sphereUnitNormalVec; rw [div_eq_mul_inv]; ring
    simp_rw [hnu_sg, ← Finset.sum_mul, ← div_eq_mul_inv]
  have hDF_split :
      (∑ a : Fin (m + 2), ∑ b : Fin (m + 2), DF a b * sphereProj x b a) =
        (∑ a : Fin (m + 2), ∑ b : Fin (m + 2),
          (dchi * Phi.grad x b * G * V a) * sphereProj x b a) +
        (∑ a : Fin (m + 2), ∑ b : Fin (m + 2),
          (chi * dG b * V a) * sphereProj x b a) +
        chi * G * (∑ a : Fin (m + 2), ∑ b : Fin (m + 2), DV a b * P a b) +
        chi * G * (∑ b : Fin (m + 2), (∑ a : Fin (m + 2), nu a * DV a b) * nu b) := by
    have hpt : ∀ a b : Fin (m + 2),
        DF a b * sphereProj x b a =
          (dchi * Phi.grad x b * G * V a) * sphereProj x b a +
          (chi * dG b * V a) * sphereProj x b a +
          chi * G * (DV a b * P a b) +
          chi * G * (nu a * DV a b * nu b) := by
      intro a b
      have hsp := hS_decomp b a
      dsimp [DF]; rw [hsp, hPsym b a]; ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    congr 1
    exact Finset.sum_congr rfl (fun b _ => (Finset.sum_mul _ _ _).symm)
  rw [hDF_split, hterm_dchi, zero_add, hterm_dG]
  have hnu_DV_sum :
      G * (∑ b : Fin (m + 2), (∑ a : Fin (m + 2), nu a * DV a b) * nu b) =
        -(∑ a : Fin (m + 2), V a * dG a) := by
    have hsum_eq :
        (∑ b : Fin (m + 2), (∑ a : Fin (m + 2), nu a * DV a b) * nu b) =
          -(∑ b : Fin (m + 2), ∑ a : Fin (m + 2),
            ambientUnitNormalDeriv Phi x a b * V a * nu b) := by
      have h1 : (∑ b : Fin (m + 2), (∑ a : Fin (m + 2),
          ambientUnitNormalDeriv Phi x a b * V a) * nu b) =
          ∑ b : Fin (m + 2), ∑ a : Fin (m + 2),
            ambientUnitNormalDeriv Phi x a b * V a * nu b :=
        Finset.sum_congr rfl (fun b _ => Finset.sum_mul _ _ _)
      linarith [hd_orth_nu, h1]
    rw [hsum_eq, mul_neg, hdnu_sym]
  have hcancel :
      chi * (∑ a : Fin (m + 2), V a * dG a) +
        chi * G * (∑ b : Fin (m + 2), (∑ a : Fin (m + 2), nu a * DV a b) * nu b) = 0 := by
    have : chi * G * (∑ b : Fin (m + 2), (∑ a : Fin (m + 2), nu a * DV a b) * nu b) =
        chi * (G * (∑ b : Fin (m + 2), (∑ a : Fin (m + 2), nu a * DV a b) * nu b)) := by ring
    rw [this, hnu_DV_sum]; ring
  have hP_DV :
      (∑ a : Fin (m + 2), ∑ b : Fin (m + 2), DV a b * P a b) =
        ∑ a : Fin (m + 2), ∑ b : Fin (m + 2), P a b * DV a b :=
    Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => mul_comm _ _))
  rw [hP_DV]
  linarith

/-- **Pointwise Equality of Tangential Divergence Under Ambient Tangential Projection on `S`**. -/
theorem pointwise_projected_tangentialDiv_eq_on_carrier {m : ℕ}
    (Phi : TwiceDiffAmbientFunction (m + 2))
    {x : Fin (m + 2) → ℝ} (hx1 : vecNormSq x = 1)
    (hreg : 0 < vecNormSq (sphereGradientVec Phi x))
    (W : Fin (m + 2) → ℝ) (DW : Fin (m + 2) → Fin (m + 2) → ℝ)
    (hW_tan : ∀ a : Fin (m + 2),
      (∑ c : Fin (m + 2), tangentialProjectorEntry Phi x a c * W c) = W a) :
    let P := tangentialProjectorEntry Phi x
    let dP := ambientProjectorDeriv Phi x
    let DV : Fin (m + 2) → Fin (m + 2) → ℝ :=
      fun a b => ∑ c : Fin (m + 2), (dP a c b * W c + P a c * DW c b)
    (∑ a : Fin (m + 2), ∑ b : Fin (m + 2), P a b * DV a b) =
      (∑ a : Fin (m + 2), ∑ b : Fin (m + 2), P a b * DW a b) := by
  intro P dP DV
  set nu := sphereUnitNormalVec Phi x
  obtain ⟨hPsym0, hPx0, hPnu0, hPidem0, _⟩ := tangentialProjector_basic_props Phi hx1 hreg
  have hPsym : ∀ i j : Fin (m + 2), P i j = P j i := hPsym0
  have hPx : ∀ i : Fin (m + 2), (∑ j : Fin (m + 2), P i j * x j) = 0 := hPx0
  have hPnu : ∀ i : Fin (m + 2), (∑ j : Fin (m + 2), P i j * nu j) = 0 := hPnu0
  have hPidem : ∀ i j : Fin (m + 2), (∑ k : Fin (m + 2), P i k * P k j) = P i j := hPidem0
  have hW_tanP : ∀ a : Fin (m + 2), (∑ c : Fin (m + 2), P a c * W c) = W a := hW_tan
  have hWx : (∑ c : Fin (m + 2), x c * W c) = 0 := by
    have hp : ∀ c : Fin (m + 2), x c * W c =
        ∑ a : Fin (m + 2), x c * (P c a * W a) := fun c => by rw [← Finset.mul_sum, hW_tanP c]
    simp_rw [hp]; rw [Finset.sum_comm]
    have ha : ∀ a : Fin (m + 2), (∑ c : Fin (m + 2), x c * (P c a * W a)) =
        W a * (∑ c : Fin (m + 2), P a c * x c) := fun a => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun c _ => by rw [hPsym c a]; ring)
    simp_rw [ha, hPx, mul_zero, Finset.sum_const_zero]
  have hWnu : (∑ c : Fin (m + 2), nu c * W c) = 0 := by
    have hp : ∀ c : Fin (m + 2), nu c * W c =
        ∑ a : Fin (m + 2), nu c * (P c a * W a) := fun c => by rw [← Finset.mul_sum, hW_tanP c]
    simp_rw [hp]; rw [Finset.sum_comm]
    have ha : ∀ a : Fin (m + 2), (∑ c : Fin (m + 2), nu c * (P c a * W a)) =
        W a * (∑ c : Fin (m + 2), P a c * nu c) := fun a => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun c _ => by rw [hPsym c a]; ring)
    simp_rw [ha, hPnu, mul_zero, Finset.sum_const_zero]
  dsimp [DV]
  have hsplit :
      (∑ a : Fin (m + 2), ∑ b : Fin (m + 2),
        P a b * (∑ c : Fin (m + 2), (dP a c b * W c + P a c * DW c b))) =
      (∑ c : Fin (m + 2), W c * (∑ a : Fin (m + 2), ∑ b : Fin (m + 2), dP a c b * P b a)) +
      (∑ c : Fin (m + 2), ∑ b : Fin (m + 2),
        (∑ a : Fin (m + 2), P c a * P a b) * DW c b) := by
    trans (∑ a : Fin (m + 2), ∑ b : Fin (m + 2), ∑ c : Fin (m + 2),
        (W c * (dP a c b * P b a) + (P c a * P a b) * DW c b))
    · refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun c _ => by rw [hPsym a b, hPsym a c]; ring)
    · simp_rw [Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_comm]
        conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun c _ => ?_)
        simp_rw [← Finset.mul_sum]
        congr 1
        exact Finset.sum_comm
      · rw [Finset.sum_comm]
        conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun b _ => ?_))
        rw [Finset.sum_mul]
  rw [hsplit]
  simp_rw [hPidem]
  have hdP_sum :
      (∑ c : Fin (m + 2), W c * (∑ a : Fin (m + 2), ∑ b : Fin (m + 2), dP a c b * P b a)) = 0 := by
    have hpt : ∀ a c : Fin (m + 2),
        (∑ b : Fin (m + 2), dP a c b * P b a) =
          -(P a a * x c + x a * P c a) +
            (shapeOperatorEntry Phi x a a * nu c + nu a * shapeOperatorEntry Phi x c a) :=
      fun a c => projectorDeriv_tangential_contraction Phi hx1 hreg a c a
    simp_rw [hpt]
    have hxP : ∀ c : Fin (m + 2), (∑ a : Fin (m + 2), x a * P c a) = 0 := fun c => by
      have : (∑ a : Fin (m + 2), x a * P c a) = ∑ a : Fin (m + 2), P c a * x a :=
        Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
      rw [this, hPx c]
    have hnuA : ∀ c : Fin (m + 2),
        (∑ a : Fin (m + 2), nu a * shapeOperatorEntry Phi x c a) = 0 := by
      intro c
      let G := Real.sqrt (vecNormSq (sphereGradientVec Phi x))
      let rad := ∑ k : Fin (m + 2), Phi.grad x k * x k
      have hp : ∀ a : Fin (m + 2),
          nu a * shapeOperatorEntry Phi x c a =
            (-(∑ k : Fin (m + 2), ∑ l : Fin (m + 2),
                (P c k * Phi.hess x k l) * (P l a * nu a)) +
              rad * (P c a * nu a)) * G⁻¹ := by
        intro a
        change nu a * ((-(∑ k, ∑ l, P c k * Phi.hess x k l * P l a) + rad * P c a) / G) = _
        rw [div_eq_mul_inv]
        have hsum_in :
            nu a * (∑ k : Fin (m + 2), ∑ l : Fin (m + 2), P c k * Phi.hess x k l * P l a) =
              ∑ k : Fin (m + 2), ∑ l : Fin (m + 2), (P c k * Phi.hess x k l) * (P l a * nu a) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun l _ => by ring)
        calc nu a * ((-(∑ k, ∑ l, P c k * Phi.hess x k l * P l a) + rad * P c a) * G⁻¹)
            = (-(nu a * (∑ k, ∑ l, P c k * Phi.hess x k l * P l a)) + rad * (P c a * nu a)) * G⁻¹ := by ring
          _ = (-(∑ k, ∑ l, (P c k * Phi.hess x k l) * (P l a * nu a)) + rad * (P c a * nu a)) * G⁻¹ := by
              rw [hsum_in]
      simp_rw [hp, ← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hPnu c,
        mul_zero, add_zero, Finset.sum_neg_distrib]
      have hdbl :
          (∑ a : Fin (m + 2), ∑ k : Fin (m + 2), ∑ l : Fin (m + 2),
            (P c k * Phi.hess x k l) * (P l a * nu a)) = 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero (fun k _ => ?_)
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero (fun l _ => ?_)
        rw [← Finset.mul_sum, hPnu l, mul_zero]
      rw [hdbl, neg_zero, zero_mul]
    have hc_eval : ∀ c : Fin (m + 2),
        (∑ a : Fin (m + 2),
          (-(P a a * x c + x a * P c a) +
            (shapeOperatorEntry Phi x a a * nu c + nu a * shapeOperatorEntry Phi x c a))) =
        -(∑ a : Fin (m + 2), P a a) * x c +
          (∑ a : Fin (m + 2), shapeOperatorEntry Phi x a a) * nu c := by
      intro c
      have hp : ∀ a : Fin (m + 2),
          -(P a a * x c + x a * P c a) +
            (shapeOperatorEntry Phi x a a * nu c + nu a * shapeOperatorEntry Phi x c a) =
          -(P a a * x c) - (x a * P c a) +
            (shapeOperatorEntry Phi x a a * nu c) + (nu a * shapeOperatorEntry Phi x c a) :=
        fun _ => by ring
      simp_rw [hp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
        ← Finset.sum_mul, hxP c, hnuA c]
      ring
    simp_rw [hc_eval]
    have hp : ∀ c : Fin (m + 2),
        W c * (-(∑ a, P a a) * x c + (∑ a, shapeOperatorEntry Phi x a a) * nu c) =
          -(∑ a, P a a) * (x c * W c) + (∑ a, shapeOperatorEntry Phi x a a) * (nu c * W c) :=
      fun _ => by ring
    simp_rw [hp, Finset.sum_add_distrib, ← Finset.mul_sum, hWx, hWnu, mul_zero, add_zero]
  rw [hdP_sum, zero_add]

end TruthMines.Results.YauMinimalHypersurfaceEigenvalue

end
