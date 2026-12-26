module

public import TruthMines.Results.SubextremalKerrHorizonGluing.CylindricalBackground

@[expose] public section

noncomputable section

open Filter Finset Function Matrix MeasureTheory Real Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing

open TruthMines.BlackHoleUniqueness

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option backward.isDefEq.respectTransparency false

/-! ##### 6B.2b. 1D Second-Order Ray Combinators, Degree-2 Cylindrical Collar Map, and Full Stage-0..5 Agreement -/

/-- Lightweight 1D second-order jet predicate at `s = 0` for fast symbolic ray evaluation of
first and second `u`-derivatives without building deep `pderiv4` expression trees. -/
private def HasJet2At (f : ℝ → ℝ) (f₀ f₁ f₂ : ℝ) : Prop :=
  f 0 = f₀ ∧ ∃ f' : ℝ → ℝ, f' 0 = f₁ ∧
    (∀ᶠ s : ℝ in 𝓝 (0 : ℝ), HasDerivAt f (f' s) s) ∧ HasDerivAt f' f₂ 0

private lemma HasJet2At.const (c : ℝ) : HasJet2At (fun _ => c) c 0 0 :=
  ⟨rfl, fun _ => 0, rfl, Filter.Eventually.of_forall fun s => hasDerivAt_const s c,
    hasDerivAt_const 0 0⟩

private lemma HasJet2At.quad (c₀ c₁ c₂ : ℝ) :
    HasJet2At (fun s => c₀ + s * c₁ + (1 / 2 : ℝ) * s ^ 2 * c₂) c₀ c₁ c₂ := by
  refine ⟨by ring, fun s => c₁ + s * c₂, by ring, ?_, ?_⟩
  · refine Filter.Eventually.of_forall fun s => ?_
    have h1 : HasDerivAt (fun t : ℝ => c₀ + t * c₁) (1 * c₁) s :=
      ((hasDerivAt_id s).mul_const c₁).const_add c₀
    have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * s) s := by
      have h0 : HasDerivAt (fun t : ℝ => t * t) (2 * s) s :=
        ((hasDerivAt_id s).fun_mul (hasDerivAt_id s)).congr_deriv (by dsimp only [id]; ring)
      simpa only [sq] using h0
    have h2 : HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * t ^ 2 * c₂) ((1 / 2 : ℝ) * (2 * s) * c₂) s :=
      (hsq.const_mul (1 / 2 : ℝ)).mul_const c₂
    exact (h1.fun_add h2).congr_deriv (by ring)
  · exact (((hasDerivAt_id (0 : ℝ)).mul_const c₂).const_add c₁).congr_deriv (by ring)

private lemma HasJet2At.lin (c₀ c₁ : ℝ) : HasJet2At (fun s => c₀ + s * c₁) c₀ c₁ 0 := by
  have h := HasJet2At.quad c₀ c₁ 0
  have hfn : (fun s : ℝ => c₀ + s * c₁ + (1 / 2 : ℝ) * s ^ 2 * 0) = fun s => c₀ + s * c₁ := by
    ext s; ring
  rwa [hfn] at h

private lemma HasJet2At.lin0 (c₁ : ℝ) : HasJet2At (fun s => s * c₁) 0 c₁ 0 := by
  have h := HasJet2At.lin 0 c₁
  have hfn : (fun s : ℝ => 0 + s * c₁) = fun s => s * c₁ := by ext s; ring
  rwa [hfn] at h

private lemma HasJet2At.quad0 (c₁ c₂ : ℝ) :
    HasJet2At (fun s => s * c₁ + (1 / 2 : ℝ) * s ^ 2 * c₂) 0 c₁ c₂ := by
  have h := HasJet2At.quad 0 c₁ c₂
  have hfn : (fun s : ℝ => 0 + s * c₁ + (1 / 2 : ℝ) * s ^ 2 * c₂) =
      fun s => s * c₁ + (1 / 2 : ℝ) * s ^ 2 * c₂ := by ext s; ring
  rwa [hfn] at h

private lemma HasJet2At.only_quad (c₀ c₂ : ℝ) :
    HasJet2At (fun s => c₀ + (1 / 2 : ℝ) * s ^ 2 * c₂) c₀ 0 c₂ := by
  have h := HasJet2At.quad c₀ 0 c₂
  have hfn : (fun s : ℝ => c₀ + s * 0 + (1 / 2 : ℝ) * s ^ 2 * c₂) =
      fun s => c₀ + (1 / 2 : ℝ) * s ^ 2 * c₂ := by ext s; ring
  rwa [hfn] at h

private lemma HasJet2At.add {f g : ℝ → ℝ} {f₀ f₁ f₂ g₀ g₁ g₂ : ℝ}
    (hf : HasJet2At f f₀ f₁ f₂) (hg : HasJet2At g g₀ g₁ g₂) :
    HasJet2At (fun s => f s + g s) (f₀ + g₀) (f₁ + g₁) (f₂ + g₂) := by
  rcases hf with ⟨hf0, f', hf'0, hfev, hf'2⟩
  rcases hg with ⟨hg0, g', hg'0, hgev, hg'2⟩
  refine ⟨by simp [hf0, hg0], fun s => f' s + g' s, by simp [hf'0, hg'0], ?_, hf'2.fun_add hg'2⟩
  filter_upwards [hfev, hgev] with s hfs hgs using hfs.fun_add hgs

private lemma HasJet2At.sub {f g : ℝ → ℝ} {f₀ f₁ f₂ g₀ g₁ g₂ : ℝ}
    (hf : HasJet2At f f₀ f₁ f₂) (hg : HasJet2At g g₀ g₁ g₂) :
    HasJet2At (fun s => f s - g s) (f₀ - g₀) (f₁ - g₁) (f₂ - g₂) := by
  rcases hf with ⟨hf0, f', hf'0, hfev, hf'2⟩
  rcases hg with ⟨hg0, g', hg'0, hgev, hg'2⟩
  refine ⟨by simp [hf0, hg0], fun s => f' s - g' s, by simp [hf'0, hg'0], ?_, hf'2.fun_sub hg'2⟩
  filter_upwards [hfev, hgev] with s hfs hgs using hfs.fun_sub hgs

private lemma HasJet2At.neg {f : ℝ → ℝ} {f₀ f₁ f₂ : ℝ}
    (hf : HasJet2At f f₀ f₁ f₂) :
    HasJet2At (fun s => -f s) (-f₀) (-f₁) (-f₂) := by
  rcases hf with ⟨hf0, f', hf'0, hfev, hf'2⟩
  refine ⟨by simp [hf0], fun s => -f' s, by simp [hf'0], ?_, hf'2.fun_neg⟩
  filter_upwards [hfev] with s hfs using hfs.fun_neg

private lemma HasJet2At.const_mul (c : ℝ) {f : ℝ → ℝ} {f₀ f₁ f₂ : ℝ}
    (hf : HasJet2At f f₀ f₁ f₂) :
    HasJet2At (fun s => c * f s) (c * f₀) (c * f₁) (c * f₂) := by
  rcases hf with ⟨hf0, f', hf'0, hfev, hf'2⟩
  refine ⟨by simp [hf0], fun s => c * f' s, by simp [hf'0], ?_, hf'2.const_mul c⟩
  filter_upwards [hfev] with s hfs using hfs.const_mul c

private lemma HasJet2At.mul {f g : ℝ → ℝ} {f₀ f₁ f₂ g₀ g₁ g₂ : ℝ}
    (hf : HasJet2At f f₀ f₁ f₂) (hg : HasJet2At g g₀ g₁ g₂) :
    HasJet2At (fun s => f s * g s) (f₀ * g₀) (f₁ * g₀ + f₀ * g₁)
      (f₂ * g₀ + 2 * f₁ * g₁ + f₀ * g₂) := by
  rcases hf with ⟨hf0, f', hf'0, hfev, hf'2⟩
  rcases hg with ⟨hg0, g', hg'0, hgev, hg'2⟩
  have hdf0 : HasDerivAt f f₁ 0 := hf'0 ▸ hfev.self_of_nhds
  have hdg0 : HasDerivAt g g₁ 0 := hg'0 ▸ hgev.self_of_nhds
  refine ⟨by simp [hf0, hg0], fun s => f' s * g s + f s * g' s,
    by simp [hf'0, hg'0, hf0, hg0], ?_, ?_⟩
  · filter_upwards [hfev, hgev] with s hfs hgs using hfs.fun_mul hgs
  · have h1 : HasDerivAt (fun s => f' s * g s) (f₂ * g₀ + f₁ * g₁) 0 := by
      have h := hf'2.fun_mul hdg0; rwa [hg0, hf'0] at h
    have h2 : HasDerivAt (fun s => f s * g' s) (f₁ * g₁ + f₀ * g₂) 0 := by
      have h := hdf0.fun_mul hg'2; rwa [hf0, hg'0] at h
    exact (h1.fun_add h2).congr_deriv (by ring)

private lemma HasJet2At.sq {f : ℝ → ℝ} {f₀ f₁ f₂ : ℝ}
    (hf : HasJet2At f f₀ f₁ f₂) :
    HasJet2At (fun s => (f s) ^ 2) (f₀ ^ 2) (2 * f₀ * f₁) (2 * f₀ * f₂ + 2 * f₁ ^ 2) := by
  have h := hf.mul hf
  have hfn : (fun s => f s * f s) = fun s => (f s) ^ 2 := by ext s; ring
  rw [hfn] at h
  rcases h with ⟨h0, f', hf'0, hev, hf'2⟩
  exact ⟨by linear_combination h0, f', by linear_combination hf'0, hev,
    hf'2.congr_deriv (by ring)⟩

private lemma HasJet2At.div {f g : ℝ → ℝ} {f₀ f₁ f₂ g₀ g₁ g₂ : ℝ}
    (hf : HasJet2At f f₀ f₁ f₂) (hg : HasJet2At g g₀ g₁ g₂) (hg₀ : g₀ ≠ 0) :
    HasJet2At (fun s => f s / g s) (f₀ / g₀) ((f₁ * g₀ - f₀ * g₁) / g₀ ^ 2)
      (((f₂ * g₀ - f₀ * g₂) * g₀ - 2 * (f₁ * g₀ - f₀ * g₁) * g₁) / g₀ ^ 3) := by
  rcases hg with ⟨hg0, g', hg'0, hgev, hg'2⟩
  have hdg0 : HasDerivAt g g₁ 0 := hg'0 ▸ hgev.self_of_nhds
  have hg0_ne : g 0 ≠ 0 := by rw [hg0]; exact hg₀
  have hg_ne : ∀ᶠ s : ℝ in 𝓝 (0 : ℝ), g s ≠ 0 :=
    (hdg0.continuousAt.tendsto).eventually (isOpen_compl_singleton.mem_nhds hg0_ne)
  have hinv : HasJet2At (fun s => 1 / g s) (1 / g₀) (-g₁ / g₀ ^ 2)
      ((2 * g₁ ^ 2 - g₀ * g₂) / g₀ ^ 3) := by
    refine ⟨by simp [hg0], fun s => -g' s / (g s) ^ 2, by simp [hg'0, hg0], ?_, ?_⟩
    · filter_upwards [hgev, hg_ne] with s hgs hs_ne
      exact ((hasDerivAt_const s (1 : ℝ)).fun_div hgs hs_ne).congr_deriv (by ring)
    · have hd_sq : HasDerivAt (fun s => (g s) ^ 2) (2 * g₀ * g₁) 0 := by
        have h1 : HasDerivAt (fun s => g s * g s) (2 * g₀ * g₁) 0 := by
          have h := hdg0.fun_mul hdg0; rw [hg0] at h
          exact h.congr_deriv (by ring)
        have hsq_fn : (fun s => (g s) ^ 2) = fun s => g s * g s := by ext s; ring
        rw [hsq_fn]; exact h1
      have hdiv := (hg'2.fun_neg).fun_div hd_sq (pow_ne_zero 2 hg0_ne)
      rw [hg0, hg'0] at hdiv
      exact hdiv.congr_deriv (by field_simp [hg₀]; ring)
  have hmul := hf.mul hinv
  have hfn : (fun s => f s * (1 / g s)) = fun s => f s / g s := by ext s; ring
  rw [hfn] at hmul
  rcases hmul with ⟨h0, q', hq'0, hev, hq'2⟩
  refine ⟨?_, q', ?_, hev, hq'2.congr_deriv ?_⟩
  · rw [h0]; ring
  · rw [hq'0]; field_simp [hg₀]; ring
  · field_simp [hg₀]; ring

private lemma HasJet2At.congr_vals {f : ℝ → ℝ} {a₀ a₁ a₂ b₀ b₁ b₂ : ℝ}
    (hf : HasJet2At f a₀ a₁ a₂) (e₀ : a₀ = b₀) (e₁ : a₁ = b₁) (e₂ : a₂ = b₂) :
    HasJet2At f b₀ b₁ b₂ := by
  subst e₀; subst e₁; subst e₂; exact hf

private lemma eventually_ray_mem_open4 {U : Set Vec4} (hU : IsOpen U) {x : Vec4} (hx : x ∈ U)
    (k : Fin 4) : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), x + t • basisVec4 k ∈ U := by
  have hcont : Continuous (fun t : ℝ => x + t • basisVec4 k) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have h0 : x + (0 : ℝ) • basisVec4 k = x := by simp
  exact (hcont.tendsto 0).eventually (by rw [h0]; exact hU.mem_nhds hx)

private lemma pderiv4_zero_one_two_of_hasJet2At {F : Vec4 → ℝ} {U : Set Vec4}
    (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U) {p : Vec4} (hp : p ∈ U)
    {f₀ f₁ f₂ : ℝ} (hj : HasJet2At (fun s => F (p + s • basisVec4 0)) f₀ f₁ f₂) :
    F p = f₀ ∧ pderiv4 0 F p = f₁ ∧ pderiv4 0 (pderiv4 0 F) p = f₂ := by
  rcases hj with ⟨h0, f', hf'0, hev, hf'2⟩
  have hp0_add : p + (0 : ℝ) • basisVec4 0 = p := by simp
  have hv0 : F p = f₀ := by rw [← hp0_add]; exact h0
  have hdF : DifferentiableAt ℝ F p :=
    ((hF.of_le one_le_two).contDiffAt (hU.mem_nhds hp)).differentiableAt one_ne_zero
  have hd1_val : pderiv4 0 F p = f₁ :=
    pderiv4_eq_of_hasDerivAt hdF (hf'0 ▸ hev.self_of_nhds)
  have hd_pF : DifferentiableAt ℝ (pderiv4 0 F) p :=
    ((contDiffOn_pderiv4_of_open 1 0 hU hF).contDiffAt
      (hU.mem_nhds hp)).differentiableAt one_ne_zero
  have hcont_line : Continuous (fun s : ℝ => p + s • basisVec4 0) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hev_U : ∀ᶠ s : ℝ in 𝓝 (0 : ℝ), p + s • basisVec4 0 ∈ U :=
    (hcont_line.tendsto 0).eventually (by rw [hp0_add]; exact hU.mem_nhds hp)
  have hev_eq : (fun s : ℝ => pderiv4 0 F (p + s • basisVec4 0)) =ᶠ[𝓝 (0 : ℝ)] f' := by
    filter_upwards [hev_U, hev] with s hsU hds
    have hdF_s : DifferentiableAt ℝ F (p + s • basisVec4 0) :=
      ((hF.of_le one_le_two).contDiffAt (hU.mem_nhds hsU)).differentiableAt one_ne_zero
    have htr : HasDerivAt (fun u : ℝ => s + u) 1 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_add s)
    have hds' : HasDerivAt (fun t : ℝ => F (p + t • basisVec4 0)) (f' s) (s + 0) := by
      rw [add_zero]; exact hds
    have hcomp := (hds'.comp (0 : ℝ) htr).congr_deriv (mul_one (f' s))
    have hfn : (fun t : ℝ => F (p + t • basisVec4 0)) ∘ (fun u : ℝ => s + u) =
        fun u : ℝ => F ((p + s • basisVec4 0) + u • basisVec4 0) := by
      ext u; dsimp; rw [add_assoc, ← add_smul]
    rw [hfn] at hcomp
    exact pderiv4_eq_of_hasDerivAt hdF_s hcomp
  exact ⟨hv0, hd1_val, pderiv4_eq_of_hasDerivAt hd_pF (hf'2.congr_of_eventuallyEq hev_eq)⟩

private lemma pderiv4_one_of_hasJet2At {F : Vec4 → ℝ} {U : Set Vec4}
    (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U) {p : Vec4} (hp : p ∈ U)
    {f₀ f₁ f₂ : ℝ} (hj : HasJet2At (fun s => F (p + s • basisVec4 0)) f₀ f₁ f₂) :
    pderiv4 0 F p = f₁ :=
  (pderiv4_zero_one_two_of_hasJet2At hU hF hp hj).2.1

private lemma pderiv4_two_of_hasJet2At {F : Vec4 → ℝ} {U : Set Vec4}
    (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U) {p : Vec4} (hp : p ∈ U)
    {f₀ f₁ f₂ : ℝ} (hj : HasJet2At (fun s => F (p + s • basisVec4 0)) f₀ f₁ f₂) :
    pderiv4 0 (pderiv4 0 F) p = f₂ :=
  (pderiv4_zero_one_two_of_hasJet2At hU hF hp hj).2.2

private lemma kerrExpWeight_half_sq (b : ℝ) (w : Vec4) :
    (kerrExpWeight b (1 / 2 : ℝ) w) ^ 2 = kerrExpWeight b 1 w := by
  dsimp [kerrExpWeight]; rw [← Real.exp_nat_mul]; congr 1; ring

private lemma kerrExpWeight_one_sq (b : ℝ) (w : Vec4) :
    (kerrExpWeight b 1 w) ^ 2 = kerrExpWeight b 2 w := by
  dsimp [kerrExpWeight]; rw [← Real.exp_nat_mul]; congr 1; ring

/-- Explicit 1D quadratic collar profile `cylPhi2_1D b z` at `v = 1` (`E = 1`) enforcing
the Step-2 double-null gauge conditions on `kerrIngoingCylMetric4 1 (unitKerrSpin b)`. -/
private def cylPhi2_1D (b z : ℝ) : Vec4 :=
  mkVec4
    ((-5 * b ^ 12 * z ^ 8 + 10 * b ^ 12 * z ^ 6 - 5 * b ^ 12 * z ^ 4 +
      10 * b ^ 10 * z ^ 8 - 30 * b ^ 10 * z ^ 6 + 62 * b ^ 10 * z ^ 4 - 42 * b ^ 10 * z ^ 2 -
      5 * b ^ 8 * z ^ 8 - 18 * b ^ 8 * z ^ 6 + 126 * b ^ 8 * z ^ 4 - 98 * b ^ 8 * z ^ 2 -
      5 * b ^ 8 - 58 * b ^ 6 * z ^ 6 + 142 * b ^ 6 * z ^ 4 - 62 * b ^ 6 * z ^ 2 - 22 * b ^ 6 -
      37 * b ^ 4 * z ^ 4 + 58 * b ^ 4 * z ^ 2 - 21 * b ^ 4 - 16 * b ^ 2 * z ^ 2 + 16 * b ^ 2) /
      (-16 * unitKerrKappa b * (1 + b ^ 2 * z ^ 2) ^ 4))
    ((2 * b ^ 12 * z ^ 6 - 2 * b ^ 12 * z ^ 4 - 2 * b ^ 10 * z ^ 6 + 10 * b ^ 10 * z ^ 4 -
      20 * b ^ 10 * z ^ 2 - 2 * b ^ 8 * z ^ 6 + 26 * b ^ 8 * z ^ 4 - 66 * b ^ 8 * z ^ 2 -
      2 * b ^ 8 + 2 * b ^ 6 * z ^ 6 + 38 * b ^ 6 * z ^ 4 - 86 * b ^ 6 * z ^ 2 - 10 * b ^ 6 +
      24 * b ^ 4 * z ^ 4 - 30 * b ^ 4 * z ^ 2 - 18 * b ^ 4 + 10 * b ^ 2 * z ^ 2 - 6 * b ^ 2 + 4) /
      (-4 * unitKerrKappa b * (1 + b ^ 2 * z ^ 2) ^ 4))
    (b ^ 2 * (1 + b ^ 2) ^ 2 * z * (1 - z ^ 2) / (1 + b ^ 2 * z ^ 2) ^ 2)
    ((7 * b ^ 13 * z ^ 8 - 2 * b ^ 13 * z ^ 6 - 5 * b ^ 13 * z ^ 4 -
      14 * b ^ 11 * z ^ 8 + 22 * b ^ 11 * z ^ 6 - 30 * b ^ 11 * z ^ 4 - 42 * b ^ 11 * z ^ 2 +
      7 * b ^ 9 * z ^ 8 - 6 * b ^ 9 * z ^ 6 - 38 * b ^ 9 * z ^ 4 - 182 * b ^ 9 * z ^ 2 -
      5 * b ^ 9 + 82 * b ^ 7 * z ^ 6 - 6 * b ^ 7 * z ^ 4 - 306 * b ^ 7 * z ^ 2 - 26 * b ^ 7 +
      175 * b ^ 5 * z ^ 4 - 178 * b ^ 5 * z ^ 2 - 61 * b ^ 5 + 100 * b ^ 3 * z ^ 2 -
      36 * b ^ 3 + 32 * b) /
      (-32 * unitKerrKappa b * (1 + b ^ 2 * z ^ 2) ^ 4))

private def cylPhi2DerivZ_1D (b z : ℝ) : Vec4 :=
  mkVec4
    ((-5 * b ^ 14 * z ^ 7 + 5 * b ^ 14 * z ^ 5 + 5 * b ^ 12 * z ^ 7 - 47 * b ^ 12 * z ^ 5 +
      58 * b ^ 12 * z ^ 3 + 29 * b ^ 10 * z ^ 7 - 171 * b ^ 10 * z ^ 5 + 209 * b ^ 10 * z ^ 3 -
      11 * b ^ 10 * z + 19 * b ^ 8 * z ^ 7 - 169 * b ^ 8 * z ^ 5 + 219 * b ^ 8 * z ^ 3 -
      5 * b ^ 8 * z - 50 * b ^ 6 * z ^ 5 + 55 * b ^ 6 * z ^ 3 + 11 * b ^ 6 * z -
      13 * b ^ 4 * z ^ 3 - 3 * b ^ 4 * z - 8 * b ^ 2 * z) /
      (-4 * unitKerrKappa b * (1 + b ^ 2 * z ^ 2) ^ 5))
    ((-4 * b ^ 14 * z ^ 7 + 8 * b ^ 14 * z ^ 5 + 4 * b ^ 12 * z ^ 7 - 28 * b ^ 12 * z ^ 5 +
      112 * b ^ 12 * z ^ 3 + 4 * b ^ 10 * z ^ 7 - 116 * b ^ 10 * z ^ 5 + 436 * b ^ 10 * z ^ 3 -
      24 * b ^ 10 * z - 4 * b ^ 8 * z ^ 7 - 164 * b ^ 8 * z ^ 5 + 620 * b ^ 8 * z ^ 3 -
      52 * b ^ 8 * z - 84 * b ^ 6 * z ^ 5 + 332 * b ^ 6 * z ^ 3 - 28 * b ^ 6 * z +
      36 * b ^ 4 * z ^ 3 - 12 * b ^ 4 * z - 12 * b ^ 2 * z) /
      (-4 * unitKerrKappa b * (1 + b ^ 2 * z ^ 2) ^ 5))
    ((b ^ 8 * z ^ 4 - 3 * b ^ 8 * z ^ 2 + 2 * b ^ 6 * z ^ 4 - 9 * b ^ 6 * z ^ 2 + b ^ 6 +
      b ^ 4 * z ^ 4 - 9 * b ^ 4 * z ^ 2 + 2 * b ^ 4 - 3 * b ^ 2 * z ^ 2 + b ^ 2) /
      (1 + b ^ 2 * z ^ 2) ^ 3)
    ((b ^ 15 * z ^ 7 + 5 * b ^ 15 * z ^ 5 + 3 * b ^ 13 * z ^ 7 + 27 * b ^ 13 * z ^ 5 +
      58 * b ^ 13 * z ^ 3 - 25 * b ^ 11 * z ^ 7 + 71 * b ^ 11 * z ^ 5 + 243 * b ^ 11 * z ^ 3 -
      11 * b ^ 11 * z - 27 * b ^ 9 * z ^ 7 - 3 * b ^ 9 * z ^ 5 + 421 * b ^ 9 * z ^ 3 -
      39 * b ^ 9 * z - 52 * b ^ 7 * z ^ 5 + 261 * b ^ 7 * z ^ 3 - 31 * b ^ 7 * z +
      25 * b ^ 5 * z ^ 3 - 17 * b ^ 5 * z - 14 * b ^ 3 * z) /
      (-8 * unitKerrKappa b * (1 + b ^ 2 * z ^ 2) ^ 5))

private lemma hasDerivAt_poly_even8 (c8 c6 c4 c2 c0 z : ℝ) :
    HasDerivAt (fun y : ℝ => c8 * y ^ 8 + c6 * y ^ 6 + c4 * y ^ 4 + c2 * y ^ 2 + c0)
      (8 * c8 * z ^ 7 + 6 * c6 * z ^ 5 + 4 * c4 * z ^ 3 + 2 * c2 * z) z := by
  have hid := hasDerivAt_id z
  have h8 := (hid.pow 8).const_mul c8
  have h6 := (hid.pow 6).const_mul c6
  have h4 := (hid.pow 4).const_mul c4
  have h2 := (hid.pow 2).const_mul c2
  exact ((((h8.fun_add h6).fun_add h4).fun_add h2).add_const c0).congr_deriv
    (by dsimp only [id]; ring)

private lemma hasDerivAt_cylPhi2_1D (b : ℝ) (hb : |b| < 1) (z : ℝ) :
    ∀ μ : Fin 4, HasDerivAt (fun y => cylPhi2_1D b y μ) (cylPhi2DerivZ_1D b z μ) z := by
  have hkap_pos : 0 < unitKerrKappa b := unitKerrKappa_pos hb
  have hkap_ne : unitKerrKappa b ≠ 0 := hkap_pos.ne'
  have hden : 1 + b ^ 2 * z ^ 2 ≠ 0 := by positivity
  have hd_id := hasDerivAt_id z
  have hd_den : HasDerivAt (fun y : ℝ => 1 + b ^ 2 * y ^ 2) (2 * b ^ 2 * z) z :=
    (((hd_id.pow 2).const_mul (b ^ 2)).const_add 1).congr_deriv (by dsimp only [id]; ring)
  have hd_den2 : HasDerivAt (fun y : ℝ => (1 + b ^ 2 * y ^ 2) ^ 2)
      (4 * b ^ 2 * z * (1 + b ^ 2 * z ^ 2)) z :=
    (hd_den.pow 2).congr_deriv (by ring)
  have hd_den4 : HasDerivAt (fun y : ℝ => (1 + b ^ 2 * y ^ 2) ^ 4)
      (8 * b ^ 2 * z * (1 + b ^ 2 * z ^ 2) ^ 3) z :=
    (hd_den.pow 4).congr_deriv (by ring)
  set S := 1 + b ^ 2 * z ^ 2 with hS_def
  have hS_ne : S ≠ 0 := hden
  intro μ
  fin_cases μ
  · change HasDerivAt (fun y => cylPhi2_1D b y 0) (cylPhi2DerivZ_1D b z 0) z
    dsimp only [cylPhi2_1D, cylPhi2DerivZ_1D, mkVec4_zero]
    have hnum_fn : (fun y : ℝ =>
        -5 * b ^ 12 * y ^ 8 + 10 * b ^ 12 * y ^ 6 - 5 * b ^ 12 * y ^ 4 +
        10 * b ^ 10 * y ^ 8 - 30 * b ^ 10 * y ^ 6 + 62 * b ^ 10 * y ^ 4 - 42 * b ^ 10 * y ^ 2 -
        5 * b ^ 8 * y ^ 8 - 18 * b ^ 8 * y ^ 6 + 126 * b ^ 8 * y ^ 4 - 98 * b ^ 8 * y ^ 2 -
        5 * b ^ 8 - 58 * b ^ 6 * y ^ 6 + 142 * b ^ 6 * y ^ 4 - 62 * b ^ 6 * y ^ 2 - 22 * b ^ 6 -
        37 * b ^ 4 * y ^ 4 + 58 * b ^ 4 * y ^ 2 - 21 * b ^ 4 - 16 * b ^ 2 * y ^ 2 + 16 * b ^ 2) =
        fun y =>
          (-5 * b ^ 12 + 10 * b ^ 10 - 5 * b ^ 8) * y ^ 8 +
          (10 * b ^ 12 - 30 * b ^ 10 - 18 * b ^ 8 - 58 * b ^ 6) * y ^ 6 +
          (-5 * b ^ 12 + 62 * b ^ 10 + 126 * b ^ 8 + 142 * b ^ 6 - 37 * b ^ 4) * y ^ 4 +
          (-42 * b ^ 10 - 98 * b ^ 8 - 62 * b ^ 6 + 58 * b ^ 4 - 16 * b ^ 2) * y ^ 2 +
          (-5 * b ^ 8 - 22 * b ^ 6 - 21 * b ^ 4 + 16 * b ^ 2) := by ext y; ring
    have hd_n := hasDerivAt_poly_even8 (-5 * b ^ 12 + 10 * b ^ 10 - 5 * b ^ 8)
      (10 * b ^ 12 - 30 * b ^ 10 - 18 * b ^ 8 - 58 * b ^ 6)
      (-5 * b ^ 12 + 62 * b ^ 10 + 126 * b ^ 8 + 142 * b ^ 6 - 37 * b ^ 4)
      (-42 * b ^ 10 - 98 * b ^ 8 - 62 * b ^ 6 + 58 * b ^ 4 - 16 * b ^ 2)
      (-5 * b ^ 8 - 22 * b ^ 6 - 21 * b ^ 4 + 16 * b ^ 2) z
    rw [← hnum_fn] at hd_n
    have hd_d := hd_den4.const_mul (-16 * unitKerrKappa b)
    have hden_full : -16 * unitKerrKappa b * (1 + b ^ 2 * z ^ 2) ^ 4 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) hkap_ne) (pow_ne_zero 4 hden)
    refine (hd_n.fun_div hd_d hden_full).congr_deriv ?_
    simp only [← hS_def]
    field_simp [hkap_ne, hS_ne]; dsimp only [S]; ring
  · change HasDerivAt (fun y => cylPhi2_1D b y 1) (cylPhi2DerivZ_1D b z 1) z
    dsimp only [cylPhi2_1D, cylPhi2DerivZ_1D, mkVec4_one]
    have hnum_fn : (fun y : ℝ =>
        2 * b ^ 12 * y ^ 6 - 2 * b ^ 12 * y ^ 4 - 2 * b ^ 10 * y ^ 6 + 10 * b ^ 10 * y ^ 4 -
        20 * b ^ 10 * y ^ 2 - 2 * b ^ 8 * y ^ 6 + 26 * b ^ 8 * y ^ 4 - 66 * b ^ 8 * y ^ 2 -
        2 * b ^ 8 + 2 * b ^ 6 * y ^ 6 + 38 * b ^ 6 * y ^ 4 - 86 * b ^ 6 * y ^ 2 - 10 * b ^ 6 +
        24 * b ^ 4 * y ^ 4 - 30 * b ^ 4 * y ^ 2 - 18 * b ^ 4 + 10 * b ^ 2 * y ^ 2 - 6 * b ^ 2 + 4) =
        fun y =>
          0 * y ^ 8 +
          (2 * b ^ 12 - 2 * b ^ 10 - 2 * b ^ 8 + 2 * b ^ 6) * y ^ 6 +
          (-2 * b ^ 12 + 10 * b ^ 10 + 26 * b ^ 8 + 38 * b ^ 6 + 24 * b ^ 4) * y ^ 4 +
          (-20 * b ^ 10 - 66 * b ^ 8 - 86 * b ^ 6 - 30 * b ^ 4 + 10 * b ^ 2) * y ^ 2 +
          (-2 * b ^ 8 - 10 * b ^ 6 - 18 * b ^ 4 - 6 * b ^ 2 + 4) := by ext y; ring
    have hd_n := hasDerivAt_poly_even8 0
      (2 * b ^ 12 - 2 * b ^ 10 - 2 * b ^ 8 + 2 * b ^ 6)
      (-2 * b ^ 12 + 10 * b ^ 10 + 26 * b ^ 8 + 38 * b ^ 6 + 24 * b ^ 4)
      (-20 * b ^ 10 - 66 * b ^ 8 - 86 * b ^ 6 - 30 * b ^ 4 + 10 * b ^ 2)
      (-2 * b ^ 8 - 10 * b ^ 6 - 18 * b ^ 4 - 6 * b ^ 2 + 4) z
    rw [← hnum_fn] at hd_n
    have hd_d := hd_den4.const_mul (-4 * unitKerrKappa b)
    have hden_full : -4 * unitKerrKappa b * (1 + b ^ 2 * z ^ 2) ^ 4 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) hkap_ne) (pow_ne_zero 4 hden)
    refine (hd_n.fun_div hd_d hden_full).congr_deriv ?_
    simp only [← hS_def]
    field_simp [hkap_ne, hS_ne]; dsimp only [S]; ring
  · change HasDerivAt (fun y => cylPhi2_1D b y 2) (cylPhi2DerivZ_1D b z 2) z
    dsimp only [cylPhi2_1D, cylPhi2DerivZ_1D, mkVec4_two]
    have hnum_fn : (fun y : ℝ => b ^ 2 * (1 + b ^ 2) ^ 2 * y * (1 - y ^ 2)) =
        fun y => b ^ 2 * (1 + b ^ 2) ^ 2 * y - b ^ 2 * (1 + b ^ 2) ^ 2 * y ^ 3 := by ext y; ring
    have hd_n : HasDerivAt (fun y : ℝ => b ^ 2 * (1 + b ^ 2) ^ 2 * y * (1 - y ^ 2))
        (b ^ 2 * (1 + b ^ 2) ^ 2 * (1 - 3 * z ^ 2)) z := by
      rw [hnum_fn]
      exact (((hd_id.const_mul (b ^ 2 * (1 + b ^ 2) ^ 2)).fun_sub
        ((hd_id.pow 3).const_mul (b ^ 2 * (1 + b ^ 2) ^ 2)))).congr_deriv
        (by dsimp only [id]; ring)
    refine (hd_n.fun_div hd_den2 (pow_ne_zero 2 hden)).congr_deriv ?_
    simp only [← hS_def]
    field_simp [hS_ne]; dsimp only [S]; ring
  · change HasDerivAt (fun y => cylPhi2_1D b y 3) (cylPhi2DerivZ_1D b z 3) z
    dsimp only [cylPhi2_1D, cylPhi2DerivZ_1D, mkVec4_three]
    have hnum_fn : (fun y : ℝ =>
        7 * b ^ 13 * y ^ 8 - 2 * b ^ 13 * y ^ 6 - 5 * b ^ 13 * y ^ 4 -
        14 * b ^ 11 * y ^ 8 + 22 * b ^ 11 * y ^ 6 - 30 * b ^ 11 * y ^ 4 - 42 * b ^ 11 * y ^ 2 +
        7 * b ^ 9 * y ^ 8 - 6 * b ^ 9 * y ^ 6 - 38 * b ^ 9 * y ^ 4 - 182 * b ^ 9 * y ^ 2 -
        5 * b ^ 9 + 82 * b ^ 7 * y ^ 6 - 6 * b ^ 7 * y ^ 4 - 306 * b ^ 7 * y ^ 2 - 26 * b ^ 7 +
        175 * b ^ 5 * y ^ 4 - 178 * b ^ 5 * y ^ 2 - 61 * b ^ 5 + 100 * b ^ 3 * y ^ 2 -
        36 * b ^ 3 + 32 * b) =
        fun y =>
          (7 * b ^ 13 - 14 * b ^ 11 + 7 * b ^ 9) * y ^ 8 +
          (-2 * b ^ 13 + 22 * b ^ 11 - 6 * b ^ 9 + 82 * b ^ 7) * y ^ 6 +
          (-5 * b ^ 13 - 30 * b ^ 11 - 38 * b ^ 9 - 6 * b ^ 7 + 175 * b ^ 5) * y ^ 4 +
          (-42 * b ^ 11 - 182 * b ^ 9 - 306 * b ^ 7 - 178 * b ^ 5 + 100 * b ^ 3) * y ^ 2 +
          (-5 * b ^ 9 - 26 * b ^ 7 - 61 * b ^ 5 - 36 * b ^ 3 + 32 * b) := by ext y; ring
    have hd_n := hasDerivAt_poly_even8 (7 * b ^ 13 - 14 * b ^ 11 + 7 * b ^ 9)
      (-2 * b ^ 13 + 22 * b ^ 11 - 6 * b ^ 9 + 82 * b ^ 7)
      (-5 * b ^ 13 - 30 * b ^ 11 - 38 * b ^ 9 - 6 * b ^ 7 + 175 * b ^ 5)
      (-42 * b ^ 11 - 182 * b ^ 9 - 306 * b ^ 7 - 178 * b ^ 5 + 100 * b ^ 3)
      (-5 * b ^ 9 - 26 * b ^ 7 - 61 * b ^ 5 - 36 * b ^ 3 + 32 * b) z
    rw [← hnum_fn] at hd_n
    have hd_d := hd_den4.const_mul (-32 * unitKerrKappa b)
    have hden_full : -32 * unitKerrKappa b * (1 + b ^ 2 * z ^ 2) ^ 4 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) hkap_ne) (pow_ne_zero 4 hden)
    refine (hd_n.fun_div hd_d hden_full).congr_deriv ?_
    simp only [← hS_def]
    field_simp [hkap_ne, hS_ne]; dsimp only [S]; ring

private def cylPhi2 (b : ℝ) (w : Vec4) : Vec4 :=
  kerrExpWeight b 2 w • cylPhi2_1D b (w 2)

private def cylPhiDeg2 (b : ℝ) (w : Vec4) : Vec4 :=
  cylPhiDeg1 b w + ((1 / 2 : ℝ) * (w 0) ^ 2) • cylPhi2 b (projH4 w)

private lemma contDiff_cylPhi2_1D_coord {n : WithTop ℕ∞} (b : ℝ) (hb : |b| < 1) (μ : Fin 4) :
    ContDiff ℝ n (fun y : ℝ => cylPhi2_1D b y μ) := by
  have hkap_ne : unitKerrKappa b ≠ 0 := (unitKerrKappa_pos hb).ne'
  have hden_ne : ∀ y : ℝ, 1 + b ^ 2 * y ^ 2 ≠ 0 := fun y => by positivity
  have hd_id : ContDiff ℝ n (fun y : ℝ => y) := contDiff_id
  have hd_den : ContDiff ℝ n (fun y : ℝ => 1 + b ^ 2 * y ^ 2) :=
    contDiff_const.add (contDiff_const.mul (hd_id.pow 2))
  have hpoly8 : ∀ c8 c6 c4 c2 c0 : ℝ,
      ContDiff ℝ n (fun y : ℝ => c8 * y ^ 8 + c6 * y ^ 6 + c4 * y ^ 4 + c2 * y ^ 2 + c0) :=
    fun _ _ _ _ _ =>
      ((((contDiff_const.mul (hd_id.pow 8)).add (contDiff_const.mul (hd_id.pow 6))).add
        (contDiff_const.mul (hd_id.pow 4))).add (contDiff_const.mul (hd_id.pow 2))).add
        contDiff_const
  fin_cases μ
  · change ContDiff ℝ n (fun y : ℝ => cylPhi2_1D b y 0)
    dsimp only [cylPhi2_1D, mkVec4_zero]
    have hfn : (fun y : ℝ =>
        (-5 * b ^ 12 * y ^ 8 + 10 * b ^ 12 * y ^ 6 - 5 * b ^ 12 * y ^ 4 +
          10 * b ^ 10 * y ^ 8 - 30 * b ^ 10 * y ^ 6 + 62 * b ^ 10 * y ^ 4 - 42 * b ^ 10 * y ^ 2 -
          5 * b ^ 8 * y ^ 8 - 18 * b ^ 8 * y ^ 6 + 126 * b ^ 8 * y ^ 4 - 98 * b ^ 8 * y ^ 2 -
          5 * b ^ 8 - 58 * b ^ 6 * y ^ 6 + 142 * b ^ 6 * y ^ 4 - 62 * b ^ 6 * y ^ 2 - 22 * b ^ 6 -
          37 * b ^ 4 * y ^ 4 + 58 * b ^ 4 * y ^ 2 - 21 * b ^ 4 - 16 * b ^ 2 * y ^ 2 + 16 * b ^ 2) /
          (-16 * unitKerrKappa b * (1 + b ^ 2 * y ^ 2) ^ 4)) =
        fun y =>
          ((-5 * b ^ 12 + 10 * b ^ 10 - 5 * b ^ 8) * y ^ 8 +
           (10 * b ^ 12 - 30 * b ^ 10 - 18 * b ^ 8 - 58 * b ^ 6) * y ^ 6 +
           (-5 * b ^ 12 + 62 * b ^ 10 + 126 * b ^ 8 + 142 * b ^ 6 - 37 * b ^ 4) * y ^ 4 +
           (-42 * b ^ 10 - 98 * b ^ 8 - 62 * b ^ 6 + 58 * b ^ 4 - 16 * b ^ 2) * y ^ 2 +
           (-5 * b ^ 8 - 22 * b ^ 6 - 21 * b ^ 4 + 16 * b ^ 2)) /
          (-16 * unitKerrKappa b * (1 + b ^ 2 * y ^ 2) ^ 4) := by ext y; ring
    rw [hfn]
    exact (hpoly8 _ _ _ _ _).div (contDiff_const.mul (hd_den.pow 4))
      fun y => mul_ne_zero (mul_ne_zero (by norm_num) hkap_ne) (pow_ne_zero 4 (hden_ne y))
  · change ContDiff ℝ n (fun y : ℝ => cylPhi2_1D b y 1)
    dsimp only [cylPhi2_1D, mkVec4_one]
    have hfn : (fun y : ℝ =>
        (2 * b ^ 12 * y ^ 6 - 2 * b ^ 12 * y ^ 4 - 2 * b ^ 10 * y ^ 6 + 10 * b ^ 10 * y ^ 4 -
          20 * b ^ 10 * y ^ 2 - 2 * b ^ 8 * y ^ 6 + 26 * b ^ 8 * y ^ 4 - 66 * b ^ 8 * y ^ 2 -
          2 * b ^ 8 + 2 * b ^ 6 * y ^ 6 + 38 * b ^ 6 * y ^ 4 - 86 * b ^ 6 * y ^ 2 - 10 * b ^ 6 +
          24 * b ^ 4 * y ^ 4 - 30 * b ^ 4 * y ^ 2 - 18 * b ^ 4 + 10 * b ^ 2 * y ^ 2 - 6 * b ^ 2 + 4) /
          (-4 * unitKerrKappa b * (1 + b ^ 2 * y ^ 2) ^ 4)) =
        fun y =>
          (0 * y ^ 8 +
           (2 * b ^ 12 - 2 * b ^ 10 - 2 * b ^ 8 + 2 * b ^ 6) * y ^ 6 +
           (-2 * b ^ 12 + 10 * b ^ 10 + 26 * b ^ 8 + 38 * b ^ 6 + 24 * b ^ 4) * y ^ 4 +
           (-20 * b ^ 10 - 66 * b ^ 8 - 86 * b ^ 6 - 30 * b ^ 4 + 10 * b ^ 2) * y ^ 2 +
           (-2 * b ^ 8 - 10 * b ^ 6 - 18 * b ^ 4 - 6 * b ^ 2 + 4)) /
          (-4 * unitKerrKappa b * (1 + b ^ 2 * y ^ 2) ^ 4) := by ext y; ring
    rw [hfn]
    exact (hpoly8 _ _ _ _ _).div (contDiff_const.mul (hd_den.pow 4))
      fun y => mul_ne_zero (mul_ne_zero (by norm_num) hkap_ne) (pow_ne_zero 4 (hden_ne y))
  · change ContDiff ℝ n (fun y : ℝ => cylPhi2_1D b y 2)
    dsimp only [cylPhi2_1D, mkVec4_two]
    exact ((contDiff_const.mul hd_id).mul (contDiff_const.sub (hd_id.pow 2))).div (hd_den.pow 2)
      fun y => pow_ne_zero 2 (hden_ne y)
  · change ContDiff ℝ n (fun y : ℝ => cylPhi2_1D b y 3)
    dsimp only [cylPhi2_1D, mkVec4_three]
    have hfn : (fun y : ℝ =>
        (7 * b ^ 13 * y ^ 8 - 2 * b ^ 13 * y ^ 6 - 5 * b ^ 13 * y ^ 4 -
          14 * b ^ 11 * y ^ 8 + 22 * b ^ 11 * y ^ 6 - 30 * b ^ 11 * y ^ 4 - 42 * b ^ 11 * y ^ 2 +
          7 * b ^ 9 * y ^ 8 - 6 * b ^ 9 * y ^ 6 - 38 * b ^ 9 * y ^ 4 - 182 * b ^ 9 * y ^ 2 -
          5 * b ^ 9 + 82 * b ^ 7 * y ^ 6 - 6 * b ^ 7 * y ^ 4 - 306 * b ^ 7 * y ^ 2 - 26 * b ^ 7 +
          175 * b ^ 5 * y ^ 4 - 178 * b ^ 5 * y ^ 2 - 61 * b ^ 5 + 100 * b ^ 3 * y ^ 2 -
          36 * b ^ 3 + 32 * b) /
          (-32 * unitKerrKappa b * (1 + b ^ 2 * y ^ 2) ^ 4)) =
        fun y =>
          ((7 * b ^ 13 - 14 * b ^ 11 + 7 * b ^ 9) * y ^ 8 +
           (-2 * b ^ 13 + 22 * b ^ 11 - 6 * b ^ 9 + 82 * b ^ 7) * y ^ 6 +
           (-5 * b ^ 13 - 30 * b ^ 11 - 38 * b ^ 9 - 6 * b ^ 7 + 175 * b ^ 5) * y ^ 4 +
           (-42 * b ^ 11 - 182 * b ^ 9 - 306 * b ^ 7 - 178 * b ^ 5 + 100 * b ^ 3) * y ^ 2 +
           (-5 * b ^ 9 - 26 * b ^ 7 - 61 * b ^ 5 - 36 * b ^ 3 + 32 * b)) /
          (-32 * unitKerrKappa b * (1 + b ^ 2 * y ^ 2) ^ 4) := by ext y; ring
    rw [hfn]
    exact (hpoly8 _ _ _ _ _).div (contDiff_const.mul (hd_den.pow 4))
      fun y => mul_ne_zero (mul_ne_zero (by norm_num) hkap_ne) (pow_ne_zero 4 (hden_ne y))

private lemma contDiffOn_cylPhiDeg2 {n : WithTop ℕ∞} (b : ℝ) (hb : |b| < 1) :
    ContDiffOn ℝ n (cylPhiDeg2 b) cylBand4 := by
  have hc0 := contDiffOn_coord4 (n := n) 0 cylBand4
  have hc1 := contDiffOn_coord4 (n := n) 1 cylBand4
  have hc2 := contDiffOn_coord4 (n := n) 2 cylBand4
  have hE2 : ContDiffOn ℝ n (kerrExpWeight b 2) cylBand4 :=
    Real.contDiff_exp.comp_contDiffOn (contDiffOn_const.mul (hc1.sub contDiffOn_const))
  have hΦ2 : ContDiffOn ℝ n (fun x : Vec4 => cylPhi2 b (projH4 x)) cylBand4 := by
    have hfn : (fun x : Vec4 => cylPhi2 b (projH4 x)) = fun x : Vec4 =>
        kerrExpWeight b 2 x • ∑ μ : Fin 4, (cylPhi2_1D b (x 2) μ) • basisVec4 μ := by
      ext x i; fin_cases i <;>
        simp [cylPhi2, kerrExpWeight_projH4, projH4_two, Fin.sum_univ_four, basisVec4_apply]
    rw [hfn]
    exact hE2.smul (ContDiffOn.sum fun μ _ =>
      ((contDiff_cylPhi2_1D_coord b hb μ).comp_contDiffOn hc2).smul contDiffOn_const)
  exact (contDiffOn_cylPhiDeg1 b).add (((contDiffOn_const.mul (hc0.pow 2))).smul hΦ2)

private lemma cylPhiDeg2_apply (b : ℝ) (x : Vec4) (μ : Fin 4) :
    cylPhiDeg2 b x μ = cylPhiDeg1 b x μ +
      (1 / 2 : ℝ) * (x 0) ^ 2 * (kerrExpWeight b 2 x * cylPhi2_1D b (x 2) μ) := by
  simp [cylPhiDeg2, cylPhi2, kerrExpWeight_projH4, projH4_two, mul_assoc]

private lemma pderiv4_all_cylPhiDeg2 (b : ℝ) (hb : |b| < 1) (w : Vec4) (μ : Fin 4) :
    pderiv4 0 (fun x => cylPhiDeg2 b x μ) w =
      kerrExpWeight b 1 w * cylPhi1_1D b (w 2) μ +
        (w 0) * kerrExpWeight b 2 w * cylPhi2_1D b (w 2) μ ∧
    pderiv4 1 (fun x => cylPhiDeg2 b x μ) w =
      (mkVec4 1 0 0 (unitKerrOmH b)) μ +
        (w 0) * unitKerrKappa b * kerrExpWeight b 1 w * cylPhi1_1D b (w 2) μ +
        (w 0) ^ 2 * unitKerrKappa b * kerrExpWeight b 2 w * cylPhi2_1D b (w 2) μ ∧
    pderiv4 2 (fun x => cylPhiDeg2 b x μ) w =
      (basisVec4 2) μ +
        (w 0) * kerrExpWeight b 1 w * cylPhi1DerivZ_1D b (w 2) μ +
        (1 / 2 : ℝ) * (w 0) ^ 2 * kerrExpWeight b 2 w * cylPhi2DerivZ_1D b (w 2) μ ∧
    pderiv4 3 (fun x => cylPhiDeg2 b x μ) w = (basisVec4 3) μ := by
  have hc0 := (coordCLM4 0).differentiableAt (x := w)
  have hc2 := (coordCLM4 2).differentiableAt (x := w)
  have hE2 : DifferentiableAt ℝ (kerrExpWeight b 2) w :=
    (contDiff_kerrExpWeight b 2).differentiable (by simp [smoothOrder]) w
  have hp2 : DifferentiableAt ℝ (fun x : Vec4 => cylPhi2_1D b (x 2) μ) w :=
    DifferentiableAt.comp (g := fun y => cylPhi2_1D b y μ) w
      (hasDerivAt_cylPhi2_1D b hb (w 2) μ).differentiableAt hc2
  have hd_diff : DifferentiableAt ℝ (fun x => cylPhiDeg2 b x μ) w := by
    have hfn : (fun x => cylPhiDeg2 b x μ) = fun x => cylPhiDeg1 b x μ +
        (1 / 2 : ℝ) * (x 0) ^ 2 * (kerrExpWeight b 2 x * cylPhi2_1D b (x 2) μ) :=
      funext fun x => cylPhiDeg2_apply b x μ
    rw [hfn]
    exact (differentiableAt_cylPhiDeg1_coord b w μ).add
      (((hc0.pow 2).const_mul (1 / 2 : ℝ)).fun_mul (hE2.fun_mul hp2))
  set c_base : ℝ := w 1 * (mkVec4 1 0 0 (unitKerrOmH b)) μ +
    (unitKerrRPlus b * (basisVec4 1) μ + w 2 * (basisVec4 2) μ +
      (w 3 - unitKerrOmH b) * (basisVec4 3) μ)
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine pderiv4_eq_of_hasDerivAt hd_diff ?_
    have hfn : (fun s : ℝ => cylPhiDeg2 b (w + s • basisVec4 0) μ) =
        fun s : ℝ => (c_base + (w 0 + s) * (kerrExpWeight b 1 w * cylPhi1_1D b (w 2) μ)) +
          (1 / 2 : ℝ) * (w 0 + s) ^ 2 * (kerrExpWeight b 2 w * cylPhi2_1D b (w 2) μ) := by
      ext s
      have hE1s : kerrExpWeight b 1 (w + s • basisVec4 0) = kerrExpWeight b 1 w := by
        simp [kerrExpWeight, basisVec4_apply]
      have hE2s : kerrExpWeight b 2 (w + s • basisVec4 0) = kerrExpWeight b 2 w := by
        simp [kerrExpWeight, basisVec4_apply]
      rw [cylPhiDeg2_apply, cylPhiDeg1_apply, hE1s, hE2s]
      dsimp only [c_base]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, basisVec4_apply,
        Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero]
    rw [hfn]
    have hlin_s : HasDerivAt (fun s : ℝ => w 0 + s) 1 0 :=
      (hasDerivAt_id (0 : ℝ)).const_add (w 0)
    have hsq_s : HasDerivAt (fun s : ℝ => (w 0 + s) ^ 2) (2 * (w 0)) 0 := by
      have h1 : HasDerivAt (fun s : ℝ => (w 0 + s) * (w 0 + s)) (2 * (w 0)) 0 :=
        (hlin_s.fun_mul hlin_s).congr_deriv (by ring)
      simpa only [sq] using h1
    exact (((hlin_s.mul_const _).const_add c_base).fun_add
      ((hsq_s.const_mul (1 / 2 : ℝ)).mul_const _)).congr_deriv (by ring)
  · refine pderiv4_eq_of_hasDerivAt hd_diff ?_
    have hE1_line : HasDerivAt (fun s : ℝ => kerrExpWeight b 1 (w + s • basisVec4 1))
        (unitKerrKappa b * kerrExpWeight b 1 w) 0 := by
      have h1 := hasDerivAt_ray4
        ((contDiff_kerrExpWeight b 1).differentiable (by simp [smoothOrder]) w) 1
      rw [pderiv4_one_kerrExpWeight, one_mul] at h1; exact h1
    have hE2_line : HasDerivAt (fun s : ℝ => kerrExpWeight b 2 (w + s • basisVec4 1))
        (2 * unitKerrKappa b * kerrExpWeight b 2 w) 0 := by
      have h2 := hasDerivAt_ray4
        ((contDiff_kerrExpWeight b 2).differentiable (by simp [smoothOrder]) w) 1
      rw [pderiv4_one_kerrExpWeight] at h2; exact h2
    have hfn : (fun s : ℝ => cylPhiDeg2 b (w + s • basisVec4 1) μ) =
        fun s : ℝ => (c_base + s * (mkVec4 1 0 0 (unitKerrOmH b)) μ) +
          (w 0 * cylPhi1_1D b (w 2) μ) * kerrExpWeight b 1 (w + s • basisVec4 1) +
          ((1 / 2 : ℝ) * (w 0) ^ 2 * cylPhi2_1D b (w 2) μ) *
            kerrExpWeight b 2 (w + s • basisVec4 1) := by
      ext s
      rw [cylPhiDeg2_apply, cylPhiDeg1_apply]
      dsimp only [c_base]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, basisVec4_apply,
        Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero]
      ring
    rw [hfn]
    exact (((((hasDerivAt_id (0 : ℝ)).mul_const _).const_add c_base).fun_add
      (hE1_line.const_mul _)).fun_add (hE2_line.const_mul _)).congr_deriv (by ring)
  · refine pderiv4_eq_of_hasDerivAt hd_diff ?_
    have hz1 : HasDerivAt (fun s : ℝ => cylPhi1_1D b (w 2 + s) μ)
        (cylPhi1DerivZ_1D b (w 2) μ) 0 := by
      have h1 : HasDerivAt (fun y => cylPhi1_1D b y μ) (cylPhi1DerivZ_1D b (w 2) μ) (w 2 + 0) := by
        rw [add_zero]; exact hasDerivAt_cylPhi1_1D b (w 2) μ
      exact (h1.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add (w 2))).congr_deriv (by ring)
    have hz2 : HasDerivAt (fun s : ℝ => cylPhi2_1D b (w 2 + s) μ)
        (cylPhi2DerivZ_1D b (w 2) μ) 0 := by
      have h2 : HasDerivAt (fun y => cylPhi2_1D b y μ) (cylPhi2DerivZ_1D b (w 2) μ) (w 2 + 0) := by
        rw [add_zero]; exact hasDerivAt_cylPhi2_1D b hb (w 2) μ
      exact (h2.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add (w 2))).congr_deriv (by ring)
    have hfn : (fun s : ℝ => cylPhiDeg2 b (w + s • basisVec4 2) μ) =
        fun s : ℝ => (c_base + s * (basisVec4 2) μ) +
          (w 0 * kerrExpWeight b 1 w) * cylPhi1_1D b (w 2 + s) μ +
          ((1 / 2 : ℝ) * (w 0) ^ 2 * kerrExpWeight b 2 w) * cylPhi2_1D b (w 2 + s) μ := by
      ext s
      have hE1 : kerrExpWeight b 1 (w + s • basisVec4 2) = kerrExpWeight b 1 w := by
        simp [kerrExpWeight, basisVec4_apply]
      have hE2s : kerrExpWeight b 2 (w + s • basisVec4 2) = kerrExpWeight b 2 w := by
        simp [kerrExpWeight, basisVec4_apply]
      rw [cylPhiDeg2_apply, cylPhiDeg1_apply, hE1, hE2s]
      dsimp only [c_base]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, basisVec4_apply,
        Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero]
      ring
    rw [hfn]
    exact (((((hasDerivAt_id (0 : ℝ)).mul_const _).const_add c_base).fun_add
      (hz1.const_mul _)).fun_add (hz2.const_mul _)).congr_deriv (by ring)
  · refine pderiv4_eq_of_hasDerivAt hd_diff ?_
    have hfn : (fun s : ℝ => cylPhiDeg2 b (w + s • basisVec4 3) μ) =
        fun s : ℝ => cylPhiDeg2 b w μ + s * (basisVec4 3) μ := by
      ext s
      have hE1 : kerrExpWeight b 1 (w + s • basisVec4 3) = kerrExpWeight b 1 w := by
        simp [kerrExpWeight, basisVec4_apply]
      have hE2s : kerrExpWeight b 2 (w + s • basisVec4 3) = kerrExpWeight b 2 w := by
        simp [kerrExpWeight, basisVec4_apply]
      rw [cylPhiDeg2_apply, cylPhiDeg1_apply, cylPhiDeg2_apply, cylPhiDeg1_apply, hE1, hE2s]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, basisVec4_apply,
        Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero]
      ring
    rw [hfn]
    exact (((hasDerivAt_id (0 : ℝ)).mul_const _).const_add (cylPhiDeg2 b w μ)).congr_deriv
      (by ring)

/-- Reusable 1D second-order jets of the 5 nontrivial cylindrical Kerr metric entries along
`s ↦ cylPhiDeg2 b (p + s • basisVec4 0)` at `{p 0 = 0}`, simplified once to compact rational
forms in `S = 1 + b^2 * z^2`, `p2_1 = cylPhi2_1D b z 1`, and `p2_2 = cylPhi2_1D b z 2`. -/
private lemma hasJet2At_cylPhiDeg2_metric (b z E : ℝ) (hz : |z| < 1) :
    let S := 1 + b ^ 2 * z ^ 2
    let p2_1 := cylPhi2_1D b z 1
    let p2_2 := cylPhi2_1D b z 2
    let r_s : ℝ → ℝ := fun s =>
      unitKerrRPlus b + s * (E * cylPhi1_1D b z 1) + (1 / 2 : ℝ) * s ^ 2 * (E ^ 2 * p2_1)
    let z_s : ℝ → ℝ := fun s => z + (1 / 2 : ℝ) * s ^ 2 * (E ^ 2 * p2_2)
    let Sig_s : ℝ → ℝ := fun s => (r_s s) ^ 2 + (unitKerrSpin b) ^ 2 * (z_s s) ^ 2
    HasJet2At (fun s => -(1 - 2 * 1 * r_s s / Sig_s s))
      ((1 + b ^ 2 - S) / S)
      (-E * (S - 2) * (1 + b ^ 2) ^ 3 / S ^ 3)
      (E ^ 2 * (1 + b ^ 2) * ((S ^ 4 - 2 * S ^ 3) * (1 + b ^ 2) * p2_1 -
        4 * S ^ 3 * b ^ 2 * z * p2_2 + (16 - 12 * S) * (1 + b ^ 2) ^ 4) / (2 * S ^ 5)) ∧
    HasJet2At (fun s => (1 - (z_s s) ^ 2) * (-2 * 1 * unitKerrSpin b * r_s s / Sig_s s))
      (2 * b * (z ^ 2 - 1) / S)
      (-2 * E * b * (S - 2) * (1 + b ^ 2) ^ 2 * (z ^ 2 - 1) / S ^ 3)
      (E ^ 2 * b * ((S ^ 4 - 2 * S ^ 3) * (1 + b ^ 2) * (z ^ 2 - 1) * p2_1 +
        4 * S ^ 3 * z * (S - b ^ 2 * (z ^ 2 - 1)) * p2_2 +
        (16 - 12 * S) * (1 + b ^ 2) ^ 4 * (z ^ 2 - 1)) / S ^ 5) ∧
    HasJet2At (fun s => (1 - (z_s s) ^ 2) * (-unitKerrSpin b))
      (2 * b * (z ^ 2 - 1) / (1 + b ^ 2))
      0
      (4 * E ^ 2 * b * z * p2_2 / (1 + b ^ 2)) ∧
    HasJet2At (fun s => Sig_s s / (1 - (z_s s) ^ 2))
      (4 * S / ((1 + b ^ 2) ^ 2 * (1 - z ^ 2)))
      (-8 * E / (S * (1 - z ^ 2)))
      (4 * E ^ 2 * (2 * S ^ 3 * z * p2_2 - 2 * S ^ 2 * b ^ 2 * z * (z ^ 2 - 1) * p2_2 -
        S ^ 2 * (1 + b ^ 2) * (z ^ 2 - 1) * p2_1 - 2 * (1 + b ^ 2) ^ 4 * (z ^ 2 - 1)) /
        (S ^ 2 * (1 + b ^ 2) ^ 2 * (1 - z ^ 2) ^ 2)) ∧
    HasJet2At
      (fun s => (1 - (z_s s) ^ 2) *
        ((((r_s s) ^ 2 + (unitKerrSpin b) ^ 2) ^ 2 -
          (unitKerrSpin b) ^ 2 * kerrDelta 1 (unitKerrSpin b) (r_s s) * (1 - (z_s s) ^ 2)) /
          Sig_s s))
      (4 * (1 - z ^ 2) / S)
      (4 * E * (z ^ 2 - 1) *
        (S * (-b ^ 2 * (b ^ 2 - 1) * (z ^ 2 - 1) + 4 * b ^ 2 + 4) - 2 * (1 + b ^ 2) ^ 2) / S ^ 3)
      (2 * E ^ 2 * (-4 * S ^ 4 * z * (1 + b ^ 2) * p2_2 +
        S ^ 2 * (z ^ 2 - 1) * (b ^ 2 * (z ^ 2 - 1) * (S ^ 2 * (b ^ 2 - 1) * p2_1 -
          4 * (1 + b ^ 2) ^ 3) - 16 * (1 + b ^ 2) ^ 3 -
          4 * (1 + b ^ 2) * (S ^ 2 * p2_1 + 2 * (1 + b ^ 2) ^ 3)) +
        8 * S * (1 + b ^ 2) ^ 3 * (z ^ 2 - 1) *
          (-b ^ 2 * (b ^ 2 - 1) * (z ^ 2 - 1) + 4 * b ^ 2 + 4) +
        2 * (1 + b ^ 2) * (z ^ 2 - 1) *
          (2 * S ^ 3 * b ^ 2 * z * p2_2 + S ^ 3 * (1 + b ^ 2) * p2_1 +
            (2 * S - 8) * (1 + b ^ 2) ^ 4)) / (S ^ 5 * (1 + b ^ 2))) := by
  intro S p2_1 p2_2 r_s z_s Sig_s
  have hb2_ne : 1 + b ^ 2 ≠ 0 := by positivity
  have hSig_ne : 1 + b ^ 2 * z ^ 2 ≠ 0 := by positivity
  have hlt := abs_lt.mp hz
  have h1mz2_ne : 1 - z ^ 2 ≠ 0 := by
    have hfac : 1 - z ^ 2 = (1 - z) * (1 + z) := by ring
    rw [hfac]; exact mul_ne_zero (by linarith [hlt.2]) (by linarith [hlt.1])
  have hj_r : HasJet2At r_s (unitKerrRPlus b) (E * cylPhi1_1D b z 1) (E ^ 2 * p2_1) :=
    HasJet2At.quad _ _ _
  have hj_z : HasJet2At z_s z 0 (E ^ 2 * p2_2) := HasJet2At.only_quad _ _
  have hj_1mz2 : HasJet2At (fun s => 1 - (z_s s) ^ 2) (1 - z ^ 2) 0 (-(2 * z * (E ^ 2 * p2_2))) := by
    have h := (HasJet2At.const 1).sub hj_z.sq
    rcases h with ⟨h0, f', hf'0, hev, hf'2⟩
    exact ⟨h0, f', by linarith [hf'0], hev, hf'2.congr_deriv (by ring)⟩
  have hj_Sig : HasJet2At Sig_s
      ((unitKerrRPlus b) ^ 2 + (unitKerrSpin b) ^ 2 * z ^ 2)
      (2 * unitKerrRPlus b * (E * cylPhi1_1D b z 1))
      (2 * unitKerrRPlus b * (E ^ 2 * p2_1) + 2 * (E * cylPhi1_1D b z 1) ^ 2 +
        2 * (unitKerrSpin b) ^ 2 * z * (E ^ 2 * p2_2)) := by
    have h := hj_r.sq.add (hj_z.sq.const_mul ((unitKerrSpin b) ^ 2))
    rcases h with ⟨h0, f', hf'0, hev, hf'2⟩
    exact ⟨h0, f', by linear_combination hf'0, hev, hf'2.congr_deriv (by ring)⟩
  have hSig0_ne : (unitKerrRPlus b) ^ 2 + (unitKerrSpin b) ^ 2 * z ^ 2 ≠ 0 := by
    unfold unitKerrRPlus unitKerrSpin; positivity
  have hDel0 : (unitKerrRPlus b) ^ 2 - 2 * 1 * unitKerrRPlus b + (unitKerrSpin b) ^ 2 = 0 := by
    unfold unitKerrRPlus unitKerrSpin; field_simp [hb2_ne]; ring
  have hj_Del : HasJet2At (fun s => kerrDelta 1 (unitKerrSpin b) (r_s s))
      0
      ((2 * unitKerrRPlus b - 2) * (E * cylPhi1_1D b z 1))
      ((2 * unitKerrRPlus b - 2) * (E ^ 2 * p2_1) + 2 * (E * cylPhi1_1D b z 1) ^ 2) := by
    have h := (hj_r.sq.sub (hj_r.const_mul (2 * 1))).add (HasJet2At.const ((unitKerrSpin b) ^ 2))
    change HasJet2At (fun s => kerrDelta 1 (unitKerrSpin b) (r_s s)) _ _ _ at h
    rcases h with ⟨h0, f', hf'0, hev, hf'2⟩
    exact ⟨by linear_combination h0 + hDel0, f', by linear_combination hf'0, hev,
      hf'2.congr_deriv (by ring)⟩
  have hj_ra2 := (hj_r.sq.add (HasJet2At.const ((unitKerrSpin b) ^ 2))).sq
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (((HasJet2At.const 1).sub ((hj_r.const_mul (2 * 1)).div hj_Sig hSig0_ne)).neg).congr_vals
      (by dsimp only [cylPhi1_1D, mkVec4_one, S]; unfold unitKerrRPlus unitKerrSpin;
          field_simp [hb2_ne, hSig_ne]; ring)
      (by dsimp only [cylPhi1_1D, mkVec4_one, S]; unfold unitKerrRPlus unitKerrSpin;
          field_simp [hb2_ne, hSig_ne]; ring)
      (by dsimp only [cylPhi1_1D, mkVec4_one, S]; unfold unitKerrRPlus unitKerrSpin;
          field_simp [hb2_ne, hSig_ne]; ring)
  · exact (hj_1mz2.mul ((hj_r.const_mul (-2 * 1 * unitKerrSpin b)).div hj_Sig hSig0_ne)).congr_vals
      (by dsimp only [cylPhi1_1D, mkVec4_one, S]; unfold unitKerrRPlus unitKerrSpin;
          field_simp [hb2_ne, hSig_ne]; ring)
      (by dsimp only [cylPhi1_1D, mkVec4_one, S]; unfold unitKerrRPlus unitKerrSpin;
          field_simp [hb2_ne, hSig_ne]; ring)
      (by dsimp only [cylPhi1_1D, mkVec4_one, S]; unfold unitKerrRPlus unitKerrSpin;
          field_simp [hb2_ne, hSig_ne]; ring)
  · exact (hj_1mz2.mul (HasJet2At.const (-unitKerrSpin b))).congr_vals
      (by unfold unitKerrSpin; field_simp [hb2_ne]; ring)
      (by unfold unitKerrSpin; ring)
      (by unfold unitKerrSpin; field_simp [hb2_ne]; ring)
  · exact (hj_Sig.div hj_1mz2 h1mz2_ne).congr_vals
      (by dsimp only [cylPhi1_1D, mkVec4_one, S]; unfold unitKerrRPlus unitKerrSpin;
          field_simp [hb2_ne, h1mz2_ne]; ring)
      (by dsimp only [cylPhi1_1D, mkVec4_one, S]; unfold unitKerrRPlus unitKerrSpin;
          field_simp [hb2_ne, h1mz2_ne, hSig_ne]; ring)
      (by dsimp only [cylPhi1_1D, mkVec4_one, S]; unfold unitKerrRPlus unitKerrSpin;
          field_simp [hb2_ne, h1mz2_ne, hSig_ne]; ring)
  · exact (hj_1mz2.mul
      ((hj_ra2.sub ((hj_Del.const_mul ((unitKerrSpin b) ^ 2)).mul hj_1mz2)).div
        hj_Sig hSig0_ne)).congr_vals
      (by dsimp only [cylPhi1_1D, mkVec4_one, S]; unfold unitKerrRPlus unitKerrSpin;
          field_simp [hb2_ne, hSig_ne]; ring)
      (by dsimp only [cylPhi1_1D, mkVec4_one, S]; unfold unitKerrRPlus unitKerrSpin;
          field_simp [hb2_ne, hSig_ne]; ring)
      (by dsimp only [cylPhi1_1D, mkVec4_one, S]; unfold unitKerrRPlus unitKerrSpin;
          field_simp [hb2_ne, hSig_ne]; ring)

/-- Common ray-expansion setup for `pullbackSym2_4 (cylPhiDeg2 b) (kerrIngoingCylMetric4 1 (unitKerrSpin b))`
at `p ∈ cylSlab4 c` (`p 0 = 0`). -/
private lemma cylPhiDeg2_pullback_ray_setup (b : ℝ) (hb : |b| < 1) (c : Bool)
    {p : Vec4} (hp : p ∈ cylSlab4 c) (hp0 : p 0 = 0) :
    let g_cyl := kerrIngoingCylMetric4 1 (unitKerrSpin b)
    let h_B := pullbackSym2_4 (cylPhiDeg2 b) g_cyl
    let z := p 2
    let E := kerrExpWeight b 1 p
    let r_s : ℝ → ℝ := fun s =>
      unitKerrRPlus b + s * (E * cylPhi1_1D b z 1) + (1 / 2 : ℝ) * s ^ 2 * (E ^ 2 * cylPhi2_1D b z 1)
    let z_s : ℝ → ℝ := fun s => z + (1 / 2 : ℝ) * s ^ 2 * (E ^ 2 * cylPhi2_1D b z 2)
    let Sig_s : ℝ → ℝ := fun s => (r_s s) ^ 2 + (unitKerrSpin b) ^ 2 * (z_s s) ^ 2
    (∃ U_B : Set Vec4, IsOpen U_B ∧ p ∈ U_B ∧
      ∀ a d : Fin 4, ContDiffOn ℝ 2 (fun w => h_B w a d) U_B) ∧
    (∀ μ : Fin 4, HasJet2At
      (fun s => pderiv4 0 (fun w => cylPhiDeg2 b w μ) (p + s • basisVec4 0))
      (E * cylPhi1_1D b z μ) (E ^ 2 * cylPhi2_1D b z μ) 0) ∧
    (∀ μ : Fin 4, HasJet2At
      (fun s => pderiv4 1 (fun w => cylPhiDeg2 b w μ) (p + s • basisVec4 0))
      ((mkVec4 1 0 0 (unitKerrOmH b)) μ)
      (unitKerrKappa b * E * cylPhi1_1D b z μ)
      (2 * unitKerrKappa b * E ^ 2 * cylPhi2_1D b z μ)) ∧
    (∀ μ : Fin 4, HasJet2At
      (fun s => pderiv4 2 (fun w => cylPhiDeg2 b w μ) (p + s • basisVec4 0))
      ((basisVec4 2) μ) (E * cylPhi1DerivZ_1D b z μ) (E ^ 2 * cylPhi2DerivZ_1D b z μ)) ∧
    (∀ μ : Fin 4, HasJet2At
      (fun s => pderiv4 3 (fun w => cylPhiDeg2 b w μ) (p + s • basisVec4 0))
      ((basisVec4 3) μ) 0 0) ∧
    (∀ (a d : Fin 4), (fun s => h_B (p + s • basisVec4 0) a d) = fun s =>
      ((-(1 - 2 * 1 * r_s s / Sig_s s)) *
        (pderiv4 a (fun w => cylPhiDeg2 b w 0) (p + s • basisVec4 0) *
         pderiv4 d (fun w => cylPhiDeg2 b w 0) (p + s • basisVec4 0))) +
      (pderiv4 a (fun w => cylPhiDeg2 b w 0) (p + s • basisVec4 0) *
         pderiv4 d (fun w => cylPhiDeg2 b w 1) (p + s • basisVec4 0) +
       pderiv4 a (fun w => cylPhiDeg2 b w 1) (p + s • basisVec4 0) *
         pderiv4 d (fun w => cylPhiDeg2 b w 0) (p + s • basisVec4 0)) +
      (((1 - (z_s s) ^ 2) * (-2 * 1 * unitKerrSpin b * r_s s / Sig_s s)) *
        (pderiv4 a (fun w => cylPhiDeg2 b w 0) (p + s • basisVec4 0) *
           pderiv4 d (fun w => cylPhiDeg2 b w 3) (p + s • basisVec4 0) +
         pderiv4 a (fun w => cylPhiDeg2 b w 3) (p + s • basisVec4 0) *
           pderiv4 d (fun w => cylPhiDeg2 b w 0) (p + s • basisVec4 0))) +
      (((1 - (z_s s) ^ 2) * (-unitKerrSpin b)) *
        (pderiv4 a (fun w => cylPhiDeg2 b w 1) (p + s • basisVec4 0) *
           pderiv4 d (fun w => cylPhiDeg2 b w 3) (p + s • basisVec4 0) +
         pderiv4 a (fun w => cylPhiDeg2 b w 3) (p + s • basisVec4 0) *
           pderiv4 d (fun w => cylPhiDeg2 b w 1) (p + s • basisVec4 0))) +
      ((Sig_s s / (1 - (z_s s) ^ 2)) *
        (pderiv4 a (fun w => cylPhiDeg2 b w 2) (p + s • basisVec4 0) *
         pderiv4 d (fun w => cylPhiDeg2 b w 2) (p + s • basisVec4 0))) +
      (((1 - (z_s s) ^ 2) *
        ((((r_s s) ^ 2 + (unitKerrSpin b) ^ 2) ^ 2 -
          (unitKerrSpin b) ^ 2 * kerrDelta 1 (unitKerrSpin b) (r_s s) * (1 - (z_s s) ^ 2)) /
          Sig_s s)) *
        (pderiv4 a (fun w => cylPhiDeg2 b w 3) (p + s • basisVec4 0) *
         pderiv4 d (fun w => cylPhiDeg2 b w 3) (p + s • basisVec4 0)))) := by
  intro g_cyl h_B z E r_s z_s Sig_s
  have hp_band : |p 2| < 1 := cylSlab4_sub_band c hp
  let U_B : Set Vec4 :=
    {w ∈ cylSlab4 c | 0 < (cylPhiDeg2 b w) 1 ∧ |(cylPhiDeg2 b w) 2| < 1}
  have hΦ2_cd3 : ContDiffOn ℝ 3 (cylPhiDeg2 b) (cylSlab4 c) :=
    (contDiffOn_cylPhiDeg2 (n := (3 : WithTop ℕ∞)) b hb).mono (cylSlab4_sub_band c)
  have hUB_open : IsOpen U_B := by
    have h1 : IsOpen {w ∈ cylSlab4 c | 0 < (cylPhiDeg2 b w) 1} := by
      rw [isOpen_iff_mem_nhds]
      intro w ⟨hwS, hwpos⟩
      have hcont : ContinuousOn (fun u : Vec4 => (cylPhiDeg2 b u) 1) (cylSlab4 c) :=
        (((coordCLM4 1).contDiff.comp_contDiffOn hΦ2_cd3).continuousOn)
      exact Filter.inter_mem ((isOpen_cylSlab4 c).mem_nhds hwS)
        ((hcont.continuousAt ((isOpen_cylSlab4 c).mem_nhds hwS)).preimage_mem_nhds
          (isOpen_Ioi.mem_nhds hwpos))
    have h2 : IsOpen {w ∈ cylSlab4 c | |(cylPhiDeg2 b w) 2| < 1} := by
      rw [isOpen_iff_mem_nhds]
      intro w ⟨hwS, hwb⟩
      have hcont : ContinuousOn (fun u : Vec4 => |(cylPhiDeg2 b u) 2|) (cylSlab4 c) :=
        continuous_abs.comp_continuousOn
          (((coordCLM4 2).contDiff.comp_contDiffOn hΦ2_cd3).continuousOn)
      exact Filter.inter_mem ((isOpen_cylSlab4 c).mem_nhds hwS)
        ((hcont.continuousAt ((isOpen_cylSlab4 c).mem_nhds hwS)).preimage_mem_nhds
          (isOpen_Iio.mem_nhds hwb))
    have hUB_eq : U_B = {w ∈ cylSlab4 c | 0 < (cylPhiDeg2 b w) 1} ∩
        {w ∈ cylSlab4 c | |(cylPhiDeg2 b w) 2| < 1} := by
      ext w; simp only [U_B, mem_inter_iff, Set.mem_ofPred]; tauto
    rw [hUB_eq]; exact h1.inter h2
  have hp_UB : p ∈ U_B := by
    refine ⟨hp, ?_, ?_⟩
    · have heq : (cylPhiDeg2 b p) 1 = unitKerrRPlus b := by
        rw [cylPhiDeg2_apply, cylPhiDeg1_apply, hp0]
        simp only [basisVec4_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, mkVec4_one]
        ring
      rw [heq]; unfold unitKerrRPlus; positivity
    · have heq : (cylPhiDeg2 b p) 2 = p 2 := by
        rw [cylPhiDeg2_apply, cylPhiDeg1_apply, hp0]
        simp only [basisVec4_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, mkVec4_two]
        ring
      rw [heq]; exact hp_band
  have hhB_cd2 : ∀ a d : Fin 4, ContDiffOn ℝ 2 (fun w => h_B w a d) U_B := fun a d =>
    contDiffOn_pullbackSym2_4_nat 2 hUB_open
      (hΦ2_cd3.mono fun _ hw => hw.1)
      (fun _ hw => hw.2)
      (fun μ ν => (contDiffOn_kerrIngoingCylMetric4 1 (unitKerrSpin b) μ ν).of_le
        (WithTop.coe_le_coe.mpr le_top))
      a d
  have hE2_eq : kerrExpWeight b 2 p = E ^ 2 := (kerrExpWeight_one_sq b p).symm
  have hzs : ∀ s : ℝ, (p + s • basisVec4 0) 2 = z := fun s => by simp [z, basisVec4_apply]
  have hus : ∀ s : ℝ, (p + s • basisVec4 0) 0 = s := fun s => by simp [hp0, basisVec4_apply]
  have hE1s : ∀ s : ℝ, kerrExpWeight b 1 (p + s • basisVec4 0) = E := fun s => by
    simp [E, kerrExpWeight, basisVec4_apply]
  have hE2s : ∀ s : ℝ, kerrExpWeight b 2 (p + s • basisVec4 0) = E ^ 2 := fun s => by
    rw [← hE2_eq]; simp [kerrExpWeight, basisVec4_apply]
  have hray_pt : ∀ s : ℝ,
      (cylPhiDeg2 b (p + s • basisVec4 0)) 1 = r_s s ∧
      (cylPhiDeg2 b (p + s • basisVec4 0)) 2 = z_s s := by
    intro s
    constructor
    · rw [cylPhiDeg2_apply, cylPhiDeg1_apply, hE1s s, hE2s s, hzs s, hus s]
      simp only [r_s, basisVec4_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, mkVec4_one]
      ring
    · rw [cylPhiDeg2_apply, cylPhiDeg1_apply, hE1s s, hE2s s, hzs s, hus s]
      simp only [z_s, cylPhi1_1D, basisVec4_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        mkVec4_two]
      ring
  have hray_jac : ∀ (s : ℝ) (μ : Fin 4),
      pderiv4 0 (fun w => cylPhiDeg2 b w μ) (p + s • basisVec4 0) =
        E * cylPhi1_1D b z μ + s * (E ^ 2 * cylPhi2_1D b z μ) ∧
      pderiv4 1 (fun w => cylPhiDeg2 b w μ) (p + s • basisVec4 0) =
        (mkVec4 1 0 0 (unitKerrOmH b)) μ + s * (unitKerrKappa b * E * cylPhi1_1D b z μ) +
          (1 / 2 : ℝ) * s ^ 2 * (2 * unitKerrKappa b * E ^ 2 * cylPhi2_1D b z μ) ∧
      pderiv4 2 (fun w => cylPhiDeg2 b w μ) (p + s • basisVec4 0) =
        (basisVec4 2) μ + s * (E * cylPhi1DerivZ_1D b z μ) +
          (1 / 2 : ℝ) * s ^ 2 * (E ^ 2 * cylPhi2DerivZ_1D b z μ) ∧
      pderiv4 3 (fun w => cylPhiDeg2 b w μ) (p + s • basisVec4 0) = (basisVec4 3) μ := by
    intro s μ
    obtain ⟨t0, t1, t2, t3⟩ := pderiv4_all_cylPhiDeg2 b hb (p + s • basisVec4 0) μ
    rw [t0, t1, t2, t3, hE1s s, hE2s s, hzs s, hus s]
    exact ⟨by ring, by ring, by ring, rfl⟩
  refine ⟨⟨U_B, hUB_open, hp_UB, hhB_cd2⟩, fun μ => ?_, fun μ => ?_, fun μ => ?_, fun μ => ?_,
    fun a d => ?_⟩
  · have hfn : (fun s => pderiv4 0 (fun w => cylPhiDeg2 b w μ) (p + s • basisVec4 0)) =
        fun s => E * cylPhi1_1D b z μ + s * (E ^ 2 * cylPhi2_1D b z μ) :=
      funext fun s => (hray_jac s μ).1
    rw [hfn]; exact HasJet2At.lin _ _
  · have hfn : (fun s => pderiv4 1 (fun w => cylPhiDeg2 b w μ) (p + s • basisVec4 0)) =
        fun s => (mkVec4 1 0 0 (unitKerrOmH b)) μ + s * (unitKerrKappa b * E * cylPhi1_1D b z μ) +
          (1 / 2 : ℝ) * s ^ 2 * (2 * unitKerrKappa b * E ^ 2 * cylPhi2_1D b z μ) :=
      funext fun s => (hray_jac s μ).2.1
    rw [hfn]; exact HasJet2At.quad _ _ _
  · have hfn : (fun s => pderiv4 2 (fun w => cylPhiDeg2 b w μ) (p + s • basisVec4 0)) =
        fun s => (basisVec4 2) μ + s * (E * cylPhi1DerivZ_1D b z μ) +
          (1 / 2 : ℝ) * s ^ 2 * (E ^ 2 * cylPhi2DerivZ_1D b z μ) :=
      funext fun s => (hray_jac s μ).2.2.1
    rw [hfn]; exact HasJet2At.quad _ _ _
  · have hfn : (fun s => pderiv4 3 (fun w => cylPhiDeg2 b w μ) (p + s • basisVec4 0)) =
        fun _ => (basisVec4 3) μ := funext fun s => (hray_jac s μ).2.2.2
    rw [hfn]; exact HasJet2At.const _
  · ext s; dsimp only [h_B]; rw [pullbackSym2_4_apply]
    simp only [Fin.sum_univ_four, Fin.isValue, g_cyl, kerrIngoingCylMetric4,
      cylSym2OfPolarData4, kerrIngoingPolarData4, kerrSigma, (hray_pt s).1, (hray_pt s).2,
      Sig_s, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    ring

private lemma cylPhiDeg2_pullback_eval_ord1 (b : ℝ) (hb : |b| < 1) (c : Bool)
    {p : Vec4} (hp : p ∈ cylSlab4 c) (hp0 : p 0 = 0) :
    let g_cyl := kerrIngoingCylMetric4 1 (unitKerrSpin b)
    let h_B := pullbackSym2_4 (cylPhiDeg2 b) g_cyl
    let J_C := cylUnitKerrVacJet b
    pderiv4 0 (fun w => h_B w 0 0) p = 0 ∧
    pderiv4 0 (fun w => h_B w 0 1) p = -4 * (J_C.Ω₀ p) ^ 2 * J_C.w1 p ∧
    pderiv4 0 (fun w => h_B w 0 2) p = 0 ∧
    pderiv4 0 (fun w => h_B w 0 3) p = 0 := by
  intro g_cyl h_B J_C
  have hp_band : |p 2| < 1 := cylSlab4_sub_band c hp
  obtain ⟨⟨U_B, hUB_open, hp_UB, hhB_cd2⟩, hcol0, hcol1, hcol2, hcol3, hfn_pb⟩ :=
    cylPhiDeg2_pullback_ray_setup b hb c hp hp0
  set z := p 2
  set E := kerrExpWeight b 1 p
  have hΩ_sq : (J_C.Ω₀ p) ^ 2 = E := kerrExpWeight_half_sq b p
  have hw1_eq : J_C.w1 p = E * cylKerrW1_1D b z := rfl
  obtain ⟨hj_g00, hj_g03, hj_g13, hj_g22, hj_g33⟩ := hasJet2At_cylPhiDeg2_metric b z E hp_band
  set S := 1 + b ^ 2 * z ^ 2 with hS_def
  have hb2_ne : 1 + b ^ 2 ≠ 0 := by positivity
  have hS_ne : S ≠ 0 := by dsimp [S]; positivity
  have h1mb2_ne : 1 - b ^ 2 ≠ 0 := by have hblt := abs_lt.mp hb; nlinarith [hblt.1, hblt.2]
  have hlt := abs_lt.mp hp_band
  have h1mz2_ne : 1 - z ^ 2 ≠ 0 := by
    have hfac : 1 - z ^ 2 = (1 - z) * (1 + z) := by ring
    rw [hfac]; exact mul_ne_zero (by dsimp [z]; linarith [hlt.2]) (by dsimp [z]; linarith [hlt.1])
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hj_tot :=
      (((((hj_g00.mul ((hcol0 0).mul (hcol0 0))).add
        (((hcol0 0).mul (hcol0 1)).add ((hcol0 1).mul (hcol0 0)))).add
        (hj_g03.mul (((hcol0 0).mul (hcol0 3)).add ((hcol0 3).mul (hcol0 0))))).add
        (hj_g13.mul (((hcol0 1).mul (hcol0 3)).add ((hcol0 3).mul (hcol0 1))))).add
        (hj_g22.mul ((hcol0 2).mul (hcol0 2)))).add
        (hj_g33.mul ((hcol0 3).mul (hcol0 3)))
    rw [← hfn_pb 0 0] at hj_tot
    rw [pderiv4_one_of_hasJet2At hUB_open (hhB_cd2 0 0) hp_UB hj_tot]
    dsimp only [cylPhi1_1D, cylPhi2_1D]
    simp only [mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three, ← hS_def]
    unfold unitKerrKappa
    field_simp [hb2_ne, h1mb2_ne, h1mz2_ne, hS_ne]; dsimp only [S]; ring
  · have hj_tot :=
      (((((hj_g00.mul ((hcol0 0).mul (hcol1 0))).add
        (((hcol0 0).mul (hcol1 1)).add ((hcol0 1).mul (hcol1 0)))).add
        (hj_g03.mul (((hcol0 0).mul (hcol1 3)).add ((hcol0 3).mul (hcol1 0))))).add
        (hj_g13.mul (((hcol0 1).mul (hcol1 3)).add ((hcol0 3).mul (hcol1 1))))).add
        (hj_g22.mul ((hcol0 2).mul (hcol1 2)))).add
        (hj_g33.mul ((hcol0 3).mul (hcol1 3)))
    rw [← hfn_pb 0 1] at hj_tot
    rw [pderiv4_one_of_hasJet2At hUB_open (hhB_cd2 0 1) hp_UB hj_tot, hΩ_sq, hw1_eq]
    dsimp only [cylKerrW1_1D, cylPhi1_1D, cylPhi2_1D]
    simp only [mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three, ← hS_def]
    unfold unitKerrOmH unitKerrKappa
    field_simp [hb2_ne, h1mb2_ne, h1mz2_ne, hS_ne]; dsimp only [S]; ring
  · have hj_tot :=
      (((((hj_g00.mul ((hcol0 0).mul (hcol2 0))).add
        (((hcol0 0).mul (hcol2 1)).add ((hcol0 1).mul (hcol2 0)))).add
        (hj_g03.mul (((hcol0 0).mul (hcol2 3)).add ((hcol0 3).mul (hcol2 0))))).add
        (hj_g13.mul (((hcol0 1).mul (hcol2 3)).add ((hcol0 3).mul (hcol2 1))))).add
        (hj_g22.mul ((hcol0 2).mul (hcol2 2)))).add
        (hj_g33.mul ((hcol0 3).mul (hcol2 3)))
    rw [← hfn_pb 0 2] at hj_tot
    rw [pderiv4_one_of_hasJet2At hUB_open (hhB_cd2 0 2) hp_UB hj_tot]
    dsimp only [cylPhi1_1D, cylPhi1DerivZ_1D, cylPhi2_1D]
    simp only [mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three, basisVec4_apply,
      Fin.isValue, Fin.reduceEq, ↓reduceIte, ← hS_def]
    unfold unitKerrKappa
    field_simp [hb2_ne, h1mb2_ne, h1mz2_ne, hS_ne]; dsimp only [S]; ring
  · have hj_tot :=
      (((((hj_g00.mul ((hcol0 0).mul (hcol3 0))).add
        (((hcol0 0).mul (hcol3 1)).add ((hcol0 1).mul (hcol3 0)))).add
        (hj_g03.mul (((hcol0 0).mul (hcol3 3)).add ((hcol0 3).mul (hcol3 0))))).add
        (hj_g13.mul (((hcol0 1).mul (hcol3 3)).add ((hcol0 3).mul (hcol3 1))))).add
        (hj_g22.mul ((hcol0 2).mul (hcol3 2)))).add
        (hj_g33.mul ((hcol0 3).mul (hcol3 3)))
    rw [← hfn_pb 0 3] at hj_tot
    rw [pderiv4_one_of_hasJet2At hUB_open (hhB_cd2 0 3) hp_UB hj_tot]
    dsimp only [cylPhi1_1D, cylPhi2_1D]
    simp only [mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three, basisVec4_apply,
      Fin.isValue, Fin.reduceEq, ↓reduceIte, ← hS_def]
    unfold unitKerrKappa
    field_simp [hb2_ne, h1mb2_ne, h1mz2_ne, hS_ne]; dsimp only [S]; ring

private lemma cylPhiDeg2_pullback_eval_ord2a (b : ℝ) (hb : |b| < 1) (c : Bool)
    {p : Vec4} (hp : p ∈ cylSlab4 c) (hp0 : p 0 = 0) :
    let g_cyl := kerrIngoingCylMetric4 1 (unitKerrSpin b)
    let h_B := pullbackSym2_4 (cylPhiDeg2 b) g_cyl
    let J_C := cylUnitKerrVacJet b
    pderiv4 0 (pderiv4 0 (fun w => h_B w 1 1)) p =
      2 * (J_C.g22 p * (J_C.b12 p) ^ 2 + J_C.g33 p * (J_C.b13 p) ^ 2) ∧
    pderiv4 0 (pderiv4 0 (fun w => h_B w 1 2)) p =
      -(J_C.g22 p * J_C.b22 p + 2 * (J_C.k22 p * J_C.b12 p + J_C.k23 p * J_C.b13 p)) ∧
    pderiv4 0 (pderiv4 0 (fun w => h_B w 1 3)) p =
      -(J_C.g33 p * J_C.b23 p + 2 * (J_C.k23 p * J_C.b12 p + J_C.k33 p * J_C.b13 p)) := by
  intro g_cyl h_B J_C
  have hp_band : |p 2| < 1 := cylSlab4_sub_band c hp
  obtain ⟨⟨U_B, hUB_open, hp_UB, hhB_cd2⟩, hcol0, hcol1, hcol2, hcol3, hfn_pb⟩ :=
    cylPhiDeg2_pullback_ray_setup b hb c hp hp0
  set z := p 2
  set E := kerrExpWeight b 1 p
  have hE2_eq : kerrExpWeight b 2 p = E ^ 2 := (kerrExpWeight_one_sq b p).symm
  have hg22_eq : J_C.g22 p = cylKerrG22_1D b z := rfl
  have hg33_eq : J_C.g33 p = cylKerrG33_1D b z := rfl
  have hb12_eq : J_C.b12 p = E * cylKerrB12_1D b z := rfl
  have hb13_eq : J_C.b13 p = E * cylKerrB13_1D b z := rfl
  have hk22_eq : J_C.k22 p = E * cylKerrK22_1D b z := rfl
  have hk23_eq : J_C.k23 p = E * cylKerrK23_1D b z := rfl
  have hk33_eq : J_C.k33 p = E * cylKerrK33_1D b z := rfl
  have hb22_eq : J_C.b22 p = E ^ 2 * cylKerrB22_1D b z := by
    change kerrExpWeight b 2 p * cylKerrB22_1D b z = _; rw [hE2_eq]
  have hb23_eq : J_C.b23 p = E ^ 2 * cylKerrB23_1D b z := by
    change kerrExpWeight b 2 p * cylKerrB23_1D b z = _; rw [hE2_eq]
  obtain ⟨hj_g00, hj_g03, hj_g13, hj_g22, hj_g33⟩ := hasJet2At_cylPhiDeg2_metric b z E hp_band
  set S := 1 + b ^ 2 * z ^ 2 with hS_def
  have hb2_ne : 1 + b ^ 2 ≠ 0 := by positivity
  have hS_ne : S ≠ 0 := by dsimp [S]; positivity
  have h1mb2_ne : 1 - b ^ 2 ≠ 0 := by have hblt := abs_lt.mp hb; nlinarith [hblt.1, hblt.2]
  have hlt := abs_lt.mp hp_band
  have h1mz2_ne : 1 - z ^ 2 ≠ 0 := by
    have hfac : 1 - z ^ 2 = (1 - z) * (1 + z) := by ring
    rw [hfac]; exact mul_ne_zero (by dsimp [z]; linarith [hlt.2]) (by dsimp [z]; linarith [hlt.1])
  have hzm1_ne : z ^ 2 - 1 ≠ 0 := fun h => h1mz2_ne (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · have hj_tot :=
      (((((hj_g00.mul ((hcol1 0).mul (hcol1 0))).add
        (((hcol1 0).mul (hcol1 1)).add ((hcol1 1).mul (hcol1 0)))).add
        (hj_g03.mul (((hcol1 0).mul (hcol1 3)).add ((hcol1 3).mul (hcol1 0))))).add
        (hj_g13.mul (((hcol1 1).mul (hcol1 3)).add ((hcol1 3).mul (hcol1 1))))).add
        (hj_g22.mul ((hcol1 2).mul (hcol1 2)))).add
        (hj_g33.mul ((hcol1 3).mul (hcol1 3)))
    rw [← hfn_pb 1 1] at hj_tot
    rw [pderiv4_two_of_hasJet2At hUB_open (hhB_cd2 1 1) hp_UB hj_tot,
      hg22_eq, hg33_eq, hb12_eq, hb13_eq]
    simp only [mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three,
      mul_zero, zero_mul, add_zero, zero_add]
    dsimp only [cylKerrG22_1D, cylKerrG33_1D, cylKerrB12_1D, cylKerrB13_1D, cylPhi1_1D, cylPhi2_1D]
    simp only [mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three, ← hS_def]
    unfold unitKerrOmH unitKerrKappa
    field_simp [hb2_ne, h1mb2_ne, h1mz2_ne, hS_ne]; dsimp only [S]; ring
  · have hj_tot :=
      (((((hj_g00.mul ((hcol1 0).mul (hcol2 0))).add
        (((hcol1 0).mul (hcol2 1)).add ((hcol1 1).mul (hcol2 0)))).add
        (hj_g03.mul (((hcol1 0).mul (hcol2 3)).add ((hcol1 3).mul (hcol2 0))))).add
        (hj_g13.mul (((hcol1 1).mul (hcol2 3)).add ((hcol1 3).mul (hcol2 1))))).add
        (hj_g22.mul ((hcol1 2).mul (hcol2 2)))).add
        (hj_g33.mul ((hcol1 3).mul (hcol2 3)))
    rw [← hfn_pb 1 2] at hj_tot
    rw [pderiv4_two_of_hasJet2At hUB_open (hhB_cd2 1 2) hp_UB hj_tot,
      hg22_eq, hb22_eq, hk22_eq, hk23_eq, hb12_eq, hb13_eq]
    simp only [mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three, basisVec4_apply,
      Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add]
    dsimp only [cylKerrG22_1D, cylKerrB22_1D, cylKerrK22_1D, cylKerrK23_1D, cylKerrB12_1D,
      cylKerrB13_1D, cylPhi1_1D, cylPhi1DerivZ_1D, cylPhi2_1D, cylPhi2DerivZ_1D]
    simp only [mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three, ← hS_def]
    unfold unitKerrOmH unitKerrKappa
    field_simp [hb2_ne, h1mb2_ne, h1mz2_ne, hzm1_ne, hS_ne]; dsimp only [S]; ring
  · have hj_tot :=
      (((((hj_g00.mul ((hcol1 0).mul (hcol3 0))).add
        (((hcol1 0).mul (hcol3 1)).add ((hcol1 1).mul (hcol3 0)))).add
        (hj_g03.mul (((hcol1 0).mul (hcol3 3)).add ((hcol1 3).mul (hcol3 0))))).add
        (hj_g13.mul (((hcol1 1).mul (hcol3 3)).add ((hcol1 3).mul (hcol3 1))))).add
        (hj_g22.mul ((hcol1 2).mul (hcol3 2)))).add
        (hj_g33.mul ((hcol1 3).mul (hcol3 3)))
    rw [← hfn_pb 1 3] at hj_tot
    rw [pderiv4_two_of_hasJet2At hUB_open (hhB_cd2 1 3) hp_UB hj_tot,
      hg33_eq, hb23_eq, hk23_eq, hk33_eq, hb12_eq, hb13_eq]
    simp only [mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three, basisVec4_apply,
      Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add]
    dsimp only [cylKerrG33_1D, cylKerrB23_1D, cylKerrK23_1D, cylKerrK33_1D, cylKerrB12_1D,
      cylKerrB13_1D, cylPhi1_1D, cylPhi2_1D]
    simp only [mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three, ← hS_def]
    unfold unitKerrOmH unitKerrKappa
    field_simp [hb2_ne, h1mb2_ne, h1mz2_ne, hS_ne]; dsimp only [S]; ring

private lemma cylPhiDeg2_pullback_eval_ord2b (b : ℝ) (hb : |b| < 1) (c : Bool)
    {p : Vec4} (hp : p ∈ cylSlab4 c) (hp0 : p 0 = 0) :
    let g_cyl := kerrIngoingCylMetric4 1 (unitKerrSpin b)
    let h_B := pullbackSym2_4 (cylPhiDeg2 b) g_cyl
    let J_C := cylUnitKerrVacJet b
    pderiv4 0 (pderiv4 0 (fun w => h_B w 2 2)) p = J_C.h22 p ∧
    pderiv4 0 (pderiv4 0 (fun w => h_B w 2 3)) p = J_C.h23 p ∧
    pderiv4 0 (pderiv4 0 (fun w => h_B w 3 3)) p = J_C.h33 p := by
  intro g_cyl h_B J_C
  have hp_band : |p 2| < 1 := cylSlab4_sub_band c hp
  obtain ⟨⟨U_B, hUB_open, hp_UB, hhB_cd2⟩, hcol0, hcol1, hcol2, hcol3, hfn_pb⟩ :=
    cylPhiDeg2_pullback_ray_setup b hb c hp hp0
  set z := p 2
  set E := kerrExpWeight b 1 p
  have hE2_eq : kerrExpWeight b 2 p = E ^ 2 := (kerrExpWeight_one_sq b p).symm
  have hh22_eq : J_C.h22 p = E ^ 2 * cylKerrH22_1D b z := by
    change kerrExpWeight b 2 p * cylKerrH22_1D b z = _; rw [hE2_eq]
  have hh23_eq : J_C.h23 p = E ^ 2 * cylKerrH23_1D b z := by
    change kerrExpWeight b 2 p * cylKerrH23_1D b z = _; rw [hE2_eq]
  have hh33_eq : J_C.h33 p = E ^ 2 * cylKerrH33_1D b z := by
    change kerrExpWeight b 2 p * cylKerrH33_1D b z = _; rw [hE2_eq]
  obtain ⟨hj_g00, hj_g03, hj_g13, hj_g22, hj_g33⟩ := hasJet2At_cylPhiDeg2_metric b z E hp_band
  set S := 1 + b ^ 2 * z ^ 2 with hS_def
  have hb2_ne : 1 + b ^ 2 ≠ 0 := by positivity
  have hS_ne : S ≠ 0 := by dsimp [S]; positivity
  have h1mb2_ne : 1 - b ^ 2 ≠ 0 := by have hblt := abs_lt.mp hb; nlinarith [hblt.1, hblt.2]
  have hlt := abs_lt.mp hp_band
  have h1mz2_ne : 1 - z ^ 2 ≠ 0 := by
    have hfac : 1 - z ^ 2 = (1 - z) * (1 + z) := by ring
    rw [hfac]; exact mul_ne_zero (by dsimp [z]; linarith [hlt.2]) (by dsimp [z]; linarith [hlt.1])
  have hzm1_ne : z ^ 2 - 1 ≠ 0 := fun h => h1mz2_ne (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · have hj_tot :=
      (((((hj_g00.mul ((hcol2 0).mul (hcol2 0))).add
        (((hcol2 0).mul (hcol2 1)).add ((hcol2 1).mul (hcol2 0)))).add
        (hj_g03.mul (((hcol2 0).mul (hcol2 3)).add ((hcol2 3).mul (hcol2 0))))).add
        (hj_g13.mul (((hcol2 1).mul (hcol2 3)).add ((hcol2 3).mul (hcol2 1))))).add
        (hj_g22.mul ((hcol2 2).mul (hcol2 2)))).add
        (hj_g33.mul ((hcol2 3).mul (hcol2 3)))
    rw [← hfn_pb 2 2] at hj_tot
    rw [pderiv4_two_of_hasJet2At hUB_open (hhB_cd2 2 2) hp_UB hj_tot, hh22_eq]
    simp only [basisVec4_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      mul_zero, zero_mul, add_zero, zero_add]
    dsimp only [cylKerrH22_1D, cylPhi1_1D, cylPhi1DerivZ_1D, cylPhi2_1D, cylPhi2DerivZ_1D]
    simp only [mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three, ← hS_def]
    unfold unitKerrKappa
    field_simp [hb2_ne, h1mb2_ne, h1mz2_ne, hzm1_ne, hS_ne]; dsimp only [S]; ring
  · have hj_tot :=
      (((((hj_g00.mul ((hcol2 0).mul (hcol3 0))).add
        (((hcol2 0).mul (hcol3 1)).add ((hcol2 1).mul (hcol3 0)))).add
        (hj_g03.mul (((hcol2 0).mul (hcol3 3)).add ((hcol2 3).mul (hcol3 0))))).add
        (hj_g13.mul (((hcol2 1).mul (hcol3 3)).add ((hcol2 3).mul (hcol3 1))))).add
        (hj_g22.mul ((hcol2 2).mul (hcol3 2)))).add
        (hj_g33.mul ((hcol2 3).mul (hcol3 3)))
    rw [← hfn_pb 2 3] at hj_tot
    rw [pderiv4_two_of_hasJet2At hUB_open (hhB_cd2 2 3) hp_UB hj_tot, hh23_eq]
    simp only [basisVec4_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      mul_zero, zero_mul, add_zero, zero_add]
    dsimp only [cylKerrH23_1D, cylPhi1_1D, cylPhi1DerivZ_1D, cylPhi2_1D, cylPhi2DerivZ_1D]
    simp only [mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three, ← hS_def]
    unfold unitKerrKappa
    field_simp [hb2_ne, h1mb2_ne, h1mz2_ne, hzm1_ne, hS_ne]; dsimp only [S]; ring
  · have hj_tot :=
      (((((hj_g00.mul ((hcol3 0).mul (hcol3 0))).add
        (((hcol3 0).mul (hcol3 1)).add ((hcol3 1).mul (hcol3 0)))).add
        (hj_g03.mul (((hcol3 0).mul (hcol3 3)).add ((hcol3 3).mul (hcol3 0))))).add
        (hj_g13.mul (((hcol3 1).mul (hcol3 3)).add ((hcol3 3).mul (hcol3 1))))).add
        (hj_g22.mul ((hcol3 2).mul (hcol3 2)))).add
        (hj_g33.mul ((hcol3 3).mul (hcol3 3)))
    rw [← hfn_pb 3 3] at hj_tot
    rw [pderiv4_two_of_hasJet2At hUB_open (hhB_cd2 3 3) hp_UB hj_tot, hh33_eq]
    simp only [basisVec4_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      mul_zero, zero_mul, add_zero, zero_add]
    dsimp only [cylKerrH33_1D, cylPhi1_1D, cylPhi2_1D]
    simp only [mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three, ← hS_def]
    unfold unitKerrKappa
    field_simp [hb2_ne, h1mb2_ne, h1mz2_ne, hzm1_ne, hS_ne]; dsimp only [S]; ring

/-- Complete 1D evaluation of the 10 first and second `u`-derivatives at `{u = 0}` of
`pullbackSym2_4 (cylPhiDeg2 b) (kerrIngoingCylMetric4 1 (unitKerrSpin b))`. -/
private lemma cylPhiDeg2_pullback_eval (b : ℝ) (hb : |b| < 1) (c : Bool)
    {p : Vec4} (hp : p ∈ cylSlab4 c) (hp0 : p 0 = 0) :
    let g_cyl := kerrIngoingCylMetric4 1 (unitKerrSpin b)
    let h_B := pullbackSym2_4 (cylPhiDeg2 b) g_cyl
    let J_C := cylUnitKerrVacJet b
    pderiv4 0 (fun w => h_B w 0 0) p = 0 ∧
    pderiv4 0 (fun w => h_B w 0 1) p = -4 * (J_C.Ω₀ p) ^ 2 * J_C.w1 p ∧
    pderiv4 0 (fun w => h_B w 0 2) p = 0 ∧
    pderiv4 0 (fun w => h_B w 0 3) p = 0 ∧
    pderiv4 0 (pderiv4 0 (fun w => h_B w 1 1)) p =
      2 * (J_C.g22 p * (J_C.b12 p) ^ 2 + J_C.g33 p * (J_C.b13 p) ^ 2) ∧
    pderiv4 0 (pderiv4 0 (fun w => h_B w 1 2)) p =
      -(J_C.g22 p * J_C.b22 p + 2 * (J_C.k22 p * J_C.b12 p + J_C.k23 p * J_C.b13 p)) ∧
    pderiv4 0 (pderiv4 0 (fun w => h_B w 1 3)) p =
      -(J_C.g33 p * J_C.b23 p + 2 * (J_C.k23 p * J_C.b12 p + J_C.k33 p * J_C.b13 p)) ∧
    pderiv4 0 (pderiv4 0 (fun w => h_B w 2 2)) p = J_C.h22 p ∧
    pderiv4 0 (pderiv4 0 (fun w => h_B w 2 3)) p = J_C.h23 p ∧
    pderiv4 0 (pderiv4 0 (fun w => h_B w 3 3)) p = J_C.h33 p := by
  obtain ⟨e00, e01, e02, e03⟩ := cylPhiDeg2_pullback_eval_ord1 b hb c hp hp0
  obtain ⟨e11, e12, e13⟩ := cylPhiDeg2_pullback_eval_ord2a b hb c hp hp0
  obtain ⟨e22, e23, e33⟩ := cylPhiDeg2_pullback_eval_ord2b b hb c hp hp0
  exact ⟨e00, e01, e02, e03, e11, e12, e13, e22, e23, e33⟩

/-- General second-order cylindrical collar comparison for `doubleNullCubicCollarJet4` with
arbitrary smooth `w1_init`:
1. `pderiv4 1 J.w1 (cylToStereo4 c q) = unitKerrKappa b * (cylUnitKerrVacJet b).w1 q` for every
   `q ∈ cylSlab4 c` with `q 0 = 0`;
2. wherever `(cylPullbackJetData4 c J).w1 = (cylUnitKerrVacJet b).w1` on `{q ∈ cylSlab4 c | q 0 = 0}`,
   all five Stage-4..5 fields `(b22, b23, h22, h23, h33)` of `cylPullbackJetData4 c J` coincide with
   those of `cylUnitKerrVacJet b` on `{q ∈ cylSlab4 c | q 0 = 0}`. -/
private lemma cylPullback_cubicCollar_w1_ode_and_stage45 (b : ℝ) (hb : |b| < 1) (c : Bool)
    {w1_init : Vec4 → ℝ}
    (hw1 : ContDiffOn ℝ (((0 + 11 : ℕ) : ℕ∞) : WithTop ℕ∞) w1_init (cylH4 0 2)) :
    let hS := unitKerrSliceData b hb c
    let J := doubleNullCubicCollarJet4 (r := 0) hS hw1 (fun _ => 0)
    let J_P := cylPullbackJetData4 c J
    let J_C := cylUnitKerrVacJet b
    (∀ q ∈ cylSlab4 c, q 0 = 0 →
      pderiv4 1 J.w1 (cylToStereo4 c q) = unitKerrKappa b * J_C.w1 q) ∧
    ((∀ q ∈ cylSlab4 c, q 0 = 0 → J_P.w1 q = J_C.w1 q) →
      ∀ q ∈ cylSlab4 c, q 0 = 0 →
        J_C.b22 q = J_P.b22 q ∧ J_C.b23 q = J_P.b23 q ∧
        J_C.h22 q = J_P.h22 q ∧ J_C.h23 q = J_P.h23 q ∧ J_C.h33 q = J_P.h33 q) := by
  intro hS J J_P J_C
  let g_K := kerrIngoingPolarMetric4 c 1 (unitKerrSpin b)
  let g_cyl := kerrIngoingCylMetric4 1 (unitKerrSpin b)
  let Φ₀ := horizonSlicePhi0 1 (unitKerrSpin b) 1
  let κ := kerrSurfaceGravity 1 (unitKerrSpin b)
  have hκ_eq : κ = unitKerrKappa b := kerrSurfaceGravity_unit_eq (le_of_lt hb)
  let hw2 : ContDiffOn ℝ (((0 + 4 : ℕ) : ℕ∞) : WithTop ℕ∞)
      (fun _ : Vec4 => (0 : ℝ)) (cylH4 0 2) := contDiffOn_const
  let Φ_col := doubleNullCubicCollarPhi4 (r := 0) hS hw1 (fun _ => 0)
  obtain ⟨hΦ_cd4, hJ_cd4, hJ_proj⟩ := contDiffOn_doubleNullCubicCollar4 hS hw1 hw2
  have hJ_cd2 : JetDataContDiffOn4 2 0 2 J := hJ_cd4.of_le (by omega)
  have hopen_cyl := isOpen_cylH4 0 2
  have hopen_slab := isOpen_cylSlab4 c
  have hT_cd3 : ContDiffOn ℝ 3 (cylToStereo4 c) (cylSlab4 c) :=
    (contDiffOn_cylToStereo4 (n := (3 : WithTop ℕ∞)) c).mono (cylSlab4_sub_band c)
  have hΦ2_cd3 : ContDiffOn ℝ 3 (cylPhiDeg2 b) (cylSlab4 c) :=
    (contDiffOn_cylPhiDeg2 (n := (3 : WithTop ℕ∞)) b hb).mono (cylSlab4_sub_band c)
  have hJT_indep0 : ∀ z ∈ cylSlab4 c, ∀ t : ℝ, z + t • basisVec4 0 ∈ cylSlab4 c →
      jacobianMat4 (cylToStereo4 c) (z + t • basisVec4 0) = jacobianMat4 (cylToStereo4 c) z := by
    intro z hz t hzt
    rw [jacobianMat4_cylToStereo4 c (cylSlab4_sub_band c hzt),
      jacobianMat4_cylToStereo4 c (cylSlab4_sub_band c hz)]
    simp [basisVec4_apply]
  -- Stage-0..2 agreement between `J_C` and `J_P` across `cylSlab4 c` (`J.toStage2` is `w1_init`-independent):
  have hst02 : ∀ x ∈ cylSlab4 c,
      J_C.Ω₀ x = J_P.Ω₀ x ∧ J_C.g22 x = J_P.g22 x ∧ J_C.g23 x = J_P.g23 x ∧
      J_C.g33 x = J_P.g33 x ∧ J_C.b12 x = J_P.b12 x ∧ J_C.b13 x = J_P.b13 x ∧
      J_C.k22 x = J_P.k22 x ∧ J_C.k23 x = J_P.k23 x ∧ J_C.k33 x = J_P.k33 x := by
    intro x hx
    obtain ⟨e1, e2, e3, e4⟩ := cylPullback_unitKerrVacJet_stage0_on b hb c (cylSlab4_sub_band c hx)
    obtain ⟨e5, e6, e7, e8, e9⟩ := cylPullback_unitKerrVacJet_stage12_on b hb c hx
    exact ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩
  -- Open neighborhood `S ⊆ cylSlab4 c` around `{q ∈ cylSlab4 c | q 0 = 0}`:
  let Ψ_B : Vec4 → Vec4 := cylToStereo4 c ∘ cylPhiDeg2 b
  let Ψ_A : Vec4 → Vec4 := Φ_col ∘ cylToStereo4 c
  let S_band : Set Vec4 := {w ∈ cylSlab4 c | |(cylPhiDeg2 b w) 2| < 1}
  have hSband_open : IsOpen S_band := by
    rw [isOpen_iff_mem_nhds]
    intro w ⟨hwS, hwb⟩
    have hcont : ContinuousOn (fun u : Vec4 => |(cylPhiDeg2 b u) 2|) (cylSlab4 c) :=
      continuous_abs.comp_continuousOn (((coordCLM4 2).contDiff.comp_contDiffOn hΦ2_cd3).continuousOn)
    exact Filter.inter_mem (hopen_slab.mem_nhds hwS)
      ((hcont.continuousAt (hopen_slab.mem_nhds hwS)).preimage_mem_nhds (isOpen_Iio.mem_nhds hwb))
  have hΨB_cd_band : ContDiffOn ℝ 3 Ψ_B S_band :=
    (contDiffOn_cylToStereo4 (n := (3 : WithTop ℕ∞)) c).comp
      (hΦ2_cd3.mono fun _ hw => hw.1) (fun _ hw => hw.2)
  have hΨA_cd_slab : ContDiffOn ℝ 3 Ψ_A (cylSlab4 c) :=
    (hΦ_cd4.of_le (by norm_num)).comp hT_cd3 (mapsTo_cylToStereo4_cylH4_02 c)
  let S_B : Set Vec4 := {w ∈ S_band | Ψ_B w ∈ kerrPositiveRadiusDomain4}
  have hSB_open : IsOpen S_B :=
    isOpen_inter_preimage_of_continuousOn hSband_open hS.isOpen_UK hΨB_cd_band.continuousOn
  let S_A : Set Vec4 := {w ∈ cylSlab4 c | Ψ_A w ∈ kerrPositiveRadiusDomain4}
  have hSA_open : IsOpen S_A :=
    isOpen_inter_preimage_of_continuousOn hopen_slab hS.isOpen_UK hΨA_cd_slab.continuousOn
  let S : Set Vec4 := S_B ∩ S_A
  have hS_open : IsOpen S := hSB_open.inter hSA_open
  have hΨB_cd3 : ContDiffOn ℝ 3 Ψ_B S := hΨB_cd_band.mono fun _ hw => hw.1.1
  have hΨA_cd3 : ContDiffOn ℝ 3 Ψ_A S := hΨA_cd_slab.mono fun _ hw => hw.2.1
  have hΨB_maps : MapsTo Ψ_B S kerrPositiveRadiusDomain4 := fun _ hw => hw.1.2
  have hΨA_maps : MapsTo Ψ_A S kerrPositiveRadiusDomain4 := fun _ hw => hw.2.2
  have hΦ2_on_H : ∀ q : Vec4, q 0 = 0 → cylPhiDeg2 b q = cylPhi0 b q := by
    intro q hq0; ext μ
    fin_cases μ
    · simp [cylPhiDeg2_apply, cylPhiDeg1_apply, cylPhi0, hq0, basisVec4_apply]
    · simp [cylPhiDeg2_apply, cylPhiDeg1_apply, cylPhi0, hq0, basisVec4_apply]
    · simp [cylPhiDeg2_apply, cylPhiDeg1_apply, cylPhi0, hq0, basisVec4_apply]
    · simp [cylPhiDeg2_apply, cylPhiDeg1_apply, cylPhi0, hq0, basisVec4_apply]; ring
  have hH_in_S : ∀ q ∈ cylSlab4 c, q 0 = 0 → q ∈ S := by
    intro q hq hq0
    have hsq : cylToStereo4 c q ∈ cylH4 0 2 := mapsTo_cylToStereo4_cylH4_02 c hq
    have hsq0 : (cylToStereo4 c q) 0 = 0 := by simp [cylToStereo4, hq0]
    have hΦA_q : Ψ_A q = Φ₀ (cylToStereo4 c q) :=
      (doubleNullCubicCollar_osculation_at hS hw1 hw2 hsq hsq0).1
    have hΦB_q : Ψ_B q = Φ₀ (cylToStereo4 c q) := by
      dsimp [Ψ_B]; rw [hΦ2_on_H q hq0, cylToStereo4_cylPhi0 b (le_of_lt hb) c q]
    have hpos : Φ₀ (cylToStereo4 c q) ∈ kerrPositiveRadiusDomain4 := hS.Φ₀_maps hsq
    refine ⟨⟨⟨hq, ?_⟩, by rw [hΦB_q]; exact hpos⟩, ⟨hq, by rw [hΦA_q]; exact hpos⟩⟩
    rw [hΦ2_on_H q hq0]
    have hqb : |q 2| < 1 := cylSlab4_sub_band c hq
    simpa [cylPhi0] using hqb
  -- 0th and 1st order `u`-agreement of `Ψ_B` and `Ψ_A` along `{q ∈ S | q 0 = 0}`:
  have h0_on_H : ∀ q ∈ S, q 0 = 0 → Ψ_B q = Ψ_A q := by
    intro q hq hq0
    have hsq : cylToStereo4 c q ∈ cylH4 0 2 := mapsTo_cylToStereo4_cylH4_02 c hq.2.1
    have hsq0 : (cylToStereo4 c q) 0 = 0 := by simp [cylToStereo4, hq0]
    dsimp [Ψ_B, Ψ_A]
    rw [hΦ2_on_H q hq0, cylToStereo4_cylPhi0 b (le_of_lt hb) c q,
      ← (doubleNullCubicCollar_osculation_at hS hw1 hw2 hsq hsq0).1]
  have h1_on_H : ∀ q ∈ S, q 0 = 0 → ∀ α : Fin 4,
      pderiv4 0 (fun w => Ψ_B w α) q = pderiv4 0 (fun w => Ψ_A w α) q := by
    intro q hq hq0 α
    have hq_slab : q ∈ cylSlab4 c := hq.2.1
    have hq_band : |q 2| < 1 := cylSlab4_sub_band c hq_slab
    have hsq : cylToStereo4 c q ∈ cylH4 0 2 := mapsTo_cylToStereo4_cylH4_02 c hq_slab
    have hsq0 : (cylToStereo4 c q) 0 = 0 := by simp [cylToStereo4, hq0]
    have hdA : DifferentiableAt ℝ (fun y => Φ_col y α) (cylToStereo4 c q) :=
      (((coordCLM4 α).contDiff.comp_contDiffOn (hΦ_cd4.of_le (by norm_num))).contDiffAt
        (hopen_cyl.mem_nhds hsq)).differentiableAt one_ne_zero
    have hdT : DifferentiableAt ℝ (cylToStereo4 c) q :=
      ((hT_cd3.of_le (by norm_num)).contDiffAt (hopen_slab.mem_nhds hq_slab)).differentiableAt
        one_ne_zero
    have hpA : pderiv4 0 (fun w => Ψ_A w α) q =
        nullSlicePhi1 g_K Φ₀ (collarOmega0 1 κ) (cylToStereo4 c q) α := by
      dsimp [Ψ_A]
      rw [pderiv4_comp_shift (cylToStereo4_shift_basis0 c q) hdA hdT]
      exact (doubleNullCubicCollar_osculation_at hS hw1 hw2 hsq hsq0).2.1 α
    have hdB : DifferentiableAt ℝ (fun w => Ψ_B w α) q :=
      (((coordCLM4 α).contDiff.comp_contDiffOn hΨB_cd3).contDiffAt
        (hS_open.mem_nhds hq)).differentiableAt (by norm_num)
    have hpB : pderiv4 0 (fun w => Ψ_B w α) q =
        (fderiv ℝ (cylToStereo4 c) (cylPhi0 b q) (cylPhi1 b q)) α := by
      refine pderiv4_eq_of_hasDerivAt hdB ?_
      have hq0_band : |(cylPhi0 b q) 2| < 1 := by simpa [cylPhi0] using hq_band
      have hd_c : DifferentiableAt ℝ (cylToStereo4 c) (cylPhi0 b q) :=
        ((contDiffOn_cylToStereo4 (n := (1 : WithTop ℕ∞)) c).contDiffAt
          (isOpen_cylBand4.mem_nhds hq0_band)).differentiableAt one_ne_zero
      have hray1 : HasDerivAt (fun s : ℝ => cylPhi0 b q + s • cylPhi1 b q) (cylPhi1 b q) 0 := by
        have h0 := ((hasDerivAt_id (0 : ℝ)).smul_const (cylPhi1 b q)).const_add (cylPhi0 b q)
        rw [one_smul] at h0; exact h0
      have hsq0_d : HasDerivAt (fun s : ℝ => (1 / 2 : ℝ) * s ^ 2) 0 0 := by
        have h1 : HasDerivAt (fun s : ℝ => s * s) 0 0 :=
          ((hasDerivAt_id (0 : ℝ)).fun_mul (hasDerivAt_id (0 : ℝ))).congr_deriv (by dsimp only [id]; ring)
        have h2 : HasDerivAt (fun s : ℝ => s ^ 2) 0 0 := by simpa only [sq] using h1
        exact (h2.const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
      have hray2 : HasDerivAt (fun s : ℝ => ((1 / 2 : ℝ) * s ^ 2) • cylPhi2 b q) 0 0 := by
        have h0 := hsq0_d.smul_const (cylPhi2 b q)
        rw [zero_smul] at h0; exact h0
      have hray : HasDerivAt
          (fun s : ℝ => (cylPhi0 b q + s • cylPhi1 b q) + ((1 / 2 : ℝ) * s ^ 2) • cylPhi2 b q)
          (cylPhi1 b q) 0 := (hray1.add hray2).congr_deriv (add_zero _)
      have h0_pt : (cylPhi0 b q + (0 : ℝ) • cylPhi1 b q) +
          ((1 / 2 : ℝ) * (0 : ℝ) ^ 2) • cylPhi2 b q = cylPhi0 b q := by simp
      have hdc' : HasFDerivAt (fun z => (cylToStereo4 c z) α)
          ((coordCLM4 α).comp (fderiv ℝ (cylToStereo4 c) (cylPhi0 b q)))
          ((cylPhi0 b q + (0 : ℝ) • cylPhi1 b q) + ((1 / 2 : ℝ) * (0 : ℝ) ^ 2) • cylPhi2 b q) := by
        rw [h0_pt]; exact (coordCLM4 α).hasFDerivAt.comp (cylPhi0 b q) hd_c.hasFDerivAt
      have hcomp := hdc'.comp_hasDerivAt (0 : ℝ) hray
      have hfn : (fun s : ℝ => Ψ_B (q + s • basisVec4 0) α) =
          fun s : ℝ => cylToStereo4 c ((cylPhi0 b q + s • cylPhi1 b q) +
            ((1 / 2 : ℝ) * s ^ 2) • cylPhi2 b q) α := by
        ext s
        have hpr : projH4 (q + s • basisVec4 0) = q := by
          ext i; fin_cases i <;>
            simp [projH4_zero, projH4_one, projH4_two, projH4_three, hq0, basisVec4_apply]
        dsimp [Ψ_B, cylPhiDeg2, cylPhiDeg1]
        rw [hpr]; simp [hq0, basisVec4_apply]
      rw [hfn]; exact hcomp
    rw [hpB, hpA, fderiv_cylToStereo4_cylPhi1_eq_nullSlicePhi1 b hb c hq_band hq0]
  -- Relate `h_B := pullbackSym2_4 Ψ_B g_K` to `pullbackSym2_4 (cylPhiDeg2 b) g_cyl`, and
  -- `h_A := pullbackSym2_4 Ψ_A g_K` to `M_P := jetDoubleNullMetric4 J_P`:
  let h_B : Sym2Field4 := pullbackSym2_4 Ψ_B g_K
  let h_A : Sym2Field4 := pullbackSym2_4 Ψ_A g_K
  let M_P : Sym2Field4 := jetDoubleNullMetric4 J_P
  have hMP_cd2 : ∀ i j : Fin 4, ContDiffOn ℝ 2 (fun w => M_P w i j) (cylSlab4 c) := by
    intro i j
    have hpb_cd : ContDiffOn ℝ 2
        (fun w => pullbackSym2_4 (cylToStereo4 c) (jetDoubleNullMetric4 J) w i j) (cylSlab4 c) :=
      contDiffOn_pullbackSym2_4_nat 2 hopen_slab hT_cd3 (mapsTo_cylToStereo4_cylH4_02 c)
        (fun μ ν => contDiffOn_jetDoubleNullMetric4 hJ_cd2 μ ν) i j
    exact hpb_cd.congr fun w hw => by
      rw [pullback_cylToStereo4_jetDoubleNullMetric4_eq c J (cylSlab4_sub_band c hw)]
  have hB_eval : ∀ q ∈ cylSlab4 c, q 0 = 0 →
      pderiv4 0 (fun w => h_B w 0 0) q = 0 ∧
      pderiv4 0 (fun w => h_B w 0 1) q = -4 * (J_C.Ω₀ q) ^ 2 * J_C.w1 q ∧
      pderiv4 0 (fun w => h_B w 0 2) q = 0 ∧
      pderiv4 0 (fun w => h_B w 0 3) q = 0 ∧
      pderiv4 0 (pderiv4 0 (fun w => h_B w 1 1)) q =
        2 * (J_C.g22 q * (J_C.b12 q) ^ 2 + J_C.g33 q * (J_C.b13 q) ^ 2) ∧
      pderiv4 0 (pderiv4 0 (fun w => h_B w 1 2)) q =
        -(J_C.g22 q * J_C.b22 q + 2 * (J_C.k22 q * J_C.b12 q + J_C.k23 q * J_C.b13 q)) ∧
      pderiv4 0 (pderiv4 0 (fun w => h_B w 1 3)) q =
        -(J_C.g33 q * J_C.b23 q + 2 * (J_C.k23 q * J_C.b12 q + J_C.k33 q * J_C.b13 q)) ∧
      pderiv4 0 (pderiv4 0 (fun w => h_B w 2 2)) q = J_C.h22 q ∧
      pderiv4 0 (pderiv4 0 (fun w => h_B w 2 3)) q = J_C.h23 q ∧
      pderiv4 0 (pderiv4 0 (fun w => h_B w 3 3)) q = J_C.h33 q := by
    intro q hq hq0
    have hq_S : q ∈ S := hH_in_S q hq hq0
    have hev : ∀ i j : Fin 4,
        (fun w => h_B w i j) =ᶠ[𝓝 q] (fun w => pullbackSym2_4 (cylPhiDeg2 b) g_cyl w i j) ∧
        pderiv4 0 (fun w => h_B w i j) =ᶠ[𝓝 q]
          pderiv4 0 (fun w => pullbackSym2_4 (cylPhiDeg2 b) g_cyl w i j) := by
      intro i j
      have h0 : ∀ w ∈ S, h_B w i j = pullbackSym2_4 (cylPhiDeg2 b) g_cyl w i j := by
        intro w hw
        have hd_c : DifferentiableAt ℝ (cylToStereo4 c) (cylPhiDeg2 b w) :=
          ((contDiffOn_cylToStereo4 (n := (1 : WithTop ℕ∞)) c).contDiffAt
            (isOpen_cylBand4.mem_nhds hw.1.1.2)).differentiableAt one_ne_zero
        have hd_p2 : DifferentiableAt ℝ (cylPhiDeg2 b) w :=
          ((hΦ2_cd3.of_le (by norm_num)).contDiffAt (hopen_slab.mem_nhds hw.2.1)).differentiableAt
            one_ne_zero
        have hcomp := pullbackSym2_4_comp g_K hd_c hd_p2
        have hgk : pullbackSym2_4 (cylToStereo4 c) g_K (cylPhiDeg2 b w) = g_cyl (cylPhiDeg2 b w) :=
          pullback_cylToStereo4_eq c (kerrIngoingPolarData4 1 (unitKerrSpin b)) hw.1.1.2
        have h1 : pullbackSym2_4 (cylPhiDeg2 b) (pullbackSym2_4 (cylToStereo4 c) g_K) w =
            pullbackSym2_4 (cylPhiDeg2 b) g_cyl w := by
          unfold pullbackSym2_4 at hgk ⊢; rw [hgk]
        exact congr_fun (congr_fun (hcomp.trans h1) i) j
      refine ⟨Filter.eventually_of_mem (hS_open.mem_nhds hq_S) h0, ?_⟩
      filter_upwards [hS_open.mem_nhds hq_S] with u hu
      exact pderiv4_eq_of_eventuallyEq (Filter.eventually_of_mem (hS_open.mem_nhds hu) h0) 0
    obtain ⟨e00, e01, e02, e03, e11, e12, e13, e22, e23, e33⟩ :=
      cylPhiDeg2_pullback_eval b hb c hq hq0
    exact ⟨(pderiv4_eq_of_eventuallyEq (hev 0 0).1 0).trans e00,
      (pderiv4_eq_of_eventuallyEq (hev 0 1).1 0).trans e01,
      (pderiv4_eq_of_eventuallyEq (hev 0 2).1 0).trans e02,
      (pderiv4_eq_of_eventuallyEq (hev 0 3).1 0).trans e03,
      (pderiv4_eq_of_eventuallyEq (hev 1 1).2 0).trans e11,
      (pderiv4_eq_of_eventuallyEq (hev 1 2).2 0).trans e12,
      (pderiv4_eq_of_eventuallyEq (hev 1 3).2 0).trans e13,
      (pderiv4_eq_of_eventuallyEq (hev 2 2).2 0).trans e22,
      (pderiv4_eq_of_eventuallyEq (hev 2 3).2 0).trans e23,
      (pderiv4_eq_of_eventuallyEq (hev 3 3).2 0).trans e33⟩
  have hA_vs_MP : ∀ q ∈ cylSlab4 c, q 0 = 0 → ∀ i j : Fin 4,
      pderiv4 0 (fun w => h_A w i j) q = pderiv4 0 (fun w => M_P w i j) q ∧
      pderiv4 0 (pderiv4 0 (fun w => h_A w i j)) q =
        pderiv4 0 (pderiv4 0 (fun w => M_P w i j)) q := by
    intro q hq hq0 i j
    have hq_S : q ∈ S := hH_in_S q hq hq0
    have hsq : cylToStereo4 c q ∈ cylH4 0 2 := mapsTo_cylToStereo4_cylH4_02 c hq
    have hsq0 : (cylToStereo4 c q) 0 = 0 := by simp [cylToStereo4, hq0]
    let Ω₂ := {y ∈ cylH4 0 2 | Φ_col y ∈ kerrPositiveRadiusDomain4}
    have hΩ₂_open : IsOpen Ω₂ :=
      isOpen_inter_preimage_of_continuousOn hopen_cyl hS.isOpen_UK hΦ_cd4.continuousOn
    have hsq_Ω₂ : cylToStereo4 c q ∈ Ω₂ := ⟨hsq, hq_S.2.2⟩
    let H₁ := pullbackSym2_4 Φ_col g_K
    let H₂ := jetDoubleNullMetric4 J
    have hH₁_cd2 : ∀ α β : Fin 4, ContDiffOn ℝ 2 (fun y => H₁ y α β) Ω₂ := fun α β =>
      contDiffOn_pullbackSym2_4_nat 2 hΩ₂_open
        ((hΦ_cd4.of_le (by norm_num)).mono fun _ hy => hy.1)
        (fun _ hy => hy.2) (fun a d => hS.gK_cd 2 a d) α β
    have hH₂_cd2 : ∀ α β : Fin 4, ContDiffOn ℝ 2 (fun y => H₂ y α β) Ω₂ := fun α β =>
      (contDiffOn_jetDoubleNullMetric4 hJ_cd2 α β).mono fun _ hy => hy.1
    have hosc := (doubleNullCubicCollar_osculation_at hS hw1 hw2 hsq hsq0).2.2.2.2
    obtain ⟨_, hpb1, hpb2⟩ := pderiv4_zero_pullback_indep0 hopen_slab hΩ₂_open hT_cd3
      (cylToStereo4_shift_basis0 c) hJT_indep0 hH₁_cd2 hH₂_cd2 hq hsq_Ω₂
      hosc.1 hosc.2.1 hosc.2.2.1
    have h0A : ∀ w ∈ S, h_A w i j = pullbackSym2_4 (cylToStereo4 c) H₁ w i j := by
      intro w hw
      have hd_Φ : DifferentiableAt ℝ Φ_col (cylToStereo4 c w) :=
        ((hΦ_cd4.of_le (by norm_num)).contDiffAt
          (hopen_cyl.mem_nhds (mapsTo_cylToStereo4_cylH4_02 c hw.2.1))).differentiableAt one_ne_zero
      have hd_T : DifferentiableAt ℝ (cylToStereo4 c) w :=
        ((hT_cd3.of_le (by norm_num)).contDiffAt (hopen_slab.mem_nhds hw.2.1)).differentiableAt
          one_ne_zero
      exact congr_fun (congr_fun (pullbackSym2_4_comp g_K hd_Φ hd_T) i) j
    have h0M : ∀ w ∈ cylSlab4 c, pullbackSym2_4 (cylToStereo4 c) H₂ w i j = M_P w i j :=
      fun w hw => congr_fun (congr_fun
        (pullback_cylToStereo4_jetDoubleNullMetric4_eq c J (cylSlab4_sub_band c hw)) i) j
    have hevA1 : (fun w => h_A w i j) =ᶠ[𝓝 q]
        (fun w => pullbackSym2_4 (cylToStereo4 c) H₁ w i j) :=
      Filter.eventually_of_mem (hS_open.mem_nhds hq_S) h0A
    have hevA2 : pderiv4 0 (fun w => h_A w i j) =ᶠ[𝓝 q]
        pderiv4 0 (fun w => pullbackSym2_4 (cylToStereo4 c) H₁ w i j) := by
      filter_upwards [hS_open.mem_nhds hq_S] with u hu
      exact pderiv4_eq_of_eventuallyEq (Filter.eventually_of_mem (hS_open.mem_nhds hu) h0A) 0
    have hevM1 : (fun w => pullbackSym2_4 (cylToStereo4 c) H₂ w i j) =ᶠ[𝓝 q]
        (fun w => M_P w i j) :=
      Filter.eventually_of_mem (hopen_slab.mem_nhds hq) h0M
    have hevM2 : pderiv4 0 (fun w => pullbackSym2_4 (cylToStereo4 c) H₂ w i j) =ᶠ[𝓝 q]
        pderiv4 0 (fun w => M_P w i j) := by
      filter_upwards [hopen_slab.mem_nhds hq] with u hu
      exact pderiv4_eq_of_eventuallyEq (Filter.eventually_of_mem (hopen_slab.mem_nhds hu) h0M) 0
    exact ⟨(pderiv4_eq_of_eventuallyEq hevA1 0).trans
        ((hpb1 i j).trans (pderiv4_eq_of_eventuallyEq hevM1 0)),
      (pderiv4_eq_of_eventuallyEq hevA2 0).trans
        ((hpb2 i j).trans (pderiv4_eq_of_eventuallyEq hevM2 0))⟩
  -- Evaluate the 10 `u`-derivatives of `M_P` (and hence `h_A`) at `{q ∈ cylSlab4 c | q 0 = 0}`:
  have hA_eval : ∀ q ∈ cylSlab4 c, q 0 = 0 →
      pderiv4 0 (fun w => h_A w 0 0) q = 0 ∧
      pderiv4 0 (fun w => h_A w 0 1) q = -4 * (J_C.Ω₀ q) ^ 2 * J_P.w1 q ∧
      pderiv4 0 (fun w => h_A w 0 2) q = 0 ∧
      pderiv4 0 (fun w => h_A w 0 3) q = 0 ∧
      pderiv4 0 (pderiv4 0 (fun w => h_A w 1 1)) q =
        2 * (J_C.g22 q * (J_C.b12 q) ^ 2 + J_C.g33 q * (J_C.b13 q) ^ 2) ∧
      pderiv4 0 (pderiv4 0 (fun w => h_A w 1 2)) q =
        -(J_C.g22 q * J_P.b22 q + 2 * (J_C.k22 q * J_C.b12 q + J_C.k23 q * J_C.b13 q)) ∧
      pderiv4 0 (pderiv4 0 (fun w => h_A w 1 3)) q =
        -(J_C.g33 q * J_P.b23 q + 2 * (J_C.k23 q * J_C.b12 q + J_C.k33 q * J_C.b13 q)) ∧
      pderiv4 0 (pderiv4 0 (fun w => h_A w 2 2)) q = J_P.h22 q ∧
      pderiv4 0 (pderiv4 0 (fun w => h_A w 2 3)) q = J_P.h23 q ∧
      pderiv4 0 (pderiv4 0 (fun w => h_A w 3 3)) q = J_P.h33 q := by
    intro q hq hq0
    obtain ⟨eΩ, eg22, eg23, eg33, eb12, eb13, ek22, ek23, ek33⟩ := hst02 q hq
    have hg23_zero : J_P.g23 q = 0 := by rw [← eg23]; rfl
    have hpr_s : ∀ s : ℝ, projH4 (q + s • basisVec4 0) = q := by
      intro s; ext i; fin_cases i <;>
        simp [projH4_zero, projH4_one, projH4_two, projH4_three, hq0, basisVec4_apply]
    have hu_s : ∀ s : ℝ, (q + s • basisVec4 0) 0 = s := by
      intro s; simp [hq0, basisVec4_apply]
    have hb32_q : J_P.b32 q = 0 := by simp [J_P, J, cylPullbackJetData4, cylPullVec2, doubleNullCubicCollarJet4]
    have hb33_q : J_P.b33 q = 0 := by simp [J_P, J, cylPullbackJetData4, cylPullVec3, doubleNullCubicCollarJet4]
    have htau3_q : J_P.tau3 q = 0 := by simp [J_P, J, cylPullbackJetData4, doubleNullCubicCollarJet4]
    have hj_b2 : HasJet2At (fun s => jetBeta2 J_P (q + s • basisVec4 0))
        0 (J_P.b12 q) (J_P.b22 q) := by
      have hfn : (fun s => jetBeta2 J_P (q + s • basisVec4 0)) =
          fun s => s * J_P.b12 q + (1 / 2 : ℝ) * s ^ 2 * J_P.b22 q := by
        ext s; simp [jetBeta2, hpr_s, hu_s, hb32_q]
      rw [hfn]; exact HasJet2At.quad0 _ _
    have hj_b3 : HasJet2At (fun s => jetBeta3 J_P (q + s • basisVec4 0))
        0 (J_P.b13 q) (J_P.b23 q) := by
      have hfn : (fun s => jetBeta3 J_P (q + s • basisVec4 0)) =
          fun s => s * J_P.b13 q + (1 / 2 : ℝ) * s ^ 2 * J_P.b23 q := by
        ext s; simp [jetBeta3, hpr_s, hu_s, hb33_q]
      rw [hfn]; exact HasJet2At.quad0 _ _
    have hj_g22 : HasJet2At (fun s => jetGamma22 J_P (q + s • basisVec4 0))
        (J_P.g22 q) (J_P.k22 q) (J_P.h22 q) := by
      have hfn : (fun s => jetGamma22 J_P (q + s • basisVec4 0)) =
          fun s => J_P.g22 q + s * J_P.k22 q + (1 / 2 : ℝ) * s ^ 2 * J_P.h22 q := by
        ext s; simp [jetGamma22, hpr_s, hu_s, htau3_q]
      rw [hfn]; exact HasJet2At.quad _ _ _
    have hj_g23 : HasJet2At (fun s => jetGamma23 J_P (q + s • basisVec4 0))
        (J_P.g23 q) (J_P.k23 q) (J_P.h23 q) := by
      have hfn : (fun s => jetGamma23 J_P (q + s • basisVec4 0)) =
          fun s => J_P.g23 q + s * J_P.k23 q + (1 / 2 : ℝ) * s ^ 2 * J_P.h23 q := by
        ext s; simp [jetGamma23, hpr_s, hu_s, htau3_q]
      rw [hfn]; exact HasJet2At.quad _ _ _
    have hj_g33 : HasJet2At (fun s => jetGamma33 J_P (q + s • basisVec4 0))
        (J_P.g33 q) (J_P.k33 q) (J_P.h33 q) := by
      have hfn : (fun s => jetGamma33 J_P (q + s • basisVec4 0)) =
          fun s => J_P.g33 q + s * J_P.k33 q + (1 / 2 : ℝ) * s ^ 2 * J_P.h33 q := by
        ext s; simp [jetGamma33, hpr_s, hu_s, htau3_q]
      rw [hfn]; exact HasJet2At.quad _ _ _
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [(hA_vs_MP q hq hq0 0 0).1]
      have hj0 : HasJet2At (fun s : ℝ => M_P (q + s • basisVec4 0) 0 0) 0 0 0 := HasJet2At.const 0
      exact pderiv4_one_of_hasJet2At hopen_slab (hMP_cd2 0 0) hq hj0
    · rw [(hA_vs_MP q hq hq0 0 1).1]
      have hd01 : DifferentiableAt ℝ (fun w => M_P w 0 1) q :=
        ((hMP_cd2 0 1).contDiffAt (hopen_slab.mem_nhds hq)).differentiableAt (by norm_num)
      refine pderiv4_eq_of_hasDerivAt hd01 ?_
      have hfn : (fun s : ℝ => M_P (q + s • basisVec4 0) 0 1) =
          fun s : ℝ => -2 * (J_P.Ω₀ q) ^ 2 *
            Real.exp (2 * (s * J_P.w1 q + (1 / 2 : ℝ) * s ^ 2 * J_P.w2 q)) := by
        ext s
        dsimp [M_P, jetDoubleNullMetric4, doubleNullMetric4, jetOmega4]
        rw [hpr_s]
        simp only [hq0, basisVec4_apply, Fin.isValue, ↓reduceIte, zero_add, mul_one, mul_pow,
          ← Real.exp_nat_mul]
        ring_nf
      rw [hfn]
      have hexp : HasDerivAt
          (fun s : ℝ => Real.exp (2 * (s * J_P.w1 q + (1 / 2 : ℝ) * s ^ 2 * J_P.w2 q)))
          (2 * J_P.w1 q) 0 := by
        have h1 : HasDerivAt (fun s : ℝ => s * J_P.w1 q) (1 * J_P.w1 q) 0 :=
          (hasDerivAt_id (0 : ℝ)).mul_const (J_P.w1 q)
        have hsq : HasDerivAt (fun s : ℝ => s ^ 2) 0 0 := by
          have h0 : HasDerivAt (fun s : ℝ => s * s) 0 0 :=
            ((hasDerivAt_id (0 : ℝ)).fun_mul (hasDerivAt_id (0 : ℝ))).congr_deriv
              (by dsimp only [id]; ring)
          simpa only [sq] using h0
        have h2 : HasDerivAt (fun s : ℝ => (1 / 2 : ℝ) * s ^ 2 * J_P.w2 q) 0 0 :=
          ((hsq.const_mul (1 / 2 : ℝ)).mul_const (J_P.w2 q)).congr_deriv (by ring)
        exact (((h1.fun_add h2).const_mul 2).exp).congr_deriv (by simp)
      exact (hexp.const_mul (-2 * (J_P.Ω₀ q) ^ 2)).congr_deriv (by rw [← eΩ]; ring)
    · rw [(hA_vs_MP q hq hq0 0 2).1]
      have hj0 : HasJet2At (fun s => M_P (q + s • basisVec4 0) 0 2) 0 0 0 := HasJet2At.const 0
      exact pderiv4_one_of_hasJet2At hopen_slab (hMP_cd2 0 2) hq hj0
    · rw [(hA_vs_MP q hq hq0 0 3).1]
      have hj0 : HasJet2At (fun s => M_P (q + s • basisVec4 0) 0 3) 0 0 0 := HasJet2At.const 0
      exact pderiv4_one_of_hasJet2At hopen_slab (hMP_cd2 0 3) hq hj0
    · rw [(hA_vs_MP q hq hq0 1 1).2]
      have hj11 := ((hj_g22.mul hj_b2.sq).add
        (((hj_g23.const_mul 2).mul hj_b2).mul hj_b3)).add (hj_g33.mul hj_b3.sq)
      change HasJet2At (fun s => M_P (q + s • basisVec4 0) 1 1) _ _ _ at hj11
      rw [pderiv4_two_of_hasJet2At hopen_slab (hMP_cd2 1 1) hq hj11,
        hg23_zero, ← eg22, ← eg33, ← eb12, ← eb13]; ring
    · rw [(hA_vs_MP q hq hq0 1 2).2]
      have hj12 := ((hj_g22.mul hj_b2).add (hj_g23.mul hj_b3)).neg
      change HasJet2At (fun s => M_P (q + s • basisVec4 0) 1 2) _ _ _ at hj12
      rw [pderiv4_two_of_hasJet2At hopen_slab (hMP_cd2 1 2) hq hj12,
        hg23_zero, ← eg22, ← ek22, ← ek23, ← eb12, ← eb13]; ring
    · rw [(hA_vs_MP q hq hq0 1 3).2]
      have hj13 := ((hj_g23.mul hj_b2).add (hj_g33.mul hj_b3)).neg
      change HasJet2At (fun s => M_P (q + s • basisVec4 0) 1 3) _ _ _ at hj13
      rw [pderiv4_two_of_hasJet2At hopen_slab (hMP_cd2 1 3) hq hj13,
        hg23_zero, ← eg33, ← ek23, ← ek33, ← eb12, ← eb13]; ring
    · rw [(hA_vs_MP q hq hq0 2 2).2]
      change HasJet2At (fun s => M_P (q + s • basisVec4 0) 2 2) _ _ _ at hj_g22
      rw [pderiv4_two_of_hasJet2At hopen_slab (hMP_cd2 2 2) hq hj_g22]
    · rw [(hA_vs_MP q hq hq0 2 3).2]
      change HasJet2At (fun s => M_P (q + s • basisVec4 0) 2 3) _ _ _ at hj_g23
      rw [pderiv4_two_of_hasJet2At hopen_slab (hMP_cd2 2 3) hq hj_g23]
    · rw [(hA_vs_MP q hq hq0 3 3).2]
      change HasJet2At (fun s => M_P (q + s • basisVec4 0) 3 3) _ _ _ at hj_g33
      rw [pderiv4_two_of_hasJet2At hopen_slab (hMP_cd2 3 3) hq hj_g33]
  -- Explicit formula for `Δ₂ q := ∂_0^2 Ψ_B q - ∂_0^2 Ψ_A q` at every `q ∈ cylSlab4 c` (`q 0 = 0`):
  let Δ₂ : Vec4 → Vec4 := fun w =>
    WithLp.toLp 2 fun α =>
      pderiv4 0 (pderiv4 0 (fun u => Ψ_B u α)) w -
        pderiv4 0 (pderiv4 0 (fun u => Ψ_A u α)) w
  have hΔ₂_cd1 : ∀ α : Fin 4, ContDiffOn ℝ 1 (fun w => Δ₂ w α) S := fun α => by
    have hB3 : ContDiffOn ℝ 3 (fun w => Ψ_B w α) S :=
      (coordCLM4 α).contDiff.comp_contDiffOn hΨB_cd3
    have hA3 : ContDiffOn ℝ 3 (fun w => Ψ_A w α) S :=
      (coordCLM4 α).contDiff.comp_contDiffOn hΨA_cd3
    exact (contDiffOn_pderiv4_of_open 1 0 hS_open
      (contDiffOn_pderiv4_of_open 2 0 hS_open hB3)).sub
      (contDiffOn_pderiv4_of_open 1 0 hS_open
        (contDiffOn_pderiv4_of_open 2 0 hS_open hA3))
  let Φ₁_vec : Vec4 → Vec4 := nullSlicePhi1 g_K Φ₀ (collarOmega0 1 κ)
  have hVA_at_H : ∀ q ∈ cylSlab4 c, q 0 = 0 →
      let sq := cylToStereo4 c q
      Ψ_A q = Φ₀ sq ∧
      (∀ α : Fin 4, pderiv4 0 (fun w => Ψ_A w α) q = Φ₁_vec sq α) ∧
      (∀ α : Fin 4, pderiv4 1 (fun w => Ψ_A w α) q = sliceTangentVec4 Φ₀ 1 sq α) ∧
      (∀ α : Fin 4, pderiv4 2 (fun w => Ψ_A w α) q =
        cylJac22 c q * sliceTangentVec4 Φ₀ 2 sq α +
          cylJac32 c q * sliceTangentVec4 Φ₀ 3 sq α) ∧
      (∀ α : Fin 4, pderiv4 3 (fun w => Ψ_A w α) q =
        cylJac23 c q * sliceTangentVec4 Φ₀ 2 sq α +
          cylJac33 c q * sliceTangentVec4 Φ₀ 3 sq α) := by
    intro q hq hq0 sq
    have hq_band : |q 2| < 1 := cylSlab4_sub_band c hq
    have hsq : sq ∈ cylH4 0 2 := mapsTo_cylToStereo4_cylH4_02 c hq
    have hsq0 : sq 0 = 0 := by simp [sq, cylToStereo4, hq0]
    have hosc := doubleNullCubicCollar_osculation_at hS hw1 hw2 hsq hsq0
    have hdΦ : ∀ α : Fin 4, DifferentiableAt ℝ (fun y => Φ_col y α) sq := fun α =>
      (((coordCLM4 α).contDiff.comp_contDiffOn (hΦ_cd4.of_le (by norm_num))).contDiffAt
        (hopen_cyl.mem_nhds hsq)).differentiableAt one_ne_zero
    have hdT : DifferentiableAt ℝ (cylToStereo4 c) q :=
      ((hT_cd3.of_le (by norm_num)).contDiffAt (hopen_slab.mem_nhds hq)).differentiableAt
        one_ne_zero
    have hjac : jacobianMat4 (cylToStereo4 c) q =
        !![1, 0, 0, 0;
           0, 1, 0, 0;
           0, 0, cylJac22 c q, cylJac23 c q;
           0, 0, cylJac32 c q, cylJac33 c q] := by
      simpa [cylJac22, cylJac23, cylJac32, cylJac33, cylDrho, cylRho] using
        jacobianMat4_cylToStereo4 c hq_band
    refine ⟨hosc.1, fun α => ?_, fun α => ?_, fun α => ?_, fun α => ?_⟩
    · dsimp [Ψ_A]
      rw [pderiv4_comp_shift (cylToStereo4_shift_basis0 c q) (hdΦ α) hdT]
      exact hosc.2.1 α
    · dsimp [Ψ_A]
      rw [pderiv4_comp_shift (cylToStereo4_shift_basis1 c q) (hdΦ α) hdT]
      exact hosc.2.2.1 1 (by decide) α
    · dsimp [Ψ_A]
      rw [pderiv4_comp_vec4 (hdΦ α) hdT 2, hjac, Fin.sum_univ_four]
      simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        mul_zero, add_zero, zero_add]
      rw [hosc.2.2.1 2 (by decide) α, hosc.2.2.1 3 (by decide) α]; ring
    · dsimp [Ψ_A]
      rw [pderiv4_comp_vec4 (hdΦ α) hdT 3, hjac, Fin.sum_univ_four]
      simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        mul_zero, add_zero, zero_add]
      rw [hosc.2.2.1 2 (by decide) α, hosc.2.2.1 3 (by decide) α]; ring
  have hΔ₂_on_H : ∀ q ∈ cylSlab4 c, q 0 = 0 →
      Δ₂ q = (2 * (J_C.w1 q - J_P.w1 q)) • Φ₁_vec (cylToStereo4 c q) := by
    intro q hq hq0
    have hq_S : q ∈ S := hH_in_S q hq hq0
    have hq_band : |q 2| < 1 := cylSlab4_sub_band c hq
    let sq := cylToStereo4 c q
    have hsq : sq ∈ cylH4 0 2 := mapsTo_cylToStereo4_cylH4_02 c hq
    have hsq0 : sq 0 = 0 := by simp [sq, cylToStereo4, hq0]
    have hpsq : projH4 sq = sq := projH4_eq_self hsq0
    have hdiff := pullback_jet2_diff_of_jet1_eq_on_H hS_open hS.isOpen_UK
      (fun α β => hS.gK_cd 2 α β) hS.gK_symm hΨB_cd3 hΨA_cd3 hΨB_maps hΨA_maps
      h0_on_H h1_on_H hq_S hq0
    dsimp only at hdiff
    obtain ⟨b00, b01, b02, b03, _⟩ := hB_eval q hq hq0
    obtain ⟨a00, a01, a02, a03, _⟩ := hA_eval q hq hq0
    obtain ⟨hΨA_q, hVA0, hVA1, hVA2, hVA3⟩ := hVA_at_H q hq hq0
    have hsym_sq : (g_K (Φ₀ (projH4 sq))).IsSymm := by
      rw [hpsq]; exact hS.gK_symm _ (hS.Φ₀_maps hsq)
    -- 4 pairings of `Δ₂ q` at `sq`:
    have hp0 : slicePair4 g_K Φ₀ sq (Δ₂ q) (Φ₁_vec sq) = 0 := by
      have h00 := hdiff.2.2.2.1
      change pderiv4 0 (fun w => h_B w 0 0) q - pderiv4 0 (fun w => h_A w 0 0) q = _ at h00
      rw [b00, a00, sub_self, hΨA_q] at h00
      have hv0 : (WithLp.toLp 2 fun α => pderiv4 0 (fun w => Ψ_A w α) q) = Φ₁_vec sq := by
        ext α; exact hVA0 α
      rw [hv0] at h00
      unfold slicePair4; rw [hpsq]
      linarith
    have hp1 : slicePair4 g_K Φ₀ sq (Δ₂ q) (sliceTangentVec4 Φ₀ 1 sq) =
        -4 * (collarOmega0 1 κ (projH4 sq)) ^ 2 * (J_C.w1 q - J_P.w1 q) := by
      have h01 := hdiff.2.2.2.2.1 1 (by decide)
      change pderiv4 0 (fun w => h_B w 0 1) q - pderiv4 0 (fun w => h_A w 0 1) q = _ at h01
      have hΩ_eq : J_C.Ω₀ q = collarOmega0 1 κ (projH4 sq) := by
        rw [(hst02 q hq).1]; rfl
      rw [b01, a01, hΩ_eq, hΨA_q] at h01
      have hv1 : (WithLp.toLp 2 fun α => pderiv4 1 (fun w => Ψ_A w α) q) =
          sliceTangentVec4 Φ₀ 1 sq := by ext α; exact hVA1 α
      rw [hv1] at h01
      unfold slicePair4
      dsimp only [g_K, Φ₀, Δ₂, sq] at h01 ⊢
      rw [hpsq] at h01 ⊢
      linarith
    let VA2 : Vec4 := WithLp.toLp 2 fun α => pderiv4 2 (fun w => Ψ_A w α) q
    let VA3 : Vec4 := WithLp.toLp 2 fun α => pderiv4 3 (fun w => Ψ_A w α) q
    have hp_VA2 : slicePair4 g_K Φ₀ sq (Δ₂ q) VA2 = 0 := by
      have h02 := hdiff.2.2.2.2.1 2 (by decide)
      change pderiv4 0 (fun w => h_B w 0 2) q - pderiv4 0 (fun w => h_A w 0 2) q = _ at h02
      rw [b02, a02, sub_self, hΨA_q] at h02
      unfold slicePair4; rw [hpsq]; exact h02.symm
    have hp_VA3 : slicePair4 g_K Φ₀ sq (Δ₂ q) VA3 = 0 := by
      have h03 := hdiff.2.2.2.2.1 3 (by decide)
      change pderiv4 0 (fun w => h_B w 0 3) q - pderiv4 0 (fun w => h_A w 0 3) q = _ at h03
      rw [b03, a03, sub_self, hΨA_q] at h03
      unfold slicePair4; rw [hpsq]; exact h03.symm
    obtain ⟨m1, m2, m3, m4⟩ := cylJac_inv_identities c hq_band
    have hV2_inv : sliceTangentVec4 Φ₀ 2 sq =
        cylInvJac22 c q • VA2 + cylInvJac32 c q • VA3 := by
      ext α
      simp only [VA2, VA3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_toLp,
        hVA2 α, hVA3 α]
      linear_combination -(sliceTangentVec4 Φ₀ 2 sq α) * m1 - (sliceTangentVec4 Φ₀ 3 sq α) * m3
    have hV3_inv : sliceTangentVec4 Φ₀ 3 sq =
        cylInvJac23 c q • VA2 + cylInvJac33 c q • VA3 := by
      ext α
      simp only [VA2, VA3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_toLp,
        hVA2 α, hVA3 α]
      linear_combination -(sliceTangentVec4 Φ₀ 2 sq α) * m2 - (sliceTangentVec4 Φ₀ 3 sq α) * m4
    have hp2 : slicePair4 g_K Φ₀ sq (Δ₂ q) (sliceTangentVec4 Φ₀ 2 sq) = 0 := by
      rw [hV2_inv, slicePair4_add_right hsym_sq, slicePair4_smul_right hsym_sq,
        slicePair4_smul_right hsym_sq, hp_VA2, hp_VA3]; ring
    have hp3 : slicePair4 g_K Φ₀ sq (Δ₂ q) (sliceTangentVec4 Φ₀ 3 sq) = 0 := by
      rw [hV3_inv, slicePair4_add_right hsym_sq, slicePair4_smul_right hsym_sq,
        slicePair4_smul_right hsym_sq, hp_VA2, hp_VA3]; ring
    obtain ⟨hΦ00, hΦ01, hΦ02, hΦ03⟩ :=
      nullSlicePhi1_pairings hsym_sq (collarOmega0_pos 1 κ _).ne'
        (hS.null_11 sq hsq) (hS.null_12 sq hsq) (hS.null_13 sq hsq)
        (hS.det0_pos sq hsq).ne' (hS.cr_pos sq hsq).ne'
    let Z : Vec4 := Δ₂ q - (2 * (J_C.w1 q - J_P.w1 q)) • Φ₁_vec sq
    have hZ : Z = 0 := eq_zero_of_slicePair4_zero hsym_sq
      (by rw [hpsq]; exact hS.gK_det _ (hS.Φ₀_maps hsq))
      (collarOmega0_pos 1 κ _).ne'
      (hS.null_11 sq hsq) (hS.null_12 sq hsq) (hS.null_13 sq hsq)
      (hS.det0_pos sq hsq).ne' (hS.cr_pos sq hsq).ne'
      (by dsimp [Z]; rw [slicePair4_sub_left, slicePair4_smul_left, hp0, hΦ00]; ring)
      (by dsimp [Z]; rw [slicePair4_sub_left, slicePair4_smul_left, hp1, hΦ01]; ring)
      (by dsimp [Z]; rw [slicePair4_sub_left, slicePair4_smul_left, hp2, hΦ02]; ring)
      (by dsimp [Z]; rw [slicePair4_sub_left, slicePair4_smul_left, hp3, hΦ03]; ring)
    exact sub_eq_zero.mp hZ
  -- Now prove both parts of the conjunction:
  constructor
  · -- Part 1: `pderiv4 1 J.w1 (cylToStereo4 c q) = unitKerrKappa b * J_C.w1 q`
    intro q hq hq0
    have hq_S : q ∈ S := hH_in_S q hq hq0
    let sq := cylToStereo4 c q
    have hsq : sq ∈ cylH4 0 2 := mapsTo_cylToStereo4_cylH4_02 c hq
    have hsq0 : sq 0 = 0 := by simp [sq, cylToStereo4, hq0]
    have hpsq : projH4 sq = sq := projH4_eq_self hsq0
    have hdiff := pullback_jet2_diff_of_jet1_eq_on_H hS_open hS.isOpen_UK
      (fun α β => hS.gK_cd 2 α β) hS.gK_symm hΨB_cd3 hΨA_cd3 hΨB_maps hΨA_maps
      h0_on_H h1_on_H hq_S hq0
    dsimp only at hdiff
    have h11_id := hdiff.2.2.2.2.2 1 1 (by decide) (by decide)
    have h11_zero : pderiv4 0 (pderiv4 0 (fun w => h_B w 1 1)) q -
        pderiv4 0 (pderiv4 0 (fun w => h_A w 1 1)) q = 0 := by
      rw [(hB_eval q hq hq0).2.2.2.2.1, (hA_eval q hq hq0).2.2.2.2.1, sub_self]
    change pderiv4 0 (pderiv4 0 (fun w => h_B w 1 1)) q -
      pderiv4 0 (pderiv4 0 (fun w => h_A w 1 1)) q = _ at h11_id
    rw [h11_zero] at h11_id
    obtain ⟨hΨA_q, _, hVA1, _, _⟩ := hVA_at_H q hq hq0
    -- Global `C^1` vector field `W_glob` on `cylH4 0 2` agreeing with `Δ₂ (q + t • e_1)` along `sq + t • e_1`:
    let c₀ : ℝ := cylKerrW1_1D b (q 2)
    let W_glob : Vec4 → Vec4 := fun u =>
      (2 * (Real.exp (unitKerrKappa b * (u 1 - 1)) * c₀ - J.w1 u)) • Φ₁_vec u
    have hΦ1_cd1 : ContDiffOn ℝ 1 Φ₁_vec (cylH4 0 2) :=
      contDiffOn_nullSlicePhi1 1 (hS.gK_cd 1) hS.Φ₀_proj (hS.Φ₀_cd 2) hS.Φ₀_maps
        (contDiff_collarOmega0 1 κ).contDiffOn (fun u _ => (collarOmega0_pos 1 κ u).ne')
        (fun u hu => (hS.det0_pos u hu).ne') (fun u hu => (hS.cr_pos u hu).ne')
    have hW_cd1 : ContDiffOn ℝ 1 W_glob (cylH4 0 2) := by
      have hexp_cd : ContDiffOn ℝ 1 (fun u : Vec4 => Real.exp (unitKerrKappa b * (u 1 - 1)) * c₀)
          (cylH4 0 2) :=
        (Real.contDiff_exp.comp_contDiffOn
          (contDiffOn_const.mul ((contDiffOn_coord4 1 _).sub contDiffOn_const))).mul
          contDiffOn_const
      have hsc_cd : ContDiffOn ℝ 1
          (fun u : Vec4 => 2 * (Real.exp (unitKerrKappa b * (u 1 - 1)) * c₀ - J.w1 u))
          (cylH4 0 2) :=
        contDiffOn_const.mul (hexp_cd.sub (hJ_cd4.hw1.of_le (by norm_num)))
      exact hsc_cd.smul hΦ1_cd1
    have hW_sq : W_glob sq = Δ₂ q := by
      rw [hΔ₂_on_H q hq hq0]
      dsimp [W_glob, c₀, J_C, J_P, cylUnitKerrVacJet, cylPullbackJetData4, kerrExpWeight, sq,
        cylToStereo4]
      rw [one_mul]
    have hp1_W : ∀ α : Fin 4,
        pderiv4 1 (fun u => W_glob u α) sq = pderiv4 1 (fun w => Δ₂ w α) q := by
      intro α
      have hdW : DifferentiableAt ℝ (fun u => W_glob u α) sq :=
        (((coordCLM4 α).contDiff.comp_contDiffOn hW_cd1).contDiffAt
          (hopen_cyl.mem_nhds hsq)).differentiableAt one_ne_zero
      have hdΔ : DifferentiableAt ℝ (fun w => Δ₂ w α) q :=
        ((hΔ₂_cd1 α).contDiffAt (hS_open.mem_nhds hq_S)).differentiableAt one_ne_zero
      have hline : (fun t : ℝ => W_glob (sq + t • basisVec4 1) α) =ᶠ[𝓝 (0 : ℝ)]
          fun t : ℝ => Δ₂ (q + t • basisVec4 1) α := by
        filter_upwards [eventually_ray_mem_open4 hopen_slab hq 1] with t ht
        have ht0 : (q + t • basisVec4 1) 0 = 0 := by simp [hq0, basisVec4_apply]
        rw [hΔ₂_on_H _ ht ht0, ← cylToStereo4_shift_basis1 c q t]
        dsimp [W_glob, c₀, J_C, J_P, cylUnitKerrVacJet, cylPullbackJetData4, kerrExpWeight, sq]
        simp [cylToStereo4, basisVec4_apply]
      exact pderiv4_eq_of_hasDerivAt hdW ((hasDerivAt_ray4 hdΔ 1).congr_of_eventuallyEq hline)
    have hcov := covAccel1_pairing_identity4 (κ := κ) hS.isOpen_UK
      (fun α β => hS.gK_cd 1 α β) hS.gK_symm hS.gK_det hS.Φ₀_proj
      (hS.Φ₀_cd 2) hS.Φ₀_maps hW_cd1 hsq hsq0 (hS.covAccel sq hsq hsq0)
    dsimp only at hcov
    let f_W : Vec4 → ℝ := fun u => slicePair4 g_K Φ₀ u (W_glob u) (sliceTangentVec4 Φ₀ 1 u)
    have hsum_zero :
        (∑ μ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
          pderiv4 μ (fun z => g_K z α β) (Φ₀ sq) * W_glob sq μ *
            sliceTangentVec4 Φ₀ 1 sq α * sliceTangentVec4 Φ₀ 1 sq β) +
        2 * (∑ α : Fin 4, ∑ β : Fin 4,
          g_K (Φ₀ sq) α β * pderiv4 1 (fun u => W_glob u α) sq *
            sliceTangentVec4 Φ₀ 1 sq β) = 0 := by
      have hsym_q : (g_K (Φ₀ sq)).IsSymm := hS.gK_symm _ (hS.Φ₀_maps hsq)
      have hsw : (∑ α : Fin 4, ∑ β : Fin 4,
            g_K (Φ₀ sq) α β *
              (pderiv4 1 (fun w => Δ₂ w α) q * sliceTangentVec4 Φ₀ 1 sq β +
               sliceTangentVec4 Φ₀ 1 sq α * pderiv4 1 (fun w => Δ₂ w β) q)) =
          2 * (∑ α : Fin 4, ∑ β : Fin 4,
            g_K (Φ₀ sq) α β * pderiv4 1 (fun w => Δ₂ w α) q *
              sliceTangentVec4 Φ₀ 1 sq β) := by
        have h2 : (∑ α : Fin 4, ∑ β : Fin 4,
              g_K (Φ₀ sq) α β * (sliceTangentVec4 Φ₀ 1 sq α * pderiv4 1 (fun w => Δ₂ w β) q)) =
            ∑ α : Fin 4, ∑ β : Fin 4,
              g_K (Φ₀ sq) α β * pderiv4 1 (fun w => Δ₂ w α) q * sliceTangentVec4 Φ₀ 1 sq β := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
          rw [hsym_q.apply β α]; ring
        calc _ = (∑ α : Fin 4, ∑ β : Fin 4,
              g_K (Φ₀ sq) α β * (pderiv4 1 (fun w => Δ₂ w α) q * sliceTangentVec4 Φ₀ 1 sq β)) +
            (∑ α : Fin 4, ∑ β : Fin 4,
              g_K (Φ₀ sq) α β * (sliceTangentVec4 Φ₀ 1 sq α * pderiv4 1 (fun w => Δ₂ w β) q)) := by
              simp only [mul_add, Finset.sum_add_distrib]
          _ = _ := by rw [h2]; simp only [two_mul, mul_assoc]
      simp only [hW_sq, hp1_W]
      rw [← hsw]
      rw [hΨA_q] at h11_id
      refine Eq.symm ?_
      convert h11_id using 2
      · refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun α _ =>
          Finset.sum_congr rfl fun β _ => ?_
        rw [hVA1 α, hVA1 β]
      · refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
        rw [hVA1 α, hVA1 β]
    rw [hcov] at hsum_zero
    have hf_ode_sq : pderiv4 1 f_W sq = κ * f_W sq := by linarith
    -- Differentiate `t ↦ Real.exp (-κ * (sq 1 + t - 1)) * f_W (sq + t • e_1)` at `t = 0` in two ways:
    have hf_cd1 : ContDiffOn ℝ 1 f_W (cylH4 0 2) := by
      have hV1_cd1 : ContDiffOn ℝ 1 (sliceTangentVec4 Φ₀ 1) (cylH4 0 2) :=
        contDiffOn_sliceTangentVec4 (hS.Φ₀_cd 2) 1
      have hΦ₀p_cd1 : ContDiffOn ℝ 1 (fun u => Φ₀ (projH4 u)) (cylH4 0 2) :=
        (hS.Φ₀_cd 1).comp contDiff_projH4.contDiffOn fun _ hu => projH4_mem_cylH4.mpr hu
      have hΦ₀p_maps : MapsTo (fun u => Φ₀ (projH4 u)) (cylH4 0 2) kerrPositiveRadiusDomain4 :=
        fun u hu => by
          change horizonSlicePhi0 1 (unitKerrSpin b) 1 (projH4 u) ∈ kerrPositiveRadiusDomain4
          rw [hS.Φ₀_proj]; exact hS.Φ₀_maps hu
      exact contDiffOn_slicePair4 (hS.gK_cd 1) hΦ₀p_cd1 hΦ₀p_maps hW_cd1 hV1_cd1
    have hdf_sq : DifferentiableAt ℝ f_W sq :=
      (hf_cd1.contDiffAt (hopen_cyl.mem_nhds hsq)).differentiableAt one_ne_zero
    have hdw1_sq : DifferentiableAt ℝ J.w1 sq :=
      ((hJ_cd4.hw1.of_le (by norm_num)).contDiffAt (hopen_cyl.mem_nhds hsq)).differentiableAt
        one_ne_zero
    have hlhs : HasDerivAt
        (fun t : ℝ => Real.exp (-κ * (sq 1 + t - 1)) * f_W (sq + t • basisVec4 1)) 0 0 := by
      have he1 : HasDerivAt (fun t : ℝ => Real.exp (-κ * (sq 1 + t - 1)))
          ((-κ) * Real.exp (-κ * (sq 1 - 1))) 0 := by
        have hlin : HasDerivAt (fun t : ℝ => -κ * (sq 1 + t - 1)) (-κ) 0 :=
          ((((hasDerivAt_id (0 : ℝ)).const_add (sq 1)).sub_const 1).const_mul (-κ)).congr_deriv
            (by ring)
        have hex0 : Real.exp (-κ * (sq 1 + 0 - 1)) = Real.exp (-κ * (sq 1 - 1)) := by rw [add_zero]
        exact hlin.exp.congr_deriv (by rw [hex0]; ring)
      have hdf0 := hasDerivAt_ray4 hdf_sq 1
      have hpt0 : sq + (0 : ℝ) • basisVec4 1 = sq := by simp
      have hex0' : Real.exp (-κ * (sq 1 + 0 - 1)) = Real.exp (-κ * (sq 1 - 1)) := by rw [add_zero]
      exact (he1.fun_mul hdf0).congr_deriv (by rw [hpt0, hex0', hf_ode_sq]; ring)
    have hev_prod : (fun t : ℝ => Real.exp (-κ * (sq 1 + t - 1)) * f_W (sq + t • basisVec4 1))
        =ᶠ[𝓝 (0 : ℝ)]
        fun t : ℝ => -4 * (Real.exp (unitKerrKappa b * (sq 1 + t - 1)) * c₀ -
          J.w1 (sq + t • basisVec4 1)) := by
      filter_upwards [eventually_ray_mem_open4 hopen_cyl hsq 1] with t ht
      have hsym_t : (g_K (Φ₀ (projH4 (sq + t • basisVec4 1)))).IsSymm :=
        hS.gK_symm _ (by
          change horizonSlicePhi0 1 (unitKerrSpin b) 1 (projH4 (sq + t • basisVec4 1)) ∈ _
          rw [hS.Φ₀_proj]; exact hS.Φ₀_maps ht)
      obtain ⟨_, hΦ01_t, _, _⟩ :=
        nullSlicePhi1_pairings hsym_t (collarOmega0_pos 1 κ _).ne'
          (hS.null_11 _ ht) (hS.null_12 _ ht) (hS.null_13 _ ht)
          (hS.det0_pos _ ht).ne' (hS.cr_pos _ ht).ne'
      dsimp only [f_W, W_glob]
      rw [slicePair4_smul_left, hΦ01_t]
      have hΩ_t : (collarOmega0 1 κ (projH4 (sq + t • basisVec4 1))) ^ 2 =
          Real.exp (κ * (sq 1 + t - 1)) := by
        dsimp [collarOmega0]
        rw [← Real.exp_nat_mul]; congr 1
        simp only [projH4_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, basisVec4_apply,
          Fin.isValue, ↓reduceIte, mul_one]; ring
      rw [hΩ_t]
      have hsqt1 : (sq + t • basisVec4 1) 1 = sq 1 + t := by
        simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, basisVec4_apply]
      rw [hsqt1]
      have hexp_cancel : Real.exp (-κ * (sq 1 + t - 1)) * Real.exp (κ * (sq 1 + t - 1)) = 1 := by
        rw [← Real.exp_add]; simp
      linear_combination -4 * (Real.exp (unitKerrKappa b * (sq 1 + t - 1)) * c₀ -
        J.w1 (sq + t • basisVec4 1)) * hexp_cancel
    have hrhs : HasDerivAt
        (fun t : ℝ => -4 * (Real.exp (unitKerrKappa b * (sq 1 + t - 1)) * c₀ -
          J.w1 (sq + t • basisVec4 1)))
        (-4 * (unitKerrKappa b * Real.exp (unitKerrKappa b * (sq 1 - 1)) * c₀ -
          pderiv4 1 J.w1 sq)) 0 := by
      have he2 : HasDerivAt (fun t : ℝ => Real.exp (unitKerrKappa b * (sq 1 + t - 1)) * c₀)
          (unitKerrKappa b * Real.exp (unitKerrKappa b * (sq 1 - 1)) * c₀) 0 := by
        have hlin : HasDerivAt (fun t : ℝ => unitKerrKappa b * (sq 1 + t - 1))
            (unitKerrKappa b) 0 :=
          ((((hasDerivAt_id (0 : ℝ)).const_add (sq 1)).sub_const 1).const_mul
            (unitKerrKappa b)).congr_deriv (by ring)
        have hex0 : Real.exp (unitKerrKappa b * (sq 1 + 0 - 1)) =
            Real.exp (unitKerrKappa b * (sq 1 - 1)) := by rw [add_zero]
        exact (hlin.exp.mul_const c₀).congr_deriv (by rw [hex0]; ring)
      exact ((he2.fun_sub (hasDerivAt_ray4 hdw1_sq 1)).const_mul (-4)).congr_deriv (by ring)
    have hzero_eq : 0 = -4 * (unitKerrKappa b * Real.exp (unitKerrKappa b * (sq 1 - 1)) * c₀ -
        pderiv4 1 J.w1 sq) :=
      hlhs.unique (hrhs.congr_of_eventuallyEq hev_prod)
    have hsq1 : sq 1 = q 1 := by simp [sq, cylToStereo4]
    rw [hsq1] at hzero_eq
    dsimp [J_C, cylUnitKerrVacJet, kerrExpWeight, c₀]
    have hex1 : Real.exp (1 * unitKerrKappa b * (q 1 - 1)) =
        Real.exp (unitKerrKappa b * (q 1 - 1)) := by rw [one_mul]
    rw [hex1]
    linarith
  · -- Part 2: When `J_P.w1 = J_C.w1` on `{q ∈ cylSlab4 c | q 0 = 0}`, `Δ₂ = 0` on `H`,
    -- giving `b22, b23, h22, h23, h33`:
    intro hw1_eq q hq hq0
    have hq_S : q ∈ S := hH_in_S q hq hq0
    have hΔ_zero : ∀ y ∈ cylSlab4 c, y 0 = 0 → Δ₂ y = 0 := by
      intro y hy hy0
      rw [hΔ₂_on_H y hy hy0, hw1_eq y hy hy0, sub_self, mul_zero, zero_smul]
    have hpΔ_zero : ∀ k : Fin 4, k ≠ 0 → ∀ α : Fin 4,
        pderiv4 k (fun w => Δ₂ w α) q = 0 := by
      intro k hk α
      have h0k : (0 : Fin 4) ≠ k := Ne.symm hk
      have hd_Δ : DifferentiableAt ℝ (fun w => Δ₂ w α) q :=
        ((hΔ₂_cd1 α).contDiffAt (hS_open.mem_nhds hq_S)).differentiableAt one_ne_zero
      have hline : (fun t : ℝ => Δ₂ (q + t • basisVec4 k) α) =ᶠ[𝓝 (0 : ℝ)] fun _ => 0 := by
        filter_upwards [eventually_ray_mem_open4 hopen_slab hq k] with t ht
        have ht0 : (q + t • basisVec4 k) 0 = 0 := by simp [hq0, basisVec4_apply, h0k]
        simp [hΔ_zero _ ht ht0]
      exact pderiv4_eq_of_hasDerivAt hd_Δ
        ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hline)
    have hdiff := pullback_jet2_diff_of_jet1_eq_on_H hS_open hS.isOpen_UK
      (fun α β => hS.gK_cd 2 α β) hS.gK_symm hΨB_cd3 hΨA_cd3 hΨB_maps hΨA_maps
      h0_on_H h1_on_H hq_S hq0
    dsimp only at hdiff
    have hp2_eq : ∀ i j : Fin 4, i ≠ 0 → j ≠ 0 →
        pderiv4 0 (pderiv4 0 (fun w => h_B w i j)) q =
          pderiv4 0 (pderiv4 0 (fun w => h_A w i j)) q := by
      intro i j hi hj
      have h2 := hdiff.2.2.2.2.2 i j hi hj
      change pderiv4 0 (pderiv4 0 (fun w => h_B w i j)) q -
        pderiv4 0 (pderiv4 0 (fun w => h_A w i j)) q = _ at h2
      have hΔq : ∀ μ : Fin 4,
          pderiv4 0 (pderiv4 0 (fun u => Ψ_B u μ)) q -
            pderiv4 0 (pderiv4 0 (fun u => Ψ_A u μ)) q = 0 := fun μ => by
        change Δ₂ q μ = 0; simp [hΔ_zero q hq hq0]
      have hpΔ_i : ∀ α : Fin 4,
          pderiv4 i (fun w => pderiv4 0 (pderiv4 0 (fun u => Ψ_B u α)) w -
            pderiv4 0 (pderiv4 0 (fun u => Ψ_A u α)) w) q = 0 := hpΔ_zero i hi
      have hpΔ_j : ∀ β : Fin 4,
          pderiv4 j (fun w => pderiv4 0 (pderiv4 0 (fun u => Ψ_B u β)) w -
            pderiv4 0 (pderiv4 0 (fun u => Ψ_A u β)) w) q = 0 := hpΔ_zero j hj
      simp only [hΔq, hpΔ_i, hpΔ_j, mul_zero, zero_mul, add_zero, Finset.sum_const_zero] at h2
      exact sub_eq_zero.mp h2
    obtain ⟨_, _, _, _, _, b12, b13, b22, b23, b33⟩ := hB_eval q hq hq0
    obtain ⟨_, _, _, _, _, a12, a13, a22, a23, a33⟩ := hA_eval q hq hq0
    have e12 : -(J_C.g22 q * J_C.b22 q + 2 * (J_C.k22 q * J_C.b12 q + J_C.k23 q * J_C.b13 q)) =
        -(J_C.g22 q * J_P.b22 q + 2 * (J_C.k22 q * J_C.b12 q + J_C.k23 q * J_C.b13 q)) :=
      b12.symm.trans ((hp2_eq 1 2 (by decide) (by decide)).trans a12)
    have e13 : -(J_C.g33 q * J_C.b23 q + 2 * (J_C.k23 q * J_C.b12 q + J_C.k33 q * J_C.b13 q)) =
        -(J_C.g33 q * J_P.b23 q + 2 * (J_C.k23 q * J_C.b12 q + J_C.k33 q * J_C.b13 q)) :=
      b13.symm.trans ((hp2_eq 1 3 (by decide) (by decide)).trans a13)
    have hq_band : |q 2| < 1 := cylSlab4_sub_band c hq
    have hlt := abs_lt.mp hq_band
    have h1mz2_pos : 0 < 1 - (q 2) ^ 2 := by
      have hfac : 1 - (q 2) ^ 2 = (1 - q 2) * (1 + q 2) := by ring
      rw [hfac]; exact mul_pos (by linarith [hlt.2]) (by linarith [hlt.1])
    have hg22_ne : J_C.g22 q ≠ 0 := by
      dsimp [J_C, cylUnitKerrVacJet, cylKerrG22_1D]
      exact ne_of_gt (div_pos (by positivity) (mul_pos (by positivity) h1mz2_pos))
    have hg33_ne : J_C.g33 q ≠ 0 := by
      dsimp [J_C, cylUnitKerrVacJet, cylKerrG33_1D]
      exact ne_of_gt (div_pos (mul_pos (by norm_num) h1mz2_pos) (by positivity))
    have hb22_eq : J_C.b22 q = J_P.b22 q := by
      have hmul : J_C.g22 q * (J_C.b22 q - J_P.b22 q) = 0 := by linear_combination -e12
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hg22_ne)
    have hb23_eq : J_C.b23 q = J_P.b23 q := by
      have hmul : J_C.g33 q * (J_C.b23 q - J_P.b23 q) = 0 := by linear_combination -e13
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hg33_ne)
    exact ⟨hb22_eq, hb23_eq,
      b22.symm.trans ((hp2_eq 2 2 (by decide) (by decide)).trans a22),
      b23.symm.trans ((hp2_eq 2 3 (by decide) (by decide)).trans a23),
      b33.symm.trans ((hp2_eq 3 3 (by decide) (by decide)).trans a33)⟩

/-- Full Stage-3..5 agreement (`w1, b22, b23, h22, h23, h33`) of `cylUnitKerrVacJet b` and
`cylPullbackJetData4 c (unitKerrVacJet b hb c)` across `cylSlab4 c`. -/
private lemma cylPullback_unitKerrVacJet_stage345_on (b : ℝ) (hb : |b| < 1) (c : Bool)
    {x : Vec4} (hx : x ∈ cylSlab4 c) :
    let J_C := cylUnitKerrVacJet b
    let J_P := cylPullbackJetData4 c (unitKerrVacJet b hb c)
    J_C.w1 x = J_P.w1 x ∧
    J_C.b22 x = J_P.b22 x ∧ J_C.b23 x = J_P.b23 x ∧
    J_C.h22 x = J_P.h22 x ∧ J_C.h23 x = J_P.h23 x ∧ J_C.h33 x = J_P.h33 x := by
  intro J_C J_P
  let hS := unitKerrSliceData b hb c
  have hkap_ne : unitKerrKappa b ≠ 0 := (unitKerrKappa_pos hb).ne'
  -- Step 1: Identify `unitKerrStatW1Init b hb c (cylToStereo4 c q_init) = cylKerrW1_1D b (q_init 2)`
  -- at `q_init ∈ cylSlab4 c` (`q_init 0 = 0`, `q_init 1 = 1`) by applying Part 1 to `w1_init = 0`:
  have hw1_init_eval : ∀ q_init ∈ cylSlab4 c, q_init 0 = 0 → q_init 1 = 1 →
      unitKerrStatW1Init b hb c (cylToStereo4 c q_init) = cylKerrW1_1D b (q_init 2) := by
    intro q_init hqi hqi0 hqi1
    let sqi := cylToStereo4 c q_init
    have hsqi : sqi ∈ cylH4 0 2 := mapsTo_cylToStereo4_cylH4_02 c hqi
    have hsqi0 : sqi 0 = 0 := by simp [sqi, cylToStereo4, hqi0]
    have hsqi1 : sqi 1 = 1 := by simp [sqi, cylToStereo4, hqi1]
    have hinit_eq : collarInitSlice4 1 sqi = sqi := collarInitSlice4_eq_self hsqi0 hsqi1
    let J₀ := unitKerrZeroWJet b hb c
    have hode₀ := (cylPullback_cubicCollar_w1_ode_and_stage45 b hb c
      (w1_init := fun _ => 0) contDiffOn_const).1 q_init hqi hqi0
    change pderiv4 1 J₀.w1 sqi = unitKerrKappa b * J_C.w1 q_init at hode₀
    have hJC_qi : J_C.w1 q_init = cylKerrW1_1D b (q_init 2) := by
      simp [J_C, cylUnitKerrVacJet, kerrExpWeight, hqi1]
    rw [hJC_qi] at hode₀
    -- Relate `ricci4 (jetDoubleNullMetric4 J₀.toStage2) sqi 0 1` to `2 * pderiv4 1 J₀.w1 sqi`:
    let hzero14 : ContDiffOn ℝ (((3 + 11 : ℕ) : ℕ∞) : WithTop ℕ∞)
        (fun _ : Vec4 => (0 : ℝ)) (cylH4 0 2) := contDiffOn_const
    let hzero7 : ContDiffOn ℝ (((3 + 4 : ℕ) : ℕ∞) : WithTop ℕ∞)
        (fun _ : Vec4 => (0 : ℝ)) (cylH4 0 2) := contDiffOn_const
    have hJ₀_eq3 : doubleNullCubicCollarJet4 (r := 3) hS hzero14 (fun _ => 0) = J₀ := by
      unfold J₀ unitKerrZeroWJet doubleNullCubicCollarJet4 collarW2 collarQ3; rfl
    have hric_full : ricci4 (jetDoubleNullMetric4 J₀) sqi 0 1 = 0 := by
      rw [← hJ₀_eq3]
      exact doubleNullCubicCollarJet4_ricci_zero_on_H hS hzero14 hzero7 hsqi hsqi0 0 1
    have hJ₀_cd2 : JetDataContDiffOn4 2 0 2 J₀ :=
      ((contDiffOn_doubleNullCubicCollar4 (r := 0) hS
        (w1_init := fun _ => 0) contDiffOn_const
        (w2_init := fun _ => 0) contDiffOn_const).2.1).of_le (by omega)
    have hΩ₀_pos : ∀ w ∈ cylH4 0 2, 0 < J₀.Ω₀ w := fun _ _ => collarOmega0_pos _ _ _
    have hg22_pos : ∀ w ∈ cylH4 0 2, 0 < J₀.g22 w := fun w hw =>
      hS.g22_pos (projH4 w) (projH4_mem_cylH4.mpr hw)
    have hdet0_pos : ∀ w ∈ cylH4 0 2, 0 < J₀.g22 w * J₀.g33 w - (J₀.g23 w) ^ 2 :=
      fun w hw => hS.det0_pos (projH4 w) (projH4_mem_cylH4.mpr hw)
    have hsub3 := ricci4_jet_sub_toStage3 hJ₀_cd2 hΩ₀_pos hg22_pos hdet0_pos hsqi hsqi0 0 1
    simp only [Fin.isValue, Fin.reduceEq, and_false, or_self, ↓reduceIte] at hsub3
    have hsub2 := (ricci4_jet_toStage3_sub_toStage2 hJ₀_cd2 hΩ₀_pos hg22_pos hdet0_pos hsqi hsqi0).2
    have hric_st2 : ricci4 (jetDoubleNullMetric4 J₀.toStage2) sqi 0 1 =
        2 * (unitKerrKappa b * cylKerrW1_1D b (q_init 2)) := by
      linarith [hric_full, hsub3, hsub2, hode₀]
    dsimp [unitKerrStatW1Init]
    change ricci4 (jetDoubleNullMetric4 J₀.toStage2) (collarInitSlice4 1 sqi) 0 1 /
        (2 * unitKerrKappa b) = _
    rw [hinit_eq, hric_st2]
    field_simp [hkap_ne]
  -- Step 2: Integrate `pderiv4 1 J_S.w1` from `v = 1` to `q 1` for `J_S = unitKerrVacJet b hb c`:
  let hw1_S : ContDiffOn ℝ (((0 + 11 : ℕ) : ℕ∞) : WithTop ℕ∞)
      (unitKerrStatW1Init b hb c) (cylH4 0 2) :=
    (contDiffOn_unitKerrStatW1Init b hb c).of_le (WithTop.coe_le_coe.mpr le_top)
  let hw2_0 : ContDiffOn ℝ (((0 + 4 : ℕ) : ℕ∞) : WithTop ℕ∞)
      (fun _ : Vec4 => (0 : ℝ)) (cylH4 0 2) := contDiffOn_const
  obtain ⟨hode_S, hst45_S⟩ := cylPullback_cubicCollar_w1_ode_and_stage45 b hb c hw1_S
  have hw1_on_H : ∀ q ∈ cylSlab4 c, q 0 = 0 → J_P.w1 q = J_C.w1 q := by
    intro q hq hq0
    let q_init : Vec4 := mkVec4 0 1 (q 2) (q 3)
    have hqi_slab : q_init ∈ cylSlab4 c := by
      cases c <;> simp only [cylSlab4, Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred, q_init,
        mkVec4_one, mkVec4_two] at hq ⊢
      · exact ⟨by norm_num, by norm_num, hq.2.2.1, hq.2.2.2⟩
      · exact ⟨by norm_num, by norm_num, hq.2.2.1, hq.2.2.2⟩
    let Δv : ℝ := q 1 - 1
    let q_ray : ℝ → Vec4 := fun t => mkVec4 0 (1 + t * Δv) (q 2) (q 3)
    have hqray_slab : ∀ t ∈ Icc (0 : ℝ) 1, q_ray t ∈ cylSlab4 c := by
      intro t ⟨ht0, ht1⟩
      cases c <;> simp only [cylSlab4, Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred, q_ray,
        mkVec4_one, mkVec4_two] at hq ⊢
      · refine ⟨by nlinarith [hq.1], by nlinarith [hq.2.1], hq.2.2.1, hq.2.2.2⟩
      · refine ⟨by nlinarith [hq.1], by nlinarith [hq.2.1], hq.2.2.1, hq.2.2.2⟩
    let sqi := cylToStereo4 c q_init
    have hsq_ray : ∀ t : ℝ, cylToStereo4 c (q_ray t) = sqi + (t * Δv) • basisVec4 1 := by
      intro t; ext i; fin_cases i <;>
        simp [cylToStereo4, q_ray, q_init, sqi, basisVec4_apply]
    let g_ray : ℝ → ℝ := fun t =>
      (unitKerrVacJet b hb c).w1 (cylToStereo4 c (q_ray t)) -
        Real.exp (unitKerrKappa b * (t * Δv)) * cylKerrW1_1D b (q 2)
    have hw1_cd1 : ContDiffOn ℝ 1 (unitKerrVacJet b hb c).w1 (cylH4 0 2) :=
      ((contDiffOn_unitKerrVacJet_fields b hb c).2.2.2.2.2.2.2.2.2.1).of_le
        (WithTop.coe_le_coe.mpr le_top)
    have hg_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g_ray 0 t := by
      intro t ht
      have hqt_slab : q_ray t ∈ cylSlab4 c := hqray_slab t ht
      have hqt0 : (q_ray t) 0 = 0 := by simp [q_ray]
      have hsqt_cyl : cylToStereo4 c (q_ray t) ∈ cylH4 0 2 :=
        mapsTo_cylToStereo4_cylH4_02 c hqt_slab
      have hdw : DifferentiableAt ℝ (unitKerrVacJet b hb c).w1 (cylToStereo4 c (q_ray t)) :=
        (hw1_cd1.contDiffAt ((isOpen_cylH4 0 2).mem_nhds hsqt_cyl)).differentiableAt one_ne_zero
      have hlin_t : HasDerivAt (fun s : ℝ => cylToStereo4 c (q_ray s)) (Δv • basisVec4 1) t := by
        have hfn : (fun s : ℝ => cylToStereo4 c (q_ray s)) =
            fun s : ℝ => sqi + (s * Δv) • basisVec4 1 := funext hsq_ray
        rw [hfn]
        have h0 := (((hasDerivAt_id t).mul_const Δv).smul_const (basisVec4 1)).const_add sqi
        rwa [one_mul] at h0
      have hd1 : HasDerivAt (fun s : ℝ => (unitKerrVacJet b hb c).w1 (cylToStereo4 c (q_ray s)))
          (Δv * pderiv4 1 (unitKerrVacJet b hb c).w1 (cylToStereo4 c (q_ray t))) t := by
        have hc := hdw.hasFDerivAt.comp_hasDerivAt t hlin_t
        exact hc.congr_deriv (by simp [pderiv4, map_smul, smul_eq_mul])
      have hd2 : HasDerivAt
          (fun s : ℝ => Real.exp (unitKerrKappa b * (s * Δv)) * cylKerrW1_1D b (q 2))
          (Δv * (unitKerrKappa b * Real.exp (unitKerrKappa b * (t * Δv)) * cylKerrW1_1D b (q 2)))
          t := by
        have h1 : HasDerivAt (fun s : ℝ => unitKerrKappa b * (s * Δv)) (unitKerrKappa b * (1 * Δv)) t :=
          ((hasDerivAt_id t).mul_const Δv).const_mul (unitKerrKappa b)
        exact (h1.exp.mul_const (cylKerrW1_1D b (q 2))).congr_deriv (by ring)
      have hode_t := hode_S (q_ray t) hqt_slab hqt0
      change pderiv4 1 (unitKerrVacJet b hb c).w1 (cylToStereo4 c (q_ray t)) =
        unitKerrKappa b * J_C.w1 (q_ray t) at hode_t
      have hJC_t : J_C.w1 (q_ray t) =
          Real.exp (unitKerrKappa b * (t * Δv)) * cylKerrW1_1D b (q 2) := by
        dsimp [J_C, cylUnitKerrVacJet, kerrExpWeight, q_ray]
        congr 2; ring
      rw [hJC_t] at hode_t
      exact (hd1.fun_sub hd2).congr_deriv (by rw [hode_t]; ring)
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht => (hg_deriv t ht).hasDerivWithinAt)
      (C := 0) (fun _ _ => by simp)
      (convex_Icc (0 : ℝ) 1) (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    have hg0 : g_ray 0 = 0 := by
      have hq0_eq : q_ray 0 = q_init := by
        ext i; fin_cases i <;> simp [q_ray, q_init]
      have hsqi_cyl : sqi ∈ cylH4 0 2 := mapsTo_cylToStereo4_cylH4_02 c hqi_slab
      have hsqi0 : sqi 0 = 0 := by simp [sqi, cylToStereo4, q_init]
      have hsqi1 : sqi 1 = 1 := by simp [sqi, cylToStereo4, q_init]
      have hv0 := ((doubleNullCubicCollarJet4_at_v0 hS hw1_S hw2_0).1 sqi hsqi_cyl hsqi0 hsqi1).1
      have hinit_val := hw1_init_eval q_init hqi_slab (by simp [q_init]) (by simp [q_init])
      dsimp [g_ray]
      rw [hq0_eq]
      change (doubleNullCubicCollarJet4 (r := 0) hS hw1_S (fun _ => 0)).w1 sqi - _ = 0
      rw [hv0, show sqi = cylToStereo4 c q_init from rfl, hinit_val]
      simp [q_init]
    have hg1 : g_ray 1 = 0 := by
      rw [hg0, sub_zero, zero_mul, norm_le_zero_iff] at hmvt; exact hmvt
    have hq1_eq : q_ray 1 = q := by
      ext i; fin_cases i <;> simp [q_ray, Δv, hq0]
    dsimp [g_ray] at hg1
    rw [hq1_eq] at hg1
    dsimp [J_P, J_C, cylPullbackJetData4, cylUnitKerrVacJet, kerrExpWeight, Δv] at hg1 ⊢
    have hex_eq : Real.exp (unitKerrKappa b * (1 * (q 1 - 1))) =
        Real.exp (1 * unitKerrKappa b * (q 1 - 1)) :=
      congr_arg Real.exp (by ring)
    rw [hex_eq] at hg1
    linarith
  -- Step 3: Deduce all 6 Stage-3..5 fields at arbitrary `x ∈ cylSlab4 c` via `q := projH4 x`:
  let q := projH4 x
  have hq : q ∈ cylSlab4 c := projH4_mem_cylSlab4 c hx
  have hq0 : q 0 = 0 := projH4_zero x
  obtain ⟨eb22, eb23, eh22, eh23, eh33⟩ := hst45_S hw1_on_H q hq hq0
  have ew1 : J_C.w1 q = J_P.w1 q := (hw1_on_H q hq hq0).symm
  have hJ_S_proj : JetDataProjInvOn4 (cylH4 0 2) (unitKerrVacJet b hb c) :=
    (unitKerrVacJet_compat b hb).1 c |>.1
  have hsx_cyl : cylToStereo4 c x ∈ cylH4 0 2 := mapsTo_cylToStereo4_cylH4_02 c hx
  have hsq_eq : projH4 (cylToStereo4 c x) = cylToStereo4 c q := projH4_cylToStereo4 c x
  obtain ⟨_, _, _, _, _, _, _, _, _, pw1, pb22, pb23, ph22, ph23, ph33, _⟩ :=
    hJ_S_proj (cylToStereo4 c x) hsx_cyl
  have hJP_proj :
      J_P.w1 x = J_P.w1 q ∧ J_P.b22 x = J_P.b22 q ∧ J_P.b23 x = J_P.b23 q ∧
      J_P.h22 x = J_P.h22 q ∧ J_P.h23 x = J_P.h23 q ∧ J_P.h33 x = J_P.h33 q := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp [J_P, cylPullbackJetData4]; rw [← pw1, hsq_eq]
    · dsimp [J_P, cylPullbackJetData4, cylPullVec2, cylInvJac22, cylInvJac23, cylDrho, cylRho]
      rw [← pb22, ← pb23, hsq_eq]; dsimp only [q]; simp [projH4_two, projH4_three]
    · dsimp [J_P, cylPullbackJetData4, cylPullVec3, cylInvJac32, cylInvJac33, cylDrho, cylRho]
      rw [← pb22, ← pb23, hsq_eq]; dsimp only [q]; simp [projH4_two, projH4_three]
    · dsimp [J_P, cylPullbackJetData4, cylPullSym22, cylJac22, cylJac32, cylDrho, cylRho]
      rw [← ph22, ← ph23, ← ph33, hsq_eq]; dsimp only [q]; simp [projH4_two, projH4_three]
    · dsimp [J_P, cylPullbackJetData4, cylPullSym23, cylJac22, cylJac23, cylJac32, cylJac33,
        cylDrho, cylRho]
      rw [← ph22, ← ph23, ← ph33, hsq_eq]; dsimp only [q]; simp [projH4_two, projH4_three]
    · dsimp [J_P, cylPullbackJetData4, cylPullSym33, cylJac23, cylJac33, cylDrho, cylRho]
      rw [← ph22, ← ph23, ← ph33, hsq_eq]; dsimp only [q]; simp [projH4_two, projH4_three]
  have hJC_proj :
      J_C.w1 x = J_C.w1 q ∧ J_C.b22 x = J_C.b22 q ∧ J_C.b23 x = J_C.b23 q ∧
      J_C.h22 x = J_C.h22 q ∧ J_C.h23 x = J_C.h23 q ∧ J_C.h33 x = J_C.h33 q := by
    dsimp [J_C, cylUnitKerrVacJet, q]
    simp [kerrExpWeight_projH4, projH4_two]
  exact ⟨hJC_proj.1.trans (ew1.trans hJP_proj.1.symm),
    hJC_proj.2.1.trans (eb22.trans hJP_proj.2.1.symm),
    hJC_proj.2.2.1.trans (eb23.trans hJP_proj.2.2.1.symm),
    hJC_proj.2.2.2.1.trans (eh22.trans hJP_proj.2.2.2.1.symm),
    hJC_proj.2.2.2.2.1.trans (eh23.trans hJP_proj.2.2.2.2.1.symm),
    hJC_proj.2.2.2.2.2.trans (eh33.trans hJP_proj.2.2.2.2.2.symm)⟩

/-- Complete chart-independent Stage-0..5 background jet identity on `cylSlab4 c`:
`cylUnitKerrVacJet b` agrees in all 15 Stage-0..5 fields with
`cylPullbackJetData4 c (unitKerrVacJet b hb c)` for both `c = true` and `c = false`. -/
theorem cylPullback_unitKerrVacJet_eq_on (b : ℝ) (hb : |b| < 1) (c : Bool) :
    JetDataEqOnStage5_4 (cylSlab4 c)
      (cylUnitKerrVacJet b) (cylPullbackJetData4 c (unitKerrVacJet b hb c)) := by
  intro x hx
  obtain ⟨e1, e2, e3, e4⟩ := cylPullback_unitKerrVacJet_stage0_on b hb c (cylSlab4_sub_band c hx)
  obtain ⟨e5, e6, e7, e8, e9⟩ := cylPullback_unitKerrVacJet_stage12_on b hb c hx
  obtain ⟨e10, e11, e12, e13, e14, e15⟩ := cylPullback_unitKerrVacJet_stage345_on b hb c hx
  exact ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15⟩

end TruthMines.SubextremalKerrHorizonGluing
