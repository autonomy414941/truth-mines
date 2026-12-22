module

public import TruthMines.BlackHoleUniqueness.UnmarkedNonIsometry

/-!
# Intrinsic Horizon Universality and Arbitrary-`C^k` Horizon-Jet Agreement Across `S²`

Proves:
1. `distortedExtremalKerrPolarMetric4_horizon_eq_kerr_off_radial`: unconditionally for every
   multipole sequence `q`, every non-`(1, 1)` metric component of
   `distortedExtremalKerrPolarMetric4 b a₀ N q` coincides on `{z 1 = 0}` across both stereographic
   charts of `S²` (including both poles) with undistorted extremal Kerr
   `extremalKerrPolarMetric4 b a₀`, so every member induces the exact extremal Kerr degenerate
   horizon geometry on `{z 1 = 0} = ℝ × S²`.
2. `distortedExtremalKerrPolarMetric4_iteratedFDeriv_eq_kerr`: whenever `q_2 = ⋯ = q_{k+2} = 0`,
   every metric component `(μ, ν) ∈ Fin 4 × Fin 4` (including the transverse `(1, 1)` component)
   has identical `j`-th 4D Fréchet derivative `iteratedFDeriv ℝ j` (`0 ≤ j ≤ k`) to
   `extremalKerrPolarMetric4 b a₀` at every horizon point `z` (`z 1 = 0`) of both charts of `S²`.
3. `extremalKerrPolarMetric4_eq_of_zero_on_Icc`: when `q` vanishes on `Finset.Icc 2 N`, the polar
   metric and polar domain coincide globally with undistorted extremal Kerr.
-/

@[expose] public section

noncomputable section

open Filter Finset Function Matrix Polynomial Set Topology
open scoped ContDiff

namespace TruthMines.BlackHoleUniqueness

/-! ### 1. Arbitrary-`C^k` `iteratedFDeriv` Horizon-Jet Indistinguishability Across `S²` -/

/-- Exact undistorted extremal Kerr metric (`q = 0`) on the North (`isNorth = true`) and South
(`isNorth = false`) stereographic `S²` polar charts `(v, r, X, Y)`. -/
def extremalKerrPolarMetric4 (isNorth : Bool) (a₀ : ℝ) : Sym2Field4 :=
  distortedExtremalKerrPolarMetric4 isNorth a₀ 2 (fun _ => 0)

/-- Maximal open two-sided stereographic polar domain for undistorted extremal Kerr (`q = 0`). -/
def extremalKerrPolarDomain4 (isNorth : Bool) (a₀ : ℝ) : Set Vec4 :=
  distortedExtremalKerrPolarDomain4 isNorth a₀ 2 (fun _ => 0)

private def scaleCoordCLM4 (μ : Fin 4) : ℝ →L[ℝ] (Vec4 →L[ℝ] ℝ) :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (coordCLM4 μ)

private lemma pderiv4_coord1_pow (m : ℕ) (w : Vec4) (μ : Fin 4) :
    pderiv4 μ (fun u : Vec4 => (u 1) ^ (m + 1)) w =
      if μ = 1 then ((m + 1 : ℝ) * (w 1) ^ m) else 0 := by
  refine pderiv4_eq_of_hasDerivAt ((differentiableAt_coord4 1 w).pow (m + 1)) ?_
  have hsh : (fun t : ℝ => ((w + t • basisVec4 μ) 1) ^ (m + 1)) =
      fun t : ℝ => (w 1 + t * (if μ = 1 then 1 else 0)) ^ (m + 1) := by
    ext t; fin_cases μ <;> simp [basisVec4_apply]
  rw [hsh]
  split_ifs with hμ
  · have hlin : HasDerivAt (fun t : ℝ => w 1 + t * 1) 1 0 :=
      (((hasDerivAt_id (0 : ℝ)).mul_const (1 : ℝ)).const_add (w 1)).congr_deriv (by ring)
    exact (hlin.pow (m + 1)).congr_deriv (by simp)
  · simp only [mul_zero, add_zero]
    exact hasDerivAt_const (0 : ℝ) ((w 1) ^ (m + 1))

private lemma iteratedFDeriv_pow_coord1_mul_eq_zero (k : ℕ) :
    ∀ {Ω : Set Vec4}, IsOpen Ω → ∀ {Rem : Vec4 → ℝ},
      ContDiffOn ℝ (⊤ : ℕ∞) Rem Ω → ∀ {F : Vec4 → ℝ},
      (∀ w ∈ Ω, F w = (w 1) ^ (k + 1) * Rem w) →
      ∀ {z : Vec4}, z ∈ Ω → z 1 = 0 → ∀ {j : ℕ}, j ≤ k →
      iteratedFDeriv ℝ j F z = 0 := by
  induction k with
  | zero =>
      intro Ω _ Rem _ F hF z hz_mem hz1 j hj
      have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
      subst hj0; ext m; simp [hF z hz_mem, hz1]
  | succ k ih =>
      intro Ω hΩ Rem hRem F hF z hz_mem hz1 j hj
      cases j with
      | zero => ext m; simp [hF z hz_mem, hz1]
      | succ l =>
          have hl : l ≤ k := Nat.le_of_succ_le_succ hj
          let G : Fin 4 → Vec4 → ℝ := fun μ w =>
            (if μ = 1 then ((k + 2 : ℝ) * Rem w) else 0) + w 1 * pderiv4 μ Rem w
          have hG_cd : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (G μ) Ω := by
            intro μ
            have hp : ContDiffOn ℝ (⊤ : ℕ∞) (pderiv4 μ Rem) Ω :=
              contDiffOn_pderiv4_top μ hΩ hRem
            have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : Vec4 =>
                if μ = 1 then ((k + 2 : ℝ) * Rem w) else 0) Ω := by
              by_cases hμ : μ = 1
              · simp only [hμ, ↓reduceIte]; exact contDiffOn_const.mul hRem
              · simp only [hμ, ↓reduceIte]; exact contDiffOn_const
            exact h1.add ((contDiff_coord4 1).contDiffOn.mul hp)
          let H : Fin 4 → Vec4 → (Vec4 →L[ℝ] ℝ) :=
            fun μ => ⇑(scaleCoordCLM4 μ) ∘ fun w : Vec4 => (w 1) ^ (k + 1) * G μ w
          have hfderiv_eq : ∀ w ∈ Ω, fderiv ℝ F w = (H 0 + H 1 + H 2 + H 3) w := by
            intro w hw
            have hev_w : F =ᶠ[𝓝 w] fun u : Vec4 => (u 1) ^ (k + 2) * Rem u := by
              filter_upwards [hΩ.mem_nhds hw] with u hu using hF u hu
            rw [hev_w.fderiv_eq]
            have hd_pow : DifferentiableAt ℝ (fun u : Vec4 => (u 1) ^ (k + 2)) w :=
              (differentiableAt_coord4 1 w).pow (k + 2)
            have hd_rem : DifferentiableAt ℝ Rem w :=
              (hRem.contDiffAt (hΩ.mem_nhds hw)).differentiableAt (by simp)
            ext v
            rw [fderiv_apply_eq_sum_pderiv4, Fin.sum_univ_four]
            simp only [Pi.add_apply, _root_.add_apply, H, Function.comp_apply,
              scaleCoordCLM4, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
              _root_.smul_apply, coordCLM4_apply, smul_eq_mul]
            have hp : ∀ μ : Fin 4,
                pderiv4 μ (fun u : Vec4 => (u 1) ^ (k + 2) * Rem u) w =
                  (w 1) ^ (k + 1) * G μ w := by
              intro μ
              rw [pderiv4_mul hd_pow hd_rem μ, pderiv4_coord1_pow (k + 1) w μ]
              dsimp only [G]
              push_cast
              split_ifs <;> ring
            rw [hp 0, hp 1, hp 2, hp 3]
            ring
          have hterm_cd : ∀ μ : Fin 4,
              ContDiffAt ℝ (⊤ : ℕ∞) (fun w : Vec4 => (w 1) ^ (k + 1) * G μ w) z := fun μ =>
            (((contDiff_coord4 1).pow (k + 1)).contDiffAt).mul
              ((hG_cd μ).contDiffAt (hΩ.mem_nhds hz_mem))
          have hH_cd : ∀ μ : Fin 4, ContDiffAt ℝ (l : ℕ∞) (H μ) z := fun μ =>
            (((scaleCoordCLM4 μ).contDiff.contDiffAt.comp z (hterm_cd μ)).of_le (by simp))
          have hH_zero : ∀ μ : Fin 4, iteratedFDeriv ℝ l (H μ) z = 0 := by
            intro μ
            dsimp only [H]
            rw [(scaleCoordCLM4 μ).iteratedFDeriv_comp_left (hterm_cd μ) (by simp),
              ih hΩ (hG_cd μ) (fun _ _ => rfl) hz_mem hz1 hl]
            ext; simp
          ext m
          rw [iteratedFDeriv_succ_apply_right]
          have hev_fd : (fun y => fderiv ℝ F y) =ᶠ[𝓝 z] H 0 + H 1 + H 2 + H 3 := by
            filter_upwards [hΩ.mem_nhds hz_mem] with w hw using hfderiv_eq w hw
          have h01 : ContDiffAt ℝ (l : ℕ∞) (H 0 + H 1) z := (hH_cd 0).add (hH_cd 1)
          have h012 : ContDiffAt ℝ (l : ℕ∞) (H 0 + H 1 + H 2) z := h01.add (hH_cd 2)
          rw [(hev_fd.iteratedFDeriv ℝ l).self_of_nhds,
            iteratedFDeriv_add_apply (f := H 0 + H 1 + H 2) (g := H 3) h012 (hH_cd 3),
            iteratedFDeriv_add_apply (f := H 0 + H 1) (g := H 2) h01 (hH_cd 2),
            iteratedFDeriv_add_apply (f := H 0) (g := H 1) (hH_cd 0) (hH_cd 1),
            hH_zero 0, hH_zero 1, hH_zero 2, hH_zero 3]
          simp

private def HasRPowFactor2D (m : ℕ) (f : ℝ → ℝ → ℝ) : Prop :=
  ∃ g : ℝ → ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => g p.1 p.2) ∧
    ∀ r y : ℝ, f r y = r ^ m * g r y

private lemma HasRPowFactor2D.add {m : ℕ} {f₁ f₂ : ℝ → ℝ → ℝ}
    (h₁ : HasRPowFactor2D m f₁) (h₂ : HasRPowFactor2D m f₂) :
    HasRPowFactor2D m (fun r y => f₁ r y + f₂ r y) := by
  rcases h₁ with ⟨g₁, hg₁, hf₁⟩; rcases h₂ with ⟨g₂, hg₂, hf₂⟩
  exact ⟨fun r y => g₁ r y + g₂ r y, hg₁.add hg₂, fun r y => by dsimp only; rw [hf₁, hf₂]; ring⟩

private lemma HasRPowFactor2D.sub {m : ℕ} {f₁ f₂ : ℝ → ℝ → ℝ}
    (h₁ : HasRPowFactor2D m f₁) (h₂ : HasRPowFactor2D m f₂) :
    HasRPowFactor2D m (fun r y => f₁ r y - f₂ r y) := by
  rcases h₁ with ⟨g₁, hg₁, hf₁⟩; rcases h₂ with ⟨g₂, hg₂, hf₂⟩
  exact ⟨fun r y => g₁ r y - g₂ r y, hg₁.sub hg₂, fun r y => by dsimp only; rw [hf₁, hf₂]; ring⟩

private lemma HasRPowFactor2D.neg {m : ℕ} {f : ℝ → ℝ → ℝ}
    (hf : HasRPowFactor2D m f) : HasRPowFactor2D m (fun r y => -f r y) := by
  rcases hf with ⟨g, hg, hf⟩
  exact ⟨fun r y => -g r y, hg.neg, fun r y => by dsimp only; rw [hf]; ring⟩

private lemma HasRPowFactor2D.mul_left {m : ℕ} {h f : ℝ → ℝ → ℝ}
    (hh : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => h p.1 p.2)) (hf : HasRPowFactor2D m f) :
    HasRPowFactor2D m (fun r y => h r y * f r y) := by
  rcases hf with ⟨g, hg, hf⟩
  exact ⟨fun r y => h r y * g r y, hh.mul hg, fun r y => by dsimp only; rw [hf]; ring⟩

private lemma HasRPowFactor2D.mul_right {m : ℕ} {f h : ℝ → ℝ → ℝ}
    (hf : HasRPowFactor2D m f) (hh : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => h p.1 p.2)) :
    HasRPowFactor2D m (fun r y => f r y * h r y) := by
  rcases hf with ⟨g, hg, hf⟩
  exact ⟨fun r y => g r y * h r y, hg.mul hh, fun r y => by dsimp only; rw [hf]; ring⟩

private lemma HasRPowFactor2D.of_hadamardQuotY {m : ℕ} {f : ℝ → ℝ → ℝ}
    (hf : HasRPowFactor2D m f) (y₀ : ℝ) :
    HasRPowFactor2D m (hadamardQuotY f y₀) := by
  rcases hf with ⟨g, hg_cd, hfg⟩
  refine ⟨hadamardQuotY g y₀, contDiff_hadamardQuotY hg_cd y₀, fun r y => ?_⟩
  unfold hadamardQuotY
  have hfun : f r = fun s => r ^ m * g r s := funext fun s => hfg r s
  rw [hfun]
  simp_rw [deriv_const_mul_field (r ^ m)]
  exact intervalIntegral.integral_const_mul (r ^ m) _

private lemma HasRPowFactor2D.of_hadamardQuotY2 {m : ℕ} {f : ℝ → ℝ → ℝ}
    (hf : HasRPowFactor2D m f) :
    HasRPowFactor2D m (hadamardQuotY2 f) :=
  ((hf.of_hadamardQuotY 1).of_hadamardQuotY (-1)).neg

private lemma hadamardQuotY_sub {f₁ f₂ : ℝ → ℝ → ℝ}
    (hf₁ : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry f₁))
    (hf₂ : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry f₂)) (y₀ r y : ℝ) :
    hadamardQuotY (fun s u => f₁ s u - f₂ s u) y₀ r y =
      hadamardQuotY f₁ y₀ r y - hadamardQuotY f₂ y₀ r y := by
  have hd1 : ∀ s : ℝ, DifferentiableAt ℝ (f₁ r) s := fun s =>
    ((hf₁.comp (contDiff_const.prodMk contDiff_id)).contDiffAt).differentiableAt (by simp)
  have hd2 : ∀ s : ℝ, DifferentiableAt ℝ (f₂ r) s := fun s =>
    ((hf₂.comp (contDiff_const.prodMk contDiff_id)).contDiffAt).differentiableAt (by simp)
  have hcont : ∀ (h : ℝ → ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry h) →
      Continuous (fun t : ℝ => deriv (h r) (y₀ + t * (y - y₀))) := by
    intro h hh
    have hhr : ContDiff ℝ (⊤ : ℕ∞) (h r) := hh.comp (contDiff_const.prodMk contDiff_id)
    have hd_cd : ContDiff ℝ (⊤ : ℕ∞) (deriv (h r)) :=
      (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp (hhr.fderiv_right (by simp))
    exact hd_cd.continuous.comp (by fun_prop)
  unfold hadamardQuotY
  have hcongr : ∀ t : ℝ, deriv (fun u => f₁ r u - f₂ r u) (y₀ + t * (y - y₀)) =
      deriv (f₁ r) (y₀ + t * (y - y₀)) - deriv (f₂ r) (y₀ + t * (y - y₀)) :=
    fun t => deriv_sub (hd1 _) (hd2 _)
  simp_rw [hcongr]
  exact intervalIntegral.integral_sub
    ((hcont f₁ hf₁).intervalIntegrable 0 1) ((hcont f₂ hf₂).intervalIntegrable 0 1)

private lemma hadamardQuotY2_sub {f₁ f₂ : ℝ → ℝ → ℝ}
    (hf₁ : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry f₁))
    (hf₂ : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry f₂)) (r y : ℝ) :
    hadamardQuotY2 (fun s u => f₁ s u - f₂ s u) r y =
      hadamardQuotY2 f₁ r y - hadamardQuotY2 f₂ r y := by
  unfold hadamardQuotY2
  have h1 : hadamardQuotY (fun s u => f₁ s u - f₂ s u) 1 =
      fun s u => hadamardQuotY f₁ 1 s u - hadamardQuotY f₂ 1 s u :=
    funext fun s => funext fun u => hadamardQuotY_sub hf₁ hf₂ 1 s u
  rw [h1, hadamardQuotY_sub (contDiff_hadamardQuotY hf₁ 1) (contDiff_hadamardQuotY hf₂ 1)]
  ring

private lemma hasRPowFactor2D_dek_diffs (k : ℕ) (a₀ : ℝ) (N : ℕ) {q : ℕ → ℝ}
    (hq : ∀ m ∈ Finset.Icc 2 (k + 2), q m = 0) :
    HasRPowFactor2D (k + 1) (fun r y => dekEUs N q r y - dekEUs 2 (fun _ => 0) r y) ∧
    HasRPowFactor2D (k + 1) (fun r y => dekDen a₀ N q r y - dekDen a₀ 2 (fun _ => 0) r y) ∧
    HasRPowFactor2D (k + 1) (fun r y => dekF00 a₀ N q r y - dekF00 a₀ 2 (fun _ => 0) r y) ∧
    HasRPowFactor2D (k + 1) (fun r y => dekF01 a₀ N q r y - dekF01 a₀ 2 (fun _ => 0) r y) ∧
    HasRPowFactor2D (k + 1) (fun r y => dekF11 a₀ N q r y - dekF11 a₀ 2 (fun _ => 0) r y) ∧
    HasRPowFactor2D (k + 1) (fun r y => dekF03 a₀ N q r y - dekF03 a₀ 2 (fun _ => 0) r y) ∧
    HasRPowFactor2D (k + 1) (fun r y => dekF13 a₀ N q r y - dekF13 a₀ 2 (fun _ => 0) r y) ∧
    HasRPowFactor2D (k + 1) (fun r y => dekF33 a₀ N q r y - dekF33 a₀ 2 (fun _ => 0) r y) ∧
    HasRPowFactor2D (k + 1) (fun r y =>
      dekBs a₀ N q r y * dekEVs N q r y -
        dekBs a₀ 2 (fun _ => 0) r y * dekEVs 2 (fun _ => 0) r y) ∧
    HasRPowFactor2D (k + 1) (fun r y =>
      (dekBs a₀ N q r y) ^ 2 * dekEVs N q r y -
        (dekBs a₀ 2 (fun _ => 0) r y) ^ 2 * dekEVs 2 (fun _ => 0) r y) ∧
    HasRPowFactor2D (k + 1) (fun r y =>
      hadamardQuotY2 (dekF03 a₀ N q) r y - hadamardQuotY2 (dekF03 a₀ 2 (fun _ => 0)) r y) ∧
    HasRPowFactor2D (k + 1) (fun r y =>
      hadamardQuotY2 (dekF13 a₀ N q) r y - hadamardQuotY2 (dekF13 a₀ 2 (fun _ => 0)) r y) ∧
    HasRPowFactor2D (k + 1) (fun r y =>
      hadamardQuotY2 (dekF33 a₀ N q) r y - hadamardQuotY2 (dekF33 a₀ 2 (fun _ => 0)) r y) ∧
    HasRPowFactor2D (k + 1) (fun r y =>
      hadamardQuotY2 (dekConeDelta a₀ N q) r y -
        hadamardQuotY2 (dekConeDelta a₀ 2 (fun _ => 0)) r y) := by
  have hsum1 : ∀ (P : ℕ → ℝ → ℝ),
      (∀ n, ContDiff ℝ (⊤ : ℕ∞) (P n)) →
      HasRPowFactor2D (k + 1) (fun r y => ∑ n ∈ Finset.Icc 2 N, q n * r ^ (n - 2) * P n y) := by
    intro P hP
    refine ⟨fun r y => ∑ n ∈ Finset.Icc 2 N,
      (if k + 3 ≤ n then q n * r ^ (n - (k + 3)) * P n y else 0), ?_, ?_⟩
    · refine ContDiff.sum fun n _ => ?_
      by_cases hkn : k + 3 ≤ n
      · simp only [hkn, ↓reduceIte]
        exact (contDiff_const.mul (contDiff_fst.pow _)).mul ((hP n).comp contDiff_snd)
      · simp only [hkn, ↓reduceIte]; exact contDiff_const
    · intro r y
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
      by_cases hkn : k + 3 ≤ n
      · simp only [hkn, ↓reduceIte]
        have hpow : r ^ (n - 2) = r ^ (k + 1) * r ^ (n - (k + 3)) := by
          rw [← pow_add]; congr 1; omega
        rw [hpow]; ring
      · simp only [hkn, ↓reduceIte, mul_zero]
        have hle : n ≤ k + 2 := by omega
        rw [hq n (Finset.mem_Icc.mpr ⟨hn2, hle⟩), zero_mul, zero_mul]
  have hU : HasRPowFactor2D (k + 1) (weylReducedU N q) :=
    hsum1 (fun n y => legendreP n y) (fun n => contDiff_legendreP n)
  have hPhi : HasRPowFactor2D (k + 1) (weylReducedPhi N q) :=
    hsum1 (fun n y => legendreP (n - 1) y) (fun n => contDiff_legendreP (n - 1))
  have hSig : HasRPowFactor2D (k + 1) (weylReducedSigma N q) :=
    hsum1 (fun n y => y * legendreP (n - 1) y - legendreP (n - 2) y)
      (fun n => (contDiff_id.mul (contDiff_legendreP (n - 1))).sub (contDiff_legendreP (n - 2)))
  have hV : HasRPowFactor2D (k + 1) (weylReducedV N q) := by
    refine ⟨fun r y => ∑ n ∈ Finset.Icc 2 N, ∑ l ∈ Finset.Icc 2 N,
      (if k + 3 ≤ n ∧ k + 3 ≤ l then
        ((n : ℝ) * (l : ℝ) / ((n : ℝ) + (l : ℝ))) * q n * q l * r ^ (n + l - (k + 5)) *
          (legendreP n y * legendreP l y - legendreP (n - 1) y * legendreP (l - 1) y)
       else 0), ?_, ?_⟩
    · refine ContDiff.sum fun n _ => ContDiff.sum fun l _ => ?_
      by_cases hkl : k + 3 ≤ n ∧ k + 3 ≤ l
      · simp only [hkl, and_self, ↓reduceIte]
        have hleg : ContDiff ℝ (⊤ : ℕ∞)
            (fun p : ℝ × ℝ =>
              legendreP n p.2 * legendreP l p.2 -
                legendreP (n - 1) p.2 * legendreP (l - 1) p.2) :=
          (((contDiff_legendreP (k := (⊤ : ℕ∞)) n).comp contDiff_snd).mul
            ((contDiff_legendreP (k := (⊤ : ℕ∞)) l).comp contDiff_snd)).sub
            (((contDiff_legendreP (k := (⊤ : ℕ∞)) (n - 1)).comp contDiff_snd).mul
              ((contDiff_legendreP (k := (⊤ : ℕ∞)) (l - 1)).comp contDiff_snd))
        exact (contDiff_const.mul (contDiff_fst.pow _)).mul hleg
      · simp only [hkl, ↓reduceIte]; exact contDiff_const
    · intro r y
      unfold weylReducedV
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l hl => ?_
      have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
      have hl2 : 2 ≤ l := (Finset.mem_Icc.mp hl).1
      by_cases hkl : k + 3 ≤ n ∧ k + 3 ≤ l
      · simp only [hkl, and_self, ↓reduceIte]
        have hpow : r ^ (n + l - 4) = r ^ (k + 1) * r ^ (n + l - (k + 5)) := by
          rw [← pow_add]; congr 1; omega
        rw [hpow]; ring
      · simp only [hkl, ↓reduceIte, mul_zero]
        by_cases hkn : k + 3 ≤ n
        · have hll : l ≤ k + 2 := by omega
          rw [hq l (Finset.mem_Icc.mpr ⟨hl2, hll⟩)]; ring
        · have hnn : n ≤ k + 2 := by omega
          rw [hq n (Finset.mem_Icc.mpr ⟨hn2, hnn⟩)]; ring
  have hSh : HasRPowFactor2D (k + 1) (dekSh N q) := by
    have heq : dekSh N q = fun r y => weylReducedPhi N q r y *
        (expSlope (r ^ 2 * weylReducedPhi N q r y) +
          expSlope (-(r ^ 2 * weylReducedPhi N q r y))) := by
      ext r y; unfold dekSh; ring
    rw [heq]
    refine hPhi.mul_right ?_
    have hp := contDiff_weylReducedPhi N q
    have ha1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => p.1 ^ 2 * weylReducedPhi N q p.1 p.2) :=
      (contDiff_fst.pow 2).mul hp
    exact (contDiff_expSlope.comp ha1).add (contDiff_expSlope.comp ha1.neg)
  have hUp : HasRPowFactor2D (k + 1) (dekUp N q) := by
    have heq : dekUp N q = fun r y => weylReducedU N q r y *
        (2 * expSlope (2 * (r ^ 2 * weylReducedU N q r y))) := by
      ext r y; unfold dekUp; ring
    rw [heq]
    refine hU.mul_right ?_
    have hu := contDiff_weylReducedU N q
    exact contDiff_const.mul
      (contDiff_expSlope.comp (contDiff_const.mul ((contDiff_fst.pow 2).mul hu)))
  have hVp : HasRPowFactor2D (k + 1) (dekVp N q) := by
    have heq : dekVp N q = fun r y => weylReducedV N q r y *
        (2 * expSlope (2 * (r ^ 4 * weylReducedV N q r y))) := by
      ext r y; unfold dekVp; ring
    rw [heq]
    refine hV.mul_right ?_
    have hv := contDiff_weylReducedV N q
    exact contDiff_const.mul
      (contDiff_expSlope.comp (contDiff_const.mul ((contDiff_fst.pow 4).mul hv)))
  have hDA3 : HasRPowFactor2D (k + 1) (dekDA3 a₀ N q) := by
    have heq : dekDA3 a₀ N q = fun r y =>
        dekSh N q r y * ((1 / 4 : ℝ) * a₀ ^ 2 * (y ^ 2 - 1) * r * dekSh N q r y *
          (4 + r ^ 4 * (dekSh N q r y) ^ 2)) +
        weylReducedSigma N q r y * (4 * a₀ * (1 + a₀ * r * weylReducedSigma N q r y)) := by
      ext r y; unfold dekDA3; ring
    rw [heq]
    have hsh_cd := contDiff_dekSh N q
    have hsig_cd := contDiff_weylReducedSigma N q
    exact (hSh.mul_right (by fun_prop)).add (hSig.mul_right (by fun_prop))
  have hDB : HasRPowFactor2D (k + 1) (dekDB a₀ N q) := by
    have heq : dekDB a₀ N q = fun r y =>
        dekSh N q r y * ((1 / 4 : ℝ) * a₀ ^ 2 *
          (y * r ^ 2 * dekSh N q r y + dekCh N q r y) *
          (4 * y + y * r ^ 4 * (dekSh N q r y) ^ 2 + r ^ 2 * dekSh N q r y * dekCh N q r y)) +
        weylReducedSigma N q r y * (4 * a₀ * (a₀ + r + a₀ * r ^ 2 * weylReducedSigma N q r y)) := by
      ext r y; unfold dekDB; ring
    rw [heq]
    have hsh_cd := contDiff_dekSh N q
    have hch_cd := contDiff_dekCh N q
    have hsig_cd := contDiff_weylReducedSigma N q
    exact (hSh.mul_right (by fun_prop)).add (hSig.mul_right (by fun_prop))
  have hDCt : HasRPowFactor2D (k + 1) (dekDCt a₀ N q) := by
    have heq : dekDCt a₀ N q = fun r y =>
        dekSh N q r y * ((1 / 2 : ℝ) * a₀ * (a₀ * (1 - y ^ 2) * r ^ 2 * dekSh N q r y +
          r * (r ^ 2 * dekSh N q r y + y * dekCh N q r y))) +
        weylReducedSigma N q r y * (a₀ ^ 2 *
          ((2 + r ^ 4 * (dekSh N q r y) ^ 2) + y * (r ^ 2 * dekSh N q r y * dekCh N q r y))) := by
      ext r y; unfold dekDCt; ring
    rw [heq]
    have hsh_cd := contDiff_dekSh N q
    have hch_cd := contDiff_dekCh N q
    exact (hSh.mul_right (by fun_prop)).add (hSig.mul_right (by fun_prop))
  have hDDt : HasRPowFactor2D (k + 1) (dekDDt a₀ N q) := by
    have heq : dekDDt a₀ N q = fun r y =>
        dekSh N q r y * (-(1 / 4 : ℝ) * a₀ ^ 2 * ((1 / 2 : ℝ) * ((1 + y) ^ 4 + (1 - y) ^ 4) *
          r ^ 2 * dekSh N q r y * (4 + r ^ 4 * (dekSh N q r y) ^ 2) +
          4 * y * (1 + y ^ 2) * (2 + r ^ 4 * (dekSh N q r y) ^ 2) * dekCh N q r y)) +
        weylReducedSigma N q r y * ((1 - y ^ 2) * 4 * a₀ *
          (2 * a₀ + r + a₀ * r ^ 2 * weylReducedSigma N q r y)) := by
      ext r y; unfold dekDDt; ring
    rw [heq]
    have hsh_cd := contDiff_dekSh N q
    have hch_cd := contDiff_dekCh N q
    have hsig_cd := contDiff_weylReducedSigma N q
    exact (hSh.mul_right (by fun_prop)).add (hSig.mul_right (by fun_prop))
  have hCombCt : HasRPowFactor2D (k + 1) (dekCombCt a₀ N q) := by
    unfold dekCombCt
    exact (hDCt.mul_left (contDiff_dekEUs N q)).add (hUp.mul_right (by fun_prop))
  have h0_pot : ∀ r y, weylReducedU 2 (fun _ => 0) r y = 0 ∧
      weylReducedV 2 (fun _ => 0) r y = 0 ∧
      weylReducedPhi 2 (fun _ => 0) r y = 0 ∧
      weylReducedSigma 2 (fun _ => 0) r y = 0 := fun r y => by
    simp [weylReducedU, weylReducedV, weylReducedPhi, weylReducedSigma]
  have h0_aux : ∀ r y,
      dekSh 2 (fun _ => 0) r y = 0 ∧
      dekUp 2 (fun _ => 0) r y = 0 ∧
      dekVp 2 (fun _ => 0) r y = 0 ∧
      dekDA3 a₀ 2 (fun _ => 0) r y = 0 ∧
      dekDB a₀ 2 (fun _ => 0) r y = 0 ∧
      dekDCt a₀ 2 (fun _ => 0) r y = 0 ∧
      dekDDt a₀ 2 (fun _ => 0) r y = 0 ∧
      dekCombCt a₀ 2 (fun _ => 0) r y = 0 ∧
      dekEUs 2 (fun _ => 0) r y = 1 ∧
      dekEVs 2 (fun _ => 0) r y = 1 := by
    intro r y
    rcases h0_pot r y with ⟨hu, hv, hp, hs⟩
    have hsh : dekSh 2 (fun _ => 0) r y = 0 := by unfold dekSh; rw [hp]; ring
    have hup : dekUp 2 (fun _ => 0) r y = 0 := by unfold dekUp; rw [hu]; ring
    have hvp : dekVp 2 (fun _ => 0) r y = 0 := by unfold dekVp; rw [hv]; ring
    have hda : dekDA3 a₀ 2 (fun _ => 0) r y = 0 := by unfold dekDA3; rw [hsh, hs]; ring
    have hdb : dekDB a₀ 2 (fun _ => 0) r y = 0 := by unfold dekDB; rw [hsh, hs]; ring
    have hdc : dekDCt a₀ 2 (fun _ => 0) r y = 0 := by unfold dekDCt; rw [hsh, hs]; ring
    have hdd : dekDDt a₀ 2 (fun _ => 0) r y = 0 := by unfold dekDDt; rw [hsh, hs]; ring
    have heu : dekEUs 2 (fun _ => 0) r y = 1 := by unfold dekEUs; rw [hup]; ring
    have hev : dekEVs 2 (fun _ => 0) r y = 1 := by unfold dekEVs; rw [hvp]; ring
    have hcc : dekCombCt a₀ 2 (fun _ => 0) r y = 0 := by unfold dekCombCt; rw [hdc, hup]; ring
    exact ⟨hsh, hup, hvp, hda, hdb, hdc, hdd, hcc, heu, hev⟩
  have hBs_diff : HasRPowFactor2D (k + 1)
      (fun r y => dekBs a₀ N q r y - dekBs a₀ 2 (fun _ => 0) r y) := by
    have heq : (fun r y => dekBs a₀ N q r y - dekBs a₀ 2 (fun _ => 0) r y) =
        fun r y => r ^ 2 * dekDB a₀ N q r y := by
      ext r y; unfold dekBs; rw [(h0_aux r y).2.2.2.2.1]; ring
    rw [heq]; exact hDB.mul_left (by fun_prop)
  have hEUs_diff : HasRPowFactor2D (k + 1)
      (fun r y => dekEUs N q r y - dekEUs 2 (fun _ => 0) r y) := by
    have heq : (fun r y => dekEUs N q r y - dekEUs 2 (fun _ => 0) r y) =
        fun r y => r ^ 2 * dekUp N q r y := by
      ext r y; rw [(h0_aux r y).2.2.2.2.2.2.2.2.1]; unfold dekEUs; ring
    rw [heq]; exact hUp.mul_left (by fun_prop)
  have hEVs_diff : HasRPowFactor2D (k + 1)
      (fun r y => dekEVs N q r y - dekEVs 2 (fun _ => 0) r y) := by
    have heq : (fun r y => dekEVs N q r y - dekEVs 2 (fun _ => 0) r y) =
        fun r y => r ^ 4 * dekVp N q r y := by
      ext r y; rw [(h0_aux r y).2.2.2.2.2.2.2.2.2]; unfold dekEVs; ring
    rw [heq]; exact hVp.mul_left (by fun_prop)
  have hDen_diff : HasRPowFactor2D (k + 1)
      (fun r y => dekDen a₀ N q r y - dekDen a₀ 2 (fun _ => 0) r y) := by
    have heq : (fun r y => dekDen a₀ N q r y - dekDen a₀ 2 (fun _ => 0) r y) =
        fun r y => (dekEUs N q r y - dekEUs 2 (fun _ => 0) r y) * dekBs a₀ N q r y +
          dekEUs 2 (fun _ => 0) r y * (dekBs a₀ N q r y - dekBs a₀ 2 (fun _ => 0) r y) := by
      ext r y; unfold dekDen; ring
    rw [heq]
    exact (hEUs_diff.mul_right (contDiff_dekBs a₀ N q)).add
      (hBs_diff.mul_left (contDiff_dekEUs 2 (fun _ => 0)))
  have hF00_diff : HasRPowFactor2D (k + 1)
      (fun r y => dekF00 a₀ N q r y - dekF00 a₀ 2 (fun _ => 0) r y) := by
    have heq : (fun r y => dekF00 a₀ N q r y - dekF00 a₀ 2 (fun _ => 0) r y) =
        fun r y => (a₀ ^ 2 * r ^ 4) * dekDDt a₀ N q r y := by
      ext r y; unfold dekF00; rw [(h0_aux r y).2.2.2.2.2.2.1]; ring
    rw [heq]; exact hDDt.mul_left (by fun_prop)
  have hF01_diff : HasRPowFactor2D (k + 1)
      (fun r y => dekF01 a₀ N q r y - dekF01 a₀ 2 (fun _ => 0) r y) := by
    have heq : (fun r y => dekF01 a₀ N q r y - dekF01 a₀ 2 (fun _ => 0) r y) =
        fun r y => (-a₀ ^ 2 * r ^ 2) * dekDDt a₀ N q r y +
          (2 * a₀ * r ^ 2 * (2 * a₀ + r)) * dekCombCt a₀ N q r y := by
      ext r y; unfold dekF01
      rcases h0_aux r y with ⟨_, _, _, _, _, _, hdd, hcc, _, _⟩; rw [hdd, hcc]; ring
    rw [heq]; exact (hDDt.mul_left (by fun_prop)).add (hCombCt.mul_left (by fun_prop))
  have hF03_diff : HasRPowFactor2D (k + 1)
      (fun r y => dekF03 a₀ N q r y - dekF03 a₀ 2 (fun _ => 0) r y) := by
    have heq : (fun r y => dekF03 a₀ N q r y - dekF03 a₀ 2 (fun _ => 0) r y) =
        fun r y => (a₀ * r ^ 4) * dekDDt a₀ N q r y +
          (4 * a₀ ^ 2 * r ^ 3) * dekCombCt a₀ N q r y := by
      ext r y; unfold dekF03
      rcases h0_aux r y with ⟨_, _, _, _, _, _, hdd, hcc, _, _⟩; rw [hdd, hcc]; ring
    rw [heq]; exact (hDDt.mul_left (by fun_prop)).add (hCombCt.mul_left (by fun_prop))
  have hF11_diff : HasRPowFactor2D (k + 1)
      (fun r y => dekF11 a₀ N q r y - dekF11 a₀ 2 (fun _ => 0) r y) := by
    have heq : (fun r y => dekF11 a₀ N q r y - dekF11 a₀ 2 (fun _ => 0) r y) =
        fun r y =>
          a₀ ^ 2 * dekDDt a₀ N q r y -
          dekDA3 a₀ N q r y * (r * (2 * a₀ + r) ^ 2 * (dekEUs N q r y) ^ 2) +
          dekDB a₀ N q r y * ((2 * (a₀ ^ 2 * y ^ 2 + (a₀ + r) ^ 2) +
            r ^ 2 * dekDB a₀ N q r y) * dekEVs N q r y) +
          ((a₀ ^ 2 * y ^ 2 + (a₀ + r) ^ 2) ^ 2 * r ^ 2) * dekVp N q r y -
          (4 * a₀ * (2 * a₀ + r)) * dekCombCt a₀ N q r y -
          dekUp N q r y * ((2 + r ^ 2 * dekUp N q r y) *
            (-a₀ ^ 2 * (1 - y ^ 2) + r ^ 2) * (2 * a₀ + r) ^ 2) := by
      ext r y; unfold dekF11
      rcases h0_aux r y with ⟨_, hup, hvp, hda, hdb, _, hdd, hcc, _, _⟩
      rw [hup, hvp, hda, hdb, hdd, hcc]; ring
    rw [heq]
    have heus := contDiff_dekEUs N q
    have hevs := contDiff_dekEVs N q
    have hdb_cd := contDiff_dekDB a₀ N q
    have hup_cd := contDiff_dekUp N q
    exact (((((hDDt.mul_left (by fun_prop)).sub
      (hDA3.mul_right (by fun_prop))).add
      (hDB.mul_right (by fun_prop))).add
      (hVp.mul_left (by fun_prop))).sub
      (hCombCt.mul_left (by fun_prop))).sub
      (hUp.mul_right (by fun_prop))
  have hF13_diff : HasRPowFactor2D (k + 1)
      (fun r y => dekF13 a₀ N q r y - dekF13 a₀ 2 (fun _ => 0) r y) := by
    have heq : (fun r y => dekF13 a₀ N q r y - dekF13 a₀ 2 (fun _ => 0) r y) =
        fun r y =>
          (-a₀ * r ^ 2) * dekDDt a₀ N q r y -
          (2 * a₀ * r ^ 2 * (2 * a₀ + r) * (dekEUs N q r y) ^ 2) * dekDA3 a₀ N q r y -
          dekUp N q r y * (2 * a₀ * (2 + r ^ 2 * dekUp N q r y) * r * (2 * a₀ + r) *
            (-a₀ ^ 2 * (1 - y ^ 2) + r ^ 2)) +
          (2 * r * (-2 * a₀ ^ 2 + 2 * a₀ * r + r ^ 2)) * dekCombCt a₀ N q r y := by
      ext r y; unfold dekF13
      rcases h0_aux r y with ⟨_, hup, _, hda, _, _, hdd, hcc, _, _⟩
      rw [hup, hda, hdd, hcc]; ring
    rw [heq]
    have heus := contDiff_dekEUs N q
    have hup_cd := contDiff_dekUp N q
    exact (((hDDt.mul_left (by fun_prop)).sub
      (hDA3.mul_left (by fun_prop))).sub
      (hUp.mul_right (by fun_prop))).add
      (hCombCt.mul_left (by fun_prop))
  have hF33_diff : HasRPowFactor2D (k + 1)
      (fun r y => dekF33 a₀ N q r y - dekF33 a₀ 2 (fun _ => 0) r y) := by
    have heq : (fun r y => dekF33 a₀ N q r y - dekF33 a₀ 2 (fun _ => 0) r y) =
        fun r y =>
          r ^ 4 * dekDDt a₀ N q r y -
          (4 * a₀ ^ 2 * r ^ 3 * (dekEUs N q r y) ^ 2) * dekDA3 a₀ N q r y -
          dekUp N q r y * (4 * a₀ ^ 2 * r ^ 2 * (2 + r ^ 2 * dekUp N q r y) *
            (-a₀ ^ 2 * (1 - y ^ 2) + r ^ 2)) +
          (8 * a₀ * r ^ 3) * dekCombCt a₀ N q r y := by
      ext r y; unfold dekF33
      rcases h0_aux r y with ⟨_, hup, _, hda, _, _, hdd, hcc, _, _⟩
      rw [hup, hda, hdd, hcc]; ring
    rw [heq]
    have heus := contDiff_dekEUs N q
    have hup_cd := contDiff_dekUp N q
    exact (((hDDt.mul_left (by fun_prop)).sub
      (hDA3.mul_left (by fun_prop))).sub
      (hUp.mul_right (by fun_prop))).add
      (hCombCt.mul_left (by fun_prop))
  have hBEV_diff : HasRPowFactor2D (k + 1) (fun r y =>
      dekBs a₀ N q r y * dekEVs N q r y -
        dekBs a₀ 2 (fun _ => 0) r y * dekEVs 2 (fun _ => 0) r y) := by
    have heq : (fun r y =>
        dekBs a₀ N q r y * dekEVs N q r y -
          dekBs a₀ 2 (fun _ => 0) r y * dekEVs 2 (fun _ => 0) r y) =
        fun r y =>
          (dekBs a₀ N q r y - dekBs a₀ 2 (fun _ => 0) r y) * dekEVs N q r y +
          dekBs a₀ 2 (fun _ => 0) r y * (dekEVs N q r y - dekEVs 2 (fun _ => 0) r y) := by
      ext r y; ring
    rw [heq]
    exact (hBs_diff.mul_right (contDiff_dekEVs N q)).add
      (hEVs_diff.mul_left (contDiff_dekBs a₀ 2 (fun _ => 0)))
  have hB2EV_diff : HasRPowFactor2D (k + 1) (fun r y =>
      (dekBs a₀ N q r y) ^ 2 * dekEVs N q r y -
        (dekBs a₀ 2 (fun _ => 0) r y) ^ 2 * dekEVs 2 (fun _ => 0) r y) := by
    have heq : (fun r y =>
        (dekBs a₀ N q r y) ^ 2 * dekEVs N q r y -
          (dekBs a₀ 2 (fun _ => 0) r y) ^ 2 * dekEVs 2 (fun _ => 0) r y) =
        fun r y =>
          (dekBs a₀ N q r y - dekBs a₀ 2 (fun _ => 0) r y) *
            ((dekBs a₀ N q r y + dekBs a₀ 2 (fun _ => 0) r y) * dekEVs N q r y) +
          (dekBs a₀ 2 (fun _ => 0) r y) ^ 2 *
            (dekEVs N q r y - dekEVs 2 (fun _ => 0) r y) := by
      ext r y; ring
    rw [heq]
    have hbs1 := contDiff_dekBs a₀ N q
    have hbs0 := contDiff_dekBs a₀ 2 (fun _ => 0)
    have hevs1 := contDiff_dekEVs N q
    exact (hBs_diff.mul_right (by fun_prop)).add (hEVs_diff.mul_left (by fun_prop))
  have hQ03_diff : HasRPowFactor2D (k + 1) (fun r y =>
      hadamardQuotY2 (dekF03 a₀ N q) r y - hadamardQuotY2 (dekF03 a₀ 2 (fun _ => 0)) r y) := by
    have heq : (fun r y =>
        hadamardQuotY2 (dekF03 a₀ N q) r y - hadamardQuotY2 (dekF03 a₀ 2 (fun _ => 0)) r y) =
        hadamardQuotY2 (fun r y => dekF03 a₀ N q r y - dekF03 a₀ 2 (fun _ => 0) r y) := by
      ext r y
      exact (hadamardQuotY2_sub (contDiff_dekF03_2d a₀ N q)
        (contDiff_dekF03_2d a₀ 2 (fun _ => 0)) r y).symm
    rw [heq]; exact hF03_diff.of_hadamardQuotY2
  have hQ13_diff : HasRPowFactor2D (k + 1) (fun r y =>
      hadamardQuotY2 (dekF13 a₀ N q) r y - hadamardQuotY2 (dekF13 a₀ 2 (fun _ => 0)) r y) := by
    have heq : (fun r y =>
        hadamardQuotY2 (dekF13 a₀ N q) r y - hadamardQuotY2 (dekF13 a₀ 2 (fun _ => 0)) r y) =
        hadamardQuotY2 (fun r y => dekF13 a₀ N q r y - dekF13 a₀ 2 (fun _ => 0) r y) := by
      ext r y
      exact (hadamardQuotY2_sub (contDiff_dekF13_2d a₀ N q)
        (contDiff_dekF13_2d a₀ 2 (fun _ => 0)) r y).symm
    rw [heq]; exact hF13_diff.of_hadamardQuotY2
  have hQ33_diff : HasRPowFactor2D (k + 1) (fun r y =>
      hadamardQuotY2 (dekF33 a₀ N q) r y - hadamardQuotY2 (dekF33 a₀ 2 (fun _ => 0)) r y) := by
    have heq : (fun r y =>
        hadamardQuotY2 (dekF33 a₀ N q) r y - hadamardQuotY2 (dekF33 a₀ 2 (fun _ => 0)) r y) =
        hadamardQuotY2 (fun r y => dekF33 a₀ N q r y - dekF33 a₀ 2 (fun _ => 0) r y) := by
      ext r y
      exact (hadamardQuotY2_sub (contDiff_dekF33_2d a₀ N q)
        (contDiff_dekF33_2d a₀ 2 (fun _ => 0)) r y).symm
    rw [heq]; exact hF33_diff.of_hadamardQuotY2
  have hCone_diff : HasRPowFactor2D (k + 1) (fun r y =>
      hadamardQuotY2 (dekConeDelta a₀ N q) r y -
        hadamardQuotY2 (dekConeDelta a₀ 2 (fun _ => 0)) r y) := by
    have heq : (fun r y =>
        hadamardQuotY2 (dekConeDelta a₀ N q) r y -
          hadamardQuotY2 (dekConeDelta a₀ 2 (fun _ => 0)) r y) =
        hadamardQuotY2 (fun r y =>
          ((dekBs a₀ N q r y) ^ 2 * dekEVs N q r y -
            (dekBs a₀ 2 (fun _ => 0) r y) ^ 2 * dekEVs 2 (fun _ => 0) r y) -
          (hadamardQuotY2 (dekF33 a₀ N q) r y -
            hadamardQuotY2 (dekF33 a₀ 2 (fun _ => 0)) r y)) := by
      ext r y
      rw [← hadamardQuotY2_sub (contDiff_dekConeDelta_2d a₀ N q)
        (contDiff_dekConeDelta_2d a₀ 2 (fun _ => 0)) r y]
      have hsub_eq : (fun s u => dekConeDelta a₀ N q s u - dekConeDelta a₀ 2 (fun _ => 0) s u) =
          fun s u =>
            ((dekBs a₀ N q s u) ^ 2 * dekEVs N q s u -
              (dekBs a₀ 2 (fun _ => 0) s u) ^ 2 * dekEVs 2 (fun _ => 0) s u) -
            (hadamardQuotY2 (dekF33 a₀ N q) s u -
              hadamardQuotY2 (dekF33 a₀ 2 (fun _ => 0)) s u) := by
        ext s u; unfold dekConeDelta; ring
      rw [hsub_eq]
    rw [heq]
    exact (hB2EV_diff.sub hQ33_diff).of_hadamardQuotY2
  exact ⟨hEUs_diff, hDen_diff, hF00_diff, hF01_diff, hF11_diff, hF03_diff, hF13_diff,
    hF33_diff, hBEV_diff, hB2EV_diff, hQ03_diff, hQ13_diff, hQ33_diff, hCone_diff⟩

private def HasCoord1PowFactorOn (m : ℕ) (Ω : Set Vec4) (F : Vec4 → ℝ) : Prop :=
  ∃ Rem : Vec4 → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) Rem Ω ∧ ∀ w ∈ Ω, F w = (w 1) ^ m * Rem w

private lemma HasCoord1PowFactorOn.add {m : ℕ} {Ω : Set Vec4} {F₁ F₂ : Vec4 → ℝ}
    (h₁ : HasCoord1PowFactorOn m Ω F₁) (h₂ : HasCoord1PowFactorOn m Ω F₂) :
    HasCoord1PowFactorOn m Ω (fun w => F₁ w + F₂ w) := by
  rcases h₁ with ⟨R₁, hR₁, hF₁⟩; rcases h₂ with ⟨R₂, hR₂, hF₂⟩
  exact ⟨fun w => R₁ w + R₂ w, hR₁.add hR₂, fun w hw => by
    dsimp only; rw [hF₁ w hw, hF₂ w hw]; ring⟩

private lemma HasCoord1PowFactorOn.mul_left {m : ℕ} {Ω : Set Vec4} {h F : Vec4 → ℝ}
    (hh : ContDiffOn ℝ (⊤ : ℕ∞) h Ω) (hF : HasCoord1PowFactorOn m Ω F) :
    HasCoord1PowFactorOn m Ω (fun w => h w * F w) := by
  rcases hF with ⟨R, hR, hF⟩
  exact ⟨fun w => h w * R w, hh.mul hR, fun w hw => by
    dsimp only; rw [hF w hw]; ring⟩

private lemma HasCoord1PowFactorOn.of_quot2D {m : ℕ} {Ω : Set Vec4}
    (yFn : Vec4 → ℝ) (hy_cd : ContDiff ℝ (⊤ : ℕ∞) yFn)
    {A A₀ D D₀ : ℝ → ℝ → ℝ}
    (hA : HasRPowFactor2D m (fun r y => A r y - A₀ r y))
    (hD : HasRPowFactor2D m (fun r y => D r y - D₀ r y))
    (hA₀_cd : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => A₀ p.1 p.2))
    (hD_cd : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => D p.1 p.2))
    (hD₀_cd : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => D₀ p.1 p.2))
    (hD_ne : ∀ w ∈ Ω, D (w 1) (yFn w) ≠ 0 ∧ D₀ (w 1) (yFn w) ≠ 0) :
    HasCoord1PowFactorOn m Ω (fun w =>
      A (w 1) (yFn w) / D (w 1) (yFn w) - A₀ (w 1) (yFn w) / D₀ (w 1) (yFn w)) := by
  rcases hA with ⟨gA, hgA_cd, hgA⟩
  rcases hD with ⟨gD, hgD_cd, hgD⟩
  have hpair : ContDiff ℝ (⊤ : ℕ∞) (fun w : Vec4 => (w 1, yFn w)) :=
    (contDiff_coord4 1).prodMk hy_cd
  refine ⟨fun w =>
    (gA (w 1) (yFn w) * D₀ (w 1) (yFn w) - A₀ (w 1) (yFn w) * gD (w 1) (yFn w)) /
      (D (w 1) (yFn w) * D₀ (w 1) (yFn w)), ?_, ?_⟩
  · have hnum : ContDiff ℝ (⊤ : ℕ∞) (fun w : Vec4 =>
        gA (w 1) (yFn w) * D₀ (w 1) (yFn w) - A₀ (w 1) (yFn w) * gD (w 1) (yFn w)) :=
      ((hgA_cd.comp hpair).mul (hD₀_cd.comp hpair)).sub
        ((hA₀_cd.comp hpair).mul (hgD_cd.comp hpair))
    have hden : ContDiff ℝ (⊤ : ℕ∞) (fun w : Vec4 =>
        D (w 1) (yFn w) * D₀ (w 1) (yFn w)) :=
      (hD_cd.comp hpair).mul (hD₀_cd.comp hpair)
    exact hnum.contDiffOn.div hden.contDiffOn fun w hw =>
      mul_ne_zero (hD_ne w hw).1 (hD_ne w hw).2
  · intro w hw
    rcases hD_ne w hw with ⟨hd1, hd0⟩
    have hsubA : A (w 1) (yFn w) = A₀ (w 1) (yFn w) + (w 1) ^ m * gA (w 1) (yFn w) := by
      linarith [hgA (w 1) (yFn w)]
    have hsubD : D (w 1) (yFn w) = D₀ (w 1) (yFn w) + (w 1) ^ m * gD (w 1) (yFn w) := by
      linarith [hgD (w 1) (yFn w)]
    apply sub_eq_zero.mp
    field_simp [hd1, hd0]
    rw [hsubA, hsubD]
    ring

private lemma iteratedFDeriv_eq_of_hasCoord1PowFactorOn (k : ℕ) {Ω : Set Vec4} (hΩ : IsOpen Ω)
    {F₁ F₂ : Vec4 → ℝ} (hF₁ : ContDiffOn ℝ (⊤ : ℕ∞) F₁ Ω) (hF₂ : ContDiffOn ℝ (⊤ : ℕ∞) F₂ Ω)
    (hdiff : HasCoord1PowFactorOn (k + 1) Ω (fun w => F₁ w - F₂ w))
    {z : Vec4} (hz_mem : z ∈ Ω) (hz1 : z 1 = 0) {j : ℕ} (hj : j ≤ k) :
    iteratedFDeriv ℝ j F₁ z = iteratedFDeriv ℝ j F₂ z := by
  rcases hdiff with ⟨Rem, hRem_cd, hRem_eq⟩
  have hz0 : iteratedFDeriv ℝ j (F₁ - F₂) z = 0 :=
    iteratedFDeriv_pow_coord1_mul_eq_zero k hΩ hRem_cd hRem_eq hz_mem hz1 hj
  have h1 : ContDiffAt ℝ (j : ℕ∞) F₁ z :=
    ((hF₁.contDiffAt (hΩ.mem_nhds hz_mem)).of_le (by simp))
  have h2 : ContDiffAt ℝ (j : ℕ∞) F₂ z :=
    ((hF₂.contDiffAt (hΩ.mem_nhds hz_mem)).of_le (by simp))
  rw [iteratedFDeriv_sub_apply h1 h2] at hz0
  exact sub_eq_zero.mp hz0

/-- **Arbitrary-`C^k` `iteratedFDeriv` Horizon-Jet Indistinguishability Across All of `S²`**:
Whenever the first multipoles `q_2 = q_3 = ⋯ = q_{k+2} = 0` vanish, on **both** the North
(`isNorth = true`) and South (`isNorth = false`) stereographic `S²` polar charts and at **every**
horizon point `z : Vec4` with `z 1 = 0` (including the North pole `(v, 0, 0, 0)` and South pole
`(v, 0, 0, 0)`), every `j`-th 4D Fréchet derivative (`0 ≤ j ≤ k`) of every metric component
`(μ, ν) ∈ Fin 4 × Fin 4` of `distortedExtremalKerrPolarMetric4 isNorth a₀ N q` agrees identically
with undistorted extremal Kerr `extremalKerrPolarMetric4 isNorth a₀`. -/
theorem distortedExtremalKerrPolarMetric4_iteratedFDeriv_eq_kerr
    (k : ℕ) (isNorth : Bool) {a₀ : ℝ} (ha₀ : 0 < a₀) (N : ℕ) {q : ℕ → ℝ}
    (hq : ∀ m ∈ Finset.Icc 2 (k + 2), q m = 0)
    {z : Vec4} (hz : z 1 = 0) {j : ℕ} (hj : j ≤ k) (μ ν : Fin 4) :
    iteratedFDeriv ℝ j (fun w => distortedExtremalKerrPolarMetric4 isNorth a₀ N q w μ ν) z =
      iteratedFDeriv ℝ j (fun w => extremalKerrPolarMetric4 isNorth a₀ w μ ν) z := by
  let Ω : Set Vec4 :=
    distortedExtremalKerrPolarDomain4 isNorth a₀ N q ∩ extremalKerrPolarDomain4 isNorth a₀
  have hΩ_open : IsOpen Ω :=
    (isOpen_distortedExtremalKerrPolarDomain4 isNorth a₀ N q).inter
      (isOpen_distortedExtremalKerrPolarDomain4 isNorth a₀ 2 (fun _ => 0))
  have hz_Ω : z ∈ Ω :=
    ⟨polarHorizon_subset_distortedExtremalKerrPolarDomain4 isNorth ha₀ N q hz,
     polarHorizon_subset_distortedExtremalKerrPolarDomain4 isNorth ha₀ 2 (fun _ => 0) hz⟩
  let yFn : Vec4 → ℝ := fun w => stereoY isNorth (w 2) (w 3)
  have hy_cd : ContDiff ℝ (⊤ : ℕ∞) yFn :=
    (contDiff_stereoY isNorth).comp ((contDiff_coord4 2).prodMk (contDiff_coord4 3))
  have hpair_cd : ContDiff ℝ (⊤ : ℕ∞) (fun w : Vec4 => (w 1, yFn w)) :=
    (contDiff_coord4 1).prodMk hy_cd
  have hDen_ne : ∀ w ∈ Ω,
      dekDen a₀ N q (w 1) (yFn w) ≠ 0 ∧ dekDen a₀ 2 (fun _ => 0) (w 1) (yFn w) ≠ 0 := by
    intro w ⟨hw1, hw0⟩
    exact ⟨ne_of_gt (mul_pos (dekEUs_pos N q _ _) hw1),
           ne_of_gt (mul_pos (dekEUs_pos 2 (fun _ => 0) _ _) hw0)⟩
  rcases hasRPowFactor2D_dek_diffs k a₀ N hq with
    ⟨_, hDen_d, hF00_d, hF01_d, hF11_d, _, _, _, _, _, hQ03_d, hQ13_d, hQ33_d, hCone_d⟩
  let Dq := distortedExtremalKerrPolarData4 a₀ N q
  let D0 := distortedExtremalKerrPolarData4 a₀ 2 (fun _ => 0)
  have hDen_q : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => dekDen a₀ N q p.1 p.2) :=
    contDiff_dekDen a₀ N q
  have hDen_0 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => dekDen a₀ 2 (fun _ => 0) p.1 p.2) :=
    contDiff_dekDen a₀ 2 (fun _ => 0)
  have h_F00 : HasCoord1PowFactorOn (k + 1) Ω
      (fun w => Dq.F00 (w 1) (yFn w) - D0.F00 (w 1) (yFn w)) :=
    HasCoord1PowFactorOn.of_quot2D yFn hy_cd hF00_d hDen_d
      (contDiff_dekF00 a₀ 2 (fun _ => 0)) hDen_q hDen_0 hDen_ne
  have h_F01 : HasCoord1PowFactorOn (k + 1) Ω
      (fun w => Dq.F01 (w 1) (yFn w) - D0.F01 (w 1) (yFn w)) :=
    HasCoord1PowFactorOn.of_quot2D yFn hy_cd hF01_d hDen_d
      (contDiff_dekF01 a₀ 2 (fun _ => 0)) hDen_q hDen_0 hDen_ne
  have h_F11 : HasCoord1PowFactorOn (k + 1) Ω
      (fun w => Dq.F11 (w 1) (yFn w) - D0.F11 (w 1) (yFn w)) :=
    HasCoord1PowFactorOn.of_quot2D yFn hy_cd hF11_d hDen_d
      (contDiff_dekF11 a₀ 2 (fun _ => 0)) hDen_q hDen_0 hDen_ne
  have h_H03 : HasCoord1PowFactorOn (k + 1) Ω
      (fun w => Dq.H03 (w 1) (yFn w) - D0.H03 (w 1) (yFn w)) :=
    HasCoord1PowFactorOn.of_quot2D yFn hy_cd hQ03_d hDen_d
      (contDiff_hadamardQuotY2 (contDiff_dekF03_2d a₀ 2 (fun _ => 0))) hDen_q hDen_0 hDen_ne
  have h_H13 : HasCoord1PowFactorOn (k + 1) Ω
      (fun w => Dq.H13 (w 1) (yFn w) - D0.H13 (w 1) (yFn w)) :=
    HasCoord1PowFactorOn.of_quot2D yFn hy_cd hQ13_d hDen_d
      (contDiff_hadamardQuotY2 (contDiff_dekF13_2d a₀ 2 (fun _ => 0))) hDen_q hDen_0 hDen_ne
  have h_H33 : HasCoord1PowFactorOn (k + 1) Ω
      (fun w => Dq.H33 (w 1) (yFn w) - D0.H33 (w 1) (yFn w)) :=
    HasCoord1PowFactorOn.of_quot2D yFn hy_cd hQ33_d hDen_d
      (contDiff_hadamardQuotY2 (contDiff_dekF33_2d a₀ 2 (fun _ => 0))) hDen_q hDen_0 hDen_ne
  have hQp_d : HasRPowFactor2D (k + 1) (fun r y =>
      (1 + y) * hadamardQuotY2 (dekConeDelta a₀ N q) r y -
        (1 + y) * hadamardQuotY2 (dekConeDelta a₀ 2 (fun _ => 0)) r y) := by
    have heq : (fun r y =>
        (1 + y) * hadamardQuotY2 (dekConeDelta a₀ N q) r y -
          (1 + y) * hadamardQuotY2 (dekConeDelta a₀ 2 (fun _ => 0)) r y) =
        fun r y => (1 + y) * (hadamardQuotY2 (dekConeDelta a₀ N q) r y -
          hadamardQuotY2 (dekConeDelta a₀ 2 (fun _ => 0)) r y) := by ext r y; ring
    rw [heq]; exact hCone_d.mul_left (by fun_prop)
  have hQn_d : HasRPowFactor2D (k + 1) (fun r y =>
      (1 - y) * hadamardQuotY2 (dekConeDelta a₀ N q) r y -
        (1 - y) * hadamardQuotY2 (dekConeDelta a₀ 2 (fun _ => 0)) r y) := by
    have heq : (fun r y =>
        (1 - y) * hadamardQuotY2 (dekConeDelta a₀ N q) r y -
          (1 - y) * hadamardQuotY2 (dekConeDelta a₀ 2 (fun _ => 0)) r y) =
        fun r y => (1 - y) * (hadamardQuotY2 (dekConeDelta a₀ N q) r y -
          hadamardQuotY2 (dekConeDelta a₀ 2 (fun _ => 0)) r y) := by ext r y; ring
    rw [heq]; exact hCone_d.mul_left (by fun_prop)
  have h_Q : HasCoord1PowFactorOn (k + 1) Ω
      (fun w => (if isNorth then Dq.Qpos (w 1) (yFn w) else Dq.Qneg (w 1) (yFn w)) -
        (if isNorth then D0.Qpos (w 1) (yFn w) else D0.Qneg (w 1) (yFn w))) := by
    have hcone0_cd : ContDiff ℝ (⊤ : ℕ∞)
        (fun p : ℝ × ℝ => hadamardQuotY2 (dekConeDelta a₀ 2 (fun _ => 0)) p.1 p.2) :=
      contDiff_hadamardQuotY2 (contDiff_dekConeDelta_2d a₀ 2 (fun _ => 0))
    cases isNorth
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact HasCoord1PowFactorOn.of_quot2D yFn hy_cd hQn_d hDen_d
        ((contDiff_const.sub contDiff_snd).mul hcone0_cd) hDen_q hDen_0 hDen_ne
    · simp only [↓reduceIte]
      exact HasCoord1PowFactorOn.of_quot2D yFn hy_cd hQp_d hDen_d
        ((contDiff_const.add contDiff_snd).mul hcone0_cd) hDen_q hDen_0 hDen_ne
  -- Smoothness of every polar metric component on Ω:
  have hcd_metric : ∀ (N' : ℕ) (q' : ℕ → ℝ),
      (∀ w ∈ Ω, dekDen a₀ N' q' (w 1) (yFn w) ≠ 0) →
      ∀ a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞)
        (fun w => distortedExtremalKerrPolarMetric4 isNorth a₀ N' q' w a b) Ω := by
    intro N' q' hden' a b
    have hdiv : ∀ (A : ℝ → ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => A p.1 p.2) →
        ContDiffOn ℝ (⊤ : ℕ∞)
          (fun w : Vec4 => A (w 1) (stereoY isNorth (w 2) (w 3)) /
            dekDen a₀ N' q' (w 1) (stereoY isNorth (w 2) (w 3))) Ω :=
      fun A hA => (hA.comp hpair_cd).contDiffOn.div
        ((contDiff_dekDen a₀ N' q').comp hpair_cd).contDiffOn hden'
    have hcF00 := hdiv _ (contDiff_dekF00 a₀ N' q')
    have hcF01 := hdiv _ (contDiff_dekF01 a₀ N' q')
    have hcF11 := hdiv _ (contDiff_dekF11 a₀ N' q')
    have hcH03 := hdiv _ (contDiff_hadamardQuotY2 (contDiff_dekF03_2d a₀ N' q'))
    have hcH13 := hdiv _ (contDiff_hadamardQuotY2 (contDiff_dekF13_2d a₀ N' q'))
    have hcH33 := hdiv _ (contDiff_hadamardQuotY2 (contDiff_dekF33_2d a₀ N' q'))
    have hcone'_cd : ContDiff ℝ (⊤ : ℕ∞)
        (fun p : ℝ × ℝ => hadamardQuotY2 (dekConeDelta a₀ N' q') p.1 p.2) :=
      contDiff_hadamardQuotY2 (contDiff_dekConeDelta_2d a₀ N' q')
    have hcQ : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun w => if isNorth then
          (distortedExtremalKerrPolarData4 a₀ N' q').Qpos (w 1) (stereoY isNorth (w 2) (w 3))
        else
          (distortedExtremalKerrPolarData4 a₀ N' q').Qneg (w 1) (stereoY isNorth (w 2) (w 3))) Ω := by
      cases isNorth
      · simp only [Bool.false_eq_true, ↓reduceIte, distortedExtremalKerrPolarData4]
        exact hdiv (fun r y => (1 - y) * hadamardQuotY2 (dekConeDelta a₀ N' q') r y)
          (((contDiff_const : ContDiff ℝ (⊤ : ℕ∞) fun _ : ℝ × ℝ => (1 : ℝ)).sub
            contDiff_snd).mul hcone'_cd)
      · simp only [↓reduceIte, distortedExtremalKerrPolarData4]
        exact hdiv (fun r y => (1 + y) * hadamardQuotY2 (dekConeDelta a₀ N' q') r y)
          (((contDiff_const : ContDiff ℝ (⊤ : ℕ∞) fun _ : ℝ × ℝ => (1 : ℝ)).add
            contDiff_snd).mul hcone'_cd)
    have hX : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : Vec4 => w 2) Ω := (contDiff_coord4 2).contDiffOn
    have hY : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : Vec4 => w 3) Ω := (contDiff_coord4 3).contDiffOn
    have hp : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : Vec4 => 1 + ((w 2) ^ 2 + (w 3) ^ 2)) Ω :=
      contDiffOn_const.add ((hX.pow 2).add (hY.pow 2))
    have hp_ne : ∀ w ∈ Ω, 1 + ((w 2) ^ 2 + (w 3) ^ 2) ≠ 0 :=
      fun w _ => one_add_sq_add_sq_ne_zero (w 2) (w 3)
    have hp2_ne : ∀ w ∈ Ω, (1 + ((w 2) ^ 2 + (w 3) ^ 2)) ^ 2 ≠ 0 :=
      fun w hw => pow_ne_zero 2 (hp_ne w hw)
    have hp3_ne : ∀ w ∈ Ω, (1 + ((w 2) ^ 2 + (w 3) ^ 2)) ^ 3 ≠ 0 :=
      fun w hw => pow_ne_zero 3 (hp_ne w hw)
    have hp4_ne : ∀ w ∈ Ω, (1 + ((w 2) ^ 2 + (w 3) ^ 2)) ^ 4 ≠ 0 :=
      fun w hw => pow_ne_zero 4 (hp_ne w hw)
    have hc0 : ContDiffOn ℝ (⊤ : ℕ∞) (fun _ : Vec4 => (0 : ℝ)) Ω := contDiffOn_const
    fin_cases a <;> fin_cases b <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        distortedExtremalKerrPolarMetric4, stereoSym2OfPolarData4,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    · exact hcF00
    · exact hcF01
    · refine ContDiffOn.div ?_ (hp.pow 2) hp2_ne
      exact (((contDiffOn_const.mul hX).mul hc0).sub ((contDiffOn_const.mul hY).mul hcH03))
    · refine ContDiffOn.div ?_ (hp.pow 2) hp2_ne
      exact (((contDiffOn_const.mul hY).mul hc0).add ((contDiffOn_const.mul hX).mul hcH03))
    · exact hcF01
    · exact hcF11
    · refine ContDiffOn.div ?_ (hp.pow 2) hp2_ne
      exact (contDiffOn_const.mul hY).mul hcH13
    · refine ContDiffOn.div ?_ (hp.pow 2) hp2_ne
      exact (contDiffOn_const.mul hX).mul hcH13
    · refine ContDiffOn.div ?_ (hp.pow 2) hp2_ne
      exact (((contDiffOn_const.mul hX).mul hc0).sub ((contDiffOn_const.mul hY).mul hcH03))
    · refine ContDiffOn.div ?_ (hp.pow 2) hp2_ne
      exact (contDiffOn_const.mul hY).mul hcH13
    · refine ContDiffOn.add ?_ ?_
      · refine ContDiffOn.mul (ContDiffOn.div contDiffOn_const (hp.pow 2) hp2_ne) ?_
        refine ContDiffOn.add hcH33 ?_
        exact ContDiffOn.mul (ContDiffOn.div (contDiffOn_const.mul (hX.pow 2)) hp hp_ne) hcQ
      · exact ContDiffOn.mul
          (ContDiffOn.div (((contDiffOn_const.mul hX).mul hY)) (hp.pow 4) hp4_ne) hc0
    · refine ContDiffOn.sub ?_ ?_
      · exact ContDiffOn.mul
          (ContDiffOn.div (((contDiffOn_const.mul hX).mul hY)) (hp.pow 3) hp3_ne) hcQ
      · exact ContDiffOn.mul
          (ContDiffOn.div (contDiffOn_const.mul ((hX.pow 2).sub (hY.pow 2))) (hp.pow 4) hp4_ne) hc0
    · refine ContDiffOn.div ?_ (hp.pow 2) hp2_ne
      exact (((contDiffOn_const.mul hY).mul hc0).add ((contDiffOn_const.mul hX).mul hcH03))
    · refine ContDiffOn.div ?_ (hp.pow 2) hp2_ne
      exact (contDiffOn_const.mul hX).mul hcH13
    · refine ContDiffOn.sub ?_ ?_
      · exact ContDiffOn.mul
          (ContDiffOn.div (((contDiffOn_const.mul hX).mul hY)) (hp.pow 3) hp3_ne) hcQ
      · exact ContDiffOn.mul
          (ContDiffOn.div (contDiffOn_const.mul ((hX.pow 2).sub (hY.pow 2))) (hp.pow 4) hp4_ne) hc0
    · refine ContDiffOn.sub ?_ ?_
      · refine ContDiffOn.mul (ContDiffOn.div contDiffOn_const (hp.pow 2) hp2_ne) ?_
        refine ContDiffOn.add hcH33 ?_
        exact ContDiffOn.mul (ContDiffOn.div (contDiffOn_const.mul (hY.pow 2)) hp hp_ne) hcQ
      · exact ContDiffOn.mul
          (ContDiffOn.div (((contDiffOn_const.mul hX).mul hY)) (hp.pow 4) hp4_ne) hc0
  refine iteratedFDeriv_eq_of_hasCoord1PowFactorOn k hΩ_open
    (hcd_metric N q (fun w hw => (hDen_ne w hw).1) μ ν)
    (hcd_metric 2 (fun _ => 0) (fun w hw => (hDen_ne w hw).2) μ ν) ?_ hz_Ω hz hj
  have hX : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : Vec4 => w 2) Ω := (contDiff_coord4 2).contDiffOn
  have hY : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : Vec4 => w 3) Ω := (contDiff_coord4 3).contDiffOn
  have hp : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : Vec4 => 1 + ((w 2) ^ 2 + (w 3) ^ 2)) Ω :=
    contDiffOn_const.add ((hX.pow 2).add (hY.pow 2))
  have hp_ne : ∀ w ∈ Ω, 1 + ((w 2) ^ 2 + (w 3) ^ 2) ≠ 0 :=
    fun w _ => one_add_sq_add_sq_ne_zero (w 2) (w 3)
  have hp2_ne : ∀ w ∈ Ω, (1 + ((w 2) ^ 2 + (w 3) ^ 2)) ^ 2 ≠ 0 :=
    fun w hw => pow_ne_zero 2 (hp_ne w hw)
  have hp3_ne : ∀ w ∈ Ω, (1 + ((w 2) ^ 2 + (w 3) ^ 2)) ^ 3 ≠ 0 :=
    fun w hw => pow_ne_zero 3 (hp_ne w hw)
  have h_g02 : HasCoord1PowFactorOn (k + 1) Ω (fun w =>
      distortedExtremalKerrPolarMetric4 isNorth a₀ N q w 0 2 -
        extremalKerrPolarMetric4 isNorth a₀ w 0 2) := by
    have heq : (fun w =>
        distortedExtremalKerrPolarMetric4 isNorth a₀ N q w 0 2 -
          extremalKerrPolarMetric4 isNorth a₀ w 0 2) =
        fun w => (-4 * w 3 / (1 + ((w 2) ^ 2 + (w 3) ^ 2)) ^ 2) *
          (Dq.H03 (w 1) (yFn w) - D0.H03 (w 1) (yFn w)) := by
      ext w
      change stereoSym2OfPolarData4 isNorth Dq w 0 2 -
        stereoSym2OfPolarData4 isNorth D0 w 0 2 = _
      have h0q : Dq.F02 (w 1) (yFn w) = 0 := rfl
      have h00 : D0.F02 (w 1) (yFn w) = 0 := rfl
      simp only [stereoSym2OfPolarData4, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      change (-4 * poleSign isNorth * w 2 * Dq.F02 (w 1) (yFn w) -
          4 * w 3 * Dq.H03 (w 1) (yFn w)) / (1 + ((w 2) ^ 2 + (w 3) ^ 2)) ^ 2 -
        (-4 * poleSign isNorth * w 2 * D0.F02 (w 1) (yFn w) -
          4 * w 3 * D0.H03 (w 1) (yFn w)) / (1 + ((w 2) ^ 2 + (w 3) ^ 2)) ^ 2 = _
      rw [h0q, h00]; ring
    rw [heq]
    exact h_H03.mul_left (((contDiffOn_const.mul hY).div (hp.pow 2) hp2_ne))
  have h_g03 : HasCoord1PowFactorOn (k + 1) Ω (fun w =>
      distortedExtremalKerrPolarMetric4 isNorth a₀ N q w 0 3 -
        extremalKerrPolarMetric4 isNorth a₀ w 0 3) := by
    have heq : (fun w =>
        distortedExtremalKerrPolarMetric4 isNorth a₀ N q w 0 3 -
          extremalKerrPolarMetric4 isNorth a₀ w 0 3) =
        fun w => (4 * w 2 / (1 + ((w 2) ^ 2 + (w 3) ^ 2)) ^ 2) *
          (Dq.H03 (w 1) (yFn w) - D0.H03 (w 1) (yFn w)) := by
      ext w
      change (-4 * poleSign isNorth * w 3 * Dq.F02 (w 1) (yFn w) +
          4 * w 2 * Dq.H03 (w 1) (yFn w)) / (1 + ((w 2) ^ 2 + (w 3) ^ 2)) ^ 2 -
        (-4 * poleSign isNorth * w 3 * D0.F02 (w 1) (yFn w) +
          4 * w 2 * D0.H03 (w 1) (yFn w)) / (1 + ((w 2) ^ 2 + (w 3) ^ 2)) ^ 2 = _
      change (-4 * poleSign isNorth * w 3 * 0 + 4 * w 2 * Dq.H03 (w 1) (yFn w)) / _ -
        (-4 * poleSign isNorth * w 3 * 0 + 4 * w 2 * D0.H03 (w 1) (yFn w)) / _ = _
      ring
    rw [heq]
    exact h_H03.mul_left (((contDiffOn_const.mul hX).div (hp.pow 2) hp2_ne))
  have h_g12 : HasCoord1PowFactorOn (k + 1) Ω (fun w =>
      distortedExtremalKerrPolarMetric4 isNorth a₀ N q w 1 2 -
        extremalKerrPolarMetric4 isNorth a₀ w 1 2) := by
    have heq : (fun w =>
        distortedExtremalKerrPolarMetric4 isNorth a₀ N q w 1 2 -
          extremalKerrPolarMetric4 isNorth a₀ w 1 2) =
        fun w => (-4 * w 3 / (1 + ((w 2) ^ 2 + (w 3) ^ 2)) ^ 2) *
          (Dq.H13 (w 1) (yFn w) - D0.H13 (w 1) (yFn w)) := by
      ext w
      change -4 * w 3 * Dq.H13 (w 1) (yFn w) / (1 + ((w 2) ^ 2 + (w 3) ^ 2)) ^ 2 -
        (-4 * w 3 * D0.H13 (w 1) (yFn w) / (1 + ((w 2) ^ 2 + (w 3) ^ 2)) ^ 2) = _
      ring
    rw [heq]
    exact h_H13.mul_left (((contDiffOn_const.mul hY).div (hp.pow 2) hp2_ne))
  have h_g13 : HasCoord1PowFactorOn (k + 1) Ω (fun w =>
      distortedExtremalKerrPolarMetric4 isNorth a₀ N q w 1 3 -
        extremalKerrPolarMetric4 isNorth a₀ w 1 3) := by
    have heq : (fun w =>
        distortedExtremalKerrPolarMetric4 isNorth a₀ N q w 1 3 -
          extremalKerrPolarMetric4 isNorth a₀ w 1 3) =
        fun w => (4 * w 2 / (1 + ((w 2) ^ 2 + (w 3) ^ 2)) ^ 2) *
          (Dq.H13 (w 1) (yFn w) - D0.H13 (w 1) (yFn w)) := by
      ext w
      change 4 * w 2 * Dq.H13 (w 1) (yFn w) / (1 + ((w 2) ^ 2 + (w 3) ^ 2)) ^ 2 -
        4 * w 2 * D0.H13 (w 1) (yFn w) / (1 + ((w 2) ^ 2 + (w 3) ^ 2)) ^ 2 = _
      ring
    rw [heq]
    exact h_H13.mul_left (((contDiffOn_const.mul hX).div (hp.pow 2) hp2_ne))
  have h_g22 : HasCoord1PowFactorOn (k + 1) Ω (fun w =>
      distortedExtremalKerrPolarMetric4 isNorth a₀ N q w 2 2 -
        extremalKerrPolarMetric4 isNorth a₀ w 2 2) := by
    have heq : (fun w =>
        distortedExtremalKerrPolarMetric4 isNorth a₀ N q w 2 2 -
          extremalKerrPolarMetric4 isNorth a₀ w 2 2) =
        fun w =>
          (4 / (1 + ((w 2) ^ 2 + (w 3) ^ 2)) ^ 2) *
            (Dq.H33 (w 1) (yFn w) - D0.H33 (w 1) (yFn w)) +
          (8 * (w 2) ^ 2 / (1 + ((w 2) ^ 2 + (w 3) ^ 2)) ^ 3) *
            ((if isNorth then Dq.Qpos (w 1) (yFn w) else Dq.Qneg (w 1) (yFn w)) -
              (if isNorth then D0.Qpos (w 1) (yFn w) else D0.Qneg (w 1) (yFn w))) := by
      ext w
      change ((4 / (1 + ((w 2) ^ 2 + (w 3) ^ 2)) ^ 2) *
          (Dq.H33 (w 1) (yFn w) + (2 * (w 2) ^ 2 / (1 + ((w 2) ^ 2 + (w 3) ^ 2))) *
            (if isNorth then Dq.Qpos (w 1) (yFn w) else Dq.Qneg (w 1) (yFn w))) +
          (32 * poleSign isNorth * w 2 * w 3 / (1 + ((w 2) ^ 2 + (w 3) ^ 2)) ^ 4) * 0) -
        ((4 / (1 + ((w 2) ^ 2 + (w 3) ^ 2)) ^ 2) *
          (D0.H33 (w 1) (yFn w) + (2 * (w 2) ^ 2 / (1 + ((w 2) ^ 2 + (w 3) ^ 2))) *
            (if isNorth then D0.Qpos (w 1) (yFn w) else D0.Qneg (w 1) (yFn w))) +
          (32 * poleSign isNorth * w 2 * w 3 / (1 + ((w 2) ^ 2 + (w 3) ^ 2)) ^ 4) * 0) = _
      have hp0 := one_add_sq_add_sq_ne_zero (w 2) (w 3)
      field_simp [hp0]; ring
    rw [heq]
    exact (h_H33.mul_left (contDiffOn_const.div (hp.pow 2) hp2_ne)).add
      (h_Q.mul_left ((contDiffOn_const.mul (hX.pow 2)).div (hp.pow 3) hp3_ne))
  have h_g23 : HasCoord1PowFactorOn (k + 1) Ω (fun w =>
      distortedExtremalKerrPolarMetric4 isNorth a₀ N q w 2 3 -
        extremalKerrPolarMetric4 isNorth a₀ w 2 3) := by
    have heq : (fun w =>
        distortedExtremalKerrPolarMetric4 isNorth a₀ N q w 2 3 -
          extremalKerrPolarMetric4 isNorth a₀ w 2 3) =
        fun w => (8 * w 2 * w 3 / (1 + ((w 2) ^ 2 + (w 3) ^ 2)) ^ 3) *
          ((if isNorth then Dq.Qpos (w 1) (yFn w) else Dq.Qneg (w 1) (yFn w)) -
            (if isNorth then D0.Qpos (w 1) (yFn w) else D0.Qneg (w 1) (yFn w))) := by
      ext w
      change ((8 * w 2 * w 3 / (1 + ((w 2) ^ 2 + (w 3) ^ 2)) ^ 3) *
          (if isNorth then Dq.Qpos (w 1) (yFn w) else Dq.Qneg (w 1) (yFn w)) -
          (16 * poleSign isNorth * ((w 2) ^ 2 - (w 3) ^ 2) /
            (1 + ((w 2) ^ 2 + (w 3) ^ 2)) ^ 4) * 0) -
        ((8 * w 2 * w 3 / (1 + ((w 2) ^ 2 + (w 3) ^ 2)) ^ 3) *
          (if isNorth then D0.Qpos (w 1) (yFn w) else D0.Qneg (w 1) (yFn w)) -
          (16 * poleSign isNorth * ((w 2) ^ 2 - (w 3) ^ 2) /
            (1 + ((w 2) ^ 2 + (w 3) ^ 2)) ^ 4) * 0) = _
      ring
    rw [heq]
    exact h_Q.mul_left (((contDiffOn_const.mul hX).mul hY).div (hp.pow 3) hp3_ne)
  have h_g33 : HasCoord1PowFactorOn (k + 1) Ω (fun w =>
      distortedExtremalKerrPolarMetric4 isNorth a₀ N q w 3 3 -
        extremalKerrPolarMetric4 isNorth a₀ w 3 3) := by
    have heq : (fun w =>
        distortedExtremalKerrPolarMetric4 isNorth a₀ N q w 3 3 -
          extremalKerrPolarMetric4 isNorth a₀ w 3 3) =
        fun w =>
          (4 / (1 + ((w 2) ^ 2 + (w 3) ^ 2)) ^ 2) *
            (Dq.H33 (w 1) (yFn w) - D0.H33 (w 1) (yFn w)) +
          (8 * (w 3) ^ 2 / (1 + ((w 2) ^ 2 + (w 3) ^ 2)) ^ 3) *
            ((if isNorth then Dq.Qpos (w 1) (yFn w) else Dq.Qneg (w 1) (yFn w)) -
              (if isNorth then D0.Qpos (w 1) (yFn w) else D0.Qneg (w 1) (yFn w))) := by
      ext w
      change ((4 / (1 + ((w 2) ^ 2 + (w 3) ^ 2)) ^ 2) *
          (Dq.H33 (w 1) (yFn w) + (2 * (w 3) ^ 2 / (1 + ((w 2) ^ 2 + (w 3) ^ 2))) *
            (if isNorth then Dq.Qpos (w 1) (yFn w) else Dq.Qneg (w 1) (yFn w))) -
          (32 * poleSign isNorth * w 2 * w 3 / (1 + ((w 2) ^ 2 + (w 3) ^ 2)) ^ 4) * 0) -
        ((4 / (1 + ((w 2) ^ 2 + (w 3) ^ 2)) ^ 2) *
          (D0.H33 (w 1) (yFn w) + (2 * (w 3) ^ 2 / (1 + ((w 2) ^ 2 + (w 3) ^ 2))) *
            (if isNorth then D0.Qpos (w 1) (yFn w) else D0.Qneg (w 1) (yFn w))) -
          (32 * poleSign isNorth * w 2 * w 3 / (1 + ((w 2) ^ 2 + (w 3) ^ 2)) ^ 4) * 0) = _
      have hp0 := one_add_sq_add_sq_ne_zero (w 2) (w 3)
      field_simp [hp0]; ring
    rw [heq]
    exact (h_H33.mul_left (contDiffOn_const.div (hp.pow 2) hp2_ne)).add
      (h_Q.mul_left ((contDiffOn_const.mul (hY.pow 2)).div (hp.pow 3) hp3_ne))
  fin_cases μ <;> fin_cases ν
  · exact h_F00
  · exact h_F01
  · exact h_g02
  · exact h_g03
  · exact h_F01
  · exact h_F11
  · exact h_g12
  · exact h_g13
  · exact h_g02
  · exact h_g12
  · exact h_g22
  · exact h_g23
  · exact h_g03
  · exact h_g13
  · exact h_g23
  · exact h_g33


/-- When `q` vanishes on `Icc 2 N`, `distortedExtremalKerrPolarMetric4 b a₀ N q` coincides
identically on `ℝ⁴` with undistorted extremal Kerr `extremalKerrPolarMetric4 b a₀`. -/
lemma extremalKerrPolarMetric4_eq_of_zero_on_Icc
    (b : Bool) (a₀ : ℝ) (N : ℕ) {q : ℕ → ℝ}
    (hq : ∀ m ∈ Finset.Icc 2 N, q m = 0) :
    distortedExtremalKerrPolarMetric4 b a₀ N q = extremalKerrPolarMetric4 b a₀ ∧
    distortedExtremalKerrPolarDomain4 b a₀ N q = extremalKerrPolarDomain4 b a₀ := by
  have hpot : ∀ r y : ℝ,
      weylReducedU N q r y = 0 ∧
      weylReducedV N q r y = 0 ∧
      weylReducedPhi N q r y = 0 ∧
      weylReducedSigma N q r y = 0 := by
    intro r y
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold weylReducedU
      exact Finset.sum_eq_zero fun m hm => by simp [hq m hm]
    · unfold weylReducedV
      exact Finset.sum_eq_zero fun m hm => Finset.sum_eq_zero fun k _ => by simp [hq m hm]
    · unfold weylReducedPhi
      exact Finset.sum_eq_zero fun m hm => by simp [hq m hm]
    · unfold weylReducedSigma
      exact Finset.sum_eq_zero fun m hm => by simp [hq m hm]
  have hpot0 : ∀ r y : ℝ,
      weylReducedU 2 (fun _ => 0) r y = 0 ∧
      weylReducedV 2 (fun _ => 0) r y = 0 ∧
      weylReducedPhi 2 (fun _ => 0) r y = 0 ∧
      weylReducedSigma 2 (fun _ => 0) r y = 0 := fun r y => by
    simp [weylReducedU, weylReducedV, weylReducedPhi, weylReducedSigma]
  have h_sh : dekSh N q = dekSh 2 (fun _ => 0) := by
    ext r y; unfold dekSh; rw [(hpot r y).2.2.1, (hpot0 r y).2.2.1]
  have h_ch : dekCh N q = dekCh 2 (fun _ => 0) := by
    ext r y; unfold dekCh; rw [(hpot r y).2.2.1, (hpot0 r y).2.2.1]
  have h_up : dekUp N q = dekUp 2 (fun _ => 0) := by
    ext r y; unfold dekUp; rw [(hpot r y).1, (hpot0 r y).1]
  have h_vp : dekVp N q = dekVp 2 (fun _ => 0) := by
    ext r y; unfold dekVp; rw [(hpot r y).2.1, (hpot0 r y).2.1]
  have h_sig : weylReducedSigma N q = weylReducedSigma 2 (fun _ => 0) := by
    ext r y; rw [(hpot r y).2.2.2, (hpot0 r y).2.2.2]
  have h_da3 : dekDA3 a₀ N q = dekDA3 a₀ 2 (fun _ => 0) := by
    ext r y; unfold dekDA3; rw [h_sh, h_sig]
  have h_db : dekDB a₀ N q = dekDB a₀ 2 (fun _ => 0) := by
    ext r y; unfold dekDB; rw [h_sh, h_ch, h_sig]
  have h_dct : dekDCt a₀ N q = dekDCt a₀ 2 (fun _ => 0) := by
    ext r y; unfold dekDCt; rw [h_sh, h_ch, h_sig]
  have h_ddt : dekDDt a₀ N q = dekDDt a₀ 2 (fun _ => 0) := by
    ext r y; unfold dekDDt; rw [h_sh, h_ch, h_sig]
  have h_eus : dekEUs N q = dekEUs 2 (fun _ => 0) := by
    ext r y; unfold dekEUs; rw [h_up]
  have h_evs : dekEVs N q = dekEVs 2 (fun _ => 0) := by
    ext r y; unfold dekEVs; rw [h_vp]
  have h_bs : dekBs a₀ N q = dekBs a₀ 2 (fun _ => 0) := by
    ext r y; unfold dekBs; rw [h_db]
  have h_den : dekDen a₀ N q = dekDen a₀ 2 (fun _ => 0) := by
    ext r y; unfold dekDen; rw [h_eus, h_bs]
  have h_cct : dekCombCt a₀ N q = dekCombCt a₀ 2 (fun _ => 0) := by
    ext r y; unfold dekCombCt; rw [h_eus, h_dct, h_up]
  have h_f00 : dekF00 a₀ N q = dekF00 a₀ 2 (fun _ => 0) := by
    ext r y; unfold dekF00; rw [h_ddt]
  have h_f01 : dekF01 a₀ N q = dekF01 a₀ 2 (fun _ => 0) := by
    ext r y; unfold dekF01; rw [h_ddt, h_cct]
  have h_f03 : dekF03 a₀ N q = dekF03 a₀ 2 (fun _ => 0) := by
    ext r y; unfold dekF03; rw [h_ddt, h_cct]
  have h_f11 : dekF11 a₀ N q = dekF11 a₀ 2 (fun _ => 0) := by
    ext r y; unfold dekF11; rw [h_ddt, h_da3, h_eus, h_db, h_evs, h_vp, h_cct, h_up]
  have h_f13 : dekF13 a₀ N q = dekF13 a₀ 2 (fun _ => 0) := by
    ext r y; unfold dekF13; rw [h_ddt, h_eus, h_da3, h_up, h_cct]
  have h_f33 : dekF33 a₀ N q = dekF33 a₀ 2 (fun _ => 0) := by
    ext r y; unfold dekF33; rw [h_ddt, h_eus, h_da3, h_up, h_cct]
  have h_cone : dekConeDelta a₀ N q = dekConeDelta a₀ 2 (fun _ => 0) := by
    ext r y; unfold dekConeDelta; rw [h_bs, h_evs, h_f33]
  have hdata : distortedExtremalKerrPolarData4 a₀ N q =
      distortedExtremalKerrPolarData4 a₀ 2 (fun _ => 0) := by
    unfold distortedExtremalKerrPolarData4
    simp only [h_f00, h_f01, h_f11, h_f03, h_f13, h_f33, h_bs, h_evs, h_den, h_cone]
  refine ⟨?_, ?_⟩
  · unfold extremalKerrPolarMetric4 distortedExtremalKerrPolarMetric4
    rw [hdata]
  · unfold extremalKerrPolarDomain4 distortedExtremalKerrPolarDomain4
    rw [h_bs]

/-- Unconditionally for all multipole coefficients `q` (even when `q₂ ≠ 0`), at every horizon point
`z` (`z 1 = 0`) of both North and South stereographic charts of `S²` (including both poles),
all 15 metric components `(μ, ν) ≠ (1, 1)` of `distortedExtremalKerrPolarMetric4 b a₀ N q z`
agree identically with undistorted extremal Kerr `extremalKerrPolarMetric4 b a₀ z`. -/
theorem distortedExtremalKerrPolarMetric4_horizon_eq_kerr_off_radial
    (b : Bool) (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) {z : Vec4} (hz : z 1 = 0)
    (μ ν : Fin 4) (hμν : (μ, ν) ≠ (1, 1)) :
    distortedExtremalKerrPolarMetric4 b a₀ N q z μ ν =
      extremalKerrPolarMetric4 b a₀ z μ ν := by
  have hhq2 : ∀ {f₁ f₂ : ℝ → ℝ → ℝ}, f₁ 0 = f₂ 0 →
      hadamardQuotY2 f₁ 0 = hadamardQuotY2 f₂ 0 := by
    intro f₁ f₂ hf
    ext y; unfold hadamardQuotY2 hadamardQuotY; rw [hf]
  have h_eus : dekEUs N q 0 = dekEUs 2 (fun _ => 0) 0 := by ext y; unfold dekEUs; ring
  have h_evs : dekEVs N q 0 = dekEVs 2 (fun _ => 0) 0 := by ext y; unfold dekEVs; ring
  have h_bs : dekBs a₀ N q 0 = dekBs a₀ 2 (fun _ => 0) 0 := by ext y; unfold dekBs; ring
  have h_den : dekDen a₀ N q 0 = dekDen a₀ 2 (fun _ => 0) 0 := by
    ext y; unfold dekDen dekEUs dekBs; ring
  have h_f00 : dekF00 a₀ N q 0 = dekF00 a₀ 2 (fun _ => 0) 0 := by ext y; unfold dekF00; ring
  have h_f01 : dekF01 a₀ N q 0 = dekF01 a₀ 2 (fun _ => 0) 0 := by ext y; unfold dekF01; ring
  have h_f03 : dekF03 a₀ N q 0 = dekF03 a₀ 2 (fun _ => 0) 0 := by ext y; unfold dekF03; ring
  have h_f13 : dekF13 a₀ N q 0 = dekF13 a₀ 2 (fun _ => 0) 0 := by ext y; unfold dekF13; ring
  have h_f33 : dekF33 a₀ N q 0 = dekF33 a₀ 2 (fun _ => 0) 0 := by ext y; unfold dekF33; ring
  have h_q03 : hadamardQuotY2 (dekF03 a₀ N q) 0 =
      hadamardQuotY2 (dekF03 a₀ 2 (fun _ => 0)) 0 := hhq2 h_f03
  have h_q13 : hadamardQuotY2 (dekF13 a₀ N q) 0 =
      hadamardQuotY2 (dekF13 a₀ 2 (fun _ => 0)) 0 := hhq2 h_f13
  have h_q33 : hadamardQuotY2 (dekF33 a₀ N q) 0 =
      hadamardQuotY2 (dekF33 a₀ 2 (fun _ => 0)) 0 := hhq2 h_f33
  have h_cone : dekConeDelta a₀ N q 0 = dekConeDelta a₀ 2 (fun _ => 0) 0 := by
    ext y; unfold dekConeDelta
    rw [congr_fun h_bs y, congr_fun h_evs y, congr_fun h_q33 y]
  have h_qcone : hadamardQuotY2 (dekConeDelta a₀ N q) 0 =
      hadamardQuotY2 (dekConeDelta a₀ 2 (fun _ => 0)) 0 := hhq2 h_cone
  unfold extremalKerrPolarMetric4 distortedExtremalKerrPolarMetric4
    distortedExtremalKerrPolarData4 stereoSym2OfPolarData4
  dsimp only
  rw [hz]
  fin_cases μ <;> fin_cases ν
  · simp [congr_fun h_f00, congr_fun h_den]
  · simp [congr_fun h_f01, congr_fun h_den]
  · simp [congr_fun h_q03, congr_fun h_den]
  · simp [congr_fun h_q03, congr_fun h_den]
  · simp [congr_fun h_f01, congr_fun h_den]
  · exact False.elim (hμν rfl)
  · simp [congr_fun h_q13, congr_fun h_den]
  · simp [congr_fun h_q13, congr_fun h_den]
  · simp [congr_fun h_q03, congr_fun h_den]
  · simp [congr_fun h_q13, congr_fun h_den]
  · simp [congr_fun h_q33, congr_fun h_qcone, congr_fun h_den]
  · simp [congr_fun h_qcone, congr_fun h_den]
  · simp [congr_fun h_q03, congr_fun h_den]
  · simp [congr_fun h_q13, congr_fun h_den]
  · simp [congr_fun h_qcone, congr_fun h_den]
  · simp [congr_fun h_q33, congr_fun h_qcone, congr_fun h_den]

end TruthMines.BlackHoleUniqueness
