module

public import TruthMines.Results.VacuumTrappedSurfaces.TraceCompression

/-!
# Dyadic logarithmic radial neck diffeomorphisms and 4D shell integration

This module constructs the 4D directional derivative calculus (`pderiv4`), the dyadic 4D radial
shell integration bound (`integral_le_dyadic_rad4_shells`) on `ℝ³ × ℝ`, and the smooth logarithmic
radial neck diffeomorphisms `neckDiffeo3 n : ℝ³ → ℝ³` (`n : ℕ`), proving that for any `C² × C¹`
3D Einstein vacuum seed `(gSeed, kSeed)` agreeing with the constant flat-Kasner slice
`(I₃, kasnerMat3)` on `{‖y‖ ≤ 21/10}`, the rescaled pullbacks `(gNeck n gSeed, kNeck n kSeed)`
satisfy:

1. `SatisfiesVacuumConstraints3 (gNeck n gSeed) (kNeck n kSeed) Set.univ` on all of `ℝ³`
   (`satisfiesVacuumConstraints3_gNeck_kNeck`, for every `n : ℕ`), and
2. `IsTrappedSurface3 (gNeck n gSeed) (kNeck n kSeed)
    (roundSphere3 (trappedRadiusNeck n) (trappedRadiusNeck_pos n)) (Metric.ball 0 1)`
   with `trappedRadiusNeck n = (41 / 20) / 2^{5n + 2^n} < 1` (`isTrappedSurface3_gNeck_kNeck`,
   for every `n ≥ 1`).

The 4D-lifted pullback extensions and the `O(2^{-n/2})` restriction-norm decay on `B(0, 1)` are
established downstream in `NeckDecay.lean`.
-/

@[expose] public section

noncomputable section

open Finset Filter MeasureTheory Matrix Set
open scoped ContDiff ENNReal Real

namespace TruthMines.VacuumTrappedSurfaces

/-- Shorthand for `ℝ³ × ℝ` equipped with the product norm `‖(x, w)‖ = max ‖x‖ |w|`. -/
abbrev Vec4 : Type := Vec3 × ℝ

/-- Index type `Fin 3 ⊕ Unit` for the four Cartesian coordinate directions on `ℝ³ × ℝ`. -/
abbrev Dir4 : Type := Fin 3 ⊕ Unit

/-! ### 1. Pure scalar directional partial derivatives `pderiv4` on `ℝ³ × ℝ` -/

/-- Directional partial derivative along `d : Fin 3 ⊕ Unit` on `ℝ³ × ℝ`, unifying `pderiv4_x`
and `pderiv4_w` as pure `ℝ`-valued functions without nested `ContinuousLinearMap` spaces. -/
def pderiv4 (d : Dir4) (F : Vec4 → ℝ) : Vec4 → ℝ :=
  match d with
  | Sum.inl i => pderiv4_x i F
  | Sum.inr _ => pderiv4_w F

/-- Basis vector in `ℝ³ × ℝ` along `d : Dir4`. -/
def basisVec4 (d : Dir4) : Vec4 :=
  match d with
  | Sum.inl i => (basisVec3 i, 0)
  | Sum.inr _ => (0, 1)

/-- `d`-th Cartesian coordinate `p_d` of `p = (x, w) ∈ ℝ³ × ℝ`. -/
def coord4 (d : Dir4) (p : Vec4) : ℝ :=
  match d with
  | Sum.inl i => p.1 i
  | Sum.inr _ => p.2

lemma contDiff_coord4 {n : ℕ∞ω} (d : Dir4) : ContDiff ℝ n (coord4 d) := by
  cases d with
  | inl i =>
    change ContDiff ℝ n ((coordCLM3 i) ∘ Prod.fst)
    exact (coordCLM3 i).contDiff.comp contDiff_fst
  | inr _ =>
    exact contDiff_snd

lemma contDiff_pderiv4 {k n : ℕ∞ω} (d : Dir4) {F : Vec4 → ℝ}
    (hF : ContDiff ℝ k F) (hm : n + 1 ≤ k) :
    ContDiff ℝ n (pderiv4 d F) := by
  cases d with
  | inl i => exact contDiff_pderiv4_x i hF hm
  | inr _ => exact contDiff_pderiv4_w hF hm

lemma pderiv4_eq_fderiv_apply (d : Dir4) {F : Vec4 → ℝ} {p : Vec4}
    (hF : DifferentiableAt ℝ F p) :
    pderiv4 d F p = fderiv ℝ F p (basisVec4 d) := by
  rcases p with ⟨x, w⟩
  cases d with
  | inl i =>
    unfold pderiv4 pderiv4_x pderiv3 basisVec4
    dsimp only
    have hd : HasFDerivAt (fun y : Vec3 => (y, w)) (ContinuousLinearMap.inl ℝ Vec3 ℝ) x :=
      ((ContinuousLinearMap.inl ℝ Vec3 ℝ).hasFDerivAt.add_const ((0 : Vec3), w)).congr_of_eventuallyEq
        (Eventually.of_forall fun y => by simp)
    change fderiv ℝ (F ∘ fun y : Vec3 => (y, w)) x (basisVec3 i) = _
    rw [(hF.hasFDerivAt.comp x hd).fderiv]
    rfl
  | inr _ =>
    unfold pderiv4 pderiv4_w basisVec4
    dsimp only
    have hd : HasDerivAt (fun t : ℝ => (x, t)) ((0 : Vec3), (1 : ℝ)) w :=
      (hasDerivAt_const w x).prodMk (hasDerivAt_id w)
    exact (hF.hasFDerivAt.comp_hasDerivAt w hd).deriv

lemma lift4Energy1_eq_sum_pderiv4 (F : Vec4 → ℝ) (p : Vec4) :
    lift4Energy1 F p = (F p) ^ 2 + ∑ d : Dir4, (pderiv4 d F p) ^ 2 := by
  unfold lift4Energy1 pderiv4
  rw [Fintype.sum_sum_type, Finset.univ_unique (α := Unit), Finset.sum_singleton]
  ring

lemma lift4Energy2_le_sum_pderiv4 (F : Vec4 → ℝ) (p : Vec4) :
    lift4Energy2 F p ≤
      (F p) ^ 2 + 2 * (∑ d : Dir4, (pderiv4 d F p) ^ 2) +
        ∑ d1 : Dir4, ∑ d2 : Dir4, (pderiv4 d2 (pderiv4 d1 F) p) ^ 2 := by
  unfold lift4Energy2
  rw [lift4Energy1_eq_sum_pderiv4 F p]
  have hk_eq : ∀ k : Fin 3,
      lift4Energy1 (pderiv4_x k F) p =
        (pderiv4 (Sum.inl k) F p) ^ 2 +
          ∑ d2 : Dir4, (pderiv4 d2 (pderiv4 (Sum.inl k) F) p) ^ 2 :=
    fun k => lift4Energy1_eq_sum_pderiv4 (pderiv4_x k F) p
  simp_rw [hk_eq]
  rw [Finset.sum_add_distrib]
  have h1 : (∑ k : Fin 3, (pderiv4 (Sum.inl k) F p) ^ 2) ≤ ∑ d : Dir4, (pderiv4 d F p) ^ 2 := by
    rw [Fintype.sum_sum_type]
    linarith [Finset.sum_nonneg (s := (Finset.univ : Finset Unit))
      (fun u _ => sq_nonneg (pderiv4 (Sum.inr u) F p))]
  have h2 : (∑ k : Fin 3, ∑ d2 : Dir4, (pderiv4 d2 (pderiv4 (Sum.inl k) F) p) ^ 2) ≤
      ∑ d1 : Dir4, ∑ d2 : Dir4, (pderiv4 d2 (pderiv4 d1 F) p) ^ 2 := by
    rw [Fintype.sum_sum_type]
    have hnn : 0 ≤ ∑ u : Unit, ∑ d2 : Dir4, (pderiv4 d2 (pderiv4 (Sum.inr u) F) p) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  linarith

lemma pderiv4_const (d : Dir4) (c : ℝ) (p : Vec4) :
    pderiv4 d (fun _ => c) p = 0 := by
  rw [pderiv4_eq_fderiv_apply d (differentiableAt_const c)]
  simp

lemma pderiv4_add (d : Dir4) {u v : Vec4 → ℝ} {p : Vec4}
    (hu : DifferentiableAt ℝ u p) (hv : DifferentiableAt ℝ v p) :
    pderiv4 d (fun q => u q + v q) p = pderiv4 d u p + pderiv4 d v p := by
  rw [pderiv4_eq_fderiv_apply d (hu.fun_add hv), fderiv_fun_add hu hv,
      _root_.add_apply, ← pderiv4_eq_fderiv_apply d hu,
      ← pderiv4_eq_fderiv_apply d hv]

lemma pderiv4_sub (d : Dir4) {u v : Vec4 → ℝ} {p : Vec4}
    (hu : DifferentiableAt ℝ u p) (hv : DifferentiableAt ℝ v p) :
    pderiv4 d (fun q => u q - v q) p = pderiv4 d u p - pderiv4 d v p := by
  rw [pderiv4_eq_fderiv_apply d (hu.fun_sub hv), fderiv_fun_sub hu hv,
      _root_.sub_apply, ← pderiv4_eq_fderiv_apply d hu,
      ← pderiv4_eq_fderiv_apply d hv]

lemma pderiv4_const_mul (d : Dir4) (c : ℝ) {u : Vec4 → ℝ} {p : Vec4}
    (hu : DifferentiableAt ℝ u p) :
    pderiv4 d (fun q => c * u q) p = c * pderiv4 d u p := by
  rw [pderiv4_eq_fderiv_apply d (hu.const_mul c), fderiv_const_mul hu,
      _root_.smul_apply, smul_eq_mul, ← pderiv4_eq_fderiv_apply d hu]

lemma pderiv4_finset_sum (d : Dir4) {ι : Type*} (s : Finset ι) {f : ι → Vec4 → ℝ} {p : Vec4}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) p) :
    pderiv4 d (fun q => ∑ i ∈ s, f i q) p = ∑ i ∈ s, pderiv4 d (f i) p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pderiv4_const]
  | @insert a s ha ih =>
    have hfn : (fun q => ∑ i ∈ insert a s, f i q) = fun q => f a q + ∑ i ∈ s, f i q :=
      funext fun q => Finset.sum_insert ha
    rw [hfn, Finset.sum_insert ha,
      pderiv4_add d (hf a (Finset.mem_insert_self a s))
        (DifferentiableAt.fun_sum fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

lemma pderiv4_mul (d : Dir4) {u v : Vec4 → ℝ} {p : Vec4}
    (hu : DifferentiableAt ℝ u p) (hv : DifferentiableAt ℝ v p) :
    pderiv4 d (fun q => u q * v q) p = u p * pderiv4 d v p + pderiv4 d u p * v p := by
  rw [pderiv4_eq_fderiv_apply d (hu.fun_mul hv),
      fderiv_fun_mul hu hv,
      _root_.add_apply, _root_.smul_apply,
      _root_.smul_apply, smul_eq_mul, smul_eq_mul,
      ← pderiv4_eq_fderiv_apply d hu, ← pderiv4_eq_fderiv_apply d hv]
  ring

lemma pderiv4_two_mul (d1 d2 : Dir4) {u v : Vec4 → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (p : Vec4) :
    pderiv4 d2 (pderiv4 d1 (fun q => u q * v q)) p =
      u p * pderiv4 d2 (pderiv4 d1 v) p +
        pderiv4 d2 u p * pderiv4 d1 v p +
        pderiv4 d1 u p * pderiv4 d2 v p +
        pderiv4 d2 (pderiv4 d1 u) p * v p := by
  have hu1 : Differentiable ℝ u := (hu.of_le one_le_two).differentiable one_ne_zero
  have hv1 : Differentiable ℝ v := (hv.of_le one_le_two).differentiable one_ne_zero
  have h1 : pderiv4 d1 (fun q => u q * v q) =
      fun q => u q * pderiv4 d1 v q + pderiv4 d1 u q * v q :=
    funext fun q => pderiv4_mul d1 (hu1 q) (hv1 q)
  have hdu1 : DifferentiableAt ℝ (pderiv4 d1 u) p :=
    (contDiff_pderiv4 (n := 1) d1 hu (by norm_num)).differentiable one_ne_zero p
  have hdv1 : DifferentiableAt ℝ (pderiv4 d1 v) p :=
    (contDiff_pderiv4 (n := 1) d1 hv (by norm_num)).differentiable one_ne_zero p
  rw [h1,
      pderiv4_add d2 ((hu1 p).fun_mul hdv1) (hdu1.fun_mul (hv1 p)),
      pderiv4_mul d2 (hu1 p) hdv1,
      pderiv4_mul d2 hdu1 (hv1 p)]
  ring

lemma pderiv4_comp_scalar (d : Dir4) {φ : ℝ → ℝ} {u : Vec4 → ℝ} {p : Vec4}
    (hφ : DifferentiableAt ℝ φ (u p)) (hu : DifferentiableAt ℝ u p) :
    pderiv4 d (fun q => φ (u q)) p = deriv φ (u p) * pderiv4 d u p := by
  change pderiv4 d (φ ∘ u) p = _
  rw [pderiv4_eq_fderiv_apply d (hφ.comp p hu),
      (hφ.hasDerivAt.hasFDerivAt.comp p hu.hasFDerivAt).fderiv,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      smul_eq_mul, mul_comm, ← pderiv4_eq_fderiv_apply d hu]

lemma vec4_eq_sum_coord4_basisVec4 (v : Vec4) :
    v = ∑ d : Dir4, coord4 d v • basisVec4 d := by
  rcases v with ⟨vx, vw⟩
  ext i
  · change vx i = (∑ d : Dir4, coord4 d (vx, vw) • (basisVec4 d).1) i
    rw [Fintype.sum_sum_type, Finset.univ_unique (α := Unit), Finset.sum_singleton]
    simp only [coord4, basisVec4, smul_zero, add_zero]
    rw [Fin.sum_univ_three]
    fin_cases i <;> simp [basisVec3, PiLp.add_apply, PiLp.smul_apply]
  · simp [Prod.snd_sum, Fintype.sum_sum_type, coord4, basisVec4]

/-- 4D scalar chain rule in Cartesian coordinates:
`∂_d (g ∘ Υ)(p) = ∑_{e : Dir4} (∂_e g)(Υ p) * ∂_d (Υ_e)(p)`. -/
lemma pderiv4_comp_vec4 (d : Dir4) {g : Vec4 → ℝ} {Υ : Vec4 → Vec4} {p : Vec4}
    (hg : DifferentiableAt ℝ g (Υ p)) (hΥ : DifferentiableAt ℝ Υ p) :
    pderiv4 d (fun q => g (Υ q)) p =
      ∑ e : Dir4, pderiv4 e g (Υ p) * pderiv4 d (fun q => coord4 e (Υ q)) p := by
  change pderiv4 d (g ∘ Υ) p = _
  rw [pderiv4_eq_fderiv_apply d (hg.comp p hΥ), fderiv_comp p hg hΥ,
      ContinuousLinearMap.comp_apply]
  have hv := vec4_eq_sum_coord4_basisVec4 (fderiv ℝ Υ p (basisVec4 d))
  conv_lhs => rw [hv]
  rw [map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm, ← pderiv4_eq_fderiv_apply e hg]
  congr 1
  have hce : DifferentiableAt ℝ (coord4 e) (Υ p) :=
    (contDiff_coord4 (n := 1) e).differentiable one_ne_zero (Υ p)
  have hlin : fderiv ℝ (coord4 e) (Υ p) (fderiv ℝ Υ p (basisVec4 d)) =
      coord4 e (fderiv ℝ Υ p (basisVec4 d)) := by
    cases e with
    | inl i =>
      change fderiv ℝ ((coordCLM3 i).comp (ContinuousLinearMap.fst ℝ Vec3 ℝ)) (Υ p) _ = _
      rw [((coordCLM3 i).comp (ContinuousLinearMap.fst ℝ Vec3 ℝ)).fderiv]
      rfl
    | inr _ =>
      change fderiv ℝ (ContinuousLinearMap.snd ℝ Vec3 ℝ) (Υ p) _ = _
      rw [(ContinuousLinearMap.snd ℝ Vec3 ℝ).fderiv]
      rfl
  change _ = pderiv4 d (coord4 e ∘ Υ) p
  rw [pderiv4_eq_fderiv_apply d (hce.comp p hΥ), fderiv_comp p hce hΥ,
      ContinuousLinearMap.comp_apply, hlin]

/-! ### 2. Euclidean 4-radius `radSq4`, `rad4`, and coordinate derivatives -/

/-- Euclidean squared 4-radius `‖x‖² + w²` on `ℝ³ × ℝ`. -/
def radSq4 (p : Vec4) : ℝ :=
  ‖p.1‖ ^ 2 + p.2 ^ 2

/-- Euclidean 4-radius `√(‖x‖² + w²)` on `ℝ³ × ℝ`. -/
def rad4 (p : Vec4) : ℝ :=
  Real.sqrt (radSq4 p)

lemma radSq4_nonneg (p : Vec4) : 0 ≤ radSq4 p := by
  unfold radSq4; positivity

lemma rad4_nonneg (p : Vec4) : 0 ≤ rad4 p :=
  Real.sqrt_nonneg _

lemma sq_rad4 (p : Vec4) : (rad4 p) ^ 2 = radSq4 p :=
  Real.sq_sqrt (radSq4_nonneg p)

lemma norm_fst_le_rad4 (p : Vec4) : ‖p.1‖ ≤ rad4 p :=
  Real.le_sqrt_of_sq_le (by unfold radSq4; linarith [sq_nonneg p.2])

lemma abs_snd_le_rad4 (p : Vec4) : |p.2| ≤ rad4 p :=
  Real.le_sqrt_of_sq_le (by unfold radSq4; rw [sq_abs]; linarith [sq_nonneg ‖p.1‖])

lemma abs_coord4_le_rad4 (d : Dir4) (p : Vec4) : |coord4 d p| ≤ rad4 p := by
  cases d with
  | inl i =>
    have h1 : |p.1 i| ≤ ‖p.1‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le p.1 i
    exact le_trans h1 (norm_fst_le_rad4 p)
  | inr _ =>
    exact abs_snd_le_rad4 p

lemma norm_le_rad4 (p : Vec4) : ‖p‖ ≤ rad4 p := by
  rw [Prod.norm_def]
  exact max_le (norm_fst_le_rad4 p) (by simpa [Real.norm_eq_abs] using abs_snd_le_rad4 p)

lemma rad4_le_two_mul_norm (p : Vec4) : rad4 p ≤ 2 * ‖p‖ := by
  have h1 : ‖p.1‖ ≤ ‖p‖ := by rw [Prod.norm_def]; exact le_max_left _ _
  have h2 : |p.2| ≤ ‖p‖ := by
    rw [Prod.norm_def]; simp [Real.norm_eq_abs]
  rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * ‖p‖)]
  apply Real.sqrt_le_sqrt
  unfold radSq4
  have hp1 : ‖p.1‖ ^ 2 ≤ ‖p‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hp2 : p.2 ^ 2 ≤ ‖p‖ ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  nlinarith

lemma radSq4_eq_sum_coord4 (p : Vec4) :
    radSq4 p = ∑ d : Dir4, (coord4 d p) ^ 2 := by
  unfold radSq4
  rw [vec3_norm_sq_eq_sum, Fintype.sum_sum_type, Finset.univ_unique (α := Unit),
      Finset.sum_singleton]
  rfl

lemma contDiff_radSq4 {n : ℕ∞ω} : ContDiff ℝ n radSq4 := by
  have heq : radSq4 = fun p : Vec4 => ∑ d : Dir4, (coord4 d p) ^ 2 :=
    funext radSq4_eq_sum_coord4
  rw [heq]
  exact ContDiff.sum fun d _ => (contDiff_coord4 d).pow 2

lemma pderiv4_coord4 (d e : Dir4) (p : Vec4) :
    pderiv4 d (coord4 e) p = if d = e then 1 else 0 := by
  have hce : DifferentiableAt ℝ (coord4 e) p :=
    (contDiff_coord4 (n := 1) e).differentiable one_ne_zero p
  rw [pderiv4_eq_fderiv_apply d hce]
  cases e with
  | inl j =>
    change fderiv ℝ ((coordCLM3 j).comp (ContinuousLinearMap.fst ℝ Vec3 ℝ)) p (basisVec4 d) = _
    rw [((coordCLM3 j).comp (ContinuousLinearMap.fst ℝ Vec3 ℝ)).fderiv]
    cases d with
    | inl i =>
      by_cases hij : i = j
      · subst hij; simp [basisVec4, basisVec3, coordCLM3]
      · have hne : (Sum.inl i : Dir4) ≠ Sum.inl j := fun h => hij (Sum.inl.inj h)
        simp [hne, basisVec4, basisVec3, coordCLM3, Ne.symm hij]
    | inr u =>
      simp [basisVec4, coordCLM3]
  | inr v =>
    change fderiv ℝ (ContinuousLinearMap.snd ℝ Vec3 ℝ) p (basisVec4 d) = _
    rw [(ContinuousLinearMap.snd ℝ Vec3 ℝ).fderiv]
    cases d with
    | inl i => simp [basisVec4]
    | inr u =>
      have huv : u = v := Subsingleton.elim u v
      subst huv
      simp [basisVec4]

lemma pderiv4_two_coord4 (d1 d2 e : Dir4) (p : Vec4) :
    pderiv4 d2 (pderiv4 d1 (coord4 e)) p = 0 := by
  have h1 : pderiv4 d1 (coord4 e) = fun _ => if d1 = e then (1 : ℝ) else 0 :=
    funext (pderiv4_coord4 d1 e)
  rw [h1, pderiv4_const]

lemma pderiv4_radSq4 (d : Dir4) (p : Vec4) :
    pderiv4 d radSq4 p = 2 * coord4 d p := by
  have heq : radSq4 = fun q : Vec4 => ∑ e : Dir4, coord4 e q * coord4 e q := by
    ext q; rw [radSq4_eq_sum_coord4]; simp [sq]
  rw [heq, pderiv4_finset_sum d Finset.univ
    (f := fun e q => coord4 e q * coord4 e q) fun e _ =>
    ((contDiff_coord4 (n := 1) e).differentiable one_ne_zero p).fun_mul
      ((contDiff_coord4 (n := 1) e).differentiable one_ne_zero p)]
  have hterm : ∀ e : Dir4,
      pderiv4 d (fun q => coord4 e q * coord4 e q) p =
        if d = e then 2 * coord4 d p else 0 := by
    intro e
    have hce := (contDiff_coord4 (n := 1) e).differentiable one_ne_zero p
    rw [pderiv4_mul d hce hce, pderiv4_coord4 d e p]
    split_ifs with h
    · subst h; ring
    · ring
  simp_rw [hterm]
  simp

lemma abs_pderiv4_radSq4_le (d : Dir4) (p : Vec4) :
    |pderiv4 d radSq4 p| ≤ 2 * rad4 p := by
  rw [pderiv4_radSq4, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact mul_le_mul_of_nonneg_left (abs_coord4_le_rad4 d p) (by norm_num)

lemma abs_pderiv4_two_radSq4_le (d1 d2 : Dir4) (p : Vec4) :
    |pderiv4 d2 (pderiv4 d1 radSq4) p| ≤ 2 := by
  have h1 : pderiv4 d1 radSq4 = fun q => 2 * coord4 d1 q :=
    funext (pderiv4_radSq4 d1)
  rw [h1, pderiv4_const_mul d2 2 ((contDiff_coord4 (n := 1) d1).differentiable one_ne_zero p),
      pderiv4_coord4 d2 d1 p]
  split_ifs <;> norm_num

lemma abs_pderiv4_comp_radSq4_le (d : Dir4) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 1 φ) (p : Vec4) :
    |pderiv4 d (fun q => φ (radSq4 q)) p| ≤ 2 * rad4 p * |deriv φ (radSq4 p)| := by
  rw [pderiv4_comp_scalar d (hφ.differentiable one_ne_zero (radSq4 p))
      ((contDiff_radSq4 (n := 1)).differentiable one_ne_zero p),
    abs_mul]
  calc |deriv φ (radSq4 p)| * |pderiv4 d radSq4 p|
      ≤ |deriv φ (radSq4 p)| * (2 * rad4 p) :=
        mul_le_mul_of_nonneg_left (abs_pderiv4_radSq4_le d p) (abs_nonneg _)
    _ = 2 * rad4 p * |deriv φ (radSq4 p)| := by ring

lemma abs_pderiv4_two_comp_radSq4_le (d1 d2 : Dir4) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 2 φ) (p : Vec4) :
    |pderiv4 d2 (pderiv4 d1 (fun q => φ (radSq4 q))) p| ≤
      4 * radSq4 p * |deriv (deriv φ) (radSq4 p)| + 2 * |deriv φ (radSq4 p)| := by
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le one_le_two
  have hdφ : ContDiff ℝ 1 (deriv φ) := by
    rw [show (2 : ℕ∞ω) = 1 + 1 from rfl] at hφ
    exact (contDiff_succ_iff_deriv.mp hφ).2.2
  have h1 : pderiv4 d1 (fun q => φ (radSq4 q)) =
      fun q => deriv φ (radSq4 q) * pderiv4 d1 radSq4 q :=
    funext fun q =>
      pderiv4_comp_scalar d1 (hφ1.differentiable one_ne_zero (radSq4 q))
        ((contDiff_radSq4 (n := 1)).differentiable one_ne_zero q)
  have hd_u : DifferentiableAt ℝ (fun q => deriv φ (radSq4 q)) p :=
    (hdφ.comp (contDiff_radSq4 (n := 1))).differentiable one_ne_zero p
  have hd_v : DifferentiableAt ℝ (pderiv4 d1 radSq4) p :=
    (contDiff_pderiv4 (n := 1) d1 (contDiff_radSq4 (n := 2)) (by norm_num)).differentiable
      one_ne_zero p
  rw [h1, pderiv4_mul d2 hd_u hd_v,
      pderiv4_comp_scalar d2 (hdφ.differentiable one_ne_zero (radSq4 p))
        ((contDiff_radSq4 (n := 1)).differentiable one_ne_zero p)]
  have habs := abs_add_le
    (deriv φ (radSq4 p) * pderiv4 d2 (pderiv4 d1 radSq4) p)
    ((deriv (deriv φ) (radSq4 p) * pderiv4 d2 radSq4 p) * pderiv4 d1 radSq4 p)
  rw [abs_mul, abs_mul, abs_mul] at habs
  have ht1 : |deriv φ (radSq4 p)| * |pderiv4 d2 (pderiv4 d1 radSq4) p| ≤
      2 * |deriv φ (radSq4 p)| := by
    calc |deriv φ (radSq4 p)| * |pderiv4 d2 (pderiv4 d1 radSq4) p|
        ≤ |deriv φ (radSq4 p)| * 2 :=
          mul_le_mul_of_nonneg_left (abs_pderiv4_two_radSq4_le d1 d2 p) (abs_nonneg _)
      _ = 2 * |deriv φ (radSq4 p)| := by ring
  have ht2 : |deriv (deriv φ) (radSq4 p)| * |pderiv4 d2 radSq4 p| * |pderiv4 d1 radSq4 p| ≤
      4 * radSq4 p * |deriv (deriv φ) (radSq4 p)| := by
    have hb1 := abs_pderiv4_radSq4_le d1 p
    have hb2 := abs_pderiv4_radSq4_le d2 p
    have hrad_nn : 0 ≤ rad4 p := rad4_nonneg p
    calc |deriv (deriv φ) (radSq4 p)| * |pderiv4 d2 radSq4 p| * |pderiv4 d1 radSq4 p|
        ≤ |deriv (deriv φ) (radSq4 p)| * (2 * rad4 p) * (2 * rad4 p) := by
          gcongr
      _ = 4 * (rad4 p) ^ 2 * |deriv (deriv φ) (radSq4 p)| := by ring
      _ = 4 * radSq4 p * |deriv (deriv φ) (radSq4 p)| := by rw [sq_rad4]
  linarith

/-! ### 3. Dyadic 4D box-cover integration engine on `ℝ³ × ℝ` -/

/-- Volume constant `2 * |B_3(0, 1)|` of the unit 4D `L^∞`-product ball
`Metric.ball (0 : ℝ³ × ℝ) 1 = B_3(0, 1) × (-1, 1)`. -/
def unitBoxVol4 : ℝ :=
  2 * (volume (Metric.ball (0 : Vec3) 1)).toReal

lemma unitBoxVol4_nonneg : 0 ≤ unitBoxVol4 := by
  unfold unitBoxVol4; positivity

lemma integral_indicator_ball4_const (M : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    (∫ p : Vec4, (Metric.ball (0 : Vec4) R).indicator (fun _ => M) p) =
      M * (unitBoxVol4 * R ^ 4) := by
  rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, mul_comm]
  congr 1
  unfold Measure.real unitBoxVol4
  have hprod : Metric.ball (0 : Vec4) R =
      Metric.ball (0 : Vec3) R ×ˢ Metric.ball (0 : ℝ) R := by
    ext ⟨x, w⟩
    simp [Metric.mem_ball, dist_zero_right, Prod.norm_def]
  have hfinrank3 : Module.finrank ℝ Vec3 = 3 := by simp [Vec3]
  have hvol4 : volume (Metric.ball (0 : Vec4) R) =
      volume (Metric.ball (0 : Vec3) R) * volume (Metric.ball (0 : ℝ) R) := by
    rw [hprod]
    exact Measure.prod_prod _ _
  rw [hvol4,
      Measure.addHaar_ball (volume : Measure Vec3) (0 : Vec3) hR,
      hfinrank3, Real.ball_eq_Ioo, Real.volume_Ioo,
      ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by linarith)]
  ring

private lemma exists_dyadic_shell {r0 ρ : ℝ} (hr0 : 0 < r0) :
    ∀ K : ℕ, r0 ≤ ρ → ρ < (2 : ℝ) ^ K * r0 →
      ∃ k < K, (2 : ℝ) ^ k * r0 ≤ ρ ∧ ρ < (2 : ℝ) ^ (k + 1) * r0
  | 0, hlo, hhi => by simp at hhi; linarith
  | K + 1, hlo, hhi => by
    by_cases hmid : ρ < (2 : ℝ) ^ K * r0
    · obtain ⟨k, hk, h1, h2⟩ := exists_dyadic_shell hr0 K hlo hmid
      exact ⟨k, Nat.lt_succ_of_lt hk, h1, h2⟩
    · push Not at hmid
      exact ⟨K, Nat.lt_succ_self K, hmid, hhi⟩

/-- **Dyadic 4D shell integration lemma**:
for any integrable function `E : ℝ³ × ℝ → ℝ` vanishing for `rad4 p ≥ 2^K r0`,
if `E p ≤ M_core` on `rad4 p < r0` and `E p ≤ M k` on each dyadic shell
`2^k r0 ≤ rad4 p < 2^{k+1} r0` (`0 ≤ k < K`) with `M_core ≥ 0` and `M k ≥ 0`, then
`∫ E ≤ unitBoxVol4 * (M_core * r0^4 + ∑_{k < K} 16 * M k * (2^k r0)^4)`. -/
theorem integral_le_dyadic_rad4_shells {E : Vec4 → ℝ}
    (hE_int : Integrable E (volume : Measure Vec4))
    {r0 : ℝ} (hr0 : 0 < r0) (K : ℕ)
    (hE_vanish : ∀ p : Vec4, (2 : ℝ) ^ K * r0 ≤ rad4 p → E p = 0)
    {M_core : ℝ} (hMc_nonneg : 0 ≤ M_core)
    (h_core : ∀ p : Vec4, rad4 p < r0 → E p ≤ M_core)
    {M : ℕ → ℝ} (hM_nonneg : ∀ k < K, 0 ≤ M k)
    (h_shell : ∀ k < K, ∀ p : Vec4,
      (2 : ℝ) ^ k * r0 ≤ rad4 p → rad4 p < (2 : ℝ) ^ (k + 1) * r0 → E p ≤ M k) :
    (∫ p : Vec4, E p) ≤
      unitBoxVol4 *
        (M_core * r0 ^ 4 + ∑ k ∈ Finset.range K, 16 * M k * ((2 : ℝ) ^ k * r0) ^ 4) := by
  let dom : Vec4 → ℝ := fun p =>
    (Metric.ball (0 : Vec4) r0).indicator (fun _ => M_core) p +
      ∑ k ∈ Finset.range K,
        (Metric.ball (0 : Vec4) ((2 : ℝ) ^ (k + 1) * r0)).indicator (fun _ => M k) p
  have hball_int : ∀ (R : ℝ) (c : ℝ),
      Integrable ((Metric.ball (0 : Vec4) R).indicator (fun _ => c)) volume :=
    fun R c => (integrableOn_const (hs := measure_ball_lt_top.ne)).integrable_indicator
      measurableSet_ball
  have hdom_int : Integrable dom volume :=
    (hball_int r0 M_core).add (integrable_finsetSum _ fun k _ => hball_int _ (M k))
  have hpw : ∀ p : Vec4, E p ≤ dom p := by
    intro p
    dsimp only [dom]
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range K,
        (Metric.ball (0 : Vec4) ((2 : ℝ) ^ (k + 1) * r0)).indicator (fun _ => M k) p := by
      refine Finset.sum_nonneg fun k hk => ?_
      by_cases hmem : p ∈ Metric.ball (0 : Vec4) ((2 : ℝ) ^ (k + 1) * r0)
      · rw [Set.indicator_of_mem hmem]
        exact hM_nonneg k (Finset.mem_range.mp hk)
      · rw [Set.indicator_of_notMem hmem]
    have hcore_nn : 0 ≤ (Metric.ball (0 : Vec4) r0).indicator (fun _ => M_core) p := by
      by_cases hmem : p ∈ Metric.ball (0 : Vec4) r0
      · rw [Set.indicator_of_mem hmem]; exact hMc_nonneg
      · rw [Set.indicator_of_notMem hmem]
    by_cases hlt0 : rad4 p < r0
    · have hp_mem : p ∈ Metric.ball (0 : Vec4) r0 := by
        rw [Metric.mem_ball, dist_zero_right]
        exact lt_of_le_of_lt (norm_le_rad4 p) hlt0
      rw [Set.indicator_of_mem hp_mem]
      linarith [h_core p hlt0]
    · push Not at hlt0
      by_cases hltK : rad4 p < (2 : ℝ) ^ K * r0
      · obtain ⟨k, hkK, hlo, hhi⟩ := exists_dyadic_shell hr0 K hlt0 hltK
        have hp_mem : p ∈ Metric.ball (0 : Vec4) ((2 : ℝ) ^ (k + 1) * r0) := by
          rw [Metric.mem_ball, dist_zero_right]
          exact lt_of_le_of_lt (norm_le_rad4 p) hhi
        have hterm_le : M k ≤ ∑ j ∈ Finset.range K,
            (Metric.ball (0 : Vec4) ((2 : ℝ) ^ (j + 1) * r0)).indicator (fun _ => M j) p := by
          have hk_mem : k ∈ Finset.range K := Finset.mem_range.mpr hkK
          have hsingle := Finset.single_le_sum
            (f := fun j => (Metric.ball (0 : Vec4) ((2 : ℝ) ^ (j + 1) * r0)).indicator
              (fun _ => M j) p)
            (fun j hj => by
              by_cases hm : p ∈ Metric.ball (0 : Vec4) ((2 : ℝ) ^ (j + 1) * r0)
              · rw [Set.indicator_of_mem hm]; exact hM_nonneg j (Finset.mem_range.mp hj)
              · rw [Set.indicator_of_notMem hm])
            hk_mem
          rwa [Set.indicator_of_mem hp_mem] at hsingle
        linarith [h_shell k hkK p hlo hhi]
      · push Not at hltK
        rw [hE_vanish p hltK]
        linarith
  calc (∫ p : Vec4, E p)
      ≤ ∫ p : Vec4, dom p := integral_mono hE_int hdom_int hpw
    _ = (∫ p : Vec4, (Metric.ball (0 : Vec4) r0).indicator (fun _ => M_core) p) +
          ∑ k ∈ Finset.range K,
            ∫ p : Vec4,
              (Metric.ball (0 : Vec4) ((2 : ℝ) ^ (k + 1) * r0)).indicator (fun _ => M k) p := by
        dsimp only [dom]
        rw [integral_add (hball_int r0 M_core)
            (integrable_finsetSum _ fun k _ => hball_int _ (M k)),
          integral_finsetSum _ (fun k _ => hball_int _ (M k))]
    _ = unitBoxVol4 *
          (M_core * r0 ^ 4 + ∑ k ∈ Finset.range K, 16 * M k * ((2 : ℝ) ^ k * r0) ^ 4) := by
        rw [integral_indicator_ball4_const M_core (le_of_lt hr0)]
        have hsum_eq : (∑ k ∈ Finset.range K,
              ∫ p : Vec4,
                (Metric.ball (0 : Vec4) ((2 : ℝ) ^ (k + 1) * r0)).indicator (fun _ => M k) p) =
            ∑ k ∈ Finset.range K, unitBoxVol4 * (16 * M k * ((2 : ℝ) ^ k * r0) ^ 4) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [integral_indicator_ball4_const (M k) (by positivity)]
          rw [pow_succ (2 : ℝ) k]
          ring
        rw [hsum_eq, ← Finset.mul_sum]
        ring

/-! ### 4. Smooth transition derivative bounds and 4D radial cutoff `cutoff4` -/

lemma smoothTransition_derivs_zero_outside {u : ℝ} (hu : u < 0 ∨ 1 < u) :
    deriv Real.smoothTransition u = 0 ∧
      deriv (deriv Real.smoothTransition) u = 0 ∧
      deriv (deriv (deriv Real.smoothTransition)) u = 0 := by
  rcases hu with hlt | hgt
  · have hev0 : Real.smoothTransition =ᶠ[nhds u] fun _ => (0 : ℝ) := by
      filter_upwards [(isOpen_gt' (0 : ℝ)).mem_nhds hlt] with y hy
      exact Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
    have hev1 : deriv Real.smoothTransition =ᶠ[nhds u] fun _ => (0 : ℝ) := by
      filter_upwards [(isOpen_gt' (0 : ℝ)).mem_nhds hlt] with y hy
      have hloc : Real.smoothTransition =ᶠ[nhds y] fun _ => (0 : ℝ) := by
        filter_upwards [(isOpen_gt' (0 : ℝ)).mem_nhds hy] with z hz
        exact Real.smoothTransition.zero_of_nonpos (le_of_lt hz)
      rw [hloc.deriv_eq, deriv_const]
    have hev2 : deriv (deriv Real.smoothTransition) =ᶠ[nhds u] fun _ => (0 : ℝ) := by
      filter_upwards [(isOpen_gt' (0 : ℝ)).mem_nhds hlt] with y hy
      have hloc : deriv Real.smoothTransition =ᶠ[nhds y] fun _ => (0 : ℝ) := by
        filter_upwards [(isOpen_gt' (0 : ℝ)).mem_nhds hy] with z hz
        have hloc0 : Real.smoothTransition =ᶠ[nhds z] fun _ => (0 : ℝ) := by
          filter_upwards [(isOpen_gt' (0 : ℝ)).mem_nhds hz] with t ht
          exact Real.smoothTransition.zero_of_nonpos (le_of_lt ht)
        rw [hloc0.deriv_eq, deriv_const]
      rw [hloc.deriv_eq, deriv_const]
    refine ⟨?_, ?_, ?_⟩
    · rw [hev0.deriv_eq, deriv_const]
    · rw [hev1.deriv_eq, deriv_const]
    · rw [hev2.deriv_eq, deriv_const]
  · have hev0 : Real.smoothTransition =ᶠ[nhds u] fun _ => (1 : ℝ) := by
      filter_upwards [(isOpen_lt' (1 : ℝ)).mem_nhds hgt] with y hy
      exact Real.smoothTransition.one_of_one_le (le_of_lt hy)
    have hev1 : deriv Real.smoothTransition =ᶠ[nhds u] fun _ => (0 : ℝ) := by
      filter_upwards [(isOpen_lt' (1 : ℝ)).mem_nhds hgt] with y hy
      have hloc : Real.smoothTransition =ᶠ[nhds y] fun _ => (1 : ℝ) := by
        filter_upwards [(isOpen_lt' (1 : ℝ)).mem_nhds hy] with z hz
        exact Real.smoothTransition.one_of_one_le (le_of_lt hz)
      rw [hloc.deriv_eq, deriv_const]
    have hev2 : deriv (deriv Real.smoothTransition) =ᶠ[nhds u] fun _ => (0 : ℝ) := by
      filter_upwards [(isOpen_lt' (1 : ℝ)).mem_nhds hgt] with y hy
      have hloc : deriv Real.smoothTransition =ᶠ[nhds y] fun _ => (0 : ℝ) := by
        filter_upwards [(isOpen_lt' (1 : ℝ)).mem_nhds hy] with z hz
        have hloc0 : Real.smoothTransition =ᶠ[nhds z] fun _ => (1 : ℝ) := by
          filter_upwards [(isOpen_lt' (1 : ℝ)).mem_nhds hz] with t ht
          exact Real.smoothTransition.one_of_one_le (le_of_lt ht)
        rw [hloc0.deriv_eq, deriv_const]
      rw [hloc.deriv_eq, deriv_const]
    refine ⟨?_, ?_, ?_⟩
    · rw [hev0.deriv_eq, deriv_const]
    · rw [hev1.deriv_eq, deriv_const]
    · rw [hev2.deriv_eq, deriv_const]

lemma exists_smoothTransition_deriv3_bound :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ u : ℝ,
      |deriv Real.smoothTransition u| ≤ B ∧
      |deriv (deriv Real.smoothTransition) u| ≤ B ∧
      |deriv (deriv (deriv Real.smoothTransition)) u| ≤ B := by
  have hc3 : ContDiff ℝ (3 : ℕ∞ω) Real.smoothTransition :=
    (Real.smoothTransition.contDiff (n := 3)).of_le le_rfl
  have hc2 : ContDiff ℝ (2 : ℕ∞ω) (deriv Real.smoothTransition) := by
    rw [show (3 : ℕ∞ω) = (2 : ℕ∞ω) + 1 from rfl] at hc3
    exact (contDiff_succ_iff_deriv.mp hc3).2.2
  have hc1 : ContDiff ℝ (1 : ℕ∞ω) (deriv (deriv Real.smoothTransition)) := by
    rw [show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 from rfl] at hc2
    exact (contDiff_succ_iff_deriv.mp hc2).2.2
  have hc0 : ContDiff ℝ (0 : ℕ∞ω) (deriv (deriv (deriv Real.smoothTransition))) := by
    rw [show (1 : ℕ∞ω) = (0 : ℕ∞ω) + 1 from rfl] at hc1
    exact (contDiff_succ_iff_deriv.mp hc1).2.2
  obtain ⟨B1, hB1⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (0 : ℝ) 1) hc2.continuous.continuousOn
  obtain ⟨B2, hB2⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (0 : ℝ) 1) hc1.continuous.continuousOn
  obtain ⟨B3, hB3⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (0 : ℝ) 1) hc0.continuous.continuousOn
  refine ⟨max 1 (max B1 (max B2 B3)), le_max_left _ _, fun u => ?_⟩
  by_cases hu : u ∈ Set.Icc (0 : ℝ) 1
  · have h1 : |deriv Real.smoothTransition u| ≤ B1 := by
      simpa [Real.norm_eq_abs] using hB1 u hu
    have h2 : |deriv (deriv Real.smoothTransition) u| ≤ B2 := by
      simpa [Real.norm_eq_abs] using hB2 u hu
    have h3 : |deriv (deriv (deriv Real.smoothTransition)) u| ≤ B3 := by
      simpa [Real.norm_eq_abs] using hB3 u hu
    refine ⟨?_, ?_, ?_⟩
    · exact le_trans h1 (le_trans (le_max_left _ _) (le_max_right _ _))
    · exact le_trans h2 (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _))
    · exact le_trans h3 (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _))
  · simp only [Set.mem_Icc, not_and_or, not_le] at hu
    obtain ⟨hz1, hz2, hz3⟩ := smoothTransition_derivs_zero_outside hu
    have hB_nn : 0 ≤ max 1 (max B1 (max B2 B3)) := le_trans zero_le_one (le_max_left _ _)
    simp [hz1, hz2, hz3, hB_nn]

/-- Uniform global upper bound `≥ 1` on the 1st, 2nd, and 3rd derivatives of `Real.smoothTransition`. -/
def tauDerivBound : ℝ :=
  Classical.choose exists_smoothTransition_deriv3_bound

lemma one_le_tauDerivBound : 1 ≤ tauDerivBound :=
  (Classical.choose_spec exists_smoothTransition_deriv3_bound).1

lemma tauDerivBound_pos : 0 < tauDerivBound :=
  lt_of_lt_of_le zero_lt_one one_le_tauDerivBound

lemma abs_deriv_smoothTransition_le (u : ℝ) :
    |deriv Real.smoothTransition u| ≤ tauDerivBound :=
  ((Classical.choose_spec exists_smoothTransition_deriv3_bound).2 u).1

lemma abs_deriv2_smoothTransition_le (u : ℝ) :
    |deriv (deriv Real.smoothTransition) u| ≤ tauDerivBound :=
  ((Classical.choose_spec exists_smoothTransition_deriv3_bound).2 u).2.1

lemma abs_deriv3_smoothTransition_le (u : ℝ) :
    |deriv (deriv (deriv Real.smoothTransition)) u| ≤ tauDerivBound :=
  ((Classical.choose_spec exists_smoothTransition_deriv3_bound).2 u).2.2

/-- 1D radial profile `1 - Real.smoothTransition (q - 5/4)` of the 4D cutoff. -/
def cutoffProfile1D (q : ℝ) : ℝ :=
  1 - Real.smoothTransition (q - 5 / 4)

/-- Smooth 4D cutoff `χ₄(x, w) = 1 - Real.smoothTransition (‖x‖² + w² - 5/4)` equal to `1`
on `B_3(0, 1) × {0}` and vanishing for `‖x‖ ≥ 7/4` or `|w| ≥ 7/4`. -/
def cutoff4 (p : Vec4) : ℝ :=
  cutoffProfile1D (radSq4 p)

lemma contDiff_cutoffProfile1D {n : ℕ∞} : ContDiff ℝ n cutoffProfile1D := by
  unfold cutoffProfile1D
  exact contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))

lemma contDiff_cutoff4 {n : ℕ∞} : ContDiff ℝ n cutoff4 :=
  contDiff_cutoffProfile1D.comp (contDiff_radSq4 (n := (n : ℕ∞ω)))

lemma cutoff4_eq_one_on_unitBall3 {x : Vec3} (hx : x ∈ Metric.ball (0 : Vec3) 1) :
    cutoff4 (x, 0) = 1 := by
  have hnorm : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hx
  have hsq : ‖x‖ ^ 2 < 1 := by nlinarith [norm_nonneg x]
  unfold cutoff4 cutoffProfile1D radSq4
  dsimp only
  rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

lemma cutoff4_eq_zero_outside {p : Vec4}
    (hp : (7 / 4 : ℝ) ≤ ‖p.1‖ ∨ (7 / 4 : ℝ) ≤ |p.2|) :
    cutoff4 p = 0 := by
  have hq : (49 / 16 : ℝ) ≤ radSq4 p := by
    unfold radSq4
    rcases hp with hx | hw
    · have : (7 / 4 : ℝ) ^ 2 ≤ ‖p.1‖ ^ 2 := pow_le_pow_left₀ (by norm_num) hx 2
      linarith [sq_nonneg p.2]
    · have h1 : (7 / 4 : ℝ) ^ 2 ≤ |p.2| ^ 2 := pow_le_pow_left₀ (by norm_num) hw 2
      rw [sq_abs] at h1
      linarith [sq_nonneg ‖p.1‖]
  unfold cutoff4 cutoffProfile1D
  rw [Real.smoothTransition.one_of_one_le (by linarith)]
  ring

lemma abs_cutoff4_le_one (p : Vec4) : |cutoff4 p| ≤ 1 := by
  unfold cutoff4 cutoffProfile1D
  have h0 := Real.smoothTransition.nonneg (radSq4 p - 5 / 4)
  have h1 := Real.smoothTransition.le_one (radSq4 p - 5 / 4)
  rw [abs_le]
  constructor <;> linarith

lemma hasDerivAt_cutoffProfile1D (q : ℝ) :
    HasDerivAt cutoffProfile1D (- deriv Real.smoothTransition (q - 5 / 4)) q := by
  have h1 : HasDerivAt Real.smoothTransition
      (deriv Real.smoothTransition (q - 5 / 4)) (q - 5 / 4) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
  have h2 : HasDerivAt (fun t : ℝ => t - 5 / 4) 1 q := (hasDerivAt_id q).sub_const (5 / 4)
  have hc : HasDerivAt (Real.smoothTransition ∘ fun t : ℝ => t - 5 / 4)
      (deriv Real.smoothTransition (q - 5 / 4) * 1) q := HasDerivAt.comp q h1 h2
  have hsub := hc.const_sub (1 : ℝ)
  rw [mul_one] at hsub
  exact hsub

lemma abs_deriv_cutoffProfile1D_le (q : ℝ) :
    |deriv cutoffProfile1D q| ≤ tauDerivBound := by
  rw [(hasDerivAt_cutoffProfile1D q).deriv, abs_neg]
  exact abs_deriv_smoothTransition_le _

lemma abs_deriv2_cutoffProfile1D_le (q : ℝ) :
    |deriv (deriv cutoffProfile1D) q| ≤ tauDerivBound := by
  have hfn : deriv cutoffProfile1D = fun t => (-1 : ℝ) * deriv Real.smoothTransition (t - 5 / 4) := by
    ext t
    rw [(hasDerivAt_cutoffProfile1D t).deriv]
    ring
  rw [hfn]
  have hc3 : ContDiff ℝ (3 : ℕ∞ω) Real.smoothTransition :=
    (Real.smoothTransition.contDiff (n := 3)).of_le le_rfl
  have hc2 : ContDiff ℝ (2 : ℕ∞ω) (deriv Real.smoothTransition) := by
    rw [show (3 : ℕ∞ω) = (2 : ℕ∞ω) + 1 from rfl] at hc3
    exact (contDiff_succ_iff_deriv.mp hc3).2.2
  have hd2 : HasDerivAt (fun t => (-1 : ℝ) * deriv Real.smoothTransition (t - 5 / 4))
      ((-1 : ℝ) * (deriv (deriv Real.smoothTransition) (q - 5 / 4) * 1)) q := by
    have h1 : HasDerivAt (deriv Real.smoothTransition)
        (deriv (deriv Real.smoothTransition) (q - 5 / 4)) (q - 5 / 4) :=
      ((hc2.of_le one_le_two).differentiable one_ne_zero (q - 5 / 4)).hasDerivAt
    have h2 : HasDerivAt (fun s : ℝ => s - 5 / 4) 1 q := (hasDerivAt_id q).sub_const (5 / 4)
    have hc : HasDerivAt ((deriv Real.smoothTransition) ∘ fun s : ℝ => s - 5 / 4)
        (deriv (deriv Real.smoothTransition) (q - 5 / 4) * 1) q := HasDerivAt.comp q h1 h2
    exact hc.const_mul (-1 : ℝ)
  rw [hd2.deriv]
  have heq : |(-1 : ℝ) * (deriv (deriv Real.smoothTransition) (q - 5 / 4) * 1)| =
      |deriv (deriv Real.smoothTransition) (q - 5 / 4)| := by
    rw [mul_one, neg_one_mul, abs_neg]
  rw [heq]
  exact abs_deriv2_smoothTransition_le _

lemma abs_pderiv4_cutoff4_le (d : Dir4) (p : Vec4) :
    |pderiv4 d cutoff4 p| ≤ 4 * tauDerivBound := by
  have htb_pos : 0 < tauDerivBound := tauDerivBound_pos
  by_cases hq : radSq4 p ≤ 4
  · have hr : rad4 p ≤ 2 := by
      unfold rad4
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_le_sqrt (by linarith)
    have h1 := abs_pderiv4_comp_radSq4_le d (contDiff_cutoffProfile1D (n := 1)) p
    have h2 := abs_deriv_cutoffProfile1D_le (radSq4 p)
    calc |pderiv4 d cutoff4 p|
        ≤ 2 * rad4 p * |deriv cutoffProfile1D (radSq4 p)| := h1
      _ ≤ 2 * 2 * tauDerivBound := by
          have : 2 * rad4 p ≤ 4 := by linarith
          nlinarith [rad4_nonneg p, abs_nonneg (deriv cutoffProfile1D (radSq4 p))]
      _ = 4 * tauDerivBound := by ring
  · push Not at hq
    have hgt : (9 / 4 : ℝ) < radSq4 p := by linarith
    have hev : cutoff4 =ᶠ[nhds p] fun _ => (0 : ℝ) := by
      have hopen : IsOpen {q : Vec4 | (9 / 4 : ℝ) < radSq4 q} :=
        isOpen_lt continuous_const (contDiff_radSq4 (n := 0)).continuous
      filter_upwards [hopen.mem_nhds hgt] with q hq'
      unfold cutoff4 cutoffProfile1D
      rw [Real.smoothTransition.one_of_one_le (by linarith [show (9 / 4 : ℝ) < radSq4 q from hq']),
          sub_self]
    have h0 : pderiv4 d cutoff4 p = 0 := by
      rw [pderiv4_eq_fderiv_apply d ((contDiff_cutoff4 (n := 1)).differentiable one_ne_zero p),
          hev.fderiv_eq]
      simp
    rw [h0, abs_zero]
    positivity

lemma abs_pderiv4_two_cutoff4_le (d1 d2 : Dir4) (p : Vec4) :
    |pderiv4 d2 (pderiv4 d1 cutoff4) p| ≤ 18 * tauDerivBound := by
  have htb_pos : 0 < tauDerivBound := tauDerivBound_pos
  by_cases hq : radSq4 p ≤ 4
  · have h1 := abs_pderiv4_two_comp_radSq4_le d1 d2 (contDiff_cutoffProfile1D (n := 2)) p
    have hd1 := abs_deriv_cutoffProfile1D_le (radSq4 p)
    have hd2 := abs_deriv2_cutoffProfile1D_le (radSq4 p)
    change |pderiv4 d2 (pderiv4 d1 fun q => cutoffProfile1D (radSq4 q)) p| ≤ _
    nlinarith [radSq4_nonneg p, abs_nonneg (deriv (deriv cutoffProfile1D) (radSq4 p))]
  · push Not at hq
    have hgt : (9 / 4 : ℝ) < radSq4 p := by linarith
    have hopen : IsOpen {q : Vec4 | (9 / 4 : ℝ) < radSq4 q} :=
      isOpen_lt continuous_const (contDiff_radSq4 (n := 0)).continuous
    have hev1 : pderiv4 d1 cutoff4 =ᶠ[nhds p] fun _ => (0 : ℝ) := by
      filter_upwards [hopen.mem_nhds hgt] with q hq'
      have hev0 : cutoff4 =ᶠ[nhds q] fun _ => (0 : ℝ) := by
        filter_upwards [hopen.mem_nhds hq'] with z hz
        unfold cutoff4 cutoffProfile1D
        rw [Real.smoothTransition.one_of_one_le (by linarith [show (9 / 4 : ℝ) < radSq4 z from hz]),
            sub_self]
      rw [pderiv4_eq_fderiv_apply d1 ((contDiff_cutoff4 (n := 1)).differentiable one_ne_zero q),
          hev0.fderiv_eq]
      simp
    have h0 : pderiv4 d2 (pderiv4 d1 cutoff4) p = 0 := by
      have hd1_diff : DifferentiableAt ℝ (pderiv4 d1 cutoff4) p :=
        (contDiff_pderiv4 (n := 1) d1 (contDiff_cutoff4 (n := 2)) (by norm_num)).differentiable
          one_ne_zero p
      rw [pderiv4_eq_fderiv_apply d2 hd1_diff, hev1.fderiv_eq]
      simp
    rw [h0, abs_zero]
    positivity

/-! ### 5. Dyadic logarithmic radial neck profile `neckScale n` and 3D diffeomorphism `neckDiffeo3 n` -/

/-- Dyadic core metric scale `Λ_n = 2^{-n}`. -/
def lambdaCore (n : ℕ) : ℝ := ((2 : ℝ) ^ n)⁻¹

/-- Outer neck radius `r_{2,n} = 2^{-n}`. -/
def r2Neck (n : ℕ) : ℝ := ((2 : ℝ) ^ n)⁻¹

/-- Inner neck radius `r_{1,n} = 2^{-(n + 2^n)}`. -/
def r1Neck (n : ℕ) : ℝ := ((2 : ℝ) ^ (n + 2 ^ n))⁻¹

/-- Sub-core radius `r_{0,n} = 2^{-(5n + 2^n)}`. -/
def r0Neck (n : ℕ) : ℝ := ((2 : ℝ) ^ (5 * n + 2 ^ n))⁻¹

/-- Effective core dilation `μ_n = 2^{5n + 2^n} = 1 / r_{0,n}`. -/
def muNeck (n : ℕ) : ℝ := (2 : ℝ) ^ (5 * n + 2 ^ n)

/-- Outer vacuum dilation `λ_n = 2^{6n + 2^n} = μ_n / Λ_n`. -/
def lamNeck (n : ℕ) : ℝ := (2 : ℝ) ^ (6 * n + 2 ^ n)

/-- Logarithmic denominator `D_n = (4 · 2^n - 1) ln 2 = ln(r_{2,n}^4 / (2 r_{1,n}^4))`. -/
def denomNeck (n : ℕ) : ℝ :=
  (4 * (2 : ℝ) ^ n - 1) * Real.log 2

lemma lambdaCore_pos (n : ℕ) : 0 < lambdaCore n := by unfold lambdaCore; positivity
lemma r2Neck_pos (n : ℕ) : 0 < r2Neck n := by unfold r2Neck; positivity
lemma r1Neck_pos (n : ℕ) : 0 < r1Neck n := by unfold r1Neck; positivity
lemma r0Neck_pos (n : ℕ) : 0 < r0Neck n := by unfold r0Neck; positivity
lemma muNeck_pos (n : ℕ) : 0 < muNeck n := by unfold muNeck; positivity
lemma lamNeck_pos (n : ℕ) : 0 < lamNeck n := by unfold lamNeck; positivity

lemma lamNeck_mul_lambdaCore (n : ℕ) :
    lamNeck n * lambdaCore n = muNeck n := by
  unfold lamNeck lambdaCore muNeck
  have h6 : 6 * n + 2 ^ n = n + (5 * n + 2 ^ n) := by omega
  rw [h6, pow_add]
  have hne : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp [hne]

lemma muNeck_mul_r0Neck (n : ℕ) :
    muNeck n * r0Neck n = 1 := by
  unfold muNeck r0Neck
  exact mul_inv_cancel₀ (by positivity)

lemma muNeck_mul_r1Neck (n : ℕ) :
    muNeck n * r1Neck n = (2 : ℝ) ^ (4 * n) := by
  unfold muNeck r1Neck
  have h5 : 5 * n + 2 ^ n = 4 * n + (n + 2 ^ n) := by omega
  rw [h5, pow_add]
  have hne : (2 : ℝ) ^ (n + 2 ^ n) ≠ 0 := by positivity
  field_simp [hne]

lemma r1Neck_eq_pow_mul_r0Neck (n : ℕ) :
    r1Neck n = (2 : ℝ) ^ (4 * n) * r0Neck n := by
  unfold r1Neck r0Neck
  have hr0 : ((2 : ℝ) ^ (5 * n + 2 ^ n))⁻¹ =
      ((2 : ℝ) ^ (4 * n))⁻¹ * ((2 : ℝ) ^ (n + 2 ^ n))⁻¹ := by
    have h5 : 5 * n + 2 ^ n = 4 * n + (n + 2 ^ n) := by omega
    rw [h5, pow_add, mul_inv]
  rw [hr0, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

lemma r2Neck_eq_pow_mul_r1Neck (n : ℕ) :
    r2Neck n = (2 : ℝ) ^ (2 ^ n) * r1Neck n := by
  unfold r2Neck r1Neck
  rw [add_comm n (2 ^ n), pow_add, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

lemma denomNeck_pos (n : ℕ) : 0 < denomNeck n := by
  unfold denomNeck
  have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  nlinarith

lemma denomNeck_ge_pow_log2 (n : ℕ) :
    (2 : ℝ) ^ n * Real.log 2 ≤ denomNeck n := by
  unfold denomNeck
  have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  nlinarith

lemma denomNeck_eq_log_ratio (n : ℕ) :
    denomNeck n = Real.log ((r2Neck n) ^ 4) - Real.log (2 * (r1Neck n) ^ 4) := by
  rw [r2Neck_eq_pow_mul_r1Neck n, mul_pow, ← pow_mul, mul_comm (2 ^ n) 4]
  have hr1_pos : 0 < (r1Neck n) ^ 4 := pow_pos (r1Neck_pos n) 4
  have hp_pos : 0 < ((2 : ℝ) ^ (4 * 2 ^ n)) := pow_pos zero_lt_two _
  rw [Real.log_mul (ne_of_gt hp_pos) (ne_of_gt hr1_pos),
      Real.log_mul two_ne_zero (ne_of_gt hr1_pos),
      Real.log_pow]
  push_cast
  unfold denomNeck
  ring

/-- Globally `C^∞` logarithmic transition coordinate
`u_n(q) = (ln(q² + r_{1,n}^4) - ln(2 r_{1,n}^4)) / D_n` on `ℝ`. -/
def neckCoord (n : ℕ) (q : ℝ) : ℝ :=
  (Real.log (q ^ 2 + (r1Neck n) ^ 4) - Real.log (2 * (r1Neck n) ^ 4)) / denomNeck n

/-- Globally `C^∞` dyadic logarithmic neck profile
`A_n(q) = Λ_n + (1 - Λ_n) Real.smoothTransition (u_n(q))` on `ℝ`. -/
def neckScale (n : ℕ) (q : ℝ) : ℝ :=
  lambdaCore n + (1 - lambdaCore n) * Real.smoothTransition (neckCoord n q)

lemma contDiff_neckCoord (n : ℕ) {k : ℕ∞} : ContDiff ℝ k (neckCoord n) := by
  unfold neckCoord
  have hpos : ∀ q : ℝ, q ^ 2 + (r1Neck n) ^ 4 ≠ 0 :=
    fun q => ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg q) (pow_pos (r1Neck_pos n) 4))
  exact (((((contDiff_id.pow 2).add contDiff_const).log hpos).sub contDiff_const).div_const _)

lemma contDiff_neckScale (n : ℕ) {k : ℕ∞} : ContDiff ℝ k (neckScale n) := by
  unfold neckScale
  exact contDiff_const.add
    (contDiff_const.mul (Real.smoothTransition.contDiff.comp (contDiff_neckCoord n)))

lemma neckScale_bounds (n : ℕ) (q : ℝ) :
    lambdaCore n ≤ neckScale n q ∧ neckScale n q ≤ 1 := by
  unfold neckScale
  have hΛ : lambdaCore n ≤ 1 := by
    unfold lambdaCore
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have h0 := Real.smoothTransition.nonneg (neckCoord n q)
  have h1 := Real.smoothTransition.le_one (neckCoord n q)
  constructor
  · nlinarith
  · nlinarith

lemma neckScale_eq_core {n : ℕ} {q : ℝ} (hq : |q| ≤ (r1Neck n) ^ 2) :
    neckScale n q = lambdaCore n := by
  have hsq : q ^ 2 ≤ ((r1Neck n) ^ 2) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg q) hq 2
  have hsum : q ^ 2 + (r1Neck n) ^ 4 ≤ 2 * (r1Neck n) ^ 4 := by linarith
  have hlog : Real.log (q ^ 2 + (r1Neck n) ^ 4) ≤ Real.log (2 * (r1Neck n) ^ 4) :=
    Real.log_le_log (add_pos_of_nonneg_of_pos (sq_nonneg q) (pow_pos (r1Neck_pos n) 4)) hsum
  have hu : neckCoord n q ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt (denomNeck_pos n))
  unfold neckScale
  rw [Real.smoothTransition.zero_of_nonpos hu, mul_zero, add_zero]

lemma neckCoord_gt_one_of_r2_le {n : ℕ} {q : ℝ} (hq : (r2Neck n) ^ 2 ≤ q) :
    1 < neckCoord n q := by
  have hr2_nn : 0 ≤ (r2Neck n) ^ 2 := sq_nonneg _
  have hsq : ((r2Neck n) ^ 2) ^ 2 ≤ q ^ 2 := pow_le_pow_left₀ hr2_nn hq 2
  have hr1_pos : 0 < (r1Neck n) ^ 4 := pow_pos (r1Neck_pos n) 4
  have hlt : (r2Neck n) ^ 4 < q ^ 2 + (r1Neck n) ^ 4 := by linarith
  have hlog : Real.log ((r2Neck n) ^ 4) < Real.log (q ^ 2 + (r1Neck n) ^ 4) :=
    Real.log_lt_log (pow_pos (r2Neck_pos n) 4) hlt
  unfold neckCoord
  rw [one_lt_div (denomNeck_pos n), denomNeck_eq_log_ratio n]
  linarith

lemma hasDerivAt_neckCoord (n : ℕ) (q : ℝ) :
    HasDerivAt (neckCoord n)
      ((2 * q) / (denomNeck n * (q ^ 2 + (r1Neck n) ^ 4))) q := by
  unfold neckCoord
  have hpos : q ^ 2 + (r1Neck n) ^ 4 ≠ 0 :=
    ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg q) (pow_pos (r1Neck_pos n) 4))
  have hd_in : HasDerivAt (fun t : ℝ => t ^ 2 + (r1Neck n) ^ 4) (2 * q) q := by
    simpa using (hasDerivAt_pow 2 q).add_const ((r1Neck n) ^ 4)
  have hd_log : HasDerivAt (fun t : ℝ => Real.log (t ^ 2 + (r1Neck n) ^ 4) -
      Real.log (2 * (r1Neck n) ^ 4)) ((2 * q) / (q ^ 2 + (r1Neck n) ^ 4)) q :=
    (hd_in.log hpos).sub_const _
  have hd_div := hd_log.div_const (denomNeck n)
  rwa [div_div, mul_comm (q ^ 2 + (r1Neck n) ^ 4) (denomNeck n)] at hd_div

lemma hasDerivAt_neckScale (n : ℕ) (q : ℝ) :
    HasDerivAt (neckScale n)
      ((1 - lambdaCore n) * (deriv Real.smoothTransition (neckCoord n q) *
        ((2 * q) / (denomNeck n * (q ^ 2 + (r1Neck n) ^ 4))))) q := by
  unfold neckScale
  have hd_tau : HasDerivAt Real.smoothTransition
      (deriv Real.smoothTransition (neckCoord n q)) (neckCoord n q) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
  have hdc : HasDerivAt (Real.smoothTransition ∘ neckCoord n)
      (deriv Real.smoothTransition (neckCoord n q) *
        ((2 * q) / (denomNeck n * (q ^ 2 + (r1Neck n) ^ 4)))) q :=
    HasDerivAt.comp q hd_tau (hasDerivAt_neckCoord n q)
  exact (hdc.const_mul (1 - lambdaCore n)).const_add (lambdaCore n)

lemma deriv_neckScale_nonneg (n : ℕ) {q : ℝ} (hq : 0 ≤ q) :
    0 ≤ deriv (neckScale n) q := by
  have hΛ : lambdaCore n ≤ 1 := by
    unfold lambdaCore
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  rw [(hasDerivAt_neckScale n q).deriv]
  have htau_nn : 0 ≤ deriv Real.smoothTransition (neckCoord n q) :=
    Real.smoothTransition.monotone.deriv_nonneg
  have hD_pos : 0 < denomNeck n := denomNeck_pos n
  have hden_pos : 0 < q ^ 2 + (r1Neck n) ^ 4 :=
    add_pos_of_nonneg_of_pos (sq_nonneg q) (pow_pos (r1Neck_pos n) 4)
  have h1m : 0 ≤ 1 - lambdaCore n := by linarith
  positivity

/-- 3D radial neck diffeomorphism `Φ_n(x) = (λ_n A_n(‖x‖²)) • x` on `ℝ³`. -/
def neckDiffeo3 (n : ℕ) (x : Vec3) : Vec3 :=
  (lamNeck n * neckScale n (‖x‖ ^ 2)) • x

lemma contDiff_vec3_norm_sq {k : ℕ∞} : ContDiff ℝ k (fun x : Vec3 => ‖x‖ ^ 2) := by
  have heq : (fun x : Vec3 => ‖x‖ ^ 2) = fun x : Vec3 => (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 :=
    funext norm_sq_eq_sum_fin3
  rw [heq]
  exact (((coordCLM3 0).contDiff.pow 2).add ((coordCLM3 1).contDiff.pow 2)).add
    ((coordCLM3 2).contDiff.pow 2)

lemma contDiff_neckDiffeo3 (n : ℕ) {k : ℕ∞} : ContDiff ℝ k (neckDiffeo3 n) := by
  unfold neckDiffeo3
  exact (contDiff_const.mul ((contDiff_neckScale n).comp contDiff_vec3_norm_sq)).smul contDiff_id

lemma pderiv3_norm_sq (j : Fin 3) (x : Vec3) :
    pderiv3 j (fun y : Vec3 => ‖y‖ ^ 2) x = 2 * x j := by
  simpa using pderiv3_norm_sq_sub j 0 x

lemma jacobianMat3_neckDiffeo3 (n : ℕ) (x : Vec3) (i j : Fin 3) :
    jacobianMat3 (neckDiffeo3 n) x i j =
      lamNeck n *
        (neckScale n (‖x‖ ^ 2) * (if i = j then 1 else 0) +
          2 * deriv (neckScale n) (‖x‖ ^ 2) * x i * x j) := by
  unfold jacobianMat3 pderiv3
  have hfn : (fun y : Vec3 => neckDiffeo3 n y i) =
      fun y : Vec3 => (lamNeck n * neckScale n (‖y‖ ^ 2)) * coordCLM3 i y := by
    ext y; simp [neckDiffeo3, PiLp.smul_apply, coordCLM3]
  rw [hfn]
  have hnorm_diff : DifferentiableAt ℝ (fun y : Vec3 => ‖y‖ ^ 2) x :=
    (contDiff_vec3_norm_sq (k := 1)).differentiable one_ne_zero x
  have hA_diff : DifferentiableAt ℝ (neckScale n) (‖x‖ ^ 2) :=
    (contDiff_neckScale n (k := 1)).differentiable one_ne_zero _
  have hcomp : DifferentiableAt ℝ (fun y : Vec3 => neckScale n (‖y‖ ^ 2)) x := by
    change DifferentiableAt ℝ ((neckScale n) ∘ fun y : Vec3 => ‖y‖ ^ 2) x
    exact DifferentiableAt.comp x hA_diff hnorm_diff
  have hu : DifferentiableAt ℝ (fun y : Vec3 => lamNeck n * neckScale n (‖y‖ ^ 2)) x :=
    hcomp.const_mul (lamNeck n)
  have hv : DifferentiableAt ℝ (coordCLM3 i) x := (coordCLM3 i).differentiableAt
  rw [fderiv_fun_mul hu hv, _root_.add_apply, _root_.smul_apply, _root_.smul_apply,
      (coordCLM3 i).fderiv, fderiv_const_mul hcomp, _root_.smul_apply]
  have hf_comp : fderiv ℝ (fun y : Vec3 => neckScale n (‖y‖ ^ 2)) x (basisVec3 j) =
      deriv (neckScale n) (‖x‖ ^ 2) * (2 * x j) := by
    change fderiv ℝ ((neckScale n) ∘ fun y : Vec3 => ‖y‖ ^ 2) x (basisVec3 j) = _
    rw [(hA_diff.hasDerivAt.hasFDerivAt.comp x hnorm_diff.hasFDerivAt).fderiv,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
        smul_eq_mul, mul_comm]
    congr 1
    exact pderiv3_norm_sq j x
  rw [hf_comp]
  have hcoord : coordCLM3 i (basisVec3 j) = if i = j then (1 : ℝ) else 0 := by
    by_cases hij : i = j
    · subst hij; simp [coordCLM3, basisVec3]
    · simp [coordCLM3, basisVec3, hij]
  have hcx : coordCLM3 i x = x i := rfl
  rw [hcoord, hcx, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  ring

lemma isUnit_det_jacobianMat3_neckDiffeo3 (n : ℕ) (x : Vec3) :
    IsUnit (jacobianMat3 (neckDiffeo3 n) x).det := by
  rw [isUnit_iff_ne_zero]
  let L := lamNeck n
  let a := neckScale n (‖x‖ ^ 2)
  let b := 2 * deriv (neckScale n) (‖x‖ ^ 2)
  have hdet : (jacobianMat3 (neckDiffeo3 n) x).det =
      L ^ 3 * a ^ 2 * (a + b * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)) := by
    rw [Matrix.det_fin_three]
    simp only [jacobianMat3_neckDiffeo3, Fin.isValue, ↓reduceIte,
      show ¬((0 : Fin 3) = 1) by decide, show ¬((0 : Fin 3) = 2) by decide,
      show ¬((1 : Fin 3) = 0) by decide, show ¬((1 : Fin 3) = 2) by decide,
      show ¬((2 : Fin 3) = 0) by decide, show ¬((2 : Fin 3) = 1) by decide]
    dsimp only [L, a, b]
    ring
  rw [hdet]
  have hL : 0 < L := lamNeck_pos n
  have ha : 0 < a := lt_of_lt_of_le (lambdaCore_pos n) (neckScale_bounds n (‖x‖ ^ 2)).1
  have hb : 0 ≤ b := mul_nonneg zero_le_two (deriv_neckScale_nonneg n (sq_nonneg ‖x‖))
  have hsum_nn : 0 ≤ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by positivity
  have hfactor : 0 < a + b * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) :=
    add_pos_of_pos_of_nonneg ha (mul_nonneg hb hsum_nn)
  exact ne_of_gt (by positivity)

/-- Rescaled pulled-back 3D Riemannian metric `g_n = λ_n^{-2} (Φ_n^* gSeed)`. -/
def gNeck (n : ℕ) (gSeed : Sym2Field3) : Sym2Field3 :=
  fun x => (((lamNeck n)⁻¹) ^ 2) • pullbackSym2_3 (neckDiffeo3 n) gSeed x

/-- Rescaled pulled-back 3D extrinsic curvature `k_n = λ_n^{-1} (Φ_n^* kSeed)`. -/
def kNeck (n : ℕ) (kSeed : Sym2Field3) : Sym2Field3 :=
  fun x => ((lamNeck n)⁻¹) • pullbackSym2_3 (neckDiffeo3 n) kSeed x

private lemma differentiable_pullbackSym2_3_entry {Φ : Vec3 → Vec3} {T : Sym2Field3}
    (hΦ : ContDiff ℝ 2 Φ) (hT : ∀ p q : Fin 3, ContDiff ℝ 1 (fun z => T z p q))
    (a b : Fin 3) :
    Differentiable ℝ (fun y : Vec3 => pullbackSym2_3 Φ T y a b) := by
  have heq : (fun y : Vec3 => pullbackSym2_3 Φ T y a b) =
      fun y : Vec3 => ∑ p : Fin 3, ∑ q : Fin 3,
        jacobianMat3 Φ y p a * T (Φ y) p q * jacobianMat3 Φ y q b :=
    funext fun y => pullbackSym2_3_apply Φ T y a b
  rw [heq]
  have hJ : ∀ m c : Fin 3, ContDiff ℝ 1 (fun y : Vec3 => jacobianMat3 Φ y m c) :=
    fun m c => contDiff_pderiv3 (n := 1) c (contDiff_coord_comp3 hΦ m) (by norm_num)
  have hcd : ContDiff ℝ 1 (fun y : Vec3 => ∑ p : Fin 3, ∑ q : Fin 3,
      jacobianMat3 Φ y p a * T (Φ y) p q * jacobianMat3 Φ y q b) :=
    ContDiff.sum fun p _ => ContDiff.sum fun q _ =>
      ((hJ p a).mul ((hT p q).comp (hΦ.of_le one_le_two))).mul (hJ q b)
  exact hcd.differentiable one_ne_zero

/-- Global 3D Einstein vacuum constraint invariance for `(gNeck n gSeed, kNeck n kSeed)`. -/
theorem satisfiesVacuumConstraints3_gNeck_kNeck (n : ℕ) {gSeed kSeed : Sym2Field3}
    (hg : ∀ p q : Fin 3, ContDiff ℝ 2 (fun z => gSeed z p q))
    (hk : ∀ p q : Fin 3, ContDiff ℝ 1 (fun z => kSeed z p q))
    (hvac : SatisfiesVacuumConstraints3 gSeed kSeed Set.univ) :
    SatisfiesVacuumConstraints3 (gNeck n gSeed) (kNeck n kSeed) Set.univ := by
  have hpb : SatisfiesVacuumConstraints3
      (pullbackSym2_3 (neckDiffeo3 n) gSeed) (pullbackSym2_3 (neckDiffeo3 n) kSeed) Set.univ :=
    SatisfiesVacuumConstraints3.pullback
      (contDiff_neckDiffeo3 n (k := 3))
      hg hk hvac (fun x _ => isUnit_det_jacobianMat3_neckDiffeo3 n x)
  exact hpb.constScale (inv_ne_zero (ne_of_gt (lamNeck_pos n)))
    (differentiable_pullbackSym2_3_entry (contDiff_neckDiffeo3 n (k := 2))
      (fun p q => (hg p q).of_le one_le_two))
    (differentiable_pullbackSym2_3_entry (contDiff_neckDiffeo3 n (k := 2)) hk)

/-- Trapped round sphere radius `r_{*,n} = (41/20) / μ_n` inside the constant-dilation Kasner core. -/
def trappedRadiusNeck (n : ℕ) : ℝ :=
  (41 / 20 : ℝ) / muNeck n

lemma trappedRadiusNeck_pos (n : ℕ) : 0 < trappedRadiusNeck n := by
  unfold trappedRadiusNeck
  exact div_pos (by norm_num) (muNeck_pos n)

/-- For every `n ≥ 1`, the explicit `C^∞` smooth connected round `2`-sphere
`roundSphere3 (trappedRadiusNeck n) (trappedRadiusNeck_pos n)` of radius
`r_{*,n} = (41 / 20) / 2^{5n + 2^n} < 1` is a trapped `2`-sphere strictly inside `B(0, 1) ⊂ ℝ³`
for `(gNeck n gSeed, kNeck n kSeed)` whenever `(gSeed, kSeed)` agrees with the flat-Kasner slice
`(I_3, kasnerMat3)` on `{‖y‖ ≤ 21/10}`. -/
theorem isTrappedSurface3_gNeck_kNeck {n : ℕ} (hn : 1 ≤ n) {gSeed kSeed : Sym2Field3}
    (hcore_g : ∀ y : Vec3, ‖y‖ ≤ (21 / 10 : ℝ) → gSeed y = 1)
    (hcore_k : ∀ y : Vec3, ‖y‖ ≤ (21 / 10 : ℝ) → kSeed y = kasnerMat3) :
    trappedRadiusNeck n < 1 ∧
      IsTrappedSurface3 (gNeck n gSeed) (kNeck n kSeed)
        (roundSphere3 (trappedRadiusNeck n) (trappedRadiusNeck_pos n))
        (Metric.ball (0 : Vec3) 1) := by
  have hpow4 : (16 : ℝ) ≤ (2 : ℝ) ^ (4 * n) := by
    have h4 : 4 ≤ 4 * n := by omega
    calc (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
      _ ≤ (2 : ℝ) ^ (4 * n) := pow_le_pow_right₀ one_le_two h4
  have hmu_ge : (16 : ℝ) ≤ muNeck n := by
    unfold muNeck
    have h2n : 0 ≤ 2 ^ n := Nat.zero_le _
    have h5 : 4 ≤ 5 * n + 2 ^ n := by omega
    calc (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
      _ ≤ (2 : ℝ) ^ (5 * n + 2 ^ n) := pow_le_pow_right₀ one_le_two h5
  let rBall : ℝ := (21 / 10 : ℝ) / muNeck n
  have hrStar_lt_rBall : trappedRadiusNeck n < rBall := by
    unfold trappedRadiusNeck rBall
    exact div_lt_div_of_pos_right (by norm_num) (muNeck_pos n)
  have hrBall_lt_r1 : rBall < r1Neck n := by
    dsimp [rBall]
    rw [div_lt_iff₀ (muNeck_pos n), mul_comm (r1Neck n), muNeck_mul_r1Neck n]
    linarith
  have hrBall_lt_one : rBall < 1 := by
    dsimp [rBall]
    rw [div_lt_one (muNeck_pos n)]
    linarith
  have hrStar_lt_one : trappedRadiusNeck n < 1 := lt_trans hrStar_lt_rBall hrBall_lt_one
  refine ⟨hrStar_lt_one, ?_⟩
  let U : Set Vec3 := Metric.ball (0 : Vec3) rBall
  have hU_open : IsOpen U := Metric.isOpen_ball
  have hU_sub_Ω : U ⊆ Metric.ball (0 : Vec3) 1 :=
    Metric.ball_subset_ball (le_of_lt hrBall_lt_one)
  have hS_sub_U : (roundSphere3 (trappedRadiusNeck n) (trappedRadiusNeck_pos n)).carrier ⊆ U := by
    intro x hx
    have hxnorm : ‖x‖ = trappedRadiusNeck n :=
      (mem_roundSphere3_carrier_iff (trappedRadiusNeck_pos n) x).mp hx
    rw [Metric.mem_ball, dist_zero_right, hxnorm]
    exact hrStar_lt_rBall
  have hPhi_eqOn : ∀ x ∈ U, neckDiffeo3 n x = muNeck n • x := by
    intro x hx
    have hnx : ‖x‖ < r1Neck n := by
      have : ‖x‖ < rBall := by simpa [U, Metric.mem_ball, dist_zero_right] using hx
      linarith
    have hq : |‖x‖ ^ 2| ≤ (r1Neck n) ^ 2 := by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg x) (le_of_lt hnx) 2
    unfold neckDiffeo3
    rw [neckScale_eq_core hq, lamNeck_mul_lambdaCore n]
  have hJ_eqOn : ∀ x ∈ U, jacobianMat3 (neckDiffeo3 n) x = muNeck n • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    intro x hx
    have hev : neckDiffeo3 n =ᶠ[nhds x] fun y : Vec3 => muNeck n • y :=
      Filter.eventually_of_mem (hU_open.mem_nhds hx) hPhi_eqOn
    ext i j
    unfold jacobianMat3 pderiv3
    have hev_i : (fun y : Vec3 => neckDiffeo3 n y i) =ᶠ[nhds x]
        fun y : Vec3 => muNeck n * coordCLM3 i y := by
      filter_upwards [hev] with y hy
      simp [hy, PiLp.smul_apply, coordCLM3]
    rw [hev_i.fderiv_eq,
        fderiv_const_mul (coordCLM3 i).differentiableAt,
        _root_.smul_apply, (coordCLM3 i).fderiv]
    by_cases hij : i = j
    · subst hij; simp [coordCLM3, basisVec3]
    · simp [coordCLM3, basisVec3, hij]
  have hg_eqOn : ∀ x ∈ U, gNeck n gSeed x =
      ((lambdaCore n) ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    intro x hx
    have hnorm_y : ‖neckDiffeo3 n x‖ ≤ 21 / 10 := by
      rw [hPhi_eqOn x hx, norm_smul, Real.norm_eq_abs, abs_of_pos (muNeck_pos n)]
      have hlt : ‖x‖ < rBall := by simpa [U, Metric.mem_ball, dist_zero_right] using hx
      have hle : muNeck n * ‖x‖ ≤ muNeck n * rBall :=
        mul_le_mul_of_nonneg_left (le_of_lt hlt) (le_of_lt (muNeck_pos n))
      have hr : muNeck n * rBall = 21 / 10 := mul_div_cancel₀ _ (ne_of_gt (muNeck_pos n))
      linarith
    unfold gNeck pullbackSym2_3
    rw [hJ_eqOn x hx, hcore_g _ hnorm_y]
    ext i j
    have hrel : (lamNeck n)⁻¹ * muNeck n = lambdaCore n := by
      rw [← lamNeck_mul_lambdaCore n]
      field_simp [ne_of_gt (lamNeck_pos n)]
    have hsq_rel : ((lamNeck n)⁻¹) ^ 2 * (muNeck n * muNeck n) = (lambdaCore n) ^ 2 := by
      calc ((lamNeck n)⁻¹) ^ 2 * (muNeck n * muNeck n)
          = ((lamNeck n)⁻¹ * muNeck n) ^ 2 := by ring
        _ = (lambdaCore n) ^ 2 := by rw [hrel]
    simp only [Matrix.smul_apply, Matrix.mul_one, Matrix.transpose_smul, Matrix.transpose_one,
      Matrix.mul_smul, smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.one_apply_eq, mul_one]
      exact hsq_rel
    · simp [Matrix.one_apply_ne hij]
  have hk_eqOn : ∀ x ∈ U, kNeck n kSeed x =
      (lambdaCore n * muNeck n) • kasnerMat3 := by
    intro x hx
    have hnorm_y : ‖neckDiffeo3 n x‖ ≤ 21 / 10 := by
      rw [hPhi_eqOn x hx, norm_smul, Real.norm_eq_abs, abs_of_pos (muNeck_pos n)]
      have hlt : ‖x‖ < rBall := by simpa [U, Metric.mem_ball, dist_zero_right] using hx
      have hle : muNeck n * ‖x‖ ≤ muNeck n * rBall :=
        mul_le_mul_of_nonneg_left (le_of_lt hlt) (le_of_lt (muNeck_pos n))
      have hr : muNeck n * rBall = 21 / 10 := mul_div_cancel₀ _ (ne_of_gt (muNeck_pos n))
      linarith
    unfold kNeck pullbackSym2_3
    rw [hJ_eqOn x hx, hcore_k _ hnorm_y]
    have hrel : (lamNeck n)⁻¹ * (muNeck n * muNeck n) = lambdaCore n * muNeck n := by
      rw [← lamNeck_mul_lambdaCore n]
      field_simp [ne_of_gt (lamNeck_pos n)]
    ext i j
    simp only [Matrix.smul_apply, Matrix.transpose_smul, Matrix.transpose_one,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_eq_mul]
    calc (lamNeck n)⁻¹ * (muNeck n * (muNeck n * kasnerMat3 i j))
        = ((lamNeck n)⁻¹ * (muNeck n * muNeck n)) * kasnerMat3 i j := by ring
      _ = (lambdaCore n * muNeck n) * kasnerMat3 i j := by rw [hrel]
  have htrapped_cond : (2 : ℝ) < muNeck n * trappedRadiusNeck n := by
    unfold trappedRadiusNeck
    rw [mul_div_cancel₀ _ (ne_of_gt (muNeck_pos n))]
    norm_num
  exact isTrappedSurface3_of_eqOn_scaledKasner
    (trappedRadiusNeck_pos n) (lambdaCore_pos n)
    htrapped_cond hU_open hU_sub_Ω hS_sub_U hg_eqOn hk_eqOn

end TruthMines.VacuumTrappedSurfaces
