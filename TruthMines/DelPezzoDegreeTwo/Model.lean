import TruthMines.CubicSurfaces.Projective
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Smooth del Pezzo surfaces of degree two in weighted projective space

Every smooth del Pezzo surface `X` of degree `2` over `ℚ` admits an anticanonical model
`y² = F(x₀, x₁, x₂)` in weighted projective space `ℙ(1, 1, 1, 2)`, where
`F ∈ ℤ[X₀, X₁, X₂]` is a homogeneous quartic form whose plane branch locus `{F = 0} ⊂ ℙ²`
is smooth over `ℚ̄`.

We encode an integral tuple `(x₀, x₁, x₂, y)` as `x : CubicSurfaces.Point` (`Fin 4 → ℤ`)
with `x 0 = x₀`, `x 1 = x₁`, `x 2 = y` (weight `2`), and `x 3 = x₂` (weight `1`), so that
the affine base projection `CubicSurfaces.proj x = (x₀ / x₂, x₁ / x₂)` matches the
`CubicSurfaces` sieve infrastructure directly.
-/

open Real Finset Filter MvPolynomial CubicSurfaces
  TruthMines.Core.NumberTheory.Arith
  TruthMines.Core.NumberTheory.Arith.Gauge
open scoped Classical
noncomputable section

namespace TruthMines.DelPezzoDegreeTwo

abbrev QuarticForm := MvPolynomial (Fin 3) ℤ
abbrev RatForm3 := MvPolynomial (Fin 3) ℚ
abbrev Perm3 := Equiv.Perm (Fin 3)

/-- Embedding of the three weight-`1` base slots `(0, 1, 3)` into `Fin 4`. -/
def baseIdx : Fin 3 → Fin 4 := ![0, 1, 3]

lemma baseIdx_injective : Function.Injective baseIdx := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [baseIdx] at h ⊢

lemma baseIdx_ne_two (i : Fin 3) : baseIdx i ≠ 2 := by
  fin_cases i <;> decide

/-- The three weight-`1` integer coordinates `(x₀, x₁, x₂) = (x 0, x 1, x 3)`. -/
def baseVec (x : Point) : Fin 3 → ℤ := fun i => x (baseIdx i)

/-- Affine base coordinates `(x₀ / x₂, x₁ / x₂, 1)` over a field `R`. -/
def baseFrame (x : Point) (R : Type) [Field R] : Fin 3 → R :=
  fun i => (x (baseIdx i) : R) / (x 3 : R)

/-- Affine weight-`2` fiber coordinate `y / x₂²` over a field `R`. -/
def wHeight (x : Point) (R : Type) [Field R] : R :=
  (x 2 : R) / ((x 3 : R) ^ 2)

/-- Zeroing slot `2` preserves all weight-`1` coordinates and plane projections. -/
def zeroTwo (x : Point) : Point :=
  fun i => if i = 2 then 0 else x i

/-- Evaluation of an integer polynomial in `3` variables over any commutative ring `R`. -/
def qValue {R : Type} [CommRing R] (G : QuarticForm) (u : Fin 3 → R) : R :=
  eval u (MvPolynomial.map (Int.castRingHom R) G)

/-- Lift a `3`-variable form into `Fin 4` along the base slots `(0, 1, 3)`. -/
def liftQuartic (G : QuarticForm) : Form :=
  rename baseIdx G

/-- Membership on the degree-`2` del Pezzo double plane `y² = F(x₀, x₁, x₂)`. -/
def OnDP2 (F : QuarticForm) (x : Point) : Prop :=
  (x 2) ^ 2 = eval (baseVec x) F

/-- Anticanonical base height bound `max(|x₀|, |x₁|, |x₂|) ≤ B`. -/
def BaseSmall (B : ℕ) (x : Point) : Prop :=
  ∀ i : Fin 3, (x (baseIdx i)).natAbs ≤ B

/-- Pairwise distinctness in weighted projective space `ℙ(1, 1, 1, 2)(ℚ)` under the
`𝔾ₘ`-scaling `(x₀, x₁, x₂, y) ↦ (c x₀, c x₁, c x₂, c² y)` (`c ∈ ℚˣ`). -/
def WeightedSeparated (s : Finset Point) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s,
    (∃ c : ℚ, c ≠ 0 ∧ (∀ i : Fin 3, (x (baseIdx i) : ℚ) = c * y (baseIdx i)) ∧
      (x 2 : ℚ) = c ^ 2 * y 2) → x = y

/-- Non-singularity of the projective branch quartic `{F = 0} ⊂ ℙ²` over `ℚ̄`
(equivalently, smoothness of the degree-`2` del Pezzo surface `y² = F(x₀, x₁, x₂)`
in `ℙ(1, 1, 1, 2)`). -/
def SmoothQuartic (F : QuarticForm) : Prop :=
  ∀ u : Fin 3 → AlgebraicClosure ℚ,
    (∀ j : Fin 3, qValue (pderiv j F) u = 0) → u = 0

/-- Exclusion of `ℚ`-rational exceptional `(-1)`-curves: along every non-radial
`ℚ`-rational line in `ℙ²` passing through `π(x) = [x₀ : x₁ : x₂]`, the restriction of `F`
is not the square of a polynomial in `ℚ[t]`. Since `π⁻¹(ℓ)` splits into two `ℚ`-rational
`(-1)`-curves precisely when `F|_ℓ = Q²` over `ℚ`, a point `x ∈ X(ℚ)` satisfies
`OffExceptional F x` if and only if it lies on no `ℚ`-rational `(-1)`-curve of `X`. -/
def OffExceptional (F : QuarticForm) (x : Point) : Prop :=
  ∀ v : Fin 3 → ℚ,
    (∃ Q : Polynomial ℚ,
      ∀ t : ℚ, qValue F (fun i => (x (baseIdx i) : ℚ) + t * v i) = (Q.eval t) ^ 2) →
    ∃ c : ℚ, ∀ i : Fin 3, v i = c * x (baseIdx i)

/-- Points on an affine coordinate chart `x₂ ≠ 0` away from the branch locus `y = 0`
and away from `ℚ`-rational `(-1)`-curves. -/
structure ChartDP2 (F : QuarticForm) (B : ℕ) (x : Point) : Prop where
  small : BaseSmall B x
  last : x 3 ≠ 0
  y_ne : x 2 ≠ 0
  surface : OnDP2 F x
  off : OffExceptional F x

/-! ## Basic properties of `zeroTwo`, `liftQuartic`, and homogeneity -/

@[simp] lemma zeroTwo_base (x : Point) (i : Fin 3) :
    zeroTwo x (baseIdx i) = x (baseIdx i) := by
  simp [zeroTwo, baseIdx_ne_two i]

lemma zeroTwo_small {B : ℕ} {x : Point} (h : BaseSmall B x) : Small B (zeroTwo x) := by
  intro j
  fin_cases j
  · exact h 0
  · exact h 1
  · simp [zeroTwo]
  · exact h 2

lemma zeroTwo_proj (x : Point) : proj (zeroTwo x) = proj x := by
  ext i
  fin_cases i <;> simp [proj, frame, zeroTwo]

lemma zeroTwo_planeImage (x : Point) (R : Type) [Field R] :
    planeImage (zeroTwo x) R = planeImage x R := by
  ext i
  fin_cases i <;> simp [planeImage, frame, ax, zeroTwo]

lemma zeroTwo_frame_eq_of_planeImage {x y : Point} {R : Type} [Field R]
    (hx : (x 3 : R) ≠ 0) (hy : (y 3 : R) ≠ 0)
    (he : planeImage x R = planeImage y R) :
    frame (zeroTwo x) R = frame (zeroTwo y) R := by
  ext j
  fin_cases j
  · simpa [planeImage, ax, frame, zeroTwo] using congrFun he 0
  · simpa [planeImage, ax, frame, zeroTwo] using congrFun he 1
  · simp [frame, zeroTwo]
  · simp [frame, zeroTwo, div_self hx, div_self hy]

lemma part_zeroTwo_cone (n : ℕ) (s : Finset Power) (v : Power → ℤ) (i : Fin 2) (x : Point) :
    part (cone n s v) (ax i) (zeroTwo x) = part (cone n s v) (ax i) x := by
  have hterm (m : Power) :
      eval (zeroTwo x) (pderiv (ax i) (coneTerm n m)) =
        eval x (pderiv (ax i) (coneTerm n m)) := by
    fin_cases i <;> simp [ax, coneTerm, pderiv_X, zeroTwo]
  simp [part, cone, map_sum, map_mul, hterm]

lemma eval_liftQuartic (G : QuarticForm) (x : Point) :
    eval x (liftQuartic G) = eval (baseVec x) G := by
  rw [liftQuartic, eval_rename]
  rfl

lemma eval_zeroTwo_liftQuartic (G : QuarticForm) (x : Point) :
    eval (zeroTwo x) (liftQuartic G) = eval (baseVec x) G := by
  rw [eval_liftQuartic]
  exact congrArg (fun u => eval u G) (funext (zeroTwo_base x))

lemma value_liftQuartic {R : Type} [Field R] (G : QuarticForm) (u : Vec R) :
    value (liftQuartic G) u = qValue G (fun i => u (baseIdx i)) := by
  rw [value, liftQuartic, map_rename, eval_rename, qValue]
  rfl

lemma pderiv_liftQuartic_base (G : QuarticForm) (j : Fin 3) :
    pderiv (baseIdx j) (liftQuartic G) = liftQuartic (pderiv j G) :=
  pderiv_rename baseIdx_injective j G

lemma pderiv_liftQuartic_two (G : QuarticForm) :
    pderiv 2 (liftQuartic G) = 0 := by
  unfold liftQuartic
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, rename_X, pderiv_mul, hp, zero_mul, zero_add]
    have hne : (2 : Fin 4) ≠ baseIdx j := (baseIdx_ne_two j).symm
    simp [pderiv_X, hne]

lemma part_liftQuartic_base (G : QuarticForm) (j : Fin 3) (x : Point) :
    part (liftQuartic G) (baseIdx j) x = eval (baseVec x) (pderiv j G) := by
  rw [part, pderiv_liftQuartic_base, eval_liftQuartic]

lemma part_zeroTwo_liftQuartic_base (G : QuarticForm) (j : Fin 3) (x : Point) :
    part (liftQuartic G) (baseIdx j) (zeroTwo x) = eval (baseVec x) (pderiv j G) := by
  rw [part_liftQuartic_base]
  exact congrArg (fun u => eval u (pderiv j G)) (funext (zeroTwo_base x))

/-! ## Homogeneity, Euler identity, `y`-height growth, and three-chart permutations -/

lemma qValue_scale {R : Type} [CommRing R] {G : QuarticForm} {n : ℕ}
    (h : G.IsHomogeneous n) (u : Fin 3 → R) (t : R) :
    qValue G (fun i => t * u i) = t ^ n * qValue G u :=
  scale_eval (h.map _) u t

lemma baseFrame_eq (x : Point) (R : Type) [Field R] :
    baseFrame x R = fun i => (x 3 : R)⁻¹ * (x (baseIdx i) : R) := by
  ext i
  rw [baseFrame, div_eq_mul_inv, mul_comm]

lemma baseFrame_rat (x : Point) (hx : x 3 ≠ 0) :
    baseFrame x ℚ = ![proj x 0, proj x 1, 1] := by
  have hx' : (x 3 : ℚ) ≠ 0 := by exact_mod_cast hx
  ext i
  fin_cases i <;> simp [baseFrame, baseIdx, proj, frame, div_self hx']

lemma qValue_baseFrame {G : QuarticForm} {n : ℕ} (h : G.IsHomogeneous n)
    (x : Point) (R : Type) [Field R] :
    qValue G (baseFrame x R) = ((x 3 : R)⁻¹) ^ n * (eval (baseVec x) G : R) := by
  rw [baseFrame_eq, qValue_scale h]
  congr 1
  unfold qValue baseVec
  exact (map_eval (Int.castRingHom R) (fun i => x (baseIdx i)) G).symm

lemma onDP2_frame {F : QuarticForm} (h : F.IsHomogeneous 4) {x : Point}
    (hx : OnDP2 F x) (R : Type) [Field R] :
    (wHeight x R) ^ 2 = qValue F (baseFrame x R) := by
  rw [qValue_baseFrame h, ← hx, wHeight, Int.cast_pow]
  ring

lemma euler_quartic_val {R : Type} [CommRing R] {F : QuarticForm}
    (h : F.IsHomogeneous 4) (u : Fin 3 → R) :
    ∑ j : Fin 3, u j * qValue (pderiv j F) u = 4 * qValue F u := by
  have he := congrArg (fun P => qValue P u) h.sum_X_mul_pderiv
  simpa [qValue, map_sum, map_mul, map_X, eval_X, map_nsmul, nsmul_eq_mul] using he

lemma eval_zero_of_homogeneous {G : QuarticForm} {n : ℕ} (hn : 0 < n)
    (h : G.IsHomogeneous n) : eval (0 : Fin 3 → ℤ) G = 0 := by
  have hs := scale_eval h (0 : Fin 3 → ℤ) 0
  simpa [zero_pow hn.ne'] using hs

lemma baseVec_ne_zero {F : QuarticForm} (h : F.IsHomogeneous 4) {x : Point}
    (hx : x ≠ 0) (hs : OnDP2 F x) : ∃ i : Fin 3, x (baseIdx i) ≠ 0 := by
  by_contra! hzero
  have hb : baseVec x = 0 := funext hzero
  have hy2 : (x 2) ^ 2 = 0 := by
    rw [hs, hb]
    exact eval_zero_of_homogeneous (by decide) h
  have hy : x 2 = 0 := sq_eq_zero_iff.mp hy2
  apply hx
  ext j
  fin_cases j
  · exact hzero 0
  · exact hzero 1
  · exact hy
  · exact hzero 2

/-- Coefficient envelope `1 + ∑ |F_m|` bounding `|F(x₀, x₁, x₂)|` and `|y|`. -/
def quarticSumCoeff (F : QuarticForm) : ℕ :=
  1 + ∑ m ∈ F.support, (F.coeff m).natAbs

lemma quarticSumCoeff_pos (F : QuarticForm) : 1 ≤ quarticSumCoeff F := by
  unfold quarticSumCoeff
  omega

lemma eval_quartic_natAbs_le {F : QuarticForm} (h : F.IsHomogeneous 4)
    {M : ℕ} {x : Point} (hb : BaseSmall M x) :
    (eval (baseVec x) F).natAbs ≤ quarticSumCoeff F * M ^ 4 := by
  conv_lhs => rw [F.as_sum, map_sum]
  refine (Int.natAbs_sum_le _ _).trans ?_
  have hterm (m : Fin 3 →₀ ℕ) (hm : m ∈ F.support) :
      (eval (baseVec x) ((monomial m) (F.coeff m))).natAbs ≤ (F.coeff m).natAbs * M ^ 4 := by
    rw [eval_monomial, Int.natAbs_mul]
    refine Nat.mul_le_mul_left _ ?_
    have hdeg : m 0 + m 1 + m 2 = 4 := by
      have hd := h.degree_eq_sum_deg_support hm
      rw [sum_subset (subset_univ m.support) (fun i _ hi => Finsupp.notMem_support_iff.mp hi),
        Fin.sum_univ_three] at hd
      exact hd.symm
    rw [Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_three,
      Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow, Int.natAbs_pow]
    calc
      (baseVec x 0).natAbs ^ m 0 * (baseVec x 1).natAbs ^ m 1 * (baseVec x 2).natAbs ^ m 2
          ≤ M ^ m 0 * M ^ m 1 * M ^ m 2 := by
            gcongr
            · exact hb 0
            · exact hb 1
            · exact hb 2
      _ = M ^ 4 := by rw [← pow_add, ← pow_add, hdeg]
  calc
    ∑ m ∈ F.support, (eval (baseVec x) ((monomial m) (F.coeff m))).natAbs
        ≤ ∑ m ∈ F.support, (F.coeff m).natAbs * M ^ 4 := sum_le_sum hterm
    _ = (∑ m ∈ F.support, (F.coeff m).natAbs) * M ^ 4 := (sum_mul _ _ _).symm
    _ ≤ quarticSumCoeff F * M ^ 4 := by
        refine Nat.mul_le_mul_right _ ?_
        unfold quarticSumCoeff
        omega

lemma y_natAbs_le {F : QuarticForm} (h : F.IsHomogeneous 4)
    {M : ℕ} {x : Point} (hb : BaseSmall M x) (hs : OnDP2 F x) :
    (x 2).natAbs ≤ quarticSumCoeff F * M ^ 2 := by
  suffices ((x 2).natAbs) ^ 2 ≤ (quarticSumCoeff F * M ^ 2) ^ 2 from
    (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp this
  have h1 : ((x 2).natAbs) ^ 2 = (eval (baseVec x) F).natAbs := by
    rw [← Int.natAbs_pow, hs]
  rw [h1]
  refine (eval_quartic_natAbs_le h hb).trans ?_
  have hc : 1 ≤ quarticSumCoeff F := quarticSumCoeff_pos F
  calc
    quarticSumCoeff F * M ^ 4
        ≤ quarticSumCoeff F * quarticSumCoeff F * M ^ 4 := by
          refine Nat.mul_le_mul_right _ ?_
          simpa using Nat.mul_le_mul_left (quarticSumCoeff F) hc
    _ = (quarticSumCoeff F * M ^ 2) ^ 2 := by ring

/-- Permute the three weight-`1` coordinates `(x₀, x₁, x₂)` while keeping `y = x 2` fixed. -/
def permuteDP2 (e : Perm3) (x : Point) : Point :=
  ![x (baseIdx (e.symm 0)), x (baseIdx (e.symm 1)), x 2, x (baseIdx (e.symm 2))]

@[simp] lemma permuteDP2_base (e : Perm3) (x : Point) (i : Fin 3) :
    permuteDP2 e x (baseIdx i) = x (baseIdx (e.symm i)) := by
  fin_cases i <;> rfl

@[simp] lemma permuteDP2_two (e : Perm3) (x : Point) :
    permuteDP2 e x 2 = x 2 := rfl

lemma baseVec_permuteDP2 (e : Perm3) (x : Point) :
    baseVec (permuteDP2 e x) = baseVec x ∘ e.symm := by
  ext i
  exact permuteDP2_base e x i

lemma permuteDP2_injective (e : Perm3) : Function.Injective (permuteDP2 e) := by
  intro x y h
  have hb (i : Fin 3) : x (baseIdx i) = y (baseIdx i) := by
    simpa [permuteDP2_base] using congrFun h (baseIdx (e i))
  ext j
  fin_cases j
  · exact hb 0
  · exact hb 1
  · simpa [permuteDP2] using congrFun h 2
  · exact hb 2

lemma qValue_rename {R : Type} [CommRing R] (G : QuarticForm) (e : Perm3) (u : Fin 3 → R) :
    qValue (rename e G) u = qValue G (u ∘ e) := by
  rw [qValue, map_rename, eval_rename, qValue]

lemma OnDP2.perm {F : QuarticForm} {x : Point} (hs : OnDP2 F x) (e : Perm3) :
    OnDP2 (rename e F) (permuteDP2 e x) := by
  unfold OnDP2
  rw [permuteDP2_two, eval_rename, baseVec_permuteDP2]
  have hcomp : (baseVec x ∘ e.symm) ∘ e = baseVec x := by
    ext i
    simp
  rw [hcomp]
  exact hs

lemma BaseSmall.perm {B : ℕ} {x : Point} (hb : BaseSmall B x) (e : Perm3) :
    BaseSmall B (permuteDP2 e x) := by
  intro i
  rw [permuteDP2_base]
  exact hb (e.symm i)

lemma SmoothQuartic.perm {F : QuarticForm} (hs : SmoothQuartic F) (e : Perm3) :
    SmoothQuartic (rename e F) := by
  intro u hu
  have he : u ∘ e = 0 := by
    refine hs _ fun j => ?_
    have hh := hu (e j)
    rwa [pderiv_rename e.injective, qValue_rename] at hh
  ext j
  simpa using congrFun he (e.symm j)

lemma OffExceptional.perm {F : QuarticForm} {x : Point}
    (ho : OffExceptional F x) (e : Perm3) :
    OffExceptional (rename e F) (permuteDP2 e x) := by
  intro v hv
  obtain ⟨Q, hQ⟩ := hv
  obtain ⟨c, hc⟩ := ho (v ∘ e) ⟨Q, fun t => by
    have h1 := hQ t
    rw [qValue_rename] at h1
    simpa [Function.comp_def, permuteDP2_base] using h1⟩
  exact ⟨c, fun i => by simpa [permuteDP2_base] using hc (e.symm i)⟩

lemma WeightedSeparated.perm {s : Finset Point} (hs : WeightedSeparated s) (e : Perm3) :
    WeightedSeparated (s.image (permuteDP2 e)) := by
  intro u hu v hv ⟨c, hc0, hbase, hy⟩
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
  obtain ⟨y, hy', rfl⟩ := mem_image.mp hv
  refine congrArg (permuteDP2 e) (hs x hx y hy' ⟨c, hc0, fun i => ?_, ?_⟩)
  · simpa [permuteDP2_base] using hbase (e i)
  · simpa [permuteDP2_two] using hy

lemma WeightedSeparated.injOn_affine {s : Finset Point} (hs : WeightedSeparated s)
    (h3 : ∀ x ∈ s, x 3 ≠ 0) :
    Set.InjOn (fun x => (proj x, wHeight x ℚ)) s := by
  intro x hx y hy he
  have hproj : proj x = proj y := congrArg Prod.fst he
  have hw : wHeight x ℚ = wHeight y ℚ := congrArg Prod.snd he
  have hx3 : (x 3 : ℚ) ≠ 0 := by exact_mod_cast h3 x hx
  have hy3 : (y 3 : ℚ) ≠ 0 := by exact_mod_cast h3 y hy
  refine hs x hx y hy ⟨(x 3 : ℚ) / (y 3 : ℚ), div_ne_zero hx3 hy3, fun i => ?_, ?_⟩
  · fin_cases i
    · have h0 : frame x ℚ 0 = frame y ℚ 0 := congrFun hproj 0
      simp only [frame] at h0
      rw [div_eq_div_iff hx3 hy3] at h0
      change (x 0 : ℚ) = (x 3 : ℚ) / (y 3 : ℚ) * (y 0 : ℚ)
      field_simp
      linarith
    · have h1 : frame x ℚ 1 = frame y ℚ 1 := congrFun hproj 1
      simp only [frame] at h1
      rw [div_eq_div_iff hx3 hy3] at h1
      change (x 1 : ℚ) = (x 3 : ℚ) / (y 3 : ℚ) * (y 1 : ℚ)
      field_simp
      linarith
    · change (x 3 : ℚ) = (x 3 : ℚ) / (y 3 : ℚ) * (y 3 : ℚ)
      exact (div_mul_cancel₀ _ hy3).symm
  · simp only [wHeight] at hw
    rw [div_eq_div_iff (pow_ne_zero 2 hx3) (pow_ne_zero 2 hy3)] at hw
    field_simp
    linarith

lemma WeightedSeparated.injOn_proj_branch {s : Finset Point} (hs : WeightedSeparated s)
    (h3 : ∀ x ∈ s, x 3 ≠ 0) (hy0 : ∀ x ∈ s, x 2 = 0) :
    Set.InjOn proj s := by
  intro x hx y hy hp
  refine hs.injOn_affine h3 hx hy (Prod.ext hp ?_)
  simp [wHeight, hy0 x hx, hy0 y hy]

lemma exists_chartDP2 {F : QuarticForm} {B : ℕ} {x : Point} (h : F.IsHomogeneous 4)
    (hx : x ≠ 0) (hy : x 2 ≠ 0) (hb : BaseSmall B x) (hs : OnDP2 F x) (ho : OffExceptional F x) :
    ∃ e : Perm3, ChartDP2 (rename e F) B (permuteDP2 e x) := by
  obtain ⟨i, hi⟩ := baseVec_ne_zero h hx hs
  let e : Perm3 := Equiv.swap i 2
  have he2 : e.symm 2 = i := by simp [e]
  refine ⟨e, hb.perm e, ?_, by simpa using hy, hs.perm e, ho.perm e⟩
  change permuteDP2 e x (baseIdx 2) ≠ 0
  rw [permuteDP2_base, he2]
  exact hi
/-! ## Vertical fiber bound, 3-variable Nullstellensatz loss, and the `y = 0` branch quartic -/

lemma fiber_sq_card {R : Type} [Field R] [DecidableEq R] (F : QuarticForm)
    (b : Fin 2 → R) {t : Finset ((Fin 2 → R) × R)}
    (ht : ∀ p ∈ t, p.1 = b ∧ p.2 ^ 2 = qValue F ![b 0, b 1, 1]) :
    #t ≤ 2 := by
  let P : Polynomial R := Polynomial.X ^ 2 - Polynomial.C (qValue F ![b 0, b 1, 1])
  have hP_deg : P.natDegree = 2 := Polynomial.natDegree_X_pow_sub_C
  have hP_ne : P ≠ 0 := by
    intro hz
    rw [hz, Polynomial.natDegree_zero] at hP_deg
    omega
  have hinj : Set.InjOn Prod.snd (t : Set ((Fin 2 → R) × R)) := by
    intro p₁ hp₁ p₂ hp₂ he
    exact Prod.ext ((ht p₁ hp₁).1.trans (ht p₂ hp₂).1.symm) he
  rw [← card_image_of_injOn hinj]
  refine (Polynomial.card_le_degree_of_subset_roots (p := P) fun y hy => ?_).trans hP_deg.le
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hy
  rw [Polynomial.mem_roots hP_ne, Polynomial.IsRoot]
  simp [P, (ht p hp).2]

lemma choose_lifts_dp2 {F : QuarticForm} (h : F.IsHomogeneous 4)
    {s : Finset Point} (hs : WeightedSeparated s)
    (hchart : ∀ x ∈ s, x 3 ≠ 0 ∧ OnDP2 F x) :
    ∃ r : Finset Point, r ⊆ s ∧ Set.InjOn proj r ∧ #s ≤ 2 * #r := by
  obtain ⟨r, hr, hp, he⟩ := exists_subset_injOn_image_eq_of_surjOn (f := proj)
    (s : Set Point) (s.image proj) (by rw [coe_image]; exact Set.surjOn_image _ _)
  refine ⟨r, hr, hp, ?_⟩
  let φ (x : Point) : Plane × ℚ := (proj x, wHeight x ℚ)
  have hinj : Set.InjOn φ s := hs.injOn_affine (fun x hx => (hchart x hx).1)
  rw [← card_image_of_injOn hp, he, ← card_image_of_injOn hinj]
  have hmap : (s.image φ).image Prod.fst = s.image proj := by
    ext b
    simp [φ]
  rw [← hmap]
  apply card_le_mul_card_image
  intro b _
  refine fiber_sq_card F b fun p hp => ?_
  obtain ⟨hmem, hfst⟩ := mem_filter.mp hp
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hmem
  refine ⟨hfst, ?_⟩
  have hq := onDP2_frame h (hchart x hx).2 ℚ
  rw [baseFrame_rat x (hchart x hx).1] at hq
  simpa [φ, ← hfst] using hq

/-- Embed `Fin 3` into the first three slots `(0, 1, 2)` of `Fin 4` for `UnitBox` transfer. -/
private def slot3 : Fin 3 → Fin 4 := ![0, 1, 2]

/-- Unit polydisc in `ℚ³` at a place `v`. -/
def UnitBox3 (v : Place ℚ) (u : Fin 3 → ℚ) : Prop :=
  ∀ j : Fin 3, v.abv (u j) ≤ 1

/-- Uniform Nullstellensatz lower bound for the three partial derivatives of a smooth
plane quartic on the unit sphere at every place of `ℚ`. -/
structure LossDP2 (F : QuarticForm) where
  e : Place ℚ → ℝ
  light : Light e
  nonneg : ∀ v, 0 ≤ e v
  bound : ∀ (v : Place ℚ) (u : Fin 3 → ℚ), UnitBox3 v u → (∃ i : Fin 3, v.abv (u i) = 1) →
    ∃ j : Fin 3, exp (-e v) ≤ v.abv (qValue (pderiv j F) u)

private lemma alg_eval3 (p : QuarticForm) {L : Type} [Field L] [CharZero L] (u : Fin 3 → L) :
    aeval u (MvPolynomial.map (Int.castRingHom ℚ) p) = qValue p u := by
  unfold qValue
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p r hp hr => simp only [map_add, hp, hr]
  | mul_X p i hp => simp only [map_mul, map_X, aeval_X, eval_X, hp]

private def partials3 (F : QuarticForm) (j : Fin 3) : RatForm3 :=
  MvPolynomial.map (Int.castRingHom ℚ) (pderiv j F)

private lemma SmoothQuartic.coordinate {F : QuarticForm} (h : SmoothQuartic F) (r : Fin 3) :
    ∃ k : ℕ, (X r : RatForm3) ^ k ∈ Ideal.span (Set.range (partials3 F)) := by
  change X r ∈ (Ideal.span (Set.range (partials3 F))).radical
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := AlgebraicClosure ℚ), mem_vanishingIdeal_iff]
  intro u hu
  have he : u = 0 := by
    refine h u fun j => ?_
    rw [← alg_eval3]
    exact mem_zeroLocus_iff.mp hu _ (Ideal.subset_span (Set.mem_range_self j))
  rw [aeval_X, he]
  rfl

theorem SmoothQuartic.loss {F : QuarticForm} (h : SmoothQuartic F) : Nonempty (LossDP2 F) := by
  choose k hk using h.coordinate
  let g4 : Fin 4 → RatForm := fun j =>
    if hj : j.val < 3 then rename slot3 (partials3 F ⟨j.val, hj⟩) else 0
  have hspan (r : Fin 3) :
      (X (slot3 r) : RatForm) ^ k r ∈ Ideal.span (Set.range g4) := by
    have hr : rename slot3 ((X r : RatForm3) ^ k r) ∈
        Ideal.map (rename slot3) (Ideal.span (Set.range (partials3 F))) :=
      Ideal.mem_map_of_mem _ (hk r)
    rw [Ideal.map_span] at hr
    have hsub : (rename slot3 '' Set.range (partials3 F)) ⊆ Set.range g4 := by
      rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
      refine ⟨slot3 j, ?_⟩
      fin_cases j <;> simp [g4, slot3]
    simpa [map_pow, rename_X] using Ideal.span_mono hsub hr
  choose C hC hc using fun r => ideal_bound g4 (hspan r)
  let e (v : Place ℚ) := ∑ r : Fin 3, |C r v|
  have hl : Light e := light_sum (f := fun r v => |C r v|) (fun r _ => (hC r).abs)
  refine ⟨⟨e, hl, fun _ => sum_nonneg fun _ _ => abs_nonneg _, ?_⟩⟩
  rintro v u hu ⟨r, hr⟩
  let u4 : Vec ℚ := ![u 0, u 1, u 2, 0]
  have hu4 : UnitBox v u4 := by
    intro j
    fin_cases j
    · exact hu 0
    · exact hu 1
    · exact hu 2
    · change v.abv 0 ≤ 1
      rw [map_zero]
      norm_num
  have hcomp : u4 ∘ slot3 = u := by
    ext j
    fin_cases j <;> rfl
  have he : C r v ≤ e v := (le_abs_self _).trans
    (single_le_sum (f := fun i => |C i v|) (fun _ _ => abs_nonneg _) (mem_univ r))
  obtain ⟨j, _, hj⟩ := exists_max_image univ
    (fun i : Fin 3 => v.abv (qValue (pderiv i F) u)) univ_nonempty
  refine ⟨j, ?_⟩
  by_contra! hlt
  let a := (v.abv (qValue (pderiv j F) u) + exp (-e v)) / 2
  have hp : 0 < a := by
    have := v.abv.nonneg (qValue (pderiv j F) u)
    unfold a
    positivity
  have ha : a < exp (-e v) := by unfold a; linarith
  have hh := hc r v u4 hu4 (log a) (fun l => by
    rw [exp_log hp]
    fin_cases l
    · simpa [g4, partials3, eval_rename, hcomp, qValue] using
        (hj 0 (mem_univ _)).trans (by unfold a; linarith)
    · simpa [g4, partials3, eval_rename, hcomp, qValue] using
        (hj 1 (mem_univ _)).trans (by unfold a; linarith)
    · simpa [g4, partials3, eval_rename, hcomp, qValue] using
        (hj 2 (mem_univ _)).trans (by unfold a; linarith)
    · simp [g4, hp.le])
  have hu4_r : v.abv (u4 (slot3 r)) = 1 := by
    rw [show u4 (slot3 r) = (u4 ∘ slot3) r from rfl, hcomp]
    exact hr
  rw [map_pow, eval_X, map_pow, hu4_r, one_pow, one_le_exp_iff] at hh
  have : log a < -e v := (log_lt_iff_lt_exp hp).mpr ha
  linarith

lemma quartic_unitBox_fin_le (F : QuarticForm) (w : FinPlace ℚ)
    {u : Fin 3 → ℚ} (hu : UnitBox3 w.place u) :
    w.abv (qValue F u) ≤ 1 := by
  unfold qValue
  induction F using MvPolynomial.induction_on with
  | C a =>
    simp only [map_C, eval_C, Int.coe_castRingHom]
    exact SquarefreeBoxes.int_le w a
  | add p q hp hq =>
    rw [map_add, map_add]
    exact (FinPlace.isNonarchimedean w _ _).trans (max_le hp hq)
  | mul_X p j hp =>
    rw [map_mul, map_X, map_mul, eval_X, map_mul]
    exact (mul_le_of_le_one_right (w.abv.nonneg _) (hu j)).trans hp

lemma quartic_unitBox_inf_le (F : QuarticForm) (w : NumberField.InfinitePlace ℚ)
    {u : Fin 3 → ℚ} (hu : UnitBox3 (Place.inf w) u) :
    (Place.inf w).abv (qValue F u) ≤ (quarticSumCoeff F : ℝ) ^ 2 := by
  rw [AbcCounting.at_infinity]
  have hu_abs (j : Fin 3) : |(u j : ℝ)| ≤ 1 := by
    have h1 : (Place.inf w).abv (u j) ≤ 1 := hu j
    rwa [AbcCounting.at_infinity] at h1
  conv_lhs =>
    unfold qValue
    rw [F.as_sum, map_sum, map_sum, Rat.cast_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm (m : Fin 3 →₀ ℕ) (_ : m ∈ F.support) :
      |((eval u (MvPolynomial.map (Int.castRingHom ℚ) ((monomial m) (F.coeff m))) : ℚ) : ℝ)| ≤
        ((F.coeff m).natAbs : ℝ) := by
    rw [map_monomial, eval_monomial, Rat.cast_mul, abs_mul, Int.coe_castRingHom,
      Rat.cast_intCast, ← Int.cast_abs, ← Nat.cast_natAbs]
    refine mul_le_of_le_one_right (Nat.cast_nonneg _) ?_
    rw [Finsupp.prod, Rat.cast_prod, Finset.abs_prod]
    calc
      ∏ j ∈ m.support, |(((u j) ^ m j : ℚ) : ℝ)|
          ≤ ∏ _j ∈ m.support, (1 : ℝ) := by
            gcongr with j _
            rw [Rat.cast_pow, abs_pow]
            exact pow_le_one₀ (abs_nonneg _) (hu_abs j)
      _ = 1 := by simp
  calc
    ∑ m ∈ F.support,
        |((eval u (MvPolynomial.map (Int.castRingHom ℚ) ((monomial m) (F.coeff m))) : ℚ) : ℝ)|
        ≤ ∑ m ∈ F.support, ((F.coeff m).natAbs : ℝ) := sum_le_sum hterm
    _ ≤ (quarticSumCoeff F : ℝ) := by
        rw [← Nat.cast_sum]
        exact_mod_cast (show ∑ m ∈ F.support, (F.coeff m).natAbs ≤ quarticSumCoeff F by
          unfold quarticSumCoeff; omega)
    _ ≤ (quarticSumCoeff F : ℝ) ^ 2 := by
        have hc : (1 : ℝ) ≤ quarticSumCoeff F := by exact_mod_cast quarticSumCoeff_pos F
        nlinarith

/-! ## A smooth plane quartic contains no line; bounding the `y = 0` branch locus -/

private lemma coeff_top_mul {R : Type} [CommRing R] {p q : Polynomial R} {a b : ℕ}
    (hp : ∀ k, a < k → p.coeff k = 0) (hq : ∀ k, b < k → q.coeff k = 0) :
    (p * q).coeff (a + b) = p.coeff a * q.coeff b := by
  rw [Polynomial.coeff_mul, Finset.sum_eq_single (a, b)]
  · rintro ⟨i, j⟩ hij hne
    rw [Finset.mem_antidiagonal] at hij
    by_cases hi : a < i
    · simp [hp i hi]
    · have hj : b < j := by
        have hne' : i ≠ a := fun h => hne (Prod.ext h (by omega))
        omega
      simp [hq j hj]
  · simp

private lemma linear_pow_top {R : Type} [CommRing R] (α β : R) (n : ℕ) :
    (∀ k, n < k → ((Polynomial.C α + Polynomial.X * Polynomial.C β) ^ n).coeff k = 0) ∧
      ((Polynomial.C α + Polynomial.X * Polynomial.C β) ^ n).coeff n = β ^ n := by
  have hℓ_le1 : (Polynomial.C α + Polynomial.X * Polynomial.C β).natDegree ≤ 1 := by
    refine (Polynomial.natDegree_add_le _ _).trans
      (max_le (by rw [Polynomial.natDegree_C]; omega) ?_)
    exact Polynomial.natDegree_mul_le.trans
      (by rw [Polynomial.natDegree_C, add_zero]; exact Polynomial.natDegree_X_le)
  induction n with
  | zero =>
    refine ⟨fun k hk => ?_, by simp⟩
    rw [pow_zero, Polynomial.coeff_one]
    exact ite_eq_right hk.ne'
  | succ n ih =>
    let ℓ : Polynomial R := Polynomial.C α + Polynomial.X * Polynomial.C β
    have hℓ_deg : ∀ k, 1 < k → ℓ.coeff k = 0 := fun k hk =>
      Polynomial.coeff_eq_zero_of_natDegree_lt (hℓ_le1.trans_lt hk)
    have hℓ_one : ℓ.coeff 1 = β := by simp [ℓ]
    refine ⟨fun k hk => ?_, ?_⟩
    · have hd : (ℓ ^ (n + 1)).natDegree ≤ n + 1 := by
        refine Polynomial.natDegree_pow_le.trans ?_
        have hmul := Nat.mul_le_mul_left (n + 1) hℓ_le1
        dsimp [ℓ]
        omega
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (hd.trans_lt hk)
    · rw [pow_succ, coeff_top_mul ih.1 hℓ_deg, ih.2, hℓ_one, pow_succ]

lemma restrictLine_top_coeff {R : Type} [Field R] {H : Form} {n : ℕ}
    (hH : H.IsHomogeneous n) (u v : Vec R) :
    (restrictLine u v H).coeff n = value H v := by
  conv_lhs => rw [H.as_sum, map_sum]
  conv_rhs => unfold value; rw [H.as_sum, map_sum, map_sum]
  rw [Polynomial.finsetSum_coeff]
  refine sum_congr rfl fun m hm => ?_
  have hdeg : m 0 + m 1 + m 2 + m 3 = n := by
    have hd := hH.degree_eq_sum_deg_support hm
    rw [sum_subset (subset_univ m.support) (fun i _ hi => Finsupp.notMem_support_iff.mp hi),
      Fin.sum_univ_four] at hd
    exact hd.symm
  rw [restrictLine, eval₂Hom_monomial, RingHom.comp_apply, Polynomial.coeff_C_mul,
    Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_four,
    map_monomial, eval_monomial, Int.coe_castRingHom,
    Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_four]
  congr 1
  let ℓ (i : Fin 4) := Polynomial.C (u i) + Polynomial.X * Polynomial.C (v i)
  have h01 := coeff_top_mul (linear_pow_top (u 0) (v 0) (m 0)).1
    (linear_pow_top (u 1) (v 1) (m 1)).1
  have h01_deg : ∀ k, m 0 + m 1 < k → (ℓ 0 ^ m 0 * ℓ 1 ^ m 1).coeff k = 0 := by
    intro k hk
    rw [Polynomial.coeff_mul]
    refine sum_eq_zero fun p hp => ?_
    rw [Finset.mem_antidiagonal] at hp
    by_cases h1 : m 0 < p.1
    · dsimp [ℓ]; rw [(linear_pow_top (u 0) (v 0) (m 0)).1 p.1 h1, zero_mul]
    · dsimp [ℓ]; rw [(linear_pow_top (u 1) (v 1) (m 1)).1 p.2 (by omega), mul_zero]
  have h012 := coeff_top_mul h01_deg (linear_pow_top (u 2) (v 2) (m 2)).1
  have h012_deg : ∀ k, m 0 + m 1 + m 2 < k →
      (ℓ 0 ^ m 0 * ℓ 1 ^ m 1 * ℓ 2 ^ m 2).coeff k = 0 := by
    intro k hk
    rw [Polynomial.coeff_mul]
    refine sum_eq_zero fun p hp => ?_
    rw [Finset.mem_antidiagonal] at hp
    by_cases h1 : m 0 + m 1 < p.1
    · rw [h01_deg p.1 h1, zero_mul]
    · dsimp [ℓ]; rw [(linear_pow_top (u 2) (v 2) (m 2)).1 p.2 (by omega), mul_zero]
  have h0123 := coeff_top_mul h012_deg (linear_pow_top (u 3) (v 3) (m 3)).1
  rw [← hdeg]
  change (ℓ 0 ^ m 0 * ℓ 1 ^ m 1 * ℓ 2 ^ m 2 * ℓ 3 ^ m 3).coeff
    (m 0 + m 1 + m 2 + m 3) = _
  rw [h0123, h012, h01,
    (linear_pow_top (u 0) (v 0) (m 0)).2,
    (linear_pow_top (u 1) (v 1) (m 1)).2,
    (linear_pow_top (u 2) (v 2) (m 2)).2,
    (linear_pow_top (u 3) (v 3) (m 3)).2]

lemma smoothQuartic_no_line {F : QuarticForm} (h : F.IsHomogeneous 4) (hs : SmoothQuartic F)
    {u v : Vec ℚ} (hu3 : u 3 = 1) (hv2 : v 2 = 0) (hv3 : v 3 = 0)
    (hvnz : v 0 ≠ 0 ∨ v 1 ≠ 0) :
    restrictLine u v (liftQuartic F) ≠ 0 := by
  intro hzero
  let K := AlgebraicClosure ℚ
  let φ : ℚ →+* K := algebraMap ℚ K
  let uK : Vec K := φ ∘ u
  let vK : Vec K := φ ∘ v
  have hzeroK : restrictLine uK vK (liftQuartic F) = 0 := by
    rw [← map_line u v φ (liftQuartic F), hzero, Polynomial.map_zero]
  have hval0 (t : K) : value (liftQuartic F) (along uK vK t) = 0 := by
    rw [← line_value, hzeroK, Polynomial.eval_zero]
  let L (j : Fin 3) : Polynomial K := restrictLine uK vK (liftQuartic (pderiv j F))
  have hderiv : Polynomial.derivative (restrictLine uK vK (liftQuartic F)) =
      L 0 * Polynomial.C (vK 0) + L 1 * Polynomial.C (vK 1) := by
    rw [line_derivative, Fin.sum_univ_four,
      show pderiv 0 (liftQuartic F) = liftQuartic (pderiv 0 F) from pderiv_liftQuartic_base F 0,
      show pderiv 1 (liftQuartic F) = liftQuartic (pderiv 1 F) from pderiv_liftQuartic_base F 1,
      pderiv_liftQuartic_two]
    have hvK2 : vK 2 = 0 := by simp [vK, hv2]
    have hvK3 : vK 3 = 0 := by simp [vK, hv3]
    simp [L, hvK2, hvK3]
  rw [hzeroK, Polynomial.derivative_zero] at hderiv
  have hrel1 : Polynomial.C (vK 0) * L 0 + Polynomial.C (vK 1) * L 1 = 0 := by
    linear_combination -hderiv
  let w0 : K := if v 0 ≠ 0 then 0 else 1
  let w1 : K := if v 0 ≠ 0 then 1 else 0
  have hdet : vK 0 * w1 - vK 1 * w0 ≠ 0 := by
    by_cases hv0 : v 0 ≠ 0
    · simp [w0, w1, vK, hv0]
    · have hv1 : v 1 ≠ 0 := hvnz.resolve_left hv0
      push Not at hv0
      simp [w0, w1, hv0, vK, hv1]
  let P : Polynomial K := Polynomial.C w0 * L 0 + Polynomial.C w1 * L 1
  have kill_point (z : Vec K) (hz_ne : z 0 ≠ 0 ∨ z 1 ≠ 0 ∨ z 3 ≠ 0)
      (he1 : vK 0 * qValue (pderiv 0 F) (fun i => z (baseIdx i)) +
        vK 1 * qValue (pderiv 1 F) (fun i => z (baseIdx i)) = 0)
      (he2 : w0 * qValue (pderiv 0 F) (fun i => z (baseIdx i)) +
        w1 * qValue (pderiv 1 F) (fun i => z (baseIdx i)) = 0)
      (he3 : uK 0 * qValue (pderiv 0 F) (fun i => z (baseIdx i)) +
        uK 1 * qValue (pderiv 1 F) (fun i => z (baseIdx i)) +
          qValue (pderiv 2 F) (fun i => z (baseIdx i)) = 0) : False := by
    let g0 := qValue (pderiv 0 F) (fun i => z (baseIdx i))
    let g1 := qValue (pderiv 1 F) (fun i => z (baseIdx i))
    let g2 := qValue (pderiv 2 F) (fun i => z (baseIdx i))
    have hg0 : g0 = 0 := by
      apply mul_left_cancel₀ hdet
      linear_combination w1 * he1 - vK 1 * he2
    have hg1 : g1 = 0 := by
      apply mul_left_cancel₀ hdet
      linear_combination -w0 * he1 + vK 0 * he2
    have hg2 : g2 = 0 := by
      change uK 0 * g0 + uK 1 * g1 + g2 = 0 at he3
      linear_combination he3 - uK 0 * hg0 - uK 1 * hg1
    have huz : (fun i : Fin 3 => z (baseIdx i)) = 0 := hs _ fun j => by
      fin_cases j
      · exact hg0
      · exact hg1
      · exact hg2
    rcases hz_ne with h0 | h1 | h3
    · exact h0 (congrFun huz 0)
    · exact h1 (congrFun huz 1)
    · exact h3 (congrFun huz 2)
  have heuler_poly (t : K) :
      uK 0 * (L 0).eval t + uK 1 * (L 1).eval t + (L 2).eval t = 0 := by
    have he := euler_quartic_val h (fun i => along uK vK t (baseIdx i))
    have hfz : qValue F (fun i => along uK vK t (baseIdx i)) = 0 := by
      rw [← value_liftQuartic]
      exact hval0 t
    rw [hfz, mul_zero, Fin.sum_univ_three] at he
    have hL (j : Fin 3) : (L j).eval t =
        qValue (pderiv j F) (fun i => along uK vK t (baseIdx i)) := by
      rw [← value_liftQuartic, ← line_value]
    rw [hL 0, hL 1, hL 2]
    have hv_t := congrArg (Polynomial.eval t) hrel1
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_zero, hL 0, hL 1] at hv_t
    have halong0 : along uK vK t (baseIdx 0) = uK 0 + t * vK 0 := rfl
    have halong1 : along uK vK t (baseIdx 1) = uK 1 + t * vK 1 := rfl
    have halong3 : along uK vK t (baseIdx 2) = 1 := by
      change uK 3 + t * vK 3 = 1
      simp [uK, vK, hu3, hv3]
    rw [halong0, halong1, halong3, one_mul] at he
    linear_combination he - t * hv_t
  by_cases hdegP : 0 < P.natDegree
  · have hdegP' : 0 < P.degree := Polynomial.natDegree_pos_iff_degree_pos.mp hdegP
    obtain ⟨α, hα⟩ := IsAlgClosed.exists_root P hdegP'.ne'
    rw [Polynomial.IsRoot] at hα
    let z := along uK vK α
    have hL (j : Fin 3) : (L j).eval α =
        qValue (pderiv j F) (fun i => z (baseIdx i)) := by
      rw [← value_liftQuartic, ← line_value]
    have hv_α := congrArg (Polynomial.eval α) hrel1
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_zero, hL 0, hL 1] at hv_α
    simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      hL 0, hL 1] at hα
    have heu_α := heuler_poly α
    rw [hL 0, hL 1, hL 2] at heu_α
    have hz3 : z 3 ≠ 0 := by simp [z, along, uK, vK, hu3, hv3]
    exact kill_point z (Or.inr (Or.inr hz3)) hv_α hα heu_α
  · have hdeg0 : P.natDegree = 0 := by omega
    have htop (j : Fin 3) :
        (L j).coeff 3 = qValue (pderiv j F) (fun i => vK (baseIdx i)) := by
      have hh3 : (liftQuartic (pderiv j F)).IsHomogeneous 3 :=
        (h.pderiv (i := j)).rename_isHomogeneous
      rw [restrictLine_top_coeff hh3, value_liftQuartic]
    have hP3 : P.coeff 3 = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    simp only [P, Polynomial.coeff_add, Polynomial.coeff_C_mul, htop 0, htop 1] at hP3
    have hv3_c := congrArg (fun Q => Q.coeff 3) hrel1
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_zero,
      htop 0, htop 1] at hv3_c
    have hsum_poly : Polynomial.C (uK 0) * L 0 + Polynomial.C (uK 1) * L 1 + L 2 = 0 := by
      apply Polynomial.funext
      intro t
      simpa using heuler_poly t
    have heu3_c := congrArg (fun Q => Q.coeff 3) hsum_poly
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_zero,
      htop 0, htop 1, htop 2] at heu3_c
    have hvK_ne : vK 0 ≠ 0 ∨ vK 1 ≠ 0 ∨ vK 3 ≠ 0 := by
      rcases hvnz with h0 | h1
      · exact Or.inl (by simp [vK, h0])
      · exact Or.inr (Or.inl (by simp [vK, h1]))
    exact kill_point vK hvK_ne hv3_c hP3 heu3_c

private lemma branch_collinear_card {F : QuarticForm} (h : F.IsHomogeneous 4)
    (hs : SmoothQuartic F) {s : Finset Point}
    (hpts : ∀ x ∈ s, x 3 ≠ 0 ∧ eval (baseVec x) F = 0)
    (hin : Set.InjOn proj s)
    (hmin : ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, minor (zeroTwo x) (zeroTwo y) (zeroTwo z) 0 1 = 0) :
    #s ≤ 4 := by
  by_cases hc : #s ≤ 1
  · omega
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (lt_of_not_ge hc)
  let ux := frame (zeroTwo x) ℚ
  let uy := frame (zeroTwo y) ℚ
  let v : Vec ℚ := uy - ux
  have hproj_ne : proj x ≠ proj y := fun e => hxy (hin hx hy e)
  have hvnz : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra! hh
    apply hproj_ne
    ext j
    fin_cases j
    · have h0 : uy 0 = ux 0 := sub_eq_zero.mp hh.1
      simpa [proj, ux, uy, frame, zeroTwo] using h0.symm
    · have h1 : uy 1 = ux 1 := sub_eq_zero.mp hh.2
      simpa [proj, ux, uy, frame, zeroTwo] using h1.symm
  have hux3 : ux 3 = 1 := frame_last (zeroTwo x) ℚ (by exact_mod_cast (hpts x hx).1)
  have huy3 : uy 3 = 1 := frame_last (zeroTwo y) ℚ (by exact_mod_cast (hpts y hy).1)
  have hv2 : v 2 = 0 := by simp [v, ux, uy, frame, zeroTwo]
  have hv3 : v 3 = 0 := by simp [v, hux3, huy3]
  have hne_poly : restrictLine ux v (liftQuartic F) ≠ 0 :=
    smoothQuartic_no_line h hs hux3 hv2 hv3 hvnz
  obtain ⟨j0, hj0⟩ : ∃ j0 : Fin 2, v (ax j0) ≠ 0 := by
    rcases hvnz with h0 | h1
    · exact ⟨0, h0⟩
    · exact ⟨1, h1⟩
  let t (z : Point) : ℚ := (frame (zeroTwo z) ℚ (ax j0) - ux (ax j0)) / v (ax j0)
  have ht (z : Point) (hz : z ∈ s) : frame (zeroTwo z) ℚ = along ux v (t z) := by
    have hp_par := parallel (x := zeroTwo x) (y := zeroTwo y) (z := zeroTwo z)
      (hpts x hx).1 (hpts y hy).1 (hpts z hz).1 (hmin x hx y hy z hz)
    ext k
    fin_cases k
    · unfold t
      rw [along, ← sub_eq_iff_eq_add', div_mul_eq_mul_div, eq_div_iff hj0]
      change (frame (zeroTwo z) ℚ 0 - ux 0) * v (ax j0) =
        (frame (zeroTwo z) ℚ (ax j0) - ux (ax j0)) * (uy 0 - ux 0)
      fin_cases j0
      · change (frame (zeroTwo z) ℚ 0 - ux 0) * (uy 0 - ux 0) =
          (frame (zeroTwo z) ℚ 0 - ux 0) * (uy 0 - ux 0)
        rfl
      · change (frame (zeroTwo z) ℚ 0 - frame (zeroTwo x) ℚ 0) *
            (frame (zeroTwo y) ℚ 1 - frame (zeroTwo x) ℚ 1) =
          (frame (zeroTwo z) ℚ 1 - frame (zeroTwo x) ℚ 1) *
            (frame (zeroTwo y) ℚ 0 - frame (zeroTwo x) ℚ 0)
        linarith
    · unfold t
      rw [along, ← sub_eq_iff_eq_add', div_mul_eq_mul_div, eq_div_iff hj0]
      change (frame (zeroTwo z) ℚ 1 - ux 1) * v (ax j0) =
        (frame (zeroTwo z) ℚ (ax j0) - ux (ax j0)) * (uy 1 - ux 1)
      fin_cases j0
      · change (frame (zeroTwo z) ℚ 1 - frame (zeroTwo x) ℚ 1) *
            (frame (zeroTwo y) ℚ 0 - frame (zeroTwo x) ℚ 0) =
          (frame (zeroTwo z) ℚ 0 - frame (zeroTwo x) ℚ 0) *
            (frame (zeroTwo y) ℚ 1 - frame (zeroTwo x) ℚ 1)
        linarith
      · change (frame (zeroTwo z) ℚ 1 - ux 1) * (uy 1 - ux 1) =
          (frame (zeroTwo z) ℚ 1 - ux 1) * (uy 1 - ux 1)
        rfl
    · simp [along, ux, v, hv2, frame, zeroTwo]
    · have hz3 : frame (zeroTwo z) ℚ 3 = 1 :=
        frame_last (zeroTwo z) ℚ (by exact_mod_cast (hpts z hz).1)
      simp [along, hux3, hv3, hz3]
  have hit : Set.InjOn t s := by
    intro a ha b hb hab
    apply hin ha hb
    rw [← zeroTwo_proj a, ← zeroTwo_proj b]
    have hfr : frame (zeroTwo a) ℚ = frame (zeroTwo b) ℚ := by
      rw [ht a ha, ht b hb, hab]
    unfold proj
    rw [hfr]
  rw [← card_image_of_injOn hit]
  have hH4 : (liftQuartic F).IsHomogeneous 4 := h.rename_isHomogeneous
  have hdeg : (restrictLine ux v (liftQuartic F)).natDegree ≤ 4 :=
    (line_degree (liftQuartic F) ux v).trans hH4.totalDegree_le
  refine (Polynomial.card_le_degree_of_subset_roots fun r hr => ?_).trans hdeg
  obtain ⟨z, hz, rfl⟩ := mem_image.mp hr
  rw [Polynomial.mem_roots hne_poly, Polynomial.IsRoot, line_value, ← ht z hz]
  rw [value, cast_scale hH4, eval_zeroTwo_liftQuartic,
    (hpts z hz).2, Int.cast_zero, mul_zero]

private lemma slice_liftQuartic_deg {R : Type} [Field R] {F : QuarticForm}
    (h : F.IsHomogeneous 4) :
    (slice (0 : R) (liftQuartic F)).totalDegree ≤ 4 := by
  rw [liftQuartic, F.as_sum, map_sum, map_sum]
  refine totalDegree_finsetSum_le fun m hm => ?_
  have hdeg : m 0 + m 1 + m 2 = 4 := by
    have hd := h.degree_eq_sum_deg_support hm
    rw [sum_subset (subset_univ m.support) (fun i _ hi => Finsupp.notMem_support_iff.mp hi),
      Fin.sum_univ_three] at hd
    exact hd.symm
  rw [rename_monomial]
  simp only [slice, eval₂Hom_monomial, RingHom.comp_apply]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  rw [Finsupp.prod_mapDomain_index (by simp) (fun _ a b => pow_add _ a b),
    Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_three]
  have h0 : (![X 0, X 1, C (0 : R), 1] : Fin 4 → MvPolynomial (Fin 2) R) (baseIdx 0) = X 0 := rfl
  have h1 : (![X 0, X 1, C (0 : R), 1] : Fin 4 → MvPolynomial (Fin 2) R) (baseIdx 1) = X 1 := rfl
  have h2 : (![X 0, X 1, C (0 : R), 1] : Fin 4 → MvPolynomial (Fin 2) R) (baseIdx 2) = 1 := rfl
  rw [h0, h1, h2, one_pow, mul_one]
  refine (totalDegree_mul _ _).trans ?_
  refine (Nat.add_le_add (totalDegree_pow _ _) (totalDegree_pow _ _)).trans ?_
  rw [totalDegree_X, totalDegree_X, mul_one, mul_one]
  omega

private lemma branch_few {F : QuarticForm} (h : F.IsHomogeneous 4) (hs : SmoothQuartic F)
    (K : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ s : Finset Point, Set.InjOn proj s →
      (∀ x ∈ s, BaseSmall (X ^ K) x ∧ x 3 ≠ 0 ∧ eval (baseVec x) F = 0) →
        #s < 3 * X ^ (K + 3) := by
  let H := liftQuartic F
  have hH : H.IsHomogeneous 4 := h.rename_isHomogeneous
  let kCost : ℕ := max (K + cost K (pderiv 0 H)) (K + cost K (pderiv 1 H))
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop (kCost + 1),
    prime_supply (K + 1), eventually_ge_atTop (32 * (kCost + 1) + 1)]
      with X hX hk hh hbig s hin hpts
  obtain ⟨t, ht, hq, hcov⟩ := cover (K := K) (k := kCost) hX hk hh
  let s_dir (i : Fin 2) := s.filter fun x => part H (ax i) (zeroTwo x) ≠ 0
  have hcover_dir : s ⊆ s_dir 0 ∪ s_dir 1 := by
    intro x hx
    by_contra hnot
    simp only [mem_union, s_dir, mem_filter, hx, true_and, not_or, Classical.not_not] at hnot
    have hp0 : eval (baseVec x) (pderiv 0 F) = 0 := by
      simpa [H, ax] using (part_zeroTwo_liftQuartic_base F 0 x).symm.trans hnot.1
    have hp1 : eval (baseVec x) (pderiv 1 F) = 0 := by
      simpa [H, ax] using (part_zeroTwo_liftQuartic_base F 1 x).symm.trans hnot.2
    have heu := euler_quartic_val h (Int.castRingHom ℚ ∘ baseVec x)
    have hF0 : qValue F (Int.castRingHom ℚ ∘ baseVec x) = 0 := by
      rw [qValue, ← map_eval, (hpts x hx).2.2, map_zero]
    have hq0 : qValue (pderiv 0 F) (Int.castRingHom ℚ ∘ baseVec x) = 0 := by
      rw [qValue, ← map_eval, hp0, map_zero]
    have hq1 : qValue (pderiv 1 F) (Int.castRingHom ℚ ∘ baseVec x) = 0 := by
      rw [qValue, ← map_eval, hp1, map_zero]
    rw [Fin.sum_univ_three, hq0, hq1, hF0, mul_zero, mul_zero, add_zero, zero_add, mul_zero] at heu
    have hx3q : (Int.castRingHom ℚ ∘ baseVec x) 2 ≠ 0 := by
      change (x 3 : ℚ) ≠ 0
      exact_mod_cast (hpts x hx).2.1
    have hq2 := (mul_eq_zero.mp heu).resolve_left hx3q
    have hp2 : eval (baseVec x) (pderiv 2 F) = 0 := by
      rw [qValue, ← map_eval] at hq2
      exact Int.cast_injective (α := ℚ) (by simpa using hq2)
    let ιK := Int.castRingHom (AlgebraicClosure ℚ)
    have hall : ιK ∘ baseVec x = 0 := hs _ fun j => by
      rw [qValue, ← map_eval]
      fin_cases j <;> simp [hp0, hp1, hp2]
    have hbv2 : baseVec x 2 = 0 :=
      Int.cast_injective (α := AlgebraicClosure ℚ) (by simpa using congrFun hall 2)
    exact (hpts x hx).2.1 hbv2
  have bound_dir (i : Fin 2) : #(s_dir i) ≤ (kCost + 1) * (16 * X ^ (K + 2)) := by
    let f (q : ℕ) := (s_dir i).filter fun x =>
      ¬ (q : ℤ) ∣ x 3 * part H (ax i) (zeroTwo x)
    have hsub : s_dir i ⊆ t.biUnion f := by
      intro x hx
      obtain ⟨hxs, hpart⟩ := mem_filter.mp hx
      have hsm : Small (X ^ K) (zeroTwo x) := zeroTwo_small (hpts x hxs).1
      have hcost_i : K + cost K (pderiv (ax i) H) ≤ kCost := by
        fin_cases i
        · exact le_max_left _ _
        · exact le_max_right _ _
      have habs : (x 3 * part H (ax i) (zeroTwo x)).natAbs ≤ X ^ kCost := by
        rw [Int.natAbs_mul]
        refine (Nat.mul_le_mul (hsm 3) (eval_bound hX hsm (pderiv (ax i) H))).trans ?_
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by omega) hcost_i
      obtain ⟨q, hqt, hnd⟩ := hcov _ (mul_ne_zero (hpts x hxs).2.1 hpart) habs
      exact mem_biUnion.mpr ⟨q, hqt, mem_filter.mpr ⟨hx, hnd⟩⟩
    rw [← ht]
    refine (card_le_card hsub).trans (card_biUnion_le_card_mul t f _ fun q hqt => ?_)
    obtain ⟨hp, hql, hqr⟩ := hq q hqt
    let _ : Fact q.Prime := ⟨hp⟩
    refine le_trans ?_ (Nat.mul_le_mul_left 16 hqr)
    by_cases hfe : f q = ∅
    · simp [hfe]
    obtain ⟨x0, hx0⟩ := nonempty_iff_ne_empty.mpr hfe
    let P : MvPolynomial (Fin 2) (ZMod q) := slice (0 : ZMod q) H
    have hmod_x (x : Point) (hx : x ∈ f q) :
        (x 3 : ZMod q) ≠ 0 ∧ (part H (ax i) (zeroTwo x) : ZMod q) ≠ 0 := by
      have hnd := (mem_filter.mp hx).2
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_mul] at hnd
      exact ⟨left_ne_zero_of_mul hnd, right_ne_zero_of_mul hnd⟩
    have hP_ne : P ≠ 0 := by
      intro hPz
      obtain ⟨hx03, hx0p⟩ := hmod_x x0 hx0
      have hdv := derivative_value (zeroTwo x0) H hH hx03 i
      have hfr2 : frame (zeroTwo x0) (ZMod q) 2 = 0 := by simp [frame, zeroTwo]
      rw [hfr2, show slice (0 : ZMod q) H = P from rfl, hPz, map_zero, map_zero, mul_zero] at hdv
      exact hx0p hdv
    have himg : #((f q).image fun x => planeImage x (ZMod q)) ≤ 4 * q := by
      refine le_trans ?_ ((field_zeros hP_ne).trans
        (Nat.mul_le_mul_right q (slice_liftQuartic_deg h)))
      refine card_le_card fun b hb => ?_
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
      have hys : y ∈ s := (mem_filter.mp (mem_filter.mp hy).1).1
      obtain ⟨hy3, _⟩ := hmod_x y hy
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rw [← zeroTwo_planeImage y (ZMod q)]
      have hfr2 : frame (zeroTwo y) (ZMod q) 2 = 0 := by simp [frame, zeroTwo]
      have hsv := slice_value (zeroTwo y) H hy3
      rw [hfr2, cast_scale hH, eval_zeroTwo_liftQuartic, (hpts y hys).2.2,
        Int.cast_zero, mul_zero] at hsv
      exact hsv
    rw [show 16 * q = 4 * (4 * q) by ring]
    refine le_trans ?_ (Nat.mul_le_mul_left 4 himg)
    apply card_le_mul_card_image
    intro b _
    let C_b := (f q).filter fun x => planeImage x (ZMod q) = b
    have hsub_s : C_b ⊆ s := fun x hx =>
      (mem_filter.mp (mem_filter.mp (mem_filter.mp hx).1).1).1
    refine branch_collinear_card h hs
      (fun x hx => ⟨(hpts x (hsub_s hx)).2.1, (hpts x (hsub_s hx)).2.2⟩)
      (hin.mono hsub_s) fun x hx y hy z hz => ?_
    obtain ⟨hx3, hxp⟩ := hmod_x x (mem_filter.mp hx).1
    obtain ⟨hy3, _⟩ := hmod_x y (mem_filter.mp hy).1
    obtain ⟨hz3, _⟩ := hmod_x z (mem_filter.mp hz).1
    have hbx := (mem_filter.mp hx).2
    have hby := (mem_filter.mp hy).2
    have hbz := (mem_filter.mp hz).2
    obtain ⟨v, hv⟩ := difference (x := zeroTwo x) (y := zeroTwo y) hx3 hy3
      (zeroTwo_frame_eq_of_planeImage hx3 hy3 (hbx.trans hby.symm))
    obtain ⟨u, hu⟩ := difference (x := zeroTwo x) (y := zeroTwo z) hx3 hz3
      (zeroTwo_frame_eq_of_planeImage hx3 hz3 (hbx.trans hbz.symm))
    have hq_ne : (q : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hv3 : v 3 = 0 := (mul_eq_zero.mp ((hv 3).symm.trans
      (sub_eq_zero.mpr (mul_comm _ _)))).resolve_left hq_ne
    have hu3 : u 3 = 0 := (mul_eq_zero.mp ((hu 3).symm.trans
      (sub_eq_zero.mpr (mul_comm _ _)))).resolve_left hq_ne
    have hjv := jet_mod (x := zeroTwo x) (y := zeroTwo y) hH
      (by dsimp [H]; rw [eval_zeroTwo_liftQuartic, (hpts x (hsub_s hx)).2.2])
      (by dsimp [H]; rw [eval_zeroTwo_liftQuartic, (hpts y (hsub_s hy)).2.2]) hy3 hv
    have hju := jet_mod (x := zeroTwo x) (y := zeroTwo z) hH
      (by dsimp [H]; rw [eval_zeroTwo_liftQuartic, (hpts x (hsub_s hx)).2.2])
      (by dsimp [H]; rw [eval_zeroTwo_liftQuartic, (hpts z (hsub_s hz)).2.2]) hz3 hu
    have hp2_0 : part H 2 (zeroTwo x) = 0 := by simp [part, H, pderiv_liftQuartic_two]
    simp only [jet, Fin.sum_univ_four, hv3, hu3, hp2_0, mul_zero, zero_mul, add_zero,
      Int.cast_add, Int.cast_mul] at hjv hju
    have hdet_mod : (q : ℤ) ∣ v 0 * u 1 - u 0 * v 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_mul, Int.cast_mul]
      fin_cases i
      · apply mul_left_cancel₀ hxp
        change (part H 0 (zeroTwo x) : ZMod q) * ((v 0 : ZMod q) * (u 1 : ZMod q) -
          (u 0 : ZMod q) * (v 1 : ZMod q)) = _
        linear_combination (u 1 : ZMod q) * hjv - (v 1 : ZMod q) * hju
      · apply mul_left_cancel₀ hxp
        change (part H 1 (zeroTwo x) : ZMod q) * ((v 0 : ZMod q) * (u 1 : ZMod q) -
          (u 0 : ZMod q) * (v 1 : ZMod q)) = _
        linear_combination (v 0 : ZMod q) * hju - (u 0 : ZMod q) * hjv
    exact minor_zero (x := zeroTwo x) (y := zeroTwo y) (z := zeroTwo z)
      hql hx3 (zeroTwo_small (hpts x (hsub_s hx)).1)
      (zeroTwo_small (hpts y (hsub_s hy)).1) (zeroTwo_small (hpts z (hsub_s hz)).1)
      hv hu hdet_mod
  calc
    #s ≤ #(s_dir 0 ∪ s_dir 1) := card_le_card hcover_dir
    _ ≤ #(s_dir 0) + #(s_dir 1) := card_union_le _ _
    _ ≤ (kCost + 1) * (16 * X ^ (K + 2)) + (kCost + 1) * (16 * X ^ (K + 2)) :=
        Nat.add_le_add (bound_dir 0) (bound_dir 1)
    _ = 32 * (kCost + 1) * X ^ (K + 2) := by ring
    _ < X * X ^ (K + 2) := by
        refine Nat.mul_lt_mul_of_pos_right (by omega) ?_
        positivity
    _ = 1 * X ^ (K + 3) := by rw [one_mul, pow_succ' X (K + 2)]
    _ ≤ 3 * X ^ (K + 3) := Nat.mul_le_mul_right (X ^ (K + 3)) (by decide)

theorem branch_locus_bound {F : QuarticForm} (h : F.IsHomogeneous 4)
    (hs : SmoothQuartic F) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℕ, 0 < B → ∀ s : Finset Point, WeightedSeparated s →
      (∀ x ∈ s, x ≠ 0 ∧ x 2 = 0 ∧ BaseSmall B x ∧ OnDP2 F x) →
        (#s : ℝ) ≤ C * (B : ℝ) ^ (1 + ε) := by
  obtain ⟨K, hK_gt⟩ := exists_nat_gt (3 / ε)
  have hK_pos : 0 < K := by
    have : (0 : ℝ) < K := (by positivity : (0 : ℝ) < 3 / ε).trans hK_gt
    exact_mod_cast this
  have hK_exp : ((K + 3 : ℕ) : ℝ) ≤ (1 + ε) * K := by
    have he := (div_lt_iff₀ hε).mp hK_gt
    push_cast
    linarith
  have chart_b (G : QuarticForm) (hG : G.IsHomogeneous 4) (hsG : SmoothQuartic G) :
      ∃ C : ℝ, 0 < C ∧ ∀ B : ℕ, 0 < B → ∀ s : Finset Point, Set.InjOn proj s →
        (∀ x ∈ s, BaseSmall B x ∧ x 3 ≠ 0 ∧ eval (baseVec x) G = 0) →
          (#s : ℝ) ≤ C * (B : ℝ) ^ (1 + ε) := by
    obtain ⟨X₀, h₀⟩ := eventually_atTop.1 (branch_few hG hsG K)
    refine ⟨3 * ((X₀ : ℝ) + 2) ^ (K + 3), by positivity, ?_⟩
    intro B hB s hin hpts
    let R := (B : ℝ) ^ ((K : ℝ)⁻¹)
    have hb : (1 : ℝ) ≤ B := by exact_mod_cast hB
    have hr : 1 ≤ R := one_le_rpow hb (by positivity)
    let X := X₀ + ⌈R⌉₊
    have hb' : B ≤ X ^ K := by
      have hX : R ≤ (X : ℝ) := (Nat.le_ceil R).trans (Nat.cast_le.mpr (Nat.le_add_left _ _))
      have hu := pow_le_pow_left₀ (by linarith : 0 ≤ R) hX K
      rw [show R ^ K = B from rpow_inv_natCast_pow (Nat.cast_nonneg _) hK_pos.ne',
        ← Nat.cast_pow] at hu
      exact_mod_cast hu
    have hX : (X : ℝ) ≤ ((X₀ : ℝ) + 2) * R := by
      unfold X
      rw [Nat.cast_add]
      linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ R),
        mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ) X₀)]
    have hh : (#s : ℝ) ≤ 3 * (X : ℝ) ^ (K + 3) := by
      have hnat : #s ≤ 3 * X ^ (K + 3) :=
        (h₀ X (Nat.le_add_right _ _) s hin fun x hx =>
          ⟨fun i => ((hpts x hx).1 i).trans hb', (hpts x hx).2.1, (hpts x hx).2.2⟩).le
      exact_mod_cast hnat
    refine hh.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hX _)
      (by norm_num : (0 : ℝ) ≤ 3)).trans ?_)
    rw [mul_pow, ← mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold R
    rw [← rpow_mul_natCast (Nat.cast_nonneg _)]
    exact rpow_le_rpow_of_exponent_le hb
      ((inv_mul_le_iff₀ (by positivity : (0 : ℝ) < K)).mpr (by rwa [mul_comm (K : ℝ)]))
  choose C hC hc using fun e : Perm3 => chart_b (rename e F) h.rename_isHomogeneous (hs.perm e)
  refine ⟨∑ e : Perm3, C e, sum_pos (fun e _ => hC e) univ_nonempty, ?_⟩
  intro B hB s hsep hpts
  let t (e : Perm3) := s.filter fun x => (permuteDP2 e x) 3 ≠ 0
  have hcov : s ⊆ univ.biUnion t := by
    intro x hx
    obtain ⟨hx_ne, _, _, hsurf⟩ := hpts x hx
    obtain ⟨i, hi⟩ := baseVec_ne_zero h hx_ne hsurf
    let e : Perm3 := Equiv.swap i 2
    refine mem_biUnion.mpr ⟨e, mem_univ _, mem_filter.mpr ⟨hx, ?_⟩⟩
    change permuteDP2 e x (baseIdx 2) ≠ 0
    rw [permuteDP2_base]
    simpa [e] using hi
  refine (Nat.cast_le.mpr ((card_le_card hcov).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum, sum_mul]
  refine sum_le_sum fun e _ => ?_
  let im := (t e).image (permuteDP2 e)
  have hsep_im : WeightedSeparated im :=
    (show WeightedSeparated (t e) from fun x hx y hy =>
      hsep x (mem_filter.mp hx).1 y (mem_filter.mp hy).1).perm e
  have hin_im : Set.InjOn proj im := by
    refine hsep_im.injOn_proj_branch (fun u hu => ?_) (fun u hu => ?_)
    · obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
      exact (mem_filter.mp hx).2
    · obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
      simpa using (hpts x (mem_filter.mp hx).1).2.1
  have hbound := hc e B hB im hin_im fun u hu => by
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
    obtain ⟨hxs, hx3⟩ := mem_filter.mp hx
    obtain ⟨_, hy0, hsm, hsurf⟩ := hpts x hxs
    refine ⟨hsm.perm e, hx3, ?_⟩
    have hsurf' := hsurf.perm e
    unfold OnDP2 at hsurf'
    rw [permuteDP2_two, hy0] at hsurf'
    simpa using hsurf'.symm
  rwa [card_image_of_injective _ (permuteDP2_injective e)] at hbound

end TruthMines.DelPezzoDegreeTwo
