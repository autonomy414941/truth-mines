module

public import TruthMines.Results.DegenerateErgoregionKillingExtension.ErgoregionBoundaryJets4

/-!
# Positive Local Euclidean Reach, Boundary Killing Jets, and Semiconvex Boundary Graphs

Formalizes Lemmas 4.3, 4.4, and 4.5 of Radu (`arXiv:2609.23872v3`, pages 33–39) for any
rotational extension triple `(H, Z, Φ) ∈ ℱ` (`IsMaximalFamilyExt4 S P ε₀ H Z Φ`, `0 < ε₀`):

1. **Positive Local Euclidean Reach** (Lemma 4.3, `maximal_ext_positive_local_reach`):
   Combining uniform `C¹` complete-orbit bounds on the unit `h`-timelike vector field `Z₃ / ρ`
   with short `T`-orthogonal null geodesic convexity of `H` rules out two-point boundary contact
   for small open Euclidean balls in `h(q₀)`-orthonormal coordinates around any
   `q₀ ∈ ∂H ∩ S.openErgoregion3`, yielding Federer's positive-reach exterior normal-cone
   estimates `(4.14)` and `(4.26)–(4.27)`.
2. **Uniform `C¹` Bounds on `Z` and on its Covariant Killing `1`-Jet, Spacelike Exterior Normals,
   and Unique Boundary Limits** (Lemma 4.4, `maximal_ext_boundary_jet_limit`):
   Integrating the 20-component Kostant Killing transport system `∂_i U = M_i U` along exterior
   normal rays yields uniform `C¹` bounds on `Z` and on `killingJetSlice3 S Z = (Z♭, D Z♭)` (so
   `(Z, ∂Z)` is uniformly bounded in `C⁰`) together with `c ≤ ρ ≤ c⁻¹` near compact subsets
   `K ⊆ ∂H ∩ S.openErgoregion3`, strict `h⁻¹`-spacelikeness `h⁻¹(α, α) ≥ c |α|²` for all
   `α ∈ N_H(p)`, and unique boundary jet limits `(Z♭, D Z♭)(p)` whenever `N_H(p)` is not a line.
3. **Local Lipschitz Semiconvex Boundary Graph Representations** (Lemma 4.5,
   `maximal_ext_local_semiconvex_graph_pointed` & `maximal_ext_local_semiconvex_graph_line`):
   Represents `H` near `q₀ ∈ ∂H ∩ S.openErgoregion3` in rotated `h(q₀)`-orthonormal coordinates
   `(x, s) ∈ ℝ² × ℝ` as `{s ≥ v(x)}` (when `N_H(q₀)` admits a separating unit vector, in
   particular when `N_H(q₀)` is a single ray) or `{a(x) ≤ s ≤ b(x)}` with `a(0) = b(0) = 0`
   and `|a(x)| + |b(x)| ≤ C' |x|²` (when `N_H(q₀)` is a line), with Lipschitz semiconvex graphs.
-/

@[expose] public section

noncomputable section

open Filter Finset Function Matrix Metric Set Topology
open scoped ContDiff

namespace TruthMines.DegenerateErgoregionKillingExtension

open RotatingDegenerateVacuumExterior4

/-! ### 3. Local Lipschitz semiconvex boundary graph representations (Radu Lemma 4.5) -/

/-- `2D` Euclidean norm `|x| = √(x₀² + x₁²)` on `Vec2 = Fin 2 → ℝ`. -/
def euclidNorm2 (x : Vec2) : ℝ :=
  Real.sqrt (euclidSqFin 2 x)

/-- `2D` Euclidean dot product `x · y = x₀ y₀ + x₁ y₁` on `Vec2`. -/
def euclidDot2 (x y : Vec2) : ℝ :=
  ∑ a : Fin 2, x a * y a

/-- Open `2D` Euclidean ball `{x : Vec2 | 0 < r ∧ |x - c|² < r²}`. -/
def euclidBall2 (c : Vec2) (r : ℝ) : Set Vec2 :=
  {x : Vec2 | 0 < r ∧ euclidSqFin 2 (x - c) < r ^ 2}

/-- Combine `(x, s) ∈ Vec2 × ℝ` into `(x₀, x₁, s) ∈ Vec3`. -/
def splitVec3 (x : Vec2) (s : ℝ) : Vec3 :=
  ![x 0, x 1, s]

/-- Project `z ∈ Vec3` onto its horizontal coordinates `(z₀, z₁) ∈ Vec2`. -/
def projVec2 (z : Vec3) : Vec2 :=
  ![z 0, z 1]

/-- `3D` Euclidean cross product `u × v` on `Vec3`. -/
def crossVec3 (u v : Vec3) : Vec3 :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

lemma projVec2_splitVec3 (x : Vec2) (s : ℝ) : projVec2 (splitVec3 x s) = x := by
  ext a; fin_cases a <;> rfl

lemma splitVec3_coord2 (x : Vec2) (s : ℝ) : splitVec3 x s 2 = s := rfl

lemma splitVec3_projVec2 (z : Vec3) : splitVec3 (projVec2 z) (z 2) = z := by
  ext i; fin_cases i <;> rfl

lemma splitVec3_zero : splitVec3 0 0 = (0 : Vec3) := by
  ext i; fin_cases i <;> rfl

lemma splitVec3_add (x₁ x₂ : Vec2) (s₁ s₂ : ℝ) :
    splitVec3 x₁ s₁ + splitVec3 x₂ s₂ = splitVec3 (x₁ + x₂) (s₁ + s₂) := by
  ext i; fin_cases i <;> rfl

lemma splitVec3_sub (x₁ x₂ : Vec2) (s₁ s₂ : ℝ) :
    splitVec3 x₁ s₁ - splitVec3 x₂ s₂ = splitVec3 (x₁ - x₂) (s₁ - s₂) := by
  ext i; fin_cases i <;> rfl

lemma splitVec3_smul (t : ℝ) (x : Vec2) (s : ℝ) :
    t • splitVec3 x s = splitVec3 (t • x) (t * s) := by
  ext i; fin_cases i <;> rfl

lemma euclidSq3_splitVec3 (x : Vec2) (s : ℝ) :
    euclidSqFin 3 (splitVec3 x s) = euclidSqFin 2 x + s ^ 2 := by
  unfold euclidSqFin splitVec3
  simp [Fin.sum_univ_three, Fin.sum_univ_two]

lemma euclidDot3_splitVec3 (x y : Vec2) (s t : ℝ) :
    euclidDot3 (splitVec3 x s) (splitVec3 y t) = euclidDot2 x y + s * t := by
  unfold euclidDot3 euclidDot2 splitVec3
  simp [Fin.sum_univ_three, Fin.sum_univ_two]

lemma continuous_splitVec3 : Continuous (fun p : Vec2 × ℝ => splitVec3 p.1 p.2) := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact (continuous_apply (0 : Fin 2)).comp (continuous_fst (X := Vec2) (Y := ℝ))
  · exact (continuous_apply (1 : Fin 2)).comp (continuous_fst (X := Vec2) (Y := ℝ))
  · exact continuous_snd

lemma continuous_projVec2 : Continuous projVec2 := by
  refine continuous_pi fun a => ?_
  fin_cases a
  · exact continuous_apply 0
  · exact continuous_apply 1

lemma euclidNorm2_nonneg (x : Vec2) : 0 ≤ euclidNorm2 x :=
  Real.sqrt_nonneg _

lemma sq_euclidNorm2 (x : Vec2) : (euclidNorm2 x) ^ 2 = euclidSqFin 2 x :=
  Real.sq_sqrt (euclidSqFin_nonneg 2 x)

lemma euclidSq2_zero : euclidSqFin 2 (0 : Vec2) = 0 := by
  unfold euclidSqFin; simp

lemma euclidNorm2_zero : euclidNorm2 0 = 0 := by
  unfold euclidNorm2; rw [euclidSq2_zero, Real.sqrt_zero]

lemma euclidNorm2_eq_zero_iff (x : Vec2) : euclidNorm2 x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hsq : euclidSqFin 2 x = 0 := by rw [← sq_euclidNorm2 x, h, zero_pow two_ne_zero]
    unfold euclidSqFin at hsq
    simp only [Fin.sum_univ_two] at hsq
    have h0 : x 0 = 0 := by nlinarith only [hsq, sq_nonneg (x 0), sq_nonneg (x 1)]
    have h1 : x 1 = 0 := by nlinarith only [hsq, sq_nonneg (x 0), sq_nonneg (x 1)]
    ext a; fin_cases a
    · exact h0
    · exact h1
  · rintro rfl; exact euclidNorm2_zero

lemma euclidNorm2_neg (x : Vec2) : euclidNorm2 (-x) = euclidNorm2 x := by
  unfold euclidNorm2 euclidSqFin; simp

lemma euclidNorm2_smul (t : ℝ) (x : Vec2) : euclidNorm2 (t • x) = |t| * euclidNorm2 x := by
  have hsq : euclidSqFin 2 (t • x) = t ^ 2 * euclidSqFin 2 x := by
    unfold euclidSqFin; simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two]; ring
  unfold euclidNorm2
  rw [hsq, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq_eq_abs]

lemma euclidDot2_cauchy_schwarz_sq (x y : Vec2) :
    (euclidDot2 x y) ^ 2 ≤ euclidSqFin 2 x * euclidSqFin 2 y := by
  unfold euclidDot2 euclidSqFin
  simp only [Fin.sum_univ_two]
  have hlag : (x 0 * y 1 - x 1 * y 0) ^ 2 ≥ 0 := sq_nonneg _
  nlinarith only [hlag]

lemma abs_euclidDot2_le (x y : Vec2) :
    |euclidDot2 x y| ≤ euclidNorm2 x * euclidNorm2 y := by
  rw [← Real.sqrt_sq_eq_abs]
  have h1 := Real.sqrt_le_sqrt (euclidDot2_cauchy_schwarz_sq x y)
  rwa [Real.sqrt_mul (euclidSqFin_nonneg 2 x)] at h1

lemma euclidNorm2_add_le (x y : Vec2) :
    euclidNorm2 (x + y) ≤ euclidNorm2 x + euclidNorm2 y := by
  have hexp : euclidSqFin 2 (x + y) =
      euclidSqFin 2 x + 2 * euclidDot2 x y + euclidSqFin 2 y := by
    unfold euclidSqFin euclidDot2; simp only [Pi.add_apply, Fin.sum_univ_two]; ring
  have hdot := (le_abs_self _).trans (abs_euclidDot2_le x y)
  have hsq : euclidSqFin 2 (x + y) ≤ (euclidNorm2 x + euclidNorm2 y) ^ 2 := by
    rw [hexp, ← sq_euclidNorm2 x, ← sq_euclidNorm2 y]
    nlinarith only [hdot]
  unfold euclidNorm2
  exact (Real.sqrt_le_sqrt hsq).trans_eq
    (Real.sqrt_sq (add_nonneg (euclidNorm2_nonneg x) (euclidNorm2_nonneg y)))

lemma euclidSq2_le_two_mul_norm_sq (x : Vec2) :
    euclidSqFin 2 x ≤ 2 * ‖x‖ ^ 2 := by
  unfold euclidSqFin
  simp only [Fin.sum_univ_two]
  have h0 : |x 0| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x 0
  have h1 : |x 1| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x 1
  have hs0 : (x 0) ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [← sq_abs (x 0)]; exact sq_le_sq' (by linarith only [abs_nonneg (x 0), h0]) h0
  have hs1 : (x 1) ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [← sq_abs (x 1)]; exact sq_le_sq' (by linarith only [abs_nonneg (x 1), h1]) h1
  linarith only [hs0, hs1]

lemma norm_pi_le_euclidNorm2 (x : Vec2) : ‖x‖ ≤ euclidNorm2 x := by
  refine (pi_norm_le_iff_of_nonneg (euclidNorm2_nonneg x)).mpr fun a => ?_
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  unfold euclidSqFin
  simp only [Fin.sum_univ_two]
  fin_cases a <;> dsimp
  · linarith only [sq_nonneg (x 1)]
  · linarith only [sq_nonneg (x 0)]

lemma mem_euclidBall2_iff_norm {c x : Vec2} {r : ℝ} (hr : 0 < r) :
    x ∈ euclidBall2 c r ↔ euclidNorm2 (x - c) < r := by
  change (0 < r ∧ euclidSqFin 2 (x - c) < r ^ 2) ↔ euclidNorm2 (x - c) < r
  simp only [hr, true_and]
  constructor
  · intro h
    rw [← Real.sqrt_sq hr.le]
    exact Real.sqrt_lt_sqrt (euclidSqFin_nonneg 2 _) h
  · intro h
    rw [← sq_euclidNorm2]
    exact sq_lt_sq' (by linarith only [euclidNorm2_nonneg (x - c), hr]) h

lemma isOpen_euclidBall2 (c : Vec2) (r : ℝ) : IsOpen (euclidBall2 c r) := by
  by_cases hr : 0 < r
  · have heq : euclidBall2 c r = {x : Vec2 | euclidSqFin 2 (x - c) < r ^ 2} := by
      ext x; simp [euclidBall2, hr]
    rw [heq]
    exact isOpen_lt (contDiff_euclidSqFin_sub 2 c).continuous continuous_const
  · have heq : euclidBall2 c r = ∅ := by
      ext x; simp [euclidBall2, hr]
    rw [heq]; exact isOpen_empty

lemma convex_euclidBall2 (c : Vec2) (r : ℝ) : Convex ℝ (euclidBall2 c r) := by
  intro x hx y hy a b ha hb hab
  have hr : 0 < r := hx.1
  rw [mem_euclidBall2_iff_norm hr] at hx hy ⊢
  have hrew : (a • x + b • y) - c = a • (x - c) + b • (y - c) := by
    ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc a * x i + b * y i - c i = a * x i + b * y i - (a + b) * c i := by rw [hab, one_mul]
      _ = a * (x i - c i) + b * (y i - c i) := by ring
  rw [hrew]
  have htri := euclidNorm2_add_le (a • (x - c)) (b • (y - c))
  rw [euclidNorm2_smul, euclidNorm2_smul, abs_of_nonneg ha, abs_of_nonneg hb] at htri
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith only [hab]
    subst hb1; simpa using hy
  · have hax : a * euclidNorm2 (x - c) < a * r := mul_lt_mul_of_pos_left hx ha_pos
    have hby : b * euclidNorm2 (y - c) ≤ b * r := mul_le_mul_of_nonneg_left hy.le hb
    have hsum : a * r + b * r = r := by rw [← add_mul, hab, one_mul]
    linarith only [htri, hax, hby, hsum]

/-- A real function `f : Vec2 → ℝ` with `f 0 = 0` and `|f x| ≤ K * |x|²` near `0` has
Fréchet derivative `0` at `0` (`Df(0) = 0`). -/
lemma hasFDerivAt_zero_of_abs_le_euclidSq2
    {f : Vec2 → ℝ} {ρ K : ℝ} (hρ : 0 < ρ) (hK : 0 ≤ K) (hf0 : f 0 = 0)
    (hbd : ∀ x ∈ euclidBall2 0 ρ, |f x| ≤ K * euclidSqFin 2 x) :
    HasFDerivAt f (0 : Vec2 →L[ℝ] ℝ) 0 := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  let δ : ℝ := min (ρ / 2) (ε / (2 * K + 1))
  have hδ_pos : 0 < δ := lt_min (half_pos hρ) (by positivity)
  filter_upwards [Metric.ball_mem_nhds (0 : Vec2) hδ_pos] with x hx
  rw [mem_ball, dist_zero_right] at hx
  have hx_B : x ∈ euclidBall2 0 ρ := by
    refine ⟨hρ, ?_⟩
    simp only [sub_zero]
    have h1 := euclidSq2_le_two_mul_norm_sq x
    have h2 : ‖x‖ < ρ / 2 := hx.trans_le (min_le_left _ _)
    have h3 : ‖x‖ ^ 2 < (ρ / 2) ^ 2 :=
      sq_lt_sq' (by linarith only [norm_nonneg x, hρ]) h2
    nlinarith only [h1, h3]
  simp only [zero_add, hf0, sub_zero, _root_.zero_apply, Real.norm_eq_abs]
  have h1 := (hbd x hx_B).trans (mul_le_mul_of_nonneg_left (euclidSq2_le_two_mul_norm_sq x) hK)
  have h2 : ‖x‖ ≤ ε / (2 * K + 1) := hx.le.trans (min_le_right _ _)
  have h3 : (2 * K) * ‖x‖ ≤ ε := by
    have hm := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * K)
    have hlt : (2 * K) * (ε / (2 * K + 1)) ≤ (2 * K + 1) * (ε / (2 * K + 1)) :=
      mul_le_mul_of_nonneg_right (by linarith only) (by positivity)
    have halg : (2 * K + 1) * (ε / (2 * K + 1)) = ε :=
      mul_div_cancel₀ ε (by positivity)
    linarith only [hm, hlt, halg]
  have h4 := mul_le_mul_of_nonneg_right h3 (norm_nonneg x)
  have halg2 : K * (2 * ‖x‖ ^ 2) = ((2 * K) * ‖x‖) * ‖x‖ := by ring
  linarith only [h1, h4, halg2]

lemma euclidDot3_smul_left (t : ℝ) (u v : Vec3) :
    euclidDot3 (t • u) v = t * euclidDot3 u v := by
  unfold euclidDot3; simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring

lemma euclidDot3_smul_right (u : Vec3) (t : ℝ) (v : Vec3) :
    euclidDot3 u (t • v) = t * euclidDot3 u v := by
  unfold euclidDot3; simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring

lemma euclidDot3_neg_right (u v : Vec3) :
    euclidDot3 u (-v) = -euclidDot3 u v := by
  unfold euclidDot3; simp only [Pi.neg_apply, Fin.sum_univ_three]; ring

lemma euclidSq3_crossVec3 (u v : Vec3) :
    euclidSqFin 3 (crossVec3 u v) =
      euclidSqFin 3 u * euclidSqFin 3 v - (euclidDot3 u v) ^ 2 := by
  unfold euclidSqFin euclidDot3 crossVec3
  simp [Fin.sum_univ_three]; ring

lemma euclidDot3_crossVec3_left (u v : Vec3) : euclidDot3 (crossVec3 u v) u = 0 := by
  unfold euclidDot3 crossVec3
  simp [Fin.sum_univ_three]; ring

lemma euclidDot3_crossVec3_right (u v : Vec3) : euclidDot3 (crossVec3 u v) v = 0 := by
  unfold euclidDot3 crossVec3
  simp [Fin.sum_univ_three]; ring

/-- Any `3 × 3` matrix `Q` whose columns `(c₀, c₁, c₂)` form an orthonormal triple satisfies
`Qᵀ * Q = 1`, `Q * Qᵀ = 1`, and `IsUnit Q.det`. -/
lemma orthMatrix3_of_orthonormal_cols
    {c₀ c₁ c₂ : Vec3}
    (h0 : euclidSqFin 3 c₀ = 1) (h1 : euclidSqFin 3 c₁ = 1) (h2 : euclidSqFin 3 c₂ = 1)
    (h01 : euclidDot3 c₀ c₁ = 0) (h02 : euclidDot3 c₀ c₂ = 0) (h12 : euclidDot3 c₁ c₂ = 0) :
    let Q : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => (![c₀, c₁, c₂] j) i
    Q.transpose * Q = 1 ∧ Q * Q.transpose = 1 ∧ IsUnit Q.det := by
  intro Q
  have h00 : euclidDot3 c₀ c₀ = 1 := by rwa [euclidDot3_self]
  have h11 : euclidDot3 c₁ c₁ = 1 := by rwa [euclidDot3_self]
  have h22 : euclidDot3 c₂ c₂ = 1 := by rwa [euclidDot3_self]
  have h10 : euclidDot3 c₁ c₀ = 0 := by rw [euclidDot3_comm, h01]
  have h20 : euclidDot3 c₂ c₀ = 0 := by rw [euclidDot3_comm, h02]
  have h21 : euclidDot3 c₂ c₁ = 0 := by rw [euclidDot3_comm, h12]
  have hQtQ : Q.transpose * Q = 1 := by
    ext a b
    have hentry : (Q.transpose * Q) a b = euclidDot3 (![c₀, c₁, c₂] a) (![c₀, c₁, c₂] b) := by
      simp [Q, Matrix.mul_apply, Matrix.transpose_apply, euclidDot3]
    rw [hentry]
    fin_cases a <;> fin_cases b <;> simp [h00, h11, h22, h01, h02, h12, h10, h20, h21]
  have hdet_sq : Q.det * Q.det = 1 := by
    have hd := congr_arg Matrix.det hQtQ
    rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hd
  have hQdet : IsUnit Q.det :=
    isUnit_iff_ne_zero.mpr fun h0 => by rw [h0, zero_mul] at hdet_sq; norm_num at hdet_sq
  have hQinv : Q⁻¹ = Q.transpose := Matrix.inv_eq_left_inv hQtQ
  have hQQt : Q * Q.transpose = 1 := by rw [← hQinv]; exact Matrix.mul_nonsing_inv Q hQdet
  exact ⟨hQtQ, hQQt, hQdet⟩

/-- Construct an orthogonal `3 × 3` matrix `Q` whose `2`-nd column (`Q · ![0, 0, 1]`) equals a
prescribed unit vector `e : Vec3` (`euclidSqFin 3 e = 1`). -/
lemma exists_orthMatrix3_col2 {e : Vec3} (he : euclidSqFin 3 e = 1) :
    ∃ Q : Matrix (Fin 3) (Fin 3) ℝ,
      Q.transpose * Q = 1 ∧ Q * Q.transpose = 1 ∧ IsUnit Q.det ∧
      (∀ i : Fin 3, Q i 2 = e i) ∧ Q.mulVec (splitVec3 0 1) = e := by
  let a_seed : Vec3 :=
    if (1 / 2 : ℝ) ≤ (e 0) ^ 2 + (e 1) ^ 2 then ![0, 0, 1] else ![1, 0, 0]
  let w : Vec3 := crossVec3 a_seed e
  have hw_sq_ge : (1 / 2 : ℝ) ≤ euclidSqFin 3 w := by
    have he_exp : (e 0) ^ 2 + (e 1) ^ 2 + (e 2) ^ 2 = 1 := by
      simpa [euclidSqFin, Fin.sum_univ_three] using he
    dsimp [w, a_seed]
    split_ifs with hcond
    · unfold crossVec3 euclidSqFin
      simp [Fin.sum_univ_three]
      linarith only [hcond]
    · unfold crossVec3 euclidSqFin
      simp [Fin.sum_univ_three]
      nlinarith only [hcond, he_exp, sq_nonneg (e 1)]
  have hw_norm_pos : 0 < euclidNorm3 w := by
    rw [euclidNorm3_eq_sqrt]
    exact Real.sqrt_pos.mpr (by linarith only [hw_sq_ge])
  let c₀ : Vec3 := (euclidNorm3 w)⁻¹ • w
  have hc₀_sq : euclidSqFin 3 c₀ = 1 := by
    dsimp [c₀]; rw [euclidSq3_smul, ← sq_euclidNorm3']
    have hne : euclidNorm3 w ≠ 0 := ne_of_gt hw_norm_pos
    field_simp [hne]
  have hc₀_e : euclidDot3 c₀ e = 0 := by
    dsimp [c₀]
    rw [euclidDot3_smul_left, euclidDot3_crossVec3_right, mul_zero]
  let c₁ : Vec3 := crossVec3 e c₀
  have hc₁_sq : euclidSqFin 3 c₁ = 1 := by
    dsimp [c₁]
    rw [euclidSq3_crossVec3, he, hc₀_sq, euclidDot3_comm e c₀, hc₀_e]
    norm_num
  have hc₀_c₁ : euclidDot3 c₀ c₁ = 0 := by
    rw [euclidDot3_comm]; exact euclidDot3_crossVec3_right e c₀
  have hc₁_e : euclidDot3 c₁ e = 0 := euclidDot3_crossVec3_left e c₀
  let Q : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => (![c₀, c₁, e] j) i
  obtain ⟨hQtQ, hQQt, hQdet⟩ :=
    orthMatrix3_of_orthonormal_cols hc₀_sq hc₁_sq he hc₀_c₁ hc₀_e hc₁_e
  refine ⟨Q, hQtQ, hQQt, hQdet, fun i => rfl, ?_⟩
  ext i
  simp [Q, splitVec3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Orthogonal invariance of `euclidDot3`, `euclidSqFin 3`, `euclidNorm3`, `euclidBall3`,
`frontier`, and `extNormalCone3` under `z ↦ Q *ᵥ z` (`Qᵀ * Q = 1`, `Q * Qᵀ = 1`, `IsUnit Q.det`). -/
lemma orthMatrix3_euclid_and_cone_invariance
    {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQtQ : Q.transpose * Q = 1) (_hQQt : Q * Q.transpose = 1) (hQdet : IsUnit Q.det) :
    (∀ u v : Vec3, euclidDot3 (Q.mulVec u) (Q.mulVec v) = euclidDot3 u v) ∧
    (∀ u : Vec3, euclidSqFin 3 (Q.mulVec u) = euclidSqFin 3 u) ∧
    (∀ u : Vec3, euclidNorm3 (Q.mulVec u) = euclidNorm3 u) ∧
    (∀ c z : Vec3, ∀ r : ℝ, Q.mulVec z ∈ euclidBall3 (Q.mulVec c) r ↔ z ∈ euclidBall3 c r) ∧
    (∀ (H₀ : Set Vec3) (z : Vec3),
      z ∈ frontier {w : Vec3 | Q.mulVec w ∈ H₀} ↔ Q.mulVec z ∈ frontier H₀) ∧
    (∀ (H₀ : Set Vec3) (z ν : Vec3),
      ν ∈ extNormalCone3 {w : Vec3 | Q.mulVec w ∈ H₀} z ↔
        Q.mulVec ν ∈ extNormalCone3 H₀ (Q.mulVec z)) := by
  have hdot : ∀ u v : Vec3, euclidDot3 (Q.mulVec u) (Q.mulVec v) = euclidDot3 u v := by
    intro u v
    have h1 : euclidDot3 (Q.mulVec u) (Q.mulVec v) =
        euclidDot3 u ((Q.transpose * Q).mulVec v) := by
      unfold euclidDot3
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_three]
      ring
    rw [h1, hQtQ, Matrix.one_mulVec]
  have hsq : ∀ u : Vec3, euclidSqFin 3 (Q.mulVec u) = euclidSqFin 3 u := by
    intro u; rw [← euclidDot3_self, ← euclidDot3_self]; exact hdot u u
  have hnorm : ∀ u : Vec3, euclidNorm3 (Q.mulVec u) = euclidNorm3 u := by
    intro u; rw [euclidNorm3_eq_sqrt, euclidNorm3_eq_sqrt, hsq u]
  have hball : ∀ c z : Vec3, ∀ r : ℝ,
      Q.mulVec z ∈ euclidBall3 (Q.mulVec c) r ↔ z ∈ euclidBall3 c r := by
    intro c z r
    change (0 < r ∧ euclidSqFin 3 (Q.mulVec z - Q.mulVec c) < r ^ 2) ↔
      (0 < r ∧ euclidSqFin 3 (z - c) < r ^ 2)
    rw [← Matrix.mulVec_sub, hsq (z - c)]
  have hfr : ∀ (H₀ : Set Vec3) (z : Vec3),
      z ∈ frontier {w : Vec3 | Q.mulVec w ∈ H₀} ↔ Q.mulVec z ∈ frontier H₀ := by
    intro H₀ z
    let e := linearChartHomeomorph3 0 Q hQdet
    have he : ∀ w : Vec3, e w = Q.mulVec w := fun w => zero_add (Q.mulVec w)
    have hset : {w : Vec3 | Q.mulVec w ∈ H₀} = e ⁻¹' H₀ := by ext w; simp [he]
    rw [hset, ← e.preimage_frontier H₀]
    simp [he]
  have hcone : ∀ (H₀ : Set Vec3) (z ν : Vec3),
      ν ∈ extNormalCone3 {w : Vec3 | Q.mulVec w ∈ H₀} z ↔
        Q.mulVec ν ∈ extNormalCone3 H₀ (Q.mulVec z) := by
    intro H₀ z ν
    have hlin := @mem_extNormalCone3_linearChart_iff H₀ 0 Q hQdet z (Q.mulVec ν)
    simp only [zero_add, Matrix.mulVec_mulVec, hQtQ, Matrix.one_mulVec] at hlin
    exact hlin.symm
  exact ⟨hdot, hsq, hnorm, hball, hfr, hcone⟩

/-- **Elementary separation of a pointed cone in `V₀^⊥ ⊂ ℝ³`**: if `C ⊆ ℝ³` is closed under
addition and nonnegative scaling, pointed (`α ∈ C → -α ∈ C → α = 0`), orthogonal to a nonzero
vector `V₀ ∈ ℝ³`, and its unit cross-section `S_C = {ν ∈ C | |ν|² = 1}` is closed and nonempty,
then there exist a unit vector `E ∈ ℝ³` (`euclidSqFin 3 E = 1`) and `c ∈ (0, 1 / 2]` such that
`2 * c < euclidDot3 ν E` for every `ν ∈ S_C`. -/
lemma exists_separating_unit_of_pointed_orth_cone3
    {C : Set Vec3}
    (hadd : ∀ {α β : Vec3}, α ∈ C → β ∈ C → α + β ∈ C)
    (hsmul : ∀ {α : Vec3}, α ∈ C → ∀ {t : ℝ}, 0 ≤ t → t • α ∈ C)
    (hpointed : ∀ α ∈ C, -α ∈ C → α = 0)
    {V₀ : Vec3} (hV₀_ne : V₀ ≠ 0) (horth : ∀ α ∈ C, euclidDot3 α V₀ = 0)
    (hSC_closed : IsClosed {ν ∈ C | euclidSqFin 3 ν = 1})
    {ν₀ : Vec3} (hν₀_C : ν₀ ∈ C) (hν₀_sq : euclidSqFin 3 ν₀ = 1) :
    ∃ (E : Vec3) (c : ℝ),
      euclidSqFin 3 E = 1 ∧ 0 < c ∧ c ≤ 1 / 2 ∧
      ∀ ν ∈ C, euclidSqFin 3 ν = 1 → 2 * c < euclidDot3 ν E := by
  let S_C : Set Vec3 := {ν ∈ C | euclidSqFin 3 ν = 1}
  have hSC_cpt : IsCompact S_C := by
    refine (isCompact_euclidClosedBall3 0 1).of_isClosed_subset hSC_closed fun ν hν => ?_
    refine ⟨zero_le_one, ?_⟩
    simp only [sub_zero, hν.2, one_pow, le_rfl]
  have hν₀_SC : ν₀ ∈ S_C := ⟨hν₀_C, hν₀_sq⟩
  have hν₀_ne : ν₀ ≠ 0 := by
    intro h0; rw [h0] at hν₀_sq; unfold euclidSqFin at hν₀_sq; simp at hν₀_sq
  have hV₀_pos : 0 < euclidNorm3 V₀ :=
    lt_of_le_of_ne (euclidNorm3_nonneg V₀) fun h0 =>
      hV₀_ne ((euclidNorm3_eq_zero_iff V₀).mp h0.symm)
  let u₀ : Vec3 := (euclidNorm3 V₀)⁻¹ • V₀
  have hu₀_sq : euclidSqFin 3 u₀ = 1 := by
    dsimp [u₀]; rw [euclidSq3_smul, ← sq_euclidNorm3']
    have hne : euclidNorm3 V₀ ≠ 0 := ne_of_gt hV₀_pos
    field_simp [hne]
  have hu₀_orth : ∀ α ∈ C, euclidDot3 α u₀ = 0 := by
    intro α hα
    dsimp [u₀]; rw [euclidDot3_smul_right, horth α hα, mul_zero]
  let w₀ : Vec3 := crossVec3 u₀ ν₀
  have hw₀_sq : euclidSqFin 3 w₀ = 1 := by
    dsimp [w₀]
    rw [euclidSq3_crossVec3, hu₀_sq, hν₀_sq, euclidDot3_comm u₀ ν₀, hu₀_orth ν₀ hν₀_C]
    norm_num
  have hu₀_ν₀ : euclidDot3 u₀ ν₀ = 0 := by rw [euclidDot3_comm]; exact hu₀_orth ν₀ hν₀_C
  have hu₀_w₀ : euclidDot3 u₀ w₀ = 0 := by
    rw [euclidDot3_comm]; exact euclidDot3_crossVec3_left u₀ ν₀
  have hν₀_w₀ : euclidDot3 ν₀ w₀ = 0 := by
    rw [euclidDot3_comm]; exact euclidDot3_crossVec3_right u₀ ν₀
  -- Orthonormal frame expansion in `(u₀, ν₀, w₀)` on `C`
  have hdecomp_w₀ : ∀ α ∈ C,
      α = (euclidDot3 α ν₀) • ν₀ + (euclidDot3 α w₀) • w₀ ∧
      euclidSqFin 3 α = (euclidDot3 α ν₀) ^ 2 + (euclidDot3 α w₀) ^ 2 := by
    obtain ⟨_, hMMt, _⟩ :=
      orthMatrix3_of_orthonormal_cols hu₀_sq hν₀_sq hw₀_sq hu₀_ν₀ hu₀_w₀ hν₀_w₀
    let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => (![u₀, ν₀, w₀] j) i
    change M * M.transpose = 1 at hMMt
    intro α hα
    have hαu : euclidDot3 α u₀ = 0 := hu₀_orth α hα
    have hexp : α = (M * M.transpose).mulVec α := by rw [hMMt, Matrix.one_mulVec]
    have h1 : α = (euclidDot3 α ν₀) • ν₀ + (euclidDot3 α w₀) • w₀ := by
      ext i
      have hi := congr_fun hexp i
      rw [← Matrix.mulVec_mulVec] at hi
      have hMtv : M.transpose.mulVec α = ![euclidDot3 α u₀, euclidDot3 α ν₀, euclidDot3 α w₀] := by
        ext j; fin_cases j <;>
          simp [M, Matrix.mulVec, dotProduct, euclidDot3, Fin.sum_univ_three, mul_comm]
      rw [hMtv, hαu] at hi
      simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at hi ⊢
      linarith only [hi]
    refine ⟨h1, ?_⟩
    conv_lhs => rw [h1]
    rw [← euclidDot3_self]
    have hd : euclidDot3 ((euclidDot3 α ν₀) • ν₀ + (euclidDot3 α w₀) • w₀)
        ((euclidDot3 α ν₀) • ν₀ + (euclidDot3 α w₀) • w₀) =
        (euclidDot3 α ν₀) ^ 2 * euclidDot3 ν₀ ν₀ +
        2 * (euclidDot3 α ν₀) * (euclidDot3 α w₀) * euclidDot3 ν₀ w₀ +
        (euclidDot3 α w₀) ^ 2 * euclidDot3 w₀ w₀ := by
      unfold euclidDot3; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
    rw [hd, euclidDot3_self ν₀, hν₀_sq, hν₀_w₀, euclidDot3_self w₀, hw₀_sq]
    ring
  -- Helper ruling out nonpositive combinations along `ν₀`
  have hno_nonpos_comb :
      ∀ {ν₁ ν₂ : Vec3} {a₁ a₂ : ℝ},
        ν₁ ∈ S_C → ν₂ ∈ S_C → 0 < a₁ → 0 < a₂ →
        a₁ * euclidDot3 ν₁ w₀ + a₂ * euclidDot3 ν₂ w₀ = 0 →
        0 < a₁ * euclidDot3 ν₁ ν₀ + a₂ * euclidDot3 ν₂ ν₀ := by
    intro ν₁ ν₂ a₁ a₂ hν₁ hν₂ ha₁ ha₂ hw_zero
    let γ : Vec3 := a₁ • ν₁ + a₂ • ν₂
    have hγ_C : γ ∈ C := hadd (hsmul hν₁.1 ha₁.le) (hsmul hν₂.1 ha₂.le)
    have hγ_w : euclidDot3 γ w₀ = 0 := by
      have : euclidDot3 γ w₀ = a₁ * euclidDot3 ν₁ w₀ + a₂ * euclidDot3 ν₂ w₀ := by
        dsimp [γ]; unfold euclidDot3
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
      rw [this, hw_zero]
    have hγ_ν : euclidDot3 γ ν₀ = a₁ * euclidDot3 ν₁ ν₀ + a₂ * euclidDot3 ν₂ ν₀ := by
      dsimp [γ]; unfold euclidDot3
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
    have hγ_eq : γ = (euclidDot3 γ ν₀) • ν₀ := by
      have hd := (hdecomp_w₀ γ hγ_C).1
      rw [hγ_w, zero_smul, add_zero] at hd; exact hd
    by_contra hle; push Not at hle
    rw [← hγ_ν] at hle
    rcases eq_or_lt_of_le hle with h0 | hneg
    · rw [h0, zero_smul] at hγ_eq
      have hnν₁ : -ν₁ = (a₁⁻¹ * a₂) • ν₂ := by
        ext i
        have hi := congr_fun hγ_eq i
        dsimp [γ] at hi
        simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul] at hi ⊢
        have ha₁_ne : a₁ ≠ 0 := ne_of_gt ha₁
        field_simp [ha₁_ne]
        linarith only [hi]
      have hnν₁_C : -ν₁ ∈ C := by
        rw [hnν₁]; exact hsmul hν₂.1 (mul_nonneg (inv_nonneg.mpr ha₁.le) ha₂.le)
      have hν₁_0 := hpointed ν₁ hν₁.1 hnν₁_C
      have hsq1 := hν₁.2
      rw [hν₁_0] at hsq1; unfold euclidSqFin at hsq1; simp at hsq1
    · let s_γ : ℝ := euclidDot3 γ ν₀
      have hs_neg : s_γ < 0 := hneg
      have hs_eq : γ = s_γ • ν₀ := hγ_eq
      have hnν₀ : -ν₀ = (-s_γ)⁻¹ • γ := by
        rw [hs_eq, smul_smul]
        have hne : s_γ ≠ 0 := ne_of_lt hs_neg
        have hmul : (-s_γ)⁻¹ * s_γ = -1 := by field_simp [hne]
        rw [hmul, neg_one_smul]
      have hnν₀_C : -ν₀ ∈ C := by
        rw [hnν₀]; exact hsmul hγ_C (inv_nonneg.mpr (neg_nonneg.mpr hneg.le))
      exact hν₀_ne (hpointed ν₀ hν₀_C hnν₀_C)
  let S_neg : Set Vec3 := {ν ∈ S_C | euclidDot3 ν ν₀ ≤ 0}
  have hSneg_w_ne0 : ∀ ν ∈ S_neg, euclidDot3 ν w₀ ≠ 0 := by
    intro ν ⟨hν_SC, hν_le⟩ hw0
    obtain ⟨hdec, hsq⟩ := hdecomp_w₀ ν hν_SC.1
    rw [hν_SC.2, hw0, zero_pow two_ne_zero, add_zero] at hsq
    have h_m1 : euclidDot3 ν ν₀ = -1 := by nlinarith only [hsq, hν_le]
    rw [h_m1, hw0, neg_one_smul, zero_smul, add_zero] at hdec
    have hnν₀_C : -ν₀ ∈ C := hdec ▸ hν_SC.1
    exact hν₀_ne (hpointed ν₀ hν₀_C hnν₀_C)
  -- Orient `w₁ ∈ {w₀, -w₀}` so `euclidDot3 ν w₁ > 0` on `S_neg`
  classical
  let w₁ : Vec3 := if ∃ ν ∈ S_neg, euclidDot3 ν w₀ < 0 then -w₀ else w₀
  have hw₁_sq : euclidSqFin 3 w₁ = 1 := by
    dsimp [w₁]; split_ifs
    · unfold euclidSqFin at hw₀_sq ⊢; simpa [neg_sq] using hw₀_sq
    · exact hw₀_sq
  have hν₀_w₁ : euclidDot3 ν₀ w₁ = 0 := by
    dsimp [w₁]; split_ifs
    · rw [euclidDot3_neg_right, hν₀_w₀, neg_zero]
    · exact hν₀_w₀
  have hSneg_w₁_pos : ∀ ν ∈ S_neg, 0 < euclidDot3 ν w₁ := by
    intro ν hν
    dsimp [w₁]; split_ifs with hex
    · rcases hex with ⟨ν_m, hν_m, hlt_m⟩
      have hne := hSneg_w_ne0 ν hν
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [euclidDot3_neg_right]; linarith only [hlt]
      · exfalso
        have hpos := hno_nonpos_comb hν.1 hν_m.1 (neg_pos.mpr hlt_m) hgt (by ring)
        have h1 : (-euclidDot3 ν_m w₀) * euclidDot3 ν ν₀ ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (neg_nonneg.mpr hlt_m.le) hν.2
        have h2 : (euclidDot3 ν w₀) * euclidDot3 ν_m ν₀ ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hgt.le hν_m.2
        linarith only [hpos, h1, h2]
    · push Not at hex
      exact lt_of_le_of_ne (hex ν hν) (hSneg_w_ne0 ν hν).symm
  -- Helper extracting `(E, c)` from any nonzero vector `W` with `euclidDot3 ν W > 0` on `S_C`
  have hfinish_of_pos_on_SC :
      ∀ (W : Vec3), euclidSqFin 3 W > 0 → (∀ ν ∈ S_C, 0 < euclidDot3 ν W) →
        ∃ (E : Vec3) (c : ℝ),
          euclidSqFin 3 E = 1 ∧ 0 < c ∧ c ≤ 1 / 2 ∧
          ∀ ν ∈ C, euclidSqFin 3 ν = 1 → 2 * c < euclidDot3 ν E := by
    intro W hW_sq hW_pos
    have hWn_pos : 0 < euclidNorm3 W := by rw [euclidNorm3_eq_sqrt]; exact Real.sqrt_pos.mpr hW_sq
    let E : Vec3 := (euclidNorm3 W)⁻¹ • W
    have hE_sq : euclidSqFin 3 E = 1 := by
      dsimp [E]; rw [euclidSq3_smul, ← sq_euclidNorm3']
      have hne : euclidNorm3 W ≠ 0 := ne_of_gt hWn_pos
      field_simp [hne]
    have hdotE_cont : Continuous (fun ν : Vec3 => euclidDot3 ν E) := by
      unfold euclidDot3
      exact continuous_finsetSum Finset.univ fun i _ => (continuous_apply i).mul continuous_const
    obtain ⟨ν_min, hν_min_SC, hmin_E⟩ :=
      hSC_cpt.exists_isMinOn ⟨ν₀, hν₀_SC⟩ hdotE_cont.continuousOn
    have hm_pos : 0 < euclidDot3 ν_min E := by
      have hlin : euclidDot3 ν_min E = (euclidNorm3 W)⁻¹ * euclidDot3 ν_min W := by
        dsimp [E]; unfold euclidDot3
        simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
      rw [hlin]
      exact mul_pos (inv_pos.mpr hWn_pos) (hW_pos ν_min hν_min_SC)
    let c : ℝ := min (1 / 2) (euclidDot3 ν_min E / 3)
    have hc_pos : 0 < c := lt_min (by norm_num) (by positivity)
    refine ⟨E, c, hE_sq, hc_pos, min_le_left _ _, fun ν hνC hν1 => ?_⟩
    have hle : euclidDot3 ν_min E ≤ euclidDot3 ν E := hmin_E ⟨hνC, hν1⟩
    have hc_le : c ≤ euclidDot3 ν_min E / 3 := min_le_right _ _
    linarith only [hle, hc_le, hm_pos]
  -- Case split on `S_neg = ∅` vs `S_neg.Nonempty`
  by_cases hSneg_emp : S_neg = ∅
  · apply hfinish_of_pos_on_SC ν₀ (by linarith only [hν₀_sq])
    intro ν hν
    by_contra hle; push Not at hle
    have hmem : ν ∈ S_neg := ⟨hν, hle⟩
    rw [hSneg_emp] at hmem; exact hmem
  · obtain ⟨ν_n0, hν_n0⟩ := Set.nonempty_iff_ne_empty.mpr hSneg_emp
    have hdot_ν₀_cont : Continuous (fun ν : Vec3 => euclidDot3 ν ν₀) := by
      unfold euclidDot3
      exact continuous_finsetSum Finset.univ fun i _ => (continuous_apply i).mul continuous_const
    have hdot_w₁_cont : Continuous (fun ν : Vec3 => euclidDot3 ν w₁) := by
      unfold euclidDot3
      exact continuous_finsetSum Finset.univ fun i _ => (continuous_apply i).mul continuous_const
    have hSneg_cpt : IsCompact S_neg :=
      hSC_cpt.inter_right (isClosed_le hdot_ν₀_cont continuous_const)
    -- Ratio `(-euclidDot3 ν ν₀) / euclidDot3 ν w₁` attains its maximum `M₁ ≥ 0` on compact `S_neg`
    have hratio_cont : ContinuousOn (fun ν : Vec3 => (-euclidDot3 ν ν₀) / euclidDot3 ν w₁) S_neg :=
      hdot_ν₀_cont.neg.continuousOn.div hdot_w₁_cont.continuousOn
        fun ν hν => ne_of_gt (hSneg_w₁_pos ν hν)
    obtain ⟨ν_star, hν_star, hM₁_max⟩ :=
      hSneg_cpt.exists_isMaxOn ⟨ν_n0, hν_n0⟩ hratio_cont
    let M₁ : ℝ := (-euclidDot3 ν_star ν₀) / euclidDot3 ν_star w₁
    have hy_star_pos : 0 < euclidDot3 ν_star w₁ := hSneg_w₁_pos ν_star hν_star
    have hM₁_nn : 0 ≤ M₁ :=
      div_nonneg (neg_nonneg.mpr hν_star.2) hy_star_pos.le
    have hM₁_rel : -euclidDot3 ν_star ν₀ = M₁ * euclidDot3 ν_star w₁ :=
      (div_mul_cancel₀ _ (ne_of_gt hy_star_pos)).symm
    -- Every `ν ∈ S_C` with `euclidDot3 ν w₁ ≤ 0` satisfies `0 < euclidDot3 ν ν₀ + M₁ * euclidDot3 ν w₁`
    let S_y_neg : Set Vec3 := {ν ∈ S_C | euclidDot3 ν w₁ ≤ 0}
    have hpos_on_Sy_neg : ∀ ν ∈ S_y_neg, 0 < euclidDot3 ν ν₀ + M₁ * euclidDot3 ν w₁ := by
      intro ν ⟨hν_SC, hy_le⟩
      rcases eq_or_lt_of_le hy_le with hy0 | hy_lt
      · rw [hy0, mul_zero, add_zero]
        by_contra hx_le; push Not at hx_le
        have := hSneg_w₁_pos ν ⟨hν_SC, hx_le⟩
        linarith only [this, hy0]
      · -- Combine `ν_star ∈ S_neg` and `ν` (`euclidDot3 ν w₁ < 0`) with positive weights!
        have hw_comb : (-euclidDot3 ν w₁) * euclidDot3 ν_star w₀ +
            (euclidDot3 ν_star w₁) * euclidDot3 ν w₀ = 0 := by
          dsimp [w₁]
          split_ifs
          · rw [euclidDot3_neg_right, euclidDot3_neg_right]; ring
          · ring
        have hx_comb := hno_nonpos_comb hν_star.1 hν_SC (neg_pos.mpr hy_lt) hy_star_pos hw_comb
        have hfactor : (-euclidDot3 ν w₁) * euclidDot3 ν_star ν₀ +
            (euclidDot3 ν_star w₁) * euclidDot3 ν ν₀ =
            (euclidDot3 ν_star w₁) * (euclidDot3 ν ν₀ + M₁ * euclidDot3 ν w₁) := by
          have hx_star : euclidDot3 ν_star ν₀ = -(M₁ * euclidDot3 ν_star w₁) := by
            linarith only [hM₁_rel]
          rw [hx_star]; ring
        rw [hfactor] at hx_comb
        exact (mul_pos_iff_of_pos_left hy_star_pos).mp hx_comb
    by_cases hSy_emp : S_y_neg = ∅
    · apply hfinish_of_pos_on_SC w₁ (by linarith only [hw₁_sq])
      intro ν hν
      by_contra hle; push Not at hle
      have hmem : ν ∈ S_y_neg := ⟨hν, hle⟩
      rw [hSy_emp] at hmem; exact hmem
    · obtain ⟨ν_y0, hν_y0⟩ := Set.nonempty_iff_ne_empty.mpr hSy_emp
      have hSy_cpt : IsCompact S_y_neg :=
        hSC_cpt.inter_right (isClosed_le hdot_w₁_cont continuous_const)
      have hcomb_cont : Continuous (fun ν : Vec3 => euclidDot3 ν ν₀ + M₁ * euclidDot3 ν w₁) :=
        hdot_ν₀_cont.add (continuous_const.mul hdot_w₁_cont)
      obtain ⟨ν_ymin, hν_ymin, hδ₂_min⟩ :=
        hSy_cpt.exists_isMinOn ⟨ν_y0, hν_y0⟩ hcomb_cont.continuousOn
      let δ₂ : ℝ := euclidDot3 ν_ymin ν₀ + M₁ * euclidDot3 ν_ymin w₁
      have hδ₂_pos : 0 < δ₂ := hpos_on_Sy_neg ν_ymin hν_ymin
      let k : ℝ := M₁ + δ₂ / 2
      have hk_pos : 0 < k := by change 0 < M₁ + δ₂ / 2; linarith only [hM₁_nn, hδ₂_pos]
      let W : Vec3 := ν₀ + k • w₁
      have hW_sq : euclidSqFin 3 W = 1 + k ^ 2 := by
        rw [← euclidDot3_self]
        have hd : euclidDot3 W W =
            euclidDot3 ν₀ ν₀ + 2 * k * euclidDot3 ν₀ w₁ + k ^ 2 * euclidDot3 w₁ w₁ := by
          dsimp [W]; unfold euclidDot3
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
        rw [hd, euclidDot3_self ν₀, hν₀_sq, hν₀_w₁, euclidDot3_self w₁, hw₁_sq]; ring
      apply hfinish_of_pos_on_SC W (by rw [hW_sq]; positivity)
      intro ν hν_SC
      have hdotW : euclidDot3 ν W = euclidDot3 ν ν₀ + k * euclidDot3 ν w₁ := by
        dsimp [W]; unfold euclidDot3
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
      rw [hdotW]
      by_cases hy_le : euclidDot3 ν w₁ ≤ 0
      · have hge_δ₂ : δ₂ ≤ euclidDot3 ν ν₀ + M₁ * euclidDot3 ν w₁ := hδ₂_min ⟨hν_SC, hy_le⟩
        have hy_ge_m1 : -1 ≤ euclidDot3 ν w₁ := by
          have hcs := abs_euclidDot3_le ν w₁
          rw [hν_SC.2, hw₁_sq] at hcs
          norm_num at hcs
          exact (abs_le.mp hcs).1
        have hhalf : -(δ₂ / 2) ≤ (δ₂ / 2) * euclidDot3 ν w₁ := by
          have hm := mul_le_mul_of_nonneg_left hy_ge_m1 (by positivity : 0 ≤ δ₂ / 2)
          linarith only [hm]
        have hexp_k : euclidDot3 ν ν₀ + k * euclidDot3 ν w₁ =
            (euclidDot3 ν ν₀ + M₁ * euclidDot3 ν w₁) + (δ₂ / 2) * euclidDot3 ν w₁ := by
          dsimp [k]; ring
        linarith only [hexp_k, hge_δ₂, hhalf, hδ₂_pos]
      · push Not at hy_le
        by_cases hx_le : euclidDot3 ν ν₀ ≤ 0
        · have hrat_le : (-euclidDot3 ν ν₀) / euclidDot3 ν w₁ ≤ M₁ := hM₁_max ⟨hν_SC, hx_le⟩
          have hxM_nn : 0 ≤ euclidDot3 ν ν₀ + M₁ * euclidDot3 ν w₁ := by
            have hm := (div_le_iff₀ hy_le).mp hrat_le
            linarith only [hm]
          have hhalf_pos : 0 < (δ₂ / 2) * euclidDot3 ν w₁ := mul_pos (half_pos hδ₂_pos) hy_le
          have hexp_k : euclidDot3 ν ν₀ + k * euclidDot3 ν w₁ =
              (euclidDot3 ν ν₀ + M₁ * euclidDot3 ν w₁) + (δ₂ / 2) * euclidDot3 ν w₁ := by
            dsimp [k]; ring
          linarith only [hexp_k, hxM_nn, hhalf_pos]
        · push Not at hx_le
          have hky_pos : 0 < k * euclidDot3 ν w₁ := mul_pos hk_pos hy_le
          linarith only [hx_le, hky_pos]

/-- **Shared Lipschitz and Semiconvexity Helper `(4.38)` / `(4.41)`**:
if `v : Vec2 → ℝ` on `B_x = euclidBall2 0 ρ_x` (`2 * ρ_x ≤ c * R₀ / 4`, `|v x| ≤ δ_s ≤ c * R₀ / 4`,
`0 < R₀`, `0 < c ≤ 1`) admits at each `x ∈ B_x` a unit vector `ν_x ∈ ℝ³` (`euclidSqFin 3 ν_x = 1`)
with `ν_x 2 ≤ -c` and
`euclidDot3 ν_x ((y, v y) - (x, v x)) ≤ (2 * R₀)⁻¹ * |(y, v y) - (x, v x)|²` for all `y ∈ B_x`,
then `v` is `(2 / c)`-Lipschitz on `B_x` and `x ↦ v x + C' * euclidSqFin 2 x` is convex on `B_x`
with `C' = (1 + (2 / c) ^ 2) / (2 * c * R₀)`. -/
lemma lipschitz_and_semiconvex_of_lower_normal_bound
    {R₀ c ρ_x δ_s : ℝ} (hR₀ : 0 < R₀) (hc_pos : 0 < c) (hc_le1 : c ≤ 1)
    (hρ_pos : 0 < ρ_x) (h2ρ_le : 2 * ρ_x ≤ c * R₀ / 4) (hδ_le : δ_s ≤ c * R₀ / 4)
    {v : Vec2 → ℝ} (hv_bd : ∀ x ∈ euclidBall2 0 ρ_x, |v x| ≤ δ_s)
    (hnorm_bd : ∀ x ∈ euclidBall2 0 ρ_x, ∃ ν : Vec3,
      euclidSqFin 3 ν = 1 ∧ ν 2 ≤ -c ∧
      ∀ y ∈ euclidBall2 0 ρ_x,
        euclidDot3 ν (splitVec3 y (v y) - splitVec3 x (v x)) ≤
          (1 / (2 * R₀)) * euclidSqFin 3 (splitVec3 y (v y) - splitVec3 x (v x))) :
    let C' : ℝ := (1 + (2 / c) ^ 2) / (2 * c * R₀)
    0 ≤ C' ∧
    (∀ x ∈ euclidBall2 0 ρ_x, ∀ y ∈ euclidBall2 0 ρ_x,
      |v y - v x| ≤ (2 / c) * euclidNorm2 (y - x)) ∧
    ConvexOn ℝ (euclidBall2 0 ρ_x) (fun x => v x + C' * euclidSqFin 2 x) := by
  intro C'
  have hC'_nn : 0 ≤ C' := by dsimp [C']; positivity
  have hone_side : ∀ x ∈ euclidBall2 0 ρ_x, ∀ y ∈ euclidBall2 0 ρ_x,
      v y ≤ v x → v x - v y ≤ (2 / c) * euclidNorm2 (y - x) := by
    intro x hx y hy hvy_le
    obtain ⟨ν, hν_sq, hν2_le, hineq⟩ := hnorm_bd x hx
    have hxy := hineq y hy
    conv at hxy => lhs; rw [← splitVec3_projVec2 ν]
    rw [splitVec3_sub, euclidDot3_splitVec3, euclidSq3_splitVec3] at hxy
    have hproj_le1 : euclidNorm2 (projVec2 ν) ≤ 1 := by
      have h1 : euclidSqFin 2 (projVec2 ν) ≤ 1 := by
        have h3 := hν_sq
        unfold euclidSqFin at h3
        unfold euclidSqFin projVec2
        simp only [Fin.sum_univ_three, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one] at h3 ⊢
        linarith only [h3, sq_nonneg (ν 2)]
      unfold euclidNorm2
      exact (Real.sqrt_le_sqrt h1).trans_eq Real.sqrt_one
    have hdot_lo : -euclidNorm2 (y - x) ≤ euclidDot2 (projVec2 ν) (y - x) := by
      have h1 := (neg_le_abs _).trans (abs_euclidDot2_le (projVec2 ν) (y - x))
      have h2 := mul_le_mul_of_nonneg_right hproj_le1 (euclidNorm2_nonneg (y - x))
      linarith only [h1, h2]
    let Δs : ℝ := v x - v y
    have hΔs_nn : 0 ≤ Δs := sub_nonneg.mpr hvy_le
    have hΔs_le : Δs ≤ c * R₀ / 2 := by
      have h1 := (abs_le.mp (hv_bd x hx)).2
      have h2 := (abs_le.mp (hv_bd y hy)).1
      dsimp [Δs]; linarith only [h1, h2, hδ_le]
    have hνs_lo : c * Δs ≤ ν 2 * (v y - v x) := by
      have heq : ν 2 * (v y - v x) = (-ν 2) * Δs := by dsimp [Δs]; ring
      rw [heq]
      exact mul_le_mul_of_nonneg_right (by linarith only [hν2_le]) hΔs_nn
    have hdx_lt_R₀ : euclidNorm2 (y - x) ≤ R₀ := by
      have hx_n := (mem_euclidBall2_iff_norm hρ_pos).mp hx
      have hy_n := (mem_euclidBall2_iff_norm hρ_pos).mp hy
      simp only [sub_zero] at hx_n hy_n
      have hrew : y - x = y + (-x) := sub_eq_add_neg y x
      have htri := euclidNorm2_add_le y (-x)
      rw [← hrew, euclidNorm2_neg] at htri
      have hcR : c * R₀ ≤ 1 * R₀ := mul_le_mul_of_nonneg_right hc_le1 hR₀.le
      linarith only [htri, hx_n, hy_n, h2ρ_le, hcR, hR₀]
    have hrhs1 : (1 / (2 * R₀)) * euclidSqFin 2 (y - x) ≤ (1 / 2) * euclidNorm2 (y - x) := by
      rw [← sq_euclidNorm2 (y - x), sq]
      have hm := mul_le_mul_of_nonneg_right hdx_lt_R₀ (euclidNorm2_nonneg (y - x))
      have hm2 := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 1 / (2 * R₀))
      have halg : (1 / (2 * R₀)) * (R₀ * euclidNorm2 (y - x)) = (1 / 2) * euclidNorm2 (y - x) := by
        field_simp [ne_of_gt hR₀]
      linarith only [hm2, halg]
    have hrhs2 : (1 / (2 * R₀)) * (v y - v x) ^ 2 ≤ (c / 4) * Δs := by
      have hsq_eq : (v y - v x) ^ 2 = Δs * Δs := by dsimp [Δs]; ring
      rw [hsq_eq]
      have hm := mul_le_mul_of_nonneg_right hΔs_le hΔs_nn
      have hm2 := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 1 / (2 * R₀))
      have halg : (1 / (2 * R₀)) * ((c * R₀ / 2) * Δs) = (c / 4) * Δs := by
        field_simp [ne_of_gt hR₀]; ring
      linarith only [hm2, halg]
    have hcomb : (3 * c / 4) * Δs ≤ (3 / 2) * euclidNorm2 (y - x) := by
      have hadd_r : (1 / (2 * R₀)) * (euclidSqFin 2 (y - x) + (v y - v x) ^ 2) =
          (1 / (2 * R₀)) * euclidSqFin 2 (y - x) + (1 / (2 * R₀)) * (v y - v x) ^ 2 := by ring
      linarith only [hxy, hdot_lo, hνs_lo, hrhs1, hrhs2, hadd_r]
    have hmul := mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ 4 / (3 * c))
    have halg_l : (4 / (3 * c)) * ((3 * c / 4) * Δs) = Δs := by
      field_simp [ne_of_gt hc_pos]
    have halg_r : (4 / (3 * c)) * ((3 / 2) * euclidNorm2 (y - x)) =
        (2 / c) * euclidNorm2 (y - x) := by
      field_simp [ne_of_gt hc_pos]; ring
    linarith only [hmul, halg_l, halg_r]
  have hlip : ∀ x ∈ euclidBall2 0 ρ_x, ∀ y ∈ euclidBall2 0 ρ_x,
      |v y - v x| ≤ (2 / c) * euclidNorm2 (y - x) := by
    intro x hx y hy
    rcases le_total (v y) (v x) with hle | hge
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
      exact hone_side x hx y hy hle
    · rw [abs_of_nonneg (sub_nonneg.mpr hge)]
      have h1 := hone_side y hy x hx hge
      have hsym : euclidNorm2 (x - y) = euclidNorm2 (y - x) := by
        rw [← euclidNorm2_neg (x - y), neg_sub]
      rwa [hsym] at h1
  -- Subgradient support inequality for `F(x) = v x + C' * euclidSqFin 2 x` at every `x ∈ B_x`
  let F : Vec2 → ℝ := fun x => v x + C' * euclidSqFin 2 x
  have hsubgrad : ∀ x ∈ euclidBall2 0 ρ_x, ∃ g_x : Vec2,
      ∀ y ∈ euclidBall2 0 ρ_x, F x + euclidDot2 g_x (y - x) ≤ F y := by
    intro x hx
    obtain ⟨ν, _, hν2_le, hineq⟩ := hnorm_bd x hx
    have hmν2_ge : c ≤ -ν 2 := by linarith only [hν2_le]
    have hmν2_pos : 0 < -ν 2 := lt_of_lt_of_le hc_pos hmν2_ge
    let g_x : Vec2 := (-ν 2)⁻¹ • projVec2 ν + (2 * C') • x
    refine ⟨g_x, fun y hy => ?_⟩
    have hxy := hineq y hy
    conv at hxy => lhs; rw [← splitVec3_projVec2 ν]
    rw [splitVec3_sub, euclidDot3_splitVec3, euclidSq3_splitVec3] at hxy
    have hlip_sq : (v y - v x) ^ 2 ≤ (2 / c) ^ 2 * euclidSqFin 2 (y - x) := by
      rw [← sq_abs (v y - v x), ← sq_euclidNorm2 (y - x)]
      have hl := hlip x hx y hy
      have hm := mul_self_le_mul_self (abs_nonneg _) hl
      linarith only [hm, (by ring : |v y - v x| * |v y - v x| = |v y - v x| ^ 2),
        (by ring : (2 / c) * euclidNorm2 (y - x) * ((2 / c) * euclidNorm2 (y - x)) =
          (2 / c) ^ 2 * (euclidNorm2 (y - x)) ^ 2)]
    have hrhs_le :
        (1 / (2 * R₀)) * (euclidSqFin 2 (y - x) + (v y - v x) ^ 2) ≤
          ((-ν 2) * C') * euclidSqFin 2 (y - x) := by
      have h1 : (1 / (2 * R₀)) * (euclidSqFin 2 (y - x) + (v y - v x) ^ 2) ≤
          ((1 + (2 / c) ^ 2) / (2 * R₀)) * euclidSqFin 2 (y - x) := by
        have hm := mul_le_mul_of_nonneg_left
          (add_le_add_left hlip_sq (euclidSqFin 2 (y - x)))
          (by positivity : 0 ≤ 1 / (2 * R₀))
        have halg : (1 / (2 * R₀)) * (euclidSqFin 2 (y - x) + (2 / c) ^ 2 * euclidSqFin 2 (y - x)) =
            ((1 + (2 / c) ^ 2) / (2 * R₀)) * euclidSqFin 2 (y - x) := by ring
        linarith only [hm, halg]
      have h2 : (1 + (2 / c) ^ 2) / (2 * R₀) ≤ (-ν 2) * C' := by
        have hm := mul_le_mul_of_nonneg_right hmν2_ge hC'_nn
        have halg : c * C' = (1 + (2 / c) ^ 2) / (2 * R₀) := by
          dsimp [C']; field_simp [ne_of_gt hc_pos, ne_of_gt hR₀]
        linarith only [hm, halg]
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (euclidSqFin_nonneg 2 _))
    have hcomb := hxy.trans hrhs_le
    have hmul_inv := mul_le_mul_of_nonneg_left hcomb (inv_nonneg.mpr hmν2_pos.le)
    have hdiv : euclidDot2 ((-ν 2)⁻¹ • projVec2 ν) (y - x) - (v y - v x) ≤
        C' * euclidSqFin 2 (y - x) := by
      have hl : (-ν 2)⁻¹ * (euclidDot2 (projVec2 ν) (y - x) + ν 2 * (v y - v x)) =
          euclidDot2 ((-ν 2)⁻¹ • projVec2 ν) (y - x) - (v y - v x) := by
        unfold euclidDot2
        simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two]
        have hne : -ν 2 ≠ 0 := ne_of_gt hmν2_pos
        have hne' : ν 2 ≠ 0 := fun h0 => hne (by simp [h0])
        field_simp [hne, hne']; ring
      have hr : (-ν 2)⁻¹ * (((-ν 2) * C') * euclidSqFin 2 (y - x)) =
          C' * euclidSqFin 2 (y - x) := by
        have hne : -ν 2 ≠ 0 := ne_of_gt hmν2_pos
        have hne' : ν 2 ≠ 0 := fun h0 => hne (by simp [h0])
        field_simp [hne, hne']
      linarith only [hmul_inv, hl, hr]
    have hsq_id : euclidSqFin 2 y - euclidSqFin 2 x - euclidSqFin 2 (y - x) =
        2 * euclidDot2 x (y - x) := by
      unfold euclidSqFin euclidDot2
      simp only [Pi.sub_apply, Fin.sum_univ_two]; ring
    have hgx_dot : euclidDot2 g_x (y - x) =
        euclidDot2 ((-ν 2)⁻¹ • projVec2 ν) (y - x) + C' * (2 * euclidDot2 x (y - x)) := by
      dsimp [g_x]; unfold euclidDot2
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two]; ring
    dsimp [F]
    have hC_id : C' * (2 * euclidDot2 x (y - x)) =
        C' * euclidSqFin 2 y - C' * euclidSqFin 2 x - C' * euclidSqFin 2 (y - x) := by
      rw [← hsq_id]; ring
    linarith only [hdiv, hgx_dot, hC_id]
  -- Deduce `ConvexOn ℝ (euclidBall2 0 ρ_x) F` from midpoint subgradient support
  refine ⟨hC'_nn, hlip, convex_euclidBall2 0 ρ_x, fun y₁ hy₁ y₂ hy₂ a b ha hb hab => ?_⟩
  let x : Vec2 := a • y₁ + b • y₂
  have hx : x ∈ euclidBall2 0 ρ_x := convex_euclidBall2 0 ρ_x hy₁ hy₂ ha hb hab
  obtain ⟨g_x, hgx⟩ := hsubgrad x hx
  have h1 := mul_le_mul_of_nonneg_left (hgx y₁ hy₁) ha
  have h2 := mul_le_mul_of_nonneg_left (hgx y₂ hy₂) hb
  have hzero_comb : a * euclidDot2 g_x (y₁ - x) + b * euclidDot2 g_x (y₂ - x) = 0 := by
    have hvec : a • (y₁ - x) + b • (y₂ - x) = 0 := by
      dsimp [x]; ext i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
      calc a * (y₁ i - (a * y₁ i + b * y₂ i)) + b * (y₂ i - (a * y₁ i + b * y₂ i))
          = (1 - (a + b)) * (a * y₁ i + b * y₂ i) := by ring
        _ = 0 := by rw [hab, sub_self, zero_mul]
    have hlin : a * euclidDot2 g_x (y₁ - x) + b * euclidDot2 g_x (y₂ - x) =
        euclidDot2 g_x (a • (y₁ - x) + b • (y₂ - x)) := by
      unfold euclidDot2
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two]; ring
    rw [hlin, hvec]; unfold euclidDot2; simp
  have hab_F : a * F x + b * F x = F x := by rw [← add_mul, hab, one_mul]
  simp only [smul_eq_mul]
  change F x ≤ a * F y₁ + b * F y₂
  linarith only [h1, h2, hzero_comb, hab_F]

/-- Adding a nonnegative multiple `K * euclidSqFin 2 x` (`0 ≤ K`) preserves `ConvexOn`. -/
lemma convexOn_add_nonneg_euclidSq2
    {s : Set Vec2} {f : Vec2 → ℝ} (hf : ConvexOn ℝ s f) {K : ℝ} (hK : 0 ≤ K) :
    ConvexOn ℝ s (fun x => f x + K * euclidSqFin 2 x) := by
  refine ⟨hf.1, fun x hx y hy a b ha hb hab => ?_⟩
  have h1 := hf.2 hx hy ha hb hab
  simp only [smul_eq_mul] at h1 ⊢
  have hsq_conv : euclidSqFin 2 (a • x + b • y) ≤ a * euclidSqFin 2 x + b * euclidSqFin 2 y := by
    have hdiff : (a * euclidSqFin 2 x + b * euclidSqFin 2 y) - euclidSqFin 2 (a • x + b • y) =
        a * b * euclidSqFin 2 (x - y) := by
      unfold euclidSqFin
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two]
      calc (a * (x 0 ^ 2 + x 1 ^ 2) + b * (y 0 ^ 2 + y 1 ^ 2)) -
            ((a * x 0 + b * y 0) ^ 2 + (a * x 1 + b * y 1) ^ 2)
          = (a + b) * (a * (x 0 ^ 2 + x 1 ^ 2) + b * (y 0 ^ 2 + y 1 ^ 2)) -
            ((a * x 0 + b * y 0) ^ 2 + (a * x 1 + b * y 1) ^ 2) := by rw [hab, one_mul]
        _ = a * b * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by ring
    have hnn : 0 ≤ a * b * euclidSqFin 2 (x - y) :=
      mul_nonneg (mul_nonneg ha hb) (euclidSqFin_nonneg 2 _)
    linarith only [hdiff, hnn]
  have h2 := mul_le_mul_of_nonneg_left hsq_conv hK
  linarith only [h1, h2, (by ring : K * (a * euclidSqFin 2 x + b * euclidSqFin 2 y) =
    a * (K * euclidSqFin 2 x) + b * (K * euclidSqFin 2 y))]



/-- Frontier criterion for a vertical boundary point `(x, s₀) ∈ A`: if `(x, s₀) ∈ A` and there is
`δ > 0` such that `(x, s₀ + σ * t) ∉ A` for all `t ∈ (0, δ]` (`σ ∈ {-1, 1}`), then
`splitVec3 x s₀ ∈ frontier A`. -/
lemma mem_frontier_of_vertical_exterior_ray3
    {A : Set Vec3} (hA_closed : IsClosed A) {x : Vec2} {s₀ σ δ : ℝ}
    (hmem : splitVec3 x s₀ ∈ A) (hδ : 0 < δ) (hσ : |σ| = 1)
    (hext : ∀ t ∈ Set.Ioc (0 : ℝ) δ, splitVec3 x (s₀ + σ * t) ∉ A) :
    splitVec3 x s₀ ∈ frontier A := by
  rw [frontier_eq_closure_inter_closure, hA_closed.closure_eq]
  refine ⟨hmem, _root_.mem_closure_iff.mpr fun U hU hpU => ?_⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU (splitVec3 x s₀) hpU
  let t : ℝ := min δ (ε / 2)
  have ht_pos : 0 < t := lt_min hδ (half_pos hε)
  have ht_mem : t ∈ Set.Ioc (0 : ℝ) δ := ⟨ht_pos, min_le_left _ _⟩
  refine ⟨splitVec3 x (s₀ + σ * t), hball ?_, hext t ht_mem⟩
  rw [mem_ball, dist_eq_norm]
  have hdiff : splitVec3 x (s₀ + σ * t) - splitVec3 x s₀ = splitVec3 0 (σ * t) := by
    rw [splitVec3_sub]; simp
  rw [hdiff]
  have hnorm_le := norm_pi_le_euclidNorm3 (splitVec3 0 (σ * t))
  have hn : euclidNorm3 (splitVec3 0 (σ * t)) = t := by
    rw [euclidNorm3_eq_sqrt, euclidSq3_splitVec3, euclidSq2_zero, zero_add,
      Real.sqrt_sq_eq_abs, abs_mul, hσ, one_mul, abs_of_pos ht_pos]
  rw [hn] at hnorm_le
  have ht_le : t ≤ ε / 2 := min_le_right _ _
  linarith only [hnorm_le, ht_le, hε]

/-- A neighbourhood of all unit normals at the origin contains the unit normals
at nearby boundary points. The graph and slab cases use different neighbourhoods. -/
private lemma nearby_unit_normals
    {H₁ : Set Vec3} {r₀ r_amb : ℝ} (hr₀_pos : 0 < r₀) (hr_amb_pos : 0 < r_amb)
    (h0 : (0 : Vec3) ∈ frontier H₁ ∩ euclidBall3 0 (r₀ / 2))
    (hfed3 : ∀ {p : Vec3}, p ∈ frontier H₁ ∩ euclidBall3 0 (r₀ / 2) →
      ∀ (p_seq α_seq : ℕ → Vec3) (α : Vec3),
        (∀ k : ℕ, p_seq k ∈ frontier H₁ ∩ euclidBall3 0 (r₀ / 2) ∧
          α_seq k ∈ extNormalCone3 H₁ (p_seq k)) →
        Tendsto p_seq atTop (𝓝 p) → Tendsto α_seq atTop (𝓝 α) →
        α ∈ extNormalCone3 H₁ p)
    (A : Vec3 → Prop)
    (hA : ∀ ν ∈ extNormalCone3 H₁ 0, euclidSqFin 3 ν = 1 → ∀ᶠ w in 𝓝 ν, A w) :
    ∃ δ : ℝ, 0 < δ ∧ δ < min (r₀ / 2) r_amb ∧
      ∀ p ∈ frontier H₁ ∩ euclidBall3 0 δ,
        ∀ ν ∈ extNormalCone3 H₁ p, euclidSqFin 3 ν = 1 → A ν := by
  by_contra hno
  push Not at hno
  let R := min (r₀ / 2) r_amb
  have hR : 0 < R := lt_min (half_pos hr₀_pos) hr_amb_pos
  let δ (k : ℕ) := min (R / 2) (1 / ((k : ℝ) + 1))
  have hδ (k) : 0 < δ k := lt_min (half_pos hR) (by positivity)
  have hlt (k) : δ k < R := (min_le_left _ _).trans_lt (half_lt_self hR)
  choose p hp ν hν hsq hbad using fun k => hno (δ k) (hδ k) (hlt k)
  have hnorm (k) : euclidNorm3 (p k - 0) < δ k :=
    (mem_euclidBall3_iff_norm (hδ k)).mp (hp k).2
  have hp0 : Tendsto p atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun k => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    have hk := hnorm k
    rw [sub_zero] at hk
    exact (norm_pi_le_euclidNorm3 (p k)).trans (hk.le.trans (min_le_right _ _))
  obtain ⟨v, φ, hφ, hv, hlim⟩ := exists_subseq_unit_vec3 hsq
  have hv0 : v ∈ extNormalCone3 H₁ 0 := by
    refine hfed3 h0 (p ∘ φ) (ν ∘ φ) v (fun k => ?_) (hp0.comp hφ.tendsto_atTop) hlim
    exact ⟨⟨(hp (φ k)).1, (mem_euclidBall3_iff_norm (half_pos hr₀_pos)).mpr
      ((hnorm _).trans ((hlt _).trans_le (min_le_left _ _)))⟩, hν (φ k)⟩
  obtain ⟨k, hk⟩ := (hlim.eventually (hA v hv0 hv)).exists
  exact hbad (φ k) hk

/-- **Positive-Reach Single-Graph Theorem `(4.37)–(4.38)`** (geometric core of Radu Lemma 4.5(i)):
if `H₁ ⊆ ℝ³` is closed with `0 ∈ frontier H₁`, has positive local reach `R₀` on
`euclidBall3 0 (r₀ / 2)` (`4 * R₀ < r₀`), and every unit `ν ∈ extNormalCone3 H₁ 0` satisfies
`ν 2 < -2 * c` (`0 < c ≤ 1 / 2`), then near `0` the set `H₁` is the epigraph `{s ≥ v(x)}` of a
`(2 / c)`-Lipschitz function `v` (`v 0 = 0`, `|v x| ≤ δ_s / 2`) such that
`x ↦ v x + C' * euclidSqFin 2 x` is convex. -/
lemma positive_reach_semiconvex_graph_of_lower_normals3
    {H₁ : Set Vec3} (hH₁_closed : IsClosed H₁) (h0_fr : (0 : Vec3) ∈ frontier H₁)
    {r₀ R₀ c r_amb : ℝ} (hr₀_pos : 0 < r₀) (hR₀_pos : 0 < R₀) (_h4R₀_lt : 4 * R₀ < r₀)
    (hc_pos : 0 < c) (hc_le : c ≤ 1 / 2) (hr_amb_pos : 0 < r_amb)
    (hfed1 : ∀ p ∈ frontier H₁ ∩ euclidBall3 0 (r₀ / 2), ∀ ν : Vec3, euclidSqFin 3 ν = 1 →
      (ν ∈ extNormalCone3 H₁ p ↔ ∀ y ∈ H₁, R₀ ^ 2 ≤ euclidSqFin 3 (y - (p + R₀ • ν))) ∧
      (ν ∈ extNormalCone3 H₁ p →
        ∀ y ∈ H₁, euclidDot3 ν (y - p) ≤ (1 / (2 * R₀)) * euclidSqFin 3 (y - p)))
    (hfed2 : ∀ p ∈ frontier H₁ ∩ euclidBall3 0 (r₀ / 2),
      ∃ ν ∈ extNormalCone3 H₁ p, euclidSqFin 3 ν = 1)
    (hfed3 : ∀ {p : Vec3}, p ∈ frontier H₁ ∩ euclidBall3 0 (r₀ / 2) →
      ∀ (p_seq α_seq : ℕ → Vec3) (α : Vec3),
        (∀ k : ℕ, p_seq k ∈ frontier H₁ ∩ euclidBall3 0 (r₀ / 2) ∧
          α_seq k ∈ extNormalCone3 H₁ (p_seq k)) →
        Tendsto p_seq atTop (𝓝 p) → Tendsto α_seq atTop (𝓝 α) →
        α ∈ extNormalCone3 H₁ p)
    (h0_lower : ∀ ν ∈ extNormalCone3 H₁ 0, euclidSqFin 3 ν = 1 → ν 2 < -2 * c) :
    ∃ (ρ_x δ_s C' K_lip : ℝ) (v : Vec2 → ℝ),
      0 < ρ_x ∧ 0 < δ_s ∧ 0 ≤ C' ∧ 0 < K_lip ∧
      (∀ x ∈ euclidBall2 0 ρ_x, ∀ s ∈ Set.Ioo (-δ_s) δ_s,
        splitVec3 x s ∈ euclidBall3 0 r_amb) ∧
      v 0 = 0 ∧
      (∀ x ∈ euclidBall2 0 ρ_x, |v x| ≤ δ_s / 2) ∧
      (∀ x ∈ euclidBall2 0 ρ_x, ∀ y ∈ euclidBall2 0 ρ_x,
        |v y - v x| ≤ K_lip * euclidNorm2 (y - x)) ∧
      ConvexOn ℝ (euclidBall2 0 ρ_x) (fun x => v x + C' * euclidSqFin 2 x) ∧
      (∀ x ∈ euclidBall2 0 ρ_x, ∀ s ∈ Set.Ioo (-δ_s) δ_s,
        (splitVec3 x s ∈ H₁ ↔ v x ≤ s)) ∧
      (∀ x ∈ euclidBall2 0 ρ_x, ∀ s ∈ Set.Ioo (-δ_s) δ_s,
        (splitVec3 x s ∈ frontier H₁ ↔ s = v x)) := by
  have h0_H₁ : (0 : Vec3) ∈ H₁ := by rw [← hH₁_closed.closure_eq]; exact h0_fr.1
  have hc_le1 : c ≤ 1 := by linarith only [hc_le]
  have h0_r2 : (0 : Vec3) ∈ frontier H₁ ∩ euclidBall3 0 (r₀ / 2) :=
    ⟨h0_fr, (mem_euclidBall3_iff_norm (half_pos hr₀_pos)).mpr
      (by rw [sub_zero, (euclidNorm3_eq_zero_iff 0).mpr rfl]; exact half_pos hr₀_pos)⟩
  -- Step 1: Sequential compactness gives `δ₁ > 0` where every unit exterior normal has `ν 2 ≤ -c`
  obtain ⟨δ₁, hδ₁_pos, hδ₁_lt, hν2_le_mc⟩ :=
    nearby_unit_normals hr₀_pos hr_amb_pos h0_r2 hfed3 (fun ν => ν 2 ≤ -c) (by
      intro v hv hsq
      have hlt : v 2 < -c := by linarith only [h0_lower v hv hsq, hc_pos]
      exact (((continuous_apply (2 : Fin 3)).tendsto v).eventually (gt_mem_nhds hlt)).mono
        fun _ h => le_of_lt h)
  have hδ₁_lt_r2 : δ₁ < r₀ / 2 := hδ₁_lt.trans_le (min_le_left _ _)
  let e₃ : Vec3 := splitVec3 0 1
  have he₃_norm : euclidNorm3 e₃ = 1 := by
    rw [euclidNorm3_eq_sqrt, euclidSq3_splitVec3, euclidSq2_zero]; norm_num
  -- Step 2: Upward vertical ray `p + t • e₃ ∈ H₁` for `p ∈ frontier H₁ ∩ euclidBall3 0 (δ₁ / 2)`
  have hup_ray :
      ∀ p ∈ frontier H₁ ∩ euclidBall3 0 (δ₁ / 2),
        ∀ t ∈ Set.Ioc (0 : ℝ) (min (δ₁ / 4) (c * R₀ / 4)),
          p + t • e₃ ∈ H₁ := by
    intro p ⟨hp_fr, hp_ball⟩ t ⟨ht_pos, ht_le⟩
    have hp_H₁ : p ∈ H₁ := by rw [← hH₁_closed.closure_eq]; exact hp_fr.1
    have hp_norm := (mem_euclidBall3_iff_norm (half_pos hδ₁_pos)).mp hp_ball
    simp only [sub_zero] at hp_norm
    by_contra hz_notH
    obtain ⟨q, ν_q, d, _, hq_fr, hd_pos, hd_le_zp, _, hνq_sq, hνq_cone, hz_eq⟩ :=
      frontier_and_unit_normal_of_nearest_proj3 hH₁_closed hp_H₁ hz_notH
    have hzp_norm : euclidNorm3 ((p + t • e₃) - p) = t := by
      have : (p + t • e₃) - p = t • e₃ := by abel
      rw [this, euclidNorm3_smul, abs_of_pos ht_pos, he₃_norm, mul_one]
    rw [hzp_norm] at hd_le_zp
    have hνq_norm : euclidNorm3 ν_q = 1 := by rw [euclidNorm3_eq_sqrt, hνq_sq, Real.sqrt_one]
    have hpq_eq : p - q = d • ν_q + (-t) • e₃ := by
      ext i
      have hi := congr_fun hz_eq i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
      linarith only [hi]
    have hpq_norm : euclidNorm3 (p - q) ≤ 2 * t := by
      rw [hpq_eq]
      have h1 := euclidNorm3_add_le (d • ν_q) ((-t) • e₃)
      rw [euclidNorm3_smul, euclidNorm3_smul, abs_of_pos hd_pos, abs_neg, abs_of_pos ht_pos,
        hνq_norm, he₃_norm, mul_one, mul_one] at h1
      linarith only [h1, hd_le_zp]
    have hq_norm : euclidNorm3 q < δ₁ := by
      have hrew : q = p + (-(p - q)) := by abel
      have h1 := euclidNorm3_add_le p (-(p - q))
      rw [← hrew, euclidNorm3_neg] at h1
      have ht_δ : t ≤ δ₁ / 4 := ht_le.trans (min_le_left _ _)
      linarith only [h1, hp_norm, hpq_norm, ht_δ]
    have hq_δ₁ : q ∈ frontier H₁ ∩ euclidBall3 0 δ₁ :=
      ⟨hq_fr, (mem_euclidBall3_iff_norm hδ₁_pos).mpr (by simpa only [sub_zero] using hq_norm)⟩
    have hq_r2 : q ∈ frontier H₁ ∩ euclidBall3 0 (r₀ / 2) :=
      ⟨hq_fr, (mem_euclidBall3_iff_norm (half_pos hr₀_pos)).mpr
        (by simp only [sub_zero]; linarith only [hq_norm, hδ₁_lt_r2])⟩
    have hνq2 : ν_q 2 ≤ -c := hν2_le_mc q hq_δ₁ ν_q hνq_cone hνq_sq
    have hineq := ((hfed1 q hq_r2 ν_q hνq_sq).2 hνq_cone) p hp_H₁
    have hdot_lo : c * t < euclidDot3 ν_q (p - q) := by
      have hexp : euclidDot3 ν_q (p - q) = d * euclidDot3 ν_q ν_q + (-t) * euclidDot3 ν_q e₃ := by
        rw [hpq_eq]; unfold euclidDot3
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
      have he3_dot : euclidDot3 ν_q e₃ = ν_q 2 := by
        dsimp [e₃, splitVec3]; unfold euclidDot3; simp [Fin.sum_univ_three]
      rw [hexp, euclidDot3_self, hνq_sq, mul_one, he3_dot]
      have hm := mul_le_mul_of_nonneg_right (by linarith only [hνq2] : c ≤ -ν_q 2) ht_pos.le
      linarith only [hm, hd_pos, (by ring : (-t) * ν_q 2 = (-ν_q 2) * t)]
    have hrhs_hi : (1 / (2 * R₀)) * euclidSqFin 3 (p - q) ≤ (c / 2) * t := by
      rw [← sq_euclidNorm3']
      have hsq : (euclidNorm3 (p - q)) ^ 2 ≤ 4 * t ^ 2 := by
        have hm := mul_self_le_mul_self (euclidNorm3_nonneg _) hpq_norm
        linarith only [hm, (by ring : (euclidNorm3 (p - q)) * (euclidNorm3 (p - q)) =
          (euclidNorm3 (p - q)) ^ 2), (by ring : (2 * t) * (2 * t) = 4 * t ^ 2)]
      have h1 := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 1 / (2 * R₀))
      have ht_cR : t ≤ c * R₀ / 4 := ht_le.trans (min_le_right _ _)
      have h2 := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right ht_cR ht_pos.le) (by positivity : 0 ≤ 2 / R₀)
      have halg1 : (1 / (2 * R₀)) * (4 * t ^ 2) = (2 / R₀) * (t * t) := by
        field_simp [ne_of_gt hR₀_pos]; ring
      have halg2 : (2 / R₀) * ((c * R₀ / 4) * t) = (c / 2) * t := by
        field_simp [ne_of_gt hR₀_pos]; ring
      linarith only [h1, h2, halg1, halg2]
    have hct_pos : 0 < c * t := mul_pos hc_pos ht_pos
    linarith only [hineq, hdot_lo, hrhs_hi, hct_pos]
  -- Step 3: Box sizes `δ_s, ρ_x` and lower/upper barriers on `euclidBall2 0 ρ_x`
  let δ_s : ℝ := min (min (δ₁ / 8) (r_amb / 4)) (c * R₀ / 16)
  have hδ_s_pos : 0 < δ_s := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hδ_s_le_δ₁ : δ_s ≤ δ₁ / 8 := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_s_le_amb : δ_s ≤ r_amb / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_s_le_cR : δ_s ≤ c * R₀ / 16 := min_le_right _ _
  let ρ_x : ℝ := (c / 4) * δ_s
  have hρ_x_pos : 0 < ρ_x := mul_pos (by positivity) hδ_s_pos
  have hρ_le_δs4 : ρ_x ≤ δ_s / 4 := by
    dsimp [ρ_x]
    have hm := mul_le_mul_of_nonneg_right hc_le1 hδ_s_pos.le
    linarith only [hm]
  have hbox_in_amb :
      ∀ x ∈ euclidBall2 0 ρ_x, ∀ s ∈ Set.Ioo (-δ_s) δ_s,
        splitVec3 x s ∈ euclidBall3 0 r_amb := by
    intro x hx s hs
    refine ⟨hr_amb_pos, ?_⟩
    simp only [sub_zero, euclidSq3_splitVec3]
    have hxn := (mem_euclidBall2_iff_norm hρ_x_pos).mp hx
    simp only [sub_zero] at hxn
    have h1 : euclidSqFin 2 x < (r_amb / 4) ^ 2 := by
      rw [← sq_euclidNorm2]
      exact sq_lt_sq' (by linarith only [euclidNorm2_nonneg x, hr_amb_pos])
        (by linarith only [hxn, hρ_le_δs4, hδ_s_le_amb, hr_amb_pos])
    have h2 : s ^ 2 < (r_amb / 4) ^ 2 :=
      sq_lt_sq' (by linarith only [hs.1, hδ_s_le_amb, hr_amb_pos])
        (by linarith only [hs.2, hδ_s_le_amb, hr_amb_pos])
    nlinarith only [h1, h2, hr_amb_pos]
  obtain ⟨ν₀, hν₀_cone, hν₀_sq⟩ := hfed2 0 h0_r2
  have hν₀_2 : ν₀ 2 ≤ -c :=
    hν2_le_mc 0 ⟨h0_fr, (mem_euclidBall3_iff_norm hδ₁_pos).mpr
      (by simp [(euclidNorm3_eq_zero_iff 0).mpr rfl]; exact hδ₁_pos)⟩ ν₀ hν₀_cone hν₀_sq
  have hlow_barrier :
      ∀ x ∈ euclidBall2 0 ρ_x, ∀ t ∈ Set.Icc (δ_s / 2) δ_s,
        splitVec3 x (-t) ∉ H₁ := by
    intro x hx t ⟨ht_lo, ht_hi⟩ hmem
    have hineq := ((hfed1 0 h0_r2 ν₀ hν₀_sq).2 hν₀_cone) (splitVec3 x (-t)) hmem
    simp only [sub_zero] at hineq
    conv at hineq => lhs; rw [← splitVec3_projVec2 ν₀]
    rw [euclidDot3_splitVec3, euclidSq3_splitVec3] at hineq
    have hxn := (mem_euclidBall2_iff_norm hρ_x_pos).mp hx
    simp only [sub_zero] at hxn
    have hproj_le1 : euclidNorm2 (projVec2 ν₀) ≤ 1 := by
      have h3 := hν₀_sq
      unfold euclidSqFin at h3
      have h2 : euclidSqFin 2 (projVec2 ν₀) ≤ 1 := by
        unfold euclidSqFin projVec2
        simp only [Fin.sum_univ_three, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one] at h3 ⊢
        linarith only [h3, sq_nonneg (ν₀ 2)]
      unfold euclidNorm2; exact (Real.sqrt_le_sqrt h2).trans_eq Real.sqrt_one
    have hdot_lo : -ρ_x ≤ euclidDot2 (projVec2 ν₀) x := by
      have h1 := (neg_le_abs _).trans (abs_euclidDot2_le (projVec2 ν₀) x)
      have h2 := mul_le_mul hproj_le1 hxn.le (euclidNorm2_nonneg x) zero_le_one
      linarith only [h1, h2]
    have ht_pos : 0 < t := by linarith only [hδ_s_pos, ht_lo]
    have hνt_lo : c * t ≤ ν₀ 2 * (-t) := by
      have : ν₀ 2 * (-t) = (-ν₀ 2) * t := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right (by linarith only [hν₀_2]) ht_pos.le
    have hρ_ct : ρ_x ≤ (c / 2) * t := by
      dsimp [ρ_x]
      have hm := mul_le_mul_of_nonneg_left ht_lo (by positivity : 0 ≤ c / 2)
      linarith only [hm]
    have hx2_le_t2 : euclidSqFin 2 x ≤ t ^ 2 := by
      rw [← sq_euclidNorm2]
      have hle_t : euclidNorm2 x ≤ t := by linarith only [hxn, hρ_le_δs4, ht_lo, hδ_s_pos]
      exact sq_le_sq' (by linarith only [euclidNorm2_nonneg x, ht_pos]) hle_t
    have hrhs_hi : (1 / (2 * R₀)) * (euclidSqFin 2 x + (-t) ^ 2) ≤ (c / 16) * t := by
      rw [neg_sq]
      have h1 := mul_le_mul_of_nonneg_left
        (add_le_add_right hx2_le_t2 (t ^ 2)) (by positivity : 0 ≤ 1 / (2 * R₀))
      have ht_cR : t ≤ c * R₀ / 16 := ht_hi.trans hδ_s_le_cR
      have h2 := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right ht_cR ht_pos.le) (by positivity : 0 ≤ 1 / R₀)
      have halg1 : (1 / (2 * R₀)) * (t ^ 2 + t ^ 2) = (1 / R₀) * (t * t) := by
        field_simp [ne_of_gt hR₀_pos]; ring
      have halg2 : (1 / R₀) * ((c * R₀ / 16) * t) = (c / 16) * t := by
        field_simp [ne_of_gt hR₀_pos]
      linarith only [h1, h2, halg1, halg2]
    have hct_pos : 0 < c * t := mul_pos hc_pos ht_pos
    linarith only [hineq, hdot_lo, hνt_lo, hρ_ct, hrhs_hi, hct_pos]
  have hhigh_barrier : ∀ x ∈ euclidBall2 0 ρ_x, splitVec3 x (δ_s / 2) ∈ H₁ := by
    intro x hx
    let z_hi : Vec3 := splitVec3 x (δ_s / 2)
    by_contra hnotH
    obtain ⟨q, ν_q, d, _, hq_fr, hd_pos, hd_le_z0, _, hνq_sq, hνq_cone, hz_eq⟩ :=
      frontier_and_unit_normal_of_nearest_proj3 hH₁_closed h0_H₁ hnotH
    simp only [sub_zero] at hd_le_z0
    have hxn := (mem_euclidBall2_iff_norm hρ_x_pos).mp hx
    simp only [sub_zero] at hxn
    have hz_norm : euclidNorm3 z_hi < δ_s := by
      rw [euclidNorm3_eq_sqrt, euclidSq3_splitVec3, ← sq_euclidNorm2]
      have hx_sq : (euclidNorm2 x) ^ 2 < (δ_s / 4) ^ 2 :=
        sq_lt_sq' (by linarith only [euclidNorm2_nonneg x, hδ_s_pos])
          (hxn.trans_le hρ_le_δs4)
      refine (Real.sqrt_lt_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _)) ?_).trans_eq
        (Real.sqrt_sq hδ_s_pos.le)
      nlinarith only [hx_sq, hδ_s_pos]
    have hd_lt_δs : d < δ_s := hd_le_z0.trans_lt hz_norm
    have hνq_norm : euclidNorm3 ν_q = 1 := by rw [euclidNorm3_eq_sqrt, hνq_sq, Real.sqrt_one]
    have h0q_eq : (0 : Vec3) - q = d • ν_q + (-z_hi) := by
      ext i
      have hi := congr_fun hz_eq i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, Pi.zero_apply,
        smul_eq_mul] at hi ⊢
      linarith only [hi]
    have h0q_norm : euclidNorm3 ((0 : Vec3) - q) < 2 * δ_s := by
      rw [h0q_eq]
      have h1 := euclidNorm3_add_le (d • ν_q) (-z_hi)
      rw [euclidNorm3_smul, abs_of_pos hd_pos, hνq_norm, mul_one, euclidNorm3_neg] at h1
      linarith only [h1, hd_lt_δs, hz_norm]
    have hq_norm : euclidNorm3 q < 2 * δ_s := by
      simpa only [zero_sub, euclidNorm3_neg] using h0q_norm
    have hq_δ₁ : q ∈ frontier H₁ ∩ euclidBall3 0 δ₁ :=
      ⟨hq_fr, (mem_euclidBall3_iff_norm hδ₁_pos).mpr
        (by simp only [sub_zero]; linarith only [hq_norm, hδ_s_le_δ₁, hδ₁_pos])⟩
    have hq_r2 : q ∈ frontier H₁ ∩ euclidBall3 0 (r₀ / 2) :=
      ⟨hq_fr, (mem_euclidBall3_iff_norm (half_pos hr₀_pos)).mpr
        (by simp only [sub_zero]; linarith only [hq_norm, hδ_s_le_δ₁, hδ₁_pos, hδ₁_lt_r2])⟩
    have hνq2 : ν_q 2 ≤ -c := hν2_le_mc q hq_δ₁ ν_q hνq_cone hνq_sq
    have hineq := ((hfed1 q hq_r2 ν_q hνq_sq).2 hνq_cone) 0 h0_H₁
    have hproj_le1 : euclidNorm2 (projVec2 ν_q) ≤ 1 := by
      have h3 := hνq_sq
      unfold euclidSqFin at h3
      have h2 : euclidSqFin 2 (projVec2 ν_q) ≤ 1 := by
        unfold euclidSqFin projVec2
        simp only [Fin.sum_univ_three, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one] at h3 ⊢
        linarith only [h3, sq_nonneg (ν_q 2)]
      unfold euclidNorm2; exact (Real.sqrt_le_sqrt h2).trans_eq Real.sqrt_one
    have hdot_lo : (c / 4) * δ_s < euclidDot3 ν_q ((0 : Vec3) - q) := by
      have hexp : euclidDot3 ν_q ((0 : Vec3) - q) =
          d * euclidDot3 ν_q ν_q - euclidDot3 ν_q z_hi := by
        rw [h0q_eq]; unfold euclidDot3
        simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, Fin.sum_univ_three]; ring
      rw [hexp, euclidDot3_self, hνq_sq, mul_one]
      have hz_dot : euclidDot3 ν_q z_hi =
          euclidDot2 (projVec2 ν_q) x + ν_q 2 * (δ_s / 2) := by
        dsimp [z_hi]; conv_lhs => rw [← splitVec3_projVec2 ν_q]
        exact euclidDot3_splitVec3 (projVec2 ν_q) x (ν_q 2) (δ_s / 2)
      rw [hz_dot]
      have hdx_hi : euclidDot2 (projVec2 ν_q) x ≤ ρ_x := by
        have h1 := (le_abs_self _).trans (abs_euclidDot2_le (projVec2 ν_q) x)
        have h2 := mul_le_mul hproj_le1 hxn.le (euclidNorm2_nonneg x) zero_le_one
        linarith only [h1, h2]
      have hνs_lo : (c / 2) * δ_s ≤ -(ν_q 2 * (δ_s / 2)) := by
        have hm := mul_le_mul_of_nonneg_right (by linarith only [hνq2] : c ≤ -ν_q 2)
          (half_pos hδ_s_pos).le
        linarith only [hm, (by ring : -(ν_q 2 * (δ_s / 2)) = (-ν_q 2) * (δ_s / 2)),
          (by ring : c * (δ_s / 2) = (c / 2) * δ_s)]
      have hρ_def : ρ_x = (c / 4) * δ_s := rfl
      linarith only [hd_pos, hdx_hi, hνs_lo, hρ_def]
    have hrhs_hi : (1 / (2 * R₀)) * euclidSqFin 3 ((0 : Vec3) - q) ≤ (c / 8) * δ_s := by
      rw [← sq_euclidNorm3']
      have hsq : (euclidNorm3 ((0 : Vec3) - q)) ^ 2 ≤ 4 * δ_s ^ 2 := by
        have hm := mul_self_le_mul_self (euclidNorm3_nonneg _) h0q_norm.le
        linarith only [hm,
          (by ring : euclidNorm3 ((0 : Vec3) - q) * euclidNorm3 ((0 : Vec3) - q) =
            (euclidNorm3 ((0 : Vec3) - q)) ^ 2),
          (by ring : (2 * δ_s) * (2 * δ_s) = 4 * δ_s ^ 2)]
      have h1 := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 1 / (2 * R₀))
      have h2 := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hδ_s_le_cR hδ_s_pos.le) (by positivity : 0 ≤ 2 / R₀)
      have halg1 : (1 / (2 * R₀)) * (4 * δ_s ^ 2) = (2 / R₀) * (δ_s * δ_s) := by
        field_simp [ne_of_gt hR₀_pos]; ring
      have halg2 : (2 / R₀) * ((c * R₀ / 16) * δ_s) = (c / 8) * δ_s := by
        field_simp [ne_of_gt hR₀_pos]; ring
      linarith only [h1, h2, halg1, halg2]
    have hcδ_pos : 0 < c * δ_s := mul_pos hc_pos hδ_s_pos
    linarith only [hineq, hdot_lo, hrhs_hi, hcδ_pos]
  -- Step 4: Define `v x = sInf {s ∈ [-δ_s, δ_s] | (x, s) ∈ H₁}` on `euclidBall2 0 ρ_x`
  let S_slice : Vec2 → Set ℝ := fun x => {s ∈ Set.Icc (-δ_s) δ_s | splitVec3 x s ∈ H₁}
  let v : Vec2 → ℝ := fun x => sInf (S_slice x)
  have hv_props : ∀ x ∈ euclidBall2 0 ρ_x,
      |v x| ≤ δ_s / 2 ∧
      splitVec3 x (v x) ∈ H₁ ∧
      splitVec3 x (v x) ∈ frontier H₁ ∧
      (∀ s ∈ Set.Ioo (-δ_s) δ_s, (splitVec3 x s ∈ H₁ ↔ v x ≤ s)) := by
    intro x hx
    have hS_closed : IsClosed (S_slice x) := by
      have hc : Continuous (fun s : ℝ => splitVec3 x s) :=
        continuous_splitVec3.comp (continuous_const.prodMk continuous_id)
      exact isClosed_Icc.inter (hH₁_closed.preimage hc)
    have hS_bdd : BddBelow (S_slice x) := ⟨-δ_s, fun _ hs => hs.1.1⟩
    have hhi_mem : δ_s / 2 ∈ S_slice x :=
      ⟨⟨by linarith only [hδ_s_pos], by linarith only [hδ_s_pos]⟩, hhigh_barrier x hx⟩
    have hS_ne : (S_slice x).Nonempty := ⟨δ_s / 2, hhi_mem⟩
    have hv_mem : v x ∈ S_slice x := hS_closed.csInf_mem hS_ne hS_bdd
    have hv_le_half : v x ≤ δ_s / 2 := csInf_le hS_bdd hhi_mem
    have hhalf_le_v : -(δ_s / 2) ≤ v x := by
      refine le_csInf hS_ne fun s hs => ?_
      by_contra hlt; push Not at hlt
      have ht_mem : -s ∈ Set.Icc (δ_s / 2) δ_s :=
        ⟨by linarith only [hlt], by linarith only [hs.1.1]⟩
      have hnot := hlow_barrier x hx (-s) ht_mem
      rw [neg_neg] at hnot
      exact hnot hs.2
    have hv_abs : |v x| ≤ δ_s / 2 := abs_le.mpr ⟨hhalf_le_v, hv_le_half⟩
    have hv_fr : splitVec3 x (v x) ∈ frontier H₁ := by
      refine mem_frontier_of_vertical_exterior_ray3 hH₁_closed hv_mem.2 (half_pos hδ_s_pos)
        (by norm_num : |(-1 : ℝ)| = 1) fun t ⟨ht_pos, ht_le⟩ => ?_
      intro hmem
      have hs_Icc : v x + (-1) * t ∈ Set.Icc (-δ_s) δ_s :=
        ⟨by linarith only [hhalf_le_v, ht_le], by linarith only [hv_le_half, ht_pos, hδ_s_pos]⟩
      have hle := csInf_le hS_bdd ⟨hs_Icc, hmem⟩
      change v x ≤ v x + (-1) * t at hle
      linarith only [hle, ht_pos]
    refine ⟨hv_abs, hv_mem.2, hv_fr, fun s hs => ?_⟩
    constructor
    · intro hsH
      exact csInf_le hS_bdd ⟨⟨hs.1.le, hs.2.le⟩, hsH⟩
    · intro hle
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact hv_mem.2
      · have hp_ball : splitVec3 x (v x) ∈ euclidBall3 0 (δ₁ / 2) := by
          refine ⟨half_pos hδ₁_pos, ?_⟩
          simp only [sub_zero, euclidSq3_splitVec3]
          have hxn := (mem_euclidBall2_iff_norm hρ_x_pos).mp hx
          simp only [sub_zero] at hxn
          have h1 : euclidSqFin 2 x < (δ₁ / 8) ^ 2 := by
            rw [← sq_euclidNorm2]
            exact sq_lt_sq' (by linarith only [euclidNorm2_nonneg x, hδ₁_pos])
              (by linarith only [hxn, hρ_le_δs4, hδ_s_le_δ₁, hδ₁_pos])
          have h2 : (v x) ^ 2 ≤ (δ₁ / 8) ^ 2 := by
            rw [← sq_abs (v x)]
            exact sq_le_sq' (by linarith only [abs_nonneg (v x), hδ₁_pos])
              (by linarith only [hv_abs, hδ_s_le_δ₁, hδ₁_pos])
          nlinarith only [h1, h2, hδ₁_pos]
        have ht_mem : s - v x ∈ Set.Ioc (0 : ℝ) (min (δ₁ / 4) (c * R₀ / 4)) := by
          refine ⟨sub_pos.mpr hlt, le_min ?_ ?_⟩
          · linarith only [hs.2, hhalf_le_v, hδ_s_le_δ₁, hδ₁_pos]
          · have hcR_pos : 0 < c * R₀ := mul_pos hc_pos hR₀_pos
            linarith only [hs.2, hhalf_le_v, hδ_s_le_cR, hcR_pos]
        have hup := hup_ray (splitVec3 x (v x)) ⟨hv_fr, hp_ball⟩ (s - v x) ht_mem
        have hrew : splitVec3 x (v x) + (s - v x) • e₃ = splitVec3 x s := by
          dsimp [e₃]; rw [splitVec3_smul, splitVec3_add]; simp
        rwa [hrew] at hup
  -- Step 5: Apply `lipschitz_and_semiconvex_of_lower_normal_bound`
  have hcR_pos : 0 < c * R₀ := mul_pos hc_pos hR₀_pos
  have h2ρ_le : 2 * ρ_x ≤ c * R₀ / 4 := by
    have h1 : 2 * ρ_x ≤ δ_s := by linarith only [hρ_le_δs4, hδ_s_pos]
    linarith only [h1, hδ_s_le_cR, hcR_pos]
  have hδ2_le : δ_s / 2 ≤ c * R₀ / 4 := by
    linarith only [hδ_s_le_cR, hcR_pos, hδ_s_pos]
  have hnorm_v : ∀ x ∈ euclidBall2 0 ρ_x, ∃ ν : Vec3,
      euclidSqFin 3 ν = 1 ∧ ν 2 ≤ -c ∧
      ∀ y ∈ euclidBall2 0 ρ_x,
        euclidDot3 ν (splitVec3 y (v y) - splitVec3 x (v x)) ≤
          (1 / (2 * R₀)) * euclidSqFin 3 (splitVec3 y (v y) - splitVec3 x (v x)) := by
    intro x hx
    have hpx_fr := (hv_props x hx).2.2.1
    have hpx_abs := (hv_props x hx).1
    have hxn := (mem_euclidBall2_iff_norm hρ_x_pos).mp hx
    simp only [sub_zero] at hxn
    have hpx_δ₁ : splitVec3 x (v x) ∈ frontier H₁ ∩ euclidBall3 0 δ₁ := by
      refine ⟨hpx_fr, ⟨hδ₁_pos, ?_⟩⟩
      simp only [sub_zero, euclidSq3_splitVec3, ← sq_euclidNorm2]
      have h1 : (euclidNorm2 x) ^ 2 < (δ₁ / 4) ^ 2 :=
        sq_lt_sq' (by linarith only [euclidNorm2_nonneg x, hδ₁_pos])
          (by linarith only [hxn, hρ_le_δs4, hδ_s_le_δ₁, hδ₁_pos])
      have h2 : (v x) ^ 2 < (δ₁ / 4) ^ 2 := by
        rw [← sq_abs (v x)]
        exact sq_lt_sq' (by linarith only [abs_nonneg (v x), hδ₁_pos])
          (by linarith only [hpx_abs, hδ_s_le_δ₁, hδ₁_pos])
      nlinarith only [h1, h2, hδ₁_pos]
    have hpx_r2 : splitVec3 x (v x) ∈ frontier H₁ ∩ euclidBall3 0 (r₀ / 2) := by
      refine ⟨hpx_fr, (mem_euclidBall3_iff_norm (half_pos hr₀_pos)).mpr ?_⟩
      have hn := (mem_euclidBall3_iff_norm hδ₁_pos).mp hpx_δ₁.2
      linarith only [hn, hδ₁_lt_r2]
    obtain ⟨ν, hν_cone, hν_sq⟩ := hfed2 _ hpx_r2
    exact ⟨ν, hν_sq, hν2_le_mc _ hpx_δ₁ ν hν_cone hν_sq,
      fun y hy => ((hfed1 _ hpx_r2 ν hν_sq).2 hν_cone) _ (hv_props y hy).2.1⟩
  obtain ⟨hC'_nn, hlip, hconv⟩ :=
    lipschitz_and_semiconvex_of_lower_normal_bound hR₀_pos hc_pos hc_le1 hρ_x_pos
      h2ρ_le hδ2_le (fun x hx => (hv_props x hx).1) hnorm_v
  -- Step 6: Continuity of `v` on `euclidBall2 0 ρ_x`, exact frontier characterization, and `v 0 = 0`
  have hv_cont : ContinuousOn v (euclidBall2 0 ρ_x) := by
    intro x hx
    rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    refine ⟨ε / (2 * (2 / c) + 1), by positivity, fun y hy hyd => ?_⟩
    rw [Real.dist_eq]
    rw [dist_eq_norm] at hyd
    have h1 := hlip x hx y hy
    have h2 := euclidSq2_le_two_mul_norm_sq (y - x)
    have h3 : euclidNorm2 (y - x) ≤ 2 * ‖y - x‖ := by
      rw [← Real.sqrt_sq (mul_nonneg (by norm_num) (norm_nonneg (y - x)))]
      unfold euclidNorm2
      refine Real.sqrt_le_sqrt ?_
      nlinarith only [h2, sq_nonneg ‖y - x‖]
    have h4 : (2 / c) * euclidNorm2 (y - x) ≤ (2 * (2 / c)) * ‖y - x‖ := by
      have hm := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 2 / c)
      linarith only [hm]
    have h5 : (2 * (2 / c)) * ‖y - x‖ < ε := by
      have hm := mul_le_mul_of_nonneg_left hyd.le (by positivity : 0 ≤ 2 * (2 / c))
      have hlt : (2 * (2 / c)) * (ε / (2 * (2 / c + 0) + 1)) <
          (2 * (2 / c) + 1) * (ε / (2 * (2 / c) + 1)) := by
        simpa only [add_zero] using
          mul_lt_mul_of_pos_right (by linarith only : 2 * (2 / c) < 2 * (2 / c) + 1)
            (by positivity : 0 < ε / (2 * (2 / c) + 1))
      rw [add_zero] at hlt
      have halg : (2 * (2 / c) + 1) * (ε / (2 * (2 / c) + 1)) = ε :=
        mul_div_cancel₀ ε (by positivity)
      linarith only [hm, hlt, halg]
    linarith only [h1, h4, h5]
  have hfr_eq :
      ∀ x ∈ euclidBall2 0 ρ_x, ∀ s ∈ Set.Ioo (-δ_s) δ_s,
        (splitVec3 x s ∈ frontier H₁ ↔ s = v x) := by
    let U_box : Set Vec3 :=
      (projVec2 ⁻¹' euclidBall2 0 ρ_x) ∩ ((fun z : Vec3 => z 2) ⁻¹' Set.Ioo (-δ_s) δ_s)
    have hUbox_open : IsOpen U_box :=
      ((isOpen_euclidBall2 0 ρ_x).preimage continuous_projVec2).inter
        (isOpen_Ioo.preimage (continuous_apply (2 : Fin 3)))
    have hdiff_cont : ContinuousOn (fun z : Vec3 => z 2 - v (projVec2 z)) U_box :=
      (continuous_apply (2 : Fin 3)).continuousOn.sub
        (hv_cont.comp continuous_projVec2.continuousOn fun _ hz => hz.1)
    let U_lo : Set Vec3 := U_box ∩ (fun z : Vec3 => z 2 - v (projVec2 z)) ⁻¹' Set.Iio (0 : ℝ)
    let U_hi : Set Vec3 := U_box ∩ (fun z : Vec3 => z 2 - v (projVec2 z)) ⁻¹' Set.Ioi (0 : ℝ)
    have hUlo_open : IsOpen U_lo := hdiff_cont.isOpen_inter_preimage hUbox_open isOpen_Iio
    have hUhi_open : IsOpen U_hi := hdiff_cont.isOpen_inter_preimage hUbox_open isOpen_Ioi
    intro x hx s hs
    have hz_box : splitVec3 x s ∈ U_box := by
      refine ⟨?_, hs⟩
      change projVec2 (splitVec3 x s) ∈ euclidBall2 0 ρ_x
      rwa [projVec2_splitVec3]
    constructor
    · intro hfr
      rcases lt_trichotomy s (v x) with hlt | heq | hgt
      · exfalso
        have hz_lo : splitVec3 x s ∈ U_lo := by
          refine ⟨hz_box, ?_⟩
          change s - v (projVec2 (splitVec3 x s)) < 0
          rw [projVec2_splitVec3]; linarith only [hlt]
        obtain ⟨w, hw_lo, hw_H₁⟩ := _root_.mem_closure_iff.mp hfr.1 U_lo hUlo_open hz_lo
        have hw_lt : w 2 < v (projVec2 w) := sub_neg.mp hw_lo.2
        have hw_ge : v (projVec2 w) ≤ w 2 := by
          have h1 : splitVec3 (projVec2 w) (w 2) ∈ H₁ := by rwa [splitVec3_projVec2]
          exact ((hv_props (projVec2 w) hw_lo.1.1).2.2.2 (w 2) hw_lo.1.2).mp h1
        linarith only [hw_lt, hw_ge]
      · exact heq
      · exfalso
        have hz_hi : splitVec3 x s ∈ U_hi := by
          refine ⟨hz_box, ?_⟩
          change 0 < s - v (projVec2 (splitVec3 x s))
          rw [projVec2_splitVec3]; linarith only [hgt]
        have hsub_H₁ : U_hi ⊆ H₁ := fun w hw => by
          have hw_gt : v (projVec2 w) < w 2 := sub_pos.mp hw.2
          have h1 := ((hv_props (projVec2 w) hw.1.1).2.2.2 (w 2) hw.1.2).mpr hw_gt.le
          rwa [splitVec3_projVec2] at h1
        exact hfr.2 (mem_interior.mpr ⟨U_hi, hsub_H₁, hUhi_open, hz_hi⟩)
    · rintro rfl; exact (hv_props x hx).2.2.1
  have hv0 : v 0 = 0 := by
    have h0_B : (0 : Vec2) ∈ euclidBall2 0 ρ_x :=
      (mem_euclidBall2_iff_norm hρ_x_pos).mpr
        (by simp [euclidNorm2_zero]; exact hρ_x_pos)
    have h0_I : (0 : ℝ) ∈ Set.Ioo (-δ_s) δ_s := ⟨by linarith only [hδ_s_pos], hδ_s_pos⟩
    have h0_split : splitVec3 0 0 ∈ frontier H₁ := by rwa [splitVec3_zero]
    exact ((hfr_eq 0 h0_B 0 h0_I).mp h0_split).symm
  exact ⟨ρ_x, δ_s, (1 + (2 / c) ^ 2) / (2 * c * R₀), 2 / c, v,
    hρ_x_pos, hδ_s_pos, hC'_nn, by positivity, hbox_in_amb, hv0,
    fun x hx => (hv_props x hx).1, hlip, hconv,
    fun x hx s hs => (hv_props x hx).2.2.2 s hs, hfr_eq⟩

/-- **Positive-Reach Two-Sided Slab Theorem `(4.39)–(4.41)`** (geometric core of Radu Lemma 4.5(ii)):
if `H₁ ⊆ ℝ³` is closed with `0 ∈ frontier H₁`, has positive local reach `R₀` on
`euclidBall3 0 (r₀ / 2)` (`4 * R₀ < r₀`), and `extNormalCone3 H₁ 0 = ℝ · ![0, 0, 1]`, then near `0`
the set `H₁` has the form `{a(x) ≤ s ≤ b(x)}` where `a(0) = b(0) = 0`, `Da(0) = Db(0) = 0`,
`-δ_s / 2 ≤ a(x) ≤ b(x) ≤ δ_s / 2`, `|a(x)| + |b(x)| ≤ C' |x|²`, `a` and `b` are `4`-Lipschitz,
and both `a(x) + C' |x|²` and `-b(x) + C' |x|²` are convex. -/
lemma positive_reach_semiconvex_slab_of_line_cone3
    {H₁ : Set Vec3} (hH₁_closed : IsClosed H₁) (h0_fr : (0 : Vec3) ∈ frontier H₁)
    {r₀ R₀ r_amb : ℝ} (hr₀_pos : 0 < r₀) (hR₀_pos : 0 < R₀) (_h4R₀_lt : 4 * R₀ < r₀)
    (hr_amb_pos : 0 < r_amb)
    (hfed1 : ∀ p ∈ frontier H₁ ∩ euclidBall3 0 (r₀ / 2), ∀ ν : Vec3, euclidSqFin 3 ν = 1 →
      (ν ∈ extNormalCone3 H₁ p ↔ ∀ y ∈ H₁, R₀ ^ 2 ≤ euclidSqFin 3 (y - (p + R₀ • ν))) ∧
      (ν ∈ extNormalCone3 H₁ p →
        ∀ y ∈ H₁, euclidDot3 ν (y - p) ≤ (1 / (2 * R₀)) * euclidSqFin 3 (y - p)))
    (_hfed2 : ∀ p ∈ frontier H₁ ∩ euclidBall3 0 (r₀ / 2),
      ∃ ν ∈ extNormalCone3 H₁ p, euclidSqFin 3 ν = 1)
    (hfed3 : ∀ {p : Vec3}, p ∈ frontier H₁ ∩ euclidBall3 0 (r₀ / 2) →
      ∀ (p_seq α_seq : ℕ → Vec3) (α : Vec3),
        (∀ k : ℕ, p_seq k ∈ frontier H₁ ∩ euclidBall3 0 (r₀ / 2) ∧
          α_seq k ∈ extNormalCone3 H₁ (p_seq k)) →
        Tendsto p_seq atTop (𝓝 p) → Tendsto α_seq atTop (𝓝 α) →
        α ∈ extNormalCone3 H₁ p)
    (he3_pos : splitVec3 0 1 ∈ extNormalCone3 H₁ 0)
    (he3_neg : -(splitVec3 0 1) ∈ extNormalCone3 H₁ 0)
    (h0_abs1 : ∀ ν ∈ extNormalCone3 H₁ 0, euclidSqFin 3 ν = 1 → |ν 2| = 1) :
    ∃ (ρ_x δ_s C' : ℝ) (a b : Vec2 → ℝ),
      0 < ρ_x ∧ 0 < δ_s ∧ 0 ≤ C' ∧
      (∀ x ∈ euclidBall2 0 ρ_x, ∀ s ∈ Set.Ioo (-δ_s) δ_s,
        splitVec3 x s ∈ euclidBall3 0 r_amb) ∧
      a 0 = 0 ∧ b 0 = 0 ∧
      HasFDerivAt a (0 : Vec2 →L[ℝ] ℝ) 0 ∧
      HasFDerivAt b (0 : Vec2 →L[ℝ] ℝ) 0 ∧
      (∀ x ∈ euclidBall2 0 ρ_x, -δ_s / 2 ≤ a x ∧ a x ≤ b x ∧ b x ≤ δ_s / 2) ∧
      (∀ x ∈ euclidBall2 0 ρ_x, |a x| + |b x| ≤ C' * euclidSqFin 2 x) ∧
      (∀ x ∈ euclidBall2 0 ρ_x, ∀ y ∈ euclidBall2 0 ρ_x,
        |a y - a x| ≤ 4 * euclidNorm2 (y - x) ∧ |b y - b x| ≤ 4 * euclidNorm2 (y - x)) ∧
      ConvexOn ℝ (euclidBall2 0 ρ_x) (fun x => a x + C' * euclidSqFin 2 x) ∧
      ConvexOn ℝ (euclidBall2 0 ρ_x) (fun x => -b x + C' * euclidSqFin 2 x) ∧
      (∀ x ∈ euclidBall2 0 ρ_x, ∀ s ∈ Set.Ioo (-δ_s) δ_s,
        (splitVec3 x s ∈ H₁ ↔ a x ≤ s ∧ s ≤ b x)) ∧
      (∀ x ∈ euclidBall2 0 ρ_x,
        splitVec3 x (a x) ∈ frontier H₁ ∧ splitVec3 x (b x) ∈ frontier H₁) := by
  have h0_H₁ : (0 : Vec3) ∈ H₁ := by rw [← hH₁_closed.closure_eq]; exact h0_fr.1
  have h0_r2 : (0 : Vec3) ∈ frontier H₁ ∩ euclidBall3 0 (r₀ / 2) :=
    ⟨h0_fr, (mem_euclidBall3_iff_norm (half_pos hr₀_pos)).mpr
      (by rw [sub_zero, (euclidNorm3_eq_zero_iff 0).mpr rfl]; exact half_pos hr₀_pos)⟩
  let e₃ : Vec3 := splitVec3 0 1
  have he₃_sq : euclidSqFin 3 e₃ = 1 := by
    dsimp [e₃]; rw [euclidSq3_splitVec3, euclidSq2_zero]; norm_num
  have hne₃_sq : euclidSqFin 3 (-e₃) = 1 := by
    unfold euclidSqFin at he₃_sq ⊢; simpa using he₃_sq
  have he₃_norm : euclidNorm3 e₃ = 1 := by rw [euclidNorm3_eq_sqrt, he₃_sq, Real.sqrt_one]
  -- Step 1: Sequential compactness gives `δ₁ > 0` where every unit exterior normal has `|ν 2| ≥ 1 / 2`
  obtain ⟨δ₁, hδ₁_pos, hδ₁_lt, hν2_abs_ge⟩ :=
    nearby_unit_normals hr₀_pos hr_amb_pos h0_r2 hfed3 (fun ν => 1 / 2 ≤ |ν 2|) (by
      intro v hv hsq
      have hlt : 1 / 2 < |v 2| := by rw [h0_abs1 v hv hsq]; norm_num
      have hc : Continuous (fun w : Vec3 => |w 2|) := (continuous_apply _).abs
      exact ((hc.tendsto v).eventually (lt_mem_nhds hlt)).mono fun _ h => le_of_lt h)
  have hδ₁_lt_r2 : δ₁ < r₀ / 2 := hδ₁_lt.trans_le (min_le_left _ _)
  -- Step 2: Quadratic pinch `(4.39)`: `|s| ≤ (1 / R₀) * |x|²` when `(x, s) ∈ H₁` and `|s| ≤ R₀ / 16`
  have hpinch_raw : ∀ (x : Vec2) (s : ℝ), splitVec3 x s ∈ H₁ →
      |s| ≤ (1 / (2 * R₀)) * (euclidSqFin 2 x + s ^ 2) := by
    intro x s hmem
    have hpos := ((hfed1 0 h0_r2 e₃ he₃_sq).2 he3_pos) (splitVec3 x s) hmem
    have hneg := ((hfed1 0 h0_r2 (-e₃) hne₃_sq).2 he3_neg) (splitVec3 x s) hmem
    simp only [sub_zero, euclidSq3_splitVec3] at hpos hneg
    have hd1 : euclidDot3 e₃ (splitVec3 x s) = s := by
      dsimp [e₃]; rw [euclidDot3_splitVec3]; unfold euclidDot2; simp
    have hd2 : euclidDot3 (-e₃) (splitVec3 x s) = -s := by
      dsimp [e₃]; unfold euclidDot3 splitVec3; simp [Fin.sum_univ_three]
    rw [hd1] at hpos; rw [hd2] at hneg
    exact abs_le.mpr ⟨by linarith only [hneg], hpos⟩
  let δ_s : ℝ := min (min (δ₁ / 4) (r_amb / 4)) (R₀ / 16)
  have hδ_s_pos : 0 < δ_s := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hδ_s_le_δ₁ : δ_s ≤ δ₁ / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_s_le_amb : δ_s ≤ r_amb / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_s_le_R : δ_s ≤ R₀ / 16 := min_le_right _ _
  have hpinch : ∀ (x : Vec2) (s : ℝ), splitVec3 x s ∈ H₁ → |s| ≤ δ_s →
      |s| ≤ (1 / R₀) * euclidSqFin 2 x := by
    intro x s hmem hs_abs
    have hraw := hpinch_raw x s hmem
    have hs2_le : (1 / (2 * R₀)) * s ^ 2 ≤ (1 / 2) * |s| := by
      rw [← sq_abs s, sq]
      have h1 : |s| ≤ R₀ := by linarith only [hs_abs, hδ_s_le_R, hR₀_pos]
      have hm := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right h1 (abs_nonneg s)) (by positivity : 0 ≤ 1 / (2 * R₀))
      have halg : (1 / (2 * R₀)) * (R₀ * |s|) = (1 / 2) * |s| := by
        field_simp [ne_of_gt hR₀_pos]
      linarith only [hm, halg]
    have hexp : (1 / (2 * R₀)) * (euclidSqFin 2 x + s ^ 2) =
        (1 / (2 * R₀)) * euclidSqFin 2 x + (1 / (2 * R₀)) * s ^ 2 := by ring
    have hhalf : (1 / 2) * |s| ≤ (1 / (2 * R₀)) * euclidSqFin 2 x := by
      linarith only [hraw, hs2_le, hexp]
    linarith only [hhalf, (by ring : 2 * ((1 / (2 * R₀)) * euclidSqFin 2 x) =
      (1 / R₀) * euclidSqFin 2 x)]
  let R_x : ℝ := min (min (δ₁ / 4) (r_amb / 4)) (min (R₀ / 4) (Real.sqrt (R₀ * δ_s / 2)))
  have hR_x_pos : 0 < R_x :=
    lt_min (lt_min (by positivity) (by positivity))
      (lt_min (by positivity) (Real.sqrt_pos.mpr (by positivity)))
  have hRx_le_δ₁ : R_x ≤ δ₁ / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hRx_le_amb : R_x ≤ r_amb / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hRx_le_R4 : R_x ≤ R₀ / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hRx_sq_le : R_x ^ 2 ≤ R₀ * δ_s / 2 := by
    have h1 : R_x ≤ Real.sqrt (R₀ * δ_s / 2) := (min_le_right _ _).trans (min_le_right _ _)
    have hm := mul_self_le_mul_self hR_x_pos.le h1
    have hsq := Real.sq_sqrt (by positivity : 0 ≤ R₀ * δ_s / 2)
    linarith only [hm, hsq, (by ring : R_x * R_x = R_x ^ 2),
      (by ring : Real.sqrt (R₀ * δ_s / 2) * Real.sqrt (R₀ * δ_s / 2) =
        (Real.sqrt (R₀ * δ_s / 2)) ^ 2)]
  let ρ_x : ℝ := R_x / 4
  have hρ_x_pos : 0 < ρ_x := by dsimp [ρ_x]; positivity
  have hbox_in_amb :
      ∀ x ∈ euclidBall2 0 ρ_x, ∀ s ∈ Set.Ioo (-δ_s) δ_s,
        splitVec3 x s ∈ euclidBall3 0 r_amb := by
    intro x hx s hs
    refine ⟨hr_amb_pos, ?_⟩
    simp only [sub_zero, euclidSq3_splitVec3]
    have hxn := (mem_euclidBall2_iff_norm hρ_x_pos).mp hx
    simp only [sub_zero] at hxn
    have h1 : euclidSqFin 2 x < (r_amb / 4) ^ 2 := by
      rw [← sq_euclidNorm2]
      exact sq_lt_sq' (by linarith only [euclidNorm2_nonneg x, hr_amb_pos])
        (by dsimp [ρ_x] at hxn; linarith only [hxn, hRx_le_amb, hR_x_pos, hr_amb_pos])
    have h2 : s ^ 2 < (r_amb / 4) ^ 2 :=
      sq_lt_sq' (by linarith only [hs.1, hδ_s_le_amb, hr_amb_pos])
        (by linarith only [hs.2, hδ_s_le_amb, hr_amb_pos])
    nlinarith only [h1, h2, hr_amb_pos]
  -- Step 3: Every vertical segment `{x = x₀, |s| ≤ δ_s}` with `x₀ ∈ euclidBall2 0 ρ_x` meets `H₁`
  have hvert_nonempty :
      ∀ x₀ ∈ euclidBall2 0 ρ_x, ∃ s ∈ Set.Icc (-δ_s) δ_s, splitVec3 x₀ s ∈ H₁ := by
    intro x₀ hx₀
    let K_cyl : Set Vec3 :=
      H₁ ∩ {z : Vec3 | euclidSqFin 2 (projVec2 z) ≤ R_x ^ 2 ∧ |z 2| ≤ δ_s}
    have hK_closed : IsClosed K_cyl :=
      hH₁_closed.inter ((isClosed_le ((contDiff_euclidSqFin_sub 2 0).continuous.comp
        continuous_projVec2 |>.congr fun z => by simp) continuous_const).inter
        (isClosed_le (continuous_abs.comp (continuous_apply (2 : Fin 3))) continuous_const))
    have hK_sub : K_cyl ⊆ euclidClosedBall3 0 (R_x + δ_s) := by
      rintro z ⟨_, hz_x, hz_s⟩
      refine ⟨by positivity, ?_⟩
      simp only [sub_zero]
      rw [← splitVec3_projVec2 z, euclidSq3_splitVec3]
      have hs2 : (z 2) ^ 2 ≤ δ_s ^ 2 := by
        rw [← sq_abs (z 2)]; exact sq_le_sq' (by linarith only [abs_nonneg (z 2), hδ_s_pos]) hz_s
      nlinarith only [hz_x, hs2, hR_x_pos, hδ_s_pos]
    have hK_cpt : IsCompact K_cyl :=
      (isCompact_euclidClosedBall3 0 (R_x + δ_s)).of_isClosed_subset hK_closed hK_sub
    have h0_K : (0 : Vec3) ∈ K_cyl := by
      refine ⟨h0_H₁, ?_, ?_⟩
      · have h0p : projVec2 0 = 0 := by ext a; fin_cases a <;> rfl
        rw [h0p, euclidSq2_zero]; positivity
      · show |(0 : ℝ)| ≤ δ_s; simp [hδ_s_pos.le]
    have hf_cont : Continuous (fun z : Vec3 => euclidSqFin 2 (projVec2 z - x₀)) :=
      (contDiff_euclidSqFin_sub 2 x₀).continuous.comp continuous_projVec2
    obtain ⟨q, hq_K, hq_min⟩ := hK_cpt.exists_isMinOn ⟨0, h0_K⟩ hf_cont.continuousOn
    by_cases hxq : projVec2 q = x₀
    · refine ⟨q 2, abs_le.mp hq_K.2.2, ?_⟩
      have h1 : splitVec3 (projVec2 q) (q 2) = q := splitVec3_projVec2 q
      rw [hxq] at h1; rw [h1]; exact hq_K.1
    · exfalso
      let x_q : Vec2 := projVec2 q
      let s_q : ℝ := q 2
      have hq_split : splitVec3 x_q s_q = q := splitVec3_projVec2 q
      have hd_pos : 0 < euclidNorm2 (x₀ - x_q) :=
        lt_of_le_of_ne (euclidNorm2_nonneg _) fun h0 =>
          hxq (sub_eq_zero.mp ((euclidNorm2_eq_zero_iff _).mp h0.symm)).symm
      have hd_le_x₀ : euclidNorm2 (x_q - x₀) ≤ euclidNorm2 x₀ := by
        have hmin0 : euclidSqFin 2 (x_q - x₀) ≤ euclidSqFin 2 (projVec2 (0 : Vec3) - x₀) :=
          hq_min h0_K
        have h0p : projVec2 (0 : Vec3) - x₀ = -x₀ := by ext a; fin_cases a <;> simp [projVec2]
        rw [h0p, ← sq_euclidNorm2 (-x₀), euclidNorm2_neg] at hmin0
        unfold euclidNorm2
        exact (Real.sqrt_le_sqrt hmin0).trans_eq (Real.sqrt_sq (euclidNorm2_nonneg x₀))
      have hx₀_n := (mem_euclidBall2_iff_norm hρ_x_pos).mp hx₀
      simp only [sub_zero] at hx₀_n
      have hxq_lt : euclidNorm2 x_q < R_x / 2 := by
        have hrew : x_q = (x_q - x₀) + x₀ := by abel
        have htri := euclidNorm2_add_le (x_q - x₀) x₀
        rw [← hrew] at htri
        dsimp [ρ_x] at hx₀_n
        linarith only [htri, hd_le_x₀, hx₀_n]
      have hxq_sq_lt : euclidSqFin 2 x_q < (R_x / 2) ^ 2 := by
        rw [← sq_euclidNorm2]
        exact sq_lt_sq' (by linarith only [euclidNorm2_nonneg x_q, hR_x_pos]) hxq_lt
      have hsq_abs_lt : |s_q| < δ_s / 2 := by
        have hp_q := hpinch x_q s_q (by rw [hq_split]; exact hq_K.1) hq_K.2.2
        have h1 : (1 / R₀) * euclidSqFin 2 x_q < (1 / R₀) * (R₀ * δ_s / 2) := by
          refine mul_lt_mul_of_pos_left ?_ (by positivity)
          nlinarith only [hxq_sq_lt, hRx_sq_le, hR_x_pos]
        have halg : (1 / R₀) * (R₀ * δ_s / 2) = δ_s / 2 := by field_simp [ne_of_gt hR₀_pos]
        linarith only [hp_q, h1, halg]
      -- Open neighborhood `U_q` around `q` contained in the cylinder `|x| < R_x, |s| < δ_s`
      let r_q : ℝ := min (R_x / 2) (δ_s / 2)
      have hr_q_pos : 0 < r_q := lt_min (half_pos hR_x_pos) (half_pos hδ_s_pos)
      have hball_in_K : ∀ y ∈ H₁ ∩ euclidBall3 q r_q, y ∈ K_cyl := by
        rintro y ⟨hyH, hyB⟩
        have hyn := (mem_euclidBall3_iff_norm hr_q_pos).mp hyB
        have hxy_n : euclidNorm2 (projVec2 y - x_q) ≤ euclidNorm3 (y - q) := by
          rw [euclidNorm3_eq_sqrt]; unfold euclidNorm2
          refine Real.sqrt_le_sqrt ?_
          rw [← splitVec3_projVec2 (y - q), euclidSq3_splitVec3]
          have hpr : projVec2 (y - q) = projVec2 y - x_q := by ext a; fin_cases a <;> rfl
          rw [hpr]; linarith only [sq_nonneg ((y - q) 2)]
        have hy_x_lt : euclidNorm2 (projVec2 y) < R_x := by
          have hrew : projVec2 y = (projVec2 y - x_q) + x_q := by abel
          have htri := euclidNorm2_add_le (projVec2 y - x_q) x_q
          rw [← hrew] at htri
          have hr1 : r_q ≤ R_x / 2 := min_le_left _ _
          linarith only [htri, hxy_n, hyn, hr1, hxq_lt]
        have hy_s_lt : |y 2| < δ_s := by
          have hs_diff : |y 2 - s_q| ≤ euclidNorm3 (y - q) := by
            have h1 : |y 2 - s_q| ≤ ‖y - q‖ := by
              simpa [Real.norm_eq_abs] using norm_le_pi_norm (y - q) (2 : Fin 3)
            exact h1.trans (norm_pi_le_euclidNorm3 (y - q))
          have htri_s : |y 2| ≤ |y 2 - s_q| + |s_q| := by
            have h := abs_add_le (y 2 - s_q) s_q
            simpa only [sub_add_cancel] using h
          have hr2 : r_q ≤ δ_s / 2 := min_le_right _ _
          linarith only [htri_s, hs_diff, hyn, hr2, hsq_abs_lt]
        refine ⟨hyH, ?_, hy_s_lt.le⟩
        rw [← sq_euclidNorm2]
        exact (sq_lt_sq' (by linarith only [euclidNorm2_nonneg (projVec2 y), hR_x_pos]) hy_x_lt).le
      -- Show `q ∈ frontier H₁` and `ν_h = d⁻¹ • (x₀ - x_q, 0) ∈ extNormalCone3 H₁ q`
      have hq_fr : q ∈ frontier H₁ := by
        rw [frontier_eq_closure_inter_closure, hH₁_closed.closure_eq]
        refine ⟨hq_K.1, _root_.mem_closure_iff.mpr fun U hU hqU => ?_⟩
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU q hqU
        let t : ℝ := min (1 / 2) (min (r_q / (2 * (euclidNorm2 (x₀ - x_q) + 1)))
          (ε / (2 * (euclidNorm2 (x₀ - x_q) + 1))))
        have ht_pos : 0 < t :=
          lt_min (by norm_num) (lt_min (by positivity) (by positivity))
        have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
        let z_t : Vec3 := q + t • splitVec3 (x₀ - x_q) 0
        have hzt_diff : euclidNorm3 (z_t - q) = t * euclidNorm2 (x₀ - x_q) := by
          have : z_t - q = t • splitVec3 (x₀ - x_q) 0 := by dsimp [z_t]; abel
          rw [this, euclidNorm3_smul, abs_of_pos ht_pos, euclidNorm3_eq_sqrt,
            euclidSq3_splitVec3, zero_pow two_ne_zero, add_zero]; rfl
        have hzt_U : z_t ∈ U := by
          apply hball
          rw [mem_ball, dist_eq_norm]
          have h1 := norm_pi_le_euclidNorm3 (z_t - q)
          rw [hzt_diff] at h1
          have ht_ε : t ≤ ε / (2 * (euclidNorm2 (x₀ - x_q) + 1)) :=
            (min_le_right _ _).trans (min_le_right _ _)
          have hm := mul_le_mul_of_nonneg_right ht_ε (euclidNorm2_nonneg (x₀ - x_q))
          have hlt : (ε / (2 * (euclidNorm2 (x₀ - x_q) + 1))) * euclidNorm2 (x₀ - x_q) < ε := by
            rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
            nlinarith only [hε, hd_pos]
          linarith only [h1, hm, hlt]
        have hzt_notH : z_t ∉ H₁ := by
          intro hztH
          have hzt_rq : z_t ∈ euclidBall3 q r_q := by
            rw [mem_euclidBall3_iff_norm hr_q_pos, hzt_diff]
            have ht_r : t ≤ r_q / (2 * (euclidNorm2 (x₀ - x_q) + 1)) :=
              (min_le_right _ _).trans (min_le_left _ _)
            have hm := mul_le_mul_of_nonneg_right ht_r (euclidNorm2_nonneg (x₀ - x_q))
            have hlt : (r_q / (2 * (euclidNorm2 (x₀ - x_q) + 1))) * euclidNorm2 (x₀ - x_q) < r_q := by
              rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
              nlinarith only [hr_q_pos, hd_pos]
            linarith only [hm, hlt]
          have hzt_K := hball_in_K z_t ⟨hztH, hzt_rq⟩
          have hge : euclidSqFin 2 (x_q - x₀) ≤ euclidSqFin 2 (projVec2 z_t - x₀) :=
            hq_min hzt_K
          have hpr_zt : projVec2 z_t - x₀ = (1 - t) • (x_q - x₀) := by
            dsimp [z_t, x_q]; ext a
            fin_cases a <;> simp [projVec2, splitVec3, Matrix.vecHead, Matrix.vecTail] <;> ring
          rw [hpr_zt, ← sq_euclidNorm2 ((1 - t) • (x_q - x₀)), euclidNorm2_smul,
            abs_of_nonneg (by linarith only [ht_le_half]), mul_pow, sq_euclidNorm2] at hge
          have hsq_pos : 0 < euclidSqFin 2 (x_q - x₀) := by
            have : x_q - x₀ = -(x₀ - x_q) := by abel
            rw [this, ← sq_euclidNorm2, euclidNorm2_neg]
            exact sq_pos_of_pos hd_pos
          have h1t : (1 - t) ^ 2 < 1 := by nlinarith only [ht_pos, ht_le_half]
          have hlt := mul_lt_of_lt_one_left hsq_pos h1t
          linarith only [hge, hlt]
        exact ⟨z_t, hzt_U, hzt_notH⟩
      let d₀ : ℝ := euclidNorm2 (x₀ - x_q)
      have hd₀_pos : 0 < d₀ := hd_pos
      have hd₀_ne : d₀ ≠ 0 := ne_of_gt hd₀_pos
      let ν_h : Vec3 := d₀⁻¹ • splitVec3 (x₀ - x_q) 0
      have hνh_sq : euclidSqFin 3 ν_h = 1 := by
        dsimp [ν_h]; rw [euclidSq3_smul, euclidSq3_splitVec3, zero_pow two_ne_zero, add_zero,
          ← sq_euclidNorm2]
        have hd_def : euclidNorm2 (x₀ - x_q) = d₀ := rfl
        rw [hd_def]; field_simp [hd₀_ne]
      have hνh_2 : ν_h 2 = 0 := by dsimp [ν_h, splitVec3]; simp
      have hνh_cone : ν_h ∈ extNormalCone3 H₁ q := by
        refine ⟨r_q, 1 / (2 * d₀), hr_q_pos, by positivity, fun y hy => ?_⟩
        have hy_K := hball_in_K y hy
        have hmin_y : euclidSqFin 2 (x_q - x₀) ≤ euclidSqFin 2 (projVec2 y - x₀) := hq_min hy_K
        have hexp : euclidSqFin 2 (projVec2 y - x₀) =
            euclidSqFin 2 (projVec2 y - x_q) - 2 * euclidDot2 (x₀ - x_q) (projVec2 y - x_q) +
            euclidSqFin 2 (x_q - x₀) := by
          unfold euclidSqFin euclidDot2
          simp only [Pi.sub_apply, Fin.sum_univ_two]; ring
        have hdot2 : 2 * euclidDot2 (x₀ - x_q) (projVec2 y - x_q) ≤
            euclidSqFin 2 (projVec2 y - x_q) := by linarith only [hmin_y, hexp]
        have h2_le_3 : euclidSqFin 2 (projVec2 y - x_q) ≤ euclidSqFin 3 (y - q) := by
          rw [← splitVec3_projVec2 (y - q), euclidSq3_splitVec3]
          have hpr : projVec2 (y - q) = projVec2 y - x_q := by ext a; fin_cases a <;> rfl
          rw [hpr]; linarith only [sq_nonneg ((y - q) 2)]
        have hdot3 : euclidDot3 ν_h (y - q) = d₀⁻¹ * euclidDot2 (x₀ - x_q) (projVec2 y - x_q) := by
          dsimp [ν_h]; rw [euclidDot3_smul_left]
          congr 1
          conv_rhs => rw [show projVec2 y - x_q = projVec2 (y - q) from by ext a; fin_cases a <;> rfl]
          conv_lhs => rw [← splitVec3_projVec2 (y - q)]
          rw [euclidDot3_splitVec3, zero_mul, add_zero]
        rw [hdot3, one_div_mul_eq_div, le_div_iff₀ (by positivity : 0 < 2 * d₀)]
        have halg2 : (d₀⁻¹ * euclidDot2 (x₀ - x_q) (projVec2 y - x_q)) * (2 * d₀) =
            2 * euclidDot2 (x₀ - x_q) (projVec2 y - x_q) := by
          field_simp [hd₀_ne]
        rw [halg2]
        exact hdot2.trans h2_le_3
      have hq_δ₁ : q ∈ frontier H₁ ∩ euclidBall3 0 δ₁ := by
        refine ⟨hq_fr, ⟨hδ₁_pos, ?_⟩⟩
        simp only [sub_zero]
        rw [← hq_split, euclidSq3_splitVec3]
        have h1 : euclidSqFin 2 x_q < (δ₁ / 2) ^ 2 := by
          rw [← sq_euclidNorm2]
          exact sq_lt_sq' (by linarith only [euclidNorm2_nonneg x_q, hδ₁_pos])
            (by linarith only [hxq_lt, hRx_le_δ₁, hδ₁_pos])
        have h2 : s_q ^ 2 < (δ₁ / 2) ^ 2 := by
          rw [← sq_abs s_q]
          exact sq_lt_sq' (by linarith only [abs_nonneg s_q, hδ₁_pos])
            (by linarith only [hsq_abs_lt, hδ_s_le_δ₁, hδ₁_pos])
        nlinarith only [h1, h2, hδ₁_pos]
      have habs_ge := hν2_abs_ge q hq_δ₁ ν_h hνh_cone hνh_sq
      rw [hνh_2, abs_zero] at habs_ge
      norm_num at habs_ge
  -- Step 4: Boundary normal sign lemma `(4.40)` for vertical exterior rays `q + (σ * t) • e₃ ∉ H₁`
  have hex_normal_of_vertical_ext_ray :
      ∀ {q : Vec3} {σ δ_ext : ℝ},
        q ∈ H₁ → q ∈ euclidBall3 0 (δ₁ / 2) →
        |σ| = 1 → 0 < δ_ext →
        (∀ t ∈ Set.Ioc (0 : ℝ) δ_ext, q + (σ * t) • e₃ ∉ H₁) →
        q ∈ frontier H₁ ∧
        ∃ ν ∈ extNormalCone3 H₁ q, euclidSqFin 3 ν = 1 ∧ (1 / 2 : ℝ) ≤ σ * (ν 2) := by
    intro q σ δ_ext hq_H₁ hq_ball hσ_abs hδ_ext hext
    have hq_norm := (mem_euclidBall3_iff_norm (half_pos hδ₁_pos)).mp hq_ball
    simp only [sub_zero] at hq_norm
    have hq_fr : q ∈ frontier H₁ := by
      have hsplit : splitVec3 (projVec2 q) (q 2) ∈ frontier H₁ := by
        refine mem_frontier_of_vertical_exterior_ray3 hH₁_closed
          (by rw [splitVec3_projVec2]; exact hq_H₁) hδ_ext hσ_abs fun t ht => ?_
        have hrew : splitVec3 (projVec2 q) (q 2 + σ * t) = q + (σ * t) • e₃ := by
          dsimp [e₃]; conv_rhs => rw [← splitVec3_projVec2 q]
          rw [splitVec3_smul, splitVec3_add]; simp
        rw [hrew]; exact hext t ht
      rwa [splitVec3_projVec2] at hsplit
    let step : ℝ := min δ_ext (δ₁ / 8)
    have hstep_pos : 0 < step := lt_min hδ_ext (by positivity)
    let t_seq : ℕ → ℝ := fun k => step / ((k : ℝ) + 2)
    have ht_pos : ∀ k : ℕ, 0 < t_seq k := fun k => by dsimp [t_seq]; positivity
    have ht_le : ∀ k : ℕ, t_seq k ≤ step := fun k => by
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      exact div_le_self hstep_pos.le (by linarith only [hk_nn])
    have hproj_k : ∀ k : ℕ, ∃ (q_k ν_k : Vec3) (d_k : ℝ),
        q_k ∈ frontier H₁ ∧ 0 < d_k ∧ d_k ≤ t_seq k ∧
        euclidSqFin 3 ν_k = 1 ∧ ν_k ∈ extNormalCone3 H₁ q_k ∧
        q + (σ * t_seq k) • e₃ = q_k + d_k • ν_k := by
      intro k
      have hnot := hext (t_seq k) ⟨ht_pos k, (ht_le k).trans (min_le_left _ _)⟩
      obtain ⟨q_k, ν_k, d_k, _, hqfr, hdp, hdl, _, hνs, hνc, hzeq⟩ :=
        frontier_and_unit_normal_of_nearest_proj3 hH₁_closed hq_H₁ hnot
      have hzn : euclidNorm3 ((q + (σ * t_seq k) • e₃) - q) = t_seq k := by
        have : (q + (σ * t_seq k) • e₃) - q = (σ * t_seq k) • e₃ := by abel
        rw [this, euclidNorm3_smul, abs_mul, hσ_abs, one_mul, abs_of_pos (ht_pos k),
          he₃_norm, mul_one]
      rw [hzn] at hdl
      exact ⟨q_k, ν_k, d_k, hqfr, hdp, hdl, hνs, hνc, hzeq⟩
    choose q_seq ν_seq d_seq hqk_fr hdk_pos hdk_le hνk_sq hνk_cone hzk_eq using hproj_k
    have hqqk_le : ∀ k : ℕ, euclidNorm3 (q - q_seq k) ≤ 2 * t_seq k := fun k => by
      have heq : q - q_seq k = d_seq k • ν_seq k + (-(σ * t_seq k)) • e₃ := by
        ext i; have hi := congr_fun (hzk_eq k) i
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
        linarith only [hi]
      rw [heq]
      have h1 := euclidNorm3_add_le (d_seq k • ν_seq k) ((-(σ * t_seq k)) • e₃)
      have hνn : euclidNorm3 (ν_seq k) = 1 := by
        rw [euclidNorm3_eq_sqrt, hνk_sq k, Real.sqrt_one]
      rw [euclidNorm3_smul, euclidNorm3_smul, abs_of_pos (hdk_pos k), hνn, mul_one,
        abs_neg, abs_mul, hσ_abs, one_mul, abs_of_pos (ht_pos k), he₃_norm, mul_one] at h1
      have hdl := hdk_le k
      linarith only [h1, hdl]
    have ht_lim0 : Tendsto t_seq atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ => ((k : ℝ) + 2)) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      simpa [t_seq, div_eq_mul_inv] using
        (tendsto_const_nhds (x := step)).mul h1.inv_tendsto_atTop
    have hqk_lim : Tendsto q_seq atTop (𝓝 q) := by
      rw [Metric.tendsto_atTop]
      intro η hη
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp ht_lim0) (η / 3) (by positivity)
      refine ⟨N, fun k hk => ?_⟩
      rw [dist_eq_norm]
      have h1 := norm_pi_le_euclidNorm3 (q_seq k - q)
      rw [euclidNorm3_sub_comm] at h1
      have h2 := hqqk_le k
      have h3 := hN k hk
      rw [Real.dist_eq, sub_zero, abs_of_pos (ht_pos k)] at h3
      linarith only [h1, h2, h3, hη]
    have hqk_r2 : ∀ k : ℕ, q_seq k ∈ frontier H₁ ∩ euclidBall3 0 (r₀ / 2) := fun k => by
      refine ⟨hqk_fr k, (mem_euclidBall3_iff_norm (half_pos hr₀_pos)).mpr ?_⟩
      simp only [sub_zero]
      have hrew : q_seq k = q + (-(q - q_seq k)) := by abel
      have h1 := euclidNorm3_add_le q (-(q - q_seq k))
      rw [← hrew, euclidNorm3_neg] at h1
      have h2 := hqqk_le k
      have h3 := (ht_le k).trans (min_le_right _ _)
      linarith only [h1, h2, h3, hq_norm, hδ₁_pos, hδ₁_lt_r2]
    have hσν_lo : ∀ k : ℕ, -(2 / R₀) * t_seq k ≤ σ * (ν_seq k 2) := fun k => by
      have hineq := ((hfed1 (q_seq k) (hqk_r2 k) (ν_seq k) (hνk_sq k)).2 (hνk_cone k)) q hq_H₁
      have heq : q - q_seq k = d_seq k • ν_seq k + (-(σ * t_seq k)) • e₃ := by
        ext i; have hi := congr_fun (hzk_eq k) i
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
        linarith only [hi]
      have hdot : euclidDot3 (ν_seq k) (q - q_seq k) =
          d_seq k - t_seq k * (σ * (ν_seq k 2)) := by
        rw [heq]
        have h1 : euclidDot3 (ν_seq k) (d_seq k • ν_seq k + (-(σ * t_seq k)) • e₃) =
            d_seq k * euclidDot3 (ν_seq k) (ν_seq k) + (-(σ * t_seq k)) * euclidDot3 (ν_seq k) e₃ := by
          unfold euclidDot3
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
        have h2 : euclidDot3 (ν_seq k) e₃ = ν_seq k 2 := by
          dsimp [e₃, splitVec3]; unfold euclidDot3; simp [Fin.sum_univ_three]
        rw [h1, euclidDot3_self, hνk_sq k, mul_one, h2]; ring
      have hrhs : (1 / (2 * R₀)) * euclidSqFin 3 (q - q_seq k) ≤ (2 / R₀) * (t_seq k) ^ 2 := by
        rw [← sq_euclidNorm3']
        have hm := mul_self_le_mul_self (euclidNorm3_nonneg _) (hqqk_le k)
        have hsq : (euclidNorm3 (q - q_seq k)) ^ 2 ≤ 4 * (t_seq k) ^ 2 := by
          linarith only [hm,
            (by ring : euclidNorm3 (q - q_seq k) * euclidNorm3 (q - q_seq k) =
              (euclidNorm3 (q - q_seq k)) ^ 2),
            (by ring : (2 * t_seq k) * (2 * t_seq k) = 4 * (t_seq k) ^ 2)]
        have hm2 := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 1 / (2 * R₀))
        have halg : (1 / (2 * R₀)) * (4 * (t_seq k) ^ 2) = (2 / R₀) * (t_seq k) ^ 2 := by
          field_simp [ne_of_gt hR₀_pos]; ring
        linarith only [hm2, halg]
      rw [hdot] at hineq
      have h1 : -(t_seq k * (σ * (ν_seq k 2))) ≤ (2 / R₀) * (t_seq k) ^ 2 := by
        linarith only [hineq, hrhs, hdk_pos k]
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (ht_pos k).le)
      have htk_ne : t_seq k ≠ 0 := ne_of_gt (ht_pos k)
      have halg_l : (t_seq k)⁻¹ * (-(t_seq k * (σ * (ν_seq k 2)))) = -(σ * (ν_seq k 2)) := by
        field_simp [htk_ne]
      have halg_r : (t_seq k)⁻¹ * ((2 / R₀) * (t_seq k) ^ 2) = (2 / R₀) * t_seq k := by
        field_simp [htk_ne]
      linarith only [h2, halg_l, halg_r]
    obtain ⟨ν_lim, φ, hφ_mono, hν_lim_sq, hν_sub_lim⟩ := exists_subseq_unit_vec3 hνk_sq
    have hq_r2 : q ∈ frontier H₁ ∩ euclidBall3 0 (r₀ / 2) :=
      ⟨hq_fr, (mem_euclidBall3_iff_norm (half_pos hr₀_pos)).mpr
        (by simp only [sub_zero]; linarith only [hq_norm, hδ₁_pos, hδ₁_lt_r2])⟩
    have hν_lim_cone : ν_lim ∈ extNormalCone3 H₁ q :=
      hfed3 hq_r2 (q_seq ∘ φ) (ν_seq ∘ φ) ν_lim (fun k => ⟨hqk_r2 (φ k), hνk_cone (φ k)⟩)
        (hqk_lim.comp hφ_mono.tendsto_atTop) hν_sub_lim
    have hσ_lim : Tendsto (fun k : ℕ => σ * (ν_seq (φ k) 2)) atTop (𝓝 (σ * (ν_lim 2))) :=
      (continuous_const.mul (continuous_apply (2 : Fin 3))).continuousAt.tendsto.comp hν_sub_lim
    have hlhs_lim : Tendsto (fun k : ℕ => -(2 / R₀) * t_seq (φ k)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := -(2 / R₀))).mul (ht_lim0.comp hφ_mono.tendsto_atTop)
    have hσν_nn : 0 ≤ σ * (ν_lim 2) :=
      le_of_tendsto_of_tendsto hlhs_lim hσ_lim (Eventually.of_forall fun k => hσν_lo (φ k))
    have hq_δ₁ : q ∈ frontier H₁ ∩ euclidBall3 0 δ₁ :=
      ⟨hq_fr, (mem_euclidBall3_iff_norm hδ₁_pos).mpr
        (by simp only [sub_zero]; linarith only [hq_norm, hδ₁_pos])⟩
    have habs_ge := hν2_abs_ge q hq_δ₁ ν_lim hν_lim_cone hν_lim_sq
    have hprod_abs : |σ * (ν_lim 2)| = |ν_lim 2| := by rw [abs_mul, hσ_abs, one_mul]
    rw [← hprod_abs, abs_of_nonneg hσν_nn] at habs_ge
    exact ⟨hq_fr, ν_lim, hν_lim_cone, hν_lim_sq, habs_ge⟩
  -- Step 5: Define `a x = sInf S_x` and `b x = sSup S_x` on `euclidBall2 0 ρ_x`
  let S_slice : Vec2 → Set ℝ := fun x => {s ∈ Set.Icc (-δ_s) δ_s | splitVec3 x s ∈ H₁}
  let a : Vec2 → ℝ := fun x => sInf (S_slice x)
  let b : Vec2 → ℝ := fun x => sSup (S_slice x)
  have hab_props : ∀ x ∈ euclidBall2 0 ρ_x,
      -δ_s / 2 ≤ a x ∧ a x ≤ b x ∧ b x ≤ δ_s / 2 ∧
      |a x| ≤ (1 / R₀) * euclidSqFin 2 x ∧
      |b x| ≤ (1 / R₀) * euclidSqFin 2 x ∧
      splitVec3 x (a x) ∈ H₁ ∧ splitVec3 x (b x) ∈ H₁ ∧
      splitVec3 x (a x) ∈ frontier H₁ ∧ splitVec3 x (b x) ∈ frontier H₁ ∧
      (∃ ν_a ∈ extNormalCone3 H₁ (splitVec3 x (a x)),
        euclidSqFin 3 ν_a = 1 ∧ ν_a 2 ≤ -(1 / 2 : ℝ)) ∧
      (∃ ν_b ∈ extNormalCone3 H₁ (splitVec3 x (b x)),
        euclidSqFin 3 ν_b = 1 ∧ (1 / 2 : ℝ) ≤ ν_b 2) ∧
      (∀ s ∈ Set.Ioo (-δ_s) δ_s, (splitVec3 x s ∈ H₁ ↔ a x ≤ s ∧ s ≤ b x)) := by
    intro x hx
    have hS_closed : IsClosed (S_slice x) := by
      have hc : Continuous (fun s : ℝ => splitVec3 x s) :=
        continuous_splitVec3.comp (continuous_const.prodMk continuous_id)
      exact isClosed_Icc.inter (hH₁_closed.preimage hc)
    have hS_bdd_lo : BddBelow (S_slice x) := ⟨-δ_s, fun _ hs => hs.1.1⟩
    have hS_bdd_hi : BddAbove (S_slice x) := ⟨δ_s, fun _ hs => hs.1.2⟩
    obtain ⟨s_w, hs_w_Icc, hs_w_H₁⟩ := hvert_nonempty x hx
    have hS_ne : (S_slice x).Nonempty := ⟨s_w, hs_w_Icc, hs_w_H₁⟩
    have ha_mem : a x ∈ S_slice x := hS_closed.csInf_mem hS_ne hS_bdd_lo
    have hb_mem : b x ∈ S_slice x := hS_closed.csSup_mem hS_ne hS_bdd_hi
    have ha_le_b : a x ≤ b x := csInf_le hS_bdd_lo hb_mem
    have ha_quad : |a x| ≤ (1 / R₀) * euclidSqFin 2 x :=
      hpinch x (a x) ha_mem.2 (abs_le.mpr ha_mem.1)
    have hb_quad : |b x| ≤ (1 / R₀) * euclidSqFin 2 x :=
      hpinch x (b x) hb_mem.2 (abs_le.mpr hb_mem.1)
    have hxn := (mem_euclidBall2_iff_norm hρ_x_pos).mp hx
    simp only [sub_zero] at hxn
    have hquad_half : (1 / R₀) * euclidSqFin 2 x < δ_s / 2 := by
      have hx2 : euclidSqFin 2 x < R_x ^ 2 := by
        rw [← sq_euclidNorm2]
        exact sq_lt_sq' (by linarith only [euclidNorm2_nonneg x, hR_x_pos])
          (by dsimp [ρ_x] at hxn; linarith only [hxn, hR_x_pos])
      have h1 := mul_lt_mul_of_pos_left (hx2.trans_le hRx_sq_le) (by positivity : 0 < 1 / R₀)
      have halg : (1 / R₀) * (R₀ * δ_s / 2) = δ_s / 2 := by field_simp [ne_of_gt hR₀_pos]
      linarith only [h1, halg]
    have ha_half : -δ_s / 2 ≤ a x := by
      have := (abs_le.mp (ha_quad.trans hquad_half.le)).1; linarith only [this]
    have hb_half : b x ≤ δ_s / 2 := (abs_le.mp (hb_quad.trans hquad_half.le)).2
    have h_in_δ₁2 : ∀ s : ℝ, |s| ≤ δ_s / 2 → splitVec3 x s ∈ euclidBall3 0 (δ₁ / 2) := by
      intro s hs_abs
      refine ⟨half_pos hδ₁_pos, ?_⟩
      simp only [sub_zero, euclidSq3_splitVec3, ← sq_euclidNorm2]
      have h1 : (euclidNorm2 x) ^ 2 < (δ₁ / 16) ^ 2 :=
        sq_lt_sq' (by linarith only [euclidNorm2_nonneg x, hδ₁_pos])
          (by dsimp [ρ_x] at hxn; linarith only [hxn, hRx_le_δ₁, hδ₁_pos])
      have h2 : s ^ 2 ≤ (δ₁ / 8) ^ 2 := by
        rw [← sq_abs s]
        exact sq_le_sq' (by linarith only [abs_nonneg s, hδ₁_pos])
          (by linarith only [hs_abs, hδ_s_le_δ₁, hδ₁_pos])
      nlinarith only [h1, h2, hδ₁_pos]
    -- Apply Step 4 at `a x` (`σ = -1`) and `b x` (`σ = 1`)
    have ha_abs_half : |a x| ≤ δ_s / 2 := (ha_quad.trans hquad_half.le)
    have hb_abs_half : |b x| ≤ δ_s / 2 := (hb_quad.trans hquad_half.le)
    obtain ⟨ha_fr, ν_a, hνa_cone, hνa_sq, hνa_le⟩ :=
      hex_normal_of_vertical_ext_ray ha_mem.2 (h_in_δ₁2 (a x) ha_abs_half)
        (by norm_num : |(-1 : ℝ)| = 1) (half_pos hδ_s_pos) fun t ⟨ht_pos, ht_le⟩ => by
          intro hmem
          have hrew : splitVec3 x (a x) + ((-1) * t) • e₃ = splitVec3 x (a x - t) := by
            dsimp [e₃]; rw [splitVec3_smul, splitVec3_add]; simp [sub_eq_add_neg]
          rw [hrew] at hmem
          have hs_Icc : a x - t ∈ Set.Icc (-δ_s) δ_s :=
            ⟨by linarith only [ha_half, ht_le],
             by linarith only [ (abs_le.mp ha_abs_half).2, ht_pos, hδ_s_pos]⟩
          have hle := csInf_le hS_bdd_lo ⟨hs_Icc, hmem⟩
          linarith only [hle, ht_pos]
    obtain ⟨hb_fr, ν_b, hνb_cone, hνb_sq, hνb_ge⟩ :=
      hex_normal_of_vertical_ext_ray hb_mem.2 (h_in_δ₁2 (b x) hb_abs_half)
        (by norm_num : |(1 : ℝ)| = 1) (half_pos hδ_s_pos) fun t ⟨ht_pos, ht_le⟩ => by
          intro hmem
          have hrew : splitVec3 x (b x) + (1 * t) • e₃ = splitVec3 x (b x + t) := by
            dsimp [e₃]; rw [splitVec3_smul, splitVec3_add]; simp
          rw [hrew] at hmem
          have hs_Icc : b x + t ∈ Set.Icc (-δ_s) δ_s :=
            ⟨by linarith only [(abs_le.mp hb_abs_half).1, ht_pos, hδ_s_pos],
             by linarith only [hb_half, ht_le]⟩
          have hge := le_csSup hS_bdd_hi ⟨hs_Icc, hmem⟩
          linarith only [hge, ht_pos]
    refine ⟨ha_half, ha_le_b, hb_half, ha_quad, hb_quad, ha_mem.2, hb_mem.2,
      ha_fr, hb_fr,
      ⟨ν_a, hνa_cone, hνa_sq, by linarith only [hνa_le]⟩,
      ⟨ν_b, hνb_cone, hνb_sq, by linarith only [hνb_ge]⟩,
      fun s hs => ?_⟩
    constructor
    · intro hsH
      exact ⟨csInf_le hS_bdd_lo ⟨⟨hs.1.le, hs.2.le⟩, hsH⟩,
        le_csSup hS_bdd_hi ⟨⟨hs.1.le, hs.2.le⟩, hsH⟩⟩
    · rintro ⟨has, hsb⟩
      by_contra hs_notH
      have hlt_a : a x < s := lt_of_le_of_ne has fun h0 => hs_notH (h0 ▸ ha_mem.2)
      have hlt_b : s < b x := lt_of_le_of_ne hsb fun h0 => hs_notH (h0 ▸ hb_mem.2)
      let S_low : Set ℝ := {u ∈ Set.Icc (a x) s | splitVec3 x u ∈ H₁}
      have hSlow_closed : IsClosed S_low := by
        have hc : Continuous (fun u : ℝ => splitVec3 x u) :=
          continuous_splitVec3.comp (continuous_const.prodMk continuous_id)
        exact isClosed_Icc.inter (hH₁_closed.preimage hc)
      have hSlow_bdd : BddAbove S_low := ⟨s, fun _ hu => hu.1.2⟩
      have hSlow_ne : S_low.Nonempty := ⟨a x, ⟨le_rfl, hlt_a.le⟩, ha_mem.2⟩
      let s₁ : ℝ := sSup S_low
      have hs₁_mem : s₁ ∈ S_low := hSlow_closed.csSup_mem hSlow_ne hSlow_bdd
      have hs₁_lt_s : s₁ < s := lt_of_le_of_ne hs₁_mem.1.2 fun h0 => hs_notH (h0 ▸ hs₁_mem.2)
      have hs₁_abs : |s₁| ≤ δ_s / 2 :=
        abs_le.mpr ⟨by linarith only [ha_half, hs₁_mem.1.1],
          by linarith only [hb_half, hs₁_lt_s, hlt_b]⟩
      obtain ⟨hs₁_fr, ν₁, hν₁_cone, hν₁_sq, hν₁_ge⟩ :=
        hex_normal_of_vertical_ext_ray hs₁_mem.2 (h_in_δ₁2 s₁ hs₁_abs)
          (by norm_num : |(1 : ℝ)| = 1) (sub_pos.mpr hs₁_lt_s) fun t ⟨ht_pos, ht_le⟩ => by
            intro hmem
            have hrew : splitVec3 x s₁ + (1 * t) • e₃ = splitVec3 x (s₁ + t) := by
              dsimp [e₃]; rw [splitVec3_smul, splitVec3_add]; simp
            rw [hrew] at hmem
            have hu_Icc : s₁ + t ∈ Set.Icc (a x) s :=
              ⟨by linarith only [hs₁_mem.1.1, ht_pos], by linarith only [ht_le]⟩
            have hge := le_csSup hSlow_bdd ⟨hu_Icc, hmem⟩
            change s₁ + t ≤ s₁ at hge
            linarith only [hge, ht_pos]
      have hq₁_r2 : splitVec3 x s₁ ∈ frontier H₁ ∩ euclidBall3 0 (r₀ / 2) := by
        refine ⟨hs₁_fr, (mem_euclidBall3_iff_norm (half_pos hr₀_pos)).mpr ?_⟩
        have hn := (mem_euclidBall3_iff_norm (half_pos hδ₁_pos)).mp (h_in_δ₁2 s₁ hs₁_abs)
        linarith only [hn, hδ₁_pos, hδ₁_lt_r2]
      have hineq := ((hfed1 _ hq₁_r2 ν₁ hν₁_sq).2 hν₁_cone) (splitVec3 x (b x)) hb_mem.2
      rw [splitVec3_sub, sub_self, euclidSq3_splitVec3, euclidSq2_zero, zero_add] at hineq
      conv at hineq => lhs; rw [← splitVec3_projVec2 ν₁]
      rw [euclidDot3_splitVec3] at hineq
      have hd0 : euclidDot2 (projVec2 ν₁) 0 = 0 := by unfold euclidDot2; simp
      rw [hd0, zero_add] at hineq
      have hbs₁_pos : 0 < b x - s₁ := by linarith only [hs₁_lt_s, hlt_b]
      have hbs₁_le : b x - s₁ ≤ R₀ / 16 := by
        linarith only [hb_half, (abs_le.mp hs₁_abs).1, hδ_s_le_R]
      have hlhs : (1 / 2) * (b x - s₁) ≤ ν₁ 2 * (b x - s₁) :=
        mul_le_mul_of_nonneg_right (by linarith only [hν₁_ge]) hbs₁_pos.le
      have hrhs : (1 / (2 * R₀)) * (b x - s₁) ^ 2 ≤ (1 / 32) * (b x - s₁) := by
        rw [sq]
        have hm := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hbs₁_le hbs₁_pos.le) (by positivity : 0 ≤ 1 / (2 * R₀))
        have halg : (1 / (2 * R₀)) * ((R₀ / 16) * (b x - s₁)) = (1 / 32) * (b x - s₁) := by
          field_simp [ne_of_gt hR₀_pos]; ring
        linarith only [hm, halg]
      linarith only [hineq, hlhs, hrhs, hbs₁_pos]
  -- Step 6: Apply `lipschitz_and_semiconvex_of_lower_normal_bound` to `a` and `-b` (`c = 1 / 2`)
  have h2ρ_le : 2 * ρ_x ≤ (1 / 2 : ℝ) * R₀ / 4 := by
    dsimp [ρ_x]; linarith only [hRx_le_R4]
  have hδ2_le : δ_s / 2 ≤ (1 / 2 : ℝ) * R₀ / 4 := by
    linarith only [hδ_s_le_R, hR₀_pos, hδ_s_pos]
  have hq_r2_of_half : ∀ x ∈ euclidBall2 0 ρ_x, ∀ s : ℝ, |s| ≤ δ_s / 2 →
      splitVec3 x s ∈ euclidBall3 0 (r₀ / 2) := by
    intro x hx s hs_abs
    refine ⟨half_pos hr₀_pos, ?_⟩
    simp only [sub_zero, euclidSq3_splitVec3, ← sq_euclidNorm2]
    have hxn := (mem_euclidBall2_iff_norm hρ_x_pos).mp hx
    simp only [sub_zero] at hxn
    have h1 : (euclidNorm2 x) ^ 2 < (δ₁ / 4) ^ 2 :=
      sq_lt_sq' (by linarith only [euclidNorm2_nonneg x, hδ₁_pos])
        (by dsimp [ρ_x] at hxn; linarith only [hxn, hRx_le_δ₁, hδ₁_pos])
    have h2 : s ^ 2 ≤ (δ₁ / 4) ^ 2 := by
      rw [← sq_abs s]
      exact sq_le_sq' (by linarith only [abs_nonneg s, hδ₁_pos])
        (by linarith only [hs_abs, hδ_s_le_δ₁, hδ₁_pos])
    nlinarith only [h1, h2, hδ₁_pos, hδ₁_lt_r2]
  have ha_abs_bd : ∀ x ∈ euclidBall2 0 ρ_x, |a x| ≤ δ_s / 2 := fun x hx =>
    abs_le.mpr ⟨by linarith only [(hab_props x hx).1],
      (hab_props x hx).2.1.trans (hab_props x hx).2.2.1⟩
  have hb_abs_bd : ∀ x ∈ euclidBall2 0 ρ_x, |b x| ≤ δ_s / 2 := fun x hx =>
    abs_le.mpr ⟨by linarith only [(hab_props x hx).1, (hab_props x hx).2.1],
      (hab_props x hx).2.2.1⟩
  obtain ⟨hC₀_nn, ha_lip_raw, ha_conv₀⟩ :=
    lipschitz_and_semiconvex_of_lower_normal_bound hR₀_pos (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num) hρ_x_pos h2ρ_le hδ2_le ha_abs_bd fun x hx => by
        obtain ⟨ν_a, hνa_cone, hνa_sq, hνa_le⟩ :=
          (hab_props x hx).2.2.2.2.2.2.2.2.2.1
        have hpr2 : splitVec3 x (a x) ∈ frontier H₁ ∩ euclidBall3 0 (r₀ / 2) :=
          ⟨(hab_props x hx).2.2.2.2.2.2.2.1, hq_r2_of_half x hx (a x) (ha_abs_bd x hx)⟩
        exact ⟨ν_a, hνa_sq, hνa_le, fun y hy =>
          ((hfed1 _ hpr2 ν_a hνa_sq).2 hνa_cone) _ (hab_props y hy).2.2.2.2.2.1⟩
  obtain ⟨_, hmb_lip_raw, hmb_conv₀⟩ :=
    lipschitz_and_semiconvex_of_lower_normal_bound (v := fun x => -b x)
      hR₀_pos (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hρ_x_pos h2ρ_le hδ2_le
      (fun x hx => by rw [abs_neg]; exact hb_abs_bd x hx) fun x hx => by
        obtain ⟨ν_b, hνb_cone, hνb_sq, hνb_ge⟩ :=
          (hab_props x hx).2.2.2.2.2.2.2.2.2.2.1
        have hpr2 : splitVec3 x (b x) ∈ frontier H₁ ∩ euclidBall3 0 (r₀ / 2) :=
          ⟨(hab_props x hx).2.2.2.2.2.2.2.2.1, hq_r2_of_half x hx (b x) (hb_abs_bd x hx)⟩
        let ν_refl : Vec3 := splitVec3 (projVec2 ν_b) (-ν_b 2)
        have hrefl_sq : euclidSqFin 3 ν_refl = 1 := by
          dsimp [ν_refl]
          rw [euclidSq3_splitVec3, neg_sq, ← euclidSq3_splitVec3, splitVec3_projVec2]
          exact hνb_sq
        refine ⟨ν_refl, hrefl_sq, ?_, fun y hy => ?_⟩
        · show -ν_b 2 ≤ -(1 / 2 : ℝ); linarith only [hνb_ge]
        · have hineq := ((hfed1 _ hpr2 ν_b hνb_sq).2 hνb_cone) _ (hab_props y hy).2.2.2.2.2.2.1
          conv at hineq => lhs; rw [← splitVec3_projVec2 ν_b]
          rw [splitVec3_sub, euclidDot3_splitVec3, euclidSq3_splitVec3] at hineq
          dsimp [ν_refl]
          rw [splitVec3_sub, euclidDot3_splitVec3, euclidSq3_splitVec3]
          have h1 : (-ν_b 2) * (-b y - -b x) = ν_b 2 * (b y - b x) := by ring
          have h2 : (-b y - -b x) ^ 2 = (b y - b x) ^ 2 := by ring
          rw [h1, h2]; exact hineq
  -- Combine `C₀` and `2 / R₀` into a single constant `C' = max C₀ (2 / R₀)`
  let C₀ : ℝ := (1 + (2 / (1 / 2 : ℝ)) ^ 2) / (2 * (1 / 2 : ℝ) * R₀)
  let C' : ℝ := max C₀ (2 / R₀)
  have hC'_nn : 0 ≤ C' := hC₀_nn.trans (le_max_left _ _)
  have ha_conv : ConvexOn ℝ (euclidBall2 0 ρ_x) (fun x => a x + C' * euclidSqFin 2 x) := by
    change ConvexOn ℝ (euclidBall2 0 ρ_x) (fun x => a x + C₀ * euclidSqFin 2 x) at ha_conv₀
    have hc1 := convexOn_add_nonneg_euclidSq2 ha_conv₀ (sub_nonneg.mpr (le_max_left C₀ (2 / R₀)))
    have hfn : (fun x : Vec2 => (a x + C₀ * euclidSqFin 2 x) + (C' - C₀) * euclidSqFin 2 x) =
        fun x : Vec2 => a x + C' * euclidSqFin 2 x := by
      ext x; ring
    rwa [hfn] at hc1
  have hmb_conv : ConvexOn ℝ (euclidBall2 0 ρ_x) (fun x => -b x + C' * euclidSqFin 2 x) := by
    change ConvexOn ℝ (euclidBall2 0 ρ_x) (fun x => -b x + C₀ * euclidSqFin 2 x) at hmb_conv₀
    have hc1 := convexOn_add_nonneg_euclidSq2 hmb_conv₀ (sub_nonneg.mpr (le_max_left C₀ (2 / R₀)))
    have hfn : (fun x : Vec2 => (-b x + C₀ * euclidSqFin 2 x) + (C' - C₀) * euclidSqFin 2 x) =
        fun x : Vec2 => -b x + C' * euclidSqFin 2 x := by
      ext x; ring
    rwa [hfn] at hc1
  have h0_B : (0 : Vec2) ∈ euclidBall2 0 ρ_x :=
    (mem_euclidBall2_iff_norm hρ_x_pos).mpr (by simp [euclidNorm2_zero]; exact hρ_x_pos)
  have ha0 : a 0 = 0 := by
    have hq := (hab_props 0 h0_B).2.2.2.1
    rw [euclidSq2_zero, mul_zero] at hq
    exact abs_eq_zero.mp (le_antisymm hq (abs_nonneg _))
  have hb0 : b 0 = 0 := by
    have hq := (hab_props 0 h0_B).2.2.2.2.1
    rw [euclidSq2_zero, mul_zero] at hq
    exact abs_eq_zero.mp (le_antisymm hq (abs_nonneg _))
  have hda0 : HasFDerivAt a (0 : Vec2 →L[ℝ] ℝ) 0 :=
    hasFDerivAt_zero_of_abs_le_euclidSq2 hρ_x_pos (by positivity : 0 ≤ 1 / R₀) ha0
      fun x hx => (hab_props x hx).2.2.2.1
  have hdb0 : HasFDerivAt b (0 : Vec2 →L[ℝ] ℝ) 0 :=
    hasFDerivAt_zero_of_abs_le_euclidSq2 hρ_x_pos (by positivity : 0 ≤ 1 / R₀) hb0
      fun x hx => (hab_props x hx).2.2.2.2.1
  have hab_sum_quad : ∀ x ∈ euclidBall2 0 ρ_x, |a x| + |b x| ≤ C' * euclidSqFin 2 x := by
    intro x hx
    have h1 := (hab_props x hx).2.2.2.1
    have h2 := (hab_props x hx).2.2.2.2.1
    have h3 : (2 / R₀) * euclidSqFin 2 x ≤ C' * euclidSqFin 2 x :=
      mul_le_mul_of_nonneg_right (le_max_right C₀ (2 / R₀)) (euclidSqFin_nonneg 2 x)
    linarith only [h1, h2, h3,
      (by ring : (1 / R₀) * euclidSqFin 2 x + (1 / R₀) * euclidSqFin 2 x =
        (2 / R₀) * euclidSqFin 2 x)]
  have hab_lip4 : ∀ x ∈ euclidBall2 0 ρ_x, ∀ y ∈ euclidBall2 0 ρ_x,
      |a y - a x| ≤ 4 * euclidNorm2 (y - x) ∧ |b y - b x| ≤ 4 * euclidNorm2 (y - x) := by
    intro x hx y hy
    have h4 : (2 / (1 / 2 : ℝ)) = 4 := by norm_num
    have ha1 := ha_lip_raw x hx y hy
    have hb1 := hmb_lip_raw x hx y hy
    rw [h4] at ha1 hb1
    have hb_abs : |-b y - -b x| = |b y - b x| := by
      rw [show -b y - -b x = -(b y - b x) by ring, abs_neg]
    rw [hb_abs] at hb1
    exact ⟨ha1, hb1⟩
  exact ⟨ρ_x, δ_s, C', a, b, hρ_x_pos, hδ_s_pos, hC'_nn, hbox_in_amb,
    ha0, hb0, hda0, hdb0,
    fun x hx => ⟨(hab_props x hx).1, (hab_props x hx).2.1, (hab_props x hx).2.2.1⟩,
    hab_sum_quad, hab_lip4, ha_conv, hmb_conv,
    fun x hx s hs => (hab_props x hx).2.2.2.2.2.2.2.2.2.2.2 s hs,
    fun x hx => ⟨(hab_props x hx).2.2.2.2.2.2.2.1, (hab_props x hx).2.2.2.2.2.2.2.2.1⟩⟩



/-- Transfer Federer's positive-reach exterior normal-cone package `(hfed1, hfed2, hfed3)` from
`H₀ ⊆ ℝ³` to the orthogonally rotated preimage `H₁ = {z : Vec3 | Q *ᵥ z ∈ H₀}` (`Qᵀ * Q = 1`,
`Q * Qᵀ = 1`, `IsUnit Q.det`). -/
lemma orthMatrix3_transfer_positive_reach3
    {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQtQ : Q.transpose * Q = 1) (hQQt : Q * Q.transpose = 1) (hQdet : IsUnit Q.det)
    {H₀ : Set Vec3} {r₀ R₀ : ℝ}
    (h0_fr₀ : (0 : Vec3) ∈ frontier H₀)
    (hfed1_0 : ∀ p ∈ frontier H₀ ∩ euclidBall3 0 (r₀ / 2), ∀ ν : Vec3, euclidSqFin 3 ν = 1 →
      (ν ∈ extNormalCone3 H₀ p ↔ ∀ y ∈ H₀, R₀ ^ 2 ≤ euclidSqFin 3 (y - (p + R₀ • ν))) ∧
      (ν ∈ extNormalCone3 H₀ p →
        ∀ y ∈ H₀, euclidDot3 ν (y - p) ≤ (1 / (2 * R₀)) * euclidSqFin 3 (y - p)))
    (hfed2_0 : ∀ p ∈ frontier H₀ ∩ euclidBall3 0 (r₀ / 2),
      ∃ ν ∈ extNormalCone3 H₀ p, euclidSqFin 3 ν = 1)
    (hfed3_0 : ∀ {p : Vec3}, p ∈ frontier H₀ ∩ euclidBall3 0 (r₀ / 2) →
      ∀ (p_seq α_seq : ℕ → Vec3) (α : Vec3),
        (∀ k : ℕ, p_seq k ∈ frontier H₀ ∩ euclidBall3 0 (r₀ / 2) ∧
          α_seq k ∈ extNormalCone3 H₀ (p_seq k)) →
        Tendsto p_seq atTop (𝓝 p) → Tendsto α_seq atTop (𝓝 α) →
        α ∈ extNormalCone3 H₀ p) :
    let H₁ : Set Vec3 := {z : Vec3 | Q.mulVec z ∈ H₀}
    (0 : Vec3) ∈ frontier H₁ ∧
    (∀ p ∈ frontier H₁ ∩ euclidBall3 0 (r₀ / 2), ∀ ν : Vec3, euclidSqFin 3 ν = 1 →
      (ν ∈ extNormalCone3 H₁ p ↔ ∀ y ∈ H₁, R₀ ^ 2 ≤ euclidSqFin 3 (y - (p + R₀ • ν))) ∧
      (ν ∈ extNormalCone3 H₁ p →
        ∀ y ∈ H₁, euclidDot3 ν (y - p) ≤ (1 / (2 * R₀)) * euclidSqFin 3 (y - p))) ∧
    (∀ p ∈ frontier H₁ ∩ euclidBall3 0 (r₀ / 2),
      ∃ ν ∈ extNormalCone3 H₁ p, euclidSqFin 3 ν = 1) ∧
    (∀ {p : Vec3}, p ∈ frontier H₁ ∩ euclidBall3 0 (r₀ / 2) →
      ∀ (p_seq α_seq : ℕ → Vec3) (α : Vec3),
        (∀ k : ℕ, p_seq k ∈ frontier H₁ ∩ euclidBall3 0 (r₀ / 2) ∧
          α_seq k ∈ extNormalCone3 H₁ (p_seq k)) →
        Tendsto p_seq atTop (𝓝 p) → Tendsto α_seq atTop (𝓝 α) →
        α ∈ extNormalCone3 H₁ p) := by
  intro H₁
  obtain ⟨hdot, hsq, _, hball, hfr, hcone⟩ :=
    orthMatrix3_euclid_and_cone_invariance hQtQ hQQt hQdet
  have hQ0 : Q.mulVec 0 = 0 := (by simp)
  have h0_fr₁ : (0 : Vec3) ∈ frontier H₁ := by
    rw [hfr H₀ 0, hQ0]; exact h0_fr₀
  have hp_map : ∀ {p : Vec3},
      p ∈ frontier H₁ ∩ euclidBall3 0 (r₀ / 2) →
      Q.mulVec p ∈ frontier H₀ ∩ euclidBall3 0 (r₀ / 2) := by
    intro p ⟨hp_fr, hp_b⟩
    refine ⟨(hfr H₀ p).mp hp_fr, ?_⟩
    rw [← hQ0]; exact (hball 0 p (r₀ / 2)).mpr hp_b
  have hQ_cont : Continuous Q.mulVec :=
    continuous_pi fun i => by
      have hfn : (fun v : Vec3 => (Q.mulVec v) i) =
          fun v : Vec3 => ∑ j : Fin 3, Q i j * v j := by
        ext v; simp [Matrix.mulVec, dotProduct]
      rw [hfn]
      exact continuous_finsetSum Finset.univ fun j _ => continuous_const.mul (continuous_apply j)
  refine ⟨h0_fr₁, ?_, ?_, ?_⟩
  · intro p hp ν hν_sq
    have hQp := hp_map hp
    have hQν_sq : euclidSqFin 3 (Q.mulVec ν) = 1 := by rw [hsq ν, hν_sq]
    obtain ⟨hf1, hf2⟩ := hfed1_0 (Q.mulVec p) hQp (Q.mulVec ν) hQν_sq
    refine ⟨?_, fun hν_c y hy => ?_⟩
    · rw [hcone H₀ p ν, hf1]
      constructor
      · intro hall y hy
        have h := hall (Q.mulVec y) hy
        have hrew : Q.mulVec y - (Q.mulVec p + R₀ • Q.mulVec ν) =
            Q.mulVec (y - (p + R₀ • ν)) := by
          rw [← Matrix.mulVec_smul, ← Matrix.mulVec_add, ← Matrix.mulVec_sub]
        rwa [hrew, hsq] at h
      · intro hall w hw
        let y : Vec3 := Q.transpose.mulVec w
        have hQy : Q.mulVec y = w := by
          dsimp [y]; rw [Matrix.mulVec_mulVec, hQQt, Matrix.one_mulVec]
        have hy : y ∈ H₁ := by show Q.mulVec y ∈ H₀; rwa [hQy]
        have h := hall y hy
        have hrew : Q.mulVec (y - (p + R₀ • ν)) =
            w - (Q.mulVec p + R₀ • Q.mulVec ν) := by
          rw [Matrix.mulVec_sub, hQy, Matrix.mulVec_add, Matrix.mulVec_smul]
        rwa [← hsq (y - (p + R₀ • ν)), hrew] at h
    · have hQν_c : Q.mulVec ν ∈ extNormalCone3 H₀ (Q.mulVec p) := (hcone H₀ p ν).mp hν_c
      have h := hf2 hQν_c (Q.mulVec y) hy
      rw [← Matrix.mulVec_sub, hdot, hsq] at h
      exact h
  · intro p hp
    obtain ⟨μ, hμ_c, hμ_sq⟩ := hfed2_0 (Q.mulVec p) (hp_map hp)
    let ν : Vec3 := Q.transpose.mulVec μ
    have hQν : Q.mulVec ν = μ := by
      dsimp [ν]; rw [Matrix.mulVec_mulVec, hQQt, Matrix.one_mulVec]
    refine ⟨ν, (hcone H₀ p ν).mpr (by rwa [hQν]), ?_⟩
    rw [← hsq ν, hQν, hμ_sq]
  · intro p hp p_seq α_seq α hseq hp_lim hα_lim
    rw [hcone H₀ p α]
    exact hfed3_0 (hp_map hp) (fun k => Q.mulVec (p_seq k)) (fun k => Q.mulVec (α_seq k))
      (Q.mulVec α)
      (fun k => ⟨hp_map (hseq k).1, (hcone H₀ (p_seq k) (α_seq k)).mp (hseq k).2⟩)
      ((hQ_cont.tendsto p).comp hp_lim) ((hQ_cont.tendsto α).comp hα_lim)

private lemma maximal_ext_chart_ball
    {S : RotatingDegenerateVacuumExterior4} {P : DegenerateCollarConvexityPackage4 S}
    {ε₀ : ℝ}
    {H : Set Vec3} {Z : VecField4} {Φ : ℝ → Vec4 → Vec4}
    (hfam : IsMaximalFamilyExt4 S P ε₀ H Z Φ)
    {q₀ : Vec3} (hq₀ : q₀ ∈ frontier H ∩ S.openErgoregion3)
    {L : Matrix (Fin 3) (Fin 3) ℝ} (hL : IsUnit L.det)
    {U_amb₀ : Set Vec3} (hU_amb₀_open : IsOpen U_amb₀) (hq₀_Uamb₀ : q₀ ∈ U_amb₀) :
    ∃ r : ℝ, 0 < r ∧ ∀ z ∈ euclidBall3 0 r,
      q₀ + L.mulVec z ∈ U_amb₀ \ closure P.C_minus := by
  let e_chart := linearChartHomeomorph3 q₀ L hL
  have hq₀_H : q₀ ∈ H := by rw [← hfam.H_compact.isClosed.closure_eq]; exact hq₀.1.1
  have hq₀_not_clCm : q₀ ∉ closure P.C_minus := fun hcl =>
    (hfam.H_sub_H0 hq₀_H).2 (P.closure_C_minus_sub ⟨hcl, hq₀.2.1⟩)
  let U_amb : Set Vec3 := U_amb₀ \ closure P.C_minus
  have hU_amb_open : IsOpen U_amb := hU_amb₀_open.sdiff isClosed_closure
  have h0_preU : (0 : Vec3) ∈ e_chart ⁻¹' U_amb := by
    show q₀ + L.mulVec 0 ∈ U_amb
    rw [Matrix.mulVec_zero, add_zero]
    exact ⟨hq₀_Uamb₀, hq₀_not_clCm⟩
  obtain ⟨r_m, hr_m_pos, hr_m_sub⟩ :=
    Metric.isOpen_iff.mp (hU_amb_open.preimage e_chart.continuous) 0 h0_preU
  refine ⟨r_m, hr_m_pos, fun z hz => hr_m_sub ?_⟩
  rw [mem_ball, dist_zero_right]
  have hzn := (mem_euclidBall3_iff_norm hr_m_pos).mp hz
  rw [sub_zero] at hzn
  exact (norm_pi_le_euclidNorm3 z).trans_lt hzn

/-- **Radu Lemma 4.5(i)** (`arXiv:2609.23872v3`, pages 38–39, `(4.37)–(4.38)`):
if `(H, Z, Φ) ∈ ℱ` (`0 < ε₀`) and `q₀ ∈ frontier H ∩ S.openErgoregion3` has a pointed exterior
normal cone (`N_H(q₀) ∩ (-N_H(q₀)) = {0}`), then there exist a linear chart
`(x, s) ↦ q₀ + L *ᵥ (x, s)` (`IsUnit L.det`) centered at `q₀` (`(0, 0) ↦ q₀`), open box radii
`ρ_x, δ_s > 0`, constants `C' ≥ 0`, `K_lip > 0`, and a `K_lip`-Lipschitz function
`v : Vec2 → ℝ` (`v 0 = 0`, `|v x| ≤ δ_s / 2`) such that `x ↦ v x + C' * |x|²` is convex on
`euclidBall2 0 ρ_x`, the chart box lies in `S.openErgoregion3 \ closure P.C_minus` with exterior
in `extDomain3 S P H`, `H` in the box is `{s ≥ v(x)}`, and `frontier H` in the box is `{s = v(x)}`. -/
theorem maximal_ext_local_semiconvex_graph_pointed
    {S : RotatingDegenerateVacuumExterior4} {P : DegenerateCollarConvexityPackage4 S}
    {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    {H : Set Vec3} {Z : VecField4} {Φ : ℝ → Vec4 → Vec4}
    (hfam : IsMaximalFamilyExt4 S P ε₀ H Z Φ)
    {q₀ : Vec3} (hq₀ : q₀ ∈ frontier H ∩ S.openErgoregion3)
    (hpointed : ∀ α ∈ extNormalCone3 H q₀, -α ∈ extNormalCone3 H q₀ → α = 0) :
    ∃ (L : Matrix (Fin 3) (Fin 3) ℝ) (ρ_x δ_s C' K_lip : ℝ) (v : Vec2 → ℝ),
      IsUnit L.det ∧ 0 < ρ_x ∧ 0 < δ_s ∧ 0 ≤ C' ∧ 0 < K_lip ∧
      (∀ x ∈ euclidBall2 0 ρ_x, ∀ s ∈ Set.Ioo (-δ_s) δ_s,
        q₀ + L.mulVec (splitVec3 x s) ∈ S.openErgoregion3 \ closure P.C_minus) ∧
      (∀ x ∈ euclidBall2 0 ρ_x, ∀ s ∈ Set.Ioo (-δ_s) δ_s,
        (q₀ + L.mulVec (splitVec3 x s) ∉ H ↔
          q₀ + L.mulVec (splitVec3 x s) ∈ extDomain3 S P H)) ∧
      v 0 = 0 ∧
      (∀ x ∈ euclidBall2 0 ρ_x, |v x| ≤ δ_s / 2) ∧
      (∀ x ∈ euclidBall2 0 ρ_x, ∀ y ∈ euclidBall2 0 ρ_x,
        |v y - v x| ≤ K_lip * euclidNorm2 (y - x)) ∧
      ConvexOn ℝ (euclidBall2 0 ρ_x) (fun x => v x + C' * euclidSqFin 2 x) ∧
      (∀ x ∈ euclidBall2 0 ρ_x, ∀ s ∈ Set.Ioo (-δ_s) δ_s,
        (q₀ + L.mulVec (splitVec3 x s) ∈ H ↔ v x ≤ s)) ∧
      (∀ x ∈ euclidBall2 0 ρ_x, ∀ s ∈ Set.Ioo (-δ_s) δ_s,
        (q₀ + L.mulVec (splitVec3 x s) ∈ frontier H ↔ s = v x)) := by
  -- Pointedness rules out `IsLineCone3 (extNormalCone3 H q₀)`
  have hnot_line : ¬ IsLineCone3 (extNormalCone3 H q₀) := by
    rintro ⟨e, he_ne, hC⟩
    have he1 : e ∈ extNormalCone3 H q₀ := by rw [hC]; exact ⟨1, (one_smul ℝ e).symm⟩
    have he2 : -e ∈ extNormalCone3 H q₀ := by rw [hC]; exact ⟨-1, by simp⟩
    exact he_ne (hpointed e he1 he2)
  -- Extract positive local reach `(L₀, r₀, R₀)` from Lemma 4.3 and `Z_q₀ ⊥ N_H(q₀)` from Lemma 4.4
  obtain ⟨L₀, U_amb₀, r₀, R₀, _, hL₀, _, hU_amb₀_open, hq₀_Uamb₀, hU_amb₀_erg, hU_amb₀_sdiff,
    hr₀_pos, hR₀_pos, h4R₀_lt, _, _, h0_frHL₀, _, _, _, _, hfed1_L₀, hfed2_L₀, hfed3_L₀⟩ :=
    maximal_ext_positive_local_reach hε₀ hfam hq₀
  obtain ⟨V_jet, _, c_jet, J_loc, _, hq₀_Vjet, _, _, _, hc_jet_pos, _, _, _, _, hjet_q₀⟩ :=
    maximal_ext_local_jet_bounds_and_limit hε₀ hfam hq₀
  obtain ⟨_, _, hZq₀_quad, hZq₀_orth, _⟩ := hjet_q₀ q₀ ⟨hq₀.1, hq₀_Vjet⟩ hnot_line
  let Z_q₀ : Vec3 := spatialProj4 (vecFromKillJet4 S.g (spacetimePoint4 0 q₀) (J_loc q₀))
  have hZq₀_ne : Z_q₀ ≠ 0 := by
    intro h0
    have hq0 : quadForm3 (quotientMetric3 S q₀) Z_q₀ = 0 := by
      rw [h0]; unfold quadForm3 bilinForm3; simp
    have hneg : -(c_jet ^ 2) < 0 := neg_neg_of_pos (sq_pos_of_pos hc_jet_pos)
    linarith only [hZq₀_quad, hq0, hneg]
  let H_L₀ : Set Vec3 := {w : Vec3 | q₀ + L₀.mulVec w ∈ H}
  let C₀ : Set Vec3 := extNormalCone3 H_L₀ 0
  have hmul_L₀ : L₀⁻¹ * L₀ = 1 := Matrix.nonsing_inv_mul L₀ hL₀
  have hinv_L₀ : L₀ * L₀⁻¹ = 1 := Matrix.mul_nonsing_inv L₀ hL₀
  have hL₀t_inv : L₀.transpose * (L₀⁻¹).transpose = 1 := by
    rw [← Matrix.transpose_mul, hmul_L₀, Matrix.transpose_one]
  have hC₀_iff : ∀ β : Vec3, β ∈ C₀ ↔ (L₀⁻¹).transpose.mulVec β ∈ extNormalCone3 H q₀ := by
    intro β
    have h := @mem_extNormalCone3_linearChart_iff H q₀ L₀ hL₀ 0 ((L₀⁻¹).transpose.mulVec β)
    simp only [Matrix.mulVec_zero, add_zero, Matrix.mulVec_mulVec, hL₀t_inv,
      Matrix.one_mulVec] at h
    exact h.symm
  have hC₀_pointed : ∀ β ∈ C₀, -β ∈ C₀ → β = 0 := by
    intro β hβ hnβ
    have hα := (hC₀_iff β).mp hβ
    have hnα : -((L₀⁻¹).transpose.mulVec β) ∈ extNormalCone3 H q₀ := by
      rw [← Matrix.mulVec_neg]; exact (hC₀_iff (-β)).mp hnβ
    have h0 := hpointed _ hα hnα
    have := congr_arg L₀.transpose.mulVec h0
    rwa [Matrix.mulVec_mulVec, hL₀t_inv, Matrix.one_mulVec, Matrix.mulVec_zero] at this
  let V₀ : Vec3 := L₀⁻¹.mulVec Z_q₀
  have hV₀_ne : V₀ ≠ 0 := by
    intro h0; apply hZq₀_ne
    have := congr_arg L₀.mulVec h0
    rwa [Matrix.mulVec_mulVec, hinv_L₀, Matrix.one_mulVec, Matrix.mulVec_zero] at this
  have hV₀_orth : ∀ β ∈ C₀, euclidDot3 β V₀ = 0 := by
    intro β hβ
    have hα := hZq₀_orth _ ((hC₀_iff β).mp hβ)
    change euclidDot3 ((L₀⁻¹).transpose.mulVec β) Z_q₀ = 0 at hα
    have hid : euclidDot3 ((L₀⁻¹).transpose.mulVec β) Z_q₀ = euclidDot3 β V₀ := by
      dsimp [V₀]; unfold euclidDot3
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_three]; ring
    rwa [← hid]
  have h0_r2_L₀ : (0 : Vec3) ∈ frontier H_L₀ ∩ euclidBall3 0 (r₀ / 2) :=
    ⟨h0_frHL₀, (mem_euclidBall3_iff_norm (half_pos hr₀_pos)).mpr
      (by rw [sub_zero, (euclidNorm3_eq_zero_iff 0).mpr rfl]; exact half_pos hr₀_pos)⟩
  have hSC₀_closed : IsClosed {ν ∈ C₀ | euclidSqFin 3 ν = 1} := by
    have heq : {ν ∈ C₀ | euclidSqFin 3 ν = 1} =
        {ν : Vec3 | euclidSqFin 3 (ν - 0) = 1} ∩
        ⋂ y ∈ H_L₀, {ν : Vec3 | R₀ ^ 2 ≤ euclidSqFin 3 (y - R₀ • ν)} := by
      ext ν
      constructor
      · rintro ⟨hνC, hν1⟩
        refine ⟨?_, Set.mem_iInter.mpr fun y => Set.mem_iInter.mpr fun hy => ?_⟩
        · show euclidSqFin 3 (ν - 0) = 1
          simpa only [sub_zero] using hν1
        · show R₀ ^ 2 ≤ euclidSqFin 3 (y - R₀ • ν)
          have h := ((hfed1_L₀ 0 h0_r2_L₀ ν hν1).1.mp hνC) y hy
          simpa only [zero_add] using h
      · rintro ⟨hν1_sub, hall⟩
        have hν1_raw : euclidSqFin 3 (ν - 0) = 1 := hν1_sub
        have hν1 : euclidSqFin 3 ν = 1 := by simpa only [sub_zero] using hν1_raw
        refine ⟨(hfed1_L₀ 0 h0_r2_L₀ ν hν1).1.mpr fun y hy => ?_, hν1⟩
        have h : R₀ ^ 2 ≤ euclidSqFin 3 (y - R₀ • ν) :=
          (Set.mem_iInter.mp (Set.mem_iInter.mp hall y) hy)
        simpa only [zero_add] using h
    rw [heq]
    refine (isClosed_eq (contDiff_euclidSqFin_sub 3 0).continuous continuous_const).inter ?_
    refine isClosed_biInter fun y _ => isClosed_le continuous_const ?_
    have hc : Continuous (fun ν : Vec3 => y - R₀ • ν) :=
      (continuous_const (y := y)).sub
        ((continuous_const (y := R₀)).smul (continuous_id (X := Vec3)))
    have hcomp : Continuous (fun ν : Vec3 => euclidSqFin 3 ((y - R₀ • ν) - 0)) :=
      (contDiff_euclidSqFin_sub 3 0).continuous.comp hc
    simpa only [sub_zero] using hcomp
  obtain ⟨ν₀_seed, hν₀_C₀, hν₀_sq⟩ := hfed2_L₀ 0 h0_r2_L₀
  obtain ⟨E₀, c, hE₀_sq, hc_pos, hc_le, hE₀_sep⟩ :=
    exists_separating_unit_of_pointed_orth_cone3
      (fun {α β} h1 h2 => extNormalCone3_add h1 h2)
      (fun {α} h1 {t} ht => extNormalCone3_smul h1 ht)
      hC₀_pointed hV₀_ne hV₀_orth hSC₀_closed hν₀_C₀ hν₀_sq
  have hnE₀_sq : euclidSqFin 3 (-E₀) = 1 := by
    unfold euclidSqFin at hE₀_sq ⊢; simpa using hE₀_sq
  obtain ⟨Q_rot, hQtQ, hQQt, hQdet, _, hQ_e3⟩ := exists_orthMatrix3_col2 hnE₀_sq
  let L : Matrix (Fin 3) (Fin 3) ℝ := L₀ * Q_rot
  have hL : IsUnit L.det := by rw [Matrix.det_mul]; exact hL₀.mul hQdet
  let H₁ : Set Vec3 := {z : Vec3 | Q_rot.mulVec z ∈ H_L₀}
  have hH₁_eq : H₁ = {z : Vec3 | q₀ + L.mulVec z ∈ H} := by
    ext z; dsimp [H₁, H_L₀, L]; rw [Matrix.mulVec_mulVec]
  let e_chart := linearChartHomeomorph3 q₀ L hL
  have hH₁_closed : IsClosed H₁ := by
    rw [hH₁_eq]; exact hfam.H_compact.isClosed.preimage e_chart.continuous
  obtain ⟨r_amb, hr_amb_pos, hr_amb_U⟩ :=
    maximal_ext_chart_ball hfam hq₀ hL hU_amb₀_open hq₀_Uamb₀
  -- Transfer positive reach to `H₁` and verify `ν 2 < -2 * c` at `0`
  obtain ⟨h0_fr₁, hfed1_1, hfed2_1, hfed3_1⟩ :=
    orthMatrix3_transfer_positive_reach3 hQtQ hQQt hQdet h0_frHL₀ hfed1_L₀ hfed2_L₀ hfed3_L₀
  obtain ⟨hdot_Q, hsq_Q, _, _, _, hcone_Q⟩ :=
    orthMatrix3_euclid_and_cone_invariance hQtQ hQQt hQdet
  have h0_lower : ∀ ν ∈ extNormalCone3 H₁ 0, euclidSqFin 3 ν = 1 → ν 2 < -2 * c := by
    intro ν hν_c hν_sq
    have hQν_c : Q_rot.mulVec ν ∈ C₀ := by
      have h := (hcone_Q H_L₀ 0 ν).mp hν_c
      rwa [Matrix.mulVec_zero] at h
    have hQν_sq : euclidSqFin 3 (Q_rot.mulVec ν) = 1 := by rw [hsq_Q ν, hν_sq]
    have hsep := hE₀_sep (Q_rot.mulVec ν) hQν_c hQν_sq
    have hdot_e3 : euclidDot3 (Q_rot.mulVec ν) E₀ = -(ν 2) := by
      have h1 : E₀ = -(Q_rot.mulVec (splitVec3 0 1)) := by rw [hQ_e3, neg_neg]
      rw [h1, euclidDot3_neg_right, hdot_Q ν (splitVec3 0 1)]
      unfold euclidDot3 splitVec3; simp [Fin.sum_univ_three]
    linarith only [hsep, hdot_e3]
  obtain ⟨ρ_x, δ_s, C', K_lip, v, hρ_x_pos, hδ_s_pos, hC'_nn, hK_pos, hbox_amb,
    hv0, hv_abs, hv_lip, hv_conv, hv_mem_iff, hv_fr_iff⟩ :=
    positive_reach_semiconvex_graph_of_lower_normals3 hH₁_closed h0_fr₁ hr₀_pos hR₀_pos h4R₀_lt
      hc_pos hc_le hr_amb_pos hfed1_1 hfed2_1 hfed3_1 h0_lower
  have hfr_L_iff := fun z : Vec3 => @mem_frontier_linearChart_iff H q₀ L hL z
  refine ⟨L, ρ_x, δ_s, C', K_lip, v, hL, hρ_x_pos, hδ_s_pos, hC'_nn, hK_pos,
    fun x hx s hs => ?_, fun x hx s hs => ?_,
    hv0, hv_abs, hv_lip, hv_conv,
    fun x hx s hs => ?_, fun x hx s hs => ?_⟩
  · have hu := hr_amb_U (splitVec3 x s) (hbox_amb x hx s hs)
    exact ⟨hU_amb₀_erg hu.1, hu.2⟩
  · have hu := hr_amb_U (splitVec3 x s) (hbox_amb x hx s hs)
    constructor
    · intro hnotH
      have hqs : q₀ + L.mulVec (splitVec3 x s) ∈ U_amb₀ \ H := ⟨hu.1, hnotH⟩
      rw [hU_amb₀_sdiff] at hqs
      exact hqs.2
    · intro hW hH
      exact disjoint_extDomain3_of_subset_collarH0 hfam.H_sub_H0 _ hH hW
  · have h := hv_mem_iff x hx s hs
    rw [hH₁_eq] at h; exact h
  · have h := hv_fr_iff x hx s hs
    rw [hH₁_eq] at h
    exact (hfr_L_iff (splitVec3 x s)).symm.trans h

/-- **Radu Lemma 4.5(ii)** (`arXiv:2609.23872v3`, pages 38–39, `(4.39)–(4.41)`):
if `(H, Z, Φ) ∈ ℱ` (`0 < ε₀`) and `q₀ ∈ frontier H ∩ S.openErgoregion3` has a `1`-dimensional line
exterior normal cone (`IsLineCone3 (extNormalCone3 H q₀)`), then there exist a linear chart
`(x, s) ↦ q₀ + L *ᵥ (x, s)` (`IsUnit L.det`) centered at `q₀` (`(0, 0) ↦ q₀`), open box radii
`ρ_x, δ_s > 0`, a constant `C' ≥ 0`, and `4`-Lipschitz functions `a, b : Vec2 → ℝ` with
`a 0 = b 0 = 0`, `Da(0) = Db(0) = 0`, `-δ_s / 2 ≤ a x ≤ b x ≤ δ_s / 2`, and
`|a x| + |b x| ≤ C' * |x|²` such that both `a(x) + C' |x|²` and `-b(x) + C' |x|²` are convex on
`euclidBall2 0 ρ_x`, `H` in the box is `{a(x) ≤ s ≤ b(x)}`, and both graphs `{s = a(x)}` and
`{s = b(x)}` lie in `frontier H`. -/
theorem maximal_ext_local_semiconvex_graph_line
    {S : RotatingDegenerateVacuumExterior4} {P : DegenerateCollarConvexityPackage4 S}
    {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    {H : Set Vec3} {Z : VecField4} {Φ : ℝ → Vec4 → Vec4}
    (hfam : IsMaximalFamilyExt4 S P ε₀ H Z Φ)
    {q₀ : Vec3} (hq₀ : q₀ ∈ frontier H ∩ S.openErgoregion3)
    (hline : IsLineCone3 (extNormalCone3 H q₀)) :
    ∃ (L : Matrix (Fin 3) (Fin 3) ℝ) (ρ_x δ_s C' : ℝ) (a b : Vec2 → ℝ),
      IsUnit L.det ∧ 0 < ρ_x ∧ 0 < δ_s ∧ 0 ≤ C' ∧
      (∀ x ∈ euclidBall2 0 ρ_x, ∀ s ∈ Set.Ioo (-δ_s) δ_s,
        q₀ + L.mulVec (splitVec3 x s) ∈ S.openErgoregion3 \ closure P.C_minus) ∧
      (∀ x ∈ euclidBall2 0 ρ_x, ∀ s ∈ Set.Ioo (-δ_s) δ_s,
        (q₀ + L.mulVec (splitVec3 x s) ∉ H ↔
          q₀ + L.mulVec (splitVec3 x s) ∈ extDomain3 S P H)) ∧
      a 0 = 0 ∧ b 0 = 0 ∧
      HasFDerivAt a (0 : Vec2 →L[ℝ] ℝ) 0 ∧
      HasFDerivAt b (0 : Vec2 →L[ℝ] ℝ) 0 ∧
      (∀ x ∈ euclidBall2 0 ρ_x, -δ_s / 2 ≤ a x ∧ a x ≤ b x ∧ b x ≤ δ_s / 2) ∧
      (∀ x ∈ euclidBall2 0 ρ_x, |a x| + |b x| ≤ C' * euclidSqFin 2 x) ∧
      (∀ x ∈ euclidBall2 0 ρ_x, ∀ y ∈ euclidBall2 0 ρ_x,
        |a y - a x| ≤ 4 * euclidNorm2 (y - x) ∧ |b y - b x| ≤ 4 * euclidNorm2 (y - x)) ∧
      ConvexOn ℝ (euclidBall2 0 ρ_x) (fun x => a x + C' * euclidSqFin 2 x) ∧
      ConvexOn ℝ (euclidBall2 0 ρ_x) (fun x => -b x + C' * euclidSqFin 2 x) ∧
      (∀ x ∈ euclidBall2 0 ρ_x, ∀ s ∈ Set.Ioo (-δ_s) δ_s,
        (q₀ + L.mulVec (splitVec3 x s) ∈ H ↔ a x ≤ s ∧ s ≤ b x)) ∧
      (∀ x ∈ euclidBall2 0 ρ_x,
        q₀ + L.mulVec (splitVec3 x (a x)) ∈ frontier H ∧
        q₀ + L.mulVec (splitVec3 x (b x)) ∈ frontier H) := by
  obtain ⟨L₀, U_amb₀, r₀, R₀, _, hL₀, _, hU_amb₀_open, hq₀_Uamb₀, hU_amb₀_erg, hU_amb₀_sdiff,
    hr₀_pos, hR₀_pos, h4R₀_lt, _, _, h0_frHL₀, _, _, _, _, hfed1_L₀, hfed2_L₀, hfed3_L₀⟩ :=
    maximal_ext_positive_local_reach hε₀ hfam hq₀
  let H_L₀ : Set Vec3 := {w : Vec3 | q₀ + L₀.mulVec w ∈ H}
  have hline_L₀ : IsLineCone3 (extNormalCone3 H_L₀ 0) := by
    have h := @isLineCone3_linearChart_iff H q₀ L₀ hL₀ 0
    simp only [Matrix.mulVec_zero, add_zero] at h
    exact h.mp hline
  rcases hline_L₀ with ⟨w_line, hw_ne, hC₀_eq⟩
  have hw_pos : 0 < euclidNorm3 w_line :=
    lt_of_le_of_ne (euclidNorm3_nonneg w_line) fun h0 =>
      hw_ne ((euclidNorm3_eq_zero_iff w_line).mp h0.symm)
  let e_line : Vec3 := (euclidNorm3 w_line)⁻¹ • w_line
  have he_line_sq : euclidSqFin 3 e_line = 1 := by
    dsimp [e_line]; rw [euclidSq3_smul, ← sq_euclidNorm3']
    have hne : euclidNorm3 w_line ≠ 0 := ne_of_gt hw_pos
    field_simp [hne]
  obtain ⟨Q_rot, hQtQ, hQQt, hQdet, _, hQ_e3⟩ := exists_orthMatrix3_col2 he_line_sq
  let L : Matrix (Fin 3) (Fin 3) ℝ := L₀ * Q_rot
  have hL : IsUnit L.det := by rw [Matrix.det_mul]; exact hL₀.mul hQdet
  let H₁ : Set Vec3 := {z : Vec3 | Q_rot.mulVec z ∈ H_L₀}
  have hH₁_eq : H₁ = {z : Vec3 | q₀ + L.mulVec z ∈ H} := by
    ext z; dsimp [H₁, H_L₀, L]; rw [Matrix.mulVec_mulVec]
  let e_chart := linearChartHomeomorph3 q₀ L hL
  have hH₁_closed : IsClosed H₁ := by
    rw [hH₁_eq]; exact hfam.H_compact.isClosed.preimage e_chart.continuous
  obtain ⟨r_amb, hr_amb_pos, hr_amb_U⟩ :=
    maximal_ext_chart_ball hfam hq₀ hL hU_amb₀_open hq₀_Uamb₀
  -- Transfer positive reach to `H₁` and verify `extNormalCone3 H₁ 0 = ℝ · splitVec3 0 1`
  obtain ⟨h0_fr₁, hfed1_1, hfed2_1, hfed3_1⟩ :=
    orthMatrix3_transfer_positive_reach3 hQtQ hQQt hQdet h0_frHL₀ hfed1_L₀ hfed2_L₀ hfed3_L₀
  obtain ⟨_, _, _, _, _, hcone_Q⟩ :=
    orthMatrix3_euclid_and_cone_invariance hQtQ hQQt hQdet
  have he3_pos : splitVec3 0 1 ∈ extNormalCone3 H₁ 0 := by
    rw [hcone_Q H_L₀ 0 (splitVec3 0 1), Matrix.mulVec_zero, hQ_e3, hC₀_eq]
    exact ⟨(euclidNorm3 w_line)⁻¹, rfl⟩
  have he3_neg : -(splitVec3 0 1) ∈ extNormalCone3 H₁ 0 := by
    rw [hcone_Q H_L₀ 0 (-(splitVec3 0 1)), Matrix.mulVec_zero, Matrix.mulVec_neg, hQ_e3, hC₀_eq]
    exact ⟨-((euclidNorm3 w_line)⁻¹), by dsimp [e_line]; rw [neg_smul]⟩
  have h0_abs1 : ∀ ν ∈ extNormalCone3 H₁ 0, euclidSqFin 3 ν = 1 → |ν 2| = 1 := by
    intro ν hν_c hν_sq
    have hQν : Q_rot.mulVec ν ∈ extNormalCone3 H_L₀ 0 := by
      have h := (hcone_Q H_L₀ 0 ν).mp hν_c
      rwa [Matrix.mulVec_zero] at h
    rw [hC₀_eq] at hQν
    rcases hQν with ⟨t, ht⟩
    have hrel : Q_rot.mulVec ν = Q_rot.mulVec ((t * euclidNorm3 w_line) • splitVec3 0 1) := by
      rw [Matrix.mulVec_smul, hQ_e3]
      dsimp [e_line]
      rw [smul_smul, mul_assoc, mul_inv_cancel₀ (ne_of_gt hw_pos), mul_one, ht]
    have hν_eq : ν = (t * euclidNorm3 w_line) • splitVec3 0 1 := by
      have := congr_arg Q_rot.transpose.mulVec hrel
      simpa only [Matrix.mulVec_mulVec, hQtQ, Matrix.one_mulVec] using this
    have hν2_eq : ν 2 = t * euclidNorm3 w_line := by
      rw [hν_eq]; simp [splitVec3]
    have hsq_eq : (ν 2) ^ 2 = 1 := by
      rw [hν_eq, euclidSq3_smul, euclidSq3_splitVec3, euclidSq2_zero, zero_add,
        one_pow, mul_one] at hν_sq
      rw [hν2_eq]; exact hν_sq
    rw [← Real.sqrt_sq_eq_abs, hsq_eq, Real.sqrt_one]
  obtain ⟨ρ_x, δ_s, C', a, b, hρ_x_pos, hδ_s_pos, hC'_nn, hbox_amb,
    ha0, hb0, hda0, hdb0, hab_half, hab_quad, hab_lip, ha_conv, hmb_conv,
    hab_mem_iff, hab_fr⟩ :=
    positive_reach_semiconvex_slab_of_line_cone3 hH₁_closed h0_fr₁ hr₀_pos hR₀_pos h4R₀_lt
      hr_amb_pos hfed1_1 hfed2_1 hfed3_1 he3_pos he3_neg h0_abs1
  have hfr_L_iff := fun z : Vec3 => @mem_frontier_linearChart_iff H q₀ L hL z
  refine ⟨L, ρ_x, δ_s, C', a, b, hL, hρ_x_pos, hδ_s_pos, hC'_nn,
    fun x hx s hs => ?_, fun x hx s hs => ?_,
    ha0, hb0, hda0, hdb0, hab_half, hab_quad, hab_lip, ha_conv, hmb_conv,
    fun x hx s hs => ?_, fun x hx => ?_⟩
  · have hu := hr_amb_U (splitVec3 x s) (hbox_amb x hx s hs)
    exact ⟨hU_amb₀_erg hu.1, hu.2⟩
  · have hu := hr_amb_U (splitVec3 x s) (hbox_amb x hx s hs)
    constructor
    · intro hnotH
      have hqs : q₀ + L.mulVec (splitVec3 x s) ∈ U_amb₀ \ H := ⟨hu.1, hnotH⟩
      rw [hU_amb₀_sdiff] at hqs
      exact hqs.2
    · intro hW hH
      exact disjoint_extDomain3_of_subset_collarH0 hfam.H_sub_H0 _ hH hW
  · have h := hab_mem_iff x hx s hs
    rw [hH₁_eq] at h; exact h
  · obtain ⟨hfa, hfb⟩ := hab_fr x hx
    rw [hH₁_eq] at hfa hfb
    exact ⟨(hfr_L_iff _).mp hfa, (hfr_L_iff _).mp hfb⟩

end TruthMines.DegenerateErgoregionKillingExtension
