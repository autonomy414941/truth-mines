import TruthMines.YauMinimalHypersurfaceEigenvalue.SphericalSuspensionAndDarboux

/-!
# Inductive Spherical Poincaré Hierarchy on `UnitSphere (n + 1)` (`λ_1`, `λ_2`, `λ_{3,odd}`)

Completes the spherical suspension induction on `UnitSphere (n + 1)` (`S^{n+1} ⊂ ℝ^{n+2}`) for all
`n : ℕ` (`d = n + 1 ≥ 1`) with respect to the true recursive Riemannian measure
`sphereRiemannianIntegral n`, establishing three unconditional `C¹` Poincaré / Rayleigh lower bounds
with zero eigenfunction-attainment hypotheses:

1. `sphere_poincare_first`: `∫_{S^{n+1}} F = 0 ⟹ (n + 1) ∫ F² ≤ ∫ |∇^{S^{n+1}} F|²`.
2. `sphere_poincare_second`: `∫_{S^{n+1}} F = 0` and `∀ j, ∫_{S^{n+1}} y_j F = 0 ⟹`
   `2(n + 2) ∫ F² ≤ ∫ |∇^{S^{n+1}} F|²`.
3. `sphere_poincare_third_odd`: `F(-y) = -F(y)` on `S^{n+1}` and `∀ j, ∫_{S^{n+1}} y_j F = 0 ⟹`
   `3(n + 3) ∫ F² ≤ ∫ |∇^{S^{n+1}} F|²`.
-/

set_option autoImplicit false

namespace TruthMines.YauMinimalHypersurfaceEigenvalue

open scoped BigOperators

lemma pcont_prod_slice_left {X : Type*} [TopologicalSpace X]
    {G : ℝ × X → ℝ} (hG : Continuous G) (φ : ℝ) :
    Continuous (fun x : X => G (φ, x)) :=
  hG.comp (continuous_const.prodMk continuous_id)

lemma pcont_prod_slice_right {X : Type*} [TopologicalSpace X]
    {G : ℝ × X → ℝ} (hG : Continuous G) (x : X) :
    Continuous (fun φ : ℝ => G (φ, x)) :=
  hG.comp (continuous_id.prodMk continuous_const)

lemma phd_finsetSum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {f' : ι → ℝ} {x : ℝ}
    (hd : ∀ i ∈ s, HasDerivAt (f i) (f' i) x) :
    HasDerivAt (fun t => ∑ i ∈ s, f i t) (∑ i ∈ s, f' i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const x (0 : ℝ)
  | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hd a (Finset.mem_insert_self a s)).add
        (ih (fun i hi => hd i (Finset.mem_insert_of_mem hi)))


/-! ## Section 5: Suspension Mode Decomposition and the Three Spherical Poincaré Theorems -/

/-- `L²(S^{n+1})` orthogonal Pythagoras decomposition into mean + mean-zero remainder. -/
lemma sphere_l2_mean_pythagoras (n : ℕ) (g : UnitSphere (n + 1) → ℝ) (hg : Continuous g) :
    let I := sphereRiemannianIntegral n
    let V := I.eval (fun _ => (1 : ℝ)) (pcont_const 1)
    let g₀ := (1 / V) * I.eval g hg
    let r : UnitSphere (n + 1) → ℝ := fun ω => g ω - g₀
    I.eval r (pcont_sub hg (pcont_const g₀)) = 0 ∧
    I.eval (fun ω => (g ω) ^ 2) (pcont_sq hg) =
      V * g₀ ^ 2 + I.eval (fun ω => (r ω) ^ 2) (pcont_sq (pcont_sub hg (pcont_const g₀))) := by
  intro I V g₀ r
  have hV_pos : 0 < V := sphereRiemannianIntegral_vol_pos n
  have hV_ne : V ≠ 0 := ne_of_gt hV_pos
  have hr_c : Continuous r := pcont_sub hg (pcont_const g₀)
  have hr_mean : I.eval r hr_c = 0 := by
    dsimp [r]
    rw [I.map_sub _ _ hg (pcont_const g₀), I.eval_const]
    change I.eval g hg - ((1 / V) * I.eval g hg) * V = 0
    field_simp [hV_ne]; ring
  refine ⟨hr_mean, ?_⟩
  have hpt : ∀ ω : UnitSphere (n + 1), (g ω) ^ 2 = (g₀ ^ 2 + (r ω) ^ 2) + (2 * g₀) * r ω := by
    intro ω; dsimp [r]; ring
  have hc1 := pcont_add (pcont_const (g₀ ^ 2)) (pcont_sq hr_c)
  have hc2 := pcont_const_mul (2 * g₀) hr_c
  rw [I.eval_congr _ (pcont_add hc1 hc2) hpt,
    I.map_add _ _ hc1 hc2,
    I.map_add _ _ (pcont_const _) (pcont_sq hr_c),
    I.eval_const, I.map_const_mul (2 * g₀) r hr_c, hr_mean, mul_zero, add_zero]
  dsimp [V, I]; ring

/-- `L²(S^{n+1})` orthogonal Pythagoras decomposition into mean + first harmonics + remainder. -/
lemma sphere_l2_linear_pythagoras (n : ℕ) (g : UnitSphere (n + 1) → ℝ) (hg : Continuous g) :
    let I := sphereRiemannianIntegral n
    let V := I.eval (fun _ => (1 : ℝ)) (pcont_const 1)
    let g₀ := (1 / V) * I.eval g hg
    let g₁ : Fin (n + 2) → ℝ := fun a =>
      (((n + 2 : ℕ) : ℝ) / V) *
        I.eval (fun ω => ω.1 a * g ω) (pcont_mul (continuous_unitSphere_coord (n + 1) a) hg)
    let r : UnitSphere (n + 1) → ℝ := fun ω => g ω - g₀ - ∑ a : Fin (n + 2), g₁ a * ω.1 a
    have hr_c : Continuous r :=
      pcont_sub (pcont_sub hg (pcont_const g₀))
        (continuous_finsetSum Finset.univ (fun a _ =>
          pcont_const_mul (g₁ a) (continuous_unitSphere_coord (n + 1) a)))
    I.eval r hr_c = 0 ∧
    (∀ a : Fin (n + 2),
      I.eval (fun ω => ω.1 a * r ω)
        (pcont_mul (continuous_unitSphere_coord (n + 1) a) hr_c) = 0) ∧
    I.eval (fun ω => (g ω) ^ 2) (pcont_sq hg) =
      V * g₀ ^ 2 + (V / ((n + 2 : ℕ) : ℝ)) * (∑ a : Fin (n + 2), (g₁ a) ^ 2) +
        I.eval (fun ω => (r ω) ^ 2) (pcont_sq hr_c) := by
  intro I V g₀ g₁ r hr_c
  have hV_pos : 0 < V := sphereRiemannianIntegral_vol_pos n
  have hV_ne : V ≠ 0 := ne_of_gt hV_pos
  have hn2_ne : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  let lin : UnitSphere (n + 1) → ℝ := fun ω => ∑ a : Fin (n + 2), g₁ a * ω.1 a
  have hlin_c : Continuous lin :=
    continuous_finsetSum Finset.univ (fun a _ =>
      pcont_const_mul (g₁ a) (continuous_unitSphere_coord (n + 1) a))
  have hlin_mean : I.eval lin hlin_c = 0 := by
    dsimp [lin]
    rw [I.eval_univ_sum (fun a => pcont_const_mul (g₁ a) (continuous_unitSphere_coord (n + 1) a))]
    refine Finset.sum_eq_zero (fun a _ => ?_)
    rw [I.map_const_mul _ _ (continuous_unitSphere_coord (n + 1) _), sphere_int_coord_eq_zero, mul_zero]
  have hr_mean : I.eval r hr_c = 0 := by
    have hpt : ∀ ω, r ω = (g ω - g₀) - lin ω := fun _ => rfl
    rw [I.eval_congr _ (pcont_sub (pcont_sub hg (pcont_const g₀)) hlin_c) hpt,
      I.map_sub _ _ (pcont_sub hg (pcont_const g₀)) hlin_c, hlin_mean, sub_zero,
      I.map_sub _ _ hg (pcont_const g₀), I.eval_const]
    change I.eval g hg - ((1 / V) * I.eval g hg) * V = 0
    field_simp [hV_ne]; ring
  have hr_orth : ∀ a : Fin (n + 2),
      I.eval (fun ω => ω.1 a * r ω)
        (pcont_mul (continuous_unitSphere_coord (n + 1) a) hr_c) = 0 := by
    intro a
    have hpt : ∀ ω : UnitSphere (n + 1),
        ω.1 a * r ω = (ω.1 a * g ω - g₀ * ω.1 a) -
          ∑ b : Fin (n + 2), (g₁ b) * (ω.1 a * ω.1 b) := by
      intro ω; dsimp [r]
      have hmul : ω.1 a * (∑ b : Fin (n + 2), g₁ b * ω.1 b) =
          ∑ b : Fin (n + 2), g₁ b * (ω.1 a * ω.1 b) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
      linarith
    have hc_ag := pcont_mul (continuous_unitSphere_coord (n + 1) a) hg
    have hc_a0 := pcont_const_mul g₀ (continuous_unitSphere_coord (n + 1) a)
    have hc_sum := continuous_finsetSum Finset.univ (fun b _ =>
      pcont_const_mul (g₁ b) (pcont_mul (continuous_unitSphere_coord (n + 1) a)
        (continuous_unitSphere_coord (n + 1) b)))
    rw [I.eval_congr _ (pcont_sub (pcont_sub hc_ag hc_a0) hc_sum) hpt,
      I.map_sub _ _ (pcont_sub hc_ag hc_a0) hc_sum,
      I.map_sub _ _ hc_ag hc_a0,
      I.map_const_mul g₀ _ (continuous_unitSphere_coord (n + 1) a),
      sphere_int_coord_eq_zero, mul_zero, sub_zero,
      I.eval_univ_sum (fun b => pcont_const_mul (g₁ b)
        (pcont_mul (continuous_unitSphere_coord (n + 1) a)
          (continuous_unitSphere_coord (n + 1) b)))]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
    have hoff : ∑ b ∈ Finset.univ.erase a,
        I.eval (fun ω => g₁ b * (ω.1 a * ω.1 b))
          (pcont_const_mul (g₁ b) (pcont_mul (continuous_unitSphere_coord (n + 1) a)
            (continuous_unitSphere_coord (n + 1) b))) = 0 := by
      refine Finset.sum_eq_zero (fun b hb => ?_)
      have hab : a ≠ b := (Finset.ne_of_mem_erase hb).symm
      rw [I.map_const_mul _ _ (pcont_mul (continuous_unitSphere_coord (n + 1) a) (continuous_unitSphere_coord (n + 1) b)), sphere_int_coord_mul_coord n a b]; simp only [hab, ↓reduceIte, mul_zero]
    rw [hoff, add_zero, I.map_const_mul _ _ (pcont_mul (continuous_unitSphere_coord (n + 1) a) (continuous_unitSphere_coord (n + 1) a)), sphere_int_coord_mul_coord n a a]; simp only [↓reduceIte]
    change I.eval (fun ω => ω.1 a * g ω) hc_ag -
      ((((n + 2 : ℕ) : ℝ) / V) * I.eval (fun ω => ω.1 a * g ω) hc_ag) * (V / ((n + 2 : ℕ) : ℝ)) = 0
    field_simp [hV_ne, hn2_ne]; ring
  refine ⟨hr_mean, hr_orth, ?_⟩
  -- Expand g ω = (g₀ + lin ω) + r ω and use orthogonality:
  have hlin_sq :
      I.eval (fun ω => (lin ω) ^ 2) (pcont_sq hlin_c) =
        (V / ((n + 2 : ℕ) : ℝ)) * ∑ a : Fin (n + 2), (g₁ a) ^ 2 := by
    have hpt2 : ∀ ω : UnitSphere (n + 1),
        (lin ω) ^ 2 = ∑ a : Fin (n + 2), ∑ b : Fin (n + 2), (g₁ a * g₁ b) * (ω.1 a * ω.1 b) := by
      intro ω; dsimp [lin]; rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
    have hrow_c : ∀ a : Fin (n + 2), Continuous
        (fun ω : UnitSphere (n + 1) => ∑ b : Fin (n + 2), (g₁ a * g₁ b) * (ω.1 a * ω.1 b)) :=
      fun a => continuous_finsetSum Finset.univ (fun b _ =>
        pcont_const_mul (g₁ a * g₁ b)
          (pcont_mul (continuous_unitSphere_coord (n + 1) a)
            (continuous_unitSphere_coord (n + 1) b)))
    rw [I.eval_congr _ (continuous_finsetSum Finset.univ (fun a _ => hrow_c a)) hpt2,
      I.eval_univ_sum hrow_c]
    have hrow : ∀ a : Fin (n + 2),
        I.eval (fun ω => ∑ b : Fin (n + 2), (g₁ a * g₁ b) * (ω.1 a * ω.1 b)) (hrow_c a) =
          (V / ((n + 2 : ℕ) : ℝ)) * (g₁ a) ^ 2 := by
      intro a
      rw [I.eval_univ_sum (fun b => pcont_const_mul (g₁ a * g₁ b)
        (pcont_mul (continuous_unitSphere_coord (n + 1) a)
          (continuous_unitSphere_coord (n + 1) b)))]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
      have hoff : ∑ b ∈ Finset.univ.erase a,
          I.eval (fun ω => (g₁ a * g₁ b) * (ω.1 a * ω.1 b))
            (pcont_const_mul (g₁ a * g₁ b) (pcont_mul (continuous_unitSphere_coord (n + 1) a)
              (continuous_unitSphere_coord (n + 1) b))) = 0 := by
        refine Finset.sum_eq_zero (fun b hb => ?_)
        have hab : a ≠ b := (Finset.ne_of_mem_erase hb).symm
        rw [I.map_const_mul _ _ (pcont_mul (continuous_unitSphere_coord (n + 1) a) (continuous_unitSphere_coord (n + 1) b)), sphere_int_coord_mul_coord n a b]; simp only [hab, ↓reduceIte, mul_zero]
      rw [hoff, add_zero, I.map_const_mul _ _ (pcont_mul (continuous_unitSphere_coord (n + 1) a) (continuous_unitSphere_coord (n + 1) a)), sphere_int_coord_mul_coord n a a]; simp only [↓reduceIte]
      dsimp [V, I]; ring
    simp_rw [hrow, ← Finset.mul_sum]
  have hlin_r :
      I.eval (fun ω => lin ω * r ω) (pcont_mul hlin_c hr_c) = 0 := by
    have hpt3 : ∀ ω : UnitSphere (n + 1), lin ω * r ω = ∑ a : Fin (n + 2), g₁ a * (ω.1 a * r ω) := by
      intro ω; dsimp [lin]; rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [I.eval_congr _ (continuous_finsetSum Finset.univ (fun a _ =>
        pcont_const_mul (g₁ a) (pcont_mul (continuous_unitSphere_coord (n + 1) a) hr_c))) hpt3,
      I.eval_univ_sum (fun a => pcont_const_mul (g₁ a)
        (pcont_mul (continuous_unitSphere_coord (n + 1) a) hr_c))]
    refine Finset.sum_eq_zero (fun a _ => ?_)
    rw [I.map_const_mul _ _ (pcont_mul (continuous_unitSphere_coord (n + 1) a) hr_c), hr_orth a, mul_zero]
  have hpt_all : ∀ ω : UnitSphere (n + 1),
      (g ω) ^ 2 = ((g₀ ^ 2 + (lin ω) ^ 2 + (r ω) ^ 2) + (2 * g₀) * lin ω) +
        ((2 * g₀) * r ω + 2 * (lin ω * r ω)) := by
    intro ω; dsimp [r, lin]; ring
  have hcA := pcont_add (pcont_add (pcont_const (g₀ ^ 2)) (pcont_sq hlin_c)) (pcont_sq hr_c)
  have hcB := pcont_const_mul (2 * g₀) hlin_c
  have hcC := pcont_add (pcont_const_mul (2 * g₀) hr_c) (pcont_const_mul 2 (pcont_mul hlin_c hr_c))
  rw [I.eval_congr _ (pcont_add (pcont_add hcA hcB) hcC) hpt_all,
    I.map_add _ _ (pcont_add hcA hcB) hcC,
    I.map_add _ _ hcA hcB,
    I.map_add _ _ (pcont_add (pcont_const (g₀ ^ 2)) (pcont_sq hlin_c)) (pcont_sq hr_c),
    I.map_add _ _ (pcont_const (g₀ ^ 2)) (pcont_sq hlin_c),
    I.eval_const, hlin_sq,
    I.map_const_mul (2 * g₀) lin hlin_c, hlin_mean,
    I.map_add _ _ (pcont_const_mul (2 * g₀) hr_c) (pcont_const_mul 2 (pcont_mul hlin_c hr_c)),
    I.map_const_mul (2 * g₀) r hr_c, hr_mean,
    I.map_const_mul 2 _ (pcont_mul hlin_c hr_c), hlin_r]
  dsimp [V, I]; ring

/-- Parametric suspension mean mode `f_0(φ)` and its `φ`-derivative `f_0'(φ)`. -/
noncomputable def suspMeanMode (n : ℕ) (F : (Fin (n + 3) → ℝ) → ℝ)
    (hFs : Continuous (fun p : UnitSphere (n + 2) => F p.1)) (φ : ℝ) : ℝ :=
  let I := sphereRiemannianIntegral n
  let V := I.eval (fun _ => (1 : ℝ)) (pcont_const 1)
  (1 / V) * I.eval (fun ω => F (sphereSusp n φ ω).1) (continuous_sphereSusp_slice n hFs φ)

noncomputable def suspMeanModeDeriv (n : ℕ)
    {U : Set (Fin (n + 3) → ℝ)} (hsub : ∀ p : UnitSphere (n + 2), p.1 ∈ U)
    {F : (Fin (n + 3) → ℝ) → ℝ} {dF : (Fin (n + 3) → ℝ) → Fin (n + 3) → ℝ}
    (hF : HasContPartialsOn U F dF) (φ : ℝ) : ℝ :=
  let I := sphereRiemannianIntegral n
  let V := I.eval (fun _ => (1 : ℝ)) (pcont_const 1)
  (1 / V) * I.eval (fun ω => sphereSuspPhiDeriv n dF φ ω)
    (pcont_prod_slice_left (continuous_sphereSuspPhiDeriv n hsub hF) φ)

lemma suspMeanMode_props (n : ℕ)
    {U : Set (Fin (n + 3) → ℝ)} (hU : IsOpen U) (hsub : ∀ p : UnitSphere (n + 2), p.1 ∈ U)
    {F : (Fin (n + 3) → ℝ) → ℝ} {dF : (Fin (n + 3) → ℝ) → Fin (n + 3) → ℝ}
    (hF : HasContPartialsOn U F dF) :
    let hFs : Continuous (fun p : UnitSphere (n + 2) => F p.1) :=
      (hF.continuousOn_of_isOpen hU).comp_continuous (continuous_unitSphere_val (n + 2)) hsub
    Continuous (suspMeanMode n F hFs) ∧
    Continuous (suspMeanModeDeriv n hsub hF) ∧
    (∀ φ : ℝ, HasDerivAt (suspMeanMode n F hFs) (suspMeanModeDeriv n hsub hF φ) φ) ∧
    suspMeanMode n F hFs 0 = F (Fin.cons 1 (fun _ => 0)) ∧
    suspMeanMode n F hFs Real.pi = F (Fin.cons (-1) (fun _ => 0)) := by
  intro hFs
  let I := sphereRiemannianIntegral n
  let V := I.eval (fun _ => (1 : ℝ)) (pcont_const 1)
  have hV_ne : V ≠ 0 := ne_of_gt (sphereRiemannianIntegral_vol_pos n)
  have hG_c : Continuous (fun q : ℝ × UnitSphere (n + 1) => F (sphereSusp n q.1 q.2).1) :=
    hFs.comp (continuous_sphereSusp n)
  have hG'_c := continuous_sphereSuspPhiDeriv n hsub hF
  refine ⟨pcont_const_mul (1 / V) (I.continuous_param (F := fun q => F (sphereSusp n q.1 q.2).1) hG_c),
    pcont_const_mul (1 / V) (I.continuous_param (F := fun q => sphereSuspPhiDeriv n dF q.1 q.2) hG'_c),
    fun φ => (I.hasDerivAt_param hG_c hG'_c
      (fun t ω => (sphereSusp_deriv_and_gradNormSq n hU hsub hF t ω).1) φ).const_mul (1 / V),
    ?_, ?_⟩
  · unfold suspMeanMode; dsimp only
    have hpt : ∀ ω : UnitSphere (n + 1),
        F (sphereSusp n 0 ω).1 = F (Fin.cons 1 (fun _ => 0)) := by
      intro ω; congr 1; funext k
      refine Fin.cases ?_ (fun a => ?_) k
      · simp [sphereSusp]
      · simp [sphereSusp]
    rw [I.eval_congr _ (pcont_const _) hpt, I.eval_const (F (Fin.cons 1 (fun _ => 0)))]
    change (1 / V) * (F (Fin.cons 1 (fun _ => 0)) * V) = _
    field_simp [hV_ne]
  · unfold suspMeanMode; dsimp only
    have hpt : ∀ ω : UnitSphere (n + 1),
        F (sphereSusp n Real.pi ω).1 = F (Fin.cons (-1) (fun _ => 0)) := by
      intro ω; congr 1; funext k
      refine Fin.cases ?_ (fun a => ?_) k
      · simp [sphereSusp]
      · simp [sphereSusp]
    rw [I.eval_congr _ (pcont_const _) hpt, I.eval_const (F (Fin.cons (-1) (fun _ => 0)))]
    change (1 / V) * (F (Fin.cons (-1) (fun _ => 0)) * V) = _
    field_simp [hV_ne]

/-- Parametric first-harmonic suspension mode `f_{1,a}(φ)` and its `φ`-derivative `f_{1,a}'(φ)`. -/
noncomputable def suspCoordMode (n : ℕ) (F : (Fin (n + 3) → ℝ) → ℝ)
    (hFs : Continuous (fun p : UnitSphere (n + 2) => F p.1)) (a : Fin (n + 2)) (φ : ℝ) : ℝ :=
  let I := sphereRiemannianIntegral n
  let V := I.eval (fun _ => (1 : ℝ)) (pcont_const 1)
  (((n + 2 : ℕ) : ℝ) / V) *
    I.eval (fun ω => ω.1 a * F (sphereSusp n φ ω).1)
      (pcont_mul (continuous_unitSphere_coord (n + 1) a) (continuous_sphereSusp_slice n hFs φ))

noncomputable def suspCoordModeDeriv (n : ℕ)
    {U : Set (Fin (n + 3) → ℝ)} (hsub : ∀ p : UnitSphere (n + 2), p.1 ∈ U)
    {F : (Fin (n + 3) → ℝ) → ℝ} {dF : (Fin (n + 3) → ℝ) → Fin (n + 3) → ℝ}
    (hF : HasContPartialsOn U F dF) (a : Fin (n + 2)) (φ : ℝ) : ℝ :=
  let I := sphereRiemannianIntegral n
  let V := I.eval (fun _ => (1 : ℝ)) (pcont_const 1)
  (((n + 2 : ℕ) : ℝ) / V) *
    I.eval (fun ω => ω.1 a * sphereSuspPhiDeriv n dF φ ω)
      (pcont_mul (continuous_unitSphere_coord (n + 1) a)
        (pcont_prod_slice_left (continuous_sphereSuspPhiDeriv n hsub hF) φ))

lemma suspCoordMode_props (n : ℕ)
    {U : Set (Fin (n + 3) → ℝ)} (hU : IsOpen U) (hsub : ∀ p : UnitSphere (n + 2), p.1 ∈ U)
    {F : (Fin (n + 3) → ℝ) → ℝ} {dF : (Fin (n + 3) → ℝ) → Fin (n + 3) → ℝ}
    (hF : HasContPartialsOn U F dF) (a : Fin (n + 2)) :
    let hFs : Continuous (fun p : UnitSphere (n + 2) => F p.1) :=
      (hF.continuousOn_of_isOpen hU).comp_continuous (continuous_unitSphere_val (n + 2)) hsub
    Continuous (suspCoordMode n F hFs a) ∧
    Continuous (suspCoordModeDeriv n hsub hF a) ∧
    (∀ φ : ℝ, HasDerivAt (suspCoordMode n F hFs a) (suspCoordModeDeriv n hsub hF a φ) φ) ∧
    suspCoordMode n F hFs a 0 = 0 ∧
    suspCoordMode n F hFs a Real.pi = 0 := by
  intro hFs
  let I := sphereRiemannianIntegral n
  let V := I.eval (fun _ => (1 : ℝ)) (pcont_const 1)
  have hG_c : Continuous (fun q : ℝ × UnitSphere (n + 1) =>
      q.2.1 a * F (sphereSusp n q.1 q.2).1) :=
    pcont_mul ((continuous_unitSphere_coord (n + 1) a).comp continuous_snd)
      (hFs.comp (continuous_sphereSusp n))
  have hG'_c : Continuous (fun q : ℝ × UnitSphere (n + 1) =>
      q.2.1 a * sphereSuspPhiDeriv n dF q.1 q.2) :=
    pcont_mul ((continuous_unitSphere_coord (n + 1) a).comp continuous_snd)
      (continuous_sphereSuspPhiDeriv n hsub hF)
  refine ⟨pcont_const_mul (((n + 2 : ℕ) : ℝ) / V)
      (I.continuous_param (F := fun q => q.2.1 a * F (sphereSusp n q.1 q.2).1) hG_c),
    pcont_const_mul (((n + 2 : ℕ) : ℝ) / V)
      (I.continuous_param (F := fun q => q.2.1 a * sphereSuspPhiDeriv n dF q.1 q.2) hG'_c),
    fun φ => (I.hasDerivAt_param hG_c hG'_c
      (fun t ω => ((sphereSusp_deriv_and_gradNormSq n hU hsub hF t ω).1).const_mul (ω.1 a)) φ).const_mul
      (((n + 2 : ℕ) : ℝ) / V),
    ?_, ?_⟩
  · unfold suspCoordMode; dsimp only
    have hpt : ∀ ω : UnitSphere (n + 1),
        ω.1 a * F (sphereSusp n 0 ω).1 = F (Fin.cons 1 (fun _ => 0)) * ω.1 a := by
      intro ω; rw [mul_comm]; congr 1; congr 1; funext k
      refine Fin.cases ?_ (fun b => ?_) k <;> simp [sphereSusp]
    rw [I.eval_congr _ (pcont_const_mul _ (continuous_unitSphere_coord (n + 1) a)) hpt,
      I.map_const_mul _ _ (continuous_unitSphere_coord (n + 1) a), sphere_int_coord_eq_zero, mul_zero, mul_zero]
  · unfold suspCoordMode; dsimp only
    have hpt : ∀ ω : UnitSphere (n + 1),
        ω.1 a * F (sphereSusp n Real.pi ω).1 = F (Fin.cons (-1) (fun _ => 0)) * ω.1 a := by
      intro ω; rw [mul_comm]; congr 1; congr 1; funext k
      refine Fin.cases ?_ (fun b => ?_) k <;> simp [sphereSusp]
    rw [I.eval_congr _ (pcont_const_mul _ (continuous_unitSphere_coord (n + 1) a)) hpt,
      I.map_const_mul _ _ (continuous_unitSphere_coord (n + 1) a), sphere_int_coord_eq_zero, mul_zero, mul_zero]

/-- **1. Unconditional First Spherical Poincaré Inequality on `UnitSphere (n + 1)` (`λ_1 ≥ n + 1`)**:
For every `n : ℕ` and every `C¹` function `F` on an open neighborhood `U` of `UnitSphere (n + 1)`
with `∫_{S^{n+1}} F dσ = 0`,
`(n + 1) ∫_{S^{n+1}} F² dσ ≤ ∫_{S^{n+1}} |∇^{S^{n+1}} F|² dσ`. -/
theorem sphere_poincare_first (n : ℕ) :
    ∀ {U : Set (Fin (n + 2) → ℝ)} (hU : IsOpen U)
      (hsub : ∀ p : UnitSphere (n + 1), p.1 ∈ U)
      {F : (Fin (n + 2) → ℝ) → ℝ} {dF : (Fin (n + 2) → ℝ) → Fin (n + 2) → ℝ}
      (hF : HasContPartialsOn U F dF),
      let hFs : Continuous (fun p : UnitSphere (n + 1) => F p.1) :=
        (hF.continuousOn_of_isOpen hU).comp_continuous (continuous_unitSphere_val (n + 1)) hsub
      (sphereRiemannianIntegral n).eval (fun p => F p.1) hFs = 0 →
      ((n + 1 : ℕ) : ℝ) *
        (sphereRiemannianIntegral n).eval (fun p => (F p.1) ^ 2) (pcont_sq hFs) ≤
      (sphereRiemannianIntegral n).eval (fun p => unitSphereGradNormSq dF p.1)
        (continuous_unitSphereGradNormSq hsub hF) := by
  induction n with
  | zero =>
      intro U hU hsub F dF hF hFs hmean
      let h : ℝ → ℝ := fun θ => F (circleParam θ).1
      let h' : ℝ → ℝ := fun θ =>
        -dF (circleParam θ).1 0 * Real.sin θ + dF (circleParam θ).1 1 * Real.cos θ
      have hh : Continuous h := hFs.comp continuous_circleParam
      have hh' : Continuous h' := by
        refine pcont_add (pcont_mul ?_ Real.continuous_sin) (pcont_mul ?_ Real.continuous_cos)
        · exact ((hF.grad_contOn 0).comp_continuous
            ((continuous_unitSphere_val 1).comp continuous_circleParam)
            (fun θ => hsub (circleParam θ))).neg
        · exact (hF.grad_contOn 1).comp_continuous
            ((continuous_unitSphere_val 1).comp continuous_circleParam)
            (fun θ => hsub (circleParam θ))
      have hd : ∀ θ : ℝ, HasDerivAt h (h' θ) θ :=
        fun θ => (circleParam_deriv_and_gradNormSq hU hsub hF θ).1
      have hper : ∀ θ : ℝ, h (θ + 2 * Real.pi) = h θ := by
        intro θ; dsimp [h]; congr 1; exact congrArg Subtype.val (Subtype.ext (funext fun k => by
        refine Fin.cases ?_ (fun j => ?_) k
        · simp [circleParam, Real.cos_add_two_pi]
        · simp [circleParam, Real.sin_add_two_pi]))
      have hpoinc := circle_poincare_mean_zero hh hh' hd hper hmean
      have hgrad_eq :
          cInt 0 (2 * Real.pi) (fun θ => (h' θ) ^ 2) =
            (sphereRiemannianIntegral 0).eval (fun p => unitSphereGradNormSq dF p.1)
              (continuous_unitSphereGradNormSq hsub hF) := by
        change _ = cInt 0 (2 * Real.pi) (fun θ => unitSphereGradNormSq dF (circleParam θ).1)
        exact cInt_congr (by positivity)
          (fun θ _ => (circleParam_deriv_and_gradNormSq hU hsub hF θ).2.symm)
      rw [← hgrad_eq]
      change ((0 + 1 : ℕ) : ℝ) * cInt 0 (2 * Real.pi) (fun θ => (h θ) ^ 2) ≤ _
      simpa using hpoinc
  | succ n ih =>
      intro U hU hsub F dF hF hFs hmean
      let I := sphereRiemannianIntegral n
      let V := I.eval (fun _ => (1 : ℝ)) (pcont_const 1)
      have hV_pos : 0 < V := sphereRiemannianIntegral_vol_pos n
      let f₀ := suspMeanMode n F hFs
      let f₀' := suspMeanModeDeriv n hsub hF
      obtain ⟨hf₀_c, hf₀'_c, hdf₀, hf₀_0, hf₀_pi⟩ := suspMeanMode_props n hU hsub hF
      let R : ℝ × UnitSphere (n + 1) → ℝ := fun q => F (sphereSusp n q.1 q.2).1 - f₀ q.1
      let R' : ℝ × UnitSphere (n + 1) → ℝ :=
        fun q => sphereSuspPhiDeriv n dF q.1 q.2 - f₀' q.1
      have hR_c : Continuous R :=
        pcont_sub (hFs.comp (continuous_sphereSusp n)) (hf₀_c.comp continuous_fst)
      have hR'_c : Continuous R' :=
        pcont_sub (continuous_sphereSuspPhiDeriv n hsub hF) (hf₀'_c.comp continuous_fst)
      have hdR : ∀ (φ : ℝ) (ω : UnitSphere (n + 1)),
          HasDerivAt (fun t => R (t, ω)) (R' (φ, ω)) φ :=
        fun φ ω => ((sphereSusp_deriv_and_gradNormSq n hU hsub hF φ ω).1).sub (hdf₀ φ)
      have hR_0 : ∀ ω : UnitSphere (n + 1), R (0, ω) = 0 := by
        intro ω; dsimp [R, f₀]; rw [hf₀_0]
        have : F (sphereSusp n 0 ω).1 = F (Fin.cons 1 (fun _ => 0)) := by
          congr 1; funext k; refine Fin.cases ?_ (fun _ => ?_) k <;> simp [sphereSusp]
        rw [this, sub_self]
      have hR_pi : ∀ ω : UnitSphere (n + 1), R (Real.pi, ω) = 0 := by
        intro ω; dsimp [R, f₀]; rw [hf₀_pi]
        have : F (sphereSusp n Real.pi ω).1 = F (Fin.cons (-1) (fun _ => 0)) := by
          congr 1; funext k; refine Fin.cases ?_ (fun _ => ?_) k <;> simp [sphereSusp]
        rw [this, sub_self]
      -- Uniform bound M₁ on |R'| on [0, π] × UnitSphere (n + 1):
      have hcompK : IsCompact (Set.Icc (0 : ℝ) Real.pi ×ˢ (Set.univ : Set (UnitSphere (n + 1)))) :=
        isCompact_Icc.prod isCompact_univ
      obtain ⟨M₀, hM₀⟩ := hcompK.exists_bound_of_continuousOn hR'_c.continuousOn
      set M₁ : ℝ := max M₀ 0
      have hM₁_nn : 0 ≤ M₁ := le_max_right _ _
      have hR'_bnd : ∀ φ ∈ Set.Icc (0 : ℝ) Real.pi, ∀ ω : UnitSphere (n + 1), |R' (φ, ω)| ≤ M₁ := by
        intro φ hφ ω
        have h := hM₀ (φ, ω) ⟨hφ, trivial⟩; rw [Real.norm_eq_abs] at h
        exact le_trans h (le_max_left _ _)
      -- Mean-zero condition for f₀:
      have hf₀_mean : cInt 0 Real.pi (fun φ => f₀ φ * (Real.sin φ) ^ (n + 1)) = 0 := by
        have h1 : (sphereRiemannianIntegral (n + 1)).eval (fun p => F p.1) hFs =
            V * cInt 0 Real.pi (fun φ => f₀ φ * (Real.sin φ) ^ (n + 1)) := by
          change cInt 0 Real.pi (fun φ => (Real.sin φ) ^ (n + 1) *
            I.eval (fun ω => F (sphereSusp n φ ω).1) (continuous_sphereSusp_slice n hFs φ)) = _
          rw [← cInt_const_mul (le_of_lt Real.pi_pos) V
            ((pcont_mul hf₀_c (pcont_pow Real.continuous_sin (n + 1))).continuousOn)]
          refine cInt_congr (le_of_lt Real.pi_pos) (fun φ _ => ?_)
          have hV_ne : V ≠ 0 := ne_of_gt hV_pos
          change (Real.sin φ) ^ (n + 1) * I.eval (fun ω => F (sphereSusp n φ ω).1)
              (continuous_sphereSusp_slice n hFs φ) =
            V * (((1 / V) * I.eval (fun ω => F (sphereSusp n φ ω).1)
              (continuous_sphereSusp_slice n hFs φ)) * (Real.sin φ) ^ (n + 1))
          field_simp [hV_ne]
        rw [hmean] at h1
        exact (mul_eq_zero.mp h1.symm).resolve_left (ne_of_gt hV_pos)
      have hr1_f₀ := poincare_1d_rung1 (n + 1) hf₀_c hf₀'_c hdf₀ hf₀_mean
      -- Define continuous integrands Φ and Ψ on ℝ:
      let ΦF : ℝ → ℝ := fun φ =>
        (Real.sin φ) ^ (n + 1) *
          I.eval (fun ω => (F (sphereSusp n φ ω).1) ^ 2)
            (continuous_sphereSusp_slice n (pcont_sq hFs) φ)
      let ΨG : ℝ → ℝ := fun φ =>
        (Real.sin φ) ^ (n + 1) *
          I.eval (fun ω => unitSphereGradNormSq dF (sphereSusp n φ ω).1)
            (continuous_sphereSusp_slice n (continuous_unitSphereGradNormSq hsub hF) φ)
      have hΦF_c : Continuous ΦF :=
        pcont_mul (pcont_pow Real.continuous_sin (n + 1))
          (continuous_sphereSusp_integral n I (pcont_sq hFs))
      have hΨG_c : Continuous ΨG :=
        pcont_mul (pcont_pow Real.continuous_sin (n + 1))
          (continuous_sphereSusp_integral n I (continuous_unitSphereGradNormSq hsub hF))
      -- Split ΦF = V * f₀² sin^{n+1} + ΦR:
      let ΦR : ℝ → ℝ := fun φ =>
        (Real.sin φ) ^ (n + 1) *
          I.eval (fun ω => (R (φ, ω)) ^ 2)
            (pcont_sq (pcont_prod_slice_left hR_c φ))
      have hΦR_c : Continuous ΦR :=
        pcont_mul (pcont_pow Real.continuous_sin (n + 1))
          (I.continuous_param (F := fun q => (R q) ^ 2) (pcont_sq hR_c))
      have hΦF_split : ∀ φ : ℝ, ΦF φ = V * ((f₀ φ) ^ 2 * (Real.sin φ) ^ (n + 1)) + ΦR φ := by
        intro φ
        dsimp [ΦF, ΦR]
        have hpyth := (sphere_l2_mean_pythagoras n
          (fun ω => F (sphereSusp n φ ω).1) (continuous_sphereSusp_slice n hFs φ)).2
        have h1 : I.eval (fun ω => (F (sphereSusp n φ ω).1) ^ 2)
            (continuous_sphereSusp_slice n (pcont_sq hFs) φ) =
          V * (f₀ φ) ^ 2 + I.eval (fun ω => (R (φ, ω)) ^ 2)
            (pcont_sq (pcont_prod_slice_left hR_c φ)) := by
          refine (I.eval_congr _ _ (fun _ => rfl)).trans (hpyth.trans ?_)
          congr 2
        rw [h1]; ring
      -- Split ΨG = V * (f₀')² sin^{n+1} + ΨR:
      let ΨR : ℝ → ℝ := fun φ =>
        (Real.sin φ) ^ (n + 1) *
          I.eval (fun ω => (R' (φ, ω)) ^ 2 + sphereSuspAngGradSq n dF φ ω)
            (pcont_add (pcont_sq (pcont_prod_slice_left hR'_c φ))
              ((pcont_sub
                (continuous_sphereSusp_slice n (continuous_unitSphereGradNormSq hsub hF) φ)
                (pcont_sq (pcont_prod_slice_left (continuous_sphereSuspPhiDeriv n hsub hF) φ))).congr
                (fun ω => by
                  have h := (sphereSusp_deriv_and_gradNormSq n hU hsub hF φ ω).2.2
                  linarith)))
      have hAng_c : Continuous (fun q : ℝ × UnitSphere (n + 1) => sphereSuspAngGradSq n dF q.1 q.2) := by
        refine (pcont_sub
          ((continuous_unitSphereGradNormSq hsub hF).comp (continuous_sphereSusp n))
          (pcont_sq (continuous_sphereSuspPhiDeriv n hsub hF))).congr (fun q => ?_)
        change unitSphereGradNormSq dF (sphereSusp n q.1 q.2).1 -
            (sphereSuspPhiDeriv n dF q.1 q.2) ^ 2 = sphereSuspAngGradSq n dF q.1 q.2
        have h := (sphereSusp_deriv_and_gradNormSq n hU hsub hF q.1 q.2).2.2
        linarith
      have hΨR_c : Continuous ΨR := by
        have hc0 : Continuous (fun φ : ℝ => (Real.sin φ) ^ (n + 1) *
            I.eval (fun ω => (R' (φ, ω)) ^ 2 + sphereSuspAngGradSq n dF φ ω)
              (pcont_prod_slice_left (pcont_add (pcont_sq hR'_c) hAng_c) φ)) :=
          pcont_mul (pcont_pow Real.continuous_sin (n + 1))
            (I.continuous_param (F := fun q => (R' q) ^ 2 + sphereSuspAngGradSq n dF q.1 q.2)
              (pcont_add (pcont_sq hR'_c) hAng_c))
        exact hc0.congr (fun _ => rfl)
      have hΨG_split : ∀ φ : ℝ, ΨG φ = V * ((f₀' φ) ^ 2 * (Real.sin φ) ^ (n + 1)) + ΨR φ := by
        intro φ; dsimp [ΨG, ΨR]
        have hgrad_pt : ∀ ω : UnitSphere (n + 1),
            unitSphereGradNormSq dF (sphereSusp n φ ω).1 =
              (sphereSuspPhiDeriv n dF φ ω) ^ 2 + sphereSuspAngGradSq n dF φ ω :=
          fun ω => (sphereSusp_deriv_and_gradNormSq n hU hsub hF φ ω).2.2
        have hcd := pcont_prod_slice_left (continuous_sphereSuspPhiDeriv n hsub hF) φ
        have hca := pcont_prod_slice_left hAng_c φ
        have hpyth := (sphere_l2_mean_pythagoras n (fun ω => sphereSuspPhiDeriv n dF φ ω) hcd).2
        have hderiv_mean : (1 / V) * I.eval (fun ω => sphereSuspPhiDeriv n dF φ ω) hcd = f₀' φ := rfl
        rw [I.eval_congr _ (pcont_add (pcont_sq hcd) hca) hgrad_pt,
          I.map_add _ _ (pcont_sq hcd) hca, hpyth, hderiv_mean]
        have hR'_eval :
            I.eval (fun ω => (sphereSuspPhiDeriv n dF φ ω - f₀' φ) ^ 2)
              (pcont_sq (pcont_sub hcd (pcont_const (f₀' φ)))) +
            I.eval (fun ω => sphereSuspAngGradSq n dF φ ω) hca =
            I.eval (fun ω => (R' (φ, ω)) ^ 2 + sphereSuspAngGradSq n dF φ ω)
              (pcont_prod_slice_left (pcont_add (pcont_sq hR'_c) hAng_c) φ) := by
          rw [← I.map_add _ _ (pcont_sq (pcont_sub hcd (pcont_const (f₀' φ)))) hca]
        have hR'_eval2 :
            I.eval (fun ω => (R' (φ, ω)) ^ 2 + sphereSuspAngGradSq n dF φ ω)
              (pcont_prod_slice_left (pcont_add (pcont_sq hR'_c) hAng_c) φ) =
            I.eval (fun ω => (R' (φ, ω)) ^ 2 + sphereSuspAngGradSq n dF φ ω)
              (pcont_add (pcont_sq (pcont_prod_slice_left hR'_c φ))
                ((pcont_sub
                  (continuous_sphereSusp_slice n (continuous_unitSphereGradNormSq hsub hF) φ)
                  (pcont_sq (pcont_prod_slice_left (continuous_sphereSuspPhiDeriv n hsub hF) φ))).congr
                  (fun ω => by
                    have h := (sphereSusp_deriv_and_gradNormSq n hU hsub hF φ ω).2.2
                    linarith))) := rfl
        rw [← hR'_eval2, ← hR'_eval]; ring
      -- Bound (n + 2) ∫_0^π ΦR ≤ ∫_0^π ΨR via [ε, π - ε] Darboux + IH on S^{n+1}:
      have hR_bound : ((n + 2 : ℕ) : ℝ) * cInt 0 Real.pi ΦR ≤ cInt 0 Real.pi ΨR := by
        refine cInt_zero_pi_le_of_Icc_eps hΦR_c hΨR_c
          (fun φ hφ => mul_nonneg (pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hφ.1 hφ.2) _)
            (I.nonneg_of_pointwise _ _ (fun _ => sq_nonneg _)))
          (fun φ hφ => mul_nonneg (pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hφ.1 hφ.2) _)
            (I.nonneg_of_pointwise _ _ (fun ω =>
              add_nonneg (sq_nonneg _) (sphereSusp_deriv_and_gradNormSq n hU hsub hF φ ω).2.1)))
          (by positivity) (8 * V * M₁ ^ 2) (fun ε hε0 hε1 => ?_)
        have hab : ε ≤ Real.pi - ε := by linarith
        -- 1. Pointwise in φ ∈ [ε, π - ε], apply IH (sphere_poincare_first n) to F_φ - f₀(φ):
        let mid : ℝ → ℝ := fun φ =>
          I.eval (fun ω =>
            ((R' (φ, ω)) ^ 2 + ((n + 1 : ℕ) : ℝ) * ((R (φ, ω)) ^ 2 / (Real.sin φ) ^ 2)) *
              (Real.sin φ) ^ (n + 1))
            (pcont_mul
              (pcont_add (pcont_sq (pcont_prod_slice_left hR'_c φ))
                (pcont_const_mul _ (pcont_div_const (pcont_sq (pcont_prod_slice_left hR_c φ)) _)))
              (pcont_const _))
        have hmid_contOn : ContinuousOn mid (Set.Icc ε (Real.pi - ε)) := by
          let clamp := clampIcc hab
          let G : ℝ × UnitSphere (n + 1) → ℝ := fun q =>
            ((R' ((clamp q.1).1, q.2)) ^ 2 +
              ((n + 1 : ℕ) : ℝ) * ((R ((clamp q.1).1, q.2)) ^ 2 / (Real.sin (clamp q.1).1) ^ 2)) *
              (Real.sin (clamp q.1).1) ^ (n + 1)
          have hsin_c : Continuous (fun q : ℝ × UnitSphere (n + 1) => (Real.sin (clamp q.1).1) ^ 2) :=
            ((Real.continuous_sin.comp (continuous_subtype_val.comp (continuous_clampIcc hab))).pow 2).comp
              continuous_fst
          have hsin_ne : ∀ q : ℝ × UnitSphere (n + 1), (Real.sin (clamp q.1).1) ^ 2 ≠ 0 :=
            fun q => pow_ne_zero 2 (ne_of_gt (Real.sin_pos_of_pos_of_lt_pi
              (lt_of_lt_of_le hε0 (clamp q.1).2.1) (by linarith [(clamp q.1).2.2])))
          have hGc : Continuous G :=
            pcont_mul
              (pcont_add
                (pcont_sq (hR'_c.comp (((continuous_subtype_val.comp (continuous_clampIcc hab)).comp
                  continuous_fst).prodMk continuous_snd)))
                (pcont_const_mul _
                  ((pcont_sq (hR_c.comp (((continuous_subtype_val.comp (continuous_clampIcc hab)).comp
                    continuous_fst).prodMk continuous_snd))).div hsin_c hsin_ne)))
              (((Real.continuous_sin.comp (continuous_subtype_val.comp (continuous_clampIcc hab))).pow
                (n + 1)).comp continuous_fst)
          have hIc : Continuous (fun φ : ℝ =>
              I.eval (fun ω => G (φ, ω)) (pcont_prod_slice_left hGc φ)) :=
            I.continuous_param (F := G) hGc
          refine hIc.continuousOn.congr (fun φ hφ => ?_)
          dsimp [mid, G, clamp]
          refine I.eval_congr _ _ (fun ω => ?_)
          rw [clampIcc_eq_of_mem hab hφ]
        have hmid_le_ΨR : cInt ε (Real.pi - ε) mid ≤ cInt ε (Real.pi - ε) ΨR := by
          refine cInt_mono hab hmid_contOn hΨR_c.continuousOn (fun φ hφ => ?_)
          have hs_pos : 0 < Real.sin φ :=
            Real.sin_pos_of_pos_of_lt_pi (lt_of_lt_of_le hε0 hφ.1) (by linarith [hφ.2])
          have hs2_pos : 0 < (Real.sin φ) ^ 2 := pow_pos hs_pos 2
          let Uφ : Set (Fin (n + 2) → ℝ) := (suspAffineMap n φ) ⁻¹' U
          obtain ⟨hUφ_open, hUφ_sub, hFφ, hgrad_φ⟩ := hasContPartialsOn_suspAffineMap n φ hU hsub hF
          let Rφ : (Fin (n + 2) → ℝ) → ℝ := fun z => F (suspAffineMap n φ z) - f₀ φ
          let dRφ : (Fin (n + 2) → ℝ) → Fin (n + 2) → ℝ :=
            fun z a => Real.sin φ * dF (suspAffineMap n φ z) a.succ
          have hRφ_p : HasContPartialsOn Uφ Rφ dRφ :=
            (hFφ.sub (HasContPartialsOn.const Uφ (f₀ φ))).congr_grad (fun _ _ _ => (sub_zero _).symm)
          have hRφ_mean : I.eval (fun ω => Rφ ω.1)
              ((hRφ_p.continuousOn_of_isOpen hUφ_open).comp_continuous
                (continuous_unitSphere_val (n + 1)) hUφ_sub) = 0 := by
            have h1 := (sphere_l2_mean_pythagoras n
              (fun ω => F (sphereSusp n φ ω).1) (continuous_sphereSusp_slice n hFs φ)).1
            exact (I.eval_congr _ _ (fun _ => rfl)).trans h1
          have hih := ih hUφ_open hUφ_sub hRφ_p hRφ_mean
          -- Divide hih by (sin φ)² > 0:
          have hih_ang :
              I.eval (fun ω => ((n + 1 : ℕ) : ℝ) * ((R (φ, ω)) ^ 2 / (Real.sin φ) ^ 2))
                (pcont_const_mul _ (pcont_div_const
                  (pcont_sq (pcont_prod_slice_left hR_c φ)) _)) ≤
              I.eval (fun ω => sphereSuspAngGradSq n dF φ ω)
                (pcont_prod_slice_left hAng_c φ) := by
            have hL :
                I.eval (fun ω => ((n + 1 : ℕ) : ℝ) * ((R (φ, ω)) ^ 2 / (Real.sin φ) ^ 2))
                  (pcont_const_mul _ (pcont_div_const
                    (pcont_sq (pcont_prod_slice_left hR_c φ)) _)) =
                (1 / (Real.sin φ) ^ 2) * (((n + 1 : ℕ) : ℝ) *
                  I.eval (fun ω => (Rφ ω.1) ^ 2)
                    (pcont_sq ((hRφ_p.continuousOn_of_isOpen hUφ_open).comp_continuous
                      (continuous_unitSphere_val (n + 1)) hUφ_sub))) := by
              have hrc : Continuous (fun ω : UnitSphere (n + 1) => (R (φ, ω)) ^ 2) :=
                pcont_sq (pcont_prod_slice_left hR_c φ)
              have hpt0 : ∀ ω : UnitSphere (n + 1),
                  ((n + 1 : ℕ) : ℝ) * ((R (φ, ω)) ^ 2 / (Real.sin φ) ^ 2) =
                    (((n + 1 : ℕ) : ℝ) / (Real.sin φ) ^ 2) * (R (φ, ω)) ^ 2 := fun _ => by ring
              rw [I.eval_congr _ (pcont_const_mul _ hrc) hpt0,
                I.map_const_mul _ _ hrc]
              have hdef : I.eval (fun ω => (R (φ, ω)) ^ 2) hrc =
                  I.eval (fun ω => (Rφ ω.1) ^ 2)
                    (pcont_sq ((hRφ_p.continuousOn_of_isOpen hUφ_open).comp_continuous
                      (continuous_unitSphere_val (n + 1)) hUφ_sub)) := rfl
              rw [hdef]; ring
            have hR_grad :
                I.eval (fun ω => unitSphereGradNormSq dRφ ω.1)
                  (continuous_unitSphereGradNormSq hUφ_sub hRφ_p) =
                (Real.sin φ) ^ 2 * I.eval (fun ω => sphereSuspAngGradSq n dF φ ω)
                  (pcont_prod_slice_left hAng_c φ) := by
              rw [I.eval_congr _ (pcont_const_mul _ (pcont_prod_slice_left hAng_c φ))
                  hgrad_φ,
                I.map_const_mul _ _ (pcont_prod_slice_left hAng_c φ)]
            rw [hR_grad] at hih
            rw [hL]
            have hm := mul_le_mul_of_nonneg_left hih (le_of_lt (one_div_pos.mpr hs2_pos))
            have hne : (Real.sin φ) ^ 2 ≠ 0 := ne_of_gt hs2_pos
            have hrhs_c : (1 / (Real.sin φ) ^ 2) * ((Real.sin φ) ^ 2 *
                I.eval (fun ω => sphereSuspAngGradSq n dF φ ω)
                  (pcont_prod_slice_left hAng_c φ)) =
                I.eval (fun ω => sphereSuspAngGradSq n dF φ ω)
                  (pcont_prod_slice_left hAng_c φ) := by
              field_simp [hne]
            linarith
          -- Multiply by (sin φ)^{n + 1} ≥ 0 and add (R')²:
          dsimp [mid, ΨR]
          have hR'2_c := pcont_sq (pcont_prod_slice_left hR'_c φ)
          have hR2_c := pcont_const_mul ((n + 1 : ℕ) : ℝ)
            (pcont_div_const (pcont_sq (pcont_prod_slice_left hR_c φ)) ((Real.sin φ) ^ 2))
          have hA_c := pcont_prod_slice_left hAng_c φ
          have hpull_sin :
              I.eval (fun ω => ((R' (φ, ω)) ^ 2 + ((n + 1 : ℕ) : ℝ) * ((R (φ, ω)) ^ 2 / (Real.sin φ) ^ 2)) *
                (Real.sin φ) ^ (n + 1)) (pcont_mul (pcont_add hR'2_c hR2_c) (pcont_const _)) =
              (Real.sin φ) ^ (n + 1) * (I.eval (fun ω => (R' (φ, ω)) ^ 2) hR'2_c +
                I.eval (fun ω => ((n + 1 : ℕ) : ℝ) * ((R (φ, ω)) ^ 2 / (Real.sin φ) ^ 2)) hR2_c) := by
            have hpt1 : ∀ ω,
                ((R' (φ, ω)) ^ 2 + ((n + 1 : ℕ) : ℝ) * ((R (φ, ω)) ^ 2 / (Real.sin φ) ^ 2)) *
                  (Real.sin φ) ^ (n + 1) =
                (Real.sin φ) ^ (n + 1) * ((R' (φ, ω)) ^ 2 +
                  ((n + 1 : ℕ) : ℝ) * ((R (φ, ω)) ^ 2 / (Real.sin φ) ^ 2)) := fun _ => mul_comm _ _
            rw [I.eval_congr _ (pcont_const_mul _ (pcont_add hR'2_c hR2_c)) hpt1,
              I.map_const_mul _ _ (pcont_add hR'2_c hR2_c),
              I.map_add _ _ hR'2_c hR2_c]
          change I.eval (fun ω => ((R' (φ, ω)) ^ 2 + ((n + 1 : ℕ) : ℝ) * ((R (φ, ω)) ^ 2 / (Real.sin φ) ^ 2)) *
              (Real.sin φ) ^ (n + 1)) (pcont_mul (pcont_add hR'2_c hR2_c) (pcont_const _)) ≤
            (Real.sin φ) ^ (n + 1) *
              I.eval (fun ω => (R' (φ, ω)) ^ 2 + sphereSuspAngGradSq n dF φ ω) (pcont_add hR'2_c hA_c)
          rw [hpull_sin, I.map_add _ _ hR'2_c hA_c]
          exact mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg (le_of_lt hs_pos) _)
        -- 2. Swap ∫_ε^{π-ε} and I.eval via I.cInt_comm and apply darboux_step_Icc (k = 1) per ω!
        let clamp := clampIcc hab
        let G : ℝ × UnitSphere (n + 1) → ℝ := fun q =>
          ((R' ((clamp q.1).1, q.2)) ^ 2 +
            ((n + 1 : ℕ) : ℝ) * ((R ((clamp q.1).1, q.2)) ^ 2 / (Real.sin (clamp q.1).1) ^ 2)) *
            (Real.sin (clamp q.1).1) ^ (n + 1)
        have hsin_c : Continuous (fun q : ℝ × UnitSphere (n + 1) => (Real.sin (clamp q.1).1) ^ 2) :=
          ((Real.continuous_sin.comp (continuous_subtype_val.comp (continuous_clampIcc hab))).pow 2).comp
            continuous_fst
        have hsin_ne : ∀ q : ℝ × UnitSphere (n + 1), (Real.sin (clamp q.1).1) ^ 2 ≠ 0 :=
          fun q => pow_ne_zero 2 (ne_of_gt (Real.sin_pos_of_pos_of_lt_pi
            (lt_of_lt_of_le hε0 (clamp q.1).2.1) (by linarith [(clamp q.1).2.2])))
        have hGc : Continuous G :=
          pcont_mul
            (pcont_add
              (pcont_sq (hR'_c.comp (((continuous_subtype_val.comp (continuous_clampIcc hab)).comp
                continuous_fst).prodMk continuous_snd)))
              (pcont_const_mul _
                ((pcont_sq (hR_c.comp (((continuous_subtype_val.comp (continuous_clampIcc hab)).comp
                  continuous_fst).prodMk continuous_snd))).div hsin_c hsin_ne)))
            (((Real.continuous_sin.comp (continuous_subtype_val.comp (continuous_clampIcc hab))).pow
              (n + 1)).comp continuous_fst)
        have hcomm_mid :
            cInt ε (Real.pi - ε) mid =
              I.eval (fun ω => cInt ε (Real.pi - ε) (fun φ => G (φ, ω)))
                (cInt_continuous_param hab (F := G) hGc) := by
          have hc := I.cInt_comm hab hGc
          refine (cInt_congr hab (fun φ hφ => ?_)).trans hc.symm
          dsimp [mid, G, clamp]; refine I.eval_congr _ _ (fun ω => ?_)
          rw [clampIcc_eq_of_mem hab hφ]
        let HR : ℝ × UnitSphere (n + 1) → ℝ := fun q =>
          (R q) ^ 2 * (Real.sin q.1) ^ (n + 1)
        have hHR_c : Continuous HR :=
          pcont_mul (pcont_sq hR_c) ((pcont_pow Real.continuous_sin (n + 1)).comp continuous_fst)
        have hcomm_ΦR :
            cInt ε (Real.pi - ε) ΦR =
              I.eval (fun ω => cInt ε (Real.pi - ε) (fun φ => HR (φ, ω)))
                (cInt_continuous_param hab (F := HR) hHR_c) := by
          have hc := I.cInt_comm hab hHR_c
          refine (cInt_congr hab (fun φ _ => ?_)).trans hc.symm
          dsimp [ΦR, HR]
          have hrc := pcont_sq (pcont_prod_slice_left hR_c φ)
          rw [← I.map_const_mul ((Real.sin φ) ^ (n + 1)) _ hrc]
          exact I.eval_congr (pcont_const_mul _ hrc) (pcont_prod_slice_left hHR_c φ)
            (fun _ => mul_comm _ _)
        -- Pointwise in ω, darboux_step_Icc (m₀ = n, k₀ = 0) gives (n + 2) ∫ HR - 8 M₁² sin ε ≤ ∫ G:
        have hpt_ω : ∀ ω : UnitSphere (n + 1),
            ((n + 2 : ℕ) : ℝ) * cInt ε (Real.pi - ε) (fun φ => HR (φ, ω)) -
              (8 * M₁ ^ 2) * Real.sin ε ≤
            cInt ε (Real.pi - ε) (fun φ => G (φ, ω)) := by
          intro ω
          have hd_ω := darboux_step_Icc hε0 hε1 n 0
            (pcont_prod_slice_right hR_c ω)
            (pcont_prod_slice_right hR'_c ω)
            (fun φ => hdR φ ω) (hR_0 ω) (hR_pi ω) hM₁_nn
            (fun φ hφ => hR'_bnd φ hφ ω)
          have hq'_nn : 0 ≤ cInt ε (Real.pi - ε)
              (fun φ =>
                (((R' (φ, ω) * Real.sin φ - ((0 + 1 : ℕ) : ℝ) * R (φ, ω) * Real.cos φ) /
                  (Real.sin φ) ^ (0 + 1 + 1))) ^ 2 *
                (Real.sin φ) ^ (n + 1 + 2 * (0 + 1))) := by
            have hs_ne : ∀ φ ∈ Set.Icc ε (Real.pi - ε), (Real.sin φ) ^ 2 ≠ 0 :=
              fun φ hφ => pow_ne_zero 2 (ne_of_gt (Real.sin_pos_of_pos_of_lt_pi
                (lt_of_lt_of_le hε0 hφ.1) (by linarith [hφ.2])))
            refine cInt_nonneg hab
              (contOn_pt_mul
                (contOn_pt_pow
                  ((contOn_pt_sub
                    (contOn_pt_mul (pcont_prod_slice_right hR'_c ω).continuousOn
                      Real.continuous_sin.continuousOn)
                    (contOn_pt_mul
                      (contOn_pt_const_mul _ (pcont_prod_slice_right hR_c ω).continuousOn)
                      Real.continuous_cos.continuousOn)).div
                    (contOn_pt_pow Real.continuous_sin.continuousOn 2) hs_ne) 2)
                (contOn_pt_pow Real.continuous_sin.continuousOn (n + 3)))
              (fun φ hφ => mul_nonneg (sq_nonneg _)
                (pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hφ.1]) (by linarith [hφ.2])) _))
          have hG_congr :
              cInt ε (Real.pi - ε)
                (fun φ =>
                  ((R' (φ, ω)) ^ 2 +
                    (((0 + 1) * (n + 1 + (0 + 1) - 1) : ℕ) : ℝ) *
                      ((R (φ, ω)) ^ 2 / (Real.sin φ) ^ 2)) *
                  (Real.sin φ) ^ (n + 1)) =
              cInt ε (Real.pi - ε) (fun φ => G (φ, ω)) := by
            refine cInt_congr hab (fun φ hφ => ?_)
            dsimp [G, clamp]; rw [clampIcc_eq_of_mem hab hφ, Nat.one_mul]
          have hcoef : (((0 + 1) * (n + 1 + (0 + 1)) : ℕ) : ℝ) = ((n + 2 : ℕ) : ℝ) := by
            have : (0 + 1) * (n + 1 + (0 + 1)) = n + 2 := by omega
            rw [this]
          have h8 : (8 * (((0 + 1 : ℕ) : ℝ)) * M₁ ^ 2) * Real.sin ε = (8 * M₁ ^ 2) * Real.sin ε := by
            push_cast; ring
          dsimp only at hd_ω
          rw [hG_congr, hcoef, h8] at hd_ω
          dsimp [HR]; linarith
        -- Integrate hpt_ω over ω ∈ UnitSphere (n + 1):
        have hc_lhs := pcont_sub
          (pcont_const_mul ((n + 2 : ℕ) : ℝ) (cInt_continuous_param hab (F := HR) hHR_c))
          (pcont_const ((8 * M₁ ^ 2) * Real.sin ε))
        have hint_ω := I.mono hc_lhs (cInt_continuous_param hab (F := G) hGc) hpt_ω
        rw [I.map_sub _ _
            (pcont_const_mul ((n + 2 : ℕ) : ℝ) (cInt_continuous_param hab (F := HR) hHR_c))
            (pcont_const _),
          I.map_const_mul ((n + 2 : ℕ) : ℝ) _ (cInt_continuous_param hab (F := HR) hHR_c),
          I.eval_const] at hint_ω
        rw [hcomm_ΦR]
        rw [hcomm_mid] at hmid_le_ΨR
        dsimp [V] at hint_ω ⊢
        linarith
      -- Assemble f₀ + R on [0, π]:
      have hpi : (0 : ℝ) ≤ Real.pi := le_of_lt Real.pi_pos
      have hf₀_sq_c := (pcont_mul (pcont_sq hf₀_c) (pcont_pow Real.continuous_sin (n + 1))).continuousOn
        (s := Set.Icc 0 Real.pi)
      have hf₀'_sq_c := (pcont_mul (pcont_sq hf₀'_c) (pcont_pow Real.continuous_sin (n + 1))).continuousOn
        (s := Set.Icc 0 Real.pi)
      have hLHS :
          (sphereRiemannianIntegral (n + 1)).eval (fun p => (F p.1) ^ 2) (pcont_sq hFs) =
            V * cInt 0 Real.pi (fun φ => (f₀ φ) ^ 2 * (Real.sin φ) ^ (n + 1)) +
              cInt 0 Real.pi ΦR := by
        change cInt 0 Real.pi ΦF = _
        rw [cInt_congr hpi (fun φ _ => hΦF_split φ),
          cInt_add hpi (contOn_pt_const_mul V hf₀_sq_c) hΦR_c.continuousOn,
          cInt_const_mul hpi V hf₀_sq_c]
      have hRHS :
          (sphereRiemannianIntegral (n + 1)).eval (fun p => unitSphereGradNormSq dF p.1)
            (continuous_unitSphereGradNormSq hsub hF) =
            V * cInt 0 Real.pi (fun φ => (f₀' φ) ^ 2 * (Real.sin φ) ^ (n + 1)) +
              cInt 0 Real.pi ΨR := by
        change cInt 0 Real.pi ΨG = _
        rw [cInt_congr hpi (fun φ _ => hΨG_split φ),
          cInt_add hpi (contOn_pt_const_mul V hf₀'_sq_c) hΨR_c.continuousOn,
          cInt_const_mul hpi V hf₀'_sq_c]
      have hVf₀ := mul_le_mul_of_nonneg_left hr1_f₀ (le_of_lt hV_pos)
      have hcast : ((n + 1 + 1 : ℕ) : ℝ) = ((n + 2 : ℕ) : ℝ) := rfl
      rw [hLHS, hRHS]
      rw [hcast] at hVf₀ ⊢
      linarith



/-! ## Section 6: Shared Linear-Harmonic Suspension Decomposition (`l = 0`, `l = 1`, `l ≥ 2`) -/

/-- `l ≥ 2` suspension remainder `R(φ, ω) = F(cos φ, sin φ • ω) - f_0(φ) - ∑_a f_{1,a}(φ) ω_a`. -/
noncomputable def suspLinearRem (n : ℕ) (F : (Fin (n + 3) → ℝ) → ℝ)
    (hFs : Continuous (fun p : UnitSphere (n + 2) => F p.1)) :
    ℝ × UnitSphere (n + 1) → ℝ :=
  fun q => F (sphereSusp n q.1 q.2).1 - suspMeanMode n F hFs q.1 -
    ∑ a : Fin (n + 2), suspCoordMode n F hFs a q.1 * q.2.1 a

/-- `φ`-derivative `R'(φ, ω) = ∂_φ F(cos φ, sin φ • ω) - f_0'(φ) - ∑_a f_{1,a}'(φ) ω_a`. -/
noncomputable def suspLinearRemDeriv (n : ℕ)
    {U : Set (Fin (n + 3) → ℝ)} (hsub : ∀ p : UnitSphere (n + 2), p.1 ∈ U)
    {F : (Fin (n + 3) → ℝ) → ℝ} {dF : (Fin (n + 3) → ℝ) → Fin (n + 3) → ℝ}
    (hF : HasContPartialsOn U F dF) :
    ℝ × UnitSphere (n + 1) → ℝ :=
  fun q => sphereSuspPhiDeriv n dF q.1 q.2 - suspMeanModeDeriv n hsub hF q.1 -
    ∑ a : Fin (n + 2), suspCoordModeDeriv n hsub hF a q.1 * q.2.1 a

lemma suspLinearRem_props (n : ℕ)
    {U : Set (Fin (n + 3) → ℝ)} (hU : IsOpen U) (hsub : ∀ p : UnitSphere (n + 2), p.1 ∈ U)
    {F : (Fin (n + 3) → ℝ) → ℝ} {dF : (Fin (n + 3) → ℝ) → Fin (n + 3) → ℝ}
    (hF : HasContPartialsOn U F dF) :
    let hFs : Continuous (fun p : UnitSphere (n + 2) => F p.1) :=
      (hF.continuousOn_of_isOpen hU).comp_continuous (continuous_unitSphere_val (n + 2)) hsub
    Continuous (suspLinearRem n F hFs) ∧
    Continuous (suspLinearRemDeriv n hsub hF) ∧
    (∀ (φ : ℝ) (ω : UnitSphere (n + 1)),
      HasDerivAt (fun t => suspLinearRem n F hFs (t, ω))
        (suspLinearRemDeriv n hsub hF (φ, ω)) φ) ∧
    (∀ ω : UnitSphere (n + 1), suspLinearRem n F hFs (0, ω) = 0) ∧
    (∀ ω : UnitSphere (n + 1), suspLinearRem n F hFs (Real.pi, ω) = 0) := by
  intro hFs
  obtain ⟨hf₀_c, hf₀'_c, hdf₀, hf₀_0, hf₀_pi⟩ := suspMeanMode_props n hU hsub hF
  have hf₁_all := fun a => suspCoordMode_props n hU hsub hF a
  have hR_c : Continuous (suspLinearRem n F hFs) :=
    pcont_sub
      (pcont_sub (hFs.comp (continuous_sphereSusp n)) (hf₀_c.comp continuous_fst))
      (continuous_finsetSum Finset.univ (fun a _ =>
        pcont_mul ((hf₁_all a).1.comp continuous_fst)
          ((continuous_unitSphere_coord (n + 1) a).comp continuous_snd)))
  have hR'_c : Continuous (suspLinearRemDeriv n hsub hF) :=
    pcont_sub
      (pcont_sub (continuous_sphereSuspPhiDeriv n hsub hF) (hf₀'_c.comp continuous_fst))
      (continuous_finsetSum Finset.univ (fun a _ =>
        pcont_mul ((hf₁_all a).2.1.comp continuous_fst)
          ((continuous_unitSphere_coord (n + 1) a).comp continuous_snd)))
  have hdR : ∀ (φ : ℝ) (ω : UnitSphere (n + 1)),
      HasDerivAt (fun t => suspLinearRem n F hFs (t, ω))
        (suspLinearRemDeriv n hsub hF (φ, ω)) φ := by
    intro φ ω
    have hsum : HasDerivAt
        (fun t => ∑ a : Fin (n + 2), suspCoordMode n F hFs a t * ω.1 a)
        (∑ a : Fin (n + 2), suspCoordModeDeriv n hsub hF a φ * ω.1 a) φ :=
      phd_finsetSum Finset.univ (fun a _ => ((hf₁_all a).2.2.1 φ).mul_const (ω.1 a))
    exact (((sphereSusp_deriv_and_gradNormSq n hU hsub hF φ ω).1).sub (hdf₀ φ)).sub hsum
  have hR_0 : ∀ ω : UnitSphere (n + 1), suspLinearRem n F hFs (0, ω) = 0 := by
    intro ω; unfold suspLinearRem
    rw [hf₀_0]
    have h1 : F (sphereSusp n 0 ω).1 = F (Fin.cons 1 (fun _ => 0)) := by
      congr 1; funext k; refine Fin.cases ?_ (fun _ => ?_) k <;> simp [sphereSusp]
    have h2 : (∑ a : Fin (n + 2), suspCoordMode n F hFs a 0 * ω.1 a) = 0 :=
      Finset.sum_eq_zero (fun a _ => by rw [(hf₁_all a).2.2.2.1, zero_mul])
    rw [h1, h2]; ring
  have hR_pi : ∀ ω : UnitSphere (n + 1), suspLinearRem n F hFs (Real.pi, ω) = 0 := by
    intro ω; unfold suspLinearRem
    rw [hf₀_pi]
    have h1 : F (sphereSusp n Real.pi ω).1 = F (Fin.cons (-1) (fun _ => 0)) := by
      congr 1; funext k; refine Fin.cases ?_ (fun _ => ?_) k <;> simp [sphereSusp]
    have h2 : (∑ a : Fin (n + 2), suspCoordMode n F hFs a Real.pi * ω.1 a) = 0 :=
      Finset.sum_eq_zero (fun a _ => by rw [(hf₁_all a).2.2.2.2, zero_mul])
    rw [h1, h2]; ring
  exact ⟨hR_c, hR'_c, hdR, hR_0, hR_pi⟩

lemma suspMeanMode_orth_cos_of_coord_zero (n : ℕ)
    {U : Set (Fin (n + 3) → ℝ)} (hU : IsOpen U) (hsub : ∀ p : UnitSphere (n + 2), p.1 ∈ U)
    {F : (Fin (n + 3) → ℝ) → ℝ} {dF : (Fin (n + 3) → ℝ) → Fin (n + 3) → ℝ}
    (hF : HasContPartialsOn U F dF)
    (horth0 :
      let hFs : Continuous (fun p : UnitSphere (n + 2) => F p.1) := (hF.continuousOn_of_isOpen hU).comp_continuous (continuous_unitSphere_val (n + 2)) hsub
      (sphereRiemannianIntegral (n + 1)).eval (fun p => p.1 0 * F p.1)
        (pcont_mul (continuous_unitSphere_coord (n + 2) 0) hFs) = 0) :
    let hFs : Continuous (fun p : UnitSphere (n + 2) => F p.1) := (hF.continuousOn_of_isOpen hU).comp_continuous (continuous_unitSphere_val (n + 2)) hsub
    cInt 0 Real.pi
      (fun φ => suspMeanMode n F hFs φ * Real.cos φ * (Real.sin φ) ^ (n + 1)) = 0 := by
  intro hFs
  let I := sphereRiemannianIntegral n
  let V := I.eval (fun _ => (1 : ℝ)) (pcont_const 1)
  have hV_pos : 0 < V := sphereRiemannianIntegral_vol_pos n
  have hV_ne : V ≠ 0 := ne_of_gt hV_pos
  have hf₀_c := (suspMeanMode_props n hU hsub hF).1
  have hpi : (0 : ℝ) ≤ Real.pi := le_of_lt Real.pi_pos
  have h1 : (sphereRiemannianIntegral (n + 1)).eval (fun p => p.1 0 * F p.1)
      (pcont_mul (continuous_unitSphere_coord (n + 2) 0) hFs) =
      V * cInt 0 Real.pi
        (fun φ => suspMeanMode n F hFs φ * Real.cos φ * (Real.sin φ) ^ (n + 1)) := by
    change cInt 0 Real.pi (fun φ => (Real.sin φ) ^ (n + 1) *
      I.eval (fun ω => (sphereSusp n φ ω).1 0 * F (sphereSusp n φ ω).1)
        (continuous_sphereSusp_slice n (pcont_mul (continuous_unitSphere_coord (n + 2) 0) hFs) φ)) = _
    rw [← cInt_const_mul hpi V
      ((pcont_mul (pcont_mul hf₀_c Real.continuous_cos)
        (pcont_pow Real.continuous_sin (n + 1))).continuousOn)]
    refine cInt_congr hpi (fun φ _ => ?_)
    have hslice := continuous_sphereSusp_slice n hFs φ
    have hcongr_ω :
        I.eval (fun ω => (sphereSusp n φ ω).1 0 * F (sphereSusp n φ ω).1)
          (continuous_sphereSusp_slice n (pcont_mul (continuous_unitSphere_coord (n + 2) 0) hFs) φ) =
        Real.cos φ * I.eval (fun ω => F (sphereSusp n φ ω).1) hslice := by
      rw [← I.map_const_mul (Real.cos φ) _ hslice]
      exact I.eval_congr _ (pcont_const_mul (Real.cos φ) hslice) (fun _ => rfl)
    rw [hcongr_ω]
    change (Real.sin φ) ^ (n + 1) * (Real.cos φ * I.eval (fun ω => F (sphereSusp n φ ω).1) hslice) =
      V * (((1 / V) * I.eval (fun ω => F (sphereSusp n φ ω).1) hslice) * Real.cos φ *
        (Real.sin φ) ^ (n + 1))
    field_simp [hV_ne]
  dsimp only at horth0
  rw [horth0] at h1
  exact (mul_eq_zero.mp h1.symm).resolve_left hV_ne

lemma suspCoordMode_orth_sin_of_coord_succ (n : ℕ)
    {U : Set (Fin (n + 3) → ℝ)} (hU : IsOpen U) (hsub : ∀ p : UnitSphere (n + 2), p.1 ∈ U)
    {F : (Fin (n + 3) → ℝ) → ℝ} {dF : (Fin (n + 3) → ℝ) → Fin (n + 3) → ℝ}
    (hF : HasContPartialsOn U F dF) (a : Fin (n + 2))
    (hortha :
      let hFs : Continuous (fun p : UnitSphere (n + 2) => F p.1) := (hF.continuousOn_of_isOpen hU).comp_continuous (continuous_unitSphere_val (n + 2)) hsub
      (sphereRiemannianIntegral (n + 1)).eval (fun p => p.1 a.succ * F p.1)
        (pcont_mul (continuous_unitSphere_coord (n + 2) a.succ) hFs) = 0) :
    let hFs : Continuous (fun p : UnitSphere (n + 2) => F p.1) := (hF.continuousOn_of_isOpen hU).comp_continuous (continuous_unitSphere_val (n + 2)) hsub
    cInt 0 Real.pi
      (fun φ => suspCoordMode n F hFs a φ * (Real.sin φ) ^ (n + 2)) = 0 := by
  intro hFs
  let I := sphereRiemannianIntegral n
  let V := I.eval (fun _ => (1 : ℝ)) (pcont_const 1)
  have hV_pos : 0 < V := sphereRiemannianIntegral_vol_pos n
  have hV_ne : V ≠ 0 := ne_of_gt hV_pos
  have hn2_pos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
  have hn2_ne : ((n + 2 : ℕ) : ℝ) ≠ 0 := ne_of_gt hn2_pos
  have hf₁_c := (suspCoordMode_props n hU hsub hF a).1
  have hpi : (0 : ℝ) ≤ Real.pi := le_of_lt Real.pi_pos
  have h1 : (sphereRiemannianIntegral (n + 1)).eval (fun p => p.1 a.succ * F p.1)
      (pcont_mul (continuous_unitSphere_coord (n + 2) a.succ) hFs) =
      (V / ((n + 2 : ℕ) : ℝ)) * cInt 0 Real.pi
        (fun φ => suspCoordMode n F hFs a φ * (Real.sin φ) ^ (n + 2)) := by
    change cInt 0 Real.pi (fun φ => (Real.sin φ) ^ (n + 1) *
      I.eval (fun ω => (sphereSusp n φ ω).1 a.succ * F (sphereSusp n φ ω).1)
        (continuous_sphereSusp_slice n
          (pcont_mul (continuous_unitSphere_coord (n + 2) a.succ) hFs) φ)) = _
    rw [← cInt_const_mul hpi (V / ((n + 2 : ℕ) : ℝ))
      ((pcont_mul hf₁_c (pcont_pow Real.continuous_sin (n + 2))).continuousOn)]
    refine cInt_congr hpi (fun φ _ => ?_)
    have hca := pcont_mul (continuous_unitSphere_coord (n + 1) a) (continuous_sphereSusp_slice n hFs φ)
    have hcongr_ω :
        I.eval (fun ω => (sphereSusp n φ ω).1 a.succ * F (sphereSusp n φ ω).1)
          (continuous_sphereSusp_slice n
            (pcont_mul (continuous_unitSphere_coord (n + 2) a.succ) hFs) φ) =
        Real.sin φ * I.eval (fun ω => ω.1 a * F (sphereSusp n φ ω).1) hca := by
      rw [← I.map_const_mul (Real.sin φ) _ hca]
      exact I.eval_congr _ (pcont_const_mul (Real.sin φ) hca) (fun ω => by
        change (Real.sin φ * ω.1 a) * F (sphereSusp n φ ω).1 = _
        ring)
    rw [hcongr_ω, pow_succ (Real.sin φ) (n + 1)]
    change (Real.sin φ) ^ (n + 1) * (Real.sin φ * I.eval (fun ω => ω.1 a * F (sphereSusp n φ ω).1) hca) =
      (V / ((n + 2 : ℕ) : ℝ)) *
        (((((n + 2 : ℕ) : ℝ) / V) * I.eval (fun ω => ω.1 a * F (sphereSusp n φ ω).1) hca) *
          ((Real.sin φ) ^ (n + 1) * Real.sin φ))
    field_simp [hV_ne, hn2_ne]
  dsimp only at hortha
  rw [hortha] at h1
  exact (mul_eq_zero.mp h1.symm).resolve_left (ne_of_gt (div_pos hV_pos hn2_pos))

lemma continuous_sphereSuspAngGradSq (n : ℕ)
    {U : Set (Fin (n + 3) → ℝ)} (hU : IsOpen U) (hsub : ∀ p : UnitSphere (n + 2), p.1 ∈ U)
    {F : (Fin (n + 3) → ℝ) → ℝ} {dF : (Fin (n + 3) → ℝ) → Fin (n + 3) → ℝ}
    (hF : HasContPartialsOn U F dF) :
    Continuous (fun q : ℝ × UnitSphere (n + 1) => sphereSuspAngGradSq n dF q.1 q.2) := by
  refine (pcont_sub
    ((continuous_unitSphereGradNormSq hsub hF).comp (continuous_sphereSusp n))
    (pcont_sq (continuous_sphereSuspPhiDeriv n hsub hF))).congr (fun q => ?_)
  change unitSphereGradNormSq dF (sphereSusp n q.1 q.2).1 -
    (sphereSuspPhiDeriv n dF q.1 q.2) ^ 2 = sphereSuspAngGradSq n dF q.1 q.2
  have h := (sphereSusp_deriv_and_gradNormSq n hU hsub hF q.1 q.2).2.2
  linarith

noncomputable def suspPhi1R (n : ℕ)
    {U : Set (Fin (n + 3) → ℝ)} (hU : IsOpen U) (hsub : ∀ p : UnitSphere (n + 2), p.1 ∈ U)
    {F : (Fin (n + 3) → ℝ) → ℝ} {dF : (Fin (n + 3) → ℝ) → Fin (n + 3) → ℝ}
    (hF : HasContPartialsOn U F dF) (φ : ℝ) : ℝ :=
  let I := sphereRiemannianIntegral n
  let V := I.eval (fun _ => (1 : ℝ)) (pcont_const 1)
  let hFs : Continuous (fun p : UnitSphere (n + 2) => F p.1) :=
    (hF.continuousOn_of_isOpen hU).comp_continuous (continuous_unitSphere_val (n + 2)) hsub
  (V / ((n + 2 : ℕ) : ℝ)) * (∑ a : Fin (n + 2), (suspCoordMode n F hFs a φ) ^ 2) *
      (Real.sin φ) ^ (n + 1) +
    (Real.sin φ) ^ (n + 1) *
      I.eval (fun ω => (suspLinearRem n F hFs (φ, ω)) ^ 2)
        (pcont_sq (pcont_prod_slice_left (suspLinearRem_props n hU hsub hF).1 φ))

noncomputable def suspPsi1R (n : ℕ)
    {U : Set (Fin (n + 3) → ℝ)} (hU : IsOpen U) (hsub : ∀ p : UnitSphere (n + 2), p.1 ∈ U)
    {F : (Fin (n + 3) → ℝ) → ℝ} {dF : (Fin (n + 3) → ℝ) → Fin (n + 3) → ℝ}
    (hF : HasContPartialsOn U F dF) (φ : ℝ) : ℝ :=
  let I := sphereRiemannianIntegral n
  let V := I.eval (fun _ => (1 : ℝ)) (pcont_const 1)
  (Real.sin φ) ^ (n + 1) *
    ((V / ((n + 2 : ℕ) : ℝ)) * (∑ a : Fin (n + 2), (suspCoordModeDeriv n hsub hF a φ) ^ 2) +
      I.eval (fun ω => (suspLinearRemDeriv n hsub hF (φ, ω)) ^ 2)
        (pcont_sq (pcont_prod_slice_left (suspLinearRem_props n hU hsub hF).2.1 φ)) +
      I.eval (fun ω => sphereSuspAngGradSq n dF φ ω)
        (pcont_prod_slice_left (continuous_sphereSuspAngGradSq n hU hsub hF) φ))

noncomputable def suspSliceRem (n : ℕ) (F : (Fin (n + 3) → ℝ) → ℝ)
    (hFs : Continuous (fun p : UnitSphere (n + 2) => F p.1)) (φ : ℝ)
    (z : Fin (n + 2) → ℝ) : ℝ :=
  F (suspAffineMap n φ z) - suspMeanMode n F hFs φ -
    ∑ a : Fin (n + 2), suspCoordMode n F hFs a φ * z a

noncomputable def suspSliceRemGrad (n : ℕ) (F : (Fin (n + 3) → ℝ) → ℝ)
    (dF : (Fin (n + 3) → ℝ) → Fin (n + 3) → ℝ)
    (hFs : Continuous (fun p : UnitSphere (n + 2) => F p.1)) (φ : ℝ)
    (z : Fin (n + 2) → ℝ) (a : Fin (n + 2)) : ℝ :=
  Real.sin φ * dF (suspAffineMap n φ z) a.succ - suspCoordMode n F hFs a φ

/-- Combined `[0, π]` `L²` and gradient splitting into `f₀` + `(l = 1` + `l ≥ 2)` plus `[ε, π - ε]`
slicewise `HasContPartialsOn` and angular Stokes splitting. -/
lemma susp_linear_l2_and_grad_split (n : ℕ)
    {U : Set (Fin (n + 3) → ℝ)} (hU : IsOpen U) (hsub : ∀ p : UnitSphere (n + 2), p.1 ∈ U)
    {F : (Fin (n + 3) → ℝ) → ℝ} {dF : (Fin (n + 3) → ℝ) → Fin (n + 3) → ℝ}
    (hF : HasContPartialsOn U F dF)
    (hFs : Continuous (fun p : UnitSphere (n + 2) => F p.1) :=
      (hF.continuousOn_of_isOpen hU).comp_continuous (continuous_unitSphere_val (n + 2)) hsub) :
    Continuous (suspPhi1R n hU hsub hF) ∧
    Continuous (suspPsi1R n hU hsub hF) ∧
    (∀ φ ∈ Set.Icc (0 : ℝ) Real.pi, 0 ≤ suspPhi1R n hU hsub hF φ) ∧
    (∀ φ ∈ Set.Icc (0 : ℝ) Real.pi, 0 ≤ suspPsi1R n hU hsub hF φ) ∧
    ((sphereRiemannianIntegral (n + 1)).eval (fun p => (F p.1) ^ 2) (pcont_sq hFs) =
      (sphereRiemannianIntegral n).eval (fun _ => (1 : ℝ)) (pcont_const 1) *
        cInt 0 Real.pi (fun φ => (suspMeanMode n F hFs φ) ^ 2 * (Real.sin φ) ^ (n + 1)) +
      cInt 0 Real.pi (suspPhi1R n hU hsub hF)) ∧
    ((sphereRiemannianIntegral (n + 1)).eval (fun p => unitSphereGradNormSq dF p.1)
        (continuous_unitSphereGradNormSq hsub hF) =
      (sphereRiemannianIntegral n).eval (fun _ => (1 : ℝ)) (pcont_const 1) *
        cInt 0 Real.pi (fun φ => (suspMeanModeDeriv n hsub hF φ) ^ 2 * (Real.sin φ) ^ (n + 1)) +
      cInt 0 Real.pi (suspPsi1R n hU hsub hF)) ∧
    (∀ (φ : ℝ), 0 < Real.sin φ →
      ∃ (hUφ_open : IsOpen ((suspAffineMap n φ) ⁻¹' U))
        (hUφ_sub : ∀ ω : UnitSphere (n + 1), ω.1 ∈ (suspAffineMap n φ) ⁻¹' U)
        (hRφ_p : HasContPartialsOn ((suspAffineMap n φ) ⁻¹' U)
          (suspSliceRem n F hFs φ) (suspSliceRemGrad n F dF hFs φ)),
        (sphereRiemannianIntegral n).eval (fun ω => suspSliceRem n F hFs φ ω.1)
          ((hRφ_p.continuousOn_of_isOpen hUφ_open).comp_continuous
            (continuous_unitSphere_val (n + 1)) hUφ_sub) = 0 ∧
        (∀ a : Fin (n + 2),
          (sphereRiemannianIntegral n).eval (fun ω => ω.1 a * suspSliceRem n F hFs φ ω.1)
            (pcont_mul (continuous_unitSphere_coord (n + 1) a)
              ((hRφ_p.continuousOn_of_isOpen hUφ_open).comp_continuous
                (continuous_unitSphere_val (n + 1)) hUφ_sub)) = 0) ∧
        suspPsi1R n hU hsub hF φ =
          ((sphereRiemannianIntegral n).eval (fun _ => (1 : ℝ)) (pcont_const 1) / ((n + 2 : ℕ) : ℝ)) *
            (∑ a : Fin (n + 2),
              ((suspCoordModeDeriv n hsub hF a φ) ^ 2 +
                ((n + 1 : ℕ) : ℝ) * ((suspCoordMode n F hFs a φ) ^ 2 / (Real.sin φ) ^ 2)) *
                (Real.sin φ) ^ (n + 1)) +
          (Real.sin φ) ^ (n + 1) *
            ((sphereRiemannianIntegral n).eval
                (fun ω => (suspLinearRemDeriv n hsub hF (φ, ω)) ^ 2)
                (pcont_sq (pcont_prod_slice_left (suspLinearRem_props n hU hsub hF).2.1 φ)) +
              (1 / (Real.sin φ) ^ 2) *
                (sphereRiemannianIntegral n).eval
                  (fun ω => unitSphereGradNormSq (suspSliceRemGrad n F dF hFs φ) ω.1)
                  (continuous_unitSphereGradNormSq hUφ_sub hRφ_p))) := by
  let I := sphereRiemannianIntegral n
  let V := I.eval (fun _ => (1 : ℝ)) (pcont_const 1)
  let f₀ := suspMeanMode n F hFs
  let f₀' := suspMeanModeDeriv n hsub hF
  let f₁ := suspCoordMode n F hFs
  let f₁' := suspCoordModeDeriv n hsub hF
  let R' := suspLinearRemDeriv n hsub hF
  let Φ₁R := suspPhi1R n hU hsub hF
  let Ψ₁R := suspPsi1R n hU hsub hF
  let R := suspLinearRem n F hFs
  have hR_c : Continuous R := (suspLinearRem_props n hU hsub hF).1
  have hR'_c : Continuous R' := (suspLinearRem_props n hU hsub hF).2.1
  have hAng_c : Continuous (fun q : ℝ × UnitSphere (n + 1) => sphereSuspAngGradSq n dF q.1 q.2) :=
    continuous_sphereSuspAngGradSq n hU hsub hF
  have hV_pos : 0 < V := sphereRiemannianIntegral_vol_pos n
  obtain ⟨hf₀_c, hf₀'_c, _, _, _⟩ := suspMeanMode_props n hU hsub hF
  have hf₁_all := fun a => suspCoordMode_props n hU hsub hF a
  have hΦ₁R_c : Continuous Φ₁R :=
    pcont_add
      (pcont_mul
        (pcont_const_mul _ (continuous_finsetSum Finset.univ (fun a _ => pcont_sq (hf₁_all a).1)))
        (pcont_pow Real.continuous_sin (n + 1)))
      (pcont_mul (pcont_pow Real.continuous_sin (n + 1))
        (I.continuous_param (F := fun q => (R q) ^ 2) (pcont_sq hR_c)))
  have hΨ₁R_c : Continuous Ψ₁R :=
    pcont_mul (pcont_pow Real.continuous_sin (n + 1))
      (pcont_add
        (pcont_add
          (pcont_const_mul _ (continuous_finsetSum Finset.univ (fun a _ => pcont_sq (hf₁_all a).2.1)))
          (I.continuous_param (F := fun q => (R' q) ^ 2) (pcont_sq hR'_c)))
        (I.continuous_param (F := fun q => sphereSuspAngGradSq n dF q.1 q.2) hAng_c))
  have hΦ₁R_nn : ∀ φ ∈ Set.Icc (0 : ℝ) Real.pi, 0 ≤ Φ₁R φ := fun φ hφ => by
    have hs := pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hφ.1 hφ.2) (n + 1)
    refine add_nonneg (mul_nonneg (mul_nonneg (by positivity)
      (Finset.sum_nonneg (fun _ _ => sq_nonneg _))) hs)
      (mul_nonneg hs (I.nonneg_of_pointwise _ _ (fun _ => sq_nonneg _)))
  have hΨ₁R_nn : ∀ φ ∈ Set.Icc (0 : ℝ) Real.pi, 0 ≤ Ψ₁R φ := fun φ hφ => by
    have hs := pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hφ.1 hφ.2) (n + 1)
    refine mul_nonneg hs (add_nonneg (add_nonneg
      (mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
      (I.nonneg_of_pointwise _ _ (fun _ => sq_nonneg _)))
      (I.nonneg_of_pointwise _ _ (fun ω => (sphereSusp_deriv_and_gradNormSq n hU hsub hF φ ω).2.1)))
  have hpi : (0 : ℝ) ≤ Real.pi := le_of_lt Real.pi_pos
  have hL2 :
      (sphereRiemannianIntegral (n + 1)).eval (fun p => (F p.1) ^ 2) (pcont_sq hFs) =
        V * cInt 0 Real.pi (fun φ => (f₀ φ) ^ 2 * (Real.sin φ) ^ (n + 1)) + cInt 0 Real.pi Φ₁R := by
    have hpt : ∀ φ : ℝ,
        (Real.sin φ) ^ (n + 1) *
          I.eval (fun ω => (F (sphereSusp n φ ω).1) ^ 2)
            (continuous_sphereSusp_slice n (pcont_sq hFs) φ) =
        V * ((f₀ φ) ^ 2 * (Real.sin φ) ^ (n + 1)) + Φ₁R φ := by
      intro φ
      have hpyth := (sphere_l2_linear_pythagoras n
        (fun ω => F (sphereSusp n φ ω).1) (continuous_sphereSusp_slice n hFs φ)).2.2
      have heq1 : I.eval (fun ω => (F (sphereSusp n φ ω).1) ^ 2)
          (continuous_sphereSusp_slice n (pcont_sq hFs) φ) =
        V * (f₀ φ) ^ 2 + (V / ((n + 2 : ℕ) : ℝ)) * (∑ a : Fin (n + 2), (f₁ a φ) ^ 2) +
          I.eval (fun ω => (R (φ, ω)) ^ 2) (pcont_sq (pcont_prod_slice_left hR_c φ)) := hpyth
      rw [heq1]; dsimp [Φ₁R, suspPhi1R]; ring
    have hc0 := (pcont_mul (pcont_sq hf₀_c) (pcont_pow Real.continuous_sin (n + 1))).continuousOn
      (s := Set.Icc 0 Real.pi)
    change cInt 0 Real.pi (fun φ => (Real.sin φ) ^ (n + 1) *
      I.eval (fun ω => (F (sphereSusp n φ ω).1) ^ 2)
        (continuous_sphereSusp_slice n (pcont_sq hFs) φ)) = _
    rw [cInt_congr hpi (fun φ _ => hpt φ),
      cInt_add hpi (contOn_pt_const_mul V hc0) hΦ₁R_c.continuousOn,
      cInt_const_mul hpi V hc0]
  have hGrad :
      (sphereRiemannianIntegral (n + 1)).eval (fun p => unitSphereGradNormSq dF p.1)
        (continuous_unitSphereGradNormSq hsub hF) =
      V * cInt 0 Real.pi (fun φ => (f₀' φ) ^ 2 * (Real.sin φ) ^ (n + 1)) + cInt 0 Real.pi Ψ₁R := by
    have hpt : ∀ φ : ℝ,
        (Real.sin φ) ^ (n + 1) *
          I.eval (fun ω => unitSphereGradNormSq dF (sphereSusp n φ ω).1)
            (continuous_sphereSusp_slice n (continuous_unitSphereGradNormSq hsub hF) φ) =
        V * ((f₀' φ) ^ 2 * (Real.sin φ) ^ (n + 1)) + Ψ₁R φ := by
      intro φ
      have hcd := pcont_prod_slice_left (continuous_sphereSuspPhiDeriv n hsub hF) φ
      have hca := pcont_prod_slice_left hAng_c φ
      have hgrad_pt : ∀ ω : UnitSphere (n + 1),
          unitSphereGradNormSq dF (sphereSusp n φ ω).1 =
            (sphereSuspPhiDeriv n dF φ ω) ^ 2 + sphereSuspAngGradSq n dF φ ω :=
        fun ω => (sphereSusp_deriv_and_gradNormSq n hU hsub hF φ ω).2.2
      have hpyth := (sphere_l2_linear_pythagoras n (fun ω => sphereSuspPhiDeriv n dF φ ω) hcd).2.2
      have heq_p : I.eval (fun ω => (sphereSuspPhiDeriv n dF φ ω) ^ 2) (pcont_sq hcd) =
          V * (f₀' φ) ^ 2 + (V / ((n + 2 : ℕ) : ℝ)) * (∑ a : Fin (n + 2), (f₁' a φ) ^ 2) +
            I.eval (fun ω => (R' (φ, ω)) ^ 2) (pcont_sq (pcont_prod_slice_left hR'_c φ)) := hpyth
      rw [I.eval_congr _ (pcont_add (pcont_sq hcd) hca) hgrad_pt,
        I.map_add _ _ (pcont_sq hcd) hca, heq_p]
      dsimp [Ψ₁R, suspPsi1R]; ring
    have hc0 := (pcont_mul (pcont_sq hf₀'_c) (pcont_pow Real.continuous_sin (n + 1))).continuousOn
      (s := Set.Icc 0 Real.pi)
    change cInt 0 Real.pi (fun φ => (Real.sin φ) ^ (n + 1) *
      I.eval (fun ω => unitSphereGradNormSq dF (sphereSusp n φ ω).1)
        (continuous_sphereSusp_slice n (continuous_unitSphereGradNormSq hsub hF) φ)) = _
    rw [cInt_congr hpi (fun φ _ => hpt φ),
      cInt_add hpi (contOn_pt_const_mul V hc0) hΨ₁R_c.continuousOn,
      cInt_const_mul hpi V hc0]
  refine ⟨hΦ₁R_c, hΨ₁R_c, hΦ₁R_nn, hΨ₁R_nn, hL2, hGrad, fun φ hs_pos => ?_⟩
  let Uφ : Set (Fin (n + 2) → ℝ) := (suspAffineMap n φ) ⁻¹' U
  let Rφ := suspSliceRem n F hFs φ
  let dRφ := suspSliceRemGrad n F dF hFs φ
  obtain ⟨hUφ_open, hUφ_sub, hFφ, hgrad_φ⟩ := hasContPartialsOn_suspAffineMap n φ hU hsub hF
  have hAff := HasContPartialsOn.affineFn Uφ (f₀ φ) (fun a => f₁ a φ)
  have hRφ_p : HasContPartialsOn Uφ Rφ dRφ := by
    have hfn : (fun z : Fin (n + 2) → ℝ => F (suspAffineMap n φ z) - (f₀ φ + ∑ a, f₁ a φ * z a)) = Rφ := by
      funext z; dsimp [Rφ, suspSliceRem, f₀, f₁]; ring
    have hp := hFφ.sub hAff
    rw [hfn] at hp
    exact hp
  have hpyth_φ := sphere_l2_linear_pythagoras n
    (fun ω => F (sphereSusp n φ ω).1) (continuous_sphereSusp_slice n hFs φ)
  have hRφ_mean : I.eval (fun ω => Rφ ω.1)
      ((hRφ_p.continuousOn_of_isOpen hUφ_open).comp_continuous
        (continuous_unitSphere_val (n + 1)) hUφ_sub) = 0 := hpyth_φ.1
  have hRφ_orth : ∀ a : Fin (n + 2),
      I.eval (fun ω => ω.1 a * Rφ ω.1)
        (pcont_mul (continuous_unitSphere_coord (n + 1) a)
          ((hRφ_p.continuousOn_of_isOpen hUφ_open).comp_continuous
            (continuous_unitSphere_val (n + 1)) hUφ_sub)) = 0 := hpyth_φ.2.1
  refine ⟨hUφ_open, hUφ_sub, hRφ_p, hRφ_mean, hRφ_orth, ?_⟩
  -- Apply sphere_int_grad_linear_split to G_φ(z) = F(suspAffineMap n φ z):
  have hstokes_lin := sphere_int_grad_linear_split n hUφ_open hUφ_sub hFφ hRφ_p
    (fun a => f₁ a φ) (fun _ a => by dsimp [dRφ, suspSliceRemGrad, f₁]; ring) hRφ_orth
  dsimp only at hstokes_lin
  have hG_grad :
      I.eval (fun ω => unitSphereGradNormSq
        (fun z a => Real.sin φ * dF (suspAffineMap n φ z) a.succ) ω.1)
        (continuous_unitSphereGradNormSq hUφ_sub hFφ) =
      (Real.sin φ) ^ 2 * I.eval (fun ω => sphereSuspAngGradSq n dF φ ω)
        (pcont_prod_slice_left hAng_c φ) := by
    rw [I.eval_congr _ (pcont_const_mul _ (pcont_prod_slice_left hAng_c φ)) hgrad_φ,
      I.map_const_mul _ _ (pcont_prod_slice_left hAng_c φ)]
  rw [hG_grad] at hstokes_lin
  have hs2_ne : (Real.sin φ) ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hs_pos)
  have hAng_eval :
      I.eval (fun ω => sphereSuspAngGradSq n dF φ ω) (pcont_prod_slice_left hAng_c φ) =
        ((n + 1 : ℕ) : ℝ) * (V / ((n + 2 : ℕ) : ℝ)) * (∑ a : Fin (n + 2), (f₁ a φ) ^ 2) /
          (Real.sin φ) ^ 2 +
        (1 / (Real.sin φ) ^ 2) *
          I.eval (fun ω => unitSphereGradNormSq dRφ ω.1)
            (continuous_unitSphereGradNormSq hUφ_sub hRφ_p) := by
    refine mul_left_cancel₀ hs2_ne ?_
    calc (Real.sin φ) ^ 2 *
          I.eval (fun ω => sphereSuspAngGradSq n dF φ ω) (pcont_prod_slice_left hAng_c φ)
        = ((n + 1 : ℕ) : ℝ) * (V / ((n + 2 : ℕ) : ℝ)) * (∑ a : Fin (n + 2), (f₁ a φ) ^ 2) +
            I.eval (fun ω => unitSphereGradNormSq dRφ ω.1)
              (continuous_unitSphereGradNormSq hUφ_sub hRφ_p) := hstokes_lin
      _ = (Real.sin φ) ^ 2 *
            (((n + 1 : ℕ) : ℝ) * (V / ((n + 2 : ℕ) : ℝ)) * (∑ a : Fin (n + 2), (f₁ a φ) ^ 2) /
              (Real.sin φ) ^ 2 +
            (1 / (Real.sin φ) ^ 2) *
              I.eval (fun ω => unitSphereGradNormSq dRφ ω.1)
                (continuous_unitSphereGradNormSq hUφ_sub hRφ_p)) := by
            field_simp [hs2_ne]
  dsimp [Ψ₁R, suspPsi1R]
  rw [hAng_eval]
  have hsum_lin :
      (Real.sin φ) ^ (n + 1) *
        ((V / ((n + 2 : ℕ) : ℝ)) * (∑ a : Fin (n + 2), (f₁' a φ) ^ 2) +
          ((n + 1 : ℕ) : ℝ) * (V / ((n + 2 : ℕ) : ℝ)) * (∑ a : Fin (n + 2), (f₁ a φ) ^ 2) /
            (Real.sin φ) ^ 2) =
      (V / ((n + 2 : ℕ) : ℝ)) *
        (∑ a : Fin (n + 2),
          ((f₁' a φ) ^ 2 + ((n + 1 : ℕ) : ℝ) * ((f₁ a φ) ^ 2 / (Real.sin φ) ^ 2)) *
            (Real.sin φ) ^ (n + 1)) := by
    have h1 : (∑ a : Fin (n + 2),
        ((f₁' a φ) ^ 2 + ((n + 1 : ℕ) : ℝ) * ((f₁ a φ) ^ 2 / (Real.sin φ) ^ 2)) *
          (Real.sin φ) ^ (n + 1)) =
      (Real.sin φ) ^ (n + 1) * (∑ a : Fin (n + 2), (f₁' a φ) ^ 2) +
        (Real.sin φ) ^ (n + 1) * (((n + 1 : ℕ) : ℝ) / (Real.sin φ) ^ 2 *
          ∑ a : Fin (n + 2), (f₁ a φ) ^ 2) := by
      have hp0 : ∀ a : Fin (n + 2),
          ((f₁' a φ) ^ 2 + ((n + 1 : ℕ) : ℝ) * ((f₁ a φ) ^ 2 / (Real.sin φ) ^ 2)) *
            (Real.sin φ) ^ (n + 1) =
          (Real.sin φ) ^ (n + 1) * (f₁' a φ) ^ 2 +
            (Real.sin φ) ^ (n + 1) * (((n + 1 : ℕ) : ℝ) / (Real.sin φ) ^ 2 * (f₁ a φ) ^ 2) :=
        fun _ => by ring
      simp_rw [hp0, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [h1]; ring
  linarith

/-! ## Section 7: Second and Third-Odd Spherical Poincaré Inequalities on `UnitSphere (n + 1)` -/

/-- **2. Unconditional Second Spherical Poincaré Inequality on `UnitSphere (n + 1)` (`λ_2 ≥ 2(n + 2)`)**:
For every `n : ℕ` and every `C¹` function `F` on an open neighborhood `U` of `UnitSphere (n + 1)`
orthogonal to `1` and to all ambient coordinate functions `y_j` (`j : Fin (n + 2)`),
`2(n + 2) ∫_{S^{n+1}} F² dσ ≤ ∫_{S^{n+1}} |∇^{S^{n+1}} F|² dσ`. -/
theorem sphere_poincare_second (n : ℕ) :
    ∀ {U : Set (Fin (n + 2) → ℝ)} (hU : IsOpen U)
      (hsub : ∀ p : UnitSphere (n + 1), p.1 ∈ U)
      {F : (Fin (n + 2) → ℝ) → ℝ} {dF : (Fin (n + 2) → ℝ) → Fin (n + 2) → ℝ}
      (hF : HasContPartialsOn U F dF),
      let hFs : Continuous (fun p : UnitSphere (n + 1) => F p.1) :=
        (hF.continuousOn_of_isOpen hU).comp_continuous (continuous_unitSphere_val (n + 1)) hsub
      (sphereRiemannianIntegral n).eval (fun p => F p.1) hFs = 0 →
      (∀ j : Fin (n + 2),
        (sphereRiemannianIntegral n).eval (fun p => p.1 j * F p.1)
          (pcont_mul (continuous_unitSphere_coord (n + 1) j) hFs) = 0) →
      (2 * ((n + 2 : ℕ) : ℝ)) *
        (sphereRiemannianIntegral n).eval (fun p => (F p.1) ^ 2) (pcont_sq hFs) ≤
      (sphereRiemannianIntegral n).eval (fun p => unitSphereGradNormSq dF p.1)
        (continuous_unitSphereGradNormSq hsub hF) := by
  induction n with
  | zero =>
      intro U hU hsub F dF hF hFs hmean horth
      let h : ℝ → ℝ := fun θ => F (circleParam θ).1
      let h' : ℝ → ℝ := fun θ =>
        -dF (circleParam θ).1 0 * Real.sin θ + dF (circleParam θ).1 1 * Real.cos θ
      have hh : Continuous h := hFs.comp continuous_circleParam
      have hh' : Continuous h' := by
        refine pcont_add (pcont_mul ?_ Real.continuous_sin) (pcont_mul ?_ Real.continuous_cos)
        · exact ((hF.grad_contOn 0).comp_continuous
            ((continuous_unitSphere_val 1).comp continuous_circleParam)
            (fun θ => hsub (circleParam θ))).neg
        · exact (hF.grad_contOn 1).comp_continuous
            ((continuous_unitSphere_val 1).comp continuous_circleParam)
            (fun θ => hsub (circleParam θ))
      have hd : ∀ θ : ℝ, HasDerivAt h (h' θ) θ :=
        fun θ => (circleParam_deriv_and_gradNormSq hU hsub hF θ).1
      have hper : ∀ θ : ℝ, h (θ + 2 * Real.pi) = h θ := by
        intro θ; dsimp [h]; congr 1
        exact congrArg Subtype.val (Subtype.ext (funext fun k => by
          refine Fin.cases ?_ (fun j => ?_) k
          · simp [circleParam, Real.cos_add_two_pi]
          · simp [circleParam, Real.sin_add_two_pi]))
      have hcos : cInt 0 (2 * Real.pi) (fun θ => h θ * Real.cos θ) = 0 := by
        have h0 := horth 0
        change cInt 0 (2 * Real.pi) (fun θ => Real.cos θ * h θ) = 0 at h0
        exact (cInt_congr (by positivity) (fun θ _ => mul_comm _ _)).trans h0
      have hsin : cInt 0 (2 * Real.pi) (fun θ => h θ * Real.sin θ) = 0 := by
        have h1 := horth 1
        change cInt 0 (2 * Real.pi) (fun θ => Real.sin θ * h θ) = 0 at h1
        exact (cInt_congr (by positivity) (fun θ _ => mul_comm _ _)).trans h1
      have hpoinc := circle_poincare_orth_first hh hh' hd hper hmean hcos hsin
      have hgrad_eq :
          cInt 0 (2 * Real.pi) (fun θ => (h' θ) ^ 2) =
            (sphereRiemannianIntegral 0).eval (fun p => unitSphereGradNormSq dF p.1)
              (continuous_unitSphereGradNormSq hsub hF) := by
        change _ = cInt 0 (2 * Real.pi) (fun θ => unitSphereGradNormSq dF (circleParam θ).1)
        exact cInt_congr (by positivity)
          (fun θ _ => (circleParam_deriv_and_gradNormSq hU hsub hF θ).2.symm)
      rw [← hgrad_eq]
      change (2 * ((0 + 2 : ℕ) : ℝ)) * cInt 0 (2 * Real.pi) (fun θ => (h θ) ^ 2) ≤ _
      have h4 : (2 * ((0 + 2 : ℕ) : ℝ)) = 4 := by norm_num
      rw [h4]; exact hpoinc
  | succ n ih =>
      intro U hU hsub F dF hF hFs hmean horth
      let I := sphereRiemannianIntegral n
      let V := I.eval (fun _ => (1 : ℝ)) (pcont_const 1)
      have hV_pos : 0 < V := sphereRiemannianIntegral_vol_pos n
      let f₀ := suspMeanMode n F hFs
      let f₀' := suspMeanModeDeriv n hsub hF
      let f₁ := suspCoordMode n F hFs
      let f₁' := suspCoordModeDeriv n hsub hF
      let R := suspLinearRem n F hFs
      let R' := suspLinearRemDeriv n hsub hF
      obtain ⟨hf₀_c, hf₀'_c, hdf₀, _, _⟩ := suspMeanMode_props n hU hsub hF
      have hf₁_all := fun a => suspCoordMode_props n hU hsub hF a
      obtain ⟨hR_c, hR'_c, hdR, hR_0, hR_pi⟩ := suspLinearRem_props n hU hsub hF
      obtain ⟨hΦ₁R_c, hΨ₁R_c, hΦ₁R_nn, hΨ₁R_nn, hL2, hGrad, hSlice⟩ :=
        susp_linear_l2_and_grad_split n hU hsub hF
      -- 1. f₀ bound via poincare_1d_rung2 (n + 1):
      have hf₀_mean : cInt 0 Real.pi (fun φ => f₀ φ * (Real.sin φ) ^ (n + 1)) = 0 := by
        have h1 : (sphereRiemannianIntegral (n + 1)).eval (fun p => F p.1) hFs =
            V * cInt 0 Real.pi (fun φ => f₀ φ * (Real.sin φ) ^ (n + 1)) := by
          change cInt 0 Real.pi (fun φ => (Real.sin φ) ^ (n + 1) *
            I.eval (fun ω => F (sphereSusp n φ ω).1) (continuous_sphereSusp_slice n hFs φ)) = _
          rw [← cInt_const_mul (le_of_lt Real.pi_pos) V
            ((pcont_mul hf₀_c (pcont_pow Real.continuous_sin (n + 1))).continuousOn)]
          refine cInt_congr (le_of_lt Real.pi_pos) (fun φ _ => ?_)
          have hV_ne : V ≠ 0 := ne_of_gt hV_pos
          change (Real.sin φ) ^ (n + 1) * I.eval (fun ω => F (sphereSusp n φ ω).1)
              (continuous_sphereSusp_slice n hFs φ) =
            V * (((1 / V) * I.eval (fun ω => F (sphereSusp n φ ω).1)
              (continuous_sphereSusp_slice n hFs φ)) * (Real.sin φ) ^ (n + 1))
          field_simp [hV_ne]
        rw [hmean] at h1
        exact (mul_eq_zero.mp h1.symm).resolve_left (ne_of_gt hV_pos)
      have hf₀_orth : cInt 0 Real.pi (fun φ => f₀ φ * Real.cos φ * (Real.sin φ) ^ (n + 1)) = 0 :=
        suspMeanMode_orth_cos_of_coord_zero n hU hsub hF (horth 0)
      have hr2_f₀ := poincare_1d_rung2 (n + 1) hf₀_c hf₀'_c hdf₀ hf₀_mean hf₀_orth
      -- 2. Uniform derivative bounds on [0, π] for f₁' a and R':
      have hf₁_sum_c : Continuous (fun φ : ℝ => ∑ a : Fin (n + 2), |f₁' a φ|) :=
        continuous_finsetSum Finset.univ (fun a _ => (hf₁_all a).2.1.abs)
      obtain ⟨Mf₀, hMf₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (s := Set.Icc (0 : ℝ) Real.pi) hf₁_sum_c.continuousOn
      set Mf : ℝ := max Mf₀ 0
      have hMf_nn : 0 ≤ Mf := le_max_right _ _
      have hf₁'_bnd : ∀ (a : Fin (n + 2)), ∀ φ ∈ Set.Icc (0 : ℝ) Real.pi, |f₁' a φ| ≤ Mf := by
        intro a φ hφ
        have hle_sum : |f₁' a φ| ≤ ∑ b : Fin (n + 2), |f₁' b φ| :=
          Finset.single_le_sum (f := fun b : Fin (n + 2) => |f₁' b φ|)
            (fun _ _ => abs_nonneg _) (Finset.mem_univ a)
        have h := hMf₀ φ hφ; rw [Real.norm_eq_abs] at h
        exact le_trans hle_sum (le_trans (le_abs_self _) (le_trans h (le_max_left _ _)))
      have hcompK : IsCompact (Set.Icc (0 : ℝ) Real.pi ×ˢ (Set.univ : Set (UnitSphere (n + 1)))) :=
        isCompact_Icc.prod isCompact_univ
      obtain ⟨MR₀, hMR₀⟩ := hcompK.exists_bound_of_continuousOn hR'_c.continuousOn
      set MR : ℝ := max MR₀ 0
      have hMR_nn : 0 ≤ MR := le_max_right _ _
      have hR'_bnd : ∀ φ ∈ Set.Icc (0 : ℝ) Real.pi, ∀ ω : UnitSphere (n + 1), |R' (φ, ω)| ≤ MR := by
        intro φ hφ ω
        have h := hMR₀ (φ, ω) ⟨hφ, trivial⟩; rw [Real.norm_eq_abs] at h
        exact le_trans h (le_max_left _ _)
      -- 3. Bound 2(n + 3) ∫_0^π Φ₁R ≤ ∫_0^π Ψ₁R via [ε, π - ε] closing:
      let Φ₁R := suspPhi1R n hU hsub hF
      let Ψ₁R := suspPsi1R n hU hsub hF
      set C_err : ℝ := V * ((8 + 64 * ((n + 4 : ℕ) : ℝ) ^ 2) * Mf ^ 2 + 16 * MR ^ 2)
      have h1R_bound : (2 * ((n + 3 : ℕ) : ℝ)) * cInt 0 Real.pi Φ₁R ≤ cInt 0 Real.pi Ψ₁R := by
        refine cInt_zero_pi_le_of_Icc_eps hΦ₁R_c hΨ₁R_c hΦ₁R_nn hΨ₁R_nn
          (by positivity) C_err (fun ε hε0 hε1 => ?_)
        have hab : ε ≤ Real.pi - ε := by linarith
        have hsin_pos : ∀ φ ∈ Set.Icc ε (Real.pi - ε), 0 < Real.sin φ :=
          fun φ hφ => Real.sin_pos_of_pos_of_lt_pi (lt_of_lt_of_le hε0 hφ.1) (by linarith [hφ.2])
        -- Intermediate [ε, π - ε] integrand after applying IH (sphere_poincare_second n) to R_φ:
        let E₁ : Fin (n + 2) → ℝ → ℝ := fun a φ =>
          ((f₁' a φ) ^ 2 + ((n + 1 : ℕ) : ℝ) * ((f₁ a φ) ^ 2 / (Real.sin φ) ^ 2)) *
            (Real.sin φ) ^ (n + 1)
        have hE₁_c : ∀ a : Fin (n + 2), ContinuousOn (E₁ a) (Set.Icc ε (Real.pi - ε)) :=
          fun a => contOn_pt_mul
            (contOn_pt_add (contOn_pt_pow (hf₁_all a).2.1.continuousOn 2)
              (contOn_pt_const_mul _ ((contOn_pt_pow (hf₁_all a).1.continuousOn 2).div
                (contOn_pt_pow Real.continuous_sin.continuousOn 2)
                (fun φ hφ => pow_ne_zero 2 (ne_of_gt (hsin_pos φ hφ))))))
            (contOn_pt_pow Real.continuous_sin.continuousOn (n + 1))
        let clamp := clampIcc hab
        let GR : ℝ × UnitSphere (n + 1) → ℝ := fun q =>
          ((R' ((clamp q.1).1, q.2)) ^ 2 +
            (2 * ((n + 2 : ℕ) : ℝ)) * ((R ((clamp q.1).1, q.2)) ^ 2 / (Real.sin (clamp q.1).1) ^ 2)) *
            (Real.sin (clamp q.1).1) ^ (n + 1)
        have hsin_c2 : Continuous (fun q : ℝ × UnitSphere (n + 1) => (Real.sin (clamp q.1).1) ^ 2) :=
          ((pcont_pow (Real.continuous_sin.comp (continuous_subtype_val.comp (continuous_clampIcc hab))) 2)).comp
            continuous_fst
        have hsin_ne2 : ∀ q : ℝ × UnitSphere (n + 1), (Real.sin (clamp q.1).1) ^ 2 ≠ 0 :=
          fun q => pow_ne_zero 2 (ne_of_gt (Real.sin_pos_of_pos_of_lt_pi
            (lt_of_lt_of_le hε0 (clamp q.1).2.1) (by linarith [(clamp q.1).2.2])))
        have hGR_c : Continuous GR :=
          pcont_mul
            (pcont_add
              (pcont_sq (hR'_c.comp (((continuous_subtype_val.comp (continuous_clampIcc hab)).comp
                continuous_fst).prodMk continuous_snd)))
              (pcont_const_mul _
                ((pcont_sq (hR_c.comp (((continuous_subtype_val.comp (continuous_clampIcc hab)).comp
                  continuous_fst).prodMk continuous_snd))).div hsin_c2 hsin_ne2)))
            (((pcont_pow (Real.continuous_sin.comp (continuous_subtype_val.comp (continuous_clampIcc hab)))
              (n + 1))).comp continuous_fst)
        let midR : ℝ → ℝ := fun φ => I.eval (fun ω => GR (φ, ω)) (pcont_prod_slice_left hGR_c φ)
        have hmidR_c : Continuous midR := I.continuous_param (F := GR) hGR_c
        -- Pointwise on [ε, π - ε], (V / (n + 2)) * ∑ E₁ a φ + midR φ ≤ Ψ₁R φ:
        have hlow_le_Ψ :
            (V / ((n + 2 : ℕ) : ℝ)) * (∑ a : Fin (n + 2), cInt ε (Real.pi - ε) (E₁ a)) +
              cInt ε (Real.pi - ε) midR ≤
            cInt ε (Real.pi - ε) Ψ₁R := by
          have hsum_E₁_c : ContinuousOn (fun φ => ∑ a : Fin (n + 2), E₁ a φ) (Set.Icc ε (Real.pi - ε)) :=
            continuousOn_finsetSum Finset.univ (fun a _ => hE₁_c a)
          have hcomb_c : ContinuousOn
              (fun φ => (V / ((n + 2 : ℕ) : ℝ)) * (∑ a : Fin (n + 2), E₁ a φ) + midR φ)
              (Set.Icc ε (Real.pi - ε)) :=
            contOn_pt_add (contOn_pt_const_mul _ hsum_E₁_c) hmidR_c.continuousOn
          have hint_eq :
              cInt ε (Real.pi - ε)
                (fun φ => (V / ((n + 2 : ℕ) : ℝ)) * (∑ a : Fin (n + 2), E₁ a φ) + midR φ) =
              (V / ((n + 2 : ℕ) : ℝ)) * (∑ a : Fin (n + 2), cInt ε (Real.pi - ε) (E₁ a)) +
                cInt ε (Real.pi - ε) midR := by
            rw [cInt_add hab (contOn_pt_const_mul _ hsum_E₁_c) hmidR_c.continuousOn,
              cInt_const_mul hab _ hsum_E₁_c,
              cInt_finset_sum Finset.univ hab (fun a _ => hE₁_c a)]
          rw [← hint_eq]
          refine cInt_mono hab hcomb_c hΨ₁R_c.continuousOn (fun φ hφ => ?_)
          have hs_pos := hsin_pos φ hφ
          obtain ⟨hUφ_open, hUφ_sub, hRφ_p, hRφ_mean, hRφ_orth, hΨ_eq⟩ := hSlice φ hs_pos
          dsimp only [Ψ₁R]; rw [hΨ_eq]
          -- Apply IH (sphere_poincare_second n) to Rφ:
          have hih := ih hUφ_open hUφ_sub hRφ_p hRφ_mean hRφ_orth
          have hs2_pos : 0 < (Real.sin φ) ^ 2 := pow_pos hs_pos 2
          have hmid_eq :
              midR φ = (Real.sin φ) ^ (n + 1) *
                (I.eval (fun ω => (R' (φ, ω)) ^ 2) (pcont_sq (pcont_prod_slice_left hR'_c φ)) +
                  (1 / (Real.sin φ) ^ 2) *
                    ((2 * ((n + 2 : ℕ) : ℝ)) *
                      I.eval (fun ω => (R (φ, ω)) ^ 2) (pcont_sq (pcont_prod_slice_left hR_c φ)))) := by
            dsimp [midR, GR, clamp]
            have hcA := pcont_sq (pcont_prod_slice_left hR'_c φ)
            have hcB := pcont_sq (pcont_prod_slice_left hR_c φ)
            have hpt : ∀ ω : UnitSphere (n + 1),
                ((R' ((clampIcc hab φ).1, ω)) ^ 2 +
                  (2 * ((n + 2 : ℕ) : ℝ)) *
                    ((R ((clampIcc hab φ).1, ω)) ^ 2 / (Real.sin (clampIcc hab φ).1) ^ 2)) *
                  (Real.sin (clampIcc hab φ).1) ^ (n + 1) =
                (Real.sin φ) ^ (n + 1) * ((R' (φ, ω)) ^ 2 +
                  ((2 * ((n + 2 : ℕ) : ℝ)) / (Real.sin φ) ^ 2) * (R (φ, ω)) ^ 2) := by
              intro ω; rw [clampIcc_eq_of_mem hab hφ]; ring
            rw [I.eval_congr _
                (pcont_const_mul _ (pcont_add hcA (pcont_const_mul _ hcB))) hpt,
              I.map_const_mul _ _ (pcont_add hcA (pcont_const_mul _ hcB)),
              I.map_add _ _ hcA (pcont_const_mul _ hcB),
              I.map_const_mul _ _ hcB]
            ring
          rw [hmid_eq]
          have hih_div := mul_le_mul_of_nonneg_left hih (le_of_lt (one_div_pos.mpr hs2_pos))
          have hih_div' :
              (1 / (Real.sin φ) ^ 2) *
                ((2 * ((n + 2 : ℕ) : ℝ)) *
                  I.eval (fun ω => (R (φ, ω)) ^ 2) (pcont_sq (pcont_prod_slice_left hR_c φ))) ≤
              (1 / (Real.sin φ) ^ 2) *
                (sphereRiemannianIntegral n).eval
                  (fun ω => unitSphereGradNormSq (suspSliceRemGrad n F dF hFs φ) ω.1)
                  (continuous_unitSphereGradNormSq hUφ_sub hRφ_p) := hih_div
          exact add_le_add_right
            (mul_le_mul_of_nonneg_left
              (add_le_add_right hih_div'
                (I.eval (fun ω => (R' (φ, ω)) ^ 2) (pcont_sq (pcont_prod_slice_left hR'_c φ))))
              (pow_nonneg (le_of_lt hs_pos) (n + 1))) _
        -- Bound each l = 1 mode E₁ a via darboux_step_Icc (k = 1) + poincare_1d_quot_sin_rung1_Icc:
        have hE₁_low : ∀ a : Fin (n + 2),
            (2 * ((n + 3 : ℕ) : ℝ)) *
              cInt ε (Real.pi - ε) (fun φ => (f₁ a φ) ^ 2 * (Real.sin φ) ^ (n + 1)) -
              ((8 + 64 * ((n + 4 : ℕ) : ℝ) ^ 2) * Mf ^ 2) * Real.sin ε ≤
            cInt ε (Real.pi - ε) (E₁ a) := by
          intro a
          obtain ⟨hf₁c, hf₁'c, hdf₁, hf₁0, hf₁pi⟩ := hf₁_all a
          have hmean_a := suspCoordMode_orth_sin_of_coord_succ n hU hsub hF a (horth a.succ)
          have hd_a := darboux_step_Icc hε0 hε1 n 0 hf₁c hf₁'c hdf₁ hf₁0 hf₁pi hMf_nn (hf₁'_bnd a)
          have hq_a := poincare_1d_quot_sin_rung1_Icc hε0 hε1 n hf₁c hf₁'c hdf₁ hf₁0 hf₁pi
            hmean_a hMf_nn (hf₁'_bnd a)
          dsimp only at hd_a hq_a
          have hq_congr :
              cInt ε (Real.pi - ε)
                (fun φ => ((f₁' a φ * Real.sin φ - (((0 + 1 : ℕ) : ℝ)) * f₁ a φ * Real.cos φ) /
                  (Real.sin φ) ^ (0 + 1 + 1)) ^ 2 * (Real.sin φ) ^ (n + 1 + 2 * (0 + 1))) =
              cInt ε (Real.pi - ε)
                (fun φ => ((f₁' a φ * Real.sin φ - f₁ a φ * Real.cos φ) /
                  (Real.sin φ) ^ 2) ^ 2 * (Real.sin φ) ^ (n + 3)) := by
            refine cInt_congr hab (fun φ _ => ?_)
            have h1 : n + 1 + 2 * (0 + 1) = n + 3 := rfl
            have h2 : 0 + 1 + 1 = 2 := rfl
            rw [h1, h2]; push_cast; ring
          have hE_congr :
              cInt ε (Real.pi - ε)
                (fun φ => ((f₁' a φ) ^ 2 +
                  (((0 + 1) * (n + 1 + (0 + 1) - 1) : ℕ) : ℝ) * ((f₁ a φ) ^ 2 / (Real.sin φ) ^ 2)) *
                  (Real.sin φ) ^ (n + 1)) =
              cInt ε (Real.pi - ε) (E₁ a) := by
            refine cInt_congr hab (fun φ _ => ?_)
            dsimp [E₁]; rw [Nat.one_mul]
          have hc1 : (((0 + 1) * (n + 1 + (0 + 1)) : ℕ) : ℝ) = ((n + 2 : ℕ) : ℝ) := by
            rw [Nat.one_mul]
          have h8 : (8 * (((0 + 1 : ℕ) : ℝ)) * Mf ^ 2) * Real.sin ε = (8 * Mf ^ 2) * Real.sin ε := by
            push_cast; ring
          rw [hq_congr, hE_congr, hc1, h8] at hd_a
          have hcomb : ((n + 2 : ℕ) : ℝ) + ((n + 4 : ℕ) : ℝ) = 2 * ((n + 3 : ℕ) : ℝ) := by
            push_cast; ring
          set Ia := cInt ε (Real.pi - ε) (fun φ => (f₁ a φ) ^ 2 * (Real.sin φ) ^ (n + 1))
          set Qa := cInt ε (Real.pi - ε)
            (fun φ => ((f₁' a φ * Real.sin φ - f₁ a φ * Real.cos φ) / (Real.sin φ) ^ 2) ^ 2 *
              (Real.sin φ) ^ (n + 3))
          set Ea := cInt ε (Real.pi - ε) (E₁ a)
          have hsum_iq : ((n + 2 : ℕ) : ℝ) * Ia + ((n + 4 : ℕ) : ℝ) * Ia =
              (2 * ((n + 3 : ℕ) : ℝ)) * Ia := by rw [← add_mul, hcomb]
          have herr_a : (8 * Mf ^ 2) * Real.sin ε + (64 * ((n + 4 : ℕ) : ℝ) ^ 2 * Mf ^ 2) * Real.sin ε =
              ((8 + 64 * ((n + 4 : ℕ) : ℝ) ^ 2) * Mf ^ 2) * Real.sin ε := by ring
          linarith only [hd_a, hq_a, hsum_iq, herr_a]
        -- Sum hE₁_low over a : Fin (n + 2) and multiply by V / (n + 2):
        have hsum_E₁_low :
            (V / ((n + 2 : ℕ) : ℝ)) *
              ((2 * ((n + 3 : ℕ) : ℝ)) *
                (∑ a : Fin (n + 2),
                  cInt ε (Real.pi - ε) (fun φ => (f₁ a φ) ^ 2 * (Real.sin φ) ^ (n + 1)))) -
              (V * ((8 + 64 * ((n + 4 : ℕ) : ℝ) ^ 2) * Mf ^ 2)) * Real.sin ε ≤
            (V / ((n + 2 : ℕ) : ℝ)) * (∑ a : Fin (n + 2), cInt ε (Real.pi - ε) (E₁ a)) := by
          have hfin := Finset.sum_le_sum (s := Finset.univ) (fun a _ => hE₁_low a)
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul] at hfin
          have hmul := mul_le_mul_of_nonneg_left hfin (by positivity : 0 ≤ V / ((n + 2 : ℕ) : ℝ))
          have hn2_ne : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
          have herr_v :
              (V / ((n + 2 : ℕ) : ℝ)) *
                (((n + 2 : ℕ) : ℝ) * (((8 + 64 * ((n + 4 : ℕ) : ℝ) ^ 2) * Mf ^ 2) * Real.sin ε)) =
              (V * ((8 + 64 * ((n + 4 : ℕ) : ℝ) ^ 2) * Mf ^ 2)) * Real.sin ε := by
            field_simp [hn2_ne]
          linarith
        -- Bound midR via I.cInt_comm + darboux_step_Icc (m₀ = n, k₀ = 1, k = 2):
        let HR : ℝ × UnitSphere (n + 1) → ℝ := fun q => (R q) ^ 2 * (Real.sin q.1) ^ (n + 1)
        have hHR_c : Continuous HR :=
          pcont_mul (pcont_sq hR_c) ((pcont_pow Real.continuous_sin (n + 1)).comp continuous_fst)
        have hcomm_GR :
            cInt ε (Real.pi - ε) midR =
              I.eval (fun ω => cInt ε (Real.pi - ε) (fun φ => GR (φ, ω)))
                (cInt_continuous_param hab (F := GR) hGR_c) :=
          (I.cInt_comm hab hGR_c).symm
        have hcomm_HR :
            cInt ε (Real.pi - ε)
              (fun φ => (Real.sin φ) ^ (n + 1) *
                I.eval (fun ω => (R (φ, ω)) ^ 2) (pcont_sq (pcont_prod_slice_left hR_c φ))) =
            I.eval (fun ω => cInt ε (Real.pi - ε) (fun φ => HR (φ, ω)))
              (cInt_continuous_param hab (F := HR) hHR_c) := by
          refine (cInt_congr hab (fun φ _ => ?_)).trans (I.cInt_comm hab hHR_c).symm
          have hrc := pcont_sq (pcont_prod_slice_left hR_c φ)
          rw [← I.map_const_mul ((Real.sin φ) ^ (n + 1)) _ hrc]
          exact I.eval_congr (pcont_const_mul _ hrc) (pcont_prod_slice_left hHR_c φ)
            (fun _ => mul_comm _ _)
        have hpt_ω : ∀ ω : UnitSphere (n + 1),
            (2 * ((n + 3 : ℕ) : ℝ)) * cInt ε (Real.pi - ε) (fun φ => HR (φ, ω)) -
              (16 * MR ^ 2) * Real.sin ε ≤
            cInt ε (Real.pi - ε) (fun φ => GR (φ, ω)) := by
          intro ω
          have hd_ω := darboux_step_Icc hε0 hε1 n 1
            (pcont_prod_slice_right hR_c ω) (pcont_prod_slice_right hR'_c ω)
            (fun φ => hdR φ ω) (hR_0 ω) (hR_pi ω) hMR_nn (fun φ hφ => hR'_bnd φ hφ ω)
          dsimp only at hd_ω
          have hq'_nn : 0 ≤ cInt ε (Real.pi - ε)
              (fun φ =>
                (((R' (φ, ω) * Real.sin φ - (((1 + 1 : ℕ) : ℝ)) * R (φ, ω) * Real.cos φ) /
                  (Real.sin φ) ^ (1 + 1 + 1))) ^ 2 *
                (Real.sin φ) ^ (n + 1 + 2 * (1 + 1))) := by
            have hs3_ne : ∀ φ ∈ Set.Icc ε (Real.pi - ε), (Real.sin φ) ^ 3 ≠ 0 :=
              fun φ hφ => pow_ne_zero 3 (ne_of_gt (hsin_pos φ hφ))
            refine cInt_nonneg hab
              (contOn_pt_mul
                (contOn_pt_pow
                  ((contOn_pt_sub
                    (contOn_pt_mul (pcont_prod_slice_right hR'_c ω).continuousOn
                      Real.continuous_sin.continuousOn)
                    (contOn_pt_mul
                      (contOn_pt_const_mul _ (pcont_prod_slice_right hR_c ω).continuousOn)
                      Real.continuous_cos.continuousOn)).div
                    (contOn_pt_pow Real.continuous_sin.continuousOn 3) hs3_ne) 2)
                (contOn_pt_pow Real.continuous_sin.continuousOn (n + 5)))
              (fun φ hφ => mul_nonneg (sq_nonneg _)
                (pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hφ.1]) (by linarith [hφ.2])) _))
          have hGR_congr :
              cInt ε (Real.pi - ε)
                (fun φ =>
                  ((R' (φ, ω)) ^ 2 +
                    (((1 + 1) * (n + 1 + (1 + 1) - 1) : ℕ) : ℝ) *
                      ((R (φ, ω)) ^ 2 / (Real.sin φ) ^ 2)) *
                  (Real.sin φ) ^ (n + 1)) =
              cInt ε (Real.pi - ε) (fun φ => GR (φ, ω)) := by
            refine cInt_congr hab (fun φ hφ => ?_)
            dsimp [GR, clamp]; rw [clampIcc_eq_of_mem hab hφ]; push_cast; ring
          have hcoef : (((1 + 1) * (n + 1 + (1 + 1)) : ℕ) : ℝ) = 2 * ((n + 3 : ℕ) : ℝ) := by
            have hnat : (1 + 1) * (n + 1 + (1 + 1)) = 2 * (n + 3) := by omega
            rw [hnat]; push_cast; ring
          have h16 : (8 * (((1 + 1 : ℕ) : ℝ)) * MR ^ 2) * Real.sin ε = (16 * MR ^ 2) * Real.sin ε := by
            push_cast; ring
          rw [hGR_congr, hcoef, h16] at hd_ω
          dsimp [HR]; linarith only [hd_ω, hq'_nn]
        have hc_lhs := pcont_sub
          (pcont_const_mul (2 * ((n + 3 : ℕ) : ℝ)) (cInt_continuous_param hab (F := HR) hHR_c))
          (pcont_const ((16 * MR ^ 2) * Real.sin ε))
        have hint_ω := I.mono hc_lhs (cInt_continuous_param hab (F := GR) hGR_c) hpt_ω
        rw [I.map_sub _ _
            (pcont_const_mul (2 * ((n + 3 : ℕ) : ℝ)) (cInt_continuous_param hab (F := HR) hHR_c))
            (pcont_const _),
          I.map_const_mul (2 * ((n + 3 : ℕ) : ℝ)) _ (cInt_continuous_param hab (F := HR) hHR_c),
          I.eval_const ((16 * MR ^ 2) * Real.sin ε)] at hint_ω
        change _ - ((16 * MR ^ 2) * Real.sin ε) * V ≤ _ at hint_ω
        -- Split cInt ε (π - ε) Φ₁R into the two pieces:
        have hΦ₁R_split_eps :
            cInt ε (Real.pi - ε) Φ₁R =
              (V / ((n + 2 : ℕ) : ℝ)) *
                (∑ a : Fin (n + 2),
                  cInt ε (Real.pi - ε) (fun φ => (f₁ a φ) ^ 2 * (Real.sin φ) ^ (n + 1))) +
              cInt ε (Real.pi - ε)
                (fun φ => (Real.sin φ) ^ (n + 1) *
                  I.eval (fun ω => (R (φ, ω)) ^ 2) (pcont_sq (pcont_prod_slice_left hR_c φ))) := by
          have hc_f1 : ContinuousOn
              (fun φ => (V / ((n + 2 : ℕ) : ℝ)) * (∑ a : Fin (n + 2), (f₁ a φ) ^ 2) * (Real.sin φ) ^ (n + 1))
              (Set.Icc ε (Real.pi - ε)) :=
            (pcont_mul
              (pcont_const_mul _ (continuous_finsetSum Finset.univ (fun a _ => pcont_sq (hf₁_all a).1)))
              (pcont_pow Real.continuous_sin (n + 1))).continuousOn
          have hc_r : ContinuousOn
              (fun φ => (Real.sin φ) ^ (n + 1) *
                I.eval (fun ω => (R (φ, ω)) ^ 2) (pcont_sq (pcont_prod_slice_left hR_c φ)))
              (Set.Icc ε (Real.pi - ε)) :=
            (pcont_mul (pcont_pow Real.continuous_sin (n + 1))
              (I.continuous_param (F := fun q => (R q) ^ 2) (pcont_sq hR_c))).continuousOn
          have hpt_phi : ∀ φ : ℝ,
              Φ₁R φ =
                (V / ((n + 2 : ℕ) : ℝ)) * (∑ a : Fin (n + 2), (f₁ a φ) ^ 2) * (Real.sin φ) ^ (n + 1) +
                (Real.sin φ) ^ (n + 1) *
                  I.eval (fun ω => (R (φ, ω)) ^ 2) (pcont_sq (pcont_prod_slice_left hR_c φ)) :=
            fun _ => rfl
          rw [cInt_congr hab (fun φ _ => hpt_phi φ), cInt_add hab hc_f1 hc_r]
          congr 1
          have hpt_f1 : ∀ φ : ℝ,
              (V / ((n + 2 : ℕ) : ℝ)) * (∑ a : Fin (n + 2), (f₁ a φ) ^ 2) * (Real.sin φ) ^ (n + 1) =
              (V / ((n + 2 : ℕ) : ℝ)) *
                (∑ a : Fin (n + 2), (f₁ a φ) ^ 2 * (Real.sin φ) ^ (n + 1)) := by
            intro φ; rw [mul_assoc, Finset.sum_mul]
          have hc_sum1 : ContinuousOn
              (fun φ => ∑ a : Fin (n + 2), (f₁ a φ) ^ 2 * (Real.sin φ) ^ (n + 1))
              (Set.Icc ε (Real.pi - ε)) :=
            continuousOn_finsetSum Finset.univ (fun a _ =>
              (pcont_mul (pcont_sq (hf₁_all a).1) (pcont_pow Real.continuous_sin (n + 1))).continuousOn)
          rw [cInt_congr hab (fun φ _ => hpt_f1 φ),
            cInt_const_mul hab _ hc_sum1,
            cInt_finset_sum Finset.univ hab (fun a _ =>
              (pcont_mul (pcont_sq (hf₁_all a).1) (pcont_pow Real.continuous_sin (n + 1))).continuousOn)]
        rw [hΦ₁R_split_eps, hcomm_HR]
        rw [hcomm_GR] at hlow_le_Ψ
        have hCerr_eq : C_err * Real.sin ε =
            (V * ((8 + 64 * ((n + 4 : ℕ) : ℝ) ^ 2) * Mf ^ 2)) * Real.sin ε +
              ((16 * MR ^ 2) * Real.sin ε) * V := by dsimp [C_err]; ring
        rw [hCerr_eq]
        linarith only [hlow_le_Ψ, hsum_E₁_low, hint_ω]
      -- Assemble f₀ + Φ₁R on [0, π]:
      rw [hL2, hGrad]
      have hVf₀ := mul_le_mul_of_nonneg_left hr2_f₀ (le_of_lt hV_pos)
      have hcast : ((n + 1 + 2 : ℕ) : ℝ) = ((n + 3 : ℕ) : ℝ) := rfl
      rw [hcast] at hVf₀ ⊢
      linarith

/-- Helper: antipodal action on `sphereSusp`:
`sphereSusp n (π - φ) (unitSphereAntipode ω) = unitSphereAntipode (sphereSusp n φ ω)`. -/
lemma sphereSusp_pi_sub_antipode (n : ℕ) (φ : ℝ) (ω : UnitSphere (n + 1)) :
    sphereSusp n (Real.pi - φ) (unitSphereAntipode ω) =
      unitSphereAntipode (sphereSusp n φ ω) := by
  apply Subtype.ext; funext k
  refine Fin.cases ?_ (fun a => ?_) k
  · simp [sphereSusp, unitSphereAntipode, Real.cos_pi_sub]
  · simp [sphereSusp, unitSphereAntipode, Real.sin_pi_sub]

/-- **3. Unconditional Antipodally-Odd Third Spherical Poincaré Inequality on `UnitSphere (n + 1)`
(`λ_{3,odd} ≥ 3(n + 3)`)**:
For every `n : ℕ` and every `C¹` function `F` on an open neighborhood `U` of `UnitSphere (n + 1)`
satisfying `F(-y) = -F(y)` for all `y ∈ S^{n+1}` and `∫_{S^{n+1}} y_j F dσ = 0` for all
`j : Fin (n + 2)`,
`3(n + 3) ∫_{S^{n+1}} F² dσ ≤ ∫_{S^{n+1}} |∇^{S^{n+1}} F|² dσ`. -/
theorem sphere_poincare_third_odd (n : ℕ) :
    ∀ {U : Set (Fin (n + 2) → ℝ)} (hU : IsOpen U)
      (hsub : ∀ p : UnitSphere (n + 1), p.1 ∈ U)
      {F : (Fin (n + 2) → ℝ) → ℝ} {dF : (Fin (n + 2) → ℝ) → Fin (n + 2) → ℝ}
      (hF : HasContPartialsOn U F dF),
      let hFs : Continuous (fun p : UnitSphere (n + 1) => F p.1) :=
        (hF.continuousOn_of_isOpen hU).comp_continuous (continuous_unitSphere_val (n + 1)) hsub
      (∀ p : UnitSphere (n + 1), F (unitSphereAntipode p).1 = -F p.1) →
      (∀ j : Fin (n + 2),
        (sphereRiemannianIntegral n).eval (fun p => p.1 j * F p.1)
          (pcont_mul (continuous_unitSphere_coord (n + 1) j) hFs) = 0) →
      (3 * ((n + 3 : ℕ) : ℝ)) *
        (sphereRiemannianIntegral n).eval (fun p => (F p.1) ^ 2) (pcont_sq hFs) ≤
      (sphereRiemannianIntegral n).eval (fun p => unitSphereGradNormSq dF p.1)
        (continuous_unitSphereGradNormSq hsub hF) := by
  induction n with
  | zero =>
      intro U hU hsub F dF hF hFs hodd horth
      let h : ℝ → ℝ := fun θ => F (circleParam θ).1
      let h' : ℝ → ℝ := fun θ =>
        -dF (circleParam θ).1 0 * Real.sin θ + dF (circleParam θ).1 1 * Real.cos θ
      have hh : Continuous h := hFs.comp continuous_circleParam
      have hh' : Continuous h' := by
        refine pcont_add (pcont_mul ?_ Real.continuous_sin) (pcont_mul ?_ Real.continuous_cos)
        · exact ((hF.grad_contOn 0).comp_continuous
            ((continuous_unitSphere_val 1).comp continuous_circleParam)
            (fun θ => hsub (circleParam θ))).neg
        · exact (hF.grad_contOn 1).comp_continuous
            ((continuous_unitSphere_val 1).comp continuous_circleParam)
            (fun θ => hsub (circleParam θ))
      have hd : ∀ θ : ℝ, HasDerivAt h (h' θ) θ :=
        fun θ => (circleParam_deriv_and_gradNormSq hU hsub hF θ).1
      have hanti : ∀ θ : ℝ, h (θ + Real.pi) = -h θ := by
        intro θ; dsimp [h]
        have hcp : circleParam (θ + Real.pi) = unitSphereAntipode (circleParam θ) := by
          apply Subtype.ext; funext k
          refine Fin.cases ?_ (fun j => ?_) k
          · simp [circleParam, unitSphereAntipode, Real.cos_add_pi]
          · simp [circleParam, unitSphereAntipode, Real.sin_add_pi]
        rw [hcp]; exact hodd (circleParam θ)
      have hcos : cInt 0 (2 * Real.pi) (fun θ => h θ * Real.cos θ) = 0 := by
        have h0 := horth 0
        change cInt 0 (2 * Real.pi) (fun θ => Real.cos θ * h θ) = 0 at h0
        exact (cInt_congr (by positivity) (fun θ _ => mul_comm _ _)).trans h0
      have hsin : cInt 0 (2 * Real.pi) (fun θ => h θ * Real.sin θ) = 0 := by
        have h1 := horth 1
        change cInt 0 (2 * Real.pi) (fun θ => Real.sin θ * h θ) = 0 at h1
        exact (cInt_congr (by positivity) (fun θ _ => mul_comm _ _)).trans h1
      have hpoinc := circle_poincare_antiperiodic_orth_first hh hh' hd hanti hcos hsin
      have hgrad_eq :
          cInt 0 (2 * Real.pi) (fun θ => (h' θ) ^ 2) =
            (sphereRiemannianIntegral 0).eval (fun p => unitSphereGradNormSq dF p.1)
              (continuous_unitSphereGradNormSq hsub hF) := by
        change _ = cInt 0 (2 * Real.pi) (fun θ => unitSphereGradNormSq dF (circleParam θ).1)
        exact cInt_congr (by positivity)
          (fun θ _ => (circleParam_deriv_and_gradNormSq hU hsub hF θ).2.symm)
      rw [← hgrad_eq]
      change (3 * ((0 + 3 : ℕ) : ℝ)) * cInt 0 (2 * Real.pi) (fun θ => (h θ) ^ 2) ≤ _
      have h9 : (3 * ((0 + 3 : ℕ) : ℝ)) = 9 := by norm_num
      rw [h9]; exact hpoinc
  | succ n ih =>
      intro U hU hsub F dF hF hFs hodd horth
      let I := sphereRiemannianIntegral n
      let V := I.eval (fun _ => (1 : ℝ)) (pcont_const 1)
      have hV_pos : 0 < V := sphereRiemannianIntegral_vol_pos n
      let f₀ := suspMeanMode n F hFs
      let f₀' := suspMeanModeDeriv n hsub hF
      let f₁ := suspCoordMode n F hFs
      let f₁' := suspCoordModeDeriv n hsub hF
      let R := suspLinearRem n F hFs
      let R' := suspLinearRemDeriv n hsub hF
      obtain ⟨hf₀_c, hf₀'_c, hdf₀, _, _⟩ := suspMeanMode_props n hU hsub hF
      have hf₁_all := fun a => suspCoordMode_props n hU hsub hF a
      obtain ⟨hR_c, hR'_c, hdR, hR_0, hR_pi⟩ := suspLinearRem_props n hU hsub hF
      obtain ⟨hΦ₁R_c, hΨ₁R_c, hΦ₁R_nn, hΨ₁R_nn, hL2, hGrad, hSlice⟩ :=
        susp_linear_l2_and_grad_split n hU hsub hF
      -- Symmetries under φ ↦ π - φ and ω ↦ unitSphereAntipode ω:
      have hF_sym : ∀ (φ : ℝ) (ω : UnitSphere (n + 1)),
          F (sphereSusp n (Real.pi - φ) (unitSphereAntipode ω)).1 =
            -F (sphereSusp n φ ω).1 := by
        intro φ ω; rw [sphereSusp_pi_sub_antipode]; exact hodd (sphereSusp n φ ω)
      have hf₀_odd : ∀ φ : ℝ, f₀ (Real.pi - φ) = -f₀ φ := by
        intro φ; dsimp [f₀]; unfold suspMeanMode; dsimp only
        have hslice_pi := continuous_sphereSusp_slice n hFs (Real.pi - φ)
        have hslice_φ := continuous_sphereSusp_slice n hFs φ
        have hinv := sphere_int_antipodal_inv n
          (fun ω => F (sphereSusp n (Real.pi - φ) ω).1) hslice_pi
        rw [← hinv,
          I.eval_congr _ (pcont_neg hslice_φ) (fun ω => hF_sym φ ω),
          I.map_neg _ hslice_φ]
        ring
      have hf₁_even : ∀ (a : Fin (n + 2)) (φ : ℝ), f₁ a (Real.pi - φ) = f₁ a φ := by
        intro a φ; dsimp [f₁]; unfold suspCoordMode; dsimp only
        have hc_pi := pcont_mul (continuous_unitSphere_coord (n + 1) a)
          (continuous_sphereSusp_slice n hFs (Real.pi - φ))
        have hc_φ := pcont_mul (continuous_unitSphere_coord (n + 1) a)
          (continuous_sphereSusp_slice n hFs φ)
        have hinv := sphere_int_antipodal_inv n
          (fun ω => ω.1 a * F (sphereSusp n (Real.pi - φ) ω).1) hc_pi
        rw [← hinv]
        congr 1
        refine I.eval_congr _ hc_φ (fun ω => ?_)
        change (unitSphereAntipode ω).1 a *
            F (sphereSusp n (Real.pi - φ) (unitSphereAntipode ω)).1 = _
        rw [hF_sym φ ω]; dsimp [unitSphereAntipode]; ring
      have hR_sym : ∀ (φ : ℝ) (ω : UnitSphere (n + 1)),
          R (Real.pi - φ, unitSphereAntipode ω) = -R (φ, ω) := by
        intro φ ω; dsimp [R]; unfold suspLinearRem
        have hsum_sym :
            (∑ a : Fin (n + 2), f₁ a (Real.pi - φ) * (unitSphereAntipode ω).1 a) =
              -(∑ a : Fin (n + 2), f₁ a φ * ω.1 a) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl (fun a _ => ?_)
          rw [hf₁_even a φ]; dsimp [unitSphereAntipode]; ring
        change F (sphereSusp n (Real.pi - φ) (unitSphereAntipode ω)).1 - f₀ (Real.pi - φ) -
            (∑ a : Fin (n + 2), f₁ a (Real.pi - φ) * (unitSphereAntipode ω).1 a) =
          -(F (sphereSusp n φ ω).1 - f₀ φ - ∑ a : Fin (n + 2), f₁ a φ * ω.1 a)
        rw [hF_sym φ ω, hf₀_odd φ, hsum_sym]; ring
      -- 1. f₀ bound via poincare_1d_rung3 (n + 1):
      have hf₀_orth : cInt 0 Real.pi (fun φ => f₀ φ * Real.cos φ * (Real.sin φ) ^ (n + 1)) = 0 :=
        suspMeanMode_orth_cos_of_coord_zero n hU hsub hF (horth 0)
      have hr3_f₀ := poincare_1d_rung3 (n + 1) hf₀_c hf₀'_c hdf₀ hf₀_odd hf₀_orth
      -- 2. Split R = Rev + Rod in ω ∈ UnitSphere (n + 1):
      let antiProd : ℝ × UnitSphere (n + 1) → ℝ × UnitSphere (n + 1) :=
        fun q => (q.1, unitSphereAntipode q.2)
      have hantiProd_c : Continuous antiProd :=
        continuous_fst.prodMk ((continuous_unitSphereAntipode (n + 1)).comp continuous_snd)
      let Rev : ℝ × UnitSphere (n + 1) → ℝ := fun q => (1 / 2) * (R q + R (antiProd q))
      let Rod : ℝ × UnitSphere (n + 1) → ℝ := fun q => (1 / 2) * (R q - R (antiProd q))
      let Rev' : ℝ × UnitSphere (n + 1) → ℝ := fun q => (1 / 2) * (R' q + R' (antiProd q))
      let Rod' : ℝ × UnitSphere (n + 1) → ℝ := fun q => (1 / 2) * (R' q - R' (antiProd q))
      have hRev_c : Continuous Rev :=
        pcont_const_mul (1 / 2) (pcont_add hR_c (hR_c.comp hantiProd_c))
      have hRod_c : Continuous Rod :=
        pcont_const_mul (1 / 2) (pcont_sub hR_c (hR_c.comp hantiProd_c))
      have hRev'_c : Continuous Rev' :=
        pcont_const_mul (1 / 2) (pcont_add hR'_c (hR'_c.comp hantiProd_c))
      have hRod'_c : Continuous Rod' :=
        pcont_const_mul (1 / 2) (pcont_sub hR'_c (hR'_c.comp hantiProd_c))
      have hdRev : ∀ (φ : ℝ) (ω : UnitSphere (n + 1)),
          HasDerivAt (fun t => Rev (t, ω)) (Rev' (φ, ω)) φ :=
        fun φ ω => ((hdR φ ω).add (hdR φ (unitSphereAntipode ω))).const_mul (1 / 2)
      have hdRod : ∀ (φ : ℝ) (ω : UnitSphere (n + 1)),
          HasDerivAt (fun t => Rod (t, ω)) (Rod' (φ, ω)) φ :=
        fun φ ω => ((hdR φ ω).sub (hdR φ (unitSphereAntipode ω))).const_mul (1 / 2)
      have hRev_0 : ∀ ω, Rev (0, ω) = 0 := fun ω => by
        dsimp [Rev, antiProd, R]; rw [hR_0 ω, hR_0 (unitSphereAntipode ω)]; ring
      have hRev_pi : ∀ ω, Rev (Real.pi, ω) = 0 := fun ω => by
        dsimp [Rev, antiProd, R]; rw [hR_pi ω, hR_pi (unitSphereAntipode ω)]; ring
      have hRod_0 : ∀ ω, Rod (0, ω) = 0 := fun ω => by
        dsimp [Rod, antiProd, R]; rw [hR_0 ω, hR_0 (unitSphereAntipode ω)]; ring
      have hRod_pi : ∀ ω, Rod (Real.pi, ω) = 0 := fun ω => by
        dsimp [Rod, antiProd, R]; rw [hR_pi ω, hR_pi (unitSphereAntipode ω)]; ring
      have hanti_invol : ∀ ω : UnitSphere (n + 1),
          unitSphereAntipode (unitSphereAntipode ω) = ω := by
        intro ω; apply Subtype.ext; funext i; dsimp [unitSphereAntipode]; ring
      have hRev_phi_odd : ∀ (φ : ℝ) (ω : UnitSphere (n + 1)),
          Rev (Real.pi - φ, ω) = -Rev (φ, ω) := by
        intro φ ω; dsimp [Rev, antiProd]
        have h1 := hR_sym φ (unitSphereAntipode ω)
        rw [hanti_invol ω] at h1
        have h2 := hR_sym φ ω
        linarith
      -- Uniform derivative bounds on [0, π]:
      have hf₁_sum_c : Continuous (fun φ : ℝ => ∑ a : Fin (n + 2), |f₁' a φ|) :=
        continuous_finsetSum Finset.univ (fun a _ => (hf₁_all a).2.1.abs)
      obtain ⟨Mf₀, hMf₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (s := Set.Icc (0 : ℝ) Real.pi) hf₁_sum_c.continuousOn
      set Mf : ℝ := max Mf₀ 0
      have hMf_nn : 0 ≤ Mf := le_max_right _ _
      have hf₁'_bnd : ∀ (a : Fin (n + 2)), ∀ φ ∈ Set.Icc (0 : ℝ) Real.pi, |f₁' a φ| ≤ Mf := by
        intro a φ hφ
        have hle_sum : |f₁' a φ| ≤ ∑ b : Fin (n + 2), |f₁' b φ| :=
          Finset.single_le_sum (f := fun b : Fin (n + 2) => |f₁' b φ|)
            (fun _ _ => abs_nonneg _) (Finset.mem_univ a)
        have h := hMf₀ φ hφ; rw [Real.norm_eq_abs] at h
        exact le_trans hle_sum (le_trans (le_abs_self _) (le_trans h (le_max_left _ _)))
      have hcompK : IsCompact (Set.Icc (0 : ℝ) Real.pi ×ˢ (Set.univ : Set (UnitSphere (n + 1)))) :=
        isCompact_Icc.prod isCompact_univ
      obtain ⟨MR₀, hMR₀⟩ := hcompK.exists_bound_of_continuousOn hR'_c.continuousOn
      set MR : ℝ := max MR₀ 0
      have hMR_nn : 0 ≤ MR := le_max_right _ _
      have hR'_bnd : ∀ φ ∈ Set.Icc (0 : ℝ) Real.pi, ∀ ω : UnitSphere (n + 1), |R' (φ, ω)| ≤ MR := by
        intro φ hφ ω
        have h := hMR₀ (φ, ω) ⟨hφ, trivial⟩; rw [Real.norm_eq_abs] at h
        exact le_trans h (le_max_left _ _)
      have hRev'_bnd : ∀ φ ∈ Set.Icc (0 : ℝ) Real.pi, ∀ ω : UnitSphere (n + 1), |Rev' (φ, ω)| ≤ MR := by
        intro φ hφ ω; dsimp [Rev', antiProd]
        have h1 := hR'_bnd φ hφ ω
        have h2 := hR'_bnd φ hφ (unitSphereAntipode ω)
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        have h3 := abs_add_le (R' (φ, ω)) (R' (φ, unitSphereAntipode ω))
        linarith
      have hRod'_bnd : ∀ φ ∈ Set.Icc (0 : ℝ) Real.pi, ∀ ω : UnitSphere (n + 1), |Rod' (φ, ω)| ≤ MR := by
        intro φ hφ ω; dsimp [Rod', antiProd]
        have h1 := hR'_bnd φ hφ ω
        have h2 := hR'_bnd φ hφ (unitSphereAntipode ω)
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        have h3 := abs_sub (R' (φ, ω)) (R' (φ, unitSphereAntipode ω))
        linarith
      -- Slicewise L² orthogonality I.eval (R(φ, ·)²) = I.eval (Rev²) + I.eval (Rod²) (and for R'):
      have hR_l2_split : ∀ φ : ℝ,
          I.eval (fun ω => (R (φ, ω)) ^ 2) (pcont_sq (pcont_prod_slice_left hR_c φ)) =
            I.eval (fun ω => (Rev (φ, ω)) ^ 2) (pcont_sq (pcont_prod_slice_left hRev_c φ)) +
            I.eval (fun ω => (Rod (φ, ω)) ^ 2) (pcont_sq (pcont_prod_slice_left hRod_c φ)) := by
        intro φ
        have hc1 := pcont_prod_slice_left hRev_c φ
        have hc2 := pcont_prod_slice_left hRod_c φ
        have hpt : ∀ ω : UnitSphere (n + 1),
            (R (φ, ω)) ^ 2 = ((Rev (φ, ω)) ^ 2 + (Rod (φ, ω)) ^ 2) + 2 * (Rev (φ, ω) * Rod (φ, ω)) := by
          intro ω; dsimp [Rev, Rod, antiProd]; ring
        rw [I.eval_congr _ (pcont_add (pcont_add (pcont_sq hc1) (pcont_sq hc2))
              (pcont_const_mul 2 (pcont_mul hc1 hc2))) hpt,
          I.map_add _ _ (pcont_add (pcont_sq hc1) (pcont_sq hc2)) (pcont_const_mul 2 (pcont_mul hc1 hc2)),
          I.map_add _ _ (pcont_sq hc1) (pcont_sq hc2),
          I.map_const_mul 2 _ (pcont_mul hc1 hc2)]
        have hzero : I.eval (fun ω => Rev (φ, ω) * Rod (φ, ω)) (pcont_mul hc1 hc2) = 0 :=
          sphere_int_eq_zero_of_odd n _ (pcont_mul hc1 hc2) (fun ω => by
            dsimp [Rev, Rod, antiProd]; rw [hanti_invol ω]; ring)
        rw [hzero, mul_zero, add_zero]
      have hR'_l2_split : ∀ φ : ℝ,
          I.eval (fun ω => (R' (φ, ω)) ^ 2) (pcont_sq (pcont_prod_slice_left hR'_c φ)) =
            I.eval (fun ω => (Rev' (φ, ω)) ^ 2) (pcont_sq (pcont_prod_slice_left hRev'_c φ)) +
            I.eval (fun ω => (Rod' (φ, ω)) ^ 2) (pcont_sq (pcont_prod_slice_left hRod'_c φ)) := by
        intro φ
        have hc1 := pcont_prod_slice_left hRev'_c φ
        have hc2 := pcont_prod_slice_left hRod'_c φ
        have hpt : ∀ ω : UnitSphere (n + 1),
            (R' (φ, ω)) ^ 2 = ((Rev' (φ, ω)) ^ 2 + (Rod' (φ, ω)) ^ 2) +
              2 * (Rev' (φ, ω) * Rod' (φ, ω)) := by
          intro ω; dsimp [Rev', Rod', antiProd]; ring
        rw [I.eval_congr _ (pcont_add (pcont_add (pcont_sq hc1) (pcont_sq hc2))
              (pcont_const_mul 2 (pcont_mul hc1 hc2))) hpt,
          I.map_add _ _ (pcont_add (pcont_sq hc1) (pcont_sq hc2)) (pcont_const_mul 2 (pcont_mul hc1 hc2)),
          I.map_add _ _ (pcont_sq hc1) (pcont_sq hc2),
          I.map_const_mul 2 _ (pcont_mul hc1 hc2)]
        have hzero : I.eval (fun ω => Rev' (φ, ω) * Rod' (φ, ω)) (pcont_mul hc1 hc2) = 0 :=
          sphere_int_eq_zero_of_odd n _ (pcont_mul hc1 hc2) (fun ω => by
            dsimp [Rev', Rod', antiProd]; rw [hanti_invol ω]; ring)
        rw [hzero, mul_zero, add_zero]
      -- 3. Bound 3(n + 4) ∫_0^π Φ₁R ≤ ∫_0^π Ψ₁R via [ε, π - ε] closing:
      let Φ₁R := suspPhi1R n hU hsub hF
      let Ψ₁R := suspPsi1R n hU hsub hF
      set C_err : ℝ := V * ((8 + 640 * ((n + 6 : ℕ) : ℝ) ^ 3) * Mf ^ 2 +
        (16 + 64 * ((n + 6 : ℕ) : ℝ) ^ 2 + 24) * MR ^ 2)
      have h1R_bound : (3 * ((n + 4 : ℕ) : ℝ)) * cInt 0 Real.pi Φ₁R ≤ cInt 0 Real.pi Ψ₁R := by
        refine cInt_zero_pi_le_of_Icc_eps hΦ₁R_c hΨ₁R_c hΦ₁R_nn hΨ₁R_nn
          (by positivity) C_err (fun ε hε0 hε1 => ?_)
        have hab : ε ≤ Real.pi - ε := by linarith
        have hsin_pos : ∀ φ ∈ Set.Icc ε (Real.pi - ε), 0 < Real.sin φ :=
          fun φ hφ => Real.sin_pos_of_pos_of_lt_pi (lt_of_lt_of_le hε0 hφ.1) (by linarith [hφ.2])
        let E₁ : Fin (n + 2) → ℝ → ℝ := fun a φ =>
          ((f₁' a φ) ^ 2 + ((n + 1 : ℕ) : ℝ) * ((f₁ a φ) ^ 2 / (Real.sin φ) ^ 2)) *
            (Real.sin φ) ^ (n + 1)
        have hE₁_c : ∀ a : Fin (n + 2), ContinuousOn (E₁ a) (Set.Icc ε (Real.pi - ε)) :=
          fun a => contOn_pt_mul
            (contOn_pt_add (contOn_pt_pow (hf₁_all a).2.1.continuousOn 2)
              (contOn_pt_const_mul _ ((contOn_pt_pow (hf₁_all a).1.continuousOn 2).div
                (contOn_pt_pow Real.continuous_sin.continuousOn 2)
                (fun φ hφ => pow_ne_zero 2 (ne_of_gt (hsin_pos φ hφ))))))
            (contOn_pt_pow Real.continuous_sin.continuousOn (n + 1))
        let clamp := clampIcc hab
        have hsin_c2 : Continuous (fun q : ℝ × UnitSphere (n + 1) => (Real.sin (clamp q.1).1) ^ 2) :=
          ((pcont_pow (Real.continuous_sin.comp (continuous_subtype_val.comp (continuous_clampIcc hab))) 2)).comp
            continuous_fst
        have hsin_ne2 : ∀ q : ℝ × UnitSphere (n + 1), (Real.sin (clamp q.1).1) ^ 2 ≠ 0 :=
          fun q => pow_ne_zero 2 (ne_of_gt (Real.sin_pos_of_pos_of_lt_pi
            (lt_of_lt_of_le hε0 (clamp q.1).2.1) (by linarith [(clamp q.1).2.2])))
        let Gev : ℝ × UnitSphere (n + 1) → ℝ := fun q =>
          ((Rev' ((clamp q.1).1, q.2)) ^ 2 +
            (2 * ((n + 2 : ℕ) : ℝ)) * ((Rev ((clamp q.1).1, q.2)) ^ 2 / (Real.sin (clamp q.1).1) ^ 2)) *
            (Real.sin (clamp q.1).1) ^ (n + 1)
        let God : ℝ × UnitSphere (n + 1) → ℝ := fun q =>
          ((Rod' ((clamp q.1).1, q.2)) ^ 2 +
            (3 * ((n + 3 : ℕ) : ℝ)) * ((Rod ((clamp q.1).1, q.2)) ^ 2 / (Real.sin (clamp q.1).1) ^ 2)) *
            (Real.sin (clamp q.1).1) ^ (n + 1)
        have hGev_c : Continuous Gev :=
          pcont_mul
            (pcont_add
              (pcont_sq (hRev'_c.comp (((continuous_subtype_val.comp (continuous_clampIcc hab)).comp
                continuous_fst).prodMk continuous_snd)))
              (pcont_const_mul _
                ((pcont_sq (hRev_c.comp (((continuous_subtype_val.comp (continuous_clampIcc hab)).comp
                  continuous_fst).prodMk continuous_snd))).div hsin_c2 hsin_ne2)))
            (((pcont_pow (Real.continuous_sin.comp (continuous_subtype_val.comp (continuous_clampIcc hab)))
              (n + 1))).comp continuous_fst)
        have hGod_c : Continuous God :=
          pcont_mul
            (pcont_add
              (pcont_sq (hRod'_c.comp (((continuous_subtype_val.comp (continuous_clampIcc hab)).comp
                continuous_fst).prodMk continuous_snd)))
              (pcont_const_mul _
                ((pcont_sq (hRod_c.comp (((continuous_subtype_val.comp (continuous_clampIcc hab)).comp
                  continuous_fst).prodMk continuous_snd))).div hsin_c2 hsin_ne2)))
            (((pcont_pow (Real.continuous_sin.comp (continuous_subtype_val.comp (continuous_clampIcc hab)))
              (n + 1))).comp continuous_fst)
        let midEv : ℝ → ℝ := fun φ => I.eval (fun ω => Gev (φ, ω)) (pcont_prod_slice_left hGev_c φ)
        let midOd : ℝ → ℝ := fun φ => I.eval (fun ω => God (φ, ω)) (pcont_prod_slice_left hGod_c φ)
        have hmidEv_c : Continuous midEv := I.continuous_param (F := Gev) hGev_c
        have hmidOd_c : Continuous midOd := I.continuous_param (F := God) hGod_c
        -- Pointwise on [ε, π - ε], apply sphere_int_even_odd_grad_split + sphere_poincare_second n + ih:
        have hlow_le_Ψ :
            (V / ((n + 2 : ℕ) : ℝ)) * (∑ a : Fin (n + 2), cInt ε (Real.pi - ε) (E₁ a)) +
              cInt ε (Real.pi - ε) midEv + cInt ε (Real.pi - ε) midOd ≤
            cInt ε (Real.pi - ε) Ψ₁R := by
          have hsum_E₁_c : ContinuousOn (fun φ => ∑ a : Fin (n + 2), E₁ a φ) (Set.Icc ε (Real.pi - ε)) :=
            continuousOn_finsetSum Finset.univ (fun a _ => hE₁_c a)
          have hcomb_c : ContinuousOn
              (fun φ => (V / ((n + 2 : ℕ) : ℝ)) * (∑ a : Fin (n + 2), E₁ a φ) + midEv φ + midOd φ)
              (Set.Icc ε (Real.pi - ε)) :=
            contOn_pt_add (contOn_pt_add (contOn_pt_const_mul _ hsum_E₁_c) hmidEv_c.continuousOn)
              hmidOd_c.continuousOn
          have hint_eq :
              cInt ε (Real.pi - ε)
                (fun φ => (V / ((n + 2 : ℕ) : ℝ)) * (∑ a : Fin (n + 2), E₁ a φ) + midEv φ + midOd φ) =
              (V / ((n + 2 : ℕ) : ℝ)) * (∑ a : Fin (n + 2), cInt ε (Real.pi - ε) (E₁ a)) +
                cInt ε (Real.pi - ε) midEv + cInt ε (Real.pi - ε) midOd := by
            rw [cInt_add hab
                (contOn_pt_add (contOn_pt_const_mul _ hsum_E₁_c) hmidEv_c.continuousOn)
                hmidOd_c.continuousOn,
              cInt_add hab (contOn_pt_const_mul _ hsum_E₁_c) hmidEv_c.continuousOn,
              cInt_const_mul hab _ hsum_E₁_c,
              cInt_finset_sum Finset.univ hab (fun a _ => hE₁_c a)]
          rw [← hint_eq]
          refine cInt_mono hab hcomb_c hΨ₁R_c.continuousOn (fun φ hφ => ?_)
          have hs_pos := hsin_pos φ hφ
          have hs2_pos : 0 < (Real.sin φ) ^ 2 := pow_pos hs_pos 2
          obtain ⟨hUφ_open, hUφ_sub, hRφ_p, hRφ_mean, hRφ_orth, hΨ_eq⟩ := hSlice φ hs_pos
          dsimp only [Ψ₁R]; rw [hΨ_eq]
          have hsplit_r' := hR'_l2_split φ
          dsimp only [I, R'] at hsplit_r'
          rw [hsplit_r']
          -- Construct symmetric open neighborhood Uφ_sym = Uφ ∩ (-Uφ) of UnitSphere (n + 1):
          let Uφ : Set (Fin (n + 2) → ℝ) := (suspAffineMap n φ) ⁻¹' U
          let negVec : (Fin (n + 2) → ℝ) → (Fin (n + 2) → ℝ) := fun z i => -z i
          have hnegVec_c : Continuous negVec := continuous_pi (fun i => (continuous_apply i).neg)
          let Uφ_sym : Set (Fin (n + 2) → ℝ) := Uφ ∩ (negVec ⁻¹' Uφ)
          have hUsym_open : IsOpen Uφ_sym := hUφ_open.inter (hUφ_open.preimage hnegVec_c)
          have hUsym_sub : ∀ ω : UnitSphere (n + 1), ω.1 ∈ Uφ_sym :=
            fun ω => ⟨hUφ_sub ω, hUφ_sub (unitSphereAntipode ω)⟩
          let Rφ := suspSliceRem n F hFs φ
          let dRφ := suspSliceRemGrad n F dF hFs φ
          have hRφ_sym : HasContPartialsOn Uφ_sym Rφ dRφ :=
            hRφ_p.mono Set.inter_subset_left
          -- Negated function Rφ_neg(z) = Rφ(-z) via comp_affine:
          let M_neg : Fin (n + 2) → Fin (n + 2) → ℝ :=
            fun a b => if a = b then (-1 : ℝ) else 0
          have hneg_eq : ∀ z : Fin (n + 2) → ℝ,
              (fun a => (0 : ℝ) + ∑ b : Fin (n + 2), M_neg a b * z b) = negVec z := by
            intro z; funext a; simp only [zero_add, M_neg, negVec]
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
            have hoff : ∑ b ∈ Finset.univ.erase a, (if a = b then (-1 : ℝ) else 0) * z b = 0 :=
              Finset.sum_eq_zero (fun b hb => by simp [Ne.symm (Finset.ne_of_mem_erase hb)])
            rw [hoff, add_zero]; simp
          have hRφ_neg0 := hRφ_p.comp_affine (V := Uφ_sym) (fun _ => 0) M_neg
            (fun z hz => by rw [hneg_eq z]; exact hz.2)
          have hRφ_neg : HasContPartialsOn Uφ_sym (fun z => Rφ (negVec z))
              (fun z a => -dRφ (negVec z) a) := by
            have hfn : (fun z : Fin (n + 2) → ℝ =>
                Rφ (fun a => (0 : ℝ) + ∑ b, M_neg a b * z b)) = (fun z => Rφ (negVec z)) := by
              funext z; rw [hneg_eq z]
            rw [hfn] at hRφ_neg0
            refine hRφ_neg0.congr_grad (fun z _ a => ?_)
            rw [hneg_eq z]
            dsimp [M_neg]
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
            have hoff : ∑ b ∈ Finset.univ.erase a,
                dRφ (negVec z) b * (if b = a then (-1 : ℝ) else 0) = 0 :=
              Finset.sum_eq_zero (fun b hb => by simp [Finset.ne_of_mem_erase hb])
            rw [hoff, add_zero]; simp; rfl
          let Rφ_ev : (Fin (n + 2) → ℝ) → ℝ := fun z => (1 / 2) * (Rφ z + Rφ (negVec z))
          let dRφ_ev : (Fin (n + 2) → ℝ) → Fin (n + 2) → ℝ :=
            fun z a => (1 / 2) * (dRφ z a + (-dRφ (negVec z) a))
          let Rφ_od : (Fin (n + 2) → ℝ) → ℝ := fun z => (1 / 2) * (Rφ z - Rφ (negVec z))
          let dRφ_od : (Fin (n + 2) → ℝ) → Fin (n + 2) → ℝ :=
            fun z a => (1 / 2) * (dRφ z a - (-dRφ (negVec z) a))
          have hRφ_ev_p : HasContPartialsOn Uφ_sym Rφ_ev dRφ_ev :=
            (hRφ_sym.add hRφ_neg).const_mul (1 / 2)
          have hRφ_od_p : HasContPartialsOn Uφ_sym Rφ_od dRφ_od :=
            (hRφ_sym.sub hRφ_neg).const_mul (1 / 2)
          have hRc_s : Continuous (fun ω : UnitSphere (n + 1) => Rφ ω.1) :=
            (hRφ_sym.continuousOn_of_isOpen hUsym_open).comp_continuous
              (continuous_unitSphere_val (n + 1)) hUsym_sub
          have hRevc_s : Continuous (fun ω : UnitSphere (n + 1) => Rφ_ev ω.1) :=
            (hRφ_ev_p.continuousOn_of_isOpen hUsym_open).comp_continuous
              (continuous_unitSphere_val (n + 1)) hUsym_sub
          have hRodc_s : Continuous (fun ω : UnitSphere (n + 1) => Rφ_od ω.1) :=
            (hRφ_od_p.continuousOn_of_isOpen hUsym_open).comp_continuous
              (continuous_unitSphere_val (n + 1)) hUsym_sub
          have hRc_anti : Continuous (fun ω : UnitSphere (n + 1) => Rφ (unitSphereAntipode ω).1) :=
            hRc_s.comp (continuous_unitSphereAntipode (n + 1))
          have hneg_neg : ∀ z : Fin (n + 2) → ℝ, negVec (negVec z) = z := by
            intro z; funext i; dsimp [negVec]; ring
          have hgrad_split := (sphere_int_even_odd_grad_split n hUsym_sub hRc_s hRevc_s hRodc_s
            hRφ_sym hRφ_ev_p hRφ_od_p
            (fun ω => by dsimp [Rφ_ev, Rφ_od]; ring)
            (fun ω j => by dsimp [dRφ_ev, dRφ_od]; ring)
            (fun ω => by
              change (1 / 2) * (Rφ (negVec ω.1) + Rφ (negVec (negVec ω.1))) = _
              rw [hneg_neg]; dsimp [Rφ_ev]; ring)
            (fun ω => by
              change (1 / 2) * (Rφ (negVec ω.1) - Rφ (negVec (negVec ω.1))) = _
              rw [hneg_neg]; dsimp [Rφ_od]; ring)
            (fun ω j => by
              change (1 / 2) * (dRφ (negVec ω.1) j + (-dRφ (negVec (negVec ω.1)) j)) = _
              rw [hneg_neg]; dsimp [dRφ_ev]; ring)
            (fun ω j => by
              change (1 / 2) * (dRφ (negVec ω.1) j - (-dRφ (negVec (negVec ω.1)) j)) = _
              rw [hneg_neg]; dsimp [dRφ_od]; ring)).2
          -- Orthogonality of Rφ_ev (to 1 and ω_a) and Rφ_od (to ω_a):
          have hRev_mean : I.eval (fun ω => Rφ_ev ω.1) hRevc_s = 0 := by
            have hanti_R : I.eval (fun ω => Rφ (unitSphereAntipode ω).1) hRc_anti = 0 := by
              rw [sphere_int_antipodal_inv n (fun ω => Rφ ω.1) hRc_s]
              exact hRφ_mean
            have hpt_ev : ∀ ω : UnitSphere (n + 1),
                Rφ_ev ω.1 = (1 / 2) * (Rφ ω.1 + Rφ (unitSphereAntipode ω).1) := fun _ => rfl
            rw [I.eval_congr _ (pcont_const_mul (1 / 2) (pcont_add hRc_s hRc_anti)) hpt_ev,
              I.map_const_mul (1 / 2) _ (pcont_add hRc_s hRc_anti),
              I.map_add _ _ hRc_s hRc_anti,
              hanti_R]
            have hdef_m : I.eval (fun ω => Rφ ω.1) hRc_s =
                I.eval (fun ω => Rφ ω.1)
                  ((hRφ_p.continuousOn_of_isOpen hUφ_open).comp_continuous
                    (continuous_unitSphere_val (n + 1)) hUφ_sub) := rfl
            rw [hdef_m, hRφ_mean]; ring
          have hRev_orth : ∀ a : Fin (n + 2),
              I.eval (fun ω => ω.1 a * Rφ_ev ω.1)
                (pcont_mul (continuous_unitSphere_coord (n + 1) a) hRevc_s) = 0 :=
            fun a => sphere_int_eq_zero_of_odd n _
              (pcont_mul (continuous_unitSphere_coord (n + 1) a) hRevc_s)
              (fun ω => by
                change (-ω.1 a) * ((1 / 2) * (Rφ (negVec ω.1) + Rφ (negVec (negVec ω.1)))) = _
                rw [hneg_neg]; dsimp [Rφ_ev]; ring)
          have hRod_odd : ∀ ω : UnitSphere (n + 1),
              Rφ_od (unitSphereAntipode ω).1 = -Rφ_od ω.1 := by
            intro ω
            change (1 / 2) * (Rφ (negVec ω.1) - Rφ (negVec (negVec ω.1))) = _
            rw [hneg_neg]; dsimp [Rφ_od]; ring
          have hRod_orth : ∀ a : Fin (n + 2),
              I.eval (fun ω => ω.1 a * Rφ_od ω.1)
                (pcont_mul (continuous_unitSphere_coord (n + 1) a) hRodc_s) = 0 := by
            intro a
            have hca_ev := pcont_mul (continuous_unitSphere_coord (n + 1) a) hRevc_s
            have hca_od := pcont_mul (continuous_unitSphere_coord (n + 1) a) hRodc_s
            have hpt_a : ∀ ω : UnitSphere (n + 1),
                ω.1 a * Rφ ω.1 = ω.1 a * Rφ_ev ω.1 + ω.1 a * Rφ_od ω.1 := by
              intro ω; dsimp [Rφ_ev, Rφ_od]; ring
            have hsum_a : I.eval (fun ω => ω.1 a * Rφ ω.1)
                (pcont_mul (continuous_unitSphere_coord (n + 1) a) hRc_s) =
              I.eval (fun ω => ω.1 a * Rφ_ev ω.1) hca_ev +
                I.eval (fun ω => ω.1 a * Rφ_od ω.1) hca_od := by
              rw [I.eval_congr _ (pcont_add hca_ev hca_od) hpt_a, I.map_add _ _ hca_ev hca_od]
            have h0_a : I.eval (fun ω => ω.1 a * Rφ ω.1)
                (pcont_mul (continuous_unitSphere_coord (n + 1) a) hRc_s) = 0 := hRφ_orth a
            rw [h0_a, hRev_orth a, zero_add] at hsum_a
            exact hsum_a.symm
          -- Apply sphere_poincare_second n to Rφ_ev and ih (sphere_poincare_third_odd n) to Rφ_od:
          have hsec_ev := sphere_poincare_second n hUsym_open hUsym_sub hRφ_ev_p hRev_mean hRev_orth
          have hih_od := ih hUsym_open hUsym_sub hRφ_od_p hRod_odd hRod_orth
          -- Rewrite midEv φ and midOd φ and compare!
          have hmidEv_eq :
              midEv φ = (Real.sin φ) ^ (n + 1) *
                (I.eval (fun ω => (Rev' (φ, ω)) ^ 2) (pcont_sq (pcont_prod_slice_left hRev'_c φ)) +
                  (1 / (Real.sin φ) ^ 2) *
                    ((2 * ((n + 2 : ℕ) : ℝ)) *
                      I.eval (fun ω => (Rφ_ev ω.1) ^ 2) (pcont_sq hRevc_s))) := by
            dsimp [midEv, Gev, clamp]
            have hcA := pcont_sq (pcont_prod_slice_left hRev'_c φ)
            have hcB := pcont_sq (pcont_prod_slice_left hRev_c φ)
            have hpt : ∀ ω : UnitSphere (n + 1),
                ((Rev' ((clampIcc hab φ).1, ω)) ^ 2 +
                  (2 * ((n + 2 : ℕ) : ℝ)) *
                    ((Rev ((clampIcc hab φ).1, ω)) ^ 2 / (Real.sin (clampIcc hab φ).1) ^ 2)) *
                  (Real.sin (clampIcc hab φ).1) ^ (n + 1) =
                (Real.sin φ) ^ (n + 1) * ((Rev' (φ, ω)) ^ 2 +
                  ((2 * ((n + 2 : ℕ) : ℝ)) / (Real.sin φ) ^ 2) * (Rev (φ, ω)) ^ 2) := by
              intro ω; rw [clampIcc_eq_of_mem hab hφ]; ring
            rw [I.eval_congr _ (pcont_const_mul _ (pcont_add hcA (pcont_const_mul _ hcB))) hpt,
              I.map_const_mul _ _ (pcont_add hcA (pcont_const_mul _ hcB)),
              I.map_add _ _ hcA (pcont_const_mul _ hcB),
              I.map_const_mul _ _ hcB]
            have hdef_ev : I.eval (fun ω => (Rev (φ, ω)) ^ 2) hcB =
                I.eval (fun ω => (Rφ_ev ω.1) ^ 2) (pcont_sq hRevc_s) := rfl
            rw [hdef_ev]; ring
          have hmidOd_eq :
              midOd φ = (Real.sin φ) ^ (n + 1) *
                (I.eval (fun ω => (Rod' (φ, ω)) ^ 2) (pcont_sq (pcont_prod_slice_left hRod'_c φ)) +
                  (1 / (Real.sin φ) ^ 2) *
                    ((3 * ((n + 3 : ℕ) : ℝ)) *
                      I.eval (fun ω => (Rφ_od ω.1) ^ 2) (pcont_sq hRodc_s))) := by
            dsimp [midOd, God, clamp]
            have hcA := pcont_sq (pcont_prod_slice_left hRod'_c φ)
            have hcB := pcont_sq (pcont_prod_slice_left hRod_c φ)
            have hpt : ∀ ω : UnitSphere (n + 1),
                ((Rod' ((clampIcc hab φ).1, ω)) ^ 2 +
                  (3 * ((n + 3 : ℕ) : ℝ)) *
                    ((Rod ((clampIcc hab φ).1, ω)) ^ 2 / (Real.sin (clampIcc hab φ).1) ^ 2)) *
                  (Real.sin (clampIcc hab φ).1) ^ (n + 1) =
                (Real.sin φ) ^ (n + 1) * ((Rod' (φ, ω)) ^ 2 +
                  ((3 * ((n + 3 : ℕ) : ℝ)) / (Real.sin φ) ^ 2) * (Rod (φ, ω)) ^ 2) := by
              intro ω; rw [clampIcc_eq_of_mem hab hφ]; ring
            rw [I.eval_congr _ (pcont_const_mul _ (pcont_add hcA (pcont_const_mul _ hcB))) hpt,
              I.map_const_mul _ _ (pcont_add hcA (pcont_const_mul _ hcB)),
              I.map_add _ _ hcA (pcont_const_mul _ hcB),
              I.map_const_mul _ _ hcB]
            have hdef_od : I.eval (fun ω => (Rod (φ, ω)) ^ 2) hcB =
                I.eval (fun ω => (Rφ_od ω.1) ^ 2) (pcont_sq hRodc_s) := rfl
            rw [hdef_od]; ring
          have hsum_mid :
              midEv φ + midOd φ =
                (Real.sin φ) ^ (n + 1) *
                  (((sphereRiemannianIntegral n).eval (fun ω => (Rev' (φ, ω)) ^ 2)
                      (pcont_sq (pcont_prod_slice_left hRev'_c φ)) +
                    (sphereRiemannianIntegral n).eval (fun ω => (Rod' (φ, ω)) ^ 2)
                      (pcont_sq (pcont_prod_slice_left hRod'_c φ))) +
                   (1 / (Real.sin φ) ^ 2) *
                     ((2 * ((n + 2 : ℕ) : ℝ)) *
                        (sphereRiemannianIntegral n).eval (fun ω => (Rφ_ev ω.1) ^ 2) (pcont_sq hRevc_s) +
                      (3 * ((n + 3 : ℕ) : ℝ)) *
                        (sphereRiemannianIntegral n).eval (fun ω => (Rφ_od ω.1) ^ 2) (pcont_sq hRodc_s))) := by
            rw [hmidEv_eq, hmidOd_eq]; dsimp only [I]; ring
          have hdef_g :
              (sphereRiemannianIntegral n).eval
                (fun ω => unitSphereGradNormSq (suspSliceRemGrad n F dF hFs φ) ω.1)
                (continuous_unitSphereGradNormSq hUφ_sub hRφ_p) =
              (sphereRiemannianIntegral n).eval (fun ω => unitSphereGradNormSq dRφ ω.1)
                (continuous_unitSphereGradNormSq hUsym_sub hRφ_sym) := rfl
          rw [add_assoc, hsum_mid, hdef_g, hgrad_split]
          exact add_le_add_right
            (mul_le_mul_of_nonneg_left
              (add_le_add_right
                (mul_le_mul_of_nonneg_left (add_le_add hsec_ev hih_od)
                  (le_of_lt (one_div_pos.mpr hs2_pos))) _)
              (pow_nonneg (le_of_lt hs_pos) (n + 1))) _
        -- Bound each l = 1 mode E₁ a via darboux_step_Icc (k = 1) + poincare_1d_quot_sin_rung2_Icc:
        have hE₁_low : ∀ a : Fin (n + 2),
            (3 * ((n + 4 : ℕ) : ℝ)) *
              cInt ε (Real.pi - ε) (fun φ => (f₁ a φ) ^ 2 * (Real.sin φ) ^ (n + 1)) -
              ((8 + 640 * ((n + 6 : ℕ) : ℝ) ^ 3) * Mf ^ 2) * Real.sin ε ≤
            cInt ε (Real.pi - ε) (E₁ a) := by
          intro a
          obtain ⟨hf₁c, hf₁'c, hdf₁, hf₁0, hf₁pi⟩ := hf₁_all a
          have hmean_a := suspCoordMode_orth_sin_of_coord_succ n hU hsub hF a (horth a.succ)
          have hd_a := darboux_step_Icc hε0 hε1 n 0 hf₁c hf₁'c hdf₁ hf₁0 hf₁pi hMf_nn (hf₁'_bnd a)
          have hq_a := poincare_1d_quot_sin_rung2_Icc hε0 hε1 n hf₁c hf₁'c hdf₁ hf₁0 hf₁pi
            (hf₁_even a) hmean_a hMf_nn (hf₁'_bnd a)
          dsimp only at hd_a hq_a
          have hq_congr :
              cInt ε (Real.pi - ε)
                (fun φ => ((f₁' a φ * Real.sin φ - (((0 + 1 : ℕ) : ℝ)) * f₁ a φ * Real.cos φ) /
                  (Real.sin φ) ^ (0 + 1 + 1)) ^ 2 * (Real.sin φ) ^ (n + 1 + 2 * (0 + 1))) =
              cInt ε (Real.pi - ε)
                (fun φ => ((f₁' a φ * Real.sin φ - f₁ a φ * Real.cos φ) /
                  (Real.sin φ) ^ 2) ^ 2 * (Real.sin φ) ^ (n + 3)) := by
            refine cInt_congr hab (fun φ _ => ?_)
            have h1 : n + 1 + 2 * (0 + 1) = n + 3 := rfl
            have h2 : 0 + 1 + 1 = 2 := rfl
            rw [h1, h2]; push_cast; ring
          have hE_congr :
              cInt ε (Real.pi - ε)
                (fun φ => ((f₁' a φ) ^ 2 +
                  (((0 + 1) * (n + 1 + (0 + 1) - 1) : ℕ) : ℝ) * ((f₁ a φ) ^ 2 / (Real.sin φ) ^ 2)) *
                  (Real.sin φ) ^ (n + 1)) =
              cInt ε (Real.pi - ε) (E₁ a) := by
            refine cInt_congr hab (fun φ _ => ?_)
            dsimp [E₁]; rw [Nat.one_mul]
          have hc1 : (((0 + 1) * (n + 1 + (0 + 1)) : ℕ) : ℝ) = ((n + 2 : ℕ) : ℝ) := by
            rw [Nat.one_mul]
          have h8 : (8 * (((0 + 1 : ℕ) : ℝ)) * Mf ^ 2) * Real.sin ε = (8 * Mf ^ 2) * Real.sin ε := by
            push_cast; ring
          rw [hq_congr, hE_congr, hc1, h8] at hd_a
          set Ia := cInt ε (Real.pi - ε) (fun φ => (f₁ a φ) ^ 2 * (Real.sin φ) ^ (n + 1))
          have hsum_iq : ((n + 2 : ℕ) : ℝ) * Ia + (2 * ((n + 5 : ℕ) : ℝ)) * Ia =
              (3 * ((n + 4 : ℕ) : ℝ)) * Ia := by push_cast; ring
          have herr_a : (8 * Mf ^ 2) * Real.sin ε + (640 * ((n + 6 : ℕ) : ℝ) ^ 3 * Mf ^ 2) * Real.sin ε =
              ((8 + 640 * ((n + 6 : ℕ) : ℝ) ^ 3) * Mf ^ 2) * Real.sin ε := by ring
          linarith only [hd_a, hq_a, hsum_iq, herr_a]
        have hsum_E₁_low :
            (V / ((n + 2 : ℕ) : ℝ)) *
              ((3 * ((n + 4 : ℕ) : ℝ)) *
                (∑ a : Fin (n + 2),
                  cInt ε (Real.pi - ε) (fun φ => (f₁ a φ) ^ 2 * (Real.sin φ) ^ (n + 1)))) -
              (V * ((8 + 640 * ((n + 6 : ℕ) : ℝ) ^ 3) * Mf ^ 2)) * Real.sin ε ≤
            (V / ((n + 2 : ℕ) : ℝ)) * (∑ a : Fin (n + 2), cInt ε (Real.pi - ε) (E₁ a)) := by
          have hfin := Finset.sum_le_sum (s := Finset.univ) (fun a _ => hE₁_low a)
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul] at hfin
          have hmul := mul_le_mul_of_nonneg_left hfin (by positivity : 0 ≤ V / ((n + 2 : ℕ) : ℝ))
          have hn2_ne : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
          have herr_v :
              (V / ((n + 2 : ℕ) : ℝ)) *
                (((n + 2 : ℕ) : ℝ) * (((8 + 640 * ((n + 6 : ℕ) : ℝ) ^ 3) * Mf ^ 2) * Real.sin ε)) =
              (V * ((8 + 640 * ((n + 6 : ℕ) : ℝ) ^ 3) * Mf ^ 2)) * Real.sin ε := by
            field_simp [hn2_ne]
          linarith
        -- Bound midEv via I.cInt_comm + darboux_step_Icc (k = 2) + poincare_1d_quot_sin_sq_rung1_Icc:
        let Hev : ℝ × UnitSphere (n + 1) → ℝ := fun q => (Rev q) ^ 2 * (Real.sin q.1) ^ (n + 1)
        let Hod : ℝ × UnitSphere (n + 1) → ℝ := fun q => (Rod q) ^ 2 * (Real.sin q.1) ^ (n + 1)
        have hHev_c : Continuous Hev :=
          pcont_mul (pcont_sq hRev_c) ((pcont_pow Real.continuous_sin (n + 1)).comp continuous_fst)
        have hHod_c : Continuous Hod :=
          pcont_mul (pcont_sq hRod_c) ((pcont_pow Real.continuous_sin (n + 1)).comp continuous_fst)
        have hcomm_Gev :
            cInt ε (Real.pi - ε) midEv =
              I.eval (fun ω => cInt ε (Real.pi - ε) (fun φ => Gev (φ, ω)))
                (cInt_continuous_param hab (F := Gev) hGev_c) :=
          (I.cInt_comm hab hGev_c).symm
        have hcomm_God :
            cInt ε (Real.pi - ε) midOd =
              I.eval (fun ω => cInt ε (Real.pi - ε) (fun φ => God (φ, ω)))
                (cInt_continuous_param hab (F := God) hGod_c) :=
          (I.cInt_comm hab hGod_c).symm
        have hpt_ev_ω : ∀ ω : UnitSphere (n + 1),
            (3 * ((n + 4 : ℕ) : ℝ)) * cInt ε (Real.pi - ε) (fun φ => Hev (φ, ω)) -
              ((16 + 64 * ((n + 6 : ℕ) : ℝ) ^ 2) * MR ^ 2) * Real.sin ε ≤
            cInt ε (Real.pi - ε) (fun φ => Gev (φ, ω)) := by
          intro ω
          have hu_c := pcont_prod_slice_right hRev_c ω
          have hu'_c := pcont_prod_slice_right hRev'_c ω
          have hmean_ev : cInt 0 Real.pi (fun φ => Rev (φ, ω) * (Real.sin φ) ^ (n + 3)) = 0 :=
            cInt_zero_pi_eq_zero_of_odd_pi
              (pcont_mul hu_c (pcont_pow Real.continuous_sin (n + 3)))
              (fun φ => by rw [hRev_phi_odd φ ω, Real.sin_pi_sub]; ring)
          have hd_ev := darboux_step_Icc hε0 hε1 n 1 hu_c hu'_c
            (fun φ => hdRev φ ω) (hRev_0 ω) (hRev_pi ω) hMR_nn (fun φ hφ => hRev'_bnd φ hφ ω)
          have hq_ev := poincare_1d_quot_sin_sq_rung1_Icc hε0 hε1 n hu_c hu'_c
            (fun φ => hdRev φ ω) (hRev_0 ω) (hRev_pi ω) hmean_ev hMR_nn
            (fun φ hφ => hRev'_bnd φ hφ ω)
          dsimp only at hd_ev hq_ev
          have hq_congr :
              cInt ε (Real.pi - ε)
                (fun φ => ((Rev' (φ, ω) * Real.sin φ - (((1 + 1 : ℕ) : ℝ)) * Rev (φ, ω) * Real.cos φ) /
                  (Real.sin φ) ^ (1 + 1 + 1)) ^ 2 * (Real.sin φ) ^ (n + 1 + 2 * (1 + 1))) =
              cInt ε (Real.pi - ε)
                (fun φ => ((Rev' (φ, ω) * Real.sin φ - 2 * Rev (φ, ω) * Real.cos φ) /
                  (Real.sin φ) ^ 3) ^ 2 * (Real.sin φ) ^ (n + 5)) := by
            refine cInt_congr hab (fun φ _ => ?_)
            have h1 : n + 1 + 2 * (1 + 1) = n + 5 := rfl
            have h2 : 1 + 1 + 1 = 3 := rfl
            rw [h1, h2]; push_cast; ring
          have hGev_congr :
              cInt ε (Real.pi - ε)
                (fun φ => ((Rev' (φ, ω)) ^ 2 +
                  (((1 + 1) * (n + 1 + (1 + 1) - 1) : ℕ) : ℝ) *
                    ((Rev (φ, ω)) ^ 2 / (Real.sin φ) ^ 2)) * (Real.sin φ) ^ (n + 1)) =
              cInt ε (Real.pi - ε) (fun φ => Gev (φ, ω)) := by
            refine cInt_congr hab (fun φ hφ => ?_)
            dsimp [Gev, clamp]; rw [clampIcc_eq_of_mem hab hφ]; push_cast; ring
          have hcoef : (((1 + 1) * (n + 1 + (1 + 1)) : ℕ) : ℝ) = 2 * ((n + 3 : ℕ) : ℝ) := by
            have hnat : (1 + 1) * (n + 1 + (1 + 1)) = 2 * (n + 3) := by omega
            rw [hnat]; push_cast; ring
          have h16 : (8 * (((1 + 1 : ℕ) : ℝ)) * MR ^ 2) * Real.sin ε = (16 * MR ^ 2) * Real.sin ε := by
            push_cast; ring
          rw [hq_congr, hGev_congr, hcoef, h16] at hd_ev
          dsimp [Hev]
          set Iev := cInt ε (Real.pi - ε) (fun φ => (Rev (φ, ω)) ^ 2 * (Real.sin φ) ^ (n + 1))
          have hsum_iq : (2 * ((n + 3 : ℕ) : ℝ)) * Iev + ((n + 6 : ℕ) : ℝ) * Iev =
              (3 * ((n + 4 : ℕ) : ℝ)) * Iev := by push_cast; ring
          have herr_ev : (16 * MR ^ 2) * Real.sin ε + (64 * ((n + 6 : ℕ) : ℝ) ^ 2 * MR ^ 2) * Real.sin ε =
              ((16 + 64 * ((n + 6 : ℕ) : ℝ) ^ 2) * MR ^ 2) * Real.sin ε := by ring
          linarith only [hd_ev, hq_ev, hsum_iq, herr_ev]
        -- Bound midOd via I.cInt_comm + darboux_step_Icc (m₀ = n, k₀ = 2, k = 3):
        have hpt_od_ω : ∀ ω : UnitSphere (n + 1),
            (3 * ((n + 4 : ℕ) : ℝ)) * cInt ε (Real.pi - ε) (fun φ => Hod (φ, ω)) -
              (24 * MR ^ 2) * Real.sin ε ≤
            cInt ε (Real.pi - ε) (fun φ => God (φ, ω)) := by
          intro ω
          have hu_c := pcont_prod_slice_right hRod_c ω
          have hu'_c := pcont_prod_slice_right hRod'_c ω
          have hd_od := darboux_step_Icc hε0 hε1 n 2 hu_c hu'_c
            (fun φ => hdRod φ ω) (hRod_0 ω) (hRod_pi ω) hMR_nn (fun φ hφ => hRod'_bnd φ hφ ω)
          dsimp only at hd_od
          have hq'_nn : 0 ≤ cInt ε (Real.pi - ε)
              (fun φ =>
                (((Rod' (φ, ω) * Real.sin φ - (((2 + 1 : ℕ) : ℝ)) * Rod (φ, ω) * Real.cos φ) /
                  (Real.sin φ) ^ (2 + 1 + 1))) ^ 2 *
                (Real.sin φ) ^ (n + 1 + 2 * (2 + 1))) := by
            have hs4_ne : ∀ φ ∈ Set.Icc ε (Real.pi - ε), (Real.sin φ) ^ 4 ≠ 0 :=
              fun φ hφ => pow_ne_zero 4 (ne_of_gt (hsin_pos φ hφ))
            refine cInt_nonneg hab
              (contOn_pt_mul
                (contOn_pt_pow
                  ((contOn_pt_sub
                    (contOn_pt_mul hu'_c.continuousOn Real.continuous_sin.continuousOn)
                    (contOn_pt_mul (contOn_pt_const_mul _ hu_c.continuousOn)
                      Real.continuous_cos.continuousOn)).div
                    (contOn_pt_pow Real.continuous_sin.continuousOn 4) hs4_ne) 2)
                (contOn_pt_pow Real.continuous_sin.continuousOn (n + 7)))
              (fun φ hφ => mul_nonneg (sq_nonneg _)
                (pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hφ.1]) (by linarith [hφ.2])) _))
          have hGod_congr :
              cInt ε (Real.pi - ε)
                (fun φ => ((Rod' (φ, ω)) ^ 2 +
                  (((2 + 1) * (n + 1 + (2 + 1) - 1) : ℕ) : ℝ) *
                    ((Rod (φ, ω)) ^ 2 / (Real.sin φ) ^ 2)) * (Real.sin φ) ^ (n + 1)) =
              cInt ε (Real.pi - ε) (fun φ => God (φ, ω)) := by
            refine cInt_congr hab (fun φ hφ => ?_)
            dsimp [God, clamp]; rw [clampIcc_eq_of_mem hab hφ]; push_cast; ring
          have hcoef : (((2 + 1) * (n + 1 + (2 + 1)) : ℕ) : ℝ) = 3 * ((n + 4 : ℕ) : ℝ) := by
            have hnat : (2 + 1) * (n + 1 + (2 + 1)) = 3 * (n + 4) := by omega
            rw [hnat]; push_cast; ring
          have h24 : (8 * (((2 + 1 : ℕ) : ℝ)) * MR ^ 2) * Real.sin ε = (24 * MR ^ 2) * Real.sin ε := by
            push_cast; ring
          rw [hGod_congr, hcoef, h24] at hd_od
          dsimp [Hod]; linarith only [hd_od, hq'_nn]
        -- Integrate hpt_ev_ω and hpt_od_ω over ω ∈ UnitSphere (n + 1):
        have hint_ev := I.mono
          (pcont_sub
            (pcont_const_mul (3 * ((n + 4 : ℕ) : ℝ)) (cInt_continuous_param hab (F := Hev) hHev_c))
            (pcont_const (((16 + 64 * ((n + 6 : ℕ) : ℝ) ^ 2) * MR ^ 2) * Real.sin ε)))
          (cInt_continuous_param hab (F := Gev) hGev_c) hpt_ev_ω
        rw [I.map_sub _ _
            (pcont_const_mul (3 * ((n + 4 : ℕ) : ℝ)) (cInt_continuous_param hab (F := Hev) hHev_c))
            (pcont_const _),
          I.map_const_mul (3 * ((n + 4 : ℕ) : ℝ)) _ (cInt_continuous_param hab (F := Hev) hHev_c),
          I.eval_const (((16 + 64 * ((n + 6 : ℕ) : ℝ) ^ 2) * MR ^ 2) * Real.sin ε)] at hint_ev
        change _ - (((16 + 64 * ((n + 6 : ℕ) : ℝ) ^ 2) * MR ^ 2) * Real.sin ε) * V ≤ _ at hint_ev
        have hint_od := I.mono
          (pcont_sub
            (pcont_const_mul (3 * ((n + 4 : ℕ) : ℝ)) (cInt_continuous_param hab (F := Hod) hHod_c))
            (pcont_const ((24 * MR ^ 2) * Real.sin ε)))
          (cInt_continuous_param hab (F := God) hGod_c) hpt_od_ω
        rw [I.map_sub _ _
            (pcont_const_mul (3 * ((n + 4 : ℕ) : ℝ)) (cInt_continuous_param hab (F := Hod) hHod_c))
            (pcont_const _),
          I.map_const_mul (3 * ((n + 4 : ℕ) : ℝ)) _ (cInt_continuous_param hab (F := Hod) hHod_c),
          I.eval_const ((24 * MR ^ 2) * Real.sin ε)] at hint_od
        change _ - ((24 * MR ^ 2) * Real.sin ε) * V ≤ _ at hint_od
        -- Split cInt ε (π - ε) Φ₁R into l = 1 + Hev + Hod:
        have hΦ₁R_split_eps :
            cInt ε (Real.pi - ε) Φ₁R =
              (V / ((n + 2 : ℕ) : ℝ)) *
                (∑ a : Fin (n + 2),
                  cInt ε (Real.pi - ε) (fun φ => (f₁ a φ) ^ 2 * (Real.sin φ) ^ (n + 1))) +
              I.eval (fun ω => cInt ε (Real.pi - ε) (fun φ => Hev (φ, ω)))
                (cInt_continuous_param hab (F := Hev) hHev_c) +
              I.eval (fun ω => cInt ε (Real.pi - ε) (fun φ => Hod (φ, ω)))
                (cInt_continuous_param hab (F := Hod) hHod_c) := by
          have hc_f1 : ContinuousOn
              (fun φ => (V / ((n + 2 : ℕ) : ℝ)) * (∑ a : Fin (n + 2), (f₁ a φ) ^ 2) * (Real.sin φ) ^ (n + 1))
              (Set.Icc ε (Real.pi - ε)) :=
            (pcont_mul
              (pcont_const_mul _ (continuous_finsetSum Finset.univ (fun a _ => pcont_sq (hf₁_all a).1)))
              (pcont_pow Real.continuous_sin (n + 1))).continuousOn
          have hc_rev : ContinuousOn
              (fun φ => (Real.sin φ) ^ (n + 1) *
                I.eval (fun ω => (Rev (φ, ω)) ^ 2) (pcont_sq (pcont_prod_slice_left hRev_c φ)))
              (Set.Icc ε (Real.pi - ε)) :=
            (pcont_mul (pcont_pow Real.continuous_sin (n + 1))
              (I.continuous_param (F := fun q => (Rev q) ^ 2) (pcont_sq hRev_c))).continuousOn
          have hc_rod : ContinuousOn
              (fun φ => (Real.sin φ) ^ (n + 1) *
                I.eval (fun ω => (Rod (φ, ω)) ^ 2) (pcont_sq (pcont_prod_slice_left hRod_c φ)))
              (Set.Icc ε (Real.pi - ε)) :=
            (pcont_mul (pcont_pow Real.continuous_sin (n + 1))
              (I.continuous_param (F := fun q => (Rod q) ^ 2) (pcont_sq hRod_c))).continuousOn
          have hpt_split : ∀ φ : ℝ,
              Φ₁R φ =
                ((V / ((n + 2 : ℕ) : ℝ)) * (∑ a : Fin (n + 2), (f₁ a φ) ^ 2) * (Real.sin φ) ^ (n + 1) +
                  (Real.sin φ) ^ (n + 1) *
                    I.eval (fun ω => (Rev (φ, ω)) ^ 2) (pcont_sq (pcont_prod_slice_left hRev_c φ))) +
                (Real.sin φ) ^ (n + 1) *
                  I.eval (fun ω => (Rod (φ, ω)) ^ 2) (pcont_sq (pcont_prod_slice_left hRod_c φ)) := by
            intro φ; dsimp [Φ₁R, suspPhi1R]; rw [hR_l2_split φ]; ring
          rw [cInt_congr hab (fun φ _ => hpt_split φ),
            cInt_add hab (contOn_pt_add hc_f1 hc_rev) hc_rod,
            cInt_add hab hc_f1 hc_rev]
          congr 1
          · congr 1
            · have hpt_f1 : ∀ φ : ℝ,
                  (V / ((n + 2 : ℕ) : ℝ)) * (∑ a : Fin (n + 2), (f₁ a φ) ^ 2) * (Real.sin φ) ^ (n + 1) =
                  (V / ((n + 2 : ℕ) : ℝ)) *
                    (∑ a : Fin (n + 2), (f₁ a φ) ^ 2 * (Real.sin φ) ^ (n + 1)) := by
                intro φ; rw [mul_assoc, Finset.sum_mul]
              have hc_sum1 : ContinuousOn
                  (fun φ => ∑ a : Fin (n + 2), (f₁ a φ) ^ 2 * (Real.sin φ) ^ (n + 1))
                  (Set.Icc ε (Real.pi - ε)) :=
                continuousOn_finsetSum Finset.univ (fun a _ =>
                  (pcont_mul (pcont_sq (hf₁_all a).1) (pcont_pow Real.continuous_sin (n + 1))).continuousOn)
              rw [cInt_congr hab (fun φ _ => hpt_f1 φ),
                cInt_const_mul hab _ hc_sum1,
                cInt_finset_sum Finset.univ hab (fun a _ =>
                  (pcont_mul (pcont_sq (hf₁_all a).1) (pcont_pow Real.continuous_sin (n + 1))).continuousOn)]
            · refine (cInt_congr hab (fun φ _ => ?_)).trans (I.cInt_comm hab hHev_c).symm
              have hrc := pcont_sq (pcont_prod_slice_left hRev_c φ)
              rw [← I.map_const_mul ((Real.sin φ) ^ (n + 1)) _ hrc]
              exact I.eval_congr (pcont_const_mul _ hrc) (pcont_prod_slice_left hHev_c φ)
                (fun _ => mul_comm _ _)
          · refine (cInt_congr hab (fun φ _ => ?_)).trans (I.cInt_comm hab hHod_c).symm
            have hrc := pcont_sq (pcont_prod_slice_left hRod_c φ)
            rw [← I.map_const_mul ((Real.sin φ) ^ (n + 1)) _ hrc]
            exact I.eval_congr (pcont_const_mul _ hrc) (pcont_prod_slice_left hHod_c φ)
              (fun _ => mul_comm _ _)
        rw [hΦ₁R_split_eps]
        rw [hcomm_Gev, hcomm_God] at hlow_le_Ψ
        have hCerr_eq : C_err * Real.sin ε =
            (V * ((8 + 640 * ((n + 6 : ℕ) : ℝ) ^ 3) * Mf ^ 2)) * Real.sin ε +
              (((16 + 64 * ((n + 6 : ℕ) : ℝ) ^ 2) * MR ^ 2) * Real.sin ε) * V +
              ((24 * MR ^ 2) * Real.sin ε) * V := by dsimp [C_err]; ring
        rw [hCerr_eq]
        linarith only [hlow_le_Ψ, hsum_E₁_low, hint_ev, hint_od]
      -- Assemble f₀ + Φ₁R on [0, π]:
      rw [hL2, hGrad]
      have hVf₀ := mul_le_mul_of_nonneg_left hr3_f₀ (le_of_lt hV_pos)
      have hcast : ((n + 1 + 3 : ℕ) : ℝ) = ((n + 4 : ℕ) : ℝ) := rfl
      rw [hcast] at hVf₀ ⊢
      linarith

end TruthMines.YauMinimalHypersurfaceEigenvalue
