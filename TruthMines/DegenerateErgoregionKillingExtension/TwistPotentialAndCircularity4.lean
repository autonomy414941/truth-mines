module

public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
public import TruthMines.DegenerateErgoregionKillingExtension.TwistAndErgosurface4

/-!
# Kostant Killing Identity, Killing Jet Uniqueness, Ernst Twist 1-Form, Global Twist Potential, and Circularity

Builds the four-dimensional pure-vacuum (`Ric(g) = 0`) Killing-twist and global Poincaré-potential
machinery on top of `TwistAndErgosurface4.lean`:

1. **4D Levi-Civita Tensor Algebra & Determinant Identities**:
   Alternating 4-index normalization, 4-factor and 3-factor determinant/inverse contractions,
   trace contraction `∑_τ (A^τ_α [τμcd] + …) = (tr A) [αμcd]`, `Equiv.Perm (Fin 4)` sign equivalence,
   and Jacobi's determinant derivative `∂_u (det M) = (det M) tr(M⁻¹ ∂_u M)`.
2. **Kostant Killing Second-Derivative Identity & Killing Jet Uniqueness (`(2.53)`–`(2.55)`)**:
   Lowered Riemann symmetries, `D_u F_{ab} = ∑_s R_{baus} X^s`, and Gronwall uniqueness of Killing
   vector fields on connected open domains from agreement of `(Z, DZ)` at a single point.
3. **Ernst Twist 1-Form `ω^X`, Vacuum Curl Vanishing, and Axis-Evaluated Papapetrou–Carter Circularity**:
   `∂_u ω^X_v = ∂_v ω^X_u` for every Killing field `X` on a 4D pure-vacuum domain, `(ℒ_Y ω^X)_v = 0`
   for every commuting Killing pair `[Y, X] = 0`, and vanishing of both Papapetrou–Carter 4-forms
   `SatisfiesPapapetrouCircularity4 T Z S.g U` across any connected open `U` containing an axis
   zero `Z(x_ax) = 0` (Radu `arXiv:2609.23872v3`, Lemma 3.1).
4. **Global Twist Potential `ψ` on `S.Ω₃` & Absence of Local Maxima on the Spatial Ergosurface**:
   Ergosurface orthogonality and norm equality `|ω^T|_g² = |d[g(T, T)]|_g² > 0`, global `C^∞`
   Poincaré integration across `exteriorBall3 S.r_in` via glued stereographic-radial half-space
   potentials, and absence of local maxima of `ψ` on `{q ∈ S.Q | g(T, T)(0, q) = 0}`.
-/

@[expose] public section

noncomputable section

open Filter Finset Matrix MeasureTheory Metric Set Topology
open scoped ContDiff Interval NNReal

namespace TruthMines.DegenerateErgoregionKillingExtension

/-! ### 1. Four-dimensional Levi-Civita symbol and determinant contractions -/

/-- Four-dimensional Levi-Civita symbol `[α β γ δ] ∈ {-1, 0, 1}` on `Fin 4`, defined by the
normalized Vandermonde product so permutation signs reduce algebraically by `ring`. -/
def leviCivita4 (α β γ δ : Fin 4) : ℝ :=
  (((β.1 : ℝ) - α.1) * ((γ.1 : ℝ) - α.1) * ((δ.1 : ℝ) - α.1) *
   ((γ.1 : ℝ) - β.1) * ((δ.1 : ℝ) - β.1) * ((δ.1 : ℝ) - γ.1)) / 12

lemma leviCivita4_swap12 (α β γ δ : Fin 4) :
    leviCivita4 β α γ δ = -leviCivita4 α β γ δ := by
  unfold leviCivita4; ring

lemma leviCivita4_swap23 (α β γ δ : Fin 4) :
    leviCivita4 α γ β δ = -leviCivita4 α β γ δ := by
  unfold leviCivita4; ring

lemma leviCivita4_swap34 (α β γ δ : Fin 4) :
    leviCivita4 α β δ γ = -leviCivita4 α β γ δ := by
  unfold leviCivita4; ring

@[simp] lemma leviCivita4_0123 : leviCivita4 0 1 2 3 = 1 := by
  norm_num [leviCivita4]

private lemma sum2_swap_args {α : Type*} [AddCommMonoid α] (f : Fin 4 → Fin 4 → α) :
    (∑ a : Fin 4, ∑ b : Fin 4, f a b) = ∑ a : Fin 4, ∑ b : Fin 4, f b a :=
  Finset.sum_comm

private lemma sum3_comm_first {α : Type*} [AddCommMonoid α]
    (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → α) :
    (∑ t : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, f t a b c) =
    ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ t : Fin 4, f t a b c := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_comm

private lemma sum4_comm_last_out {α : Type*} [AddCommMonoid α]
    (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → α) :
    (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, ∑ e : Fin 4, f a b c d e) =
    ∑ e : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, f a b c d e := by
  have h1 : ∀ a b c : Fin 4,
      (∑ d : Fin 4, ∑ e : Fin 4, f a b c d e) = ∑ e : Fin 4, ∑ d : Fin 4, f a b c d e :=
    fun _ _ _ => Finset.sum_comm
  simp_rw [h1]
  have h2 : ∀ a b : Fin 4,
      (∑ c : Fin 4, ∑ e : Fin 4, ∑ d : Fin 4, f a b c d e) =
      ∑ e : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, f a b c d e :=
    fun _ _ => Finset.sum_comm
  simp_rw [h2]
  have h3 : ∀ a : Fin 4,
      (∑ b : Fin 4, ∑ e : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, f a b c d e) =
      ∑ e : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, f a b c d e :=
    fun _ => Finset.sum_comm
  simp_rw [h3]
  exact Finset.sum_comm

/-- Any completely alternating 4-index function on `Fin 4` is a scalar multiple of `leviCivita4`. -/
lemma alt4_eq_leviCivita4_mul (A : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (h12 : ∀ a b c d, A b a c d = -A a b c d)
    (h23 : ∀ a b c d, A a c b d = -A a b c d)
    (h34 : ∀ a b c d, A a b d c = -A a b c d)
    (a b c d : Fin 4) :
    A a b c d = leviCivita4 a b c d * A 0 1 2 3 := by
  have hd12 : ∀ x c' d', A x x c' d' = 0 := fun x c' d' => by have := h12 x x c' d'; linarith
  have hd23 : ∀ a' x d', A a' x x d' = 0 := fun a' x d' => by have := h23 a' x x d'; linarith
  have hd34 : ∀ a' b' x, A a' b' x x = 0 := fun a' b' x => by have := h34 a' b' x x; linarith
  have s12_10 : ∀ c' d', A 1 0 c' d' = -A 0 1 c' d' := h12 0 1
  have s12_20 : ∀ c' d', A 2 0 c' d' = -A 0 2 c' d' := h12 0 2
  have s12_21 : ∀ c' d', A 2 1 c' d' = -A 1 2 c' d' := h12 1 2
  have s12_30 : ∀ c' d', A 3 0 c' d' = -A 0 3 c' d' := h12 0 3
  have s12_31 : ∀ c' d', A 3 1 c' d' = -A 1 3 c' d' := h12 1 3
  have s12_32 : ∀ c' d', A 3 2 c' d' = -A 2 3 c' d' := h12 2 3
  have s23_10 : ∀ a' d', A a' 1 0 d' = -A a' 0 1 d' := fun a' => h23 a' 0 1
  have s23_20 : ∀ a' d', A a' 2 0 d' = -A a' 0 2 d' := fun a' => h23 a' 0 2
  have s23_21 : ∀ a' d', A a' 2 1 d' = -A a' 1 2 d' := fun a' => h23 a' 1 2
  have s23_30 : ∀ a' d', A a' 3 0 d' = -A a' 0 3 d' := fun a' => h23 a' 0 3
  have s23_31 : ∀ a' d', A a' 3 1 d' = -A a' 1 3 d' := fun a' => h23 a' 1 3
  have s23_32 : ∀ a' d', A a' 3 2 d' = -A a' 2 3 d' := fun a' => h23 a' 2 3
  have s34_10 : ∀ a' b', A a' b' 1 0 = -A a' b' 0 1 := fun a' b' => h34 a' b' 0 1
  have s34_20 : ∀ a' b', A a' b' 2 0 = -A a' b' 0 2 := fun a' b' => h34 a' b' 0 2
  have s34_21 : ∀ a' b', A a' b' 2 1 = -A a' b' 1 2 := fun a' b' => h34 a' b' 1 2
  have s34_30 : ∀ a' b', A a' b' 3 0 = -A a' b' 0 3 := fun a' b' => h34 a' b' 0 3
  have s34_31 : ∀ a' b', A a' b' 3 1 = -A a' b' 1 3 := fun a' b' => h34 a' b' 1 3
  have s34_32 : ∀ a' b', A a' b' 3 2 = -A a' b' 2 3 := fun a' b' => h34 a' b' 2 3
  have hf0 : (⟨0, by decide⟩ : Fin 4) = 0 := rfl
  have hf1 : (⟨1, by decide⟩ : Fin 4) = 1 := rfl
  have hf2 : (⟨2, by decide⟩ : Fin 4) = 2 := rfl
  have hf3 : (⟨3, by decide⟩ : Fin 4) = 3 := rfl
  have hv3 : ((3 : Fin 4).1 : ℝ) = 3 := rfl
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp only [hf0, hf1, hf2, hf3] <;>
    simp only [hd12, hd23, hd34,
      s12_10, s12_20, s12_21, s12_30, s12_31, s12_32,
      s23_10, s23_20, s23_21, s23_30, s23_31, s23_32,
      s34_20, s34_21, s34_30, s34_31, s34_32,
      neg_neg, neg_zero, leviCivita4, Fin.val_zero, Fin.val_one, Fin.val_two, hv3] <;>
    norm_num

/-- Explicit 24-monomial expansion of `M.det` on `Fin 4`. -/
lemma det_fin4_expand (M : Matrix (Fin 4) (Fin 4) ℝ) :
    M.det =
      M 0 0 * (M 1 1 * M 2 2 * M 3 3 + M 1 2 * M 2 3 * M 3 1 + M 1 3 * M 2 1 * M 3 2 -
               M 1 3 * M 2 2 * M 3 1 - M 1 1 * M 2 3 * M 3 2 - M 1 2 * M 2 1 * M 3 3) -
      M 0 1 * (M 1 0 * M 2 2 * M 3 3 + M 1 2 * M 2 3 * M 3 0 + M 1 3 * M 2 0 * M 3 2 -
               M 1 3 * M 2 2 * M 3 0 - M 1 0 * M 2 3 * M 3 2 - M 1 2 * M 2 0 * M 3 3) +
      M 0 2 * (M 1 0 * M 2 1 * M 3 3 + M 1 1 * M 2 3 * M 3 0 + M 1 3 * M 2 0 * M 3 1 -
               M 1 3 * M 2 1 * M 3 0 - M 1 0 * M 2 3 * M 3 1 - M 1 1 * M 2 0 * M 3 3) -
      M 0 3 * (M 1 0 * M 2 1 * M 3 2 + M 1 1 * M 2 2 * M 3 0 + M 1 2 * M 2 0 * M 3 1 -
               M 1 2 * M 2 1 * M 3 0 - M 1 0 * M 2 2 * M 3 1 - M 1 1 * M 2 0 * M 3 2) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Fin.isValue, Fin.val_zero, pow_zero, one_mul, Matrix.det_fin_three,
    Matrix.submatrix_apply, Fin.succ_zero_eq_one, Fin.succAbove, Fin.lt_def,
    Fin.val_one, Fin.val_two]
  norm_num
  ring

/-- Four-factor Levi-Civita determinant identity:
`∑_{α,μ,c,δ} M_{vα} M_{qμ} M_{wc} M_{rδ} [α μ c δ] = [v q w r] det(M)`. -/
lemma sum_leviCivita4_mul_four_eq_det (M : Matrix (Fin 4) (Fin 4) ℝ) (v q w r : Fin 4) :
    (∑ α : Fin 4, ∑ μ : Fin 4, ∑ c : Fin 4, ∑ δ : Fin 4,
      M v α * M q μ * M w c * M r δ * leviCivita4 α μ c δ) =
    leviCivita4 v q w r * M.det := by
  let A : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ := fun v' q' w' r' =>
    ∑ α : Fin 4, ∑ μ : Fin 4, ∑ c : Fin 4, ∑ δ : Fin 4,
      M v' α * M q' μ * M w' c * M r' δ * leviCivita4 α μ c δ
  have h12 : ∀ a b c' d', A b a c' d' = -A a b c' d' := by
    intro a b c' d'
    dsimp [A]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun δ _ => ?_
    rw [leviCivita4_swap12 μ α c δ]
    ring
  have h23 : ∀ a b c' d', A a c' b d' = -A a b c' d' := by
    intro a b c' d'
    dsimp [A]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun δ _ => ?_
    rw [leviCivita4_swap23 α c μ δ]
    ring
  have h34 : ∀ a b c' d', A a b d' c' = -A a b c' d' := by
    intro a b c' d'
    dsimp [A]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun δ _ => ?_
    rw [leviCivita4_swap34 α μ δ c]
    ring
  have hA0123 : A 0 1 2 3 = M.det := by
    rw [det_fin4_expand M]
    dsimp [A]
    simp only [Fin.sum_univ_four, leviCivita4, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]
    norm_num
    ring
  change A v q w r = leviCivita4 v q w r * M.det
  rw [alt4_eq_leviCivita4_mul A h12 h23 h34 v q w r, hA0123]

/-- Three-factor Levi-Civita inverse-determinant identity:
`∑_{α,μ,δ} M_{vα} M_{qμ} M_{rδ} [α μ c δ] = -det(M) ∑_b [v q r b] (M⁻¹)_{cb}`. -/
lemma sum_leviCivita4_mul_three_eq_neg_det_inv
    {M : Matrix (Fin 4) (Fin 4) ℝ} (hu : IsUnit M.det) (v q r c : Fin 4) :
    (∑ α : Fin 4, ∑ μ : Fin 4, ∑ δ : Fin 4,
      M v α * M q μ * M r δ * leviCivita4 α μ c δ) =
    -M.det * ∑ b : Fin 4, leviCivita4 v q r b * M⁻¹ c b := by
  let L : Fin 4 → ℝ := fun c' =>
    ∑ α : Fin 4, ∑ μ : Fin 4, ∑ δ : Fin 4, M v α * M q μ * M r δ * leviCivita4 α μ c' δ
  let R : Fin 4 → ℝ := fun c' =>
    -M.det * ∑ b : Fin 4, leviCivita4 v q r b * M⁻¹ c' b
  have hmul : ∀ w : Fin 4, (∑ c' : Fin 4, M w c' * L c') = (∑ c' : Fin 4, M w c' * R c') := by
    intro w
    have hL : (∑ c' : Fin 4, M w c' * L c') = leviCivita4 v q w r * M.det := by
      rw [← sum_leviCivita4_mul_four_eq_det M v q w r]
      dsimp [L]
      simp only [Fin.sum_univ_four]
      ring
    have hMM : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hu
    have hentry : ∀ b : Fin 4, (∑ c' : Fin 4, M w c' * M⁻¹ c' b) = if w = b then 1 else 0 := by
      intro b
      have := congr_fun (congr_fun hMM w) b
      simpa [Matrix.mul_apply, Matrix.one_apply] using this
    have hR : (∑ c' : Fin 4, M w c' * R c') = -M.det * leviCivita4 v q r w := by
      dsimp [R]
      have hswap :
          (∑ c' : Fin 4, M w c' * (-M.det * ∑ b : Fin 4, leviCivita4 v q r b * M⁻¹ c' b)) =
          -M.det * ∑ b : Fin 4, leviCivita4 v q r b * (∑ c' : Fin 4, M w c' * M⁻¹ c' b) := by
        simp only [Fin.sum_univ_four]
        ring
      rw [hswap]
      simp_rw [hentry]
      simp
    rw [hL, hR, leviCivita4_swap34 v q r w]
    ring
  have hinvM : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hu
  have hinv_entry : ∀ c' : Fin 4,
      (∑ w : Fin 4, M⁻¹ c w * M w c') = if c = c' then 1 else 0 := by
    intro c'
    have := congr_fun (congr_fun hinvM c) c'
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  have hsumL : (∑ w : Fin 4, M⁻¹ c w * (∑ c' : Fin 4, M w c' * L c')) = L c := by
    have hrew : (∑ w : Fin 4, M⁻¹ c w * (∑ c' : Fin 4, M w c' * L c')) =
        ∑ c' : Fin 4, (∑ w : Fin 4, M⁻¹ c w * M w c') * L c' := by
      simp only [Fin.sum_univ_four]; ring
    rw [hrew]; simp_rw [hinv_entry]; simp
  have hsumR : (∑ w : Fin 4, M⁻¹ c w * (∑ c' : Fin 4, M w c' * R c')) = R c := by
    have hrew : (∑ w : Fin 4, M⁻¹ c w * (∑ c' : Fin 4, M w c' * R c')) =
        ∑ c' : Fin 4, (∑ w : Fin 4, M⁻¹ c w * M w c') * R c' := by
      simp only [Fin.sum_univ_four]; ring
    rw [hrew]; simp_rw [hinv_entry]; simp
  change L c = R c
  rw [← hsumL, ← hsumR]
  simp_rw [hmul]

/-- Four-dimensional Levi-Civita trace contraction:
`∑_τ (A_{τα} [τμcd] + A_{τμ} [ατcd] + A_{τc} [αμτd] + A_{τd} [αμcτ]) = (∑_τ A_{ττ}) [αμcd]`. -/
lemma leviCivita4_trace_contraction4 (A : Fin 4 → Fin 4 → ℝ) (α μ c d : Fin 4) :
    (∑ τ : Fin 4,
      (A τ α * leviCivita4 τ μ c d +
       A τ μ * leviCivita4 α τ c d +
       A τ c * leviCivita4 α μ τ d +
       A τ d * leviCivita4 α μ c τ)) =
    (∑ τ : Fin 4, A τ τ) * leviCivita4 α μ c d := by
  let T : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ := fun a b c' d' =>
    ∑ τ : Fin 4,
      (A τ a * leviCivita4 τ b c' d' +
       A τ b * leviCivita4 a τ c' d' +
       A τ c' * leviCivita4 a b τ d' +
       A τ d' * leviCivita4 a b c' τ)
  have h12 : ∀ a b c' d', T b a c' d' = -T a b c' d' := by
    intro a b c' d'
    dsimp [T]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun τ _ => ?_
    unfold leviCivita4; ring
  have h23 : ∀ a b c' d', T a c' b d' = -T a b c' d' := by
    intro a b c' d'
    dsimp [T]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun τ _ => ?_
    unfold leviCivita4; ring
  have h34 : ∀ a b c' d', T a b d' c' = -T a b c' d' := by
    intro a b c' d'
    dsimp [T]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun τ _ => ?_
    unfold leviCivita4; ring
  have hT0123 : T 0 1 2 3 = ∑ τ : Fin 4, A τ τ := by
    dsimp [T]
    simp only [Fin.sum_univ_four, leviCivita4, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]
    norm_num
  change T α μ c d = (∑ τ : Fin 4, A τ τ) * leviCivita4 α μ c d
  rw [alt4_eq_leviCivita4_mul T h12 h23 h34 α μ c d, hT0123, mul_comm]

/-- Equivalence between `Equiv.Perm.sign σ` and `leviCivita4 (σ 0) (σ 1) (σ 2) (σ 3)`. -/
lemma perm_sign_eq_leviCivita4 (σ : Equiv.Perm (Fin 4)) :
    ((Equiv.Perm.sign σ : ℤ) : ℝ) = leviCivita4 (σ 0) (σ 1) (σ 2) (σ 3) := by
  let P : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun α j => if α = σ j then 1 else 0
  have h1 : P.det = leviCivita4 (σ 0) (σ 1) (σ 2) (σ 3) := by
    rw [← Matrix.det_transpose]
    have h4 := sum_leviCivita4_mul_four_eq_det P.transpose 0 1 2 3
    rw [leviCivita4_0123, one_mul] at h4
    rw [← h4]
    rw [Finset.sum_eq_single (σ 0) (fun α _ hα => by simp [P, Matrix.transpose_apply, hα])
      (fun h => absurd (Finset.mem_univ _) h)]
    rw [Finset.sum_eq_single (σ 1) (fun μ _ hμ => by simp [P, Matrix.transpose_apply, hμ])
      (fun h => absurd (Finset.mem_univ _) h)]
    rw [Finset.sum_eq_single (σ 2) (fun c _ hc => by simp [P, Matrix.transpose_apply, hc])
      (fun h => absurd (Finset.mem_univ _) h)]
    rw [Finset.sum_eq_single (σ 3) (fun δ _ hδ => by simp [P, Matrix.transpose_apply, hδ])
      (fun h => absurd (Finset.mem_univ _) h)]
    simp [P, Matrix.transpose_apply]
  have h2 : P.det = ((Equiv.Perm.sign σ : ℤ) : ℝ) := by
    rw [Matrix.det_apply]
    have hsingle : ∀ τ : Equiv.Perm (Fin 4), τ ≠ σ →
        Equiv.Perm.sign τ • (∏ i : Fin 4, P (τ i) i) = 0 := by
      intro τ hne
      have hex : ∃ i : Fin 4, τ i ≠ σ i := by
        by_contra hall
        push Not at hall
        exact hne (Equiv.ext hall)
      rcases hex with ⟨i₀, hi₀⟩
      have hprod0 : (∏ i : Fin 4, P (τ i) i) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [P, hi₀])
      simp [hprod0]
    rw [Finset.sum_eq_single σ (fun τ _ hne => hsingle τ hne)
      (fun hnot => absurd (Finset.mem_univ σ) hnot)]
    have hprod1 : (∏ i : Fin 4, P (σ i) i) = 1 :=
      Finset.prod_eq_one fun i _ => by simp [P]
    rw [hprod1]
    simp [Units.smul_def, zsmul_eq_mul]
  exact h2.symm.trans h1

/-- Rewriting a sum over `Equiv.Perm (Fin 4)` as a 4-fold `Fin 4` sum against `leviCivita4`. -/
lemma sum_perm_fin4_eq_sum_leviCivita4 (T : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    (∑ σ : Equiv.Perm (Fin 4),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * T (σ 0) (σ 1) (σ 2) (σ 3)) =
    ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
      leviCivita4 a b c d * T a b c d := by
  have h4sum :
      (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        leviCivita4 a b c d * T a b c d) =
      ∑ f : Fin 4 → Fin 4, leviCivita4 (f 0) (f 1) (f 2) (f 3) * T (f 0) (f 1) (f 2) (f 3) := by
    let e4 : (Fin 4 → Fin 4) ≃ ((Fin 4 × Fin 4) × (Fin 4 × Fin 4)) :=
      { toFun := fun f => ((f 0, f 1), (f 2, f 3))
        invFun := fun p => ![p.1.1, p.1.2, p.2.1, p.2.2]
        left_inv := fun f => by ext i; fin_cases i <;> rfl
        right_inv := fun ⟨⟨a, b⟩, ⟨c, d⟩⟩ => rfl }
    have hcomp := e4.sum_comp (fun p : (Fin 4 × Fin 4) × (Fin 4 × Fin 4) =>
      leviCivita4 p.1.1 p.1.2 p.2.1 p.2.2 * T p.1.1 p.1.2 p.2.1 p.2.2)
    dsimp [e4] at hcomp
    rw [hcomp]
    simp [Fintype.sum_prod_type]
  rw [h4sum]
  simp_rw [perm_sign_eq_leviCivita4]
  have hf0 : (⟨0, by decide⟩ : Fin 4) = 0 := rfl
  have hf1 : (⟨1, by decide⟩ : Fin 4) = 1 := rfl
  have hf2 : (⟨2, by decide⟩ : Fin 4) = 2 := rfl
  have hf3 : (⟨3, by decide⟩ : Fin 4) = 3 := rfl
  have hinj_of_ne : ∀ f : Fin 4 → Fin 4,
      leviCivita4 (f 0) (f 1) (f 2) (f 3) ≠ 0 → Function.Injective f := by
    intro f hne i j hij
    by_contra hne_ij
    have hzero : leviCivita4 (f 0) (f 1) (f 2) (f 3) = 0 := by
      fin_cases i <;> fin_cases j <;> simp only [hf0, hf1, hf2, hf3] at hij hne_ij <;>
        first
        | exact False.elim (hne_ij trivial)
        | (unfold leviCivita4; rw [hij]; ring)
    exact hne hzero
  have hfilt :
      (∑ f : Fin 4 → Fin 4,
        leviCivita4 (f 0) (f 1) (f 2) (f 3) * T (f 0) (f 1) (f 2) (f 3)) =
      ∑ f ∈ Finset.univ.filter (fun g : Fin 4 → Fin 4 => Function.Injective g),
        leviCivita4 (f 0) (f 1) (f 2) (f 3) * T (f 0) (f 1) (f 2) (f 3) := by
    symm
    refine Finset.sum_filter_of_ne fun f _ hprod_ne => ?_
    exact hinj_of_ne f (left_ne_zero_of_mul hprod_ne)
  rw [hfilt]
  refine Finset.sum_bij (fun (σ : Equiv.Perm (Fin 4)) _ => (fun i : Fin 4 => σ i))
    (fun σ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.injective⟩)
    (fun σ₁ _ σ₂ _ h => Equiv.ext (congr_fun h))
    (fun f hf => by
      have hinj : Function.Injective f := (Finset.mem_filter.mp hf).2
      exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj),
        Finset.mem_univ _, rfl⟩)
    (fun _ _ => rfl)

/-- Jacobi's determinant derivative formula on `4 × 4` nonsingular matrix fields:
`∂_u (det M)(x) = det(M x) ∑_{p,q} (M x)⁻¹_{qp} ∂_u M_{pq}(x)`. -/
lemma pderiv4_matrix_det4 {M : Vec4 → Matrix (Fin 4) (Fin 4) ℝ} {x : Vec4}
    (hu : IsUnit (M x).det)
    (hM : ∀ p q : Fin 4, DifferentiableAt ℝ (fun z => M z p q) x)
    (u : Fin 4) :
    pderiv4 u (fun z => (M z).det) x =
      (M x).det * ∑ p : Fin 4, ∑ q : Fin 4,
        (M x)⁻¹ q p * pderiv4 u (fun z => M z p q) x := by
  let dM : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun p q => pderiv4 u (fun z => M z p q) x
  let B : Matrix (Fin 4) (Fin 4) ℝ := dM * (M x)⁻¹
  have hdM_eq : ∀ j α : Fin 4, dM j α = ∑ τ : Fin 4, B j τ * M x τ α := by
    intro j α
    have h1 : (B * M x) j α = dM j α := by
      dsimp [B]
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul (M x) hu, Matrix.mul_one]
    rw [← h1, Matrix.mul_apply]
  have hfn : (fun z => (M z).det) =
      fun z => ∑ α : Fin 4, ∑ μ : Fin 4, ∑ c : Fin 4, ∑ δ : Fin 4,
        M z 0 α * M z 1 μ * M z 2 c * M z 3 δ * leviCivita4 α μ c δ := by
    ext z
    have h4 := sum_leviCivita4_mul_four_eq_det (M z) 0 1 2 3
    rw [leviCivita4_0123, one_mul] at h4
    exact h4.symm
  rw [hfn]
  have hd_entry : ∀ j α : Fin 4,
      HasDerivAt (fun t : ℝ => M (x + t • basisVec4 u) j α) (dM j α) 0 := by
    intro j α
    have h0 : x + (0 : ℝ) • basisVec4 u = x := by simp
    have hf' : HasFDerivAt (fun z => M z j α) (fderiv ℝ (fun z => M z j α) x)
        (x + (0 : ℝ) • basisVec4 u) := by
      rw [h0]; exact (hM j α).hasFDerivAt
    exact hf'.comp_hasDerivAt 0 (hasDerivAt_shift_basisVec4 x u 0)
  have hd_term : ∀ α μ c δ : Fin 4,
      HasDerivAt
        (fun t : ℝ =>
          M (x + t • basisVec4 u) 0 α * M (x + t • basisVec4 u) 1 μ *
            M (x + t • basisVec4 u) 2 c * M (x + t • basisVec4 u) 3 δ * leviCivita4 α μ c δ)
        ((dM 0 α * M x 1 μ * M x 2 c * M x 3 δ +
          M x 0 α * dM 1 μ * M x 2 c * M x 3 δ +
          M x 0 α * M x 1 μ * dM 2 c * M x 3 δ +
          M x 0 α * M x 1 μ * M x 2 c * dM 3 δ) * leviCivita4 α μ c δ) 0 := by
    intro α μ c δ
    have h12 := (hd_entry 0 α).fun_mul (hd_entry 1 μ)
    have h123 := h12.fun_mul (hd_entry 2 c)
    have h1234 := (h123.fun_mul (hd_entry 3 δ)).mul_const (leviCivita4 α μ c δ)
    have h0 : x + (0 : ℝ) • basisVec4 u = x := by simp
    rw [h0] at h1234
    exact h1234.congr_deriv (by ring)
  have hd_all :
      HasDerivAt
        (fun t : ℝ =>
          let z := x + t • basisVec4 u
          ∑ α : Fin 4, ∑ μ : Fin 4, ∑ c : Fin 4, ∑ δ : Fin 4,
            M z 0 α * M z 1 μ * M z 2 c * M z 3 δ * leviCivita4 α μ c δ)
        (∑ α : Fin 4, ∑ μ : Fin 4, ∑ c : Fin 4, ∑ δ : Fin 4,
          (dM 0 α * M x 1 μ * M x 2 c * M x 3 δ +
           M x 0 α * dM 1 μ * M x 2 c * M x 3 δ +
           M x 0 α * M x 1 μ * dM 2 c * M x 3 δ +
           M x 0 α * M x 1 μ * M x 2 c * dM 3 δ) * leviCivita4 α μ c δ) 0 :=
    HasDerivAt.fun_sum fun α _ => HasDerivAt.fun_sum fun μ _ =>
      HasDerivAt.fun_sum fun c _ => HasDerivAt.fun_sum fun δ _ => hd_term α μ c δ
  have hdiff_det : DifferentiableAt ℝ (fun z =>
      ∑ α : Fin 4, ∑ μ : Fin 4, ∑ c : Fin 4, ∑ δ : Fin 4,
        M z 0 α * M z 1 μ * M z 2 c * M z 3 δ * leviCivita4 α μ c δ) x := by
    rw [← hfn]; exact differentiableAt_matrix_det4 hM
  rw [pderiv4_eq_of_hasDerivAt hdiff_det hd_all]
  simp_rw [hdM_eq]
  have hsplit_τ :
      (∑ α : Fin 4, ∑ μ : Fin 4, ∑ c : Fin 4, ∑ δ : Fin 4,
        ((∑ τ : Fin 4, B 0 τ * M x τ α) * M x 1 μ * M x 2 c * M x 3 δ +
         M x 0 α * (∑ τ : Fin 4, B 1 τ * M x τ μ) * M x 2 c * M x 3 δ +
         M x 0 α * M x 1 μ * (∑ τ : Fin 4, B 2 τ * M x τ c) * M x 3 δ +
         M x 0 α * M x 1 μ * M x 2 c * (∑ τ : Fin 4, B 3 τ * M x τ δ)) * leviCivita4 α μ c δ) =
      ∑ τ : Fin 4,
        (B 0 τ * (∑ α : Fin 4, ∑ μ : Fin 4, ∑ c : Fin 4, ∑ δ : Fin 4,
            M x τ α * M x 1 μ * M x 2 c * M x 3 δ * leviCivita4 α μ c δ) +
         B 1 τ * (∑ α : Fin 4, ∑ μ : Fin 4, ∑ c : Fin 4, ∑ δ : Fin 4,
            M x 0 α * M x τ μ * M x 2 c * M x 3 δ * leviCivita4 α μ c δ) +
         B 2 τ * (∑ α : Fin 4, ∑ μ : Fin 4, ∑ c : Fin 4, ∑ δ : Fin 4,
            M x 0 α * M x 1 μ * M x τ c * M x 3 δ * leviCivita4 α μ c δ) +
         B 3 τ * (∑ α : Fin 4, ∑ μ : Fin 4, ∑ c : Fin 4, ∑ δ : Fin 4,
            M x 0 α * M x 1 μ * M x 2 c * M x τ δ * leviCivita4 α μ c δ)) := by
    have hinner : ∀ α μ c δ : Fin 4,
        ((∑ τ : Fin 4, B 0 τ * M x τ α) * M x 1 μ * M x 2 c * M x 3 δ +
         M x 0 α * (∑ τ : Fin 4, B 1 τ * M x τ μ) * M x 2 c * M x 3 δ +
         M x 0 α * M x 1 μ * (∑ τ : Fin 4, B 2 τ * M x τ c) * M x 3 δ +
         M x 0 α * M x 1 μ * M x 2 c * (∑ τ : Fin 4, B 3 τ * M x τ δ)) * leviCivita4 α μ c δ =
        ∑ τ : Fin 4,
          (B 0 τ * (M x τ α * M x 1 μ * M x 2 c * M x 3 δ * leviCivita4 α μ c δ) +
           B 1 τ * (M x 0 α * M x τ μ * M x 2 c * M x 3 δ * leviCivita4 α μ c δ) +
           B 2 τ * (M x 0 α * M x 1 μ * M x τ c * M x 3 δ * leviCivita4 α μ c δ) +
           B 3 τ * (M x 0 α * M x 1 μ * M x 2 c * M x τ δ * leviCivita4 α μ c δ)) := by
      intro α μ c δ
      simp only [Fin.sum_univ_four]; ring
    simp_rw [hinner]
    rw [sum4_comm_last_out]
    refine Finset.sum_congr rfl fun τ _ => ?_
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsplit_τ]
  simp_rw [sum_leviCivita4_mul_four_eq_det (M x)]
  have htr :
      (∑ τ : Fin 4,
        (B 0 τ * (leviCivita4 τ 1 2 3 * (M x).det) +
         B 1 τ * (leviCivita4 0 τ 2 3 * (M x).det) +
         B 2 τ * (leviCivita4 0 1 τ 3 * (M x).det) +
         B 3 τ * (leviCivita4 0 1 2 τ * (M x).det))) =
      (M x).det * ∑ τ : Fin 4,
        (B.transpose τ 0 * leviCivita4 τ 1 2 3 +
         B.transpose τ 1 * leviCivita4 0 τ 2 3 +
         B.transpose τ 2 * leviCivita4 0 1 τ 3 +
         B.transpose τ 3 * leviCivita4 0 1 2 τ) := by
    simp only [Matrix.transpose_apply, Fin.sum_univ_four]; ring
  rw [htr, leviCivita4_trace_contraction4 (fun τ j => B.transpose τ j) 0 1 2 3,
      leviCivita4_0123, mul_one]
  congr 1
  dsimp [B, dM]
  simp only [Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_four]
  ring

/-- Contracted Christoffel trace `∑_τ Γ^τ_{uτ}(x) = ½ ∑_{p,q} (g x)⁻¹_{qp} ∂_u g_{pq}(x)` and
derivative `∂_u √(-det g(x)) = √(-det g(x)) ∑_τ Γ^τ_{uτ}(x)` for a smooth Lorentzian metric `g`. -/
lemma sum_christoffel4_trace {g : Sym2Field4} {U : Set Vec4}
    (hg : IsSmoothLorentzianMetric4 g U) {x : Vec4} (hx : x ∈ U) (u : Fin 4) :
    (∑ τ : Fin 4, christoffel4 g x τ u τ) =
      (1 / 2 : ℝ) * ∑ p : Fin 4, ∑ q : Fin 4,
        (g x)⁻¹ q p * pderiv4 u (fun z => g z p q) x := by
  have hgs : ∀ a b : Fin 4, g x a b = g x b a := fun a b => by
    have := congr_fun (congr_fun (hg.lorentzian x hx).symm b) a
    simpa [Matrix.transpose_apply] using this
  have hdg_symm : ∀ r a b : Fin 4,
      pderiv4 r (fun z => g z a b) x = pderiv4 r (fun z => g z b a) x := by
    intro r a b
    have hev : (fun z => g z a b) =ᶠ[nhds x] (fun z => g z b a) := by
      filter_upwards [hg.open_domain.mem_nhds hx] with z hz
      have := congr_fun (congr_fun (hg.lorentzian z hz).symm b) a
      simpa [Matrix.transpose_apply] using this
    exact pderiv4_eq_of_eventuallyEq hev r
  have hinv_symm : ∀ a b : Fin 4, (g x)⁻¹ a b = (g x)⁻¹ b a := fun a b => by
    have := congr_fun (congr_fun (isSymm_inv_of_isSymm4 (hg.lorentzian x hx).symm) b) a
    simpa [Matrix.transpose_apply] using this
  unfold christoffel4
  simp only [Fin.sum_univ_four]
  simp_rw [hdg_symm _ 1 0, hdg_symm _ 2 0, hdg_symm _ 3 0,
           hdg_symm _ 2 1, hdg_symm _ 3 1, hdg_symm _ 3 2,
           hinv_symm 1 0, hinv_symm 2 0, hinv_symm 3 0,
           hinv_symm 2 1, hinv_symm 3 1, hinv_symm 3 2]
  ring

lemma pderiv4_sqrt_neg_det4 {g : Sym2Field4} {U : Set Vec4}
    (hg : IsSmoothLorentzianMetric4 g U) {x : Vec4} (hx : x ∈ U) (u : Fin 4) :
    pderiv4 u (fun z => Real.sqrt (-(g z).det)) x =
      Real.sqrt (-(g x).det) * ∑ τ : Fin 4, christoffel4 g x τ u τ := by
  have hg_diff : ∀ p q : Fin 4, DifferentiableAt ℝ (fun z => g z p q) x := fun p q =>
    (((hg.smooth p q).contDiffAt (hg.open_domain.mem_nhds hx)).of_le (by simp)).differentiableAt
      one_ne_zero
  have hdet_neg : (g x).det < 0 := (hg.lorentzian x hx).det_neg
  have hpos : 0 < -(g x).det := neg_pos.mpr hdet_neg
  have hu : IsUnit (g x).det := isUnit_iff_ne_zero.mpr (ne_of_lt hdet_neg)
  have hdet_diff : DifferentiableAt ℝ (fun z => -(g z).det) x :=
    (differentiableAt_matrix_det4 hg_diff).neg
  have hsqrt_diff : DifferentiableAt ℝ (fun z => Real.sqrt (-(g z).det)) x :=
    hdet_diff.sqrt (ne_of_gt hpos)
  have h0 : x + (0 : ℝ) • basisVec4 u = x := by simp
  have hd_neg_det :
      HasDerivAt (fun t : ℝ => -(g (x + t • basisVec4 u)).det)
        (-pderiv4 u (fun z => (g z).det) x) 0 := by
    have hf' : HasFDerivAt (fun z => -(g z).det) (fderiv ℝ (fun z => -(g z).det) x)
        (x + (0 : ℝ) • basisVec4 u) := by
      rw [h0]; exact hdet_diff.hasFDerivAt
    have hc := hf'.comp_hasDerivAt 0 (hasDerivAt_shift_basisVec4 x u 0)
    have hp : fderiv ℝ (fun z => -(g z).det) x (basisVec4 u) =
        -pderiv4 u (fun z => (g z).det) x := pderiv4_neg u
    rwa [hp] at hc
  have hd_sqrt := hd_neg_det.sqrt (by rw [h0]; exact ne_of_gt hpos)
  rw [h0] at hd_sqrt
  rw [pderiv4_eq_of_hasDerivAt hsqrt_diff hd_sqrt,
      pderiv4_matrix_det4 hu hg_diff u,
      sum_christoffel4_trace hg hx u]
  have hsdet_pos : 0 < Real.sqrt (-(g x).det) := Real.sqrt_pos.mpr hpos
  have hsdet_sq : (Real.sqrt (-(g x).det)) ^ 2 = -(g x).det := Real.sq_sqrt (le_of_lt hpos)
  have hsdet_ne : Real.sqrt (-(g x).det) ≠ 0 := ne_of_gt hsdet_pos
  field_simp [hsdet_ne]
  rw [hsdet_sq]
  ring

/-! ### 2. Kostant Killing second-derivative identity and Gronwall Killing jet uniqueness -/

/-- For any smooth Lorentzian metric `g` and Killing field `X` on `U`, `(D_γ X♭)_δ + (D_δ X♭)_γ = 0`
and `(D_γ X♭)_δ = ½ (∂_γ X♭_δ - ∂_δ X♭_γ)`. -/
lemma covDerivCovec4_killing_add_swap {g : Sym2Field4} {X : VecField4} {U : Set Vec4}
    (hg : IsSmoothLorentzianMetric4 g U) (hX : IsKillingField4 X g U)
    {x : Vec4} (hx : x ∈ U) (γ δ : Fin 4) :
    covDerivCovec4 g X x γ δ + covDerivCovec4 g X x δ γ = 0 := by
  have hg_diff : ∀ a b : Fin 4, DifferentiableAt ℝ (fun z => g z a b) x := fun a b =>
    (((hg.smooth a b).contDiffAt (hg.open_domain.mem_nhds hx)).of_le (by simp)).differentiableAt
      one_ne_zero
  have hX_diff : ∀ a : Fin 4, DifferentiableAt ℝ (fun z => X z a) x := fun a =>
    (((hX.smooth a).contDiffAt (hg.open_domain.mem_nhds hx)).of_le (by simp)).differentiableAt
      one_ne_zero
  have hu : IsUnit (g x).det := isUnit_iff_ne_zero.mpr (ne_of_lt (hg.lorentzian x hx).det_neg)
  have hgs : ∀ a b : Fin 4, g x a b = g x b a := fun a b => by
    have := congr_fun (congr_fun (hg.lorentzian x hx).symm b) a
    simpa [Matrix.transpose_apply] using this
  have hGinv : ∀ ρ τ : Fin 4,
      (∑ σ : Fin 4, (g x)⁻¹ σ τ * g x σ ρ) = if τ = ρ then 1 else 0 := fun ρ τ => by
    have hinv_symm : ∀ a b : Fin 4, (g x)⁻¹ a b = (g x)⁻¹ b a := fun a b => by
      have := congr_fun (congr_fun (isSymm_inv_of_isSymm4 (hg.lorentzian x hx).symm) b) a
      simpa [Matrix.transpose_apply] using this
    have hmul := congr_fun (congr_fun (Matrix.nonsing_inv_mul (g x) hu) τ) ρ
    rw [Matrix.mul_apply, Matrix.one_apply] at hmul
    rw [← hmul]
    exact Finset.sum_congr rfl fun σ _ => by rw [hinv_symm σ τ]
  have hd_low : ∀ a b : Fin 4,
      pderiv4 a (fun y => covectorLower4 g X y b) x =
        ∑ μ : Fin 4, (pderiv4 a (fun y => g y b μ) x * X x μ +
          g x b μ * pderiv4 a (fun y => X y μ) x) := by
    intro a b
    unfold covectorLower4
    rw [pderiv4_sum univ (fun μ _ => (hg_diff b μ).fun_mul (hX_diff μ)) a]
    exact Finset.sum_congr rfl fun μ _ => pderiv4_mul (hg_diff b μ) (hX_diff μ) a
  have hchris_X :
      (∑ σ : Fin 4, christoffel4 g x σ γ δ * covectorLower4 g X x σ) =
        (1 / 2 : ℝ) * ∑ ρ : Fin 4,
          (pderiv4 γ (fun y => g y δ ρ) x +
           pderiv4 δ (fun y => g y γ ρ) x -
           pderiv4 ρ (fun y => g y γ δ) x) * X x ρ := by
    unfold christoffel4 covectorLower4
    have hrew :
        (∑ σ : Fin 4,
          ((1 / 2 : ℝ) * ∑ τ : Fin 4, (g x)⁻¹ σ τ *
            (pderiv4 γ (fun y => g y δ τ) x +
             pderiv4 δ (fun y => g y γ τ) x -
             pderiv4 τ (fun y => g y γ δ) x)) *
          (∑ ρ : Fin 4, g x σ ρ * X x ρ)) =
        (1 / 2 : ℝ) * ∑ ρ : Fin 4, ∑ τ : Fin 4,
          (∑ σ : Fin 4, (g x)⁻¹ σ τ * g x σ ρ) *
            (pderiv4 γ (fun y => g y δ τ) x +
             pderiv4 δ (fun y => g y γ τ) x -
             pderiv4 τ (fun y => g y γ δ) x) * X x ρ := by
      simp only [Fin.sum_univ_four]; ring
    rw [hrew]
    simp_rw [hGinv]
    simp
  have hcs : christoffel4 g x = fun σ a b => christoffel4 g x σ a b := rfl
  have hsymm_c : ∀ σ : Fin 4, christoffel4 g x σ δ γ = christoffel4 g x σ γ δ :=
    fun σ => christoffel4_symm_on hg.open_domain (fun z hz => (hg.lorentzian z hz).symm) hx σ δ γ
  unfold covDerivCovec4
  simp_rw [hsymm_c, hd_low γ δ, hd_low δ γ, hchris_X]
  have hlie := hX.killing x hx γ δ
  unfold lieDerivMetric4 at hlie
  have hdg_symm : ∀ r a b : Fin 4,
      pderiv4 r (fun y => g y a b) x = pderiv4 r (fun y => g y b a) x := by
    intro r a b
    have hev : (fun y => g y a b) =ᶠ[nhds x] (fun y => g y b a) := by
      filter_upwards [hg.open_domain.mem_nhds hx] with z hz
      have := congr_fun (congr_fun (hg.lorentzian z hz).symm b) a
      simpa [Matrix.transpose_apply] using this
    exact pderiv4_eq_of_eventuallyEq hev r
  have halg :
      (∑ μ : Fin 4, (pderiv4 γ (fun y => g y δ μ) x * X x μ +
        g x δ μ * pderiv4 γ (fun y => X y μ) x) -
       (1 / 2 : ℝ) * ∑ ρ : Fin 4,
        (pderiv4 γ (fun y => g y δ ρ) x +
         pderiv4 δ (fun y => g y γ ρ) x -
         pderiv4 ρ (fun y => g y γ δ) x) * X x ρ) +
      (∑ μ : Fin 4, (pderiv4 δ (fun y => g y γ μ) x * X x μ +
        g x γ μ * pderiv4 δ (fun y => X y μ) x) -
       (1 / 2 : ℝ) * ∑ ρ : Fin 4,
        (pderiv4 γ (fun y => g y δ ρ) x +
         pderiv4 δ (fun y => g y γ ρ) x -
         pderiv4 ρ (fun y => g y γ δ) x) * X x ρ) =
      (∑ ρ : Fin 4, X x ρ * pderiv4 ρ (fun y => g y γ δ) x) +
      (∑ ρ : Fin 4, g x ρ δ * pderiv4 γ (fun y => X y ρ) x) +
      (∑ ρ : Fin 4, g x γ ρ * pderiv4 δ (fun y => X y ρ) x) := by
    simp only [Fin.sum_univ_four]
    simp_rw [hgs δ 0, hgs δ 1, hgs δ 2, hgs δ 3]
    ring
  rw [halg, hlie]

lemma covDerivCovec4_killing_skew {g : Sym2Field4} {X : VecField4} {U : Set Vec4}
    (hg : IsSmoothLorentzianMetric4 g U) (hX : IsKillingField4 X g U)
    {x : Vec4} (hx : x ∈ U) (γ δ : Fin 4) :
    covDerivCovec4 g X x δ γ = -covDerivCovec4 g X x γ δ := by
  have := covDerivCovec4_killing_add_swap hg hX hx γ δ
  linarith

lemma covDerivCovec4_killing_eq_half_curl {g : Sym2Field4} {X : VecField4} {U : Set Vec4}
    (hg : IsSmoothLorentzianMetric4 g U) (hX : IsKillingField4 X g U)
    {x : Vec4} (hx : x ∈ U) (γ δ : Fin 4) :
    covDerivCovec4 g X x γ δ =
      (1 / 2 : ℝ) * (pderiv4 γ (fun y => covectorLower4 g X y δ) x -
                     pderiv4 δ (fun y => covectorLower4 g X y γ) x) := by
  have hskew := covDerivCovec4_killing_add_swap hg hX hx γ δ
  have hdiff :
      covDerivCovec4 g X x γ δ - covDerivCovec4 g X x δ γ =
        pderiv4 γ (fun y => covectorLower4 g X y δ) x -
        pderiv4 δ (fun y => covectorLower4 g X y γ) x := by
    unfold covDerivCovec4
    have hcs : ∀ σ : Fin 4, christoffel4 g x σ δ γ = christoffel4 g x σ γ δ := fun σ =>
      christoffel4_symm_on hg.open_domain (fun z hz => (hg.lorentzian z hz).symm) hx σ δ γ
    simp_rw [hcs]
    ring
  linarith

/-- Metric compatibility `∂_u g_{ab} = ∑_τ (Γ^τ_{ua} g_{τb} + Γ^τ_{ub} g_{aτ})`. -/
lemma pderiv4_metric_eq_christoffel_sum {g : Sym2Field4} {U : Set Vec4}
    (hg : IsSmoothLorentzianMetric4 g U) {x : Vec4} (hx : x ∈ U) (u a b : Fin 4) :
    pderiv4 u (fun z => g z a b) x =
      ∑ τ : Fin 4, (christoffel4 g x τ u a * g x τ b + christoffel4 g x τ u b * g x a τ) := by
  have hu : IsUnit (g x).det := isUnit_iff_ne_zero.mpr (ne_of_lt (hg.lorentzian x hx).det_neg)
  have hgs : ∀ p q : Fin 4, g x p q = g x q p := fun p q => by
    have := congr_fun (congr_fun (hg.lorentzian x hx).symm q) p
    simpa [Matrix.transpose_apply] using this
  have hdg_symm : ∀ r p q : Fin 4,
      pderiv4 r (fun z => g z p q) x = pderiv4 r (fun z => g z q p) x := by
    intro r p q
    have hev : (fun z => g z p q) =ᶠ[nhds x] (fun z => g z q p) := by
      filter_upwards [hg.open_domain.mem_nhds hx] with z hz
      have := congr_fun (congr_fun (hg.lorentzian z hz).symm q) p
      simpa [Matrix.transpose_apply] using this
    exact pderiv4_eq_of_eventuallyEq hev r
  have hGinv : ∀ m ρ : Fin 4,
      (∑ τ : Fin 4, g x m τ * (g x)⁻¹ τ ρ) = if m = ρ then 1 else 0 := fun m ρ => by
    have := congr_fun (congr_fun (Matrix.mul_nonsing_inv (g x) hu) m) ρ
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  have hlow : ∀ m n : Fin 4,
      (∑ τ : Fin 4, christoffel4 g x τ u m * g x τ n) =
        (1 / 2 : ℝ) * (pderiv4 u (fun z => g z m n) x +
                       pderiv4 m (fun z => g z u n) x -
                       pderiv4 n (fun z => g z u m) x) := by
    intro m n
    unfold christoffel4
    have hrew :
        (∑ τ : Fin 4,
          ((1 / 2 : ℝ) * ∑ ρ : Fin 4, (g x)⁻¹ τ ρ *
            (pderiv4 u (fun z => g z m ρ) x +
             pderiv4 m (fun z => g z u ρ) x -
             pderiv4 ρ (fun z => g z u m) x)) * g x τ n) =
        (1 / 2 : ℝ) * ∑ ρ : Fin 4,
          (∑ τ : Fin 4, g x n τ * (g x)⁻¹ τ ρ) *
            (pderiv4 u (fun z => g z m ρ) x +
             pderiv4 m (fun z => g z u ρ) x -
             pderiv4 ρ (fun z => g z u m) x) := by
      simp only [Fin.sum_univ_four]
      simp_rw [hgs 0 n, hgs 1 n, hgs 2 n, hgs 3 n]
      ring
    rw [hrew]
    simp_rw [hGinv]
    simp
  rw [Finset.sum_add_distrib]
  have h2 : (∑ τ : Fin 4, christoffel4 g x τ u b * g x a τ) =
      ∑ τ : Fin 4, christoffel4 g x τ u b * g x τ a :=
    Finset.sum_congr rfl fun τ _ => by rw [hgs a τ]
  rw [h2, hlow a b, hlow b a, hdg_symm u b a]
  ring

/-- Ricci commutator `[D_u, D_a] ξ_b = -∑_r R^r_{bua} ξ_r` for any `C²` covector field `ξ` on `U`. -/
lemma covDeriv_comm_covec4 {g : Sym2Field4} {U : Set Vec4}
    (hg : IsSmoothLorentzianMetric4 g U)
    {ξ : Vec4 → Vec4} (hξ : ∀ b : Fin 4, ContDiffOn ℝ 2 (fun y => ξ y b) U)
    {x : Vec4} (hx : x ∈ U) (u a b : Fin 4) :
    let Dξ : Vec4 → Fin 4 → Fin 4 → ℝ := fun y p q =>
      pderiv4 p (fun z => ξ z q) y - ∑ τ : Fin 4, christoffel4 g y τ p q * ξ y τ
    (pderiv4 u (fun y => Dξ y a b) x -
      ∑ τ : Fin 4, (christoffel4 g x τ u a * Dξ x τ b + christoffel4 g x τ u b * Dξ x a τ)) -
    (pderiv4 a (fun y => Dξ y u b) x -
      ∑ τ : Fin 4, (christoffel4 g x τ a u * Dξ x τ b + christoffel4 g x τ a b * Dξ x u τ)) =
    -∑ r : Fin 4, riemann4 g x r b u a * ξ x r := by
  intro Dξ
  have hu : IsUnit (g x).det := isUnit_iff_ne_zero.mpr (ne_of_lt (hg.lorentzian x hx).det_neg)
  have hg2 : ∀ p q : Fin 4, ContDiffOn ℝ 2 (fun w => g w p q) U :=
    fun p q => (hg.smooth p q).of_le (by simp)
  have hc_diff : ∀ τ p q : Fin 4, DifferentiableAt ℝ (fun y => christoffel4 g y τ p q) x :=
    fun τ p q => differentiableAt_christoffel4_on hg.open_domain hg2 hx hu τ p q
  have hξ2 : ∀ q : Fin 4, ContDiffAt ℝ 2 (fun y => ξ y q) x :=
    fun q => (hξ q).contDiffAt (hg.open_domain.mem_nhds hx)
  have hξ1 : ∀ q : Fin 4, DifferentiableAt ℝ (fun y => ξ y q) x :=
    fun q => ((hξ2 q).of_le one_le_two).differentiableAt one_ne_zero
  have hdξ1 : ∀ p q : Fin 4, DifferentiableAt ℝ (pderiv4 p (fun y => ξ y q)) x :=
    fun p q => (contDiffAt_pderiv4 (n := 1) p (hξ2 q) (by norm_num)).differentiableAt one_ne_zero
  have hdD : ∀ m p q : Fin 4,
      pderiv4 m (fun y => Dξ y p q) x =
        pderiv4 m (pderiv4 p (fun z => ξ z q)) x -
        ∑ τ : Fin 4,
          (pderiv4 m (fun y => christoffel4 g y τ p q) x * ξ x τ +
           christoffel4 g x τ p q * pderiv4 m (fun y => ξ y τ) x) := by
    intro m p q
    dsimp only [Dξ]
    rw [pderiv4_sub (hdξ1 p q)
      (DifferentiableAt.fun_sum fun τ _ => (hc_diff τ p q).fun_mul (hξ1 τ)) m,
      pderiv4_sum univ (fun τ _ => (hc_diff τ p q).fun_mul (hξ1 τ)) m]
    congr 1
    exact Finset.sum_congr rfl fun τ _ => pderiv4_mul (hc_diff τ p q) (hξ1 τ) m
  rw [hdD u a b, hdD a u b]
  have hcomm_ξ : pderiv4 u (pderiv4 a (fun z => ξ z b)) x =
      pderiv4 a (pderiv4 u (fun z => ξ z b)) x := pderiv4_comm u a (hξ2 b)
  have hcs : ∀ τ m n : Fin 4, christoffel4 g x τ m n = christoffel4 g x τ n m :=
    fun τ m n => christoffel4_symm_on hg.open_domain (fun z hz => (hg.lorentzian z hz).symm) hx τ m n
  dsimp only [Dξ]
  rw [hcomm_ξ]
  simp_rw [hcs _ a u]
  unfold riemann4
  simp only [Fin.sum_univ_four]
  ring

/-- Lowered `(0, 4)` Riemann curvature tensor `R_{abcd}(x) = ∑_r g_{ar}(x) R^r_{bcd}(x)`. -/
def riemannLow4 (g : Sym2Field4) (x : Vec4) (a b c d : Fin 4) : ℝ :=
  ∑ r : Fin 4, g x a r * riemann4 g x r b c d

lemma riemann4_skew34 (g : Sym2Field4) (x : Vec4) (r b c d : Fin 4) :
    riemann4 g x r b d c = -riemann4 g x r b c d := by
  unfold riemann4
  simp only [Fin.sum_univ_four]; ring

lemma riemannLow4_skew34 (g : Sym2Field4) (x : Vec4) (a b c d : Fin 4) :
    riemannLow4 g x a b d c = -riemannLow4 g x a b c d := by
  unfold riemannLow4
  simp_rw [riemann4_skew34 g x _ b c d]
  simp only [Fin.sum_univ_four]; ring

lemma riemann4_bianchi1 {g : Sym2Field4} {U : Set Vec4}
    (hg : IsSmoothLorentzianMetric4 g U) {x : Vec4} (hx : x ∈ U) (r b c d : Fin 4) :
    riemann4 g x r b c d + riemann4 g x r c d b + riemann4 g x r d b c = 0 := by
  have hcs : ∀ y ∈ U, ∀ σ m n : Fin 4, christoffel4 g y σ m n = christoffel4 g y σ n m :=
    fun y hy σ m n =>
      christoffel4_symm_on hg.open_domain (fun z hz => (hg.lorentzian z hz).symm) hy σ m n
  have hcd_symm : ∀ u m n : Fin 4,
      pderiv4 u (fun y => christoffel4 g y r m n) x =
        pderiv4 u (fun y => christoffel4 g y r n m) x := by
    intro u m n
    have hev : (fun y => christoffel4 g y r m n) =ᶠ[nhds x]
        (fun y => christoffel4 g y r n m) := by
      filter_upwards [hg.open_domain.mem_nhds hx] with y hy
      exact hcs y hy r m n
    exact pderiv4_eq_of_eventuallyEq hev u
  unfold riemann4
  simp only [Fin.sum_univ_four]
  simp_rw [hcd_symm _ d b, hcd_symm _ c b, hcd_symm _ d c,
           hcs x hx _ d b, hcs x hx _ c b, hcs x hx _ d c]
  ring

lemma riemannLow4_bianchi1 {g : Sym2Field4} {U : Set Vec4}
    (hg : IsSmoothLorentzianMetric4 g U) {x : Vec4} (hx : x ∈ U) (a b c d : Fin 4) :
    riemannLow4 g x a b c d + riemannLow4 g x a c d b + riemannLow4 g x a d b c = 0 := by
  have hsum :
      riemannLow4 g x a b c d + riemannLow4 g x a c d b + riemannLow4 g x a d b c =
        ∑ r : Fin 4, g x a r *
          (riemann4 g x r b c d + riemann4 g x r c d b + riemann4 g x r d b c) := by
    unfold riemannLow4; simp only [Fin.sum_univ_four]; ring
  rw [hsum]
  simp [riemann4_bianchi1 hg hx]

lemma riemannLow4_skew12 {g : Sym2Field4} {U : Set Vec4}
    (hg : IsSmoothLorentzianMetric4 g U) {x : Vec4} (hx : x ∈ U) (a b c d : Fin 4) :
    riemannLow4 g x b a c d = -riemannLow4 g x a b c d := by
  -- Apply `[D_c, D_d]` to the coordinate basis covector `ξ^{(a)}_q(y) = g_{aq}(y)`, noting `D_p g_{aq} ≡ 0`!
  let ξa : Vec4 → Vec4 := fun y q => g y a q
  have hξa_cd2 : ∀ q : Fin 4, ContDiffOn ℝ 2 (fun y => ξa y q) U :=
    fun q => (hg.smooth a q).of_le (by simp)
  have hD0 : ∀ y ∈ U, ∀ p q : Fin 4,
      pderiv4 p (fun z => ξa z q) y - ∑ τ : Fin 4, christoffel4 g y τ p q * ξa y τ =
        ∑ τ : Fin 4, christoffel4 g y τ p a * g y τ q := by
    intro y hy p q
    dsimp [ξa]
    rw [pderiv4_metric_eq_christoffel_sum hg hy p a q]
    have hgs : ∀ m n : Fin 4, g y m n = g y n m := fun m n => by
      have := congr_fun (congr_fun (hg.lorentzian y hy).symm n) m
      simpa [Matrix.transpose_apply] using this
    simp only [Fin.sum_univ_four]
    simp_rw [hgs a 0, hgs a 1, hgs a 2, hgs a 3]
    ring
  have hcomm := covDeriv_comm_covec4 hg hξa_cd2 hx c d b
  dsimp only at hcomm
  have hev_d : ∀ p : Fin 4,
      pderiv4 p (fun y =>
        pderiv4 (if p = c then d else c) (fun z => ξa z b) y -
          ∑ τ : Fin 4, christoffel4 g y τ (if p = c then d else c) b * ξa y τ) x =
      pderiv4 p (fun y =>
        ∑ τ : Fin 4, christoffel4 g y τ (if p = c then d else c) a * g y τ b) x := by
    intro p
    refine pderiv4_eq_of_eventuallyEq ?_ p
    filter_upwards [hg.open_domain.mem_nhds hx] with y hy
    exact hD0 y hy _ b
  have hev_cd :
      pderiv4 c (fun y =>
        pderiv4 d (fun z => ξa z b) y - ∑ τ : Fin 4, christoffel4 g y τ d b * ξa y τ) x =
      pderiv4 c (fun y => ∑ τ : Fin 4, christoffel4 g y τ d a * g y τ b) x := by
    refine pderiv4_eq_of_eventuallyEq ?_ c
    filter_upwards [hg.open_domain.mem_nhds hx] with y hy
    exact hD0 y hy d b
  have hev_dc :
      pderiv4 d (fun y =>
        pderiv4 c (fun z => ξa z b) y - ∑ τ : Fin 4, christoffel4 g y τ c b * ξa y τ) x =
      pderiv4 d (fun y => ∑ τ : Fin 4, christoffel4 g y τ c a * g y τ b) x := by
    refine pderiv4_eq_of_eventuallyEq ?_ d
    filter_upwards [hg.open_domain.mem_nhds hx] with y hy
    exact hD0 y hy c b
  rw [hev_cd, hev_dc] at hcomm
  simp_rw [hD0 x hx] at hcomm
  have hu : IsUnit (g x).det := isUnit_iff_ne_zero.mpr (ne_of_lt (hg.lorentzian x hx).det_neg)
  have hg2 : ∀ p q : Fin 4, ContDiffOn ℝ 2 (fun w => g w p q) U :=
    fun p q => (hg.smooth p q).of_le (by simp)
  have hc_diff : ∀ τ p q : Fin 4, DifferentiableAt ℝ (fun y => christoffel4 g y τ p q) x :=
    fun τ p q => differentiableAt_christoffel4_on hg.open_domain hg2 hx hu τ p q
  have hg_diff : ∀ p q : Fin 4, DifferentiableAt ℝ (fun y => g y p q) x :=
    fun p q => (((hg2 p q).contDiffAt (hg.open_domain.mem_nhds hx)).of_le
      one_le_two).differentiableAt one_ne_zero
  have hexp_p : ∀ m n : Fin 4,
      pderiv4 m (fun y => ∑ τ : Fin 4, christoffel4 g y τ n a * g y τ b) x =
        ∑ τ : Fin 4,
          (pderiv4 m (fun y => christoffel4 g y τ n a) x * g x τ b +
           christoffel4 g x τ n a *
             ∑ σ : Fin 4, (christoffel4 g x σ m τ * g x σ b + christoffel4 g x σ m b * g x τ σ)) := by
    intro m n
    rw [pderiv4_sum univ (fun τ _ => (hc_diff τ n a).fun_mul (hg_diff τ b)) m]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [pderiv4_mul (hc_diff τ n a) (hg_diff τ b) m,
        pderiv4_metric_eq_christoffel_sum hg hx m τ b]
  rw [hexp_p c d, hexp_p d c] at hcomm
  have hgs : ∀ m n : Fin 4, g x m n = g x n m := fun m n => by
    have := congr_fun (congr_fun (hg.lorentzian x hx).symm n) m
    simpa [Matrix.transpose_apply] using this
  have hcs : ∀ σ m n : Fin 4, christoffel4 g x σ m n = christoffel4 g x σ n m := fun σ m n =>
    christoffel4_symm_on hg.open_domain (fun z hz => (hg.lorentzian z hz).symm) hx σ m n
  have hlhs_eq :
      ((∑ τ : Fin 4,
          (pderiv4 c (fun y => christoffel4 g y τ d a) x * g x τ b +
           christoffel4 g x τ d a *
             ∑ σ : Fin 4, (christoffel4 g x σ c τ * g x σ b + christoffel4 g x σ c b * g x τ σ))) -
        ∑ τ : Fin 4,
          (christoffel4 g x τ c d * (∑ σ : Fin 4, christoffel4 g x σ τ a * g x σ b) +
           christoffel4 g x τ c b * (∑ σ : Fin 4, christoffel4 g x σ d a * g x σ τ))) -
      ((∑ τ : Fin 4,
          (pderiv4 d (fun y => christoffel4 g y τ c a) x * g x τ b +
           christoffel4 g x τ c a *
             ∑ σ : Fin 4, (christoffel4 g x σ d τ * g x σ b + christoffel4 g x σ d b * g x τ σ))) -
        ∑ τ : Fin 4,
          (christoffel4 g x τ d c * (∑ σ : Fin 4, christoffel4 g x σ τ a * g x σ b) +
           christoffel4 g x τ d b * (∑ σ : Fin 4, christoffel4 g x σ c a * g x σ τ))) =
      riemannLow4 g x b a c d := by
    unfold riemannLow4 riemann4
    simp_rw [hcs _ d c]
    simp only [Fin.sum_univ_four]
    simp_rw [hgs 0 b, hgs 1 b, hgs 2 b, hgs 3 b,
             hgs 0 1, hgs 0 2, hgs 0 3, hgs 1 2, hgs 1 3, hgs 2 3]
    ring
  rw [hlhs_eq] at hcomm
  have hrhs_eq :
      (-∑ r : Fin 4, riemann4 g x r b c d * ξa x r) = -riemannLow4 g x a b c d := by
    dsimp [ξa]
    unfold riemannLow4
    simp only [Fin.sum_univ_four]; ring
  rwa [hrhs_eq] at hcomm

lemma riemannLow4_pair_symm {g : Sym2Field4} {U : Set Vec4}
    (hg : IsSmoothLorentzianMetric4 g U) {x : Vec4} (hx : x ∈ U) (a b c d : Fin 4) :
    riemannLow4 g x c d a b = riemannLow4 g x a b c d := by
  have b1 := riemannLow4_bianchi1 hg hx a b c d
  have b2 := riemannLow4_bianchi1 hg hx b c d a
  have b3 := riemannLow4_bianchi1 hg hx c d a b
  have b4 := riemannLow4_bianchi1 hg hx d a b c
  have s_ba := riemannLow4_skew12 hg hx a b c d
  have s_dc := riemannLow4_skew12 hg hx c d a b
  have s_da := riemannLow4_skew12 hg hx a d b c
  have s_cb := riemannLow4_skew12 hg hx b c d a
  have s_ca1 := riemannLow4_skew12 hg hx a c b d
  have s_ca2 := riemannLow4_skew34 g x a c d b
  have s_db1 := riemannLow4_skew12 hg hx b d c a
  have s_db2 := riemannLow4_skew34 g x b d a c
  linarith

/-- **Kostant Killing Second-Derivative Identity** (Radu `arXiv:2609.23872v3`, eq. `(2.53)`):
for any smooth Lorentzian metric `g` and Killing field `X` on `U`, the covariant derivative of
`F_{ab} = (D_a X♭)_b` satisfies `D_u F_{ab} = ∑_s R_{baus} X^s`. -/
theorem kostant_killing_second_covDeriv4 {g : Sym2Field4} {X : VecField4} {U : Set Vec4}
    (hg : IsSmoothLorentzianMetric4 g U) (hX : IsKillingField4 X g U)
    {x : Vec4} (hx : x ∈ U) (u a b : Fin 4) :
    pderiv4 u (fun y => covDerivCovec4 g X y a b) x -
      ∑ τ : Fin 4, (christoffel4 g x τ u a * covDerivCovec4 g X x τ b +
                    christoffel4 g x τ u b * covDerivCovec4 g X x a τ) =
    ∑ s : Fin 4, riemannLow4 g x b a u s * X x s := by
  have hXb_cd2 : ∀ q : Fin 4, ContDiffOn ℝ 2 (fun y => covectorLower4 g X y q) U := by
    intro q
    unfold covectorLower4
    exact ContDiffOn.sum fun μ _ =>
      ((hg.smooth q μ).of_le (by simp)).mul ((hX.smooth μ).of_le (by simp))
  let DF : Fin 4 → Fin 4 → Fin 4 → ℝ := fun m p q =>
    pderiv4 m (fun y => covDerivCovec4 g X y p q) x -
      ∑ τ : Fin 4, (christoffel4 g x τ m p * covDerivCovec4 g X x τ q +
                    christoffel4 g x τ m q * covDerivCovec4 g X x p τ)
  have hric : ∀ m p q : Fin 4,
      DF m p q - DF p m q = -∑ s : Fin 4, riemannLow4 g x s q m p * X x s := by
    intro m p q
    have hc := covDeriv_comm_covec4 hg hXb_cd2 hx m p q
    change DF m p q - DF p m q = _ at hc
    rw [hc]
    unfold riemannLow4 covectorLower4
    have hgs : ∀ j k : Fin 4, g x j k = g x k j := fun j k => by
      have := congr_fun (congr_fun (hg.lorentzian x hx).symm k) j
      simpa [Matrix.transpose_apply] using this
    simp only [Fin.sum_univ_four]
    simp_rw [hgs 0 1, hgs 0 2, hgs 0 3, hgs 1 2, hgs 1 3, hgs 2 3]
    ring
  have hDF_skew : ∀ m p q : Fin 4, DF m q p = -DF m p q := by
    intro m p q
    dsimp [DF]
    have hev : (fun y => covDerivCovec4 g X y q p) =ᶠ[nhds x]
        (fun y => -covDerivCovec4 g X y p q) := by
      filter_upwards [hg.open_domain.mem_nhds hx] with y hy
      exact covDerivCovec4_killing_skew hg hX hy p q
    rw [pderiv4_eq_of_eventuallyEq hev m, pderiv4_neg m]
    simp_rw [covDerivCovec4_killing_skew hg hX hx p _,
             covDerivCovec4_killing_skew hg hX hx _ q]
    simp only [Fin.sum_univ_four]; ring
  have h1 := hric u a b
  have h2 := hric a b u
  have h3 := hric b u a
  have hs_abu := hDF_skew a b u
  have hs_bau := hDF_skew b a u
  have hs_uba := hDF_skew u b a
  have hsum_R :
      (-∑ s : Fin 4, riemannLow4 g x s b u a * X x s) -
      (-∑ s : Fin 4, riemannLow4 g x s u a b * X x s) +
      (-∑ s : Fin 4, riemannLow4 g x s a b u * X x s) =
      2 * ∑ s : Fin 4, riemannLow4 g x b a u s * X x s := by
    have hpt : ∀ s : Fin 4,
        -riemannLow4 g x s b u a + riemannLow4 g x s u a b - riemannLow4 g x s a b u =
          2 * riemannLow4 g x b a u s := by
      intro s
      have hb := riemannLow4_bianchi1 hg hx s b u a
      have hp := riemannLow4_pair_symm hg hx s u a b
      have hs1 := riemannLow4_skew12 hg hx a b s u
      have hs2 := riemannLow4_skew34 g x b a s u
      linarith
    calc
      (-∑ s : Fin 4, riemannLow4 g x s b u a * X x s) -
          (-∑ s : Fin 4, riemannLow4 g x s u a b * X x s) +
          (-∑ s : Fin 4, riemannLow4 g x s a b u * X x s)
        = ∑ s : Fin 4,
            (-riemannLow4 g x s b u a + riemannLow4 g x s u a b - riemannLow4 g x s a b u) *
              X x s := by
          simp only [Fin.sum_univ_four]; ring
      _ = ∑ s : Fin 4, (2 * riemannLow4 g x b a u s) * X x s := by
          refine Finset.sum_congr rfl fun s _ => by rw [hpt s]
      _ = 2 * ∑ s : Fin 4, riemannLow4 g x b a u s * X x s := by
          simp only [Fin.sum_univ_four]; ring
  change DF u a b = _
  linarith

/-- Difference of two Killing fields on `(U, g)` is a Killing field on `(U, g)`. -/
lemma isKillingField4_sub {g : Sym2Field4} {Z₁ Z₂ : VecField4} {U : Set Vec4}
    (hU : IsOpen U) (h₁ : IsKillingField4 Z₁ g U) (h₂ : IsKillingField4 Z₂ g U) :
    IsKillingField4 (fun x => Z₁ x - Z₂ x) g U where
  smooth := fun μ => (h₁.smooth μ).sub (h₂.smooth μ)
  killing := by
    intro x hx μ ν
    have hd1 : ∀ ρ : Fin 4, DifferentiableAt ℝ (fun y => Z₁ y ρ) x := fun ρ =>
      (((h₁.smooth ρ).contDiffAt (hU.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
    have hd2 : ∀ ρ : Fin 4, DifferentiableAt ℝ (fun y => Z₂ y ρ) x := fun ρ =>
      (((h₂.smooth ρ).contDiffAt (hU.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
    have hk1 := h₁.killing x hx μ ν
    have hk2 := h₂.killing x hx μ ν
    unfold lieDerivMetric4 at hk1 hk2 ⊢
    simp only [Pi.sub_apply]
    simp_rw [pderiv4_sub (hd1 _) (hd2 _) μ, pderiv4_sub (hd1 _) (hd2 _) ν]
    simp only [Fin.sum_univ_four] at hk1 hk2 ⊢
    linarith

/-- **Gronwall Killing Jet Uniqueness on Connected Open Domains** (Radu `arXiv:2609.23872v3`,
eqs. `(2.54)`–`(2.55)`): if two smooth Killing vector fields `Z₁, Z₂` on a connected open domain
`U ⊆ ℝ⁴` satisfy `Z₁(p₀) = Z₂(p₀)` and `D Z₁♭(p₀) = D Z₂♭(p₀)` at a single point `p₀ ∈ U`, then
`Z₁ = Z₂` throughout `U`. -/
theorem killing_eq_on_connected_of_jet_eq {g : Sym2Field4} {Z₁ Z₂ : VecField4} {U : Set Vec4}
    (hg : IsSmoothLorentzianMetric4 g U) (hU_conn : IsPreconnected U)
    (hZ₁ : IsKillingField4 Z₁ g U) (hZ₂ : IsKillingField4 Z₂ g U)
    {p₀ : Vec4} (hp₀ : p₀ ∈ U)
    (hval : Z₁ p₀ = Z₂ p₀)
    (hcov : ∀ a b : Fin 4, covDerivCovec4 g Z₁ p₀ a b = covDerivCovec4 g Z₂ p₀ a b) :
    ∀ x ∈ U, Z₁ x = Z₂ x := by
  let Z : VecField4 := fun y => Z₁ y - Z₂ y
  have hZ : IsKillingField4 Z g U := isKillingField4_sub hg.open_domain hZ₁ hZ₂
  let ξ : Vec4 → Vec4 := fun y => covectorLower4 g Z y
  let F : Vec4 → Fin 4 → Fin 4 → ℝ := fun y a b => covDerivCovec4 g Z y a b
  let E_pt : Vec4 → ℝ := fun y =>
    (∑ b : Fin 4, (ξ y b) ^ 2) + (∑ a : Fin 4, ∑ b : Fin 4, (F y a b) ^ 2)
  have hξ_cd : ∀ b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ξ y b) U := fun b =>
    ContDiffOn.sum fun μ _ => (hg.smooth b μ).mul (hZ.smooth μ)
  have hdet_ne : ∀ y ∈ U, (g y).det ≠ 0 :=
    fun y hy => ne_of_lt (hg.lorentzian y hy).det_neg
  have hF_cd : ∀ a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => F y a b) U := fun a b =>
    (contDiffOn_pderiv4_top a hg.open_domain (hξ_cd b)).sub
      (ContDiffOn.sum fun σ _ =>
        (contDiffOn_christoffel4 hg.open_domain hg.smooth hdet_ne σ a b).mul (hξ_cd σ))
  have hE_cont : ContinuousOn E_pt U :=
    ( continuousOn_finsetSum _ fun b _ => ((hξ_cd b).continuousOn).pow 2 ).add
      ( continuousOn_finsetSum _ fun a _ =>
          continuousOn_finsetSum _ fun b _ => ((hF_cd a b).continuousOn).pow 2 )
  have hE_nonneg : ∀ y : Vec4, 0 ≤ E_pt y := fun y =>
    add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hp₀_E0 : E_pt p₀ = 0 := by
    have hZ0 : Z p₀ = 0 := sub_eq_zero.mpr hval
    have hξ0 : ∀ b : Fin 4, ξ p₀ b = 0 := fun b => by
      dsimp [ξ, covectorLower4]; rw [hZ0]; simp
    have hF0 : ∀ a b : Fin 4, F p₀ a b = 0 := fun a b => by
      have hsub : F p₀ a b = covDerivCovec4 g Z₁ p₀ a b - covDerivCovec4 g Z₂ p₀ a b := by
        dsimp [F]
        unfold covDerivCovec4
        have hd1 : DifferentiableAt ℝ (fun y => covectorLower4 g Z₁ y b) p₀ :=
          ((((ContDiffOn.sum fun μ _ => (hg.smooth b μ).mul (hZ₁.smooth μ)).contDiffAt
            (hg.open_domain.mem_nhds hp₀)).of_le (by simp)).differentiableAt one_ne_zero)
        have hd2 : DifferentiableAt ℝ (fun y => covectorLower4 g Z₂ y b) p₀ :=
          ((((ContDiffOn.sum fun μ _ => (hg.smooth b μ).mul (hZ₂.smooth μ)).contDiffAt
            (hg.open_domain.mem_nhds hp₀)).of_le (by simp)).differentiableAt one_ne_zero)
        have hlow_sub_all : ∀ σ : Fin 4, ∀ y : Vec4,
            covectorLower4 g Z y σ = covectorLower4 g Z₁ y σ - covectorLower4 g Z₂ y σ := by
          intro σ y; unfold covectorLower4; simp [Z, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
        have hlow_sub : (fun y => covectorLower4 g Z y b) =
            fun y => covectorLower4 g Z₁ y b - covectorLower4 g Z₂ y b := by
          ext y; exact hlow_sub_all b y
        rw [hlow_sub, pderiv4_sub hd1 hd2 a]
        simp_rw [hlow_sub_all _ p₀]
        simp only [Fin.sum_univ_four]; ring
      rw [hsub, hcov a b, sub_self]
    dsimp [E_pt]; simp [hξ0, hF0]
  -- Show `A := {y ∈ U | E_pt y = 0}` and `B := {y ∈ U | E_pt y ≠ 0}` are both open
  let A : Set Vec4 := {y ∈ U | E_pt y = 0}
  let B : Set Vec4 := {y ∈ U | E_pt y ≠ 0}
  have hB_open : IsOpen B := by
    rw [Metric.isOpen_iff]
    intro z hz
    obtain ⟨r₁, hr₁, hsub1⟩ := Metric.isOpen_iff.mp hg.open_domain z hz.1
    have hc_at : ContinuousAt E_pt z := hE_cont.continuousAt (hg.open_domain.mem_nhds hz.1)
    obtain ⟨r₂, hr₂, hne2⟩ := Metric.eventually_nhds_iff.mp (hc_at.eventually_ne hz.2)
    refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun w hw => ?_⟩
    exact ⟨hsub1 (Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp hw) (min_le_left _ _))),
      hne2 (lt_of_lt_of_le (Metric.mem_ball.mp hw) (min_le_right _ _))⟩
  have hA_open : IsOpen A := by
    rw [Metric.isOpen_iff]
    intro z hz
    obtain ⟨R, hR_pos, hR_sub⟩ := Metric.isOpen_iff.mp hg.open_domain z hz.1
    let r : ℝ := R / 2
    have hr_pos : 0 < r := half_pos hR_pos
    have hK_sub : Metric.closedBall z r ⊆ U :=
      Subset.trans (Metric.closedBall_subset_ball (half_lt_self hR_pos)) hR_sub
    have hK_comp : IsCompact (Metric.closedBall z r) := isCompact_closedBall z r
    -- Uniform bound `M_coeff` on `|Γ^τ_{ua}|` and `|R_{baus} (g⁻¹)_{sp}|` on `closedBall z r`
    let coeff_fn : Vec4 → ℝ := fun y =>
      (∑ τ : Fin 4, ∑ u : Fin 4, ∑ a : Fin 4, |christoffel4 g y τ u a|) +
      (∑ b : Fin 4, ∑ a : Fin 4, ∑ u : Fin 4, ∑ p : Fin 4,
        |∑ s : Fin 4, riemannLow4 g y b a u s * (g y)⁻¹ s p|)
    have hcoeff_cont : ContinuousOn coeff_fn U := by
      have hc1 : ContinuousOn
          (fun y => ∑ τ : Fin 4, ∑ u : Fin 4, ∑ a : Fin 4, |christoffel4 g y τ u a|) U :=
        continuousOn_finsetSum _ fun τ _ => continuousOn_finsetSum _ fun u _ =>
          continuousOn_finsetSum _ fun a _ =>
            ((contDiffOn_christoffel4 hg.open_domain hg.smooth hdet_ne τ u a).continuousOn).abs
      have hc2 : ContinuousOn
          (fun y => ∑ b : Fin 4, ∑ a : Fin 4, ∑ u : Fin 4, ∑ p : Fin 4,
            |∑ s : Fin 4, riemannLow4 g y b a u s * (g y)⁻¹ s p|) U := by
        refine continuousOn_finsetSum _ fun b _ => continuousOn_finsetSum _ fun a _ =>
          continuousOn_finsetSum _ fun u _ => continuousOn_finsetSum _ fun p _ => ?_
        refine (continuousOn_finsetSum _ fun s _ => ?_).abs
        have hriem_c : ContinuousOn (fun y => riemannLow4 g y b a u s) U :=
          continuousOn_finsetSum _ fun k _ =>
            ((hg.smooth b k).continuousOn).mul
              ((contDiffOn_riemann4 hg.open_domain hg.smooth hdet_ne k a u s).continuousOn)
        have hinv_c : ContinuousOn (fun y => (g y)⁻¹ s p) U := fun y hy =>
          ((contDiffAt_matrix_inv_entry4
            (fun i j => (hg.smooth i j).contDiffAt (hg.open_domain.mem_nhds hy))
            (hdet_ne y hy) s p).continuousAt).continuousWithinAt
        exact hriem_c.mul hinv_c
      exact hc1.add hc2
    obtain ⟨y_max, hy_max, hmax⟩ :=
      hK_comp.exists_isMaxOn ⟨z, Metric.mem_closedBall_self (le_of_lt hr_pos)⟩
        (hcoeff_cont.mono hK_sub)
    let M_c : ℝ := 1 + coeff_fn y_max
    have hMc_pos : 0 < M_c := by
      have h0 : 0 ≤ coeff_fn y_max := by
        dsimp [coeff_fn]
        exact add_nonneg
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
            Finset.sum_nonneg fun _ _ => abs_nonneg _)
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
            Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      dsimp [M_c]; linarith
    refine ⟨r, hr_pos, fun w hw => ⟨hK_sub (Metric.ball_subset_closedBall hw), ?_⟩⟩
    -- Gronwall along `γ(t) = (1 - t) • z + t • w` for `t ∈ [0, 1]`
    let v : Vec4 := w - z
    let γ : ℝ → Vec4 := fun t => z + t • v
    have hγ_in_K : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Metric.closedBall z r := by
      intro t ht
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hdiff : γ t - z = t • (w - z) := by dsimp [γ, v]; abel
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      have hw_lt : ‖w - z‖ < r := by simpa [dist_eq_norm] using Metric.mem_ball.mp hw
      nlinarith [ht.2, norm_nonneg (w - z)]
    have hv_bound : ∀ u : Fin 4, |v u| ≤ r := by
      intro u
      have h1 : |v u| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v u
      have h2 : ‖v‖ < r := by simpa [v, dist_eq_norm] using Metric.mem_ball.mp hw
      linarith
    let C_lip : ℝ := 2000 * (1 + r) * (1 + M_c)
    let e_curve : ℝ → ℝ := fun t => E_pt (γ t)
    have hγ_deriv : ∀ t : ℝ, ∀ μ : Fin 4, HasDerivAt (fun s => γ s μ) (v μ) t := by
      intro t μ
      simpa [γ, Pi.add_apply, Pi.smul_apply] using
        ((hasDerivAt_id' t).mul_const (v μ)).const_add (z μ)
    let de_curve : ℝ → ℝ := fun t =>
      (∑ b : Fin 4, 2 * (ξ (γ t) b *
          (∑ u : Fin 4, v u * pderiv4 u (fun y => ξ y b) (γ t)))) +
       (∑ a : Fin 4, ∑ b : Fin 4, 2 * (F (γ t) a b *
          (∑ u : Fin 4, v u * pderiv4 u (fun y => F y a b) (γ t))))
    have he_hasDeriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt e_curve (de_curve t) t := by
      intro t ht
      have hyU : γ t ∈ U := hK_sub (hγ_in_K t ht)
      have hξ_d : ∀ b : Fin 4,
          HasDerivAt (fun s => ξ (γ s) b)
            (∑ u : Fin 4, v u * pderiv4 u (fun y => ξ y b) (γ t)) t :=
        fun b => hasDerivAt_comp_vec4_curve
          ((((hξ_cd b).contDiffAt (hg.open_domain.mem_nhds hyU)).of_le
            (by simp)).differentiableAt one_ne_zero) (hγ_deriv t)
      have hF_d : ∀ a b : Fin 4,
          HasDerivAt (fun s => F (γ s) a b)
            (∑ u : Fin 4, v u * pderiv4 u (fun y => F y a b) (γ t)) t :=
        fun a b => hasDerivAt_comp_vec4_curve
          ((((hF_cd a b).contDiffAt (hg.open_domain.mem_nhds hyU)).of_le
            (by simp)).differentiableAt one_ne_zero) (hγ_deriv t)
      dsimp only [e_curve, E_pt, de_curve]
      refine (HasDerivAt.fun_sum fun b _ => ?_).add
        (HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ => ?_)
      · have hmul : HasDerivAt (fun s => ξ (γ s) b * ξ (γ s) b)
            (2 * (ξ (γ t) b * ∑ u : Fin 4, v u * pderiv4 u (fun y => ξ y b) (γ t))) t :=
          ((hξ_d b).fun_mul (hξ_d b)).congr_deriv (by ring)
        simpa only [← sq] using hmul
      · have hmul : HasDerivAt (fun s => F (γ s) a b * F (γ s) a b)
            (2 * (F (γ t) a b * ∑ u : Fin 4, v u * pderiv4 u (fun y => F y a b) (γ t))) t :=
          ((hF_d a b).fun_mul (hF_d a b)).congr_deriv (by ring)
        simpa only [← sq] using hmul
    have he_deriv_le : ∀ t ∈ Set.Icc (0 : ℝ) 1, de_curve t ≤ C_lip * e_curve t := by
      intro t ht
      have hyU : γ t ∈ U := hK_sub (hγ_in_K t ht)
      have hyK : γ t ∈ Metric.closedBall z r := hγ_in_K t ht
      let y := γ t
      have hp_ξ : ∀ u b : Fin 4,
          pderiv4 u (fun y' => ξ y' b) y =
            F y u b + ∑ τ : Fin 4, christoffel4 g y τ u b * ξ y τ := by
        intro u b
        dsimp [F, ξ]; unfold covDerivCovec4; ring
      have hu_det : IsUnit (g y).det :=
        isUnit_iff_ne_zero.mpr (ne_of_lt (hg.lorentzian y hyU).det_neg)
      have hZ_from_ξ : ∀ s : Fin 4, Z y s = ∑ p : Fin 4, (g y)⁻¹ s p * ξ y p := by
        intro s
        have hinv_m : (g y)⁻¹ * g y = 1 := Matrix.nonsing_inv_mul (g y) hu_det
        calc
          Z y s = ∑ q : Fin 4, ((g y)⁻¹ * g y) s q * Z y q := by
                  rw [hinv_m]; simp [Matrix.one_apply]
          _ = ∑ p : Fin 4, (g y)⁻¹ s p * ξ y p := by
                  dsimp [ξ, covectorLower4]
                  simp only [Matrix.mul_apply, Fin.sum_univ_four]; ring
      have hp_F : ∀ u a b : Fin 4,
          pderiv4 u (fun y' => F y' a b) y =
            (∑ τ : Fin 4, (christoffel4 g y τ u a * F y τ b +
                           christoffel4 g y τ u b * F y a τ)) +
            (∑ p : Fin 4, (∑ s : Fin 4, riemannLow4 g y b a u s * (g y)⁻¹ s p) * ξ y p) := by
        intro u a b
        have hk := kostant_killing_second_covDeriv4 hg hZ hyU u a b
        change pderiv4 u (fun y' => F y' a b) y -
          ∑ τ : Fin 4, (christoffel4 g y τ u a * F y τ b +
                        christoffel4 g y τ u b * F y a τ) =
          ∑ s : Fin 4, riemannLow4 g y b a u s * Z y s at hk
        simp_rw [hZ_from_ξ] at hk
        have hswap_p :
            (∑ s : Fin 4, riemannLow4 g y b a u s * ∑ p : Fin 4, (g y)⁻¹ s p * ξ y p) =
            ∑ p : Fin 4, (∑ s : Fin 4, riemannLow4 g y b a u s * (g y)⁻¹ s p) * ξ y p := by
          simp only [Fin.sum_univ_four]; ring
        rw [hswap_p] at hk
        linarith
      have hcoeff_le_Mc : coeff_fn y ≤ M_c := by
        have hle : coeff_fn y ≤ coeff_fn y_max := hmax hyK
        dsimp [M_c]; linarith
      have hΓ_le : ∀ τ u a : Fin 4, |christoffel4 g y τ u a| ≤ M_c := by
        intro τ u a
        have h1 : |christoffel4 g y τ u a| ≤
            ∑ τ' : Fin 4, ∑ u' : Fin 4, ∑ a' : Fin 4, |christoffel4 g y τ' u' a'| := by
          have ha1 := Finset.single_le_sum (f := fun a' : Fin 4 => |christoffel4 g y τ u a'|)
            (fun _ _ => abs_nonneg _) (Finset.mem_univ a)
          have hu1 := Finset.single_le_sum
            (f := fun u' : Fin 4 => ∑ a' : Fin 4, |christoffel4 g y τ u' a'|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ u)
          have hτ1 := Finset.single_le_sum
            (f := fun τ' : Fin 4 => ∑ u' : Fin 4, ∑ a' : Fin 4, |christoffel4 g y τ' u' a'|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
            (Finset.mem_univ τ)
          exact le_trans ha1 (le_trans hu1 hτ1)
        have h2 : 0 ≤ ∑ b' : Fin 4, ∑ a' : Fin 4, ∑ u' : Fin 4, ∑ p' : Fin 4,
            |∑ s : Fin 4, riemannLow4 g y b' a' u' s * (g y)⁻¹ s p'| :=
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
            Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
        dsimp [coeff_fn] at hcoeff_le_Mc
        linarith
      have hR_le : ∀ b a u p : Fin 4,
          |∑ s : Fin 4, riemannLow4 g y b a u s * (g y)⁻¹ s p| ≤ M_c := by
        intro b a u p
        have h1 : |∑ s : Fin 4, riemannLow4 g y b a u s * (g y)⁻¹ s p| ≤
            ∑ b' : Fin 4, ∑ a' : Fin 4, ∑ u' : Fin 4, ∑ p' : Fin 4,
              |∑ s : Fin 4, riemannLow4 g y b' a' u' s * (g y)⁻¹ s p'| := by
          have hp1 := Finset.single_le_sum
            (f := fun p' : Fin 4 => |∑ s : Fin 4, riemannLow4 g y b a u s * (g y)⁻¹ s p'|)
            (fun _ _ => abs_nonneg _) (Finset.mem_univ p)
          have hu1 := Finset.single_le_sum
            (f := fun u' : Fin 4 => ∑ p' : Fin 4,
              |∑ s : Fin 4, riemannLow4 g y b a u' s * (g y)⁻¹ s p'|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ u)
          have ha1 := Finset.single_le_sum
            (f := fun a' : Fin 4 => ∑ u' : Fin 4, ∑ p' : Fin 4,
              |∑ s : Fin 4, riemannLow4 g y b a' u' s * (g y)⁻¹ s p'|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
            (Finset.mem_univ a)
          have hb1 := Finset.single_le_sum
            (f := fun b' : Fin 4 => ∑ a' : Fin 4, ∑ u' : Fin 4, ∑ p' : Fin 4,
              |∑ s : Fin 4, riemannLow4 g y b' a' u' s * (g y)⁻¹ s p'|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
              Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ b)
          exact le_trans hp1 (le_trans hu1 (le_trans ha1 hb1))
        have h2 : 0 ≤ ∑ τ' : Fin 4, ∑ u' : Fin 4, ∑ a' : Fin 4, |christoffel4 g y τ' u' a'| :=
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
            Finset.sum_nonneg fun _ _ => abs_nonneg _
        dsimp [coeff_fn] at hcoeff_le_Mc
        linarith
      let K0 : ℝ := r * (1 + M_c)
      have hK0_pos : 0 < K0 := mul_pos hr_pos (by linarith)
      have hξ_sq_le : ∀ b : Fin 4, (ξ y b) ^ 2 ≤ e_curve t := fun b => by
        dsimp [e_curve, E_pt]
        have h1 : (ξ y b) ^ 2 ≤ ∑ b' : Fin 4, (ξ y b') ^ 2 :=
          Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ b)
        have h2 : 0 ≤ ∑ a' : Fin 4, ∑ b' : Fin 4, (F y a' b') ^ 2 :=
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
        linarith
      have hF_sq_le : ∀ a b : Fin 4, (F y a b) ^ 2 ≤ e_curve t := fun a b => by
        dsimp [e_curve, E_pt]
        have h1 : (F y a b) ^ 2 ≤ ∑ a' : Fin 4, ∑ b' : Fin 4, (F y a' b') ^ 2 :=
          le_trans (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ b))
            (Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
              (Finset.mem_univ a))
        have h2 : 0 ≤ ∑ b' : Fin 4, (ξ y b') ^ 2 :=
          Finset.sum_nonneg fun _ _ => sq_nonneg _
        linarith
      have h2xy_E : ∀ (c X Y : ℝ), |c| ≤ K0 → X ^ 2 ≤ e_curve t → Y ^ 2 ≤ e_curve t →
          2 * X * (c * Y) ≤ 2 * K0 * e_curve t := by
        intro c X Y hc hX hY
        have hprod : 2 * |X * Y| ≤ X ^ 2 + Y ^ 2 := by
          have := sq_nonneg (|X| - |Y|)
          have hX2 : |X| ^ 2 = X ^ 2 := sq_abs X
          have hY2 : |Y| ^ 2 = Y ^ 2 := sq_abs Y
          rw [abs_mul]
          nlinarith [abs_nonneg X, abs_nonneg Y]
        have h1 : 2 * X * (c * Y) ≤ |c| * (2 * |X * Y|) := by
          have habs : 2 * X * (c * Y) ≤ |2 * X * (c * Y)| := le_abs_self _
          have heq_abs : |2 * X * (c * Y)| = |c| * (2 * |X * Y|) := by
            rw [show 2 * X * (c * Y) = c * (2 * (X * Y)) by ring,
                abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          linarith
        have hnn : 0 ≤ X ^ 2 + Y ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
        nlinarith [abs_nonneg c]
      dsimp only [de_curve]
      change (∑ b : Fin 4, 2 * (ξ y b * (∑ u : Fin 4, v u * pderiv4 u (fun y' => ξ y' b) y))) +
        (∑ a : Fin 4, ∑ b : Fin 4, 2 * (F y a b *
          (∑ u : Fin 4, v u * pderiv4 u (fun y' => F y' a b) y))) ≤ C_lip * e_curve t
      simp_rw [hp_ξ, hp_F]
      have hpart1 :
          (∑ b : Fin 4, 2 * (ξ y b *
            (∑ u : Fin 4, v u * (F y u b + ∑ τ : Fin 4, christoffel4 g y τ u b * ξ y τ)))) ≤
          160 * K0 * e_curve t := by
        have hbu : ∀ b u : Fin 4,
            2 * (ξ y b * (v u * (F y u b + ∑ τ : Fin 4, christoffel4 g y τ u b * ξ y τ))) ≤
              10 * K0 * e_curve t := by
          intro b u
          have hvu : |v u| ≤ K0 := by dsimp [K0]; nlinarith [hv_bound u, hMc_pos]
          have h0 := h2xy_E (v u) (ξ y b) (F y u b) hvu (hξ_sq_le b) (hF_sq_le u b)
          have hτ : ∀ τ : Fin 4,
              2 * ξ y b * ((v u * christoffel4 g y τ u b) * ξ y τ) ≤ 2 * K0 * e_curve t := by
            intro τ
            have hcτ : |v u * christoffel4 g y τ u b| ≤ K0 := by
              dsimp [K0]; rw [abs_mul]
              nlinarith [hv_bound u, hΓ_le τ u b, abs_nonneg (v u),
                abs_nonneg (christoffel4 g y τ u b), hr_pos, hMc_pos]
            exact h2xy_E _ (ξ y b) (ξ y τ) hcτ (hξ_sq_le b) (hξ_sq_le τ)
          have hexp :
              2 * (ξ y b * (v u * (F y u b + ∑ τ : Fin 4, christoffel4 g y τ u b * ξ y τ))) =
                2 * ξ y b * (v u * F y u b) +
                ∑ τ : Fin 4, 2 * ξ y b * ((v u * christoffel4 g y τ u b) * ξ y τ) := by
            simp only [Fin.sum_univ_four]; ring
          rw [hexp]
          have hsumτ :
              (∑ τ : Fin 4, 2 * ξ y b * ((v u * christoffel4 g y τ u b) * ξ y τ)) ≤
                8 * K0 * e_curve t := by
            have hsτ := Finset.sum_le_sum fun τ (_ : τ ∈ Finset.univ) => hτ τ
            have hc8 : (∑ _τ : Fin 4, 2 * K0 * e_curve t) = 8 * K0 * e_curve t := by simp; ring
            linarith
          linarith
        have hb : ∀ b : Fin 4,
            2 * (ξ y b *
              (∑ u : Fin 4, v u * (F y u b + ∑ τ : Fin 4, christoffel4 g y τ u b * ξ y τ))) ≤
              40 * K0 * e_curve t := by
          intro b
          rw [Finset.mul_sum, Finset.mul_sum]
          have hle := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) => hbu b u
          have hconst : (∑ _u : Fin 4, 10 * K0 * e_curve t) = 40 * K0 * e_curve t := by
            simp; ring
          have hlhs :
              (∑ u : Fin 4, 2 * (ξ y b * (v u * (F y u b + ∑ τ : Fin 4, christoffel4 g y τ u b * ξ y τ)))) =
              ∑ x : Fin 4, 2 * (ξ y b * (v x * (F y x b + ∑ τ : Fin 4, christoffel4 g y τ x b * ξ y τ))) := rfl
          linarith
        have hle := Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) => hb b
        have hconst : (∑ _b : Fin 4, 40 * K0 * e_curve t) = 160 * K0 * e_curve t := by
          simp; ring
        linarith
      have hpart2 :
          (∑ a : Fin 4, ∑ b : Fin 4, 2 * (F y a b *
            (∑ u : Fin 4, v u *
              ((∑ τ : Fin 4, (christoffel4 g y τ u a * F y τ b +
                              christoffel4 g y τ u b * F y a τ)) +
               (∑ p : Fin 4, (∑ s : Fin 4, riemannLow4 g y b a u s * (g y)⁻¹ s p) * ξ y p))))) ≤
          1536 * K0 * e_curve t := by
        have habu : ∀ a b u : Fin 4,
            2 * (F y a b * (v u *
              ((∑ τ : Fin 4, (christoffel4 g y τ u a * F y τ b +
                              christoffel4 g y τ u b * F y a τ)) +
               (∑ p : Fin 4, (∑ s : Fin 4, riemannLow4 g y b a u s * (g y)⁻¹ s p) * ξ y p)))) ≤
            24 * K0 * e_curve t := by
          intro a b u
          have h1 : ∀ τ : Fin 4,
              2 * F y a b * ((v u * christoffel4 g y τ u a) * F y τ b) ≤ 2 * K0 * e_curve t := by
            intro τ
            have hc : |v u * christoffel4 g y τ u a| ≤ K0 := by
              dsimp [K0]; rw [abs_mul]
              nlinarith [hv_bound u, hΓ_le τ u a, abs_nonneg (v u),
                abs_nonneg (christoffel4 g y τ u a), hr_pos, hMc_pos]
            exact h2xy_E _ (F y a b) (F y τ b) hc (hF_sq_le a b) (hF_sq_le τ b)
          have h2 : ∀ τ : Fin 4,
              2 * F y a b * ((v u * christoffel4 g y τ u b) * F y a τ) ≤ 2 * K0 * e_curve t := by
            intro τ
            have hc : |v u * christoffel4 g y τ u b| ≤ K0 := by
              dsimp [K0]; rw [abs_mul]
              nlinarith [hv_bound u, hΓ_le τ u b, abs_nonneg (v u),
                abs_nonneg (christoffel4 g y τ u b), hr_pos, hMc_pos]
            exact h2xy_E _ (F y a b) (F y a τ) hc (hF_sq_le a b) (hF_sq_le a τ)
          have h3 : ∀ p : Fin 4,
              2 * F y a b *
                ((v u * (∑ s : Fin 4, riemannLow4 g y b a u s * (g y)⁻¹ s p)) * ξ y p) ≤
                2 * K0 * e_curve t := by
            intro p
            have hc : |v u * (∑ s : Fin 4, riemannLow4 g y b a u s * (g y)⁻¹ s p)| ≤ K0 := by
              dsimp [K0]; rw [abs_mul]
              nlinarith [hv_bound u, hR_le b a u p, abs_nonneg (v u),
                abs_nonneg (∑ s : Fin 4, riemannLow4 g y b a u s * (g y)⁻¹ s p), hr_pos, hMc_pos]
            exact h2xy_E _ (F y a b) (ξ y p) hc (hF_sq_le a b) (hξ_sq_le p)
          have hexp :
              2 * (F y a b * (v u *
                ((∑ τ : Fin 4, (christoffel4 g y τ u a * F y τ b +
                                christoffel4 g y τ u b * F y a τ)) +
                 (∑ p : Fin 4, (∑ s : Fin 4, riemannLow4 g y b a u s * (g y)⁻¹ s p) * ξ y p)))) =
              (∑ τ : Fin 4, 2 * F y a b * ((v u * christoffel4 g y τ u a) * F y τ b)) +
              (∑ τ : Fin 4, 2 * F y a b * ((v u * christoffel4 g y τ u b) * F y a τ)) +
              (∑ p : Fin 4, 2 * F y a b *
                ((v u * (∑ s : Fin 4, riemannLow4 g y b a u s * (g y)⁻¹ s p)) * ξ y p)) := by
            simp only [Fin.sum_univ_four]; ring
          rw [hexp]
          have hs1 := Finset.sum_le_sum fun τ (_ : τ ∈ Finset.univ) => h1 τ
          have hs2 := Finset.sum_le_sum fun τ (_ : τ ∈ Finset.univ) => h2 τ
          have hs3 := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) => h3 p
          have hc8 : (∑ _i : Fin 4, 2 * K0 * e_curve t) = 8 * K0 * e_curve t := by
            simp; ring
          linarith
        have hab : ∀ a b : Fin 4,
            2 * (F y a b *
              (∑ u : Fin 4, v u *
                ((∑ τ : Fin 4, (christoffel4 g y τ u a * F y τ b +
                                christoffel4 g y τ u b * F y a τ)) +
                 (∑ p : Fin 4, (∑ s : Fin 4, riemannLow4 g y b a u s * (g y)⁻¹ s p) * ξ y p)))) ≤
              96 * K0 * e_curve t := by
          intro a b
          rw [Finset.mul_sum, Finset.mul_sum]
          have hle := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) => habu a b u
          have hc : (∑ _u : Fin 4, 24 * K0 * e_curve t) = 96 * K0 * e_curve t := by
            simp; ring
          linarith
        have ha : ∀ a : Fin 4,
            (∑ b : Fin 4, 2 * (F y a b *
              (∑ u : Fin 4, v u *
                ((∑ τ : Fin 4, (christoffel4 g y τ u a * F y τ b +
                                christoffel4 g y τ u b * F y a τ)) +
                 (∑ p : Fin 4, (∑ s : Fin 4, riemannLow4 g y b a u s * (g y)⁻¹ s p) * ξ y p))))) ≤
              384 * K0 * e_curve t := by
          intro a
          have hle := Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) => hab a b
          have hc : (∑ _b : Fin 4, 96 * K0 * e_curve t) = 384 * K0 * e_curve t := by
            simp; ring
          linarith
        have hle := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => ha a
        have hc : (∑ _a : Fin 4, 384 * K0 * e_curve t) = 1536 * K0 * e_curve t := by
          simp; ring
        linarith
      have hK0_le : 1696 * K0 ≤ C_lip := by
        dsimp [K0, C_lip]
        nlinarith [hr_pos, hMc_pos]
      have he_nn : 0 ≤ e_curve t := hE_nonneg y
      nlinarith
    -- Now `φ(t) := Real.exp (-C_lip * t) * e_curve t` is antitone on `[0, 1]`!
    let φ : ℝ → ℝ := fun t => Real.exp (-C_lip * t) * e_curve t
    let dφ_fn : ℝ → ℝ := fun t =>
      (-C_lip * Real.exp (-C_lip * t)) * e_curve t + Real.exp (-C_lip * t) * de_curve t
    have hφ_hd : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (dφ_fn t) t := by
      intro t ht
      have hlin : HasDerivAt (fun s : ℝ => -C_lip * s) (-C_lip) t := by
        simpa only [mul_one] using (hasDerivAt_id' t).const_mul (-C_lip)
      have hexp_d : HasDerivAt (fun s : ℝ => Real.exp (-C_lip * s))
          (-C_lip * Real.exp (-C_lip * t)) t :=
        hlin.exp.congr_deriv (mul_comm _ _)
      exact hexp_d.fun_mul (he_hasDeriv t ht)
    have hφ_cont : ContinuousOn φ (Set.Icc 0 1) :=
      fun t ht => (hφ_hd t ht).continuousAt.continuousWithinAt
    have hφ_diff : DifferentiableOn ℝ φ (interior (Set.Icc (0 : ℝ) 1)) := by
      rw [interior_Icc]
      exact fun t ht =>
        (hφ_hd t ⟨le_of_lt ht.1, le_of_lt ht.2⟩).differentiableAt.differentiableWithinAt
    have hφ_nonpos : ∀ t ∈ interior (Set.Icc (0 : ℝ) 1), deriv φ t ≤ 0 := by
      rw [interior_Icc]
      intro t ht
      have ht_cc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt ht.1, le_of_lt ht.2⟩
      rw [(hφ_hd t ht_cc).deriv]
      dsimp only [dφ_fn]
      have hexp_pos : 0 < Real.exp (-C_lip * t) := Real.exp_pos _
      have hle := he_deriv_le t ht_cc
      nlinarith
    have hanti := antitoneOn_of_deriv_nonpos (convex_Icc (0 : ℝ) 1) hφ_cont hφ_diff hφ_nonpos
    have h10 : φ 1 ≤ φ 0 :=
      hanti (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
    have hγ0 : γ 0 = z := by dsimp only [γ]; rw [zero_smul, add_zero]
    have hφ0 : φ 0 = 0 := by
      dsimp only [φ, e_curve]
      rw [hγ0, hz.2, mul_zero]
    rw [hφ0] at h10
    have hγ1 : γ 1 = w := by dsimp only [γ, v]; rw [one_smul, add_sub_cancel]
    have hφ1 : φ 1 = Real.exp (-C_lip * 1) * E_pt w := by dsimp only [φ, e_curve]; rw [hγ1]
    rw [hφ1] at h10
    have hexp1 : 0 < Real.exp (-C_lip * 1) := Real.exp_pos _
    exact le_antisymm (by nlinarith) (hE_nonneg w)
  -- Connectedness of `U` forces `E_pt x = 0` for every `x ∈ U`, hence `Z₁ x = Z₂ x`!
  intro x hx
  have hEx0 : E_pt x = 0 := by
    by_contra hne
    have hsub : U ⊆ A ∪ B := fun y hy =>
      if h : E_pt y = 0 then Or.inl ⟨hy, h⟩ else Or.inr ⟨hy, h⟩
    have hUA : (U ∩ A).Nonempty := ⟨p₀, hp₀, hp₀, hp₀_E0⟩
    have hUB : (U ∩ B).Nonempty := ⟨x, hx, hx, hne⟩
    obtain ⟨y, -, ⟨-, h1⟩, ⟨-, h2⟩⟩ := hU_conn A B hA_open hB_open hsub hUA hUB
    exact h2 h1
  have hξ_zero : ∀ b : Fin 4, ξ x b = 0 := by
    intro b
    have h1 : (ξ x b) ^ 2 ≤ E_pt x := by
      dsimp [E_pt]
      have ha : (ξ x b) ^ 2 ≤ ∑ b' : Fin 4, (ξ x b') ^ 2 :=
        Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ b)
      have hb : 0 ≤ ∑ a' : Fin 4, ∑ b' : Fin 4, (F x a' b') ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith
    rw [hEx0] at h1
    exact sq_eq_zero_iff.mp (le_antisymm h1 (sq_nonneg _))
  have hu : IsUnit (g x).det := isUnit_iff_ne_zero.mpr (ne_of_lt (hg.lorentzian x hx).det_neg)
  have hZ_zero : Z x = 0 := by
    ext s
    have hinv_m : (g x)⁻¹ * g x = 1 := Matrix.nonsing_inv_mul (g x) hu
    have hs : Z x s = ∑ p : Fin 4, (g x)⁻¹ s p * ξ x p := by
      calc
        Z x s = ∑ q : Fin 4, ((g x)⁻¹ * g x) s q * Z x q := by
                rw [hinv_m]; simp [Matrix.one_apply]
        _ = ∑ p : Fin 4, (g x)⁻¹ s p * ξ x p := by
                dsimp [ξ, covectorLower4]
                simp only [Matrix.mul_apply, Fin.sum_univ_four]; ring
    rw [hs]; simp [hξ_zero]
  exact sub_eq_zero.mp hZ_zero

/-! ### 3. Ernst twist 1-form `ω^X`, vacuum curl vanishing, and Papapetrou–Carter circularity -/

/-- Contravariant Ernst twist dual density `(Dual^X)^α(x) = ∑_{μ,γ,δ} [α μ γ δ] X♭_μ (D_γ X♭)_δ`. -/
def twistDualVec4 (g : Sym2Field4) (X : VecField4) (x : Vec4) (α : Fin 4) : ℝ :=
  ∑ μ : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
    leviCivita4 α μ γ δ * covectorLower4 g X x μ * covDerivCovec4 g X x γ δ

/-- Ernst twist 1-form `ω^X_σ(x) = -(-det g(x))⁻¹/² ∑_α g_{σα}(x) (Dual^X)^α(x)`
(Radu `arXiv:2609.23872v3`, eqs. `(2.10)` & `(3.2)`). -/
def twistOneForm4 (g : Sym2Field4) (X : VecField4) (x : Vec4) (σ : Fin 4) : ℝ :=
  -(Real.sqrt (-(g x).det))⁻¹ * ∑ α : Fin 4, g x σ α * twistDualVec4 g X x α

lemma contDiffOn_twistOneForm4 {g : Sym2Field4} {X : VecField4} {U : Set Vec4}
    (hg : IsSmoothLorentzianMetric4 g U) (hX : IsKillingField4 X g U) (σ : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => twistOneForm4 g X x σ) U := by
  have hdet_ne : ∀ x ∈ U, (g x).det ≠ 0 :=
    fun x hx => ne_of_lt (hg.lorentzian x hx).det_neg
  have hXb : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => covectorLower4 g X x μ) U :=
    fun μ => ContDiffOn.sum fun ρ _ => (hg.smooth μ ρ).mul (hX.smooth ρ)
  have hF : ∀ γ δ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => covDerivCovec4 g X x γ δ) U :=
    fun γ δ =>
      (contDiffOn_pderiv4_top γ hg.open_domain (hXb δ)).sub
        (ContDiffOn.sum fun τ _ =>
          (contDiffOn_christoffel4 hg.open_domain hg.smooth hdet_ne τ γ δ).mul (hXb τ))
  have hDual : ∀ α : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => twistDualVec4 g X x α) U :=
    fun α => ContDiffOn.sum fun μ _ => ContDiffOn.sum fun γ _ => ContDiffOn.sum fun δ _ =>
      (contDiffOn_const.mul (hXb μ)).mul (hF γ δ)
  have hsdet_inv : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => -(Real.sqrt (-(g x).det))⁻¹) U := by
    intro x hx
    have hpos : 0 < -(g x).det := neg_pos.mpr (hg.lorentzian x hx).det_neg
    have hdet_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun z => -(g z).det) x :=
      (contDiffAt_matrix_det4 fun a b =>
        (hg.smooth a b).contDiffAt (hg.open_domain.mem_nhds hx)).neg
    have hsqrt_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun z => Real.sqrt (-(g z).det)) x :=
      (Real.contDiffAt_sqrt (ne_of_gt hpos)).comp x hdet_cd
    exact (hsqrt_cd.inv (ne_of_gt (Real.sqrt_pos.mpr hpos))).neg.contDiffWithinAt
  exact hsdet_inv.mul (ContDiffOn.sum fun α _ => (hg.smooth σ α).mul (hDual α))

/-- Covariant derivative formula for `ω^X_v`:
`D_u ω^X_v = -(-det g)⁻¹/² ∑_α g_{vα} ∑_{μ,c,d} [α μ c d] (F_{uμ} F_{cd} + X♭_μ D_u F_{cd})`. -/
lemma covDeriv_twistOneForm4 {g : Sym2Field4} {X : VecField4} {U : Set Vec4}
    (hg : IsSmoothLorentzianMetric4 g U) (hX : IsKillingField4 X g U)
    {x : Vec4} (hx : x ∈ U) (u v : Fin 4) :
    pderiv4 u (fun y => twistOneForm4 g X y v) x -
      ∑ τ : Fin 4, christoffel4 g x τ u v * twistOneForm4 g X x τ =
    -(Real.sqrt (-(g x).det))⁻¹ *
      ∑ α : Fin 4, g x v α *
        ∑ μ : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
          leviCivita4 α μ c d *
            (covDerivCovec4 g X x u μ * covDerivCovec4 g X x c d +
             covectorLower4 g X x μ *
               (pderiv4 u (fun y => covDerivCovec4 g X y c d) x -
                 ∑ τ : Fin 4, (christoffel4 g x τ u c * covDerivCovec4 g X x τ d +
                               christoffel4 g x τ u d * covDerivCovec4 g X x c τ))) := by
  have hdet_ne : ∀ y ∈ U, (g y).det ≠ 0 :=
    fun y hy => ne_of_lt (hg.lorentzian y hy).det_neg
  have hg_diff : ∀ a b : Fin 4, DifferentiableAt ℝ (fun y => g y a b) x := fun a b =>
    (((hg.smooth a b).contDiffAt (hg.open_domain.mem_nhds hx)).of_le (by simp)).differentiableAt
      one_ne_zero
  have hXb_cd : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => covectorLower4 g X y μ) U :=
    fun μ => ContDiffOn.sum fun ρ _ => (hg.smooth μ ρ).mul (hX.smooth ρ)
  have hXb_diff : ∀ μ : Fin 4, DifferentiableAt ℝ (fun y => covectorLower4 g X y μ) x :=
    fun μ => (((hXb_cd μ).contDiffAt (hg.open_domain.mem_nhds hx)).of_le
      (by simp)).differentiableAt one_ne_zero
  have hF_cd : ∀ γ δ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => covDerivCovec4 g X y γ δ) U :=
    fun γ δ =>
      (contDiffOn_pderiv4_top γ hg.open_domain (hXb_cd δ)).sub
        (ContDiffOn.sum fun τ _ =>
          (contDiffOn_christoffel4 hg.open_domain hg.smooth hdet_ne τ γ δ).mul (hXb_cd τ))
  have hF_diff : ∀ γ δ : Fin 4, DifferentiableAt ℝ (fun y => covDerivCovec4 g X y γ δ) x :=
    fun γ δ => (((hF_cd γ δ).contDiffAt (hg.open_domain.mem_nhds hx)).of_le
      (by simp)).differentiableAt one_ne_zero
  have hDual_diff : ∀ α : Fin 4, DifferentiableAt ℝ (fun y => twistDualVec4 g X y α) x :=
    fun α => DifferentiableAt.fun_sum fun μ _ => DifferentiableAt.fun_sum fun γ _ =>
      DifferentiableAt.fun_sum fun δ _ =>
        ((differentiableAt_const _).fun_mul (hXb_diff μ)).fun_mul (hF_diff γ δ)
  have hV_diff : DifferentiableAt ℝ
      (fun y => ∑ α : Fin 4, g y v α * twistDualVec4 g X y α) x :=
    DifferentiableAt.fun_sum fun α _ => (hg_diff v α).fun_mul (hDual_diff α)
  have hpos : 0 < -(g x).det := neg_pos.mpr (hg.lorentzian x hx).det_neg
  have hsdet_pos : 0 < Real.sqrt (-(g x).det) := Real.sqrt_pos.mpr hpos
  have hsdet_ne : Real.sqrt (-(g x).det) ≠ 0 := ne_of_gt hsdet_pos
  have hsdet_diff : DifferentiableAt ℝ (fun y => Real.sqrt (-(g y).det)) x :=
    (differentiableAt_matrix_det4 hg_diff).neg.sqrt (ne_of_gt hpos)
  -- Express `twistOneForm4` as `-(V / sdet)`
  have hfn : (fun y => twistOneForm4 g X y v) =
      fun y => -((∑ α : Fin 4, g y v α * twistDualVec4 g X y α) / Real.sqrt (-(g y).det)) := by
    ext y; unfold twistOneForm4; ring
  rw [hfn, pderiv4_neg u, pderiv4_div hV_diff hsdet_diff hsdet_ne u,
      pderiv4_sqrt_neg_det4 hg hx u]
  have hd_V :
      pderiv4 u (fun y => ∑ α : Fin 4, g y v α * twistDualVec4 g X y α) x =
        ∑ α : Fin 4,
          (pderiv4 u (fun y => g y v α) x * twistDualVec4 g X x α +
           g x v α * pderiv4 u (fun y => twistDualVec4 g X y α) x) := by
    rw [pderiv4_sum univ (fun α _ => (hg_diff v α).fun_mul (hDual_diff α)) u]
    exact Finset.sum_congr rfl fun α _ => pderiv4_mul (hg_diff v α) (hDual_diff α) u
  have hd_Dual : ∀ α : Fin 4,
      pderiv4 u (fun y => twistDualVec4 g X y α) x =
        ∑ μ : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
          leviCivita4 α μ c d *
            (pderiv4 u (fun y => covectorLower4 g X y μ) x * covDerivCovec4 g X x c d +
             covectorLower4 g X x μ * pderiv4 u (fun y => covDerivCovec4 g X y c d) x) := by
    intro α
    unfold twistDualVec4
    rw [pderiv4_sum univ (fun μ _ => DifferentiableAt.fun_sum fun c _ =>
      DifferentiableAt.fun_sum fun d _ =>
        ((differentiableAt_const _).fun_mul (hXb_diff μ)).fun_mul (hF_diff c d)) u]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [pderiv4_sum univ (fun c _ => DifferentiableAt.fun_sum fun d _ =>
      ((differentiableAt_const _).fun_mul (hXb_diff μ)).fun_mul (hF_diff c d)) u]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [pderiv4_sum univ (fun d _ =>
      ((differentiableAt_const _).fun_mul (hXb_diff μ)).fun_mul (hF_diff c d)) u]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [pderiv4_mul ((differentiableAt_const _).fun_mul (hXb_diff μ)) (hF_diff c d) u,
        pderiv4_mul (differentiableAt_const _) (hXb_diff μ) u, pderiv4_const]
    ring
  rw [hd_V]
  simp_rw [hd_Dual, pderiv4_metric_eq_christoffel_sum hg hx u v _]
  have hd_Xb : ∀ μ : Fin 4,
      pderiv4 u (fun y => covectorLower4 g X y μ) x =
        covDerivCovec4 g X x u μ + ∑ τ : Fin 4, christoffel4 g x τ u μ * covectorLower4 g X x τ := by
    intro μ; unfold covDerivCovec4; ring
  simp_rw [hd_Xb]
  have hpull_chris :
      (∑ τ : Fin 4, christoffel4 g x τ u v * twistOneForm4 g X x τ) =
      -(Real.sqrt (-(g x).det))⁻¹ *
        ∑ α : Fin 4, (∑ τ : Fin 4, christoffel4 g x τ u v * g x τ α) * twistDualVec4 g X x α := by
    unfold twistOneForm4
    have h1 : ∀ τ : Fin 4,
        christoffel4 g x τ u v *
          (-(Real.sqrt (-(g x).det))⁻¹ * ∑ α : Fin 4, g x τ α * twistDualVec4 g X x α) =
        ∑ α : Fin 4, -(Real.sqrt (-(g x).det))⁻¹ *
          ((christoffel4 g x τ u v * g x τ α) * twistDualVec4 g X x α) := by
      intro τ
      rw [← mul_assoc, Finset.mul_sum]
      exact Finset.sum_congr rfl fun α _ => by ring
    simp_rw [h1]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← Finset.mul_sum, Finset.sum_mul]
  rw [hpull_chris]
  have hdiv_factor :
      -(((∑ α : Fin 4,
          ((∑ τ : Fin 4, (christoffel4 g x τ u v * g x τ α + christoffel4 g x τ u α * g x v τ)) *
            twistDualVec4 g X x α +
           g x v α *
            (∑ μ : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
              leviCivita4 α μ c d *
                ((covDerivCovec4 g X x u μ +
                    ∑ τ : Fin 4, christoffel4 g x τ u μ * covectorLower4 g X x τ) *
                  covDerivCovec4 g X x c d +
                 covectorLower4 g X x μ * pderiv4 u (fun y => covDerivCovec4 g X y c d) x)))) *
          Real.sqrt (-(g x).det) -
        (∑ α : Fin 4, g x v α * twistDualVec4 g X x α) *
          (Real.sqrt (-(g x).det) * ∑ τ : Fin 4, christoffel4 g x τ u τ)) /
        Real.sqrt (-(g x).det) ^ 2) -
      (-(Real.sqrt (-(g x).det))⁻¹ *
        ∑ α : Fin 4, (∑ τ : Fin 4, christoffel4 g x τ u v * g x τ α) * twistDualVec4 g X x α) =
      -(Real.sqrt (-(g x).det))⁻¹ *
        ((∑ α : Fin 4, (∑ τ : Fin 4, christoffel4 g x τ u α * g x v τ) * twistDualVec4 g X x α) +
         (∑ α : Fin 4, g x v α *
            (∑ μ : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
              leviCivita4 α μ c d *
                ((covDerivCovec4 g X x u μ +
                    ∑ τ : Fin 4, christoffel4 g x τ u μ * covectorLower4 g X x τ) *
                  covDerivCovec4 g X x c d +
                 covectorLower4 g X x μ * pderiv4 u (fun y => covDerivCovec4 g X y c d) x))) -
         (∑ α : Fin 4, g x v α * twistDualVec4 g X x α) *
          (∑ τ : Fin 4, christoffel4 g x τ u τ)) := by
    have hsplit_g :
        (∑ α : Fin 4,
          ((∑ τ : Fin 4, (christoffel4 g x τ u v * g x τ α + christoffel4 g x τ u α * g x v τ)) *
            twistDualVec4 g X x α +
           g x v α *
            (∑ μ : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
              leviCivita4 α μ c d *
                ((covDerivCovec4 g X x u μ +
                    ∑ τ : Fin 4, christoffel4 g x τ u μ * covectorLower4 g X x τ) *
                  covDerivCovec4 g X x c d +
                 covectorLower4 g X x μ * pderiv4 u (fun y => covDerivCovec4 g X y c d) x)))) =
        (∑ α : Fin 4, (∑ τ : Fin 4, christoffel4 g x τ u v * g x τ α) * twistDualVec4 g X x α) +
        (∑ α : Fin 4, (∑ τ : Fin 4, christoffel4 g x τ u α * g x v τ) * twistDualVec4 g X x α) +
        (∑ α : Fin 4, g x v α *
          (∑ μ : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
            leviCivita4 α μ c d *
              ((covDerivCovec4 g X x u μ +
                  ∑ τ : Fin 4, christoffel4 g x τ u μ * covectorLower4 g X x τ) *
                covDerivCovec4 g X x c d +
               covectorLower4 g X x μ * pderiv4 u (fun y => covDerivCovec4 g X y c d) x))) := by
      simp_rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun α _ => by rw [Finset.sum_add_distrib]; ring
    rw [hsplit_g]
    field_simp [hsdet_ne]
    ring
  rw [hdiv_factor]
  congr 1
  have hswap_ατ :
      (∑ α : Fin 4, (∑ τ : Fin 4, christoffel4 g x τ u α * g x v τ) * twistDualVec4 g X x α) =
      ∑ α : Fin 4, g x v α *
        (∑ τ : Fin 4, christoffel4 g x α u τ * twistDualVec4 g X x τ) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun τ _ => by ring
  rw [hswap_ατ, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [← mul_add, mul_assoc, ← mul_sub]
  congr 1
  unfold twistDualVec4
  -- Contract `A(τ, β) := christoffel4 g x β u τ` via `leviCivita4_trace_contraction4`!
  have htr_α : ∀ μ c d : Fin 4,
      leviCivita4 α μ c d * covectorLower4 g X x μ * covDerivCovec4 g X x c d *
        (∑ τ : Fin 4, christoffel4 g x τ u τ) =
      ∑ τ : Fin 4,
        (christoffel4 g x α u τ * leviCivita4 τ μ c d +
         christoffel4 g x μ u τ * leviCivita4 α τ c d +
         christoffel4 g x c u τ * leviCivita4 α μ τ d +
         christoffel4 g x d u τ * leviCivita4 α μ c τ) *
        covectorLower4 g X x μ * covDerivCovec4 g X x c d := by
    intro μ c d
    have htc := leviCivita4_trace_contraction4 (fun τ β => christoffel4 g x β u τ) α μ c d
    calc
      leviCivita4 α μ c d * covectorLower4 g X x μ * covDerivCovec4 g X x c d *
          (∑ τ : Fin 4, christoffel4 g x τ u τ)
        = ((∑ τ : Fin 4, christoffel4 g x τ u τ) * leviCivita4 α μ c d) *
            covectorLower4 g X x μ * covDerivCovec4 g X x c d := by ring
      _ = _ := by rw [← htc]; simp_rw [Finset.sum_mul]
  simp_rw [Finset.sum_mul, htr_α]
  have hr1 :
      (∑ τ : Fin 4, christoffel4 g x α u τ *
        ∑ μ : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
          leviCivita4 τ μ c d * covectorLower4 g X x μ * covDerivCovec4 g X x c d) =
      ∑ μ : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        ∑ τ : Fin 4, christoffel4 g x α u τ * leviCivita4 τ μ c d *
          covectorLower4 g X x μ * covDerivCovec4 g X x c d := by
    have hmul_in : ∀ τ : Fin 4,
        christoffel4 g x α u τ *
          (∑ μ : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
            leviCivita4 τ μ c d * covectorLower4 g X x μ * covDerivCovec4 g X x c d) =
        ∑ μ : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
          christoffel4 g x α u τ * leviCivita4 τ μ c d *
            covectorLower4 g X x μ * covDerivCovec4 g X x c d := by
      intro τ; simp_rw [Finset.mul_sum, mul_assoc]
    simp_rw [hmul_in]
    exact sum3_comm_first _
  have hr2 :
      (∑ μ : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        ∑ τ : Fin 4, christoffel4 g x μ u τ * leviCivita4 α τ c d *
          covectorLower4 g X x μ * covDerivCovec4 g X x c d) =
      ∑ μ : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        leviCivita4 α μ c d * (∑ τ : Fin 4, christoffel4 g x τ u μ * covectorLower4 g X x τ) *
          covDerivCovec4 g X x c d := by
    have hpull_τ : ∀ μ : Fin 4,
        (∑ c : Fin 4, ∑ d : Fin 4, ∑ τ : Fin 4,
          christoffel4 g x μ u τ * leviCivita4 α τ c d *
            covectorLower4 g X x μ * covDerivCovec4 g X x c d) =
        ∑ τ : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
          christoffel4 g x μ u τ * leviCivita4 α τ c d *
            covectorLower4 g X x μ * covDerivCovec4 g X x c d := by
      intro μ
      have hc0 : ∀ c : Fin 4,
          (∑ d : Fin 4, ∑ τ : Fin 4,
            christoffel4 g x μ u τ * leviCivita4 α τ c d *
              covectorLower4 g X x μ * covDerivCovec4 g X x c d) =
          ∑ τ : Fin 4, ∑ d : Fin 4,
            christoffel4 g x μ u τ * leviCivita4 α τ c d *
              covectorLower4 g X x μ * covDerivCovec4 g X x c d :=
        fun _ => Finset.sum_comm
      simp_rw [hc0]
      exact Finset.sum_comm
    simp_rw [hpull_τ]
    rw [sum2_swap_args]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun τ _ => by ring
  have hr3 :
      (∑ μ : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        ∑ τ : Fin 4, christoffel4 g x c u τ * leviCivita4 α μ τ d *
          covectorLower4 g X x μ * covDerivCovec4 g X x c d) =
      ∑ μ : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        leviCivita4 α μ c d * covectorLower4 g X x μ *
          (∑ τ : Fin 4, christoffel4 g x τ u c * covDerivCovec4 g X x τ d) := by
    refine Finset.sum_congr rfl fun μ _ => ?_
    have hc2 : ∀ c : Fin 4,
        (∑ d : Fin 4, ∑ τ : Fin 4,
          christoffel4 g x c u τ * leviCivita4 α μ τ d *
            covectorLower4 g X x μ * covDerivCovec4 g X x c d) =
        ∑ τ : Fin 4, ∑ d : Fin 4,
          christoffel4 g x c u τ * leviCivita4 α μ τ d *
            covectorLower4 g X x μ * covDerivCovec4 g X x c d :=
      fun _ => Finset.sum_comm
    simp_rw [hc2]
    rw [sum2_swap_args]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun τ _ => by ring
  have hr4 :
      (∑ μ : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        ∑ τ : Fin 4, christoffel4 g x d u τ * leviCivita4 α μ c τ *
          covectorLower4 g X x μ * covDerivCovec4 g X x c d) =
      ∑ μ : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        leviCivita4 α μ c d * covectorLower4 g X x μ *
          (∑ τ : Fin 4, christoffel4 g x τ u d * covDerivCovec4 g X x c τ) := by
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun c _ => ?_
    rw [sum2_swap_args]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun τ _ => by ring
  rw [hr1]
  have hsplit4 :
      (∑ μ : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        ∑ τ : Fin 4,
          (christoffel4 g x α u τ * leviCivita4 τ μ c d +
           christoffel4 g x μ u τ * leviCivita4 α τ c d +
           christoffel4 g x c u τ * leviCivita4 α μ τ d +
           christoffel4 g x d u τ * leviCivita4 α μ c τ) *
          covectorLower4 g X x μ * covDerivCovec4 g X x c d) =
      (∑ μ : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        ∑ τ : Fin 4, christoffel4 g x α u τ * leviCivita4 τ μ c d *
          covectorLower4 g X x μ * covDerivCovec4 g X x c d) +
      (∑ μ : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        ∑ τ : Fin 4, christoffel4 g x μ u τ * leviCivita4 α τ c d *
          covectorLower4 g X x μ * covDerivCovec4 g X x c d) +
      (∑ μ : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        ∑ τ : Fin 4, christoffel4 g x c u τ * leviCivita4 α μ τ d *
          covectorLower4 g X x μ * covDerivCovec4 g X x c d) +
      (∑ μ : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        ∑ τ : Fin 4, christoffel4 g x d u τ * leviCivita4 α μ c τ *
          covectorLower4 g X x μ * covDerivCovec4 g X x c d) := by
    simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun c _ =>
      Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun τ _ => by ring
  rw [hsplit4, hr2, hr3, hr4]
  simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun c _ =>
    Finset.sum_congr rfl fun d _ => by rw [Finset.sum_add_distrib]; ring

/-- Pure `4 × 4` algebraic cancellation of the `F · F` quadratic terms in `D_u ω_v - D_v ω_u`
for any symmetric `g` and skew-symmetric `F`. -/
private lemma twist_curl_FF_cancel4
    (G : Matrix (Fin 4) (Fin 4) ℝ) (hG : G.IsSymm)
    (F : Fin 4 → Fin 4 → ℝ) (hF : ∀ a b, F b a = -F a b)
    (u v : Fin 4) :
    (∑ α : Fin 4, ∑ μ : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
      (G v α * F u μ - G u α * F v μ) * leviCivita4 α μ c d * F c d) = 0 := by
  have hGs : ∀ a b : Fin 4, G b a = G a b := fun a b => by
    have := congr_fun (congr_fun hG a) b
    simpa [Matrix.transpose_apply] using this
  have hF0 : ∀ a : Fin 4, F a a = 0 := fun a => by have := hF a a; linarith
  have hcd : ∀ α μ : Fin 4,
      (∑ c : Fin 4, ∑ d : Fin 4, leviCivita4 α μ c d * F c d) =
      2 * (leviCivita4 α μ 0 1 * F 0 1 + leviCivita4 α μ 0 2 * F 0 2 +
           leviCivita4 α μ 0 3 * F 0 3 + leviCivita4 α μ 1 2 * F 1 2 +
           leviCivita4 α μ 1 3 * F 1 3 + leviCivita4 α μ 2 3 * F 2 3) := by
    intro α μ
    simp only [Fin.sum_univ_four, hF0 0, hF0 1, hF0 2, hF0 3,
               hF 0 1, hF 0 2, hF 0 3, hF 1 2, hF 1 3, hF 2 3]
    have h10 := leviCivita4_swap34 α μ 0 1
    have h20 := leviCivita4_swap34 α μ 0 2
    have h30 := leviCivita4_swap34 α μ 0 3
    have h21 := leviCivita4_swap34 α μ 1 2
    have h31 := leviCivita4_swap34 α μ 1 3
    have h32 := leviCivita4_swap34 α μ 2 3
    have h00 : leviCivita4 α μ 0 0 = 0 := by unfold leviCivita4; ring
    have h11 : leviCivita4 α μ 1 1 = 0 := by unfold leviCivita4; ring
    have h22 : leviCivita4 α μ 2 2 = 0 := by unfold leviCivita4; ring
    have h33 : leviCivita4 α μ 3 3 = 0 := by unfold leviCivita4; ring
    rw [h00, h11, h22, h33, h10, h20, h30, h21, h31, h32]
    ring
  have hfactor :
      (∑ α : Fin 4, ∑ μ : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        (G v α * F u μ - G u α * F v μ) * leviCivita4 α μ c d * F c d) =
      ∑ α : Fin 4, ∑ μ : Fin 4,
        (G v α * F u μ - G u α * F v μ) *
          (∑ c : Fin 4, ∑ d : Fin 4, leviCivita4 α μ c d * F c d) := by
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun μ _ => ?_
    simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [hfactor]
  simp_rw [hcd]
  have hf0 : (⟨0, by decide⟩ : Fin 4) = 0 := rfl
  have hf1 : (⟨1, by decide⟩ : Fin 4) = 1 := rfl
  have hf2 : (⟨2, by decide⟩ : Fin 4) = 2 := rfl
  have hf3 : (⟨3, by decide⟩ : Fin 4) = 3 := rfl
  have hv3 : ((3 : Fin 4).1 : ℝ) = 3 := rfl
  fin_cases u <;> fin_cases v <;>
  · simp only [hf0, hf1, hf2, hf3]
    simp only [Fin.sum_univ_four, leviCivita4, Fin.val_zero, Fin.val_one, Fin.val_two, hv3,
               hGs 1 0, hGs 2 0, hGs 3 0, hGs 2 1, hGs 3 1, hGs 3 2,
               hF0 0, hF0 1, hF0 2, hF0 3,
               hF 0 1, hF 0 2, hF 0 3, hF 1 2, hF 1 3, hF 2 3]
    ring

/-- Pure `4 × 4` trace contraction of a doubly skew 4-tensor `W(r, b, u, s)`
(`W(b, r, u, s) = -W(r, b, u, s)` and `W(r, b, s, u) = -W(r, b, u, s)`):
`∑_{q,r,b,s} ([vqrb] W(r,b,u,s) - [uqrb] W(r,b,v,s)) X^q X^s =
 2 ∑_{q,b,k,s} [uvqb] W(k,b,k,s) X^q X^s`. -/
private lemma twist_curl_W_symm_01
    (W : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hW11 : ∀ r u' s, W r r u' s = 0)
    (hW33 : ∀ r b u', W r b u' u' = 0)
    (hW12 : ∀ r b u' s, W b r u' s = -W r b u' s)
    (hW34 : ∀ r b u' s, W r b s u' = -W r b u' s)
    (q s : Fin 4) :
    2 * (leviCivita4 1 q 0 1 * W 0 1 0 s + leviCivita4 1 q 0 2 * W 0 2 0 s +
         leviCivita4 1 q 0 3 * W 0 3 0 s + leviCivita4 1 q 1 2 * W 1 2 0 s +
         leviCivita4 1 q 1 3 * W 1 3 0 s + leviCivita4 1 q 2 3 * W 2 3 0 s) -
    2 * (leviCivita4 0 q 0 1 * W 0 1 1 s + leviCivita4 0 q 0 2 * W 0 2 1 s +
         leviCivita4 0 q 0 3 * W 0 3 1 s + leviCivita4 0 q 1 2 * W 1 2 1 s +
         leviCivita4 0 q 1 3 * W 1 3 1 s + leviCivita4 0 q 2 3 * W 2 3 1 s) +
    (2 * (leviCivita4 1 s 0 1 * W 0 1 0 q + leviCivita4 1 s 0 2 * W 0 2 0 q +
          leviCivita4 1 s 0 3 * W 0 3 0 q + leviCivita4 1 s 1 2 * W 1 2 0 q +
          leviCivita4 1 s 1 3 * W 1 3 0 q + leviCivita4 1 s 2 3 * W 2 3 0 q) -
     2 * (leviCivita4 0 s 0 1 * W 0 1 1 q + leviCivita4 0 s 0 2 * W 0 2 1 q +
          leviCivita4 0 s 0 3 * W 0 3 1 q + leviCivita4 0 s 1 2 * W 1 2 1 q +
          leviCivita4 0 s 1 3 * W 1 3 1 q + leviCivita4 0 s 2 3 * W 2 3 1 q)) =
    2 * (∑ b : Fin 4, ∑ k : Fin 4, leviCivita4 0 1 q b * W k b k s) +
    2 * (∑ b : Fin 4, ∑ k : Fin 4, leviCivita4 0 1 s b * W k b k q) := by
  have hf0 : (⟨0, by decide⟩ : Fin 4) = 0 := rfl
  have hf1 : (⟨1, by decide⟩ : Fin 4) = 1 := rfl
  have hf2 : (⟨2, by decide⟩ : Fin 4) = 2 := rfl
  have hf3 : (⟨3, by decide⟩ : Fin 4) = 3 := rfl
  have hv3 : ((3 : Fin 4).1 : ℝ) = 3 := rfl
  fin_cases q <;> fin_cases s <;>
  · simp only [hf0, hf1, hf2, hf3]
    simp only [Fin.sum_univ_four, leviCivita4, Fin.val_zero, Fin.val_one, Fin.val_two, hv3,
               hW11, hW33,
               hW12 0 1, hW12 0 2, hW12 0 3, hW12 1 2, hW12 1 3, hW12 2 3,
               hW34 _ _ 0 1, hW34 _ _ 0 2, hW34 _ _ 0 3,
               hW34 _ _ 1 2, hW34 _ _ 1 3, hW34 _ _ 2 3]
    ring

private lemma twist_curl_W_symm_02
    (W : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hW11 : ∀ r u' s, W r r u' s = 0)
    (hW33 : ∀ r b u', W r b u' u' = 0)
    (hW12 : ∀ r b u' s, W b r u' s = -W r b u' s)
    (hW34 : ∀ r b u' s, W r b s u' = -W r b u' s)
    (q s : Fin 4) :
    2 * (leviCivita4 2 q 0 1 * W 0 1 0 s + leviCivita4 2 q 0 2 * W 0 2 0 s +
         leviCivita4 2 q 0 3 * W 0 3 0 s + leviCivita4 2 q 1 2 * W 1 2 0 s +
         leviCivita4 2 q 1 3 * W 1 3 0 s + leviCivita4 2 q 2 3 * W 2 3 0 s) -
    2 * (leviCivita4 0 q 0 1 * W 0 1 2 s + leviCivita4 0 q 0 2 * W 0 2 2 s +
         leviCivita4 0 q 0 3 * W 0 3 2 s + leviCivita4 0 q 1 2 * W 1 2 2 s +
         leviCivita4 0 q 1 3 * W 1 3 2 s + leviCivita4 0 q 2 3 * W 2 3 2 s) +
    (2 * (leviCivita4 2 s 0 1 * W 0 1 0 q + leviCivita4 2 s 0 2 * W 0 2 0 q +
          leviCivita4 2 s 0 3 * W 0 3 0 q + leviCivita4 2 s 1 2 * W 1 2 0 q +
          leviCivita4 2 s 1 3 * W 1 3 0 q + leviCivita4 2 s 2 3 * W 2 3 0 q) -
     2 * (leviCivita4 0 s 0 1 * W 0 1 2 q + leviCivita4 0 s 0 2 * W 0 2 2 q +
          leviCivita4 0 s 0 3 * W 0 3 2 q + leviCivita4 0 s 1 2 * W 1 2 2 q +
          leviCivita4 0 s 1 3 * W 1 3 2 q + leviCivita4 0 s 2 3 * W 2 3 2 q)) =
    2 * (∑ b : Fin 4, ∑ k : Fin 4, leviCivita4 0 2 q b * W k b k s) +
    2 * (∑ b : Fin 4, ∑ k : Fin 4, leviCivita4 0 2 s b * W k b k q) := by
  have hf0 : (⟨0, by decide⟩ : Fin 4) = 0 := rfl
  have hf1 : (⟨1, by decide⟩ : Fin 4) = 1 := rfl
  have hf2 : (⟨2, by decide⟩ : Fin 4) = 2 := rfl
  have hf3 : (⟨3, by decide⟩ : Fin 4) = 3 := rfl
  have hv3 : ((3 : Fin 4).1 : ℝ) = 3 := rfl
  fin_cases q <;> fin_cases s <;>
  · simp only [hf0, hf1, hf2, hf3]
    simp only [Fin.sum_univ_four, leviCivita4, Fin.val_zero, Fin.val_one, Fin.val_two, hv3,
               hW11, hW33,
               hW12 0 1, hW12 0 2, hW12 0 3, hW12 1 2, hW12 1 3, hW12 2 3,
               hW34 _ _ 0 1, hW34 _ _ 0 2, hW34 _ _ 0 3,
               hW34 _ _ 1 2, hW34 _ _ 1 3, hW34 _ _ 2 3]
    ring

private lemma twist_curl_W_symm_03
    (W : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hW11 : ∀ r u' s, W r r u' s = 0)
    (hW33 : ∀ r b u', W r b u' u' = 0)
    (hW12 : ∀ r b u' s, W b r u' s = -W r b u' s)
    (hW34 : ∀ r b u' s, W r b s u' = -W r b u' s)
    (q s : Fin 4) :
    2 * (leviCivita4 3 q 0 1 * W 0 1 0 s + leviCivita4 3 q 0 2 * W 0 2 0 s +
         leviCivita4 3 q 0 3 * W 0 3 0 s + leviCivita4 3 q 1 2 * W 1 2 0 s +
         leviCivita4 3 q 1 3 * W 1 3 0 s + leviCivita4 3 q 2 3 * W 2 3 0 s) -
    2 * (leviCivita4 0 q 0 1 * W 0 1 3 s + leviCivita4 0 q 0 2 * W 0 2 3 s +
         leviCivita4 0 q 0 3 * W 0 3 3 s + leviCivita4 0 q 1 2 * W 1 2 3 s +
         leviCivita4 0 q 1 3 * W 1 3 3 s + leviCivita4 0 q 2 3 * W 2 3 3 s) +
    (2 * (leviCivita4 3 s 0 1 * W 0 1 0 q + leviCivita4 3 s 0 2 * W 0 2 0 q +
          leviCivita4 3 s 0 3 * W 0 3 0 q + leviCivita4 3 s 1 2 * W 1 2 0 q +
          leviCivita4 3 s 1 3 * W 1 3 0 q + leviCivita4 3 s 2 3 * W 2 3 0 q) -
     2 * (leviCivita4 0 s 0 1 * W 0 1 3 q + leviCivita4 0 s 0 2 * W 0 2 3 q +
          leviCivita4 0 s 0 3 * W 0 3 3 q + leviCivita4 0 s 1 2 * W 1 2 3 q +
          leviCivita4 0 s 1 3 * W 1 3 3 q + leviCivita4 0 s 2 3 * W 2 3 3 q)) =
    2 * (∑ b : Fin 4, ∑ k : Fin 4, leviCivita4 0 3 q b * W k b k s) +
    2 * (∑ b : Fin 4, ∑ k : Fin 4, leviCivita4 0 3 s b * W k b k q) := by
  have hf0 : (⟨0, by decide⟩ : Fin 4) = 0 := rfl
  have hf1 : (⟨1, by decide⟩ : Fin 4) = 1 := rfl
  have hf2 : (⟨2, by decide⟩ : Fin 4) = 2 := rfl
  have hf3 : (⟨3, by decide⟩ : Fin 4) = 3 := rfl
  have hv3 : ((3 : Fin 4).1 : ℝ) = 3 := rfl
  fin_cases q <;> fin_cases s <;>
  · simp only [hf0, hf1, hf2, hf3]
    simp only [Fin.sum_univ_four, leviCivita4, Fin.val_zero, Fin.val_one, Fin.val_two, hv3,
               hW11, hW33,
               hW12 0 1, hW12 0 2, hW12 0 3, hW12 1 2, hW12 1 3, hW12 2 3,
               hW34 _ _ 0 1, hW34 _ _ 0 2, hW34 _ _ 0 3,
               hW34 _ _ 1 2, hW34 _ _ 1 3, hW34 _ _ 2 3]
    ring

private lemma twist_curl_W_symm_12
    (W : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hW11 : ∀ r u' s, W r r u' s = 0)
    (hW33 : ∀ r b u', W r b u' u' = 0)
    (hW12 : ∀ r b u' s, W b r u' s = -W r b u' s)
    (hW34 : ∀ r b u' s, W r b s u' = -W r b u' s)
    (q s : Fin 4) :
    2 * (leviCivita4 2 q 0 1 * W 0 1 1 s + leviCivita4 2 q 0 2 * W 0 2 1 s +
         leviCivita4 2 q 0 3 * W 0 3 1 s + leviCivita4 2 q 1 2 * W 1 2 1 s +
         leviCivita4 2 q 1 3 * W 1 3 1 s + leviCivita4 2 q 2 3 * W 2 3 1 s) -
    2 * (leviCivita4 1 q 0 1 * W 0 1 2 s + leviCivita4 1 q 0 2 * W 0 2 2 s +
         leviCivita4 1 q 0 3 * W 0 3 2 s + leviCivita4 1 q 1 2 * W 1 2 2 s +
         leviCivita4 1 q 1 3 * W 1 3 2 s + leviCivita4 1 q 2 3 * W 2 3 2 s) +
    (2 * (leviCivita4 2 s 0 1 * W 0 1 1 q + leviCivita4 2 s 0 2 * W 0 2 1 q +
          leviCivita4 2 s 0 3 * W 0 3 1 q + leviCivita4 2 s 1 2 * W 1 2 1 q +
          leviCivita4 2 s 1 3 * W 1 3 1 q + leviCivita4 2 s 2 3 * W 2 3 1 q) -
     2 * (leviCivita4 1 s 0 1 * W 0 1 2 q + leviCivita4 1 s 0 2 * W 0 2 2 q +
          leviCivita4 1 s 0 3 * W 0 3 2 q + leviCivita4 1 s 1 2 * W 1 2 2 q +
          leviCivita4 1 s 1 3 * W 1 3 2 q + leviCivita4 1 s 2 3 * W 2 3 2 q)) =
    2 * (∑ b : Fin 4, ∑ k : Fin 4, leviCivita4 1 2 q b * W k b k s) +
    2 * (∑ b : Fin 4, ∑ k : Fin 4, leviCivita4 1 2 s b * W k b k q) := by
  have hf0 : (⟨0, by decide⟩ : Fin 4) = 0 := rfl
  have hf1 : (⟨1, by decide⟩ : Fin 4) = 1 := rfl
  have hf2 : (⟨2, by decide⟩ : Fin 4) = 2 := rfl
  have hf3 : (⟨3, by decide⟩ : Fin 4) = 3 := rfl
  have hv3 : ((3 : Fin 4).1 : ℝ) = 3 := rfl
  fin_cases q <;> fin_cases s <;>
  · simp only [hf0, hf1, hf2, hf3]
    simp only [Fin.sum_univ_four, leviCivita4, Fin.val_zero, Fin.val_one, Fin.val_two, hv3,
               hW11, hW33,
               hW12 0 1, hW12 0 2, hW12 0 3, hW12 1 2, hW12 1 3, hW12 2 3,
               hW34 _ _ 0 1, hW34 _ _ 0 2, hW34 _ _ 0 3,
               hW34 _ _ 1 2, hW34 _ _ 1 3, hW34 _ _ 2 3]
    ring

private lemma twist_curl_W_symm_13
    (W : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hW11 : ∀ r u' s, W r r u' s = 0)
    (hW33 : ∀ r b u', W r b u' u' = 0)
    (hW12 : ∀ r b u' s, W b r u' s = -W r b u' s)
    (hW34 : ∀ r b u' s, W r b s u' = -W r b u' s)
    (q s : Fin 4) :
    2 * (leviCivita4 3 q 0 1 * W 0 1 1 s + leviCivita4 3 q 0 2 * W 0 2 1 s +
         leviCivita4 3 q 0 3 * W 0 3 1 s + leviCivita4 3 q 1 2 * W 1 2 1 s +
         leviCivita4 3 q 1 3 * W 1 3 1 s + leviCivita4 3 q 2 3 * W 2 3 1 s) -
    2 * (leviCivita4 1 q 0 1 * W 0 1 3 s + leviCivita4 1 q 0 2 * W 0 2 3 s +
         leviCivita4 1 q 0 3 * W 0 3 3 s + leviCivita4 1 q 1 2 * W 1 2 3 s +
         leviCivita4 1 q 1 3 * W 1 3 3 s + leviCivita4 1 q 2 3 * W 2 3 3 s) +
    (2 * (leviCivita4 3 s 0 1 * W 0 1 1 q + leviCivita4 3 s 0 2 * W 0 2 1 q +
          leviCivita4 3 s 0 3 * W 0 3 1 q + leviCivita4 3 s 1 2 * W 1 2 1 q +
          leviCivita4 3 s 1 3 * W 1 3 1 q + leviCivita4 3 s 2 3 * W 2 3 1 q) -
     2 * (leviCivita4 1 s 0 1 * W 0 1 3 q + leviCivita4 1 s 0 2 * W 0 2 3 q +
          leviCivita4 1 s 0 3 * W 0 3 3 q + leviCivita4 1 s 1 2 * W 1 2 3 q +
          leviCivita4 1 s 1 3 * W 1 3 3 q + leviCivita4 1 s 2 3 * W 2 3 3 q)) =
    2 * (∑ b : Fin 4, ∑ k : Fin 4, leviCivita4 1 3 q b * W k b k s) +
    2 * (∑ b : Fin 4, ∑ k : Fin 4, leviCivita4 1 3 s b * W k b k q) := by
  have hf0 : (⟨0, by decide⟩ : Fin 4) = 0 := rfl
  have hf1 : (⟨1, by decide⟩ : Fin 4) = 1 := rfl
  have hf2 : (⟨2, by decide⟩ : Fin 4) = 2 := rfl
  have hf3 : (⟨3, by decide⟩ : Fin 4) = 3 := rfl
  have hv3 : ((3 : Fin 4).1 : ℝ) = 3 := rfl
  fin_cases q <;> fin_cases s <;>
  · simp only [hf0, hf1, hf2, hf3]
    simp only [Fin.sum_univ_four, leviCivita4, Fin.val_zero, Fin.val_one, Fin.val_two, hv3,
               hW11, hW33,
               hW12 0 1, hW12 0 2, hW12 0 3, hW12 1 2, hW12 1 3, hW12 2 3,
               hW34 _ _ 0 1, hW34 _ _ 0 2, hW34 _ _ 0 3,
               hW34 _ _ 1 2, hW34 _ _ 1 3, hW34 _ _ 2 3]
    ring

private lemma twist_curl_W_symm_23
    (W : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hW11 : ∀ r u' s, W r r u' s = 0)
    (hW33 : ∀ r b u', W r b u' u' = 0)
    (hW12 : ∀ r b u' s, W b r u' s = -W r b u' s)
    (hW34 : ∀ r b u' s, W r b s u' = -W r b u' s)
    (q s : Fin 4) :
    2 * (leviCivita4 3 q 0 1 * W 0 1 2 s + leviCivita4 3 q 0 2 * W 0 2 2 s +
         leviCivita4 3 q 0 3 * W 0 3 2 s + leviCivita4 3 q 1 2 * W 1 2 2 s +
         leviCivita4 3 q 1 3 * W 1 3 2 s + leviCivita4 3 q 2 3 * W 2 3 2 s) -
    2 * (leviCivita4 2 q 0 1 * W 0 1 3 s + leviCivita4 2 q 0 2 * W 0 2 3 s +
         leviCivita4 2 q 0 3 * W 0 3 3 s + leviCivita4 2 q 1 2 * W 1 2 3 s +
         leviCivita4 2 q 1 3 * W 1 3 3 s + leviCivita4 2 q 2 3 * W 2 3 3 s) +
    (2 * (leviCivita4 3 s 0 1 * W 0 1 2 q + leviCivita4 3 s 0 2 * W 0 2 2 q +
          leviCivita4 3 s 0 3 * W 0 3 2 q + leviCivita4 3 s 1 2 * W 1 2 2 q +
          leviCivita4 3 s 1 3 * W 1 3 2 q + leviCivita4 3 s 2 3 * W 2 3 2 q) -
     2 * (leviCivita4 2 s 0 1 * W 0 1 3 q + leviCivita4 2 s 0 2 * W 0 2 3 q +
          leviCivita4 2 s 0 3 * W 0 3 3 q + leviCivita4 2 s 1 2 * W 1 2 3 q +
          leviCivita4 2 s 1 3 * W 1 3 3 q + leviCivita4 2 s 2 3 * W 2 3 3 q)) =
    2 * (∑ b : Fin 4, ∑ k : Fin 4, leviCivita4 2 3 q b * W k b k s) +
    2 * (∑ b : Fin 4, ∑ k : Fin 4, leviCivita4 2 3 s b * W k b k q) := by
  have hf0 : (⟨0, by decide⟩ : Fin 4) = 0 := rfl
  have hf1 : (⟨1, by decide⟩ : Fin 4) = 1 := rfl
  have hf2 : (⟨2, by decide⟩ : Fin 4) = 2 := rfl
  have hf3 : (⟨3, by decide⟩ : Fin 4) = 3 := rfl
  have hv3 : ((3 : Fin 4).1 : ℝ) = 3 := rfl
  fin_cases q <;> fin_cases s <;>
  · simp only [hf0, hf1, hf2, hf3]
    simp only [Fin.sum_univ_four, leviCivita4, Fin.val_zero, Fin.val_one, Fin.val_two, hv3,
               hW11, hW33,
               hW12 0 1, hW12 0 2, hW12 0 3, hW12 1 2, hW12 1 3, hW12 2 3,
               hW34 _ _ 0 1, hW34 _ _ 0 2, hW34 _ _ 0 3,
               hW34 _ _ 1 2, hW34 _ _ 1 3, hW34 _ _ 2 3]
    ring

private lemma twist_curl_W_trace_id4
    (W : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hW12 : ∀ r b u' s, W b r u' s = -W r b u' s)
    (hW34 : ∀ r b u' s, W r b s u' = -W r b u' s)
    (X : Vec4) (u v : Fin 4) :
    (∑ q : Fin 4, ∑ r : Fin 4, ∑ b : Fin 4, ∑ s : Fin 4,
      (leviCivita4 v q r b * W r b u s - leviCivita4 u q r b * W r b v s) * X q * X s) =
    2 * ∑ q : Fin 4, ∑ b : Fin 4, ∑ k : Fin 4, ∑ s : Fin 4,
      leviCivita4 u v q b * W k b k s * X q * X s := by
  have hW11 : ∀ r u' s, W r r u' s = 0 := fun r u' s => by have := hW12 r r u' s; linarith
  have hW33 : ∀ r b u', W r b u' u' = 0 := fun r b u' => by have := hW34 r b u' u'; linarith
  let L_qs : Fin 4 → Fin 4 → ℝ := fun q s =>
    ∑ r : Fin 4, ∑ b : Fin 4,
      (leviCivita4 v q r b * W r b u s - leviCivita4 u q r b * W r b v s)
  let R_qs : Fin 4 → Fin 4 → ℝ := fun q s =>
    2 * ∑ b : Fin 4, ∑ k : Fin 4, leviCivita4 u v q b * W k b k s
  have hrb_red : ∀ w p u' t' : Fin 4,
      (∑ r : Fin 4, ∑ b : Fin 4, leviCivita4 w p r b * W r b u' t') =
      2 * (leviCivita4 w p 0 1 * W 0 1 u' t' + leviCivita4 w p 0 2 * W 0 2 u' t' +
           leviCivita4 w p 0 3 * W 0 3 u' t' + leviCivita4 w p 1 2 * W 1 2 u' t' +
           leviCivita4 w p 1 3 * W 1 3 u' t' + leviCivita4 w p 2 3 * W 2 3 u' t') := by
    intro w p u' t'
    simp only [Fin.sum_univ_four, hW11,
               hW12 0 1, hW12 0 2, hW12 0 3, hW12 1 2, hW12 1 3, hW12 2 3]
    have h10 := leviCivita4_swap34 w p 0 1
    have h20 := leviCivita4_swap34 w p 0 2
    have h30 := leviCivita4_swap34 w p 0 3
    have h21 := leviCivita4_swap34 w p 1 2
    have h31 := leviCivita4_swap34 w p 1 3
    have h32 := leviCivita4_swap34 w p 2 3
    rw [h10, h20, h30, h21, h31, h32]
    ring
  have hL_red : ∀ p t' : Fin 4,
      L_qs p t' =
        (∑ r : Fin 4, ∑ b : Fin 4, leviCivita4 v p r b * W r b u t') -
        (∑ r : Fin 4, ∑ b : Fin 4, leviCivita4 u p r b * W r b v t') := by
    intro p t'; dsimp only [L_qs]; simp_rw [Finset.sum_sub_distrib]
  have hqs_lt : ∀ u' v' : Fin 4, u' < v' → ∀ q s : Fin 4,
      ((∑ r : Fin 4, ∑ b : Fin 4, leviCivita4 v' q r b * W r b u' s) -
       (∑ r : Fin 4, ∑ b : Fin 4, leviCivita4 u' q r b * W r b v' s)) +
      ((∑ r : Fin 4, ∑ b : Fin 4, leviCivita4 v' s r b * W r b u' q) -
       (∑ r : Fin 4, ∑ b : Fin 4, leviCivita4 u' s r b * W r b v' q)) =
      2 * (∑ b : Fin 4, ∑ k : Fin 4, leviCivita4 u' v' q b * W k b k s) +
      2 * (∑ b : Fin 4, ∑ k : Fin 4, leviCivita4 u' v' s b * W k b k q) := by
    intro u' v' huv q s
    simp_rw [hrb_red]
    have hf0 : (⟨0, by decide⟩ : Fin 4) = 0 := rfl
    have hf1 : (⟨1, by decide⟩ : Fin 4) = 1 := rfl
    have hf2 : (⟨2, by decide⟩ : Fin 4) = 2 := rfl
    have hf3 : (⟨3, by decide⟩ : Fin 4) = 3 := rfl
    fin_cases u' <;> fin_cases v' <;> simp only [hf0, hf1, hf2, hf3] at huv ⊢ <;>
      first
      | exact absurd huv (by decide)
      | exact twist_curl_W_symm_01 W hW11 hW33 hW12 hW34 q s
      | exact twist_curl_W_symm_02 W hW11 hW33 hW12 hW34 q s
      | exact twist_curl_W_symm_03 W hW11 hW33 hW12 hW34 q s
      | exact twist_curl_W_symm_12 W hW11 hW33 hW12 hW34 q s
      | exact twist_curl_W_symm_13 W hW11 hW33 hW12 hW34 q s
      | exact twist_curl_W_symm_23 W hW11 hW33 hW12 hW34 q s
  have hqs_symm : ∀ q s : Fin 4, L_qs q s + L_qs s q = R_qs q s + R_qs s q := by
    intro q s
    rw [hL_red q s, hL_red s q]
    dsimp only [R_qs]
    rcases lt_trichotomy u v with huv | rfl | hvu
    · exact hqs_lt u v huv q s
    · have h0 : ∀ p : Fin 4, leviCivita4 u u p = fun _ => 0 := by
        intro p; ext b; unfold leviCivita4; ring
      simp [h0]
    · have hrev := hqs_lt v u hvu q s
      have hswap_uv : ∀ p b : Fin 4, leviCivita4 u v p b = -leviCivita4 v u p b :=
        fun p b => leviCivita4_swap12 v u p b
      simp_rw [hswap_uv, neg_mul, Finset.sum_neg_distrib, mul_neg]
      linarith
  have hL :
      (∑ q : Fin 4, ∑ r : Fin 4, ∑ b : Fin 4, ∑ s : Fin 4,
        (leviCivita4 v q r b * W r b u s - leviCivita4 u q r b * W r b v s) * X q * X s) =
      ∑ q : Fin 4, ∑ s : Fin 4, L_qs q s * X q * X s := by
    refine Finset.sum_congr rfl fun q _ => ?_
    have hc1 : ∀ r : Fin 4,
        (∑ b : Fin 4, ∑ s : Fin 4,
          (leviCivita4 v q r b * W r b u s - leviCivita4 u q r b * W r b v s) * X q * X s) =
        ∑ s : Fin 4, ∑ b : Fin 4,
          (leviCivita4 v q r b * W r b u s - leviCivita4 u q r b * W r b v s) * X q * X s :=
      fun _ => Finset.sum_comm
    simp_rw [hc1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    dsimp only [L_qs]
    simp_rw [Finset.sum_mul]
  have hR :
      2 * (∑ q : Fin 4, ∑ b : Fin 4, ∑ k : Fin 4, ∑ s : Fin 4,
        leviCivita4 u v q b * W k b k s * X q * X s) =
      ∑ q : Fin 4, ∑ s : Fin 4, R_qs q s * X q * X s := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hc1 : ∀ b : Fin 4,
        (∑ k : Fin 4, ∑ s : Fin 4, leviCivita4 u v q b * W k b k s * X q * X s) =
        ∑ s : Fin 4, ∑ k : Fin 4, leviCivita4 u v q b * W k b k s * X q * X s :=
      fun _ => Finset.sum_comm
    simp_rw [hc1]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    dsimp only [R_qs]
    simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [hL, hR]
  have hsymm_quad : ∀ M : Fin 4 → Fin 4 → ℝ,
      2 * (∑ q : Fin 4, ∑ s : Fin 4, M q s * X q * X s) =
      ∑ q : Fin 4, ∑ s : Fin 4, (M q s + M s q) * X q * X s := by
    intro M
    have hswap :
        (∑ q : Fin 4, ∑ s : Fin 4, M q s * X q * X s) =
        ∑ q : Fin 4, ∑ s : Fin 4, M s q * X q * X s := by
      conv_lhs => rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun s _ => by ring
    have h2 : 2 * (∑ q : Fin 4, ∑ s : Fin 4, M q s * X q * X s) =
        (∑ q : Fin 4, ∑ s : Fin 4, M q s * X q * X s) +
        (∑ q : Fin 4, ∑ s : Fin 4, M q s * X q * X s) := two_mul _
    rw [h2]
    conv_lhs => arg 2; rw [hswap]
    simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun s _ => by ring
  have h2eq :
      2 * (∑ q : Fin 4, ∑ s : Fin 4, L_qs q s * X q * X s) =
      2 * (∑ q : Fin 4, ∑ s : Fin 4, R_qs q s * X q * X s) := by
    rw [hsymm_quad L_qs, hsymm_quad R_qs]
    exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun s _ => by rw [hqs_symm q s]
  linarith

/-- **Ernst Twist Curl–Ricci Identity**:
for any smooth Lorentzian metric `g` and Killing vector field `X` on `U`,
`∂_u ω^X_v - ∂_v ω^X_u = -2 √(-det g) ∑_{q,b,c,s} [u v q b] X^q (g⁻¹)_{bc} Ric_{cs} X^s`. -/
theorem pderiv4_twistOneForm4_sub_eq_ricci {g : Sym2Field4} {X : VecField4} {U : Set Vec4}
    (hg : IsSmoothLorentzianMetric4 g U) (hX : IsKillingField4 X g U)
    {x : Vec4} (hx : x ∈ U) (u v : Fin 4) :
    pderiv4 u (fun y => twistOneForm4 g X y v) x -
      pderiv4 v (fun y => twistOneForm4 g X y u) x =
    -2 * Real.sqrt (-(g x).det) *
      ∑ q : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ s : Fin 4,
        leviCivita4 u v q b * X x q * (g x)⁻¹ b c * ricci4 g x c s * X x s := by
  have hcs : christoffel4 g x = fun τ a b => christoffel4 g x τ a b := rfl
  have hsymm_c : ∀ τ : Fin 4, christoffel4 g x τ v u = christoffel4 g x τ u v := fun τ =>
    christoffel4_symm_on hg.open_domain (fun z hz => (hg.lorentzian z hz).symm) hx τ v u
  have htorsion :
      pderiv4 u (fun y => twistOneForm4 g X y v) x -
        pderiv4 v (fun y => twistOneForm4 g X y u) x =
      (pderiv4 u (fun y => twistOneForm4 g X y v) x -
        ∑ τ : Fin 4, christoffel4 g x τ u v * twistOneForm4 g X x τ) -
      (pderiv4 v (fun y => twistOneForm4 g X y u) x -
        ∑ τ : Fin 4, christoffel4 g x τ v u * twistOneForm4 g X x τ) := by
    simp_rw [hsymm_c]; ring
  rw [htorsion, covDeriv_twistOneForm4 hg hX hx u v, covDeriv_twistOneForm4 hg hX hx v u]
  simp_rw [kostant_killing_second_covDeriv4 hg hX hx]
  have hFF := twist_curl_FF_cancel4 (g x) (hg.lorentzian x hx).symm
    (fun a b => covDerivCovec4 g X x a b) (fun a b => covDerivCovec4_killing_skew hg hX hx a b) u v
  have hsplit :
      (-(Real.sqrt (-(g x).det))⁻¹ *
        ∑ α : Fin 4, g x v α *
          ∑ μ : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
            leviCivita4 α μ c d *
              (covDerivCovec4 g X x u μ * covDerivCovec4 g X x c d +
               covectorLower4 g X x μ * ∑ s : Fin 4, riemannLow4 g x d c u s * X x s)) -
      (-(Real.sqrt (-(g x).det))⁻¹ *
        ∑ α : Fin 4, g x u α *
          ∑ μ : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
            leviCivita4 α μ c d *
              (covDerivCovec4 g X x v μ * covDerivCovec4 g X x c d +
               covectorLower4 g X x μ * ∑ s : Fin 4, riemannLow4 g x d c v s * X x s)) =
      -(Real.sqrt (-(g x).det))⁻¹ *
        ((∑ α : Fin 4, ∑ μ : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
            (g x v α * covDerivCovec4 g X x u μ - g x u α * covDerivCovec4 g X x v μ) *
              leviCivita4 α μ c d * covDerivCovec4 g X x c d) +
         (∑ α : Fin 4, ∑ μ : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, ∑ s : Fin 4,
            (g x v α * riemannLow4 g x d c u s - g x u α * riemannLow4 g x d c v s) *
              leviCivita4 α μ c d * covectorLower4 g X x μ * X x s)) := by
    have h1 :
        ∀ w u' : Fin 4,
          (∑ α : Fin 4, g x w α *
            ∑ μ : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
              leviCivita4 α μ c d *
                (covDerivCovec4 g X x u' μ * covDerivCovec4 g X x c d +
                 covectorLower4 g X x μ * ∑ s : Fin 4, riemannLow4 g x d c u' s * X x s)) =
          (∑ α : Fin 4, ∑ μ : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
            (g x w α * covDerivCovec4 g X x u' μ) * leviCivita4 α μ c d *
              covDerivCovec4 g X x c d) +
          (∑ α : Fin 4, ∑ μ : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, ∑ s : Fin 4,
            (g x w α * riemannLow4 g x d c u' s) * leviCivita4 α μ c d *
              covectorLower4 g X x μ * X x s) := by
      intro w u'
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [mul_add, mul_add]
      congr 1
      · ring
      · simp_rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ => by ring
    rw [h1 v u, h1 u v]
    have hsub1 :
        (∑ α : Fin 4, ∑ μ : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
          (g x v α * covDerivCovec4 g X x u μ) * leviCivita4 α μ c d * covDerivCovec4 g X x c d) -
        (∑ α : Fin 4, ∑ μ : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
          (g x u α * covDerivCovec4 g X x v μ) * leviCivita4 α μ c d * covDerivCovec4 g X x c d) =
        ∑ α : Fin 4, ∑ μ : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
          (g x v α * covDerivCovec4 g X x u μ - g x u α * covDerivCovec4 g X x v μ) *
            leviCivita4 α μ c d * covDerivCovec4 g X x c d := by
      simp_rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun μ _ =>
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
    have hsub2 :
        (∑ α : Fin 4, ∑ μ : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, ∑ s : Fin 4,
          (g x v α * riemannLow4 g x d c u s) * leviCivita4 α μ c d *
            covectorLower4 g X x μ * X x s) -
        (∑ α : Fin 4, ∑ μ : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, ∑ s : Fin 4,
          (g x u α * riemannLow4 g x d c v s) * leviCivita4 α μ c d *
            covectorLower4 g X x μ * X x s) =
        ∑ α : Fin 4, ∑ μ : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, ∑ s : Fin 4,
          (g x v α * riemannLow4 g x d c u s - g x u α * riemannLow4 g x d c v s) *
            leviCivita4 α μ c d * covectorLower4 g X x μ * X x s := by
      simp_rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun μ _ =>
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ =>
          Finset.sum_congr rfl fun s _ => by ring
    rw [← hsub1, ← hsub2]
    ring
  rw [hsplit, hFF, zero_add]
  have hu_det : IsUnit (g x).det :=
    isUnit_iff_ne_zero.mpr (ne_of_lt (hg.lorentzian x hx).det_neg)
  have hgs : ∀ a b : Fin 4, g x a b = g x b a := fun a b => by
    have := congr_fun (congr_fun (hg.lorentzian x hx).symm b) a
    simpa [Matrix.transpose_apply] using this
  -- Expand `covectorLower4` and `riemannLow4` and contract `g_{vα} g_{qμ} g_{rd} [α μ c d]`!
  let W : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ := fun r b u' s =>
    ∑ c : Fin 4, (g x)⁻¹ c b * riemann4 g x r c u' s
  have hinv_symm : ∀ a b : Fin 4, (g x)⁻¹ a b = (g x)⁻¹ b a := fun a b => by
    have := congr_fun (congr_fun (isSymm_inv_of_isSymm4 (hg.lorentzian x hx).symm) b) a
    simpa [Matrix.transpose_apply] using this
  have hW12 : ∀ r b u' s, W b r u' s = -W r b u' s := by
    intro r b u' s
    -- Raise both first indices of `riemannLow4_skew12` via `(g x)⁻¹`!
    have hinv_m : (g x)⁻¹ * g x = 1 := Matrix.nonsing_inv_mul (g x) hu_det
    have hentry : ∀ p k : Fin 4, (∑ a : Fin 4, (g x)⁻¹ p a * g x a k) = if p = k then 1 else 0 := by
      intro p k
      have := congr_fun (congr_fun hinv_m p) k
      simpa [Matrix.mul_apply, Matrix.one_apply] using this
    have hW_low : ∀ p q : Fin 4,
        W p q u' s = ∑ a : Fin 4, ∑ c : Fin 4, (g x)⁻¹ p a * (g x)⁻¹ q c * riemannLow4 g x a c u' s := by
      intro p q
      dsimp [W]; unfold riemannLow4
      have h1 :
          (∑ a : Fin 4, ∑ c : Fin 4, (g x)⁻¹ p a * (g x)⁻¹ q c *
            (∑ k : Fin 4, g x a k * riemann4 g x k c u' s)) =
          ∑ k : Fin 4, ∑ c : Fin 4,
            (∑ a : Fin 4, (g x)⁻¹ p a * g x a k) * (g x)⁻¹ q c * riemann4 g x k c u' s := by
        simp only [Fin.sum_univ_four]; ring
      rw [h1]
      simp_rw [hentry, hinv_symm q _]
      simp
    rw [hW_low b r, hW_low r b]
    have hrew :
        (∑ a : Fin 4, ∑ c : Fin 4, (g x)⁻¹ b a * (g x)⁻¹ r c * riemannLow4 g x a c u' s) =
        ∑ a : Fin 4, ∑ c : Fin 4, (g x)⁻¹ r c * (g x)⁻¹ b a * (-riemannLow4 g x c a u' s) := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
      rw [riemannLow4_skew12 hg hx c a u' s]
      ring
    rw [hrew, sum2_swap_args (fun a c => (g x)⁻¹ r c * (g x)⁻¹ b a * (-riemannLow4 g x c a u' s))]
    simp_rw [mul_neg, Finset.sum_neg_distrib]
  have hW34 : ∀ r b u' s, W r b s u' = -W r b u' s := by
    intro r b u' s
    dsimp [W]
    simp_rw [riemann4_skew34 g x r _ u' s]
    simp only [Fin.sum_univ_four]; ring
  have hcontract_g : ∀ w u' : Fin 4,
      (∑ α : Fin 4, ∑ μ : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, ∑ s : Fin 4,
        g x w α * riemannLow4 g x d c u' s * leviCivita4 α μ c d *
          covectorLower4 g X x μ * X x s) =
      (-(g x).det) *
        ∑ q : Fin 4, ∑ r : Fin 4, ∑ b : Fin 4, ∑ s : Fin 4,
          leviCivita4 w q r b * W r b u' s * X x q * X x s := by
    intro w u'
    have hswap1 :
        (∑ α : Fin 4, ∑ μ : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, ∑ s : Fin 4,
          g x w α * riemannLow4 g x d c u' s * leviCivita4 α μ c d *
            covectorLower4 g X x μ * X x s) =
        ∑ s : Fin 4, ∑ c : Fin 4,
          (∑ α : Fin 4, ∑ μ : Fin 4, ∑ d : Fin 4,
            g x w α * covectorLower4 g X x μ * riemannLow4 g x d c u' s *
              leviCivita4 α μ c d) * X x s := by
      rw [sum4_comm_last_out]
      refine Finset.sum_congr rfl fun s _ => ?_
      have hc_out : ∀ α : Fin 4,
          (∑ μ : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
            g x w α * riemannLow4 g x d c u' s * leviCivita4 α μ c d *
              covectorLower4 g X x μ * X x s) =
          ∑ c : Fin 4, ∑ μ : Fin 4, ∑ d : Fin 4,
            g x w α * riemannLow4 g x d c u' s * leviCivita4 α μ c d *
              covectorLower4 g X x μ * X x s :=
        fun _ => Finset.sum_comm
      simp_rw [hc_out]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp_rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun μ _ =>
        Finset.sum_congr rfl fun d _ => by ring
    rw [hswap1]
    have hinner3 : ∀ c s : Fin 4,
        (∑ α : Fin 4, ∑ μ : Fin 4, ∑ d : Fin 4,
          g x w α * covectorLower4 g X x μ * riemannLow4 g x d c u' s *
            leviCivita4 α μ c d) =
        (-(g x).det) * ∑ q : Fin 4, ∑ r : Fin 4, ∑ b : Fin 4,
          leviCivita4 w q r b * (g x)⁻¹ c b * riemann4 g x r c u' s * X x q := by
      intro c s
      unfold covectorLower4 riemannLow4
      have hpull_qr :
          (∑ α : Fin 4, ∑ μ : Fin 4, ∑ d : Fin 4,
            g x w α * (∑ q : Fin 4, g x μ q * X x q) *
              (∑ r : Fin 4, g x d r * riemann4 g x r c u' s) * leviCivita4 α μ c d) =
          ∑ q : Fin 4, ∑ r : Fin 4,
            (∑ α : Fin 4, ∑ μ : Fin 4, ∑ d : Fin 4,
              g x w α * g x q μ * g x r d * leviCivita4 α μ c d) *
              riemann4 g x r c u' s * X x q := by
        have hstep : ∀ α μ d : Fin 4,
            g x w α * (∑ q : Fin 4, g x μ q * X x q) *
              (∑ r : Fin 4, g x d r * riemann4 g x r c u' s) * leviCivita4 α μ c d =
            ∑ q : Fin 4, ∑ r : Fin 4,
              (g x w α * g x q μ * g x r d * leviCivita4 α μ c d) *
                riemann4 g x r c u' s * X x q := by
          intro α μ d
          have h1 :
              g x w α * (∑ q : Fin 4, g x μ q * X x q) *
                (∑ r : Fin 4, g x d r * riemann4 g x r c u' s) * leviCivita4 α μ c d =
              ∑ q : Fin 4,
                (g x w α * (g x μ q * X x q)) *
                  (∑ r : Fin 4, g x d r * riemann4 g x r c u' s) * leviCivita4 α μ c d := by
            simp only [Fin.sum_univ_four]; ring
          rw [h1]
          refine Finset.sum_congr rfl fun q _ => ?_
          have h2 :
              (g x w α * (g x μ q * X x q)) *
                (∑ r : Fin 4, g x d r * riemann4 g x r c u' s) * leviCivita4 α μ c d =
              ∑ r : Fin 4,
                (g x w α * (g x μ q * X x q)) *
                  (g x d r * riemann4 g x r c u' s) * leviCivita4 α μ c d := by
            simp only [Fin.sum_univ_four]; ring
          rw [h2]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [hgs μ q, hgs d r]
          ring
        simp_rw [hstep]
        have hcomm_q :
            (∑ α : Fin 4, ∑ μ : Fin 4, ∑ d : Fin 4, ∑ q : Fin 4, ∑ r : Fin 4,
              (g x w α * g x q μ * g x r d * leviCivita4 α μ c d) *
                riemann4 g x r c u' s * X x q) =
            ∑ r : Fin 4, ∑ q : Fin 4, ∑ α : Fin 4, ∑ μ : Fin 4, ∑ d : Fin 4,
              (g x w α * g x q μ * g x r d * leviCivita4 α μ c d) *
                riemann4 g x r c u' s * X x q := by
          rw [sum4_comm_last_out]
          refine Finset.sum_congr rfl fun r _ => ?_
          have hq1 : ∀ α μ : Fin 4,
              (∑ d : Fin 4, ∑ q : Fin 4,
                (g x w α * g x q μ * g x r d * leviCivita4 α μ c d) *
                  riemann4 g x r c u' s * X x q) =
              ∑ q : Fin 4, ∑ d : Fin 4,
                (g x w α * g x q μ * g x r d * leviCivita4 α μ c d) *
                  riemann4 g x r c u' s * X x q :=
            fun _ _ => Finset.sum_comm
          simp_rw [hq1]
          have hq2 : ∀ α : Fin 4,
              (∑ μ : Fin 4, ∑ q : Fin 4, ∑ d : Fin 4,
                (g x w α * g x q μ * g x r d * leviCivita4 α μ c d) *
                  riemann4 g x r c u' s * X x q) =
              ∑ q : Fin 4, ∑ μ : Fin 4, ∑ d : Fin 4,
                (g x w α * g x q μ * g x r d * leviCivita4 α μ c d) *
                  riemann4 g x r c u' s * X x q :=
            fun _ => Finset.sum_comm
          simp_rw [hq2]
          exact Finset.sum_comm
        rw [hcomm_q, Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => ?_
        simp_rw [Finset.sum_mul]
      rw [hpull_qr]
      simp_rw [sum_leviCivita4_mul_three_eq_neg_det_inv hu_det]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun b _ => by ring
    simp_rw [hinner3]
    have hpull_det :
        (∑ s : Fin 4, ∑ c : Fin 4,
          ((-(g x).det) * ∑ q : Fin 4, ∑ r : Fin 4, ∑ b : Fin 4,
            leviCivita4 w q r b * (g x)⁻¹ c b * riemann4 g x r c u' s * X x q) * X x s) =
        (-(g x).det) * ∑ s : Fin 4, ∑ c : Fin 4, ∑ q : Fin 4, ∑ r : Fin 4, ∑ b : Fin 4,
          leviCivita4 w q r b * ((g x)⁻¹ c b * riemann4 g x r c u' s) * X x q * X x s := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [mul_assoc]
      congr 1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun b _ => by ring
    rw [hpull_det]
    congr 1
    -- Reorder `∑ s, ∑ c, ∑ q, ∑ r, ∑ b` to `∑ q, ∑ r, ∑ b, ∑ s, ∑ c`!
    have hs_in :
        (∑ q : Fin 4, ∑ r : Fin 4, ∑ b : Fin 4, ∑ s : Fin 4,
          leviCivita4 w q r b * W r b u' s * X x q * X x s) =
        ∑ s : Fin 4, ∑ q : Fin 4, ∑ r : Fin 4, ∑ b : Fin 4,
          leviCivita4 w q r b * W r b u' s * X x q * X x s := by
      rw [← sum3_comm_first]
    rw [hs_in]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [sum3_comm_first]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ =>
      Finset.sum_congr rfl fun b _ => ?_
    dsimp only [W]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
  have hdiff_W :
      (∑ α : Fin 4, ∑ μ : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, ∑ s : Fin 4,
        (g x v α * riemannLow4 g x d c u s - g x u α * riemannLow4 g x d c v s) *
          leviCivita4 α μ c d * covectorLower4 g X x μ * X x s) =
      ((-(g x).det) *
        ∑ q : Fin 4, ∑ r : Fin 4, ∑ b : Fin 4, ∑ s : Fin 4,
          leviCivita4 v q r b * W r b u s * X x q * X x s) -
      ((-(g x).det) *
        ∑ q : Fin 4, ∑ r : Fin 4, ∑ b : Fin 4, ∑ s : Fin 4,
          leviCivita4 u q r b * W r b v s * X x q * X x s) := by
    rw [← hcontract_g v u, ← hcontract_g u v, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun α _ => by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun μ _ => by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun c _ => by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun d _ => by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun s _ => by ring
  rw [hdiff_W]
  have hfactor_det :
      ((-(g x).det) *
        ∑ q : Fin 4, ∑ r : Fin 4, ∑ b : Fin 4, ∑ s : Fin 4,
          leviCivita4 v q r b * W r b u s * X x q * X x s) -
      ((-(g x).det) *
        ∑ q : Fin 4, ∑ r : Fin 4, ∑ b : Fin 4, ∑ s : Fin 4,
          leviCivita4 u q r b * W r b v s * X x q * X x s) =
      (-(g x).det) *
        ∑ q : Fin 4, ∑ r : Fin 4, ∑ b : Fin 4, ∑ s : Fin 4,
          (leviCivita4 v q r b * W r b u s - leviCivita4 u q r b * W r b v s) * X x q * X x s := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun q _ => by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun r _ => by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun b _ => by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun s _ => by ring
  rw [hfactor_det, twist_curl_W_trace_id4 W hW12 hW34 (X x) u v]
  have hpos : 0 < -(g x).det := neg_pos.mpr (hg.lorentzian x hx).det_neg
  have hsdet_pos : 0 < Real.sqrt (-(g x).det) := Real.sqrt_pos.mpr hpos
  have hsdet_ne : Real.sqrt (-(g x).det) ≠ 0 := ne_of_gt hsdet_pos
  have hsdet_sq : (Real.sqrt (-(g x).det)) ^ 2 = -(g x).det := Real.sq_sqrt (le_of_lt hpos)
  have hW_ric :
      (∑ q : Fin 4, ∑ b : Fin 4, ∑ k : Fin 4, ∑ s : Fin 4,
        leviCivita4 u v q b * W k b k s * X x q * X x s) =
      ∑ q : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ s : Fin 4,
        leviCivita4 u v q b * X x q * (g x)⁻¹ b c * ricci4 g x c s * X x s := by
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun b _ => ?_
    have hk_s : ∀ k : Fin 4,
        (∑ s : Fin 4, leviCivita4 u v q b * W k b k s * X x q * X x s) =
        ∑ s : Fin 4, ∑ c : Fin 4,
          leviCivita4 u v q b * X x q * (g x)⁻¹ b c * riemann4 g x k c k s * X x s := by
      intro k
      refine Finset.sum_congr rfl fun s _ => ?_
      dsimp only [W]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [hinv_symm c b]
      ring
    simp_rw [hk_s]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    unfold ricci4
    simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [hW_ric]
  field_simp [hsdet_ne]
  rw [hsdet_sq]
  ring

/-- On any 4D Einstein pure-vacuum domain (`Ric(g) = 0`), the Ernst twist 1-form `ω^X` of every
smooth Killing vector field `X` is closed (`∂_u ω^X_v = ∂_v ω^X_u`). -/
theorem pderiv4_twistOneForm4_comm_of_vacuum {g : Sym2Field4} {X : VecField4} {U : Set Vec4}
    (hvac : SatisfiesEinsteinVacuum4 g U) (hX : IsKillingField4 X g U)
    {x : Vec4} (hx : x ∈ U) (u v : Fin 4) :
    pderiv4 u (fun y => twistOneForm4 g X y v) x =
      pderiv4 v (fun y => twistOneForm4 g X y u) x := by
  have hsub := pderiv4_twistOneForm4_sub_eq_ricci hvac.toIsSmoothLorentzianMetric4 hX hx u v
  simp_rw [hvac.ricci_zero x hx, mul_zero, zero_mul, Finset.sum_const_zero] at hsub
  linarith

/-- Vanishing Lie derivative `(ℒ_Y ω^X)_v = 0` of the Ernst twist 1-form `ω^X` along any
commuting Killing vector field `Y` (`[Y, X] = 0`). -/
theorem lieDeriv_twistOneForm4_eq_zero {g : Sym2Field4} {X Y : VecField4} {U : Set Vec4}
    (hg : IsSmoothLorentzianMetric4 g U)
    (hX : IsKillingField4 X g U) (hY : IsKillingField4 Y g U)
    (hcomm : ∀ z ∈ U, lieBracket4 Y X z = 0)
    {x : Vec4} (hx : x ∈ U) (v : Fin 4) :
    (∑ u : Fin 4,
      (Y x u * pderiv4 u (fun z => twistOneForm4 g X z v) x +
       twistOneForm4 g X x u * pderiv4 v (fun z => Y z u) x)) = 0 := by
  -- Rewrite in covariant form using torsion-freeness `Γ^τ_{uv} = Γ^τ_{vu}`!
  have hsymm_c : ∀ τ u : Fin 4, christoffel4 g x τ u v = christoffel4 g x τ v u := fun τ u =>
    christoffel4_symm_on hg.open_domain (fun z hz => (hg.lorentzian z hz).symm) hx τ u v
  let A : Fin 4 → Fin 4 → ℝ := fun τ β =>
    pderiv4 β (fun z => Y z τ) x + ∑ ρ : Fin 4, christoffel4 g x τ β ρ * Y x ρ
  have hcov_split :
      (∑ u : Fin 4,
        (Y x u * pderiv4 u (fun z => twistOneForm4 g X z v) x +
         twistOneForm4 g X x u * pderiv4 v (fun z => Y z u) x)) =
      (∑ u : Fin 4, Y x u *
        (pderiv4 u (fun z => twistOneForm4 g X z v) x -
          ∑ τ : Fin 4, christoffel4 g x τ u v * twistOneForm4 g X x τ)) +
      (∑ u : Fin 4, twistOneForm4 g X x u * A u v) := by
    dsimp [A]
    simp only [Fin.sum_univ_four]
    simp_rw [hsymm_c]
    ring
  rw [hcov_split]
  simp_rw [covDeriv_twistOneForm4 hg hX hx _ v, kostant_killing_second_covDeriv4 hg hX hx]
  -- Relate `A(τ, β) = (D_β Y)^τ` to `(D_β Y♭)_p = covDerivCovec4 g Y x β p`!
  have hgs : ∀ a b : Fin 4, g x a b = g x b a := fun a b => by
    have := congr_fun (congr_fun (hg.lorentzian x hx).symm b) a
    simpa [Matrix.transpose_apply] using this
  have hg_diff : ∀ a b : Fin 4, DifferentiableAt ℝ (fun z => g z a b) x := fun a b =>
    (((hg.smooth a b).contDiffAt (hg.open_domain.mem_nhds hx)).of_le (by simp)).differentiableAt
      one_ne_zero
  have hY_diff : ∀ a : Fin 4, DifferentiableAt ℝ (fun z => Y z a) x := fun a =>
    (((hY.smooth a).contDiffAt (hg.open_domain.mem_nhds hx)).of_le (by simp)).differentiableAt
      one_ne_zero
  have hA_low : ∀ β p : Fin 4,
      (∑ τ : Fin 4, g x p τ * A τ β) = covDerivCovec4 g Y x β p := by
    intro β p
    dsimp [A]
    unfold covDerivCovec4 covectorLower4
    rw [pderiv4_sum univ (fun μ _ => (hg_diff p μ).fun_mul (hY_diff μ)) β]
    have hprod :
        (∑ μ : Fin 4, pderiv4 β (fun y => g y p μ * Y y μ) x) =
        ∑ μ : Fin 4, (pderiv4 β (fun y => g y p μ) x * Y x μ +
          g x p μ * pderiv4 β (fun y => Y y μ) x) :=
      Finset.sum_congr rfl fun μ _ => pderiv4_mul (hg_diff p μ) (hY_diff μ) β
    rw [hprod]
    simp_rw [pderiv4_metric_eq_christoffel_sum hg hx β p _]
    have hcs2 : ∀ τ : Fin 4, christoffel4 g x τ β p = christoffel4 g x τ p β := fun τ =>
      christoffel4_symm_on hg.open_domain (fun z hz => (hg.lorentzian z hz).symm) hx τ β p
    simp only [Fin.sum_univ_four]
    simp_rw [hgs 0 1, hgs 0 2, hgs 0 3, hgs 1 2, hgs 1 3, hgs 2 3]
    ring
  have hu_det : IsUnit (g x).det :=
    isUnit_iff_ne_zero.mpr (ne_of_lt (hg.lorentzian x hx).det_neg)
  have hA_up : ∀ τ β : Fin 4,
      A τ β = ∑ p : Fin 4, (g x)⁻¹ τ p * covDerivCovec4 g Y x β p := by
    intro τ β
    have hinv_m : (g x)⁻¹ * g x = 1 := Matrix.nonsing_inv_mul (g x) hu_det
    calc
      A τ β = ∑ r : Fin 4, ((g x)⁻¹ * g x) τ r * A r β := by
              rw [hinv_m]; simp [Matrix.one_apply]
      _ = ∑ p : Fin 4, (g x)⁻¹ τ p * covDerivCovec4 g Y x β p := by
              simp_rw [← hA_low β _]
              simp only [Matrix.mul_apply, Fin.sum_univ_four]; ring
  have htr_A : (∑ τ : Fin 4, A τ τ) = 0 := by
    simp_rw [hA_up]
    have hinv_symm : ∀ a b : Fin 4, (g x)⁻¹ a b = (g x)⁻¹ b a := fun a b => by
      have := congr_fun (congr_fun (isSymm_inv_of_isSymm4 (hg.lorentzian x hx).symm) b) a
      simpa [Matrix.transpose_apply] using this
    have hFY_skew : ∀ a b : Fin 4, covDerivCovec4 g Y x b a = -covDerivCovec4 g Y x a b :=
      fun a b => covDerivCovec4_killing_skew hg hY hx a b
    have hFY0 : ∀ a : Fin 4, covDerivCovec4 g Y x a a = 0 := fun a => by
      have := hFY_skew a a; linarith
    simp only [Fin.sum_univ_four, hFY0,
               hinv_symm 0 1, hinv_symm 0 2, hinv_symm 0 3,
               hinv_symm 1 2, hinv_symm 1 3, hinv_symm 2 3,
               hFY_skew 0 1, hFY_skew 0 2, hFY_skew 0 3,
               hFY_skew 1 2, hFY_skew 1 3, hFY_skew 2 3]
    ring
  -- Use `[Y, X] = 0` around `x` to express `∑_u Y^u F^X_{uμ}` and `∑_{u,s} R_{dcus} Y^u X^s`!
  have hX_diff_on : ∀ z ∈ U, ∀ a : Fin 4, DifferentiableAt ℝ (fun w => X w a) z :=
    fun z hz a =>
      (((hX.smooth a).contDiffAt (hg.open_domain.mem_nhds hz)).of_le (by simp)).differentiableAt
        one_ne_zero
  have hY_diff_on : ∀ z ∈ U, ∀ a : Fin 4, DifferentiableAt ℝ (fun w => Y w a) z :=
    fun z hz a =>
      (((hY.smooth a).contDiffAt (hg.open_domain.mem_nhds hz)).of_le (by simp)).differentiableAt
        one_ne_zero
  have hYF_eq : ∀ z ∈ U, ∀ m : Fin 4,
      (∑ u : Fin 4, Y z u * covDerivCovec4 g X z u m) =
        -∑ τ : Fin 4, covectorLower4 g X z τ *
          (pderiv4 m (fun w => Y w τ) z + ∑ ρ : Fin 4, christoffel4 g z τ m ρ * Y z ρ) := by
    intro z hz m
    -- Just as for `A` at `x`, `g_{uτ} (D_m Y)^τ = (D_m Y♭)_u = -(D_u Y♭)_m`, and `[Y, X](z) = 0`!
    have hg_dz : ∀ a b : Fin 4, DifferentiableAt ℝ (fun w => g w a b) z := fun a b =>
      (((hg.smooth a b).contDiffAt (hg.open_domain.mem_nhds hz)).of_le (by simp)).differentiableAt
        one_ne_zero
    have hgs_z : ∀ a b : Fin 4, g z a b = g z b a := fun a b => by
      have := congr_fun (congr_fun (hg.lorentzian z hz).symm b) a
      simpa [Matrix.transpose_apply] using this
    have hFX_low : ∀ u : Fin 4,
        covDerivCovec4 g X z u m =
          ∑ τ : Fin 4, g z m τ *
            (pderiv4 u (fun w => X w τ) z + ∑ ρ : Fin 4, christoffel4 g z τ u ρ * X z ρ) := by
      intro u
      unfold covDerivCovec4 covectorLower4
      rw [pderiv4_sum univ (fun ρ _ => (hg_dz m ρ).fun_mul (hX_diff_on z hz ρ)) u]
      have hp :
          (∑ ρ : Fin 4, pderiv4 u (fun w => g w m ρ * X w ρ) z) =
          ∑ ρ : Fin 4, (pderiv4 u (fun w => g w m ρ) z * X z ρ +
            g z m ρ * pderiv4 u (fun w => X w ρ) z) :=
        Finset.sum_congr rfl fun ρ _ => pderiv4_mul (hg_dz m ρ) (hX_diff_on z hz ρ) u
      rw [hp]
      simp_rw [pderiv4_metric_eq_christoffel_sum hg hz u m _]
      simp only [Fin.sum_univ_four]
      simp_rw [hgs_z 0 1, hgs_z 0 2, hgs_z 0 3, hgs_z 1 2, hgs_z 1 3, hgs_z 2 3]
      ring
    have hFY_low : ∀ u : Fin 4,
        covDerivCovec4 g Y z m u =
          ∑ τ : Fin 4, g z u τ *
            (pderiv4 m (fun w => Y w τ) z + ∑ ρ : Fin 4, christoffel4 g z τ m ρ * Y z ρ) := by
      intro u
      unfold covDerivCovec4 covectorLower4
      rw [pderiv4_sum univ (fun ρ _ => (hg_dz u ρ).fun_mul (hY_diff_on z hz ρ)) m]
      have hp :
          (∑ ρ : Fin 4, pderiv4 m (fun w => g w u ρ * Y w ρ) z) =
          ∑ ρ : Fin 4, (pderiv4 m (fun w => g w u ρ) z * Y z ρ +
            g z u ρ * pderiv4 m (fun w => Y w ρ) z) :=
        Finset.sum_congr rfl fun ρ _ => pderiv4_mul (hg_dz u ρ) (hY_diff_on z hz ρ) m
      rw [hp]
      simp_rw [pderiv4_metric_eq_christoffel_sum hg hz m u _]
      simp only [Fin.sum_univ_four]
      simp_rw [hgs_z 0 1, hgs_z 0 2, hgs_z 0 3, hgs_z 1 2, hgs_z 1 3, hgs_z 2 3]
      ring
    have hFY_u : ∀ u : Fin 4,
        covDerivCovec4 g Y z u m =
          ∑ τ : Fin 4, g z m τ *
            (pderiv4 u (fun w => Y w τ) z + ∑ ρ : Fin 4, christoffel4 g z τ u ρ * Y z ρ) := by
      intro u
      unfold covDerivCovec4 covectorLower4
      rw [pderiv4_sum univ (fun ρ _ => (hg_dz m ρ).fun_mul (hY_diff_on z hz ρ)) u]
      have hp :
          (∑ ρ : Fin 4, pderiv4 u (fun w => g w m ρ * Y w ρ) z) =
          ∑ ρ : Fin 4, (pderiv4 u (fun w => g w m ρ) z * Y z ρ +
            g z m ρ * pderiv4 u (fun w => Y w ρ) z) :=
        Finset.sum_congr rfl fun ρ _ => pderiv4_mul (hg_dz m ρ) (hY_diff_on z hz ρ) u
      rw [hp]
      simp_rw [pderiv4_metric_eq_christoffel_sum hg hz u m _]
      simp only [Fin.sum_univ_four]
      simp_rw [hgs_z 0 1, hgs_z 0 2, hgs_z 0 3, hgs_z 1 2, hgs_z 1 3, hgs_z 2 3]
      ring
    have hbr : ∀ τ : Fin 4,
        (∑ u : Fin 4,
          (Y z u * pderiv4 u (fun w => X w τ) z - X z u * pderiv4 u (fun w => Y w τ) z)) = 0 :=
      fun τ => congr_fun (hcomm z hz) τ
    have hcs_z : ∀ τ u ρ : Fin 4, christoffel4 g z τ u ρ = christoffel4 g z τ ρ u := fun τ u ρ =>
      christoffel4_symm_on hg.open_domain (fun w hw => (hg.lorentzian w hw).symm) hz τ u ρ
    have hcov_comm :
        (∑ u : Fin 4, Y z u * covDerivCovec4 g X z u m) =
        ∑ u : Fin 4, X z u * covDerivCovec4 g Y z u m := by
      simp_rw [hFX_low, hFY_u]
      have hdiff0 :
          (∑ u : Fin 4, Y z u * ∑ τ : Fin 4, g z m τ *
            (pderiv4 u (fun w => X w τ) z + ∑ ρ : Fin 4, christoffel4 g z τ u ρ * X z ρ)) -
          (∑ u : Fin 4, X z u * ∑ τ : Fin 4, g z m τ *
            (pderiv4 u (fun w => Y w τ) z + ∑ ρ : Fin 4, christoffel4 g z τ u ρ * Y z ρ)) =
          ∑ τ : Fin 4, g z m τ *
            (∑ u : Fin 4,
              (Y z u * pderiv4 u (fun w => X w τ) z - X z u * pderiv4 u (fun w => Y w τ) z)) := by
        simp only [Fin.sum_univ_four]
        simp_rw [hcs_z _ 1 0, hcs_z _ 2 0, hcs_z _ 3 0,
                 hcs_z _ 2 1, hcs_z _ 3 1, hcs_z _ 3 2]
        ring
      simp_rw [hbr, mul_zero, Finset.sum_const_zero] at hdiff0
      linarith
    rw [hcov_comm]
    simp_rw [covDerivCovec4_killing_skew hg hY hz m _, hFY_low]
    unfold covectorLower4
    simp only [Fin.sum_univ_four]
    simp_rw [hgs_z 0 1, hgs_z 0 2, hgs_z 0 3, hgs_z 1 2, hgs_z 1 3, hgs_z 2 3]
    ring
  -- Also `ℒ_Y X♭ = 0` on `U` (`∑_u (Y^u ∂_u X♭_d + X♭_u ∂_d Y^u) = 0`), whose exterior derivative gives `∑_{u,s} R_{dcus} Y^u X^s`!
  have hlie_Xb : ∀ z ∈ U, ∀ d : Fin 4,
      (∑ u : Fin 4,
        (Y z u * pderiv4 u (fun w => covectorLower4 g X w d) z +
         covectorLower4 g X z u * pderiv4 d (fun w => Y w u) z)) = 0 := by
    intro z hz d
    have h1 := hYF_eq z hz d
    unfold covDerivCovec4 at h1
    have hcs_z : ∀ τ u : Fin 4, christoffel4 g z τ u d = christoffel4 g z τ d u := fun τ u =>
      christoffel4_symm_on hg.open_domain (fun w hw => (hg.lorentzian w hw).symm) hz τ u d
    simp only [Fin.sum_univ_four] at h1 ⊢
    simp_rw [hcs_z] at h1
    linarith
  have hYDF : ∀ c d : Fin 4,
      (∑ u : Fin 4, ∑ s : Fin 4, riemannLow4 g x d c u s * Y x u * X x s) =
        -∑ τ : Fin 4, (A τ c * covDerivCovec4 g X x τ d + A τ d * covDerivCovec4 g X x c τ) := by
    intro c d
    -- Differentiate `hlie_Xb` at `x` w.r.t. `c` and `d` and subtract!
    have hXb_cd : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => covectorLower4 g X z μ) U :=
      fun μ => ContDiffOn.sum fun ρ _ => (hg.smooth μ ρ).mul (hX.smooth ρ)
    have h0_c :
        pderiv4 c (fun z =>
          ∑ u : Fin 4,
            (Y z u * pderiv4 u (fun w => covectorLower4 g X w d) z +
             covectorLower4 g X z u * pderiv4 d (fun w => Y w u) z)) x = 0 := by
      have hev :
          (fun z => ∑ u : Fin 4,
            (Y z u * pderiv4 u (fun w => covectorLower4 g X w d) z +
             covectorLower4 g X z u * pderiv4 d (fun w => Y w u) z)) =ᶠ[nhds x]
          fun _ => (0 : ℝ) := by
        filter_upwards [hg.open_domain.mem_nhds hx] with z hz
        exact hlie_Xb z hz d
      rw [pderiv4_eq_of_eventuallyEq hev c, pderiv4_const]
    have h0_d :
        pderiv4 d (fun z =>
          ∑ u : Fin 4,
            (Y z u * pderiv4 u (fun w => covectorLower4 g X w c) z +
             covectorLower4 g X z u * pderiv4 c (fun w => Y w u) z)) x = 0 := by
      have hev :
          (fun z => ∑ u : Fin 4,
            (Y z u * pderiv4 u (fun w => covectorLower4 g X w c) z +
             covectorLower4 g X z u * pderiv4 c (fun w => Y w u) z)) =ᶠ[nhds x]
          fun _ => (0 : ℝ) := by
        filter_upwards [hg.open_domain.mem_nhds hx] with z hz
        exact hlie_Xb z hz c
      rw [pderiv4_eq_of_eventuallyEq hev d, pderiv4_const]
    have hd_Xb_diff : ∀ u m : Fin 4,
        DifferentiableAt ℝ (pderiv4 u (fun w => covectorLower4 g X w m)) x :=
      fun u m =>
        (((contDiffOn_pderiv4_top u hg.open_domain (hXb_cd m)).contDiffAt
          (hg.open_domain.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
    have hXb_diff : ∀ u : Fin 4, DifferentiableAt ℝ (fun w => covectorLower4 g X w u) x :=
      fun u => (((hXb_cd u).contDiffAt (hg.open_domain.mem_nhds hx)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hd_Y_diff : ∀ m u : Fin 4,
        DifferentiableAt ℝ (pderiv4 m (fun w => Y w u)) x :=
      fun m u =>
        (((contDiffOn_pderiv4_top m hg.open_domain (hY.smooth u)).contDiffAt
          (hg.open_domain.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
    have hexp_lie : ∀ p q : Fin 4,
        pderiv4 p (fun z =>
          ∑ u : Fin 4,
            (Y z u * pderiv4 u (fun w => covectorLower4 g X w q) z +
             covectorLower4 g X z u * pderiv4 q (fun w => Y w u) z)) x =
        ∑ u : Fin 4,
          (pderiv4 p (fun z => Y z u) x * pderiv4 u (fun w => covectorLower4 g X w q) x +
           Y x u * pderiv4 u (pderiv4 p (fun w => covectorLower4 g X w q)) x +
           pderiv4 p (fun w => covectorLower4 g X w u) x * pderiv4 q (fun z => Y z u) x +
           covectorLower4 g X x u * pderiv4 p (pderiv4 q (fun z => Y z u)) x) := by
      intro p q
      rw [pderiv4_sum univ (fun u _ =>
        ((hY_diff u).fun_mul (hd_Xb_diff u q)).fun_add ((hXb_diff u).fun_mul (hd_Y_diff q u))) p]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [pderiv4_add ((hY_diff u).fun_mul (hd_Xb_diff u q))
            ((hXb_diff u).fun_mul (hd_Y_diff q u)) p,
          pderiv4_mul (hY_diff u) (hd_Xb_diff u q) p,
          pderiv4_mul (hXb_diff u) (hd_Y_diff q u) p,
          pderiv4_comm p u (((hXb_cd q).contDiffAt (hg.open_domain.mem_nhds hx)).of_le (by simp))]
      ring
    rw [hexp_lie c d] at h0_c
    rw [hexp_lie d c] at h0_d
    have hcomm_Y : ∀ u : Fin 4,
        pderiv4 c (pderiv4 d (fun z => Y z u)) x = pderiv4 d (pderiv4 c (fun z => Y z u)) x :=
      fun u => pderiv4_comm c d (((hY.smooth u).contDiffAt
        (hg.open_domain.mem_nhds hx)).of_le (by simp))
    -- Express `2 F^X = d X♭` around `x` so `pderiv4 u (2 F^X_{cd}) = pderiv4 u (∂_c X♭_d - ∂_d X♭_c)`!
    have hd_2F : ∀ u : Fin 4,
        2 * pderiv4 u (fun y => covDerivCovec4 g X y c d) x =
          pderiv4 u (pderiv4 c (fun w => covectorLower4 g X w d)) x -
          pderiv4 u (pderiv4 d (fun w => covectorLower4 g X w c)) x := by
      intro u
      have hev : (fun y => 2 * covDerivCovec4 g X y c d) =ᶠ[nhds x]
          fun y => pderiv4 c (fun w => covectorLower4 g X w d) y -
                   pderiv4 d (fun w => covectorLower4 g X w c) y := by
        filter_upwards [hg.open_domain.mem_nhds hx] with y hy
        rw [covDerivCovec4_killing_eq_half_curl hg hX hy c d]
        ring
      have hF_diff_x : DifferentiableAt ℝ (fun y => covDerivCovec4 g X y c d) x := by
        have hdet_ne : ∀ y ∈ U, (g y).det ≠ 0 :=
          fun y hy => ne_of_lt (hg.lorentzian y hy).det_neg
        have hF_cd_x : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => covDerivCovec4 g X y c d) U :=
          (contDiffOn_pderiv4_top c hg.open_domain (hXb_cd d)).sub
            (ContDiffOn.sum fun τ _ =>
              (contDiffOn_christoffel4 hg.open_domain hg.smooth hdet_ne τ c d).mul (hXb_cd τ))
        exact (((hF_cd_x).contDiffAt (hg.open_domain.mem_nhds hx)).of_le
          (by simp)).differentiableAt one_ne_zero
      rw [← pderiv4_const_mul hF_diff_x 2 u, pderiv4_eq_of_eventuallyEq hev u,
          pderiv4_sub (hd_Xb_diff c d) (hd_Xb_diff d c) u]
    have hkost : ∀ u : Fin 4,
        (∑ s : Fin 4, riemannLow4 g x d c u s * X x s) =
          pderiv4 u (fun y => covDerivCovec4 g X y c d) x -
          ∑ τ : Fin 4, (christoffel4 g x τ u c * covDerivCovec4 g X x τ d +
                        christoffel4 g x τ u d * covDerivCovec4 g X x c τ) :=
      fun u => (kostant_killing_second_covDeriv4 hg hX hx u c d).symm
    have hsum_u :
        (∑ u : Fin 4, ∑ s : Fin 4, riemannLow4 g x d c u s * Y x u * X x s) =
        ∑ u : Fin 4, Y x u * (∑ s : Fin 4, riemannLow4 g x d c u s * X x s) := by
      simp only [Fin.sum_univ_four]; ring
    rw [hsum_u]
    simp_rw [hkost]
    have hd_Xb_eq : ∀ p q : Fin 4,
        pderiv4 p (fun w => covectorLower4 g X w q) x =
          covDerivCovec4 g X x p q + ∑ τ : Fin 4, christoffel4 g x τ p q * covectorLower4 g X x τ := by
      intro p q; unfold covDerivCovec4; ring
    have hFX_skew : ∀ a b : Fin 4, covDerivCovec4 g X x b a = -covDerivCovec4 g X x a b :=
      fun a b => covDerivCovec4_killing_skew hg hX hx a b
    have hcs_x : ∀ τ a b : Fin 4, christoffel4 g x τ a b = christoffel4 g x τ b a := fun τ a b =>
      christoffel4_symm_on hg.open_domain (fun w hw => (hg.lorentzian w hw).symm) hx τ a b
    dsimp [A]
    -- Multiply by 2 and use `h0_c - h0_d` and `hd_2F`!
    have h2eq :
        2 * (∑ u : Fin 4, Y x u *
          (pderiv4 u (fun y => covDerivCovec4 g X y c d) x -
            ∑ τ : Fin 4, (christoffel4 g x τ u c * covDerivCovec4 g X x τ d +
                          christoffel4 g x τ u d * covDerivCovec4 g X x c τ))) +
        2 * (∑ τ : Fin 4,
          ((pderiv4 c (fun z => Y z τ) x + ∑ ρ : Fin 4, christoffel4 g x τ c ρ * Y x ρ) *
            covDerivCovec4 g X x τ d +
           (pderiv4 d (fun z => Y z τ) x + ∑ ρ : Fin 4, christoffel4 g x τ d ρ * Y x ρ) *
            covDerivCovec4 g X x c τ)) =
        (∑ u : Fin 4,
          (pderiv4 c (fun z => Y z u) x * pderiv4 u (fun w => covectorLower4 g X w d) x +
           Y x u * pderiv4 u (pderiv4 c (fun w => covectorLower4 g X w d)) x +
           pderiv4 c (fun w => covectorLower4 g X w u) x * pderiv4 d (fun z => Y z u) x +
           covectorLower4 g X x u * pderiv4 c (pderiv4 d (fun z => Y z u)) x)) -
        (∑ u : Fin 4,
          (pderiv4 d (fun z => Y z u) x * pderiv4 u (fun w => covectorLower4 g X w c) x +
           Y x u * pderiv4 u (pderiv4 d (fun w => covectorLower4 g X w c)) x +
           pderiv4 d (fun w => covectorLower4 g X w u) x * pderiv4 c (fun z => Y z u) x +
           covectorLower4 g X x u * pderiv4 d (pderiv4 c (fun z => Y z u)) x)) := by
      have hmul2 : ∀ u : Fin 4,
          Y x u * (2 * pderiv4 u (fun y => covDerivCovec4 g X y c d) x) =
            Y x u * (pderiv4 u (pderiv4 c (fun w => covectorLower4 g X w d)) x -
                     pderiv4 u (pderiv4 d (fun w => covectorLower4 g X w c)) x) :=
        fun u => by rw [hd_2F u]
      simp_rw [hcomm_Y]
      have hrew_lhs :
          2 * (∑ u : Fin 4, Y x u *
            (pderiv4 u (fun y => covDerivCovec4 g X y c d) x -
              ∑ τ : Fin 4, (christoffel4 g x τ u c * covDerivCovec4 g X x τ d +
                            christoffel4 g x τ u d * covDerivCovec4 g X x c τ))) =
          (∑ u : Fin 4, Y x u * (2 * pderiv4 u (fun y => covDerivCovec4 g X y c d) x)) -
          2 * (∑ u : Fin 4, Y x u *
            ∑ τ : Fin 4, (christoffel4 g x τ u c * covDerivCovec4 g X x τ d +
                          christoffel4 g x τ u d * covDerivCovec4 g X x c τ)) := by
        simp only [Fin.sum_univ_four]; ring
      rw [hrew_lhs]
      simp_rw [hmul2, hd_Xb_eq]
      have hskew_d : ∀ u : Fin 4, covDerivCovec4 g X x d u = -covDerivCovec4 g X x u d :=
        fun u => hFX_skew u d
      have hskew_c : ∀ u : Fin 4, covDerivCovec4 g X x u c = -covDerivCovec4 g X x c u :=
        fun u => hFX_skew c u
      have hcs_c : ∀ τ u : Fin 4, christoffel4 g x τ c u = christoffel4 g x τ u c :=
        fun τ u => hcs_x τ c u
      have hcs_d : ∀ τ u : Fin 4, christoffel4 g x τ d u = christoffel4 g x τ u d :=
        fun τ u => hcs_x τ d u
      simp only [Fin.sum_univ_four]
      simp_rw [hskew_d 0, hskew_d 1, hskew_d 2, hskew_d 3,
               hskew_c 0, hskew_c 1, hskew_c 2, hskew_c 3,
               hcs_c _ 0, hcs_c _ 1, hcs_c _ 2, hcs_c _ 3,
               hcs_d _ 0, hcs_d _ 1, hcs_d _ 2, hcs_d _ 3]
      ring
    rw [h0_c, h0_d, sub_self] at h2eq
    linarith
  -- Now assemble `(ℒ_Y ω^X)_v` and collapse via `leviCivita4_trace_contraction4` and `htr_A = 0`!
  have hYF_x : ∀ μ : Fin 4,
      (∑ u : Fin 4, Y x u * covDerivCovec4 g X x u μ) =
        -∑ τ : Fin 4, covectorLower4 g X x τ * A τ μ := hYF_eq x hx
  have h1st :
      (∑ u : Fin 4, Y x u *
        (-(Real.sqrt (-(g x).det))⁻¹ *
          ∑ α : Fin 4, g x v α *
            ∑ μ : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
              leviCivita4 α μ c d *
                (covDerivCovec4 g X x u μ * covDerivCovec4 g X x c d +
                 covectorLower4 g X x μ * ∑ s : Fin 4, riemannLow4 g x d c u s * X x s))) =
      (Real.sqrt (-(g x).det))⁻¹ *
        ∑ α : Fin 4, g x v α *
          ∑ μ : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
            (∑ τ : Fin 4,
              (A μ τ * leviCivita4 α τ c d +
               A c τ * leviCivita4 α μ τ d +
               A d τ * leviCivita4 α μ c τ)) *
            covectorLower4 g X x μ * covDerivCovec4 g X x c d := by
    have hpush_u :
        (∑ u : Fin 4, Y x u *
          (-(Real.sqrt (-(g x).det))⁻¹ *
            ∑ α : Fin 4, g x v α *
              ∑ μ : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
                leviCivita4 α μ c d *
                  (covDerivCovec4 g X x u μ * covDerivCovec4 g X x c d +
                   covectorLower4 g X x μ * ∑ s : Fin 4, riemannLow4 g x d c u s * X x s))) =
        -(Real.sqrt (-(g x).det))⁻¹ *
          ∑ α : Fin 4, g x v α *
            ∑ μ : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
              leviCivita4 α μ c d *
                ((∑ u : Fin 4, Y x u * covDerivCovec4 g X x u μ) * covDerivCovec4 g X x c d +
                 covectorLower4 g X x μ *
                   (∑ u : Fin 4, ∑ s : Fin 4, riemannLow4 g x d c u s * Y x u * X x s)) := by
      have hu_in : ∀ u : Fin 4,
          Y x u *
            (-(Real.sqrt (-(g x).det))⁻¹ *
              ∑ α : Fin 4, g x v α *
                ∑ μ : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
                  leviCivita4 α μ c d *
                    (covDerivCovec4 g X x u μ * covDerivCovec4 g X x c d +
                     covectorLower4 g X x μ * ∑ s : Fin 4, riemannLow4 g x d c u s * X x s)) =
          ∑ α : Fin 4, -(Real.sqrt (-(g x).det))⁻¹ * (g x v α *
            ∑ μ : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
              leviCivita4 α μ c d *
                ((Y x u * covDerivCovec4 g X x u μ) * covDerivCovec4 g X x c d +
                 covectorLower4 g X x μ * ∑ s : Fin 4, riemannLow4 g x d c u s * Y x u * X x s)) := by
        intro u
        rw [← mul_assoc, Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [mul_comm (Y x u) (-(Real.sqrt (-(g x).det))⁻¹), mul_assoc]
        congr 1
        rw [← mul_assoc, mul_comm (Y x u) (g x v α), mul_assoc]
        congr 1
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun c _ =>
          Finset.sum_congr rfl fun d _ => ?_
        rw [mul_left_comm (Y x u) (leviCivita4 α μ c d), mul_add]
        congr 2
        · ring
        · rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun s _ => by ring
      simp_rw [hu_in]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      simp_rw [← Finset.mul_sum]
      congr 2
      rw [sum3_comm_first]
      refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun c _ =>
        Finset.sum_congr rfl fun d _ => ?_
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    rw [hpush_u]
    have hpull_neg : ∀ S : ℝ, -(Real.sqrt (-(g x).det))⁻¹ * S = (Real.sqrt (-(g x).det))⁻¹ * (-S) :=
      fun _ => by ring
    rw [hpull_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← mul_neg]
    congr 1
    simp_rw [hYF_x, hYDF]
    -- Fix `α`; relabel `μ ↔ τ`, `c ↔ τ`, `d ↔ τ` without 5-fold ring!
    have hsplit3 :
        -(∑ μ : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
          leviCivita4 α μ c d *
            ((-∑ τ : Fin 4, covectorLower4 g X x τ * A τ μ) * covDerivCovec4 g X x c d +
             covectorLower4 g X x μ *
               (-∑ τ : Fin 4,
                 (A τ c * covDerivCovec4 g X x τ d + A τ d * covDerivCovec4 g X x c τ)))) =
        (∑ μ : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
          leviCivita4 α μ c d * (∑ τ : Fin 4, covectorLower4 g X x τ * A τ μ) *
            covDerivCovec4 g X x c d) +
        (∑ μ : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
          leviCivita4 α μ c d * covectorLower4 g X x μ *
            (∑ τ : Fin 4, A τ c * covDerivCovec4 g X x τ d)) +
        (∑ μ : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
          leviCivita4 α μ c d * covectorLower4 g X x μ *
            (∑ τ : Fin 4, A τ d * covDerivCovec4 g X x c τ)) := by
      rw [← Finset.sum_neg_distrib]
      simp_rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun μ _ => by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun c _ => by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun d _ => by rw [Finset.sum_add_distrib]; ring
    rw [hsplit3]
    have ht1 :
        (∑ μ : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
          leviCivita4 α μ c d * (∑ τ : Fin 4, covectorLower4 g X x τ * A τ μ) *
            covDerivCovec4 g X x c d) =
        ∑ μ : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
          (∑ τ : Fin 4, A μ τ * leviCivita4 α τ c d) *
            covectorLower4 g X x μ * covDerivCovec4 g X x c d := by
      have hp1 : ∀ μ : Fin 4,
          (∑ c : Fin 4, ∑ d : Fin 4,
            leviCivita4 α μ c d * (∑ τ : Fin 4, covectorLower4 g X x τ * A τ μ) *
              covDerivCovec4 g X x c d) =
          ∑ τ : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
            (A τ μ * leviCivita4 α μ c d) * covectorLower4 g X x τ *
              covDerivCovec4 g X x c d := by
        intro μ
        have hp0 : ∀ c d : Fin 4,
            leviCivita4 α μ c d * (∑ τ : Fin 4, covectorLower4 g X x τ * A τ μ) *
              covDerivCovec4 g X x c d =
            ∑ τ : Fin 4, (A τ μ * leviCivita4 α μ c d) * covectorLower4 g X x τ *
              covDerivCovec4 g X x c d := by
          intro c d; simp_rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun τ _ => by ring
        simp_rw [hp0]
        have hc0 : ∀ c : Fin 4,
            (∑ d : Fin 4, ∑ τ : Fin 4,
              (A τ μ * leviCivita4 α μ c d) * covectorLower4 g X x τ *
                covDerivCovec4 g X x c d) =
            ∑ τ : Fin 4, ∑ d : Fin 4,
              (A τ μ * leviCivita4 α μ c d) * covectorLower4 g X x τ *
                covDerivCovec4 g X x c d :=
          fun _ => Finset.sum_comm
        simp_rw [hc0]
        exact Finset.sum_comm
      simp_rw [hp1]
      rw [sum2_swap_args]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun d _ => by simp_rw [Finset.sum_mul]
    have ht2 :
        (∑ μ : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
          leviCivita4 α μ c d * covectorLower4 g X x μ *
            (∑ τ : Fin 4, A τ c * covDerivCovec4 g X x τ d)) =
        ∑ μ : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
          (∑ τ : Fin 4, A c τ * leviCivita4 α μ τ d) *
            covectorLower4 g X x μ * covDerivCovec4 g X x c d := by
      refine Finset.sum_congr rfl fun μ _ => ?_
      have hp1 : ∀ c : Fin 4,
          (∑ d : Fin 4, leviCivita4 α μ c d * covectorLower4 g X x μ *
            (∑ τ : Fin 4, A τ c * covDerivCovec4 g X x τ d)) =
          ∑ τ : Fin 4, ∑ d : Fin 4,
            (A τ c * leviCivita4 α μ c d) * covectorLower4 g X x μ *
              covDerivCovec4 g X x τ d := by
        intro c
        have hp0 : ∀ d : Fin 4,
            leviCivita4 α μ c d * covectorLower4 g X x μ *
              (∑ τ : Fin 4, A τ c * covDerivCovec4 g X x τ d) =
            ∑ τ : Fin 4, (A τ c * leviCivita4 α μ c d) * covectorLower4 g X x μ *
              covDerivCovec4 g X x τ d := by
          intro d; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun τ _ => by ring
        simp_rw [hp0]; exact Finset.sum_comm
      simp_rw [hp1]
      rw [sum2_swap_args]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun d _ => by simp_rw [Finset.sum_mul]
    have ht3 :
        (∑ μ : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
          leviCivita4 α μ c d * covectorLower4 g X x μ *
            (∑ τ : Fin 4, A τ d * covDerivCovec4 g X x c τ)) =
        ∑ μ : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
          (∑ τ : Fin 4, A d τ * leviCivita4 α μ c τ) *
            covectorLower4 g X x μ * covDerivCovec4 g X x c d := by
      refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun c _ => ?_
      have hp0 : ∀ d : Fin 4,
          leviCivita4 α μ c d * covectorLower4 g X x μ *
            (∑ τ : Fin 4, A τ d * covDerivCovec4 g X x c τ) =
          ∑ τ : Fin 4, (A τ d * leviCivita4 α μ c d) * covectorLower4 g X x μ *
            covDerivCovec4 g X x c τ := by
        intro d; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun τ _ => by ring
      simp_rw [hp0]
      rw [sum2_swap_args]
      exact Finset.sum_congr rfl fun d _ => by simp_rw [Finset.sum_mul]
    rw [ht1, ht2, ht3]
    simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun c _ =>
      Finset.sum_congr rfl fun d _ => by simp_rw [Finset.sum_mul, add_mul, Finset.sum_add_distrib]
  have h2nd :
      (∑ u : Fin 4, twistOneForm4 g X x u * A u v) =
      (Real.sqrt (-(g x).det))⁻¹ *
        ∑ α : Fin 4, g x v α *
          ∑ μ : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
            (∑ τ : Fin 4, A α τ * leviCivita4 τ μ c d) *
              covectorLower4 g X x μ * covDerivCovec4 g X x c d := by
    unfold twistOneForm4
    have hA_skew : ∀ τ : Fin 4,
        (∑ u : Fin 4, g x u τ * A u v) = -∑ α : Fin 4, g x v α * A α τ := by
      intro τ
      have h1 : (∑ u : Fin 4, g x u τ * A u v) = covDerivCovec4 g Y x v τ := by
        rw [← hA_low v τ]
        exact Finset.sum_congr rfl fun u _ => by rw [hgs u τ]
      have h2 : (∑ α : Fin 4, g x v α * A α τ) = covDerivCovec4 g Y x τ v := hA_low τ v
      rw [h1, h2, covDerivCovec4_killing_skew hg hY hx τ v]
    have hpull :
        (∑ u : Fin 4,
          (-(Real.sqrt (-(g x).det))⁻¹ * ∑ τ : Fin 4, g x u τ * twistDualVec4 g X x τ) *
            A u v) =
        -(Real.sqrt (-(g x).det))⁻¹ *
          ∑ τ : Fin 4, (∑ u : Fin 4, g x u τ * A u v) * twistDualVec4 g X x τ := by
      have hu1 : ∀ u : Fin 4,
          (-(Real.sqrt (-(g x).det))⁻¹ * ∑ τ : Fin 4, g x u τ * twistDualVec4 g X x τ) * A u v =
          ∑ τ : Fin 4, -(Real.sqrt (-(g x).det))⁻¹ * ((g x u τ * A u v) * twistDualVec4 g X x τ) := by
        intro u
        rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun τ _ => by ring
      simp_rw [hu1]
      rw [Finset.sum_comm, Finset.mul_sum]
      exact Finset.sum_congr rfl fun τ _ => by rw [← Finset.mul_sum, Finset.sum_mul]
    rw [hpull]
    simp_rw [hA_skew]
    have hswap_ατ :
        -(Real.sqrt (-(g x).det))⁻¹ *
          (∑ τ : Fin 4, (-∑ α : Fin 4, g x v α * A α τ) * twistDualVec4 g X x τ) =
        (Real.sqrt (-(g x).det))⁻¹ *
          ∑ α : Fin 4, g x v α * (∑ τ : Fin 4, A α τ * twistDualVec4 g X x τ) := by
      have hneg_out :
          (∑ τ : Fin 4, (-∑ α : Fin 4, g x v α * A α τ) * twistDualVec4 g X x τ) =
          -∑ α : Fin 4, g x v α * (∑ τ : Fin 4, A α τ * twistDualVec4 g X x τ) := by
        simp_rw [neg_mul]
        rw [Finset.sum_neg_distrib]
        congr 1
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun τ _ => by ring
      rw [hneg_out]
      ring
    rw [hswap_ατ]
    congr 1
    refine Finset.sum_congr rfl fun α _ => ?_
    congr 1
    unfold twistDualVec4
    have hmul_in : ∀ τ : Fin 4,
        A α τ * (∑ μ : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
          leviCivita4 τ μ c d * covectorLower4 g X x μ * covDerivCovec4 g X x c d) =
        ∑ μ : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
          (A α τ * leviCivita4 τ μ c d) * covectorLower4 g X x μ * covDerivCovec4 g X x c d := by
      intro τ; simp_rw [Finset.mul_sum, mul_assoc]
    simp_rw [hmul_in]
    rw [sum3_comm_first]
    exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun c _ =>
      Finset.sum_congr rfl fun d _ => by simp_rw [Finset.sum_mul]
  rw [h1st, h2nd, ← mul_add, ← Finset.sum_add_distrib]
  have htr_At : (∑ τ : Fin 4, A τ τ) = 0 := htr_A
  have hzero_each : ∀ α : Fin 4,
      g x v α *
        (∑ μ : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
          (∑ τ : Fin 4,
            (A μ τ * leviCivita4 α τ c d +
             A c τ * leviCivita4 α μ τ d +
             A d τ * leviCivita4 α μ c τ)) *
          covectorLower4 g X x μ * covDerivCovec4 g X x c d) +
      g x v α *
        (∑ μ : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
          (∑ τ : Fin 4, A α τ * leviCivita4 τ μ c d) *
            covectorLower4 g X x μ * covDerivCovec4 g X x c d) = 0 := by
    intro α
    rw [← mul_add]
    suffices h0 :
        (∑ μ : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
          (∑ τ : Fin 4,
            (A μ τ * leviCivita4 α τ c d +
             A c τ * leviCivita4 α μ τ d +
             A d τ * leviCivita4 α μ c τ)) *
          covectorLower4 g X x μ * covDerivCovec4 g X x c d) +
        (∑ μ : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
          (∑ τ : Fin 4, A α τ * leviCivita4 τ μ c d) *
            covectorLower4 g X x μ * covDerivCovec4 g X x c d) = 0 by
      rw [h0, mul_zero]
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun μ _ => Finset.sum_eq_zero fun c _ =>
      Finset.sum_eq_zero fun d _ => ?_
    have hcomb_τ :
        (∑ τ : Fin 4,
          (A μ τ * leviCivita4 α τ c d +
           A c τ * leviCivita4 α μ τ d +
           A d τ * leviCivita4 α μ c τ)) *
          covectorLower4 g X x μ * covDerivCovec4 g X x c d +
        (∑ τ : Fin 4, A α τ * leviCivita4 τ μ c d) *
          covectorLower4 g X x μ * covDerivCovec4 g X x c d =
        (∑ τ : Fin 4,
          (A α τ * leviCivita4 τ μ c d +
           A μ τ * leviCivita4 α τ c d +
           A c τ * leviCivita4 α μ τ d +
           A d τ * leviCivita4 α μ c τ)) *
          covectorLower4 g X x μ * covDerivCovec4 g X x c d := by
      have hs :
          (∑ τ : Fin 4,
            (A μ τ * leviCivita4 α τ c d +
             A c τ * leviCivita4 α μ τ d +
             A d τ * leviCivita4 α μ c τ)) +
          (∑ τ : Fin 4, A α τ * leviCivita4 τ μ c d) =
          ∑ τ : Fin 4,
            (A α τ * leviCivita4 τ μ c d +
             A μ τ * leviCivita4 α τ c d +
             A c τ * leviCivita4 α μ τ d +
             A d τ * leviCivita4 α μ c τ) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun τ _ => by ring
      rw [← hs]; ring
    rw [hcomb_τ, leviCivita4_trace_contraction4 (fun τ β => A β τ) α μ c d, htr_At]
    ring
  simp_rw [hzero_each, Finset.sum_const_zero, mul_zero]

/-- On a connected open 4D pure-vacuum domain `U`, the contraction `∑_u Y^u ω^X_u` of any two
commuting Killing vector fields `[Y, X] = 0` is constant across `U`. -/
theorem twist_contraction_const_of_commuting_killing_vacuum
    {g : Sym2Field4} {X Y : VecField4} {U : Set Vec4}
    (hvac : SatisfiesEinsteinVacuum4 g U) (hU_conn : IsPreconnected U)
    (hX : IsKillingField4 X g U) (hY : IsKillingField4 Y g U)
    (hcomm : ∀ z ∈ U, lieBracket4 Y X z = 0)
    {x y : Vec4} (hx : x ∈ U) (hy : y ∈ U) :
    (∑ u : Fin 4, Y y u * twistOneForm4 g X y u) =
      (∑ u : Fin 4, Y x u * twistOneForm4 g X x u) := by
  let φ : Vec4 → ℝ := fun z => ∑ u : Fin 4, Y z u * twistOneForm4 g X z u
  have hφ_cd : ContDiffOn ℝ (⊤ : ℕ∞) φ U :=
    ContDiffOn.sum fun u _ =>
      (hY.smooth u).mul (contDiffOn_twistOneForm4 hvac.toIsSmoothLorentzianMetric4 hX u)
  have hφ_fderiv0 : ∀ z ∈ U, HasFDerivAt φ (0 : Vec4 →L[ℝ] ℝ) z := by
    intro z hz
    have hdiff : DifferentiableAt ℝ φ z :=
      (((hφ_cd.contDiffAt (hvac.open_domain.mem_nhds hz)).of_le
        (by simp)).differentiableAt one_ne_zero)
    have hpd0 : ∀ v : Fin 4, pderiv4 v φ z = 0 := by
      intro v
      have hY_d : ∀ u : Fin 4, DifferentiableAt ℝ (fun w => Y w u) z := fun u =>
        (((hY.smooth u).contDiffAt (hvac.open_domain.mem_nhds hz)).of_le
          (by simp)).differentiableAt one_ne_zero
      have hω_d : ∀ u : Fin 4, DifferentiableAt ℝ (fun w => twistOneForm4 g X w u) z := fun u =>
        ((((contDiffOn_twistOneForm4 hvac.toIsSmoothLorentzianMetric4 hX u).contDiffAt
          (hvac.open_domain.mem_nhds hz)).of_le (by simp)).differentiableAt one_ne_zero)
      dsimp [φ]
      rw [pderiv4_sum univ (fun u _ => (hY_d u).fun_mul (hω_d u)) v]
      have hsum :
          (∑ u : Fin 4, pderiv4 v (fun w => Y w u * twistOneForm4 g X w u) z) =
          ∑ u : Fin 4,
            (Y z u * pderiv4 u (fun w => twistOneForm4 g X w v) z +
             twistOneForm4 g X z u * pderiv4 v (fun w => Y w u) z) := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [pderiv4_mul (hY_d u) (hω_d u) v,
            pderiv4_twistOneForm4_comm_of_vacuum hvac hX hz v u]
        ring
      rw [hsum]
      exact lieDeriv_twistOneForm4_eq_zero hvac.toIsSmoothLorentzianMetric4 hX hY hcomm hz v
    have hf0 : fderiv ℝ φ z = 0 := by
      ext w
      rw [fderiv_apply_eq_sum_pderiv4]
      simp [hpd0]
    simpa [hf0] using hdiff.hasFDerivAt
  exact eq_on_isPreconnected_of_hasFDerivAt_zero hvac.open_domain hU_conn hφ_fderiv0 hx hy

/-- Explicit identities relating `papapetrouFourForm4 T Z T` and `papapetrouFourForm4 T Z Z` to
contractions with the Ernst twist 1-forms `ω^T` and `ω^Z`. -/
lemma papapetrouFourForm4_eq_twist_contractions
    {g : Sym2Field4} {T Z : VecField4} {x : Vec4}
    (hlor : IsLorentzianMatrix4 (g x)) :
    papapetrouFourForm4 T Z T g x =
      Real.sqrt (-(g x).det) * (∑ σ : Fin 4, Z x σ * twistOneForm4 g T x σ) ∧
    papapetrouFourForm4 T Z Z g x =
      -Real.sqrt (-(g x).det) * (∑ σ : Fin 4, T x σ * twistOneForm4 g Z x σ) := by
  have hpos : 0 < -(g x).det := neg_pos.mpr hlor.det_neg
  have hsdet_ne : Real.sqrt (-(g x).det) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hgs : ∀ a b : Fin 4, g x a b = g x b a := fun a b => by
    have := congr_fun (congr_fun hlor.symm b) a
    simpa [Matrix.transpose_apply] using this
  have hlow_comm : ∀ (Y : VecField4) (α : Fin 4),
      (∑ σ : Fin 4, Y x σ * g x σ α) = covectorLower4 g Y x α := by
    intro Y α
    unfold covectorLower4
    exact Finset.sum_congr rfl fun σ _ => by rw [hgs σ α, mul_comm]
  have hpull_twist : ∀ (X Y : VecField4),
      Real.sqrt (-(g x).det) * (∑ σ : Fin 4, Y x σ * twistOneForm4 g X x σ) =
        -∑ α : Fin 4, covectorLower4 g Y x α * twistDualVec4 g X x α := by
    intro X Y
    unfold twistOneForm4
    have h1 :
        (∑ σ : Fin 4, Y x σ *
          (-(Real.sqrt (-(g x).det))⁻¹ * ∑ α : Fin 4, g x σ α * twistDualVec4 g X x α)) =
        -(Real.sqrt (-(g x).det))⁻¹ *
          ∑ α : Fin 4, (∑ σ : Fin 4, Y x σ * g x σ α) * twistDualVec4 g X x α := by
      have hσ : ∀ σ : Fin 4,
          Y x σ * (-(Real.sqrt (-(g x).det))⁻¹ * ∑ α : Fin 4, g x σ α * twistDualVec4 g X x α) =
          ∑ α : Fin 4, -(Real.sqrt (-(g x).det))⁻¹ * ((Y x σ * g x σ α) * twistDualVec4 g X x α) := by
        intro σ
        rw [← mul_assoc, Finset.mul_sum]
        exact Finset.sum_congr rfl fun α _ => by ring
      simp_rw [hσ]
      rw [Finset.sum_comm, Finset.mul_sum]
      exact Finset.sum_congr rfl fun α _ => by rw [← Finset.mul_sum, Finset.sum_mul]
    rw [h1]
    simp_rw [hlow_comm Y]
    field_simp [hsdet_ne]
  constructor
  · rw [hpull_twist T Z]
    unfold papapetrouFourForm4 twistDualVec4
    simp_rw [mul_assoc]
    rw [sum_perm_fin4_eq_sum_leviCivita4
      (fun a b c d =>
        covectorLower4 g T x a * (covectorLower4 g Z x b * covDerivCovec4 g T x c d))]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun δ _ => ?_
    rw [leviCivita4_swap12 α μ γ δ]
    ring
  · rw [show -Real.sqrt (-(g x).det) * (∑ σ : Fin 4, T x σ * twistOneForm4 g Z x σ) =
        -(Real.sqrt (-(g x).det) * (∑ σ : Fin 4, T x σ * twistOneForm4 g Z x σ)) by ring,
        hpull_twist Z T, neg_neg]
    unfold papapetrouFourForm4 twistDualVec4
    simp_rw [mul_assoc]
    rw [sum_perm_fin4_eq_sum_leviCivita4
      (fun a b c d =>
        covectorLower4 g T x a * (covectorLower4 g Z x b * covDerivCovec4 g Z x c d))]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun δ _ => by ring

/-- **Axis-Evaluated Papapetrou–Carter Circularity** (Radu `arXiv:2609.23872v3`, Lemma 3.1,
adapted from bifurcation-sphere evaluation to an axis zero `Z(x_ax) = 0`):
on any connected open subset `U ⊆ stationaryCylinder4 S.Ω₃` carrying a smooth Killing field `Z`
commuting with `T = ∂₀` and admitting at least one point `x_ax ∈ U` with `Z(x_ax) = 0`, both
Papapetrou–Carter circularity 4-forms vanish identically on `U`, and `Z` is orthogonal to `ω^T`
everywhere on `U`. -/
theorem papapetrou_circularity_of_zero_point
    (S : RotatingDegenerateVacuumExterior4)
    {U : Set Vec4} {Z : VecField4}
    (hU_open : IsOpen U) (hU_conn : IsPreconnected U)
    (hU_sub : U ⊆ stationaryCylinder4 S.Ω₃)
    (hZ : IsKillingField4 Z S.g U)
    (hcomm : ∀ x ∈ U, lieBracket4 stationaryVec4 Z x = 0)
    {x_ax : Vec4} (hx_ax : x_ax ∈ U) (hZ_ax : Z x_ax = 0) :
    SatisfiesPapapetrouCircularity4 stationaryVec4 Z S.g U ∧
    ∀ x ∈ U, (∑ u : Fin 4, Z x u * twistOneForm4 S.g stationaryVec4 x u) = 0 := by
  have hvacU : SatisfiesEinsteinVacuum4 S.g U :=
    { open_domain := hU_open
      smooth := fun μ ν => (S.vacuum.smooth μ ν).mono hU_sub
      lorentzian := fun x hx => S.vacuum.lorentzian x (hU_sub hx)
      ricci_zero := fun x hx => S.vacuum.ricci_zero x (hU_sub hx) }
  have hTU : IsKillingField4 stationaryVec4 S.g U :=
    { smooth := fun μ => (S.stationary_killing.smooth μ).mono hU_sub
      killing := fun x hx => S.stationary_killing.killing x (hU_sub hx) }
  have hcomm_ZT : ∀ x ∈ U, lieBracket4 Z stationaryVec4 x = 0 := by
    intro x hx
    ext σ
    have h0 := congr_fun (hcomm x hx) σ
    unfold lieBracket4 at h0 ⊢
    simp only [Pi.zero_apply, Fin.sum_univ_four] at h0 ⊢
    linarith
  have hZωT : ∀ x ∈ U, (∑ u : Fin 4, Z x u * twistOneForm4 S.g stationaryVec4 x u) = 0 := by
    intro x hx
    rw [twist_contraction_const_of_commuting_killing_vacuum hvacU hU_conn hTU hZ hcomm_ZT hx_ax hx,
        hZ_ax]
    simp
  have hTωZ : ∀ x ∈ U, (∑ u : Fin 4, stationaryVec4 x u * twistOneForm4 S.g Z x u) = 0 := by
    intro x hx
    rw [twist_contraction_const_of_commuting_killing_vacuum hvacU hU_conn hZ hTU hcomm hx_ax hx]
    have hωZ_ax : ∀ u : Fin 4, twistOneForm4 S.g Z x_ax u = 0 := by
      intro u
      unfold twistOneForm4 twistDualVec4 covectorLower4
      rw [hZ_ax]
      simp
    simp [hωZ_ax]
  refine ⟨fun x hx => ?_, hZωT⟩
  obtain ⟨hp1, hp2⟩ := papapetrouFourForm4_eq_twist_contractions
    (T := stationaryVec4) (Z := Z) (S.vacuum.lorentzian x (hU_sub hx))
  rw [hp1, hp2, hZωT x hx, hTωZ x hx, mul_zero, mul_zero]
  exact ⟨rfl, rfl⟩

/-! ### 4. Global twist potential `ψ` on `S.Ω₃` and absence of local maxima on the ergosurface -/

/-- Any Ernst twist 1-form `ω^X` is pointwise orthogonal to `X`: `∑_σ X^σ ω^X_σ = 0`. -/
lemma twistOneForm4_self_contraction_eq_zero
    {g : Sym2Field4} (X : VecField4) {x : Vec4} (hsymm : (g x).IsSymm) :
    (∑ σ : Fin 4, X x σ * twistOneForm4 g X x σ) = 0 := by
  have hgs : ∀ a b : Fin 4, g x a b = g x b a := fun a b => by
    have := congr_fun (congr_fun hsymm b) a
    simpa [Matrix.transpose_apply] using this
  unfold twistOneForm4
  have hpull :
      (∑ σ : Fin 4, X x σ *
        (-(Real.sqrt (-(g x).det))⁻¹ * ∑ α : Fin 4, g x σ α * twistDualVec4 g X x α)) =
      -(Real.sqrt (-(g x).det))⁻¹ *
        ∑ α : Fin 4, covectorLower4 g X x α * twistDualVec4 g X x α := by
    have h1 : ∀ σ : Fin 4,
        X x σ * (-(Real.sqrt (-(g x).det))⁻¹ * ∑ α : Fin 4, g x σ α * twistDualVec4 g X x α) =
        ∑ α : Fin 4, -(Real.sqrt (-(g x).det))⁻¹ * ((g x α σ * X x σ) * twistDualVec4 g X x α) := by
      intro σ
      rw [← mul_assoc, Finset.mul_sum]
      exact Finset.sum_congr rfl fun α _ => by rw [hgs σ α]; ring
    simp_rw [h1]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    rw [← Finset.sum_mul]
    rfl
  rw [hpull]
  suffices hzero : (∑ α : Fin 4, covectorLower4 g X x α * twistDualVec4 g X x α) = 0 by
    rw [hzero, mul_zero]
  unfold twistDualVec4
  have h2 :
      2 * (∑ α : Fin 4, covectorLower4 g X x α *
        ∑ μ : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
          leviCivita4 α μ γ δ * covectorLower4 g X x μ * covDerivCovec4 g X x γ δ) = 0 := by
    have hpush :
        (∑ α : Fin 4, covectorLower4 g X x α *
          ∑ μ : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
            leviCivita4 α μ γ δ * covectorLower4 g X x μ * covDerivCovec4 g X x γ δ) =
        ∑ α : Fin 4, ∑ μ : Fin 4,
          covectorLower4 g X x α * covectorLower4 g X x μ *
            (∑ γ : Fin 4, ∑ δ : Fin 4, leviCivita4 α μ γ δ * covDerivCovec4 g X x γ δ) := by
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun δ _ => by ring
    rw [hpush]
    let M : Fin 4 → Fin 4 → ℝ := fun α μ =>
      covectorLower4 g X x α * covectorLower4 g X x μ *
        (∑ γ : Fin 4, ∑ δ : Fin 4, leviCivita4 α μ γ δ * covDerivCovec4 g X x γ δ)
    change 2 * (∑ α : Fin 4, ∑ μ : Fin 4, M α μ) = 0
    have hM_skew : ∀ α μ : Fin 4, M μ α = -M α μ := by
      intro α μ
      dsimp only [M]
      have hlc :
          (∑ γ : Fin 4, ∑ δ : Fin 4, leviCivita4 μ α γ δ * covDerivCovec4 g X x γ δ) =
          -(∑ γ : Fin 4, ∑ δ : Fin 4, leviCivita4 α μ γ δ * covDerivCovec4 g X x γ δ) := by
        simp_rw [leviCivita4_swap12 α μ, neg_mul, Finset.sum_neg_distrib]
      rw [hlc]; ring
    have hswap : (∑ α : Fin 4, ∑ μ : Fin 4, M α μ) = -(∑ α : Fin 4, ∑ μ : Fin 4, M α μ) := by
      calc
        (∑ α : Fin 4, ∑ μ : Fin 4, M α μ)
          = ∑ α : Fin 4, ∑ μ : Fin 4, M μ α := sum2_swap_args M
        _ = ∑ α : Fin 4, ∑ μ : Fin 4, (-M α μ) :=
            Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun μ _ => hM_skew α μ
        _ = -(∑ α : Fin 4, ∑ μ : Fin 4, M α μ) := by simp_rw [Finset.sum_neg_distrib]
    linarith
  linarith

/-- For the stationary vector field `T = ∂₀`, the time component `ω^T_0(x)` vanishes identically
at every point where `g(x)` is symmetric. -/
lemma twistOneForm4_stationary_zero_comp
    {g : Sym2Field4} {x : Vec4} (hsymm : (g x).IsSymm) :
    twistOneForm4 g stationaryVec4 x 0 = 0 := by
  have h := twistOneForm4_self_contraction_eq_zero (g := g) stationaryVec4 hsymm
  simpa [stationaryVec4, basisVec4_apply] using h

lemma pderiv3_comp_spacetimePoint4_zero {f : Vec4 → ℝ} {q : Vec3}
    (hf : DifferentiableAt ℝ f (spacetimePoint4 0 q)) (i : Fin 3) :
    pderiv3 i (fun q' => f (spacetimePoint4 0 q')) q =
      pderiv4 i.succ f (spacetimePoint4 0 q) := by
  let Lsp : Vec3 →L[ℝ] Vec4 :=
    ContinuousLinearMap.pi fun μ : Fin 4 => Fin.cases (0 : Vec3 →L[ℝ] ℝ) coordCLM3 μ
  have hsp : HasFDerivAt (spacetimePoint4 0) Lsp q := by
    rw [hasFDerivAt_pi]
    intro μ
    refine Fin.cases ?_ ?_ μ
    · simpa [spacetimePoint4, Lsp] using hasFDerivAt_const (0 : ℝ) q
    · intro j
      exact (coordCLM3 j).hasFDerivAt
  have hc : HasFDerivAt (fun q' => f (spacetimePoint4 0 q'))
      ((fderiv ℝ f (spacetimePoint4 0 q)).comp Lsp) q :=
    hf.hasFDerivAt.comp q hsp
  have hL_basis : Lsp (basisVec3 i) = basisVec4 i.succ := by
    ext μ
    refine Fin.cases ?_ ?_ μ
    · simp [Lsp, basisVec4_apply, (Fin.succ_ne_zero i).symm]
    · intro j
      simp [Lsp, basisVec3_apply, basisVec4_apply]
  unfold pderiv3 pderiv4
  rw [hc.fderiv, ContinuousLinearMap.comp_apply, hL_basis]

namespace RotatingDegenerateVacuumExterior4

variable (S : RotatingDegenerateVacuumExterior4)

/-- Time-independence of the stationary Ernst twist 1-form `ω^T` along `ℝ × S.Ω₃`. -/
lemma twistOneForm4_stationary_spacetimePoint4_eq
    {q : Vec3} (hq : q ∈ S.Ω₃) (t : ℝ) (σ : Fin 4) :
    twistOneForm4 S.g stationaryVec4 (spacetimePoint4 t q) σ =
      twistOneForm4 S.g stationaryVec4 (spacetimePoint4 0 q) σ := by
  have hlow : ∀ (y : Vec4) (μ : Fin 4),
      covectorLower4 S.g stationaryVec4 y μ = S.g y μ 0 := by
    intro y μ
    unfold covectorLower4
    simp [stationaryVec4, basisVec4_apply]
  have hcov : ∀ γ δ : Fin 4,
      covDerivCovec4 S.g stationaryVec4 (spacetimePoint4 t q) γ δ =
        covDerivCovec4 S.g stationaryVec4 (spacetimePoint4 0 q) γ δ := by
    intro γ δ
    unfold covDerivCovec4
    simp_rw [hlow]
    rw [S.pderiv4_metric_spacetimePoint4_eq hq t γ δ 0]
    congr 1
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [S.christoffel4_spacetimePoint4_eq hq t τ γ δ,
        congr_fun (congr_fun (S.metric_spacetimePoint4_eq hq t) τ) 0]
  have hdual : ∀ α : Fin 4,
      twistDualVec4 S.g stationaryVec4 (spacetimePoint4 t q) α =
        twistDualVec4 S.g stationaryVec4 (spacetimePoint4 0 q) α := by
    intro α
    unfold twistDualVec4
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun γ _ =>
      Finset.sum_congr rfl fun δ _ => ?_
    rw [hlow _ μ, hlow _ μ,
        congr_fun (congr_fun (S.metric_spacetimePoint4_eq hq t) μ) 0, hcov γ δ]
  unfold twistOneForm4
  rw [S.metric_spacetimePoint4_eq hq t]
  congr 1
  exact Finset.sum_congr rfl fun α _ => by rw [hdual α]

/-- **Ergosurface Orthogonality and Norm Equality between `d[g(T, T)]` and `ω^T`**
(Radu `arXiv:2609.23872v3`, Lemma 2.2, eq. `(2.13)`):
at every point `x ∈ S.ergosurface`, `⟨d[g(T, T)], ω^T⟩_{g⁻¹} = 0`,
`|ω^T|_g² = |d[g(T, T)]|_g²`, and `0 < |ω^T|_g²`. -/
theorem ergosurface_twist_orth_and_norm_eq {x : Vec4} (hx : x ∈ S.ergosurface) :
    invBilinForm4 (S.g x)
      (fun μ => pderiv4 μ (killingNorm4 stationaryVec4 S.g) x)
      (twistOneForm4 S.g stationaryVec4 x) = 0 ∧
    invQuadForm4 (S.g x) (twistOneForm4 S.g stationaryVec4 x) =
      invQuadForm4 (S.g x) (fun μ => pderiv4 μ (killingNorm4 stationaryVec4 S.g) x) ∧
    0 < invQuadForm4 (S.g x) (twistOneForm4 S.g stationaryVec4 x) := by
  let df : Vec4 := fun μ => pderiv4 μ (killingNorm4 stationaryVec4 S.g) x
  let om : Vec4 := twistOneForm4 S.g stationaryVec4 x
  change invBilinForm4 (S.g x) df om = 0 ∧
    invQuadForm4 (S.g x) om = invQuadForm4 (S.g x) df ∧
    0 < invQuadForm4 (S.g x) om
  have hxΩ : x ∈ stationaryCylinder4 S.Ω₃ := S.Q_sub_Ω₃ hx.1
  let M : Matrix (Fin 4) (Fin 4) ℝ := S.g x
  have hlor : IsLorentzianMatrix4 M := S.vacuum.lorentzian x hxΩ
  have hT_ne : stationaryVec4 x ≠ 0 := by
    intro h0
    have := congr_fun h0 0
    norm_num [stationaryVec4, basisVec4] at this
  obtain ⟨B, hB_col0, hB_gram, hB_det, hM_inv⟩ :=
    exists_null_tetrad_of_null_vec4 hlor hT_ne hx.2
  have hBdet_ne : B.det ≠ 0 := by
    intro h0
    rw [h0] at hB_det
    norm_num at hB_det
  have huB : IsUnit B.det := isUnit_iff_ne_zero.mpr hBdet_ne
  let C : Matrix (Fin 4) (Fin 4) ℝ := B⁻¹
  have hCB : C * B = 1 := Matrix.nonsing_inv_mul B huB
  have hBC : B * C = 1 := Matrix.mul_nonsing_inv B huB
  have hBC_entry : ∀ a b : Fin 4, (∑ p : Fin 4, B a p * C p b) = if a = b then 1 else 0 := by
    intro a b
    have := congr_fun (congr_fun hBC a) b
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  have hCB_det : C.det * B.det = 1 := by
    rw [← Matrix.det_mul, hCB, Matrix.det_one]
  let btVec : Vec4 → Vec4 := fun v p => ∑ μ : Fin 4, B μ p * v μ
  have hinv_bilin : ∀ α β : Vec4,
      invBilinForm4 M α β =
        ∑ p : Fin 4, ∑ q : Fin 4, btVec α p * nullTetradGram4 p q * btVec β q := by
    intro α β
    unfold invBilinForm4 bilinForm4
    rw [hM_inv]
    dsimp only [btVec]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]
    ring
  let ξ : Vec4 := covectorLower4 S.g stationaryVec4 x
  let F : Fin 4 → Fin 4 → ℝ := covDerivCovec4 S.g stationaryVec4 x
  have hF_skew : ∀ c d : Fin 4, F d c = -F c d :=
    fun c d => covDerivCovec4_killing_skew S.vacuum.toIsSmoothLorentzianMetric4
      S.stationary_killing hxΩ c d
  have hdf_eq : ∀ μ : Fin 4, df μ = 2 * ∑ d : Fin 4, F μ d * B d 0 := by
    intro μ
    have hlow_eq : ∀ β : Fin 4, (fun y => covectorLower4 S.g stationaryVec4 y β) =
        fun y => S.g y β 0 := by
      intro β; ext y; unfold covectorLower4
      simp [stationaryVec4, basisVec4_apply]
    have hcurl := covDerivCovec4_killing_eq_half_curl S.vacuum.toIsSmoothLorentzianMetric4
      S.stationary_killing hxΩ μ 0
    change F μ 0 = _ at hcurl
    rw [hlow_eq 0, hlow_eq μ, S.pderiv4_zero_metric hxΩ μ 0, sub_zero] at hcurl
    have hg00 : (fun y => S.g y 0 0) = killingNorm4 stationaryVec4 S.g := by
      ext y; exact (S.killingNorm_stationary_eq_g00 y).symm
    rw [hg00] at hcurl
    have hsum_d : (∑ d : Fin 4, F μ d * B d 0) = F μ 0 := by
      simp_rw [hB_col0]
      simp [stationaryVec4, basisVec4_apply]
    rw [hsum_d]
    dsimp only [df]
    linarith
  have hbt_ξ : ∀ p : Fin 4, btVec ξ p = nullTetradGram4 p 0 := by
    intro p
    rw [← hB_gram]
    dsimp only [btVec, ξ, M]
    unfold covectorLower4
    simp_rw [← hB_col0]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]
    ring
  have hξ_from_bt : ∀ μ : Fin 4, ξ μ = ∑ q : Fin 4, C q μ * nullTetradGram4 q 0 := by
    intro μ
    simp_rw [← hbt_ξ]
    dsimp only [btVec]
    have h1 :
        (∑ q : Fin 4, C q μ * ∑ ν : Fin 4, B ν q * ξ ν) =
        ∑ ν : Fin 4, (∑ q : Fin 4, B ν q * C q μ) * ξ ν := by
      simp only [Fin.sum_univ_four]; ring
    rw [h1]
    simp_rw [hBC_entry]
    simp
  let Fhat : Fin 4 → Fin 4 → ℝ := fun r s =>
    ∑ c : Fin 4, ∑ d : Fin 4, B c r * B d s * F c d
  have hFhat_skew : ∀ r s : Fin 4, Fhat s r = -Fhat r s := by
    intro r s
    dsimp only [Fhat]
    rw [sum2_swap_args (fun c d => B c s * B d r * F c d)]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [hF_skew c d]; ring
  have hFhat_diag : ∀ r : Fin 4, Fhat r r = 0 := fun r => by
    have := hFhat_skew r r; linarith
  have hbt_df : ∀ p : Fin 4, btVec df p = 2 * Fhat p 0 := by
    intro p
    dsimp only [btVec, Fhat]
    simp_rw [hdf_eq]
    simp only [Fin.sum_univ_four]; ring
  have hF_from_hat : ∀ c d : Fin 4,
      F c d = ∑ r : Fin 4, ∑ s : Fin 4, C r c * C s d * Fhat r s := by
    intro c d
    dsimp only [Fhat]
    have h1 :
        (∑ r : Fin 4, ∑ s : Fin 4, C r c * C s d *
          (∑ a : Fin 4, ∑ b : Fin 4, B a r * B b s * F a b)) =
        ∑ a : Fin 4, ∑ b : Fin 4,
          (∑ r : Fin 4, B a r * C r c) * (∑ s : Fin 4, B b s * C s d) * F a b := by
      have hr : ∀ a b : Fin 4,
          (∑ r : Fin 4, B a r * C r c) * (∑ s : Fin 4, B b s * C s d) * F a b =
          ∑ r : Fin 4, ∑ s : Fin 4, C r c * C s d * (B a r * B b s * F a b) := by
        intro a b
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun s _ => by ring
      symm
      simp_rw [hr]
      have hcomm1 : ∀ a : Fin 4,
          (∑ b : Fin 4, ∑ r : Fin 4, ∑ s : Fin 4, C r c * C s d * (B a r * B b s * F a b)) =
          ∑ r : Fin 4, ∑ s : Fin 4, ∑ b : Fin 4, C r c * C s d * (B a r * B b s * F a b) := by
        intro a
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun r _ => Finset.sum_comm
      simp_rw [hcomm1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp_rw [Finset.mul_sum]
    rw [h1]
    simp_rw [hBC_entry]
    simp
  have hBM_eq : ∀ p α : Fin 4,
      (∑ σ : Fin 4, B σ p * M σ α) = ∑ w : Fin 4, nullTetradGram4 p w * C w α := by
    intro p α
    have hmat : B.transpose * M = nullTetradGram4 * C := by
      calc
        B.transpose * M = (B.transpose * M) * (B * C) := by rw [hBC, Matrix.mul_one]
        _ = (B.transpose * M * B) * C := by simp [Matrix.mul_assoc]
        _ = nullTetradGram4 * C := by rw [hB_gram]
    have hentry := congr_fun (congr_fun hmat p) α
    simpa [Matrix.mul_apply, Matrix.transpose_apply] using hentry
  let ε_det : ℝ := -(Real.sqrt (-M.det))⁻¹ * C.det
  have hpos_det : 0 < -M.det := neg_pos.mpr hlor.det_neg
  have hsdet_ne : Real.sqrt (-M.det) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos_det)
  have hsdet_sq : Real.sqrt (-M.det) ^ 2 = -M.det := Real.sq_sqrt (le_of_lt hpos_det)
  have hε_sq : ε_det ^ 2 = 1 := by
    dsimp only [ε_det]
    field_simp [hsdet_ne]
    rw [hsdet_sq]
    have h1 : B.det ^ 2 * C.det ^ 2 = 1 := by
      calc B.det ^ 2 * C.det ^ 2 = (C.det * B.det) ^ 2 := by ring
        _ = 1 := by rw [hCB_det]; norm_num
    nlinarith [hB_det, h1]
  have hbt_ω : ∀ p : Fin 4,
      btVec om p =
        ε_det * ∑ w : Fin 4, nullTetradGram4 p w *
          ∑ q : Fin 4, nullTetradGram4 q 0 *
            (∑ r : Fin 4, ∑ s : Fin 4, leviCivita4 w q r s * Fhat r s) := by
    intro p
    dsimp only [btVec, om, ε_det]
    unfold twistOneForm4 twistDualVec4
    change (∑ σ : Fin 4, B σ p *
      (-(Real.sqrt (-M.det))⁻¹ * ∑ α : Fin 4, M σ α *
        ∑ μ : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
          leviCivita4 α μ c d * ξ μ * F c d)) = _
    have hpull1 :
        (∑ σ : Fin 4, B σ p *
          (-(Real.sqrt (-M.det))⁻¹ * ∑ α : Fin 4, M σ α *
            ∑ μ : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
              leviCivita4 α μ c d * ξ μ * F c d)) =
        -(Real.sqrt (-M.det))⁻¹ *
          ∑ α : Fin 4, (∑ σ : Fin 4, B σ p * M σ α) *
            (∑ μ : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
              leviCivita4 α μ c d * ξ μ * F c d) := by
      have hσ : ∀ σ : Fin 4,
          B σ p * (-(Real.sqrt (-M.det))⁻¹ * ∑ α : Fin 4, M σ α *
            ∑ μ : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
              leviCivita4 α μ c d * ξ μ * F c d) =
          ∑ α : Fin 4, -(Real.sqrt (-M.det))⁻¹ * ((B σ p * M σ α) *
            (∑ μ : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
              leviCivita4 α μ c d * ξ μ * F c d)) := by
        intro σ
        rw [← mul_assoc, Finset.mul_sum]
        exact Finset.sum_congr rfl fun α _ => by ring
      simp_rw [hσ]
      rw [Finset.sum_comm, Finset.mul_sum]
      exact Finset.sum_congr rfl fun α _ => by rw [← Finset.mul_sum, Finset.sum_mul]
    rw [hpull1]
    simp_rw [hBM_eq p _, hξ_from_bt, hF_from_hat]
    have h4det :
        (∑ α : Fin 4, (∑ w : Fin 4, nullTetradGram4 p w * C w α) *
          (∑ μ : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
            leviCivita4 α μ c d * (∑ q : Fin 4, C q μ * nullTetradGram4 q 0) *
              (∑ r : Fin 4, ∑ s : Fin 4, C r c * C s d * Fhat r s))) =
        C.det * ∑ w : Fin 4, nullTetradGram4 p w *
          ∑ q : Fin 4, nullTetradGram4 q 0 *
            (∑ r : Fin 4, ∑ s : Fin 4, leviCivita4 w q r s * Fhat r s) := by
      have hw_out :
          (∑ α : Fin 4, (∑ w : Fin 4, nullTetradGram4 p w * C w α) *
            (∑ μ : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
              leviCivita4 α μ c d * (∑ q : Fin 4, C q μ * nullTetradGram4 q 0) *
                (∑ r : Fin 4, ∑ s : Fin 4, C r c * C s d * Fhat r s))) =
          ∑ w : Fin 4, nullTetradGram4 p w *
            (∑ α : Fin 4, C w α *
              (∑ μ : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
                leviCivita4 α μ c d * (∑ q : Fin 4, C q μ * nullTetradGram4 q 0) *
                  (∑ r : Fin 4, ∑ s : Fin 4, C r c * C s d * Fhat r s))) := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun α _ => by ring
      rw [hw_out, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [← mul_assoc, mul_comm C.det (nullTetradGram4 p w), mul_assoc]
      congr 1
      have hq_out : ∀ α : Fin 4,
          C w α * (∑ μ : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
            leviCivita4 α μ c d * (∑ q : Fin 4, C q μ * nullTetradGram4 q 0) *
              (∑ r : Fin 4, ∑ s : Fin 4, C r c * C s d * Fhat r s)) =
          ∑ q : Fin 4, nullTetradGram4 q 0 *
            (∑ μ : Fin 4, C w α * C q μ *
              (∑ c : Fin 4, ∑ d : Fin 4,
                leviCivita4 α μ c d * (∑ r : Fin 4, ∑ s : Fin 4, C r c * C s d * Fhat r s))) := by
        intro α
        have hμ_q : ∀ μ : Fin 4,
            (∑ c : Fin 4, ∑ d : Fin 4,
              leviCivita4 α μ c d * (∑ q : Fin 4, C q μ * nullTetradGram4 q 0) *
                (∑ r : Fin 4, ∑ s : Fin 4, C r c * C s d * Fhat r s)) =
            ∑ q : Fin 4, nullTetradGram4 q 0 * (C q μ *
              ∑ c : Fin 4, ∑ d : Fin 4,
                leviCivita4 α μ c d * (∑ r : Fin 4, ∑ s : Fin 4, C r c * C s d * Fhat r s)) := by
          intro μ
          have hcd_q : ∀ c d : Fin 4,
              leviCivita4 α μ c d * (∑ q : Fin 4, C q μ * nullTetradGram4 q 0) *
                (∑ r : Fin 4, ∑ s : Fin 4, C r c * C s d * Fhat r s) =
              ∑ q : Fin 4, nullTetradGram4 q 0 * (C q μ *
                (leviCivita4 α μ c d * (∑ r : Fin 4, ∑ s : Fin 4, C r c * C s d * Fhat r s))) := by
            intro c d
            have h1 :
                leviCivita4 α μ c d * (∑ q : Fin 4, C q μ * nullTetradGram4 q 0) *
                  (∑ r : Fin 4, ∑ s : Fin 4, C r c * C s d * Fhat r s) =
                (∑ q : Fin 4, C q μ * nullTetradGram4 q 0) *
                  (leviCivita4 α μ c d * (∑ r : Fin 4, ∑ s : Fin 4, C r c * C s d * Fhat r s)) := by
              ring
            rw [h1, Finset.sum_mul]
            exact Finset.sum_congr rfl fun q _ => by ring
          simp_rw [hcd_q]
          have hc_q : ∀ c : Fin 4,
              (∑ d : Fin 4, ∑ q : Fin 4,
                nullTetradGram4 q 0 * (C q μ *
                  (leviCivita4 α μ c d * (∑ r : Fin 4, ∑ s : Fin 4, C r c * C s d * Fhat r s)))) =
              ∑ q : Fin 4, ∑ d : Fin 4,
                nullTetradGram4 q 0 * (C q μ *
                  (leviCivita4 α μ c d * (∑ r : Fin 4, ∑ s : Fin 4, C r c * C s d * Fhat r s))) :=
            fun _ => Finset.sum_comm
          simp_rw [hc_q]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ => ?_
          simp_rw [← Finset.mul_sum]
        simp_rw [hμ_q]
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        simp_rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun μ _ => by ring_nf
      simp_rw [hq_out]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [← mul_assoc, mul_comm C.det (nullTetradGram4 q 0), mul_assoc]
      simp_rw [← Finset.mul_sum]
      congr 1
      have hrs_out : ∀ α μ : Fin 4,
          C w α * C q μ *
            (∑ c : Fin 4, ∑ d : Fin 4,
              leviCivita4 α μ c d * (∑ r : Fin 4, ∑ s : Fin 4, C r c * C s d * Fhat r s)) =
          ∑ r : Fin 4, ∑ s : Fin 4,
            (C w α * C q μ * (∑ c : Fin 4, ∑ d : Fin 4, C r c * C s d * leviCivita4 α μ c d)) *
              Fhat r s := by
        intro α μ
        have hcd_rs : ∀ c d : Fin 4,
            leviCivita4 α μ c d * (∑ r : Fin 4, ∑ s : Fin 4, C r c * C s d * Fhat r s) =
            ∑ r : Fin 4, ∑ s : Fin 4, (C r c * C s d * leviCivita4 α μ c d) * Fhat r s := by
          intro c d; simp_rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
        simp_rw [hcd_rs]
        have hc_r : ∀ c : Fin 4,
            (∑ d : Fin 4, ∑ r : Fin 4, ∑ s : Fin 4,
              (C r c * C s d * leviCivita4 α μ c d) * Fhat r s) =
            ∑ r : Fin 4, ∑ s : Fin 4,
              (∑ d : Fin 4, C r c * C s d * leviCivita4 α μ c d) * Fhat r s := by
          intro c
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun s _ => by simp_rw [Finset.sum_mul]
        simp_rw [hc_r]
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun c _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun d _ => by ring
      simp_rw [hrs_out]
      have hα_rs : ∀ α : Fin 4,
          (∑ μ : Fin 4, ∑ r : Fin 4, ∑ s : Fin 4,
            (C w α * C q μ * (∑ c : Fin 4, ∑ d : Fin 4, C r c * C s d * leviCivita4 α μ c d)) *
              Fhat r s) =
          ∑ r : Fin 4, ∑ s : Fin 4,
            (∑ μ : Fin 4, C w α * C q μ *
              (∑ c : Fin 4, ∑ d : Fin 4, C r c * C s d * leviCivita4 α μ c d)) * Fhat r s := by
        intro α
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun s _ => by simp_rw [Finset.sum_mul]
      simp_rw [hα_rs]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← Finset.sum_mul]
      have hdet4 :
          (∑ α : Fin 4, ∑ μ : Fin 4,
            C w α * C q μ * (∑ c : Fin 4, ∑ d : Fin 4, C r c * C s d * leviCivita4 α μ c d)) =
          leviCivita4 w q r s * C.det := by
        rw [← sum_leviCivita4_mul_four_eq_det C w q r s]
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun μ _ => ?_
        simp_rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
      rw [hdet4]; ring
    rw [h4det]; ring
  have hω0 : btVec om 0 = 0 := by
    rw [hbt_ω 0]
    simp only [Fin.sum_univ_four]
    norm_num [nullTetradGram4, leviCivita4]
  have hω2 : btVec om 2 = -2 * ε_det * Fhat 3 0 := by
    rw [hbt_ω 2]
    simp only [Fin.sum_univ_four]
    rw [hFhat_skew 3 0]
    norm_num [nullTetradGram4, leviCivita4]
    ring
  have hω3 : btVec om 3 = 2 * ε_det * Fhat 2 0 := by
    rw [hbt_ω 3]
    simp only [Fin.sum_univ_four]
    rw [hFhat_skew 2 0]
    norm_num [nullTetradGram4, leviCivita4]
    ring
  have hdf0 : btVec df 0 = 0 := by rw [hbt_df 0, hFhat_diag 0, mul_zero]
  have hdf2 : btVec df 2 = 2 * Fhat 2 0 := hbt_df 2
  have hdf3 : btVec df 3 = 2 * Fhat 3 0 := hbt_df 3
  have hgram_bilin : ∀ u v : Vec4,
      (∑ p : Fin 4, ∑ q : Fin 4, u p * nullTetradGram4 p q * v q) =
      -(u 0 * v 1) - (u 1 * v 0) + u 2 * v 2 + u 3 * v 3 := by
    intro u v
    simp only [Fin.sum_univ_four]
    norm_num [nullTetradGram4]
    ring
  have horth : invBilinForm4 M df om = 0 := by
    rw [hinv_bilin df om, hgram_bilin, hdf0, hdf2, hdf3, hω0, hω2, hω3]
    ring
  have hquad_eq : invQuadForm4 M om = invQuadForm4 M df := by
    unfold invQuadForm4 quadForm4
    have h1 : invBilinForm4 M om om =
        ∑ p : Fin 4, ∑ q : Fin 4, btVec om p * nullTetradGram4 p q * btVec om q :=
      hinv_bilin om om
    have h2 : invBilinForm4 M df df =
        ∑ p : Fin 4, ∑ q : Fin 4, btVec df p * nullTetradGram4 p q * btVec df q :=
      hinv_bilin df df
    unfold invBilinForm4 at h1 h2
    rw [h1, h2, hgram_bilin, hgram_bilin, hdf0, hdf2, hdf3, hω0, hω2, hω3]
    calc
      -(0 * btVec om 1) - btVec om 1 * 0 +
          (-2 * ε_det * Fhat 3 0) * (-2 * ε_det * Fhat 3 0) +
          (2 * ε_det * Fhat 2 0) * (2 * ε_det * Fhat 2 0)
        = ε_det ^ 2 * (4 * Fhat 2 0 ^ 2 + 4 * Fhat 3 0 ^ 2) := by ring
      _ = 1 * (4 * Fhat 2 0 ^ 2 + 4 * Fhat 3 0 ^ 2) := by rw [hε_sq]
      _ = -(0 * btVec df 1) - btVec df 1 * 0 +
          2 * Fhat 2 0 * (2 * Fhat 2 0) + 2 * Fhat 3 0 * (2 * Fhat 3 0) := by ring
  have hpos_df : 0 < invQuadForm4 M df := S.ergosurface_grad_norm_pos hx
  exact ⟨horth, hquad_eq, hquad_eq.symm ▸ hpos_df⟩

/-- Spatial 3-covector components `(ω^T_1(0, q), ω^T_2(0, q), ω^T_3(0, q))` of the stationary
Ernst twist 1-form on `S.Ω₃`. -/
def stationaryTwist3 (q : Vec3) (i : Fin 3) : ℝ :=
  twistOneForm4 S.g stationaryVec4 (spacetimePoint4 0 q) i.succ

lemma contDiffOn_spacetimePoint4_zero :
    ContDiffOn ℝ (⊤ : ℕ∞) (spacetimePoint4 0) S.Ω₃ := by
  have hcd : ContDiff ℝ (⊤ : ℕ∞) (spacetimePoint4 0) :=
    contDiff_spacetimePoint4.comp (contDiff_const.prodMk contDiff_id)
  exact hcd.contDiffOn

lemma contDiffOn_stationaryTwist3 (i : Fin 3) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun q => S.stationaryTwist3 q i) S.Ω₃ := by
  have h4 := contDiffOn_twistOneForm4 S.vacuum.toIsSmoothLorentzianMetric4
    S.stationary_killing i.succ
  exact h4.comp S.contDiffOn_spacetimePoint4_zero fun q hq => by
    show spatialProj4 (spacetimePoint4 0 q) ∈ S.Ω₃
    simpa using hq

lemma pderiv3_stationaryTwist3_comm {q : Vec3} (hq : q ∈ S.Ω₃) (i j : Fin 3) :
    pderiv3 i (fun q' => S.stationaryTwist3 q' j) q =
      pderiv3 j (fun q' => S.stationaryTwist3 q' i) q := by
  have hx : spacetimePoint4 0 q ∈ stationaryCylinder4 S.Ω₃ := by
    show spatialProj4 (spacetimePoint4 0 q) ∈ S.Ω₃
    simpa using hq
  have hdiff : ∀ k : Fin 3,
      DifferentiableAt ℝ (fun x => twistOneForm4 S.g stationaryVec4 x k.succ)
        (spacetimePoint4 0 q) := fun k =>
    ((((contDiffOn_twistOneForm4 S.vacuum.toIsSmoothLorentzianMetric4
      S.stationary_killing k.succ).contDiffAt
      (S.vacuum.open_domain.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero)
  unfold stationaryTwist3
  rw [pderiv3_comp_spacetimePoint4_zero (hdiff j) i,
      pderiv3_comp_spacetimePoint4_zero (hdiff i) j]
  exact pderiv4_twistOneForm4_comm_of_vacuum S.vacuum S.stationary_killing hx i.succ j.succ

/-- Linear independence of the 3D gradient `∇₃[g(T, T)(0, ·)](q₀)` and `ω^T₃(q₀)` at every
spatial ergosurface point `q₀ ∈ S.Q` (`g(T, T)(0, q₀) = 0`). -/
lemma ergosurface3_grad_and_twist_linIndep
    {q₀ : Vec3} (hqQ : q₀ ∈ S.Q)
    (hnull : killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q₀) = 0)
    {c₁ c₂ : ℝ}
    (hcomb : ∀ i : Fin 3,
      c₁ * pderiv3 i (fun q => killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q)) q₀ +
      c₂ * S.stationaryTwist3 q₀ i = 0) :
    c₁ = 0 ∧ c₂ = 0 := by
  let x : Vec4 := spacetimePoint4 0 q₀
  have hx_ergo : x ∈ S.ergosurface := by
    refine ⟨?_, hnull⟩
    show spatialProj4 (spacetimePoint4 0 q₀) ∈ S.Q
    simpa using hqQ
  have hxΩ : x ∈ stationaryCylinder4 S.Ω₃ := S.Q_sub_Ω₃ hx_ergo.1
  have hlor : IsLorentzianMatrix4 (S.g x) := S.vacuum.lorentzian x hxΩ
  obtain ⟨horth, _, hpos_ω⟩ := S.ergosurface_twist_orth_and_norm_eq hx_ergo
  have hpos_df : 0 < invQuadForm4 (S.g x)
      (fun μ => pderiv4 μ (killingNorm4 stationaryVec4 S.g) x) :=
    S.ergosurface_grad_norm_pos hx_ergo
  have hf_diff : DifferentiableAt ℝ (killingNorm4 stationaryVec4 S.g) x := by
    have hcd : ContDiffOn ℝ (⊤ : ℕ∞) (killingNorm4 stationaryVec4 S.g)
        (stationaryCylinder4 S.Ω₃) := by
      have hg00 : killingNorm4 stationaryVec4 S.g = fun y => S.g y 0 0 := by
        ext y; exact S.killingNorm_stationary_eq_g00 y
      rw [hg00]; exact S.vacuum.smooth 0 0
    exact (((hcd.contDiffAt (S.vacuum.open_domain.mem_nhds hxΩ)).of_le
      (by simp)).differentiableAt one_ne_zero)
  let df : Vec4 := fun μ => pderiv4 μ (killingNorm4 stationaryVec4 S.g) x
  let om : Vec4 := twistOneForm4 S.g stationaryVec4 x
  have hcomb4 : ∀ μ : Fin 4, c₁ * df μ + c₂ * om μ = 0 := by
    intro μ
    refine Fin.cases ?_ ?_ μ
    · have hdf0 : df 0 = 0 := S.pderiv4_zero_killingNorm_stationary hxΩ
      have hω0 : om 0 = 0 := twistOneForm4_stationary_zero_comp hlor.symm
      rw [hdf0, hω0]; ring
    · intro i
      have hi := hcomb i
      rw [pderiv3_comp_spacetimePoint4_zero hf_diff i] at hi
      exact hi
  have hpair_df :
      (∑ μ : Fin 4, ∑ ν : Fin 4, (c₁ * df μ + c₂ * om μ) * (S.g x)⁻¹ μ ν * df ν) = 0 := by
    simp [hcomb4]
  have hpair_df_exp :
      (∑ μ : Fin 4, ∑ ν : Fin 4, (c₁ * df μ + c₂ * om μ) * (S.g x)⁻¹ μ ν * df ν) =
      c₁ * invQuadForm4 (S.g x) df + c₂ * invBilinForm4 (S.g x) om df := by
    unfold invQuadForm4 invBilinForm4 quadForm4 bilinForm4
    simp only [Fin.sum_univ_four]; ring
  have hinv_symm : ∀ μ ν : Fin 4, (S.g x)⁻¹ μ ν = (S.g x)⁻¹ ν μ := fun μ ν => by
    have := congr_fun (congr_fun (isSymm_inv_of_isSymm4 hlor.symm) ν) μ
    simpa [Matrix.transpose_apply] using this
  have horth_symm : invBilinForm4 (S.g x) om df = 0 := by
    rw [← horth]
    unfold invBilinForm4 bilinForm4
    simp only [Fin.sum_univ_four]
    simp_rw [hinv_symm 1 0, hinv_symm 2 0, hinv_symm 3 0,
             hinv_symm 2 1, hinv_symm 3 1, hinv_symm 3 2]
    ring
  rw [hpair_df_exp, horth_symm, mul_zero, add_zero] at hpair_df
  have hc₁ : c₁ = 0 := (mul_eq_zero.mp hpair_df).resolve_right (ne_of_gt hpos_df)
  have hpair_ω :
      (∑ μ : Fin 4, ∑ ν : Fin 4, (c₁ * df μ + c₂ * om μ) * (S.g x)⁻¹ μ ν * om ν) = 0 := by
    simp [hcomb4]
  have hpair_ω_exp :
      (∑ μ : Fin 4, ∑ ν : Fin 4, (c₁ * df μ + c₂ * om μ) * (S.g x)⁻¹ μ ν * om ν) =
      c₁ * invBilinForm4 (S.g x) df om + c₂ * invQuadForm4 (S.g x) om := by
    unfold invQuadForm4 invBilinForm4 quadForm4 bilinForm4
    simp only [Fin.sum_univ_four]; ring
  rw [hpair_ω_exp, horth, mul_zero, zero_add] at hpair_ω
  have hc₂ : c₂ = 0 := (mul_eq_zero.mp hpair_ω).resolve_right (ne_of_gt hpos_ω)
  exact ⟨hc₁, hc₂⟩

end RotatingDegenerateVacuumExterior4

/-! #### 4.1 Closed 1-form pullback and stereographic-radial Poincaré integration on `exteriorBall3` -/

/-- Continuous-linear-map 1-form `v ↦ ∑_i v_i η_i(q)` associated with a 3-covector field `η`. -/
def vecOneFormCLM3 (η : Vec3 → Vec3) (q : Vec3) : Vec3 →L[ℝ] ℝ :=
  ∑ i : Fin 3, (η q i) • coordCLM3 i

@[simp] lemma vecOneFormCLM3_apply (η : Vec3 → Vec3) (q v : Vec3) :
    vecOneFormCLM3 η q v = ∑ i : Fin 3, v i * η q i := by
  unfold vecOneFormCLM3
  simp [mul_comm]

@[simp] lemma vecOneFormCLM3_basisVec3 (η : Vec3 → Vec3) (q : Vec3) (i : Fin 3) :
    vecOneFormCLM3 η q (basisVec3 i) = η q i := by
  rw [vecOneFormCLM3_apply]
  simp [basisVec3_apply]

lemma contDiffOn_vecOneFormCLM3 {η : Vec3 → Vec3} {W : Set Vec3}
    (hη : ∀ i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun q => η q i) W) :
    ContDiffOn ℝ (⊤ : ℕ∞) (vecOneFormCLM3 η) W :=
  ContDiffOn.sum fun i _ => (hη i).smul contDiffOn_const

lemma fderiv_vecOneFormCLM3_symm {η : Vec3 → Vec3} {W : Set Vec3}
    (hW : IsOpen W)
    (hη : ∀ i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun q => η q i) W)
    (hclosed : ∀ q ∈ W, ∀ i j : Fin 3,
      pderiv3 i (fun q' => η q' j) q = pderiv3 j (fun q' => η q' i) q)
    {q : Vec3} (hq : q ∈ W) (u v : Vec3) :
    fderiv ℝ (vecOneFormCLM3 η) q u v = fderiv ℝ (vecOneFormCLM3 η) q v u := by
  have hd_i : ∀ i : Fin 3,
      HasFDerivAt (fun q' => (η q' i) • coordCLM3 i)
        ((fderiv ℝ (fun q' => η q' i) q).smulRight (coordCLM3 i)) q := by
    intro i
    have hdiff : DifferentiableAt ℝ (fun q' => η q' i) q :=
      (((hη i).contDiffAt (hW.mem_nhds hq)).of_le (by simp)).differentiableAt one_ne_zero
    exact hdiff.hasFDerivAt.smul_const (coordCLM3 i)
  have hd_all :
      HasFDerivAt (vecOneFormCLM3 η)
        (∑ i : Fin 3, (fderiv ℝ (fun q' => η q' i) q).smulRight (coordCLM3 i)) q := by
    unfold vecOneFormCLM3
    exact HasFDerivAt.fun_sum fun i _ => hd_i i
  rw [hd_all.fderiv]
  simp only [_root_.sum_apply, ContinuousLinearMap.smulRight_apply,
    _root_.smul_apply, coordCLM3_apply, smul_eq_mul]
  have hexp : ∀ a b : Vec3,
      (∑ i : Fin 3, fderiv ℝ (fun q' => η q' i) q a * b i) =
      ∑ i : Fin 3, ∑ j : Fin 3, a j * b i * pderiv3 j (fun q' => η q' i) q := by
    intro a b
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [fderiv_apply_eq_sum_pderiv3 (fun q' => η q' i) q a, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hexp u v, hexp v u, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [hclosed q hq j i]; ring

/-- Pullback `(φ^* β)_p = β_{φ(p)} ∘ Dφ_p` of a continuous-linear-map 1-form `β` on `ℝ³`. -/
def pullbackOneForm3 (φ : Vec3 → Vec3) (β : Vec3 → Vec3 →L[ℝ] ℝ) (p : Vec3) : Vec3 →L[ℝ] ℝ :=
  (β (φ p)).comp (fderiv ℝ φ p)

lemma contDiffOn_pullbackOneForm3
    {φ : Vec3 → Vec3} {β : Vec3 → Vec3 →L[ℝ] ℝ} {V W : Set Vec3}
    (hV : IsOpen V) (hW : IsOpen W) (hmaps : MapsTo φ V W)
    (hφ : ContDiffOn ℝ (⊤ : ℕ∞) φ V) (hβ : ContDiffOn ℝ (⊤ : ℕ∞) β W) :
    ContDiffOn ℝ (⊤ : ℕ∞) (pullbackOneForm3 φ β) V := by
  intro p hp
  have hφ_at : ContDiffAt ℝ (⊤ : ℕ∞) φ p := hφ.contDiffAt (hV.mem_nhds hp)
  have hβ_at : ContDiffAt ℝ (⊤ : ℕ∞) β (φ p) := hβ.contDiffAt (hW.mem_nhds (hmaps hp))
  have hdφ_at : ContDiffAt ℝ (⊤ : ℕ∞) (fderiv ℝ φ) p := hφ_at.fderiv_right (by simp)
  exact ((hβ_at.comp p hφ_at).clm_comp hdφ_at).contDiffWithinAt

lemma fderiv_pullbackOneForm3_symm
    {φ : Vec3 → Vec3} {β : Vec3 → Vec3 →L[ℝ] ℝ} {V W : Set Vec3}
    (hV : IsOpen V) (hW : IsOpen W) (hmaps : MapsTo φ V W)
    (hφ : ContDiffOn ℝ (⊤ : ℕ∞) φ V) (hβ : ContDiffOn ℝ (⊤ : ℕ∞) β W)
    (hsymm : ∀ w ∈ W, ∀ x y : Vec3, fderiv ℝ β w x y = fderiv ℝ β w y x)
    {p : Vec3} (hp : p ∈ V) (u v : Vec3) :
    fderiv ℝ (pullbackOneForm3 φ β) p u v = fderiv ℝ (pullbackOneForm3 φ β) p v u := by
  have hφ_at : ContDiffAt ℝ (⊤ : ℕ∞) φ p := hφ.contDiffAt (hV.mem_nhds hp)
  have hβ_at : ContDiffAt ℝ (⊤ : ℕ∞) β (φ p) := hβ.contDiffAt (hW.mem_nhds (hmaps hp))
  have hφ_diff : DifferentiableAt ℝ φ p := (hφ_at.of_le (by simp)).differentiableAt one_ne_zero
  have hβ_diff : DifferentiableAt ℝ β (φ p) :=
    (hβ_at.of_le (by simp)).differentiableAt one_ne_zero
  have hd1 : HasFDerivAt (fun z => β (φ z)) ((fderiv ℝ β (φ p)).comp (fderiv ℝ φ p)) p :=
    hβ_diff.hasFDerivAt.comp p hφ_diff.hasFDerivAt
  have hd2 : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) p) p :=
    ((hφ_at.fderiv_right (by simp)).differentiableAt one_ne_zero).hasFDerivAt
  have hd : HasFDerivAt (pullbackOneForm3 φ β)
      (((ContinuousLinearMap.compL ℝ Vec3 Vec3 ℝ (β (φ p))).comp (fderiv ℝ (fderiv ℝ φ) p)) +
       (((ContinuousLinearMap.compL ℝ Vec3 Vec3 ℝ).flip (fderiv ℝ φ p)).comp
         ((fderiv ℝ β (φ p)).comp (fderiv ℝ φ p)))) p :=
    hd1.clm_comp hd2
  rw [hd.fderiv]
  simp only [_root_.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply]
  rw [(hφ_at.isSymmSndFDerivAt (by simp)).eq u v,
      hsymm (φ p) (hmaps hp) (fderiv ℝ φ p u) (fderiv ℝ φ p v)]

lemma pushforward_primitive_of_pullbackOneForm3
    {φ φ_inv : Vec3 → Vec3} {β : Vec3 → Vec3 →L[ℝ] ℝ} {F : Vec3 → ℝ} {V W : Set Vec3}
    (hV : IsOpen V) (hW : IsOpen W)
    (hφ : ContDiffOn ℝ (⊤ : ℕ∞) φ V)
    (hinv_cd : ContDiffOn ℝ (⊤ : ℕ∞) φ_inv W)
    (hinv_maps : MapsTo φ_inv W V)
    (hright : ∀ w ∈ W, φ (φ_inv w) = w)
    (hβ : ContDiffOn ℝ (⊤ : ℕ∞) β W)
    (hF : ∀ p ∈ V, HasFDerivAt F (pullbackOneForm3 φ β p) p) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun w => F (φ_inv w)) W ∧
    ∀ w ∈ W, HasFDerivAt (fun w' => F (φ_inv w')) (β w) w := by
  have hd : ∀ w ∈ W, HasFDerivAt (fun w' => F (φ_inv w')) (β w) w := by
    intro w hw
    have hpV : φ_inv w ∈ V := hinv_maps hw
    have hinv_diff : DifferentiableAt ℝ φ_inv w :=
      (((hinv_cd.contDiffAt (hW.mem_nhds hw)).of_le (by simp)).differentiableAt one_ne_zero)
    have hφ_diff : DifferentiableAt ℝ φ (φ_inv w) :=
      (((hφ.contDiffAt (hV.mem_nhds hpV)).of_le (by simp)).differentiableAt one_ne_zero)
    have hcomp_id : HasFDerivAt (fun w' => φ (φ_inv w')) (ContinuousLinearMap.id ℝ Vec3) w := by
      refine (hasFDerivAt_id w).congr_of_eventuallyEq ?_
      filter_upwards [hW.mem_nhds hw] with w' hw'
      exact hright w' hw'
    have hcomp_chain :
        HasFDerivAt (fun w' => φ (φ_inv w'))
          ((fderiv ℝ φ (φ_inv w)).comp (fderiv ℝ φ_inv w)) w :=
      hφ_diff.hasFDerivAt.comp w hinv_diff.hasFDerivAt
    have hid_eq : (fderiv ℝ φ (φ_inv w)).comp (fderiv ℝ φ_inv w) = ContinuousLinearMap.id ℝ Vec3 :=
      hcomp_chain.unique hcomp_id
    have hF_comp :
        HasFDerivAt (fun w' => F (φ_inv w'))
          ((pullbackOneForm3 φ β (φ_inv w)).comp (fderiv ℝ φ_inv w)) w :=
      (hF (φ_inv w) hpV).comp w hinv_diff.hasFDerivAt
    have hclm_eq : (pullbackOneForm3 φ β (φ_inv w)).comp (fderiv ℝ φ_inv w) = β w := by
      unfold pullbackOneForm3
      rw [ContinuousLinearMap.comp_assoc, hid_eq, ContinuousLinearMap.comp_id, hright w hw]
    rwa [hclm_eq] at hF_comp
  exact ⟨contDiffOn_top_of_hasFDerivAt_on_open hW hd hβ, hd⟩

lemma euclidNorm3_gt_of_mem_exteriorBall3 {R : ℝ} (hR : 0 < R)
    {u : Vec3} (hu : u ∈ exteriorBall3 R) :
    R < euclidNorm3 u := by
  change R ^ 2 < euclidNormSq3 u at hu
  unfold euclidNorm3
  rw [← Real.sqrt_sq (le_of_lt hR)]
  exact Real.sqrt_lt_sqrt (sq_nonneg R) hu

lemma euclidNormSq3_expand (u : Vec3) :
    euclidNormSq3 u = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
  unfold euclidNormSq3
  simp only [Fin.sum_univ_three]

/-- Open right half-space `{p ∈ ℝ³ | R < p 0} = (R, ∞) × ℝ²` for stereographic-radial charts. -/
def halfSpace3 (R : ℝ) : Set Vec3 :=
  {p : Vec3 | R < p 0}

lemma isOpen_halfSpace3 (R : ℝ) : IsOpen (halfSpace3 R) :=
  isOpen_lt continuous_const (continuous_apply 0)

lemma convex_halfSpace3 (R : ℝ) : Convex ℝ (halfSpace3 R) := by
  intro x hx y hy a b ha hb hab
  change R < a * x 0 + b * y 0
  change R < x 0 at hx
  change R < y 0 at hy
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp only [zero_add] at hab
    subst hab
    simpa using hy
  · rcases eq_or_lt_of_le hb with rfl | hb_pos
    · simp only [add_zero] at hab
      subst hab
      simpa using hx
    · calc
        R = (a + b) * R := by rw [hab, one_mul]
        _ = a * R + b * R := add_mul a b R
        _ < a * x 0 + b * y 0 :=
            add_lt_add (mul_lt_mul_of_pos_left hx ha_pos) (mul_lt_mul_of_pos_left hy hb_pos)

/-- Slit exterior ball `U_ε(R) = {u ∈ exteriorBall3 R | 0 < |u| + ε u₂}` (`ε = ±1`). -/
def slitExtBall3 (R ε : ℝ) : Set Vec3 :=
  {u ∈ exteriorBall3 R | 0 < euclidNorm3 u + ε * u 2}

lemma isOpen_slitExtBall3 (R ε : ℝ) : IsOpen (slitExtBall3 R ε) := by
  have hc_norm : Continuous euclidNorm3 :=
    Real.continuous_sqrt.comp continuous_euclidNormSq3
  exact (isOpen_exteriorBall3 R).inter
    (isOpen_lt continuous_const (hc_norm.add (continuous_const.mul (continuous_apply 2))))

/-- Stereographic-radial diffeomorphism `S_ε : (R, ∞) × ℝ² → U_ε(R)` (`ε = ±1`). -/
def stereoRadialMap3 (ε : ℝ) (p : Vec3) : Vec3 :=
  let D : ℝ := 1 + p 1 ^ 2 + p 2 ^ 2
  mkVec3 (2 * p 0 * p 1 / D) (2 * p 0 * p 2 / D) (ε * p 0 * (1 - p 1 ^ 2 - p 2 ^ 2) / D)

/-- Inverse stereographic-radial diffeomorphism `S_ε⁻¹ : U_ε(R) → (R, ∞) × ℝ²` (`ε = ±1`). -/
def stereoRadialInv3 (ε : ℝ) (u : Vec3) : Vec3 :=
  let r : ℝ := euclidNorm3 u
  mkVec3 r (u 0 / (r + ε * u 2)) (u 1 / (r + ε * u 2))

lemma contDiff_stereoRadialMap3 (ε : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (stereoRadialMap3 ε) := by
  have hD : ContDiff ℝ (⊤ : ℕ∞) (fun p : Vec3 => 1 + p 1 ^ 2 + p 2 ^ 2) :=
    (contDiff_const.add ((coordCLM3 1).contDiff.pow 2)).add ((coordCLM3 2).contDiff.pow 2)
  have hD_ne : ∀ p : Vec3, 1 + p 1 ^ 2 + p 2 ^ 2 ≠ 0 := fun p => by positivity
  have hc0 : ContDiff ℝ (⊤ : ℕ∞) (fun p : Vec3 => 2 * p 0 * p 1 / (1 + p 1 ^ 2 + p 2 ^ 2)) :=
    ((contDiff_const.mul (coordCLM3 0).contDiff).mul (coordCLM3 1).contDiff).div hD hD_ne
  have hc1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : Vec3 => 2 * p 0 * p 2 / (1 + p 1 ^ 2 + p 2 ^ 2)) :=
    ((contDiff_const.mul (coordCLM3 0).contDiff).mul (coordCLM3 2).contDiff).div hD hD_ne
  have hc2 : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : Vec3 => ε * p 0 * (1 - p 1 ^ 2 - p 2 ^ 2) / (1 + p 1 ^ 2 + p 2 ^ 2)) :=
    (((contDiff_const.mul (coordCLM3 0).contDiff).mul
      ((contDiff_const.sub ((coordCLM3 1).contDiff.pow 2)).sub
        ((coordCLM3 2).contDiff.pow 2))).div hD hD_ne)
  rw [contDiff_pi]
  intro i
  fin_cases i
  · exact hc0
  · exact hc1
  · exact hc2

lemma mapsTo_stereoRadialMap3 {R ε : ℝ} (hR : 0 < R) (hε : ε ^ 2 = 1) :
    MapsTo (stereoRadialMap3 ε) (halfSpace3 R) (slitExtBall3 R ε) := by
  intro p hp
  change R < p 0 at hp
  have hp0_pos : 0 < p 0 := lt_trans hR hp
  let D : ℝ := 1 + p 1 ^ 2 + p 2 ^ 2
  have hD_pos : 0 < D := by dsimp [D]; positivity
  have hD_ne : D ≠ 0 := ne_of_gt hD_pos
  have hsq : euclidNormSq3 (stereoRadialMap3 ε p) = p 0 ^ 2 := by
    rw [euclidNormSq3_expand]
    change (2 * p 0 * p 1 / D) ^ 2 + (2 * p 0 * p 2 / D) ^ 2 +
      (ε * p 0 * (1 - p 1 ^ 2 - p 2 ^ 2) / D) ^ 2 = p 0 ^ 2
    field_simp [hD_ne]
    rw [hε]; dsimp [D]; ring
  have hnorm : euclidNorm3 (stereoRadialMap3 ε p) = p 0 := by
    unfold euclidNorm3
    rw [hsq, Real.sqrt_sq (le_of_lt hp0_pos)]
  refine ⟨?_, ?_⟩
  · change R ^ 2 < euclidNormSq3 (stereoRadialMap3 ε p)
    rw [hsq]
    exact sq_lt_sq.mpr (by rw [abs_of_pos hR, abs_of_pos hp0_pos]; exact hp)
  · rw [hnorm]
    have hc2 : stereoRadialMap3 ε p 2 = ε * p 0 * (1 - p 1 ^ 2 - p 2 ^ 2) / D := rfl
    rw [hc2]
    have hslit : p 0 + ε * (ε * p 0 * (1 - p 1 ^ 2 - p 2 ^ 2) / D) = 2 * p 0 / D := by
      field_simp [hD_ne]
      rw [hε]; dsimp [D]; ring
    rw [hslit]
    exact div_pos (by linarith) hD_pos

lemma contDiffOn_stereoRadialInv3 {R : ℝ} (hR : 0 < R) (ε : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (stereoRadialInv3 ε) (slitExtBall3 R ε) := by
  have hr_cd : ContDiffOn ℝ (⊤ : ℕ∞) euclidNorm3 (slitExtBall3 R ε) := by
    intro u hu
    have hsq_pos : 0 < euclidNormSq3 u := lt_trans (sq_pos_of_pos hR) hu.1
    exact ((Real.contDiffAt_sqrt (ne_of_gt hsq_pos)).comp u
      (contDiff_euclidNormSq3.contDiffAt)).contDiffWithinAt
  have hden_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun u : Vec3 => euclidNorm3 u + ε * u 2)
      (slitExtBall3 R ε) :=
    hr_cd.add (contDiffOn_const.mul (coordCLM3 2).contDiff.contDiffOn)
  have hden_ne : ∀ u ∈ slitExtBall3 R ε, euclidNorm3 u + ε * u 2 ≠ 0 :=
    fun _ hu => ne_of_gt hu.2
  rw [contDiffOn_pi]
  intro i
  fin_cases i
  · exact hr_cd
  · exact ((coordCLM3 0).contDiff.contDiffOn).div hden_cd hden_ne
  · exact ((coordCLM3 1).contDiff.contDiffOn).div hden_cd hden_ne

lemma mapsTo_stereoRadialInv3 {R : ℝ} (hR : 0 < R) (ε : ℝ) :
    MapsTo (stereoRadialInv3 ε) (slitExtBall3 R ε) (halfSpace3 R) :=
  fun _ hu => euclidNorm3_gt_of_mem_exteriorBall3 hR hu.1

lemma stereoRadialMap3_inv3 {R ε : ℝ} (hR : 0 < R) (hε : ε ^ 2 = 1)
    {u : Vec3} (hu : u ∈ slitExtBall3 R ε) :
    stereoRadialMap3 ε (stereoRadialInv3 ε u) = u := by
  let r : ℝ := euclidNorm3 u
  let s : ℝ := r + ε * u 2
  have hr_pos : 0 < r := lt_trans hR (euclidNorm3_gt_of_mem_exteriorBall3 hR hu.1)
  have hr_ne : r ≠ 0 := ne_of_gt hr_pos
  have hs_pos : 0 < s := hu.2
  have hs_ne : s ≠ 0 := ne_of_gt hs_pos
  have hr2 : u 0 ^ 2 + u 1 ^ 2 = r ^ 2 - u 2 ^ 2 := by
    have h1 : r ^ 2 = euclidNormSq3 u := sq_euclidNorm3 u
    rw [euclidNormSq3_expand] at h1
    linarith
  have hs2_expand : s ^ 2 = r ^ 2 + 2 * ε * r * u 2 + u 2 ^ 2 := by
    dsimp [s]
    calc
      (r + ε * u 2) ^ 2 = r ^ 2 + 2 * ε * r * u 2 + ε ^ 2 * u 2 ^ 2 := by ring
      _ = r ^ 2 + 2 * ε * r * u 2 + u 2 ^ 2 := by rw [hε, one_mul]
  have hD_num : s ^ 2 + u 0 ^ 2 + u 1 ^ 2 = 2 * r * s := by
    have : s ^ 2 + (u 0 ^ 2 + u 1 ^ 2) = 2 * r * (r + ε * u 2) := by
      rw [hs2_expand, hr2]; ring
    dsimp [s]; linarith
  have hN_num : s ^ 2 - u 0 ^ 2 - u 1 ^ 2 = 2 * ε * u 2 * s := by
    have : s ^ 2 - (u 0 ^ 2 + u 1 ^ 2) = 2 * ε * u 2 * r + 2 * ε ^ 2 * u 2 ^ 2 := by
      rw [hs2_expand, hr2, hε]; ring
    dsimp [s]; linarith
  have hD_eq : 1 + (u 0 / s) ^ 2 + (u 1 / s) ^ 2 = 2 * r / s := by
    field_simp [hs_ne]
    linarith [hD_num]
  have hN_eq : 1 - (u 0 / s) ^ 2 - (u 1 / s) ^ 2 = 2 * ε * u 2 / s := by
    field_simp [hs_ne]
    linarith [hN_num]
  ext i
  fin_cases i
  · change 2 * r * (u 0 / s) / (1 + (u 0 / s) ^ 2 + (u 1 / s) ^ 2) = u 0
    rw [hD_eq]; field_simp [hs_ne, hr_ne]
  · change 2 * r * (u 1 / s) / (1 + (u 0 / s) ^ 2 + (u 1 / s) ^ 2) = u 1
    rw [hD_eq]; field_simp [hs_ne, hr_ne]
  · change ε * r * (1 - (u 0 / s) ^ 2 - (u 1 / s) ^ 2) / (1 + (u 0 / s) ^ 2 + (u 1 / s) ^ 2) = u 2
    rw [hD_eq, hN_eq]
    field_simp [hs_ne, hr_ne]
    rw [hε]; ring

/-- Every smooth closed 1-form `β` (`fderiv ℝ β u x y = fderiv ℝ β u y x`) on `exteriorBall3 R`
(`R > 0`) admits a global `C^∞` potential `Φ : Vec3 → ℝ` on `exteriorBall3 R`. -/
theorem exists_smooth_potential_on_exteriorBall3
    {R : ℝ} (hR : 0 < R) {β : Vec3 → Vec3 →L[ℝ] ℝ}
    (hβ_cd : ContDiffOn ℝ (⊤ : ℕ∞) β (exteriorBall3 R))
    (hβ_symm : ∀ u ∈ exteriorBall3 R, ∀ x y : Vec3,
      fderiv ℝ β u x y = fderiv ℝ β u y x) :
    ∃ Φ : Vec3 → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) Φ (exteriorBall3 R) ∧
      ∀ u ∈ exteriorBall3 R, HasFDerivAt Φ (β u) u := by
  classical
  have hchart_prim : ∀ ε : ℝ, ε ^ 2 = 1 →
      ∃ F_ε : Vec3 → ℝ,
        ContDiffOn ℝ (⊤ : ℕ∞) F_ε (slitExtBall3 R ε) ∧
        ∀ u ∈ slitExtBall3 R ε, HasFDerivAt F_ε (β u) u := by
    intro ε hε
    let U_ε := slitExtBall3 R ε
    have hU_open : IsOpen U_ε := isOpen_slitExtBall3 R ε
    have hU_sub : U_ε ⊆ exteriorBall3 R := fun _ hu => hu.1
    have hmaps : MapsTo (stereoRadialMap3 ε) (halfSpace3 R) U_ε :=
      mapsTo_stereoRadialMap3 hR hε
    have hS_cd : ContDiffOn ℝ (⊤ : ℕ∞) (stereoRadialMap3 ε) (halfSpace3 R) :=
      (contDiff_stereoRadialMap3 ε).contDiffOn
    have hβU : ContDiffOn ℝ (⊤ : ℕ∞) β U_ε := hβ_cd.mono hU_sub
    have hpb_cd : ContDiffOn ℝ (⊤ : ℕ∞) (pullbackOneForm3 (stereoRadialMap3 ε) β) (halfSpace3 R) :=
      contDiffOn_pullbackOneForm3 (isOpen_halfSpace3 R) hU_open hmaps hS_cd hβU
    have hpb_diff : DifferentiableOn ℝ (pullbackOneForm3 (stereoRadialMap3 ε) β) (halfSpace3 R) :=
      (hpb_cd.of_le (by simp)).differentiableOn one_ne_zero
    have hpb_symm : ∀ p ∈ halfSpace3 R, ∀ x y : Vec3,
        fderiv ℝ (pullbackOneForm3 (stereoRadialMap3 ε) β) p x y =
          fderiv ℝ (pullbackOneForm3 (stereoRadialMap3 ε) β) p y x :=
      fun p hp x y =>
        fderiv_pullbackOneForm3_symm (isOpen_halfSpace3 R) hU_open hmaps hS_cd hβU
          (fun w hw => hβ_symm w (hU_sub hw)) hp x y
    obtain ⟨G_ε, hG_ε⟩ :=
      (convex_halfSpace3 R).exists_forall_hasFDerivAt_of_fderiv_symmetric
        (isOpen_halfSpace3 R) hpb_diff hpb_symm
    obtain ⟨hF_cd, hF_hd⟩ :=
      pushforward_primitive_of_pullbackOneForm3 (isOpen_halfSpace3 R) hU_open hS_cd
        (contDiffOn_stereoRadialInv3 hR ε) (mapsTo_stereoRadialInv3 hR ε)
        (fun w hw => stereoRadialMap3_inv3 hR hε hw) hβU hG_ε
    exact ⟨fun w => G_ε (stereoRadialInv3 ε w), hF_cd, hF_hd⟩
  obtain ⟨F_pos, -, hF_pos⟩ := hchart_prim 1 (by norm_num)
  obtain ⟨F_neg, -, hF_neg⟩ := hchart_prim (-1) (by norm_num)
  let U_pos := slitExtBall3 R 1
  let U_neg := slitExtBall3 R (-1)
  have hU_pos_open : IsOpen U_pos := isOpen_slitExtBall3 R 1
  have hU_neg_open : IsOpen U_neg := isOpen_slitExtBall3 R (-1)
  have hcover : exteriorBall3 R ⊆ U_pos ∪ U_neg := by
    intro u hu
    have hr_pos : 0 < euclidNorm3 u := lt_trans hR (euclidNorm3_gt_of_mem_exteriorBall3 hR hu)
    by_cases h2 : 0 ≤ u 2
    · exact Or.inl ⟨hu, by linarith⟩
    · push Not at h2
      exact Or.inr ⟨hu, by linarith⟩
  have hinter_eq : U_pos ∩ U_neg = {u ∈ exteriorBall3 R | u 0 ≠ 0 ∨ u 1 ≠ 0} := by
    ext u
    simp only [U_pos, U_neg, slitExtBall3, Set.mem_inter_iff, one_mul, neg_one_mul]
    change (u ∈ exteriorBall3 R ∧ 0 < euclidNorm3 u + u 2) ∧
        (u ∈ exteriorBall3 R ∧ 0 < euclidNorm3 u + -u 2) ↔
      u ∈ exteriorBall3 R ∧ (u 0 ≠ 0 ∨ u 1 ≠ 0)
    constructor
    · rintro ⟨⟨hu, h1⟩, ⟨-, h2⟩⟩
      refine ⟨hu, ?_⟩
      have hprod : 0 < (euclidNorm3 u + u 2) * (euclidNorm3 u + (-u 2)) := mul_pos h1 h2
      have hexp : (euclidNorm3 u + u 2) * (euclidNorm3 u + (-u 2)) = u 0 ^ 2 + u 1 ^ 2 := by
        have hsq := sq_euclidNorm3 u
        rw [euclidNormSq3_expand] at hsq
        nlinarith [hsq]
      rw [hexp] at hprod
      by_contra hboth
      push Not at hboth
      rw [hboth.1, hboth.2] at hprod
      norm_num at hprod
    · rintro ⟨hu, hne⟩
      have hr_pos : 0 < euclidNorm3 u := lt_trans hR (euclidNorm3_gt_of_mem_exteriorBall3 hR hu)
      have hsum_pos : 0 < u 0 ^ 2 + u 1 ^ 2 := by
        rcases hne with h0 | h1
        · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h0) (sq_nonneg _)
        · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h1)
      have hprod : (euclidNorm3 u + u 2) * (euclidNorm3 u - u 2) = u 0 ^ 2 + u 1 ^ 2 := by
        have hsq := sq_euclidNorm3 u
        rw [euclidNormSq3_expand] at hsq
        nlinarith [hsq]
      have h1 : 0 < euclidNorm3 u + u 2 := by
        by_contra hle
        push Not at hle
        have h2 : euclidNorm3 u - u 2 > 0 := by linarith
        nlinarith
      have h2 : 0 < euclidNorm3 u - u 2 := by
        by_contra hle
        push Not at hle
        nlinarith
      exact ⟨⟨hu, h1⟩, ⟨hu, by linarith⟩⟩
  let u₀ : Vec3 := mkVec3 (R + 1) 0 0
  have hu₀_sq : euclidNormSq3 u₀ = (R + 1) ^ 2 := by
    rw [euclidNormSq3_expand]
    dsimp [u₀, mkVec3]
    ring
  have hu₀_inter : u₀ ∈ U_pos ∩ U_neg := by
    rw [hinter_eq]
    refine ⟨?_, Or.inl ?_⟩
    · change R ^ 2 < euclidNormSq3 u₀
      rw [hu₀_sq]; nlinarith [hR]
    · dsimp [u₀, mkVec3]; linarith
  let c_shift : ℝ := F_pos u₀ - F_neg u₀
  let F_neg' : Vec3 → ℝ := fun u => F_neg u + c_shift
  have hF_neg' : ∀ u ∈ U_neg, HasFDerivAt F_neg' (β u) u :=
    fun u hu => (hF_neg u hu).add_const c_shift
  have hinter_open : IsOpen (U_pos ∩ U_neg) := hU_pos_open.inter hU_neg_open
  have hinter_conn : IsPreconnected (U_pos ∩ U_neg) := by
    rw [hinter_eq]
    exact (isPathConnected_exteriorBall3_off_zAxis (le_of_lt hR)).isConnected.isPreconnected
  have hagree : ∀ u ∈ U_pos ∩ U_neg, F_pos u = F_neg' u := by
    intro u hu
    have hdiff0 : ∀ w ∈ U_pos ∩ U_neg,
        HasFDerivAt (fun z => F_pos z - F_neg' z) (0 : Vec3 →L[ℝ] ℝ) w := by
      intro w hw
      simpa only [sub_self] using (hF_pos w hw.1).fun_sub (hF_neg' w hw.2)
    have heq := eq_on_isPreconnected_of_hasFDerivAt_zero hinter_open hinter_conn hdiff0 hu₀_inter hu
    have hbase : F_pos u₀ - F_neg' u₀ = 0 := by dsimp [F_neg', c_shift]; ring
    rw [hbase] at heq
    exact sub_eq_zero.mp heq
  let Φ : Vec3 → ℝ := fun u => if u ∈ U_pos then F_pos u else F_neg' u
  have hΦ_hd : ∀ u ∈ exteriorBall3 R, HasFDerivAt Φ (β u) u := by
    intro u hu
    rcases hcover hu with hu_pos | hu_neg
    · refine (hF_pos u hu_pos).congr_of_eventuallyEq ?_
      filter_upwards [hU_pos_open.mem_nhds hu_pos] with w hw
      simp [Φ, hw]
    · refine (hF_neg' u hu_neg).congr_of_eventuallyEq ?_
      filter_upwards [hU_neg_open.mem_nhds hu_neg] with w hw
      by_cases hw_pos : w ∈ U_pos
      · simp [Φ, hw_pos, hagree w ⟨hw_pos, hw⟩]
      · simp [Φ, hw_pos]
  exact ⟨Φ, contDiffOn_top_of_hasFDerivAt_on_open (isOpen_exteriorBall3 R) hΦ_hd hβ_cd, hΦ_hd⟩

namespace RotatingDegenerateVacuumExterior4

variable (S : RotatingDegenerateVacuumExterior4)

/-- **Global Smooth (`C^∞`) Ernst Twist Potential `ψ₃` on `S.Ω₃`**
(Radu `arXiv:2609.23872v3`, Lemma 2.2):
there exists a global `C^∞` scalar potential `ψ₃ : Vec3 → ℝ` on `S.Ω₃` such that
`HasFDerivAt ψ₃ (vecOneFormCLM3 S.stationaryTwist3 q) q` (hence `∂_i ψ₃(q) = ω^T_{i+1}(0, q)`)
for every `q ∈ S.Ω₃`, and its stationary lift `ψ₄(x) = ψ₃(π(x))` satisfies
`∂_μ ψ₄(x) = ω^T_μ(x)` throughout `ℝ × S.Ω₃`. -/
theorem exists_global_twist_potential :
    ∃ ψ₃ : Vec3 → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) ψ₃ S.Ω₃ ∧
      (∀ q ∈ S.Ω₃, HasFDerivAt ψ₃ (vecOneFormCLM3 S.stationaryTwist3 q) q) ∧
      (∀ q ∈ S.Ω₃, ∀ i : Fin 3, pderiv3 i ψ₃ q = S.stationaryTwist3 q i) ∧
      (∀ x ∈ stationaryCylinder4 S.Ω₃, ∀ μ : Fin 4,
        pderiv4 μ (fun y => ψ₃ (spatialProj4 y)) x = twistOneForm4 S.g stationaryVec4 x μ) := by
  let om3 : Vec3 → Vec3 →L[ℝ] ℝ := vecOneFormCLM3 S.stationaryTwist3
  have hω₃_cd : ContDiffOn ℝ (⊤ : ℕ∞) om3 S.Ω₃ :=
    contDiffOn_vecOneFormCLM3 S.contDiffOn_stationaryTwist3
  have hω₃_symm : ∀ q ∈ S.Ω₃, ∀ u v : Vec3, fderiv ℝ om3 q u v = fderiv ℝ om3 q v u :=
    fun q hq u v =>
      fderiv_vecOneFormCLM3_symm S.isOpen_Ω₃ S.contDiffOn_stationaryTwist3
        (fun q' hq' => S.pderiv3_stationaryTwist3_comm hq') hq u v
  let β_ball : Vec3 → Vec3 →L[ℝ] ℝ := pullbackOneForm3 S.Ψ₃ om3
  have hβ_cd : ContDiffOn ℝ (⊤ : ℕ∞) β_ball (exteriorBall3 S.r_in) :=
    contDiffOn_pullbackOneForm3 (isOpen_exteriorBall3 S.r_in) S.isOpen_Ω₃ S.Ψ₃_maps_ambient
      S.contDiffOn_Ψ₃ hω₃_cd
  have hβ_symm : ∀ u ∈ exteriorBall3 S.r_in, ∀ x y : Vec3,
      fderiv ℝ β_ball u x y = fderiv ℝ β_ball u y x :=
    fun u hu x y =>
      fderiv_pullbackOneForm3_symm (isOpen_exteriorBall3 S.r_in) S.isOpen_Ω₃ S.Ψ₃_maps_ambient
        S.contDiffOn_Ψ₃ hω₃_cd hω₃_symm hu x y
  obtain ⟨Φ, -, hΦ_hd⟩ := exists_smooth_potential_on_exteriorBall3 S.r_in_pos hβ_cd hβ_symm
  obtain ⟨hψ_cd, hψ_hd⟩ :=
    pushforward_primitive_of_pullbackOneForm3 (isOpen_exteriorBall3 S.r_in) S.isOpen_Ω₃
      S.contDiffOn_Ψ₃ S.contDiffOn_Ψ₃_inv S.Ψ₃_inv_maps_ambient S.Ψ₃_right_inv hω₃_cd hΦ_hd
  let ψ₃ : Vec3 → ℝ := fun q => Φ (S.Ψ₃_inv q)
  have hp3 : ∀ q ∈ S.Ω₃, ∀ i : Fin 3, pderiv3 i ψ₃ q = S.stationaryTwist3 q i := by
    intro q hq i
    unfold pderiv3
    rw [(hψ_hd q hq).fderiv]
    exact vecOneFormCLM3_basisVec3 S.stationaryTwist3 q i
  have hp4 : ∀ x ∈ stationaryCylinder4 S.Ω₃, ∀ μ : Fin 4,
      pderiv4 μ (fun y => ψ₃ (spatialProj4 y)) x = twistOneForm4 S.g stationaryVec4 x μ := by
    intro x hx μ
    have hq : spatialProj4 x ∈ S.Ω₃ := hx
    have hproj_clm : HasFDerivAt spatialProj4
        (ContinuousLinearMap.pi fun j : Fin 3 => coordCLM4 j.succ) x := by
      rw [hasFDerivAt_pi]
      intro j
      exact (coordCLM4 j.succ).hasFDerivAt
    have hcomp4 :
        HasFDerivAt (fun y => ψ₃ (spatialProj4 y))
          ((om3 (spatialProj4 x)).comp
            (ContinuousLinearMap.pi fun j : Fin 3 => coordCLM4 j.succ)) x :=
      (hψ_hd (spatialProj4 x) hq).comp x hproj_clm
    unfold pderiv4
    rw [hcomp4.fderiv, ContinuousLinearMap.comp_apply]
    refine Fin.cases ?_ ?_ μ
    · have h0 :
          (ContinuousLinearMap.pi fun j : Fin 3 => coordCLM4 j.succ) (basisVec4 0) = 0 := by
        ext j; simp [basisVec4_apply]
      rw [h0, map_zero, twistOneForm4_stationary_zero_comp (S.vacuum.lorentzian x hx).symm]
    · intro i
      have hi :
          (ContinuousLinearMap.pi fun j : Fin 3 => coordCLM4 j.succ) (basisVec4 i.succ) =
            basisVec3 i := by
        ext j; simp [basisVec4_apply, basisVec3_apply]
      rw [hi, vecOneFormCLM3_basisVec3]
      unfold stationaryTwist3
      rw [← S.twistOneForm4_stationary_spacetimePoint4_eq hq (x 0) i.succ, spacetimePoint4_eta]
  exact ⟨ψ₃, hψ_cd, hψ_hd, hp3, hp4⟩

end RotatingDegenerateVacuumExterior4

/-! #### 4.2 Absence of local extrema of `ψ₃` on the spatial ergosurface `E_{0,3}` -/

/-- Elementary 1D IVT level-set perturbation: if `f(q₀) = 0` and `df(q₀), dψ(q₀)` are linearly
independent on `Vec3`, every open neighborhood `W` of `q₀` contains a point `q' ∈ W` with
`f(q') = 0` and `ψ(q₀) < ψ(q')`. -/
lemma exists_level_zero_gt_of_linIndep_fderiv3
    {f ψ : Vec3 → ℝ} {q₀ : Vec3} {Lf Lψ : Vec3 →L[ℝ] ℝ} {W : Set Vec3}
    (hW : IsOpen W) (hq₀ : q₀ ∈ W) (hf0 : f q₀ = 0)
    (hf_cont : ContinuousOn f W)
    (hf_d : HasFDerivAt f Lf q₀) (hψ_d : HasFDerivAt ψ Lψ q₀)
    (hindep : ∀ c₁ c₂ : ℝ, c₁ • Lf + c₂ • Lψ = 0 → c₁ = 0 ∧ c₂ = 0) :
    ∃ q' ∈ W, f q' = 0 ∧ ψ q₀ < ψ q' := by
  have hLf_ne : Lf ≠ 0 := by
    intro h0
    have := (hindep 1 0 (by simp [h0])).1
    norm_num at this
  have hex_w0 : ∃ w₀ : Vec3, Lf w₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hLf_ne (ContinuousLinearMap.ext hall)
  obtain ⟨w₀, hw₀⟩ := hex_w0
  let w : Vec3 := (Lf w₀)⁻¹ • w₀
  have hLf_w : Lf w = 1 := by
    dsimp [w]; rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hw₀]
  have hex_u0 : ∃ u₀ : Vec3, Lψ u₀ - Lψ w * Lf u₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hdep : (-Lψ w) • Lf + (1 : ℝ) • Lψ = 0 := by
      ext u
      have hu := hall u
      simp only [_root_.add_apply, _root_.smul_apply,
        _root_.zero_apply, smul_eq_mul]
      linarith
    have := (hindep (-Lψ w) 1 hdep).2
    norm_num at this
  obtain ⟨u₀, hu₀⟩ := hex_u0
  let u₁ : Vec3 := u₀ - (Lf u₀) • w
  have hLf_u1 : Lf u₁ = 0 := by
    dsimp [u₁]; rw [map_sub, map_smul, smul_eq_mul, hLf_w]; ring
  have hLψ_u1 : Lψ u₁ ≠ 0 := by
    dsimp [u₁]; rw [map_sub, map_smul, smul_eq_mul]
    intro h0; exact hu₀ (by linarith)
  let v : Vec3 := (Lψ u₁)⁻¹ • u₁
  have hLf_v : Lf v = 0 := by
    dsimp [v]; rw [map_smul, smul_eq_mul, hLf_u1, mul_zero]
  have hLψ_v : Lψ v = 1 := by
    dsimp [v]; rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hLψ_u1]
  let δ : ℝ := (2 * (|Lψ w| + 1))⁻¹
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hδ_Lψw : δ * |Lψ w| ≤ 1 / 2 := by
    dsimp [δ]
    rw [inv_mul_le_iff₀ (by positivity)]
    linarith [abs_nonneg (Lψ w)]
  let M_vw : ℝ := ‖v‖ + δ * ‖w‖ + 1
  have hM_pos : 0 < M_vw := by
    dsimp [M_vw]
    have := norm_nonneg v
    have := mul_nonneg (le_of_lt hδ_pos) (norm_nonneg w)
    linarith
  obtain ⟨r₃, hr₃_pos, hr₃_sub⟩ := Metric.isOpen_iff.mp hW q₀ hq₀
  have hcf_pos : 0 < δ / (2 * M_vw) := div_pos hδ_pos (by positivity)
  have hcψ_pos : 0 < 1 / (4 * M_vw) := div_pos one_pos (by positivity)
  have hev_f := hf_d.isLittleO.def hcf_pos
  have hev_ψ := hψ_d.isLittleO.def hcψ_pos
  obtain ⟨r₁, hr₁_pos, hbd_f⟩ := Metric.eventually_nhds_iff.mp hev_f
  obtain ⟨r₂, hr₂_pos, hbd_ψ⟩ := Metric.eventually_nhds_iff.mp hev_ψ
  let r_min : ℝ := min r₁ (min r₂ r₃)
  have hr_min_pos : 0 < r_min := lt_min hr₁_pos (lt_min hr₂_pos hr₃_pos)
  let ε : ℝ := r_min / (2 * M_vw)
  have hε_pos : 0 < ε := div_pos hr_min_pos (by positivity)
  have hεM_eq : ε * M_vw = r_min / 2 := by
    dsimp [ε]; field_simp [ne_of_gt hM_pos]
  have hεM_lt : ε * M_vw < r_min := by rw [hεM_eq]; linarith
  let γ_s : ℝ → Vec3 := fun s => q₀ + ε • (v + s • w)
  have hnorm_s : ∀ s ∈ Set.Icc (-δ) δ, dist (γ_s s) q₀ ≤ ε * M_vw := by
    intro s hs
    have habs_s : |s| ≤ δ := abs_le.mpr hs
    rw [dist_eq_norm]
    have hsub : γ_s s - q₀ = ε • (v + s • w) := by dsimp [γ_s]; abel
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos]
    refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hε_pos)
    calc
      ‖v + s • w‖ ≤ ‖v‖ + ‖s • w‖ := norm_add_le _ _
      _ = ‖v‖ + |s| * ‖w‖ := by rw [norm_smul s w, Real.norm_eq_abs]
      _ ≤ ‖v‖ + δ * ‖w‖ := add_le_add_right (mul_le_mul_of_nonneg_right habs_s (norm_nonneg w)) _
      _ ≤ M_vw := by dsimp [M_vw]; linarith
  have hγ_in_W : ∀ s ∈ Set.Icc (-δ) δ, γ_s s ∈ W := by
    intro s hs
    refine hr₃_sub (Metric.mem_ball.mpr ?_)
    exact lt_of_le_of_lt (hnorm_s s hs)
      (lt_of_lt_of_le hεM_lt (le_trans (min_le_right _ _) (min_le_right _ _)))
  have hψ_gt_all : ∀ s ∈ Set.Icc (-δ) δ, ψ q₀ < ψ (γ_s s) := by
    intro s hs
    have hdist2 : dist (γ_s s) q₀ < r₂ :=
      lt_of_le_of_lt (hnorm_s s hs)
        (lt_of_lt_of_le hεM_lt (le_trans (min_le_right _ _) (min_le_left _ _)))
    have hb := hbd_ψ hdist2
    have hsub : γ_s s - q₀ = ε • (v + s • w) := by dsimp [γ_s]; abel
    rw [Real.norm_eq_abs, ← dist_eq_norm] at hb
    have hLψ_eval : Lψ (γ_s s - q₀) = ε * (1 + s * Lψ w) := by
      rw [hsub, Lψ.map_smul ε, Lψ.map_add, Lψ.map_smul s, hLψ_v, smul_eq_mul, smul_eq_mul]
    rw [hLψ_eval] at hb
    have h1 : |ψ (γ_s s) - ψ q₀ - ε * (1 + s * Lψ w)| ≤ ε / 4 := by
      calc
        |ψ (γ_s s) - ψ q₀ - ε * (1 + s * Lψ w)| ≤ 1 / (4 * M_vw) * dist (γ_s s) q₀ := hb
        _ ≤ 1 / (4 * M_vw) * (ε * M_vw) :=
            mul_le_mul_of_nonneg_left (hnorm_s s hs) (le_of_lt hcψ_pos)
        _ = ε / 4 := by field_simp [ne_of_gt hM_pos]
    have habs_s : |s| ≤ δ := abs_le.mpr hs
    have hprod_ge : -(1 / 2 : ℝ) ≤ s * Lψ w := by
      have hle : |s * Lψ w| ≤ 1 / 2 := by
        rw [abs_mul]
        calc
          |s| * |Lψ w| ≤ δ * |Lψ w| :=
              mul_le_mul_of_nonneg_right habs_s (abs_nonneg _)
          _ ≤ 1 / 2 := hδ_Lψw
      exact (abs_le.mp hle).1
    have hlin_ge : ε / 2 ≤ ε * (1 + s * Lψ w) := by nlinarith
    have hlow := (abs_le.mp h1).1
    linarith
  have hf_neg : f (γ_s (-δ)) < 0 := by
    have hs : -δ ∈ Set.Icc (-δ) δ := ⟨le_refl _, by linarith⟩
    have hdist1 : dist (γ_s (-δ)) q₀ < r₁ :=
      lt_of_le_of_lt (hnorm_s (-δ) hs) (lt_of_lt_of_le hεM_lt (min_le_left _ _))
    have hb := hbd_f hdist1
    have hsub : γ_s (-δ) - q₀ = ε • (v + (-δ) • w) := by dsimp [γ_s]; abel
    rw [Real.norm_eq_abs, ← dist_eq_norm, hf0, sub_zero] at hb
    have hLf_eval : Lf (γ_s (-δ) - q₀) = -(ε * δ) := by
      rw [hsub, Lf.map_smul ε, Lf.map_add, Lf.map_smul (-δ), hLf_v, hLf_w, smul_eq_mul, smul_eq_mul]; ring
    rw [hLf_eval] at hb
    have h1 : |f (γ_s (-δ)) - -(ε * δ)| ≤ ε * δ / 2 := by
      calc
        |f (γ_s (-δ)) - -(ε * δ)| ≤ δ / (2 * M_vw) * dist (γ_s (-δ)) q₀ := hb
        _ ≤ δ / (2 * M_vw) * (ε * M_vw) :=
            mul_le_mul_of_nonneg_left (hnorm_s (-δ) hs) (le_of_lt hcf_pos)
        _ = ε * δ / 2 := by field_simp [ne_of_gt hM_pos]
    have hup := (abs_le.mp h1).2
    have hεδ_pos : 0 < ε * δ := mul_pos hε_pos hδ_pos
    linarith
  have hf_pos : 0 < f (γ_s δ) := by
    have hs : δ ∈ Set.Icc (-δ) δ := ⟨by linarith, le_refl _⟩
    have hdist1 : dist (γ_s δ) q₀ < r₁ :=
      lt_of_le_of_lt (hnorm_s δ hs) (lt_of_lt_of_le hεM_lt (min_le_left _ _))
    have hb := hbd_f hdist1
    have hsub : γ_s δ - q₀ = ε • (v + δ • w) := by dsimp [γ_s]; abel
    rw [Real.norm_eq_abs, ← dist_eq_norm, hf0, sub_zero] at hb
    have hLf_eval : Lf (γ_s δ - q₀) = ε * δ := by
      rw [hsub, Lf.map_smul ε, Lf.map_add, Lf.map_smul δ, hLf_v, hLf_w, smul_eq_mul, smul_eq_mul]; ring
    rw [hLf_eval] at hb
    have h1 : |f (γ_s δ) - ε * δ| ≤ ε * δ / 2 := by
      calc
        |f (γ_s δ) - ε * δ| ≤ δ / (2 * M_vw) * dist (γ_s δ) q₀ := hb
        _ ≤ δ / (2 * M_vw) * (ε * M_vw) :=
            mul_le_mul_of_nonneg_left (hnorm_s δ hs) (le_of_lt hcf_pos)
        _ = ε * δ / 2 := by field_simp [ne_of_gt hM_pos]
    have hlow := (abs_le.mp h1).1
    have hεδ_pos : 0 < ε * δ := mul_pos hε_pos hδ_pos
    linarith
  have hγ_cont : Continuous γ_s :=
    continuous_pi fun i => by
      dsimp [γ_s]
      exact continuous_const.add (continuous_const.mul (continuous_const.add (continuous_id'.mul continuous_const)))
  have hg1d_cont : ContinuousOn (fun s => f (γ_s s)) (Set.Icc (-δ) δ) :=
    hf_cont.comp hγ_cont.continuousOn hγ_in_W
  have h0_mem : (0 : ℝ) ∈ Set.Icc (f (γ_s (-δ))) (f (γ_s δ)) :=
    ⟨le_of_lt hf_neg, le_of_lt hf_pos⟩
  obtain ⟨s₀, hs₀, hfs₀⟩ :=
    intermediate_value_Icc (by linarith : -δ ≤ δ) hg1d_cont h0_mem
  exact ⟨γ_s s₀, hγ_in_W s₀ hs₀, hfs₀, hψ_gt_all s₀ hs₀⟩

namespace RotatingDegenerateVacuumExterior4

variable (S : RotatingDegenerateVacuumExterior4)

/-- **Absence of Local Extrema of the Global Twist Potential on the Spatial Ergosurface `E_{0,3}`**
(Radu `arXiv:2609.23872v3`, Lemma 2.2 & Proposition 2.5):
for any scalar potential `ψ₃ : Vec3 → ℝ` satisfying
`∀ q ∈ S.Ω₃, HasFDerivAt ψ₃ (vecOneFormCLM3 S.stationaryTwist3 q) q` and any spatial ergosurface
point `q₀ ∈ S.Q` (`g(T, T)(0, q₀) = 0`), every open neighborhood `U` of `q₀` contains spatial
ergosurface points `q', q'' ∈ U ∩ S.Q` (`g(T, T)(0, q') = g(T, T)(0, q'') = 0`) with
`ψ₃ q'' < ψ₃ q₀ < ψ₃ q'`. -/
theorem twist_potential_no_local_max_on_ergosurface3
    {ψ₃ : Vec3 → ℝ}
    (hψ_hd : ∀ q ∈ S.Ω₃, HasFDerivAt ψ₃ (vecOneFormCLM3 S.stationaryTwist3 q) q)
    {q₀ : Vec3} (hqQ : q₀ ∈ S.Q)
    (hnull : killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q₀) = 0)
    {U : Set Vec3} (hU_open : IsOpen U) (hqU : q₀ ∈ U) :
    (∃ q' ∈ U ∩ S.Q,
      killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q') = 0 ∧ ψ₃ q₀ < ψ₃ q') ∧
    (∃ q'' ∈ U ∩ S.Q,
      killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q'') = 0 ∧ ψ₃ q'' < ψ₃ q₀) := by
  let W : Set Vec3 := U ∩ S.Q
  have hW_open : IsOpen W := hU_open.inter S.isOpen_Q
  have hqW : q₀ ∈ W := ⟨hqU, hqQ⟩
  have hqΩ : q₀ ∈ S.Ω₃ := S.Q_sub_Ω₃ hqQ
  let f3 : Vec3 → ℝ := fun q => killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q)
  have hf3_cd : ContDiffOn ℝ (⊤ : ℕ∞) f3 S.Ω₃ := by
    have hg00 : f3 = fun q => S.g (spacetimePoint4 0 q) 0 0 := by
      ext q; exact S.killingNorm_stationary_eq_g00 _
    rw [hg00]
    exact (S.vacuum.smooth 0 0).comp S.contDiffOn_spacetimePoint4_zero fun q hq => by
      show spatialProj4 (spacetimePoint4 0 q) ∈ S.Ω₃
      simpa using hq
  have hf3_cont : ContinuousOn f3 W :=
    (hf3_cd.continuousOn).mono fun _ hw => S.Q_sub_Ω₃ hw.2
  have hf3_diff : DifferentiableAt ℝ f3 q₀ :=
    (((hf3_cd.contDiffAt (S.isOpen_Ω₃.mem_nhds hqΩ)).of_le (by simp)).differentiableAt one_ne_zero)
  let Lf : Vec3 →L[ℝ] ℝ := fderiv ℝ f3 q₀
  let Lψ : Vec3 →L[ℝ] ℝ := vecOneFormCLM3 S.stationaryTwist3 q₀
  have hindep_pos : ∀ c₁ c₂ : ℝ, c₁ • Lf + c₂ • Lψ = 0 → c₁ = 0 ∧ c₂ = 0 := by
    intro c₁ c₂ h0
    refine S.ergosurface3_grad_and_twist_linIndep hqQ hnull fun i => ?_
    have hi := congr_arg (fun L : Vec3 →L[ℝ] ℝ => L (basisVec3 i)) h0
    simpa [Lf, Lψ, pderiv3] using hi
  have hindep_neg : ∀ c₁ c₂ : ℝ, c₁ • Lf + c₂ • (-Lψ) = 0 → c₁ = 0 ∧ c₂ = 0 := by
    intro c₁ c₂ h0
    have h0' : c₁ • Lf + (-c₂) • Lψ = 0 := by
      ext v
      have hv := congr_arg (fun L : Vec3 →L[ℝ] ℝ => L v) h0
      simp only [_root_.add_apply, _root_.smul_apply,
        _root_.neg_apply, _root_.zero_apply, smul_eq_mul] at hv ⊢
      linarith
    have ⟨hc1, hnc2⟩ := hindep_pos c₁ (-c₂) h0'
    exact ⟨hc1, neg_eq_zero.mp hnc2⟩
  obtain ⟨q', hq'W, hfq', hgt⟩ :=
    exists_level_zero_gt_of_linIndep_fderiv3 hW_open hqW hnull hf3_cont
      hf3_diff.hasFDerivAt (hψ_hd q₀ hqΩ) hindep_pos
  obtain ⟨q'', hq''W, hfq'', hgt_neg⟩ :=
    exists_level_zero_gt_of_linIndep_fderiv3 hW_open hqW hnull hf3_cont
      hf3_diff.hasFDerivAt (hψ_hd q₀ hqΩ).neg hindep_neg
  exact ⟨⟨q', hq'W, hfq', hgt⟩, ⟨q'', hq''W, hfq'', neg_lt_neg_iff.mp hgt_neg⟩⟩

end RotatingDegenerateVacuumExterior4

end TruthMines.DegenerateErgoregionKillingExtension
