module

public import TruthMines.RotatingDegenerateHawkingRigidity.BoostedCollarWaveCoeffs

/-!
# Step 4D: Universal Boosted Collar Curvature, Connection, and Null-Generator Bounds

Establishes multi-index partial derivative calculus (`iterPderiv4`), universal intrinsic curvature
and covariant derivative bounds from `C^4` metric bounds, chart-inversion-free forward tensor
pullback identities up to `∇² Riem` and `∇² X`, and uniform `O(1)` pole-free `K`-transported
boosted frame bounds across `(r → 0, q ∈ S²)`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Filter Finset intervalIntegral Matrix MeasureTheory Set
open scoped ContDiff Real Topology

namespace TruthMines.RotatingDegenerateHawkingRigidity

/-! ### Part 1: Iterated Partial Derivatives `iterPderiv4` on `Vec4` and Universal Intrinsic Curvature Bounds -/

/-- Iterated coordinate partial derivative along a multi-index word `α : List (Fin 4)` on `Vec4`:
`iterPderiv4 [] f = f` and `iterPderiv4 (μ :: α) f = pderiv4 μ (iterPderiv4 α f)`. -/
def iterPderiv4 : List (Fin 4) → (Vec4 → ℝ) → Vec4 → ℝ
  | [], f => f
  | μ :: α, f => pderiv4 μ (iterPderiv4 α f)

@[simp] lemma iterPderiv4_nil (f : Vec4 → ℝ) : iterPderiv4 [] f = f := rfl

@[simp] lemma iterPderiv4_cons (μ : Fin 4) (α : List (Fin 4)) (f : Vec4 → ℝ) :
    iterPderiv4 (μ :: α) f = pderiv4 μ (iterPderiv4 α f) := rfl

lemma iterPderiv4_append (α β : List (Fin 4)) (f : Vec4 → ℝ) :
    iterPderiv4 (α ++ β) f = iterPderiv4 α (iterPderiv4 β f) := by
  induction α with
  | nil => rfl
  | cons μ α ih => simp [ih]

lemma contDiffOn_iterPderiv4 {V : Set Vec4} (hOpen : IsOpen V)
    {f : Vec4 → ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f V) (α : List (Fin 4)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (iterPderiv4 α f) V := by
  induction α with
  | nil => exact hf
  | cons μ α ih => exact contDiffOn_pderiv4_of_isOpen hOpen ih μ

lemma iterPderiv4_congr_nhds (α : List (Fin 4)) {f₁ f₂ : Vec4 → ℝ} {z : Vec4}
    (h : f₁ =ᶠ[nhds z] f₂) :
    iterPderiv4 α f₁ z = iterPderiv4 α f₂ z := by
  induction α generalizing z with
  | nil => exact h.self_of_nhds
  | cons μ α ih =>
      have hev : iterPderiv4 α f₁ =ᶠ[nhds z] iterPderiv4 α f₂ := by
        rcases eventually_nhds_iff.mp h with ⟨W, hW_eq, hOpenW, hzW⟩
        exact eventually_nhds_iff.mpr ⟨W, fun w hw => ih (eventually_nhds_iff.mpr ⟨W, hW_eq, hOpenW, hw⟩),
          hOpenW, hzW⟩
      unfold iterPderiv4 pderiv4
      rw [hev.fderiv_eq]

lemma iterPderiv4_const (α : List (Fin 4)) (c : ℝ) (z : Vec4) :
    iterPderiv4 α (fun _ => c) z = if α = [] then c else 0 := by
  induction α generalizing z with
  | nil => simp
  | cons μ α ih =>
      cases α with
      | nil =>
          simp only [iterPderiv4, reduceCtorEq, ↓reduceIte, pderiv4]
          simp
      | cons ν β =>
          have hfn : iterPderiv4 (ν :: β) (fun _ => c) = fun _ => (0 : ℝ) := by
            ext w; simpa using ih w
          simp only [iterPderiv4_cons, hfn, reduceCtorEq, ↓reduceIte, pderiv4]
          simp

lemma pderiv4_add_of_contDiffOn {V : Set Vec4} (hOpen : IsOpen V)
    {f₁ f₂ : Vec4 → ℝ} (hf₁ : ContDiffOn ℝ (⊤ : ℕ∞) f₁ V) (hf₂ : ContDiffOn ℝ (⊤ : ℕ∞) f₂ V)
    {z : Vec4} (hz : z ∈ V) (μ : Fin 4) :
    pderiv4 μ (fun w => f₁ w + f₂ w) z = pderiv4 μ f₁ z + pderiv4 μ f₂ z := by
  unfold pderiv4
  have hd₁ : DifferentiableAt ℝ f₁ z := (hf₁.contDiffAt (hOpen.mem_nhds hz)).differentiableAt (by simp)
  have hd₂ : DifferentiableAt ℝ f₂ z := (hf₂.contDiffAt (hOpen.mem_nhds hz)).differentiableAt (by simp)
  rw [(hd₁.hasFDerivAt.fun_add hd₂.hasFDerivAt).fderiv]
  simp

lemma iterPderiv4_add {V : Set Vec4} (hOpen : IsOpen V)
    {f₁ f₂ : Vec4 → ℝ} (hf₁ : ContDiffOn ℝ (⊤ : ℕ∞) f₁ V) (hf₂ : ContDiffOn ℝ (⊤ : ℕ∞) f₂ V)
    (α : List (Fin 4)) {z : Vec4} (hz : z ∈ V) :
    iterPderiv4 α (fun w => f₁ w + f₂ w) z = iterPderiv4 α f₁ z + iterPderiv4 α f₂ z := by
  induction α generalizing z with
  | nil => rfl
  | cons μ α ih =>
      have hev : iterPderiv4 α (fun w => f₁ w + f₂ w) =ᶠ[nhds z]
          fun w => iterPderiv4 α f₁ w + iterPderiv4 α f₂ w := by
        filter_upwards [hOpen.mem_nhds hz] with w hw using ih hw
      simp only [iterPderiv4_cons]
      have hcongr : pderiv4 μ (iterPderiv4 α (fun w => f₁ w + f₂ w)) z =
          pderiv4 μ (fun w => iterPderiv4 α f₁ w + iterPderiv4 α f₂ w) z := by
        unfold pderiv4; rw [hev.fderiv_eq]
      rw [hcongr]
      exact pderiv4_add_of_contDiffOn hOpen (contDiffOn_iterPderiv4 hOpen hf₁ α)
        (contDiffOn_iterPderiv4 hOpen hf₂ α) hz μ

lemma iterPderiv4_const_mul {V : Set Vec4} (hOpen : IsOpen V) (c : ℝ)
    {f : Vec4 → ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f V)
    (α : List (Fin 4)) {z : Vec4} (hz : z ∈ V) :
    iterPderiv4 α (fun w => c * f w) z = c * iterPderiv4 α f z := by
  induction α generalizing z with
  | nil => rfl
  | cons μ α ih =>
      have hev : iterPderiv4 α (fun w => c * f w) =ᶠ[nhds z]
          fun w => c * iterPderiv4 α f w := by
        filter_upwards [hOpen.mem_nhds hz] with w hw using ih hw
      simp only [iterPderiv4_cons]
      have hcongr : pderiv4 μ (iterPderiv4 α (fun w => c * f w)) z =
          pderiv4 μ (fun w => c * iterPderiv4 α f w) z := by
        unfold pderiv4; rw [hev.fderiv_eq]
      rw [hcongr]
      exact pderiv4_const_mul c
        (((contDiffOn_iterPderiv4 hOpen hf α).contDiffAt (hOpen.mem_nhds hz)).differentiableAt (by simp)) μ

lemma iterPderiv4_neg {V : Set Vec4} (hOpen : IsOpen V)
    {f : Vec4 → ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f V)
    (α : List (Fin 4)) {z : Vec4} (hz : z ∈ V) :
    iterPderiv4 α (fun w => -f w) z = -iterPderiv4 α f z := by
  have hrew : (fun w => -f w) = fun w => (-1 : ℝ) * f w := by ext w; ring
  rw [hrew, iterPderiv4_const_mul hOpen (-1) hf α hz]; ring

lemma iterPderiv4_sub {V : Set Vec4} (hOpen : IsOpen V)
    {f₁ f₂ : Vec4 → ℝ} (hf₁ : ContDiffOn ℝ (⊤ : ℕ∞) f₁ V) (hf₂ : ContDiffOn ℝ (⊤ : ℕ∞) f₂ V)
    (α : List (Fin 4)) {z : Vec4} (hz : z ∈ V) :
    iterPderiv4 α (fun w => f₁ w - f₂ w) z = iterPderiv4 α f₁ z - iterPderiv4 α f₂ z := by
  have hrew : (fun w => f₁ w - f₂ w) = fun w => f₁ w + (-f₂ w) := by ext w; ring
  rw [hrew, iterPderiv4_add hOpen hf₁ hf₂.neg α hz, iterPderiv4_neg hOpen hf₂ α hz]; ring

lemma iterPderiv4_sum {ι : Type*} (s : Finset ι) {V : Set Vec4} (hOpen : IsOpen V)
    {f : ι → Vec4 → ℝ} (hf : ∀ i ∈ s, ContDiffOn ℝ (⊤ : ℕ∞) (f i) V)
    (α : List (Fin 4)) {z : Vec4} (hz : z ∈ V) :
    iterPderiv4 α (fun w => ∑ i ∈ s, f i w) z = ∑ i ∈ s, iterPderiv4 α (f i) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      rw [iterPderiv4_const]
      split_ifs <;> rfl
  | @insert a s ha ih =>
      have hrew : (fun w => ∑ i ∈ insert a s, f i w) =
          fun w => f a w + ∑ i ∈ s, f i w := by
        ext w; exact Finset.sum_insert ha
      rw [hrew, iterPderiv4_add hOpen (hf a (Finset.mem_insert_self a s))
          (ContDiffOn.sum fun i hi => hf i (Finset.mem_insert_of_mem hi)) α hz,
          ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)),
          Finset.sum_insert ha]

/-- Permutation invariance of `iterPderiv4 α f z` for any smooth function `f` on an open set `V`
(Schwarz's theorem iterated via `List.Perm`). -/
lemma iterPderiv4_perm {V : Set Vec4} (hOpen : IsOpen V)
    {f : Vec4 → ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f V)
    {α β : List (Fin 4)} (hperm : α.Perm β) :
    EqOn (iterPderiv4 α f) (iterPderiv4 β f) V := by
  induction hperm with
  | nil => exact fun _ _ => rfl
  | @cons μ l₁ l₂ _ ih =>
      intro z hz
      have hev : iterPderiv4 l₁ f =ᶠ[nhds z] iterPderiv4 l₂ f := by
        filter_upwards [hOpen.mem_nhds hz] with w hw using ih hw
      simp only [iterPderiv4_cons, pderiv4]
      rw [hev.fderiv_eq]
  | swap μ ν l =>
      intro z hz
      exact pderiv4_comm_of_contDiffOn hOpen (contDiffOn_iterPderiv4 hOpen hf l) hz ν μ
  | trans _ _ ih₁ ih₂ =>
      exact fun z hz => (ih₁ hz).trans (ih₂ hz)

/-- Pointwise Leibniz bound `|iterPderiv4 α (f₁ * f₂) z| ≤ 2 ^ α.length * M₁ * M₂` from bounds on
all partial derivatives up to order `α.length` at the single point `z ∈ V`. -/
lemma abs_iterPderiv4_mul_le {V : Set Vec4} (hOpen : IsOpen V)
    (α : List (Fin 4)) {f₁ f₂ : Vec4 → ℝ}
    (hf₁ : ContDiffOn ℝ (⊤ : ℕ∞) f₁ V) (hf₂ : ContDiffOn ℝ (⊤ : ℕ∞) f₂ V)
    {z : Vec4} (hz : z ∈ V) {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (_hM₂ : 0 ≤ M₂)
    (hb₁ : ∀ β : List (Fin 4), β.length ≤ α.length → |iterPderiv4 β f₁ z| ≤ M₁)
    (hb₂ : ∀ β : List (Fin 4), β.length ≤ α.length → |iterPderiv4 β f₂ z| ≤ M₂) :
    |iterPderiv4 α (fun w => f₁ w * f₂ w) z| ≤ (2 : ℝ) ^ α.length * M₁ * M₂ := by
  induction α generalizing f₁ f₂ with
  | nil =>
      simpa using mul_le_mul (hb₁ [] le_rfl) (hb₂ [] le_rfl) (abs_nonneg _) hM₁
  | cons μ α ih =>
      have h_eq : iterPderiv4 (μ :: α) (fun w => f₁ w * f₂ w) z =
          iterPderiv4 α (fun w => pderiv4 μ f₁ w * f₂ w) z +
          iterPderiv4 α (fun w => f₁ w * pderiv4 μ f₂ w) z := by
        have hperm : (μ :: α).Perm (α ++ [μ]) := (List.perm_append_singleton μ α).symm
        rw [iterPderiv4_perm hOpen (hf₁.mul hf₂) hperm hz, iterPderiv4_append]
        have hev : iterPderiv4 [μ] (fun w => f₁ w * f₂ w) =ᶠ[nhds z]
            fun w => pderiv4 μ f₁ w * f₂ w + f₁ w * pderiv4 μ f₂ w := by
          filter_upwards [hOpen.mem_nhds hz] with w hw
          have hd₁ : DifferentiableAt ℝ f₁ w := (hf₁.contDiffAt (hOpen.mem_nhds hw)).differentiableAt (by simp)
          have hd₂ : DifferentiableAt ℝ f₂ w := (hf₂.contDiffAt (hOpen.mem_nhds hw)).differentiableAt (by simp)
          simpa [iterPderiv4] using pderiv4_mul hd₁ hd₂ μ
        rw [iterPderiv4_congr_nhds α hev]
        exact iterPderiv4_add hOpen
          ((contDiffOn_pderiv4_of_isOpen hOpen hf₁ μ).mul hf₂)
          (hf₁.mul (contDiffOn_pderiv4_of_isOpen hOpen hf₂ μ)) α hz
      rw [h_eq]
      have hdf₁ := contDiffOn_pderiv4_of_isOpen hOpen hf₁ μ
      have hdf₂ := contDiffOn_pderiv4_of_isOpen hOpen hf₂ μ
      have h1 : |iterPderiv4 α (fun w => pderiv4 μ f₁ w * f₂ w) z| ≤
          (2 : ℝ) ^ α.length * M₁ * M₂ := by
        refine ih hdf₁ hf₂ (fun β hβ => ?_) (fun β hβ => hb₂ β (Nat.le_succ_of_le hβ))
        have hrw : iterPderiv4 β (pderiv4 μ f₁) z = iterPderiv4 (β ++ [μ]) f₁ z := by
          rw [iterPderiv4_append]; rfl
        rw [hrw]
        exact hb₁ (β ++ [μ]) (by simp [hβ])
      have h2 : |iterPderiv4 α (fun w => f₁ w * pderiv4 μ f₂ w) z| ≤
          (2 : ℝ) ^ α.length * M₁ * M₂ := by
        refine ih hf₁ hdf₂ (fun β hβ => hb₁ β (Nat.le_succ_of_le hβ)) (fun β hβ => ?_)
        have hrw : iterPderiv4 β (pderiv4 μ f₂) z = iterPderiv4 (β ++ [μ]) f₂ z := by
          rw [iterPderiv4_append]; rfl
        rw [hrw]
        exact hb₂ (β ++ [μ]) (by simp [hβ])
      calc |iterPderiv4 α (fun w => pderiv4 μ f₁ w * f₂ w) z +
              iterPderiv4 α (fun w => f₁ w * pderiv4 μ f₂ w) z|
          ≤ |iterPderiv4 α (fun w => pderiv4 μ f₁ w * f₂ w) z| +
            |iterPderiv4 α (fun w => f₁ w * pderiv4 μ f₂ w) z| := abs_add_le _ _
        _ ≤ (2 : ℝ) ^ α.length * M₁ * M₂ + (2 : ℝ) ^ α.length * M₁ * M₂ := add_le_add h1 h2
        _ = (2 : ℝ) ^ (μ :: α).length * M₁ * M₂ := by simp [pow_succ]; ring
lemma abs_iterPderiv4_sum_le {ι : Type*} (s : Finset ι) {V : Set Vec4} (hOpen : IsOpen V)
    (α : List (Fin 4)) {f : ι → Vec4 → ℝ}
    (hf : ∀ i ∈ s, ContDiffOn ℝ (⊤ : ℕ∞) (f i) V)
    {z : Vec4} (hz : z ∈ V) {M : ℝ}
    (hb : ∀ i ∈ s, |iterPderiv4 α (f i) z| ≤ M) :
    |iterPderiv4 α (fun w => ∑ i ∈ s, f i w) z| ≤ (s.card : ℝ) * M := by
  rw [iterPderiv4_sum s hOpen hf α hz]
  calc |∑ i ∈ s, iterPderiv4 α (f i) z|
      ≤ ∑ i ∈ s, |iterPderiv4 α (f i) z| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ s, M := Finset.sum_le_sum hb
    _ = (s.card : ℝ) * M := by simp [Finset.sum_const, nsmul_eq_mul]

/-- Recursive upper bound for `n`-th partial derivatives of `h⁻¹` when `0 < c_lo ≤ 1`,
`c_lo ≤ |h z|`, and `1 ≤ M_h` bounds derivatives of `h`. -/
def invDerivBound (c_lo M_h : ℝ) : ℕ → ℝ
  | 0 => c_lo⁻¹
  | k + 1 => (4 : ℝ) ^ k * M_h * (invDerivBound c_lo M_h k) ^ 2

lemma one_le_invDerivBound {c_lo M_h : ℝ} (hc_pos : 0 < c_lo) (hc_le1 : c_lo ≤ 1)
    (hM_ge1 : 1 ≤ M_h) (k : ℕ) :
    1 ≤ invDerivBound c_lo M_h k := by
  induction k with
  | zero =>
      dsimp [invDerivBound]
      exact one_le_inv₀ hc_pos |>.mpr hc_le1
  | succ k ih =>
      dsimp [invDerivBound]
      have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      have hsq : (1 : ℝ) ≤ (invDerivBound c_lo M_h k) ^ 2 := by nlinarith [ih]
      calc (1 : ℝ) = 1 * 1 * 1 := by ring
        _ ≤ ((4 : ℝ) ^ k * M_h) * (invDerivBound c_lo M_h k) ^ 2 :=
            mul_le_mul (mul_le_mul h4 hM_ge1 zero_le_one (by positivity)) hsq zero_le_one (by positivity)
        _ = (4 : ℝ) ^ k * M_h * (invDerivBound c_lo M_h k) ^ 2 := by ring

lemma invDerivBound_mono {c_lo M_h : ℝ} (hc_pos : 0 < c_lo) (hc_le1 : c_lo ≤ 1)
    (hM_ge1 : 1 ≤ M_h) :
    Monotone (invDerivBound c_lo M_h) := by
  refine monotone_nat_of_le_succ fun k => ?_
  have h1 := one_le_invDerivBound hc_pos hc_le1 hM_ge1 k
  have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  dsimp [invDerivBound]
  calc invDerivBound c_lo M_h k
      = 1 * invDerivBound c_lo M_h k := by ring
    _ ≤ ((4 : ℝ) ^ k * M_h * invDerivBound c_lo M_h k) * invDerivBound c_lo M_h k :=
        mul_le_mul_of_nonneg_right
          (by nlinarith [mul_le_mul h4 hM_ge1 zero_le_one (by positivity)]) (by linarith)
    _ = (4 : ℝ) ^ k * M_h * (invDerivBound c_lo M_h k) ^ 2 := by ring

lemma pderiv4_inv_of_contDiffOn {V : Set Vec4} (hOpen : IsOpen V)
    {h : Vec4 → ℝ} (hh : ContDiffOn ℝ (⊤ : ℕ∞) h V) (hne : ∀ w ∈ V, h w ≠ 0)
    {z : Vec4} (hz : z ∈ V) (μ : Fin 4) :
    pderiv4 μ (fun w => (h w)⁻¹) z = -(pderiv4 μ h z * ((h z)⁻¹ * (h z)⁻¹)) := by
  have hd : DifferentiableAt ℝ h z := (hh.contDiffAt (hOpen.mem_nhds hz)).differentiableAt (by simp)
  have hd_inv : DifferentiableAt ℝ (fun w => (h w)⁻¹) z :=
    ((hh.inv hne).contDiffAt (hOpen.mem_nhds hz)).differentiableAt (by simp)
  have hev : (fun w => h w * (h w)⁻¹) =ᶠ[nhds z] fun _ => (1 : ℝ) := by
    filter_upwards [hOpen.mem_nhds hz] with w hw using mul_inv_cancel₀ (hne w hw)
  have h0 : pderiv4 μ (fun w => h w * (h w)⁻¹) z = 0 := by
    unfold pderiv4; rw [hev.fderiv_eq]; simp
  rw [pderiv4_mul hd hd_inv μ] at h0
  have hnz := hne z hz
  have hmul : h z * pderiv4 μ (fun w => (h w)⁻¹) z = -(pderiv4 μ h z * (h z)⁻¹) := by linarith
  calc pderiv4 μ (fun w => (h w)⁻¹) z
      = (h z)⁻¹ * (h z * pderiv4 μ (fun w => (h w)⁻¹) z) := by field_simp [hnz]
    _ = (h z)⁻¹ * (-(pderiv4 μ h z * (h z)⁻¹)) := by rw [hmul]
    _ = -(pderiv4 μ h z * ((h z)⁻¹ * (h z)⁻¹)) := by ring

lemma abs_iterPderiv4_inv_le {V : Set Vec4} (hOpen : IsOpen V)
    (n : ℕ) {h : Vec4 → ℝ} (hh : ContDiffOn ℝ (⊤ : ℕ∞) h V) (hne : ∀ w ∈ V, h w ≠ 0)
    {z : Vec4} (hz : z ∈ V) {c_lo M_h : ℝ}
    (hc_pos : 0 < c_lo) (hc_le1 : c_lo ≤ 1) (hc_bd : c_lo ≤ |h z|) (hM_ge1 : 1 ≤ M_h)
    (hb : ∀ β : List (Fin 4), β.length ≤ n → |iterPderiv4 β h z| ≤ M_h) :
    ∀ α : List (Fin 4), α.length ≤ n →
      |iterPderiv4 α (fun w => (h w)⁻¹) z| ≤ invDerivBound c_lo M_h n := by
  induction n with
  | zero =>
      intro α hα
      have hnil : α = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hα)
      subst hnil
      dsimp [iterPderiv4, invDerivBound]
      rw [abs_inv]
      exact inv_anti₀ hc_pos hc_bd
  | succ k ih =>
      intro α hα
      rcases Nat.of_le_succ hα with hle | heq
      · exact le_trans (ih (fun β hβ => hb β (Nat.le_succ_of_le hβ)) α hle)
          (invDerivBound_mono hc_pos hc_le1 hM_ge1 (Nat.le_succ k))
      · cases α with
        | nil => simp at heq
        | cons μ α =>
            have hlen : α.length = k := Nat.succ.inj heq
            have hinv_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun w => (h w)⁻¹) V := hh.inv hne
            have hperm : (μ :: α).Perm (α ++ [μ]) := (List.perm_append_singleton μ α).symm
            rw [iterPderiv4_perm hOpen hinv_sm hperm hz, iterPderiv4_append]
            have hev : iterPderiv4 [μ] (fun w => (h w)⁻¹) =ᶠ[nhds z]
                fun w => -(pderiv4 μ h w * ((h w)⁻¹ * (h w)⁻¹)) := by
              filter_upwards [hOpen.mem_nhds hz] with w hw
              simpa [iterPderiv4] using pderiv4_inv_of_contDiffOn hOpen hh hne hw μ
            rw [iterPderiv4_congr_nhds α hev,
                iterPderiv4_neg hOpen ((contDiffOn_pderiv4_of_isOpen hOpen hh μ).mul (hinv_sm.mul hinv_sm)) α hz,
                abs_neg]
            have hih_k := ih (fun β hβ => hb β (Nat.le_succ_of_le hβ))
            have hAk_nn : 0 ≤ invDerivBound c_lo M_h k :=
              le_trans zero_le_one (one_le_invDerivBound hc_pos hc_le1 hM_ge1 k)
            have hsq_bd : ∀ β : List (Fin 4), β.length ≤ α.length →
                |iterPderiv4 β (fun w => (h w)⁻¹ * (h w)⁻¹) z| ≤
                  (2 : ℝ) ^ k * (invDerivBound c_lo M_h k) ^ 2 := by
              intro β hβ
              have hβ_k : β.length ≤ k := hlen ▸ hβ
              calc |iterPderiv4 β (fun w => (h w)⁻¹ * (h w)⁻¹) z|
                  ≤ (2 : ℝ) ^ β.length * invDerivBound c_lo M_h k * invDerivBound c_lo M_h k :=
                    abs_iterPderiv4_mul_le hOpen β hinv_sm hinv_sm hz hAk_nn hAk_nn
                      (fun γ hγ => hih_k γ (le_trans hγ hβ_k))
                      (fun γ hγ => hih_k γ (le_trans hγ hβ_k))
                _ ≤ (2 : ℝ) ^ k * invDerivBound c_lo M_h k * invDerivBound c_lo M_h k := by
                    have hpow : (2 : ℝ) ^ β.length ≤ (2 : ℝ) ^ k :=
                      pow_le_pow_right₀ (by norm_num) hβ_k
                    nlinarith [mul_nonneg hAk_nn hAk_nn]
                _ = (2 : ℝ) ^ k * (invDerivBound c_lo M_h k) ^ 2 := by ring
            have hdh_bd : ∀ β : List (Fin 4), β.length ≤ α.length →
                |iterPderiv4 β (pderiv4 μ h) z| ≤ M_h := by
              intro β hβ
              have hrw : iterPderiv4 β (pderiv4 μ h) z = iterPderiv4 (β ++ [μ]) h z := by
                rw [iterPderiv4_append]; rfl
              rw [hrw]
              exact hb (β ++ [μ]) (by simp [hlen ▸ hβ])
            calc |iterPderiv4 α (fun w => pderiv4 μ h w * ((h w)⁻¹ * (h w)⁻¹)) z|
                ≤ (2 : ℝ) ^ α.length * M_h * ((2 : ℝ) ^ k * (invDerivBound c_lo M_h k) ^ 2) :=
                  abs_iterPderiv4_mul_le hOpen α
                    (contDiffOn_pderiv4_of_isOpen hOpen hh μ) (hinv_sm.mul hinv_sm) hz
                    (by linarith) (by positivity) hdh_bd hsq_bd
              _ = invDerivBound c_lo M_h (k + 1) := by
                  rw [hlen]; dsimp [invDerivBound]
                  have h4 : (2 : ℝ) ^ k * (2 : ℝ) ^ k = (4 : ℝ) ^ k := by
                    rw [← mul_pow]; norm_num
                  calc (2 : ℝ) ^ k * M_h * ((2 : ℝ) ^ k * invDerivBound c_lo M_h k ^ 2)
                      = ((2 : ℝ) ^ k * (2 : ℝ) ^ k) * M_h * invDerivBound c_lo M_h k ^ 2 := by ring
                    _ = (4 : ℝ) ^ k * M_h * invDerivBound c_lo M_h k ^ 2 := by rw [h4]

/-- Pointwise bound on `iterPderiv4 α ((M w).det) z` for a smooth `4 × 4` matrix field `M` on `V`. -/
lemma abs_iterPderiv4_matrix4_det_le {V : Set Vec4} (hOpen : IsOpen V)
    (n : ℕ) {M : Vec4 → Matrix (Fin 4) (Fin 4) ℝ}
    (hM_sm : ∀ a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun w => M w a b) V)
    {z : Vec4} (hz : z ∈ V) {B : ℝ} (hB : 1 ≤ B)
    (hb : ∀ a b : Fin 4, ∀ β : List (Fin 4), β.length ≤ n →
      |iterPderiv4 β (fun w => M w a b) z| ≤ B) :
    ∀ α : List (Fin 4), α.length ≤ n →
      |iterPderiv4 α (fun w => (M w).det) z| ≤ 24 * (8 : ℝ) ^ n * B ^ 4 := by
  intro α hα
  have hB_nn : 0 ≤ B := le_trans zero_le_one hB
  have hdet_fn : (fun w => (M w).det) =
      fun w => ∑ σ : Equiv.Perm (Fin 4),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          (M w (σ 0) 0 * (M w (σ 1) 1 * (M w (σ 2) 2 * M w (σ 3) 3))) := by
    ext w
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul, Fin.prod_univ_four]
    ring
  rw [hdet_fn]
  have hterm_sm : ∀ σ : Equiv.Perm (Fin 4), ContDiffOn ℝ (⊤ : ℕ∞)
      (fun w => ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        (M w (σ 0) 0 * (M w (σ 1) 1 * (M w (σ 2) 2 * M w (σ 3) 3)))) V :=
    fun σ => contDiffOn_const.mul
      ((hM_sm (σ 0) 0).mul ((hM_sm (σ 1) 1).mul ((hM_sm (σ 2) 2).mul (hM_sm (σ 3) 3))))
  have hcard : ((univ : Finset (Equiv.Perm (Fin 4))).card : ℝ) = 24 := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    norm_num
  calc |iterPderiv4 α (fun w => ∑ σ : Equiv.Perm (Fin 4),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            (M w (σ 0) 0 * (M w (σ 1) 1 * (M w (σ 2) 2 * M w (σ 3) 3)))) z|
      ≤ ((univ : Finset (Equiv.Perm (Fin 4))).card : ℝ) * ((8 : ℝ) ^ n * B ^ 4) := by
        refine abs_iterPderiv4_sum_le univ hOpen α (fun σ _ => hterm_sm σ) hz
          fun σ _ => ?_
        rw [iterPderiv4_const_mul hOpen _
          ((hM_sm (σ 0) 0).mul ((hM_sm (σ 1) 1).mul ((hM_sm (σ 2) 2).mul (hM_sm (σ 3) 3)))) α hz,
          abs_mul]
        have hsign : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | hm1
          · rw [h1]; simp
          · rw [hm1]; simp
        rw [hsign, one_mul]
        have h23 : ∀ β : List (Fin 4), β.length ≤ α.length →
            |iterPderiv4 β (fun w => M w (σ 2) 2 * M w (σ 3) 3) z| ≤ (2 : ℝ) ^ n * B ^ 2 := by
          intro β hβ
          calc |iterPderiv4 β (fun w => M w (σ 2) 2 * M w (σ 3) 3) z|
              ≤ (2 : ℝ) ^ β.length * B * B :=
                abs_iterPderiv4_mul_le hOpen β (hM_sm (σ 2) 2) (hM_sm (σ 3) 3) hz hB_nn hB_nn
                  (fun γ hγ => hb _ _ γ (le_trans hγ (le_trans hβ hα)))
                  (fun γ hγ => hb _ _ γ (le_trans hγ (le_trans hβ hα)))
            _ ≤ (2 : ℝ) ^ n * B * B := by
                have hp : (2 : ℝ) ^ β.length ≤ (2 : ℝ) ^ n :=
                  pow_le_pow_right₀ (by norm_num) (le_trans hβ hα)
                nlinarith [mul_nonneg hB_nn hB_nn]
            _ = (2 : ℝ) ^ n * B ^ 2 := by ring
        have h123 : ∀ β : List (Fin 4), β.length ≤ α.length →
            |iterPderiv4 β (fun w => M w (σ 1) 1 * (M w (σ 2) 2 * M w (σ 3) 3)) z| ≤
              (4 : ℝ) ^ n * B ^ 3 := by
          intro β hβ
          calc |iterPderiv4 β (fun w => M w (σ 1) 1 * (M w (σ 2) 2 * M w (σ 3) 3)) z|
              ≤ (2 : ℝ) ^ β.length * B * ((2 : ℝ) ^ n * B ^ 2) :=
                abs_iterPderiv4_mul_le hOpen β (hM_sm (σ 1) 1)
                  ((hM_sm (σ 2) 2).mul (hM_sm (σ 3) 3)) hz hB_nn (by positivity)
                  (fun γ hγ => hb _ _ γ (le_trans hγ (le_trans hβ hα)))
                  (fun γ hγ => h23 γ (le_trans hγ hβ))
            _ ≤ (2 : ℝ) ^ n * B * ((2 : ℝ) ^ n * B ^ 2) := by
                have hp : (2 : ℝ) ^ β.length ≤ (2 : ℝ) ^ n :=
                  pow_le_pow_right₀ (by norm_num) (le_trans hβ hα)
                nlinarith [show 0 ≤ B * ((2 : ℝ) ^ n * B ^ 2) by positivity]
            _ = (4 : ℝ) ^ n * B ^ 3 := by
                have h4 : (2 : ℝ) ^ n * (2 : ℝ) ^ n = (4 : ℝ) ^ n := by
                  rw [← mul_pow]; norm_num
                calc (2 : ℝ) ^ n * B * ((2 : ℝ) ^ n * B ^ 2)
                    = ((2 : ℝ) ^ n * (2 : ℝ) ^ n) * B ^ 3 := by ring
                  _ = (4 : ℝ) ^ n * B ^ 3 := by rw [h4]
        calc |iterPderiv4 α (fun w => M w (σ 0) 0 * (M w (σ 1) 1 * (M w (σ 2) 2 * M w (σ 3) 3))) z|
            ≤ (2 : ℝ) ^ α.length * B * ((4 : ℝ) ^ n * B ^ 3) :=
              abs_iterPderiv4_mul_le hOpen α (hM_sm (σ 0) 0)
                ((hM_sm (σ 2) 2 |> fun _ => (hM_sm (σ 1) 1).mul ((hM_sm (σ 2) 2).mul (hM_sm (σ 3) 3)))) hz
                hB_nn (by positivity)
                (fun γ hγ => hb _ _ γ (le_trans hγ hα)) h123
          _ ≤ (2 : ℝ) ^ n * B * ((4 : ℝ) ^ n * B ^ 3) := by
              have hp : (2 : ℝ) ^ α.length ≤ (2 : ℝ) ^ n :=
                pow_le_pow_right₀ (by norm_num) hα
              nlinarith [show 0 ≤ B * ((4 : ℝ) ^ n * B ^ 3) by positivity]
          _ = (8 : ℝ) ^ n * B ^ 4 := by
              have h8 : (2 : ℝ) ^ n * (4 : ℝ) ^ n = (8 : ℝ) ^ n := by
                rw [← mul_pow]; norm_num
              calc (2 : ℝ) ^ n * B * ((4 : ℝ) ^ n * B ^ 3)
                  = ((2 : ℝ) ^ n * (4 : ℝ) ^ n) * B ^ 4 := by ring
                _ = (8 : ℝ) ^ n * B ^ 4 := by rw [h8]
    _ = 24 * (8 : ℝ) ^ n * B ^ 4 := by rw [hcard]; ring
/-- Pointwise bound on `iterPderiv4 α ((M w)⁻¹ a b) z` for a smooth invertible `4 × 4` matrix field
`M` on `V` with `0 < c_lo ≤ 1`, `c_lo ≤ |(M z).det|`, and `1 ≤ B`. -/
def matInvDerivBound (c_lo B : ℝ) (n : ℕ) : ℝ :=
  (2 : ℝ) ^ n * invDerivBound c_lo (24 * (8 : ℝ) ^ n * B ^ 4) n * (24 * (8 : ℝ) ^ n * B ^ 4)

lemma one_le_matInvDerivBound {c_lo B : ℝ} (hc_pos : 0 < c_lo) (hc_le1 : c_lo ≤ 1)
    (hB : 1 ≤ B) (n : ℕ) :
    1 ≤ matInvDerivBound c_lo B n := by
  dsimp [matInvDerivBound]
  have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have hdet_ge1 : (1 : ℝ) ≤ 24 * (8 : ℝ) ^ n * B ^ 4 := by
    have h8 : (1 : ℝ) ≤ (8 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    have hB4 : (1 : ℝ) ≤ B ^ 4 := one_le_pow₀ hB
    nlinarith [mul_le_mul h8 hB4 zero_le_one (by positivity)]
  have hinv_ge1 := one_le_invDerivBound hc_pos hc_le1 hdet_ge1 n
  calc (1 : ℝ) = 1 * 1 * 1 := by ring
    _ ≤ ((2 : ℝ) ^ n * invDerivBound c_lo (24 * (8 : ℝ) ^ n * B ^ 4) n) *
          (24 * (8 : ℝ) ^ n * B ^ 4) :=
        mul_le_mul (mul_le_mul h2 hinv_ge1 zero_le_one (by positivity)) hdet_ge1 zero_le_one (by positivity)
    _ = (2 : ℝ) ^ n * invDerivBound c_lo (24 * (8 : ℝ) ^ n * B ^ 4) n *
          (24 * (8 : ℝ) ^ n * B ^ 4) := by ring

lemma abs_iterPderiv4_matrix4_inv_le {V : Set Vec4} (hOpen : IsOpen V)
    (n : ℕ) {M : Vec4 → Matrix (Fin 4) (Fin 4) ℝ}
    (hM_sm : ∀ a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun w => M w a b) V)
    (hdet_ne : ∀ w ∈ V, (M w).det ≠ 0)
    {z : Vec4} (hz : z ∈ V) {c_lo B : ℝ}
    (hc_pos : 0 < c_lo) (hc_le1 : c_lo ≤ 1) (hc_bd : c_lo ≤ |(M z).det|) (hB : 1 ≤ B)
    (hb : ∀ a b : Fin 4, ∀ β : List (Fin 4), β.length ≤ n →
      |iterPderiv4 β (fun w => M w a b) z| ≤ B)
    (a b : Fin 4) :
    ∀ α : List (Fin 4), α.length ≤ n →
      |iterPderiv4 α (fun w => (M w)⁻¹ a b) z| ≤ matInvDerivBound c_lo B n := by
  let M_det : ℝ := 24 * (8 : ℝ) ^ n * B ^ 4
  have hMdet_ge1 : 1 ≤ M_det := by
    dsimp [M_det]
    have h8 : (1 : ℝ) ≤ (8 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    have hB4 : (1 : ℝ) ≤ B ^ 4 := one_le_pow₀ hB
    nlinarith [mul_le_mul h8 hB4 zero_le_one (by positivity)]
  have hdet_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun w => (M w).det) V := contDiffOn_matrix4_det hM_sm
  have hdet_bd : ∀ β : List (Fin 4), β.length ≤ n →
      |iterPderiv4 β (fun w => (M w).det) z| ≤ M_det :=
    abs_iterPderiv4_matrix4_det_le hOpen n hM_sm hz hB hb
  have hdet_inv_bd : ∀ β : List (Fin 4), β.length ≤ n →
      |iterPderiv4 β (fun w => ((M w).det)⁻¹) z| ≤ invDerivBound c_lo M_det n :=
    abs_iterPderiv4_inv_le hOpen n hdet_sm hdet_ne hz hc_pos hc_le1 hc_bd hMdet_ge1 hdet_bd
  let A_mat : Vec4 → Matrix (Fin 4) (Fin 4) ℝ := fun w => (M w).updateRow b (Pi.single a 1)
  have hA_sm : ∀ p q : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun w => A_mat w p q) V := by
    intro p q
    by_cases hp : p = b
    · subst hp
      have hfn : (fun w => A_mat w p q) = fun _ => (Pi.single a (1 : ℝ) : Fin 4 → ℝ) q := by
        ext w; simp [A_mat]
      rw [hfn]; exact contDiffOn_const
    · have hfn : (fun w => A_mat w p q) = fun w => M w p q := by
        ext w; simp [A_mat, hp]
      rw [hfn]; exact hM_sm p q
  have hA_bd : ∀ p q : Fin 4, ∀ β : List (Fin 4), β.length ≤ n →
      |iterPderiv4 β (fun w => A_mat w p q) z| ≤ B := by
    intro p q β hβ
    by_cases hp : p = b
    · subst hp
      have hfn : (fun w => A_mat w p q) = fun _ => (Pi.single a (1 : ℝ) : Fin 4 → ℝ) q := by
        ext w; simp [A_mat]
      rw [hfn, iterPderiv4_const]
      split_ifs
      · by_cases hqa : q = a
        · subst hqa; simp; linarith
        · simp [Pi.single_eq_of_ne hqa]; linarith
      · simp; linarith
    · have hfn : (fun w => A_mat w p q) = fun w => M w p q := by
        ext w; simp [A_mat, hp]
      rw [hfn]; exact hb p q β hβ
  have hadj_bd : ∀ β : List (Fin 4), β.length ≤ n →
      |iterPderiv4 β (fun w => (M w).adjugate a b) z| ≤ M_det := by
    intro β hβ
    have hfn : (fun w => (M w).adjugate a b) = fun w => (A_mat w).det := by
      ext w; rw [Matrix.adjugate_apply]
    rw [hfn]
    exact abs_iterPderiv4_matrix4_det_le hOpen n hA_sm hz hB hA_bd β hβ
  have hadj_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun w => (M w).adjugate a b) V := by
    have hfn : (fun w => (M w).adjugate a b) = fun w => (A_mat w).det := by
      ext w; rw [Matrix.adjugate_apply]
    rw [hfn]; exact contDiffOn_matrix4_det hA_sm
  intro α hα
  have hinv_fn : (fun w => (M w)⁻¹ a b) = fun w => ((M w).det)⁻¹ * (M w).adjugate a b := by
    ext w; rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
  rw [hinv_fn]
  have hinv_nn : 0 ≤ invDerivBound c_lo M_det n :=
    le_trans zero_le_one (one_le_invDerivBound hc_pos hc_le1 hMdet_ge1 n)
  calc |iterPderiv4 α (fun w => ((M w).det)⁻¹ * (M w).adjugate a b) z|
      ≤ (2 : ℝ) ^ α.length * invDerivBound c_lo M_det n * M_det :=
        abs_iterPderiv4_mul_le hOpen α (hdet_sm.inv hdet_ne) hadj_sm hz hinv_nn (by linarith)
          (fun β hβ => hdet_inv_bd β (le_trans hβ hα))
          (fun β hβ => hadj_bd β (le_trans hβ hα))
    _ ≤ (2 : ℝ) ^ n * invDerivBound c_lo M_det n * M_det := by
        have hp : (2 : ℝ) ^ α.length ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hα
        nlinarith [mul_nonneg hinv_nn (show 0 ≤ M_det by linarith)]
    _ = matInvDerivBound c_lo B n := rfl

/-- Universal intrinsic curvature & vector-derivative bound at a point `z ∈ V`:
given `0 < c_lo ≤ 1` with `c_lo ≤ |(g z).det|`, `1 ≤ B_g` bounding all `≤ 4`-th partial derivatives
of `g a b` at `z`, and `1 ≤ B_L` bounding all `≤ 2`-nd partial derivatives of `L̂ μ` at `z`, all
components of `g z`, `(g z)⁻¹`, `christoffel4 g z`, `riemann4 g z`,
`covDeriv13_4 g (riemann4 g) z`, `covDeriv14_4 g (covDeriv13_4 g (riemann4 g)) z`,
`covDerivVec10_4 g L̂ z`, and `covDeriv2Vec10_4 g L̂ z` are bounded by an explicit function
depending **only** on `(c_lo, B_g, B_L)`. -/
def intrinsicGeomBound (c_lo B_g B_L : ℝ) : ℝ :=
  let B_inv := matInvDerivBound c_lo B_g 3
  let B_gam := 4 * (8 * B_inv * (3 * B_g))
  let B_riem := 2 * B_gam + 4 * (8 * B_gam ^ 2)
  let B_cov1R := B_riem + 32 * B_gam * B_riem
  let B_cov2R := B_cov1R + 20 * B_gam * B_cov1R
  let B_cov1L := B_L + 4 * (2 * B_gam * B_L)
  let B_cov2L := B_cov1L + 8 * B_gam * B_cov1L
  B_g + B_inv + B_gam + B_riem + B_cov1R + B_cov2R + B_cov1L + B_cov2L

lemma intrinsic_curvature_and_vec_bounds_of_metric_iterPderiv4
    {V : Set Vec4} (hOpen : IsOpen V)
    {g : Sym2Field4} {L_hat : VecField4}
    (hg_sm : ∀ a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun w => g w a b) V)
    (hdet_ne : ∀ w ∈ V, (g w).det ≠ 0)
    (hL_sm : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun w => L_hat w μ) V)
    {z : Vec4} (hz : z ∈ V) {c_lo B_g B_L : ℝ}
    (hc_pos : 0 < c_lo) (hc_le1 : c_lo ≤ 1) (hc_bd : c_lo ≤ |(g z).det|)
    (hBg : 1 ≤ B_g) (hBL : 1 ≤ B_L)
    (hgb : ∀ a b : Fin 4, ∀ α : List (Fin 4), α.length ≤ 4 →
      |iterPderiv4 α (fun w => g w a b) z| ≤ B_g)
    (hLb : ∀ μ : Fin 4, ∀ α : List (Fin 4), α.length ≤ 2 →
      |iterPderiv4 α (fun w => L_hat w μ) z| ≤ B_L) :
    let C := intrinsicGeomBound c_lo B_g B_L
    (∀ a b : Fin 4, |g z a b| ≤ C ∧ |(g z)⁻¹ a b| ≤ C) ∧
    (∀ a b : Fin 4, ∀ α : List (Fin 4), α.length ≤ 3 →
      |iterPderiv4 α (fun w => (g w)⁻¹ a b) z| ≤ C) ∧
    (∀ s a b : Fin 4, |christoffel4 g z s a b| ≤ C) ∧
    (∀ s a b : Fin 4, ∀ α : List (Fin 4), α.length ≤ 3 →
      |iterPderiv4 α (fun w => christoffel4 g w s a b) z| ≤ C) ∧
    (∀ s r m n : Fin 4, |riemann4 g z s r m n| ≤ C) ∧
    (∀ a s r m n : Fin 4, |covDeriv13_4 g (riemann4 g) z a s r m n| ≤ C) ∧
    (∀ b a s r m n : Fin 4, |covDeriv14_4 g (covDeriv13_4 g (riemann4 g)) z b a s r m n| ≤ C) ∧
    (∀ a μ : Fin 4, |covDerivVec10_4 g L_hat z a μ| ≤ C) ∧
    (∀ b a μ : Fin 4, |covDeriv2Vec10_4 g L_hat z b a μ| ≤ C) := by
  let B_inv := matInvDerivBound c_lo B_g 3
  let B_gam := 4 * (8 * B_inv * (3 * B_g))
  let B_riem := 2 * B_gam + 4 * (8 * B_gam ^ 2)
  let B_cov1R := B_riem + 32 * B_gam * B_riem
  let B_cov2R := B_cov1R + 20 * B_gam * B_cov1R
  let B_cov1L := B_L + 4 * (2 * B_gam * B_L)
  let B_cov2L := B_cov1L + 8 * B_gam * B_cov1L
  have hBinv_ge1 : 1 ≤ B_inv := one_le_matInvDerivBound hc_pos hc_le1 hBg 3
  have hBgam_nn : 0 ≤ B_gam := by dsimp [B_gam]; positivity
  have hBriem_nn : 0 ≤ B_riem := by dsimp [B_riem]; positivity
  have hBcov1R_nn : 0 ≤ B_cov1R := by dsimp [B_cov1R]; positivity
  have hBcov2R_nn : 0 ≤ B_cov2R := by dsimp [B_cov2R]; positivity
  have hBcov1L_nn : 0 ≤ B_cov1L := by dsimp [B_cov1L]; positivity
  have hBcov2L_nn : 0 ≤ B_cov2L := by dsimp [B_cov2L]; positivity
  have hginv_sm : ∀ a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun w => (g w)⁻¹ a b) V :=
    fun a b => contDiffOn_matrix4_inv hg_sm hdet_ne a b
  have hginv_bd : ∀ a b : Fin 4, ∀ α : List (Fin 4), α.length ≤ 3 →
      |iterPderiv4 α (fun w => (g w)⁻¹ a b) z| ≤ B_inv := fun a b =>
    abs_iterPderiv4_matrix4_inv_le hOpen 3 hg_sm hdet_ne hz hc_pos hc_le1 hc_bd hBg
      (fun p q β hβ => hgb p q β (le_trans hβ (by norm_num))) a b
  -- 1. Christoffel derivatives up to order 3
  have hgam_sm : ∀ s a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun w => christoffel4 g w s a b) V :=
    fun s a b => contDiffOn_christoffel4 hOpen hg_sm hdet_ne s a b
  have hgam_bd : ∀ s a b : Fin 4, ∀ α : List (Fin 4), α.length ≤ 3 →
      |iterPderiv4 α (fun w => christoffel4 g w s a b) z| ≤ B_gam := by
    intro s a b α hα
    have hfn : (fun w => christoffel4 g w s a b) = fun w =>
        ∑ d : Fin 4, (1 / 2 : ℝ) * ((g w)⁻¹ s d *
          (pderiv4 a (fun u => g u b d) w + pderiv4 b (fun u => g u a d) w -
           pderiv4 d (fun u => g u a b) w)) := by
      ext w; unfold christoffel4; rw [Finset.mul_sum]
    rw [hfn]
    have hbr_sm : ∀ d : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞)
        (fun w => pderiv4 a (fun u => g u b d) w + pderiv4 b (fun u => g u a d) w -
          pderiv4 d (fun u => g u a b) w) V := fun d =>
      ((contDiffOn_pderiv4_of_isOpen hOpen (hg_sm b d) a).add
        (contDiffOn_pderiv4_of_isOpen hOpen (hg_sm a d) b)).sub
        (contDiffOn_pderiv4_of_isOpen hOpen (hg_sm a b) d)
    have hbr_bd : ∀ d : Fin 4, ∀ β : List (Fin 4), β.length ≤ 3 →
        |iterPderiv4 β (fun w => pderiv4 a (fun u => g u b d) w + pderiv4 b (fun u => g u a d) w -
          pderiv4 d (fun u => g u a b) w) z| ≤ 3 * B_g := by
      intro d β hβ
      rw [iterPderiv4_sub hOpen
            ((contDiffOn_pderiv4_of_isOpen hOpen (hg_sm b d) a).add
              (contDiffOn_pderiv4_of_isOpen hOpen (hg_sm a d) b))
            (contDiffOn_pderiv4_of_isOpen hOpen (hg_sm a b) d) β hz,
          iterPderiv4_add hOpen
            (contDiffOn_pderiv4_of_isOpen hOpen (hg_sm b d) a)
            (contDiffOn_pderiv4_of_isOpen hOpen (hg_sm a d) b) β hz]
      have hp1 : |iterPderiv4 β (pderiv4 a (fun u => g u b d)) z| ≤ B_g := by
        have hrw : iterPderiv4 β (pderiv4 a (fun u => g u b d)) z =
            iterPderiv4 (β ++ [a]) (fun u => g u b d) z := by rw [iterPderiv4_append]; rfl
        rw [hrw]; exact hgb b d (β ++ [a]) (by simp; omega)
      have hp2 : |iterPderiv4 β (pderiv4 b (fun u => g u a d)) z| ≤ B_g := by
        have hrw : iterPderiv4 β (pderiv4 b (fun u => g u a d)) z =
            iterPderiv4 (β ++ [b]) (fun u => g u a d) z := by rw [iterPderiv4_append]; rfl
        rw [hrw]; exact hgb a d (β ++ [b]) (by simp; omega)
      have hp3 : |iterPderiv4 β (pderiv4 d (fun u => g u a b)) z| ≤ B_g := by
        have hrw : iterPderiv4 β (pderiv4 d (fun u => g u a b)) z =
            iterPderiv4 (β ++ [d]) (fun u => g u a b) z := by rw [iterPderiv4_append]; rfl
        rw [hrw]; exact hgb a b (β ++ [d]) (by simp; omega)
      have htri1 := abs_sub (iterPderiv4 β (pderiv4 a (fun u => g u b d)) z +
        iterPderiv4 β (pderiv4 b (fun u => g u a d)) z)
        (iterPderiv4 β (pderiv4 d (fun u => g u a b)) z)
      have htri2 := abs_add_le (iterPderiv4 β (pderiv4 a (fun u => g u b d)) z)
        (iterPderiv4 β (pderiv4 b (fun u => g u a d)) z)
      linarith
    calc |iterPderiv4 α (fun w => ∑ d : Fin 4, (1 / 2 : ℝ) * ((g w)⁻¹ s d *
            (pderiv4 a (fun u => g u b d) w + pderiv4 b (fun u => g u a d) w -
             pderiv4 d (fun u => g u a b) w))) z|
        ≤ ((univ : Finset (Fin 4)).card : ℝ) * (8 * B_inv * (3 * B_g)) := by
          refine abs_iterPderiv4_sum_le univ hOpen α
            (fun d _ => contDiffOn_const.mul ((hginv_sm s d).mul (hbr_sm d))) hz fun d _ => ?_
          rw [iterPderiv4_const_mul hOpen (1 / 2) ((hginv_sm s d).mul (hbr_sm d)) α hz, abs_mul]
          have hmul := abs_iterPderiv4_mul_le hOpen α (hginv_sm s d) (hbr_sm d) hz
            (by linarith) (by linarith)
            (fun β hβ => hginv_bd s d β (le_trans hβ hα))
            (fun β hβ => hbr_bd d β (le_trans hβ hα))
          have hp : (2 : ℝ) ^ α.length ≤ 8 := by
            calc (2 : ℝ) ^ α.length ≤ (2 : ℝ) ^ 3 := pow_le_pow_right₀ (by norm_num) hα
              _ = 8 := by norm_num
          have hhalf : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
          rw [hhalf]
          nlinarith [mul_nonneg (show 0 ≤ B_inv by linarith) (show 0 ≤ 3 * B_g by linarith)]
      _ = B_gam := by simp [B_gam]
  -- 2. Riemann derivatives up to order 2
  have hriem_sm : ∀ s r m n : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun w => riemann4 g w s r m n) V := by
    intro s r m n; unfold riemann4
    exact ((contDiffOn_pderiv4_of_isOpen hOpen (hgam_sm s n r) m).sub
      (contDiffOn_pderiv4_of_isOpen hOpen (hgam_sm s m r) n)).add
      (ContDiffOn.sum fun l _ => ((hgam_sm s m l).mul (hgam_sm l n r)).sub
        ((hgam_sm s n l).mul (hgam_sm l m r)))
  have hriem_bd : ∀ s r m n : Fin 4, ∀ α : List (Fin 4), α.length ≤ 2 →
      |iterPderiv4 α (fun w => riemann4 g w s r m n) z| ≤ B_riem := by
    intro s r m n α hα
    have hfn : (fun w => riemann4 g w s r m n) = fun w =>
        (pderiv4 m (fun u => christoffel4 g u s n r) w -
         pderiv4 n (fun u => christoffel4 g u s m r) w) +
        ∑ l : Fin 4, (christoffel4 g w s m l * christoffel4 g w l n r -
          christoffel4 g w s n l * christoffel4 g w l m r) := rfl
    rw [hfn, iterPderiv4_add hOpen
          ((contDiffOn_pderiv4_of_isOpen hOpen (hgam_sm s n r) m).sub
            (contDiffOn_pderiv4_of_isOpen hOpen (hgam_sm s m r) n))
          (ContDiffOn.sum fun l _ => ((hgam_sm s m l).mul (hgam_sm l n r)).sub
            ((hgam_sm s n l).mul (hgam_sm l m r))) α hz,
        iterPderiv4_sub hOpen
          (contDiffOn_pderiv4_of_isOpen hOpen (hgam_sm s n r) m)
          (contDiffOn_pderiv4_of_isOpen hOpen (hgam_sm s m r) n) α hz]
    have hd1 : |iterPderiv4 α (pderiv4 m (fun u => christoffel4 g u s n r)) z| ≤ B_gam := by
      have hrw : iterPderiv4 α (pderiv4 m (fun u => christoffel4 g u s n r)) z =
          iterPderiv4 (α ++ [m]) (fun u => christoffel4 g u s n r) z := by rw [iterPderiv4_append]; rfl
      rw [hrw]; exact hgam_bd s n r (α ++ [m]) (by simp; omega)
    have hd2 : |iterPderiv4 α (pderiv4 n (fun u => christoffel4 g u s m r)) z| ≤ B_gam := by
      have hrw : iterPderiv4 α (pderiv4 n (fun u => christoffel4 g u s m r)) z =
          iterPderiv4 (α ++ [n]) (fun u => christoffel4 g u s m r) z := by rw [iterPderiv4_append]; rfl
      rw [hrw]; exact hgam_bd s m r (α ++ [n]) (by simp; omega)
    have hsum : |iterPderiv4 α (fun w => ∑ l : Fin 4,
          (christoffel4 g w s m l * christoffel4 g w l n r -
           christoffel4 g w s n l * christoffel4 g w l m r)) z| ≤ 4 * (8 * B_gam ^ 2) := by
      calc |iterPderiv4 α (fun w => ∑ l : Fin 4,
              (christoffel4 g w s m l * christoffel4 g w l n r -
               christoffel4 g w s n l * christoffel4 g w l m r)) z|
          ≤ ((univ : Finset (Fin 4)).card : ℝ) * (8 * B_gam ^ 2) := by
            refine abs_iterPderiv4_sum_le univ hOpen α
              (fun l _ => ((hgam_sm s m l).mul (hgam_sm l n r)).sub
                ((hgam_sm s n l).mul (hgam_sm l m r))) hz fun l _ => ?_
            rw [iterPderiv4_sub hOpen ((hgam_sm s m l).mul (hgam_sm l n r))
                  ((hgam_sm s n l).mul (hgam_sm l m r)) α hz]
            have hm1 := abs_iterPderiv4_mul_le hOpen α (hgam_sm s m l) (hgam_sm l n r) hz
              hBgam_nn hBgam_nn
              (fun β hβ => hgam_bd _ _ _ β (le_trans hβ (le_trans hα (by norm_num))))
              (fun β hβ => hgam_bd _ _ _ β (le_trans hβ (le_trans hα (by norm_num))))
            have hm2 := abs_iterPderiv4_mul_le hOpen α (hgam_sm s n l) (hgam_sm l m r) hz
              hBgam_nn hBgam_nn
              (fun β hβ => hgam_bd _ _ _ β (le_trans hβ (le_trans hα (by norm_num))))
              (fun β hβ => hgam_bd _ _ _ β (le_trans hβ (le_trans hα (by norm_num))))
            have hp : (2 : ℝ) ^ α.length ≤ 4 := by
              calc (2 : ℝ) ^ α.length ≤ (2 : ℝ) ^ 2 := pow_le_pow_right₀ (by norm_num) hα
                _ = 4 := by norm_num
            have htri := abs_sub (iterPderiv4 α (fun w => christoffel4 g w s m l * christoffel4 g w l n r) z)
              (iterPderiv4 α (fun w => christoffel4 g w s n l * christoffel4 g w l m r) z)
            nlinarith [sq_nonneg B_gam]
        _ = 4 * (8 * B_gam ^ 2) := by simp
    have htri1 := abs_add_le
      (iterPderiv4 α (pderiv4 m (fun u => christoffel4 g u s n r)) z -
       iterPderiv4 α (pderiv4 n (fun u => christoffel4 g u s m r)) z)
      (iterPderiv4 α (fun w => ∑ l : Fin 4,
        (christoffel4 g w s m l * christoffel4 g w l n r -
         christoffel4 g w s n l * christoffel4 g w l m r)) z)
    have htri2 := abs_sub
      (iterPderiv4 α (pderiv4 m (fun u => christoffel4 g u s n r)) z)
      (iterPderiv4 α (pderiv4 n (fun u => christoffel4 g u s m r)) z)
    dsimp [B_riem]; linarith
  -- 3. covDeriv13_4 (riemann4 g) up to order 1, and covDeriv14_4 at order 0
  have hcov1R_sm : ∀ a s r m n : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun w => covDeriv13_4 g (riemann4 g) w a s r m n) V := by
    intro a s r m n; unfold covDeriv13_4
    exact ((((contDiffOn_pderiv4_of_isOpen hOpen (hriem_sm s r m n) a).add
      (ContDiffOn.sum fun l _ => (hgam_sm s a l).mul (hriem_sm l r m n))).sub
      (ContDiffOn.sum fun l _ => (hgam_sm l a r).mul (hriem_sm s l m n))).sub
      (ContDiffOn.sum fun l _ => (hgam_sm l a m).mul (hriem_sm s r l n))).sub
      (ContDiffOn.sum fun l _ => (hgam_sm l a n).mul (hriem_sm s r m l))
  have hcov1R_bd : ∀ a s r m n : Fin 4, ∀ α : List (Fin 4), α.length ≤ 1 →
      |iterPderiv4 α (fun w => covDeriv13_4 g (riemann4 g) w a s r m n) z| ≤
        B_riem + 32 * B_gam * B_riem := by
    intro a s r m n α hα
    have hp_gamR : ∀ (f_g f_R : Fin 4 → Vec4 → ℝ),
        (∀ l, ContDiffOn ℝ (⊤ : ℕ∞) (f_g l) V) →
        (∀ l, ContDiffOn ℝ (⊤ : ℕ∞) (f_R l) V) →
        (∀ l, ∀ β : List (Fin 4), β.length ≤ 1 → |iterPderiv4 β (f_g l) z| ≤ B_gam) →
        (∀ l, ∀ β : List (Fin 4), β.length ≤ 1 → |iterPderiv4 β (f_R l) z| ≤ B_riem) →
        |iterPderiv4 α (fun w => ∑ l : Fin 4, f_g l w * f_R l w) z| ≤ 8 * B_gam * B_riem := by
      intro f_g f_R hfg_sm hfR_sm hfg_b hfR_b
      calc |iterPderiv4 α (fun w => ∑ l : Fin 4, f_g l w * f_R l w) z|
          ≤ ((univ : Finset (Fin 4)).card : ℝ) * (2 * B_gam * B_riem) := by
            refine abs_iterPderiv4_sum_le univ hOpen α
              (fun l _ => (hfg_sm l).mul (hfR_sm l)) hz fun l _ => ?_
            have hm := abs_iterPderiv4_mul_le hOpen α (hfg_sm l) (hfR_sm l) hz hBgam_nn hBriem_nn
              (fun β hβ => hfg_b l β (le_trans hβ hα))
              (fun β hβ => hfR_b l β (le_trans hβ hα))
            have hp : (2 : ℝ) ^ α.length ≤ 2 := by
              calc (2 : ℝ) ^ α.length ≤ (2 : ℝ) ^ 1 := pow_le_pow_right₀ (by norm_num) hα
                _ = 2 := by norm_num
            nlinarith [mul_nonneg hBgam_nn hBriem_nn]
        _ = 8 * B_gam * B_riem := by simp; ring
    have hfn : (fun w => covDeriv13_4 g (riemann4 g) w a s r m n) = fun w =>
        pderiv4 a (fun u => riemann4 g u s r m n) w +
        ((∑ l : Fin 4, christoffel4 g w s a l * riemann4 g w l r m n) -
         (∑ l : Fin 4, christoffel4 g w l a r * riemann4 g w s l m n) -
         (∑ l : Fin 4, christoffel4 g w l a m * riemann4 g w s r l n) -
         (∑ l : Fin 4, christoffel4 g w l a n * riemann4 g w s r m l)) := by
      ext w; unfold covDeriv13_4; ring
    have hs1_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun w => ∑ l : Fin 4, christoffel4 g w s a l * riemann4 g w l r m n) V :=
      ContDiffOn.sum fun l _ => (hgam_sm s a l).mul (hriem_sm l r m n)
    have hs2_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun w => ∑ l : Fin 4, christoffel4 g w l a r * riemann4 g w s l m n) V :=
      ContDiffOn.sum fun l _ => (hgam_sm l a r).mul (hriem_sm s l m n)
    have hs3_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun w => ∑ l : Fin 4, christoffel4 g w l a m * riemann4 g w s r l n) V :=
      ContDiffOn.sum fun l _ => (hgam_sm l a m).mul (hriem_sm s r l n)
    have hs4_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun w => ∑ l : Fin 4, christoffel4 g w l a n * riemann4 g w s r m l) V :=
      ContDiffOn.sum fun l _ => (hgam_sm l a n).mul (hriem_sm s r m l)
    rw [hfn, iterPderiv4_add hOpen (contDiffOn_pderiv4_of_isOpen hOpen (hriem_sm s r m n) a)
          (((hs1_sm.sub hs2_sm).sub hs3_sm).sub hs4_sm) α hz,
        iterPderiv4_sub hOpen ((hs1_sm.sub hs2_sm).sub hs3_sm) hs4_sm α hz,
        iterPderiv4_sub hOpen (hs1_sm.sub hs2_sm) hs3_sm α hz,
        iterPderiv4_sub hOpen hs1_sm hs2_sm α hz]
    have hd0 : |iterPderiv4 α (pderiv4 a (fun u => riemann4 g u s r m n)) z| ≤ B_riem := by
      have hrw : iterPderiv4 α (pderiv4 a (fun u => riemann4 g u s r m n)) z =
          iterPderiv4 (α ++ [a]) (fun u => riemann4 g u s r m n) z := by rw [iterPderiv4_append]; rfl
      rw [hrw]; exact hriem_bd s r m n (α ++ [a]) (by simp; omega)
    have hb1 := hp_gamR _ _ (fun l => hgam_sm s a l) (fun l => hriem_sm l r m n)
      (fun l β hβ => hgam_bd _ _ _ β (le_trans hβ (by norm_num)))
      (fun l β hβ => hriem_bd _ _ _ _ β (le_trans hβ (by norm_num)))
    have hb2 := hp_gamR _ _ (fun l => hgam_sm l a r) (fun l => hriem_sm s l m n)
      (fun l β hβ => hgam_bd _ _ _ β (le_trans hβ (by norm_num)))
      (fun l β hβ => hriem_bd _ _ _ _ β (le_trans hβ (by norm_num)))
    have hb3 := hp_gamR _ _ (fun l => hgam_sm l a m) (fun l => hriem_sm s r l n)
      (fun l β hβ => hgam_bd _ _ _ β (le_trans hβ (by norm_num)))
      (fun l β hβ => hriem_bd _ _ _ _ β (le_trans hβ (by norm_num)))
    have hb4 := hp_gamR _ _ (fun l => hgam_sm l a n) (fun l => hriem_sm s r m l)
      (fun l β hβ => hgam_bd _ _ _ β (le_trans hβ (by norm_num)))
      (fun l β hβ => hriem_bd _ _ _ _ β (le_trans hβ (by norm_num)))
    set v0 := iterPderiv4 α (pderiv4 a (fun u => riemann4 g u s r m n)) z
    set v1 := iterPderiv4 α (fun w => ∑ l : Fin 4, christoffel4 g w s a l * riemann4 g w l r m n) z
    set v2 := iterPderiv4 α (fun w => ∑ l : Fin 4, christoffel4 g w l a r * riemann4 g w s l m n) z
    set v3 := iterPderiv4 α (fun w => ∑ l : Fin 4, christoffel4 g w l a m * riemann4 g w s r l n) z
    set v4 := iterPderiv4 α (fun w => ∑ l : Fin 4, christoffel4 g w l a n * riemann4 g w s r m l) z
    have ht1 := abs_add_le v0 (v1 - v2 - v3 - v4)
    have ht2 := abs_sub (v1 - v2 - v3) v4
    have ht3 := abs_sub (v1 - v2) v3
    have ht4 := abs_sub v1 v2
    linarith
  have hcov2R_bd : ∀ b a s r m n : Fin 4,
      |covDeriv14_4 g (covDeriv13_4 g (riemann4 g)) z b a s r m n| ≤ B_cov2R := by
    intro b a s r m n
    unfold covDeriv14_4
    have hd0 : |pderiv4 b (fun w => covDeriv13_4 g (riemann4 g) w a s r m n) z| ≤ B_cov1R :=
      hcov1R_bd a s r m n [b] (by simp)
    have hsum4 : ∀ (f1 f2 : Fin 4 → ℝ),
        (∀ l, |f1 l| ≤ B_gam) → (∀ l, |f2 l| ≤ B_cov1R) →
        |∑ l : Fin 4, f1 l * f2 l| ≤ 4 * B_gam * B_cov1R := by
      intro f1 f2 hf1 hf2
      calc |∑ l : Fin 4, f1 l * f2 l|
          ≤ ∑ l : Fin 4, |f1 l * f2 l| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _l : Fin 4, (B_gam * B_cov1R) := Finset.sum_le_sum fun l _ => by
            rw [abs_mul]; exact mul_le_mul (hf1 l) (hf2 l) (abs_nonneg _) hBgam_nn
        _ = 4 * B_gam * B_cov1R := by simp; ring
    have hg0 : ∀ p q k : Fin 4, |christoffel4 g z p q k| ≤ B_gam :=
      fun p q k => hgam_bd p q k [] (by simp)
    have hc0 : ∀ p q k i j : Fin 4, |covDeriv13_4 g (riemann4 g) z p q k i j| ≤ B_cov1R :=
      fun p q k i j => hcov1R_bd p q k i j [] (by simp)
    have hs1 := hsum4 _ _ (fun l => hg0 s b l) (fun l => hc0 a l r m n)
    have hs2 := hsum4 _ _ (fun l => hg0 l b a) (fun l => hc0 l s r m n)
    have hs3 := hsum4 _ _ (fun l => hg0 l b r) (fun l => hc0 a s l m n)
    have hs4 := hsum4 _ _ (fun l => hg0 l b m) (fun l => hc0 a s r l n)
    have hs5 := hsum4 _ _ (fun l => hg0 l b n) (fun l => hc0 a s r m l)
    set u0 := pderiv4 b (fun w => covDeriv13_4 g (riemann4 g) w a s r m n) z
    set u1 := ∑ l : Fin 4, christoffel4 g z s b l * covDeriv13_4 g (riemann4 g) z a l r m n
    set u2 := ∑ l : Fin 4, christoffel4 g z l b a * covDeriv13_4 g (riemann4 g) z l s r m n
    set u3 := ∑ l : Fin 4, christoffel4 g z l b r * covDeriv13_4 g (riemann4 g) z a s l m n
    set u4 := ∑ l : Fin 4, christoffel4 g z l b m * covDeriv13_4 g (riemann4 g) z a s r l n
    set u5 := ∑ l : Fin 4, christoffel4 g z l b n * covDeriv13_4 g (riemann4 g) z a s r m l
    have ht1 := abs_sub (u0 + u1 - u2 - u3 - u4) u5
    have ht2 := abs_sub (u0 + u1 - u2 - u3) u4
    have ht3 := abs_sub (u0 + u1 - u2) u3
    have ht4 := abs_sub (u0 + u1) u2
    have ht5 := abs_add_le u0 u1
    dsimp [B_cov2R]; linarith
  -- 4. covDerivVec10_4 up to order 1 and covDeriv2Vec10_4 at order 0
  have hcov1L_bd : ∀ a μ : Fin 4, ∀ α : List (Fin 4), α.length ≤ 1 →
      |iterPderiv4 α (fun w => covDerivVec10_4 g L_hat w a μ) z| ≤ B_cov1L := by
    intro a μ α hα
    have hfn : (fun w => covDerivVec10_4 g L_hat w a μ) = fun w =>
        pderiv4 a (fun u => L_hat u μ) w + ∑ l : Fin 4, christoffel4 g w μ a l * L_hat w l := rfl
    rw [hfn, iterPderiv4_add hOpen (contDiffOn_pderiv4_of_isOpen hOpen (hL_sm μ) a)
          (ContDiffOn.sum fun l _ => (hgam_sm μ a l).mul (hL_sm l)) α hz]
    have hd0 : |iterPderiv4 α (pderiv4 a (fun u => L_hat u μ)) z| ≤ B_L := by
      have hrw : iterPderiv4 α (pderiv4 a (fun u => L_hat u μ)) z =
          iterPderiv4 (α ++ [a]) (fun u => L_hat u μ) z := by rw [iterPderiv4_append]; rfl
      rw [hrw]; exact hLb μ (α ++ [a]) (by simp; omega)
    have hsum : |iterPderiv4 α (fun w => ∑ l : Fin 4, christoffel4 g w μ a l * L_hat w l) z| ≤
        4 * (2 * B_gam * B_L) := by
      calc |iterPderiv4 α (fun w => ∑ l : Fin 4, christoffel4 g w μ a l * L_hat w l) z|
          ≤ ((univ : Finset (Fin 4)).card : ℝ) * (2 * B_gam * B_L) := by
            refine abs_iterPderiv4_sum_le univ hOpen α
              (fun l _ => (hgam_sm μ a l).mul (hL_sm l)) hz fun l _ => ?_
            have hm := abs_iterPderiv4_mul_le hOpen α (hgam_sm μ a l) (hL_sm l) hz hBgam_nn (by linarith)
              (fun β hβ => hgam_bd _ _ _ β (le_trans hβ (le_trans hα (by norm_num))))
              (fun β hβ => hLb l β (le_trans hβ (le_trans hα (by norm_num))))
            have hp : (2 : ℝ) ^ α.length ≤ 2 := by
              calc (2 : ℝ) ^ α.length ≤ (2 : ℝ) ^ 1 := pow_le_pow_right₀ (by norm_num) hα
                _ = 2 := by norm_num
            nlinarith [mul_nonneg hBgam_nn (show 0 ≤ B_L by linarith)]
        _ = 4 * (2 * B_gam * B_L) := by simp
    have htri := abs_add_le (iterPderiv4 α (pderiv4 a (fun u => L_hat u μ)) z)
      (iterPderiv4 α (fun w => ∑ l : Fin 4, christoffel4 g w μ a l * L_hat w l) z)
    dsimp [B_cov1L]; linarith
  have hcov2L_bd : ∀ b a μ : Fin 4, |covDeriv2Vec10_4 g L_hat z b a μ| ≤ B_cov2L := by
    intro b a μ
    unfold covDeriv2Vec10_4 covDeriv11_4
    have hd0 : |pderiv4 b (fun w => covDerivVec10_4 g L_hat w a μ) z| ≤ B_cov1L :=
      hcov1L_bd a μ [b] (by simp)
    have hsum4 : ∀ (f1 f2 : Fin 4 → ℝ),
        (∀ l, |f1 l| ≤ B_gam) → (∀ l, |f2 l| ≤ B_cov1L) →
        |∑ l : Fin 4, f1 l * f2 l| ≤ 4 * B_gam * B_cov1L := by
      intro f1 f2 hf1 hf2
      calc |∑ l : Fin 4, f1 l * f2 l|
          ≤ ∑ l : Fin 4, |f1 l * f2 l| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _l : Fin 4, (B_gam * B_cov1L) := Finset.sum_le_sum fun l _ => by
            rw [abs_mul]; exact mul_le_mul (hf1 l) (hf2 l) (abs_nonneg _) hBgam_nn
        _ = 4 * B_gam * B_cov1L := by simp; ring
    have hs1 : |∑ l : Fin 4, christoffel4 g z μ b l * covDerivVec10_4 g L_hat z a l| ≤
        4 * B_gam * B_cov1L :=
      hsum4 _ _ (fun l => by simpa [iterPderiv4] using hgam_bd μ b l [] (by simp))
        (fun l => by simpa [iterPderiv4] using hcov1L_bd a l [] (by simp))
    have hs2 : |∑ l : Fin 4, christoffel4 g z l b a * covDerivVec10_4 g L_hat z l μ| ≤
        4 * B_gam * B_cov1L :=
      hsum4 _ _ (fun l => by simpa [iterPderiv4] using hgam_bd l b a [] (by simp))
        (fun l => by simpa [iterPderiv4] using hcov1L_bd l μ [] (by simp))
    set w0 := pderiv4 b (fun w => covDerivVec10_4 g L_hat w a μ) z
    set w1 := ∑ l : Fin 4, christoffel4 g z μ b l * covDerivVec10_4 g L_hat z a l
    set w2 := ∑ l : Fin 4, christoffel4 g z l b a * covDerivVec10_4 g L_hat z l μ
    have ht1 := abs_sub (w0 + w1) w2
    have ht2 := abs_add_le w0 w1
    dsimp [B_cov2L]; linarith
  intro C
  have hC_def : C = B_g + B_inv + B_gam + B_riem + B_cov1R + B_cov2R + B_cov1L + B_cov2L := rfl
  refine ⟨fun a b => ⟨?_, ?_⟩, fun a b α hα => ?_, fun s a b => ?_, fun s a b α hα => ?_,
    fun s r m n => ?_, fun a s r m n => ?_, fun b a s r m n => ?_,
    fun a μ => ?_, fun b a μ => ?_⟩
  · have h := hgb a b [] (by simp); dsimp [iterPderiv4] at h; linarith
  · have h := hginv_bd a b [] (by simp); dsimp [iterPderiv4] at h; linarith
  · have h := hginv_bd a b α hα; linarith
  · have h := hgam_bd s a b [] (by simp); dsimp [iterPderiv4] at h; linarith
  · have h := hgam_bd s a b α hα; linarith
  · have h := hriem_bd s r m n [] (by simp); dsimp [iterPderiv4] at h; linarith
  · have h := hcov1R_bd a s r m n [] (by simp); dsimp [iterPderiv4] at h; dsimp [B_cov1R] at hC_def; linarith
  · have h := hcov2R_bd b a s r m n; linarith
  · have h := hcov1L_bd a μ [] (by simp); dsimp [iterPderiv4] at h; linarith
  · have h := hcov2L_bd b a μ; linarith

/-! ### Part 2: Two-Point Vanishing Covariant Derivative of `jacobianMat4` and Forward Tensor Pullback Identities -/

lemma pderiv4_comp_vec4 {V : Set Vec4} (hOpenV : IsOpen V)
    {Ξ : Vec4 → Vec4} (hΞ : ContDiffOn ℝ (⊤ : ℕ∞) Ξ V)
    {F : Vec4 → ℝ} {z : Vec4} (hz : z ∈ V)
    (hFd : DifferentiableAt ℝ F (Ξ z)) (a : Fin 4) :
    pderiv4 a (fun w => F (Ξ w)) z =
      ∑ μ : Fin 4, jacobianMat4 Ξ z μ a * pderiv4 μ F (Ξ z) := by
  have hΞd : DifferentiableAt ℝ Ξ z := (hΞ.contDiffAt (hOpenV.mem_nhds hz)).differentiableAt (by simp)
  unfold pderiv4 jacobianMat4
  rw [show (fun w => F (Ξ w)) = F ∘ Ξ from rfl, fderiv_comp z hFd hΞd, ContinuousLinearMap.comp_apply]
  have hv := vec4_eq_sum_basis (fderiv ℝ Ξ z (basisVec4 a))
  conv_lhs => rw [hv]
  rw [map_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [map_smul, smul_eq_mul]
  have hproj : (fderiv ℝ Ξ z (basisVec4 a)) μ =
      fderiv ℝ (fun w => Ξ w μ) z (basisVec4 a) := by
    let pr : Vec4 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) μ
    have hc : HasFDerivAt (fun w => pr (Ξ w)) (pr.comp (fderiv ℝ Ξ z)) z :=
      pr.hasFDerivAt.comp z hΞd.hasFDerivAt
    change pr (fderiv ℝ Ξ z (basisVec4 a)) = fderiv ℝ (fun w => pr (Ξ w)) z (basisVec4 a)
    rw [hc.fderiv]; rfl
  rw [hproj]; rfl

lemma contDiffOn_jacobianMat4 {V : Set Vec4} (hOpenV : IsOpen V)
    {Ξ : Vec4 → Vec4} (hΞ : ContDiffOn ℝ (⊤ : ℕ∞) Ξ V) (μ a : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z => jacobianMat4 Ξ z μ a) V := by
  have hcoord : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => Ξ z μ) V :=
    (contDiffOn_const (c := EuclideanSpace.proj (𝕜 := ℝ) μ)).clm_apply hΞ
  exact contDiffOn_pderiv4_of_isOpen hOpenV hcoord a

lemma pderiv4_jacobianMat4_comm {V : Set Vec4} (hOpenV : IsOpen V)
    {Ξ : Vec4 → Vec4} (hΞ : ContDiffOn ℝ (⊤ : ℕ∞) Ξ V)
    {z : Vec4} (hz : z ∈ V) (μ a b : Fin 4) :
    pderiv4 a (fun w => jacobianMat4 Ξ w μ b) z =
      pderiv4 b (fun w => jacobianMat4 Ξ w μ a) z := by
  have hcoord : ContDiffOn ℝ (⊤ : ℕ∞) (fun w => Ξ w μ) V :=
    (contDiffOn_const (c := EuclideanSpace.proj (𝕜 := ℝ) μ)).clm_apply hΞ
  exact pderiv4_comm_of_contDiffOn hOpenV hcoord hz a b

lemma pullbackSym2_4_symm_and_det_and_inv
    {Ξ : Vec4 → Vec4} {g : Sym2Field4} {z : Vec4}
    (hSymm : (g (Ξ z)).IsSymm)
    (hdet_g : (g (Ξ z)).det ≠ 0)
    (hdet_J : (jacobianMat4 Ξ z).det ≠ 0) :
    (pullbackSym2_4 Ξ g z).IsSymm ∧
    (pullbackSym2_4 Ξ g z).det ≠ 0 ∧
    (pullbackSym2_4 Ξ g z)⁻¹ =
      (jacobianMat4 Ξ z)⁻¹ * (g (Ξ z))⁻¹ * ((jacobianMat4 Ξ z)⁻¹).transpose := by
  let J := jacobianMat4 Ξ z
  let G := g (Ξ z)
  have hJt_det : J.transpose.det ≠ 0 := by rwa [Matrix.det_transpose]
  have hisSymm : (pullbackSym2_4 Ξ g z).IsSymm := by
    change (J.transpose * G * J).transpose = J.transpose * G * J
    dsimp [G]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [hSymm.eq]
  have hdet_pb : (pullbackSym2_4 Ξ g z).det ≠ 0 := by
    change (J.transpose * G * J).det ≠ 0
    rw [Matrix.det_mul, Matrix.det_mul]
    exact mul_ne_zero (mul_ne_zero hJt_det hdet_g) hdet_J
  refine ⟨hisSymm, hdet_pb, ?_⟩
  let R := J⁻¹ * G⁻¹ * (J⁻¹).transpose
  have hJ_mul : J * J⁻¹ = 1 := Matrix.mul_nonsing_inv J (isUnit_iff_ne_zero.mpr hdet_J)
  have hJt_mul : J.transpose * (J⁻¹).transpose = 1 := by
    rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul J (isUnit_iff_ne_zero.mpr hdet_J),
        Matrix.transpose_one]
  have hG_mul : G * G⁻¹ = 1 := Matrix.mul_nonsing_inv G (isUnit_iff_ne_zero.mpr hdet_g)
  have hmul : pullbackSym2_4 Ξ g z * R = 1 := by
    change (J.transpose * G * J) * (J⁻¹ * G⁻¹ * (J⁻¹).transpose) = 1
    calc J.transpose * G * J * (J⁻¹ * G⁻¹ * (J⁻¹).transpose)
        = J.transpose * G * (J * J⁻¹) * G⁻¹ * (J⁻¹).transpose := by simp only [Matrix.mul_assoc]
      _ = J.transpose * (G * G⁻¹) * (J⁻¹).transpose := by
            rw [hJ_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = J.transpose * (J⁻¹).transpose := by rw [hG_mul, Matrix.mul_one]
      _ = 1 := hJt_mul
  calc (pullbackSym2_4 Ξ g z)⁻¹
      = (pullbackSym2_4 Ξ g z)⁻¹ * (pullbackSym2_4 Ξ g z * R) := by rw [hmul, Matrix.mul_one]
    _ = ((pullbackSym2_4 Ξ g z)⁻¹ * pullbackSym2_4 Ξ g z) * R := by simp only [Matrix.mul_assoc]
    _ = R := by rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet_pb), Matrix.one_mul]

/-- **Christoffel Transformation Law under Forward Smooth Map `Ξ` (`∇_a J^σ_b = 0`)**:
For any smooth map `Ξ : Vec4 → Vec4` on open `V` mapping into open `U` with `det (jacobianMat4 Ξ z) ≠ 0`,
`christoffel4 (pullbackSym2_4 Ξ g) z s a b` satisfies the exact transformation law, and equivalently
`pderiv4 a (J · σ b) z = ∑ d, J z σ d * Γ_Ξ^d_{a b} - ∑ μ ν, Γ_g^σ_{μ ν} * J z μ a * J z ν b`. -/
theorem christoffel4_pullbackSym2_4_eq
    {V U : Set Vec4} (hOpenV : IsOpen V) (hOpenU : IsOpen U)
    {Ξ : Vec4 → Vec4} (hΞ : ContDiffOn ℝ (⊤ : ℕ∞) Ξ V) (hMaps : MapsTo Ξ V U)
    {g : Sym2Field4} (hg : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) U)
    (hSymm : ∀ x ∈ U, (g x).IsSymm)
    (hdet_g : ∀ x ∈ U, (g x).det ≠ 0)
    {z : Vec4} (hz : z ∈ V) (hdet_J : (jacobianMat4 Ξ z).det ≠ 0) :
    let J := jacobianMat4 Ξ
    let g_pb := pullbackSym2_4 Ξ g
    (∀ s a b : Fin 4,
      christoffel4 g_pb z s a b =
        ∑ σ : Fin 4, (J z)⁻¹ s σ *
          (pderiv4 a (fun w => J w σ b) z +
           ∑ μ : Fin 4, ∑ ν : Fin 4, christoffel4 g (Ξ z) σ μ ν * J z μ a * J z ν b)) ∧
    (∀ σ a b : Fin 4,
      pderiv4 a (fun w => J w σ b) z =
        (∑ d : Fin 4, J z σ d * christoffel4 g_pb z d a b) -
        (∑ μ : Fin 4, ∑ ν : Fin 4, christoffel4 g (Ξ z) σ μ ν * J z μ a * J z ν b)) ∧
    (∀ e c σ : Fin 4,
      pderiv4 c (fun w => (J w)⁻¹ e σ) z =
        -(∑ d : Fin 4, christoffel4 g_pb z e c d * (J z)⁻¹ d σ) +
        (∑ μ : Fin 4, ∑ lam : Fin 4, (J z)⁻¹ e lam * christoffel4 g (Ξ z) lam μ σ * J z μ c)) := by
  intro J g_pb
  have hxU : Ξ z ∈ U := hMaps hz
  have hpb_props := pullbackSym2_4_symm_and_det_and_inv (hSymm _ hxU) (hdet_g _ hxU) hdet_J
  have hJ_sm : ∀ μ a : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun w => J w μ a) V :=
    contDiffOn_jacobianMat4 hOpenV hΞ
  have hg_comp_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun w => g (Ξ w) μ ν) V :=
    fun μ ν => (hg μ ν).comp hΞ hMaps
  have hJd : ∀ μ a : Fin 4, DifferentiableAt ℝ (fun w => J w μ a) z := fun μ a =>
    ((hJ_sm μ a).contDiffAt (hOpenV.mem_nhds hz)).differentiableAt (by simp)
  have hgd_U : ∀ μ ν : Fin 4, DifferentiableAt ℝ (fun x => g x μ ν) (Ξ z) := fun μ ν =>
    ((hg μ ν).contDiffAt (hOpenU.mem_nhds hxU)).differentiableAt (by simp)
  have hgd_V : ∀ μ ν : Fin 4, DifferentiableAt ℝ (fun w => g (Ξ w) μ ν) z := fun μ ν =>
    ((hg_comp_sm μ ν).contDiffAt (hOpenV.mem_nhds hz)).differentiableAt (by simp)
  -- Derivative of pullback metric entry g_pb w p q
  have hdpb : ∀ c p q : Fin 4,
      pderiv4 c (fun w => g_pb w p q) z =
        ∑ μ : Fin 4, ∑ ν : Fin 4,
          ((∑ α : Fin 4, J z α c * pderiv4 α (fun x => g x μ ν) (Ξ z)) * J z μ p * J z ν q +
           g (Ξ z) μ ν * pderiv4 c (fun w => J w μ p) z * J z ν q +
           g (Ξ z) μ ν * J z μ p * pderiv4 c (fun w => J w ν q) z) := by
    intro c p q
    have hfn : (fun w => g_pb w p q) =
        fun w => ∑ μ : Fin 4, ∑ ν : Fin 4, (g (Ξ w) μ ν * J w μ p) * J w ν q := by
      ext w
      change ((J w).transpose * g (Ξ w) * J w) p q = _
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring
    rw [hfn, pderiv4_sum univ (f := fun μ w => ∑ ν : Fin 4, (g (Ξ w) μ ν * J w μ p) * J w ν q)
      (fun μ _ => DifferentiableAt.fun_sum fun ν _ => ((hgd_V μ ν).fun_mul (hJd μ p)).fun_mul (hJd ν q)) c]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [pderiv4_sum univ (f := fun ν w => (g (Ξ w) μ ν * J w μ p) * J w ν q)
      (fun ν _ => ((hgd_V μ ν).fun_mul (hJd μ p)).fun_mul (hJd ν q)) c]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [pderiv4_mul ((hgd_V μ ν).fun_mul (hJd μ p)) (hJd ν q) c,
        pderiv4_mul (hgd_V μ ν) (hJd μ p) c,
        pderiv4_comp_vec4 hOpenV hΞ hz (hgd_U μ ν) c]
    ring
  have hgs_x : ∀ μ ν : Fin 4, g (Ξ z) μ ν = g (Ξ z) ν μ := fun μ ν => by
    simpa [Matrix.transpose_apply] using congr_fun (congr_fun (hSymm _ hxU) ν) μ
  have hJcomm : ∀ μ a b : Fin 4,
      pderiv4 a (fun w => J w μ b) z = pderiv4 b (fun w => J w μ a) z :=
    fun μ a b => pderiv4_jacobianMat4_comm hOpenV hΞ hz μ a b
  -- Lowered Christoffel identity: ∑ s, g_pb z d s * Γ_pb^s_{a b} = ...
  have hlow_eq : ∀ d a b : Fin 4,
      ∑ s : Fin 4, g_pb z d s * christoffel4 g_pb z s a b =
        ∑ τ : Fin 4, ∑ σ : Fin 4, g (Ξ z) τ σ * J z τ d *
          (pderiv4 a (fun w => J w σ b) z +
           ∑ μ : Fin 4, ∑ ν : Fin 4, christoffel4 g (Ξ z) σ μ ν * J z μ a * J z ν b) := by
    intro d a b
    rw [sum_metric_mul_christoffel4 (U := {z}) (fun w hw => by rw [Set.mem_singleton_iff.mp hw]; exact hpb_props.2.1)
          (Set.mem_singleton z) d a b,
        hdpb a b d, hdpb b a d, hdpb d a b]
    -- Replace ∑ σ, g (Ξ z) τ σ * christoffel4 g (Ξ z) σ μ ν on RHS via sum_metric_mul_christoffel4
    have hrhs_gam : ∀ τ μ ν : Fin 4,
        ∑ σ : Fin 4, g (Ξ z) τ σ * christoffel4 g (Ξ z) σ μ ν =
          (1 / 2 : ℝ) * (pderiv4 μ (fun x => g x ν τ) (Ξ z) +
            pderiv4 ν (fun x => g x μ τ) (Ξ z) -
            pderiv4 τ (fun x => g x μ ν) (Ξ z)) :=
      fun τ μ ν => sum_metric_mul_christoffel4 hdet_g hxU τ μ ν
    have hrhs_rw :
        (∑ τ : Fin 4, ∑ σ : Fin 4, g (Ξ z) τ σ * J z τ d *
          (pderiv4 a (fun w => J w σ b) z +
           ∑ μ : Fin 4, ∑ ν : Fin 4, christoffel4 g (Ξ z) σ μ ν * J z μ a * J z ν b)) =
        (∑ τ : Fin 4, ∑ σ : Fin 4, g (Ξ z) τ σ * J z τ d * pderiv4 a (fun w => J w σ b) z) +
        (∑ τ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
          J z τ d * J z μ a * J z ν b *
            ((1 / 2 : ℝ) * (pderiv4 μ (fun x => g x ν τ) (Ξ z) +
              pderiv4 ν (fun x => g x μ τ) (Ξ z) -
              pderiv4 τ (fun x => g x μ ν) (Ξ z)))) := by
      trans (∑ τ : Fin 4, ∑ σ : Fin 4, g (Ξ z) τ σ * J z τ d * pderiv4 a (fun w => J w σ b) z) +
          (∑ τ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
            J z τ d * J z μ a * J z ν b *
              (∑ σ : Fin 4, g (Ξ z) τ σ * christoffel4 g (Ξ z) σ μ ν))
      · simp only [Fin.sum_univ_four]; ring
      · congr 1
        refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun μ _ =>
          Finset.sum_congr rfl fun ν _ => by rw [hrhs_gam τ μ ν]
    rw [hrhs_rw]
    have hdgs : ∀ c μ ν : Fin 4,
        pderiv4 c (fun x => g x μ ν) (Ξ z) = pderiv4 c (fun x => g x ν μ) (Ξ z) :=
      fun c μ ν => pderiv4_metric_symm hOpenU hSymm hxU c μ ν
    simp only [Fin.sum_univ_four,
      hgs_x 1 0, hgs_x 2 0, hgs_x 3 0, hgs_x 2 1, hgs_x 3 1, hgs_x 3 2,
      hdgs _ 1 0, hdgs _ 2 0, hdgs _ 3 0, hdgs _ 2 1, hdgs _ 3 1, hdgs _ 3 2,
      hJcomm _ b a, hJcomm _ d a, hJcomm _ d b]
    ring
  -- Part (1): Multiply hlow_eq by (g_pb z)⁻¹ s d and sum over d
  have h1 : ∀ s a b : Fin 4,
      christoffel4 g_pb z s a b =
        ∑ σ : Fin 4, (J z)⁻¹ s σ *
          (pderiv4 a (fun w => J w σ b) z +
           ∑ μ : Fin 4, ∑ ν : Fin 4, christoffel4 g (Ξ z) σ μ ν * J z μ a * J z ν b) := by
    intro s a b
    let X_vec : Fin 4 → ℝ := fun σ =>
      pderiv4 a (fun w => J w σ b) z +
        ∑ μ : Fin 4, ∑ ν : Fin 4, christoffel4 g (Ξ z) σ μ ν * J z μ a * J z ν b
    have hginv_g : (g_pb z)⁻¹ * g_pb z = 1 :=
      Matrix.nonsing_inv_mul (g_pb z) (isUnit_iff_ne_zero.mpr hpb_props.2.1)
    have hJinv_J : (J z)⁻¹ * J z = 1 :=
      Matrix.nonsing_inv_mul (J z) (isUnit_iff_ne_zero.mpr hdet_J)
    have hginv_G : (g (Ξ z))⁻¹ * g (Ξ z) = 1 :=
      Matrix.nonsing_inv_mul (g (Ξ z)) (isUnit_iff_ne_zero.mpr (hdet_g _ hxU))
    have hJT_inv : ((J z)⁻¹).transpose * (J z).transpose = 1 := by
      rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv (J z) (isUnit_iff_ne_zero.mpr hdet_J),
          Matrix.transpose_one]
    have hmat_id : (g_pb z)⁻¹ * (J z).transpose * g (Ξ z) = (J z)⁻¹ := by
      rw [hpb_props.2.2]
      calc (J z)⁻¹ * (g (Ξ z))⁻¹ * ((J z)⁻¹).transpose * (J z).transpose * g (Ξ z)
          = (J z)⁻¹ * (g (Ξ z))⁻¹ * (((J z)⁻¹).transpose * (J z).transpose) * g (Ξ z) := by
              simp only [Matrix.mul_assoc]
        _ = (J z)⁻¹ * ((g (Ξ z))⁻¹ * g (Ξ z)) := by
              rw [hJT_inv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (J z)⁻¹ := by rw [hginv_G, Matrix.mul_one]
    calc christoffel4 g_pb z s a b
        = ∑ d : Fin 4, ((g_pb z)⁻¹ * g_pb z) s d * christoffel4 g_pb z d a b := by
            rw [hginv_g]; fin_cases s <;> simp [Matrix.one_apply]
      _ = ∑ d : Fin 4, (g_pb z)⁻¹ s d * (∑ k : Fin 4, g_pb z d k * christoffel4 g_pb z k a b) := by
            simp only [Matrix.mul_apply, Fin.sum_univ_four]; ring
      _ = ∑ d : Fin 4, (g_pb z)⁻¹ s d *
            (∑ τ : Fin 4, ∑ σ : Fin 4, g (Ξ z) τ σ * J z τ d * X_vec σ) := by
            refine Finset.sum_congr rfl fun d _ => by rw [hlow_eq d a b]
      _ = ∑ σ : Fin 4, ((g_pb z)⁻¹ * (J z).transpose * g (Ξ z)) s σ * X_vec σ := by
            simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]; ring
      _ = ∑ σ : Fin 4, (J z)⁻¹ s σ * X_vec σ := by rw [hmat_id]
  -- Part (2): Multiply Part (1) on the left by J z σ s
  have h2 : ∀ σ a b : Fin 4,
      pderiv4 a (fun w => J w σ b) z =
        (∑ d : Fin 4, J z σ d * christoffel4 g_pb z d a b) -
        (∑ μ : Fin 4, ∑ ν : Fin 4, christoffel4 g (Ξ z) σ μ ν * J z μ a * J z ν b) := by
    intro σ a b
    have hJJinv : J z * (J z)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv (J z) (isUnit_iff_ne_zero.mpr hdet_J)
    let X_vec : Fin 4 → ℝ := fun τ =>
      pderiv4 a (fun w => J w τ b) z +
        ∑ μ : Fin 4, ∑ ν : Fin 4, christoffel4 g (Ξ z) τ μ ν * J z μ a * J z ν b
    have hsum : ∑ d : Fin 4, J z σ d * christoffel4 g_pb z d a b = X_vec σ := by
      calc ∑ d : Fin 4, J z σ d * christoffel4 g_pb z d a b
          = ∑ d : Fin 4, J z σ d * (∑ τ : Fin 4, (J z)⁻¹ d τ * X_vec τ) :=
              Finset.sum_congr rfl fun d _ => by rw [h1 d a b]
        _ = ∑ τ : Fin 4, (J z * (J z)⁻¹) σ τ * X_vec τ := by
              simp only [Matrix.mul_apply, Fin.sum_univ_four]; ring
        _ = X_vec σ := by rw [hJJinv]; fin_cases σ <;> simp [Matrix.one_apply]
    dsimp [X_vec] at hsum
    linarith
  -- Part (3): Derivative of (J w)⁻¹ e σ from (J w)⁻¹ * J w = 1 on a neighborhood of z
  refine ⟨h1, h2, fun e c σ => ?_⟩
  let V_nz : Set Vec4 := {w ∈ V | (J w).det ≠ 0}
  have hOpen_Vnz : IsOpen V_nz := by
    rw [isOpen_iff_mem_nhds]
    rintro w ⟨hwV, hwnz⟩
    have hcAt : ContinuousAt (fun u => (J u).det) w :=
      ((contDiffOn_matrix4_det hJ_sm).contDiffAt (hOpenV.mem_nhds hwV)).continuousAt
    exact Filter.inter_mem (hOpenV.mem_nhds hwV) (hcAt.eventually_ne hwnz)
  have hz_Vnz : z ∈ V_nz := ⟨hz, hdet_J⟩
  have hJinv_sm : ∀ p q : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun w => (J w)⁻¹ p q) V_nz :=
    fun p q => contDiffOn_matrix4_inv (fun i j => (hJ_sm i j).mono (fun _ hw => hw.1))
      (fun _ hw => hw.2) p q
  have hJinv_d : ∀ p q : Fin 4, DifferentiableAt ℝ (fun w => (J w)⁻¹ p q) z :=
    fun p q => ((hJinv_sm p q).contDiffAt (hOpen_Vnz.mem_nhds hz_Vnz)).differentiableAt (by simp)
  have hderiv_id : ∀ b : Fin 4,
      (∑ lam : Fin 4, pderiv4 c (fun w => (J w)⁻¹ e lam) z * J z lam b) +
      (∑ lam : Fin 4, (J z)⁻¹ e lam * pderiv4 c (fun w => J w lam b) z) = 0 := by
    intro b
    have hev : (fun w => ∑ lam : Fin 4, (J w)⁻¹ e lam * J w lam b) =ᶠ[nhds z]
        fun _ => ((1 : Matrix (Fin 4) (Fin 4) ℝ) e b) := by
      filter_upwards [hOpen_Vnz.mem_nhds hz_Vnz] with w hw
      have hi : (J w)⁻¹ * J w = 1 :=
        Matrix.nonsing_inv_mul (J w) (isUnit_iff_ne_zero.mpr hw.2)
      simpa [Matrix.mul_apply] using congr_fun (congr_fun hi e) b
    have hd0 : pderiv4 c (fun w => ∑ lam : Fin 4, (J w)⁻¹ e lam * J w lam b) z = 0 := by
      unfold pderiv4; rw [hev.fderiv_eq]; simp
    rw [pderiv4_sum univ (f := fun lam w => (J w)⁻¹ e lam * J w lam b)
      (fun lam _ => (hJinv_d e lam).fun_mul (hJd lam b)) c] at hd0
    have hsp : (∑ lam : Fin 4, pderiv4 c (fun w => (J w)⁻¹ e lam * J w lam b) z) =
        (∑ lam : Fin 4, pderiv4 c (fun w => (J w)⁻¹ e lam) z * J z lam b) +
        (∑ lam : Fin 4, (J z)⁻¹ e lam * pderiv4 c (fun w => J w lam b) z) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun lam _ => pderiv4_mul (hJinv_d e lam) (hJd lam b) c
    linarith
  have hJJinv : J z * (J z)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (J z) (isUnit_iff_ne_zero.mpr hdet_J)
  have hJinvJ : (J z)⁻¹ * J z = 1 :=
    Matrix.nonsing_inv_mul (J z) (isUnit_iff_ne_zero.mpr hdet_J)
  calc pderiv4 c (fun w => (J w)⁻¹ e σ) z
      = ∑ lam : Fin 4, pderiv4 c (fun w => (J w)⁻¹ e lam) z * (J z * (J z)⁻¹) lam σ := by
          rw [hJJinv]; fin_cases σ <;> simp [Matrix.one_apply]
    _ = ∑ b : Fin 4, (∑ lam : Fin 4, pderiv4 c (fun w => (J w)⁻¹ e lam) z * J z lam b) * (J z)⁻¹ b σ := by
          simp only [Matrix.mul_apply, Fin.sum_univ_four]; ring
    _ = - ∑ b : Fin 4, (∑ lam : Fin 4, (J z)⁻¹ e lam * pderiv4 c (fun w => J w lam b) z) * (J z)⁻¹ b σ := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun b _ => by
            have h0 : ∑ lam : Fin 4, pderiv4 c (fun w => (J w)⁻¹ e lam) z * J z lam b =
                - ∑ lam : Fin 4, (J z)⁻¹ e lam * pderiv4 c (fun w => J w lam b) z := by
              linarith [hderiv_id b]
            rw [h0, neg_mul]
    _ = - ∑ b : Fin 4, (∑ lam : Fin 4, (J z)⁻¹ e lam *
          ((∑ d : Fin 4, J z lam d * christoffel4 g_pb z d c b) -
           (∑ μ : Fin 4, ∑ ν : Fin 4, christoffel4 g (Ξ z) lam μ ν * J z μ c * J z ν b))) *
          (J z)⁻¹ b σ := by
          congr 1; refine Finset.sum_congr rfl fun b _ => by
            congr 1; refine Finset.sum_congr rfl fun lam _ => by rw [h2 lam c b]
    _ = -(∑ d : Fin 4, ∑ b : Fin 4, ((J z)⁻¹ * J z) e d * christoffel4 g_pb z d c b * (J z)⁻¹ b σ) +
        (∑ μ : Fin 4, ∑ lam : Fin 4, ∑ ν : Fin 4,
          (J z)⁻¹ e lam * christoffel4 g (Ξ z) lam μ ν * J z μ c * (J z * (J z)⁻¹) ν σ) := by
          simp only [Matrix.mul_apply, Fin.sum_univ_four]; ring
    _ = -(∑ d : Fin 4, christoffel4 g_pb z e c d * (J z)⁻¹ d σ) +
        (∑ μ : Fin 4, ∑ lam : Fin 4, (J z)⁻¹ e lam * christoffel4 g (Ξ z) lam μ σ * J z μ c) := by
          rw [hJinvJ, hJJinv]
          fin_cases e <;> fin_cases σ <;> simp [Fin.sum_univ_four, Matrix.one_apply]

/-- Pullback of a `(1, 0)` vector field `X` under `Ξ` at nonsingular Jacobian points. -/
def pullbackVec4 (Ξ : Vec4 → Vec4) (X : VecField4) : VecField4 :=
  fun w => (WithLp.equiv 2 (Fin 4 → ℝ)).symm fun e =>
    ∑ σ : Fin 4, (jacobianMat4 Ξ w)⁻¹ e σ * X (Ξ w) σ

/-- Forward `(1, 0)` covariant derivative pullback identity:
`covDerivVec10_4 (pullbackSym2_4 Ξ g) (pullbackVec4 Ξ X) z c e =
  ∑ α σ, J z α c * (J z)⁻¹ e σ * covDerivVec10_4 g X (Ξ z) α σ`. -/
theorem covDerivVec10_pullbackSym2_4_eq
    {V U : Set Vec4} (hOpenV : IsOpen V) (hOpenU : IsOpen U)
    {Ξ : Vec4 → Vec4} (hΞ : ContDiffOn ℝ (⊤ : ℕ∞) Ξ V) (hMaps : MapsTo Ξ V U)
    {g : Sym2Field4} (hg : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) U)
    (hSymm : ∀ x ∈ U, (g x).IsSymm) (hdet_g : ∀ x ∈ U, (g x).det ≠ 0)
    {X : VecField4} (hX : ContDiffOn ℝ (⊤ : ℕ∞) X U)
    {z : Vec4} (hz : z ∈ V) (hdet_J : (jacobianMat4 Ξ z).det ≠ 0) (c e : Fin 4) :
    let J := jacobianMat4 Ξ
    covDerivVec10_4 (pullbackSym2_4 Ξ g) (pullbackVec4 Ξ X) z c e =
      ∑ α : Fin 4, ∑ σ : Fin 4, J z α c * (J z)⁻¹ e σ * covDerivVec10_4 g X (Ξ z) α σ := by
  intro J
  have hxU : Ξ z ∈ U := hMaps hz
  have hgam := christoffel4_pullbackSym2_4_eq hOpenV hOpenU hΞ hMaps hg hSymm hdet_g hz hdet_J
  have hJ_sm : ∀ μ a : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun w => J w μ a) V :=
    contDiffOn_jacobianMat4 hOpenV hΞ
  let V_nz : Set Vec4 := {w ∈ V | (J w).det ≠ 0}
  have hOpen_Vnz : IsOpen V_nz := by
    rw [isOpen_iff_mem_nhds]
    rintro w ⟨hwV, hwnz⟩
    have hcAt : ContinuousAt (fun u => (J u).det) w :=
      ((contDiffOn_matrix4_det hJ_sm).contDiffAt (hOpenV.mem_nhds hwV)).continuousAt
    exact Filter.inter_mem (hOpenV.mem_nhds hwV) (hcAt.eventually_ne hwnz)
  have hz_Vnz : z ∈ V_nz := ⟨hz, hdet_J⟩
  have hJinv_d : ∀ p q : Fin 4, DifferentiableAt ℝ (fun w => (J w)⁻¹ p q) z := fun p q =>
    ((contDiffOn_matrix4_inv (fun i j => (hJ_sm i j).mono (fun _ hw => hw.1))
      (fun _ hw => hw.2) p q).contDiffAt (hOpen_Vnz.mem_nhds hz_Vnz)).differentiableAt (by simp)
  have hX_coord : ∀ σ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => X x σ) U := fun σ =>
    (contDiffOn_const (c := EuclideanSpace.proj (𝕜 := ℝ) σ)).clm_apply hX
  have hXd_U : ∀ σ : Fin 4, DifferentiableAt ℝ (fun x => X x σ) (Ξ z) := fun σ =>
    ((hX_coord σ).contDiffAt (hOpenU.mem_nhds hxU)).differentiableAt (by simp)
  have hXd_V : ∀ σ : Fin 4, DifferentiableAt ℝ (fun w => X (Ξ w) σ) z := fun σ =>
    (((hX_coord σ).comp hΞ hMaps).contDiffAt (hOpenV.mem_nhds hz)).differentiableAt (by simp)
  unfold covDerivVec10_4 pullbackVec4
  simp only [WithLp.equiv_symm_apply]
  rw [pderiv4_sum univ (f := fun σ w => (J w)⁻¹ e σ * X (Ξ w) σ)
    (fun σ _ => (hJinv_d e σ).fun_mul (hXd_V σ)) c]
  have hterm : ∀ σ : Fin 4,
      pderiv4 c (fun w => (J w)⁻¹ e σ * X (Ξ w) σ) z =
        (-(∑ d : Fin 4, christoffel4 (pullbackSym2_4 Ξ g) z e c d * (J z)⁻¹ d σ) +
         (∑ α : Fin 4, ∑ lam : Fin 4, (J z)⁻¹ e lam * christoffel4 g (Ξ z) lam α σ * J z α c)) *
          X (Ξ z) σ +
        (J z)⁻¹ e σ * (∑ α : Fin 4, J z α c * pderiv4 α (fun x => X x σ) (Ξ z)) := fun σ => by
    rw [pderiv4_mul (hJinv_d e σ) (hXd_V σ) c, hgam.2.2 e c σ,
        pderiv4_comp_vec4 hOpenV hΞ hz (hXd_U σ) c]
  simp_rw [hterm]
  simp only [Fin.sum_univ_four]
  ring

/-- Forward `(1, 1)` covariant derivative pullback identity. -/
theorem covDeriv11_pullbackSym2_4_eq
    {V U : Set Vec4} (hOpenV : IsOpen V) (hOpenU : IsOpen U)
    {Ξ : Vec4 → Vec4} (hΞ : ContDiffOn ℝ (⊤ : ℕ∞) Ξ V) (hMaps : MapsTo Ξ V U)
    {g : Sym2Field4} (hg : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) U)
    (hSymm : ∀ x ∈ U, (g x).IsSymm) (hdet_g : ∀ x ∈ U, (g x).det ≠ 0)
    {B : Vec4 → Fin 4 → Fin 4 → ℝ}
    (hB : ∀ σ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => B x σ ν) U)
    {z : Vec4} (hz : z ∈ V) (hdet_J : (jacobianMat4 Ξ z).det ≠ 0) (c e b : Fin 4) :
    let J := jacobianMat4 Ξ
    let B_pb : Vec4 → Fin 4 → Fin 4 → ℝ := fun w e' b' =>
      ∑ σ : Fin 4, ∑ ν : Fin 4, (J w)⁻¹ e' σ * B (Ξ w) σ ν * J w ν b'
    covDeriv11_4 (pullbackSym2_4 Ξ g) B_pb z c e b =
      ∑ α : Fin 4, ∑ σ : Fin 4, ∑ ν : Fin 4,
        J z α c * (J z)⁻¹ e σ * covDeriv11_4 g B (Ξ z) α σ ν * J z ν b := by
  intro J B_pb
  have hxU : Ξ z ∈ U := hMaps hz
  have hgam := christoffel4_pullbackSym2_4_eq hOpenV hOpenU hΞ hMaps hg hSymm hdet_g hz hdet_J
  have hJ_sm : ∀ μ a : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun w => J w μ a) V :=
    contDiffOn_jacobianMat4 hOpenV hΞ
  let V_nz : Set Vec4 := {w ∈ V | (J w).det ≠ 0}
  have hOpen_Vnz : IsOpen V_nz := by
    rw [isOpen_iff_mem_nhds]
    rintro w ⟨hwV, hwnz⟩
    have hcAt : ContinuousAt (fun u => (J u).det) w :=
      ((contDiffOn_matrix4_det hJ_sm).contDiffAt (hOpenV.mem_nhds hwV)).continuousAt
    exact Filter.inter_mem (hOpenV.mem_nhds hwV) (hcAt.eventually_ne hwnz)
  have hz_Vnz : z ∈ V_nz := ⟨hz, hdet_J⟩
  have hJd : ∀ μ a : Fin 4, DifferentiableAt ℝ (fun w => J w μ a) z := fun μ a =>
    ((hJ_sm μ a).contDiffAt (hOpenV.mem_nhds hz)).differentiableAt (by simp)
  have hJinv_d : ∀ p q : Fin 4, DifferentiableAt ℝ (fun w => (J w)⁻¹ p q) z := fun p q =>
    ((contDiffOn_matrix4_inv (fun i j => (hJ_sm i j).mono (fun _ hw => hw.1))
      (fun _ hw => hw.2) p q).contDiffAt (hOpen_Vnz.mem_nhds hz_Vnz)).differentiableAt (by simp)
  have hBd_U : ∀ σ ν : Fin 4, DifferentiableAt ℝ (fun x => B x σ ν) (Ξ z) := fun σ ν =>
    ((hB σ ν).contDiffAt (hOpenU.mem_nhds hxU)).differentiableAt (by simp)
  have hBd_V : ∀ σ ν : Fin 4, DifferentiableAt ℝ (fun w => B (Ξ w) σ ν) z := fun σ ν =>
    (((hB σ ν).comp hΞ hMaps).contDiffAt (hOpenV.mem_nhds hz)).differentiableAt (by simp)
  unfold covDeriv11_4
  dsimp only [B_pb]
  rw [pderiv4_sum univ (f := fun σ w => ∑ ν : Fin 4, (J w)⁻¹ e σ * B (Ξ w) σ ν * J w ν b)
    (fun σ _ => DifferentiableAt.fun_sum fun ν _ => ((hJinv_d e σ).fun_mul (hBd_V σ ν)).fun_mul (hJd ν b)) c]
  have hterm : ∀ σ : Fin 4,
      pderiv4 c (fun w => ∑ ν : Fin 4, (J w)⁻¹ e σ * B (Ξ w) σ ν * J w ν b) z =
        ∑ ν : Fin 4,
          ((-(∑ d : Fin 4, christoffel4 (pullbackSym2_4 Ξ g) z e c d * (J z)⁻¹ d σ) +
            (∑ α : Fin 4, ∑ lam : Fin 4, (J z)⁻¹ e lam * christoffel4 g (Ξ z) lam α σ * J z α c)) *
             B (Ξ z) σ ν * J z ν b +
           (J z)⁻¹ e σ * (∑ α : Fin 4, J z α c * pderiv4 α (fun x => B x σ ν) (Ξ z)) * J z ν b +
           (J z)⁻¹ e σ * B (Ξ z) σ ν *
             ((∑ d : Fin 4, J z ν d * christoffel4 (pullbackSym2_4 Ξ g) z d c b) -
              (∑ α : Fin 4, ∑ lam : Fin 4, christoffel4 g (Ξ z) ν α lam * J z α c * J z lam b))) := by
    intro σ
    rw [pderiv4_sum univ (f := fun ν w => (J w)⁻¹ e σ * B (Ξ w) σ ν * J w ν b)
      (fun ν _ => ((hJinv_d e σ).fun_mul (hBd_V σ ν)).fun_mul (hJd ν b)) c]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [pderiv4_mul ((hJinv_d e σ).fun_mul (hBd_V σ ν)) (hJd ν b) c,
        pderiv4_mul (hJinv_d e σ) (hBd_V σ ν) c,
        hgam.2.2 e c σ, hgam.2.1 ν c b,
        pderiv4_comp_vec4 hOpenV hΞ hz (hBd_U σ ν) c]
    ring
  simp_rw [hterm]
  generalize christoffel4 (pullbackSym2_4 Ξ g) z = Γ_pb
  generalize christoffel4 g (Ξ z) = Γ_g
  simp only [Fin.sum_univ_four]
  ring

/-- Forward `covDeriv2Vec10_4` pullback identity (immediate corollary of `covDerivVec10` + `covDeriv11`). -/
theorem covDeriv2Vec10_pullbackSym2_4_eq
    {V U : Set Vec4} (hOpenV : IsOpen V) (hOpenU : IsOpen U)
    {Ξ : Vec4 → Vec4} (hΞ : ContDiffOn ℝ (⊤ : ℕ∞) Ξ V) (hMaps : MapsTo Ξ V U)
    {g : Sym2Field4} (hg : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) U)
    (hSymm : ∀ x ∈ U, (g x).IsSymm) (hdet_g : ∀ x ∈ U, (g x).det ≠ 0)
    {X : VecField4} (hX : ContDiffOn ℝ (⊤ : ℕ∞) X U)
    {z : Vec4} (hz : z ∈ V) (hdet_J : (jacobianMat4 Ξ z).det ≠ 0) (c b e : Fin 4) :
    let J := jacobianMat4 Ξ
    covDeriv2Vec10_4 (pullbackSym2_4 Ξ g) (pullbackVec4 Ξ X) z c b e =
      ∑ α : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4,
        J z α c * J z ν b * (J z)⁻¹ e σ * covDeriv2Vec10_4 g X (Ξ z) α ν σ := by
  intro J
  have hJ_sm := contDiffOn_jacobianMat4 hOpenV hΞ
  let V_nz : Set Vec4 := {w ∈ V | (J w).det ≠ 0}
  have hOpen_Vnz : IsOpen V_nz := by
    rw [isOpen_iff_mem_nhds]
    rintro w ⟨hwV, hwnz⟩
    have hcAt : ContinuousAt (fun u => (J u).det) w :=
      ((contDiffOn_matrix4_det hJ_sm).contDiffAt (hOpenV.mem_nhds hwV)).continuousAt
    exact Filter.inter_mem (hOpenV.mem_nhds hwV) (hcAt.eventually_ne hwnz)
  have hz_Vnz : z ∈ V_nz := ⟨hz, hdet_J⟩
  have hX_coord : ∀ σ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => X x σ) U := fun σ =>
    (contDiffOn_const (c := EuclideanSpace.proj (𝕜 := ℝ) σ)).clm_apply hX
  have hB_sm : ∀ σ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => covDerivVec10_4 g X x ν σ) U := by
    intro σ ν; unfold covDerivVec10_4
    exact (contDiffOn_pderiv4_of_isOpen hOpenU (hX_coord σ) ν).add
      (ContDiffOn.sum fun l _ => (contDiffOn_christoffel4 hOpenU hg hdet_g σ ν l).mul (hX_coord l))
  let B_pb : Vec4 → Fin 4 → Fin 4 → ℝ := fun w e' b' =>
    ∑ σ : Fin 4, ∑ ν : Fin 4, (J w)⁻¹ e' σ * covDerivVec10_4 g X (Ξ w) ν σ * J w ν b'
  have hev : ∀ e' b' : Fin 4,
      (fun w => covDerivVec10_4 (pullbackSym2_4 Ξ g) (pullbackVec4 Ξ X) w b' e') =ᶠ[nhds z]
        fun w => B_pb w e' b' := by
    intro e' b'
    filter_upwards [hOpen_Vnz.mem_nhds hz_Vnz] with w hw
    rw [covDerivVec10_pullbackSym2_4_eq hOpenV hOpenU hΞ hMaps hg hSymm hdet_g hX hw.1 hw.2 b' e']
    dsimp [B_pb]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun ν _ => by ring
  unfold covDeriv2Vec10_4
  have hcongr :
      covDeriv11_4 (pullbackSym2_4 Ξ g)
        (fun w m n => covDerivVec10_4 (pullbackSym2_4 Ξ g) (pullbackVec4 Ξ X) w n m) z c e b =
      covDeriv11_4 (pullbackSym2_4 Ξ g) B_pb z c e b := by
    unfold covDeriv11_4
    have hp : pderiv4 c (fun w => covDerivVec10_4 (pullbackSym2_4 Ξ g) (pullbackVec4 Ξ X) w b e) z =
        pderiv4 c (fun w => B_pb w e b) z := by
      unfold pderiv4; rw [(hev e b).fderiv_eq]
    rw [hp]
    have hpt1 : ∀ l : Fin 4,
        covDerivVec10_4 (pullbackSym2_4 Ξ g) (pullbackVec4 Ξ X) z b l = B_pb z l b :=
      fun l => (hev l b).self_of_nhds
    have hpt2 : ∀ l : Fin 4,
        covDerivVec10_4 (pullbackSym2_4 Ξ g) (pullbackVec4 Ξ X) z l e = B_pb z e l :=
      fun l => (hev e l).self_of_nhds
    simp_rw [hpt1, hpt2]
  rw [hcongr, covDeriv11_pullbackSym2_4_eq hOpenV hOpenU hΞ hMaps hg hSymm hdet_g hB_sm hz hdet_J c e b]
  dsimp only [J]
  simp only [Fin.sum_univ_four]
  ring

/-- **Forward Riemann Tensor Pullback Identity** (deduced via `covDeriv2Vec10_pullbackSym2_4_eq` on
constant basis vector fields `basisVec4 ρ` and the `(1, 0)` Ricci commutator identity!):
`riemann4 (pullbackSym2_4 Ξ g) z e a c d =
  ∑ σ ρ μ ν, (J z)⁻¹ e σ * riemann4 g (Ξ z) σ ρ μ ν * J z ρ a * J z μ c * J z ν d`. -/
theorem riemann4_pullbackSym2_4_eq
    {V U : Set Vec4} (hOpenV : IsOpen V) (hOpenU : IsOpen U)
    {Ξ : Vec4 → Vec4} (hΞ : ContDiffOn ℝ (⊤ : ℕ∞) Ξ V) (hMaps : MapsTo Ξ V U)
    {g : Sym2Field4} (hg : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) U)
    (hSymm : ∀ x ∈ U, (g x).IsSymm) (hdet_g : ∀ x ∈ U, (g x).det ≠ 0)
    {z : Vec4} (hz : z ∈ V) (hdet_J : (jacobianMat4 Ξ z).det ≠ 0) (e a c d : Fin 4) :
    let J := jacobianMat4 Ξ
    riemann4 (pullbackSym2_4 Ξ g) z e a c d =
      ∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
        (J z)⁻¹ e σ * riemann4 g (Ξ z) σ ρ μ ν * J z ρ a * J z μ c * J z ν d := by
  intro J
  have hxU : Ξ z ∈ U := hMaps hz
  -- Helper: (1, 0) Ricci commutator on any open set W with metric G and smooth vector field Y
  have hricci_vec : ∀ {W : Set Vec4} (hOpenW : IsOpen W) {G : Sym2Field4} {Y : VecField4}
      (hG : ∀ p q : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun u => G u p q) W)
      (hGSymm : ∀ u ∈ W, (G u).IsSymm) (hGdet : ∀ u ∈ W, (G u).det ≠ 0)
      (hY : ∀ p : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun u => Y u p) W)
      {w : Vec4} (hw : w ∈ W) (c' d' e' : Fin 4),
      covDeriv2Vec10_4 G Y w c' d' e' - covDeriv2Vec10_4 G Y w d' c' e' =
        ∑ f : Fin 4, riemann4 G w e' f c' d' * Y w f := by
    intro W hOpenW G Y hG hGSymm hGdet hY w hw c' d' e'
    have hGam_sm : ∀ s p q : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun u => christoffel4 G u s p q) W :=
      fun s p q => contDiffOn_christoffel4 hOpenW hG hGdet s p q
    have hGam_d : ∀ s p q : Fin 4, DifferentiableAt ℝ (fun u => christoffel4 G u s p q) w :=
      fun s p q => ((hGam_sm s p q).contDiffAt (hOpenW.mem_nhds hw)).differentiableAt (by simp)
    have hYd : ∀ p : Fin 4, DifferentiableAt ℝ (fun u => Y u p) w :=
      fun p => ((hY p).contDiffAt (hOpenW.mem_nhds hw)).differentiableAt (by simp)
    have hdY_d : ∀ q p : Fin 4, DifferentiableAt ℝ (pderiv4 q (fun u => Y u p)) w :=
      fun q p => (((contDiffOn_pderiv4_of_isOpen hOpenW (hY p) q).contDiffAt
        (hOpenW.mem_nhds hw))).differentiableAt (by simp)
    have hp_comm : pderiv4 c' (pderiv4 d' (fun u => Y u e')) w =
        pderiv4 d' (pderiv4 c' (fun u => Y u e')) w :=
      pderiv4_comm_of_contDiffOn hOpenW (hY e') hw c' d'
    have hGsym : ∀ s : Fin 4, christoffel4 G w s c' d' = christoffel4 G w s d' c' :=
      fun s => christoffel4_symm hOpenW hGSymm hw s c' d'
    have hexp : ∀ p q : Fin 4,
        pderiv4 p (fun u => covDerivVec10_4 G Y u q e') w =
          pderiv4 p (pderiv4 q (fun u => Y u e')) w +
          ∑ f : Fin 4, (pderiv4 p (fun u => christoffel4 G u e' q f) w * Y w f +
            christoffel4 G w e' q f * pderiv4 p (fun u => Y u f) w) := by
      intro p q
      unfold covDerivVec10_4
      have h1 : DifferentiableAt ℝ (pderiv4 q (fun u => Y u e')) w := hdY_d q e'
      have h2 : DifferentiableAt ℝ (fun u => ∑ f : Fin 4, christoffel4 G u e' q f * Y u f) w :=
        DifferentiableAt.fun_sum fun f _ => (hGam_d e' q f).fun_mul (hYd f)
      have hadd : pderiv4 p (fun u => pderiv4 q (fun v => Y v e') u +
          ∑ f : Fin 4, christoffel4 G u e' q f * Y u f) w =
          pderiv4 p (pderiv4 q (fun v => Y v e')) w +
          pderiv4 p (fun u => ∑ f : Fin 4, christoffel4 G u e' q f * Y u f) w := by
        unfold pderiv4
        change (fderiv ℝ ((pderiv4 q fun v => Y v e') +
          fun u => ∑ f : Fin 4, christoffel4 G u e' q f * Y u f) w) (basisVec4 p) = _
        rw [fderiv_add h1 h2]; rfl
      rw [hadd, pderiv4_sum univ (f := fun f u => christoffel4 G u e' q f * Y u f)
        (fun f _ => (hGam_d e' q f).fun_mul (hYd f)) p]
      congr 1; refine Finset.sum_congr rfl fun f _ => pderiv4_mul (hGam_d e' q f) (hYd f) p
    unfold covDeriv2Vec10_4 covDeriv11_4 riemann4
    rw [hexp c' d', hexp d' c', hp_comm]
    unfold covDerivVec10_4
    simp_rw [hGsym]
    simp only [Fin.sum_univ_four]
    ring
  -- Apply to X_ρ = const basisVec4 ρ on U and pullbackVec4 Ξ X_ρ on V_nz
  have hJ_sm := contDiffOn_jacobianMat4 hOpenV hΞ
  let V_nz : Set Vec4 := {w ∈ V | (J w).det ≠ 0}
  have hOpen_Vnz : IsOpen V_nz := by
    rw [isOpen_iff_mem_nhds]
    rintro w ⟨hwV, hwnz⟩
    have hcAt : ContinuousAt (fun u => (J u).det) w :=
      ((contDiffOn_matrix4_det hJ_sm).contDiffAt (hOpenV.mem_nhds hwV)).continuousAt
    exact Filter.inter_mem (hOpenV.mem_nhds hwV) (hcAt.eventually_ne hwnz)
  have hz_Vnz : z ∈ V_nz := ⟨hz, hdet_J⟩
  have hg_pb_sm : ∀ p q : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun w => pullbackSym2_4 Ξ g w p q) V_nz := by
    intro p q
    have hfn : (fun w => pullbackSym2_4 Ξ g w p q) =
        fun w => ∑ μ : Fin 4, ∑ ν : Fin 4,
          J w μ p * g (Ξ w) μ ν * J w ν q := by
      ext w; change ((J w).transpose * g (Ξ w) * J w) p q = _
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]; ring
    rw [hfn]
    exact ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
      (((hJ_sm μ p).mono (fun _ hw => hw.1)).mul
        (((hg μ ν).comp hΞ hMaps).mono (fun _ hw => hw.1))).mul
        ((hJ_sm ν q).mono (fun _ hw => hw.1))
  have hg_pb_symm : ∀ w ∈ V_nz, (pullbackSym2_4 Ξ g w).IsSymm := fun w hw =>
    (pullbackSym2_4_symm_and_det_and_inv (hSymm _ (hMaps hw.1)) (hdet_g _ (hMaps hw.1)) hw.2).1
  have hg_pb_det : ∀ w ∈ V_nz, (pullbackSym2_4 Ξ g w).det ≠ 0 := fun w hw =>
    (pullbackSym2_4_symm_and_det_and_inv (hSymm _ (hMaps hw.1)) (hdet_g _ (hMaps hw.1)) hw.2).2.1
  have hρ_id : ∀ ρ : Fin 4,
      ∑ f : Fin 4, riemann4 (pullbackSym2_4 Ξ g) z e f c d * (J z)⁻¹ f ρ =
        ∑ σ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
          (J z)⁻¹ e σ * riemann4 g (Ξ z) σ ρ μ ν * J z μ c * J z ν d := by
    intro ρ
    let X_ρ : VecField4 := fun _ => basisVec4 ρ
    have hXρ_sm : ContDiffOn ℝ (⊤ : ℕ∞) X_ρ U := contDiffOn_const
    have hXpb_sm : ∀ p : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun w => pullbackVec4 Ξ X_ρ w p) V_nz := by
      intro p
      have hfn : (fun w => pullbackVec4 Ξ X_ρ w p) =
          fun w => ∑ σ : Fin 4, (J w)⁻¹ p σ * (basisVec4 ρ) σ := by
        ext w; rfl
      rw [hfn]
      exact ContDiffOn.sum fun σ _ =>
        (contDiffOn_matrix4_inv (fun i j => (hJ_sm i j).mono (fun _ hw => hw.1))
          (fun _ hw => hw.2) p σ).mul contDiffOn_const
    have hlhs := hricci_vec hOpen_Vnz hg_pb_sm hg_pb_symm hg_pb_det hXpb_sm hz_Vnz c d e
    have hrhs_U : ∀ μ ν σ : Fin 4,
        covDeriv2Vec10_4 g X_ρ (Ξ z) μ ν σ - covDeriv2Vec10_4 g X_ρ (Ξ z) ν μ σ =
          riemann4 g (Ξ z) σ ρ μ ν := by
      intro μ ν σ
      rw [hricci_vec hOpenU hg hSymm hdet_g (fun _ => contDiffOn_const) hxU μ ν σ]
      dsimp [X_ρ, basisVec4, EuclideanSpace.single]
      fin_cases ρ <;> simp [Fin.sum_univ_four]
    have hpb_cd := covDeriv2Vec10_pullbackSym2_4_eq hOpenV hOpenU hΞ hMaps hg hSymm hdet_g hXρ_sm hz hdet_J c d e
    have hpb_dc := covDeriv2Vec10_pullbackSym2_4_eq hOpenV hOpenU hΞ hMaps hg hSymm hdet_g hXρ_sm hz hdet_J d c e
    have hXpb_val : ∀ f : Fin 4, pullbackVec4 Ξ X_ρ z f = (J z)⁻¹ f ρ := by
      intro f; change ∑ σ : Fin 4, (J z)⁻¹ f σ * (basisVec4 ρ) σ = (J z)⁻¹ f ρ
      dsimp [basisVec4, EuclideanSpace.single]
      fin_cases ρ <;> simp [Fin.sum_univ_four]
    simp_rw [hXpb_val] at hlhs
    rw [← hlhs, hpb_cd, hpb_dc]
    calc (∑ α : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4,
            J z α c * J z ν d * (J z)⁻¹ e σ * covDeriv2Vec10_4 g X_ρ (Ξ z) α ν σ) -
         (∑ α : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4,
            J z α d * J z ν c * (J z)⁻¹ e σ * covDeriv2Vec10_4 g X_ρ (Ξ z) α ν σ)
        = ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4,
            J z μ c * J z ν d * (J z)⁻¹ e σ *
              (covDeriv2Vec10_4 g X_ρ (Ξ z) μ ν σ - covDeriv2Vec10_4 g X_ρ (Ξ z) ν μ σ) := by
            simp only [Fin.sum_univ_four]; ring
      _ = ∑ σ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
            (J z)⁻¹ e σ * riemann4 g (Ξ z) σ ρ μ ν * J z μ c * J z ν d := by
            simp_rw [hrhs_U]
            simp only [Fin.sum_univ_four]; ring
  have hJinvJ : (J z)⁻¹ * J z = 1 :=
    Matrix.nonsing_inv_mul (J z) (isUnit_iff_ne_zero.mpr hdet_J)
  calc riemann4 (pullbackSym2_4 Ξ g) z e a c d
      = ∑ f : Fin 4, riemann4 (pullbackSym2_4 Ξ g) z e f c d * ((J z)⁻¹ * J z) f a := by
          rw [hJinvJ]; fin_cases a <;> simp [Matrix.one_apply]
    _ = ∑ ρ : Fin 4, (∑ f : Fin 4, riemann4 (pullbackSym2_4 Ξ g) z e f c d * (J z)⁻¹ f ρ) * J z ρ a := by
          simp only [Matrix.mul_apply, Fin.sum_univ_four]; ring
    _ = ∑ ρ : Fin 4, (∑ σ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
          (J z)⁻¹ e σ * riemann4 g (Ξ z) σ ρ μ ν * J z μ c * J z ν d) * J z ρ a := by
          refine Finset.sum_congr rfl fun ρ _ => by rw [hρ_id ρ]
    _ = ∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
          (J z)⁻¹ e σ * riemann4 g (Ξ z) σ ρ μ ν * J z ρ a * J z μ c * J z ν d := by
          simp only [Fin.sum_univ_four]; ring

/-- Pairwise `64`-term cancellation helper for contravariant `J⁻¹` derivative + `Γ_pb` term. -/
private lemma pair_cancel_contravariant
    (Jinv J : Matrix (Fin 4) (Fin 4) ℝ)
    (Γ_pb Γ_g : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (c e : Fin 4) (T : Fin 4 → ℝ) :
    (∑ σ : Fin 4,
      (-(∑ k : Fin 4, Γ_pb e c k * Jinv k σ) +
       (∑ α : Fin 4, ∑ lam : Fin 4, Jinv e lam * Γ_g lam α σ * J α c)) * T σ) +
    (∑ k : Fin 4, Γ_pb e c k * (∑ σ : Fin 4, Jinv k σ * T σ)) =
    ∑ α : Fin 4, J α c * (∑ σ : Fin 4, Jinv e σ * (∑ lam : Fin 4, Γ_g σ α lam * T lam)) := by
  simp only [Fin.sum_univ_four]; ring

/-- Pairwise `64`-term cancellation helper for covariant `J` derivative - `Γ_pb` term. -/
private lemma pair_cancel_covariant
    (J : Matrix (Fin 4) (Fin 4) ℝ)
    (Γ_pb Γ_g : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (c a : Fin 4) (T : Fin 4 → ℝ) :
    (∑ ρ : Fin 4, T ρ *
      ((∑ k : Fin 4, J ρ k * Γ_pb k c a) -
       (∑ α : Fin 4, ∑ lam : Fin 4, Γ_g ρ α lam * J α c * J lam a))) -
    (∑ k : Fin 4, Γ_pb k c a * (∑ ρ : Fin 4, T ρ * J ρ k)) =
    - ∑ α : Fin 4, J α c * (∑ ρ : Fin 4, (∑ lam : Fin 4, Γ_g lam α ρ * T lam) * J ρ a) := by
  simp only [Fin.sum_univ_four]; ring

/-- Forward `(1, 3)` covariant derivative pullback identity (gives `∇ Riem` pullback immediately). -/
theorem covDeriv13_pullbackSym2_4_eq
    {V U : Set Vec4} (hOpenV : IsOpen V) (hOpenU : IsOpen U)
    {Ξ : Vec4 → Vec4} (hΞ : ContDiffOn ℝ (⊤ : ℕ∞) Ξ V) (hMaps : MapsTo Ξ V U)
    {g : Sym2Field4} (hg : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) U)
    (hSymm : ∀ x ∈ U, (g x).IsSymm) (hdet_g : ∀ x ∈ U, (g x).det ≠ 0)
    {R : Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    (hR : ∀ σ ρ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => R x σ ρ μ ν) U)
    {z : Vec4} (hz : z ∈ V) (hdet_J : (jacobianMat4 Ξ z).det ≠ 0) (c e a b d : Fin 4) :
    let J := jacobianMat4 Ξ
    let R_pb : Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ := fun w e' a' b' d' =>
      ∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
        (J w)⁻¹ e' σ * R (Ξ w) σ ρ μ ν * J w ρ a' * J w μ b' * J w ν d'
    covDeriv13_4 (pullbackSym2_4 Ξ g) R_pb z c e a b d =
      ∑ α : Fin 4, ∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
        J z α c * (J z)⁻¹ e σ * covDeriv13_4 g R (Ξ z) α σ ρ μ ν *
          J z ρ a * J z μ b * J z ν d := by
  intro J R_pb
  have hxU : Ξ z ∈ U := hMaps hz
  have hgam := christoffel4_pullbackSym2_4_eq hOpenV hOpenU hΞ hMaps hg hSymm hdet_g hz hdet_J
  have hJ_sm := contDiffOn_jacobianMat4 hOpenV hΞ
  let V_nz : Set Vec4 := {w ∈ V | (J w).det ≠ 0}
  have hOpen_Vnz : IsOpen V_nz := by
    rw [isOpen_iff_mem_nhds]
    rintro w ⟨hwV, hwnz⟩
    have hcAt : ContinuousAt (fun u => (J u).det) w :=
      ((contDiffOn_matrix4_det hJ_sm).contDiffAt (hOpenV.mem_nhds hwV)).continuousAt
    exact Filter.inter_mem (hOpenV.mem_nhds hwV) (hcAt.eventually_ne hwnz)
  have hz_Vnz : z ∈ V_nz := ⟨hz, hdet_J⟩
  have hJd : ∀ μ p : Fin 4, DifferentiableAt ℝ (fun w => J w μ p) z := fun μ p =>
    ((hJ_sm μ p).contDiffAt (hOpenV.mem_nhds hz)).differentiableAt (by simp)
  have hJinv_d : ∀ p q : Fin 4, DifferentiableAt ℝ (fun w => (J w)⁻¹ p q) z := fun p q =>
    ((contDiffOn_matrix4_inv (fun i j => (hJ_sm i j).mono (fun _ hw => hw.1))
      (fun _ hw => hw.2) p q).contDiffAt (hOpen_Vnz.mem_nhds hz_Vnz)).differentiableAt (by simp)
  have hRd_U : ∀ σ ρ μ ν : Fin 4, DifferentiableAt ℝ (fun x => R x σ ρ μ ν) (Ξ z) :=
    fun σ ρ μ ν => ((hR σ ρ μ ν).contDiffAt (hOpenU.mem_nhds hxU)).differentiableAt (by simp)
  have hRd_V : ∀ σ ρ μ ν : Fin 4, DifferentiableAt ℝ (fun w => R (Ξ w) σ ρ μ ν) z :=
    fun σ ρ μ ν => (((hR σ ρ μ ν).comp hΞ hMaps).contDiffAt (hOpenV.mem_nhds hz)).differentiableAt (by simp)
  -- Differentiate each summand of R_pb
  have hpd_term : ∀ σ ρ μ ν : Fin 4,
      pderiv4 c (fun w => (J w)⁻¹ e σ * R (Ξ w) σ ρ μ ν * J w ρ a * J w μ b * J w ν d) z =
        pderiv4 c (fun w => (J w)⁻¹ e σ) z * R (Ξ z) σ ρ μ ν * J z ρ a * J z μ b * J z ν d +
        (J z)⁻¹ e σ * (∑ α : Fin 4, J z α c * pderiv4 α (fun x => R x σ ρ μ ν) (Ξ z)) *
          J z ρ a * J z μ b * J z ν d +
        (J z)⁻¹ e σ * R (Ξ z) σ ρ μ ν * pderiv4 c (fun w => J w ρ a) z * J z μ b * J z ν d +
        (J z)⁻¹ e σ * R (Ξ z) σ ρ μ ν * J z ρ a * pderiv4 c (fun w => J w μ b) z * J z ν d +
        (J z)⁻¹ e σ * R (Ξ z) σ ρ μ ν * J z ρ a * J z μ b * pderiv4 c (fun w => J w ν d) z := by
    intro σ ρ μ ν
    have d1 := (hJinv_d e σ).fun_mul (hRd_V σ ρ μ ν)
    have d2 := d1.fun_mul (hJd ρ a)
    have d3 := d2.fun_mul (hJd μ b)
    rw [pderiv4_mul d3 (hJd ν d) c, pderiv4_mul d2 (hJd μ b) c,
        pderiv4_mul d1 (hJd ρ a) c, pderiv4_mul (hJinv_d e σ) (hRd_V σ ρ μ ν) c,
        pderiv4_comp_vec4 hOpenV hΞ hz (hRd_U σ ρ μ ν) c]
    ring
  have hpd_Rpb :
      pderiv4 c (fun w => R_pb w e a b d) z =
        ∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
          pderiv4 c (fun w => (J w)⁻¹ e σ * R (Ξ w) σ ρ μ ν * J w ρ a * J w μ b * J w ν d) z := by
    dsimp only [R_pb]
    have hd_item : ∀ σ ρ μ ν : Fin 4, DifferentiableAt ℝ
        (fun w => (J w)⁻¹ e σ * R (Ξ w) σ ρ μ ν * J w ρ a * J w μ b * J w ν d) z :=
      fun σ ρ μ ν => ((((hJinv_d e σ).fun_mul (hRd_V σ ρ μ ν)).fun_mul (hJd ρ a)).fun_mul
        (hJd μ b)).fun_mul (hJd ν d)
    rw [pderiv4_sum univ (f := fun σ w => ∑ ρ, ∑ μ, ∑ ν,
        (J w)⁻¹ e σ * R (Ξ w) σ ρ μ ν * J w ρ a * J w μ b * J w ν d)
      (fun σ _ => DifferentiableAt.fun_sum fun ρ _ => DifferentiableAt.fun_sum fun μ _ =>
        DifferentiableAt.fun_sum fun ν _ => hd_item σ ρ μ ν) c]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [pderiv4_sum univ (f := fun ρ w => ∑ μ, ∑ ν,
        (J w)⁻¹ e σ * R (Ξ w) σ ρ μ ν * J w ρ a * J w μ b * J w ν d)
      (fun ρ _ => DifferentiableAt.fun_sum fun μ _ =>
        DifferentiableAt.fun_sum fun ν _ => hd_item σ ρ μ ν) c]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [pderiv4_sum univ (f := fun μ w => ∑ ν,
        (J w)⁻¹ e σ * R (Ξ w) σ ρ μ ν * J w ρ a * J w μ b * J w ν d)
      (fun μ _ => DifferentiableAt.fun_sum fun ν _ => hd_item σ ρ μ ν) c]
    refine Finset.sum_congr rfl fun μ _ => ?_
    exact pderiv4_sum univ (f := fun ν w =>
      (J w)⁻¹ e σ * R (Ξ w) σ ρ μ ν * J w ρ a * J w μ b * J w ν d)
      (fun ν _ => hd_item σ ρ μ ν) c
  have hpd_Rpb' :
      pderiv4 c (fun w => R_pb w e a b d) z =
        ∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
          ((-(∑ k : Fin 4, christoffel4 (pullbackSym2_4 Ξ g) z e c k * (J z)⁻¹ k σ) +
            (∑ α : Fin 4, ∑ lam : Fin 4, (J z)⁻¹ e lam * christoffel4 g (Ξ z) lam α σ * J z α c)) *
              R (Ξ z) σ ρ μ ν * J z ρ a * J z μ b * J z ν d +
          (J z)⁻¹ e σ * (∑ α : Fin 4, J z α c * pderiv4 α (fun x => R x σ ρ μ ν) (Ξ z)) *
            J z ρ a * J z μ b * J z ν d +
          (J z)⁻¹ e σ * R (Ξ z) σ ρ μ ν *
            ((∑ k : Fin 4, J z ρ k * christoffel4 (pullbackSym2_4 Ξ g) z k c a) -
             (∑ α : Fin 4, ∑ lam : Fin 4, christoffel4 g (Ξ z) ρ α lam * J z α c * J z lam a)) *
            J z μ b * J z ν d +
          (J z)⁻¹ e σ * R (Ξ z) σ ρ μ ν * J z ρ a *
            ((∑ k : Fin 4, J z μ k * christoffel4 (pullbackSym2_4 Ξ g) z k c b) -
             (∑ α : Fin 4, ∑ lam : Fin 4, christoffel4 g (Ξ z) μ α lam * J z α c * J z lam b)) *
            J z ν d +
          (J z)⁻¹ e σ * R (Ξ z) σ ρ μ ν * J z ρ a * J z μ b *
            ((∑ k : Fin 4, J z ν k * christoffel4 (pullbackSym2_4 Ξ g) z k c d) -
             (∑ α : Fin 4, ∑ lam : Fin 4, christoffel4 g (Ξ z) ν α lam * J z α c * J z lam d))) := by
    rw [hpd_Rpb]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun ρ _ =>
      Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
    rw [hpd_term σ ρ μ ν]
    dsimp only [J]
    rw [hgam.2.2 e c σ, hgam.2.1 ρ c a, hgam.2.1 μ c b, hgam.2.1 ν c d]
  unfold covDeriv13_4
  rw [hpd_Rpb']
  dsimp only [R_pb]
  -- Pairwise cancel Γ_pb using pair_cancel_contravariant and pair_cancel_covariant!
  set Γ_pb := christoffel4 (pullbackSym2_4 Ξ g) z
  set Γ_g := christoffel4 g (Ξ z)
  have hP0 := fun ρ μ ν : Fin 4 =>
    pair_cancel_contravariant (J z)⁻¹ (J z) Γ_pb Γ_g c e
      (fun σ => R (Ξ z) σ ρ μ ν * J z ρ a * J z μ b * J z ν d)
  have hP1 := fun σ μ ν : Fin 4 =>
    pair_cancel_covariant (J z) Γ_pb Γ_g c a
      (fun ρ => (J z)⁻¹ e σ * R (Ξ z) σ ρ μ ν * J z μ b * J z ν d)
  have hP2 := fun σ ρ ν : Fin 4 =>
    pair_cancel_covariant (J z) Γ_pb Γ_g c b
      (fun μ => (J z)⁻¹ e σ * R (Ξ z) σ ρ μ ν * J z ρ a * J z ν d)
  have hP3 := fun σ ρ μ : Fin 4 =>
    pair_cancel_covariant (J z) Γ_pb Γ_g c d
      (fun ν => (J z)⁻¹ e σ * R (Ξ z) σ ρ μ ν * J z ρ a * J z μ b)
  -- Sum hP0 over (ρ, μ, ν), hP1 over (σ, μ, ν), hP2 over (σ, ρ, ν), hP3 over (σ, ρ, μ):
  have hS0 := Finset.sum_congr (s₁ := univ) rfl fun ρ _ =>
    Finset.sum_congr (s₁ := univ) rfl fun μ _ =>
      Finset.sum_congr (s₁ := univ) rfl fun ν _ => hP0 ρ μ ν
  have hS1 := Finset.sum_congr (s₁ := univ) rfl fun σ _ =>
    Finset.sum_congr (s₁ := univ) rfl fun μ _ =>
      Finset.sum_congr (s₁ := univ) rfl fun ν _ => hP1 σ μ ν
  have hS2 := Finset.sum_congr (s₁ := univ) rfl fun σ _ =>
    Finset.sum_congr (s₁ := univ) rfl fun ρ _ =>
      Finset.sum_congr (s₁ := univ) rfl fun ν _ => hP2 σ ρ ν
  have hS3 := Finset.sum_congr (s₁ := univ) rfl fun σ _ =>
    Finset.sum_congr (s₁ := univ) rfl fun ρ _ =>
      Finset.sum_congr (s₁ := univ) rfl fun μ _ => hP3 σ ρ μ
  -- Abstract Matrix entries to plain functions Fin 4 → Fin 4 → ℝ so zero Matrix transparency issues occur
  let j : Fin 4 → Fin 4 → ℝ := fun p q => J z p q
  let jinv : Fin 4 → Fin 4 → ℝ := fun p q => (J z)⁻¹ p q
  let Rz : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ := fun σ ρ μ ν => R (Ξ z) σ ρ μ ν
  let dRz : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ :=
    fun α σ ρ μ ν => pderiv4 α (fun x => R x σ ρ μ ν) (Ξ z)
  have hsplit_core : ∀ (A0 A1 A2 A3 : Fin 4 → ℝ) (D : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ),
      (∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
        (A0 σ * Rz σ ρ μ ν * j ρ a * j μ b * j ν d +
         D σ ρ μ ν +
         jinv e σ * Rz σ ρ μ ν * A1 ρ * j μ b * j ν d +
         jinv e σ * Rz σ ρ μ ν * j ρ a * A2 μ * j ν d +
         jinv e σ * Rz σ ρ μ ν * j ρ a * j μ b * A3 ν)) +
      (∑ k : Fin 4, Γ_pb e c k * (∑ σ, ∑ ρ, ∑ μ, ∑ ν, jinv k σ * Rz σ ρ μ ν * j ρ a * j μ b * j ν d)) -
      (∑ k : Fin 4, Γ_pb k c a * (∑ σ, ∑ ρ, ∑ μ, ∑ ν, jinv e σ * Rz σ ρ μ ν * j ρ k * j μ b * j ν d)) -
      (∑ k : Fin 4, Γ_pb k c b * (∑ σ, ∑ ρ, ∑ μ, ∑ ν, jinv e σ * Rz σ ρ μ ν * j ρ a * j μ k * j ν d)) -
      (∑ k : Fin 4, Γ_pb k c d * (∑ σ, ∑ ρ, ∑ μ, ∑ ν, jinv e σ * Rz σ ρ μ ν * j ρ a * j μ b * j ν k)) =
      (∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4, D σ ρ μ ν) +
      (∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
        ((∑ σ : Fin 4, A0 σ * (Rz σ ρ μ ν * j ρ a * j μ b * j ν d)) +
         (∑ k : Fin 4, Γ_pb e c k * (∑ σ : Fin 4, jinv k σ * (Rz σ ρ μ ν * j ρ a * j μ b * j ν d))))) +
      (∑ σ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
        ((∑ ρ : Fin 4, (jinv e σ * Rz σ ρ μ ν * j μ b * j ν d) * A1 ρ) -
         (∑ k : Fin 4, Γ_pb k c a * (∑ ρ : Fin 4, (jinv e σ * Rz σ ρ μ ν * j μ b * j ν d) * j ρ k)))) +
      (∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ ν : Fin 4,
        ((∑ μ : Fin 4, (jinv e σ * Rz σ ρ μ ν * j ρ a * j ν d) * A2 μ) -
         (∑ k : Fin 4, Γ_pb k c b * (∑ μ : Fin 4, (jinv e σ * Rz σ ρ μ ν * j ρ a * j ν d) * j μ k)))) +
      (∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4,
        ((∑ ν : Fin 4, (jinv e σ * Rz σ ρ μ ν * j ρ a * j μ b) * A3 ν) -
         (∑ k : Fin 4, Γ_pb k c d * (∑ ν : Fin 4, (jinv e σ * Rz σ ρ μ ν * j ρ a * j μ b) * j ν k)))) := by
    intro A0 A1 A2 A3 D
    have hsw_k4 : ∀ (F : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ),
        (∑ k : Fin 4, ∑ s1 : Fin 4, ∑ s2 : Fin 4, ∑ s3 : Fin 4, ∑ s4 : Fin 4, F k s1 s2 s3 s4) =
        (∑ s1 : Fin 4, ∑ s2 : Fin 4, ∑ s3 : Fin 4, ∑ s4 : Fin 4, ∑ k : Fin 4, F k s1 s2 s3 s4) := by
      intro F
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s1 _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s2 _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s3 _ => Finset.sum_comm
    have hsw_s0 : ∀ (G : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ),
        (∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4, G σ ρ μ ν) =
        (∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4, G σ ρ μ ν) := by
      intro G
      trans (∑ ρ : Fin 4, ∑ σ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4, G σ ρ μ ν)
      · refine Finset.sum_congr rfl fun ρ _ => ?_
        trans (∑ μ : Fin 4, ∑ σ : Fin 4, ∑ ν : Fin 4, G σ ρ μ ν)
        · refine Finset.sum_congr rfl fun μ _ => Finset.sum_comm
        · exact Finset.sum_comm
      · exact Finset.sum_comm
    have hsw_s1 : ∀ (G : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ),
        (∑ σ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, G σ ρ μ ν) =
        (∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4, G σ ρ μ ν) := by
      intro G; refine Finset.sum_congr rfl fun σ _ => ?_
      trans (∑ μ : Fin 4, ∑ ρ : Fin 4, ∑ ν : Fin 4, G σ ρ μ ν)
      · refine Finset.sum_congr rfl fun μ _ => Finset.sum_comm
      · exact Finset.sum_comm
    have hsw_s2 : ∀ (G : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ),
        (∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ ν : Fin 4, ∑ μ : Fin 4, G σ ρ μ ν) =
        (∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4, G σ ρ μ ν) := by
      intro G; refine Finset.sum_congr rfl fun σ _ =>
        Finset.sum_congr rfl fun ρ _ => Finset.sum_comm
    have hsw_3 : ∀ (F : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ),
        (∑ s1 : Fin 4, ∑ s2 : Fin 4, ∑ s3 : Fin 4, ∑ k : Fin 4, ∑ s4 : Fin 4, F s1 s2 s3 k s4) =
        (∑ s1 : Fin 4, ∑ s2 : Fin 4, ∑ s3 : Fin 4, ∑ s4 : Fin 4, ∑ k : Fin 4, F s1 s2 s3 k s4) := by
      intro F
      refine Finset.sum_congr rfl fun s1 _ => Finset.sum_congr rfl fun s2 _ =>
        Finset.sum_congr rfl fun s3 _ => Finset.sum_comm
    simp only [Finset.mul_sum]
    conv_lhs =>
      rw [hsw_k4 (fun k σ ρ μ ν => Γ_pb e c k * (jinv k σ * Rz σ ρ μ ν * j ρ a * j μ b * j ν d)),
          hsw_k4 (fun k σ ρ μ ν => Γ_pb k c a * (jinv e σ * Rz σ ρ μ ν * j ρ k * j μ b * j ν d)),
          hsw_k4 (fun k σ ρ μ ν => Γ_pb k c b * (jinv e σ * Rz σ ρ μ ν * j ρ a * j μ k * j ν d)),
          hsw_k4 (fun k σ ρ μ ν => Γ_pb k c d * (jinv e σ * Rz σ ρ μ ν * j ρ a * j μ b * j ν k))]
    conv_rhs =>
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [hsw_3 (fun ρ μ ν k σ => Γ_pb e c k * (jinv k σ * (Rz σ ρ μ ν * j ρ a * j μ b * j ν d))),
          hsw_3 (fun σ μ ν k ρ => Γ_pb k c a * (jinv e σ * Rz σ ρ μ ν * j μ b * j ν d * j ρ k)),
          hsw_3 (fun σ ρ ν k μ => Γ_pb k c b * (jinv e σ * Rz σ ρ μ ν * j ρ a * j ν d * j μ k)),
          hsw_3 (fun σ ρ μ k ν => Γ_pb k c d * (jinv e σ * Rz σ ρ μ ν * j ρ a * j μ b * j ν k))]
      rw [hsw_s0 (fun σ ρ μ ν => A0 σ * (Rz σ ρ μ ν * j ρ a * j μ b * j ν d)),
          hsw_s0 (fun σ ρ μ ν => ∑ k : Fin 4, Γ_pb e c k * (jinv k σ * (Rz σ ρ μ ν * j ρ a * j μ b * j ν d))),
          hsw_s1 (fun σ ρ μ ν => jinv e σ * Rz σ ρ μ ν * j μ b * j ν d * A1 ρ),
          hsw_s1 (fun σ ρ μ ν => ∑ k : Fin 4, Γ_pb k c a * (jinv e σ * Rz σ ρ μ ν * j μ b * j ν d * j ρ k)),
          hsw_s2 (fun σ ρ μ ν => jinv e σ * Rz σ ρ μ ν * j ρ a * j ν d * A2 μ),
          hsw_s2 (fun σ ρ μ ν => ∑ k : Fin 4, Γ_pb k c b * (jinv e σ * Rz σ ρ μ ν * j ρ a * j ν d * j μ k))]
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun ρ _ =>
      Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by
        simp only [Fin.sum_univ_four]; ring
  have hlhs_split := hsplit_core
    (fun σ => -(∑ k : Fin 4, Γ_pb e c k * (J z)⁻¹ k σ) +
      (∑ α : Fin 4, ∑ lam : Fin 4, (J z)⁻¹ e lam * Γ_g lam α σ * J z α c))
    (fun ρ => (∑ k : Fin 4, J z ρ k * Γ_pb k c a) -
      (∑ α : Fin 4, ∑ lam : Fin 4, Γ_g ρ α lam * J z α c * J z lam a))
    (fun μ => (∑ k : Fin 4, J z μ k * Γ_pb k c b) -
      (∑ α : Fin 4, ∑ lam : Fin 4, Γ_g μ α lam * J z α c * J z lam b))
    (fun ν => (∑ k : Fin 4, J z ν k * Γ_pb k c d) -
      (∑ α : Fin 4, ∑ lam : Fin 4, Γ_g ν α lam * J z α c * J z lam d))
    (fun σ ρ μ ν => (J z)⁻¹ e σ * (∑ α : Fin 4, J z α c * dRz α σ ρ μ ν) *
      J z ρ a * J z μ b * J z ν d)
  dsimp only [j, jinv, Rz, dRz] at hlhs_split
  rw [hlhs_split, hS0, hS1, hS2, hS3]
  -- Now reassemble RHS cleanly via an opaque B0..B3 helper so ∑ lam stays untouched!
  have hrhs_core :
      ∀ (B0 B1 B2 B3 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ),
      (∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
        jinv e σ * (∑ α : Fin 4, j α c * dRz α σ ρ μ ν) * j ρ a * j μ b * j ν d) +
      (∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
        ∑ α : Fin 4, j α c * (∑ σ : Fin 4, jinv e σ * B0 α σ ρ μ ν)) +
      (∑ σ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
        - ∑ α : Fin 4, j α c * (∑ ρ : Fin 4, B1 α σ ρ μ ν * j ρ a)) +
      (∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ ν : Fin 4,
        - ∑ α : Fin 4, j α c * (∑ μ : Fin 4, B2 α σ ρ μ ν * j μ b)) +
      (∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4,
        - ∑ α : Fin 4, j α c * (∑ ν : Fin 4, B3 α σ ρ μ ν * j ν d)) =
      ∑ α : Fin 4, ∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
        (jinv e σ * (j α c * dRz α σ ρ μ ν) * j ρ a * j μ b * j ν d +
         j α c * (jinv e σ * B0 α σ ρ μ ν) -
         j α c * (B1 α σ ρ μ ν * j ρ a) -
         j α c * (B2 α σ ρ μ ν * j μ b) -
         j α c * (B3 α σ ρ μ ν * j ν d)) := by
    intro B0 B1 B2 B3
    have hsw_a : ∀ (H : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ),
        (∑ s1 : Fin 4, ∑ s2 : Fin 4, ∑ s3 : Fin 4, ∑ α : Fin 4, ∑ s4 : Fin 4, H α s1 s2 s3 s4) =
        (∑ α : Fin 4, ∑ s1 : Fin 4, ∑ s2 : Fin 4, ∑ s3 : Fin 4, ∑ s4 : Fin 4, H α s1 s2 s3 s4) := by
      intro H
      trans (∑ s1 : Fin 4, ∑ s2 : Fin 4, ∑ α : Fin 4, ∑ s3 : Fin 4, ∑ s4 : Fin 4, H α s1 s2 s3 s4)
      · refine Finset.sum_congr rfl fun s1 _ => Finset.sum_congr rfl fun s2 _ => Finset.sum_comm
      · trans (∑ s1 : Fin 4, ∑ α : Fin 4, ∑ s2 : Fin 4, ∑ s3 : Fin 4, ∑ s4 : Fin 4, H α s1 s2 s3 s4)
        · refine Finset.sum_congr rfl fun s1 _ => Finset.sum_comm
        · exact Finset.sum_comm
    have hsw_a0 : ∀ (H : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ),
        (∑ s1 : Fin 4, ∑ s2 : Fin 4, ∑ s3 : Fin 4, ∑ s4 : Fin 4, ∑ α : Fin 4, H α s1 s2 s3 s4) =
        (∑ α : Fin 4, ∑ s1 : Fin 4, ∑ s2 : Fin 4, ∑ s3 : Fin 4, ∑ s4 : Fin 4, H α s1 s2 s3 s4) := by
      intro H
      trans (∑ s1 : Fin 4, ∑ s2 : Fin 4, ∑ s3 : Fin 4, ∑ α : Fin 4, ∑ s4 : Fin 4, H α s1 s2 s3 s4)
      · refine Finset.sum_congr rfl fun s1 _ => Finset.sum_congr rfl fun s2 _ =>
          Finset.sum_congr rfl fun s3 _ => Finset.sum_comm
      · exact hsw_a H
    have hr0 : ∀ (G : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ),
        (∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4, G σ ρ μ ν) =
        (∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4, G σ ρ μ ν) := by
      intro G
      trans (∑ ρ : Fin 4, ∑ σ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4, G σ ρ μ ν)
      · refine Finset.sum_congr rfl fun ρ _ => ?_
        trans (∑ μ : Fin 4, ∑ σ : Fin 4, ∑ ν : Fin 4, G σ ρ μ ν)
        · refine Finset.sum_congr rfl fun μ _ => Finset.sum_comm
        · exact Finset.sum_comm
      · exact Finset.sum_comm
    have hr1 : ∀ (G : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ),
        (∑ σ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, G σ ρ μ ν) =
        (∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4, G σ ρ μ ν) := by
      intro G; refine Finset.sum_congr rfl fun σ _ => ?_
      trans (∑ μ : Fin 4, ∑ ρ : Fin 4, ∑ ν : Fin 4, G σ ρ μ ν)
      · refine Finset.sum_congr rfl fun μ _ => Finset.sum_comm
      · exact Finset.sum_comm
    have hr2 : ∀ (G : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ),
        (∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ ν : Fin 4, ∑ μ : Fin 4, G σ ρ μ ν) =
        (∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4, G σ ρ μ ν) := by
      intro G; refine Finset.sum_congr rfl fun σ _ =>
        Finset.sum_congr rfl fun ρ _ => Finset.sum_comm
    simp only [Finset.mul_sum, Finset.sum_mul, Finset.sum_neg_distrib]
    conv_lhs =>
      rw [hsw_a0 (fun α σ ρ μ ν => jinv e σ * (j α c * dRz α σ ρ μ ν) * j ρ a * j μ b * j ν d),
          hsw_a (fun α ρ μ ν σ => j α c * (jinv e σ * B0 α σ ρ μ ν)),
          hsw_a (fun α σ μ ν ρ => j α c * (B1 α σ ρ μ ν * j ρ a)),
          hsw_a (fun α σ ρ ν μ => j α c * (B2 α σ ρ μ ν * j μ b)),
          hsw_a (fun α σ ρ μ ν => j α c * (B3 α σ ρ μ ν * j ν d))]
    simp only [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    conv_lhs =>
      simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib]
      rw [hr0 (fun σ ρ μ ν => j α c * (jinv e σ * B0 α σ ρ μ ν)),
          hr1 (fun σ ρ μ ν => j α c * (B1 α σ ρ μ ν * j ρ a)),
          hr2 (fun σ ρ μ ν => j α c * (B2 α σ ρ μ ν * j μ b))]
    simp only [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun ρ _ =>
      Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring
  have hrhs := hrhs_core
    (fun α σ ρ μ ν => ∑ lam : Fin 4, Γ_g σ α lam * (R (Ξ z) lam ρ μ ν * J z ρ a * J z μ b * J z ν d))
    (fun α σ ρ μ ν => ∑ lam : Fin 4, Γ_g lam α ρ * ((J z)⁻¹ e σ * R (Ξ z) σ lam μ ν * J z μ b * J z ν d))
    (fun α σ ρ μ ν => ∑ lam : Fin 4, Γ_g lam α μ * ((J z)⁻¹ e σ * R (Ξ z) σ ρ lam ν * J z ρ a * J z ν d))
    (fun α σ ρ μ ν => ∑ lam : Fin 4, Γ_g lam α ν * ((J z)⁻¹ e σ * R (Ξ z) σ ρ μ lam * J z ρ a * J z μ b))
  dsimp only [j, jinv, Rz, dRz] at hrhs
  rw [hrhs]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun σ _ =>
    Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun μ _ =>
      Finset.sum_congr rfl fun ν _ => ?_
  simp only [Fin.sum_univ_four]
  ring

/-- Forward `(1, 4)` covariant derivative pullback identity (gives `∇² Riem` pullback immediately). -/
theorem covDeriv14_pullbackSym2_4_eq
    {V U : Set Vec4} (hOpenV : IsOpen V) (hOpenU : IsOpen U)
    {Ξ : Vec4 → Vec4} (hΞ : ContDiffOn ℝ (⊤ : ℕ∞) Ξ V) (hMaps : MapsTo Ξ V U)
    {g : Sym2Field4} (hg : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) U)
    (hSymm : ∀ x ∈ U, (g x).IsSymm) (hdet_g : ∀ x ∈ U, (g x).det ≠ 0)
    {S : Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    (hS : ∀ α σ ρ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => S x α σ ρ μ ν) U)
    {z : Vec4} (hz : z ∈ V) (hdet_J : (jacobianMat4 Ξ z).det ≠ 0) (f c e a b d : Fin 4) :
    let J := jacobianMat4 Ξ
    let S_pb : Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ := fun w c' e' a' b' d' =>
      ∑ α : Fin 4, ∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
        J w α c' * (J w)⁻¹ e' σ * S (Ξ w) α σ ρ μ ν * J w ρ a' * J w μ b' * J w ν d'
    covDeriv14_4 (pullbackSym2_4 Ξ g) S_pb z f c e a b d =
      ∑ β : Fin 4, ∑ α : Fin 4, ∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
        J z β f * J z α c * (J z)⁻¹ e σ * covDeriv14_4 g S (Ξ z) β α σ ρ μ ν *
          J z ρ a * J z μ b * J z ν d := by
  intro J S_pb
  -- Notice: for each fixed α, define R_α x σ ρ μ ν := S x α σ ρ μ ν!
  -- Then S_pb w c' e' a' b' d' = ∑ α, J w α c' * R_α_pb w e' a' b' d'!
  -- Using covDeriv13_pullbackSym2_4_eq on R_α reduces covDeriv14_pullbackSym2_4_eq to 1 covariant slot c' in 25 lines!!
  have hxU : Ξ z ∈ U := hMaps hz
  have hgam := christoffel4_pullbackSym2_4_eq hOpenV hOpenU hΞ hMaps hg hSymm hdet_g hz hdet_J
  have hJ_sm := contDiffOn_jacobianMat4 hOpenV hΞ
  let V_nz : Set Vec4 := {w ∈ V | (J w).det ≠ 0}
  have hOpen_Vnz : IsOpen V_nz := by
    rw [isOpen_iff_mem_nhds]
    rintro w ⟨hwV, hwnz⟩
    have hcAt : ContinuousAt (fun u => (J u).det) w :=
      ((contDiffOn_matrix4_det hJ_sm).contDiffAt (hOpenV.mem_nhds hwV)).continuousAt
    exact Filter.inter_mem (hOpenV.mem_nhds hwV) (hcAt.eventually_ne hwnz)
  have hz_Vnz : z ∈ V_nz := ⟨hz, hdet_J⟩
  let R_pb : Fin 4 → Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ := fun α w e' a' b' d' =>
    ∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
      (J w)⁻¹ e' σ * S (Ξ w) α σ ρ μ ν * J w ρ a' * J w μ b' * J w ν d'
  have hSpb_eq : ∀ w c' e' a' b' d',
      S_pb w c' e' a' b' d' = ∑ α : Fin 4, J w α c' * R_pb α w e' a' b' d' := by
    intro w c' e' a' b' d'
    dsimp [S_pb, R_pb]
    refine Finset.sum_congr rfl fun α _ => ?_
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun ρ _ =>
      Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring
  have hJd : ∀ α c' : Fin 4, DifferentiableAt ℝ (fun w => J w α c') z := fun α c' =>
    ((hJ_sm α c').contDiffAt (hOpenV.mem_nhds hz)).differentiableAt (by simp)
  have hRpb_sm : ∀ α : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun w => R_pb α w e a b d) V_nz := by
    intro α
    exact ContDiffOn.sum fun σ _ => ContDiffOn.sum fun ρ _ =>
      ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
        ((((contDiffOn_matrix4_inv (fun i j => (hJ_sm i j).mono (fun _ hw => hw.1))
              (fun _ hw => hw.2) e σ).mul
            (((hS α σ ρ μ ν).comp hΞ hMaps).mono (fun _ hw => hw.1))).mul
            ((hJ_sm ρ a).mono (fun _ hw => hw.1))).mul
            ((hJ_sm μ b).mono (fun _ hw => hw.1))).mul
            ((hJ_sm ν d).mono (fun _ hw => hw.1))
  have hRpb_d : ∀ α : Fin 4, DifferentiableAt ℝ (fun w => R_pb α w e a b d) z := fun α =>
    ((hRpb_sm α).contDiffAt (hOpen_Vnz.mem_nhds hz_Vnz)).differentiableAt (by simp)
  have hcov13_α : ∀ α : Fin 4,
      covDeriv13_4 (pullbackSym2_4 Ξ g) (R_pb α) z f e a b d =
        ∑ β : Fin 4, ∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
          J z β f * (J z)⁻¹ e σ * covDeriv13_4 g (fun x s r m n => S x α s r m n) (Ξ z) β σ ρ μ ν *
            J z ρ a * J z μ b * J z ν d :=
    fun α => covDeriv13_pullbackSym2_4_eq hOpenV hOpenU hΞ hMaps hg hSymm hdet_g
      (fun s r m n => hS α s r m n) hz hdet_J f e a b d
  unfold covDeriv14_4
  have hpd_Spb : pderiv4 f (fun w => S_pb w c e a b d) z =
      ∑ α : Fin 4, (pderiv4 f (fun w => J w α c) z * R_pb α z e a b d +
        J z α c * pderiv4 f (fun w => R_pb α w e a b d) z) := by
    have hfn : (fun w => S_pb w c e a b d) = fun w => ∑ α : Fin 4, J w α c * R_pb α w e a b d := by
      ext w; exact hSpb_eq w c e a b d
    rw [hfn, pderiv4_sum univ (f := fun α w => J w α c * R_pb α w e a b d)
      (fun α _ => (hJd α c).fun_mul (hRpb_d α)) f]
    refine Finset.sum_congr rfl fun α _ => pderiv4_mul (hJd α c) (hRpb_d α) f
  rw [hpd_Spb]
  simp_rw [hSpb_eq z]
  -- Group into ∑ α, J z α c * covDeriv13_4 g_pb (R_pb α) z f e a b d + pair_cancel_covariant on c!
  have hre :
      (∑ α : Fin 4, (pderiv4 f (fun w => J w α c) z * R_pb α z e a b d +
        J z α c * pderiv4 f (fun w => R_pb α w e a b d) z)) +
      (∑ lam : Fin 4, christoffel4 (pullbackSym2_4 Ξ g) z e f lam * (∑ α : Fin 4, J z α c * R_pb α z lam a b d)) -
      (∑ lam : Fin 4, christoffel4 (pullbackSym2_4 Ξ g) z lam f c * (∑ α : Fin 4, J z α lam * R_pb α z e a b d)) -
      (∑ lam : Fin 4, christoffel4 (pullbackSym2_4 Ξ g) z lam f a * (∑ α : Fin 4, J z α c * R_pb α z e lam b d)) -
      (∑ lam : Fin 4, christoffel4 (pullbackSym2_4 Ξ g) z lam f b * (∑ α : Fin 4, J z α c * R_pb α z e a lam d)) -
      (∑ lam : Fin 4, christoffel4 (pullbackSym2_4 Ξ g) z lam f d * (∑ α : Fin 4, J z α c * R_pb α z e a b lam)) =
      (∑ α : Fin 4, J z α c * covDeriv13_4 (pullbackSym2_4 Ξ g) (R_pb α) z f e a b d) +
      ((∑ α : Fin 4, R_pb α z e a b d *
          ((∑ lam : Fin 4, J z α lam * christoffel4 (pullbackSym2_4 Ξ g) z lam f c) -
           (∑ β : Fin 4, ∑ lam : Fin 4, christoffel4 g (Ξ z) α β lam * J z β f * J z lam c))) -
       (∑ lam : Fin 4, christoffel4 (pullbackSym2_4 Ξ g) z lam f c *
          (∑ α : Fin 4, R_pb α z e a b d * J z α lam))) := by
    have hpdJ : (∑ α : Fin 4, (pderiv4 f (fun w => J w α c) z * R_pb α z e a b d +
        J z α c * pderiv4 f (fun w => R_pb α w e a b d) z)) =
      ∑ α : Fin 4, (((∑ lam : Fin 4, J z α lam * christoffel4 (pullbackSym2_4 Ξ g) z lam f c) -
        (∑ β : Fin 4, ∑ lam : Fin 4, christoffel4 g (Ξ z) α β lam * J z β f * J z lam c)) *
          R_pb α z e a b d +
        J z α c * pderiv4 f (fun w => R_pb α w e a b d) z) := by
      refine Finset.sum_congr rfl fun α _ => ?_
      dsimp only [J]
      rw [hgam.2.1 α f c]
    rw [hpdJ]
    unfold covDeriv13_4
    simp only [Fin.sum_univ_four]
    ring
  rw [hre, pair_cancel_covariant (J z) (christoffel4 (pullbackSym2_4 Ξ g) z)
        (christoffel4 g (Ξ z)) f c (fun α => R_pb α z e a b d)]
  simp_rw [hcov13_α]
  dsimp only [R_pb]
  -- Now pull ∑ β out to the front so inside fixed (β, α) we combine on each (σ, ρ, μ, ν)!
  have h1 :
      (∑ α : Fin 4, J z α c *
        (∑ β : Fin 4, ∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
          J z β f * (J z)⁻¹ e σ *
            covDeriv13_4 g (fun x s r m n => S x α s r m n) (Ξ z) β σ ρ μ ν *
            J z ρ a * J z μ b * J z ν d)) =
      ∑ β : Fin 4, ∑ α : Fin 4, ∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
        J z β f * J z α c * (J z)⁻¹ e σ *
          covDeriv13_4 g (fun x s r m n => S x α s r m n) (Ξ z) β σ ρ μ ν *
          J z ρ a * J z μ b * J z ν d := by
    trans (∑ α : Fin 4, ∑ β : Fin 4, ∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
      J z β f * J z α c * (J z)⁻¹ e σ *
        covDeriv13_4 g (fun x s r m n => S x α s r m n) (Ξ z) β σ ρ μ ν *
        J z ρ a * J z μ b * J z ν d)
    · refine Finset.sum_congr rfl fun α _ => by
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun σ _ =>
          Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun μ _ =>
            Finset.sum_congr rfl fun ν _ => by ring
    · exact Finset.sum_comm
  have h2 :
      - ∑ β : Fin 4, J z β f *
          (∑ α : Fin 4,
            (∑ lam : Fin 4, christoffel4 g (Ξ z) lam β α *
              (∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
                (J z)⁻¹ e σ * S (Ξ z) lam σ ρ μ ν * J z ρ a * J z μ b * J z ν d)) * J z α c) =
      - ∑ β : Fin 4, ∑ α : Fin 4, ∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
          J z β f * J z α c * (J z)⁻¹ e σ *
            (∑ lam : Fin 4, christoffel4 g (Ξ z) lam β α * S (Ξ z) lam σ ρ μ ν) *
            J z ρ a * J z μ b * J z ν d := by
    congr 1; refine Finset.sum_congr rfl fun β _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    simp only [Finset.mul_sum, Finset.sum_mul]
    have hsw : ∀ (F : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ),
        (∑ lam : Fin 4, ∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4, F lam σ ρ μ ν) =
        (∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ lam : Fin 4, F lam σ ρ μ ν) := by
      intro F
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun μ _ => Finset.sum_comm
    rw [hsw]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun ρ _ =>
      Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ =>
        Finset.sum_congr rfl fun lam _ => by ring
  rw [h1, h2]
  simp only [← sub_eq_add_neg, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ =>
    Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun ρ _ =>
      Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
  unfold covDeriv13_4
  ring



/-! ### Part 3: Iterated Metric Lie Derivatives, Flow Pullback Derivatives, and Horizon Jet Flatness -/

/-- Iterated metric Lie derivative `(ℒ_Z)^m g` on `ℝ⁴`:
`iterLieMetric4 0 Z g = g` and `iterLieMetric4 (m + 1) Z g = lieDerivMetric4 Z (iterLieMetric4 m Z g)`. -/
def iterLieMetric4 : ℕ → VecField4 → Sym2Field4 → Sym2Field4
  | 0, _, g => g
  | m + 1, Z, g => lieDerivMetric4 Z (iterLieMetric4 m Z g)

@[simp] lemma iterLieMetric4_zero (Z : VecField4) (g : Sym2Field4) :
    iterLieMetric4 0 Z g = g := rfl

@[simp] lemma iterLieMetric4_succ (m : ℕ) (Z : VecField4) (g : Sym2Field4) :
    iterLieMetric4 (m + 1) Z g = lieDerivMetric4 Z (iterLieMetric4 m Z g) := rfl

lemma contDiffOn_lieDerivMetric4 {U : Set Vec4} (hOpen : IsOpen U)
    {Z : VecField4} (hZ : ContDiffOn ℝ (⊤ : ℕ∞) Z U)
    {S : Sym2Field4} (hS : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => S x μ ν) U) :
    ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => lieDerivMetric4 Z S x μ ν) U := by
  have hZc : ∀ σ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => Z x σ) U := fun σ =>
    (contDiffOn_const (c := EuclideanSpace.proj (𝕜 := ℝ) σ)).clm_apply hZ
  intro μ ν
  unfold lieDerivMetric4
  exact ((ContDiffOn.sum fun σ _ => (hZc σ).mul (contDiffOn_pderiv4_of_isOpen hOpen (hS μ ν) σ)).add
    (ContDiffOn.sum fun σ _ => (hS σ ν).mul (contDiffOn_pderiv4_of_isOpen hOpen (hZc σ) μ))).add
    (ContDiffOn.sum fun σ _ => (hS μ σ).mul (contDiffOn_pderiv4_of_isOpen hOpen (hZc σ) ν))

lemma contDiffOn_iterLieMetric4 {U : Set Vec4} (hOpen : IsOpen U)
    {Z : VecField4} (hZ : ContDiffOn ℝ (⊤ : ℕ∞) Z U)
    {g : Sym2Field4} (hg : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) U) :
    ∀ (m : ℕ) (μ ν : Fin 4), ContDiffOn ℝ (⊤ : ℕ∞) (fun x => iterLieMetric4 m Z g x μ ν) U
  | 0, μ, ν => hg μ ν
  | m + 1, μ, ν => contDiffOn_lieDerivMetric4 hOpen hZ (contDiffOn_iterLieMetric4 hOpen hZ hg m) μ ν

/-- Iterated partial derivatives `iterPderiv4 α f` preserve all-order transverse `L₀`-jet vanishing
along `H = {z ∈ U | r_aff z = 0}`. -/
lemma all_transverse_jets_iterPderiv4_eq_zero
    {U H : Set Vec4} (hOpen : IsOpen U)
    {L₀ : VecField4} {r_aff : Vec4 → ℝ}
    (hH_ra : H = {z ∈ U | r_aff z = 0})
    (hL₀_sm : ContDiffOn ℝ (⊤ : ℕ∞) L₀ U)
    (hra_sm : ContDiffOn ℝ (⊤ : ℕ∞) r_aff U)
    (hL₀_cal : ∀ x ∈ H, ∑ μ : Fin 4, L₀ x μ * pderiv4 μ r_aff x = 1)
    {f : Vec4 → ℝ} (hf_sm : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (hjets : ∀ j : ℕ, ∀ x ∈ H, iterLieScalar4 j L₀ f x = 0) :
    ∀ (α : List (Fin 4)) (m : ℕ), ∀ x ∈ H, iterLieScalar4 m L₀ (iterPderiv4 α f) x = 0
  | [], m, x, hx => hjets m x hx
  | μ :: β, m, x, hx =>
      all_transverse_jets_pderiv4_eq_zero hOpen hH_ra hL₀_sm hra_sm hL₀_cal
        (contDiffOn_iterPderiv4 hOpen hf_sm β)
        (fun j y hy => all_transverse_jets_iterPderiv4_eq_zero hOpen hH_ra hL₀_sm hra_sm hL₀_cal
          hf_sm hjets β j y hy)
        m μ x hx

/-- Vanishing of all transverse `L₀`-jets of `ℒ_Z g` along `H` propagates to all higher metric Lie
derivatives `(ℒ_Z)^(m+1) g` (`∀ m : ℕ`) along `H`. -/
theorem all_transverse_jets_iterLieMetric4_succ_eq_zero
    {U H : Set Vec4} (hOpen : IsOpen U)
    {Z L₀ : VecField4} {r_aff : Vec4 → ℝ} {g : Sym2Field4}
    (hH_ra : H = {z ∈ U | r_aff z = 0})
    (hZ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Z U)
    (hL₀_sm : ContDiffOn ℝ (⊤ : ℕ∞) L₀ U)
    (hra_sm : ContDiffOn ℝ (⊤ : ℕ∞) r_aff U)
    (hg_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) U)
    (hL₀_cal : ∀ x ∈ H, ∑ μ : Fin 4, L₀ x μ * pderiv4 μ r_aff x = 1)
    (hjets1 : ∀ j : ℕ, ∀ x ∈ H, ∀ μ ν : Fin 4,
      iterLieScalar4 j L₀ (fun z => lieDerivMetric4 Z g z μ ν) x = 0) :
    ∀ (m j : ℕ), ∀ x ∈ H, ∀ μ ν : Fin 4,
      iterLieScalar4 j L₀ (fun z => iterLieMetric4 (m + 1) Z g z μ ν) x = 0 := by
  have hH_U : H ⊆ U := fun z hz => by rw [hH_ra] at hz; exact hz.1
  have hZc : ∀ σ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => Z x σ) U := fun σ =>
    (contDiffOn_const (c := EuclideanSpace.proj (𝕜 := ℝ) σ)).clm_apply hZ_sm
  intro m
  induction m with
  | zero =>
      intro j x hx μ ν
      exact hjets1 j x hx μ ν
  | succ m ih =>
      intro j x hx μ ν
      have hxU : x ∈ U := hH_U hx
      let S := iterLieMetric4 (m + 1) Z g
      have hS_sm : ∀ a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => S z a b) U :=
        contDiffOn_iterLieMetric4 hOpen hZ_sm hg_sm (m + 1)
      have hdS_jets : ∀ a b σ : Fin 4, ∀ k : ℕ, ∀ y ∈ H,
          iterLieScalar4 k L₀ (pderiv4 σ (fun z => S z a b)) y = 0 :=
        fun a b σ k y hy =>
          all_transverse_jets_pderiv4_eq_zero hOpen hH_ra hL₀_sm hra_sm hL₀_cal
            (hS_sm a b) (fun l w hw => ih l w hw a b) k σ y hy
      change iterLieScalar4 j L₀ (fun z =>
        (∑ σ : Fin 4, Z z σ * pderiv4 σ (fun w => S w μ ν) z) +
        (∑ σ : Fin 4, S z σ ν * pderiv4 μ (fun w => Z w σ) z) +
        (∑ σ : Fin 4, S z μ σ * pderiv4 ν (fun w => Z w σ) z)) x = 0
      have ht1_sm : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun z => ∑ σ : Fin 4, Z z σ * pderiv4 σ (fun w => S w μ ν) z) U :=
        ContDiffOn.sum fun σ _ => (hZc σ).mul (contDiffOn_pderiv4_of_isOpen hOpen (hS_sm μ ν) σ)
      have ht2_sm : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun z => ∑ σ : Fin 4, pderiv4 μ (fun w => Z w σ) z * S z σ ν) U :=
        ContDiffOn.sum fun σ _ => (contDiffOn_pderiv4_of_isOpen hOpen (hZc σ) μ).mul (hS_sm σ ν)
      have ht3_sm : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun z => ∑ σ : Fin 4, pderiv4 ν (fun w => Z w σ) z * S z μ σ) U :=
        ContDiffOn.sum fun σ _ => (contDiffOn_pderiv4_of_isOpen hOpen (hZc σ) ν).mul (hS_sm μ σ)
      have hcongr : EqOn
          (fun z => (∑ σ : Fin 4, Z z σ * pderiv4 σ (fun w => S w μ ν) z) +
            (∑ σ : Fin 4, S z σ ν * pderiv4 μ (fun w => Z w σ) z) +
            (∑ σ : Fin 4, S z μ σ * pderiv4 ν (fun w => Z w σ) z))
          (fun z => (∑ σ : Fin 4, Z z σ * pderiv4 σ (fun w => S w μ ν) z) +
            (∑ σ : Fin 4, pderiv4 μ (fun w => Z w σ) z * S z σ ν) +
            (∑ σ : Fin 4, pderiv4 ν (fun w => Z w σ) z * S z μ σ)) U := by
        intro z _; simp only [Fin.sum_univ_four]; ring
      rw [iterLieScalar4_congr_on_open hOpen j L₀ hcongr hxU,
          iterLieScalar4_add hOpen hL₀_sm (ht1_sm.add ht2_sm) ht3_sm j hxU,
          iterLieScalar4_add hOpen hL₀_sm ht1_sm ht2_sm j hxU]
      have hz1 : iterLieScalar4 j L₀
          (fun z => ∑ σ : Fin 4, Z z σ * pderiv4 σ (fun w => S w μ ν) z) x = 0 := by
        rw [iterLieScalar4_sum univ hOpen hL₀_sm
          (fun σ _ => (hZc σ).mul (contDiffOn_pderiv4_of_isOpen hOpen (hS_sm μ ν) σ)) j hxU]
        exact Finset.sum_eq_zero fun σ _ =>
          iterLieScalar4_mul_zero_of_le hOpen hL₀_sm j (hZc σ)
            (contDiffOn_pderiv4_of_isOpen hOpen (hS_sm μ ν) σ) hxU
            (fun k _ => hdS_jets μ ν σ k x hx)
      have hz2 : iterLieScalar4 j L₀
          (fun z => ∑ σ : Fin 4, pderiv4 μ (fun w => Z w σ) z * S z σ ν) x = 0 := by
        rw [iterLieScalar4_sum univ hOpen hL₀_sm
          (fun σ _ => (contDiffOn_pderiv4_of_isOpen hOpen (hZc σ) μ).mul (hS_sm σ ν)) j hxU]
        exact Finset.sum_eq_zero fun σ _ =>
          iterLieScalar4_mul_zero_of_le hOpen hL₀_sm j
            (contDiffOn_pderiv4_of_isOpen hOpen (hZc σ) μ) (hS_sm σ ν) hxU
            (fun k _ => ih k x hx σ ν)
      have hz3 : iterLieScalar4 j L₀
          (fun z => ∑ σ : Fin 4, pderiv4 ν (fun w => Z w σ) z * S z μ σ) x = 0 := by
        rw [iterLieScalar4_sum univ hOpen hL₀_sm
          (fun σ _ => (contDiffOn_pderiv4_of_isOpen hOpen (hZc σ) ν).mul (hS_sm μ σ)) j hxU]
        exact Finset.sum_eq_zero fun σ _ =>
          iterLieScalar4_mul_zero_of_le hOpen hL₀_sm j
            (contDiffOn_pderiv4_of_isOpen hOpen (hZc σ) ν) (hS_sm μ σ) hxU
            (fun k _ => ih k x hx μ σ)
      rw [hz1, hz2, hz3, add_zero, add_zero]

/-- Derivative of `θ ↦ pullbackSym2_4 (Φ θ) S x μ ν` along a smooth flow `Φ` generated by `Z`:
`d/dθ [((Φ θ)^* S)_x] = ((Φ θ)^* (ℒ_Z S))_x`. -/
theorem hasDerivAt_pullbackSym2_4_flow
    {U : Set Vec4} (hOpen : IsOpen U)
    {Z : VecField4} {Φ : ℝ → Vec4 → Vec4}
    (hΦ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Φ) ((Set.univ : Set ℝ) ×ˢ U))
    (hΦ_maps : ∀ θ : ℝ, MapsTo (Φ θ) U U)
    (hΦ_zero : ∀ z ∈ U, Φ 0 z = z)
    (hΦ_add : ∀ θ₁ θ₂ : ℝ, ∀ z ∈ U, Φ (θ₁ + θ₂) z = Φ θ₁ (Φ θ₂ z))
    (hΦ_gen : ∀ z ∈ U, ∀ σ : Fin 4, HasDerivAt (fun θ => Φ θ z σ) (Z z σ) 0)
    {S : Sym2Field4} (hS : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => S z μ ν) U)
    {x : Vec4} (hx : x ∈ U) (θ₀ : ℝ) (μ ν : Fin 4) :
    HasDerivAt (fun θ => pullbackSym2_4 (Φ θ) S x μ ν)
      (pullbackSym2_4 (Φ θ₀) (lieDerivMetric4 Z S) x μ ν) θ₀ := by
  have hOpenP : IsOpen ((Set.univ : Set ℝ) ×ˢ U) := isOpen_univ.prod hOpen
  have hΦ_diffAt : ∀ (t : ℝ) {z : Vec4}, z ∈ U → DifferentiableAt ℝ (Φ t) z := by
    intro t z hz
    have hd : DifferentiableAt ℝ (Function.uncurry Φ) (t, z) :=
      (hΦ_smooth.contDiffAt (hOpenP.mem_nhds ⟨trivial, hz⟩)).differentiableAt (by simp)
    exact hd.comp z (hasFDerivAt_prodMk_right (𝕜 := ℝ) t z).differentiableAt
  have hJ0 : ∀ y ∈ U, jacobianMat4 (Φ 0) y = 1 := by
    intro y hy
    ext ρ a
    let proj : Vec4 →L[ℝ] ℝ := innerSL ℝ (basisVec4 ρ)
    have hproj : ∀ v : Vec4, proj v = v ρ := fun v => by
      change @inner ℝ Vec4 _ (basisVec4 ρ) v = v ρ
      fin_cases ρ <;> simp [basisVec4, PiLp.inner_apply, EuclideanSpace.single]
    have hev : (fun z : Vec4 => Φ 0 z ρ) =ᶠ[nhds y] (fun z : Vec4 => proj z) := by
      filter_upwards [hOpen.mem_nhds hy] with z hz
      rw [hproj, hΦ_zero z hz]
    change pderiv4 a (fun z => Φ 0 z ρ) y = (1 : Matrix (Fin 4) (Fin 4) ℝ) ρ a
    unfold pderiv4
    rw [hev.fderiv_eq, proj.fderiv, hproj (basisVec4 a)]
    fin_cases ρ <;> fin_cases a <;> simp [basisVec4, EuclideanSpace.single]
  have hJ_deriv0 : ∀ y ∈ U, ∀ ρ a : Fin 4,
      HasDerivAt (fun h => jacobianMat4 (Φ h) y ρ a) (pderiv4 a (fun z => Z z ρ) y) 0 := by
    intro y hy ρ a
    let proj : Vec4 →L[ℝ] ℝ := innerSL ℝ (basisVec4 ρ)
    have hproj : ∀ v : Vec4, proj v = v ρ := fun v => by
      change @inner ℝ Vec4 _ (basisVec4 ρ) v = v ρ
      fin_cases ρ <;> simp [basisVec4, PiLp.inner_apply, EuclideanSpace.single]
    let F : ℝ × Vec4 → ℝ := proj ∘ Function.uncurry Φ
    have hF_val : ∀ h z, F (h, z) = Φ h z ρ := fun h z => hproj (Φ h z)
    have hF_cd : ContDiffOn ℝ (⊤ : ℕ∞) F ((Set.univ : Set ℝ) ×ˢ U) :=
      proj.contDiff.comp_contDiffOn hΦ_smooth
    have hF_at : ContDiffAt ℝ (⊤ : ℕ∞) F ((0 : ℝ), y) :=
      hF_cd.contDiffAt (hOpenP.mem_nhds ⟨trivial, hy⟩)
    have hsymm : IsSymmSndFDerivAt ℝ F ((0 : ℝ), y) := hF_at.isSymmSndFDerivAt (by simp)
    have hDF_diff : DifferentiableAt ℝ (fderiv ℝ F) ((0 : ℝ), y) :=
      (hF_at.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
    let ev_a : ((ℝ × Vec4) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), basisVec4 a)
    let ev_1 : ((ℝ × Vec4) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : Vec4))
    have h_eq1 : (fun h : ℝ => jacobianMat4 (Φ h) y ρ a) =
        fun h : ℝ => ev_a (fderiv ℝ F (h, y)) := by
      ext h
      change pderiv4 a (fun z => Φ h z ρ) y = _
      unfold pderiv4
      simp_rw [← hF_val]
      have hdiff : DifferentiableAt ℝ F (h, y) :=
        (hF_cd.contDiffAt (hOpenP.mem_nhds ⟨trivial, hy⟩)).differentiableAt (by simp)
      have hcomp : HasFDerivAt (fun z : Vec4 => F (h, z))
          ((fderiv ℝ F (h, y)).comp (ContinuousLinearMap.inr ℝ ℝ Vec4)) y :=
        hdiff.hasFDerivAt.comp y (hasFDerivAt_prodMk_right (𝕜 := ℝ) h y)
      rw [hcomp.fderiv]; rfl
    rw [h_eq1]
    have hZ_eq : (fun z : Vec4 => Z z ρ) =ᶠ[nhds y]
        (fun z : Vec4 => ev_1 (fderiv ℝ F ((0 : ℝ), z))) := by
      filter_upwards [hOpen.mem_nhds hy] with z hz
      have hdiff : DifferentiableAt ℝ F ((0 : ℝ), z) :=
        (hF_cd.contDiffAt (hOpenP.mem_nhds ⟨trivial, hz⟩)).differentiableAt (by simp)
      have hcomp : HasDerivAt (fun h : ℝ => F (h, z)) (fderiv ℝ F ((0 : ℝ), z) (1, 0)) (0 : ℝ) := by
        have hf : HasFDerivAt (fun h : ℝ => F (h, z))
            ((fderiv ℝ F ((0 : ℝ), z)).comp (ContinuousLinearMap.inl ℝ ℝ Vec4)) (0 : ℝ) :=
          hdiff.hasFDerivAt.comp (0 : ℝ) (hasFDerivAt_prodMk_left (𝕜 := ℝ) (0 : ℝ) z)
        simpa using hf.hasDerivAt
      simp_rw [hF_val] at hcomp
      exact (hΦ_gen z hz ρ).unique hcomp
    have hZ_pderiv : pderiv4 a (fun z => Z z ρ) y =
        fderiv ℝ (fderiv ℝ F) ((0 : ℝ), y) (0, basisVec4 a) (1, 0) := by
      unfold pderiv4
      rw [hZ_eq.fderiv_eq]
      have hcomp : HasFDerivAt (fun z : Vec4 => ev_1 (fderiv ℝ F ((0 : ℝ), z)))
          (ev_1.comp ((fderiv ℝ (fderiv ℝ F) ((0 : ℝ), y)).comp (ContinuousLinearMap.inr ℝ ℝ Vec4))) y :=
        ev_1.hasFDerivAt.comp y
          (hDF_diff.hasFDerivAt.comp y (hasFDerivAt_prodMk_right (𝕜 := ℝ) (0 : ℝ) y))
      rw [hcomp.fderiv]; rfl
    rw [hZ_pderiv, ← hsymm.eq ((1 : ℝ), (0 : Vec4)) ((0 : ℝ), basisVec4 a)]
    have hcomp_h : HasFDerivAt (fun h : ℝ => ev_a (fderiv ℝ F (h, y)))
        (ev_a.comp ((fderiv ℝ (fderiv ℝ F) ((0 : ℝ), y)).comp (ContinuousLinearMap.inl ℝ ℝ Vec4))) (0 : ℝ) :=
      ev_a.hasFDerivAt.comp (0 : ℝ)
        (hDF_diff.hasFDerivAt.comp (0 : ℝ) (hasFDerivAt_prodMk_left (𝕜 := ℝ) (0 : ℝ) y))
    simpa [ev_a] using hcomp_h.hasDerivAt
  have hPB_deriv0 : ∀ y ∈ U, ∀ α β : Fin 4,
      HasDerivAt (fun h => pullbackSym2_4 (Φ h) S y α β) (lieDerivMetric4 Z S y α β) 0 := by
    intro y hy α β
    have hΦ_vec_deriv : HasDerivAt (fun h => Φ h y) (Z y) 0 := by
      have hsum : HasDerivAt (fun h => ∑ σ : Fin 4, (Φ h y σ) • basisVec4 σ)
          (∑ σ : Fin 4, (Z y σ) • basisVec4 σ) 0 := by
        simpa [Finset.sum_fn] using HasDerivAt.sum
          (fun σ (_ : σ ∈ (univ : Finset (Fin 4))) => (hΦ_gen y hy σ).smul_const (basisVec4 σ))
      simpa [← vec4_eq_sum_basis] using hsum
    have hS_deriv : ∀ ρ τ : Fin 4,
        HasDerivAt (fun h => S (Φ h y) ρ τ)
          (∑ σ : Fin 4, Z y σ * pderiv4 σ (fun z => S z ρ τ) y) 0 := by
      intro ρ τ
      have hSd : DifferentiableAt ℝ (fun z => S z ρ τ) y :=
        ((hS ρ τ).contDiffAt (hOpen.mem_nhds hy)).differentiableAt (by simp)
      have hSd' : DifferentiableAt ℝ (fun z => S z ρ τ) (Φ 0 y) := by rwa [hΦ_zero y hy]
      have hc0 := hSd'.hasFDerivAt.comp_hasDerivAt 0 hΦ_vec_deriv
      rw [hΦ_zero y hy] at hc0
      have hlin : fderiv ℝ (fun z => S z ρ τ) y (Z y) =
          ∑ σ : Fin 4, Z y σ * pderiv4 σ (fun z => S z ρ τ) y := by
        conv_lhs => rw [vec4_eq_sum_basis (Z y)]
        rw [map_sum]; refine Finset.sum_congr rfl fun σ _ => by rw [map_smul, smul_eq_mul]; rfl
      rwa [hlin] at hc0
    have hfn : (fun h => pullbackSym2_4 (Φ h) S y α β) =
        fun h => ∑ ρ : Fin 4, ∑ τ : Fin 4,
          jacobianMat4 (Φ h) y ρ α * S (Φ h y) ρ τ * jacobianMat4 (Φ h) y τ β := by
      ext h; unfold pullbackSym2_4
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [hfn]
    have hterm : ∀ ρ τ : Fin 4,
        HasDerivAt
          (fun h => jacobianMat4 (Φ h) y ρ α * S (Φ h y) ρ τ * jacobianMat4 (Φ h) y τ β)
          ((pderiv4 α (fun z => Z z ρ) y * S (Φ 0 y) ρ τ +
            jacobianMat4 (Φ 0) y ρ α * (∑ σ : Fin 4, Z y σ * pderiv4 σ (fun z => S z ρ τ) y)) *
              jacobianMat4 (Φ 0) y τ β +
            (jacobianMat4 (Φ 0) y ρ α * S (Φ 0 y) ρ τ) * pderiv4 β (fun z => Z z τ) y) 0 :=
      fun ρ τ => ((hJ_deriv0 y hy ρ α).mul (hS_deriv ρ τ)).mul (hJ_deriv0 y hy τ β)
    have hsum2 : HasDerivAt
        (fun h => ∑ ρ : Fin 4, ∑ τ : Fin 4,
          jacobianMat4 (Φ h) y ρ α * S (Φ h y) ρ τ * jacobianMat4 (Φ h) y τ β)
        (∑ ρ : Fin 4, ∑ τ : Fin 4,
          ((pderiv4 α (fun z => Z z ρ) y * S (Φ 0 y) ρ τ +
            jacobianMat4 (Φ 0) y ρ α * (∑ σ : Fin 4, Z y σ * pderiv4 σ (fun z => S z ρ τ) y)) *
              jacobianMat4 (Φ 0) y τ β +
            (jacobianMat4 (Φ 0) y ρ α * S (Φ 0 y) ρ τ) * pderiv4 β (fun z => Z z τ) y)) 0 := by
      have hs := HasDerivAt.sum (u := (univ : Finset (Fin 4)))
        (fun ρ _ => by
          simpa [Finset.sum_fn] using HasDerivAt.sum (u := (univ : Finset (Fin 4)))
            (fun τ _ => hterm ρ τ))
      simpa [Finset.sum_fn] using hs
    convert hsum2 using 1
    rw [hJ0 y hy, hΦ_zero y hy]
    unfold lieDerivMetric4
    simp only [Matrix.one_apply, Fin.sum_univ_four]
    fin_cases α <;> fin_cases β <;> simp <;> ring
  have hJ_comp : ∀ (h θ : ℝ) {w : Vec4}, w ∈ U →
      jacobianMat4 (Φ (h + θ)) w = jacobianMat4 (Φ h) (Φ θ w) * jacobianMat4 (Φ θ) w := by
    intro h θ w hw
    ext m a; rw [Matrix.mul_apply]
    change pderiv4 a (fun z => Φ (h + θ) z m) w =
      ∑ b : Fin 4, pderiv4 b (fun z => Φ h z m) (Φ θ w) * pderiv4 a (fun z => Φ θ z b) w
    let proj : Vec4 →L[ℝ] ℝ := innerSL ℝ (basisVec4 m)
    have hproj : ∀ v : Vec4, proj v = v m := fun v => by
      change @inner ℝ Vec4 _ (basisVec4 m) v = v m
      fin_cases m <;> simp [basisVec4, PiLp.inner_apply, EuclideanSpace.single]
    have hev : (fun z : Vec4 => Φ (h + θ) z m) =ᶠ[nhds w] ((proj ∘ Φ h) ∘ Φ θ) := by
      filter_upwards [hOpen.mem_nhds hw] with z hz
      simp [Function.comp, hproj, hΦ_add h θ z hz]
    unfold pderiv4; rw [hev.fderiv_eq]
    have hy : Φ θ w ∈ U := hΦ_maps θ hw
    have hd1 : DifferentiableAt ℝ (proj ∘ Φ h) (Φ θ w) :=
      proj.differentiableAt.comp (Φ θ w) (hΦ_diffAt h hy)
    have hd2 : DifferentiableAt ℝ (Φ θ) w := hΦ_diffAt θ hw
    rw [fderiv_comp w hd1 hd2, ContinuousLinearMap.comp_apply]
    let v : Vec4 := fderiv ℝ (Φ θ) w (basisVec4 a)
    have hv_coord : ∀ b : Fin 4, v b = fderiv ℝ (fun z => Φ θ z b) w (basisVec4 a) := by
      intro b
      let pb : Vec4 →L[ℝ] ℝ := innerSL ℝ (basisVec4 b)
      have hpb : ∀ u : Vec4, pb u = u b := fun u => by
        change @inner ℝ Vec4 _ (basisVec4 b) u = u b
        fin_cases b <;> simp [basisVec4, PiLp.inner_apply, EuclideanSpace.single]
      have hfn : (fun z : Vec4 => Φ θ z b) = pb ∘ Φ θ := by ext z; exact (hpb (Φ θ z)).symm
      rw [hfn, fderiv_comp w pb.differentiableAt hd2, pb.fderiv, ContinuousLinearMap.comp_apply,
          hpb v]
    change fderiv ℝ (proj ∘ Φ h) (Φ θ w) v = _
    rw [vec4_eq_sum_basis v, map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_smul, smul_eq_mul, hv_coord b]
    have hfn_m : (fun z : Vec4 => Φ h z m) = proj ∘ Φ h := by ext z; exact (hproj (Φ h z)).symm
    rw [hfn_m]; ring
  have hy : Φ θ₀ x ∈ U := hΦ_maps θ₀ hx
  have hshift : ∀ h : ℝ,
      pullbackSym2_4 (Φ (h + θ₀)) S x μ ν =
        ∑ α : Fin 4, ∑ β : Fin 4,
          jacobianMat4 (Φ θ₀) x α μ * pullbackSym2_4 (Φ h) S (Φ θ₀ x) α β *
            jacobianMat4 (Φ θ₀) x β ν := by
    intro h
    have hmat : pullbackSym2_4 (Φ (h + θ₀)) S x =
        (jacobianMat4 (Φ θ₀) x).transpose * pullbackSym2_4 (Φ h) S (Φ θ₀ x) *
          jacobianMat4 (Φ θ₀) x := by
      unfold pullbackSym2_4
      rw [hJ_comp h θ₀ hx, hΦ_add h θ₀ x hx, Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]
    rw [hmat]; simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  have hd0 : HasDerivAt (fun h => pullbackSym2_4 (Φ (h + θ₀)) S x μ ν)
      (pullbackSym2_4 (Φ θ₀) (lieDerivMetric4 Z S) x μ ν) 0 := by
    simp_rw [hshift]
    have hs := HasDerivAt.sum (u := (univ : Finset (Fin 4)))
      (fun α _ => by
        simpa [Finset.sum_fn] using HasDerivAt.sum (u := (univ : Finset (Fin 4)))
          (fun β _ =>
            (((hPB_deriv0 (Φ θ₀ x) hy α β).const_mul (jacobianMat4 (Φ θ₀) x α μ)).mul_const
              (jacobianMat4 (Φ θ₀) x β ν))))
    convert (by simpa [Finset.sum_fn] using hs) using 1
    change ∑ j : Fin 4, (∑ i : Fin 4, jacobianMat4 (Φ θ₀) x i μ *
        lieDerivMetric4 Z S (Φ θ₀ x) i j) * jacobianMat4 (Φ θ₀) x j ν = _
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => by
      rw [Finset.sum_mul]
  have hsub : HasDerivAt (fun θ : ℝ => θ - θ₀) 1 θ₀ := by
    simpa using (hasDerivAt_id θ₀).sub_const θ₀
  have hcomp := hd0.comp_of_eq θ₀ hsub (sub_self θ₀).symm
  have hfn : ((fun h => pullbackSym2_4 (Φ (h + θ₀)) S x μ ν) ∘ fun θ => θ - θ₀) =
      fun θ => pullbackSym2_4 (Φ θ) S x μ ν := by
    ext θ; simp [Function.comp, sub_add_cancel]
  rw [hfn, mul_one] at hcomp
  exact hcomp

/-- Parametric `r`-partial derivative `∂_r G(r, w)` on `ℝ × Vec4` commutes with `iterPderiv4 β` in `w`,
and if `|G(r, w)| ≤ C_w * |r|^7` for all `r` near `0` at every `w ∈ V`, then on any compact
`[-r_max, r_max] × K_V ⊆ I × V`, `|iterPderiv4 β (fun w => G(r, w)) z| ≤ M * |r|^6`. -/
def pderivParamR (G : ℝ × Vec4 → ℝ) (p : ℝ × Vec4) : ℝ :=
  fderiv ℝ G p (1, 0)

def iterPderivParamR : ℕ → (ℝ × Vec4 → ℝ) → ℝ × Vec4 → ℝ
  | 0, G => G
  | k + 1, G => pderivParamR (iterPderivParamR k G)

lemma contDiffOn_iterPderivParamR {I_set : Set ℝ} {V : Set Vec4}
    (hOpenI : IsOpen I_set) (hOpenV : IsOpen V)
    {G : ℝ × Vec4 → ℝ} (hG : ContDiffOn ℝ (⊤ : ℕ∞) G (I_set ×ˢ V)) :
    ∀ k : ℕ, ContDiffOn ℝ (⊤ : ℕ∞) (iterPderivParamR k G) (I_set ×ˢ V)
  | 0 => hG
  | k + 1 => by
      have ih := contDiffOn_iterPderivParamR hOpenI hOpenV hG k
      let ev : ((ℝ × Vec4) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (1, 0)
      exact ev.contDiff.comp_contDiffOn (ih.fderiv_of_isOpen (hOpenI.prod hOpenV) (by simp))

lemma pderivParamR_comm_pderiv4 {I_set : Set ℝ} {V : Set Vec4}
    (hOpenI : IsOpen I_set) (hOpenV : IsOpen V)
    {G : ℝ × Vec4 → ℝ} (hG : ContDiffOn ℝ (⊤ : ℕ∞) G (I_set ×ˢ V))
    (a : Fin 4) {r : ℝ} (hr : r ∈ I_set) {w : Vec4} (hw : w ∈ V) :
    pderivParamR (fun p => pderiv4 a (fun u => G (p.1, u)) p.2) (r, w) =
      pderiv4 a (fun u => pderivParamR G (r, u)) w := by
  have hOpenP : IsOpen (I_set ×ˢ V) := hOpenI.prod hOpenV
  have hGat : ContDiffAt ℝ (⊤ : ℕ∞) G (r, w) := hG.contDiffAt (hOpenP.mem_nhds ⟨hr, hw⟩)
  have hsymm : IsSymmSndFDerivAt ℝ G (r, w) := hGat.isSymmSndFDerivAt (by simp)
  have hDG_diff : DifferentiableAt ℝ (fderiv ℝ G) (r, w) :=
    (hGat.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  let ev_a : ((ℝ × Vec4) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (0, basisVec4 a)
  let ev_r : ((ℝ × Vec4) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (1, 0)
  have heq_a : (fun p : ℝ × Vec4 => pderiv4 a (fun u => G (p.1, u)) p.2) =ᶠ[nhds (r, w)]
      (fun p => ev_a (fderiv ℝ G p)) := by
    filter_upwards [hOpenP.mem_nhds ⟨hr, hw⟩] with p hp
    unfold pderiv4
    have hd : DifferentiableAt ℝ G p := (hG.contDiffAt (hOpenP.mem_nhds hp)).differentiableAt (by simp)
    have hc : HasFDerivAt (fun u : Vec4 => G (p.1, u))
        ((fderiv ℝ G p).comp (ContinuousLinearMap.inr ℝ ℝ Vec4)) p.2 :=
      hd.hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2)
    rw [hc.fderiv]; rfl
  have hlhs : pderivParamR (fun p => pderiv4 a (fun u => G (p.1, u)) p.2) (r, w) =
      fderiv ℝ (fderiv ℝ G) (r, w) (1, 0) (0, basisVec4 a) := by
    unfold pderivParamR
    rw [heq_a.fderiv_eq]
    have hc : HasFDerivAt (fun p => ev_a (fderiv ℝ G p))
        (ev_a.comp (fderiv ℝ (fderiv ℝ G) (r, w))) (r, w) :=
      ev_a.hasFDerivAt.comp (r, w) hDG_diff.hasFDerivAt
    rw [hc.fderiv]; rfl
  have hrhs : pderiv4 a (fun u => pderivParamR G (r, u)) w =
      fderiv ℝ (fderiv ℝ G) (r, w) (0, basisVec4 a) (1, 0) := by
    unfold pderiv4
    change (fderiv ℝ (fun u => ev_r (fderiv ℝ G (r, u))) w) (basisVec4 a) = _
    have hc : HasFDerivAt (fun u : Vec4 => ev_r (fderiv ℝ G (r, u)))
        (ev_r.comp ((fderiv ℝ (fderiv ℝ G) (r, w)).comp (ContinuousLinearMap.inr ℝ ℝ Vec4))) w :=
      ev_r.hasFDerivAt.comp w (hDG_diff.hasFDerivAt.comp w (hasFDerivAt_prodMk_right (𝕜 := ℝ) r w))
    rw [hc.fderiv]; rfl
  rw [hlhs, hrhs, hsymm.eq (1, 0) (0, basisVec4 a)]

lemma contDiffOn_param_iterPderiv4 {I_set : Set ℝ} {V : Set Vec4}
    (hOpenI : IsOpen I_set) (hOpenV : IsOpen V)
    {G : ℝ × Vec4 → ℝ} (hG : ContDiffOn ℝ (⊤ : ℕ∞) G (I_set ×ˢ V)) :
    ∀ β : List (Fin 4),
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => iterPderiv4 β (fun u => G (p.1, u)) p.2)
        (I_set ×ˢ V)
  | [] => hG
  | a :: β => by
      have ih := contDiffOn_param_iterPderiv4 hOpenI hOpenV hG β
      have hOpenP : IsOpen (I_set ×ˢ V) := hOpenI.prod hOpenV
      let ev_a : ((ℝ × Vec4) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (0, basisVec4 a)
      have hsm : ContDiffOn ℝ (⊤ : ℕ∞) (fun p => ev_a (fderiv ℝ
          (fun q : ℝ × Vec4 => iterPderiv4 β (fun u => G (q.1, u)) q.2) p)) (I_set ×ˢ V) :=
        ev_a.contDiff.comp_contDiffOn (ih.fderiv_of_isOpen hOpenP (by simp))
      refine hsm.congr fun p hp => ?_
      dsimp only [iterPderiv4]
      unfold pderiv4
      have hd : DifferentiableAt ℝ (fun q : ℝ × Vec4 => iterPderiv4 β (fun u => G (q.1, u)) q.2) p :=
        (ih.contDiffAt (hOpenP.mem_nhds hp)).differentiableAt (by simp)
      have hc := hd.hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2)
      change (fderiv ℝ ((fun q : ℝ × Vec4 => iterPderiv4 β (fun u => G (q.1, u)) q.2) ∘
        fun u => (p.1, u)) p.2) (basisVec4 a) = _
      rw [hc.fderiv]; rfl

lemma iterPderivParamR_comm_iterPderiv4 {I_set : Set ℝ} {V : Set Vec4}
    (hOpenI : IsOpen I_set) (hOpenV : IsOpen V)
    {G : ℝ × Vec4 → ℝ} (hG : ContDiffOn ℝ (⊤ : ℕ∞) G (I_set ×ˢ V))
    (k : ℕ) (β : List (Fin 4)) {r : ℝ} (hr : r ∈ I_set) {w : Vec4} (hw : w ∈ V) :
    iterPderivParamR k (fun p => iterPderiv4 β (fun u => G (p.1, u)) p.2) (r, w) =
      iterPderiv4 β (fun u => iterPderivParamR k G (r, u)) w := by
  have h1 : ∀ (F : ℝ × Vec4 → ℝ), ContDiffOn ℝ (⊤ : ℕ∞) F (I_set ×ˢ V) →
      ∀ (γ : List (Fin 4)) {s : ℝ} (_ : s ∈ I_set) {z : Vec4} (_ : z ∈ V),
        pderivParamR (fun p => iterPderiv4 γ (fun u => F (p.1, u)) p.2) (s, z) =
          iterPderiv4 γ (fun u => pderivParamR F (s, u)) z := by
    intro F hF γ
    induction γ with
    | nil => intros; rfl
    | cons a γ ih =>
        intro s hs z hz
        have hγ_sm := contDiffOn_param_iterPderiv4 hOpenI hOpenV hF γ
        have hc1 := pderivParamR_comm_pderiv4 hOpenI hOpenV hγ_sm a hs hz
        dsimp only [iterPderiv4] at hc1 ⊢
        rw [hc1]
        have hev : (fun u => pderivParamR (fun p => iterPderiv4 γ (fun v => F (p.1, v)) p.2) (s, u)) =ᶠ[nhds z]
            (fun u => iterPderiv4 γ (fun v => pderivParamR F (s, v)) u) := by
          filter_upwards [hOpenV.mem_nhds hz] with u hu
          exact ih hs hu
        unfold pderiv4; rw [hev.fderiv_eq]
  induction k generalizing G r w with
  | zero => rfl
  | succ k ih =>
      dsimp only [iterPderivParamR]
      have hev : (fun p : ℝ × Vec4 => iterPderivParamR k
          (fun q => iterPderiv4 β (fun u => G (q.1, u)) q.2) p) =ᶠ[nhds (r, w)]
          (fun p : ℝ × Vec4 => iterPderiv4 β (fun u => iterPderivParamR k G (p.1, u)) p.2) := by
        filter_upwards [(hOpenI.prod hOpenV).mem_nhds ⟨hr, hw⟩] with p hp
        exact ih hG hp.1 hp.2
      unfold pderivParamR
      rw [hev.fderiv_eq]
      exact h1 (iterPderivParamR k G) (contDiffOn_iterPderivParamR hOpenI hOpenV hG k) β hr hw

/-- 1D smooth jet vanishing from a high-order power bound: if `φ` is `C^∞` on `(-r₂, r₂)` (`r₂ > 0`)
and `|φ s| ≤ C * |s| ^ N` on `[-r₁, r₁]` (`0 < r₁ < r₂`), then `iterPderivParamR`-style 1D derivatives
at `0` vanish for all orders `j < N`. -/
lemma deriv_iterate_zero_of_abs_le_pow
    {r₂ r₁ C : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hC : 0 ≤ C)
    {G : ℝ × Vec4 → ℝ} {V : Set Vec4} (hOpenV : IsOpen V)
    (hG : ContDiffOn ℝ (⊤ : ℕ∞) G (Ioo (-r₂) r₂ ×ˢ V))
    {w : Vec4} (hw : w ∈ V) (N : ℕ)
    (hbd : ∀ s ∈ Icc (-r₁) r₁, |G (s, w)| ≤ C * |s| ^ N) :
    ∀ j < N, iterPderivParamR j G (0, w) = 0 := by
  have hr₂ : 0 < r₂ := lt_trans hr₁ hr₁₂
  have h0_ioo : (0 : ℝ) ∈ Ioo (-r₂) r₂ := ⟨by linarith, hr₂⟩
  have hderiv_step : ∀ k : ℕ, ∀ s ∈ Ioo (-r₂) r₂,
      HasDerivAt (fun t => iterPderivParamR k G (t, w)) (iterPderivParamR (k + 1) G (s, w)) s := by
    intro k s hs
    have hk_sm := contDiffOn_iterPderivParamR isOpen_Ioo hOpenV hG k
    have hd : DifferentiableAt ℝ (iterPderivParamR k G) (s, w) :=
      (hk_sm.contDiffAt ((isOpen_Ioo.prod hOpenV).mem_nhds ⟨hs, hw⟩)).differentiableAt (by simp)
    have hγ : HasDerivAt (fun t : ℝ => (t, w)) (1, 0) s := by
      simpa using ((hasDerivAt_id' s).hasFDerivAt.prodMk (hasDerivAt_const s w).hasFDerivAt).hasDerivAt
    exact hd.hasFDerivAt.comp_hasDerivAt s hγ
  intro j hj
  induction j using Nat.strong_induction_on with
  | h j ih =>
      by_contra hne
      let d := iterPderivParamR j G (0, w)
      have hd_ne : d ≠ 0 := hne
      have hd_pos : 0 < |d| := abs_pos.mpr hd_ne
      -- Continuity of j-th derivative at (0, w) gives |G^{(j)}(s, w) - d| ≤ |d| / 2 on [-δ, δ]
      have hj_sm := contDiffOn_iterPderivParamR isOpen_Ioo hOpenV hG j
      have hj_c : ContinuousAt (fun t => iterPderivParamR j G (t, w)) 0 :=
        (hderiv_step j 0 h0_ioo).continuousAt
      rcases Metric.continuousAt_iff.mp hj_c (|d| / 2) (half_pos hd_pos) with ⟨δ₀, hδ₀, hball⟩
      let δ := min (r₁ / 2) (δ₀ / 2)
      have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
      have hδ_r1 : δ ≤ r₁ := by dsimp [δ]; linarith [min_le_left (r₁ / 2) (δ₀ / 2)]
      -- Define remainder R_k(s) := G^{(k)}(s, w) - d * s^(j - k) / (j - k)! for k ≤ j
      -- Easier: bound |G(s, w) - d * s^j / j!| ≤ (|d| / 2) * |s|^j / j! by downward induction!
      have hrem : ∀ (m : ℕ) (hm : m ≤ j), ∀ s ∈ Icc (-δ) δ,
          |iterPderivParamR (j - m) G (s, w) - d * s ^ m / (Nat.factorial m : ℝ)| ≤
            (|d| / 2) * |s| ^ m / (Nat.factorial m : ℝ) := by
        intro m
        induction m with
        | zero =>
            intro _ s hs
            simp only [Nat.sub_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one]
            have hlt : dist s 0 < δ₀ := by
              rw [Real.dist_eq, sub_zero]
              have ha : |s| ≤ δ := abs_le.mpr hs
              have h2 : δ ≤ δ₀ / 2 := min_le_right _ _
              linarith
            have hb := hball hlt
            rw [Real.dist_eq] at hb
            exact hb.le
        | succ m ihm =>
            intro hm_succ s hs
            have hm_le : m ≤ j := Nat.le_of_succ_le hm_succ
            let f_m : ℝ → ℝ := fun t =>
              iterPderivParamR (j - (m + 1)) G (t, w) - d * t ^ (m + 1) / (Nat.factorial (m + 1) : ℝ)
            let f'_m : ℝ → ℝ := fun t =>
              iterPderivParamR (j - m) G (t, w) - d * t ^ m / (Nat.factorial m : ℝ)
            have hsub_idx : j - (m + 1) + 1 = j - m := by omega
            have hf_d : ∀ t ∈ Icc (-δ) δ, HasDerivAt f_m (f'_m t) t := by
              intro t ht
              have ht_ioo : t ∈ Ioo (-r₂) r₂ := by
                have ha : |t| ≤ δ := abs_le.mpr ht
                exact ⟨by linarith [(abs_le.mp ha).1], by linarith [(abs_le.mp ha).2]⟩
              have hd1 := hderiv_step (j - (m + 1)) t ht_ioo
              rw [hsub_idx] at hd1
              have hd2 : HasDerivAt (fun z : ℝ => d * z ^ (m + 1) / (Nat.factorial (m + 1) : ℝ))
                  (d * t ^ m / (Nat.factorial m : ℝ)) t := by
                have hp := ((hasDerivAt_pow (m + 1) t).const_mul d).div_const (Nat.factorial (m + 1) : ℝ)
                have hsub1 : m + 1 - 1 = m := rfl
                rw [hsub1] at hp
                convert hp using 1
                rw [Nat.factorial_succ, Nat.cast_mul]
                have hne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
                have hfne : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
                field_simp [hne, hfne]
              exact hd1.sub hd2
            have hf0 : f_m 0 = 0 := by
              dsimp [f_m]
              have hlt_j : j - (m + 1) < j := by omega
              rw [ih (j - (m + 1)) hlt_j (lt_trans hlt_j hj), zero_pow (Nat.succ_ne_zero m),
                  mul_zero, zero_div, sub_zero]
            have hbd' : ∀ t ∈ Icc (-δ) δ,
                |f'_m t| ≤ ((|d| / 2) / (Nat.factorial (m + 1) : ℝ)) * ((m + 1 : ℕ) : ℝ) * |t| ^ m := by
              intro t ht
              have hi := ihm hm_le t ht
              have hre : ((|d| / 2) / (Nat.factorial (m + 1) : ℝ)) * ((m + 1 : ℕ) : ℝ) * |t| ^ m =
                  (|d| / 2) * |t| ^ m / (Nat.factorial m : ℝ) := by
                rw [Nat.factorial_succ, Nat.cast_mul]
                have hne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
                have hfne : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
                field_simp [hne, hfne]
              rwa [hre]
            have hmvt := mvt_abs_le_pow_succ f_m f'_m m hδ_pos.le (by positivity) hf_d hf0 hbd' s hs
            dsimp [f_m] at hmvt
            convert hmvt using 1
            ring
      -- Evaluate at small positive s₁ ∈ (0, min 1 δ]
      let s₀ : ℝ := min δ (|d| / (4 * (C + 1) * (Nat.factorial j : ℝ)))
      have hfac_pos : (0 : ℝ) < (Nat.factorial j : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos j)
      have hs₀_pos : 0 < s₀ := lt_min hδ_pos (by positivity)
      have hs₀_δ : s₀ ≤ δ := min_le_left _ _
      let s₁ : ℝ := min 1 s₀
      have hs₁_pos : 0 < s₁ := lt_min zero_lt_one hs₀_pos
      have hs₁_le1 : s₁ ≤ 1 := min_le_left 1 s₀
      have hs₁_s0 : s₁ ≤ s₀ := min_le_right 1 s₀
      have hs₁_δ : s₁ ≤ δ := le_trans hs₁_s0 hs₀_δ
      have hs₁_cc : s₁ ∈ Icc (-δ) δ := ⟨by linarith, hs₁_δ⟩
      have hs₁_r1 : s₁ ∈ Icc (-r₁) r₁ := ⟨by linarith, le_trans hs₁_δ hδ_r1⟩
      have hr1_at := hrem j le_rfl s₁ hs₁_cc
      simp only [Nat.sub_self, iterPderivParamR, abs_of_pos hs₁_pos] at hr1_at
      have hup1 := hbd s₁ hs₁_r1
      rw [abs_of_pos hs₁_pos] at hup1
      set X_term : ℝ := |d| * s₁ ^ j / (Nat.factorial j : ℝ)
      have hX_pos : 0 < X_term := by dsimp [X_term]; positivity
      have hm1 : |d * s₁ ^ j / (Nat.factorial j : ℝ)| = X_term := by
        dsimp [X_term]
        rw [abs_div, abs_mul, abs_of_pos (pow_pos hs₁_pos j), abs_of_pos hfac_pos]
      have hhalf : (|d| / 2) * s₁ ^ j / (Nat.factorial j : ℝ) = (1 / 2 : ℝ) * X_term := by
        dsimp [X_term]; ring
      have hquarter : (|d| / 4) * s₁ ^ j / (Nat.factorial j : ℝ) = (1 / 4 : ℝ) * X_term := by
        dsimp [X_term]; ring
      rw [hhalf] at hr1_at
      have htri1 := abs_sub_abs_le_abs_sub (d * s₁ ^ j / (Nat.factorial j : ℝ)) (G (s₁, w))
      rw [abs_sub_comm, hm1] at htri1
      have hlo1 : (1 / 2 : ℝ) * X_term ≤ |G (s₁, w)| := by linarith
      have hpow_le : s₁ ^ N ≤ s₁ ^ (j + 1) :=
        pow_le_pow_of_le_one hs₁_pos.le hs₁_le1 (Nat.succ_le_of_lt hj)
      have hCs1 : C * s₁ ^ N ≤ (C + 1) * s₁ * s₁ ^ j := by
        calc C * s₁ ^ N ≤ C * s₁ ^ (j + 1) := mul_le_mul_of_nonneg_left hpow_le hC
          _ ≤ (C + 1) * s₁ ^ (j + 1) := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hs₁_pos.le _)
          _ = (C + 1) * s₁ * s₁ ^ j := by rw [pow_succ]; ring
      have hs₁_small : (C + 1) * s₁ ≤ |d| / (4 * (Nat.factorial j : ℝ)) := by
        have hle_b : s₁ ≤ |d| / (4 * (C + 1) * (Nat.factorial j : ℝ)) :=
          le_trans hs₁_s0 (min_le_right _ _)
        have hm := mul_le_mul_of_nonneg_left hle_b (by linarith : 0 ≤ C + 1)
        have hre : (C + 1) * (|d| / (4 * (C + 1) * (Nat.factorial j : ℝ))) =
            |d| / (4 * (Nat.factorial j : ℝ)) := by
          have hcne : C + 1 ≠ 0 := by linarith
          field_simp [hcne, hfac_pos.ne']
        rwa [hre] at hm
      have hup_strict : |G (s₁, w)| ≤ (1 / 4 : ℝ) * X_term := by
        rw [← hquarter]
        calc |G (s₁, w)| ≤ C * s₁ ^ N := hup1
          _ ≤ ((C + 1) * s₁) * s₁ ^ j := hCs1
          _ ≤ (|d| / (4 * (Nat.factorial j : ℝ))) * s₁ ^ j :=
              mul_le_mul_of_nonneg_right hs₁_small (pow_nonneg hs₁_pos.le j)
          _ = (|d| / 4) * s₁ ^ j / (Nat.factorial j : ℝ) := by ring
      linarith

/-- **Compact Parametric `O(|r|^6)` Mixed-Derivative Bound**:
If `G : ℝ × Vec4 → ℝ` is `C^∞` on `(-r₂, r₂) × V` (`0 < r₁ < r₂`, `IsOpen V`), `K_V ⊆ V` is
nonempty compact, and for every `w ∈ V` there exists `C_w ≥ 0` with `|G(s, w)| ≤ C_w * |s|^7` on
`[-r₁, r₁]`, then for every `β : List (Fin 4)` there exists `M_β ≥ 0` such that
`|iterPderiv4 β (fun w => G(r, w)) z| ≤ M_β * |r|^6` for all `r ∈ [-r₁, r₁]` and `z ∈ K_V`. -/
theorem compact_iterPderiv4_le_pow6_of_param_flat7
    {r₂ r₁ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    {V K_V : Set Vec4} (hOpenV : IsOpen V) (hComp : IsCompact K_V) (hNe : K_V.Nonempty)
    (hSub : K_V ⊆ V)
    {G : ℝ × Vec4 → ℝ} (hG : ContDiffOn ℝ (⊤ : ℕ∞) G (Ioo (-r₂) r₂ ×ˢ V))
    (hflat : ∀ w ∈ V, ∃ C_w : ℝ, 0 ≤ C_w ∧ ∀ s ∈ Icc (-r₁) r₁, |G (s, w)| ≤ C_w * |s| ^ 7)
    (β : List (Fin 4)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ r ∈ Icc (-r₁) r₁, ∀ z ∈ K_V,
      |iterPderiv4 β (fun w => G (r, w)) z| ≤ M * |r| ^ 6 := by
  have hr₂ : 0 < r₂ := lt_trans hr₁ hr₁₂
  have h0_ioo : (0 : ℝ) ∈ Ioo (-r₂) r₂ := ⟨by linarith, hr₂⟩
  let Fβ : ℝ × Vec4 → ℝ := fun p => iterPderiv4 β (fun u => G (p.1, u)) p.2
  have hFβ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Fβ (Ioo (-r₂) r₂ ×ˢ V) :=
    contDiffOn_param_iterPderiv4 isOpen_Ioo hOpenV hG β
  have hFβ_6_sm : ContDiffOn ℝ (⊤ : ℕ∞) (iterPderivParamR 6 Fβ) (Ioo (-r₂) r₂ ×ˢ V) :=
    contDiffOn_iterPderivParamR isOpen_Ioo hOpenV hFβ_sm 6
  have hK_prod : IsCompact (Icc (-r₁) r₁ ×ˢ K_V) := isCompact_Icc.prod hComp
  have hK_ne : (Icc (-r₁) r₁ ×ˢ K_V).Nonempty := by
    rcases hNe with ⟨z₀, hz₀⟩
    exact ⟨(0, z₀), ⟨by linarith, by linarith⟩, hz₀⟩
  have hSub_prod : Icc (-r₁) r₁ ×ˢ K_V ⊆ Ioo (-r₂) r₂ ×ˢ V :=
    Set.prod_mono (fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩) hSub
  have habs_cont : ContinuousOn (fun p => |iterPderivParamR 6 Fβ p|) (Icc (-r₁) r₁ ×ˢ K_V) :=
    continuous_abs.comp_continuousOn (hFβ_6_sm.continuousOn.mono hSub_prod)
  rcases hK_prod.exists_isMaxOn hK_ne habs_cont with ⟨p_max, _, hmax⟩
  let M : ℝ := |iterPderivParamR 6 Fβ p_max|
  have hM_nn : 0 ≤ M := abs_nonneg _
  refine ⟨M, hM_nn, fun r hr z hz => ?_⟩
  have hzV : z ∈ V := hSub hz
  -- Vanishing of iterPderivParamR j Fβ (0, z) for all j < 6
  have hzero_j : ∀ j < 6, iterPderivParamR j Fβ (0, z) = 0 := by
    intro j hj
    rw [iterPderivParamR_comm_iterPderiv4 isOpen_Ioo hOpenV hG j β h0_ioo hzV]
    have hev : (fun u => iterPderivParamR j G (0, u)) =ᶠ[nhds z] fun _ => (0 : ℝ) := by
      filter_upwards [hOpenV.mem_nhds hzV] with u hu
      rcases hflat u hu with ⟨C_u, hCu_nn, hCu_bd⟩
      exact deriv_iterate_zero_of_abs_le_pow hr₁ hr₁₂ hCu_nn hOpenV hG hu 7 hCu_bd j
        (lt_trans hj (by norm_num))
    -- iterPderiv4 β of locally zero function is 0
    have hloc0 : ∀ (γ : List (Fin 4)) {u : Vec4} {f : Vec4 → ℝ},
        (f =ᶠ[nhds u] fun _ => (0 : ℝ)) → iterPderiv4 γ f u = 0 := by
      intro γ
      induction γ with
      | nil => intro u f hf; exact hf.self_of_nhds
      | cons a γ ih =>
          intro u f hf
          change pderiv4 a (iterPderiv4 γ f) u = 0
          have hev_γ : iterPderiv4 γ f =ᶠ[nhds u] fun _ => (0 : ℝ) := by
            rcases eventually_nhds_iff.mp hf with ⟨W, hW0, hW_open, huW⟩
            filter_upwards [hW_open.mem_nhds huW] with w hw
            have hfw : f =ᶠ[nhds w] fun _ => (0 : ℝ) :=
              Filter.eventually_of_mem (hW_open.mem_nhds hw) fun v hv => hW0 v hv
            exact ih hfw
          unfold pderiv4; rw [hev_γ.fderiv_eq]; simp
    exact hloc0 β hev
  -- Downward integration from k = 6 to k = 0 via mvt_abs_le_pow_succ
  have hderiv_F : ∀ k : ℕ, ∀ s ∈ Icc (-r₁) r₁,
      HasDerivAt (fun t => iterPderivParamR k Fβ (t, z))
        (iterPderivParamR (k + 1) Fβ (s, z)) s := by
    intro k s hs
    have hs_ioo : s ∈ Ioo (-r₂) r₂ := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hk_sm := contDiffOn_iterPderivParamR isOpen_Ioo hOpenV hFβ_sm k
    have hd : DifferentiableAt ℝ (iterPderivParamR k Fβ) (s, z) :=
      (hk_sm.contDiffAt ((isOpen_Ioo.prod hOpenV).mem_nhds ⟨hs_ioo, hzV⟩)).differentiableAt (by simp)
    have hγ : HasDerivAt (fun t : ℝ => (t, z)) (1, 0) s := by
      simpa using ((hasDerivAt_id' s).hasFDerivAt.prodMk (hasDerivAt_const s z).hasFDerivAt).hasDerivAt
    exact hd.hasFDerivAt.comp_hasDerivAt s hγ
  have hdown : ∀ (m : ℕ) (hm : m ≤ 6), ∀ s ∈ Icc (-r₁) r₁,
      |iterPderivParamR (6 - m) Fβ (s, z)| ≤ M * |s| ^ m := by
    intro m
    induction m with
    | zero =>
        intro _ s hs
        simp only [Nat.sub_zero, pow_zero, mul_one]
        exact hmax ⟨hs, hz⟩
    | succ m ihm =>
        intro hm_succ s hs
        have hm_le : m ≤ 6 := Nat.le_of_succ_le hm_succ
        have hidx : 6 - (m + 1) + 1 = 6 - m := by omega
        have hd_step : ∀ t ∈ Icc (-r₁) r₁,
            HasDerivAt (fun u => iterPderivParamR (6 - (m + 1)) Fβ (u, z))
              (iterPderivParamR (6 - m) Fβ (t, z)) t := by
          intro t ht; rw [← hidx]; exact hderiv_F (6 - (m + 1)) t ht
        have hz0 : iterPderivParamR (6 - (m + 1)) Fβ (0, z) = 0 :=
          hzero_j (6 - (m + 1)) (by omega)
        refine mvt_abs_le_pow_succ
          (fun u => iterPderivParamR (6 - (m + 1)) Fβ (u, z))
          (fun u => iterPderivParamR (6 - m) Fβ (u, z))
          m hr₁.le hM_nn hd_step hz0 (fun t ht => ?_) s hs
        have hi := ihm hm_le t ht
        have hk1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
        calc |iterPderivParamR (6 - m) Fβ (t, z)|
            ≤ M * (1 * |t| ^ m) := by rwa [one_mul]
          _ ≤ M * (((m + 1 : ℕ) : ℝ) * |t| ^ m) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk1 (pow_nonneg (abs_nonneg t) m)) hM_nn
          _ = M * ((m + 1 : ℕ) : ℝ) * |t| ^ m := by ring
  simpa [Nat.sub_self, iterPderivParamR, Fβ] using hdown 6 le_rfl r hr


/-! ### Part 4A: 6-Hemisphere Graph Atlas on `unitSphere2` and Chart Adapter Matrix `D_chart` -/

/-- Sign `±1` encoding positive/negative hemisphere (`true ↦ 1`, `false ↦ -1`). -/
def sphereGraphSign (σ_s : Bool) : ℝ :=
  if σ_s then 1 else -1

lemma sphereGraphSign_sq (σ_s : Bool) : (sphereGraphSign σ_s) ^ 2 = 1 := by
  cases σ_s <;> norm_num [sphereGraphSign]

lemma abs_sphereGraphSign (σ_s : Bool) : |sphereGraphSign σ_s| = 1 := by
  cases σ_s <;> norm_num [sphereGraphSign]

/-- Six-hemisphere smooth graph chart `κ_{k, σ_s}(ξ₁, ξ₂) ∈ unitSphere2` on `ξ₁² + ξ₂² < 7/8`. -/
def sphereGraphChart (k : Fin 3) (σ_s : Bool) (ξ₁ ξ₂ : ℝ) : Vec3 :=
  let s := sphereGraphSign σ_s * Real.sqrt (1 - ξ₁ ^ 2 - ξ₂ ^ 2)
  match k with
  | ⟨0, _⟩ => mkVec3 s ξ₁ ξ₂
  | ⟨1, _⟩ => mkVec3 ξ₁ s ξ₂
  | ⟨2, _⟩ => mkVec3 ξ₁ ξ₂ s

/-- Partial derivative vector `u₁ = ∂_{ξ₁} κ_{k, σ_s}(ξ₁, ξ₂) ∈ T_q S²`. -/
def sphereGraphDu1 (k : Fin 3) (σ_s : Bool) (ξ₁ ξ₂ : ℝ) : Vec3 :=
  let ds := -(sphereGraphSign σ_s * ξ₁ / Real.sqrt (1 - ξ₁ ^ 2 - ξ₂ ^ 2))
  match k with
  | ⟨0, _⟩ => mkVec3 ds 1 0
  | ⟨1, _⟩ => mkVec3 1 ds 0
  | ⟨2, _⟩ => mkVec3 1 0 ds

/-- Partial derivative vector `u₂ = ∂_{ξ₂} κ_{k, σ_s}(ξ₁, ξ₂) ∈ T_q S²`. -/
def sphereGraphDu2 (k : Fin 3) (σ_s : Bool) (ξ₁ ξ₂ : ℝ) : Vec3 :=
  let ds := -(sphereGraphSign σ_s * ξ₂ / Real.sqrt (1 - ξ₁ ^ 2 - ξ₂ ^ 2))
  match k with
  | ⟨0, _⟩ => mkVec3 ds 0 1
  | ⟨1, _⟩ => mkVec3 0 ds 1
  | ⟨2, _⟩ => mkVec3 0 1 ds

/-- Open 4D boosted-dilation box `(-1, 1) × (1/2, 3/2) × {(ξ₁, ξ₂) | ξ₁² + ξ₂² < 7/8}`. -/
def dilationBox4 : Set Vec4 :=
  {z : Vec4 | z 0 ∈ Ioo (-1 : ℝ) 1 ∧ z 1 ∈ Ioo (1 / 2 : ℝ) (3 / 2) ∧ (z 2) ^ 2 + (z 3) ^ 2 < 7 / 8}

/-- Compact basepoint slice `{0} × {1} × {(ξ₁, ξ₂) | ξ₁² + ξ₂² ≤ 3/4} ⊆ dilationBox4`. -/
def dilationBaseSlice4 : Set Vec4 :=
  {z : Vec4 | z 0 = 0 ∧ z 1 = 1 ∧ (z 2) ^ 2 + (z 3) ^ 2 ≤ 3 / 4}

lemma isOpen_dilationBox4 : IsOpen dilationBox4 := by
  have hc : ∀ a : Fin 4, Continuous (fun z : Vec4 => z a) :=
    fun a => (EuclideanSpace.proj (𝕜 := ℝ) a).continuous
  have h0 : IsOpen {z : Vec4 | z 0 ∈ Ioo (-1 : ℝ) 1} := isOpen_Ioo.preimage (hc 0)
  have h1 : IsOpen {z : Vec4 | z 1 ∈ Ioo (1 / 2 : ℝ) (3 / 2)} := isOpen_Ioo.preimage (hc 1)
  have h23 : IsOpen {z : Vec4 | (z 2) ^ 2 + (z 3) ^ 2 < 7 / 8} :=
    isOpen_lt (((hc 2).pow 2).add ((hc 3).pow 2)) continuous_const
  exact h0.inter (h1.inter h23)

lemma isCompact_dilationBaseSlice4 : IsCompact dilationBaseSlice4 := by
  have hsub : dilationBaseSlice4 ⊆ Metric.closedBall (0 : Vec4) 2 := by
    intro z ⟨hz0, hz1, hz23⟩
    rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg z) (by norm_num),
        EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs, hz0, hz1]
    linarith
  have hc : ∀ a : Fin 4, Continuous (fun z : Vec4 => z a) :=
    fun a => (EuclideanSpace.proj (𝕜 := ℝ) a).continuous
  have hclosed : IsClosed dilationBaseSlice4 :=
    (isClosed_eq (hc 0) continuous_const).inter
      ((isClosed_eq (hc 1) continuous_const).inter
        (isClosed_le (((hc 2).pow 2).add ((hc 3).pow 2)) continuous_const))
  exact (isCompact_closedBall (0 : Vec4) 2).of_isClosed_subset hclosed hsub

lemma nonempty_dilationBaseSlice4 : dilationBaseSlice4.Nonempty :=
  ⟨mkVec4 0 1 0 0, by simp [dilationBaseSlice4, mkVec4]; norm_num⟩

lemma dilationBaseSlice4_subset_dilationBox4 : dilationBaseSlice4 ⊆ dilationBox4 := by
  rintro z ⟨hz0, hz1, hz23⟩
  refine ⟨?_, ?_, by linarith⟩
  · rw [hz0]; constructor <;> norm_num
  · rw [hz1]; constructor <;> norm_num

lemma sphereGraphChart_norm_sq (k : Fin 3) (σ_s : Bool) {ξ₁ ξ₂ : ℝ}
    (hξ : ξ₁ ^ 2 + ξ₂ ^ 2 ≤ 1) :
    (sphereGraphChart k σ_s ξ₁ ξ₂ 0) ^ 2 +
    (sphereGraphChart k σ_s ξ₁ ξ₂ 1) ^ 2 +
    (sphereGraphChart k σ_s ξ₁ ξ₂ 2) ^ 2 = 1 := by
  have hnn : 0 ≤ 1 - ξ₁ ^ 2 - ξ₂ ^ 2 := by linarith
  have hsq : (Real.sqrt (1 - ξ₁ ^ 2 - ξ₂ ^ 2)) ^ 2 = 1 - ξ₁ ^ 2 - ξ₂ ^ 2 := Real.sq_sqrt hnn
  have hs2 : (sphereGraphSign σ_s * Real.sqrt (1 - ξ₁ ^ 2 - ξ₂ ^ 2)) ^ 2 = 1 - ξ₁ ^ 2 - ξ₂ ^ 2 := by
    rw [mul_pow, sphereGraphSign_sq, one_mul, hsq]
  fin_cases k <;> simp only [sphereGraphChart, mkVec3_zero, mkVec3_one, mkVec3_two] <;> linarith

lemma sphereGraphChart_mem_unitSphere2 (k : Fin 3) (σ_s : Bool) {ξ₁ ξ₂ : ℝ}
    (hξ : ξ₁ ^ 2 + ξ₂ ^ 2 ≤ 1) :
    sphereGraphChart k σ_s ξ₁ ξ₂ ∈ unitSphere2 := by
  change ‖sphereGraphChart k σ_s ξ₁ ξ₂‖ = 1
  have hnsq : ‖sphereGraphChart k σ_s ξ₁ ξ₂‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    exact sphereGraphChart_norm_sq k σ_s hξ
  nlinarith [norm_nonneg (sphereGraphChart k σ_s ξ₁ ξ₂), hnsq]

/-- Every `q ∈ unitSphere2` lies in the image of one of the 6 hemisphere graph charts on the compact
disk `ξ₁² + ξ₂² ≤ 3/4`. -/
lemma exists_sphereGraphChart_of_mem_unitSphere2 {q : Vec3} (hq : q ∈ unitSphere2) :
    ∃ (k : Fin 3) (σ_s : Bool) (ξ₁ ξ₂ : ℝ),
      ξ₁ ^ 2 + ξ₂ ^ 2 ≤ 3 / 4 ∧ sphereGraphChart k σ_s ξ₁ ξ₂ = q := by
  have hq1 : ‖q‖ = 1 := hq
  have hsum : (q 0) ^ 2 + (q 1) ^ 2 + (q 2) ^ 2 = 1 := by
    have hn : ‖q‖ ^ 2 = (q 0) ^ 2 + (q 1) ^ 2 + (q 2) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    nlinarith [hn, hq1]
  have hsign_sqrt : ∀ x : ℝ, sphereGraphSign (decide (0 ≤ x)) * Real.sqrt (x ^ 2) = x := by
    intro x
    rw [Real.sqrt_sq_eq_abs]
    by_cases hx : 0 ≤ x
    · simp [sphereGraphSign, hx, abs_of_nonneg hx]
    · have hlt : x < 0 := lt_of_not_ge hx
      simp [sphereGraphSign, hx, abs_of_neg hlt]
  by_cases h0 : (1 / 4 : ℝ) ≤ (q 0) ^ 2
  · refine ⟨0, decide (0 ≤ q 0), q 1, q 2, by linarith, ?_⟩
    have hrem : 1 - (q 1) ^ 2 - (q 2) ^ 2 = (q 0) ^ 2 := by linarith
    ext i; fin_cases i <;> simp [sphereGraphChart, mkVec3, hrem, hsign_sqrt]
  · by_cases h1 : (1 / 4 : ℝ) ≤ (q 1) ^ 2
    · refine ⟨1, decide (0 ≤ q 1), q 0, q 2, by linarith, ?_⟩
      have hrem : 1 - (q 0) ^ 2 - (q 2) ^ 2 = (q 1) ^ 2 := by linarith
      ext i; fin_cases i <;> simp [sphereGraphChart, mkVec3, hrem, hsign_sqrt]
    · have h2 : (1 / 4 : ℝ) ≤ (q 2) ^ 2 := by linarith
      refine ⟨2, decide (0 ≤ q 2), q 0, q 1, by linarith, ?_⟩
      have hrem : 1 - (q 0) ^ 2 - (q 1) ^ 2 = (q 2) ^ 2 := by linarith
      ext i; fin_cases i <;> simp [sphereGraphChart, mkVec3, hrem, hsign_sqrt]

lemma sphereGraphChart_orth_and_area (k : Fin 3) (σ_s : Bool) {ξ₁ ξ₂ : ℝ}
    (hξ : ξ₁ ^ 2 + ξ₂ ^ 2 < 7 / 8) :
    let q := sphereGraphChart k σ_s ξ₁ ξ₂
    let u₁ := sphereGraphDu1 k σ_s ξ₁ ξ₂
    let u₂ := sphereGraphDu2 k σ_s ξ₁ ξ₂
    @inner ℝ Vec3 _ q u₁ = 0 ∧
    @inner ℝ Vec3 _ q u₂ = 0 ∧
    @inner ℝ Vec3 _ u₁ u₁ * @inner ℝ Vec3 _ u₂ u₂ - (@inner ℝ Vec3 _ u₁ u₂) ^ 2 =
      1 / (1 - ξ₁ ^ 2 - ξ₂ ^ 2) := by
  intro q u₁ u₂
  have hpos : 0 < 1 - ξ₁ ^ 2 - ξ₂ ^ 2 := by linarith
  have hs_pos : 0 < Real.sqrt (1 - ξ₁ ^ 2 - ξ₂ ^ 2) := Real.sqrt_pos.mpr hpos
  have hs_ne : Real.sqrt (1 - ξ₁ ^ 2 - ξ₂ ^ 2) ≠ 0 := hs_pos.ne'
  have hsq : (Real.sqrt (1 - ξ₁ ^ 2 - ξ₂ ^ 2)) ^ 2 = 1 - ξ₁ ^ 2 - ξ₂ ^ 2 := Real.sq_sqrt hpos.le
  have hsgn2 : (sphereGraphSign σ_s) ^ 2 = 1 := sphereGraphSign_sq σ_s
  refine ⟨?_, ?_, ?_⟩
  · rw [vec3_inner_eq_sum, Fin.sum_univ_three]
    fin_cases k <;>
      simp only [q, u₁, sphereGraphChart, sphereGraphDu1, mkVec3_zero, mkVec3_one, mkVec3_two] <;>
      field_simp [hs_ne] <;> rw [hsgn2] <;> ring
  · rw [vec3_inner_eq_sum, Fin.sum_univ_three]
    fin_cases k <;>
      simp only [q, u₂, sphereGraphChart, sphereGraphDu2, mkVec3_zero, mkVec3_one, mkVec3_two] <;>
      field_simp [hs_ne] <;> rw [hsgn2] <;> ring
  · have hsq4 : Real.sqrt (1 - ξ₁ ^ 2 - ξ₂ ^ 2) ^ 4 = (1 - ξ₁ ^ 2 - ξ₂ ^ 2) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq]
    simp only [vec3_inner_eq_sum, Fin.sum_univ_three]
    fin_cases k <;>
      simp only [u₁, u₂, sphereGraphDu1, sphereGraphDu2, mkVec3_zero, mkVec3_one, mkVec3_two] <;>
      field_simp [hs_ne, hpos.ne'] <;>
      simp only [hsgn2, hsq, hsq4] <;> ring

lemma hasDerivAt_sphereGraphChart (k : Fin 3) (σ_s : Bool) {ξ₁ ξ₂ : ℝ}
    (hξ : ξ₁ ^ 2 + ξ₂ ^ 2 < 7 / 8) :
    HasDerivAt (fun t => sphereGraphChart k σ_s t ξ₂) (sphereGraphDu1 k σ_s ξ₁ ξ₂) ξ₁ ∧
    HasDerivAt (fun t => sphereGraphChart k σ_s ξ₁ t) (sphereGraphDu2 k σ_s ξ₁ ξ₂) ξ₂ := by
  have hpos : 0 < 1 - ξ₁ ^ 2 - ξ₂ ^ 2 := by linarith
  have hs_ne : Real.sqrt (1 - ξ₁ ^ 2 - ξ₂ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hd_s1 : HasDerivAt (fun t : ℝ => sphereGraphSign σ_s * Real.sqrt (1 - t ^ 2 - ξ₂ ^ 2))
      (-(sphereGraphSign σ_s * ξ₁ / Real.sqrt (1 - ξ₁ ^ 2 - ξ₂ ^ 2))) ξ₁ := by
    have hp : HasDerivAt (fun t : ℝ => 1 - t ^ 2 - ξ₂ ^ 2) (-2 * ξ₁) ξ₁ := by
      convert ((hasDerivAt_const ξ₁ (1 : ℝ)).sub (hasDerivAt_pow 2 ξ₁)).sub_const (ξ₂ ^ 2) using 1
      ring
    have hsq := (hp.sqrt hpos.ne').const_mul (sphereGraphSign σ_s)
    convert hsq using 1
    field_simp [hs_ne]
  have hd_s2 : HasDerivAt (fun t : ℝ => sphereGraphSign σ_s * Real.sqrt (1 - ξ₁ ^ 2 - t ^ 2))
      (-(sphereGraphSign σ_s * ξ₂ / Real.sqrt (1 - ξ₁ ^ 2 - ξ₂ ^ 2))) ξ₂ := by
    have hp : HasDerivAt (fun t : ℝ => 1 - ξ₁ ^ 2 - t ^ 2) (-2 * ξ₂) ξ₂ := by
      convert (hasDerivAt_const ξ₂ (1 - ξ₁ ^ 2)).sub (hasDerivAt_pow 2 ξ₂) using 1
      ring
    have hsq := (hp.sqrt hpos.ne').const_mul (sphereGraphSign σ_s)
    convert hsq using 1
    field_simp [hs_ne]
  have hmk : ∀ {f₀ f₁ f₂ : ℝ → ℝ} {d₀ d₁ d₂ x : ℝ},
      HasDerivAt f₀ d₀ x → HasDerivAt f₁ d₁ x → HasDerivAt f₂ d₂ x →
      HasDerivAt (fun t => mkVec3 (f₀ t) (f₁ t) (f₂ t)) (mkVec3 d₀ d₁ d₂) x := by
    intro f₀ f₁ f₂ d₀ d₁ d₂ x h0 h1 h2
    have hrew : (fun t => mkVec3 (f₀ t) (f₁ t) (f₂ t)) =
        fun t => (f₀ t) • basisVec3 0 + (f₁ t) • basisVec3 1 + (f₂ t) • basisVec3 2 := by
      ext t i; fin_cases i <;> simp [mkVec3, basisVec3, EuclideanSpace.single]
    have hrew_d : mkVec3 d₀ d₁ d₂ = d₀ • basisVec3 0 + d₁ • basisVec3 1 + d₂ • basisVec3 2 := by
      ext i; fin_cases i <;> simp [mkVec3, basisVec3, EuclideanSpace.single]
    rw [hrew, hrew_d]
    exact ((h0.smul_const _).add (h1.smul_const _)).add (h2.smul_const _)
  refine ⟨?_, ?_⟩
  · fin_cases k <;> dsimp only [sphereGraphChart, sphereGraphDu1]
    · exact hmk hd_s1 (hasDerivAt_id ξ₁) (hasDerivAt_const ξ₁ ξ₂)
    · exact hmk (hasDerivAt_id ξ₁) hd_s1 (hasDerivAt_const ξ₁ ξ₂)
    · exact hmk (hasDerivAt_id ξ₁) (hasDerivAt_const ξ₁ ξ₂) hd_s1
  · fin_cases k <;> dsimp only [sphereGraphChart, sphereGraphDu2]
    · exact hmk hd_s2 (hasDerivAt_const ξ₂ ξ₁) (hasDerivAt_id ξ₂)
    · exact hmk (hasDerivAt_const ξ₂ ξ₁) hd_s2 (hasDerivAt_id ξ₂)
    · exact hmk (hasDerivAt_const ξ₂ ξ₁) (hasDerivAt_id ξ₂) hd_s2

lemma contDiffOn_sphereGraph_on_box (k : Fin 3) (σ_s : Bool) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec4 => sphereGraphChart k σ_s (z 2) (z 3)) dilationBox4 ∧
    (∀ i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec4 => sphereGraphDu1 k σ_s (z 2) (z 3) i) dilationBox4) ∧
    (∀ i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec4 => sphereGraphDu2 k σ_s (z 2) (z 3) i) dilationBox4) := by
  have hz2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec4 => z 2) dilationBox4 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff.contDiffOn
  have hz3 : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec4 => z 3) dilationBox4 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff.contDiffOn
  have harg : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec4 => 1 - (z 2) ^ 2 - (z 3) ^ 2) dilationBox4 :=
    (contDiffOn_const.sub (hz2.pow 2)).sub (hz3.pow 2)
  have harg_ne : ∀ z ∈ dilationBox4, 1 - (z 2) ^ 2 - (z 3) ^ 2 ≠ 0 := by
    intro z hz; have h := hz.2.2; linarith
  have hsqrt : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec4 => Real.sqrt (1 - (z 2) ^ 2 - (z 3) ^ 2)) dilationBox4 :=
    harg.sqrt harg_ne
  have hsqrt_ne : ∀ z ∈ dilationBox4, Real.sqrt (1 - (z 2) ^ 2 - (z 3) ^ 2) ≠ 0 := by
    intro z hz; exact (Real.sqrt_pos.mpr (by have h := hz.2.2; linarith)).ne'
  have hs : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : Vec4 => sphereGraphSign σ_s * Real.sqrt (1 - (z 2) ^ 2 - (z 3) ^ 2)) dilationBox4 :=
    contDiffOn_const.mul hsqrt
  have hds1 : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : Vec4 => -(sphereGraphSign σ_s * z 2 / Real.sqrt (1 - (z 2) ^ 2 - (z 3) ^ 2))) dilationBox4 :=
    ((contDiffOn_const.mul hz2).div hsqrt hsqrt_ne).neg
  have hds2 : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : Vec4 => -(sphereGraphSign σ_s * z 3 / Real.sqrt (1 - (z 2) ^ 2 - (z 3) ^ 2))) dilationBox4 :=
    ((contDiffOn_const.mul hz3).div hsqrt hsqrt_ne).neg
  have hmk_sm : ∀ {f₀ f₁ f₂ : Vec4 → ℝ},
      ContDiffOn ℝ (⊤ : ℕ∞) f₀ dilationBox4 →
      ContDiffOn ℝ (⊤ : ℕ∞) f₁ dilationBox4 →
      ContDiffOn ℝ (⊤ : ℕ∞) f₂ dilationBox4 →
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z => mkVec3 (f₀ z) (f₁ z) (f₂ z)) dilationBox4 := by
    intro f₀ f₁ f₂ h0 h1 h2
    have hrew : (fun z => mkVec3 (f₀ z) (f₁ z) (f₂ z)) =
        fun z => (f₀ z) • basisVec3 0 + (f₁ z) • basisVec3 1 + (f₂ z) • basisVec3 2 := by
      ext z i; fin_cases i <;> simp [mkVec3, basisVec3, EuclideanSpace.single]
    rw [hrew]
    exact ((h0.smul contDiffOn_const).add (h1.smul contDiffOn_const)).add (h2.smul contDiffOn_const)
  refine ⟨?_, fun i => ?_, fun i => ?_⟩
  · fin_cases k <;> dsimp only [sphereGraphChart]
    · exact hmk_sm hs hz2 hz3
    · exact hmk_sm hz2 hs hz3
    · exact hmk_sm hz2 hz3 hs
  · fin_cases k <;> fin_cases i <;> dsimp only [sphereGraphDu1, mkVec3] <;>
      simp <;> first | exact hds1 | exact contDiffOn_const
  · fin_cases k <;> fin_cases i <;> dsimp only [sphereGraphDu2, mkVec3] <;>
      simp <;> first | exact hds2 | exact contDiffOn_const

/-- `r_*`-independent `4 × 4` boosted-dilation chart adapter matrix `D_chart(a₀, k, σ_s, z)` on `dilationBox4`. -/
def sphereGraphAdapterMat4 (a₀ : ℝ) (k : Fin 3) (σ_s : Bool) (z : Vec4) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  let q := sphereGraphChart k σ_s (z 2) (z 3)
  let u₁ := sphereGraphDu1 k σ_s (z 2) (z 3)
  let u₂ := sphereGraphDu2 k σ_s (z 2) (z 3)
  let Γ₀ := a₀ ^ 2 * (1 + (q 2) ^ 2)
  fun a b =>
    if a = 0 ∧ b = 1 then (z 1)⁻¹ * Γ₀ * q 0
    else if a = 0 ∧ b = 2 then u₁ 0
    else if a = 0 ∧ b = 3 then u₂ 0
    else if a = 1 ∧ b = 1 then (z 1)⁻¹ * Γ₀ * q 1
    else if a = 1 ∧ b = 2 then u₁ 1
    else if a = 1 ∧ b = 3 then u₂ 1
    else if a = 2 ∧ b = 1 then (z 1)⁻¹ * Γ₀ * q 2
    else if a = 2 ∧ b = 2 then u₁ 2
    else if a = 2 ∧ b = 3 then u₂ 2
    else if a = 3 ∧ b = 0 then z 1
    else 0

lemma sphereGraphAdapterMat4_det_sq {a₀ : ℝ} (k : Fin 3) (σ_s : Bool) {z : Vec4}
    (hz : z ∈ dilationBox4) :
    ((sphereGraphAdapterMat4 a₀ k σ_s z).det) ^ 2 =
      (a₀ ^ 2 * (1 + (sphereGraphChart k σ_s (z 2) (z 3) 2) ^ 2)) ^ 2 /
        (1 - (z 2) ^ 2 - (z 3) ^ 2) := by
  have hξ : (z 2) ^ 2 + (z 3) ^ 2 < 7 / 8 := hz.2.2
  have hpos : 0 < 1 - (z 2) ^ 2 - (z 3) ^ 2 := by linarith
  have hs_ne : Real.sqrt (1 - (z 2) ^ 2 - (z 3) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hsq : (Real.sqrt (1 - (z 2) ^ 2 - (z 3) ^ 2)) ^ 2 = 1 - (z 2) ^ 2 - (z 3) ^ 2 :=
    Real.sq_sqrt hpos.le
  have hz1_ne : z 1 ≠ 0 := by have h := hz.2.1.1; linarith
  have hsgn2 : (sphereGraphSign σ_s) ^ 2 = 1 := sphereGraphSign_sq σ_s
  let M := sphereGraphAdapterMat4 a₀ k σ_s z
  let q := sphereGraphChart k σ_s (z 2) (z 3)
  let u₁ := sphereGraphDu1 k σ_s (z 2) (z 3)
  let u₂ := sphereGraphDu2 k σ_s (z 2) (z 3)
  let Γ₀ := a₀ ^ 2 * (1 + (q 2) ^ 2)
  change M.det ^ 2 = Γ₀ ^ 2 / (1 - (z 2) ^ 2 - (z 3) ^ 2)
  have h00 : M 0 0 = 0 := rfl
  have h10 : M 1 0 = 0 := rfl
  have h20 : M 2 0 = 0 := rfl
  have h30 : M 3 0 = z 1 := rfl
  have hsa3 : ∀ i : Fin 3, Fin.succAbove (3 : Fin 4) i = Fin.castSucc i := by
    intro i; fin_cases i <;> rfl
  have hdet_M : M.det = - z 1 *
      (M 0 1 * (M 1 2 * M 2 3 - M 1 3 * M 2 2) -
       M 0 2 * (M 1 1 * M 2 3 - M 1 3 * M 2 1) +
       M 0 3 * (M 1 1 * M 2 2 - M 1 2 * M 2 1)) := by
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_four, h00, h10, h20, h30]
    simp only [mul_zero, zero_mul, zero_add, Matrix.det_fin_three, Matrix.submatrix_apply, hsa3,
      Fin.isValue]
    change (-1 : ℝ) ^ (3 : ℕ) * z 1 *
      (M 0 1 * M 1 2 * M 2 3 - M 0 1 * M 1 3 * M 2 2 -
       M 0 2 * M 1 1 * M 2 3 + M 0 2 * M 1 3 * M 2 1 +
       M 0 3 * M 1 1 * M 2 2 - M 0 3 * M 1 2 * M 2 1) = _
    rw [show (-1 : ℝ) ^ (3 : ℕ) = -1 by norm_num]
    ring
  have h01 : M 0 1 = (z 1)⁻¹ * Γ₀ * q 0 := rfl
  have h02 : M 0 2 = u₁ 0 := rfl
  have h03 : M 0 3 = u₂ 0 := rfl
  have h11 : M 1 1 = (z 1)⁻¹ * Γ₀ * q 1 := rfl
  have h12 : M 1 2 = u₁ 1 := rfl
  have h13 : M 1 3 = u₂ 1 := rfl
  have h21 : M 2 1 = (z 1)⁻¹ * Γ₀ * q 2 := rfl
  have h22 : M 2 2 = u₁ 2 := rfl
  have h23 : M 2 3 = u₂ 2 := rfl
  rw [hdet_M, h01, h02, h03, h11, h12, h13, h21, h22, h23]
  dsimp only [q, u₁, u₂]
  fin_cases k <;>
    simp only [sphereGraphChart, sphereGraphDu1, sphereGraphDu2,
      mkVec3_zero, mkVec3_one, mkVec3_two] <;>
    field_simp [hz1_ne, hs_ne, hpos.ne'] <;>
    simp only [hsgn2, hsq] <;>
    ring

lemma sphereGraphAdapterMat4_det_ne_zero {a₀ : ℝ} (ha₀ : 0 < a₀)
    (k : Fin 3) (σ_s : Bool) {z : Vec4} (hz : z ∈ dilationBox4) :
    (sphereGraphAdapterMat4 a₀ k σ_s z).det ≠ 0 := by
  intro h0
  have hsq := sphereGraphAdapterMat4_det_sq (a₀ := a₀) k σ_s hz
  rw [h0, zero_pow (by norm_num)] at hsq
  have hpos : 0 < (a₀ ^ 2 * (1 + (sphereGraphChart k σ_s (z 2) (z 3) 2) ^ 2)) ^ 2 /
      (1 - (z 2) ^ 2 - (z 3) ^ 2) := by
    have h := hz.2.2
    exact div_pos (by positivity) (by linarith)
  linarith

lemma contDiffOn_sphereGraphAdapterMat4 {a₀ : ℝ} (ha₀ : 0 < a₀) (k : Fin 3) (σ_s : Bool) :
    (∀ a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : Vec4 => sphereGraphAdapterMat4 a₀ k σ_s z a b) dilationBox4) ∧
    (∀ a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : Vec4 => (sphereGraphAdapterMat4 a₀ k σ_s z)⁻¹ a b) dilationBox4) := by
  rcases contDiffOn_sphereGraph_on_box k σ_s with ⟨hq_sm, hu1_sm, hu2_sm⟩
  have hqi : ∀ i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : Vec4 => sphereGraphChart k σ_s (z 2) (z 3) i) dilationBox4 :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn hq_sm
  have hz1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec4 => z 1) dilationBox4 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff.contDiffOn
  have hz1_inv : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec4 => (z 1)⁻¹) dilationBox4 :=
    hz1.inv fun z hz => by have h := hz.2.1.1; linarith
  have hΓ₀ : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : Vec4 => a₀ ^ 2 * (1 + (sphereGraphChart k σ_s (z 2) (z 3) 2) ^ 2)) dilationBox4 :=
    contDiffOn_const.mul (contDiffOn_const.add ((hqi 2).pow 2))
  have hD_sm : ∀ a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : Vec4 => sphereGraphAdapterMat4 a₀ k σ_s z a b) dilationBox4 := by
    intro a b
    fin_cases a <;> fin_cases b <;>
      dsimp only [sphereGraphAdapterMat4] <;> simp <;>
      first
      | exact contDiffOn_const
      | exact hz1
      | exact (hz1_inv.mul hΓ₀).mul (hqi _)
      | exact hu1_sm _
      | exact hu2_sm _
  refine ⟨hD_sm, fun a b => contDiffOn_matrix4_inv hD_sm
    (fun z hz => sphereGraphAdapterMat4_det_ne_zero ha₀ k σ_s hz) a b⟩

/-- Uniform `C^2` bound across all 6 charts `(k, σ_s)` on `dilationBaseSlice4` for both `D_chart`
and `D_chart⁻¹`. -/
lemma exists_uniform_sphereGraphAdapterMat4_bounds {a₀ : ℝ} (ha₀ : 0 < a₀) :
    ∃ C_ad : ℝ, 1 ≤ C_ad ∧
      ∀ (k : Fin 3) (σ_s : Bool), ∀ z ∈ dilationBaseSlice4,
        ∀ a b : Fin 4, ∀ α : List (Fin 4), α.length ≤ 2 →
          |iterPderiv4 α (fun w => sphereGraphAdapterMat4 a₀ k σ_s w a b) z| ≤ C_ad ∧
          |iterPderiv4 α (fun w => (sphereGraphAdapterMat4 a₀ k σ_s w)⁻¹ a b) z| ≤ C_ad := by
  have hpt : ∀ (k : Fin 3) (σ_s : Bool) (a b : Fin 4) (n : Fin 3) (f : Fin n.1 → Fin 4),
      ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ dilationBaseSlice4,
        |iterPderiv4 (List.ofFn f) (fun w => sphereGraphAdapterMat4 a₀ k σ_s w a b) z| +
        |iterPderiv4 (List.ofFn f) (fun w => (sphereGraphAdapterMat4 a₀ k σ_s w)⁻¹ a b) z| ≤ M := by
    intro k σ_s a b n f
    rcases contDiffOn_sphereGraphAdapterMat4 ha₀ k σ_s with ⟨hD, hDinv⟩
    have hc1 := (contDiffOn_iterPderiv4 isOpen_dilationBox4 (hD a b) (List.ofFn f)).continuousOn.mono
      dilationBaseSlice4_subset_dilationBox4
    have hc2 := (contDiffOn_iterPderiv4 isOpen_dilationBox4 (hDinv a b) (List.ofFn f)).continuousOn.mono
      dilationBaseSlice4_subset_dilationBox4
    have hcont : ContinuousOn
        (fun z => |iterPderiv4 (List.ofFn f) (fun w => sphereGraphAdapterMat4 a₀ k σ_s w a b) z| +
          |iterPderiv4 (List.ofFn f) (fun w => (sphereGraphAdapterMat4 a₀ k σ_s w)⁻¹ a b) z|)
        dilationBaseSlice4 :=
      (continuous_abs.comp_continuousOn hc1).add (continuous_abs.comp_continuousOn hc2)
    rcases isCompact_dilationBaseSlice4.exists_isMaxOn nonempty_dilationBaseSlice4 hcont with
      ⟨z_m, _, hmax⟩
    exact ⟨_, by positivity, fun z hz => hmax hz⟩
  choose M_fn hM_nn hM_bd using hpt
  let C_ad : ℝ := 1 + ∑ k : Fin 3, ∑ σ_s : Bool, ∑ a : Fin 4, ∑ b : Fin 4,
    ∑ n : Fin 3, ∑ f : Fin n.1 → Fin 4, M_fn k σ_s a b n f
  refine ⟨C_ad, by
    dsimp only [C_ad]
    have hsum_nn : 0 ≤ ∑ k : Fin 3, ∑ σ_s : Bool, ∑ a : Fin 4, ∑ b : Fin 4,
        ∑ n : Fin 3, ∑ f : Fin n.1 → Fin 4, M_fn k σ_s a b n f :=
      Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun σ_s _ =>
        Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
          Finset.sum_nonneg fun n _ => Finset.sum_nonneg fun f _ => hM_nn k σ_s a b n f
    linarith, ?_⟩
  intro k σ_s z hz a b α hα
  let n : Fin 3 := ⟨α.length, Nat.lt_succ_of_le hα⟩
  let f : Fin n.1 → Fin 4 := fun i => α.get i
  have hα_eq : List.ofFn f = α := List.ofFn_get α
  have h1 := hM_bd k σ_s a b n f z hz
  rw [hα_eq] at h1
  have hle_sum : M_fn k σ_s a b n f ≤
      ∑ k' : Fin 3, ∑ σ' : Bool, ∑ a' : Fin 4, ∑ b' : Fin 4,
        ∑ n' : Fin 3, ∑ f' : Fin n'.1 → Fin 4, M_fn k' σ' a' b' n' f' := by
    refine le_trans (Finset.single_le_sum (f := fun f' : Fin n.1 → Fin 4 => M_fn k σ_s a b n f')
      (fun f' _ => hM_nn k σ_s a b n f') (mem_univ f)) ?_
    refine le_trans (Finset.single_le_sum (f := fun n' : Fin 3 => ∑ f' : Fin n'.1 → Fin 4, M_fn k σ_s a b n' f')
      (fun n' _ => Finset.sum_nonneg fun f' _ => hM_nn k σ_s a b n' f') (mem_univ n)) ?_
    refine le_trans (Finset.single_le_sum (f := fun b' : Fin 4 => ∑ n' : Fin 3, ∑ f' : Fin n'.1 → Fin 4, M_fn k σ_s a b' n' f')
      (fun b' _ => Finset.sum_nonneg fun n' _ => Finset.sum_nonneg fun f' _ => hM_nn k σ_s a b' n' f') (mem_univ b)) ?_
    refine le_trans (Finset.single_le_sum (f := fun a' : Fin 4 => ∑ b' : Fin 4, ∑ n' : Fin 3, ∑ f' : Fin n'.1 → Fin 4, M_fn k σ_s a' b' n' f')
      (fun a' _ => Finset.sum_nonneg fun b' _ => Finset.sum_nonneg fun n' _ => Finset.sum_nonneg fun f' _ => hM_nn k σ_s a' b' n' f') (mem_univ a)) ?_
    refine le_trans (Finset.single_le_sum (f := fun σ' : Bool => ∑ a' : Fin 4, ∑ b' : Fin 4, ∑ n' : Fin 3, ∑ f' : Fin n'.1 → Fin 4, M_fn k σ' a' b' n' f')
      (fun σ' _ => Finset.sum_nonneg fun a' _ => Finset.sum_nonneg fun b' _ => Finset.sum_nonneg fun n' _ => Finset.sum_nonneg fun f' _ => hM_nn k σ' a' b' n' f') (mem_univ σ_s)) ?_
    exact Finset.single_le_sum (f := fun k' : Fin 3 => ∑ σ' : Bool, ∑ a' : Fin 4, ∑ b' : Fin 4, ∑ n' : Fin 3, ∑ f' : Fin n'.1 → Fin 4, M_fn k' σ' a' b' n' f')
      (fun k' _ => Finset.sum_nonneg fun σ' _ => Finset.sum_nonneg fun a' _ => Finset.sum_nonneg fun b' _ => Finset.sum_nonneg fun n' _ => Finset.sum_nonneg fun f' _ => hM_nn k' σ' a' b' n' f') (mem_univ k)
  have ha1 := abs_nonneg (iterPderiv4 α (fun w => sphereGraphAdapterMat4 a₀ k σ_s w a b) z)
  have ha2 := abs_nonneg (iterPderiv4 α (fun w => (sphereGraphAdapterMat4 a₀ k σ_s w)⁻¹ a b) z)
  dsimp only [C_ad]
  exact ⟨by linarith, by linarith⟩


/-! ### Part 4B: Phase-Rotated Boosted Frame, Stationary Flow Pushforward, Horizon Second-Order Nullness, and Boosted Dilation Jacobian -/

/-- Phase-rotated pole-free boosted frame
`E_mat(r, q, ψ) = boostFrameMat4 T Z L₀ Ω_rot Ψ₀ r (rotZ3 ψ q) * rotZMat4 ψ`
at `ΦZ ψ (Ψ₀ r q) = Ψ₀ r (rotZ3 ψ q)`. -/
def collarPhaseFrameMat4 (T Z L₀ : VecField4) (Ω_rot : ℝ) (Ψ₀ : ℝ → Vec3 → Vec4)
    (r : ℝ) (q : Vec3) (ψ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  boostFrameMat4 T Z L₀ Ω_rot Ψ₀ r (rotZ3 ψ q) * rotZMat4 ψ

/-- Explicit inverse coframe `E_inv(r, q, ψ) = rotZMat4 (-ψ) * boostFrameInvMat4 ... (rotZ3 ψ q)`. -/
def collarPhaseFrameInvMat4 (T Z L₀ : VecField4) (Ω_rot : ℝ) (Ψ₀ : ℝ → Vec3 → Vec4)
    (r : ℝ) (q : Vec3) (ψ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  rotZMat4 (-ψ) * boostFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r (rotZ3 ψ q)

lemma abs_rotZMat4_le_one (θ : ℝ) (a b : Fin 4) : |rotZMat4 θ a b| ≤ 1 := by
  fin_cases a <;> fin_cases b <;>
    dsimp only [rotZMat4] <;> simp [Real.abs_cos_le_one, Real.abs_sin_le_one]

lemma collarPhaseFrameMat4_mul_inv
    {T Z L₀ : VecField4} {Ω_rot : ℝ} {Ψ₀ : ℝ → Vec3 → Vec4} {r : ℝ} {q : Vec3} (ψ : ℝ)
    (hr : r ≠ 0) (hq : (q 0) ^ 2 + (q 1) ^ 2 + (q 2) ^ 2 ≠ 0)
    (hdet : (collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ r (rotZ3 ψ q)).det ≠ 0) :
    collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r q ψ *
      collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r q ψ = 1 ∧
    collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r q ψ *
      collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r q ψ = 1 := by
  have hq' : (rotZ3 ψ q 0) ^ 2 + (rotZ3 ψ q 1) ^ 2 + (rotZ3 ψ q 2) ^ 2 ≠ 0 := by
    rw [rotZ3_norm_sq]; exact hq
  unfold collarPhaseFrameMat4 collarPhaseFrameInvMat4
  refine ⟨?_, ?_⟩
  · calc boostFrameMat4 T Z L₀ Ω_rot Ψ₀ r (rotZ3 ψ q) * rotZMat4 ψ *
          (rotZMat4 (-ψ) * boostFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r (rotZ3 ψ q))
        = boostFrameMat4 T Z L₀ Ω_rot Ψ₀ r (rotZ3 ψ q) *
            (rotZMat4 ψ * rotZMat4 (-ψ)) *
            boostFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r (rotZ3 ψ q) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [rotZMat4_mul_neg, Matrix.mul_one, boostFrameMat4_mul_inv hr hq' hdet]
  · calc rotZMat4 (-ψ) * boostFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r (rotZ3 ψ q) *
          (boostFrameMat4 T Z L₀ Ω_rot Ψ₀ r (rotZ3 ψ q) * rotZMat4 ψ)
        = rotZMat4 (-ψ) *
            (boostFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r (rotZ3 ψ q) *
              boostFrameMat4 T Z L₀ Ω_rot Ψ₀ r (rotZ3 ψ q)) *
            rotZMat4 ψ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [boostFrameMat4_inv_mul hr hq' hdet, Matrix.mul_one, rotZMat4_neg_mul]

lemma hasDerivAt_geom_pair {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E} {g : ℝ → F} {f' : E} {g' : F} {x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun z => (f z, g z)) (f', g') x := by
  simpa using (hf.hasFDerivAt.prodMk hg.hasFDerivAt).hasDerivAt

/-- If `[X, T] = 0` on an open flow-invariant domain `U` of `(ΦT, T)`, then `ΦT s` pushes `X`
forward to `X` (`jacobianMat4 (ΦT s) y *ᵥ X y = X (ΦT s y)` and `fderiv ℝ (ΦT s) y (X y) = X (ΦT s y)`). -/
lemma flow_pushforward_eq_of_lieBracket_zero
    {U : Set Vec4} (hOpen : IsOpen U)
    {T X : VecField4} {ΦT : ℝ → Vec4 → Vec4}
    (hΦT_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry ΦT) ((Set.univ : Set ℝ) ×ˢ U))
    (hΦT_U : ∀ s : ℝ, MapsTo (ΦT s) U U)
    (hΦT_zero : ∀ z ∈ U, ΦT 0 z = z)
    (hΦT_add : ∀ s₁ s₂ : ℝ, ∀ z ∈ U, ΦT (s₁ + s₂) z = ΦT s₁ (ΦT s₂ z))
    (hΦT_gen : ∀ z ∈ U, ∀ σ : Fin 4, HasDerivAt (fun s => ΦT s z σ) (T z σ) 0)
    (hX_sm : ContDiffOn ℝ (⊤ : ℕ∞) X U)
    (hbr : ∀ z ∈ U, lieBracket4 X T z = 0) :
    ∀ (s : ℝ) {y : Vec4}, y ∈ U →
      (∀ σ : Fin 4, ∑ μ : Fin 4, jacobianMat4 (ΦT s) y σ μ * X y μ = X (ΦT s y) σ) ∧
      fderiv ℝ (ΦT s) y (X y) = X (ΦT s y) := by
  have hOpenP : IsOpen ((Set.univ : Set ℝ) ×ˢ U) := isOpen_univ.prod hOpen
  have hXc : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => X z μ) U :=
    fun μ => (contDiffOn_const (c := EuclideanSpace.proj (𝕜 := ℝ) μ)).clm_apply hX_sm
  have hΦ_diffAt : ∀ (t : ℝ) {z : Vec4}, z ∈ U → DifferentiableAt ℝ (ΦT t) z := fun t {z} hz =>
    ((hΦT_sm.contDiffAt (hOpenP.mem_nhds ⟨trivial, hz⟩)).differentiableAt (by simp)).comp z
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) t z).differentiableAt
  have hJ0 : ∀ z ∈ U, jacobianMat4 (ΦT 0) z = 1 := by
    intro z hz; ext ρ a
    let proj : Vec4 →L[ℝ] ℝ := innerSL ℝ (basisVec4 ρ)
    have hproj : ∀ v : Vec4, proj v = v ρ := fun v => by
      change @inner ℝ Vec4 _ (basisVec4 ρ) v = v ρ
      fin_cases ρ <;> simp [basisVec4, PiLp.inner_apply, EuclideanSpace.single]
    have hev : (fun w : Vec4 => ΦT 0 w ρ) =ᶠ[nhds z] (fun w : Vec4 => proj w) := by
      filter_upwards [hOpen.mem_nhds hz] with w hw; rw [hproj, hΦT_zero w hw]
    change pderiv4 a (fun w => ΦT 0 w ρ) z = (1 : Matrix (Fin 4) (Fin 4) ℝ) ρ a
    unfold pderiv4; rw [hev.fderiv_eq, proj.fderiv, hproj (basisVec4 a)]
    fin_cases ρ <;> fin_cases a <;> simp [basisVec4, EuclideanSpace.single]
  have hJ_comp : ∀ (s₁ s₂ : ℝ) {z : Vec4}, z ∈ U →
      jacobianMat4 (ΦT (s₁ + s₂)) z = jacobianMat4 (ΦT s₁) (ΦT s₂ z) * jacobianMat4 (ΦT s₂) z := by
    intro s₁ s₂ z hz; ext m a; rw [Matrix.mul_apply]
    change pderiv4 a (fun w => ΦT (s₁ + s₂) w m) z =
      ∑ b : Fin 4, pderiv4 b (fun w => ΦT s₁ w m) (ΦT s₂ z) * pderiv4 a (fun w => ΦT s₂ w b) z
    let proj : Vec4 →L[ℝ] ℝ := innerSL ℝ (basisVec4 m)
    have hproj : ∀ v : Vec4, proj v = v m := fun v => by
      change @inner ℝ Vec4 _ (basisVec4 m) v = v m
      fin_cases m <;> simp [basisVec4, PiLp.inner_apply, EuclideanSpace.single]
    have hev : (fun w : Vec4 => ΦT (s₁ + s₂) w m) =ᶠ[nhds z] ((proj ∘ ΦT s₁) ∘ ΦT s₂) := by
      filter_upwards [hOpen.mem_nhds hz] with w hw; simp [Function.comp, hproj, hΦT_add s₁ s₂ w hw]
    unfold pderiv4; rw [hev.fderiv_eq]
    have hd1 : DifferentiableAt ℝ (proj ∘ ΦT s₁) (ΦT s₂ z) :=
      proj.differentiableAt.comp (ΦT s₂ z) (hΦ_diffAt s₁ (hΦT_U s₂ hz))
    have hd2 : DifferentiableAt ℝ (ΦT s₂) z := hΦ_diffAt s₂ hz
    rw [fderiv_comp z hd1 hd2, ContinuousLinearMap.comp_apply]
    let v : Vec4 := fderiv ℝ (ΦT s₂) z (basisVec4 a)
    have hv_coord : ∀ b : Fin 4, v b = fderiv ℝ (fun w => ΦT s₂ w b) z (basisVec4 a) := by
      intro b
      let pb : Vec4 →L[ℝ] ℝ := innerSL ℝ (basisVec4 b)
      have hpb : ∀ u : Vec4, pb u = u b := fun u => by
        change @inner ℝ Vec4 _ (basisVec4 b) u = u b
        fin_cases b <;> simp [basisVec4, PiLp.inner_apply, EuclideanSpace.single]
      have hfn : (fun w : Vec4 => ΦT s₂ w b) = pb ∘ ΦT s₂ := by ext w; exact (hpb (ΦT s₂ w)).symm
      rw [hfn, fderiv_comp z pb.differentiableAt hd2, pb.fderiv, ContinuousLinearMap.comp_apply, hpb v]
    change fderiv ℝ (proj ∘ ΦT s₁) (ΦT s₂ z) v = _
    rw [vec4_eq_sum_basis v, map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_smul, smul_eq_mul, hv_coord b]
    have hfn_m : (fun w : Vec4 => ΦT s₁ w m) = proj ∘ ΦT s₁ := by ext w; exact (hproj (ΦT s₁ w)).symm
    rw [hfn_m]; ring
  -- Derivative at h = 0 of h ↦ jacobianMat4 (ΦT (-h)) (ΦT h y₀) ρ μ is -pderiv4 μ (T · ρ) y₀
  have hJ_pull_deriv0 : ∀ y₀ ∈ U, ∀ ρ μ : Fin 4,
      HasDerivAt (fun h => jacobianMat4 (ΦT (-h)) (ΦT h y₀) ρ μ)
        (-pderiv4 μ (fun z => T z ρ) y₀) 0 := by
    intro y₀ hy₀ ρ μ
    let proj : Vec4 →L[ℝ] ℝ := innerSL ℝ (basisVec4 ρ)
    have hproj : ∀ v : Vec4, proj v = v ρ := fun v => by
      change @inner ℝ Vec4 _ (basisVec4 ρ) v = v ρ
      fin_cases ρ <;> simp [basisVec4, PiLp.inner_apply, EuclideanSpace.single]
    let F : ℝ × Vec4 → ℝ := proj ∘ Function.uncurry ΦT
    have hF_val : ∀ t z, F (t, z) = ΦT t z ρ := fun t z => hproj (ΦT t z)
    have hF_cd : ContDiffOn ℝ (⊤ : ℕ∞) F ((Set.univ : Set ℝ) ×ˢ U) := proj.contDiff.comp_contDiffOn hΦT_sm
    have hF_at : ContDiffAt ℝ (⊤ : ℕ∞) F ((0 : ℝ), y₀) := hF_cd.contDiffAt (hOpenP.mem_nhds ⟨trivial, hy₀⟩)
    have hsymm : IsSymmSndFDerivAt ℝ F ((0 : ℝ), y₀) := hF_at.isSymmSndFDerivAt (by simp)
    have hDF_diff : DifferentiableAt ℝ (fderiv ℝ F) ((0 : ℝ), y₀) :=
      (hF_at.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
    let ev_μ : ((ℝ × Vec4) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), basisVec4 μ)
    let ev_1 : ((ℝ × Vec4) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : Vec4))
    let G_J : ℝ × Vec4 → ℝ := fun p => ev_μ (fderiv ℝ F p)
    have hGJ_eq : ∀ t : ℝ, ∀ z ∈ U, jacobianMat4 (ΦT t) z ρ μ = G_J (t, z) := by
      intro t z hz
      change pderiv4 μ (fun w => ΦT t w ρ) z = _
      unfold pderiv4; simp_rw [← hF_val]
      have hd : DifferentiableAt ℝ F (t, z) :=
        (hF_cd.contDiffAt (hOpenP.mem_nhds ⟨trivial, hz⟩)).differentiableAt (by simp)
      have hc := hd.hasFDerivAt.comp z (hasFDerivAt_prodMk_right (𝕜 := ℝ) t z)
      change (fderiv ℝ (F ∘ fun w => (t, w)) z) (basisVec4 μ) = _
      rw [hc.fderiv]; rfl
    have hGJ_diff : DifferentiableAt ℝ G_J ((0 : ℝ), y₀) := ev_μ.differentiableAt.comp _ hDF_diff
    -- Along z ∈ U at t = 0, G_J(0, z) = (1 : Matrix) ρ μ is locally constant, so spatial fderiv is 0
    have hGJ_z0 : ∀ v : Vec4, fderiv ℝ G_J ((0 : ℝ), y₀) (0, v) = 0 := by
      intro v
      have hc_z : HasFDerivAt (fun z : Vec4 => G_J (0, z))
          ((fderiv ℝ G_J ((0 : ℝ), y₀)).comp (ContinuousLinearMap.inr ℝ ℝ Vec4)) y₀ :=
        hGJ_diff.hasFDerivAt.comp y₀ (hasFDerivAt_prodMk_right (𝕜 := ℝ) (0 : ℝ) y₀)
      have hev_c : (fun z : Vec4 => G_J (0, z)) =ᶠ[nhds y₀]
          fun _ => (1 : Matrix (Fin 4) (Fin 4) ℝ) ρ μ := by
        filter_upwards [hOpen.mem_nhds hy₀] with z hz
        rw [← hGJ_eq 0 z hz, hJ0 z hz]
      have h0 := hc_z.fderiv
      rw [hev_c.fderiv_eq, fderiv_const_apply] at h0
      simpa using ContinuousLinearMap.ext_iff.mp h0.symm v
    -- t-derivative of G_J at (0, y₀) is pderiv4 μ (T · ρ) y₀
    have hT_eq : (fun z : Vec4 => T z ρ) =ᶠ[nhds y₀] (fun z : Vec4 => ev_1 (fderiv ℝ F ((0 : ℝ), z))) := by
      filter_upwards [hOpen.mem_nhds hy₀] with z hz
      have hd : DifferentiableAt ℝ F ((0 : ℝ), z) :=
        (hF_cd.contDiffAt (hOpenP.mem_nhds ⟨trivial, hz⟩)).differentiableAt (by simp)
      have hc : HasDerivAt (fun h : ℝ => F (h, z)) (fderiv ℝ F ((0 : ℝ), z) (1, 0)) (0 : ℝ) :=
        hd.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
          (hasDerivAt_geom_pair (hasDerivAt_id (0 : ℝ)) (hasDerivAt_const (0 : ℝ) z))
      simp_rw [hF_val] at hc
      exact (hΦT_gen z hz ρ).unique hc
    have hGJ_t0 : fderiv ℝ G_J ((0 : ℝ), y₀) (1, 0) = pderiv4 μ (fun z => T z ρ) y₀ := by
      unfold pderiv4; rw [hT_eq.fderiv_eq]
      have hc := ev_1.hasFDerivAt.comp y₀
        (hDF_diff.hasFDerivAt.comp y₀ (hasFDerivAt_prodMk_right (𝕜 := ℝ) (0 : ℝ) y₀))
      change _ = (fderiv ℝ ((fun z => ev_1 (fderiv ℝ F (0, z)))) y₀) (basisVec4 μ)
      have h1 : fderiv ℝ (fun z => ev_1 (fderiv ℝ F (0, z))) y₀ (basisVec4 μ) =
          fderiv ℝ (fderiv ℝ F) ((0 : ℝ), y₀) (0, basisVec4 μ) (1, 0) := by
        change (fderiv ℝ (ev_1 ∘ (fderiv ℝ F ∘ fun z => (0, z))) y₀) (basisVec4 μ) = _
        rw [hc.fderiv]; rfl
      rw [h1, ← hsymm.eq ((1 : ℝ), (0 : Vec4)) ((0 : ℝ), basisVec4 μ)]
      have hc2 : HasFDerivAt G_J (ev_μ.comp (fderiv ℝ (fderiv ℝ F) ((0 : ℝ), y₀))) ((0 : ℝ), y₀) :=
        ev_μ.hasFDerivAt.comp _ hDF_diff.hasFDerivAt
      rw [hc2.fderiv]; rfl
    have hγ : HasDerivAt (fun h : ℝ => (-h, ΦT h y₀)) ((-1 : ℝ), T y₀) 0 :=
      hasDerivAt_geom_pair (hasDerivAt_neg (0 : ℝ)) (hasDerivAt_vec4_of_coords (hΦT_gen y₀ hy₀))
    have hGJ_at : DifferentiableAt ℝ G_J (-0, ΦT 0 y₀) := by
      rw [neg_zero, hΦT_zero y₀ hy₀]; exact hGJ_diff
    have hcomp := hGJ_at.hasFDerivAt.comp_hasDerivAt 0 hγ
    rw [neg_zero, hΦT_zero y₀ hy₀] at hcomp
    have hval : fderiv ℝ G_J (0, y₀) (-1, T y₀) = -pderiv4 μ (fun z => T z ρ) y₀ := by
      have hsplit : ((-1 : ℝ), T y₀) = (-1 : ℝ) • ((1 : ℝ), (0 : Vec4)) + ((0 : ℝ), T y₀) := by
        ext <;> simp
      rw [hsplit, map_add, map_smul, smul_eq_mul, hGJ_t0, hGJ_z0 (T y₀)]
      ring
    rw [hval] at hcomp
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards [Filter.univ_mem] with h _
    exact hGJ_eq (-h) (ΦT h y₀) (hΦT_U h hy₀)
  -- Now prove V(s) := J(ΦT (-s)) (ΦT s y) *ᵥ X (ΦT s y) is constant in s!
  intro s y hy
  let V : ℝ → Fin 4 → ℝ := fun t ρ =>
    ∑ μ : Fin 4, jacobianMat4 (ΦT (-t)) (ΦT t y) ρ μ * X (ΦT t y) μ
  have hV_deriv0 : ∀ t : ℝ, ∀ σ : Fin 4, HasDerivAt (fun u => V u σ) 0 t := by
    intro t σ
    let y₀ := ΦT t y
    have hy₀ : y₀ ∈ U := hΦT_U t hy
    have hshift : ∀ h : ℝ, V (h + t) σ =
        ∑ ρ : Fin 4, jacobianMat4 (ΦT (-t)) y₀ σ ρ *
          (∑ μ : Fin 4, jacobianMat4 (ΦT (-h)) (ΦT h y₀) ρ μ * X (ΦT h y₀) μ) := by
      intro h
      dsimp only [V, y₀]
      have h1 : ΦT (h + t) y = ΦT h (ΦT t y) := hΦT_add h t y hy
      have h2 : -(h + t) = -t + -h := by ring
      rw [h1, h2, hJ_comp (-t) (-h) (hΦT_U h hy₀)]
      have h3 : ΦT (-h) (ΦT h (ΦT t y)) = ΦT t y := by
        rw [← hΦT_add (-h) h (ΦT t y) hy₀, neg_add_cancel, hΦT_zero _ hy₀]
      rw [h3]
      simp only [Matrix.mul_apply, Fin.sum_univ_four]; ring
    have hX_d0 : ∀ μ : Fin 4, HasDerivAt (fun h => X (ΦT h y₀) μ)
        (∑ ν : Fin 4, T y₀ ν * pderiv4 ν (fun z => X z μ) y₀) 0 := by
      intro μ
      have hXd : DifferentiableAt ℝ (fun z => X z μ) (ΦT 0 y₀) := by
        rw [hΦT_zero y₀ hy₀]
        exact ((hXc μ).contDiffAt (hOpen.mem_nhds hy₀)).differentiableAt (by simp)
      have hc := hXd.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_vec4_of_coords (hΦT_gen y₀ hy₀))
      rw [hΦT_zero y₀ hy₀] at hc
      have hlin : fderiv ℝ (fun z => X z μ) y₀ (T y₀) =
          ∑ ν : Fin 4, T y₀ ν * pderiv4 ν (fun z => X z μ) y₀ := by
        conv_lhs => rw [vec4_eq_sum_basis (T y₀)]
        rw [map_sum]; refine Finset.sum_congr rfl fun ν _ => by rw [map_smul, smul_eq_mul]; rfl
      rwa [hlin] at hc
    have hinner_d0 : ∀ ρ : Fin 4,
        HasDerivAt (fun h => ∑ μ : Fin 4, jacobianMat4 (ΦT (-h)) (ΦT h y₀) ρ μ * X (ΦT h y₀) μ) 0 0 := by
      intro ρ
      have hs := HasDerivAt.sum (u := (univ : Finset (Fin 4))) fun μ _ =>
        (hJ_pull_deriv0 y₀ hy₀ ρ μ).mul (hX_d0 μ)
      convert (by simpa [Finset.sum_fn] using hs) using 1
      rw [hΦT_zero y₀ hy₀, hJ0 y₀ hy₀]
      have hbr0 : (lieBracket4 X T y₀) ρ = 0 := by rw [hbr y₀ hy₀]; simp
      unfold lieBracket4 at hbr0
      simp only [WithLp.equiv_symm_apply] at hbr0
      simp only [Matrix.one_apply, Fin.sum_univ_four] at hbr0 ⊢
      fin_cases ρ <;> simp at hbr0 ⊢ <;> linarith
    have hd0 : HasDerivAt (fun h => V (h + t) σ) 0 0 := by
      simp_rw [hshift]
      have hs := HasDerivAt.sum (u := (univ : Finset (Fin 4))) fun ρ _ =>
        (hinner_d0 ρ).const_mul (jacobianMat4 (ΦT (-t)) y₀ σ ρ)
      convert (by simpa [Finset.sum_fn] using hs) using 1
    have hsub : HasDerivAt (fun u : ℝ => u - t) 1 t := by
      simpa using (hasDerivAt_id t).sub_const t
    have hcomp := hd0.comp_of_eq t hsub (sub_self t).symm
    have hfn : ((fun h => V (h + t) σ) ∘ fun u => u - t) = fun u => V u σ := by
      ext u; simp [Function.comp, sub_add_cancel]
    rw [hfn, mul_one] at hcomp
    exact hcomp
  have hV_eq : ∀ ρ : Fin 4, V s ρ = X y ρ := by
    intro ρ
    let f : ℝ → ℝ := fun u => V u ρ - V 0 ρ
    have hf0 : f 0 = 0 := sub_self _
    have hfd : ∀ u ∈ Icc (-|s|) |s|, HasDerivAt f 0 u := fun u _ =>
      (hV_deriv0 u ρ).sub_const (V 0 ρ)
    have hm := (mvt_abs_le_mul_abs (abs_nonneg s) le_rfl hfd hf0 (fun _ _ => by simp)).1
      s ⟨neg_abs_le s, le_abs_self s⟩
    rw [zero_mul, abs_nonpos_iff, sub_eq_zero] at hm
    rw [hm]
    dsimp [V]
    rw [neg_zero, hΦT_zero y hy, hJ0 y hy]
    simp [Matrix.one_apply]
  have hmul_id : jacobianMat4 (ΦT s) y * jacobianMat4 (ΦT (-s)) (ΦT s y) = 1 := by
    have h1 := hJ_comp s (-s) (hΦT_U s hy)
    have h2 : ΦT (-s) (ΦT s y) = y := by
      rw [← hΦT_add (-s) s y hy, neg_add_cancel, hΦT_zero y hy]
    rw [add_neg_cancel, hJ0 _ (hΦT_U s hy), h2] at h1
    exact h1.symm
  have hcoord : ∀ σ : Fin 4, ∑ μ : Fin 4, jacobianMat4 (ΦT s) y σ μ * X y μ = X (ΦT s y) σ := by
    intro σ
    simp_rw [← hV_eq]
    dsimp only [V]
    calc ∑ μ : Fin 4, jacobianMat4 (ΦT s) y σ μ *
            (∑ ν : Fin 4, jacobianMat4 (ΦT (-s)) (ΦT s y) μ ν * X (ΦT s y) ν)
        = ∑ ν : Fin 4, (jacobianMat4 (ΦT s) y * jacobianMat4 (ΦT (-s)) (ΦT s y)) σ ν *
            X (ΦT s y) ν := by
            simp only [Matrix.mul_apply, Fin.sum_univ_four]; ring
      _ = X (ΦT s y) σ := by rw [hmul_id]; simp [Matrix.one_apply]
  refine ⟨hcoord, ?_⟩
  ext σ
  let proj : Vec4 →L[ℝ] ℝ := innerSL ℝ (basisVec4 σ)
  have hproj : ∀ v : Vec4, proj v = v σ := fun v => by
    change @inner ℝ Vec4 _ (basisVec4 σ) v = v σ
    fin_cases σ <;> simp [basisVec4, PiLp.inner_apply, EuclideanSpace.single]
  have hd : DifferentiableAt ℝ (ΦT s) y := hΦ_diffAt s hy
  rw [← hcoord σ]
  change (EuclideanSpace.proj (𝕜 := ℝ) σ) (fderiv ℝ (ΦT s) y (X y)) = _
  conv_lhs => rw [vec4_eq_sum_basis (X y)]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [map_smul, map_smul, smul_eq_mul]
  have hfn : (fun z : Vec4 => ΦT s z σ) = proj ∘ ΦT s := by ext z; exact (hproj (ΦT s z)).symm
  change X y μ * (fderiv ℝ (ΦT s) y (basisVec4 μ)) σ =
    pderiv4 μ (fun z => ΦT s z σ) y * X y μ
  unfold pderiv4
  rw [hfn, fderiv_comp y proj.differentiableAt hd, proj.fderiv, ContinuousLinearMap.comp_apply,
      hproj (fderiv ℝ (ΦT s) y (basisVec4 μ)), mul_comm]

/-- Horizon second-order nullness of `K = T - Ω_rot • Z`: along `r ↦ Ψ₀ r q` (`q ∈ O_S2`),
both `g(K, K)(Ψ₀ 0 q) = 0` and `(∂/∂r)|_{r=0} [g(K, K)(Ψ₀ r q)] = 0`. -/
lemma horizon_collarHorizonGen4_norm_and_deriv_zero
    {U H : Set Vec4} (hOpenU : IsOpen U)
    {g : Sym2Field4} {T Z L₀ : VecField4} {ΦT ΦZ : ℝ → Vec4 → Vec4}
    {r_aff Γ_DL : Vec4 → ℝ} {Ψ₀ : ℝ → Vec3 → Vec4} {O_S2 : Set Vec3} (hOpen_O : IsOpen O_S2)
    {Ω_rot r₀ : ℝ} (hr₀ : 0 < r₀)
    (hg_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) U)
    (hSymm : ∀ x ∈ U, (g x).IsSymm)
    (hdet : ∀ x ∈ U, (g x).det ≠ 0)
    (hT_sm : ContDiffOn ℝ (⊤ : ℕ∞) T U)
    (hZ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Z U)
    (hL₀_sm : ContDiffOn ℝ (⊤ : ℕ∞) L₀ U)
    (hH_ra : H = {x ∈ U | r_aff x = 0})
    (hra_ΦT : ∀ s : ℝ, ∀ x ∈ U, r_aff (ΦT s x) = r_aff x)
    (hra_ΦZ : ∀ θ : ℝ, ∀ x ∈ U, r_aff (ΦZ θ x) = r_aff x)
    (hΦT_U : ∀ s : ℝ, MapsTo (ΦT s) U U)
    (hΦT_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry ΦT) ((Set.univ : Set ℝ) ×ˢ U))
    (hΦT_zero : ∀ x ∈ U, ΦT 0 x = x)
    (hΦT_gen : ∀ x ∈ U, ∀ σ : Fin 4, HasDerivAt (fun s => ΦT s x σ) (T x σ) 0)
    (hΦZ_U : ∀ θ : ℝ, MapsTo (ΦZ θ) U U)
    (hΦZ_zero : ∀ x ∈ U, ΦZ 0 x = x)
    (hΦZ_gen : ∀ x ∈ U, ∀ σ : Fin 4, HasDerivAt (fun θ => ΦZ θ x σ) (Z x σ) 0)
    (hKL₀_H : ∀ x ∈ H, bilinForm4 (g x) (T x - Ω_rot • Z x) (L₀ x) = 1)
    (hL₀_Z : ∀ x ∈ U, lieBracket4 L₀ Z x = 0)
    (hL₀_T : ∀ x ∈ U, lieBracket4 L₀ T x = 0)
    (hK_null : ∀ x ∈ H, quadForm4 (g x) (T x - Ω_rot • Z x) = 0)
    (hK_geod : ∀ x ∈ H, covDerivVec4 g (fun z => T z - Ω_rot • Z z) (fun z => T z - Ω_rot • Z z) x = 0)
    (hΨ₀_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Ψ₀) (Ioo (-r₀) r₀ ×ˢ O_S2))
    (hΨ₀_U : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, Ψ₀ r q ∈ U)
    (hΨ₀_H : ∀ q ∈ O_S2, Ψ₀ 0 q ∈ H)
    (hΨ₀_deriv : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2,
      HasDerivAt (fun s => Ψ₀ s q) (Γ_DL (Ψ₀ 0 q) • L₀ (Ψ₀ r q)) r) :
    let F_KK : ℝ × Vec3 → ℝ := fun p =>
      quadForm4 (g (Ψ₀ p.1 p.2)) (collarHorizonGen4 T Z Ω_rot (Ψ₀ p.1 p.2))
    ContDiffOn ℝ (⊤ : ℕ∞) F_KK (Ioo (-r₀) r₀ ×ˢ O_S2) ∧
    (∀ q ∈ O_S2, F_KK (0, q) = 0) ∧
    (∀ q ∈ O_S2, fderiv ℝ F_KK (0, q) (1, 0) = 0) := by
  intro F_KK
  let K : VecField4 := collarHorizonGen4 T Z Ω_rot
  have hK_sm : ContDiffOn ℝ (⊤ : ℕ∞) K U :=
    hT_sm.sub ((contDiffOn_const (c := Ω_rot)).smul hZ_sm)
  have hKc : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => K x μ) U :=
    fun μ => (contDiffOn_const (c := EuclideanSpace.proj (𝕜 := ℝ) μ)).clm_apply hK_sm
  have hTc : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => T x μ) U :=
    fun μ => (contDiffOn_const (c := EuclideanSpace.proj (𝕜 := ℝ) μ)).clm_apply hT_sm
  have hZc : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => Z x μ) U :=
    fun μ => (contDiffOn_const (c := EuclideanSpace.proj (𝕜 := ℝ) μ)).clm_apply hZ_sm
  have hL₀c : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => L₀ x μ) U :=
    fun μ => (contDiffOn_const (c := EuclideanSpace.proj (𝕜 := ℝ) μ)).clm_apply hL₀_sm
  have hOpenS : IsOpen (Ioo (-r₀) r₀ ×ˢ O_S2) := isOpen_Ioo.prod hOpen_O
  have hΨ_maps : MapsTo (Function.uncurry Ψ₀) (Ioo (-r₀) r₀ ×ˢ O_S2) U :=
    fun p hp => hΨ₀_U p.1 hp.1 p.2 hp.2
  have hF_sm : ContDiffOn ℝ (⊤ : ℕ∞) F_KK (Ioo (-r₀) r₀ ×ˢ O_S2) := by
    have hfn : F_KK = fun p => ∑ μ : Fin 4, ∑ ν : Fin 4,
        g (Function.uncurry Ψ₀ p) μ ν * K (Function.uncurry Ψ₀ p) μ * K (Function.uncurry Ψ₀ p) ν := rfl
    rw [hfn]
    exact ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
      (((hg_sm μ ν).comp hΨ₀_sm hΨ_maps).mul ((hKc μ).comp hΨ₀_sm hΨ_maps)).mul
        ((hKc ν).comp hΨ₀_sm hΨ_maps)
  -- Metric compatibility helper on U: X(g(Y, W)) = g(∇_X Y, W) + g(Y, ∇_X W)
  have hmet_compat : ∀ {x : Vec4} (hx : x ∈ U) (X Y W : VecField4),
      (∀ μ, DifferentiableAt ℝ (fun z => Y z μ) x) →
      (∀ μ, DifferentiableAt ℝ (fun z => W z μ) x) →
      ∑ α : Fin 4, X x α * pderiv4 α (fun z => bilinForm4 (g z) (Y z) (W z)) x =
        bilinForm4 (g x) (covDerivVec4 g X Y x) (W x) +
        bilinForm4 (g x) (Y x) (covDerivVec4 g X W x) := by
    intro x hx X Y W hYd hWd
    have hgd : ∀ μ ν : Fin 4, DifferentiableAt ℝ (fun z => g z μ ν) x :=
      fun μ ν => ((hg_sm μ ν).contDiffAt (hOpenU.mem_nhds hx)).differentiableAt (by simp)
    have hpd_bilin : ∀ α : Fin 4,
        pderiv4 α (fun z => bilinForm4 (g z) (Y z) (W z)) x =
          ∑ μ : Fin 4, ∑ ν : Fin 4,
            ((pderiv4 α (fun z => g z μ ν) x * Y x μ + g x μ ν * pderiv4 α (fun z => Y z μ) x) * W x ν +
             g x μ ν * Y x μ * pderiv4 α (fun z => W z ν) x) := by
      intro α; unfold bilinForm4
      rw [pderiv4_sum univ (f := fun μ z => ∑ ν, g z μ ν * Y z μ * W z ν)
        (fun μ _ => DifferentiableAt.fun_sum fun ν _ => ((hgd μ ν).fun_mul (hYd μ)).fun_mul (hWd ν)) α]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [pderiv4_sum univ (f := fun ν z => g z μ ν * Y z μ * W z ν)
        (fun ν _ => ((hgd μ ν).fun_mul (hYd μ)).fun_mul (hWd ν)) α]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [pderiv4_mul ((hgd μ ν).fun_mul (hYd μ)) (hWd ν) α, pderiv4_mul (hgd μ ν) (hYd μ) α]
    simp_rw [hpd_bilin]
    have hgs : ∀ a b : Fin 4, g x a b = g x b a := fun a b => by
      simpa [Matrix.transpose_apply] using congr_fun (congr_fun (hSymm x hx) b) a
    have hmc : ∀ α μ ν : Fin 4, pderiv4 α (fun z => g z μ ν) x =
        (∑ σ : Fin 4, g x σ ν * christoffel4 g x σ α μ) +
        (∑ σ : Fin 4, g x μ σ * christoffel4 g x σ α ν) := by
      intro α μ ν
      have h1 := sum_metric_mul_christoffel4 hdet hx ν α μ
      have h2 := sum_metric_mul_christoffel4 hdet hx μ α ν
      have h1' : (∑ σ : Fin 4, g x σ ν * christoffel4 g x σ α μ) =
          ∑ σ : Fin 4, g x ν σ * christoffel4 g x σ α μ :=
        Finset.sum_congr rfl fun σ _ => by rw [hgs σ ν]
      have hps : pderiv4 α (fun z => g z ν μ) x = pderiv4 α (fun z => g z μ ν) x :=
        pderiv4_metric_symm hOpenU hSymm hx α ν μ
      rw [h1', h1, h2, hps]; ring
    simp_rw [hmc]
    have hsw3 : ∀ (F : Fin 4 → Fin 4 → Fin 4 → ℝ),
        (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, F a b c) =
        (∑ c : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4, F a b c) := by
      intro F
      trans (∑ a : Fin 4, ∑ c : Fin 4, ∑ b : Fin 4, F a b c)
      · refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
      · exact Finset.sum_comm
    have hrhs1 : bilinForm4 (g x) (covDerivVec4 g X Y x) (W x) =
        ∑ α : Fin 4, X x α *
          (∑ σ : Fin 4, ∑ ν : Fin 4,
            (g x σ ν * pderiv4 α (fun z => Y z σ) x * W x ν +
             ∑ μ : Fin 4, g x σ ν * christoffel4 g x σ α μ * Y x μ * W x ν)) := by
      unfold bilinForm4 covDerivVec4 covDerivAlongVec4
      trans (∑ σ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, X x α *
          (g x σ ν * pderiv4 α (fun z => Y z σ) x * W x ν +
           ∑ μ : Fin 4, g x σ ν * christoffel4 g x σ α μ * Y x μ * W x ν))
      · refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun ν _ => ?_
        change g x σ ν * (∑ α : Fin 4, X x α *
          (pderiv4 α (fun z => Y z σ) x + ∑ μ : Fin 4, christoffel4 g x σ α μ * Y x μ)) * W x ν = _
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun α _ => ?_
        simp only [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
        congr 1
        · ring
        · refine Finset.sum_congr rfl fun μ _ => by ring
      · rw [hsw3]
        refine Finset.sum_congr rfl fun α _ => by simp only [Finset.mul_sum]
    have hrhs2 : bilinForm4 (g x) (Y x) (covDerivVec4 g X W x) =
        ∑ α : Fin 4, X x α *
          (∑ μ : Fin 4, ∑ σ : Fin 4,
            (g x μ σ * Y x μ * pderiv4 α (fun z => W z σ) x +
             ∑ ν : Fin 4, g x μ σ * christoffel4 g x σ α ν * Y x μ * W x ν)) := by
      unfold bilinForm4 covDerivVec4 covDerivAlongVec4
      trans (∑ μ : Fin 4, ∑ σ : Fin 4, ∑ α : Fin 4, X x α *
          (g x μ σ * Y x μ * pderiv4 α (fun z => W z σ) x +
           ∑ ν : Fin 4, g x μ σ * christoffel4 g x σ α ν * Y x μ * W x ν))
      · refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun σ _ => ?_
        change g x μ σ * Y x μ * (∑ α : Fin 4, X x α *
          (pderiv4 α (fun z => W z σ) x + ∑ ν : Fin 4, christoffel4 g x σ α ν * W x ν)) = _
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        simp only [mul_add, Finset.mul_sum]
        congr 1
        · ring
        · refine Finset.sum_congr rfl fun ν _ => by ring
      · rw [hsw3]
        refine Finset.sum_congr rfl fun α _ => by simp only [Finset.mul_sum]
    rw [hrhs1, hrhs2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← mul_add]
    congr 1
    simp only [Fin.sum_univ_four]
    ring
  refine ⟨hF_sm, fun q hq => hK_null _ (hΨ₀_H q hq), fun q hq => ?_⟩
  have h0_ioo : (0 : ℝ) ∈ Ioo (-r₀) r₀ := ⟨by linarith, hr₀⟩
  let x := Ψ₀ 0 q
  have hxH : x ∈ H := hΨ₀_H q hq
  have hxU : x ∈ U := hΨ₀_U 0 h0_ioo q hq
  have hKd : ∀ μ, DifferentiableAt ℝ (fun z => K z μ) x :=
    fun μ => ((hKc μ).contDiffAt (hOpenU.mem_nhds hxU)).differentiableAt (by simp)
  have hL₀d : ∀ μ, DifferentiableAt ℝ (fun z => L₀ z μ) x :=
    fun μ => ((hL₀c μ).contDiffAt (hOpenU.mem_nhds hxU)).differentiableAt (by simp)
  -- 1. γ_K(s) = ΦT s (ΦZ (-Ω_rot * s) x) ∈ H for all s, so K(g(K, L₀))(x) = 0
  let γ_K : ℝ → Vec4 := fun s => ΦT s (ΦZ (-Ω_rot * s) x)
  have hγ_H : ∀ s : ℝ, γ_K s ∈ H := by
    intro s
    rw [hH_ra] at hxH ⊢
    refine ⟨hΦT_U s (hΦZ_U (-Ω_rot * s) hxH.1), ?_⟩
    rw [hra_ΦT s _ (hΦZ_U (-Ω_rot * s) hxH.1), hra_ΦZ (-Ω_rot * s) x hxH.1, hxH.2]
  have hγ_deriv : HasDerivAt γ_K (K x) 0 := by
    have hZ_d : HasDerivAt (fun s : ℝ => ΦZ (-Ω_rot * s) x) ((-Ω_rot) • Z x) 0 := by
      have hm : HasDerivAt (fun s : ℝ => -Ω_rot * s) (-Ω_rot) (0 : ℝ) := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-Ω_rot)
      have hz0 : HasDerivAt (fun θ : ℝ => ΦZ θ x) (Z x) (-Ω_rot * (0 : ℝ)) := by
        rw [mul_zero]; exact hasDerivAt_vec4_of_coords (hΦZ_gen x hxU)
      exact hz0.scomp (0 : ℝ) hm
    have hOpenP : IsOpen ((Set.univ : Set ℝ) ×ˢ U) := isOpen_univ.prod hOpenU
    have hΦT_diff : DifferentiableAt ℝ (Function.uncurry ΦT) (0, ΦZ (-Ω_rot * 0) x) := by
      rw [mul_zero, hΦZ_zero x hxU]
      exact (hΦT_sm.contDiffAt (hOpenP.mem_nhds ⟨trivial, hxU⟩)).differentiableAt (by simp)
    have hpair : HasDerivAt (fun s : ℝ => (s, ΦZ (-Ω_rot * s) x)) (1, (-Ω_rot) • Z x) 0 :=
      hasDerivAt_geom_pair (hasDerivAt_id 0) hZ_d
    have hcomp := hΦT_diff.hasFDerivAt.comp_hasDerivAt 0 hpair
    rw [mul_zero, hΦZ_zero x hxU] at hcomp
    -- Split (1, -Ω_rot • Z x) = (1, 0) + (0, -Ω_rot • Z x), where ΦT(0, z) = z gives fderiv(0, v) = v!
    have hsplit : ((1 : ℝ), (-Ω_rot) • Z x) = ((1 : ℝ), (0 : Vec4)) + ((0 : ℝ), (-Ω_rot) • Z x) := by
      ext <;> simp
    have hf1 : fderiv ℝ (Function.uncurry ΦT) (0, x) (1, 0) = T x := by
      have hc1 := ((hΦT_sm.contDiffAt (hOpenP.mem_nhds ⟨trivial, hxU⟩)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0
        (hasDerivAt_geom_pair (hasDerivAt_id 0) (hasDerivAt_const 0 x))
      exact hc1.unique (hasDerivAt_vec4_of_coords (hΦT_gen x hxU))
    have hf2 : fderiv ℝ (Function.uncurry ΦT) (0, x) (0, (-Ω_rot) • Z x) = (-Ω_rot) • Z x := by
      have hc2 : HasFDerivAt (fun z : Vec4 => Function.uncurry ΦT (0, z))
          ((fderiv ℝ (Function.uncurry ΦT) (0, x)).comp (ContinuousLinearMap.inr ℝ ℝ Vec4)) x :=
        ((hΦT_sm.contDiffAt (hOpenP.mem_nhds ⟨trivial, hxU⟩)).differentiableAt (by simp)).hasFDerivAt.comp x
          (hasFDerivAt_prodMk_right (𝕜 := ℝ) (0 : ℝ) x)
      have hev_id : (fun z : Vec4 => Function.uncurry ΦT (0, z)) =ᶠ[nhds x] id := by
        filter_upwards [hOpenU.mem_nhds hxU] with z hz; exact hΦT_zero z hz
      have hid := hc2.fderiv
      rw [hev_id.fderiv_eq, fderiv_id] at hid
      simpa using ContinuousLinearMap.ext_iff.mp hid.symm ((-Ω_rot) • Z x)
    rw [hsplit, map_add, hf1, hf2] at hcomp
    have hK_eq : T x + (-Ω_rot) • Z x = K x := by
      rw [neg_smul, ← sub_eq_add_neg]; rfl
    rw [hK_eq] at hcomp
    exact hcomp
  have hKL_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => bilinForm4 (g z) (K z) (L₀ z)) U :=
    ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ => ((hg_sm μ ν).mul (hKc μ)).mul (hL₀c ν)
  have hKL_d : DifferentiableAt ℝ (fun z => bilinForm4 (g z) (K z) (L₀ z)) (γ_K 0) := by
    have h0 : γ_K 0 = x := by dsimp [γ_K]; rw [mul_zero, hΦZ_zero x hxU, hΦT_zero x hxU]
    rw [h0]; exact (hKL_sm.contDiffAt (hOpenU.mem_nhds hxU)).differentiableAt (by simp)
  have hKL_along := hKL_d.hasFDerivAt.comp_hasDerivAt 0 hγ_deriv
  have h0_γ : γ_K 0 = x := by dsimp [γ_K]; rw [mul_zero, hΦZ_zero x hxU, hΦT_zero x hxU]
  rw [h0_γ] at hKL_along
  have hKL_const : ((fun z => bilinForm4 (g z) (K z) (L₀ z)) ∘ γ_K) = fun _ => (1 : ℝ) := by
    ext s; exact hKL₀_H (γ_K s) (hγ_H s)
  have hK_dir0 : ∑ α : Fin 4, K x α * pderiv4 α (fun z => bilinForm4 (g z) (K z) (L₀ z)) x = 0 := by
    have h1 : fderiv ℝ (fun z => bilinForm4 (g z) (K z) (L₀ z)) x (K x) = 0 := by
      rw [hKL_const] at hKL_along
      exact hKL_along.unique (hasDerivAt_const 0 (1 : ℝ))
    rw [← h1]
    conv_rhs => rw [vec4_eq_sum_basis (K x)]
    rw [map_sum]; refine Finset.sum_congr rfl fun α _ => by rw [map_smul, smul_eq_mul]; rfl
  -- 2. Deduce g(K, ∇_K L₀)(x) = 0, and by [L₀, K] = 0 + torsion-freeness, ∇_{L₀} K = ∇_K L₀
  have hK_geod_pt : covDerivVec4 g K K x = 0 := hK_geod x hxH
  rw [hmet_compat hxU K K L₀ hKd hL₀d, hK_geod_pt] at hK_dir0
  have hzero_left : bilinForm4 (g x) 0 (L₀ x) = 0 := by unfold bilinForm4; simp
  rw [hzero_left, zero_add] at hK_dir0
  have hTd : ∀ μ, DifferentiableAt ℝ (fun z => T z μ) x :=
    fun μ => ((hTc μ).contDiffAt (hOpenU.mem_nhds hxU)).differentiableAt (by simp)
  have hZd : ∀ μ, DifferentiableAt ℝ (fun z => Z z μ) x :=
    fun μ => ((hZc μ).contDiffAt (hOpenU.mem_nhds hxU)).differentiableAt (by simp)
  have hcov_comm : covDerivVec4 g L₀ K x = covDerivVec4 g K L₀ x := by
    have hbrT := hL₀_T x hxU
    have hbrZ := hL₀_Z x hxU
    have hGsym : ∀ σ μ ν : Fin 4, christoffel4 g x σ μ ν = christoffel4 g x σ ν μ :=
      fun σ μ ν => christoffel4_symm hOpenU hSymm hxU σ μ ν
    have hpK : ∀ α σ : Fin 4, pderiv4 α (fun z => K z σ) x =
        pderiv4 α (fun z => T z σ) x - Ω_rot * pderiv4 α (fun z => Z z σ) x := by
      intro α σ
      have hfn : (fun z => K z σ) = fun z => T z σ - Ω_rot * Z z σ := by
        ext z; simp [K, collarHorizonGen4]
      rw [hfn, pderiv4_sub (hTd σ) ((differentiableAt_const Ω_rot).fun_mul (hZd σ)) α,
          pderiv4_const_mul Ω_rot (hZd σ) α]
    ext σ
    have hbT : (lieBracket4 L₀ T x) σ = 0 := by rw [hbrT]; rfl
    have hbZ : (lieBracket4 L₀ Z x) σ = 0 := by rw [hbrZ]; rfl
    unfold lieBracket4 at hbT hbZ
    unfold covDerivVec4 covDerivAlongVec4
    simp only [WithLp.equiv_symm_apply] at hbT hbZ ⊢
    simp_rw [hpK]
    have hKpt : ∀ μ : Fin 4, K x μ = T x μ - Ω_rot * Z x μ := fun _ => rfl
    simp_rw [hKpt]
    simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
    have hcs : (∑ μ : Fin 4, ∑ ν : Fin 4,
          L₀ x μ * (christoffel4 g x σ μ ν * (T x ν - Ω_rot * Z x ν))) =
        ∑ μ : Fin 4, ∑ ν : Fin 4,
          (T x μ - Ω_rot * Z x μ) * (christoffel4 g x σ μ ν * L₀ x ν) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun μ _ => by
        rw [hGsym σ μ ν]; ring
    rw [hcs]
    simp only [Fin.sum_univ_four] at hbT hbZ ⊢
    linear_combination hbT - Ω_rot * hbZ
  -- 3. Differentiate F_KK(r, q) at r = 0 along d/dr Ψ₀ r q = Γ₀ • L₀(x)
  have hL₀_F : ∑ α : Fin 4, L₀ x α * pderiv4 α (fun z => quadForm4 (g z) (K z)) x = 0 := by
    change ∑ α : Fin 4, L₀ x α * pderiv4 α (fun z => bilinForm4 (g z) (K z) (K z)) x = 0
    rw [hmet_compat hxU L₀ K K hKd hKd, hcov_comm,
        bilinForm4_symm (hSymm x hxU) (covDerivVec4 g K L₀ x) (K x), hK_dir0, add_zero]
  have hdF_r : HasDerivAt (fun r => F_KK (r, q))
      (fderiv ℝ F_KK (0, q) (1, 0)) 0 := by
    have hd : DifferentiableAt ℝ F_KK (0, q) :=
      (hF_sm.contDiffAt (hOpenS.mem_nhds ⟨h0_ioo, hq⟩)).differentiableAt (by simp)
    have hγ : HasDerivAt (fun r : ℝ => (r, q)) (1, 0) 0 :=
      hasDerivAt_geom_pair (hasDerivAt_id 0) (hasDerivAt_const 0 q)
    exact hd.hasFDerivAt.comp_hasDerivAt 0 hγ
  have hKK_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => quadForm4 (g z) (K z)) U := by
    have hfn : (fun z => quadForm4 (g z) (K z)) = fun z =>
        ∑ μ : Fin 4, ∑ ν : Fin 4, g z μ ν * K z μ * K z ν := rfl
    rw [hfn]
    exact ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
      ((hg_sm μ ν).mul (hKc μ)).mul (hKc ν)
  have hdF_0 : HasDerivAt (fun r => F_KK (r, q)) 0 0 := by
    have hd : DifferentiableAt ℝ (fun z => quadForm4 (g z) (K z)) (Ψ₀ 0 q) :=
      (hKK_sm.contDiffAt (hOpenU.mem_nhds hxU)).differentiableAt (by simp)
    have hc := hd.hasFDerivAt.comp_hasDerivAt 0 (hΨ₀_deriv 0 h0_ioo q hq)
    have hval : fderiv ℝ (fun z => quadForm4 (g z) (K z)) x (Γ_DL x • L₀ x) = 0 := by
      rw [map_smul, smul_eq_mul]
      have hlin : fderiv ℝ (fun z => quadForm4 (g z) (K z)) x (L₀ x) =
          ∑ α : Fin 4, L₀ x α * pderiv4 α (fun z => quadForm4 (g z) (K z)) x := by
        conv_lhs => rw [vec4_eq_sum_basis (L₀ x)]
        rw [map_sum]; refine Finset.sum_congr rfl fun α _ => by rw [map_smul, smul_eq_mul]; rfl
      rw [hlin, hL₀_F, mul_zero]
    change HasDerivAt (fun r => quadForm4 (g (Ψ₀ r q)) (K (Ψ₀ r q)))
      (fderiv ℝ (fun z => quadForm4 (g z) (K z)) x (Γ_DL x • L₀ x)) 0 at hc
    rwa [hval] at hc
  exact hdF_r.unique hdF_0



lemma boostScaleMat4_det_eq_one {r : ℝ} (hr : r ≠ 0) {q : Vec3} (hq : q ∈ unitSphere2) :
    (boostScaleMat4 r q).det = 1 := by
  have hq_sum : (q 0) ^ 2 + (q 1) ^ 2 + (q 2) ^ 2 = 1 := unitSphere2_sq_sum hq
  let S := boostScaleMat4 r q
  change S.det = 1
  have h30 : S 3 0 = 0 := by simp [S, boostScaleMat4]
  have h31 : S 3 1 = 0 := by simp [S, boostScaleMat4]
  have h32 : S 3 2 = 0 := by simp [S, boostScaleMat4]
  have h33 : S 3 3 = r⁻¹ := by simp [S, boostScaleMat4]
  have hsa3 : ∀ i : Fin 3, Fin.succAbove (3 : Fin 4) i = Fin.castSucc i := by
    intro i; fin_cases i <;> rfl
  rw [Matrix.det_succ_row S 3, Fin.sum_univ_four, h30, h31, h32, h33]
  simp only [mul_zero, zero_mul, zero_add, Matrix.det_fin_three, Matrix.submatrix_apply, hsa3,
    Fin.isValue]
  have hpow1 : (-1 : ℝ) ^ (((3 : Fin 4) : ℕ) + ((3 : Fin 4) : ℕ)) = 1 := by norm_num
  rw [hpow1, one_mul]
  change r⁻¹ *
      (S 0 0 * S 1 1 * S 2 2 - S 0 0 * S 1 2 * S 2 1 -
       S 0 1 * S 1 0 * S 2 2 + S 0 1 * S 1 2 * S 2 0 +
       S 0 2 * S 1 0 * S 2 1 - S 0 2 * S 1 1 * S 2 0) = 1
  dsimp only [S, boostScaleMat4]
  rw [hq_sum, div_one]
  simp only [Fin.isValue, Fin.reduceEq, and_self, and_false, ne_eq, not_false_eq_true,
    ↓reduceIte, padVec3_4_zero, padVec3_4_one, padVec3_4_two]
  field_simp [hr]
  linear_combination (r - 1) * hq_sum

/-- Polynomial rescaled boost matrix `r • boostScaleMat4 r q` (on `unitSphere2`), smooth across `r = 0`. -/
def scaledBoostMat4 (r : ℝ) (q : Vec3) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun a b =>
    if a = 3 ∧ b = 3 then 1
    else (if a ≠ 3 ∧ a = b then r else 0) + r * (r - 1) * padVec3_4 q a * padVec3_4 q b

lemma boostScaleMat4_eq_inv_mul_scaledBoostMat4 {r : ℝ} (hr : r ≠ 0) {q : Vec3}
    (hq : q ∈ unitSphere2) (a b : Fin 4) :
    boostScaleMat4 r q a b = r⁻¹ * scaledBoostMat4 r q a b := by
  have hq_sum : (q 0) ^ 2 + (q 1) ^ 2 + (q 2) ^ 2 = 1 := unitSphere2_sq_sum hq
  dsimp only [boostScaleMat4, scaledBoostMat4]
  rw [hq_sum, div_one]
  fin_cases a <;> fin_cases b <;>
    simp [padVec3_4_zero, padVec3_4_one, padVec3_4_two, padVec3_4_three] <;>
    field_simp [hr]

lemma boostFrameMat4_eq_inv_mul_reg_mul_scaled {T Z L₀ : VecField4} {Ω_rot : ℝ}
    {Ψ₀ : ℝ → Vec3 → Vec4} {r : ℝ} (hr : r ≠ 0) {q : Vec3} (hq : q ∈ unitSphere2) :
    boostFrameMat4 T Z L₀ Ω_rot Ψ₀ r q =
      r⁻¹ • (collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ r q * scaledBoostMat4 r q) := by
  ext μ b
  unfold boostFrameMat4
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [boostScaleMat4_eq_inv_mul_scaledBoostMat4 hr hq c b]
  ring

/-- Canonical `2π`-periodic representative `ψ mod 2π ∈ [0, 2π]`. -/
def angleModTwoPi (ψ : ℝ) : ℝ :=
  Int.fract (ψ / (2 * Real.pi)) * (2 * Real.pi)

lemma angleModTwoPi_mem_Icc (ψ : ℝ) : angleModTwoPi ψ ∈ Icc (0 : ℝ) (2 * Real.pi) := by
  unfold angleModTwoPi
  refine ⟨mul_nonneg (Int.fract_nonneg _) Real.two_pi_pos.le, ?_⟩
  simpa [one_mul] using mul_le_mul_of_nonneg_right (Int.fract_lt_one _).le Real.two_pi_pos.le

lemma cos_sin_angleModTwoPi (ψ : ℝ) :
    Real.cos (angleModTwoPi ψ) = Real.cos ψ ∧ Real.sin (angleModTwoPi ψ) = Real.sin ψ := by
  have heq : angleModTwoPi ψ = ψ - (Int.floor (ψ / (2 * Real.pi)) : ℝ) * (2 * Real.pi) := by
    unfold angleModTwoPi Int.fract
    rw [sub_mul, div_mul_cancel₀ ψ Real.two_pi_pos.ne']
  rw [heq]
  exact ⟨Real.cos_sub_int_mul_two_pi ψ _, Real.sin_sub_int_mul_two_pi ψ _⟩

lemma rotZ3_angleModTwoPi (ψ : ℝ) (q : Vec3) : rotZ3 (angleModTwoPi ψ) q = rotZ3 ψ q := by
  rcases cos_sin_angleModTwoPi ψ with ⟨hc, hs⟩
  ext i; fin_cases i <;> simp [rotZ3, mkVec3, hc, hs]

lemma rotZMat4_angleModTwoPi (ψ : ℝ) : rotZMat4 (angleModTwoPi ψ) = rotZMat4 ψ := by
  rcases cos_sin_angleModTwoPi ψ with ⟨hc, hs⟩
  ext a b; fin_cases a <;> fin_cases b <;> simp [rotZMat4, hc, hs]

lemma pderiv4_eq_of_hasDerivAt_line {f : Vec4 → ℝ} {z : Vec4} (b : Fin 4) {d : ℝ}
    (hf : DifferentiableAt ℝ f z)
    (hd : HasDerivAt (fun t : ℝ => f (z + t • basisVec4 b)) d 0) :
    pderiv4 b f z = d := by
  have hγ : HasDerivAt (fun t : ℝ => z + t • basisVec4 b) (basisVec4 b) 0 := by
    have h0 := ((hasDerivAt_id (0 : ℝ)).smul_const (basisVec4 b)).const_add z
    rwa [one_smul] at h0
  have hf' : HasFDerivAt f (fderiv ℝ f z) (z + (0 : ℝ) • basisVec4 b) := by
    simpa using hf.hasFDerivAt
  exact (hf'.comp_hasDerivAt 0 hγ).unique hd

private lemma fderiv_apply_eq_jacobianMat4_mulVec {F : Vec4 → Vec4} {x : Vec4}
    (hFd : DifferentiableAt ℝ F x) (v : Vec4) (σ : Fin 4) :
    (fderiv ℝ F x v) σ = ∑ μ : Fin 4, jacobianMat4 F x σ μ * v μ := by
  let proj : Vec4 →L[ℝ] ℝ := innerSL ℝ (basisVec4 σ)
  have hproj : ∀ u : Vec4, proj u = u σ := fun u => by
    change @inner ℝ Vec4 _ (basisVec4 σ) u = u σ
    fin_cases σ <;> simp [basisVec4, PiLp.inner_apply, EuclideanSpace.single]
  have hfn : (fun z : Vec4 => F z σ) = proj ∘ F := by ext z; exact (hproj (F z)).symm
  rw [← hproj (fderiv ℝ F x v)]
  conv_lhs => rw [vec4_eq_sum_basis v]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [map_smul, map_smul, smul_eq_mul]
  unfold jacobianMat4 pderiv4
  rw [hfn, fderiv_comp x proj.differentiableAt hFd, proj.fderiv, ContinuousLinearMap.comp_apply,
      mul_comm]

/-- **6-Hemisphere Boosted Collar Dilation Map `Ξ_{k, σ_s, ψ, r_*}` (`0 sorry`)**:
Maps `z ∈ dilationBox4` to `ΦT (r_*⁻¹ z₀) (ΦZ (ψ - Ω_rot r_*⁻¹ z₀) (Ψ₀ (r_* z₁) (κ_{k, σ_s}(z₂, z₃))))`. -/
def collarBoostDilation4 (ΦT ΦZ : ℝ → Vec4 → Vec4) (Ψ₀ : ℝ → Vec3 → Vec4)
    (Ω_rot : ℝ) (k : Fin 3) (σ_s : Bool) (ψ r_star : ℝ) (z : Vec4) : Vec4 :=
  ΦT (r_star⁻¹ * z 0)
    (ΦZ (ψ - Ω_rot * r_star⁻¹ * z 0)
      (Ψ₀ (r_star * z 1) (sphereGraphChart k σ_s (z 2) (z 3))))

lemma collarBoostDilation4_rad_mem {r₀ r_star : ℝ} (hr₀ : 0 < r₀) (hr_le : |r_star| ≤ r₀ / 2)
    {z : Vec4} (hz : z ∈ dilationBox4) :
    r_star * z 1 ∈ Ioo (-r₀) r₀ := by
  have hz1 := hz.2.1
  have hz1_abs : |z 1| < 3 / 2 := abs_lt.mpr ⟨by linarith [hz1.1], hz1.2⟩
  have hprod : |r_star * z 1| < r₀ := by
    rw [abs_mul]
    calc |r_star| * |z 1| ≤ (r₀ / 2) * (3 / 2) :=
          mul_le_mul hr_le hz1_abs.le (abs_nonneg _) (by linarith)
      _ < r₀ := by linarith
  exact abs_lt.mp hprod

lemma mapsTo_collarBoostDilation4
    {U : Set Vec4} {ΦT ΦZ : ℝ → Vec4 → Vec4} {Ψ₀ : ℝ → Vec3 → Vec4}
    {O_S2 : Set Vec3} (hS2_O : unitSphere2 ⊆ O_S2)
    {Ω_rot r₀ : ℝ} (hr₀ : 0 < r₀)
    (hΦT_U : ∀ s : ℝ, MapsTo (ΦT s) U U)
    (hΦZ_U : ∀ θ : ℝ, MapsTo (ΦZ θ) U U)
    (hΨ₀_U : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, Ψ₀ r q ∈ U)
    (k : Fin 3) (σ_s : Bool) (ψ : ℝ) {r_star : ℝ} (hr_le : |r_star| ≤ r₀ / 2) :
    MapsTo (collarBoostDilation4 ΦT ΦZ Ψ₀ Ω_rot k σ_s ψ r_star) dilationBox4 U := by
  intro z hz
  unfold collarBoostDilation4
  have hr := collarBoostDilation4_rad_mem hr₀ hr_le hz
  have hq : sphereGraphChart k σ_s (z 2) (z 3) ∈ unitSphere2 :=
    sphereGraphChart_mem_unitSphere2 k σ_s (by linarith [hz.2.2])
  exact hΦT_U _ (hΦZ_U _ (hΨ₀_U _ hr _ (hS2_O hq)))

lemma contDiffOn_collarBoostDilation4
    {U : Set Vec4} {ΦT ΦZ : ℝ → Vec4 → Vec4} {Ψ₀ : ℝ → Vec3 → Vec4}
    {O_S2 : Set Vec3} (hS2_O : unitSphere2 ⊆ O_S2)
    {Ω_rot r₀ : ℝ} (hr₀ : 0 < r₀)
    (hΦT_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry ΦT) ((Set.univ : Set ℝ) ×ˢ U))
    (hΦZ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry ΦZ) ((Set.univ : Set ℝ) ×ˢ U))
    (hΦZ_U : ∀ θ : ℝ, MapsTo (ΦZ θ) U U)
    (hΨ₀_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Ψ₀) (Ioo (-r₀) r₀ ×ˢ O_S2))
    (hΨ₀_U : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, Ψ₀ r q ∈ U)
    (k : Fin 3) (σ_s : Bool) (ψ : ℝ) {r_star : ℝ} (hr_le : |r_star| ≤ r₀ / 2) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (collarBoostDilation4 ΦT ΦZ Ψ₀ Ω_rot k σ_s ψ r_star) dilationBox4 := by
  have hz0 : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec4 => z 0) dilationBox4 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.contDiffOn
  have hz1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec4 => z 1) dilationBox4 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff.contDiffOn
  have hq_sm := (contDiffOn_sphereGraph_on_box k σ_s).1
  have hrad_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec4 => r_star * z 1) dilationBox4 :=
    contDiffOn_const.mul hz1
  have hΨ_arg : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : Vec4 => (r_star * z 1, sphereGraphChart k σ_s (z 2) (z 3))) dilationBox4 :=
    hrad_sm.prodMk hq_sm
  have hΨ_maps : MapsTo (fun z : Vec4 => (r_star * z 1, sphereGraphChart k σ_s (z 2) (z 3)))
      dilationBox4 (Ioo (-r₀) r₀ ×ˢ O_S2) := fun z hz =>
    ⟨collarBoostDilation4_rad_mem hr₀ hr_le hz,
     hS2_O (sphereGraphChart_mem_unitSphere2 k σ_s (by linarith [hz.2.2]))⟩
  have hp0_sm : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : Vec4 => Ψ₀ (r_star * z 1) (sphereGraphChart k σ_s (z 2) (z 3))) dilationBox4 :=
    hΨ₀_sm.comp hΨ_arg hΨ_maps
  have hθ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec4 => ψ - Ω_rot * r_star⁻¹ * z 0) dilationBox4 :=
    contDiffOn_const.sub (contDiffOn_const.mul hz0)
  have hp1_sm : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : Vec4 => ΦZ (ψ - Ω_rot * r_star⁻¹ * z 0)
        (Ψ₀ (r_star * z 1) (sphereGraphChart k σ_s (z 2) (z 3)))) dilationBox4 :=
    hΦZ_sm.comp (hθ_sm.prodMk hp0_sm) fun z hz =>
      ⟨trivial, hΨ₀_U _ (hΨ_maps hz).1 _ (hΨ_maps hz).2⟩
  have hs_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec4 => r_star⁻¹ * z 0) dilationBox4 :=
    contDiffOn_const.mul hz0
  exact hΦT_sm.comp (hs_sm.prodMk hp1_sm) fun z hz =>
    ⟨trivial, hΦZ_U _ (hΨ₀_U _ (hΨ_maps hz).1 _ (hΨ_maps hz).2)⟩

/-- **Exact Boosted-Dilation Jacobian Factorization & Basepoint Frame Identity (`0 sorry`)**:
On `dilationBox4`, `jacobianMat4 Ξ z = J(ΦT s) p₁ * J(ΦZ θ) p₀ * boostFrameMat4 r q * D_chart z`,
at any `z_base ∈ dilationBaseSlice4` (`z₀ = 0, z₁ = 1`) `jacobianMat4 Ξ z_base = collarPhaseFrameMat4 r_* q ψ * D_chart z_base`,
and `pullbackVec4 Ξ (r_* • L₀) z = mkVec4 0 (a₀²(1 + q₂²))⁻¹ 0 0` globally on `dilationBox4`. -/
theorem jacobianMat4_and_pullbackVec4_collarBoostDilation4_eq
    {U : Set Vec4} (hOpenU : IsOpen U)
    {T Z L₀ : VecField4} {ΦT ΦZ : ℝ → Vec4 → Vec4} {Γ_DL : Vec4 → ℝ}
    {Ψ₀ : ℝ → Vec3 → Vec4} {O_S2 : Set Vec3} (hOpen_O : IsOpen O_S2) (hS2_O : unitSphere2 ⊆ O_S2)
    {Ω_rot a₀ r₀ : ℝ} (ha₀ : 0 < a₀) (hr₀ : 0 < r₀)
    (hL₀_sm : ContDiffOn ℝ (⊤ : ℕ∞) L₀ U)
    (hL₀_T : ∀ x ∈ U, lieBracket4 L₀ T x = 0)
    (hΦT_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry ΦT) ((Set.univ : Set ℝ) ×ˢ U))
    (hΦT_U : ∀ s : ℝ, MapsTo (ΦT s) U U)
    (hΦT_zero : ∀ x ∈ U, ΦT 0 x = x)
    (hΦT_add : ∀ s₁ s₂ : ℝ, ∀ x ∈ U, ΦT (s₁ + s₂) x = ΦT s₁ (ΦT s₂ x))
    (hΦT_gen : ∀ x ∈ U, ∀ σ : Fin 4, HasDerivAt (fun s => ΦT s x σ) (T x σ) 0)
    (hΦZ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry ΦZ) ((Set.univ : Set ℝ) ×ˢ U))
    (hΦZ_U : ∀ θ : ℝ, MapsTo (ΦZ θ) U U)
    (hΦZ_zero : ∀ x ∈ U, ΦZ 0 x = x)
    (hΦZ_add : ∀ θ₁ θ₂ : ℝ, ∀ x ∈ U, ΦZ (θ₁ + θ₂) x = ΦZ θ₁ (ΦZ θ₂ x))
    (hΦZ_gen : ∀ x ∈ U, ∀ σ : Fin 4, HasDerivAt (fun θ => ΦZ θ x σ) (Z x σ) 0)
    (hFlows : ∀ s θ : ℝ, ∀ x ∈ U, ΦT s (ΦZ θ x) = ΦZ θ (ΦT s x))
    (hΓ_bds : ∀ x ∈ U, a₀ ^ 2 ≤ Γ_DL x ∧ Γ_DL x ≤ 2 * a₀ ^ 2)
    (hΓ_ΦZ : ∀ θ : ℝ, ∀ x ∈ U, Γ_DL (ΦZ θ x) = Γ_DL x)
    (hΓ_nhek : ∀ q ∈ unitSphere2, Γ_DL (Ψ₀ 0 q) = a₀ ^ 2 * (1 + (q 2) ^ 2))
    (hΨ₀_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Ψ₀) (Ioo (-r₀) r₀ ×ˢ O_S2))
    (hΨ₀_U : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, Ψ₀ r q ∈ U)
    (hΨ₀_deriv : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2,
      HasDerivAt (fun s => Ψ₀ s q) (Γ_DL (Ψ₀ 0 q) • L₀ (Ψ₀ r q)) r)
    (hΨ₀_eq : ∀ θ : ℝ, ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, ΦZ θ (Ψ₀ r q) = Ψ₀ r (rotZ3 θ q))
    (hrot_O : ∀ θ : ℝ, MapsTo (rotZ3 θ) O_S2 O_S2)
    (k : Fin 3) (σ_s : Bool) (ψ : ℝ) {r_star : ℝ} (hr_ne : r_star ≠ 0) (hr_le : |r_star| ≤ r₀ / 2) :
    let Ξ := collarBoostDilation4 ΦT ΦZ Ψ₀ Ω_rot k σ_s ψ r_star
    (∀ z ∈ dilationBox4,
      let q := sphereGraphChart k σ_s (z 2) (z 3)
      let r := r_star * z 1
      let s := r_star⁻¹ * z 0
      let θ := ψ - Ω_rot * r_star⁻¹ * z 0
      jacobianMat4 Ξ z =
        jacobianMat4 (ΦT s) (ΦZ θ (Ψ₀ r q)) *
          jacobianMat4 (ΦZ θ) (Ψ₀ r q) *
          boostFrameMat4 T Z L₀ Ω_rot Ψ₀ r q *
          sphereGraphAdapterMat4 a₀ k σ_s z) ∧
    (∀ z_base ∈ dilationBaseSlice4,
      let q := sphereGraphChart k σ_s (z_base 2) (z_base 3)
      Ξ z_base = ΦZ ψ (Ψ₀ r_star q) ∧
      jacobianMat4 Ξ z_base =
        collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r_star q ψ *
          sphereGraphAdapterMat4 a₀ k σ_s z_base) ∧
    (∀ z ∈ dilationBox4,
      (collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ (r_star * z 1)
        (sphereGraphChart k σ_s (z 2) (z 3))).det ≠ 0 →
      pullbackVec4 Ξ (fun x => r_star • L₀ x) z =
        mkVec4 0 ((a₀ ^ 2 * (1 + (sphereGraphChart k σ_s (z 2) (z 3) 2) ^ 2))⁻¹) 0 0) := by
  intro Ξ
  have hOpenP : IsOpen ((Set.univ : Set ℝ) ×ˢ U) := isOpen_univ.prod hOpenU
  have hOpenS : IsOpen (Ioo (-r₀) r₀ ×ˢ O_S2) := isOpen_Ioo.prod hOpen_O
  have hΞ_sm := contDiffOn_collarBoostDilation4 (Ω_rot := Ω_rot) hS2_O hr₀
    hΦT_sm hΦZ_sm hΦZ_U hΨ₀_sm hΨ₀_U k σ_s ψ hr_le
  have hΦT_diff : ∀ (t : ℝ) {x : Vec4}, x ∈ U → DifferentiableAt ℝ (ΦT t) x := fun t {x} hx =>
    ((hΦT_sm.contDiffAt (hOpenP.mem_nhds ⟨trivial, hx⟩)).differentiableAt (by simp)).comp x
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x).differentiableAt
  have hΦZ_diff : ∀ (t : ℝ) {x : Vec4}, x ∈ U → DifferentiableAt ℝ (ΦZ t) x := fun t {x} hx =>
    ((hΦZ_sm.contDiffAt (hOpenP.mem_nhds ⟨trivial, hx⟩)).differentiableAt (by simp)).comp x
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x).differentiableAt
  have hpres := fderiv_flow_preserves_T_Z_L0 hOpenU ha₀ hr₀
    hΦT_zero hΦT_gen hΦZ_sm hΦZ_U hΦZ_zero hΦZ_add hΦZ_gen hFlows hΓ_bds hΓ_ΦZ
    hΨ₀_U hΨ₀_deriv hΨ₀_eq hrot_O
  -- Part 1: Jacobian factorization on dilationBox4
  have hJac : ∀ z ∈ dilationBox4,
      let q := sphereGraphChart k σ_s (z 2) (z 3)
      let r := r_star * z 1
      let s := r_star⁻¹ * z 0
      let θ := ψ - Ω_rot * r_star⁻¹ * z 0
      jacobianMat4 Ξ z =
        jacobianMat4 (ΦT s) (ΦZ θ (Ψ₀ r q)) *
          jacobianMat4 (ΦZ θ) (Ψ₀ r q) *
          boostFrameMat4 T Z L₀ Ω_rot Ψ₀ r q *
          sphereGraphAdapterMat4 a₀ k σ_s z := by
    intro z hz
    dsimp only
    set q := sphereGraphChart k σ_s (z 2) (z 3)
    set r := r_star * z 1
    set s := r_star⁻¹ * z 0
    set θ := ψ - Ω_rot * r_star⁻¹ * z 0
    set p₀ := Ψ₀ r q
    set p₁ := ΦZ θ p₀
    have hq_S2 : q ∈ unitSphere2 :=
      sphereGraphChart_mem_unitSphere2 k σ_s (by linarith [hz.2.2])
    have hq_O : q ∈ O_S2 := hS2_O hq_S2
    have hq_sum : (q 0) ^ 2 + (q 1) ^ 2 + (q 2) ^ 2 = 1 := unitSphere2_sq_sum hq_S2
    have hr_ioo : r ∈ Ioo (-r₀) r₀ := collarBoostDilation4_rad_mem hr₀ hr_le hz
    have hz1_ne : z 1 ≠ 0 := by linarith [hz.2.1.1]
    have hr_ne0 : r ≠ 0 := mul_ne_zero hr_ne hz1_ne
    have hp₀_U : p₀ ∈ U := hΨ₀_U r hr_ioo q hq_O
    have hp₁_U : p₁ ∈ U := hΦZ_U θ hp₀_U
    have hΞ_d : ∀ μ : Fin 4, DifferentiableAt ℝ (fun w => Ξ w μ) z := fun μ =>
      (((contDiffOn_const (c := EuclideanSpace.proj (𝕜 := ℝ) μ)).clm_apply hΞ_sm).contDiffAt
        (isOpen_dilationBox4.mem_nhds hz)).differentiableAt (by simp)
    let J_T := jacobianMat4 (ΦT s) p₁
    let J_Z := jacobianMat4 (ΦZ θ) p₀
    let M_F := boostFrameMat4 T Z L₀ Ω_rot Ψ₀ r q
    let D := sphereGraphAdapterMat4 a₀ k σ_s z
    let Γ₀ := a₀ ^ 2 * (1 + (q 2) ^ 2)
    have hΓ0_eq : Γ_DL (Ψ₀ 0 q) = Γ₀ := hΓ_nhek q hq_S2
    -- Matrix-vector products of M_F * D on columns 0, 1, 2, 3
    have hMD_col0 : ∀ ν : Fin 4, (M_F * D) ν 0 = r_star⁻¹ * collarHorizonGen4 T Z Ω_rot p₀ ν := by
      intro ν
      have hD0 : ∀ c : Fin 4, D c 0 = if c = 3 then z 1 else 0 := fun c => by
        fin_cases c <;> simp [D, sphereGraphAdapterMat4]
      rw [Matrix.mul_apply, Fin.sum_univ_four]
      simp only [hD0, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, zero_add]
      unfold M_F boostFrameMat4
      rw [Matrix.mul_apply, Fin.sum_univ_four]
      have hS3 : ∀ c : Fin 4, boostScaleMat4 r q c 3 = if c = 3 then r⁻¹ else 0 := fun c => by
        fin_cases c <;> simp [boostScaleMat4]
      simp only [hS3, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, zero_add,
        collarRegFrameMat4, collarRegVec4]
      dsimp only [r, p₀]
      field_simp [hr_ne, hz1_ne]
    have hMD_col1 : ∀ ν : Fin 4, (M_F * D) ν 1 = r_star * Γ₀ * L₀ p₀ ν := by
      intro ν
      have hD1 : ∀ c : Fin 4, D c 1 = (z 1)⁻¹ * Γ₀ * padVec3_4 q c := fun c => by
        fin_cases c <;> simp [D, sphereGraphAdapterMat4, Γ₀, q]
      have hSB_q : ∀ a : Fin 4, (boostScaleMat4 r q *ᵥ padVec3_4 q) a = r * padVec3_4 q a := by
        intro a
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, boostScaleMat4, hq_sum, div_one,
          Fin.isValue, padVec3_4_zero, padVec3_4_one, padVec3_4_two, padVec3_4_three]
        fin_cases a <;> simp <;> linear_combination (r - 1) * (q _) * hq_sum
      have hSB_q' : ∀ a : Fin 4,
          ∑ c : Fin 4, boostScaleMat4 r q a c * padVec3_4 q c = r * padVec3_4 q a := hSB_q
      calc (M_F * D) ν 1
          = (z 1)⁻¹ * Γ₀ * ∑ a : Fin 4, collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ r q ν a *
              (∑ c : Fin 4, boostScaleMat4 r q a c * padVec3_4 q c) := by
              simp only [M_F, boostFrameMat4, Matrix.mul_apply, hD1, Fin.sum_univ_four]
              ring
        _ = (z 1)⁻¹ * Γ₀ * r * (collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ r q *ᵥ padVec3_4 q) ν := by
              simp_rw [hSB_q']
              simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
        _ = r_star * Γ₀ * L₀ p₀ ν := by
              rw [collarRegFrameMat4_mulVec_rad hq_S2 ν]
              dsimp only [r, p₀]; field_simp [hz1_ne]
    have hMD_tan : ∀ (u : Vec3) (b : Fin 4),
        (∀ c : Fin 4, D c b = padVec3_4 u c) →
        @inner ℝ Vec3 _ q u = 0 →
        ∀ ν : Fin 4, (M_F * D) ν b = (fderiv ℝ (Ψ₀ r) q u) ν := by
      intro u b hDb hqu ν
      have hqu_dot : q 0 * u 0 + q 1 * u 1 + q 2 * u 2 = 0 := by
        rwa [vec3_inner_eq_sum, Fin.sum_univ_three] at hqu
      have hSB_u : ∀ a : Fin 4, (boostScaleMat4 r q *ᵥ padVec3_4 u) a = padVec3_4 u a := by
        intro a
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, boostScaleMat4, hq_sum, div_one,
          Fin.isValue, padVec3_4_zero, padVec3_4_one, padVec3_4_two, padVec3_4_three]
        fin_cases a <;> simp <;> linear_combination (r - 1) * (q _) * hqu_dot
      have hSB_u' : ∀ a : Fin 4,
          ∑ c : Fin 4, boostScaleMat4 r q a c * padVec3_4 u c = padVec3_4 u a := hSB_u
      calc (M_F * D) ν b
          = ∑ a : Fin 4, collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ r q ν a *
              (∑ c : Fin 4, boostScaleMat4 r q a c * padVec3_4 u c) := by
              simp only [M_F, boostFrameMat4, Matrix.mul_apply, hDb, Fin.sum_univ_four]
              ring
        _ = (collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ r q *ᵥ padVec3_4 u) ν := by
              simp_rw [hSB_u']
              rfl
        _ = (fderiv ℝ (Ψ₀ r) q u) ν := collarRegFrameMat4_mulVec_tan hqu ν
    -- Compare column by column (b = 0, 1, 2, 3)
    ext μ b
    have hrhs_expand : (J_T * J_Z * M_F * D) μ b =
        ∑ α : Fin 4, J_T μ α * (∑ ν : Fin 4, J_Z α ν * (M_F * D) ν b) := by
      simp only [Matrix.mul_apply, Fin.sum_univ_four]; ring
    rw [hrhs_expand]
    change pderiv4 b (fun w => Ξ w μ) z = _
    fin_cases b
    · -- Column b = 0
      simp only [Fin.zero_eta, Fin.isValue, hMD_col0]
      -- Push K p₀ through J_Z to get K p₁
      have hJZ_K : ∀ α : Fin 4,
          ∑ ν : Fin 4, J_Z α ν * (r_star⁻¹ * collarHorizonGen4 T Z Ω_rot p₀ ν) =
            r_star⁻¹ * collarHorizonGen4 T Z Ω_rot p₁ α := by
        intro α
        have hlin : (fderiv ℝ (ΦZ θ) p₀ (collarHorizonGen4 T Z Ω_rot p₀)) α =
            ∑ ν : Fin 4, J_Z α ν * collarHorizonGen4 T Z Ω_rot p₀ ν :=
          fderiv_apply_eq_jacobianMat4_mulVec (hΦZ_diff θ hp₀_U) _ α
        have hK_push : fderiv ℝ (ΦZ θ) p₀ (collarHorizonGen4 T Z Ω_rot p₀) =
            collarHorizonGen4 T Z Ω_rot p₁ := by
          unfold collarHorizonGen4
          rw [map_sub, map_smul, hpres.1 θ p₀ hp₀_U, hpres.2.1 θ p₀ hp₀_U]
        rw [hK_push] at hlin
        calc ∑ ν : Fin 4, J_Z α ν * (r_star⁻¹ * collarHorizonGen4 T Z Ω_rot p₀ ν)
            = r_star⁻¹ * ∑ ν : Fin 4, J_Z α ν * collarHorizonGen4 T Z Ω_rot p₀ ν := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ν _ => by ring
          _ = r_star⁻¹ * collarHorizonGen4 T Z Ω_rot p₁ α := by rw [← hlin]
      simp_rw [hJZ_K]
      -- Differentiate t ↦ Ξ(z + t • basisVec4 0) μ at t = 0
      refine pderiv4_eq_of_hasDerivAt_line 0 (hΞ_d μ) ?_
      have hline_eq : (fun t : ℝ => Ξ (z + t • basisVec4 0)) =
          fun t : ℝ => ΦT s (ΦT (r_star⁻¹ * t) (ΦZ (-Ω_rot * (r_star⁻¹ * t)) p₁)) := by
        ext t σ
        have hc0 : (z + t • basisVec4 0) 0 = z 0 + t := by simp [basisVec4, EuclideanSpace.single]
        have hc1 : (z + t • basisVec4 0) 1 = z 1 := by simp [basisVec4, EuclideanSpace.single]
        have hc2 : (z + t • basisVec4 0) 2 = z 2 := by simp [basisVec4, EuclideanSpace.single]
        have hc3 : (z + t • basisVec4 0) 3 = z 3 := by simp [basisVec4, EuclideanSpace.single]
        dsimp only [Ξ, collarBoostDilation4]
        rw [hc0, hc1, hc2, hc3]
        have hs_add : r_star⁻¹ * (z 0 + t) = s + r_star⁻¹ * t := by dsimp [s]; ring
        have hθ_add : ψ - Ω_rot * r_star⁻¹ * (z 0 + t) = (-Ω_rot * (r_star⁻¹ * t)) + θ := by
          dsimp [θ]; ring
        have hp_in : ΦZ (-Ω_rot * (r_star⁻¹ * t)) p₁ ∈ U := hΦZ_U _ hp₁_U
        rw [hs_add, hθ_add, hΦZ_add (-Ω_rot * (r_star⁻¹ * t)) θ p₀ hp₀_U,
            hΦT_add s (r_star⁻¹ * t) _ hp_in]
      -- Inner curve u ↦ ΦT u (ΦZ (-Ω_rot * u) p₁) has derivative K p₁ at u = 0
      have hcorot_d : HasDerivAt (fun u : ℝ => ΦT u (ΦZ (-Ω_rot * u) p₁))
          (collarHorizonGen4 T Z Ω_rot p₁) 0 := by
        have hm : HasDerivAt (fun u : ℝ => -Ω_rot * u) (-Ω_rot) (0 : ℝ) := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-Ω_rot)
        have hz0 : HasDerivAt (fun τ : ℝ => ΦZ τ p₁) (Z p₁) (-Ω_rot * (0 : ℝ)) := by
          rw [mul_zero]; exact hasDerivAt_vec4_of_coords (hΦZ_gen p₁ hp₁_U)
        have hZd := hz0.scomp (0 : ℝ) hm
        have hΦTd : DifferentiableAt ℝ (Function.uncurry ΦT) (0, ΦZ (-Ω_rot * 0) p₁) := by
          rw [mul_zero, hΦZ_zero p₁ hp₁_U]
          exact (hΦT_sm.contDiffAt (hOpenP.mem_nhds ⟨trivial, hp₁_U⟩)).differentiableAt (by simp)
        have hcomp := hΦTd.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_geom_pair (hasDerivAt_id 0) hZd)
        rw [mul_zero, hΦZ_zero p₁ hp₁_U] at hcomp
        have hsplit : ((1 : ℝ), (-Ω_rot) • Z p₁) = ((1 : ℝ), (0 : Vec4)) + ((0 : ℝ), (-Ω_rot) • Z p₁) := by
          ext <;> simp
        have hf1 : fderiv ℝ (Function.uncurry ΦT) (0, p₁) (1, 0) = T p₁ :=
          (((hΦT_sm.contDiffAt (hOpenP.mem_nhds ⟨trivial, hp₁_U⟩)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0
            (hasDerivAt_geom_pair (hasDerivAt_id 0) (hasDerivAt_const 0 p₁))).unique
            (hasDerivAt_vec4_of_coords (hΦT_gen p₁ hp₁_U))
        have hf2 : fderiv ℝ (Function.uncurry ΦT) (0, p₁) (0, (-Ω_rot) • Z p₁) = (-Ω_rot) • Z p₁ := by
          have hc2 : HasFDerivAt (fun w : Vec4 => Function.uncurry ΦT (0, w))
              ((fderiv ℝ (Function.uncurry ΦT) (0, p₁)).comp (ContinuousLinearMap.inr ℝ ℝ Vec4)) p₁ :=
            ((hΦT_sm.contDiffAt (hOpenP.mem_nhds ⟨trivial, hp₁_U⟩)).differentiableAt (by simp)).hasFDerivAt.comp p₁
              (hasFDerivAt_prodMk_right (𝕜 := ℝ) (0 : ℝ) p₁)
          have hev_id : (fun w : Vec4 => Function.uncurry ΦT (0, w)) =ᶠ[nhds p₁] id := by
            filter_upwards [hOpenU.mem_nhds hp₁_U] with w hw; exact hΦT_zero w hw
          have hid := hc2.fderiv
          rw [hev_id.fderiv_eq, fderiv_id] at hid
          simpa using ContinuousLinearMap.ext_iff.mp hid.symm ((-Ω_rot) • Z p₁)
        rw [hsplit, map_add, hf1, hf2] at hcomp
        have hK_eq : T p₁ + (-Ω_rot) • Z p₁ = collarHorizonGen4 T Z Ω_rot p₁ := by
          rw [neg_smul, ← sub_eq_add_neg]; rfl
        rwa [hK_eq] at hcomp
      have hscale : HasDerivAt (fun t : ℝ => r_star⁻¹ * t) r_star⁻¹ (0 : ℝ) := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul r_star⁻¹
      have dinner : HasDerivAt (fun t : ℝ => ΦT (r_star⁻¹ * t) (ΦZ (-Ω_rot * (r_star⁻¹ * t)) p₁))
          (r_star⁻¹ • collarHorizonGen4 T Z Ω_rot p₁) 0 := by
        have h0 : r_star⁻¹ * (0 : ℝ) = 0 := mul_zero _
        have hcorot' : HasDerivAt (fun u : ℝ => ΦT u (ΦZ (-Ω_rot * u) p₁))
            (collarHorizonGen4 T Z Ω_rot p₁) (r_star⁻¹ * (0 : ℝ)) := by rwa [h0]
        exact hcorot'.scomp (0 : ℝ) hscale
      have h0_pt : ΦT (r_star⁻¹ * 0) (ΦZ (-Ω_rot * (r_star⁻¹ * 0)) p₁) = p₁ := by
        simp [hΦZ_zero p₁ hp₁_U, hΦT_zero p₁ hp₁_U]
      have hd_vec : HasDerivAt (fun t : ℝ => Ξ (z + t • basisVec4 0))
          (fderiv ℝ (ΦT s) p₁ (r_star⁻¹ • collarHorizonGen4 T Z Ω_rot p₁)) 0 := by
        rw [hline_eq]
        have hΦTs_d : DifferentiableAt ℝ (ΦT s)
            (ΦT (r_star⁻¹ * 0) (ΦZ (-Ω_rot * (r_star⁻¹ * 0)) p₁)) := by
          rw [h0_pt]; exact hΦT_diff s hp₁_U
        have hc := hΦTs_d.hasFDerivAt.comp_hasDerivAt 0 dinner
        rwa [h0_pt] at hc
      have hd_coord : HasDerivAt (fun t : ℝ => Ξ (z + t • basisVec4 0) μ)
          ((fderiv ℝ (ΦT s) p₁ (r_star⁻¹ • collarHorizonGen4 T Z Ω_rot p₁)) μ) 0 :=
        (EuclideanSpace.proj (𝕜 := ℝ) μ).hasFDerivAt.comp_hasDerivAt 0 hd_vec
      have hval : (fderiv ℝ (ΦT s) p₁ (r_star⁻¹ • collarHorizonGen4 T Z Ω_rot p₁)) μ =
          ∑ α : Fin 4, J_T μ α * (r_star⁻¹ * collarHorizonGen4 T Z Ω_rot p₁ α) :=
        fderiv_apply_eq_jacobianMat4_mulVec (hΦT_diff s hp₁_U)
          (r_star⁻¹ • collarHorizonGen4 T Z Ω_rot p₁) μ
      rwa [hval] at hd_coord
    · -- Column b = 1
      simp only [Fin.mk_one, Fin.isValue, hMD_col1]
      refine pderiv4_eq_of_hasDerivAt_line 1 (hΞ_d μ) ?_
      have hline_eq : (fun t : ℝ => Ξ (z + t • basisVec4 1)) =
          fun t : ℝ => ΦT s (ΦZ θ (Ψ₀ (r + r_star * t) q)) := by
        ext t σ
        have hc0 : (z + t • basisVec4 1) 0 = z 0 := by simp [basisVec4, EuclideanSpace.single]
        have hc1 : (z + t • basisVec4 1) 1 = z 1 + t := by simp [basisVec4, EuclideanSpace.single]
        have hc2 : (z + t • basisVec4 1) 2 = z 2 := by simp [basisVec4, EuclideanSpace.single]
        have hc3 : (z + t • basisVec4 1) 3 = z 3 := by simp [basisVec4, EuclideanSpace.single]
        dsimp only [Ξ, collarBoostDilation4]
        rw [hc0, hc1, hc2, hc3]
        have hr_add : r_star * (z 1 + t) = r + r_star * t := by dsimp [r]; ring
        rw [hr_add]
      have haff : HasDerivAt (fun t : ℝ => r + r_star * t) r_star (0 : ℝ) := by
        have h0 := ((hasDerivAt_id (0 : ℝ)).const_mul r_star).const_add r
        rwa [mul_one] at h0
      have hΨ_d0 : HasDerivAt (fun u : ℝ => Ψ₀ u q) (Γ₀ • L₀ p₀) (r + r_star * (0 : ℝ)) := by
        rw [mul_zero, add_zero, ← hΓ0_eq]
        exact hΨ₀_deriv r hr_ioo q hq_O
      have hΨ_dt : HasDerivAt (fun t : ℝ => Ψ₀ (r + r_star * t) q) ((r_star * Γ₀) • L₀ p₀) 0 := by
        have hc := hΨ_d0.scomp (0 : ℝ) haff
        change HasDerivAt (fun t : ℝ => Ψ₀ (r + r_star * t) q) (r_star • (Γ₀ • L₀ p₀)) 0 at hc
        rwa [smul_smul] at hc
      have hZ_dt : HasDerivAt (fun t : ℝ => ΦZ θ (Ψ₀ (r + r_star * t) q))
          (fderiv ℝ (ΦZ θ) p₀ ((r_star * Γ₀) • L₀ p₀)) 0 := by
        have hdZ : DifferentiableAt ℝ (ΦZ θ) (Ψ₀ (r + r_star * 0) q) := by
          rw [mul_zero, add_zero]; exact hΦZ_diff θ hp₀_U
        have hc : HasDerivAt (fun t : ℝ => ΦZ θ (Ψ₀ (r + r_star * t) q))
            (fderiv ℝ (ΦZ θ) (Ψ₀ (r + r_star * 0) q) ((r_star * Γ₀) • L₀ p₀)) 0 :=
          hdZ.hasFDerivAt.comp_hasDerivAt 0 hΨ_dt
        rwa [mul_zero, add_zero] at hc
      have hTZ_dt : HasDerivAt (fun t : ℝ => Ξ (z + t • basisVec4 1))
          (fderiv ℝ (ΦT s) p₁ (fderiv ℝ (ΦZ θ) p₀ ((r_star * Γ₀) • L₀ p₀))) 0 := by
        rw [hline_eq]
        have hdT : DifferentiableAt ℝ (ΦT s) (ΦZ θ (Ψ₀ (r + r_star * 0) q)) := by
          rw [mul_zero, add_zero]; exact hΦT_diff s hp₁_U
        have hc : HasDerivAt (fun t : ℝ => ΦT s (ΦZ θ (Ψ₀ (r + r_star * t) q)))
            (fderiv ℝ (ΦT s) (ΦZ θ (Ψ₀ (r + r_star * 0) q))
              (fderiv ℝ (ΦZ θ) p₀ ((r_star * Γ₀) • L₀ p₀))) 0 :=
          hdT.hasFDerivAt.comp_hasDerivAt 0 hZ_dt
        rwa [mul_zero, add_zero] at hc
      have hd_coord : HasDerivAt (fun t : ℝ => Ξ (z + t • basisVec4 1) μ)
          ((fderiv ℝ (ΦT s) p₁ (fderiv ℝ (ΦZ θ) p₀ ((r_star * Γ₀) • L₀ p₀))) μ) 0 :=
        (EuclideanSpace.proj (𝕜 := ℝ) μ).hasFDerivAt.comp_hasDerivAt 0 hTZ_dt
      have hval : (fderiv ℝ (ΦT s) p₁ (fderiv ℝ (ΦZ θ) p₀ ((r_star * Γ₀) • L₀ p₀))) μ =
          ∑ α : Fin 4, J_T μ α * ∑ ν : Fin 4, J_Z α ν * (r_star * Γ₀ * L₀ p₀ ν) := by
        rw [fderiv_apply_eq_jacobianMat4_mulVec (hΦT_diff s hp₁_U)]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [fderiv_apply_eq_jacobianMat4_mulVec (hΦZ_diff θ hp₀_U)]
        rfl
      rwa [hval] at hd_coord
    · -- Column b = 2
      let u₁ := sphereGraphDu1 k σ_s (z 2) (z 3)
      have hD2 : ∀ c : Fin 4, D c 2 = padVec3_4 u₁ c := fun c => by
        fin_cases c <;> simp [D, sphereGraphAdapterMat4, u₁]
      have hqu1 := (sphereGraphChart_orth_and_area k σ_s hz.2.2).1
      simp only [Fin.reduceFinMk, Fin.isValue, hMD_tan u₁ 2 hD2 hqu1]
      refine pderiv4_eq_of_hasDerivAt_line 2 (hΞ_d μ) ?_
      have hline_eq : (fun t : ℝ => Ξ (z + t • basisVec4 2)) =
          fun t : ℝ => ΦT s (ΦZ θ (Ψ₀ r (sphereGraphChart k σ_s (z 2 + t) (z 3)))) := by
        ext t σ
        have hc0 : (z + t • basisVec4 2) 0 = z 0 := by simp [basisVec4, EuclideanSpace.single]
        have hc1 : (z + t • basisVec4 2) 1 = z 1 := by simp [basisVec4, EuclideanSpace.single]
        have hc2 : (z + t • basisVec4 2) 2 = z 2 + t := by simp [basisVec4, EuclideanSpace.single]
        have hc3 : (z + t • basisVec4 2) 3 = z 3 := by simp [basisVec4, EuclideanSpace.single]
        dsimp only [Ξ, collarBoostDilation4, s, θ, r]
        rw [hc0, hc1, hc2, hc3]
      have hq_dt : HasDerivAt (fun t : ℝ => sphereGraphChart k σ_s (z 2 + t) (z 3)) u₁ 0 := by
        have h1 := (hasDerivAt_sphereGraphChart k σ_s hz.2.2).1
        have ha : HasDerivAt (fun t : ℝ => z 2 + t) 1 (0 : ℝ) :=
          (hasDerivAt_id (0 : ℝ)).const_add (z 2)
        have h1' : HasDerivAt (fun ξ => sphereGraphChart k σ_s ξ (z 3)) u₁ (z 2 + (0 : ℝ)) := by
          rwa [add_zero]
        have hc : HasDerivAt (fun t : ℝ => sphereGraphChart k σ_s (z 2 + t) (z 3)) ((1 : ℝ) • u₁) 0 :=
          h1'.scomp (0 : ℝ) ha
        rwa [one_smul] at hc
      have hΨr_diff : DifferentiableAt ℝ (Ψ₀ r) q :=
        ((hΨ₀_sm.contDiffAt (hOpenS.mem_nhds ⟨hr_ioo, hq_O⟩)).differentiableAt (by simp)).comp q
          (hasFDerivAt_prodMk_right (𝕜 := ℝ) r q).differentiableAt
      have hΨ_dt : HasDerivAt (fun t : ℝ => Ψ₀ r (sphereGraphChart k σ_s (z 2 + t) (z 3)))
          (fderiv ℝ (Ψ₀ r) q u₁) 0 := by
        have hd : DifferentiableAt ℝ (Ψ₀ r) (sphereGraphChart k σ_s (z 2 + 0) (z 3)) := by
          rw [add_zero]; exact hΨr_diff
        have hc : HasDerivAt (fun t : ℝ => Ψ₀ r (sphereGraphChart k σ_s (z 2 + t) (z 3)))
            (fderiv ℝ (Ψ₀ r) (sphereGraphChart k σ_s (z 2 + 0) (z 3)) u₁) 0 :=
          hd.hasFDerivAt.comp_hasDerivAt 0 hq_dt
        rwa [add_zero] at hc
      have hZ_dt : HasDerivAt (fun t : ℝ => ΦZ θ (Ψ₀ r (sphereGraphChart k σ_s (z 2 + t) (z 3))))
          (fderiv ℝ (ΦZ θ) p₀ (fderiv ℝ (Ψ₀ r) q u₁)) 0 := by
        have hdZ : DifferentiableAt ℝ (ΦZ θ) (Ψ₀ r (sphereGraphChart k σ_s (z 2 + 0) (z 3))) := by
          rw [add_zero]; exact hΦZ_diff θ hp₀_U
        have hc : HasDerivAt (fun t : ℝ => ΦZ θ (Ψ₀ r (sphereGraphChart k σ_s (z 2 + t) (z 3))))
            (fderiv ℝ (ΦZ θ) (Ψ₀ r (sphereGraphChart k σ_s (z 2 + 0) (z 3)))
              (fderiv ℝ (Ψ₀ r) q u₁)) 0 :=
          hdZ.hasFDerivAt.comp_hasDerivAt 0 hΨ_dt
        rwa [add_zero] at hc
      have hTZ_dt : HasDerivAt (fun t : ℝ => Ξ (z + t • basisVec4 2))
          (fderiv ℝ (ΦT s) p₁ (fderiv ℝ (ΦZ θ) p₀ (fderiv ℝ (Ψ₀ r) q u₁))) 0 := by
        rw [hline_eq]
        have hdT : DifferentiableAt ℝ (ΦT s)
            (ΦZ θ (Ψ₀ r (sphereGraphChart k σ_s (z 2 + 0) (z 3)))) := by
          rw [add_zero]; exact hΦT_diff s hp₁_U
        have hc : HasDerivAt
            (fun t : ℝ => ΦT s (ΦZ θ (Ψ₀ r (sphereGraphChart k σ_s (z 2 + t) (z 3)))))
            (fderiv ℝ (ΦT s) (ΦZ θ (Ψ₀ r (sphereGraphChart k σ_s (z 2 + 0) (z 3))))
              (fderiv ℝ (ΦZ θ) p₀ (fderiv ℝ (Ψ₀ r) q u₁))) 0 :=
          hdT.hasFDerivAt.comp_hasDerivAt 0 hZ_dt
        rwa [add_zero] at hc
      have hd_coord : HasDerivAt (fun t : ℝ => Ξ (z + t • basisVec4 2) μ)
          ((fderiv ℝ (ΦT s) p₁ (fderiv ℝ (ΦZ θ) p₀ (fderiv ℝ (Ψ₀ r) q u₁))) μ) 0 :=
        (EuclideanSpace.proj (𝕜 := ℝ) μ).hasFDerivAt.comp_hasDerivAt 0 hTZ_dt
      have hval : (fderiv ℝ (ΦT s) p₁ (fderiv ℝ (ΦZ θ) p₀ (fderiv ℝ (Ψ₀ r) q u₁))) μ =
          ∑ α : Fin 4, J_T μ α * ∑ ν : Fin 4, J_Z α ν * (fderiv ℝ (Ψ₀ r) q u₁) ν := by
        rw [fderiv_apply_eq_jacobianMat4_mulVec (hΦT_diff s hp₁_U)]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [fderiv_apply_eq_jacobianMat4_mulVec (hΦZ_diff θ hp₀_U)]
      rwa [hval] at hd_coord
    · -- Column b = 3
      let u₂ := sphereGraphDu2 k σ_s (z 2) (z 3)
      have hD3 : ∀ c : Fin 4, D c 3 = padVec3_4 u₂ c := fun c => by
        fin_cases c <;> simp [D, sphereGraphAdapterMat4, u₂]
      have hqu2 := (sphereGraphChart_orth_and_area k σ_s hz.2.2).2.1
      simp only [Fin.reduceFinMk, Fin.isValue, hMD_tan u₂ 3 hD3 hqu2]
      refine pderiv4_eq_of_hasDerivAt_line 3 (hΞ_d μ) ?_
      have hline_eq : (fun t : ℝ => Ξ (z + t • basisVec4 3)) =
          fun t : ℝ => ΦT s (ΦZ θ (Ψ₀ r (sphereGraphChart k σ_s (z 2) (z 3 + t)))) := by
        ext t σ
        have hc0 : (z + t • basisVec4 3) 0 = z 0 := by simp [basisVec4, EuclideanSpace.single]
        have hc1 : (z + t • basisVec4 3) 1 = z 1 := by simp [basisVec4, EuclideanSpace.single]
        have hc2 : (z + t • basisVec4 3) 2 = z 2 := by simp [basisVec4, EuclideanSpace.single]
        have hc3 : (z + t • basisVec4 3) 3 = z 3 + t := by simp [basisVec4, EuclideanSpace.single]
        dsimp only [Ξ, collarBoostDilation4, s, θ, r]
        rw [hc0, hc1, hc2, hc3]
      have hq_dt : HasDerivAt (fun t : ℝ => sphereGraphChart k σ_s (z 2) (z 3 + t)) u₂ 0 := by
        have h2 := (hasDerivAt_sphereGraphChart k σ_s hz.2.2).2
        have ha : HasDerivAt (fun t : ℝ => z 3 + t) 1 (0 : ℝ) :=
          (hasDerivAt_id (0 : ℝ)).const_add (z 3)
        have h2' : HasDerivAt (fun ξ => sphereGraphChart k σ_s (z 2) ξ) u₂ (z 3 + (0 : ℝ)) := by
          rwa [add_zero]
        have hc : HasDerivAt (fun t : ℝ => sphereGraphChart k σ_s (z 2) (z 3 + t)) ((1 : ℝ) • u₂) 0 :=
          h2'.scomp (0 : ℝ) ha
        rwa [one_smul] at hc
      have hΨr_diff : DifferentiableAt ℝ (Ψ₀ r) q :=
        ((hΨ₀_sm.contDiffAt (hOpenS.mem_nhds ⟨hr_ioo, hq_O⟩)).differentiableAt (by simp)).comp q
          (hasFDerivAt_prodMk_right (𝕜 := ℝ) r q).differentiableAt
      have hΨ_dt : HasDerivAt (fun t : ℝ => Ψ₀ r (sphereGraphChart k σ_s (z 2) (z 3 + t)))
          (fderiv ℝ (Ψ₀ r) q u₂) 0 := by
        have hd : DifferentiableAt ℝ (Ψ₀ r) (sphereGraphChart k σ_s (z 2) (z 3 + 0)) := by
          rw [add_zero]; exact hΨr_diff
        have hc : HasDerivAt (fun t : ℝ => Ψ₀ r (sphereGraphChart k σ_s (z 2) (z 3 + t)))
            (fderiv ℝ (Ψ₀ r) (sphereGraphChart k σ_s (z 2) (z 3 + 0)) u₂) 0 :=
          hd.hasFDerivAt.comp_hasDerivAt 0 hq_dt
        rwa [add_zero] at hc
      have hZ_dt : HasDerivAt (fun t : ℝ => ΦZ θ (Ψ₀ r (sphereGraphChart k σ_s (z 2) (z 3 + t))))
          (fderiv ℝ (ΦZ θ) p₀ (fderiv ℝ (Ψ₀ r) q u₂)) 0 := by
        have hdZ : DifferentiableAt ℝ (ΦZ θ) (Ψ₀ r (sphereGraphChart k σ_s (z 2) (z 3 + 0))) := by
          rw [add_zero]; exact hΦZ_diff θ hp₀_U
        have hc : HasDerivAt (fun t : ℝ => ΦZ θ (Ψ₀ r (sphereGraphChart k σ_s (z 2) (z 3 + t))))
            (fderiv ℝ (ΦZ θ) (Ψ₀ r (sphereGraphChart k σ_s (z 2) (z 3 + 0)))
              (fderiv ℝ (Ψ₀ r) q u₂)) 0 :=
          hdZ.hasFDerivAt.comp_hasDerivAt 0 hΨ_dt
        rwa [add_zero] at hc
      have hTZ_dt : HasDerivAt (fun t : ℝ => Ξ (z + t • basisVec4 3))
          (fderiv ℝ (ΦT s) p₁ (fderiv ℝ (ΦZ θ) p₀ (fderiv ℝ (Ψ₀ r) q u₂))) 0 := by
        rw [hline_eq]
        have hdT : DifferentiableAt ℝ (ΦT s)
            (ΦZ θ (Ψ₀ r (sphereGraphChart k σ_s (z 2) (z 3 + 0)))) := by
          rw [add_zero]; exact hΦT_diff s hp₁_U
        have hc : HasDerivAt
            (fun t : ℝ => ΦT s (ΦZ θ (Ψ₀ r (sphereGraphChart k σ_s (z 2) (z 3 + t)))))
            (fderiv ℝ (ΦT s) (ΦZ θ (Ψ₀ r (sphereGraphChart k σ_s (z 2) (z 3 + 0))))
              (fderiv ℝ (ΦZ θ) p₀ (fderiv ℝ (Ψ₀ r) q u₂))) 0 :=
          hdT.hasFDerivAt.comp_hasDerivAt 0 hZ_dt
        rwa [add_zero] at hc
      have hd_coord : HasDerivAt (fun t : ℝ => Ξ (z + t • basisVec4 3) μ)
          ((fderiv ℝ (ΦT s) p₁ (fderiv ℝ (ΦZ θ) p₀ (fderiv ℝ (Ψ₀ r) q u₂))) μ) 0 :=
        (EuclideanSpace.proj (𝕜 := ℝ) μ).hasFDerivAt.comp_hasDerivAt 0 hTZ_dt
      have hval : (fderiv ℝ (ΦT s) p₁ (fderiv ℝ (ΦZ θ) p₀ (fderiv ℝ (Ψ₀ r) q u₂))) μ =
          ∑ α : Fin 4, J_T μ α * ∑ ν : Fin 4, J_Z α ν * (fderiv ℝ (Ψ₀ r) q u₂) ν := by
        rw [fderiv_apply_eq_jacobianMat4_mulVec (hΦT_diff s hp₁_U)]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [fderiv_apply_eq_jacobianMat4_mulVec (hΦZ_diff θ hp₀_U)]
      rwa [hval] at hd_coord
  refine ⟨hJac, fun z_base hzb => ?_, fun z hz hdet_M => ?_⟩
  · -- Part 2: Basepoint identity at z_base ∈ dilationBaseSlice4
    have hz_box : z_base ∈ dilationBox4 := dilationBaseSlice4_subset_dilationBox4 hzb
    dsimp only
    set q := sphereGraphChart k σ_s (z_base 2) (z_base 3)
    have hq_O : q ∈ O_S2 :=
      hS2_O (sphereGraphChart_mem_unitSphere2 k σ_s (by linarith [hzb.2.2]))
    have hr_ioo : r_star ∈ Ioo (-r₀) r₀ := by
      have h := collarBoostDilation4_rad_mem hr₀ hr_le hz_box
      rwa [hzb.2.1, mul_one] at h
    have hp₁_U : ΦZ ψ (Ψ₀ r_star q) ∈ U := hΦZ_U ψ (hΨ₀_U r_star hr_ioo q hq_O)
    have hΞ_pt : Ξ z_base = ΦZ ψ (Ψ₀ r_star q) := by
      dsimp only [Ξ, collarBoostDilation4, q]
      rw [hzb.1, hzb.2.1, mul_zero, mul_zero, sub_zero, mul_one, hΦT_zero _ hp₁_U]
    refine ⟨hΞ_pt, ?_⟩
    have hj := hJac z_base hz_box
    dsimp only at hj
    rw [hzb.1, hzb.2.1, mul_zero, mul_zero, sub_zero, mul_one] at hj
    have hJT0 : jacobianMat4 (ΦT 0) (ΦZ ψ (Ψ₀ r_star q)) = 1 := by
      ext ρ a
      let proj : Vec4 →L[ℝ] ℝ := innerSL ℝ (basisVec4 ρ)
      have hproj : ∀ v : Vec4, proj v = v ρ := fun v => by
        change @inner ℝ Vec4 _ (basisVec4 ρ) v = v ρ
        fin_cases ρ <;> simp [basisVec4, PiLp.inner_apply, EuclideanSpace.single]
      have hev : (fun w : Vec4 => ΦT 0 w ρ) =ᶠ[nhds (ΦZ ψ (Ψ₀ r_star q))] fun w => proj w := by
        filter_upwards [hOpenU.mem_nhds hp₁_U] with w hw; rw [hproj, hΦT_zero w hw]
      change pderiv4 a (fun w => ΦT 0 w ρ) _ = (1 : Matrix (Fin 4) (Fin 4) ℝ) ρ a
      unfold pderiv4; rw [hev.fderiv_eq, proj.fderiv, hproj (basisVec4 a)]
      fin_cases ρ <;> fin_cases a <;> simp [basisVec4, EuclideanSpace.single]
    rw [hj, hJT0, Matrix.one_mul,
        boostFrameMat4_rotZ3_equivariant hOpenU hOpen_O ha₀ hr₀
          hΦT_zero hΦT_gen hΦZ_sm hΦZ_U hΦZ_zero hΦZ_add hΦZ_gen hFlows hΓ_bds hΓ_ΦZ
          hΨ₀_sm hΨ₀_U hΨ₀_deriv hΨ₀_eq hrot_O ψ hr_ioo hq_O]
    rfl
  · -- Part 3: pullbackVec4 Ξ (r_star • L₀) z = (0, Γ₀⁻¹, 0, 0)
    set q := sphereGraphChart k σ_s (z 2) (z 3)
    set r := r_star * z 1
    set s := r_star⁻¹ * z 0
    set θ := ψ - Ω_rot * r_star⁻¹ * z 0
    set p₀ := Ψ₀ r q
    set p₁ := ΦZ θ p₀
    let Γ₀ := a₀ ^ 2 * (1 + (q 2) ^ 2)
    have hΓ₀_ne : Γ₀ ≠ 0 := by dsimp [Γ₀]; positivity
    have hq_S2 : q ∈ unitSphere2 :=
      sphereGraphChart_mem_unitSphere2 k σ_s (by linarith [hz.2.2])
    have hq_O : q ∈ O_S2 := hS2_O hq_S2
    have hr_ioo : r ∈ Ioo (-r₀) r₀ := collarBoostDilation4_rad_mem hr₀ hr_le hz
    have hz1_ne : z 1 ≠ 0 := by linarith [hz.2.1.1]
    have hr_ne0 : r ≠ 0 := mul_ne_zero hr_ne hz1_ne
    have hp₀_U : p₀ ∈ U := hΨ₀_U r hr_ioo q hq_O
    have hp₁_U : p₁ ∈ U := hΦZ_U θ hp₀_U
    have hj := hJac z hz
    dsimp only at hj
    -- Column 1 of jacobianMat4 Ξ z equals r_star * Γ₀ * L₀ (Ξ z)!
    have hcol1 : ∀ σ : Fin 4, jacobianMat4 Ξ z σ 1 = r_star * Γ₀ * L₀ (Ξ z) σ := by
      intro σ
      rw [hj]
      -- We already know (M_F * D) col 1 = r_star * Γ₀ * L₀ p₀!
      have hMD1 : ∀ ν : Fin 4,
          (boostFrameMat4 T Z L₀ Ω_rot Ψ₀ r q * sphereGraphAdapterMat4 a₀ k σ_s z) ν 1 =
            r_star * Γ₀ * L₀ p₀ ν := by
        intro ν
        have hq_sum : (q 0) ^ 2 + (q 1) ^ 2 + (q 2) ^ 2 = 1 := unitSphere2_sq_sum hq_S2
        have hD1 : ∀ c : Fin 4, sphereGraphAdapterMat4 a₀ k σ_s z c 1 =
            (z 1)⁻¹ * Γ₀ * padVec3_4 q c := fun c => by
          fin_cases c <;> simp [sphereGraphAdapterMat4, Γ₀, q]
        have hSB_q : ∀ a : Fin 4, (boostScaleMat4 r q *ᵥ padVec3_4 q) a = r * padVec3_4 q a := by
          intro a
          simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, boostScaleMat4, hq_sum, div_one,
            Fin.isValue, padVec3_4_zero, padVec3_4_one, padVec3_4_two, padVec3_4_three]
          fin_cases a <;> simp <;> linear_combination (r - 1) * (q _) * hq_sum
        have hSB_q' : ∀ a : Fin 4,
            ∑ c : Fin 4, boostScaleMat4 r q a c * padVec3_4 q c = r * padVec3_4 q a := hSB_q
        calc (boostFrameMat4 T Z L₀ Ω_rot Ψ₀ r q * sphereGraphAdapterMat4 a₀ k σ_s z) ν 1
            = (z 1)⁻¹ * Γ₀ * ∑ a : Fin 4, collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ r q ν a *
                (∑ c : Fin 4, boostScaleMat4 r q a c * padVec3_4 q c) := by
                simp only [boostFrameMat4, Matrix.mul_apply, hD1, Fin.sum_univ_four]; ring
          _ = (z 1)⁻¹ * Γ₀ * r * (collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ r q *ᵥ padVec3_4 q) ν := by
                simp_rw [hSB_q']
                simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
          _ = r_star * Γ₀ * L₀ p₀ ν := by
                rw [collarRegFrameMat4_mulVec_rad hq_S2 ν]; dsimp only [r, p₀]; field_simp [hz1_ne]
      have hJZ_L : ∀ α : Fin 4, ∑ ν : Fin 4, jacobianMat4 (ΦZ θ) p₀ α ν * L₀ p₀ ν = L₀ p₁ α := by
        intro α
        rw [← fderiv_apply_eq_jacobianMat4_mulVec (hΦZ_diff θ hp₀_U) (L₀ p₀) α,
            hpres.2.2 θ r hr_ioo q hq_O]
      have hJT_L := (flow_pushforward_eq_of_lieBracket_zero hOpenU hΦT_sm hΦT_U hΦT_zero
        hΦT_add hΦT_gen hL₀_sm hL₀_T s hp₁_U).1 σ
      calc (jacobianMat4 (ΦT s) p₁ * jacobianMat4 (ΦZ θ) p₀ *
              boostFrameMat4 T Z L₀ Ω_rot Ψ₀ r q * sphereGraphAdapterMat4 a₀ k σ_s z) σ 1
          = ((jacobianMat4 (ΦT s) p₁ * jacobianMat4 (ΦZ θ) p₀) *
              (boostFrameMat4 T Z L₀ Ω_rot Ψ₀ r q * sphereGraphAdapterMat4 a₀ k σ_s z)) σ 1 := by
              rw [Matrix.mul_assoc]
        _ = r_star * Γ₀ * ∑ α : Fin 4, jacobianMat4 (ΦT s) p₁ σ α *
              (∑ ν : Fin 4, jacobianMat4 (ΦZ θ) p₀ α ν * L₀ p₀ ν) := by
              simp only [Matrix.mul_apply, hMD1, Fin.sum_univ_four]; ring
        _ = r_star * Γ₀ * ∑ α : Fin 4, jacobianMat4 (ΦT s) p₁ σ α * L₀ p₁ α := by
              simp_rw [hJZ_L]
        _ = r_star * Γ₀ * L₀ (Ξ z) σ := by rw [hJT_L]; rfl
    -- Invertibility of jacobianMat4 Ξ z on dilationBox4
    have hJT_inv := flow_jacobianMat4_mul_inv_on hOpenU hΦT_sm hΦT_U hΦT_zero hΦT_add hp₁_U s
    have hJZ_inv := flow_jacobianMat4_mul_inv_on hOpenU hΦZ_sm hΦZ_U hΦZ_zero hΦZ_add hp₀_U θ
    have hJT_det : (jacobianMat4 (ΦT s) p₁).det ≠ 0 := fun h0 => by
      have h := congr_arg Matrix.det hJT_inv; rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h
      exact zero_ne_one h
    have hJZ_det : (jacobianMat4 (ΦZ θ) p₀).det ≠ 0 := fun h0 => by
      have h := congr_arg Matrix.det hJZ_inv; rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h
      exact zero_ne_one h
    have hMF_det : (boostFrameMat4 T Z L₀ Ω_rot Ψ₀ r q).det ≠ 0 := by
      unfold boostFrameMat4
      rw [Matrix.det_mul, boostScaleMat4_det_eq_one hr_ne0 hq_S2, mul_one]
      exact hdet_M
    have hD_det : (sphereGraphAdapterMat4 a₀ k σ_s z).det ≠ 0 :=
      sphereGraphAdapterMat4_det_ne_zero ha₀ k σ_s hz
    have hJΞ_det : (jacobianMat4 Ξ z).det ≠ 0 := by
      rw [hj, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero hJT_det hJZ_det) hMF_det) hD_det
    have hJinvJ : (jacobianMat4 Ξ z)⁻¹ * jacobianMat4 Ξ z = 1 :=
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hJΞ_det)
    ext e
    unfold pullbackVec4
    simp only [WithLp.equiv_symm_apply, PiLp.smul_apply, smul_eq_mul]
    have hL_eq : ∀ σ : Fin 4, r_star * L₀ (Ξ z) σ = Γ₀⁻¹ * jacobianMat4 Ξ z σ 1 := fun σ => by
      rw [hcol1 σ]; field_simp [hΓ₀_ne]
    simp_rw [hL_eq]
    calc ∑ σ : Fin 4, (jacobianMat4 Ξ z)⁻¹ e σ * (Γ₀⁻¹ * jacobianMat4 Ξ z σ 1)
        = Γ₀⁻¹ * ((jacobianMat4 Ξ z)⁻¹ * jacobianMat4 Ξ z) e 1 := by
            simp only [Matrix.mul_apply, Fin.sum_univ_four]; ring
      _ = Γ₀⁻¹ * (1 : Matrix (Fin 4) (Fin 4) ℝ) e 1 := by rw [hJinvJ]
      _ = (mkVec4 0 Γ₀⁻¹ 0 0) e := by
            fin_cases e <;> simp [mkVec4, Matrix.one_apply]


/-- Open `ψ`-augmented parameter box `(-1, 2π + 1) × (1/2, 3/2) × D_{7/8}` (putting `ψ₀ ∈ [0, 2π]` in slot `0`). -/
def paramAngleBox4 : Set Vec4 :=
  {u : Vec4 | u 0 ∈ Ioo (-1 : ℝ) (2 * Real.pi + 1) ∧
    u 1 ∈ Ioo (1 / 2 : ℝ) (3 / 2) ∧ (u 2) ^ 2 + (u 3) ^ 2 < 7 / 8}

/-- Compact `ψ`-augmented base slice `[0, 2π] × {1} × D̄_{3/4} ⊆ paramAngleBox4`. -/
def paramAngleBase4 : Set Vec4 :=
  {u : Vec4 | u 0 ∈ Icc (0 : ℝ) (2 * Real.pi) ∧ u 1 = 1 ∧ (u 2) ^ 2 + (u 3) ^ 2 ≤ 3 / 4}

lemma isOpen_paramAngleBox4 : IsOpen paramAngleBox4 := by
  have hc : ∀ a : Fin 4, Continuous (fun u : Vec4 => u a) :=
    fun a => (EuclideanSpace.proj (𝕜 := ℝ) a).continuous
  exact (isOpen_Ioo.preimage (hc 0)).inter
    ((isOpen_Ioo.preimage (hc 1)).inter
      (isOpen_lt (((hc 2).pow 2).add ((hc 3).pow 2)) continuous_const))

lemma isCompact_paramAngleBase4 : IsCompact paramAngleBase4 := by
  have hsub : paramAngleBase4 ⊆ Metric.closedBall (0 : Vec4) (2 * Real.pi + 3) := by
    intro u ⟨hu0, hu1, hu23⟩
    rw [Metric.mem_closedBall, dist_zero_right,
        ← sq_le_sq₀ (norm_nonneg u) (by positivity),
        EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs, hu1]
    have h0_sq : (u 0) ^ 2 ≤ (2 * Real.pi) ^ 2 := by
      nlinarith [hu0.1, hu0.2, Real.pi_pos]
    nlinarith [Real.pi_pos, h0_sq, hu23]
  have hc : ∀ a : Fin 4, Continuous (fun u : Vec4 => u a) :=
    fun a => (EuclideanSpace.proj (𝕜 := ℝ) a).continuous
  have hclosed : IsClosed paramAngleBase4 :=
    (isClosed_Icc.preimage (hc 0)).inter
      ((isClosed_eq (hc 1) continuous_const).inter
        (isClosed_le (((hc 2).pow 2).add ((hc 3).pow 2)) continuous_const))
  exact (isCompact_closedBall (0 : Vec4) (2 * Real.pi + 3)).of_isClosed_subset hclosed hsub

lemma nonempty_paramAngleBase4 : paramAngleBase4.Nonempty :=
  ⟨mkVec4 0 1 0 0, ⟨⟨le_rfl, Real.two_pi_pos.le⟩, rfl, by norm_num⟩⟩

lemma paramAngleBase4_subset_paramAngleBox4 : paramAngleBase4 ⊆ paramAngleBox4 := by
  rintro u ⟨hu0, hu1, hu23⟩
  refine ⟨⟨by linarith [hu0.1], by linarith [hu0.2]⟩, ?_, by linarith⟩
  rw [hu1]; constructor <;> norm_num

/-- Every `α : List (Fin 4)` is a permutation of `(α.filter (· ≠ 0)) ++ List.replicate (α.count 0) 0`. -/
lemma list_perm_filter_ne_zero_append_replicate (α : List (Fin 4)) :
    α.Perm (α.filter (fun c => decide (c ≠ 0)) ++ List.replicate (α.count 0) 0) := by
  induction α with
  | nil => simp
  | cons a γ ih =>
      by_cases ha : a = 0
      · subst ha
        simp only [ne_eq, not_true_eq_false, decide_false, List.filter_cons_of_neg, Bool.false_eq_true,
          not_false_eq_true, List.count_cons_self, List.replicate_succ]
        exact (ih.cons 0).trans List.perm_middle.symm
      · have hdec : decide (a ≠ 0) = true := decide_eq_true ha
        have hcnt : (a :: γ).count 0 = γ.count 0 := List.count_cons_of_ne ha
        rw [List.filter_cons_of_pos (p := fun c => decide (c ≠ 0)) hdec, hcnt, List.cons_append]
        exact ih.cons a

/-- If `β : List (Fin 4)` contains no `0` and `H` is `C^∞` on `paramAngleBox4`, then for any
`ψ₀ ∈ [0, 2π]` and `w ∈ dilationBox4`, `iterPderiv4 β (v ↦ H (mkVec4 ψ₀ (v 1) (v 2) (v 3))) w`
equals `iterPderiv4 β H (mkVec4 ψ₀ (w 1) (w 2) (w 3))`. -/
lemma iterPderiv4_lift_no_zero (β : List (Fin 4)) (hβ : ∀ c ∈ β, c ≠ 0)
    {H : Vec4 → ℝ} (hH : ContDiffOn ℝ (⊤ : ℕ∞) H paramAngleBox4)
    {ψ₀ : ℝ} (hψ : ψ₀ ∈ Icc (0 : ℝ) (2 * Real.pi)) :
    ∀ w ∈ dilationBox4,
      iterPderiv4 β (fun v => H (mkVec4 ψ₀ (v 1) (v 2) (v 3))) w =
        iterPderiv4 β H (mkVec4 ψ₀ (w 1) (w 2) (w 3)) := by
  have hmk_mem : ∀ v ∈ dilationBox4, mkVec4 ψ₀ (v 1) (v 2) (v 3) ∈ paramAngleBox4 := by
    intro v hv
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · simp [mkVec4]; linarith [hψ.1]
    · simp [mkVec4]; linarith [hψ.2]
    · simpa [mkVec4] using hv.2.1
    · simpa [mkVec4] using hv.2.2
  induction β with
  | nil => intro w _; rfl
  | cons a γ ih =>
      intro w hw
      have ha0 : a ≠ 0 := hβ a List.mem_cons_self
      have hγ0 : ∀ c ∈ γ, c ≠ 0 := fun c hc => hβ c (List.mem_cons_of_mem _ hc)
      have hev : iterPderiv4 γ (fun v => H (mkVec4 ψ₀ (v 1) (v 2) (v 3))) =ᶠ[nhds w]
          fun v => iterPderiv4 γ H (mkVec4 ψ₀ (v 1) (v 2) (v 3)) := by
        filter_upwards [isOpen_dilationBox4.mem_nhds hw] with v hv using ih hγ0 v hv
      simp only [iterPderiv4_cons]
      have hcongr : pderiv4 a (iterPderiv4 γ (fun v => H (mkVec4 ψ₀ (v 1) (v 2) (v 3)))) w =
          pderiv4 a (fun v => iterPderiv4 γ H (mkVec4 ψ₀ (v 1) (v 2) (v 3))) w := by
        unfold pderiv4; rw [hev.fderiv_eq]
      rw [hcongr]
      have hγ_sm := contDiffOn_iterPderiv4 isOpen_paramAngleBox4 hH γ
      let u := mkVec4 ψ₀ (w 1) (w 2) (w 3)
      have hu_mem : u ∈ paramAngleBox4 := hmk_mem w hw
      have hγ_d : DifferentiableAt ℝ (iterPderiv4 γ H) u :=
        (hγ_sm.contDiffAt (isOpen_paramAngleBox4.mem_nhds hu_mem)).differentiableAt (by simp)
      have hmk_sm : ContDiff ℝ (⊤ : ℕ∞) (fun v : Vec4 => mkVec4 ψ₀ (v 1) (v 2) (v 3)) := by
        have hrew : (fun v : Vec4 => mkVec4 ψ₀ (v 1) (v 2) (v 3)) =
            fun v => ψ₀ • basisVec4 0 + (v 1) • basisVec4 1 + (v 2) • basisVec4 2 + (v 3) • basisVec4 3 := by
          ext v i; fin_cases i <;> simp [mkVec4, basisVec4, EuclideanSpace.single]
        rw [hrew]
        exact (((contDiff_const.add
          (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff).smul contDiff_const)).add
          (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff).smul contDiff_const)).add
          (((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff).smul contDiff_const))
      have hcomp_d : DifferentiableAt ℝ (fun v => iterPderiv4 γ H (mkVec4 ψ₀ (v 1) (v 2) (v 3))) w :=
        hγ_d.comp w (hmk_sm.differentiable (by simp) w)
      have hline_pt : ∀ t : ℝ, mkVec4 ψ₀ ((w + t • basisVec4 a) 1)
            ((w + t • basisVec4 a) 2) ((w + t • basisVec4 a) 3) =
          u + t • basisVec4 a := by
        intro t; ext i
        fin_cases a
        · exact False.elim (ha0 rfl)
        · fin_cases i <;> simp [u, mkVec4, basisVec4, EuclideanSpace.single]
        · fin_cases i <;> simp [u, mkVec4, basisVec4, EuclideanSpace.single]
        · fin_cases i <;> simp [u, mkVec4, basisVec4, EuclideanSpace.single]
      have hγ_line : HasDerivAt (fun t : ℝ => u + t • basisVec4 a) (basisVec4 a) 0 := by
        have h0 := ((hasDerivAt_id (0 : ℝ)).smul_const (basisVec4 a)).const_add u
        rwa [one_smul] at h0
      have hγ_d' : HasFDerivAt (iterPderiv4 γ H) (fderiv ℝ (iterPderiv4 γ H) u)
          (u + (0 : ℝ) • basisVec4 a) := by
        simpa using hγ_d.hasFDerivAt
      have hd_rhs : HasDerivAt (fun t : ℝ => iterPderiv4 γ H (u + t • basisVec4 a))
          (pderiv4 a (iterPderiv4 γ H) u) 0 := hγ_d'.comp_hasDerivAt 0 hγ_line
      simp_rw [← hline_pt] at hd_rhs
      exact pderiv4_eq_of_hasDerivAt_line a hcomp_d hd_rhs

/-- Exact `m`-th `z₀`-partial derivative of `pullbackSym2_4 Ξ g` on `dilationBox4`:
stationary Killing invariance cancels `ΦT (r_*⁻¹ z₀)` and each `∂/∂z₀` brings down `(-Ω_rot r_*⁻¹) ℒ_Z`. -/
theorem iterPderiv4_z0_pullbackSym2_4_collarBoostDilation4_eq
    {U : Set Vec4} (hOpenU : IsOpen U)
    {g : Sym2Field4} {T Z L₀ : VecField4} {ΦT ΦZ : ℝ → Vec4 → Vec4} {Γ_DL : Vec4 → ℝ}
    {Ψ₀ : ℝ → Vec3 → Vec4} {O_S2 : Set Vec3} (hOpen_O : IsOpen O_S2) (hS2_O : unitSphere2 ⊆ O_S2)
    {Ω_rot a₀ r₀ : ℝ} (ha₀ : 0 < a₀) (hr₀ : 0 < r₀)
    (hg_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) U)
    (hT_kill : IsKillingField4 T g U)
    (hZ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Z U)
    (hL₀_sm : ContDiffOn ℝ (⊤ : ℕ∞) L₀ U)
    (hL₀_T : ∀ x ∈ U, lieBracket4 L₀ T x = 0)
    (hΦT_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry ΦT) ((Set.univ : Set ℝ) ×ˢ U))
    (hΦT_U : ∀ s : ℝ, MapsTo (ΦT s) U U)
    (hΦT_zero : ∀ x ∈ U, ΦT 0 x = x)
    (hΦT_add : ∀ s₁ s₂ : ℝ, ∀ x ∈ U, ΦT (s₁ + s₂) x = ΦT s₁ (ΦT s₂ x))
    (hΦT_gen : ∀ x ∈ U, ∀ σ : Fin 4, HasDerivAt (fun s => ΦT s x σ) (T x σ) 0)
    (hΦZ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry ΦZ) ((Set.univ : Set ℝ) ×ˢ U))
    (hΦZ_U : ∀ θ : ℝ, MapsTo (ΦZ θ) U U)
    (hΦZ_zero : ∀ x ∈ U, ΦZ 0 x = x)
    (hΦZ_add : ∀ θ₁ θ₂ : ℝ, ∀ x ∈ U, ΦZ (θ₁ + θ₂) x = ΦZ θ₁ (ΦZ θ₂ x))
    (hΦZ_gen : ∀ x ∈ U, ∀ σ : Fin 4, HasDerivAt (fun θ => ΦZ θ x σ) (Z x σ) 0)
    (hFlows : ∀ s θ : ℝ, ∀ x ∈ U, ΦT s (ΦZ θ x) = ΦZ θ (ΦT s x))
    (hΓ_bds : ∀ x ∈ U, a₀ ^ 2 ≤ Γ_DL x ∧ Γ_DL x ≤ 2 * a₀ ^ 2)
    (hΓ_ΦZ : ∀ θ : ℝ, ∀ x ∈ U, Γ_DL (ΦZ θ x) = Γ_DL x)
    (hΓ_nhek : ∀ q ∈ unitSphere2, Γ_DL (Ψ₀ 0 q) = a₀ ^ 2 * (1 + (q 2) ^ 2))
    (hΨ₀_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Ψ₀) (Ioo (-r₀) r₀ ×ˢ O_S2))
    (hΨ₀_U : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, Ψ₀ r q ∈ U)
    (hΨ₀_deriv : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2,
      HasDerivAt (fun s => Ψ₀ s q) (Γ_DL (Ψ₀ 0 q) • L₀ (Ψ₀ r q)) r)
    (hΨ₀_eq : ∀ θ : ℝ, ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, ΦZ θ (Ψ₀ r q) = Ψ₀ r (rotZ3 θ q))
    (hrot_O : ∀ θ : ℝ, MapsTo (rotZ3 θ) O_S2 O_S2)
    (k : Fin 3) (σ_s : Bool) (ψ : ℝ) {r_star : ℝ} (hr_ne : r_star ≠ 0) (hr_le : |r_star| ≤ r₀ / 2)
    (m : ℕ) (a b : Fin 4) :
    let Ξ := collarBoostDilation4 ΦT ΦZ Ψ₀ Ω_rot k σ_s ψ r_star
    ∀ z ∈ dilationBox4,
      let q := sphereGraphChart k σ_s (z 2) (z 3)
      let r := r_star * z 1
      let θ := ψ - Ω_rot * r_star⁻¹ * z 0
      iterPderiv4 (List.replicate m 0) (fun w => pullbackSym2_4 Ξ g w a b) z =
        (-Ω_rot * r_star⁻¹) ^ m *
          ((sphereGraphAdapterMat4 a₀ k σ_s z).transpose *
            (boostFrameMat4 T Z L₀ Ω_rot Ψ₀ r q).transpose *
            pullbackSym2_4 (ΦZ θ) (iterLieMetric4 m Z g) (Ψ₀ r q) *
            boostFrameMat4 T Z L₀ Ω_rot Ψ₀ r q *
            sphereGraphAdapterMat4 a₀ k σ_s z) a b := by
  intro Ξ
  have hJac := (jacobianMat4_and_pullbackVec4_collarBoostDilation4_eq (Ω_rot := Ω_rot)
    hOpenU hOpen_O hS2_O ha₀ hr₀
    hL₀_sm hL₀_T hΦT_sm hΦT_U hΦT_zero hΦT_add hΦT_gen
    hΦZ_sm hΦZ_U hΦZ_zero hΦZ_add hΦZ_gen hFlows hΓ_bds hΓ_ΦZ hΓ_nhek
    hΨ₀_sm hΨ₀_U hΨ₀_deriv hΨ₀_eq hrot_O k σ_s ψ hr_ne hr_le).1
  have hΞ_sm := contDiffOn_collarBoostDilation4 (Ω_rot := Ω_rot) hS2_O hr₀
    hΦT_sm hΦZ_sm hΦZ_U hΨ₀_sm hΨ₀_U k σ_s ψ hr_le
  have hΞ_maps := mapsTo_collarBoostDilation4 (Ω_rot := Ω_rot) hS2_O hr₀
    hΦT_U hΦZ_U hΨ₀_U k σ_s ψ hr_le
  have hg_pb_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun w => pullbackSym2_4 Ξ g w a b) dilationBox4 := by
    have hJ_sm := contDiffOn_jacobianMat4 isOpen_dilationBox4 hΞ_sm
    have hfn : (fun w => pullbackSym2_4 Ξ g w a b) = fun w =>
        ∑ μ : Fin 4, ∑ ν : Fin 4, jacobianMat4 Ξ w μ a * g (Ξ w) μ ν * jacobianMat4 Ξ w ν b := by
      ext w; change ((jacobianMat4 Ξ w).transpose * g (Ξ w) * jacobianMat4 Ξ w) a b = _
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]; ring
    rw [hfn]
    exact ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
      ((hJ_sm μ a).mul ((hg_sm μ ν).comp hΞ_sm hΞ_maps)).mul (hJ_sm ν b)
  have hT_pb := pullbackSym2_4_eq_of_isKillingField4 hOpenU hΦT_sm hΦT_U hΦT_zero hΦT_add hΦT_gen
    (fun μ ν => (hg_sm μ ν).differentiableOn (by simp)) hT_kill
  induction m with
  | zero =>
      intro z hz
      simp only [List.replicate, iterPderiv4_nil, pow_zero, one_mul, iterLieMetric4_zero]
      set q := sphereGraphChart k σ_s (z 2) (z 3)
      set r := r_star * z 1
      set s := r_star⁻¹ * z 0
      set θ := ψ - Ω_rot * r_star⁻¹ * z 0
      set p₀ := Ψ₀ r q
      set p₁ := ΦZ θ p₀
      have hq_O : q ∈ O_S2 :=
        hS2_O (sphereGraphChart_mem_unitSphere2 k σ_s (by linarith [hz.2.2]))
      have hr_ioo : r ∈ Ioo (-r₀) r₀ := collarBoostDilation4_rad_mem hr₀ hr_le hz
      have hp₁_U : p₁ ∈ U := hΦZ_U θ (hΨ₀_U r hr_ioo q hq_O)
      have hj := hJac z hz
      dsimp only at hj
      have hmat : pullbackSym2_4 Ξ g z =
          (sphereGraphAdapterMat4 a₀ k σ_s z).transpose *
            (boostFrameMat4 T Z L₀ Ω_rot Ψ₀ r q).transpose *
            pullbackSym2_4 (ΦZ θ) g p₀ *
            boostFrameMat4 T Z L₀ Ω_rot Ψ₀ r q *
            sphereGraphAdapterMat4 a₀ k σ_s z := by
        unfold pullbackSym2_4
        change (jacobianMat4 Ξ z).transpose * g (ΦT s p₁) * jacobianMat4 Ξ z = _
        rw [hj]
        have hT_eq : (jacobianMat4 (ΦT s) p₁).transpose * g (ΦT s p₁) * jacobianMat4 (ΦT s) p₁ =
            g p₁ := hT_pb s p₁ hp₁_U
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        -- Reassociate around (jacobianMat4 (ΦT s) p₁)ᵀ * g (ΦT s p₁) * jacobianMat4 (ΦT s) p₁
        have hre :
            (sphereGraphAdapterMat4 a₀ k σ_s z).transpose *
              ((boostFrameMat4 T Z L₀ Ω_rot Ψ₀ r q).transpose *
                ((jacobianMat4 (ΦZ θ) p₀).transpose *
                  ((jacobianMat4 (ΦT s) p₁).transpose *
                    (g (ΦT s p₁) *
                      (jacobianMat4 (ΦT s) p₁ *
                        (jacobianMat4 (ΦZ θ) p₀ *
                          (boostFrameMat4 T Z L₀ Ω_rot Ψ₀ r q *
                            sphereGraphAdapterMat4 a₀ k σ_s z))))))) =
            (sphereGraphAdapterMat4 a₀ k σ_s z).transpose *
              ((boostFrameMat4 T Z L₀ Ω_rot Ψ₀ r q).transpose *
                ((jacobianMat4 (ΦZ θ) p₀).transpose *
                  (((jacobianMat4 (ΦT s) p₁).transpose * g (ΦT s p₁) * jacobianMat4 (ΦT s) p₁) *
                    (jacobianMat4 (ΦZ θ) p₀ *
                      (boostFrameMat4 T Z L₀ Ω_rot Ψ₀ r q *
                        sphereGraphAdapterMat4 a₀ k σ_s z))))) := by
          simp only [Matrix.mul_assoc]
        rw [hre, hT_eq]
      rw [hmat]
  | succ m ih =>
      intro z hz
      simp only [List.replicate_succ, iterPderiv4_cons]
      have hgm_d : DifferentiableAt ℝ
          (iterPderiv4 (List.replicate m 0) (fun w => pullbackSym2_4 Ξ g w a b)) z :=
        ((contDiffOn_iterPderiv4 isOpen_dilationBox4 hg_pb_sm (List.replicate m 0)).contDiffAt
          (isOpen_dilationBox4.mem_nhds hz)).differentiableAt (by simp)
      refine pderiv4_eq_of_hasDerivAt_line 0 hgm_d ?_
      set q := sphereGraphChart k σ_s (z 2) (z 3)
      set r := r_star * z 1
      set θ := ψ - Ω_rot * r_star⁻¹ * z 0
      set p₀ := Ψ₀ r q
      let MD := boostFrameMat4 T Z L₀ Ω_rot Ψ₀ r q * sphereGraphAdapterMat4 a₀ k σ_s z
      have hq_O : q ∈ O_S2 :=
        hS2_O (sphereGraphChart_mem_unitSphere2 k σ_s (by linarith [hz.2.2]))
      have hr_ioo : r ∈ Ioo (-r₀) r₀ := collarBoostDilation4_rad_mem hr₀ hr_le hz
      have hp₀_U : p₀ ∈ U := hΨ₀_U r hr_ioo q hq_O
      have hSm_sm := contDiffOn_iterLieMetric4 hOpenU hZ_sm hg_sm m
      -- Along t ↦ z + t • basisVec4 0 near t = 0, z + t • e₀ ∈ dilationBox4 and (1, 2, 3) coords are constant!
      have hev_t : (fun t : ℝ => iterPderiv4 (List.replicate m 0)
            (fun w => pullbackSym2_4 Ξ g w a b) (z + t • basisVec4 0)) =ᶠ[nhds 0]
          (fun t : ℝ => (-Ω_rot * r_star⁻¹) ^ m *
            ∑ μ : Fin 4, ∑ ν : Fin 4, MD μ a *
              pullbackSym2_4 (ΦZ (θ - Ω_rot * r_star⁻¹ * t)) (iterLieMetric4 m Z g) p₀ μ ν *
              MD ν b) := by
        have hcont_line : Continuous (fun t : ℝ => z + t • basisVec4 0) :=
          continuous_const.add (continuous_id.smul continuous_const)
        have hnhds : ∀ᶠ t : ℝ in nhds 0, z + t • basisVec4 0 ∈ dilationBox4 := by
          have h0_in : (fun t : ℝ => z + t • basisVec4 0) 0 ∈ dilationBox4 := by simp [hz]
          exact hcont_line.continuousAt.preimage_mem_nhds (isOpen_dilationBox4.mem_nhds h0_in)
        filter_upwards [hnhds] with t ht
        rw [ih (z + t • basisVec4 0) ht]
        have hc0 : (z + t • basisVec4 0) 0 = z 0 + t := by simp [basisVec4, EuclideanSpace.single]
        have hc1 : (z + t • basisVec4 0) 1 = z 1 := by simp [basisVec4, EuclideanSpace.single]
        have hc2 : (z + t • basisVec4 0) 2 = z 2 := by simp [basisVec4, EuclideanSpace.single]
        have hc3 : (z + t • basisVec4 0) 3 = z 3 := by simp [basisVec4, EuclideanSpace.single]
        have hD_t : sphereGraphAdapterMat4 a₀ k σ_s (z + t • basisVec4 0) =
            sphereGraphAdapterMat4 a₀ k σ_s z := by
          ext i j; dsimp only [sphereGraphAdapterMat4]; rw [hc1, hc2, hc3]
        have hθ_t : ψ - Ω_rot * r_star⁻¹ * (z 0 + t) = θ - Ω_rot * r_star⁻¹ * t := by
          dsimp [θ]; ring
        dsimp only
        rw [hc0, hc1, hc2, hc3, hD_t, hθ_t]
        congr 1
        dsimp only [MD, q, r, p₀]
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]
        ring
      have haff : HasDerivAt (fun t : ℝ => θ - Ω_rot * r_star⁻¹ * t) (-Ω_rot * r_star⁻¹) 0 := by
        have h0 := ((hasDerivAt_id (0 : ℝ)).const_mul (Ω_rot * r_star⁻¹)).const_sub θ
        have hd_eq : -(Ω_rot * r_star⁻¹ * 1) = -Ω_rot * r_star⁻¹ := by ring
        rwa [hd_eq] at h0
      have hterm_d : ∀ μ ν : Fin 4,
          HasDerivAt (fun t : ℝ => pullbackSym2_4 (ΦZ (θ - Ω_rot * r_star⁻¹ * t))
            (iterLieMetric4 m Z g) p₀ μ ν)
            ((-Ω_rot * r_star⁻¹) * pullbackSym2_4 (ΦZ θ)
              (iterLieMetric4 (m + 1) Z g) p₀ μ ν) 0 := by
        intro μ ν
        have hfl := hasDerivAt_pullbackSym2_4_flow hOpenU hΦZ_sm hΦZ_U hΦZ_zero hΦZ_add hΦZ_gen
          hSm_sm hp₀_U (θ - Ω_rot * r_star⁻¹ * 0) μ ν
        have hc := hfl.comp (0 : ℝ) haff
        change HasDerivAt
            (fun t : ℝ => pullbackSym2_4 (ΦZ (θ - Ω_rot * r_star⁻¹ * t))
              (iterLieMetric4 m Z g) p₀ μ ν)
            (pullbackSym2_4 (ΦZ (θ - Ω_rot * r_star⁻¹ * 0))
              (iterLieMetric4 (m + 1) Z g) p₀ μ ν * (-Ω_rot * r_star⁻¹)) 0 at hc
        rw [mul_zero, sub_zero, mul_comm _ (-Ω_rot * r_star⁻¹)] at hc
        exact hc
      have hsum_inner : ∀ μ : Fin 4,
          HasDerivAt (fun t : ℝ => ∑ ν : Fin 4, MD μ a *
              pullbackSym2_4 (ΦZ (θ - Ω_rot * r_star⁻¹ * t)) (iterLieMetric4 m Z g) p₀ μ ν *
              MD ν b)
            (∑ ν : Fin 4, MD μ a *
              ((-Ω_rot * r_star⁻¹) * pullbackSym2_4 (ΦZ θ) (iterLieMetric4 (m + 1) Z g) p₀ μ ν) *
              MD ν b) 0 := by
        intro μ
        have h1 := HasDerivAt.sum (u := (univ : Finset (Fin 4))) fun ν _ =>
          ((hterm_d μ ν).const_mul (MD μ a)).mul_const (MD ν b)
        have hfn : (∑ ν ∈ (univ : Finset (Fin 4)), fun t : ℝ => MD μ a *
            pullbackSym2_4 (ΦZ (θ - Ω_rot * r_star⁻¹ * t)) (iterLieMetric4 m Z g) p₀ μ ν *
            MD ν b) =
            fun t : ℝ => ∑ ν : Fin 4, MD μ a *
              pullbackSym2_4 (ΦZ (θ - Ω_rot * r_star⁻¹ * t)) (iterLieMetric4 m Z g) p₀ μ ν *
              MD ν b := by ext t; simp [Finset.sum_apply]
        rwa [hfn] at h1
      have hsum_outer :
          HasDerivAt (fun t : ℝ => ∑ μ : Fin 4, ∑ ν : Fin 4, MD μ a *
              pullbackSym2_4 (ΦZ (θ - Ω_rot * r_star⁻¹ * t)) (iterLieMetric4 m Z g) p₀ μ ν *
              MD ν b)
            (∑ μ : Fin 4, ∑ ν : Fin 4, MD μ a *
              ((-Ω_rot * r_star⁻¹) * pullbackSym2_4 (ΦZ θ) (iterLieMetric4 (m + 1) Z g) p₀ μ ν) *
              MD ν b) 0 := by
        have h2 := HasDerivAt.sum (u := (univ : Finset (Fin 4))) fun μ _ => hsum_inner μ
        have hfn : (∑ μ ∈ (univ : Finset (Fin 4)), fun t : ℝ => ∑ ν : Fin 4, MD μ a *
            pullbackSym2_4 (ΦZ (θ - Ω_rot * r_star⁻¹ * t)) (iterLieMetric4 m Z g) p₀ μ ν *
            MD ν b) =
            fun t : ℝ => ∑ μ : Fin 4, ∑ ν : Fin 4, MD μ a *
              pullbackSym2_4 (ΦZ (θ - Ω_rot * r_star⁻¹ * t)) (iterLieMetric4 m Z g) p₀ μ ν *
              MD ν b := by ext t; simp [Finset.sum_apply]
        rwa [hfn] at h2
      have hsum_d := hsum_outer.const_mul ((-Ω_rot * r_star⁻¹) ^ m)
      have hval_eq :
          (-Ω_rot * r_star⁻¹) ^ m *
            (∑ μ : Fin 4, ∑ ν : Fin 4, MD μ a *
              ((-Ω_rot * r_star⁻¹) * pullbackSym2_4 (ΦZ θ) (iterLieMetric4 (m + 1) Z g) p₀ μ ν) *
              MD ν b) =
          (-Ω_rot * r_star⁻¹) ^ (m + 1) *
            ((sphereGraphAdapterMat4 a₀ k σ_s z).transpose *
              (boostFrameMat4 T Z L₀ Ω_rot Ψ₀ r q).transpose *
              pullbackSym2_4 (ΦZ θ) (iterLieMetric4 (m + 1) Z g) p₀ *
              boostFrameMat4 T Z L₀ Ω_rot Ψ₀ r q *
              sphereGraphAdapterMat4 a₀ k σ_s z) a b := by
        dsimp only [MD]
        rw [pow_succ]
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]
        ring
      rw [hval_eq] at hsum_d
      exact hsum_d.congr_of_eventuallyEq hev_t

/-- Two `C^∞` functions on `dilationBox4` that agree on the `{w 0 = 0}` hyperplane have identical
`iterPderiv4 β` derivatives along `{w 0 = 0}` for every multi-index `β` with `0 ∉ β`. -/
lemma iterPderiv4_congr_z0_zero (β : List (Fin 4)) (hβ : ∀ c ∈ β, c ≠ 0)
    {F₁ F₂ : Vec4 → ℝ}
    (hF₁ : ContDiffOn ℝ (⊤ : ℕ∞) F₁ dilationBox4)
    (hF₂ : ContDiffOn ℝ (⊤ : ℕ∞) F₂ dilationBox4)
    (heq : ∀ w ∈ dilationBox4, w 0 = 0 → F₁ w = F₂ w) :
    ∀ w ∈ dilationBox4, w 0 = 0 → iterPderiv4 β F₁ w = iterPderiv4 β F₂ w := by
  induction β with
  | nil => exact fun w hw hw0 => heq w hw hw0
  | cons a γ ih =>
      intro w hw hw0
      have ha0 : a ≠ 0 := hβ a List.mem_cons_self
      have hγ0 : ∀ c ∈ γ, c ≠ 0 := fun c hc => hβ c (List.mem_cons_of_mem _ hc)
      have hd₁ : DifferentiableAt ℝ (iterPderiv4 γ F₁) w :=
        ((contDiffOn_iterPderiv4 isOpen_dilationBox4 hF₁ γ).contDiffAt
          (isOpen_dilationBox4.mem_nhds hw)).differentiableAt (by simp)
      have hd₂ : DifferentiableAt ℝ (iterPderiv4 γ F₂) w :=
        ((contDiffOn_iterPderiv4 isOpen_dilationBox4 hF₂ γ).contDiffAt
          (isOpen_dilationBox4.mem_nhds hw)).differentiableAt (by simp)
      have hγ_line : HasDerivAt (fun t : ℝ => w + t • basisVec4 a) (basisVec4 a) 0 := by
        have h0 := ((hasDerivAt_id (0 : ℝ)).smul_const (basisVec4 a)).const_add w
        rwa [one_smul] at h0
      have hd₂' : HasFDerivAt (iterPderiv4 γ F₂) (fderiv ℝ (iterPderiv4 γ F₂) w)
          (w + (0 : ℝ) • basisVec4 a) := by
        simpa using hd₂.hasFDerivAt
      have hl₂ : HasDerivAt (fun t : ℝ => iterPderiv4 γ F₂ (w + t • basisVec4 a))
          (pderiv4 a (iterPderiv4 γ F₂) w) 0 := hd₂'.comp_hasDerivAt 0 hγ_line
      have hev : (fun t : ℝ => iterPderiv4 γ F₁ (w + t • basisVec4 a)) =ᶠ[nhds 0]
          fun t : ℝ => iterPderiv4 γ F₂ (w + t • basisVec4 a) := by
        have hcont_line : Continuous (fun t : ℝ => w + t • basisVec4 a) :=
          continuous_const.add (continuous_id.smul continuous_const)
        have h0_in : (fun t : ℝ => w + t • basisVec4 a) 0 ∈ dilationBox4 := by simp [hw]
        filter_upwards [hcont_line.continuousAt.preimage_mem_nhds
          (isOpen_dilationBox4.mem_nhds h0_in)] with t ht
        have ht0 : (w + t • basisVec4 a) 0 = 0 := by
          fin_cases a
          · exact False.elim (ha0 rfl)
          · simp [hw0, basisVec4, EuclideanSpace.single]
          · simp [hw0, basisVec4, EuclideanSpace.single]
          · simp [hw0, basisVec4, EuclideanSpace.single]
        exact ih hγ0 _ ht ht0
      simp only [iterPderiv4_cons]
      exact pderiv4_eq_of_hasDerivAt_line a hd₁ (hl₂.congr_of_eventuallyEq hev)

private def toTanOpt4 : Fin 4 → Option (Fin 3)
  | ⟨0, _⟩ => some 0
  | ⟨1, _⟩ => some 1
  | ⟨2, _⟩ => some 2
  | ⟨3, _⟩ => none

private def mkH0Entry {α : Type*}
    (B_ij : Fin 3 → Fin 3 → α → ℝ) (B_i3 : Fin 3 → α → ℝ) (B_33 : α → ℝ)
    (c d : Fin 4) : α → ℝ :=
  match toTanOpt4 c, toTanOpt4 d with
  | some i, some j => B_ij i j
  | some i, none => B_i3 i
  | none, some j => B_i3 j
  | none, none => B_33

private lemma mkH0Entry_contDiffOn
    {B_ij : Fin 3 → Fin 3 → ℝ × Vec3 → ℝ}
    {B_i3 : Fin 3 → ℝ × Vec3 → ℝ} {B_33 : ℝ × Vec3 → ℝ} {S : Set (ℝ × Vec3)}
    (hij : ∀ i j : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (B_ij i j) S)
    (hi3 : ∀ i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (B_i3 i) S)
    (h33 : ContDiffOn ℝ (⊤ : ℕ∞) B_33 S) (c d : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (mkH0Entry B_ij B_i3 B_33 c d) S := by
  fin_cases c <;> fin_cases d <;> dsimp only [mkH0Entry, toTanOpt4]
  · exact hij 0 0
  · exact hij 0 1
  · exact hij 0 2
  · exact hi3 0
  · exact hij 1 0
  · exact hij 1 1
  · exact hij 1 2
  · exact hi3 1
  · exact hij 2 0
  · exact hij 2 1
  · exact hij 2 2
  · exact hi3 2
  · exact hi3 0
  · exact hi3 1
  · exact hi3 2
  · exact h33

private lemma mkH0Entry_eq {α : Type*}
    {B_ij : Fin 3 → Fin 3 → α → ℝ} {B_i3 : Fin 3 → α → ℝ} {B_33 : α → ℝ}
    {F : Fin 4 → Fin 4 → ℝ} {p : α}
    (hij : ∀ i j : Fin 3, F i.castSucc j.castSucc = B_ij i j p)
    (hi3 : ∀ i : Fin 3, F i.castSucc 3 = B_i3 i p)
    (h3j : ∀ j : Fin 3, F 3 j.castSucc = B_i3 j p)
    (h33 : F 3 3 = B_33 p) (c d : Fin 4) :
    F c d = mkH0Entry B_ij B_i3 B_33 c d p := by
  fin_cases c <;> fin_cases d <;> dsimp only [mkH0Entry, toTanOpt4]
  · exact hij 0 0
  · exact hij 0 1
  · exact hij 0 2
  · exact hi3 0
  · exact hij 1 0
  · exact hij 1 1
  · exact hij 1 2
  · exact hi3 1
  · exact hij 2 0
  · exact hij 2 1
  · exact hij 2 2
  · exact hi3 2
  · exact h3j 0
  · exact h3j 1
  · exact h3j 2
  · exact h33

/-- Smooth Hadamard-desingularized `C^∞` extension `H0_entry` of the boosted `m = 0` frame metric
`(boostFrameMat4 r q')ᵀ * g (Ψ₀ r q') * boostFrameMat4 r q'` across `{r = 0}` on
`Ioo (-((r_reg / 3) / 3)) ((r_reg / 3) / 3) ×ˢ O_reg`. -/
lemma exists_smooth_boosted_m0_metric_on_shell
    {U H : Set Vec4} (hOpenU : IsOpen U)
    {g : Sym2Field4} {T Z L₀ : VecField4} {ΦT ΦZ : ℝ → Vec4 → Vec4}
    {r_aff r_fn Γ_DL : Vec4 → ℝ} {Ψ₀ : ℝ → Vec3 → Vec4}
    {O_S2 O_reg : Set Vec3} (hOpen_S2 : IsOpen O_S2) (hOpen_O : IsOpen O_reg)
    (hO_sub : O_reg ⊆ O_S2) (hS2_O : unitSphere2 ⊆ O_reg)
    {Ω_rot r₀ r_reg : ℝ}
    (hr₀ : 0 < r₀) (hr_reg : 0 < r_reg) (hr_lt : r_reg ≤ r₀)
    (hg_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) U)
    (hSymmU : ∀ x ∈ U, (g x).IsSymm)
    (hdetU : ∀ x ∈ U, (g x).det ≠ 0)
    (hT_sm : ContDiffOn ℝ (⊤ : ℕ∞) T U)
    (hZ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Z U)
    (hL₀_sm : ContDiffOn ℝ (⊤ : ℕ∞) L₀ U)
    (hrf_sm : ContDiffOn ℝ (⊤ : ℕ∞) r_fn U)
    (hH_ra : H = {x ∈ U | r_aff x = 0})
    (hra_ΦT : ∀ s : ℝ, ∀ x ∈ U, r_aff (ΦT s x) = r_aff x)
    (hra_ΦZ : ∀ θ : ℝ, ∀ x ∈ U, r_aff (ΦZ θ x) = r_aff x)
    (hΦT_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry ΦT) ((Set.univ : Set ℝ) ×ˢ U))
    (hΦT_U : ∀ s : ℝ, MapsTo (ΦT s) U U)
    (hΦT_zero : ∀ x ∈ U, ΦT 0 x = x)
    (hΦT_gen : ∀ x ∈ U, ∀ σ : Fin 4, HasDerivAt (fun s => ΦT s x σ) (T x σ) 0)
    (hΦZ_U : ∀ θ : ℝ, MapsTo (ΦZ θ) U U)
    (hΦZ_zero : ∀ x ∈ U, ΦZ 0 x = x)
    (hΦZ_gen : ∀ x ∈ U, ∀ σ : Fin 4, HasDerivAt (fun θ => ΦZ θ x σ) (Z x σ) 0)
    (hL₀_Z : ∀ x ∈ U, lieBracket4 L₀ Z x = 0)
    (hL₀_T : ∀ x ∈ U, lieBracket4 L₀ T x = 0)
    (hKL₀_H : ∀ x ∈ H, bilinForm4 (g x) (T x - Ω_rot • Z x) (L₀ x) = 1)
    (hK_null : ∀ x ∈ H, quadForm4 (g x) (T x - Ω_rot • Z x) = 0)
    (hK_geod : ∀ x ∈ H, covDerivVec4 g (fun z => T z - Ω_rot • Z z) (fun z => T z - Ω_rot • Z z) x = 0)
    (hK_norm : ∀ x ∈ H, ∃ α : ℝ, α ≠ 0 ∧
      ∀ ν : Fin 4, (∑ μ : Fin 4, g x μ ν * (T x - Ω_rot • Z x) μ) = α * pderiv4 ν r_fn x)
    (hΨ₀_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Ψ₀) (Ioo (-r₀) r₀ ×ˢ O_S2))
    (hΨ₀_U : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, Ψ₀ r q ∈ U)
    (hΨ₀_H : ∀ q ∈ O_S2, Ψ₀ 0 q ∈ H)
    (hΨ₀_rf : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, r_fn (Ψ₀ r q) = r)
    (hΨ₀_deriv : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2,
      HasDerivAt (fun s => Ψ₀ s q) (Γ_DL (Ψ₀ 0 q) • L₀ (Ψ₀ r q)) r)
    (hM_sm_reg : ∀ μ a : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × Vec3 => collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ p.1 p.2 μ a)
      (Ioo (-r_reg) r_reg ×ˢ O_reg)) :
    ∃ H0_entry : Fin 4 → Fin 4 → ℝ × Vec3 → ℝ,
      (∀ c d : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (H0_entry c d)
        (Ioo (-((r_reg / 3) / 3)) ((r_reg / 3) / 3) ×ˢ O_reg)) ∧
      (∀ r ∈ Ioo (-((r_reg / 3) / 3)) ((r_reg / 3) / 3), r ≠ 0 →
        ∀ q' ∈ unitSphere2, ∀ c d : Fin 4,
          ((boostFrameMat4 T Z L₀ Ω_rot Ψ₀ r q').transpose * g (Ψ₀ r q') *
            boostFrameMat4 T Z L₀ Ω_rot Ψ₀ r q') c d = H0_entry c d (r, q')) := by
  let K_gen : VecField4 := collarHorizonGen4 T Z Ω_rot
  have hKc_sm : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => K_gen x μ) U := fun μ =>
    (contDiffOn_const (c := EuclideanSpace.proj (𝕜 := ℝ) μ)).clm_apply
      (hT_sm.sub ((contDiffOn_const (c := Ω_rot)).smul hZ_sm))
  have hL₀c_sm : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => L₀ x μ) U := fun μ =>
    (contDiffOn_const (c := EuclideanSpace.proj (𝕜 := ℝ) μ)).clm_apply hL₀_sm
  let W_tan : Fin 3 → ℝ × Vec3 → Vec4 := fun i p =>
    collarRegVec4 T Z L₀ Ω_rot Ψ₀ i.castSucc p.1 p.2 +
      ((p.1 - 1) * p.2 i) • L₀ (Ψ₀ p.1 p.2)
  have hWtan_eq : ∀ (i : Fin 3) (p : ℝ × Vec3),
      W_tan i p = collarTanVec4 Ψ₀ i p.1 p.2 + (p.1 * p.2 i) • L₀ (Ψ₀ p.1 p.2) := by
    intro i p
    dsimp only [W_tan]
    fin_cases i <;>
      (ext μ; simp [collarRegVec4, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring)
  have hI_reg_S2 : Ioo (-r_reg) r_reg ×ˢ O_reg ⊆ Ioo (-r₀) r₀ ×ˢ O_S2 :=
    Set.prod_mono (fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩) hO_sub
  have hWtan_sm : ∀ (i : Fin 3) (μ : Fin 4),
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p => W_tan i p μ) (Ioo (-r_reg) r_reg ×ˢ O_reg) := by
    intro i μ
    have h1 : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : ℝ × Vec3 => collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ p.1 p.2 μ i.castSucc)
        (Ioo (-r_reg) r_reg ×ˢ O_reg) := hM_sm_reg μ i.castSucc
    have h2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => (p.1 - 1) * p.2 i)
        (Ioo (-r_reg) r_reg ×ˢ O_reg) :=
      (contDiff_fst.sub contDiff_const).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd) |>.contDiffOn
    have h3 : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => L₀ (Function.uncurry Ψ₀ p) μ)
        (Ioo (-r_reg) r_reg ×ˢ O_reg) :=
      (hL₀c_sm μ).comp (hΨ₀_sm.mono hI_reg_S2) fun p hp =>
        hΨ₀_U p.1 (hI_reg_S2 hp).1 p.2 (hI_reg_S2 hp).2
    exact h1.add (h2.mul h3)
  let F_K_tan : Fin 3 → ℝ × Vec3 → ℝ := fun i p =>
    bilinForm4 (g (Ψ₀ p.1 p.2)) (collarTanVec4 Ψ₀ i p.1 p.2) (K_gen (Ψ₀ p.1 p.2))
  have hFKtan_sm : ∀ i : Fin 3,
      ContDiffOn ℝ (⊤ : ℕ∞) (F_K_tan i) (Ioo (-r_reg) r_reg ×ˢ O_reg) := by
    intro i
    have hqi_reg : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => p.2 i)
        (Ioo (-r_reg) r_reg ×ˢ O_reg) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd).contDiffOn
    have htan_c : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : ℝ × Vec3 => collarTanVec4 Ψ₀ i p.1 p.2 μ) (Ioo (-r_reg) r_reg ×ˢ O_reg) := by
      intro μ
      have hfn : (fun p : ℝ × Vec3 => collarTanVec4 Ψ₀ i p.1 p.2 μ) = fun p =>
          collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ p.1 p.2 μ i.castSucc -
            p.2 i * L₀ (Function.uncurry Ψ₀ p) μ := by
        ext p
        have hreg : collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ p.1 p.2 μ i.castSucc =
            collarTanVec4 Ψ₀ i p.1 p.2 μ + p.2 i * L₀ (Ψ₀ p.1 p.2) μ := by
          fin_cases i <;> simp [collarRegFrameMat4, collarRegVec4]
        dsimp only [Function.uncurry]; linarith
      rw [hfn]
      exact (hM_sm_reg μ i.castSucc).sub
        (hqi_reg.mul ((hL₀c_sm μ).comp (hΨ₀_sm.mono hI_reg_S2) fun p hp =>
          hΨ₀_U p.1 (hI_reg_S2 hp).1 p.2 (hI_reg_S2 hp).2))
    exact ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
      (((hg_sm μ ν).comp (hΨ₀_sm.mono hI_reg_S2) fun p hp =>
          hΨ₀_U p.1 (hI_reg_S2 hp).1 p.2 (hI_reg_S2 hp).2).mul (htan_c μ)).mul
        ((hKc_sm ν).comp (hΨ₀_sm.mono hI_reg_S2) fun p hp =>
          hΨ₀_U p.1 (hI_reg_S2 hp).1 p.2 (hI_reg_S2 hp).2)
  have hFKtan_zero : ∀ (i : Fin 3), ∀ q' ∈ O_reg, F_K_tan i (0, q') = 0 := by
    intro i q' hq'
    have h0_ioo : (0 : ℝ) ∈ Ioo (-r₀) r₀ := ⟨by linarith, hr₀⟩
    dsimp only [F_K_tan, K_gen, collarTanVec4]
    rw [bilinForm4_symm (hSymmU _ (hΨ₀_U 0 h0_ioo q' (hO_sub hq')))]
    exact horizon_gen_orth_psi0 hOpenU hOpen_S2 hr₀ hrf_sm hΨ₀_sm hΨ₀_U hΨ₀_H hΨ₀_rf hK_norm
      (hO_sub hq') _
  let F_KK : ℝ × Vec3 → ℝ := fun p => quadForm4 (g (Ψ₀ p.1 p.2)) (K_gen (Ψ₀ p.1 p.2))
  rcases horizon_collarHorizonGen4_norm_and_deriv_zero hOpenU hOpen_S2 hr₀ hg_sm hSymmU hdetU
      hT_sm hZ_sm hL₀_sm hH_ra hra_ΦT hra_ΦZ hΦT_U hΦT_sm hΦT_zero hΦT_gen
      hΦZ_U hΦZ_zero hΦZ_gen hKL₀_H hL₀_Z hL₀_T hK_null hK_geod
      hΨ₀_sm hΨ₀_U hΨ₀_H hΨ₀_deriv with
    ⟨hFKK_sm_S2, hFKK_0, hFKK_d0⟩
  have hFKK_sm : ContDiffOn ℝ (⊤ : ℕ∞) F_KK (Ioo (-r_reg) r_reg ×ˢ O_reg) :=
    hFKK_sm_S2.mono hI_reg_S2
  have hQ_tan := fun i : Fin 3 => hadamardQuotR_properties hr_reg hOpen_O (hFKtan_sm i)
  have hQ1_KK := hadamardQuotR_properties hr_reg hOpen_O hFKK_sm
  have hr3_pos : 0 < r_reg / 3 := by positivity
  have hQ2_KK := hadamardQuotR_properties hr3_pos hOpen_O hQ1_KK.1
  let r₉ := (r_reg / 3) / 3
  have hI9_reg : Ioo (-r₉) r₉ ×ˢ O_reg ⊆ Ioo (-r_reg) r_reg ×ˢ O_reg :=
    Set.prod_mono (fun r hr => ⟨by dsimp [r₉] at hr; linarith [hr.1],
      by dsimp [r₉] at hr; linarith [hr.2]⟩) Subset.rfl
  have hI9_3 : Ioo (-r₉) r₉ ×ˢ O_reg ⊆ Ioo (-(r_reg / 3)) (r_reg / 3) ×ˢ O_reg :=
    Set.prod_mono (fun r hr => ⟨by dsimp [r₉] at hr; linarith [hr.1],
      by dsimp [r₉] at hr; linarith [hr.2]⟩) Subset.rfl
  let B_ij : Fin 3 → Fin 3 → ℝ × Vec3 → ℝ :=
    fun i j p => bilinForm4 (g (Ψ₀ p.1 p.2)) (W_tan i p) (W_tan j p)
  let B_i3 : Fin 3 → ℝ × Vec3 → ℝ := fun i p =>
    hadamardQuotR (F_K_tan i) p +
      p.2 i * bilinForm4 (g (Ψ₀ p.1 p.2)) (L₀ (Ψ₀ p.1 p.2)) (K_gen (Ψ₀ p.1 p.2))
  let B_33 : ℝ × Vec3 → ℝ := hadamardQuotR (hadamardQuotR F_KK)
  let H0_entry : Fin 4 → Fin 4 → ℝ × Vec3 → ℝ := mkH0Entry B_ij B_i3 B_33
  have hg_p : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × Vec3 => g (Function.uncurry Ψ₀ p) μ ν) (Ioo (-r₉) r₉ ×ˢ O_reg) := fun μ ν =>
    (hg_sm μ ν).comp (hΨ₀_sm.mono (Subset.trans hI9_reg hI_reg_S2)) fun p hp =>
      hΨ₀_U p.1 (hI_reg_S2 (hI9_reg hp)).1 p.2 (hI_reg_S2 (hI9_reg hp)).2
  have hL_K_sm : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × Vec3 => bilinForm4 (g (Ψ₀ p.1 p.2)) (L₀ (Ψ₀ p.1 p.2)) (K_gen (Ψ₀ p.1 p.2)))
      (Ioo (-r₉) r₉ ×ˢ O_reg) :=
    ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
      ((hg_p μ ν).mul ((hL₀c_sm μ).comp (hΨ₀_sm.mono (Subset.trans hI9_reg hI_reg_S2)) fun p hp =>
          hΨ₀_U p.1 (hI_reg_S2 (hI9_reg hp)).1 p.2 (hI_reg_S2 (hI9_reg hp)).2)).mul
        ((hKc_sm ν).comp (hΨ₀_sm.mono (Subset.trans hI9_reg hI_reg_S2)) fun p hp =>
          hΨ₀_U p.1 (hI_reg_S2 (hI9_reg hp)).1 p.2 (hI_reg_S2 (hI9_reg hp)).2)
  have hsm_ij : ∀ i j : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × Vec3 => bilinForm4 (g (Ψ₀ p.1 p.2)) (W_tan i p) (W_tan j p))
      (Ioo (-r₉) r₉ ×ˢ O_reg) := fun i j =>
    ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
      ((hg_p μ ν).mul ((hWtan_sm i μ).mono hI9_reg)).mul ((hWtan_sm j ν).mono hI9_reg)
  have hsm_i3 : ∀ i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × Vec3 => hadamardQuotR (F_K_tan i) p +
        p.2 i * bilinForm4 (g (Ψ₀ p.1 p.2)) (L₀ (Ψ₀ p.1 p.2)) (K_gen (Ψ₀ p.1 p.2)))
      (Ioo (-r₉) r₉ ×ˢ O_reg) := fun i => by
    have hqi : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => p.2 i) (Ioo (-r₉) r₉ ×ˢ O_reg) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd).contDiffOn
    exact ((hQ_tan i).1.mono hI9_3).add (hqi.mul hL_K_sm)
  have hH0_sm : ∀ c d : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (H0_entry c d) (Ioo (-r₉) r₉ ×ˢ O_reg) :=
    fun c d => mkH0Entry_contDiffOn hsm_ij hsm_i3 hQ2_KK.1 c d
  refine ⟨H0_entry, hH0_sm, fun r hr hr0 q' hq' c d => ?_⟩
  have hq'_O : q' ∈ O_reg := hS2_O hq'
  have hq'_S2 : q' ∈ O_S2 := hO_sub hq'_O
  have hq'_sum : (q' 0) ^ 2 + (q' 1) ^ 2 + (q' 2) ^ 2 = 1 := unitSphere2_sq_sum hq'
  have hr_reg_mem : r ∈ Ioo (-r_reg) r_reg := ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hr3_mem : r ∈ Ioo (-(r_reg / 3)) (r_reg / 3) := ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hr0_mem : r ∈ Ioo (-r₀) r₀ := ⟨by linarith [hr_reg_mem.1], by linarith [hr_reg_mem.2]⟩
  have hgs : (g (Ψ₀ r q')).IsSymm := hSymmU _ (hΨ₀_U r hr0_mem q' hq'_S2)
  have hMF_col_lt : ∀ (i : Fin 3) (μ : Fin 4),
      boostFrameMat4 T Z L₀ Ω_rot Ψ₀ r q' μ i.castSucc = W_tan i (r, q') μ := by
    intro i μ
    have hW_reg : W_tan i (r, q') μ =
        collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ r q' μ i.castSucc +
          ((r - 1) * q' i) * L₀ (Ψ₀ r q') μ := rfl
    rw [hW_reg]
    unfold boostFrameMat4
    rw [Matrix.mul_apply, Fin.sum_univ_four]
    dsimp only [boostScaleMat4]
    rw [hq'_sum, div_one]
    have hrad := collarRegFrameMat4_mulVec_rad (T := T) (Z := Z) (L₀ := L₀)
      (Ω_rot := Ω_rot) (r := r) (Ψ₀ := Ψ₀) hq' μ
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      padVec3_4_zero, padVec3_4_one, padVec3_4_two, padVec3_4_three, mul_zero, add_zero] at hrad ⊢
    fin_cases i
    · simp; linear_combination ((r - 1) * q' 0) * hrad
    · simp; linear_combination ((r - 1) * q' 1) * hrad
    · simp; linear_combination ((r - 1) * q' 2) * hrad
  have hMF_col3 : ∀ μ : Fin 4,
      boostFrameMat4 T Z L₀ Ω_rot Ψ₀ r q' μ 3 = r⁻¹ * K_gen (Ψ₀ r q') μ := by
    intro μ
    unfold boostFrameMat4
    rw [Matrix.mul_apply, Fin.sum_univ_four]
    have hS3 : ∀ a : Fin 4, boostScaleMat4 r q' a 3 = if a = 3 then r⁻¹ else 0 := fun a => by
      fin_cases a <;> simp [boostScaleMat4]
    simp [hS3, collarRegFrameMat4, collarRegVec4, K_gen, mul_comm]
  have hlhs : ((boostFrameMat4 T Z L₀ Ω_rot Ψ₀ r q').transpose * g (Ψ₀ r q') *
      boostFrameMat4 T Z L₀ Ω_rot Ψ₀ r q') c d =
      ∑ μ : Fin 4, ∑ ν : Fin 4, g (Ψ₀ r q') μ ν *
        boostFrameMat4 T Z L₀ Ω_rot Ψ₀ r q' μ c *
        boostFrameMat4 T Z L₀ Ω_rot Ψ₀ r q' ν d := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]; ring
  rw [hlhs]
  have heq_ij : ∀ i j : Fin 3,
      ∑ μ : Fin 4, ∑ ν : Fin 4, g (Ψ₀ r q') μ ν *
        boostFrameMat4 T Z L₀ Ω_rot Ψ₀ r q' μ i.castSucc *
        boostFrameMat4 T Z L₀ Ω_rot Ψ₀ r q' ν j.castSucc =
      bilinForm4 (g (Ψ₀ r q')) (W_tan i (r, q')) (W_tan j (r, q')) := by
    intro i j; simp_rw [hMF_col_lt]; rfl
  have heq_i3 : ∀ i : Fin 3,
      ∑ μ : Fin 4, ∑ ν : Fin 4, g (Ψ₀ r q') μ ν *
        boostFrameMat4 T Z L₀ Ω_rot Ψ₀ r q' μ i.castSucc *
        boostFrameMat4 T Z L₀ Ω_rot Ψ₀ r q' ν 3 =
      hadamardQuotR (F_K_tan i) (r, q') +
        q' i * bilinForm4 (g (Ψ₀ r q')) (L₀ (Ψ₀ r q')) (K_gen (Ψ₀ r q')) := by
    intro i
    simp_rw [hMF_col_lt, hMF_col3, hWtan_eq]
    rw [(hQ_tan i).2.1 r hr_reg_mem q' hq'_O (hFKtan_zero i q' hq'_O) hr0]
    have hsplit :
        (∑ μ : Fin 4, ∑ ν : Fin 4, g (Ψ₀ r q') μ ν *
          (collarTanVec4 Ψ₀ i r q' + (r * q' i) • L₀ (Ψ₀ r q')) μ *
          (r⁻¹ * K_gen (Ψ₀ r q') ν)) =
        r⁻¹ * F_K_tan i (r, q') +
          (r * r⁻¹) * q' i * bilinForm4 (g (Ψ₀ r q')) (L₀ (Ψ₀ r q')) (K_gen (Ψ₀ r q')) := by
      dsimp only [F_K_tan]; unfold bilinForm4
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring
    rw [hsplit, mul_inv_cancel₀ hr0, one_mul, div_eq_inv_mul]
  have heq_3j : ∀ j : Fin 3,
      ∑ μ : Fin 4, ∑ ν : Fin 4, g (Ψ₀ r q') μ ν *
        boostFrameMat4 T Z L₀ Ω_rot Ψ₀ r q' μ 3 *
        boostFrameMat4 T Z L₀ Ω_rot Ψ₀ r q' ν j.castSucc =
      hadamardQuotR (F_K_tan j) (r, q') +
        q' j * bilinForm4 (g (Ψ₀ r q')) (L₀ (Ψ₀ r q')) (K_gen (Ψ₀ r q')) := by
    intro j
    have hsym_sum :
        (∑ μ : Fin 4, ∑ ν : Fin 4, g (Ψ₀ r q') μ ν *
          boostFrameMat4 T Z L₀ Ω_rot Ψ₀ r q' μ 3 *
          boostFrameMat4 T Z L₀ Ω_rot Ψ₀ r q' ν j.castSucc) =
        ∑ ν : Fin 4, ∑ μ : Fin 4, g (Ψ₀ r q') ν μ *
          boostFrameMat4 T Z L₀ Ω_rot Ψ₀ r q' ν j.castSucc *
          boostFrameMat4 T Z L₀ Ω_rot Ψ₀ r q' μ 3 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun μ _ => by
        have hg_mn : g (Ψ₀ r q') μ ν = g (Ψ₀ r q') ν μ := by
          have h := congr_fun (congr_fun hgs ν) μ; simpa [Matrix.transpose_apply] using h
        rw [hg_mn]; ring
    rw [hsym_sum, heq_i3 j]
  have heq_33 :
      ∑ μ : Fin 4, ∑ ν : Fin 4, g (Ψ₀ r q') μ ν *
        boostFrameMat4 T Z L₀ Ω_rot Ψ₀ r q' μ 3 *
        boostFrameMat4 T Z L₀ Ω_rot Ψ₀ r q' ν 3 =
      hadamardQuotR (hadamardQuotR F_KK) (r, q') := by
    simp_rw [hMF_col3]
    have hq1_0 : hadamardQuotR F_KK (0, q') = 0 := by
      rw [hQ1_KK.2.2.1 0 (by exact ⟨by linarith, hr_reg⟩) q' hq'_O]
      exact hFKK_d0 q' hq'_S2
    rw [hQ2_KK.2.1 r hr3_mem q' hq'_O hq1_0 hr0,
        hQ1_KK.2.1 r hr_reg_mem q' hq'_O (hFKK_0 q' hq'_S2) hr0]
    have hpull :
        (∑ μ : Fin 4, ∑ ν : Fin 4, g (Ψ₀ r q') μ ν *
          (r⁻¹ * K_gen (Ψ₀ r q') μ) * (r⁻¹ * K_gen (Ψ₀ r q') ν)) =
        (r⁻¹ * r⁻¹) * F_KK (r, q') := by
      dsimp only [F_KK]; unfold quadForm4 bilinForm4
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring
    rw [hpull]; field_simp [hr0]
  exact mkH0Entry_eq
    (F := fun c' d' => ∑ μ : Fin 4, ∑ ν : Fin 4, g (Ψ₀ r q') μ ν *
      boostFrameMat4 T Z L₀ Ω_rot Ψ₀ r q' μ c' *
      boostFrameMat4 T Z L₀ Ω_rot Ψ₀ r q' ν d')
    heq_ij heq_i3 heq_3j heq_33 c d

private lemma matrix4_quad_apply (P H_mat : Matrix (Fin 4) (Fin 4) ℝ) (a b : Fin 4) :
    (P.transpose * H_mat * P) a b =
      ∑ c : Fin 4, ∑ d : Fin 4, P c a * H_mat c d * P d b := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

private lemma matrix4_mul4_apply (M₁ M₂ M₃ M₄ : Matrix (Fin 4) (Fin 4) ℝ) (μ col : Fin 4) :
    (M₁ * M₂ * M₃ * M₄) μ col =
      ∑ i1 : Fin 4, ∑ i2 : Fin 4, ∑ i3 : Fin 4,
        M₁ μ i1 * M₂ i1 i2 * M₃ i2 i3 * M₄ i3 col := by
  simp only [Matrix.mul_apply, Finset.sum_mul]
  conv_lhs => arg 2; ext i3; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i1 _ => ?_
  rw [Finset.sum_comm]

private def g0ParamEntry (a₀ : ℝ) (H0_entry : Fin 4 → Fin 4 → ℝ × Vec3 → ℝ)
    (k : Fin 3) (σ_s : Bool) (a b : Fin 4) (p : ℝ × Vec4) : ℝ :=
  let DR := rotZMat4 (p.2 0) * sphereGraphAdapterMat4 a₀ k σ_s p.2
  let rq := (p.1 * p.2 1, rotZ3 (p.2 0) (sphereGraphChart k σ_s (p.2 2) (p.2 3)))
  ∑ c : Fin 4, ∑ d : Fin 4, DR c a * H0_entry c d rq * DR d b

private def gmParamEntry (g : Sym2Field4) (T Z L₀ : VecField4) (Ψ₀ : ℝ → Vec3 → Vec4)
    (Ω_rot a₀ : ℝ) (m_idx : Fin 4) (k : Fin 3) (σ_s : Bool) (a b : Fin 4) (p : ℝ × Vec4) : ℝ :=
  let m := m_idx.1 + 1
  let r := p.1 * p.2 1
  let q' := rotZ3 (p.2 0) (sphereGraphChart k σ_s (p.2 2) (p.2 3))
  let A_mat := collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ r q' *
    scaledBoostMat4 r q' * rotZMat4 (p.2 0) * sphereGraphAdapterMat4 a₀ k σ_s p.2
  (p.2 1)⁻¹ ^ 2 * ∑ μ : Fin 4, ∑ ν : Fin 4,
    A_mat μ a * iterLieMetric4 m Z g (Ψ₀ r q') μ ν * A_mat ν b

/-- Uniform `C^4` derivative bound `B_g ≥ 1` on `pullbackSym2_4 Ξ g` across all `r_star ∈ [-r_geom, r_geom] \ {0}`,
all `ψ ∈ ℝ`, all `6` hemisphere charts `(k, σ_s)`, and all `z_base ∈ dilationBaseSlice4`. -/
lemma exists_collarBoostDilation4_metric_deriv_bound
    {U H : Set Vec4} (hOpenU : IsOpen U)
    {g : Sym2Field4} {T Z L₀ : VecField4} {ΦT ΦZ : ℝ → Vec4 → Vec4}
    {r_aff Γ_DL : Vec4 → ℝ} {Ψ₀ : ℝ → Vec3 → Vec4}
    {O_S2 O_reg : Set Vec3} (hOpen_S2 : IsOpen O_S2)
    (hO_sub : O_reg ⊆ O_S2) (hS2_O : unitSphere2 ⊆ O_reg)
    (hrot_S2 : ∀ θ : ℝ, MapsTo (rotZ3 θ) O_S2 O_S2)
    (hrot_O : ∀ θ : ℝ, MapsTo (rotZ3 θ) O_reg O_reg)
    {Ω_rot a₀ r₀ r_reg : ℝ}
    (ha₀ : 0 < a₀) (hr₀ : 0 < r₀) (hr_reg : 0 < r_reg) (hr_lt : r_reg ≤ r₀)
    (hg_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) U)
    (hZ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Z U)
    (hL₀_sm : ContDiffOn ℝ (⊤ : ℕ∞) L₀ U)
    (hra_sm : ContDiffOn ℝ (⊤ : ℕ∞) r_aff U)
    (hT_kill : IsKillingField4 T g U)
    (hH_ra : H = {x ∈ U | r_aff x = 0})
    (hL₀_cal : ∀ x ∈ H, ∑ μ : Fin 4, L₀ x μ * pderiv4 μ r_aff x = 1)
    (hΦT_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry ΦT) ((Set.univ : Set ℝ) ×ˢ U))
    (hΦT_U : ∀ s : ℝ, MapsTo (ΦT s) U U)
    (hΦT_zero : ∀ x ∈ U, ΦT 0 x = x)
    (hΦT_add : ∀ s₁ s₂ : ℝ, ∀ x ∈ U, ΦT (s₁ + s₂) x = ΦT s₁ (ΦT s₂ x))
    (hΦT_gen : ∀ x ∈ U, ∀ σ : Fin 4, HasDerivAt (fun s => ΦT s x σ) (T x σ) 0)
    (hΦZ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry ΦZ) ((Set.univ : Set ℝ) ×ˢ U))
    (hΦZ_U : ∀ θ : ℝ, MapsTo (ΦZ θ) U U)
    (hΦZ_zero : ∀ x ∈ U, ΦZ 0 x = x)
    (hΦZ_add : ∀ θ₁ θ₂ : ℝ, ∀ x ∈ U, ΦZ (θ₁ + θ₂) x = ΦZ θ₁ (ΦZ θ₂ x))
    (hΦZ_gen : ∀ x ∈ U, ∀ σ : Fin 4, HasDerivAt (fun θ => ΦZ θ x σ) (Z x σ) 0)
    (hFlows : ∀ s θ : ℝ, ∀ x ∈ U, ΦT s (ΦZ θ x) = ΦZ θ (ΦT s x))
    (hΓ_bds : ∀ x ∈ U, a₀ ^ 2 ≤ Γ_DL x ∧ Γ_DL x ≤ 2 * a₀ ^ 2)
    (hΓ_ΦZ : ∀ θ : ℝ, ∀ x ∈ U, Γ_DL (ΦZ θ x) = Γ_DL x)
    (hΓ_nhek : ∀ q ∈ unitSphere2, Γ_DL (Ψ₀ 0 q) = a₀ ^ 2 * (1 + (q 2) ^ 2))
    (hL₀_T : ∀ x ∈ U, lieBracket4 L₀ T x = 0)
    (hΨ₀_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Ψ₀) (Ioo (-r₀) r₀ ×ˢ O_S2))
    (hΨ₀_U : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, Ψ₀ r q ∈ U)
    (hΨ₀_H : ∀ q ∈ O_S2, Ψ₀ 0 q ∈ H)
    (hΨ₀_deriv : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2,
      HasDerivAt (fun s => Ψ₀ s q) (Γ_DL (Ψ₀ 0 q) • L₀ (Ψ₀ r q)) r)
    (hΨ₀_eq : ∀ θ : ℝ, ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, ΦZ θ (Ψ₀ r q) = Ψ₀ r (rotZ3 θ q))
    (hjets1 : ∀ j : ℕ, ∀ x ∈ H, ∀ μ ν : Fin 4,
      iterLieScalar4 j L₀ (fun z => lieDerivMetric4 Z g z μ ν) x = 0)
    (hM_sm_reg : ∀ μ a : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × Vec3 => collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ p.1 p.2 μ a)
      (Ioo (-r_reg) r_reg ×ˢ O_reg))
    (H0_entry : Fin 4 → Fin 4 → ℝ × Vec3 → ℝ)
    (hH0_sm : ∀ c d : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (H0_entry c d)
      (Ioo (-((r_reg / 3) / 3)) ((r_reg / 3) / 3) ×ˢ O_reg))
    (hH0_eq : ∀ r ∈ Ioo (-((r_reg / 3) / 3)) ((r_reg / 3) / 3), r ≠ 0 →
      ∀ q' ∈ unitSphere2, ∀ c d : Fin 4,
        ((boostFrameMat4 T Z L₀ Ω_rot Ψ₀ r q').transpose * g (Ψ₀ r q') *
          boostFrameMat4 T Z L₀ Ω_rot Ψ₀ r q') c d = H0_entry c d (r, q')) :
    ∃ B_g : ℝ, 1 ≤ B_g ∧
      ∀ {r_star : ℝ}, r_star ∈ Icc (-min (1 / 2) (r_reg / 27)) (min (1 / 2) (r_reg / 27)) →
        r_star ≠ 0 →
          ∀ (ψ : ℝ) (k : Fin 3) (σ_s : Bool) {z_base : Vec4}, z_base ∈ dilationBaseSlice4 →
            ∀ (a b : Fin 4) (α : List (Fin 4)), α.length ≤ 4 →
              |iterPderiv4 α
                (fun w => pullbackSym2_4
                  (collarBoostDilation4 ΦT ΦZ Ψ₀ Ω_rot k σ_s ψ r_star) g w a b) z_base| ≤ B_g := by
  have hS2_S2 : unitSphere2 ⊆ O_S2 := Subset.trans hS2_O hO_sub
  let r_geom : ℝ := min (1 / 2) (r_reg / 27)
  let r₂ : ℝ := r_reg / 14
  let r₉ : ℝ := (r_reg / 3) / 3
  have hr_geom_pos : 0 < r_geom := lt_min (by norm_num) (by positivity)
  have hr_geom_lt_r2 : r_geom < r₂ :=
    lt_of_le_of_lt (min_le_right _ _) (by dsimp [r₂]; linarith)
  have hr_geom_le1 : r_geom ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
  have hr_geom_le_r0 : r_geom ≤ r₀ / 2 := le_trans (min_le_right _ _) (by linarith)
  have hI9_reg : Ioo (-r₉) r₉ ×ˢ O_reg ⊆ Ioo (-r_reg) r_reg ×ˢ O_reg :=
    Set.prod_mono (fun r hr => ⟨by dsimp [r₉] at hr; linarith [hr.1],
      by dsimp [r₉] at hr; linarith [hr.2]⟩) Subset.rfl
  have hI_reg_S2 : Ioo (-r_reg) r_reg ×ˢ O_reg ⊆ Ioo (-r₀) r₀ ×ˢ O_S2 :=
    Set.prod_mono (fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩) hO_sub
  have hsub_param_box : ∀ u ∈ paramAngleBox4, mkVec4 0 (u 1) (u 2) (u 3) ∈ dilationBox4 := by
    intro u hu
    exact ⟨by simp [mkVec4], by simpa [mkVec4] using hu.2.1, by simpa [mkVec4] using hu.2.2⟩
  have hproj_sm : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => mkVec4 0 (p.2 1) (p.2 2) (p.2 3)) := by
    have hrew : (fun p : ℝ × Vec4 => mkVec4 0 (p.2 1) (p.2 2) (p.2 3)) = fun p =>
        (p.2 1) • basisVec4 1 + (p.2 2) • basisVec4 2 + (p.2 3) • basisVec4 3 := by
      ext p l; fin_cases l <;> simp [mkVec4, basisVec4, EuclideanSpace.single]
    rw [hrew]
    exact ((((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff.comp contDiff_snd).smul contDiff_const).add
      (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff.comp contDiff_snd).smul contDiff_const)).add
      (((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff.comp contDiff_snd).smul contDiff_const)
  have hD_param_sm : ∀ (k : Fin 3) (σ_s : Bool) (i j : Fin 4),
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => sphereGraphAdapterMat4 a₀ k σ_s p.2 i j)
        (Ioo (-r₂) r₂ ×ˢ paramAngleBox4) := by
    intro k σ_s i j
    exact (((contDiffOn_sphereGraphAdapterMat4 ha₀ k σ_s).1 i j).comp hproj_sm.contDiffOn
      fun p hp => hsub_param_box p.2 hp.2).congr fun p _ => by
        dsimp only [sphereGraphAdapterMat4]; simp [mkVec4]
  have hrot_param_sm : ∀ i j : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => rotZMat4 (p.2 0) i j)
        (Ioo (-r₂) r₂ ×ˢ paramAngleBox4) := fun i j =>
    ((contDiff_rotZMat4 i j).comp
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.comp contDiff_snd)).contDiffOn
  have hq'_param_sm : ∀ (k : Fin 3) (σ_s : Bool),
      ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : ℝ × Vec4 => rotZ3 (p.2 0) (sphereGraphChart k σ_s (p.2 2) (p.2 3)))
        (Ioo (-r₂) r₂ ×ˢ paramAngleBox4) := by
    intro k σ_s
    have hq_p : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : ℝ × Vec4 => sphereGraphChart k σ_s (p.2 2) (p.2 3))
        (Ioo (-r₂) r₂ ×ˢ paramAngleBox4) :=
      ((contDiffOn_sphereGraph_on_box k σ_s).1.comp hproj_sm.contDiffOn
        fun p hp => hsub_param_box p.2 hp.2).congr fun p _ => by simp [mkVec4]
    have hθ_p : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => p.2 0)
        (Ioo (-r₂) r₂ ×ˢ paramAngleBox4) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.comp contDiff_snd).contDiffOn
    have hqi : ∀ i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : ℝ × Vec4 => sphereGraphChart k σ_s (p.2 2) (p.2 3) i)
        (Ioo (-r₂) r₂ ×ˢ paramAngleBox4) := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn hq_p
    have hc0 := (Real.contDiff_cos.comp_contDiffOn hθ_p).mul (hqi 0) |>.sub
      ((Real.contDiff_sin.comp_contDiffOn hθ_p).mul (hqi 1))
    have hc1 := (Real.contDiff_sin.comp_contDiffOn hθ_p).mul (hqi 0) |>.add
      ((Real.contDiff_cos.comp_contDiffOn hθ_p).mul (hqi 1))
    have hrew : (fun p : ℝ × Vec4 => rotZ3 (p.2 0) (sphereGraphChart k σ_s (p.2 2) (p.2 3))) =
        fun p =>
          ((Real.cos (p.2 0) * sphereGraphChart k σ_s (p.2 2) (p.2 3) 0 -
            Real.sin (p.2 0) * sphereGraphChart k σ_s (p.2 2) (p.2 3) 1) • basisVec3 0 +
           (Real.sin (p.2 0) * sphereGraphChart k σ_s (p.2 2) (p.2 3) 0 +
            Real.cos (p.2 0) * sphereGraphChart k σ_s (p.2 2) (p.2 3) 1) • basisVec3 1) +
          (sphereGraphChart k σ_s (p.2 2) (p.2 3) 2) • basisVec3 2 := by
      ext p i; fin_cases i <;> simp [rotZ3, mkVec3, basisVec3, EuclideanSpace.single]
    rw [hrew]
    exact ((hc0.smul contDiffOn_const).add (hc1.smul contDiffOn_const)).add
      ((hqi 2).smul contDiffOn_const)
  have hrq_maps9 : ∀ (k : Fin 3) (σ_s : Bool),
      MapsTo (fun p : ℝ × Vec4 => (p.1 * p.2 1, rotZ3 (p.2 0) (sphereGraphChart k σ_s (p.2 2) (p.2 3))))
        (Ioo (-r₂) r₂ ×ˢ paramAngleBox4) (Ioo (-r₉) r₉ ×ˢ O_reg) := by
    intro k σ_s p hp
    have hs_abs : |p.1| < r_reg / 14 := abs_lt.mpr hp.1
    have hu1_abs : |p.2 1| < 3 / 2 := abs_lt.mpr ⟨by linarith [hp.2.2.1.1], hp.2.2.1.2⟩
    have hprod : |p.1 * p.2 1| < r₉ := by
      rw [abs_mul]
      calc |p.1| * |p.2 1| ≤ (r_reg / 14) * (3 / 2) :=
            mul_le_mul hs_abs.le hu1_abs.le (abs_nonneg _) (by positivity)
        _ < r₉ := by dsimp [r₉]; linarith
    have hq_S2 : sphereGraphChart k σ_s (p.2 2) (p.2 3) ∈ unitSphere2 :=
      sphereGraphChart_mem_unitSphere2 k σ_s (by linarith [hp.2.2.2])
    exact ⟨abs_lt.mp hprod, hrot_O (p.2 0) (hS2_O hq_S2)⟩
  have hG0_sm : ∀ k σ_s a b,
      ContDiffOn ℝ (⊤ : ℕ∞) (g0ParamEntry a₀ H0_entry k σ_s a b) (Ioo (-r₂) r₂ ×ˢ paramAngleBox4) := by
    intro k σ_s a b
    unfold g0ParamEntry
    have hrq_sm : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : ℝ × Vec4 => (p.1 * p.2 1, rotZ3 (p.2 0) (sphereGraphChart k σ_s (p.2 2) (p.2 3))))
        (Ioo (-r₂) r₂ ×ˢ paramAngleBox4) :=
      (contDiff_fst.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff.comp contDiff_snd)).contDiffOn.prodMk
        (hq'_param_sm k σ_s)
    have hDR_sm : ∀ c col : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : ℝ × Vec4 => (rotZMat4 (p.2 0) * sphereGraphAdapterMat4 a₀ k σ_s p.2) c col)
        (Ioo (-r₂) r₂ ×ˢ paramAngleBox4) := fun c col => by
      have hfn : (fun p : ℝ × Vec4 => (rotZMat4 (p.2 0) * sphereGraphAdapterMat4 a₀ k σ_s p.2) c col) =
          fun p => ∑ l : Fin 4, rotZMat4 (p.2 0) c l * sphereGraphAdapterMat4 a₀ k σ_s p.2 l col := by
        ext p; rw [Matrix.mul_apply]
      rw [hfn]; exact ContDiffOn.sum fun l _ => (hrot_param_sm c l).mul (hD_param_sm k σ_s l col)
    exact ContDiffOn.sum fun c _ => ContDiffOn.sum fun d _ =>
      ((hDR_sm c a).mul ((hH0_sm c d).comp hrq_sm (hrq_maps9 k σ_s))).mul (hDR_sm d b)
  have hM0_pt : ∀ (k : Fin 3) (σ_s : Bool) (a b : Fin 4) (n : Fin 5) (f : Fin n.1 → Fin 4),
      ∃ M : ℝ, 0 ≤ M ∧ ∀ r ∈ Icc (-r_geom) r_geom, ∀ u ∈ paramAngleBase4,
        |iterPderiv4 (List.ofFn f) (fun v => g0ParamEntry a₀ H0_entry k σ_s a b (r, v)) u| ≤ M := by
    intro k σ_s a b n f
    have hd_sm := contDiffOn_param_iterPderiv4 isOpen_Ioo isOpen_paramAngleBox4
      (hG0_sm k σ_s a b) (List.ofFn f)
    have hK_p : IsCompact (Icc (-r_geom) r_geom ×ˢ paramAngleBase4) :=
      isCompact_Icc.prod isCompact_paramAngleBase4
    have hK_ne : (Icc (-r_geom) r_geom ×ˢ paramAngleBase4).Nonempty := by
      rcases nonempty_paramAngleBase4 with ⟨u₀, hu₀⟩
      exact ⟨(0, u₀), ⟨by linarith, by linarith⟩, hu₀⟩
    have hsub_p : Icc (-r_geom) r_geom ×ˢ paramAngleBase4 ⊆ Ioo (-r₂) r₂ ×ˢ paramAngleBox4 :=
      Set.prod_mono (fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩)
        paramAngleBase4_subset_paramAngleBox4
    have hcont : ContinuousOn
        (fun p : ℝ × Vec4 =>
          |iterPderiv4 (List.ofFn f) (fun v => g0ParamEntry a₀ H0_entry k σ_s a b (p.1, v)) p.2|)
        (Icc (-r_geom) r_geom ×ˢ paramAngleBase4) :=
      continuous_abs.comp_continuousOn (hd_sm.continuousOn.mono hsub_p)
    rcases hK_p.exists_isMaxOn hK_ne hcont with ⟨pm, _, hmax⟩
    exact ⟨|iterPderiv4 (List.ofFn f) (fun v => g0ParamEntry a₀ H0_entry k σ_s a b (pm.1, v)) pm.2|,
      abs_nonneg _, fun r hr u hu => isMaxOn_iff.mp hmax (r, u) ⟨hr, hu⟩⟩
  choose M0_fn hM0_nn hM0_bd using hM0_pt
  have hA_param_sm : ∀ (k : Fin 3) (σ_s : Bool) (μ col : Fin 4), ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × Vec4 => (collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ (p.1 * p.2 1)
        (rotZ3 (p.2 0) (sphereGraphChart k σ_s (p.2 2) (p.2 3))) *
        scaledBoostMat4 (p.1 * p.2 1)
          (rotZ3 (p.2 0) (sphereGraphChart k σ_s (p.2 2) (p.2 3))) *
        rotZMat4 (p.2 0) * sphereGraphAdapterMat4 a₀ k σ_s p.2) μ col)
      (Ioo (-r₂) r₂ ×ˢ paramAngleBox4) := by
    intro k σ_s μ col
    have hrq_sm : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : ℝ × Vec4 => (p.1 * p.2 1, rotZ3 (p.2 0) (sphereGraphChart k σ_s (p.2 2) (p.2 3))))
        (Ioo (-r₂) r₂ ×ˢ paramAngleBox4) :=
      (contDiff_fst.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff.comp contDiff_snd)).contDiffOn.prodMk
        (hq'_param_sm k σ_s)
    have hrq_maps_reg : MapsTo
        (fun p : ℝ × Vec4 => (p.1 * p.2 1, rotZ3 (p.2 0) (sphereGraphChart k σ_s (p.2 2) (p.2 3))))
        (Ioo (-r₂) r₂ ×ˢ paramAngleBox4) (Ioo (-r_reg) r_reg ×ˢ O_reg) :=
      fun p hp => hI9_reg (hrq_maps9 k σ_s hp)
    have hSB_sm : ∀ c d : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : ℝ × Vec4 => scaledBoostMat4 (p.1 * p.2 1)
          (rotZ3 (p.2 0) (sphereGraphChart k σ_s (p.2 2) (p.2 3))) c d)
        (Ioo (-r₂) r₂ ×ˢ paramAngleBox4) := by
      intro c d
      have hr_p : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => p.1 * p.2 1)
          (Ioo (-r₂) r₂ ×ˢ paramAngleBox4) :=
        (contDiff_fst.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff.comp contDiff_snd)).contDiffOn
      have hq'_comp : ∀ i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞)
          (fun p : ℝ × Vec4 => rotZ3 (p.2 0) (sphereGraphChart k σ_s (p.2 2) (p.2 3)) i)
          (Ioo (-r₂) r₂ ×ˢ paramAngleBox4) := fun i =>
        (contDiffOn_const (c := EuclideanSpace.proj (𝕜 := ℝ) i)).clm_apply (hq'_param_sm k σ_s)
      have hpad_p : ∀ l : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞)
          (fun p : ℝ × Vec4 => padVec3_4 (rotZ3 (p.2 0) (sphereGraphChart k σ_s (p.2 2) (p.2 3))) l)
          (Ioo (-r₂) r₂ ×ˢ paramAngleBox4) := by
        intro l; fin_cases l
        · simpa [padVec3_4] using hq'_comp 0
        · simpa [padVec3_4] using hq'_comp 1
        · simpa [padVec3_4] using hq'_comp 2
        · simpa [padVec3_4] using (contDiffOn_const (c := (0 : ℝ)))
      dsimp only [scaledBoostMat4]
      split_ifs
      · exact contDiffOn_const
      · exact hr_p.add (((hr_p.mul (hr_p.sub contDiffOn_const)).mul (hpad_p c)).mul (hpad_p d))
      · exact contDiffOn_const.add
          (((hr_p.mul (hr_p.sub contDiffOn_const)).mul (hpad_p c)).mul (hpad_p d))
    have hfn : (fun p : ℝ × Vec4 => (collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ (p.1 * p.2 1)
          (rotZ3 (p.2 0) (sphereGraphChart k σ_s (p.2 2) (p.2 3))) *
          scaledBoostMat4 (p.1 * p.2 1)
            (rotZ3 (p.2 0) (sphereGraphChart k σ_s (p.2 2) (p.2 3))) *
          rotZMat4 (p.2 0) * sphereGraphAdapterMat4 a₀ k σ_s p.2) μ col) =
        fun p => ∑ i1 : Fin 4, ∑ i2 : Fin 4, ∑ i3 : Fin 4,
          collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ (p.1 * p.2 1)
            (rotZ3 (p.2 0) (sphereGraphChart k σ_s (p.2 2) (p.2 3))) μ i1 *
          scaledBoostMat4 (p.1 * p.2 1)
            (rotZ3 (p.2 0) (sphereGraphChart k σ_s (p.2 2) (p.2 3))) i1 i2 *
          rotZMat4 (p.2 0) i2 i3 * sphereGraphAdapterMat4 a₀ k σ_s p.2 i3 col := by
      ext p; exact matrix4_mul4_apply _ _ _ _ μ col
    rw [hfn]
    exact ContDiffOn.sum fun i1 _ => ContDiffOn.sum fun i2 _ => ContDiffOn.sum fun i3 _ =>
      ((((hM_sm_reg μ i1).comp hrq_sm hrq_maps_reg).mul (hSB_sm i1 i2)).mul
        (hrot_param_sm i2 i3)).mul (hD_param_sm k σ_s i3 col)
  have hGm_sm : ∀ (m_idx : Fin 4) (k : Fin 3) (σ_s : Bool) (a b : Fin 4),
      ContDiffOn ℝ (⊤ : ℕ∞) (gmParamEntry g T Z L₀ Ψ₀ Ω_rot a₀ m_idx k σ_s a b)
        (Ioo (-r₂) r₂ ×ˢ paramAngleBox4) := by
    intro m_idx k σ_s a b
    unfold gmParamEntry
    have hrq_sm : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : ℝ × Vec4 => (p.1 * p.2 1, rotZ3 (p.2 0) (sphereGraphChart k σ_s (p.2 2) (p.2 3))))
        (Ioo (-r₂) r₂ ×ˢ paramAngleBox4) :=
      (contDiff_fst.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff.comp contDiff_snd)).contDiffOn.prodMk
        (hq'_param_sm k σ_s)
    have hrq_maps_reg : MapsTo
        (fun p : ℝ × Vec4 => (p.1 * p.2 1, rotZ3 (p.2 0) (sphereGraphChart k σ_s (p.2 2) (p.2 3))))
        (Ioo (-r₂) r₂ ×ˢ paramAngleBox4) (Ioo (-r_reg) r_reg ×ˢ O_reg) :=
      fun p hp => hI9_reg (hrq_maps9 k σ_s hp)
    have hA_sm := hA_param_sm k σ_s
    have hu1_p : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => p.2 1)
        (Ioo (-r₂) r₂ ×ˢ paramAngleBox4) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff.comp contDiff_snd).contDiffOn
    have hu1_inv2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => (p.2 1)⁻¹ ^ 2)
        (Ioo (-r₂) r₂ ×ˢ paramAngleBox4) :=
      (hu1_p.inv fun p hp => by linarith [hp.2.2.1.1]).pow 2
    have hSm := contDiffOn_iterLieMetric4 hOpenU hZ_sm hg_sm (m_idx.1 + 1)
    exact hu1_inv2.mul (ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
      ((hA_sm μ a).mul ((hSm μ ν).comp
        ((hΨ₀_sm.mono hI_reg_S2).comp hrq_sm hrq_maps_reg)
        fun p hp => hΨ₀_U _ (hI_reg_S2 (hrq_maps_reg hp)).1 _ (hI_reg_S2 (hrq_maps_reg hp)).2)).mul
        (hA_sm ν b))
  have hjets_all := all_transverse_jets_iterLieMetric4_succ_eq_zero hOpenU hH_ra hZ_sm hL₀_sm
    hra_sm hg_sm hL₀_cal hjets1
  have hGm_flat7 : ∀ (m_idx : Fin 4) (k : Fin 3) (σ_s : Bool) (a b : Fin 4),
      ∀ u ∈ paramAngleBox4, ∃ C_u : ℝ, 0 ≤ C_u ∧
        ∀ s ∈ Icc (-r_geom) r_geom,
          |gmParamEntry g T Z L₀ Ψ₀ Ω_rot a₀ m_idx k σ_s a b (s, u)| ≤ C_u * |s| ^ 7 := by
    intro m_idx k σ_s a b u hu
    have h2rg_nn : 0 ≤ 2 * r_geom := by positivity
    have h2rg_lt : 2 * r_geom < r₀ := by
      have h1 : r_geom ≤ r_reg / 27 := min_le_right _ _
      linarith
    have hpt_flat : ∀ μ ν : Fin 4, ∃ C7 : ℝ, 0 ≤ C7 ∧
        ∀ r ∈ Icc (-(2 * r_geom)) (2 * r_geom), ∀ q' ∈ unitSphere2,
          |iterLieMetric4 (m_idx.1 + 1) Z g (Ψ₀ r q') μ ν| ≤ C7 * |r| ^ 7 := fun μ ν =>
      uniform_collar_jet_flatness_on_sphere hOpenU ha₀ h2rg_nn h2rg_lt hS2_S2 hL₀_sm
        (contDiffOn_iterLieMetric4 hOpenU hZ_sm hg_sm (m_idx.1 + 1) μ ν)
        hΨ₀_sm.continuousOn hΨ₀_U
        (fun q' hq' => hΨ₀_H q' (hS2_S2 hq'))
        (fun r hr q' hq' => hΨ₀_deriv r hr q' (hS2_S2 hq'))
        hΓ_bds (fun j x hx => hjets_all m_idx.1 j x hx μ ν) 7
    choose C7_fn hC7_nn hC7_bd using hpt_flat
    let q' := rotZ3 (u 0) (sphereGraphChart k σ_s (u 2) (u 3))
    have hq'_S2 : q' ∈ unitSphere2 := by
      have hq : sphereGraphChart k σ_s (u 2) (u 3) ∈ unitSphere2 :=
        sphereGraphChart_mem_unitSphere2 k σ_s (by linarith [hu.2.2])
      change ‖q'‖ = 1
      have hnsq : ‖q'‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
        rw [rotZ3_norm_sq]; exact unitSphere2_sq_sum hq
      nlinarith [norm_nonneg q', hnsq]
    let A_of : ℝ → Matrix (Fin 4) (Fin 4) ℝ := fun s =>
      collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ (s * u 1) q' *
        scaledBoostMat4 (s * u 1) q' * rotZMat4 (u 0) * sphereGraphAdapterMat4 a₀ k σ_s u
    have hA_cont : ∀ μ col : Fin 4, ContinuousOn (fun s => |A_of s μ col|) (Icc (-r_geom) r_geom) := by
      intro μ col
      have hsu : Continuous (fun s : ℝ => (s, u)) := continuous_id.prodMk continuous_const
      have hmaps_su : MapsTo (fun s : ℝ => (s, u)) (Icc (-r_geom) r_geom)
          (Ioo (-r₂) r₂ ×ˢ paramAngleBox4) :=
        fun s hs => ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, hu⟩
      have hentry_c : ContinuousOn (fun s => A_of s μ col) (Icc (-r_geom) r_geom) :=
        ((hA_param_sm k σ_s μ col).continuousOn.comp hsu.continuousOn hmaps_su).congr
          fun s _ => rfl
      exact continuous_abs.comp_continuousOn hentry_c
    have hA_max : ∃ MA : ℝ, 0 ≤ MA ∧ ∀ s ∈ Icc (-r_geom) r_geom, ∀ μ col : Fin 4,
        |A_of s μ col| ≤ MA := by
      have hptA : ∀ μ col : Fin 4, ∃ m0 : ℝ, 0 ≤ m0 ∧ ∀ s ∈ Icc (-r_geom) r_geom, |A_of s μ col| ≤ m0 := by
        intro μ col
        rcases isCompact_Icc.exists_isMaxOn ⟨0, by linarith, by linarith⟩ (hA_cont μ col) with ⟨sm, _, hm⟩
        exact ⟨|A_of sm μ col|, abs_nonneg _, fun s hs => isMaxOn_iff.mp hm s hs⟩
      choose mA hmA_nn hmA_bd using hptA
      refine ⟨∑ μ : Fin 4, ∑ col : Fin 4, mA μ col,
        Finset.sum_nonneg fun μ _ => Finset.sum_nonneg fun col _ => hmA_nn μ col,
        fun s hs μ col => le_trans (hmA_bd μ col s hs) ?_⟩
      refine le_trans (Finset.single_le_sum (f := fun c' => mA μ c') (fun c' _ => hmA_nn μ c') (mem_univ col)) ?_
      exact Finset.single_le_sum (f := fun μ' => ∑ c', mA μ' c')
        (fun μ' _ => Finset.sum_nonneg fun c' _ => hmA_nn μ' c') (mem_univ μ)
    rcases hA_max with ⟨MA, hMA_nn, hMA_bd⟩
    let C_sum : ℝ := ∑ μ : Fin 4, ∑ ν : Fin 4, C7_fn μ ν
    have hCsum_nn : 0 ≤ C_sum :=
      Finset.sum_nonneg fun μ _ => Finset.sum_nonneg fun ν _ => hC7_nn μ ν
    refine ⟨4 * MA ^ 2 * (3 / 2 : ℝ) ^ 7 * C_sum,
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg MA)) (by norm_num)) hCsum_nn,
      fun s hs => ?_⟩
    have hu1_lo : (1 / 2 : ℝ) < u 1 := hu.2.1.1
    have hu1_hi : u 1 < 3 / 2 := hu.2.1.2
    have hu1_inv2_le : |(u 1)⁻¹ ^ 2| ≤ 4 := by
      have hpos : 0 < u 1 := by linarith
      rw [abs_of_nonneg (by positivity)]
      have hinv : (u 1)⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ hpos (by norm_num)]; linarith
      nlinarith [inv_pos.mpr hpos]
    have hsu_mem : s * u 1 ∈ Icc (-(2 * r_geom)) (2 * r_geom) := by
      have hs_abs : |s| ≤ r_geom := abs_le.mpr hs
      have hu_abs : |u 1| ≤ 3 / 2 := abs_le.mpr ⟨by linarith, hu1_hi.le⟩
      have hmul : |s * u 1| ≤ 2 * r_geom := by
        rw [abs_mul]
        calc |s| * |u 1| ≤ r_geom * (3 / 2) :=
              mul_le_mul hs_abs hu_abs (abs_nonneg _) hr_geom_pos.le
          _ ≤ 2 * r_geom := by linarith
      exact abs_le.mp hmul
    have hpow7 : |s * u 1| ^ 7 ≤ (3 / 2 : ℝ) ^ 7 * |s| ^ 7 := by
      rw [abs_mul, mul_pow, mul_comm (|s| ^ 7)]
      refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) ?_ 7) (pow_nonneg (abs_nonneg _) 7)
      exact abs_le.mpr ⟨by linarith, hu1_hi.le⟩
    dsimp only [gmParamEntry]
    rw [abs_mul]
    calc |(u 1)⁻¹ ^ 2| * |∑ μ : Fin 4, ∑ ν : Fin 4,
            A_of s μ a * iterLieMetric4 (m_idx.1 + 1) Z g (Ψ₀ (s * u 1) q') μ ν * A_of s ν b|
        ≤ 4 * ∑ μ : Fin 4, ∑ ν : Fin 4,
            |A_of s μ a * iterLieMetric4 (m_idx.1 + 1) Z g (Ψ₀ (s * u 1) q') μ ν * A_of s ν b| := by
          refine mul_le_mul hu1_inv2_le ?_ (abs_nonneg _) (by norm_num)
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun μ _ => ?_)
          exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ 4 * ∑ μ : Fin 4, ∑ ν : Fin 4,
            (MA ^ 2 * (C7_fn μ ν * ((3 / 2 : ℝ) ^ 7 * |s| ^ 7))) := by
          refine mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun μ _ => Finset.sum_le_sum fun ν _ => ?_) (by norm_num)
          rw [abs_mul, abs_mul]
          have h1 := hMA_bd s hs μ a
          have h2 := le_trans (hC7_bd μ ν (s * u 1) hsu_mem q' hq'_S2)
            (mul_le_mul_of_nonneg_left hpow7 (hC7_nn μ ν))
          have h3 := hMA_bd s hs ν b
          have h12 : |A_of s μ a| * |iterLieMetric4 (m_idx.1 + 1) Z g (Ψ₀ (s * u 1) q') μ ν| ≤
              MA * (C7_fn μ ν * ((3 / 2 : ℝ) ^ 7 * |s| ^ 7)) :=
            mul_le_mul h1 h2 (abs_nonneg _) hMA_nn
          calc |A_of s μ a| * |iterLieMetric4 (m_idx.1 + 1) Z g (Ψ₀ (s * u 1) q') μ ν| * |A_of s ν b|
              ≤ (MA * (C7_fn μ ν * ((3 / 2 : ℝ) ^ 7 * |s| ^ 7))) * MA :=
                mul_le_mul h12 h3 (abs_nonneg _) (mul_nonneg hMA_nn (mul_nonneg (hC7_nn μ ν) (by positivity)))
            _ = MA ^ 2 * (C7_fn μ ν * ((3 / 2 : ℝ) ^ 7 * |s| ^ 7)) := by ring
      _ = 4 * MA ^ 2 * (3 / 2 : ℝ) ^ 7 * C_sum * |s| ^ 7 := by
          dsimp only [C_sum]
          simp only [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring
  have hMm_pt : ∀ (m_idx : Fin 4) (k : Fin 3) (σ_s : Bool) (a b : Fin 4)
      (n : Fin 5) (f : Fin n.1 → Fin 4),
      ∃ M : ℝ, 0 ≤ M ∧ ∀ r ∈ Icc (-r_geom) r_geom, ∀ u ∈ paramAngleBase4,
        |iterPderiv4 (List.ofFn f)
          (fun v => gmParamEntry g T Z L₀ Ψ₀ Ω_rot a₀ m_idx k σ_s a b (r, v)) u| ≤ M * |r| ^ 6 :=
    fun m_idx k σ_s a b n f =>
      compact_iterPderiv4_le_pow6_of_param_flat7 hr_geom_pos hr_geom_lt_r2
        isOpen_paramAngleBox4 isCompact_paramAngleBase4 nonempty_paramAngleBase4
        paramAngleBase4_subset_paramAngleBox4 (hGm_sm m_idx k σ_s a b)
        (hGm_flat7 m_idx k σ_s a b) (List.ofFn f)
  choose Mm_fn hMm_nn hMm_bd using hMm_pt
  let B_g : ℝ := 1 +
    (∑ k : Fin 3, ∑ σ_s : Bool, ∑ a : Fin 4, ∑ b : Fin 4,
      ∑ n : Fin 5, ∑ f : Fin n.1 → Fin 4, M0_fn k σ_s a b n f) +
    (1 + |Ω_rot|) ^ 4 *
    (∑ m_idx : Fin 4, ∑ k : Fin 3, ∑ σ_s : Bool, ∑ a : Fin 4, ∑ b : Fin 4,
      ∑ n : Fin 5, ∑ f : Fin n.1 → Fin 4, Mm_fn m_idx k σ_s a b n f)
  have hBg_ge1 : 1 ≤ B_g := by
    dsimp only [B_g]
    have hs0 : 0 ≤ ∑ k : Fin 3, ∑ σ_s : Bool, ∑ a : Fin 4, ∑ b : Fin 4,
        ∑ n : Fin 5, ∑ f : Fin n.1 → Fin 4, M0_fn k σ_s a b n f :=
      Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun σ_s _ =>
        Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
          Finset.sum_nonneg fun n _ => Finset.sum_nonneg fun f _ => hM0_nn k σ_s a b n f
    have hsm : 0 ≤ ∑ m_idx : Fin 4, ∑ k : Fin 3, ∑ σ_s : Bool, ∑ a : Fin 4, ∑ b : Fin 4,
        ∑ n : Fin 5, ∑ f : Fin n.1 → Fin 4, Mm_fn m_idx k σ_s a b n f :=
      Finset.sum_nonneg fun m_idx _ => Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun σ_s _ =>
        Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
          Finset.sum_nonneg fun n _ => Finset.sum_nonneg fun f _ => hMm_nn m_idx k σ_s a b n f
    have hp : 0 ≤ (1 + |Ω_rot|) ^ 4 := by positivity
    nlinarith
  refine ⟨B_g, hBg_ge1, fun {r_star} hr_star hr_ne ψ k σ_s {z_base} hzb a b α hα => ?_⟩
  let Ξ := collarBoostDilation4 ΦT ΦZ Ψ₀ Ω_rot k σ_s ψ r_star
  let g_pb := pullbackSym2_4 Ξ g
  let D := sphereGraphAdapterMat4 a₀ k σ_s
  have hr_abs : |r_star| ≤ r_geom := abs_le.mpr hr_star
  have hr_le_r0 : |r_star| ≤ r₀ / 2 := le_trans hr_abs hr_geom_le_r0
  have hΞ_sm := contDiffOn_collarBoostDilation4 (Ω_rot := Ω_rot) hS2_S2 hr₀
    hΦT_sm hΦZ_sm hΦZ_U hΨ₀_sm hΨ₀_U k σ_s ψ hr_le_r0
  have hΞ_maps := mapsTo_collarBoostDilation4 (Ω_rot := Ω_rot) hS2_S2 hr₀
    hΦT_U hΦZ_U hΨ₀_U k σ_s ψ hr_le_r0
  have hgpb_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun w => g_pb w a b) dilationBox4 := by
    have hJ_sm := contDiffOn_jacobianMat4 isOpen_dilationBox4 hΞ_sm
    have hfn : (fun w => g_pb w a b) = fun w =>
        ∑ μ : Fin 4, ∑ ν : Fin 4, jacobianMat4 Ξ w μ a * g (Ξ w) μ ν * jacobianMat4 Ξ w ν b := by
      ext w; change ((jacobianMat4 Ξ w).transpose * g (Ξ w) * jacobianMat4 Ξ w) a b = _
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]; ring
    rw [hfn]
    exact ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
      ((hJ_sm μ a).mul ((hg_sm μ ν).comp hΞ_sm hΞ_maps)).mul (hJ_sm ν b)
  have hzb_box : z_base ∈ dilationBox4 := dilationBaseSlice4_subset_dilationBox4 hzb
  let m := α.count 0
  let β := α.filter (fun c => decide (c ≠ 0))
  have hperm := list_perm_filter_ne_zero_append_replicate α
  have hm_le : m ≤ 4 := le_trans List.count_le_length hα
  have hβ_le : β.length ≤ 4 := le_trans (List.length_filter_le _ _) hα
  have hβ_no0 : ∀ c ∈ β, c ≠ 0 := by
    intro c hc; simpa using (List.mem_filter.mp hc).2
  change |iterPderiv4 α (fun w => g_pb w a b) z_base| ≤ B_g
  rw [iterPderiv4_perm isOpen_dilationBox4 hgpb_sm hperm hzb_box, iterPderiv4_append]
  let ψ₀ := angleModTwoPi ψ
  have hψ₀_mem : ψ₀ ∈ Icc (0 : ℝ) (2 * Real.pi) := angleModTwoPi_mem_Icc ψ
  let u_base : Vec4 := mkVec4 ψ₀ (z_base 1) (z_base 2) (z_base 3)
  have hu_base_mem : u_base ∈ paramAngleBase4 :=
    ⟨by simpa [u_base, mkVec4] using hψ₀_mem,
     by simpa [u_base, mkVec4] using hzb.2.1,
     by simpa [u_base, mkVec4] using hzb.2.2⟩
  have hr_in_r2 : r_star ∈ Ioo (-r₂) r₂ :=
    ⟨by linarith [hr_star.1, hr_geom_lt_r2], by linarith [hr_star.2, hr_geom_lt_r2]⟩
  have hz0_iter := iterPderiv4_z0_pullbackSym2_4_collarBoostDilation4_eq (Ω_rot := Ω_rot) hOpenU hOpen_S2 hS2_S2
    ha₀ hr₀ hg_sm hT_kill hZ_sm hL₀_sm hL₀_T hΦT_sm hΦT_U hΦT_zero hΦT_add hΦT_gen
    hΦZ_sm hΦZ_U hΦZ_zero hΦZ_add hΦZ_gen hFlows hΓ_bds hΓ_ΦZ hΓ_nhek
    hΨ₀_sm hΨ₀_U hΨ₀_deriv hΨ₀_eq hrot_S2 k σ_s ψ hr_ne hr_le_r0 m a b
  have hmk_w_sm : ContDiff ℝ (⊤ : ℕ∞) (fun w : Vec4 => mkVec4 ψ₀ (w 1) (w 2) (w 3)) := by
    have hrew : (fun w : Vec4 => mkVec4 ψ₀ (w 1) (w 2) (w 3)) = fun w =>
        ψ₀ • basisVec4 0 + (w 1) • basisVec4 1 + (w 2) • basisVec4 2 + (w 3) • basisVec4 3 := by
      ext w l; fin_cases l <;> simp [mkVec4, basisVec4, EuclideanSpace.single]
    rw [hrew]
    exact (((contDiff_const.add
      (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff).smul contDiff_const)).add
      (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff).smul contDiff_const)).add
      (((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff).smul contDiff_const))
  have hmk_w_maps : MapsTo (fun w : Vec4 => mkVec4 ψ₀ (w 1) (w 2) (w 3))
      dilationBox4 paramAngleBox4 := fun w hw =>
    ⟨⟨by simp [mkVec4]; linarith [hψ₀_mem.1], by simp [mkVec4]; linarith [hψ₀_mem.2]⟩,
     by simpa [mkVec4] using hw.2.1, by simpa [mkVec4] using hw.2.2⟩
  by_cases hm0 : m = 0
  · have hH0_u_sm : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun u => g0ParamEntry a₀ H0_entry k σ_s a b (r_star, u)) paramAngleBox4 :=
      (hG0_sm k σ_s a b).comp (contDiffOn_const.prodMk contDiffOn_id) fun u hu => ⟨hr_in_r2, hu⟩
    have hlifted_sm : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun w : Vec4 => g0ParamEntry a₀ H0_entry k σ_s a b (r_star, mkVec4 ψ₀ (w 1) (w 2) (w 3)))
        dilationBox4 := hH0_u_sm.comp hmk_w_sm.contDiffOn hmk_w_maps
    have hslice_eq : ∀ w ∈ dilationBox4, w 0 = 0 →
        iterPderiv4 (List.replicate m 0) (fun v => g_pb v a b) w =
          g0ParamEntry a₀ H0_entry k σ_s a b (r_star, mkVec4 ψ₀ (w 1) (w 2) (w 3)) := by
      intro w hw hw0
      have hi := hz0_iter w hw
      dsimp only at hi
      rw [hi, hm0, pow_zero, one_mul, iterLieMetric4_zero, hw0, mul_zero, sub_zero]
      set qw := sphereGraphChart k σ_s (w 2) (w 3)
      set rw := r_star * w 1
      have hqw_S2 : qw ∈ unitSphere2 := sphereGraphChart_mem_unitSphere2 k σ_s (by linarith [hw.2.2])
      have hrw_ioo : rw ∈ Ioo (-r₀) r₀ := collarBoostDilation4_rad_mem hr₀ hr_le_r0 hw
      have hrw_9 : rw ∈ Ioo (-r₉) r₉ := by
        have hw1_abs : |w 1| < 3 / 2 := abs_lt.mpr ⟨by linarith [hw.2.1.1], hw.2.1.2⟩
        refine abs_lt.mp ?_
        rw [abs_mul]
        calc |r_star| * |w 1| ≤ (r_reg / 27) * (3 / 2) :=
              mul_le_mul (le_trans hr_abs (min_le_right _ _)) hw1_abs.le (abs_nonneg _) (by positivity)
          _ < r₉ := by dsimp [r₉]; linarith
      have hrw_ne : rw ≠ 0 := mul_ne_zero hr_ne (by linarith [hw.2.1.1])
      have hequiv := boostFrameMat4_rotZ3_equivariant (Ω_rot := Ω_rot) hOpenU hOpen_S2 ha₀ hr₀
        hΦT_zero hΦT_gen hΦZ_sm hΦZ_U hΦZ_zero hΦZ_add hΦZ_gen hFlows hΓ_bds hΓ_ΦZ
        hΨ₀_sm hΨ₀_U hΨ₀_deriv hΨ₀_eq hrot_S2 ψ hrw_ioo (hS2_S2 hqw_S2)
      have hmid : (boostFrameMat4 T Z L₀ Ω_rot Ψ₀ rw qw).transpose *
          pullbackSym2_4 (ΦZ ψ) g (Ψ₀ rw qw) *
          boostFrameMat4 T Z L₀ Ω_rot Ψ₀ rw qw =
          (rotZMat4 ψ).transpose *
            ((boostFrameMat4 T Z L₀ Ω_rot Ψ₀ rw (rotZ3 ψ qw)).transpose *
              g (Ψ₀ rw (rotZ3 ψ qw)) *
              boostFrameMat4 T Z L₀ Ω_rot Ψ₀ rw (rotZ3 ψ qw)) *
            rotZMat4 ψ := by
        unfold pullbackSym2_4
        rw [hΨ₀_eq ψ rw hrw_ioo qw (hS2_S2 hqw_S2)]
        have h1 : (boostFrameMat4 T Z L₀ Ω_rot Ψ₀ rw qw).transpose *
            ((jacobianMat4 (ΦZ ψ) (Ψ₀ rw qw)).transpose * g (Ψ₀ rw (rotZ3 ψ qw)) *
              jacobianMat4 (ΦZ ψ) (Ψ₀ rw qw)) *
            boostFrameMat4 T Z L₀ Ω_rot Ψ₀ rw qw =
            (jacobianMat4 (ΦZ ψ) (Ψ₀ rw qw) * boostFrameMat4 T Z L₀ Ω_rot Ψ₀ rw qw).transpose *
              g (Ψ₀ rw (rotZ3 ψ qw)) *
            (jacobianMat4 (ΦZ ψ) (Ψ₀ rw qw) * boostFrameMat4 T Z L₀ Ω_rot Ψ₀ rw qw) := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        rw [h1, hequiv]
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      have hre_mat :
          (D w).transpose * (boostFrameMat4 T Z L₀ Ω_rot Ψ₀ rw qw).transpose *
            pullbackSym2_4 (ΦZ ψ) g (Ψ₀ rw qw) *
            boostFrameMat4 T Z L₀ Ω_rot Ψ₀ rw qw * D w =
          (D w).transpose *
            ((boostFrameMat4 T Z L₀ Ω_rot Ψ₀ rw qw).transpose *
              pullbackSym2_4 (ΦZ ψ) g (Ψ₀ rw qw) *
              boostFrameMat4 T Z L₀ Ω_rot Ψ₀ rw qw) * D w := by
        simp only [Matrix.mul_assoc]
      rw [hre_mat, hmid]
      have hq'_S2_w : rotZ3 ψ qw ∈ unitSphere2 := by
        change ‖rotZ3 ψ qw‖ = 1
        have hnsq : ‖rotZ3 ψ qw‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq]
          simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
          rw [rotZ3_norm_sq]; exact unitSphere2_sq_sum hqw_S2
        nlinarith [norm_nonneg (rotZ3 ψ qw), hnsq]
      have hD_eq : sphereGraphAdapterMat4 a₀ k σ_s (mkVec4 ψ₀ (w 1) (w 2) (w 3)) = D w := by
        ext i j; dsimp only [D, sphereGraphAdapterMat4]; simp [mkVec4]
      unfold g0ParamEntry
      dsimp only
      rw [hD_eq]
      simp only [mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three]
      rw [rotZMat4_angleModTwoPi ψ, rotZ3_angleModTwoPi ψ]
      have hexp : ((D w).transpose * ((rotZMat4 ψ).transpose *
          ((boostFrameMat4 T Z L₀ Ω_rot Ψ₀ rw (rotZ3 ψ qw)).transpose *
            g (Ψ₀ rw (rotZ3 ψ qw)) *
            boostFrameMat4 T Z L₀ Ω_rot Ψ₀ rw (rotZ3 ψ qw)) * rotZMat4 ψ) * D w) a b =
          ∑ c : Fin 4, ∑ d : Fin 4,
            (rotZMat4 ψ * D w) c a *
            ((boostFrameMat4 T Z L₀ Ω_rot Ψ₀ rw (rotZ3 ψ qw)).transpose *
              g (Ψ₀ rw (rotZ3 ψ qw)) *
              boostFrameMat4 T Z L₀ Ω_rot Ψ₀ rw (rotZ3 ψ qw)) c d *
            (rotZMat4 ψ * D w) d b := by
        have hassoc :
            (D w).transpose * ((rotZMat4 ψ).transpose *
              ((boostFrameMat4 T Z L₀ Ω_rot Ψ₀ rw (rotZ3 ψ qw)).transpose *
                g (Ψ₀ rw (rotZ3 ψ qw)) *
                boostFrameMat4 T Z L₀ Ω_rot Ψ₀ rw (rotZ3 ψ qw)) * rotZMat4 ψ) * D w =
            (rotZMat4 ψ * D w).transpose *
              ((boostFrameMat4 T Z L₀ Ω_rot Ψ₀ rw (rotZ3 ψ qw)).transpose *
                g (Ψ₀ rw (rotZ3 ψ qw)) *
                boostFrameMat4 T Z L₀ Ω_rot Ψ₀ rw (rotZ3 ψ qw)) *
              (rotZMat4 ψ * D w) := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        rw [hassoc]
        exact matrix4_quad_apply _ _ a b
      rw [hexp]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
      rw [hH0_eq rw hrw_9 hrw_ne (rotZ3 ψ qw) hq'_S2_w c d]
    rw [iterPderiv4_congr_z0_zero β hβ_no0
          (contDiffOn_iterPderiv4 isOpen_dilationBox4 hgpb_sm (List.replicate m 0))
          hlifted_sm hslice_eq z_base hzb_box hzb.1,
        iterPderiv4_lift_no_zero β hβ_no0 hH0_u_sm hψ₀_mem z_base hzb_box]
    let n : Fin 5 := ⟨β.length, Nat.lt_succ_of_le hβ_le⟩
    let f : Fin n.1 → Fin 4 := fun i => β.get i
    have h1 := hM0_bd k σ_s a b n f r_star hr_star u_base hu_base_mem
    rw [List.ofFn_get β] at h1
    have hle_sum : M0_fn k σ_s a b n f ≤
        ∑ k' : Fin 3, ∑ σ' : Bool, ∑ a' : Fin 4, ∑ b' : Fin 4,
          ∑ n' : Fin 5, ∑ f' : Fin n'.1 → Fin 4, M0_fn k' σ' a' b' n' f' := by
      refine le_trans (Finset.single_le_sum (f := fun f' : Fin n.1 → Fin 4 => M0_fn k σ_s a b n f')
        (fun f' _ => hM0_nn k σ_s a b n f') (mem_univ f)) ?_
      refine le_trans (Finset.single_le_sum (f := fun n' : Fin 5 => ∑ f' : Fin n'.1 → Fin 4, M0_fn k σ_s a b n' f')
        (fun n' _ => Finset.sum_nonneg fun f' _ => hM0_nn k σ_s a b n' f') (mem_univ n)) ?_
      refine le_trans (Finset.single_le_sum (f := fun b' : Fin 4 => ∑ n' : Fin 5, ∑ f' : Fin n'.1 → Fin 4, M0_fn k σ_s a b' n' f')
        (fun b' _ => Finset.sum_nonneg fun n' _ => Finset.sum_nonneg fun f' _ => hM0_nn k σ_s a b' n' f') (mem_univ b)) ?_
      refine le_trans (Finset.single_le_sum (f := fun a' : Fin 4 => ∑ b' : Fin 4, ∑ n' : Fin 5, ∑ f' : Fin n'.1 → Fin 4, M0_fn k σ_s a' b' n' f')
        (fun a' _ => Finset.sum_nonneg fun b' _ => Finset.sum_nonneg fun n' _ => Finset.sum_nonneg fun f' _ => hM0_nn k σ_s a' b' n' f') (mem_univ a)) ?_
      refine le_trans (Finset.single_le_sum (f := fun σ' : Bool => ∑ a' : Fin 4, ∑ b' : Fin 4, ∑ n' : Fin 5, ∑ f' : Fin n'.1 → Fin 4, M0_fn k σ' a' b' n' f')
        (fun σ' _ => Finset.sum_nonneg fun a' _ => Finset.sum_nonneg fun b' _ => Finset.sum_nonneg fun n' _ => Finset.sum_nonneg fun f' _ => hM0_nn k σ' a' b' n' f') (mem_univ σ_s)) ?_
      exact Finset.single_le_sum (f := fun k' : Fin 3 => ∑ σ' : Bool, ∑ a' : Fin 4, ∑ b' : Fin 4, ∑ n' : Fin 5, ∑ f' : Fin n'.1 → Fin 4, M0_fn k' σ' a' b' n' f')
        (fun k' _ => Finset.sum_nonneg fun σ' _ => Finset.sum_nonneg fun a' _ => Finset.sum_nonneg fun b' _ => Finset.sum_nonneg fun n' _ => Finset.sum_nonneg fun f' _ => hM0_nn k' σ' a' b' n' f') (mem_univ k)
    have hsm_nn : 0 ≤ (1 + |Ω_rot|) ^ 4 *
        (∑ m_idx : Fin 4, ∑ k' : Fin 3, ∑ σ' : Bool, ∑ a' : Fin 4, ∑ b' : Fin 4,
          ∑ n' : Fin 5, ∑ f' : Fin n'.1 → Fin 4, Mm_fn m_idx k' σ' a' b' n' f') :=
      mul_nonneg (by positivity)
        (Finset.sum_nonneg fun m_idx _ => Finset.sum_nonneg fun k' _ => Finset.sum_nonneg fun σ' _ =>
          Finset.sum_nonneg fun a' _ => Finset.sum_nonneg fun b' _ =>
            Finset.sum_nonneg fun n' _ => Finset.sum_nonneg fun f' _ => hMm_nn m_idx k' σ' a' b' n' f')
    dsimp only [B_g]; linarith
  · let m_idx : Fin 4 := ⟨m - 1, by omega⟩
    have hm_eq : m_idx.1 + 1 = m := by dsimp [m_idx]; omega
    let coeff : ℝ := (-Ω_rot) ^ m * (r_star⁻¹) ^ (m + 2)
    have hHm_u_sm : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun u => gmParamEntry g T Z L₀ Ψ₀ Ω_rot a₀ m_idx k σ_s a b (r_star, u)) paramAngleBox4 :=
      (hGm_sm m_idx k σ_s a b).comp (contDiffOn_const.prodMk contDiffOn_id) fun u hu => ⟨hr_in_r2, hu⟩
    have hsub_lifted : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun w : Vec4 => gmParamEntry g T Z L₀ Ψ₀ Ω_rot a₀ m_idx k σ_s a b
          (r_star, mkVec4 ψ₀ (w 1) (w 2) (w 3)))
        dilationBox4 := hHm_u_sm.comp hmk_w_sm.contDiffOn hmk_w_maps
    have hlifted_sm : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun w : Vec4 => coeff * gmParamEntry g T Z L₀ Ψ₀ Ω_rot a₀ m_idx k σ_s a b
          (r_star, mkVec4 ψ₀ (w 1) (w 2) (w 3)))
        dilationBox4 := contDiffOn_const.mul hsub_lifted
    have hslice_eq : ∀ w ∈ dilationBox4, w 0 = 0 →
        iterPderiv4 (List.replicate m 0) (fun v => g_pb v a b) w =
          coeff * gmParamEntry g T Z L₀ Ψ₀ Ω_rot a₀ m_idx k σ_s a b
            (r_star, mkVec4 ψ₀ (w 1) (w 2) (w 3)) := by
      intro w hw hw0
      have hi := hz0_iter w hw
      dsimp only at hi
      rw [hi, hw0, mul_zero, sub_zero]
      set qw := sphereGraphChart k σ_s (w 2) (w 3)
      set rw := r_star * w 1
      have hqw_S2 : qw ∈ unitSphere2 := sphereGraphChart_mem_unitSphere2 k σ_s (by linarith [hw.2.2])
      have hrw_ioo : rw ∈ Ioo (-r₀) r₀ := collarBoostDilation4_rad_mem hr₀ hr_le_r0 hw
      have hw1_ne : w 1 ≠ 0 := by linarith [hw.2.1.1]
      have hrw_ne : rw ≠ 0 := mul_ne_zero hr_ne hw1_ne
      have hequiv := boostFrameMat4_rotZ3_equivariant (Ω_rot := Ω_rot) hOpenU hOpen_S2 ha₀ hr₀
        hΦT_zero hΦT_gen hΦZ_sm hΦZ_U hΦZ_zero hΦZ_add hΦZ_gen hFlows hΓ_bds hΓ_ΦZ
        hΨ₀_sm hΨ₀_U hΨ₀_deriv hΨ₀_eq hrot_S2 ψ hrw_ioo (hS2_S2 hqw_S2)
      have hq'_S2_w : rotZ3 ψ qw ∈ unitSphere2 := by
        change ‖rotZ3 ψ qw‖ = 1
        have hnsq : ‖rotZ3 ψ qw‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq]
          simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
          rw [rotZ3_norm_sq]; exact unitSphere2_sq_sum hqw_S2
        nlinarith [norm_nonneg (rotZ3 ψ qw), hnsq]
      have hMF_scaled := boostFrameMat4_eq_inv_mul_reg_mul_scaled (T := T) (Z := Z) (L₀ := L₀)
        (Ω_rot := Ω_rot) (Ψ₀ := Ψ₀) hrw_ne hq'_S2_w
      have hD_eq : sphereGraphAdapterMat4 a₀ k σ_s (mkVec4 ψ₀ (w 1) (w 2) (w 3)) = D w := by
        ext i j; dsimp only [D, sphereGraphAdapterMat4]; simp [mkVec4]
      unfold gmParamEntry
      dsimp only [coeff]
      rw [hm_eq, hD_eq]
      simp only [mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three]
      rw [rotZMat4_angleModTwoPi ψ, rotZ3_angleModTwoPi ψ]
      unfold pullbackSym2_4
      rw [hΨ₀_eq ψ rw hrw_ioo qw (hS2_S2 hqw_S2)]
      have hprod_mat :
          jacobianMat4 (ΦZ ψ) (Ψ₀ rw qw) * boostFrameMat4 T Z L₀ Ω_rot Ψ₀ rw qw * D w =
          rw⁻¹ • (collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ rw (rotZ3 ψ qw) *
            scaledBoostMat4 rw (rotZ3 ψ qw) * rotZMat4 ψ * D w) := by
        rw [hequiv, hMF_scaled]
        simp only [Matrix.smul_mul, Matrix.mul_assoc]
      have hmat_entry :
          ((D w).transpose * (boostFrameMat4 T Z L₀ Ω_rot Ψ₀ rw qw).transpose *
            ((jacobianMat4 (ΦZ ψ) (Ψ₀ rw qw)).transpose *
              iterLieMetric4 m Z g (Ψ₀ rw (rotZ3 ψ qw)) *
              jacobianMat4 (ΦZ ψ) (Ψ₀ rw qw)) *
            boostFrameMat4 T Z L₀ Ω_rot Ψ₀ rw qw * D w) a b =
          ((jacobianMat4 (ΦZ ψ) (Ψ₀ rw qw) * boostFrameMat4 T Z L₀ Ω_rot Ψ₀ rw qw * D w).transpose *
            iterLieMetric4 m Z g (Ψ₀ rw (rotZ3 ψ qw)) *
            (jacobianMat4 (ΦZ ψ) (Ψ₀ rw qw) * boostFrameMat4 T Z L₀ Ω_rot Ψ₀ rw qw * D w)) a b := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      rw [hmat_entry, hprod_mat]
      simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.smul_apply, smul_eq_mul]
      rw [matrix4_quad_apply]
      have hsc_eq :
          (-Ω_rot * r_star⁻¹) ^ m * (rw⁻¹ * (rw⁻¹ *
            ∑ c : Fin 4, ∑ d : Fin 4,
              (collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ rw (rotZ3 ψ qw) *
                scaledBoostMat4 rw (rotZ3 ψ qw) * rotZMat4 ψ * D w) c a *
              iterLieMetric4 m Z g (Ψ₀ rw (rotZ3 ψ qw)) c d *
              (collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ rw (rotZ3 ψ qw) *
                scaledBoostMat4 rw (rotZ3 ψ qw) * rotZMat4 ψ * D w) d b)) =
          (-Ω_rot) ^ m * (r_star⁻¹) ^ (m + 2) *
            ((w 1)⁻¹ ^ 2 *
              ∑ c : Fin 4, ∑ d : Fin 4,
                (collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ rw (rotZ3 ψ qw) *
                  scaledBoostMat4 rw (rotZ3 ψ qw) * rotZMat4 ψ * D w) c a *
                iterLieMetric4 m Z g (Ψ₀ rw (rotZ3 ψ qw)) c d *
                (collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ rw (rotZ3 ψ qw) *
                  scaledBoostMat4 rw (rotZ3 ψ qw) * rotZMat4 ψ * D w) d b) := by
        set S_val := ∑ c : Fin 4, ∑ d : Fin 4,
          (collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ rw (rotZ3 ψ qw) *
            scaledBoostMat4 rw (rotZ3 ψ qw) * rotZMat4 ψ * D w) c a *
          iterLieMetric4 m Z g (Ψ₀ rw (rotZ3 ψ qw)) c d *
          (collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ rw (rotZ3 ψ qw) *
            scaledBoostMat4 rw (rotZ3 ψ qw) * rotZMat4 ψ * D w) d b
        have hrw_def : rw = r_star * w 1 := rfl
        rw [hrw_def, mul_pow, pow_add]
        field_simp [hr_ne, hw1_ne]
      exact hsc_eq
    rw [iterPderiv4_congr_z0_zero β hβ_no0
          (contDiffOn_iterPderiv4 isOpen_dilationBox4 hgpb_sm (List.replicate m 0))
          hlifted_sm hslice_eq z_base hzb_box hzb.1,
        iterPderiv4_const_mul isOpen_dilationBox4 coeff hsub_lifted β hzb_box,
        iterPderiv4_lift_no_zero β hβ_no0 hHm_u_sm hψ₀_mem z_base hzb_box,
        abs_mul]
    let n : Fin 5 := ⟨β.length, Nat.lt_succ_of_le hβ_le⟩
    let f : Fin n.1 → Fin 4 := fun i => β.get i
    have h1 := hMm_bd m_idx k σ_s a b n f r_star hr_star u_base hu_base_mem
    rw [List.ofFn_get β] at h1
    have hcancel : |coeff| * (Mm_fn m_idx k σ_s a b n f * |r_star| ^ 6) ≤
        (1 + |Ω_rot|) ^ 4 * Mm_fn m_idx k σ_s a b n f := by
      dsimp only [coeff]
      rw [abs_mul, abs_pow, abs_neg, abs_pow, abs_inv]
      have hr_pos : 0 < |r_star| := abs_pos.mpr hr_ne
      have hr_le1 : |r_star| ≤ 1 := le_trans hr_abs hr_geom_le1
      have hpow_cancel : (|r_star|⁻¹) ^ (m + 2) * |r_star| ^ 6 = |r_star| ^ (6 - (m + 2)) := by
        have h6 : (6 : ℕ) = (m + 2) + (6 - (m + 2)) := by omega
        calc (|r_star|⁻¹) ^ (m + 2) * |r_star| ^ 6
            = (|r_star|⁻¹) ^ (m + 2) * (|r_star| ^ (m + 2) * |r_star| ^ (6 - (m + 2))) := by
                rw [← pow_add, ← h6]
          _ = (|r_star|⁻¹ * |r_star|) ^ (m + 2) * |r_star| ^ (6 - (m + 2)) := by
                rw [← mul_assoc, ← mul_pow]
          _ = |r_star| ^ (6 - (m + 2)) := by
                rw [inv_mul_cancel₀ hr_pos.ne', one_pow, one_mul]
      have hr_rem_le1 : |r_star| ^ (6 - (m + 2)) ≤ 1 := pow_le_one₀ hr_pos.le hr_le1
      have hΩ_le : |Ω_rot| ^ m ≤ (1 + |Ω_rot|) ^ 4 := by
        calc |Ω_rot| ^ m ≤ (1 + |Ω_rot|) ^ m :=
              pow_le_pow_left₀ (abs_nonneg _) (by linarith) m
          _ ≤ (1 + |Ω_rot|) ^ 4 :=
              pow_le_pow_right₀ (by linarith [abs_nonneg Ω_rot]) hm_le
      calc |Ω_rot| ^ m * (|r_star|⁻¹) ^ (m + 2) * (Mm_fn m_idx k σ_s a b n f * |r_star| ^ 6)
          = |Ω_rot| ^ m * ((|r_star|⁻¹) ^ (m + 2) * |r_star| ^ 6) * Mm_fn m_idx k σ_s a b n f := by ring
        _ = |Ω_rot| ^ m * |r_star| ^ (6 - (m + 2)) * Mm_fn m_idx k σ_s a b n f := by rw [hpow_cancel]
        _ ≤ ((1 + |Ω_rot|) ^ 4 * 1) * Mm_fn m_idx k σ_s a b n f :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hΩ_le hr_rem_le1 (by positivity) (by positivity))
              (hMm_nn m_idx k σ_s a b n f)
        _ = (1 + |Ω_rot|) ^ 4 * Mm_fn m_idx k σ_s a b n f := by ring
    have hprod_le := le_trans (mul_le_mul_of_nonneg_left h1 (abs_nonneg coeff)) hcancel
    have hle_sum : Mm_fn m_idx k σ_s a b n f ≤
        ∑ m' : Fin 4, ∑ k' : Fin 3, ∑ σ' : Bool, ∑ a' : Fin 4, ∑ b' : Fin 4,
          ∑ n' : Fin 5, ∑ f' : Fin n'.1 → Fin 4, Mm_fn m' k' σ' a' b' n' f' := by
      refine le_trans (Finset.single_le_sum (f := fun f' : Fin n.1 → Fin 4 => Mm_fn m_idx k σ_s a b n f')
        (fun f' _ => hMm_nn m_idx k σ_s a b n f') (mem_univ f)) ?_
      refine le_trans (Finset.single_le_sum (f := fun n' : Fin 5 => ∑ f' : Fin n'.1 → Fin 4, Mm_fn m_idx k σ_s a b n' f')
        (fun n' _ => Finset.sum_nonneg fun f' _ => hMm_nn m_idx k σ_s a b n' f') (mem_univ n)) ?_
      refine le_trans (Finset.single_le_sum (f := fun b' : Fin 4 => ∑ n' : Fin 5, ∑ f' : Fin n'.1 → Fin 4, Mm_fn m_idx k σ_s a b' n' f')
        (fun b' _ => Finset.sum_nonneg fun n' _ => Finset.sum_nonneg fun f' _ => hMm_nn m_idx k σ_s a b' n' f') (mem_univ b)) ?_
      refine le_trans (Finset.single_le_sum (f := fun a' : Fin 4 => ∑ b' : Fin 4, ∑ n' : Fin 5, ∑ f' : Fin n'.1 → Fin 4, Mm_fn m_idx k σ_s a' b' n' f')
        (fun a' _ => Finset.sum_nonneg fun b' _ => Finset.sum_nonneg fun n' _ => Finset.sum_nonneg fun f' _ => hMm_nn m_idx k σ_s a' b' n' f') (mem_univ a)) ?_
      refine le_trans (Finset.single_le_sum (f := fun σ' : Bool => ∑ a' : Fin 4, ∑ b' : Fin 4, ∑ n' : Fin 5, ∑ f' : Fin n'.1 → Fin 4, Mm_fn m_idx k σ' a' b' n' f')
        (fun σ' _ => Finset.sum_nonneg fun a' _ => Finset.sum_nonneg fun b' _ => Finset.sum_nonneg fun n' _ => Finset.sum_nonneg fun f' _ => hMm_nn m_idx k σ' a' b' n' f') (mem_univ σ_s)) ?_
      refine le_trans (Finset.single_le_sum (f := fun k' : Fin 3 => ∑ σ' : Bool, ∑ a' : Fin 4, ∑ b' : Fin 4, ∑ n' : Fin 5, ∑ f' : Fin n'.1 → Fin 4, Mm_fn m_idx k' σ' a' b' n' f')
        (fun k' _ => Finset.sum_nonneg fun σ' _ => Finset.sum_nonneg fun a' _ => Finset.sum_nonneg fun b' _ => Finset.sum_nonneg fun n' _ => Finset.sum_nonneg fun f' _ => hMm_nn m_idx k' σ' a' b' n' f') (mem_univ k)) ?_
      exact Finset.single_le_sum (f := fun m' : Fin 4 => ∑ k' : Fin 3, ∑ σ' : Bool, ∑ a' : Fin 4, ∑ b' : Fin 4, ∑ n' : Fin 5, ∑ f' : Fin n'.1 → Fin 4, Mm_fn m' k' σ' a' b' n' f')
        (fun m' _ => Finset.sum_nonneg fun k' _ => Finset.sum_nonneg fun σ' _ => Finset.sum_nonneg fun a' _ => Finset.sum_nonneg fun b' _ => Finset.sum_nonneg fun n' _ => Finset.sum_nonneg fun f' _ => hMm_nn m' k' σ' a' b' n' f') (mem_univ m_idx)
    have hs0_nn : 0 ≤ ∑ k' : Fin 3, ∑ σ' : Bool, ∑ a' : Fin 4, ∑ b' : Fin 4,
        ∑ n' : Fin 5, ∑ f' : Fin n'.1 → Fin 4, M0_fn k' σ' a' b' n' f' :=
      Finset.sum_nonneg fun k' _ => Finset.sum_nonneg fun σ' _ =>
        Finset.sum_nonneg fun a' _ => Finset.sum_nonneg fun b' _ =>
          Finset.sum_nonneg fun n' _ => Finset.sum_nonneg fun f' _ => hM0_nn k' σ' a' b' n' f'
    have hm_mul := mul_le_mul_of_nonneg_left hle_sum (show 0 ≤ (1 + |Ω_rot|) ^ 4 by positivity)
    dsimp only [B_g]; linarith

/-- **Uniform Boosted-Dilation Chart Curvature, Connection & Null-Generator Bounds (`0 sorry`)**:
On a sub-radius `0 < r_geom ≤ min (1/2) (r_reg / 27)`, for all `r_star ∈ [-r_geom, r_geom] \ {0}`,
all `ψ ∈ ℝ`, all 6 hemisphere charts `(k, σ_s)`, and all `z_base ∈ dilationBaseSlice4`,
`g_pb = pullbackSym2_4 Ξ g` and `L_pb = pullbackVec4 Ξ (r_star • L₀)` satisfy uniform `O(1)` bounds
`C_chart ≥ 1` on `g_pb`, `g_pb⁻¹` (up to `C^3`), `christoffel4 g_pb` (up to `C^3`), `Riem(g_pb)`,
`∇ Riem(g_pb)`, `∇² Riem(g_pb)`, `∇ L_pb`, `∇² L_pb`, and `D_chart, D_chart⁻¹` (up to `C^2`). -/
theorem exists_uniform_collarBoostDilation4_chart_bounds
    {U H : Set Vec4} (hOpenU : IsOpen U)
    {g : Sym2Field4} {T Z L₀ : VecField4} {ΦT ΦZ : ℝ → Vec4 → Vec4}
    {r_aff r_fn Γ_DL : Vec4 → ℝ} {Ψ₀ : ℝ → Vec3 → Vec4}
    {O_S2 O_reg : Set Vec3} (hOpen_S2 : IsOpen O_S2) (hOpen_O : IsOpen O_reg)
    (hO_sub : O_reg ⊆ O_S2) (hS2_O : unitSphere2 ⊆ O_reg)
    (hrot_S2 : ∀ θ : ℝ, MapsTo (rotZ3 θ) O_S2 O_S2)
    (hrot_O : ∀ θ : ℝ, MapsTo (rotZ3 θ) O_reg O_reg)
    {Ω_rot a₀ r₀ r_reg : ℝ}
    (ha₀ : 0 < a₀) (hr₀ : 0 < r₀) (hr_reg : 0 < r_reg) (hr_lt : r_reg ≤ r₀)
    (hg_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) U)
    (hSymmU : ∀ x ∈ U, (g x).IsSymm)
    (hdetU : ∀ x ∈ U, (g x).det ≠ 0)
    (hT_sm : ContDiffOn ℝ (⊤ : ℕ∞) T U)
    (hZ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Z U)
    (hL₀_sm : ContDiffOn ℝ (⊤ : ℕ∞) L₀ U)
    (hra_sm : ContDiffOn ℝ (⊤ : ℕ∞) r_aff U)
    (hrf_sm : ContDiffOn ℝ (⊤ : ℕ∞) r_fn U)
    (hT_kill : IsKillingField4 T g U)
    (hH_ra : H = {x ∈ U | r_aff x = 0})
    (hL₀_cal : ∀ x ∈ H, ∑ μ : Fin 4, L₀ x μ * pderiv4 μ r_aff x = 1)
    (hra_ΦT : ∀ s : ℝ, ∀ x ∈ U, r_aff (ΦT s x) = r_aff x)
    (hra_ΦZ : ∀ θ : ℝ, ∀ x ∈ U, r_aff (ΦZ θ x) = r_aff x)
    (hΦT_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry ΦT) ((Set.univ : Set ℝ) ×ˢ U))
    (hΦT_U : ∀ s : ℝ, MapsTo (ΦT s) U U)
    (hΦT_zero : ∀ x ∈ U, ΦT 0 x = x)
    (hΦT_add : ∀ s₁ s₂ : ℝ, ∀ x ∈ U, ΦT (s₁ + s₂) x = ΦT s₁ (ΦT s₂ x))
    (hΦT_gen : ∀ x ∈ U, ∀ σ : Fin 4, HasDerivAt (fun s => ΦT s x σ) (T x σ) 0)
    (hΦZ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry ΦZ) ((Set.univ : Set ℝ) ×ˢ U))
    (hΦZ_U : ∀ θ : ℝ, MapsTo (ΦZ θ) U U)
    (hΦZ_zero : ∀ x ∈ U, ΦZ 0 x = x)
    (hΦZ_add : ∀ θ₁ θ₂ : ℝ, ∀ x ∈ U, ΦZ (θ₁ + θ₂) x = ΦZ θ₁ (ΦZ θ₂ x))
    (hΦZ_gen : ∀ x ∈ U, ∀ σ : Fin 4, HasDerivAt (fun θ => ΦZ θ x σ) (Z x σ) 0)
    (hFlows : ∀ s θ : ℝ, ∀ x ∈ U, ΦT s (ΦZ θ x) = ΦZ θ (ΦT s x))
    (hΓ_bds : ∀ x ∈ U, a₀ ^ 2 ≤ Γ_DL x ∧ Γ_DL x ≤ 2 * a₀ ^ 2)
    (hΓ_ΦZ : ∀ θ : ℝ, ∀ x ∈ U, Γ_DL (ΦZ θ x) = Γ_DL x)
    (hΓ_nhek : ∀ q ∈ unitSphere2, Γ_DL (Ψ₀ 0 q) = a₀ ^ 2 * (1 + (q 2) ^ 2))
    (hL₀_Z : ∀ x ∈ U, lieBracket4 L₀ Z x = 0)
    (hL₀_T : ∀ x ∈ U, lieBracket4 L₀ T x = 0)
    (hKL₀_H : ∀ x ∈ H, bilinForm4 (g x) (T x - Ω_rot • Z x) (L₀ x) = 1)
    (hK_null : ∀ x ∈ H, quadForm4 (g x) (T x - Ω_rot • Z x) = 0)
    (hK_geod : ∀ x ∈ H, covDerivVec4 g (fun z => T z - Ω_rot • Z z) (fun z => T z - Ω_rot • Z z) x = 0)
    (hK_norm : ∀ x ∈ H, ∃ α : ℝ, α ≠ 0 ∧
      ∀ ν : Fin 4, (∑ μ : Fin 4, g x μ ν * (T x - Ω_rot • Z x) μ) = α * pderiv4 ν r_fn x)
    (hΨ₀_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Ψ₀) (Ioo (-r₀) r₀ ×ˢ O_S2))
    (hΨ₀_U : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, Ψ₀ r q ∈ U)
    (hΨ₀_H : ∀ q ∈ O_S2, Ψ₀ 0 q ∈ H)
    (hΨ₀_rf : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, r_fn (Ψ₀ r q) = r)
    (hΨ₀_deriv : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2,
      HasDerivAt (fun s => Ψ₀ s q) (Γ_DL (Ψ₀ 0 q) • L₀ (Ψ₀ r q)) r)
    (hΨ₀_eq : ∀ θ : ℝ, ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, ΦZ θ (Ψ₀ r q) = Ψ₀ r (rotZ3 θ q))
    (hjets1 : ∀ j : ℕ, ∀ x ∈ H, ∀ μ ν : Fin 4,
      iterLieScalar4 j L₀ (fun z => lieDerivMetric4 Z g z μ ν) x = 0)
    (hdet_M : ∀ r ∈ Ioo (-r_reg) r_reg, ∀ q ∈ O_reg,
      (collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ r q).det ≠ 0)
    (hM_sm_reg : ∀ μ a : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × Vec3 => collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ p.1 p.2 μ a)
      (Ioo (-r_reg) r_reg ×ˢ O_reg)) :
    ∃ (r_geom C_chart : ℝ),
      0 < r_geom ∧
      r_geom ≤ min (1 / 2) (r_reg / 27) ∧
      1 ≤ C_chart ∧
      ∀ {r_star : ℝ}, r_star ∈ Icc (-r_geom) r_geom → r_star ≠ 0 →
        ∀ (ψ : ℝ) (k : Fin 3) (σ_s : Bool) {z_base : Vec4}, z_base ∈ dilationBaseSlice4 →
          let Ξ := collarBoostDilation4 ΦT ΦZ Ψ₀ Ω_rot k σ_s ψ r_star
          let g_pb := pullbackSym2_4 Ξ g
          let L_pb := pullbackVec4 Ξ (fun x => r_star • L₀ x)
          let D := sphereGraphAdapterMat4 a₀ k σ_s
          let q := sphereGraphChart k σ_s (z_base 2) (z_base 3)
          ContDiffOn ℝ (⊤ : ℕ∞) Ξ dilationBox4 ∧
          MapsTo Ξ dilationBox4 U ∧
          (∀ w ∈ dilationBox4,
            (jacobianMat4 Ξ w).det ≠ 0 ∧ (g_pb w).IsSymm ∧ (g_pb w).det ≠ 0) ∧
          (∀ w ∈ dilationBox4,
            L_pb w = mkVec4 0 ((a₀ ^ 2 * (1 + (sphereGraphChart k σ_s (w 2) (w 3) 2) ^ 2))⁻¹) 0 0) ∧
          Ξ z_base = ΦZ ψ (Ψ₀ r_star q) ∧
          jacobianMat4 Ξ z_base = collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r_star q ψ * D z_base ∧
          (∀ a b : Fin 4, ∀ α : List (Fin 4), α.length ≤ 2 →
            |iterPderiv4 α (fun w => D w a b) z_base| ≤ C_chart ∧
            |iterPderiv4 α (fun w => (D w)⁻¹ a b) z_base| ≤ C_chart) ∧
          (∀ a b : Fin 4, |g_pb z_base a b| ≤ C_chart ∧ |(g_pb z_base)⁻¹ a b| ≤ C_chart) ∧
          (∀ a b : Fin 4, ∀ α : List (Fin 4), α.length ≤ 3 →
            |iterPderiv4 α (fun w => (g_pb w)⁻¹ a b) z_base| ≤ C_chart) ∧
          (∀ s a b : Fin 4, ∀ α : List (Fin 4), α.length ≤ 3 →
            |iterPderiv4 α (fun w => christoffel4 g_pb w s a b) z_base| ≤ C_chart) ∧
          (∀ s r m n : Fin 4, |riemann4 g_pb z_base s r m n| ≤ C_chart) ∧
          (∀ a s r m n : Fin 4, |covDeriv13_4 g_pb (riemann4 g_pb) z_base a s r m n| ≤ C_chart) ∧
          (∀ b a s r m n : Fin 4,
            |covDeriv14_4 g_pb (covDeriv13_4 g_pb (riemann4 g_pb)) z_base b a s r m n| ≤ C_chart) ∧
          (∀ a μ : Fin 4, |covDerivVec10_4 g_pb L_pb z_base a μ| ≤ C_chart) ∧
          (∀ b a μ : Fin 4, |covDeriv2Vec10_4 g_pb L_pb z_base b a μ| ≤ C_chart) := by
  have hS2_S2 : unitSphere2 ⊆ O_S2 := Subset.trans hS2_O hO_sub
  let r_geom : ℝ := min (1 / 2) (r_reg / 27)
  have hr_geom_pos : 0 < r_geom := lt_min (by norm_num) (by positivity)
  have hr_geom_lt_reg : r_geom < r_reg :=
    lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hr_geom_le_r0 : r_geom ≤ r₀ / 2 := le_trans (min_le_right _ _) (by linarith)
  rcases exists_uniform_sphereGraphAdapterMat4_bounds ha₀ with ⟨C_ad, hCad_ge1, hCad_bd⟩
  rcases exists_smooth_boosted_m0_metric_on_shell hOpenU hOpen_S2 hOpen_O hO_sub hS2_O
      hr₀ hr_reg hr_lt hg_sm hSymmU hdetU hT_sm hZ_sm hL₀_sm hrf_sm
      hH_ra hra_ΦT hra_ΦZ hΦT_sm hΦT_U hΦT_zero hΦT_gen hΦZ_U hΦZ_zero hΦZ_gen
      hL₀_Z hL₀_T hKL₀_H hK_null hK_geod hK_norm
      hΨ₀_sm hΨ₀_U hΨ₀_H hΨ₀_rf hΨ₀_deriv hM_sm_reg with
    ⟨H0_entry, hH0_sm, hH0_eq⟩
  rcases exists_collarBoostDilation4_metric_deriv_bound hOpenU hOpen_S2 hO_sub hS2_O
      hrot_S2 hrot_O ha₀ hr₀ hr_reg hr_lt hg_sm hZ_sm hL₀_sm hra_sm hT_kill hH_ra hL₀_cal
      hΦT_sm hΦT_U hΦT_zero hΦT_add hΦT_gen hΦZ_sm hΦZ_U hΦZ_zero hΦZ_add hΦZ_gen hFlows
      hΓ_bds hΓ_ΦZ hΓ_nhek hL₀_T hΨ₀_sm hΨ₀_U hΨ₀_H hΨ₀_deriv hΨ₀_eq hjets1 hM_sm_reg
      H0_entry hH0_sm hH0_eq with
    ⟨B_g, hBg_ge1, hBg_bd⟩
  let L_mod : Fin 3 → Bool → VecField4 := fun k σ_s w =>
    mkVec4 0 ((a₀ ^ 2 * (1 + (sphereGraphChart k σ_s (w 2) (w 3) 2) ^ 2))⁻¹) 0 0
  have hLmod_sm : ∀ (k : Fin 3) (σ_s : Bool) (μ : Fin 4),
      ContDiffOn ℝ (⊤ : ℕ∞) (fun w => L_mod k σ_s w μ) dilationBox4 := by
    intro k σ_s μ
    have hq2 : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun w : Vec4 => sphereGraphChart k σ_s (w 2) (w 3) 2) dilationBox4 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp_contDiffOn
        (contDiffOn_sphereGraph_on_box k σ_s).1
    have hΓinv : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun w : Vec4 => (a₀ ^ 2 * (1 + (sphereGraphChart k σ_s (w 2) (w 3) 2) ^ 2))⁻¹)
        dilationBox4 :=
      (contDiffOn_const.mul (contDiffOn_const.add (hq2.pow 2))).inv fun w _ => by positivity
    fin_cases μ <;> dsimp only [L_mod] <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three]
    · exact contDiffOn_const
    · exact hΓinv
    · exact contDiffOn_const
    · exact contDiffOn_const
  have hBL_pt : ∀ (k : Fin 3) (σ_s : Bool) (μ : Fin 4) (n : Fin 3) (f : Fin n.1 → Fin 4),
      ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ dilationBaseSlice4,
        |iterPderiv4 (List.ofFn f) (fun w => L_mod k σ_s w μ) z| ≤ M := by
    intro k σ_s μ n f
    have hc := (contDiffOn_iterPderiv4 isOpen_dilationBox4 (hLmod_sm k σ_s μ)
      (List.ofFn f)).continuousOn.mono dilationBaseSlice4_subset_dilationBox4
    rcases isCompact_dilationBaseSlice4.exists_isMaxOn nonempty_dilationBaseSlice4
      (continuous_abs.comp_continuousOn hc) with ⟨zm, _, hmax⟩
    exact ⟨_, abs_nonneg _, fun z hz => hmax hz⟩
  choose ML_fn hML_nn hML_bd using hBL_pt
  let B_L : ℝ := 1 + ∑ k : Fin 3, ∑ σ_s : Bool, ∑ μ : Fin 4,
    ∑ n : Fin 3, ∑ f : Fin n.1 → Fin 4, ML_fn k σ_s μ n f
  have hBL_ge1 : 1 ≤ B_L := by
    dsimp only [B_L]
    have hnn : 0 ≤ ∑ k : Fin 3, ∑ σ_s : Bool, ∑ μ : Fin 4,
        ∑ n : Fin 3, ∑ f : Fin n.1 → Fin 4, ML_fn k σ_s μ n f :=
      Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun σ_s _ =>
        Finset.sum_nonneg fun μ _ => Finset.sum_nonneg fun n _ =>
          Finset.sum_nonneg fun f _ => hML_nn k σ_s μ n f
    linarith
  have hBL_all : ∀ (k : Fin 3) (σ_s : Bool) (z : Vec4), z ∈ dilationBaseSlice4 →
      ∀ (μ : Fin 4) (α : List (Fin 4)), α.length ≤ 2 →
        |iterPderiv4 α (fun w => L_mod k σ_s w μ) z| ≤ B_L := by
    intro k σ_s z hz μ α hα
    let n : Fin 3 := ⟨α.length, Nat.lt_succ_of_le hα⟩
    let f : Fin n.1 → Fin 4 := fun i => α.get i
    have h1 := hML_bd k σ_s μ n f z hz
    rw [List.ofFn_get α] at h1
    have hle : ML_fn k σ_s μ n f ≤ ∑ k' : Fin 3, ∑ σ' : Bool, ∑ μ' : Fin 4,
        ∑ n' : Fin 3, ∑ f' : Fin n'.1 → Fin 4, ML_fn k' σ' μ' n' f' := by
      refine le_trans (Finset.single_le_sum (f := fun f' : Fin n.1 → Fin 4 => ML_fn k σ_s μ n f')
        (fun f' _ => hML_nn k σ_s μ n f') (mem_univ f)) ?_
      refine le_trans (Finset.single_le_sum (f := fun n' : Fin 3 => ∑ f' : Fin n'.1 → Fin 4, ML_fn k σ_s μ n' f')
        (fun n' _ => Finset.sum_nonneg fun f' _ => hML_nn k σ_s μ n' f') (mem_univ n)) ?_
      refine le_trans (Finset.single_le_sum (f := fun μ' : Fin 4 => ∑ n' : Fin 3, ∑ f' : Fin n'.1 → Fin 4, ML_fn k σ_s μ' n' f')
        (fun μ' _ => Finset.sum_nonneg fun n' _ => Finset.sum_nonneg fun f' _ => hML_nn k σ_s μ' n' f') (mem_univ μ)) ?_
      refine le_trans (Finset.single_le_sum (f := fun σ' : Bool => ∑ μ' : Fin 4, ∑ n' : Fin 3, ∑ f' : Fin n'.1 → Fin 4, ML_fn k σ' μ' n' f')
        (fun σ' _ => Finset.sum_nonneg fun μ' _ => Finset.sum_nonneg fun n' _ => Finset.sum_nonneg fun f' _ => hML_nn k σ' μ' n' f') (mem_univ σ_s)) ?_
      exact Finset.single_le_sum (f := fun k' : Fin 3 => ∑ σ' : Bool, ∑ μ' : Fin 4, ∑ n' : Fin 3, ∑ f' : Fin n'.1 → Fin 4, ML_fn k' σ' μ' n' f')
        (fun k' _ => Finset.sum_nonneg fun σ' _ => Finset.sum_nonneg fun μ' _ => Finset.sum_nonneg fun n' _ => Finset.sum_nonneg fun f' _ => hML_nn k' σ' μ' n' f') (mem_univ k)
    dsimp only [B_L]; linarith
  have hS2_comp : IsCompact unitSphere2 := by
    have heq : unitSphere2 = Metric.sphere (0 : Vec3) 1 := by ext v; simp [unitSphere2]
    rw [heq]; exact isCompact_sphere (0 : Vec3) 1
  have hS2_ne : unitSphere2.Nonempty :=
    ⟨sphereChart2 0 0, sphereChart2_mem_unitSphere2 (by norm_num) 0⟩
  have hK_det_comp : IsCompact (Icc (-r_geom) r_geom ×ˢ unitSphere2) :=
    isCompact_Icc.prod hS2_comp
  have hK_det_ne : (Icc (-r_geom) r_geom ×ˢ unitSphere2).Nonempty := by
    rcases hS2_ne with ⟨q₀, hq₀⟩
    exact ⟨(0, q₀), ⟨by linarith, by linarith⟩, hq₀⟩
  let detProd : ℝ × Vec3 → ℝ := fun p =>
    (collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ p.1 p.2).det ^ 2 * |(g (Ψ₀ p.1 p.2)).det|
  have hK_sub_reg : Icc (-r_geom) r_geom ×ˢ unitSphere2 ⊆ Ioo (-r_reg) r_reg ×ˢ O_reg :=
    Set.prod_mono (fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩) hS2_O
  have hK_sub_S2 : Icc (-r_geom) r_geom ×ˢ unitSphere2 ⊆ Ioo (-r₀) r₀ ×ˢ O_S2 :=
    Subset.trans hK_sub_reg (Set.prod_mono (fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩) hO_sub)
  have hdetProd_cont : ContinuousOn detProd (Icc (-r_geom) r_geom ×ˢ unitSphere2) := by
    have hcM := ((contDiffOn_prod_matrix4_det hM_sm_reg).pow 2).continuousOn.mono hK_sub_reg
    have hcg : ContinuousOn (fun p : ℝ × Vec3 => |(g (Ψ₀ p.1 p.2)).det|)
        (Icc (-r_geom) r_geom ×ˢ unitSphere2) := by
      have hg_det_sm := contDiffOn_matrix4_det hg_sm
      exact continuous_abs.comp_continuousOn
        (hg_det_sm.continuousOn.comp (hΨ₀_sm.continuousOn.mono hK_sub_S2)
          fun p hp => hΨ₀_U p.1 (hK_sub_S2 hp).1 p.2 (hK_sub_S2 hp).2)
    exact hcM.mul hcg
  rcases hK_det_comp.exists_isMinOn hK_det_ne hdetProd_cont with ⟨p_min, hp_min, hdet_min⟩
  have hc0_pos : 0 < detProd p_min := by
    dsimp only [detProd]
    have h1 : (collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ p_min.1 p_min.2).det ≠ 0 :=
      hdet_M p_min.1 (hK_sub_reg hp_min).1 p_min.2 (hK_sub_reg hp_min).2
    have h2 : (g (Ψ₀ p_min.1 p_min.2)).det ≠ 0 :=
      hdetU _ (hΨ₀_U p_min.1 (hK_sub_S2 hp_min).1 p_min.2 (hK_sub_S2 hp_min).2)
    exact mul_pos (sq_pos_of_ne_zero h1) (abs_pos.mpr h2)
  let c_lo : ℝ := min 1 (a₀ ^ 4 * detProd p_min)
  have hclo_pos : 0 < c_lo := lt_min zero_lt_one (by positivity)
  have hclo_le1 : c_lo ≤ 1 := min_le_left _ _
  let C_int := intrinsicGeomBound c_lo B_g B_L
  let C_chart := max C_ad (max 1 C_int)
  refine ⟨r_geom, C_chart, hr_geom_pos, le_rfl, le_max_of_le_left hCad_ge1, ?_⟩
  intro r_star hr_star hr_ne ψ k σ_s z_base hzb Ξ g_pb L_pb D q
  have hr_abs : |r_star| ≤ r_geom := abs_le.mpr hr_star
  have hr_le_r0 : |r_star| ≤ r₀ / 2 := le_trans hr_abs hr_geom_le_r0
  have hΞ_sm := contDiffOn_collarBoostDilation4 (Ω_rot := Ω_rot) hS2_S2 hr₀
    hΦT_sm hΦZ_sm hΦZ_U hΨ₀_sm hΨ₀_U k σ_s ψ hr_le_r0
  have hΞ_maps := mapsTo_collarBoostDilation4 (Ω_rot := Ω_rot) hS2_S2 hr₀
    hΦT_U hΦZ_U hΨ₀_U k σ_s ψ hr_le_r0
  have hJP := jacobianMat4_and_pullbackVec4_collarBoostDilation4_eq (Ω_rot := Ω_rot)
    hOpenU hOpen_S2 hS2_S2 ha₀ hr₀
    hL₀_sm hL₀_T hΦT_sm hΦT_U hΦT_zero hΦT_add hΦT_gen
    hΦZ_sm hΦZ_U hΦZ_zero hΦZ_add hΦZ_gen hFlows hΓ_bds hΓ_ΦZ hΓ_nhek
    hΨ₀_sm hΨ₀_U hΨ₀_deriv hΨ₀_eq hrot_S2 k σ_s ψ hr_ne hr_le_r0
  have hdet_M_box : ∀ w ∈ dilationBox4,
      (collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ (r_star * w 1)
        (sphereGraphChart k σ_s (w 2) (w 3))).det ≠ 0 := by
    intro w hw
    have hw_rad : r_star * w 1 ∈ Ioo (-r_reg) r_reg := by
      have hw1_abs : |w 1| < 3 / 2 := abs_lt.mpr ⟨by linarith [hw.2.1.1], hw.2.1.2⟩
      refine abs_lt.mp ?_
      rw [abs_mul]
      calc |r_star| * |w 1| ≤ (r_reg / 27) * (3 / 2) :=
            mul_le_mul (le_trans hr_abs (min_le_right _ _)) hw1_abs.le (abs_nonneg _) (by positivity)
        _ < r_reg := by linarith
    exact hdet_M _ hw_rad _ (hS2_O (sphereGraphChart_mem_unitSphere2 k σ_s (by linarith [hw.2.2])))
  have hJ_gpb_box : ∀ w ∈ dilationBox4,
      (jacobianMat4 Ξ w).det ≠ 0 ∧ (g_pb w).IsSymm ∧ (g_pb w).det ≠ 0 := by
    intro w hw
    have hj := hJP.1 w hw
    dsimp only at hj
    set qw := sphereGraphChart k σ_s (w 2) (w 3)
    set rw := r_star * w 1
    set sw := r_star⁻¹ * w 0
    set θw := ψ - Ω_rot * r_star⁻¹ * w 0
    have hqw_S2 : qw ∈ unitSphere2 := sphereGraphChart_mem_unitSphere2 k σ_s (by linarith [hw.2.2])
    have hrw_ioo : rw ∈ Ioo (-r₀) r₀ := collarBoostDilation4_rad_mem hr₀ hr_le_r0 hw
    have hpw0 : Ψ₀ rw qw ∈ U := hΨ₀_U rw hrw_ioo qw (hS2_S2 hqw_S2)
    have hpw1 : ΦZ θw (Ψ₀ rw qw) ∈ U := hΦZ_U θw hpw0
    have hJT_det : (jacobianMat4 (ΦT sw) (ΦZ θw (Ψ₀ rw qw))).det ≠ 0 := fun h0 => by
      have h := congr_arg Matrix.det
        (flow_jacobianMat4_mul_inv_on hOpenU hΦT_sm hΦT_U hΦT_zero hΦT_add hpw1 sw)
      rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h; exact zero_ne_one h
    have hJZ_det : (jacobianMat4 (ΦZ θw) (Ψ₀ rw qw)).det ≠ 0 := fun h0 => by
      have h := congr_arg Matrix.det
        (flow_jacobianMat4_mul_inv_on hOpenU hΦZ_sm hΦZ_U hΦZ_zero hΦZ_add hpw0 θw)
      rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h; exact zero_ne_one h
    have hMF_det : (boostFrameMat4 T Z L₀ Ω_rot Ψ₀ rw qw).det ≠ 0 := by
      unfold boostFrameMat4
      rw [Matrix.det_mul, boostScaleMat4_det_eq_one (mul_ne_zero hr_ne (by linarith [hw.2.1.1])) hqw_S2, mul_one]
      exact hdet_M_box w hw
    have hJ_ne : (jacobianMat4 Ξ w).det ≠ 0 := by
      rw [hj, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero hJT_det hJZ_det) hMF_det)
        (sphereGraphAdapterMat4_det_ne_zero ha₀ k σ_s hw)
    have hg_prop := pullbackSym2_4_symm_and_det_and_inv
      (hSymmU _ (hΞ_maps hw)) (hdetU _ (hΞ_maps hw)) hJ_ne
    exact ⟨hJ_ne, hg_prop.1, hg_prop.2.1⟩
  have hLpb_eq : ∀ w ∈ dilationBox4, L_pb w = L_mod k σ_s w :=
    fun w hw => hJP.2.2 w hw (hdet_M_box w hw)
  have hgpb_sm : ∀ a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun w => g_pb w a b) dilationBox4 := by
    intro a b
    have hJ_sm := contDiffOn_jacobianMat4 isOpen_dilationBox4 hΞ_sm
    have hfn : (fun w => g_pb w a b) = fun w =>
        ∑ μ : Fin 4, ∑ ν : Fin 4, jacobianMat4 Ξ w μ a * g (Ξ w) μ ν * jacobianMat4 Ξ w ν b := by
      ext w; change ((jacobianMat4 Ξ w).transpose * g (Ξ w) * jacobianMat4 Ξ w) a b = _
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]; ring
    rw [hfn]
    exact ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
      ((hJ_sm μ a).mul ((hg_sm μ ν).comp hΞ_sm hΞ_maps)).mul (hJ_sm ν b)
  have hLpb_sm : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun w => L_pb w μ) dilationBox4 :=
    fun μ => (hLmod_sm k σ_s μ).congr fun w hw => congr_arg (fun v : Vec4 => v μ) (hLpb_eq w hw)
  have hzb_box : z_base ∈ dilationBox4 := dilationBaseSlice4_subset_dilationBox4 hzb
  have hbase := hJP.2.1 z_base hzb
  have hq_S2 : q ∈ unitSphere2 := sphereGraphChart_mem_unitSphere2 k σ_s (by linarith [hzb.2.2])
  have hq'_S2 : rotZ3 ψ q ∈ unitSphere2 := by
    change ‖rotZ3 ψ q‖ = 1
    have hnsq : ‖rotZ3 ψ q‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
      rw [rotZ3_norm_sq]; exact unitSphere2_sq_sum hq_S2
    nlinarith [norm_nonneg (rotZ3 ψ q), hnsq]
  have hr_ioo_r0 : r_star ∈ Ioo (-r₀) r₀ :=
    ⟨by linarith [hr_star.1], by linarith [hr_star.2]⟩
  have hclo_at_base : c_lo ≤ |(g_pb z_base).det| := by
    unfold g_pb pullbackSym2_4
    dsimp only [Ξ]
    rw [hbase.1, hbase.2, hΨ₀_eq ψ r_star hr_ioo_r0 q (hS2_S2 hq_S2)]
    unfold collarPhaseFrameMat4 boostFrameMat4
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
        Matrix.det_mul, Matrix.det_mul, Matrix.det_mul,
        boostScaleMat4_det_eq_one hr_ne hq'_S2, rotZMat4_det ψ, mul_one, mul_one]
    have hdet_sq_eq :
        |((collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ r_star (rotZ3 ψ q)).det * (D z_base).det) *
          (g (Ψ₀ r_star (rotZ3 ψ q))).det *
          ((collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ r_star (rotZ3 ψ q)).det * (D z_base).det)| =
        (D z_base).det ^ 2 * detProd (r_star, rotZ3 ψ q) := by
      dsimp only [detProd]
      have hre : ((collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ r_star (rotZ3 ψ q)).det * (D z_base).det) *
          (g (Ψ₀ r_star (rotZ3 ψ q))).det *
          ((collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ r_star (rotZ3 ψ q)).det * (D z_base).det) =
          ((D z_base).det ^ 2 * (collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ r_star (rotZ3 ψ q)).det ^ 2) *
            (g (Ψ₀ r_star (rotZ3 ψ q))).det := by ring
      rw [hre, abs_mul, abs_of_nonneg (by positivity)]
      ring
    rw [hdet_sq_eq]
    have hD_lo : a₀ ^ 4 ≤ (D z_base).det ^ 2 := by
      rw [sphereGraphAdapterMat4_det_sq k σ_s hzb_box]
      have hnum : a₀ ^ 4 ≤ (a₀ ^ 2 * (1 + (q 2) ^ 2)) ^ 2 := by
        have h1 : a₀ ^ 2 ≤ a₀ ^ 2 * (1 + (q 2) ^ 2) := by nlinarith [sq_nonneg a₀, sq_nonneg (q 2)]
        nlinarith [sq_nonneg a₀, h1]
      have hden_pos : 0 < 1 - (z_base 2) ^ 2 - (z_base 3) ^ 2 := by linarith [hzb.2.2]
      have hden_le1 : 1 - (z_base 2) ^ 2 - (z_base 3) ^ 2 ≤ 1 := by
        nlinarith [sq_nonneg (z_base 2), sq_nonneg (z_base 3)]
      rw [le_div_iff₀ hden_pos]
      nlinarith [show 0 ≤ a₀ ^ 4 by positivity]
    have hM_lo : detProd p_min ≤ detProd (r_star, rotZ3 ψ q) :=
      hdet_min ⟨hr_star, hq'_S2⟩
    refine le_trans (min_le_right _ _) ?_
    exact mul_le_mul hD_lo hM_lo hc0_pos.le (by positivity)
  have hgb_at_base : ∀ a b : Fin 4, ∀ α : List (Fin 4), α.length ≤ 4 →
      |iterPderiv4 α (fun w => g_pb w a b) z_base| ≤ B_g :=
    fun a b α hα => hBg_bd hr_star hr_ne ψ k σ_s hzb a b α hα
  have hLb_at_base : ∀ μ : Fin 4, ∀ α : List (Fin 4), α.length ≤ 2 →
      |iterPderiv4 α (fun w => L_pb w μ) z_base| ≤ B_L := by
    intro μ α hα
    have hev : (fun w => L_pb w μ) =ᶠ[nhds z_base] fun w => L_mod k σ_s w μ := by
      filter_upwards [isOpen_dilationBox4.mem_nhds hzb_box] with w hw
      exact congr_arg (fun v : Vec4 => v μ) (hLpb_eq w hw)
    rw [iterPderiv4_congr_nhds α hev]
    exact hBL_all k σ_s z_base hzb μ α hα
  have hint := intrinsic_curvature_and_vec_bounds_of_metric_iterPderiv4
    isOpen_dilationBox4 hgpb_sm (fun w hw => (hJ_gpb_box w hw).2.2) hLpb_sm hzb_box
    hclo_pos hclo_le1 hclo_at_base hBg_ge1 hBL_ge1 hgb_at_base hLb_at_base
  have hCad_le : C_ad ≤ C_chart := le_max_left _ _
  have hCint_le : C_int ≤ C_chart := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨hΞ_sm, hΞ_maps, hJ_gpb_box, hLpb_eq, hbase.1, hbase.2,
    fun a b α hα => ⟨le_trans (hCad_bd k σ_s z_base hzb a b α hα).1 hCad_le,
                     le_trans (hCad_bd k σ_s z_base hzb a b α hα).2 hCad_le⟩,
    fun a b => ⟨le_trans (hint.1 a b).1 hCint_le, le_trans (hint.1 a b).2 hCint_le⟩,
    fun a b α hα => le_trans (hint.2.1 a b α hα) hCint_le,
    fun s a b α hα => le_trans (hint.2.2.2.1 s a b α hα) hCint_le,
    fun s r m n => le_trans (hint.2.2.2.2.1 s r m n) hCint_le,
    fun a s r m n => le_trans (hint.2.2.2.2.2.1 a s r m n) hCint_le,
    fun b a s r m n => le_trans (hint.2.2.2.2.2.2.1 b a s r m n) hCint_le,
    fun a μ => le_trans (hint.2.2.2.2.2.2.2.1 a μ) hCint_le,
    fun b a μ => le_trans (hint.2.2.2.2.2.2.2.2 b a μ) hCint_le⟩

private lemma sum_change_1 (K : Fin 4 → ℝ) (M : Fin 4 → Fin 4 → ℝ) (u : Fin 4 → ℝ) :
    ∑ α : Fin 4, (∑ a : Fin 4, M α a * u a) * K α =
      ∑ a : Fin 4, u a * (∑ α : Fin 4, M α a * K α) := by
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun α _ => by ring

private lemma sum_change_2 (T : Fin 4 → Fin 4 → ℝ)
    (M1 M2 : Fin 4 → Fin 4 → ℝ) (u1 u2 : Fin 4 → ℝ) :
    (∑ α1 : Fin 4, ∑ α2 : Fin 4,
      (∑ a1 : Fin 4, M1 α1 a1 * u1 a1) * (∑ a2 : Fin 4, M2 α2 a2 * u2 a2) * T α1 α2) =
    ∑ a1 : Fin 4, ∑ a2 : Fin 4,
      u1 a1 * u2 a2 * (∑ α1 : Fin 4, ∑ α2 : Fin 4, M1 α1 a1 * M2 α2 a2 * T α1 α2) := by
  trans (∑ α1 : Fin 4, (∑ a1 : Fin 4, M1 α1 a1 * u1 a1) *
    (∑ a2 : Fin 4, u2 a2 * (∑ α2 : Fin 4, M2 α2 a2 * T α1 α2)))
  · refine Finset.sum_congr rfl fun α1 _ => ?_
    rw [← sum_change_1 (T α1) M2 u2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α2 _ => by ring
  · rw [sum_change_1 _ M1 u1]
    refine Finset.sum_congr rfl fun a1 _ => ?_
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a2 _ => Finset.sum_congr rfl fun α1 _ =>
      Finset.sum_congr rfl fun α2 _ => by ring

private lemma sum_change_3 (T : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (M1 M2 M3 : Fin 4 → Fin 4 → ℝ) (u1 u2 u3 : Fin 4 → ℝ) :
    (∑ α1 : Fin 4, ∑ α2 : Fin 4, ∑ α3 : Fin 4,
      (∑ a1 : Fin 4, M1 α1 a1 * u1 a1) * (∑ a2 : Fin 4, M2 α2 a2 * u2 a2) *
        (∑ a3 : Fin 4, M3 α3 a3 * u3 a3) * T α1 α2 α3) =
    ∑ a1 : Fin 4, ∑ a2 : Fin 4, ∑ a3 : Fin 4,
      u1 a1 * u2 a2 * u3 a3 *
        (∑ α1 : Fin 4, ∑ α2 : Fin 4, ∑ α3 : Fin 4,
          M1 α1 a1 * M2 α2 a2 * M3 α3 a3 * T α1 α2 α3) := by
  trans (∑ α1 : Fin 4, (∑ a1 : Fin 4, M1 α1 a1 * u1 a1) *
    (∑ a2 : Fin 4, ∑ a3 : Fin 4, u2 a2 * u3 a3 *
      (∑ α2 : Fin 4, ∑ α3 : Fin 4, M2 α2 a2 * M3 α3 a3 * T α1 α2 α3)))
  · refine Finset.sum_congr rfl fun α1 _ => ?_
    rw [← sum_change_2 (T α1) M2 M3 u2 u3]
    conv_rhs => rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α2 _ => ?_
    conv_rhs => rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α3 _ => by ring
  · rw [sum_change_1 _ M1 u1]
    refine Finset.sum_congr rfl fun a1 _ => ?_
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a2 _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a3 _ =>
      Finset.sum_congr rfl fun α1 _ => Finset.sum_congr rfl fun α2 _ =>
        Finset.sum_congr rfl fun α3 _ => by ring

private lemma sum_change_4 (T : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (M1 M2 M3 M4 : Fin 4 → Fin 4 → ℝ) (u1 u2 u3 u4 : Fin 4 → ℝ) :
    (∑ α1 : Fin 4, ∑ α2 : Fin 4, ∑ α3 : Fin 4, ∑ α4 : Fin 4,
      (∑ a1 : Fin 4, M1 α1 a1 * u1 a1) * (∑ a2 : Fin 4, M2 α2 a2 * u2 a2) *
        (∑ a3 : Fin 4, M3 α3 a3 * u3 a3) * (∑ a4 : Fin 4, M4 α4 a4 * u4 a4) *
        T α1 α2 α3 α4) =
    ∑ a1 : Fin 4, ∑ a2 : Fin 4, ∑ a3 : Fin 4, ∑ a4 : Fin 4,
      u1 a1 * u2 a2 * u3 a3 * u4 a4 *
        (∑ α1 : Fin 4, ∑ α2 : Fin 4, ∑ α3 : Fin 4, ∑ α4 : Fin 4,
          M1 α1 a1 * M2 α2 a2 * M3 α3 a3 * M4 α4 a4 * T α1 α2 α3 α4) := by
  trans (∑ α1 : Fin 4, (∑ a1 : Fin 4, M1 α1 a1 * u1 a1) *
    (∑ a2 : Fin 4, ∑ a3 : Fin 4, ∑ a4 : Fin 4, u2 a2 * u3 a3 * u4 a4 *
      (∑ α2 : Fin 4, ∑ α3 : Fin 4, ∑ α4 : Fin 4,
        M2 α2 a2 * M3 α3 a3 * M4 α4 a4 * T α1 α2 α3 α4)))
  · refine Finset.sum_congr rfl fun α1 _ => ?_
    rw [← sum_change_3 (T α1) M2 M3 M4 u2 u3 u4]
    conv_rhs => rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α2 _ => ?_
    conv_rhs => rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α3 _ => ?_
    conv_rhs => rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α4 _ => by ring
  · rw [sum_change_1 _ M1 u1]
    refine Finset.sum_congr rfl fun a1 _ => ?_
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a2 _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a3 _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a4 _ =>
      Finset.sum_congr rfl fun α1 _ => Finset.sum_congr rfl fun α2 _ =>
        Finset.sum_congr rfl fun α3 _ => Finset.sum_congr rfl fun α4 _ => by ring

private lemma sum_change_5 (T : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (M1 M2 M3 M4 M5 : Fin 4 → Fin 4 → ℝ) (u1 u2 u3 u4 u5 : Fin 4 → ℝ) :
    (∑ α1 : Fin 4, ∑ α2 : Fin 4, ∑ α3 : Fin 4, ∑ α4 : Fin 4, ∑ α5 : Fin 4,
      (∑ a1 : Fin 4, M1 α1 a1 * u1 a1) * (∑ a2 : Fin 4, M2 α2 a2 * u2 a2) *
        (∑ a3 : Fin 4, M3 α3 a3 * u3 a3) * (∑ a4 : Fin 4, M4 α4 a4 * u4 a4) *
        (∑ a5 : Fin 4, M5 α5 a5 * u5 a5) * T α1 α2 α3 α4 α5) =
    ∑ a1 : Fin 4, ∑ a2 : Fin 4, ∑ a3 : Fin 4, ∑ a4 : Fin 4, ∑ a5 : Fin 4,
      u1 a1 * u2 a2 * u3 a3 * u4 a4 * u5 a5 *
        (∑ α1 : Fin 4, ∑ α2 : Fin 4, ∑ α3 : Fin 4, ∑ α4 : Fin 4, ∑ α5 : Fin 4,
          M1 α1 a1 * M2 α2 a2 * M3 α3 a3 * M4 α4 a4 * M5 α5 a5 * T α1 α2 α3 α4 α5) := by
  trans (∑ α1 : Fin 4, (∑ a1 : Fin 4, M1 α1 a1 * u1 a1) *
    (∑ a2 : Fin 4, ∑ a3 : Fin 4, ∑ a4 : Fin 4, ∑ a5 : Fin 4,
      u2 a2 * u3 a3 * u4 a4 * u5 a5 *
      (∑ α2 : Fin 4, ∑ α3 : Fin 4, ∑ α4 : Fin 4, ∑ α5 : Fin 4,
        M2 α2 a2 * M3 α3 a3 * M4 α4 a4 * M5 α5 a5 * T α1 α2 α3 α4 α5)))
  · refine Finset.sum_congr rfl fun α1 _ => ?_
    rw [← sum_change_4 (T α1) M2 M3 M4 M5 u2 u3 u4 u5]
    conv_rhs => rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α2 _ => ?_
    conv_rhs => rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α3 _ => ?_
    conv_rhs => rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α4 _ => ?_
    conv_rhs => rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α5 _ => by ring
  · rw [sum_change_1 _ M1 u1]
    refine Finset.sum_congr rfl fun a1 _ => ?_
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a2 _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a3 _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a4 _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a5 _ =>
      Finset.sum_congr rfl fun α1 _ => Finset.sum_congr rfl fun α2 _ =>
        Finset.sum_congr rfl fun α3 _ => Finset.sum_congr rfl fun α4 _ =>
          Finset.sum_congr rfl fun α5 _ => by ring

private lemma sum_change_6 (T : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (M1 M2 M3 M4 M5 M6 : Fin 4 → Fin 4 → ℝ) (u1 u2 u3 u4 u5 u6 : Fin 4 → ℝ) :
    (∑ α1 : Fin 4, ∑ α2 : Fin 4, ∑ α3 : Fin 4, ∑ α4 : Fin 4, ∑ α5 : Fin 4, ∑ α6 : Fin 4,
      (∑ a1 : Fin 4, M1 α1 a1 * u1 a1) * (∑ a2 : Fin 4, M2 α2 a2 * u2 a2) *
        (∑ a3 : Fin 4, M3 α3 a3 * u3 a3) * (∑ a4 : Fin 4, M4 α4 a4 * u4 a4) *
        (∑ a5 : Fin 4, M5 α5 a5 * u5 a5) * (∑ a6 : Fin 4, M6 α6 a6 * u6 a6) *
        T α1 α2 α3 α4 α5 α6) =
    ∑ a1 : Fin 4, ∑ a2 : Fin 4, ∑ a3 : Fin 4, ∑ a4 : Fin 4, ∑ a5 : Fin 4, ∑ a6 : Fin 4,
      u1 a1 * u2 a2 * u3 a3 * u4 a4 * u5 a5 * u6 a6 *
        (∑ α1 : Fin 4, ∑ α2 : Fin 4, ∑ α3 : Fin 4, ∑ α4 : Fin 4, ∑ α5 : Fin 4, ∑ α6 : Fin 4,
          M1 α1 a1 * M2 α2 a2 * M3 α3 a3 * M4 α4 a4 * M5 α5 a5 * M6 α6 a6 *
            T α1 α2 α3 α4 α5 α6) := by
  trans (∑ α1 : Fin 4, (∑ a1 : Fin 4, M1 α1 a1 * u1 a1) *
    (∑ a2 : Fin 4, ∑ a3 : Fin 4, ∑ a4 : Fin 4, ∑ a5 : Fin 4, ∑ a6 : Fin 4,
      u2 a2 * u3 a3 * u4 a4 * u5 a5 * u6 a6 *
      (∑ α2 : Fin 4, ∑ α3 : Fin 4, ∑ α4 : Fin 4, ∑ α5 : Fin 4, ∑ α6 : Fin 4,
        M2 α2 a2 * M3 α3 a3 * M4 α4 a4 * M5 α5 a5 * M6 α6 a6 * T α1 α2 α3 α4 α5 α6)))
  · refine Finset.sum_congr rfl fun α1 _ => ?_
    rw [← sum_change_5 (T α1) M2 M3 M4 M5 M6 u2 u3 u4 u5 u6]
    conv_rhs => rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α2 _ => ?_
    conv_rhs => rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α3 _ => ?_
    conv_rhs => rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α4 _ => ?_
    conv_rhs => rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α5 _ => ?_
    conv_rhs => rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α6 _ => by ring
  · rw [sum_change_1 _ M1 u1]
    refine Finset.sum_congr rfl fun a1 _ => ?_
    rw [Finset.mul_sum]
    conv_lhs => arg 2; ext α1; rw [← mul_assoc, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a2 _ => ?_
    conv_lhs => arg 2; ext α1; rw [Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a3 _ => ?_
    conv_lhs => arg 2; ext α1; rw [Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a4 _ => ?_
    conv_lhs => arg 2; ext α1; rw [Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a5 _ => ?_
    conv_lhs => arg 2; ext α1; rw [Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a6 _ => ?_
    conv_rhs => rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α1 _ => ?_
    rw [← mul_assoc, Finset.mul_sum]; conv_rhs => rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α2 _ => ?_
    rw [Finset.mul_sum]; conv_rhs => rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α3 _ => ?_
    rw [Finset.mul_sum]; conv_rhs => rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α4 _ => ?_
    rw [Finset.mul_sum]; conv_rhs => rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α5 _ => ?_
    rw [Finset.mul_sum]; conv_rhs => rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α6 _ => by ring

/-- **Global Pole-Free Phase-Rotated Boosted Frame Curvature & Null-Generator Bounds (`0 sorry`)**:
For every `r_star ∈ [-r_geom, r_geom] \ {0}`, every `q ∈ unitSphere2`, and every `ψ ∈ ℝ`,
the pole-free phase-rotated boosted frame `E = collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r_star q ψ`
and coframe `E_inv = collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r_star q ψ` at `x = ΦZ ψ (Ψ₀ r_star q)`
satisfy uniform `O(1)` bounds `C_geom ≥ 1` on `g_E`, `g_inv_E`, `Riem_E`, `(∇ Riem)_E`, `(∇² Riem)_E`,
`(r_star • ∇ L₀)_E`, and `(r_star • ∇² L₀)_E`, together with `(r_star • L₀)_E = padVec3_4 q`. -/
theorem exists_uniform_boosted_collar_geometry_bounds
    {U H : Set Vec4} (hOpenU : IsOpen U)
    {g : Sym2Field4} {T Z L₀ : VecField4} {ΦT ΦZ : ℝ → Vec4 → Vec4}
    {r_aff r_fn Γ_DL : Vec4 → ℝ} {Ψ₀ : ℝ → Vec3 → Vec4}
    {O_S2 O_reg : Set Vec3} (hOpen_S2 : IsOpen O_S2) (hOpen_O : IsOpen O_reg)
    (hO_sub : O_reg ⊆ O_S2) (hS2_O : unitSphere2 ⊆ O_reg)
    (hrot_S2 : ∀ θ : ℝ, MapsTo (rotZ3 θ) O_S2 O_S2)
    (hrot_O : ∀ θ : ℝ, MapsTo (rotZ3 θ) O_reg O_reg)
    {Ω_rot a₀ r₀ r_reg : ℝ}
    (ha₀ : 0 < a₀) (hr₀ : 0 < r₀) (hr_reg : 0 < r_reg) (hr_lt : r_reg ≤ r₀)
    (hg_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) U)
    (hSymmU : ∀ x ∈ U, (g x).IsSymm)
    (hdetU : ∀ x ∈ U, (g x).det ≠ 0)
    (hT_sm : ContDiffOn ℝ (⊤ : ℕ∞) T U)
    (hZ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Z U)
    (hL₀_sm : ContDiffOn ℝ (⊤ : ℕ∞) L₀ U)
    (hra_sm : ContDiffOn ℝ (⊤ : ℕ∞) r_aff U)
    (hrf_sm : ContDiffOn ℝ (⊤ : ℕ∞) r_fn U)
    (hT_kill : IsKillingField4 T g U)
    (hH_ra : H = {x ∈ U | r_aff x = 0})
    (hL₀_cal : ∀ x ∈ H, ∑ μ : Fin 4, L₀ x μ * pderiv4 μ r_aff x = 1)
    (hra_ΦT : ∀ s : ℝ, ∀ x ∈ U, r_aff (ΦT s x) = r_aff x)
    (hra_ΦZ : ∀ θ : ℝ, ∀ x ∈ U, r_aff (ΦZ θ x) = r_aff x)
    (hΦT_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry ΦT) ((Set.univ : Set ℝ) ×ˢ U))
    (hΦT_U : ∀ s : ℝ, MapsTo (ΦT s) U U)
    (hΦT_zero : ∀ x ∈ U, ΦT 0 x = x)
    (hΦT_add : ∀ s₁ s₂ : ℝ, ∀ x ∈ U, ΦT (s₁ + s₂) x = ΦT s₁ (ΦT s₂ x))
    (hΦT_gen : ∀ x ∈ U, ∀ σ : Fin 4, HasDerivAt (fun s => ΦT s x σ) (T x σ) 0)
    (hΦZ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry ΦZ) ((Set.univ : Set ℝ) ×ˢ U))
    (hΦZ_U : ∀ θ : ℝ, MapsTo (ΦZ θ) U U)
    (hΦZ_zero : ∀ x ∈ U, ΦZ 0 x = x)
    (hΦZ_add : ∀ θ₁ θ₂ : ℝ, ∀ x ∈ U, ΦZ (θ₁ + θ₂) x = ΦZ θ₁ (ΦZ θ₂ x))
    (hΦZ_gen : ∀ x ∈ U, ∀ σ : Fin 4, HasDerivAt (fun θ => ΦZ θ x σ) (Z x σ) 0)
    (hFlows : ∀ s θ : ℝ, ∀ x ∈ U, ΦT s (ΦZ θ x) = ΦZ θ (ΦT s x))
    (hΓ_bds : ∀ x ∈ U, a₀ ^ 2 ≤ Γ_DL x ∧ Γ_DL x ≤ 2 * a₀ ^ 2)
    (hΓ_ΦZ : ∀ θ : ℝ, ∀ x ∈ U, Γ_DL (ΦZ θ x) = Γ_DL x)
    (hΓ_nhek : ∀ q ∈ unitSphere2, Γ_DL (Ψ₀ 0 q) = a₀ ^ 2 * (1 + (q 2) ^ 2))
    (hL₀_Z : ∀ x ∈ U, lieBracket4 L₀ Z x = 0)
    (hL₀_T : ∀ x ∈ U, lieBracket4 L₀ T x = 0)
    (hKL₀_H : ∀ x ∈ H, bilinForm4 (g x) (T x - Ω_rot • Z x) (L₀ x) = 1)
    (hK_null : ∀ x ∈ H, quadForm4 (g x) (T x - Ω_rot • Z x) = 0)
    (hK_geod : ∀ x ∈ H, covDerivVec4 g (fun z => T z - Ω_rot • Z z) (fun z => T z - Ω_rot • Z z) x = 0)
    (hK_norm : ∀ x ∈ H, ∃ α : ℝ, α ≠ 0 ∧
      ∀ ν : Fin 4, (∑ μ : Fin 4, g x μ ν * (T x - Ω_rot • Z x) μ) = α * pderiv4 ν r_fn x)
    (hΨ₀_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Ψ₀) (Ioo (-r₀) r₀ ×ˢ O_S2))
    (hΨ₀_U : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, Ψ₀ r q ∈ U)
    (hΨ₀_H : ∀ q ∈ O_S2, Ψ₀ 0 q ∈ H)
    (hΨ₀_rf : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, r_fn (Ψ₀ r q) = r)
    (hΨ₀_deriv : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2,
      HasDerivAt (fun s => Ψ₀ s q) (Γ_DL (Ψ₀ 0 q) • L₀ (Ψ₀ r q)) r)
    (hΨ₀_eq : ∀ θ : ℝ, ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, ΦZ θ (Ψ₀ r q) = Ψ₀ r (rotZ3 θ q))
    (hjets1 : ∀ j : ℕ, ∀ x ∈ H, ∀ μ ν : Fin 4,
      iterLieScalar4 j L₀ (fun z => lieDerivMetric4 Z g z μ ν) x = 0)
    (hdet_M : ∀ r ∈ Ioo (-r_reg) r_reg, ∀ q ∈ O_reg,
      (collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ r q).det ≠ 0)
    (hM_sm_reg : ∀ μ a : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × Vec3 => collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ p.1 p.2 μ a)
      (Ioo (-r_reg) r_reg ×ˢ O_reg)) :
    ∃ (r_geom C_geom : ℝ),
      0 < r_geom ∧
      r_geom ≤ min (1 / 2) (r_reg / 27) ∧
      1 ≤ C_geom ∧
      ∀ {r_star : ℝ}, r_star ∈ Icc (-r_geom) r_geom → r_star ≠ 0 →
        ∀ {q : Vec3}, q ∈ unitSphere2 → ∀ (ψ : ℝ),
          let x := ΦZ ψ (Ψ₀ r_star q)
          let E := collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r_star q ψ
          let E_inv := collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r_star q ψ
          (E * E_inv = 1 ∧ E_inv * E = 1) ∧
          (∀ A B : Fin 4,
            |(E.transpose * g x * E) A B| ≤ C_geom ∧
            |(E_inv * (g x)⁻¹ * E_inv.transpose) A B| ≤ C_geom) ∧
          (∀ E_idx A B C : Fin 4,
            |∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
              E_inv E_idx σ * riemann4 g x σ ρ μ ν * E ρ A * E μ B * E ν C| ≤ C_geom) ∧
          (∀ F E_idx A B C : Fin 4,
            |∑ α : Fin 4, ∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
              E α F * E_inv E_idx σ * covDeriv13_4 g (riemann4 g) x α σ ρ μ ν *
                E ρ A * E μ B * E ν C| ≤ C_geom) ∧
          (∀ G F E_idx A B C : Fin 4,
            |∑ β : Fin 4, ∑ α : Fin 4, ∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
              E β G * E α F * E_inv E_idx σ *
                covDeriv14_4 g (covDeriv13_4 g (riemann4 g)) x β α σ ρ μ ν *
                E ρ A * E μ B * E ν C| ≤ C_geom) ∧
          (∀ A : Fin 4, ∑ σ : Fin 4, E_inv A σ * (r_star * L₀ x σ) = padVec3_4 q A) ∧
          (∀ A B : Fin 4,
            |∑ α : Fin 4, ∑ σ : Fin 4,
              E α A * E_inv B σ * (r_star * covDerivVec10_4 g L₀ x α σ)| ≤ C_geom) ∧
          (∀ C A B : Fin 4,
            |∑ β : Fin 4, ∑ α : Fin 4, ∑ σ : Fin 4,
              E β C * E α A * E_inv B σ * (r_star * covDeriv2Vec10_4 g L₀ x β α σ)| ≤ C_geom) := by
  rcases exists_uniform_collarBoostDilation4_chart_bounds hOpenU hOpen_S2 hOpen_O hO_sub hS2_O
      hrot_S2 hrot_O ha₀ hr₀ hr_reg hr_lt hg_sm hSymmU hdetU hT_sm hZ_sm hL₀_sm hra_sm hrf_sm
      hT_kill hH_ra hL₀_cal hra_ΦT hra_ΦZ hΦT_sm hΦT_U hΦT_zero hΦT_add hΦT_gen
      hΦZ_sm hΦZ_U hΦZ_zero hΦZ_add hΦZ_gen hFlows hΓ_bds hΓ_ΦZ hΓ_nhek
      hL₀_Z hL₀_T hKL₀_H hK_null hK_geod hK_norm
      hΨ₀_sm hΨ₀_U hΨ₀_H hΨ₀_rf hΨ₀_deriv hΨ₀_eq hjets1 hdet_M hM_sm_reg with
    ⟨r_geom, C_chart, hr_pos, hr_le, hCc_ge1, hChart⟩
  let C_geom : ℝ := (4 * C_chart) ^ 6 * C_chart
  have hCg_ge1 : 1 ≤ C_geom := by
    dsimp [C_geom]
    have h4 : 1 ≤ 4 * C_chart := by linarith
    have hp : 1 ≤ (4 * C_chart) ^ 6 := one_le_pow₀ h4
    nlinarith
  refine ⟨r_geom, C_geom, hr_pos, hr_le, hCg_ge1, ?_⟩
  intro r_star hr_star hr_ne q hq ψ x E E_inv
  rcases exists_sphereGraphChart_of_mem_unitSphere2 hq with ⟨k, σ_s, ξ₁, ξ₂, hξ_le, hq_eq⟩
  let z_base : Vec4 := mkVec4 0 1 ξ₁ ξ₂
  have hzb : z_base ∈ dilationBaseSlice4 :=
    ⟨by simp [z_base, mkVec4], by simp [z_base, mkVec4], by simpa [z_base, mkVec4] using hξ_le⟩
  have hzb_box : z_base ∈ dilationBox4 := dilationBaseSlice4_subset_dilationBox4 hzb
  have hq_zb : sphereGraphChart k σ_s (z_base 2) (z_base 3) = q := by
    simpa [z_base, mkVec4] using hq_eq
  rcases hChart hr_star hr_ne ψ k σ_s hzb with
    ⟨hΞ_sm, hΞ_maps, hJ_gpb, hLpb_eq, hΞ_pt, hJ_eq, hD_bd, hg_bd, _, _,
     hRiem_bd, hCov1R_bd, hCov2R_bd, hCov1L_bd, hCov2L_bd⟩
  let Ξ := collarBoostDilation4 ΦT ΦZ Ψ₀ Ω_rot k σ_s ψ r_star
  let g_pb := pullbackSym2_4 Ξ g
  let L_pb := pullbackVec4 Ξ (fun y => r_star • L₀ y)
  let D := sphereGraphAdapterMat4 a₀ k σ_s z_base
  let J := jacobianMat4 Ξ z_base
  have hΞ_x : Ξ z_base = x := by simpa [Ξ, x, hq_zb] using hΞ_pt
  have hJ_ED : J = E * D := by simpa [J, E, D, hq_zb] using hJ_eq
  have hr_reg_mem : r_star ∈ Ioo (-r_reg) r_reg := by
    have h1 : r_geom < r_reg := lt_of_le_of_lt (le_trans hr_le (min_le_right _ _)) (by linarith)
    exact ⟨by linarith [hr_star.1], by linarith [hr_star.2]⟩
  have hE_inv_mul := collarPhaseFrameMat4_mul_inv (T := T) (Z := Z) (L₀ := L₀)
    (Ω_rot := Ω_rot) (Ψ₀ := Ψ₀) ψ hr_ne
    (by rw [unitSphere2_sq_sum hq]; exact one_ne_zero)
    (hdet_M r_star hr_reg_mem (rotZ3 ψ q) (hrot_O ψ (hS2_O hq)))
  have hD_det : D.det ≠ 0 := sphereGraphAdapterMat4_det_ne_zero ha₀ k σ_s hzb_box
  have hDDinv : D * D⁻¹ = 1 := Matrix.mul_nonsing_inv D (isUnit_iff_ne_zero.mpr hD_det)
  have hDinvD : D⁻¹ * D = 1 := Matrix.nonsing_inv_mul D (isUnit_iff_ne_zero.mpr hD_det)
  have hJ_det : J.det ≠ 0 := (hJ_gpb z_base hzb_box).1
  have hE_eq_JDinv : E = J * D⁻¹ := by
    rw [hJ_ED, Matrix.mul_assoc, hDDinv, Matrix.mul_one]
  have hEinv_eq_DJinv : E_inv = D * J⁻¹ := by
    have h1 : (D⁻¹ * E_inv) * J = 1 := by
      rw [hJ_ED, Matrix.mul_assoc, ← Matrix.mul_assoc E_inv E D, hE_inv_mul.2, Matrix.one_mul, hDinvD]
    have hJinv : J⁻¹ = D⁻¹ * E_inv := by
      calc J⁻¹ = 1 * J⁻¹ := (Matrix.one_mul _).symm
        _ = ((D⁻¹ * E_inv) * J) * J⁻¹ := by rw [← h1]
        _ = D⁻¹ * E_inv := by
            rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv J (isUnit_iff_ne_zero.mpr hJ_det), Matrix.mul_one]
    rw [hJinv, ← Matrix.mul_assoc, hDDinv, Matrix.one_mul]
  have hE_entry : ∀ α A : Fin 4, E α A = ∑ a : Fin 4, J α a * D⁻¹ a A := fun α A => by
    rw [hE_eq_JDinv, Matrix.mul_apply]
  have hEinv_entry : ∀ B σ : Fin 4, E_inv B σ = ∑ e : Fin 4, J⁻¹ e σ * D B e := fun B σ => by
    rw [hEinv_eq_DJinv, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun e _ => mul_comm _ _
  have hD_abs : ∀ a b : Fin 4, |D a b| ≤ C_chart ∧ |D⁻¹ a b| ≤ C_chart := fun a b => by
    simpa [D, iterPderiv4] using hD_bd a b [] (by simp)
  have hCc_nn : 0 ≤ C_chart := by linarith
  have hpow_le : ∀ n ≤ 6, (4 * C_chart) ^ n * C_chart ≤ C_geom := by
    intro n hn
    dsimp [C_geom]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) hn) hCc_nn
  have hRiemU_sm : ∀ σ ρ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => riemann4 g y σ ρ μ ν) U := by
    intro σ ρ μ ν; unfold riemann4
    have hgamU := contDiffOn_christoffel4 hOpenU hg_sm hdetU
    exact ((contDiffOn_pderiv4_of_isOpen hOpenU (hgamU σ ν ρ) μ).sub
      (contDiffOn_pderiv4_of_isOpen hOpenU (hgamU σ μ ρ) ν)).add
      (ContDiffOn.sum fun l _ => ((hgamU σ μ l).mul (hgamU l ν ρ)).sub
        ((hgamU σ ν l).mul (hgamU l μ ρ)))
  have hCov1RU_sm : ∀ α σ ρ μ ν : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun y => covDeriv13_4 g (riemann4 g) y α σ ρ μ ν) U := by
    intro α σ ρ μ ν; unfold covDeriv13_4
    have hgamU := contDiffOn_christoffel4 hOpenU hg_sm hdetU
    exact ((((contDiffOn_pderiv4_of_isOpen hOpenU (hRiemU_sm σ ρ μ ν) α).add
      (ContDiffOn.sum fun l _ => (hgamU σ α l).mul (hRiemU_sm l ρ μ ν))).sub
      (ContDiffOn.sum fun l _ => (hgamU l α ρ).mul (hRiemU_sm σ l μ ν))).sub
      (ContDiffOn.sum fun l _ => (hgamU l α μ).mul (hRiemU_sm σ ρ l ν))).sub
      (ContDiffOn.sum fun l _ => (hgamU l α ν).mul (hRiemU_sm σ ρ μ l))
  have hrL_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => r_star • L₀ y) U :=
    (contDiffOn_const (c := r_star)).smul hL₀_sm
  refine ⟨hE_inv_mul, fun A B => ⟨?_, ?_⟩, fun E_idx A B C => ?_, fun F E_idx A B C => ?_,
    fun G F E_idx A B C => ?_, fun A => ?_, fun A B => ?_, fun C A B => ?_⟩
  · have heq : (E.transpose * g x * E) A B =
        ∑ a : Fin 4, ∑ b : Fin 4, D⁻¹ a A * g_pb z_base a b * D⁻¹ b B := by
      rw [← hΞ_x, hE_eq_JDinv]
      dsimp only [g_pb, pullbackSym2_4, J]
      simp only [Matrix.transpose_mul, Matrix.mul_assoc, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_four]
      ring
    rw [heq]
    calc |∑ a : Fin 4, ∑ b : Fin 4, D⁻¹ a A * g_pb z_base a b * D⁻¹ b B|
        ≤ ∑ _a : Fin 4, ∑ _b : Fin 4, (C_chart ^ 2 * C_chart) := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun a _ => ?_)
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun b _ => ?_)
          rw [abs_mul, abs_mul]
          have h12 := mul_le_mul (hD_abs a A).2 (hg_bd a b).1 (abs_nonneg _) hCc_nn
          calc |D⁻¹ a A| * |g_pb z_base a b| * |D⁻¹ b B|
              ≤ (C_chart * C_chart) * C_chart := mul_le_mul h12 (hD_abs b B).2 (abs_nonneg _) (by positivity)
            _ = C_chart ^ 2 * C_chart := by ring
      _ = (4 * C_chart) ^ 2 * C_chart := by simp; ring
      _ ≤ C_geom := hpow_le 2 (by norm_num)
  · have hginv_pb := (pullbackSym2_4_symm_and_det_and_inv
      (hSymmU _ (hΞ_maps hzb_box)) (hdetU _ (hΞ_maps hzb_box)) hJ_det).2.2
    have heq : (E_inv * (g x)⁻¹ * E_inv.transpose) A B =
        ∑ a : Fin 4, ∑ b : Fin 4, D A a * (g_pb z_base)⁻¹ a b * D B b := by
      rw [← hΞ_x, hEinv_eq_DJinv]
      have hmid : D * J⁻¹ * (g (Ξ z_base))⁻¹ * (D * J⁻¹).transpose =
          D * (J⁻¹ * (g (Ξ z_base))⁻¹ * (J⁻¹).transpose) * D.transpose := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      rw [hmid, ← hginv_pb]
      dsimp only [g_pb]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]; ring
    rw [heq]
    calc |∑ a : Fin 4, ∑ b : Fin 4, D A a * (g_pb z_base)⁻¹ a b * D B b|
        ≤ ∑ _a : Fin 4, ∑ _b : Fin 4, (C_chart ^ 2 * C_chart) := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun a _ => ?_)
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun b _ => ?_)
          rw [abs_mul, abs_mul]
          have h12 := mul_le_mul (hD_abs A a).1 (hg_bd a b).2 (abs_nonneg _) hCc_nn
          calc |D A a| * |(g_pb z_base)⁻¹ a b| * |D B b|
              ≤ (C_chart * C_chart) * C_chart := mul_le_mul h12 (hD_abs B b).1 (abs_nonneg _) (by positivity)
            _ = C_chart ^ 2 * C_chart := by ring
      _ = (4 * C_chart) ^ 2 * C_chart := by simp; ring
      _ ≤ C_geom := hpow_le 2 (by norm_num)
  · have hpb : ∀ e a b d : Fin 4,
        (∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
          J⁻¹ e σ * J ρ a * J μ b * J ν d * riemann4 g x σ ρ μ ν) =
        riemann4 g_pb z_base e a b d := fun e a b d => by
      rw [← hΞ_x, riemann4_pullbackSym2_4_eq isOpen_dilationBox4 hOpenU hΞ_sm hΞ_maps
        hg_sm hSymmU hdetU hzb_box hJ_det e a b d]
      refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun ρ _ =>
        Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring
    have heq : (∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
          E_inv E_idx σ * riemann4 g x σ ρ μ ν * E ρ A * E μ B * E ν C) =
        ∑ e : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4, ∑ d : Fin 4,
          D E_idx e * D⁻¹ a A * D⁻¹ b B * D⁻¹ d C * riemann4 g_pb z_base e a b d := by
      trans (∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
        (∑ e : Fin 4, J⁻¹ e σ * D E_idx e) * (∑ a : Fin 4, J ρ a * D⁻¹ a A) *
          (∑ b : Fin 4, J μ b * D⁻¹ b B) * (∑ d : Fin 4, J ν d * D⁻¹ d C) *
          riemann4 g x σ ρ μ ν)
      · refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun ρ _ =>
          Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
        rw [← hEinv_entry, ← hE_entry, ← hE_entry, ← hE_entry]; ring
      · rw [sum_change_4 (riemann4 g x) (fun σ e => J⁻¹ e σ) (fun ρ a => J ρ a)
          (fun μ b => J μ b) (fun ν d => J ν d) (fun e => D E_idx e)
          (fun a => D⁻¹ a A) (fun b => D⁻¹ b B) (fun d => D⁻¹ d C)]
        simp_rw [hpb]
    rw [heq]
    calc |∑ e : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4, ∑ d : Fin 4,
            D E_idx e * D⁻¹ a A * D⁻¹ b B * D⁻¹ d C * riemann4 g_pb z_base e a b d|
        ≤ ∑ _e : Fin 4, ∑ _a : Fin 4, ∑ _b : Fin 4, ∑ _d : Fin 4, (C_chart ^ 4 * C_chart) := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun e _ => ?_)
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun a _ => ?_)
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun b _ => ?_)
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun d _ => ?_)
          rw [abs_mul, abs_mul, abs_mul, abs_mul]
          have p1 := mul_le_mul (hD_abs E_idx e).1 (hD_abs a A).2 (abs_nonneg _) hCc_nn
          have p2 := mul_le_mul p1 (hD_abs b B).2 (abs_nonneg _) (by positivity)
          have p3 := mul_le_mul p2 (hD_abs d C).2 (abs_nonneg _) (by positivity)
          calc |D E_idx e| * |D⁻¹ a A| * |D⁻¹ b B| * |D⁻¹ d C| * |riemann4 g_pb z_base e a b d|
              ≤ (((C_chart * C_chart) * C_chart) * C_chart) * C_chart :=
                mul_le_mul p3 (hRiem_bd e a b d) (abs_nonneg _) (by positivity)
            _ = C_chart ^ 4 * C_chart := by ring
      _ = (4 * C_chart) ^ 4 * C_chart := by simp; ring
      _ ≤ C_geom := hpow_le 4 (by norm_num)
  · let R_pb_loc : Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ := fun w e a b d =>
      ∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
        (jacobianMat4 Ξ w)⁻¹ e σ * riemann4 g (Ξ w) σ ρ μ ν *
          jacobianMat4 Ξ w ρ a * jacobianMat4 Ξ w μ b * jacobianMat4 Ξ w ν d
    have hRpb_ev : ∀ e a b d : Fin 4,
        (fun w => riemann4 g_pb w e a b d) =ᶠ[nhds z_base] fun w => R_pb_loc w e a b d := by
      intro e a b d
      filter_upwards [isOpen_dilationBox4.mem_nhds hzb_box] with w hw
      exact riemann4_pullbackSym2_4_eq isOpen_dilationBox4 hOpenU hΞ_sm hΞ_maps
        hg_sm hSymmU hdetU hw (hJ_gpb w hw).1 e a b d
    have hcov1_eq : ∀ c e a b d : Fin 4,
        (∑ α : Fin 4, ∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
          J α c * J⁻¹ e σ * J ρ a * J μ b * J ν d *
            covDeriv13_4 g (riemann4 g) x α σ ρ μ ν) =
        covDeriv13_4 g_pb (riemann4 g_pb) z_base c e a b d := by
      intro c e a b d
      have hcongr : covDeriv13_4 g_pb (riemann4 g_pb) z_base c e a b d =
          covDeriv13_4 g_pb R_pb_loc z_base c e a b d := by
        unfold covDeriv13_4
        have hp : pderiv4 c (fun w => riemann4 g_pb w e a b d) z_base =
            pderiv4 c (fun w => R_pb_loc w e a b d) z_base := by
          unfold pderiv4; rw [(hRpb_ev e a b d).fderiv_eq]
        rw [hp]
        have hpt : ∀ e' a' b' d', riemann4 g_pb z_base e' a' b' d' = R_pb_loc z_base e' a' b' d' :=
          fun e' a' b' d' => (hRpb_ev e' a' b' d').self_of_nhds
        simp_rw [hpt]
      rw [hcongr, ← hΞ_x, covDeriv13_pullbackSym2_4_eq isOpen_dilationBox4 hOpenU hΞ_sm hΞ_maps
        hg_sm hSymmU hdetU hRiemU_sm hzb_box hJ_det c e a b d]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun σ _ =>
        Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun μ _ =>
          Finset.sum_congr rfl fun ν _ => by ring
    have heq : (∑ α : Fin 4, ∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
          E α F * E_inv E_idx σ * covDeriv13_4 g (riemann4 g) x α σ ρ μ ν *
            E ρ A * E μ B * E ν C) =
        ∑ c : Fin 4, ∑ e : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4, ∑ d : Fin 4,
          D⁻¹ c F * D E_idx e * D⁻¹ a A * D⁻¹ b B * D⁻¹ d C *
            covDeriv13_4 g_pb (riemann4 g_pb) z_base c e a b d := by
      trans (∑ α : Fin 4, ∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
        (∑ c : Fin 4, J α c * D⁻¹ c F) * (∑ e : Fin 4, J⁻¹ e σ * D E_idx e) *
          (∑ a : Fin 4, J ρ a * D⁻¹ a A) * (∑ b : Fin 4, J μ b * D⁻¹ b B) *
          (∑ d : Fin 4, J ν d * D⁻¹ d C) * covDeriv13_4 g (riemann4 g) x α σ ρ μ ν)
      · refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun σ _ =>
          Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun μ _ =>
            Finset.sum_congr rfl fun ν _ => ?_
        rw [← hE_entry, ← hEinv_entry, ← hE_entry, ← hE_entry, ← hE_entry]; ring
      · rw [sum_change_5 (covDeriv13_4 g (riemann4 g) x) (fun α c => J α c)
          (fun σ e => J⁻¹ e σ) (fun ρ a => J ρ a) (fun μ b => J μ b) (fun ν d => J ν d)
          (fun c => D⁻¹ c F) (fun e => D E_idx e) (fun a => D⁻¹ a A)
          (fun b => D⁻¹ b B) (fun d => D⁻¹ d C)]
        simp_rw [hcov1_eq]
    rw [heq]
    calc |∑ c : Fin 4, ∑ e : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4, ∑ d : Fin 4,
            D⁻¹ c F * D E_idx e * D⁻¹ a A * D⁻¹ b B * D⁻¹ d C *
              covDeriv13_4 g_pb (riemann4 g_pb) z_base c e a b d|
        ≤ ∑ _c : Fin 4, ∑ _e : Fin 4, ∑ _a : Fin 4, ∑ _b : Fin 4, ∑ _d : Fin 4,
            (C_chart ^ 5 * C_chart) := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun c _ => ?_)
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun e _ => ?_)
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun a _ => ?_)
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun b _ => ?_)
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun d _ => ?_)
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul]
          have p1 := mul_le_mul (hD_abs c F).2 (hD_abs E_idx e).1 (abs_nonneg _) hCc_nn
          have p2 := mul_le_mul p1 (hD_abs a A).2 (abs_nonneg _) (by positivity)
          have p3 := mul_le_mul p2 (hD_abs b B).2 (abs_nonneg _) (by positivity)
          have p4 := mul_le_mul p3 (hD_abs d C).2 (abs_nonneg _) (by positivity)
          calc |D⁻¹ c F| * |D E_idx e| * |D⁻¹ a A| * |D⁻¹ b B| * |D⁻¹ d C| *
                |covDeriv13_4 g_pb (riemann4 g_pb) z_base c e a b d|
              ≤ ((((C_chart * C_chart) * C_chart) * C_chart) * C_chart) * C_chart :=
                mul_le_mul p4 (hCov1R_bd c e a b d) (abs_nonneg _) (by positivity)
            _ = C_chart ^ 5 * C_chart := by ring
      _ = (4 * C_chart) ^ 5 * C_chart := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]; ring
      _ ≤ C_geom := hpow_le 5 (by norm_num)
  · let S_pb_loc : Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ := fun w c e a b d =>
      ∑ α : Fin 4, ∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
        jacobianMat4 Ξ w α c * (jacobianMat4 Ξ w)⁻¹ e σ *
          covDeriv13_4 g (riemann4 g) (Ξ w) α σ ρ μ ν *
          jacobianMat4 Ξ w ρ a * jacobianMat4 Ξ w μ b * jacobianMat4 Ξ w ν d
    have hSpb_ev : ∀ c e a b d : Fin 4,
        (fun w => covDeriv13_4 g_pb (riemann4 g_pb) w c e a b d) =ᶠ[nhds z_base]
          fun w => S_pb_loc w c e a b d := by
      intro c e a b d
      let R_pb_loc : Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ := fun w e' a' b' d' =>
        ∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
          (jacobianMat4 Ξ w)⁻¹ e' σ * riemann4 g (Ξ w) σ ρ μ ν *
            jacobianMat4 Ξ w ρ a' * jacobianMat4 Ξ w μ b' * jacobianMat4 Ξ w ν d'
      have hR_all : ∀ w ∈ dilationBox4, ∀ e' a' b' d',
          riemann4 g_pb w e' a' b' d' = R_pb_loc w e' a' b' d' := fun w hw =>
        riemann4_pullbackSym2_4_eq isOpen_dilationBox4 hOpenU hΞ_sm hΞ_maps
          hg_sm hSymmU hdetU hw (hJ_gpb w hw).1
      filter_upwards [isOpen_dilationBox4.mem_nhds hzb_box] with w hw
      have hcongr : covDeriv13_4 g_pb (riemann4 g_pb) w c e a b d =
          covDeriv13_4 g_pb R_pb_loc w c e a b d := by
        unfold covDeriv13_4
        have hev_w : (fun u => riemann4 g_pb u e a b d) =ᶠ[nhds w] fun u => R_pb_loc u e a b d := by
          filter_upwards [isOpen_dilationBox4.mem_nhds hw] with u hu using hR_all u hu e a b d
        have hp : pderiv4 c (fun u => riemann4 g_pb u e a b d) w =
            pderiv4 c (fun u => R_pb_loc u e a b d) w := by unfold pderiv4; rw [hev_w.fderiv_eq]
        rw [hp]
        simp_rw [hR_all w hw]
      rw [hcongr]
      exact covDeriv13_pullbackSym2_4_eq isOpen_dilationBox4 hOpenU hΞ_sm hΞ_maps
        hg_sm hSymmU hdetU hRiemU_sm hw (hJ_gpb w hw).1 c e a b d
    have hcov2_eq : ∀ f c e a b d : Fin 4,
        (∑ β : Fin 4, ∑ α : Fin 4, ∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
          J β f * J α c * J⁻¹ e σ * J ρ a * J μ b * J ν d *
            covDeriv14_4 g (covDeriv13_4 g (riemann4 g)) x β α σ ρ μ ν) =
        covDeriv14_4 g_pb (covDeriv13_4 g_pb (riemann4 g_pb)) z_base f c e a b d := by
      intro f c e a b d
      have hcongr : covDeriv14_4 g_pb (covDeriv13_4 g_pb (riemann4 g_pb)) z_base f c e a b d =
          covDeriv14_4 g_pb S_pb_loc z_base f c e a b d := by
        unfold covDeriv14_4
        have hp : pderiv4 f (fun w => covDeriv13_4 g_pb (riemann4 g_pb) w c e a b d) z_base =
            pderiv4 f (fun w => S_pb_loc w c e a b d) z_base := by
          unfold pderiv4; rw [(hSpb_ev c e a b d).fderiv_eq]
        rw [hp]
        have hpt : ∀ c' e' a' b' d',
            covDeriv13_4 g_pb (riemann4 g_pb) z_base c' e' a' b' d' = S_pb_loc z_base c' e' a' b' d' :=
          fun c' e' a' b' d' => (hSpb_ev c' e' a' b' d').self_of_nhds
        simp_rw [hpt]
      rw [hcongr, ← hΞ_x, covDeriv14_pullbackSym2_4_eq isOpen_dilationBox4 hOpenU hΞ_sm hΞ_maps
        hg_sm hSymmU hdetU hCov1RU_sm hzb_box hJ_det f c e a b d]
      refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ =>
        Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun ρ _ =>
          Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring
    have heq : (∑ β : Fin 4, ∑ α : Fin 4, ∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
          E β G * E α F * E_inv E_idx σ *
            covDeriv14_4 g (covDeriv13_4 g (riemann4 g)) x β α σ ρ μ ν *
            E ρ A * E μ B * E ν C) =
        ∑ f : Fin 4, ∑ c : Fin 4, ∑ e : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4, ∑ d : Fin 4,
          D⁻¹ f G * D⁻¹ c F * D E_idx e * D⁻¹ a A * D⁻¹ b B * D⁻¹ d C *
            covDeriv14_4 g_pb (covDeriv13_4 g_pb (riemann4 g_pb)) z_base f c e a b d := by
      trans (∑ β : Fin 4, ∑ α : Fin 4, ∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
        (∑ f : Fin 4, J β f * D⁻¹ f G) * (∑ c : Fin 4, J α c * D⁻¹ c F) *
          (∑ e : Fin 4, J⁻¹ e σ * D E_idx e) * (∑ a : Fin 4, J ρ a * D⁻¹ a A) *
          (∑ b : Fin 4, J μ b * D⁻¹ b B) * (∑ d : Fin 4, J ν d * D⁻¹ d C) *
          covDeriv14_4 g (covDeriv13_4 g (riemann4 g)) x β α σ ρ μ ν)
      · refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ =>
          Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun ρ _ =>
            Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
        rw [← hE_entry, ← hE_entry, ← hEinv_entry, ← hE_entry, ← hE_entry, ← hE_entry]; ring
      · rw [sum_change_6 (covDeriv14_4 g (covDeriv13_4 g (riemann4 g)) x)
          (fun β f => J β f) (fun α c => J α c) (fun σ e => J⁻¹ e σ)
          (fun ρ a => J ρ a) (fun μ b => J μ b) (fun ν d => J ν d)
          (fun f => D⁻¹ f G) (fun c => D⁻¹ c F) (fun e => D E_idx e)
          (fun a => D⁻¹ a A) (fun b => D⁻¹ b B) (fun d => D⁻¹ d C)]
        simp_rw [hcov2_eq]
    rw [heq]
    calc |∑ f : Fin 4, ∑ c : Fin 4, ∑ e : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4, ∑ d : Fin 4,
            D⁻¹ f G * D⁻¹ c F * D E_idx e * D⁻¹ a A * D⁻¹ b B * D⁻¹ d C *
              covDeriv14_4 g_pb (covDeriv13_4 g_pb (riemann4 g_pb)) z_base f c e a b d|
        ≤ ∑ _f : Fin 4, ∑ _c : Fin 4, ∑ _e : Fin 4, ∑ _a : Fin 4, ∑ _b : Fin 4, ∑ _d : Fin 4,
            (C_chart ^ 6 * C_chart) := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun f _ => ?_)
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun c _ => ?_)
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun e _ => ?_)
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun a _ => ?_)
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun b _ => ?_)
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun d _ => ?_)
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul]
          have p1 := mul_le_mul (hD_abs f G).2 (hD_abs c F).2 (abs_nonneg _) hCc_nn
          have p2 := mul_le_mul p1 (hD_abs E_idx e).1 (abs_nonneg _) (by positivity)
          have p3 := mul_le_mul p2 (hD_abs a A).2 (abs_nonneg _) (by positivity)
          have p4 := mul_le_mul p3 (hD_abs b B).2 (abs_nonneg _) (by positivity)
          have p5 := mul_le_mul p4 (hD_abs d C).2 (abs_nonneg _) (by positivity)
          calc |D⁻¹ f G| * |D⁻¹ c F| * |D E_idx e| * |D⁻¹ a A| * |D⁻¹ b B| * |D⁻¹ d C| *
                |covDeriv14_4 g_pb (covDeriv13_4 g_pb (riemann4 g_pb)) z_base f c e a b d|
              ≤ (((((C_chart * C_chart) * C_chart) * C_chart) * C_chart) * C_chart) * C_chart :=
                mul_le_mul p5 (hCov2R_bd f c e a b d) (abs_nonneg _) (by positivity)
            _ = C_chart ^ 6 * C_chart := by ring
      _ = C_geom := by
          dsimp [C_geom]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]; ring
  · have hL_zb : L_pb z_base = mkVec4 0 ((a₀ ^ 2 * (1 + (q 2) ^ 2))⁻¹) 0 0 := by
      dsimp only [L_pb, Ξ]
      rw [hLpb_eq z_base hzb_box, hq_zb]
    have h1 : ∑ σ : Fin 4, E_inv A σ * (r_star * L₀ x σ) = ∑ e : Fin 4, D A e * L_pb z_base e := by
      rw [hEinv_eq_DJinv, ← hΞ_x]
      dsimp only [L_pb, pullbackVec4, J]
      simp only [WithLp.equiv_symm_apply, PiLp.smul_apply, smul_eq_mul, Matrix.mul_apply,
        Fin.sum_univ_four]; ring
    rw [h1, hL_zb]
    have hΓ_ne : a₀ ^ 2 * (1 + (q 2) ^ 2) ≠ 0 := by positivity
    have hz1 : z_base 1 = 1 := hzb.2.1
    simp only [Fin.sum_univ_four, mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three, mul_zero,
      zero_add, add_zero]
    dsimp only [D, sphereGraphAdapterMat4]
    rw [hq_zb, hz1, inv_one, one_mul]
    fin_cases A <;> simp [padVec3_4] <;> field_simp [hΓ_ne]
  · have hcov1L_scale : ∀ α σ : Fin 4,
        r_star * covDerivVec10_4 g L₀ x α σ = covDerivVec10_4 g (fun y => r_star • L₀ y) x α σ := by
      intro α σ; unfold covDerivVec10_4
      have hLd : DifferentiableAt ℝ (fun y => L₀ y σ) x :=
        (((contDiffOn_const (c := EuclideanSpace.proj (𝕜 := ℝ) σ)).clm_apply hL₀_sm).contDiffAt
          (hOpenU.mem_nhds (hΞ_x ▸ hΞ_maps hzb_box))).differentiableAt (by simp)
      simp only [PiLp.smul_apply, smul_eq_mul]
      rw [pderiv4_const_mul r_star hLd α, mul_add, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun l _ => by ring
    simp_rw [hcov1L_scale]
    have hpb : ∀ c e : Fin 4,
        (∑ α : Fin 4, ∑ σ : Fin 4,
          J α c * J⁻¹ e σ * covDerivVec10_4 g (fun y => r_star • L₀ y) x α σ) =
        covDerivVec10_4 g_pb L_pb z_base c e := fun c e => by
      rw [← hΞ_x, covDerivVec10_pullbackSym2_4_eq isOpen_dilationBox4 hOpenU hΞ_sm hΞ_maps
        hg_sm hSymmU hdetU hrL_sm hzb_box hJ_det c e]
    have heq : (∑ α : Fin 4, ∑ σ : Fin 4,
          E α A * E_inv B σ * covDerivVec10_4 g (fun y => r_star • L₀ y) x α σ) =
        ∑ c : Fin 4, ∑ e : Fin 4, D⁻¹ c A * D B e * covDerivVec10_4 g_pb L_pb z_base c e := by
      trans (∑ α : Fin 4, ∑ σ : Fin 4,
        (∑ c : Fin 4, J α c * D⁻¹ c A) * (∑ e : Fin 4, J⁻¹ e σ * D B e) *
          covDerivVec10_4 g (fun y => r_star • L₀ y) x α σ)
      · refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun σ _ => ?_
        rw [← hE_entry, ← hEinv_entry]
      · rw [sum_change_2 (covDerivVec10_4 g (fun y => r_star • L₀ y) x)
          (fun α c => J α c) (fun σ e => J⁻¹ e σ) (fun c => D⁻¹ c A) (fun e => D B e)]
        simp_rw [hpb]
    rw [heq]
    calc |∑ c : Fin 4, ∑ e : Fin 4, D⁻¹ c A * D B e * covDerivVec10_4 g_pb L_pb z_base c e|
        ≤ ∑ _c : Fin 4, ∑ _e : Fin 4, (C_chart ^ 2 * C_chart) := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun c _ => ?_)
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun e _ => ?_)
          rw [abs_mul, abs_mul]
          have p1 := mul_le_mul (hD_abs c A).2 (hD_abs B e).1 (abs_nonneg _) hCc_nn
          calc |D⁻¹ c A| * |D B e| * |covDerivVec10_4 g_pb L_pb z_base c e|
              ≤ (C_chart * C_chart) * C_chart := mul_le_mul p1 (hCov1L_bd c e) (abs_nonneg _) (by positivity)
            _ = C_chart ^ 2 * C_chart := by ring
      _ = (4 * C_chart) ^ 2 * C_chart := by simp; ring
      _ ≤ C_geom := hpow_le 2 (by norm_num)
  · have hcov2L_scale : ∀ β α σ : Fin 4,
        r_star * covDeriv2Vec10_4 g L₀ x β α σ =
          covDeriv2Vec10_4 g (fun y => r_star • L₀ y) x β α σ := by
      intro β α σ
      have hxU : x ∈ U := hΞ_x ▸ hΞ_maps hzb_box
      have hev1 : ∀ a' s' : Fin 4,
          (fun z => covDerivVec10_4 g (fun y => r_star • L₀ y) z a' s') =ᶠ[nhds x]
            fun z => r_star * covDerivVec10_4 g L₀ z a' s' := by
        intro a' s'
        filter_upwards [hOpenU.mem_nhds hxU] with z hz
        unfold covDerivVec10_4
        have hLd : DifferentiableAt ℝ (fun y => L₀ y s') z :=
          (((contDiffOn_const (c := EuclideanSpace.proj (𝕜 := ℝ) s')).clm_apply hL₀_sm).contDiffAt
            (hOpenU.mem_nhds hz)).differentiableAt (by simp)
        simp only [PiLp.smul_apply, smul_eq_mul]
        rw [pderiv4_const_mul r_star hLd a', mul_add, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun l _ => by ring
      unfold covDeriv2Vec10_4 covDeriv11_4
      have hp : pderiv4 β (fun z => covDerivVec10_4 g (fun y => r_star • L₀ y) z α σ) x =
          r_star * pderiv4 β (fun z => covDerivVec10_4 g L₀ z α σ) x := by
        have hcon : pderiv4 β (fun z => covDerivVec10_4 g (fun y => r_star • L₀ y) z α σ) x =
            pderiv4 β (fun z => r_star * covDerivVec10_4 g L₀ z α σ) x := by
          unfold pderiv4; rw [(hev1 α σ).fderiv_eq]
        have hcd_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => covDerivVec10_4 g L₀ z α σ) U := by
          unfold covDerivVec10_4
          have hLc := (contDiffOn_const (c := EuclideanSpace.proj (𝕜 := ℝ) σ)).clm_apply hL₀_sm
          exact (contDiffOn_pderiv4_of_isOpen hOpenU hLc α).add
            (ContDiffOn.sum fun l _ => (contDiffOn_christoffel4 hOpenU hg_sm hdetU σ α l).mul
              ((contDiffOn_const (c := EuclideanSpace.proj (𝕜 := ℝ) l)).clm_apply hL₀_sm))
        rw [hcon]
        exact pderiv4_const_mul r_star
          ((hcd_sm.contDiffAt (hOpenU.mem_nhds hxU)).differentiableAt (by simp)) β
      rw [hp]
      have hpt : ∀ a' s' : Fin 4,
          covDerivVec10_4 g (fun y => r_star • L₀ y) x a' s' = r_star * covDerivVec10_4 g L₀ x a' s' :=
        fun a' s' => (hev1 a' s').self_of_nhds
      simp_rw [hpt]
      simp only [Fin.sum_univ_four]; ring
    simp_rw [hcov2L_scale]
    have hpb : ∀ f c e : Fin 4,
        (∑ β : Fin 4, ∑ α : Fin 4, ∑ σ : Fin 4,
          J β f * J α c * J⁻¹ e σ *
            covDeriv2Vec10_4 g (fun y => r_star • L₀ y) x β α σ) =
        covDeriv2Vec10_4 g_pb L_pb z_base f c e := fun f c e => by
      rw [← hΞ_x, covDeriv2Vec10_pullbackSym2_4_eq isOpen_dilationBox4 hOpenU hΞ_sm hΞ_maps
        hg_sm hSymmU hdetU hrL_sm hzb_box hJ_det f c e]
    have heq : (∑ β : Fin 4, ∑ α : Fin 4, ∑ σ : Fin 4,
          E β C * E α A * E_inv B σ *
            covDeriv2Vec10_4 g (fun y => r_star • L₀ y) x β α σ) =
        ∑ f : Fin 4, ∑ c : Fin 4, ∑ e : Fin 4,
          D⁻¹ f C * D⁻¹ c A * D B e * covDeriv2Vec10_4 g_pb L_pb z_base f c e := by
      trans (∑ β : Fin 4, ∑ α : Fin 4, ∑ σ : Fin 4,
        (∑ f : Fin 4, J β f * D⁻¹ f C) * (∑ c : Fin 4, J α c * D⁻¹ c A) *
          (∑ e : Fin 4, J⁻¹ e σ * D B e) *
          covDeriv2Vec10_4 g (fun y => r_star • L₀ y) x β α σ)
      · refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ =>
          Finset.sum_congr rfl fun σ _ => ?_
        rw [← hE_entry, ← hE_entry, ← hEinv_entry]
      · rw [sum_change_3 (covDeriv2Vec10_4 g (fun y => r_star • L₀ y) x)
          (fun β f => J β f) (fun α c => J α c) (fun σ e => J⁻¹ e σ)
          (fun f => D⁻¹ f C) (fun c => D⁻¹ c A) (fun e => D B e)]
        simp_rw [hpb]
    rw [heq]
    calc |∑ f : Fin 4, ∑ c : Fin 4, ∑ e : Fin 4,
            D⁻¹ f C * D⁻¹ c A * D B e * covDeriv2Vec10_4 g_pb L_pb z_base f c e|
        ≤ ∑ _f : Fin 4, ∑ _c : Fin 4, ∑ _e : Fin 4, (C_chart ^ 3 * C_chart) := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun f _ => ?_)
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun c _ => ?_)
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun e _ => ?_)
          rw [abs_mul, abs_mul, abs_mul]
          have p1 := mul_le_mul (hD_abs f C).2 (hD_abs c A).2 (abs_nonneg _) hCc_nn
          have p2 := mul_le_mul p1 (hD_abs B e).1 (abs_nonneg _) (by positivity)
          calc |D⁻¹ f C| * |D⁻¹ c A| * |D B e| * |covDeriv2Vec10_4 g_pb L_pb z_base f c e|
              ≤ ((C_chart * C_chart) * C_chart) * C_chart :=
                mul_le_mul p2 (hCov2L_bd f c e) (abs_nonneg _) (by positivity)
            _ = C_chart ^ 3 * C_chart := by ring
      _ = (4 * C_chart) ^ 3 * C_chart := by simp; ring
      _ ≤ C_geom := hpow_le 3 (by norm_num)

end TruthMines.RotatingDegenerateHawkingRigidity
