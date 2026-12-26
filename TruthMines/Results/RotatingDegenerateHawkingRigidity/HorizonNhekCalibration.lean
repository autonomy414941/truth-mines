module

public import TruthMines.Results.RotatingDegenerateHawkingRigidity.HorizonAffineChart

/-!
# Step 1C-1: Near-horizon vacuum Ricci evaluation, NHEK identification and transverse jet induction

Parts 1 and 2 in `HorizonAffineChart` construct the affine Gaussian null metric.
**Part 3**: Evaluation of the 4D pure-vacuum Ricci equations `Ric(g) = 0` on `G_aff`, invoking
   `near_horizon_axisymmetric_vacuum_ode_unique` and
   `near_horizon_extremal_kerr_radial_calibration` to identify the exact extremal Kerr / NHEK
   horizon profiles and establish all-order transverse axial jet vanishing
   `∂_1^m ∂_3 G_aff|_{r_aff = 0} = 0` (`∀ m ∈ ℕ`), packaged in
   `exists_calibrated_affine_gnc_horizon_data`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Filter Finset Function intervalIntegral Matrix MeasureTheory Metric Set
open scoped ContDiff Real Topology

open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.RotatingDegenerateHawkingRigidity

/-! ### Part 3: Near-Horizon Vacuum Ricci Evaluation, NHEK Identification, and All-Order Transverse Axial Jet Induction -/

/-- Horizon jet flatness up to transverse order `m` on an open set `V ⊆ Vec4`: `f` is `C^∞` on `V`
and `iterPderiv4 L f z = 0` for all `z ∈ V` with `z 1 = 0` whenever `L` contains at most `m` copies
of the transverse index `1`. -/
def IsHorFlatUpTo (V : Set Vec4) (m : ℕ) (f : Vec4 → ℝ) : Prop :=
  ContDiffOn ℝ (⊤ : ℕ∞) f V ∧
  ∀ L : List (Fin 4), L.count 1 ≤ m →
    ∀ z ∈ V, z 1 = 0 → iterPderiv4 L f z = 0

/-- Axial/helical jet flatness up to transverse order `m` on an open set `V ⊆ Vec4`: `f` is `C^∞`
on `V` and both `pderiv4 0 f` and `pderiv4 3 f` satisfy `IsHorFlatUpTo V m`. -/
def IsAxialFlatUpTo (V : Set Vec4) (m : ℕ) (f : Vec4 → ℝ) : Prop :=
  ContDiffOn ℝ (⊤ : ℕ∞) f V ∧
  IsHorFlatUpTo V m (pderiv4 0 f) ∧
  IsHorFlatUpTo V m (pderiv4 3 f)

private lemma pderiv4_tangential_zero_of_hor_zero {V : Set Vec4} (hOpen : IsOpen V)
    {h : Vec4 → ℝ} (hh : ContDiffOn ℝ (⊤ : ℕ∞) h V)
    (hzero : ∀ z ∈ V, z 1 = 0 → h z = 0)
    {D : Fin 4} (hD : D ≠ 1) {z : Vec4} (hz : z ∈ V) (hz1 : z 1 = 0) :
    pderiv4 D h z = 0 := by
  have hd : DifferentiableAt ℝ h z := (hh.contDiffAt (hOpen.mem_nhds hz)).differentiableAt (by simp)
  let γ : ℝ → Vec4 := fun t => z + (t - z D) • basisVec4 D
  have hγ_cont : Continuous γ :=
    continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const)
  have hγ_at : γ (z D) = z := by simp [γ]
  have hγ_d : HasDerivAt γ (basisVec4 D) (z D) := by
    have h1 : HasDerivAt (fun t : ℝ => t - z D) 1 (z D) := by
      simpa using (hasDerivAt_id (z D)).sub_const (z D)
    have h2 := h1.smul_const (basisVec4 D)
    rw [one_smul] at h2
    simpa [γ] using h2.const_add z
  have hd' : DifferentiableAt ℝ h (γ (z D)) := by rwa [hγ_at]
  have hc1 : HasDerivAt (h ∘ γ) (pderiv4 D h z) (z D) := by
    have h1 := hd'.hasFDerivAt.comp_hasDerivAt (z D) hγ_d
    rwa [hγ_at] at h1
  have hev0 : (h ∘ γ) =ᶠ[𝓝 (z D)] fun _ : ℝ => (0 : ℝ) := by
    have hmem : {t : ℝ | γ t ∈ V} ∈ 𝓝 (z D) :=
      hγ_cont.continuousAt.preimage_mem_nhds (by rw [hγ_at]; exact hOpen.mem_nhds hz)
    filter_upwards [hmem] with t ht
    have ht1 : (γ t) 1 = 0 := by
      fin_cases D
      · simp [γ, hz1, basisVec4, EuclideanSpace.single]
      · exact absurd rfl hD
      · simp [γ, hz1, basisVec4, EuclideanSpace.single]
      · simp [γ, hz1, basisVec4, EuclideanSpace.single]
    exact hzero (γ t) ht ht1
  exact hc1.unique ((hasDerivAt_const (z D) (0 : ℝ)).congr_of_eventuallyEq hev0)

private lemma list_perm_tangential_append_replicate_one (L : List (Fin 4)) :
    ∃ L_tang : List (Fin 4),
      (∀ c ∈ L_tang, c ≠ 1) ∧ L.Perm (L_tang ++ List.replicate (L.count 1) 1) := by
  induction L with
  | nil => exact ⟨[], fun _ h => absurd h (List.not_mem_nil), List.Perm.nil⟩
  | cons μ L' ih =>
      rcases ih with ⟨L_tang, htang, hperm⟩
      by_cases hμ : μ = 1
      · subst hμ
        refine ⟨L_tang, htang, ?_⟩
        have hcnt : ((1 : Fin 4) :: L').count 1 = L'.count 1 + 1 := by simp
        rw [hcnt, List.replicate_succ]
        exact (hperm.cons 1).trans List.perm_middle.symm
      · refine ⟨μ :: L_tang, ?_, ?_⟩
        · intro c hc
          rcases List.mem_cons.mp hc with rfl | hc'
          · exact hμ
          · exact htang c hc'
        · have hcnt : (μ :: L').count 1 = L'.count 1 := by
            fin_cases μ <;> simp_all
          rw [hcnt, List.cons_append]
          exact hperm.cons μ

private lemma isHorFlatUpTo_of_replicate {V : Set Vec4} (hOpen : IsOpen V)
    {m : ℕ} {f : Vec4 → ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f V)
    (hrep : ∀ k ≤ m, ∀ z ∈ V, z 1 = 0 → iterPderiv4 (List.replicate k 1) f z = 0) :
    IsHorFlatUpTo V m f := by
  refine ⟨hf, fun L hL z hz hz1 => ?_⟩
  rcases list_perm_tangential_append_replicate_one L with ⟨L_tang, htang, hperm⟩
  rw [iterPderiv4_perm hOpen hf hperm hz, iterPderiv4_append]
  let h_base := iterPderiv4 (List.replicate (L.count 1) 1) f
  have hbase_sm : ContDiffOn ℝ (⊤ : ℕ∞) h_base V :=
    contDiffOn_iterPderiv4 hOpen hf _
  have hbase_zero : ∀ w ∈ V, w 1 = 0 → h_base w = 0 :=
    fun w hw hw1 => hrep (L.count 1) hL w hw hw1
  have hstep : ∀ Lt : List (Fin 4), (∀ c ∈ Lt, c ≠ 1) →
      ∀ w ∈ V, w 1 = 0 → iterPderiv4 Lt h_base w = 0 := by
    intro Lt
    induction Lt with
    | nil => exact fun _ w hw hw1 => hbase_zero w hw hw1
    | cons D Lt' ih =>
        intro hD_all w hw hw1
        have hD : D ≠ 1 := hD_all D (List.mem_cons_self ..)
        have hLt' : ∀ c ∈ Lt', c ≠ 1 := fun c hc => hD_all c (List.mem_cons_of_mem D hc)
        exact pderiv4_tangential_zero_of_hor_zero hOpen
          (contDiffOn_iterPderiv4 hOpen hbase_sm Lt')
          (ih hLt') hD hw hw1
  exact hstep L_tang htang z hz hz1

private lemma IsHorFlatUpTo.mono_nat {V : Set Vec4} {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂)
    {f : Vec4 → ℝ} (hf : IsHorFlatUpTo V m₂ f) :
    IsHorFlatUpTo V m₁ f :=
  ⟨hf.1, fun L hL z hz hz1 => hf.2 L (le_trans hL hle) z hz hz1⟩

private lemma IsHorFlatUpTo.congr_on {V : Set Vec4} (hOpen : IsOpen V) {m : ℕ}
    {f₁ f₂ : Vec4 → ℝ} (hf₁ : IsHorFlatUpTo V m f₁) (heq : EqOn f₁ f₂ V) :
    IsHorFlatUpTo V m f₂ := by
  refine ⟨hf₁.1.congr heq.symm, fun L hL z hz hz1 => ?_⟩
  have hev : f₂ =ᶠ[𝓝 z] f₁ := by
    filter_upwards [hOpen.mem_nhds hz] with w hw using (heq hw).symm
  rw [iterPderiv4_congr_nhds L hev]
  exact hf₁.2 L hL z hz hz1

private lemma isHorFlatUpTo_zero (V : Set Vec4) (m : ℕ) :
    IsHorFlatUpTo V m (fun _ => (0 : ℝ)) :=
  ⟨contDiffOn_const, fun L _ z _ _ => by simp [iterPderiv4_const]⟩

private lemma IsHorFlatUpTo.add {V : Set Vec4} (hOpen : IsOpen V) {m : ℕ}
    {f₁ f₂ : Vec4 → ℝ} (h₁ : IsHorFlatUpTo V m f₁) (h₂ : IsHorFlatUpTo V m f₂) :
    IsHorFlatUpTo V m (fun w => f₁ w + f₂ w) := by
  refine ⟨h₁.1.add h₂.1, fun L hL z hz hz1 => ?_⟩
  rw [iterPderiv4_add hOpen h₁.1 h₂.1 L hz, h₁.2 L hL z hz hz1, h₂.2 L hL z hz hz1, add_zero]

private lemma IsHorFlatUpTo.neg {V : Set Vec4} (hOpen : IsOpen V) {m : ℕ}
    {f : Vec4 → ℝ} (hf : IsHorFlatUpTo V m f) :
    IsHorFlatUpTo V m (fun w => -f w) := by
  refine ⟨hf.1.neg, fun L hL z hz hz1 => ?_⟩
  rw [iterPderiv4_neg hOpen hf.1 L hz, hf.2 L hL z hz hz1, neg_zero]

private lemma IsHorFlatUpTo.sub {V : Set Vec4} (hOpen : IsOpen V) {m : ℕ}
    {f₁ f₂ : Vec4 → ℝ} (h₁ : IsHorFlatUpTo V m f₁) (h₂ : IsHorFlatUpTo V m f₂) :
    IsHorFlatUpTo V m (fun w => f₁ w - f₂ w) := by
  refine ⟨h₁.1.sub h₂.1, fun L hL z hz hz1 => ?_⟩
  rw [iterPderiv4_sub hOpen h₁.1 h₂.1 L hz, h₁.2 L hL z hz hz1, h₂.2 L hL z hz hz1, sub_self]

private lemma IsHorFlatUpTo.const_mul {V : Set Vec4} (hOpen : IsOpen V) (c : ℝ) {m : ℕ}
    {f : Vec4 → ℝ} (hf : IsHorFlatUpTo V m f) :
    IsHorFlatUpTo V m (fun w => c * f w) := by
  refine ⟨contDiffOn_const.mul hf.1, fun L hL z hz hz1 => ?_⟩
  rw [iterPderiv4_const_mul hOpen c hf.1 L hz, hf.2 L hL z hz hz1, mul_zero]

private lemma IsHorFlatUpTo.sum {ι : Type*} (s : Finset ι) {V : Set Vec4} (hOpen : IsOpen V)
    {m : ℕ} {f : ι → Vec4 → ℝ} (hf : ∀ i ∈ s, IsHorFlatUpTo V m (f i)) :
    IsHorFlatUpTo V m (fun w => ∑ i ∈ s, f i w) := by
  refine ⟨ContDiffOn.sum fun i hi => (hf i hi).1, fun L hL z hz hz1 => ?_⟩
  rw [iterPderiv4_sum s hOpen (fun i hi => (hf i hi).1) L hz]
  exact Finset.sum_eq_zero fun i hi => (hf i hi).2 L hL z hz hz1

private lemma IsHorFlatUpTo.pderiv_tangential {V : Set Vec4} (hOpen : IsOpen V) {m : ℕ}
    {D : Fin 4} (hD : D ≠ 1) {f : Vec4 → ℝ} (hf : IsHorFlatUpTo V m f) :
    IsHorFlatUpTo V m (pderiv4 D f) := by
  refine ⟨contDiffOn_pderiv4_of_isOpen hOpen hf.1 D, fun L hL z hz hz1 => ?_⟩
  have hrw : iterPderiv4 L (pderiv4 D f) z = iterPderiv4 (L ++ [D]) f z := by
    rw [iterPderiv4_append]; rfl
  rw [hrw]
  have hcnt : (L ++ [D]).count 1 = L.count 1 := by fin_cases D <;> simp_all
  exact hf.2 (L ++ [D]) (hcnt.symm ▸ hL) z hz hz1

private lemma IsHorFlatUpTo.pderiv_one {V : Set Vec4} (hOpen : IsOpen V) {m : ℕ}
    {f : Vec4 → ℝ} (hf : IsHorFlatUpTo V (m + 1) f) :
    IsHorFlatUpTo V m (pderiv4 1 f) := by
  refine ⟨contDiffOn_pderiv4_of_isOpen hOpen hf.1 1, fun L hL z hz hz1 => ?_⟩
  have hrw : iterPderiv4 L (pderiv4 1 f) z = iterPderiv4 (L ++ [1]) f z := by
    rw [iterPderiv4_append]; rfl
  rw [hrw]
  have hcnt : (L ++ [1]).count 1 = L.count 1 + 1 := by simp
  exact hf.2 (L ++ [1]) (by omega) z hz hz1

private lemma iterPderiv4_cons_mul {V : Set Vec4} (hOpen : IsOpen V)
    (μ : Fin 4) (L : List (Fin 4)) {f₁ f₂ : Vec4 → ℝ}
    (hf₁ : ContDiffOn ℝ (⊤ : ℕ∞) f₁ V) (hf₂ : ContDiffOn ℝ (⊤ : ℕ∞) f₂ V)
    {z : Vec4} (hz : z ∈ V) :
    iterPderiv4 (μ :: L) (fun w => f₁ w * f₂ w) z =
      iterPderiv4 L (fun w => pderiv4 μ f₁ w * f₂ w) z +
      iterPderiv4 L (fun w => f₁ w * pderiv4 μ f₂ w) z := by
  have hperm : (μ :: L).Perm (L ++ [μ]) := (List.perm_append_singleton μ L).symm
  rw [iterPderiv4_perm hOpen (hf₁.mul hf₂) hperm hz, iterPderiv4_append]
  have hev : iterPderiv4 [μ] (fun w => f₁ w * f₂ w) =ᶠ[𝓝 z]
      fun w => pderiv4 μ f₁ w * f₂ w + f₁ w * pderiv4 μ f₂ w := by
    filter_upwards [hOpen.mem_nhds hz] with w hw
    have hd₁ : DifferentiableAt ℝ f₁ w :=
      (hf₁.contDiffAt (hOpen.mem_nhds hw)).differentiableAt (by simp)
    have hd₂ : DifferentiableAt ℝ f₂ w :=
      (hf₂.contDiffAt (hOpen.mem_nhds hw)).differentiableAt (by simp)
    simpa [iterPderiv4] using pderiv4_mul hd₁ hd₂ μ
  rw [iterPderiv4_congr_nhds L hev]
  exact iterPderiv4_add hOpen
    ((contDiffOn_pderiv4_of_isOpen hOpen hf₁ μ).mul hf₂)
    (hf₁.mul (contDiffOn_pderiv4_of_isOpen hOpen hf₂ μ)) L hz

/-- Ideal property of `IsHorFlatUpTo`: multiplying an `m`-flat function by ANY smooth function
preserves `IsHorFlatUpTo V m`. -/
private lemma IsHorFlatUpTo.mul_smooth_right {V : Set Vec4} (hOpen : IsOpen V) {m : ℕ}
    {f₁ f₂ : Vec4 → ℝ} (h₁ : IsHorFlatUpTo V m f₁) (h₂ : ContDiffOn ℝ (⊤ : ℕ∞) f₂ V) :
    IsHorFlatUpTo V m (fun w => f₁ w * f₂ w) := by
  refine ⟨h₁.1.mul h₂, ?_⟩
  intro L
  induction L generalizing m f₁ f₂ with
  | nil =>
      intro _ z hz hz1
      have h0 : f₁ z = 0 := h₁.2 [] (Nat.zero_le m) z hz hz1
      simp [h0]
  | cons μ L' ih =>
      intro hL z hz hz1
      rw [iterPderiv4_cons_mul hOpen μ L' h₁.1 h₂ hz]
      have hdf₂ := contDiffOn_pderiv4_of_isOpen hOpen h₂ μ
      by_cases hμ : μ = 1
      · subst hμ
        have hcnt : ((1 : Fin 4) :: L').count 1 = L'.count 1 + 1 := by simp
        cases m with
        | zero => omega
        | succ m' =>
            have hL' : L'.count 1 ≤ m' := by omega
            rw [ih (h₁.pderiv_one hOpen) h₂ hL' z hz hz1,
                ih (h₁.mono_nat (Nat.le_succ m')) hdf₂ hL' z hz hz1, add_zero]
      · have hcnt : (μ :: L').count 1 = L'.count 1 := by fin_cases μ <;> simp_all
        have hL' : L'.count 1 ≤ m := hcnt ▸ hL
        rw [ih (h₁.pderiv_tangential hOpen hμ) h₂ hL' z hz hz1,
            ih h₁ hdf₂ hL' z hz hz1, add_zero]

private lemma IsHorFlatUpTo.mul_smooth_left {V : Set Vec4} (hOpen : IsOpen V) {m : ℕ}
    {f₁ f₂ : Vec4 → ℝ} (h₁ : ContDiffOn ℝ (⊤ : ℕ∞) f₁ V) (h₂ : IsHorFlatUpTo V m f₂) :
    IsHorFlatUpTo V m (fun w => f₁ w * f₂ w) :=
  (h₂.mul_smooth_right hOpen h₁).congr_on hOpen fun w _ => mul_comm (f₂ w) (f₁ w)

/-- Vanishing-order addition for products: `IsHorFlatUpTo V a f₁` and `IsHorFlatUpTo V b f₂`
imply `IsHorFlatUpTo V (a + b + 1) (f₁ * f₂)`. -/
private lemma IsHorFlatUpTo.mul_orders {V : Set Vec4} (hOpen : IsOpen V) {a b : ℕ}
    {f₁ f₂ : Vec4 → ℝ} (h₁ : IsHorFlatUpTo V a f₁) (h₂ : IsHorFlatUpTo V b f₂) :
    IsHorFlatUpTo V (a + b + 1) (fun w => f₁ w * f₂ w) := by
  refine ⟨h₁.1.mul h₂.1, ?_⟩
  intro L
  induction L generalizing a b f₁ f₂ with
  | nil =>
      intro _ z hz hz1
      have h0 : f₁ z = 0 := h₁.2 [] (Nat.zero_le a) z hz hz1
      simp [h0]
  | cons μ L' ih =>
      intro hL z hz hz1
      rw [iterPderiv4_cons_mul hOpen μ L' h₁.1 h₂.1 hz]
      by_cases hμ : μ = 1
      · subst hμ
        have hcnt : ((1 : Fin 4) :: L').count 1 = L'.count 1 + 1 := by simp
        have hL' : L'.count 1 ≤ a + b := by omega
        have ht1 : iterPderiv4 L' (fun w => pderiv4 1 f₁ w * f₂ w) z = 0 := by
          cases a with
          | zero =>
              exact (h₂.mul_smooth_left hOpen
                (contDiffOn_pderiv4_of_isOpen hOpen h₁.1 1)).2 L' (by omega) z hz hz1
          | succ a' =>
              exact ih (h₁.pderiv_one hOpen) h₂ (by omega) z hz hz1
        have ht2 : iterPderiv4 L' (fun w => f₁ w * pderiv4 1 f₂ w) z = 0 := by
          cases b with
          | zero =>
              exact (h₁.mul_smooth_right hOpen
                (contDiffOn_pderiv4_of_isOpen hOpen h₂.1 1)).2 L' (by omega) z hz hz1
          | succ b' =>
              exact ih h₁ (h₂.pderiv_one hOpen) (by omega) z hz hz1
        rw [ht1, ht2, add_zero]
      · have hcnt : (μ :: L').count 1 = L'.count 1 := by fin_cases μ <;> simp_all
        have hL' : L'.count 1 ≤ a + b + 1 := hcnt ▸ hL
        rw [ih (h₁.pderiv_tangential hOpen hμ) h₂ hL' z hz hz1,
            ih h₁ (h₂.pderiv_tangential hOpen hμ) hL' z hz hz1, add_zero]

private lemma IsAxialFlatUpTo.mono_nat {V : Set Vec4} {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂)
    {f : Vec4 → ℝ} (hf : IsAxialFlatUpTo V m₂ f) :
    IsAxialFlatUpTo V m₁ f :=
  ⟨hf.1, hf.2.1.mono_nat hle, hf.2.2.mono_nat hle⟩

private lemma IsAxialFlatUpTo.congr_on {V : Set Vec4} (hOpen : IsOpen V) {m : ℕ}
    {f₁ f₂ : Vec4 → ℝ} (hf₁ : IsAxialFlatUpTo V m f₁) (heq : EqOn f₁ f₂ V) :
    IsAxialFlatUpTo V m f₂ := by
  have hp_eq : ∀ d : Fin 4, EqOn (pderiv4 d f₁) (pderiv4 d f₂) V := by
    intro d w hw
    have hev : f₁ =ᶠ[𝓝 w] f₂ := by
      filter_upwards [hOpen.mem_nhds hw] with u hu using heq hu
    unfold pderiv4; rw [hev.fderiv_eq]
  exact ⟨hf₁.1.congr heq.symm, hf₁.2.1.congr_on hOpen (hp_eq 0),
    hf₁.2.2.congr_on hOpen (hp_eq 3)⟩

private lemma isAxialFlatUpTo_const {V : Set Vec4} (hOpen : IsOpen V) (m : ℕ) (c : ℝ) :
    IsAxialFlatUpTo V m (fun _ => c) := by
  have hp : ∀ d : Fin 4, EqOn (fun _ : Vec4 => (0 : ℝ)) (pderiv4 d (fun _ => c)) V := by
    intro d w _; unfold pderiv4; simp
  exact ⟨contDiffOn_const,
    (isHorFlatUpTo_zero V m).congr_on hOpen (hp 0),
    (isHorFlatUpTo_zero V m).congr_on hOpen (hp 3)⟩

private lemma IsAxialFlatUpTo.add {V : Set Vec4} (hOpen : IsOpen V) {m : ℕ}
    {f₁ f₂ : Vec4 → ℝ} (h₁ : IsAxialFlatUpTo V m f₁) (h₂ : IsAxialFlatUpTo V m f₂) :
    IsAxialFlatUpTo V m (fun w => f₁ w + f₂ w) := by
  have hp : ∀ d : Fin 4, EqOn (fun w => pderiv4 d f₁ w + pderiv4 d f₂ w)
      (pderiv4 d (fun w => f₁ w + f₂ w)) V := by
    intro d w hw
    have hd₁ := (h₁.1.contDiffAt (hOpen.mem_nhds hw)).differentiableAt (by simp)
    have hd₂ := (h₂.1.contDiffAt (hOpen.mem_nhds hw)).differentiableAt (by simp)
    unfold pderiv4
    change fderiv ℝ f₁ w (basisVec4 d) + fderiv ℝ f₂ w (basisVec4 d) =
      fderiv ℝ (f₁ + f₂) w (basisVec4 d)
    rw [fderiv_add hd₁ hd₂]; rfl
  exact ⟨h₁.1.add h₂.1,
    (h₁.2.1.add hOpen h₂.2.1).congr_on hOpen (hp 0),
    (h₁.2.2.add hOpen h₂.2.2).congr_on hOpen (hp 3)⟩

private lemma IsAxialFlatUpTo.neg {V : Set Vec4} (hOpen : IsOpen V) {m : ℕ}
    {f : Vec4 → ℝ} (hf : IsAxialFlatUpTo V m f) :
    IsAxialFlatUpTo V m (fun w => -f w) := by
  have hp : ∀ d : Fin 4, EqOn (fun w => -pderiv4 d f w) (pderiv4 d (fun w => -f w)) V := by
    intro d w _
    unfold pderiv4
    change -fderiv ℝ f w (basisVec4 d) = fderiv ℝ (-f) w (basisVec4 d)
    rw [fderiv_neg]; rfl
  exact ⟨hf.1.neg,
    (hf.2.1.neg hOpen).congr_on hOpen (hp 0),
    (hf.2.2.neg hOpen).congr_on hOpen (hp 3)⟩

private lemma IsAxialFlatUpTo.sub {V : Set Vec4} (hOpen : IsOpen V) {m : ℕ}
    {f₁ f₂ : Vec4 → ℝ} (h₁ : IsAxialFlatUpTo V m f₁) (h₂ : IsAxialFlatUpTo V m f₂) :
    IsAxialFlatUpTo V m (fun w => f₁ w - f₂ w) := by
  have hfn : (fun w => f₁ w - f₂ w) = fun w => f₁ w + (-f₂ w) := by
    ext w; exact sub_eq_add_neg _ _
  rw [hfn]; exact h₁.add hOpen (h₂.neg hOpen)

private lemma IsAxialFlatUpTo.const_mul {V : Set Vec4} (hOpen : IsOpen V) (c : ℝ) {m : ℕ}
    {f : Vec4 → ℝ} (hf : IsAxialFlatUpTo V m f) :
    IsAxialFlatUpTo V m (fun w => c * f w) := by
  have hp : ∀ d : Fin 4, EqOn (fun w => c * pderiv4 d f w)
      (pderiv4 d (fun w => c * f w)) V := by
    intro d w hw
    have hd := (hf.1.contDiffAt (hOpen.mem_nhds hw)).differentiableAt (by simp)
    exact (pderiv4_const_mul c hd d).symm
  exact ⟨contDiffOn_const.mul hf.1,
    (hf.2.1.const_mul hOpen c).congr_on hOpen (hp 0),
    (hf.2.2.const_mul hOpen c).congr_on hOpen (hp 3)⟩

private lemma IsAxialFlatUpTo.sum {ι : Type*} (s : Finset ι) {V : Set Vec4} (hOpen : IsOpen V)
    {m : ℕ} {f : ι → Vec4 → ℝ} (hf : ∀ i ∈ s, IsAxialFlatUpTo V m (f i)) :
    IsAxialFlatUpTo V m (fun w => ∑ i ∈ s, f i w) := by
  have hp : ∀ d : Fin 4, EqOn (fun w => ∑ i ∈ s, pderiv4 d (f i) w)
      (pderiv4 d (fun w => ∑ i ∈ s, f i w)) V := by
    intro d w hw
    exact (pderiv4_sum s (fun i hi =>
      (((hf i hi).1.contDiffAt (hOpen.mem_nhds hw)).differentiableAt (by simp))) d).symm
  exact ⟨ContDiffOn.sum fun i hi => (hf i hi).1,
    (IsHorFlatUpTo.sum s hOpen fun i hi => (hf i hi).2.1).congr_on hOpen (hp 0),
    (IsHorFlatUpTo.sum s hOpen fun i hi => (hf i hi).2.2).congr_on hOpen (hp 3)⟩

private lemma IsAxialFlatUpTo.mul {V : Set Vec4} (hOpen : IsOpen V) {m : ℕ}
    {f₁ f₂ : Vec4 → ℝ} (h₁ : IsAxialFlatUpTo V m f₁) (h₂ : IsAxialFlatUpTo V m f₂) :
    IsAxialFlatUpTo V m (fun w => f₁ w * f₂ w) := by
  have hp : ∀ d : Fin 4, EqOn (fun w => pderiv4 d f₁ w * f₂ w + f₁ w * pderiv4 d f₂ w)
      (pderiv4 d (fun w => f₁ w * f₂ w)) V := by
    intro d w hw
    have hd₁ := (h₁.1.contDiffAt (hOpen.mem_nhds hw)).differentiableAt (by simp)
    have hd₂ := (h₂.1.contDiffAt (hOpen.mem_nhds hw)).differentiableAt (by simp)
    exact (pderiv4_mul hd₁ hd₂ d).symm
  exact ⟨h₁.1.mul h₂.1,
    ((h₁.2.1.mul_smooth_right hOpen h₂.1).add hOpen
      (h₂.2.1.mul_smooth_left hOpen h₁.1)).congr_on hOpen (hp 0),
    ((h₁.2.2.mul_smooth_right hOpen h₂.1).add hOpen
      (h₂.2.2.mul_smooth_left hOpen h₁.1)).congr_on hOpen (hp 3)⟩

private lemma IsAxialFlatUpTo.inv {V : Set Vec4} (hOpen : IsOpen V) {m : ℕ}
    {h : Vec4 → ℝ} (hh : IsAxialFlatUpTo V m h) (hne : ∀ w ∈ V, h w ≠ 0) :
    IsAxialFlatUpTo V m (fun w => (h w)⁻¹) := by
  have hinv_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun w => (h w)⁻¹) V := hh.1.inv hne
  have hsq_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun w => (h w)⁻¹ * (h w)⁻¹) V := hinv_sm.mul hinv_sm
  have hp : ∀ d : Fin 4, EqOn (fun w => -(pderiv4 d h w * ((h w)⁻¹ * (h w)⁻¹)))
      (pderiv4 d (fun w => (h w)⁻¹)) V :=
    fun d _ hw => (pderiv4_inv_of_contDiffOn hOpen hh.1 hne hw d).symm
  exact ⟨hinv_sm,
    ((hh.2.1.mul_smooth_right hOpen hsq_sm).neg hOpen).congr_on hOpen (hp 0),
    ((hh.2.2.mul_smooth_right hOpen hsq_sm).neg hOpen).congr_on hOpen (hp 3)⟩

private lemma IsAxialFlatUpTo.pderiv_tangential {V : Set Vec4} (hOpen : IsOpen V) {m : ℕ}
    {D : Fin 4} (hD : D ≠ 1) {f : Vec4 → ℝ} (hf : IsAxialFlatUpTo V m f) :
    IsAxialFlatUpTo V m (pderiv4 D f) := by
  have hp : ∀ d : Fin 4, EqOn (pderiv4 D (pderiv4 d f)) (pderiv4 d (pderiv4 D f)) V :=
    fun d _ hw => pderiv4_comm_of_contDiffOn hOpen hf.1 hw D d
  exact ⟨contDiffOn_pderiv4_of_isOpen hOpen hf.1 D,
    (hf.2.1.pderiv_tangential hOpen hD).congr_on hOpen (hp 0),
    (hf.2.2.pderiv_tangential hOpen hD).congr_on hOpen (hp 3)⟩

private lemma IsAxialFlatUpTo.pderiv_one {V : Set Vec4} (hOpen : IsOpen V) {m : ℕ}
    {f : Vec4 → ℝ} (hf : IsAxialFlatUpTo V (m + 1) f) :
    IsAxialFlatUpTo V m (pderiv4 1 f) := by
  have hp : ∀ d : Fin 4, EqOn (pderiv4 1 (pderiv4 d f)) (pderiv4 d (pderiv4 1 f)) V :=
    fun d _ hw => pderiv4_comm_of_contDiffOn hOpen hf.1 hw 1 d
  exact ⟨contDiffOn_pderiv4_of_isOpen hOpen hf.1 1,
    (hf.2.1.pderiv_one hOpen).congr_on hOpen (hp 0),
    (hf.2.2.pderiv_one hOpen).congr_on hOpen (hp 3)⟩

/-- Order-+1 upgrade for `f₁ * f₂`: if `f₁` is `IsAxialFlatUpTo V (m + 1)` and vanishes on
`{z ∈ V | z 1 = 0}`, and `f₂` is `IsAxialFlatUpTo V m`, then `f₁ * f₂` is
`IsAxialFlatUpTo V (m + 1)`. -/
private lemma IsAxialFlatUpTo.mul_of_flat_succ_and_zero_hor {V : Set Vec4} (hOpen : IsOpen V)
    {m : ℕ} {f₁ f₂ : Vec4 → ℝ}
    (h₁ : IsAxialFlatUpTo V (m + 1) f₁)
    (h₁_hor : ∀ z ∈ V, z 1 = 0 → f₁ z = 0)
    (h₂ : IsAxialFlatUpTo V m f₂) :
    IsAxialFlatUpTo V (m + 1) (fun w => f₁ w * f₂ w) := by
  have h₁_0 : IsHorFlatUpTo V 0 f₁ :=
    isHorFlatUpTo_of_replicate hOpen h₁.1 fun k hk z hz hz1 => by
      have hk0 : k = 0 := Nat.le_zero.mp hk
      subst hk0; exact h₁_hor z hz hz1
  have hp : ∀ d : Fin 4, EqOn (fun w => pderiv4 d f₁ w * f₂ w + f₁ w * pderiv4 d f₂ w)
      (pderiv4 d (fun w => f₁ w * f₂ w)) V := by
    intro d w hw
    have hd₁ := (h₁.1.contDiffAt (hOpen.mem_nhds hw)).differentiableAt (by simp)
    have hd₂ := (h₂.1.contDiffAt (hOpen.mem_nhds hw)).differentiableAt (by simp)
    exact (pderiv4_mul hd₁ hd₂ d).symm
  exact ⟨h₁.1.mul h₂.1,
    ((h₁.2.1.mul_smooth_right hOpen h₂.1).add hOpen
      (by simpa using h₁_0.mul_orders hOpen h₂.2.1)).congr_on hOpen (hp 0),
    ((h₁.2.2.mul_smooth_right hOpen h₂.1).add hOpen
      (by simpa using h₁_0.mul_orders hOpen h₂.2.2)).congr_on hOpen (hp 3)⟩

/-- Order-+2 upgrade for `f₁ * pderiv4 1 (pderiv4 1 g₂)` (`m ≥ 1`): if `f₁` is
`IsAxialFlatUpTo V m` and vanishes to second order on `{z ∈ V | z 1 = 0}` (`f₁ = 0` and
`pderiv4 1 f₁ = 0`), and `g₂` is `IsAxialFlatUpTo V m`, then
`w ↦ f₁ w * pderiv4 1 (pderiv4 1 g₂) w` is `IsAxialFlatUpTo V m`. -/
private lemma IsAxialFlatUpTo.mul_second_deriv_of_double_zero_hor {V : Set Vec4} (hOpen : IsOpen V)
    {m : ℕ} (hm : 1 ≤ m) {f₁ g₂ : Vec4 → ℝ}
    (h₁ : IsAxialFlatUpTo V m f₁)
    (h₁_hor0 : ∀ z ∈ V, z 1 = 0 → f₁ z = 0)
    (h₁_hor1 : ∀ z ∈ V, z 1 = 0 → pderiv4 1 f₁ z = 0)
    (hg₂ : IsAxialFlatUpTo V m g₂) :
    IsAxialFlatUpTo V m (fun w => f₁ w * pderiv4 1 (pderiv4 1 g₂) w) := by
  have h₁_flat1 : IsHorFlatUpTo V 1 f₁ :=
    isHorFlatUpTo_of_replicate hOpen h₁.1 fun k hk z hz hz1 => by
      interval_cases k
      · exact h₁_hor0 z hz hz1
      · exact h₁_hor1 z hz hz1
  let f₂ := pderiv4 1 (pderiv4 1 g₂)
  have hf₂_sm : ContDiffOn ℝ (⊤ : ℕ∞) f₂ V :=
    contDiffOn_pderiv4_of_isOpen hOpen (contDiffOn_pderiv4_of_isOpen hOpen hg₂.1 1) 1
  have hp : ∀ d : Fin 4, EqOn (fun w => pderiv4 d f₁ w * f₂ w + f₁ w * pderiv4 d f₂ w)
      (pderiv4 d (fun w => f₁ w * f₂ w)) V := by
    intro d w hw
    have hd₁ := (h₁.1.contDiffAt (hOpen.mem_nhds hw)).differentiableAt (by simp)
    have hd₂ := (hf₂_sm.contDiffAt (hOpen.mem_nhds hw)).differentiableAt (by simp)
    exact (pderiv4_mul hd₁ hd₂ d).symm
  have hsecond : ∀ d : Fin 4, (d = 0 ∨ d = 3) →
      IsHorFlatUpTo V m (fun w => f₁ w * pderiv4 d f₂ w) := by
    intro d hd
    cases m with
    | zero => omega
    | succ m' =>
        cases m' with
        | zero =>
            exact h₁_flat1.mul_smooth_right hOpen (contDiffOn_pderiv4_of_isOpen hOpen hf₂_sm d)
        | succ m'' =>
            have hg₂_dd : IsHorFlatUpTo V m'' (pderiv4 d f₂) := by
              have hcomm : EqOn (pderiv4 1 (pderiv4 1 (pderiv4 d g₂))) (pderiv4 d f₂) V := by
                intro w hw
                dsimp only [f₂]
                have hc1 : EqOn (pderiv4 1 (pderiv4 d g₂)) (pderiv4 d (pderiv4 1 g₂)) V :=
                  fun u hu => pderiv4_comm_of_contDiffOn hOpen hg₂.1 hu 1 d
                have hev1 : pderiv4 1 (pderiv4 d g₂) =ᶠ[𝓝 w] pderiv4 d (pderiv4 1 g₂) := by
                  filter_upwards [hOpen.mem_nhds hw] with u hu using hc1 hu
                have hp1 : pderiv4 1 (pderiv4 1 (pderiv4 d g₂)) w =
                    pderiv4 1 (pderiv4 d (pderiv4 1 g₂)) w := by
                  change fderiv ℝ (pderiv4 1 (pderiv4 d g₂)) w (basisVec4 1) =
                    fderiv ℝ (pderiv4 d (pderiv4 1 g₂)) w (basisVec4 1)
                  rw [hev1.fderiv_eq]
                rw [hp1]
                exact pderiv4_comm_of_contDiffOn hOpen
                  (contDiffOn_pderiv4_of_isOpen hOpen hg₂.1 1) hw 1 d
              rcases hd with rfl | rfl
              · exact ((hg₂.2.1.pderiv_one hOpen).pderiv_one hOpen).congr_on hOpen hcomm
              · exact ((hg₂.2.2.pderiv_one hOpen).pderiv_one hOpen).congr_on hOpen hcomm
            have hm_eq : 1 + m'' + 1 = m'' + 1 + 1 := by omega
            exact hm_eq ▸ (h₁_flat1.mul_orders hOpen hg₂_dd)
  exact ⟨h₁.1.mul hf₂_sm,
    ((h₁.2.1.mul_smooth_right hOpen hf₂_sm).add hOpen
      (hsecond 0 (Or.inl rfl))).congr_on hOpen (hp 0),
    ((h₁.2.2.mul_smooth_right hOpen hf₂_sm).add hOpen
      (hsecond 3 (Or.inr rfl))).congr_on hOpen (hp 3)⟩

/-- For any smooth `helixShift4`-invariant function `f` on `V_box = affineGncBox4 r_aff0`,
vanishing of `pderiv4 3 (iterPderiv4 (List.replicate k 1) f)` at `{z ∈ V_box | z 1 = 0}` for all
`k ≤ m` implies `IsAxialFlatUpTo V m f` on any open subset `V ⊆ V_box`. -/
private lemma isAxialFlatUpTo_of_helix_and_pderiv4_three {r_aff0 Ω_rot : ℝ}
    {V : Set Vec4} (hOpen_V : IsOpen V) (hV_sub : V ⊆ affineGncBox4 r_aff0)
    {m : ℕ} {f : Vec4 → ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (affineGncBox4 r_aff0))
    (hhelix : ∀ s : ℝ, ∀ w ∈ affineGncBox4 r_aff0, f (w + helixShift4 Ω_rot s) = f w)
    (hp3_zero : ∀ k ≤ m, ∀ z ∈ V, z 1 = 0 →
      pderiv4 3 (iterPderiv4 (List.replicate k 1) f) z = 0) :
    IsAxialFlatUpTo V m f := by
  have hf_V : ContDiffOn ℝ (⊤ : ℕ∞) f V := hf.mono hV_sub
  have hp3_flat : IsHorFlatUpTo V m (pderiv4 3 f) := by
    refine isHorFlatUpTo_of_replicate hOpen_V (contDiffOn_pderiv4_of_isOpen hOpen_V hf_V 3) ?_
    intro k hk z hz hz1
    have hperm : (List.replicate k (1 : Fin 4) ++ [3]).Perm (3 :: List.replicate k 1) :=
      List.perm_append_singleton 3 (List.replicate k 1)
    have hrw : iterPderiv4 (List.replicate k 1) (pderiv4 3 f) z =
        iterPderiv4 (List.replicate k 1 ++ [3]) f z := by
      rw [iterPderiv4_append]; rfl
    rw [hrw, iterPderiv4_perm hOpen_V hf_V hperm hz]
    exact hp3_zero k hk z hz hz1
  have hp0_eq : EqOn (fun w => (-Ω_rot) * pderiv4 3 f w) (pderiv4 0 f) V := by
    intro w hw
    have h1 := pderiv4_zero_eq_neg_mul_pderiv4_three_of_helixShift4
      hf hhelix (hV_sub hw)
    linarith
  exact ⟨hf_V, (hp3_flat.const_mul hOpen_V (-Ω_rot)).congr_on hOpen_V hp0_eq, hp3_flat⟩

/-- Regular open neighborhood `V_reg ⊆ affineGncBox4 r_aff0` around `{z ∈ affineGncBox4 r_aff0 | z 1 = 0}`
on which the angular `2 × 2` block determinant `G_{22} G_{33} - G_{23}²` and Jacobian determinant
`det (jacobianMat4 Ξ_aff)` are nowhere zero. -/
def affineGncRegSet4 (G : Sym2Field4) (Ξ : Vec4 → Vec4) (r_aff0 : ℝ) : Set Vec4 :=
  {w ∈ affineGncBox4 r_aff0 |
    G w 2 2 * G w 3 3 - (G w 2 3) ^ 2 ≠ 0 ∧ (jacobianMat4 Ξ w).det ≠ 0}

/-- Exact closed-form inverse matrix, Christoffel identities, and pure-vacuum Ricci vanishing
`ricci4 G_aff w μ ν = 0` on `affineGncRegSet4 G_aff Ξ_aff r_aff0`. -/
private lemma affineGnc_reg_properties
    {g G_aff : Sym2Field4} {Ξ_aff : Vec4 → Vec4} {Ω : Set Vec4} {r_aff0 R_0_sq : ℝ}
    {P : ℝ → ℝ}
    (hVac : SatisfiesEinsteinVacuum4 g Ω)
    (hR0_pos : 0 < R_0_sq)
    (hP_pos : ∀ y ∈ Ioo (-1 : ℝ) 1, 0 < P y)
    (hΞ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Ξ_aff (affineGncBox4 r_aff0))
    (hΞ_maps : MapsTo Ξ_aff (affineGncBox4 r_aff0) Ω)
    (hG_def : G_aff = pullbackSym2_4 Ξ_aff g)
    (hG_sm : ∀ α β : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun w => G_aff w α β) (affineGncBox4 r_aff0))
    (hG_symm : ∀ w ∈ affineGncBox4 r_aff0, (G_aff w).IsSymm)
    (hG_gauge : ∀ w ∈ affineGncBox4 r_aff0,
      G_aff w 1 0 = 1 ∧ G_aff w 0 1 = 1 ∧ G_aff w 1 1 = 0 ∧
      G_aff w 1 2 = 0 ∧ G_aff w 2 1 = 0 ∧ G_aff w 1 3 = 0 ∧ G_aff w 3 1 = 0)
    (hG_hor : ∀ z ∈ affineGncBox4 r_aff0, z 1 = 0 →
      G_aff z 0 0 = 0 ∧
      pderiv4 1 (fun w => G_aff w 0 0) z = 0 ∧
      G_aff z 0 2 = 0 ∧ G_aff z 2 0 = 0 ∧
      G_aff z 0 3 = 0 ∧ G_aff z 3 0 = 0 ∧
      G_aff z 2 2 = R_0_sq / P (z 2) ∧
      G_aff z 2 3 = 0 ∧ G_aff z 3 2 = 0 ∧
      G_aff z 3 3 = R_0_sq * P (z 2) ∧
      (jacobianMat4 Ξ_aff z).det ≠ 0) :
    let V_reg := affineGncRegSet4 G_aff Ξ_aff r_aff0
    IsOpen V_reg ∧
    (∀ z ∈ affineGncBox4 r_aff0, z 1 = 0 → z ∈ V_reg) ∧
    (∀ w ∈ V_reg,
      (G_aff w)⁻¹ =
        boostedGncInvMat4 1 1 (G_aff w 0 0) (G_aff w 0 2) (G_aff w 0 3)
          (G_aff w 2 2) (G_aff w 2 3) (G_aff w 3 3)) ∧
    (∀ w ∈ V_reg, ∀ μ ν : Fin 4, ricci4 G_aff w μ ν = 0) ∧
    (∀ w ∈ V_reg, ∀ σ : Fin 4, christoffel4 G_aff w σ 1 1 = 0) ∧
    (∀ w ∈ V_reg, ∀ μ ν : Fin 4,
      christoffel4 G_aff w 0 μ ν = -(1 / 2 : ℝ) * pderiv4 1 (fun u => G_aff u μ ν) w) ∧
    (∀ w ∈ V_reg, ∀ ν : Fin 4,
      christoffel4 G_aff w 0 1 ν = 0 ∧ christoffel4 G_aff w 0 ν 1 = 0) ∧
    (∀ w ∈ V_reg, ∀ σ ν : Fin 4,
      christoffel4 G_aff w σ 1 ν =
        (1 / 2 : ℝ) * ∑ ρ : Fin 4, (G_aff w)⁻¹ σ ρ * pderiv4 1 (fun u => G_aff u ν ρ) w ∧
      christoffel4 G_aff w σ ν 1 =
        (1 / 2 : ℝ) * ∑ ρ : Fin 4, (G_aff w)⁻¹ σ ρ * pderiv4 1 (fun u => G_aff u ν ρ) w) := by
  intro V_reg
  let V_box := affineGncBox4 r_aff0
  have hOpen_box : IsOpen V_box := isOpen_affineGncBox4 r_aff0
  let Δ_fn : Vec4 → ℝ := fun w => G_aff w 2 2 * G_aff w 3 3 - (G_aff w 2 3) ^ 2
  have hΔ_cont : ContinuousOn Δ_fn V_box :=
    (((hG_sm 2 2).mul (hG_sm 3 3)).sub ((hG_sm 2 3).pow 2)).continuousOn
  have hJ_sm : ∀ μ α : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun w => jacobianMat4 Ξ_aff w μ α) V_box := by
    intro μ α
    have hμ : ContDiffOn ℝ (⊤ : ℕ∞) (fun w => Ξ_aff w μ) V_box :=
      (contDiffOn_const (c := EuclideanSpace.proj (𝕜 := ℝ) μ)).clm_apply hΞ_sm
    exact contDiffOn_pderiv4_of_isOpen hOpen_box hμ α
  have hJdet_cont : ContinuousOn (fun w => (jacobianMat4 Ξ_aff w).det) V_box := by
    have hdet_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun w => (jacobianMat4 Ξ_aff w).det) V_box := by
      have hfn : (fun w => (jacobianMat4 Ξ_aff w).det) = fun w =>
          ∑ σ : Equiv.Perm (Fin 4),
            (Equiv.Perm.sign σ : ℝ) *
              (jacobianMat4 Ξ_aff w (σ 0) 0 * jacobianMat4 Ξ_aff w (σ 1) 1 *
               jacobianMat4 Ξ_aff w (σ 2) 2 * jacobianMat4 Ξ_aff w (σ 3) 3) := by
        ext w; simp [Matrix.det_apply', Fin.prod_univ_four, mul_assoc]
      rw [hfn]
      exact ContDiffOn.sum fun σ _ =>
        contDiffOn_const.mul
          ((((hJ_sm (σ 0) 0).mul (hJ_sm (σ 1) 1)).mul (hJ_sm (σ 2) 2)).mul (hJ_sm (σ 3) 3))
    exact hdet_sm.continuousOn
  have hOpen_reg : IsOpen V_reg := by
    have hOpen1 : IsOpen {w ∈ V_box | Δ_fn w ≠ 0} :=
      hΔ_cont.isOpen_inter_preimage hOpen_box isOpen_compl_singleton
    have hJdet_cont1 : ContinuousOn (fun w => (jacobianMat4 Ξ_aff w).det)
        {w ∈ V_box | Δ_fn w ≠ 0} :=
      hJdet_cont.mono fun _ hw => hw.1
    have hOpen2 : IsOpen {w ∈ {w ∈ V_box | Δ_fn w ≠ 0} | (jacobianMat4 Ξ_aff w).det ≠ 0} :=
      hJdet_cont1.isOpen_inter_preimage hOpen1 isOpen_compl_singleton
    have hset : V_reg = {w ∈ {w ∈ V_box | Δ_fn w ≠ 0} | (jacobianMat4 Ξ_aff w).det ≠ 0} := by
      ext w; simp [V_reg, affineGncRegSet4, V_box, Δ_fn, and_assoc]
    rwa [hset]
  have hhor_mem : ∀ z ∈ V_box, z 1 = 0 → z ∈ V_reg := by
    intro z hz hz1
    have hh := hG_hor z hz hz1
    have hPy_ne : P (z 2) ≠ 0 := (hP_pos (z 2) hz.2).ne'
    have hΔ_z : G_aff z 2 2 * G_aff z 3 3 - (G_aff z 2 3) ^ 2 = R_0_sq ^ 2 := by
      rw [hh.2.2.2.2.2.2.1, hh.2.2.2.2.2.2.2.2.2.1, hh.2.2.2.2.2.2.2.1]
      field_simp [hPy_ne]; ring
    exact ⟨hz, by rw [hΔ_z]; exact pow_ne_zero 2 hR0_pos.ne', hh.2.2.2.2.2.2.2.2.2.2⟩
  have hinv_eq : ∀ w ∈ V_reg,
      (G_aff w)⁻¹ =
        boostedGncInvMat4 1 1 (G_aff w 0 0) (G_aff w 0 2) (G_aff w 0 3)
          (G_aff w 2 2) (G_aff w 2 3) (G_aff w 3 3) := by
    intro w hw
    have hsym : ∀ α β : Fin 4, G_aff w α β = G_aff w β α :=
      fun α β => by simpa [Matrix.transpose_apply] using congr_fun (congr_fun (hG_symm w hw.1) β) α
    have hg := hG_gauge w hw.1
    have hmat : G_aff w =
        boostedGncMat4 1 1 (G_aff w 0 0) (G_aff w 0 2) (G_aff w 0 3)
          (G_aff w 2 2) (G_aff w 2 3) (G_aff w 3 3) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [boostedGncMat4, hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1, hg.2.2.2.2.1,
          hg.2.2.2.2.2.1, hg.2.2.2.2.2.2, hsym 2 0, hsym 3 0, hsym 3 2]
    conv_lhs => rw [hmat]
    exact boostedGncMat4_inv_eq one_ne_zero hw.2.1
  have hric_zero : ∀ w ∈ V_reg, ∀ μ ν : Fin 4, ricci4 G_aff w μ ν = 0 := by
    intro w hw μ ν
    rw [hG_def, ricci4_pullbackSym2_4_eq hOpen_box hVac.isOpen_domain hΞ_sm hΞ_maps
          hVac.smooth (fun x hx => (hVac.lorentzian x hx).isSymm)
          (fun x hx => (hVac.lorentzian x hx).det_neg.ne) hw.1 hw.2.2 μ ν]
    refine Finset.sum_eq_zero fun ρ _ => Finset.sum_eq_zero fun τ _ => ?_
    rw [hVac.ricci_zero (Ξ_aff w) (hΞ_maps hw.1) ρ τ, mul_zero]
  have hp_g1 : ∀ w ∈ V_reg, ∀ α ρ : Fin 4,
      pderiv4 α (fun u => G_aff u 1 ρ) w = 0 ∧ pderiv4 α (fun u => G_aff u ρ 1) w = 0 := by
    intro w hw α ρ
    have hc1 : ∃ c : ℝ, ∀ u ∈ V_box, G_aff u 1 ρ = c := by
      fin_cases ρ
      · exact ⟨1, fun u hu => (hG_gauge u hu).1⟩
      · exact ⟨0, fun u hu => (hG_gauge u hu).2.2.1⟩
      · exact ⟨0, fun u hu => (hG_gauge u hu).2.2.2.1⟩
      · exact ⟨0, fun u hu => (hG_gauge u hu).2.2.2.2.2.1⟩
    have hc2 : ∃ c : ℝ, ∀ u ∈ V_box, G_aff u ρ 1 = c := by
      fin_cases ρ
      · exact ⟨1, fun u hu => (hG_gauge u hu).2.1⟩
      · exact ⟨0, fun u hu => (hG_gauge u hu).2.2.1⟩
      · exact ⟨0, fun u hu => (hG_gauge u hu).2.2.2.2.1⟩
      · exact ⟨0, fun u hu => (hG_gauge u hu).2.2.2.2.2.2⟩
    rcases hc1 with ⟨c₁, hc₁⟩
    rcases hc2 with ⟨c₂, hc₂⟩
    have hev₁ : (fun u => G_aff u 1 ρ) =ᶠ[𝓝 w] fun _ => c₁ := by
      filter_upwards [hOpen_box.mem_nhds hw.1] with u hu using hc₁ u hu
    have hev₂ : (fun u => G_aff u ρ 1) =ᶠ[𝓝 w] fun _ => c₂ := by
      filter_upwards [hOpen_box.mem_nhds hw.1] with u hu using hc₂ u hu
    constructor <;> unfold pderiv4
    · rw [hev₁.fderiv_eq]; simp
    · rw [hev₂.fderiv_eq]; simp
  have hΓ_11 : ∀ w ∈ V_reg, ∀ σ : Fin 4, christoffel4 G_aff w σ 1 1 = 0 := by
    intro w hw σ
    unfold christoffel4 Coordinate.christoffel
    simp only [(hp_g1 w hw _ _).1]
    simp
  have hΓ_0 : ∀ w ∈ V_reg, ∀ μ ν : Fin 4,
      christoffel4 G_aff w 0 μ ν = -(1 / 2 : ℝ) * pderiv4 1 (fun u => G_aff u μ ν) w := by
    intro w hw μ ν
    unfold christoffel4 Coordinate.christoffel
    rw [hinv_eq w hw]
    simp [Fin.sum_univ_four, boostedGncInvMat4, (hp_g1 w hw _ _).2]
  have hΓ_01 : ∀ w ∈ V_reg, ∀ ν : Fin 4,
      christoffel4 G_aff w 0 1 ν = 0 ∧ christoffel4 G_aff w 0 ν 1 = 0 := by
    intro w hw ν
    rw [hΓ_0 w hw 1 ν, hΓ_0 w hw ν 1, (hp_g1 w hw 1 ν).1, (hp_g1 w hw 1 ν).2]
    simp
  have hΓ_1ν : ∀ w ∈ V_reg, ∀ σ ν : Fin 4,
      christoffel4 G_aff w σ 1 ν =
        (1 / 2 : ℝ) * ∑ ρ : Fin 4, (G_aff w)⁻¹ σ ρ * pderiv4 1 (fun u => G_aff u ν ρ) w ∧
      christoffel4 G_aff w σ ν 1 =
        (1 / 2 : ℝ) * ∑ ρ : Fin 4, (G_aff w)⁻¹ σ ρ * pderiv4 1 (fun u => G_aff u ν ρ) w := by
    intro w hw σ ν
    constructor <;> unfold christoffel4 Coordinate.christoffel <;> congr 1 <;>
      refine Finset.sum_congr rfl fun ρ _ => ?_
    · rw [(hp_g1 w hw ν ρ).1, (hp_g1 w hw ρ ν).1]; ring
    · rw [(hp_g1 w hw ν ρ).1, (hp_g1 w hw ρ ν).2]; ring
  exact ⟨hOpen_reg, hhor_mem, hinv_eq, hric_zero, hΓ_11, hΓ_0, hΓ_01, hΓ_1ν⟩

/-- Upgrade `IsAxialFlatUpTo V m F` to `m + 1` for a smooth `helixShift4`-invariant function `F`
on `affineGncBox4 r_aff0` from the single new order `m + 1` of `pderiv4 3 F`. -/
private lemma upgrade_isAxialFlatUpTo_succ_of_helix {r_aff0 Ω_rot : ℝ}
    {V : Set Vec4} (hOpen_V : IsOpen V) (hV_sub : V ⊆ affineGncBox4 r_aff0)
    {m : ℕ} {F : Vec4 → ℝ}
    (hF_sm : ContDiffOn ℝ (⊤ : ℕ∞) F (affineGncBox4 r_aff0))
    (hhelix : ∀ s : ℝ, ∀ w ∈ affineGncBox4 r_aff0, F (w + helixShift4 Ω_rot s) = F w)
    (hF_m : IsAxialFlatUpTo V m F)
    (hnew : ∀ z ∈ V, z 1 = 0 →
      iterPderiv4 (List.replicate (m + 1) 1) (pderiv4 3 F) z = 0) :
    IsAxialFlatUpTo V (m + 1) F := by
  refine isAxialFlatUpTo_of_helix_and_pderiv4_three hOpen_V hV_sub hF_sm hhelix ?_
  intro k hk z hz hz1
  have hperm : (3 :: List.replicate k (1 : Fin 4)).Perm (List.replicate k 1 ++ [3]) :=
    (List.perm_append_singleton 3 (List.replicate k 1)).symm
  have hrw : pderiv4 3 (iterPderiv4 (List.replicate k 1) F) z =
      iterPderiv4 (List.replicate k 1) (pderiv4 3 F) z := by
    change iterPderiv4 (3 :: List.replicate k 1) F z = _
    rw [iterPderiv4_perm hOpen_V (hF_sm.mono hV_sub) hperm hz, iterPderiv4_append]
    rfl
  rw [hrw]
  rcases Nat.of_le_succ hk with hk_le | rfl
  · exact hF_m.2.2.2 (List.replicate k 1) (by simp [hk_le]) z hz hz1
  · exact hnew z hz hz1

/-- Upgrade `IsAxialFlatUpTo V (m' + 1) F` to `m' + 2` from `IsAxialFlatUpTo V m' (∂_1² F)`. -/
private lemma upgrade_of_pderiv1_sq_flat {r_aff0 Ω_rot : ℝ}
    {V : Set Vec4} (hOpen_V : IsOpen V) (hV_sub : V ⊆ affineGncBox4 r_aff0)
    {m' : ℕ} {F : Vec4 → ℝ}
    (hF_sm : ContDiffOn ℝ (⊤ : ℕ∞) F (affineGncBox4 r_aff0))
    (hhelix : ∀ s : ℝ, ∀ w ∈ affineGncBox4 r_aff0, F (w + helixShift4 Ω_rot s) = F w)
    (hF_m : IsAxialFlatUpTo V (m' + 1) F)
    (hp11 : IsAxialFlatUpTo V m' (pderiv4 1 (pderiv4 1 F))) :
    IsAxialFlatUpTo V (m' + 2) F := by
  refine upgrade_isAxialFlatUpTo_succ_of_helix hOpen_V hV_sub hF_sm hhelix hF_m ?_
  intro z hz hz1
  have hF_V : ContDiffOn ℝ (⊤ : ℕ∞) F V := hF_sm.mono hV_sub
  have hperm : (List.replicate (m' + 2) (1 : Fin 4) ++ [3]).Perm
      (List.replicate m' 1 ++ [3, 1, 1]) := by
    have h1 : List.replicate (m' + 2) (1 : Fin 4) ++ [3] =
        List.replicate m' 1 ++ [1, 1, 3] := by
      rw [show m' + 2 = m' + (1 + 1) by omega, List.replicate_add]
      simp [List.replicate]
    rw [h1]
    exact List.Perm.append_left _
      ((List.Perm.cons 1 (List.Perm.swap 3 1 [])).trans (List.Perm.swap 3 1 [1]))
  have hrw1 : iterPderiv4 (List.replicate (m' + 2) 1) (pderiv4 3 F) z =
      iterPderiv4 (List.replicate (m' + 2) 1 ++ [3]) F z := by
    rw [iterPderiv4_append]; rfl
  have hrw2 : iterPderiv4 (List.replicate m' 1) (pderiv4 3 (pderiv4 1 (pderiv4 1 F))) z =
      iterPderiv4 (List.replicate m' 1 ++ [3, 1, 1]) F z := by
    rw [iterPderiv4_append]; rfl
  rw [hrw1, iterPderiv4_perm hOpen_V hF_V hperm hz, ← hrw2]
  exact hp11.2.2.2 (List.replicate m' 1) (by simp) z hz hz1

/-- Upgrade `IsAxialFlatUpTo V m F` to `m + 1` for a smooth `helixShift4`- and `periodShift4`-
invariant function `F` on `affineGncBox4 r_aff0` from `IsAxialFlatUpTo V m (∂_0 ∂_1 F)`
(`Ω_rot ≠ 0`). -/
private lemma upgrade_of_pderiv0_pderiv1_flat_and_periodic {r_aff0 Ω_rot : ℝ}
    (hΩ_ne : Ω_rot ≠ 0)
    {V : Set Vec4} (hOpen_V : IsOpen V) (hV_sub : V ⊆ affineGncBox4 r_aff0)
    (hhor_V : ∀ z ∈ affineGncBox4 r_aff0, z 1 = 0 → z ∈ V)
    {m : ℕ} {F : Vec4 → ℝ}
    (hF_sm : ContDiffOn ℝ (⊤ : ℕ∞) F (affineGncBox4 r_aff0))
    (hhelix : ∀ s : ℝ, ∀ w ∈ affineGncBox4 r_aff0, F (w + helixShift4 Ω_rot s) = F w)
    (hper : ∀ w ∈ affineGncBox4 r_aff0, F (w + periodShift4) = F w)
    (hF_m : IsAxialFlatUpTo V m F)
    (hp01 : IsAxialFlatUpTo V m (pderiv4 0 (pderiv4 1 F))) :
    IsAxialFlatUpTo V (m + 1) F := by
  have hOpen_box : IsOpen (affineGncBox4 r_aff0) := isOpen_affineGncBox4 r_aff0
  have hhelix_mem : ∀ s : ℝ, ∀ w : Vec4,
      w + helixShift4 Ω_rot s ∈ affineGncBox4 r_aff0 ↔ w ∈ affineGncBox4 r_aff0 :=
    fun s w => by simp [affineGncBox4, helixShift4]
  have hper_mem : ∀ w : Vec4,
      w + periodShift4 ∈ affineGncBox4 r_aff0 ↔ w ∈ affineGncBox4 r_aff0 :=
    fun w => by simp [affineGncBox4, periodShift4]
  have hp1_sm : ContDiffOn ℝ (⊤ : ℕ∞) (pderiv4 1 F) (affineGncBox4 r_aff0) :=
    contDiffOn_pderiv4_of_isOpen hOpen_box hF_sm 1
  have hp1_helix : ∀ s : ℝ, ∀ w ∈ affineGncBox4 r_aff0,
      pderiv4 1 F (w + helixShift4 Ω_rot s) = pderiv4 1 F w :=
    fun s w hw => iterPderiv4_add_const_of_inv hOpen_box (hhelix_mem s) hF_sm (hhelix s) [1] w hw
  have hp31_eq : EqOn (fun w => (-Ω_rot)⁻¹ * pderiv4 0 (pderiv4 1 F) w)
      (pderiv4 3 (pderiv4 1 F)) V := by
    intro w hw
    have h1 := pderiv4_zero_eq_neg_mul_pderiv4_three_of_helixShift4 hp1_sm hp1_helix (hV_sub hw)
    have hne : -Ω_rot ≠ 0 := neg_ne_zero.mpr hΩ_ne
    field_simp [hne]; linarith
  have hp31_flat : IsAxialFlatUpTo V m (pderiv4 3 (pderiv4 1 F)) :=
    (hp01.const_mul hOpen_V (-Ω_rot)⁻¹).congr_on hOpen_V hp31_eq
  let K : Vec4 → ℝ := iterPderiv4 (List.replicate (m + 1) 1) F
  have hK_sm : ContDiffOn ℝ (⊤ : ℕ∞) K (affineGncBox4 r_aff0) :=
    contDiffOn_iterPderiv4 hOpen_box hF_sm _
  have hK_per : ∀ w ∈ affineGncBox4 r_aff0, K (w + periodShift4) = K w :=
    fun w hw => iterPderiv4_add_const_of_inv hOpen_box hper_mem hF_sm hper
      (List.replicate (m + 1) 1) w hw
  have hp33K_zero : ∀ w ∈ affineGncBox4 r_aff0, w 1 = 0 →
      pderiv4 3 (pderiv4 3 K) w = 0 := by
    intro w hw hw1
    have hw_V : w ∈ V := hhor_V w hw hw1
    have hzero := hp31_flat.2.2.2 (List.replicate m 1) (by simp) w hw_V hw1
    have hperm : (3 :: 3 :: List.replicate (m + 1) (1 : Fin 4)).Perm
        (List.replicate m 1 ++ [3, 3, 1]) := by
      have h1 : (3 :: 3 :: List.replicate (m + 1) (1 : Fin 4)).Perm
          ((List.replicate m 1 ++ [1]) ++ [3, 3]) := by
        have hrep : List.replicate (m + 1) (1 : Fin 4) = List.replicate m 1 ++ [1] := by
          rw [List.replicate_succ']
        rw [hrep]
        have hp_a := List.perm_append_singleton (3 : Fin 4)
          (3 :: (List.replicate m (1 : Fin 4) ++ [1]))
        have hp_b := List.perm_append_singleton (3 : Fin 4)
          (List.replicate m (1 : Fin 4) ++ [1])
        exact hp_a.symm.trans ((hp_b.symm.append_right [3]).trans (by simp [List.append_assoc]))
      refine h1.trans ?_
      rw [List.append_assoc]
      exact List.Perm.append_left _
        ((List.Perm.swap 3 1 [3]).trans (List.Perm.cons 3 (List.Perm.swap 3 1 [])))
    have hrw1 : pderiv4 3 (pderiv4 3 K) w =
        iterPderiv4 (3 :: 3 :: List.replicate (m + 1) 1) F w := rfl
    have hrw2 : iterPderiv4 (List.replicate m 1) (pderiv4 3 (pderiv4 3 (pderiv4 1 F))) w =
        iterPderiv4 (List.replicate m 1 ++ [3, 3, 1]) F w := by
      rw [iterPderiv4_append]; rfl
    rw [hrw1, iterPderiv4_perm hOpen_box hF_sm hperm hw, ← hrw2]
    exact hzero
  refine upgrade_isAxialFlatUpTo_succ_of_helix hOpen_V hV_sub hF_sm hhelix hF_m ?_
  intro z hz hz1
  have hz_box : z ∈ affineGncBox4 r_aff0 := hV_sub hz
  let γ : ℝ → Vec4 := fun φ =>
    (WithLp.equiv 2 (Fin 4 → ℝ)).symm ![z 0, 0, z 2, φ]
  have hγ_box : ∀ φ : ℝ, γ φ ∈ affineGncBox4 r_aff0 := fun φ => by
    refine ⟨?_, hz_box.2⟩
    have h0_r : (0 : ℝ) ∈ Ioo (-r_aff0) r_aff0 := by rw [← hz1]; exact hz_box.1
    exact h0_r
  have hγ_1 : ∀ φ : ℝ, (γ φ) 1 = 0 := fun _ => rfl
  have hγ_d : ∀ φ : ℝ, HasDerivAt γ (basisVec4 3) φ := by
    intro φ
    apply hasDerivAt_vec4_of_coords
    intro μ; fin_cases μ
    · exact hasDerivAt_const φ (z 0)
    · exact hasDerivAt_const φ 0
    · exact hasDerivAt_const φ (z 2)
    · exact hasDerivAt_id φ
  have hderiv_along3 : ∀ {H_fn : Vec4 → ℝ},
      ContDiffOn ℝ (⊤ : ℕ∞) H_fn (affineGncBox4 r_aff0) →
      ∀ φ : ℝ, HasDerivAt (fun θ => H_fn (γ θ)) (pderiv4 3 H_fn (γ φ)) φ := by
    intro H_fn hH φ
    have hH_d : DifferentiableAt ℝ H_fn (γ φ) :=
      (hH.contDiffAt (hOpen_box.mem_nhds (hγ_box φ))).differentiableAt (by simp)
    have hc := hasDerivAt_comp_vec4_scalar (g := H_fn) (γ := γ) hH_d (hγ_d φ)
    convert hc using 1
    simp only [Fin.sum_univ_four, basisVec4, EuclideanSpace.single]
    change pderiv4 3 H_fn (γ φ) =
      (if (0 : Fin 4) = 3 then (1 : ℝ) else 0) * pderiv4 0 H_fn (γ φ) +
      (if (1 : Fin 4) = 3 then (1 : ℝ) else 0) * pderiv4 1 H_fn (γ φ) +
      (if (2 : Fin 4) = 3 then (1 : ℝ) else 0) * pderiv4 2 H_fn (γ φ) +
      (if (3 : Fin 4) = 3 then (1 : ℝ) else 0) * pderiv4 3 H_fn (γ φ)
    norm_num
  have hK_per_γ : K (γ (2 * Real.pi)) = K (γ 0) := by
    have hsh : γ 0 + periodShift4 = γ (2 * Real.pi) := by
      ext i; fin_cases i <;> simp [γ, periodShift4]
    rw [← hsh]
    exact hK_per (γ 0) (hγ_box 0)
  have hp3K_sm : ContDiffOn ℝ (⊤ : ℕ∞) (pderiv4 3 K) (affineGncBox4 r_aff0) :=
    contDiffOn_pderiv4_of_isOpen hOpen_box hK_sm 3
  have hψ_d0 : ∀ φ : ℝ, HasDerivAt (fun θ => pderiv4 3 K (γ θ)) 0 φ := by
    intro φ
    have hd := hderiv_along3 hp3K_sm φ
    rwa [hp33K_zero (γ φ) (hγ_box φ) (hγ_1 φ)] at hd
  have hψ_all := periodic_deriv_zero_of_const_deriv hK_per_γ (hderiv_along3 hK_sm) hψ_d0
  have hγ_z3 : γ (z 3) = z := by
    ext i; fin_cases i <;> simp [γ, hz1]
  have hp3K_z : pderiv4 3 K z = 0 := by
    have h1 := hψ_all (z 3)
    rwa [hγ_z3] at h1
  have hperm_end : (List.replicate (m + 1) (1 : Fin 4) ++ [3]).Perm
      (3 :: List.replicate (m + 1) 1) :=
    List.perm_append_singleton 3 (List.replicate (m + 1) 1)
  have hrw_end : iterPderiv4 (List.replicate (m + 1) 1) (pderiv4 3 F) z =
      iterPderiv4 (List.replicate (m + 1) 1 ++ [3]) F z := by
    rw [iterPderiv4_append]; rfl
  rw [hrw_end, iterPderiv4_perm hOpen_V (hF_sm.mono hV_sub) hperm_end hz]
  exact hp3K_z

/-- Horizon values and `IsAxialFlatUpTo` properties of `(G_aff w)⁻¹` and `christoffel4 G_aff` on
`V_reg = affineGncRegSet4 G_aff Ξ_aff r_aff0`. -/
private lemma affineGnc_inv_and_christoffel_horizon
    {G_aff : Sym2Field4} {Ξ_aff : Vec4 → Vec4} {r_aff0 R_0_sq : ℝ} {P : ℝ → ℝ}
    (hOpen_reg : IsOpen (affineGncRegSet4 G_aff Ξ_aff r_aff0))
    (hinv_eq : ∀ w ∈ affineGncRegSet4 G_aff Ξ_aff r_aff0,
      (G_aff w)⁻¹ =
        boostedGncInvMat4 1 1 (G_aff w 0 0) (G_aff w 0 2) (G_aff w 0 3)
          (G_aff w 2 2) (G_aff w 2 3) (G_aff w 3 3))
    (hΓ_0 : ∀ w ∈ affineGncRegSet4 G_aff Ξ_aff r_aff0, ∀ μ ν : Fin 4,
      christoffel4 G_aff w 0 μ ν = -(1 / 2 : ℝ) * pderiv4 1 (fun u => G_aff u μ ν) w)
    (hΓ_1ν : ∀ w ∈ affineGncRegSet4 G_aff Ξ_aff r_aff0, ∀ σ ν : Fin 4,
      christoffel4 G_aff w σ 1 ν =
        (1 / 2 : ℝ) * ∑ ρ : Fin 4, (G_aff w)⁻¹ σ ρ * pderiv4 1 (fun u => G_aff u ν ρ) w ∧
      christoffel4 G_aff w σ ν 1 =
        (1 / 2 : ℝ) * ∑ ρ : Fin 4, (G_aff w)⁻¹ σ ρ * pderiv4 1 (fun u => G_aff u ν ρ) w)
    (hG_sm : ∀ α β : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun w => G_aff w α β) (affineGncBox4 r_aff0))
    (hG_gauge : ∀ w ∈ affineGncBox4 r_aff0,
      G_aff w 1 0 = 1 ∧ G_aff w 0 1 = 1 ∧ G_aff w 1 1 = 0 ∧
      G_aff w 1 2 = 0 ∧ G_aff w 2 1 = 0 ∧ G_aff w 1 3 = 0 ∧ G_aff w 3 1 = 0)
    (hG_hor : ∀ z ∈ affineGncBox4 r_aff0, z 1 = 0 →
      G_aff z 0 0 = 0 ∧
      pderiv4 1 (fun w => G_aff w 0 0) z = 0 ∧
      G_aff z 0 2 = 0 ∧ G_aff z 2 0 = 0 ∧
      G_aff z 0 3 = 0 ∧ G_aff z 3 0 = 0 ∧
      G_aff z 2 2 = R_0_sq / P (z 2) ∧
      G_aff z 2 3 = 0 ∧ G_aff z 3 2 = 0 ∧
      G_aff z 3 3 = R_0_sq * P (z 2) ∧
      (jacobianMat4 Ξ_aff z).det ≠ 0) :
    let V_reg := affineGncRegSet4 G_aff Ξ_aff r_aff0
    (∀ z ∈ V_reg, z 1 = 0 →
      (G_aff z)⁻¹ 1 1 = 0 ∧
      pderiv4 1 (fun w => (G_aff w)⁻¹ 1 1) z = 0 ∧
      (G_aff z)⁻¹ 1 2 = 0 ∧ (G_aff z)⁻¹ 2 1 = 0 ∧
      (G_aff z)⁻¹ 1 3 = 0 ∧ (G_aff z)⁻¹ 3 1 = 0 ∧
      (∀ σ : Fin 4, christoffel4 G_aff z σ σ 0 = 0 ∧ christoffel4 G_aff z σ 0 σ = 0) ∧
      (∀ A C : Fin 4, (A = 2 ∨ A = 3) → (C = 2 ∨ C = 3) →
        christoffel4 G_aff z C 0 A = 0 ∧ christoffel4 G_aff z C A 0 = 0 ∧
        christoffel4 G_aff z 1 C A = 0)) ∧
    (∀ m : ℕ,
      (∀ α β : Fin 4, IsAxialFlatUpTo V_reg m (fun w => G_aff w α β)) →
      ∀ σ ρ : Fin 4, IsAxialFlatUpTo V_reg m (fun w => (G_aff w)⁻¹ σ ρ)) := by
  intro V_reg
  have hV_sub : V_reg ⊆ affineGncBox4 r_aff0 := fun _ hw => hw.1
  have hOpen_box : IsOpen (affineGncBox4 r_aff0) := isOpen_affineGncBox4 r_aff0
  let Δ_fn : Vec4 → ℝ := fun w => G_aff w 2 2 * G_aff w 3 3 - (G_aff w 2 3) ^ 2
  have hΔ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Δ_fn V_reg :=
    (((hG_sm 2 2).mono hV_sub).mul ((hG_sm 3 3).mono hV_sub)).sub
      (((hG_sm 2 3).mono hV_sub).mul ((hG_sm 2 3).mono hV_sub)) |>.congr fun w _ => by
        dsimp [Δ_fn]; ring
  have hΔ_ne : ∀ w ∈ V_reg, Δ_fn w ≠ 0 := fun _ hw => hw.2.1
  refine ⟨?_, ?_⟩
  · intro z hz hz1
    have hh := hG_hor z hz.1 hz1
    have hinv_z := hinv_eq z hz
    have hg11_z : (G_aff z)⁻¹ 1 1 = 0 := by
      rw [hinv_z]
      simp [boostedGncInvMat4, hh.1, hh.2.2.1, hh.2.2.2.2.1]
    have hg12_z : (G_aff z)⁻¹ 1 2 = 0 := by
      rw [hinv_z]; simp [boostedGncInvMat4, hh.2.2.1, hh.2.2.2.2.1]
    have hg21_z : (G_aff z)⁻¹ 2 1 = 0 := by
      rw [hinv_z]; simp [boostedGncInvMat4, hh.2.2.1, hh.2.2.2.2.1]
    have hg13_z : (G_aff z)⁻¹ 1 3 = 0 := by
      rw [hinv_z]; simp [boostedGncInvMat4, hh.2.2.1, hh.2.2.2.2.1]
    have hg31_z : (G_aff z)⁻¹ 3 1 = 0 := by
      rw [hinv_z]; simp [boostedGncInvMat4, hh.2.2.1, hh.2.2.2.2.1]
    have hp1_g11_z : pderiv4 1 (fun w => (G_aff w)⁻¹ 1 1) z = 0 := by
      let num11 : Vec4 → ℝ := fun w =>
        G_aff w 3 3 * (G_aff w 0 2 * G_aff w 0 2) -
        2 * G_aff w 2 3 * (G_aff w 0 2 * G_aff w 0 3) +
        G_aff w 2 2 * (G_aff w 0 3 * G_aff w 0 3)
      have hev11 : (fun w => (G_aff w)⁻¹ 1 1) =ᶠ[𝓝 z]
          fun w => num11 w * (Δ_fn w)⁻¹ - G_aff w 0 0 := by
        filter_upwards [hOpen_reg.mem_nhds hz] with w hw
        rw [hinv_eq w hw]
        simp only [boostedGncInvMat4, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, div_eq_mul_inv]
        dsimp only [num11, Δ_fn]
        ring
      have hd_g : ∀ α β : Fin 4, DifferentiableAt ℝ (fun w => G_aff w α β) z :=
        fun α β => (((hG_sm α β).mono hV_sub).contDiffAt
          (hOpen_reg.mem_nhds hz)).differentiableAt (by simp)
      have hd_sq02 : pderiv4 1 (fun w => G_aff w 0 2 * G_aff w 0 2) z = 0 := by
        rw [pderiv4_mul (hd_g 0 2) (hd_g 0 2) 1, hh.2.2.1]; ring
      have hd_0203 : pderiv4 1 (fun w => G_aff w 0 2 * G_aff w 0 3) z = 0 := by
        rw [pderiv4_mul (hd_g 0 2) (hd_g 0 3) 1, hh.2.2.1, hh.2.2.2.2.1]; ring
      have hd_sq03 : pderiv4 1 (fun w => G_aff w 0 3 * G_aff w 0 3) z = 0 := by
        rw [pderiv4_mul (hd_g 0 3) (hd_g 0 3) 1, hh.2.2.2.2.1]; ring
      have hnum_z : num11 z = 0 := by
        dsimp only [num11]; rw [hh.2.2.1, hh.2.2.2.2.1]; ring
      have hnum_sm : ContDiffOn ℝ (⊤ : ℕ∞) num11 V_reg := by
        dsimp only [num11]
        exact ((((hG_sm 3 3).mono hV_sub).mul
            (((hG_sm 0 2).mono hV_sub).mul ((hG_sm 0 2).mono hV_sub))).sub
          ((contDiffOn_const.mul ((hG_sm 2 3).mono hV_sub)).mul
            (((hG_sm 0 2).mono hV_sub).mul ((hG_sm 0 3).mono hV_sub)))).add
          (((hG_sm 2 2).mono hV_sub).mul
            (((hG_sm 0 3).mono hV_sub).mul ((hG_sm 0 3).mono hV_sub)))
      have hd_num : DifferentiableAt ℝ num11 z :=
        (hnum_sm.contDiffAt (hOpen_reg.mem_nhds hz)).differentiableAt (by simp)
      have hp1_num : pderiv4 1 num11 z = 0 := by
        let fa : Vec4 → ℝ := fun w => G_aff w 3 3 * (G_aff w 0 2 * G_aff w 0 2)
        let fb : Vec4 → ℝ := fun w => (2 * G_aff w 2 3) * (G_aff w 0 2 * G_aff w 0 3)
        let fc : Vec4 → ℝ := fun w => G_aff w 2 2 * (G_aff w 0 3 * G_aff w 0 3)
        have hd_a : DifferentiableAt ℝ fa z := (hd_g 3 3).fun_mul ((hd_g 0 2).fun_mul (hd_g 0 2))
        have hd_b : DifferentiableAt ℝ fb z :=
          ((differentiableAt_const (2 : ℝ)).fun_mul (hd_g 2 3)).fun_mul
            ((hd_g 0 2).fun_mul (hd_g 0 3))
        have hd_c : DifferentiableAt ℝ fc z := (hd_g 2 2).fun_mul ((hd_g 0 3).fun_mul (hd_g 0 3))
        have hfn : num11 = (fa - fb) + fc := rfl
        have hfd : fderiv ℝ num11 z = (fderiv ℝ fa z - fderiv ℝ fb z) + fderiv ℝ fc z := by
          rw [hfn, fderiv_add (hd_a.sub hd_b) hd_c, fderiv_sub hd_a hd_b]
        change fderiv ℝ num11 z (basisVec4 1) = 0
        rw [hfd]
        change (pderiv4 1 fa z - pderiv4 1 fb z) + pderiv4 1 fc z = 0
        dsimp only [fa, fb, fc]
        rw [pderiv4_mul (hd_g 3 3) ((hd_g 0 2).fun_mul (hd_g 0 2)) 1,
            pderiv4_mul ((differentiableAt_const (2 : ℝ)).fun_mul (hd_g 2 3))
              ((hd_g 0 2).fun_mul (hd_g 0 3)) 1,
            pderiv4_mul (hd_g 2 2) ((hd_g 0 3).fun_mul (hd_g 0 3)) 1,
            hd_sq02, hd_0203, hd_sq03, hh.2.2.1, hh.2.2.2.2.1]
        ring
      have hd_Δinv : DifferentiableAt ℝ (fun w => (Δ_fn w)⁻¹) z :=
        ((hΔ_sm.inv hΔ_ne).contDiffAt (hOpen_reg.mem_nhds hz)).differentiableAt (by simp)
      have hp1_rhs : pderiv4 1 (fun w => num11 w * (Δ_fn w)⁻¹ - G_aff w 0 0) z = 0 := by
        let fp : Vec4 → ℝ := fun w => num11 w * (Δ_fn w)⁻¹
        let fg00 : Vec4 → ℝ := fun w => G_aff w 0 0
        have hd_prod : DifferentiableAt ℝ fp z := hd_num.fun_mul hd_Δinv
        have hfd : fderiv ℝ (fp - fg00) z = fderiv ℝ fp z - fderiv ℝ fg00 z :=
          fderiv_sub hd_prod (hd_g 0 0)
        change fderiv ℝ (fp - fg00) z (basisVec4 1) = 0
        rw [hfd]
        change pderiv4 1 fp z - pderiv4 1 fg00 z = 0
        dsimp only [fp, fg00]
        rw [pderiv4_mul hd_num hd_Δinv 1, hp1_num, hnum_z, hh.2.1]
        ring
      have hp_eq : pderiv4 1 (fun w => (G_aff w)⁻¹ 1 1) z =
          pderiv4 1 (fun w => num11 w * (Δ_fn w)⁻¹ - G_aff w 0 0) z := by
        change fderiv ℝ (fun w => (G_aff w)⁻¹ 1 1) z (basisVec4 1) =
          fderiv ℝ (fun w => num11 w * (Δ_fn w)⁻¹ - G_aff w 0 0) z (basisVec4 1)
        rw [hev11.fderiv_eq]
      rw [hp_eq, hp1_rhs]
    -- Tangential partial derivatives of G_aff at z 1 = 0
    have hp_tang_zero : ∀ (D α β : Fin 4), D ≠ 1 →
        (α = 0 ∨ β = 0 ∨ (α = 2 ∧ β = 3) ∨ (α = 3 ∧ β = 2) ∨ D = 0 ∨ D = 3) →
        pderiv4 D (fun w => G_aff w α β) z = 0 := by
      intro D α β hD hcase
      have hp_D_ne12 : ∀ (D' : Fin 4), D' ≠ 1 → D' ≠ 2 →
          pderiv4 D' (fun w => G_aff w α β) z = 0 := by
        intro D' hD'1 hD'2
        have hh0 : (0 : ℝ) ∈ Ioo (-r_aff0) r_aff0 := by rw [← hz1]; exact hz.1.1
        let e2 : Vec4 → Vec4 := fun w => (w 2) • basisVec4 2
        have he2_sm : ContDiff ℝ (⊤ : ℕ∞) e2 :=
          ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff).smul contDiff_const
        have he2_1 : ∀ w : Vec4, (e2 w) 1 = 0 := fun w => by
          simp [e2, basisVec4, EuclideanSpace.single]
        have he2_2 : ∀ w : Vec4, (e2 w) 2 = w 2 := fun w => by
          simp [e2, basisVec4, EuclideanSpace.single]
        let g_y : Vec4 → ℝ := fun w => G_aff (e2 w) α β
        have hg_y_sm : ContDiffOn ℝ (⊤ : ℕ∞) g_y (affineGncBox4 r_aff0) :=
          (hG_sm α β).comp he2_sm.contDiffOn fun w hw =>
            ⟨by simpa [he2_1 w] using hh0, by simpa [he2_2 w] using hw.2⟩
        have hp_const : pderiv4 D' (fun w => G_aff w α β - g_y w) z = 0 := by
          refine pderiv4_tangential_zero_of_hor_zero hOpen_box ((hG_sm α β).sub hg_y_sm) ?_
            hD'1 hz.1 hz1
          intro w hw hw1
          have hh_w := hG_hor w hw hw1
          have hw0_mem : e2 w ∈ affineGncBox4 r_aff0 :=
            ⟨by simpa [he2_1 w] using hh0, by simpa [he2_2 w] using hw.2⟩
          have hh_w0 := hG_hor (e2 w) hw0_mem (he2_1 w)
          have hgg_w := hG_gauge w hw
          have hgg_w0 := hG_gauge (e2 w) hw0_mem
          change G_aff w α β - G_aff (e2 w) α β = 0
          have hα_cases : α = 0 ∨ α = 1 ∨ α = 2 ∨ α = 3 := by fin_cases α <;> simp
          have hβ_cases : β = 0 ∨ β = 1 ∨ β = 2 ∨ β = 3 := by fin_cases β <;> simp
          rcases hα_cases with rfl | rfl | rfl | rfl <;>
            rcases hβ_cases with rfl | rfl | rfl | rfl
          · rw [hh_w.1, hh_w0.1]; ring
          · rw [hgg_w.2.1, hgg_w0.2.1]; ring
          · rw [hh_w.2.2.1, hh_w0.2.2.1]; ring
          · rw [hh_w.2.2.2.2.1, hh_w0.2.2.2.2.1]; ring
          · rw [hgg_w.1, hgg_w0.1]; ring
          · rw [hgg_w.2.2.1, hgg_w0.2.2.1]; ring
          · rw [hgg_w.2.2.2.1, hgg_w0.2.2.2.1]; ring
          · rw [hgg_w.2.2.2.2.2.1, hgg_w0.2.2.2.2.2.1]; ring
          · rw [hh_w.2.2.2.1, hh_w0.2.2.2.1]; ring
          · rw [hgg_w.2.2.2.2.1, hgg_w0.2.2.2.2.1]; ring
          · rw [hh_w.2.2.2.2.2.2.1, hh_w0.2.2.2.2.2.2.1, he2_2 w]; ring
          · rw [hh_w.2.2.2.2.2.2.2.1, hh_w0.2.2.2.2.2.2.2.1]; ring
          · rw [hh_w.2.2.2.2.2.1, hh_w0.2.2.2.2.2.1]; ring
          · rw [hgg_w.2.2.2.2.2.2, hgg_w0.2.2.2.2.2.2]; ring
          · rw [hh_w.2.2.2.2.2.2.2.2.1, hh_w0.2.2.2.2.2.2.2.2.1]; ring
          · rw [hh_w.2.2.2.2.2.2.2.2.2.1, hh_w0.2.2.2.2.2.2.2.2.2.1, he2_2 w]; ring
        have hp_gy : pderiv4 D' g_y z = 0 := by
          let γD : ℝ → Vec4 := fun t => z + (t - z D') • basisVec4 D'
          have hγD_d : HasDerivAt γD (basisVec4 D') (z D') := by
            have h1 : HasDerivAt (fun t : ℝ => t - z D') 1 (z D') := by
              simpa using (hasDerivAt_id (z D')).sub_const (z D')
            have h2 := h1.smul_const (basisVec4 D')
            rw [one_smul] at h2
            simpa [γD] using h2.const_add z
          have hd_gy : DifferentiableAt ℝ g_y z :=
            (hg_y_sm.contDiffAt (hOpen_box.mem_nhds hz.1)).differentiableAt (by simp)
          have hγ_at : γD (z D') = z := by simp [γD]
          have hd_gy' : DifferentiableAt ℝ g_y (γD (z D')) := by rwa [hγ_at]
          have hc1 : HasDerivAt (g_y ∘ γD) (pderiv4 D' g_y z) (z D') := by
            have h1 := hd_gy'.hasFDerivAt.comp_hasDerivAt (z D') hγD_d
            rwa [hγ_at] at h1
          have hconst : (g_y ∘ γD) = fun _ : ℝ => g_y z := by
            ext t
            change G_aff (e2 (z + (t - z D') • basisVec4 D')) α β = G_aff (e2 z) α β
            have h2_eq : e2 (z + (t - z D') • basisVec4 D') = e2 z := by
              have hcoord : (z + (t - z D') • basisVec4 D') 2 = z 2 := by
                simp [basisVec4, EuclideanSpace.single, hD'2.symm]
              simp only [e2, hcoord]
            rw [h2_eq]
          exact hc1.unique (by rw [hconst]; exact hasDerivAt_const (z D') (g_y z))
        let fg : Vec4 → ℝ := fun w => G_aff w α β
        have hd1 : DifferentiableAt ℝ fg z :=
          ((hG_sm α β).contDiffAt (hOpen_box.mem_nhds hz.1)).differentiableAt (by simp)
        have hd2 : DifferentiableAt ℝ g_y z :=
          (hg_y_sm.contDiffAt (hOpen_box.mem_nhds hz.1)).differentiableAt (by simp)
        have hsub_d : pderiv4 D' (fun w => G_aff w α β - g_y w) z =
            pderiv4 D' (fun w => G_aff w α β) z - pderiv4 D' g_y z := by
          change fderiv ℝ (fg - g_y) z (basisVec4 D') = _
          rw [fderiv_sub hd1 hd2]; rfl
        linarith [hp_const, hp_gy, hsub_d]
      rcases hcase with rfl | rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | rfl | rfl
      · have hβ : β = 0 ∨ β = 1 ∨ β = 2 ∨ β = 3 := by fin_cases β <;> simp
        rcases hβ with rfl | rfl | rfl | rfl
        · exact pderiv4_tangential_zero_of_hor_zero hOpen_box (hG_sm 0 0)
            (fun w hw hw1 => (hG_hor w hw hw1).1) hD hz.1 hz1
        · have hev : (fun w => G_aff w 0 1) =ᶠ[𝓝 z] fun _ => (1 : ℝ) := by
            filter_upwards [hOpen_box.mem_nhds hz.1] with w hw using (hG_gauge w hw).2.1
          change (fderiv ℝ (fun w => G_aff w 0 1) z) (basisVec4 D) = 0
          rw [hev.fderiv_eq]; simp
        · exact pderiv4_tangential_zero_of_hor_zero hOpen_box (hG_sm 0 2)
            (fun w hw hw1 => (hG_hor w hw hw1).2.2.1) hD hz.1 hz1
        · exact pderiv4_tangential_zero_of_hor_zero hOpen_box (hG_sm 0 3)
            (fun w hw hw1 => (hG_hor w hw hw1).2.2.2.2.1) hD hz.1 hz1
      · have hα : α = 0 ∨ α = 1 ∨ α = 2 ∨ α = 3 := by fin_cases α <;> simp
        rcases hα with rfl | rfl | rfl | rfl
        · exact pderiv4_tangential_zero_of_hor_zero hOpen_box (hG_sm 0 0)
            (fun w hw hw1 => (hG_hor w hw hw1).1) hD hz.1 hz1
        · have hev : (fun w => G_aff w 1 0) =ᶠ[𝓝 z] fun _ => (1 : ℝ) := by
            filter_upwards [hOpen_box.mem_nhds hz.1] with w hw using (hG_gauge w hw).1
          change (fderiv ℝ (fun w => G_aff w 1 0) z) (basisVec4 D) = 0
          rw [hev.fderiv_eq]; simp
        · exact pderiv4_tangential_zero_of_hor_zero hOpen_box (hG_sm 2 0)
            (fun w hw hw1 => (hG_hor w hw hw1).2.2.2.1) hD hz.1 hz1
        · exact pderiv4_tangential_zero_of_hor_zero hOpen_box (hG_sm 3 0)
            (fun w hw hw1 => (hG_hor w hw hw1).2.2.2.2.2.1) hD hz.1 hz1
      · exact pderiv4_tangential_zero_of_hor_zero hOpen_box (hG_sm 2 3)
          (fun w hw hw1 => (hG_hor w hw hw1).2.2.2.2.2.2.2.1) hD hz.1 hz1
      · exact pderiv4_tangential_zero_of_hor_zero hOpen_box (hG_sm 3 2)
          (fun w hw hw1 => (hG_hor w hw hw1).2.2.2.2.2.2.2.2.1) hD hz.1 hz1
      · exact hp_D_ne12 0 (by decide) (by decide)
      · exact hp_D_ne12 3 (by decide) (by decide)
    have hp1_g1_z : ∀ ρ : Fin 4,
        pderiv4 1 (fun u => G_aff u 1 ρ) z = 0 ∧ pderiv4 1 (fun u => G_aff u ρ 1) z = 0 := by
      intro ρ
      have hc1 : ∃ c : ℝ, ∀ u ∈ affineGncBox4 r_aff0, G_aff u 1 ρ = c := by
        fin_cases ρ
        · exact ⟨1, fun u hu => (hG_gauge u hu).1⟩
        · exact ⟨0, fun u hu => (hG_gauge u hu).2.2.1⟩
        · exact ⟨0, fun u hu => (hG_gauge u hu).2.2.2.1⟩
        · exact ⟨0, fun u hu => (hG_gauge u hu).2.2.2.2.2.1⟩
      have hc2 : ∃ c : ℝ, ∀ u ∈ affineGncBox4 r_aff0, G_aff u ρ 1 = c := by
        fin_cases ρ
        · exact ⟨1, fun u hu => (hG_gauge u hu).2.1⟩
        · exact ⟨0, fun u hu => (hG_gauge u hu).2.2.1⟩
        · exact ⟨0, fun u hu => (hG_gauge u hu).2.2.2.2.1⟩
        · exact ⟨0, fun u hu => (hG_gauge u hu).2.2.2.2.2.2⟩
      rcases hc1 with ⟨c₁, hc₁⟩; rcases hc2 with ⟨c₂, hc₂⟩
      have hev₁ : (fun u => G_aff u 1 ρ) =ᶠ[𝓝 z] fun _ => c₁ := by
        filter_upwards [hOpen_box.mem_nhds hz.1] with u hu using hc₁ u hu
      have hev₂ : (fun u => G_aff u ρ 1) =ᶠ[𝓝 z] fun _ => c₂ := by
        filter_upwards [hOpen_box.mem_nhds hz.1] with u hu using hc₂ u hu
      constructor <;> unfold pderiv4
      · rw [hev₁.fderiv_eq]; simp
      · rw [hev₂.fderiv_eq]; simp
    have hΓ_C0A : ∀ A C : Fin 4, (A = 2 ∨ A = 3) → (C = 2 ∨ C = 3) →
        christoffel4 G_aff z C 0 A = 0 ∧ christoffel4 G_aff z C A 0 = 0 ∧
        christoffel4 G_aff z 1 C A = 0 := by
      intro A C hA hC
      have hgC0 : (G_aff z)⁻¹ C 0 = 0 := by
        rw [hinv_z]; rcases hC with rfl | rfl <;> simp [boostedGncInvMat4]
      have hgC1 : (G_aff z)⁻¹ C 1 = 0 := by
        rcases hC with rfl | rfl
        · exact hg21_z
        · exact hg31_z
      have hA_ne1 : A ≠ 1 := by rcases hA with rfl | rfl <;> decide
      have hC_ne1 : C ≠ 1 := by rcases hC with rfl | rfl <;> decide
      refine ⟨?_, ?_, ?_⟩
      · unfold christoffel4 Coordinate.christoffel
        simp only [Fin.sum_univ_four, hgC0, hgC1, zero_mul, zero_add]
        rw [hp_tang_zero 0 A 2 (by decide) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))),
            hp_tang_zero A 0 2 hA_ne1 (Or.inl rfl),
            hp_tang_zero 2 0 A (by decide) (Or.inl rfl),
            hp_tang_zero 0 A 3 (by decide) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))),
            hp_tang_zero A 0 3 hA_ne1 (Or.inl rfl),
            hp_tang_zero 3 0 A (by decide) (Or.inl rfl)]
        ring
      · unfold christoffel4 Coordinate.christoffel
        simp only [Fin.sum_univ_four, hgC0, hgC1, zero_mul, zero_add]
        rw [hp_tang_zero A 0 2 hA_ne1 (Or.inl rfl),
            hp_tang_zero 0 A 2 (by decide) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))),
            hp_tang_zero 2 A 0 (by decide) (Or.inr (Or.inl rfl)),
            hp_tang_zero A 0 3 hA_ne1 (Or.inl rfl),
            hp_tang_zero 0 A 3 (by decide) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))),
            hp_tang_zero 3 A 0 (by decide) (Or.inr (Or.inl rfl))]
        ring
      · unfold christoffel4 Coordinate.christoffel
        simp only [Fin.sum_univ_four, hg11_z, hg12_z, hg13_z, zero_mul, add_zero]
        rw [hp_tang_zero C A 0 hC_ne1 (Or.inr (Or.inl rfl)),
            hp_tang_zero A C 0 hA_ne1 (Or.inr (Or.inl rfl)),
            hp_tang_zero 0 C A (by decide) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))]
        ring
    have hΓ_σσ0 : ∀ σ : Fin 4,
        christoffel4 G_aff z σ σ 0 = 0 ∧ christoffel4 G_aff z σ 0 σ = 0 := by
      intro σ
      have hσ : σ = 0 ∨ σ = 1 ∨ σ = 2 ∨ σ = 3 := by fin_cases σ <;> simp
      rcases hσ with rfl | rfl | rfl | rfl
      · rw [hΓ_0 z hz 0 0, hh.2.1]; simp
      · rw [(hΓ_1ν z hz 1 0).1, (hΓ_1ν z hz 1 0).2]
        simp only [Fin.sum_univ_four, hh.2.1, (hp1_g1_z 0).2, hg12_z, hg13_z, mul_zero, zero_mul]
        simp
      · exact ⟨(hΓ_C0A 2 2 (Or.inl rfl) (Or.inl rfl)).2.1,
               (hΓ_C0A 2 2 (Or.inl rfl) (Or.inl rfl)).1⟩
      · exact ⟨(hΓ_C0A 3 3 (Or.inr rfl) (Or.inr rfl)).2.1,
               (hΓ_C0A 3 3 (Or.inr rfl) (Or.inr rfl)).1⟩
    exact ⟨hg11_z, hp1_g11_z, hg12_z, hg21_z, hg13_z, hg31_z, hΓ_σσ0, hΓ_C0A⟩
  · intro m hIH σ ρ
    have hΔ_flat : IsAxialFlatUpTo V_reg m Δ_fn :=
      ((hIH 2 2).mul hOpen_reg (hIH 3 3)).sub hOpen_reg ((hIH 2 3).mul hOpen_reg (hIH 2 3))
        |>.congr_on hOpen_reg fun w _ => by dsimp [Δ_fn]; ring
    have hΔinv_flat : IsAxialFlatUpTo V_reg m (fun w => (Δ_fn w)⁻¹) :=
      hΔ_flat.inv hOpen_reg hΔ_ne
    have hσ : σ = 0 ∨ σ = 1 ∨ σ = 2 ∨ σ = 3 := by fin_cases σ <;> simp
    have hρ : ρ = 0 ∨ ρ = 1 ∨ ρ = 2 ∨ ρ = 3 := by fin_cases ρ <;> simp
    rcases hσ with rfl | rfl | rfl | rfl <;> rcases hρ with rfl | rfl | rfl | rfl
    · exact (isAxialFlatUpTo_const hOpen_reg m 0).congr_on hOpen_reg
        fun w hw => by dsimp only; rw [hinv_eq w hw]; simp [boostedGncInvMat4]
    · exact (isAxialFlatUpTo_const hOpen_reg m 1).congr_on hOpen_reg
        fun w hw => by dsimp only; rw [hinv_eq w hw]; simp [boostedGncInvMat4]
    · exact (isAxialFlatUpTo_const hOpen_reg m 0).congr_on hOpen_reg
        fun w hw => by dsimp only; rw [hinv_eq w hw]; simp [boostedGncInvMat4]
    · exact (isAxialFlatUpTo_const hOpen_reg m 0).congr_on hOpen_reg
        fun w hw => by dsimp only; rw [hinv_eq w hw]; simp [boostedGncInvMat4]
    · exact (isAxialFlatUpTo_const hOpen_reg m 1).congr_on hOpen_reg
        fun w hw => by dsimp only; rw [hinv_eq w hw]; simp [boostedGncInvMat4]
    · have hnum : IsAxialFlatUpTo V_reg m
          (fun w => (G_aff w 3 3 * (G_aff w 0 2 * G_aff w 0 2) -
            (2 * G_aff w 2 3) * (G_aff w 0 2 * G_aff w 0 3) +
            G_aff w 2 2 * (G_aff w 0 3 * G_aff w 0 3)) * (Δ_fn w)⁻¹ - G_aff w 0 0) :=
        ((((((hIH 3 3).mul hOpen_reg ((hIH 0 2).mul hOpen_reg (hIH 0 2))).sub hOpen_reg
            (((hIH 2 3).const_mul hOpen_reg 2).mul hOpen_reg
              ((hIH 0 2).mul hOpen_reg (hIH 0 3)))).add hOpen_reg
            ((hIH 2 2).mul hOpen_reg ((hIH 0 3).mul hOpen_reg (hIH 0 3)))).mul hOpen_reg
            hΔinv_flat).sub hOpen_reg (hIH 0 0))
      refine hnum.congr_on hOpen_reg fun w hw => ?_
      dsimp only
      rw [hinv_eq w hw]
      simp only [boostedGncInvMat4, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, div_eq_mul_inv]
      dsimp only [Δ_fn]; ring
    · have h12 : IsAxialFlatUpTo V_reg m
          (fun w => (G_aff w 2 3 * G_aff w 0 3 - G_aff w 3 3 * G_aff w 0 2) * (Δ_fn w)⁻¹) :=
        (((hIH 2 3).mul hOpen_reg (hIH 0 3)).sub hOpen_reg
          ((hIH 3 3).mul hOpen_reg (hIH 0 2))).mul hOpen_reg hΔinv_flat
      refine h12.congr_on hOpen_reg fun w hw => ?_
      dsimp only
      rw [hinv_eq w hw]
      simp only [boostedGncInvMat4, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, div_eq_mul_inv]
      dsimp only [Δ_fn]; ring
    · have h13 : IsAxialFlatUpTo V_reg m
          (fun w => -((G_aff w 2 2 * G_aff w 0 3 - G_aff w 2 3 * G_aff w 0 2) * (Δ_fn w)⁻¹)) :=
        ((((hIH 2 2).mul hOpen_reg (hIH 0 3)).sub hOpen_reg
          ((hIH 2 3).mul hOpen_reg (hIH 0 2))).mul hOpen_reg hΔinv_flat).neg hOpen_reg
      refine h13.congr_on hOpen_reg fun w hw => ?_
      dsimp only
      rw [hinv_eq w hw]
      simp only [boostedGncInvMat4, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons, div_eq_mul_inv]
      dsimp only [Δ_fn]; ring
    · exact (isAxialFlatUpTo_const hOpen_reg m 0).congr_on hOpen_reg
        fun w hw => by dsimp only; rw [hinv_eq w hw]; simp [boostedGncInvMat4]
    · have h21 : IsAxialFlatUpTo V_reg m
          (fun w => (G_aff w 2 3 * G_aff w 0 3 - G_aff w 3 3 * G_aff w 0 2) * (Δ_fn w)⁻¹) :=
        (((hIH 2 3).mul hOpen_reg (hIH 0 3)).sub hOpen_reg
          ((hIH 3 3).mul hOpen_reg (hIH 0 2))).mul hOpen_reg hΔinv_flat
      refine h21.congr_on hOpen_reg fun w hw => ?_
      dsimp only
      rw [hinv_eq w hw]
      simp only [boostedGncInvMat4, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, div_eq_mul_inv]
      dsimp only [Δ_fn]; ring
    · exact ((hIH 3 3).mul hOpen_reg hΔinv_flat).congr_on hOpen_reg fun w hw => by
        dsimp only
        rw [hinv_eq w hw]
        simp only [boostedGncInvMat4, Matrix.of_apply,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, div_eq_mul_inv]
        rfl
    · exact (((hIH 2 3).mul hOpen_reg hΔinv_flat).neg hOpen_reg).congr_on hOpen_reg fun w hw => by
        dsimp only
        rw [hinv_eq w hw]
        simp only [boostedGncInvMat4, Matrix.of_apply,
          Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.head_cons, Matrix.tail_cons, div_eq_mul_inv]
        dsimp only [Δ_fn]; ring
    · exact (isAxialFlatUpTo_const hOpen_reg m 0).congr_on hOpen_reg
        fun w hw => by dsimp only; rw [hinv_eq w hw]; simp [boostedGncInvMat4]
    · have h31 : IsAxialFlatUpTo V_reg m
          (fun w => -((G_aff w 2 2 * G_aff w 0 3 - G_aff w 2 3 * G_aff w 0 2) * (Δ_fn w)⁻¹)) :=
        ((((hIH 2 2).mul hOpen_reg (hIH 0 3)).sub hOpen_reg
          ((hIH 2 3).mul hOpen_reg (hIH 0 2))).mul hOpen_reg hΔinv_flat).neg hOpen_reg
      refine h31.congr_on hOpen_reg fun w hw => ?_
      dsimp only
      rw [hinv_eq w hw]
      simp only [boostedGncInvMat4, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons, div_eq_mul_inv]
      dsimp only [Δ_fn]; ring
    · exact (((hIH 2 3).mul hOpen_reg hΔinv_flat).neg hOpen_reg).congr_on hOpen_reg fun w hw => by
        dsimp only
        rw [hinv_eq w hw]
        simp only [boostedGncInvMat4, Matrix.of_apply,
          Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.head_cons, Matrix.tail_cons, div_eq_mul_inv]
        dsimp only [Δ_fn]; ring
    · exact ((hIH 2 2).mul hOpen_reg hΔinv_flat).congr_on hOpen_reg fun w hw => by
        dsimp only
        rw [hinv_eq w hw]
        simp only [boostedGncInvMat4, Matrix.of_apply,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, div_eq_mul_inv]
        rfl

/-- Substep 1 of all-order axial jet induction: `Ric_{1B} = 0` (`B ∈ {2, 3}`) upgrades `G_{B0}`
from order `m' + 1` to `m' + 2`. -/
private lemma affineGnc_axial_jet_step1
    {G_aff : Sym2Field4} {Ξ_aff : Vec4 → Vec4} {r_aff0 Ω_rot : ℝ} {m' : ℕ}
    (hOpen_reg : IsOpen (affineGncRegSet4 G_aff Ξ_aff r_aff0))
    (hinv_eq : ∀ w ∈ affineGncRegSet4 G_aff Ξ_aff r_aff0,
      (G_aff w)⁻¹ =
        boostedGncInvMat4 1 1 (G_aff w 0 0) (G_aff w 0 2) (G_aff w 0 3)
          (G_aff w 2 2) (G_aff w 2 3) (G_aff w 3 3))
    (hric_zero : ∀ w ∈ affineGncRegSet4 G_aff Ξ_aff r_aff0, ∀ μ ν : Fin 4, ricci4 G_aff w μ ν = 0)
    (hΓ_1ν : ∀ w ∈ affineGncRegSet4 G_aff Ξ_aff r_aff0, ∀ σ ν : Fin 4,
      christoffel4 G_aff w σ 1 ν =
        (1 / 2 : ℝ) * ∑ ρ : Fin 4, (G_aff w)⁻¹ σ ρ * pderiv4 1 (fun u => G_aff u ν ρ) w ∧
      christoffel4 G_aff w σ ν 1 =
        (1 / 2 : ℝ) * ∑ ρ : Fin 4, (G_aff w)⁻¹ σ ρ * pderiv4 1 (fun u => G_aff u ν ρ) w)
    (hG_sm : ∀ α β : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun w => G_aff w α β) (affineGncBox4 r_aff0))
    (hG_helix_entry : ∀ α β : Fin 4, ∀ s : ℝ, ∀ w ∈ affineGncBox4 r_aff0,
      G_aff (w + helixShift4 Ω_rot s) α β = G_aff w α β)
    (hG_gauge : ∀ w ∈ affineGncBox4 r_aff0,
      G_aff w 1 0 = 1 ∧ G_aff w 0 1 = 1 ∧ G_aff w 1 1 = 0 ∧
      G_aff w 1 2 = 0 ∧ G_aff w 2 1 = 0 ∧ G_aff w 1 3 = 0 ∧ G_aff w 3 1 = 0)
    (hhor_inv12 : ∀ z ∈ affineGncRegSet4 G_aff Ξ_aff r_aff0, z 1 = 0 → (G_aff z)⁻¹ 1 2 = 0)
    (hhor_inv13 : ∀ z ∈ affineGncRegSet4 G_aff Ξ_aff r_aff0, z 1 = 0 → (G_aff z)⁻¹ 1 3 = 0)
    (ih : ∀ α β : Fin 4,
      IsAxialFlatUpTo (affineGncRegSet4 G_aff Ξ_aff r_aff0) (m' + 1) (fun w => G_aff w α β))
    (hinv_m : ∀ σ ρ : Fin 4,
      IsAxialFlatUpTo (affineGncRegSet4 G_aff Ξ_aff r_aff0) (m' + 1) (fun w => (G_aff w)⁻¹ σ ρ))
    (hpG_m' : ∀ γ α β : Fin 4,
      IsAxialFlatUpTo (affineGncRegSet4 G_aff Ξ_aff r_aff0) m' (pderiv4 γ (fun w => G_aff w α β)))
    (hΓ_m' : ∀ σ μ ν : Fin 4,
      IsAxialFlatUpTo (affineGncRegSet4 G_aff Ξ_aff r_aff0) m' (fun w => christoffel4 G_aff w σ μ ν))
    (hquad_m' : ∀ σ μ ν : Fin 4,
      IsAxialFlatUpTo (affineGncRegSet4 G_aff Ξ_aff r_aff0) m'
        (fun w => ∑ lam : Fin 4,
          (christoffel4 G_aff w σ σ lam * christoffel4 G_aff w lam ν μ -
           christoffel4 G_aff w σ ν lam * christoffel4 G_aff w lam σ μ))) :
    ∀ B : Fin 4, (B = 2 ∨ B = 3) →
      IsAxialFlatUpTo (affineGncRegSet4 G_aff Ξ_aff r_aff0) (m' + 2) (fun w => G_aff w B 0) := by
  let V_reg := affineGncRegSet4 G_aff Ξ_aff r_aff0
  have hV_sub : V_reg ⊆ affineGncBox4 r_aff0 := fun _ hw => hw.1
  intro B hB
  have hB_ne1 : B ≠ 1 := by rcases hB with rfl | rfl <;> decide
  have hΓ_1B1_rem : IsAxialFlatUpTo V_reg (m' + 1)
      (fun w => christoffel4 G_aff w 1 B 1 -
        (1 / 2 : ℝ) * pderiv4 1 (fun u => G_aff u B 0) w) := by
    have hrem_sum : IsAxialFlatUpTo V_reg (m' + 1)
        (fun w => (1 / 2 : ℝ) *
          ((G_aff w)⁻¹ 1 2 * pderiv4 1 (fun u => G_aff u B 2) w +
           (G_aff w)⁻¹ 1 3 * pderiv4 1 (fun u => G_aff u B 3) w)) :=
      (((hinv_m 1 2).mul_of_flat_succ_and_zero_hor hOpen_reg hhor_inv12 (hpG_m' 1 B 2)).add hOpen_reg
        ((hinv_m 1 3).mul_of_flat_succ_and_zero_hor hOpen_reg hhor_inv13 (hpG_m' 1 B 3))).const_mul
        hOpen_reg (1 / 2 : ℝ)
    refine hrem_sum.congr_on hOpen_reg fun w hw => ?_
    dsimp only
    rw [(hΓ_1ν w hw 1 B).2]
    have hg10 : (G_aff w)⁻¹ 1 0 = 1 := by rw [hinv_eq w hw]; simp [boostedGncInvMat4]
    have hpB1 : pderiv4 1 (fun u => G_aff u B 1) w = 0 := by
      have hc : ∃ c : ℝ, ∀ u ∈ affineGncBox4 r_aff0, G_aff u B 1 = c := by
        rcases hB with rfl | rfl
        · exact ⟨0, fun u hu => (hG_gauge u hu).2.2.2.2.1⟩
        · exact ⟨0, fun u hu => (hG_gauge u hu).2.2.2.2.2.2⟩
      rcases hc with ⟨c, hc⟩
      have hev : (fun u => G_aff u B 1) =ᶠ[𝓝 w] fun _ => c := by
        filter_upwards [(isOpen_affineGncBox4 r_aff0).mem_nhds hw.1] with u hu using hc u hu
      unfold pderiv4; rw [hev.fderiv_eq]; simp
    simp only [Fin.sum_univ_four, hg10, hpB1]
    ring
  have hp11_B0 : IsAxialFlatUpTo V_reg m'
      (pderiv4 1 (pderiv4 1 (fun u => G_aff u B 0))) := by
    have hrem_ric : IsAxialFlatUpTo V_reg m'
        (fun w =>
          pderiv4 1 (fun u => christoffel4 G_aff u 1 B 1 -
            (1 / 2 : ℝ) * pderiv4 1 (fun x => G_aff x B 0) u) w -
          pderiv4 B (fun u => christoffel4 G_aff u 1 1 1) w +
          (∑ lam : Fin 4,
            (christoffel4 G_aff w 1 1 lam * christoffel4 G_aff w lam B 1 -
             christoffel4 G_aff w 1 B lam * christoffel4 G_aff w lam 1 1)) +
          (pderiv4 0 (fun u => christoffel4 G_aff u 0 B 1) w -
           pderiv4 B (fun u => christoffel4 G_aff u 0 0 1) w +
           ∑ lam : Fin 4,
            (christoffel4 G_aff w 0 0 lam * christoffel4 G_aff w lam B 1 -
             christoffel4 G_aff w 0 B lam * christoffel4 G_aff w lam 0 1)) +
          (pderiv4 2 (fun u => christoffel4 G_aff u 2 B 1) w -
           pderiv4 B (fun u => christoffel4 G_aff u 2 2 1) w +
           ∑ lam : Fin 4,
            (christoffel4 G_aff w 2 2 lam * christoffel4 G_aff w lam B 1 -
             christoffel4 G_aff w 2 B lam * christoffel4 G_aff w lam 2 1)) +
          (pderiv4 3 (fun u => christoffel4 G_aff u 3 B 1) w -
           pderiv4 B (fun u => christoffel4 G_aff u 3 3 1) w +
           ∑ lam : Fin 4,
            (christoffel4 G_aff w 3 3 lam * christoffel4 G_aff w lam B 1 -
             christoffel4 G_aff w 3 B lam * christoffel4 G_aff w lam 3 1))) :=
      ((((((hΓ_1B1_rem.pderiv_one hOpen_reg).sub hOpen_reg
          ((hΓ_m' 1 1 1).pderiv_tangential hOpen_reg hB_ne1)).add hOpen_reg
          (hquad_m' 1 1 B)).add hOpen_reg
        ((((hΓ_m' 0 B 1).pderiv_tangential hOpen_reg (by decide)).sub hOpen_reg
          ((hΓ_m' 0 0 1).pderiv_tangential hOpen_reg hB_ne1)).add hOpen_reg
          (hquad_m' 0 1 B))).add hOpen_reg
        ((((hΓ_m' 2 B 1).pderiv_tangential hOpen_reg (by decide)).sub hOpen_reg
          ((hΓ_m' 2 2 1).pderiv_tangential hOpen_reg hB_ne1)).add hOpen_reg
          (hquad_m' 2 1 B))).add hOpen_reg
        ((((hΓ_m' 3 B 1).pderiv_tangential hOpen_reg (by decide)).sub hOpen_reg
          ((hΓ_m' 3 3 1).pderiv_tangential hOpen_reg hB_ne1)).add hOpen_reg
          (hquad_m' 3 1 B)))
    refine (hrem_ric.const_mul hOpen_reg (-2 : ℝ)).congr_on hOpen_reg fun w hw => ?_
    dsimp only
    have hr0 := hric_zero w hw 1 B
    unfold ricci4 Coordinate.ricci riemann4 Coordinate.riemann at hr0
    simp only [Fin.sum_univ_four] at hr0
    let fΓ : Vec4 → ℝ := fun u => christoffel4 G_aff u 1 B 1
    let fp1 : Vec4 → ℝ := pderiv4 1 (fun x => G_aff x B 0)
    let fcm : Vec4 → ℝ := fun u => (1 / 2 : ℝ) * fp1 u
    have hd_Γ : DifferentiableAt ℝ fΓ w :=
      (((hΓ_m' 1 B 1).1).contDiffAt (hOpen_reg.mem_nhds hw)).differentiableAt (by simp)
    have hd_p1 : DifferentiableAt ℝ fp1 w :=
      ((contDiffOn_pderiv4_of_isOpen hOpen_reg ((hG_sm B 0).mono hV_sub) 1).contDiffAt
        (hOpen_reg.mem_nhds hw)).differentiableAt (by simp)
    have hsub_p1 : pderiv4 1 (fun u => christoffel4 G_aff u 1 B 1 -
        (1 / 2 : ℝ) * pderiv4 1 (fun x => G_aff x B 0) u) w =
        pderiv4 1 (fun u => christoffel4 G_aff u 1 B 1) w -
        (1 / 2 : ℝ) * pderiv4 1 (pderiv4 1 (fun x => G_aff x B 0)) w := by
      have hd_cm : DifferentiableAt ℝ fcm w := (differentiableAt_const (1 / 2 : ℝ)).fun_mul hd_p1
      have hfd : fderiv ℝ (fΓ - fcm) w = fderiv ℝ fΓ w - fderiv ℝ fcm w :=
        fderiv_sub hd_Γ hd_cm
      change fderiv ℝ (fΓ - fcm) w (basisVec4 1) = _
      rw [hfd]
      change pderiv4 1 fΓ w - pderiv4 1 fcm w = _
      dsimp only [fΓ, fcm, fp1]
      rw [pderiv4_const_mul (1 / 2 : ℝ) hd_p1 1]
    simp only [Fin.sum_univ_four]
    rw [hsub_p1]
    linarith
  exact upgrade_of_pderiv1_sq_flat hOpen_reg hV_sub (hG_sm B 0)
    (hG_helix_entry B 0) (ih B 0) hp11_B0

/-- Substep 2 of all-order axial jet induction: `Ric_{01} = 0` upgrades `G_{00}` from order
`m' + 1` to `m' + 2`. -/
private lemma affineGnc_axial_jet_step2
    {G_aff : Sym2Field4} {Ξ_aff : Vec4 → Vec4} {r_aff0 Ω_rot : ℝ} {m' : ℕ}
    (hOpen_reg : IsOpen (affineGncRegSet4 G_aff Ξ_aff r_aff0))
    (hinv_eq : ∀ w ∈ affineGncRegSet4 G_aff Ξ_aff r_aff0,
      (G_aff w)⁻¹ =
        boostedGncInvMat4 1 1 (G_aff w 0 0) (G_aff w 0 2) (G_aff w 0 3)
          (G_aff w 2 2) (G_aff w 2 3) (G_aff w 3 3))
    (hric_zero : ∀ w ∈ affineGncRegSet4 G_aff Ξ_aff r_aff0, ∀ μ ν : Fin 4, ricci4 G_aff w μ ν = 0)
    (hΓ_0 : ∀ w ∈ affineGncRegSet4 G_aff Ξ_aff r_aff0, ∀ μ ν : Fin 4,
      christoffel4 G_aff w 0 μ ν = -(1 / 2 : ℝ) * pderiv4 1 (fun u => G_aff u μ ν) w)
    (hG_sm : ∀ α β : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun w => G_aff w α β) (affineGncBox4 r_aff0))
    (hG_helix_entry : ∀ α β : Fin 4, ∀ s : ℝ, ∀ w ∈ affineGncBox4 r_aff0,
      G_aff (w + helixShift4 Ω_rot s) α β = G_aff w α β)
    (hG_gauge : ∀ w ∈ affineGncBox4 r_aff0,
      G_aff w 1 0 = 1 ∧ G_aff w 0 1 = 1 ∧ G_aff w 1 1 = 0 ∧
      G_aff w 1 2 = 0 ∧ G_aff w 2 1 = 0 ∧ G_aff w 1 3 = 0 ∧ G_aff w 3 1 = 0)
    (ih : ∀ α β : Fin 4,
      IsAxialFlatUpTo (affineGncRegSet4 G_aff Ξ_aff r_aff0) (m' + 1) (fun w => G_aff w α β))
    (hinv_m : ∀ σ ρ : Fin 4,
      IsAxialFlatUpTo (affineGncRegSet4 G_aff Ξ_aff r_aff0) (m' + 1) (fun w => (G_aff w)⁻¹ σ ρ))
    (hΓ_m' : ∀ σ μ ν : Fin 4,
      IsAxialFlatUpTo (affineGncRegSet4 G_aff Ξ_aff r_aff0) m' (fun w => christoffel4 G_aff w σ μ ν))
    (hquad_m' : ∀ σ μ ν : Fin 4,
      IsAxialFlatUpTo (affineGncRegSet4 G_aff Ξ_aff r_aff0) m'
        (fun w => ∑ lam : Fin 4,
          (christoffel4 G_aff w σ σ lam * christoffel4 G_aff w lam ν μ -
           christoffel4 G_aff w σ ν lam * christoffel4 G_aff w lam σ μ)))
    (hstep1 : ∀ B : Fin 4, (B = 2 ∨ B = 3) →
      IsAxialFlatUpTo (affineGncRegSet4 G_aff Ξ_aff r_aff0) (m' + 2) (fun w => G_aff w B 0)) :
    IsAxialFlatUpTo (affineGncRegSet4 G_aff Ξ_aff r_aff0) (m' + 2) (fun w => G_aff w 0 0) := by
  let V_reg := affineGncRegSet4 G_aff Ξ_aff r_aff0
  have hV_sub : V_reg ⊆ affineGncBox4 r_aff0 := fun _ hw => hw.1
  have hΓ_C0_m : ∀ C : Fin 4, (C = 2 ∨ C = 3) →
      IsAxialFlatUpTo V_reg (m' + 1) (fun w => christoffel4 G_aff w C C 0) := by
    intro C hC
    have hC_ne1 : C ≠ 1 := by rcases hC with rfl | rfl <;> decide
    have hsum_C : IsAxialFlatUpTo V_reg (m' + 1)
        (fun w => (1 / 2 : ℝ) *
          ((G_aff w)⁻¹ C 1 * (-(pderiv4 1 (fun z => G_aff z C 0) w)) +
           (G_aff w)⁻¹ C 2 *
             (pderiv4 C (fun z => G_aff z 0 2) w + pderiv4 0 (fun z => G_aff z C 2) w -
              pderiv4 2 (fun z => G_aff z C 0) w) +
           (G_aff w)⁻¹ C 3 *
             (pderiv4 C (fun z => G_aff z 0 3) w + pderiv4 0 (fun z => G_aff z C 3) w -
              pderiv4 3 (fun z => G_aff z C 0) w))) :=
      ((((hinv_m C 1).mul hOpen_reg
          (((hstep1 C hC).pderiv_one hOpen_reg).neg hOpen_reg)).add hOpen_reg
        ((hinv_m C 2).mul hOpen_reg
          ((((ih 0 2).pderiv_tangential hOpen_reg hC_ne1).add hOpen_reg
            ((ih C 2).pderiv_tangential hOpen_reg (by decide))).sub hOpen_reg
            ((ih C 0).pderiv_tangential hOpen_reg (by decide))))).add hOpen_reg
        ((hinv_m C 3).mul hOpen_reg
          ((((ih 0 3).pderiv_tangential hOpen_reg hC_ne1).add hOpen_reg
            ((ih C 3).pderiv_tangential hOpen_reg (by decide))).sub hOpen_reg
            ((ih C 0).pderiv_tangential hOpen_reg (by decide))))).const_mul
        hOpen_reg (1 / 2 : ℝ)
    refine hsum_C.congr_on hOpen_reg fun w hw => ?_
    dsimp only
    unfold christoffel4 Coordinate.christoffel
    have hgC0 : (G_aff w)⁻¹ C 0 = 0 := by
      rw [hinv_eq w hw]; rcases hC with rfl | rfl <;> simp [boostedGncInvMat4]
    have hp_g01 : pderiv4 C (fun z => G_aff z 0 1) w = 0 := by
      have hev : (fun z => G_aff z 0 1) =ᶠ[𝓝 w] fun _ => (1 : ℝ) := by
        filter_upwards [(isOpen_affineGncBox4 r_aff0).mem_nhds hw.1] with u hu
          using (hG_gauge u hu).2.1
      unfold pderiv4; rw [hev.fderiv_eq]; simp
    have hp_gC1 : pderiv4 0 (fun z => G_aff z C 1) w = 0 := by
      have hc : ∃ c : ℝ, ∀ u ∈ affineGncBox4 r_aff0, G_aff u C 1 = c := by
        rcases hC with rfl | rfl
        · exact ⟨0, fun u hu => (hG_gauge u hu).2.2.2.2.1⟩
        · exact ⟨0, fun u hu => (hG_gauge u hu).2.2.2.2.2.2⟩
      rcases hc with ⟨c, hc⟩
      have hev : (fun z => G_aff z C 1) =ᶠ[𝓝 w] fun _ => c := by
        filter_upwards [(isOpen_affineGncBox4 r_aff0).mem_nhds hw.1] with u hu using hc u hu
      unfold pderiv4; rw [hev.fderiv_eq]; simp
    simp only [Fin.sum_univ_four, hgC0, hp_g01, hp_gC1]
    ring
  have hp11_00 : IsAxialFlatUpTo V_reg m'
      (pderiv4 1 (pderiv4 1 (fun u => G_aff u 0 0))) := by
    have hrem_01 : IsAxialFlatUpTo V_reg m'
        (fun w =>
          pderiv4 0 (fun u => christoffel4 G_aff u 0 1 0) w +
          (∑ lam : Fin 4,
            (christoffel4 G_aff w 0 0 lam * christoffel4 G_aff w lam 1 0 -
             christoffel4 G_aff w 0 1 lam * christoffel4 G_aff w lam 0 0)) +
          (pderiv4 2 (fun u => christoffel4 G_aff u 2 1 0) w -
           pderiv4 1 (fun u => christoffel4 G_aff u 2 2 0) w +
           ∑ lam : Fin 4,
            (christoffel4 G_aff w 2 2 lam * christoffel4 G_aff w lam 1 0 -
             christoffel4 G_aff w 2 1 lam * christoffel4 G_aff w lam 2 0)) +
          (pderiv4 3 (fun u => christoffel4 G_aff u 3 1 0) w -
           pderiv4 1 (fun u => christoffel4 G_aff u 3 3 0) w +
           ∑ lam : Fin 4,
            (christoffel4 G_aff w 3 3 lam * christoffel4 G_aff w lam 1 0 -
             christoffel4 G_aff w 3 1 lam * christoffel4 G_aff w lam 3 0))) :=
      ((((((hΓ_m' 0 1 0).pderiv_tangential hOpen_reg (by decide)).add hOpen_reg
          (hquad_m' 0 0 1)).add hOpen_reg
        ((((hΓ_m' 2 1 0).pderiv_tangential hOpen_reg (by decide)).sub hOpen_reg
          ((hΓ_C0_m 2 (Or.inl rfl)).pderiv_one hOpen_reg)).add hOpen_reg
          (hquad_m' 2 0 1))).add hOpen_reg
        ((((hΓ_m' 3 1 0).pderiv_tangential hOpen_reg (by decide)).sub hOpen_reg
          ((hΓ_C0_m 3 (Or.inr rfl)).pderiv_one hOpen_reg)).add hOpen_reg
          (hquad_m' 3 0 1))))
    refine (hrem_01.const_mul hOpen_reg (-2 : ℝ)).congr_on hOpen_reg fun w hw => ?_
    dsimp only
    have hr0 := hric_zero w hw 0 1
    unfold ricci4 Coordinate.ricci riemann4 Coordinate.riemann at hr0
    simp only [Fin.sum_univ_four] at hr0
    have hev_Γ000 : (fun u => christoffel4 G_aff u 0 0 0) =ᶠ[𝓝 w]
        fun u => -(1 / 2 : ℝ) * pderiv4 1 (fun x => G_aff x 0 0) u := by
      filter_upwards [hOpen_reg.mem_nhds hw] with u hu using hΓ_0 u hu 0 0
    have hd_p1 : DifferentiableAt ℝ (pderiv4 1 (fun x => G_aff x 0 0)) w :=
      ((contDiffOn_pderiv4_of_isOpen hOpen_reg ((hG_sm 0 0).mono hV_sub) 1).contDiffAt
        (hOpen_reg.mem_nhds hw)).differentiableAt (by simp)
    have hp1_Γ000 : pderiv4 1 (fun u => christoffel4 G_aff u 0 0 0) w =
        -(1 / 2 : ℝ) * pderiv4 1 (pderiv4 1 (fun x => G_aff x 0 0)) w := by
      have h1 : pderiv4 1 (fun u => christoffel4 G_aff u 0 0 0) w =
          pderiv4 1 (fun u => -(1 / 2 : ℝ) * pderiv4 1 (fun x => G_aff x 0 0) u) w := by
        change fderiv ℝ (fun u => christoffel4 G_aff u 0 0 0) w (basisVec4 1) =
          fderiv ℝ (fun u => -(1 / 2 : ℝ) * pderiv4 1 (fun x => G_aff x 0 0) u) w (basisVec4 1)
        rw [hev_Γ000.fderiv_eq]
      rw [h1, pderiv4_const_mul (-(1 / 2 : ℝ)) hd_p1 1]
    simp only [Fin.sum_univ_four]
    rw [hp1_Γ000] at hr0
    linarith
  exact upgrade_of_pderiv1_sq_flat hOpen_reg hV_sub (hG_sm 0 0)
    (hG_helix_entry 0 0) (ih 0 0) hp11_00

/-- Substep 3 of all-order axial jet induction: `Ric_{AB} = 0` (`A, B ∈ {2, 3}`) upgrades `G_{BA}`
from order `m' + 1` to `m' + 2` via `upgrade_of_pderiv0_pderiv1_flat_and_periodic`. -/
private lemma affineGnc_axial_jet_step3
    {G_aff : Sym2Field4} {Ξ_aff : Vec4 → Vec4} {r_aff0 R_0_sq Ω_rot : ℝ} {P : ℝ → ℝ} {m' : ℕ}
    (hΩ_ne : Ω_rot ≠ 0)
    (hOpen_reg : IsOpen (affineGncRegSet4 G_aff Ξ_aff r_aff0))
    (hhor_mem : ∀ z ∈ affineGncBox4 r_aff0, z 1 = 0 → z ∈ affineGncRegSet4 G_aff Ξ_aff r_aff0)
    (hinv_eq : ∀ w ∈ affineGncRegSet4 G_aff Ξ_aff r_aff0,
      (G_aff w)⁻¹ =
        boostedGncInvMat4 1 1 (G_aff w 0 0) (G_aff w 0 2) (G_aff w 0 3)
          (G_aff w 2 2) (G_aff w 2 3) (G_aff w 3 3))
    (hric_zero : ∀ w ∈ affineGncRegSet4 G_aff Ξ_aff r_aff0, ∀ μ ν : Fin 4, ricci4 G_aff w μ ν = 0)
    (hΓ_11 : ∀ w ∈ affineGncRegSet4 G_aff Ξ_aff r_aff0, ∀ σ : Fin 4, christoffel4 G_aff w σ 1 1 = 0)
    (hΓ_0 : ∀ w ∈ affineGncRegSet4 G_aff Ξ_aff r_aff0, ∀ μ ν : Fin 4,
      christoffel4 G_aff w 0 μ ν = -(1 / 2 : ℝ) * pderiv4 1 (fun u => G_aff u μ ν) w)
    (hΓ_01 : ∀ w ∈ affineGncRegSet4 G_aff Ξ_aff r_aff0, ∀ ν : Fin 4,
      christoffel4 G_aff w 0 1 ν = 0 ∧ christoffel4 G_aff w 0 ν 1 = 0)
    (hΓ_1ν : ∀ w ∈ affineGncRegSet4 G_aff Ξ_aff r_aff0, ∀ σ ν : Fin 4,
      christoffel4 G_aff w σ 1 ν =
        (1 / 2 : ℝ) * ∑ ρ : Fin 4, (G_aff w)⁻¹ σ ρ * pderiv4 1 (fun u => G_aff u ν ρ) w ∧
      christoffel4 G_aff w σ ν 1 =
        (1 / 2 : ℝ) * ∑ ρ : Fin 4, (G_aff w)⁻¹ σ ρ * pderiv4 1 (fun u => G_aff u ν ρ) w)
    (hG_sm : ∀ α β : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun w => G_aff w α β) (affineGncBox4 r_aff0))
    (hG_helix_entry : ∀ α β : Fin 4, ∀ s : ℝ, ∀ w ∈ affineGncBox4 r_aff0,
      G_aff (w + helixShift4 Ω_rot s) α β = G_aff w α β)
    (hG_per_entry : ∀ α β : Fin 4, ∀ w ∈ affineGncBox4 r_aff0,
      G_aff (w + periodShift4) α β = G_aff w α β)
    (hG_gauge : ∀ w ∈ affineGncBox4 r_aff0,
      G_aff w 1 0 = 1 ∧ G_aff w 0 1 = 1 ∧ G_aff w 1 1 = 0 ∧
      G_aff w 1 2 = 0 ∧ G_aff w 2 1 = 0 ∧ G_aff w 1 3 = 0 ∧ G_aff w 3 1 = 0)
    (hG_hor : ∀ z ∈ affineGncBox4 r_aff0, z 1 = 0 →
      G_aff z 0 0 = 0 ∧
      pderiv4 1 (fun w => G_aff w 0 0) z = 0 ∧
      G_aff z 0 2 = 0 ∧ G_aff z 2 0 = 0 ∧
      G_aff z 0 3 = 0 ∧ G_aff z 3 0 = 0 ∧
      G_aff z 2 2 = R_0_sq / P (z 2) ∧
      G_aff z 2 3 = 0 ∧ G_aff z 3 2 = 0 ∧
      G_aff z 3 3 = R_0_sq * P (z 2) ∧
      (jacobianMat4 Ξ_aff z).det ≠ 0)
    (hhor_inv_Γ : ∀ z ∈ affineGncRegSet4 G_aff Ξ_aff r_aff0, z 1 = 0 →
      (G_aff z)⁻¹ 1 1 = 0 ∧
      pderiv4 1 (fun w => (G_aff w)⁻¹ 1 1) z = 0 ∧
      (G_aff z)⁻¹ 1 2 = 0 ∧ (G_aff z)⁻¹ 2 1 = 0 ∧
      (G_aff z)⁻¹ 1 3 = 0 ∧ (G_aff z)⁻¹ 3 1 = 0 ∧
      (∀ σ : Fin 4, christoffel4 G_aff z σ σ 0 = 0 ∧ christoffel4 G_aff z σ 0 σ = 0) ∧
      (∀ A C : Fin 4, (A = 2 ∨ A = 3) → (C = 2 ∨ C = 3) →
        christoffel4 G_aff z C 0 A = 0 ∧ christoffel4 G_aff z C A 0 = 0 ∧
        christoffel4 G_aff z 1 C A = 0))
    (ih : ∀ α β : Fin 4,
      IsAxialFlatUpTo (affineGncRegSet4 G_aff Ξ_aff r_aff0) (m' + 1) (fun w => G_aff w α β))
    (hinv_m : ∀ σ ρ : Fin 4,
      IsAxialFlatUpTo (affineGncRegSet4 G_aff Ξ_aff r_aff0) (m' + 1) (fun w => (G_aff w)⁻¹ σ ρ))
    (hpG_m' : ∀ γ α β : Fin 4,
      IsAxialFlatUpTo (affineGncRegSet4 G_aff Ξ_aff r_aff0) m' (pderiv4 γ (fun w => G_aff w α β)))
    (hΓ_m' : ∀ σ μ ν : Fin 4,
      IsAxialFlatUpTo (affineGncRegSet4 G_aff Ξ_aff r_aff0) m' (fun w => christoffel4 G_aff w σ μ ν))
    (hstep1_0B : ∀ B : Fin 4, (B = 2 ∨ B = 3) →
      IsAxialFlatUpTo (affineGncRegSet4 G_aff Ξ_aff r_aff0) (m' + 2) (fun w => G_aff w 0 B))
    (hstep2 : IsAxialFlatUpTo (affineGncRegSet4 G_aff Ξ_aff r_aff0) (m' + 2) (fun w => G_aff w 0 0))
    (hG_m2_nonang : ∀ α β : Fin 4, (α = 0 ∨ α = 1 ∨ β = 0 ∨ β = 1) →
      IsAxialFlatUpTo (affineGncRegSet4 G_aff Ξ_aff r_aff0) (m' + 2) (fun w => G_aff w α β)) :
    ∀ A B : Fin 4, (A = 2 ∨ A = 3) → (B = 2 ∨ B = 3) →
      IsAxialFlatUpTo (affineGncRegSet4 G_aff Ξ_aff r_aff0) (m' + 2) (fun w => G_aff w B A) := by
  let V_reg := affineGncRegSet4 G_aff Ξ_aff r_aff0
  have hV_sub : V_reg ⊆ affineGncBox4 r_aff0 := fun _ hw => hw.1
  have hinv1C_m2 : ∀ C : Fin 4, (C = 2 ∨ C = 3) →
      IsAxialFlatUpTo V_reg (m' + 2) (fun w => (G_aff w)⁻¹ 1 C) := by
    intro C hC
    let Δ_fn : Vec4 → ℝ := fun w => G_aff w 2 2 * G_aff w 3 3 - (G_aff w 2 3) ^ 2
    have hΔ_m : IsAxialFlatUpTo V_reg (m' + 1) Δ_fn :=
      ((ih 2 2).mul hOpen_reg (ih 3 3)).sub hOpen_reg ((ih 2 3).mul hOpen_reg (ih 2 3))
        |>.congr_on hOpen_reg fun w _ => by dsimp [Δ_fn]; ring
    have hΔinv_m : IsAxialFlatUpTo V_reg (m' + 1) (fun w => (Δ_fn w)⁻¹) :=
      hΔ_m.inv hOpen_reg fun _ hw => hw.2.1
    rcases hC with rfl | rfl
    · have h1 : IsAxialFlatUpTo V_reg (m' + 2)
          (fun w => G_aff w 0 3 * (G_aff w 2 3 * (Δ_fn w)⁻¹) -
            G_aff w 0 2 * (G_aff w 3 3 * (Δ_fn w)⁻¹)) :=
        ((hstep1_0B 3 (Or.inr rfl)).mul_of_flat_succ_and_zero_hor hOpen_reg
            (fun z hz hz1 => (hG_hor z hz.1 hz1).2.2.2.2.1)
            ((ih 2 3).mul hOpen_reg hΔinv_m)).sub hOpen_reg
          ((hstep1_0B 2 (Or.inl rfl)).mul_of_flat_succ_and_zero_hor hOpen_reg
            (fun z hz hz1 => (hG_hor z hz.1 hz1).2.2.1)
            ((ih 3 3).mul hOpen_reg hΔinv_m))
      refine h1.congr_on hOpen_reg fun w hw => ?_
      dsimp only
      rw [hinv_eq w hw]
      simp only [boostedGncInvMat4, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, div_eq_mul_inv]
      dsimp only [Δ_fn]; ring
    · have h1 : IsAxialFlatUpTo V_reg (m' + 2)
          (fun w => -(G_aff w 0 3 * (G_aff w 2 2 * (Δ_fn w)⁻¹) -
            G_aff w 0 2 * (G_aff w 2 3 * (Δ_fn w)⁻¹))) :=
        (((hstep1_0B 3 (Or.inr rfl)).mul_of_flat_succ_and_zero_hor hOpen_reg
            (fun z hz hz1 => (hG_hor z hz.1 hz1).2.2.2.2.1)
            ((ih 2 2).mul hOpen_reg hΔinv_m)).sub hOpen_reg
          ((hstep1_0B 2 (Or.inl rfl)).mul_of_flat_succ_and_zero_hor hOpen_reg
            (fun z hz hz1 => (hG_hor z hz.1 hz1).2.2.1)
            ((ih 2 3).mul hOpen_reg hΔinv_m))).neg hOpen_reg
      refine h1.congr_on hOpen_reg fun w hw => ?_
      dsimp only
      rw [hinv_eq w hw]
      simp only [boostedGncInvMat4, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, div_eq_mul_inv]
      dsimp only [Δ_fn]; ring
  have hinv11_m2 : IsAxialFlatUpTo V_reg (m' + 2) (fun w => (G_aff w)⁻¹ 1 1) := by
    let Δ_fn : Vec4 → ℝ := fun w => G_aff w 2 2 * G_aff w 3 3 - (G_aff w 2 3) ^ 2
    have hΔ_m : IsAxialFlatUpTo V_reg (m' + 1) Δ_fn :=
      ((ih 2 2).mul hOpen_reg (ih 3 3)).sub hOpen_reg ((ih 2 3).mul hOpen_reg (ih 2 3))
        |>.congr_on hOpen_reg fun w _ => by dsimp [Δ_fn]; ring
    have hΔinv_m : IsAxialFlatUpTo V_reg (m' + 1) (fun w => (Δ_fn w)⁻¹) :=
      hΔ_m.inv hOpen_reg fun _ hw => hw.2.1
    have h02_sq : IsAxialFlatUpTo V_reg (m' + 2) (fun w => G_aff w 0 2 * G_aff w 0 2) :=
      (hstep1_0B 2 (Or.inl rfl)).mul hOpen_reg (hstep1_0B 2 (Or.inl rfl))
    have h0203 : IsAxialFlatUpTo V_reg (m' + 2) (fun w => G_aff w 0 2 * G_aff w 0 3) :=
      (hstep1_0B 2 (Or.inl rfl)).mul hOpen_reg (hstep1_0B 3 (Or.inr rfl))
    have h03_sq : IsAxialFlatUpTo V_reg (m' + 2) (fun w => G_aff w 0 3 * G_aff w 0 3) :=
      (hstep1_0B 3 (Or.inr rfl)).mul hOpen_reg (hstep1_0B 3 (Or.inr rfl))
    have h1 : IsAxialFlatUpTo V_reg (m' + 2)
        (fun w =>
          ((G_aff w 0 2 * G_aff w 0 2) * (G_aff w 3 3 * (Δ_fn w)⁻¹) -
           (G_aff w 0 2 * G_aff w 0 3) * ((2 * G_aff w 2 3) * (Δ_fn w)⁻¹) +
           (G_aff w 0 3 * G_aff w 0 3) * (G_aff w 2 2 * (Δ_fn w)⁻¹)) -
          G_aff w 0 0) :=
      ((((h02_sq.mul_of_flat_succ_and_zero_hor hOpen_reg
            (fun z hz hz1 => by rw [(hG_hor z hz.1 hz1).2.2.1]; ring)
            ((ih 3 3).mul hOpen_reg hΔinv_m)).sub hOpen_reg
          (h0203.mul_of_flat_succ_and_zero_hor hOpen_reg
            (fun z hz hz1 => by rw [(hG_hor z hz.1 hz1).2.2.1]; ring)
            (((ih 2 3).const_mul hOpen_reg 2).mul hOpen_reg hΔinv_m))).add hOpen_reg
          (h03_sq.mul_of_flat_succ_and_zero_hor hOpen_reg
            (fun z hz hz1 => by rw [(hG_hor z hz.1 hz1).2.2.2.2.1]; ring)
            ((ih 2 2).mul hOpen_reg hΔinv_m))).sub hOpen_reg hstep2)
    refine h1.congr_on hOpen_reg fun w hw => ?_
    dsimp only
    rw [hinv_eq w hw]
    simp only [boostedGncInvMat4, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      div_eq_mul_inv]
    dsimp only [Δ_fn]; ring
  have hpG_m1_tang : ∀ D α β : Fin 4, D ≠ 1 →
      IsAxialFlatUpTo V_reg (m' + 1) (pderiv4 D (fun w => G_aff w α β)) :=
    fun D α β hD => (ih α β).pderiv_tangential hOpen_reg hD
  have hp1G_m1_nonang : ∀ α β : Fin 4, (α = 0 ∨ α = 1 ∨ β = 0 ∨ β = 1) →
      IsAxialFlatUpTo V_reg (m' + 1) (pderiv4 1 (fun w => G_aff w α β)) :=
    fun α β h => (hG_m2_nonang α β h).pderiv_one hOpen_reg
  have hΓ_m1_tang0 : ∀ σ μ ν : Fin 4, μ ≠ 1 → ν ≠ 1 → (μ = 0 ∨ ν = 0) →
      IsAxialFlatUpTo V_reg (m' + 1) (fun w => christoffel4 G_aff w σ μ ν) := by
    intro σ μ ν hμ1 hν1 h0
    unfold christoffel4 Coordinate.christoffel
    refine (IsAxialFlatUpTo.sum univ hOpen_reg fun ρ _ =>
      (hinv_m σ ρ).mul hOpen_reg ?_).const_mul hOpen_reg (1 / 2 : ℝ)
    refine ((hpG_m1_tang μ ν ρ hμ1).add hOpen_reg (hpG_m1_tang ν μ ρ hν1)).sub hOpen_reg ?_
    by_cases hρ : ρ = 1
    · subst hρ
      exact hp1G_m1_nonang μ ν (h0.elim Or.inl fun h => Or.inr (Or.inr (Or.inl h)))
    · exact hpG_m1_tang ρ μ ν hρ
  have hΓ_m1_non0_ang : ∀ σ E F : Fin 4, σ ≠ 0 → E ≠ 1 → F ≠ 1 →
      IsAxialFlatUpTo V_reg (m' + 1) (fun w => christoffel4 G_aff w σ E F) := by
    intro σ E F hσ0 hE1 hF1
    unfold christoffel4 Coordinate.christoffel
    refine (IsAxialFlatUpTo.sum univ hOpen_reg fun ρ _ => ?_).const_mul hOpen_reg (1 / 2 : ℝ)
    by_cases hρ : ρ = 1
    · subst hρ
      have hinv_σ1_zero : ∀ z ∈ V_reg, z 1 = 0 → (G_aff z)⁻¹ σ 1 = 0 := by
        intro z hz hz1
        have hh := hhor_inv_Γ z hz hz1
        fin_cases σ
        · exact absurd rfl hσ0
        · exact hh.1
        · exact hh.2.2.2.1
        · exact hh.2.2.2.2.2.1
      have hp_sum : IsAxialFlatUpTo V_reg (m' + 1)
          (fun w => (G_aff w)⁻¹ σ 1 *
            (pderiv4 E (fun z => G_aff z F 1) w + pderiv4 F (fun z => G_aff z E 1) w)) :=
        (hinv_m σ 1).mul hOpen_reg
          ((hpG_m1_tang E F 1 hE1).add hOpen_reg (hpG_m1_tang F E 1 hF1))
      have hp_1 : IsAxialFlatUpTo V_reg (m' + 1)
          (fun w => (G_aff w)⁻¹ σ 1 * pderiv4 1 (fun z => G_aff z E F) w) :=
        (hinv_m σ 1).mul_of_flat_succ_and_zero_hor hOpen_reg hinv_σ1_zero (hpG_m' 1 E F)
      exact (hp_sum.sub hOpen_reg hp_1).congr_on hOpen_reg fun w _ => by dsimp only; ring
    · exact (hinv_m σ ρ).mul hOpen_reg
        (((hpG_m1_tang E F ρ hE1).add hOpen_reg (hpG_m1_tang F E ρ hF1)).sub hOpen_reg
          (hpG_m1_tang ρ E F hρ))
  have hΓ_m1_10 : ∀ σ : Fin 4,
      IsAxialFlatUpTo V_reg (m' + 1) (fun w => christoffel4 G_aff w σ 1 0) ∧
      IsAxialFlatUpTo V_reg (m' + 1) (fun w => christoffel4 G_aff w σ 0 1) := by
    intro σ
    have h1 : IsAxialFlatUpTo V_reg (m' + 1)
        (fun w => (1 / 2 : ℝ) * ∑ ρ : Fin 4,
          (G_aff w)⁻¹ σ ρ * pderiv4 1 (fun u => G_aff u 0 ρ) w) :=
      (IsAxialFlatUpTo.sum univ hOpen_reg fun ρ _ =>
        (hinv_m σ ρ).mul hOpen_reg (hp1G_m1_nonang 0 ρ (Or.inl rfl))).const_mul
        hOpen_reg (1 / 2 : ℝ)
    exact ⟨h1.congr_on hOpen_reg fun w hw => ((hΓ_1ν w hw σ 0).1).symm,
           h1.congr_on hOpen_reg fun w hw => ((hΓ_1ν w hw σ 0).2).symm⟩
  have hΓ_m1_11 : ∀ σ : Fin 4,
      IsAxialFlatUpTo V_reg (m' + 1) (fun w => christoffel4 G_aff w σ 1 1) :=
    fun σ => (isAxialFlatUpTo_const hOpen_reg (m' + 1) 0).congr_on hOpen_reg
      fun w hw => (hΓ_11 w hw σ).symm
  have hΓ_m1_01ν : ∀ ν : Fin 4,
      IsAxialFlatUpTo V_reg (m' + 1) (fun w => christoffel4 G_aff w 0 1 ν) ∧
      IsAxialFlatUpTo V_reg (m' + 1) (fun w => christoffel4 G_aff w 0 ν 1) :=
    fun ν =>
      ⟨(isAxialFlatUpTo_const hOpen_reg (m' + 1) 0).congr_on hOpen_reg
        fun w hw => ((hΓ_01 w hw ν).1).symm,
       (isAxialFlatUpTo_const hOpen_reg (m' + 1) 0).congr_on hOpen_reg
        fun w hw => ((hΓ_01 w hw ν).2).symm⟩
  have hΓ_m1_11B : ∀ B : Fin 4, (B = 2 ∨ B = 3) →
      IsAxialFlatUpTo V_reg (m' + 1) (fun w => christoffel4 G_aff w 1 1 B) ∧
      IsAxialFlatUpTo V_reg (m' + 1) (fun w => christoffel4 G_aff w 1 B 1) := by
    intro B _
    have h1 : IsAxialFlatUpTo V_reg (m' + 1)
        (fun w => (1 / 2 : ℝ) * ∑ ρ : Fin 4,
          (G_aff w)⁻¹ 1 ρ * pderiv4 1 (fun u => G_aff u B ρ) w) := by
      refine (IsAxialFlatUpTo.sum univ hOpen_reg fun ρ _ => ?_).const_mul hOpen_reg (1 / 2 : ℝ)
      fin_cases ρ
      · exact (hinv_m 1 0).mul hOpen_reg (hp1G_m1_nonang B 0 (Or.inr (Or.inr (Or.inl rfl))))
      · exact (hinv_m 1 1).mul hOpen_reg (hp1G_m1_nonang B 1 (Or.inr (Or.inr (Or.inr rfl))))
      · exact (hinv_m 1 2).mul_of_flat_succ_and_zero_hor hOpen_reg
          (fun z hz hz1 => (hhor_inv_Γ z hz hz1).2.2.1) (hpG_m' 1 B 2)
      · exact (hinv_m 1 3).mul_of_flat_succ_and_zero_hor hOpen_reg
          (fun z hz hz1 => (hhor_inv_Γ z hz hz1).2.2.2.2.1) (hpG_m' 1 B 3)
    exact ⟨h1.congr_on hOpen_reg fun w hw => ((hΓ_1ν w hw 1 B).1).symm,
           h1.congr_on hOpen_reg fun w hw => ((hΓ_1ν w hw 1 B).2).symm⟩
  intro A B hA hB
  have hA_ne1 : A ≠ 1 := by rcases hA with rfl | rfl <;> decide
  have hB_ne1 : B ≠ 1 := by rcases hB with rfl | rfl <;> decide
  have hquad_AB_m1 : ∀ σ : Fin 4,
      IsAxialFlatUpTo V_reg (m' + 1)
        (fun w => ∑ lam : Fin 4,
          (christoffel4 G_aff w σ σ lam * christoffel4 G_aff w lam B A -
           christoffel4 G_aff w σ B lam * christoffel4 G_aff w lam σ A)) := by
    intro σ
    refine IsAxialFlatUpTo.sum univ hOpen_reg fun lam _ => ?_
    have ht1 : IsAxialFlatUpTo V_reg (m' + 1)
        (fun w => christoffel4 G_aff w σ σ lam * christoffel4 G_aff w lam B A) := by
      fin_cases lam
      · have hσ0 : IsAxialFlatUpTo V_reg (m' + 1)
            (fun w => christoffel4 G_aff w σ σ 0) := by
          fin_cases σ
          · exact hΓ_m1_tang0 0 0 0 (by decide) (by decide) (Or.inl rfl)
          · exact (hΓ_m1_10 1).1
          · exact hΓ_m1_tang0 2 2 0 (by decide) (by decide) (Or.inr rfl)
          · exact hΓ_m1_tang0 3 3 0 (by decide) (by decide) (Or.inr rfl)
        exact hσ0.mul_of_flat_succ_and_zero_hor hOpen_reg
          (fun z hz hz1 => (hhor_inv_Γ z hz hz1).2.2.2.2.2.2.1 σ |>.1) (hΓ_m' 0 B A)
      · exact ((hΓ_m1_non0_ang 1 B A (by decide) hB_ne1 hA_ne1).mul_of_flat_succ_and_zero_hor
          hOpen_reg
          (fun z hz hz1 => (hhor_inv_Γ z hz hz1).2.2.2.2.2.2.2 A B hA hB |>.2.2)
          (hΓ_m' σ σ 1)).congr_on hOpen_reg fun w _ => mul_comm _ _
      · have hσ2 : IsAxialFlatUpTo V_reg (m' + 1)
            (fun w => christoffel4 G_aff w σ σ 2) := by
          fin_cases σ
          · exact hΓ_m1_tang0 0 0 2 (by decide) (by decide) (Or.inl rfl)
          · exact (hΓ_m1_11B 2 (Or.inl rfl)).1
          · exact hΓ_m1_non0_ang 2 2 2 (by decide) (by decide) (by decide)
          · exact hΓ_m1_non0_ang 3 3 2 (by decide) (by decide) (by decide)
        exact hσ2.mul hOpen_reg (hΓ_m1_non0_ang 2 B A (by decide) hB_ne1 hA_ne1)
      · have hσ3 : IsAxialFlatUpTo V_reg (m' + 1)
            (fun w => christoffel4 G_aff w σ σ 3) := by
          fin_cases σ
          · exact hΓ_m1_tang0 0 0 3 (by decide) (by decide) (Or.inl rfl)
          · exact (hΓ_m1_11B 3 (Or.inr rfl)).1
          · exact hΓ_m1_non0_ang 2 2 3 (by decide) (by decide) (by decide)
          · exact hΓ_m1_non0_ang 3 3 3 (by decide) (by decide) (by decide)
        exact hσ3.mul hOpen_reg (hΓ_m1_non0_ang 3 B A (by decide) hB_ne1 hA_ne1)
    have ht2 : IsAxialFlatUpTo V_reg (m' + 1)
        (fun w => christoffel4 G_aff w σ B lam * christoffel4 G_aff w lam σ A) := by
      have hσ : σ = 0 ∨ σ = 1 ∨ σ = 2 ∨ σ = 3 := by fin_cases σ <;> simp
      have hlam : lam = 0 ∨ lam = 1 ∨ lam = 2 ∨ lam = 3 := by fin_cases lam <;> simp
      rcases hσ with rfl | rfl | rfl | rfl <;> rcases hlam with rfl | rfl | rfl | rfl
      · exact (hΓ_m1_tang0 0 B 0 hB_ne1 (by decide) (Or.inr rfl)).mul hOpen_reg
          (hΓ_m1_tang0 0 0 A (by decide) hA_ne1 (Or.inl rfl))
      · exact (hΓ_m1_01ν B).2.mul hOpen_reg
          (hΓ_m1_tang0 1 0 A (by decide) hA_ne1 (Or.inl rfl))
      · exact ((hΓ_m1_tang0 2 0 A (by decide) hA_ne1 (Or.inl rfl)).mul_of_flat_succ_and_zero_hor
          hOpen_reg
          (fun z hz hz1 => (hhor_inv_Γ z hz hz1).2.2.2.2.2.2.2 A 2 hA (Or.inl rfl) |>.1)
          (hΓ_m' 0 B 2)).congr_on hOpen_reg fun w _ => mul_comm _ _
      · exact ((hΓ_m1_tang0 3 0 A (by decide) hA_ne1 (Or.inl rfl)).mul_of_flat_succ_and_zero_hor
          hOpen_reg
          (fun z hz hz1 => (hhor_inv_Γ z hz hz1).2.2.2.2.2.2.2 A 3 hA (Or.inr rfl) |>.1)
          (hΓ_m' 0 B 3)).congr_on hOpen_reg fun w _ => mul_comm _ _
      · exact (hΓ_m1_tang0 1 B 0 hB_ne1 (by decide) (Or.inr rfl)).mul hOpen_reg
          (hΓ_m1_01ν A).1
      · exact (hΓ_m1_11B B hB).2.mul hOpen_reg (hΓ_m1_11B A hA).1
      · exact (hΓ_m1_non0_ang 1 B 2 (by decide) hB_ne1 (by decide)).mul_of_flat_succ_and_zero_hor
          hOpen_reg
          (fun z hz hz1 => (hhor_inv_Γ z hz hz1).2.2.2.2.2.2.2 2 B (Or.inl rfl) hB |>.2.2)
          (hΓ_m' 2 1 A)
      · exact (hΓ_m1_non0_ang 1 B 3 (by decide) hB_ne1 (by decide)).mul_of_flat_succ_and_zero_hor
          hOpen_reg
          (fun z hz hz1 => (hhor_inv_Γ z hz hz1).2.2.2.2.2.2.2 3 B (Or.inr rfl) hB |>.2.2)
          (hΓ_m' 3 1 A)
      · exact (hΓ_m1_tang0 2 B 0 hB_ne1 (by decide) (Or.inr rfl)).mul_of_flat_succ_and_zero_hor
          hOpen_reg
          (fun z hz hz1 => (hhor_inv_Γ z hz hz1).2.2.2.2.2.2.2 B 2 hB (Or.inl rfl) |>.2.1)
          (hΓ_m' 0 2 A)
      · exact ((hΓ_m1_non0_ang 1 2 A (by decide) (by decide) hA_ne1).mul_of_flat_succ_and_zero_hor
          hOpen_reg
          (fun z hz hz1 => (hhor_inv_Γ z hz hz1).2.2.2.2.2.2.2 A 2 hA (Or.inl rfl) |>.2.2)
          (hΓ_m' 2 B 1)).congr_on hOpen_reg fun w _ => mul_comm _ _
      · exact (hΓ_m1_non0_ang 2 B 2 (by decide) hB_ne1 (by decide)).mul hOpen_reg
          (hΓ_m1_non0_ang 2 2 A (by decide) (by decide) hA_ne1)
      · exact (hΓ_m1_non0_ang 2 B 3 (by decide) hB_ne1 (by decide)).mul hOpen_reg
          (hΓ_m1_non0_ang 3 2 A (by decide) (by decide) hA_ne1)
      · exact (hΓ_m1_tang0 3 B 0 hB_ne1 (by decide) (Or.inr rfl)).mul_of_flat_succ_and_zero_hor
          hOpen_reg
          (fun z hz hz1 => (hhor_inv_Γ z hz hz1).2.2.2.2.2.2.2 B 3 hB (Or.inr rfl) |>.2.1)
          (hΓ_m' 0 3 A)
      · exact ((hΓ_m1_non0_ang 1 3 A (by decide) (by decide) hA_ne1).mul_of_flat_succ_and_zero_hor
          hOpen_reg
          (fun z hz hz1 => (hhor_inv_Γ z hz hz1).2.2.2.2.2.2.2 A 3 hA (Or.inr rfl) |>.2.2)
          (hΓ_m' 3 B 1)).congr_on hOpen_reg fun w _ => mul_comm _ _
      · exact (hΓ_m1_non0_ang 3 B 2 (by decide) hB_ne1 (by decide)).mul hOpen_reg
          (hΓ_m1_non0_ang 2 3 A (by decide) (by decide) hA_ne1)
      · exact (hΓ_m1_non0_ang 3 B 3 (by decide) hB_ne1 (by decide)).mul hOpen_reg
          (hΓ_m1_non0_ang 3 3 A (by decide) (by decide) hA_ne1)
    exact ht1.sub hOpen_reg ht2
  have hp1_Γ1BA_rem : IsAxialFlatUpTo V_reg (m' + 1)
      (fun w => pderiv4 1 (fun u => christoffel4 G_aff u 1 B A) w +
        (1 / 2 : ℝ) * pderiv4 0 (pderiv4 1 (fun x => G_aff x B A)) w) := by
    let S_reg : Vec4 → ℝ := fun w =>
      (1 / 2 : ℝ) *
        ((pderiv4 B (fun z => G_aff z A 0) w + pderiv4 A (fun z => G_aff z B 0) w) +
         (G_aff w)⁻¹ 1 2 *
           (pderiv4 B (fun z => G_aff z A 2) w + pderiv4 A (fun z => G_aff z B 2) w -
            pderiv4 2 (fun z => G_aff z B A) w) +
         (G_aff w)⁻¹ 1 3 *
           (pderiv4 B (fun z => G_aff z A 3) w + pderiv4 A (fun z => G_aff z B 3) w -
            pderiv4 3 (fun z => G_aff z B A) w))
    have hS_m2 : IsAxialFlatUpTo V_reg (m' + 2) S_reg :=
      (((((hG_m2_nonang A 0 (Or.inr (Or.inr (Or.inl rfl)))).pderiv_tangential hOpen_reg hB_ne1).add hOpen_reg
          ((hG_m2_nonang B 0 (Or.inr (Or.inr (Or.inl rfl)))).pderiv_tangential hOpen_reg hA_ne1)).add hOpen_reg
        ((hinv1C_m2 2 (Or.inl rfl)).mul_of_flat_succ_and_zero_hor hOpen_reg
          (fun z hz hz1 => (hhor_inv_Γ z hz hz1).2.2.1)
          (((hpG_m1_tang B A 2 hB_ne1).add hOpen_reg (hpG_m1_tang A B 2 hA_ne1)).sub hOpen_reg
            (hpG_m1_tang 2 B A (by decide))))).add hOpen_reg
        ((hinv1C_m2 3 (Or.inr rfl)).mul_of_flat_succ_and_zero_hor hOpen_reg
          (fun z hz hz1 => (hhor_inv_Γ z hz hz1).2.2.2.2.1)
          (((hpG_m1_tang B A 3 hB_ne1).add hOpen_reg (hpG_m1_tang A B 3 hA_ne1)).sub hOpen_reg
            (hpG_m1_tang 3 B A (by decide))))).const_mul hOpen_reg (1 / 2 : ℝ)
    have hG11_term : IsAxialFlatUpTo V_reg (m' + 1)
        (fun w => pderiv4 1 (fun u => (G_aff u)⁻¹ 1 1) w *
            pderiv4 1 (fun x => G_aff x B A) w +
          (G_aff w)⁻¹ 1 1 * pderiv4 1 (pderiv4 1 (fun x => G_aff x B A)) w) :=
      ((hinv11_m2.pderiv_one hOpen_reg).mul_of_flat_succ_and_zero_hor hOpen_reg
          (fun z hz hz1 => (hhor_inv_Γ z hz hz1).2.1) (hpG_m' 1 B A)).add hOpen_reg
        ((hinv_m 1 1).mul_second_deriv_of_double_zero_hor hOpen_reg
          (Nat.succ_le_succ (Nat.zero_le m'))
          (fun z hz hz1 => (hhor_inv_Γ z hz hz1).1)
          (fun z hz hz1 => (hhor_inv_Γ z hz hz1).2.1)
          (ih B A))
    have hcomb : IsAxialFlatUpTo V_reg (m' + 1)
        (fun w => pderiv4 1 S_reg w -
          (1 / 2 : ℝ) * (pderiv4 1 (fun u => (G_aff u)⁻¹ 1 1) w *
              pderiv4 1 (fun x => G_aff x B A) w +
            (G_aff w)⁻¹ 1 1 * pderiv4 1 (pderiv4 1 (fun x => G_aff x B A)) w)) :=
      (hS_m2.pderiv_one hOpen_reg).sub hOpen_reg (hG11_term.const_mul hOpen_reg (1 / 2 : ℝ))
    refine hcomb.congr_on hOpen_reg fun w hw => ?_
    dsimp only
    let fp0 : Vec4 → ℝ := pderiv4 0 (fun x => G_aff x B A)
    let fp1 : Vec4 → ℝ := pderiv4 1 (fun x => G_aff x B A)
    let fg11 : Vec4 → ℝ := fun u => (G_aff u)⁻¹ 1 1
    let fcm0 : Vec4 → ℝ := fun u => (1 / 2 : ℝ) * fp0 u
    let fcm1 : Vec4 → ℝ := fun u => (1 / 2 : ℝ) * (fg11 u * fp1 u)
    have hev_Γ1BA : (fun u => christoffel4 G_aff u 1 B A) =ᶠ[𝓝 w]
        ((S_reg - fcm0) - fcm1) := by
      filter_upwards [hOpen_reg.mem_nhds hw] with u hu
      change christoffel4 G_aff u 1 B A = S_reg u - fcm0 u - fcm1 u
      unfold christoffel4 Coordinate.christoffel
      have hg10 : (G_aff u)⁻¹ 1 0 = 1 := by rw [hinv_eq u hu]; simp [boostedGncInvMat4]
      have hp_A1 : pderiv4 B (fun z => G_aff z A 1) u = 0 := by
        have hc : ∃ c : ℝ, ∀ x ∈ affineGncBox4 r_aff0, G_aff x A 1 = c := by
          rcases hA with rfl | rfl
          · exact ⟨0, fun x hx => (hG_gauge x hx).2.2.2.2.1⟩
          · exact ⟨0, fun x hx => (hG_gauge x hx).2.2.2.2.2.2⟩
        rcases hc with ⟨c, hc⟩
        have hev : (fun z => G_aff z A 1) =ᶠ[𝓝 u] fun _ => c := by
          filter_upwards [(isOpen_affineGncBox4 r_aff0).mem_nhds hu.1] with x hx using hc x hx
        unfold pderiv4; rw [hev.fderiv_eq]; simp
      have hp_B1 : pderiv4 A (fun z => G_aff z B 1) u = 0 := by
        have hc : ∃ c : ℝ, ∀ x ∈ affineGncBox4 r_aff0, G_aff x B 1 = c := by
          rcases hB with rfl | rfl
          · exact ⟨0, fun x hx => (hG_gauge x hx).2.2.2.2.1⟩
          · exact ⟨0, fun x hx => (hG_gauge x hx).2.2.2.2.2.2⟩
        rcases hc with ⟨c, hc⟩
        have hev : (fun z => G_aff z B 1) =ᶠ[𝓝 u] fun _ => c := by
          filter_upwards [(isOpen_affineGncBox4 r_aff0).mem_nhds hu.1] with x hx using hc x hx
        unfold pderiv4; rw [hev.fderiv_eq]; simp
      simp only [Fin.sum_univ_four, hg10, hp_A1, hp_B1]
      dsimp only [S_reg, fcm0, fcm1, fp0, fp1, fg11]; ring
    have hp1_eq : pderiv4 1 (fun u => christoffel4 G_aff u 1 B A) w =
        pderiv4 1 ((S_reg - fcm0) - fcm1) w := by
      change fderiv ℝ (fun u => christoffel4 G_aff u 1 B A) w (basisVec4 1) =
        fderiv ℝ ((S_reg - fcm0) - fcm1) w (basisVec4 1)
      rw [hev_Γ1BA.fderiv_eq]
    have hd_S : DifferentiableAt ℝ S_reg w :=
      (hS_m2.1.contDiffAt (hOpen_reg.mem_nhds hw)).differentiableAt (by simp)
    have hd_p0 : DifferentiableAt ℝ fp0 w :=
      ((contDiffOn_pderiv4_of_isOpen hOpen_reg ((hG_sm B A).mono hV_sub) 0).contDiffAt
        (hOpen_reg.mem_nhds hw)).differentiableAt (by simp)
    have hd_g11 : DifferentiableAt ℝ fg11 w :=
      (((hinv_m 1 1).1).contDiffAt (hOpen_reg.mem_nhds hw)).differentiableAt (by simp)
    have hd_p1 : DifferentiableAt ℝ fp1 w :=
      ((contDiffOn_pderiv4_of_isOpen hOpen_reg ((hG_sm B A).mono hV_sub) 1).contDiffAt
        (hOpen_reg.mem_nhds hw)).differentiableAt (by simp)
    have hd_cm0 : DifferentiableAt ℝ fcm0 w := (differentiableAt_const (1 / 2 : ℝ)).fun_mul hd_p0
    have hd_cm1 : DifferentiableAt ℝ fcm1 w :=
      (differentiableAt_const (1 / 2 : ℝ)).fun_mul (hd_g11.fun_mul hd_p1)
    have hp1_expand :
        pderiv4 1 ((S_reg - fcm0) - fcm1) w =
        pderiv4 1 S_reg w - (1 / 2 : ℝ) * pderiv4 1 (pderiv4 0 (fun x => G_aff x B A)) w -
        (1 / 2 : ℝ) * (pderiv4 1 (fun u => (G_aff u)⁻¹ 1 1) w *
            pderiv4 1 (fun x => G_aff x B A) w +
          (G_aff w)⁻¹ 1 1 * pderiv4 1 (pderiv4 1 (fun x => G_aff x B A)) w) := by
      have hfd : fderiv ℝ ((S_reg - fcm0) - fcm1) w =
          (fderiv ℝ S_reg w - fderiv ℝ fcm0 w) - fderiv ℝ fcm1 w := by
        rw [fderiv_sub (hd_S.sub hd_cm0) hd_cm1, fderiv_sub hd_S hd_cm0]
      change fderiv ℝ ((S_reg - fcm0) - fcm1) w (basisVec4 1) = _
      rw [hfd]
      change (pderiv4 1 S_reg w - pderiv4 1 fcm0 w) - pderiv4 1 fcm1 w = _
      dsimp only [fcm0, fcm1, fp0, fp1, fg11]
      rw [pderiv4_const_mul (1 / 2 : ℝ) hd_p0 1,
          pderiv4_const_mul (1 / 2 : ℝ) (hd_g11.fun_mul hd_p1) 1,
          pderiv4_mul hd_g11 hd_p1 1]
    have hcomm01 : pderiv4 1 (pderiv4 0 (fun x => G_aff x B A)) w =
        pderiv4 0 (pderiv4 1 (fun x => G_aff x B A)) w :=
      pderiv4_comm_of_contDiffOn hOpen_reg ((hG_sm B A).mono hV_sub) hw 1 0
    rw [hp1_eq, hp1_expand, hcomm01]
    ring
  have hp01_BA : IsAxialFlatUpTo V_reg (m' + 1)
      (pderiv4 0 (pderiv4 1 (fun x => G_aff x B A))) := by
    have hrem_AB : IsAxialFlatUpTo V_reg (m' + 1)
        (fun w =>
          (-pderiv4 B (fun u => christoffel4 G_aff u 0 0 A) w +
           ∑ lam : Fin 4,
            (christoffel4 G_aff w 0 0 lam * christoffel4 G_aff w lam B A -
             christoffel4 G_aff w 0 B lam * christoffel4 G_aff w lam 0 A)) +
          ((pderiv4 1 (fun u => christoffel4 G_aff u 1 B A) w +
            (1 / 2 : ℝ) * pderiv4 0 (pderiv4 1 (fun x => G_aff x B A)) w) -
           pderiv4 B (fun u => christoffel4 G_aff u 1 1 A) w +
           ∑ lam : Fin 4,
            (christoffel4 G_aff w 1 1 lam * christoffel4 G_aff w lam B A -
             christoffel4 G_aff w 1 B lam * christoffel4 G_aff w lam 1 A)) +
          (pderiv4 2 (fun u => christoffel4 G_aff u 2 B A) w -
           pderiv4 B (fun u => christoffel4 G_aff u 2 2 A) w +
           ∑ lam : Fin 4,
            (christoffel4 G_aff w 2 2 lam * christoffel4 G_aff w lam B A -
             christoffel4 G_aff w 2 B lam * christoffel4 G_aff w lam 2 A)) +
          (pderiv4 3 (fun u => christoffel4 G_aff u 3 B A) w -
           pderiv4 B (fun u => christoffel4 G_aff u 3 3 A) w +
           ∑ lam : Fin 4,
            (christoffel4 G_aff w 3 3 lam * christoffel4 G_aff w lam B A -
             christoffel4 G_aff w 3 B lam * christoffel4 G_aff w lam 3 A))) :=
      (((((((hΓ_m1_tang0 0 0 A (by decide) hA_ne1 (Or.inl rfl)).pderiv_tangential
            hOpen_reg hB_ne1).neg hOpen_reg).add hOpen_reg
          (hquad_AB_m1 0)).add hOpen_reg
        ((hp1_Γ1BA_rem.sub hOpen_reg
          (((hΓ_m1_11B A hA).1).pderiv_tangential hOpen_reg hB_ne1)).add hOpen_reg
          (hquad_AB_m1 1))).add hOpen_reg
        ((((hΓ_m1_non0_ang 2 B A (by decide) hB_ne1 hA_ne1).pderiv_tangential
            hOpen_reg (by decide)).sub hOpen_reg
          ((hΓ_m1_non0_ang 2 2 A (by decide) (by decide) hA_ne1).pderiv_tangential
            hOpen_reg hB_ne1)).add hOpen_reg
          (hquad_AB_m1 2))).add hOpen_reg
        ((((hΓ_m1_non0_ang 3 B A (by decide) hB_ne1 hA_ne1).pderiv_tangential
            hOpen_reg (by decide)).sub hOpen_reg
          ((hΓ_m1_non0_ang 3 3 A (by decide) (by decide) hA_ne1).pderiv_tangential
            hOpen_reg hB_ne1)).add hOpen_reg
          (hquad_AB_m1 3)))
    refine hrem_AB.congr_on hOpen_reg fun w hw => ?_
    dsimp only
    have hr0 := hric_zero w hw A B
    unfold ricci4 Coordinate.ricci riemann4 Coordinate.riemann at hr0
    simp only [Fin.sum_univ_four] at hr0
    have hev_Γ0BA : (fun u => christoffel4 G_aff u 0 B A) =ᶠ[𝓝 w]
        fun u => -(1 / 2 : ℝ) * pderiv4 1 (fun x => G_aff x B A) u := by
      filter_upwards [hOpen_reg.mem_nhds hw] with u hu using hΓ_0 u hu B A
    have hd_p1 : DifferentiableAt ℝ (pderiv4 1 (fun x => G_aff x B A)) w :=
      ((contDiffOn_pderiv4_of_isOpen hOpen_reg ((hG_sm B A).mono hV_sub) 1).contDiffAt
        (hOpen_reg.mem_nhds hw)).differentiableAt (by simp)
    have hp0_Γ0BA : pderiv4 0 (fun u => christoffel4 G_aff u 0 B A) w =
        -(1 / 2 : ℝ) * pderiv4 0 (pderiv4 1 (fun x => G_aff x B A)) w := by
      have h1 : pderiv4 0 (fun u => christoffel4 G_aff u 0 B A) w =
          pderiv4 0 (fun u => -(1 / 2 : ℝ) * pderiv4 1 (fun x => G_aff x B A) u) w := by
        change fderiv ℝ (fun u => christoffel4 G_aff u 0 B A) w (basisVec4 0) =
          fderiv ℝ (fun u => -(1 / 2 : ℝ) * pderiv4 1 (fun x => G_aff x B A) u) w (basisVec4 0)
        rw [hev_Γ0BA.fderiv_eq]
      rw [h1, pderiv4_const_mul (-(1 / 2 : ℝ)) hd_p1 0]
    simp only [Fin.sum_univ_four]
    rw [hp0_Γ0BA] at hr0
    linarith
  exact upgrade_of_pderiv0_pderiv1_flat_and_periodic hΩ_ne hOpen_reg hV_sub hhor_mem
    (hG_sm B A) (hG_helix_entry B A) (hG_per_entry B A) (ih B A) hp01_BA

/-- **All-Order `C^∞` Transverse Axial Jet Induction on `affineGncRegSet4`**:
Given the `m = 1` base case `∀ α β : Fin 4, IsAxialFlatUpTo V_reg 1 (fun w => G_aff w α β)` on a
pure-vacuum corotating affine Gaussian null pullback metric `G_aff`, `IsAxialFlatUpTo V_reg m`
holds for **every** order `m ∈ ℕ` and all components `α, β : Fin 4`. -/
theorem affineGnc_all_order_axial_jets
    {g G_aff : Sym2Field4} {Ξ_aff : Vec4 → Vec4} {Ω : Set Vec4}
    {r_aff0 R_0_sq Ω_rot : ℝ} {P : ℝ → ℝ}
    (hVac : SatisfiesEinsteinVacuum4 g Ω)
    (hΩ_ne : Ω_rot ≠ 0)
    (hR0_pos : 0 < R_0_sq)
    (hP_pos : ∀ y ∈ Ioo (-1 : ℝ) 1, 0 < P y)
    (hΞ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Ξ_aff (affineGncBox4 r_aff0))
    (hΞ_maps : MapsTo Ξ_aff (affineGncBox4 r_aff0) Ω)
    (hG_def : G_aff = pullbackSym2_4 Ξ_aff g)
    (hG_sm : ∀ α β : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun w => G_aff w α β) (affineGncBox4 r_aff0))
    (hG_symm : ∀ w ∈ affineGncBox4 r_aff0, (G_aff w).IsSymm)
    (hG_helix : ∀ s : ℝ, ∀ w ∈ affineGncBox4 r_aff0,
      G_aff (w + helixShift4 Ω_rot s) = G_aff w)
    (hG_per : ∀ w ∈ affineGncBox4 r_aff0, G_aff (w + periodShift4) = G_aff w)
    (hG_gauge : ∀ w ∈ affineGncBox4 r_aff0,
      G_aff w 1 0 = 1 ∧ G_aff w 0 1 = 1 ∧ G_aff w 1 1 = 0 ∧
      G_aff w 1 2 = 0 ∧ G_aff w 2 1 = 0 ∧ G_aff w 1 3 = 0 ∧ G_aff w 3 1 = 0)
    (hG_hor : ∀ z ∈ affineGncBox4 r_aff0, z 1 = 0 →
      G_aff z 0 0 = 0 ∧
      pderiv4 1 (fun w => G_aff w 0 0) z = 0 ∧
      G_aff z 0 2 = 0 ∧ G_aff z 2 0 = 0 ∧
      G_aff z 0 3 = 0 ∧ G_aff z 3 0 = 0 ∧
      G_aff z 2 2 = R_0_sq / P (z 2) ∧
      G_aff z 2 3 = 0 ∧ G_aff z 3 2 = 0 ∧
      G_aff z 3 3 = R_0_sq * P (z 2) ∧
      (jacobianMat4 Ξ_aff z).det ≠ 0)
    (hbase1 : ∀ α β : Fin 4,
      IsAxialFlatUpTo (affineGncRegSet4 G_aff Ξ_aff r_aff0) 1 (fun w => G_aff w α β)) :
    ∀ m : ℕ, ∀ α β : Fin 4,
      IsAxialFlatUpTo (affineGncRegSet4 G_aff Ξ_aff r_aff0) m (fun w => G_aff w α β) := by
  let V_reg := affineGncRegSet4 G_aff Ξ_aff r_aff0
  rcases affineGnc_reg_properties hVac hR0_pos hP_pos hΞ_sm hΞ_maps hG_def hG_sm hG_symm
      hG_gauge hG_hor with
    ⟨hOpen_reg, hhor_mem, hinv_eq, hric_zero, hΓ_11, hΓ_0, hΓ_01, hΓ_1ν⟩
  rcases affineGnc_inv_and_christoffel_horizon hOpen_reg hinv_eq hΓ_0 hΓ_1ν hG_sm
      hG_gauge hG_hor with ⟨hhor_inv_Γ, hinv_flat_of⟩
  have hG_helix_entry : ∀ α β : Fin 4, ∀ s : ℝ, ∀ w ∈ affineGncBox4 r_aff0,
      G_aff (w + helixShift4 Ω_rot s) α β = G_aff w α β :=
    fun α β s w hw => congr_fun (congr_fun (hG_helix s w hw) α) β
  have hG_per_entry : ∀ α β : Fin 4, ∀ w ∈ affineGncBox4 r_aff0,
      G_aff (w + periodShift4) α β = G_aff w α β :=
    fun α β w hw => congr_fun (congr_fun (hG_per w hw) α) β
  have hG_symm_entry : ∀ α β : Fin 4, EqOn (fun w => G_aff w α β) (fun w => G_aff w β α) V_reg :=
    fun α β w hw => by
      simpa [Matrix.transpose_apply] using congr_fun (congr_fun (hG_symm w hw.1) β) α
  have hsucc_all : ∀ m' : ℕ, ∀ α β : Fin 4,
      IsAxialFlatUpTo V_reg (m' + 1) (fun w => G_aff w α β) := by
    intro m'
    induction m' with
    | zero => exact hbase1
    | succ m' ih =>
        have hinv_m : ∀ σ ρ : Fin 4, IsAxialFlatUpTo V_reg (m' + 1) (fun w => (G_aff w)⁻¹ σ ρ) :=
          hinv_flat_of (m' + 1) ih
        have hpG_m' : ∀ γ α β : Fin 4,
            IsAxialFlatUpTo V_reg m' (pderiv4 γ (fun w => G_aff w α β)) := by
          intro γ α β
          by_cases hγ : γ = 1
          · subst hγ; exact (ih α β).pderiv_one hOpen_reg
          · exact ((ih α β).pderiv_tangential hOpen_reg hγ).mono_nat (Nat.le_succ m')
        have hΓ_m' : ∀ σ μ ν : Fin 4,
            IsAxialFlatUpTo V_reg m' (fun w => christoffel4 G_aff w σ μ ν) := by
          intro σ μ ν
          unfold christoffel4 Coordinate.christoffel
          exact (IsAxialFlatUpTo.sum univ hOpen_reg fun ρ _ =>
            ((hinv_m σ ρ).mono_nat (Nat.le_succ m')).mul hOpen_reg
              (((hpG_m' μ ν ρ).add hOpen_reg (hpG_m' ν μ ρ)).sub hOpen_reg
                (hpG_m' ρ μ ν))).const_mul hOpen_reg (1 / 2 : ℝ)
        have hquad_m' : ∀ σ μ ν : Fin 4,
            IsAxialFlatUpTo V_reg m'
              (fun w => ∑ lam : Fin 4,
                (christoffel4 G_aff w σ σ lam * christoffel4 G_aff w lam ν μ -
                 christoffel4 G_aff w σ ν lam * christoffel4 G_aff w lam σ μ)) :=
          fun σ μ ν => IsAxialFlatUpTo.sum univ hOpen_reg fun lam _ =>
            ((hΓ_m' σ σ lam).mul hOpen_reg (hΓ_m' lam ν μ)).sub hOpen_reg
              ((hΓ_m' σ ν lam).mul hOpen_reg (hΓ_m' lam σ μ))
        have hstep1 := affineGnc_axial_jet_step1 hOpen_reg hinv_eq hric_zero hΓ_1ν hG_sm
          hG_helix_entry hG_gauge
          (fun z hz hz1 => (hhor_inv_Γ z hz hz1).2.2.1)
          (fun z hz hz1 => (hhor_inv_Γ z hz hz1).2.2.2.2.1)
          ih hinv_m hpG_m' hΓ_m' hquad_m'
        have hstep1_0B : ∀ B : Fin 4, (B = 2 ∨ B = 3) →
            IsAxialFlatUpTo V_reg (m' + 2) (fun w => G_aff w 0 B) :=
          fun B hB => (hstep1 B hB).congr_on hOpen_reg (hG_symm_entry B 0)
        have hstep2 := affineGnc_axial_jet_step2 hOpen_reg hinv_eq hric_zero hΓ_0 hG_sm
          hG_helix_entry hG_gauge ih hinv_m hΓ_m' hquad_m' hstep1
        have hG_m2_nonang : ∀ α β : Fin 4, (α = 0 ∨ α = 1 ∨ β = 0 ∨ β = 1) →
            IsAxialFlatUpTo V_reg (m' + 2) (fun w => G_aff w α β) := by
          intro α β hcase
          fin_cases α <;> fin_cases β
          · exact hstep2
          · exact (isAxialFlatUpTo_const hOpen_reg (m' + 2) 1).congr_on hOpen_reg
              fun w hw => ((hG_gauge w hw.1).2.1).symm
          · exact hstep1_0B 2 (Or.inl rfl)
          · exact hstep1_0B 3 (Or.inr rfl)
          · exact (isAxialFlatUpTo_const hOpen_reg (m' + 2) 1).congr_on hOpen_reg
              fun w hw => ((hG_gauge w hw.1).1).symm
          · exact (isAxialFlatUpTo_const hOpen_reg (m' + 2) 0).congr_on hOpen_reg
              fun w hw => ((hG_gauge w hw.1).2.2.1).symm
          · exact (isAxialFlatUpTo_const hOpen_reg (m' + 2) 0).congr_on hOpen_reg
              fun w hw => ((hG_gauge w hw.1).2.2.2.1).symm
          · exact (isAxialFlatUpTo_const hOpen_reg (m' + 2) 0).congr_on hOpen_reg
              fun w hw => ((hG_gauge w hw.1).2.2.2.2.2.1).symm
          · exact hstep1 2 (Or.inl rfl)
          · exact (isAxialFlatUpTo_const hOpen_reg (m' + 2) 0).congr_on hOpen_reg
              fun w hw => ((hG_gauge w hw.1).2.2.2.2.1).symm
          · exfalso; rcases hcase with h | h | h | h <;> revert h <;> decide
          · exfalso; rcases hcase with h | h | h | h <;> revert h <;> decide
          · exact hstep1 3 (Or.inr rfl)
          · exact (isAxialFlatUpTo_const hOpen_reg (m' + 2) 0).congr_on hOpen_reg
              fun w hw => ((hG_gauge w hw.1).2.2.2.2.2.2).symm
          · exfalso; rcases hcase with h | h | h | h <;> revert h <;> decide
          · exfalso; rcases hcase with h | h | h | h <;> revert h <;> decide
        have hstep3 := affineGnc_axial_jet_step3 hΩ_ne hOpen_reg hhor_mem hinv_eq hric_zero
          hΓ_11 hΓ_0 hΓ_01 hΓ_1ν hG_sm hG_helix_entry hG_per_entry hG_gauge hG_hor hhor_inv_Γ
          ih hinv_m hpG_m' hΓ_m' hstep1_0B hstep2 hG_m2_nonang
        intro α β
        fin_cases α <;> fin_cases β
        · exact hG_m2_nonang 0 0 (Or.inl rfl)
        · exact hG_m2_nonang 0 1 (Or.inl rfl)
        · exact hG_m2_nonang 0 2 (Or.inl rfl)
        · exact hG_m2_nonang 0 3 (Or.inl rfl)
        · exact hG_m2_nonang 1 0 (Or.inr (Or.inl rfl))
        · exact hG_m2_nonang 1 1 (Or.inr (Or.inl rfl))
        · exact hG_m2_nonang 1 2 (Or.inr (Or.inl rfl))
        · exact hG_m2_nonang 1 3 (Or.inr (Or.inl rfl))
        · exact hG_m2_nonang 2 0 (Or.inr (Or.inr (Or.inl rfl)))
        · exact hG_m2_nonang 2 1 (Or.inr (Or.inr (Or.inr rfl)))
        · exact hstep3 2 2 (Or.inl rfl) (Or.inl rfl)
        · exact hstep3 3 2 (Or.inr rfl) (Or.inl rfl)
        · exact hG_m2_nonang 3 0 (Or.inr (Or.inr (Or.inl rfl)))
        · exact hG_m2_nonang 3 1 (Or.inr (Or.inr (Or.inr rfl)))
        · exact hstep3 2 3 (Or.inl rfl) (Or.inr rfl)
        · exact hstep3 3 3 (Or.inr rfl) (Or.inr rfl)
  intro m α β
  cases m with
  | zero => exact (hbase1 α β).mono_nat (Nat.zero_le 1)
  | succ m' => exact hsucc_all m' α β

/-! ### Part 3B: `m = 1` Base-Case Ricci Evaluation, Pole Continuity of `h_y`, and NHEK Calibration -/

/-- Base-case `m = 0` axial flatness for all `(α, β)` and `m = 1` axial flatness for all non-angular
entries (`α ∈ {0, 1}` or `β ∈ {0, 1}`), established from `ricci4 G_aff z 0 A = 0` (`A ∈ {2, 3}`)
at `{z ∈ V_reg | z 1 = 0}`. -/
private lemma affineGnc_base0_and_step0A_axial_jets
    {g G_aff : Sym2Field4} {Ξ_aff : Vec4 → Vec4} {Ω : Set Vec4}
    {r_aff0 R_0_sq Ω_rot : ℝ} {P : ℝ → ℝ}
    (hVac : SatisfiesEinsteinVacuum4 g Ω)
    (hΩ_ne : Ω_rot ≠ 0)
    (hR0_pos : 0 < R_0_sq)
    (hP_pos : ∀ y ∈ Ioo (-1 : ℝ) 1, 0 < P y)
    (hΞ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Ξ_aff (affineGncBox4 r_aff0))
    (hΞ_maps : MapsTo Ξ_aff (affineGncBox4 r_aff0) Ω)
    (hG_def : G_aff = pullbackSym2_4 Ξ_aff g)
    (hG_sm : ∀ α β : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun w => G_aff w α β) (affineGncBox4 r_aff0))
    (hG_symm : ∀ w ∈ affineGncBox4 r_aff0, (G_aff w).IsSymm)
    (hG_helix : ∀ s : ℝ, ∀ w ∈ affineGncBox4 r_aff0,
      G_aff (w + helixShift4 Ω_rot s) = G_aff w)
    (hG_gauge : ∀ w ∈ affineGncBox4 r_aff0,
      G_aff w 1 0 = 1 ∧ G_aff w 0 1 = 1 ∧ G_aff w 1 1 = 0 ∧
      G_aff w 1 2 = 0 ∧ G_aff w 2 1 = 0 ∧ G_aff w 1 3 = 0 ∧ G_aff w 3 1 = 0)
    (hG_hor : ∀ z ∈ affineGncBox4 r_aff0, z 1 = 0 →
      G_aff z 0 0 = 0 ∧
      pderiv4 1 (fun w => G_aff w 0 0) z = 0 ∧
      G_aff z 0 2 = 0 ∧ G_aff z 2 0 = 0 ∧
      G_aff z 0 3 = 0 ∧ G_aff z 3 0 = 0 ∧
      G_aff z 2 2 = R_0_sq / P (z 2) ∧
      G_aff z 2 3 = 0 ∧ G_aff z 3 2 = 0 ∧
      G_aff z 3 3 = R_0_sq * P (z 2) ∧
      (jacobianMat4 Ξ_aff z).det ≠ 0) :
    let V_reg := affineGncRegSet4 G_aff Ξ_aff r_aff0
    (∀ α β : Fin 4, IsAxialFlatUpTo V_reg 0 (fun w => G_aff w α β)) ∧
    (∀ α β : Fin 4, (α = 0 ∨ α = 1 ∨ β = 0 ∨ β = 1) →
      IsAxialFlatUpTo V_reg 1 (fun w => G_aff w α β)) := by
  intro V_reg
  have hV_sub : V_reg ⊆ affineGncBox4 r_aff0 := fun _ hw => hw.1
  have hOpen_box : IsOpen (affineGncBox4 r_aff0) := isOpen_affineGncBox4 r_aff0
  rcases affineGnc_reg_properties hVac hR0_pos hP_pos hΞ_sm hΞ_maps hG_def hG_sm hG_symm
      hG_gauge hG_hor with
    ⟨hOpen_reg, _, hinv_eq, hric_zero, _, hΓ_0, hΓ_01, hΓ_1ν⟩
  rcases affineGnc_inv_and_christoffel_horizon hOpen_reg hinv_eq hΓ_0 hΓ_1ν hG_sm
      hG_gauge hG_hor with ⟨hhor_inv_Γ, hinv_flat_of⟩
  have hG_helix_entry : ∀ α β : Fin 4, ∀ s : ℝ, ∀ w ∈ affineGncBox4 r_aff0,
      G_aff (w + helixShift4 Ω_rot s) α β = G_aff w α β :=
    fun α β s w hw => congr_fun (congr_fun (hG_helix s w hw) α) β
  have hG_symm_entry : ∀ α β : Fin 4, EqOn (fun w => G_aff w α β) (fun w => G_aff w β α) V_reg :=
    fun α β w hw => by
      simpa [Matrix.transpose_apply] using congr_fun (congr_fun (hG_symm w hw.1) β) α
  -- Step 1: m = 0 base case for all (α, β)
  have hbase0 : ∀ α β : Fin 4, IsAxialFlatUpTo V_reg 0 (fun w => G_aff w α β) := by
    intro α β
    refine isAxialFlatUpTo_of_helix_and_pderiv4_three hOpen_reg hV_sub
      (hG_sm α β) (hG_helix_entry α β) ?_
    intro k hk z hz hz1
    have hk0 : k = 0 := Nat.le_zero.mp hk
    subst hk0
    change pderiv4 3 (fun w => G_aff w α β) z = 0
    let γ3 : ℝ → Vec4 := fun t => z + (t - z 3) • basisVec4 3
    have hγ3_d : HasDerivAt γ3 (basisVec4 3) (z 3) := by
      have h1 : HasDerivAt (fun t : ℝ => t - z 3) 1 (z 3) := by
        simpa using (hasDerivAt_id (z 3)).sub_const (z 3)
      have h2 := h1.smul_const (basisVec4 3)
      rw [one_smul] at h2
      simpa [γ3] using h2.const_add z
    have hd_g : DifferentiableAt ℝ (fun w => G_aff w α β) z :=
      ((hG_sm α β).contDiffAt (hOpen_box.mem_nhds hz.1)).differentiableAt (by simp)
    have hγ_at : γ3 (z 3) = z := by simp [γ3]
    have hd_g' : DifferentiableAt ℝ (fun w => G_aff w α β) (γ3 (z 3)) := by rwa [hγ_at]
    have hc1 : HasDerivAt ((fun w => G_aff w α β) ∘ γ3)
        (pderiv4 3 (fun w => G_aff w α β) z) (z 3) := by
      have h1 := hd_g'.hasFDerivAt.comp_hasDerivAt (z 3) hγ3_d
      rwa [hγ_at] at h1
    have hconst : ((fun w => G_aff w α β) ∘ γ3) = fun _ : ℝ => G_aff z α β := by
      ext t
      change G_aff (γ3 t) α β = G_aff z α β
      have ht_box : γ3 t ∈ affineGncBox4 r_aff0 := by
        refine ⟨?_, ?_⟩
        · simpa [γ3, basisVec4, EuclideanSpace.single] using hz.1.1
        · simpa [γ3, basisVec4, EuclideanSpace.single] using hz.1.2
      have ht1 : (γ3 t) 1 = 0 := by simp [γ3, hz1, basisVec4, EuclideanSpace.single]
      have ht2 : (γ3 t) 2 = z 2 := by simp [γ3, basisVec4, EuclideanSpace.single]
      have hh_t := hG_hor (γ3 t) ht_box ht1
      have hh_z := hG_hor z hz.1 hz1
      have hgg_t := hG_gauge (γ3 t) ht_box
      have hgg_z := hG_gauge z hz.1
      have hα_c : α = 0 ∨ α = 1 ∨ α = 2 ∨ α = 3 := by fin_cases α <;> simp
      have hβ_c : β = 0 ∨ β = 1 ∨ β = 2 ∨ β = 3 := by fin_cases β <;> simp
      rcases hα_c with rfl | rfl | rfl | rfl <;>
        rcases hβ_c with rfl | rfl | rfl | rfl
      · rw [hh_t.1, hh_z.1]
      · rw [hgg_t.2.1, hgg_z.2.1]
      · rw [hh_t.2.2.1, hh_z.2.2.1]
      · rw [hh_t.2.2.2.2.1, hh_z.2.2.2.2.1]
      · rw [hgg_t.1, hgg_z.1]
      · rw [hgg_t.2.2.1, hgg_z.2.2.1]
      · rw [hgg_t.2.2.2.1, hgg_z.2.2.2.1]
      · rw [hgg_t.2.2.2.2.2.1, hgg_z.2.2.2.2.2.1]
      · rw [hh_t.2.2.2.1, hh_z.2.2.2.1]
      · rw [hgg_t.2.2.2.2.1, hgg_z.2.2.2.2.1]
      · rw [hh_t.2.2.2.2.2.2.1, hh_z.2.2.2.2.2.2.1, ht2]
      · rw [hh_t.2.2.2.2.2.2.2.1, hh_z.2.2.2.2.2.2.2.1]
      · rw [hh_t.2.2.2.2.2.1, hh_z.2.2.2.2.2.1]
      · rw [hgg_t.2.2.2.2.2.2, hgg_z.2.2.2.2.2.2]
      · rw [hh_t.2.2.2.2.2.2.2.2.1, hh_z.2.2.2.2.2.2.2.2.1]
      · rw [hh_t.2.2.2.2.2.2.2.2.2.1, hh_z.2.2.2.2.2.2.2.2.2.1, ht2]
    exact hc1.unique (by rw [hconst]; exact hasDerivAt_const (z 3) (G_aff z α β))
  have hinv_0 := hinv_flat_of 0 hbase0
  have hΓ_sm : ∀ σ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun w => christoffel4 G_aff w σ μ ν) V_reg := by
    intro σ μ ν
    unfold christoffel4 Coordinate.christoffel
    exact contDiffOn_const.mul (ContDiffOn.sum fun ρ _ =>
      (hinv_0 σ ρ).1.mul
        (((contDiffOn_pderiv4_of_isOpen hOpen_reg ((hG_sm ν ρ).mono hV_sub) μ).add
          (contDiffOn_pderiv4_of_isOpen hOpen_reg ((hG_sm μ ρ).mono hV_sub) ν)).sub
          (contDiffOn_pderiv4_of_isOpen hOpen_reg ((hG_sm μ ν).mono hV_sub) ρ)))
  -- Step 2: m = 1 for (0, 0) directly from ∂_1 G_{00}|_{z 1 = 0} = 0
  have h00_1 : IsAxialFlatUpTo V_reg 1 (fun w => G_aff w 0 0) := by
    refine upgrade_isAxialFlatUpTo_succ_of_helix hOpen_reg hV_sub
      (hG_sm 0 0) (hG_helix_entry 0 0) (hbase0 0 0) ?_
    intro z hz hz1
    change pderiv4 1 (pderiv4 3 (fun w => G_aff w 0 0)) z = 0
    rw [pderiv4_comm_of_contDiffOn hOpen_reg ((hG_sm 0 0).mono hV_sub) hz 1 3]
    exact pderiv4_tangential_zero_of_hor_zero hOpen_reg
      (contDiffOn_pderiv4_of_isOpen hOpen_reg ((hG_sm 0 0).mono hV_sub) 1)
      (fun w hw hw1 => (hG_hor w hw.1 hw1).2.1) (by decide) hz hz1
  -- Step 3: m = 1 for (A, 0) and (0, A) (A ∈ {2, 3}) from ricci4 G_aff z 0 A = 0 at z 1 = 0
  have hA0_1 : ∀ A : Fin 4, (A = 2 ∨ A = 3) →
      IsAxialFlatUpTo V_reg 1 (fun w => G_aff w A 0) := by
    intro A hA
    have hA_ne1 : A ≠ 1 := by rcases hA with rfl | rfl <;> decide
    refine upgrade_isAxialFlatUpTo_succ_of_helix hOpen_reg hV_sub
      (hG_sm A 0) (hG_helix_entry A 0) (hbase0 A 0) ?_
    intro z hz hz1
    change pderiv4 1 (pderiv4 3 (fun w => G_aff w A 0)) z = 0
    rw [pderiv4_comm_of_contDiffOn hOpen_reg ((hG_sm A 0).mono hV_sub) hz 1 3]
    have hh := hG_hor z hz.1 hz1
    have hhi := hhor_inv_Γ z hz hz1
    -- Tangential derivatives vanishing at z
    have hp_A_Γσσ0 : ∀ σ : Fin 4,
        pderiv4 A (fun w => christoffel4 G_aff w σ σ 0) z = 0 :=
      fun σ => pderiv4_tangential_zero_of_hor_zero hOpen_reg (hΓ_sm σ σ 0)
        (fun w hw hw1 => (hhor_inv_Γ w hw hw1).2.2.2.2.2.2.1 σ |>.1) hA_ne1 hz hz1
    have hp_C_ΓCA0 : ∀ C : Fin 4, (C = 2 ∨ C = 3) →
        pderiv4 C (fun w => christoffel4 G_aff w C A 0) z = 0 := by
      intro C hC
      have hC_ne1 : C ≠ 1 := by rcases hC with rfl | rfl <;> decide
      exact pderiv4_tangential_zero_of_hor_zero hOpen_reg (hΓ_sm C A 0)
        (fun w hw hw1 => (hhor_inv_Γ w hw hw1).2.2.2.2.2.2.2 A C hA hC |>.2.1) hC_ne1 hz hz1
    -- Formula for Γ^1_{A0} near z, giving both Γ^1_{A0} z = 0 and ∂_1 Γ^1_{A0} z = 0
    let T2 : Vec4 → ℝ := fun w =>
      pderiv4 A (fun u => G_aff u 0 2) w + pderiv4 0 (fun u => G_aff u A 2) w -
        pderiv4 2 (fun u => G_aff u A 0) w
    let T3 : Vec4 → ℝ := fun w =>
      pderiv4 A (fun u => G_aff u 0 3) w + pderiv4 0 (fun u => G_aff u A 3) w -
        pderiv4 3 (fun u => G_aff u A 0) w
    have hT2_z : T2 z = 0 := by
      have hp1 : pderiv4 A (fun u => G_aff u 0 2) z = 0 :=
        pderiv4_tangential_zero_of_hor_zero hOpen_box (hG_sm 0 2)
          (fun w hw hw1 => (hG_hor w hw hw1).2.2.1) hA_ne1 hz.1 hz1
      have hp2 : pderiv4 0 (fun u => G_aff u A 2) z = 0 :=
        (hbase0 A 2).2.1.2 [] (Nat.zero_le 0) z hz hz1
      have hp3 : pderiv4 2 (fun u => G_aff u A 0) z = 0 :=
        pderiv4_tangential_zero_of_hor_zero hOpen_box (hG_sm A 0)
          (fun w hw hw1 => hA.elim (fun h => h ▸ (hG_hor w hw hw1).2.2.2.1)
            (fun h => h ▸ (hG_hor w hw hw1).2.2.2.2.2.1))
          (by decide) hz.1 hz1
      dsimp only [T2]; linarith
    have hT3_z : T3 z = 0 := by
      have hp1 : pderiv4 A (fun u => G_aff u 0 3) z = 0 :=
        pderiv4_tangential_zero_of_hor_zero hOpen_box (hG_sm 0 3)
          (fun w hw hw1 => (hG_hor w hw hw1).2.2.2.2.1) hA_ne1 hz.1 hz1
      have hp2 : pderiv4 0 (fun u => G_aff u A 3) z = 0 :=
        (hbase0 A 3).2.1.2 [] (Nat.zero_le 0) z hz hz1
      have hp3 : pderiv4 3 (fun u => G_aff u A 0) z = 0 :=
        (hbase0 A 0).2.2.2 [] (Nat.zero_le 0) z hz hz1
      dsimp only [T3]; linarith
    let fa : Vec4 → ℝ := fun w => pderiv4 A (fun u => G_aff u 0 0) w
    let fb : Vec4 → ℝ := fun w => (G_aff w)⁻¹ 1 1 * pderiv4 1 (fun u => G_aff u A 0) w
    let fc : Vec4 → ℝ := fun w => (G_aff w)⁻¹ 1 2 * T2 w + (G_aff w)⁻¹ 1 3 * T3 w
    have hev_Γ1A0 : (fun w => christoffel4 G_aff w 1 A 0) =ᶠ[𝓝 z]
        fun w => (1 / 2 : ℝ) * (((fa - fb) + fc) w) := by
      filter_upwards [hOpen_reg.mem_nhds hz] with w hw
      change christoffel4 G_aff w 1 A 0 = (1 / 2 : ℝ) * ((fa w - fb w) + fc w)
      unfold christoffel4 Coordinate.christoffel
      have hg10 : (G_aff w)⁻¹ 1 0 = 1 := by rw [hinv_eq w hw]; simp [boostedGncInvMat4]
      have hp_01 : pderiv4 A (fun u => G_aff u 0 1) w = 0 := by
        have hev : (fun u => G_aff u 0 1) =ᶠ[𝓝 w] fun _ => (1 : ℝ) := by
          filter_upwards [hOpen_box.mem_nhds hw.1] with u hu using (hG_gauge u hu).2.1
        unfold pderiv4; rw [hev.fderiv_eq]; simp
      have hp_A1 : pderiv4 0 (fun u => G_aff u A 1) w = 0 := by
        have hc : ∃ c : ℝ, ∀ u ∈ affineGncBox4 r_aff0, G_aff u A 1 = c := by
          rcases hA with rfl | rfl
          · exact ⟨0, fun u hu => (hG_gauge u hu).2.2.2.2.1⟩
          · exact ⟨0, fun u hu => (hG_gauge u hu).2.2.2.2.2.2⟩
        rcases hc with ⟨c, hc⟩
        have hev : (fun u => G_aff u A 1) =ᶠ[𝓝 w] fun _ => c := by
          filter_upwards [hOpen_box.mem_nhds hw.1] with u hu using hc u hu
        unfold pderiv4; rw [hev.fderiv_eq]; simp
      simp only [Fin.sum_univ_four, hg10, hp_01, hp_A1]
      dsimp only [fa, fb, fc, T2, T3]; ring
    have hΓ1B0_z : ∀ B : Fin 4, (B = 2 ∨ B = 3) → christoffel4 G_aff z 1 B 0 = 0 := by
      intro B hB
      have hB_ne1 : B ≠ 1 := by rcases hB with rfl | rfl <;> decide
      unfold christoffel4 Coordinate.christoffel
      have hg10 : (G_aff z)⁻¹ 1 0 = 1 := by rw [hinv_eq z hz]; simp [boostedGncInvMat4]
      have hp_B_00 : pderiv4 B (fun u => G_aff u 0 0) z = 0 :=
        pderiv4_tangential_zero_of_hor_zero hOpen_box (hG_sm 0 0)
          (fun w hw hw1 => (hG_hor w hw hw1).1) hB_ne1 hz.1 hz1
      have hp_0_B0 : pderiv4 0 (fun u => G_aff u B 0) z = 0 :=
        (hbase0 B 0).2.1.2 [] (Nat.zero_le 0) z hz hz1
      simp only [Fin.sum_univ_four, hg10, hhi.1, hhi.2.2.1, hhi.2.2.2.2.1,
        hp_B_00, hp_0_B0]
      ring
    have hp1_fa : pderiv4 1 fa z = 0 := by
      dsimp only [fa]
      rw [pderiv4_comm_of_contDiffOn hOpen_reg ((hG_sm 0 0).mono hV_sub) hz 1 A]
      exact pderiv4_tangential_zero_of_hor_zero hOpen_reg
        (contDiffOn_pderiv4_of_isOpen hOpen_reg ((hG_sm 0 0).mono hV_sub) 1)
        (fun w hw hw1 => (hG_hor w hw.1 hw1).2.1) hA_ne1 hz hz1
    have hd_g11 : DifferentiableAt ℝ (fun w => (G_aff w)⁻¹ 1 1) z :=
      (((hinv_0 1 1).1).contDiffAt (hOpen_reg.mem_nhds hz)).differentiableAt (by simp)
    have hd_p1A0 : DifferentiableAt ℝ (pderiv4 1 (fun u => G_aff u A 0)) z :=
      ((contDiffOn_pderiv4_of_isOpen hOpen_reg ((hG_sm A 0).mono hV_sub) 1).contDiffAt
        (hOpen_reg.mem_nhds hz)).differentiableAt (by simp)
    have hp1_fb : pderiv4 1 fb z = 0 := by
      dsimp only [fb]
      rw [pderiv4_mul hd_g11 hd_p1A0 1, hhi.1, hhi.2.1]
      ring
    have hd_g12 : DifferentiableAt ℝ (fun w => (G_aff w)⁻¹ 1 2) z :=
      (((hinv_0 1 2).1).contDiffAt (hOpen_reg.mem_nhds hz)).differentiableAt (by simp)
    have hd_g13 : DifferentiableAt ℝ (fun w => (G_aff w)⁻¹ 1 3) z :=
      (((hinv_0 1 3).1).contDiffAt (hOpen_reg.mem_nhds hz)).differentiableAt (by simp)
    have hT2_sm : ContDiffOn ℝ (⊤ : ℕ∞) T2 V_reg :=
      ((contDiffOn_pderiv4_of_isOpen hOpen_reg ((hG_sm 0 2).mono hV_sub) A).add
        (contDiffOn_pderiv4_of_isOpen hOpen_reg ((hG_sm A 2).mono hV_sub) 0)).sub
        (contDiffOn_pderiv4_of_isOpen hOpen_reg ((hG_sm A 0).mono hV_sub) 2)
    have hT3_sm : ContDiffOn ℝ (⊤ : ℕ∞) T3 V_reg :=
      ((contDiffOn_pderiv4_of_isOpen hOpen_reg ((hG_sm 0 3).mono hV_sub) A).add
        (contDiffOn_pderiv4_of_isOpen hOpen_reg ((hG_sm A 3).mono hV_sub) 0)).sub
        (contDiffOn_pderiv4_of_isOpen hOpen_reg ((hG_sm A 0).mono hV_sub) 3)
    have hd_T2 : DifferentiableAt ℝ T2 z :=
      (hT2_sm.contDiffAt (hOpen_reg.mem_nhds hz)).differentiableAt (by simp)
    have hd_T3 : DifferentiableAt ℝ T3 z :=
      (hT3_sm.contDiffAt (hOpen_reg.mem_nhds hz)).differentiableAt (by simp)
    have hp1_fc : pderiv4 1 fc z = 0 := by
      let fc1 : Vec4 → ℝ := fun w => (G_aff w)⁻¹ 1 2 * T2 w
      let fc2 : Vec4 → ℝ := fun w => (G_aff w)⁻¹ 1 3 * T3 w
      have hd_fc1 : DifferentiableAt ℝ fc1 z := hd_g12.fun_mul hd_T2
      have hd_fc2 : DifferentiableAt ℝ fc2 z := hd_g13.fun_mul hd_T3
      change fderiv ℝ (fc1 + fc2) z (basisVec4 1) = 0
      rw [fderiv_add hd_fc1 hd_fc2]
      change pderiv4 1 fc1 z + pderiv4 1 fc2 z = 0
      dsimp only [fc1, fc2]
      rw [pderiv4_mul hd_g12 hd_T2 1, pderiv4_mul hd_g13 hd_T3 1,
          hhi.2.2.1, hhi.2.2.2.2.1, hT2_z, hT3_z]
      ring
    have hp1_Γ1A0 : pderiv4 1 (fun w => christoffel4 G_aff w 1 A 0) z = 0 := by
      have hd_fa : DifferentiableAt ℝ fa z :=
        ((contDiffOn_pderiv4_of_isOpen hOpen_reg ((hG_sm 0 0).mono hV_sub) A).contDiffAt
          (hOpen_reg.mem_nhds hz)).differentiableAt (by simp)
      have hd_fb : DifferentiableAt ℝ fb z := hd_g11.fun_mul hd_p1A0
      have hd_fc : DifferentiableAt ℝ fc z := (hd_g12.fun_mul hd_T2).add (hd_g13.fun_mul hd_T3)
      have h1 : pderiv4 1 (fun w => christoffel4 G_aff w 1 A 0) z =
          pderiv4 1 (fun w => (1 / 2 : ℝ) * (((fa - fb) + fc) w)) z := by
        change fderiv ℝ (fun w => christoffel4 G_aff w 1 A 0) z (basisVec4 1) =
          fderiv ℝ (fun w => (1 / 2 : ℝ) * (((fa - fb) + fc) w)) z (basisVec4 1)
        rw [hev_Γ1A0.fderiv_eq]
      rw [h1, pderiv4_const_mul (1 / 2 : ℝ) ((hd_fa.sub hd_fb).add hd_fc) 1]
      have h2 : pderiv4 1 ((fa - fb) + fc) z =
          (pderiv4 1 fa z - pderiv4 1 fb z) + pderiv4 1 fc z := by
        change fderiv ℝ ((fa - fb) + fc) z (basisVec4 1) = _
        rw [fderiv_add (hd_fa.sub hd_fb) hd_fc]
        change (fderiv ℝ (fa - fb) z) (basisVec4 1) + pderiv4 1 fc z = _
        rw [fderiv_sub hd_fa hd_fb]; rfl
      rw [h2, hp1_fa, hp1_fb, hp1_fc]; ring
    -- Remaining horizon Christoffel zeros for quadratic terms of ricci4 G_aff z 0 A
    have hΓC00_z : ∀ C : Fin 4, (C = 2 ∨ C = 3) → christoffel4 G_aff z C 0 0 = 0 := by
      intro C hC
      unfold christoffel4 Coordinate.christoffel
      have hgC0 : (G_aff z)⁻¹ C 0 = 0 := by
        rw [hinv_eq z hz]; rcases hC with rfl | rfl <;> simp [boostedGncInvMat4]
      have hgC1 : (G_aff z)⁻¹ C 1 = 0 := by
        rcases hC with rfl | rfl
        · exact hhi.2.2.2.1
        · exact hhi.2.2.2.2.2.1
      have hp0_02 : pderiv4 0 (fun w => G_aff w 0 2) z = 0 :=
        (hbase0 0 2).2.1.2 [] (Nat.zero_le 0) z hz hz1
      have hp0_03 : pderiv4 0 (fun w => G_aff w 0 3) z = 0 :=
        (hbase0 0 3).2.1.2 [] (Nat.zero_le 0) z hz hz1
      have hp2_00 : pderiv4 2 (fun w => G_aff w 0 0) z = 0 :=
        pderiv4_tangential_zero_of_hor_zero hOpen_box (hG_sm 0 0)
          (fun w hw hw1 => (hG_hor w hw hw1).1) (by decide) hz.1 hz1
      have hp3_00 : pderiv4 3 (fun w => G_aff w 0 0) z = 0 :=
        (hbase0 0 0).2.2.2 [] (Nat.zero_le 0) z hz hz1
      simp only [Fin.sum_univ_four, hgC0, hgC1, hp0_02, hp0_03, hp2_00, hp3_00]
      ring
    have hr0 := hric_zero z hz 0 A
    unfold ricci4 Coordinate.ricci riemann4 Coordinate.riemann at hr0
    simp only [Fin.sum_univ_four,
      hp_A_Γσσ0 0, hp_A_Γσσ0 1, hp_A_Γσσ0 2, hp_A_Γσσ0 3,
      hp1_Γ1A0, hp_C_ΓCA0 2 (Or.inl rfl), hp_C_ΓCA0 3 (Or.inr rfl),
      (hhi.2.2.2.2.2.2.1 0).1, (hhi.2.2.2.2.2.2.1 1).1,
      (hhi.2.2.2.2.2.2.1 2).1, (hhi.2.2.2.2.2.2.1 3).1,
      hΓ1B0_z A hA, hΓ1B0_z 2 (Or.inl rfl), hΓ1B0_z 3 (Or.inr rfl),
      (hhi.2.2.2.2.2.2.2 A 2 hA (Or.inl rfl)).2.1,
      (hhi.2.2.2.2.2.2.2 A 3 hA (Or.inr rfl)).2.1,
      (hΓ_01 z hz A).2, (hΓ_01 z hz 0).1,
      hΓC00_z 2 (Or.inl rfl), hΓC00_z 3 (Or.inr rfl),
      (hhi.2.2.2.2.2.2.2 2 A (Or.inl rfl) hA).2.2,
      (hhi.2.2.2.2.2.2.2 3 A (Or.inr rfl) hA).2.2,
      (hhi.2.2.2.2.2.2.2 2 3 (Or.inl rfl) (Or.inr rfl)).2.1,
      (hhi.2.2.2.2.2.2.2 3 2 (Or.inr rfl) (Or.inl rfl)).2.1,
      mul_zero, zero_mul, add_zero, sub_zero] at hr0
    have hp0_Γ0A0 : pderiv4 0 (fun w => christoffel4 G_aff w 0 A 0) z =
        -(1 / 2 : ℝ) * pderiv4 0 (pderiv4 1 (fun w => G_aff w A 0)) z := by
      have hev : (fun w => christoffel4 G_aff w 0 A 0) =ᶠ[𝓝 z]
          fun w => -(1 / 2 : ℝ) * pderiv4 1 (fun u => G_aff u A 0) w := by
        filter_upwards [hOpen_reg.mem_nhds hz] with w hw using hΓ_0 w hw A 0
      have h1 : pderiv4 0 (fun w => christoffel4 G_aff w 0 A 0) z =
          pderiv4 0 (fun w => -(1 / 2 : ℝ) * pderiv4 1 (fun u => G_aff u A 0) w) z := by
        change fderiv ℝ (fun w => christoffel4 G_aff w 0 A 0) z (basisVec4 0) =
          fderiv ℝ (fun w => -(1 / 2 : ℝ) * pderiv4 1 (fun u => G_aff u A 0) w) z (basisVec4 0)
        rw [hev.fderiv_eq]
      rw [h1, pderiv4_const_mul (-(1 / 2 : ℝ)) hd_p1A0 0]
    rw [hp0_Γ0A0] at hr0
    have hp01_zero : pderiv4 0 (pderiv4 1 (fun w => G_aff w A 0)) z = 0 := by linarith
    have hp1_sm : ContDiffOn ℝ (⊤ : ℕ∞) (pderiv4 1 (fun w => G_aff w A 0)) (affineGncBox4 r_aff0) :=
      contDiffOn_pderiv4_of_isOpen hOpen_box (hG_sm A 0) 1
    have hhelix_mem : ∀ s : ℝ, ∀ w : Vec4,
        w + helixShift4 Ω_rot s ∈ affineGncBox4 r_aff0 ↔ w ∈ affineGncBox4 r_aff0 :=
      fun s w => by simp [affineGncBox4, helixShift4]
    have hp1_helix : ∀ s : ℝ, ∀ w ∈ affineGncBox4 r_aff0,
        pderiv4 1 (fun u => G_aff u A 0) (w + helixShift4 Ω_rot s) =
          pderiv4 1 (fun u => G_aff u A 0) w :=
      fun s w hw => iterPderiv4_add_const_of_inv hOpen_box (hhelix_mem s)
        (hG_sm A 0) (hG_helix_entry A 0 s) [1] w hw
    have hrel := pderiv4_zero_eq_neg_mul_pderiv4_three_of_helixShift4 hp1_sm hp1_helix hz.1
    rw [hp01_zero] at hrel
    have hmul0 : Ω_rot * pderiv4 3 (pderiv4 1 (fun w => G_aff w A 0)) z = 0 := by linarith
    exact (mul_eq_zero.mp hmul0).resolve_left hΩ_ne
  refine ⟨hbase0, ?_⟩
  intro α β hcase
  have hα_c : α = 0 ∨ α = 1 ∨ α = 2 ∨ α = 3 := by fin_cases α <;> simp
  have hβ_c : β = 0 ∨ β = 1 ∨ β = 2 ∨ β = 3 := by fin_cases β <;> simp
  rcases hα_c with rfl | rfl | rfl | rfl <;> rcases hβ_c with rfl | rfl | rfl | rfl
  · exact h00_1
  · exact (isAxialFlatUpTo_const hOpen_reg 1 1).congr_on hOpen_reg
      fun w hw => ((hG_gauge w hw.1).2.1).symm
  · exact (hA0_1 2 (Or.inl rfl)).congr_on hOpen_reg (hG_symm_entry 2 0)
  · exact (hA0_1 3 (Or.inr rfl)).congr_on hOpen_reg (hG_symm_entry 3 0)
  · exact (isAxialFlatUpTo_const hOpen_reg 1 1).congr_on hOpen_reg
      fun w hw => ((hG_gauge w hw.1).1).symm
  · exact (isAxialFlatUpTo_const hOpen_reg 1 0).congr_on hOpen_reg
      fun w hw => ((hG_gauge w hw.1).2.2.1).symm
  · exact (isAxialFlatUpTo_const hOpen_reg 1 0).congr_on hOpen_reg
      fun w hw => ((hG_gauge w hw.1).2.2.2.1).symm
  · exact (isAxialFlatUpTo_const hOpen_reg 1 0).congr_on hOpen_reg
      fun w hw => ((hG_gauge w hw.1).2.2.2.2.2.1).symm
  · exact hA0_1 2 (Or.inl rfl)
  · exact (isAxialFlatUpTo_const hOpen_reg 1 0).congr_on hOpen_reg
      fun w hw => ((hG_gauge w hw.1).2.2.2.2.1).symm
  · exfalso; rcases hcase with h | h | h | h <;> revert h <;> decide
  · exfalso; rcases hcase with h | h | h | h <;> revert h <;> decide
  · exact hA0_1 3 (Or.inr rfl)
  · exact (isAxialFlatUpTo_const hOpen_reg 1 0).congr_on hOpen_reg
      fun w hw => ((hG_gauge w hw.1).2.2.2.2.2.2).symm
  · exfalso; rcases hcase with h | h | h | h <;> revert h <;> decide
  · exfalso; rcases hcase with h | h | h | h <;> revert h <;> decide

/-- 1D slope-ratio continuity on `[0, L_mer]` for a smooth numerator `H_mer` vanishing at both
endpoints (`H_mer 0 = H_mer L_mer = 0`) divided by a smooth denominator `R_jac` positive on
`(0, L_mer)` with `R_jac 0 = R_jac L_mer = 0`, `R_jac'(0) = 1`, `R_jac'(L_mer) = -1`. -/
private lemma slope_ratio_continuousOn_Icc {R_0_sq L_mer : ℝ} {H_mer R_jac : ℝ → ℝ}
    (hL_pos : 0 < L_mer)
    (hH_sm : ContDiff ℝ (⊤ : ℕ∞) H_mer)
    (hR_sm : ContDiff ℝ (⊤ : ℕ∞) R_jac)
    (hH_0 : H_mer 0 = 0) (hH_L : H_mer L_mer = 0)
    (hR_0 : R_jac 0 = 0) (hR_L : R_jac L_mer = 0)
    (hR_d0 : HasDerivAt R_jac 1 0) (hR_dL : HasDerivAt R_jac (-1) L_mer)
    (hR_pos_Ioo : ∀ s ∈ Ioo 0 L_mer, 0 < R_jac s) :
    let Q_mer : ℝ → ℝ := fun s =>
      if s ≤ 0 then R_0_sq * deriv H_mer 0
      else if L_mer ≤ s then -(R_0_sq * deriv H_mer L_mer)
      else (R_0_sq / R_jac s) * H_mer s
    ContinuousOn Q_mer (Icc 0 L_mer) ∧
    (∀ s ∈ Ioo 0 L_mer, Q_mer s = (R_0_sq / R_jac s) * H_mer s) := by
  intro Q_mer
  have hQ_Ioo : ∀ s ∈ Ioo 0 L_mer, Q_mer s = (R_0_sq / R_jac s) * H_mer s := by
    intro s hs; simp [Q_mer, not_le.mpr hs.1, not_le.mpr hs.2]
  have hQ_0 : Q_mer 0 = R_0_sq * deriv H_mer 0 := by simp [Q_mer]
  have hQ_L : Q_mer L_mer = -(R_0_sq * deriv H_mer L_mer) := by
    simp [Q_mer, not_le.mpr hL_pos]
  refine ⟨?_, hQ_Ioo⟩
  intro s₀ hs₀
  rcases eq_or_lt_of_le hs₀.1 with h0_eq | hgt0
  · subst s₀
    rw [ContinuousWithinAt, hQ_0]
    have hdH0 : HasDerivAt H_mer (deriv H_mer 0) 0 :=
      (hH_sm.differentiable (by simp) 0).hasDerivAt
    have htH := hasDerivAt_iff_tendsto_slope.mp hdH0
    have htR := hasDerivAt_iff_tendsto_slope.mp hR_d0
    have hdiv : Tendsto (fun s => R_0_sq * (slope H_mer 0 s / slope R_jac 0 s))
        (𝓝[≠] (0 : ℝ)) (𝓝 (R_0_sq * deriv H_mer 0)) := by
      simpa using tendsto_const_nhds.mul (htH.div htR one_ne_zero)
    have hdiv' := hdiv.mono_left
      (nhdsWithin_mono (0 : ℝ) fun (s : ℝ) (hs : s ∈ Icc 0 L_mer \ {0}) => hs.2)
    have hev : (fun s => R_0_sq * (slope H_mer 0 s / slope R_jac 0 s)) =ᶠ[𝓝[Icc 0 L_mer \ {0}] 0]
        Q_mer := by
      have hlt_mem : Iio L_mer ∈ 𝓝[Icc 0 L_mer \ {0}] (0 : ℝ) :=
        nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hL_pos)
      filter_upwards [self_mem_nhdsWithin, hlt_mem] with s hs_mem hs_lt
      have hs_ne : s ≠ 0 := hs_mem.2
      have hs_pos : 0 < s := lt_of_le_of_ne hs_mem.1.1 hs_ne.symm
      have hs_Ioo : s ∈ Ioo 0 L_mer := ⟨hs_pos, hs_lt⟩
      have hRs_ne : R_jac s ≠ 0 := (hR_pos_Ioo s hs_Ioo).ne'
      rw [hQ_Ioo s hs_Ioo, slope_def_field, slope_def_field, hH_0, hR_0, sub_zero, sub_zero]
      field_simp [hs_ne, hRs_ne]; ring
    have hdiv'' := hdiv'.congr' hev
    rw [Metric.tendsto_nhdsWithin_nhds] at hdiv'' ⊢
    intro ε hε
    rcases hdiv'' ε hε with ⟨δ, hδ_pos, hδ⟩
    refine ⟨δ, hδ_pos, fun s hs hdist => ?_⟩
    by_cases hs0 : s = 0
    · subst hs0; rw [hQ_0, dist_self]; exact hε
    · exact hδ ⟨hs, hs0⟩ hdist
  · rcases eq_or_lt_of_le hs₀.2 with hL_eq | hltL
    · subst s₀
      rw [ContinuousWithinAt, hQ_L]
      have hdHL : HasDerivAt H_mer (deriv H_mer L_mer) L_mer :=
        (hH_sm.differentiable (by simp) L_mer).hasDerivAt
      have htH := hasDerivAt_iff_tendsto_slope.mp hdHL
      have htR := hasDerivAt_iff_tendsto_slope.mp hR_dL
      have hdiv : Tendsto (fun s => R_0_sq * (slope H_mer L_mer s / slope R_jac L_mer s))
          (𝓝[≠] L_mer) (𝓝 (-(R_0_sq * deriv H_mer L_mer))) := by
        have hval : R_0_sq * (deriv H_mer L_mer / (-1 : ℝ)) = -(R_0_sq * deriv H_mer L_mer) := by
          ring
        rw [← hval]
        exact tendsto_const_nhds.mul (htH.div htR (by norm_num))
      have hdiv' := hdiv.mono_left
        (nhdsWithin_mono L_mer fun (s : ℝ) (hs : s ∈ Icc 0 L_mer \ {L_mer}) => hs.2)
      have hev : (fun s => R_0_sq * (slope H_mer L_mer s / slope R_jac L_mer s)) =ᶠ[𝓝[Icc 0 L_mer \ {L_mer}] L_mer]
          Q_mer := by
        have hgt_mem : Ioi (0 : ℝ) ∈ 𝓝[Icc 0 L_mer \ {L_mer}] L_mer :=
          nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hL_pos)
        filter_upwards [self_mem_nhdsWithin, hgt_mem] with s hs_mem hs_gt
        have hs_ne : s ≠ L_mer := hs_mem.2
        have hs_sub_ne : s - L_mer ≠ 0 := sub_ne_zero.mpr hs_ne
        have hs_lt : s < L_mer := lt_of_le_of_ne hs_mem.1.2 hs_ne
        have hs_Ioo : s ∈ Ioo 0 L_mer := ⟨hs_gt, hs_lt⟩
        have hRs_ne : R_jac s ≠ 0 := (hR_pos_Ioo s hs_Ioo).ne'
        rw [hQ_Ioo s hs_Ioo, slope_def_field, slope_def_field, hH_L, hR_L, sub_zero, sub_zero]
        field_simp [hs_sub_ne, hRs_ne]
      have hdiv'' := hdiv'.congr' hev
      rw [Metric.tendsto_nhdsWithin_nhds] at hdiv'' ⊢
      intro ε hε
      rcases hdiv'' ε hε with ⟨δ, hδ_pos, hδ⟩
      refine ⟨δ, hδ_pos, fun s hs hdist => ?_⟩
      by_cases hsL : s = L_mer
      · subst hsL; rw [hQ_L, dist_self]; exact hε
      · exact hδ ⟨hs, hsL⟩ hdist
    · have hs₀_Ioo : s₀ ∈ Ioo 0 L_mer := ⟨hgt0, hltL⟩
      have hcont_at : ContinuousAt (fun s => (R_0_sq / R_jac s) * H_mer s) s₀ :=
        (continuousAt_const.div hR_sm.continuous.continuousAt (hR_pos_Ioo s₀ hs₀_Ioo).ne').mul
          hH_sm.continuous.continuousAt
      have hev : (fun s => (R_0_sq / R_jac s) * H_mer s) =ᶠ[𝓝 s₀] Q_mer := by
        filter_upwards [isOpen_Ioo.mem_nhds hs₀_Ioo] with s hs using (hQ_Ioo s hs).symm
      exact (hcont_at.congr hev).continuousWithinAt

/-- Smoothness on `ℝ` of the 1D meridian transverse derivative
`H_mer s = (d/dr)|_{r=0} g(T - Ω_rot dΨ_aff(Z_rad), dΨ_aff(m'))(Ψ_aff r (m s))`. -/
private lemma exists_smooth_meridian_shift_numer
    {g : Sym2Field4} {T : VecField4} {Ω : Set Vec4}
    (hVac : SatisfiesEinsteinVacuum4 g Ω)
    (hT_sm : ContDiffOn ℝ (⊤ : ℕ∞) T Ω)
    {Z_rad : Vec3 → Vec3} {Ω_rot : ℝ} {m m' : ℝ → Vec3}
    (hZ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Z_rad shellO_S2)
    (hm_sm : ContDiff ℝ (⊤ : ℕ∞) m)
    (hm'_sm : ContDiff ℝ (⊤ : ℕ∞) m')
    (hm_S2 : ∀ s : ℝ, m s ∈ unitSphere2)
    {r_aff0 : ℝ} {Ψ_aff : ℝ → Vec3 → Vec4}
    (hr0_pos : 0 < r_aff0)
    (hΨ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Ψ_aff) (Ioo (-r_aff0) r_aff0 ×ˢ shellO_S2))
    (hΨ_Ω : ∀ r ∈ Ioo (-r_aff0) r_aff0, ∀ x ∈ shellO_S2, Ψ_aff r x ∈ Ω) :
    ∃ (F_mer : ℝ → ℝ → ℝ) (H_mer : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) H_mer ∧
      (∀ r ∈ Ioo (-r_aff0) r_aff0, ∀ s : ℝ,
        F_mer r s =
          bilinForm4 (g (Ψ_aff r (m s)))
            (T (Ψ_aff r (m s)) - Ω_rot • fderiv ℝ (Ψ_aff r) (m s) (Z_rad (m s)))
            (fderiv ℝ (Ψ_aff r) (m s) (m' s))) ∧
      (∀ s : ℝ, HasDerivAt (fun r => F_mer r s) (H_mer s) 0) := by
  have hOpen_sh : IsOpen shellO_S2 := isOpen_shellO_S2
  have h0_mem_r : (0 : ℝ) ∈ Ioo (-r_aff0) r_aff0 := ⟨by linarith, hr0_pos⟩
  have hOpen_rs : IsOpen (Ioo (-r_aff0) r_aff0 ×ˢ (Set.univ : Set ℝ)) :=
    isOpen_Ioo.prod isOpen_univ
  have hOpen_rq : IsOpen (Ioo (-r_aff0) r_aff0 ×ˢ shellO_S2) :=
    isOpen_Ioo.prod hOpen_sh
  have hΨ_fderiv_eq : ∀ r ∈ Ioo (-r_aff0) r_aff0, ∀ q ∈ shellO_S2, ∀ u : Vec3,
      fderiv ℝ (Ψ_aff r) q u = fderiv ℝ (Function.uncurry Ψ_aff) (r, q) ((0 : ℝ), u) := by
    intro r hr q hq u
    have hmem : (r, q) ∈ Ioo (-r_aff0) r_aff0 ×ˢ shellO_S2 := ⟨hr, hq⟩
    have hd : DifferentiableAt ℝ (Function.uncurry Ψ_aff) (r, q) :=
      (hΨ_sm.contDiffAt (hOpen_rq.mem_nhds hmem)).differentiableAt (by decide)
    have hin := (hasFDerivAt_const (𝕜 := ℝ) r q).prodMk (hasFDerivAt_id (𝕜 := ℝ) q)
    change fderiv ℝ ((Function.uncurry Ψ_aff) ∘ fun x : Vec3 => (r, x)) q u = _
    rw [(hd.hasFDerivAt.comp q hin).fderiv]; rfl
  let F_u : ℝ × ℝ → ℝ := fun p =>
    let x := Ψ_aff p.1 (m p.2)
    let v_Z := fderiv ℝ (Function.uncurry Ψ_aff) (p.1, m p.2) ((0 : ℝ), Z_rad (m p.2))
    let v_m := fderiv ℝ (Function.uncurry Ψ_aff) (p.1, m p.2) ((0 : ℝ), m' p.2)
    bilinForm4 (g x) (T x - Ω_rot • v_Z) v_m
  have hrm_maps : MapsTo (fun p : ℝ × ℝ => (p.1, m p.2))
      (Ioo (-r_aff0) r_aff0 ×ˢ (Set.univ : Set ℝ))
      (Ioo (-r_aff0) r_aff0 ×ˢ shellO_S2) :=
    fun p hp => ⟨hp.1, unitSphere2_subset_shellO_S2 (hm_S2 p.2)⟩
  have hrm_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => (p.1, m p.2))
      (Ioo (-r_aff0) r_aff0 ×ˢ (Set.univ : Set ℝ)) :=
    contDiff_fst.contDiffOn.prodMk (hm_sm.comp contDiff_snd).contDiffOn
  have hx_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => Ψ_aff p.1 (m p.2))
      (Ioo (-r_aff0) r_aff0 ×ˢ (Set.univ : Set ℝ)) :=
    hΨ_sm.comp hrm_sm hrm_maps
  have hx_maps : MapsTo (fun p : ℝ × ℝ => Ψ_aff p.1 (m p.2))
      (Ioo (-r_aff0) r_aff0 ×ˢ (Set.univ : Set ℝ)) Ω :=
    fun p hp => hΨ_Ω p.1 hp.1 (m p.2) (unitSphere2_subset_shellO_S2 (hm_S2 p.2))
  have hdΨ_sm : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ => fderiv ℝ (Function.uncurry Ψ_aff) (p.1, m p.2))
      (Ioo (-r_aff0) r_aff0 ×ˢ (Set.univ : Set ℝ)) :=
    (hΨ_sm.fderiv_of_isOpen hOpen_rq (by simp)).comp hrm_sm hrm_maps
  have hvZ_sm : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ =>
        fderiv ℝ (Function.uncurry Ψ_aff) (p.1, m p.2) ((0 : ℝ), Z_rad (m p.2)))
      (Ioo (-r_aff0) r_aff0 ×ˢ (Set.univ : Set ℝ)) := by
    have hZ_m : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => ((0 : ℝ), Z_rad (m p.2)))
        (Ioo (-r_aff0) r_aff0 ×ˢ (Set.univ : Set ℝ)) :=
      contDiffOn_const.prodMk
        (hZ_sm.comp (hm_sm.comp contDiff_snd).contDiffOn
          fun p _ => unitSphere2_subset_shellO_S2 (hm_S2 p.2))
    exact hdΨ_sm.clm_apply hZ_m
  have hvm_sm : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ =>
        fderiv ℝ (Function.uncurry Ψ_aff) (p.1, m p.2) ((0 : ℝ), m' p.2))
      (Ioo (-r_aff0) r_aff0 ×ˢ (Set.univ : Set ℝ)) :=
    hdΨ_sm.clm_apply (contDiffOn_const.prodMk (hm'_sm.comp contDiff_snd).contDiffOn)
  have hK_sm : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ => T (Ψ_aff p.1 (m p.2)) -
        Ω_rot • fderiv ℝ (Function.uncurry Ψ_aff) (p.1, m p.2) ((0 : ℝ), Z_rad (m p.2)))
      (Ioo (-r_aff0) r_aff0 ×ˢ (Set.univ : Set ℝ)) :=
    (hT_sm.comp hx_sm hx_maps).sub ((contDiffOn_const (c := Ω_rot)).smul hvZ_sm)
  have hFu_sm : ContDiffOn ℝ (⊤ : ℕ∞) F_u (Ioo (-r_aff0) r_aff0 ×ˢ (Set.univ : Set ℝ)) := by
    have hfn : F_u = fun p : ℝ × ℝ =>
        ∑ μ : Fin 4, ∑ ν : Fin 4,
          g (Ψ_aff p.1 (m p.2)) μ ν *
            (T (Ψ_aff p.1 (m p.2)) -
              Ω_rot • fderiv ℝ (Function.uncurry Ψ_aff) (p.1, m p.2) ((0 : ℝ), Z_rad (m p.2))) μ *
            (fderiv ℝ (Function.uncurry Ψ_aff) (p.1, m p.2) ((0 : ℝ), m' p.2)) ν := by
      ext p; dsimp only [F_u, bilinForm4]
    rw [hfn]
    exact ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
      (((hVac.smooth μ ν).comp hx_sm hx_maps).mul
        ((contDiffOn_const (c := EuclideanSpace.proj (𝕜 := ℝ) μ)).clm_apply hK_sm)).mul
        ((contDiffOn_const (c := EuclideanSpace.proj (𝕜 := ℝ) ν)).clm_apply hvm_sm)
  let H_mer : ℝ → ℝ := fun s => fderiv ℝ F_u ((0 : ℝ), s) ((1 : ℝ), (0 : ℝ))
  have hHmer_sm : ContDiff ℝ (⊤ : ℕ∞) H_mer := by
    rw [← contDiffOn_univ]
    have h0s : ContDiffOn ℝ (⊤ : ℕ∞) (fun s : ℝ => ((0 : ℝ), s)) Set.univ :=
      contDiffOn_const.prodMk contDiffOn_id
    have hfd_s : ContDiffOn ℝ (⊤ : ℕ∞) (fun s : ℝ => fderiv ℝ F_u ((0 : ℝ), s)) Set.univ :=
      (hFu_sm.fderiv_of_isOpen hOpen_rs (by simp)).comp h0s fun s _ => ⟨h0_mem_r, trivial⟩
    exact hfd_s.clm_apply contDiffOn_const
  refine ⟨fun r s => F_u (r, s), H_mer, hHmer_sm, ?_, ?_⟩
  · intro r hr s
    have hms_sh : m s ∈ shellO_S2 := unitSphere2_subset_shellO_S2 (hm_S2 s)
    dsimp only [F_u]
    rw [hΨ_fderiv_eq r hr (m s) hms_sh (Z_rad (m s)),
        hΨ_fderiv_eq r hr (m s) hms_sh (m' s)]
  · intro s
    have hmem0 : ((0 : ℝ), s) ∈ Ioo (-r_aff0) r_aff0 ×ˢ (Set.univ : Set ℝ) := ⟨h0_mem_r, trivial⟩
    have hd : DifferentiableAt ℝ F_u ((0 : ℝ), s) :=
      (hFu_sm.contDiffAt (hOpen_rs.mem_nhds hmem0)).differentiableAt (by decide)
    have hcurve : HasDerivAt (fun r : ℝ => (r, s)) ((1 : ℝ), (0 : ℝ)) (0 : ℝ) :=
      (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) s)
    exact hd.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hcurve

/-- Extraction of the 1D corotating horizon shift profiles `h_y, h_φ : ℝ → ℝ` on `(-1, 1)` together
with global pole continuity `ContinuousOn h_y (Icc (-1) 1)` from the meridian oddness identities
`m (-s) = Φ_tilde π (m s)` and `m (L_mer + s) = Φ_tilde π (m (L_mer - s))`. -/
private lemma affineGnc_shift_pole_continuity
    {g : Sym2Field4} {T : VecField4} {ΦT : ℝ → Vec4 → Vec4}
    {Ω H : Set Vec4} {f_H : Vec4 → ℝ} {ι_HI : Vec3 → Vec4}
    (hData_HI : RotatingMeanDegenerateHorizonData4 g T ΦT Ω H f_H ι_HI)
    {Φ_tilde : ℝ → Vec3 → Vec3} {Z_rad : Vec3 → Vec3} {Ω_rot : ℝ}
    {m m' : ℝ → Vec3} {R_jac : ℝ → ℝ} {L_mer : ℝ}
    (hL_pos : 0 < L_mer)
    (hΦ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Φ_tilde) ((Set.univ : Set ℝ) ×ˢ shellO_S2))
    (hΦ_S2 : ∀ θ : ℝ, MapsTo (Φ_tilde θ) unitSphere2 unitSphere2)
    (hΦ_zero : ∀ q ∈ shellO_S2, Φ_tilde 0 q = q)
    (hΦ_deriv : ∀ θ : ℝ, ∀ q ∈ shellO_S2, HasDerivAt (fun s => Φ_tilde s q) (Z_rad (Φ_tilde θ q)) θ)
    (hZ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Z_rad shellO_S2)
    (hm_sm : ContDiff ℝ (⊤ : ℕ∞) m)
    (hm'_sm : ContDiff ℝ (⊤ : ℕ∞) m')
    (hR_sm : ContDiff ℝ (⊤ : ℕ∞) R_jac)
    (hm_S2 : ∀ s : ℝ, m s ∈ unitSphere2 ∧ HasDerivAt m (m' s) s)
    (hR_0 : R_jac 0 = 0)
    (hR_L : R_jac L_mer = 0)
    (hR_d0 : HasDerivAt R_jac 1 0)
    (hR_dL : HasDerivAt R_jac (-1) L_mer)
    (hR_pos_Ioo : ∀ s ∈ Ioo 0 L_mer, 0 < R_jac s)
    (hodd_minus : ∀ s : ℝ, m (-s) = Φ_tilde Real.pi (m s))
    (hodd_plus : ∀ s : ℝ, m (L_mer + s) = Φ_tilde Real.pi (m (L_mer - s)))
    {r_aff0 R_0_sq : ℝ} {Ψ_aff : ℝ → Vec3 → Vec4}
    (hr0_pos : 0 < r_aff0)
    (hR0_pos : 0 < R_0_sq)
    (hΨ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Ψ_aff) (Ioo (-r_aff0) r_aff0 ×ˢ shellO_S2))
    (hΨ_Ω : ∀ r ∈ Ioo (-r_aff0) r_aff0, ∀ x ∈ shellO_S2, Ψ_aff r x ∈ Ω)
    {y_of_s s_of_y : ℝ → ℝ}
    (hy_maps_Ioo : ∀ s ∈ Ioo 0 L_mer, y_of_s s ∈ Ioo (-1 : ℝ) 1)
    (hs_cont : ContinuousOn s_of_y (Icc (-1 : ℝ) 1))
    (hs_sm : ContDiffOn ℝ (⊤ : ℕ∞) s_of_y (Ioo (-1 : ℝ) 1))
    (hs_maps_Icc : MapsTo s_of_y (Icc (-1 : ℝ) 1) (Icc 0 L_mer))
    (hs_maps_Ioo : MapsTo s_of_y (Ioo (-1 : ℝ) 1) (Ioo 0 L_mer))
    (hs_left_inv : ∀ s ∈ Icc 0 L_mer, s_of_y (y_of_s s) = s)
    (hs_deriv : ∀ y ∈ Ioo (-1 : ℝ) 1, HasDerivAt s_of_y (R_0_sq / R_jac (s_of_y y)) y)
    {G_aff : Sym2Field4} {Ξ_aff : Vec4 → Vec4}
    (hΞ_def : Ξ_aff = corotAffineMap4 ΦT Ψ_aff Φ_tilde m s_of_y Ω_rot)
    (hG_def : G_aff = pullbackSym2_4 Ξ_aff g)
    (hG_sm : ∀ α β : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun w => G_aff w α β) (affineGncBox4 r_aff0))
    (hG_symm : ∀ w ∈ affineGncBox4 r_aff0, (G_aff w).IsSymm)
    (hG_helix : ∀ s : ℝ, ∀ w ∈ affineGncBox4 r_aff0,
      G_aff (w + helixShift4 Ω_rot s) = G_aff w)
    (hp3_p1_0A : ∀ A : Fin 4, (A = 2 ∨ A = 3) →
      ∀ z ∈ affineGncBox4 r_aff0, z 1 = 0 →
        pderiv4 3 (pderiv4 1 (fun w => G_aff w 0 A)) z = 0) :
    ∃ h_y h_φ : ℝ → ℝ,
      ContinuousOn h_y (Icc (-1 : ℝ) 1) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) h_y (Ioo (-1 : ℝ) 1) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) h_φ (Ioo (-1 : ℝ) 1) ∧
      (∀ z ∈ affineGncBox4 r_aff0, z 1 = 0 →
        pderiv4 1 (fun w => G_aff w 0 2) z = h_y (z 2) ∧
        pderiv4 1 (fun w => G_aff w 2 0) z = h_y (z 2) ∧
        pderiv4 1 (fun w => G_aff w 0 3) z = h_φ (z 2) ∧
        pderiv4 1 (fun w => G_aff w 3 0) z = h_φ (z 2)) := by
  have hOpen_box : IsOpen (affineGncBox4 r_aff0) := isOpen_affineGncBox4 r_aff0
  have hOpen_sh : IsOpen shellO_S2 := isOpen_shellO_S2
  have hOpen_Ω : IsOpen Ω := hData_HI.vacuum.isOpen_domain
  have h0_mem_r : (0 : ℝ) ∈ Ioo (-r_aff0) r_aff0 := ⟨by linarith, hr0_pos⟩
  let mkZ : ℝ → ℝ → ℝ → ℝ → Vec4 := fun v r y φ =>
    (WithLp.equiv 2 (Fin 4 → ℝ)).symm ![v, r, y, φ]
  have hmk_box : ∀ v r y φ : ℝ, r ∈ Ioo (-r_aff0) r_aff0 → y ∈ Ioo (-1 : ℝ) 1 →
      mkZ v r y φ ∈ affineGncBox4 r_aff0 := fun _ _ _ _ hr hy => ⟨hr, hy⟩
  -- Step 1: pderiv4 1 G_{0A} z depends ONLY on z 2 on {z ∈ V_box | z 1 = 0}
  have hp1_only_y : ∀ A : Fin 4, (A = 2 ∨ A = 3) →
      ∀ z ∈ affineGncBox4 r_aff0, z 1 = 0 →
        pderiv4 1 (fun w => G_aff w 0 A) z =
          pderiv4 1 (fun w => G_aff w 0 A) (mkZ 0 0 (z 2) 0) := by
    intro A hA z hz hz1
    have hhelix_mem : ∀ s : ℝ, ∀ w : Vec4,
        w + helixShift4 Ω_rot s ∈ affineGncBox4 r_aff0 ↔ w ∈ affineGncBox4 r_aff0 :=
      fun s w => by simp [affineGncBox4, helixShift4]
    have hp1_sm : ContDiffOn ℝ (⊤ : ℕ∞) (pderiv4 1 (fun w => G_aff w 0 A)) (affineGncBox4 r_aff0) :=
      contDiffOn_pderiv4_of_isOpen hOpen_box (hG_sm 0 A) 1
    have hshift : z + helixShift4 Ω_rot (- z 0) = mkZ 0 0 (z 2) (z 3 - Ω_rot * z 0) := by
      ext i; fin_cases i <;> simp [mkZ, helixShift4, hz1]; ring
    have h1 := iterPderiv4_add_const_of_inv hOpen_box (hhelix_mem (- z 0)) (hG_sm 0 A)
      (fun w hw => congr_fun (congr_fun (hG_helix (- z 0) w hw) 0) A) [1] z hz
    rw [hshift] at h1
    change pderiv4 1 (fun w => G_aff w 0 A) (mkZ 0 0 (z 2) (z 3 - Ω_rot * z 0)) =
      pderiv4 1 (fun w => G_aff w 0 A) z at h1
    rw [← h1]
    -- Constancy in φ along φ ↦ mkZ 0 0 (z 2) φ
    let ψ_φ : ℝ → ℝ := fun φ => pderiv4 1 (fun w => G_aff w 0 A) (mkZ 0 0 (z 2) φ)
    have hψ_d0 : ∀ φ : ℝ, HasDerivAt ψ_φ 0 φ := by
      intro φ
      let γφ : ℝ → Vec4 := fun θ => mkZ 0 0 (z 2) θ
      have hγ_box : γφ φ ∈ affineGncBox4 r_aff0 := hmk_box 0 0 (z 2) φ h0_mem_r hz.2
      have hγ_d : HasDerivAt γφ (basisVec4 3) φ := by
        apply hasDerivAt_vec4_of_coords
        intro μ; fin_cases μ
        · exact hasDerivAt_const φ 0
        · exact hasDerivAt_const φ 0
        · exact hasDerivAt_const φ (z 2)
        · exact hasDerivAt_id φ
      have hd_p1 : DifferentiableAt ℝ (pderiv4 1 (fun w => G_aff w 0 A)) (γφ φ) :=
        (hp1_sm.contDiffAt (hOpen_box.mem_nhds hγ_box)).differentiableAt (by simp)
      have hc := hd_p1.hasFDerivAt.comp_hasDerivAt φ hγ_d
      change HasDerivAt ψ_φ (pderiv4 3 (pderiv4 1 (fun w => G_aff w 0 A)) (γφ φ)) φ at hc
      rwa [hp3_p1_0A A hA (γφ φ) hγ_box rfl] at hc
    have hψ_const : ∀ φ : ℝ, ψ_φ φ = ψ_φ 0 := fun φ =>
      (convex_univ.is_const_of_fderivWithin_eq_zero
        (fun θ _ => (hψ_d0 θ).differentiableAt.differentiableWithinAt)
        (fun θ _ => ContinuousLinearMap.ext fun c => by
          rw [fderivWithin_univ, (hψ_d0 θ).hasFDerivAt.fderiv]; simp)
        (mem_univ 0) (mem_univ φ)).symm
    exact hψ_const (z 3 - Ω_rot * z 0)
  -- Step 2: Smoothness of F_mer(r, s) and H_mer(s) on ℝ, and pole zeros H_mer 0 = H_mer L_mer = 0
  rcases exists_smooth_meridian_shift_numer (Ω_rot := Ω_rot) hData_HI.vacuum hData_HI.smooth_T
      hZ_sm hm_sm hm'_sm (fun s => (hm_S2 s).1) hr0_pos hΨ_sm hΨ_Ω with
    ⟨F_mer, H_mer, hHmer_sm, hFmer_eq, hFmer_d0⟩
  -- Identify G_aff (mkZ 0 r y φ) 0 2 at φ = 0 and φ = π
  have hΞ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Ξ_aff (affineGncBox4 r_aff0) := by
    rw [hΞ_def]
    let pr0 : Vec4 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)
    let pr1 : Vec4 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)
    let pr2 : Vec4 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)
    let pr3 : Vec4 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)
    have hq_sm : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun z : Vec4 => Φ_tilde (z 3 - Ω_rot * z 0) (m (s_of_y (z 2)))) (affineGncBox4 r_aff0) :=
      hΦ_sm.comp
        ((pr3.contDiff.contDiffOn.sub (contDiffOn_const.mul pr0.contDiff.contDiffOn)).prodMk
          (hm_sm.comp_contDiffOn (hs_sm.comp pr2.contDiff.contDiffOn fun _ hz => hz.2)))
        fun z _ => ⟨trivial, unitSphere2_subset_shellO_S2 (hm_S2 _).1⟩
    have hψ_sm : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun z : Vec4 => Ψ_aff (z 1) (Φ_tilde (z 3 - Ω_rot * z 0) (m (s_of_y (z 2)))))
        (affineGncBox4 r_aff0) :=
      hΨ_sm.comp (pr1.contDiff.contDiffOn.prodMk hq_sm) fun z hz =>
        ⟨hz.1, unitSphere2_subset_shellO_S2 (hΦ_S2 _ (hm_S2 _).1)⟩
    exact hData_HI.smooth_flow_T.comp (pr0.contDiff.contDiffOn.prodMk hψ_sm) fun z hz =>
      ⟨trivial, hΨ_Ω (z 1) hz.1 _ (unitSphere2_subset_shellO_S2 (hΦ_S2 _ (hm_S2 _).1))⟩
  have hG02_formula : ∀ r ∈ Ioo (-r_aff0) r_aff0, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ : ℝ,
      let s := s_of_y y
      let q := Φ_tilde φ (m s)
      G_aff (mkZ 0 r y φ) 0 2 =
        (R_0_sq / R_jac s) *
          bilinForm4 (g (Ψ_aff r q))
            (T (Ψ_aff r q) - Ω_rot • fderiv ℝ (Ψ_aff r) q (Z_rad q))
            (fderiv ℝ (Ψ_aff r) q (fderiv ℝ (Φ_tilde φ) (m s) (m' s))) := by
    intro r hr y hy φ s q
    let z := mkZ 0 r y φ
    have hz : z ∈ affineGncBox4 r_aff0 := hmk_box 0 r y φ hr hy
    have hms_sh : m s ∈ shellO_S2 := unitSphere2_subset_shellO_S2 (hm_S2 s).1
    have hq_sh : q ∈ shellO_S2 := unitSphere2_subset_shellO_S2 (hΦ_S2 φ (hm_S2 s).1)
    have hΞ_diff : DifferentiableAt ℝ Ξ_aff z :=
      (hΞ_sm.contDiffAt (hOpen_box.mem_nhds hz)).differentiableAt (by simp)
    have hbil : G_aff z 0 2 =
        bilinForm4 (g (Ξ_aff z))
          (fderiv ℝ Ξ_aff z (basisVec4 0)) (fderiv ℝ Ξ_aff z (basisVec4 2)) := by
      rw [hG_def]
      have hb := bilinForm4_pullbackSym2_4_eq (M := g) hΞ_diff (basisVec4 0) (basisVec4 2)
      simpa [bilinForm4, basisVec4, EuclideanSpace.single] using hb.symm
    have hΞ_z : Ξ_aff z = Ψ_aff r q := by
      rw [hΞ_def]; dsimp only [corotAffineMap4]
      have hm0 : z 0 = 0 := rfl
      have hm1 : z 1 = r := rfl
      have hm2 : z 2 = y := rfl
      have hm3 : z 3 = φ := rfl
      rw [hm0, hm1, hm2, hm3, mul_zero, sub_zero]
      exact hData_HI.flow_zero _ (hΨ_Ω r hr q hq_sh)
    have hΨr_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Ψ_aff r) shellO_S2 :=
      hΨ_sm.comp (contDiffOn_const.prodMk contDiffOn_id) fun x hx => ⟨hr, hx⟩
    have hΦφ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Φ_tilde φ) shellO_S2 :=
      hΦ_sm.comp (contDiffOn_const.prodMk contDiffOn_id) fun x hx => ⟨trivial, hx⟩
    have hΨr_diff : DifferentiableAt ℝ (Ψ_aff r) q :=
      (hΨr_sm.contDiffAt (hOpen_sh.mem_nhds hq_sh)).differentiableAt (by simp)
    have hΦφ_diff : DifferentiableAt ℝ (Φ_tilde φ) (m s) :=
      (hΦφ_sm.contDiffAt (hOpen_sh.mem_nhds hms_sh)).differentiableAt (by simp)
    have hcol0 : fderiv ℝ Ξ_aff z (basisVec4 0) =
        T (Ψ_aff r q) - Ω_rot • fderiv ℝ (Ψ_aff r) q (Z_rad q) := by
      let γ0 : ℝ → Vec4 := fun t => mkZ t r y φ
      have hγ0_at : γ0 0 = z := rfl
      have hγ0_d : HasDerivAt γ0 (basisVec4 0) 0 := by
        apply hasDerivAt_vec4_of_coords
        intro μ; fin_cases μ
        · exact hasDerivAt_id 0
        · exact hasDerivAt_const 0 r
        · exact hasDerivAt_const 0 y
        · exact hasDerivAt_const 0 φ
      have hc1 : HasDerivAt (Ξ_aff ∘ γ0) (fderiv ℝ Ξ_aff z (basisVec4 0)) 0 :=
        hΞ_diff.hasFDerivAt.comp_hasDerivAt 0 hγ0_d
      have hfn0 : (Ξ_aff ∘ γ0) = fun t : ℝ => ΦT t (Ψ_aff r (Φ_tilde (φ - Ω_rot * t) (m s))) := by
        ext t; rw [Function.comp_apply, hΞ_def]; rfl
      have hlin_d : HasDerivAt (fun t : ℝ => φ - Ω_rot * t) (-Ω_rot) 0 := by
        have h1 : HasDerivAt (fun t : ℝ => φ - Ω_rot * id t) (0 - Ω_rot * 1) 0 :=
          (hasDerivAt_const (0 : ℝ) φ).sub ((hasDerivAt_id (0 : ℝ)).const_mul Ω_rot)
        have hval : (0 : ℝ) - Ω_rot * 1 = -Ω_rot := by ring
        rwa [hval] at h1
      have hdΦ0 : HasDerivAt (fun t : ℝ => Φ_tilde (φ - Ω_rot * t) (m s)) ((-Ω_rot) • Z_rad q) 0 := by
        have h0_a : φ - Ω_rot * (0 : ℝ) = φ := by ring
        have hd_b : HasDerivAt (fun θ : ℝ => Φ_tilde θ (m s)) (Z_rad q) (φ - Ω_rot * 0) := by
          rw [h0_a]; exact hΦ_deriv φ (m s) hms_sh
        exact hd_b.scomp 0 hlin_d
      have h0_a : φ - Ω_rot * (0 : ℝ) = φ := by ring
      have hΨr_at0 : DifferentiableAt ℝ (Ψ_aff r) (Φ_tilde (φ - Ω_rot * 0) (m s)) := by
        rwa [h0_a]
      have hdγp : HasDerivAt (fun t : ℝ => Ψ_aff r (Φ_tilde (φ - Ω_rot * t) (m s)))
          (-(Ω_rot • fderiv ℝ (Ψ_aff r) q (Z_rad q))) 0 := by
        have h1 := hΨr_at0.hasFDerivAt.comp_hasDerivAt 0 hdΦ0
        rw [h0_a, map_smul, neg_smul] at h1; exact h1
      have hd_all := hasDerivAt_flow_comp_zero hData_HI (hΨ_Ω r hr q hq_sh)
        (by rw [h0_a]) hdγp
      rw [← sub_eq_add_neg] at hd_all
      exact hc1.unique (by rwa [hfn0])
    have hcol2 : fderiv ℝ Ξ_aff z (basisVec4 2) =
        (R_0_sq / R_jac s) • fderiv ℝ (Ψ_aff r) q (fderiv ℝ (Φ_tilde φ) (m s) (m' s)) := by
      let γ2 : ℝ → Vec4 := fun t => mkZ 0 r t φ
      have hγ2_at : γ2 y = z := rfl
      have hγ2_d : HasDerivAt γ2 (basisVec4 2) y := by
        apply hasDerivAt_vec4_of_coords
        intro μ; fin_cases μ
        · exact hasDerivAt_const y 0
        · exact hasDerivAt_const y r
        · exact hasDerivAt_id y
        · exact hasDerivAt_const y φ
      have hc2 : HasDerivAt (Ξ_aff ∘ γ2) (fderiv ℝ Ξ_aff z (basisVec4 2)) y := by
        have hΞ_d2 : DifferentiableAt ℝ Ξ_aff (γ2 y) := hΞ_diff
        exact hΞ_d2.hasFDerivAt.comp_hasDerivAt y hγ2_d
      have hev2 : (Ξ_aff ∘ γ2) =ᶠ[𝓝 y] fun t : ℝ => Ψ_aff r (Φ_tilde φ (m (s_of_y t))) := by
        filter_upwards [isOpen_Ioo.mem_nhds hy] with t ht
        rw [Function.comp_apply, hΞ_def]; dsimp only [corotAffineMap4, γ2, mkZ]
        simp only [WithLp.equiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
          mul_zero, sub_zero]
        exact hData_HI.flow_zero _ (hΨ_Ω r hr _
          (unitSphere2_subset_shellO_S2 (hΦ_S2 φ (hm_S2 _).1)))
      have hdm : HasDerivAt (m ∘ s_of_y) ((R_0_sq / R_jac s) • m' s) y :=
        (hm_S2 s).2.scomp y (hs_deriv y hy)
      have hdΦ : HasDerivAt (fun t : ℝ => Φ_tilde φ (m (s_of_y t)))
          (fderiv ℝ (Φ_tilde φ) (m s) ((R_0_sq / R_jac s) • m' s)) y :=
        hΦφ_diff.hasFDerivAt.comp_hasDerivAt y hdm
      have hdΨ : HasDerivAt (fun t : ℝ => Ψ_aff r (Φ_tilde φ (m (s_of_y t))))
          ((R_0_sq / R_jac s) • fderiv ℝ (Ψ_aff r) q (fderiv ℝ (Φ_tilde φ) (m s) (m' s))) y := by
        have h1 := hΨr_diff.hasFDerivAt.comp_hasDerivAt y hdΦ
        rwa [map_smul, map_smul] at h1
      exact (hc2.congr_of_eventuallyEq hev2.symm).unique hdΨ
    rw [hbil, hΞ_z, hcol0, hcol2, bilinForm4_smul_right]
  -- Evaluate pderiv4 1 G_{02} at φ = 0 and φ = π
  have hp1_at_0 : ∀ y ∈ Ioo (-1 : ℝ) 1,
      pderiv4 1 (fun w => G_aff w 0 2) (mkZ 0 0 y 0) =
        (R_0_sq / R_jac (s_of_y y)) * H_mer (s_of_y y) := by
    intro y hy
    let s := s_of_y y
    have hms_sh : m s ∈ shellO_S2 := unitSphere2_subset_shellO_S2 (hm_S2 s).1
    have hΦ0_id : fderiv ℝ (Φ_tilde 0) (m s) (m' s) = m' s := by
      have hev : Φ_tilde 0 =ᶠ[𝓝 (m s)] id := by
        filter_upwards [hOpen_sh.mem_nhds hms_sh] with x hx using hΦ_zero x hx
      rw [hev.fderiv_eq, (hasFDerivAt_id (𝕜 := ℝ) (m s)).fderiv]; rfl
    let γ1 : ℝ → Vec4 := fun r => mkZ 0 r y 0
    have hγ1_d : HasDerivAt γ1 (basisVec4 1) 0 := by
      apply hasDerivAt_vec4_of_coords
      intro μ; fin_cases μ
      · exact hasDerivAt_const 0 0
      · exact hasDerivAt_id 0
      · exact hasDerivAt_const 0 y
      · exact hasDerivAt_const 0 0
    have hd_G02 : DifferentiableAt ℝ (fun w => G_aff w 0 2) (γ1 0) :=
      ((hG_sm 0 2).contDiffAt (hOpen_box.mem_nhds (hmk_box 0 0 y 0 h0_mem_r hy))).differentiableAt
        (by simp)
    have hc1 : HasDerivAt ((fun w => G_aff w 0 2) ∘ γ1)
        (pderiv4 1 (fun w => G_aff w 0 2) (mkZ 0 0 y 0)) 0 :=
      hd_G02.hasFDerivAt.comp_hasDerivAt 0 hγ1_d
    have hev1 : ((fun w => G_aff w 0 2) ∘ γ1) =ᶠ[𝓝 (0 : ℝ)]
        fun r : ℝ => (R_0_sq / R_jac s) * F_mer r s := by
      filter_upwards [isOpen_Ioo.mem_nhds h0_mem_r] with r hr
      change G_aff (mkZ 0 r y 0) 0 2 = _
      rw [hG02_formula r hr y hy 0]
      rw [hΦ_zero (m s) hms_sh, hΦ0_id, hFmer_eq r hr s]
    exact (hc1.congr_of_eventuallyEq hev1.symm).unique ((hFmer_d0 s).const_mul (R_0_sq / R_jac s))
  -- Oddness of H_mer around 0 and L_mer
  have hneg_bil : ∀ (M : Matrix (Fin 4) (Fin 4) ℝ) (u v : Vec4),
      bilinForm4 M u (-v) = - bilinForm4 M u v := by
    intro M u v; rw [← neg_one_smul ℝ v, bilinForm4_smul_right]; ring
  have hΦpi_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Φ_tilde Real.pi) shellO_S2 :=
    hΦ_sm.comp (contDiffOn_const.prodMk contDiffOn_id) fun x hx => ⟨trivial, hx⟩
  have hH_odd0 : ∀ s ∈ Ioo 0 L_mer, H_mer (-s) = - H_mer s := by
    intro s hs
    let y := y_of_s s
    have hy : y ∈ Ioo (-1 : ℝ) 1 := hy_maps_Ioo s hs
    have hsy : s_of_y y = s := hs_left_inv s (Ioo_subset_Icc_self hs)
    have hms_sh : m s ∈ shellO_S2 := unitSphere2_subset_shellO_S2 (hm_S2 s).1
    have hΦpi_m : fderiv ℝ (Φ_tilde Real.pi) (m s) (m' s) = - m' (-s) := by
      have hd_lhs : HasDerivAt (fun τ : ℝ => m (-τ)) (- m' (-s)) s := by
        have h1 : HasDerivAt (m ∘ fun τ : ℝ => - id τ) ((-1 : ℝ) • m' (-s)) s :=
          (hm_S2 (-s)).2.scomp s (hasDerivAt_id s).neg
        rwa [neg_one_smul] at h1
      have hd_Φ : DifferentiableAt ℝ (Φ_tilde Real.pi) (m s) :=
        (hΦpi_sm.contDiffAt (hOpen_sh.mem_nhds hms_sh)).differentiableAt (by decide)
      have hd_rhs : HasDerivAt (fun τ : ℝ => Φ_tilde Real.pi (m τ))
          (fderiv ℝ (Φ_tilde Real.pi) (m s) (m' s)) s :=
        hd_Φ.hasFDerivAt.comp_hasDerivAt s (hm_S2 s).2
      have hfn : (fun τ : ℝ => m (-τ)) = fun τ : ℝ => Φ_tilde Real.pi (m τ) :=
        funext hodd_minus
      exact (hd_rhs.unique (hfn ▸ hd_lhs))
    let γ1 : ℝ → Vec4 := fun r => mkZ 0 r y Real.pi
    have hγ1_d : HasDerivAt γ1 (basisVec4 1) 0 := by
      apply hasDerivAt_vec4_of_coords
      intro μ; fin_cases μ
      · exact hasDerivAt_const 0 0
      · exact hasDerivAt_id 0
      · exact hasDerivAt_const 0 y
      · exact hasDerivAt_const 0 Real.pi
    have hd_G02 : DifferentiableAt ℝ (fun w => G_aff w 0 2) (γ1 0) :=
      ((hG_sm 0 2).contDiffAt
        (hOpen_box.mem_nhds (hmk_box 0 0 y Real.pi h0_mem_r hy))).differentiableAt (by simp)
    have hc1 : HasDerivAt ((fun w => G_aff w 0 2) ∘ γ1)
        (pderiv4 1 (fun w => G_aff w 0 2) (mkZ 0 0 y Real.pi)) 0 :=
      hd_G02.hasFDerivAt.comp_hasDerivAt 0 hγ1_d
    have hev1 : ((fun w => G_aff w 0 2) ∘ γ1) =ᶠ[𝓝 (0 : ℝ)]
        fun r : ℝ => (-(R_0_sq / R_jac s)) * F_mer r (-s) := by
      filter_upwards [isOpen_Ioo.mem_nhds h0_mem_r] with r hr
      change G_aff (mkZ 0 r y Real.pi) 0 2 = _
      rw [hG02_formula r hr y hy Real.pi]
      rw [hsy, hΦpi_m, ← hodd_minus s, map_neg, hneg_bil, ← hFmer_eq r hr (-s)]
      ring
    have hp1_pi : pderiv4 1 (fun w => G_aff w 0 2) (mkZ 0 0 y Real.pi) =
        (-(R_0_sq / R_jac s)) * H_mer (-s) :=
      (hc1.congr_of_eventuallyEq hev1.symm).unique ((hFmer_d0 (-s)).const_mul (-(R_0_sq / R_jac s)))
    have heq_0_pi : pderiv4 1 (fun w => G_aff w 0 2) (mkZ 0 0 y Real.pi) =
        pderiv4 1 (fun w => G_aff w 0 2) (mkZ 0 0 y 0) :=
      hp1_only_y 2 (Or.inl rfl) (mkZ 0 0 y Real.pi) (hmk_box 0 0 y Real.pi h0_mem_r hy) rfl
    rw [hp1_pi, hp1_at_0 y hy, hsy] at heq_0_pi
    have hc_ne : R_0_sq / R_jac s ≠ 0 := div_ne_zero hR0_pos.ne' (hR_pos_Ioo s hs).ne'
    have hmul : (R_0_sq / R_jac s) * (H_mer (-s) + H_mer s) = 0 := by linarith
    linarith [(mul_eq_zero.mp hmul).resolve_left hc_ne]
  have hH_oddL : ∀ s ∈ Ioo 0 L_mer, H_mer (2 * L_mer - s) = - H_mer s := by
    intro s hs
    let y := y_of_s s
    have hy : y ∈ Ioo (-1 : ℝ) 1 := hy_maps_Ioo s hs
    have hsy : s_of_y y = s := hs_left_inv s (Ioo_subset_Icc_self hs)
    have hms_sh : m s ∈ shellO_S2 := unitSphere2_subset_shellO_S2 (hm_S2 s).1
    have hodd_u : ∀ u : ℝ, m (2 * L_mer - u) = Φ_tilde Real.pi (m u) := by
      intro u
      have h1 := hodd_plus (L_mer - u)
      have ha : L_mer + (L_mer - u) = 2 * L_mer - u := by ring
      have hb : L_mer - (L_mer - u) = u := by ring
      rwa [ha, hb] at h1
    have hΦpi_m : fderiv ℝ (Φ_tilde Real.pi) (m s) (m' s) = - m' (2 * L_mer - s) := by
      have hd_lin : HasDerivAt (fun u : ℝ => 2 * L_mer - u) (-1) s := by
        have h1 : HasDerivAt (fun u : ℝ => 2 * L_mer - id u) (0 - 1) s :=
          (hasDerivAt_const s (2 * L_mer)).sub (hasDerivAt_id s)
        rwa [zero_sub] at h1
      have hd_lhs : HasDerivAt (fun u : ℝ => m (2 * L_mer - u)) (- m' (2 * L_mer - s)) s := by
        have h1 : HasDerivAt (m ∘ fun u : ℝ => 2 * L_mer - u) ((-1 : ℝ) • m' (2 * L_mer - s)) s :=
          (hm_S2 (2 * L_mer - s)).2.scomp s hd_lin
        rwa [neg_one_smul] at h1
      have hd_Φ : DifferentiableAt ℝ (Φ_tilde Real.pi) (m s) :=
        (hΦpi_sm.contDiffAt (hOpen_sh.mem_nhds hms_sh)).differentiableAt (by decide)
      have hd_rhs : HasDerivAt (fun u : ℝ => Φ_tilde Real.pi (m u))
          (fderiv ℝ (Φ_tilde Real.pi) (m s) (m' s)) s :=
        hd_Φ.hasFDerivAt.comp_hasDerivAt s (hm_S2 s).2
      have hfn : (fun u : ℝ => m (2 * L_mer - u)) = fun u : ℝ => Φ_tilde Real.pi (m u) :=
        funext hodd_u
      exact hd_rhs.unique (hfn ▸ hd_lhs)
    let γ1 : ℝ → Vec4 := fun r => mkZ 0 r y Real.pi
    have hγ1_d : HasDerivAt γ1 (basisVec4 1) 0 := by
      apply hasDerivAt_vec4_of_coords
      intro μ; fin_cases μ
      · exact hasDerivAt_const 0 0
      · exact hasDerivAt_id 0
      · exact hasDerivAt_const 0 y
      · exact hasDerivAt_const 0 Real.pi
    have hd_G02 : DifferentiableAt ℝ (fun w => G_aff w 0 2) (γ1 0) :=
      ((hG_sm 0 2).contDiffAt
        (hOpen_box.mem_nhds (hmk_box 0 0 y Real.pi h0_mem_r hy))).differentiableAt (by simp)
    have hc1 : HasDerivAt ((fun w => G_aff w 0 2) ∘ γ1)
        (pderiv4 1 (fun w => G_aff w 0 2) (mkZ 0 0 y Real.pi)) 0 :=
      hd_G02.hasFDerivAt.comp_hasDerivAt 0 hγ1_d
    have hev1 : ((fun w => G_aff w 0 2) ∘ γ1) =ᶠ[𝓝 (0 : ℝ)]
        fun r : ℝ => (-(R_0_sq / R_jac s)) * F_mer r (2 * L_mer - s) := by
      filter_upwards [isOpen_Ioo.mem_nhds h0_mem_r] with r hr
      change G_aff (mkZ 0 r y Real.pi) 0 2 = _
      rw [hG02_formula r hr y hy Real.pi]
      rw [hsy, hΦpi_m, ← hodd_u s, map_neg, hneg_bil, ← hFmer_eq r hr (2 * L_mer - s)]
      ring
    have hp1_pi : pderiv4 1 (fun w => G_aff w 0 2) (mkZ 0 0 y Real.pi) =
        (-(R_0_sq / R_jac s)) * H_mer (2 * L_mer - s) :=
      (hc1.congr_of_eventuallyEq hev1.symm).unique
        ((hFmer_d0 (2 * L_mer - s)).const_mul (-(R_0_sq / R_jac s)))
    have heq_0_pi : pderiv4 1 (fun w => G_aff w 0 2) (mkZ 0 0 y Real.pi) =
        pderiv4 1 (fun w => G_aff w 0 2) (mkZ 0 0 y 0) :=
      hp1_only_y 2 (Or.inl rfl) (mkZ 0 0 y Real.pi) (hmk_box 0 0 y Real.pi h0_mem_r hy) rfl
    rw [hp1_pi, hp1_at_0 y hy, hsy] at heq_0_pi
    have hc_ne : R_0_sq / R_jac s ≠ 0 := div_ne_zero hR0_pos.ne' (hR_pos_Ioo s hs).ne'
    have hmul : (R_0_sq / R_jac s) * (H_mer (2 * L_mer - s) + H_mer s) = 0 := by linarith
    linarith [(mul_eq_zero.mp hmul).resolve_left hc_ne]
  -- Deduce H_mer 0 = 0 and H_mer L_mer = 0 by sequential limit s_n = L_mer / (n + 2) → 0
  have hseq_tendsto : Tendsto (fun n : ℕ => L_mer / ((n : ℝ) + 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 2)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    simpa using tendsto_const_nhds.div_atTop h1
  have hseq_Ioo : ∀ n : ℕ, L_mer / ((n : ℝ) + 2) ∈ Ioo 0 L_mer := by
    intro n
    have hn2 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact ⟨by positivity, div_lt_self hL_pos hn2⟩
  have hH_0 : H_mer 0 = 0 := by
    have ht1 : Tendsto (fun n : ℕ => H_mer (-(L_mer / ((n : ℝ) + 2)))) atTop (𝓝 (H_mer 0)) := by
      have hneg : Tendsto (fun n : ℕ => -(L_mer / ((n : ℝ) + 2))) atTop (𝓝 0) := by
        simpa using hseq_tendsto.neg
      exact (hHmer_sm.continuous.tendsto 0).comp hneg
    have ht2 : Tendsto (fun n : ℕ => - H_mer (L_mer / ((n : ℝ) + 2))) atTop (𝓝 (- H_mer 0)) :=
      ((hHmer_sm.continuous.tendsto 0).comp hseq_tendsto).neg
    have hfn : (fun n : ℕ => H_mer (-(L_mer / ((n : ℝ) + 2)))) =
        fun n : ℕ => - H_mer (L_mer / ((n : ℝ) + 2)) :=
      funext fun n => hH_odd0 _ (hseq_Ioo n)
    rw [hfn] at ht1
    linarith [tendsto_nhds_unique ht1 ht2]
  have hH_L : H_mer L_mer = 0 := by
    let sn : ℕ → ℝ := fun n => L_mer - L_mer / ((n : ℝ) + 2)
    have hsn_Ioo : ∀ n : ℕ, sn n ∈ Ioo 0 L_mer := by
      intro n
      have h := hseq_Ioo n
      exact ⟨by dsimp [sn]; linarith [h.2], by dsimp [sn]; linarith [h.1]⟩
    have hsn_lim : Tendsto sn atTop (𝓝 L_mer) := by
      simpa [sn] using tendsto_const_nhds.sub hseq_tendsto
    have ht1 : Tendsto (fun n : ℕ => H_mer (2 * L_mer - sn n)) atTop (𝓝 (H_mer L_mer)) := by
      have h2 : Tendsto (fun n : ℕ => 2 * L_mer - sn n) atTop (𝓝 L_mer) := by
        have h := tendsto_const_nhds (x := 2 * L_mer).sub hsn_lim
        have hl : 2 * L_mer - L_mer = L_mer := by ring
        rwa [hl] at h
      exact (hHmer_sm.continuous.tendsto L_mer).comp h2
    have ht2 : Tendsto (fun n : ℕ => - H_mer (sn n)) atTop (𝓝 (- H_mer L_mer)) :=
      ((hHmer_sm.continuous.tendsto L_mer).comp hsn_lim).neg
    have hfn : (fun n : ℕ => H_mer (2 * L_mer - sn n)) = fun n : ℕ => - H_mer (sn n) :=
      funext fun n => hH_oddL _ (hsn_Ioo n)
    rw [hfn] at ht1
    linarith [tendsto_nhds_unique ht1 ht2]
  -- Step 3: Define Q_mer on ℝ (continuous on [0, L_mer]) and h_y, h_φ
  let Q_mer : ℝ → ℝ := fun s =>
    if s ≤ 0 then R_0_sq * deriv H_mer 0
    else if L_mer ≤ s then -(R_0_sq * deriv H_mer L_mer)
    else (R_0_sq / R_jac s) * H_mer s
  rcases slope_ratio_continuousOn_Icc (R_0_sq := R_0_sq) hL_pos hHmer_sm hR_sm
      hH_0 hH_L hR_0 hR_L hR_d0 hR_dL hR_pos_Ioo with ⟨hQ_cont, hQ_Ioo⟩
  let h_y : ℝ → ℝ := fun y => Q_mer (s_of_y y)
  let h_φ : ℝ → ℝ := fun y => pderiv4 1 (fun w => G_aff w 0 3) (mkZ 0 0 y 0)
  have hhy_cont : ContinuousOn h_y (Icc (-1 : ℝ) 1) :=
    hQ_cont.comp hs_cont hs_maps_Icc
  have hmk0_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun y : ℝ => mkZ 0 0 y 0) (Ioo (-1 : ℝ) 1) := by
    have hfn : (fun y : ℝ => mkZ 0 0 y 0) = fun y : ℝ => y • basisVec4 2 := by
      ext y i; fin_cases i <;> simp [mkZ, basisVec4, EuclideanSpace.single]
    rw [hfn]
    exact contDiff_id.contDiffOn.smul contDiffOn_const
  have hhy_eq_Ioo : ∀ y ∈ Ioo (-1 : ℝ) 1,
      h_y y = pderiv4 1 (fun w => G_aff w 0 2) (mkZ 0 0 y 0) :=
    fun y hy => (hQ_Ioo (s_of_y y) (hs_maps_Ioo hy)).trans (hp1_at_0 y hy).symm
  have hhy_sm : ContDiffOn ℝ (⊤ : ℕ∞) h_y (Ioo (-1 : ℝ) 1) :=
    ((contDiffOn_pderiv4_of_isOpen hOpen_box (hG_sm 0 2) 1).comp hmk0_sm
      fun y hy => hmk_box 0 0 y 0 h0_mem_r hy).congr fun y hy => hhy_eq_Ioo y hy
  have hhφ_sm : ContDiffOn ℝ (⊤ : ℕ∞) h_φ (Ioo (-1 : ℝ) 1) :=
    (contDiffOn_pderiv4_of_isOpen hOpen_box (hG_sm 0 3) 1).comp hmk0_sm
      fun y hy => hmk_box 0 0 y 0 h0_mem_r hy
  refine ⟨h_y, h_φ, hhy_cont, hhy_sm, hhφ_sm, ?_⟩
  intro z hz hz1
  have hsym_p1 : ∀ A : Fin 4,
      pderiv4 1 (fun w => G_aff w A 0) z = pderiv4 1 (fun w => G_aff w 0 A) z := by
    intro A
    have hev : (fun w => G_aff w A 0) =ᶠ[𝓝 z] fun w => G_aff w 0 A := by
      filter_upwards [hOpen_box.mem_nhds hz] with w hw
      simpa [Matrix.transpose_apply] using congr_fun (congr_fun (hG_symm w hw) 0) A
    unfold pderiv4; rw [hev.fderiv_eq]
  have h02 : pderiv4 1 (fun w => G_aff w 0 2) z = h_y (z 2) := by
    rw [hp1_only_y 2 (Or.inl rfl) z hz hz1, ← hhy_eq_Ioo (z 2) hz.2]
  have h03 : pderiv4 1 (fun w => G_aff w 0 3) z = h_φ (z 2) :=
    hp1_only_y 3 (Or.inr rfl) z hz hz1
  exact ⟨h02, (hsym_p1 2).trans h02, h03, (hsym_p1 3).trans h03⟩

/-- Tangential partial derivatives `(∂_0 F z = 0, ∂_2 F z = df, ∂_3 F z = 0)` at `z ∈ V` (`z 1 = 0`)
for any smooth function `F` on an open set `V ⊆ Vec4` that agrees on `{w ∈ V | w 1 = 0}` with a
1D profile `w ↦ f (w 2)`. -/
private lemma pderiv4_tangential_of_hor_profile
    {V : Set Vec4} (hOpen_V : IsOpen V)
    {F : Vec4 → ℝ} (hF_sm : ContDiffOn ℝ (⊤ : ℕ∞) F V)
    {f : ℝ → ℝ} {df : ℝ} {z : Vec4} (hz : z ∈ V) (hz1 : z 1 = 0)
    (hhor_eq : ∀ w ∈ V, w 1 = 0 → F w = f (w 2))
    (hdf : HasDerivAt f df (z 2)) :
    pderiv4 0 F z = 0 ∧ pderiv4 2 F z = df ∧ pderiv4 3 F z = 0 := by
  have hF_d : DifferentiableAt ℝ F z :=
    (hF_sm.contDiffAt (hOpen_V.mem_nhds hz)).differentiableAt (by decide)
  have hcurve : ∀ D : Fin 4,
      let γ : ℝ → Vec4 := fun t => z + (t - z D) • basisVec4 D
      γ (z D) = z ∧
      HasDerivAt γ (basisVec4 D) (z D) ∧
      HasDerivAt (F ∘ γ) (pderiv4 D F z) (z D) ∧
      (∀ᶠ t in 𝓝 (z D), γ t ∈ V) := by
    intro D γ
    have hγ_at : γ (z D) = z := by simp [γ]
    have hγ_d : HasDerivAt γ (basisVec4 D) (z D) := by
      have h1 : HasDerivAt (fun t : ℝ => t - z D) 1 (z D) := by
        have h := (hasDerivAt_id (z D)).sub_const (z D)
        exact h
      have h2 := h1.smul_const (basisVec4 D)
      rw [one_smul] at h2
      simpa [γ] using h2.const_add z
    have hF_d' : DifferentiableAt ℝ F (γ (z D)) := by rwa [hγ_at]
    have hc : HasDerivAt (F ∘ γ) (pderiv4 D F z) (z D) := by
      have h1 := hF_d'.hasFDerivAt.comp_hasDerivAt (z D) hγ_d
      rwa [hγ_at] at h1
    have hmem : ∀ᶠ t in 𝓝 (z D), γ t ∈ V :=
      hγ_d.continuousAt.tendsto.eventually (hγ_at.symm ▸ hOpen_V.mem_nhds hz)
    exact ⟨hγ_at, hγ_d, hc, hmem⟩
  refine ⟨?_, ?_, ?_⟩
  · rcases hcurve 0 with ⟨_, _, hc, hmem⟩
    have hev : (F ∘ fun t => z + (t - z 0) • basisVec4 0) =ᶠ[𝓝 (z 0)]
        fun _ => f (z 2) := by
      filter_upwards [hmem] with t ht
      have ht1 : (z + (t - z 0) • basisVec4 0) 1 = 0 := by
        simp [hz1, basisVec4, EuclideanSpace.single]
      have ht2 : (z + (t - z 0) • basisVec4 0) 2 = z 2 := by
        simp [basisVec4, EuclideanSpace.single]
      change F (z + (t - z 0) • basisVec4 0) = f (z 2)
      rw [hhor_eq _ ht ht1, ht2]
    exact (hc.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_const (z 0) (f (z 2)))
  · rcases hcurve 2 with ⟨_, _, hc, hmem⟩
    have hev : (F ∘ fun t => z + (t - z 2) • basisVec4 2) =ᶠ[𝓝 (z 2)] f := by
      filter_upwards [hmem] with t ht
      have ht1 : (z + (t - z 2) • basisVec4 2) 1 = 0 := by
        simp [hz1, basisVec4, EuclideanSpace.single]
      have ht2 : (z + (t - z 2) • basisVec4 2) 2 = t := by
        simp [basisVec4, EuclideanSpace.single]
      change F (z + (t - z 2) • basisVec4 2) = f t
      rw [hhor_eq _ ht ht1, ht2]
    exact (hc.congr_of_eventuallyEq hev.symm).unique hdf
  · rcases hcurve 3 with ⟨_, _, hc, hmem⟩
    have hev : (F ∘ fun t => z + (t - z 3) • basisVec4 3) =ᶠ[𝓝 (z 3)]
        fun _ => f (z 2) := by
      filter_upwards [hmem] with t ht
      have ht1 : (z + (t - z 3) • basisVec4 3) 1 = 0 := by
        simp [hz1, basisVec4, EuclideanSpace.single]
      have ht2 : (z + (t - z 3) • basisVec4 3) 2 = z 2 := by
        simp [basisVec4, EuclideanSpace.single]
      change F (z + (t - z 3) • basisVec4 3) = f (z 2)
      rw [hhor_eq _ ht ht1, ht2]
    exact (hc.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_const (z 3) (f (z 2)))

/-- Splitting principle for `2π`-periodic `helixShift4`-invariant horizon PDEs:
if `Ω_rot * ∂_3 (∂_1 F) z + E (z 2) = 0` on `{z ∈ V | z 1 = 0}` with `Ω_rot ≠ 0`, then both
`IsAxialFlatUpTo V 1 F` and `∀ y ∈ Ioo (-1) 1, E y = 0` hold simultaneously. -/
private lemma helix_periodic_const_rhs_split
    {r_aff0 Ω_rot : ℝ} (hr0_pos : 0 < r_aff0) (hΩ_ne : Ω_rot ≠ 0)
    {V : Set Vec4} (hOpen_V : IsOpen V) (hV_sub : V ⊆ affineGncBox4 r_aff0)
    (hhor_V : ∀ z ∈ affineGncBox4 r_aff0, z 1 = 0 → z ∈ V)
    {F : Vec4 → ℝ} (hF_sm : ContDiffOn ℝ (⊤ : ℕ∞) F (affineGncBox4 r_aff0))
    (hhelix : ∀ s : ℝ, ∀ w ∈ affineGncBox4 r_aff0, F (w + helixShift4 Ω_rot s) = F w)
    (hper : ∀ w ∈ affineGncBox4 r_aff0, F (w + periodShift4) = F w)
    (hF_0 : IsAxialFlatUpTo V 0 F)
    {E : ℝ → ℝ}
    (heq : ∀ z ∈ V, z 1 = 0 → Ω_rot * pderiv4 3 (pderiv4 1 F) z + E (z 2) = 0) :
    IsAxialFlatUpTo V 1 F ∧ (∀ y ∈ Ioo (-1 : ℝ) 1, E y = 0) := by
  have hOpen_box : IsOpen (affineGncBox4 r_aff0) := isOpen_affineGncBox4 r_aff0
  have h0_r : (0 : ℝ) ∈ Ioo (-r_aff0) r_aff0 := ⟨by linarith, hr0_pos⟩
  have hper_mem : ∀ w : Vec4,
      w + periodShift4 ∈ affineGncBox4 r_aff0 ↔ w ∈ affineGncBox4 r_aff0 :=
    fun w => by simp [affineGncBox4, periodShift4]
  let K : Vec4 → ℝ := pderiv4 1 F
  have hK_sm : ContDiffOn ℝ (⊤ : ℕ∞) K (affineGncBox4 r_aff0) :=
    contDiffOn_pderiv4_of_isOpen hOpen_box hF_sm 1
  have hK_per : ∀ w ∈ affineGncBox4 r_aff0, K (w + periodShift4) = K w :=
    fun w hw => iterPderiv4_add_const_of_inv hOpen_box hper_mem hF_sm hper [1] w hw
  have hE_zero : ∀ y ∈ Ioo (-1 : ℝ) 1, E y = 0 := by
    intro y hy
    let γ : ℝ → Vec4 := fun φ => (WithLp.equiv 2 (Fin 4 → ℝ)).symm ![0, 0, y, φ]
    have hγ_box : ∀ φ : ℝ, γ φ ∈ affineGncBox4 r_aff0 := fun _ => ⟨h0_r, hy⟩
    have hγ_1 : ∀ φ : ℝ, (γ φ) 1 = 0 := fun _ => rfl
    have hγ_2 : ∀ φ : ℝ, (γ φ) 2 = y := fun _ => rfl
    have hγ_d : ∀ φ : ℝ, HasDerivAt γ (basisVec4 3) φ := by
      intro φ
      apply hasDerivAt_vec4_of_coords
      intro μ; fin_cases μ
      · exact hasDerivAt_const φ 0
      · exact hasDerivAt_const φ 0
      · exact hasDerivAt_const φ y
      · exact hasDerivAt_id φ
    have hK_deriv_γ : ∀ φ : ℝ, HasDerivAt (fun θ => K (γ θ)) (pderiv4 3 K (γ φ)) φ := by
      intro φ
      have hK_d : DifferentiableAt ℝ K (γ φ) :=
        (hK_sm.contDiffAt (hOpen_box.mem_nhds (hγ_box φ))).differentiableAt (by decide)
      exact hK_d.hasFDerivAt.comp_hasDerivAt φ (hγ_d φ)
    have hK_per_γ : K (γ (2 * Real.pi)) = K (γ 0) := by
      have hsh : γ 0 + periodShift4 = γ (2 * Real.pi) := by
        ext i; fin_cases i <;> simp [γ, periodShift4]
      rw [← hsh]
      exact hK_per (γ 0) (hγ_box 0)
    have hψ_const : ∀ φ : ℝ, pderiv4 3 K (γ φ) = - E y / Ω_rot := by
      intro φ
      have hz_V : γ φ ∈ V := hhor_V (γ φ) (hγ_box φ) (hγ_1 φ)
      have h1 := heq (γ φ) hz_V (hγ_1 φ)
      rw [hγ_2 φ] at h1
      rw [eq_div_iff hΩ_ne]
      linarith
    have hψ_d0 : ∀ φ : ℝ, HasDerivAt (fun θ => pderiv4 3 K (γ θ)) 0 φ := by
      intro φ
      have hfn : (fun θ => pderiv4 3 K (γ θ)) = fun _ => - E y / Ω_rot := funext hψ_const
      rw [hfn]
      exact hasDerivAt_const φ (- E y / Ω_rot)
    have h0_at0 : pderiv4 3 K (γ 0) = 0 :=
      periodic_deriv_zero_of_const_deriv hK_per_γ hK_deriv_γ hψ_d0 0
    have hval := hψ_const 0
    rw [h0_at0] at hval
    have hmul : - E y = 0 := (div_eq_zero_iff.mp hval.symm).resolve_right hΩ_ne
    linarith
  refine ⟨?_, hE_zero⟩
  refine upgrade_isAxialFlatUpTo_succ_of_helix hOpen_V hV_sub hF_sm hhelix hF_0 ?_
  intro z hz hz1
  change pderiv4 1 (pderiv4 3 F) z = 0
  rw [pderiv4_comm_of_contDiffOn hOpen_V (hF_sm.mono hV_sub) hz 1 3]
  have h1 := heq z hz hz1
  rw [hE_zero (z 2) (hV_sub hz).2, add_zero] at h1
  exact (mul_eq_zero.mp h1).resolve_left hΩ_ne

/-- Complete horizon Christoffel symbols and 1st transverse inverse-metric derivatives at
`z ∈ affineGncRegSet4 G_aff Ξ_aff r_aff0` with `z 1 = 0`. -/
private lemma affineGnc_horizon_christoffel_profiles
    {G_aff : Sym2Field4} {Ξ_aff : Vec4 → Vec4} {r_aff0 R_0_sq : ℝ}
    {P h_y h_φ : ℝ → ℝ}
    (hR0_pos : 0 < R_0_sq)
    (hP_sm : ContDiffOn ℝ (⊤ : ℕ∞) P (Ioo (-1 : ℝ) 1))
    (hP_pos : ∀ y ∈ Ioo (-1 : ℝ) 1, 0 < P y)
    (hOpen_reg : IsOpen (affineGncRegSet4 G_aff Ξ_aff r_aff0))
    (hinv_eq : ∀ w ∈ affineGncRegSet4 G_aff Ξ_aff r_aff0,
      (G_aff w)⁻¹ =
        boostedGncInvMat4 1 1 (G_aff w 0 0) (G_aff w 0 2) (G_aff w 0 3)
          (G_aff w 2 2) (G_aff w 2 3) (G_aff w 3 3))
    (hΓ_0 : ∀ w ∈ affineGncRegSet4 G_aff Ξ_aff r_aff0, ∀ μ ν : Fin 4,
      christoffel4 G_aff w 0 μ ν = -(1 / 2 : ℝ) * pderiv4 1 (fun u => G_aff u μ ν) w)
    (hΓ_1ν : ∀ w ∈ affineGncRegSet4 G_aff Ξ_aff r_aff0, ∀ σ ν : Fin 4,
      christoffel4 G_aff w σ 1 ν =
        (1 / 2 : ℝ) * ∑ ρ : Fin 4, (G_aff w)⁻¹ σ ρ * pderiv4 1 (fun u => G_aff u ν ρ) w ∧
      christoffel4 G_aff w σ ν 1 =
        (1 / 2 : ℝ) * ∑ ρ : Fin 4, (G_aff w)⁻¹ σ ρ * pderiv4 1 (fun u => G_aff u ν ρ) w)
    (hG_sm : ∀ α β : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun w => G_aff w α β) (affineGncBox4 r_aff0))
    (hG_hor : ∀ z ∈ affineGncBox4 r_aff0, z 1 = 0 →
      G_aff z 0 0 = 0 ∧
      pderiv4 1 (fun w => G_aff w 0 0) z = 0 ∧
      G_aff z 0 2 = 0 ∧ G_aff z 2 0 = 0 ∧
      G_aff z 0 3 = 0 ∧ G_aff z 3 0 = 0 ∧
      G_aff z 2 2 = R_0_sq / P (z 2) ∧
      G_aff z 2 3 = 0 ∧ G_aff z 3 2 = 0 ∧
      G_aff z 3 3 = R_0_sq * P (z 2) ∧
      (jacobianMat4 Ξ_aff z).det ≠ 0)
    (hbase0 : ∀ α β : Fin 4,
      IsAxialFlatUpTo (affineGncRegSet4 G_aff Ξ_aff r_aff0) 0 (fun w => G_aff w α β))
    (hshift : ∀ z ∈ affineGncBox4 r_aff0, z 1 = 0 →
      pderiv4 1 (fun w => G_aff w 0 2) z = h_y (z 2) ∧
      pderiv4 1 (fun w => G_aff w 2 0) z = h_y (z 2) ∧
      pderiv4 1 (fun w => G_aff w 0 3) z = h_φ (z 2) ∧
      pderiv4 1 (fun w => G_aff w 3 0) z = h_φ (z 2))
    {z : Vec4} (hz : z ∈ affineGncRegSet4 G_aff Ξ_aff r_aff0) (hz1 : z 1 = 0) :
    let y := z 2
    pderiv4 1 (fun w => (G_aff w)⁻¹ 1 2) z = -(P y / R_0_sq) * h_y y ∧
    pderiv4 1 (fun w => (G_aff w)⁻¹ 2 1) z = -(P y / R_0_sq) * h_y y ∧
    pderiv4 1 (fun w => (G_aff w)⁻¹ 1 3) z = -(1 / (R_0_sq * P y)) * h_φ y ∧
    pderiv4 1 (fun w => (G_aff w)⁻¹ 3 1) z = -(1 / (R_0_sq * P y)) * h_φ y ∧
    christoffel4 G_aff z 0 0 2 = -(1 / 2 : ℝ) * h_y y ∧
    christoffel4 G_aff z 0 2 0 = -(1 / 2 : ℝ) * h_y y ∧
    christoffel4 G_aff z 0 0 3 = -(1 / 2 : ℝ) * h_φ y ∧
    christoffel4 G_aff z 0 3 0 = -(1 / 2 : ℝ) * h_φ y ∧
    christoffel4 G_aff z 1 1 0 = 0 ∧
    christoffel4 G_aff z 1 0 1 = 0 ∧
    christoffel4 G_aff z 1 2 0 = 0 ∧
    christoffel4 G_aff z 1 0 2 = 0 ∧
    christoffel4 G_aff z 1 3 0 = 0 ∧
    christoffel4 G_aff z 1 0 3 = 0 ∧
    christoffel4 G_aff z 1 1 2 = (1 / 2 : ℝ) * h_y y ∧
    christoffel4 G_aff z 1 2 1 = (1 / 2 : ℝ) * h_y y ∧
    christoffel4 G_aff z 1 1 3 = (1 / 2 : ℝ) * h_φ y ∧
    christoffel4 G_aff z 1 3 1 = (1 / 2 : ℝ) * h_φ y ∧
    christoffel4 G_aff z 2 1 0 = (1 / 2 : ℝ) * (P y / R_0_sq) * h_y y ∧
    christoffel4 G_aff z 3 1 0 = (1 / 2 : ℝ) * (1 / (R_0_sq * P y)) * h_φ y ∧
    christoffel4 G_aff z 2 2 2 = - deriv P y / (2 * P y) ∧
    christoffel4 G_aff z 2 2 3 = 0 ∧
    christoffel4 G_aff z 2 3 2 = 0 ∧
    christoffel4 G_aff z 2 3 3 = - P y * deriv P y / 2 ∧
    christoffel4 G_aff z 3 2 2 = 0 ∧
    christoffel4 G_aff z 3 2 3 = deriv P y / (2 * P y) ∧
    christoffel4 G_aff z 3 3 2 = deriv P y / (2 * P y) ∧
    christoffel4 G_aff z 3 3 3 = 0 := by
  dsimp only
  let V_reg := affineGncRegSet4 G_aff Ξ_aff r_aff0
  have hV_sub : V_reg ⊆ affineGncBox4 r_aff0 := fun _ hw => hw.1
  have hy : z 2 ∈ Ioo (-1 : ℝ) 1 := hz.1.2
  have hPy_pos : 0 < P (z 2) := hP_pos (z 2) hy
  have hPy_ne : P (z 2) ≠ 0 := hPy_pos.ne'
  have hR0_ne : R_0_sq ≠ 0 := hR0_pos.ne'
  have hP_d : HasDerivAt P (deriv P (z 2)) (z 2) :=
    ((hP_sm.contDiffAt (isOpen_Ioo.mem_nhds hy)).differentiableAt (by decide)).hasDerivAt
  have hh := hG_hor z hz.1 hz1
  have hsh := hshift z hz.1 hz1
  have hinv_z := hinv_eq z hz
  -- Inverse metric entries at z
  have hΔ_z : G_aff z 2 2 * G_aff z 3 3 - (G_aff z 2 3) ^ 2 = R_0_sq ^ 2 := by
    rw [hh.2.2.2.2.2.2.1, hh.2.2.2.2.2.2.2.1, hh.2.2.2.2.2.2.2.2.2.1]
    field_simp [hPy_ne]; ring
  have hg_inv_z :
      (G_aff z)⁻¹ 1 0 = 1 ∧ (G_aff z)⁻¹ 1 1 = 0 ∧
      (G_aff z)⁻¹ 1 2 = 0 ∧ (G_aff z)⁻¹ 2 1 = 0 ∧
      (G_aff z)⁻¹ 1 3 = 0 ∧ (G_aff z)⁻¹ 3 1 = 0 ∧
      (G_aff z)⁻¹ 2 0 = 0 ∧ (G_aff z)⁻¹ 3 0 = 0 ∧
      (G_aff z)⁻¹ 2 2 = P (z 2) / R_0_sq ∧ (G_aff z)⁻¹ 2 3 = 0 ∧
      (G_aff z)⁻¹ 3 2 = 0 ∧ (G_aff z)⁻¹ 3 3 = 1 / (R_0_sq * P (z 2)) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hinv_z]; simp [boostedGncInvMat4]
    · rw [hinv_z]; simp [boostedGncInvMat4, hh.1, hh.2.2.1, hh.2.2.2.2.1]
    · rw [hinv_z]; simp [boostedGncInvMat4, hh.2.2.1, hh.2.2.2.2.1]
    · rw [hinv_z]; simp [boostedGncInvMat4, hh.2.2.1, hh.2.2.2.2.1]
    · rw [hinv_z]; simp [boostedGncInvMat4, hh.2.2.1, hh.2.2.2.2.1]
    · rw [hinv_z]; simp [boostedGncInvMat4, hh.2.2.1, hh.2.2.2.2.1]
    · rw [hinv_z]; simp [boostedGncInvMat4]
    · rw [hinv_z]; simp [boostedGncInvMat4]
    · rw [hinv_z]
      change G_aff z 3 3 / (G_aff z 2 2 * G_aff z 3 3 - (G_aff z 2 3) ^ 2) = P (z 2) / R_0_sq
      rw [hΔ_z, hh.2.2.2.2.2.2.2.2.2.1]
      field_simp [hR0_ne]
    · rw [hinv_z]; simp [boostedGncInvMat4, hh.2.2.2.2.2.2.2.1]
    · rw [hinv_z]; simp [boostedGncInvMat4, hh.2.2.2.2.2.2.2.1]
    · rw [hinv_z]
      change G_aff z 2 2 / (G_aff z 2 2 * G_aff z 3 3 - (G_aff z 2 3) ^ 2) = 1 / (R_0_sq * P (z 2))
      rw [hΔ_z, hh.2.2.2.2.2.2.1]
      field_simp [hR0_ne, hPy_ne]
  -- Transverse ∂_1 of (G_aff ·)⁻¹ 1 2, 2 1, 1 3, 3 1 at z
  let Δ_fn : Vec4 → ℝ := fun w => G_aff w 2 2 * G_aff w 3 3 - (G_aff w 2 3) ^ 2
  have hΔ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Δ_fn V_reg :=
    ((((hG_sm 2 2).mono hV_sub).mul ((hG_sm 3 3).mono hV_sub)).sub
      (((hG_sm 2 3).mono hV_sub).pow 2))
  have hd_Δinv : DifferentiableAt ℝ (fun w => (Δ_fn w)⁻¹) z :=
    ((hΔ_sm.inv fun _ hw => hw.2.1).contDiffAt (hOpen_reg.mem_nhds hz)).differentiableAt (by decide)
  have hd_G : ∀ α β : Fin 4, DifferentiableAt ℝ (fun w => G_aff w α β) z :=
    fun α β => (((hG_sm α β).mono hV_sub).contDiffAt
      (hOpen_reg.mem_nhds hz)).differentiableAt (by decide)
  have hp1_inv12 : pderiv4 1 (fun w => (G_aff w)⁻¹ 1 2) z = -(P (z 2) / R_0_sq) * h_y (z 2) := by
    let num12 : Vec4 → ℝ := fun w => G_aff w 2 3 * G_aff w 0 3 - G_aff w 3 3 * G_aff w 0 2
    have hev : (fun w => (G_aff w)⁻¹ 1 2) =ᶠ[𝓝 z] fun w => num12 w * (Δ_fn w)⁻¹ := by
      filter_upwards [hOpen_reg.mem_nhds hz] with w hw
      rw [hinv_eq w hw]
      simp only [boostedGncInvMat4, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, one_mul, div_eq_mul_inv]
      rfl
    have hd_num : DifferentiableAt ℝ num12 z :=
      ((hd_G 2 3).fun_mul (hd_G 0 3)).sub ((hd_G 3 3).fun_mul (hd_G 0 2))
    have hnum_z : num12 z = 0 := by
      dsimp only [num12]; rw [hh.2.2.1, hh.2.2.2.2.1]; ring
    have hp1_num : pderiv4 1 num12 z = -(R_0_sq * P (z 2)) * h_y (z 2) := by
      let f1 : Vec4 → ℝ := fun w => G_aff w 2 3 * G_aff w 0 3
      let f2 : Vec4 → ℝ := fun w => G_aff w 3 3 * G_aff w 0 2
      change fderiv ℝ (f1 - f2) z (basisVec4 1) = _
      rw [fderiv_sub ((hd_G 2 3).fun_mul (hd_G 0 3)) ((hd_G 3 3).fun_mul (hd_G 0 2))]
      change pderiv4 1 f1 z - pderiv4 1 f2 z = _
      dsimp only [f1, f2]
      rw [pderiv4_mul (hd_G 2 3) (hd_G 0 3) 1, pderiv4_mul (hd_G 3 3) (hd_G 0 2) 1,
          hh.2.2.2.2.2.2.2.1, hh.2.2.2.2.1, hh.2.2.2.2.2.2.2.2.2.1, hh.2.2.1, hsh.1]
      ring
    have heq_p : pderiv4 1 (fun w => (G_aff w)⁻¹ 1 2) z =
        pderiv4 1 (fun w => num12 w * (Δ_fn w)⁻¹) z := by
      change fderiv ℝ (fun w => (G_aff w)⁻¹ 1 2) z (basisVec4 1) = _
      rw [hev.fderiv_eq]; rfl
    rw [heq_p, pderiv4_mul hd_num hd_Δinv 1, hp1_num, hnum_z]
    dsimp only [Δ_fn]; rw [hΔ_z]
    field_simp [hR0_ne]; ring
  have hp1_inv21 : pderiv4 1 (fun w => (G_aff w)⁻¹ 2 1) z = -(P (z 2) / R_0_sq) * h_y (z 2) := by
    have hev : (fun w => (G_aff w)⁻¹ 2 1) =ᶠ[𝓝 z] fun w => (G_aff w)⁻¹ 1 2 := by
      filter_upwards [hOpen_reg.mem_nhds hz] with w hw
      rw [hinv_eq w hw]; rfl
    have heq_p : pderiv4 1 (fun w => (G_aff w)⁻¹ 2 1) z =
        pderiv4 1 (fun w => (G_aff w)⁻¹ 1 2) z := by
      change fderiv ℝ (fun w => (G_aff w)⁻¹ 2 1) z (basisVec4 1) = _
      rw [hev.fderiv_eq]; rfl
    rw [heq_p, hp1_inv12]
  have hp1_inv13 : pderiv4 1 (fun w => (G_aff w)⁻¹ 1 3) z = -(1 / (R_0_sq * P (z 2))) * h_φ (z 2) := by
    let num13 : Vec4 → ℝ := fun w => G_aff w 2 3 * G_aff w 0 2 - G_aff w 2 2 * G_aff w 0 3
    have hev : (fun w => (G_aff w)⁻¹ 1 3) =ᶠ[𝓝 z] fun w => num13 w * (Δ_fn w)⁻¹ := by
      filter_upwards [hOpen_reg.mem_nhds hz] with w hw
      rw [hinv_eq w hw]
      simp only [boostedGncInvMat4, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, one_mul, div_eq_mul_inv]
      dsimp only [num13, Δ_fn]; ring
    have hd_num : DifferentiableAt ℝ num13 z :=
      ((hd_G 2 3).fun_mul (hd_G 0 2)).sub ((hd_G 2 2).fun_mul (hd_G 0 3))
    have hnum_z : num13 z = 0 := by
      dsimp only [num13]; rw [hh.2.2.1, hh.2.2.2.2.1]; ring
    have hp1_num : pderiv4 1 num13 z = -(R_0_sq / P (z 2)) * h_φ (z 2) := by
      let f1 : Vec4 → ℝ := fun w => G_aff w 2 3 * G_aff w 0 2
      let f2 : Vec4 → ℝ := fun w => G_aff w 2 2 * G_aff w 0 3
      change fderiv ℝ (f1 - f2) z (basisVec4 1) = _
      rw [fderiv_sub ((hd_G 2 3).fun_mul (hd_G 0 2)) ((hd_G 2 2).fun_mul (hd_G 0 3))]
      change pderiv4 1 f1 z - pderiv4 1 f2 z = _
      dsimp only [f1, f2]
      rw [pderiv4_mul (hd_G 2 3) (hd_G 0 2) 1, pderiv4_mul (hd_G 2 2) (hd_G 0 3) 1,
          hh.2.2.2.2.2.2.2.1, hh.2.2.1, hh.2.2.2.2.2.2.1, hh.2.2.2.2.1, hsh.2.2.1]
      ring
    have heq_p : pderiv4 1 (fun w => (G_aff w)⁻¹ 1 3) z =
        pderiv4 1 (fun w => num13 w * (Δ_fn w)⁻¹) z := by
      change fderiv ℝ (fun w => (G_aff w)⁻¹ 1 3) z (basisVec4 1) = _
      rw [hev.fderiv_eq]; rfl
    rw [heq_p, pderiv4_mul hd_num hd_Δinv 1, hp1_num, hnum_z]
    dsimp only [Δ_fn]; rw [hΔ_z]
    field_simp [hR0_ne, hPy_ne]; ring
  have hp1_inv31 : pderiv4 1 (fun w => (G_aff w)⁻¹ 3 1) z = -(1 / (R_0_sq * P (z 2))) * h_φ (z 2) := by
    have hev : (fun w => (G_aff w)⁻¹ 3 1) =ᶠ[𝓝 z] fun w => (G_aff w)⁻¹ 1 3 := by
      filter_upwards [hOpen_reg.mem_nhds hz] with w hw
      rw [hinv_eq w hw]; rfl
    have heq_p : pderiv4 1 (fun w => (G_aff w)⁻¹ 3 1) z =
        pderiv4 1 (fun w => (G_aff w)⁻¹ 1 3) z := by
      change fderiv ℝ (fun w => (G_aff w)⁻¹ 3 1) z (basisVec4 1) = _
      rw [hev.fderiv_eq]; rfl
    rw [heq_p, hp1_inv13]
  -- Tangential partial derivatives of G_aff at z
  have hd_Pinv : HasDerivAt (fun τ => R_0_sq / P τ) (- R_0_sq * deriv P (z 2) / (P (z 2)) ^ 2) (z 2) := by
    have h1 := (hasDerivAt_const (z 2) R_0_sq).fun_div hP_d hPy_ne
    have hval : (0 * P (z 2) - R_0_sq * deriv P (z 2)) / (P (z 2)) ^ 2 =
        - R_0_sq * deriv P (z 2) / (P (z 2)) ^ 2 := by ring
    rwa [hval] at h1
  have hd_Pmul : HasDerivAt (fun τ => R_0_sq * P τ) (R_0_sq * deriv P (z 2)) (z 2) :=
    hP_d.const_mul R_0_sq
  have hp_G22 := pderiv4_tangential_of_hor_profile hOpen_reg ((hG_sm 2 2).mono hV_sub)
    hz hz1 (fun w hw hw1 => (hG_hor w hw.1 hw1).2.2.2.2.2.2.1) hd_Pinv
  have hp_G33 := pderiv4_tangential_of_hor_profile hOpen_reg ((hG_sm 3 3).mono hV_sub)
    hz hz1 (fun w hw hw1 => (hG_hor w hw.1 hw1).2.2.2.2.2.2.2.2.2.1) hd_Pmul
  have hp_G23 := pderiv4_tangential_of_hor_profile hOpen_reg ((hG_sm 2 3).mono hV_sub)
    hz hz1 (fun w hw hw1 => (hG_hor w hw.1 hw1).2.2.2.2.2.2.2.1) (hasDerivAt_const (z 2) (0 : ℝ))
  have hp_G32 := pderiv4_tangential_of_hor_profile hOpen_reg ((hG_sm 3 2).mono hV_sub)
    hz hz1 (fun w hw hw1 => (hG_hor w hw.1 hw1).2.2.2.2.2.2.2.2.1) (hasDerivAt_const (z 2) (0 : ℝ))
  have hp_G00 := pderiv4_tangential_of_hor_profile hOpen_reg ((hG_sm 0 0).mono hV_sub)
    hz hz1 (fun w hw hw1 => (hG_hor w hw.1 hw1).1) (hasDerivAt_const (z 2) (0 : ℝ))
  -- The radial row of the inverse picks out exactly the stationary column.
  obtain ⟨g10, g11, g12, g21, g13, g31, g20, g30, g22, g23, g32, g33⟩ := hg_inv_z
  have radial (i : Fin 4) :
      christoffel4 G_aff z 1 1 i = (1 / 2 : ℝ) * pderiv4 1 (fun u => G_aff u i 0) z ∧
      christoffel4 G_aff z 1 i 1 = (1 / 2 : ℝ) * pderiv4 1 (fun u => G_aff u i 0) z := by
    simpa [Fin.sum_univ_four, g10, g11, g12, g13] using hΓ_1ν z hz 1 i
  have stationary (i j : Fin 4) : pderiv4 0 (fun u => G_aff u i j) z = 0 :=
    (hbase0 i j).2.1.2 [] (Nat.zero_le 0) z hz hz1
  have mixed (i : Fin 4) (hi : pderiv4 i (fun u => G_aff u 0 0) z = 0) :
      christoffel4 G_aff z 1 i 0 = 0 ∧ christoffel4 G_aff z 1 0 i = 0 := by
    simp [christoffel4, Coordinate.christoffel, Fin.sum_univ_four,
      g10, g11, g12, g13, hi, stationary]
  have m2 := mixed 2 hp_G00.2.1
  have m3 := mixed 3 hp_G00.2.2
  refine ⟨hp1_inv12, hp1_inv21, hp1_inv13, hp1_inv31,
    ?_, ?_, ?_, ?_, ?_, ?_, m2.1, m2.2, m3.1, m3.2, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hΓ_0 z hz, hsh.1]
  · rw [hΓ_0 z hz, hsh.2.1]
  · rw [hΓ_0 z hz, hsh.2.2.1]
  · rw [hΓ_0 z hz, hsh.2.2.2]
  · rw [(radial 0).1, hh.2.1, mul_zero]
  · rw [(radial 0).2, hh.2.1, mul_zero]
  · rw [(radial 2).1, hsh.2.1]
  · rw [(radial 2).2, hsh.2.1]
  · rw [(radial 3).1, hsh.2.2.2]
  · rw [(radial 3).2, hsh.2.2.2]
  · rw [(hΓ_1ν z hz 2 0).1]
    simp only [Fin.sum_univ_four, g20, g21, g22, g23, hsh.1]
    ring
  · rw [(hΓ_1ν z hz 3 0).1]
    simp only [Fin.sum_univ_four, g30, g31, g32, g33, hsh.2.2.1]
    ring
  -- The eight angular coefficients use the same diagonal metric and tangential jets.
  all_goals
    simp only [christoffel4, Coordinate.christoffel, Fin.sum_univ_four,
      g20, g21, g22, g23, g30, g31, g32, g33, zero_mul, zero_add, add_zero,
      hp_G22.2.1, hp_G22.2.2, hp_G23.2.1, hp_G23.2.2,
      hp_G32.2.1, hp_G32.2.2, hp_G33.2.1, hp_G33.2.2]
    first | ring1 | (field_simp [hR0_ne, hPy_ne]; ring)

private lemma smoothAffineConnection {U : Set Vec4} {g : Sym2Field4} (ho : IsOpen U)
    (hg : ∀ i j, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z i j) U)
    (hi : ∀ i j, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => (g z)⁻¹ i j) U)
    (a i j : Fin 4) : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => christoffel4 g z a i j) U := by
  unfold christoffel4 Coordinate.christoffel
  exact contDiffOn_const.mul (ContDiffOn.sum fun k _ => (hi a k).mul
    (((contDiffOn_pderiv4_of_isOpen ho (hg j k) i).add
      (contDiffOn_pderiv4_of_isOpen ho (hg i k) j)).sub
      (contDiffOn_pderiv4_of_isOpen ho (hg i j) k)))

/-- Evaluation of the angular pure-vacuum Ricci equations `Ric_{23} = Ric_{22} = Ric_{33} = 0`
at `{z ∈ V_reg | z 1 = 0}`, upgrading `IsAxialFlatUpTo V_reg 1 (fun w => G_aff w α β)` for **all**
`(α, β)` and simultaneously deriving the three 1D near-horizon vacuum ODEs `(heq_yφ, heq_yy, heq_φφ)`
on `Ioo (-1) 1`. -/
private lemma affineGnc_angular_ricci_and_base1
    {g G_aff : Sym2Field4} {Ξ_aff : Vec4 → Vec4} {Ω : Set Vec4}
    {r_aff0 R_0_sq Ω_rot : ℝ} {P h_y h_φ : ℝ → ℝ}
    (hVac : SatisfiesEinsteinVacuum4 g Ω)
    (hr0_pos : 0 < r_aff0)
    (hΩ_ne : Ω_rot ≠ 0)
    (hR0_pos : 0 < R_0_sq)
    (hP_sm : ContDiffOn ℝ (⊤ : ℕ∞) P (Ioo (-1 : ℝ) 1))
    (hP_pos : ∀ y ∈ Ioo (-1 : ℝ) 1, 0 < P y)
    (hhy_sm : ContDiffOn ℝ (⊤ : ℕ∞) h_y (Ioo (-1 : ℝ) 1))
    (hhφ_sm : ContDiffOn ℝ (⊤ : ℕ∞) h_φ (Ioo (-1 : ℝ) 1))
    (hΞ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Ξ_aff (affineGncBox4 r_aff0))
    (hΞ_maps : MapsTo Ξ_aff (affineGncBox4 r_aff0) Ω)
    (hG_def : G_aff = pullbackSym2_4 Ξ_aff g)
    (hG_sm : ∀ α β : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun w => G_aff w α β) (affineGncBox4 r_aff0))
    (hG_symm : ∀ w ∈ affineGncBox4 r_aff0, (G_aff w).IsSymm)
    (hG_helix : ∀ s : ℝ, ∀ w ∈ affineGncBox4 r_aff0,
      G_aff (w + helixShift4 Ω_rot s) = G_aff w)
    (hG_per : ∀ w ∈ affineGncBox4 r_aff0, G_aff (w + periodShift4) = G_aff w)
    (hG_gauge : ∀ w ∈ affineGncBox4 r_aff0,
      G_aff w 1 0 = 1 ∧ G_aff w 0 1 = 1 ∧ G_aff w 1 1 = 0 ∧
      G_aff w 1 2 = 0 ∧ G_aff w 2 1 = 0 ∧ G_aff w 1 3 = 0 ∧ G_aff w 3 1 = 0)
    (hG_hor : ∀ z ∈ affineGncBox4 r_aff0, z 1 = 0 →
      G_aff z 0 0 = 0 ∧
      pderiv4 1 (fun w => G_aff w 0 0) z = 0 ∧
      G_aff z 0 2 = 0 ∧ G_aff z 2 0 = 0 ∧
      G_aff z 0 3 = 0 ∧ G_aff z 3 0 = 0 ∧
      G_aff z 2 2 = R_0_sq / P (z 2) ∧
      G_aff z 2 3 = 0 ∧ G_aff z 3 2 = 0 ∧
      G_aff z 3 3 = R_0_sq * P (z 2) ∧
      (jacobianMat4 Ξ_aff z).det ≠ 0)
    (hbase0 : ∀ α β : Fin 4,
      IsAxialFlatUpTo (affineGncRegSet4 G_aff Ξ_aff r_aff0) 0 (fun w => G_aff w α β))
    (hbase1_nonang : ∀ α β : Fin 4, (α = 0 ∨ α = 1 ∨ β = 0 ∨ β = 1) →
      IsAxialFlatUpTo (affineGncRegSet4 G_aff Ξ_aff r_aff0) 1 (fun w => G_aff w α β))
    (hshift : ∀ z ∈ affineGncBox4 r_aff0, z 1 = 0 →
      pderiv4 1 (fun w => G_aff w 0 2) z = h_y (z 2) ∧
      pderiv4 1 (fun w => G_aff w 2 0) z = h_y (z 2) ∧
      pderiv4 1 (fun w => G_aff w 0 3) z = h_φ (z 2) ∧
      pderiv4 1 (fun w => G_aff w 3 0) z = h_φ (z 2)) :
    let V_reg := affineGncRegSet4 G_aff Ξ_aff r_aff0
    (∀ α β : Fin 4, IsAxialFlatUpTo V_reg 1 (fun w => G_aff w α β)) ∧
    (∀ y ∈ Ioo (-1 : ℝ) 1,
      deriv h_φ y - (deriv P y / P y) * h_φ y - h_y y * h_φ y = 0) ∧
    (∀ y ∈ Ioo (-1 : ℝ) 1,
      -(deriv (deriv P) y) / (2 * P y) + deriv h_y y +
        (deriv P y / (2 * P y)) * h_y y - (1 / 2) * (h_y y) ^ 2 = 0) ∧
    (∀ y ∈ Ioo (-1 : ℝ) 1,
      -(1 / 2) * P y * deriv (deriv P) y +
        (P y * deriv P y / 2) * h_y y - (1 / 2) * (h_φ y) ^ 2 = 0) := by
  intro V_reg
  have hV_sub : V_reg ⊆ affineGncBox4 r_aff0 := fun _ hw => hw.1
  have hOpen_box : IsOpen (affineGncBox4 r_aff0) := isOpen_affineGncBox4 r_aff0
  rcases affineGnc_reg_properties hVac hR0_pos hP_pos hΞ_sm hΞ_maps hG_def hG_sm hG_symm
      hG_gauge hG_hor with
    ⟨hOpen_reg, hhor_mem, hinv_eq, hric_zero, _, hΓ_0, hΓ_01, hΓ_1ν⟩
  rcases affineGnc_inv_and_christoffel_horizon hOpen_reg hinv_eq hΓ_0 hΓ_1ν hG_sm
      hG_gauge hG_hor with ⟨hhor_inv_Γ, hinv_flat_of⟩
  have hinv_0 := hinv_flat_of 0 hbase0
  have hG_helix_entry : ∀ α β : Fin 4, ∀ s : ℝ, ∀ w ∈ affineGncBox4 r_aff0,
      G_aff (w + helixShift4 Ω_rot s) α β = G_aff w α β :=
    fun α β s w hw => congr_fun (congr_fun (hG_helix s w hw) α) β
  have hG_per_entry : ∀ α β : Fin 4, ∀ w ∈ affineGncBox4 r_aff0,
      G_aff (w + periodShift4) α β = G_aff w α β :=
    fun α β w hw => congr_fun (congr_fun (hG_per w hw) α) β
  have hG_symm_entry : ∀ α β : Fin 4, EqOn (fun w => G_aff w α β) (fun w => G_aff w β α) V_reg :=
    fun α β w hw => by
      simpa [Matrix.transpose_apply] using congr_fun (congr_fun (hG_symm w hw.1) β) α
  have hΓ_sm := smoothAffineConnection (g := G_aff) hOpen_reg (fun i j => (hG_sm i j).mono hV_sub)
    (fun i j => (hinv_0 i j).1)
  -- General expansion of ∂_0 Γ^0_{B A}(z) + ∂_1 Γ^1_{B A}(z) at z ∈ V_reg, z 1 = 0, A, B ∈ {2, 3}
  have hp01_ΓBA : ∀ (A B : Fin 4), (A = 2 ∨ A = 3) → (B = 2 ∨ B = 3) →
      ∀ z ∈ V_reg, z 1 = 0 →
        pderiv4 0 (fun w => christoffel4 G_aff w 0 B A) z +
          pderiv4 1 (fun w => christoffel4 G_aff w 1 B A) z =
        Ω_rot * pderiv4 3 (pderiv4 1 (fun u => G_aff u B A)) z +
        (1 / 2 : ℝ) *
          (pderiv4 B (pderiv4 1 (fun u => G_aff u A 0)) z +
           pderiv4 A (pderiv4 1 (fun u => G_aff u B 0)) z +
           pderiv4 1 (fun w => (G_aff w)⁻¹ 1 2) z *
             (pderiv4 B (fun u => G_aff u A 2) z + pderiv4 A (fun u => G_aff u B 2) z -
              pderiv4 2 (fun u => G_aff u B A) z) +
           pderiv4 1 (fun w => (G_aff w)⁻¹ 1 3) z *
             (pderiv4 B (fun u => G_aff u A 3) z + pderiv4 A (fun u => G_aff u B 3) z -
              pderiv4 3 (fun u => G_aff u B A) z)) := by
    intro A B hA hB z hz hz1
    have hhi := hhor_inv_Γ z hz hz1
    have hp1_BA_sm : ContDiffOn ℝ (⊤ : ℕ∞) (pderiv4 1 (fun u => G_aff u B A)) (affineGncBox4 r_aff0) :=
      contDiffOn_pderiv4_of_isOpen hOpen_box (hG_sm B A) 1
    have hhelix_mem : ∀ s : ℝ, ∀ w : Vec4,
        w + helixShift4 Ω_rot s ∈ affineGncBox4 r_aff0 ↔ w ∈ affineGncBox4 r_aff0 :=
      fun s w => by simp [affineGncBox4, helixShift4]
    have hp1_helix : ∀ s : ℝ, ∀ w ∈ affineGncBox4 r_aff0,
        pderiv4 1 (fun u => G_aff u B A) (w + helixShift4 Ω_rot s) =
          pderiv4 1 (fun u => G_aff u B A) w :=
      fun s w hw => iterPderiv4_add_const_of_inv hOpen_box (hhelix_mem s)
        (hG_sm B A) (hG_helix_entry B A s) [1] w hw
    have hp0_p1_BA : pderiv4 0 (pderiv4 1 (fun u => G_aff u B A)) z =
        - Ω_rot * pderiv4 3 (pderiv4 1 (fun u => G_aff u B A)) z :=
      pderiv4_zero_eq_neg_mul_pderiv4_three_of_helixShift4 hp1_BA_sm hp1_helix hz.1
    have hd_p1BA : DifferentiableAt ℝ (pderiv4 1 (fun u => G_aff u B A)) z :=
      (hp1_BA_sm.contDiffAt (hOpen_box.mem_nhds hz.1)).differentiableAt (by decide)
    have hp0_Γ0 : pderiv4 0 (fun w => christoffel4 G_aff w 0 B A) z =
        (1 / 2 : ℝ) * Ω_rot * pderiv4 3 (pderiv4 1 (fun u => G_aff u B A)) z := by
      have hev : (fun w => christoffel4 G_aff w 0 B A) =ᶠ[𝓝 z]
          fun w => -(1 / 2 : ℝ) * pderiv4 1 (fun u => G_aff u B A) w := by
        filter_upwards [hOpen_reg.mem_nhds hz] with w hw using hΓ_0 w hw B A
      have h1 : pderiv4 0 (fun w => christoffel4 G_aff w 0 B A) z =
          pderiv4 0 (fun w => -(1 / 2 : ℝ) * pderiv4 1 (fun u => G_aff u B A) w) z := by
        change fderiv ℝ (fun w => christoffel4 G_aff w 0 B A) z (basisVec4 0) = _
        rw [hev.fderiv_eq]; rfl
      rw [h1, pderiv4_const_mul (-(1 / 2 : ℝ)) hd_p1BA 0, hp0_p1_BA]; ring
    -- Expand Γ^1_{B A}(w) near z
    let S0 : Vec4 → ℝ := fun w =>
      pderiv4 B (fun u => G_aff u A 0) w + pderiv4 A (fun u => G_aff u B 0) w -
        pderiv4 0 (fun u => G_aff u B A) w
    let S1 : Vec4 → ℝ := fun w => (G_aff w)⁻¹ 1 1 * pderiv4 1 (fun u => G_aff u B A) w
    let T2 : Vec4 → ℝ := fun w =>
      pderiv4 B (fun u => G_aff u A 2) w + pderiv4 A (fun u => G_aff u B 2) w -
        pderiv4 2 (fun u => G_aff u B A) w
    let T3 : Vec4 → ℝ := fun w =>
      pderiv4 B (fun u => G_aff u A 3) w + pderiv4 A (fun u => G_aff u B 3) w -
        pderiv4 3 (fun u => G_aff u B A) w
    let S2 : Vec4 → ℝ := fun w => (G_aff w)⁻¹ 1 2 * T2 w
    let S3 : Vec4 → ℝ := fun w => (G_aff w)⁻¹ 1 3 * T3 w
    have hev_Γ1 : (fun w => christoffel4 G_aff w 1 B A) =ᶠ[𝓝 z]
        fun w => (1 / 2 : ℝ) * ((((S0 - S1) + S2) + S3) w) := by
      filter_upwards [hOpen_reg.mem_nhds hz] with w hw
      change christoffel4 G_aff w 1 B A = (1 / 2 : ℝ) * (((S0 w - S1 w) + S2 w) + S3 w)
      unfold christoffel4 Coordinate.christoffel
      have hg10 : (G_aff w)⁻¹ 1 0 = 1 := by rw [hinv_eq w hw]; simp [boostedGncInvMat4]
      have hp_A1 : pderiv4 B (fun u => G_aff u A 1) w = 0 := by
        have hev : (fun u => G_aff u A 1) =ᶠ[𝓝 w] fun _ => (0 : ℝ) := by
          filter_upwards [hOpen_box.mem_nhds hw.1] with u hu
          rcases hA with rfl | rfl
          · exact (hG_gauge u hu).2.2.2.2.1
          · exact (hG_gauge u hu).2.2.2.2.2.2
        unfold pderiv4; rw [hev.fderiv_eq]; simp
      have hp_B1 : pderiv4 A (fun u => G_aff u B 1) w = 0 := by
        have hev : (fun u => G_aff u B 1) =ᶠ[𝓝 w] fun _ => (0 : ℝ) := by
          filter_upwards [hOpen_box.mem_nhds hw.1] with u hu
          rcases hB with rfl | rfl
          · exact (hG_gauge u hu).2.2.2.2.1
          · exact (hG_gauge u hu).2.2.2.2.2.2
        unfold pderiv4; rw [hev.fderiv_eq]; simp
      simp only [Fin.sum_univ_four, hg10, hp_A1, hp_B1]
      dsimp only [S0, S1, S2, S3, T2, T3]; ring
    have hd_p : ∀ γ α β : Fin 4, DifferentiableAt ℝ (pderiv4 γ (fun u => G_aff u α β)) z :=
      fun γ α β => ((contDiffOn_pderiv4_of_isOpen hOpen_reg ((hG_sm α β).mono hV_sub) γ).contDiffAt
        (hOpen_reg.mem_nhds hz)).differentiableAt (by decide)
    have hd_inv : ∀ σ ρ : Fin 4, DifferentiableAt ℝ (fun w => (G_aff w)⁻¹ σ ρ) z :=
      fun σ ρ => (((hinv_0 σ ρ).1).contDiffAt (hOpen_reg.mem_nhds hz)).differentiableAt (by decide)
    have hd_S0 : DifferentiableAt ℝ S0 z := ((hd_p B A 0).add (hd_p A B 0)).sub (hd_p 0 B A)
    have hd_S1 : DifferentiableAt ℝ S1 z := (hd_inv 1 1).fun_mul (hd_p 1 B A)
    have hd_T2 : DifferentiableAt ℝ T2 z := ((hd_p B A 2).add (hd_p A B 2)).sub (hd_p 2 B A)
    have hd_T3 : DifferentiableAt ℝ T3 z := ((hd_p B A 3).add (hd_p A B 3)).sub (hd_p 3 B A)
    have hd_S2 : DifferentiableAt ℝ S2 z := (hd_inv 1 2).fun_mul hd_T2
    have hd_S3 : DifferentiableAt ℝ S3 z := (hd_inv 1 3).fun_mul hd_T3
    have hp1_S0 : pderiv4 1 S0 z =
        pderiv4 B (pderiv4 1 (fun u => G_aff u A 0)) z +
        pderiv4 A (pderiv4 1 (fun u => G_aff u B 0)) z +
        Ω_rot * pderiv4 3 (pderiv4 1 (fun u => G_aff u B A)) z := by
      let f1 := pderiv4 B (fun u => G_aff u A 0)
      let f2 := pderiv4 A (fun u => G_aff u B 0)
      let f3 := pderiv4 0 (fun u => G_aff u B A)
      change fderiv ℝ ((f1 + f2) - f3) z (basisVec4 1) = _
      rw [fderiv_sub ((hd_p B A 0).add (hd_p A B 0)) (hd_p 0 B A)]
      change (fderiv ℝ (f1 + f2) z) (basisVec4 1) - pderiv4 1 f3 z = _
      rw [fderiv_add (hd_p B A 0) (hd_p A B 0)]
      change (pderiv4 1 f1 z + pderiv4 1 f2 z) - pderiv4 1 f3 z = _
      dsimp only [f1, f2, f3]
      rw [pderiv4_comm_of_contDiffOn hOpen_reg ((hG_sm A 0).mono hV_sub) hz 1 B,
          pderiv4_comm_of_contDiffOn hOpen_reg ((hG_sm B 0).mono hV_sub) hz 1 A,
          pderiv4_comm_of_contDiffOn hOpen_reg ((hG_sm B A).mono hV_sub) hz 1 0,
          hp0_p1_BA]
      ring
    have hp1_S1 : pderiv4 1 S1 z = 0 := by
      dsimp only [S1]
      rw [pderiv4_mul (hd_inv 1 1) (hd_p 1 B A) 1, hhi.1, hhi.2.1]; ring
    have hp1_S2 : pderiv4 1 S2 z = pderiv4 1 (fun w => (G_aff w)⁻¹ 1 2) z * T2 z := by
      dsimp only [S2]
      rw [pderiv4_mul (hd_inv 1 2) hd_T2 1, hhi.2.2.1]; ring
    have hp1_S3 : pderiv4 1 S3 z = pderiv4 1 (fun w => (G_aff w)⁻¹ 1 3) z * T3 z := by
      dsimp only [S3]
      rw [pderiv4_mul (hd_inv 1 3) hd_T3 1, hhi.2.2.2.2.1]; ring
    have hp1_Γ1 : pderiv4 1 (fun w => christoffel4 G_aff w 1 B A) z =
        (1 / 2 : ℝ) * (((pderiv4 1 S0 z - pderiv4 1 S1 z) + pderiv4 1 S2 z) + pderiv4 1 S3 z) := by
      have h1 : pderiv4 1 (fun w => christoffel4 G_aff w 1 B A) z =
          pderiv4 1 (fun w => (1 / 2 : ℝ) * ((((S0 - S1) + S2) + S3) w)) z := by
        change fderiv ℝ (fun w => christoffel4 G_aff w 1 B A) z (basisVec4 1) = _
        rw [hev_Γ1.fderiv_eq]; rfl
      rw [h1, pderiv4_const_mul (1 / 2 : ℝ) (((hd_S0.sub hd_S1).add hd_S2).add hd_S3) 1]
      congr 1
      change fderiv ℝ (((S0 - S1) + S2) + S3) z (basisVec4 1) = _
      rw [fderiv_add ((hd_S0.sub hd_S1).add hd_S2) hd_S3]
      change (fderiv ℝ ((S0 - S1) + S2) z) (basisVec4 1) + pderiv4 1 S3 z = _
      rw [fderiv_add (hd_S0.sub hd_S1) hd_S2]
      change (fderiv ℝ (S0 - S1) z) (basisVec4 1) + pderiv4 1 S2 z + pderiv4 1 S3 z = _
      rw [fderiv_sub hd_S0 hd_S1]; rfl
    rw [hp0_Γ0, hp1_Γ1, hp1_S0, hp1_S1, hp1_S2, hp1_S3]
    dsimp only [T2, T3]; ring
  -- Vanishing of the 4D trace derivative ∑_σ ∂_B Γ^σ_{σ A}(z) = 0 for A, B ∈ {2, 3}
  have htrace_deriv_zero : ∀ (A B : Fin 4), (A = 2 ∨ A = 3) → (B = 2 ∨ B = 3) →
      ∀ z ∈ V_reg, z 1 = 0 →
        (∑ σ : Fin 4, pderiv4 B (fun w => christoffel4 G_aff w σ σ A) z) = 0 := by
    intro A B hA hB z hz hz1
    have hB_ne1 : B ≠ 1 := by rcases hB with rfl | rfl <;> decide
    let trA : Vec4 → ℝ := fun w => ∑ σ : Fin 4, christoffel4 G_aff w σ σ A
    have htr_sm : ContDiffOn ℝ (⊤ : ℕ∞) trA V_reg := ContDiffOn.sum fun σ _ => hΓ_sm σ σ A
    have htr_hor : ∀ w ∈ V_reg, w 1 = 0 → trA w = 0 := by
      intro w hw hw1
      have hc := affineGnc_horizon_christoffel_profiles hR0_pos hP_sm hP_pos hOpen_reg
        hinv_eq hΓ_0 hΓ_1ν hG_sm hG_hor hbase0 hshift hw hw1
      dsimp only [trA]
      simp only [Fin.sum_univ_four]
      rcases hA with rfl | rfl
      · rw [hc.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; ring
      · rw [hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; ring
    have hp_tr : pderiv4 B trA z = 0 :=
      pderiv4_tangential_zero_of_hor_zero hOpen_reg htr_sm htr_hor hB_ne1 hz hz1
    have hd_σ : ∀ σ : Fin 4, DifferentiableAt ℝ (fun w => christoffel4 G_aff w σ σ A) z :=
      fun σ => ((hΓ_sm σ σ A).contDiffAt (hOpen_reg.mem_nhds hz)).differentiableAt (by decide)
    rw [← pderiv4_sum univ (fun σ _ => hd_σ σ) B]
    exact hp_tr
  -- Evaluate Ric_{23} = 0, Ric_{22} = 0, Ric_{33} = 0 on {z ∈ V_reg | z 1 = 0}
  have hP_d1 : ∀ y ∈ Ioo (-1 : ℝ) 1, HasDerivAt P (deriv P y) y := fun y hy =>
    ((hP_sm.contDiffAt (isOpen_Ioo.mem_nhds hy)).differentiableAt (by decide)).hasDerivAt
  have hdP_sm : ContDiffOn ℝ (⊤ : ℕ∞) (deriv P) (Ioo (-1 : ℝ) 1) :=
    hP_sm.deriv_of_isOpen isOpen_Ioo (by simp)
  have hP_d2 : ∀ y ∈ Ioo (-1 : ℝ) 1, HasDerivAt (deriv P) (deriv (deriv P) y) y := fun y hy =>
    ((hdP_sm.contDiffAt (isOpen_Ioo.mem_nhds hy)).differentiableAt (by decide)).hasDerivAt
  have hhy_d1 : ∀ y ∈ Ioo (-1 : ℝ) 1, HasDerivAt h_y (deriv h_y y) y := fun y hy =>
    ((hhy_sm.contDiffAt (isOpen_Ioo.mem_nhds hy)).differentiableAt (by decide)).hasDerivAt
  have hhφ_d1 : ∀ y ∈ Ioo (-1 : ℝ) 1, HasDerivAt h_φ (deriv h_φ y) y := fun y hy =>
    ((hhφ_sm.contDiffAt (isOpen_Ioo.mem_nhds hy)).differentiableAt (by decide)).hasDerivAt
  -- Helper: at any z ∈ V_reg with z 1 = 0, assemble all tangential derivatives and Christoffel products
  have hric_ang_eval : ∀ z ∈ V_reg, z 1 = 0 →
      let y := z 2
      (Ω_rot * pderiv4 3 (pderiv4 1 (fun u => G_aff u 3 2)) z +
        (1 / 2 : ℝ) * (deriv h_φ y - (deriv P y / P y) * h_φ y - h_y y * h_φ y) = 0) ∧
      (Ω_rot * pderiv4 3 (pderiv4 1 (fun u => G_aff u 2 2)) z +
        (-(deriv (deriv P) y) / (2 * P y) + deriv h_y y +
          (deriv P y / (2 * P y)) * h_y y - (1 / 2 : ℝ) * (h_y y) ^ 2) = 0) ∧
      (Ω_rot * pderiv4 3 (pderiv4 1 (fun u => G_aff u 3 3)) z +
        (-(1 / 2 : ℝ) * P y * deriv (deriv P) y +
          (P y * deriv P y / 2) * h_y y - (1 / 2 : ℝ) * (h_φ y) ^ 2) = 0) := by
    intro z hz hz1
    dsimp only
    have hy : z 2 ∈ Ioo (-1 : ℝ) 1 := hz.1.2
    have hPy_ne : P (z 2) ≠ 0 := (hP_pos (z 2) hy).ne'
    have hR0_ne : R_0_sq ≠ 0 := hR0_pos.ne'
    have hhi := hhor_inv_Γ z hz hz1
    have hc := affineGnc_horizon_christoffel_profiles hR0_pos hP_sm hP_pos hOpen_reg
      hinv_eq hΓ_0 hΓ_1ν hG_sm hG_hor hbase0 hshift hz hz1
    dsimp only at hc
    -- Tangential derivatives of ∂_1 G_{20}, ∂_1 G_{30}, and G_{DE} at z
    have hp_p1_20 := pderiv4_tangential_of_hor_profile hOpen_reg
      (contDiffOn_pderiv4_of_isOpen hOpen_reg ((hG_sm 2 0).mono hV_sub) 1) hz hz1
      (fun w hw hw1 => (hshift w hw.1 hw1).2.1) (hhy_d1 (z 2) hy)
    have hp_p1_30 := pderiv4_tangential_of_hor_profile hOpen_reg
      (contDiffOn_pderiv4_of_isOpen hOpen_reg ((hG_sm 3 0).mono hV_sub) 1) hz hz1
      (fun w hw hw1 => (hshift w hw.1 hw1).2.2.2) (hhφ_d1 (z 2) hy)
    have hd_Pinv : HasDerivAt (fun τ => R_0_sq / P τ) (- R_0_sq * deriv P (z 2) / (P (z 2)) ^ 2) (z 2) := by
      have h1 := (hasDerivAt_const (z 2) R_0_sq).fun_div (hP_d1 (z 2) hy) hPy_ne
      have hval : (0 * P (z 2) - R_0_sq * deriv P (z 2)) / (P (z 2)) ^ 2 =
          - R_0_sq * deriv P (z 2) / (P (z 2)) ^ 2 := by ring
      rwa [hval] at h1
    have hp_G22 := pderiv4_tangential_of_hor_profile hOpen_reg ((hG_sm 2 2).mono hV_sub) hz hz1
      (fun w hw hw1 => (hG_hor w hw.1 hw1).2.2.2.2.2.2.1) hd_Pinv
    have hp_G33 := pderiv4_tangential_of_hor_profile hOpen_reg ((hG_sm 3 3).mono hV_sub) hz hz1
      (fun w hw hw1 => (hG_hor w hw.1 hw1).2.2.2.2.2.2.2.2.2.1)
      ((hP_d1 (z 2) hy).const_mul R_0_sq)
    have hp_G23 := pderiv4_tangential_of_hor_profile hOpen_reg ((hG_sm 2 3).mono hV_sub) hz hz1
      (fun w hw hw1 => (hG_hor w hw.1 hw1).2.2.2.2.2.2.2.1) (hasDerivAt_const (z 2) (0 : ℝ))
    have hp_G32 := pderiv4_tangential_of_hor_profile hOpen_reg ((hG_sm 3 2).mono hV_sub) hz hz1
      (fun w hw hw1 => (hG_hor w hw.1 hw1).2.2.2.2.2.2.2.2.1) (hasDerivAt_const (z 2) (0 : ℝ))
    -- Tangential derivatives of 2D Christoffel symbols Γ^2_{BA}, Γ^3_{BA} at z
    have hp2_Γ2_32 : pderiv4 2 (fun w => christoffel4 G_aff w 2 3 2) z = 0 :=
      (pderiv4_tangential_of_hor_profile hOpen_reg (hΓ_sm 2 3 2) hz hz1
        (fun w hw hw1 => (affineGnc_horizon_christoffel_profiles hR0_pos hP_sm hP_pos hOpen_reg
          hinv_eq hΓ_0 hΓ_1ν hG_sm hG_hor hbase0 hshift hw hw1).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
        (hasDerivAt_const (z 2) (0 : ℝ))).2.1
    have hp3_Γ3_32 : pderiv4 3 (fun w => christoffel4 G_aff w 3 3 2) z = 0 :=
      (pderiv4_tangential_of_hor_profile hOpen_reg (hΓ_sm 3 3 2) hz hz1
        (fun w hw hw1 => (affineGnc_horizon_christoffel_profiles hR0_pos hP_sm hP_pos hOpen_reg
          hinv_eq hΓ_0 hΓ_1ν hG_sm hG_hor hbase0 hshift hw hw1).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
        (((hP_d2 (z 2) hy).fun_div ((hP_d1 (z 2) hy).const_mul 2) (mul_ne_zero two_ne_zero hPy_ne)))).2.2
    have hd_Γ2_22 : HasDerivAt (fun τ => - deriv P τ / (2 * P τ))
        (- deriv (deriv P) (z 2) / (2 * P (z 2)) + (deriv P (z 2)) ^ 2 / (2 * (P (z 2)) ^ 2)) (z 2) := by
      have h2P_ne : 2 * P (z 2) ≠ 0 := mul_ne_zero two_ne_zero hPy_ne
      have h1 := ((hP_d2 (z 2) hy).fun_neg).fun_div ((hP_d1 (z 2) hy).const_mul 2) h2P_ne
      have hval : (-deriv (deriv P) (z 2) * (2 * P (z 2)) - -deriv P (z 2) * (2 * deriv P (z 2))) /
          (2 * P (z 2)) ^ 2 =
          - deriv (deriv P) (z 2) / (2 * P (z 2)) + (deriv P (z 2)) ^ 2 / (2 * (P (z 2)) ^ 2) := by
        field_simp [hPy_ne]; ring
      rwa [hval] at h1
    have hp2_Γ2_22 : pderiv4 2 (fun w => christoffel4 G_aff w 2 2 2) z =
        - deriv (deriv P) (z 2) / (2 * P (z 2)) + (deriv P (z 2)) ^ 2 / (2 * (P (z 2)) ^ 2) :=
      (pderiv4_tangential_of_hor_profile hOpen_reg (hΓ_sm 2 2 2) hz hz1
        (fun w hw hw1 => (affineGnc_horizon_christoffel_profiles hR0_pos hP_sm hP_pos hOpen_reg
          hinv_eq hΓ_0 hΓ_1ν hG_sm hG_hor hbase0 hshift hw hw1).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
        hd_Γ2_22).2.1
    have hp3_Γ3_22 : pderiv4 3 (fun w => christoffel4 G_aff w 3 2 2) z = 0 :=
      (pderiv4_tangential_of_hor_profile hOpen_reg (hΓ_sm 3 2 2) hz hz1
        (fun w hw hw1 => (affineGnc_horizon_christoffel_profiles hR0_pos hP_sm hP_pos hOpen_reg
          hinv_eq hΓ_0 hΓ_1ν hG_sm hG_hor hbase0 hshift hw hw1).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
        (hasDerivAt_const (z 2) (0 : ℝ))).2.2
    have hd_Γ2_33 : HasDerivAt (fun τ => - P τ * deriv P τ / 2)
        (-((deriv P (z 2)) ^ 2 + P (z 2) * deriv (deriv P) (z 2)) / 2) (z 2) := by
      have h1 := (((hP_d1 (z 2) hy).fun_neg).fun_mul (hP_d2 (z 2) hy)).div_const 2
      have hval : (-deriv P (z 2) * deriv P (z 2) + -P (z 2) * deriv (deriv P) (z 2)) / 2 =
          -((deriv P (z 2)) ^ 2 + P (z 2) * deriv (deriv P) (z 2)) / 2 := by ring
      rwa [hval] at h1
    have hp2_Γ2_33 : pderiv4 2 (fun w => christoffel4 G_aff w 2 3 3) z =
        -((deriv P (z 2)) ^ 2 + P (z 2) * deriv (deriv P) (z 2)) / 2 :=
      (pderiv4_tangential_of_hor_profile hOpen_reg (hΓ_sm 2 3 3) hz hz1
        (fun w hw hw1 => (affineGnc_horizon_christoffel_profiles hR0_pos hP_sm hP_pos hOpen_reg
          hinv_eq hΓ_0 hΓ_1ν hG_sm hG_hor hbase0 hshift hw hw1).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
        hd_Γ2_33).2.1
    have hp3_Γ3_33 : pderiv4 3 (fun w => christoffel4 G_aff w 3 3 3) z = 0 :=
      (pderiv4_tangential_of_hor_profile hOpen_reg (hΓ_sm 3 3 3) hz hz1
        (fun w hw hw1 => (affineGnc_horizon_christoffel_profiles hR0_pos hP_sm hP_pos hOpen_reg
          hinv_eq hΓ_0 hΓ_1ν hG_sm hG_hor hbase0 hshift hw hw1).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
        (hasDerivAt_const (z 2) (0 : ℝ))).2.2
    -- Vanishing of ∑_σ Γ^σ_{σ λ}(z) * Γ^λ_{B A}(z) for all λ and A, B ∈ {2, 3}
    have hquad_trace_zero : ∀ (A B : Fin 4), (A = 2 ∨ A = 3) → (B = 2 ∨ B = 3) →
        (∑ σ : Fin 4, ∑ lam : Fin 4,
          christoffel4 G_aff z σ σ lam * christoffel4 G_aff z lam B A) = 0 := by
      intro A B hA hB
      rw [Finset.sum_comm]
      simp only [Fin.sum_univ_four,
        (hhi.2.2.2.2.2.2.1 0).1, (hhi.2.2.2.2.2.2.1 1).1,
        (hhi.2.2.2.2.2.2.1 2).1, (hhi.2.2.2.2.2.2.1 3).1,
        (hhi.2.2.2.2.2.2.2 A B hA hB).2.2,
        hc.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
      ring
    -- Rewrite ricci4 G_aff z A B into (∑ ∂_σ Γ^σ_{BA}) - (∑ ∂_B Γ^σ_{σA}) + trace_quad - quad_BA
    have hric_split : ∀ (A B : Fin 4),
        ricci4 G_aff z A B =
          (pderiv4 0 (fun w => christoffel4 G_aff w 0 B A) z +
           pderiv4 1 (fun w => christoffel4 G_aff w 1 B A) z +
           pderiv4 2 (fun w => christoffel4 G_aff w 2 B A) z +
           pderiv4 3 (fun w => christoffel4 G_aff w 3 B A) z) -
          (∑ σ : Fin 4, pderiv4 B (fun w => christoffel4 G_aff w σ σ A) z) +
          (∑ σ : Fin 4, ∑ lam : Fin 4,
            christoffel4 G_aff z σ σ lam * christoffel4 G_aff z lam B A) -
          (∑ σ : Fin 4, ∑ lam : Fin 4,
            christoffel4 G_aff z σ B lam * christoffel4 G_aff z lam σ A) := by
      intro A B; unfold ricci4 Coordinate.ricci riemann4 Coordinate.riemann
      simp only [Fin.sum_univ_four]; ring
    refine ⟨?_, ?_, ?_⟩
    · -- (A, B) = (2, 3)
      have hr := hric_zero z hz 2 3
      rw [hric_split 2 3,
          htrace_deriv_zero 2 3 (Or.inl rfl) (Or.inr rfl) z hz hz1,
          hquad_trace_zero 2 3 (Or.inl rfl) (Or.inr rfl)] at hr
      have hp01 := hp01_ΓBA 2 3 (Or.inl rfl) (Or.inr rfl) z hz hz1
      rw [hp_p1_20.2.2, hp_p1_30.2.1,
          hc.1, hc.2.2.1,
          hp_G22.2.2, hp_G32.2.1, hp_G32.2.2, hp_G23.2.2, hp_G33.2.1] at hp01
      have hquad23 : (∑ σ : Fin 4, ∑ lam : Fin 4,
          christoffel4 G_aff z σ 3 lam * christoffel4 G_aff z lam σ 2) =
          (1 / 2 : ℝ) * h_y (z 2) * h_φ (z 2) := by
        simp only [Fin.sum_univ_four,
          hc.2.2.2.2.1, hc.2.2.2.2.2.2.2.1,
          (hΓ_01 z hz 3).2, (hΓ_01 z hz 2).1,
          (hhi.2.2.2.2.2.2.2 2 2 (Or.inl rfl) (Or.inl rfl)).1,
          (hhi.2.2.2.2.2.2.2 2 3 (Or.inl rfl) (Or.inr rfl)).1,
          (hhi.2.2.2.2.2.2.2 3 2 (Or.inr rfl) (Or.inl rfl)).2.1,
          (hhi.2.2.2.2.2.2.2 3 3 (Or.inr rfl) (Or.inr rfl)).2.1,
          (hhi.2.2.2.2.2.2.2 2 3 (Or.inl rfl) (Or.inr rfl)).2.2,
          (hhi.2.2.2.2.2.2.2 3 3 (Or.inr rfl) (Or.inr rfl)).2.2,
          (hhi.2.2.2.2.2.2.2 2 2 (Or.inl rfl) (Or.inl rfl)).2.2,
          hc.2.2.2.2.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
        ring
      have hr' : (pderiv4 0 (fun w => christoffel4 G_aff w 0 3 2) z +
          pderiv4 1 (fun w => christoffel4 G_aff w 1 3 2) z) +
          pderiv4 2 (fun w => christoffel4 G_aff w 2 3 2) z +
          pderiv4 3 (fun w => christoffel4 G_aff w 3 3 2) z -
          (1 / 2 : ℝ) * h_y (z 2) * h_φ (z 2) = 0 := by linarith [hr, hquad23]
      rw [hp01, hp2_Γ2_32, hp3_Γ3_32] at hr'
      have hkey :
          (Ω_rot * pderiv4 3 (pderiv4 1 (fun u => G_aff u 3 2)) z +
            (1 / 2 : ℝ) * (deriv h_φ (z 2) - (deriv P (z 2) / P (z 2)) * h_φ (z 2) -
              h_y (z 2) * h_φ (z 2))) =
          (pderiv4 0 (fun w => christoffel4 G_aff w 0 3 2) z +
            pderiv4 1 (fun w => christoffel4 G_aff w 1 3 2) z) +
            pderiv4 2 (fun w => christoffel4 G_aff w 2 3 2) z +
            pderiv4 3 (fun w => christoffel4 G_aff w 3 3 2) z -
            (1 / 2 : ℝ) * h_y (z 2) * h_φ (z 2) := by
        rw [hp01, hp2_Γ2_32, hp3_Γ3_32]
        field_simp [hR0_ne, hPy_ne]; ring
      rw [hkey]; linarith [hr, hquad23]
    · -- (A, B) = (2, 2)
      have hr := hric_zero z hz 2 2
      rw [hric_split 2 2,
          htrace_deriv_zero 2 2 (Or.inl rfl) (Or.inl rfl) z hz hz1,
          hquad_trace_zero 2 2 (Or.inl rfl) (Or.inl rfl)] at hr
      have hp01 := hp01_ΓBA 2 2 (Or.inl rfl) (Or.inl rfl) z hz hz1
      rw [hp_p1_20.2.1,
          hc.1, hc.2.2.1,
          hp_G22.2.1, hp_G23.2.1, hp_G22.2.2] at hp01
      have hquad22 : (∑ σ : Fin 4, ∑ lam : Fin 4,
          christoffel4 G_aff z σ 2 lam * christoffel4 G_aff z lam σ 2) =
          (1 / 2 : ℝ) * (h_y (z 2)) ^ 2 + (deriv P (z 2)) ^ 2 / (2 * (P (z 2)) ^ 2) := by
        simp only [Fin.sum_univ_four,
          hc.2.2.2.2.1, hc.2.2.2.2.2.1,
          (hΓ_01 z hz 2).2, (hΓ_01 z hz 2).1,
          (hhi.2.2.2.2.2.2.2 2 2 (Or.inl rfl) (Or.inl rfl)).1,
          (hhi.2.2.2.2.2.2.2 2 3 (Or.inl rfl) (Or.inr rfl)).1,
          (hhi.2.2.2.2.2.2.2 2 2 (Or.inl rfl) (Or.inl rfl)).2.1,
          (hhi.2.2.2.2.2.2.2 2 3 (Or.inl rfl) (Or.inr rfl)).2.1,
          (hhi.2.2.2.2.2.2.2 2 2 (Or.inl rfl) (Or.inl rfl)).2.2,
          (hhi.2.2.2.2.2.2.2 3 2 (Or.inr rfl) (Or.inl rfl)).2.2,
          (hhi.2.2.2.2.2.2.2 2 3 (Or.inl rfl) (Or.inr rfl)).2.2,
          hc.2.2.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
        field_simp [hPy_ne]; ring
      have hkey :
          (Ω_rot * pderiv4 3 (pderiv4 1 (fun u => G_aff u 2 2)) z +
            (-(deriv (deriv P) (z 2)) / (2 * P (z 2)) + deriv h_y (z 2) +
              (deriv P (z 2) / (2 * P (z 2))) * h_y (z 2) - (1 / 2 : ℝ) * (h_y (z 2)) ^ 2)) =
          (pderiv4 0 (fun w => christoffel4 G_aff w 0 2 2) z +
            pderiv4 1 (fun w => christoffel4 G_aff w 1 2 2) z) +
            pderiv4 2 (fun w => christoffel4 G_aff w 2 2 2) z +
            pderiv4 3 (fun w => christoffel4 G_aff w 3 2 2) z -
            ((1 / 2 : ℝ) * (h_y (z 2)) ^ 2 + (deriv P (z 2)) ^ 2 / (2 * (P (z 2)) ^ 2)) := by
        rw [hp01, hp2_Γ2_22, hp3_Γ3_22]
        field_simp [hR0_ne, hPy_ne]; ring
      rw [hkey]; linarith [hr, hquad22]
    · -- (A, B) = (3, 3)
      have hr := hric_zero z hz 3 3
      rw [hric_split 3 3,
          htrace_deriv_zero 3 3 (Or.inr rfl) (Or.inr rfl) z hz hz1,
          hquad_trace_zero 3 3 (Or.inr rfl) (Or.inr rfl)] at hr
      have hp01 := hp01_ΓBA 3 3 (Or.inr rfl) (Or.inr rfl) z hz hz1
      rw [hp_p1_30.2.2,
          hc.1, hc.2.2.1,
          hp_G32.2.2, hp_G33.2.1, hp_G33.2.2] at hp01
      have hquad33 : (∑ σ : Fin 4, ∑ lam : Fin 4,
          christoffel4 G_aff z σ 3 lam * christoffel4 G_aff z lam σ 3) =
          (1 / 2 : ℝ) * (h_φ (z 2)) ^ 2 - (deriv P (z 2)) ^ 2 / 2 := by
        simp only [Fin.sum_univ_four,
          hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.1,
          (hΓ_01 z hz 3).2, (hΓ_01 z hz 3).1,
          (hhi.2.2.2.2.2.2.2 3 2 (Or.inr rfl) (Or.inl rfl)).1,
          (hhi.2.2.2.2.2.2.2 3 3 (Or.inr rfl) (Or.inr rfl)).1,
          (hhi.2.2.2.2.2.2.2 3 2 (Or.inr rfl) (Or.inl rfl)).2.1,
          (hhi.2.2.2.2.2.2.2 3 3 (Or.inr rfl) (Or.inr rfl)).2.1,
          (hhi.2.2.2.2.2.2.2 3 3 (Or.inr rfl) (Or.inr rfl)).2.2,
          (hhi.2.2.2.2.2.2.2 2 3 (Or.inl rfl) (Or.inr rfl)).2.2,
          (hhi.2.2.2.2.2.2.2 3 2 (Or.inr rfl) (Or.inl rfl)).2.2,
          hc.2.2.2.2.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
        field_simp [hPy_ne]; ring
      have hkey :
          (Ω_rot * pderiv4 3 (pderiv4 1 (fun u => G_aff u 3 3)) z +
            (-(1 / 2 : ℝ) * P (z 2) * deriv (deriv P) (z 2) +
              (P (z 2) * deriv P (z 2) / 2) * h_y (z 2) - (1 / 2 : ℝ) * (h_φ (z 2)) ^ 2)) =
          (pderiv4 0 (fun w => christoffel4 G_aff w 0 3 3) z +
            pderiv4 1 (fun w => christoffel4 G_aff w 1 3 3) z) +
            pderiv4 2 (fun w => christoffel4 G_aff w 2 3 3) z +
            pderiv4 3 (fun w => christoffel4 G_aff w 3 3 3) z -
            ((1 / 2 : ℝ) * (h_φ (z 2)) ^ 2 - (deriv P (z 2)) ^ 2 / 2) := by
        rw [hp01, hp2_Γ2_33, hp3_Γ3_33]
        field_simp [hR0_ne]; ring
      rw [hkey]; linarith [hr, hquad33]
  -- Apply helix_periodic_const_rhs_split to (3, 2), (2, 2), and (3, 3)
  rcases helix_periodic_const_rhs_split hr0_pos hΩ_ne hOpen_reg hV_sub hhor_mem
      (hG_sm 3 2) (hG_helix_entry 3 2) (hG_per_entry 3 2) (hbase0 3 2)
      (E := fun y => (1 / 2 : ℝ) * (deriv h_φ y - (deriv P y / P y) * h_φ y - h_y y * h_φ y))
      (fun z hz hz1 => (hric_ang_eval z hz hz1).1) with ⟨h32_1, heq_yφ_half⟩
  rcases helix_periodic_const_rhs_split hr0_pos hΩ_ne hOpen_reg hV_sub hhor_mem
      (hG_sm 2 2) (hG_helix_entry 2 2) (hG_per_entry 2 2) (hbase0 2 2)
      (E := fun y => -(deriv (deriv P) y) / (2 * P y) + deriv h_y y +
        (deriv P y / (2 * P y)) * h_y y - (1 / 2 : ℝ) * (h_y y) ^ 2)
      (fun z hz hz1 => (hric_ang_eval z hz hz1).2.1) with ⟨h22_1, heq_yy⟩
  rcases helix_periodic_const_rhs_split hr0_pos hΩ_ne hOpen_reg hV_sub hhor_mem
      (hG_sm 3 3) (hG_helix_entry 3 3) (hG_per_entry 3 3) (hbase0 3 3)
      (E := fun y => -(1 / 2 : ℝ) * P y * deriv (deriv P) y +
        (P y * deriv P y / 2) * h_y y - (1 / 2 : ℝ) * (h_φ y) ^ 2)
      (fun z hz hz1 => (hric_ang_eval z hz hz1).2.2) with ⟨h33_1, heq_φφ⟩
  have h23_1 : IsAxialFlatUpTo V_reg 1 (fun w => G_aff w 2 3) :=
    h32_1.congr_on hOpen_reg (hG_symm_entry 3 2)
  have hbase1 : ∀ α β : Fin 4, IsAxialFlatUpTo V_reg 1 (fun w => G_aff w α β) := by
    intro α β
    have hα_c : α = 0 ∨ α = 1 ∨ α = 2 ∨ α = 3 := by fin_cases α <;> simp
    have hβ_c : β = 0 ∨ β = 1 ∨ β = 2 ∨ β = 3 := by fin_cases β <;> simp
    rcases hα_c with rfl | rfl | rfl | rfl <;> rcases hβ_c with rfl | rfl | rfl | rfl
    · exact hbase1_nonang 0 0 (Or.inl rfl)
    · exact hbase1_nonang 0 1 (Or.inl rfl)
    · exact hbase1_nonang 0 2 (Or.inl rfl)
    · exact hbase1_nonang 0 3 (Or.inl rfl)
    · exact hbase1_nonang 1 0 (Or.inr (Or.inl rfl))
    · exact hbase1_nonang 1 1 (Or.inr (Or.inl rfl))
    · exact hbase1_nonang 1 2 (Or.inr (Or.inl rfl))
    · exact hbase1_nonang 1 3 (Or.inr (Or.inl rfl))
    · exact hbase1_nonang 2 0 (Or.inr (Or.inr (Or.inl rfl)))
    · exact hbase1_nonang 2 1 (Or.inr (Or.inr (Or.inr rfl)))
    · exact h22_1
    · exact h23_1
    · exact hbase1_nonang 3 0 (Or.inr (Or.inr (Or.inl rfl)))
    · exact hbase1_nonang 3 1 (Or.inr (Or.inr (Or.inr rfl)))
    · exact h32_1
    · exact h33_1
  exact ⟨hbase1, fun y hy => by linarith [heq_yφ_half y hy], heq_yy, heq_φφ⟩

/-- Identification of the exact extremal Kerr / NHEK horizon profiles `(P, h_y, h_φ)` via
`near_horizon_axisymmetric_vacuum_ode_unique` together with evaluation of `Ric_{01} = 0` at
`{z ∈ V_reg | z 1 = 0}` and `near_horizon_extremal_kerr_radial_calibration`. -/
private lemma affineGnc_ricci01_and_nhek_calibration
    {g G_aff : Sym2Field4} {Ξ_aff : Vec4 → Vec4} {Ω : Set Vec4}
    {r_aff0 R_0_sq a₀ : ℝ} {P h_y h_φ : ℝ → ℝ}
    (hVac : SatisfiesEinsteinVacuum4 g Ω)
    (hR0_pos : 0 < R_0_sq)
    (ha₀_pos : 0 < a₀)
    (hR0_a0 : R_0_sq = 2 * a₀ ^ 2)
    (hP_cont : ContinuousOn P (Icc (-1 : ℝ) 1))
    (hhy_cont : ContinuousOn h_y (Icc (-1 : ℝ) 1))
    (hP_sm : ContDiffOn ℝ (⊤ : ℕ∞) P (Ioo (-1 : ℝ) 1))
    (hhy_sm : ContDiffOn ℝ (⊤ : ℕ∞) h_y (Ioo (-1 : ℝ) 1))
    (hhφ_sm : ContDiffOn ℝ (⊤ : ℕ∞) h_φ (Ioo (-1 : ℝ) 1))
    (hP_pos : ∀ y ∈ Ioo (-1 : ℝ) 1, 0 < P y)
    (hP_neg1 : P (-1) = 0)
    (hP_pos1 : P 1 = 0)
    (hdP_neg1 : HasDerivWithinAt P 2 (Icc (-1 : ℝ) 1) (-1))
    (hdP_pos1 : HasDerivWithinAt P (-2) (Icc (-1 : ℝ) 1) 1)
    (heq_yφ : ∀ y ∈ Ioo (-1 : ℝ) 1,
      deriv h_φ y - (deriv P y / P y) * h_φ y - h_y y * h_φ y = 0)
    (heq_yy : ∀ y ∈ Ioo (-1 : ℝ) 1,
      -(deriv (deriv P) y) / (2 * P y) + deriv h_y y +
        (deriv P y / (2 * P y)) * h_y y - (1 / 2) * (h_y y) ^ 2 = 0)
    (heq_φφ : ∀ y ∈ Ioo (-1 : ℝ) 1,
      -(1 / 2) * P y * deriv (deriv P) y +
        (P y * deriv P y / 2) * h_y y - (1 / 2) * (h_φ y) ^ 2 = 0)
    (hΞ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Ξ_aff (affineGncBox4 r_aff0))
    (hΞ_maps : MapsTo Ξ_aff (affineGncBox4 r_aff0) Ω)
    (hG_def : G_aff = pullbackSym2_4 Ξ_aff g)
    (hG_sm : ∀ α β : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun w => G_aff w α β) (affineGncBox4 r_aff0))
    (hG_symm : ∀ w ∈ affineGncBox4 r_aff0, (G_aff w).IsSymm)
    (hG_gauge : ∀ w ∈ affineGncBox4 r_aff0,
      G_aff w 1 0 = 1 ∧ G_aff w 0 1 = 1 ∧ G_aff w 1 1 = 0 ∧
      G_aff w 1 2 = 0 ∧ G_aff w 2 1 = 0 ∧ G_aff w 1 3 = 0 ∧ G_aff w 3 1 = 0)
    (hG_hor : ∀ z ∈ affineGncBox4 r_aff0, z 1 = 0 →
      G_aff z 0 0 = 0 ∧
      pderiv4 1 (fun w => G_aff w 0 0) z = 0 ∧
      G_aff z 0 2 = 0 ∧ G_aff z 2 0 = 0 ∧
      G_aff z 0 3 = 0 ∧ G_aff z 3 0 = 0 ∧
      G_aff z 2 2 = R_0_sq / P (z 2) ∧
      G_aff z 2 3 = 0 ∧ G_aff z 3 2 = 0 ∧
      G_aff z 3 3 = R_0_sq * P (z 2) ∧
      (jacobianMat4 Ξ_aff z).det ≠ 0)
    (hbase0 : ∀ α β : Fin 4,
      IsAxialFlatUpTo (affineGncRegSet4 G_aff Ξ_aff r_aff0) 0 (fun w => G_aff w α β))
    (hbase1 : ∀ α β : Fin 4,
      IsAxialFlatUpTo (affineGncRegSet4 G_aff Ξ_aff r_aff0) 1 (fun w => G_aff w α β))
    (hshift : ∀ z ∈ affineGncBox4 r_aff0, z 1 = 0 →
      pderiv4 1 (fun w => G_aff w 0 2) z = h_y (z 2) ∧
      pderiv4 1 (fun w => G_aff w 2 0) z = h_y (z 2) ∧
      pderiv4 1 (fun w => G_aff w 0 3) z = h_φ (z 2) ∧
      pderiv4 1 (fun w => G_aff w 3 0) z = h_φ (z 2)) :
    (∀ y ∈ Icc (-1 : ℝ) 1, P y = 2 * (1 - y ^ 2) / (1 + y ^ 2)) ∧
    (∀ y ∈ Icc (-1 : ℝ) 1, h_y y = -2 * y / (1 + y ^ 2)) ∧
    (∃ σ_sign : ℝ, (σ_sign = 1 ∨ σ_sign = -1) ∧
      (∀ y ∈ Ioo (-1 : ℝ) 1,
        h_φ y = σ_sign * (4 * (1 - y ^ 2) / (1 + y ^ 2) ^ 2)) ∧
      (∀ z ∈ affineGncBox4 r_aff0, z 1 = 0 →
        let y := z 2
        (1 / 2 : ℝ) * pderiv4 1 (pderiv4 1 (fun w => G_aff w 0 0)) z =
          (3 - 6 * y ^ 2 - y ^ 4) / (a₀ ^ 2 * (1 + y ^ 2) ^ 3) ∧
        4 * a₀ ^ 2 * (1 - y ^ 2) / (1 + y ^ 2) -
          (a₀ ^ 2 * (1 + y ^ 2)) ^ 2 *
            ((1 / 2 : ℝ) * pderiv4 1 (pderiv4 1 (fun w => G_aff w 0 0)) z) =
          a₀ ^ 2 * (1 + y ^ 2))) := by
  have hP_C3 : ContDiffOn ℝ 3 P (Ioo (-1 : ℝ) 1) := hP_sm.of_le (by simp)
  have hhy_C2 : ContDiffOn ℝ 2 h_y (Ioo (-1 : ℝ) 1) := hhy_sm.of_le (by simp)
  have hhφ_C1 : ContDiffOn ℝ 1 h_φ (Ioo (-1 : ℝ) 1) := hhφ_sm.of_le (by simp)
  rcases near_horizon_axisymmetric_vacuum_ode_unique hP_cont hhy_cont hP_C3 hhy_C2 hhφ_C1
      hP_pos hP_neg1 hP_pos1 hdP_neg1 hdP_pos1 heq_yφ heq_yy heq_φφ with
    ⟨hP_nhek, hhy_nhek, ⟨σ_sign, hσ_cases, hhφ_nhek⟩⟩
  refine ⟨hP_nhek, hhy_nhek, σ_sign, hσ_cases, hhφ_nhek, ?_⟩
  let V_reg := affineGncRegSet4 G_aff Ξ_aff r_aff0
  have hV_sub : V_reg ⊆ affineGncBox4 r_aff0 := fun _ hw => hw.1
  have hOpen_box : IsOpen (affineGncBox4 r_aff0) := isOpen_affineGncBox4 r_aff0
  rcases affineGnc_reg_properties hVac hR0_pos hP_pos hΞ_sm hΞ_maps hG_def hG_sm hG_symm
      hG_gauge hG_hor with
    ⟨hOpen_reg, hhor_mem, hinv_eq, hric_zero, _, hΓ_0, hΓ_01, hΓ_1ν⟩
  rcases affineGnc_inv_and_christoffel_horizon hOpen_reg hinv_eq hΓ_0 hΓ_1ν hG_sm
      hG_gauge hG_hor with ⟨hhor_inv_Γ, hinv_flat_of⟩
  have hinv_0 := hinv_flat_of 0 hbase0
  have hΓ_sm := smoothAffineConnection (g := G_aff) hOpen_reg (fun i j => (hG_sm i j).mono hV_sub)
    (fun i j => (hinv_0 i j).1)
  intro z hz_box hz1
  dsimp only
  have hz : z ∈ V_reg := hhor_mem z hz_box hz1
  have hy : z 2 ∈ Ioo (-1 : ℝ) 1 := hz_box.2
  have hPy_ne : P (z 2) ≠ 0 := (hP_pos (z 2) hy).ne'
  have hR0_ne : R_0_sq ≠ 0 := hR0_pos.ne'
  have ha₀_ne : a₀ ≠ 0 := ha₀_pos.ne'
  have h1y2_ne : (1 : ℝ) + (z 2) ^ 2 ≠ 0 := by positivity
  have hhi := hhor_inv_Γ z hz hz1
  have hc := affineGnc_horizon_christoffel_profiles hR0_pos hP_sm hP_pos hOpen_reg
    hinv_eq hΓ_0 hΓ_1ν hG_sm hG_hor hbase0 hshift hz hz1
  dsimp only at hc
  -- Evaluate R^0_{0 0 1}(z)
  have hp0_Γ010 : pderiv4 0 (fun w => christoffel4 G_aff w 0 1 0) z = 0 := by
    have hev : (fun w => christoffel4 G_aff w 0 1 0) =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
      filter_upwards [hOpen_reg.mem_nhds hz] with w hw using (hΓ_01 w hw 0).1
    change fderiv ℝ (fun w => christoffel4 G_aff w 0 1 0) z (basisVec4 0) = 0
    rw [hev.fderiv_eq]; simp
  have hp1_Γ000 : pderiv4 1 (fun w => christoffel4 G_aff w 0 0 0) z =
      -(1 / 2 : ℝ) * pderiv4 1 (pderiv4 1 (fun u => G_aff u 0 0)) z := by
    have hev : (fun w => christoffel4 G_aff w 0 0 0) =ᶠ[𝓝 z]
        fun w => -(1 / 2 : ℝ) * pderiv4 1 (fun u => G_aff u 0 0) w := by
      filter_upwards [hOpen_reg.mem_nhds hz] with w hw using hΓ_0 w hw 0 0
    have hd_p1 : DifferentiableAt ℝ (pderiv4 1 (fun u => G_aff u 0 0)) z :=
      ((contDiffOn_pderiv4_of_isOpen hOpen_reg ((hG_sm 0 0).mono hV_sub) 1).contDiffAt
        (hOpen_reg.mem_nhds hz)).differentiableAt (by decide)
    have h1 : pderiv4 1 (fun w => christoffel4 G_aff w 0 0 0) z =
        pderiv4 1 (fun w => -(1 / 2 : ℝ) * pderiv4 1 (fun u => G_aff u 0 0) w) z := by
      change fderiv ℝ (fun w => christoffel4 G_aff w 0 0 0) z (basisVec4 1) = _
      rw [hev.fderiv_eq]; rfl
    rw [h1, pderiv4_const_mul (-(1 / 2 : ℝ)) hd_p1 1]
  have hR0 : riemann4 G_aff z 0 0 0 1 =
      (1 / 2 : ℝ) * pderiv4 1 (pderiv4 1 (fun u => G_aff u 0 0)) z -
      (1 / 4 : ℝ) * ((P (z 2) / R_0_sq) * (h_y (z 2)) ^ 2 + (1 / (R_0_sq * P (z 2))) * (h_φ (z 2)) ^ 2) := by
    unfold riemann4 Coordinate.riemann
    rw [hp0_Γ010, hp1_Γ000]
    simp only [Fin.sum_univ_four,
      (hhi.2.2.2.2.2.2.1 0).1,
      (hΓ_01 z hz 0).1, (hΓ_01 z hz 0).2,
      (hΓ_01 z hz 1).1, (hΓ_01 z hz 2).1, (hΓ_01 z hz 3).1,
      hc.2.2.2.2.1, hc.2.2.2.2.2.2.1,
      hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    ring
  have hR1 : riemann4 G_aff z 1 0 1 1 = 0 := by
    unfold riemann4 Coordinate.riemann; simp
  -- Evaluate ∂_2 Γ^2_{1 0}(z) and ∂_3 Γ^3_{1 0}(z)
  have hd_Γ210_prof : HasDerivAt (fun τ => (1 / 2 : ℝ) * (P τ / R_0_sq) * h_y τ)
      (-(1 - 6 * (z 2) ^ 2 + (z 2) ^ 4) / (a₀ ^ 2 * (1 + (z 2) ^ 2) ^ 3)) (z 2) := by
    let f_rat : ℝ → ℝ := fun τ => - τ * (1 - τ ^ 2) / (a₀ ^ 2 * (1 + τ ^ 2) ^ 2)
    have hev : (fun τ => (1 / 2 : ℝ) * (P τ / R_0_sq) * h_y τ) =ᶠ[𝓝 (z 2)] f_rat := by
      filter_upwards [isOpen_Ioo.mem_nhds hy] with τ hτ
      have hτ_Icc : τ ∈ Icc (-1 : ℝ) 1 := Ioo_subset_Icc_self hτ
      have h1τ2 : (1 : ℝ) + τ ^ 2 ≠ 0 := by positivity
      rw [hP_nhek τ hτ_Icc, hhy_nhek τ hτ_Icc, hR0_a0]
      dsimp only [f_rat]
      field_simp [ha₀_ne, h1τ2]
    have hd_num : HasDerivAt (fun τ : ℝ => - τ * (1 - τ ^ 2)) (-1 + 3 * (z 2) ^ 2) (z 2) := by
      have h1 := ((hasDerivAt_id (z 2)).fun_neg).fun_add ((hasDerivAt_id (z 2)).fun_pow 3)
      have hval : (-1 : ℝ) + (3 : ℕ) * id (z 2) ^ (3 - 1) * 1 = -1 + 3 * (z 2) ^ 2 := by
        dsimp; ring
      have hfn : (fun τ : ℝ => - id τ + id τ ^ 3) = fun τ : ℝ => - τ * (1 - τ ^ 2) := by
        ext τ; dsimp; ring
      rwa [hval, hfn] at h1
    have hd_den : HasDerivAt (fun τ : ℝ => a₀ ^ 2 * (1 + τ ^ 2) ^ 2)
        (4 * a₀ ^ 2 * (z 2) * (1 + (z 2) ^ 2)) (z 2) := by
      have hq : HasDerivAt (fun τ : ℝ => 1 + τ ^ 2) (2 * (z 2)) (z 2) := by
        have h1 := (hasDerivAt_const (z 2) (1 : ℝ)).fun_add ((hasDerivAt_id (z 2)).fun_pow 2)
        have hval : (0 : ℝ) + (2 : ℕ) * id (z 2) ^ (2 - 1) * 1 = 2 * (z 2) := by
          dsimp; ring
        rwa [hval] at h1
      have h2 := (hq.fun_pow 2).const_mul (a₀ ^ 2)
      have hval2 : a₀ ^ 2 * ((2 : ℕ) * (1 + (z 2) ^ 2) ^ (2 - 1) * (2 * (z 2))) =
          4 * a₀ ^ 2 * (z 2) * (1 + (z 2) ^ 2) := by push_cast; ring
      rwa [hval2] at h2
    have hden_ne : a₀ ^ 2 * (1 + (z 2) ^ 2) ^ 2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 ha₀_ne) (pow_ne_zero 2 h1y2_ne)
    have hd_rat : HasDerivAt f_rat
        (-(1 - 6 * (z 2) ^ 2 + (z 2) ^ 4) / (a₀ ^ 2 * (1 + (z 2) ^ 2) ^ 3)) (z 2) := by
      have h1 := hd_num.fun_div hd_den hden_ne
      have hval : ((-1 + 3 * (z 2) ^ 2) * (a₀ ^ 2 * (1 + (z 2) ^ 2) ^ 2) -
            -(z 2) * (1 - (z 2) ^ 2) * (4 * a₀ ^ 2 * (z 2) * (1 + (z 2) ^ 2))) /
          (a₀ ^ 2 * (1 + (z 2) ^ 2) ^ 2) ^ 2 =
          -(1 - 6 * (z 2) ^ 2 + (z 2) ^ 4) / (a₀ ^ 2 * (1 + (z 2) ^ 2) ^ 3) := by
        field_simp [ha₀_ne, h1y2_ne]; ring
      rwa [hval] at h1
    exact hd_rat.congr_of_eventuallyEq hev
  have hp2_Γ210 : pderiv4 2 (fun w => christoffel4 G_aff w 2 1 0) z =
      -(1 - 6 * (z 2) ^ 2 + (z 2) ^ 4) / (a₀ ^ 2 * (1 + (z 2) ^ 2) ^ 3) :=
    (pderiv4_tangential_of_hor_profile hOpen_reg (hΓ_sm 2 1 0) hz hz1
      (fun w hw hw1 => (affineGnc_horizon_christoffel_profiles hR0_pos hP_sm hP_pos hOpen_reg
        hinv_eq hΓ_0 hΓ_1ν hG_sm hG_hor hbase0 hshift hw hw1).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      hd_Γ210_prof).2.1
  have hd_Γ310_prof : DifferentiableAt ℝ (fun τ => (1 / 2 : ℝ) * (1 / (R_0_sq * P τ)) * h_φ τ) (z 2) := by
    have hdP : DifferentiableAt ℝ P (z 2) :=
      (hP_sm.contDiffAt (isOpen_Ioo.mem_nhds hy)).differentiableAt (by decide)
    have hdhφ : DifferentiableAt ℝ h_φ (z 2) :=
      (hhφ_sm.contDiffAt (isOpen_Ioo.mem_nhds hy)).differentiableAt (by decide)
    exact ((differentiableAt_const (1 / 2 : ℝ)).fun_mul
      ((differentiableAt_const (1 : ℝ)).div ((differentiableAt_const R_0_sq).fun_mul hdP)
        (mul_ne_zero hR0_ne hPy_ne))).fun_mul hdhφ
  have hp3_Γ310 : pderiv4 3 (fun w => christoffel4 G_aff w 3 1 0) z = 0 :=
    (pderiv4_tangential_of_hor_profile hOpen_reg (hΓ_sm 3 1 0) hz hz1
      (fun w hw hw1 => (affineGnc_horizon_christoffel_profiles hR0_pos hP_sm hP_pos hOpen_reg
        hinv_eq hΓ_0 hΓ_1ν hG_sm hG_hor hbase0 hshift hw hw1).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      hd_Γ310_prof.hasDerivAt).2.2
  -- Evaluate ∂_1 Γ^2_{2 0}(z) and ∂_1 Γ^3_{3 0}(z)
  have hp1_ΓCC0 : ∀ (C : Fin 4), (C = 2 ∨ C = 3) →
      pderiv4 1 (fun w => christoffel4 G_aff w C C 0) z =
        -(1 / 2 : ℝ) * pderiv4 1 (fun w => (G_aff w)⁻¹ C 1) z *
          pderiv4 1 (fun u => G_aff u C 0) z := by
    intro C hC
    have hC_ne1 : C ≠ 1 := by rcases hC with rfl | rfl <;> decide
    let U2 : Vec4 → ℝ := fun w =>
      pderiv4 C (fun u => G_aff u 0 2) w + pderiv4 0 (fun u => G_aff u C 2) w -
        pderiv4 2 (fun u => G_aff u C 0) w
    let U3 : Vec4 → ℝ := fun w =>
      pderiv4 C (fun u => G_aff u 0 3) w + pderiv4 0 (fun u => G_aff u C 3) w -
        pderiv4 3 (fun u => G_aff u C 0) w
    let A1 : Vec4 → ℝ := fun w => (G_aff w)⁻¹ C 1 * pderiv4 1 (fun u => G_aff u C 0) w
    let A2 : Vec4 → ℝ := fun w => (G_aff w)⁻¹ C 2 * U2 w
    let A3 : Vec4 → ℝ := fun w => (G_aff w)⁻¹ C 3 * U3 w
    have hev_Γ : (fun w => christoffel4 G_aff w C C 0) =ᶠ[𝓝 z]
        fun w => (1 / 2 : ℝ) * (((- A1 + A2) + A3) w) := by
      filter_upwards [hOpen_reg.mem_nhds hz] with w hw
      change christoffel4 G_aff w C C 0 = (1 / 2 : ℝ) * ((- A1 w + A2 w) + A3 w)
      unfold christoffel4 Coordinate.christoffel
      have hgC0 : (G_aff w)⁻¹ C 0 = 0 := by
        rw [hinv_eq w hw]; rcases hC with rfl | rfl <;> simp [boostedGncInvMat4]
      have hp_01 : pderiv4 C (fun u => G_aff u 0 1) w = 0 := by
        have hev : (fun u => G_aff u 0 1) =ᶠ[𝓝 w] fun _ => (1 : ℝ) := by
          filter_upwards [hOpen_box.mem_nhds hw.1] with u hu using (hG_gauge u hu).2.1
        unfold pderiv4; rw [hev.fderiv_eq]; simp
      have hp_C1 : pderiv4 0 (fun u => G_aff u C 1) w = 0 := by
        have hev : (fun u => G_aff u C 1) =ᶠ[𝓝 w] fun _ => (0 : ℝ) := by
          filter_upwards [hOpen_box.mem_nhds hw.1] with u hu
          rcases hC with rfl | rfl
          · exact (hG_gauge u hu).2.2.2.2.1
          · exact (hG_gauge u hu).2.2.2.2.2.2
        unfold pderiv4; rw [hev.fderiv_eq]; simp
      simp only [Fin.sum_univ_four, hgC0, hp_01, hp_C1]
      dsimp only [A1, A2, A3, U2, U3]; ring
    have hd_p : ∀ γ α β : Fin 4, DifferentiableAt ℝ (pderiv4 γ (fun u => G_aff u α β)) z :=
      fun γ α β => ((contDiffOn_pderiv4_of_isOpen hOpen_reg ((hG_sm α β).mono hV_sub) γ).contDiffAt
        (hOpen_reg.mem_nhds hz)).differentiableAt (by decide)
    have hd_inv : ∀ σ ρ : Fin 4, DifferentiableAt ℝ (fun w => (G_aff w)⁻¹ σ ρ) z :=
      fun σ ρ => (((hinv_0 σ ρ).1).contDiffAt (hOpen_reg.mem_nhds hz)).differentiableAt (by decide)
    have hd_U2 : DifferentiableAt ℝ U2 z := ((hd_p C 0 2).add (hd_p 0 C 2)).sub (hd_p 2 C 0)
    have hd_U3 : DifferentiableAt ℝ U3 z := ((hd_p C 0 3).add (hd_p 0 C 3)).sub (hd_p 3 C 0)
    have hd_A1 : DifferentiableAt ℝ A1 z := (hd_inv C 1).fun_mul (hd_p 1 C 0)
    have hd_A2 : DifferentiableAt ℝ A2 z := (hd_inv C 2).fun_mul hd_U2
    have hd_A3 : DifferentiableAt ℝ A3 z := (hd_inv C 3).fun_mul hd_U3
    have hU2_z : U2 z = 0 := by
      have hp1 : pderiv4 C (fun u => G_aff u 0 2) z = 0 :=
        pderiv4_tangential_zero_of_hor_zero hOpen_box (hG_sm 0 2)
          (fun w hw hw1 => (hG_hor w hw hw1).2.2.1) hC_ne1 hz_box hz1
      have hp2 : pderiv4 0 (fun u => G_aff u C 2) z = 0 :=
        (hbase0 C 2).2.1.2 [] (Nat.zero_le 0) z hz hz1
      have hC0_zero : ∀ w ∈ affineGncBox4 r_aff0, w 1 = 0 → G_aff w C 0 = 0 := by
        intro w hw hw1
        rcases hC with rfl | rfl
        · exact (hG_hor w hw hw1).2.2.2.1
        · exact (hG_hor w hw hw1).2.2.2.2.2.1
      have hp3 : pderiv4 2 (fun u => G_aff u C 0) z = 0 :=
        pderiv4_tangential_zero_of_hor_zero hOpen_box (hG_sm C 0) hC0_zero (by decide) hz_box hz1
      dsimp only [U2]; rw [hp1, hp2, hp3]; ring
    have hU3_z : U3 z = 0 := by
      have hp1 : pderiv4 C (fun u => G_aff u 0 3) z = 0 :=
        pderiv4_tangential_zero_of_hor_zero hOpen_box (hG_sm 0 3)
          (fun w hw hw1 => (hG_hor w hw hw1).2.2.2.2.1) hC_ne1 hz_box hz1
      have hp2 : pderiv4 0 (fun u => G_aff u C 3) z = 0 :=
        (hbase0 C 3).2.1.2 [] (Nat.zero_le 0) z hz hz1
      have hp3 : pderiv4 3 (fun u => G_aff u C 0) z = 0 :=
        (hbase0 C 0).2.2.2 [] (Nat.zero_le 0) z hz hz1
      dsimp only [U3]; rw [hp1, hp2, hp3]; ring
    have hgC1_z : (G_aff z)⁻¹ C 1 = 0 := by
      rcases hC with rfl | rfl
      · exact hhi.2.2.2.1
      · exact hhi.2.2.2.2.2.1
    have hp1_A1 : pderiv4 1 A1 z =
        pderiv4 1 (fun w => (G_aff w)⁻¹ C 1) z * pderiv4 1 (fun u => G_aff u C 0) z := by
      dsimp only [A1]
      rw [pderiv4_mul (hd_inv C 1) (hd_p 1 C 0) 1, hgC1_z]; ring
    -- Vanishing of pderiv4 1 A2 z and pderiv4 1 A3 z using symmetry G_{0C} = G_{C0} and hbase1 C C
    have hp1_UCC : ∀ (D : Fin 4),
        pderiv4 1 (fun w =>
          pderiv4 D (fun u => G_aff u 0 D) w + pderiv4 0 (fun u => G_aff u D D) w -
            pderiv4 D (fun u => G_aff u D 0) w) z = 0 := by
      intro D
      have hev_eq : (fun w =>
          pderiv4 D (fun u => G_aff u 0 D) w + pderiv4 0 (fun u => G_aff u D D) w -
            pderiv4 D (fun u => G_aff u D 0) w) =ᶠ[𝓝 z]
          pderiv4 0 (fun u => G_aff u D D) := by
        filter_upwards [hOpen_box.mem_nhds hz_box] with w hw
        have hev_sym : (fun u => G_aff u 0 D) =ᶠ[𝓝 w] fun u => G_aff u D 0 := by
          filter_upwards [hOpen_box.mem_nhds hw] with u hu
          simpa [Matrix.transpose_apply] using congr_fun (congr_fun (hG_symm u hu) D) 0
        have hp_sym : pderiv4 D (fun u => G_aff u 0 D) w = pderiv4 D (fun u => G_aff u D 0) w := by
          unfold pderiv4; rw [hev_sym.fderiv_eq]
        rw [hp_sym]; ring
      have h1 : pderiv4 1 (fun w =>
          pderiv4 D (fun u => G_aff u 0 D) w + pderiv4 0 (fun u => G_aff u D D) w -
            pderiv4 D (fun u => G_aff u D 0) w) z =
          pderiv4 1 (pderiv4 0 (fun u => G_aff u D D)) z := by
        change fderiv ℝ (fun w =>
          pderiv4 D (fun u => G_aff u 0 D) w + pderiv4 0 (fun u => G_aff u D D) w -
            pderiv4 D (fun u => G_aff u D 0) w) z (basisVec4 1) = _
        rw [hev_eq.fderiv_eq]; rfl
      rw [h1]
      exact (hbase1 D D).2.1.2 [1] (by simp) z hz hz1
    have hp1_A2 : pderiv4 1 A2 z = 0 := by
      dsimp only [A2]
      rw [pderiv4_mul (hd_inv C 2) hd_U2 1, hU2_z]
      rcases hC with rfl | rfl
      · have h0 := hp1_UCC 2
        dsimp only [U2]; rw [h0]; ring
      · have hg32 : (G_aff z)⁻¹ 3 2 = 0 := by
          rw [hinv_eq z hz]; simp [boostedGncInvMat4, (hG_hor z hz_box hz1).2.2.2.2.2.2.2.1]
        rw [hg32]; ring
    have hp1_A3 : pderiv4 1 A3 z = 0 := by
      dsimp only [A3]
      rw [pderiv4_mul (hd_inv C 3) hd_U3 1, hU3_z]
      rcases hC with rfl | rfl
      · have hg23 : (G_aff z)⁻¹ 2 3 = 0 := by
          rw [hinv_eq z hz]; simp [boostedGncInvMat4, (hG_hor z hz_box hz1).2.2.2.2.2.2.2.1]
        rw [hg23]; ring
      · have h0 := hp1_UCC 3
        dsimp only [U3]; rw [h0]; ring
    have h1 : pderiv4 1 (fun w => christoffel4 G_aff w C C 0) z =
        pderiv4 1 (fun w => (1 / 2 : ℝ) * (((- A1 + A2) + A3) w)) z := by
      change fderiv ℝ (fun w => christoffel4 G_aff w C C 0) z (basisVec4 1) = _
      rw [hev_Γ.fderiv_eq]; rfl
    rw [h1, pderiv4_const_mul (1 / 2 : ℝ) (((hd_A1.neg).add hd_A2).add hd_A3) 1]
    have h2 : pderiv4 1 ((- A1 + A2) + A3) z = (- pderiv4 1 A1 z + pderiv4 1 A2 z) + pderiv4 1 A3 z := by
      change fderiv ℝ ((- A1 + A2) + A3) z (basisVec4 1) = _
      rw [fderiv_add ((hd_A1.neg).add hd_A2) hd_A3]
      change (fderiv ℝ (- A1 + A2) z) (basisVec4 1) + pderiv4 1 A3 z = _
      rw [fderiv_add hd_A1.neg hd_A2]
      change (fderiv ℝ (- A1) z) (basisVec4 1) + pderiv4 1 A2 z + pderiv4 1 A3 z = _
      rw [fderiv_neg]; rfl
    rw [h2, hp1_A1, hp1_A2, hp1_A3]; ring
  have hp1_Γ220 : pderiv4 1 (fun w => christoffel4 G_aff w 2 2 0) z =
      (1 / 2 : ℝ) * (P (z 2) / R_0_sq) * (h_y (z 2)) ^ 2 := by
    rw [hp1_ΓCC0 2 (Or.inl rfl), hc.2.1, (hshift z hz_box hz1).2.1]; ring
  have hp1_Γ330 : pderiv4 1 (fun w => christoffel4 G_aff w 3 3 0) z =
      (1 / 2 : ℝ) * (1 / (R_0_sq * P (z 2))) * (h_φ (z 2)) ^ 2 := by
    rw [hp1_ΓCC0 3 (Or.inr rfl), hc.2.2.2.1, (hshift z hz_box hz1).2.2.2]; ring
  -- Evaluate R^2_{0 2 1}(z) + R^3_{0 3 1}(z)
  have hR23 : riemann4 G_aff z 2 0 2 1 + riemann4 G_aff z 3 0 3 1 =
      -(1 - 6 * (z 2) ^ 2 + (z 2) ^ 4) / (a₀ ^ 2 * (1 + (z 2) ^ 2) ^ 3) -
      (1 / 4 : ℝ) * ((P (z 2) / R_0_sq) * (h_y (z 2)) ^ 2 +
        (1 / (R_0_sq * P (z 2))) * (h_φ (z 2)) ^ 2) := by
    unfold riemann4 Coordinate.riemann
    rw [hp2_Γ210, hp3_Γ310, hp1_Γ220, hp1_Γ330]
    simp only [Fin.sum_univ_four,
      (hhi.2.2.2.2.2.2.1 2).1, (hhi.2.2.2.2.2.2.1 3).1,
      (hΓ_01 z hz 0).1,
      hc.2.2.2.2.2.2.2.2.1,
      hc.2.2.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2.2.2.1,
      (hhi.2.2.2.2.2.2.2 2 3 (Or.inl rfl) (Or.inr rfl)).2.1,
      (hhi.2.2.2.2.2.2.2 3 2 (Or.inr rfl) (Or.inl rfl)).2.1,
      hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.1,
      hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
    ring
  -- Assemble ricci4 G_aff z 0 1 = 0 and invoke near_horizon_extremal_kerr_radial_calibration
  have hr01 : ricci4 G_aff z 0 1 = 0 := hric_zero z hz 0 1
  unfold ricci4 Coordinate.ricci at hr01
  simp only [Fin.sum_univ_four] at hr01
  rw [hR0, hR1] at hr01
  have hF_eq : (1 / 2 : ℝ) * pderiv4 1 (pderiv4 1 (fun w => G_aff w 0 0)) z =
      (1 / 2 : ℝ) * ((P (z 2) / R_0_sq) * (h_y (z 2)) ^ 2 +
        (1 / (R_0_sq * P (z 2))) * (h_φ (z 2)) ^ 2) -
      (1 / 2 : ℝ) * (-2 * (1 - 6 * (z 2) ^ 2 + (z 2) ^ 4) / (a₀ ^ 2 * (1 + (z 2) ^ 2) ^ 3)) := by
    have hhalf : -(1 - 6 * (z 2) ^ 2 + (z 2) ^ 4) / (a₀ ^ 2 * (1 + (z 2) ^ 2) ^ 3) =
        (1 / 2 : ℝ) * (-2 * (1 - 6 * (z 2) ^ 2 + (z 2) ^ 4) / (a₀ ^ 2 * (1 + (z 2) ^ 2) ^ 3)) := by ring
    linarith only [hr01, hR23, hhalf]
  have hcal := near_horizon_extremal_kerr_radial_calibration (a₀ := a₀) (σ := σ_sign) (y := z 2)
    ha₀_ne hσ_cases
  have hy_Icc : z 2 ∈ Icc (-1 : ℝ) 1 := Ioo_subset_Icc_self hy
  have h1_sub_y2_pos : 0 < 1 - (z 2) ^ 2 := by
    have hy1 := hy.1
    have hy2 := hy.2
    nlinarith only [hy1, hy2]
  have h1_sub_y2_ne : 1 - (z 2) ^ 2 ≠ 0 := h1_sub_y2_pos.ne'
  have hφ_term : (1 / (R_0_sq * P (z 2))) * (h_φ (z 2)) ^ 2 =
      4 * (1 - (z 2) ^ 2) / (a₀ ^ 2 * (1 + (z 2) ^ 2) ^ 3) := by
    rw [hP_nhek (z 2) hy_Icc, hhφ_nhek (z 2) hy, hR0_a0]
    have hsq := hcal.1
    rw [hsq]
    field_simp [ha₀_ne, h1y2_ne, h1_sub_y2_ne]; ring
  rw [hφ_term] at hF_eq
  rw [hP_nhek (z 2) hy_Icc, hhy_nhek (z 2) hy_Icc, hR0_a0] at hF_eq
  have hrad_id : 4 * a₀ ^ 2 * (1 - (z 2) ^ 2) / (1 + (z 2) ^ 2) -
      (a₀ ^ 2 * (1 + (z 2) ^ 2)) ^ 2 *
        ((1 / 2 : ℝ) * pderiv4 1 (pderiv4 1 (fun w => G_aff w 0 0)) z) =
      a₀ ^ 2 * (1 + (z 2) ^ 2) := by
    rw [hF_eq]
    exact hcal.2
  refine ⟨?_, hrad_id⟩
  rw [hF_eq]
  field_simp [ha₀_ne, h1y2_ne]; ring

/-- **Step 1C-1 Main Theorem (Calibrated Corotating Affine GNC Horizon Data & All-Order Axial Jets)**:
Every smooth (`C^∞`) 4D stationary pure-vacuum rotating mean-degenerate `S²` horizon component
`RotatingMeanDegenerateHorizonData4 g T ΦT Ω H f_H ι` admits a resliced zero-surface-gravity
section `ι_HI`, global pole-free `2π`-periodic axial flow `(Φ_tilde, Z_rad, Ω_rot ≠ 0)`, meridian
decomposition `(p_minus, p_plus, e₁, e₂, m, m', J_perp, R_jac, L_mer, E_minus, E_plus)`, two-sided
affine null geodesic map `(r_aff0, Ψ_aff, V_aff)`, equal-area NHEK coordinate `(R_0_sq, a₀, y_of_s,
s_of_y, P, h_y, h_φ, σ_sign)`, and corotating affine Gaussian null pullback metric
`G_aff = pullbackSym2_4 Ξ_aff g` (`Ξ_aff = corotAffineMap4 ΦT Ψ_aff Φ_tilde m s_of_y Ω_rot`) such
that:
1. `P y = 2 * (1 - y ^ 2) / (1 + y ^ 2)` and `h_y y = -2 * y / (1 + y ^ 2)` on `[-1, 1]`, and
   `h_φ y = σ_sign * (4 * (1 - y ^ 2) / (1 + y ^ 2) ^ 2)` on `(-1, 1)` (`σ_sign ∈ {1, -1}`);
2. `(1 / 2) ∂_1² G_{00}(z) = (3 - 6 y² - y⁴) / (a₀² (1 + y²)³)` at `z 1 = 0` (`y = z 2`), giving
   the exact extremal Kerr / NHEK radial boost calibration
   `4 a₀² (1 - y²) / (1 + y²) - (a₀² (1 + y²))² * ((1 / 2) ∂_1² G_{00}(z)) = a₀² (1 + y²)`;
3. `IsAxialFlatUpTo (affineGncRegSet4 G_aff Ξ_aff r_aff0) k (fun w => G_aff w α β)` holds for
   **all transverse orders `k ∈ ℕ`** and all `α, β : Fin 4`. -/
theorem exists_calibrated_affine_gnc_horizon_data
    {g : Sym2Field4} {T : VecField4} {ΦT : ℝ → Vec4 → Vec4}
    {Ω H : Set Vec4} {f_H : Vec4 → ℝ} {ι : Vec3 → Vec4}
    (hData : RotatingMeanDegenerateHorizonData4 g T ΦT Ω H f_H ι) :
    ∃ (ι_HI : Vec3 → Vec4)
      (Φ_tilde : ℝ → Vec3 → Vec3) (Z_rad : Vec3 → Vec3)
      (Ω_rot : ℝ) (p_minus p_plus e₁ e₂ : Vec3)
      (m m' J_perp : ℝ → Vec3) (R_jac : ℝ → ℝ) (L_mer : ℝ)
      (E_minus E_plus : ℝ × ℝ → Vec3)
      (r_aff0 : ℝ) (Ψ_aff V_aff : ℝ → Vec3 → Vec4)
      (R_0_sq a₀ σ_sign : ℝ) (y_of_s s_of_y P h_y h_φ : ℝ → ℝ),
      let Ξ_aff := corotAffineMap4 ΦT Ψ_aff Φ_tilde m s_of_y Ω_rot
      let G_aff := pullbackSym2_4 Ξ_aff g
      RotatingMeanDegenerateHorizonData4 g T ΦT Ω H f_H ι_HI ∧
      (∀ q ∈ unitSphere2,
        sectionSurfaceGravity3 g T ι_HI q = 0 ∧
        sectionGeneratorAccel4 g T ι_HI q = 0) ∧
      Ω_rot ≠ 0 ∧
      0 < L_mer ∧
      p_minus ∈ unitSphere2 ∧
      p_plus ∈ unitSphere2 ∧
      p_plus ≠ p_minus ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Φ_tilde)
        ((Set.univ : Set ℝ) ×ˢ shellO_S2) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) Z_rad shellO_S2 ∧
      (∀ θ : ℝ, ∀ q ∈ shellO_S2, ‖Φ_tilde θ q‖ = ‖q‖) ∧
      (∀ θ : ℝ, MapsTo (Φ_tilde θ) shellO_S2 shellO_S2) ∧
      (∀ θ : ℝ, MapsTo (Φ_tilde θ) unitSphere2 unitSphere2) ∧
      (∀ q ∈ shellO_S2, Φ_tilde 0 q = q) ∧
      (∀ θ₁ θ₂ : ℝ, ∀ q ∈ shellO_S2,
        Φ_tilde (θ₁ + θ₂) q = Φ_tilde θ₁ (Φ_tilde θ₂ q)) ∧
      (∀ q ∈ shellO_S2, Φ_tilde (2 * Real.pi) q = q) ∧
      (∀ θ : ℝ, ∀ q ∈ shellO_S2,
        Φ_tilde (θ + 2 * Real.pi) q = Φ_tilde θ q) ∧
      (∀ θ : ℝ, ∀ q ∈ shellO_S2,
        HasDerivAt (fun s => Φ_tilde s q) (Z_rad (Φ_tilde θ q)) θ) ∧
      (∀ θ : ℝ, ∀ q ∈ shellO_S2,
        Z_rad (Φ_tilde θ q) = fderiv ℝ (Φ_tilde θ) q (Z_rad q)) ∧
      (∀ q ∈ unitSphere2,
        Z_rad q = Ω_rot⁻¹ • sectionShiftParam3 g T ι_HI q ∧
        @inner ℝ Vec3 _ q (Z_rad q) = 0) ∧
      (∀ θ : ℝ, ∀ {q v : Vec3}, q ∈ unitSphere2 → @inner ℝ Vec3 _ q v = 0 →
        @inner ℝ Vec3 _ (Φ_tilde θ q) (fderiv ℝ (Φ_tilde θ) q v) = 0) ∧
      (∀ θ : ℝ, ∀ q ∈ shellO_S2, ∀ u w : Vec3,
        bilin3 (cylMetricMat3 g ι_HI (Φ_tilde θ q))
          (fderiv ℝ (Φ_tilde θ) q u) (fderiv ℝ (Φ_tilde θ) q w) =
          bilin3 (cylMetricMat3 g ι_HI q) u w) ∧
      Z_rad p_minus = 0 ∧
      Z_rad p_plus = 0 ∧
      (∀ θ : ℝ, Φ_tilde θ p_minus = p_minus ∧ Φ_tilde θ p_plus = p_plus) ∧
      ContDiff ℝ (⊤ : ℕ∞) m ∧
      ContDiff ℝ (⊤ : ℕ∞) m' ∧
      ContDiff ℝ (⊤ : ℕ∞) J_perp ∧
      ContDiff ℝ (⊤ : ℕ∞) R_jac ∧
      m 0 = p_minus ∧
      m' 0 = e₁ ∧
      J_perp 0 = e₂ ∧
      m L_mer = p_plus ∧
      (∀ s : ℝ,
        m s ∈ unitSphere2 ∧
        @inner ℝ Vec3 _ (m s) (m' s) = 0 ∧
        @inner ℝ Vec3 _ (m s) (J_perp s) = 0 ∧
        bilin3 (cylMetricMat3 g ι_HI (m s)) (m' s) (m' s) = 1 ∧
        bilin3 (cylMetricMat3 g ι_HI (m s)) (J_perp s) (J_perp s) = 1 ∧
        bilin3 (cylMetricMat3 g ι_HI (m s)) (m' s) (J_perp s) = 0 ∧
        HasDerivAt m (m' s) s) ∧
      (∀ s : ℝ, Z_rad (m s) = R_jac s • J_perp s) ∧
      (∀ θ s : ℝ,
        Z_rad (Φ_tilde θ (m s)) = R_jac s • (fderiv ℝ (Φ_tilde θ) (m s) (J_perp s))) ∧
      R_jac 0 = 0 ∧
      R_jac L_mer = 0 ∧
      HasDerivAt R_jac 1 0 ∧
      HasDerivAt R_jac (-1) L_mer ∧
      (∀ s ∈ Ioo 0 L_mer, 0 < R_jac s) ∧
      (∀ s : ℝ, m (-s) = Φ_tilde Real.pi (m s) ∧ R_jac (-s) = - R_jac s) ∧
      (∀ s : ℝ,
        m (L_mer + s) = Φ_tilde Real.pi (m (L_mer - s)) ∧
        R_jac (L_mer - s) = - R_jac (L_mer + s)) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) E_minus {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 15} ∧
      ContDiffOn ℝ (⊤ : ℕ∞) E_plus {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 15} ∧
      E_minus (0, 0) = p_minus ∧
      E_plus (0, 0) = p_plus ∧
      (∀ p : ℝ × ℝ, p.1 ^ 2 + p.2 ^ 2 < 15 →
        E_minus p ∈ unitSphere2 ∧ E_plus p ∈ unitSphere2) ∧
      (∀ ρ θ : ℝ, ρ ^ 2 < 15 →
        E_minus (ρ * Real.cos θ, ρ * Real.sin θ) = Φ_tilde θ (m ρ) ∧
        E_plus (ρ * Real.cos θ, ρ * Real.sin θ) = Φ_tilde θ (m (L_mer - ρ))) ∧
      (∀ q ∈ unitSphere2,
        ∃ s ∈ Icc 0 L_mer, ∃ θ ∈ Icc 0 (2 * Real.pi), Φ_tilde θ (m s) = q) ∧
      0 < r_aff0 ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Ψ_aff) (Ioo (-r_aff0) r_aff0 ×ˢ shellO_S2) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry V_aff) (Ioo (-r_aff0) r_aff0 ×ˢ shellO_S2) ∧
      (∀ r ∈ Ioo (-r_aff0) r_aff0, ∀ x ∈ shellO_S2, Ψ_aff r x ∈ Ω) ∧
      (∀ r ∈ Ioo (-r_aff0) r_aff0, ∀ x ∈ shellO_S2,
        Ψ_aff r (radProjS2 x) = Ψ_aff r x ∧ V_aff r (radProjS2 x) = V_aff r x) ∧
      (∀ p ∈ unitSphere2,
        Ψ_aff 0 p = ι_HI p ∧ V_aff 0 p = sectionTransverseNull4 g T f_H ι_HI p) ∧
      (∀ r ∈ Ioo (-r_aff0) r_aff0, ∀ x ∈ shellO_S2,
        HasDerivAt (fun s => Ψ_aff s x) (V_aff r x) r ∧
        ∀ σ : Fin 4,
          HasDerivAt (fun s => V_aff s x σ)
            (-(∑ μ : Fin 4, ∑ ν : Fin 4,
              christoffel4 g (Ψ_aff r x) σ μ ν * V_aff r x μ * V_aff r x ν)) r) ∧
      (∀ r ∈ Ioo (-r_aff0) r_aff0, ∀ x ∈ shellO_S2,
        quadForm4 (g (Ψ_aff r x)) (V_aff r x) = 0) ∧
      0 < R_0_sq ∧
      0 < a₀ ∧
      R_0_sq = 2 * a₀ ^ 2 ∧
      (σ_sign = 1 ∨ σ_sign = -1) ∧
      ContDiff ℝ (⊤ : ℕ∞) y_of_s ∧
      y_of_s 0 = -1 ∧
      y_of_s L_mer = 1 ∧
      (∀ s : ℝ, HasDerivAt y_of_s (R_jac s / R_0_sq) s) ∧
      StrictMonoOn y_of_s (Icc 0 L_mer) ∧
      ContinuousOn s_of_y (Icc (-1 : ℝ) 1) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) s_of_y (Ioo (-1 : ℝ) 1) ∧
      s_of_y (-1) = 0 ∧
      s_of_y 1 = L_mer ∧
      MapsTo s_of_y (Icc (-1 : ℝ) 1) (Icc 0 L_mer) ∧
      MapsTo s_of_y (Ioo (-1 : ℝ) 1) (Ioo 0 L_mer) ∧
      (∀ s ∈ Icc 0 L_mer, s_of_y (y_of_s s) = s) ∧
      (∀ y ∈ Icc (-1 : ℝ) 1, y_of_s (s_of_y y) = y) ∧
      (∀ y ∈ Ioo (-1 : ℝ) 1, HasDerivAt s_of_y (R_0_sq / R_jac (s_of_y y)) y) ∧
      (∀ y ∈ Ioo (-1 : ℝ) 1, 0 < P y ∧ P y = (R_jac (s_of_y y)) ^ 2 / R_0_sq) ∧
      (∀ y ∈ Icc (-1 : ℝ) 1, P y = 2 * (1 - y ^ 2) / (1 + y ^ 2)) ∧
      (∀ y ∈ Icc (-1 : ℝ) 1, h_y y = -2 * y / (1 + y ^ 2)) ∧
      (∀ y ∈ Ioo (-1 : ℝ) 1,
        h_φ y = σ_sign * (4 * (1 - y ^ 2) / (1 + y ^ 2) ^ 2)) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) Ξ_aff (affineGncBox4 r_aff0) ∧
      MapsTo Ξ_aff (affineGncBox4 r_aff0) Ω ∧
      (∀ α β : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => G_aff z α β) (affineGncBox4 r_aff0)) ∧
      (∀ z ∈ affineGncBox4 r_aff0, (G_aff z).IsSymm) ∧
      (∀ s : ℝ, ∀ z ∈ affineGncBox4 r_aff0, G_aff (z + helixShift4 Ω_rot s) = G_aff z) ∧
      (∀ z ∈ affineGncBox4 r_aff0, G_aff (z + periodShift4) = G_aff z) ∧
      (∀ z ∈ affineGncBox4 r_aff0,
        G_aff z 1 0 = 1 ∧ G_aff z 0 1 = 1 ∧ G_aff z 1 1 = 0 ∧
        G_aff z 1 2 = 0 ∧ G_aff z 2 1 = 0 ∧ G_aff z 1 3 = 0 ∧ G_aff z 3 1 = 0) ∧
      (∀ z ∈ affineGncBox4 r_aff0, z 1 = 0 →
        G_aff z 0 0 = 0 ∧
        pderiv4 1 (fun w => G_aff w 0 0) z = 0 ∧
        G_aff z 0 2 = 0 ∧ G_aff z 2 0 = 0 ∧
        G_aff z 0 3 = 0 ∧ G_aff z 3 0 = 0 ∧
        G_aff z 2 2 = R_0_sq / P (z 2) ∧
        G_aff z 2 3 = 0 ∧ G_aff z 3 2 = 0 ∧
        G_aff z 3 3 = R_0_sq * P (z 2) ∧
        (jacobianMat4 Ξ_aff z).det ≠ 0 ∧
        pderiv4 1 (fun w => G_aff w 0 2) z = h_y (z 2) ∧
        pderiv4 1 (fun w => G_aff w 2 0) z = h_y (z 2) ∧
        pderiv4 1 (fun w => G_aff w 0 3) z = h_φ (z 2) ∧
        pderiv4 1 (fun w => G_aff w 3 0) z = h_φ (z 2) ∧
        (1 / 2 : ℝ) * pderiv4 1 (pderiv4 1 (fun w => G_aff w 0 0)) z =
          (3 - 6 * (z 2) ^ 2 - (z 2) ^ 4) / (a₀ ^ 2 * (1 + (z 2) ^ 2) ^ 3) ∧
        4 * a₀ ^ 2 * (1 - (z 2) ^ 2) / (1 + (z 2) ^ 2) -
          (a₀ ^ 2 * (1 + (z 2) ^ 2)) ^ 2 *
            ((1 / 2 : ℝ) * pderiv4 1 (pderiv4 1 (fun w => G_aff w 0 0)) z) =
          a₀ ^ 2 * (1 + (z 2) ^ 2)) ∧
      (∀ k : ℕ, ∀ α β : Fin 4,
        IsAxialFlatUpTo (affineGncRegSet4 G_aff Ξ_aff r_aff0) k (fun w => G_aff w α β)) := by
  rcases exists_hollands_ishibashi_resliced_section hData with
    ⟨ι_HI, Φ_tilde, Z_rad, Ω_rot, p_minus, p_plus, e₁, e₂,
      m, m', J_perp, R_jac, L_mer, E_minus, E_plus,
      hData_HI, hzero_HI, _, _, _,
      hΩ_ne, hL_pos, hp_minus, hp_plus, hp_ne_poles,
      hΦ_sm, hZ_sm, hΦ_norm, hΦ_maps, hΦ_S2, hΦ_zero, hΦ_add, hΦ_2pi, hΦ_add_2pi,
      _, hΦ_deriv, hZ_push, hZ_S2, hΦ_tan, hΦ_iso,
      hZ_minus, hZ_plus, hΦ_poles,
      _, _, _, _, _,
      hm_sm, hm'_sm, hJ_sm, hR_sm,
      hm_0, hm'_0, hJ_0, hm_L,
      hm_frame_full, hZ_along_m, hZ_along_rot,
      hR_0, hR_L, hR_d0, hR_dL, hR_pos_Ioo,
      hodd_minus, hodd_plus,
      hEm_sm, hEp_sm, hEm_00, hEp_00, hE_S2, hE_polar, hsurj_S2⟩
  have hm_frame : ∀ s : ℝ,
      m s ∈ unitSphere2 ∧
      @inner ℝ Vec3 _ (m s) (m' s) = 0 ∧
      @inner ℝ Vec3 _ (m s) (J_perp s) = 0 ∧
      bilin3 (cylMetricMat3 g ι_HI (m s)) (m' s) (m' s) = 1 ∧
      bilin3 (cylMetricMat3 g ι_HI (m s)) (J_perp s) (J_perp s) = 1 ∧
      bilin3 (cylMetricMat3 g ι_HI (m s)) (m' s) (J_perp s) = 0 ∧
      HasDerivAt m (m' s) s :=
    fun s => ⟨(hm_frame_full s).1, (hm_frame_full s).2.1, (hm_frame_full s).2.2.1,
      (hm_frame_full s).2.2.2.1, (hm_frame_full s).2.2.2.2.1, (hm_frame_full s).2.2.2.2.2.1,
      (hm_frame_full s).2.2.2.2.2.2.1⟩
  rcases exists_affine_null_geodesic_map hData_HI with
    ⟨r_aff0, Ψ_aff, V_aff, hr0_pos, hΨ_sm, hV_sm, hΨ_Ω, hrad_inv, h0_val, hode_both, hnull_all⟩
  rcases exists_equal_area_meridian_calibration hL_pos hR_sm hR_0 hR_L hR_d0 hR_dL hR_pos_Ioo with
    ⟨R_0_sq, a₀, y_of_s, s_of_y, P,
      hR0_pos, ha₀_pos, hR0_a0,
      hy_sm, hy_0, hy_L, hy_deriv, hy_strict,
      hs_cont, hs_sm, hs_neg1, hs_pos1, hs_maps_Icc, hs_maps_Ioo,
      hs_left_inv, hs_right_inv, hs_deriv,
      hP_cont, hP_sm, hP_neg1, hP_pos1, hP_pos_eq, _, hdP_neg1, hdP_pos1⟩
  have hy_maps_Ioo : ∀ s ∈ Ioo 0 L_mer, y_of_s s ∈ Ioo (-1 : ℝ) 1 := by
    intro s hs
    refine ⟨?_, ?_⟩
    · rw [← hy_0]; exact hy_strict ⟨le_rfl, hL_pos.le⟩ (Ioo_subset_Icc_self hs) hs.1
    · rw [← hy_L]; exact hy_strict (Ioo_subset_Icc_self hs) ⟨hL_pos.le, le_rfl⟩ hs.2
  have hP_pos : ∀ y ∈ Ioo (-1 : ℝ) 1, 0 < P y := fun y hy => (hP_pos_eq y hy).1
  let Ξ_aff := corotAffineMap4 ΦT Ψ_aff Φ_tilde m s_of_y Ω_rot
  let G_aff := pullbackSym2_4 Ξ_aff g
  rcases corotating_affine_gnc_metric_properties hData_HI (fun q hq => (hzero_HI q hq).2)
      hΩ_ne hΦ_sm hΦ_S2 hΦ_add_2pi hΦ_deriv hZ_S2 hΦ_tan hΦ_iso hm_sm hm_frame
      hZ_along_rot hR_pos_Ioo hr0_pos hΨ_sm hΨ_Ω hrad_inv h0_val hode_both hnull_all
      hR0_pos hs_sm hs_maps_Ioo hs_deriv hP_pos_eq with
    ⟨hΞ_sm, hΞ_maps, hG_sm, hG_symm, hG_helix, hG_per, hG_gauge, hG_hor⟩
  rcases affineGnc_base0_and_step0A_axial_jets hData_HI.vacuum hΩ_ne hR0_pos hP_pos
      hΞ_sm hΞ_maps (rfl : G_aff = pullbackSym2_4 Ξ_aff g) hG_sm hG_symm hG_helix
      hG_gauge hG_hor with ⟨hbase0, hbase1_nonang⟩
  rcases affineGnc_reg_properties hData_HI.vacuum hR0_pos hP_pos hΞ_sm hΞ_maps
      (rfl : G_aff = pullbackSym2_4 Ξ_aff g) hG_sm hG_symm hG_gauge hG_hor with
    ⟨_, hhor_mem, _, _, _, _, _, _⟩
  have hp3_p1_0A : ∀ A : Fin 4, (A = 2 ∨ A = 3) →
      ∀ z ∈ affineGncBox4 r_aff0, z 1 = 0 →
        pderiv4 3 (pderiv4 1 (fun w => G_aff w 0 A)) z = 0 := by
    intro A _ z hz hz1
    have hflat := hbase1_nonang 0 A (Or.inl rfl)
    have h0 := hflat.2.2.2 [1] (by simp) z (hhor_mem z hz hz1) hz1
    change pderiv4 1 (pderiv4 3 (fun w => G_aff w 0 A)) z = 0 at h0
    rwa [pderiv4_comm_of_contDiffOn (isOpen_affineGncBox4 r_aff0) (hG_sm 0 A) hz 3 1]
  rcases affineGnc_shift_pole_continuity hData_HI hL_pos hΦ_sm hΦ_S2 hΦ_zero hΦ_deriv
      hZ_sm hm_sm hm'_sm hR_sm (fun s => ⟨(hm_frame s).1, (hm_frame s).2.2.2.2.2.2⟩)
      hR_0 hR_L hR_d0 hR_dL hR_pos_Ioo
      (fun s => (hodd_minus s).1) (fun s => (hodd_plus s).1)
      hr0_pos hR0_pos hΨ_sm hΨ_Ω hy_maps_Ioo hs_cont hs_sm hs_maps_Icc hs_maps_Ioo
      hs_left_inv hs_deriv (rfl : Ξ_aff = _) (rfl : G_aff = _) hG_sm hG_symm hG_helix
      hp3_p1_0A with ⟨h_y, h_φ, hhy_cont, hhy_sm, hhφ_sm, hshift⟩
  rcases affineGnc_angular_ricci_and_base1 hData_HI.vacuum hr0_pos hΩ_ne hR0_pos hP_sm hP_pos
      hhy_sm hhφ_sm hΞ_sm hΞ_maps (rfl : G_aff = _) hG_sm hG_symm hG_helix hG_per
      hG_gauge hG_hor hbase0 hbase1_nonang hshift with
    ⟨hbase1, heq_yφ, heq_yy, heq_φφ⟩
  rcases affineGnc_ricci01_and_nhek_calibration hData_HI.vacuum hR0_pos ha₀_pos hR0_a0
      hP_cont hhy_cont hP_sm hhy_sm hhφ_sm hP_pos hP_neg1 hP_pos1 hdP_neg1 hdP_pos1
      heq_yφ heq_yy heq_φφ hΞ_sm hΞ_maps (rfl : G_aff = _) hG_sm hG_symm hG_gauge hG_hor
      hbase0 hbase1 hshift with
    ⟨hP_nhek, hhy_nhek, σ_sign, hσ_cases, hhφ_nhek, hric01_cal⟩
  have hall_jets := affineGnc_all_order_axial_jets hData_HI.vacuum hΩ_ne hR0_pos hP_pos
    hΞ_sm hΞ_maps (rfl : G_aff = _) hG_sm hG_symm hG_helix hG_per hG_gauge hG_hor hbase1
  refine ⟨ι_HI, Φ_tilde, Z_rad, Ω_rot, p_minus, p_plus, e₁, e₂,
    m, m', J_perp, R_jac, L_mer, E_minus, E_plus,
    r_aff0, Ψ_aff, V_aff, R_0_sq, a₀, σ_sign, y_of_s, s_of_y, P, h_y, h_φ,
    hData_HI, hzero_HI, hΩ_ne, hL_pos, hp_minus, hp_plus, hp_ne_poles,
    hΦ_sm, hZ_sm, hΦ_norm, hΦ_maps, hΦ_S2, hΦ_zero, hΦ_add, hΦ_2pi, hΦ_add_2pi,
    hΦ_deriv, hZ_push, hZ_S2, hΦ_tan, hΦ_iso,
    hZ_minus, hZ_plus, hΦ_poles,
    hm_sm, hm'_sm, hJ_sm, hR_sm, hm_0, hm'_0, hJ_0, hm_L,
    hm_frame, hZ_along_m, hZ_along_rot,
    hR_0, hR_L, hR_d0, hR_dL, hR_pos_Ioo, hodd_minus, hodd_plus,
    hEm_sm, hEp_sm, hEm_00, hEp_00, hE_S2, hE_polar, hsurj_S2,
    hr0_pos, hΨ_sm, hV_sm, hΨ_Ω, hrad_inv, h0_val, hode_both, hnull_all,
    hR0_pos, ha₀_pos, hR0_a0, hσ_cases,
    hy_sm, hy_0, hy_L, hy_deriv, hy_strict,
    hs_cont, hs_sm, hs_neg1, hs_pos1, hs_maps_Icc, hs_maps_Ioo,
    hs_left_inv, hs_right_inv, hs_deriv,
    hP_pos_eq, hP_nhek, hhy_nhek, hhφ_nhek,
    hΞ_sm, hΞ_maps, hG_sm, hG_symm, hG_helix, hG_per, hG_gauge,
    fun z hz hz1 => ?_, hall_jets⟩
  have hh := hG_hor z hz hz1
  have hsh := hshift z hz hz1
  have hrc := hric01_cal z hz hz1
  exact ⟨hh.1, hh.2.1, hh.2.2.1, hh.2.2.2.1, hh.2.2.2.2.1, hh.2.2.2.2.2.1,
    hh.2.2.2.2.2.2.1, hh.2.2.2.2.2.2.2.1, hh.2.2.2.2.2.2.2.2.1, hh.2.2.2.2.2.2.2.2.2.1,
    hh.2.2.2.2.2.2.2.2.2.2,
    hsh.1, hsh.2.1, hsh.2.2.1, hsh.2.2.2,
    hrc.1, hrc.2⟩

end TruthMines.Results.RotatingDegenerateHawkingRigidity
