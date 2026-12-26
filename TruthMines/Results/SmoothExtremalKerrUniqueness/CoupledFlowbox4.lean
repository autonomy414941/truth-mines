module

public import TruthMines.Results.SmoothExtremalKerrUniqueness.CoupledWaveCarleman4

/-! # Equivariant transport on a transverse geodesic flowbox -/

@[expose] public section

noncomputable section

open Filter Finset Function MeasureTheory Matrix Metric Set Topology
open scoped ContDiff

namespace TruthMines.Results.SmoothExtremalKerrUniqueness.Internal

open TruthMines.DegenerateErgoregionKillingExtension

/-! ### 3. `exp(t • C_mat)`-equivariant families and 4D coupled transverse geodesic Killing extension -/

lemma expMatFin_comm_self {m : ℕ} (C_mat : Matrix (Fin m) (Fin m) ℝ) (t : ℝ) :
    C_mat * expMatFin C_mat t = expMatFin C_mat t * C_mat := by
  ext a b
  simpa only [Matrix.mul_apply] using
    (hasDerivAt_expMatFin_entry C_mat t a b).unique
      (hasDerivAt_expMatFin_entry_right C_mat t a b)

/-- An `m`-component scalar family `F : Fin m → Vec4 → ℝ` on `stationaryCylinder4 W` is
`exp(t • C_mat)`-equivariant if `F_a(t, q) = ∑_c (exp(t • C_mat))_{a,c} F_c(0, q)`. -/
def IsExpEquivariantFamily4 {m : ℕ} (C_mat : Matrix (Fin m) (Fin m) ℝ)
    (W : Set Vec3) (F : Fin m → Vec4 → ℝ) : Prop :=
  ∀ a : Fin m, ∀ q ∈ W, ∀ t : ℝ,
    F a (spacetimePoint4 t q) =
      ∑ c : Fin m, expMatFin C_mat t a c * F c (spacetimePoint4 0 q)

lemma IsExpEquivariantFamily4.mono {m : ℕ} {C_mat : Matrix (Fin m) (Fin m) ℝ}
    {W₁ W₂ : Set Vec3} (hsub : W₁ ⊆ W₂) {F : Fin m → Vec4 → ℝ}
    (hF : IsExpEquivariantFamily4 C_mat W₂ F) :
    IsExpEquivariantFamily4 C_mat W₁ F :=
  fun a q hq t => hF a q (hsub hq) t

lemma IsExpEquivariantFamily4.shift {m : ℕ} {C_mat : Matrix (Fin m) (Fin m) ℝ}
    {W : Set Vec3} {F : Fin m → Vec4 → ℝ}
    (hF : IsExpEquivariantFamily4 C_mat W F)
    (a : Fin m) {q : Vec3} (hq : q ∈ W) (t₁ t₂ : ℝ) :
    F a (spacetimePoint4 (t₁ + t₂) q) =
      ∑ b : Fin m, expMatFin C_mat t₁ a b * F b (spacetimePoint4 t₂ q) := by
  rw [hF a q hq (t₁ + t₂), expMatFin_add]
  simp_rw [Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hF b q hq t₂, Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ => by ring

lemma IsExpEquivariantFamily4.add {m : ℕ} {C_mat : Matrix (Fin m) (Fin m) ℝ}
    {W : Set Vec3} {F₁ F₂ : Fin m → Vec4 → ℝ}
    (h₁ : IsExpEquivariantFamily4 C_mat W F₁)
    (h₂ : IsExpEquivariantFamily4 C_mat W F₂) :
    IsExpEquivariantFamily4 C_mat W (fun a x => F₁ a x + F₂ a x) := by
  intro a q hq t
  dsimp only
  rw [h₁ a q hq t, h₂ a q hq t, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun c _ => by ring

lemma IsExpEquivariantFamily4.sub {m : ℕ} {C_mat : Matrix (Fin m) (Fin m) ℝ}
    {W : Set Vec3} {F₁ F₂ : Fin m → Vec4 → ℝ}
    (h₁ : IsExpEquivariantFamily4 C_mat W F₁)
    (h₂ : IsExpEquivariantFamily4 C_mat W F₂) :
    IsExpEquivariantFamily4 C_mat W (fun a x => F₁ a x - F₂ a x) := by
  intro a q hq t
  dsimp only
  rw [h₁ a q hq t, h₂ a q hq t, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun c _ => by ring

lemma IsExpEquivariantFamily4.mul_time_indep {m : ℕ} {C_mat : Matrix (Fin m) (Fin m) ℝ}
    {W : Set Vec3} {ϕ : Vec4 → ℝ} {F : Fin m → Vec4 → ℝ}
    (hϕ : ∀ q ∈ W, ∀ t : ℝ, ϕ (spacetimePoint4 t q) = ϕ (spacetimePoint4 0 q))
    (hF : IsExpEquivariantFamily4 C_mat W F) :
    IsExpEquivariantFamily4 C_mat W (fun a x => ϕ x * F a x) := by
  intro a q hq t
  dsimp only
  rw [hϕ q hq t, hF a q hq t, Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ => by ring

lemma IsExpEquivariantFamily4.finset_sum {m : ℕ} {C_mat : Matrix (Fin m) (Fin m) ℝ}
    {W : Set Vec3} {ι : Type*} (S : Finset ι) {F : ι → Fin m → Vec4 → ℝ}
    (hF : ∀ k ∈ S, IsExpEquivariantFamily4 C_mat W (F k)) :
    IsExpEquivariantFamily4 C_mat W (fun a x => ∑ k ∈ S, F k a x) := by
  intro a q hq t
  dsimp only
  have h1 : (∑ k ∈ S, F k a (spacetimePoint4 t q)) =
      ∑ k ∈ S, ∑ c : Fin m, expMatFin C_mat t a c * F k c (spacetimePoint4 0 q) :=
    Finset.sum_congr rfl fun k hk => hF k hk a q hq t
  rw [h1, Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ => (Finset.mul_sum _ _ _).symm

lemma IsExpEquivariantFamily4.pderiv4_zero_eq {m : ℕ} {C_mat : Matrix (Fin m) (Fin m) ℝ}
    {W : Set Vec3} (hW : IsOpen W) {F : Fin m → Vec4 → ℝ}
    (hF_diff : ∀ a : Fin m, DifferentiableOn ℝ (F a) (stationaryCylinder4 W))
    (hF : IsExpEquivariantFamily4 C_mat W F)
    {x : Vec4} (hx : x ∈ stationaryCylinder4 W) (a : Fin m) :
    pderiv4 0 (F a) x = ∑ b : Fin m, C_mat a b * F b x := by
  have hUW : IsOpen (stationaryCylinder4 W) := isOpen_stationaryCylinder4 hW
  have hd : DifferentiableAt ℝ (F a) x := (hF_diff a).differentiableAt (hUW.mem_nhds hx)
  apply pderiv4_eq_of_hasDerivAt hd
  let q : Vec3 := spatialProj4 x
  have hq : q ∈ W := hx
  have hfn : (fun s : ℝ => F a (x + s • basisVec4 0)) =
      fun s : ℝ => ∑ b : Fin m, expMatFin C_mat s a b * F b x := by
    ext s
    have hpt : x + s • basisVec4 0 = spacetimePoint4 (s + x 0) q := by
      ext μ; refine Fin.cases ?_ ?_ μ
      · simp [spacetimePoint4, basisVec4_apply, add_comm]
      · intro i; simp [spacetimePoint4, q, spatialProj4, basisVec4_apply]
    have hx_pt : spacetimePoint4 (x 0) q = x := spacetimePoint4_eta x
    rw [hpt, hF.shift a hq s (x 0), hx_pt]
  rw [hfn]
  have hd_sum : HasDerivAt (fun s : ℝ => ∑ b : Fin m, expMatFin C_mat s a b * F b x)
      (∑ b : Fin m, (∑ c : Fin m, C_mat a c * expMatFin C_mat 0 c b) * F b x) 0 :=
    HasDerivAt.fun_sum fun b _ => (hasDerivAt_expMatFin_entry C_mat 0 a b).mul_const (F b x)
  refine hd_sum.congr_deriv ?_
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [expMatFin_zero, Matrix.one_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

set_option backward.isDefEq.respectTransparency false in
lemma IsExpEquivariantFamily4.pderiv4_all {m : ℕ} {C_mat : Matrix (Fin m) (Fin m) ℝ}
    {W : Set Vec3} (hW : IsOpen W) {F : Fin m → Vec4 → ℝ}
    (hF_diff : ∀ a : Fin m, DifferentiableOn ℝ (F a) (stationaryCylinder4 W))
    (hF : IsExpEquivariantFamily4 C_mat W F) (α : Fin 4) :
    IsExpEquivariantFamily4 C_mat W (fun a x => pderiv4 α (F a) x) := by
  have hUW : IsOpen (stationaryCylinder4 W) := isOpen_stationaryCylinder4 hW
  refine Fin.cases ?_ ?_ α
  · intro a q hq t
    dsimp only
    have hxt : spacetimePoint4 t q ∈ stationaryCylinder4 W :=
      (mem_stationaryCylinder4_spacetimePoint4 W t q).mpr hq
    have hx0 : spacetimePoint4 0 q ∈ stationaryCylinder4 W :=
      (mem_stationaryCylinder4_spacetimePoint4 W 0 q).mpr hq
    rw [hF.pderiv4_zero_eq hW hF_diff hxt a]
    have hcomm := congr_fun (congr_fun (expMatFin_comm_self C_mat t) a)
    calc ∑ b : Fin m, C_mat a b * F b (spacetimePoint4 t q)
        = ∑ b : Fin m, C_mat a b *
            (∑ c : Fin m, expMatFin C_mat t b c * F c (spacetimePoint4 0 q)) :=
          Finset.sum_congr rfl fun b _ => by rw [hF b q hq t]
      _ = ∑ c : Fin m, ((C_mat * expMatFin C_mat t) a c) * F c (spacetimePoint4 0 q) := by
          simp_rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
      _ = ∑ c : Fin m, ((expMatFin C_mat t * C_mat) a c) * F c (spacetimePoint4 0 q) :=
          Finset.sum_congr rfl fun c _ => by rw [hcomm c]
      _ = ∑ b : Fin m, expMatFin C_mat t a b *
            (∑ c : Fin m, C_mat b c * F c (spacetimePoint4 0 q)) := by
          simp_rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => by ring
      _ = ∑ b : Fin m, expMatFin C_mat t a b * pderiv4 0 (F b) (spacetimePoint4 0 q) :=
          Finset.sum_congr rfl fun b _ => by rw [hF.pderiv4_zero_eq hW hF_diff hx0 b]
  · intro i a q hq t
    dsimp only
    have hxt : spacetimePoint4 t q ∈ stationaryCylinder4 W :=
      (mem_stationaryCylinder4_spacetimePoint4 W t q).mpr hq
    have hx0 : spacetimePoint4 0 q ∈ stationaryCylinder4 W :=
      (mem_stationaryCylinder4_spacetimePoint4 W 0 q).mpr hq
    have hd_t : DifferentiableAt ℝ (F a) (spacetimePoint4 t q) :=
      (hF_diff a).differentiableAt (hUW.mem_nhds hxt)
    apply pderiv4_eq_of_hasDerivAt hd_t
    let e_i : Vec3 := fun j => if j = i then 1 else 0
    have hcont_add : ContinuousAt (fun s : ℝ => q + s • e_i) 0 :=
      continuousAt_const.add (continuousAt_id.smul continuousAt_const)
    have hmem_ev : ∀ᶠ s : ℝ in 𝓝 0, q + s • e_i ∈ W :=
      hcont_add.preimage_mem_nhds (hW.mem_nhds (by simpa using hq))
    have hev : (fun s : ℝ => F a (spacetimePoint4 t q + s • basisVec4 i.succ)) =ᶠ[𝓝 0]
        fun s : ℝ => ∑ c : Fin m,
          expMatFin C_mat t a c * F c (spacetimePoint4 0 q + s • basisVec4 i.succ) := by
      filter_upwards [hmem_ev] with s hs
      have hpt_t : spacetimePoint4 t q + s • basisVec4 i.succ =
          spacetimePoint4 t (q + s • e_i) := by
        ext μ; refine Fin.cases ?_ ?_ μ
        · simp [spacetimePoint4, basisVec4_apply, (Fin.succ_ne_zero i).symm]
        · intro j; simp [spacetimePoint4, e_i, basisVec4_apply, Fin.succ_inj]
      have hpt_0 : spacetimePoint4 0 q + s • basisVec4 i.succ =
          spacetimePoint4 0 (q + s • e_i) := by
        ext μ; refine Fin.cases ?_ ?_ μ
        · simp [spacetimePoint4, basisVec4_apply, (Fin.succ_ne_zero i).symm]
        · intro j; simp [spacetimePoint4, e_i, basisVec4_apply, Fin.succ_inj]
      rw [hpt_t, hpt_0, hF a (q + s • e_i) hs t]
    refine (HasDerivAt.fun_sum fun c _ => ?_).congr_of_eventuallyEq hev
    have hd_0 : DifferentiableAt ℝ (F c) (spacetimePoint4 0 q) :=
      (hF_diff c).differentiableAt (hUW.mem_nhds hx0)
    have hlin : HasDerivAt (fun s : ℝ => spacetimePoint4 0 q + s • basisVec4 i.succ)
        (basisVec4 i.succ) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (basisVec4 i.succ)).const_add
        (spacetimePoint4 0 q)
    have hf0 : HasFDerivAt (F c) (fderiv ℝ (F c) (spacetimePoint4 0 q))
        (spacetimePoint4 0 q + (0 : ℝ) • basisVec4 i.succ) := by
      simpa using hd_0.hasFDerivAt
    have hc_d : HasDerivAt (fun s : ℝ => F c (spacetimePoint4 0 q + s • basisVec4 i.succ))
        (pderiv4 i.succ (F c) (spacetimePoint4 0 q)) 0 :=
      hf0.comp_hasDerivAt (0 : ℝ) hlin
    exact hc_d.const_mul (expMatFin C_mat t a c)

/-! ### 3b. `IsExpEquivariantFamily4` closure for IK tensors & 4D coupled geodesic Carleman extension -/

set_option backward.isDefEq.respectTransparency false

lemma lieBracket4_stationaryVec4_eq_pderiv4_zero (X : VecField4) (x : Vec4) (μ : Fin 4) :
    lieBracket4 stationaryVec4 X x μ = pderiv4 0 (fun y => X y μ) x := by
  unfold lieBracket4 stationaryVec4
  simp only [basisVec4_apply, pderiv4_const, mul_zero, sub_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Any `C¹` `m`-tuple of vector fields `Z : Fin m → VecField4` on `stationaryCylinder4 W`
satisfying `[T, Z a] = ∑_b C_mat a b • Z b` is `IsExpEquivariantFamily4 C_mat W` in every
coordinate component `μ : Fin 4`. -/
lemma isExpEquivariant_of_lieBracket_stationary4
    {m : ℕ} (C_mat : Matrix (Fin m) (Fin m) ℝ)
    {W : Set Vec3} (hW : IsOpen W) {Z : Fin m → VecField4}
    (hZ_diff : ∀ (a : Fin m) (μ : Fin 4),
      DifferentiableOn ℝ (fun x => Z a x μ) (stationaryCylinder4 W))
    (hZ_comm : ∀ (a : Fin m), ∀ x ∈ stationaryCylinder4 W, ∀ μ : Fin 4,
      lieBracket4 stationaryVec4 (Z a) x μ = ∑ b : Fin m, C_mat a b * Z b x μ)
    (μ : Fin 4) :
    IsExpEquivariantFamily4 C_mat W (fun a x => Z a x μ) := by
  have hUW : IsOpen (stationaryCylinder4 W) := isOpen_stationaryCylinder4 hW
  intro a q hq t
  let R_t : ℝ := |t| + 1
  have h0_mem : (0 : ℝ) ∈ Ioo (-R_t) R_t := by
    dsimp [R_t]; constructor <;> linarith [abs_nonneg t]
  have ht_mem : t ∈ Ioo (-R_t) R_t := by
    dsimp [R_t]; constructor <;> linarith [neg_abs_le t, le_abs_self t]
  let u : ℝ → Fin m → ℝ := fun τ b => Z b (spacetimePoint4 τ q) μ
  have hu_deriv : ∀ τ ∈ Ioo (-R_t) R_t, ∀ b : Fin m,
      HasDerivAt (fun s => u s b) (∑ c : Fin m, C_mat b c * u τ c) τ := by
    intro τ _ b
    have hxτ : spacetimePoint4 τ q ∈ stationaryCylinder4 W :=
      (mem_stationaryCylinder4_spacetimePoint4 W τ q).mpr hq
    have hd : DifferentiableAt ℝ (fun y => Z b y μ) (spacetimePoint4 τ q) :=
      (hZ_diff b μ).differentiableAt (hUW.mem_nhds hxτ)
    have hcurve : ∀ α : Fin 4,
        HasDerivAt (fun s => spacetimePoint4 s q α) (basisVec4 0 α) τ := by
      intro α; refine Fin.cases ?_ ?_ α
      · change HasDerivAt (fun s : ℝ => s) 1 τ; exact hasDerivAt_id τ
      · intro i; change HasDerivAt (fun _ : ℝ => q i) 0 τ; exact hasDerivAt_const τ (q i)
    have hc := hasDerivAt_comp_vec4_curve hd hcurve
    refine hc.congr_deriv ?_
    have hsum : (∑ α : Fin 4, basisVec4 0 α * pderiv4 α (fun y => Z b y μ) (spacetimePoint4 τ q)) =
        pderiv4 0 (fun y => Z b y μ) (spacetimePoint4 τ q) := by
      simp [basisVec4_apply]
    rw [hsum, ← lieBracket4_stationaryVec4_eq_pderiv4_zero, hZ_comm b _ hxτ μ]
  exact eq_expMatFin_mul_of_hasDerivAt_Ioo C_mat h0_mem hu_deriv t ht_mem a

/-- Spatial-time-shift propagation `F a x = ∑_c expMatFin C_mat (x 0 - t_s(spatialProj4 x)) a c * Y c (spatialProj4 x)`
is automatically `IsExpEquivariantFamily4 C_mat W F` and `C^∞` on `stationaryCylinder4 W`. -/
lemma isExpEquivariant_of_exp_sub_spatial4
    {m : ℕ} (C_mat : Matrix (Fin m) (Fin m) ℝ)
    (W : Set Vec3) (t_s : Vec3 → ℝ) (Y : Fin m → Vec3 → ℝ) :
    IsExpEquivariantFamily4 C_mat W
      (fun a x => ∑ c : Fin m,
        expMatFin C_mat (x 0 - t_s (spatialProj4 x)) a c * Y c (spatialProj4 x)) := by
  intro a q _ t
  dsimp only
  have ht0 : (spacetimePoint4 t q) 0 = t := rfl
  have h00 : (spacetimePoint4 0 q) 0 = 0 := rfl
  rw [ht0, h00, spatialProj4_spacetimePoint4, spatialProj4_spacetimePoint4, zero_sub]
  have hmat : expMatFin C_mat (t - t_s q) =
      expMatFin C_mat t * expMatFin C_mat (-t_s q) := by
    rw [sub_eq_add_neg, expMatFin_add]
  calc ∑ c : Fin m, expMatFin C_mat (t - t_s q) a c * Y c q
      = ∑ c : Fin m, (∑ b : Fin m, expMatFin C_mat t a b * expMatFin C_mat (-t_s q) b c) * Y c q :=
        Finset.sum_congr rfl fun c _ => by rw [hmat, Matrix.mul_apply]
    _ = ∑ b : Fin m, expMatFin C_mat t a b *
          (∑ c : Fin m, expMatFin C_mat (-t_s q) b c * Y c q) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring

lemma contDiffOn_of_exp_sub_spatial4
    {m : ℕ} (C_mat : Matrix (Fin m) (Fin m) ℝ)
    {W : Set Vec3} {t_s : Vec3 → ℝ} {Y : Fin m → Vec3 → ℝ}
    (ht_cd : ContDiffOn ℝ (⊤ : ℕ∞) t_s W)
    (hY_cd : ∀ c : Fin m, ContDiffOn ℝ (⊤ : ℕ∞) (Y c) W) (a : Fin m) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x : Vec4 => ∑ c : Fin m,
        expMatFin C_mat (x 0 - t_s (spatialProj4 x)) a c * Y c (spatialProj4 x))
      (stationaryCylinder4 W) := by
  have hsp_maps : MapsTo spatialProj4 (stationaryCylinder4 W) W := fun _ hx => hx
  have ht_arg : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x : Vec4 => x 0 - t_s (spatialProj4 x)) (stationaryCylinder4 W) :=
    (coordCLM4 0).contDiff.contDiffOn.sub (ht_cd.comp contDiff_spatialProj4.contDiffOn hsp_maps)
  refine ContDiffOn.sum fun c _ => ?_
  exact ((contDiff_expMatFin_entry C_mat a c).comp_contDiffOn ht_arg).mul
    ((hY_cd c).comp contDiff_spatialProj4.contDiffOn hsp_maps)

lemma time_indep_pderiv4
    {W : Set Vec3} (hW : IsOpen W) {h : Vec4 → ℝ}
    (hh_cd : ContDiffOn ℝ 1 h (stationaryCylinder4 W))
    (hh_eq : ∀ q ∈ W, ∀ s : ℝ, h (spacetimePoint4 s q) = h (spacetimePoint4 0 q))
    (α : Fin 4) :
    ∀ q ∈ W, ∀ t : ℝ,
      pderiv4 α h (spacetimePoint4 t q) = pderiv4 α h (spacetimePoint4 0 q) := by
  have hUW : IsOpen (stationaryCylinder4 W) := isOpen_stationaryCylinder4 hW
  refine fun q hq t => pderiv4_spacetimePoint4_eq_of_time_indep hW (fun r hr => ?_) hh_eq hq t α
  exact (hh_cd.differentiableOn one_ne_zero).differentiableAt
    (hUW.mem_nhds ((mem_stationaryCylinder4_spacetimePoint4 W 0 r).mpr hr))

lemma isExpEquivariant_lieDerivMetric4
    {m : ℕ} {C_mat : Matrix (Fin m) (Fin m) ℝ}
    {W_amb W : Set Vec3} (hW_amb : IsOpen W_amb) (hW : IsOpen W) (hW_sub : W ⊆ W_amb)
    {g : Sym2Field4} (hg : IsSmoothLorentzianMetric4 g (stationaryCylinder4 W_amb))
    (hT_kill : IsKillingField4 stationaryVec4 g (stationaryCylinder4 W_amb))
    {Z_ext : Fin m → VecField4}
    (hZ_cd : ∀ (a : Fin m) (μ : Fin 4),
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => Z_ext a x μ) (stationaryCylinder4 W))
    (hZ_eqv : ∀ μ : Fin 4, IsExpEquivariantFamily4 C_mat W (fun a x => Z_ext a x μ))
    (p q : Fin 4) :
    IsExpEquivariantFamily4 C_mat W (fun a x => lieDerivMetric4 (Z_ext a) g x p q) := by
  obtain ⟨hg_time, _, _, _⟩ := stationary_metric_jets_time_indep hW_amb hg hT_kill
  have hU_sub : stationaryCylinder4 W ⊆ stationaryCylinder4 W_amb :=
    stationaryCylinder4_mono hW_sub
  have hg_entry : ∀ u v : Fin 4, ∀ r ∈ W, ∀ t : ℝ,
      g (spacetimePoint4 t r) u v = g (spacetimePoint4 0 r) u v :=
    fun u v r hr t => congr_fun (congr_fun (hg_time r (hW_sub hr) t) u) v
  have hdg_time : ∀ ρ u v : Fin 4, ∀ r ∈ W, ∀ t : ℝ,
      pderiv4 ρ (fun y => g y u v) (spacetimePoint4 t r) =
        pderiv4 ρ (fun y => g y u v) (spacetimePoint4 0 r) :=
    fun ρ u v => time_indep_pderiv4 hW (((hg.smooth u v).mono hU_sub).of_le (by simp))
      (hg_entry u v) ρ
  have hdZ_eqv : ∀ u ρ : Fin 4,
      IsExpEquivariantFamily4 C_mat W (fun a x => pderiv4 u (fun y => Z_ext a y ρ) x) :=
    fun u ρ => (hZ_eqv ρ).pderiv4_all hW (fun a => (hZ_cd a ρ).differentiableOn (by simp)) u
  have h1 : IsExpEquivariantFamily4 C_mat W
      (fun a x => ∑ ρ : Fin 4, pderiv4 ρ (fun y => g y p q) x * Z_ext a x ρ) :=
    IsExpEquivariantFamily4.finset_sum Finset.univ fun ρ _ =>
      (hZ_eqv ρ).mul_time_indep (hdg_time ρ p q)
  have h2 : IsExpEquivariantFamily4 C_mat W
      (fun a x => ∑ ρ : Fin 4, g x ρ q * pderiv4 p (fun y => Z_ext a y ρ) x) :=
    IsExpEquivariantFamily4.finset_sum Finset.univ fun ρ _ =>
      (hdZ_eqv p ρ).mul_time_indep (hg_entry ρ q)
  have h3 : IsExpEquivariantFamily4 C_mat W
      (fun a x => ∑ ρ : Fin 4, g x p ρ * pderiv4 q (fun y => Z_ext a y ρ) x) :=
    IsExpEquivariantFamily4.finset_sum Finset.univ fun ρ _ =>
      (hdZ_eqv q ρ).mul_time_indep (hg_entry p ρ)
  intro a r hr t
  have heq : ∀ b : Fin m, ∀ x : Vec4,
      lieDerivMetric4 (Z_ext b) g x p q =
        (∑ ρ : Fin 4, pderiv4 ρ (fun y => g y p q) x * Z_ext b x ρ) +
        (∑ ρ : Fin 4, g x ρ q * pderiv4 p (fun y => Z_ext b y ρ) x) +
        (∑ ρ : Fin 4, g x p ρ * pderiv4 q (fun y => Z_ext b y ρ) x) := by
    intro b x; unfold lieDerivMetric4
    congr 2; exact Finset.sum_congr rfl fun ρ _ => mul_comm _ _
  simp_rw [heq]
  exact ((h1.add h2).add h3) a r hr t

lemma isExpEquivariant_covDeriv04
    {m k : ℕ} {C_mat : Matrix (Fin m) (Fin m) ℝ}
    {W_amb W : Set Vec3} (hW_amb : IsOpen W_amb) (hW : IsOpen W) (hW_sub : W ⊆ W_amb)
    {g : Sym2Field4} (hg : IsSmoothLorentzianMetric4 g (stationaryCylinder4 W_amb))
    (hT_kill : IsKillingField4 stationaryVec4 g (stationaryCylinder4 W_amb))
    {V : Fin m → Tensor04 k}
    (hV_diff : ∀ (a : Fin m) (α : Fin k → Fin 4),
      DifferentiableOn ℝ (fun x => V a x α) (stationaryCylinder4 W))
    (hV_eqv : ∀ α : Fin k → Fin 4, IsExpEquivariantFamily4 C_mat W (fun a x => V a x α))
    (idx : Fin (k + 1) → Fin 4) :
    IsExpEquivariantFamily4 C_mat W (fun a x => covDeriv04 g k (V a) x idx) := by
  obtain ⟨_, _, hchris_time, _⟩ := stationary_metric_jets_time_indep hW_amb hg hT_kill
  unfold covDeriv04
  dsimp only
  refine ((hV_eqv (fun j => idx j.succ)).pderiv4_all hW
    (fun a => hV_diff a (fun j => idx j.succ)) (idx 0)).sub ?_
  refine IsExpEquivariantFamily4.finset_sum Finset.univ fun j _ =>
    IsExpEquivariantFamily4.finset_sum Finset.univ fun τ _ => ?_
  exact (hV_eqv (Function.update (fun i => idx i.succ) j τ)).mul_time_indep
    (fun r hr t => hchris_time r (hW_sub hr) t τ (idx 0) (idx j.succ))

lemma isExpEquivariant_ikWave_and_ikTrans
    {m : ℕ} {C_mat : Matrix (Fin m) (Fin m) ℝ}
    {W_amb W : Set Vec3} (hW_amb : IsOpen W_amb) (hW : IsOpen W) (hW_sub : W ⊆ W_amb)
    {g : Sym2Field4} (hg : IsSmoothLorentzianMetric4 g (stationaryCylinder4 W_amb))
    (hT_kill : IsKillingField4 stationaryVec4 g (stationaryCylinder4 W_amb))
    {L : VecField4}
    (hL_cd : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => L x μ) (stationaryCylinder4 W))
    (hL_time : ∀ r ∈ W, ∀ t : ℝ, L (spacetimePoint4 t r) = L (spacetimePoint4 0 r))
    {Z_ext : Fin m → VecField4} {ω_skew : Fin m → Sym2Field4}
    (hZ_cd : ∀ (a : Fin m) (μ : Fin 4),
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => Z_ext a x μ) (stationaryCylinder4 W))
    (hω_cd : ∀ (a : Fin m) (α β : Fin 4),
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => ω_skew a x α β) (stationaryCylinder4 W))
    (hZ_eqv : ∀ μ : Fin 4, IsExpEquivariantFamily4 C_mat W (fun a x => Z_ext a x μ))
    (hω_eqv : ∀ α β : Fin 4, IsExpEquivariantFamily4 C_mat W (fun a x => ω_skew a x α β)) :
    (∀ i : ikWaveIdx4,
      IsExpEquivariantFamily4 C_mat W
        (fun a x => ikWaveField4 g (Z_ext a) (ω_skew a) i x)) ∧
    (∀ j : ikTransIdx4,
      IsExpEquivariantFamily4 C_mat W
        (fun a x => ikTransField4 g L (Z_ext a) (ω_skew a) j x)) := by
  have hU : IsOpen (stationaryCylinder4 W) := isOpen_stationaryCylinder4 hW
  have hU_sub : stationaryCylinder4 W ⊆ stationaryCylinder4 W_amb :=
    stationaryCylinder4_mono hW_sub
  have hg_loc : IsSmoothLorentzianMetric4 g (stationaryCylinder4 W) :=
    ⟨hU, fun u v => (hg.smooth u v).mono hU_sub, fun x hx => hg.lorentzian x (hU_sub hx)⟩
  have hdet_loc : ∀ x ∈ stationaryCylinder4 W, (g x).det ≠ 0 :=
    fun x hx => ne_of_lt (hg_loc.lorentzian x hx).det_neg
  obtain ⟨_, hginv_time, _, hriem_time⟩ := stationary_metric_jets_time_indep hW_amb hg hT_kill
  have hπ_cd : ∀ (a : Fin m) (p q : Fin 4),
      ContDiffOn ℝ (⊤ : ℕ∞) (fun y => lieDerivMetric4 (Z_ext a) g y p q) (stationaryCylinder4 W) := by
    intro a p q; unfold lieDerivMetric4
    exact ((ContDiffOn.sum fun ρ _ => (hZ_cd a ρ).mul
      (contDiffOn_pderiv4_top ρ hU (hg_loc.smooth p q))).add
      (ContDiffOn.sum fun ρ _ => (hg_loc.smooth ρ q).mul
        (contDiffOn_pderiv4_top p hU (hZ_cd a ρ)))).add
      (ContDiffOn.sum fun ρ _ => (hg_loc.smooth p ρ).mul
        (contDiffOn_pderiv4_top q hU (hZ_cd a ρ)))
  have hπ_eqv : ∀ p q : Fin 4,
      IsExpEquivariantFamily4 C_mat W (fun a x => lieDerivMetric4 (Z_ext a) g x p q) :=
    fun p q => isExpEquivariant_lieDerivMetric4 hW_amb hW hW_sub hg hT_kill hZ_cd hZ_eqv p q
  have hB_cd : ∀ (a : Fin m) (γ : Fin 2 → Fin 4),
      ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ikB4 g (Z_ext a) (ω_skew a) y γ) (stationaryCylinder4 W) :=
    fun a γ => contDiffOn_const.mul ((hπ_cd a (γ 0) (γ 1)).add (hω_cd a (γ 0) (γ 1)))
  have hB_eqv : ∀ γ : Fin 2 → Fin 4,
      IsExpEquivariantFamily4 C_mat W (fun a x => ikB4 g (Z_ext a) (ω_skew a) x γ) := by
    intro γ; unfold ikB4
    exact ((hπ_eqv (γ 0) (γ 1)).add (hω_eqv (γ 0) (γ 1))).mul_time_indep fun _ _ _ => rfl
  have hBdot_cd : ∀ (a : Fin m) (γ : Fin 2 → Fin 4),
      ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ikBdot4 g L (Z_ext a) (ω_skew a) y γ)
        (stationaryCylinder4 W) := by
    intro a γ; unfold ikBdot4
    have hDB := contDiffOn_covDeriv04 hU hg_loc.smooth hdet_loc (hB_cd a)
    exact ContDiffOn.sum fun ρ _ => (hL_cd ρ).mul (hDB _)
  have hBdot_eqv : ∀ γ : Fin 2 → Fin 4,
      IsExpEquivariantFamily4 C_mat W (fun a x => ikBdot4 g L (Z_ext a) (ω_skew a) x γ) := by
    intro γ; unfold ikBdot4
    refine IsExpEquivariantFamily4.finset_sum Finset.univ fun ρ _ => ?_
    have hDB_eqv := isExpEquivariant_covDeriv04 hW_amb hW hW_sub hg hT_kill
      (fun a δ => (hB_cd a δ).differentiableOn (by simp)) hB_eqv (Fin.cons ρ γ)
    exact hDB_eqv.mul_time_indep fun r hr t => congr_fun (hL_time r hr t) ρ
  have hP_cd : ∀ (a : Fin m) (γ : Fin 3 → Fin 4),
      ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ikP4 g (Z_ext a) (ω_skew a) y γ)
        (stationaryCylinder4 W) := by
    intro a γ; unfold ikP4
    have hDπ := contDiffOn_covDeriv04 hU hg_loc.smooth hdet_loc (k := 2)
      (fun δ => hπ_cd a (δ 0) (δ 1))
    have hDω := contDiffOn_covDeriv04 hU hg_loc.smooth hdet_loc (k := 2)
      (fun δ => hω_cd a (δ 0) (δ 1))
    exact ((hDπ _).sub (hDπ _)).sub (hDω _)
  have hP_eqv : ∀ γ : Fin 3 → Fin 4,
      IsExpEquivariantFamily4 C_mat W (fun a x => ikP4 g (Z_ext a) (ω_skew a) x γ) := by
    intro γ; unfold ikP4
    have hDπ_eqv := fun idx => isExpEquivariant_covDeriv04 hW_amb hW hW_sub hg hT_kill
      (k := 2) (V := fun a y δ => ikPi4 g (Z_ext a) y δ)
      (fun a δ => (hπ_cd a (δ 0) (δ 1)).differentiableOn (by simp))
      (fun δ => hπ_eqv (δ 0) (δ 1)) idx
    have hDω_eqv := fun idx => isExpEquivariant_covDeriv04 hW_amb hW hW_sub hg hT_kill
      (k := 2) (V := fun a y δ => ω_skew a y (δ 0) (δ 1))
      (fun a δ => (hω_cd a (δ 0) (δ 1)).differentiableOn (by simp))
      (fun δ => hω_eqv (δ 0) (δ 1)) idx
    exact ((hDπ_eqv _).sub (hDπ_eqv _)).sub (hDω_eqv _)
  have hW_eqv : ∀ γ : Fin 4 → Fin 4,
      IsExpEquivariantFamily4 C_mat W (fun a x => ikW4 g (Z_ext a) (ω_skew a) x γ) := by
    intro γ; unfold ikW4 boxProdR4
    have hRl_cd := fun u v w z => contDiffOn_riemannLow4 hU hg_loc.smooth hdet_loc u v w z
    have hR_time : ∀ δ : Fin 4 → Fin 4, ∀ r ∈ W, ∀ t : ℝ,
        riemannTensor04 g (spacetimePoint4 t r) δ = riemannTensor04 g (spacetimePoint4 0 r) δ :=
      fun δ r hr t => hriem_time r (hW_sub hr) t (δ 0) (δ 1) (δ 2) (δ 3)
    have hdR_time : ∀ σ : Fin 4, ∀ r ∈ W, ∀ t : ℝ,
        pderiv4 σ (fun y => riemannTensor04 g y γ) (spacetimePoint4 t r) =
          pderiv4 σ (fun y => riemannTensor04 g y γ) (spacetimePoint4 0 r) :=
      fun σ => time_indep_pderiv4 hW ((hRl_cd (γ 0) (γ 1) (γ 2) (γ 3)).of_le (by simp))
        (hR_time γ) σ
    have hdZ_eqv : ∀ u ρ : Fin 4,
        IsExpEquivariantFamily4 C_mat W (fun a x => pderiv4 u (fun y => Z_ext a y ρ) x) :=
      fun u ρ => (hZ_eqv ρ).pderiv4_all hW (fun a => (hZ_cd a ρ).differentiableOn (by simp)) u
    have hLR1 : IsExpEquivariantFamily4 C_mat W
        (fun a x => ∑ σ : Fin 4, pderiv4 σ (fun y => riemannTensor04 g y γ) x * Z_ext a x σ) :=
      IsExpEquivariantFamily4.finset_sum Finset.univ fun σ _ =>
        (hZ_eqv σ).mul_time_indep (hdR_time σ)
    have hLR2 : IsExpEquivariantFamily4 C_mat W
        (fun a x => ∑ j : Fin 4, ∑ ρ : Fin 4,
          riemannTensor04 g x (Function.update γ j ρ) *
            pderiv4 (γ j) (fun y => Z_ext a y ρ) x) :=
      IsExpEquivariantFamily4.finset_sum Finset.univ fun j _ =>
        IsExpEquivariantFamily4.finset_sum Finset.univ fun ρ _ =>
          (hdZ_eqv (γ j) ρ).mul_time_indep (hR_time (Function.update γ j ρ))
    have hLR_eqv : IsExpEquivariantFamily4 C_mat W
        (fun a x => lieDeriv04 (Z_ext a) 4 (riemannTensor04 g) x γ) := by
      intro a r hr t
      have heq : ∀ b : Fin m, ∀ x : Vec4,
          lieDeriv04 (Z_ext b) 4 (riemannTensor04 g) x γ =
            (∑ σ : Fin 4, pderiv4 σ (fun y => riemannTensor04 g y γ) x * Z_ext b x σ) +
            (∑ j : Fin 4, ∑ ρ : Fin 4,
              riemannTensor04 g x (Function.update γ j ρ) *
                pderiv4 (γ j) (fun y => Z_ext b y ρ) x) := by
        intro b x; unfold lieDeriv04
        congr 1
        · exact Finset.sum_congr rfl fun σ _ => mul_comm _ _
        · exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun ρ _ => mul_comm _ _
      simp_rw [heq]
      exact (hLR1.add hLR2) a r hr t
    refine hLR_eqv.sub (IsExpEquivariantFamily4.finset_sum Finset.univ fun σ _ =>
      IsExpEquivariantFamily4.finset_sum Finset.univ fun τ _ => ?_)
    have hgi_t : ∀ r ∈ W, ∀ t : ℝ,
        (g (spacetimePoint4 t r))⁻¹ σ τ = (g (spacetimePoint4 0 r))⁻¹ σ τ :=
      fun r hr t => congr_fun (congr_fun (hginv_time r (hW_sub hr) t) σ) τ
    have hRl_t : ∀ u v w z : Fin 4, ∀ r ∈ W, ∀ t : ℝ,
        riemannLow4 g (spacetimePoint4 t r) u v w z =
          riemannLow4 g (spacetimePoint4 0 r) u v w z :=
      fun u v w z r hr t => hriem_time r (hW_sub hr) t u v w z
    have hB_mul : ∀ (idx2 : Fin 2 → Fin 4) (u v w z : Fin 4),
        IsExpEquivariantFamily4 C_mat W
          (fun a x => ikB4 g (Z_ext a) (ω_skew a) x idx2 * riemannLow4 g x u v w z) := by
      intro idx2 u v w z a r hr t
      have hm := (hB_eqv idx2).mul_time_indep (ϕ := fun y => riemannLow4 g y u v w z)
        (hRl_t u v w z) a r hr t
      dsimp only at hm ⊢
      simp_rw [mul_comm (ikB4 g _ _ _ idx2) (riemannLow4 g _ u v w z)]
      exact hm
    exact ((((hB_mul _ _ _ _ _).add (hB_mul _ _ _ _ _)).add
      (hB_mul _ _ _ _ _)).add (hB_mul _ _ _ _ _)).mul_time_indep hgi_t
  have hbase_cd : ∀ (a : Fin m) (b : ikBaseTransIdx4),
      ContDiffOn ℝ (⊤ : ℕ∞) (ikBaseTransField4 g L (Z_ext a) (ω_skew a) b)
        (stationaryCylinder4 W) := by
    intro a b; rcases b with ⟨u, v⟩ | ⟨⟨u, v⟩ | ⟨u, v, w⟩⟩
    · exact hB_cd a ![u, v]
    · exact hBdot_cd a ![u, v]
    · exact hP_cd a ![u, v, w]
  have hbase_eqv : ∀ b : ikBaseTransIdx4,
      IsExpEquivariantFamily4 C_mat W
        (fun a x => ikBaseTransField4 g L (Z_ext a) (ω_skew a) b x) := by
    intro b; rcases b with ⟨u, v⟩ | ⟨⟨u, v⟩ | ⟨u, v, w⟩⟩
    · exact hB_eqv ![u, v]
    · exact hBdot_eqv ![u, v]
    · exact hP_eqv ![u, v, w]
  refine ⟨fun i => hW_eqv ![i.1, i.2.1, i.2.2.1, i.2.2.2], fun ⟨b, o⟩ => ?_⟩
  cases o with
  | none => exact hbase_eqv b
  | some μ =>
    exact (hbase_eqv b).pderiv4_all hW (fun a => (hbase_cd a b).differentiableOn (by simp)) μ

/-- General 4D tensorial proof of Ionescu–Klainerman Lemma 2.6 orthogonality `(2.8)`
(`∑_β L^β (ℒ_{Z_ext} g)_{αβ} = 0`) requiring **no** time-independence of `Z_ext` when
`htransport_zero` integrates along full 4D geodesics of `L`. -/
lemma ik_orthogonality_of_general_transport4
    {W_amb V_f W_neg W_loc : Set Vec3}
    (_hW_amb : IsOpen W_amb) (hV_f : IsOpen V_f) (hW_loc : IsOpen W_loc)
    (hV_f_sub : V_f ⊆ W_amb) (hW_loc_sub : W_loc ⊆ V_f)
    {g : Sym2Field4}
    (hg : IsSmoothLorentzianMetric4 g (stationaryCylinder4 W_amb))
    {q₀ : Vec3} {f : Vec4 → ℝ}
    (hf_cd : ContDiffOn ℝ (⊤ : ℕ∞) f (stationaryCylinder4 V_f))
    (hf_stat : ∀ x ∈ stationaryCylinder4 V_f, dirDeriv4 f x (stationaryVec4 x) = 0)
    (hsub_neg : ∀ q ∈ V_f, f (spacetimePoint4 0 q) < f (spacetimePoint4 0 q₀) → q ∈ W_neg)
    {Z_neg L Z_ext : VecField4}
    (hZ_kill : IsKillingField4 Z_neg g (stationaryCylinder4 W_neg))
    (hL_cd : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => L x μ) (stationaryCylinder4 W_loc))
    (hZ_cd : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => Z_ext x μ) (stationaryCylinder4 W_loc))
    (hL_geod : ∀ x ∈ stationaryCylinder4 W_loc, covDerivVec4 g L L x = 0)
    (hZ_agree : ∀ x ∈ stationaryCylinder4 W_loc,
      f x < f (spacetimePoint4 0 q₀) → Z_ext x = Z_neg x)
    (hZ_jacobi : ∀ x ∈ stationaryCylinder4 W_loc, ∀ μ : Fin 4,
      ∑ α : Fin 4, ∑ β : Fin 4, L x α * L x β * covDeriv2Covec4 g Z_ext x α β μ =
        ∑ α : Fin 4, ∑ β : Fin 4, ∑ ρ : Fin 4,
          L x α * L x β * riemannLow4 g x μ β α ρ * Z_ext x ρ)
    (htransport_zero : ∀ (N : ℕ) (u : Fin N → Vec4 → ℝ) (A : Vec4 → Fin N → Fin N → ℝ),
      (∀ i : Fin N, DifferentiableOn ℝ (u i) (stationaryCylinder4 W_loc)) →
      (∀ i j : Fin N, ContinuousOn (fun x => A x i j) (stationaryCylinder4 W_loc)) →
      (∀ x ∈ stationaryCylinder4 W_loc,
        f x < f (spacetimePoint4 0 q₀) → ∀ i : Fin N, u i x = 0) →
      (∀ x ∈ stationaryCylinder4 W_loc, ∀ i : Fin N,
        dirDeriv4 (u i) x (L x) = ∑ j : Fin N, A x i j * u j x) →
      ∀ x ∈ stationaryCylinder4 W_loc, ∀ i : Fin N, u i x = 0) :
    ∀ x ∈ stationaryCylinder4 W_loc, ∀ α : Fin 4,
      ∑ β : Fin 4, L x β * lieDerivMetric4 Z_ext g x α β = 0 := by
  let p₀ : Vec4 := spacetimePoint4 0 q₀
  let U_loc : Set Vec4 := stationaryCylinder4 W_loc
  have hU_loc : IsOpen U_loc := isOpen_stationaryCylinder4 hW_loc
  have hU_sub_amb : U_loc ⊆ stationaryCylinder4 W_amb :=
    stationaryCylinder4_mono (hW_loc_sub.trans hV_f_sub)
  have hg_loc : IsSmoothLorentzianMetric4 g U_loc :=
    ⟨hU_loc, fun μ ν => (hg.smooth μ ν).mono hU_sub_amb,
     fun x hx => hg.lorentzian x (hU_sub_amb hx)⟩
  have hdet_loc : ∀ x ∈ U_loc, (g x).det ≠ 0 :=
    fun x hx => ne_of_lt (hg_loc.lorentzian x hx).det_neg
  have hf_time : ∀ q ∈ V_f, ∀ t : ℝ, f (spacetimePoint4 t q) = f (spacetimePoint4 0 q) :=
    fun q hq t => scalar_spacetimePoint4_eq_of_stationary hV_f (hf_cd.of_le (by simp)) hf_stat hq t
  have hπ_sub_zero : ∀ x ∈ U_loc, f x < f p₀ → ∀ a b : Fin 4,
      lieDerivMetric4 Z_ext g x a b = 0 := by
    intro x hx hfx a b
    have hf_cont : ContinuousOn f U_loc :=
      hf_cd.continuousOn.mono (stationaryCylinder4_mono hW_loc_sub)
    have hU_sub_open : IsOpen {y ∈ U_loc | f y < f p₀} :=
      hf_cont.isOpen_inter_preimage hU_loc isOpen_Iio
    have hevZ : ∀ ρ : Fin 4, (fun z => Z_ext z ρ) =ᶠ[𝓝 x] (fun z => Z_neg z ρ) := by
      intro ρ
      filter_upwards [hU_sub_open.mem_nhds ⟨hx, hfx⟩] with z hz
      exact congr_fun (hZ_agree z hz.1 hz.2) ρ
    have hx_neg : x ∈ stationaryCylinder4 W_neg := by
      have hq_Vf : spatialProj4 x ∈ V_f := hW_loc_sub hx
      have hf0 : f (spacetimePoint4 0 (spatialProj4 x)) < f p₀ := by
        rw [← hf_time (spatialProj4 x) hq_Vf (x 0), spacetimePoint4_eta]; exact hfx
      exact hsub_neg (spatialProj4 x) hq_Vf hf0
    unfold lieDerivMetric4
    simp_rw [pderiv4_eq_of_eventuallyEq (hevZ _) _, hZ_agree x hx hfx]
    exact hZ_kill.killing x hx_neg a b
  let Z_cov : Tensor04 1 := fun y idx => covectorLower4 g Z_ext y (idx 0)
  have hZ_cov_cd : ∀ γ : Fin 1 → Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => Z_cov y γ) U_loc :=
    fun γ => ContDiffOn.sum fun μ _ => (hg_loc.smooth (γ 0) μ).mul (hZ_cd μ)
  have hDZ_cd : ∀ γ : Fin 2 → Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun y => covDeriv04 g 1 Z_cov y γ) U_loc :=
    contDiffOn_covDeriv04 hU_loc hg_loc.smooth hdet_loc hZ_cov_cd
  have hDZ_eq : ∀ y : Vec4, ∀ a b : Fin 4,
      covDeriv04 g 1 Z_cov y ![a, b] = covDerivCovec4 g Z_ext y a b := by
    intro y a b
    have hc : (![a, b] : Fin 2 → Fin 4) = Fin.cons a ![b] := by ext i; fin_cases i <;> rfl
    rw [hc, covDeriv04_cons, Fin.sum_univ_one]
    have hu : ∀ τ : Fin 4, Function.update (![b] : Fin 1 → Fin 4) 0 τ = ![τ] := by
      intro τ; ext i; fin_cases i; simp
    simp_rw [Matrix.cons_val_zero, hu]; rfl
  have hDDZ_eq : ∀ y : Vec4, ∀ u a b : Fin 4,
      covDeriv04 g 2 (covDeriv04 g 1 Z_cov) y ![u, a, b] = covDeriv2Covec4 g Z_ext y u a b := by
    intro y u a b
    have hc : (![u, a, b] : Fin 3 → Fin 4) = Fin.cons u ![a, b] := by ext i; fin_cases i <;> rfl
    rw [hc, covDeriv04_cons, Fin.sum_univ_two]
    have hu0 : ∀ τ : Fin 4, Function.update (![a, b] : Fin 2 → Fin 4) 0 τ = ![τ, b] := by
      intro τ; ext i; fin_cases i <;> simp
    have hu1 : ∀ τ : Fin 4, Function.update (![a, b] : Fin 2 → Fin 4) 1 τ = ![a, τ] := by
      intro τ; ext i; fin_cases i <;> simp
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    simp_rw [hu0, hu1, hDZ_eq, ← Finset.sum_add_distrib]; rfl
  have hπ_eq_DZ : ∀ y ∈ U_loc, ∀ a b : Fin 4,
      lieDerivMetric4 Z_ext g y a b =
        covDeriv04 g 1 Z_cov y ![a, b] + covDeriv04 g 1 Z_cov y ![b, a] := by
    intro y hy a b
    rw [hDZ_eq, hDZ_eq]
    exact (covDerivCovec4_add_swap_eq_lieDerivMetric4 hg_loc
      (fun μ => (hZ_cd μ).of_le (by simp)) hy a b).symm
  let w_cov : Tensor04 1 := fun y idx => ∑ β : Fin 4, L y β * covDeriv04 g 1 Z_cov y ![idx 0, β]
  have hw_cov_cd : ∀ γ : Fin 1 → Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => w_cov y γ) U_loc :=
    fun γ => ContDiffOn.sum fun β _ => (hL_cd β).mul (hDZ_cd ![γ 0, β])
  let V_scal : Vec4 → ℝ := fun y => ∑ α : Fin 4, L y α * w_cov y ![α]
  have hV_scal_eq : ∀ y : Vec4,
      V_scal y = ∑ α : Fin 4, ∑ β : Fin 4, L y α * L y β * covDerivCovec4 g Z_ext y α β := by
    intro y; dsimp [V_scal, w_cov]; simp_rw [hDZ_eq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
  have hV_scal_cd : ContDiffOn ℝ (⊤ : ℕ∞) V_scal U_loc :=
    ContDiffOn.sum fun α _ => (hL_cd α).mul (hw_cov_cd ![α])
  have hV_scal_sub : ∀ x ∈ U_loc, f x < f p₀ → V_scal x = 0 := by
    intro x hx hfx
    have h2 : 2 * V_scal x =
        ∑ α : Fin 4, ∑ β : Fin 4, L x α * L x β * lieDerivMetric4 Z_ext g x α β := by
      simp_rw [hπ_eq_DZ x hx, hDZ_eq]; rw [hV_scal_eq]; simp only [Fin.sum_univ_four]; ring
    have hsum0 : ∑ α : Fin 4, ∑ β : Fin 4, L x α * L x β * lieDerivMetric4 Z_ext g x α β = 0 :=
      Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun β _ => by
        rw [hπ_sub_zero x hx hfx α β, mul_zero]
    linarith
  have hV_scal_ode : ∀ x ∈ U_loc, dirDeriv4 V_scal x (L x) = 0 := by
    intro x hx
    have h1 := dirDeriv4_contract_vec_tensor1 hg_loc
      (fun μ => (hL_cd μ).of_le (by simp))
      (fun γ => (hw_cov_cd γ).of_le (by simp)) hx
    change dirDeriv4 V_scal x (L x) = _ at h1
    rw [h1]
    have hgeod0 : ∑ β : Fin 4, covDerivVec4 g L L x β * w_cov x ![β] = 0 :=
      Finset.sum_eq_zero fun β _ => by simp [congr_fun (hL_geod x hx) β]
    rw [hgeod0, zero_add]
    have h2 : (∑ μ : Fin 4, ∑ α : Fin 4, L x μ * L x α * covDeriv04 g 1 w_cov x ![μ, α]) =
        ∑ α : Fin 4, L x α *
          ((∑ β : Fin 4, covDerivVec4 g L L x β * covDeriv04 g 1 Z_cov x ![α, β]) +
           (∑ μ : Fin 4, ∑ β : Fin 4,
              L x μ * L x β * covDeriv04 g 2 (covDeriv04 g 1 Z_cov) x ![μ, α, β])) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => ?_
      have hα := dirDeriv4_contract_vec_tensor2 hg_loc
        (fun μ => (hL_cd μ).of_le (by simp))
        (fun γ => (hDZ_cd γ).of_le (by simp)) hx α
      have hcov_w : (∑ μ : Fin 4, L x μ * covDeriv04 g 1 w_cov x ![μ, α]) =
          dirDeriv4 (fun y => ∑ β : Fin 4, L y β * covDeriv04 g 1 Z_cov y ![α, β]) x (L x) -
            ∑ τ : Fin 4, (∑ μ : Fin 4, L x μ * christoffel4 g x τ μ α) *
              (∑ β : Fin 4, L x β * covDeriv04 g 1 Z_cov x ![τ, β]) := by
        unfold dirDeriv4
        have hcw : ∀ μ : Fin 4, covDeriv04 g 1 w_cov x ![μ, α] =
            pderiv4 μ (fun y => ∑ β : Fin 4, L y β * covDeriv04 g 1 Z_cov y ![α, β]) x -
              ∑ τ : Fin 4, christoffel4 g x τ μ α *
                (∑ β : Fin 4, L x β * covDeriv04 g 1 Z_cov x ![τ, β]) := by
          intro μ
          have hc : (![μ, α] : Fin 2 → Fin 4) = Fin.cons μ ![α] := by ext i; fin_cases i <;> rfl
          rw [hc, covDeriv04_cons, Fin.sum_univ_one]
          have hu : ∀ τ : Fin 4, Function.update (![α] : Fin 1 → Fin 4) 0 τ = ![τ] := by
            intro τ; ext i; fin_cases i; simp
          simp_rw [Matrix.cons_val_zero, hu]; rfl
        simp_rw [hcw]; simp only [Fin.sum_univ_four]; ring
      have hmul : (∑ μ : Fin 4, L x μ * L x α * covDeriv04 g 1 w_cov x ![μ, α]) =
          L x α * ∑ μ : Fin 4, L x μ * covDeriv04 g 1 w_cov x ![μ, α] := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun μ _ => by ring
      rw [hmul, hcov_w, hα]
    rw [h2]
    have hgeod2 : ∀ α : Fin 4,
        ∑ β : Fin 4, covDerivVec4 g L L x β * covDeriv04 g 1 Z_cov x ![α, β] = 0 :=
      fun α => Finset.sum_eq_zero fun β _ => by simp [congr_fun (hL_geod x hx) β]
    simp_rw [hgeod2, zero_add, hDDZ_eq]
    have hswap : (∑ α : Fin 4, L x α *
        ∑ μ : Fin 4, ∑ β : Fin 4, L x μ * L x β * covDeriv2Covec4 g Z_ext x μ α β) =
        ∑ β : Fin 4, L x β *
          ∑ μ : Fin 4, ∑ α : Fin 4, L x μ * L x α * covDeriv2Covec4 g Z_ext x μ α β := by
      simp only [Fin.sum_univ_four]; ring
    rw [hswap]
    simp_rw [hZ_jacobi x hx]
    have hpull : (∑ β : Fin 4, L x β * ∑ μ : Fin 4, ∑ α : Fin 4, ∑ ρ : Fin 4,
        L x μ * L x α * riemannLow4 g x β α μ ρ * Z_ext x ρ) =
        ∑ β : Fin 4, ∑ α : Fin 4, ∑ μ : Fin 4, ∑ ρ : Fin 4,
          L x β * L x μ * L x α * riemannLow4 g x β α μ ρ * Z_ext x ρ := by
      refine Finset.sum_congr rfl fun β _ => ?_
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun μ _ =>
        Finset.sum_congr rfl fun ρ _ => by ring
    rw [hpull]
    have hsw : (∑ β : Fin 4, ∑ α : Fin 4, ∑ μ : Fin 4, ∑ ρ : Fin 4,
        L x β * L x μ * L x α * riemannLow4 g x β α μ ρ * Z_ext x ρ) =
        -(∑ β : Fin 4, ∑ α : Fin 4, ∑ μ : Fin 4, ∑ ρ : Fin 4,
          L x β * L x μ * L x α * riemannLow4 g x β α μ ρ * Z_ext x ρ) := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [riemannLow4_skew12 hg_loc hx β α μ ρ]; ring
    linarith
  have h11 : ∀ x ∈ U_loc,
      ∑ α : Fin 4, ∑ β : Fin 4, L x α * L x β * covDerivCovec4 g Z_ext x α β = 0 := by
    intro x hx; rw [← hV_scal_eq]
    exact htransport_zero 1 (fun _ => V_scal) (fun _ _ _ => 0)
      (fun _ => hV_scal_cd.differentiableOn (by simp))
      (fun _ _ => continuousOn_const)
      (fun y hy hfy _ => hV_scal_sub y hy hfy)
      (fun y hy _ => by simp [hV_scal_ode y hy])
      x hx 0
  let π_T : Tensor04 2 := fun y idx => lieDerivMetric4 Z_ext g y (idx 0) (idx 1)
  have hπ_T_cd : ∀ γ : Fin 2 → Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => π_T y γ) U_loc := by
    intro γ
    refine ((hDZ_cd ![γ 0, γ 1]).add (hDZ_cd ![γ 1, γ 0])).congr fun y hy => ?_
    exact hπ_eq_DZ y hy (γ 0) (γ 1)
  let v_vec : Fin 4 → Vec4 → ℝ := fun α y => ∑ β : Fin 4, L y β * π_T y ![α, β]
  have hv_cd : ∀ α : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (v_vec α) U_loc := fun α =>
    ContDiffOn.sum fun β _ => (hL_cd β).mul (hπ_T_cd ![α, β])
  let A_v : Vec4 → Fin 4 → Fin 4 → ℝ := fun x α τ =>
    (∑ μ : Fin 4, L x μ * christoffel4 g x τ μ α) - covDerivVecSlot4 g L x τ α
  have hA_v_cont : ∀ α τ : Fin 4, ContinuousOn (fun x => A_v x α τ) U_loc := by
    intro α τ; dsimp [A_v]; unfold covDerivVecSlot4
    refine ContDiffOn.continuousOn (𝕜 := ℝ) (n := (⊤ : ℕ∞)) ?_
    refine (ContDiffOn.sum fun μ _ => (hL_cd μ).mul
      (contDiffOn_christoffel4 hU_loc hg_loc.smooth hdet_loc τ μ α)).sub ?_
    exact (contDiffOn_pderiv4_top α hU_loc (hL_cd τ)).add
      (ContDiffOn.sum fun σ _ =>
        (contDiffOn_christoffel4 hU_loc hg_loc.smooth hdet_loc τ α σ).mul (hL_cd σ))
  have hv_ode : ∀ x ∈ U_loc, ∀ α : Fin 4,
      dirDeriv4 (v_vec α) x (L x) = ∑ τ : Fin 4, A_v x α τ * v_vec τ x := by
    intro x hx α
    have hdir := dirDeriv4_contract_vec_tensor2 hg_loc
      (fun μ => (hL_cd μ).of_le (by simp))
      (fun γ => (hπ_T_cd γ).of_le (by simp)) hx α
    change dirDeriv4 (v_vec α) x (L x) - _ = _ at hdir
    have hgeod0 : ∑ β : Fin 4, covDerivVec4 g L L x β * π_T x ![α, β] = 0 :=
      Finset.sum_eq_zero fun β _ => by simp [congr_fun (hL_geod x hx) β]
    rw [hgeod0, zero_add] at hdir
    have hdV0 : pderiv4 α (fun y => ∑ μ : Fin 4, ∑ β : Fin 4,
        L y μ * L y β * covDeriv04 g 1 Z_cov y ![μ, β]) x = 0 := by
      have hev : (fun y => ∑ μ : Fin 4, ∑ β : Fin 4,
          L y μ * L y β * covDeriv04 g 1 Z_cov y ![μ, β]) =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [hU_loc.mem_nhds hx] with y hy
        simpa [hDZ_eq] using h11 y hy
      rw [pderiv4_eq_of_eventuallyEq hev α, pderiv4_const]
    rw [pderiv4_double_contract_vec_tensor2 hg_loc
      (fun μ => (hL_cd μ).of_le (by simp))
      (fun γ => (hDZ_cd γ).of_le (by simp)) hx α] at hdV0
    have hDα_DZ :
        (∑ μ : Fin 4, ∑ β : Fin 4,
          L x μ * L x β * covDeriv04 g 2 (covDeriv04 g 1 Z_cov) x ![α, μ, β]) =
        -∑ τ : Fin 4, covDerivVecSlot4 g L x τ α * v_vec τ x := by
      dsimp [v_vec, π_T]; simp_rw [hπ_eq_DZ x hx]
      simp only [Fin.sum_univ_four] at hdV0 ⊢; linarith
    have hDπ_split : ∀ μ β : Fin 4,
        covDeriv04 g 2 π_T x ![μ, α, β] =
          covDeriv04 g 2 (covDeriv04 g 1 Z_cov) x ![μ, α, β] +
          covDeriv04 g 2 (covDeriv04 g 1 Z_cov) x ![μ, β, α] := by
      intro μ β
      have hc : (![μ, α, β] : Fin 3 → Fin 4) = Fin.cons μ ![α, β] := by ext i; fin_cases i <;> rfl
      have hc' : (![μ, β, α] : Fin 3 → Fin 4) = Fin.cons μ ![β, α] := by ext i; fin_cases i <;> rfl
      rw [hc, covDeriv04_cons, covDeriv04_cons, hc', covDeriv04_cons]
      have hev : (fun y => π_T y ![α, β]) =ᶠ[𝓝 x]
          (fun y => covDeriv04 g 1 Z_cov y ![α, β] + covDeriv04 g 1 Z_cov y ![β, α]) := by
        filter_upwards [hU_loc.mem_nhds hx] with y hy
        exact hπ_eq_DZ y hy α β
      have hd1 : DifferentiableAt ℝ (fun y => covDeriv04 g 1 Z_cov y ![α, β]) x :=
        (((hDZ_cd ![α, β]).contDiffAt (hU_loc.mem_nhds hx)).of_le (by simp)).differentiableAt
          one_ne_zero
      have hd2 : DifferentiableAt ℝ (fun y => covDeriv04 g 1 Z_cov y ![β, α]) x :=
        (((hDZ_cd ![β, α]).contDiffAt (hU_loc.mem_nhds hx)).of_le (by simp)).differentiableAt
          one_ne_zero
      rw [pderiv4_eq_of_eventuallyEq hev μ, pderiv4_add hd1 hd2 μ,
          Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      have hu0 : ∀ (p q τ : Fin 4), Function.update (![p, q] : Fin 2 → Fin 4) 0 τ = ![τ, q] := by
        intro p q τ; ext i; fin_cases i <;> simp
      have hu1 : ∀ (p q τ : Fin 4), Function.update (![p, q] : Fin 2 → Fin 4) 1 τ = ![p, τ] := by
        intro p q τ; ext i; fin_cases i <;> simp
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      simp_rw [hu0, hu1]; dsimp [π_T]; simp_rw [hπ_eq_DZ x hx]
      simp only [Fin.sum_univ_four]; ring
    have hcomm_Z : ∀ μ β : Fin 4,
        covDeriv04 g 2 (covDeriv04 g 1 Z_cov) x ![μ, α, β] =
          covDeriv04 g 2 (covDeriv04 g 1 Z_cov) x ![α, μ, β] -
            ∑ ρ : Fin 4, riemannLow4 g x ρ β μ α * Z_ext x ρ := by
      intro μ β
      have hr := covDeriv04_comm hg_loc (fun γ => (hZ_cov_cd γ).of_le (by simp)) hx μ α ![β]
      have hc1 : Fin.cons μ (Fin.cons α ![β]) = ![μ, α, β] := by ext i; fin_cases i <;> rfl
      have hc2 : Fin.cons α (Fin.cons μ ![β]) = ![α, μ, β] := by ext i; fin_cases i <;> rfl
      rw [hc1, hc2, Fin.sum_univ_one] at hr
      have hu : ∀ τ : Fin 4, Function.update (![β] : Fin 1 → Fin 4) 0 τ = ![τ] := by
        intro τ; ext i; fin_cases i; simp
      simp_rw [Matrix.cons_val_zero, hu] at hr
      have hlow : (∑ τ : Fin 4, riemann4 g x τ β μ α * Z_cov x ![τ]) =
          ∑ ρ : Fin 4, riemannLow4 g x ρ β μ α * Z_ext x ρ := by
        dsimp [Z_cov]; unfold covectorLower4 riemannLow4
        have hgs : ∀ τ ρ : Fin 4, g x τ ρ = g x ρ τ := fun τ ρ => by
          have := congr_fun (congr_fun (hg_loc.lorentzian x hx).symm ρ) τ
          simpa [Matrix.transpose_apply] using this
        simp only [Fin.sum_univ_four]
        simp_rw [hgs 0 1, hgs 0 2, hgs 0 3, hgs 1 2, hgs 1 3, hgs 2 3]; ring
      rw [hlow] at hr; linarith
    have hDπ_sum :
        (∑ μ : Fin 4, ∑ β : Fin 4, L x μ * L x β * covDeriv04 g 2 π_T x ![μ, α, β]) =
        -∑ τ : Fin 4, covDerivVecSlot4 g L x τ α * v_vec τ x := by
      simp_rw [hDπ_split, hcomm_Z, hDDZ_eq]
      have hjac := hZ_jacobi x hx α
      have hR_cancel :
          (∑ μ : Fin 4, ∑ β : Fin 4, L x μ * L x β *
            ((-∑ ρ : Fin 4, riemannLow4 g x ρ β μ α * Z_ext x ρ) +
              covDeriv2Covec4 g Z_ext x μ β α)) = 0 := by
        have hsplit_c :
            (∑ μ : Fin 4, ∑ β : Fin 4, L x μ * L x β *
              ((-∑ ρ : Fin 4, riemannLow4 g x ρ β μ α * Z_ext x ρ) +
                covDeriv2Covec4 g Z_ext x μ β α)) =
            -(∑ μ : Fin 4, ∑ β : Fin 4, ∑ ρ : Fin 4,
                L x μ * L x β * riemannLow4 g x ρ β μ α * Z_ext x ρ) +
             (∑ μ : Fin 4, ∑ β : Fin 4,
                L x μ * L x β * covDeriv2Covec4 g Z_ext x μ β α) := by
          rw [neg_add_eq_sub, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun μ _ => ?_
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun β _ => ?_
          have hm : L x μ * L x β *
              ((-∑ ρ : Fin 4, riemannLow4 g x ρ β μ α * Z_ext x ρ) +
                covDeriv2Covec4 g Z_ext x μ β α) =
              L x μ * L x β * covDeriv2Covec4 g Z_ext x μ β α -
                (L x μ * L x β) * ∑ ρ : Fin 4, riemannLow4 g x ρ β μ α * Z_ext x ρ := by ring
          rw [hm, Finset.mul_sum]; congr 1
          exact Finset.sum_congr rfl fun ρ _ => by ring
        rw [hsplit_c, hjac]
        have hsw_R :
            (∑ μ : Fin 4, ∑ β : Fin 4, ∑ ρ : Fin 4,
              L x μ * L x β * riemannLow4 g x ρ β μ α * Z_ext x ρ) =
            (∑ μ : Fin 4, ∑ β : Fin 4, ∑ ρ : Fin 4,
              L x μ * L x β * riemannLow4 g x α β μ ρ * Z_ext x ρ) := by
          conv_lhs => rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun β _ =>
            Finset.sum_congr rfl fun ρ _ => ?_
          rw [← riemannLow4_pair_symm hg_loc hx ρ μ β α,
              riemannLow4_skew12 hg_loc hx α β ρ μ, riemannLow4_skew34 g x α β μ ρ]
          ring
        rw [hsw_R]; ring
      have hsplit2 :
          (∑ μ : Fin 4, ∑ β : Fin 4, L x μ * L x β *
            (covDeriv2Covec4 g Z_ext x α μ β -
              ∑ ρ : Fin 4, riemannLow4 g x ρ β μ α * Z_ext x ρ +
              covDeriv2Covec4 g Z_ext x μ β α)) =
          (∑ μ : Fin 4, ∑ β : Fin 4, L x μ * L x β * covDeriv2Covec4 g Z_ext x α μ β) +
          (∑ μ : Fin 4, ∑ β : Fin 4, L x μ * L x β *
            ((-∑ ρ : Fin 4, riemannLow4 g x ρ β μ α * Z_ext x ρ) +
              covDeriv2Covec4 g Z_ext x μ β α)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun β _ => by ring
      simp_rw [hDDZ_eq] at hDα_DZ
      rw [hsplit2, hDα_DZ, hR_cancel, add_zero]
    rw [hDπ_sum] at hdir
    dsimp [A_v, v_vec] at hdir ⊢
    simp only [Fin.sum_univ_four] at hdir ⊢; linarith
  exact htransport_zero 4 v_vec A_v
    (fun α => (hv_cd α).differentiableOn (by simp))
    hA_v_cont
    (fun y hy hfy α => Finset.sum_eq_zero fun β _ => by
      dsimp [π_T]; rw [hπ_sub_zero y hy hfy α β, mul_zero])
    hv_ode

/-! ### Initial slices and transport in a transverse box -/

/-- A negative slice through the central ray stays below the central value
for all sufficiently small transverse displacements. -/
private lemma exists_negative_slice
    {F : (Fin 2 → ℝ) × ℝ → ℝ} {r δ s b : ℝ}
    (hF : ContinuousOn F (ball 0 r ×ˢ Ioo (-δ) δ)) (hr : 0 < r)
    (hmono : StrictMonoOn (fun t => F (0, t)) (Ioo (-δ) δ))
    (hs : s ∈ Ioo (-δ) δ) (hneg : s < 0) (hzero : F (0, 0) = b) :
    ∃ ρ > 0, ∀ ⦃y⦄, dist y 0 < ρ → F (y, s) < b := by
  have hs0 : F (0, s) < b :=
    (hmono hs ⟨by linarith [hs.1], by linarith [hs.1]⟩ hneg).trans_eq hzero
  have hc : ContinuousAt (fun y => F (y, s)) 0 :=
    (hF.continuousAt ((isOpen_ball.prod isOpen_Ioo).mem_nhds ⟨mem_ball_self hr, hs⟩)).comp
      (continuousAt_id.prodMk continuousAt_const)
  exact Metric.eventually_nhds_iff.mp (hc.preimage_mem_nhds (isOpen_Iio.mem_nhds hs0))

/-- Continue a little beyond both endpoints inside an open strict sublevel.
This supplies an open comparison interval for uniqueness of each linear ODE. -/
private lemma exists_sublevel_interval
    {F : (Fin 2 → ℝ) × ℝ → ℝ} {r δ ε b s t : ℝ} {y : Fin 2 → ℝ}
    (hF : ContinuousOn F (ball 0 r ×ˢ Ioo (-δ) δ)) (hy : y ∈ ball 0 r)
    (hmono : StrictMonoOn (fun u => F (y, u)) (Ioo (-δ) δ))
    (hεδ : ε < δ) (hs : s ∈ Ioo (-ε) ε) (ht : t ∈ Ioo (-ε) ε)
    (hfs : F (y, s) < b) (hft : F (y, t) < b) :
    ∃ u, max s t < u ∧ u < ε ∧ ∀ v ∈ Ioo (-ε) u, F (y, v) < b := by
  have hsub : Ioo (-ε) ε ⊆ Ioo (-δ) δ := Ioo_subset_Ioo (neg_le_neg hεδ.le) hεδ.le
  have hm : max s t ∈ Ioo (-ε) ε :=
    ⟨hs.1.trans_le (le_max_left _ _), max_lt hs.2 ht.2⟩
  have hfm : F (y, max s t) < b := by
    rcases max_choice s t with e | e <;> rw [e] <;> assumption
  have hc : ContinuousAt (fun u => F (y, u)) (max s t) :=
    (hF.continuousAt ((isOpen_ball.prod isOpen_Ioo).mem_nhds ⟨hy, hsub hm⟩)).comp
      (continuousAt_const.prodMk continuousAt_id)
  have hnear : ∀ᶠ u in 𝓝[>] (max s t), max s t < u ∧ u ∈ Ioo (-ε) ε ∧ F (y, u) < b := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hm),
      mem_nhdsWithin_of_mem_nhds (hc.preimage_mem_nhds (isOpen_Iio.mem_nhds hfm))]
      with u hgt hu hf using ⟨hgt, hu, hf⟩
  obtain ⟨u, hgt, hu, hfu⟩ := hnear.exists
  exact ⟨u, hgt, hu.2, fun v hv =>
    (hmono (hsub ⟨hv.1, hv.2.trans hu.2⟩) (hsub hu) hv.2).trans hfu⟩

/-- Projection to alternating tensors commutes with parallel transport.
This avoids solving a second system for the symmetric part. -/
private def alternatingPart4 (T : Sym2Field4) : Sym2Field4 :=
  fun x => Matrix.of fun i j => (1 / 2 : ℝ) * (T x i j - T x j i)

private lemma covDeriv_alternatingPart4 {T : Sym2Field4} {x : Vec4}
    (g : Sym2Field4) (v : Vec4)
    (h : ∀ i j, DifferentiableAt ℝ (fun y => T y i j) x) (i j : Fin 4) :
    covDerivSym2Along4 g v (alternatingPart4 T) x i j =
      (1 / 2 : ℝ) * (covDerivSym2Along4 g v T x i j - covDerivSym2Along4 g v T x j i) := by
  simp only [covDerivSym2Along4, alternatingPart4, Matrix.of_apply]
  conv_rhs =>
    rw [sub_sub_sub_comm (∑ ρ : Fin 4, v ρ * pderiv4 ρ (fun y => T y i j) x),
      mul_sub, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum (a := (1 / 2 : ℝ)),
      Finset.mul_sum (a := (1 / 2 : ℝ))]
  congr 1
  · refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [pderiv4_const_mul ((h i j).fun_sub (h j i)), pderiv4_sub (h i j) (h j i)]
    ring
  · refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [← mul_sub (v ρ), ← Finset.sum_sub_distrib, mul_left_comm (1 / 2 : ℝ) (v ρ),
      Finset.mul_sum (a := (1 / 2 : ℝ))]
    exact congrArg (v ρ * ·) (Finset.sum_congr rfl fun τ _ => by ring)

/-- Solve the inhomogeneous tensor transport equation on a smaller box.
The final `m` coordinates of the augmented system encode the source. -/
private lemma exists_equivariant_tensor_transport
    {m : ℕ} (C_mat : Matrix (Fin m) (Fin m) ℝ)
    {W_amb W : Set Vec3} (hW_amb : IsOpen W_amb) (hW : IsOpen W) (hsub : W ⊆ W_amb)
    {g : Sym2Field4} (hg : IsSmoothLorentzianMetric4 g (stationaryCylinder4 W_amb))
    (hT_kill : IsKillingField4 stationaryVec4 g (stationaryCylinder4 W_amb))
    {f : Vec4 → ℝ} {q₀ : Vec3} (hq₀ : q₀ ∈ W)
    (hf_time : ∀ q ∈ W, ∀ t, f (spacetimePoint4 t q) = f (spacetimePoint4 0 q))
    {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (q_box : (Fin 2 → ℝ) × ℝ → Vec3) (pairG : Vec3 → (Fin 2 → ℝ) × ℝ)
    (hq0 : q_box (0, 0) = q₀) (hGq0 : pairG q₀ = (0, 0))
    (hq_box_cd : ContDiffOn ℝ (⊤ : ℕ∞) q_box (ball 0 r ×ˢ Ioo (-δ) δ))
    (hpairG_cd : ContDiffOn ℝ (⊤ : ℕ∞) pairG W)
    (hq_box_in_W : ∀ y ∈ ball (0 : Fin 2 → ℝ) r, ∀ s ∈ Ioo (-δ) δ,
      q_box (y, s) ∈ W ∧ pairG (q_box (y, s)) = (y, s))
    (hleft : ∀ q ∈ W, q_box (pairG q) = q)
    (hfbox : ContinuousOn (fun p => f (spacetimePoint4 0 (q_box p))) (ball 0 r ×ˢ Ioo (-δ) δ))
    (hf_strict_mono : ∀ y ∈ ball (0 : Fin 2 → ℝ) r,
      StrictMonoOn (fun s => f (spacetimePoint4 0 (q_box (y, s)))) (Ioo (-δ) δ))
    (L_all : VecField4)
    (hL_all_cd : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => L_all x i) (stationaryCylinder4 W))
    (hL_all_time : ∀ q t, L_all (spacetimePoint4 t q) = L_all (spacetimePoint4 0 q))
    (t_geod : (Fin 2 → ℝ) × ℝ → ℝ)
    (ht_geod_cd : ContDiffOn ℝ (⊤ : ℕ∞) t_geod (ball 0 r ×ˢ Ioo (-δ) δ))
    (ht_sp_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun q => t_geod (pairG q)) W)
    (b_om : Fin m → Vec4 → Fin 4 → Fin 4 → ℝ)
    (hb_om_cd : ∀ a α β, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => b_om a x α β) (stationaryCylinder4 W))
    (hb_om_eqv : ∀ α β, IsExpEquivariantFamily4 C_mat W (fun a x => b_om a x α β))
    (hb_om_zero_sub : ∀ a, ∀ x ∈ stationaryCylinder4 W,
      f x < f (spacetimePoint4 0 q₀) → ∀ α β, b_om a x α β = 0) :
    let γ_geod4 := fun t₀ y s => spacetimePoint4 (t₀ + t_geod (y, s)) (q_box (y, s))
    (∀ (t₀ : ℝ), ∀ y ∈ ball (0 : Fin 2 → ℝ) r, ∀ s ∈ Ioo (-δ) δ, ∀ {h : Vec4 → ℝ},
      DifferentiableAt ℝ h (γ_geod4 t₀ y s) →
      HasDerivAt (fun τ => h (γ_geod4 t₀ y τ))
        (dirDeriv4 h (γ_geod4 t₀ y s) (L_all (γ_geod4 t₀ y s))) s) →
    ∃ (W_loc : Set Vec3) (T : Fin m → Sym2Field4),
      IsOpen W_loc ∧ q₀ ∈ W_loc ∧ W_loc ⊆ W ∧
      (∀ a α β, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => T a x α β) (stationaryCylinder4 W_loc)) ∧
      (∀ α β, IsExpEquivariantFamily4 C_mat W_loc (fun a x => T a x α β)) ∧
      (∀ a, ∀ x ∈ stationaryCylinder4 W_loc, f x < f (spacetimePoint4 0 q₀) →
        ∀ α β, T a x α β = 0) ∧
      (∀ a, ∀ x ∈ stationaryCylinder4 W_loc, ∀ α β,
        covDerivSym2Along4 g (L_all x) (T a) x α β = b_om a x α β) ∧
      ∀ (N : ℕ) (u : Fin N → Vec4 → ℝ) (A : Vec4 → Fin N → Fin N → ℝ),
        (∀ i : Fin N, DifferentiableOn ℝ (u i) (stationaryCylinder4 W_loc)) →
        (∀ i j : Fin N, ContinuousOn (fun x => A x i j) (stationaryCylinder4 W_loc)) →
        (∀ x ∈ stationaryCylinder4 W_loc, f x < f (spacetimePoint4 0 q₀) → ∀ i : Fin N, u i x = 0) →
        (∀ x ∈ stationaryCylinder4 W_loc, ∀ i : Fin N,
          dirDeriv4 (u i) x (L_all x) = ∑ j : Fin N, A x i j * u j x) →
        ∀ x ∈ stationaryCylinder4 W_loc, ∀ i : Fin N, u i x = 0 := by
  intro γ_geod4 hγ_geod4_deriv
  let p₀ := spacetimePoint4 0 q₀
  let t_sp := fun q => t_geod (pairG q)
  have hUW_amb_open := isOpen_stationaryCylinder4 hW_amb
  have hdet_amb : ∀ x ∈ stationaryCylinder4 W_amb, (g x).det ≠ 0 :=
    fun x hx => ne_of_lt (hg.lorentzian x hx).det_neg
  obtain ⟨_, _, hchris_time, _⟩ := stationary_metric_jets_time_indep hW_amb hg hT_kill
  let e16m : (Fin 4 × Fin 4) ⊕ Fin m ≃ Fin (16 + m) :=
    (finProdFinEquiv.sumCongr (Equiv.refl (Fin m))).trans finSumFinEquiv
  let A_om : (Fin 2 → ℝ) × ℝ → Fin (16 + m) → Fin (16 + m) → ℝ :=
    fun p i j =>
      let x0 := spacetimePoint4 0 (q_box p)
      let xg := γ_geod4 0 p.1 p.2
      match e16m.symm i, e16m.symm j with
      | Sum.inl (α, β), Sum.inl (γ, δ) =>
          (if δ = β then ∑ ρ : Fin 4, L_all x0 ρ * christoffel4 g x0 γ ρ α else 0) +
          (if γ = α then ∑ ρ : Fin 4, L_all x0 ρ * christoffel4 g x0 δ ρ β else 0)
      | Sum.inl (α, β), Sum.inr c => b_om c xg α β
      | Sum.inr _, _ => 0
  have hA_om_cd : ∀ i j : Fin (16 + m),
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p => A_om p i j)
        (ball (0 : Fin 2 → ℝ) r ×ˢ Ioo (-δ) δ) := by
    intro i j
    have hx0_cd := contDiff_spacetimePoint4_zero.comp_contDiffOn hq_box_cd
    have hx0_W : MapsTo (fun p : (Fin 2 → ℝ) × ℝ => spacetimePoint4 0 (q_box p))
        (ball (0 : Fin 2 → ℝ) r ×ˢ Ioo (-δ) δ) (stationaryCylinder4 W) :=
      fun p hp => by simpa [stationaryCylinder4] using (hq_box_in_W p.1 hp.1 p.2 hp.2).1
    have hx0_amb : MapsTo (fun p : (Fin 2 → ℝ) × ℝ => spacetimePoint4 0 (q_box p))
        (ball (0 : Fin 2 → ℝ) r ×ˢ Ioo (-δ) δ) (stationaryCylinder4 W_amb) :=
      fun _ hp => stationaryCylinder4_mono hsub (hx0_W hp)
    have hxg_cd : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : (Fin 2 → ℝ) × ℝ => γ_geod4 0 p.1 p.2)
        (ball (0 : Fin 2 → ℝ) r ×ˢ Ioo (-δ) δ) := by
      rw [contDiffOn_pi]; intro μ; refine Fin.cases ?_ ?_ μ
      · exact contDiffOn_const.add ht_geod_cd
      · intro l; exact (coordCLM3 l).contDiff.comp_contDiffOn hq_box_cd
    have hxg_W : MapsTo (fun p : (Fin 2 → ℝ) × ℝ => γ_geod4 0 p.1 p.2)
        (ball (0 : Fin 2 → ℝ) r ×ˢ Ioo (-δ) δ) (stationaryCylinder4 W) :=
      fun p hp => by simpa [γ_geod4, stationaryCylinder4] using (hq_box_in_W p.1 hp.1 p.2 hp.2).1
    dsimp only [A_om]
    cases e16m.symm i with
    | inl ab =>
      rcases ab with ⟨α, β⟩
      cases e16m.symm j with
      | inl gd =>
        rcases gd with ⟨γ, δ⟩
        dsimp only
        refine ContDiffOn.add ?_ ?_
        · split_ifs
          · exact ContDiffOn.sum fun ρ _ =>
              ((hL_all_cd ρ).comp hx0_cd hx0_W).mul
                ((contDiffOn_christoffel4 hUW_amb_open hg.smooth hdet_amb γ ρ α).comp
                  hx0_cd hx0_amb)
          · exact contDiffOn_const
        · split_ifs
          · exact ContDiffOn.sum fun ρ _ =>
              ((hL_all_cd ρ).comp hx0_cd hx0_W).mul
                ((contDiffOn_christoffel4 hUW_amb_open hg.smooth hdet_amb δ ρ β).comp
                  hx0_cd hx0_amb)
          · exact contDiffOn_const
      | inr c => dsimp only; exact (hb_om_cd c α β).comp hxg_cd hxg_W
    | inr _ => dsimp only; exact contDiffOn_const
  obtain ⟨r_ode2, δ_ode2, hr_ode2_pos, hδ_ode2_pos, hδ_ode2_lt, hball_ode2, hfund2⟩ :=
    exists_smooth_linear_ode_fundamental_fin isOpen_ball (mem_ball_self hr)
      hδ hA_om_cd
  let s_m2 : ℝ := -δ_ode2 / 2
  have hs_m2_mem : s_m2 ∈ Ioo (-δ_ode2) δ_ode2 :=
    ⟨by dsimp [s_m2]; linarith, by dsimp [s_m2]; linarith⟩
  have hs_m2_d1 : s_m2 ∈ Ioo (-δ) δ := Ioo_subset_Ioo
    (neg_le_neg hδ_ode2_lt.le) hδ_ode2_lt.le hs_m2_mem
  obtain ⟨Φ_om, hΦ_om_cd, hΦ_om_init, hΦ_om_ode⟩ :=
    hfund2 δ_ode2 s_m2 hδ_ode2_pos le_rfl hs_m2_mem
  obtain ⟨r_sm2, hr_sm2_pos, hr_sm2_lt⟩ :=
    exists_negative_slice hfbox hr (hf_strict_mono 0 (mem_ball_self hr)) hs_m2_d1
      (by dsimp [s_m2]; linarith) (show f (spacetimePoint4 0 (q_box (0, 0))) = f p₀ by rw [hq0])
  let r_y : ℝ := min r_ode2 (r_sm2 / 2)
  have hr_y_pos : 0 < r_y := lt_min hr_ode2_pos (half_pos hr_sm2_pos)
  have hr_y_le_ode2 : r_y ≤ r_ode2 := min_le_left _ _
  let W_loc : Set Vec3 :=
    {q ∈ W | pairG q ∈ ball (0 : Fin 2 → ℝ) r_y ×ˢ Ioo (-δ_ode2) δ_ode2}
  have hW_loc_open : IsOpen W_loc :=
    hpairG_cd.continuousOn.isOpen_inter_preimage hW (isOpen_ball.prod isOpen_Ioo)
  have hW_loc_sub : W_loc ⊆ W := fun _ hq => hq.1
  have hq0_Wloc : q₀ ∈ W_loc := by
    refine ⟨hq₀, ?_⟩
    rw [hGq0]
    exact ⟨mem_ball_self hr_y_pos, ⟨by linarith, by linarith⟩⟩
  have hq_box_in_Wloc : ∀ y ∈ ball (0 : Fin 2 → ℝ) r_y, ∀ s ∈ Ioo (-δ_ode2) δ_ode2,
      q_box (y, s) ∈ W_loc ∧ pairG (q_box (y, s)) = (y, s) := by
    intro y hy s hs
    have hy_mid : y ∈ ball (0 : Fin 2 → ℝ) r :=
      hball_ode2 (mem_ball.mpr (lt_of_lt_of_le (mem_ball.mp hy) hr_y_le_ode2))
    have hs_d1 : s ∈ Ioo (-δ) δ :=
      ⟨by linarith [hs.1, hδ_ode2_lt], by linarith [hs.2, hδ_ode2_lt]⟩
    obtain ⟨hq_W1, hpair⟩ := hq_box_in_W y hy_mid s hs_d1
    exact ⟨⟨hq_W1, by rw [hpair]; exact ⟨hy, hs⟩⟩, hpair⟩
  let k_aux : Fin m → Fin (16 + m) := fun c => e16m (Sum.inr c)
  have hΦ_om_inr : ∀ (c c' : Fin m), ∀ y ∈ ball (0 : Fin 2 → ℝ) r_ode2,
      ∀ s ∈ Ioo (-δ_ode2) δ_ode2,
      Φ_om (k_aux c) (y, s) (k_aux c') = if c' = c then 1 else 0 := by
    intro c c' y hy s hs
    let val0 : ℝ := if c' = c then 1 else 0
    have hu1 : ∀ τ ∈ Ioo (-δ_ode2) δ_ode2, ∀ _ : Fin 1,
        HasDerivAt (fun r => Φ_om (k_aux c) (y, r) (k_aux c'))
          (∑ _ : Fin 1, (0 : ℝ) * Φ_om (k_aux c) (y, τ) (k_aux c')) τ := by
      intro τ hτ _
      have hd := hΦ_om_ode (k_aux c) y hy τ hτ (k_aux c')
      refine hd.congr_deriv ?_
      simp only [zero_mul, Finset.sum_const_zero]
      refine Finset.sum_eq_zero fun j _ => ?_
      dsimp [A_om, k_aux]; rw [e16m.symm_apply_apply]; simp
    have hu2 : ∀ τ ∈ Ioo (-δ_ode2) δ_ode2, ∀ _ : Fin 1,
        HasDerivAt (fun _ : ℝ => val0) (∑ _ : Fin 1, (0 : ℝ) * val0) τ := by
      intro τ _ _; simp; exact hasDerivAt_const τ val0
    have hinit : (fun _ : Fin 1 => Φ_om (k_aux c) (y, s_m2) (k_aux c')) =
        fun _ : Fin 1 => val0 := by
      ext _; rw [hΦ_om_init (k_aux c) y hy]
      dsimp [basisVecFin, k_aux, val0]
      by_cases h : c' = c
      · subst h; simp
      · have hne : e16m (Sum.inr c') ≠ e16m (Sum.inr c) :=
          fun heq => h (Sum.inr_injective (e16m.injective heq))
        simp [h, hne]
    exact congr_fun (linear_ode_fin_unique_on_Ioo hs_m2_mem
      (fun _ _ => continuousOn_const) hinit hu1 hu2 s hs) 0
  have hω_geod_ode : ∀ (c : Fin m), ∀ y ∈ ball (0 : Fin 2 → ℝ) r_ode2,
      ∀ s ∈ Ioo (-δ_ode2) δ_ode2, ∀ α β : Fin 4,
      HasDerivAt (fun τ => Φ_om (k_aux c) (y, τ) (e16m (Sum.inl (α, β))))
        ((∑ ρ : Fin 4, ∑ τ : Fin 4, L_all (spacetimePoint4 0 (q_box (y, s))) ρ *
            (christoffel4 g (spacetimePoint4 0 (q_box (y, s))) τ ρ α *
              Φ_om (k_aux c) (y, s) (e16m (Sum.inl (τ, β))) +
             christoffel4 g (spacetimePoint4 0 (q_box (y, s))) τ ρ β *
              Φ_om (k_aux c) (y, s) (e16m (Sum.inl (α, τ))))) +
          b_om c (γ_geod4 0 y s) α β) s := by
    intro c y hy s hs α β
    have hd := hΦ_om_ode (k_aux c) y hy s hs (e16m (Sum.inl (α, β)))
    refine hd.congr_deriv ?_
    rw [← e16m.sum_comp, Fintype.sum_sum_type]
    congr 1
    · rw [Fintype.sum_prod_type]
      have hs_inl : ∀ γ δ : Fin 4,
          A_om (y, s) (e16m (Sum.inl (α, β))) (e16m (Sum.inl (γ, δ))) *
            Φ_om (k_aux c) (y, s) (e16m (Sum.inl (γ, δ))) =
          ((if δ = β then ∑ ρ : Fin 4, L_all (spacetimePoint4 0 (q_box (y, s))) ρ *
              christoffel4 g (spacetimePoint4 0 (q_box (y, s))) γ ρ α else 0) +
           (if γ = α then ∑ ρ : Fin 4, L_all (spacetimePoint4 0 (q_box (y, s))) ρ *
              christoffel4 g (spacetimePoint4 0 (q_box (y, s))) δ ρ β else 0)) *
          Φ_om (k_aux c) (y, s) (e16m (Sum.inl (γ, δ))) := by
        intro γ δ; dsimp [A_om]; rw [e16m.symm_apply_apply, e16m.symm_apply_apply]
      simp_rw [hs_inl, add_mul, Finset.sum_add_distrib]
      have h1 : (∑ γ : Fin 4, ∑ δ : Fin 4,
          (if δ = β then ∑ ρ : Fin 4, L_all (spacetimePoint4 0 (q_box (y, s))) ρ *
              christoffel4 g (spacetimePoint4 0 (q_box (y, s))) γ ρ α else 0) *
            Φ_om (k_aux c) (y, s) (e16m (Sum.inl (γ, δ)))) =
          ∑ γ : Fin 4, (∑ ρ : Fin 4, L_all (spacetimePoint4 0 (q_box (y, s))) ρ *
              christoffel4 g (spacetimePoint4 0 (q_box (y, s))) γ ρ α) *
            Φ_om (k_aux c) (y, s) (e16m (Sum.inl (γ, β))) :=
        Finset.sum_congr rfl fun γ _ => by simp
      have h2 : (∑ γ : Fin 4, ∑ δ : Fin 4,
          (if γ = α then ∑ ρ : Fin 4, L_all (spacetimePoint4 0 (q_box (y, s))) ρ *
              christoffel4 g (spacetimePoint4 0 (q_box (y, s))) δ ρ β else 0) *
            Φ_om (k_aux c) (y, s) (e16m (Sum.inl (γ, δ)))) =
          ∑ δ : Fin 4, (∑ ρ : Fin 4, L_all (spacetimePoint4 0 (q_box (y, s))) ρ *
              christoffel4 g (spacetimePoint4 0 (q_box (y, s))) δ ρ β) *
            Φ_om (k_aux c) (y, s) (e16m (Sum.inl (α, δ))) := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun δ _ => by simp
      rw [h1, h2]; simp only [Fin.sum_univ_four]; ring
    · have hs_inr : ∀ c' : Fin m,
          A_om (y, s) (e16m (Sum.inl (α, β))) (e16m (Sum.inr c')) *
            Φ_om (k_aux c) (y, s) (e16m (Sum.inr c')) =
          b_om c' (γ_geod4 0 y s) α β * (if c' = c then 1 else 0) := by
        intro c'
        have hk : e16m (Sum.inr c') = k_aux c' := rfl
        dsimp [A_om]; rw [e16m.symm_apply_apply, e16m.symm_apply_apply, hk, hΦ_om_inr c c' y hy s hs]
      simp_rw [hs_inr]; simp
  let T : Fin m → Sym2Field4 := fun a x =>
    Matrix.of fun α β =>
      ∑ c : Fin m, expMatFin C_mat (x 0 - t_sp (spatialProj4 x)) a c *
        Φ_om (k_aux c) (pairG (spatialProj4 x)) (e16m (Sum.inl (α, β)))
  have hωs_cd : ∀ (a : Fin m) (α β : Fin 4),
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => T a x α β) (stationaryCylinder4 W_loc) := by
    intro a α β
    have hsub_box2 : ball (0 : Fin 2 → ℝ) r_y ×ˢ Ioo (-δ_ode2) δ_ode2 ⊆
        ball (0 : Fin 2 → ℝ) r_ode2 ×ˢ Ioo (-δ_ode2) δ_ode2 :=
      fun p hp => ⟨mem_ball.mpr (lt_of_lt_of_le (mem_ball.mp hp.1) hr_y_le_ode2), hp.2⟩
    exact contDiffOn_of_exp_sub_spatial4 C_mat (ht_sp_cd.mono hW_loc_sub)
      (fun c => ((hΦ_om_cd (k_aux c) (e16m (Sum.inl (α, β)))).mono hsub_box2).comp
        (hpairG_cd.mono hW_loc_sub) fun _ hq => hq.2) a
  have hωs_eqv : ∀ α β : Fin 4,
      IsExpEquivariantFamily4 C_mat W_loc (fun a x => T a x α β) :=
    fun α β => isExpEquivariant_of_exp_sub_spatial4 C_mat W_loc t_sp
      (fun c q => Φ_om (k_aux c) (pairG q) (e16m (Sum.inl (α, β))))
  have hωs_transport : ∀ (a : Fin m), ∀ x ∈ stationaryCylinder4 W_loc, ∀ α β : Fin 4,
      covDerivSym2Along4 g (L_all x) (T a) x α β = b_om a x α β := by
    intro a x hx α β
    have hUW_loc_open : IsOpen (stationaryCylinder4 W_loc) :=
      isOpen_stationaryCylinder4 hW_loc_open
    let q := spatialProj4 x
    have hq_W : q ∈ W_loc := hx
    let y := (pairG q).1
    let s := (pairG q).2
    have hy : y ∈ ball (0 : Fin 2 → ℝ) r_y := hq_W.2.1
    have hs : s ∈ Ioo (-δ_ode2) δ_ode2 := hq_W.2.2
    have hy_ode2 : y ∈ ball (0 : Fin 2 → ℝ) r_ode2 :=
      mem_ball.mpr (lt_of_lt_of_le (mem_ball.mp hy) hr_y_le_ode2)
    have hy_ode0 := hball_ode2 hy_ode2
    have hs_d0 : s ∈ Ioo (-δ) δ := Ioo_subset_Ioo
      (neg_le_neg hδ_ode2_lt.le) hδ_ode2_lt.le hs
    have hqb_ys : q_box (y, s) = q := hleft q hq_W.1
    let t₀ : ℝ := x 0 - t_geod (y, s)
    have hγ_at_s : γ_geod4 t₀ y s = x := by
      dsimp [γ_geod4, t₀]; rw [hqb_ys, sub_add_cancel]; exact spacetimePoint4_eta x
    have hev_curve : (fun τ => T a (γ_geod4 t₀ y τ) α β) =ᶠ[𝓝 s]
        fun τ => ∑ c : Fin m, expMatFin C_mat t₀ a c *
          Φ_om (k_aux c) (y, τ) (e16m (Sum.inl (α, β))) := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with τ hτ
      have hsp_eq :
          pairG (spatialProj4 (spacetimePoint4 (t₀ + t_geod (y, τ)) (q_box (y, τ)))) = (y, τ) := by
        rw [spatialProj4_spacetimePoint4]; exact (hq_box_in_Wloc y hy τ hτ).2
      change ∑ c : Fin m,
        expMatFin C_mat ((t₀ + t_geod (y, τ)) -
          t_geod (pairG (spatialProj4 (spacetimePoint4 (t₀ + t_geod (y, τ)) (q_box (y, τ)))))) a c *
        Φ_om (k_aux c) (pairG (spatialProj4 (spacetimePoint4 (t₀ + t_geod (y, τ)) (q_box (y, τ)))))
          (e16m (Sum.inl (α, β))) = _
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [hsp_eq, add_sub_cancel_right]
    have hω_s_deriv := (HasDerivAt.fun_sum fun c _ =>
      (hω_geod_ode c y hy_ode2 s hs α β).const_mul (expMatFin C_mat t₀ a c)).congr_of_eventuallyEq
      hev_curve
    have hω_diff : DifferentiableAt ℝ (fun z => T a z α β) (γ_geod4 t₀ y s) := by
      rw [hγ_at_s]
      exact (((hωs_cd a α β).contDiffAt (hUW_loc_open.mem_nhds hx)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hchain := hγ_geod4_deriv t₀ y hy_ode0 s hs_d0 hω_diff
    have heq_d := hchain.unique hω_s_deriv
    rw [hγ_at_s] at heq_d
    have hpair_x : pairG (spatialProj4 x) = (y, s) := rfl
    have ht_diff_x : x 0 - t_sp (spatialProj4 x) = t₀ := rfl
    have hq_amb : q ∈ W_amb := hsub hq_W.1
    have hLx : L_all (spacetimePoint4 0 (q_box (y, s))) = L_all x := by
      rw [hqb_ys]; conv_rhs => rw [← spacetimePoint4_eta x, hL_all_time q (x 0)]
    have hcx : ∀ τ ρ u : Fin 4,
        christoffel4 g (spacetimePoint4 0 (q_box (y, s))) τ ρ u = christoffel4 g x τ ρ u := by
      intro τ ρ u; rw [hqb_ys]; conv_rhs => rw [← spacetimePoint4_eta x, hchris_time q hq_amb (x 0)]
    have hbx_sum : (∑ c : Fin m, expMatFin C_mat t₀ a c * b_om c (γ_geod4 0 y s) α β) =
        b_om a x α β := by
      have hγ0 : γ_geod4 0 y s = spacetimePoint4 (t_geod (y, s)) q := by
        dsimp [γ_geod4]; rw [zero_add, hqb_ys]
      rw [hγ0]
      have hsh := (hb_om_eqv α β).shift a (hW_loc_sub hq_W) t₀ (t_geod (y, s))
      have ht_add : t₀ + t_geod (y, s) = x 0 := sub_add_cancel (x 0) (t_geod (y, s))
      rw [ht_add, show spacetimePoint4 (x 0) q = x from spacetimePoint4_eta x] at hsh
      exact hsh.symm
    have hrhs_exp :
        (∑ c : Fin m, expMatFin C_mat t₀ a c *
          ((∑ ρ : Fin 4, ∑ τ : Fin 4, L_all (spacetimePoint4 0 (q_box (y, s))) ρ *
              (christoffel4 g (spacetimePoint4 0 (q_box (y, s))) τ ρ α *
                Φ_om (k_aux c) (y, s) (e16m (Sum.inl (τ, β))) +
               christoffel4 g (spacetimePoint4 0 (q_box (y, s))) τ ρ β *
                Φ_om (k_aux c) (y, s) (e16m (Sum.inl (α, τ))))) +
            b_om c (γ_geod4 0 y s) α β)) =
        (∑ ρ : Fin 4, ∑ τ : Fin 4, L_all x ρ *
          (christoffel4 g x τ ρ α * T a x τ β +
           christoffel4 g x τ ρ β * T a x α τ)) +
        b_om a x α β := by
      have hω_entry : ∀ u v : Fin 4,
          T a x u v = ∑ c : Fin m,
            expMatFin C_mat t₀ a c * Φ_om (k_aux c) (y, s) (e16m (Sum.inl (u, v))) :=
        fun _ _ => rfl
      simp_rw [mul_add, Finset.sum_add_distrib, hbx_sum, hLx, hcx, hω_entry]
      congr 1
      simp only [Fin.sum_univ_four]
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun c _ => by ring
    rw [hrhs_exp] at heq_d
    unfold covDerivSym2Along4
    unfold dirDeriv4 at heq_d
    simp_rw [Finset.mul_sum]
    exact sub_eq_iff_eq_add.mpr (heq_d.trans (add_comm _ _))
  have hωs_agree : ∀ (a : Fin m), ∀ x ∈ stationaryCylinder4 W_loc,
      f x < f p₀ → ∀ α β : Fin 4, T a x α β = 0 := by
    intro a x hx hfx_lt α β
    let q := spatialProj4 x
    have hq_W : q ∈ W_loc := hx
    let y := (pairG q).1
    let s₁ := (pairG q).2
    have hy : y ∈ ball (0 : Fin 2 → ℝ) r_y := hq_W.2.1
    have hs₁ : s₁ ∈ Ioo (-δ_ode2) δ_ode2 := hq_W.2.2
    have hy_ode2 : y ∈ ball (0 : Fin 2 → ℝ) r_ode2 :=
      mem_ball.mpr (lt_of_lt_of_le (mem_ball.mp hy) hr_y_le_ode2)
    have hy_mid : y ∈ ball (0 : Fin 2 → ℝ) r := hball_ode2 hy_ode2
    have hqb_ys1 : q_box (y, s₁) = q := hleft q hq_W.1
    have hf0_q_lt : f (spacetimePoint4 0 (q_box (y, s₁))) < f p₀ := by
      rw [hqb_ys1, ← hf_time q (hq_W.1) (x 0), spacetimePoint4_eta]; exact hfx_lt
    have hf0_sm2_lt : f (spacetimePoint4 0 (q_box (y, s_m2))) < f p₀ := by
      have hy_sm2 : dist y 0 < r_sm2 :=
        lt_trans (lt_of_lt_of_le (mem_ball.mp hy) (min_le_right _ _)) (half_lt_self hr_sm2_pos)
      exact hr_sm2_lt hy_sm2
    obtain ⟨s_hi, hs_hi_gt, hs_hi_lt, hbelow⟩ :=
      exists_sublevel_interval hfbox hy_mid (hf_strict_mono y hy_mid)
        hδ_ode2_lt hs_m2_mem hs₁ hf0_sm2_lt hf0_q_lt
    have hsub_f_lt : ∀ s ∈ Ioo (-δ_ode2) s_hi, f (γ_geod4 0 y s) < f p₀ := by
      intro s hs
      have hs' : s ∈ Ioo (-δ) δ := ⟨(neg_lt_neg hδ_ode2_lt).trans hs.1,
        hs.2.trans (hs_hi_lt.trans hδ_ode2_lt)⟩
      dsimp [γ_geod4]
      rw [hf_time _ (hq_box_in_W y hy_mid s hs').1]
      exact hbelow s hs
    have hc_zero : ∀ c : Fin m,
        Φ_om (k_aux c) (y, s₁) (e16m (Sum.inl (α, β))) = 0 := by
      intro c
      let u_const : ℝ → Fin (16 + m) → ℝ := fun _ => basisVecFin (16 + m) (k_aux c)
      have hinit_c : Φ_om (k_aux c) (y, s_m2) = u_const s_m2 := hΦ_om_init (k_aux c) y hy_ode2
      have hu_const_ode : ∀ s ∈ Ioo (-δ_ode2) s_hi, ∀ i : Fin (16 + m),
          HasDerivAt (fun τ => u_const τ i) (∑ j : Fin (16 + m), A_om (y, s) i j * u_const s j) s := by
        intro s hs i
        have hs_mid : s ∈ Ioo (-δ) δ :=
          ⟨by linarith [hs.1, hδ_ode2_lt], by linarith [hs.2, hs_hi_lt, hδ_ode2_lt]⟩
        have hxs_W1 : γ_geod4 0 y s ∈ stationaryCylinder4 W := by
          simpa [γ_geod4, stationaryCylinder4] using (hq_box_in_W y hy_mid s hs_mid).1
        have hsum0 : ∑ j : Fin (16 + m), A_om (y, s) i j * u_const s j = 0 := by
          dsimp [u_const]
          rw [Finset.sum_eq_single (k_aux c)]
          · simp only [basisVecFin, ↓reduceIte, mul_one]; dsimp [A_om, k_aux]
            cases e16m.symm i with
            | inl ab =>
              rcases ab with ⟨u, v⟩; rw [e16m.symm_apply_apply]
              exact hb_om_zero_sub c _ hxs_W1 (hsub_f_lt s hs) u v
            | inr _ => rfl
          · intro j _ hj; simp [basisVecFin, hj]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsum0]; exact hasDerivAt_const s _
      have hA_cont : ∀ i j : Fin (16 + m),
          ContinuousOn (fun s => A_om (y, s) i j) (Ioo (-δ_ode2) s_hi) := fun i j =>
        (hA_om_cd i j).continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun s hs =>
          ⟨hy_mid, ⟨by linarith [hs.1, hδ_ode2_lt], by linarith [hs.2, hs_hi_lt, hδ_ode2_lt]⟩⟩
      have hsm2_in : s_m2 ∈ Ioo (-δ_ode2) s_hi :=
        ⟨hs_m2_mem.1, lt_of_le_of_lt (le_max_left _ _) hs_hi_gt⟩
      have hs1_in : s₁ ∈ Ioo (-δ_ode2) s_hi :=
        ⟨hs₁.1, lt_of_le_of_lt (le_max_right _ _) hs_hi_gt⟩
      have hi_eq := congr_fun (linear_ode_fin_unique_on_Ioo hsm2_in hA_cont hinit_c
        (fun s hs i => hΦ_om_ode (k_aux c) y hy_ode2 s ⟨hs.1, lt_trans hs.2 hs_hi_lt⟩ i)
        hu_const_ode s₁ hs1_in) (e16m (Sum.inl (α, β)))
      have hne : e16m (Sum.inl (α, β)) ≠ k_aux c := fun h => Sum.inl_ne_inr (e16m.injective h)
      dsimp [u_const] at hi_eq; rw [hi_eq]; simp [basisVecFin, hne]
    change ∑ c : Fin m, expMatFin C_mat (x 0 - t_sp (spatialProj4 x)) a c *
        Φ_om (k_aux c) (y, s₁) (e16m (Sum.inl (α, β))) = 0
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [hc_zero c, mul_zero]
  have htransport_zero :
      ∀ (N : ℕ) (u : Fin N → Vec4 → ℝ) (A : Vec4 → Fin N → Fin N → ℝ),
        (∀ i : Fin N, DifferentiableOn ℝ (u i) (stationaryCylinder4 W_loc)) →
        (∀ i j : Fin N, ContinuousOn (fun x => A x i j) (stationaryCylinder4 W_loc)) →
        (∀ x ∈ stationaryCylinder4 W_loc, f x < f p₀ → ∀ i : Fin N, u i x = 0) →
        (∀ x ∈ stationaryCylinder4 W_loc, ∀ i : Fin N,
          dirDeriv4 (u i) x (L_all x) = ∑ j : Fin N, A x i j * u j x) →
        ∀ x ∈ stationaryCylinder4 W_loc, ∀ i : Fin N, u i x = 0 := by
    intro N u A hu_diff hA_cont hu_sub hu_ode x hx i
    have hUW_loc_open : IsOpen (stationaryCylinder4 W_loc) :=
      isOpen_stationaryCylinder4 hW_loc_open
    let q := spatialProj4 x
    have hq_W : q ∈ W_loc := hx
    let y := (pairG q).1
    let s₁ := (pairG q).2
    have hy : y ∈ ball (0 : Fin 2 → ℝ) r_y := hq_W.2.1
    have hs₁ : s₁ ∈ Ioo (-δ_ode2) δ_ode2 := hq_W.2.2
    have hy_ode2 : y ∈ ball (0 : Fin 2 → ℝ) r_ode2 :=
      mem_ball.mpr (lt_of_lt_of_le (mem_ball.mp hy) hr_y_le_ode2)
    have hy_mid : y ∈ ball (0 : Fin 2 → ℝ) r := hball_ode2 hy_ode2
    let t₀ : ℝ := x 0 - t_geod (y, s₁)
    have hγ_Wloc : ∀ s ∈ Ioo (-δ_ode2) δ_ode2, γ_geod4 t₀ y s ∈ stationaryCylinder4 W_loc :=
      fun s hs => by simpa [γ_geod4, stationaryCylinder4] using (hq_box_in_Wloc y hy s hs).1
    have hγ_cont : ContinuousOn (fun s : ℝ => γ_geod4 t₀ y s) (Ioo (-δ_ode2) δ_ode2) := by
      rw [continuousOn_pi]
      intro μ s hs
      have hs' : s ∈ Ioo (-δ) δ := Ioo_subset_Ioo (neg_le_neg hδ_ode2_lt.le) hδ_ode2_lt.le hs
      exact (hγ_geod4_deriv t₀ y hy_mid s hs' (coordCLM4 μ).differentiableAt).continuousAt.continuousWithinAt
    let u_s : ℝ → Fin N → ℝ := fun s k => u k (γ_geod4 t₀ y s)
    let A_s : ℝ → Fin N → Fin N → ℝ := fun s k l => A (γ_geod4 t₀ y s) k l
    have hA_s_cont : ∀ k l : Fin N, ContinuousOn (fun s => A_s s k l) (Ioo (-δ_ode2) δ_ode2) :=
      fun k l => (hA_cont k l).comp hγ_cont hγ_Wloc
    have hu_s_init : u_s s_m2 = fun _ => 0 := by
      ext k; dsimp [u_s]
      have hf_lt : f (γ_geod4 t₀ y s_m2) < f p₀ := by
        dsimp [γ_geod4]; rw [hf_time _ (hq_box_in_W y hy_mid s_m2 hs_m2_d1).1]
        have hy_sm2 : dist y 0 < r_sm2 :=
          lt_trans (lt_of_lt_of_le (mem_ball.mp hy) (min_le_right _ _)) (half_lt_self hr_sm2_pos)
        exact hr_sm2_lt hy_sm2
      exact hu_sub _ (hγ_Wloc s_m2 hs_m2_mem) hf_lt k
    have hu_s_ode : ∀ s ∈ Ioo (-δ_ode2) δ_ode2, ∀ k : Fin N,
        HasDerivAt (fun τ => u_s τ k) (∑ l : Fin N, A_s s k l * u_s s l) s := by
      intro s hs k
      have hs_d0 : s ∈ Ioo (-δ) δ := Ioo_subset_Ioo (neg_le_neg hδ_ode2_lt.le) hδ_ode2_lt.le hs
      have hdiff : DifferentiableAt ℝ (u k) (γ_geod4 t₀ y s) :=
        (hu_diff k).differentiableAt (hUW_loc_open.mem_nhds (hγ_Wloc s hs))
      have hd := hγ_geod4_deriv t₀ y hy_mid s hs_d0 hdiff
      rwa [hu_ode _ (hγ_Wloc s hs) k] at hd
    have hu0_ode : ∀ s ∈ Ioo (-δ_ode2) δ_ode2, ∀ k : Fin N,
        HasDerivAt (fun _ : ℝ => (0 : ℝ)) (∑ l : Fin N, A_s s k l * (0 : ℝ)) s := by
      intro s _ _; simp only [mul_zero, Finset.sum_const_zero]; exact hasDerivAt_const s 0
    have heq0 := linear_ode_fin_unique_on_Ioo hs_m2_mem hA_s_cont hu_s_init
      hu_s_ode hu0_ode s₁ hs₁
    have hqb_ys1 : q_box (y, s₁) = q := hleft q hq_W.1
    have hγ_s1 : γ_geod4 t₀ y s₁ = x := by
      dsimp [γ_geod4, t₀]; rw [hqb_ys1, sub_add_cancel]; exact spacetimePoint4_eta x
    have hi0 := congr_fun heq0 i
    dsimp [u_s] at hi0; rwa [hγ_s1] at hi0
  exact ⟨W_loc, T, hW_loc_open, hq0_Wloc, hW_loc_sub, hωs_cd, hωs_eqv,
    hωs_agree, hωs_transport, htransport_zero⟩

/-! ### The two blocks of the Jacobi system -/

/-- The same matrix acts on the initial Killing jet and its continuation.
The first four rows recover the covariant derivative, the other four
encode the curvature term in the Jacobi equation. -/
private def jacobiMatrix4 (e : Fin 4 ⊕ Fin 4 ≃ Fin 8)
    (g : Sym2Field4) (L : VecField4) (x : Vec4) (i j : Fin 8) : ℝ :=
  match e.symm i, e.symm j with
  | Sum.inl μ, Sum.inl ν => ∑ β : Fin 4, L x β * christoffel4 g x ν β μ
  | Sum.inl μ, Sum.inr ν => if ν = μ then 1 else 0
  | Sum.inr μ, Sum.inl ν =>
      ∑ α : Fin 4, ∑ β : Fin 4, ∑ ρ : Fin 4,
        L x α * L x β * riemannLow4 g x μ β α ρ * (g x)⁻¹ ρ ν
  | Sum.inr μ, Sum.inr ν => ∑ α : Fin 4, L x α * christoffel4 g x ν α μ

private lemma jacobiMatrix4_first (e : Fin 4 ⊕ Fin 4 ≃ Fin 8)
    (g : Sym2Field4) (L : VecField4) (x : Vec4) (μ : Fin 4) (w : Fin 8 → ℝ) :
    (∑ i, jacobiMatrix4 e g L x (e (.inl μ)) i * w i) =
      (∑ β : Fin 4, L x β * ∑ ν : Fin 4, christoffel4 g x ν β μ * w (e (.inl ν))) +
        w (e (.inr μ)) := by
  rw [← e.sum_comp, Fintype.sum_sum_type]
  simp only [jacobiMatrix4, e.symm_apply_apply]
  congr 1
  · simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  · simp

private lemma jacobiMatrix4_second (e : Fin 4 ⊕ Fin 4 ≃ Fin 8)
    (g : Sym2Field4) (L : VecField4) (x : Vec4) (μ : Fin 4) (w : Fin 8 → ℝ) :
    (∑ i, jacobiMatrix4 e g L x (e (.inr μ)) i * w i) =
      (∑ α : Fin 4, ∑ β : Fin 4, ∑ ρ : Fin 4,
        L x α * L x β * riemannLow4 g x μ β α ρ *
          ∑ ν : Fin 4, (g x)⁻¹ ρ ν * w (e (.inl ν))) +
      (∑ ν : Fin 4, (∑ α : Fin 4, L x α * christoffel4 g x ν α μ) *
        w (e (.inr ν))) := by
  rw [← e.sum_comp, Fintype.sum_sum_type]
  simp only [jacobiMatrix4, e.symm_apply_apply]
  congr 1
  simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun β _ => Finset.sum_comm

/-- Transverse 4D geodesic flowbox extension of an `m`-tuple of Killing vector fields
`Z_neg : Fin m → VecField4` satisfying `[T, Z_neg a] = ∑_b C_mat a b • Z_neg b` across
`{f = f(0, q₀)}` via the 4D Jacobi ODE `(2.3)` and auxiliary skew-2-form transport `(2.9)`. -/
lemma exists_coupled_flowbox_candidates4
    {m : ℕ} (C_mat : Matrix (Fin m) (Fin m) ℝ)
    {W_amb V_f W_neg : Set Vec3}
    (hW_amb : IsOpen W_amb) (hV_f : IsOpen V_f) (hW_neg : IsOpen W_neg)
    (hV_f_sub : V_f ⊆ W_amb) (hW_neg_sub : W_neg ⊆ V_f)
    {g : Sym2Field4}
    (hg : IsSmoothLorentzianMetric4 g (stationaryCylinder4 W_amb))
    (hT_kill : IsKillingField4 stationaryVec4 g (stationaryCylinder4 W_amb))
    {q₀ : Vec3} (hq₀ : q₀ ∈ V_f)
    {f : Vec4 → ℝ}
    (hf_cd : ContDiffOn ℝ (⊤ : ℕ∞) f (stationaryCylinder4 V_f))
    (hf_stat : ∀ x ∈ stationaryCylinder4 V_f, dirDeriv4 f x (stationaryVec4 x) = 0)
    (hf_grad : ∃ μ : Fin 4, pderiv4 μ f (spacetimePoint4 0 q₀) ≠ 0)
    (hsub_neg : ∀ q ∈ V_f, f (spacetimePoint4 0 q) < f (spacetimePoint4 0 q₀) → q ∈ W_neg)
    {Z_neg : Fin m → VecField4}
    (hZ_kill : ∀ a : Fin m, IsKillingField4 (Z_neg a) g (stationaryCylinder4 W_neg))
    (hZ_comm : ∀ (a : Fin m), ∀ x ∈ stationaryCylinder4 W_neg, ∀ μ : Fin 4,
      lieBracket4 stationaryVec4 (Z_neg a) x μ = ∑ b : Fin m, C_mat a b * Z_neg b x μ) :
    ∃ (W_loc : Set Vec3) (L : VecField4) (Z_ext : Fin m → VecField4)
      (ω_skew : Fin m → Sym2Field4),
      IsOpen W_loc ∧ q₀ ∈ W_loc ∧ W_loc ⊆ V_f ∧
      (∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => L x μ) (stationaryCylinder4 W_loc)) ∧
      (∀ (a : Fin m) (μ : Fin 4),
        ContDiffOn ℝ (⊤ : ℕ∞) (fun x => Z_ext a x μ) (stationaryCylinder4 W_loc)) ∧
      (∀ (a : Fin m) (α β : Fin 4),
        ContDiffOn ℝ (⊤ : ℕ∞) (fun x => ω_skew a x α β) (stationaryCylinder4 W_loc)) ∧
      (∀ q ∈ W_loc, ∀ t : ℝ, L (spacetimePoint4 t q) = L (spacetimePoint4 0 q)) ∧
      (∀ μ : Fin 4, IsExpEquivariantFamily4 C_mat W_loc (fun a x => Z_ext a x μ)) ∧
      (∀ α β : Fin 4, IsExpEquivariantFamily4 C_mat W_loc (fun a x => ω_skew a x α β)) ∧
      (∀ x ∈ stationaryCylinder4 W_loc, covDerivVec4 g L L x = 0) ∧
      (∀ a : Fin m, ∀ x ∈ stationaryCylinder4 W_loc,
        f x < f (spacetimePoint4 0 q₀) → Z_ext a x = Z_neg a x) ∧
      (∀ a : Fin m, ∀ x ∈ stationaryCylinder4 W_loc,
        f x < f (spacetimePoint4 0 q₀) → ∀ α β : Fin 4, ω_skew a x α β = 0) ∧
      (∀ a : Fin m, ∀ x ∈ stationaryCylinder4 W_loc,
        ∀ α β : Fin 4, ω_skew a x β α = -ω_skew a x α β) ∧
      (∀ a : Fin m, ∀ x ∈ stationaryCylinder4 W_loc, ∀ μ : Fin 4,
        ∑ α : Fin 4, ∑ β : Fin 4, L x α * L x β * covDeriv2Covec4 g (Z_ext a) x α β μ =
          ∑ α : Fin 4, ∑ β : Fin 4, ∑ ρ : Fin 4,
            L x α * L x β * riemannLow4 g x μ β α ρ * Z_ext a x ρ) ∧
      (∀ a : Fin m, ∀ x ∈ stationaryCylinder4 W_loc, ∀ α β : Fin 4,
        covDerivSym2Along4 g (L x) (ω_skew a) x α β =
          ∑ ρ : Fin 4,
            (lieDerivMetric4 (Z_ext a) g x α ρ * covDerivVecSlot4 g L x ρ β -
             lieDerivMetric4 (Z_ext a) g x β ρ * covDerivVecSlot4 g L x ρ α)) ∧
      (∀ (N : ℕ) (u : Fin N → Vec4 → ℝ) (A : Vec4 → Fin N → Fin N → ℝ),
        (∀ i : Fin N, DifferentiableOn ℝ (u i) (stationaryCylinder4 W_loc)) →
        (∀ i j : Fin N, ContinuousOn (fun x => A x i j) (stationaryCylinder4 W_loc)) →
        (∀ x ∈ stationaryCylinder4 W_loc,
          f x < f (spacetimePoint4 0 q₀) → ∀ i : Fin N, u i x = 0) →
        (∀ x ∈ stationaryCylinder4 W_loc, ∀ i : Fin N,
          dirDeriv4 (u i) x (L x) = ∑ j : Fin N, A x i j * u j x) →
        ∀ x ∈ stationaryCylinder4 W_loc, ∀ i : Fin N, u i x = 0) ∧
      0 < dirDeriv4 f (spacetimePoint4 0 q₀) (L (spacetimePoint4 0 q₀)) := by
  let p₀ : Vec4 := spacetimePoint4 0 q₀
  have hUV_open : IsOpen (stationaryCylinder4 V_f) := isOpen_stationaryCylinder4 hV_f
  have hUW_amb_open : IsOpen (stationaryCylinder4 W_amb) := isOpen_stationaryCylinder4 hW_amb
  have hUW_neg_open : IsOpen (stationaryCylinder4 W_neg) := isOpen_stationaryCylinder4 hW_neg
  have hdet_amb : ∀ x ∈ stationaryCylinder4 W_amb, (g x).det ≠ 0 :=
    fun x hx => ne_of_lt (hg.lorentzian x hx).det_neg
  obtain ⟨hg_time, hginv_time, hchris_time, hriem_time⟩ :=
    stationary_metric_jets_time_indep hW_amb hg hT_kill
  have hf_time : ∀ q ∈ V_f, ∀ t : ℝ, f (spacetimePoint4 t q) = f (spacetimePoint4 0 q) :=
    fun q hq t => scalar_spacetimePoint4_eq_of_stationary hV_f (hf_cd.of_le (by simp)) hf_stat hq t
  have hZ_neg_eqv : ∀ μ : Fin 4,
      IsExpEquivariantFamily4 C_mat W_neg (fun a x => Z_neg a x μ) :=
    isExpEquivariant_of_lieBracket_stationary4 C_mat hW_neg
      (fun a μ => ((hZ_kill a).smooth μ).differentiableOn (by simp)) hZ_comm
  obtain ⟨V_q', Ψ, G, L_all, r_y1, δ₁, hV_q'_open, hq0_Vq', hVq'_sub_Vf,
      hr_y1_pos, hδ₁_pos, hΨ0, hGq0, hG_cd, hq_box_cd, hΨG_box, hΨG,
      hL_all_cd, hL_all_time, hL_all_geod, hΨ_s_deriv, hf_strict_mono, hLf_pos⟩ :=
    exists_stationary_transverse_geodesic_flowbox hW_amb hV_f hV_f_sub hg hT_kill hq₀
      hf_cd hf_stat hf_grad
  let q_box : (Fin 2 → ℝ) × ℝ → Vec3 := fun p => Ψ (mkFlowZ p.1 p.2)
  let pairG : Vec3 → (Fin 2 → ℝ) × ℝ := fun q => (projFlowY (G q), G q 2)
  have hpairG_cd : ContDiffOn ℝ (⊤ : ℕ∞) pairG V_q' :=
    (contDiff_projFlowY.comp_contDiffOn hG_cd).prodMk
      ((coordCLM3 2).contDiff.comp_contDiffOn hG_cd)
  have hq_box_maps_Vq' : MapsTo q_box (ball (0 : Fin 2 → ℝ) r_y1 ×ˢ Ioo (-δ₁) δ₁) V_q' :=
    fun p hp => (hΨG_box p.1 hp.1 p.2 hp.2).1
  have hq_box_maps_amb : MapsTo (fun p : (Fin 2 → ℝ) × ℝ => spacetimePoint4 0 (q_box p))
      (ball (0 : Fin 2 → ℝ) r_y1 ×ˢ Ioo (-δ₁) δ₁) (stationaryCylinder4 W_amb) :=
    fun _ hp => by simpa [stationaryCylinder4] using hV_f_sub (hVq'_sub_Vf (hq_box_maps_Vq' hp))
  have hx_Vq'_cd : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : (Fin 2 → ℝ) × ℝ => spacetimePoint4 0 (q_box p))
      (ball (0 : Fin 2 → ℝ) r_y1 ×ˢ Ioo (-δ₁) δ₁) :=
    contDiff_spacetimePoint4_zero.comp_contDiffOn hq_box_cd
  have hx_maps_Vq' : MapsTo (fun p : (Fin 2 → ℝ) × ℝ => spacetimePoint4 0 (q_box p))
      (ball (0 : Fin 2 → ℝ) r_y1 ×ˢ Ioo (-δ₁) δ₁) (stationaryCylinder4 V_q') :=
    fun _ hp => by simpa [stationaryCylinder4] using hq_box_maps_Vq' hp
  have hfbox : ContinuousOn (fun p => f (spacetimePoint4 0 (q_box p)))
      (ball (0 : Fin 2 → ℝ) r_y1 ×ˢ Ioo (-δ₁) δ₁) :=
    hf_cd.continuousOn.comp hx_Vq'_cd.continuousOn
      (fun p hp => stationaryCylinder4_mono hVq'_sub_Vf (hx_maps_Vq' hp))
  have hqbox_zero : q_box (0, 0) = q₀ := by
    have hmk0 : mkFlowZ 0 0 = 0 := by ext k; fin_cases k <;> rfl
    dsimp [q_box]; rw [hmk0, hΨ0]
  -- Step 0: Smooth 4D geodesic time coordinate `t_geod(y, s)` with `dt_geod/ds = L_all(0, q_box(y, s)) 0`
  let A_time : (Fin 2 → ℝ) × ℝ → Fin 2 → Fin 2 → ℝ :=
    fun p i j =>
      if i = 0 ∧ j = 1 then L_all (spacetimePoint4 0 (q_box p)) 0 else 0
  have hA_time_cd : ∀ i j : Fin 2,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p => A_time p i j)
        (ball (0 : Fin 2 → ℝ) r_y1 ×ˢ Ioo (-δ₁) δ₁) := by
    intro i j; dsimp only [A_time]
    split_ifs
    · exact (hL_all_cd 0).comp hx_Vq'_cd hx_maps_Vq'
    · exact contDiffOn_const
  obtain ⟨r_ode0, δ_ode0, hr_ode0_pos, hδ_ode0_pos, hδ_ode0_lt, hball_ode0, hfund0⟩ :=
    exists_smooth_linear_ode_fundamental_fin isOpen_ball (mem_ball_self hr_y1_pos)
      hδ₁_pos hA_time_cd
  have h0_mem_d0 : (0 : ℝ) ∈ Ioo (-δ_ode0) δ_ode0 := ⟨by linarith, by linarith⟩
  obtain ⟨Φ_t, hΦ_t_cd, hΦ_t_init, hΦ_t_ode⟩ :=
    hfund0 δ_ode0 0 hδ_ode0_pos le_rfl h0_mem_d0
  let t_geod : (Fin 2 → ℝ) × ℝ → ℝ := fun p => Φ_t 1 p 0
  have ht_geod_cd : ContDiffOn ℝ (⊤ : ℕ∞) t_geod
      (ball (0 : Fin 2 → ℝ) r_ode0 ×ˢ Ioo (-δ_ode0) δ_ode0) := hΦ_t_cd 1 0
  have hΦ_t_one : ∀ y ∈ ball (0 : Fin 2 → ℝ) r_ode0, ∀ s ∈ Ioo (-δ_ode0) δ_ode0,
      Φ_t 1 (y, s) 1 = 1 := by
    intro y hy s hs
    have hu1 : ∀ τ ∈ Ioo (-δ_ode0) δ_ode0, ∀ _ : Fin 1,
        HasDerivAt (fun r => Φ_t 1 (y, r) 1) (∑ _ : Fin 1, (0 : ℝ) * Φ_t 1 (y, τ) 1) τ := by
      intro τ hτ _
      have hd := hΦ_t_ode 1 y hy τ hτ 1
      refine hd.congr_deriv ?_
      simp [A_time]
    have hu2 : ∀ τ ∈ Ioo (-δ_ode0) δ_ode0, ∀ _ : Fin 1,
        HasDerivAt (fun _ : ℝ => (1 : ℝ)) (∑ _ : Fin 1, (0 : ℝ) * (1 : ℝ)) τ := by
      intro τ _ _; simp; exact hasDerivAt_const τ 1
    have hinit : (fun _ : Fin 1 => Φ_t 1 (y, 0) 1) = fun _ : Fin 1 => (1 : ℝ) := by
      ext _; rw [hΦ_t_init 1 y hy]; simp [basisVecFin]
    exact congr_fun (linear_ode_fin_unique_on_Ioo h0_mem_d0
      (fun _ _ => continuousOn_const) hinit hu1 hu2 s hs) 0
  have ht_geod_deriv : ∀ y ∈ ball (0 : Fin 2 → ℝ) r_ode0, ∀ s ∈ Ioo (-δ_ode0) δ_ode0,
      HasDerivAt (fun τ => t_geod (y, τ)) (L_all (spacetimePoint4 0 (q_box (y, s))) 0) s := by
    intro y hy s hs
    have hd := hΦ_t_ode 1 y hy s hs 0
    refine hd.congr_deriv ?_
    rw [Fin.sum_univ_two]
    simp [A_time, hΦ_t_one y hy s hs]
  let γ_geod4 : ℝ → (Fin 2 → ℝ) → ℝ → Vec4 :=
    fun t₀ y s => spacetimePoint4 (t₀ + t_geod (y, s)) (q_box (y, s))
  have hγ_geod4_deriv : ∀ (t₀ : ℝ), ∀ y ∈ ball (0 : Fin 2 → ℝ) r_ode0,
      ∀ s ∈ Ioo (-δ_ode0) δ_ode0, ∀ {h : Vec4 → ℝ},
        DifferentiableAt ℝ h (γ_geod4 t₀ y s) →
        HasDerivAt (fun τ => h (γ_geod4 t₀ y τ))
          (dirDeriv4 h (γ_geod4 t₀ y s) (L_all (γ_geod4 t₀ y s))) s := by
    intro t₀ y hy s hs h hh_diff
    have hy_y1 : y ∈ ball (0 : Fin 2 → ℝ) r_y1 := hball_ode0 hy
    have hs_d1 : s ∈ Ioo (-δ₁) δ₁ :=
      ⟨by linarith [hs.1, hδ_ode0_lt], by linarith [hs.2, hδ_ode0_lt]⟩
    have hcurve : ∀ α : Fin 4,
        HasDerivAt (fun τ => γ_geod4 t₀ y τ α) (L_all (γ_geod4 t₀ y s) α) s := by
      intro α
      have hL_eq : L_all (γ_geod4 t₀ y s) = L_all (spacetimePoint4 0 (q_box (y, s))) :=
        hL_all_time (q_box (y, s)) (t₀ + t_geod (y, s))
      rw [hL_eq]
      refine Fin.cases ?_ ?_ α
      · simpa [γ_geod4, spacetimePoint4] using (ht_geod_deriv y hy s hs).const_add t₀
      · intro i
        simpa [γ_geod4, spacetimePoint4] using hΨ_s_deriv y hy_y1 s hs_d1 i
    exact hasDerivAt_comp_vec4_curve hh_diff hcurve
  -- Step 1: 8-component Jacobi candidate `Z_ext : Fin m → VecField4`
  let e8 : Fin 4 ⊕ Fin 4 ≃ Fin 8 := finSumFinEquiv
  let A_jac := fun p => jacobiMatrix4 e8 g L_all (spacetimePoint4 0 (q_box p))
  have hA_time : ∀ q ∈ W_amb, ∀ t,
      jacobiMatrix4 e8 g L_all (spacetimePoint4 0 q) =
      jacobiMatrix4 e8 g L_all (spacetimePoint4 t q) := by
    intro q hq t
    funext i j
    unfold jacobiMatrix4
    simp only [hL_all_time q t, hginv_time q hq t, hchris_time q hq t, hriem_time q hq t]
  have hsub_0_1 : ball (0 : Fin 2 → ℝ) r_ode0 ×ˢ Ioo (-δ_ode0) δ_ode0 ⊆
      ball (0 : Fin 2 → ℝ) r_y1 ×ˢ Ioo (-δ₁) δ₁ := fun p hp =>
    ⟨hball_ode0 hp.1, ⟨by linarith [hp.2.1, hδ_ode0_lt], by linarith [hp.2.2, hδ_ode0_lt]⟩⟩
  have hA_jac_cd : ∀ i j : Fin 8,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p => A_jac p i j)
        (ball (0 : Fin 2 → ℝ) r_ode0 ×ˢ Ioo (-δ_ode0) δ_ode0) := by
    intro i j
    have hx_cd := hx_Vq'_cd.mono hsub_0_1
    have h_Vq' : MapsTo (fun p : (Fin 2 → ℝ) × ℝ => spacetimePoint4 0 (q_box p))
        (ball (0 : Fin 2 → ℝ) r_ode0 ×ˢ Ioo (-δ_ode0) δ_ode0) (stationaryCylinder4 V_q') :=
      fun _ hp => hx_maps_Vq' (hsub_0_1 hp)
    have h_amb : MapsTo (fun p : (Fin 2 → ℝ) × ℝ => spacetimePoint4 0 (q_box p))
        (ball (0 : Fin 2 → ℝ) r_ode0 ×ˢ Ioo (-δ_ode0) δ_ode0) (stationaryCylinder4 W_amb) :=
      fun _ hp => hq_box_maps_amb (hsub_0_1 hp)
    dsimp only [A_jac, jacobiMatrix4]
    cases e8.symm i with
    | inl μ =>
      cases e8.symm j with
      | inl ν =>
        dsimp only
        exact ContDiffOn.sum fun β _ =>
          ((hL_all_cd β).comp hx_cd h_Vq').mul
            ((contDiffOn_christoffel4 hUW_amb_open hg.smooth hdet_amb ν β μ).comp hx_cd h_amb)
      | inr _ => dsimp only; exact contDiffOn_const
    | inr μ =>
      cases e8.symm j with
      | inl ν =>
        dsimp only
        exact ContDiffOn.sum fun α _ => ContDiffOn.sum fun β _ => ContDiffOn.sum fun ρ _ =>
          ((((hL_all_cd α).comp hx_cd h_Vq').mul
            ((hL_all_cd β).comp hx_cd h_Vq')).mul
            ((contDiffOn_riemannLow4 hUW_amb_open hg.smooth hdet_amb μ β α ρ).comp hx_cd h_amb)).mul
            ((contDiffOn_matrix_inv_entry4 hUW_amb_open hg.smooth hdet_amb ρ ν).comp hx_cd h_amb)
      | inr ν =>
        dsimp only
        exact ContDiffOn.sum fun α _ =>
          ((hL_all_cd α).comp hx_cd h_Vq').mul
            ((contDiffOn_christoffel4 hUW_amb_open hg.smooth hdet_amb ν α μ).comp hx_cd h_amb)
  obtain ⟨r_ode1, δ_ode1, hr_ode1_pos, hδ_ode1_pos, hδ_ode1_lt, hball_ode1, hfund1⟩ :=
    exists_smooth_linear_ode_fundamental_fin isOpen_ball (mem_ball_self hr_ode0_pos)
      hδ_ode0_pos hA_jac_cd
  let s_m1 : ℝ := -δ_ode1 / 2
  have hs_m1_mem : s_m1 ∈ Ioo (-δ_ode1) δ_ode1 :=
    ⟨by dsimp [s_m1]; linarith, by dsimp [s_m1]; linarith⟩
  have hs_m1_d0 : s_m1 ∈ Ioo (-δ_ode0) δ_ode0 :=
    ⟨by linarith [hs_m1_mem.1, hδ_ode1_lt], by linarith [hs_m1_mem.2, hδ_ode1_lt]⟩
  have hs_m1_d1 : s_m1 ∈ Ioo (-δ₁) δ₁ :=
    ⟨by linarith [hs_m1_d0.1, hδ_ode0_lt], by linarith [hs_m1_d0.2, hδ_ode0_lt]⟩
  obtain ⟨Φ_jac, hΦ_jac_cd, hΦ_jac_init, hΦ_jac_ode⟩ :=
    hfund1 δ_ode1 s_m1 hδ_ode1_pos le_rfl hs_m1_mem
  obtain ⟨r_sm1, hr_sm1_pos, hr_sm1_lt⟩ :=
    exists_negative_slice hfbox hr_y1_pos (hf_strict_mono 0 (mem_ball_self hr_y1_pos)) hs_m1_d1
      (by dsimp [s_m1]; linarith) (show f (spacetimePoint4 0 (q_box (0, 0))) = f p₀ by rw [hqbox_zero])
  let r_y_mid : ℝ := min r_ode1 (r_sm1 / 2)
  have hr_y_mid_pos : 0 < r_y_mid := lt_min hr_ode1_pos (half_pos hr_sm1_pos)
  have hr_y_mid_le_ode1 : r_y_mid ≤ r_ode1 := min_le_left _ _
  have hball_mid_ode0 : ball (0 : Fin 2 → ℝ) r_y_mid ⊆ ball (0 : Fin 2 → ℝ) r_ode0 :=
    fun _ hy => hball_ode1 (mem_ball.mpr (lt_of_lt_of_le (mem_ball.mp hy) hr_y_mid_le_ode1))
  have hball_mid_y1 : ball (0 : Fin 2 → ℝ) r_y_mid ⊆ ball (0 : Fin 2 → ℝ) r_y1 :=
    fun _ hy => hball_ode0 (hball_mid_ode0 hy)
  have hsm1_in_Wneg : ∀ y ∈ ball (0 : Fin 2 → ℝ) r_y_mid, q_box (y, s_m1) ∈ W_neg := by
    intro y hy
    have hlt_sm1 : dist y 0 < r_sm1 :=
      lt_trans (lt_of_lt_of_le (mem_ball.mp hy) (min_le_right _ _)) (half_lt_self hr_sm1_pos)
    exact hsub_neg (q_box (y, s_m1))
      (hVq'_sub_Vf (hq_box_maps_Vq' ⟨hball_mid_y1 hy, hs_m1_d1⟩)) (hr_sm1_lt hlt_sm1)
  have hU_neg_sub_amb : stationaryCylinder4 W_neg ⊆ stationaryCylinder4 W_amb :=
    stationaryCylinder4_mono (hW_neg_sub.trans hV_f_sub)
  have hZ_low_cd : ∀ (c : Fin m) (μ : Fin 4),
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z => covectorLower4 g (Z_neg c) z μ)
        (stationaryCylinder4 W_neg) :=
    fun c μ => ContDiffOn.sum fun ρ _ =>
      ((hg.smooth μ ρ).mono hU_neg_sub_amb).mul ((hZ_kill c).smooth ρ)
  have hZ_cov_cd : ∀ (c : Fin m) (β μ : Fin 4),
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z => covDerivCovec4 g (Z_neg c) z β μ)
        (stationaryCylinder4 W_neg) := by
    intro c β μ; unfold covDerivCovec4
    exact (contDiffOn_pderiv4_top β hUW_neg_open (hZ_low_cd c μ)).sub
      (ContDiffOn.sum fun σ _ =>
        ((contDiffOn_christoffel4 hUW_amb_open hg.smooth hdet_amb σ β μ).mono hU_neg_sub_amb).mul
          (hZ_low_cd c σ))
  let w_neg8_pt : Fin m → Vec4 → Fin 8 → ℝ :=
    fun c x k =>
      match e8.symm k with
      | Sum.inl μ => covectorLower4 g (Z_neg c) x μ
      | Sum.inr μ => ∑ β : Fin 4, L_all x β * covDerivCovec4 g (Z_neg c) x β μ
  let w_sol8 : Fin m → (Fin 2 → ℝ) × ℝ → Fin 8 → ℝ :=
    fun c p i => ∑ k : Fin 8, w_neg8_pt c (γ_geod4 0 p.1 s_m1) k * Φ_jac k p i
  have hw_sol8_cd : ∀ (c : Fin m) (i : Fin 8),
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p => w_sol8 c p i)
        (ball (0 : Fin 2 → ℝ) r_y_mid ×ˢ Ioo (-δ_ode1) δ_ode1) := by
    intro c i
    have hp_sm1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : (Fin 2 → ℝ) × ℝ => (p.1, s_m1)) :=
      contDiff_fst.prodMk contDiff_const
    have hp_maps0 : MapsTo (fun p : (Fin 2 → ℝ) × ℝ => (p.1, s_m1))
        (ball (0 : Fin 2 → ℝ) r_y_mid ×ˢ Ioo (-δ_ode1) δ_ode1)
        (ball (0 : Fin 2 → ℝ) r_ode0 ×ˢ Ioo (-δ_ode0) δ_ode0) :=
      fun p hp => ⟨hball_mid_ode0 hp.1, hs_m1_d0⟩
    have hp_maps1 : MapsTo (fun p : (Fin 2 → ℝ) × ℝ => (p.1, s_m1))
        (ball (0 : Fin 2 → ℝ) r_y_mid ×ˢ Ioo (-δ_ode1) δ_ode1)
        (ball (0 : Fin 2 → ℝ) r_y1 ×ˢ Ioo (-δ₁) δ₁) :=
      fun p hp => ⟨hball_mid_y1 hp.1, hs_m1_d1⟩
    have hγ_sm1_cd : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : (Fin 2 → ℝ) × ℝ => γ_geod4 0 p.1 s_m1)
        (ball (0 : Fin 2 → ℝ) r_y_mid ×ˢ Ioo (-δ_ode1) δ_ode1) := by
      have ht_cd : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun p : (Fin 2 → ℝ) × ℝ => (0 : ℝ) + t_geod (p.1, s_m1))
          (ball (0 : Fin 2 → ℝ) r_y_mid ×ˢ Ioo (-δ_ode1) δ_ode1) :=
        contDiffOn_const.add (ht_geod_cd.comp hp_sm1.contDiffOn hp_maps0)
      have hq_cd : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun p : (Fin 2 → ℝ) × ℝ => q_box (p.1, s_m1))
          (ball (0 : Fin 2 → ℝ) r_y_mid ×ˢ Ioo (-δ_ode1) δ_ode1) :=
        hq_box_cd.comp hp_sm1.contDiffOn hp_maps1
      rw [contDiffOn_pi]; intro μ; refine Fin.cases ?_ ?_ μ
      · exact ht_cd
      · intro l; exact ((coordCLM3 l).contDiff.comp_contDiffOn hq_cd)
    have hγ_maps_Wneg : MapsTo (fun p : (Fin 2 → ℝ) × ℝ => γ_geod4 0 p.1 s_m1)
        (ball (0 : Fin 2 → ℝ) r_y_mid ×ˢ Ioo (-δ_ode1) δ_ode1) (stationaryCylinder4 W_neg) :=
      fun p hp => by simpa [γ_geod4, stationaryCylinder4] using hsm1_in_Wneg p.1 hp.1
    have hγ_maps_Vq' : MapsTo (fun p : (Fin 2 → ℝ) × ℝ => γ_geod4 0 p.1 s_m1)
        (ball (0 : Fin 2 → ℝ) r_y_mid ×ˢ Ioo (-δ_ode1) δ_ode1) (stationaryCylinder4 V_q') :=
      fun p hp => by simpa [γ_geod4, stationaryCylinder4] using hq_box_maps_Vq' (hp_maps1 hp)
    have hsub_box : ball (0 : Fin 2 → ℝ) r_y_mid ×ˢ Ioo (-δ_ode1) δ_ode1 ⊆
        ball (0 : Fin 2 → ℝ) r_ode1 ×ˢ Ioo (-δ_ode1) δ_ode1 :=
      fun p hp => ⟨mem_ball.mpr (lt_of_lt_of_le (mem_ball.mp hp.1) hr_y_mid_le_ode1), hp.2⟩
    refine ContDiffOn.sum fun k _ => ?_
    have hw_k_cd : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : (Fin 2 → ℝ) × ℝ => w_neg8_pt c (γ_geod4 0 p.1 s_m1) k)
        (ball (0 : Fin 2 → ℝ) r_y_mid ×ˢ Ioo (-δ_ode1) δ_ode1) := by
      dsimp only [w_neg8_pt]
      cases e8.symm k with
      | inl μ => dsimp only; exact (hZ_low_cd c μ).comp hγ_sm1_cd hγ_maps_Wneg
      | inr μ =>
        dsimp only
        exact ContDiffOn.sum fun β _ =>
          ((hL_all_cd β).comp hγ_sm1_cd hγ_maps_Vq').mul
            ((hZ_cov_cd c β μ).comp hγ_sm1_cd hγ_maps_Wneg)
    exact hw_k_cd.mul ((hΦ_jac_cd k i).mono hsub_box)
  have hw_sol8_init : ∀ (c : Fin m), ∀ y ∈ ball (0 : Fin 2 → ℝ) r_y_mid,
      w_sol8 c (y, s_m1) = w_neg8_pt c (γ_geod4 0 y s_m1) := by
    intro c y hy
    have hy_ode : y ∈ ball (0 : Fin 2 → ℝ) r_ode1 :=
      mem_ball.mpr (lt_of_lt_of_le (mem_ball.mp hy) hr_y_mid_le_ode1)
    ext i; dsimp [w_sol8]; simp_rw [hΦ_jac_init _ y hy_ode]; simp [basisVecFin]
  have hw_sol8_ode : ∀ (c : Fin m), ∀ y ∈ ball (0 : Fin 2 → ℝ) r_y_mid,
      ∀ s ∈ Ioo (-δ_ode1) δ_ode1, ∀ i : Fin 8,
        HasDerivAt (fun τ => w_sol8 c (y, τ) i)
          (∑ j : Fin 8, A_jac (y, s) i j * w_sol8 c (y, s) j) s := by
    intro c y hy s hs i
    have hy_ode : y ∈ ball (0 : Fin 2 → ℝ) r_ode1 :=
      mem_ball.mpr (lt_of_lt_of_le (mem_ball.mp hy) hr_y_mid_le_ode1)
    have hd : HasDerivAt (fun τ => ∑ k : Fin 8, w_neg8_pt c (γ_geod4 0 y s_m1) k * Φ_jac k (y, τ) i)
        (∑ k : Fin 8, w_neg8_pt c (γ_geod4 0 y s_m1) k *
          (∑ j : Fin 8, A_jac (y, s) i j * Φ_jac k (y, s) j)) s :=
      HasDerivAt.fun_sum fun k _ => (hΦ_jac_ode k y hy_ode s hs i).const_mul _
    have hrhs : (∑ k : Fin 8, w_neg8_pt c (γ_geod4 0 y s_m1) k *
          (∑ j : Fin 8, A_jac (y, s) i j * Φ_jac k (y, s) j)) =
        ∑ j : Fin 8, A_jac (y, s) i j * w_sol8 c (y, s) j := by
      dsimp [w_sol8]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    rwa [hrhs] at hd
  let W_loc1 : Set Vec3 :=
    {q ∈ V_q' | pairG q ∈ ball (0 : Fin 2 → ℝ) r_y_mid ×ˢ Ioo (-δ_ode1) δ_ode1}
  have hW_loc1_open : IsOpen W_loc1 :=
    hpairG_cd.continuousOn.isOpen_inter_preimage hV_q'_open (isOpen_ball.prod isOpen_Ioo)
  have hW_loc1_sub_Vq' : W_loc1 ⊆ V_q' := fun _ hq => hq.1
  have hUW_loc1_open : IsOpen (stationaryCylinder4 W_loc1) :=
    isOpen_stationaryCylinder4 hW_loc1_open
  have hpair_zero : pairG q₀ = (0, 0) := by
    dsimp [pairG]; rw [hGq0]
    exact Prod.ext (by change projFlowY 0 = 0; ext j; fin_cases j <;> rfl) rfl
  have hq0_Wloc1 : q₀ ∈ W_loc1 := by
    refine ⟨hq0_Vq', ?_⟩
    rw [hpair_zero]
    exact ⟨mem_ball_self hr_y_mid_pos, ⟨by linarith, by linarith⟩⟩
  have hq_box_in_Wloc1 : ∀ y ∈ ball (0 : Fin 2 → ℝ) r_y_mid, ∀ s ∈ Ioo (-δ_ode1) δ_ode1,
      q_box (y, s) ∈ W_loc1 ∧ pairG (q_box (y, s)) = (y, s) := by
    intro y hy s hs
    have hy_y1 : y ∈ ball (0 : Fin 2 → ℝ) r_y1 := hball_mid_y1 hy
    have hs_d1 : s ∈ Ioo (-δ₁) δ₁ :=
      ⟨by linarith [hs.1, hδ_ode1_lt, hδ_ode0_lt], by linarith [hs.2, hδ_ode1_lt, hδ_ode0_lt]⟩
    obtain ⟨hq_Vq', hG_eq⟩ := hΨG_box y hy_y1 s hs_d1
    have hpair : pairG (q_box (y, s)) = (y, s) := by
      dsimp [pairG, q_box]; rw [hG_eq, projFlowY_mkFlowZ y s]; rfl
    exact ⟨⟨hq_Vq', by rw [hpair]; exact ⟨hy, hs⟩⟩, hpair⟩
  let t_sp : Vec3 → ℝ := fun q => t_geod (pairG q)
  have ht_sp_cd_W1 : ContDiffOn ℝ (⊤ : ℕ∞) t_sp W_loc1 := by
    have hsub : ball (0 : Fin 2 → ℝ) r_y_mid ×ˢ Ioo (-δ_ode1) δ_ode1 ⊆
        ball (0 : Fin 2 → ℝ) r_ode0 ×ˢ Ioo (-δ_ode0) δ_ode0 := fun p hp =>
      ⟨hball_mid_ode0 hp.1, ⟨by linarith [hp.2.1, hδ_ode1_lt], by linarith [hp.2.2, hδ_ode1_lt]⟩⟩
    exact (ht_geod_cd.mono hsub).comp (hpairG_cd.mono hW_loc1_sub_Vq') fun _ hq => hq.2
  let W8 (a : Fin m) (x : Vec4) (i : Fin 8) :=
    ∑ c : Fin m, expMatFin C_mat (x 0 - t_sp (spatialProj4 x)) a c *
      w_sol8 c (pairG (spatialProj4 x)) i
  let Ξ1 : Fin m → VecField4 := fun a x μ => W8 a x (e8 (.inl μ))
  let H_eta1 : Fin m → VecField4 := fun a x μ => W8 a x (e8 (.inr μ))
  let Z_ext1 : Fin m → VecField4 := fun a x ρ =>
    ∑ ν : Fin 4, (g x)⁻¹ ρ ν * Ξ1 a x ν
  have hW8_cd : ∀ (a : Fin m) (i : Fin 8),
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => W8 a x i) (stationaryCylinder4 W_loc1) :=
    fun a i => contDiffOn_of_exp_sub_spatial4 C_mat ht_sp_cd_W1
      (fun c => (hw_sol8_cd c i).comp (hpairG_cd.mono hW_loc1_sub_Vq') fun _ hq => hq.2) a
  have hΞ1_cd (a : Fin m) (μ : Fin 4) := hW8_cd a (e8 (.inl μ))
  have hZ_ext1_cd : ∀ (a : Fin m) (ρ : Fin 4),
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => Z_ext1 a x ρ) (stationaryCylinder4 W_loc1) := by
    intro a ρ
    have hsub_amb : stationaryCylinder4 W_loc1 ⊆ stationaryCylinder4 W_amb :=
      stationaryCylinder4_mono (hW_loc1_sub_Vq'.trans (hVq'_sub_Vf.trans hV_f_sub))
    exact ContDiffOn.sum fun ν _ =>
      ((contDiffOn_matrix_inv_entry4 hUW_amb_open hg.smooth hdet_amb ρ ν).mono hsub_amb).mul
        (hΞ1_cd a ν)
  have hZ_ext1_eqv : ∀ ρ : Fin 4,
      IsExpEquivariantFamily4 C_mat W_loc1 (fun a x => Z_ext1 a x ρ) := by
    intro ρ
    refine IsExpEquivariantFamily4.finset_sum Finset.univ fun ν _ => ?_
    exact (isExpEquivariant_of_exp_sub_spatial4 C_mat W_loc1 t_sp
      (fun c q => w_sol8 c (pairG q) (e8 (Sum.inl ν)))).mul_time_indep
      (fun q hq t => congr_fun (congr_fun
        (hginv_time q (hV_f_sub (hVq'_sub_Vf hq.1)) t) ρ) ν)
  have hcovLower_Z_ext1 : ∀ (a : Fin m), ∀ x ∈ stationaryCylinder4 W_loc1, ∀ μ : Fin 4,
      covectorLower4 g (Z_ext1 a) x μ = Ξ1 a x μ := by
    intro a x hx μ
    have hu : IsUnit (g x).det := isUnit_iff_ne_zero.mpr (hdet_amb x (hV_f_sub (hVq'_sub_Vf hx.1)))
    change (g x *ᵥ ((g x)⁻¹ *ᵥ Ξ1 a x)) μ = _
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
  -- Differentiation along a geodesic acts on the jet index. The matrix
  -- exponential acts on the family index, so the two actions commute.
  have hW8_dir : ∀ a, ∀ x ∈ stationaryCylinder4 W_loc1, ∀ i,
      dirDeriv4 (fun z => W8 a z i) x (L_all x) =
        ∑ j, jacobiMatrix4 e8 g L_all x i j * W8 a x j := by
    intro a x hx i
    let q := spatialProj4 x
    have hq_W1 : q ∈ W_loc1 := hx
    let y := projFlowY (G q)
    let s := G q 2
    have hy : y ∈ ball (0 : Fin 2 → ℝ) r_y_mid := hq_W1.2.1
    have hs : s ∈ Ioo (-δ_ode1) δ_ode1 := hq_W1.2.2
    have hqb_ys : q_box (y, s) = q := by
      dsimp [q_box, y, s]; rw [mkFlowZ_eta (G q), hΨG q hq_W1.1]
    let t₀ : ℝ := x 0 - t_geod (y, s)
    have hγ_at_s : γ_geod4 t₀ y s = x := by
      dsimp [γ_geod4, t₀]; rw [hqb_ys, sub_add_cancel]; exact spacetimePoint4_eta x
    have hev_curve : (fun τ => W8 a (γ_geod4 t₀ y τ) i) =ᶠ[𝓝 s]
        fun τ => ∑ c : Fin m, expMatFin C_mat t₀ a c * w_sol8 c (y, τ) i := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with τ hτ
      simp only [W8, γ_geod4, spatialProj4_spacetimePoint4, t_sp,
        (hq_box_in_Wloc1 y hy τ hτ).2, spacetimePoint4_zero_coord, add_sub_cancel_right]
    have hd := (HasDerivAt.fun_sum fun c _ =>
      (hw_sol8_ode c y hy s hs i).const_mul (expMatFin C_mat t₀ a c)).congr_of_eventuallyEq
        hev_curve
    have hdW : DifferentiableAt ℝ (fun z => W8 a z i) (γ_geod4 t₀ y s) := by
      rw [hγ_at_s]
      exact ((hW8_cd a i).differentiableOn (by simp)).differentiableAt
        (hUW_loc1_open.mem_nhds hx)
    have heq := (hγ_geod4_deriv t₀ y (hball_mid_ode0 hy) s
      (Ioo_subset_Ioo (neg_le_neg hδ_ode1_lt.le) hδ_ode1_lt.le hs) hdW).unique hd
    have hA : A_jac (y, s) = jacobiMatrix4 e8 g L_all x := by
      unfold A_jac
      rw [hqb_ys, hA_time q (hV_f_sub (hVq'_sub_Vf hq_W1.1)) (x 0),
        show spacetimePoint4 (x 0) q = x from spacetimePoint4_eta x]
    rw [hγ_at_s, hA] at heq
    rw [heq]
    change _ = ∑ j, jacobiMatrix4 e8 g L_all x i j *
      (∑ c, expMatFin C_mat t₀ a c * w_sol8 c (y, s) j)
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  have hH_eta1_eq : ∀ (a : Fin m), ∀ x ∈ stationaryCylinder4 W_loc1, ∀ μ : Fin 4,
      H_eta1 a x μ = ∑ β : Fin 4, L_all x β * covDerivCovec4 g (Z_ext1 a) x β μ := by
    intro a x hx μ
    have heq_d := hW8_dir a x hx (e8 (.inl μ))
    rw [jacobiMatrix4_first] at heq_d
    have hcov_eq : ∀ β : Fin 4,
        covDerivCovec4 g (Z_ext1 a) x β μ =
          pderiv4 β (fun z => Ξ1 a z μ) x -
            ∑ ν : Fin 4, christoffel4 g x ν β μ * Ξ1 a x ν := by
      intro β; unfold covDerivCovec4
      have hev_low : (fun z => covectorLower4 g (Z_ext1 a) z μ) =ᶠ[𝓝 x] (fun z => Ξ1 a z μ) := by
        filter_upwards [hUW_loc1_open.mem_nhds hx] with z hz
        exact hcovLower_Z_ext1 a z hz μ
      rw [pderiv4_eq_of_eventuallyEq hev_low β]
      congr 1; refine Finset.sum_congr rfl fun ν _ => by rw [hcovLower_Z_ext1 a x hx ν]
    simp_rw [hcov_eq]
    unfold dirDeriv4 at heq_d
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    exact (sub_eq_iff_eq_add.mpr (heq_d.trans (add_comm _ _))).symm
  have hZ_ext1_jacobi : ∀ (a : Fin m), ∀ x ∈ stationaryCylinder4 W_loc1, ∀ μ : Fin 4,
      ∑ α : Fin 4, ∑ β : Fin 4, L_all x α * L_all x β * covDeriv2Covec4 g (Z_ext1 a) x α β μ =
        ∑ α : Fin 4, ∑ β : Fin 4, ∑ ρ : Fin 4,
          L_all x α * L_all x β * riemannLow4 g x μ β α ρ * Z_ext1 a x ρ := by
    intro a x hx μ
    have heq_d := hW8_dir a x hx (e8 (.inr μ))
    rw [jacobiMatrix4_second] at heq_d
    change dirDeriv4 (fun z => H_eta1 a z μ) x (L_all x) =
        (∑ α : Fin 4, ∑ β : Fin 4, ∑ ρ : Fin 4,
          L_all x α * L_all x β * riemannLow4 g x μ β α ρ * Z_ext1 a x ρ) +
        (∑ ν : Fin 4, (∑ α : Fin 4, L_all x α * christoffel4 g x ν α μ) *
          H_eta1 a x ν) at heq_d
    simp_rw [hH_eta1_eq a x hx] at heq_d
    have hL_cd_W1 : ∀ β : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => L_all z β)
        (stationaryCylinder4 W_loc1) :=
      fun β => (hL_all_cd β).mono (stationaryCylinder4_mono hW_loc1_sub_Vq')
    have hF_cd_W1 : ∀ β : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞)
        (fun z => covDerivCovec4 g (Z_ext1 a) z β μ) (stationaryCylinder4 W_loc1) := by
      intro β; unfold covDerivCovec4
      have hsub_amb : stationaryCylinder4 W_loc1 ⊆ stationaryCylinder4 W_amb :=
        stationaryCylinder4_mono (hW_loc1_sub_Vq'.trans (hVq'_sub_Vf.trans hV_f_sub))
      have hlow_cd : ∀ σ : Fin 4,
          ContDiffOn ℝ (⊤ : ℕ∞) (fun z => covectorLower4 g (Z_ext1 a) z σ)
            (stationaryCylinder4 W_loc1) :=
        fun σ => (hΞ1_cd a σ).congr fun z hz => hcovLower_Z_ext1 a z hz σ
      exact (contDiffOn_pderiv4_top β hUW_loc1_open (hlow_cd μ)).sub
        (ContDiffOn.sum fun σ _ =>
          ((contDiffOn_christoffel4 hUW_amb_open hg.smooth hdet_amb σ β μ).mono hsub_amb).mul
            (hlow_cd σ))
    have hL_diff_x : ∀ β : Fin 4, DifferentiableAt ℝ (fun z => L_all z β) x := fun β =>
      (((hL_cd_W1 β).contDiffAt (hUW_loc1_open.mem_nhds hx)).of_le (by simp)).differentiableAt
        one_ne_zero
    have hF_diff_x : ∀ β : Fin 4,
        DifferentiableAt ℝ (fun z => covDerivCovec4 g (Z_ext1 a) z β μ) x := fun β =>
      (((hF_cd_W1 β).contDiffAt (hUW_loc1_open.mem_nhds hx)).of_le (by simp)).differentiableAt
        one_ne_zero
    have hdH_eq : ∀ α : Fin 4,
        pderiv4 α (fun z => H_eta1 a z μ) x =
          ∑ β : Fin 4, (pderiv4 α (fun z => L_all z β) x * covDerivCovec4 g (Z_ext1 a) x β μ +
            L_all x β * pderiv4 α (fun z => covDerivCovec4 g (Z_ext1 a) z β μ) x) := by
      intro α
      have hevH : (fun z => H_eta1 a z μ) =ᶠ[𝓝 x]
          fun z => ∑ β : Fin 4, L_all z β * covDerivCovec4 g (Z_ext1 a) z β μ := by
        filter_upwards [hUW_loc1_open.mem_nhds hx] with z hz
        exact hH_eta1_eq a z hz μ
      rw [pderiv4_eq_of_eventuallyEq hevH α,
          pderiv4_sum univ (fun β _ => (hL_diff_x β).fun_mul (hF_diff_x β)) α]
      exact Finset.sum_congr rfl fun β _ => pderiv4_mul (hL_diff_x β) (hF_diff_x β) α
    have hgeod_x : ∀ τ : Fin 4,
        (∑ α : Fin 4, L_all x α * pderiv4 α (fun z => L_all z τ) x) =
          -∑ α : Fin 4, ∑ β : Fin 4, christoffel4 g x τ α β * L_all x α * L_all x β := by
      intro τ
      have h0 := congr_fun (hL_all_geod x (hW_loc1_sub_Vq' hx)) τ
      unfold covDerivVec4 covDerivAlongVec4 at h0
      simp only [Pi.zero_apply] at h0; linarith
    have hcomb := geod_second_covDeriv_comb4 (L_all x)
      (fun α β => pderiv4 α (fun z => L_all z β) x)
      (christoffel4 g x)
      (fun β ν => covDerivCovec4 g (Z_ext1 a) x β ν)
      (fun α β => pderiv4 α (fun z => covDerivCovec4 g (Z_ext1 a) z β μ) x) μ hgeod_x
    unfold dirDeriv4 at heq_d
    simp_rw [hdH_eq] at heq_d
    unfold covDeriv2Covec4
    linarith
  have hZ_ext1_agree : ∀ (a : Fin m), ∀ x ∈ stationaryCylinder4 W_loc1,
      f x < f p₀ → Z_ext1 a x = Z_neg a x := by
    intro a x hx hfx_lt
    let q := spatialProj4 x
    have hq_W1 : q ∈ W_loc1 := hx
    let y := projFlowY (G q)
    let s₁ := G q 2
    have hy : y ∈ ball (0 : Fin 2 → ℝ) r_y_mid := hq_W1.2.1
    have hs₁ : s₁ ∈ Ioo (-δ_ode1) δ_ode1 := hq_W1.2.2
    have hqb_ys1 : q_box (y, s₁) = q := by
      dsimp [q_box, y, s₁]; rw [mkFlowZ_eta (G q), hΨG q hq_W1.1]
    have hy_y1 : y ∈ ball (0 : Fin 2 → ℝ) r_y1 := hball_mid_y1 hy
    have hf0_q_lt : f (spacetimePoint4 0 (q_box (y, s₁))) < f p₀ := by
      rw [hqb_ys1]
      rw [← hf_time q (hVq'_sub_Vf hq_W1.1) (x 0), spacetimePoint4_eta]; exact hfx_lt
    have hf0_sm1_lt : f (spacetimePoint4 0 (q_box (y, s_m1))) < f p₀ := by
      have hy_sm1 : dist y 0 < r_sm1 :=
        lt_trans (lt_of_lt_of_le (mem_ball.mp hy) (min_le_right _ _)) (half_lt_self hr_sm1_pos)
      exact hr_sm1_lt hy_sm1
    obtain ⟨s_hi, hs_hi_gt, hs_hi_lt, hbelow⟩ :=
      exists_sublevel_interval hfbox hy_y1 (hf_strict_mono y hy_y1)
        (hδ_ode1_lt.trans hδ_ode0_lt) hs_m1_mem hs₁ hf0_sm1_lt hf0_q_lt
    have hsub_Wneg : ∀ s ∈ Ioo (-δ_ode1) s_hi, q_box (y, s) ∈ W_neg := by
      intro s hs
      have hs_d1 : s ∈ Ioo (-δ₁) δ₁ :=
        ⟨by linarith [hs.1], by linarith [hs.2]⟩
      exact hsub_neg _ (hVq'_sub_Vf (hq_box_maps_Vq' ⟨hy_y1, hs_d1⟩)) (hbelow s hs)
    have hw_eq_all : ∀ c : Fin m,
        w_sol8 c (y, s₁) = w_neg8_pt c (γ_geod4 0 y s₁) := by
      intro c
      have hu_neg_ode : ∀ s ∈ Ioo (-δ_ode1) s_hi, ∀ i : Fin 8,
          HasDerivAt (fun τ => w_neg8_pt c (γ_geod4 0 y τ) i)
            (∑ j : Fin 8, A_jac (y, s) i j * w_neg8_pt c (γ_geod4 0 y s) j) s := by
        intro s hs i
        have hs_d0 : s ∈ Ioo (-δ_ode0) δ_ode0 :=
          ⟨by linarith [hs.1, hδ_ode1_lt], by linarith [hs.2, hs_hi_lt, hδ_ode1_lt]⟩
        have hs_d1 : s ∈ Ioo (-δ₁) δ₁ :=
          ⟨by linarith [hs_d0.1, hδ_ode0_lt], by linarith [hs_d0.2, hδ_ode0_lt]⟩
        have hq_Wneg : q_box (y, s) ∈ W_neg := hsub_Wneg s hs
        have hq_Vq' : q_box (y, s) ∈ V_q' := hq_box_maps_Vq' ⟨hy_y1, hs_d1⟩
        let xs := γ_geod4 0 y s
        have hxs_Wneg : xs ∈ stationaryCylinder4 W_neg := by
          simpa [xs, γ_geod4, stationaryCylinder4] using hq_Wneg
        have hxs_Vq' : xs ∈ stationaryCylinder4 V_q' := by
          simpa [xs, γ_geod4, stationaryCylinder4] using hq_Vq'
        have hxs_amb : xs ∈ stationaryCylinder4 W_amb := hU_neg_sub_amb hxs_Wneg
        have hq_amb : q_box (y, s) ∈ W_amb := hV_f_sub (hW_neg_sub hq_Wneg)
        have hA : A_jac (y, s) = jacobiMatrix4 e8 g L_all xs :=
          hA_time _ hq_amb (0 + t_geod (y, s))
        rw [hA]
        rw [← e8.apply_symm_apply i]
        cases e8.symm i with
        | inl μ =>
          have hfn : (fun τ => w_neg8_pt c (γ_geod4 0 y τ) (e8 (Sum.inl μ))) =
              fun τ => covectorLower4 g (Z_neg c) (γ_geod4 0 y τ) μ := by
            ext τ; dsimp [w_neg8_pt]; rw [e8.symm_apply_apply]
          rw [hfn]
          have hdiff : DifferentiableAt ℝ (fun z => covectorLower4 g (Z_neg c) z μ) xs :=
            (((hZ_low_cd c μ).contDiffAt (hUW_neg_open.mem_nhds hxs_Wneg)).of_le
              (by simp)).differentiableAt one_ne_zero
          have hchain := hγ_geod4_deriv 0 y (hball_mid_ode0 hy) s hs_d0 hdiff
          refine hchain.congr_deriv ?_
          rw [jacobiMatrix4_first]
          simp only [w_neg8_pt, e8.symm_apply_apply, dirDeriv4, covDerivCovec4]
          simp_rw [mul_sub, Finset.sum_sub_distrib]
          abel
        | inr μ =>
          let η_neg : Vec4 → ℝ :=
            fun z => ∑ β : Fin 4, L_all z β * covDerivCovec4 g (Z_neg c) z β μ
          have hfn : (fun τ => w_neg8_pt c (γ_geod4 0 y τ) (e8 (Sum.inr μ))) =
              fun τ => η_neg (γ_geod4 0 y τ) := by
            ext τ; dsimp [w_neg8_pt, η_neg]; rw [e8.symm_apply_apply]
          rw [hfn]
          have hL_diff_xs : ∀ β : Fin 4, DifferentiableAt ℝ (fun z => L_all z β) xs := fun β =>
            (((hL_all_cd β).contDiffAt
              ((isOpen_stationaryCylinder4 hV_q'_open).mem_nhds hxs_Vq')).of_le
              (by simp)).differentiableAt one_ne_zero
          have hF_diff_xs : ∀ β : Fin 4,
              DifferentiableAt ℝ (fun z => covDerivCovec4 g (Z_neg c) z β μ) xs := fun β =>
            (((hZ_cov_cd c β μ).contDiffAt (hUW_neg_open.mem_nhds hxs_Wneg)).of_le
              (by simp)).differentiableAt one_ne_zero
          have hη_diff : DifferentiableAt ℝ η_neg xs :=
            DifferentiableAt.fun_sum fun β _ => (hL_diff_xs β).fun_mul (hF_diff_xs β)
          have hchain := hγ_geod4_deriv 0 y (hball_mid_ode0 hy) s hs_d0 hη_diff
          refine hchain.congr_deriv ?_
          have hdη : ∀ α : Fin 4,
              pderiv4 α η_neg xs =
                ∑ β : Fin 4, (pderiv4 α (fun z => L_all z β) xs *
                    covDerivCovec4 g (Z_neg c) xs β μ +
                  L_all xs β * pderiv4 α (fun z => covDerivCovec4 g (Z_neg c) z β μ) xs) := by
            intro α; dsimp [η_neg]
            rw [pderiv4_sum univ (fun β _ => (hL_diff_xs β).fun_mul (hF_diff_xs β)) α]
            exact Finset.sum_congr rfl fun β _ => pderiv4_mul (hL_diff_xs β) (hF_diff_xs β) α
          have hgeod_xs : ∀ τ : Fin 4,
              (∑ α : Fin 4, L_all xs α * pderiv4 α (fun z => L_all z τ) xs) =
                -∑ α : Fin 4, ∑ β : Fin 4, christoffel4 g xs τ α β * L_all xs α * L_all xs β := by
            intro τ
            have h0 := congr_fun (hL_all_geod xs hxs_Vq') τ
            unfold covDerivVec4 covDerivAlongVec4 at h0
            simp only [Pi.zero_apply] at h0; linarith
          have hg_neg : IsSmoothLorentzianMetric4 g (stationaryCylinder4 W_neg) :=
            ⟨hUW_neg_open, fun u v => (hg.smooth u v).mono hU_neg_sub_amb,
             fun z hz => hg.lorentzian z (hU_neg_sub_amb hz)⟩
          have hkost : ∀ α β : Fin 4,
              pderiv4 α (fun z => covDerivCovec4 g (Z_neg c) z β μ) xs -
                ∑ τ : Fin 4, (christoffel4 g xs τ α β * covDerivCovec4 g (Z_neg c) xs τ μ +
                  christoffel4 g xs τ α μ * covDerivCovec4 g (Z_neg c) xs β τ) =
                ∑ ρ : Fin 4, riemannLow4 g xs μ β α ρ * Z_neg c xs ρ :=
            fun α β => kostant_killing_second_covDeriv4 hg_neg (hZ_kill c) hxs_Wneg α β μ
          have hZ_raise : ∀ ρ : Fin 4,
              Z_neg c xs ρ = ∑ ν : Fin 4, (g xs)⁻¹ ρ ν * covectorLower4 g (Z_neg c) xs ν :=
            fun ρ => (raise_covectorLower4_eq (hdet_amb xs hxs_amb) ρ).symm
          have hcomb := geod_second_covDeriv_comb4 (L_all xs)
            (fun α β => pderiv4 α (fun z => L_all z β) xs)
            (christoffel4 g xs)
            (fun β ν => covDerivCovec4 g (Z_neg c) xs β ν)
            (fun α β => pderiv4 α (fun z => covDerivCovec4 g (Z_neg c) z β μ) xs) μ hgeod_xs
          change dirDeriv4 η_neg xs (L_all xs) =
            ∑ j, jacobiMatrix4 e8 g L_all xs (e8 (.inr μ)) j * w_neg8_pt c xs j
          rw [jacobiMatrix4_second]
          simp only [w_neg8_pt, e8.symm_apply_apply]
          have hcurv (α β : Fin 4) :
              (∑ ρ, L_all xs α * L_all xs β * riemannLow4 g xs μ β α ρ * Z_neg c xs ρ) =
                L_all xs α * L_all xs β * ∑ ρ, riemannLow4 g xs μ β α ρ * Z_neg c xs ρ := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
          simp_rw [← hZ_raise, hcurv, ← hkost]
          unfold dirDeriv4; simp_rw [hdη]
          exact sub_eq_iff_eq_add.mp hcomb
      have hA_cont : ∀ i j : Fin 8, ContinuousOn (fun s => A_jac (y, s) i j) (Ioo (-δ_ode1) s_hi) := by
        intro i j
        exact (hA_jac_cd i j).continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
          fun s hs => ⟨hball_mid_ode0 hy,
            ⟨by linarith [hs.1, hδ_ode1_lt], by linarith [hs.2, hs_hi_lt, hδ_ode1_lt]⟩⟩
      have hsm1_in : s_m1 ∈ Ioo (-δ_ode1) s_hi :=
        ⟨hs_m1_mem.1, lt_of_le_of_lt (le_max_left _ _) hs_hi_gt⟩
      have hs1_in : s₁ ∈ Ioo (-δ_ode1) s_hi :=
        ⟨hs₁.1, lt_of_le_of_lt (le_max_right _ _) hs_hi_gt⟩
      exact linear_ode_fin_unique_on_Ioo hsm1_in hA_cont (hw_sol8_init c y hy)
        (fun s hs i => hw_sol8_ode c y hy s ⟨hs.1, lt_trans hs.2 hs_hi_lt⟩ i)
        hu_neg_ode s₁ hs1_in
    have hq_Wneg : q ∈ W_neg := by
      rw [← hqb_ys1]
      exact hsub_Wneg s₁ ⟨hs₁.1, lt_of_le_of_lt (le_max_right _ _) hs_hi_gt⟩
    have hx_amb : x ∈ stationaryCylinder4 W_amb := hV_f_sub (hW_neg_sub hq_Wneg)
    have hγs1_amb : γ_geod4 0 y s₁ ∈ stationaryCylinder4 W_amb := by
      simpa [γ_geod4, hqb_ys1, stationaryCylinder4] using hV_f_sub (hW_neg_sub hq_Wneg)
    ext ρ
    have hgi_eq : ∀ ν : Fin 4, (g x)⁻¹ ρ ν = (g (γ_geod4 0 y s₁))⁻¹ ρ ν := by
      intro ν
      have h1 := congr_fun (congr_fun (hginv_time q (hV_f_sub (hW_neg_sub hq_Wneg)) (x 0)) ρ) ν
      have h2 := congr_fun (congr_fun
        (hginv_time q (hV_f_sub (hW_neg_sub hq_Wneg)) (0 + t_geod (y, s₁))) ρ) ν
      dsimp [γ_geod4]
      rw [hqb_ys1]
      rw [show spacetimePoint4 (x 0) q = x from spacetimePoint4_eta x] at h1
      exact h1.trans h2.symm
    have hZ_at_γ : ∀ c : Fin m,
        (∑ ν : Fin 4, (g x)⁻¹ ρ ν * w_sol8 c (y, s₁) (e8 (Sum.inl ν))) =
          Z_neg c (spacetimePoint4 (t_geod (y, s₁)) q) ρ := by
      intro c
      simp_rw [hgi_eq, hw_eq_all c]
      have hγ_eq : γ_geod4 0 y s₁ = spacetimePoint4 (t_geod (y, s₁)) q := by
        dsimp [γ_geod4]; rw [zero_add, hqb_ys1]
      have hdet_γ : (g (γ_geod4 0 y s₁)).det ≠ 0 := hdet_amb _ hγs1_amb
      have hr : ∑ ν : Fin 4, (g (γ_geod4 0 y s₁))⁻¹ ρ ν *
          w_neg8_pt c (γ_geod4 0 y s₁) (e8 (Sum.inl ν)) = Z_neg c (γ_geod4 0 y s₁) ρ := by
        have : ∀ ν : Fin 4, w_neg8_pt c (γ_geod4 0 y s₁) (e8 (Sum.inl ν)) =
            covectorLower4 g (Z_neg c) (γ_geod4 0 y s₁) ν := by
          intro ν; dsimp [w_neg8_pt]; rw [e8.symm_apply_apply]
        simp_rw [this]
        exact raise_covectorLower4_eq hdet_γ ρ
      rwa [← hγ_eq]
    have hpair_x : pairG (spatialProj4 x) = (y, s₁) := rfl
    have ht_sp_x : t_sp (spatialProj4 x) = t_geod (y, s₁) := rfl
    calc Z_ext1 a x ρ
        = ∑ c : Fin m, expMatFin C_mat (x 0 - t_geod (y, s₁)) a c *
            (∑ ν : Fin 4, (g x)⁻¹ ρ ν * w_sol8 c (y, s₁) (e8 (Sum.inl ν))) := by
          dsimp [Z_ext1, Ξ1, W8]; rw [hpair_x, ht_sp_x]
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun ν _ => by ring
      _ = ∑ c : Fin m, expMatFin C_mat (x 0 - t_geod (y, s₁)) a c *
            Z_neg c (spacetimePoint4 (t_geod (y, s₁)) q) ρ :=
          Finset.sum_congr rfl fun c _ => by rw [hZ_at_γ c]
      _ = Z_neg a x ρ := by
          have hsh := (hZ_neg_eqv ρ).shift a hq_Wneg (x 0 - t_geod (y, s₁)) (t_geod (y, s₁))
          rw [sub_add_cancel, show spacetimePoint4 (x 0) q = x from spacetimePoint4_eta x] at hsh
          exact hsh.symm
  let b_om : Fin m → Vec4 → Fin 4 → Fin 4 → ℝ :=
    fun a x α β =>
      ∑ ρ : Fin 4,
        (lieDerivMetric4 (Z_ext1 a) g x α ρ * covDerivVecSlot4 g L_all x ρ β -
         lieDerivMetric4 (Z_ext1 a) g x β ρ * covDerivVecSlot4 g L_all x ρ α)
  have hsub_W1_Vq' : stationaryCylinder4 W_loc1 ⊆ stationaryCylinder4 V_q' :=
    stationaryCylinder4_mono hW_loc1_sub_Vq'
  have hsub_W1_amb : stationaryCylinder4 W_loc1 ⊆ stationaryCylinder4 W_amb :=
    stationaryCylinder4_mono (hW_loc1_sub_Vq'.trans (hVq'_sub_Vf.trans hV_f_sub))
  have hdL_cd : ∀ ρ c : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => covDerivVecSlot4 g L_all x ρ c)
        (stationaryCylinder4 W_loc1) := by
    intro ρ c; unfold covDerivVecSlot4
    refine (contDiffOn_pderiv4_top c hUW_loc1_open ((hL_all_cd ρ).mono hsub_W1_Vq')).add ?_
    exact ContDiffOn.sum fun τ _ =>
      ((contDiffOn_christoffel4 hUW_amb_open hg.smooth hdet_amb ρ c τ).mono hsub_W1_amb).mul
        ((hL_all_cd τ).mono hsub_W1_Vq')
  have hdL_time : ∀ ρ c : Fin 4, ∀ r ∈ W_loc1, ∀ t : ℝ,
      covDerivVecSlot4 g L_all (spacetimePoint4 t r) ρ c =
        covDerivVecSlot4 g L_all (spacetimePoint4 0 r) ρ c := by
    intro ρ c r hr t; unfold covDerivVecSlot4
    have hp := time_indep_pderiv4 hW_loc1_open (((hL_all_cd ρ).mono hsub_W1_Vq').of_le (by simp))
      (fun r' _ τ => congr_fun (hL_all_time r' τ) ρ) c r hr t
    rw [hp, hL_all_time r t]
    simp_rw [hchris_time r (hV_f_sub (hVq'_sub_Vf hr.1)) t]
  have hb_om_cd : ∀ (a : Fin m) (α β : Fin 4),
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => b_om a x α β) (stationaryCylinder4 W_loc1) := by
    intro a α β
    have hπ_cd : ∀ u v : Fin 4,
        ContDiffOn ℝ (⊤ : ℕ∞) (fun x => lieDerivMetric4 (Z_ext1 a) g x u v)
          (stationaryCylinder4 W_loc1) := by
      intro u v; unfold lieDerivMetric4
      refine ((ContDiffOn.sum fun ρ _ => (hZ_ext1_cd a ρ).mul
        ((contDiffOn_pderiv4_top ρ hUW_amb_open (hg.smooth u v)).mono hsub_W1_amb)).add
        (ContDiffOn.sum fun ρ _ => ((hg.smooth ρ v).mono hsub_W1_amb).mul
          (contDiffOn_pderiv4_top u hUW_loc1_open (hZ_ext1_cd a ρ)))).add
        (ContDiffOn.sum fun ρ _ => ((hg.smooth u ρ).mono hsub_W1_amb).mul
          (contDiffOn_pderiv4_top v hUW_loc1_open (hZ_ext1_cd a ρ)))
    exact ContDiffOn.sum fun ρ _ =>
      ((hπ_cd α ρ).mul (hdL_cd ρ β)).sub ((hπ_cd β ρ).mul (hdL_cd ρ α))
  have hb_om_eqv : ∀ α β : Fin 4,
      IsExpEquivariantFamily4 C_mat W_loc1 (fun a x => b_om a x α β) := by
    intro α β
    have hπ_eqv := fun u v => isExpEquivariant_lieDerivMetric4 hW_amb hW_loc1_open
      (hW_loc1_sub_Vq'.trans (hVq'_sub_Vf.trans hV_f_sub)) hg hT_kill hZ_ext1_cd hZ_ext1_eqv u v
    refine IsExpEquivariantFamily4.finset_sum Finset.univ fun ρ _ => ?_
    have hm1 : IsExpEquivariantFamily4 C_mat W_loc1
        (fun a x => lieDerivMetric4 (Z_ext1 a) g x α ρ * covDerivVecSlot4 g L_all x ρ β) := by
      intro a r hr t
      have hm := (hπ_eqv α ρ).mul_time_indep
        (ϕ := fun y => covDerivVecSlot4 g L_all y ρ β) (hdL_time ρ β) a r hr t
      dsimp only at hm ⊢
      simp_rw [mul_comm (lieDerivMetric4 _ g _ α ρ) (covDerivVecSlot4 g L_all _ ρ β)]
      exact hm
    have hm2 : IsExpEquivariantFamily4 C_mat W_loc1
        (fun a x => lieDerivMetric4 (Z_ext1 a) g x β ρ * covDerivVecSlot4 g L_all x ρ α) := by
      intro a r hr t
      have hm := (hπ_eqv β ρ).mul_time_indep
        (ϕ := fun y => covDerivVecSlot4 g L_all y ρ α) (hdL_time ρ α) a r hr t
      dsimp only at hm ⊢
      simp_rw [mul_comm (lieDerivMetric4 _ g _ β ρ) (covDerivVecSlot4 g L_all _ ρ α)]
      exact hm
    exact hm1.sub hm2
  have hb_om_zero_sub : ∀ (a : Fin m), ∀ x ∈ stationaryCylinder4 W_loc1, f x < f p₀ →
      ∀ α β : Fin 4, b_om a x α β = 0 := by
    intro a x hx hfx α β
    have hq_Vf : spatialProj4 x ∈ V_f := hVq'_sub_Vf (hW_loc1_sub_Vq' hx)
    have hf_cont_x : ContinuousAt f x :=
      hf_cd.continuousOn.continuousAt
        (hUV_open.mem_nhds (by simpa [stationaryCylinder4] using hq_Vf))
    have hev_sub : Z_ext1 a =ᶠ[𝓝 x] Z_neg a := by
      filter_upwards [hUW_loc1_open.mem_nhds hx,
        hf_cont_x.preimage_mem_nhds (isOpen_Iio.mem_nhds hfx)] with z hz1 hz2
      exact hZ_ext1_agree a z hz1 hz2
    have hx_Wneg : x ∈ stationaryCylinder4 W_neg := by
      have hf0_lt : f (spacetimePoint4 0 (spatialProj4 x)) < f p₀ := by
        rw [← hf_time (spatialProj4 x) hq_Vf (x 0), spacetimePoint4_eta]; exact hfx
      exact hsub_neg (spatialProj4 x) hq_Vf hf0_lt
    have hπ0 : ∀ u v : Fin 4, lieDerivMetric4 (Z_ext1 a) g x u v = 0 := by
      intro u v
      have hdZ : ∀ μ ρ : Fin 4,
          pderiv4 μ (fun z => Z_ext1 a z ρ) x = pderiv4 μ (fun z => Z_neg a z ρ) x :=
        fun μ ρ => pderiv4_eq_of_eventuallyEq (hev_sub.fun_comp (fun v : Vec4 => v ρ)) μ
      unfold lieDerivMetric4
      simp_rw [hZ_ext1_agree a x hx hfx, hdZ]
      exact (hZ_kill a).killing x hx_Wneg u v
    dsimp [b_om]; simp [hπ0]
  -- On the smaller box solve the tensor equation, then project to its alternating part.
  have hmid0 : ball (0 : Fin 2 → ℝ) r_y_mid ×ˢ Ioo (-δ_ode1) δ_ode1 ⊆
      ball (0 : Fin 2 → ℝ) r_ode0 ×ˢ Ioo (-δ_ode0) δ_ode0 :=
    fun _ hp => ⟨hball_mid_ode0 hp.1, Ioo_subset_Ioo (neg_le_neg hδ_ode1_lt.le) hδ_ode1_lt.le hp.2⟩
  have hmid := hmid0.trans hsub_0_1
  have hleft : ∀ q ∈ W_loc1, q_box (pairG q) = q := by
    intro q hq; dsimp [q_box, pairG]; rw [mkFlowZ_eta, hΨG q hq.1]
  obtain ⟨W_loc, T, hW_loc_open, hq0_Wloc, hW_loc_sub_W1, hT_cd, hT_eqv,
      hT_zero, hT_transport, htransport_zero⟩ :=
    exists_equivariant_tensor_transport C_mat hW_amb hW_loc1_open
      (hW_loc1_sub_Vq'.trans (hVq'_sub_Vf.trans hV_f_sub)) hg hT_kill (f := f) hq0_Wloc1
      (fun q hq => hf_time q (hVq'_sub_Vf hq.1)) hr_y_mid_pos hδ_ode1_pos
      q_box pairG hqbox_zero hpair_zero (hq_box_cd.mono hmid)
      (hpairG_cd.mono hW_loc1_sub_Vq') hq_box_in_Wloc1 hleft (hfbox.mono hmid)
      (fun y hy => (hf_strict_mono y (hball_mid_y1 hy)).mono
        (Ioo_subset_Ioo (neg_le_neg (hδ_ode1_lt.trans hδ_ode0_lt).le) (hδ_ode1_lt.trans hδ_ode0_lt).le))
      L_all (fun μ => (hL_all_cd μ).mono hsub_W1_Vq') hL_all_time
      t_geod (ht_geod_cd.mono hmid0) ht_sp_cd_W1 b_om hb_om_cd hb_om_eqv hb_om_zero_sub
      (fun t y hy s hs _ hh => hγ_geod4_deriv t y (hball_mid_ode0 hy) s
        (Ioo_subset_Ioo (neg_le_neg hδ_ode1_lt.le) hδ_ode1_lt.le hs) hh)
  have hW_loc_sub_Vq' := hW_loc_sub_W1.trans hW_loc1_sub_Vq'
  have hsub_cyl1 : stationaryCylinder4 W_loc ⊆ stationaryCylinder4 W_loc1 :=
    stationaryCylinder4_mono hW_loc_sub_W1
  have hsub_cyl_Vq' : stationaryCylinder4 W_loc ⊆ stationaryCylinder4 V_q' :=
    stationaryCylinder4_mono hW_loc_sub_Vq'
  refine ⟨W_loc, L_all, Z_ext1, fun a => alternatingPart4 (T a), hW_loc_open, hq0_Wloc,
    hW_loc_sub_Vq'.trans hVq'_sub_Vf, fun μ => (hL_all_cd μ).mono hsub_cyl_Vq',
    fun a μ => (hZ_ext1_cd a μ).mono hsub_cyl1, ?_, fun q _ t => hL_all_time q t,
    fun μ a q hq t => hZ_ext1_eqv μ a q (hW_loc_sub_W1 hq) t, ?_,
    fun x hx => hL_all_geod x (hsub_cyl_Vq' hx),
    fun a x hx hfx => hZ_ext1_agree a x (hsub_cyl1 hx) hfx, ?_, ?_,
    fun a x hx μ => hZ_ext1_jacobi a x (hsub_cyl1 hx) μ, ?_, htransport_zero, hLf_pos⟩
  · exact fun a i j => contDiffOn_const.mul ((hT_cd a i j).sub (hT_cd a j i))
  · exact fun i j => ((hT_eqv i j).sub (hT_eqv j i)).mul_time_indep
      (ϕ := fun _ => (1 / 2 : ℝ)) (fun _ _ _ => rfl)
  · intro a x hx hf i j
    simp [alternatingPart4, hT_zero a x hx hf]
  · intro a x _ i j
    simp only [alternatingPart4, Matrix.of_apply]
    ring
  · intro a x hx i j
    have hdiff : ∀ u v, DifferentiableAt ℝ (fun y => T a y u v) x :=
      fun u v => ((hT_cd a u v).differentiableOn (by simp)).differentiableAt
        ((isOpen_stationaryCylinder4 hW_loc_open).mem_nhds hx)
    have hswap : b_om a x j i = -b_om a x i j := by
      dsimp only [b_om]; rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ => (neg_sub _ _).symm
    rw [covDeriv_alternatingPart4 g _ hdiff, hT_transport a x hx, hT_transport a x hx, hswap]
    change (1 / 2 : ℝ) * (b_om a x i j - -b_om a x i j) = b_om a x i j
    ring

end TruthMines.Results.SmoothExtremalKerrUniqueness.Internal
