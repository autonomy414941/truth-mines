module

public import TruthMines.Results.DegenerateErgoregionKillingExtension.ErgoregionPhotonRigidity4

/-!
# Spatial isometry jets and a periodic orbit tube at the boundary
-/

@[expose] public section

noncomputable section

open Filter Finset Function Matrix Metric Set Topology
open scoped ContDiff

namespace TruthMines.DegenerateErgoregionKillingExtension

open RotatingDegenerateVacuumExterior4
open TruthMines.Core.Geometry.Lorentzian

/-! ### 1. Spatial flow `quotientMetric3` isometry, `4D` metric invariance, and Jacobian Gronwall bound -/

/-- Time-independence `Z (t, q) = Z (0, q)` deduced from `flow_stationary` and `flow_generator`. -/
lemma IsPeriodicKillingFlow4.time_indep
    {W : Set Vec3} {Z : VecField4} {Φ : ℝ → Vec4 → Vec4} {g : Sym2Field4}
    (hflow : IsPeriodicKillingFlow4 Z Φ g (stationaryCylinder4 W)) :
    ∀ q ∈ W, ∀ t : ℝ, Z (spacetimePoint4 t q) = Z (spacetimePoint4 0 q) := by
  intro q hq t
  let x₀ : Vec4 := spacetimePoint4 0 q
  have hx₀ : x₀ ∈ stationaryCylinder4 W :=
    (mem_stationaryCylinder4_spacetimePoint4 W 0 q).mpr hq
  have hxt_eq : spacetimePoint4 t q = stationaryFlow4 t x₀ :=
    spacetimePoint4_eq_stationaryFlow4 t q
  have hxt : spacetimePoint4 t q ∈ stationaryCylinder4 W :=
    (mem_stationaryCylinder4_spacetimePoint4 W t q).mpr hq
  ext μ
  rw [← hflow.flow_generator (spacetimePoint4 t q) hxt μ,
      ← hflow.flow_generator x₀ hx₀ μ, hxt_eq]
  cases μ using Fin.cases with
  | zero =>
    have hfn : (fun θ => Φ θ (stationaryFlow4 t x₀) 0) = fun θ => Φ θ x₀ 0 + t := by
      ext θ
      rw [hflow.flow_stationary θ t x₀ hx₀]
      simp [stationaryFlow4, add_comm]
    rw [hfn, deriv_add_const]
  | succ i =>
    have hfn : (fun θ => Φ θ (stationaryFlow4 t x₀) i.succ) = fun θ => Φ θ x₀ i.succ := by
      ext θ
      rw [hflow.flow_stationary θ t x₀ hx₀]
      rfl
    rw [hfn]

/-- The projected orbit solves the autonomous spatial equation. The time coordinate
of the image drops out by stationarity of the generator. -/
lemma IsPeriodicKillingFlow4.hasDerivAt_spatial
    {W : Set Vec3} {Z : VecField4} {Φ : ℝ → Vec4 → Vec4} {g : Sym2Field4}
    (hflow : IsPeriodicKillingFlow4 Z Φ g (stationaryCylinder4 W))
    (hW : IsOpen W) {q : Vec3} (hq : q ∈ W) (t : ℝ) (i : Fin 3) :
    let φ := fun τ => spatialProj4 (Φ τ (spacetimePoint4 0 q))
    HasDerivAt (fun τ => φ τ i) (spatialProj4 (Z (spacetimePoint4 0 (φ t))) i) t := by
  intro φ
  have hx := (mem_stationaryCylinder4_spacetimePoint4 W 0 q).mpr hq
  have hd := hflow.hasDerivAt_flow (isOpen_stationaryCylinder4 hW) hx t i.succ
  let y := Φ t (spacetimePoint4 0 q)
  have heta : y = spacetimePoint4 (y 0) (φ t) := by ext μ; fin_cases μ <;> rfl
  have hy : φ t ∈ W := hflow.flow_maps t _ hx
  have he : Z y i.succ = Z (spacetimePoint4 0 (φ t)) i.succ := by
    rw [heta, hflow.time_indep (φ t) hy (y 0)]
  rwa [he] at hd

/-- Any stationary periodic Killing flow `(Z, Φ)` on `stationaryCylinder4 W` (`W ⊆ S.Ω₃` open)
preserves `S.g` in `4D` (`pullbackSym2_4 (Φ t) S.g x = S.g x`), projects to a smooth `3D` flow
`φ t q = spatialProj4 (Φ t (spacetimePoint4 0 q))` preserving `quotientMetric3 S` on `W`, and
satisfies the variational Gronwall Jacobian bound along every spatial trajectory. -/
lemma spatial_flow_pullbackMetric3_and_jac_bound
    (S : RotatingDegenerateVacuumExterior4)
    {W : Set Vec3} (hW_open : IsOpen W) (hW_sub : W ⊆ S.Ω₃)
    {Z : VecField4} {Φ : ℝ → Vec4 → Vec4}
    (hflow : IsPeriodicKillingFlow4 Z Φ S.g (stationaryCylinder4 W)) :
    let φ : ℝ → Vec3 → Vec3 := fun t q => spatialProj4 (Φ t (spacetimePoint4 0 q))
    let Z₃ : VecField3 := fun q => spatialProj4 (Z (spacetimePoint4 0 q))
    (∀ i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => φ p.1 p.2 i) (Set.univ ×ˢ W)) ∧
    (∀ q ∈ W, φ 0 q = q) ∧
    (∀ t : ℝ, ∀ q ∈ W, φ t q ∈ W) ∧
    (∀ t₁ t₂ : ℝ, ∀ q ∈ W, φ (t₁ + t₂) q = φ t₁ (φ t₂ q)) ∧
    (∀ t : ℝ, ∀ x ∈ stationaryCylinder4 W, pullbackSym2_4 (Φ t) S.g x = S.g x) ∧
    (∀ t : ℝ, ∀ q ∈ W,
      pullbackMetric3 (quotientMetric3 S) (φ t) q = quotientMetric3 S q) ∧
    (∀ (t C : ℝ), 1 ≤ C → ∀ q ∈ W,
      (∀ τ ∈ uIcc 0 t, ∀ k i : Fin 3, |pderiv3 k (fun y => Z₃ y i) (φ τ q)| ≤ C) →
      (∑ i : Fin 3, ∑ a : Fin 3, (jacMatrix3 (φ t) q i a) ^ 2) ≤
        Real.exp (6 * C * |t|) * 3) := by
  intro φ Z₃
  have hUW_open : IsOpen (stationaryCylinder4 W) := isOpen_stationaryCylinder4 hW_open
  have hUW_sub_Ω : stationaryCylinder4 W ⊆ stationaryCylinder4 S.Ω₃ := fun _ hx => hW_sub hx
  have hgΩ : IsSmoothLorentzianMetric4 S.g (stationaryCylinder4 S.Ω₃) :=
    S.vacuum.toIsSmoothLorentzianMetric4
  have hφ_cd : ∀ i : Fin 3,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => φ p.1 p.2 i) (Set.univ ×ˢ W) := by
    intro i
    have harg_cd : ContDiff ℝ (⊤ : ℕ∞)
        (fun p : ℝ × Vec3 => (p.1, spacetimePoint4 0 p.2)) :=
      contDiff_fst.prodMk
        (contDiff_spacetimePoint4.comp (contDiff_const.prodMk contDiff_snd))
    have hmaps : MapsTo (fun p : ℝ × Vec3 => (p.1, spacetimePoint4 0 p.2))
        (Set.univ ×ˢ W) (Set.univ ×ˢ stationaryCylinder4 W) :=
      fun p ⟨_, hp2⟩ => ⟨trivial, (mem_stationaryCylinder4_spacetimePoint4 W 0 p.2).mpr hp2⟩
    exact (hflow.flow_smooth i.succ).comp harg_cd.contDiffOn hmaps
  have hφ_zero : ∀ q ∈ W, φ 0 q = q := by
    intro q hq
    have hx : spacetimePoint4 0 q ∈ stationaryCylinder4 W :=
      (mem_stationaryCylinder4_spacetimePoint4 W 0 q).mpr hq
    ext i
    change Φ 0 (spacetimePoint4 0 q) i.succ = q i
    rw [hflow.flow_zero _ hx]; simp [spacetimePoint4]
  have hφ_maps : ∀ t : ℝ, ∀ q ∈ W, φ t q ∈ W := by
    intro t q hq
    have hx : spacetimePoint4 0 q ∈ stationaryCylinder4 W :=
      (mem_stationaryCylinder4_spacetimePoint4 W 0 q).mpr hq
    exact hflow.flow_maps t _ hx
  have hφ_add : ∀ t₁ t₂ : ℝ, ∀ q ∈ W, φ (t₁ + t₂) q = φ t₁ (φ t₂ q) := by
    intro t₁ t₂ q hq
    have hx : spacetimePoint4 0 q ∈ stationaryCylinder4 W :=
      (mem_stationaryCylinder4_spacetimePoint4 W 0 q).mpr hq
    let y : Vec4 := Φ t₂ (spacetimePoint4 0 q)
    have hy_W : spatialProj4 y ∈ W := hflow.flow_maps t₂ _ hx
    have hy_eq : y = stationaryFlow4 (y 0) (spacetimePoint4 0 (spatialProj4 y)) := by
      ext μ; fin_cases μ
      · simp [stationaryFlow4, spacetimePoint4]
      · rfl
      · rfl
      · rfl
    ext i
    change Φ (t₁ + t₂) (spacetimePoint4 0 q) i.succ =
      Φ t₁ (spacetimePoint4 0 (spatialProj4 y)) i.succ
    rw [hflow.flow_add t₁ t₂ _ hx]
    change Φ t₁ y i.succ = _
    rw [hy_eq, hflow.flow_stationary t₁ (y 0) _
      ((mem_stationaryCylinder4_spacetimePoint4 W 0 _).mpr hy_W)]
    rfl
  have hφ_hd : ∀ t : ℝ, ∀ q ∈ W, ∀ i : Fin 3,
      HasDerivAt (fun τ => φ τ q i) (Z₃ (φ t q) i) t := by
    intro t q hq i
    exact hflow.hasDerivAt_spatial hW_open hq t i
  -- Mixed derivative `d/dt (jacMatrix3 (φ t) q i a) = ∑_k J_t^k_a ∂_k Z₃^i(φ t q)`
  have hZ₃_kill : IsKillingField3 Z₃ (quotientMetric3 S) W :=
    isKillingField3_spatialProj_of_commuting_killing4 S hW_open hW_sub
      hflow.killing hflow.commutes_stationary
  have hJ_hd : ∀ t : ℝ, ∀ q ∈ W, ∀ i a : Fin 3,
      HasDerivAt (fun τ => jacMatrix3 (φ τ) q i a)
        (∑ k : Fin 3, jacMatrix3 (φ t) q k a * pderiv3 k (fun y => Z₃ y i) (φ t q)) t := by
    intro t q hq i a
    have hcomp_rhs : pderiv3 a (fun z => Z₃ (φ t z) i) q =
        ∑ k : Fin 3, jacMatrix3 (φ t) q k a * pderiv3 k (fun y => Z₃ y i) (φ t q) := by
      have hZ_d : DifferentiableAt ℝ (fun y => Z₃ y i) (φ t q) :=
        (((hZ₃_kill.smooth i).contDiffAt (hW_open.mem_nhds (hφ_maps t q hq))).of_le
          (by simp)).differentiableAt one_ne_zero
      have hφ_d : ∀ k : Fin 3, DifferentiableAt ℝ (fun z => φ t z k) q := fun k =>
        ((((hφ_cd k).contDiffAt ((isOpen_univ.prod hW_open).mem_nhds ⟨trivial, hq⟩)).comp q
          (contDiffAt_const.prodMk contDiffAt_id)).of_le (by simp)).differentiableAt one_ne_zero
      exact pderiv3_comp_vec3 hZ_d hφ_d a
    rw [← hcomp_rhs]
    have hcd : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => φ p.1 p.2)
        (Set.univ ×ˢ W) := contDiffOn_pi.mpr hφ_cd
    have hd := flow_hasDerivAt_fderiv isOpen_univ hW_open (Ψ := φ) hcd hq (basisVec3 a) (mem_univ t) (coordCLM3 i)
      (X := fun z => Z₃ (φ t z) i) (fun z hz => hφ_hd t z hz i)
    refine hd.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    have hdφ : DifferentiableAt ℝ (φ s) q :=
      (((hcd.contDiffAt ((isOpen_univ.prod hW_open).mem_nhds ⟨trivial, hq⟩)).comp q
        (contDiffAt_const.prodMk contDiffAt_id)).of_le (by simp)).differentiableAt one_ne_zero
    exact congrArg (fun T : Vec3 →L[ℝ] ℝ => T (basisVec3 a))
      ((coordCLM3 i).hasFDerivAt.comp q hdφ.hasFDerivAt).fderiv
  -- `4D` metric pullback invariance `pullbackSym2_4 (Φ t) S.g x = S.g x`
  have hpb4_eq : ∀ t : ℝ, ∀ x ∈ stationaryCylinder4 W, pullbackSym2_4 (Φ t) S.g x = S.g x := by
    intro t x hx
    have hcd : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => Φ p.1 p.2)
        (Set.univ ×ˢ stationaryCylinder4 W) := contDiffOn_pi.mpr hflow.flow_smooth
    have hdΦ : DifferentiableAt ℝ (Φ t) x :=
      (((hcd.contDiffAt ((isOpen_univ.prod hUW_open).mem_nhds ⟨trivial, hx⟩)).comp x
        (contDiffAt_const.prodMk contDiffAt_id)).of_le (by simp)).differentiableAt one_ne_zero
    ext i j
    have hb : bilinForm4 (S.g x) (basisVec4 i) (basisVec4 j) = S.g x i j := by
      simp [bilinForm4, basisVec4]
    rw [pullbackSym2_4_apply, ← hb, ← hflow.isometry hgΩ hUW_open hUW_sub_Ω t hx]
    simp only [bilinForm4, jacobianMat4_eq_fderiv_apply hdΦ]
  -- `3D` quotientMetric3 pullback invariance `pullbackMetric3 (quotientMetric3 S) (φ t) q = quotientMetric3 S q`
  have hh_cd : ∀ i j : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun q => quotientMetric3 S q i j) S.Ω₃ :=
    contDiffOn_quotientMetric3 S
  have hh_symm : ∀ q ∈ S.Ω₃, (quotientMetric3 S q).IsSymm := by
    intro q hq; ext i j
    simp only [Matrix.transpose_apply, quotientMetric3, Matrix.of_apply]
    have hsym := (hgΩ.lorentzian (spacetimePoint4 0 q) hq).symm
    have h1 : S.g (spacetimePoint4 0 q) j.succ i.succ =
        S.g (spacetimePoint4 0 q) i.succ j.succ := by
      have := congr_fun (congr_fun hsym i.succ) j.succ
      simpa [Matrix.transpose_apply] using this
    rw [h1]; ring
  have hpb3_eq : ∀ t : ℝ, ∀ q ∈ W,
      pullbackMetric3 (quotientMetric3 S) (φ t) q = quotientMetric3 S q := by
    intro t q hq
    ext a b
    have hpb_hd : ∀ τ : ℝ,
        HasDerivAt (fun s => pullbackMetric3 (quotientMetric3 S) (φ s) q a b) 0 τ := by
      intro τ
      have hfn : (fun s => pullbackMetric3 (quotientMetric3 S) (φ s) q a b) =
          fun s => ∑ i : Fin 3, ∑ j : Fin 3,
            jacMatrix3 (φ s) q i a * quotientMetric3 S (φ s q) i j * jacMatrix3 (φ s) q j b := by
        ext s; unfold pullbackMetric3
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]; ring
      rw [hfn]
      have hh_hd : ∀ i j : Fin 3,
          HasDerivAt (fun s => quotientMetric3 S (φ s q) i j)
            (∑ m : Fin 3, Z₃ (φ τ q) m *
              pderiv3 m (fun y => quotientMetric3 S y i j) (φ τ q)) τ := by
        intro i j
        have hd_h : DifferentiableAt ℝ (fun y => quotientMetric3 S y i j) (φ τ q) :=
          (((hh_cd i j).contDiffAt (S.isOpen_Ω₃.mem_nhds (hW_sub (hφ_maps τ q hq)))).of_le
            (by simp)).differentiableAt one_ne_zero
        exact (hasDerivAt_comp_vec3 hd_h (hφ_hd τ q hq)).congr_deriv (by
          unfold dirDeriv3; rfl)
      have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
        HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
          (((hJ_hd τ q hq i a).fun_mul (hh_hd i j)).fun_mul (hJ_hd τ q hq j b))
      refine hsum.congr_deriv ?_
      have hsym_q : ∀ i j : Fin 3,
          quotientMetric3 S (φ τ q) i j = quotientMetric3 S (φ τ q) j i := fun i j => by
        have := congr_fun (congr_fun (hh_symm (φ τ q) (hW_sub (hφ_maps τ q hq))) j) i
        simpa [Matrix.transpose_apply] using this
      have hlie : ∀ i j : Fin 3,
          lieDerivMetric3 Z₃ (quotientMetric3 S) (φ τ q) i j = 0 :=
        hZ₃_kill.killing (φ τ q) (hφ_maps τ q hq)
      have hcalc :
          (∑ i : Fin 3, ∑ j : Fin 3,
            (((∑ k : Fin 3, jacMatrix3 (φ τ) q k a *
                pderiv3 k (fun y => Z₃ y i) (φ τ q)) *
                quotientMetric3 S (φ τ q) i j +
              jacMatrix3 (φ τ) q i a *
                (∑ m : Fin 3, Z₃ (φ τ q) m *
                  pderiv3 m (fun y => quotientMetric3 S y i j) (φ τ q))) *
              jacMatrix3 (φ τ) q j b +
            (jacMatrix3 (φ τ) q i a * quotientMetric3 S (φ τ q) i j) *
              (∑ k : Fin 3, jacMatrix3 (φ τ) q k b *
                pderiv3 k (fun y => Z₃ y j) (φ τ q)))) =
          ∑ i : Fin 3, ∑ j : Fin 3,
            jacMatrix3 (φ τ) q i a * jacMatrix3 (φ τ) q j b *
              lieDerivMetric3 Z₃ (quotientMetric3 S) (φ τ q) i j := by
        unfold lieDerivMetric3
        simp only [Fin.sum_univ_three, hsym_q 1 0, hsym_q 2 0, hsym_q 2 1]
        ring
      rw [hcalc]
      simp [hlie]
    have hconst : pullbackMetric3 (quotientMetric3 S) (φ t) q a b =
        pullbackMetric3 (quotientMetric3 S) (φ 0) q a b := by
      refine convex_univ.is_const_of_fderivWithin_eq_zero
        (fun τ _ => (hpb_hd τ).differentiableAt.differentiableWithinAt)
        (fun τ _ => ?_) trivial trivial
      rw [fderivWithin_univ]
      ext1
      simpa using (hpb_hd τ).deriv
    rw [hconst]
    have hJ0 : jacMatrix3 (φ 0) q = 1 := by
      ext i c
      unfold jacMatrix3; simp only [Matrix.of_apply, Matrix.one_apply]
      have hev : (fun z => φ 0 z i) =ᶠ[𝓝 q] (fun z => z i) := by
        filter_upwards [hW_open.mem_nhds hq] with z hz
        rw [hφ_zero z hz]
      rw [pderiv3_eq_of_eventuallyEq hev c]
      have hd : HasFDerivAt (coordCLM3 i) (coordCLM3 i) q := (coordCLM3 i).hasFDerivAt
      change fderiv ℝ (coordCLM3 i) q (basisVec3 c) = _
      rw [hd.fderiv]
      simp [coordCLM3, basisVec3]
    unfold pullbackMetric3
    rw [hJ0, hφ_zero q hq]
    simp
  -- Gronwall bound on `E(τ) = ∑_{i, a} (jacMatrix3 (φ τ) q i a)^2`
  have hJ_gronwall : ∀ (t C : ℝ), 1 ≤ C → ∀ q ∈ W,
      (∀ τ ∈ uIcc 0 t, ∀ k i : Fin 3, |pderiv3 k (fun y => Z₃ y i) (φ τ q)| ≤ C) →
      (∑ i : Fin 3, ∑ a : Fin 3, (jacMatrix3 (φ t) q i a) ^ 2) ≤
        Real.exp (6 * C * |t|) * 3 := by
    intro t C hC q hq hbd
    let E : ℝ → ℝ := fun τ => ∑ i : Fin 3, ∑ a : Fin 3, (jacMatrix3 (φ τ) q i a) ^ 2
    let dE : ℝ → ℝ := fun τ =>
      ∑ i : Fin 3, ∑ a : Fin 3,
        2 * jacMatrix3 (φ τ) q i a *
          (∑ k : Fin 3, jacMatrix3 (φ τ) q k a * pderiv3 k (fun y => Z₃ y i) (φ τ q))
    have hE_nn : ∀ τ ∈ uIcc 0 t, 0 ≤ E τ := fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hE_hd : ∀ τ ∈ uIcc 0 t, HasDerivAt E (dE τ) τ := by
      intro τ _
      refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun a _ => ?_
      have hd := hJ_hd τ q hq i a
      simpa only [← sq] using (hd.fun_mul hd).congr_deriv (by ring)
    have hE_bd : ∀ τ ∈ uIcc 0 t, |dE τ| ≤ (6 * C) * E τ := by
      intro τ hτ
      have h1 : |dE τ| ≤
          ∑ i : Fin 3, ∑ a : Fin 3, ∑ k : Fin 3,
            C * ((jacMatrix3 (φ τ) q i a) ^ 2 + (jacMatrix3 (φ τ) q k a) ^ 2) := by
        dsimp [dE]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
        rw [Finset.mul_sum]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hp_le := hbd τ hτ k i
        have h2ab : 2 * |jacMatrix3 (φ τ) q i a| * |jacMatrix3 (φ τ) q k a| ≤
            (jacMatrix3 (φ τ) q i a) ^ 2 + (jacMatrix3 (φ τ) q k a) ^ 2 := by
          have := sq_nonneg (|jacMatrix3 (φ τ) q i a| - |jacMatrix3 (φ τ) q k a|)
          nlinarith [sq_abs (jacMatrix3 (φ τ) q i a), sq_abs (jacMatrix3 (φ τ) q k a)]
        nlinarith [abs_nonneg (jacMatrix3 (φ τ) q i a), abs_nonneg (jacMatrix3 (φ τ) q k a),
          abs_nonneg (pderiv3 k (fun y => Z₃ y i) (φ τ q)), hC]
      have h2 : (∑ i : Fin 3, ∑ a : Fin 3, ∑ k : Fin 3,
          C * ((jacMatrix3 (φ τ) q i a) ^ 2 + (jacMatrix3 (φ τ) q k a) ^ 2)) = (6 * C) * E τ := by
        dsimp [E]; simp only [Fin.sum_univ_three]; ring
      rwa [h2] at h1
    have hE0 : E 0 = 3 := by
      have hJ0 : ∀ i a : Fin 3, jacMatrix3 (φ 0) q i a = if i = a then 1 else 0 := by
        intro i a
        unfold jacMatrix3; simp only [Matrix.of_apply]
        have hev : (fun z => φ 0 z i) =ᶠ[𝓝 q] (fun z => z i) := by
          filter_upwards [hW_open.mem_nhds hq] with z hz
          rw [hφ_zero z hz]
        rw [pderiv3_eq_of_eventuallyEq hev a]
        have hd : HasFDerivAt (coordCLM3 i) (coordCLM3 i) q := (coordCLM3 i).hasFDerivAt
        change fderiv ℝ (coordCLM3 i) q (basisVec3 a) = _
        rw [hd.fderiv]
        simp [coordCLM3, basisVec3]
      dsimp [E]
      simp [hJ0]
    have hgr := gronwall_le_exp_of_hasDerivAt_uIcc hE_nn hE_hd hE_bd
    rwa [sub_zero, hE0] at hgr
  exact ⟨hφ_cd, hφ_zero, hφ_maps, hφ_add, hpb4_eq, hpb3_eq, hJ_gronwall⟩

/-! ### 2. Straight-ray `h`-isometry-jet transport and periodic boundary orbit extension (Step 1) -/

/-- Ordering the three vectors followed by the matrix in row-major order
allows proofs about the packed flow to work one block at a time. -/
private def slot18 (k : Fin 18) : Fin 3 ⊕ Fin 3 ⊕ Fin 3 ⊕ (Fin 3 × Fin 3) :=
  if hx : k.val < 3 then .inl ⟨k.val, hx⟩
  else if hw : k.val < 6 then .inr (.inl ⟨k.val - 3, by omega⟩)
  else if hy : k.val < 9 then .inr (.inr (.inl ⟨k.val - 6, by omega⟩))
  else .inr (.inr (.inr (⟨(k.val - 9) / 3, by omega⟩, ⟨k.val % 3, by omega⟩)))

private def pack18 (x w y : Vec3) (J : Matrix (Fin 3) (Fin 3) ℝ) (k : Fin 18) : ℝ :=
  match slot18 k with
  | .inl i => x i
  | .inr (.inl i) => w i
  | .inr (.inr (.inl i)) => y i
  | .inr (.inr (.inr (m, b))) => J m b

private def unpackX18 (z : Fin 18 → ℝ) : Vec3 := ![z 0, z 1, z 2]
private def unpackW18 (z : Fin 18 → ℝ) : Vec3 := ![z 3, z 4, z 5]
private def unpackY18 (z : Fin 18 → ℝ) : Vec3 := ![z 6, z 7, z 8]
private def unpackJ18 (z : Fin 18 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![z 9, z 10, z 11], ![z 12, z 13, z 14], ![z 15, z 16, z 17]]

private lemma unpack_pack18 (x w y : Vec3) (J : Matrix (Fin 3) (Fin 3) ℝ) :
    unpackX18 (pack18 x w y J) = x ∧
    unpackW18 (pack18 x w y J) = w ∧
    unpackY18 (pack18 x w y J) = y ∧
    unpackJ18 (pack18 x w y J) = J := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i; fin_cases i <;> rfl
  · ext i; fin_cases i <;> rfl
  · ext i; fin_cases i <;> rfl
  · ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Step 1A of Radu Proposition 4.9 (`arXiv:2609.23872v3`, page 44):
if `p ∈ frontier H ∩ S.openErgoregion3` admits a smooth strictly `T`-null-convex supporting
function `(V_f, f₃)`, integrating the `18`-component straight-ray `quotientMetric3 S`-isometry-jet
ODE from an interior basepoint `x_0 = p - ε_0 • ∇f₃(p) ∈ {f₃ < 0} ∩ U_amb` produces a globally
smooth `2π`-periodic map `I_ext : ℝ → Vec3 → Vec3` agreeing with the spatial Killing flow
`φ_t(q) = spatialProj4 (Φ t (0, q))` on `{q ∈ euclidBall3 p r_p | f₃ q < 0}` and transporting
strict `T`-null-convex support along the entire boundary orbit `γ(t) = I_ext t p ∈ ∂H ∩ E⁺`. -/
private lemma exists_periodic_boundary_isometry_family4
    {S : RotatingDegenerateVacuumExterior4} {P : DegenerateCollarConvexityPackage4 S}
    {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    {H : Set Vec3} {Z : VecField4} {Φ : ℝ → Vec4 → Vec4}
    (hfam : IsMaximalFamilyExt4 S P ε₀ H Z Φ)
    {p : Vec3} (hp : p ∈ frontier H ∩ S.openErgoregion3)
    {V_f : Set Vec3} {f₃ : Vec3 → ℝ}
    (hVf_open : IsOpen V_f) (hp_Vf : p ∈ V_f) (_hVf_erg : V_f ⊆ S.openErgoregion3)
    (hf₃_cd : ContDiffOn ℝ (⊤ : ℕ∞) f₃ V_f) (hf₃_p : f₃ p = 0)
    (hf₃_H : ∀ q ∈ V_f ∩ H, 0 ≤ f₃ q)
    (hgrad_ne : ∃ i : Fin 3, pderiv3 i f₃ p ≠ 0)
    (hf₃_hess : ∀ u : Vec3, u ≠ 0 → dirDeriv3 f₃ p u = 0 →
      quadForm3 (quotientMetric3 S p) u = 0 →
      covHessian3 (quotientMetric3 S) f₃ p u u < 0) :
    let φ : ℝ → Vec3 → Vec3 := fun t q => spatialProj4 (Φ t (spacetimePoint4 0 q))
    ∃ (I_ext : ℝ → Vec3 → Vec3) (r_p : ℝ) (q_seq : ℕ → Vec3),
      0 < r_p ∧
      euclidBall3 p r_p ⊆ V_f ∧
      ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ × Vec3 => I_ext x.1 x.2) ∧
      (∀ t : ℝ, ∀ q : Vec3, I_ext (t + 2 * Real.pi) q = I_ext t q) ∧
      I_ext 0 p = p ∧
      (∀ t : ℝ, I_ext t p ∈ frontier H ∩ S.openErgoregion3) ∧
      (∀ t : ℝ, HasStrictTNullConvexSupportAt4 S H (I_ext t p)) ∧
      Tendsto q_seq atTop (𝓝 p) ∧
      (∀ n : ℕ, q_seq n ∈ euclidBall3 p r_p ∧ f₃ (q_seq n) < 0 ∧ q_seq n ∈ extDomain3 S P H) ∧
      (∀ t : ℝ, ∀ q ∈ euclidBall3 p r_p, f₃ q < 0 → I_ext t q = φ t q) := by
  intro φ
  let g_0 : Vec3 := fun i => pderiv3 i f₃ p
  have hadm := hfam.toAdmissible
  have hpflow := hfam.periodic_flow.toIsPeriodicKillingFlow4
  have hW_open : IsOpen (extDomain3 S P H) := hadm.W_open
  have hW_sub_Ω : extDomain3 S P H ⊆ S.Ω₃ := hadm.W_sub_Q.trans S.Q_sub_Ω₃
  let h : Sym2Field3 := quotientMetric3 S
  let Z₃ : VecField3 := fun q => spatialProj4 (Z (spacetimePoint4 0 q))
  have hh_cd_Ω : ∀ i j : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun q => h q i j) S.Ω₃ :=
    contDiffOn_quotientMetric3 S
  have hh_symm_erg : ∀ q ∈ S.openErgoregion3, (h q).IsSymm :=
    fun q hq => (isLorentzianMatrix3_quotientMetric3 S hq).symm
  have hh_det_erg : ∀ q ∈ S.openErgoregion3, IsUnit (h q).det :=
    fun q hq => isUnit_iff_ne_zero.mpr (ne_of_lt (isLorentzianMatrix3_quotientMetric3 S hq).det_neg)
  obtain ⟨hφ_cd, hφ_zero, hφ_maps, hφ_add, _, hφ_pb3, hφ_J_bd⟩ :=
    spatial_flow_pullbackMetric3_and_jac_bound S hW_open hW_sub_Ω hpflow
  change (∀ t₁ t₂ : ℝ, ∀ q ∈ extDomain3 S P H, φ (t₁ + t₂) q = φ t₁ (φ t₂ q)) at hφ_add
  change (∀ q ∈ extDomain3 S P H, φ 0 q = q) at hφ_zero
  change (∀ t : ℝ, ∀ q ∈ extDomain3 S P H, φ t q ∈ extDomain3 S P H) at hφ_maps
  have hφ_per : ∀ t : ℝ, ∀ q ∈ extDomain3 S P H, φ (t + 2 * Real.pi) q = φ t q := by
    intro t q hq
    rw [add_comm t (2 * Real.pi), hφ_add (2 * Real.pi) t q hq]
    have hx : spacetimePoint4 0 (φ t q) ∈ stationaryCylinder4 (extDomain3 S P H) :=
      (mem_stationaryCylinder4_spacetimePoint4 _ 0 _).mpr (hφ_maps t q hq)
    ext i
    change Φ (2 * Real.pi) (spacetimePoint4 0 (φ t q)) i.succ = (φ t q) i
    rw [hpflow.flow_period _ hx]; simp [spacetimePoint4]
  have hφ_zsmul_per : ∀ (k : ℤ) (t : ℝ), ∀ q ∈ extDomain3 S P H,
      φ (t + (k : ℝ) * (2 * Real.pi)) q = φ t q := by
    intro k
    induction k using Int.induction_on with
    | zero => intro t q _; simp
    | succ m ih =>
        intro t q hq
        have hrw : t + (((m : ℤ) + 1 : ℤ) : ℝ) * (2 * Real.pi) =
            (t + ((m : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
        rw [hrw, hφ_per _ q hq, ih t q hq]
    | pred m ih =>
        intro t q hq
        have hrw : t + ((-(m : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi) + 2 * Real.pi =
            t + (-(m : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
        have h1 := hφ_per (t + ((-(m : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi)) q hq
        rw [hrw] at h1
        rw [← h1]
        simpa using ih t q hq
  -- Compact orbit enclosure `K_orb` and uniform `C¹` bound `C_orb`
  obtain ⟨U_amb, K_orb, hU_amb_open, hp_Uamb, hU_amb_erg, hK_orb_cpt, hK_orb_erg,
    hU_amb_sdiff, hU_amb_orb⟩ := maximal_ext_orbit_in_compact_ergoregion hfam hp
  obtain ⟨C_orb, _, hC_orb_ge1, _, _, hC_orb_bds⟩ :=
    maximal_ext_compact_ergoregion_c1_bounds hε₀ hfam hK_orb_cpt hK_orb_erg
  have hJ_unif_bd : ∀ t : ℝ, ∀ q ∈ U_amb \ H,
      (∑ i : Fin 3, ∑ a : Fin 3, (jacMatrix3 (φ t) q i a) ^ 2) ≤
        Real.exp (6 * C_orb * (2 * Real.pi)) * 3 := by
    intro t q hq
    have hq_W : q ∈ extDomain3 S P H := by
      have : q ∈ U_amb ∩ extDomain3 S P H := by rwa [← hU_amb_sdiff]
      exact this.2
    have h2pi_pos : 0 < 2 * Real.pi := Real.two_pi_pos
    let k : ℤ := Int.floor (t / (2 * Real.pi))
    let t₀ : ℝ := t - (k : ℝ) * (2 * Real.pi)
    have ht₀_nn : 0 ≤ t₀ := by
      dsimp [t₀, k]
      have := Int.floor_le (t / (2 * Real.pi))
      have := (le_div_iff₀ h2pi_pos).mp this
      linarith
    have ht₀_le : t₀ ≤ 2 * Real.pi := by
      dsimp [t₀, k]
      have := Int.lt_floor_add_one (t / (2 * Real.pi))
      have := (div_lt_iff₀ h2pi_pos).mp this
      linarith
    have hev_t : φ t =ᶠ[𝓝 q] φ t₀ := by
      filter_upwards [hW_open.mem_nhds hq_W] with z hz
      have hsum : t₀ + (k : ℝ) * (2 * Real.pi) = t := by dsimp [t₀]; ring
      rw [← hsum, hφ_zsmul_per k t₀ z hz]
    have hJ_eq : jacMatrix3 (φ t) q = jacMatrix3 (φ t₀) q := by
      ext i a; unfold jacMatrix3; simp only [Matrix.of_apply]
      exact pderiv3_eq_of_eventuallyEq (hev_t.fun_comp (fun v : Vec3 => v i)) a
    rw [hJ_eq]
    have hbd_t₀ := hφ_J_bd t₀ C_orb hC_orb_ge1 q hq_W fun τ _ k' i =>
      (hC_orb_bds (φ τ q) (hU_amb_orb q hq τ).1).2.2.1 k' i.succ
    refine hbd_t₀.trans ?_
    rw [abs_of_nonneg ht₀_nn]
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (by nlinarith [hC_orb_ge1, ht₀_le])) (by norm_num)
  -- Smooth compact neighborhood `K_sp ⊆ S.openErgoregion3` of `K_orb ∪ {p}`
  obtain ⟨V_sp, K_sp, _, hV_sp_open, hK_sp_cpt, hKp_Vsp, hVsp_Ksp, hKsp_erg, _, _, _⟩ :=
    exists_smooth_compact_cutoff3 S.isOpen_openErgoregion3
      (hK_orb_cpt.union isCompact_singleton)
      (union_subset hK_orb_erg (singleton_subset_iff.mpr hp.2))
  -- Choose radius `r_g > 0` around `p` where `|∇f₃(z) - g_0| ≤ |g_0| / 4`
  have hg₀_ne : g_0 ≠ 0 := by
    obtain ⟨i, hi⟩ := hgrad_ne
    intro h0; exact hi (congr_fun h0 i)
  have hg₀_norm_pos : 0 < euclidNorm3 g_0 := by
    by_contra hle; push Not at hle
    exact hg₀_ne ((euclidNorm3_eq_zero_iff g_0).mp
      (le_antisymm hle (by rw [euclidNorm3_eq_sqrt]; exact Real.sqrt_nonneg _)))
  have hg₀_sq_pos : 0 < euclidSqFin 3 g_0 := by
    rw [← sq_euclidNorm3']; exact sq_pos_of_pos hg₀_norm_pos
  have hp_inter3 : p ∈ V_f ∩ U_amb ∩ V_sp :=
    ⟨⟨hp_Vf, hp_Uamb⟩, hKp_Vsp (Or.inr rfl)⟩
  have hinter3_open : IsOpen (V_f ∩ U_amb ∩ V_sp) :=
    (hVf_open.inter hU_amb_open).inter hV_sp_open
  obtain ⟨R_0, hR_0_pos, hR_0_sub⟩ := Metric.isOpen_iff.mp hinter3_open p hp_inter3
  have hgrad_cont : ContinuousAt (fun z : Vec3 => euclidNorm3 ((fun i => pderiv3 i f₃ z) - g_0)) p := by
    have hdiff_cont : ContinuousAt (fun z : Vec3 => (fun i => pderiv3 i f₃ z) - g_0) p := by
      refine (continuousAt_pi.mpr fun i => ?_).sub continuousAt_const
      exact ((contDiffOn_pderiv3_top i hVf_open hf₃_cd).continuousOn.continuousAt
        (hVf_open.mem_nhds hp_Vf))
    exact continuous_euclidNorm3.continuousAt.comp hdiff_cont
  have hgrad_at_p : euclidNorm3 ((fun i => pderiv3 i f₃ p) - g_0) = 0 := by
    change euclidNorm3 (g_0 - g_0) = 0
    rw [sub_self, (euclidNorm3_eq_zero_iff 0).mpr rfl]
  obtain ⟨R_1, hR_1_pos, hR_1_bd⟩ :=
    Metric.continuousAt_iff.mp hgrad_cont (euclidNorm3 g_0 / 4) (by positivity)
  let r_g : ℝ := min R_0 R_1 / 2
  have hr_g_pos : 0 < r_g := half_pos (lt_min hR_0_pos hR_1_pos)
  have hKg_sub : euclidClosedBall3 p r_g ⊆ V_f ∩ U_amb ∩ V_sp := by
    intro z hz
    have hnz : euclidNorm3 (z - p) ≤ r_g :=
      (mem_euclidClosedBall3_iff_norm hr_g_pos.le).mp hz
    apply hR_0_sub
    rw [mem_ball, dist_eq_norm]
    have := norm_pi_le_euclidNorm3 (z - p)
    have hr0 : r_g < R_0 :=
      lt_of_lt_of_le (half_lt_self (lt_min hR_0_pos hR_1_pos)) (min_le_left _ _)
    linarith
  have hKg_grad : ∀ z ∈ euclidClosedBall3 p r_g,
      euclidNorm3 ((fun i => pderiv3 i f₃ z) - g_0) ≤ euclidNorm3 g_0 / 4 := by
    intro z hz
    have hnz : euclidNorm3 (z - p) ≤ r_g :=
      (mem_euclidClosedBall3_iff_norm hr_g_pos.le).mp hz
    have hr1 : r_g < R_1 :=
      lt_of_lt_of_le (half_lt_self (lt_min hR_0_pos hR_1_pos)) (min_le_right _ _)
    have hd : dist z p < R_1 := by
      rw [dist_eq_norm]
      exact lt_of_le_of_lt (norm_pi_le_euclidNorm3 (z - p)) (lt_of_le_of_lt hnz hr1)
    have hb := hR_1_bd hd
    rw [hgrad_at_p, Real.dist_eq, sub_zero,
      abs_of_nonneg (by rw [euclidNorm3_eq_sqrt]; exact Real.sqrt_nonneg _)] at hb
    exact hb.le
  -- Basepoint `x_0 = p - ε_0 • g_0` and ball radius `r_p = r_g / 8`
  let ε_0 : ℝ := r_g / (2 * euclidNorm3 g_0)
  have hε_0_pos : 0 < ε_0 := div_pos hr_g_pos (by positivity)
  let x_0 : Vec3 := p - ε_0 • g_0
  let r_p : ℝ := r_g / 8
  have hr_p_pos : 0 < r_p := by dsimp [r_p]; positivity
  have hx0_sub_p : x_0 - p = (-ε_0) • g_0 := by
    ext i; dsimp [x_0]; ring
  have hx0_norm : euclidNorm3 (x_0 - p) = 4 * r_p := by
    rw [hx0_sub_p, euclidNorm3_smul, abs_neg, abs_of_pos hε_0_pos]
    dsimp [ε_0, r_p]
    field_simp [ne_of_gt hg₀_norm_pos]
    ring
  have hBp_Vf : euclidBall3 p r_p ⊆ V_f := fun q hq => by
    have hnq : euclidNorm3 (q - p) < r_p := (mem_euclidBall3_iff_norm hr_p_pos).mp hq
    exact (hKg_sub ((mem_euclidClosedBall3_iff_norm hr_g_pos.le).mpr
      (by dsimp [r_p] at hnq; linarith))).1.1
  -- Segment `[x_0, q]` monotonicity of `f₃` for every `q ∈ euclidClosedBall3 p r_p`
  have hseg_props : ∀ q ∈ euclidClosedBall3 p r_p,
      euclidSqFin 3 (q - x_0) ≤ r_g ^ 2 ∧
      (∀ s ∈ Icc (0 : ℝ) 1, x_0 + s • (q - x_0) ∈ euclidClosedBall3 p r_g) ∧
      (∀ s ∈ Icc (0 : ℝ) 1,
        0 < dirDeriv3 f₃ (x_0 + s • (q - x_0)) (q - x_0)) := by
    intro q hq
    have hqp : euclidNorm3 (q - p) ≤ r_p :=
      (mem_euclidClosedBall3_iff_norm hr_p_pos.le).mp hq
    have hqx0_norm : euclidNorm3 (q - x_0) ≤ 5 * r_p := by
      have hsplit : q - x_0 = (q - p) - (x_0 - p) := by abel
      rw [hsplit]
      calc euclidNorm3 ((q - p) - (x_0 - p))
          = euclidNorm3 ((q - p) + -(x_0 - p)) := by rw [sub_eq_add_neg]
        _ ≤ euclidNorm3 (q - p) + euclidNorm3 (-(x_0 - p)) := euclidNorm3_add_le _ _
        _ = euclidNorm3 (q - p) + euclidNorm3 (x_0 - p) := by rw [euclidNorm3_neg]
        _ ≤ r_p + 4 * r_p := by linarith [hx0_norm]
        _ = 5 * r_p := by ring
    have hqx0_nn : 0 ≤ euclidNorm3 (q - x_0) := by
      rw [euclidNorm3_eq_sqrt]; exact Real.sqrt_nonneg _
    have hqx0_sq : euclidSqFin 3 (q - x_0) ≤ r_g ^ 2 := by
      rw [← sq_euclidNorm3']
      have h5 : 5 * r_p ≤ r_g := by dsimp [r_p]; linarith
      exact sq_le_sq' (by linarith [hr_g_pos, hqx0_nn]) (hqx0_norm.trans h5)
    have hseg_Kg : ∀ s ∈ Icc (0 : ℝ) 1, x_0 + s • (q - x_0) ∈ euclidClosedBall3 p r_g := by
      intro s hs
      rw [mem_euclidClosedBall3_iff_norm hr_g_pos.le]
      have hcomb : (x_0 + s • (q - x_0)) - p = (1 - s) • (x_0 - p) + s • (q - p) := by
        ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [hcomb]
      calc euclidNorm3 ((1 - s) • (x_0 - p) + s • (q - p))
          ≤ euclidNorm3 ((1 - s) • (x_0 - p)) + euclidNorm3 (s • (q - p)) :=
            euclidNorm3_add_le _ _
        _ = (1 - s) * euclidNorm3 (x_0 - p) + s * euclidNorm3 (q - p) := by
            rw [euclidNorm3_smul, euclidNorm3_smul,
              abs_of_nonneg (by linarith [hs.2]), abs_of_nonneg hs.1]
        _ ≤ (1 - s) * (4 * r_p) + s * r_p := by
            rw [hx0_norm]; nlinarith [hs.1, hqp]
        _ ≤ r_g := by dsimp [r_p]; nlinarith [hs.1, hs.2, hr_g_pos]
    refine ⟨hqx0_sq, hseg_Kg, fun s hs => ?_⟩
    let z := x_0 + s • (q - x_0)
    have hz_Kg : z ∈ euclidClosedBall3 p r_g := hseg_Kg s hs
    let df_z : Vec3 := fun i => pderiv3 i f₃ z
    have hdd_eq : dirDeriv3 f₃ z (q - x_0) =
        euclidDot3 g_0 (q - x_0) + euclidDot3 (df_z - g_0) (q - x_0) := by
      unfold dirDeriv3 euclidDot3
      simp only [df_z, Pi.sub_apply, Fin.sum_univ_three]; ring
    have hqx0_vec : q - x_0 = ε_0 • g_0 + (q - p) := by
      ext i; dsimp [x_0]; ring
    have hdot1 : euclidDot3 g_0 (q - x_0) ≥ 3 * r_p * euclidNorm3 g_0 := by
      have hlin : euclidDot3 g_0 (q - x_0) =
          ε_0 * euclidSqFin 3 g_0 + euclidDot3 g_0 (q - p) := by
        rw [hqx0_vec]; unfold euclidDot3 euclidSqFin
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
      have hε_sq : ε_0 * euclidSqFin 3 g_0 = 4 * r_p * euclidNorm3 g_0 := by
        rw [← sq_euclidNorm3']; dsimp [ε_0, r_p]
        field_simp [ne_of_gt hg₀_norm_pos]; ring
      have hcs1 : |euclidDot3 g_0 (q - p)| ≤ euclidNorm3 g_0 * r_p :=
        (abs_euclidDot3_le g_0 (q - p)).trans
          (mul_le_mul_of_nonneg_left hqp hg₀_norm_pos.le)
      have hlow := (abs_le.mp hcs1).1
      linarith
    have hcs2 : |euclidDot3 (df_z - g_0) (q - x_0)| ≤ (5 / 4) * r_p * euclidNorm3 g_0 := by
      have h1 : |euclidDot3 (df_z - g_0) (q - x_0)| ≤
          euclidNorm3 (df_z - g_0) * euclidNorm3 (q - x_0) := by
        rw [euclidNorm3_eq_sqrt, euclidNorm3_eq_sqrt]
        exact abs_euclidDot3_le (df_z - g_0) (q - x_0)
      have h2 : euclidNorm3 (df_z - g_0) ≤ euclidNorm3 g_0 / 4 := hKg_grad z hz_Kg
      have hdf_nn : 0 ≤ euclidNorm3 (df_z - g_0) := by
        rw [euclidNorm3_eq_sqrt]; exact Real.sqrt_nonneg _
      have hmul : euclidNorm3 (df_z - g_0) * euclidNorm3 (q - x_0) ≤
          (euclidNorm3 g_0 / 4) * (5 * r_p) :=
        mul_le_mul h2 hqx0_norm hqx0_nn (by positivity)
      linarith
    have hlow2 := (abs_le.mp hcs2).1
    have hpos_prod : 0 < r_p * euclidNorm3 g_0 := mul_pos hr_p_pos hg₀_norm_pos
    linarith
  -- Deduce `f₃(x_0 + s • (q - x_0)) ≤ f₃ q` for `s ∈ [0, 1]`, and `f₃ x_0 < 0`
  have hf₃_seg_mono : ∀ q ∈ euclidClosedBall3 p r_p,
      (∀ s ∈ Icc (0 : ℝ) 1, f₃ (x_0 + s • (q - x_0)) ≤ f₃ q) ∧
      f₃ x_0 < f₃ q := by
    intro q hq
    obtain ⟨_, hseg_Kg, hdd_pos⟩ := hseg_props q hq
    let ψ : ℝ → ℝ := fun s => f₃ (x_0 + s • (q - x_0))
    have hψ_hd : ∀ s ∈ Icc (0 : ℝ) 1,
        HasDerivAt ψ (dirDeriv3 f₃ (x_0 + s • (q - x_0)) (q - x_0)) s := by
      intro s hs
      have hz_Vf : x_0 + s • (q - x_0) ∈ V_f := (hKg_sub (hseg_Kg s hs)).1.1
      have hfd : DifferentiableAt ℝ f₃ (x_0 + s • (q - x_0)) :=
        ((hf₃_cd.contDiffAt (hVf_open.mem_nhds hz_Vf)).of_le (by simp)).differentiableAt
          one_ne_zero
      have hγ_hd : ∀ i : Fin 3, HasDerivAt (fun τ => (x_0 + τ • (q - x_0)) i) ((q - x_0) i) s :=
        fun i => by
          simpa [Pi.add_apply, Pi.smul_apply] using
            ((hasDerivAt_id' s).mul_const ((q - x_0) i)).const_add (x_0 i)
      exact hasDerivAt_comp_vec3 hfd hγ_hd
    have hψ_cont : ContinuousOn ψ (Icc 0 1) :=
      fun s hs => (hψ_hd s hs).continuousAt.continuousWithinAt
    have hψ_diff : DifferentiableOn ℝ ψ (interior (Icc 0 1)) :=
      fun s hs => (hψ_hd s (interior_subset hs)).differentiableAt.differentiableWithinAt
    have hψ_strict : StrictMonoOn ψ (Icc 0 1) :=
      strictMonoOn_of_deriv_pos (convex_Icc 0 1) hψ_cont fun s hs => by
        have hs_cc : s ∈ Icc (0 : ℝ) 1 := interior_subset hs
        rw [(hψ_hd s hs_cc).deriv]
        exact hdd_pos s hs_cc
    have hψ1 : ψ 1 = f₃ q := by
      dsimp [ψ]; congr 1; ext i; simp
    have hψ0 : ψ 0 = f₃ x_0 := by
      dsimp [ψ]; congr 1; ext i; simp
    refine ⟨fun s hs => ?_, ?_⟩
    · rw [← hψ1]
      rcases eq_or_lt_of_le hs.2 with rfl | hlt
      · exact le_rfl
      · exact (hψ_strict hs ⟨zero_le_one, le_rfl⟩ hlt).le
    · rw [← hψ0, ← hψ1]
      exact hψ_strict ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_lt_one
  have hp_clBp : p ∈ euclidClosedBall3 p r_p :=
    (mem_euclidClosedBall3_iff_norm hr_p_pos.le).mpr
      (by rw [sub_self, (euclidNorm3_eq_zero_iff 0).mpr rfl]; exact hr_p_pos.le)
  have hf₃_x0_neg : f₃ x_0 < 0 := by
    have hlt := (hf₃_seg_mono p hp_clBp).2
    rwa [hf₃_p] at hlt
  have hx0_Kg : x_0 ∈ euclidClosedBall3 p r_g := by
    have h0 := (hseg_props p hp_clBp).2.1 0 ⟨le_rfl, zero_le_one⟩
    simpa using h0
  have hx0_Uamb_sdiff : x_0 ∈ U_amb \ H := by
    refine ⟨(hKg_sub hx0_Kg).1.2, fun hxH => ?_⟩
    exact not_le_of_gt hf₃_x0_neg (hf₃_H x_0 ⟨(hKg_sub hx0_Kg).1.1, hxH⟩)
  have hx0_W : x_0 ∈ extDomain3 S P H := by
    have : x_0 ∈ U_amb ∩ extDomain3 S P H := by rwa [← hU_amb_sdiff]
    exact this.2
  -- Set up the `18`-component straight-ray `h`-isometry-jet autonomous ODE
  let U_18 : Set (Fin 18 → ℝ) :=
    {z | unpackX18 z ∈ S.openErgoregion3 ∧ unpackY18 z ∈ S.openErgoregion3}
  have hcont_X18 : Continuous unpackX18 :=
    continuous_pi fun i => by fin_cases i <;> exact continuous_apply _
  have hcont_W18 : Continuous unpackW18 :=
    continuous_pi fun i => by fin_cases i <;> exact continuous_apply _
  have hcont_Y18 : Continuous unpackY18 :=
    continuous_pi fun i => by fin_cases i <;> exact continuous_apply _
  have hU18_open : IsOpen U_18 :=
    (S.isOpen_openErgoregion3.preimage hcont_X18).inter
      (S.isOpen_openErgoregion3.preimage hcont_Y18)
  let F_18 : (Fin 18 → ℝ) → (Fin 18 → ℝ) := fun z =>
    let x := unpackX18 z
    let w := unpackW18 z
    let y := unpackY18 z
    let J := unpackJ18 z
    pack18 w 0
      (fun m => ∑ a : Fin 3, J m a * w a)
      (Matrix.of fun m b =>
        ∑ a : Fin 3, w a *
          ((∑ d : Fin 3, J m d * christoffel3 h x d a b) -
           (∑ i : Fin 3, ∑ j : Fin 3, christoffel3 h y m i j * J i a * J j b)))
  have hF18_cd : ContDiffOn ℝ (⊤ : ℕ∞) F_18 U_18 := by
    have hX_cd : ContDiff ℝ (⊤ : ℕ∞) unpackX18 :=
      contDiff_pi.mpr fun i => by
        fin_cases i <;> exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 18 => ℝ) _).contDiff
    have hW_cd : ContDiff ℝ (⊤ : ℕ∞) unpackW18 :=
      contDiff_pi.mpr fun i => by
        fin_cases i <;> exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 18 => ℝ) _).contDiff
    have hY_cd : ContDiff ℝ (⊤ : ℕ∞) unpackY18 :=
      contDiff_pi.mpr fun i => by
        fin_cases i <;> exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 18 => ℝ) _).contDiff
    have hJ_cd : ∀ i j : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => unpackJ18 z i j) U_18 := by
      intro i j
      fin_cases i <;> fin_cases j <;>
        exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 18 => ℝ) _).contDiff).contDiffOn
    have hΓ_erg : ∀ k i j : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun q => christoffel3 h q k i j)
        S.openErgoregion3 :=
      contDiffOn_christoffel3_quotientMetric3 S
    have hΓX : ∀ d a b : Fin 3,
        ContDiffOn ℝ (⊤ : ℕ∞) (fun z => christoffel3 h (unpackX18 z) d a b) U_18 :=
      fun d a b => (hΓ_erg d a b).comp hX_cd.contDiffOn (fun _ hz => hz.1)
    have hΓY : ∀ m i j : Fin 3,
        ContDiffOn ℝ (⊤ : ℕ∞) (fun z => christoffel3 h (unpackY18 z) m i j) U_18 :=
      fun m i j => (hΓ_erg m i j).comp hY_cd.contDiffOn (fun _ hz => hz.2)
    have hw_i : ∀ a : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => unpackW18 z a) U_18 :=
      fun a => ((coordCLM3 a).contDiff.comp hW_cd).contDiffOn
    have hy_rhs : ∀ m : Fin 3,
        ContDiffOn ℝ (⊤ : ℕ∞) (fun z => ∑ a : Fin 3, unpackJ18 z m a * unpackW18 z a) U_18 :=
      fun m => ContDiffOn.sum fun a _ => (hJ_cd m a).mul (hw_i a)
    have hJ_rhs : ∀ m b : Fin 3,
        ContDiffOn ℝ (⊤ : ℕ∞)
          (fun z => ∑ a : Fin 3, unpackW18 z a *
            ((∑ d : Fin 3, unpackJ18 z m d * christoffel3 h (unpackX18 z) d a b) -
             (∑ i : Fin 3, ∑ j : Fin 3,
               christoffel3 h (unpackY18 z) m i j * unpackJ18 z i a * unpackJ18 z j b))) U_18 :=
      fun m b => ContDiffOn.sum fun a _ => (hw_i a).mul
        ((ContDiffOn.sum fun d _ => (hJ_cd m d).mul (hΓX d a b)).sub
          (ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
            ((hΓY m i j).mul (hJ_cd i a)).mul (hJ_cd j b)))
    rw [contDiffOn_pi]
    intro k
    rcases he : slot18 k with i | i | i | ⟨m, b⟩ <;> simp only [F_18, pack18, he]
    · exact hw_i i
    · exact contDiffOn_const
    · exact hy_rhs i
    · exact hJ_rhs m b
  let M_Jsq : ℝ := Real.exp (6 * C_orb * (2 * Real.pi)) * 3 + 1
  have hMJsq_pos : 0 < M_Jsq := by dsimp [M_Jsq]; positivity
  let K_18 : Set (Fin 18 → ℝ) :=
    {z | unpackX18 z ∈ K_sp ∧ euclidSqFin 3 (unpackW18 z) ≤ r_g ^ 2 ∧
      unpackY18 z ∈ K_sp ∧
      (∑ m : Fin 3, ∑ b : Fin 3, (unpackJ18 z m b) ^ 2) ≤ M_Jsq}
  have hcont_Jsq18 : Continuous (fun z : Fin 18 → ℝ =>
      ∑ m : Fin 3, ∑ b : Fin 3, (unpackJ18 z m b) ^ 2) := by
    refine continuous_finsetSum Finset.univ fun m _ =>
      continuous_finsetSum Finset.univ fun b _ => ?_
    fin_cases m <;> fin_cases b <;> exact (continuous_apply _).pow 2
  have hK18_closed : IsClosed K_18 :=
    (hK_sp_cpt.isClosed.preimage hcont_X18).inter
      ((isClosed_le (continuous_euclidSqFin3.comp hcont_W18) continuous_const).inter
        ((hK_sp_cpt.isClosed.preimage hcont_Y18).inter
          (isClosed_le hcont_Jsq18 continuous_const)))
  have hK18_bdd : Bornology.IsBounded K_18 := by
    obtain ⟨B_sp, hB_sp⟩ := Metric.isBounded_iff_subset_closedBall 0 |>.mp hK_sp_cpt.isBounded
    let B_tot : ℝ := |B_sp| + r_g + Real.sqrt M_Jsq + 1
    have hBtot_nn : 0 ≤ B_tot := by dsimp [B_tot]; positivity
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨B_tot, fun z ⟨hzX, hzW, hzY, hzJ⟩ => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hBtot_nn]
    intro k; rw [Real.norm_eq_abs]
    have hX_le : ∀ i : Fin 3, |unpackX18 z i| ≤ |B_sp| := fun i => by
      have h1 := mem_closedBall_zero_iff.mp (hB_sp hzX)
      have h2 := (norm_le_pi_norm (unpackX18 z) i).trans h1
      rw [Real.norm_eq_abs] at h2
      exact h2.trans (le_abs_self _)
    have hY_le : ∀ i : Fin 3, |unpackY18 z i| ≤ |B_sp| := fun i => by
      have h1 := mem_closedBall_zero_iff.mp (hB_sp hzY)
      have h2 := (norm_le_pi_norm (unpackY18 z) i).trans h1
      rw [Real.norm_eq_abs] at h2
      exact h2.trans (le_abs_self _)
    have hW_le : ∀ i : Fin 3, |unpackW18 z i| ≤ r_g := fun i => by
      have hi : (unpackW18 z i) ^ 2 ≤ r_g ^ 2 :=
        (Finset.single_le_sum (f := fun j : Fin 3 => (unpackW18 z j) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans hzW
      have := Real.sqrt_le_sqrt hi
      rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq hr_g_pos.le] at this
    have hJ_le : ∀ m b : Fin 3, |unpackJ18 z m b| ≤ Real.sqrt M_Jsq := fun m b => by
      have h1 : (unpackJ18 z m b) ^ 2 ≤ ∑ b' : Fin 3, (unpackJ18 z m b') ^ 2 :=
        Finset.single_le_sum (f := fun b' : Fin 3 => (unpackJ18 z m b') ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ b)
      have h2 : (∑ b' : Fin 3, (unpackJ18 z m b') ^ 2) ≤
          ∑ m' : Fin 3, ∑ b' : Fin 3, (unpackJ18 z m' b') ^ 2 :=
        Finset.single_le_sum (f := fun m' : Fin 3 => ∑ b' : Fin 3, (unpackJ18 z m' b') ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ m)
      have := Real.sqrt_le_sqrt ((h1.trans h2).trans hzJ)
      rwa [Real.sqrt_sq_eq_abs] at this
    have hpos_aux : 0 ≤ r_g + Real.sqrt M_Jsq + 1 := by positivity
    have hpos_aux2 : 0 ≤ |B_sp| + Real.sqrt M_Jsq + 1 := by positivity
    have hpos_aux3 : 0 ≤ |B_sp| + r_g + 1 := by positivity
    have hpack : pack18 (unpackX18 z) (unpackW18 z) (unpackY18 z) (unpackJ18 z) k = z k := by
      fin_cases k <;> rfl
    rw [← hpack]
    rcases he : slot18 k with i | i | i | ⟨m, b⟩ <;> simp only [pack18, he]
    · exact (hX_le i).trans (by dsimp [B_tot]; linarith)
    · exact (hW_le i).trans (by dsimp [B_tot]; linarith)
    · exact (hY_le i).trans (by dsimp [B_tot]; linarith)
    · exact (hJ_le m b).trans (by dsimp [B_tot]; linarith)
  have hK18_cpt : IsCompact K_18 := Metric.isCompact_of_isClosed_isBounded hK18_closed hK18_bdd
  have hK18_sub : K_18 ⊆ U_18 := fun _ ⟨hX, _, hY, _⟩ => ⟨hKsp_erg hX, hKsp_erg hY⟩
  obtain ⟨V_18, F_18_cut, Φ_18, _, hK18_V18, _, hF18_cut_cd, hF18_cut_eq,
    hΦ18_cd, hΦ18_zero, _, hΦ18_ode⟩ :=
    exists_global_cutoff_ode_flow_fin hU18_open hK18_cpt hK18_sub hF18_cd
  let z_init : ℝ → Vec3 → (Fin 18 → ℝ) := fun t q =>
    pack18 x_0 (q - x_0) (φ t x_0) (jacMatrix3 (φ t) x_0)
  let I_ext : ℝ → Vec3 → Vec3 := fun t q => unpackY18 (Φ_18 1 (z_init t q))
  -- Smoothness and `2π`-periodicity of `I_ext`
  have hz_init_cd : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ × Vec3 => z_init x.1 x.2) := by
    have hφ_x0_cd : ∀ i : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => φ t x_0 i) := fun i => by
      rw [contDiff_iff_contDiffAt]
      intro t
      exact ((hφ_cd i).contDiffAt
        ((isOpen_univ.prod hW_open).mem_nhds ⟨trivial, hx0_W⟩)).comp t
        (contDiffAt_id.prodMk contDiffAt_const)
    have hJ_x0_cd : ∀ m b : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => jacMatrix3 (φ t) x_0 m b) := by
      intro m b
      rw [contDiff_iff_contDiffAt]
      intro t
      let F_m : ℝ × Vec3 → ℝ := fun w => φ w.1 w.2 m
      have hFm_at : ∀ τ : ℝ, ContDiffAt ℝ (⊤ : ℕ∞) F_m (τ, x_0) := fun τ =>
        (hφ_cd m).contDiffAt ((isOpen_univ.prod hW_open).mem_nhds ⟨trivial, hx0_W⟩)
      let ev_b : ((ℝ × Vec3) →L[ℝ] ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.apply ℝ ℝ (0, basisVec3 b)
      have heq_ev : (fun τ : ℝ => jacMatrix3 (φ τ) x_0 m b) =
          fun τ : ℝ => ev_b (fderiv ℝ F_m (τ, x_0)) := by
        ext τ
        unfold jacMatrix3 pderiv3; simp only [Matrix.of_apply]
        have hdF : DifferentiableAt ℝ F_m (τ, x_0) :=
          ((hFm_at τ).of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).differentiableAt one_ne_zero
        have hinr : HasFDerivAt (fun w : Vec3 => (τ, w)) (ContinuousLinearMap.inr ℝ ℝ Vec3) x_0 := by
          have h0 := ((ContinuousLinearMap.inr ℝ ℝ Vec3).hasFDerivAt (x := x_0)).const_add
            (τ, (0 : Vec3))
          convert h0 using 1; funext w; exact Prod.ext (by simp) (by ext j; simp)
        have hc : HasFDerivAt (fun z : Vec3 => F_m (τ, z))
            ((fderiv ℝ F_m (τ, x_0)).comp (ContinuousLinearMap.inr ℝ ℝ Vec3)) x_0 :=
          hdF.hasFDerivAt.comp x_0 hinr
        change fderiv ℝ (fun z : Vec3 => F_m (τ, z)) x_0 (basisVec3 b) = _
        rw [hc.fderiv]; rfl
      rw [heq_ev]
      have hfd_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fderiv ℝ F_m) (t, x_0) :=
        (hFm_at t).fderiv_right (m := (⊤ : ℕ∞)) (by simp)
      exact ev_b.contDiff.contDiffAt.comp t
        (hfd_cd.comp t (contDiffAt_id.prodMk contDiffAt_const))
    refine contDiff_pi.mpr fun k => ?_
    rcases he : slot18 k with i | i | i | ⟨m, b⟩ <;> simp only [z_init, pack18, he]
    · exact contDiff_const
    · exact ((coordCLM3 i).contDiff.comp contDiff_snd).sub contDiff_const
    · exact (hφ_x0_cd i).comp contDiff_fst
    · exact (hJ_x0_cd m b).comp contDiff_fst
  have hY18_cd : ContDiff ℝ (⊤ : ℕ∞) unpackY18 :=
    contDiff_pi.mpr fun i => by
      fin_cases i <;> exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 18 => ℝ) _).contDiff
  have hI_ext_cd : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ × Vec3 => I_ext x.1 x.2) :=
    hY18_cd.comp (hΦ18_cd.comp (contDiff_const.prodMk hz_init_cd))
  have hI_ext_per : ∀ t : ℝ, ∀ q : Vec3, I_ext (t + 2 * Real.pi) q = I_ext t q := by
    intro t q
    have hev : φ (t + 2 * Real.pi) =ᶠ[𝓝 x_0] φ t := by
      filter_upwards [hW_open.mem_nhds hx0_W] with z hz
      exact hφ_per t z hz
    have hJ_eq : jacMatrix3 (φ (t + 2 * Real.pi)) x_0 = jacMatrix3 (φ t) x_0 := by
      ext m b; unfold jacMatrix3; simp only [Matrix.of_apply]
      exact pderiv3_eq_of_eventuallyEq (hev.fun_comp (fun v : Vec3 => v m)) b
    dsimp [I_ext, z_init]
    rw [hφ_per t x_0 hx0_W, hJ_eq]
  -- Agreement `I_ext t q = φ t q` on `W_neg_p = {q ∈ euclidBall3 p r_p | f₃ q < 0}`
  have hI_eq_φ : ∀ t : ℝ, ∀ q ∈ euclidBall3 p r_p, f₃ q < 0 → I_ext t q = φ t q := by
    intro t q hq hf_neg
    have hq_cl : q ∈ euclidClosedBall3 p r_p :=
      (mem_euclidClosedBall3_iff_norm hr_p_pos.le).mpr
        ((mem_euclidBall3_iff_norm hr_p_pos).mp hq).le
    obtain ⟨hqx0_sq, hseg_Kg, _⟩ := hseg_props q hq_cl
    have hseg_mono := (hf₃_seg_mono q hq_cl).1
    let x_s : ℝ → Vec3 := fun s => x_0 + s • (q - x_0)
    have hxs_sdiff : ∀ s ∈ Icc (0 : ℝ) 1, x_s s ∈ U_amb \ H := by
      intro s hs
      have hKg := hseg_Kg s hs
      refine ⟨(hKg_sub hKg).1.2, fun hH => ?_⟩
      have hlt : f₃ (x_s s) < 0 := lt_of_le_of_lt (hseg_mono s hs) hf_neg
      exact not_le_of_gt hlt (hf₃_H (x_s s) ⟨(hKg_sub hKg).1.1, hH⟩)
    have hxs_W : ∀ s ∈ Icc (0 : ℝ) 1, x_s s ∈ extDomain3 S P H := fun s hs => by
      have : x_s s ∈ U_amb ∩ extDomain3 S P H := by
        rw [← hU_amb_sdiff]; exact hxs_sdiff s hs
      exact this.2
    let γ_true : ℝ → (Fin 18 → ℝ) := fun s =>
      pack18 (x_s s) (q - x_0) (φ t (x_s s)) (jacMatrix3 (φ t) (x_s s))
    have hγ_in_K18 : ∀ s ∈ Icc (0 : ℝ) 1, γ_true s ∈ K_18 := by
      intro s hs
      obtain ⟨hX, hW, hY, hJ⟩ := unpack_pack18 (x_s s) (q - x_0) (φ t (x_s s))
        (jacMatrix3 (φ t) (x_s s))
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hX]; exact hVsp_Ksp (hKg_sub (hseg_Kg s hs)).2
      · rw [hW]; exact hqx0_sq
      · rw [hY]; exact hVsp_Ksp (hKp_Vsp (Or.inl (hU_amb_orb (x_s s) (hxs_sdiff s hs) t).1.1))
      · rw [hJ]
        have hb := hJ_unif_bd t (x_s s) (hxs_sdiff s hs)
        dsimp [M_Jsq]; linarith
    have hφt_cd_W : ∀ i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => φ t z i) (extDomain3 S P H) :=
      fun i => (hφ_cd i).comp (contDiff_const.prodMk contDiff_id).contDiffOn
        (fun z hz => ⟨trivial, hz⟩)
    have hγ_ode : ∀ s ∈ Icc (0 : ℝ) 1, ∀ k : Fin 18,
        HasDerivAt (fun τ => γ_true τ k) (F_18_cut (γ_true s) k) s := by
      intro s hs k
      rw [hF18_cut_eq (γ_true s) (hK18_V18 (hγ_in_K18 s hs))]
      obtain ⟨hX, hW, hY, hJ⟩ := unpack_pack18 (x_s s) (q - x_0) (φ t (x_s s))
        (jacMatrix3 (φ t) (x_s s))
      have hxs_hd : ∀ a : Fin 3, HasDerivAt (fun τ => x_s τ a) ((q - x_0) a) s := fun a => by
        simpa [x_s, Pi.add_apply, Pi.smul_apply] using
          ((hasDerivAt_id' s).mul_const ((q - x_0) a)).const_add (x_0 a)
      have hxs_erg : x_s s ∈ S.openErgoregion3 := hU_amb_erg (hxs_sdiff s hs).1
      have hφ_xs_erg : φ t (x_s s) ∈ S.openErgoregion3 :=
        hK_orb_erg (hU_amb_orb (x_s s) (hxs_sdiff s hs) t).1.1
      have hJ_unit : IsUnit (jacMatrix3 (φ t) (x_s s)).det := by
        have hpb := hφ_pb3 t (x_s s) (hxs_W s hs)
        have hdet_pb : (pullbackMetric3 h (φ t) (x_s s)).det =
            (jacMatrix3 (φ t) (x_s s)).det * (h (φ t (x_s s))).det *
              (jacMatrix3 (φ t) (x_s s)).det := by
          unfold pullbackMetric3
          rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
        rw [hpb] at hdet_pb
        have hne : (jacMatrix3 (φ t) (x_s s)).det ≠ 0 := by
          intro h0
          have hdet_ne : (h (x_s s)).det ≠ 0 := isUnit_iff_ne_zero.mp (hh_det_erg _ hxs_erg)
          apply hdet_ne; rw [hdet_pb, h0]; ring
        exact isUnit_iff_ne_zero.mpr hne
      let W_plus : Set Vec3 := extDomain3 S P H ∩ S.openErgoregion3
      have hWp_open : IsOpen W_plus := hW_open.inter S.isOpen_openErgoregion3
      have hxs_Wp : x_s s ∈ W_plus := ⟨hxs_W s hs, hxs_erg⟩
      have hp2_eq : ∀ m a b : Fin 3,
          pderiv3 a (pderiv3 b (fun z => φ t z m)) (x_s s) =
            (∑ d : Fin 3, jacMatrix3 (φ t) (x_s s) m d * christoffel3 h (x_s s) d a b) -
            (∑ i : Fin 3, ∑ j : Fin 3,
              christoffel3 h (φ t (x_s s)) m i j *
                jacMatrix3 (φ t) (x_s s) i a * jacMatrix3 (φ t) (x_s s) j b) := by
        intro m a b
        have hchr_eq : ∀ d : Fin 3,
            christoffel3 (pullbackMetric3 h (φ t)) (x_s s) d a b =
              christoffel3 h (x_s s) d a b := by
          intro d; unfold christoffel3 Coordinate.christoffel
          rw [hφ_pb3 t (x_s s) (hxs_W s hs)]
          congr 1; refine Finset.sum_congr rfl fun l _ => ?_
          have hev_pb : ∀ u v : Fin 3,
              (fun z => pullbackMetric3 h (φ t) z u v) =ᶠ[𝓝 (x_s s)] (fun z => h z u v) := by
            intro u v
            filter_upwards [hW_open.mem_nhds (hxs_W s hs)] with z hz
            exact congr_fun (congr_fun (hφ_pb3 t z hz) u) v
          rw [pderiv3_eq_of_eventuallyEq (hev_pb b l) a,
              pderiv3_eq_of_eventuallyEq (hev_pb a l) b,
              pderiv3_eq_of_eventuallyEq (hev_pb a b) l]
        have hmul := christoffel3_pullbackMetric3_mulVec
          (U_z := U_amb \ H) (U_q := S.openErgoregion3)
          (by rw [hU_amb_sdiff]; exact hU_amb_open.inter hW_open)
          S.isOpen_openErgoregion3
          (fun z hz => hK_orb_erg (hU_amb_orb z hz t).1.1)
          (fun i j => (hh_cd_Ω i j).mono fun z hz => S.Q_sub_Ω₃ hz.1)
          hh_symm_erg hh_det_erg
          (fun i => (hφt_cd_W i).mono fun z hz => by
            have : z ∈ U_amb ∩ extDomain3 S P H := by rwa [← hU_amb_sdiff]
            exact this.2)
          (hxs_sdiff s hs) hJ_unit m a b
        have hsum_chr :
            (∑ d : Fin 3, jacMatrix3 (φ t) (x_s s) m d *
              christoffel3 (pullbackMetric3 h (φ t)) (x_s s) d a b) =
            ∑ d : Fin 3, jacMatrix3 (φ t) (x_s s) m d * christoffel3 h (x_s s) d a b :=
          Finset.sum_congr rfl fun d _ => by rw [hchr_eq d]
        linarith [hmul, hsum_chr]
      have hy_hd : ∀ m : Fin 3,
          HasDerivAt (fun τ => φ t (x_s τ) m)
            (∑ a : Fin 3, jacMatrix3 (φ t) (x_s s) m a * (q - x_0) a) s := by
        intro m
        have hd : DifferentiableAt ℝ (fun z => φ t z m) (x_s s) :=
          (((hφt_cd_W m).contDiffAt (hW_open.mem_nhds (hxs_W s hs))).of_le
            (by simp)).differentiableAt one_ne_zero
        exact (hasDerivAt_comp_vec3 hd hxs_hd).congr_deriv (by
          unfold dirDeriv3 jacMatrix3; simp only [Matrix.of_apply, Fin.sum_univ_three]; ring)
      have hJ_hd_s : ∀ m b : Fin 3,
          HasDerivAt (fun τ => jacMatrix3 (φ t) (x_s τ) m b)
            (∑ a : Fin 3, (q - x_0) a *
              ((∑ d : Fin 3, jacMatrix3 (φ t) (x_s s) m d * christoffel3 h (x_s s) d a b) -
               (∑ i : Fin 3, ∑ j : Fin 3,
                 christoffel3 h (φ t (x_s s)) m i j *
                   jacMatrix3 (φ t) (x_s s) i a * jacMatrix3 (φ t) (x_s s) j b))) s := by
        intro m b
        have hd : DifferentiableAt ℝ (fun z => jacMatrix3 (φ t) z m b) (x_s s) :=
          (((contDiffOn_jacMatrix3 hW_open hφt_cd_W m b).contDiffAt
            (hW_open.mem_nhds (hxs_W s hs))).of_le (by simp)).differentiableAt one_ne_zero
        refine (hasDerivAt_comp_vec3 hd hxs_hd).congr_deriv ?_
        unfold dirDeriv3
        refine Finset.sum_congr rfl fun a _ => ?_
        change (q - x_0) a * pderiv3 a (pderiv3 b (fun z => φ t z m)) (x_s s) = _
        rw [hp2_eq m a b]
      dsimp only [F_18]
      rw [hX, hW, hY, hJ]
      rcases he : slot18 k with i | i | i | ⟨m, b⟩ <;> simp only [γ_true, pack18, he]
      · exact hxs_hd i
      · exact hasDerivAt_const s _
      · exact hy_hd i
      · exact hJ_hd_s m b
    have huniq := ode_unique_on_Icc (U := Set.univ) (F := F_18_cut)
      isOpen_univ ((hF18_cut_cd.of_le (by simp)).contDiffOn)
      (t₀ := 0) ⟨le_rfl, zero_le_one⟩
      (fun _ _ => trivial) (fun _ _ => trivial)
      (fun s _ k => hΦ18_ode s (z_init t q) k)
      hγ_ode
      (by
        rw [hΦ18_zero]
        dsimp [z_init, γ_true, x_s]
        have hx0_s : x_0 + (0 : ℝ) • (q - x_0) = x_0 := by ext i; simp
        rw [hx0_s])
    have h1 := huniq 1 ⟨zero_le_one, le_rfl⟩
    dsimp [I_ext]
    rw [h1]
    have hx1 : x_s 1 = q := by dsimp [x_s]; ext i; simp
    dsimp [γ_true]
    rw [hx1, (unpack_pack18 q (q - x_0) (φ t q) (jacMatrix3 (φ t) q)).2.2.1]
  -- Construct sequence `q_seq n = p - (δ₀ / (n + 2)) • g_0 → p` inside `{euclidBall3 p r_p | f₃ < 0}`
  let δ₀ : ℝ := r_p / (2 * euclidNorm3 g_0)
  have hδ₀_pos : 0 < δ₀ := div_pos hr_p_pos (by positivity)
  let q_seq : ℕ → Vec3 := fun n => p - (δ₀ / ((n : ℝ) + 2)) • g_0
  have hq_seq_tendsto : Tendsto q_seq atTop (𝓝 p) := by
    have hdiv_tendsto : Tendsto (fun n : ℕ => δ₀ / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (|δ₀| / ε)
      refine ⟨N, fun n hn => ?_⟩
      have hn_pos : 0 < (n : ℝ) + 2 := by positivity
      rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hn_pos]
      have hgt : |δ₀| / ε < (n : ℝ) + 2 := by
        have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        linarith
      exact (div_lt_iff₀ hn_pos).mpr (by
        have := (div_lt_iff₀ hε).mp hgt
        linarith)
    have h1 : Tendsto (fun n : ℕ => p - (δ₀ / ((n : ℝ) + 2)) • g_0) atTop
        (𝓝 (p - (0 : ℝ) • g_0)) :=
      tendsto_const_nhds.sub (hdiv_tendsto.smul_const g_0)
    simpa using h1
  have hq_seq_props : ∀ n : ℕ,
      q_seq n ∈ euclidBall3 p r_p ∧ f₃ (q_seq n) < 0 ∧ q_seq n ∈ extDomain3 S P H := by
    intro n
    let δ := δ₀ / ((n : ℝ) + 2)
    have hδ_pos : 0 < δ := div_pos hδ₀_pos (by positivity)
    have hδ_lt_δ₀ : δ < δ₀ := div_lt_self hδ₀_pos (by linarith)
    have hnorm_qp : euclidNorm3 (q_seq n - p) < r_p := by
      have hsub : q_seq n - p = (-δ) • g_0 := by
        dsimp [q_seq, δ]; ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [hsub, euclidNorm3_smul, abs_neg, abs_of_pos hδ_pos]
      have : δ₀ * euclidNorm3 g_0 = r_p / 2 := by
        dsimp [δ₀]; field_simp [ne_of_gt hg₀_norm_pos]
      nlinarith [hg₀_norm_pos, hδ_lt_δ₀, hr_p_pos]
    have h_in_Bp : q_seq n ∈ euclidBall3 p r_p :=
      (mem_euclidBall3_iff_norm hr_p_pos).mpr hnorm_qp
    -- Along `τ ∈ [0, δ]`, `τ ↦ f₃(p - τ • g_0)` has derivative `< 0`, so `f₃(q_seq n) < f₃ p = 0`
    let σ_r : ℝ → Vec3 := fun τ => p - τ • g_0
    have hσ_Kg : ∀ τ ∈ Icc (0 : ℝ) δ, σ_r τ ∈ euclidClosedBall3 p r_g := by
      intro τ hτ
      rw [mem_euclidClosedBall3_iff_norm hr_g_pos.le]
      have hsub : σ_r τ - p = (-τ) • g_0 := by
        dsimp [σ_r]; ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [hsub, euclidNorm3_smul, abs_neg, abs_of_nonneg hτ.1]
      have h1 : τ * euclidNorm3 g_0 ≤ δ * euclidNorm3 g_0 :=
        mul_le_mul_of_nonneg_right hτ.2 hg₀_norm_pos.le
      have h2 : δ * euclidNorm3 g_0 < r_p := by
        have hsub2 : q_seq n - p = (-δ) • g_0 := by
          dsimp [q_seq, δ]; ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [hsub2, euclidNorm3_smul, abs_neg, abs_of_pos hδ_pos] at hnorm_qp
        exact hnorm_qp
      dsimp [r_p] at h2; linarith
    have hneg_deriv : ∀ τ ∈ Icc (0 : ℝ) δ,
        HasDerivAt (fun s => f₃ (σ_r s)) (-dirDeriv3 f₃ (σ_r τ) g_0) τ ∧
        -dirDeriv3 f₃ (σ_r τ) g_0 < 0 := by
      intro τ hτ
      have hz_Kg := hσ_Kg τ hτ
      have hfd : DifferentiableAt ℝ f₃ (σ_r τ) :=
        ((hf₃_cd.contDiffAt (hVf_open.mem_nhds (hKg_sub hz_Kg).1.1)).of_le
          (by simp)).differentiableAt one_ne_zero
      have hσ_hd : ∀ i : Fin 3, HasDerivAt (fun s => σ_r s i) (-g_0 i) τ := fun i => by
        have h0 := ((hasDerivAt_id' τ).mul_const (g_0 i)).const_sub (p i)
        simpa [σ_r, Pi.sub_apply, Pi.smul_apply] using h0
      have hcomp : HasDerivAt (fun s => f₃ (σ_r s)) (-dirDeriv3 f₃ (σ_r τ) g_0) τ :=
        (hasDerivAt_comp_vec3 hfd hσ_hd).congr_deriv (by
          unfold dirDeriv3; simp only [Fin.sum_univ_three]; ring)
      refine ⟨hcomp, ?_⟩
      let df_z : Vec3 := fun i => pderiv3 i f₃ (σ_r τ)
      have hsplit : dirDeriv3 f₃ (σ_r τ) g_0 =
          euclidSqFin 3 g_0 + euclidDot3 (df_z - g_0) g_0 := by
        unfold dirDeriv3 euclidSqFin euclidDot3
        simp only [df_z, Pi.sub_apply, Fin.sum_univ_three]; ring
      have hcs : |euclidDot3 (df_z - g_0) g_0| ≤ (euclidNorm3 g_0 / 4) * euclidNorm3 g_0 :=
        (abs_euclidDot3_le (df_z - g_0) g_0).trans
          (mul_le_mul_of_nonneg_right (hKg_grad _ hz_Kg) hg₀_norm_pos.le)
      have hlow := (abs_le.mp hcs).1
      rw [← sq_euclidNorm3'] at hsplit
      nlinarith [sq_pos_of_pos hg₀_norm_pos]
    have hanti : StrictAntiOn (fun s => f₃ (σ_r s)) (Icc 0 δ) :=
      strictAntiOn_of_deriv_neg (convex_Icc 0 δ)
        (fun τ hτ => (hneg_deriv τ hτ).1.continuousAt.continuousWithinAt)
        (fun τ hτ => by
          have hcc : τ ∈ Icc (0 : ℝ) δ := interior_subset hτ
          rw [(hneg_deriv τ hcc).1.deriv]
          exact (hneg_deriv τ hcc).2)
    have hf_qn_neg : f₃ (q_seq n) < 0 := by
      have hlt : f₃ (σ_r δ) < f₃ (σ_r 0) := hanti ⟨le_rfl, hδ_pos.le⟩ ⟨hδ_pos.le, le_rfl⟩ hδ_pos
      have h0 : σ_r 0 = p := by dsimp [σ_r]; ext i; simp
      rw [h0, hf₃_p] at hlt
      exact hlt
    have hqn_Kg : q_seq n ∈ euclidClosedBall3 p r_g := hσ_Kg δ ⟨hδ_pos.le, le_rfl⟩
    have hqn_sdiff : q_seq n ∈ U_amb \ H :=
      ⟨(hKg_sub hqn_Kg).1.2, fun hH =>
        not_le_of_gt hf_qn_neg (hf₃_H (q_seq n) ⟨(hKg_sub hqn_Kg).1.1, hH⟩)⟩
    have hqn_W : q_seq n ∈ extDomain3 S P H := by
      have : q_seq n ∈ U_amb ∩ extDomain3 S P H := by rwa [← hU_amb_sdiff]
      exact this.2
    exact ⟨h_in_Bp, hf_qn_neg, hqn_W⟩
  -- Deduce `I_ext 0 p = p`, `I_ext t p ∈ frontier H ∩ S.openErgoregion3`, and strict null-convex support
  have hI0_p : I_ext 0 p = p := by
    have hI0_cont : Continuous (I_ext 0) :=
      (hI_ext_cd.comp (contDiff_const.prodMk contDiff_id)).continuous
    have ht1 : Tendsto (fun n => I_ext 0 (q_seq n)) atTop (𝓝 (I_ext 0 p)) :=
      hI0_cont.continuousAt.tendsto.comp hq_seq_tendsto
    have ht2 : Tendsto (fun n => I_ext 0 (q_seq n)) atTop (𝓝 p) := by
      refine hq_seq_tendsto.congr' (Filter.Eventually.of_forall fun n => ?_)
      obtain ⟨hBp, hfneg, hW⟩ := hq_seq_props n
      dsimp only
      rw [hI_eq_φ 0 (q_seq n) hBp hfneg, hφ_zero (q_seq n) hW]
    exact tendsto_nhds_unique ht1 ht2
  have hIt_p_fr : ∀ t : ℝ, I_ext t p ∈ frontier H ∩ S.openErgoregion3 := by
    intro t
    have hIt_cont : Continuous (I_ext t) :=
      (hI_ext_cd.comp (contDiff_const.prodMk contDiff_id)).continuous
    have ht_seq : Tendsto (fun n => φ t (q_seq n)) atTop (𝓝 (I_ext t p)) := by
      refine (hIt_cont.continuousAt.tendsto.comp hq_seq_tendsto).congr'
        (Filter.Eventually.of_forall fun n => ?_)
      exact hI_eq_φ t (q_seq n) (hq_seq_props n).1 (hq_seq_props n).2.1
    have h_in_Korb : I_ext t p ∈ K_orb :=
      hK_orb_cpt.isClosed.mem_of_tendsto ht_seq (Filter.Eventually.of_forall fun n => by
        have hqn_sdiff : q_seq n ∈ U_amb \ H := by
          rw [hU_amb_sdiff]
          exact ⟨(hKg_sub ((mem_euclidClosedBall3_iff_norm hr_g_pos.le).mpr
            (by
              have := (mem_euclidBall3_iff_norm hr_p_pos).mp (hq_seq_props n).1
              dsimp [r_p] at this; linarith))).1.2, (hq_seq_props n).2.2⟩
        exact (hU_amb_orb (q_seq n) hqn_sdiff t).1.1)
    have h_erg : I_ext t p ∈ S.openErgoregion3 := hK_orb_erg h_in_Korb
    have h_clW : I_ext t p ∈ closure (extDomain3 S P H) :=
      mem_closure_of_tendsto ht_seq (Filter.Eventually.of_forall fun n =>
        hφ_maps t (q_seq n) (hq_seq_props n).2.2)
    have hp_H : p ∈ H := hfam.H_compact.isClosed.frontier_subset hp.1
    have h_not_W : I_ext t p ∉ extDomain3 S P H := by
      intro hW_in
      have hφnt_cont : ContinuousAt (φ (-t)) (I_ext t p) :=
        continuousAt_pi.mpr fun i =>
          (((hφ_cd i).contDiffAt
            ((isOpen_univ.prod hW_open).mem_nhds ⟨trivial, hW_in⟩)).comp (I_ext t p)
            (contDiffAt_const.prodMk contDiffAt_id)).continuousAt
      have ht_back : Tendsto (fun n => φ (-t) (φ t (q_seq n))) atTop (𝓝 (φ (-t) (I_ext t p))) :=
        hφnt_cont.tendsto.comp ht_seq
      have ht_id : Tendsto (fun n => φ (-t) (φ t (q_seq n))) atTop (𝓝 p) := by
        refine hq_seq_tendsto.congr' (Filter.Eventually.of_forall fun n => ?_)
        have hWn := (hq_seq_props n).2.2
        dsimp only
        rw [← hφ_add (-t) t (q_seq n) hWn, neg_add_cancel, hφ_zero (q_seq n) hWn]
      have heq_p : p = φ (-t) (I_ext t p) := tendsto_nhds_unique ht_id ht_back
      have hp_in_W : p ∈ extDomain3 S P H := heq_p ▸ hφ_maps (-t) (I_ext t p) hW_in
      exact disjoint_extDomain3_of_subset_collarH0 hfam.H_sub_H0 p hp_H hp_in_W
    have h_in_H : I_ext t p ∈ H := by
      by_contra hnotH
      apply h_not_W
      by_cases hcl_Cm : I_ext t p ∈ closure P.C_minus
      · exact Or.inl (P.closure_C_minus_sub ⟨hcl_Cm, h_erg.1⟩)
      · exact Or.inr ⟨⟨⟨⟨h_erg.1, h_erg.2.le⟩, fun hCm => hcl_Cm (subset_closure hCm)⟩,
          hnotH⟩, h_erg⟩
    have h_not_intH : I_ext t p ∉ interior H := by
      intro hint
      obtain ⟨w, hw_int, hw_W⟩ := _root_.mem_closure_iff.mp h_clW (interior H) isOpen_interior hint
      exact disjoint_extDomain3_of_subset_collarH0 hfam.H_sub_H0 w (interior_subset hw_int) hw_W
    exact ⟨⟨subset_closure h_in_H, h_not_intH⟩, h_erg⟩
  -- Transport `HasStrictTNullConvexSupportAt4 S H (I_ext t p)` for every `t : ℝ`
  have hIt_supp : ∀ t : ℝ, HasStrictTNullConvexSupportAt4 S H (I_ext t p) := by
    intro t
    have hγ_erg : I_ext t p ∈ S.openErgoregion3 := (hIt_p_fr t).2
    have hIt_cd : ContDiff ℝ (⊤ : ℕ∞) (I_ext t) :=
      hI_ext_cd.comp (contDiff_const.prodMk contDiff_id)
    let U_z0 : Set Vec3 := euclidBall3 p r_p ∩ (I_ext t) ⁻¹' S.openErgoregion3
    have hUz0_open : IsOpen U_z0 :=
      (isOpen_euclidBall3 p r_p).inter (S.isOpen_openErgoregion3.preimage hIt_cd.continuous)
    have hp_Uz0 : p ∈ U_z0 := ⟨mem_euclidBall3_self p hr_p_pos, hγ_erg⟩
    let W_neg_p : Set Vec3 := {q ∈ euclidBall3 p r_p | f₃ q < 0}
    have hWneg_open : IsOpen W_neg_p :=
      (hf₃_cd.continuousOn.mono hBp_Vf).isOpen_inter_preimage (isOpen_euclidBall3 p r_p) isOpen_Iio
    have hpb_cd_Uz0 : ∀ i j : Fin 3,
        ContDiffOn ℝ (⊤ : ℕ∞) (fun z => pullbackMetric3 h (I_ext t) z i j) U_z0 := by
      intro i j
      have hfn : (fun z => pullbackMetric3 h (I_ext t) z i j) =
          fun z => ∑ a : Fin 3, ∑ b : Fin 3,
            jacMatrix3 (I_ext t) z a i * h (I_ext t z) a b * jacMatrix3 (I_ext t) z b j := by
        ext z; unfold pullbackMetric3
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]; ring
      rw [hfn]
      have hIt_i : ∀ k : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => I_ext t z k) U_z0 :=
        fun k => (((coordCLM3 k).contDiff).comp hIt_cd).contDiffOn
      exact ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ =>
        ((contDiffOn_jacMatrix3 hUz0_open hIt_i a i).mul
          ((hh_cd_Ω a b).comp hIt_cd.contDiffOn fun _ hz => S.Q_sub_Ω₃ hz.2.1)).mul
          (contDiffOn_jacMatrix3 hUz0_open hIt_i b j)
    have hpb_on_Wneg : ∀ q ∈ W_neg_p,
        pullbackMetric3 h (I_ext t) q = h q ∧
        (∀ a i j : Fin 3,
          pderiv3 a (fun z => pullbackMetric3 h (I_ext t) z i j) q =
            pderiv3 a (fun z => h z i j) q) := by
      intro q hq
      have hev_I : I_ext t =ᶠ[𝓝 q] φ t := by
        filter_upwards [hWneg_open.mem_nhds hq] with z hz
        exact hI_eq_φ t z hz.1 hz.2
      have hev_J : ∀ m c : Fin 3,
          (fun z => jacMatrix3 (I_ext t) z m c) =ᶠ[𝓝 q] (fun z => jacMatrix3 (φ t) z m c) := by
        intro m c
        filter_upwards [eventually_eventually_nhds.mpr hev_I] with z (hz : I_ext t =ᶠ[𝓝 z] φ t)
        unfold jacMatrix3; simp only [Matrix.of_apply]
        exact pderiv3_eq_of_eventuallyEq (hz.fun_comp (fun v : Vec3 => v m)) c
      have hev_pb : ∀ i j : Fin 3,
          (fun z => pullbackMetric3 h (I_ext t) z i j) =ᶠ[𝓝 q] (fun z => h z i j) := by
        intro i j
        have hq_Kg : q ∈ euclidClosedBall3 p r_g :=
          (mem_euclidClosedBall3_iff_norm hr_g_pos.le).mpr (by
            have := (mem_euclidBall3_iff_norm hr_p_pos).mp hq.1
            dsimp [r_p] at this; linarith)
        have hq_W : q ∈ extDomain3 S P H := by
          have hsdiff : q ∈ U_amb \ H :=
            ⟨(hKg_sub hq_Kg).1.2, fun hH =>
              not_le_of_gt hq.2 (hf₃_H q ⟨(hKg_sub hq_Kg).1.1, hH⟩)⟩
          have : q ∈ U_amb ∩ extDomain3 S P H := by rwa [← hU_amb_sdiff]
          exact this.2
        filter_upwards [hWneg_open.mem_nhds hq, hW_open.mem_nhds hq_W,
          hev_I,
          hev_J 0 i, hev_J 1 i, hev_J 2 i,
          hev_J 0 j, hev_J 1 j, hev_J 2 j] with z _ hzW hzI hJ0i hJ1i hJ2i hJ0j hJ1j hJ2j
        have hpb_z : pullbackMetric3 h (φ t) z i j = h z i j :=
          congr_fun (congr_fun (hφ_pb3 t z hzW) i) j
        rw [← hpb_z]
        unfold pullbackMetric3
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
          hzI, hJ0i, hJ1i, hJ2i, hJ0j, hJ1j, hJ2j]
      refine ⟨?_, fun a i j => pderiv3_eq_of_eventuallyEq (hev_pb i j) a⟩
      ext i j; exact (hev_pb i j).self_of_nhds
    have hpb_at_p : pullbackMetric3 h (I_ext t) p = h p := by
      ext i j
      have hc1 : ContinuousAt (fun z => pullbackMetric3 h (I_ext t) z i j) p :=
        (hpb_cd_Uz0 i j).continuousOn.continuousAt (hUz0_open.mem_nhds hp_Uz0)
      have hc2 : ContinuousAt (fun z => h z i j) p :=
        (hh_cd_Ω i j).continuousOn.continuousAt (S.isOpen_Ω₃.mem_nhds (S.Q_sub_Ω₃ hp.2.1))
      exact tendsto_nhds_unique (hc1.tendsto.comp hq_seq_tendsto)
        ((hc2.tendsto.comp hq_seq_tendsto).congr fun n =>
          congr_fun (congr_fun (hpb_on_Wneg (q_seq n)
            ⟨(hq_seq_props n).1, (hq_seq_props n).2.1⟩).1 i) j |>.symm)
    have hp_pb_at_p : ∀ a i j : Fin 3,
        pderiv3 a (fun z => pullbackMetric3 h (I_ext t) z i j) p =
          pderiv3 a (fun z => h z i j) p := by
      intro a i j
      have hc1 : ContinuousAt (pderiv3 a (fun z => pullbackMetric3 h (I_ext t) z i j)) p :=
        (contDiffOn_pderiv3_top a hUz0_open (hpb_cd_Uz0 i j)).continuousOn.continuousAt
          (hUz0_open.mem_nhds hp_Uz0)
      have hc2 : ContinuousAt (pderiv3 a (fun z => h z i j)) p :=
        (contDiffOn_pderiv3_top a S.isOpen_Ω₃ (hh_cd_Ω i j)).continuousOn.continuousAt
          (S.isOpen_Ω₃.mem_nhds (S.Q_sub_Ω₃ hp.2.1))
      exact tendsto_nhds_unique (hc1.tendsto.comp hq_seq_tendsto)
        ((hc2.tendsto.comp hq_seq_tendsto).congr fun n =>
          ((hpb_on_Wneg (q_seq n) ⟨(hq_seq_props n).1, (hq_seq_props n).2.1⟩).2 a i j).symm)
    have hchr_pb_p : ∀ d a b : Fin 3,
        christoffel3 (pullbackMetric3 h (I_ext t)) p d a b = christoffel3 h p d a b := by
      intro d a b; unfold christoffel3 Coordinate.christoffel
      rw [hpb_at_p]
      congr 1; refine Finset.sum_congr rfl fun l _ => ?_
      rw [hp_pb_at_p a b l, hp_pb_at_p b a l, hp_pb_at_p l a b]
    have hJ_p_unit : IsUnit (jacMatrix3 (I_ext t) p).det := by
      have hdet_eq : (pullbackMetric3 h (I_ext t) p).det =
          (jacMatrix3 (I_ext t) p).det * (h (I_ext t p)).det *
            (jacMatrix3 (I_ext t) p).det := by
        unfold pullbackMetric3
        rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
      rw [hpb_at_p] at hdet_eq
      refine isUnit_iff_ne_zero.mpr fun h0 => ?_
      apply isUnit_iff_ne_zero.mp (hh_det_erg p hp.2)
      rw [hdet_eq, h0]; ring
    have hIt_Uz0_cd : ∀ k : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => I_ext t z k) U_z0 :=
      fun k => (((coordCLM3 k).contDiff).comp hIt_cd).contDiffOn
    obtain ⟨V_z, V_q, I_inv, hVz_open, hp_Vz, hVz_sub_Uz0, hVq_open, hγ_Vq,
      hmaps_It, hmaps_Iinv, hleft_inv, hright_inv, _, hIinv_cd⟩ :=
      exists_smooth_local_diffeo3 hUz0_open hIt_Uz0_cd hp_Uz0 hJ_p_unit
    let V_q' : Set Vec3 := V_q ∩ S.openErgoregion3
    have hVq'_open : IsOpen V_q' := hVq_open.inter S.isOpen_openErgoregion3
    have hγ_Vq' : I_ext t p ∈ V_q' := ⟨hγ_Vq, hγ_erg⟩
    let F_t : Vec3 → ℝ := fun y => f₃ (I_inv y)
    have hIinv_cd_pi : ContDiffOn ℝ (⊤ : ℕ∞) I_inv V_q' :=
      (contDiffOn_pi.mpr hIinv_cd).mono inter_subset_left
    have hmaps_Iinv_Vf : MapsTo I_inv V_q' V_f :=
      fun y hy => hBp_Vf (hVz_sub_Uz0 (hmaps_Iinv hy.1)).1
    have hFt_cd : ContDiffOn ℝ (⊤ : ℕ∞) F_t V_q' := hf₃_cd.comp hIinv_cd_pi hmaps_Iinv_Vf
    have hFt_p : F_t (I_ext t p) = 0 := by
      dsimp [F_t]; rw [hleft_inv p hp_Vz, hf₃_p]
    have hFt_H : ∀ y ∈ V_q' ∩ H, 0 ≤ F_t y := by
      intro y ⟨hyVq', hyH⟩
      by_contra hlt; push Not at hlt
      let q := I_inv y
      have hq_Vz : q ∈ V_z := hmaps_Iinv hyVq'.1
      have hq_Bp : q ∈ euclidBall3 p r_p := (hVz_sub_Uz0 hq_Vz).1
      have hy_eq : I_ext t q = y := hright_inv y hyVq'.1
      have hφ_eq : φ t q = y := by
        rw [← hy_eq]; exact (hI_eq_φ t q hq_Bp hlt).symm
      have hq_Kg : q ∈ euclidClosedBall3 p r_g :=
        (mem_euclidClosedBall3_iff_norm hr_g_pos.le).mpr (by
          have := (mem_euclidBall3_iff_norm hr_p_pos).mp hq_Bp
          dsimp [r_p] at this; linarith)
      have hq_W : q ∈ extDomain3 S P H := by
        have hsdiff : q ∈ U_amb \ H :=
          ⟨(hKg_sub hq_Kg).1.2, fun hH =>
            not_le_of_gt hlt (hf₃_H q ⟨(hKg_sub hq_Kg).1.1, hH⟩)⟩
        have : q ∈ U_amb ∩ extDomain3 S P H := by rwa [← hU_amb_sdiff]
        exact this.2
      have hy_W : y ∈ extDomain3 S P H := hφ_eq ▸ hφ_maps t q hq_W
      exact disjoint_extDomain3_of_subset_collarH0 hfam.H_sub_H0 y hyH hy_W
    -- Chain rule and covariant Hessian pullback at `z = p`, `I_ext t p`
    let V_z' : Set Vec3 := V_z ∩ (I_ext t) ⁻¹' V_q'
    have hVz'_open : IsOpen V_z' := hVz_open.inter (hVq'_open.preimage hIt_cd.continuous)
    have hp_Vz' : p ∈ V_z' := ⟨hp_Vz, hγ_Vq'⟩
    have hev_comp : (fun w => F_t (I_ext t w)) =ᶠ[𝓝 p] f₃ := by
      filter_upwards [hVz_open.mem_nhds hp_Vz] with w hw
      dsimp [F_t]; rw [hleft_inv w hw]
    have hFt_d : DifferentiableAt ℝ F_t (I_ext t p) :=
      ((hFt_cd.contDiffAt (hVq'_open.mem_nhds hγ_Vq')).of_le (by simp)).differentiableAt one_ne_zero
    have hIt_dp : ∀ k : Fin 3, DifferentiableAt ℝ (fun w => I_ext t w k) p := fun k =>
      ((((coordCLM3 k).contDiff.comp hIt_cd).of_le
        (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).contDiffAt).differentiableAt one_ne_zero
    have hp_Ft_mul : ∀ b : Fin 3,
        pderiv3 b f₃ p =
          ∑ j : Fin 3, jacMatrix3 (I_ext t) p j b * pderiv3 j F_t (I_ext t p) := by
      intro b
      rw [← pderiv3_eq_of_eventuallyEq hev_comp b]
      exact pderiv3_comp_vec3 hFt_d hIt_dp b
    have hFt_grad_ne : ∃ j : Fin 3, pderiv3 j F_t (I_ext t p) ≠ 0 := by
      by_contra hall_zero; push Not at hall_zero
      obtain ⟨b, hb_ne⟩ := hgrad_ne
      apply hb_ne
      rw [hp_Ft_mul b]
      simp [hall_zero]
    refine ⟨V_q', F_t, hVq'_open, hγ_Vq', inter_subset_right, hFt_cd, hFt_p, hFt_H,
      hFt_grad_ne, fun w hw_ne hw_tan hw_null => ?_⟩
    let J_p := jacMatrix3 (I_ext t) p
    let u : Vec3 := J_p⁻¹.mulVec w
    have hJp_u : J_p.mulVec u = w := by
      dsimp [u]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv J_p hJ_p_unit, Matrix.one_mulVec]
    have hu_ne : u ≠ 0 := by
      intro hu0; apply hw_ne; rw [← hJp_u, hu0, Matrix.mulVec_zero]
    have hu_tan : dirDeriv3 f₃ p u = 0 := by
      have h1 : dirDeriv3 f₃ p u = dirDeriv3 F_t (I_ext t p) (J_p.mulVec u) := by
        unfold dirDeriv3
        simp_rw [hp_Ft_mul]
        simp only [J_p, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
      rw [h1, hJp_u]; exact hw_tan
    have hu_null : quadForm3 (h p) u = 0 := by
      rw [← hpb_at_p]
      have h1 : quadForm3 (pullbackMetric3 h (I_ext t) p) u =
          quadForm3 (h (I_ext t p)) (J_p.mulVec u) := by
        unfold quadForm3 bilinForm3 pullbackMetric3
        simp only [J_p, Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_three]; ring
      rw [h1, hJp_u]; exact hw_null
    have hhess_pull := covHessian3_pullbackMetric3_eq
      (U_z := V_z') (U_q := S.openErgoregion3)
      hVz'_open S.isOpen_openErgoregion3
      (fun z hz => hz.2.2)
      (fun i j => (hh_cd_Ω i j).mono fun z hz => S.Q_sub_Ω₃ hz.1)
      hh_symm_erg hh_det_erg
      (fun k => (hIt_Uz0_cd k).mono fun z hz => hVz_sub_Uz0 hz.1)
      hp_Vz' hJ_p_unit
      ((hFt_cd.contDiffAt (hVq'_open.mem_nhds hγ_Vq')).of_le (by simp))
      u u
    change covHessian3 (pullbackMetric3 h (I_ext t)) (fun z => F_t (I_ext t z)) p u u =
      covHessian3 h F_t (I_ext t p) (J_p.mulVec u) (J_p.mulVec u) at hhess_pull
    rw [hJp_u] at hhess_pull
    have hhess_eq_f₃ :
        covHessian3 (pullbackMetric3 h (I_ext t)) (fun z => F_t (I_ext t z)) p u u =
          covHessian3 h f₃ p u u := by
      have hp1_ev : ∀ d : Fin 3,
          pderiv3 d (fun z => F_t (I_ext t z)) =ᶠ[𝓝 p] pderiv3 d f₃ := by
        intro d
        filter_upwards [eventually_eventually_nhds.mpr hev_comp] with z
          (hz : (fun w => F_t (I_ext t w)) =ᶠ[𝓝 z] f₃)
        exact pderiv3_eq_of_eventuallyEq hz d
      have hp1_p : ∀ d : Fin 3,
          pderiv3 d (fun z => F_t (I_ext t z)) p = pderiv3 d f₃ p :=
        fun d => (hp1_ev d).self_of_nhds
      have hp2_p : ∀ a b : Fin 3,
          pderiv3 a (pderiv3 b (fun z => F_t (I_ext t z))) p = pderiv3 a (pderiv3 b f₃) p :=
        fun a b => pderiv3_eq_of_eventuallyEq (hp1_ev b) a
      unfold covHessian3
      simp_rw [hp2_p, hp1_p, hchr_pb_p]
    rw [← hhess_pull, hhess_eq_f₃]
    exact hf₃_hess u hu_ne hu_tan hu_null
  exact ⟨I_ext, r_p, q_seq, hr_p_pos, hBp_Vf, hI_ext_cd, hI_ext_per, hI0_p, hIt_p_fr, hIt_supp,
    hq_seq_tendsto, hq_seq_props, hI_eq_φ⟩

/-- Step 1B of Radu Proposition 4.9 (`arXiv:2609.23872v3`, pages 44–45):
combining `exists_periodic_boundary_isometry_family4`, Lemma 4.7
(`no_strict_T_null_convex_support_of_isLineCone4`), `local_killing_extension_of_strict_T_null_convex`,
`maximal_ext_boundary_jet_limit`, and `compact_slice_periodic_killing_extension` extends `(Z, Φ)`
to an admissible `2π`-periodic Killing flow `(Z_ext, Φ_ext)` across a connected `Φ_ext`-invariant
tube `W_tube ⊆ O ⊆ S.openErgoregion3` containing the entire periodic boundary orbit `K_γ` of `p`,
such that the projected spatial flow `Ψ₃ θ` preserves `H` on `W_tube`. -/
lemma maximal_ext_periodic_orbit_tube4
    {S : RotatingDegenerateVacuumExterior4} {P : DegenerateCollarConvexityPackage4 S}
    {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    {H : Set Vec3} {Z : VecField4} {Φ : ℝ → Vec4 → Vec4}
    (hfam : IsMaximalFamilyExt4 S P ε₀ H Z Φ)
    {p : Vec3} (hp : p ∈ frontier H ∩ S.openErgoregion3)
    {V_f : Set Vec3} {f₃ : Vec3 → ℝ}
    (hVf_open : IsOpen V_f) (hp_Vf : p ∈ V_f) (hVf_erg : V_f ⊆ S.openErgoregion3)
    (hf₃_cd : ContDiffOn ℝ (⊤ : ℕ∞) f₃ V_f) (hf₃_p : f₃ p = 0)
    (hf₃_H : ∀ q ∈ V_f ∩ H, 0 ≤ f₃ q)
    (hgrad_ne : ∃ i : Fin 3, pderiv3 i f₃ p ≠ 0)
    (hf₃_hess : ∀ u : Vec3, u ≠ 0 → dirDeriv3 f₃ p u = 0 →
      quadForm3 (quotientMetric3 S p) u = 0 →
      covHessian3 (quotientMetric3 S) f₃ p u u < 0) :
    ∃ (O W_tube : Set Vec3) (Z_ext : VecField4) (Φ_ext : ℝ → Vec4 → Vec4),
      let Ψ₃ : ℝ → Vec3 → Vec3 := fun θ q => spatialProj4 (Φ_ext θ (spacetimePoint4 0 q))
      let K_γ : Set Vec3 := (fun θ => Ψ₃ θ p) '' Icc 0 (2 * Real.pi)
      IsOpen O ∧ O ⊆ S.openErgoregion3 ∧ O \ H = O ∩ extDomain3 S P H ∧
      IsOpen W_tube ∧ IsConnected W_tube ∧ W_tube ⊆ O ∧
      p ∈ K_γ ∧ IsCompact K_γ ∧ K_γ ⊆ W_tube ∧ K_γ ⊆ frontier H ∩ O ∧
      IsAdmissibleErgoregionKillingExt4 S P (extDomain3 S P H ∪ W_tube) Z_ext Φ_ext ∧
      (∀ θ : ℝ, ∀ x ∈ stationaryCylinder4 W_tube, Φ_ext θ x ∈ stationaryCylinder4 W_tube) ∧
      (∀ x ∈ stationaryCylinder4 (extDomain3 S P H),
        Z_ext x = Z x ∧ ∀ θ : ℝ, Φ_ext θ x = Φ θ x) ∧
      (∀ θ : ℝ, ∀ q ∈ W_tube, Ψ₃ θ q ∈ H ↔ q ∈ H) := by
  have hadm := hfam.toAdmissible
  have hpflow := hfam.periodic_flow.toIsPeriodicKillingFlow4
  have hW_open : IsOpen (extDomain3 S P H) := hadm.W_open
  have hW_sub_Ω : extDomain3 S P H ⊆ S.Ω₃ := hadm.W_sub_Q.trans S.Q_sub_Ω₃
  have hgΩ : IsSmoothLorentzianMetric4 S.g (stationaryCylinder4 S.Ω₃) :=
    S.vacuum.toIsSmoothLorentzianMetric4
  let φ : ℝ → Vec3 → Vec3 := fun t q => spatialProj4 (Φ t (spacetimePoint4 0 q))
  let Z₃ : VecField3 := fun q => spatialProj4 (Z (spacetimePoint4 0 q))
  obtain ⟨hZ_stat, _, _⟩ := maximal_ext_stationary_Z hfam
  obtain ⟨I_ext, r_p, q_seq, hr_p_pos, _, hI_ext_cd, hI_ext_per, hI0_p, hIt_p_fr, hIt_supp,
    hq_seq_tendsto, hq_seq_props, hI_eq_φ⟩ :=
    exists_periodic_boundary_isometry_family4 hε₀ hfam hp hVf_open hp_Vf hVf_erg
      hf₃_cd hf₃_p hf₃_H hgrad_ne hf₃_hess
  let γ : ℝ → Vec3 := fun t => I_ext t p
  have hγ_cd : ContDiff ℝ (⊤ : ℕ∞) γ :=
    hI_ext_cd.comp (contDiff_id.prodMk contDiff_const)
  have hγ_per : ∀ t : ℝ, γ (t + 2 * Real.pi) = γ t := fun t => hI_ext_per t p
  have hγ_zsmul : ∀ (k : ℤ) (t : ℝ), γ (t + (k : ℝ) * (2 * Real.pi)) = γ t := by
    intro k
    induction k using Int.induction_on with
    | zero => intro t; simp
    | succ m ih =>
        intro t
        have hrw : t + (((m : ℤ) + 1 : ℤ) : ℝ) * (2 * Real.pi) =
            (t + ((m : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
        rw [hrw, hγ_per, ih t]
    | pred m ih =>
        intro t
        have hrw : t + ((-(m : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi) + 2 * Real.pi =
            t + (-(m : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
        have h1 := hγ_per (t + ((-(m : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi))
        rw [hrw] at h1
        rw [← h1]; simpa using ih t
  let K_γ : Set Vec3 := γ '' Icc 0 (2 * Real.pi)
  have hγ_in_Kγ : ∀ t : ℝ, γ t ∈ K_γ := by
    intro t
    have h2pi : 0 < 2 * Real.pi := Real.two_pi_pos
    let k : ℤ := Int.floor (t / (2 * Real.pi))
    let t₀ : ℝ := t - (k : ℝ) * (2 * Real.pi)
    have ht₀_Icc : t₀ ∈ Icc 0 (2 * Real.pi) := by
      refine ⟨?_, ?_⟩
      · dsimp [t₀, k]
        have := (le_div_iff₀ h2pi).mp (Int.floor_le (t / (2 * Real.pi)))
        linarith
      · dsimp [t₀, k]
        have := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (t / (2 * Real.pi)))
        linarith
    refine ⟨t₀, ht₀_Icc, ?_⟩
    have hsum : t₀ + (k : ℝ) * (2 * Real.pi) = t := by dsimp [t₀]; ring
    rw [← hsum, hγ_zsmul k t₀]
  have hp_Kγ : p ∈ K_γ := by rw [← hI0_p]; exact hγ_in_Kγ 0
  have hKγ_cpt : IsCompact K_γ := isCompact_Icc.image hγ_cd.continuous
  have hKγ_conn : IsConnected K_γ :=
    (isConnected_Icc Real.two_pi_pos.le).image γ hγ_cd.continuous.continuousOn
  have hKγ_sub : K_γ ⊆ frontier H ∩ S.openErgoregion3 := by
    rintro _ ⟨t, _, rfl⟩; exact hIt_p_fr t
  have hKγ_clW : K_γ ⊆ closure (extDomain3 S P H) := by
    rintro _ ⟨t, _, rfl⟩
    have hIt_cont : Continuous (I_ext t) :=
      (hI_ext_cd.comp (contDiff_const.prodMk contDiff_id)).continuous
    have ht_seq : Tendsto (fun n => φ t (q_seq n)) atTop (𝓝 (γ t)) :=
      (hIt_cont.continuousAt.tendsto.comp hq_seq_tendsto).congr'
        (Filter.Eventually.of_forall fun n =>
          hI_eq_φ t (q_seq n) (hq_seq_props n).1 (hq_seq_props n).2.1)
    exact mem_closure_of_tendsto ht_seq (Filter.Eventually.of_forall fun n =>
      hpflow.flow_maps t _
        ((mem_stationaryCylinder4_spacetimePoint4 _ 0 _).mpr (hq_seq_props n).2.2))
  -- Apply `maximal_ext_boundary_jet_limit` to `K_γ`
  obtain ⟨O, _, _, J_lim, hO_open, hKγ_O, hO_erg, hO_sdiff, _, _, _, _, _, _, hO_jet⟩ :=
    maximal_ext_boundary_jet_limit hε₀ hfam hKγ_cpt hKγ_sub
  -- Verify `h_loc` for `compact_slice_periodic_killing_extension`
  have h_loc : ∀ q ∈ K_γ, ∃ (W_q : Set Vec3) (Z_q : VecField4),
      IsOpen W_q ∧ q ∈ W_q ∧ W_q ⊆ S.Ω₃ ∧
      IsKillingField4 Z_q S.g (stationaryCylinder4 W_q) ∧
      (∀ y ∈ W_q, ∀ t : ℝ, Z_q (spacetimePoint4 t y) = Z_q (spacetimePoint4 0 y)) ∧
      (∀ x ∈ stationaryCylinder4 (W_q ∩ extDomain3 S P H), Z_q x = Z x) := by
    rintro q ⟨t_q, _, rfl⟩
    have hq_fr_erg : γ t_q ∈ frontier H ∩ S.openErgoregion3 := hIt_p_fr t_q
    have hq_O : γ t_q ∈ O := hKγ_O (hγ_in_Kγ t_q)
    have hq_supp : HasStrictTNullConvexSupportAt4 S H (γ t_q) := hIt_supp t_q
    have hnot_line : ¬ IsLineCone3 (extNormalCone3 H (γ t_q)) := fun hline =>
      no_strict_T_null_convex_support_of_isLineCone4 hε₀ hfam hq_fr_erg hline hq_supp
    obtain ⟨V_q0, f_q, hVq0_open, hq_Vq0, _, hfq_cd, hfq_0, hfq_H, hfq_grad, hfq_hess⟩ := hq_supp
    let V_q1 : Set Vec3 := V_q0 ∩ O
    have hVq1_open : IsOpen V_q1 := hVq0_open.inter hO_open
    have hq_Vq1 : γ t_q ∈ V_q1 := ⟨hq_Vq0, hq_O⟩
    have hVq1_Ω : V_q1 ⊆ S.Ω₃ := fun _ hy => S.Q_sub_Ω₃ (hO_erg hy.2).1
    let W_neg_q : Set Vec3 := V_q1 ∩ extDomain3 S P H
    have hWneg_q_open : IsOpen W_neg_q := hVq1_open.inter hW_open
    let f4_q : Vec4 → ℝ := fun x => f_q (spatialProj4 x) - 0
    have hf4_cd : ContDiffOn ℝ (⊤ : ℕ∞) f4_q (stationaryCylinder4 V_q1) :=
      ((hfq_cd.mono inter_subset_left).comp contDiff_spatialProj4.contDiffOn
        (fun _ hx => hx)).sub contDiffOn_const
    have hf4_stat : ∀ x ∈ stationaryCylinder4 V_q1,
        dirDeriv4 f4_q x (stationaryVec4 x) = 0 := by
      intro x hx
      have hfd : DifferentiableAt ℝ (fun z => f_q z - 0) (spatialProj4 x) :=
        ((((hfq_cd.mono inter_subset_left).sub contDiffOn_const).contDiffAt
          (hVq1_open.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
      unfold dirDeriv4 stationaryVec4
      simp only [basisVec4_apply, Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        one_mul, zero_mul, add_zero]
      exact pderiv4_comp_spatialProj4 hfd 0
    have hsp_pt : spatialProj4 (spacetimePoint4 0 (γ t_q)) = γ t_q := by
      ext i; rfl
    have hf4_conv : IsStrictlyTNullConvexAt4 S.g stationaryVec4 f4_q
        (spacetimePoint4 0 (γ t_q)) := by
      refine isStrictlyTNullConvexAt4_comp_spatialProj4 S 0
        (by rw [hsp_pt]; exact hq_fr_erg.2)
        (by rw [hsp_pt]; exact (hfq_cd.contDiffAt (hVq0_open.mem_nhds hq_Vq0)).of_le (by simp))
        (by rw [hsp_pt]; exact hfq_grad)
        (by rw [hsp_pt]; exact hfq_hess)
    have hsub_neg_q : ∀ y ∈ V_q1,
        f4_q (spacetimePoint4 0 y) < f4_q (spacetimePoint4 0 (γ t_q)) → y ∈ W_neg_q := by
      intro y hy hlt
      have hsp_y : spatialProj4 (spacetimePoint4 0 y) = y := by ext i; rfl
      dsimp [f4_q] at hlt
      rw [hsp_y, hsp_pt, hfq_0, sub_zero, sub_zero] at hlt
      have hy_notH : y ∉ H := fun hyH => not_le_of_gt hlt (hfq_H y ⟨hy.1, hyH⟩)
      have hy_sdiff : y ∈ O \ H := ⟨hy.2, hy_notH⟩
      rw [hO_sdiff] at hy_sdiff
      exact ⟨hy, hy_sdiff.2⟩
    have hcyl_sub : stationaryCylinder4 W_neg_q ⊆ stationaryCylinder4 (extDomain3 S P H) :=
      fun _ hx => hx.2
    have hZ_kill_neg : IsKillingField4 Z S.g (stationaryCylinder4 W_neg_q) :=
      ⟨fun μ => (hpflow.killing.smooth μ).mono hcyl_sub,
       fun x hx a b => hpflow.killing.killing x (hcyl_sub hx) a b⟩
    obtain ⟨W_q_ext, Z_q, hWq_ext_open, hq_Wq_ext, hWq_ext_sub, hZq_kill, hZq_time, _, hZq_ag⟩ :=
      local_killing_extension_of_strict_T_null_convex
        S.isOpen_Ω₃ hVq1_open hWneg_q_open hVq1_Ω inter_subset_left
        S.vacuum S.stationary_killing hq_Vq1 hf4_cd hf4_stat hf4_conv hsub_neg_q
        hZ_kill_neg (fun x hx => hpflow.commutes_stationary x (hcyl_sub hx))
    -- Identify `killingJetSlice3 S Z_q (γ t_q) = J_lim (γ t_q)` along a ray in `{f_q < 0}`
    let g_q : Vec3 := fun i => pderiv3 i f_q (γ t_q)
    have hgq_ne : g_q ≠ 0 := by
      obtain ⟨i, hi⟩ := hfq_grad
      intro h0; exact hi (congr_fun h0 i)
    have hfq_d : DifferentiableAt ℝ f_q (γ t_q) :=
      ((hfq_cd.contDiffAt (hVq0_open.mem_nhds hq_Vq0)).of_le (by simp)).differentiableAt one_ne_zero
    have hray_hd : HasDerivAt (fun τ : ℝ => f_q (γ t_q - τ • g_q)) (-euclidSqFin 3 g_q) 0 := by
      have hγq_hd : ∀ i : Fin 3, HasDerivAt (fun τ : ℝ => (γ t_q - τ • g_q) i) (-g_q i) 0 :=
        fun i => by
          have h0 := ((hasDerivAt_id' (0 : ℝ)).mul_const (g_q i)).const_sub (γ t_q i)
          simpa [Pi.sub_apply, Pi.smul_apply] using h0
      have h0_pt : γ t_q - (0 : ℝ) • g_q = γ t_q := by ext i; simp
      have hfd0 : DifferentiableAt ℝ f_q (γ t_q - (0 : ℝ) • g_q) := by rwa [h0_pt]
      refine (hasDerivAt_comp_vec3 hfd0 hγq_hd).congr_deriv ?_
      rw [h0_pt]; unfold dirDeriv3 euclidSqFin
      simp only [g_q, Fin.sum_univ_three]; ring
    have hgq_sq_pos : 0 < euclidSqFin 3 g_q := by
      by_contra hle; push Not at hle
      exact hgq_ne ((euclidNorm3_eq_zero_iff g_q).mp (by
        rw [euclidNorm3_eq_sqrt, le_antisymm hle (euclidSqFin_nonneg 3 g_q), Real.sqrt_zero]))
    have hev_neg : ∀ᶠ τ : ℝ in 𝓝[>] 0,
        γ t_q - τ • g_q ∈ W_q_ext ∧ f_q (γ t_q - τ • g_q) < 0 := by
      have hcont_ray : Continuous (fun τ : ℝ => γ t_q - τ • g_q) :=
        continuous_const.sub (continuous_id.smul continuous_const)
      have h_in_W : ∀ᶠ τ : ℝ in 𝓝 (0 : ℝ), γ t_q - τ • g_q ∈ W_q_ext :=
        (hcont_ray.continuousAt (x := 0)).preimage_mem_nhds (by
          have h0_pt : γ t_q - (0 : ℝ) • g_q = γ t_q := by ext i; simp
          rw [h0_pt]; exact hWq_ext_open.mem_nhds hq_Wq_ext)
      have hsl_tendsto := hray_hd.tendsto_slope_zero_right
      have hsl_neg : ∀ᶠ τ : ℝ in 𝓝[>] 0,
          τ⁻¹ • (f_q (γ t_q - (0 + τ) • g_q) - f_q (γ t_q - (0 : ℝ) • g_q)) < 0 :=
        hsl_tendsto.eventually (isOpen_Iio.mem_nhds (neg_neg_of_pos hgq_sq_pos))
      filter_upwards [nhdsWithin_le_nhds h_in_W, hsl_neg, self_mem_nhdsWithin] with τ hW hsl hτ_pos
      refine ⟨hW, ?_⟩
      have h0_pt : γ t_q - (0 : ℝ) • g_q = γ t_q := by ext i; simp
      rw [zero_add, h0_pt, hfq_0, sub_zero, smul_eq_mul] at hsl
      have hmul := mul_lt_mul_of_pos_left hsl hτ_pos
      rwa [mul_zero, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hτ_pos), one_mul] at hmul
    have hWq_Ω : W_q_ext ⊆ S.Ω₃ := hWq_ext_sub.trans hVq1_Ω
    have hgWq : IsSmoothLorentzianMetric4 S.g (stationaryCylinder4 W_q_ext) :=
      { open_domain := isOpen_stationaryCylinder4 hWq_ext_open
        smooth := fun a b => (hgΩ.smooth a b).mono fun _ hx => hWq_Ω hx
        lorentzian := fun z hz => hgΩ.lorentzian z (hWq_Ω hz) }
    have hJet_Zq_cd := contDiffOn_killingJet4 hgWq hZq_kill
    have hJet_Zq_ca : ContinuousAt (killingJetSlice3 S Z_q) (γ t_q) := by
      have hpt0_cd : ContDiff ℝ (⊤ : ℕ∞) (spacetimePoint4 0) :=
        contDiff_spacetimePoint4.comp (contDiff_const.prodMk contDiff_id)
      have hmaps_Wq : MapsTo (spacetimePoint4 0) W_q_ext (stationaryCylinder4 W_q_ext) :=
        fun y hy => (mem_stationaryCylinder4_spacetimePoint4 _ 0 y).mpr hy
      have h1 : ContinuousAt (fun y => (killingJetSlice3 S Z_q y).1) (γ t_q) :=
        continuousAt_pi.mpr fun b =>
          ((hJet_Zq_cd.1 b).comp hpt0_cd.contDiffOn hmaps_Wq).continuousOn.continuousAt
            (hWq_ext_open.mem_nhds hq_Wq_ext)
      have h2 : ContinuousAt (fun y => (killingJetSlice3 S Z_q y).2) (γ t_q) :=
        continuousAt_pi.mpr fun a => continuousAt_pi.mpr fun b =>
          ((hJet_Zq_cd.2 a b).comp hpt0_cd.contDiffOn hmaps_Wq).continuousOn.continuousAt
            (hWq_ext_open.mem_nhds hq_Wq_ext)
      exact h1.prodMk h2
    have hray_tendsto_nhds : Tendsto (fun τ : ℝ => γ t_q - τ • g_q) (𝓝[>] 0) (𝓝 (γ t_q)) := by
      have hc : Continuous (fun τ : ℝ => γ t_q - τ • g_q) :=
        continuous_const.sub (continuous_id.smul continuous_const)
      have hca : ContinuousAt (fun τ : ℝ => γ t_q - τ • g_q) 0 := hc.continuousAt
      have h0 : γ t_q - (0 : ℝ) • g_q = γ t_q := by ext i; simp
      have ht0 : Tendsto (fun τ : ℝ => γ t_q - τ • g_q) (𝓝 0) (𝓝 (γ t_q)) := by
        simpa only [h0] using hca.tendsto
      exact ht0.mono_left nhdsWithin_le_nhds
    have hray_tendsto_OH : Tendsto (fun τ : ℝ => γ t_q - τ • g_q) (𝓝[>] 0) (𝓝[O \ H] (γ t_q)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨hray_tendsto_nhds, ?_⟩
      filter_upwards [hev_neg] with τ ⟨hW, hneg⟩
      have hVq1 : γ t_q - τ • g_q ∈ V_q1 := hWq_ext_sub hW
      exact ⟨hVq1.2, fun hH => not_le_of_gt hneg (hfq_H _ ⟨hVq1.1, hH⟩)⟩
    have hjet_props := hO_jet (γ t_q) ⟨hq_fr_erg.1, hq_O⟩ hnot_line
    have ht_lim1 : Tendsto (fun τ : ℝ => killingJetSlice3 S Z_q (γ t_q - τ • g_q))
        (𝓝[>] 0) (𝓝 (killingJetSlice3 S Z_q (γ t_q))) :=
      hJet_Zq_ca.tendsto.comp hray_tendsto_nhds
    have ht_lim2 : Tendsto (fun τ : ℝ => killingJetSlice3 S Z_q (γ t_q - τ • g_q))
        (𝓝[>] 0) (𝓝 (J_lim (γ t_q))) := by
      refine (hjet_props.1.comp hray_tendsto_OH).congr' ?_
      filter_upwards [hev_neg] with τ ⟨hW, hneg⟩
      dsimp only [Function.comp_def]
      have hU_nb : IsOpen {y ∈ W_q_ext | f_q y < 0} :=
        ((hfq_cd.mono (hWq_ext_sub.trans inter_subset_left)).continuousOn).isOpen_inter_preimage
          hWq_ext_open isOpen_Iio
      have hev_Z : ∀ x ∈ stationaryCylinder4 {y ∈ W_q_ext | f_q y < 0}, Z_q x = Z x := by
        intro x hx
        refine hZq_ag x hx.1 ?_
        dsimp [f4_q]
        rw [hsp_pt, hfq_0, sub_zero, sub_zero]
        exact hx.2
      let x₀ := spacetimePoint4 0 (γ t_q - τ • g_q)
      have hpt_mem : x₀ ∈ stationaryCylinder4 {y ∈ W_q_ext | f_q y < 0} :=
        (mem_stationaryCylinder4_spacetimePoint4 _ 0 _).mpr ⟨hW, hneg⟩
      have hev_Z4 : Z =ᶠ[𝓝 x₀] Z_q := by
        filter_upwards [(isOpen_stationaryCylinder4 hU_nb).mem_nhds hpt_mem] with x hx
        exact (hev_Z x hx).symm
      have hev_cov : ∀ δ : Fin 4,
          (fun y => covectorLower4 S.g Z y δ) =ᶠ[𝓝 x₀]
            (fun y => covectorLower4 S.g Z_q y δ) := fun δ => by
        filter_upwards [hev_Z4] with y hy
        unfold covectorLower4; rw [hy]
      refine Prod.ext (funext fun δ => (hev_cov δ).self_of_nhds)
        (funext fun a => funext fun δ => ?_)
      change covDerivCovec4 S.g Z x₀ a δ = covDerivCovec4 S.g Z_q x₀ a δ
      unfold covDerivCovec4
      rw [pderiv4_eq_of_eventuallyEq (hev_cov δ) a]
      congr 1; refine Finset.sum_congr rfl fun σ _ => ?_
      have hcov_σ : covectorLower4 S.g Z x₀ σ = covectorLower4 S.g Z_q x₀ σ :=
        (hev_cov σ).self_of_nhds
      rw [hcov_σ]
    have hneBot : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
    have hJ_eq_lim : killingJetSlice3 S Z_q (γ t_q) = J_lim (γ t_q) :=
      tendsto_nhds_unique ht_lim1 ht_lim2
    obtain ⟨r_eq, hr_eq_pos, hr_eq_sub, hag_ball⟩ :=
      hjet_props.2.2.2.2 W_q_ext Z_q hWq_ext_open hq_Wq_ext hWq_Ω hZq_kill hZq_time hJ_eq_lim
    exact ⟨euclidBall3 (γ t_q) r_eq, Z_q, isOpen_euclidBall3 _ _,
      mem_euclidBall3_self _ hr_eq_pos, hr_eq_sub.trans hWq_Ω,
      ⟨fun μ => (hZq_kill.smooth μ).mono fun _ hx => hr_eq_sub hx,
       fun x hx a b => hZq_kill.killing x (hr_eq_sub hx) a b⟩,
      fun y hy t => hZq_time y (hr_eq_sub hy) t,
      hag_ball⟩
  -- Verify `h_inv` for `compact_slice_periodic_killing_extension`
  have h_inv : ∀ (V : Set Vec3) (Z_loc : VecField4),
      IsOpen V → V ⊆ O → K_γ ⊆ V →
      IsKillingField4 Z_loc S.g (stationaryCylinder4 V) →
      (∀ q ∈ V, ∀ t : ℝ, Z_loc (spacetimePoint4 t q) = Z_loc (spacetimePoint4 0 q)) →
      (∀ x ∈ stationaryCylinder4 (V ∩ extDomain3 S P H), Z_loc x = Z x) →
      ∀ (η : ℝ → Vec3) (T : ℝ), 0 ≤ T →
        η 0 ∈ K_γ →
        (∀ s ∈ Icc 0 T, η s ∈ V) →
        (∀ s ∈ Icc 0 T, ∀ i : Fin 3,
          HasDerivAt (fun u => η u i) (spatialProj4 (Z_loc (spacetimePoint4 0 (η s))) i) s) →
        ∀ s ∈ Icc 0 T, η s ∈ K_γ := by
    intro V Z_loc hV_open _ hKγ_V hZloc_kill _ hZloc_ag η T hT hη0_Kγ hη_V hη_ode
    let Z₃_loc : VecField3 := fun q => spatialProj4 (Z_loc (spacetimePoint4 0 q))
    have hZ₃_loc_cd : ContDiffOn ℝ (⊤ : ℕ∞) Z₃_loc V := by
      refine contDiffOn_pi.mpr fun i => ?_
      have hpt0_cd : ContDiff ℝ (⊤ : ℕ∞) (spacetimePoint4 0) :=
        contDiff_spacetimePoint4.comp (contDiff_const.prodMk contDiff_id)
      exact (hZloc_kill.smooth i.succ).comp hpt0_cd.contDiffOn
        fun q hq => (mem_stationaryCylinder4_spacetimePoint4 V 0 q).mpr hq
    -- Show `γ' t = Z₃_loc (γ t)` for all `t : ℝ` by passing `q_seq n → p`
    have hγ_ode : ∀ t : ℝ, ∀ i : Fin 3, HasDerivAt (fun τ => γ τ i) (Z₃_loc (γ t) i) t := by
      intro t i
      let F_i : ℝ × Vec3 → ℝ := fun x => I_ext x.1 x.2 i
      have hFi_cd : ContDiff ℝ (⊤ : ℕ∞) F_i :=
        ((coordCLM3 i).contDiff).comp hI_ext_cd
      let dI_i : ℝ × Vec3 → ℝ := fun x => fderiv ℝ F_i x (1, 0)
      have hdI_cont : Continuous dI_i := by
        let ev10 : ((ℝ × Vec3) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (1, 0)
        exact ev10.continuous.comp (hFi_cd.continuous_fderiv (by simp))
      have hdI_hd : ∀ (τ : ℝ) (q : Vec3), HasDerivAt (fun s => I_ext s q i) (dI_i (τ, q)) τ := by
        intro τ q
        have hfd : DifferentiableAt ℝ F_i (τ, q) :=
          ((hFi_cd.of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).contDiffAt).differentiableAt
            one_ne_zero
        have hcurve : HasDerivAt (fun s : ℝ => (s, q)) ((1 : ℝ), (0 : Vec3)) τ :=
          (hasDerivAt_id τ).prodMk (hasDerivAt_const τ q)
        exact hfd.hasFDerivAt.comp_hasDerivAt τ hcurve
      have hγt_V : γ t ∈ V := hKγ_V (hγ_in_Kγ t)
      have hIt_cont : Continuous (I_ext t) :=
        (hI_ext_cd.comp (contDiff_const.prodMk contDiff_id)).continuous
      have ht_Iqn : Tendsto (fun n => I_ext t (q_seq n)) atTop (𝓝 (γ t)) :=
        hIt_cont.continuousAt.tendsto.comp hq_seq_tendsto
      have hev_in_V : ∀ᶠ n : ℕ in atTop, I_ext t (q_seq n) ∈ V :=
        ht_Iqn.eventually (hV_open.mem_nhds hγt_V)
      have ht_lhs : Tendsto (fun n => dI_i (t, q_seq n)) atTop (𝓝 (dI_i (t, p))) :=
        hdI_cont.continuousAt.tendsto.comp (tendsto_const_nhds.prodMk_nhds hq_seq_tendsto)
      have ht_rhs : Tendsto (fun n => dI_i (t, q_seq n)) atTop (𝓝 (Z₃_loc (γ t) i)) := by
        have hZloc_ca : ContinuousAt (fun q => Z₃_loc q i) (γ t) :=
          ((contDiffOn_pi.mp hZ₃_loc_cd i).continuousOn).continuousAt (hV_open.mem_nhds hγt_V)
        refine (hZloc_ca.tendsto.comp ht_Iqn).congr' ?_
        filter_upwards [hev_in_V] with n hnV
        dsimp only [Function.comp_def]
        obtain ⟨hBp, hfneg, hWn⟩ := hq_seq_props n
        have hfn_eq : (fun s => I_ext s (q_seq n) i) = fun s => φ s (q_seq n) i := by
          ext s; rw [hI_eq_φ s (q_seq n) hBp hfneg]
        have hd1 := hdI_hd t (q_seq n)
        rw [hfn_eq] at hd1
        have hx0_n : spacetimePoint4 0 (q_seq n) ∈ stationaryCylinder4 (extDomain3 S P H) :=
          (mem_stationaryCylinder4_spacetimePoint4 _ 0 _).mpr hWn
        have hd2 := hpflow.hasDerivAt_flow (isOpen_stationaryCylinder4 hW_open) hx0_n t i.succ
        let y_n := Φ t (spacetimePoint4 0 (q_seq n))
        have hyn_eta : y_n = spacetimePoint4 (y_n 0) (φ t (q_seq n)) := by
          ext μ; fin_cases μ <;> rfl
        have hZ_yn : Z y_n i.succ = Z₃_loc (I_ext t (q_seq n)) i := by
          change Z y_n i.succ = Z_loc (spacetimePoint4 0 (I_ext t (q_seq n))) i.succ
          have hI_eq_n : I_ext t (q_seq n) = φ t (q_seq n) := hI_eq_φ t (q_seq n) hBp hfneg
          rw [hyn_eta, hZ_stat (φ t (q_seq n)) (hpflow.flow_maps t _ hx0_n) (y_n 0), hI_eq_n]
          exact (congr_fun (hZloc_ag (spacetimePoint4 0 (φ t (q_seq n)))
            ((mem_stationaryCylinder4_spacetimePoint4 _ 0 _).mpr
              ⟨hI_eq_n ▸ hnV, hpflow.flow_maps t _ hx0_n⟩))
            i.succ).symm
        rw [hZ_yn] at hd2
        exact hd2.unique hd1
      have hd_eq : dI_i (t, p) = Z₃_loc (γ t) i := tendsto_nhds_unique ht_lhs ht_rhs
      rw [← hd_eq]
      exact hdI_hd t p
    obtain ⟨t₀, _, ht₀_eq⟩ := hη0_Kγ
    have huniq := ode_unique_on_Icc (U := V) (F := Z₃_loc) hV_open
      (hZ₃_loc_cd.of_le (by simp))
      (t₀ := 0) ⟨le_rfl, hT⟩
      hη_V
      (fun s _ => hKγ_V (hγ_in_Kγ (t₀ + s)))
      hη_ode
      (fun s _ i => by
        have hc := (hγ_ode (t₀ + s) i).comp s ((hasDerivAt_id s).const_add t₀)
        simpa [Function.comp_def, mul_one] using hc)
      (by rw [add_zero]; exact ht₀_eq.symm)
    intro s hs
    rw [huniq s hs]
    exact hγ_in_Kγ (t₀ + s)
  -- Apply `compact_slice_periodic_killing_extension`
  obtain ⟨W_tube, Z_ext, Φ_ext, hWtube_open, hKγ_Wtube, hWtube_O, hflow_ext,
    hΦext_Wtube, hag_W, hconn_union, hconn_tube⟩ :=
    compact_slice_periodic_killing_extension
      S.isOpen_Ω₃ hW_open hW_sub_Ω hO_open (hO_erg.trans fun _ hq => S.Q_sub_Ω₃ hq.1)
      hKγ_cpt hKγ_O hKγ_clW hgΩ hfam.periodic_flow h_loc h_inv
  let Ψ₃ : ℝ → Vec3 → Vec3 := fun θ q => spatialProj4 (Φ_ext θ (spacetimePoint4 0 q))
  have hadm_ext : IsAdmissibleErgoregionKillingExt4 S P (extDomain3 S P H ∪ W_tube) Z_ext Φ_ext :=
    { W_open := hW_open.union hWtube_open
      W_connected := hconn_union hadm.W_connected
      W_sub_Q := union_subset hadm.W_sub_Q (hWtube_O.trans fun _ hq => (hO_erg hq).1)
      C_plus_sub_W := hadm.C_plus_sub_W.trans subset_union_left
      periodic_flow := hflow_ext
      agrees_on_C_plus := fun x hx =>
        (hag_W x (hadm.C_plus_sub_W hx)).1.trans (hadm.agrees_on_C_plus x hx) }
  obtain ⟨hΨ₃_cd, hΨ₃_zero, _, hΨ₃_add, _, _, _⟩ :=
    spatial_flow_pullbackMetric3_and_jac_bound S hadm_ext.W_open
      (hadm_ext.W_sub_Q.trans S.Q_sub_Ω₃) hflow_ext.toIsPeriodicKillingFlow4
  change (∀ q ∈ extDomain3 S P H ∪ W_tube, Ψ₃ 0 q = q) at hΨ₃_zero
  change (∀ t₁ t₂ : ℝ, ∀ q ∈ extDomain3 S P H ∪ W_tube, Ψ₃ (t₁ + t₂) q = Ψ₃ t₁ (Ψ₃ t₂ q)) at hΨ₃_add
  -- Identify `Ψ₃ θ p = γ θ` for all `θ : ℝ`
  have hΨ₃_p_eq_γ : ∀ θ : ℝ, Ψ₃ θ p = γ θ := by
    intro θ
    have hΨ₃_Wtube : ∀ s : ℝ, ∀ q ∈ W_tube, Ψ₃ s q ∈ W_tube :=
      fun s q hq => hΦext_Wtube s (spacetimePoint4 0 q)
        ((mem_stationaryCylinder4_spacetimePoint4 W_tube 0 q).mpr hq)
    have hΨ₃_p_cont : Continuous (fun s : ℝ => Ψ₃ s p) := by
      refine continuous_pi fun i => ?_
      have hcd : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => Ψ₃ s p i) := by
        rw [contDiff_iff_contDiffAt]; intro s
        exact ((hΨ₃_cd i).contDiffAt
          ((isOpen_univ.prod hadm_ext.W_open).mem_nhds ⟨trivial, Or.inr (hKγ_Wtube hp_Kγ)⟩)).comp s
          (contDiffAt_id.prodMk contDiffAt_const)
      exact hcd.continuous
    -- On `[0, 2π]`, `s ↦ Ψ₃ s p` and `γ` both solve `y' = Z₃_ext y` in `W_tube` from `p`
    have h2pi_nn : 0 ≤ 2 * Real.pi := Real.two_pi_pos.le
    have hΨ₃_ode : ∀ s : ℝ, ∀ i : Fin 3,
        HasDerivAt (fun τ => Ψ₃ τ p i) (spatialProj4 (Z_ext (spacetimePoint4 0 (Ψ₃ s p))) i) s := by
      exact hflow_ext.toIsPeriodicKillingFlow4.hasDerivAt_spatial
        hadm_ext.W_open (Or.inr (hKγ_Wtube hp_Kγ))
    -- Compare via `h_inv` on `V = W_tube`, `Z_loc = Z_ext`: first show `Ψ₃ s p = γ s` on `[0, 2π]`
    let Z₃_ext : VecField3 := fun q => spatialProj4 (Z_ext (spacetimePoint4 0 q))
    have hZ₃_ext_cd : ContDiffOn ℝ 1 Z₃_ext W_tube := by
      refine contDiffOn_pi.mpr fun i => ?_
      have hpt0_cd : ContDiff ℝ (⊤ : ℕ∞) (spacetimePoint4 0) :=
        contDiff_spacetimePoint4.comp (contDiff_const.prodMk contDiff_id)
      exact ((hflow_ext.killing.smooth i.succ).comp hpt0_cd.contDiffOn
        fun q hq => (mem_stationaryCylinder4_spacetimePoint4 _ 0 q).mpr (Or.inr hq)).of_le
        (by simp)
    have hγ_ode_ext : ∀ s : ℝ, ∀ i : Fin 3, HasDerivAt (fun τ => γ τ i) (Z₃_ext (γ s) i) s := by
      intro s i
      let F_i : ℝ × Vec3 → ℝ := fun x => I_ext x.1 x.2 i
      have hFi_cd : ContDiff ℝ (⊤ : ℕ∞) F_i := ((coordCLM3 i).contDiff).comp hI_ext_cd
      let dI_i : ℝ × Vec3 → ℝ := fun x => fderiv ℝ F_i x (1, 0)
      have hdI_cont : Continuous dI_i := by
        let ev10 : ((ℝ × Vec3) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (1, 0)
        exact ev10.continuous.comp (hFi_cd.continuous_fderiv (by simp))
      have hdI_hd : ∀ (τ : ℝ) (q : Vec3), HasDerivAt (fun r => I_ext r q i) (dI_i (τ, q)) τ := by
        intro τ q
        have hfd : DifferentiableAt ℝ F_i (τ, q) :=
          ((hFi_cd.of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).contDiffAt).differentiableAt
            one_ne_zero
        have hcurve : HasDerivAt (fun r : ℝ => (r, q)) ((1 : ℝ), (0 : Vec3)) τ :=
          (hasDerivAt_id τ).prodMk (hasDerivAt_const τ q)
        exact hfd.hasFDerivAt.comp_hasDerivAt τ hcurve
      have hγs_Wtube : γ s ∈ W_tube := hKγ_Wtube (hγ_in_Kγ s)
      have hIs_cont : Continuous (I_ext s) :=
        (hI_ext_cd.comp (contDiff_const.prodMk contDiff_id)).continuous
      have ht_Iqn : Tendsto (fun n => I_ext s (q_seq n)) atTop (𝓝 (γ s)) :=
        hIs_cont.continuousAt.tendsto.comp hq_seq_tendsto
      have ht_lhs : Tendsto (fun n => dI_i (s, q_seq n)) atTop (𝓝 (dI_i (s, p))) :=
        hdI_cont.continuousAt.tendsto.comp (tendsto_const_nhds.prodMk_nhds hq_seq_tendsto)
      have ht_rhs : Tendsto (fun n => dI_i (s, q_seq n)) atTop (𝓝 (Z₃_ext (γ s) i)) := by
        have hZca : ContinuousAt (fun q => Z₃_ext q i) (γ s) :=
          ((contDiffOn_pi.mp hZ₃_ext_cd i).continuousOn).continuousAt (hWtube_open.mem_nhds hγs_Wtube)
        refine (hZca.tendsto.comp ht_Iqn).congr' (Filter.Eventually.of_forall fun n => ?_)
        dsimp only [Function.comp_def]
        obtain ⟨hBp, hfneg, hWn⟩ := hq_seq_props n
        have hfn_eq : (fun r => I_ext r (q_seq n) i) = fun r => φ r (q_seq n) i := by
          ext r; rw [hI_eq_φ r (q_seq n) hBp hfneg]
        have hd1 := hdI_hd s (q_seq n)
        rw [hfn_eq] at hd1
        have hx0_n : spacetimePoint4 0 (q_seq n) ∈ stationaryCylinder4 (extDomain3 S P H) :=
          (mem_stationaryCylinder4_spacetimePoint4 _ 0 _).mpr hWn
        have hd2 := hpflow.hasDerivAt_flow (isOpen_stationaryCylinder4 hW_open) hx0_n s i.succ
        let y_n := Φ s (spacetimePoint4 0 (q_seq n))
        have hyn_eta : y_n = spacetimePoint4 (y_n 0) (φ s (q_seq n)) := by
          ext μ; fin_cases μ <;> rfl
        have hZ_yn : Z y_n i.succ = Z₃_ext (I_ext s (q_seq n)) i := by
          change Z y_n i.succ = Z_ext (spacetimePoint4 0 (I_ext s (q_seq n))) i.succ
          have hI_eq_n : I_ext s (q_seq n) = φ s (q_seq n) := hI_eq_φ s (q_seq n) hBp hfneg
          rw [hyn_eta, hZ_stat (φ s (q_seq n)) (hpflow.flow_maps s _ hx0_n) (y_n 0), hI_eq_n]
          exact (congr_fun (hag_W (spacetimePoint4 0 (φ s (q_seq n)))
            ((mem_stationaryCylinder4_spacetimePoint4 _ 0 _).mpr
              (hpflow.flow_maps s _ hx0_n))).1
            i.succ).symm
        rw [hZ_yn] at hd2
        exact hd2.unique hd1
      have hd_eq : dI_i (s, p) = Z₃_ext (γ s) i := tendsto_nhds_unique ht_lhs ht_rhs
      rw [← hd_eq]; exact hdI_hd s p
    have heq_Icc : ∀ s ∈ Icc 0 (2 * Real.pi), Ψ₃ s p = γ s :=
      ode_unique_on_Icc (U := W_tube) (F := Z₃_ext) hWtube_open hZ₃_ext_cd
        (t₀ := 0) ⟨le_rfl, h2pi_nn⟩
        (fun s _ => hΨ₃_Wtube s p (hKγ_Wtube hp_Kγ))
        (fun s _ => hKγ_Wtube (hγ_in_Kγ s))
        (fun s _ i => hΨ₃_ode s i)
        (fun s _ i => hγ_ode_ext s i)
        (by rw [hΨ₃_zero p (Or.inr (hKγ_Wtube hp_Kγ))]; exact hI0_p.symm)
    have hΨ₃_per : ∀ t : ℝ, Ψ₃ (t + 2 * Real.pi) p = Ψ₃ t p := by
      intro t
      rw [add_comm t (2 * Real.pi), hΨ₃_add (2 * Real.pi) t p (Or.inr (hKγ_Wtube hp_Kγ))]
      have hx : spacetimePoint4 0 (Ψ₃ t p) ∈ stationaryCylinder4 (extDomain3 S P H ∪ W_tube) :=
        (mem_stationaryCylinder4_spacetimePoint4 _ 0 _).mpr
          (Or.inr (hΨ₃_Wtube t p (hKγ_Wtube hp_Kγ)))
      ext i
      change Φ_ext (2 * Real.pi) (spacetimePoint4 0 (Ψ₃ t p)) i.succ = (Ψ₃ t p) i
      rw [hflow_ext.flow_period _ hx]; simp [spacetimePoint4]
    have hΨ₃_zsmul : ∀ (k : ℤ) (t : ℝ), Ψ₃ (t + (k : ℝ) * (2 * Real.pi)) p = Ψ₃ t p := by
      intro k
      induction k using Int.induction_on with
      | zero => intro t; simp
      | succ m ih =>
          intro t
          have hrw : t + (((m : ℤ) + 1 : ℤ) : ℝ) * (2 * Real.pi) =
              (t + ((m : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
          rw [hrw, hΨ₃_per, ih t]
      | pred m ih =>
          intro t
          have hrw : t + ((-(m : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi) + 2 * Real.pi =
              t + (-(m : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
          have h1 := hΨ₃_per (t + ((-(m : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi))
          rw [hrw] at h1
          rw [← h1]; simpa using ih t
    let k : ℤ := Int.floor (θ / (2 * Real.pi))
    let t₀ : ℝ := θ - (k : ℝ) * (2 * Real.pi)
    have ht₀_Icc : t₀ ∈ Icc 0 (2 * Real.pi) := by
      refine ⟨?_, ?_⟩
      · dsimp [t₀, k]
        have := (le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le (θ / (2 * Real.pi)))
        linarith
      · dsimp [t₀, k]
        have := (div_lt_iff₀ Real.two_pi_pos).mp (Int.lt_floor_add_one (θ / (2 * Real.pi)))
        linarith
    have hsum : t₀ + (k : ℝ) * (2 * Real.pi) = θ := by dsimp [t₀]; ring
    rw [← hsum, hΨ₃_zsmul k t₀, hγ_zsmul k t₀, heq_Icc t₀ ht₀_Icc]
  have hKγ_eq : ((fun θ => Ψ₃ θ p) '' Icc 0 (2 * Real.pi)) = K_γ := by
    have hfn : (fun θ => Ψ₃ θ p) = γ := funext hΨ₃_p_eq_γ
    rw [hfn]
  -- `Ψ₃ θ` preserves `H` on `W_tube`
  have hΨ₃_pres_H : ∀ θ : ℝ, ∀ q ∈ W_tube, Ψ₃ θ q ∈ H ↔ q ∈ H := by
    have hnotH_imp : ∀ θ : ℝ, ∀ q ∈ W_tube, q ∉ H → Ψ₃ θ q ∉ H := by
      intro θ q hqW hnotH
      have hq_O_sdiff : q ∈ O \ H := ⟨hWtube_O hqW, hnotH⟩
      rw [hO_sdiff] at hq_O_sdiff
      have hx0 : spacetimePoint4 0 q ∈ stationaryCylinder4 (extDomain3 S P H) :=
        (mem_stationaryCylinder4_spacetimePoint4 _ 0 q).mpr hq_O_sdiff.2
      have hΦ_eq : Φ_ext θ (spacetimePoint4 0 q) = Φ θ (spacetimePoint4 0 q) :=
        (hag_W _ hx0).2 θ
      have hΨ_in_W : Ψ₃ θ q ∈ extDomain3 S P H := by
        dsimp [Ψ₃]; rw [hΦ_eq]
        exact hpflow.flow_maps θ _ hx0
      exact fun hH => disjoint_extDomain3_of_subset_collarH0 hfam.H_sub_H0 _ hH hΨ_in_W
    intro θ q hqW
    have hΨ_Wtube : Ψ₃ θ q ∈ W_tube :=
      hΦext_Wtube θ (spacetimePoint4 0 q)
        ((mem_stationaryCylinder4_spacetimePoint4 W_tube 0 q).mpr hqW)
    constructor
    · intro hH
      by_contra hnot
      exact hnotH_imp θ q hqW hnot hH
    · intro hH
      by_contra hnot
      have hback := hnotH_imp (-θ) (Ψ₃ θ q) hΨ_Wtube hnot
      rw [← hΨ₃_add (-θ) θ q (Or.inr hqW), neg_add_cancel, hΨ₃_zero q (Or.inr hqW)] at hback
      exact hback hH
  refine ⟨O, W_tube, Z_ext, Φ_ext, hO_open, hO_erg, hO_sdiff, hWtube_open,
    hconn_tube hKγ_conn, hWtube_O, ?_, ?_, ?_, ?_,
    hadm_ext, hΦext_Wtube, hag_W, hΨ₃_pres_H⟩
  · change p ∈ (fun θ => Ψ₃ θ p) '' Icc 0 (2 * Real.pi); rw [hKγ_eq]; exact hp_Kγ
  · change IsCompact ((fun θ => Ψ₃ θ p) '' Icc 0 (2 * Real.pi)); rw [hKγ_eq]; exact hKγ_cpt
  · change ((fun θ => Ψ₃ θ p) '' Icc 0 (2 * Real.pi)) ⊆ W_tube; rw [hKγ_eq]; exact hKγ_Wtube
  · change ((fun θ => Ψ₃ θ p) '' Icc 0 (2 * Real.pi)) ⊆ frontier H ∩ O
    rw [hKγ_eq]; exact fun q hq => ⟨(hKγ_sub hq).1, hKγ_O hq⟩

end TruthMines.DegenerateErgoregionKillingExtension
