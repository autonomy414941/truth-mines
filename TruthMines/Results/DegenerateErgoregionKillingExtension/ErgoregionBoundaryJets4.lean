module

public import TruthMines.Results.DegenerateErgoregionKillingExtension.ErgoregionLinearReach4

/-!
# Kostant transport and limiting Killing data at the ergoregion boundary
-/

@[expose] public section

noncomputable section

open Filter Finset Function Matrix Metric Set Topology
open scoped ContDiff

namespace TruthMines.DegenerateErgoregionKillingExtension

open RotatingDegenerateVacuumExterior4

/-! ### 2. Kostant Killing jet transport and Radu Lemma 4.4 (boundary Killing jet limits) -/

/-- `20`-component `1`-jet `(X♭, D X♭)` of a spacetime vector field `X` at a point `x ∈ ℝ⁴`. -/
abbrev KillJet4 : Type := Vec4 × (Fin 4 → Fin 4 → ℝ)

/-- Metric-lowered Killing `1`-jet `(covectorLower4 g X x, covDerivCovec4 g X x)` at `x ∈ ℝ⁴`. -/
def killingJet4 (g : Sym2Field4) (X : VecField4) (x : Vec4) : KillJet4 :=
  (covectorLower4 g X x, covDerivCovec4 g X x)

/-- Killing `1`-jet of `X` restricted to the `{t = 0}` spatial slice `q ↦ (0, q)`. -/
def killingJetSlice3 (S : RotatingDegenerateVacuumExterior4) (X : VecField4) (q : Vec3) :
    KillJet4 :=
  killingJet4 S.g X (spacetimePoint4 0 q)

/-- Reconstruct a contravariant `4`-vector `X^μ = ∑_ν (g x)⁻¹_{μ ν} ξ_ν` from the `0`-jet `J.1`. -/
def vecFromKillJet4 (g : Sym2Field4) (x : Vec4) (J : KillJet4) : Vec4 :=
  fun μ => ∑ ν : Fin 4, (g x)⁻¹ μ ν * J.1 ν

/-- Euclidean squared norm `∑_b (J.1 b)^2 + ∑_{a, b} (J.2 a b)^2` of a `20`-component Killing jet. -/
def killJetSq4 (J : KillJet4) : ℝ :=
  (∑ b : Fin 4, (J.1 b) ^ 2) + (∑ a : Fin 4, ∑ b : Fin 4, (J.2 a b) ^ 2)

lemma killJetSq4_nonneg (J : KillJet4) : 0 ≤ killJetSq4 J :=
  add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma killJetSq4_eq_zero_iff (J : KillJet4) : killJetSq4 J = 0 ↔ J = 0 := by
  constructor
  · intro h0
    have h1_nn : 0 ≤ ∑ b : Fin 4, (J.1 b) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h2_nn : 0 ≤ ∑ a : Fin 4, ∑ b : Fin 4, (J.2 a b) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h1_0 : (∑ b : Fin 4, (J.1 b) ^ 2) = 0 := by unfold killJetSq4 at h0; linarith only [h0, h1_nn, h2_nn]
    have h2_0 : (∑ a : Fin 4, ∑ b : Fin 4, (J.2 a b) ^ 2) = 0 := by
      unfold killJetSq4 at h0; linarith only [h0, h1_nn, h2_nn]
    refine Prod.ext (funext fun b => ?_) (funext fun a => funext fun b => ?_)
    · have hb : (J.1 b) ^ 2 ≤ 0 :=
        (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ b)).trans_eq h1_0
      exact sq_eq_zero_iff.mp (le_antisymm hb (sq_nonneg _))
    · have hab : (J.2 a b) ^ 2 ≤ 0 := by
        have h1 : (J.2 a b) ^ 2 ≤ ∑ b' : Fin 4, (J.2 a b') ^ 2 :=
          Finset.single_le_sum (f := fun b' : Fin 4 => (J.2 a b') ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ b)
        have h2 : (∑ b' : Fin 4, (J.2 a b') ^ 2) ≤
            ∑ a' : Fin 4, ∑ b' : Fin 4, (J.2 a' b') ^ 2 :=
          Finset.single_le_sum (f := fun a' : Fin 4 => ∑ b' : Fin 4, (J.2 a' b') ^ 2)
            (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ a)
        linarith only [h1, h2, h2_0]
      exact sq_eq_zero_iff.mp (le_antisymm hab (sq_nonneg _))
  · rintro rfl
    unfold killJetSq4
    simp

/-- Directional Kostant linear transport operator `v^u M_u(x) J` for the `20`-component Killing
`1`-jet ODE `(2.53)` / `(4.31)`. -/
def kostantTransportOp4 (g : Sym2Field4) (x : Vec4) (v : Vec4) (J : KillJet4) : KillJet4 :=
  (fun b =>
    ∑ u : Fin 4, v u * (J.2 u b + ∑ τ : Fin 4, christoffel4 g x τ u b * J.1 τ),
   fun a b =>
    ∑ u : Fin 4, v u *
      ((∑ τ : Fin 4, (christoffel4 g x τ u a * J.2 τ b + christoffel4 g x τ u b * J.2 a τ)) +
       (∑ p : Fin 4, (∑ s : Fin 4, riemannLow4 g x b a u s * (g x)⁻¹ s p) * J.1 p)))

/-- Pointwise coefficient envelope `1 + ∑ |Γ| + ∑ |R · g⁻¹| ≥ 1` for `kostantTransportOp4`. -/
def kostantCoeffBound4 (g : Sym2Field4) (x : Vec4) : ℝ :=
  1 + (∑ τ : Fin 4, ∑ u : Fin 4, ∑ a : Fin 4, |christoffel4 g x τ u a|) +
    (∑ b : Fin 4, ∑ a : Fin 4, ∑ u : Fin 4, ∑ p : Fin 4,
      |∑ s : Fin 4, riemannLow4 g x b a u s * (g x)⁻¹ s p|)

lemma one_le_kostantCoeffBound4 (g : Sym2Field4) (x : Vec4) :
    1 ≤ kostantCoeffBound4 g x := by
  unfold kostantCoeffBound4
  have h1 : 0 ≤ ∑ τ : Fin 4, ∑ u : Fin 4, ∑ a : Fin 4, |christoffel4 g x τ u a| :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h2 : 0 ≤ ∑ b : Fin 4, ∑ a : Fin 4, ∑ u : Fin 4, ∑ p : Fin 4,
      |∑ s : Fin 4, riemannLow4 g x b a u s * (g x)⁻¹ s p| :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  linarith only [h1, h2]

lemma continuousOn_kostantCoeffBound4 {g : Sym2Field4} {U : Set Vec4}
    (hg : IsSmoothLorentzianMetric4 g U) :
    ContinuousOn (kostantCoeffBound4 g) U := by
  have hdet_ne : ∀ y ∈ U, (g y).det ≠ 0 :=
    fun y hy => ne_of_lt (hg.lorentzian y hy).det_neg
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
  exact (continuousOn_const.add hc1).add hc2

lemma vecFromKillJet4_killingJet4 (g : Sym2Field4) (X : VecField4) {x : Vec4}
    (hdet : IsUnit (g x).det) :
    vecFromKillJet4 g x (killingJet4 g X x) = X x := by
  ext s
  have hinv_m : (g x)⁻¹ * g x = 1 := Matrix.nonsing_inv_mul (g x) hdet
  calc
    vecFromKillJet4 g x (killingJet4 g X x) s
        = ∑ p : Fin 4, (g x)⁻¹ s p * covectorLower4 g X x p := rfl
    _ = ∑ q : Fin 4, ((g x)⁻¹ * g x) s q * X x q := by
          unfold covectorLower4
          simp only [Matrix.mul_apply, Fin.sum_univ_four]; ring
    _ = X x s := by
          rw [hinv_m]; simp [Matrix.one_apply]

lemma contDiffOn_killingJet4 {g : Sym2Field4} {X : VecField4} {U : Set Vec4}
    (hg : IsSmoothLorentzianMetric4 g U) (hX : IsKillingField4 X g U) :
    (∀ b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => (killingJet4 g X y).1 b) U) ∧
    (∀ a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => (killingJet4 g X y).2 a b) U) := by
  have hdet_ne : ∀ y ∈ U, (g y).det ≠ 0 :=
    fun y hy => ne_of_lt (hg.lorentzian y hy).det_neg
  have hξ : ∀ b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => covectorLower4 g X y b) U := fun b =>
    ContDiffOn.sum fun μ _ => (hg.smooth b μ).mul (hX.smooth μ)
  refine ⟨hξ, fun a b => ?_⟩
  exact (contDiffOn_pderiv4_top a hg.open_domain (hξ b)).sub
    (ContDiffOn.sum fun σ _ =>
      (contDiffOn_christoffel4 hg.open_domain hg.smooth hdet_ne σ a b).mul (hξ σ))

lemma killingJet4_pderiv4_eq {g : Sym2Field4} {X : VecField4} {U : Set Vec4}
    (hg : IsSmoothLorentzianMetric4 g U) (hX : IsKillingField4 X g U)
    {x : Vec4} (hx : x ∈ U) (u : Fin 4) :
    (∀ b : Fin 4,
      pderiv4 u (fun y => (killingJet4 g X y).1 b) x =
        (kostantTransportOp4 g x (basisVec4 u) (killingJet4 g X x)).1 b) ∧
    (∀ a b : Fin 4,
      pderiv4 u (fun y => (killingJet4 g X y).2 a b) x =
        (kostantTransportOp4 g x (basisVec4 u) (killingJet4 g X x)).2 a b) := by
  have hdet : IsUnit (g x).det :=
    isUnit_iff_ne_zero.mpr (ne_of_lt (hg.lorentzian x hx).det_neg)
  have hX_rec := vecFromKillJet4_killingJet4 g X hdet
  refine ⟨fun b => ?_, fun a b => ?_⟩
  · unfold kostantTransportOp4 killingJet4 covDerivCovec4 basisVec4
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  · have hk := kostant_killing_second_covDeriv4 hg hX hx u a b
    have hX_fn : ∀ s : Fin 4, X x s = ∑ p : Fin 4, (g x)⁻¹ s p * covectorLower4 g X x p :=
      fun s => (congr_fun hX_rec s).symm
    simp_rw [hX_fn] at hk
    have hswap :
        (∑ s : Fin 4, riemannLow4 g x b a u s * ∑ p : Fin 4, (g x)⁻¹ s p * covectorLower4 g X x p) =
        ∑ p : Fin 4, (∑ s : Fin 4, riemannLow4 g x b a u s * (g x)⁻¹ s p) *
          covectorLower4 g X x p := by
      simp only [Fin.sum_univ_four]; ring
    rw [hswap] at hk
    unfold kostantTransportOp4 killingJet4 basisVec4
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    change pderiv4 u (fun y => covDerivCovec4 g X y a b) x -
      ∑ τ : Fin 4, (christoffel4 g x τ u a * covDerivCovec4 g X x τ b +
                    christoffel4 g x τ u b * covDerivCovec4 g X x a τ) =
      ∑ p : Fin 4, (∑ s : Fin 4, riemannLow4 g x b a u s * (g x)⁻¹ s p) *
        covectorLower4 g X x p at hk
    linarith only [hk]

lemma killingJet4_hasDerivAt_curve {g : Sym2Field4} {X : VecField4} {U : Set Vec4}
    (hg : IsSmoothLorentzianMetric4 g U) (hX : IsKillingField4 X g U)
    {γ : ℝ → Vec4} {v : Vec4} {t : ℝ}
    (hγU : γ t ∈ U)
    (hγ' : ∀ μ : Fin 4, HasDerivAt (fun s => γ s μ) (v μ) t) :
    (∀ b : Fin 4,
      HasDerivAt (fun s => (killingJet4 g X (γ s)).1 b)
        ((kostantTransportOp4 g (γ t) v (killingJet4 g X (γ t))).1 b) t) ∧
    (∀ a b : Fin 4,
      HasDerivAt (fun s => (killingJet4 g X (γ s)).2 a b)
        ((kostantTransportOp4 g (γ t) v (killingJet4 g X (γ t))).2 a b) t) := by
  obtain ⟨hξ_cd, hF_cd⟩ := contDiffOn_killingJet4 hg hX
  have hp : ∀ u : Fin 4,
      (∀ b : Fin 4, pderiv4 u (fun y => (killingJet4 g X y).1 b) (γ t) =
        (kostantTransportOp4 g (γ t) (basisVec4 u) (killingJet4 g X (γ t))).1 b) ∧
      (∀ a b : Fin 4, pderiv4 u (fun y => (killingJet4 g X y).2 a b) (γ t) =
        (kostantTransportOp4 g (γ t) (basisVec4 u) (killingJet4 g X (γ t))).2 a b) :=
    fun u => killingJet4_pderiv4_eq hg hX hγU u
  refine ⟨fun b => ?_, fun a b => ?_⟩
  · have hd := hasDerivAt_comp_vec4_curve
      ((((hξ_cd b).contDiffAt (hg.open_domain.mem_nhds hγU)).of_le (by simp)).differentiableAt
        one_ne_zero) hγ'
    refine hd.congr_deriv ?_
    simp_rw [fun u => (hp u).1 b]
    unfold kostantTransportOp4 basisVec4
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · have hd := hasDerivAt_comp_vec4_curve
      ((((hF_cd a b).contDiffAt (hg.open_domain.mem_nhds hγU)).of_le (by simp)).differentiableAt
        one_ne_zero) hγ'
    refine hd.congr_deriv ?_
    simp_rw [fun u => (hp u).2 a b]
    unfold kostantTransportOp4 basisVec4
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

lemma kostantTransportOp4_sub (g : Sym2Field4) (x v : Vec4) (J₁ J₂ : KillJet4) :
    kostantTransportOp4 g x v (J₁ - J₂) =
      kostantTransportOp4 g x v J₁ - kostantTransportOp4 g x v J₂ := by
  refine Prod.ext (funext fun b => ?_) (funext fun a => funext fun b => ?_) <;>
  · unfold kostantTransportOp4
    simp only [Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Fin.sum_univ_four]
    ring

lemma kostantTransportOp4_bounds {g : Sym2Field4} {x v : Vec4} {M_c V_max : ℝ}
    (hMc : kostantCoeffBound4 g x ≤ M_c) (hV_nn : 0 ≤ V_max)
    (hv : ∀ u : Fin 4, |v u| ≤ V_max) (J : KillJet4) :
    (∀ b : Fin 4,
      |(kostantTransportOp4 g x v J).1 b| ≤
        20 * V_max * M_c * Real.sqrt (killJetSq4 J)) ∧
    (∀ a b : Fin 4,
      |(kostantTransportOp4 g x v J).2 a b| ≤
        48 * V_max * M_c * Real.sqrt (killJetSq4 J)) ∧
    |(∑ b : Fin 4, 2 * (J.1 b * (kostantTransportOp4 g x v J).1 b)) +
      (∑ a : Fin 4, ∑ b : Fin 4, 2 * (J.2 a b * (kostantTransportOp4 g x v J).2 a b))| ≤
        (2000 * V_max * M_c) * killJetSq4 J := by
  have hMc_ge1 : 1 ≤ M_c := (one_le_kostantCoeffBound4 g x).trans hMc
  have hMc_nn : 0 ≤ M_c := by linarith only [hMc_ge1]
  let S_J : ℝ := Real.sqrt (killJetSq4 J)
  have hSJ_nn : 0 ≤ S_J := Real.sqrt_nonneg _
  have hSJ_sq : S_J ^ 2 = killJetSq4 J := Real.sq_sqrt (killJetSq4_nonneg J)
  have hξ_le : ∀ b : Fin 4, |J.1 b| ≤ S_J := fun b => by
    rw [← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_le_sqrt ?_
    have h1 : (J.1 b) ^ 2 ≤ ∑ b' : Fin 4, (J.1 b') ^ 2 :=
      Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ b)
    have h2 : 0 ≤ ∑ a' : Fin 4, ∑ b' : Fin 4, (J.2 a' b') ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    unfold killJetSq4; linarith only [h1, h2]
  have hF_le : ∀ a b : Fin 4, |J.2 a b| ≤ S_J := fun a b => by
    rw [← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_le_sqrt ?_
    have h1 : (J.2 a b) ^ 2 ≤ ∑ a' : Fin 4, ∑ b' : Fin 4, (J.2 a' b') ^ 2 :=
      (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ b)).trans
        (Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (Finset.mem_univ a))
    have h2 : 0 ≤ ∑ b' : Fin 4, (J.1 b') ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    unfold killJetSq4; linarith only [h1, h2]
  have hΓ_le : ∀ τ u a : Fin 4, |christoffel4 g x τ u a| ≤ M_c := fun τ u a => by
    have h1 : |christoffel4 g x τ u a| ≤
        ∑ τ' : Fin 4, ∑ u' : Fin 4, ∑ a' : Fin 4, |christoffel4 g x τ' u' a'| :=
      (Finset.single_le_sum (f := fun a' : Fin 4 => |christoffel4 g x τ u a'|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ a)).trans
        ((Finset.single_le_sum (f := fun u' : Fin 4 => ∑ a' : Fin 4, |christoffel4 g x τ u' a'|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ u)).trans
          (Finset.single_le_sum
            (f := fun τ' : Fin 4 => ∑ u' : Fin 4, ∑ a' : Fin 4, |christoffel4 g x τ' u' a'|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
            (Finset.mem_univ τ)))
    have h2 : 0 ≤ ∑ b' : Fin 4, ∑ a' : Fin 4, ∑ u' : Fin 4, ∑ p' : Fin 4,
        |∑ s : Fin 4, riemannLow4 g x b' a' u' s * (g x)⁻¹ s p'| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    unfold kostantCoeffBound4 at hMc
    linarith only [h1, h2, hMc]
  have hR_le : ∀ b a u p : Fin 4,
      |∑ s : Fin 4, riemannLow4 g x b a u s * (g x)⁻¹ s p| ≤ M_c := fun b a u p => by
    have h1 : |∑ s : Fin 4, riemannLow4 g x b a u s * (g x)⁻¹ s p| ≤
        ∑ b' : Fin 4, ∑ a' : Fin 4, ∑ u' : Fin 4, ∑ p' : Fin 4,
          |∑ s : Fin 4, riemannLow4 g x b' a' u' s * (g x)⁻¹ s p'| :=
      (Finset.single_le_sum
        (f := fun p' : Fin 4 => |∑ s : Fin 4, riemannLow4 g x b a u s * (g x)⁻¹ s p'|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ p)).trans
        ((Finset.single_le_sum
          (f := fun u' : Fin 4 => ∑ p' : Fin 4,
            |∑ s : Fin 4, riemannLow4 g x b a u' s * (g x)⁻¹ s p'|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ u)).trans
          ((Finset.single_le_sum
            (f := fun a' : Fin 4 => ∑ u' : Fin 4, ∑ p' : Fin 4,
              |∑ s : Fin 4, riemannLow4 g x b a' u' s * (g x)⁻¹ s p'|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
            (Finset.mem_univ a)).trans
            (Finset.single_le_sum
              (f := fun b' : Fin 4 => ∑ a' : Fin 4, ∑ u' : Fin 4, ∑ p' : Fin 4,
                |∑ s : Fin 4, riemannLow4 g x b' a' u' s * (g x)⁻¹ s p'|)
              (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
                Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ b))))
    have h2 : 0 ≤ ∑ τ' : Fin 4, ∑ u' : Fin 4, ∑ a' : Fin 4, |christoffel4 g x τ' u' a'| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => abs_nonneg _
    unfold kostantCoeffBound4 at hMc
    linarith only [h1, h2, hMc]
  have hb1 : ∀ b : Fin 4,
      |(kostantTransportOp4 g x v J).1 b| ≤ 20 * V_max * M_c * S_J := by
    intro b
    dsimp only [kostantTransportOp4]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hu_bd : ∀ u : Fin 4,
        |v u * (J.2 u b + ∑ τ : Fin 4, christoffel4 g x τ u b * J.1 τ)| ≤
          5 * V_max * M_c * S_J := by
      intro u
      rw [abs_mul]
      have h_in : |J.2 u b + ∑ τ : Fin 4, christoffel4 g x τ u b * J.1 τ| ≤ 5 * M_c * S_J := by
        refine (abs_add_le _ _).trans ?_
        have hF1 : |J.2 u b| ≤ M_c * S_J :=
          (hF_le u b).trans (by nlinarith only [hMc_ge1, hSJ_nn])
        have hsum_τ : |∑ τ : Fin 4, christoffel4 g x τ u b * J.1 τ| ≤ 4 * M_c * S_J := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          have hτ : ∀ τ : Fin 4, |christoffel4 g x τ u b * J.1 τ| ≤ M_c * S_J := fun τ => by
            rw [abs_mul]
            exact mul_le_mul (hΓ_le τ u b) (hξ_le τ) (abs_nonneg _) hMc_nn
          have hs := Finset.sum_le_sum (s := univ) fun τ _ => hτ τ
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_ofNat] at hs
          linarith only [hs]
        linarith only [hF1, hsum_τ]
      calc |v u| * |J.2 u b + ∑ τ : Fin 4, christoffel4 g x τ u b * J.1 τ|
          ≤ V_max * (5 * M_c * S_J) :=
            mul_le_mul (hv u) h_in (abs_nonneg _) hV_nn
        _ = 5 * V_max * M_c * S_J := by ring
    have hs := Finset.sum_le_sum (s := univ) fun u _ => hu_bd u
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat] at hs
    linarith only [hs]
  have hb2 : ∀ a b : Fin 4,
      |(kostantTransportOp4 g x v J).2 a b| ≤ 48 * V_max * M_c * S_J := by
    intro a b
    dsimp only [kostantTransportOp4]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hu_bd : ∀ u : Fin 4,
        |v u * ((∑ τ : Fin 4, (christoffel4 g x τ u a * J.2 τ b +
                               christoffel4 g x τ u b * J.2 a τ)) +
                (∑ p : Fin 4, (∑ s : Fin 4, riemannLow4 g x b a u s * (g x)⁻¹ s p) * J.1 p))| ≤
          12 * V_max * M_c * S_J := by
      intro u
      rw [abs_mul]
      have h_in :
          |(∑ τ : Fin 4, (christoffel4 g x τ u a * J.2 τ b +
                          christoffel4 g x τ u b * J.2 a τ)) +
           (∑ p : Fin 4, (∑ s : Fin 4, riemannLow4 g x b a u s * (g x)⁻¹ s p) * J.1 p)| ≤
            12 * M_c * S_J := by
        refine (abs_add_le _ _).trans ?_
        have hs1 : |∑ τ : Fin 4, (christoffel4 g x τ u a * J.2 τ b +
                                  christoffel4 g x τ u b * J.2 a τ)| ≤ 8 * M_c * S_J := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          have hτ : ∀ τ : Fin 4,
              |christoffel4 g x τ u a * J.2 τ b + christoffel4 g x τ u b * J.2 a τ| ≤
                2 * M_c * S_J := fun τ => by
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_mul]
            have h_1 := mul_le_mul (hΓ_le τ u a) (hF_le τ b) (abs_nonneg _) hMc_nn
            have h_2 := mul_le_mul (hΓ_le τ u b) (hF_le a τ) (abs_nonneg _) hMc_nn
            linarith only [h_1, h_2]
          have hs := Finset.sum_le_sum (s := univ) fun τ _ => hτ τ
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_ofNat] at hs
          linarith only [hs]
        have hs2 : |∑ p : Fin 4,
            (∑ s : Fin 4, riemannLow4 g x b a u s * (g x)⁻¹ s p) * J.1 p| ≤ 4 * M_c * S_J := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          have hp : ∀ p : Fin 4,
              |(∑ s : Fin 4, riemannLow4 g x b a u s * (g x)⁻¹ s p) * J.1 p| ≤ M_c * S_J :=
            fun p => by
              rw [abs_mul]
              exact mul_le_mul (hR_le b a u p) (hξ_le p) (abs_nonneg _) hMc_nn
          have hs := Finset.sum_le_sum (s := univ) fun p _ => hp p
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_ofNat] at hs
          linarith only [hs]
        linarith only [hs1, hs2]
      exact (mul_le_mul (hv u) h_in (abs_nonneg _) hV_nn).trans_eq (by ring)
    have hs := Finset.sum_le_sum (s := univ) fun u _ => hu_bd u
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat] at hs
    linarith only [hs]
  refine ⟨hb1, hb2, ?_⟩
  refine (abs_add_le _ _).trans ?_
  have hsum1 : |∑ b : Fin 4, 2 * (J.1 b * (kostantTransportOp4 g x v J).1 b)| ≤
      160 * V_max * M_c * killJetSq4 J := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hb : ∀ b : Fin 4,
        |2 * (J.1 b * (kostantTransportOp4 g x v J).1 b)| ≤
          40 * V_max * M_c * killJetSq4 J := fun b => by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hm := mul_le_mul (hξ_le b) (hb1 b) (abs_nonneg _) hSJ_nn
      calc 2 * (|J.1 b| * |(kostantTransportOp4 g x v J).1 b|)
          ≤ 2 * (S_J * (20 * V_max * M_c * S_J)) := by linarith only [hm]
        _ = 40 * V_max * M_c * S_J ^ 2 := by ring
        _ = 40 * V_max * M_c * killJetSq4 J := by rw [hSJ_sq]
    have hs := Finset.sum_le_sum (s := univ) fun b _ => hb b
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat] at hs
    linarith only [hs]
  have hsum2 : |∑ a : Fin 4, ∑ b : Fin 4, 2 * (J.2 a b * (kostantTransportOp4 g x v J).2 a b)| ≤
      1536 * V_max * M_c * killJetSq4 J := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have ha : ∀ a : Fin 4,
        |∑ b : Fin 4, 2 * (J.2 a b * (kostantTransportOp4 g x v J).2 a b)| ≤
          384 * V_max * M_c * killJetSq4 J := fun a => by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hb : ∀ b : Fin 4,
          |2 * (J.2 a b * (kostantTransportOp4 g x v J).2 a b)| ≤
            96 * V_max * M_c * killJetSq4 J := fun b => by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hm := mul_le_mul (hF_le a b) (hb2 a b) (abs_nonneg _) hSJ_nn
        calc 2 * (|J.2 a b| * |(kostantTransportOp4 g x v J).2 a b|)
            ≤ 2 * (S_J * (48 * V_max * M_c * S_J)) := by linarith only [hm]
          _ = 96 * V_max * M_c * S_J ^ 2 := by ring
          _ = 96 * V_max * M_c * killJetSq4 J := by rw [hSJ_sq]
      have hs := Finset.sum_le_sum (s := univ) fun b _ => hb b
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat] at hs
      linarith only [hs]
    have hs := Finset.sum_le_sum (s := univ) fun a _ => ha a
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat] at hs
    linarith only [hs]
  have hVMJ_nn : 0 ≤ V_max * M_c * killJetSq4 J :=
    mul_nonneg (mul_nonneg hV_nn hMc_nn) (killJetSq4_nonneg J)
  linarith only [hsum1, hsum2, hVMJ_nn]

/-- **1D Kostant Transport Gronwall Estimate on `uIcc t₀ t₁`** (handling both `t₀ ≤ t₁` and
`t₁ ≤ t₀`): for any curve `γ` and `20`-component jet curve `J` solving
`J'(t) = kostantTransportOp4 g (γ t) (γ' t) (J t)` on `uIcc t₀ t₁` with coefficient bound `M_c`
and velocity bound `V_max`, `killJetSq4 (J t₁) ≤ exp(2000 * V_max * M_c * |t₁ - t₀|) *
killJetSq4 (J t₀)`. -/
lemma kostant_ode_gronwall_uIcc {g : Sym2Field4} {γ γ' : ℝ → Vec4} {J : ℝ → KillJet4}
    {t₀ t₁ M_c V_max : ℝ}
    (hMc : ∀ t ∈ uIcc t₀ t₁, kostantCoeffBound4 g (γ t) ≤ M_c)
    (hV_nn : 0 ≤ V_max)
    (hV : ∀ t ∈ uIcc t₀ t₁, ∀ u : Fin 4, |γ' t u| ≤ V_max)
    (hJ1 : ∀ t ∈ uIcc t₀ t₁, ∀ b : Fin 4,
      HasDerivAt (fun s => (J s).1 b)
        ((kostantTransportOp4 g (γ t) (γ' t) (J t)).1 b) t)
    (hJ2 : ∀ t ∈ uIcc t₀ t₁, ∀ a b : Fin 4,
      HasDerivAt (fun s => (J s).2 a b)
        ((kostantTransportOp4 g (γ t) (γ' t) (J t)).2 a b) t) :
    killJetSq4 (J t₁) ≤ Real.exp ((2000 * V_max * M_c) * |t₁ - t₀|) * killJetSq4 (J t₀) := by
  let e : ℝ → ℝ := fun t => killJetSq4 (J t)
  let de : ℝ → ℝ := fun t =>
    (∑ b : Fin 4, 2 * ((J t).1 b * (kostantTransportOp4 g (γ t) (γ' t) (J t)).1 b)) +
    (∑ a : Fin 4, ∑ b : Fin 4,
      2 * ((J t).2 a b * (kostantTransportOp4 g (γ t) (γ' t) (J t)).2 a b))
  have he_hd : ∀ t ∈ uIcc t₀ t₁, HasDerivAt e (de t) t := by
    intro t ht
    dsimp only [e, killJetSq4, de]
    refine (HasDerivAt.fun_sum fun b _ => ?_).add
      (HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ => ?_)
    · have hm : HasDerivAt (fun s => (J s).1 b * (J s).1 b)
          (2 * ((J t).1 b * (kostantTransportOp4 g (γ t) (γ' t) (J t)).1 b)) t :=
        ((hJ1 t ht b).fun_mul (hJ1 t ht b)).congr_deriv (by ring)
      simpa only [← sq] using hm
    · have hm : HasDerivAt (fun s => (J s).2 a b * (J s).2 a b)
          (2 * ((J t).2 a b * (kostantTransportOp4 g (γ t) (γ' t) (J t)).2 a b)) t :=
        ((hJ2 t ht a b).fun_mul (hJ2 t ht a b)).congr_deriv (by ring)
      simpa only [← sq] using hm
  refine gronwall_le_exp_of_hasDerivAt_uIcc (fun t _ => killJetSq4_nonneg (J t)) he_hd ?_
  intro t ht
  exact (kostantTransportOp4_bounds (hMc t ht) hV_nn (hV t ht) (J t)).2.2

private lemma linear_chart_normal_ray
    (q₀ : Vec3) (L : Matrix (Fin 3) (Fin 3) ℝ) (x_p : Vec3)
    {ν : Vec3} (hν_norm : euclidNorm3 ν = 1) :
    let φ_L := fun x => q₀ + L.mulVec x
    let γ := fun t : ℝ => spacetimePoint4 0 (φ_L (x_p + t • ν))
    let M_L1 := 1 + ∑ i : Fin 3, ∑ j : Fin 3, |L i j|
    let v_L : Vec4 := Fin.cases 0 (fun i => (L.mulVec ν) i)
    (∀ t : ℝ, ∀ μ : Fin 4, HasDerivAt (fun s => γ s μ) (v_L μ) t) ∧
    ∀ u : Fin 4, |v_L u| ≤ M_L1 := by
  intro φ_L γ M_L1 v_L
  have hγ_hd : ∀ t : ℝ, ∀ μ : Fin 4, HasDerivAt (fun s => γ s μ) (v_L μ) t := by
    intro t μ
    refine Fin.cases ?_ ?_ μ
    · simpa [γ, v_L, spacetimePoint4] using hasDerivAt_const t (0 : ℝ)
    · intro i
      have hlin : (fun s : ℝ => (φ_L (x_p + s • ν)) i) =
          fun s : ℝ => (q₀ i + (L.mulVec x_p) i) + s * (L.mulVec ν) i := by
        funext s; simp [φ_L, Matrix.mulVec_add, Matrix.mulVec_smul, add_assoc]
      change HasDerivAt (fun s : ℝ => (φ_L (x_p + s • ν)) i) ((L.mulVec ν) i) t
      rw [hlin]
      simpa using ((hasDerivAt_id' t).mul_const ((L.mulVec ν) i)).const_add (q₀ i + (L.mulVec x_p) i)
  have hM : 0 ≤ M_L1 :=
    add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hv (u : Fin 4) : |v_L u| ≤ M_L1 := by
    refine Fin.cases (by simpa [v_L] using hM) (fun i => ?_) u
    have hν (j) : |ν j| ≤ 1 := by
      simpa [Real.norm_eq_abs, hν_norm] using
        (norm_le_pi_norm ν j).trans (norm_pi_le_euclidNorm3 ν)
    have hsum : (∑ i : Fin 3, ∑ j : Fin 3, |L i j|) ≤ M_L1 :=
      le_add_of_nonneg_left zero_le_one
    exact (abs_mulVec3_le_of_entry_sum hsum zero_le_one hν i).trans (mul_one _).le
  exact ⟨hγ_hd, hv⟩

/-- Propagate the difference of two Killing jets in either direction along
a unit normal in a linear chart, as long as both fields are defined. -/
private lemma jet_difference_along_normal
    {g : Sym2Field4} {U V : Set Vec3} {X Y : VecField4}
    (hgU : IsSmoothLorentzianMetric4 g (stationaryCylinder4 U))
    (hX : IsKillingField4 X g (stationaryCylinder4 U))
    (hgV : IsSmoothLorentzianMetric4 g (stationaryCylinder4 V))
    (hY : IsKillingField4 Y g (stationaryCylinder4 V))
    (q₀ : Vec3) (L : Matrix (Fin 3) (Fin 3) ℝ) (x_p : Vec3)
    {ν : Vec3} (hν_norm : euclidNorm3 ν = 1)
    {t₀ t₁ M_c : ℝ} :
    let φ_L := fun x => q₀ + L.mulVec x
    let γ := fun t : ℝ => spacetimePoint4 0 (φ_L (x_p + t • ν))
    let J := fun t => killingJet4 g X (γ t) - killingJet4 g Y (γ t)
    let M_L1 := 1 + ∑ i : Fin 3, ∑ j : Fin 3, |L i j|
    (∀ t ∈ uIcc t₀ t₁, φ_L (x_p + t • ν) ∈ U ∧ φ_L (x_p + t • ν) ∈ V ∧
      kostantCoeffBound4 g (γ t) ≤ M_c) →
    killJetSq4 (J t₁) ≤ Real.exp ((2000 * M_L1 * M_c) * |t₁ - t₀|) * killJetSq4 (J t₀) := by
  intro φ_L γ J M_L1 hseg
  let v_L : Vec4 := Fin.cases 0 (fun i => (L.mulVec ν) i)
  have hM : 0 ≤ M_L1 :=
    add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
  obtain ⟨hγ_hd, hv⟩ := linear_chart_normal_ray q₀ L x_p hν_norm
  have hdX := fun t ht => killingJet4_hasDerivAt_curve hgU hX
    (γ := γ) (v := v_L) (t := t) ((mem_stationaryCylinder4_spacetimePoint4 _ 0 _).mpr (hseg t ht).1) (hγ_hd t)
  have hdY := fun t ht => killingJet4_hasDerivAt_curve hgV hY
    (γ := γ) (v := v_L) (t := t) ((mem_stationaryCylinder4_spacetimePoint4 _ 0 _).mpr (hseg t ht).2.1) (hγ_hd t)
  refine kostant_ode_gronwall_uIcc (g := g) (γ := γ) (γ' := fun _ => v_L) (J := J)
    (fun t ht => (hseg t ht).2.2) hM (fun _ _ => hv) ?_ ?_
  · intro t ht b
    dsimp only [J]
    rw [kostantTransportOp4_sub]
    exact ((hdX t ht).1 b).sub ((hdY t ht).1 b)
  · intro t ht a b
    dsimp only [J]
    rw [kostantTransportOp4_sub]
    exact ((hdX t ht).2 a b).sub ((hdY t ht).2 a b)

/-- Predicate that a subset `C ⊆ ℝ³` is a `1`-dimensional line `ℝ · e` (`e ≠ 0`). -/
def IsLineCone3 (C : Set Vec3) : Prop :=
  ∃ e : Vec3, e ≠ 0 ∧ C = {w : Vec3 | ∃ t : ℝ, w = t • e}

lemma isLineCone3_linearChart_iff
    {H : Set Vec3} {q₀ : Vec3} {L : Matrix (Fin 3) (Fin 3) ℝ} (hL : IsUnit L.det)
    (x_p : Vec3) :
    IsLineCone3 (extNormalCone3 H (q₀ + L.mulVec x_p)) ↔
      IsLineCone3 (extNormalCone3 {x : Vec3 | q₀ + L.mulVec x ∈ H} x_p) := by
  have hmul_inv : L⁻¹ * L = 1 := Matrix.nonsing_inv_mul L hL
  have hinv_mul : L * L⁻¹ = 1 := Matrix.mul_nonsing_inv L hL
  have hLt_inv : L.transpose * (L⁻¹).transpose = 1 := by
    rw [← Matrix.transpose_mul, hmul_inv, Matrix.transpose_one]
  have hLinvt_L : (L⁻¹).transpose * L.transpose = 1 := by
    rw [← Matrix.transpose_mul, hinv_mul, Matrix.transpose_one]
  constructor
  · rintro ⟨e, he_ne, hC⟩
    refine ⟨L.transpose.mulVec e, ?_, ?_⟩
    · intro h0
      apply he_ne
      have := congr_arg (L⁻¹).transpose.mulVec h0
      rwa [Matrix.mulVec_mulVec, hLinvt_L, Matrix.one_mulVec, Matrix.mulVec_zero] at this
    · ext β
      constructor
      · intro hβ
        have hα : (L⁻¹).transpose.mulVec β ∈ extNormalCone3 H (q₀ + L.mulVec x_p) := by
          rw [mem_extNormalCone3_linearChart_iff hL, Matrix.mulVec_mulVec, hLt_inv,
            Matrix.one_mulVec]
          exact hβ
        rw [hC] at hα
        rcases hα with ⟨t, ht⟩
        refine ⟨t, ?_⟩
        have := congr_arg L.transpose.mulVec ht
        rwa [Matrix.mulVec_mulVec, hLt_inv, Matrix.one_mulVec, Matrix.mulVec_smul] at this
      · rintro ⟨t, rfl⟩
        have heC : e ∈ extNormalCone3 H (q₀ + L.mulVec x_p) := by
          rw [hC]; exact ⟨1, (one_smul ℝ e).symm⟩
        have hLe : L.transpose.mulVec e ∈
            extNormalCone3 {x : Vec3 | q₀ + L.mulVec x ∈ H} x_p :=
          (mem_extNormalCone3_linearChart_iff hL).mp heC
        have hneC : -e ∈ extNormalCone3 H (q₀ + L.mulVec x_p) := by
          rw [hC]; exact ⟨-1, by simp⟩
        have hLne : L.transpose.mulVec (-e) ∈
            extNormalCone3 {x : Vec3 | q₀ + L.mulVec x ∈ H} x_p :=
          (mem_extNormalCone3_linearChart_iff hL).mp hneC
        rcases le_total 0 t with ht | ht
        · exact extNormalCone3_smul hLe ht
        · have h1 := extNormalCone3_smul hLne (neg_nonneg.mpr ht)
          rwa [Matrix.mulVec_neg, smul_neg, neg_smul, neg_neg] at h1
  · rintro ⟨e', he'_ne, hC'⟩
    refine ⟨(L⁻¹).transpose.mulVec e', ?_, ?_⟩
    · intro h0
      apply he'_ne
      have := congr_arg L.transpose.mulVec h0
      rwa [Matrix.mulVec_mulVec, hLt_inv, Matrix.one_mulVec, Matrix.mulVec_zero] at this
    · ext α
      constructor
      · intro hα
        have hβ := (mem_extNormalCone3_linearChart_iff hL).mp hα
        rw [hC'] at hβ
        rcases hβ with ⟨t, ht⟩
        refine ⟨t, ?_⟩
        have := congr_arg (L⁻¹).transpose.mulVec ht
        rwa [Matrix.mulVec_mulVec, hLinvt_L, Matrix.one_mulVec, Matrix.mulVec_smul] at this
      · rintro ⟨t, rfl⟩
        rw [mem_extNormalCone3_linearChart_iff hL, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
          hLt_inv, Matrix.one_mulVec, hC']
        exact ⟨t, rfl⟩

lemma non_antipodal_unit_segment_pos_norm3
    {ν₁ ν₂ : Vec3} (h₁ : euclidSqFin 3 ν₁ = 1) (h₂ : euclidSqFin 3 ν₂ = 1)
    (hne : ν₁ + ν₂ ≠ 0) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < euclidNorm3 ((1 - t) • ν₁ + t • ν₂) ∧
      euclidNorm3 ((1 - t) • ν₁ + t • ν₂) ≤ 1 := by
  let w : Vec3 := (1 - t) • ν₁ + t • ν₂
  have hn₁ : euclidNorm3 ν₁ = 1 := by rw [euclidNorm3_eq_sqrt, h₁, Real.sqrt_one]
  have hn₂ : euclidNorm3 ν₂ = 1 := by rw [euclidNorm3_eq_sqrt, h₂, Real.sqrt_one]
  have hle : euclidNorm3 w ≤ 1 := by
    calc euclidNorm3 ((1 - t) • ν₁ + t • ν₂)
        ≤ euclidNorm3 ((1 - t) • ν₁) + euclidNorm3 (t • ν₂) := euclidNorm3_add_le _ _
      _ = (1 - t) * 1 + t * 1 := by
          rw [euclidNorm3_smul, euclidNorm3_smul, abs_of_nonneg (sub_nonneg.mpr ht.2),
            abs_of_nonneg ht.1, hn₁, hn₂]
      _ = 1 := by ring
  refine ⟨lt_of_le_of_ne (euclidNorm3_nonneg w) fun h0 => ?_, hle⟩
  have hw0 : w = 0 := (euclidNorm3_eq_zero_iff w).mp h0.symm
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simp [w] at hw0; rw [hw0, (euclidNorm3_eq_zero_iff 0).mpr rfl] at hn₁; norm_num at hn₁
  · rcases eq_or_lt_of_le ht.2 with rfl | ht_lt1
    · simp [w] at hw0; rw [hw0, (euclidNorm3_eq_zero_iff 0).mpr rfl] at hn₂; norm_num at hn₂
    · have hrel : t • ν₂ = -((1 - t) • ν₁) := eq_neg_of_add_eq_zero_right hw0
      have hnorm_eq := congr_arg euclidNorm3 hrel
      rw [euclidNorm3_smul, euclidNorm3_neg, euclidNorm3_smul,
        abs_of_pos ht_pos, abs_of_pos (sub_pos.mpr ht_lt1), hn₁, hn₂, mul_one, mul_one] at hnorm_eq
      have ht_half : t = 1 / 2 := by linarith only [hnorm_eq]
      rw [ht_half] at hrel
      have hsum0 : ν₁ + ν₂ = 0 := by
        ext i
        have hi := congr_fun hrel i
        simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul] at hi
        simp only [Pi.add_apply, Pi.zero_apply]
        linarith only [hi]
      exact hne hsum0

lemma exists_third_unit_normal_of_not_isLineCone3
    {C : Set Vec3}
    (hsmul : ∀ {α : Vec3}, α ∈ C → ∀ {t : ℝ}, 0 ≤ t → t • α ∈ C)
    {ν₁ : Vec3} (hν₁_C : ν₁ ∈ C) (hnν₁_C : -ν₁ ∈ C) (hν₁_sq : euclidSqFin 3 ν₁ = 1)
    (hnot_line : ¬ IsLineCone3 C) :
    ∃ ν₃ ∈ C, euclidSqFin 3 ν₃ = 1 ∧ ν₁ + ν₃ ≠ 0 ∧ (-ν₁) + ν₃ ≠ 0 := by
  have hν₁_ne : ν₁ ≠ 0 := by
    intro h0; rw [h0] at hν₁_sq; unfold euclidSqFin at hν₁_sq; simp at hν₁_sq
  have hline_sub : {w : Vec3 | ∃ t : ℝ, w = t • ν₁} ⊆ C := by
    rintro _ ⟨t, rfl⟩
    rcases le_total 0 t with ht | ht
    · exact hsmul hν₁_C ht
    · have := hsmul hnν₁_C (neg_nonneg.mpr ht)
      rwa [smul_neg, neg_smul, neg_neg] at this
  have hnot_sub : ¬ C ⊆ {w : Vec3 | ∃ t : ℝ, w = t • ν₁} := fun hsub =>
    hnot_line ⟨ν₁, hν₁_ne, Subset.antisymm hsub hline_sub⟩
  obtain ⟨w₀, hw₀_C, hw₀_not⟩ := Set.not_subset.mp hnot_sub
  have hw₀_ne : w₀ ≠ 0 := fun h0 => hw₀_not ⟨0, by simp [h0]⟩
  have hnorm_pos : 0 < euclidNorm3 w₀ :=
    lt_of_le_of_ne (euclidNorm3_nonneg w₀) fun h0 =>
      hw₀_ne ((euclidNorm3_eq_zero_iff w₀).mp h0.symm)
  let ν₃ : Vec3 := (euclidNorm3 w₀)⁻¹ • w₀
  have hν₃_C : ν₃ ∈ C := hsmul hw₀_C (inv_nonneg.mpr hnorm_pos.le)
  have hν₃_sq : euclidSqFin 3 ν₃ = 1 := by
    dsimp [ν₃]; rw [euclidSq3_smul, ← sq_euclidNorm3']; field_simp [ne_of_gt hnorm_pos]
  refine ⟨ν₃, hν₃_C, hν₃_sq, ?_, ?_⟩
  · intro hsum0
    have heq : ν₃ = -ν₁ := eq_neg_of_add_eq_zero_right hsum0
    apply hw₀_not
    refine ⟨-euclidNorm3 w₀, ?_⟩
    have := congr_arg ((euclidNorm3 w₀) • ·) heq
    dsimp [ν₃] at this
    rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hnorm_pos), one_smul, smul_neg, ← neg_smul] at this
    exact this
  · intro hsum0
    have heq : ν₃ = ν₁ := by
      ext i; have hi := congr_fun hsum0 i; simp at hi; linarith only [hi]
    apply hw₀_not
    refine ⟨euclidNorm3 w₀, ?_⟩
    have := congr_arg ((euclidNorm3 w₀) • ·) heq
    dsimp [ν₃] at this
    rwa [smul_smul, mul_inv_cancel₀ (ne_of_gt hnorm_pos), one_smul] at this

/-- Nearest-point projection onto a nonempty closed set `A ⊆ ℝ³` from `x ∉ A` yields a frontier
point `p ∈ frontier A`, a positive distance `d = |x - p| > 0`, and a unit exterior normal
`ν = d⁻¹ • (x - p) ∈ extNormalCone3 A p` with `x = p + d • ν`. -/
lemma frontier_and_unit_normal_of_nearest_proj3
    {A : Set Vec3} (hA_closed : IsClosed A) {a₀ : Vec3} (ha₀ : a₀ ∈ A)
    {x : Vec3} (hx : x ∉ A) :
    ∃ (p ν : Vec3) (d : ℝ),
      p ∈ A ∧ p ∈ frontier A ∧
      0 < d ∧ d ≤ euclidNorm3 (x - a₀) ∧
      (∀ y ∈ A, d ≤ euclidNorm3 (y - x)) ∧
      euclidSqFin 3 ν = 1 ∧
      ν ∈ extNormalCone3 A p ∧
      x = p + d • ν := by
  obtain ⟨⟨p, hpA, hp_dist⟩, hle_all, _⟩ := exists_euclid_nearest_of_isClosed hA_closed ha₀ x
  let d : ℝ := euclidNorm3 (x - p)
  have hd_eq : d = euclidDistSet3 A x := by
    dsimp [d]; rw [euclidNorm3_sub_comm x p, hp_dist]
  have hd_pos : 0 < d := by
    refine lt_of_le_of_ne (euclidNorm3_nonneg (x - p)) fun h0 => hx ?_
    have hxp0 : x - p = 0 := (euclidNorm3_eq_zero_iff _).mp h0.symm
    rwa [sub_eq_zero.mp hxp0]
  have hd_le_a₀ : d ≤ euclidNorm3 (x - a₀) := by
    rw [hd_eq, euclidNorm3_sub_comm x a₀]; exact hle_all a₀ ha₀
  have hd_le_all : ∀ y ∈ A, d ≤ euclidNorm3 (y - x) := by
    intro y hy; rw [hd_eq]; exact hle_all y hy
  let ν : Vec3 := d⁻¹ • (x - p)
  have hν_sq : euclidSqFin 3 ν = 1 := by
    dsimp [ν]; rw [euclidSq3_smul, ← sq_euclidNorm3']
    have hd_def : euclidNorm3 (x - p) = d := rfl
    rw [hd_def]; field_simp [ne_of_gt hd_pos]
  have hx_eq : x = p + d • ν := by
    dsimp [ν]; rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hd_pos), one_smul]; abel
  have hν_cone : ν ∈ extNormalCone3 A p := by
    refine ⟨1, 1 / (2 * d), zero_lt_one, by positivity, fun y ⟨hyA, _⟩ => ?_⟩
    have hsq_le : d ^ 2 ≤ euclidSqFin 3 (y - x) := by
      rw [← sq_euclidNorm3']
      exact sq_le_sq' (by linarith only [hd_pos, euclidNorm3_nonneg (y - x)]) (hd_le_all y hyA)
    have hexp : euclidSqFin 3 (y - x) =
        euclidSqFin 3 (y - p) - 2 * d * euclidDot3 ν (y - p) + d ^ 2 := by
      have hrew : y - x = (y - p) - d • ν := by rw [hx_eq]; abel
      rw [hrew]
      unfold euclidSqFin euclidDot3
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
      have h1 := hν_sq
      unfold euclidSqFin at h1
      simp only [Fin.sum_univ_three] at h1
      nlinarith only [h1]
    rw [hexp] at hsq_le
    have h1 : 2 * d * euclidDot3 ν (y - p) ≤ euclidSqFin 3 (y - p) := by linarith only [hsq_le]
    rw [one_div_mul_eq_div, le_div_iff₀ (by positivity : 0 < 2 * d)]
    linarith only [h1]
  have hp_fr : p ∈ frontier A := by
    rw [frontier_eq_closure_inter_closure, hA_closed.closure_eq]
    refine ⟨hpA, _root_.mem_closure_iff.mpr fun U hU hpU => ?_⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU p hpU
    let t : ℝ := min (d / 2) (ε / 4)
    have ht_pos : 0 < t := lt_min (half_pos hd_pos) (by positivity)
    have ht_lt_d : t < d := (min_le_left _ _).trans_lt (half_lt_self hd_pos)
    let z : Vec3 := p + t • ν
    have hz_U : z ∈ U := by
      apply hball
      rw [mem_ball, dist_eq_norm]
      have hdiff : z - p = t • ν := by dsimp [z]; abel
      have hnorm_le := norm_pi_le_euclidNorm3 (z - p)
      have hnorm_rhs : euclidNorm3 (z - p) = t := by
        rw [hdiff, euclidNorm3_smul, abs_of_pos ht_pos, euclidNorm3_eq_sqrt, hν_sq,
          Real.sqrt_one, mul_one]
      rw [hnorm_rhs] at hnorm_le
      have ht_le : t ≤ ε / 4 := min_le_right _ _
      linarith only [hnorm_le, ht_le, hε]
    have hz_notA : z ∉ A := by
      intro hzA
      have hd_le_z := hd_le_all z hzA
      have hzx : z - x = (t - d) • ν := by rw [hx_eq]; dsimp [z]; ext i; simp; ring
      rw [hzx, euclidNorm3_smul, euclidNorm3_eq_sqrt, hν_sq, Real.sqrt_one, mul_one,
        abs_of_neg (sub_neg.mpr ht_lt_d)] at hd_le_z
      linarith only [hd_le_z, ht_pos]
    exact ⟨z, hz_U, hz_notA⟩
  exact ⟨p, ν, d, hpA, hp_fr, hd_pos, hd_le_a₀, hd_le_all, hν_sq, hν_cone, hx_eq⟩

/-- Sequential compactness of the unit sphere `{ν : Vec3 | euclidSqFin 3 ν = 1}`. -/
lemma exists_subseq_unit_vec3 {ν_seq : ℕ → Vec3}
    (hunit : ∀ k : ℕ, euclidSqFin 3 (ν_seq k) = 1) :
    ∃ (ν : Vec3) (φ : ℕ → ℕ),
      StrictMono φ ∧ euclidSqFin 3 ν = 1 ∧ Tendsto (ν_seq ∘ φ) atTop (𝓝 ν) := by
  let S_sph : Set Vec3 := {w : Vec3 | euclidSqFin 3 (w - 0) = 1}
  have hS_closed : IsClosed S_sph :=
    isClosed_eq (contDiff_euclidSqFin_sub 3 0).continuous continuous_const
  have hS_sub : S_sph ⊆ euclidClosedBall3 0 1 := fun w hw => by
    refine ⟨zero_le_one, ?_⟩
    have hw1 : euclidSqFin 3 (w - 0) = 1 := hw
    linarith only [hw1]
  have hS_cpt : IsCompact S_sph := (isCompact_euclidClosedBall3 0 1).of_isClosed_subset hS_closed hS_sub
  obtain ⟨ν, hν_S, φ, hφ_mono, hφ_lim⟩ := hS_cpt.tendsto_subseq fun k => by
    show euclidSqFin 3 (ν_seq k - 0) = 1
    simpa only [sub_zero] using hunit k
  have hν1 : euclidSqFin 3 ν = 1 := by
    have : euclidSqFin 3 (ν - 0) = 1 := hν_S
    simpa only [sub_zero] using this
  exact ⟨ν, φ, hφ_mono, hν1, hφ_lim⟩

/-- Any open Euclidean ball `euclidBall3 (p + R₁ • ν) R₁` (`0 < R₁ ≤ R₀`, `euclidSqFin 3 ν = 1`)
inside a radius-`R₀` exterior tangent ball `euclidBall3 (p + R₀ • ν) R₀` is disjoint from `A`,
and in particular `p + s • ν ∉ A` for all `s ∈ Ioc 0 R₀`. -/
lemma not_mem_of_unit_extNormal_ball_and_ray3
    {A : Set Vec3} {p ν : Vec3} {R₀ : ℝ}
    (hR₀_pos : 0 < R₀) (hν_sq : euclidSqFin 3 ν = 1)
    (htang : ∀ y ∈ A, R₀ ^ 2 ≤ euclidSqFin 3 (y - (p + R₀ • ν))) :
    (∀ {R₁ : ℝ}, 0 < R₁ → R₁ ≤ R₀ → ∀ z ∈ euclidBall3 (p + R₁ • ν) R₁, z ∉ A) ∧
    (∀ s ∈ Ioc (0 : ℝ) R₀, p + s • ν ∉ A) := by
  have hν_norm : euclidNorm3 ν = 1 := by rw [euclidNorm3_eq_sqrt, hν_sq, Real.sqrt_one]
  refine ⟨fun {R₁} hR₁_pos hR₁_le z hz hzA => ?_, fun s hs hsA => ?_⟩
  · have hz_norm : euclidNorm3 (z - (p + R₁ • ν)) < R₁ :=
      (mem_euclidBall3_iff_norm hR₁_pos).mp hz
    have hrew : z - (p + R₀ • ν) = (z - (p + R₁ • ν)) + (R₁ - R₀) • ν := by
      ext i; simp; ring
    have htri : euclidNorm3 (z - (p + R₀ • ν)) < R₀ := by
      rw [hrew]
      have h1 := euclidNorm3_add_le (z - (p + R₁ • ν)) ((R₁ - R₀) • ν)
      have h2 : euclidNorm3 ((R₁ - R₀) • ν) = R₀ - R₁ := by
        rw [euclidNorm3_smul, hν_norm, mul_one, abs_of_nonpos (sub_nonpos.mpr hR₁_le)]
        ring
      linarith only [h1, h2, hz_norm]
    have hsq_lt : euclidSqFin 3 (z - (p + R₀ • ν)) < R₀ ^ 2 := by
      rw [← sq_euclidNorm3']
      exact sq_lt_sq' (by linarith only [euclidNorm3_nonneg (z - (p + R₀ • ν)), hR₀_pos]) htri
    exact not_le_of_gt hsq_lt (htang z hzA)
  · have hge := htang (p + s • ν) hsA
    have hrew : (p + s • ν) - (p + R₀ • ν) = (s - R₀) • ν := by ext i; simp; ring
    rw [hrew, euclidSq3_smul, hν_sq, mul_one] at hge
    have hlt : (s - R₀) ^ 2 < R₀ ^ 2 :=
      sq_lt_sq' (by linarith only [hs.1, hs.2, hR₀_pos]) (by linarith only [hs.1, hs.2])
    exact not_le_of_gt hlt hge

/-- A `K`-Lipschitz real function on `Ioc 0 R` (`0 < R`, `0 ≤ K`) has a right-hand limit `L` at `0`
satisfying `|f s - L| ≤ K * s` for all `s ∈ Ioc 0 R`. -/
lemma cauchy_limit_of_lipschitz_ray
    {f : ℝ → ℝ} {R K : ℝ} (hR : 0 < R) (hK : 0 ≤ K)
    (hlip : ∀ s₁ ∈ Ioc (0 : ℝ) R, ∀ s₂ ∈ Ioc (0 : ℝ) R, |f s₂ - f s₁| ≤ K * |s₂ - s₁|) :
    ∃ L : ℝ, Tendsto f (𝓝[>] 0) (𝓝 L) ∧ ∀ s ∈ Ioc (0 : ℝ) R, |f s - L| ≤ K * s := by
  let seq_s : ℕ → ℝ := fun n => R / ((n : ℝ) + 2)
  have hseq_mem : ∀ n : ℕ, seq_s n ∈ Ioc (0 : ℝ) R := fun n => by
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hden : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith only [hn_nn]
    exact ⟨by dsimp [seq_s]; positivity, div_le_self hR.le hden⟩
  have hseq_lim0 : Tendsto seq_s atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 2)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    simpa [seq_s, div_eq_mul_inv] using tendsto_const_nhds.mul h1.inv_tendsto_atTop
  have hcauchy : CauchySeq (fun n : ℕ => f (seq_s n)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hseq_lim0 (ε / (2 * (K + 1))) (by positivity)
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [Real.dist_eq]
    have hm0 := hN m hm
    have hn0 := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_pos (hseq_mem m).1] at hm0
    rw [Real.dist_eq, sub_zero, abs_of_pos (hseq_mem n).1] at hn0
    have hdiff_s : |seq_s m - seq_s n| < ε / (K + 1) := by
      have h1 := abs_sub (seq_s m) (seq_s n)
      rw [abs_of_pos (hseq_mem m).1, abs_of_pos (hseq_mem n).1] at h1
      have halg : ε / (2 * (K + 1)) + ε / (2 * (K + 1)) = ε / (K + 1) := by
        have hK1 : (K + 1 : ℝ) ≠ 0 := by linarith only [hK]
        field_simp [hK1]; ring
      linarith only [h1, hm0, hn0, halg]
    calc |f (seq_s m) - f (seq_s n)|
        ≤ K * |seq_s m - seq_s n| := hlip _ (hseq_mem n) _ (hseq_mem m)
      _ ≤ K * (ε / (K + 1)) := mul_le_mul_of_nonneg_left hdiff_s.le hK
      _ < (K + 1) * (ε / (K + 1)) :=
          mul_lt_mul_of_pos_right (by linarith only) (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  obtain ⟨L, hL_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hbd : ∀ s ∈ Ioc (0 : ℝ) R, |f s - L| ≤ K * s := by
    intro s hs
    have hfn_lim : Tendsto (fun n : ℕ => |f s - f (seq_s n)|) atTop (𝓝 |f s - L|) :=
      (tendsto_const_nhds.sub hL_lim).abs
    have hrhs_lim : Tendsto (fun n : ℕ => K * |s - seq_s n|) atTop (𝓝 (K * |s - 0|)) :=
      tendsto_const_nhds.mul ((tendsto_const_nhds.sub hseq_lim0).abs)
    rw [sub_zero, abs_of_pos hs.1] at hrhs_lim
    exact le_of_tendsto_of_tendsto hfn_lim hrhs_lim
      (Eventually.of_forall fun n => hlip (seq_s n) (hseq_mem n) s hs)
  refine ⟨L, Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε => ?_, hbd⟩
  refine ⟨min R (ε / (K + 1)), lt_min hR (by positivity), fun s hs_pos hs_dist => ?_⟩
  have hs_pos' : 0 < s := hs_pos
  rw [Real.dist_eq, sub_zero, abs_of_pos hs_pos'] at hs_dist
  have hs_mem : s ∈ Ioc (0 : ℝ) R := ⟨hs_pos', (hs_dist.trans_le (min_le_left _ _)).le⟩
  rw [Real.dist_eq]
  calc |f s - L|
      ≤ K * s := hbd s hs_mem
    _ ≤ K * (ε / (K + 1)) :=
        mul_le_mul_of_nonneg_left (hs_dist.trans_le (min_le_right _ _)).le hK
    _ < (K + 1) * (ε / (K + 1)) :=
        mul_lt_mul_of_pos_right (by linarith only) (by positivity)
    _ = ε := mul_div_cancel₀ ε (by positivity)

/-- Componentwise Lipschitz bound for `killingJet4` along a spatial straight segment `[q₁, q₂]`
on the `{t = 0}` slice. -/
lemma abs_sub_le_of_segment_killingJet4
    {g : Sym2Field4} {X : VecField4} {W : Set Vec3}
    (hg : IsSmoothLorentzianMetric4 g (stationaryCylinder4 W))
    (hX : IsKillingField4 X g (stationaryCylinder4 W))
    {q₁ q₂ : Vec3} {M_c B_J : ℝ} (hBJ_nn : 0 ≤ B_J)
    (hseg_W : ∀ t ∈ Icc (0 : ℝ) 1, q₁ + t • (q₂ - q₁) ∈ W)
    (hseg_Mc : ∀ t ∈ Icc (0 : ℝ) 1,
      kostantCoeffBound4 g (spacetimePoint4 0 (q₁ + t • (q₂ - q₁))) ≤ M_c)
    (hseg_BJ : ∀ t ∈ Icc (0 : ℝ) 1,
      killJetSq4 (killingJet4 g X (spacetimePoint4 0 (q₁ + t • (q₂ - q₁)))) ≤ B_J ^ 2) :
    (∀ b : Fin 4,
      |(killingJet4 g X (spacetimePoint4 0 q₂)).1 b -
        (killingJet4 g X (spacetimePoint4 0 q₁)).1 b| ≤
        (48 * M_c * B_J) * euclidNorm3 (q₂ - q₁)) ∧
    (∀ a b : Fin 4,
      |(killingJet4 g X (spacetimePoint4 0 q₂)).2 a b -
        (killingJet4 g X (spacetimePoint4 0 q₁)).2 a b| ≤
        (48 * M_c * B_J) * euclidNorm3 (q₂ - q₁)) := by
  let γ : ℝ → Vec4 := fun t => spacetimePoint4 0 (q₁ + t • (q₂ - q₁))
  let v : Vec4 := Fin.cases 0 (fun i => (q₂ - q₁) i)
  have hγ0 : γ 0 = spacetimePoint4 0 q₁ := by dsimp [γ]; simp
  have hγ1 : γ 1 = spacetimePoint4 0 q₂ := by
    dsimp [γ]; congr 1; ext i; simp
  have hγ_hd : ∀ t : ℝ, ∀ μ : Fin 4, HasDerivAt (fun s => γ s μ) (v μ) t := by
    intro t μ
    refine Fin.cases ?_ ?_ μ
    · simpa [γ, v, spacetimePoint4] using hasDerivAt_const t (0 : ℝ)
    · intro i
      simpa [γ, v, spacetimePoint4, Pi.add_apply, Pi.smul_apply] using
        ((hasDerivAt_id' t).mul_const ((q₂ - q₁) i)).const_add (q₁ i)
  have hv_le : ∀ u : Fin 4, |v u| ≤ euclidNorm3 (q₂ - q₁) := by
    intro u
    refine Fin.cases ?_ ?_ u
    · simpa [v] using euclidNorm3_nonneg (q₂ - q₁)
    · intro i
      have h1 : |(q₂ - q₁) i| ≤ ‖q₂ - q₁‖ := by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm (q₂ - q₁) i
      exact h1.trans (norm_pi_le_euclidNorm3 (q₂ - q₁))
  have hMc_ge1 : 1 ≤ M_c :=
    (one_le_kostantCoeffBound4 g (γ 0)).trans (hseg_Mc 0 ⟨le_rfl, zero_le_one⟩)
  have hu01 : uIcc (0 : ℝ) 1 = Set.Icc (0 : ℝ) 1 := uIcc_of_le zero_le_one
  have hsqrt_le : ∀ t ∈ Icc (0 : ℝ) 1,
      Real.sqrt (killJetSq4 (killingJet4 g X (γ t))) ≤ B_J := fun t ht =>
    (Real.sqrt_le_sqrt (hseg_BJ t ht)).trans_eq (Real.sqrt_sq hBJ_nn)
  refine ⟨fun b => ?_, fun a b => ?_⟩
  · have hhd : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s => (killingJet4 g X (γ s)).1 b)
          ((kostantTransportOp4 g (γ t) v (killingJet4 g X (γ t))).1 b) t := by
      intro t ht; rw [hu01] at ht
      exact (killingJet4_hasDerivAt_curve hg hX
        ((mem_stationaryCylinder4_spacetimePoint4 W 0 _).mpr (hseg_W t ht)) (hγ_hd t)).1 b
    have hbd : ∀ t ∈ uIcc (0 : ℝ) 1,
        |(kostantTransportOp4 g (γ t) v (killingJet4 g X (γ t))).1 b| ≤
          48 * M_c * B_J * euclidNorm3 (q₂ - q₁) := by
      intro t ht; rw [hu01] at ht
      have h1 : |(kostantTransportOp4 g (γ t) v (killingJet4 g X (γ t))).1 b| ≤
          20 * euclidNorm3 (q₂ - q₁) * M_c * Real.sqrt (killJetSq4 (killingJet4 g X (γ t))) :=
        (kostantTransportOp4_bounds (hseg_Mc t ht) (euclidNorm3_nonneg _) hv_le
          (killingJet4 g X (γ t))).1 b
      have h2 : 20 * euclidNorm3 (q₂ - q₁) * M_c * Real.sqrt (killJetSq4 (killingJet4 g X (γ t))) ≤
          20 * euclidNorm3 (q₂ - q₁) * M_c * B_J :=
        mul_le_mul_of_nonneg_left (hsqrt_le t ht)
          (mul_nonneg (mul_nonneg (by norm_num) (euclidNorm3_nonneg _)) (by linarith only [hMc_ge1]))
      have hprod_nn : 0 ≤ M_c * B_J * euclidNorm3 (q₂ - q₁) :=
        mul_nonneg (mul_nonneg (by linarith only [hMc_ge1]) hBJ_nn) (euclidNorm3_nonneg _)
      have h3 : 20 * euclidNorm3 (q₂ - q₁) * M_c * B_J = 20 * (M_c * B_J * euclidNorm3 (q₂ - q₁)) := by ring
      have h4 : 48 * M_c * B_J * euclidNorm3 (q₂ - q₁) = 48 * (M_c * B_J * euclidNorm3 (q₂ - q₁)) := by ring
      linarith only [h1, h2, hprod_nn, h3, h4]
    have hmvt := abs_sub_le_of_hasDerivAt_uIcc hhd hbd
    rw [hγ1, hγ0, show |(1 : ℝ) - 0| = 1 by norm_num, mul_one] at hmvt
    exact hmvt
  · have hhd : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s => (killingJet4 g X (γ s)).2 a b)
          ((kostantTransportOp4 g (γ t) v (killingJet4 g X (γ t))).2 a b) t := by
      intro t ht; rw [hu01] at ht
      exact (killingJet4_hasDerivAt_curve hg hX
        ((mem_stationaryCylinder4_spacetimePoint4 W 0 _).mpr (hseg_W t ht)) (hγ_hd t)).2 a b
    have hbd : ∀ t ∈ uIcc (0 : ℝ) 1,
        |(kostantTransportOp4 g (γ t) v (killingJet4 g X (γ t))).2 a b| ≤
          48 * M_c * B_J * euclidNorm3 (q₂ - q₁) := by
      intro t ht; rw [hu01] at ht
      have h1 : |(kostantTransportOp4 g (γ t) v (killingJet4 g X (γ t))).2 a b| ≤
          48 * euclidNorm3 (q₂ - q₁) * M_c * Real.sqrt (killJetSq4 (killingJet4 g X (γ t))) :=
        (kostantTransportOp4_bounds (hseg_Mc t ht) (euclidNorm3_nonneg _) hv_le
          (killingJet4 g X (γ t))).2.1 a b
      have h2 : 48 * euclidNorm3 (q₂ - q₁) * M_c * Real.sqrt (killJetSq4 (killingJet4 g X (γ t))) ≤
          48 * euclidNorm3 (q₂ - q₁) * M_c * B_J :=
        mul_le_mul_of_nonneg_left (hsqrt_le t ht)
          (mul_nonneg (mul_nonneg (by norm_num) (euclidNorm3_nonneg _)) (by linarith only [hMc_ge1]))
      have h3 : 48 * euclidNorm3 (q₂ - q₁) * M_c * B_J = 48 * M_c * B_J * euclidNorm3 (q₂ - q₁) := by ring
      linarith only [h1, h2, h3]
    have hmvt := abs_sub_le_of_hasDerivAt_uIcc hhd hbd
    rw [hγ1, hγ0, show |(1 : ℝ) - 0| = 1 by norm_num, mul_one] at hmvt
    exact hmvt

lemma isPreconnected_stationaryCylinder4_image_ball3
    (q₀ : Vec3) (L : Matrix (Fin 3) (Fin 3) ℝ) (c : Vec3) (R₁ : ℝ) :
    IsPreconnected (stationaryCylinder4 ((fun x : Vec3 => q₀ + L.mulVec x) '' euclidBall3 c R₁)) := by
  have hconv : Convex ℝ (euclidBall3 c R₁) := by
    intro x hx y hy a b ha hb hab
    have hR : 0 < R₁ := hx.1
    rw [mem_euclidBall3_iff_norm hR] at hx hy ⊢
    have hrew : (a • x + b • y) - c = a • (x - c) + b • (y - c) := by
      ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc a * x i + b * y i - c i = a * x i + b * y i - (a + b) * c i := by rw [hab, one_mul]
        _ = a * (x i - c i) + b * (y i - c i) := by ring
    rw [hrew]
    have htri := euclidNorm3_add_le (a • (x - c)) (b • (y - c))
    rw [euclidNorm3_smul, euclidNorm3_smul, abs_of_nonneg ha, abs_of_nonneg hb] at htri
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith only [hab]
      subst hb1; linarith only [htri, hy]
    · have hax : a * euclidNorm3 (x - c) < a * R₁ := mul_lt_mul_of_pos_left hx ha_pos
      have hby : b * euclidNorm3 (y - c) ≤ b * R₁ := mul_le_mul_of_nonneg_left hy.le hb
      have hsumR : a * R₁ + b * R₁ = R₁ := by rw [← add_mul, hab, one_mul]
      linarith only [htri, hax, hby, hsumR]
  let φ_L : Vec3 → Vec3 := fun x => q₀ + L.mulVec x
  have hφ_cont : Continuous φ_L :=
    continuous_const.add (continuous_pi fun i => by
      have hfn : (fun x : Vec3 => (L.mulVec x) i) =
          fun x : Vec3 => ∑ j : Fin 3, L i j * x j := by
        ext x; simp [Matrix.mulVec, dotProduct]
      rw [hfn]
      exact continuous_finsetSum univ fun j _ => continuous_const.mul (continuous_apply j))
  let B : Set Vec3 := φ_L '' euclidBall3 c R₁
  have hB_pre : IsPreconnected B := hconv.isPreconnected.image φ_L hφ_cont.continuousOn
  have heq : stationaryCylinder4 B =
      (fun p : ℝ × Vec3 => spacetimePoint4 p.1 p.2) '' ((Set.univ : Set ℝ) ×ˢ B) := by
    ext x
    constructor
    · intro hx
      exact ⟨(x 0, spatialProj4 x), ⟨trivial, hx⟩, spacetimePoint4_eta x⟩
    · rintro ⟨⟨t, q⟩, ⟨_, hq⟩, rfl⟩
      exact (mem_stationaryCylinder4_spacetimePoint4 B t q).mpr hq
  rw [heq]
  exact (isPreconnected_univ.prod hB_pre).image _ contDiff_spacetimePoint4.continuous.continuousOn
lemma nhdsWithin_sdiff_neBot_of_mem_frontier
    {H V : Set Vec3} (hV : IsOpen V) {p : Vec3} (hp : p ∈ frontier H ∩ V) :
    (𝓝[V \ H] p).NeBot := by
  rw [nhdsWithin_neBot]
  intro U hU
  obtain ⟨W, hW_sub, hW_open, hpW⟩ := _root_.mem_nhds_iff.mp (Filter.inter_mem hU (hV.mem_nhds hp.2))
  have hnot_sub : ¬ W ⊆ H := fun hsub =>
    hp.1.2 (mem_interior.mpr ⟨W, hsub, hW_open, hpW⟩)
  obtain ⟨q, hqW, hqnotH⟩ := Set.not_subset.mp hnot_sub
  exact ⟨q, (hW_sub hqW).1, (hW_sub hqW).2, hqnotH⟩

lemma quadForm3_inv_conj_transpose3
    {L A : Matrix (Fin 3) (Fin 3) ℝ} (hL : IsUnit L.det) (hA : IsUnit A.det) :
    (L.transpose * A * L)⁻¹ = L⁻¹ * A⁻¹ * (L⁻¹).transpose ∧
    ∀ α : Vec3,
      quadForm3 (L.transpose * A * L)⁻¹ (L.transpose.mulVec α) = quadForm3 A⁻¹ α := by
  have hmul_L : L⁻¹ * L = 1 := Matrix.nonsing_inv_mul L hL
  have hinv_L : L * L⁻¹ = 1 := Matrix.mul_nonsing_inv L hL
  have hmul_A : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hA
  have hLinvt_Lt : (L⁻¹).transpose * L.transpose = 1 := by
    rw [← Matrix.transpose_mul, hinv_L, Matrix.transpose_one]
  have hleft : (L⁻¹ * A⁻¹ * (L⁻¹).transpose) * (L.transpose * A * L) = 1 := by
    calc (L⁻¹ * A⁻¹ * (L⁻¹).transpose) * (L.transpose * A * L)
        = L⁻¹ * A⁻¹ * ((L⁻¹).transpose * L.transpose) * A * L := by
            simp only [Matrix.mul_assoc]
      _ = L⁻¹ * (A⁻¹ * A) * L := by
            rw [hLinvt_Lt, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hmul_A, Matrix.mul_one, hmul_L]
  have hinv_eq : (L.transpose * A * L)⁻¹ = L⁻¹ * A⁻¹ * (L⁻¹).transpose :=
    Matrix.inv_eq_left_inv hleft
  refine ⟨hinv_eq, fun α => ?_⟩
  rw [hinv_eq]
  have hrec : (L⁻¹).transpose.mulVec (L.transpose.mulVec α) = α := by
    rw [Matrix.mulVec_mulVec, hLinvt_Lt, Matrix.one_mulVec]
  have hexp :
      quadForm3 (L⁻¹ * A⁻¹ * (L⁻¹).transpose) (L.transpose.mulVec α) =
        quadForm3 A⁻¹ ((L⁻¹).transpose.mulVec (L.transpose.mulVec α)) := by
    unfold quadForm3 bilinForm3
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Fin.sum_univ_three]
    ring
  rw [hexp, hrec]

lemma diagonal_minkowski3_inv :
    (Matrix.diagonal ![-1, 1, (1 : ℝ)])⁻¹ = Matrix.diagonal ![-1, 1, 1] := by
  refine Matrix.inv_eq_left_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.diagonal]
lemma continuousAt_matrix3_det
    {M : Vec3 → Matrix (Fin 3) (Fin 3) ℝ} {x₀ : Vec3}
    (hM : ∀ a b : Fin 3, ContinuousAt (fun z => M z a b) x₀) :
    ContinuousAt (fun z => (M z).det) x₀ := by
  have hfn : (fun z => (M z).det) = fun z =>
      M z 0 0 * M z 1 1 * M z 2 2 + M z 0 1 * M z 1 2 * M z 2 0 + M z 0 2 * M z 1 0 * M z 2 1 -
      (M z 0 2 * M z 1 1 * M z 2 0 + M z 0 0 * M z 1 2 * M z 2 1 + M z 0 1 * M z 1 0 * M z 2 2) := by
    ext z; rw [Matrix.det_fin_three]; ring
  rw [hfn]
  exact (((((hM 0 0).mul (hM 1 1)).mul (hM 2 2)).add
    (((hM 0 1).mul (hM 1 2)).mul (hM 2 0))).add
    (((hM 0 2).mul (hM 1 0)).mul (hM 2 1))).sub
    (((((hM 0 2).mul (hM 1 1)).mul (hM 2 0)).add
      (((hM 0 0).mul (hM 1 2)).mul (hM 2 1))).add
      (((hM 0 1).mul (hM 1 0)).mul (hM 2 2)))

lemma continuousAt_matrix3_inv_entry
    {M : Vec3 → Matrix (Fin 3) (Fin 3) ℝ} {x₀ : Vec3}
    (hM : ∀ a b : Fin 3, ContinuousAt (fun z => M z a b) x₀)
    (hdet : (M x₀).det ≠ 0) (i j : Fin 3) :
    ContinuousAt (fun z => (M z)⁻¹ i j) x₀ := by
  have heq : (fun z => (M z)⁻¹ i j) =
      fun z => ((M z).det)⁻¹ * ((M z).updateRow j (Pi.single i 1)).det := by
    ext z; simp [Matrix.inv_def, Matrix.adjugate_apply]
  rw [heq]
  refine ((continuousAt_matrix3_det hM).inv₀ hdet).mul (continuousAt_matrix3_det fun a b => ?_)
  by_cases ha : a = j
  · subst ha; simp only [Matrix.updateRow_self]; exact continuousAt_const
  · simp only [Matrix.updateRow_ne ha]; exact hM a b

lemma maximal_ext_stationary_Z
    {S : RotatingDegenerateVacuumExterior4} {P : DegenerateCollarConvexityPackage4 S}
    {ε₀ : ℝ} {H : Set Vec3} {Z : VecField4} {Φ : ℝ → Vec4 → Vec4}
    (hfam : IsMaximalFamilyExt4 S P ε₀ H Z Φ) :
    (∀ q ∈ extDomain3 S P H, ∀ t : ℝ, Z (spacetimePoint4 t q) = Z (spacetimePoint4 0 q)) ∧
    (∀ q ∈ extDomain3 S P H, ∀ ν : Fin 4, pderiv4 0 (fun x => Z x ν) (spacetimePoint4 0 q) = 0) ∧
    (∀ q ∈ extDomain3 S P H, ∀ i : Fin 3, ∀ ν : Fin 4,
      pderiv3 i (fun y => Z (spacetimePoint4 0 y) ν) q =
        pderiv4 i.succ (fun x => Z x ν) (spacetimePoint4 0 q)) := by
  have hadm := hfam.toAdmissible
  have hpflow := hfam.periodic_flow.toIsPeriodicKillingFlow4
  have hUW_open : IsOpen (stationaryCylinder4 (extDomain3 S P H)) :=
    isOpen_stationaryCylinder4 hadm.W_open
  have hstat : ∀ q ∈ extDomain3 S P H, ∀ s : ℝ,
      Z (spacetimePoint4 s q) = Z (spacetimePoint4 0 q) := by
    intro q hqW s
    have hx0 : spacetimePoint4 0 q ∈ stationaryCylinder4 (extDomain3 S P H) :=
      (mem_stationaryCylinder4_spacetimePoint4 _ 0 q).mpr hqW
    have hxs : spacetimePoint4 s q ∈ stationaryCylinder4 (extDomain3 S P H) :=
      (mem_stationaryCylinder4_spacetimePoint4 _ s q).mpr hqW
    have hsf : stationaryFlow4 s (spacetimePoint4 0 q) = spacetimePoint4 s q := by
      ext μ; fin_cases μ
      · simp [stationaryFlow4, spacetimePoint4]
      · rfl
      · rfl
      · rfl
    ext μ
    rw [← hpflow.flow_generator _ hxs μ, ← hpflow.flow_generator _ hx0 μ, ← hsf]
    have hfn : (fun θ => Φ θ (stationaryFlow4 s (spacetimePoint4 0 q)) μ) =
        fun θ => stationaryFlow4 s (Φ θ (spacetimePoint4 0 q)) μ := by
      ext θ; rw [hpflow.flow_stationary θ s _ hx0]
    rw [hfn]
    fin_cases μ
    · change deriv (fun θ => Φ θ (spacetimePoint4 0 q) 0 + s) 0 = _
      exact deriv_add_const s
    · rfl
    · rfl
    · rfl
  refine ⟨hstat, fun q hqW ν => ?_, fun q hqW i ν => ?_⟩
  · have hx0 : spacetimePoint4 0 q ∈ stationaryCylinder4 (extDomain3 S P H) :=
      (mem_stationaryCylinder4_spacetimePoint4 _ 0 q).mpr hqW
    have hdZ : DifferentiableAt ℝ (fun x => Z x ν) (spacetimePoint4 0 q) :=
      (((hpflow.killing.smooth ν).contDiffAt (hUW_open.mem_nhds hx0)).of_le
        (by simp)).differentiableAt one_ne_zero
    let γ : ℝ → Vec4 := fun t => spacetimePoint4 t q
    have hγ_hd : ∀ μ : Fin 4, HasDerivAt (fun t => γ t μ) (basisVec4 0 μ) 0 := by
      intro μ
      refine Fin.cases ?_ ?_ μ
      · simpa [γ, spacetimePoint4, basisVec4] using hasDerivAt_id' (0 : ℝ)
      · intro i
        simpa [γ, spacetimePoint4, basisVec4, (Fin.succ_ne_zero i).symm] using
          hasDerivAt_const (0 : ℝ) (q i)
    have hcomp := hasDerivAt_comp_vec4_curve hdZ hγ_hd
    have hconst : (fun t => Z (γ t) ν) = fun _ => Z (spacetimePoint4 0 q) ν := by
      ext t; exact congr_fun (hstat q hqW t) ν
    rw [hconst] at hcomp
    have hsum : (∑ μ : Fin 4, basisVec4 0 μ * pderiv4 μ (fun x => Z x ν) (spacetimePoint4 0 q)) =
        pderiv4 0 (fun x => Z x ν) (spacetimePoint4 0 q) := by
      unfold basisVec4
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsum] at hcomp
    exact hcomp.unique (hasDerivAt_const (0 : ℝ) _)
  · have hx0 : spacetimePoint4 0 q ∈ stationaryCylinder4 (extDomain3 S P H) :=
      (mem_stationaryCylinder4_spacetimePoint4 _ 0 q).mpr hqW
    have hdZ : DifferentiableAt ℝ (fun x => Z x ν) (spacetimePoint4 0 q) :=
      (((hpflow.killing.smooth ν).contDiffAt (hUW_open.mem_nhds hx0)).of_le
        (by simp)).differentiableAt one_ne_zero
    exact pderiv3_slice0_eq_pderiv4_succ hUW_open hx0 hdZ i
/-- Local `h(q₀)`-orthonormal chart uniform `C¹` bounds on `Z` and on `killingJetSlice3 S Z`,
`c ≤ ρ ≤ c⁻¹` bounds, and exterior-normal `h⁻¹`-spacelikeness `(4.28)–(4.29)` around
`q₀ ∈ frontier H ∩ S.openErgoregion3`. -/
lemma maximal_ext_chart_c1_and_spacelike_normals
    {S : RotatingDegenerateVacuumExterior4} {P : DegenerateCollarConvexityPackage4 S}
    {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    {H : Set Vec3} {Z : VecField4} {Φ : ℝ → Vec4 → Vec4}
    (hfam : IsMaximalFamilyExt4 S P ε₀ H Z Φ)
    {q₀ : Vec3} (hq₀ : q₀ ∈ frontier H ∩ S.openErgoregion3) :
    ∃ (L : Matrix (Fin 3) (Fin 3) ℝ) (U_amb : Set Vec3) (r₀ R₀ δ_loc C_loc c_loc M_c B_J : ℝ),
      IsUnit L.det ∧
      L.transpose * quotientMetric3 S q₀ * L = Matrix.diagonal ![-1, 1, 1] ∧
      IsOpen U_amb ∧ q₀ ∈ U_amb ∧ U_amb ⊆ S.openErgoregion3 ∧
      U_amb \ H = U_amb ∩ extDomain3 S P H ∧
      0 < r₀ ∧ 0 < R₀ ∧ 4 * R₀ < r₀ ∧
      0 < δ_loc ∧ 4 * δ_loc ≤ R₀ ∧
      1 ≤ C_loc ∧ 0 < c_loc ∧ c_loc ≤ 1 ∧ 1 ≤ M_c ∧ 1 ≤ B_J ∧
      let φ_L : Vec3 → Vec3 := fun x => q₀ + L.mulVec x
      let H_L : Set Vec3 := {x : Vec3 | φ_L x ∈ H}
      let ρ : Vec3 → ℝ := fun q =>
        Real.sqrt (orbitAreaInvariant4 stationaryVec4 Z S.g (spacetimePoint4 0 q))
      (0 : Vec3) ∈ H_L ∧
      (0 : Vec3) ∈ frontier H_L ∧
      (∀ x : Vec3, x ∈ frontier H_L ↔ φ_L x ∈ frontier H) ∧
      euclidClosedBall3 0 (3 * R₀) ⊆ {x : Vec3 | φ_L x ∈ U_amb} ∧
      (∀ x ∈ euclidClosedBall3 0 (3 * R₀),
        kostantCoeffBound4 S.g (spacetimePoint4 0 (φ_L x)) ≤ M_c) ∧
      (∀ x ∈ euclidBall3 0 R₀ \ H_L,
        killJetSq4 (killingJetSlice3 S Z (φ_L x)) ≤ B_J ^ 2 ∧
        killJetSq4 (killingJetSlice3 S Z (φ_L x)) ≤ C_loc ^ 2 ∧
        (∀ μ : Fin 4, |Z (spacetimePoint4 0 (φ_L x)) μ| ≤ C_loc) ∧
        (∀ i : Fin 3, ∀ μ : Fin 4,
          |pderiv3 i (fun y => Z (spacetimePoint4 0 y) μ) (φ_L x)| ≤ C_loc) ∧
        (∀ μ ν : Fin 4, |pderiv4 μ (fun z => Z z ν) (spacetimePoint4 0 (φ_L x))| ≤ C_loc) ∧
        (∀ i : Fin 3, ∀ b : Fin 4,
          |pderiv3 i (fun y => (killingJetSlice3 S Z y).1 b) (φ_L x)| ≤ C_loc) ∧
        (∀ i : Fin 3, ∀ a b : Fin 4,
          |pderiv3 i (fun y => (killingJetSlice3 S Z y).2 a b) (φ_L x)| ≤ C_loc) ∧
        c_loc ≤ ρ (φ_L x) ∧ ρ (φ_L x) ≤ c_loc⁻¹) ∧
      (∀ x_p ∈ frontier H_L ∩ euclidBall3 0 (2 * δ_loc),
        ∀ α ∈ extNormalCone3 H (φ_L x_p),
          c_loc * euclidSqFin 3 α ≤ quadForm3 ((quotientMetric3 S (φ_L x_p))⁻¹) α) ∧
      (∀ x_p ∈ frontier H_L ∩ euclidBall3 0 (2 * δ_loc),
        ∀ ν ∈ extNormalCone3 H_L x_p, euclidSqFin 3 ν = 1 →
          ∃ V_xp : Vec3,
            euclidDot3 ν V_xp = 0 ∧
            (∀ z_seq : ℕ → Vec3,
              (∀ k : ℕ, z_seq k ∈ euclidBall3 (x_p + R₀ • ν) R₀) →
              Tendsto z_seq atTop (𝓝 x_p) →
              Tendsto (fun k => (ρ (φ_L (z_seq k)))⁻¹ •
                spatialProj4 (Z (spacetimePoint4 0 (φ_L (z_seq k))))) atTop
                (𝓝 (L.mulVec V_xp)))) ∧
      (∀ p ∈ frontier H_L ∩ euclidBall3 0 (r₀ / 2), ∀ ν : Vec3,
        euclidSqFin 3 ν = 1 →
        (ν ∈ extNormalCone3 H_L p ↔
          ∀ y ∈ H_L, R₀ ^ 2 ≤ euclidSqFin 3 (y - (p + R₀ • ν))) ∧
        (ν ∈ extNormalCone3 H_L p →
          ∀ y ∈ H_L, euclidDot3 ν (y - p) ≤ (1 / (2 * R₀)) * euclidSqFin 3 (y - p))) ∧
      (∀ p ∈ frontier H_L ∩ euclidBall3 0 (r₀ / 2),
        ∃ ν ∈ extNormalCone3 H_L p, euclidSqFin 3 ν = 1) ∧
      (∀ {p : Vec3}, p ∈ frontier H_L ∩ euclidBall3 0 (r₀ / 2) →
        ∀ (p_seq α_seq : ℕ → Vec3) (α : Vec3),
          (∀ k : ℕ, p_seq k ∈ frontier H_L ∩ euclidBall3 0 (r₀ / 2) ∧
            α_seq k ∈ extNormalCone3 H_L (p_seq k)) →
          Tendsto p_seq atTop (𝓝 p) →
          Tendsto α_seq atTop (𝓝 α) →
          α ∈ extNormalCone3 H_L p) := by
  obtain ⟨L, U_amb, r₀, R₀, C₁, hL, hLhL, hU_amb_open, hq₀_Uamb, hU_amb_erg, hU_amb_sdiff,
    hr₀_pos, hR₀_pos, h4R₀_lt, hC₁_ge, h0_HL, h0_frHL, hfr_iff, hK_4r_sub_UL,
    hVL_amb_est, hball_lim, hfed1, hfed2, hfed3⟩ :=
    maximal_ext_positive_local_reach hε₀ hfam hq₀
  have hadm := hfam.toAdmissible
  have hpflow := hfam.periodic_flow.toIsPeriodicKillingFlow4
  obtain ⟨_, hpZ0_stat, hpZ3_eq⟩ := maximal_ext_stationary_Z hfam
  obtain ⟨hρ_cd, hρ_props, _, _⟩ := admissible_ext_quotient_covDeriv3 S P hadm
  let φ_L : Vec3 → Vec3 := fun x => q₀ + L.mulVec x
  let H_L : Set Vec3 := {x : Vec3 | φ_L x ∈ H}
  let h : Sym2Field3 := quotientMetric3 S
  let h_L : Sym2Field3 := fun x => L.transpose * h (φ_L x) * L
  let Z₃ : VecField3 := fun q => spatialProj4 (Z (spacetimePoint4 0 q))
  let ρ : Vec3 → ℝ := fun q =>
    Real.sqrt (orbitAreaInvariant4 stationaryVec4 Z S.g (spacetimePoint4 0 q))
  let V_unit : VecField3 := fun q => (ρ q)⁻¹ • Z₃ q
  let V_L : VecField3 := fun x => L⁻¹.mulVec (V_unit (φ_L x))
  let η : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![-1, 1, 1]
  have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ_L := by
    refine contDiff_const.add (contDiff_pi.mpr fun i => ?_)
    have hfn : (fun y : Vec3 => (L.mulVec y) i) =
        fun y : Vec3 => ∑ j : Fin 3, L i j * coordCLM3 j y := by
      ext y; simp [Matrix.mulVec, dotProduct, coordCLM3]
    rw [hfn]
    exact ContDiff.sum fun j _ => contDiff_const.mul (coordCLM3 j).contDiff
  have hφ0 : φ_L 0 = q₀ := by dsimp [φ_L]; rw [Matrix.mulVec_zero, add_zero]
  have hHL_closed : IsClosed H_L := hfam.H_compact.isClosed.preimage hφ_cd.continuous
  let U_L : Set Vec3 := {x : Vec3 | φ_L x ∈ U_amb}
  have hU_L_open : IsOpen U_L := hU_amb_open.preimage hφ_cd.continuous
  have h0_UL : (0 : Vec3) ∈ U_L := by show φ_L 0 ∈ U_amb; rw [hφ0]; exact hq₀_Uamb
  have hK_3R_sub_UL : euclidClosedBall3 0 (3 * R₀) ⊆ U_L := by
    intro x hx
    apply hK_4r_sub_UL
    rw [mem_euclidClosedBall3_iff_norm (by positivity)] at hx ⊢
    linarith only [hx, h4R₀_lt, hR₀_pos]
  -- Continuity of `h_L` and `(h_L)⁻¹` at `0` (`h_L 0 = η`, `(h_L 0)⁻¹ = η`)
  have hhL0 : h_L 0 = η := by dsimp [h_L]; rw [hφ0]; exact hLhL
  have hhL0_inv : (h_L 0)⁻¹ = η := by rw [hhL0]; exact diagonal_minkowski3_inv
  have hhL_cd : ∀ i j : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => h_L x i j) U_L := by
    intro i j
    have hfn : (fun x => h_L x i j) =
        fun x => ∑ a : Fin 3, ∑ b : Fin 3, L a i * h (φ_L x) a b * L b j := by
      ext x; dsimp [h_L]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]; ring
    rw [hfn]
    exact ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ =>
      (contDiffOn_const.mul
        ((contDiffOn_quotientMetric3 S a b).comp hφ_cd.contDiffOn
          fun x (hx : φ_L x ∈ U_amb) => S.Q_sub_Ω₃ (hU_amb_erg hx).1)).mul contDiffOn_const
  have hhL0_det_ne : (h_L 0).det ≠ 0 := by
    rw [hhL0]
    simp [η, Matrix.det_diagonal, Fin.prod_univ_three]
  let err_both : Vec3 → ℝ := fun x =>
    (∑ i : Fin 3, ∑ j : Fin 3, |h_L x i j - η i j|) +
    (∑ i : Fin 3, ∑ j : Fin 3, |(h_L x)⁻¹ i j - η i j|)
  have herr0 : err_both 0 = 0 := by
    dsimp [err_both]; rw [hhL0_inv, hhL0]; simp
  have herr_ca : ContinuousAt err_both 0 := by
    have h1 : ∀ i j : Fin 3, ContinuousAt (fun x => h_L x i j) 0 :=
      fun i j => (hhL_cd i j).continuousOn.continuousAt (hU_L_open.mem_nhds h0_UL)
    have h2 : ∀ i j : Fin 3, ContinuousAt (fun x => (h_L x)⁻¹ i j) 0 :=
      fun i j => continuousAt_matrix3_inv_entry h1 hhL0_det_ne i j
    dsimp [err_both]
    exact (tendsto_finsetSum univ fun i _ => tendsto_finsetSum univ fun j _ =>
      continuous_abs.continuousAt.tendsto.comp ((h1 i j).sub continuousAt_const).tendsto).add
      (tendsto_finsetSum univ fun i _ => tendsto_finsetSum univ fun j _ =>
        continuous_abs.continuousAt.tendsto.comp ((h2 i j).sub continuousAt_const).tendsto)
  have h8C_pos : 0 < 1 / (8 * C₁ ^ 2) := by
    have : 0 < C₁ := by linarith only [hC₁_ge]
    positivity
  obtain ⟨δ_η, hδ_η_pos, hδ_η_lt⟩ :=
    Metric.continuousAt_iff.mp herr_ca (1 / (8 * C₁ ^ 2)) h8C_pos
  let δ_loc : ℝ := min (R₀ / 4) (δ_η / 3)
  have hδ_loc_pos : 0 < δ_loc := lt_min (by positivity) (by positivity)
  have h4δ_le_R₀ : 4 * δ_loc ≤ R₀ := by
    have h1 : δ_loc ≤ R₀ / 4 := min_le_left _ _
    linarith only [h1]
  have hquad_entry_err : ∀ (A B : Matrix (Fin 3) (Fin 3) ℝ) (u : Vec3),
      |quadForm3 A u - quadForm3 B u| ≤
        (∑ i : Fin 3, ∑ j : Fin 3, |A i j - B i j|) * euclidSqFin 3 u := by
    intro A B u
    have hrew : quadForm3 A u - quadForm3 B u =
        ∑ i : Fin 3, ∑ j : Fin 3, (A i j - B i j) * (u i * u j) := by
      unfold quadForm3 bilinForm3; simp only [Fin.sum_univ_three]; ring
    rw [hrew, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul, abs_mul]
    have hui : |u i| ≤ euclidNorm3 u := by
      simpa [Real.norm_eq_abs] using (norm_le_pi_norm u i).trans (norm_pi_le_euclidNorm3 u)
    have huj : |u j| ≤ euclidNorm3 u := by
      simpa [Real.norm_eq_abs] using (norm_le_pi_norm u j).trans (norm_pi_le_euclidNorm3 u)
    have hprod : |u i| * |u j| ≤ euclidSqFin 3 u := by
      rw [← sq_euclidNorm3', sq]
      exact mul_le_mul hui huj (abs_nonneg _) (euclidNorm3_nonneg _)
    exact mul_le_mul_of_nonneg_left hprod (abs_nonneg _)
  have heta_both_2δ : ∀ x ∈ euclidBall3 0 (2 * δ_loc), ∀ u : Vec3,
      |quadForm3 (h_L x) u - quadForm3 η u| ≤ (1 / (8 * C₁ ^ 2)) * euclidSqFin 3 u ∧
      |quadForm3 ((h_L x)⁻¹) u - quadForm3 η u| ≤ (1 / (8 * C₁ ^ 2)) * euclidSqFin 3 u := by
    intro x hx u
    have hx_norm := (mem_euclidBall3_iff_norm (by positivity)).mp hx
    simp only [sub_zero] at hx_norm
    have hx_le_δη : 2 * δ_loc < δ_η := by
      have h1 : δ_loc ≤ δ_η / 3 := min_le_right _ _
      linarith only [h1, hδ_η_pos]
    have hdist : dist x 0 < δ_η := by
      rw [dist_zero_right]
      exact (norm_pi_le_euclidNorm3 x).trans_lt (hx_norm.trans hx_le_δη)
    have herr_lt := hδ_η_lt hdist
    rw [Real.dist_eq, herr0, sub_zero,
      abs_of_nonneg (add_nonneg
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _))] at herr_lt
    have hs1_nn : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, |h_L x i j - η i j| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hs2_nn : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, |(h_L x)⁻¹ i j - η i j| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h1_le : (∑ i : Fin 3, ∑ j : Fin 3, |h_L x i j - η i j|) ≤ 1 / (8 * C₁ ^ 2) := by
      dsimp [err_both] at herr_lt; linarith only [herr_lt, hs2_nn]
    have h2_le : (∑ i : Fin 3, ∑ j : Fin 3, |(h_L x)⁻¹ i j - η i j|) ≤ 1 / (8 * C₁ ^ 2) := by
      dsimp [err_both] at herr_lt; linarith only [herr_lt, hs1_nn]
    exact ⟨(hquad_entry_err _ _ u).trans (mul_le_mul_of_nonneg_right h1_le (euclidSqFin_nonneg 3 u)),
      (hquad_entry_err _ _ u).trans (mul_le_mul_of_nonneg_right h2_le (euclidSqFin_nonneg 3 u))⟩
  -- Spacelike exterior normal coercion `(4.29)` and `V_{x_p}` tangency on `euclidBall3 0 (2 * δ_loc)`
  let M_LinvT : ℝ := 1 + ∑ i : Fin 3, ∑ j : Fin 3, |((L⁻¹).transpose) i j| ^ 2
  have hMLinvT_def : M_LinvT = 1 + ∑ i : Fin 3, ∑ j : Fin 3, |((L⁻¹).transpose) i j| ^ 2 := rfl
  have hMLinvT_ge1 : 1 ≤ M_LinvT := by
    rw [hMLinvT_def]
    have : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, |((L⁻¹).transpose) i j| ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith only [this]
  have hα_le_β : ∀ α : Vec3,
      euclidSqFin 3 α ≤ M_LinvT * euclidSqFin 3 (L.transpose.mulVec α) := by
    intro α
    have hrec : (L⁻¹).transpose.mulVec (L.transpose.mulVec α) = α := by
      rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, Matrix.mul_nonsing_inv L hL,
        Matrix.transpose_one, Matrix.one_mulVec]
    conv_lhs => rw [← hrec]
    let β := L.transpose.mulVec α
    have hi : ∀ i : Fin 3, (((L⁻¹).transpose.mulVec β) i) ^ 2 ≤
        (∑ j : Fin 3, |((L⁻¹).transpose) i j| ^ 2) * euclidSqFin 3 β := by
      intro i
      have hcs := euclidDot3_cauchy_schwarz_sq (fun j => ((L⁻¹).transpose) i j) β
      simpa [Matrix.mulVec, dotProduct, euclidDot3, euclidSqFin, sq_abs] using hcs
    have hsum := Finset.sum_le_sum (s := univ) fun i _ => hi i
    rw [← Finset.sum_mul] at hsum
    have hnn := euclidSqFin_nonneg 3 β
    unfold euclidSqFin at hsum hnn ⊢
    rw [hMLinvT_def]
    nlinarith only [hsum, hnn]
  have htang_and_spacelike :
      (∀ x_p ∈ frontier H_L ∩ euclidBall3 0 (2 * δ_loc),
        ∀ ν ∈ extNormalCone3 H_L x_p, euclidSqFin 3 ν = 1 →
          ∃ V_xp : Vec3,
            euclidSqFin 3 V_xp ≤ C₁ ^ 2 ∧
            quadForm3 (h_L x_p) V_xp = -1 ∧
            euclidDot3 ν V_xp = 0 ∧
            (∀ z_seq : ℕ → Vec3,
              (∀ k : ℕ, z_seq k ∈ euclidBall3 (x_p + R₀ • ν) R₀) →
              Tendsto z_seq atTop (𝓝 x_p) →
              Tendsto (fun k => V_unit (φ_L (z_seq k))) atTop (𝓝 (L.mulVec V_xp)))) ∧
      (∀ x_p ∈ frontier H_L ∩ euclidBall3 0 (2 * δ_loc),
        ∀ α ∈ extNormalCone3 H (φ_L x_p),
          (1 / (8 * C₁ ^ 2 * M_LinvT)) * euclidSqFin 3 α ≤
            quadForm3 ((h (φ_L x_p))⁻¹) α) := by
    have hpart1 :
        ∀ x_p ∈ frontier H_L ∩ euclidBall3 0 (2 * δ_loc),
          ∀ ν ∈ extNormalCone3 H_L x_p, euclidSqFin 3 ν = 1 →
            ∃ V_xp : Vec3,
              euclidSqFin 3 V_xp ≤ C₁ ^ 2 ∧
              quadForm3 (h_L x_p) V_xp = -1 ∧
              euclidDot3 ν V_xp = 0 ∧
              (∀ z_seq : ℕ → Vec3,
                (∀ k : ℕ, z_seq k ∈ euclidBall3 (x_p + R₀ • ν) R₀) →
                Tendsto z_seq atTop (𝓝 x_p) →
                Tendsto (fun k => V_unit (φ_L (z_seq k))) atTop (𝓝 (L.mulVec V_xp))) := by
      intro x_p ⟨hxp_fr, hxp_2δ⟩ ν hν_cone hν_sq
      have hxp_HL : x_p ∈ H_L := by rw [← hHL_closed.closure_eq]; exact hxp_fr.1
      have hxp_norm := (mem_euclidBall3_iff_norm (by positivity)).mp hxp_2δ
      simp only [sub_zero] at hxp_norm
      have hxp_r2 : x_p ∈ frontier H_L ∩ euclidBall3 0 (r₀ / 2) := by
        refine ⟨hxp_fr, (mem_euclidBall3_iff_norm (by positivity)).mpr ?_⟩
        simp only [sub_zero]
        linarith only [hxp_norm, h4δ_le_R₀, h4R₀_lt, hR₀_pos]
      have htang := ((hfed1 x_p hxp_r2 ν hν_sq).1).mp hν_cone
      have hdisj := (not_mem_of_unit_extNormal_ball_and_ray3 hR₀_pos hν_sq htang).1 hR₀_pos le_rfl
      have hν_norm : euclidNorm3 ν = 1 := by rw [euclidNorm3_eq_sqrt, hν_sq, Real.sqrt_one]
      have hball_sub : euclidBall3 (x_p + R₀ • ν) R₀ ⊆ euclidBall3 0 (2 * r₀) \ H_L := by
        intro z hz
        refine ⟨(mem_euclidBall3_iff_norm (by positivity)).mpr ?_, hdisj z hz⟩
        simp only [sub_zero]
        have hz_c := (mem_euclidBall3_iff_norm hR₀_pos).mp hz
        have h1 := euclidNorm3_triangle z (x_p + R₀ • ν) 0
        have h2 := euclidNorm3_add_le x_p (R₀ • ν)
        rw [euclidNorm3_smul, abs_of_pos hR₀_pos, hν_norm, mul_one] at h2
        simp only [sub_zero] at h1
        linarith only [hz_c, h1, h2, hxp_norm, h4δ_le_R₀, h4R₀_lt, hR₀_pos]
      have hdist_R₀ : euclidNorm3 (x_p - (x_p + R₀ • ν)) = R₀ := by
        have : x_p - (x_p + R₀ • ν) = (-R₀) • ν := by ext i; simp
        rw [this, euclidNorm3_smul, abs_neg, abs_of_pos hR₀_pos, hν_norm, mul_one]
      obtain ⟨V_xp, _, hlim_VL, hV_sq, hV_hL, _, _, _, hdot0⟩ :=
        hball_lim hR₀_pos hball_sub x_p hxp_HL hdist_R₀
      have hdot_ν : euclidDot3 ν V_xp = 0 := by
        have hrew : (x_p + R₀ • ν) - x_p = R₀ • ν := by abel
        rw [hrew] at hdot0
        have hlin : euclidDot3 (R₀ • ν) V_xp = R₀ * euclidDot3 ν V_xp := by
          unfold euclidDot3; simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
        rw [hlin] at hdot0
        exact (mul_eq_zero.mp hdot0).resolve_left (ne_of_gt hR₀_pos)
      have hL_cont : Continuous L.mulVec :=
        continuous_pi fun i => by
          have hfn : (fun v : Vec3 => (L.mulVec v) i) =
              fun v : Vec3 => ∑ j : Fin 3, L i j * v j := by
            ext v; simp [Matrix.mulVec, dotProduct]
          rw [hfn]
          exact continuous_finsetSum univ fun j _ => continuous_const.mul (continuous_apply j)
      refine ⟨V_xp, hV_sq, hV_hL, hdot_ν, fun z_seq hz_in hz_lim => ?_⟩
      have hcomp := (hL_cont.tendsto V_xp).comp (hlim_VL z_seq hz_in hz_lim)
      have hfn_eq : ((L.mulVec) ∘ fun k => V_L (z_seq k)) =
          fun k => V_unit (φ_L (z_seq k)) := by
        ext k i
        dsimp [V_L]
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv L hL, Matrix.one_mulVec]
      rwa [hfn_eq] at hcomp
    refine ⟨hpart1, fun x_p hxp α hα => ?_⟩
    by_cases hα0 : α = 0
    · subst hα0; unfold euclidSqFin quadForm3 bilinForm3; simp
    · let β : Vec3 := L.transpose.mulVec α
      have hβ_cone : β ∈ extNormalCone3 H_L x_p :=
        (mem_extNormalCone3_linearChart_iff hL).mp hα
      have hβ_ne : β ≠ 0 := by
        intro h0; apply hα0
        have := congr_arg (L⁻¹).transpose.mulVec h0
        rwa [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, Matrix.mul_nonsing_inv L hL,
          Matrix.transpose_one, Matrix.one_mulVec, Matrix.mulVec_zero] at this
      have hβ_norm_pos : 0 < euclidNorm3 β :=
        lt_of_le_of_ne (euclidNorm3_nonneg β) fun h0 =>
          hβ_ne ((euclidNorm3_eq_zero_iff β).mp h0.symm)
      let ν : Vec3 := (euclidNorm3 β)⁻¹ • β
      have hν_cone : ν ∈ extNormalCone3 H_L x_p :=
        extNormalCone3_smul hβ_cone (inv_nonneg.mpr hβ_norm_pos.le)
      have hν_sq : euclidSqFin 3 ν = 1 := by
        dsimp [ν]; rw [euclidSq3_smul, ← sq_euclidNorm3']; field_simp [ne_of_gt hβ_norm_pos]
      obtain ⟨V_xp, hV_sq, hV_hL, hdot_ν, _⟩ := hpart1 x_p hxp ν hν_cone hν_sq
      have hV_eta : quadForm3 η V_xp ≤ -7 / 8 := by
        have herr := (heta_both_2δ x_p hxp.2 V_xp).1
        rw [hV_hL] at herr
        have h1 := (abs_le.mp herr).1
        have hC_pos : 0 < C₁ ^ 2 := by
          have : 0 < C₁ := by linarith only [hC₁_ge]
          positivity
        have h2 : (1 / (8 * C₁ ^ 2)) * euclidSqFin 3 V_xp ≤ 1 / 8 := by
          calc (1 / (8 * C₁ ^ 2)) * euclidSqFin 3 V_xp
              ≤ (1 / (8 * C₁ ^ 2)) * C₁ ^ 2 :=
                mul_le_mul_of_nonneg_left hV_sq (by positivity)
            _ = 1 / 8 := by field_simp [ne_of_gt hC_pos]
        linarith only [h1, h2]
      have hν_eta :=
        (minkowski3_spacelike_of_euclid_orth_timelike hC₁_ge hV_eta hV_sq).2 ν hdot_ν
      rw [hν_sq, mul_one] at hν_eta
      have herr_inv := (heta_both_2δ x_p hxp.2 ν).2
      rw [hν_sq, mul_one] at herr_inv
      have hν_hLinv : 1 / (8 * C₁ ^ 2) ≤ quadForm3 ((h_L x_p)⁻¹) ν := by
        have h1 := (abs_le.mp herr_inv).1
        have hsub : (1 / (4 * C₁ ^ 2) : ℝ) - 1 / (8 * C₁ ^ 2) = 1 / (8 * C₁ ^ 2) := by ring
        linarith only [hν_eta, h1, hsub]
      have hβ_eq : β = (euclidNorm3 β) • ν := by
        dsimp [ν]; rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hβ_norm_pos), one_smul]
      have hquad_scale :
          quadForm3 ((h_L x_p)⁻¹) β = euclidSqFin 3 β * quadForm3 ((h_L x_p)⁻¹) ν := by
        conv_lhs => rw [hβ_eq]
        rw [← sq_euclidNorm3']
        unfold quadForm3 bilinForm3
        simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
      have hxp_UL : x_p ∈ U_L := by
        apply hK_3R_sub_UL
        rw [mem_euclidClosedBall3_iff_norm (by positivity)]
        have hn := (mem_euclidBall3_iff_norm (by positivity)).mp hxp.2
        linarith only [hn, h4δ_le_R₀, hR₀_pos]
      have hdet_hxp : IsUnit (h (φ_L x_p)).det :=
        isUnit_iff_ne_zero.mpr
          (ne_of_lt (isLorentzianMatrix3_quotientMetric3 S (hU_amb_erg hxp_UL)).det_neg)
      have hconj := (quadForm3_inv_conj_transpose3 hL hdet_hxp).2 α
      change quadForm3 ((h_L x_p)⁻¹) β = quadForm3 ((h (φ_L x_p))⁻¹) α at hconj
      rw [← hconj, hquad_scale]
      have hβ_ge : (1 / (8 * C₁ ^ 2)) * euclidSqFin 3 β ≤
          euclidSqFin 3 β * quadForm3 ((h_L x_p)⁻¹) ν := by
        have := mul_le_mul_of_nonneg_left hν_hLinv (euclidSqFin_nonneg 3 β)
        linarith only [this]
      have hα_bd := hα_le_β α
      have hC_pos : 0 < C₁ := by linarith only [hC₁_ge]
      have hM_pos : 0 < M_LinvT := by linarith only [hMLinvT_ge1]
      have hscale_α :
          (1 / (8 * C₁ ^ 2 * M_LinvT)) * euclidSqFin 3 α ≤
            (1 / (8 * C₁ ^ 2)) * euclidSqFin 3 β := by
        have hm := mul_le_mul_of_nonneg_left hα_bd
          (by positivity : 0 ≤ 1 / (8 * C₁ ^ 2 * M_LinvT))
        have halg : (1 / (8 * C₁ ^ 2 * M_LinvT)) * (M_LinvT * euclidSqFin 3 β) =
            (1 / (8 * C₁ ^ 2)) * euclidSqFin 3 β := by
          field_simp [ne_of_gt hC_pos, ne_of_gt hM_pos]
        rwa [halg] at hm
      exact hscale_α.trans hβ_ge
  -- Compact reference set `K_ref = {z ∈ euclidClosedBall3 0 (3 * R₀) | euclidDistSet3 H_L z = R₀}`
  let K_3R : Set Vec3 := euclidClosedBall3 0 (3 * R₀)
  have hK_3R_cpt : IsCompact K_3R := isCompact_euclidClosedBall3 0 (3 * R₀)
  have h0_K3R : (0 : Vec3) ∈ K_3R :=
    (mem_euclidClosedBall3_iff_norm (by positivity)).mpr
      (by simp [(euclidNorm3_eq_zero_iff 0).mpr rfl]; positivity)
  have hgΩ : IsSmoothLorentzianMetric4 S.g (stationaryCylinder4 S.Ω₃) :=
    S.vacuum.toIsSmoothLorentzianMetric4
  have hUΩ_open : IsOpen (stationaryCylinder4 S.Ω₃) := isOpen_stationaryCylinder4 S.isOpen_Ω₃
  have hUW_open : IsOpen (stationaryCylinder4 (extDomain3 S P H)) :=
    isOpen_stationaryCylinder4 hadm.W_open
  have hpt_cont : Continuous (fun x : Vec3 => spacetimePoint4 0 (φ_L x)) :=
    (contDiff_spacetimePoint4.comp (contDiff_const.prodMk hφ_cd)).continuous
  have hK3R_maps_Ω : MapsTo (fun x : Vec3 => spacetimePoint4 0 (φ_L x)) K_3R
      (stationaryCylinder4 S.Ω₃) := fun x hx =>
    (mem_stationaryCylinder4_spacetimePoint4 S.Ω₃ 0 (φ_L x)).mpr
      (S.Q_sub_Ω₃ (hU_amb_erg (hK_3R_sub_UL hx)).1)
  -- Maximum `M_c ≥ 1` of `kostantCoeffBound4` and `M_ginv ≥ 1` of `(g⁻¹)` and `∂(g⁻¹)` on `K_3R`
  have hMc_cont : ContinuousOn
      (fun x : Vec3 => kostantCoeffBound4 S.g (spacetimePoint4 0 (φ_L x))) K_3R :=
    (continuousOn_kostantCoeffBound4 hgΩ).comp hpt_cont.continuousOn hK3R_maps_Ω
  obtain ⟨x_mc, hx_mc_K, hmc_max⟩ := hK_3R_cpt.exists_isMaxOn ⟨0, h0_K3R⟩ hMc_cont
  let M_c : ℝ := kostantCoeffBound4 S.g (spacetimePoint4 0 (φ_L x_mc))
  have hMc_ge1 : 1 ≤ M_c := one_le_kostantCoeffBound4 _ _
  have hdet_ne_Ω : ∀ y ∈ stationaryCylinder4 S.Ω₃, (S.g y).det ≠ 0 :=
    fun y hy => ne_of_lt (S.vacuum.lorentzian y hy).det_neg
  have hginv_cd : ∀ μ ν : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun y => (S.g y)⁻¹ μ ν) (stationaryCylinder4 S.Ω₃) :=
    fun μ ν y hy => (contDiffAt_matrix_inv_entry4
      (fun a b => (S.vacuum.smooth a b).contDiffAt (hUΩ_open.mem_nhds hy))
      (hdet_ne_Ω y hy) μ ν).contDiffWithinAt
  let ginv_env : Vec3 → ℝ := fun x =>
    1 + ∑ μ : Fin 4, ∑ ν : Fin 4,
      (|(S.g (spacetimePoint4 0 (φ_L x)))⁻¹ μ ν| +
       ∑ u : Fin 4, |pderiv4 u (fun y => (S.g y)⁻¹ μ ν) (spacetimePoint4 0 (φ_L x))|)
  have hginv_cont : ContinuousOn ginv_env K_3R := by
    refine continuousOn_const.add (continuousOn_finsetSum univ fun μ _ =>
      continuousOn_finsetSum univ fun ν _ => ?_)
    have hc0 : ContinuousOn (fun x => |(S.g (spacetimePoint4 0 (φ_L x)))⁻¹ μ ν|) K_3R :=
      ((hginv_cd μ ν).continuousOn.comp hpt_cont.continuousOn hK3R_maps_Ω).abs
    have hc1 : ContinuousOn
        (fun x => ∑ u : Fin 4,
          |pderiv4 u (fun y => (S.g y)⁻¹ μ ν) (spacetimePoint4 0 (φ_L x))|) K_3R :=
      continuousOn_finsetSum univ fun u _ =>
        (((contDiffOn_pderiv4_top u hUΩ_open (hginv_cd μ ν)).continuousOn).comp
          hpt_cont.continuousOn hK3R_maps_Ω).abs
    exact hc0.add hc1
  obtain ⟨x_gi, _, hgi_max⟩ := hK_3R_cpt.exists_isMaxOn ⟨0, h0_K3R⟩ hginv_cont
  let M_ginv : ℝ := ginv_env x_gi
  have hMginv_ge1 : 1 ≤ M_ginv := by
    dsimp [M_ginv, ginv_env]
    have : 0 ≤ ∑ μ : Fin 4, ∑ ν : Fin 4,
        (|(S.g (spacetimePoint4 0 (φ_L x_gi)))⁻¹ μ ν| +
         ∑ u : Fin 4, |pderiv4 u (fun y => (S.g y)⁻¹ μ ν) (spacetimePoint4 0 (φ_L x_gi))|) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    linarith only [this]
  have hginv_entry_le : ∀ x ∈ K_3R, ∀ μ ν : Fin 4,
      |(S.g (spacetimePoint4 0 (φ_L x)))⁻¹ μ ν| ≤ M_ginv ∧
      ∀ u : Fin 4,
        |pderiv4 u (fun y => (S.g y)⁻¹ μ ν) (spacetimePoint4 0 (φ_L x))| ≤ M_ginv := by
    intro x hx μ ν
    have hle := hgi_max hx
    have hpair :
        |(S.g (spacetimePoint4 0 (φ_L x)))⁻¹ μ ν| +
          (∑ u : Fin 4, |pderiv4 u (fun y => (S.g y)⁻¹ μ ν) (spacetimePoint4 0 (φ_L x))|) ≤
        M_ginv := by
      have h1 := Finset.single_le_sum
        (f := fun ν' : Fin 4 =>
          |(S.g (spacetimePoint4 0 (φ_L x)))⁻¹ μ ν'| +
          ∑ u : Fin 4, |pderiv4 u (fun y => (S.g y)⁻¹ μ ν') (spacetimePoint4 0 (φ_L x))|)
        (fun _ _ => add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _))
        (Finset.mem_univ ν)
      have h2 := Finset.single_le_sum
        (f := fun μ' : Fin 4 => ∑ ν' : Fin 4,
          (|(S.g (spacetimePoint4 0 (φ_L x)))⁻¹ μ' ν'| +
           ∑ u : Fin 4, |pderiv4 u (fun y => (S.g y)⁻¹ μ' ν') (spacetimePoint4 0 (φ_L x))|))
        (fun _ _ => Finset.sum_nonneg fun _ _ =>
          add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _))
        (Finset.mem_univ μ)
      dsimp [M_ginv, ginv_env] at hle ⊢
      linarith only [h1, h2, hle]
    have hs_nn : 0 ≤ ∑ u : Fin 4,
        |pderiv4 u (fun y => (S.g y)⁻¹ μ ν) (spacetimePoint4 0 (φ_L x))| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    refine ⟨by linarith only [hpair, hs_nn], fun u => ?_⟩
    have hu1 := Finset.single_le_sum
      (f := fun u' : Fin 4 => |pderiv4 u' (fun y => (S.g y)⁻¹ μ ν) (spacetimePoint4 0 (φ_L x))|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ u)
    have ha_nn := abs_nonneg ((S.g (spacetimePoint4 0 (φ_L x)))⁻¹ μ ν)
    linarith only [hpair, hu1, ha_nn]
  -- Nonempty compact reference shell `K_ref = {z ∈ K_3R | euclidDistSet3 H_L z = R₀} ⊆ U_L \ H_L`
  let K_ref : Set Vec3 := {z ∈ K_3R | euclidDistSet3 H_L z = R₀}
  have hd_HL_cont : Continuous (euclidDistSet3 H_L) := by
    rw [Metric.continuous_iff]
    intro x ε hε
    refine ⟨ε / 3, by positivity, fun y hy => ?_⟩
    rw [Real.dist_eq]
    have hlip := euclidDistSet3_lipschitz hHL_closed h0_HL y x
    have hnorm := euclidNorm3_le_two_mul_norm_pi (y - x)
    rw [dist_eq_norm] at hy
    linarith only [hlip, hnorm, hy, hε]
  have hK_ref_cpt : IsCompact K_ref :=
    hK_3R_cpt.inter_right (isClosed_eq hd_HL_cont continuous_const)
  obtain ⟨ν₀_0, hν₀_cone, hν₀_sq⟩ :=
    hfed2 0 ⟨h0_frHL, (mem_euclidBall3_iff_norm (by positivity)).mpr
      (by simp [(euclidNorm3_eq_zero_iff 0).mpr rfl]; positivity)⟩
  have hν₀_norm : euclidNorm3 ν₀_0 = 1 := by rw [euclidNorm3_eq_sqrt, hν₀_sq, Real.sqrt_one]
  let z_ref0 : Vec3 := R₀ • ν₀_0
  have hz_ref0_mem : z_ref0 ∈ K_ref := by
    refine ⟨(mem_euclidClosedBall3_iff_norm (by positivity)).mpr ?_, ?_⟩
    · simp only [sub_zero, z_ref0, euclidNorm3_smul, abs_of_pos hR₀_pos, hν₀_norm, mul_one]
      linarith only [hR₀_pos]
    · obtain ⟨⟨p_n, hp_nH, hp_nd⟩, hle_n, _⟩ :=
        exists_euclid_nearest_of_isClosed hHL_closed h0_HL z_ref0
      refine le_antisymm ?_ ?_
      · have h0_le := hle_n 0 h0_HL
        simpa only [zero_sub, euclidNorm3_neg, z_ref0, euclidNorm3_smul, abs_of_pos hR₀_pos,
          hν₀_norm, mul_one] using h0_le
      · rw [← hp_nd]
        have htang0 := ((hfed1 0 ⟨h0_frHL, (mem_euclidBall3_iff_norm (by positivity)).mpr
          (by simp [(euclidNorm3_eq_zero_iff 0).mpr rfl]; positivity)⟩ ν₀_0 hν₀_sq).1).mp hν₀_cone
        have hsq := htang0 p_n hp_nH
        rw [zero_add, ← sq_euclidNorm3'] at hsq
        exact nonneg_le_nonneg_of_sq_le_sq (euclidNorm3_nonneg _) (by linarith only [hsq])
  have hK_ref_notH : ∀ z ∈ K_ref, z ∉ H_L := by
    intro z ⟨_, hdz⟩ hzH
    have hle := (exists_euclid_nearest_of_isClosed hHL_closed h0_HL z).2.1 z hzH
    rw [hdz, sub_self, (euclidNorm3_eq_zero_iff 0).mpr rfl] at hle
    linarith only [hle, hR₀_pos]
  have hUL_sdiff_Wplus : ∀ z ∈ U_L \ H_L, φ_L z ∈ extDomain3 S P H ∩ S.openErgoregion3 := by
    intro z ⟨hzU, hznotH⟩
    have hqs : φ_L z ∈ U_amb \ H := ⟨hzU, hznotH⟩
    have hqW : φ_L z ∈ extDomain3 S P H := (by rwa [hU_amb_sdiff] at hqs : _ ∈ U_amb ∩ _).2
    exact ⟨hqW, hU_amb_erg hzU⟩
  have hgW : IsSmoothLorentzianMetric4 S.g (stationaryCylinder4 (extDomain3 S P H)) :=
    ⟨hUW_open,
     fun a b => (S.vacuum.smooth a b).mono fun _ hx => S.Q_sub_Ω₃ (hadm.W_sub_Q hx),
     fun y hy => S.vacuum.lorentzian y (S.Q_sub_Ω₃ (hadm.W_sub_Q hy))⟩
  obtain ⟨hξW_cd, hFW_cd⟩ := contDiffOn_killingJet4 hgW hpflow.killing
  have hKref_maps_UW : MapsTo (fun z : Vec3 => spacetimePoint4 0 (φ_L z)) K_ref
      (stationaryCylinder4 (extDomain3 S P H)) := fun z hz =>
    (mem_stationaryCylinder4_spacetimePoint4 _ 0 (φ_L z)).mpr
      (hUL_sdiff_Wplus z ⟨hK_3R_sub_UL hz.1, hK_ref_notH z hz⟩).1
  have hKref_maps_Wplus : MapsTo φ_L K_ref (extDomain3 S P H ∩ S.openErgoregion3) :=
    fun z hz => hUL_sdiff_Wplus z ⟨hK_3R_sub_UL hz.1, hK_ref_notH z hz⟩
  have hjetSq_cont_Kref :
      ContinuousOn (fun z : Vec3 => killJetSq4 (killingJetSlice3 S Z (φ_L z))) K_ref := by
    unfold killJetSq4 killingJetSlice3
    exact (continuousOn_finsetSum univ fun b _ =>
      (((hξW_cd b).continuousOn.comp hpt_cont.continuousOn hKref_maps_UW).pow 2)).add
      (continuousOn_finsetSum univ fun a _ =>
        continuousOn_finsetSum univ fun b _ =>
          (((hFW_cd a b).continuousOn.comp hpt_cont.continuousOn hKref_maps_UW).pow 2))
  have hρ_cont_Kref : ContinuousOn (fun z : Vec3 => ρ (φ_L z)) K_ref :=
    hρ_cd.continuousOn.comp hφ_cd.continuous.continuousOn hKref_maps_Wplus
  obtain ⟨z_jmax, _, hj_max⟩ := hK_ref_cpt.exists_isMaxOn ⟨z_ref0, hz_ref0_mem⟩ hjetSq_cont_Kref
  obtain ⟨z_ρmin, hz_ρmin_K, hρ_min⟩ :=
    hK_ref_cpt.exists_isMinOn ⟨z_ref0, hz_ref0_mem⟩ hρ_cont_Kref
  obtain ⟨z_ρmax, _, hρ_max⟩ :=
    hK_ref_cpt.exists_isMaxOn ⟨z_ref0, hz_ref0_mem⟩ hρ_cont_Kref
  let B_ref : ℝ := 1 + killJetSq4 (killingJetSlice3 S Z (φ_L z_jmax))
  have hBref_ge1 : 1 ≤ B_ref := by
    dsimp [B_ref]; linarith only [killJetSq4_nonneg (killingJetSlice3 S Z (φ_L z_jmax))]
  let ρ_min : ℝ := ρ (φ_L z_ρmin)
  let ρ_max : ℝ := ρ (φ_L z_ρmax)
  have hρmin_pos : 0 < ρ_min := (hρ_props (φ_L z_ρmin) (hKref_maps_Wplus hz_ρmin_K)).1
  have hρmax_pos : 0 < ρ_max := lt_of_lt_of_le hρmin_pos (hρ_min hz_ref0_mem |>.trans (hρ_max hz_ref0_mem))
  -- Matrix norm `M_L ≥ 1` of `L` and uniform envelope constants `B_J, C_loc, c_loc`
  let M_L : ℝ := 1 + ∑ i : Fin 3, ∑ j : Fin 3, |L i j|
  have hML_ge1 : 1 ≤ M_L := by
    dsimp [M_L]
    have : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, |L i j| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith only [this]
  let B_J : ℝ := Real.sqrt (Real.exp (2000 * M_L * M_c * R₀) * B_ref) + 1
  have hBJ_ge1 : 1 ≤ B_J := by dsimp [B_J]; linarith only [Real.sqrt_nonneg (Real.exp (2000 * M_L * M_c * R₀) * B_ref)]
  let C_loc : ℝ := 100 * M_ginv * M_c * B_J
  have hCloc_def : C_loc = 100 * M_ginv * M_c * B_J := rfl
  have hMgm_ge1 : 1 ≤ M_ginv * M_c := one_le_mul_of_one_le_of_one_le hMginv_ge1 hMc_ge1
  have hMgb_ge1 : 1 ≤ M_ginv * B_J := one_le_mul_of_one_le_of_one_le hMginv_ge1 hBJ_ge1
  have hMmb_ge1 : 1 ≤ M_c * B_J := one_le_mul_of_one_le_of_one_le hMc_ge1 hBJ_ge1
  have hMgmb_ge1 : 1 ≤ M_ginv * M_c * B_J := one_le_mul_of_one_le_of_one_le hMgm_ge1 hBJ_ge1
  have hgb_le_gmb : M_ginv * B_J ≤ M_ginv * M_c * B_J := by
    have h1 := mul_le_mul_of_nonneg_left hMc_ge1 (by linarith only [hMgb_ge1] : 0 ≤ M_ginv * B_J)
    linarith only [h1, (by ring : (M_ginv * B_J) * 1 = M_ginv * B_J),
      (by ring : (M_ginv * B_J) * M_c = M_ginv * M_c * B_J)]
  have hmb_le_gmb : M_c * B_J ≤ M_ginv * M_c * B_J := by
    have h1 := mul_le_mul_of_nonneg_right hMginv_ge1 (by linarith only [hMmb_ge1] : 0 ≤ M_c * B_J)
    linarith only [h1, (by ring : 1 * (M_c * B_J) = M_c * B_J),
      (by ring : M_ginv * (M_c * B_J) = M_ginv * M_c * B_J)]
  have hCloc_ge1 : 1 ≤ C_loc := by
    rw [hCloc_def]; linarith only [hMgmb_ge1]
  let c_ρ1 : ℝ := Real.exp (-3 * M_L * C₁ * R₀) * ρ_min
  let c_ρ2 : ℝ := (Real.exp (3 * M_L * C₁ * R₀) * ρ_max)⁻¹
  let c_sp : ℝ := 1 / (8 * C₁ ^ 2 * M_LinvT)
  let c_loc : ℝ := min (min 1 c_sp) (min c_ρ1 c_ρ2)
  have hc_loc_pos : 0 < c_loc := by
    have hc_sp_pos : 0 < c_sp := by
      dsimp [c_sp]
      have : 0 < C₁ := by linarith only [hC₁_ge]
      have : 0 < M_LinvT := by linarith only [hMLinvT_ge1]
      positivity
    have hc_ρ1_pos : 0 < c_ρ1 := mul_pos (Real.exp_pos _) hρmin_pos
    have hc_ρ2_pos : 0 < c_ρ2 := inv_pos.mpr (mul_pos (Real.exp_pos _) hρmax_pos)
    exact lt_min (lt_min zero_lt_one hc_sp_pos) (lt_min hc_ρ1_pos hc_ρ2_pos)
  have hc_loc_le1 : c_loc ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  -- Verify `C¹` and `ρ` bounds on `euclidBall3 0 R₀ \ H_L` via 1D Gronwall along normal rays
  have hbounds_R₀ : ∀ x ∈ euclidBall3 0 R₀ \ H_L,
      killJetSq4 (killingJetSlice3 S Z (φ_L x)) ≤ B_J ^ 2 ∧
      killJetSq4 (killingJetSlice3 S Z (φ_L x)) ≤ C_loc ^ 2 ∧
      (∀ μ : Fin 4, |Z (spacetimePoint4 0 (φ_L x)) μ| ≤ C_loc) ∧
      (∀ i : Fin 3, ∀ μ : Fin 4,
        |pderiv3 i (fun y => Z (spacetimePoint4 0 y) μ) (φ_L x)| ≤ C_loc) ∧
      (∀ μ ν : Fin 4, |pderiv4 μ (fun z => Z z ν) (spacetimePoint4 0 (φ_L x))| ≤ C_loc) ∧
      (∀ i : Fin 3, ∀ b : Fin 4,
        |pderiv3 i (fun y => (killingJetSlice3 S Z y).1 b) (φ_L x)| ≤ C_loc) ∧
      (∀ i : Fin 3, ∀ a b : Fin 4,
        |pderiv3 i (fun y => (killingJetSlice3 S Z y).2 a b) (φ_L x)| ≤ C_loc) ∧
      c_loc ≤ ρ (φ_L x) ∧ ρ (φ_L x) ≤ c_loc⁻¹ := by
    intro x ⟨hxB, hxnotH⟩
    have hx_norm := (mem_euclidBall3_iff_norm hR₀_pos).mp hxB
    simp only [sub_zero] at hx_norm
    obtain ⟨p, ν, d, hp_HL, hp_fr, hd_pos, hd_le_x, _, hν_sq, hν_cone, hx_eq⟩ :=
      frontier_and_unit_normal_of_nearest_proj3 hHL_closed h0_HL hxnotH
    simp only [sub_zero] at hd_le_x
    have hd_lt_R₀ : d < R₀ := hd_le_x.trans_lt hx_norm
    have hν_norm : euclidNorm3 ν = 1 := by rw [euclidNorm3_eq_sqrt, hν_sq, Real.sqrt_one]
    have hp_norm_lt : euclidNorm3 p < 2 * R₀ := by
      have hp_eq : p = x - d • ν := by rw [hx_eq]; abel
      rw [hp_eq]
      have h1 := euclidNorm3_add_le x (-(d • ν))
      rw [euclidNorm3_neg, euclidNorm3_smul, abs_of_pos hd_pos, hν_norm, mul_one] at h1
      have hsub : x - d • ν = x + -(d • ν) := sub_eq_add_neg x (d • ν)
      rw [hsub]
      linarith only [h1, hx_norm, hd_lt_R₀]
    have hp_r2 : p ∈ frontier H_L ∩ euclidBall3 0 (r₀ / 2) := by
      refine ⟨hp_fr, (mem_euclidBall3_iff_norm (by positivity)).mpr ?_⟩
      simp only [sub_zero]; linarith only [hp_norm_lt, h4R₀_lt]
    have htang_p := ((hfed1 p hp_r2 ν hν_sq).1).mp hν_cone
    have hray_notH := (not_mem_of_unit_extNormal_ball_and_ray3 hR₀_pos hν_sq htang_p).2
    let z_end : Vec3 := p + R₀ • ν
    have hzend_Kref : z_end ∈ K_ref := by
      refine ⟨(mem_euclidClosedBall3_iff_norm (by positivity)).mpr ?_, ?_⟩
      · simp only [sub_zero]
        have h1 := euclidNorm3_add_le p (R₀ • ν)
        rw [euclidNorm3_smul, abs_of_pos hR₀_pos, hν_norm, mul_one] at h1
        linarith only [h1, hp_norm_lt]
      · obtain ⟨⟨p_n, hp_nH, hp_nd⟩, hle_n, _⟩ :=
          exists_euclid_nearest_of_isClosed hHL_closed h0_HL z_end
        refine le_antisymm ?_ ?_
        · have hp_le := hle_n p hp_HL
          have : p - z_end = (-R₀) • ν := by dsimp [z_end]; ext i; simp
          rw [this, euclidNorm3_smul, abs_neg, abs_of_pos hR₀_pos, hν_norm, mul_one] at hp_le
          exact hp_le
        · rw [← hp_nd]
          have hsq := htang_p p_n hp_nH
          rw [← sq_euclidNorm3'] at hsq
          exact nonneg_le_nonneg_of_sq_le_sq (euclidNorm3_nonneg _) (by linarith only [hsq])
    have hray_K3R_sdiff : ∀ t ∈ uIcc R₀ d,
        p + t • ν ∈ K_3R ∧ p + t • ν ∉ H_L := by
      intro t ht
      rw [uIcc_of_ge hd_lt_R₀.le] at ht
      refine ⟨(mem_euclidClosedBall3_iff_norm (by positivity)).mpr ?_,
        hray_notH t ⟨lt_of_lt_of_le hd_pos ht.1, ht.2⟩⟩
      simp only [sub_zero]
      have h1 := euclidNorm3_add_le p (t • ν)
      rw [euclidNorm3_smul, abs_of_pos (lt_of_lt_of_le hd_pos ht.1), hν_norm, mul_one] at h1
      linarith only [h1, hp_norm_lt, ht.2]
    -- 1D Kostant Gronwall along `γ(t) = spacetimePoint4 0 (φ_L (p + t • ν))` from `R₀` to `d`
    let γ : ℝ → Vec4 := fun t => spacetimePoint4 0 (φ_L (p + t • ν))
    let v_L : Vec4 := Fin.cases 0 (fun i => (L.mulVec ν) i)
    obtain ⟨hγ_hd, hvL_le⟩ := linear_chart_normal_ray q₀ L p hν_norm
    have hgron := kostant_ode_gronwall_uIcc
      (g := S.g) (γ := γ) (γ' := fun _ => v_L)
      (J := fun t => killingJet4 S.g Z (γ t))
      (t₀ := R₀) (t₁ := d) (M_c := M_c) (V_max := M_L)
      (fun t ht => hmc_max (hray_K3R_sdiff t ht).1)
      (by linarith only [hML_ge1])
      (fun _ _ => hvL_le)
      (fun t ht b => (killingJet4_hasDerivAt_curve hgW hpflow.killing
        ((mem_stationaryCylinder4_spacetimePoint4 _ 0 _).mpr
          (hUL_sdiff_Wplus _ ⟨hK_3R_sub_UL (hray_K3R_sdiff t ht).1,
            (hray_K3R_sdiff t ht).2⟩).1) (hγ_hd t)).1 b)
      (fun t ht a b => (killingJet4_hasDerivAt_curve hgW hpflow.killing
        ((mem_stationaryCylinder4_spacetimePoint4 _ 0 _).mpr
          (hUL_sdiff_Wplus _ ⟨hK_3R_sub_UL (hray_K3R_sdiff t ht).1,
            (hray_K3R_sdiff t ht).2⟩).1) (hγ_hd t)).2 a b)
    have hγd : γ d = spacetimePoint4 0 (φ_L x) := by dsimp [γ]; rw [← hx_eq]
    have hγR₀ : γ R₀ = spacetimePoint4 0 (φ_L z_end) := rfl
    rw [hγd, hγR₀] at hgron
    have hd_sub_le : |d - R₀| ≤ R₀ := by
      rw [abs_of_neg (sub_neg.mpr hd_lt_R₀)]; linarith only [hd_pos]
    have hexp_mono : Real.exp ((2000 * M_L * M_c) * |d - R₀|) ≤
        Real.exp (2000 * M_L * M_c * R₀) :=
      Real.exp_le_exp.mpr (by
        have hpos : 0 ≤ 2000 * M_L * M_c := by
          have : 0 ≤ M_L := by linarith only [hML_ge1]
          have : 0 ≤ M_c := by linarith only [hMc_ge1]
          positivity
        nlinarith only [hd_sub_le, hpos])
    have hj_end_le : killJetSq4 (killingJetSlice3 S Z (φ_L z_end)) ≤ B_ref := by
      have h1 : killJetSq4 (killingJetSlice3 S Z (φ_L z_end)) ≤
          killJetSq4 (killingJetSlice3 S Z (φ_L z_jmax)) := hj_max hzend_Kref
      have hBref_def : B_ref = 1 + killJetSq4 (killingJetSlice3 S Z (φ_L z_jmax)) := rfl
      rw [hBref_def]; linarith only [h1]
    have hjet_le_BJ2 : killJetSq4 (killingJetSlice3 S Z (φ_L x)) ≤ B_J ^ 2 := by
      have h1 : killJetSq4 (killingJetSlice3 S Z (φ_L x)) ≤
          Real.exp (2000 * M_L * M_c * R₀) * B_ref :=
        hgron.trans (mul_le_mul hexp_mono hj_end_le (killJetSq4_nonneg _) (Real.exp_pos _).le)
      have h2 : Real.exp (2000 * M_L * M_c * R₀) * B_ref ≤ B_J ^ 2 := by
        have hnn : 0 ≤ Real.exp (2000 * M_L * M_c * R₀) * B_ref :=
          mul_nonneg (Real.exp_pos _).le (by linarith only [hBref_ge1])
        have hsq := Real.sq_sqrt hnn
        have hBJ_def : B_J = Real.sqrt (Real.exp (2000 * M_L * M_c * R₀) * B_ref) + 1 := rfl
        rw [hBJ_def]
        have hs_nn := Real.sqrt_nonneg (Real.exp (2000 * M_L * M_c * R₀) * B_ref)
        nlinarith only [hsq, hs_nn]
      exact h1.trans h2
    have hBJ_le_Cloc : B_J ≤ C_loc := by
      have h1 : B_J ≤ (M_ginv * M_c) * B_J :=
        le_mul_of_one_le_left (by linarith only [hBJ_ge1]) hMgm_ge1
      rw [hCloc_def]; linarith only [h1, hMgmb_ge1]
    have hjet_le_Cloc2 : killJetSq4 (killingJetSlice3 S Z (φ_L x)) ≤ C_loc ^ 2 :=
      hjet_le_BJ2.trans (sq_le_sq' (by linarith only [hBJ_ge1, hBJ_le_Cloc]) hBJ_le_Cloc)
    -- `C⁰` and `C¹` bounds on `Z` and `killingJetSlice3 S Z` at `q = φ_L x`
    let q : Vec3 := φ_L x
    let x₄ : Vec4 := spacetimePoint4 0 q
    have hx_K3R : x ∈ K_3R :=
      (mem_euclidClosedBall3_iff_norm (by positivity)).mpr
        (by simp only [sub_zero]; linarith only [hx_norm, hR₀_pos])
    have hq_Wplus := hUL_sdiff_Wplus x ⟨hK_3R_sub_UL hx_K3R, hxnotH⟩
    have hx₄_UW : x₄ ∈ stationaryCylinder4 (extDomain3 S P H) :=
      (mem_stationaryCylinder4_spacetimePoint4 _ 0 q).mpr hq_Wplus.1
    have hx₄_UΩ : x₄ ∈ stationaryCylinder4 S.Ω₃ :=
      (mem_stationaryCylinder4_spacetimePoint4 _ 0 q).mpr (S.Q_sub_Ω₃ hq_Wplus.2.1)
    have hdet_x₄ : IsUnit (S.g x₄).det := isUnit_iff_ne_zero.mpr (hdet_ne_Ω x₄ hx₄_UΩ)
    have hsqrt_BJ : Real.sqrt (killJetSq4 (killingJet4 S.g Z x₄)) ≤ B_J :=
      (Real.sqrt_le_sqrt hjet_le_BJ2).trans_eq (Real.sqrt_sq (by linarith only [hBJ_ge1]))
    have hξ_le_BJ : ∀ p_idx : Fin 4, |(killingJet4 S.g Z x₄).1 p_idx| ≤ B_J := fun p_idx => by
      have h1 : ((killingJet4 S.g Z x₄).1 p_idx) ^ 2 ≤ killJetSq4 (killingJet4 S.g Z x₄) := by
        unfold killJetSq4
        have ha := Finset.single_le_sum
          (f := fun p' : Fin 4 => ((killingJet4 S.g Z x₄).1 p') ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ p_idx)
        have hb : 0 ≤ ∑ a' : Fin 4, ∑ b' : Fin 4, ((killingJet4 S.g Z x₄).2 a' b') ^ 2 :=
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
        linarith only [ha, hb]
      rw [← Real.sqrt_sq_eq_abs]
      exact (Real.sqrt_le_sqrt h1).trans hsqrt_BJ
    have hZ0_bd : ∀ μ : Fin 4, |Z x₄ μ| ≤ C_loc := fun μ => by
      rw [← vecFromKillJet4_killingJet4 S.g Z hdet_x₄]
      unfold vecFromKillJet4
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hp_bd : ∀ ν : Fin 4,
          |(S.g x₄)⁻¹ μ ν * (killingJet4 S.g Z x₄).1 ν| ≤ M_ginv * B_J := fun ν => by
        rw [abs_mul]
        exact mul_le_mul (hginv_entry_le x hx_K3R μ ν).1 (hξ_le_BJ ν)
          (abs_nonneg _) (by linarith only [hMginv_ge1])
      have hs := Finset.sum_le_sum (s := univ) fun ν _ => hp_bd ν
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat] at hs
      rw [hCloc_def]
      linarith only [hs, hgb_le_gmb, hMgmb_ge1]
    have hbas_le1 : ∀ u v : Fin 4, |basisVec4 u v| ≤ 1 := fun u v => by
      unfold basisVec4; split_ifs <;> norm_num
    have hmc_x₄ : kostantCoeffBound4 S.g x₄ ≤ M_c := hmc_max hx_K3R
    have hpJ_bd :
        (∀ i : Fin 3, ∀ b : Fin 4,
          |pderiv3 i (fun y => (killingJetSlice3 S Z y).1 b) q| ≤ C_loc) ∧
        (∀ i : Fin 3, ∀ a b : Fin 4,
          |pderiv3 i (fun y => (killingJetSlice3 S Z y).2 a b) q| ≤ C_loc) := by
      refine ⟨fun i b => ?_, fun i a b => ?_⟩
      · have hd1 : DifferentiableAt ℝ (fun y => (killingJet4 S.g Z y).1 b) x₄ :=
          (((hξW_cd b).contDiffAt (hUW_open.mem_nhds hx₄_UW)).of_le
            (by simp)).differentiableAt one_ne_zero
        rw [show (fun y => (killingJetSlice3 S Z y).1 b) =
            fun y => (killingJet4 S.g Z (spacetimePoint4 0 y)).1 b from rfl,
          pderiv3_slice0_eq_pderiv4_succ hUW_open hx₄_UW hd1 i,
          (killingJet4_pderiv4_eq hgW hpflow.killing hx₄_UW i.succ).1 b]
        have h1 := (kostantTransportOp4_bounds hmc_x₄ zero_le_one (hbas_le1 i.succ)
          (killingJet4 S.g Z x₄)).1 b
        have h2 : 20 * 1 * M_c * Real.sqrt (killJetSq4 (killingJet4 S.g Z x₄)) ≤ 20 * (M_c * B_J) := by
          have hm := mul_le_mul_of_nonneg_left hsqrt_BJ (by linarith only [hMc_ge1] : 0 ≤ 20 * M_c)
          linarith only [hm, (by ring : 20 * 1 * M_c * Real.sqrt (killJetSq4 (killingJet4 S.g Z x₄)) =
            (20 * M_c) * Real.sqrt (killJetSq4 (killingJet4 S.g Z x₄))),
            (by ring : (20 * M_c) * B_J = 20 * (M_c * B_J))]
        rw [hCloc_def]
        linarith only [h1, h2, hmb_le_gmb, hMgmb_ge1]
      · have hd2 : DifferentiableAt ℝ (fun y => (killingJet4 S.g Z y).2 a b) x₄ :=
          (((hFW_cd a b).contDiffAt (hUW_open.mem_nhds hx₄_UW)).of_le
            (by simp)).differentiableAt one_ne_zero
        rw [show (fun y => (killingJetSlice3 S Z y).2 a b) =
            fun y => (killingJet4 S.g Z (spacetimePoint4 0 y)).2 a b from rfl,
          pderiv3_slice0_eq_pderiv4_succ hUW_open hx₄_UW hd2 i,
          (killingJet4_pderiv4_eq hgW hpflow.killing hx₄_UW i.succ).2 a b]
        have h1 := (kostantTransportOp4_bounds hmc_x₄ zero_le_one (hbas_le1 i.succ)
          (killingJet4 S.g Z x₄)).2.1 a b
        have h2 : 48 * 1 * M_c * Real.sqrt (killJetSq4 (killingJet4 S.g Z x₄)) ≤ 48 * (M_c * B_J) := by
          have hm := mul_le_mul_of_nonneg_left hsqrt_BJ (by linarith only [hMc_ge1] : 0 ≤ 48 * M_c)
          linarith only [hm, (by ring : 48 * 1 * M_c * Real.sqrt (killJetSq4 (killingJet4 S.g Z x₄)) =
            (48 * M_c) * Real.sqrt (killJetSq4 (killingJet4 S.g Z x₄))),
            (by ring : (48 * M_c) * B_J = 48 * (M_c * B_J))]
        rw [hCloc_def]
        linarith only [h1, h2, hmb_le_gmb, hMgmb_ge1]
    have hpZ4_bd : ∀ u ν : Fin 4, |pderiv4 u (fun z => Z z ν) x₄| ≤ C_loc := by
      intro u ν
      refine Fin.cases ?_ ?_ u
      · rw [hpZ0_stat q hq_Wplus.1 ν, abs_zero]; linarith only [hCloc_ge1]
      · intro i
        have hev : (fun z => Z z ν) =ᶠ[𝓝 x₄]
            fun z => ∑ p_idx : Fin 4, (S.g z)⁻¹ ν p_idx * (killingJet4 S.g Z z).1 p_idx := by
          filter_upwards [hUW_open.mem_nhds hx₄_UW] with z hz
          have hz_det : IsUnit (S.g z).det :=
            isUnit_iff_ne_zero.mpr (ne_of_lt (hgW.lorentzian z hz).det_neg)
          exact (congr_fun (vecFromKillJet4_killingJet4 S.g Z hz_det) ν).symm
        rw [pderiv4_eq_of_eventuallyEq hev i.succ]
        have hgi_d : ∀ p_idx : Fin 4, DifferentiableAt ℝ (fun z => (S.g z)⁻¹ ν p_idx) x₄ :=
          fun p_idx => (((hginv_cd ν p_idx).contDiffAt (hUΩ_open.mem_nhds hx₄_UΩ)).of_le
            (by simp)).differentiableAt one_ne_zero
        have hξ_d : ∀ p_idx : Fin 4, DifferentiableAt ℝ (fun z => (killingJet4 S.g Z z).1 p_idx) x₄ :=
          fun p_idx => (((hξW_cd p_idx).contDiffAt (hUW_open.mem_nhds hx₄_UW)).of_le
            (by simp)).differentiableAt one_ne_zero
        rw [pderiv4_sum univ (fun p_idx _ => (hgi_d p_idx).fun_mul (hξ_d p_idx)) i.succ]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hterm : ∀ p_idx : Fin 4,
            |pderiv4 i.succ (fun z => (S.g z)⁻¹ ν p_idx * (killingJet4 S.g Z z).1 p_idx) x₄| ≤
              21 * M_ginv * M_c * B_J := fun p_idx => by
          rw [pderiv4_mul (hgi_d p_idx) (hξ_d p_idx) i.succ,
            (killingJet4_pderiv4_eq hgW hpflow.killing hx₄_UW i.succ).1 p_idx]
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul]
          have h1 : |pderiv4 i.succ (fun z => (S.g z)⁻¹ ν p_idx) x₄| *
              |(killingJet4 S.g Z x₄).1 p_idx| ≤ M_ginv * B_J :=
            mul_le_mul ((hginv_entry_le x hx_K3R ν p_idx).2 i.succ) (hξ_le_BJ p_idx)
              (abs_nonneg _) (by linarith only [hMginv_ge1])
          have h2_raw := (kostantTransportOp4_bounds hmc_x₄ zero_le_one (hbas_le1 i.succ)
            (killingJet4 S.g Z x₄)).1 p_idx
          have h2_step : |(kostantTransportOp4 S.g x₄ (basisVec4 i.succ) (killingJet4 S.g Z x₄)).1 p_idx| ≤
              20 * M_c * B_J := by
            have hm := mul_le_mul_of_nonneg_left hsqrt_BJ (by linarith only [hMc_ge1] : 0 ≤ 20 * M_c)
            linarith only [h2_raw, hm,
              (by ring : 20 * 1 * M_c * Real.sqrt (killJetSq4 (killingJet4 S.g Z x₄)) =
                (20 * M_c) * Real.sqrt (killJetSq4 (killingJet4 S.g Z x₄))),
              (by ring : (20 * M_c) * B_J = 20 * M_c * B_J)]
          have h2 : |(S.g x₄)⁻¹ ν p_idx| *
              |(kostantTransportOp4 S.g x₄ (basisVec4 i.succ) (killingJet4 S.g Z x₄)).1 p_idx| ≤
              20 * (M_ginv * M_c * B_J) := by
            have hm := mul_le_mul (hginv_entry_le x hx_K3R ν p_idx).1 h2_step
              (abs_nonneg _) (by linarith only [hMginv_ge1])
            linarith only [hm, (by ring : M_ginv * (20 * M_c * B_J) = 20 * (M_ginv * M_c * B_J))]
          linarith only [h1, h2, hgb_le_gmb]
        have hs := Finset.sum_le_sum (s := univ) fun p_idx _ => hterm p_idx
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_ofNat] at hs
        rw [hCloc_def]
        linarith only [hs, hMgmb_ge1]
    have hpZ3_bd : ∀ i : Fin 3, ∀ μ : Fin 4,
        |pderiv3 i (fun y => Z (spacetimePoint4 0 y) μ) q| ≤ C_loc := fun i μ => by
      rw [hpZ3_eq q hq_Wplus.1 i μ]
      exact hpZ4_bd i.succ μ
    -- `c_loc ≤ ρ(φ_L x) ≤ c_loc⁻¹` along `t ↦ Real.log (ρ (φ_L (p + t • ν)))` on `uIcc R₀ d`
    let f_log : ℝ → ℝ := fun t => Real.log (ρ (φ_L (p + t • ν)))
    let df_log : ℝ → ℝ := fun t =>
      ∑ j : Fin 3, (L.mulVec ν) j * (pderiv3 j ρ (φ_L (p + t • ν)) / ρ (φ_L (p + t • ν)))
    have hflog_hd : ∀ t ∈ uIcc R₀ d, HasDerivAt f_log (df_log t) t := by
      intro t ht
      have hzt := hray_K3R_sdiff t ht
      have hqt_Wp := hUL_sdiff_Wplus _ ⟨hK_3R_sub_UL hzt.1, hzt.2⟩
      have hρ_pos_t : 0 < ρ (φ_L (p + t • ν)) := (hρ_props _ hqt_Wp).1
      have hρ_diff_t : DifferentiableAt ℝ ρ (φ_L (p + t • ν)) :=
        ((hρ_cd.contDiffAt ((hadm.W_open.inter S.isOpen_openErgoregion3).mem_nhds hqt_Wp)).of_le
          (by simp)).differentiableAt one_ne_zero
      have hcurve_j : ∀ j : Fin 3,
          HasDerivAt (fun s => (φ_L (p + s • ν)) j) ((L.mulVec ν) j) t :=
        fun j => hγ_hd t j.succ
      have hρ_curve : HasDerivAt (fun s => ρ (φ_L (p + s • ν)))
          (∑ j : Fin 3, (L.mulVec ν) j * pderiv3 j ρ (φ_L (p + t • ν))) t :=
        hasDerivAt_comp_vec3 hρ_diff_t hcurve_j
      refine (hρ_curve.log (ne_of_gt hρ_pos_t)).congr_deriv ?_
      dsimp [df_log]
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => mul_div_assoc _ _ _
    have hdflog_bd : ∀ t ∈ uIcc R₀ d, |df_log t| ≤ 3 * M_L * C₁ := by
      intro t ht
      have hzt := hray_K3R_sdiff t ht
      have hdlog := (hVL_amb_est _ ⟨hK_3R_sub_UL hzt.1, hzt.2⟩).2.2.1
      dsimp [df_log]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hj_bd : ∀ j : Fin 3,
          |(L.mulVec ν) j * (pderiv3 j ρ (φ_L (p + t • ν)) / ρ (φ_L (p + t • ν)))| ≤
            M_L * C₁ := fun j => by
        rw [abs_mul]
        exact mul_le_mul (hvL_le j.succ) (hdlog j) (abs_nonneg _) (by linarith only [hML_ge1])
      have hs := Finset.sum_le_sum (s := univ) fun j _ => hj_bd j
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat] at hs
      linarith only [hs]
    have hlog_mvt := abs_sub_le_of_hasDerivAt_uIcc hflog_hd hdflog_bd
    have hlog_le : |f_log d - f_log R₀| ≤ 3 * M_L * C₁ * R₀ := by
      refine hlog_mvt.trans ?_
      have : 0 ≤ 3 * M_L * C₁ := by
        have : 0 ≤ M_L := by linarith only [hML_ge1]
        have : 0 ≤ C₁ := by linarith only [hC₁_ge]
        positivity
      have hm := mul_le_mul_of_nonneg_left hd_sub_le this
      linarith only [hm]
    have hfd_eq : f_log d = Real.log (ρ (φ_L x)) := by dsimp [f_log]; rw [← hx_eq]
    have hfR_eq : f_log R₀ = Real.log (ρ (φ_L z_end)) := rfl
    rw [hfd_eq, hfR_eq] at hlog_le
    have hρ_x_pos : 0 < ρ (φ_L x) := (hρ_props _ hq_Wplus).1
    have hρ_end_pos : 0 < ρ (φ_L z_end) := (hρ_props _ (hKref_maps_Wplus hzend_Kref)).1
    have hρ_lo : c_loc ≤ ρ (φ_L x) := by
      have h1 : c_loc ≤ c_ρ1 := (min_le_right _ _).trans (min_le_left _ _)
      have h2 : Real.log (ρ (φ_L z_end)) - 3 * M_L * C₁ * R₀ ≤ Real.log (ρ (φ_L x)) := by
        have := (abs_le.mp hlog_le).1
        linarith only [this]
      have h3 := Real.exp_le_exp.mpr h2
      rw [Real.exp_log hρ_x_pos, sub_eq_add_neg, Real.exp_add, Real.exp_log hρ_end_pos,
        mul_comm (ρ (φ_L z_end))] at h3
      have h4 : c_ρ1 ≤ Real.exp (-(3 * M_L * C₁ * R₀)) * ρ (φ_L z_end) := by
        dsimp [c_ρ1]
        rw [show -3 * M_L * C₁ * R₀ = -(3 * M_L * C₁ * R₀) by ring]
        exact mul_le_mul_of_nonneg_left (hρ_min hzend_Kref) (Real.exp_pos _).le
      exact h1.trans (h4.trans h3)
    have hρ_hi : ρ (φ_L x) ≤ c_loc⁻¹ := by
      have h1 : c_loc ≤ c_ρ2 := (min_le_right _ _).trans (min_le_right _ _)
      have hinv1 : c_ρ2⁻¹ ≤ c_loc⁻¹ := inv_anti₀ hc_loc_pos h1
      have hcρ2_inv : c_ρ2⁻¹ = Real.exp (3 * M_L * C₁ * R₀) * ρ_max := inv_inv _
      have h2 : Real.log (ρ (φ_L x)) ≤ Real.log (ρ (φ_L z_end)) + 3 * M_L * C₁ * R₀ := by
        have := (abs_le.mp hlog_le).2
        linarith only [this]
      have h3 := Real.exp_le_exp.mpr h2
      rw [Real.exp_log hρ_x_pos, Real.exp_add, Real.exp_log hρ_end_pos,
        mul_comm (ρ (φ_L z_end))] at h3
      have h4 : Real.exp (3 * M_L * C₁ * R₀) * ρ (φ_L z_end) ≤
          Real.exp (3 * M_L * C₁ * R₀) * ρ_max :=
        mul_le_mul_of_nonneg_left (hρ_max hzend_Kref) (Real.exp_pos _).le
      rw [← hcρ2_inv] at h4
      exact (h3.trans h4).trans hinv1
    exact ⟨hjet_le_BJ2, hjet_le_Cloc2, hZ0_bd, hpZ3_bd, hpZ4_bd, hpJ_bd.1, hpJ_bd.2,
      hρ_lo, hρ_hi⟩
  refine ⟨L, U_amb, r₀, R₀, δ_loc, C_loc, c_loc, M_c, B_J,
    hL, hLhL, hU_amb_open, hq₀_Uamb, hU_amb_erg, hU_amb_sdiff,
    hr₀_pos, hR₀_pos, h4R₀_lt, hδ_loc_pos, h4δ_le_R₀,
    hCloc_ge1, hc_loc_pos, hc_loc_le1, hMc_ge1, hBJ_ge1,
    h0_HL, h0_frHL, hfr_iff, hK_3R_sub_UL,
    fun x hx => hmc_max hx, hbounds_R₀,
    fun x_p hxp α hα => ?_,
    fun x_p hxp ν hν hν_sq => ?_,
    hfed1, hfed2, hfed3⟩
  · have hc_le_sp : c_loc ≤ c_sp := (min_le_left _ _).trans (min_le_right _ _)
    exact (mul_le_mul_of_nonneg_right hc_le_sp (euclidSqFin_nonneg 3 α)).trans
      (htang_and_spacelike.2 x_p hxp α hα)
  · obtain ⟨V_xp, _, _, hdot, hlim⟩ := htang_and_spacelike.1 x_p hxp ν hν hν_sq
    exact ⟨V_xp, hdot, hlim⟩
/-- `ℓ¹` distance between two `20`-component Killing jets, metrizing product convergence on
`KillJet4`. -/
def killJetL1Dist4 (J₁ J₂ : KillJet4) : ℝ :=
  (∑ b : Fin 4, |J₁.1 b - J₂.1 b|) + (∑ a : Fin 4, ∑ b : Fin 4, |J₁.2 a b - J₂.2 a b|)

lemma killJetL1Dist4_nonneg (J₁ J₂ : KillJet4) : 0 ≤ killJetL1Dist4 J₁ J₂ :=
  add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)

lemma killJetL1Dist4_self (J : KillJet4) : killJetL1Dist4 J J = 0 := by
  unfold killJetL1Dist4; simp

lemma killJetL1Dist4_comm (J₁ J₂ : KillJet4) :
    killJetL1Dist4 J₁ J₂ = killJetL1Dist4 J₂ J₁ := by
  unfold killJetL1Dist4
  simp_rw [abs_sub_comm]

lemma killJetL1Dist4_triangle (J₁ J₂ J₃ : KillJet4) :
    killJetL1Dist4 J₁ J₃ ≤ killJetL1Dist4 J₁ J₂ + killJetL1Dist4 J₂ J₃ := by
  unfold killJetL1Dist4
  have h1 : (∑ b : Fin 4, |J₁.1 b - J₃.1 b|) ≤
      (∑ b : Fin 4, |J₁.1 b - J₂.1 b|) + (∑ b : Fin 4, |J₂.1 b - J₃.1 b|) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun b _ => abs_sub_le (J₁.1 b) (J₂.1 b) (J₃.1 b)
  have h2 : (∑ a : Fin 4, ∑ b : Fin 4, |J₁.2 a b - J₃.2 a b|) ≤
      (∑ a : Fin 4, ∑ b : Fin 4, |J₁.2 a b - J₂.2 a b|) +
      (∑ a : Fin 4, ∑ b : Fin 4, |J₂.2 a b - J₃.2 a b|) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun b _ => abs_sub_le (J₁.2 a b) (J₂.2 a b) (J₃.2 a b)
  linarith only [h1, h2]

lemma killJetL1Dist4_eq_zero_iff (J₁ J₂ : KillJet4) :
    killJetL1Dist4 J₁ J₂ = 0 ↔ J₁ = J₂ := by
  constructor
  · intro h0
    have hs1_nn : 0 ≤ ∑ b : Fin 4, |J₁.1 b - J₂.1 b| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hs2_nn : 0 ≤ ∑ a : Fin 4, ∑ b : Fin 4, |J₁.2 a b - J₂.2 a b| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    refine Prod.ext (funext fun b => ?_) (funext fun a => funext fun b => ?_)
    · have hb := Finset.single_le_sum (f := fun b' : Fin 4 => |J₁.1 b' - J₂.1 b'|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ b)
      have habs0 : |J₁.1 b - J₂.1 b| = 0 := by
        unfold killJetL1Dist4 at h0
        linarith only [h0, hs1_nn, hs2_nn, hb, abs_nonneg (J₁.1 b - J₂.1 b)]
      exact sub_eq_zero.mp (abs_eq_zero.mp habs0)
    · have h_b := Finset.single_le_sum (f := fun b' : Fin 4 => |J₁.2 a b' - J₂.2 a b'|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ b)
      have h_a := Finset.single_le_sum
        (f := fun a' : Fin 4 => ∑ b' : Fin 4, |J₁.2 a' b' - J₂.2 a' b'|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ a)
      have habs0 : |J₁.2 a b - J₂.2 a b| = 0 := by
        unfold killJetL1Dist4 at h0
        linarith only [h0, hs1_nn, hs2_nn, h_b, h_a, abs_nonneg (J₁.2 a b - J₂.2 a b)]
      exact sub_eq_zero.mp (abs_eq_zero.mp habs0)
  · rintro rfl; exact killJetL1Dist4_self J₁

lemma tendsto_killJet4_iff_l1Dist {α : Type*} {l : Filter α} {F : α → KillJet4} {J₀ : KillJet4} :
    Tendsto F l (𝓝 J₀) ↔ Tendsto (fun z => killJetL1Dist4 (F z) J₀) l (𝓝 0) := by
  rw [Prod.tendsto_iff, tendsto_pi_nhds, tendsto_pi_nhds]
  simp only [tendsto_pi_nhds]
  constructor
  · rintro ⟨h1, h2⟩
    have hs1 : Tendsto (fun z => ∑ b : Fin 4, |(F z).1 b - J₀.1 b|) l (𝓝 0) := by
      have h0 : (0 : ℝ) = ∑ _b : Fin 4, (0 : ℝ) := by simp
      rw [h0]
      refine tendsto_finsetSum Finset.univ fun b _ => ?_
      simpa using ((h1 b).sub (tendsto_const_nhds (x := J₀.1 b))).abs
    have hs2 : Tendsto (fun z => ∑ a : Fin 4, ∑ b : Fin 4, |(F z).2 a b - J₀.2 a b|) l (𝓝 0) := by
      have h0 : (0 : ℝ) = ∑ _a : Fin 4, ∑ _b : Fin 4, (0 : ℝ) := by simp
      rw [h0]
      refine tendsto_finsetSum Finset.univ fun a _ =>
        tendsto_finsetSum Finset.univ fun b _ => ?_
      simpa using ((h2 a b).sub (tendsto_const_nhds (x := J₀.2 a b))).abs
    simpa [killJetL1Dist4] using hs1.add hs2
  · intro hdist
    have hcomp_le : ∀ z : α,
        (∀ b : Fin 4, |(F z).1 b - J₀.1 b| ≤ killJetL1Dist4 (F z) J₀) ∧
        (∀ a b : Fin 4, |(F z).2 a b - J₀.2 a b| ≤ killJetL1Dist4 (F z) J₀) := by
      intro z
      have hs1_nn : 0 ≤ ∑ b : Fin 4, |(F z).1 b - J₀.1 b| :=
        Finset.sum_nonneg fun _ _ => abs_nonneg _
      have hs2_nn : 0 ≤ ∑ a : Fin 4, ∑ b : Fin 4, |(F z).2 a b - J₀.2 a b| :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
      refine ⟨fun b => ?_, fun a b => ?_⟩
      · have hb := Finset.single_le_sum (f := fun b' : Fin 4 => |(F z).1 b' - J₀.1 b'|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ b)
        unfold killJetL1Dist4; linarith only [hb, hs2_nn]
      · have h_b := Finset.single_le_sum (f := fun b' : Fin 4 => |(F z).2 a b' - J₀.2 a b'|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ b)
        have h_a := Finset.single_le_sum
          (f := fun a' : Fin 4 => ∑ b' : Fin 4, |(F z).2 a' b' - J₀.2 a' b'|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ a)
        unfold killJetL1Dist4; linarith only [h_b, h_a, hs1_nn]
    refine ⟨fun b => ?_, fun a b => ?_⟩
    · rw [Metric.tendsto_nhds] at hdist ⊢
      intro ε hε
      filter_upwards [hdist ε hε] with z hz
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (killJetL1Dist4_nonneg _ _)] at hz
      rw [Real.dist_eq]
      exact lt_of_le_of_lt ((hcomp_le z).1 b) hz
    · rw [Metric.tendsto_nhds] at hdist ⊢
      intro ε hε
      filter_upwards [hdist ε hε] with z hz
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (killJetL1Dist4_nonneg _ _)] at hz
      rw [Real.dist_eq]
      exact lt_of_le_of_lt ((hcomp_le z).2 a b) hz

/-- Pointwise-neighborhood version of Radu Lemma 4.4 (`(4.28)–(4.36)`) around a single boundary
point `q₀ ∈ frontier H ∩ S.openErgoregion3`. -/
lemma maximal_ext_local_jet_bounds_and_limit
    {S : RotatingDegenerateVacuumExterior4} {P : DegenerateCollarConvexityPackage4 S}
    {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    {H : Set Vec3} {Z : VecField4} {Φ : ℝ → Vec4 → Vec4}
    (hfam : IsMaximalFamilyExt4 S P ε₀ H Z Φ)
    {q₀ : Vec3} (hq₀ : q₀ ∈ frontier H ∩ S.openErgoregion3) :
    ∃ (V_loc : Set Vec3) (C_loc c_loc : ℝ) (J_loc : Vec3 → KillJet4),
      IsOpen V_loc ∧ q₀ ∈ V_loc ∧ V_loc ⊆ S.openErgoregion3 ∧
      V_loc \ H = V_loc ∩ extDomain3 S P H ∧
      1 ≤ C_loc ∧ 0 < c_loc ∧ c_loc ≤ 1 ∧
      (∀ q ∈ V_loc \ H,
        killJetSq4 (killingJetSlice3 S Z q) ≤ C_loc ^ 2 ∧
        (∀ μ : Fin 4, |Z (spacetimePoint4 0 q) μ| ≤ C_loc) ∧
        (∀ i : Fin 3, ∀ μ : Fin 4, |pderiv3 i (fun y => Z (spacetimePoint4 0 y) μ) q| ≤ C_loc) ∧
        (∀ μ ν : Fin 4, |pderiv4 μ (fun z => Z z ν) (spacetimePoint4 0 q)| ≤ C_loc) ∧
        (∀ i : Fin 3, ∀ b : Fin 4,
          |pderiv3 i (fun y => (killingJetSlice3 S Z y).1 b) q| ≤ C_loc) ∧
        (∀ i : Fin 3, ∀ a b : Fin 4,
          |pderiv3 i (fun y => (killingJetSlice3 S Z y).2 a b) q| ≤ C_loc) ∧
        c_loc ≤ Real.sqrt (orbitAreaInvariant4 stationaryVec4 Z S.g (spacetimePoint4 0 q)) ∧
        Real.sqrt (orbitAreaInvariant4 stationaryVec4 Z S.g (spacetimePoint4 0 q)) ≤ c_loc⁻¹) ∧
      (∀ p ∈ frontier H ∩ V_loc, ∀ α ∈ extNormalCone3 H p,
        c_loc * euclidSqFin 3 α ≤ quadForm3 ((quotientMetric3 S p)⁻¹) α) ∧
      ContinuousOn J_loc {p ∈ frontier H ∩ V_loc | ¬ IsLineCone3 (extNormalCone3 H p)} ∧
      (∀ p ∈ frontier H ∩ V_loc, ¬ IsLineCone3 (extNormalCone3 H p) →
        Tendsto (killingJetSlice3 S Z) (𝓝[V_loc \ H] p) (𝓝 (J_loc p)) ∧
        Tendsto (fun q => Z (spacetimePoint4 0 q)) (𝓝[V_loc \ H] p)
          (𝓝 (vecFromKillJet4 S.g (spacetimePoint4 0 p) (J_loc p))) ∧
        quadForm3 (quotientMetric3 S p)
          (spatialProj4 (vecFromKillJet4 S.g (spacetimePoint4 0 p) (J_loc p))) ≤ -(c_loc ^ 2) ∧
        (∀ α ∈ extNormalCone3 H p,
          euclidDot3 α (spatialProj4 (vecFromKillJet4 S.g (spacetimePoint4 0 p) (J_loc p))) = 0) ∧
        (∀ (W_ext : Set Vec3) (Z_ext : VecField4),
          IsOpen W_ext → p ∈ W_ext → W_ext ⊆ S.Ω₃ →
          IsKillingField4 Z_ext S.g (stationaryCylinder4 W_ext) →
          (∀ q ∈ W_ext, ∀ t : ℝ, Z_ext (spacetimePoint4 t q) = Z_ext (spacetimePoint4 0 q)) →
          killingJetSlice3 S Z_ext p = J_loc p →
          ∃ r_eq > 0, euclidBall3 p r_eq ⊆ W_ext ∧
            ∀ x ∈ stationaryCylinder4 (euclidBall3 p r_eq ∩ extDomain3 S P H), Z_ext x = Z x)) := by
  obtain ⟨L, U_amb, r₀, R₀, δ_loc, C_loc, c_loc, M_c, B_J,
    hL, _, hU_amb_open, _, hU_amb_erg, hU_amb_sdiff,
    hr₀_pos, hR₀_pos, h4R₀_lt, hδ_loc_pos, h4δ_le_R₀,
    hCloc_ge1, hc_loc_pos, hc_loc_le1, hMc_ge1, hBJ_ge1,
    h0_HL, _, hfr_iff, hK_3R_sub_UL, hMc_K3R, hbounds_R₀,
    hspacelike_2δ, htang_V_2δ, hfed1, hfed2, hfed3⟩ :=
    maximal_ext_chart_c1_and_spacelike_normals hε₀ hfam hq₀
  have hadm := hfam.toAdmissible
  have hpflow := hfam.periodic_flow.toIsPeriodicKillingFlow4
  obtain ⟨hZ_stat, _, _⟩ := maximal_ext_stationary_Z hfam
  obtain ⟨_, hρ_props, _, _⟩ := admissible_ext_quotient_covDeriv3 S P hadm
  let e_chart := linearChartHomeomorph3 q₀ L hL
  let φ_L : Vec3 → Vec3 := fun x => q₀ + L.mulVec x
  have he_toFun : ∀ x : Vec3, e_chart x = φ_L x := fun _ => rfl
  let H_L : Set Vec3 := {x : Vec3 | φ_L x ∈ H}
  let ρ : Vec3 → ℝ := fun q =>
    Real.sqrt (orbitAreaInvariant4 stationaryVec4 Z S.g (spacetimePoint4 0 q))
  let J_L : Vec3 → KillJet4 := fun x => killingJetSlice3 S Z (φ_L x)
  have hHL_closed : IsClosed H_L := hfam.H_compact.isClosed.preimage e_chart.continuous
  let V_loc : Set Vec3 := e_chart '' euclidBall3 0 δ_loc
  have hV_loc_eq_pre : V_loc = e_chart.symm ⁻¹' euclidBall3 0 δ_loc :=
    e_chart.image_eq_preimage_symm _
  have hV_loc_open : IsOpen V_loc := by
    rw [hV_loc_eq_pre]; exact (isOpen_euclidBall3 0 δ_loc).preimage e_chart.symm.continuous
  have h0_Bδ : (0 : Vec3) ∈ euclidBall3 0 δ_loc :=
    (mem_euclidBall3_iff_norm hδ_loc_pos).mpr
      (by simp [(euclidNorm3_eq_zero_iff 0).mpr rfl]; exact hδ_loc_pos)
  have hq₀_Vloc : q₀ ∈ V_loc := ⟨0, h0_Bδ, by dsimp [e_chart, linearChartHomeomorph3]; simp⟩
  have hV_loc_sub_Uamb : V_loc ⊆ U_amb := by
    rintro _ ⟨x, hx, rfl⟩
    apply hK_3R_sub_UL
    rw [mem_euclidClosedBall3_iff_norm (by positivity)]
    have hn := (mem_euclidBall3_iff_norm hδ_loc_pos).mp hx
    linarith only [hn, h4δ_le_R₀, hR₀_pos]
  have hV_loc_erg : V_loc ⊆ S.openErgoregion3 := hV_loc_sub_Uamb.trans hU_amb_erg
  have hV_loc_sdiff : V_loc \ H = V_loc ∩ extDomain3 S P H := by
    ext q
    constructor
    · rintro ⟨hqV, hqnotH⟩
      have hqs : q ∈ U_amb \ H := ⟨hV_loc_sub_Uamb hqV, hqnotH⟩
      rw [hU_amb_sdiff] at hqs
      exact ⟨hqV, hqs.2⟩
    · rintro ⟨hqV, hqW⟩
      refine ⟨hqV, fun hqH => disjoint_extDomain3_of_subset_collarH0 hfam.H_sub_H0 q hqH hqW⟩
  -- Straight-segment `L¹` Lipschitz estimate on `J_L` in `euclidBall3 0 R₀ \ H_L`
  let M_Lop : ℝ := 3 * (1 + ∑ i : Fin 3, ∑ j : Fin 3, |L i j|)
  have hMLop_ge1 : 1 ≤ M_Lop := by
    dsimp [M_Lop]
    have : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, |L i j| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith only [this]
  have hL_norm_le : ∀ v : Vec3, euclidNorm3 (L.mulVec v) ≤ M_Lop * euclidNorm3 v := by
    intro v
    let B := 1 + ∑ i : Fin 3, ∑ j : Fin 3, |L i j|
    have hB : 0 ≤ B :=
      add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
    have hv : ∀ i, |v i| ≤ euclidNorm3 v := fun i => by
      simpa [Real.norm_eq_abs] using (norm_le_pi_norm v i).trans (norm_pi_le_euclidNorm3 v)
    have hsum : (∑ i : Fin 3, ∑ j : Fin 3, |L i j|) ≤ B :=
      le_add_of_nonneg_left zero_le_one
    have hpi : ‖L.mulVec v‖ ≤ B * euclidNorm3 v :=
      (pi_norm_le_iff_of_nonneg (mul_nonneg hB (euclidNorm3_nonneg v))).mpr fun i => by
        rw [Real.norm_eq_abs]
        exact abs_mulVec3_le_of_entry_sum hsum (euclidNorm3_nonneg v) hv i
    calc
      _ ≤ 2 * ‖L.mulVec v‖ := euclidNorm3_le_two_mul_norm_pi _
      _ ≤ 3 * (B * euclidNorm3 v) := mul_le_mul (by norm_num) hpi (norm_nonneg _) (by norm_num)
      _ = M_Lop * euclidNorm3 v := (mul_assoc _ _ _).symm
  have hgW : IsSmoothLorentzianMetric4 S.g (stationaryCylinder4 (extDomain3 S P H)) :=
    ⟨isOpen_stationaryCylinder4 hadm.W_open,
     fun a b => (S.vacuum.smooth a b).mono fun _ hx => S.Q_sub_Ω₃ (hadm.W_sub_Q hx),
     fun y hy => S.vacuum.lorentzian y (S.Q_sub_Ω₃ (hadm.W_sub_Q hy))⟩
  let K_lip : ℝ := 960 * M_c * B_J * M_Lop
  have hKlip_pos : 0 < K_lip := by
    dsimp [K_lip]
    have : 0 < M_c := by linarith only [hMc_ge1]
    have : 0 < B_J := by linarith only [hBJ_ge1]
    have : 0 < M_Lop := by linarith only [hMLop_ge1]
    positivity
  have hJL_seg_lip : ∀ {x₁ x₂ : Vec3},
      (∀ t ∈ Icc (0 : ℝ) 1, x₁ + t • (x₂ - x₁) ∈ euclidBall3 0 R₀ \ H_L) →
      killJetL1Dist4 (J_L x₂) (J_L x₁) ≤ K_lip * euclidNorm3 (x₂ - x₁) := by
    intro x₁ x₂ hseg
    have hφ_seg : ∀ t : ℝ,
        φ_L x₁ + t • (φ_L x₂ - φ_L x₁) = φ_L (x₁ + t • (x₂ - x₁)) := by
      intro t; dsimp [φ_L]; ext i
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
    have hseg_W : ∀ t ∈ Icc (0 : ℝ) 1, φ_L x₁ + t • (φ_L x₂ - φ_L x₁) ∈ extDomain3 S P H := by
      intro t ht
      rw [hφ_seg t]
      have hz := hseg t ht
      have hz_K3R : x₁ + t • (x₂ - x₁) ∈ euclidClosedBall3 0 (3 * R₀) := by
        rw [mem_euclidClosedBall3_iff_norm (by positivity)]
        have hn := (mem_euclidBall3_iff_norm hR₀_pos).mp hz.1
        linarith only [hn, hR₀_pos]
      have hqs : φ_L (x₁ + t • (x₂ - x₁)) ∈ U_amb \ H := ⟨hK_3R_sub_UL hz_K3R, hz.2⟩
      rw [hU_amb_sdiff] at hqs
      exact hqs.2
    have hseg_Mc : ∀ t ∈ Icc (0 : ℝ) 1,
        kostantCoeffBound4 S.g (spacetimePoint4 0 (φ_L x₁ + t • (φ_L x₂ - φ_L x₁))) ≤ M_c := by
      intro t ht
      rw [hφ_seg t]
      have hz := hseg t ht
      apply hMc_K3R
      rw [mem_euclidClosedBall3_iff_norm (by positivity)]
      have hn := (mem_euclidBall3_iff_norm hR₀_pos).mp hz.1
      linarith only [hn, hR₀_pos]
    have hseg_BJ : ∀ t ∈ Icc (0 : ℝ) 1,
        killJetSq4 (killingJet4 S.g Z
          (spacetimePoint4 0 (φ_L x₁ + t • (φ_L x₂ - φ_L x₁)))) ≤ B_J ^ 2 := by
      intro t ht; rw [hφ_seg t]; exact (hbounds_R₀ _ (hseg t ht)).1
    obtain ⟨hb1, hb2⟩ := abs_sub_le_of_segment_killingJet4 hgW hpflow.killing
      (by linarith only [hBJ_ge1]) hseg_W hseg_Mc hseg_BJ
    have hφ_diff : euclidNorm3 (φ_L x₂ - φ_L x₁) ≤ M_Lop * euclidNorm3 (x₂ - x₁) := by
      have : φ_L x₂ - φ_L x₁ = L.mulVec (x₂ - x₁) := by
        dsimp [φ_L]; ext i; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
      rw [this]; exact hL_norm_le (x₂ - x₁)
    unfold killJetL1Dist4
    dsimp [J_L, killingJetSlice3]
    have hs1 : (∑ b : Fin 4, |(killingJet4 S.g Z (spacetimePoint4 0 (φ_L x₂))).1 b -
        (killingJet4 S.g Z (spacetimePoint4 0 (φ_L x₁))).1 b|) ≤
        4 * ((48 * M_c * B_J) * euclidNorm3 (φ_L x₂ - φ_L x₁)) := by
      have hs := Finset.sum_le_sum (s := univ) fun b _ => hb1 b
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat] at hs
      exact hs
    have hs2 : (∑ a : Fin 4, ∑ b : Fin 4,
        |(killingJet4 S.g Z (spacetimePoint4 0 (φ_L x₂))).2 a b -
         (killingJet4 S.g Z (spacetimePoint4 0 (φ_L x₁))).2 a b|) ≤
        16 * ((48 * M_c * B_J) * euclidNorm3 (φ_L x₂ - φ_L x₁)) := by
      have hs := Finset.sum_le_sum (s := univ) fun a _ =>
        Finset.sum_le_sum (s := univ) fun b _ => hb2 a b
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat] at hs
      linarith only [hs]
    have h48_nn : 0 ≤ 48 * M_c * B_J := by
      have : 0 ≤ M_c := by linarith only [hMc_ge1]
      have : 0 ≤ B_J := by linarith only [hBJ_ge1]
      positivity
    have hmul_φ := mul_le_mul_of_nonneg_left hφ_diff (by positivity : 0 ≤ 20 * (48 * M_c * B_J))
    dsimp [K_lip]
    linarith only [hs1, hs2, hmul_φ]
  -- Continuity of `J_L` on the open set `euclidBall3 0 R₀ \ H_L`
  have hJL_contAt : ∀ z ∈ euclidBall3 0 R₀ \ H_L, ContinuousAt J_L z := by
    intro z hz
    obtain ⟨hξW_cd, hFW_cd⟩ := contDiffOn_killingJet4 hgW hpflow.killing
    have hz_K3R : z ∈ euclidClosedBall3 0 (3 * R₀) := by
      rw [mem_euclidClosedBall3_iff_norm (by positivity)]
      have hn := (mem_euclidBall3_iff_norm hR₀_pos).mp hz.1
      linarith only [hn, hR₀_pos]
    have hqs : φ_L z ∈ U_amb \ H := ⟨hK_3R_sub_UL hz_K3R, hz.2⟩
    rw [hU_amb_sdiff] at hqs
    have hz4 : spacetimePoint4 0 (φ_L z) ∈ stationaryCylinder4 (extDomain3 S P H) :=
      (mem_stationaryCylinder4_spacetimePoint4 _ 0 _).mpr hqs.2
    have hUW_open := isOpen_stationaryCylinder4 hadm.W_open
    have hpt_ca : ContinuousAt (fun y : Vec3 => spacetimePoint4 0 (φ_L y)) z :=
      (contDiff_spacetimePoint4.continuous.comp
        (continuous_const.prodMk e_chart.continuous)).continuousAt
    rw [ContinuousAt, Prod.tendsto_iff, tendsto_pi_nhds, tendsto_pi_nhds]
    simp only [tendsto_pi_nhds]
    exact ⟨fun b => ((hξW_cd b).continuousOn.continuousAt (hUW_open.mem_nhds hz4)).tendsto.comp hpt_ca.tendsto,
      fun a b => ((hFW_cd a b).continuousOn.continuousAt (hUW_open.mem_nhds hz4)).tendsto.comp hpt_ca.tendsto⟩
  -- Ray limit existence along any exterior unit normal at `x_p ∈ frontier H_L ∩ euclidBall3 0 (2 * δ_loc)`
  have hray_mem : ∀ {x_p ν : Vec3} {s : ℝ},
      x_p ∈ frontier H_L ∩ euclidBall3 0 (2 * δ_loc) →
      ν ∈ extNormalCone3 H_L x_p → euclidSqFin 3 ν = 1 →
      s ∈ Ioc (0 : ℝ) (R₀ / 2) →
      x_p + s • ν ∈ euclidBall3 0 R₀ \ H_L := by
    intro x_p ν s ⟨hxp_fr, hxp_2δ⟩ hν_cone hν_sq hs
    have hxp_norm := (mem_euclidBall3_iff_norm (by positivity)).mp hxp_2δ
    simp only [sub_zero] at hxp_norm
    have hxp_r2 : x_p ∈ frontier H_L ∩ euclidBall3 0 (r₀ / 2) := by
      refine ⟨hxp_fr, (mem_euclidBall3_iff_norm (by positivity)).mpr ?_⟩
      simp only [sub_zero]; linarith only [hxp_norm, h4δ_le_R₀, h4R₀_lt, hR₀_pos]
    have htang := ((hfed1 x_p hxp_r2 ν hν_sq).1).mp hν_cone
    have hnotH := (not_mem_of_unit_extNormal_ball_and_ray3 hR₀_pos hν_sq htang).2 s
      ⟨hs.1, hs.2.trans (half_le_self hR₀_pos.le)⟩
    have hν_norm : euclidNorm3 ν = 1 := by rw [euclidNorm3_eq_sqrt, hν_sq, Real.sqrt_one]
    refine ⟨(mem_euclidBall3_iff_norm hR₀_pos).mpr ?_, hnotH⟩
    simp only [sub_zero]
    have h1 := euclidNorm3_add_le x_p (s • ν)
    rw [euclidNorm3_smul, abs_of_pos hs.1, hν_norm, mul_one] at h1
    linarith only [h1, hxp_norm, h4δ_le_R₀, hs.2]
  have hray_limit_exists :
      ∀ x_p ∈ frontier H_L ∩ euclidBall3 0 (2 * δ_loc),
        ∀ ν ∈ extNormalCone3 H_L x_p, euclidSqFin 3 ν = 1 →
          ∃ J_ray : KillJet4,
            Tendsto (fun s : ℝ => J_L (x_p + s • ν)) (𝓝[>] 0) (𝓝 J_ray) ∧
            ∀ s ∈ Ioc (0 : ℝ) (R₀ / 2),
              killJetL1Dist4 (J_L (x_p + s • ν)) J_ray ≤ (20 * K_lip) * s := by
    intro x_p hxp ν hν_cone hν_sq
    have hν_norm : euclidNorm3 ν = 1 := by rw [euclidNorm3_eq_sqrt, hν_sq, Real.sqrt_one]
    have hray_lip : ∀ s₁ ∈ Ioc (0 : ℝ) (R₀ / 2), ∀ s₂ ∈ Ioc (0 : ℝ) (R₀ / 2),
        killJetL1Dist4 (J_L (x_p + s₂ • ν)) (J_L (x_p + s₁ • ν)) ≤ K_lip * |s₂ - s₁| := by
      intro s₁ hs₁ s₂ hs₂
      have hseg : ∀ t ∈ Icc (0 : ℝ) 1,
          (x_p + s₁ • ν) + t • ((x_p + s₂ • ν) - (x_p + s₁ • ν)) ∈
            euclidBall3 0 R₀ \ H_L := by
        intro t ht
        have hrew : (x_p + s₁ • ν) + t • ((x_p + s₂ • ν) - (x_p + s₁ • ν)) =
            x_p + ((1 - t) * s₁ + t * s₂) • ν := by ext i; simp; ring
        rw [hrew]
        refine hray_mem hxp hν_cone hν_sq ⟨?_, ?_⟩
        · rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
          · simpa using hs₁.1
          · have h1 : 0 ≤ (1 - t) * s₁ := mul_nonneg (sub_nonneg.mpr ht.2) hs₁.1.le
            have h2 : 0 < t * s₂ := mul_pos ht_pos hs₂.1
            linarith only [h1, h2]
        · have h1 : (1 - t) * s₁ ≤ (1 - t) * (R₀ / 2) :=
            mul_le_mul_of_nonneg_left hs₁.2 (sub_nonneg.mpr ht.2)
          have h2 : t * s₂ ≤ t * (R₀ / 2) := mul_le_mul_of_nonneg_left hs₂.2 ht.1
          linarith only [h1, h2]
      have h1 := hJL_seg_lip hseg
      have hdiff : (x_p + s₂ • ν) - (x_p + s₁ • ν) = (s₂ - s₁) • ν := by ext i; simp; ring
      rwa [hdiff, euclidNorm3_smul, hν_norm, mul_one] at h1
    have h1_ex : ∀ b : Fin 4, ∃ L1 : ℝ,
        Tendsto (fun s : ℝ => (J_L (x_p + s • ν)).1 b) (𝓝[>] 0) (𝓝 L1) ∧
        ∀ s ∈ Ioc (0 : ℝ) (R₀ / 2), |(J_L (x_p + s • ν)).1 b - L1| ≤ K_lip * s := by
      intro b
      refine cauchy_limit_of_lipschitz_ray (f := fun s => (J_L (x_p + s • ν)).1 b)
        (half_pos hR₀_pos) hKlip_pos.le fun s₁ hs₁ s₂ hs₂ => ?_
      have hb := Finset.single_le_sum
        (f := fun b' : Fin 4 => |(J_L (x_p + s₂ • ν)).1 b' - (J_L (x_p + s₁ • ν)).1 b'|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ b)
      have hs2_nn : 0 ≤ ∑ a' : Fin 4, ∑ b' : Fin 4,
          |(J_L (x_p + s₂ • ν)).2 a' b' - (J_L (x_p + s₁ • ν)).2 a' b'| :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
      have htot := hray_lip s₁ hs₁ s₂ hs₂
      unfold killJetL1Dist4 at htot
      linarith only [hb, hs2_nn, htot]
    have h2_ex : ∀ a b : Fin 4, ∃ L2 : ℝ,
        Tendsto (fun s : ℝ => (J_L (x_p + s • ν)).2 a b) (𝓝[>] 0) (𝓝 L2) ∧
        ∀ s ∈ Ioc (0 : ℝ) (R₀ / 2), |(J_L (x_p + s • ν)).2 a b - L2| ≤ K_lip * s := by
      intro a b
      refine cauchy_limit_of_lipschitz_ray (f := fun s => (J_L (x_p + s • ν)).2 a b)
        (half_pos hR₀_pos) hKlip_pos.le fun s₁ hs₁ s₂ hs₂ => ?_
      have h_b := Finset.single_le_sum
        (f := fun b' : Fin 4 => |(J_L (x_p + s₂ • ν)).2 a b' - (J_L (x_p + s₁ • ν)).2 a b'|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ b)
      have h_a := Finset.single_le_sum
        (f := fun a' : Fin 4 => ∑ b' : Fin 4,
          |(J_L (x_p + s₂ • ν)).2 a' b' - (J_L (x_p + s₁ • ν)).2 a' b'|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ a)
      have hs1_nn : 0 ≤ ∑ b' : Fin 4,
          |(J_L (x_p + s₂ • ν)).1 b' - (J_L (x_p + s₁ • ν)).1 b'| :=
        Finset.sum_nonneg fun _ _ => abs_nonneg _
      have htot := hray_lip s₁ hs₁ s₂ hs₂
      unfold killJetL1Dist4 at htot
      linarith only [h_b, h_a, hs1_nn, htot]
    choose L1 hL1_lim hL1_bd using h1_ex
    choose L2 hL2_lim hL2_bd using h2_ex
    let J_ray : KillJet4 := (L1, L2)
    have hbd_20 : ∀ s ∈ Ioc (0 : ℝ) (R₀ / 2),
        killJetL1Dist4 (J_L (x_p + s • ν)) J_ray ≤ (20 * K_lip) * s := by
      intro s hs
      unfold killJetL1Dist4
      dsimp [J_ray]
      have hs1 := Finset.sum_le_sum (s := univ) fun b _ => hL1_bd b s hs
      have hs2 := Finset.sum_le_sum (s := univ) fun a _ =>
        Finset.sum_le_sum (s := univ) fun b _ => hL2_bd a b s hs
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat] at hs1 hs2
      linarith only [hs1, hs2]
    refine ⟨J_ray, ?_, hbd_20⟩
    rw [Prod.tendsto_iff, tendsto_pi_nhds, tendsto_pi_nhds]
    simp only [tendsto_pi_nhds]
    exact ⟨hL1_lim, hL2_lim⟩
  -- Independence of `J_ray` from `ν` whenever `¬ IsLineCone3 (extNormalCone3 H_L x_p)`
  have hray_indep :
      ∀ x_p ∈ frontier H_L ∩ euclidBall3 0 (2 * δ_loc),
        ¬ IsLineCone3 (extNormalCone3 H_L x_p) →
        ∀ ν₁ ∈ extNormalCone3 H_L x_p, euclidSqFin 3 ν₁ = 1 →
        ∀ ν₂ ∈ extNormalCone3 H_L x_p, euclidSqFin 3 ν₂ = 1 →
        ∀ J₁ J₂ : KillJet4,
          (∀ s ∈ Ioc (0 : ℝ) (R₀ / 2),
            killJetL1Dist4 (J_L (x_p + s • ν₁)) J₁ ≤ (20 * K_lip) * s) →
          (∀ s ∈ Ioc (0 : ℝ) (R₀ / 2),
            killJetL1Dist4 (J_L (x_p + s • ν₂)) J₂ ≤ (20 * K_lip) * s) →
          J₁ = J₂ := by
    have hnon_antipodal :
        ∀ x_p ∈ frontier H_L ∩ euclidBall3 0 (2 * δ_loc),
          ∀ ν₁ ∈ extNormalCone3 H_L x_p, euclidSqFin 3 ν₁ = 1 →
          ∀ ν₂ ∈ extNormalCone3 H_L x_p, euclidSqFin 3 ν₂ = 1 →
          ν₁ + ν₂ ≠ 0 →
          ∀ J₁ J₂ : KillJet4,
            (∀ s ∈ Ioc (0 : ℝ) (R₀ / 2),
              killJetL1Dist4 (J_L (x_p + s • ν₁)) J₁ ≤ (20 * K_lip) * s) →
            (∀ s ∈ Ioc (0 : ℝ) (R₀ / 2),
              killJetL1Dist4 (J_L (x_p + s • ν₂)) J₂ ≤ (20 * K_lip) * s) →
            J₁ = J₂ := by
      intro x_p hxp ν₁ hν₁ hν₁_sq ν₂ hν₂ hν₂_sq hne J₁ J₂ hbd₁ hbd₂
      have hν₁_norm : euclidNorm3 ν₁ = 1 := by rw [euclidNorm3_eq_sqrt, hν₁_sq, Real.sqrt_one]
      have hν₂_norm : euclidNorm3 ν₂ = 1 := by rw [euclidNorm3_eq_sqrt, hν₂_sq, Real.sqrt_one]
      have hdist_le : ∀ s ∈ Ioc (0 : ℝ) (R₀ / 2),
          killJetL1Dist4 J₁ J₂ ≤ (42 * K_lip) * s := by
        intro s hs
        have hseg_in : ∀ t ∈ Icc (0 : ℝ) 1,
            (x_p + s • ν₁) + t • ((x_p + s • ν₂) - (x_p + s • ν₁)) ∈
              euclidBall3 0 R₀ \ H_L := by
          intro t ht
          let w : Vec3 := (1 - t) • ν₁ + t • ν₂
          obtain ⟨hw_pos, hw_le1⟩ := non_antipodal_unit_segment_pos_norm3 hν₁_sq hν₂_sq hne ht
          let u : Vec3 := (euclidNorm3 w)⁻¹ • w
          have hw_cone : w ∈ extNormalCone3 H_L x_p :=
            extNormalCone3_add (extNormalCone3_smul hν₁ (sub_nonneg.mpr ht.2))
              (extNormalCone3_smul hν₂ ht.1)
          have hu_cone : u ∈ extNormalCone3 H_L x_p :=
            extNormalCone3_smul hw_cone (inv_nonneg.mpr hw_pos.le)
          have hu_sq : euclidSqFin 3 u = 1 := by
            have hw_ne : euclidNorm3 w ≠ 0 := ne_of_gt hw_pos
            change euclidSqFin 3 ((euclidNorm3 w)⁻¹ • w) = 1
            rw [euclidSq3_smul, ← sq_euclidNorm3']
            field_simp [hw_ne]
          have hrew : (x_p + s • ν₁) + t • ((x_p + s • ν₂) - (x_p + s • ν₁)) =
              x_p + (s * euclidNorm3 w) • u := by
            dsimp [u, w]
            rw [smul_smul, mul_assoc, mul_inv_cancel₀ (ne_of_gt hw_pos), mul_one]
            ext i; simp; ring
          rw [hrew]
          exact hray_mem hxp hu_cone hu_sq
            ⟨mul_pos hs.1 hw_pos,
             (mul_le_of_le_one_right hs.1.le hw_le1).trans hs.2⟩
        have hseg_lip := hJL_seg_lip hseg_in
        have hdiff_2s : euclidNorm3 ((x_p + s • ν₂) - (x_p + s • ν₁)) ≤ 2 * s := by
          have : (x_p + s • ν₂) - (x_p + s • ν₁) = s • ν₂ + (-s) • ν₁ := by ext i; simp; ring
          rw [this]
          have h1 := euclidNorm3_add_le (s • ν₂) ((-s) • ν₁)
          rw [euclidNorm3_smul, euclidNorm3_smul, abs_neg, abs_of_pos hs.1,
            hν₁_norm, hν₂_norm] at h1
          linarith only [h1]
        have hmid_le : killJetL1Dist4 (J_L (x_p + s • ν₂)) (J_L (x_p + s • ν₁)) ≤
            2 * K_lip * s :=
          hseg_lip.trans (by
            have hm := mul_le_mul_of_nonneg_left hdiff_2s hKlip_pos.le
            linarith only [hm])
        have ht1 := killJetL1Dist4_triangle J₁ (J_L (x_p + s • ν₁)) J₂
        have ht2 := killJetL1Dist4_triangle (J_L (x_p + s • ν₁)) (J_L (x_p + s • ν₂)) J₂
        have hc1 := killJetL1Dist4_comm J₁ (J_L (x_p + s • ν₁))
        have hc2 := killJetL1Dist4_comm (J_L (x_p + s • ν₁)) (J_L (x_p + s • ν₂))
        have hb1 := hbd₁ s hs
        have hb2 := hbd₂ s hs
        linarith only [ht1, ht2, hc1, hc2, hb1, hb2, hmid_le]
      apply (killJetL1Dist4_eq_zero_iff J₁ J₂).mp
      refine le_antisymm ?_ (killJetL1Dist4_nonneg J₁ J₂)
      by_contra hpos; push Not at hpos
      let s₀ : ℝ := min (R₀ / 2) (killJetL1Dist4 J₁ J₂ / (2 * (42 * K_lip)))
      have hs₀_pos : 0 < s₀ := lt_min (half_pos hR₀_pos) (by positivity)
      have hs₀_mem : s₀ ∈ Ioc (0 : ℝ) (R₀ / 2) := ⟨hs₀_pos, min_le_left _ _⟩
      have h1 := hdist_le s₀ hs₀_mem
      have h2 : s₀ ≤ killJetL1Dist4 J₁ J₂ / (2 * (42 * K_lip)) := min_le_right _ _
      have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 42 * K_lip)
      have halg : (42 * K_lip) * (killJetL1Dist4 J₁ J₂ / (2 * (42 * K_lip))) =
          killJetL1Dist4 J₁ J₂ / 2 := by
        field_simp [ne_of_gt hKlip_pos]
      rw [halg] at h3
      linarith only [h1, h3, hpos]
    intro x_p hxp hnot_line ν₁ hν₁ hν₁_sq ν₂ hν₂ hν₂_sq J₁ J₂ hbd₁ hbd₂
    by_cases hne : ν₁ + ν₂ ≠ 0
    · exact hnon_antipodal x_p hxp ν₁ hν₁ hν₁_sq ν₂ hν₂ hν₂_sq hne J₁ J₂ hbd₁ hbd₂
    · push Not at hne
      have hν₂_eq : ν₂ = -ν₁ := eq_neg_of_add_eq_zero_right hne
      have hnν₁ : -ν₁ ∈ extNormalCone3 H_L x_p := hν₂_eq ▸ hν₂
      obtain ⟨ν₃, hν₃, hν₃_sq, hne13, hne23⟩ :=
        exists_third_unit_normal_of_not_isLineCone3
          (fun {α} h {t} ht => extNormalCone3_smul h ht) hν₁ hnν₁ hν₁_sq hnot_line
      obtain ⟨J₃, _, hbd₃⟩ := hray_limit_exists x_p hxp ν₃ hν₃ hν₃_sq
      have h13 := hnon_antipodal x_p hxp ν₁ hν₁ hν₁_sq ν₃ hν₃ hν₃_sq hne13 J₁ J₃ hbd₁ hbd₃
      have h23 := hnon_antipodal x_p hxp ν₂ hν₂ hν₂_sq ν₃ hν₃ hν₃_sq
        (by rwa [hν₂_eq]) J₂ J₃ hbd₂ hbd₃
      exact h13.trans h23.symm
  -- Define `J_loc p` for `p ∈ S_nonline_loc` by choosing any unit `ν ∈ extNormalCone3 H_L (e_chart.symm p)`
  let S_nonline_loc : Set Vec3 :=
    {p ∈ frontier H ∩ V_loc | ¬ IsLineCone3 (extNormalCone3 H p)}
  have hex_J_loc : ∀ p : Vec3, ∃ J_p : KillJet4,
      p ∈ frontier H ∩ V_loc →
      ¬ IsLineCone3 (extNormalCone3 H p) →
      ∀ ν ∈ extNormalCone3 H_L (e_chart.symm p), euclidSqFin 3 ν = 1 →
        Tendsto (fun s : ℝ => J_L (e_chart.symm p + s • ν)) (𝓝[>] 0) (𝓝 J_p) ∧
        ∀ s ∈ Ioc (0 : ℝ) (R₀ / 2),
          killJetL1Dist4 (J_L (e_chart.symm p + s • ν)) J_p ≤ (20 * K_lip) * s := by
    intro p
    by_cases hp : p ∈ frontier H ∩ V_loc ∧ ¬ IsLineCone3 (extNormalCone3 H p)
    · let x_p : Vec3 := e_chart.symm p
      have hφ_xp : φ_L x_p = p := e_chart.apply_symm_apply p
      have hxp_Bδ : x_p ∈ euclidBall3 0 δ_loc := by
        have hpV := hp.1.2
        rw [hV_loc_eq_pre] at hpV; exact hpV
      have hxp_norm := (mem_euclidBall3_iff_norm hδ_loc_pos).mp hxp_Bδ
      simp only [sub_zero] at hxp_norm
      have hxp_2δ : x_p ∈ frontier H_L ∩ euclidBall3 0 (2 * δ_loc) :=
        ⟨(hfr_iff x_p).mpr (by change φ_L x_p ∈ frontier H; rw [hφ_xp]; exact hp.1.1),
         (mem_euclidBall3_iff_norm (by positivity)).mpr
           (by simp only [sub_zero]; linarith only [hxp_norm, hδ_loc_pos])⟩
      have hxp_r2 : x_p ∈ frontier H_L ∩ euclidBall3 0 (r₀ / 2) :=
        ⟨hxp_2δ.1, (mem_euclidBall3_iff_norm (by positivity)).mpr
          (by simp only [sub_zero]; linarith only [hxp_norm, h4δ_le_R₀, h4R₀_lt, hR₀_pos])⟩
      have hnot_line_L : ¬ IsLineCone3 (extNormalCone3 H_L x_p) := by
        intro hline
        apply hp.2
        rw [← hφ_xp]
        exact (isLineCone3_linearChart_iff hL x_p).mpr hline
      obtain ⟨ν₀, hν₀, hν₀_sq⟩ := hfed2 x_p hxp_r2
      obtain ⟨J₀, hJ₀_lim, hJ₀_bd⟩ := hray_limit_exists x_p hxp_2δ ν₀ hν₀ hν₀_sq
      refine ⟨J₀, fun _ _ ν hν hν_sq => ?_⟩
      obtain ⟨J_ν, hJν_lim, hJν_bd⟩ := hray_limit_exists x_p hxp_2δ ν hν hν_sq
      have heq := hray_indep x_p hxp_2δ hnot_line_L ν hν hν_sq ν₀ hν₀ hν₀_sq J_ν J₀ hJν_bd hJ₀_bd
      rw [← heq]
      exact ⟨hJν_lim, hJν_bd⟩
    · exact ⟨0, fun h1 h2 => False.elim (hp ⟨h1, h2⟩)⟩
  choose J_loc hJ_loc_ray using hex_J_loc
  -- Filter convergence `Tendsto (killingJetSlice3 S Z) (𝓝[V_loc \ H] p) (𝓝 (J_loc p))`
  have hJ_loc_tendsto :
      ∀ p ∈ frontier H ∩ V_loc, ¬ IsLineCone3 (extNormalCone3 H p) →
        Tendsto (killingJetSlice3 S Z) (𝓝[V_loc \ H] p) (𝓝 (J_loc p)) := by
    intro p hp hnot_line
    rw [tendsto_killJet4_iff_l1Dist]
    let x_p : Vec3 := e_chart.symm p
    have hφ_xp : φ_L x_p = p := e_chart.apply_symm_apply p
    have hxp_Bδ : x_p ∈ euclidBall3 0 δ_loc := by
      have hpV := hp.2; rw [hV_loc_eq_pre] at hpV; exact hpV
    have hxp_norm := (mem_euclidBall3_iff_norm hδ_loc_pos).mp hxp_Bδ
    simp only [sub_zero] at hxp_norm
    have hxp_HL : x_p ∈ H_L := by
      rw [← hHL_closed.closure_eq]
      exact ((hfr_iff x_p).mpr (by change φ_L x_p ∈ frontier H; rw [hφ_xp]; exact hp.1)).1
    have hxp_r2 : x_p ∈ frontier H_L ∩ euclidBall3 0 (r₀ / 2) :=
      ⟨(hfr_iff x_p).mpr (by change φ_L x_p ∈ frontier H; rw [hφ_xp]; exact hp.1),
       (mem_euclidBall3_iff_norm (by positivity)).mpr
         (by simp only [sub_zero]; linarith only [hxp_norm, h4δ_le_R₀, h4R₀_lt, hR₀_pos])⟩
    -- Reduce via `e_chart` homeomorphism to `x → x_p` in `euclidBall3 0 δ_loc \ H_L`
    suffices hchart_lim :
        Tendsto (fun x => killJetL1Dist4 (J_L x) (J_loc p))
          (𝓝[euclidBall3 0 δ_loc \ H_L] x_p) (𝓝 0) by
      have hmaps : MapsTo e_chart.symm (V_loc \ H) (euclidBall3 0 δ_loc \ H_L) := by
        intro q ⟨hqV, hqnotH⟩
        rw [hV_loc_eq_pre] at hqV
        refine ⟨hqV, fun hHL => hqnotH ?_⟩
        have : e_chart (e_chart.symm q) ∈ H := hHL
        rwa [e_chart.apply_symm_apply q] at this
      have hnhds : Tendsto e_chart.symm (𝓝[V_loc \ H] p)
          (𝓝[euclidBall3 0 δ_loc \ H_L] x_p) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (e_chart.symm.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
          (eventually_nhdsWithin_of_forall fun q hq => hmaps hq)
      have hcomp := hchart_lim.comp hnhds
      refine hcomp.congr' (eventually_nhdsWithin_of_forall fun q _ => ?_)
      show killJetL1Dist4 (J_L (e_chart.symm q)) (J_loc p) =
        killJetL1Dist4 (killingJetSlice3 S Z q) (J_loc p)
      dsimp [J_L]
      rw [show φ_L (e_chart.symm q) = q from e_chart.apply_symm_apply q]
    by_contra hnot_t
    rw [Metric.tendsto_nhdsWithin_nhds] at hnot_t
    push Not at hnot_t
    obtain ⟨ε, hε_pos, hbad_all⟩ := hnot_t
    have hex_seq : ∀ k : ℕ, ∃ x_k ∈ euclidBall3 0 δ_loc \ H_L,
        dist x_k x_p < 1 / ((k : ℝ) + 1) ∧
        ε ≤ killJetL1Dist4 (J_L x_k) (J_loc p) := by
      intro k
      obtain ⟨x_k, hxk_mem, hxk_dist, hxk_ge⟩ :=
        hbad_all (1 / ((k : ℝ) + 1)) (by positivity)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (killJetL1Dist4_nonneg _ _)] at hxk_ge
      exact ⟨x_k, hxk_mem, hxk_dist, hxk_ge⟩
    choose x_seq hx_mem hx_dist hx_ge_ε using hex_seq
    have hx_lim : Tendsto x_seq atTop (𝓝 x_p) := by
      rw [Metric.tendsto_atTop]
      intro η_d hη_d
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / η_d)
      refine ⟨N, fun k hk => (hx_dist k).trans ?_⟩
      have hN_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      rw [div_lt_iff₀ hN_pos]
      have hk_ge : (N : ℝ) ≤ k := Nat.cast_le.mpr hk
      have h1 := (div_lt_iff₀ hη_d).mp hN
      nlinarith only [h1, hk_ge, hη_d]
    have hproj_all : ∀ k : ℕ, ∃ (p_k ν_k : Vec3) (d_k : ℝ),
        p_k ∈ H_L ∧ p_k ∈ frontier H_L ∧
        0 < d_k ∧ d_k ≤ euclidNorm3 (x_seq k - x_p) ∧
        euclidSqFin 3 ν_k = 1 ∧
        ν_k ∈ extNormalCone3 H_L p_k ∧
        x_seq k = p_k + d_k • ν_k := by
      intro k
      obtain ⟨p_k, ν_k, d_k, hpH, hpfr, hd_pos, hd_le, _, hν_sq, hν_c, hxeq⟩ :=
        frontier_and_unit_normal_of_nearest_proj3 hHL_closed hxp_HL (hx_mem k).2
      exact ⟨p_k, ν_k, d_k, hpH, hpfr, hd_pos, hd_le, hν_sq, hν_c, hxeq⟩
    choose p_seq ν_seq d_seq hp_HL hp_fr hd_pos hd_le_xp hν_sq hν_cone hx_decomp using hproj_all
    have hnorm_sub_lim0 : Tendsto (fun k => euclidNorm3 (x_seq k - x_p)) atTop (𝓝 0) := by
      have hc : Continuous (fun z : Vec3 => euclidNorm3 (z - x_p)) :=
        Real.continuous_sqrt.comp (contDiff_euclidSqFin_sub 3 x_p).continuous
      have h0 := (hc.tendsto x_p).comp hx_lim
      change Tendsto (fun k => euclidNorm3 (x_seq k - x_p)) atTop (𝓝 (euclidNorm3 (x_p - x_p))) at h0
      rwa [sub_self, (euclidNorm3_eq_zero_iff 0).mpr rfl] at h0
    have hd_lim0 : Tendsto d_seq atTop (𝓝 0) :=
      squeeze_zero (fun k => (hd_pos k).le) hd_le_xp hnorm_sub_lim0
    have hp_lim : Tendsto p_seq atTop (𝓝 x_p) := by
      rw [Metric.tendsto_atTop]
      intro η_d hη_d
      have h1 : Tendsto (fun k => euclidNorm3 (x_seq k - x_p) + d_seq k) atTop (𝓝 (0 + 0)) :=
        hnorm_sub_lim0.add hd_lim0
      rw [add_zero] at h1
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp h1) η_d hη_d
      refine ⟨N, fun k hk => ?_⟩
      rw [dist_eq_norm]
      have hnorm_le := norm_pi_le_euclidNorm3 (p_seq k - x_p)
      have hνk_norm : euclidNorm3 (ν_seq k) = 1 := by
        rw [euclidNorm3_eq_sqrt, hν_sq k, Real.sqrt_one]
      have hpk_rew : p_seq k - x_p = (x_seq k - x_p) + (-d_seq k) • ν_seq k := by
        rw [hx_decomp k]; ext i; simp; ring
      have htri : euclidNorm3 (p_seq k - x_p) ≤ euclidNorm3 (x_seq k - x_p) + d_seq k := by
        rw [hpk_rew]
        have h_add := euclidNorm3_add_le (x_seq k - x_p) ((-d_seq k) • ν_seq k)
        rw [euclidNorm3_smul, abs_neg, abs_of_pos (hd_pos k), hνk_norm, mul_one] at h_add
        exact h_add
      have hNk := hN k hk
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (add_nonneg (euclidNorm3_nonneg _) (hd_pos k).le)] at hNk
      linarith only [hnorm_le, htri, hNk]
    -- Eventually `p_seq k ∈ frontier H_L ∩ euclidBall3 0 (2 * δ_loc)`
    have hp_ev_2δ : ∀ᶠ k in atTop, p_seq k ∈ frontier H_L ∩ euclidBall3 0 (2 * δ_loc) := by
      have hopen : IsOpen (euclidBall3 0 (2 * δ_loc)) := isOpen_euclidBall3 0 (2 * δ_loc)
      have hxp_in : x_p ∈ euclidBall3 0 (2 * δ_loc) :=
        (mem_euclidBall3_iff_norm (by positivity)).mpr
          (by simp only [sub_zero]; linarith only [hxp_norm, hδ_loc_pos])
      filter_upwards [hp_lim.eventually (hopen.mem_nhds hxp_in)] with k hk
      exact ⟨hp_fr k, hk⟩
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hp_ev_2δ
    let p_sh : ℕ → Vec3 := fun k => p_seq (k + N₀)
    let ν_sh : ℕ → Vec3 := fun k => ν_seq (k + N₀)
    let d_sh : ℕ → ℝ := fun k => d_seq (k + N₀)
    obtain ⟨ν_lim, φ_sub, hφ_mono, hν_lim_sq, hν_sub_lim⟩ :=
      exists_subseq_unit_vec3 (fun k => hν_sq (k + N₀))
    have hp_sh_lim : Tendsto p_sh atTop (𝓝 x_p) := hp_lim.comp (tendsto_add_atTop_nat N₀)
    have hp_sub_lim : Tendsto (p_sh ∘ φ_sub) atTop (𝓝 x_p) := hp_sh_lim.comp hφ_mono.tendsto_atTop
    have hd_sub_lim : Tendsto (d_sh ∘ φ_sub) atTop (𝓝 0) :=
      (hd_lim0.comp (tendsto_add_atTop_nat N₀)).comp hφ_mono.tendsto_atTop
    have hν_lim_cone : ν_lim ∈ extNormalCone3 H_L x_p := by
      refine hfed3 hxp_r2 (p_sh ∘ φ_sub) (ν_sh ∘ φ_sub) ν_lim (fun k => ?_) hp_sub_lim hν_sub_lim
      have hk2δ := hN₀ (φ_sub k + N₀) (Nat.le_add_left N₀ _)
      have hkn := (mem_euclidBall3_iff_norm (by positivity)).mp hk2δ.2
      simp only [sub_zero] at hkn
      refine ⟨⟨hk2δ.1, (mem_euclidBall3_iff_norm (by positivity)).mpr ?_⟩,
        hν_cone (φ_sub k + N₀)⟩
      change euclidNorm3 (p_seq (φ_sub k + N₀) - 0) < r₀ / 2
      simp only [sub_zero]
      linarith only [hkn, h4δ_le_R₀, h4R₀_lt, hR₀_pos]
    -- Pick fixed small step `τ > 0`
    let τ : ℝ := min (R₀ / 4) (ε / (4 * (22 * K_lip + 1)))
    have hτ_pos : 0 < τ := lt_min (by positivity) (by positivity)
    have hτ_mem : τ ∈ Ioc (0 : ℝ) (R₀ / 2) :=
      ⟨hτ_pos, (min_le_left _ _).trans (by linarith only [hR₀_pos])⟩
    have hxp_2δ : x_p ∈ frontier H_L ∩ euclidBall3 0 (2 * δ_loc) :=
      ⟨hxp_r2.1, (mem_euclidBall3_iff_norm (by positivity)).mpr
        (by simp only [sub_zero]; linarith only [hxp_norm, hδ_loc_pos])⟩
    have hJ_τ_Jp : killJetL1Dist4 (J_L (x_p + τ • ν_lim)) (J_loc p) ≤ (20 * K_lip) * τ :=
      ((hJ_loc_ray p hp hnot_line ν_lim hν_lim_cone hν_lim_sq).2) τ hτ_mem
    have hz_τ_in : x_p + τ • ν_lim ∈ euclidBall3 0 R₀ \ H_L :=
      hray_mem hxp_2δ hν_lim_cone hν_lim_sq hτ_mem
    have hz_sub_lim :
        Tendsto (fun k => (p_sh (φ_sub k)) + τ • (ν_sh (φ_sub k))) atTop
          (𝓝 (x_p + τ • ν_lim)) :=
      hp_sub_lim.add (hν_sub_lim.const_smul τ)
    have hJL_sub_lim :
        Tendsto (fun k => killJetL1Dist4 (J_L (p_sh (φ_sub k) + τ • ν_sh (φ_sub k)))
          (J_L (x_p + τ • ν_lim))) atTop (𝓝 0) :=
      tendsto_killJet4_iff_l1Dist.mp
        ((hJL_contAt _ hz_τ_in).tendsto.comp hz_sub_lim)
    have h1_ev : ∀ᶠ k in atTop, d_sh (φ_sub k) < τ :=
      hd_sub_lim.eventually (gt_mem_nhds hτ_pos)
    have h2_ev : ∀ᶠ k in atTop,
        killJetL1Dist4 (J_L (p_sh (φ_sub k) + τ • ν_sh (φ_sub k)))
          (J_L (x_p + τ • ν_lim)) < ε / 4 := by
      filter_upwards [(Metric.tendsto_nhds.mp hJL_sub_lim) (ε / 4) (by positivity)] with k hk
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (killJetL1Dist4_nonneg _ _)] at hk
    obtain ⟨k₀, hk₀_d, hk₀_mid⟩ := (h1_ev.and h2_ev).exists
    let idx : ℕ := φ_sub k₀ + N₀
    have hidx_2δ : p_seq idx ∈ frontier H_L ∩ euclidBall3 0 (2 * δ_loc) :=
      hN₀ idx (Nat.le_add_left N₀ _)
    have hd_lt_τ : d_seq idx < τ := hk₀_d
    have hseg_ray : ∀ t ∈ Icc (0 : ℝ) 1,
        (p_seq idx + d_seq idx • ν_seq idx) +
          t • ((p_seq idx + τ • ν_seq idx) - (p_seq idx + d_seq idx • ν_seq idx)) ∈
          euclidBall3 0 R₀ \ H_L := by
      intro t ht
      have hrew :
          (p_seq idx + d_seq idx • ν_seq idx) +
            t • ((p_seq idx + τ • ν_seq idx) - (p_seq idx + d_seq idx • ν_seq idx)) =
          p_seq idx + ((1 - t) * d_seq idx + t * τ) • ν_seq idx := by
        ext i; simp; ring
      rw [hrew]
      refine hray_mem hidx_2δ (hν_cone idx) (hν_sq idx) ⟨?_, ?_⟩
      · have h_1 : 0 ≤ (1 - t) * d_seq idx := mul_nonneg (sub_nonneg.mpr ht.2) (hd_pos idx).le
        have h_2 : 0 ≤ t * τ := mul_nonneg ht.1 hτ_pos.le
        rcases eq_or_lt_of_le ht.1 with rfl | ht_p
        · simpa using hd_pos idx
        · have : 0 < t * τ := mul_pos ht_p hτ_pos
          linarith only [h_1, this]
      · have h_1 : (1 - t) * d_seq idx ≤ (1 - t) * τ :=
          mul_le_mul_of_nonneg_left hd_lt_τ.le (sub_nonneg.mpr ht.2)
        linarith only [h_1, hτ_mem.2]
    have hray_diff := hJL_seg_lip hseg_ray
    rw [← hx_decomp idx] at hray_diff
    have hν_idx_norm : euclidNorm3 (ν_seq idx) = 1 := by
      rw [euclidNorm3_eq_sqrt, hν_sq idx, Real.sqrt_one]
    have hdiff_τ : euclidNorm3 ((p_seq idx + τ • ν_seq idx) - x_seq idx) ≤ τ := by
      rw [hx_decomp idx]
      have : (p_seq idx + τ • ν_seq idx) - (p_seq idx + d_seq idx • ν_seq idx) =
          (τ - d_seq idx) • ν_seq idx := by ext i; simp; ring
      rw [this, euclidNorm3_smul, hν_idx_norm, mul_one, abs_of_pos (sub_pos.mpr hd_lt_τ)]
      linarith only [hd_pos idx]
    have hstep1_raw : killJetL1Dist4 (J_L (p_seq idx + τ • ν_seq idx)) (J_L (x_seq idx)) ≤
        K_lip * τ :=
      hray_diff.trans (mul_le_mul_of_nonneg_left hdiff_τ hKlip_pos.le)
    have hstep1 : killJetL1Dist4 (J_L (x_seq idx)) (J_L (p_seq idx + τ • ν_seq idx)) ≤
        K_lip * τ := by
      rwa [killJetL1Dist4_comm]
    have ht_a := killJetL1Dist4_triangle (J_L (x_seq idx))
      (J_L (p_seq idx + τ • ν_seq idx)) (J_loc p)
    have ht_b := killJetL1Dist4_triangle (J_L (p_seq idx + τ • ν_seq idx))
      (J_L (x_p + τ • ν_lim)) (J_loc p)
    have hτ_le_ε : (21 * K_lip) * τ < ε / 2 := by
      have h1 : τ ≤ ε / (4 * (22 * K_lip + 1)) := min_le_right _ _
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 21 * K_lip)
      have h3 : (21 * K_lip) * (ε / (4 * (22 * K_lip + 1))) <
          (22 * K_lip + 1) * (ε / (4 * (22 * K_lip + 1))) :=
        mul_lt_mul_of_pos_right (by linarith only [hKlip_pos]) (by positivity)
      have halg : (22 * K_lip + 1) * (ε / (4 * (22 * K_lip + 1))) = ε / 4 := by
        field_simp [show (22 * K_lip + 1 : ℝ) ≠ 0 by positivity]
      linarith only [h2, h3, halg, hε_pos]
    have hge := hx_ge_ε idx
    change killJetL1Dist4 (J_L (p_seq idx + τ • ν_seq idx)) (J_L (x_p + τ • ν_lim)) < ε / 4 at hk₀_mid
    change killJetL1Dist4 (J_L (x_p + τ • ν_lim)) (J_loc p) ≤ (20 * K_lip) * τ at hJ_τ_Jp
    linarith only [hge, ht_a, ht_b, hstep1, hk₀_mid, hJ_τ_Jp, hτ_le_ε, hε_pos]
  -- Continuity of `J_loc` on `S_nonline_loc`
  have hJ_loc_cont : ContinuousOn J_loc S_nonline_loc := by
    intro p hp_S
    rw [ContinuousWithinAt, tendsto_killJet4_iff_l1Dist]
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ :=
      Metric.tendsto_nhdsWithin_nhds.mp
        (tendsto_killJet4_iff_l1Dist.mp (hJ_loc_tendsto p hp_S.1 hp_S.2))
        (ε / 2) (half_pos hε)
    refine ⟨δ₁ / 2, half_pos hδ₁_pos, fun q hq_S hqp_dist => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (killJetL1Dist4_nonneg _ _)]
    have hne_bot : (𝓝[V_loc \ H] q).NeBot :=
      nhdsWithin_sdiff_neBot_of_mem_frontier hV_loc_open hq_S.1
    have hq_lim := tendsto_killJet4_iff_l1Dist.mp (hJ_loc_tendsto q hq_S.1 hq_S.2)
    have hev1 : ∀ᶠ z in 𝓝[V_loc \ H] q,
        killJetL1Dist4 (killingJetSlice3 S Z z) (J_loc q) < ε / 2 := by
      filter_upwards [(Metric.tendsto_nhds.mp hq_lim) (ε / 2) (half_pos hε)] with z hz
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (killJetL1Dist4_nonneg _ _)] at hz
    have hev2 : ∀ᶠ z in 𝓝[V_loc \ H] q, dist z q < δ₁ / 2 :=
      eventually_nhds_iff.mpr ⟨Metric.ball q (δ₁ / 2), fun _ hz => hz,
        Metric.isOpen_ball, Metric.mem_ball_self (half_pos hδ₁_pos)⟩ |>.filter_mono
        nhdsWithin_le_nhds
    have hev3 : ∀ᶠ z in 𝓝[V_loc \ H] q, z ∈ V_loc \ H := self_mem_nhdsWithin
    obtain ⟨z, ⟨hz_q, hz_dist⟩, hz_VH⟩ := ((hev1.and hev2).and hev3).exists
    have hzp_dist : dist z p < δ₁ := by
      have htri := dist_triangle z q p
      linarith only [htri, hz_dist, hqp_dist]
    have hz_p := hδ₁_sub hz_VH hzp_dist
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (killJetL1Dist4_nonneg _ _)] at hz_p
    have htri_J := killJetL1Dist4_triangle (J_loc q) (killingJetSlice3 S Z z) (J_loc p)
    have hcomm_J := killJetL1Dist4_comm (J_loc q) (killingJetSlice3 S Z z)
    linarith only [htri_J, hcomm_J, hz_q, hz_p]
  -- Assemble all conclusions of `maximal_ext_local_jet_bounds_and_limit`
  refine ⟨V_loc, C_loc, c_loc, J_loc, hV_loc_open, hq₀_Vloc, hV_loc_erg, hV_loc_sdiff,
    hCloc_ge1, hc_loc_pos, hc_loc_le1,
    fun q ⟨hqV, hqnotH⟩ => ?_,
    fun p ⟨hp_fr, hpV⟩ α hα => ?_,
    hJ_loc_cont,
    fun p hp hnot_line => ?_⟩
  · rcases hqV with ⟨x, hxB, rfl⟩
    have hxR₀ : x ∈ euclidBall3 0 R₀ \ H_L := by
      refine ⟨(mem_euclidBall3_iff_norm hR₀_pos).mpr ?_, hqnotH⟩
      have hn := (mem_euclidBall3_iff_norm hδ_loc_pos).mp hxB
      linarith only [hn, h4δ_le_R₀, hδ_loc_pos]
    have hb := hbounds_R₀ x hxR₀
    exact ⟨hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.1, hb.2.2.2.2.2.2.1,
      hb.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2⟩
  · rcases hpV with ⟨x_p, hxp_Bδ, rfl⟩
    have hxp_2δ : x_p ∈ frontier H_L ∩ euclidBall3 0 (2 * δ_loc) := by
      have hn := (mem_euclidBall3_iff_norm hδ_loc_pos).mp hxp_Bδ
      exact ⟨(hfr_iff x_p).mpr (by change φ_L x_p ∈ frontier H; exact hp_fr),
        (mem_euclidBall3_iff_norm (by positivity)).mpr (by linarith only [hn, hδ_loc_pos])⟩
    exact hspacelike_2δ x_p hxp_2δ α hα
  · have hJ_lim := hJ_loc_tendsto p hp hnot_line
    let Z_p : Vec4 := vecFromKillJet4 S.g (spacetimePoint4 0 p) (J_loc p)
    have hp_Ω : spacetimePoint4 0 p ∈ stationaryCylinder4 S.Ω₃ :=
      (mem_stationaryCylinder4_spacetimePoint4 S.Ω₃ 0 p).mpr (S.Q_sub_Ω₃ (hV_loc_erg hp.2).1)
    have hUΩ_open := isOpen_stationaryCylinder4 S.isOpen_Ω₃
    have hdet_p : (S.g (spacetimePoint4 0 p)).det ≠ 0 :=
      ne_of_lt (S.vacuum.lorentzian _ hp_Ω).det_neg
    -- `Z(0, q) → Z_p` as `q → p` in `V_loc \ H`
    have hZ_lim : Tendsto (fun q => Z (spacetimePoint4 0 q)) (𝓝[V_loc \ H] p) (𝓝 Z_p) := by
      rw [tendsto_pi_nhds]
      intro μ
      have hgi_lim : ∀ ν : Fin 4,
          Tendsto (fun q => (S.g (spacetimePoint4 0 q))⁻¹ μ ν) (𝓝[V_loc \ H] p)
            (𝓝 ((S.g (spacetimePoint4 0 p))⁻¹ μ ν)) := fun ν => by
        have hca : ContinuousAt (fun y => (S.g y)⁻¹ μ ν) (spacetimePoint4 0 p) :=
          (contDiffAt_matrix_inv_entry4
            (fun a b => (S.vacuum.smooth a b).contDiffAt (hUΩ_open.mem_nhds hp_Ω))
            hdet_p μ ν).continuousAt
        have hpt_ca : ContinuousAt (spacetimePoint4 0) p :=
          (contDiff_spacetimePoint4.continuous.comp
            (continuous_const.prodMk continuous_id)).continuousAt
        exact (hca.tendsto.comp hpt_ca.tendsto).mono_left nhdsWithin_le_nhds
      have hJ1_lim : ∀ ν : Fin 4,
          Tendsto (fun q => (killingJetSlice3 S Z q).1 ν) (𝓝[V_loc \ H] p)
            (𝓝 ((J_loc p).1 ν)) := fun ν =>
        ((continuous_apply ν).comp continuous_fst).continuousAt.tendsto.comp hJ_lim
      have hsum_lim :
          Tendsto (fun q => ∑ ν : Fin 4,
            (S.g (spacetimePoint4 0 q))⁻¹ μ ν * (killingJetSlice3 S Z q).1 ν)
            (𝓝[V_loc \ H] p) (𝓝 (Z_p μ)) := by
        dsimp [Z_p, vecFromKillJet4]
        exact tendsto_finsetSum univ fun ν _ => (hgi_lim ν).mul (hJ1_lim ν)
      refine hsum_lim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with q hq
      have hq_W : q ∈ extDomain3 S P H := (by rwa [hV_loc_sdiff] at hq : _ ∈ V_loc ∩ _).2
      have hq_Ω : spacetimePoint4 0 q ∈ stationaryCylinder4 S.Ω₃ :=
        (mem_stationaryCylinder4_spacetimePoint4 S.Ω₃ 0 q).mpr (S.Q_sub_Ω₃ (hadm.W_sub_Q hq_W))
      have hdet_q : IsUnit (S.g (spacetimePoint4 0 q)).det :=
        isUnit_iff_ne_zero.mpr (ne_of_lt (S.vacuum.lorentzian _ hq_Ω).det_neg)
      exact congr_fun (vecFromKillJet4_killingJet4 S.g Z hdet_q) μ
    -- `quadForm3 (quotientMetric3 S p) (spatialProj4 Z_p) ≤ -c_loc ^ 2`
    have hZ3_lim :
        Tendsto (fun q => spatialProj4 (Z (spacetimePoint4 0 q))) (𝓝[V_loc \ H] p)
          (𝓝 (spatialProj4 Z_p)) := by
      rw [tendsto_pi_nhds] at hZ_lim ⊢
      exact fun i => hZ_lim i.succ
    have hquad_lim :
        Tendsto (fun q => quadForm3 (quotientMetric3 S q)
          (spatialProj4 (Z (spacetimePoint4 0 q)))) (𝓝[V_loc \ H] p)
          (𝓝 (quadForm3 (quotientMetric3 S p) (spatialProj4 Z_p))) := by
      unfold quadForm3 bilinForm3
      refine tendsto_finsetSum univ fun i _ => tendsto_finsetSum univ fun j _ => ?_
      have hh_ca : ContinuousAt (fun q => quotientMetric3 S q i j) p :=
        (contDiffOn_quotientMetric3 S i j).continuousOn.continuousAt
          (S.isOpen_Ω₃.mem_nhds (S.Q_sub_Ω₃ (hV_loc_erg hp.2).1))
      rw [tendsto_pi_nhds] at hZ3_lim
      exact ((hZ3_lim i).mul (hh_ca.tendsto.mono_left nhdsWithin_le_nhds)).mul (hZ3_lim j)
    have hne_p : (𝓝[V_loc \ H] p).NeBot :=
      nhdsWithin_sdiff_neBot_of_mem_frontier hV_loc_open hp
    have hquad_le : quadForm3 (quotientMetric3 S p) (spatialProj4 Z_p) ≤ -(c_loc ^ 2) := by
      refine le_of_tendsto hquad_lim ?_
      filter_upwards [self_mem_nhdsWithin] with q hq
      have hq_W : q ∈ extDomain3 S P H := (by rwa [hV_loc_sdiff] at hq : _ ∈ V_loc ∩ _).2
      have hq_Wp : q ∈ extDomain3 S P H ∩ S.openErgoregion3 := ⟨hq_W, hV_loc_erg hq.1⟩
      have hq_quad : quadForm3 (quotientMetric3 S q)
          (spatialProj4 (Z (spacetimePoint4 0 q))) = -(ρ q) ^ 2 :=
        (hρ_props q hq_Wp).2.1
      rw [hq_quad]
      rcases hq.1 with ⟨x, hxB, rfl⟩
      have hxR₀ : x ∈ euclidBall3 0 R₀ \ H_L := by
        refine ⟨(mem_euclidBall3_iff_norm hR₀_pos).mpr ?_, hq.2⟩
        have hn := (mem_euclidBall3_iff_norm hδ_loc_pos).mp hxB
        linarith only [hn, h4δ_le_R₀, hδ_loc_pos]
      have hρ_lo : c_loc ≤ ρ (e_chart x) := (hbounds_R₀ x hxR₀).2.2.2.2.2.2.2.1
      have hsq : c_loc ^ 2 ≤ (ρ (e_chart x)) ^ 2 :=
        sq_le_sq' (by linarith only [hc_loc_pos, hρ_lo]) hρ_lo
      linarith only [hsq]
    -- `euclidDot3 α (spatialProj4 Z_p) = 0` for all `α ∈ extNormalCone3 H p`
    let x_p : Vec3 := e_chart.symm p
    have hφ_xp : φ_L x_p = p := e_chart.apply_symm_apply p
    have hxp_Bδ : x_p ∈ euclidBall3 0 δ_loc := by
      have hpV := hp.2; rw [hV_loc_eq_pre] at hpV; exact hpV
    have hxp_norm := (mem_euclidBall3_iff_norm hδ_loc_pos).mp hxp_Bδ
    simp only [sub_zero] at hxp_norm
    have hxp_2δ : x_p ∈ frontier H_L ∩ euclidBall3 0 (2 * δ_loc) :=
      ⟨(hfr_iff x_p).mpr (by change φ_L x_p ∈ frontier H; rw [hφ_xp]; exact hp.1),
       (mem_euclidBall3_iff_norm (by positivity)).mpr
         (by simp only [sub_zero]; linarith only [hxp_norm, hδ_loc_pos])⟩
    have horth_Zp : ∀ α ∈ extNormalCone3 H p, euclidDot3 α (spatialProj4 Z_p) = 0 := by
      intro α hα
      by_cases hα0 : α = 0
      · subst hα0; unfold euclidDot3; simp
      · let β : Vec3 := L.transpose.mulVec α
        have hβ_cone : β ∈ extNormalCone3 H_L x_p :=
          (mem_extNormalCone3_linearChart_iff hL).mp
            (by change α ∈ extNormalCone3 H (φ_L x_p); rwa [hφ_xp])
        have hβ_ne : β ≠ 0 := by
          intro h0; apply hα0
          have := congr_arg (L⁻¹).transpose.mulVec h0
          rwa [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, Matrix.mul_nonsing_inv L hL,
            Matrix.transpose_one, Matrix.one_mulVec, Matrix.mulVec_zero] at this
        have hβ_pos : 0 < euclidNorm3 β :=
          lt_of_le_of_ne (euclidNorm3_nonneg β) fun h0 =>
            hβ_ne ((euclidNorm3_eq_zero_iff β).mp h0.symm)
        let ν : Vec3 := (euclidNorm3 β)⁻¹ • β
        have hν_cone : ν ∈ extNormalCone3 H_L x_p :=
          extNormalCone3_smul hβ_cone (inv_nonneg.mpr hβ_pos.le)
        have hν_sq : euclidSqFin 3 ν = 1 := by
          dsimp [ν]; rw [euclidSq3_smul, ← sq_euclidNorm3']; field_simp [ne_of_gt hβ_pos]
        obtain ⟨V_xp, hdot_ν, hV_seq_lim⟩ := htang_V_2δ x_p hxp_2δ ν hν_cone hν_sq
        -- Sequence `z_k = x_p + s_k • ν ∈ euclidBall3 (x_p + R₀ • ν) R₀ ∩ (euclidBall3 0 δ_loc \ H_L)`
        let s_step : ℝ := min (R₀ / 2) ((δ_loc - euclidNorm3 x_p) / 2)
        have hs_step_pos : 0 < s_step :=
          lt_min (half_pos hR₀_pos) (half_pos (sub_pos.mpr hxp_norm))
        let z_seq : ℕ → Vec3 := fun k => x_p + (s_step / ((k : ℝ) + 2)) • ν
        have hν_norm : euclidNorm3 ν = 1 := by rw [euclidNorm3_eq_sqrt, hν_sq, Real.sqrt_one]
        have hz_in_ballR : ∀ k : ℕ, z_seq k ∈ euclidBall3 (x_p + R₀ • ν) R₀ := by
          intro k
          rw [mem_euclidBall3_iff_norm hR₀_pos]
          have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          have hk2_ge1 : (1 : ℝ) ≤ (k : ℝ) + 2 := by linarith only [hk_nn]
          have hsk_pos : 0 < s_step / ((k : ℝ) + 2) := by positivity
          have hsk_lt : s_step / ((k : ℝ) + 2) < R₀ := by
            have h1 : s_step / ((k : ℝ) + 2) ≤ s_step :=
              div_le_self hs_step_pos.le hk2_ge1
            have h2 : s_step ≤ R₀ / 2 := min_le_left _ _
            linarith only [h1, h2, hR₀_pos]
          have hrew : z_seq k - (x_p + R₀ • ν) = (s_step / ((k : ℝ) + 2) - R₀) • ν := by
            dsimp [z_seq]; ext i; simp; ring
          rw [hrew, euclidNorm3_smul, hν_norm, mul_one, abs_of_neg (sub_neg.mpr hsk_lt)]
          linarith only [hsk_pos]
        have hz_in_VH : ∀ k : ℕ, φ_L (z_seq k) ∈ V_loc \ H := by
          intro k
          have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          have hk2_ge1 : (1 : ℝ) ≤ (k : ℝ) + 2 := by linarith only [hk_nn]
          have hsk_pos : 0 < s_step / ((k : ℝ) + 2) := by positivity
          have hsk_le : s_step / ((k : ℝ) + 2) ≤ s_step :=
            div_le_self hs_step_pos.le hk2_ge1
          have hsk_mem : s_step / ((k : ℝ) + 2) ∈ Ioc (0 : ℝ) (R₀ / 2) :=
            ⟨hsk_pos, hsk_le.trans (min_le_left _ _)⟩
          have hnotH := (hray_mem hxp_2δ hν_cone hν_sq hsk_mem).2
          have hz_Bδ : z_seq k ∈ euclidBall3 0 δ_loc := by
            rw [mem_euclidBall3_iff_norm hδ_loc_pos]; simp only [sub_zero]
            have h1 := euclidNorm3_add_le x_p ((s_step / ((k : ℝ) + 2)) • ν)
            rw [euclidNorm3_smul, abs_of_pos hsk_pos, hν_norm, mul_one] at h1
            have h2 : s_step ≤ (δ_loc - euclidNorm3 x_p) / 2 := min_le_right _ _
            linarith only [h1, hsk_le, h2, hxp_norm]
          exact ⟨⟨z_seq k, hz_Bδ, rfl⟩, hnotH⟩
        have hz_lim : Tendsto z_seq atTop (𝓝 x_p) := by
          have h1 : Tendsto (fun k : ℕ => ((k : ℝ) + 2)) atTop atTop :=
            tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
          have h2 : Tendsto (fun k : ℕ => s_step / ((k : ℝ) + 2)) atTop (𝓝 0) := by
            simpa [div_eq_mul_inv] using tendsto_const_nhds.mul h1.inv_tendsto_atTop
          simpa [z_seq] using tendsto_const_nhds.add (h2.smul_const ν)
        have hφz_lim : Tendsto (fun k => φ_L (z_seq k)) atTop (𝓝 p) := by
          have h0 := (e_chart.continuous.tendsto x_p).comp hz_lim
          change Tendsto (fun k => φ_L (z_seq k)) atTop (𝓝 (φ_L x_p)) at h0
          rwa [hφ_xp] at h0
        have hφz_nhdsW : Tendsto (fun k => φ_L (z_seq k)) atTop (𝓝[V_loc \ H] p) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hφz_lim
            (Eventually.of_forall hz_in_VH)
        have hV_lim1 := hV_seq_lim z_seq hz_in_ballR hz_lim
        have hρ_lim_p : Tendsto (fun k => ρ (φ_L (z_seq k))) atTop
            (𝓝 (Real.sqrt (-quadForm3 (quotientMetric3 S p) (spatialProj4 Z_p)))) := by
          have h1 := (Real.continuous_sqrt.tendsto _).comp (hquad_lim.neg.comp hφz_nhdsW)
          refine h1.congr fun k => ?_
          have hqk := hz_in_VH k
          have hqW : φ_L (z_seq k) ∈ extDomain3 S P H :=
            (by rwa [hV_loc_sdiff] at hqk : _ ∈ V_loc ∩ _).2
          have hquad_k := (hρ_props _ ⟨hqW, hV_loc_erg hqk.1⟩).2.1
          dsimp only [Function.comp]
          rw [hquad_k, neg_neg, Real.sqrt_sq (hρ_props _ ⟨hqW, hV_loc_erg hqk.1⟩).1.le]
        let ρ_p : ℝ := Real.sqrt (-quadForm3 (quotientMetric3 S p) (spatialProj4 Z_p))
        have hZp_eq : spatialProj4 Z_p = ρ_p • (L.mulVec V_xp) := by
          have hprod_lim :
              Tendsto (fun k => ρ (φ_L (z_seq k)) •
                ((ρ (φ_L (z_seq k)))⁻¹ • spatialProj4 (Z (spacetimePoint4 0 (φ_L (z_seq k))))))
                atTop (𝓝 (ρ_p • (L.mulVec V_xp))) :=
            hρ_lim_p.smul hV_lim1
          have hprod_eq :
              Tendsto (fun k => spatialProj4 (Z (spacetimePoint4 0 (φ_L (z_seq k)))))
                atTop (𝓝 (ρ_p • (L.mulVec V_xp))) := by
            refine hprod_lim.congr fun k => ?_
            have hqk := hz_in_VH k
            have hqW : φ_L (z_seq k) ∈ extDomain3 S P H :=
              (by rwa [hV_loc_sdiff] at hqk : _ ∈ V_loc ∩ _).2
            have hpos := (hρ_props _ ⟨hqW, hV_loc_erg hqk.1⟩).1
            rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hpos), one_smul]
          exact tendsto_nhds_unique (hZ3_lim.comp hφz_nhdsW) hprod_eq
        rw [hZp_eq]
        have hdot_LV : euclidDot3 α (L.mulVec V_xp) = (euclidNorm3 β) * euclidDot3 ν V_xp := by
          have h1 : euclidDot3 α (L.mulVec V_xp) = euclidDot3 β V_xp := by
            dsimp [β]; unfold euclidDot3 Matrix.mulVec dotProduct
            simp only [Matrix.transpose_apply, Fin.sum_univ_three]; ring
          have hβ_eq : β = (euclidNorm3 β) • ν := by
            dsimp [ν]; rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hβ_pos), one_smul]
          rw [h1]
          conv_lhs => rw [hβ_eq]
          unfold euclidDot3; simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
        have hlin : euclidDot3 α (ρ_p • (L.mulVec V_xp)) = ρ_p * euclidDot3 α (L.mulVec V_xp) := by
          unfold euclidDot3; simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
        rw [hlin, hdot_LV, hdot_ν, mul_zero, mul_zero]
    -- Local Killing jet uniqueness `(4.36)`
    refine ⟨hJ_lim, hZ_lim, hquad_le, horth_Zp,
      fun W_ext Z_ext hW_open hp_Wext hW_sub_Ω hZext_kill hZext_stat hZext_jet => ?_⟩
    let W_ext_L : Set Vec3 := {x : Vec3 | φ_L x ∈ W_ext}
    have hWextL_open : IsOpen W_ext_L := hW_open.preimage e_chart.continuous
    have hxp_WextL : x_p ∈ W_ext_L := by show φ_L x_p ∈ W_ext; rwa [hφ_xp]
    obtain ⟨r_w, hr_w_pos, hr_w_sub⟩ := Metric.isOpen_iff.mp hWextL_open x_p hxp_WextL
    let R₁ : ℝ := min (min (R₀ / 4) ((δ_loc - euclidNorm3 x_p) / 4)) (r_w / 4)
    have hR₁_pos : 0 < R₁ :=
      lt_min (lt_min (by positivity) (by linarith only [hxp_norm])) (by positivity)
    have hR₁_le_R₀4 : R₁ ≤ R₀ / 4 := (min_le_left _ _).trans (min_le_left _ _)
    have h3R₁_sub_Wext_Bδ :
        euclidClosedBall3 x_p (3 * R₁) ⊆ W_ext_L ∩ euclidBall3 0 δ_loc := by
      intro z hz
      have hzn := (mem_euclidClosedBall3_iff_norm (by positivity)).mp hz
      refine ⟨hr_w_sub ?_, (mem_euclidBall3_iff_norm hδ_loc_pos).mpr ?_⟩
      · rw [mem_ball, dist_eq_norm]
        have h1 := norm_pi_le_euclidNorm3 (z - x_p)
        have h2 : R₁ ≤ r_w / 4 := min_le_right _ _
        linarith only [h1, hzn, h2, hr_w_pos]
      · simp only [sub_zero]
        have h1 := euclidNorm3_triangle z x_p 0
        simp only [sub_zero] at h1
        have h2 : R₁ ≤ (δ_loc - euclidNorm3 x_p) / 4 :=
          (min_le_left _ _).trans (min_le_right _ _)
        linarith only [h1, hzn, h2, hR₁_pos]
    have hg_Wext : IsSmoothLorentzianMetric4 S.g (stationaryCylinder4 W_ext) :=
      ⟨isOpen_stationaryCylinder4 hW_open,
       fun a b => (S.vacuum.smooth a b).mono fun _ hx => hW_sub_Ω hx,
       fun y hy => S.vacuum.lorentzian y (hW_sub_Ω hy)⟩
    obtain ⟨hξ_ext_cd, hF_ext_cd⟩ := contDiffOn_killingJet4 hg_Wext hZext_kill
    -- Step 1 of `(4.36)`: for every unit `ν ∈ extNormalCone3 H_L x_p`, `Z_ext = Z` on `euclidBall3 (x_p + R₁ • ν) R₁`
    let M_L1 : ℝ := 1 + ∑ i : Fin 3, ∑ j : Fin 3, |L i j|
    have hML1_ge1 : 1 ≤ M_L1 := by
      dsimp [M_L1]
      have : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, |L i j| :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
      linarith only [this]
    have hball_eq_of_unit_normal :
        ∀ ν ∈ extNormalCone3 H_L x_p, euclidSqFin 3 ν = 1 →
          ∀ z ∈ euclidBall3 (x_p + R₁ • ν) R₁,
            killingJetSlice3 S Z_ext (φ_L z) = killingJetSlice3 S Z (φ_L z) := by
      intro ν hν_cone hν_sq
      have hν_norm : euclidNorm3 ν = 1 := by rw [euclidNorm3_eq_sqrt, hν_sq, Real.sqrt_one]
      have hxp_r2 : x_p ∈ frontier H_L ∩ euclidBall3 0 (r₀ / 2) :=
        ⟨hxp_2δ.1, (mem_euclidBall3_iff_norm (by positivity)).mpr
          (by simp only [sub_zero]; linarith only [hxp_norm, h4δ_le_R₀, h4R₀_lt, hR₀_pos])⟩
      have htang := ((hfed1 x_p hxp_r2 ν hν_sq).1).mp hν_cone
      have hdisj_R₁ := (not_mem_of_unit_extNormal_ball_and_ray3 hR₀_pos hν_sq htang).1
        hR₁_pos (hR₁_le_R₀4.trans (by linarith only [hR₀_pos]))
      -- Along `t ↦ x_p + t • ν` (`t ∈ Ioc 0 R₁`), Gronwall from `t₀ → 0⁺` to `R₁` proves jet equality at `x_p + R₁ • ν`
      let γ : ℝ → Vec4 := fun t => spacetimePoint4 0 (φ_L (x_p + t • ν))
      let J_diff : ℝ → KillJet4 := fun t => killingJet4 S.g Z_ext (γ t) - killingJet4 S.g Z (γ t)
      have hdiff_R₁_le : ∀ t₀ ∈ Ioc (0 : ℝ) R₁,
          killJetSq4 (J_diff R₁) ≤
            Real.exp ((2000 * M_L1 * M_c) * R₁) * killJetSq4 (J_diff t₀) := by
        intro t₀ ht₀
        have hseg_props : ∀ t ∈ uIcc t₀ R₁,
            φ_L (x_p + t • ν) ∈ W_ext ∧
            φ_L (x_p + t • ν) ∈ extDomain3 S P H ∧
            kostantCoeffBound4 S.g (γ t) ≤ M_c := by
          intro t ht
          rw [uIcc_of_le ht₀.2] at ht
          have ht_pos : 0 < t := lt_of_lt_of_le ht₀.1 ht.1
          have ht_3R₁ : x_p + t • ν ∈ euclidClosedBall3 x_p (3 * R₁) := by
            rw [mem_euclidClosedBall3_iff_norm (by positivity)]
            have : (x_p + t • ν) - x_p = t • ν := by abel
            rw [this, euclidNorm3_smul, abs_of_pos ht_pos, hν_norm, mul_one]
            linarith only [ht.2, hR₁_pos]
          have hWB := h3R₁_sub_Wext_Bδ ht_3R₁
          have hnotH := (hray_mem hxp_2δ hν_cone hν_sq
            ⟨ht_pos, ht.2.trans (hR₁_le_R₀4.trans (by linarith only [hR₀_pos]))⟩).2
          have hVH : φ_L (x_p + t • ν) ∈ V_loc \ H := ⟨⟨_, hWB.2, rfl⟩, hnotH⟩
          rw [hV_loc_sdiff] at hVH
          have hK3R : x_p + t • ν ∈ euclidClosedBall3 0 (3 * R₀) := by
            rw [mem_euclidClosedBall3_iff_norm (by positivity)]
            have hn := (mem_euclidBall3_iff_norm hδ_loc_pos).mp hWB.2
            linarith only [hn, h4δ_le_R₀, hR₀_pos]
          exact ⟨hWB.1, hVH.2, hMc_K3R _ hK3R⟩
        have hgr : killJetSq4 (J_diff R₁) ≤
            Real.exp ((2000 * M_L1 * M_c) * |R₁ - t₀|) * killJetSq4 (J_diff t₀) :=
          jet_difference_along_normal hg_Wext hZext_kill hgW hpflow.killing
            q₀ L x_p hν_norm hseg_props
        have habs_le : |R₁ - t₀| ≤ R₁ := by
          rw [abs_of_nonneg (sub_nonneg.mpr ht₀.2)]; linarith only [ht₀.1]
        have hexp_le : Real.exp ((2000 * M_L1 * M_c) * |R₁ - t₀|) ≤
            Real.exp ((2000 * M_L1 * M_c) * R₁) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left habs_le
            (by
              have : 0 ≤ M_L1 := by linarith only [hML1_ge1]
              have : 0 ≤ M_c := by linarith only [hMc_ge1]
              positivity))
        exact hgr.trans (mul_le_mul_of_nonneg_right hexp_le (killJetSq4_nonneg _))
      -- `killJetSq4 (J_diff t₀) → 0` as `t₀ → 0⁺`
      have hJ_Z_ray : Tendsto (fun t : ℝ => killingJet4 S.g Z (γ t)) (𝓝[>] 0) (𝓝 (J_loc p)) :=
        (hJ_loc_ray p hp hnot_line ν hν_cone hν_sq).1.congr fun _ => rfl
      have hJ_ext_ray : Tendsto (fun t => killingJet4 S.g Z_ext (γ t)) (𝓝[>] 0) (𝓝 (J_loc p)) := by
        rw [← hZext_jet]
        have hp_UWext : spacetimePoint4 0 p ∈ stationaryCylinder4 W_ext :=
          (mem_stationaryCylinder4_spacetimePoint4 _ 0 p).mpr hp_Wext
        have hUWext_open := isOpen_stationaryCylinder4 hW_open
        have hγ0 : γ 0 = spacetimePoint4 0 p := by dsimp [γ]; simp [hφ_xp]
        have hγ_cont : Continuous γ :=
          (contDiff_spacetimePoint4.continuous.comp
            (continuous_const.prodMk
              (e_chart.continuous.comp
                (continuous_const.add (continuous_id.smul continuous_const)))))
        have hγ_ca : ContinuousAt γ 0 := hγ_cont.continuousAt
        rw [Prod.tendsto_iff, tendsto_pi_nhds, tendsto_pi_nhds]
        simp only [tendsto_pi_nhds]
        have hmem0 : γ 0 ∈ stationaryCylinder4 W_ext := by rw [hγ0]; exact hp_UWext
        refine ⟨fun b => ?_, fun a b => ?_⟩
        · have hc := (hξ_ext_cd b).continuousOn.continuousAt (hUWext_open.mem_nhds hmem0)
          have hlim : Tendsto (fun t : ℝ => (killingJet4 S.g Z_ext (γ t)).1 b) (𝓝[>] 0)
              (𝓝 ((killingJet4 S.g Z_ext (γ 0)).1 b)) :=
            (hc.tendsto.comp hγ_ca.tendsto).mono_left nhdsWithin_le_nhds
          rwa [hγ0] at hlim
        · have hc := (hF_ext_cd a b).continuousOn.continuousAt (hUWext_open.mem_nhds hmem0)
          have hlim : Tendsto (fun t : ℝ => (killingJet4 S.g Z_ext (γ t)).2 a b) (𝓝[>] 0)
              (𝓝 ((killingJet4 S.g Z_ext (γ 0)).2 a b)) :=
            (hc.tendsto.comp hγ_ca.tendsto).mono_left nhdsWithin_le_nhds
          rwa [hγ0] at hlim
      have hdiff_lim0 : Tendsto (fun t => killJetSq4 (J_diff t)) (𝓝[>] 0) (𝓝 0) := by
        have h1 : Tendsto J_diff (𝓝[>] 0) (𝓝 (J_loc p - J_loc p)) :=
          hJ_ext_ray.sub hJ_Z_ray
        rw [sub_self] at h1
        rw [Prod.tendsto_iff, tendsto_pi_nhds, tendsto_pi_nhds] at h1
        simp only [tendsto_pi_nhds, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply] at h1
        have hs1 : Tendsto (fun t => ∑ b : Fin 4, ((J_diff t).1 b) ^ 2) (𝓝[>] 0) (𝓝 0) := by
          simpa using tendsto_finsetSum univ fun b _ => (h1.1 b).pow 2
        have hs2 : Tendsto (fun t => ∑ a : Fin 4, ∑ b : Fin 4, ((J_diff t).2 a b) ^ 2)
            (𝓝[>] 0) (𝓝 0) := by
          simpa using tendsto_finsetSum univ fun a _ =>
            tendsto_finsetSum univ fun b _ => (h1.2 a b).pow 2
        simpa [killJetSq4] using hs1.add hs2
      have hJR1_eq : killingJet4 S.g Z_ext (γ R₁) = killingJet4 S.g Z (γ R₁) := by
        apply sub_eq_zero.mp
        apply (killJetSq4_eq_zero_iff (J_diff R₁)).mp
        refine le_antisymm ?_ (killJetSq4_nonneg _)
        have hrhs : Tendsto
            (fun t => Real.exp ((2000 * M_L1 * M_c) * R₁) * killJetSq4 (J_diff t))
            (𝓝[>] 0) (𝓝 0) := by
          simpa using tendsto_const_nhds.mul hdiff_lim0
        have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioc (0 : ℝ) R₁ := by
          rw [eventually_nhdsWithin_iff]
          filter_upwards [gt_mem_nhds hR₁_pos] with t ht_lt ht_pos
          exact ⟨ht_pos, ht_lt.le⟩
        exact ge_of_tendsto hrhs (hev.mono fun t ht => hdiff_R₁_le t ht)
      -- Connected ball `B_ν = φ_L '' euclidBall3 (x_p + R₁ • ν) R₁ ⊆ W_ext ∩ extDomain3 S P H`
      let B_ν : Set Vec3 := φ_L '' euclidBall3 (x_p + R₁ • ν) R₁
      have hBν_open : IsOpen B_ν := by
        change IsOpen (e_chart '' euclidBall3 (x_p + R₁ • ν) R₁)
        rw [e_chart.image_eq_preimage_symm]
        exact (isOpen_euclidBall3 _ R₁).preimage e_chart.symm.continuous
      have hBν_sub : B_ν ⊆ W_ext ∩ extDomain3 S P H := by
        rintro _ ⟨w, hwB, rfl⟩
        have hw_norm := (mem_euclidBall3_iff_norm hR₁_pos).mp hwB
        have hw_3R₁ : w ∈ euclidClosedBall3 x_p (3 * R₁) := by
          rw [mem_euclidClosedBall3_iff_norm (by positivity)]
          have hrew : w - x_p = (w - (x_p + R₁ • ν)) + R₁ • ν := by abel
          rw [hrew]
          have h1 := euclidNorm3_add_le (w - (x_p + R₁ • ν)) (R₁ • ν)
          rw [euclidNorm3_smul, abs_of_pos hR₁_pos, hν_norm, mul_one] at h1
          linarith only [h1, hw_norm, hR₁_pos]
        have hWB := h3R₁_sub_Wext_Bδ hw_3R₁
        have hVH : φ_L w ∈ V_loc \ H := ⟨⟨w, hWB.2, rfl⟩, hdisj_R₁ w hwB⟩
        rw [hV_loc_sdiff] at hVH
        exact ⟨hWB.1, hVH.2⟩
      let U_Bν : Set Vec4 := stationaryCylinder4 B_ν
      have hUBν_open : IsOpen U_Bν := isOpen_stationaryCylinder4 hBν_open
      have hg_UBν : IsSmoothLorentzianMetric4 S.g U_Bν :=
        ⟨hUBν_open,
         fun a b => (S.vacuum.smooth a b).mono fun _ hx => hW_sub_Ω (hBν_sub hx).1,
         fun y hy => S.vacuum.lorentzian y (hW_sub_Ω (hBν_sub hy).1)⟩
      have hUBν_pre : IsPreconnected U_Bν :=
        isPreconnected_stationaryCylinder4_image_ball3 q₀ L (x_p + R₁ • ν) R₁
      have hZext_UBν : IsKillingField4 Z_ext S.g U_Bν :=
        ⟨fun μ => (hZext_kill.smooth μ).mono fun _ hx => (hBν_sub hx).1,
         fun y hy => hZext_kill.killing y (hBν_sub hy).1⟩
      have hZ_UBν : IsKillingField4 Z S.g U_Bν :=
        ⟨fun μ => (hpflow.killing.smooth μ).mono fun _ hx => (hBν_sub hx).2,
         fun y hy => hpflow.killing.killing y (hBν_sub hy).2⟩
      have hc_in_Bν : x_p + R₁ • ν ∈ euclidBall3 (x_p + R₁ • ν) R₁ :=
        (mem_euclidBall3_iff_norm hR₁_pos).mpr
          (by simp [(euclidNorm3_eq_zero_iff 0).mpr rfl]; exact hR₁_pos)
      have hγR₁_mem : γ R₁ ∈ U_Bν :=
        (mem_stationaryCylinder4_spacetimePoint4 B_ν 0 _).mpr ⟨x_p + R₁ • ν, hc_in_Bν, rfl⟩
      have hdet_γR₁ : IsUnit (S.g (γ R₁)).det :=
        isUnit_iff_ne_zero.mpr (ne_of_lt (hg_UBν.lorentzian _ hγR₁_mem).det_neg)
      have hval_γR₁ : Z_ext (γ R₁) = Z (γ R₁) := by
        rw [← vecFromKillJet4_killingJet4 S.g Z_ext hdet_γR₁,
          ← vecFromKillJet4_killingJet4 S.g Z hdet_γR₁, hJR1_eq]
      have hcov_γR₁ : ∀ a b : Fin 4,
          covDerivCovec4 S.g Z_ext (γ R₁) a b = covDerivCovec4 S.g Z (γ R₁) a b :=
        fun a b => congr_fun (congr_fun (congr_arg Prod.snd hJR1_eq) a) b
      have heq_UBν := killing_eq_on_connected_of_jet_eq hg_UBν hUBν_pre hZext_UBν hZ_UBν
        hγR₁_mem hval_γR₁ hcov_γR₁
      intro z hzB
      have hz4_mem : spacetimePoint4 0 (φ_L z) ∈ U_Bν :=
        (mem_stationaryCylinder4_spacetimePoint4 B_ν 0 _).mpr ⟨z, hzB, rfl⟩
      have hev_eq : Z_ext =ᶠ[𝓝 (spacetimePoint4 0 (φ_L z))] Z := by
        filter_upwards [hUBν_open.mem_nhds hz4_mem] with y hy
        exact heq_UBν y hy
      have hξ_eq : covectorLower4 S.g Z_ext =ᶠ[𝓝 (spacetimePoint4 0 (φ_L z))]
          covectorLower4 S.g Z := by
        filter_upwards [hev_eq] with y hy
        ext b; unfold covectorLower4; rw [hy]
      refine Prod.ext (hξ_eq.eq_of_nhds) (funext fun a => funext fun b => ?_)
      change covDerivCovec4 S.g Z_ext (spacetimePoint4 0 (φ_L z)) a b =
        covDerivCovec4 S.g Z (spacetimePoint4 0 (φ_L z)) a b
      unfold covDerivCovec4
      rw [pderiv4_eq_of_eventuallyEq (hξ_eq.mono fun y hy => congr_fun hy b) a, hξ_eq.eq_of_nhds]
    -- Step 2 of `(4.36)`: sequential compactness gives `δ_chart ∈ (0, R₁)` whose normal rays land in `⋃ B_ν`
    have hex_δ_chart :
        ∃ δ_chart : ℝ, 0 < δ_chart ∧ δ_chart < R₁ ∧
          ∀ x ∈ euclidBall3 x_p δ_chart \ H_L,
            ∃ p_x ν_x : Vec3, ∃ d_x : ℝ,
              p_x ∈ frontier H_L ∩ euclidBall3 0 (2 * δ_loc) ∧
              0 < d_x ∧ d_x < R₁ ∧
              euclidSqFin 3 ν_x = 1 ∧
              ν_x ∈ extNormalCone3 H_L p_x ∧
              x = p_x + d_x • ν_x ∧
              killingJetSlice3 S Z_ext (φ_L (p_x + R₁ • ν_x)) =
                killingJetSlice3 S Z (φ_L (p_x + R₁ • ν_x)) := by
      have hxp_HL : x_p ∈ H_L := by rw [← hHL_closed.closure_eq]; exact hxp_2δ.1.1
      have hxp_r2 : x_p ∈ frontier H_L ∩ euclidBall3 0 (r₀ / 2) :=
        ⟨hxp_2δ.1, (mem_euclidBall3_iff_norm (by positivity)).mpr
          (by simp only [sub_zero]; linarith only [hxp_norm, h4δ_le_R₀, h4R₀_lt, hR₀_pos])⟩
      by_contra hno_δ
      have hbad : ∀ k : ℕ, ∃ x_k ∈ euclidBall3 x_p (min (R₁ / 2) (1 / ((k : ℝ) + 1))) \ H_L,
          ∀ p_x ν_x : Vec3, ∀ d_x : ℝ,
            p_x ∈ frontier H_L ∩ euclidBall3 0 (2 * δ_loc) →
            0 < d_x → d_x < R₁ →
            euclidSqFin 3 ν_x = 1 →
            ν_x ∈ extNormalCone3 H_L p_x →
            x_k = p_x + d_x • ν_x →
            killingJetSlice3 S Z_ext (φ_L (p_x + R₁ • ν_x)) ≠
              killingJetSlice3 S Z (φ_L (p_x + R₁ • ν_x)) := by
        intro k
        let δ_k : ℝ := min (R₁ / 2) (1 / ((k : ℝ) + 1))
        have hδk_pos : 0 < δ_k := lt_min (half_pos hR₁_pos) (by positivity)
        have hδk_lt : δ_k < R₁ := (min_le_left _ _).trans_lt (half_lt_self hR₁_pos)
        by_contra hall
        push Not at hall
        exact hno_δ ⟨δ_k, hδk_pos, hδk_lt, hall⟩
      choose x_seq hx_mem hx_neq using hbad
      have hproj_k : ∀ k : ℕ, ∃ (p_k ν_k : Vec3) (d_k : ℝ),
          p_k ∈ H_L ∧ p_k ∈ frontier H_L ∧
          0 < d_k ∧ d_k ≤ euclidNorm3 (x_seq k - x_p) ∧
          euclidSqFin 3 ν_k = 1 ∧
          ν_k ∈ extNormalCone3 H_L p_k ∧
          x_seq k = p_k + d_k • ν_k := by
        intro k
        obtain ⟨p_k, ν_k, d_k, hpH, hpfr, hdp, hdl, _, hνs, hνc, hxe⟩ :=
          frontier_and_unit_normal_of_nearest_proj3 hHL_closed hxp_HL (hx_mem k).2
        exact ⟨p_k, ν_k, d_k, hpH, hpfr, hdp, hdl, hνs, hνc, hxe⟩
      choose p_seq ν_seq d_seq _ hp_fr hd_pos hd_le hν_sq hν_cone hx_eq using hproj_k
      have hx_norm_k : ∀ k : ℕ,
          euclidNorm3 (x_seq k - x_p) < min (R₁ / 2) (1 / ((k : ℝ) + 1)) := fun k =>
        (mem_euclidBall3_iff_norm (lt_min (half_pos hR₁_pos) (by positivity))).mp (hx_mem k).1
      have hp_lim : Tendsto p_seq atTop (𝓝 x_p) := by
        rw [Metric.tendsto_atTop]
        intro η_d hη_d
        obtain ⟨N, hN⟩ := exists_nat_gt (2 / η_d)
        refine ⟨N, fun k hk => ?_⟩
        rw [dist_eq_norm]
        have h1 := norm_pi_le_euclidNorm3 (p_seq k - x_p)
        have hν_n : euclidNorm3 (ν_seq k) = 1 := by
          rw [euclidNorm3_eq_sqrt, hν_sq k, Real.sqrt_one]
        have hrew : p_seq k - x_p = (x_seq k - x_p) + (-d_seq k) • ν_seq k := by
          rw [hx_eq k]; ext i; simp; ring
        have htri : euclidNorm3 (p_seq k - x_p) ≤ 2 * euclidNorm3 (x_seq k - x_p) := by
          rw [hrew]
          have ha := euclidNorm3_add_le (x_seq k - x_p) ((-d_seq k) • ν_seq k)
          rw [euclidNorm3_smul, abs_neg, abs_of_pos (hd_pos k), hν_n, mul_one] at ha
          have hd_k := hd_le k
          linarith only [ha, hd_k]
        have hlt_inv : euclidNorm3 (x_seq k - x_p) < 1 / ((k : ℝ) + 1) :=
          (hx_norm_k k).trans_le (min_le_right _ _)
        have h2inv : 2 * (1 / ((k : ℝ) + 1)) < η_d := by
          have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
          rw [mul_one_div, div_lt_iff₀ hk_pos]
          have hk_ge : (N : ℝ) ≤ k := Nat.cast_le.mpr hk
          have hN' := (div_lt_iff₀ hη_d).mp hN
          nlinarith only [hN', hk_ge, hη_d]
        linarith only [h1, htri, hlt_inv, h2inv]
      have hp_ev_2δ : ∀ᶠ k in atTop, p_seq k ∈ frontier H_L ∩ euclidBall3 0 (2 * δ_loc) := by
        filter_upwards [hp_lim.eventually
          ((isOpen_euclidBall3 0 (2 * δ_loc)).mem_nhds hxp_2δ.2)] with k hk
        exact ⟨hp_fr k, hk⟩
      obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hp_ev_2δ
      obtain ⟨ν_lim, φ_sub, hφ_mono, hν_lim_sq, hν_sub_lim⟩ :=
        exists_subseq_unit_vec3 (fun k => hν_sq (k + N₀))
      have hp_sub_lim : Tendsto (fun k => p_seq (φ_sub k + N₀)) atTop (𝓝 x_p) :=
        (hp_lim.comp (tendsto_add_atTop_nat N₀)).comp hφ_mono.tendsto_atTop
      have hν_lim_cone : ν_lim ∈ extNormalCone3 H_L x_p := by
        refine hfed3 hxp_r2 (fun k => p_seq (φ_sub k + N₀)) (fun k => ν_seq (φ_sub k + N₀)) ν_lim
          (fun k => ?_) hp_sub_lim hν_sub_lim
        have hk2δ := hN₀ (φ_sub k + N₀) (Nat.le_add_left N₀ _)
        have hkn := (mem_euclidBall3_iff_norm (by positivity)).mp hk2δ.2
        simp only [sub_zero] at hkn
        exact ⟨⟨hk2δ.1, (mem_euclidBall3_iff_norm (by positivity)).mpr
          (by simp only [sub_zero]; linarith only [hkn, h4δ_le_R₀, h4R₀_lt, hR₀_pos])⟩,
          hν_cone (φ_sub k + N₀)⟩
      have hend_lim :
          Tendsto (fun k => p_seq (φ_sub k + N₀) + R₁ • ν_seq (φ_sub k + N₀)) atTop
            (𝓝 (x_p + R₁ • ν_lim)) :=
        hp_sub_lim.add (hν_sub_lim.const_smul R₁)
      have hc_mem : x_p + R₁ • ν_lim ∈ euclidBall3 (x_p + R₁ • ν_lim) R₁ :=
        (mem_euclidBall3_iff_norm hR₁_pos).mpr
          (by simp [(euclidNorm3_eq_zero_iff 0).mpr rfl]; exact hR₁_pos)
      obtain ⟨k₀, hk₀_ball⟩ :=
        (hend_lim.eventually ((isOpen_euclidBall3 (x_p + R₁ • ν_lim) R₁).mem_nhds hc_mem)).exists
      let idx := φ_sub k₀ + N₀
      have hd_lt_R₁ : d_seq idx < R₁ := by
        have h1 := hd_le idx
        have h2 := hx_norm_k idx
        have h3 : min (R₁ / 2) (1 / ((idx : ℝ) + 1)) ≤ R₁ / 2 := min_le_left _ _
        linarith only [h1, h2, h3, hR₁_pos]
      exact hx_neq idx (p_seq idx) (ν_seq idx) (d_seq idx)
        (hN₀ idx (Nat.le_add_left N₀ _)) (hd_pos idx) hd_lt_R₁
        (hν_sq idx) (hν_cone idx) (hx_eq idx)
        (hball_eq_of_unit_normal ν_lim hν_lim_cone hν_lim_sq _ hk₀_ball)
    obtain ⟨δ_chart, hδ_chart_pos, hδ_chart_lt_R₁, hδ_chart_prop⟩ := hex_δ_chart
    -- Step 3 of `(4.36)`: 1D Kostant Gronwall from `p_x + R₁ • ν_x` down to `x = p_x + d_x • ν_x`
    have hZext_eq_Z_chart :
        ∀ x ∈ euclidBall3 x_p δ_chart \ H_L,
          Z_ext (spacetimePoint4 0 (φ_L x)) = Z (spacetimePoint4 0 (φ_L x)) := by
      intro x hx
      obtain ⟨p_x, ν_x, d_x, hpx_2δ, hdx_pos, hdx_lt_R₁, hνx_sq, hνx_cone, hx_eq, hjet_R₁⟩ :=
        hδ_chart_prop x hx
      have hνx_norm : euclidNorm3 ν_x = 1 := by rw [euclidNorm3_eq_sqrt, hνx_sq, Real.sqrt_one]
      have hx_norm := (mem_euclidBall3_iff_norm hδ_chart_pos).mp hx.1
      have hpx_xp : euclidNorm3 (p_x - x_p) < 2 * R₁ := by
        have hrew : p_x - x_p = (x - x_p) + (-d_x) • ν_x := by rw [hx_eq]; ext i; simp; ring
        rw [hrew]
        have ha := euclidNorm3_add_le (x - x_p) ((-d_x) • ν_x)
        rw [euclidNorm3_smul, abs_neg, abs_of_pos hdx_pos, hνx_norm, mul_one] at ha
        linarith only [ha, hx_norm, hδ_chart_lt_R₁, hdx_lt_R₁]
      let γ : ℝ → Vec4 := fun t => spacetimePoint4 0 (φ_L (p_x + t • ν_x))
      have hseg_props : ∀ t ∈ uIcc R₁ d_x,
          φ_L (p_x + t • ν_x) ∈ W_ext ∧
          φ_L (p_x + t • ν_x) ∈ extDomain3 S P H ∧
          kostantCoeffBound4 S.g (γ t) ≤ M_c := by
        intro t ht
        rw [uIcc_of_ge hdx_lt_R₁.le] at ht
        have ht_pos : 0 < t := lt_of_lt_of_le hdx_pos ht.1
        have ht_3R₁ : p_x + t • ν_x ∈ euclidClosedBall3 x_p (3 * R₁) := by
          rw [mem_euclidClosedBall3_iff_norm (by positivity)]
          have hrew : (p_x + t • ν_x) - x_p = (p_x - x_p) + t • ν_x := by abel
          rw [hrew]
          have ha := euclidNorm3_add_le (p_x - x_p) (t • ν_x)
          rw [euclidNorm3_smul, abs_of_pos ht_pos, hνx_norm, mul_one] at ha
          linarith only [ha, hpx_xp, ht.2]
        have hWB := h3R₁_sub_Wext_Bδ ht_3R₁
        have hnotH := (hray_mem hpx_2δ hνx_cone hνx_sq
          ⟨ht_pos, ht.2.trans (hR₁_le_R₀4.trans (by linarith only [hR₀_pos]))⟩).2
        have hVH : φ_L (p_x + t • ν_x) ∈ V_loc \ H := ⟨⟨_, hWB.2, rfl⟩, hnotH⟩
        rw [hV_loc_sdiff] at hVH
        have hK3R : p_x + t • ν_x ∈ euclidClosedBall3 0 (3 * R₀) := by
          rw [mem_euclidClosedBall3_iff_norm (by positivity)]
          have hn := (mem_euclidBall3_iff_norm hδ_loc_pos).mp hWB.2
          linarith only [hn, h4δ_le_R₀, hR₀_pos]
        exact ⟨hWB.1, hVH.2, hMc_K3R _ hK3R⟩
      let J_diff : ℝ → KillJet4 := fun t => killingJet4 S.g Z_ext (γ t) - killingJet4 S.g Z (γ t)
      have hgr : killJetSq4 (J_diff d_x) ≤
          Real.exp ((2000 * M_L1 * M_c) * |d_x - R₁|) * killJetSq4 (J_diff R₁) :=
        jet_difference_along_normal hg_Wext hZext_kill hgW hpflow.killing
          q₀ L p_x hνx_norm hseg_props
      have hJR1_0 : J_diff R₁ = 0 := sub_eq_zero.mpr hjet_R₁
      rw [hJR1_0, (killJetSq4_eq_zero_iff 0).mpr rfl, mul_zero] at hgr
      have hJdx_0 : J_diff d_x = 0 :=
        (killJetSq4_eq_zero_iff _).mp (le_antisymm hgr (killJetSq4_nonneg _))
      have hγdx : γ d_x = spacetimePoint4 0 (φ_L x) := by dsimp [γ]; rw [← hx_eq]
      have hjet_x : killingJet4 S.g Z_ext (spacetimePoint4 0 (φ_L x)) =
          killingJet4 S.g Z (spacetimePoint4 0 (φ_L x)) := by
        rw [← hγdx]; exact sub_eq_zero.mp hJdx_0
      have hx_Wext : φ_L x ∈ W_ext := by
        rw [hx_eq]
        exact (hseg_props d_x (by rw [uIcc_of_ge hdx_lt_R₁.le]; exact ⟨le_rfl, hdx_lt_R₁.le⟩)).1
      have hdet_x : IsUnit (S.g (spacetimePoint4 0 (φ_L x))).det :=
        isUnit_iff_ne_zero.mpr (ne_of_lt (S.vacuum.lorentzian _
          ((mem_stationaryCylinder4_spacetimePoint4 S.Ω₃ 0 _).mpr (hW_sub_Ω hx_Wext))).det_neg)
      rw [← vecFromKillJet4_killingJet4 S.g Z_ext hdet_x,
        ← vecFromKillJet4_killingJet4 S.g Z hdet_x, hjet_x]
    -- Convert chart ball `φ_L '' euclidBall3 x_p δ_chart` to a Euclidean ball `euclidBall3 p r_eq`
    let W_ball_q : Set Vec3 := (e_chart '' euclidBall3 x_p δ_chart) ∩ W_ext ∩ V_loc
    have hWbq_open : IsOpen W_ball_q := by
      have h1 : IsOpen (e_chart '' euclidBall3 x_p δ_chart) := by
        rw [e_chart.image_eq_preimage_symm]
        exact (isOpen_euclidBall3 x_p δ_chart).preimage e_chart.symm.continuous
      exact (h1.inter hW_open).inter hV_loc_open
    have hp_Wbq : p ∈ W_ball_q :=
      ⟨⟨⟨x_p, (mem_euclidBall3_iff_norm hδ_chart_pos).mpr
        (by simp [(euclidNorm3_eq_zero_iff 0).mpr rfl]; exact hδ_chart_pos), hφ_xp⟩, hp_Wext⟩, hp.2⟩
    obtain ⟨r_m, hr_m_pos, hr_m_sub⟩ := Metric.isOpen_iff.mp hWbq_open p hp_Wbq
    refine ⟨r_m / 2, half_pos hr_m_pos, ?_, ?_⟩
    · intro q hq
      have hqn := (mem_euclidBall3_iff_norm (half_pos hr_m_pos)).mp hq
      have hqm : q ∈ Metric.ball p r_m := by
        rw [mem_ball, dist_eq_norm]
        have h1 := norm_pi_le_euclidNorm3 (q - p)
        linarith only [h1, hqn, hr_m_pos]
      exact (hr_m_sub hqm).1.2
    · intro y₄ ⟨hq_req, hq_WH⟩
      let q : Vec3 := spatialProj4 y₄
      change q ∈ euclidBall3 p (r_m / 2) at hq_req
      change q ∈ extDomain3 S P H at hq_WH
      have hqn := (mem_euclidBall3_iff_norm (half_pos hr_m_pos)).mp hq_req
      have hqm : q ∈ Metric.ball p r_m := by
        rw [mem_ball, dist_eq_norm]
        have h1 := norm_pi_le_euclidNorm3 (q - p)
        linarith only [h1, hqn, hr_m_pos]
      have hq_all := hr_m_sub hqm
      rcases hq_all.1.1 with ⟨x, hx_δc, hx_eq_q⟩
      have hq_ex : e_chart x ∈ extDomain3 S P H := by rwa [hx_eq_q]
      have hnotH : x ∉ H_L :=
        fun hxH => disjoint_extDomain3_of_subset_collarH0 hfam.H_sub_H0 (e_chart x) hxH hq_ex
      have h0_eq := hZext_eq_Z_chart x ⟨hx_δc, hnotH⟩
      have hy_eta : y₄ = spacetimePoint4 (y₄ 0) (e_chart x) := by
        rw [hx_eq_q]; exact (spacetimePoint4_eta y₄).symm
      have hqx_Wext : e_chart x ∈ W_ext := by rw [hx_eq_q]; exact hq_all.1.2
      rw [hy_eta, hZext_stat (e_chart x) hqx_Wext (y₄ 0), hZ_stat (e_chart x) hq_ex (y₄ 0)]
      exact h0_eq

/-- **Radu Lemma 4.4** (`arXiv:2609.23872v3`, pages 36–38, `(4.28)–(4.36)`):
for any compact subset `K ⊆ frontier H ∩ S.openErgoregion3` of `(H, Z, Φ) ∈ ℱ` (`0 < ε₀`),
there exist an open neighborhood `O ⊆ S.openErgoregion3` of `K`, constants `C ≥ 1` and
`0 < c ≤ 1`, and a boundary jet map `J_lim : Vec3 → KillJet4` such that:
1. `Z` and the covariant Killing `1`-jet `killingJetSlice3 S Z = (Z♭, D Z♭)` satisfy uniform `C¹`
   bounds `C` (with `killJetSq4 (killingJetSlice3 S Z) ≤ C²`, so `(Z, ∂Z)` is uniformly bounded in
   `C⁰`) and `c ≤ ρ ≤ c⁻¹` on `O \ H = O ∩ extDomain3 S P H`;
2. at every `p ∈ frontier H ∩ O`, every `α ∈ extNormalCone3 H p` is strictly `h⁻¹`-spacelike
   (`c * |α|² ≤ h⁻¹(α, α)`); and
3. `J_lim` is continuous on `{p ∈ frontier H ∩ O | ¬ IsLineCone3 (extNormalCone3 H p)}`, where
   `(Z, DZ)(0, q) → J_lim p` as `q → p` in `O \ H`, the boundary vector `Z_p` is `h`-timelike and
   orthogonal to `extNormalCone3 H p`, and any smooth stationary Killing field `Z_ext` near `p`
   with `1`-jet `J_lim p` at `(0, p)` agrees with `Z` on `U_H` near `π⁻¹(p)`. -/
theorem maximal_ext_boundary_jet_limit
    {S : RotatingDegenerateVacuumExterior4} {P : DegenerateCollarConvexityPackage4 S}
    {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    {H : Set Vec3} {Z : VecField4} {Φ : ℝ → Vec4 → Vec4}
    (hfam : IsMaximalFamilyExt4 S P ε₀ H Z Φ)
    {K : Set Vec3} (hK_cpt : IsCompact K) (hK_sub : K ⊆ frontier H ∩ S.openErgoregion3) :
    ∃ (O : Set Vec3) (C c : ℝ) (J_lim : Vec3 → KillJet4),
      IsOpen O ∧ K ⊆ O ∧ O ⊆ S.openErgoregion3 ∧
      O \ H = O ∩ extDomain3 S P H ∧
      1 ≤ C ∧ 0 < c ∧ c ≤ 1 ∧
      (∀ q ∈ O \ H,
        killJetSq4 (killingJetSlice3 S Z q) ≤ C ^ 2 ∧
        (∀ μ : Fin 4, |Z (spacetimePoint4 0 q) μ| ≤ C) ∧
        (∀ i : Fin 3, ∀ μ : Fin 4, |pderiv3 i (fun y => Z (spacetimePoint4 0 y) μ) q| ≤ C) ∧
        (∀ μ ν : Fin 4, |pderiv4 μ (fun z => Z z ν) (spacetimePoint4 0 q)| ≤ C) ∧
        (∀ i : Fin 3, ∀ b : Fin 4,
          |pderiv3 i (fun y => (killingJetSlice3 S Z y).1 b) q| ≤ C) ∧
        (∀ i : Fin 3, ∀ a b : Fin 4,
          |pderiv3 i (fun y => (killingJetSlice3 S Z y).2 a b) q| ≤ C) ∧
        c ≤ Real.sqrt (orbitAreaInvariant4 stationaryVec4 Z S.g (spacetimePoint4 0 q)) ∧
        Real.sqrt (orbitAreaInvariant4 stationaryVec4 Z S.g (spacetimePoint4 0 q)) ≤ c⁻¹) ∧
      (∀ p ∈ frontier H ∩ O, ∀ α ∈ extNormalCone3 H p,
        c * euclidSqFin 3 α ≤ quadForm3 ((quotientMetric3 S p)⁻¹) α) ∧
      ContinuousOn J_lim {p ∈ frontier H ∩ O | ¬ IsLineCone3 (extNormalCone3 H p)} ∧
      (∀ p ∈ frontier H ∩ O, ¬ IsLineCone3 (extNormalCone3 H p) →
        Tendsto (killingJetSlice3 S Z) (𝓝[O \ H] p) (𝓝 (J_lim p)) ∧
        Tendsto (fun q => Z (spacetimePoint4 0 q)) (𝓝[O \ H] p)
          (𝓝 (vecFromKillJet4 S.g (spacetimePoint4 0 p) (J_lim p))) ∧
        quadForm3 (quotientMetric3 S p)
          (spatialProj4 (vecFromKillJet4 S.g (spacetimePoint4 0 p) (J_lim p))) ≤ -(c ^ 2) ∧
        (∀ α ∈ extNormalCone3 H p,
          euclidDot3 α (spatialProj4 (vecFromKillJet4 S.g (spacetimePoint4 0 p) (J_lim p))) = 0) ∧
        (∀ (W_ext : Set Vec3) (Z_ext : VecField4),
          IsOpen W_ext → p ∈ W_ext → W_ext ⊆ S.Ω₃ →
          IsKillingField4 Z_ext S.g (stationaryCylinder4 W_ext) →
          (∀ q ∈ W_ext, ∀ t : ℝ, Z_ext (spacetimePoint4 t q) = Z_ext (spacetimePoint4 0 q)) →
          killingJetSlice3 S Z_ext p = J_lim p →
          ∃ r_eq > 0, euclidBall3 p r_eq ⊆ W_ext ∧
            ∀ x ∈ stationaryCylinder4 (euclidBall3 p r_eq ∩ extDomain3 S P H), Z_ext x = Z x)) := by
  by_cases hK_emp : K = ∅
  · subst hK_emp
    refine ⟨∅, 1, 1, fun _ => 0, isOpen_empty, empty_subset _, empty_subset _,
      by simp, le_rfl, zero_lt_one, le_rfl,
      fun _ hq => False.elim hq.1,
      fun _ hp => False.elim hp.2,
      by simp,
      fun _ hp => False.elim hp.2⟩
  · obtain ⟨q_init, hq_init⟩ := Set.nonempty_iff_ne_empty.mpr hK_emp
    have hloc_all : ∀ z : K,
        ∃ (V_loc : Set Vec3) (C_loc c_loc : ℝ) (J_loc : Vec3 → KillJet4),
          IsOpen V_loc ∧ (z : Vec3) ∈ V_loc ∧ V_loc ⊆ S.openErgoregion3 ∧
          V_loc \ H = V_loc ∩ extDomain3 S P H ∧
          1 ≤ C_loc ∧ 0 < c_loc ∧ c_loc ≤ 1 ∧
          (∀ q ∈ V_loc \ H,
            killJetSq4 (killingJetSlice3 S Z q) ≤ C_loc ^ 2 ∧
            (∀ μ : Fin 4, |Z (spacetimePoint4 0 q) μ| ≤ C_loc) ∧
            (∀ i : Fin 3, ∀ μ : Fin 4,
              |pderiv3 i (fun y => Z (spacetimePoint4 0 y) μ) q| ≤ C_loc) ∧
            (∀ μ ν : Fin 4, |pderiv4 μ (fun w => Z w ν) (spacetimePoint4 0 q)| ≤ C_loc) ∧
            (∀ i : Fin 3, ∀ b : Fin 4,
              |pderiv3 i (fun y => (killingJetSlice3 S Z y).1 b) q| ≤ C_loc) ∧
            (∀ i : Fin 3, ∀ a b : Fin 4,
              |pderiv3 i (fun y => (killingJetSlice3 S Z y).2 a b) q| ≤ C_loc) ∧
            c_loc ≤ Real.sqrt (orbitAreaInvariant4 stationaryVec4 Z S.g (spacetimePoint4 0 q)) ∧
            Real.sqrt (orbitAreaInvariant4 stationaryVec4 Z S.g (spacetimePoint4 0 q)) ≤
              c_loc⁻¹) ∧
          (∀ p ∈ frontier H ∩ V_loc, ∀ α ∈ extNormalCone3 H p,
            c_loc * euclidSqFin 3 α ≤ quadForm3 ((quotientMetric3 S p)⁻¹) α) ∧
          ContinuousOn J_loc {p ∈ frontier H ∩ V_loc | ¬ IsLineCone3 (extNormalCone3 H p)} ∧
          (∀ p ∈ frontier H ∩ V_loc, ¬ IsLineCone3 (extNormalCone3 H p) →
            Tendsto (killingJetSlice3 S Z) (𝓝[V_loc \ H] p) (𝓝 (J_loc p)) ∧
            Tendsto (fun q => Z (spacetimePoint4 0 q)) (𝓝[V_loc \ H] p)
              (𝓝 (vecFromKillJet4 S.g (spacetimePoint4 0 p) (J_loc p))) ∧
            quadForm3 (quotientMetric3 S p)
              (spatialProj4 (vecFromKillJet4 S.g (spacetimePoint4 0 p) (J_loc p))) ≤
                -(c_loc ^ 2) ∧
            (∀ α ∈ extNormalCone3 H p,
              euclidDot3 α
                (spatialProj4 (vecFromKillJet4 S.g (spacetimePoint4 0 p) (J_loc p))) = 0) ∧
            (∀ (W_ext : Set Vec3) (Z_ext : VecField4),
              IsOpen W_ext → p ∈ W_ext → W_ext ⊆ S.Ω₃ →
              IsKillingField4 Z_ext S.g (stationaryCylinder4 W_ext) →
              (∀ q ∈ W_ext, ∀ t : ℝ,
                Z_ext (spacetimePoint4 t q) = Z_ext (spacetimePoint4 0 q)) →
              killingJetSlice3 S Z_ext p = J_loc p →
              ∃ r_eq > 0, euclidBall3 p r_eq ⊆ W_ext ∧
                ∀ x ∈ stationaryCylinder4 (euclidBall3 p r_eq ∩ extDomain3 S P H),
                  Z_ext x = Z x)) :=
      fun z => maximal_ext_local_jet_bounds_and_limit hε₀ hfam (hK_sub z.2)
    choose V_z C_z c_z J_z hVz_open hz_Vz hVz_erg hVz_sdiff hCz_ge1 hcz_pos hcz_le1
      hVz_bds hVz_sp hJz_cont hJz_lim using hloc_all
    obtain ⟨S_fin_raw, hS_cov_raw⟩ := hK_cpt.elim_finite_subcover
      V_z hVz_open (fun q hq => mem_iUnion.mpr ⟨⟨q, hq⟩, hz_Vz ⟨q, hq⟩⟩)
    classical
    let S_fin : Finset K := insert ⟨q_init, hq_init⟩ S_fin_raw
    let O : Set Vec3 := ⋃ z ∈ S_fin, V_z z
    have hO_open : IsOpen O := isOpen_biUnion fun z _ => hVz_open z
    have hK_sub_O : K ⊆ O := fun q hq => by
      obtain ⟨z, hz_raw, hq_Vz⟩ := mem_iUnion₂.mp (hS_cov_raw hq)
      exact mem_iUnion₂.mpr ⟨z, Finset.mem_insert_of_mem hz_raw, hq_Vz⟩
    have hO_erg : O ⊆ S.openErgoregion3 :=
      iUnion₂_subset fun z _ => hVz_erg z
    have hO_sdiff : O \ H = O ∩ extDomain3 S P H := by
      ext q
      constructor
      · rintro ⟨hqO, hqnotH⟩
        obtain ⟨z, hzS, hqVz⟩ := mem_iUnion₂.mp hqO
        have hqs : q ∈ V_z z \ H := ⟨hqVz, hqnotH⟩
        rw [hVz_sdiff z] at hqs
        exact ⟨hqO, hqs.2⟩
      · rintro ⟨hqO, hqW⟩
        exact ⟨hqO, fun hqH => disjoint_extDomain3_of_subset_collarH0 hfam.H_sub_H0 q hqH hqW⟩
    let C : ℝ := 1 + ∑ z ∈ S_fin, C_z z
    have hC_ge1 : 1 ≤ C := by
      dsimp [C]
      have : 0 ≤ ∑ z ∈ S_fin, C_z z :=
        Finset.sum_nonneg fun z _ => by linarith only [hCz_ge1 z]
      linarith only [this]
    have hCz_le_C : ∀ z ∈ S_fin, C_z z ≤ C := fun z hz => by
      have h1 := Finset.single_le_sum (f := C_z)
        (fun w _ => by linarith only [hCz_ge1 w]) hz
      dsimp [C]; linarith only [h1]
    let c : ℝ := S_fin.fold min 1 c_z
    have hc_pos : 0 < c := by
      dsimp [c]; rw [Finset.lt_fold_min]; exact ⟨zero_lt_one, fun z _ => hcz_pos z⟩
    have hc_le1 : c ≤ 1 := by
      dsimp [c]
      by_contra hgt; push Not at hgt
      rw [Finset.lt_fold_min] at hgt
      exact lt_irrefl 1 hgt.1
    have hc_le_cz : ∀ z ∈ S_fin, c ≤ c_z z := fun z hz => by
      dsimp [c]
      by_contra hgt; push Not at hgt
      rw [Finset.lt_fold_min] at hgt
      exact lt_irrefl _ (hgt.2 z hz)
    -- Filter equivalence `𝓝[O \ H] p ≤ 𝓝[V_z z \ H] p` doesn't hold unless `V_z z ∈ 𝓝 p`:
    -- in fact `𝓝[V_z z \ H] p = 𝓝[O \ H] p` whenever `z ∈ S_fin` and `p ∈ V_z z`!
    have hnhdsW_eq : ∀ z ∈ S_fin, ∀ {p : Vec3}, p ∈ V_z z →
        𝓝[V_z z \ H] p = 𝓝[O \ H] p := by
      intro z hzS p hpVz
      refine le_antisymm
        (nhdsWithin_mono p fun q ⟨hqVz, hqnotH⟩ => ⟨mem_iUnion₂.mpr ⟨z, hzS, hqVz⟩, hqnotH⟩) ?_
      rw [Filter.le_def]
      intro M hM
      rw [mem_nhdsWithin] at hM ⊢
      obtain ⟨U, hU_open, hpU, hU_sub⟩ := hM
      refine ⟨U ∩ V_z z, hU_open.inter (hVz_open z), ⟨hpU, hpVz⟩, fun q ⟨⟨hqU, hqVz⟩, _, hqnotH⟩ => ?_⟩
      exact hU_sub ⟨hqU, hqVz, hqnotH⟩
    let J_lim : Vec3 → KillJet4 := fun p =>
      if h : ∃ z ∈ S_fin, p ∈ V_z z then J_z (Classical.choose h) p else 0
    have hJ_lim_eq :
        ∀ z ∈ S_fin, ∀ p ∈ frontier H ∩ V_z z, ¬ IsLineCone3 (extNormalCone3 H p) →
          J_lim p = J_z z p := by
      intro z hzS p ⟨hp_fr, hpVz⟩ hnot_line
      have hex : ∃ w ∈ S_fin, p ∈ V_z w := ⟨z, hzS, hpVz⟩
      have hdef : J_lim p = J_z (Classical.choose hex) p := by
        dsimp only [J_lim]
        split_ifs
        rfl
      rw [hdef]
      let w := Classical.choose hex
      have hwS : w ∈ S_fin := (Classical.choose_spec hex).1
      have hpVw : p ∈ V_z w := (Classical.choose_spec hex).2
      have hlim_w : Tendsto (killingJetSlice3 S Z) (𝓝[O \ H] p) (𝓝 (J_z w p)) := by
        rw [← hnhdsW_eq w hwS hpVw]
        exact (hJz_lim w p ⟨hp_fr, hpVw⟩ hnot_line).1
      have hlim_z : Tendsto (killingJetSlice3 S Z) (𝓝[O \ H] p) (𝓝 (J_z z p)) := by
        rw [← hnhdsW_eq z hzS hpVz]
        exact (hJz_lim z p ⟨hp_fr, hpVz⟩ hnot_line).1
      have hne : (𝓝[O \ H] p).NeBot :=
        nhdsWithin_sdiff_neBot_of_mem_frontier hO_open ⟨hp_fr, mem_iUnion₂.mpr ⟨z, hzS, hpVz⟩⟩
      exact tendsto_nhds_unique hlim_w hlim_z
    refine ⟨O, C, c, J_lim, hO_open, hK_sub_O, hO_erg, hO_sdiff, hC_ge1, hc_pos, hc_le1,
      fun q ⟨hqO, hqnotH⟩ => ?_,
      fun p ⟨hp_fr, hpO⟩ α hα => ?_,
      ?_,
      fun p ⟨hp_fr, hpO⟩ hnot_line => ?_⟩
    · obtain ⟨z, hzS, hqVz⟩ := mem_iUnion₂.mp hqO
      have hb := hVz_bds z q ⟨hqVz, hqnotH⟩
      have hCle := hCz_le_C z hzS
      have hcle := hc_le_cz z hzS
      have hC2 : (C_z z) ^ 2 ≤ C ^ 2 :=
        sq_le_sq' (by linarith only [hCz_ge1 z, hCle]) hCle
      have hcinv : (c_z z)⁻¹ ≤ c⁻¹ := inv_anti₀ hc_pos hcle
      exact ⟨hb.1.trans hC2,
        fun μ => (hb.2.1 μ).trans hCle,
        fun i μ => (hb.2.2.1 i μ).trans hCle,
        fun μ ν => (hb.2.2.2.1 μ ν).trans hCle,
        fun i b => (hb.2.2.2.2.1 i b).trans hCle,
        fun i a b => (hb.2.2.2.2.2.1 i a b).trans hCle,
        hcle.trans hb.2.2.2.2.2.2.1,
        hb.2.2.2.2.2.2.2.trans hcinv⟩
    · obtain ⟨z, hzS, hpVz⟩ := mem_iUnion₂.mp hpO
      exact (mul_le_mul_of_nonneg_right (hc_le_cz z hzS) (euclidSqFin_nonneg 3 α)).trans
        (hVz_sp z p ⟨hp_fr, hpVz⟩ α hα)
    · -- `ContinuousOn J_lim S_nonline`
      let S_nonline : Set Vec3 := {p ∈ frontier H ∩ O | ¬ IsLineCone3 (extNormalCone3 H p)}
      intro p hpS
      obtain ⟨z, hzS, hpVz⟩ := mem_iUnion₂.mp hpS.1.2
      let S_z : Set Vec3 := {q ∈ frontier H ∩ V_z z | ¬ IsLineCone3 (extNormalCone3 H q)}
      have hpSz : p ∈ S_z := ⟨⟨hpS.1.1, hpVz⟩, hpS.2⟩
      have hcw_z : ContinuousWithinAt (J_z z) S_z p := hJz_cont z p hpSz
      have hnhds_Sz : 𝓝[S_nonline] p = 𝓝[S_z] p := by
        refine le_antisymm ?_
          (nhdsWithin_mono p fun q hq =>
            ⟨⟨hq.1.1, mem_iUnion₂.mpr ⟨z, hzS, hq.1.2⟩⟩, hq.2⟩)
        rw [Filter.le_def]
        intro M hM
        rw [mem_nhdsWithin] at hM ⊢
        obtain ⟨U, hU_open, hpU, hU_sub⟩ := hM
        refine ⟨U ∩ V_z z, hU_open.inter (hVz_open z), ⟨hpU, hpVz⟩,
          fun q ⟨⟨hqU, hqVz⟩, hqS⟩ => hU_sub ⟨hqU, ⟨hqS.1.1, hqVz⟩, hqS.2⟩⟩
      rw [ContinuousWithinAt, hnhds_Sz, hJ_lim_eq z hzS p ⟨hpS.1.1, hpVz⟩ hpS.2]
      refine hcw_z.tendsto.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with q hq
      exact (hJ_lim_eq z hzS q hq.1 hq.2).symm
    · obtain ⟨z, hzS, hpVz⟩ := mem_iUnion₂.mp hpO
      have hJeq := hJ_lim_eq z hzS p ⟨hp_fr, hpVz⟩ hnot_line
      have hprops := hJz_lim z p ⟨hp_fr, hpVz⟩ hnot_line
      rw [hJeq, ← hnhdsW_eq z hzS hpVz]
      have hcle := hc_le_cz z hzS
      have hc2 : c ^ 2 ≤ (c_z z) ^ 2 := sq_le_sq' (by linarith only [hc_pos, hcle]) hcle
      exact ⟨hprops.1, hprops.2.1,
        hprops.2.2.1.trans (by linarith only [hc2]),
        hprops.2.2.2.1, hprops.2.2.2.2⟩

/-- **Uniform `C¹` Killing Bounds and `c ≤ ρ ≤ c⁻¹` on `K₀ ∩ extDomain3 S P H` for Any Compact
`K₀ ⊆ S.openErgoregion3`** (direct corollary of Radu Lemma 4.4 `(4.28)`, used in Proposition 4.9
`(4.65)`): covering `K₀ ∩ frontier H` by `O` from `maximal_ext_boundary_jet_limit` and bounding
the smooth exterior remainder `(K₀ ∩ closure (extDomain3 S P H)) \ O ⊆ extDomain3 S P H` by
compactness yields uniform `C¹` bounds on `Z` and `c ≤ ρ ≤ c⁻¹` throughout `K₀ ∩ extDomain3 S P H`. -/
theorem maximal_ext_compact_ergoregion_c1_bounds
    {S : RotatingDegenerateVacuumExterior4} {P : DegenerateCollarConvexityPackage4 S}
    {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    {H : Set Vec3} {Z : VecField4} {Φ : ℝ → Vec4 → Vec4}
    (hfam : IsMaximalFamilyExt4 S P ε₀ H Z Φ)
    {K₀ : Set Vec3} (hK₀_cpt : IsCompact K₀) (hK₀_erg : K₀ ⊆ S.openErgoregion3) :
    ∃ (C c : ℝ),
      1 ≤ C ∧ 0 < c ∧ c ≤ 1 ∧
      ∀ q ∈ K₀ ∩ extDomain3 S P H,
        killJetSq4 (killingJetSlice3 S Z q) ≤ C ^ 2 ∧
        (∀ μ : Fin 4, |Z (spacetimePoint4 0 q) μ| ≤ C) ∧
        (∀ i : Fin 3, ∀ μ : Fin 4, |pderiv3 i (fun y => Z (spacetimePoint4 0 y) μ) q| ≤ C) ∧
        (∀ μ ν : Fin 4, |pderiv4 μ (fun z => Z z ν) (spacetimePoint4 0 q)| ≤ C) ∧
        c ≤ Real.sqrt (orbitAreaInvariant4 stationaryVec4 Z S.g (spacetimePoint4 0 q)) ∧
        Real.sqrt (orbitAreaInvariant4 stationaryVec4 Z S.g (spacetimePoint4 0 q)) ≤ c⁻¹ := by
  let K_fr : Set Vec3 := K₀ ∩ frontier H
  have hKfr_cpt : IsCompact K_fr := hK₀_cpt.inter_right isClosed_frontier
  have hKfr_sub : K_fr ⊆ frontier H ∩ S.openErgoregion3 :=
    fun q ⟨hqK, hqfr⟩ => ⟨hqfr, hK₀_erg hqK⟩
  obtain ⟨O, C_O, c_O, _, hO_open, hKfr_sub_O, _, hO_sdiff, hCO_ge1, hcO_pos, hcO_le1,
    hO_bds, _, _, _⟩ :=
    maximal_ext_boundary_jet_limit hε₀ hfam hKfr_cpt hKfr_sub
  let K_rem : Set Vec3 := (K₀ ∩ closure (extDomain3 S P H)) \ O
  have hKrem_cpt : IsCompact K_rem :=
    (hK₀_cpt.inter_right isClosed_closure).inter_right hO_open.isClosed_compl
  have hKrem_sub : K_rem ⊆ extDomain3 S P H ∩ S.openErgoregion3 := by
    intro q ⟨⟨hqK, hq_clW⟩, hq_notO⟩
    have hq_erg : q ∈ S.openErgoregion3 := hK₀_erg hqK
    refine ⟨?_, hq_erg⟩
    by_cases hcl_Cm : q ∈ closure P.C_minus
    · exact Or.inl (P.closure_C_minus_sub ⟨hcl_Cm, hq_erg.1⟩)
    · have hq_notH : q ∉ H := by
        intro hqH
        have hnot_int : q ∉ interior H := by
          intro hq_int
          obtain ⟨w, hw_int, hw_W⟩ :=
            _root_.mem_closure_iff.mp hq_clW (interior H) isOpen_interior hq_int
          exact disjoint_extDomain3_of_subset_collarH0 hfam.H_sub_H0 w (interior_subset hw_int) hw_W
        have hq_fr : q ∈ frontier H := ⟨subset_closure hqH, hnot_int⟩
        exact hq_notO (hKfr_sub_O ⟨hqK, hq_fr⟩)
      exact Or.inr ⟨⟨⟨⟨hq_erg.1, hq_erg.2.le⟩, fun hCm => hcl_Cm (subset_closure hCm)⟩, hq_notH⟩, hq_erg⟩
  by_cases hKrem_emp : K_rem = ∅
  · refine ⟨C_O, c_O, hCO_ge1, hcO_pos, hcO_le1, fun q ⟨hqK, hqW⟩ => ?_⟩
    have hqO : q ∈ O := by
      by_contra hnotO
      have hmem : q ∈ K_rem := ⟨⟨hqK, subset_closure hqW⟩, hnotO⟩
      rw [hKrem_emp] at hmem; exact hmem
    have hqs : q ∈ O \ H := by rw [hO_sdiff]; exact ⟨hqO, hqW⟩
    have hb := hO_bds q hqs
    exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2⟩
  · obtain ⟨q_r0, hq_r0⟩ := Set.nonempty_iff_ne_empty.mpr hKrem_emp
    have hadm := hfam.toAdmissible
    have hpflow := hfam.periodic_flow.toIsPeriodicKillingFlow4
    obtain ⟨_, _, hpZ3_eq⟩ := maximal_ext_stationary_Z hfam
    obtain ⟨hρ_cd, hρ_props, _, _⟩ := admissible_ext_quotient_covDeriv3 S P hadm
    let ρ : Vec3 → ℝ := fun q =>
      Real.sqrt (orbitAreaInvariant4 stationaryVec4 Z S.g (spacetimePoint4 0 q))
    have hUW_open := isOpen_stationaryCylinder4 hadm.W_open
    have hgW : IsSmoothLorentzianMetric4 S.g (stationaryCylinder4 (extDomain3 S P H)) :=
      ⟨hUW_open,
       fun a b => (S.vacuum.smooth a b).mono fun _ hx => S.Q_sub_Ω₃ (hadm.W_sub_Q hx),
       fun y hy => S.vacuum.lorentzian y (S.Q_sub_Ω₃ (hadm.W_sub_Q hy))⟩
    obtain ⟨hξW_cd, hFW_cd⟩ := contDiffOn_killingJet4 hgW hpflow.killing
    have hpt_cont : Continuous (spacetimePoint4 0) :=
      contDiff_spacetimePoint4.continuous.comp (continuous_const.prodMk continuous_id)
    have hmaps_UW : MapsTo (spacetimePoint4 0) K_rem (stationaryCylinder4 (extDomain3 S P H)) :=
      fun q hq => (mem_stationaryCylinder4_spacetimePoint4 _ 0 q).mpr (hKrem_sub hq).1
    let env_rem : Vec3 → ℝ := fun q =>
      1 + Real.sqrt (killJetSq4 (killingJetSlice3 S Z q)) +
      (∑ μ : Fin 4, |Z (spacetimePoint4 0 q) μ|) +
      (∑ u : Fin 4, ∑ ν : Fin 4, |pderiv4 u (fun z => Z z ν) (spacetimePoint4 0 q)|)
    have henv_cont : ContinuousOn env_rem K_rem := by
      have hc_jet : ContinuousOn (fun q => Real.sqrt (killJetSq4 (killingJetSlice3 S Z q))) K_rem := by
        refine Real.continuous_sqrt.comp_continuousOn ?_
        unfold killJetSq4 killingJetSlice3
        exact (continuousOn_finsetSum univ fun b _ =>
          (((hξW_cd b).continuousOn.comp hpt_cont.continuousOn hmaps_UW).pow 2)).add
          (continuousOn_finsetSum univ fun a _ =>
            continuousOn_finsetSum univ fun b _ =>
              (((hFW_cd a b).continuousOn.comp hpt_cont.continuousOn hmaps_UW).pow 2))
      have hc_Z : ContinuousOn (fun q => ∑ μ : Fin 4, |Z (spacetimePoint4 0 q) μ|) K_rem :=
        continuousOn_finsetSum univ fun μ _ =>
          (((hpflow.killing.smooth μ).continuousOn.comp hpt_cont.continuousOn hmaps_UW).abs)
      have hc_dZ : ContinuousOn
          (fun q => ∑ u : Fin 4, ∑ ν : Fin 4,
            |pderiv4 u (fun z => Z z ν) (spacetimePoint4 0 q)|) K_rem :=
        continuousOn_finsetSum univ fun u _ =>
          continuousOn_finsetSum univ fun ν _ =>
            (((contDiffOn_pderiv4_top u hUW_open (hpflow.killing.smooth ν)).continuousOn.comp
              hpt_cont.continuousOn hmaps_UW).abs)
      exact ((continuousOn_const.add hc_jet).add hc_Z).add hc_dZ
    obtain ⟨q_em, _, hem_max⟩ := hKrem_cpt.exists_isMaxOn ⟨q_r0, hq_r0⟩ henv_cont
    have hρ_cont_rem : ContinuousOn ρ K_rem := hρ_cd.continuousOn.mono hKrem_sub
    obtain ⟨q_ρlo, hq_ρlo_K, hρ_lo_min⟩ := hKrem_cpt.exists_isMinOn ⟨q_r0, hq_r0⟩ hρ_cont_rem
    obtain ⟨q_ρhi, _, hρ_hi_max⟩ := hKrem_cpt.exists_isMaxOn ⟨q_r0, hq_r0⟩ hρ_cont_rem
    let C : ℝ := max C_O (env_rem q_em)
    have hC_ge1 : 1 ≤ C := hCO_ge1.trans (le_max_left _ _)
    have hρlo_pos : 0 < ρ q_ρlo := (hρ_props q_ρlo (hKrem_sub hq_ρlo_K)).1
    have hρhi_pos : 0 < ρ q_ρhi :=
      lt_of_lt_of_le hρlo_pos ((hρ_lo_min hq_r0).trans (hρ_hi_max hq_r0))
    let c : ℝ := min c_O (min (ρ q_ρlo) (ρ q_ρhi)⁻¹)
    have hc_pos : 0 < c := lt_min hcO_pos (lt_min hρlo_pos (inv_pos.mpr hρhi_pos))
    have hc_le1 : c ≤ 1 := (min_le_left _ _).trans hcO_le1
    refine ⟨C, c, hC_ge1, hc_pos, hc_le1, fun q ⟨hqK, hqW⟩ => ?_⟩
    by_cases hqO : q ∈ O
    · have hqs : q ∈ O \ H := by rw [hO_sdiff]; exact ⟨hqO, hqW⟩
      have hb := hO_bds q hqs
      have hCle : C_O ≤ C := le_max_left _ _
      have hC2 : C_O ^ 2 ≤ C ^ 2 := sq_le_sq' (by linarith only [hCO_ge1, hCle]) hCle
      have hcle : c ≤ c_O := min_le_left _ _
      have hcinv : c_O⁻¹ ≤ c⁻¹ := inv_anti₀ hc_pos hcle
      exact ⟨hb.1.trans hC2,
        fun μ => (hb.2.1 μ).trans hCle,
        fun i μ => (hb.2.2.1 i μ).trans hCle,
        fun μ ν => (hb.2.2.2.1 μ ν).trans hCle,
        hcle.trans hb.2.2.2.2.2.2.1,
        hb.2.2.2.2.2.2.2.trans hcinv⟩
    · have hq_rem : q ∈ K_rem := ⟨⟨hqK, subset_closure hqW⟩, hqO⟩
      have hle_env : env_rem q ≤ C := (hem_max hq_rem).trans (le_max_right _ _)
      have hs0_nn : 0 ≤ Real.sqrt (killJetSq4 (killingJetSlice3 S Z q)) := Real.sqrt_nonneg _
      have hs1_nn : 0 ≤ ∑ μ : Fin 4, |Z (spacetimePoint4 0 q) μ| :=
        Finset.sum_nonneg fun _ _ => abs_nonneg _
      have hs2_nn : 0 ≤ ∑ u : Fin 4, ∑ ν : Fin 4,
          |pderiv4 u (fun z => Z z ν) (spacetimePoint4 0 q)| :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
      have hjet_le : killJetSq4 (killingJetSlice3 S Z q) ≤ C ^ 2 := by
        have h1 : Real.sqrt (killJetSq4 (killingJetSlice3 S Z q)) ≤ C := by
          dsimp [env_rem] at hle_env; linarith only [hle_env, hs1_nn, hs2_nn]
        rw [← Real.sq_sqrt (killJetSq4_nonneg _)]
        exact sq_le_sq' (by linarith only [hs0_nn, hC_ge1]) h1
      have hZ_le : ∀ μ : Fin 4, |Z (spacetimePoint4 0 q) μ| ≤ C := fun μ => by
        have h1 := Finset.single_le_sum (f := fun μ' : Fin 4 => |Z (spacetimePoint4 0 q) μ'|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ μ)
        dsimp [env_rem] at hle_env; linarith only [h1, hle_env, hs0_nn, hs2_nn]
      have hdZ4_le : ∀ u ν : Fin 4, |pderiv4 u (fun z => Z z ν) (spacetimePoint4 0 q)| ≤ C :=
        fun u ν => by
          have h_1 := Finset.single_le_sum
            (f := fun ν' : Fin 4 => |pderiv4 u (fun z => Z z ν') (spacetimePoint4 0 q)|)
            (fun _ _ => abs_nonneg _) (Finset.mem_univ ν)
          have h_2 := Finset.single_le_sum
            (f := fun u' : Fin 4 => ∑ ν' : Fin 4,
              |pderiv4 u' (fun z => Z z ν') (spacetimePoint4 0 q)|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ u)
          dsimp [env_rem] at hle_env; linarith only [h_1, h_2, hle_env, hs0_nn, hs1_nn]
      have hdZ3_le : ∀ i : Fin 3, ∀ μ : Fin 4,
          |pderiv3 i (fun y => Z (spacetimePoint4 0 y) μ) q| ≤ C := fun i μ => by
        rw [hpZ3_eq q hqW i μ]; exact hdZ4_le i.succ μ
      have hρ_lo : c ≤ ρ q :=
        ((min_le_right _ _).trans (min_le_left _ _)).trans (hρ_lo_min hq_rem)
      have hρ_hi : ρ q ≤ c⁻¹ := by
        have hc_inv : ((ρ q_ρhi)⁻¹)⁻¹ ≤ c⁻¹ :=
          inv_anti₀ hc_pos ((min_le_right _ _).trans (min_le_right _ _))
        rw [inv_inv] at hc_inv
        exact (hρ_hi_max hq_rem).trans hc_inv
      exact ⟨hjet_le, hZ_le, hdZ3_le, hdZ4_le, hρ_lo, hρ_hi⟩

end TruthMines.DegenerateErgoregionKillingExtension
