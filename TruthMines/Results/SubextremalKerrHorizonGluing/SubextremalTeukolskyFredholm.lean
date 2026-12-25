module

public import TruthMines.Results.SubextremalKerrHorizonGluing.SubextremalTeukolskyInvert

/-!
# Subextremal Kerr Horizon Fredholm Compact-Perturbation Reduction (Checkpoint 3B-2)

Builds the global 9-scalar `SO(3)` Killing 2-tensor bundle `Sym2KillingH s` on `S²`, global
cutoff-free conformal uniformization pullbacks/pushforwards along `Θ_b`, single-slice (`v = 1`)
linearized Kerr event-horizon operators `𝒬_shear(b)` and `𝒫_sub(b)`, and their exact order-2
compact-perturbation reductions to `qShearPrincipalEquiv` and `pSubPrincipalEquiv`.
-/

@[expose] public section

noncomputable section

open Filter Finset Function Matrix MeasureTheory Metric Real Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing
open TruthMines.BlackHoleUniqueness

set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

/-! ### 1. Global 9-Scalar `SO(3)` 2-Tensor Bundle `Sym2KillingH` and Laplacian Commutators -/

/-- Smooth 9-scalar `SO(3)` Killing-frame 2-tensor representation `T : Fin 3 → Fin 3 → SmoothSphereFn`. -/
abbrev Sym2KillingL := Fin 3 → Fin 3 → SmoothSphereFn

/-- Sobolev `H^r(S²)` 9-scalar `SO(3)` Killing-frame 2-tensor bundle `Fin 3 → Fin 3 → SphereH r`. -/
abbrev Sym2KillingH (r : ℕ) := Fin 3 → Fin 3 → SphereH r

/-- Embed `T : Sym2KillingL` into `Sym2KillingH r`. -/
def smoothToSym2KillingH (r : ℕ) (T : Sym2KillingL) : Sym2KillingH r :=
  fun a c => smoothToSphereH r (T a c)

/-- Assemble 9 continuous linear maps `L a c : E →L[ℝ] SphereH r` into `E →L[ℝ] Sym2KillingH r`. -/
def mkSym2KillingCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℕ}
    (L : Fin 3 → Fin 3 → E →L[ℝ] SphereH r) : E →L[ℝ] Sym2KillingH r :=
  ContinuousLinearMap.pi fun a => ContinuousLinearMap.pi fun c => L a c

@[simp] lemma mkSym2KillingCLM_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℕ}
    (L : Fin 3 → Fin 3 → E →L[ℝ] SphereH r) (x : E) (a c : Fin 3) :
    mkSym2KillingCLM L x a c = L a c x := rfl

lemma isCompactOperator_mkSym2KillingCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℕ} (L : Fin 3 → Fin 3 → E →L[ℝ] SphereH r)
    (hL : ∀ a c : Fin 3, IsCompactOperator (L a c)) :
    IsCompactOperator (mkSym2KillingCLM L) := by
  have heq : mkSym2KillingCLM L =
      ∑ a : Fin 3, ∑ c : Fin 3,
        (ContinuousLinearMap.single (R := ℝ) (φ := fun _ : Fin 3 => Fin 3 → SphereH r) a).comp
          ((ContinuousLinearMap.single (R := ℝ) (φ := fun _ : Fin 3 => SphereH r) c).comp (L a c)) := by
    ext x a c
    simp only [mkSym2KillingCLM_apply, _root_.sum_apply, Finset.sum_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.single_apply, Pi.single_apply]
    rw [Finset.sum_eq_single a]
    · simp only [↓reduceIte, Finset.sum_apply, Pi.single_apply]
      rw [Finset.sum_eq_single c]
      · simp
      · intro d _ hdc; simp [hdc.symm]
      · intro hc; exact False.elim (hc (Finset.mem_univ c))
    · intro b _ hba; simp [hba.symm]
    · intro ha; exact False.elim (ha (Finset.mem_univ a))
  rw [heq]
  refine isCompactOperator_clm_sum Finset.univ _ fun a _ =>
    isCompactOperator_clm_sum Finset.univ _ fun c _ => ?_
  exact ((hL a c).clm_comp
    (ContinuousLinearMap.single (R := ℝ) (φ := fun _ : Fin 3 => SphereH r) c)).clm_comp
    (ContinuousLinearMap.single (R := ℝ) (φ := fun _ : Fin 3 => Fin 3 → SphereH r) a)

/-- Sobolev inclusion `Sym2KillingH r₁ →L[ℝ] Sym2KillingH r₂` (`r₂ ≤ r₁`). -/
def sym2KillingIncl (r₁ r₂ : ℕ) (h : r₂ ≤ r₁) : Sym2KillingH r₁ →L[ℝ] Sym2KillingH r₂ :=
  mkSym2KillingCLM fun a c => (sphereIncl r₁ r₂ h).comp (projKillingMatCLM r₁ a c)

@[simp] lemma sym2KillingIncl_apply (r₁ r₂ : ℕ) (h : r₂ ≤ r₁) (T : Sym2KillingH r₁) (a c : Fin 3) :
    sym2KillingIncl r₁ r₂ h T a c = sphereIncl r₁ r₂ h (T a c) := rfl

lemma isCompactOperator_sym2KillingIncl {r₁ r₂ : ℕ} (h : r₂ < r₁) :
    IsCompactOperator (sym2KillingIncl r₁ r₂ (le_of_lt h)) :=
  isCompactOperator_mkSym2KillingCLM _ fun a c =>
    (isCompactOperator_sphereIncl h).comp_clm (projKillingMatCLM r₁ a c)

/-- Componentwise `halfTurnCLM` on `Sym2KillingH r`. -/
def sym2KillingHalfTurnCLM (r : ℕ) : Sym2KillingH r →L[ℝ] Sym2KillingH r :=
  mkSym2KillingCLM fun a c => (halfTurnCLM r).comp (projKillingMatCLM r a c)

@[simp] lemma sym2KillingHalfTurnCLM_apply (r : ℕ) (T : Sym2KillingH r) (a c : Fin 3) :
    sym2KillingHalfTurnCLM r T a c = halfTurnCLM r (T a c) := rfl

/-- Componentwise round-sphere Laplacian on `Sym2KillingH`. -/
def sym2KillingLapH (s : ℕ) : Sym2KillingH (s + 2) →L[ℝ] Sym2KillingH s :=
  mkSym2KillingCLM fun a c => (sphereLapH s).comp (projKillingMatCLM (s + 2) a c)

@[simp] lemma sym2KillingLapH_apply (s : ℕ) (T : Sym2KillingH (s + 2)) (a c : Fin 3) :
    sym2KillingLapH s T a c = sphereLapH s (T a c) := rfl

@[simp] lemma sym2KillingLapH_smooth (s : ℕ) (T : Sym2KillingL) :
    sym2KillingLapH s (smoothToSym2KillingH (s + 2) T) =
      smoothToSym2KillingH s (fun a c => sphereLap (T a c)) := by
  ext a c
  simp [smoothToSym2KillingH]

/-- Round spin-2 synthesis `(u₁, u₂) ↦ S(u₁) + (*S)(u₂)` into `Sym2KillingH s`. -/
def roundSpin2SynthH (s : ℕ) : (SphereH (s + 2) × SphereH (s + 2)) →L[ℝ] Sym2KillingH s :=
  mkSym2KillingCLM fun a c =>
    (tracefreeHessLH a c s).comp (ContinuousLinearMap.fst ℝ _ _) +
    (dualTracefreeHessLH a c s).comp (ContinuousLinearMap.snd ℝ _ _)

@[simp] lemma roundSpin2SynthH_apply (s : ℕ) (u₁ u₂ : SphereH (s + 2)) (a c : Fin 3) :
    roundSpin2SynthH s (u₁, u₂) a c =
      tracefreeHessLH a c s u₁ + dualTracefreeHessLH a c s u₂ := rfl

lemma divDivKillingH_roundSpin2SynthH (s : ℕ) (u₁ u₂ : SphereH (s + 4)) :
    divDivKillingH s (roundSpin2SynthH (s + 2) (u₁, u₂)) = biharmonicSpin2H s u₁ := by
  have hsplit : roundSpin2SynthH (s + 2) (u₁, u₂) =
      (fun a c => tracefreeHessLH a c (s + 2) u₁) +
      (fun a c => dualTracefreeHessLH a c (s + 2) u₂) := by
    ext a c; rfl
  rw [hsplit, map_add, (round_spin2_hodge_identities_H s u₁).1,
      (round_spin2_hodge_identities_H s u₂).2.1, add_zero]

lemma curlDivKillingH_roundSpin2SynthH (s : ℕ) (u₁ u₂ : SphereH (s + 4)) :
    curlDivKillingH s (roundSpin2SynthH (s + 2) (u₁, u₂)) = biharmonicSpin2H s u₂ := by
  have hsplit : roundSpin2SynthH (s + 2) (u₁, u₂) =
      (fun a c => tracefreeHessLH a c (s + 2) u₁) +
      (fun a c => dualTracefreeHessLH a c (s + 2) u₂) := by
    ext a c; rfl
  rw [hsplit, map_add, (round_spin2_hodge_identities_H s u₁).2.2.1,
      (round_spin2_hodge_identities_H s u₂).2.2.2, zero_add]

lemma killLH_sphereLapH_comm (j : Fin 3) (s : ℕ) :
    (killLH j s).comp (sphereLapH (s + 1)) = (sphereLapH s).comp (killLH j (s + 2)) := by
  apply clm_eq_of_smoothToSphereH_eq
  intro f
  dsimp
  rw [sphereLapH_smooth, killLH_smooth, killLH_smooth, sphereLapH_smooth, killL_sphereLap_comm]

/-- Exact commutation `divDivKillingH s (sym2KillingLapH (s + 2) T) = sphereLapH s (divDivKillingH (s + 2) T)`. -/
theorem divDivKillingH_sym2KillingLapH (s : ℕ) (T : Sym2KillingH (s + 4)) :
    divDivKillingH s (sym2KillingLapH (s + 2) T) =
      sphereLapH s (divDivKillingH (s + 2) T) := by
  unfold divDivKillingH
  simp only [_root_.sum_apply, map_sum, ContinuousLinearMap.comp_apply, projKillingMatCLM_apply,
    sym2KillingLapH_apply]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have h1 := congrFun (congrArg DFunLike.coe (killLH_sphereLapH_comm b (s + 1))) (T a b)
  have h2 := congrFun (congrArg DFunLike.coe (killLH_sphereLapH_comm a s))
    (killLH b (s + 3) (T a b))
  dsimp at h1 h2
  rw [h1, h2]

/-- Order-1 commutator `Δ_γ(a * g) - a * Δ_γ g = ∑_m ((L_m² a) * g + 2 (L_m a) * (L_m g))` on `SphereH`. -/
def lapMulCommH (a : SmoothSphereFn) (r : ℕ) : SphereH (r + 1) →L[ℝ] SphereH r :=
  ∑ m : Fin 3,
    ((mulSmoothCLM (killL m (killL m a)) r).comp (sphereIncl (r + 1) r (by omega)) +
     (2 : ℝ) • ((mulSmoothCLM (killL m a) r).comp (killLH m r)))

lemma sphereLap_mul_sub (a g : SmoothSphereFn) :
    sphereLap (a * g) - a * sphereLap g =
      ∑ m : Fin 3, (killL m (killL m a) * g + (2 : ℝ) • (killL m a * killL m g)) := by
  simp only [sphereLap_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [killL_mul, map_add, killL_mul, killL_mul]
  ext c p
  simp only [SmoothSphereFn.sub_chart, SmoothSphereFn.add_chart, SmoothSphereFn.mul_chart,
    SmoothSphereFn.smul_chart]
  ring

lemma sphereLapH_mulSmoothCLM_sub (a : SmoothSphereFn) (s : ℕ) :
    (sphereLapH s).comp (mulSmoothCLM a (s + 2)) - (mulSmoothCLM a s).comp (sphereLapH s) =
      (sphereIncl (s + 1) s (by omega)).comp (lapMulCommH a (s + 1)) := by
  apply clm_eq_of_smoothToSphereH_eq
  intro g
  simp only [_root_.sub_apply, ContinuousLinearMap.comp_apply, mulSmoothCLM_smooth,
    sphereLapH_smooth, ← smoothToSphereH_sub, sphereLap_mul_sub]
  unfold lapMulCommH
  simp only [_root_.sum_apply, _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
    map_sum, map_add, map_smul, sphereIncl_smooth, killLH_smooth, mulSmoothCLM_smooth]
  change smoothToSphereHLM s _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => by simp [smoothToSphereH_add, smoothToSphereH_smul]

lemma isCompactOperator_tangentialGradLH_sphereLapH_sub (a : Fin 3) (s : ℕ) :
    IsCompactOperator
      ((tangentialGradLH a s).comp (sphereLapH (s + 1)) -
       (sphereLapH s).comp (tangentialGradLH a (s + 2))) := by
  have heq :
      (tangentialGradLH a s).comp (sphereLapH (s + 1)) -
        (sphereLapH s).comp (tangentialGradLH a (s + 2)) =
      ∑ b : Fin 3, ∑ c : Fin 3,
        (-leviCivita3 a b c) •
          ((sphereIncl (s + 1) s (by omega)).comp
            ((lapMulCommH (SmoothSphereFn.sphereOmega b) (s + 1)).comp
              ((killLH c (s + 2)).comp (sphereIncl (s + 1 + 2) (s + 2 + 1) (by omega))))) := by
    apply clm_eq_of_smoothToSphereH_eq
    intro f
    unfold tangentialGradLH lapMulCommH
    simp only [_root_.sub_apply, _root_.sum_apply, _root_.smul_apply, _root_.add_apply,
      ContinuousLinearMap.comp_apply, map_sum, map_smul, map_add,
      sphereIncl_smooth, sphereLapH_smooth, killLH_smooth, mulSmoothCLM_smooth,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
    rw [killL_sphereLap_comm, ← smul_sub]
    have hneg_sub :
        smoothToSphereH s (SmoothSphereFn.sphereOmega b * sphereLap (killL c f)) -
          smoothToSphereH s (sphereLap (SmoothSphereFn.sphereOmega b * killL c f)) =
        -(smoothToSphereH s (sphereLap (SmoothSphereFn.sphereOmega b * killL c f) -
          SmoothSphereFn.sphereOmega b * sphereLap (killL c f))) := by
      rw [smoothToSphereH_sub]; abel
    rw [hneg_sub, sphereLap_mul_sub, smul_neg, ← neg_smul]
    congr 1
    change smoothToSphereHLM s _ = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun m _ => by simp [smoothToSphereH_add, smoothToSphereH_smul]
  rw [heq]
  refine isCompactOperator_clm_sum Finset.univ _ fun b _ =>
    isCompactOperator_clm_sum Finset.univ _ fun c _ => ?_
  let T_bc : SphereH (s + 1 + 2) →L[ℝ] SphereH s :=
    (sphereIncl (s + 1) s (by omega)).comp
      ((lapMulCommH (SmoothSphereFn.sphereOmega b) (s + 1)).comp
        ((killLH c (s + 2)).comp (sphereIncl (s + 1 + 2) (s + 2 + 1) (by omega))))
  have hT : IsCompactOperator T_bc :=
    (isCompactOperator_sphereIncl (by omega : s < s + 1)).comp_clm _
  exact hT.smul (-leviCivita3 a b c)

/-- Compactness of the commutator
`curlDivKillingH s ∘ sym2KillingLapH (s + 2) - sphereLapH s ∘ curlDivKillingH (s + 2)`. -/
theorem isCompactOperator_curlDivKillingH_sym2KillingLapH_sub (s : ℕ) :
    IsCompactOperator
      ((curlDivKillingH s).comp (sym2KillingLapH (s + 2)) -
       (sphereLapH s).comp (curlDivKillingH (s + 2))) := by
  have heq :
      (curlDivKillingH s).comp (sym2KillingLapH (s + 2)) -
        (sphereLapH s).comp (curlDivKillingH (s + 2)) =
      -∑ a : Fin 3, ∑ b : Fin 3,
        (((tangentialGradLH a s).comp (sphereLapH (s + 1)) -
          (sphereLapH s).comp (tangentialGradLH a (s + 2)))).comp
          ((killLH b (s + 3)).comp (projKillingMatCLM (s + 4) a b)) := by
    ext T
    unfold curlDivKillingH
    simp only [_root_.sub_apply, _root_.neg_apply, _root_.sum_apply,
      ContinuousLinearMap.comp_apply, map_neg, map_sum, projKillingMatCLM_apply,
      sym2KillingLapH_apply]
    have hsub : ∀ x y : SphereH s, -x - -y = -(x - y) := fun x y => by abel
    rw [hsub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hk := congrFun (congrArg DFunLike.coe (killLH_sphereLapH_comm b (s + 1))) (T a b)
    dsimp at hk
    rw [hk]
  rw [heq]
  exact (isCompactOperator_clm_sum Finset.univ _ fun a _ =>
    isCompactOperator_clm_sum Finset.univ _ fun b _ =>
      (isCompactOperator_tangentialGradLH_sphereLapH_sub a s).comp_clm _).neg

/-! ### 2. Global Cutoff-Free Conformal Uniformization Pullback & Pushforward on `Sym2KillingH` -/

/-- Inverse Jacobian entries `((D Θ_b(p))⁻¹)_{i j}` (`i, j ∈ {1, 2}`) of `thetaFwd b` on `Pt2`
(computed purely algebraically from `dThetaFwd` with zero differentiation of `thetaInv`). -/
def dThetaFwdDet (b : ℝ) (p : Pt2) : ℝ :=
  dThetaFwd11 b p * dThetaFwd22 b p - (dThetaFwd12 b p) ^ 2

def dThetaFwdInv11 (b : ℝ) (p : Pt2) : ℝ :=
  dThetaFwd22 b p / dThetaFwdDet b p

def dThetaFwdInv12 (b : ℝ) (p : Pt2) : ℝ :=
  -dThetaFwd12 b p / dThetaFwdDet b p

def dThetaFwdInv22 (b : ℝ) (p : Pt2) : ℝ :=
  dThetaFwd11 b p / dThetaFwdDet b p

lemma contDiff_dThetaFwdInv (b : ℝ) :
    ContDiff ℝ smoothOrder (dThetaFwdInv11 b) ∧
    ContDiff ℝ smoothOrder (dThetaFwdInv12 b) ∧
    ContDiff ℝ smoothOrder (dThetaFwdInv22 b) := by
  obtain ⟨h11, h12, h22⟩ := contDiff_dThetaFwd b
  have hdet : ContDiff ℝ smoothOrder (dThetaFwdDet b) :=
    (h11.mul h22).sub (h12.pow 2)
  have hne : ∀ p : Pt2, dThetaFwdDet b p ≠ 0 :=
    fun p => ne_of_gt (det_dThetaFwd_pos b p)
  exact ⟨h22.div hdet hne, h12.neg.div hdet hne, h11.div hdet hne⟩

/-- Global `SO(3)` Killing-frame pullback matrix entry
`M_{b, d, a}(c, p) = γ₀(L_a(c, Θ_b(p)), D Θ_b(p) L_d(c, p))`. -/
def thetaPullMatChart (b : ℝ) (d a : Fin 3) (c : Bool) (p : Pt2) : ℝ :=
  let q := thetaFwd b p
  let vx := dThetaFwd11 b p * killVecX c d p + dThetaFwd12 b p * killVecY c d p
  let vy := dThetaFwd12 b p * killVecX c d p + dThetaFwd22 b p * killVecY c d p
  (4 / (1 + normSq2 q) ^ 2) * (killVecX c a q * vx + killVecY c a q * vy)

/-- Global `SO(3)` Killing-frame inverse-pushforward matrix entry
`N_{b, a, d}(c, p) = γ₀(L_d(c, p), (D Θ_b(p))⁻¹ L_a(c, Θ_b(p)))`. -/
def thetaPushMatChart (b : ℝ) (a d : Fin 3) (c : Bool) (p : Pt2) : ℝ :=
  let q := thetaFwd b p
  let wx := dThetaFwdInv11 b p * killVecX c a q + dThetaFwdInv12 b p * killVecY c a q
  let wy := dThetaFwdInv12 b p * killVecX c a q + dThetaFwdInv22 b p * killVecY c a q
  (4 / (1 + normSq2 p) ^ 2) * (killVecX c d p * wx + killVecY c d p * wy)

lemma contDiff_thetaPullMatChart (b : ℝ) (d a : Fin 3) (c : Bool) :
    ContDiff ℝ smoothOrder (thetaPullMatChart b d a c) := by
  obtain ⟨h11, h12, h22⟩ := contDiff_dThetaFwd b
  have hth := contDiff_thetaFwd b
  have hden : ContDiff ℝ smoothOrder (fun p : Pt2 => (1 + normSq2 (thetaFwd b p)) ^ 2) :=
    (contDiff_const.add (contDiff_normSq2_smooth.comp hth)).pow 2
  have hfac : ContDiff ℝ smoothOrder (fun p : Pt2 => 4 / (1 + normSq2 (thetaFwd b p)) ^ 2) :=
    (contDiff_const (c := (4 : ℝ))).div hden fun _ => pow_ne_zero 2 (one_add_normSq2_ne_zero _)
  have hvx := (h11.mul (contDiff_killVecX c d)).add (h12.mul (contDiff_killVecY c d))
  have hvy := (h12.mul (contDiff_killVecX c d)).add (h22.mul (contDiff_killVecY c d))
  exact hfac.mul
    ((((contDiff_killVecX c a).comp hth).mul hvx).add
     (((contDiff_killVecY c a).comp hth).mul hvy))

lemma contDiff_thetaPushMatChart (b : ℝ) (a d : Fin 3) (c : Bool) :
    ContDiff ℝ smoothOrder (thetaPushMatChart b a d c) := by
  obtain ⟨h11, h12, h22⟩ := contDiff_dThetaFwdInv b
  have hth := contDiff_thetaFwd b
  have hden : ContDiff ℝ smoothOrder (fun p : Pt2 => (1 + normSq2 p) ^ 2) :=
    (contDiff_const.add contDiff_normSq2_smooth).pow 2
  have hfac : ContDiff ℝ smoothOrder (fun p : Pt2 => 4 / (1 + normSq2 p) ^ 2) :=
    (contDiff_const (c := (4 : ℝ))).div hden fun _ => pow_ne_zero 2 (one_add_normSq2_ne_zero _)
  have hwx := (h11.mul ((contDiff_killVecX c a).comp hth)).add
    (h12.mul ((contDiff_killVecY c a).comp hth))
  have hwy := (h12.mul ((contDiff_killVecX c a).comp hth)).add
    (h22.mul ((contDiff_killVecY c a).comp hth))
  exact hfac.mul (((contDiff_killVecX c d).mul hwx).add ((contDiff_killVecY c d).mul hwy))

lemma thetaExpFactor_inv_of_ne_zero (b : ℝ) {r2 : ℝ} (hr2 : r2 ≠ 0) :
    thetaExpFactor b (1 / r2) = (thetaExpFactor b r2)⁻¹ := by
  have hr2_pos_or : 1 + r2 ≠ 0 → 1 + 1 / r2 ≠ 0 →
      thetaSpinCoeff b * (1 - 1 / r2) / (1 + 1 / r2) =
      -(thetaSpinCoeff b * (1 - r2) / (1 + r2)) := by
    intro h1 h2
    rw [div_eq_iff h2]
    apply eq_of_sub_eq_zero; field_simp [hr2, h1]; ring
  unfold thetaExpFactor
  rw [← Real.exp_neg]
  by_cases h1 : 1 + r2 = 0
  · have hr : r2 = -1 := by linarith
    subst hr; norm_num
  · have h2 : 1 + 1 / r2 ≠ 0 := by
      intro hc
      apply h1
      have : r2 * (1 + 1 / r2) = r2 + 1 := by field_simp [hr2]
      linarith [mul_eq_zero.mpr (Or.inr hc) ▸ this]
    rw [hr2_pos_or h1 h2]

/-- Jacobian components `j11 = (Y² - X²)/|p|⁴`, `j12 = -2 X Y / |p|⁴` of `stereoTransition2` at `p`. -/
def stereoJac2D11 (p : Pt2) : ℝ := (p.2 ^ 2 - p.1 ^ 2) / (normSq2 p) ^ 2
def stereoJac2D12 (p : Pt2) : ℝ := -2 * p.1 * p.2 / (normSq2 p) ^ 2

lemma stereoJac2D_orthog {p : Pt2} (hp : normSq2 p ≠ 0) :
    (stereoJac2D11 p) ^ 2 + (stereoJac2D12 p) ^ 2 = 1 / (normSq2 p) ^ 2 ∧
    (4 / (1 + normSq2 (stereoTransition2 p)) ^ 2) * (1 / (normSq2 p) ^ 2) =
      4 / (1 + normSq2 p) ^ 2 := by
  have h1 : 1 + normSq2 p ≠ 0 := one_add_normSq2_ne_zero p
  have hrec : 1 + 1 / normSq2 p = (1 + normSq2 p) / normSq2 p := by field_simp [hp]; ring
  constructor
  · unfold stereoJac2D11 stereoJac2D12
    apply eq_of_sub_eq_zero; field_simp [hp]; unfold normSq2; ring
  · rw [normSq2_stereoTransition2 hp, hrec]
    apply eq_of_sub_eq_zero; field_simp [hp, h1]; ring

lemma killVec_stereoTransition2 (a : Fin 3) {p : Pt2} (hp : normSq2 p ≠ 0) :
    killVecX false a (stereoTransition2 p) =
      stereoJac2D11 p * killVecX true a p + stereoJac2D12 p * killVecY true a p ∧
    killVecY false a (stereoTransition2 p) =
      stereoJac2D12 p * killVecX true a p - stereoJac2D11 p * killVecY true a p := by
  unfold stereoJac2D11 stereoJac2D12
  dsimp only [stereoTransition2]
  fin_cases a <;>
    (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      killVecX, killVecY, poleSign, Bool.false_eq_true, ↓reduceIte]
     constructor <;> (apply eq_of_sub_eq_zero; field_simp [hp]; unfold normSq2; ring))

lemma dThetaFwd_chain_stereoTransition2 (b : ℝ) {p : Pt2} (hp : normSq2 p ≠ 0) (vx vy : ℝ) :
    let p' := stereoTransition2 p
    let q := thetaFwd b p
    let wx := stereoJac2D11 p * vx + stereoJac2D12 p * vy
    let wy := stereoJac2D12 p * vx - stereoJac2D11 p * vy
    let ux := dThetaFwd11 b p * vx + dThetaFwd12 b p * vy
    let uy := dThetaFwd12 b p * vx + dThetaFwd22 b p * vy
    dThetaFwd11 b p' * wx + dThetaFwd12 b p' * wy =
      stereoJac2D11 q * ux + stereoJac2D12 q * uy ∧
    dThetaFwd12 b p' * wx + dThetaFwd22 b p' * wy =
      stereoJac2D12 q * ux - stereoJac2D11 q * uy := by
  have h1 : 1 + normSq2 p ≠ 0 := one_add_normSq2_ne_zero p
  have hb2 : 1 + b ^ 2 ≠ 0 := by positivity
  have he : thetaExpFactor b (normSq2 p) ≠ 0 := ne_of_gt (thetaExpFactor_pos b _)
  have hq : normSq2 (thetaFwd b p) ≠ 0 := normSq2_thetaFwd_ne_zero b hp
  have hrec : 1 + 1 / normSq2 p = (1 + normSq2 p) / normSq2 p := by field_simp [hp]; ring
  dsimp only
  unfold dThetaFwd11 dThetaFwd12 dThetaFwd22 dThetaFwdCoeff stereoJac2D11 stereoJac2D12
  rw [normSq2_stereoTransition2 hp, thetaExpFactor_inv_of_ne_zero b hp, hrec]
  have hnq : normSq2 (thetaFwd b p) = (thetaExpFactor b (normSq2 p)) ^ 2 * normSq2 p := by
    unfold thetaFwd normSq2; dsimp; ring
  rw [hnq] at hq ⊢
  unfold thetaFwd
  dsimp only [stereoTransition2]
  generalize thetaExpFactor b (normSq2 p) = E at he hq ⊢
  have hp_xy : p.1 ^ 2 + p.2 ^ 2 ≠ 0 := hp
  have h1_xy : 1 + (p.1 ^ 2 + p.2 ^ 2) ≠ 0 := h1
  unfold normSq2 at hp h1 hq ⊢
  constructor <;>
    (apply eq_of_sub_eq_zero
     field_simp [hp_xy, h1_xy, hb2, he, hq]
     ring)

lemma thetaPullMatChart_stereoTransition2 (b : ℝ) (d a : Fin 3) {p : Pt2} (hp : normSq2 p ≠ 0) :
    thetaPullMatChart b d a false (stereoTransition2 p) = thetaPullMatChart b d a true p := by
  let q := thetaFwd b p
  have hq : normSq2 q ≠ 0 := normSq2_thetaFwd_ne_zero b hp
  obtain ⟨hkdX, hkdY⟩ := killVec_stereoTransition2 d hp
  obtain ⟨hkaX, hkaY⟩ := killVec_stereoTransition2 a hq
  obtain ⟨hchX, hchY⟩ := dThetaFwd_chain_stereoTransition2 b hp (killVecX true d p) (killVecY true d p)
  obtain ⟨horth_q, hfac_q⟩ := stereoJac2D_orthog hq
  unfold thetaPullMatChart
  dsimp only
  rw [thetaFwd_stereoTransition2 b hp]
  change (4 / (1 + normSq2 (stereoTransition2 q)) ^ 2) * _ = _
  rw [hkdX, hkdY, hchX, hchY, hkaX, hkaY]
  have hdot :
      (stereoJac2D11 q * killVecX true a q + stereoJac2D12 q * killVecY true a q) *
        (stereoJac2D11 q * (dThetaFwd11 b p * killVecX true d p + dThetaFwd12 b p * killVecY true d p) +
         stereoJac2D12 q * (dThetaFwd12 b p * killVecX true d p + dThetaFwd22 b p * killVecY true d p)) +
      (stereoJac2D12 q * killVecX true a q - stereoJac2D11 q * killVecY true a q) *
        (stereoJac2D12 q * (dThetaFwd11 b p * killVecX true d p + dThetaFwd12 b p * killVecY true d p) -
         stereoJac2D11 q * (dThetaFwd12 b p * killVecX true d p + dThetaFwd22 b p * killVecY true d p)) =
      ((stereoJac2D11 q) ^ 2 + (stereoJac2D12 q) ^ 2) *
        (killVecX true a q * (dThetaFwd11 b p * killVecX true d p + dThetaFwd12 b p * killVecY true d p) +
         killVecY true a q * (dThetaFwd12 b p * killVecX true d p + dThetaFwd22 b p * killVecY true d p)) := by
    ring
  rw [hdot, horth_q, ← mul_assoc, hfac_q]

lemma dThetaFwdInv_apply_dThetaFwd (b : ℝ) (p : Pt2) (vx vy : ℝ) :
    dThetaFwdInv11 b p * (dThetaFwd11 b p * vx + dThetaFwd12 b p * vy) +
      dThetaFwdInv12 b p * (dThetaFwd12 b p * vx + dThetaFwd22 b p * vy) = vx ∧
    dThetaFwdInv12 b p * (dThetaFwd11 b p * vx + dThetaFwd12 b p * vy) +
      dThetaFwdInv22 b p * (dThetaFwd12 b p * vx + dThetaFwd22 b p * vy) = vy := by
  have hdet : dThetaFwdDet b p ≠ 0 := ne_of_gt (det_dThetaFwd_pos b p)
  unfold dThetaFwdInv11 dThetaFwdInv12 dThetaFwdInv22
  constructor <;>
    (apply eq_of_sub_eq_zero; field_simp [hdet]; unfold dThetaFwdDet; ring)

lemma dThetaFwd_apply_dThetaFwdInv (b : ℝ) (p : Pt2) (ux uy : ℝ) :
    dThetaFwd11 b p * (dThetaFwdInv11 b p * ux + dThetaFwdInv12 b p * uy) +
      dThetaFwd12 b p * (dThetaFwdInv12 b p * ux + dThetaFwdInv22 b p * uy) = ux ∧
    dThetaFwd12 b p * (dThetaFwdInv11 b p * ux + dThetaFwdInv12 b p * uy) +
      dThetaFwd22 b p * (dThetaFwdInv12 b p * ux + dThetaFwdInv22 b p * uy) = uy := by
  have hdet : dThetaFwdDet b p ≠ 0 := ne_of_gt (det_dThetaFwd_pos b p)
  unfold dThetaFwdInv11 dThetaFwdInv12 dThetaFwdInv22
  constructor <;>
    (apply eq_of_sub_eq_zero; field_simp [hdet]; unfold dThetaFwdDet; ring)

lemma thetaPushMatChart_stereoTransition2 (b : ℝ) (a d : Fin 3) {p : Pt2} (hp : normSq2 p ≠ 0) :
    thetaPushMatChart b a d false (stereoTransition2 p) = thetaPushMatChart b a d true p := by
  let p' := stereoTransition2 p
  let q := thetaFwd b p
  have hq : normSq2 q ≠ 0 := normSq2_thetaFwd_ne_zero b hp
  obtain ⟨hkaX, hkaY⟩ := killVec_stereoTransition2 a hq
  obtain ⟨hkdX, hkdY⟩ := killVec_stereoTransition2 d hp
  obtain ⟨horth_p, hfac_p⟩ := stereoJac2D_orthog hp
  let vx := dThetaFwdInv11 b p * killVecX true a q + dThetaFwdInv12 b p * killVecY true a q
  let vy := dThetaFwdInv12 b p * killVecX true a q + dThetaFwdInv22 b p * killVecY true a q
  obtain ⟨hux, huy⟩ := dThetaFwd_apply_dThetaFwdInv b p (killVecX true a q) (killVecY true a q)
  obtain ⟨hchX, hchY⟩ := dThetaFwd_chain_stereoTransition2 b hp vx vy
  rw [show dThetaFwd11 b p * vx + dThetaFwd12 b p * vy = killVecX true a q from hux,
      show dThetaFwd12 b p * vx + dThetaFwd22 b p * vy = killVecY true a q from huy] at hchX hchY
  obtain ⟨hinvX, hinvY⟩ := dThetaFwdInv_apply_dThetaFwd b p'
    (stereoJac2D11 p * vx + stereoJac2D12 p * vy)
    (stereoJac2D12 p * vx - stereoJac2D11 p * vy)
  rw [hchX, hchY, ← hkaX, ← hkaY] at hinvX hinvY
  unfold thetaPushMatChart
  dsimp only
  rw [thetaFwd_stereoTransition2 b hp]
  change (4 / (1 + normSq2 p') ^ 2) * _ = _
  change (4 / (1 + normSq2 (stereoTransition2 p)) ^ 2) *
    (killVecX false d (stereoTransition2 p) *
      (dThetaFwdInv11 b p' * killVecX false a (stereoTransition2 q) +
       dThetaFwdInv12 b p' * killVecY false a (stereoTransition2 q)) +
     killVecY false d (stereoTransition2 p) *
      (dThetaFwdInv12 b p' * killVecX false a (stereoTransition2 q) +
       dThetaFwdInv22 b p' * killVecY false a (stereoTransition2 q))) = _
  rw [hinvX, hinvY, hkdX, hkdY]
  have hdot :
      (stereoJac2D11 p * killVecX true d p + stereoJac2D12 p * killVecY true d p) *
        (stereoJac2D11 p * vx + stereoJac2D12 p * vy) +
      (stereoJac2D12 p * killVecX true d p - stereoJac2D11 p * killVecY true d p) *
        (stereoJac2D12 p * vx - stereoJac2D11 p * vy) =
      ((stereoJac2D11 p) ^ 2 + (stereoJac2D12 p) ^ 2) *
        (killVecX true d p * vx + killVecY true d p * vy) := by ring
  rw [hdot, horth_p, ← mul_assoc, hfac_p]

/-- Global `SmoothSphereFn` entry `M_{b, d, a}` of `D Θ_b` in the `SO(3)` Killing frame. -/
def thetaPullMatSmooth (b : ℝ) (d a : Fin 3) : SmoothSphereFn where
  chart c := thetaPullMatChart b d a c
  smooth c := contDiff_thetaPullMatChart b d a c
  transition _ hp := thetaPullMatChart_stereoTransition2 b d a hp

/-- Global `SmoothSphereFn` entry `N_{b, a, d}` of `(D Θ_b)⁻¹` in the `SO(3)` Killing frame. -/
def thetaPushMatSmooth (b : ℝ) (a d : Fin 3) : SmoothSphereFn where
  chart c := thetaPushMatChart b a d c
  smooth c := contDiff_thetaPushMatChart b a d c
  transition _ hp := thetaPushMatChart_stereoTransition2 b a d hp

/-- Parity sign `(-1)` on `j ∈ {0, 1}` and `(+1)` on `j = 2` under `halfTurn2` (`R_π`). -/
def killHalfTurnSign (j : Fin 3) : ℝ :=
  if j = 2 then 1 else -1

lemma killVec_halfTurn2 (c : Bool) (j : Fin 3) (p : Pt2) :
    killVecX c j (halfTurn2 p) = -killHalfTurnSign j * killVecX c j p ∧
    killVecY c j (halfTurn2 p) = -killHalfTurnSign j * killVecY c j p := by
  fin_cases j <;>
    (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      killHalfTurnSign, killVecX, killVecY, halfTurn2]
     constructor <;> ring)

lemma dThetaFwd_halfTurn2 (b : ℝ) (p : Pt2) :
    dThetaFwd11 b (halfTurn2 p) = dThetaFwd11 b p ∧
    dThetaFwd12 b (halfTurn2 p) = dThetaFwd12 b p ∧
    dThetaFwd22 b (halfTurn2 p) = dThetaFwd22 b p := by
  have hn : normSq2 (halfTurn2 p) = normSq2 p := by unfold halfTurn2 normSq2; dsimp; ring
  have hc : dThetaFwdCoeff b (halfTurn2 p) = dThetaFwdCoeff b p := by
    unfold dThetaFwdCoeff; rw [hn]
  refine ⟨?_, ?_, ?_⟩
  · unfold dThetaFwd11; rw [hn, hc]; dsimp [halfTurn2]; ring
  · unfold dThetaFwd12; rw [hc]; dsimp [halfTurn2]; ring
  · unfold dThetaFwd22; rw [hn, hc]; dsimp [halfTurn2]; ring

lemma halfTurnLinear_thetaPullMatSmooth (b : ℝ) (d a : Fin 3) :
    SmoothSphereFn.halfTurnLinear (thetaPullMatSmooth b d a) =
      (killHalfTurnSign d * killHalfTurnSign a) • thetaPullMatSmooth b d a := by
  ext c p
  have hn : ∀ q : Pt2, normSq2 (halfTurn2 q) = normSq2 q := fun q => by
    unfold halfTurn2 normSq2; dsimp; ring
  obtain ⟨hd11, hd12, hd22⟩ := dThetaFwd_halfTurn2 b p
  change thetaPullMatChart b d a c (halfTurn2 p) =
    (killHalfTurnSign d * killHalfTurnSign a) * thetaPullMatChart b d a c p
  unfold thetaPullMatChart
  dsimp only
  rw [thetaFwd_halfTurn2, hn, hd11, hd12, hd22,
      (killVec_halfTurn2 c d p).1, (killVec_halfTurn2 c d p).2,
      (killVec_halfTurn2 c a (thetaFwd b p)).1, (killVec_halfTurn2 c a (thetaFwd b p)).2]
  ring

lemma halfTurnLinear_thetaPushMatSmooth (b : ℝ) (a d : Fin 3) :
    SmoothSphereFn.halfTurnLinear (thetaPushMatSmooth b a d) =
      (killHalfTurnSign a * killHalfTurnSign d) • thetaPushMatSmooth b a d := by
  ext c p
  have hn : ∀ q : Pt2, normSq2 (halfTurn2 q) = normSq2 q := fun q => by
    unfold halfTurn2 normSq2; dsimp; ring
  obtain ⟨hd11, hd12, hd22⟩ := dThetaFwd_halfTurn2 b p
  have hdet : dThetaFwdDet b (halfTurn2 p) = dThetaFwdDet b p := by
    unfold dThetaFwdDet; rw [hd11, hd12, hd22]
  change thetaPushMatChart b a d c (halfTurn2 p) =
    (killHalfTurnSign a * killHalfTurnSign d) * thetaPushMatChart b a d c p
  unfold thetaPushMatChart dThetaFwdInv11 dThetaFwdInv12 dThetaFwdInv22
  dsimp only
  rw [thetaFwd_halfTurn2, hn, hd11, hd12, hd22, hdet,
      (killVec_halfTurn2 c d p).1, (killVec_halfTurn2 c d p).2,
      (killVec_halfTurn2 c a (thetaFwd b p)).1, (killVec_halfTurn2 c a (thetaFwd b p)).2]
  ring

/-- Global `SmoothSphereFn` 9-scalar `SO(3)` representation `g_ℋ(b)(L_a, L_d)` of the unit-mass Kerr
horizon metric `unitKerrHorG b`. -/
def kerrHorMetricSym2Chart (b : ℝ) (a d : Fin 3) (c : Bool) (p : Pt2) : ℝ :=
  killVecX c a p * killVecX c d p * unitKerrHorG22 b p +
    (killVecX c a p * killVecY c d p + killVecY c a p * killVecX c d p) * unitKerrHorG23 b p +
    killVecY c a p * killVecY c d p * unitKerrHorG33 b p

/-- Global `SmoothSphereFn` dual weights `(16 / (1 + |p|²)⁴) g_ℋ(b)⁻¹(L_a♭, L_d♭)` computing
`tr_{g_ℋ(b)} F = ∑_{a, d} kerrHorTraceCoeffSmooth b a d * F a d`. -/
def kerrHorTraceCoeffChart (b : ℝ) (a d : Fin 3) (c : Bool) (p : Pt2) : ℝ :=
  (16 / (1 + normSq2 p) ^ 4) *
    (killVecX c a p * killVecX c d p * unitKerrHorInv22 b p +
     (killVecX c a p * killVecY c d p + killVecY c a p * killVecX c d p) * unitKerrHorInv23 b p +
     killVecY c a p * killVecY c d p * unitKerrHorInv33 b p)

lemma unitKerrHorG_quad_stereoTransition2 (b : ℝ) {p : Pt2} (hp : normSq2 p ≠ 0)
    (vx vy wx wy : ℝ) :
    let p' := stereoTransition2 p
    let vx' := stereoJac2D11 p * vx + stereoJac2D12 p * vy
    let vy' := stereoJac2D12 p * vx - stereoJac2D11 p * vy
    let wx' := stereoJac2D11 p * wx + stereoJac2D12 p * wy
    let wy' := stereoJac2D12 p * wx - stereoJac2D11 p * wy
    vx' * wx' * unitKerrHorG22 b p' + (vx' * wy' + vy' * wx') * unitKerrHorG23 b p' +
      vy' * wy' * unitKerrHorG33 b p' =
    vx * wx * unitKerrHorG22 b p + (vx * wy + vy * wx) * unitKerrHorG23 b p +
      vy * wy * unitKerrHorG33 b p := by
  have h1 : 1 + normSq2 p ≠ 0 := one_add_normSq2_ne_zero p
  have hb2 : 1 + b ^ 2 ≠ 0 := by positivity
  have hw : unitKerrW b p ≠ 0 := ne_of_gt (unitKerrW_pos b p)
  have hrec : 1 + 1 / normSq2 p = (1 + normSq2 p) / normSq2 p := by field_simp [hp]; ring
  have hrec_m : 1 - 1 / normSq2 p = (normSq2 p - 1) / normSq2 p := by field_simp [hp]
  dsimp only
  unfold unitKerrHorG22 unitKerrHorG23 unitKerrHorG33 unitKerrHorA0 unitKerrHorB0
    stereoJac2D11 stereoJac2D12
  rw [unitKerrW_stereoTransition2 b hp, normSq2_stereoTransition2 hp, hrec, hrec_m]
  dsimp only [stereoTransition2]
  have hB : 64 * b ^ 2 * (2 + b ^ 2 + b ^ 2 * (((normSq2 p - 1) / normSq2 p) / ((1 + normSq2 p) / normSq2 p)) ^ 2) /
      ((1 + b ^ 2) ^ 2 * unitKerrW b p * ((1 + normSq2 p) / normSq2 p) ^ 4) =
      (normSq2 p) ^ 4 *
        (64 * b ^ 2 * (2 + b ^ 2 + b ^ 2 * ((1 - normSq2 p) / (1 + normSq2 p)) ^ 2) /
          ((1 + b ^ 2) ^ 2 * unitKerrW b p * (1 + normSq2 p) ^ 4)) := by
    apply eq_of_sub_eq_zero; field_simp [hp, h1, hb2, hw]; ring
  have hA : 16 / (((1 + normSq2 p) / normSq2 p) ^ 2 * unitKerrW b p) =
      (normSq2 p) ^ 2 * (16 / ((1 + normSq2 p) ^ 2 * unitKerrW b p)) := by
    apply eq_of_sub_eq_zero; field_simp [hp, h1, hw]; ring
  rw [hA, hB]
  generalize 16 / ((1 + normSq2 p) ^ 2 * unitKerrW b p) = A
  generalize 64 * b ^ 2 * (2 + b ^ 2 + b ^ 2 * ((1 - normSq2 p) / (1 + normSq2 p)) ^ 2) /
      ((1 + b ^ 2) ^ 2 * unitKerrW b p * (1 + normSq2 p) ^ 4) = B
  apply eq_of_sub_eq_zero; field_simp [hp]; unfold normSq2; ring

lemma kerrHorMetricSym2Chart_stereoTransition2 (b : ℝ) (a d : Fin 3) {p : Pt2}
    (hp : normSq2 p ≠ 0) :
    kerrHorMetricSym2Chart b a d false (stereoTransition2 p) =
      kerrHorMetricSym2Chart b a d true p := by
  obtain ⟨haX, haY⟩ := killVec_stereoTransition2 a hp
  obtain ⟨hdX, hdY⟩ := killVec_stereoTransition2 d hp
  unfold kerrHorMetricSym2Chart
  rw [haX, haY, hdX, hdY]
  exact unitKerrHorG_quad_stereoTransition2 b hp
    (killVecX true a p) (killVecY true a p) (killVecX true d p) (killVecY true d p)

lemma kerrHorTraceCoeffChart_stereoTransition2 (b : ℝ) (a d : Fin 3) {p : Pt2}
    (hp : normSq2 p ≠ 0) :
    kerrHorTraceCoeffChart b a d false (stereoTransition2 p) =
      kerrHorTraceCoeffChart b a d true p := by
  have h1 : 1 + normSq2 p ≠ 0 := one_add_normSq2_ne_zero p
  have hb2 : 1 + b ^ 2 ≠ 0 := by positivity
  have hrec : 1 + 1 / normSq2 p = (1 + normSq2 p) / normSq2 p := by field_simp [hp]; ring
  obtain ⟨haX, haY⟩ := killVec_stereoTransition2 a hp
  obtain ⟨hdX, hdY⟩ := killVec_stereoTransition2 d hp
  have hquad := unitKerrHorG_quad_stereoTransition2 b hp
    (killVecY true a p) (-killVecX true a p) (killVecY true d p) (-killVecX true d p)
  dsimp only at hquad
  unfold kerrHorTraceCoeffChart unitKerrHorInv22 unitKerrHorInv23 unitKerrHorInv33 unitKerrHorDet
  rw [haX, haY, hdX, hdY, normSq2_stereoTransition2 hp, hrec]
  have hfac_tr : (16 / ((1 + normSq2 p) / normSq2 p) ^ 4) /
      (256 / ((1 + b ^ 2) ^ 2 * ((1 + normSq2 p) / normSq2 p) ^ 4)) =
      (1 + b ^ 2) ^ 2 / 16 := by
    apply eq_of_sub_eq_zero; field_simp [hp, hb2, h1]; ring
  have hfac_p : (16 / (1 + normSq2 p) ^ 4) /
      (256 / ((1 + b ^ 2) ^ 2 * (1 + normSq2 p) ^ 4)) =
      (1 + b ^ 2) ^ 2 / 16 := by
    apply eq_of_sub_eq_zero; field_simp [hb2, h1]; ring
  have hrew : ∀ (C D g22 g23 g33 vx vy wx wy : ℝ),
      D ≠ 0 →
      C * (vx * wx * (g33 / D) + (vx * wy + vy * wx) * (-g23 / D) + vy * wy * (g22 / D)) =
      (C / D) * (vy * wy * g22 + (vy * (-wx) + (-vx) * wy) * g23 + (-vx) * (-wx) * g33) := by
    intro C D g22 g23 g33 vx vy wx wy hD
    field_simp [hD]; ring
  have hD_tr : 256 / ((1 + b ^ 2) ^ 2 * ((1 + normSq2 p) / normSq2 p) ^ 4) ≠ 0 :=
    div_ne_zero (by norm_num) (mul_ne_zero (pow_ne_zero 2 hb2) (pow_ne_zero 4 (div_ne_zero h1 hp)))
  have hD_p : 256 / ((1 + b ^ 2) ^ 2 * (1 + normSq2 p) ^ 4) ≠ 0 :=
    div_ne_zero (by norm_num) (mul_ne_zero (pow_ne_zero 2 hb2) (pow_ne_zero 4 h1))
  rw [hrew _ _ _ _ _ _ _ _ _ hD_tr, hrew _ _ _ _ _ _ _ _ _ hD_p, hfac_tr, hfac_p]
  congr 1
  convert hquad using 2 <;> ring

def kerrHorMetricSym2Smooth (b : ℝ) (a d : Fin 3) : SmoothSphereFn where
  chart c := kerrHorMetricSym2Chart b a d c
  smooth c := by
    obtain ⟨hg22, hg23, hg33⟩ := contDiff_unitKerrHorG b
    have ax := contDiff_killVecX c a; have ay := contDiff_killVecY c a
    have dx := contDiff_killVecX c d; have dy := contDiff_killVecY c d
    exact (((ax.mul dx).mul hg22).add (((ax.mul dy).add (ay.mul dx)).mul hg23)).add
      ((ay.mul dy).mul hg33)
  transition _ hp := kerrHorMetricSym2Chart_stereoTransition2 b a d hp

def kerrHorTraceCoeffSmooth (b : ℝ) (a d : Fin 3) : SmoothSphereFn where
  chart c := kerrHorTraceCoeffChart b a d c
  smooth c := by
    obtain ⟨hi22, hi23, hi33⟩ := contDiff_unitKerrHorInv b
    have ax := contDiff_killVecX c a; have ay := contDiff_killVecY c a
    have dx := contDiff_killVecX c d; have dy := contDiff_killVecY c d
    have hfac : ContDiff ℝ smoothOrder (fun p : Pt2 => 16 / (1 + normSq2 p) ^ 4) :=
      (contDiff_const (c := (16 : ℝ))).div ((contDiff_const.add contDiff_normSq2_smooth).pow 4)
        fun p => pow_ne_zero 4 (one_add_normSq2_ne_zero p)
    exact hfac.mul ((((ax.mul dx).mul hi22).add (((ax.mul dy).add (ay.mul dx)).mul hi23)).add
      ((ay.mul dy).mul hi33))
  transition _ hp := kerrHorTraceCoeffChart_stereoTransition2 b a d hp

/-- Global 0th-order Kerr horizon trace `tr_{g_ℋ(b)} F` on `Sym2KillingH s →L[ℝ] SphereH s`. -/
def kerrHorTraceCLM (b : ℝ) (s : ℕ) : Sym2KillingH s →L[ℝ] SphereH s :=
  ∑ a : Fin 3, ∑ d : Fin 3,
    (mulSmoothCLM (kerrHorTraceCoeffSmooth b a d) s).comp (projKillingMatCLM s a d)

/-- Global 0th-order Kerr horizon tracefree projection `F ↦ F - (1/2)(tr_{g_ℋ(b)} F) g_ℋ(b)`
on `Sym2KillingH s →L[ℝ] Sym2KillingH s`. -/
def kerrHorTracefreeCLM (b : ℝ) (s : ℕ) : Sym2KillingH s →L[ℝ] Sym2KillingH s :=
  ContinuousLinearMap.id ℝ (Sym2KillingH s) -
    mkSym2KillingCLM fun a d =>
      (1 / 2 : ℝ) • ((mulSmoothCLM (kerrHorMetricSym2Smooth b a d) s).comp (kerrHorTraceCLM b s))

/-- Global conformal uniformization tensor pullback `W₀ ↦ Φ_b⁻¹ • Θ_b^* W₀` on `Sym2KillingH s`. -/
def unifPullSym2CLM (b : ℝ) (hb : |b| < 1) (s : ℕ) : Sym2KillingH s →L[ℝ] Sym2KillingH s :=
  mkSym2KillingCLM fun d e =>
    ∑ a : Fin 3, ∑ m : Fin 3,
      (mulSmoothCLM (thetaConfInvSmooth b * thetaPullMatSmooth b d a * thetaPullMatSmooth b e m) s).comp
        ((thetaPullbackCLM b hb s).comp (projKillingMatCLM s a m))

/-- Global conformal uniformization scalar pullback `g₀ ↦ -(1/2) Φ_b⁻² (g₀ ∘ Θ_b)` on `SphereH s`. -/
def unifPullScalarCLM (b : ℝ) (hb : |b| < 1) (s : ℕ) : SphereH s →L[ℝ] SphereH s :=
  (-1 / 2 : ℝ) •
    ((mulSmoothCLM (thetaConfInvSmooth b * thetaConfInvSmooth b) s).comp (thetaPullbackCLM b hb s))

/-- Global conformal uniformization tracefree pushforward `F ↦ Θ_{b,*}(Φ_b² F^{tf})` on `Sym2KillingH s`
(with conformal weight `Φ_b^k`, `k = 2` for `𝒬_shear` and `k = 3` for `𝒫_sub`). -/
def unifPushWeightedTracefreeCLM (k : ℕ) (b : ℝ) (hb : |b| < 1) (s : ℕ) :
    Sym2KillingH s →L[ℝ] Sym2KillingH s :=
  (mkSym2KillingCLM fun a m =>
    (thetaPushforwardCLM b hb s).comp
      (∑ d : Fin 3, ∑ e : Fin 3,
        (mulSmoothCLM ((thetaConfSmooth b) ^ k * thetaPushMatSmooth b a d * thetaPushMatSmooth b m e) s).comp
          (projKillingMatCLM s d e))).comp (kerrHorTracefreeCLM b s)

/-- Global conformal uniformization trace pushforward `F ↦ Θ_{b,*}(Φ_b³ tr_{g_ℋ(b)} F)` on `Sym2KillingH s`. -/
def unifPushTraceCLM (b : ℝ) (hb : |b| < 1) (s : ℕ) : Sym2KillingH s →L[ℝ] SphereH s :=
  (thetaPushforwardCLM b hb s).comp
    ((mulSmoothCLM ((thetaConfSmooth b) ^ 3) s).comp (kerrHorTraceCLM b s))

/-! ### 3. Jet-Local Chart Differential Operator Coefficient Extraction (`d = 2` and `d = 3`) -/

/-- The 6 planar derivative multi-indices of order `≤ 2`:
`[], [true], [false], [true, true], [true, false], [false, false]` (`1, ∂_X, ∂_Y, ∂_X², ∂_Y ∂_X, ∂_Y²`). -/
def dirs2 : Fin 6 → List Bool
  | 0 => []
  | 1 => [true]
  | 2 => [false]
  | 3 => [true, true]
  | 4 => [true, false]
  | 5 => [false, false]

lemma dirs2_length_le (i : Fin 6) : (dirs2 i).length ≤ 2 := by
  fin_cases i <;> decide

/-- The 3 lower-order planar derivative multi-indices of order `< 2` (`[], [true], [false]`). -/
def dirs2Low : Fin 3 → List Bool
  | 0 => []
  | 1 => [true]
  | 2 => [false]

lemma dirs2Low_length_lt (i : Fin 3) : (dirs2Low i).length < 2 := by
  fin_cases i <;> decide

/-- The 10 planar derivative multi-indices of order `≤ 3`. -/
def dirs3 : Fin 10 → List Bool
  | 0 => []
  | 1 => [true]
  | 2 => [false]
  | 3 => [true, true]
  | 4 => [true, false]
  | 5 => [false, false]
  | 6 => [true, true, true]
  | 7 => [true, true, false]
  | 8 => [true, false, false]
  | 9 => [false, false, false]

lemma dirs3_length_lt_four (i : Fin 10) : (dirs3 i).length < 4 := by
  fin_cases i <;> decide

lemma mulPsiLift_congr_on_stereoDisk4 (b : Bool) {g₁ g₂ : Pt2 → ℝ}
    (hg₁ : ContDiffOn ℝ smoothOrder g₁ (stereoDisk2 4))
    (hg₂ : ContDiffOn ℝ smoothOrder g₂ (stereoDisk2 4))
    (heq : ∀ p ∈ stereoDisk2 4, g₁ p = g₂ p) :
    mulPsiLift b g₁ hg₁ = mulPsiLift b g₂ hg₂ := by
  ext b₀ p
  by_cases hb0 : b₀ = b
  · subst hb0
    rw [mulPsiLift_chart_same, mulPsiLift_chart_same]
    by_cases hp4 : normSq2 p < 4
    · rw [heq p hp4]
    · rw [psiStereo2_eq_zero_of_ge (by linarith [not_lt.mp hp4]), zero_mul, zero_mul]
  · have hb0_opp : b₀ = !b := by cases b₀ <;> cases b <;> simp_all
    subst hb0_opp
    rw [mulPsiLift_chart_opp, mulPsiLift_chart_opp]
    split_ifs with h13
    · by_cases hτ4 : normSq2 (stereoTransition2 p) < 4
      · rw [heq (stereoTransition2 p) hτ4]
      · rw [psiStereo2_eq_zero_of_ge (by linarith [not_lt.mp hτ4]), zero_mul, zero_mul]
    · rfl

/-- Whenever two `extendChartDiffOpCLM d n s` operators agree on all top-order coefficients
(`d ≤ (dirs i).length`), their difference is a compact operator `SphereH (s + d) →L[ℝ] SphereH s`. -/
theorem isCompactOperator_extendChartDiffOpCLM_sub_of_top_eq (d n : ℕ) (s : ℕ)
    (c₁ c₂ : Bool → Fin n → Pt2 → ℝ)
    (hc₁ : ∀ (b : Bool) (i : Fin n), ContDiffOn ℝ smoothOrder (c₁ b i) (stereoDisk2 4))
    (hc₂ : ∀ (b : Bool) (i : Fin n), ContDiffOn ℝ smoothOrder (c₂ b i) (stereoDisk2 4))
    (dirs : Fin n → List Bool)
    (hdirs : ∀ i : Fin n, (dirs i).length ≤ d)
    (htop : ∀ (b : Bool) (i : Fin n), ¬ (dirs i).length < d →
      ∀ p ∈ stereoDisk2 4, c₁ b i p = c₂ b i p) :
    IsCompactOperator
      (extendChartDiffOpCLM d n s c₁ hc₁ dirs hdirs -
       extendChartDiffOpCLM d n s c₂ hc₂ dirs hdirs) := by
  unfold extendChartDiffOpCLM
  simp_rw [← Finset.sum_sub_distrib]
  refine isCompactOperator_clm_sum Finset.univ _ fun b _ =>
    isCompactOperator_clm_sum Finset.univ _ fun i _ =>
      isCompactOperator_clm_sum Finset.univ _ fun k _ => ?_
  by_cases hlt : (dirs i).length < d
  · have hspec :=
      (exists_iterPDeriv_chart_killing_decomp b (dirs i)).choose_spec.choose_spec.choose_spec
    have h1 : IsCompactOperator
        ((mulSmoothCLM (mulPsiLift b (fun p => c₁ b i p *
            (exists_iterPDeriv_chart_killing_decomp b (dirs i)).choose_spec.choose k p)
          ((hc₁ b i).mul (hspec.1 k).contDiffOn)) s).comp
          ((killWordLH ((exists_iterPDeriv_chart_killing_decomp b (dirs i)).choose_spec.choose_spec.choose k) s).comp
            (sphereIncl (s + d) _ (by have := hspec.2.1 k; omega)))) :=
      isCompactOperator_mulSmooth_killWordLH_lt _ _ (lt_of_le_of_lt (hspec.2.1 k) hlt)
    have h2 : IsCompactOperator
        ((mulSmoothCLM (mulPsiLift b (fun p => c₂ b i p *
            (exists_iterPDeriv_chart_killing_decomp b (dirs i)).choose_spec.choose k p)
          ((hc₂ b i).mul (hspec.1 k).contDiffOn)) s).comp
          ((killWordLH ((exists_iterPDeriv_chart_killing_decomp b (dirs i)).choose_spec.choose_spec.choose k) s).comp
            (sphereIncl (s + d) _ (by have := hspec.2.1 k; omega)))) :=
      isCompactOperator_mulSmooth_killWordLH_lt _ _ (lt_of_le_of_lt (hspec.2.1 k) hlt)
    exact h1.sub h2
  · have hspec :=
      (exists_iterPDeriv_chart_killing_decomp b (dirs i)).choose_spec.choose_spec.choose_spec
    have hlift :
        mulPsiLift b (fun p => c₁ b i p *
          (exists_iterPDeriv_chart_killing_decomp b (dirs i)).choose_spec.choose k p)
          ((hc₁ b i).mul (hspec.1 k).contDiffOn) =
        mulPsiLift b (fun p => c₂ b i p *
          (exists_iterPDeriv_chart_killing_decomp b (dirs i)).choose_spec.choose k p)
          ((hc₂ b i).mul (hspec.1 k).contDiffOn) :=
      mulPsiLift_congr_on_stereoDisk4 b _ _ fun p hp => by rw [htop b i hlt p hp]
    rw [hlift, sub_self]
    exact isCompactOperator_zero

/-- Specialization of `isCompactOperator_extendChartDiffOpCLM_sub_of_top_eq` to `dirs2` (`d = 2, n = 6`). -/
theorem isCompactOperator_extendChartDiffOpCLM_dirs2_sub (s : ℕ)
    (c₁ c₂ : Bool → Fin 6 → Pt2 → ℝ)
    (hc₁ : ∀ (b : Bool) (i : Fin 6), ContDiffOn ℝ smoothOrder (c₁ b i) (stereoDisk2 4))
    (hc₂ : ∀ (b : Bool) (i : Fin 6), ContDiffOn ℝ smoothOrder (c₂ b i) (stereoDisk2 4))
    (htop3 : ∀ (b : Bool), ∀ p ∈ stereoDisk2 4, c₁ b 3 p = c₂ b 3 p)
    (htop4 : ∀ (b : Bool), ∀ p ∈ stereoDisk2 4, c₁ b 4 p = c₂ b 4 p)
    (htop5 : ∀ (b : Bool), ∀ p ∈ stereoDisk2 4, c₁ b 5 p = c₂ b 5 p) :
    IsCompactOperator
      (extendChartDiffOpCLM 2 6 s c₁ hc₁ dirs2 dirs2_length_le -
       extendChartDiffOpCLM 2 6 s c₂ hc₂ dirs2 dirs2_length_le) := by
  refine isCompactOperator_extendChartDiffOpCLM_sub_of_top_eq 2 6 s c₁ c₂ hc₁ hc₂
    dirs2 dirs2_length_le fun b i hnot p hp => ?_
  fin_cases i
  · exact absurd (by decide : (dirs2 0).length < 2) hnot
  · exact absurd (by decide : (dirs2 1).length < 2) hnot
  · exact absurd (by decide : (dirs2 2).length < 2) hnot
  · exact htop3 b p hp
  · exact htop4 b p hp
  · exact htop5 b p hp

/-! ### 4A. Global `SO(3)` Chain Rule Along `Θ_b`, Uniformized Horizon Metric, and `C^∞` Kerr Horizon Jet -/

lemma pderiv_comp_thetaFwd (b : ℝ) {g : Pt2 → ℝ} (hg : ContDiff ℝ smoothOrder g) (p : Pt2) :
    pderivX (fun q => g (thetaFwd b q)) p =
      dThetaFwd11 b p * pderivX g (thetaFwd b p) + dThetaFwd12 b p * pderivY g (thetaFwd b p) ∧
    pderivY (fun q => g (thetaFwd b q)) p =
      dThetaFwd12 b p * pderivX g (thetaFwd b p) + dThetaFwd22 b p * pderivY g (thetaFwd b p) := by
  obtain ⟨h11, h12, h21, h22⟩ := pderiv_thetaFwd b p
  have hd_g : DifferentiableAt ℝ g (thetaFwd b p) :=
    hg.contDiffAt.differentiableAt (by simp [smoothOrder])
  have hd_th : Differentiable ℝ (thetaFwd b) :=
    (contDiff_thetaFwd b).differentiable (by simp [smoothOrder])
  have hfg : HasFDerivAt g
      ((pderivX g (thetaFwd b p)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
       (pderivY g (thetaFwd b p)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (thetaFwd b p) := by
    refine hd_g.hasFDerivAt.congr_fderiv <| ContinuousLinearMap.ext_iff.mpr fun ⟨vx, vy⟩ => ?_
    have hex : fderiv ℝ g (thetaFwd b p) (vx, vy) =
        vx * fderiv ℝ g (thetaFwd b p) (1, 0) + vy * fderiv ℝ g (thetaFwd b p) (0, 1) := by
      have hv : (vx, vy) = vx • ((1 : ℝ), (0 : ℝ)) + vy • ((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp
      conv_lhs => rw [hv]
      rw [map_add, map_smul, map_smul]
      simp [smul_eq_mul]
    rw [hex]
    simp [pderivX, pderivY, smul_eq_mul]; ring
  constructor
  · have hpair : HasDerivAt (fun t : ℝ => thetaFwd b (t, p.2))
        (dThetaFwd11 b p, dThetaFwd12 b p) p.1 := by
      have h1 : HasDerivAt (fun t : ℝ => (thetaFwd b (t, p.2)).1) (dThetaFwd11 b p) p.1 := by
        rw [← h11]
        exact hasDerivAt_pderivX ((ContinuousLinearMap.fst ℝ ℝ ℝ).differentiableAt.comp p (hd_th p))
      have h2 : HasDerivAt (fun t : ℝ => (thetaFwd b (t, p.2)).2) (dThetaFwd12 b p) p.1 := by
        rw [← h21]
        exact hasDerivAt_pderivX ((ContinuousLinearMap.snd ℝ ℝ ℝ).differentiableAt.comp p (hd_th p))
      exact h1.prodMk h2
    have hcomp : HasDerivAt (fun t : ℝ => g (thetaFwd b (t, p.2)))
        (dThetaFwd11 b p * pderivX g (thetaFwd b p) + dThetaFwd12 b p * pderivY g (thetaFwd b p)) p.1 :=
      (hfg.comp_hasDerivAt p.1 hpair).congr_deriv (by simp [smul_eq_mul]; ring)
    exact (hasDerivAt_pderivX (hd_g.comp p (hd_th p))).unique hcomp
  · have hpair : HasDerivAt (fun t : ℝ => thetaFwd b (p.1, t))
        (dThetaFwd12 b p, dThetaFwd22 b p) p.2 := by
      have h1 : HasDerivAt (fun t : ℝ => (thetaFwd b (p.1, t)).1) (dThetaFwd12 b p) p.2 := by
        rw [← h12]
        exact hasDerivAt_pderivY ((ContinuousLinearMap.fst ℝ ℝ ℝ).differentiableAt.comp p (hd_th p))
      have h2 : HasDerivAt (fun t : ℝ => (thetaFwd b (p.1, t)).2) (dThetaFwd22 b p) p.2 := by
        rw [← h22]
        exact hasDerivAt_pderivY ((ContinuousLinearMap.snd ℝ ℝ ℝ).differentiableAt.comp p (hd_th p))
      exact h1.prodMk h2
    have hcomp : HasDerivAt (fun t : ℝ => g (thetaFwd b (p.1, t)))
        (dThetaFwd12 b p * pderivX g (thetaFwd b p) + dThetaFwd22 b p * pderivY g (thetaFwd b p)) p.2 :=
      (hfg.comp_hasDerivAt p.2 hpair).congr_deriv (by simp [smul_eq_mul]; ring)
    exact (hasDerivAt_pderivY (hd_g.comp p (hd_th p))).unique hcomp

lemma sum_killVec_orthog (c : Bool) (p : Pt2) :
    (∑ a : Fin 3, (killVecX c a p) ^ 2) = (1 + normSq2 p) ^ 2 / 4 ∧
    (∑ a : Fin 3, killVecX c a p * killVecY c a p) = 0 ∧
    (∑ a : Fin 3, (killVecY c a p) ^ 2) = (1 + normSq2 p) ^ 2 / 4 := by
  cases c <;>
    (simp only [Fin.sum_univ_three, Fin.isValue, killVecX, killVecY, normSq2, poleSign,
      ↓reduceIte, Bool.false_eq_true]
     refine ⟨?_, ?_, ?_⟩ <;> ring)

lemma killLH_comp_thetaPullbackCLM (b : ℝ) (hb : |b| < 1) (j : Fin 3) (r : ℕ) :
    (killLH j r).comp (thetaPullbackCLM b hb (r + 1)) =
      ∑ m : Fin 3,
        (mulSmoothCLM (thetaPullMatSmooth b j m) r).comp
          ((thetaPullbackCLM b hb r).comp (killLH m r)) := by
  apply clm_eq_of_smoothToSphereH_eq
  intro f
  simp only [_root_.sum_apply, ContinuousLinearMap.comp_apply, thetaPullbackCLM_smooth,
    killLH_smooth, mulSmoothCLM_smooth]
  change smoothToSphereH r _ = (∑ m : Fin 3, smoothToSphereHLM r _)
  rw [← map_sum]
  congr 1
  ext c p
  rw [SmoothSphereFn.sum_chart]
  change killVecX c j p * pderivX (fun q => f.chart c (thetaFwd b q)) p +
      killVecY c j p * pderivY (fun q => f.chart c (thetaFwd b q)) p = _
  obtain ⟨hX, hY⟩ := pderiv_comp_thetaFwd b (f.smooth c) p
  rw [hX, hY]
  let q := thetaFwd b p
  obtain ⟨hXX, hXY, hYY⟩ := sum_killVec_orthog c q
  have h1q : 1 + normSq2 q ≠ 0 := one_add_normSq2_ne_zero q
  have hkill_chart : ∀ m : Fin 3,
      (SmoothSphereFn.compStereoMap (thetaFwd b) (contDiff_thetaFwd b)
        (normSq2_thetaFwd_ne_zero b) (thetaFwd_stereoTransition2 b) (killL m f)).chart c p =
      killVecX c m q * pderivX (f.chart c) q + killVecY c m q * pderivY (f.chart c) q :=
    fun _ => rfl
  simp only [SmoothSphereFn.mul_chart, hkill_chart]
  change _ = ∑ m : Fin 3, thetaPullMatChart b j m c p *
    (killVecX c m q * pderivX (f.chart c) q + killVecY c m q * pderivY (f.chart c) q)
  unfold thetaPullMatChart
  dsimp only
  simp only [Fin.sum_univ_three] at hXX hXY hYY ⊢
  set fx := pderivX (f.chart c) q
  set fy := pderivY (f.chart c) q
  set vx := dThetaFwd11 b p * killVecX c j p + dThetaFwd12 b p * killVecY c j p
  set vy := dThetaFwd12 b p * killVecX c j p + dThetaFwd22 b p * killVecY c j p
  have hvx_eq : killVecX c j p * (dThetaFwd11 b p * fx + dThetaFwd12 b p * fy) +
      killVecY c j p * (dThetaFwd12 b p * fx + dThetaFwd22 b p * fy) =
      vx * fx + vy * fy := by dsimp [vx, vy]; ring
  rw [hvx_eq]
  have hsum :
      (4 / (1 + normSq2 q) ^ 2) * (killVecX c 0 q * vx + killVecY c 0 q * vy) *
          (killVecX c 0 q * fx + killVecY c 0 q * fy) +
        (4 / (1 + normSq2 q) ^ 2) * (killVecX c 1 q * vx + killVecY c 1 q * vy) *
          (killVecX c 1 q * fx + killVecY c 1 q * fy) +
        (4 / (1 + normSq2 q) ^ 2) * (killVecX c 2 q * vx + killVecY c 2 q * vy) *
          (killVecX c 2 q * fx + killVecY c 2 q * fy) =
      (4 / (1 + normSq2 q) ^ 2) *
        (vx * fx * ((killVecX c 0 q) ^ 2 + (killVecX c 1 q) ^ 2 + (killVecX c 2 q) ^ 2) +
         (vx * fy + vy * fx) *
           (killVecX c 0 q * killVecY c 0 q + killVecX c 1 q * killVecY c 1 q +
             killVecX c 2 q * killVecY c 2 q) +
         vy * fy * ((killVecY c 0 q) ^ 2 + (killVecY c 1 q) ^ 2 + (killVecY c 2 q) ^ 2)) := by
    ring
  rw [hsum, hXX, hXY, hYY]
  field_simp [h1q]; ring

lemma thetaPullbackCLM_comp_killLH_comp_thetaPushforwardCLM (b : ℝ) (hb : |b| < 1)
    (m : Fin 3) (r : ℕ) :
    (thetaPullbackCLM b hb r).comp ((killLH m r).comp (thetaPushforwardCLM b hb (r + 1))) =
      ∑ j : Fin 3, (mulSmoothCLM (thetaPushMatSmooth b m j) r).comp (killLH j r) := by
  apply clm_eq_of_smoothToSphereH_eq
  intro g
  let f : SmoothSphereFn :=
    SmoothSphereFn.compStereoMap (thetaInv b) (contDiff_thetaInv hb)
      (normSq2_thetaInv_ne_zero hb) (thetaInv_stereoTransition2 hb) g
  have hgf : SmoothSphereFn.compStereoMap (thetaFwd b) (contDiff_thetaFwd b)
      (normSq2_thetaFwd_ne_zero b) (thetaFwd_stereoTransition2 b) f = g := by
    ext c p; change g.chart c (thetaInv b (thetaFwd b p)) = g.chart c p
    rw [thetaInv_thetaFwd hb]
  simp only [_root_.sum_apply, ContinuousLinearMap.comp_apply, thetaPushforwardCLM_smooth,
    killLH_smooth, thetaPullbackCLM_smooth, mulSmoothCLM_smooth]
  change smoothToSphereH r _ = (∑ j : Fin 3, smoothToSphereHLM r _)
  rw [← map_sum]
  congr 1
  ext c p
  rw [SmoothSphereFn.sum_chart]
  have hg_chart : g.chart c = fun r_pt => f.chart c (thetaFwd b r_pt) := by
    rw [← hgf]; rfl
  obtain ⟨hX, hY⟩ := pderiv_comp_thetaFwd b (f.smooth c) p
  rw [← hg_chart] at hX hY
  let q := thetaFwd b p
  obtain ⟨hinvX, hinvY⟩ := dThetaFwdInv_apply_dThetaFwd b p
    (pderivX (f.chart c) q) (pderivY (f.chart c) q)
  rw [← hX, ← hY] at hinvX hinvY
  obtain ⟨hXX, hXY, hYY⟩ := sum_killVec_orthog c p
  have h1p : 1 + normSq2 p ≠ 0 := one_add_normSq2_ne_zero p
  change killVecX c m q * pderivX (f.chart c) q + killVecY c m q * pderivY (f.chart c) q = _
  rw [← hinvX, ← hinvY]
  have hkill_g : ∀ j : Fin 3,
      (killL j g).chart c p = killVecX c j p * pderivX (g.chart c) p +
        killVecY c j p * pderivY (g.chart c) p := fun _ => rfl
  simp only [SmoothSphereFn.mul_chart, hkill_g]
  change _ = ∑ j : Fin 3, thetaPushMatChart b m j c p *
    (killVecX c j p * pderivX (g.chart c) p + killVecY c j p * pderivY (g.chart c) p)
  unfold thetaPushMatChart
  dsimp only
  simp only [Fin.sum_univ_three] at hXX hXY hYY ⊢
  set gx := pderivX (g.chart c) p
  set gy := pderivY (g.chart c) p
  set wx := dThetaFwdInv11 b p * killVecX c m q + dThetaFwdInv12 b p * killVecY c m q
  set wy := dThetaFwdInv12 b p * killVecX c m q + dThetaFwdInv22 b p * killVecY c m q
  have hwx_eq :
      killVecX c m q * (dThetaFwdInv11 b p * gx + dThetaFwdInv12 b p * gy) +
        killVecY c m q * (dThetaFwdInv12 b p * gx + dThetaFwdInv22 b p * gy) =
      wx * gx + wy * gy := by dsimp [wx, wy]; ring
  rw [hwx_eq]
  have hsum :
      (4 / (1 + normSq2 p) ^ 2) * (killVecX c 0 p * wx + killVecY c 0 p * wy) *
          (killVecX c 0 p * gx + killVecY c 0 p * gy) +
        (4 / (1 + normSq2 p) ^ 2) * (killVecX c 1 p * wx + killVecY c 1 p * wy) *
          (killVecX c 1 p * gx + killVecY c 1 p * gy) +
        (4 / (1 + normSq2 p) ^ 2) * (killVecX c 2 p * wx + killVecY c 2 p * wy) *
          (killVecX c 2 p * gx + killVecY c 2 p * gy) =
      (4 / (1 + normSq2 p) ^ 2) *
        (wx * gx * ((killVecX c 0 p) ^ 2 + (killVecX c 1 p) ^ 2 + (killVecX c 2 p) ^ 2) +
         (wx * gy + wy * gx) *
           (killVecX c 0 p * killVecY c 0 p + killVecX c 1 p * killVecY c 1 p +
             killVecX c 2 p * killVecY c 2 p) +
         wy * gy * ((killVecY c 0 p) ^ 2 + (killVecY c 1 p) ^ 2 + (killVecY c 2 p) ^ 2)) := by
    ring
  rw [hsum, hXX, hXY, hYY]
  field_simp [h1p]; ring

/-- Exact conformal-uniformization factorization `g_ℋ(b, p) = Φ_b(p) · D Θ_b(p)ᵀ γ₀(Θ_b(p)) D Θ_b(p)`. -/
theorem unitKerrHorG_eq_conf_dTheta (b : ℝ) (p : Pt2) :
    let γq := 4 / (1 + normSq2 (thetaFwd b p)) ^ 2
    unitKerrHorG22 b p =
      thetaConfFactor b p * γq * ((dThetaFwd11 b p) ^ 2 + (dThetaFwd12 b p) ^ 2) ∧
    unitKerrHorG23 b p =
      thetaConfFactor b p * γq * (dThetaFwd12 b p * (dThetaFwd11 b p + dThetaFwd22 b p)) ∧
    unitKerrHorG33 b p =
      thetaConfFactor b p * γq * ((dThetaFwd12 b p) ^ 2 + (dThetaFwd22 b p) ^ 2) ∧
    unitKerrHorDet b p =
      (thetaConfFactor b p) ^ 2 * γq ^ 2 * (dThetaFwdDet b p) ^ 2 := by
  have h1 : 1 + normSq2 p ≠ 0 := one_add_normSq2_ne_zero p
  have h1q : 1 + normSq2 (thetaFwd b p) ≠ 0 := one_add_normSq2_ne_zero (thetaFwd b p)
  have hb2 : 1 + b ^ 2 ≠ 0 := by positivity
  have hw : unitKerrW b p ≠ 0 := ne_of_gt (unitKerrW_pos b p)
  have he : thetaExpFactor b (normSq2 p) ≠ 0 := ne_of_gt (thetaExpFactor_pos b _)
  dsimp only
  rw [show dThetaFwdDet b p =
      (thetaExpFactor b (normSq2 p)) ^ 2 * unitKerrW b p / (1 + b ^ 2) from det_dThetaFwd_eq b p]
  unfold thetaConfFactor unitKerrHorG22 unitKerrHorG23 unitKerrHorG33
    unitKerrHorA0 unitKerrHorB0 unitKerrHorDet
    dThetaFwd11 dThetaFwd12 dThetaFwd22 dThetaFwdCoeff
  generalize 1 + normSq2 (thetaFwd b p) = Q at h1q ⊢
  generalize thetaExpFactor b (normSq2 p) = E at he ⊢
  unfold unitKerrW at hw ⊢
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (apply eq_of_sub_eq_zero; field_simp [h1, h1q, hb2, hw, he]; unfold normSq2; ring)

/-! ### 4B. Algebraic Linearized Ricci Calculus (`linRicci4`) and Parametric `C^∞` Smoothness -/

/-- Joint `C^∞` (`smoothOrder = ⊤`) smoothness of `(p, z) ↦ pderiv4 μ (fun w => f (p, w)) z` on an
open set `W ⊆ Pt2 × Vec4` whenever `f` is `C^∞` on `W`. -/
lemma contDiffOn_uncurry_pderiv4 (μ : Fin 4) {W : Set (Pt2 × Vec4)} (hW : IsOpen W)
    {f : Pt2 × Vec4 → ℝ} (hf : ContDiffOn ℝ smoothOrder f W) :
    ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => pderiv4 μ (fun w => f (q.1, w)) q.2) W := by
  let dir : Pt2 × Vec4 := (((0 : ℝ), (0 : ℝ)), basisVec4 μ)
  have heq : EqOn (fun q : Pt2 × Vec4 => pderiv4 μ (fun w => f (q.1, w)) q.2)
      (⇑(ContinuousLinearMap.apply ℝ ℝ dir) ∘ fderiv ℝ f) W := by
    rintro ⟨p, z⟩ hpz
    have hd : DifferentiableAt ℝ f (p, z) :=
      (hf.contDiffAt (hW.mem_nhds hpz)).differentiableAt (by simp [smoothOrder])
    have hemb : HasFDerivAt (fun w : Vec4 => (p, w))
        ((0 : Vec4 →L[ℝ] Pt2).prod (ContinuousLinearMap.id ℝ Vec4)) z :=
      (hasFDerivAt_const p z).prodMk (hasFDerivAt_id z)
    have hcomp : HasFDerivAt (fun w : Vec4 => f (p, w))
        ((fderiv ℝ f (p, z)).comp
          ((0 : Vec4 →L[ℝ] Pt2).prod (ContinuousLinearMap.id ℝ Vec4))) z :=
      hd.hasFDerivAt.comp z hemb
    change fderiv ℝ (fun w : Vec4 => f (p, w)) z (basisVec4 μ) = fderiv ℝ f (p, z) dir
    rw [hcomp.fderiv]
    rfl
  refine ContDiffOn.congr ?_ heq
  intro q hq
  have htop : smoothOrder = ((⊤ : ℕ∞) : WithTop ℕ∞) := rfl
  have hca : ContDiffAt ℝ (⊤ : ℕ∞) f q := by
    rw [htop] at hf; exact hf.contDiffAt (hW.mem_nhds hq)
  have hdf : ContDiffAt ℝ (⊤ : ℕ∞) (fderiv ℝ f) q := hca.fderiv_right (by simp)
  rw [htop]
  exact (((ContinuousLinearMap.apply ℝ ℝ dir).contDiff (n := (⊤ : ℕ∞))).contDiffAt.comp q hdf).contDiffWithinAt

/-- Covariant Christoffel bracket `∂_μ g_{ν ρ} + ∂_ν g_{μ ρ} - ∂_ρ g_{μ ν}` (linear in `g`). -/
def christoffelB4 (g : Sym2Field4) (x : Vec4) (ρ μ ν : Fin 4) : ℝ :=
  pderiv4 μ (fun z => g z ν ρ) x +
    pderiv4 ν (fun z => g z μ ρ) x -
    pderiv4 ρ (fun z => g z μ ν) x

lemma christoffel4_eq_sum_christoffelB4 (g : Sym2Field4) (x : Vec4) (σ μ ν : Fin 4) :
    christoffel4 g x σ μ ν =
      (1 / 2 : ℝ) * ∑ ρ : Fin 4, (g x)⁻¹ σ ρ * christoffelB4 g x ρ μ ν := rfl

/-- Linearized inverse metric `-(g₀⁻¹ g₁ g₀⁻¹)` at `x`. -/
def linInv4 (g₀ g₁ : Sym2Field4) (x : Vec4) : Matrix (Fin 4) (Fin 4) ℝ :=
  -((g₀ x)⁻¹ * g₁ x * (g₀ x)⁻¹)

/-- Algebraic linearized Christoffel symbol `d/dt|_{t=0} christoffel4 (g₀ + t • g₁) x σ μ ν`. -/
def linChristoffel4 (g₀ g₁ : Sym2Field4) (x : Vec4) (σ μ ν : Fin 4) : ℝ :=
  (1 / 2 : ℝ) * ∑ ρ : Fin 4,
    ((g₀ x)⁻¹ σ ρ * christoffelB4 g₁ x ρ μ ν +
     linInv4 g₀ g₁ x σ ρ * christoffelB4 g₀ x ρ μ ν)

/-- Algebraic linearized Riemann tensor `d/dt|_{t=0} riemann4 (g₀ + t • g₁) x σ ρ μ ν`. -/
def linRiemann4 (g₀ g₁ : Sym2Field4) (x : Vec4) (σ ρ μ ν : Fin 4) : ℝ :=
  pderiv4 μ (fun z => linChristoffel4 g₀ g₁ z σ ν ρ) x -
  pderiv4 ν (fun z => linChristoffel4 g₀ g₁ z σ μ ρ) x +
  ∑ lam : Fin 4,
    (linChristoffel4 g₀ g₁ x σ μ lam * christoffel4 g₀ x lam ν ρ +
     christoffel4 g₀ x σ μ lam * linChristoffel4 g₀ g₁ x lam ν ρ -
     linChristoffel4 g₀ g₁ x σ ν lam * christoffel4 g₀ x lam μ ρ -
     christoffel4 g₀ x σ ν lam * linChristoffel4 g₀ g₁ x lam μ ρ)

/-- Algebraic linearized Ricci tensor `d/dt|_{t=0} ricci4 (g₀ + t • g₁) x μ ν`. -/
def linRicci4 (g₀ g₁ : Sym2Field4) (x : Vec4) (μ ν : Fin 4) : ℝ :=
  ∑ σ : Fin 4, linRiemann4 g₀ g₁ x σ μ σ ν

lemma contDiffOn_uncurry_linRicci4 {W : Set (Pt2 × Vec4)} (hW : IsOpen W)
    {g₀ : Sym2Field4} {g₁ : Pt2 → Sym2Field4}
    (hg₀ : ∀ a b : Fin 4, ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => g₀ q.2 a b) W)
    (hdet₀ : ∀ q ∈ W, (g₀ q.2).det ≠ 0)
    (hg₁ : ∀ a b : Fin 4, ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => g₁ q.1 q.2 a b) W) :
    (∀ μ ν : Fin 4,
      ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => linRicci4 g₀ (g₁ q.1) q.2 μ ν) W) ∧
    (∀ α μ ν : Fin 4,
      ContDiffOn ℝ smoothOrder
        (fun q : Pt2 × Vec4 => pderiv4 α (fun w => linRicci4 g₀ (g₁ q.1) w μ ν) q.2) W) := by
  have hinv₀ : ∀ i j : Fin 4,
      ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => (g₀ q.2)⁻¹ i j) W := by
    intro i j
    have heq : (fun r : Pt2 × Vec4 => (g₀ r.2)⁻¹ i j) =
        fun r => ((g₀ r.2).det)⁻¹ * ((g₀ r.2).updateRow j (Pi.single i 1)).det := by
      ext r; simp [Matrix.inv_def, Matrix.adjugate_apply]
    rw [heq]
    have hdet_cd : ∀ M : Pt2 × Vec4 → Matrix (Fin 4) (Fin 4) ℝ,
        (∀ a b : Fin 4, ContDiffOn ℝ smoothOrder (fun r => M r a b) W) →
        ContDiffOn ℝ smoothOrder (fun r => (M r).det) W := by
      intro M hM
      have hdet_eq : (fun r => (M r).det) =
          fun r => ∑ σ : Equiv.Perm (Fin 4),
            (Equiv.Perm.sign σ : ℝ) * (M r (σ 0) 0 * M r (σ 1) 1 * M r (σ 2) 2 * M r (σ 3) 3) := by
        ext r; rw [Matrix.det_apply']
        refine Finset.sum_congr rfl fun σ _ => ?_
        simp [Fin.prod_univ_four, Int.cast_smul_eq_zsmul, zsmul_eq_mul]
      rw [hdet_eq]
      exact ContDiffOn.sum fun σ _ =>
        contDiffOn_const.mul ((((hM (σ 0) 0).mul (hM (σ 1) 1)).mul (hM (σ 2) 2)).mul (hM (σ 3) 3))
    have hd1 := hdet_cd (fun r => g₀ r.2) hg₀
    have hd2 : ContDiffOn ℝ smoothOrder
        (fun r : Pt2 × Vec4 => ((g₀ r.2).updateRow j (Pi.single i 1)).det) W := by
      refine hdet_cd _ fun a b => ?_
      by_cases ha : a = j
      · subst ha; simp only [Matrix.updateRow_self]; exact contDiffOn_const
      · simp only [Matrix.updateRow_ne ha]; exact hg₀ a b
    exact (hd1.inv hdet₀).mul hd2
  have hB₀ : ∀ ρ μ ν : Fin 4,
      ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => christoffelB4 g₀ q.2 ρ μ ν) W :=
    fun ρ μ ν =>
      ((contDiffOn_uncurry_pderiv4 μ hW (hg₀ ν ρ)).add
        (contDiffOn_uncurry_pderiv4 ν hW (hg₀ μ ρ))).sub
        (contDiffOn_uncurry_pderiv4 ρ hW (hg₀ μ ν))
  have hB₁ : ∀ ρ μ ν : Fin 4,
      ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => christoffelB4 (g₁ q.1) q.2 ρ μ ν) W :=
    fun ρ μ ν =>
      ((contDiffOn_uncurry_pderiv4 μ hW (hg₁ ν ρ)).add
        (contDiffOn_uncurry_pderiv4 ν hW (hg₁ μ ρ))).sub
        (contDiffOn_uncurry_pderiv4 ρ hW (hg₁ μ ν))
  have hGam₀ : ∀ σ μ ν : Fin 4,
      ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => christoffel4 g₀ q.2 σ μ ν) W :=
    fun σ μ ν =>
      contDiffOn_const.mul (ContDiffOn.sum fun ρ _ => (hinv₀ σ ρ).mul (hB₀ ρ μ ν))
  have hlinInv : ∀ σ ρ : Fin 4,
      ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => linInv4 g₀ (g₁ q.1) q.2 σ ρ) W := by
    intro σ ρ
    have hexp : (fun q : Pt2 × Vec4 => linInv4 g₀ (g₁ q.1) q.2 σ ρ) =
        fun q : Pt2 × Vec4 => -∑ k : Fin 4,
          (∑ i : Fin 4, (g₀ q.2)⁻¹ σ i * g₁ q.1 q.2 i k) * (g₀ q.2)⁻¹ k ρ := by
      ext q; simp [linInv4, Matrix.mul_apply]
    rw [hexp]
    exact (ContDiffOn.sum fun k _ =>
      (ContDiffOn.sum fun i _ => (hinv₀ σ i).mul (hg₁ i k)).mul (hinv₀ k ρ)).neg
  have hlinGam : ∀ σ μ ν : Fin 4,
      ContDiffOn ℝ smoothOrder
        (fun q : Pt2 × Vec4 => linChristoffel4 g₀ (g₁ q.1) q.2 σ μ ν) W :=
    fun σ μ ν =>
      contDiffOn_const.mul (ContDiffOn.sum fun ρ _ =>
        ((hinv₀ σ ρ).mul (hB₁ ρ μ ν)).add ((hlinInv σ ρ).mul (hB₀ ρ μ ν)))
  have hlinRic : ∀ μ ν : Fin 4,
      ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => linRicci4 g₀ (g₁ q.1) q.2 μ ν) W := by
    intro μ ν
    unfold linRicci4 linRiemann4
    exact ContDiffOn.sum fun σ _ =>
      ((contDiffOn_uncurry_pderiv4 σ hW (hlinGam σ ν μ)).sub
        (contDiffOn_uncurry_pderiv4 ν hW (hlinGam σ σ μ))).add
        (ContDiffOn.sum fun lam _ =>
          ((((hlinGam σ σ lam).mul (hGam₀ lam ν μ)).add
            ((hGam₀ σ σ lam).mul (hlinGam lam ν μ))).sub
            ((hlinGam σ ν lam).mul (hGam₀ lam σ μ))).sub
            ((hGam₀ σ ν lam).mul (hlinGam lam σ μ)))
  exact ⟨hlinRic, fun α μ ν => contDiffOn_uncurry_pderiv4 α hW (hlinRic μ ν)⟩

/-- **Principal-Symbol Collapse of `linRicci4`**: whenever `g₁` and all its first partial derivatives
vanish at `x`, all background Christoffel connection terms drop out of `linRicci4 g₀ g₁ x μ ν`. -/
theorem linRicci4_of_jet1_zero {g₀ g₁ : Sym2Field4} {x : Vec4}
    (hg₀ : ∀ a b : Fin 4, ContDiffAt ℝ 2 (fun z => g₀ z a b) x)
    (hdet₀ : IsUnit (g₀ x).det)
    (hg₁ : ∀ a b : Fin 4, ContDiffAt ℝ 2 (fun z => g₁ z a b) x)
    (hz0 : ∀ a b : Fin 4, g₁ x a b = 0)
    (hz1 : ∀ k a b : Fin 4, pderiv4 k (fun z => g₁ z a b) x = 0)
    (μ ν : Fin 4) :
    linRicci4 g₀ g₁ x μ ν =
      (1 / 2 : ℝ) * ∑ σ : Fin 4, ∑ ρ : Fin 4, (g₀ x)⁻¹ σ ρ *
        (pderiv4 σ (fun z => christoffelB4 g₁ z ρ ν μ) x -
         pderiv4 ν (fun z => christoffelB4 g₁ z ρ σ μ) x) := by
  have hd_g0 : ∀ a b : Fin 4, DifferentiableAt ℝ (fun z => g₀ z a b) x :=
    fun a b => (hg₀ a b).differentiableAt (by decide)
  have hd_g1 : ∀ a b : Fin 4, DifferentiableAt ℝ (fun z => g₁ z a b) x :=
    fun a b => (hg₁ a b).differentiableAt (by decide)
  have hd_inv0 : ∀ i j : Fin 4, DifferentiableAt ℝ (fun z => (g₀ z)⁻¹ i j) x :=
    fun i j => differentiableAt_matrix_inv_entry4 hd_g0 hdet₀ i j
  have hB1_zero : ∀ ρ a b : Fin 4, christoffelB4 g₁ x ρ a b = 0 := by
    intro ρ a b; unfold christoffelB4; simp [hz1]
  have hlinInv_zero : ∀ σ ρ : Fin 4, linInv4 g₀ g₁ x σ ρ = 0 := by
    intro σ ρ; simp [linInv4, Matrix.mul_apply, hz0]
  have hlinGam_zero : ∀ σ a b : Fin 4, linChristoffel4 g₀ g₁ x σ a b = 0 := by
    intro σ a b; unfold linChristoffel4; simp [hB1_zero, hlinInv_zero]
  have hd_pderiv : ∀ {f : Vec4 → ℝ}, ContDiffAt ℝ 2 f x → ∀ k : Fin 4,
      DifferentiableAt ℝ (pderiv4 k f) x := by
    intro f hf k
    have hdf : DifferentiableAt ℝ (fderiv ℝ f) x :=
      (hf.fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiableAt (by decide)
    exact (ContinuousLinearMap.apply ℝ ℝ (basisVec4 k)).differentiableAt.comp x hdf
  have hd_B0 : ∀ ρ a b : Fin 4, DifferentiableAt ℝ (fun z => christoffelB4 g₀ z ρ a b) x :=
    fun ρ a b =>
      ((hd_pderiv (hg₀ b ρ) a).fun_add (hd_pderiv (hg₀ a ρ) b)).fun_sub (hd_pderiv (hg₀ a b) ρ)
  have hd_B1 : ∀ ρ a b : Fin 4, DifferentiableAt ℝ (fun z => christoffelB4 g₁ z ρ a b) x :=
    fun ρ a b =>
      ((hd_pderiv (hg₁ b ρ) a).fun_add (hd_pderiv (hg₁ a ρ) b)).fun_sub (hd_pderiv (hg₁ a b) ρ)
  have hd_linInv : ∀ σ ρ : Fin 4,
      DifferentiableAt ℝ (fun z => linInv4 g₀ g₁ z σ ρ) x ∧
      ∀ c : Fin 4, pderiv4 c (fun z => linInv4 g₀ g₁ z σ ρ) x = 0 := by
    intro σ ρ
    have hexp : (fun z => linInv4 g₀ g₁ z σ ρ) =
        fun z => -∑ k : Fin 4,
          (∑ i : Fin 4, (g₀ z)⁻¹ σ i * g₁ z i k) * (g₀ z)⁻¹ k ρ := by
      ext z; simp [linInv4, Matrix.mul_apply]
    rw [hexp]
    have hinner : ∀ k : Fin 4,
        DifferentiableAt ℝ (fun z => ∑ i : Fin 4, (g₀ z)⁻¹ σ i * g₁ z i k) x :=
      fun k => DifferentiableAt.fun_sum fun i _ => (hd_inv0 σ i).fun_mul (hd_g1 i k)
    refine ⟨(DifferentiableAt.fun_sum fun k _ => (hinner k).fun_mul (hd_inv0 k ρ)).fun_neg,
      fun c => ?_⟩
    rw [pderiv4_neg c, pderiv4_sum Finset.univ (fun k _ => (hinner k).fun_mul (hd_inv0 k ρ)) c,
      neg_eq_zero]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [pderiv4_mul (hinner k) (hd_inv0 k ρ) c,
        pderiv4_sum Finset.univ (fun i _ => (hd_inv0 σ i).fun_mul (hd_g1 i k)) c]
    have h0_in : (∑ i : Fin 4, (g₀ x)⁻¹ σ i * g₁ x i k) = 0 :=
      Finset.sum_eq_zero fun i _ => by simp [hz0]
    have hp_in : (∑ i : Fin 4, pderiv4 c (fun z => (g₀ z)⁻¹ σ i * g₁ z i k) x) = 0 :=
      Finset.sum_eq_zero fun i _ => by
        rw [pderiv4_mul (hd_inv0 σ i) (hd_g1 i k) c]; simp [hz0, hz1]
    rw [h0_in, hp_in]; ring
  have hp_linGam : ∀ c σ a b : Fin 4,
      pderiv4 c (fun z => linChristoffel4 g₀ g₁ z σ a b) x =
        (1 / 2 : ℝ) * ∑ ρ : Fin 4, (g₀ x)⁻¹ σ ρ * pderiv4 c (fun z => christoffelB4 g₁ z ρ a b) x := by
    intro c σ a b
    unfold linChristoffel4
    have hterm : ∀ ρ : Fin 4,
        DifferentiableAt ℝ
          (fun z => (g₀ z)⁻¹ σ ρ * christoffelB4 g₁ z ρ a b +
            linInv4 g₀ g₁ z σ ρ * christoffelB4 g₀ z ρ a b) x :=
      fun ρ => ((hd_inv0 σ ρ).fun_mul (hd_B1 ρ a b)).fun_add
        (((hd_linInv σ ρ).1).fun_mul (hd_B0 ρ a b))
    rw [pderiv4_const_mul (DifferentiableAt.fun_sum fun ρ _ => hterm ρ) (1 / 2 : ℝ) c,
        pderiv4_sum Finset.univ (fun ρ _ => hterm ρ) c]
    congr 1
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [pderiv4_add ((hd_inv0 σ ρ).fun_mul (hd_B1 ρ a b))
          (((hd_linInv σ ρ).1).fun_mul (hd_B0 ρ a b)) c,
        pderiv4_mul (hd_inv0 σ ρ) (hd_B1 ρ a b) c,
        pderiv4_mul ((hd_linInv σ ρ).1) (hd_B0 ρ a b) c,
        hB1_zero, hlinInv_zero, (hd_linInv σ ρ).2 c]
    ring
  unfold linRicci4 linRiemann4
  simp only [hlinGam_zero, zero_mul, mul_zero, add_zero, sub_zero, Finset.sum_const_zero,
    hp_linGam, Finset.mul_sum, ← Finset.sum_sub_distrib, mul_sub]

private lemma pderiv4_two_mul_of_jet1_zero {A B : Vec4 → ℝ} {x : Vec4}
    (hA : ContDiffAt ℝ 2 A x) (hB : ContDiffAt ℝ 2 B x)
    (hB0 : B x = 0) (hB1 : ∀ k : Fin 4, pderiv4 k B x = 0)
    (l m : Fin 4) :
    pderiv4 l (pderiv4 m (fun z => A z * B z)) x = A x * pderiv4 l (pderiv4 m B) x := by
  have hd1 : ∀ {f : Vec4 → ℝ}, ContDiffAt ℝ 2 f x → ∀ k : Fin 4,
      DifferentiableAt ℝ (pderiv4 k f) x := fun hf k =>
    (ContinuousLinearMap.apply ℝ ℝ (basisVec4 k)).differentiableAt.comp x
      ((hf.fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiableAt (by decide))
  have hev : pderiv4 m (fun z => A z * B z) =ᶠ[𝓝 x]
      fun z => pderiv4 m A z * B z + A z * pderiv4 m B z := by
    have hevA : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ A z :=
      (hA.eventually (by simp)).mono fun _ hz => hz.differentiableAt (by decide)
    have hevB : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ B z :=
      (hB.eventually (by simp)).mono fun _ hz => hz.differentiableAt (by decide)
    filter_upwards [hevA, hevB] with z hzA hzB using pderiv4_mul hzA hzB m
  rw [pderiv4_eq_of_eventuallyEq hev l,
      pderiv4_add ((hd1 hA m).fun_mul (hB.differentiableAt (by decide)))
        ((hA.differentiableAt (by decide)).fun_mul (hd1 hB m)) l,
      pderiv4_mul (hd1 hA m) (hB.differentiableAt (by decide)) l,
      pderiv4_mul (hA.differentiableAt (by decide)) (hd1 hB m) l,
      hB0, hB1 l, hB1 m]
  ring

/-- **Third-Derivative Principal-Symbol Collapse of `pderiv4 c (linRicci4 g₀ g₁)`**: whenever `g₁`
and all its partial derivatives of order `≤ 2` vanish at `x`, all background Christoffel connection
terms drop out of `pderiv4 c (fun z => linRicci4 g₀ g₁ z μ ν) x`. -/
theorem pderiv4_linRicci4_of_jet2_zero {g₀ g₁ : Sym2Field4} {x : Vec4}
    (hg₀ : ∀ a b : Fin 4, ContDiffAt ℝ 3 (fun z => g₀ z a b) x)
    (hdet₀ : IsUnit (g₀ x).det)
    (hg₁ : ∀ a b : Fin 4, ContDiffAt ℝ 3 (fun z => g₁ z a b) x)
    (hz0 : ∀ a b : Fin 4, g₁ x a b = 0)
    (hz1 : ∀ k a b : Fin 4, pderiv4 k (fun z => g₁ z a b) x = 0)
    (hz2 : ∀ l k a b : Fin 4, pderiv4 l (pderiv4 k (fun z => g₁ z a b)) x = 0)
    (c μ ν : Fin 4) :
    pderiv4 c (fun z => linRicci4 g₀ g₁ z μ ν) x =
      (1 / 2 : ℝ) * ∑ σ : Fin 4, ∑ ρ : Fin 4, (g₀ x)⁻¹ σ ρ *
        (pderiv4 c (pderiv4 σ (fun z => christoffelB4 g₁ z ρ ν μ)) x -
         pderiv4 c (pderiv4 ν (fun z => christoffelB4 g₁ z ρ σ μ)) x) := by
  have h2_le_3 : (2 : WithTop ℕ∞) ≤ 3 := by norm_num
  have hcd2_g0 : ∀ a b : Fin 4, ContDiffAt ℝ 2 (fun z => g₀ z a b) x :=
    fun a b => (hg₀ a b).of_le h2_le_3
  have hcd2_g1 : ∀ a b : Fin 4, ContDiffAt ℝ 2 (fun z => g₁ z a b) x :=
    fun a b => (hg₁ a b).of_le h2_le_3
  have hcd2_inv0 : ∀ i j : Fin 4, ContDiffAt ℝ 2 (fun z => (g₀ z)⁻¹ i j) x :=
    fun i j => contDiffAt_matrix_inv_entry4 hcd2_g0 (isUnit_iff_ne_zero.mp hdet₀) i j
  have hcd_p2 : ∀ {f : Vec4 → ℝ}, ContDiffAt ℝ 3 f x → ∀ k : Fin 4,
      ContDiffAt ℝ 2 (pderiv4 k f) x := fun hf k =>
    ((ContinuousLinearMap.apply ℝ ℝ (basisVec4 k)).contDiff (n := (2 : ℕ))).contDiffAt.comp x
      (hf.fderiv_right (m := (2 : ℕ)) (by norm_num))
  have hd_p1 : ∀ {f : Vec4 → ℝ}, ContDiffAt ℝ 2 f x → ∀ k : Fin 4,
      DifferentiableAt ℝ (pderiv4 k f) x := fun hf k =>
    (ContinuousLinearMap.apply ℝ ℝ (basisVec4 k)).differentiableAt.comp x
      ((hf.fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiableAt (by decide))
  have hcd2_B0 : ∀ ρ a b : Fin 4, ContDiffAt ℝ 2 (fun z => christoffelB4 g₀ z ρ a b) x :=
    fun ρ a b =>
      ((hcd_p2 (hg₀ b ρ) a).add (hcd_p2 (hg₀ a ρ) b)).sub (hcd_p2 (hg₀ a b) ρ)
  have hcd2_B1 : ∀ ρ a b : Fin 4, ContDiffAt ℝ 2 (fun z => christoffelB4 g₁ z ρ a b) x :=
    fun ρ a b =>
      ((hcd_p2 (hg₁ b ρ) a).add (hcd_p2 (hg₁ a ρ) b)).sub (hcd_p2 (hg₁ a b) ρ)
  have hB1_z0 : ∀ ρ a b : Fin 4, christoffelB4 g₁ x ρ a b = 0 := by
    intro ρ a b; unfold christoffelB4; simp [hz1]
  have hB1_z1 : ∀ k ρ a b : Fin 4, pderiv4 k (fun z => christoffelB4 g₁ z ρ a b) x = 0 := by
    intro k ρ a b
    unfold christoffelB4
    have hd_ba := (hcd_p2 (hg₁ b ρ) a).differentiableAt (by decide)
    have hd_ab := (hcd_p2 (hg₁ a ρ) b).differentiableAt (by decide)
    have hd_r  := (hcd_p2 (hg₁ a b) ρ).differentiableAt (by decide)
    rw [pderiv4_sub (hd_ba.fun_add hd_ab) hd_r k, pderiv4_add hd_ba hd_ab k]
    simp [hz2]
  have hcd2_Gam0 : ∀ σ a b : Fin 4, ContDiffAt ℝ 2 (fun z => christoffel4 g₀ z σ a b) x :=
    fun σ a b =>
      contDiffAt_const.mul (ContDiffAt.sum fun ρ _ => (hcd2_inv0 σ ρ).mul (hcd2_B0 ρ a b))
  have hcd2_linInv : ∀ σ ρ : Fin 4, ContDiffAt ℝ 2 (fun z => linInv4 g₀ g₁ z σ ρ) x := by
    intro σ ρ
    have hexp : (fun z => linInv4 g₀ g₁ z σ ρ) =
        fun z => -∑ k : Fin 4, (∑ i : Fin 4, (g₀ z)⁻¹ σ i * g₁ z i k) * (g₀ z)⁻¹ k ρ := by
      ext z; simp [linInv4, Matrix.mul_apply]
    rw [hexp]
    exact (ContDiffAt.sum fun k _ =>
      (ContDiffAt.sum fun i _ => (hcd2_inv0 σ i).mul (hcd2_g1 i k)).mul (hcd2_inv0 k ρ)).neg
  have hlinInv_z0 : ∀ σ ρ : Fin 4, linInv4 g₀ g₁ x σ ρ = 0 := by
    intro σ ρ; simp [linInv4, Matrix.mul_apply, hz0]
  have hlinInv_z1 : ∀ k σ ρ : Fin 4, pderiv4 k (fun z => linInv4 g₀ g₁ z σ ρ) x = 0 := by
    intro k σ ρ
    have hexp : (fun z => linInv4 g₀ g₁ z σ ρ) =
        fun z => -∑ j : Fin 4, ∑ i : Fin 4, ((g₀ z)⁻¹ σ i * (g₀ z)⁻¹ j ρ) * g₁ z i j := by
      ext z; simp [linInv4, Matrix.mul_apply, Finset.sum_mul]; congr 1
      ext j; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hexp, pderiv4_neg k,
      pderiv4_sum Finset.univ (fun j _ => DifferentiableAt.fun_sum fun i _ =>
        (((hcd2_inv0 σ i).mul (hcd2_inv0 j ρ)).differentiableAt (by decide)).fun_mul
          ((hcd2_g1 i j).differentiableAt (by decide))) k,
      neg_eq_zero]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [pderiv4_sum Finset.univ (fun i _ =>
      (((hcd2_inv0 σ i).mul (hcd2_inv0 j ρ)).differentiableAt (by decide)).fun_mul
        ((hcd2_g1 i j).differentiableAt (by decide))) k]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [pderiv4_mul (((hcd2_inv0 σ i).mul (hcd2_inv0 j ρ)).differentiableAt (by decide))
      ((hcd2_g1 i j).differentiableAt (by decide)) k]
    simp [hz0, hz1]
  have hlinInv_z2 : ∀ l k σ ρ : Fin 4,
      pderiv4 l (pderiv4 k (fun z => linInv4 g₀ g₁ z σ ρ)) x = 0 := by
    intro l k σ ρ
    have hexp : (fun z => linInv4 g₀ g₁ z σ ρ) =
        fun z => -∑ j : Fin 4, ∑ i : Fin 4, ((g₀ z)⁻¹ σ i * (g₀ z)⁻¹ j ρ) * g₁ z i j := by
      ext z; simp [linInv4, Matrix.mul_apply, Finset.sum_mul]; congr 1
      ext j; refine Finset.sum_congr rfl fun i _ => by ring
    have hev : pderiv4 k (fun z => linInv4 g₀ g₁ z σ ρ) =ᶠ[𝓝 x]
        fun z => -∑ j : Fin 4, ∑ i : Fin 4,
          pderiv4 k (fun w => ((g₀ w)⁻¹ σ i * (g₀ w)⁻¹ j ρ) * g₁ w i j) z := by
      have hterm_cd : ∀ i j : Fin 4,
          ContDiffAt ℝ 2 (fun w => ((g₀ w)⁻¹ σ i * (g₀ w)⁻¹ j ρ) * g₁ w i j) x :=
        fun i j => ((hcd2_inv0 σ i).mul (hcd2_inv0 j ρ)).mul (hcd2_g1 i j)
      have hev_all : ∀ i j : Fin 4, ∀ᶠ z in 𝓝 x,
          DifferentiableAt ℝ (fun w => ((g₀ w)⁻¹ σ i * (g₀ w)⁻¹ j ρ) * g₁ w i j) z :=
        fun i j => ((hterm_cd i j).eventually (by simp)).mono fun _ hz =>
          hz.differentiableAt (by decide)
      have hev_fin : ∀ᶠ z in 𝓝 x, ∀ i j : Fin 4,
          DifferentiableAt ℝ (fun w => ((g₀ w)⁻¹ σ i * (g₀ w)⁻¹ j ρ) * g₁ w i j) z := by
        rw [Filter.eventually_all]; intro i; rw [Filter.eventually_all]; exact hev_all i
      filter_upwards [hev_fin] with z hz
      rw [hexp, pderiv4_neg k,
          pderiv4_sum Finset.univ (fun j _ => DifferentiableAt.fun_sum fun i _ => hz i j) k]
      congr 1; refine Finset.sum_congr rfl fun j _ =>
        pderiv4_sum Finset.univ (fun i _ => hz i j) k
    rw [pderiv4_eq_of_eventuallyEq hev l, pderiv4_neg l, neg_eq_zero,
      pderiv4_sum Finset.univ (fun j _ => DifferentiableAt.fun_sum fun i _ =>
        hd_p1 (((hcd2_inv0 σ i).mul (hcd2_inv0 j ρ)).mul (hcd2_g1 i j)) k) l]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [pderiv4_sum Finset.univ (fun i _ =>
      hd_p1 (((hcd2_inv0 σ i).mul (hcd2_inv0 j ρ)).mul (hcd2_g1 i j)) k) l]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [pderiv4_two_mul_of_jet1_zero ((hcd2_inv0 σ i).mul (hcd2_inv0 j ρ)) (hcd2_g1 i j)
      (hz0 i j) (fun m => hz1 m i j) l k, hz2 l k i j, mul_zero]
  have hcd2_linGam : ∀ σ a b : Fin 4, ContDiffAt ℝ 2 (fun z => linChristoffel4 g₀ g₁ z σ a b) x :=
    fun σ a b =>
      contDiffAt_const.mul (ContDiffAt.sum fun ρ _ =>
        ((hcd2_inv0 σ ρ).mul (hcd2_B1 ρ a b)).add ((hcd2_linInv σ ρ).mul (hcd2_B0 ρ a b)))
  have hlinGam_z0 : ∀ σ a b : Fin 4, linChristoffel4 g₀ g₁ x σ a b = 0 := by
    intro σ a b; unfold linChristoffel4; simp [hB1_z0, hlinInv_z0]
  have hlinGam_z1 : ∀ k σ a b : Fin 4, pderiv4 k (fun z => linChristoffel4 g₀ g₁ z σ a b) x = 0 := by
    intro k σ a b
    unfold linChristoffel4
    have hterm : ∀ ρ : Fin 4, DifferentiableAt ℝ
        (fun z => (g₀ z)⁻¹ σ ρ * christoffelB4 g₁ z ρ a b +
          linInv4 g₀ g₁ z σ ρ * christoffelB4 g₀ z ρ a b) x := fun ρ =>
      (((hcd2_inv0 σ ρ).mul (hcd2_B1 ρ a b)).add ((hcd2_linInv σ ρ).mul (hcd2_B0 ρ a b))).differentiableAt (by decide)
    rw [pderiv4_const_mul (DifferentiableAt.fun_sum fun ρ _ => hterm ρ) (1 / 2 : ℝ) k,
        pderiv4_sum Finset.univ (fun ρ _ => hterm ρ) k]
    suffices h0 : (∑ ρ : Fin 4, pderiv4 k
        (fun z => (g₀ z)⁻¹ σ ρ * christoffelB4 g₁ z ρ a b +
          linInv4 g₀ g₁ z σ ρ * christoffelB4 g₀ z ρ a b) x) = 0 by rw [h0, mul_zero]
    refine Finset.sum_eq_zero fun ρ _ => ?_
    rw [pderiv4_add (((hcd2_inv0 σ ρ).mul (hcd2_B1 ρ a b)).differentiableAt (by decide))
          (((hcd2_linInv σ ρ).mul (hcd2_B0 ρ a b)).differentiableAt (by decide)) k,
        pderiv4_mul ((hcd2_inv0 σ ρ).differentiableAt (by decide))
          ((hcd2_B1 ρ a b).differentiableAt (by decide)) k,
        pderiv4_mul ((hcd2_linInv σ ρ).differentiableAt (by decide))
          ((hcd2_B0 ρ a b).differentiableAt (by decide)) k]
    simp [hB1_z0, hB1_z1, hlinInv_z0, hlinInv_z1]
  have hlinGam_p2 : ∀ l m σ a b : Fin 4,
      pderiv4 l (pderiv4 m (fun z => linChristoffel4 g₀ g₁ z σ a b)) x =
        (1 / 2 : ℝ) * ∑ ρ : Fin 4,
          (g₀ x)⁻¹ σ ρ * pderiv4 l (pderiv4 m (fun z => christoffelB4 g₁ z ρ a b)) x := by
    intro l m σ a b
    have hev : pderiv4 m (fun z => linChristoffel4 g₀ g₁ z σ a b) =ᶠ[𝓝 x]
        fun z => (1 / 2 : ℝ) * ∑ ρ : Fin 4,
          (pderiv4 m (fun w => (g₀ w)⁻¹ σ ρ * christoffelB4 g₁ w ρ a b) z +
           pderiv4 m (fun w => christoffelB4 g₀ w ρ a b * linInv4 g₀ g₁ w σ ρ) z) := by
      have ht1 : ∀ ρ : Fin 4, ContDiffAt ℝ 2 (fun w => (g₀ w)⁻¹ σ ρ * christoffelB4 g₁ w ρ a b) x :=
        fun ρ => (hcd2_inv0 σ ρ).mul (hcd2_B1 ρ a b)
      have ht2 : ∀ ρ : Fin 4, ContDiffAt ℝ 2 (fun w => christoffelB4 g₀ w ρ a b * linInv4 g₀ g₁ w σ ρ) x :=
        fun ρ => (hcd2_B0 ρ a b).mul (hcd2_linInv σ ρ)
      have hev1 : ∀ᶠ z in 𝓝 x, ∀ ρ : Fin 4,
          DifferentiableAt ℝ (fun w => (g₀ w)⁻¹ σ ρ * christoffelB4 g₁ w ρ a b) z := by
        rw [Filter.eventually_all]; exact fun ρ =>
          ((ht1 ρ).eventually (by simp)).mono fun _ hz => hz.differentiableAt (by decide)
      have hev2 : ∀ᶠ z in 𝓝 x, ∀ ρ : Fin 4,
          DifferentiableAt ℝ (fun w => christoffelB4 g₀ w ρ a b * linInv4 g₀ g₁ w σ ρ) z := by
        rw [Filter.eventually_all]; exact fun ρ =>
          ((ht2 ρ).eventually (by simp)).mono fun _ hz => hz.differentiableAt (by decide)
      filter_upwards [hev1, hev2] with z hz1' hz2'
      have hrew : (fun w => linChristoffel4 g₀ g₁ w σ a b) =
          fun w => (1 / 2 : ℝ) * ∑ ρ : Fin 4,
            ((g₀ w)⁻¹ σ ρ * christoffelB4 g₁ w ρ a b +
             christoffelB4 g₀ w ρ a b * linInv4 g₀ g₁ w σ ρ) := by
        ext w; unfold linChristoffel4; congr 1; refine Finset.sum_congr rfl fun ρ _ => by ring
      rw [hrew, pderiv4_const_mul (DifferentiableAt.fun_sum fun ρ _ => (hz1' ρ).fun_add (hz2' ρ)) (1 / 2 : ℝ) m,
          pderiv4_sum Finset.univ (fun ρ _ => (hz1' ρ).fun_add (hz2' ρ)) m]
      congr 1; refine Finset.sum_congr rfl fun ρ _ => pderiv4_add (hz1' ρ) (hz2' ρ) m
    rw [pderiv4_eq_of_eventuallyEq hev l,
        pderiv4_const_mul (DifferentiableAt.fun_sum fun ρ _ =>
          (hd_p1 ((hcd2_inv0 σ ρ).mul (hcd2_B1 ρ a b)) m).fun_add
            (hd_p1 ((hcd2_B0 ρ a b).mul (hcd2_linInv σ ρ)) m)) (1 / 2 : ℝ) l,
        pderiv4_sum Finset.univ (fun ρ _ =>
          (hd_p1 ((hcd2_inv0 σ ρ).mul (hcd2_B1 ρ a b)) m).fun_add
            (hd_p1 ((hcd2_B0 ρ a b).mul (hcd2_linInv σ ρ)) m)) l]
    congr 1; refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [pderiv4_add (hd_p1 ((hcd2_inv0 σ ρ).mul (hcd2_B1 ρ a b)) m)
          (hd_p1 ((hcd2_B0 ρ a b).mul (hcd2_linInv σ ρ)) m) l,
        pderiv4_two_mul_of_jet1_zero (hcd2_inv0 σ ρ) (hcd2_B1 ρ a b)
          (hB1_z0 ρ a b) (fun k => hB1_z1 k ρ a b) l m,
        pderiv4_two_mul_of_jet1_zero (hcd2_B0 ρ a b) (hcd2_linInv σ ρ)
          (hlinInv_z0 σ ρ) (fun k => hlinInv_z1 k σ ρ) l m,
        hlinInv_z2 l m σ ρ, mul_zero, add_zero]
  unfold linRicci4 linRiemann4
  have hd_quad : ∀ σ lam : Fin 4, DifferentiableAt ℝ
      (fun z => linChristoffel4 g₀ g₁ z σ σ lam * christoffel4 g₀ z lam ν μ +
        christoffel4 g₀ z σ σ lam * linChristoffel4 g₀ g₁ z lam ν μ -
        linChristoffel4 g₀ g₁ z σ ν lam * christoffel4 g₀ z lam σ μ -
        christoffel4 g₀ z σ ν lam * linChristoffel4 g₀ g₁ z lam σ μ) x := fun σ lam =>
    (((((hcd2_linGam σ σ lam).mul (hcd2_Gam0 lam ν μ)).add
      ((hcd2_Gam0 σ σ lam).mul (hcd2_linGam lam ν μ))).sub
      ((hcd2_linGam σ ν lam).mul (hcd2_Gam0 lam σ μ))).sub
      ((hcd2_Gam0 σ ν lam).mul (hcd2_linGam lam σ μ))).differentiableAt (by decide)
  have hquad_zero : ∀ σ lam : Fin 4,
      pderiv4 c (fun z => linChristoffel4 g₀ g₁ z σ σ lam * christoffel4 g₀ z lam ν μ +
        christoffel4 g₀ z σ σ lam * linChristoffel4 g₀ g₁ z lam ν μ -
        linChristoffel4 g₀ g₁ z σ ν lam * christoffel4 g₀ z lam σ μ -
        christoffel4 g₀ z σ ν lam * linChristoffel4 g₀ g₁ z lam σ μ) x = 0 := by
    intro σ lam
    have d1 := ((hcd2_linGam σ σ lam).mul (hcd2_Gam0 lam ν μ)).differentiableAt (by decide)
    have d2 := ((hcd2_Gam0 σ σ lam).mul (hcd2_linGam lam ν μ)).differentiableAt (by decide)
    have d3 := ((hcd2_linGam σ ν lam).mul (hcd2_Gam0 lam σ μ)).differentiableAt (by decide)
    have d4 := ((hcd2_Gam0 σ ν lam).mul (hcd2_linGam lam σ μ)).differentiableAt (by decide)
    rw [pderiv4_sub ((d1.fun_add d2).fun_sub d3) d4 c,
        pderiv4_sub (d1.fun_add d2) d3 c,
        pderiv4_add d1 d2 c,
        pderiv4_mul ((hcd2_linGam σ σ lam).differentiableAt (by decide))
          ((hcd2_Gam0 lam ν μ).differentiableAt (by decide)) c,
        pderiv4_mul ((hcd2_Gam0 σ σ lam).differentiableAt (by decide))
          ((hcd2_linGam lam ν μ).differentiableAt (by decide)) c,
        pderiv4_mul ((hcd2_linGam σ ν lam).differentiableAt (by decide))
          ((hcd2_Gam0 lam σ μ).differentiableAt (by decide)) c,
        pderiv4_mul ((hcd2_Gam0 σ ν lam).differentiableAt (by decide))
          ((hcd2_linGam lam σ μ).differentiableAt (by decide)) c]
    simp [hlinGam_z0, hlinGam_z1]
  rw [pderiv4_sum Finset.univ (fun σ _ =>
      ((hd_p1 (hcd2_linGam σ ν μ) σ).fun_sub (hd_p1 (hcd2_linGam σ σ μ) ν)).fun_add
        (DifferentiableAt.fun_sum fun lam _ => hd_quad σ lam)) c]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [pderiv4_add ((hd_p1 (hcd2_linGam σ ν μ) σ).fun_sub (hd_p1 (hcd2_linGam σ σ μ) ν))
        (DifferentiableAt.fun_sum fun lam _ => hd_quad σ lam) c,
      pderiv4_sub (hd_p1 (hcd2_linGam σ ν μ) σ) (hd_p1 (hcd2_linGam σ σ μ) ν) c,
      pderiv4_sum Finset.univ (fun lam _ => hd_quad σ lam) c]
  simp only [hquad_zero, Finset.sum_const_zero, add_zero, hlinGam_p2,
    Finset.mul_sum, ← Finset.sum_sub_distrib, mul_sub]

/-! ### 4C-1. `SO(3)` Second-Order Chart Reduction, `C^∞` Unit-Mass Kerr Horizon Jet, and Taylor Monomials -/

lemma ofDiskSmooth_chart_eq (g : SmoothSphereFn) :
    SmoothSphereFn.ofDiskSmooth g.chart (fun c => (g.smooth c).contDiffOn)
      (fun p h1 _ => g.transition p (ne_of_gt (by linarith))) = g := by
  ext c p
  change psiStereo2 p * g.chart c p +
    (1 - psiStereo2 p) * (if normSq2 p = 0 then 0 else g.chart (!c) (stereoTransition2 p)) =
    g.chart c p
  by_cases hp : normSq2 p = 0
  · have hpsi : psiStereo2 p = 1 := psiStereo2_eq_one_of_le (by linarith)
    simp [hp, hpsi]
  · simp only [hp, ↓reduceIte, g.transition_bool c hp]
    ring

/-- General second-order global `SO(3)` differential operator
`∑_{j, l} A_{j, l} ∘ L_j ∘ L_l : SphereH (s + 2) →L[ℝ] SphereH s`. -/
def so3SecondOrderCLM (A : Fin 3 → Fin 3 → SmoothSphereFn) (s : ℕ) :
    SphereH (s + 2) →L[ℝ] SphereH s :=
  ∑ j : Fin 3, ∑ l : Fin 3,
    (mulSmoothCLM (A j l) s).comp ((killLH j s).comp (killLH l (s + 1)))

/-- Planar `dirs2` (`1, ∂_X, ∂_Y, ∂_X², ∂_X ∂_Y, ∂_Y²`) coefficients of `so3SecondOrderCLM A`. -/
def so3SecondOrderCoeff (A : Fin 3 → Fin 3 → SmoothSphereFn) (c : Bool) (i : Fin 6) (p : Pt2) : ℝ :=
  match i with
  | 0 => 0
  | 1 => ∑ j : Fin 3, ∑ l : Fin 3, (A j l).chart c p *
      (killVecX c j p * pderivX (killVecX c l) p + killVecY c j p * pderivY (killVecX c l) p)
  | 2 => ∑ j : Fin 3, ∑ l : Fin 3, (A j l).chart c p *
      (killVecX c j p * pderivX (killVecY c l) p + killVecY c j p * pderivY (killVecY c l) p)
  | 3 => ∑ j : Fin 3, ∑ l : Fin 3, (A j l).chart c p * (killVecX c j p * killVecX c l p)
  | 4 => ∑ j : Fin 3, ∑ l : Fin 3, (A j l).chart c p *
      (killVecX c j p * killVecY c l p + killVecY c j p * killVecX c l p)
  | 5 => ∑ j : Fin 3, ∑ l : Fin 3, (A j l).chart c p * (killVecY c j p * killVecY c l p)

lemma contDiff_so3SecondOrderCoeff (A : Fin 3 → Fin 3 → SmoothSphereFn) (c : Bool) (i : Fin 6) :
    ContDiff ℝ smoothOrder (so3SecondOrderCoeff A c i) := by
  fin_cases i
  · exact contDiff_const
  · exact ContDiff.sum fun j _ => ContDiff.sum fun l _ =>
      ((A j l).smooth c).mul
        (((contDiff_killVecX c j).mul (contDiff_smooth_pderivX (contDiff_killVecX c l))).add
         ((contDiff_killVecY c j).mul (contDiff_smooth_pderivY (contDiff_killVecX c l))))
  · exact ContDiff.sum fun j _ => ContDiff.sum fun l _ =>
      ((A j l).smooth c).mul
        (((contDiff_killVecX c j).mul (contDiff_smooth_pderivX (contDiff_killVecY c l))).add
         ((contDiff_killVecY c j).mul (contDiff_smooth_pderivY (contDiff_killVecY c l))))
  · exact ContDiff.sum fun j _ => ContDiff.sum fun l _ =>
      ((A j l).smooth c).mul ((contDiff_killVecX c j).mul (contDiff_killVecX c l))
  · exact ContDiff.sum fun j _ => ContDiff.sum fun l _ =>
      ((A j l).smooth c).mul
        (((contDiff_killVecX c j).mul (contDiff_killVecY c l)).add
         ((contDiff_killVecY c j).mul (contDiff_killVecX c l)))
  · exact ContDiff.sum fun j _ => ContDiff.sum fun l _ =>
      ((A j l).smooth c).mul ((contDiff_killVecY c j).mul (contDiff_killVecY c l))

/-- Exact representation of `so3SecondOrderCLM A s` as `extendChartDiffOpCLM 2 6 s` on `dirs2`. -/
theorem so3SecondOrderCLM_eq_extendChartDiffOpCLM (A : Fin 3 → Fin 3 → SmoothSphereFn) (s : ℕ) :
    so3SecondOrderCLM A s =
      extendChartDiffOpCLM 2 6 s (so3SecondOrderCoeff A)
        (fun c i => (contDiff_so3SecondOrderCoeff A c i).contDiffOn) dirs2 dirs2_length_le := by
  apply clm_eq_of_smoothToSphereH_eq
  intro f
  let g : SmoothSphereFn := ∑ j : Fin 3, ∑ l : Fin 3, A j l * killL j (killL l f)
  have hpoint : ∀ (c : Bool) (p : Pt2),
      (∑ i : Fin 6, so3SecondOrderCoeff A c i p * iterPDeriv (dirs2 i) (f.chart c) p) =
      g.chart c p := by
    intro c p
    have hsm : ContDiff ℝ smoothOrder (f.chart c) := f.smooth c
    have hd_f : Differentiable ℝ (f.chart c) := hsm.differentiable (by simp [smoothOrder])
    have hd_fx : Differentiable ℝ (pderivX (f.chart c)) :=
      (contDiff_smooth_pderivX hsm).differentiable (by simp [smoothOrder])
    have hd_fy : Differentiable ℝ (pderivY (f.chart c)) :=
      (contDiff_smooth_pderivY hsm).differentiable (by simp [smoothOrder])
    have hkx : ∀ m : Fin 3, Differentiable ℝ (killVecX c m) :=
      fun m => (contDiff_killVecX c m).differentiable (by simp [smoothOrder])
    have hky : ∀ m : Fin 3, Differentiable ℝ (killVecY c m) :=
      fun m => (contDiff_killVecY c m).differentiable (by simp [smoothOrder])
    have hcomm : pderivY (pderivX (f.chart c)) p = pderivX (pderivY (f.chart c)) p :=
      (pderivX_pderivY_comm hsm p).symm
    have hkl : ∀ j l : Fin 3,
        (killL j (killL l f)).chart c p =
          (killVecX c j p * pderivX (killVecX c l) p + killVecY c j p * pderivY (killVecX c l) p) *
            pderivX (f.chart c) p +
          (killVecX c j p * pderivX (killVecY c l) p + killVecY c j p * pderivY (killVecY c l) p) *
            pderivY (f.chart c) p +
          (killVecX c j p * killVecX c l p) * pderivX (pderivX (f.chart c)) p +
          (killVecX c j p * killVecY c l p + killVecY c j p * killVecX c l p) *
            pderivX (pderivY (f.chart c)) p +
          (killVecY c j p * killVecY c l p) * pderivY (pderivY (f.chart c)) p := by
      intro j l
      have hchart_l : (killL l f).chart c =
          fun q => killVecX c l q * pderivX (f.chart c) q + killVecY c l q * pderivY (f.chart c) q := rfl
      change killVecX c j p * pderivX ((killL l f).chart c) p +
        killVecY c j p * pderivY ((killL l f).chart c) p = _
      rw [hchart_l,
          pderivX_add ((hkx l p).fun_mul (hd_fx p)) ((hky l p).fun_mul (hd_fy p)),
          pderivX_mul (hkx l p) (hd_fx p), pderivX_mul (hky l p) (hd_fy p),
          pderivY_add ((hkx l p).fun_mul (hd_fx p)) ((hky l p).fun_mul (hd_fy p)),
          pderivY_mul (hkx l p) (hd_fx p), pderivY_mul (hky l p) (hd_fy p),
          hcomm]
      ring
    dsimp only [g]
    rw [SmoothSphereFn.sum_chart]
    simp_rw [SmoothSphereFn.sum_chart, SmoothSphereFn.mul_chart, hkl]
    simp only [Fin.sum_univ_six, Fin.isValue, so3SecondOrderCoeff, dirs2, iterPDeriv, pderivDir,
      ↓reduceIte, Bool.false_eq_true, zero_mul, zero_add, Finset.sum_mul]
    simp only [Fin.sum_univ_three]
    ring
  have htrans : ∀ p : Pt2, (1 / 4 : ℝ) < normSq2 p → normSq2 p < 4 →
      (∑ i : Fin 6, so3SecondOrderCoeff A false i (stereoTransition2 p) *
        iterPDeriv (dirs2 i) (f.chart false) (stereoTransition2 p)) =
      (∑ i : Fin 6, so3SecondOrderCoeff A true i p *
        iterPDeriv (dirs2 i) (f.chart true) p) := by
    intro p h1 _
    rw [hpoint false (stereoTransition2 p), hpoint true p]
    exact g.transition p (ne_of_gt (by linarith))
  have hrhs := extendChartDiffOpCLM_smooth_eq_ofDiskSmooth 2 6 s (so3SecondOrderCoeff A)
    (fun c i => (contDiff_so3SecondOrderCoeff A c i).contDiffOn) dirs2 dirs2_length_le f htrans
  dsimp only at hrhs
  have hof : SmoothSphereFn.ofDiskSmooth
      (fun c p => ∑ i : Fin 6, so3SecondOrderCoeff A c i p * iterPDeriv (dirs2 i) (f.chart c) p)
      (fun c => ContDiffOn.sum fun i _ =>
        (contDiff_so3SecondOrderCoeff A c i).contDiffOn.mul
          (contDiff_smooth_iterPDeriv (dirs2 i) (f.smooth c)).contDiffOn)
      htrans = g := by
    have hfun : (fun c p => ∑ i : Fin 6, so3SecondOrderCoeff A c i p *
        iterPDeriv (dirs2 i) (f.chart c) p) = g.chart := by
      ext c p; exact hpoint c p
    convert ofDiskSmooth_chart_eq g using 1
    ext c p
    change psiStereo2 p * _ + (1 - psiStereo2 p) * _ = psiStereo2 p * _ + (1 - psiStereo2 p) * _
    rw [hfun]
  rw [hrhs, hof]
  unfold so3SecondOrderCLM
  change _ = smoothToSphereHLM s g
  dsimp only [g]
  simp only [_root_.sum_apply, map_sum, ContinuousLinearMap.comp_apply,
    killLH_smooth, mulSmoothCLM_smooth]
  rfl

/-- Conjugation of `L_m ∘ L_n` by `Θ_b` on `SphereH`:
`Ψ · Θ_b^* ∘ L_m ∘ L_n ∘ Θ_{b,*} - so3SecondOrderCLM (fun j l => Ψ * N_{b, m, j} * N_{b, n, l}) s`
is a compact operator `SphereH (s + 2) →L[ℝ] SphereH s`. -/
lemma isCompactOperator_thetaConj_kill2_sub (b : ℝ) (hb : |b| < 1)
    (Ψ : SmoothSphereFn) (m n : Fin 3) (s : ℕ) :
    IsCompactOperator
      ((mulSmoothCLM Ψ s).comp
        ((thetaPullbackCLM b hb s).comp
          ((killLH m s).comp ((killLH n (s + 1)).comp (thetaPushforwardCLM b hb (s + 2))))) -
       so3SecondOrderCLM
        (fun j l => Ψ * thetaPushMatSmooth b m j * thetaPushMatSmooth b n l) s) := by
  have hpush_pull : ∀ r : ℕ,
      (thetaPushforwardCLM b hb r).comp (thetaPullbackCLM b hb r) =
      ContinuousLinearMap.id ℝ (SphereH r) := fun r => by
    ext u; exact (thetaPullbackSphereEquiv b hb r).symm_apply_apply u
  have hcomm_mul : ∀ (j : Fin 3) (a : SmoothSphereFn),
      (killLH j s).comp (mulSmoothCLM a (s + 1)) - (mulSmoothCLM a s).comp (killLH j s) =
      (mulSmoothCLM (killL j a) s).comp (sphereIncl (s + 1) s (by omega)) := by
    intro j a
    apply clm_eq_of_smoothToSphereH_eq
    intro g
    simp only [_root_.sub_apply, ContinuousLinearMap.comp_apply, mulSmoothCLM_smooth,
      killLH_smooth, sphereIncl_smooth, ← smoothToSphereH_sub, killL_mul]
    congr 1; ext c p; simp [SmoothSphereFn.sub_chart, SmoothSphereFn.add_chart]
  have heq :
      (mulSmoothCLM Ψ s).comp
        ((thetaPullbackCLM b hb s).comp
          ((killLH m s).comp ((killLH n (s + 1)).comp (thetaPushforwardCLM b hb (s + 2))))) -
      so3SecondOrderCLM
        (fun j l => Ψ * thetaPushMatSmooth b m j * thetaPushMatSmooth b n l) s =
      ∑ j : Fin 3, ∑ l : Fin 3,
        ((mulSmoothCLM (Ψ * thetaPushMatSmooth b m j) s).comp
          ((mulSmoothCLM (killL j (thetaPushMatSmooth b n l)) s).comp
            ((sphereIncl (s + 1) s (by omega)).comp (killLH l (s + 1))))) := by
    apply clm_eq_of_smoothToSphereH_eq
    intro f
    have h1 := congrFun (congrArg DFunLike.coe
      (thetaPullbackCLM_comp_killLH_comp_thetaPushforwardCLM b hb n (s + 1)))
      (smoothToSphereH (s + 2) f)
    have h2 : (killLH n (s + 1)) (thetaPushforwardCLM b hb (s + 2) (smoothToSphereH (s + 2) f)) =
        thetaPushforwardCLM b hb (s + 1)
          (thetaPullbackCLM b hb (s + 1)
            ((killLH n (s + 1)) (thetaPushforwardCLM b hb (s + 2) (smoothToSphereH (s + 2) f)))) := by
      have hid := congrFun (congrArg DFunLike.coe (hpush_pull (s + 1)))
        ((killLH n (s + 1)) (thetaPushforwardCLM b hb (s + 2) (smoothToSphereH (s + 2) f)))
      exact hid.symm
    simp only [_root_.sum_apply, ContinuousLinearMap.comp_apply] at h1
    simp only [_root_.sub_apply, ContinuousLinearMap.comp_apply]
    rw [h2, h1, map_sum, map_sum, map_sum, map_sum]
    have h3 : ∀ l : Fin 3,
        thetaPullbackCLM b hb s
          (killLH m s
            (thetaPushforwardCLM b hb (s + 1)
              (mulSmoothCLM (thetaPushMatSmooth b n l) (s + 1)
                (killLH l (s + 1) (smoothToSphereH (s + 2) f))))) =
        ∑ j : Fin 3,
          mulSmoothCLM (thetaPushMatSmooth b m j) s
            (killLH j s
              (mulSmoothCLM (thetaPushMatSmooth b n l) (s + 1)
                (killLH l (s + 1) (smoothToSphereH (s + 2) f)))) := by
      intro l
      have hh := congrFun (congrArg DFunLike.coe
        (thetaPullbackCLM_comp_killLH_comp_thetaPushforwardCLM b hb m s))
        (mulSmoothCLM (thetaPushMatSmooth b n l) (s + 1)
          (killLH l (s + 1) (smoothToSphereH (s + 2) f)))
      simpa only [_root_.sum_apply, ContinuousLinearMap.comp_apply] using hh
    simp_rw [h3, map_sum]
    rw [Finset.sum_comm]
    unfold so3SecondOrderCLM
    simp only [_root_.sum_apply, ContinuousLinearMap.comp_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    have hc := congrFun (congrArg DFunLike.coe (hcomm_mul j (thetaPushMatSmooth b n l)))
      (killLH l (s + 1) (smoothToSphereH (s + 2) f))
    simp only [_root_.sub_apply, ContinuousLinearMap.comp_apply] at hc
    have hmul_assoc : ∀ (a₁ a₂ : SmoothSphereFn) (u : SphereH s),
        mulSmoothCLM (a₁ * a₂) s u = mulSmoothCLM a₁ s (mulSmoothCLM a₂ s u) := fun a₁ a₂ u =>
      congrFun (congrArg DFunLike.coe (clm_eq_of_smoothToSphereH_eq
        (L₁ := mulSmoothCLM (a₁ * a₂) s)
        (L₂ := (mulSmoothCLM a₁ s).comp (mulSmoothCLM a₂ s)) fun g => by
          simp [mul_assoc])) u
    rw [hmul_assoc (Ψ * thetaPushMatSmooth b m j) (thetaPushMatSmooth b n l),
        hmul_assoc Ψ (thetaPushMatSmooth b m j), ← map_sub, ← map_sub, hc,
        ← hmul_assoc Ψ (thetaPushMatSmooth b m j)]
  rw [heq]
  refine isCompactOperator_clm_sum Finset.univ _ fun j _ =>
    isCompactOperator_clm_sum Finset.univ _ fun l _ => ?_
  have hcpt : IsCompactOperator ((sphereIncl (s + 1) s (by omega)).comp (killLH l (s + 1))) :=
    (isCompactOperator_sphereIncl (by omega : s < s + 1)).comp_clm (killLH l (s + 1))
  exact (hcpt.clm_comp _).clm_comp _

lemma sum_thetaPushMat_killVec (b : ℝ) (a : Fin 3) (c : Bool) (p : Pt2) :
    (∑ d : Fin 3, thetaPushMatChart b a d c p * killVecX c d p) =
      dThetaFwdInv11 b p * killVecX c a (thetaFwd b p) +
        dThetaFwdInv12 b p * killVecY c a (thetaFwd b p) ∧
    (∑ d : Fin 3, thetaPushMatChart b a d c p * killVecY c d p) =
      dThetaFwdInv12 b p * killVecX c a (thetaFwd b p) +
        dThetaFwdInv22 b p * killVecY c a (thetaFwd b p) := by
  obtain ⟨hXX, hXY, hYY⟩ := sum_killVec_orthog c p
  have h1p : 1 + normSq2 p ≠ 0 := one_add_normSq2_ne_zero p
  unfold thetaPushMatChart
  dsimp only
  simp only [Fin.sum_univ_three] at hXX hXY hYY ⊢
  set wx := dThetaFwdInv11 b p * killVecX c a (thetaFwd b p) +
    dThetaFwdInv12 b p * killVecY c a (thetaFwd b p)
  set wy := dThetaFwdInv12 b p * killVecX c a (thetaFwd b p) +
    dThetaFwdInv22 b p * killVecY c a (thetaFwd b p)
  constructor
  · have hsum :
        (4 / (1 + normSq2 p) ^ 2) * (killVecX c 0 p * wx + killVecY c 0 p * wy) * killVecX c 0 p +
          (4 / (1 + normSq2 p) ^ 2) * (killVecX c 1 p * wx + killVecY c 1 p * wy) * killVecX c 1 p +
          (4 / (1 + normSq2 p) ^ 2) * (killVecX c 2 p * wx + killVecY c 2 p * wy) * killVecX c 2 p =
        (4 / (1 + normSq2 p) ^ 2) *
          (wx * ((killVecX c 0 p) ^ 2 + (killVecX c 1 p) ^ 2 + (killVecX c 2 p) ^ 2) +
           wy * (killVecX c 0 p * killVecY c 0 p + killVecX c 1 p * killVecY c 1 p +
             killVecX c 2 p * killVecY c 2 p)) := by ring
    rw [hsum, hXX, hXY]; field_simp [h1p]; ring
  · have hsum :
        (4 / (1 + normSq2 p) ^ 2) * (killVecX c 0 p * wx + killVecY c 0 p * wy) * killVecY c 0 p +
          (4 / (1 + normSq2 p) ^ 2) * (killVecX c 1 p * wx + killVecY c 1 p * wy) * killVecY c 1 p +
          (4 / (1 + normSq2 p) ^ 2) * (killVecX c 2 p * wx + killVecY c 2 p * wy) * killVecY c 2 p =
        (4 / (1 + normSq2 p) ^ 2) *
          (wx * (killVecX c 0 p * killVecY c 0 p + killVecX c 1 p * killVecY c 1 p +
             killVecX c 2 p * killVecY c 2 p) +
           wy * ((killVecY c 0 p) ^ 2 + (killVecY c 1 p) ^ 2 + (killVecY c 2 p) ^ 2)) := by ring
    rw [hsum, hXY, hYY]; field_simp [h1p]; ring

/-- Unit-mass subextremal Kerr event-horizon slice data on `cylH4 0 2` (`v₃ = 1`, `M_f = 1`,
`a_f = unitKerrSpin b`). -/
theorem unitKerrSliceData (b : ℝ) (hb : |b| < 1) (c : Bool) :
    OutgoingNullSliceData4 0 2 1 (kerrSurfaceGravity 1 (unitKerrSpin b))
      kerrPositiveRadiusDomain4 (kerrIngoingPolarMetric4 c 1 (unitKerrSpin b))
      (horizonSlicePhi0 1 (unitKerrSpin b) 1) :=
  horizonOutgoingSliceData4 (by norm_num) zero_lt_one (le_of_lt (abs_unitKerrSpin_lt_one hb)) c

/-- Exact stationarity and chart-invariance of the induced Kerr horizon 2-sphere metric:
`collarG22, collarG23, collarG33` on `horizonSlicePhi0 1 (unitKerrSpin b) 1` coincide identically
with `unitKerrHorG22 b (u 2, u 3)`, `unitKerrHorG23 b (u 2, u 3)`, `unitKerrHorG33 b (u 2, u 3)`. -/
lemma unitKerrSlice_collarG_eq (b : ℝ) (hb : |b| ≤ 1) (c : Bool) (u : Vec4) :
    let g_K := kerrIngoingPolarMetric4 c 1 (unitKerrSpin b)
    let Φ₀ := horizonSlicePhi0 1 (unitKerrSpin b) 1
    collarG22 g_K Φ₀ u = unitKerrHorG22 b (u 2, u 3) ∧
    collarG23 g_K Φ₀ u = unitKerrHorG23 b (u 2, u 3) ∧
    collarG33 g_K Φ₀ u = unitKerrHorG33 b (u 2, u 3) := by
  intro g_K Φ₀
  have hp1_eq : (projH4 u) 1 = u 1 := projH4_one u
  have hp2_eq : (projH4 u) 2 = u 2 := projH4_two u
  have hp3_eq : (projH4 u) 3 = u 3 := projH4_three u
  obtain ⟨_, hv2p, hv3p⟩ := sliceTangentVec4_horizonSlicePhi0 1 (unitKerrSpin b) 1 (projH4 u)
  dsimp only at hv2p hv3p
  rw [hp1_eq] at hv2p hv3p
  let p : Pt2 := (u 2, u 3)
  let θ := kerrHorizonAngularVelocity 1 (unitKerrSpin b) * (u 1 - 1)
  change sliceTangentVec4 Φ₀ 2 (projH4 u) = mkVec4 0 0 (Real.cos θ) (Real.sin θ) at hv2p
  change sliceTangentVec4 Φ₀ 3 (projH4 u) = mkVec4 0 0 (-Real.sin θ) (Real.cos θ) at hv3p
  have hcs : (Real.cos θ) ^ 2 + (Real.sin θ) ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hrP : kerrOuterHorizonRadius 1 (unitKerrSpin b) = unitKerrRPlus b :=
    kerrOuterHorizonRadius_unit_eq hb
  have h1p : 1 + normSq2 p ≠ 0 := one_add_normSq2_ne_zero p
  have hb2 : 1 + b ^ 2 ≠ 0 := by positivity
  have hw : unitKerrW b p ≠ 0 := ne_of_gt (unitKerrW_pos b p)
  have hρ_rot : (Φ₀ (projH4 u) 2) ^ 2 + (Φ₀ (projH4 u) 3) ^ 2 = normSq2 p := by
    rw [horizonSlicePhi0_sq_sum, hp2_eq, hp3_eq]; rfl
  have hy_sq : (stereoY c (Φ₀ (projH4 u) 2) (Φ₀ (projH4 u) 3)) ^ 2 =
      ((1 - normSq2 p) / (1 + normSq2 p)) ^ 2 := by
    unfold stereoY
    rw [hρ_rot]
    cases c <;> (simp [poleSign]; try ring)
  have h1_add_y :
      (if c then 1 + stereoY c (Φ₀ (projH4 u) 2) (Φ₀ (projH4 u) 3)
       else 1 - stereoY c (Φ₀ (projH4 u) 2) (Φ₀ (projH4 u) 3)) = 2 / (1 + normSq2 p) := by
    unfold stereoY; rw [hρ_rot]
    cases c <;> (simp only [↓reduceIte, Bool.false_eq_true, poleSign]; field_simp [h1p]; ring)
  have hSig : kerrSigma (unitKerrSpin b) (unitKerrRPlus b)
      (stereoY c (Φ₀ (projH4 u) 2) (Φ₀ (projH4 u) 3)) =
      4 * unitKerrW b p / (1 + b ^ 2) ^ 2 := by
    unfold kerrSigma unitKerrRPlus unitKerrSpin unitKerrW
    rw [hy_sq]; field_simp [hb2]; ring
  have hDel : kerrDelta 1 (unitKerrSpin b) (unitKerrRPlus b) = 0 := by
    rw [← hrP]; exact kerrDelta_outerHorizonRadius (by
      unfold unitKerrSpin
      have hd : 0 < 1 + b ^ 2 := by positivity
      rw [abs_div, abs_of_pos hd, div_le_one hd, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      nlinarith [sq_nonneg (1 - |b|), sq_abs b])
  have hrotX : Φ₀ (projH4 u) 2 * Real.cos θ + Φ₀ (projH4 u) 3 * Real.sin θ = u 2 := by
    dsimp [Φ₀, horizonSlicePhi0]
    simp only [mkVec4_two, mkVec4_three, hp1_eq, hp2_eq, hp3_eq]
    change (u 2 * Real.cos θ - u 3 * Real.sin θ) * Real.cos θ +
      (u 2 * Real.sin θ + u 3 * Real.cos θ) * Real.sin θ = u 2
    linear_combination (u 2) * hcs
  have hrotY : -(Φ₀ (projH4 u) 2 * Real.sin θ) + Φ₀ (projH4 u) 3 * Real.cos θ = u 3 := by
    dsimp [Φ₀, horizonSlicePhi0]
    simp only [mkVec4_two, mkVec4_three, hp1_eq, hp2_eq, hp3_eq]
    change -((u 2 * Real.cos θ - u 3 * Real.sin θ) * Real.sin θ) +
      (u 2 * Real.sin θ + u 3 * Real.cos θ) * Real.cos θ = u 3
    linear_combination (u 3) * hcs
  have hQ : (if c then (kerrIngoingPolarData4 1 (unitKerrSpin b)).Qpos
        (Φ₀ (projH4 u) 1) (stereoY c (Φ₀ (projH4 u) 2) (Φ₀ (projH4 u) 3))
      else (kerrIngoingPolarData4 1 (unitKerrSpin b)).Qneg
        (Φ₀ (projH4 u) 1) (stereoY c (Φ₀ (projH4 u) 2) (Φ₀ (projH4 u) 3))) =
      -(1 + normSq2 p) ^ 3 * unitKerrHorB0 b p / 8 := by
    have hΦ1 : Φ₀ (projH4 u) 1 = unitKerrRPlus b := by
      dsimp [Φ₀, horizonSlicePhi0]; simp [hrP]
    have hfac :
        (if c then (kerrIngoingPolarData4 1 (unitKerrSpin b)).Qpos
            (unitKerrRPlus b) (stereoY c (Φ₀ (projH4 u) 2) (Φ₀ (projH4 u) 3))
          else (kerrIngoingPolarData4 1 (unitKerrSpin b)).Qneg
            (unitKerrRPlus b) (stereoY c (Φ₀ (projH4 u) 2) (Φ₀ (projH4 u) 3))) =
        -((if c then 1 + stereoY c (Φ₀ (projH4 u) 2) (Φ₀ (projH4 u) 3)
           else 1 - stereoY c (Φ₀ (projH4 u) 2) (Φ₀ (projH4 u) 3)) *
          (unitKerrSpin b) ^ 2 *
          (kerrSigma (unitKerrSpin b) (unitKerrRPlus b)
            (stereoY c (Φ₀ (projH4 u) 2) (Φ₀ (projH4 u) 3)) + 2 * 1 * unitKerrRPlus b)) /
          kerrSigma (unitKerrSpin b) (unitKerrRPlus b)
            (stereoY c (Φ₀ (projH4 u) 2) (Φ₀ (projH4 u) 3)) := by
      cases c <;> rfl
    rw [hΦ1, hfac, h1_add_y, hSig]
    unfold unitKerrHorB0 unitKerrSpin unitKerrRPlus
    unfold unitKerrW at hw ⊢
    apply eq_of_sub_eq_zero; field_simp [h1p, hb2, hw]; ring
  have hH33 : (kerrIngoingPolarData4 1 (unitKerrSpin b)).H33
      (Φ₀ (projH4 u) 1) (stereoY c (Φ₀ (projH4 u) 2) (Φ₀ (projH4 u) 3)) =
      (1 + normSq2 p) ^ 2 * unitKerrHorA0 b p / 4 := by
    have hΦ1 : Φ₀ (projH4 u) 1 = unitKerrRPlus b := by
      dsimp [Φ₀, horizonSlicePhi0]; simp [hrP]
    dsimp [kerrIngoingPolarData4]
    rw [hΦ1, hDel, hSig]
    unfold unitKerrHorA0 unitKerrRPlus unitKerrSpin
    apply eq_of_sub_eq_zero; field_simp [h1p, hb2, hw]; ring
  let z := Φ₀ (projH4 u)
  have hgK22 : g_K z 2 2 = unitKerrHorA0 b p - unitKerrHorB0 b p * (z 2) ^ 2 := by
    change stereoSym2OfPolarData4 c (kerrIngoingPolarData4 1 (unitKerrSpin b)) z 2 2 = _
    dsimp only [stereoSym2OfPolarData4]
    have hH23 : (kerrIngoingPolarData4 1 (unitKerrSpin b)).H23 (z 1) (stereoY c (z 2) (z 3)) = 0 := rfl
    simp only [Matrix.of_apply, Matrix.cons_val_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.tail_cons, hH23, mul_zero, add_zero]
    dsimp [z] at hρ_rot hQ hH33 ⊢
    rw [hρ_rot, hQ, hH33]
    apply eq_of_sub_eq_zero; field_simp [h1p]; ring
  have hgK23 : g_K z 2 3 = -unitKerrHorB0 b p * (z 2) * (z 3) := by
    change stereoSym2OfPolarData4 c (kerrIngoingPolarData4 1 (unitKerrSpin b)) z 2 3 = _
    dsimp only [stereoSym2OfPolarData4]
    have hH23 : (kerrIngoingPolarData4 1 (unitKerrSpin b)).H23 (z 1) (stereoY c (z 2) (z 3)) = 0 := rfl
    simp only [Matrix.of_apply, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, hH23, mul_zero, sub_zero]
    dsimp [z] at hρ_rot hQ ⊢
    rw [hρ_rot, hQ]
    apply eq_of_sub_eq_zero; field_simp [h1p]; ring
  have hgK32 : g_K z 3 2 = -unitKerrHorB0 b p * (z 2) * (z 3) := by
    change stereoSym2OfPolarData4 c (kerrIngoingPolarData4 1 (unitKerrSpin b)) z 3 2 = _
    dsimp only [stereoSym2OfPolarData4]
    have hH23 : (kerrIngoingPolarData4 1 (unitKerrSpin b)).H23 (z 1) (stereoY c (z 2) (z 3)) = 0 := rfl
    simp only [Matrix.of_apply, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, hH23, mul_zero, sub_zero]
    dsimp [z] at hρ_rot hQ ⊢
    rw [hρ_rot, hQ]
    apply eq_of_sub_eq_zero; field_simp [h1p]; ring
  have hgK33 : g_K z 3 3 = unitKerrHorA0 b p - unitKerrHorB0 b p * (z 3) ^ 2 := by
    change stereoSym2OfPolarData4 c (kerrIngoingPolarData4 1 (unitKerrSpin b)) z 3 3 = _
    dsimp only [stereoSym2OfPolarData4]
    have hH23 : (kerrIngoingPolarData4 1 (unitKerrSpin b)).H23 (z 1) (stereoY c (z 2) (z 3)) = 0 := rfl
    simp only [Matrix.of_apply, Matrix.cons_val_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.tail_cons, hH23, mul_zero, sub_zero]
    dsimp [z] at hρ_rot hQ hH33 ⊢
    rw [hρ_rot, hQ, hH33]
    apply eq_of_sub_eq_zero; field_simp [h1p]; ring
  unfold collarG22 collarG23 collarG33
  dsimp only
  rw [hv2p, hv3p]
  unfold slicePair4 bilinForm4
  rw [projH4_idem]
  dsimp only [z] at hgK22 hgK23 hgK32 hgK33
  simp only [Fin.sum_univ_four, Fin.isValue, mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three,
    zero_mul, mul_zero, zero_add, hgK22, hgK23, hgK32, hgK33]
  unfold unitKerrHorG22 unitKerrHorG23 unitKerrHorG33
  dsimp [z, p] at hrotX hrotY ⊢
  refine ⟨?_, ?_, ?_⟩
  · linear_combination unitKerrHorA0 b (u 2, u 3) * hcs -
      unitKerrHorB0 b (u 2, u 3) * (z 2 * Real.cos θ + z 3 * Real.sin θ + u 2) * hrotX
  · linear_combination -unitKerrHorB0 b (u 2, u 3) *
      ((-(z 2 * Real.sin θ) + z 3 * Real.cos θ) * hrotX + u 2 * hrotY)
  · linear_combination unitKerrHorA0 b (u 2, u 3) * hcs -
      unitKerrHorB0 b (u 2, u 3) * (-(z 2 * Real.sin θ) + z 3 * Real.cos θ + u 3) * hrotY

/-- `w1_init = 0, w2_init = 0` cubic collar jet on `cylH4 0 2` (whose `.toStage2` is independent of
`w1_init` and `C^∞` on `cylH4 0 2`). -/
def unitKerrZeroWJet (b : ℝ) (hb : |b| < 1) (c : Bool) : DoubleNullJetData4 :=
  doubleNullCubicCollarJet4 (r := 0) (unitKerrSliceData b hb c)
    (w1_init := fun _ => 0) contDiffOn_const (fun _ => 0)

lemma contDiffOn_smooth_of_forall_nat {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set Vec4} {f : Vec4 → E}
    (hf : ∀ m : ℕ, ContDiffOn ℝ ((m : ℕ∞) : WithTop ℕ∞) f U) :
    ContDiffOn ℝ smoothOrder f U :=
  contDiffOn_infty.mpr hf

lemma contDiffOn_unitKerrZeroWJet_toStage2 (b : ℝ) (hb : |b| < 1) (c : Bool) :
    let J₀ := (unitKerrZeroWJet b hb c).toStage2
    IsOpen (jetDoubleNullDomain4 0 2 J₀) ∧
    (∀ z ∈ cylH4 0 2, z 0 = 0 → z ∈ jetDoubleNullDomain4 0 2 J₀) ∧
    (∀ μ ν : Fin 4, ContDiffOn ℝ smoothOrder (fun z => jetDoubleNullMetric4 J₀ z μ ν) (cylH4 0 2)) ∧
    (∀ z ∈ jetDoubleNullDomain4 0 2 J₀, (jetDoubleNullMetric4 J₀ z).det ≠ 0) := by
  intro J₀
  have hJ_m : ∀ m : ℕ, JetDataContDiffOn4 (m + 4) 0 2 J₀ := fun m =>
    ((contDiffOn_doubleNullCubicCollar4 (r := m) (unitKerrSliceData b hb c)
      (w1_init := fun _ => 0) contDiffOn_const (w2_init := fun _ => 0) contDiffOn_const).2.1).toStage2
  have hΩ : ∀ w ∈ cylH4 0 2, 0 < J₀.Ω₀ w := fun _ _ => collarOmega0_pos _ _ _
  have hg_eq : ∀ w : Vec4,
      J₀.g22 w = unitKerrHorG22 b (w 2, w 3) ∧
      J₀.g23 w = unitKerrHorG23 b (w 2, w 3) ∧
      J₀.g33 w = unitKerrHorG33 b (w 2, w 3) := fun w =>
    unitKerrSlice_collarG_eq b (le_of_lt hb) c w
  refine ⟨isOpen_jetDoubleNullDomain4 (hJ_m 0), ?_, ?_, fun _ hdom => det_jetDoubleNullMetric4_ne_zero hΩ hdom⟩
  · intro z hz hz0
    obtain ⟨h22, h23, h33⟩ := hg_eq (projH4 z)
    refine ⟨hz, ?_, ?_⟩
    · simp only [jetGamma22, hz0, zero_mul, zero_pow (by decide : 2 ≠ 0),
        zero_pow (by decide : 3 ≠ 0), mul_zero, add_zero, h22]
      exact unitKerrHorG22_pos b _
    · simp only [jetGamma22, jetGamma23, jetGamma33, hz0, zero_mul,
        zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 3 ≠ 0), mul_zero, add_zero,
        h22, h23, h33, unitKerrHor_det_eq]
      exact unitKerrHorDet_pos b _
  · exact fun μ ν => contDiffOn_smooth_of_forall_nat fun m =>
      (contDiffOn_jetDoubleNullMetric4 (hJ_m m) μ ν).of_le (by norm_cast; omega)

/-- Stationary `w1` calibration `R_{01}(J_{zero}.toStage2)|_{u=0, v=1} / (2 κ_ℋ)` on `cylH4 0 2`. -/
def unitKerrStatW1Init (b : ℝ) (hb : |b| < 1) (c : Bool) (z : Vec4) : ℝ :=
  ricci4 (jetDoubleNullMetric4 (unitKerrZeroWJet b hb c).toStage2) (collarInitSlice4 1 z) 0 1 /
    (2 * unitKerrKappa b)

lemma contDiffOn_unitKerrStatW1Init (b : ℝ) (hb : |b| < 1) (c : Bool) :
    ContDiffOn ℝ smoothOrder (unitKerrStatW1Init b hb c) (cylH4 0 2) := by
  let J₀ := (unitKerrZeroWJet b hb c).toStage2
  have hJ_m : ∀ m : ℕ, JetDataContDiffOn4 (m + 4) 0 2 J₀ := fun m =>
    ((contDiffOn_doubleNullCubicCollar4 (r := m) (unitKerrSliceData b hb c)
      (w1_init := fun _ => 0) contDiffOn_const (w2_init := fun _ => 0) contDiffOn_const).2.1).toStage2
  have hg_eq : ∀ w : Vec4,
      J₀.g22 w = unitKerrHorG22 b (w 2, w 3) ∧
      J₀.g23 w = unitKerrHorG23 b (w 2, w 3) ∧
      J₀.g33 w = unitKerrHorG33 b (w 2, w 3) := fun w =>
    unitKerrSlice_collarG_eq b (le_of_lt hb) c w
  have hΩ : ∀ w ∈ cylH4 0 2, 0 < J₀.Ω₀ w := fun _ _ => collarOmega0_pos _ _ _
  have hg22 : ∀ w ∈ cylH4 0 2, 0 < J₀.g22 w := fun w _ => by
    rw [(hg_eq w).1]; exact unitKerrHorG22_pos b _
  have hdet0 : ∀ w ∈ cylH4 0 2, 0 < J₀.g22 w * J₀.g33 w - (J₀.g23 w) ^ 2 := fun w _ => by
    obtain ⟨h22, h23, h33⟩ := hg_eq w
    rw [h22, h23, h33, unitKerrHor_det_eq]; exact unitKerrHorDet_pos b _
  refine contDiffOn_smooth_of_forall_nat fun m => ?_
  have hric_m : ContDiffOn ℝ ((m : ℕ∞) : WithTop ℕ∞)
      (fun w => ricci4 (jetDoubleNullMetric4 J₀) (projH4 w) 0 1) (cylH4 0 2) :=
    contDiffOn_ricci4_jet_projH4 m ((hJ_m m).of_le (by omega)) hΩ hg22 hdet0 0 1
  have hcomp : ContDiffOn ℝ ((m : ℕ∞) : WithTop ℕ∞)
      (fun z => ricci4 (jetDoubleNullMetric4 J₀) (projH4 (collarInitSlice4 1 z)) 0 1) (cylH4 0 2) :=
    hric_m.comp (contDiff_collarInitSlice4 1).contDiffOn
      (mapsTo_collarInitSlice4 (by norm_num : (1 : ℝ) ∈ Ioo (0 : ℝ) 2))
  have hproj_init : ∀ z : Vec4, projH4 (collarInitSlice4 1 z) = collarInitSlice4 1 z := fun z =>
    projH4_eq_self (by simp [collarInitSlice4])
  simp_rw [hproj_init] at hcomp
  exact hcomp.div_const (2 * unitKerrKappa b)

/-- Stationary `C^∞` unit-mass subextremal Kerr event-horizon vacuum double-null jet on `cylH4 0 2`. -/
def unitKerrVacJet (b : ℝ) (hb : |b| < 1) (c : Bool) : DoubleNullJetData4 :=
  doubleNullCubicCollarJet4 (r := 0) (unitKerrSliceData b hb c)
    (w1_init := unitKerrStatW1Init b hb c)
    ((contDiffOn_unitKerrStatW1Init b hb c).of_le (WithTop.coe_le_coe.mpr le_top)) (fun _ => 0)

lemma unitKerrVacJet_forall_nat_cd (b : ℝ) (hb : |b| < 1) (c : Bool) (m : ℕ) :
    JetDataContDiffOn4 (m + 4) 0 2 (unitKerrVacJet b hb c) := by
  have hw1_m : ContDiffOn ℝ (((m + 11 : ℕ) : ℕ∞) : WithTop ℕ∞)
      (unitKerrStatW1Init b hb c) (cylH4 0 2) :=
    (contDiffOn_unitKerrStatW1Init b hb c).of_le (WithTop.coe_le_coe.mpr le_top)
  exact (contDiffOn_doubleNullCubicCollar4 (r := m) (unitKerrSliceData b hb c)
    hw1_m (w2_init := fun _ => 0) contDiffOn_const).2.1

/-- Linearized double-null jet metric `d/dt|_{t=0} jetDoubleNullMetric4 (J₀ + t • δJ)` on `Vec4`. -/
def linJetMetric4 (J₀ δJ : DoubleNullJetData4) (z : Vec4) : Matrix (Fin 4) (Fin 4) ℝ :=
  let p := projH4 z
  let u := z 0
  let e_w := Real.exp (u * J₀.w1 p + (1 / 2 : ℝ) * u ^ 2 * J₀.w2 p)
  let Ω := J₀.Ω₀ p * e_w
  let dΩ := δJ.Ω₀ p * e_w + Ω * (u * δJ.w1 p + (1 / 2 : ℝ) * u ^ 2 * δJ.w2 p)
  let dom := -4 * Ω * dΩ
  let b2 := jetBeta2 J₀ z
  let db2 := jetBeta2 δJ z
  let b3 := jetBeta3 J₀ z
  let db3 := jetBeta3 δJ z
  let g22 := jetGamma22 J₀ z
  let g23 := jetGamma23 J₀ z
  let g33 := jetGamma33 J₀ z
  let dg22 := δJ.g22 p + u * δJ.k22 p + (1 / 2 : ℝ) * u ^ 2 * δJ.h22 p +
    (1 / 12 : ℝ) * u ^ 3 * (δJ.tau3 p * J₀.g22 p + J₀.tau3 p * δJ.g22 p)
  let dg23 := δJ.g23 p + u * δJ.k23 p + (1 / 2 : ℝ) * u ^ 2 * δJ.h23 p +
    (1 / 12 : ℝ) * u ^ 3 * (δJ.tau3 p * J₀.g23 p + J₀.tau3 p * δJ.g23 p)
  let dg33 := δJ.g33 p + u * δJ.k33 p + (1 / 2 : ℝ) * u ^ 2 * δJ.h33 p +
    (1 / 12 : ℝ) * u ^ 3 * (δJ.tau3 p * J₀.g33 p + J₀.tau3 p * δJ.g33 p)
  let ds2 := -(dg22 * b2 + g22 * db2 + dg23 * b3 + g23 * db3)
  let ds3 := -(dg23 * b2 + g23 * db2 + dg33 * b3 + g33 * db3)
  let dg11 := dg22 * b2 ^ 2 + 2 * g22 * b2 * db2 +
    2 * dg23 * b2 * b3 + 2 * g23 * db2 * b3 + 2 * g23 * b2 * db3 +
    dg33 * b3 ^ 2 + 2 * g33 * b3 * db3
  !![0,   dom,  0,    0;
     dom, dg11, ds2,  ds3;
     0,   ds2,  dg22, dg23;
     0,   ds3,  dg23, dg33]

/-- Shifted planar monomial `c * (q.1 - p₀.1)^m * (q.2 - p₀.2)^n`. -/
def shiftedMon2D (c : ℝ) (m n : ℕ) (p₀ q : Pt2) : ℝ :=
  c * (q.1 - p₀.1) ^ m * (q.2 - p₀.2) ^ n

lemma pderivX_shiftedMon2D (c : ℝ) (m n : ℕ) (p₀ : Pt2) :
    pderivX (shiftedMon2D c m n p₀) =
      if m = 0 then fun _ => 0 else shiftedMon2D (c * m) (m - 1) n p₀ := by
  ext q
  have hdiff : DifferentiableAt ℝ (shiftedMon2D c m n p₀) q := by
    unfold shiftedMon2D
    exact ((differentiableAt_const c).mul ((differentiableAt_fst.sub_const p₀.1).pow m)).mul
      ((differentiableAt_snd.sub_const p₀.2).pow n)
  rcases m with _ | m
  · simp only [↓reduceIte]
    have hconst : (fun t : ℝ => shiftedMon2D c 0 n p₀ (t, q.2)) =
        fun _ => c * (q.2 - p₀.2) ^ n := by ext t; simp [shiftedMon2D]
    have hd := hasDerivAt_pderivX (x := q.1) (y := q.2) hdiff
    rw [hconst] at hd
    exact hd.unique (hasDerivAt_const q.1 _)
  · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hline : HasDerivAt (fun t : ℝ => shiftedMon2D c (m + 1) n p₀ (t, q.2))
        (shiftedMon2D (c * ↑(m + 1)) m n p₀ q) q.1 := by
      unfold shiftedMon2D
      have h1 : HasDerivAt (fun t : ℝ => (t - p₀.1) ^ (m + 1))
          ((↑(m + 1) : ℝ) * (q.1 - p₀.1) ^ m * 1) q.1 :=
        ((hasDerivAt_id' q.1).sub_const p₀.1).pow (m + 1)
      exact ((h1.const_mul c).mul_const ((q.2 - p₀.2) ^ n)).congr_deriv (by ring)
    exact (hasDerivAt_pderivX (x := q.1) (y := q.2) hdiff).unique hline

lemma pderivY_shiftedMon2D (c : ℝ) (m n : ℕ) (p₀ : Pt2) :
    pderivY (shiftedMon2D c m n p₀) =
      if n = 0 then fun _ => 0 else shiftedMon2D (c * n) m (n - 1) p₀ := by
  ext q
  have hdiff : DifferentiableAt ℝ (shiftedMon2D c m n p₀) q := by
    unfold shiftedMon2D
    exact ((differentiableAt_const c).mul ((differentiableAt_fst.sub_const p₀.1).pow m)).mul
      ((differentiableAt_snd.sub_const p₀.2).pow n)
  rcases n with _ | n
  · simp only [↓reduceIte]
    have hconst : (fun t : ℝ => shiftedMon2D c m 0 p₀ (q.1, t)) =
        fun _ => c * (q.1 - p₀.1) ^ m := by ext t; simp [shiftedMon2D]
    have hd := hasDerivAt_pderivY (x := q.1) (y := q.2) hdiff
    rw [hconst] at hd
    exact hd.unique (hasDerivAt_const q.2 _)
  · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hline : HasDerivAt (fun t : ℝ => shiftedMon2D c m (n + 1) p₀ (q.1, t))
        (shiftedMon2D (c * ↑(n + 1)) m n p₀ q) q.2 := by
      unfold shiftedMon2D
      have h1 : HasDerivAt (fun t : ℝ => (t - p₀.2) ^ (n + 1))
          ((↑(n + 1) : ℝ) * (q.2 - p₀.2) ^ n * 1) q.2 :=
        ((hasDerivAt_id' q.2).sub_const p₀.2).pow (n + 1)
      exact ((h1.const_mul (c * (q.1 - p₀.1) ^ m))).congr_deriv (by ring)
    exact (hasDerivAt_pderivY (x := q.1) (y := q.2) hdiff).unique hline

/-- Shifted planar Taylor basis polynomials of degree `≤ 2` dual to `dirs2` at `p₀`. -/
def taylorMon2 (i : Fin 6) (p₀ : Pt2) : Pt2 → ℝ :=
  match i with
  | 0 => shiftedMon2D 1 0 0 p₀
  | 1 => shiftedMon2D 1 1 0 p₀
  | 2 => shiftedMon2D 1 0 1 p₀
  | 3 => shiftedMon2D (1 / 2) 2 0 p₀
  | 4 => shiftedMon2D 1 1 1 p₀
  | 5 => shiftedMon2D (1 / 2) 0 2 p₀

/-- Shifted planar Taylor basis polynomials of degree `≤ 3` dual to `dirs3` at `p₀`. -/
def taylorMon3 (i : Fin 10) (p₀ : Pt2) : Pt2 → ℝ :=
  match i with
  | 0 => shiftedMon2D 1 0 0 p₀
  | 1 => shiftedMon2D 1 1 0 p₀
  | 2 => shiftedMon2D 1 0 1 p₀
  | 3 => shiftedMon2D (1 / 2) 2 0 p₀
  | 4 => shiftedMon2D 1 1 1 p₀
  | 5 => shiftedMon2D (1 / 2) 0 2 p₀
  | 6 => shiftedMon2D (1 / 6) 3 0 p₀
  | 7 => shiftedMon2D (1 / 2) 2 1 p₀
  | 8 => shiftedMon2D (1 / 2) 1 2 p₀
  | 9 => shiftedMon2D (1 / 6) 0 3 p₀

private lemma pderivX_const_fn (c : ℝ) : pderivX (fun _ : Pt2 => c) = fun _ => 0 := by
  ext q; exact pderivX_const c q

private lemma pderivY_const_fn (c : ℝ) : pderivY (fun _ : Pt2 => c) = fun _ => 0 := by
  ext q; exact pderivY_const c q

lemma iterPDeriv_taylorMon2 (i j : Fin 6) (p₀ : Pt2) :
    iterPDeriv (dirs2 j) (taylorMon2 i p₀) p₀ = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;>
    (simp only [taylorMon2, dirs2, iterPDeriv, pderivDir, ↓reduceIte, Bool.false_eq_true,
      pderivX_shiftedMon2D, pderivY_shiftedMon2D, pderivX_const_fn, pderivY_const_fn,
      Nat.reduceEqDiff, Nat.add_sub_cancel]
     simp [shiftedMon2D])

lemma iterPDeriv_taylorMon3 (i j : Fin 10) (p₀ : Pt2) :
    iterPDeriv (dirs3 j) (taylorMon3 i p₀) p₀ = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;>
    (simp [taylorMon3, dirs3, iterPDeriv, pderivDir, pderivX_shiftedMon2D, pderivY_shiftedMon2D,
      pderivX_const_fn, pderivY_const_fn, shiftedMon2D]; try norm_num)

/-! ### 4C-2a. Directional Derivative of `ricci4`, Pullback Covariance of `linRicci4`, and Planar/Killing Synthesis -/

/-- Componentwise addition of `DoubleNullJetData4`. -/
def addJetData4 (J₁ J₂ : DoubleNullJetData4) : DoubleNullJetData4 where
  Ω₀   z := J₁.Ω₀ z + J₂.Ω₀ z
  g22  z := J₁.g22 z + J₂.g22 z
  g23  z := J₁.g23 z + J₂.g23 z
  g33  z := J₁.g33 z + J₂.g33 z
  b12  z := J₁.b12 z + J₂.b12 z
  b13  z := J₁.b13 z + J₂.b13 z
  k22  z := J₁.k22 z + J₂.k22 z
  k23  z := J₁.k23 z + J₂.k23 z
  k33  z := J₁.k33 z + J₂.k33 z
  w1   z := J₁.w1 z + J₂.w1 z
  b22  z := J₁.b22 z + J₂.b22 z
  b23  z := J₁.b23 z + J₂.b23 z
  h22  z := J₁.h22 z + J₂.h22 z
  h23  z := J₁.h23 z + J₂.h23 z
  h33  z := J₁.h33 z + J₂.h33 z
  w2   z := J₁.w2 z + J₂.w2 z
  b32  z := J₁.b32 z + J₂.b32 z
  b33  z := J₁.b33 z + J₂.b33 z
  tau3 z := J₁.tau3 z + J₂.tau3 z

/-- Componentwise scalar multiplication of `DoubleNullJetData4`. -/
def smulJetData4 (c : ℝ) (J : DoubleNullJetData4) : DoubleNullJetData4 where
  Ω₀   z := c * J.Ω₀ z
  g22  z := c * J.g22 z
  g23  z := c * J.g23 z
  g33  z := c * J.g33 z
  b12  z := c * J.b12 z
  b13  z := c * J.b13 z
  k22  z := c * J.k22 z
  k23  z := c * J.k23 z
  k33  z := c * J.k33 z
  w1   z := c * J.w1 z
  b22  z := c * J.b22 z
  b23  z := c * J.b23 z
  h22  z := c * J.h22 z
  h23  z := c * J.h23 z
  h33  z := c * J.h33 z
  w2   z := c * J.w2 z
  b32  z := c * J.b32 z
  b33  z := c * J.b33 z
  tau3 z := c * J.tau3 z

lemma isSymm_linJetMetric4 (J₀ δJ : DoubleNullJetData4) (z : Vec4) :
    (linJetMetric4 J₀ δJ z).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma hasDerivAt_jetDoubleNullMetric4 (J₀ δJ : DoubleNullJetData4) (z : Vec4) (μ ν : Fin 4) :
    HasDerivAt (fun t : ℝ => jetDoubleNullMetric4 (addJetData4 J₀ (smulJetData4 t δJ)) z μ ν)
      (linJetMetric4 J₀ δJ z μ ν) 0 := by
  let p := projH4 z
  let u := z 0
  let w0 := u * J₀.w1 p + (1 / 2 : ℝ) * u ^ 2 * J₀.w2 p
  let dw := u * δJ.w1 p + (1 / 2 : ℝ) * u ^ 2 * δJ.w2 p
  have hexp : HasDerivAt (fun t : ℝ => Real.exp (w0 + id t * dw))
      (Real.exp w0 * dw) 0 := by
    have hlin : HasDerivAt (fun t : ℝ => w0 + id t * dw) dw 0 :=
      ((hasDerivAt_id (0 : ℝ)).mul_const dw).const_add w0 |>.congr_deriv (by ring)
    exact (hlin.exp).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
      |>.congr_deriv (by simp [w0, dw])
  have hΩ : HasDerivAt
      (fun t : ℝ => jetOmega4 (addJetData4 J₀ (smulJetData4 t δJ)) z)
      (δJ.Ω₀ p * Real.exp w0 + J₀.Ω₀ p * Real.exp w0 * dw) 0 := by
    have hfn : (fun t : ℝ => jetOmega4 (addJetData4 J₀ (smulJetData4 t δJ)) z) =
        fun t : ℝ => (J₀.Ω₀ p + id t * δJ.Ω₀ p) * Real.exp (w0 + id t * dw) := by
      ext t; dsimp [jetOmega4, addJetData4, smulJetData4, p, u, w0, dw, id]; ring_nf
    rw [hfn]
    have h1 : HasDerivAt (fun t : ℝ => J₀.Ω₀ p + id t * δJ.Ω₀ p) (δJ.Ω₀ p) 0 :=
      (((hasDerivAt_id (0 : ℝ)).mul_const (δJ.Ω₀ p)).const_add (J₀.Ω₀ p)).congr_deriv (by ring)
    exact (h1.mul hexp).congr_deriv (by simp [id]; ring)
  have hdom : HasDerivAt
      (fun t : ℝ => -2 * (jetOmega4 (addJetData4 J₀ (smulJetData4 t δJ)) z) ^ 2)
      (-4 * (J₀.Ω₀ p * Real.exp w0) *
        (δJ.Ω₀ p * Real.exp w0 + J₀.Ω₀ p * Real.exp w0 * dw)) 0 := by
    have h0 : jetOmega4 (addJetData4 J₀ (smulJetData4 0 δJ)) z = J₀.Ω₀ p * Real.exp w0 := by
      dsimp [jetOmega4, addJetData4, smulJetData4, p, u, w0]; ring_nf
    exact ((hΩ.pow 2).const_mul (-2 : ℝ)).congr_deriv (by rw [h0]; ring)
  have hb2 : HasDerivAt (fun t : ℝ => jetBeta2 (addJetData4 J₀ (smulJetData4 t δJ)) z)
      (jetBeta2 δJ z) 0 := by
    have hfn : (fun t : ℝ => jetBeta2 (addJetData4 J₀ (smulJetData4 t δJ)) z) =
        fun t : ℝ => jetBeta2 J₀ z + id t * jetBeta2 δJ z := by
      ext t; dsimp [jetBeta2, addJetData4, smulJetData4, id]; ring
    rw [hfn]
    exact (((hasDerivAt_id (0 : ℝ)).mul_const (jetBeta2 δJ z)).const_add _).congr_deriv (by ring)
  have hb3 : HasDerivAt (fun t : ℝ => jetBeta3 (addJetData4 J₀ (smulJetData4 t δJ)) z)
      (jetBeta3 δJ z) 0 := by
    have hfn : (fun t : ℝ => jetBeta3 (addJetData4 J₀ (smulJetData4 t δJ)) z) =
        fun t : ℝ => jetBeta3 J₀ z + id t * jetBeta3 δJ z := by
      ext t; dsimp [jetBeta3, addJetData4, smulJetData4, id]; ring
    rw [hfn]
    exact (((hasDerivAt_id (0 : ℝ)).mul_const (jetBeta3 δJ z)).const_add _).congr_deriv (by ring)
  let dg22 := δJ.g22 p + u * δJ.k22 p + (1 / 2 : ℝ) * u ^ 2 * δJ.h22 p +
    (1 / 12 : ℝ) * u ^ 3 * (δJ.tau3 p * J₀.g22 p + J₀.tau3 p * δJ.g22 p)
  let dg23 := δJ.g23 p + u * δJ.k23 p + (1 / 2 : ℝ) * u ^ 2 * δJ.h23 p +
    (1 / 12 : ℝ) * u ^ 3 * (δJ.tau3 p * J₀.g23 p + J₀.tau3 p * δJ.g23 p)
  let dg33 := δJ.g33 p + u * δJ.k33 p + (1 / 2 : ℝ) * u ^ 2 * δJ.h33 p +
    (1 / 12 : ℝ) * u ^ 3 * (δJ.tau3 p * J₀.g33 p + J₀.tau3 p * δJ.g33 p)
  have hg22 : HasDerivAt (fun t : ℝ => jetGamma22 (addJetData4 J₀ (smulJetData4 t δJ)) z) dg22 0 := by
    have hfn : (fun t : ℝ => jetGamma22 (addJetData4 J₀ (smulJetData4 t δJ)) z) =
        fun t : ℝ => jetGamma22 J₀ z + id t * dg22 +
          (id t) ^ 2 * ((1 / 12 : ℝ) * u ^ 3 * δJ.tau3 p * δJ.g22 p) := by
      ext t; dsimp [jetGamma22, addJetData4, smulJetData4, p, u, dg22, id]; ring
    rw [hfn]
    exact ((((hasDerivAt_id (0 : ℝ)).mul_const dg22).const_add (jetGamma22 J₀ z)).add
      (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const _)).congr_deriv (by simp [id])
  have hg23 : HasDerivAt (fun t : ℝ => jetGamma23 (addJetData4 J₀ (smulJetData4 t δJ)) z) dg23 0 := by
    have hfn : (fun t : ℝ => jetGamma23 (addJetData4 J₀ (smulJetData4 t δJ)) z) =
        fun t : ℝ => jetGamma23 J₀ z + id t * dg23 +
          (id t) ^ 2 * ((1 / 12 : ℝ) * u ^ 3 * δJ.tau3 p * δJ.g23 p) := by
      ext t; dsimp [jetGamma23, addJetData4, smulJetData4, p, u, dg23, id]; ring
    rw [hfn]
    exact ((((hasDerivAt_id (0 : ℝ)).mul_const dg23).const_add (jetGamma23 J₀ z)).add
      (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const _)).congr_deriv (by simp [id])
  have hg33 : HasDerivAt (fun t : ℝ => jetGamma33 (addJetData4 J₀ (smulJetData4 t δJ)) z) dg33 0 := by
    have hfn : (fun t : ℝ => jetGamma33 (addJetData4 J₀ (smulJetData4 t δJ)) z) =
        fun t : ℝ => jetGamma33 J₀ z + id t * dg33 +
          (id t) ^ 2 * ((1 / 12 : ℝ) * u ^ 3 * δJ.tau3 p * δJ.g33 p) := by
      ext t; dsimp [jetGamma33, addJetData4, smulJetData4, p, u, dg33, id]; ring
    rw [hfn]
    exact ((((hasDerivAt_id (0 : ℝ)).mul_const dg33).const_add (jetGamma23 J₀ z) |> fun _ =>
      (((hasDerivAt_id (0 : ℝ)).mul_const dg33).const_add (jetGamma33 J₀ z))).add
      (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const _)).congr_deriv (by simp [id])
  have hb2_0 : jetBeta2 (addJetData4 J₀ (smulJetData4 (0 : ℝ) δJ)) z = jetBeta2 J₀ z := by
    dsimp [jetBeta2, addJetData4, smulJetData4]; ring
  have hb3_0 : jetBeta3 (addJetData4 J₀ (smulJetData4 (0 : ℝ) δJ)) z = jetBeta3 J₀ z := by
    dsimp [jetBeta3, addJetData4, smulJetData4]; ring
  have hg22_0 : jetGamma22 (addJetData4 J₀ (smulJetData4 (0 : ℝ) δJ)) z = jetGamma22 J₀ z := by
    dsimp [jetGamma22, addJetData4, smulJetData4]; ring
  have hg23_0 : jetGamma23 (addJetData4 J₀ (smulJetData4 (0 : ℝ) δJ)) z = jetGamma23 J₀ z := by
    dsimp [jetGamma23, addJetData4, smulJetData4]; ring
  have hg33_0 : jetGamma33 (addJetData4 J₀ (smulJetData4 (0 : ℝ) δJ)) z = jetGamma33 J₀ z := by
    dsimp [jetGamma33, addJetData4, smulJetData4]; ring
  have hds2 : HasDerivAt
      (fun t : ℝ => -(jetGamma22 (addJetData4 J₀ (smulJetData4 t δJ)) z *
          jetBeta2 (addJetData4 J₀ (smulJetData4 t δJ)) z +
        jetGamma23 (addJetData4 J₀ (smulJetData4 t δJ)) z *
          jetBeta3 (addJetData4 J₀ (smulJetData4 t δJ)) z))
      (-(dg22 * jetBeta2 J₀ z + jetGamma22 J₀ z * jetBeta2 δJ z +
         dg23 * jetBeta3 J₀ z + jetGamma23 J₀ z * jetBeta3 δJ z)) 0 :=
    ((hg22.mul hb2).add (hg23.mul hb3)).neg.congr_deriv (by
      rw [hb2_0, hb3_0, hg22_0, hg23_0]; ring)
  have hds3 : HasDerivAt
      (fun t : ℝ => -(jetGamma23 (addJetData4 J₀ (smulJetData4 t δJ)) z *
          jetBeta2 (addJetData4 J₀ (smulJetData4 t δJ)) z +
        jetGamma33 (addJetData4 J₀ (smulJetData4 t δJ)) z *
          jetBeta3 (addJetData4 J₀ (smulJetData4 t δJ)) z))
      (-(dg23 * jetBeta2 J₀ z + jetGamma23 J₀ z * jetBeta2 δJ z +
         dg33 * jetBeta3 J₀ z + jetGamma33 J₀ z * jetBeta3 δJ z)) 0 :=
    ((hg23.mul hb2).add (hg33.mul hb3)).neg.congr_deriv (by
      rw [hb2_0, hb3_0, hg23_0, hg33_0]; ring)
  have hdg11 : HasDerivAt
      (fun t : ℝ => jetGamma22 (addJetData4 J₀ (smulJetData4 t δJ)) z *
          (jetBeta2 (addJetData4 J₀ (smulJetData4 t δJ)) z) ^ 2 +
        2 * jetGamma23 (addJetData4 J₀ (smulJetData4 t δJ)) z *
          jetBeta2 (addJetData4 J₀ (smulJetData4 t δJ)) z *
          jetBeta3 (addJetData4 J₀ (smulJetData4 t δJ)) z +
        jetGamma33 (addJetData4 J₀ (smulJetData4 t δJ)) z *
          (jetBeta3 (addJetData4 J₀ (smulJetData4 t δJ)) z) ^ 2)
      (dg22 * (jetBeta2 J₀ z) ^ 2 + 2 * jetGamma22 J₀ z * jetBeta2 J₀ z * jetBeta2 δJ z +
       2 * dg23 * jetBeta2 J₀ z * jetBeta3 J₀ z +
       2 * jetGamma23 J₀ z * jetBeta2 δJ z * jetBeta3 J₀ z +
       2 * jetGamma23 J₀ z * jetBeta2 J₀ z * jetBeta3 δJ z +
       dg33 * (jetBeta3 J₀ z) ^ 2 + 2 * jetGamma33 J₀ z * jetBeta3 J₀ z * jetBeta3 δJ z) 0 :=
    (((hg22.mul (hb2.pow 2)).add
      (((hg23.const_mul 2).mul hb2).mul hb3)).add
      (hg33.mul (hb3.pow 2))).congr_deriv (by
        simp only [Pi.pow_apply, Pi.mul_apply]
        rw [hb2_0, hb3_0, hg22_0, hg23_0, hg33_0]; ring)
  dsimp [p, u, w0, dw, dg22, dg23, dg33] at hdom hdg11 hds2 hds3 hg22 hg23 hg33
  fin_cases μ <;> fin_cases ν <;>
    simp only [jetDoubleNullMetric4, doubleNullMetric4, linJetMetric4,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  all_goals
    first
    | exact hasDerivAt_const 0 0
    | exact hdom
    | exact hdg11
    | exact hds2
    | exact hds3
    | exact hg22
    | exact hg23
    | exact hg33

lemma pullback_stereoTransition4_linJetMetric4_eq (J_S δJ_S : DoubleNullJetData4)
    {z : Vec4} (hz : (z 2) ^ 2 + (z 3) ^ 2 ≠ 0) :
    pullbackSym2_4 stereoTransition4 (linJetMetric4 J_S δJ_S) z =
      linJetMetric4 (stereoPullbackJetData4 J_S) (stereoPullbackJetData4 δJ_S) z := by
  have haff : ∀ t : ℝ,
      stereoPullbackJetData4 (addJetData4 J_S (smulJetData4 t δJ_S)) =
      addJetData4 (stereoPullbackJetData4 J_S) (smulJetData4 t (stereoPullbackJetData4 δJ_S)) := by
    intro t
    cases J_S; cases δJ_S
    dsimp only [stereoPullbackJetData4, addJetData4, smulJetData4]
    congr 1 <;> (ext w; dsimp [stereoPullSym22, stereoPullSym23, stereoPullSym33,
      stereoPullVec2, stereoPullVec3]; ring)
  ext a b
  have hlhs : HasDerivAt
      (fun t : ℝ => pullbackSym2_4 stereoTransition4
        (jetDoubleNullMetric4 (addJetData4 J_S (smulJetData4 t δJ_S))) z a b)
      (pullbackSym2_4 stereoTransition4 (linJetMetric4 J_S δJ_S) z a b) 0 := by
    have hfn : (fun t : ℝ => pullbackSym2_4 stereoTransition4
        (jetDoubleNullMetric4 (addJetData4 J_S (smulJetData4 t δJ_S))) z a b) =
        fun t : ℝ => ∑ μ : Fin 4, ∑ ν : Fin 4,
          jetDoubleNullMetric4 (addJetData4 J_S (smulJetData4 t δJ_S))
            (stereoTransition4 z) μ ν *
            (jacobianMat4 stereoTransition4 z μ a * jacobianMat4 stereoTransition4 z ν b) := by
      ext t; rw [pullbackSym2_4_apply]; refine Finset.sum_congr rfl fun μ _ =>
        Finset.sum_congr rfl fun ν _ => by unfold jacobianMat4; ring
    rw [hfn]
    refine (HasDerivAt.fun_sum fun μ _ => HasDerivAt.fun_sum fun ν _ =>
      (hasDerivAt_jetDoubleNullMetric4 J_S δJ_S (stereoTransition4 z) μ ν).mul_const _).congr_deriv ?_
    rw [pullbackSym2_4_apply]; refine Finset.sum_congr rfl fun μ _ =>
      Finset.sum_congr rfl fun ν _ => by unfold jacobianMat4; ring
  have hrhs : HasDerivAt
      (fun t : ℝ => jetDoubleNullMetric4
        (addJetData4 (stereoPullbackJetData4 J_S)
          (smulJetData4 t (stereoPullbackJetData4 δJ_S))) z a b)
      (linJetMetric4 (stereoPullbackJetData4 J_S) (stereoPullbackJetData4 δJ_S) z a b) 0 :=
    hasDerivAt_jetDoubleNullMetric4 _ _ z a b
  have heq : (fun t : ℝ => pullbackSym2_4 stereoTransition4
        (jetDoubleNullMetric4 (addJetData4 J_S (smulJetData4 t δJ_S))) z a b) =
      (fun t : ℝ => jetDoubleNullMetric4
        (addJetData4 (stereoPullbackJetData4 J_S)
          (smulJetData4 t (stereoPullbackJetData4 δJ_S))) z a b) := by
    ext t
    rw [pullback_stereoTransition4_jetDoubleNullMetric4_eq _ hz, haff t]
  rw [heq] at hlhs
  exact hlhs.unique hrhs

lemma pullback_halfTurnPolar4_linJetMetric4_eq (J δJ : DoubleNullJetData4) (z : Vec4) :
    pullbackSym2_4 halfTurnPolar4 (linJetMetric4 J δJ) z =
      linJetMetric4 (halfTurnJetData4 J) (halfTurnJetData4 δJ) z := by
  have haff : ∀ t : ℝ,
      halfTurnJetData4 (addJetData4 J (smulJetData4 t δJ)) =
      addJetData4 (halfTurnJetData4 J) (smulJetData4 t (halfTurnJetData4 δJ)) := by
    intro t
    cases J; cases δJ
    dsimp only [halfTurnJetData4, addJetData4, smulJetData4]
    congr 1 <;> (ext w; ring)
  ext a b
  have hlhs : HasDerivAt
      (fun t : ℝ => pullbackSym2_4 halfTurnPolar4
        (jetDoubleNullMetric4 (addJetData4 J (smulJetData4 t δJ))) z a b)
      (pullbackSym2_4 halfTurnPolar4 (linJetMetric4 J δJ) z a b) 0 := by
    have hfn : (fun t : ℝ => pullbackSym2_4 halfTurnPolar4
        (jetDoubleNullMetric4 (addJetData4 J (smulJetData4 t δJ))) z a b) =
        fun t : ℝ => ∑ μ : Fin 4, ∑ ν : Fin 4,
          jetDoubleNullMetric4 (addJetData4 J (smulJetData4 t δJ))
            (halfTurnPolar4 z) μ ν *
            (jacobianMat4 halfTurnPolar4 z μ a * jacobianMat4 halfTurnPolar4 z ν b) := by
      ext t; rw [pullbackSym2_4_apply]; refine Finset.sum_congr rfl fun μ _ =>
        Finset.sum_congr rfl fun ν _ => by unfold jacobianMat4; ring
    rw [hfn]
    refine (HasDerivAt.fun_sum fun μ _ => HasDerivAt.fun_sum fun ν _ =>
      (hasDerivAt_jetDoubleNullMetric4 J δJ (halfTurnPolar4 z) μ ν).mul_const _).congr_deriv ?_
    rw [pullbackSym2_4_apply]; refine Finset.sum_congr rfl fun μ _ =>
      Finset.sum_congr rfl fun ν _ => by unfold jacobianMat4; ring
  have hrhs := hasDerivAt_jetDoubleNullMetric4 (halfTurnJetData4 J) (halfTurnJetData4 δJ) z a b
  have heq : (fun t : ℝ => pullbackSym2_4 halfTurnPolar4
        (jetDoubleNullMetric4 (addJetData4 J (smulJetData4 t δJ))) z a b) =
      (fun t : ℝ => jetDoubleNullMetric4
        (addJetData4 (halfTurnJetData4 J) (smulJetData4 t (halfTurnJetData4 δJ))) z a b) := by
    ext t
    rw [pullback_halfTurnPolar4_jetDoubleNullMetric4_eq, haff t]
  rw [heq] at hlhs
  exact hlhs.unique hrhs

/-- Schwarz commutation between `d/dt|_{t=0}` and `pderiv4 μ` for any `C^2` function on an open
subset `W ⊆ ℝ × Vec4`. -/
lemma hasDerivAt_pderiv4_comm {W : Set (ℝ × Vec4)} (hW : IsOpen W)
    {F : ℝ × Vec4 → ℝ} (hF : ContDiffOn ℝ 2 F W)
    {f₁ : Vec4 → ℝ} {x : Vec4} (hx : ((0 : ℝ), x) ∈ W)
    (hf₁ : ∀ᶠ z in 𝓝 x, HasDerivAt (fun t : ℝ => F (t, z)) (f₁ z) 0) (μ : Fin 4) :
    DifferentiableAt ℝ f₁ x ∧
    HasDerivAt (fun t : ℝ => pderiv4 μ (fun z => F (t, z)) x) (pderiv4 μ f₁ x) 0 := by
  let dt : ℝ × Vec4 := (1, 0)
  let dμ : ℝ × Vec4 := (0, basisVec4 μ)
  let ev_t : ((ℝ × Vec4) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ dt
  let ev_μ : ((ℝ × Vec4) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ dμ
  have hca : ContDiffAt ℝ 2 F (0, x) := hF.contDiffAt (hW.mem_nhds hx)
  have hdf : DifferentiableAt ℝ (fderiv ℝ F) (0, x) :=
    (hca.fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiableAt one_ne_zero
  have hsym := (hca.isSymmSndFDerivAt (by simp)).eq dt dμ
  have h0z_nhds : ∀ᶠ z in 𝓝 x, ((0 : ℝ), z) ∈ W :=
    ((continuous_const.prodMk continuous_id).continuousAt (x := x)).preimage_mem_nhds
      (hW.mem_nhds hx)
  have hf₁_ev : f₁ =ᶠ[𝓝 x] fun z => ev_t (fderiv ℝ F (0, z)) := by
    filter_upwards [hf₁, h0z_nhds] with z hz hmem
    have hdF : DifferentiableAt ℝ F (0, z) :=
      (hF.contDiffAt (hW.mem_nhds hmem)).differentiableAt (by decide)
    have hline : HasDerivAt (fun t : ℝ => (t, z)) dt 0 :=
      (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const 0 z)
    have hcomp : HasDerivAt (fun t : ℝ => F (t, z)) (fderiv ℝ F (0, z) dt) 0 :=
      hdF.hasFDerivAt.comp_hasDerivAt 0 hline
    exact hz.unique hcomp
  have hemb_x : HasFDerivAt (fun z : Vec4 => ((0 : ℝ), z))
      ((0 : Vec4 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Vec4)) x :=
    (hasFDerivAt_const (0 : ℝ) x).prodMk (hasFDerivAt_id x)
  have hf₁_fderiv : HasFDerivAt (fun z : Vec4 => ev_t (fderiv ℝ F (0, z)))
      (ev_t.comp ((fderiv ℝ (fderiv ℝ F) (0, x)).comp
        ((0 : Vec4 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Vec4)))) x :=
    ev_t.hasFDerivAt.comp x (hdf.hasFDerivAt.comp x hemb_x)
  have hdf₁ : DifferentiableAt ℝ f₁ x :=
    hf₁_fderiv.differentiableAt.congr_of_eventuallyEq hf₁_ev
  have hp_f₁ : pderiv4 μ f₁ x = fderiv ℝ (fderiv ℝ F) (0, x) dμ dt := by
    rw [pderiv4_eq_of_eventuallyEq hf₁_ev μ]
    unfold pderiv4
    rw [hf₁_fderiv.fderiv]
    rfl
  have htx_nhds : ∀ᶠ t in 𝓝 (0 : ℝ), (t, x) ∈ W :=
    ((continuous_id.prodMk continuous_const).continuousAt (x := (0 : ℝ))).preimage_mem_nhds
      (hW.mem_nhds hx)
  have hp_ev : (fun t : ℝ => pderiv4 μ (fun z => F (t, z)) x) =ᶠ[𝓝 (0 : ℝ)]
      fun t : ℝ => ev_μ (fderiv ℝ F (t, x)) := by
    filter_upwards [htx_nhds] with t hmem
    have hdF : DifferentiableAt ℝ F (t, x) :=
      (hF.contDiffAt (hW.mem_nhds hmem)).differentiableAt (by decide)
    have hemb_t : HasFDerivAt (fun z : Vec4 => (t, z))
        ((0 : Vec4 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Vec4)) x :=
      (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
    have hc : HasFDerivAt (fun z : Vec4 => F (t, z))
        ((fderiv ℝ F (t, x)).comp
          ((0 : Vec4 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Vec4))) x :=
      hdF.hasFDerivAt.comp x hemb_t
    change fderiv ℝ (fun z => F (t, z)) x (basisVec4 μ) = fderiv ℝ F (t, x) dμ
    rw [hc.fderiv]; rfl
  have hline_t : HasDerivAt (fun t : ℝ => (t, x)) dt 0 :=
    (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const 0 x)
  have ht_comp := (ev_μ.hasFDerivAt.comp (0, x) hdf.hasFDerivAt).comp_hasDerivAt 0 hline_t
  rw [hp_f₁, ← hsym]
  exact ⟨hdf₁, ht_comp.congr_of_eventuallyEq hp_ev⟩

lemma contDiffOn_prod_pderiv4 {n : ℕ} (μ : Fin 4) {W : Set (ℝ × Vec4)} (hW : IsOpen W)
    {F : ℝ × Vec4 → ℝ}
    (hF : ContDiffOn ℝ (((n + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) F W) :
    ContDiffOn ℝ ((n : ℕ∞) : WithTop ℕ∞)
      (fun q : ℝ × Vec4 => pderiv4 μ (fun z => F (q.1, z)) q.2) W := by
  let dir : ℝ × Vec4 := (0, basisVec4 μ)
  have heq : EqOn (fun q : ℝ × Vec4 => pderiv4 μ (fun z => F (q.1, z)) q.2)
      (⇑(ContinuousLinearMap.apply ℝ ℝ dir) ∘ fderiv ℝ F) W := by
    rintro ⟨t, z⟩ htz
    have hd : DifferentiableAt ℝ F (t, z) :=
      (hF.contDiffAt (hW.mem_nhds htz)).differentiableAt (by norm_cast)
    have hemb : HasFDerivAt (fun w : Vec4 => (t, w))
        ((0 : Vec4 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Vec4)) z :=
      (hasFDerivAt_const t z).prodMk (hasFDerivAt_id z)
    have hcomp := hd.hasFDerivAt.comp z hemb
    change fderiv ℝ (F ∘ Prod.mk t) z (basisVec4 μ) = fderiv ℝ F (t, z) dir
    rw [hcomp.fderiv]; rfl
  refine ContDiffOn.congr ?_ heq
  intro q hq
  have hca := hF.contDiffAt (hW.mem_nhds hq)
  have hdf : ContDiffAt ℝ ((n : ℕ∞) : WithTop ℕ∞) (fderiv ℝ F) q :=
    hca.fderiv_right (m := (n : ℕ)) (by norm_cast)
  exact (((ContinuousLinearMap.apply ℝ ℝ dir).contDiff
    (n := ((n : ℕ∞) : WithTop ℕ∞))).contDiffAt.comp q hdf).contDiffWithinAt

/-- Directional derivative of `ricci4` and `pderiv4 α (ricci4)` along `t ↦ g₀ + t • g₁` at `t = 0`. -/
theorem hasDerivAt_ricci4_and_pderiv4 {U : Set Vec4} (hU : IsOpen U)
    {g₀ g₁ : Sym2Field4}
    (hg₀ : ∀ a b : Fin 4, ContDiffOn ℝ 4 (fun z => g₀ z a b) U)
    (hg₁ : ∀ a b : Fin 4, ContDiffOn ℝ 4 (fun z => g₁ z a b) U)
    (hdet₀ : ∀ z ∈ U, (g₀ z).det ≠ 0)
    {x : Vec4} (hx : x ∈ U) (μ ν : Fin 4) :
    HasDerivAt (fun t : ℝ => ricci4 (fun z => g₀ z + t • g₁ z) x μ ν)
      (linRicci4 g₀ g₁ x μ ν) 0 ∧
    (∀ α : Fin 4,
      HasDerivAt
        (fun t : ℝ => pderiv4 α (fun z => ricci4 (fun w => g₀ w + t • g₁ w) z μ ν) x)
        (pderiv4 α (fun z => linRicci4 g₀ g₁ z μ ν) x) 0) := by
  let gt : ℝ → Sym2Field4 := fun t z => g₀ z + t • g₁ z
  let V : Set (ℝ × Vec4) := Set.univ ×ˢ U
  have hV_open : IsOpen V := isOpen_univ.prod hU
  have hgt_V : ∀ a b : Fin 4, ContDiffOn ℝ 4 (fun q : ℝ × Vec4 => gt q.1 q.2 a b) V :=
    fun a b =>
      ((hg₀ a b).comp contDiff_snd.contDiffOn fun _ hq => hq.2).add
        (contDiff_fst.contDiffOn.mul ((hg₁ a b).comp contDiff_snd.contDiffOn fun _ hq => hq.2))
  have hdet_cd_fn : ∀ (W : Set (ℝ × Vec4)) (n : WithTop ℕ∞) (M : ℝ × Vec4 → Matrix (Fin 4) (Fin 4) ℝ),
      (∀ a b : Fin 4, ContDiffOn ℝ n (fun q => M q a b) W) →
      ContDiffOn ℝ n (fun q => (M q).det) W := by
    intro W n M hM
    have hfn : (fun q => (M q).det) =
        fun q => ∑ σ : Equiv.Perm (Fin 4),
          (Equiv.Perm.sign σ : ℝ) * (M q (σ 0) 0 * M q (σ 1) 1 * M q (σ 2) 2 * M q (σ 3) 3) := by
      ext q; rw [Matrix.det_apply']
      refine Finset.sum_congr rfl fun σ _ => ?_
      simp [Fin.prod_univ_four, Int.cast_smul_eq_zsmul, zsmul_eq_mul]
    rw [hfn]
    exact ContDiffOn.sum fun σ _ =>
      contDiffOn_const.mul ((((hM (σ 0) 0).mul (hM (σ 1) 1)).mul (hM (σ 2) 2)).mul (hM (σ 3) 3))
  let W : Set (ℝ × Vec4) := {q ∈ V | (gt q.1 q.2).det ≠ 0}
  have hW_open : IsOpen W := by
    rw [isOpen_iff_mem_nhds]
    rintro q ⟨hqV, hqdet⟩
    have hcont := (hdet_cd_fn V 4 (fun r => gt r.1 r.2) hgt_V).continuousOn.continuousAt
      (hV_open.mem_nhds hqV)
    exact Filter.inter_mem (hV_open.mem_nhds hqV)
      (hcont.preimage_mem_nhds (isOpen_ne.mem_nhds hqdet))
  have h0_mem_W : ∀ z ∈ U, ((0 : ℝ), z) ∈ W := fun z hz =>
    ⟨⟨ trivial, hz ⟩, by simpa [gt] using hdet₀ z hz⟩
  have hgt_W : ∀ a b : Fin 4, ContDiffOn ℝ 4 (fun q : ℝ × Vec4 => gt q.1 q.2 a b) W :=
    fun a b => (hgt_V a b).mono fun _ hq => hq.1
  have hinv_W : ∀ i j : Fin 4, ContDiffOn ℝ 4 (fun q : ℝ × Vec4 => (gt q.1 q.2)⁻¹ i j) W := by
    intro i j
    have heq : (fun q : ℝ × Vec4 => (gt q.1 q.2)⁻¹ i j) =
        fun q => ((gt q.1 q.2).det)⁻¹ * ((gt q.1 q.2).updateRow j (Pi.single i 1)).det := by
      ext q; simp [Matrix.inv_def, Matrix.adjugate_apply]
    rw [heq]
    have hd1 := hdet_cd_fn W 4 (fun q => gt q.1 q.2) hgt_W
    have hd2 : ContDiffOn ℝ 4
        (fun q : ℝ × Vec4 => ((gt q.1 q.2).updateRow j (Pi.single i 1)).det) W := by
      refine hdet_cd_fn W 4 _ fun a b => ?_
      by_cases ha : a = j
      · subst ha; simp only [Matrix.updateRow_self]; exact contDiffOn_const
      · simp only [Matrix.updateRow_ne ha]; exact hgt_W a b
    exact (hd1.inv fun _ hq => hq.2).mul hd2
  have h4 : (4 : WithTop ℕ∞) = (((3 + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) := rfl
  have h3 : (3 : WithTop ℕ∞) = (((2 + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) := rfl
  have h3_cast : (((3 : ℕ) : ℕ∞) : WithTop ℕ∞) = (3 : WithTop ℕ∞) := rfl
  have h2_cast : (((2 : ℕ) : ℕ∞) : WithTop ℕ∞) = (2 : WithTop ℕ∞) := rfl
  have hB_W : ∀ ρ a b : Fin 4,
      ContDiffOn ℝ 3 (fun q : ℝ × Vec4 => christoffelB4 (gt q.1) q.2 ρ a b) W := by
    intro ρ a b
    unfold christoffelB4
    exact h3_cast ▸
      (((contDiffOn_prod_pderiv4 (n := 3) a hW_open (h4 ▸ hgt_W b ρ)).add
        (contDiffOn_prod_pderiv4 (n := 3) b hW_open (h4 ▸ hgt_W a ρ))).sub
        (contDiffOn_prod_pderiv4 (n := 3) ρ hW_open (h4 ▸ hgt_W a b)))
  have hGam_W : ∀ σ a b : Fin 4,
      ContDiffOn ℝ 3 (fun q : ℝ × Vec4 => christoffel4 (gt q.1) q.2 σ a b) W := by
    intro σ a b
    unfold christoffel4
    exact contDiffOn_const.mul (ContDiffOn.sum fun ρ _ =>
      (((hinv_W σ ρ).of_le (by norm_num)).mul (hB_W ρ a b)))
  have hRiem_W : ∀ σ ρ a b : Fin 4,
      ContDiffOn ℝ 2 (fun q : ℝ × Vec4 => riemann4 (gt q.1) q.2 σ ρ a b) W := by
    intro σ ρ a b
    unfold riemann4
    exact (h2_cast ▸ ((contDiffOn_prod_pderiv4 (n := 2) a hW_open (h3 ▸ hGam_W σ b ρ)).sub
        (contDiffOn_prod_pderiv4 (n := 2) b hW_open (h3 ▸ hGam_W σ a ρ)))).add
        (ContDiffOn.sum fun lam _ =>
          (((hGam_W σ a lam).of_le (by norm_num)).mul ((hGam_W lam b ρ).of_le (by norm_num))).sub
            (((hGam_W σ b lam).of_le (by norm_num)).mul ((hGam_W lam a ρ).of_le (by norm_num))))
  have hRic_W : ∀ a b : Fin 4,
      ContDiffOn ℝ 2 (fun q : ℝ × Vec4 => ricci4 (gt q.1) q.2 a b) W := by
    intro a b
    unfold ricci4
    exact ContDiffOn.sum fun σ _ => hRiem_W σ a σ b
  have hd_inv : ∀ z ∈ U, ∀ σ ρ : Fin 4,
      HasDerivAt (fun t : ℝ => (gt t z)⁻¹ σ ρ) (linInv4 g₀ g₁ z σ ρ) 0 := by
    intro z hz σ ρ
    have hd_entry : ∀ k j : Fin 4, DifferentiableAt ℝ (fun t : ℝ => (gt t z)⁻¹ k j) 0 := by
      intro k j
      have hc : ContDiffAt ℝ 4 (fun q : ℝ × Vec4 => (gt q.1 q.2)⁻¹ k j) (0, z) :=
        (hinv_W k j).contDiffAt (hW_open.mem_nhds (h0_mem_W z hz))
      exact (hc.differentiableAt (by decide)).comp (0 : ℝ)
        ((differentiableAt_id : DifferentiableAt ℝ id (0 : ℝ)).prodMk (differentiableAt_const z))
    have hmul_id : ∀ i : Fin 4,
        HasDerivAt (fun t : ℝ => ∑ k : Fin 4, gt t z i k * (gt t z)⁻¹ k ρ) 0 0 := by
      intro i
      have htz : ∀ᶠ t in 𝓝 (0 : ℝ), (t, z) ∈ W :=
        ((continuous_id.prodMk continuous_const).continuousAt (x := (0 : ℝ))).preimage_mem_nhds
          (hW_open.mem_nhds (h0_mem_W z hz))
      have hev : (fun t : ℝ => ∑ k : Fin 4, gt t z i k * (gt t z)⁻¹ k ρ) =ᶠ[𝓝 (0 : ℝ)]
          fun _ => ((1 : Matrix (Fin 4) (Fin 4) ℝ) i ρ) := by
        filter_upwards [htz] with t ht
        have hm := Matrix.mul_nonsing_inv (gt t z) (isUnit_iff_ne_zero.mpr ht.2)
        simpa [Matrix.mul_apply] using congr_fun (congr_fun hm i) ρ
      exact (hasDerivAt_const (0 : ℝ) ((1 : Matrix (Fin 4) (Fin 4) ℝ) i ρ)).congr_of_eventuallyEq
        hev
    have hlin_gt : ∀ i k : Fin 4, HasDerivAt (fun t : ℝ => gt t z i k) (g₁ z i k) 0 := by
      intro i k
      have hfn : (fun t : ℝ => gt t z i k) = fun t : ℝ => g₀ z i k + id t * g₁ z i k := by
        ext t; simp [gt, id]
      rw [hfn]
      exact (((hasDerivAt_id (0 : ℝ)).mul_const (g₁ z i k)).const_add _).congr_deriv (by ring)
    have hprod_deriv : ∀ i : Fin 4,
        (∑ k : Fin 4, g₁ z i k * (g₀ z)⁻¹ k ρ) +
          (∑ k : Fin 4, g₀ z i k * deriv (fun t : ℝ => (gt t z)⁻¹ k ρ) 0) = 0 := by
      intro i
      have hd_sum := HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) =>
        (hlin_gt i k).mul (hd_entry k ρ).hasDerivAt
      have heq0 := hd_sum.unique (hmul_id i)
      have hg0 : gt 0 z = g₀ z := by ext a b; simp [gt]
      simp only [hg0, Finset.sum_add_distrib] at heq0
      exact heq0
    have hinv_l := Matrix.nonsing_inv_mul (g₀ z) (isUnit_iff_ne_zero.mpr (hdet₀ z hz))
    have hderiv_val : deriv (fun t : ℝ => (gt t z)⁻¹ σ ρ) 0 = linInv4 g₀ g₁ z σ ρ := by
      calc deriv (fun t : ℝ => (gt t z)⁻¹ σ ρ) 0
          = ∑ k : Fin 4, (if σ = k then (1 : ℝ) else 0) *
              deriv (fun t : ℝ => (gt t z)⁻¹ k ρ) 0 := by simp
        _ = ∑ k : Fin 4, (∑ i : Fin 4, (g₀ z)⁻¹ σ i * g₀ z i k) *
              deriv (fun t : ℝ => (gt t z)⁻¹ k ρ) 0 := by
            refine Finset.sum_congr rfl fun k _ => ?_
            have h := congr_fun (congr_fun hinv_l σ) k
            rw [show (∑ i : Fin 4, (g₀ z)⁻¹ σ i * g₀ z i k) = (if σ = k then 1 else 0) by
              simpa [Matrix.mul_apply, Matrix.one_apply] using h]
        _ = ∑ i : Fin 4, (g₀ z)⁻¹ σ i *
              (∑ k : Fin 4, g₀ z i k * deriv (fun t : ℝ => (gt t z)⁻¹ k ρ) 0) := by
            simp only [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
        _ = -∑ i : Fin 4, (g₀ z)⁻¹ σ i * (∑ k : Fin 4, g₁ z i k * (g₀ z)⁻¹ k ρ) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            have hi := hprod_deriv i
            have hneg : ∑ k : Fin 4, g₀ z i k * deriv (fun t : ℝ => (gt t z)⁻¹ k ρ) 0 =
                -∑ k : Fin 4, g₁ z i k * (g₀ z)⁻¹ k ρ := by linarith
            rw [hneg]; ring
        _ = linInv4 g₀ g₁ z σ ρ := by
            dsimp [linInv4]
            simp only [Matrix.neg_apply, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
            congr 1; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
    rw [← hderiv_val]
    exact (hd_entry σ ρ).hasDerivAt
  have hd_B : ∀ z ∈ U, ∀ ρ a b : Fin 4,
      HasDerivAt (fun t : ℝ => christoffelB4 (gt t) z ρ a b) (christoffelB4 g₁ z ρ a b) 0 := by
    intro z hz ρ a b
    have hd0 : ∀ p q : Fin 4, DifferentiableAt ℝ (fun w => g₀ w p q) z :=
      fun p q => ((hg₀ p q).contDiffAt (hU.mem_nhds hz)).differentiableAt (by decide)
    have hd1 : ∀ p q : Fin 4, DifferentiableAt ℝ (fun w => g₁ w p q) z :=
      fun p q => ((hg₁ p q).contDiffAt (hU.mem_nhds hz)).differentiableAt (by decide)
    have hfn : (fun t : ℝ => christoffelB4 (gt t) z ρ a b) =
        fun t : ℝ => christoffelB4 g₀ z ρ a b + id t * christoffelB4 g₁ z ρ a b := by
      ext t
      unfold christoffelB4
      have hp_lin : ∀ (μ p q : Fin 4),
          pderiv4 μ (fun w => gt t w p q) z =
            pderiv4 μ (fun w => g₀ w p q) z + t * pderiv4 μ (fun w => g₁ w p q) z := fun μ p q => by
        change pderiv4 μ (fun w => g₀ w p q + t * g₁ w p q) z = _
        rw [pderiv4_add (hd0 p q) ((hd1 p q).const_mul t) μ,
            pderiv4_const_mul (hd1 p q) t μ]
      rw [hp_lin a b ρ, hp_lin b a ρ, hp_lin ρ a b]
      dsimp [id]; ring
    rw [hfn]
    exact (((hasDerivAt_id (0 : ℝ)).mul_const _).const_add _).congr_deriv (by ring)
  have hd_Gam : ∀ z ∈ U, ∀ σ a b : Fin 4,
      HasDerivAt (fun t : ℝ => christoffel4 (gt t) z σ a b)
        (linChristoffel4 g₀ g₁ z σ a b) 0 := by
    intro z hz σ a b
    unfold christoffel4 linChristoffel4
    have hg0 : gt 0 z = g₀ z := by ext i j; simp [gt]
    have hB0 : ∀ ρ : Fin 4, christoffelB4 (gt 0) z ρ a b = christoffelB4 g₀ z ρ a b := by
      intro ρ; congr 1; ext w i j; simp [gt]
    refine ((HasDerivAt.fun_sum fun ρ (_ : ρ ∈ Finset.univ) =>
      (hd_inv z hz σ ρ).mul (hd_B z hz ρ a b)).const_mul (1 / 2 : ℝ)).congr_deriv ?_
    congr 1; refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [hg0, hB0 ρ]; ring
  have hd_Riem : ∀ z ∈ U, ∀ σ ρ a b : Fin 4,
      HasDerivAt (fun t : ℝ => riemann4 (gt t) z σ ρ a b)
        (linRiemann4 g₀ g₁ z σ ρ a b) 0 := by
    intro z hz σ ρ a b
    have hp1 := (hasDerivAt_pderiv4_comm hW_open
      ((hGam_W σ b ρ).of_le (by norm_num)) (h0_mem_W z hz)
      (by filter_upwards [hU.mem_nhds hz] with w hw using hd_Gam w hw σ b ρ) a).2
    have hp2 := (hasDerivAt_pderiv4_comm hW_open
      ((hGam_W σ a ρ).of_le (by norm_num)) (h0_mem_W z hz)
      (by filter_upwards [hU.mem_nhds hz] with w hw using hd_Gam w hw σ a ρ) b).2
    have hGam0 : ∀ s₁ s₂ s₃ : Fin 4,
        christoffel4 (gt 0) z s₁ s₂ s₃ = christoffel4 g₀ z s₁ s₂ s₃ := by
      intro s₁ s₂ s₃; congr 1; ext w i j; simp [gt]
    unfold riemann4 linRiemann4
    refine ((hp1.sub hp2).add (HasDerivAt.fun_sum fun lam (_ : lam ∈ Finset.univ) =>
      (((hd_Gam z hz σ a lam).mul (hd_Gam z hz lam b ρ)).sub
       ((hd_Gam z hz σ b lam).mul (hd_Gam z hz lam a ρ))))).congr_deriv ?_
    simp only [hGam0]
    congr 1; refine Finset.sum_congr rfl fun lam _ => by ring
  have hd_Ric : ∀ z ∈ U,
      HasDerivAt (fun t : ℝ => ricci4 (gt t) z μ ν) (linRicci4 g₀ g₁ z μ ν) 0 :=
    fun z hz => HasDerivAt.fun_sum fun σ _ => hd_Riem z hz σ μ σ ν
  refine ⟨hd_Ric x hx, fun α => ?_⟩
  exact (hasDerivAt_pderiv4_comm hW_open (hRic_W μ ν) (h0_mem_W x hx)
    (by filter_upwards [hU.mem_nhds hx] with z hz using hd_Ric z hz) α).2

/-- Exact diffeomorphism pullback covariance of `linRicci4` and `pderiv4 0 (linRicci4)` along any
`u`-shift-invariant `C^4` diffeomorphism `Φ : U' → U`. -/
theorem linRicci4_and_pderiv4_zero_pullback_on
    {Φ : Vec4 → Vec4} {g₀ g₁ g₀' g₁' : Sym2Field4} {U' U : Set Vec4}
    (hU' : IsOpen U') (hU : IsOpen U) (hmaps : MapsTo Φ U' U)
    (hΦ_cd : ContDiffOn ℝ 4 Φ U')
    (hJ_unit : ∀ y ∈ U', IsUnit (jacobianMat4 Φ y).det)
    (hΦ_shift0 : ∀ y : Vec4, ∀ s : ℝ, Φ (y + s • basisVec4 0) = Φ y + s • basisVec4 0)
    (hJ_shift0 : ∀ y ∈ U', ∀ s : ℝ, y + s • basisVec4 0 ∈ U' →
      jacobianMat4 Φ (y + s • basisVec4 0) = jacobianMat4 Φ y)
    (hg₀_cd : ∀ p q : Fin 4, ContDiffOn ℝ 4 (fun z => g₀ z p q) U)
    (hg₁_cd : ∀ p q : Fin 4, ContDiffOn ℝ 4 (fun z => g₁ z p q) U)
    (hg₀'_cd : ∀ p q : Fin 4, ContDiffOn ℝ 4 (fun y => g₀' y p q) U')
    (hg₁'_cd : ∀ p q : Fin 4, ContDiffOn ℝ 4 (fun y => g₁' y p q) U')
    (hg₀_symm : ∀ z ∈ U, (g₀ z).IsSymm)
    (hg₁_symm : ∀ z ∈ U, (g₁ z).IsSymm)
    (hg₀_det : ∀ z ∈ U, (g₀ z).det ≠ 0)
    (hg₀'_det : ∀ y ∈ U', (g₀' y).det ≠ 0)
    (hpb₀ : ∀ y ∈ U', g₀' y = pullbackSym2_4 Φ g₀ y)
    (hpb₁ : ∀ y ∈ U', g₁' y = pullbackSym2_4 Φ g₁ y)
    {y : Vec4} (hy : y ∈ U') (a b : Fin 4) :
    linRicci4 g₀' g₁' y a b =
      (∑ p : Fin 4, ∑ q : Fin 4,
        linRicci4 g₀ g₁ (Φ y) p q * jacobianMat4 Φ y p a * jacobianMat4 Φ y q b) ∧
    pderiv4 0 (fun w => linRicci4 g₀' g₁' w a b) y =
      (∑ p : Fin 4, ∑ q : Fin 4,
        pderiv4 0 (fun z => linRicci4 g₀ g₁ z p q) (Φ y) *
          jacobianMat4 Φ y p a * jacobianMat4 Φ y q b) := by
  have hpoint : ∀ w ∈ U', ∀ μ ν : Fin 4,
      linRicci4 g₀' g₁' w μ ν =
        ∑ p : Fin 4, ∑ q : Fin 4,
          linRicci4 g₀ g₁ (Φ w) p q * jacobianMat4 Φ w p μ * jacobianMat4 Φ w q ν := by
    intro w hw μ ν
    let gt : ℝ → Sym2Field4 := fun t z => g₀ z + t • g₁ z
    let gt' : ℝ → Sym2Field4 := fun t u => g₀' u + t • g₁' u
    have hdet_cont : ContinuousAt (fun t : ℝ => (gt t (Φ w)).det) 0 := by
      have hfn : (fun t : ℝ => (gt t (Φ w)).det) =
          fun t : ℝ => ∑ σ : Equiv.Perm (Fin 4),
            (Equiv.Perm.sign σ : ℝ) *
              (gt t (Φ w) (σ 0) 0 * gt t (Φ w) (σ 1) 1 *
               gt t (Φ w) (σ 2) 2 * gt t (Φ w) (σ 3) 3) := by
        ext t; rw [Matrix.det_apply']
        refine Finset.sum_congr rfl fun σ _ => ?_
        simp [Fin.prod_univ_four, Int.cast_smul_eq_zsmul, zsmul_eq_mul]
      rw [hfn]
      have he : ∀ i j : Fin 4, Continuous (fun t : ℝ => gt t (Φ w) i j) := fun i j =>
        continuous_const.add (continuous_id.mul continuous_const)
      exact (continuous_finsetSum Finset.univ fun σ _ =>
        continuous_const.mul
          ((((he (σ 0) 0).mul (he (σ 1) 1)).mul (he (σ 2) 2)).mul (he (σ 3) 3))).continuousAt
    have hdet_ev : ∀ᶠ t in 𝓝 (0 : ℝ), (gt t (Φ w)).det ≠ 0 :=
      hdet_cont.preimage_mem_nhds (isOpen_ne.mem_nhds (by simpa [gt] using hg₀_det (Φ w) (hmaps hw)))
    have hev_eq : (fun t : ℝ => ricci4 (gt' t) w μ ν) =ᶠ[𝓝 (0 : ℝ)]
        fun t : ℝ => ∑ p : Fin 4, ∑ q : Fin 4,
          ricci4 (gt t) (Φ w) p q * (jacobianMat4 Φ w p μ * jacobianMat4 Φ w q ν) := by
      filter_upwards [hdet_ev] with t ht
      have hpb_t : ∀ u ∈ U', gt' t u = pullbackSym2_4 Φ (gt t) u := by
        intro u hu
        ext i j
        change g₀' u i j + t * g₁' u i j = pullbackSym2_4 Φ (gt t) u i j
        rw [hpb₀ u hu, hpb₁ u hu, pullbackSym2_4_apply, pullbackSym2_4_apply, pullbackSym2_4_apply]
        simp only [gt, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
      rw [(ricci4_and_pderiv4_eq_on_open hU' hpb_t).1 w hw μ ν]
      have hgt_cd2 : ∀ p q : Fin 4, ContDiffOn ℝ 2 (fun z => gt t z p q) U :=
        fun p q => ((hg₀_cd p q).of_le (by norm_num)).add
          (contDiffOn_const.mul ((hg₁_cd p q).of_le (by norm_num)))
      have hgt_symm : ∀ z ∈ U, (gt t z).IsSymm := fun z hz => by
        ext i j
        change g₀ z j i + t * g₁ z j i = g₀ z i j + t * g₁ z i j
        rw [(hg₀_symm z hz).apply i j, (hg₁_symm z hz).apply i j]
      rw [ricci4_pullback_on hU' hU hmaps (hΦ_cd.of_le (by norm_num)) hgt_cd2 hgt_symm hw
        (hJ_unit w hw) (isUnit_iff_ne_zero.mpr ht) μ ν]
      exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
    have hd_lhs := (hasDerivAt_ricci4_and_pderiv4 hU' hg₀'_cd hg₁'_cd hg₀'_det hw μ ν).1
    have hd_rhs : HasDerivAt
        (fun t : ℝ => ∑ p : Fin 4, ∑ q : Fin 4,
          ricci4 (gt t) (Φ w) p q * (jacobianMat4 Φ w p μ * jacobianMat4 Φ w q ν))
        (∑ p : Fin 4, ∑ q : Fin 4,
          linRicci4 g₀ g₁ (Φ w) p q * jacobianMat4 Φ w p μ * jacobianMat4 Φ w q ν) 0 := by
      refine (HasDerivAt.fun_sum fun p _ => HasDerivAt.fun_sum fun q _ =>
        ((hasDerivAt_ricci4_and_pderiv4 hU hg₀_cd hg₁_cd hg₀_det (hmaps hw) p q).1).mul_const
          _).congr_deriv ?_
      exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
    exact hd_lhs.unique (hd_rhs.congr_of_eventuallyEq hev_eq)
  refine ⟨hpoint y hy a b, ?_⟩
  have hdiff_lin : ∀ {V : Set Vec4}, IsOpen V →
      ∀ {h₀ h₁ : Sym2Field4},
        (∀ i j : Fin 4, ContDiffOn ℝ 4 (fun z => h₀ z i j) V) →
        (∀ i j : Fin 4, ContDiffOn ℝ 4 (fun z => h₁ z i j) V) →
        (∀ z ∈ V, (h₀ z).det ≠ 0) →
        ∀ z ∈ V, ∀ p q : Fin 4, DifferentiableAt ℝ (fun w => linRicci4 h₀ h₁ w p q) z := by
    intro V hV h₀ h₁ hh₀ hh₁ hdet z hz p q
    have hdet_cd : ∀ M : Vec4 → Matrix (Fin 4) (Fin 4) ℝ,
        (∀ i j : Fin 4, ContDiffOn ℝ 4 (fun w => M w i j) V) →
        ContDiffOn ℝ 4 (fun w => (M w).det) V := by
      intro M hM
      have hfn : (fun w => (M w).det) =
          fun w => ∑ σ : Equiv.Perm (Fin 4),
            (Equiv.Perm.sign σ : ℝ) * (M w (σ 0) 0 * M w (σ 1) 1 * M w (σ 2) 2 * M w (σ 3) 3) := by
        ext w; rw [Matrix.det_apply']
        refine Finset.sum_congr rfl fun σ _ => ?_
        simp [Fin.prod_univ_four, Int.cast_smul_eq_zsmul, zsmul_eq_mul]
      rw [hfn]
      exact ContDiffOn.sum fun σ _ =>
        contDiffOn_const.mul ((((hM (σ 0) 0).mul (hM (σ 1) 1)).mul (hM (σ 2) 2)).mul (hM (σ 3) 3))
    have hinv : ∀ i j : Fin 4, ContDiffOn ℝ 4 (fun w => (h₀ w)⁻¹ i j) V := by
      intro i j
      have heq : (fun w => (h₀ w)⁻¹ i j) =
          fun w => ((h₀ w).det)⁻¹ * ((h₀ w).updateRow j (Pi.single i 1)).det := by
        ext w; simp [Matrix.inv_def, Matrix.adjugate_apply]
      rw [heq]
      refine ((hdet_cd h₀ hh₀).inv hdet).mul (hdet_cd _ fun r s => ?_)
      by_cases hr : r = j
      · subst hr; simp only [Matrix.updateRow_self]; exact contDiffOn_const
      · simp only [Matrix.updateRow_ne hr]; exact hh₀ r s
    have h4 : (4 : WithTop ℕ∞) = (((3 + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) := rfl
    have h3 : (3 : WithTop ℕ∞) = (((2 + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) := rfl
    have hB₀ : ∀ ρ r s : Fin 4, ContDiffOn ℝ 3 (fun w => christoffelB4 h₀ w ρ r s) V :=
      fun ρ r s =>
        ((contDiffOn_pderiv4_of_open 3 r hV (h4 ▸ hh₀ s ρ)).add
          (contDiffOn_pderiv4_of_open 3 s hV (h4 ▸ hh₀ r ρ))).sub
          (contDiffOn_pderiv4_of_open 3 ρ hV (h4 ▸ hh₀ r s))
    have hB₁ : ∀ ρ r s : Fin 4, ContDiffOn ℝ 3 (fun w => christoffelB4 h₁ w ρ r s) V :=
      fun ρ r s =>
        ((contDiffOn_pderiv4_of_open 3 r hV (h4 ▸ hh₁ s ρ)).add
          (contDiffOn_pderiv4_of_open 3 s hV (h4 ▸ hh₁ r ρ))).sub
          (contDiffOn_pderiv4_of_open 3 ρ hV (h4 ▸ hh₁ r s))
    have hGam₀ : ∀ σ r s : Fin 4, ContDiffOn ℝ 3 (fun w => christoffel4 h₀ w σ r s) V :=
      fun σ r s =>
        contDiffOn_const.mul (ContDiffOn.sum fun ρ _ =>
          (((hinv σ ρ).of_le (by norm_num)).mul (hB₀ ρ r s)))
    have hlinInv : ∀ σ ρ : Fin 4, ContDiffOn ℝ 3 (fun w => linInv4 h₀ h₁ w σ ρ) V := by
      intro σ ρ
      have hexp : (fun w => linInv4 h₀ h₁ w σ ρ) =
          fun w => -∑ k : Fin 4, (∑ i : Fin 4, (h₀ w)⁻¹ σ i * h₁ w i k) * (h₀ w)⁻¹ k ρ := by
        ext w; simp [linInv4, Matrix.mul_apply]
      rw [hexp]
      exact ((ContDiffOn.sum fun k _ =>
        (ContDiffOn.sum fun i _ => (hinv σ i).mul (hh₁ i k)).mul (hinv k ρ)).neg).of_le
        (by norm_num)
    have hlinGam : ∀ σ r s : Fin 4, ContDiffOn ℝ 3 (fun w => linChristoffel4 h₀ h₁ w σ r s) V :=
      fun σ r s =>
        contDiffOn_const.mul (ContDiffOn.sum fun ρ _ =>
          ((((hinv σ ρ).of_le (by norm_num)).mul (hB₁ ρ r s)).add
            ((hlinInv σ ρ).mul (hB₀ ρ r s))))
    have hlinRic : ContDiffOn ℝ 2 (fun w => linRicci4 h₀ h₁ w p q) V := by
      unfold linRicci4 linRiemann4
      exact ContDiffOn.sum fun σ _ =>
        ((contDiffOn_pderiv4_of_open 2 σ hV (h3 ▸ hlinGam σ q p)).sub
          (contDiffOn_pderiv4_of_open 2 q hV (h3 ▸ hlinGam σ σ p))).add
          (ContDiffOn.sum fun lam _ =>
            ((((((hlinGam σ σ lam).of_le (by norm_num)).mul ((hGam₀ lam q p).of_le (by norm_num))).add
              (((hGam₀ σ σ lam).of_le (by norm_num)).mul ((hlinGam lam q p).of_le (by norm_num)))).sub
              (((hlinGam σ q lam).of_le (by norm_num)).mul ((hGam₀ lam σ p).of_le (by norm_num)))).sub
              (((hGam₀ σ q lam).of_le (by norm_num)).mul ((hlinGam lam σ p).of_le (by norm_num)))))
    exact (hlinRic.contDiffAt (hV.mem_nhds hz)).differentiableAt (by decide)
  have hd_y := hdiff_lin hU' hg₀'_cd hg₁'_cd hg₀'_det y hy a b
  have hline_cont : ContinuousAt (fun s : ℝ => y + s • basisVec4 0) 0 :=
    (hasDerivAt_shift_basisVec4 y 0 0).continuousAt
  have hmem0 : y + (0 : ℝ) • basisVec4 0 ∈ U' := by simpa using hy
  have hev_line : (fun s : ℝ => linRicci4 g₀' g₁' (y + s • basisVec4 0) a b) =ᶠ[𝓝 (0 : ℝ)]
      fun s : ℝ => ∑ p : Fin 4, ∑ q : Fin 4,
        linRicci4 g₀ g₁ (Φ y + s • basisVec4 0) p q *
          (jacobianMat4 Φ y p a * jacobianMat4 Φ y q b) := by
    filter_upwards [hline_cont.preimage_mem_nhds (hU'.mem_nhds hmem0)] with s hs
    rw [hpoint _ hs a b, hΦ_shift0 y s, hJ_shift0 y hy s hs]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  have hsum_deriv : HasDerivAt
      (fun s : ℝ => ∑ p : Fin 4, ∑ q : Fin 4,
        linRicci4 g₀ g₁ (Φ y + s • basisVec4 0) p q *
          (jacobianMat4 Φ y p a * jacobianMat4 Φ y q b))
      (∑ p : Fin 4, ∑ q : Fin 4,
        pderiv4 0 (fun z => linRicci4 g₀ g₁ z p q) (Φ y) *
          jacobianMat4 Φ y p a * jacobianMat4 Φ y q b) 0 := by
    have hpq : ∀ p q : Fin 4,
        HasDerivAt
          (fun s : ℝ => linRicci4 g₀ g₁ (Φ y + s • basisVec4 0) p q *
            (jacobianMat4 Φ y p a * jacobianMat4 Φ y q b))
          (pderiv4 0 (fun z => linRicci4 g₀ g₁ z p q) (Φ y) *
            (jacobianMat4 Φ y p a * jacobianMat4 Φ y q b)) 0 := by
      intro p q
      have hd_pq := hdiff_lin hU hg₀_cd hg₁_cd hg₀_det (Φ y) (hmaps hy) p q
      have hfd_at : HasFDerivAt (fun z => linRicci4 g₀ g₁ z p q)
          (fderiv ℝ (fun z => linRicci4 g₀ g₁ z p q) (Φ y)) (Φ y + (0 : ℝ) • basisVec4 0) := by
        simpa using hd_pq.hasFDerivAt
      have hc0 := hfd_at.comp_hasDerivAt 0 (hasDerivAt_shift_basisVec4 (Φ y) 0 0)
      have hc : HasDerivAt (fun s : ℝ => linRicci4 g₀ g₁ (Φ y + s • basisVec4 0) p q)
          (pderiv4 0 (fun z => linRicci4 g₀ g₁ z p q) (Φ y)) 0 := hc0
      exact hc.mul_const (jacobianMat4 Φ y p a * jacobianMat4 Φ y q b)
    exact (HasDerivAt.fun_sum fun p _ => HasDerivAt.fun_sum fun q _ => hpq p q).congr_deriv
      (Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring)
  exact pderiv4_eq_of_hasDerivAt hd_y (hsum_deriv.congr_of_eventuallyEq hev_line)

private lemma doubleNullCubicCollarJet4_r_irrel {r₁ r₂ : ℕ} {v_lo v_hi v₀ κ : ℝ} {U_K : Set Vec4}
    {g_K : Sym2Field4} {Φ₀ : Vec4 → Vec4}
    (hS₁ hS₂ : OutgoingNullSliceData4 v_lo v_hi v₀ κ U_K g_K Φ₀)
    {w1_init : Vec4 → ℝ}
    (hw1₁ : ContDiffOn ℝ (((r₁ + 11 : ℕ) : ℕ∞) : WithTop ℕ∞) w1_init (cylH4 v_lo v_hi))
    (hw1₂ : ContDiffOn ℝ (((r₂ + 11 : ℕ) : ℕ∞) : WithTop ℕ∞) w1_init (cylH4 v_lo v_hi))
    (w2_init : Vec4 → ℝ) :
    doubleNullCubicCollarJet4 hS₁ hw1₁ w2_init = doubleNullCubicCollarJet4 hS₂ hw1₂ w2_init := by
  have hSeq : hS₁ = hS₂ := Subsingleton.elim _ _
  subst hSeq
  unfold doubleNullCubicCollarJet4 collarW2 collarQ3
  rfl

private lemma unitKerrCubicCollarJet_compat (b : ℝ) (hb : |b| < 1)
    {w1_init : Bool → Vec4 → ℝ}
    (hw1_cd : ∀ c : Bool,
      ContDiffOn ℝ (((20 + 11 : ℕ) : ℕ∞) : WithTop ℕ∞) (w1_init c) (cylH4 0 2))
    (hw1_ht : ∀ (c : Bool), ∀ w ∈ cylH4 0 2, w 0 = 0 → w 1 = 1 →
      w1_init c (halfTurnPolar4 w) = w1_init c w)
    (hw1_st : ∀ w ∈ annulusCylH4 0 2 (1 / 4 : ℝ), w 0 = 0 → w 1 = 1 →
      w1_init true w = w1_init false (stereoTransition4 w)) :
    let J_out := fun c => doubleNullCubicCollarJet4 (r := 20)
      (horizonOutgoingSliceData4 (by norm_num : (1 : ℝ) ∈ Ioo (0 : ℝ) 2) zero_lt_one
        (le_of_lt (abs_unitKerrSpin_lt_one hb)) c)
      (hw1_cd c) (fun _ => 0)
    (∀ c : Bool,
      JetDataProjInvOn4 (cylH4 0 2) (J_out c) ∧
      JetDataEqOn4 (cylH4 (1 / 2 : ℝ) (3 / 2 : ℝ))
        (J_out c) (halfTurnJetData4 (J_out c))) ∧
    JetDataEqOn4 (annulusCylH4 (1 / 2 : ℝ) (3 / 2 : ℝ) (1 / 4 : ℝ))
      (J_out true) (stereoPullbackJetData4 (J_out false)) := by
  intro J_out
  have hv₁_mem : (1 : ℝ) ∈ Ioo (0 : ℝ) 2 := by norm_num
  have hδ : (0 : ℝ) < 1 / 2 := by norm_num
  have hlo : (0 : ℝ) ≤ 1 - 1 / 2 := by norm_num
  have hhi : (1 : ℝ) + 1 / 2 ≤ 2 := by norm_num
  have ha_le : |unitKerrSpin b| ≤ 1 := le_of_lt (abs_unitKerrSpin_lt_one hb)
  have hsub_half : cylH4 ((1 : ℝ) - 1 / 2) (1 + 1 / 2) ⊆ cylH4 0 2 := fun w hw =>
    ⟨⟨by linarith [hw.1.1], by linarith [hw.1.2]⟩, hw.2⟩
  have hspec := horizonCollarEnd_spec (k := 20) (by omega)
    (v_lo := 0) (v_hi := 2) (v_lo' := 0) (v_hi' := 2) (v₃ := 1) (δ := 1 / 2)
    hδ hlo hhi hlo hhi zero_lt_one ha_le
    (w1_init := w1_init) (w2_init := fun _ _ => 0)
    hw1_cd (fun _ => contDiffOn_const)
    hw1_ht (fun _ _ _ _ _ => rfl)
    hw1_st (fun _ _ _ _ => rfl)
  dsimp only at hspec
  let hS := fun c => horizonOutgoingSliceData4 hv₁_mem zero_lt_one ha_le c
  obtain ⟨hcd, hht, hst, _, _⟩ := hspec
  let I_H : Bool → VacuumJetInitialData4 := fun c =>
    { Ω₀ := (J_out c).Ω₀, g22 := (J_out c).g22, g23 := (J_out c).g23, g33 := (J_out c).g33,
      b12_init := (J_out c).b12, b13_init := (J_out c).b13,
      k22_init := (J_out c).k22, k23_init := (J_out c).k23, k33_init := (J_out c).k33,
      w1_init := (J_out c).w1, h22_init := (J_out c).h22, h23_init := (J_out c).h23,
      w2_init := (J_out c).w2 }
  have hI_cd : ∀ c : Bool, VacuumJetInitialContDiffOn4 20 0 2 (I_H c) := fun c => by
    have hJe : JetDataContDiffOn4 20 0 2 (J_out c) := (hcd c).2.1.of_le (by omega)
    exact ⟨hJe.hΩ₀, hJe.hg22, hJe.hg23, hJe.hg33, hJe.hb12, hJe.hb13,
      hJe.hk22, hJe.hk23, hJe.hk33, hJe.hw1, hJe.hh22, hJe.hh23, hJe.hw2⟩
  have hΩ0_pos : ∀ (c : Bool), ∀ w ∈ cylH4 0 2, 0 < (I_H c).Ω₀ w := fun _ w _ =>
    collarOmega0_pos 1 (kerrSurfaceGravity 1 (unitKerrSpin b)) (projH4 w)
  have hg220_pos : ∀ (c : Bool), ∀ w ∈ cylH4 0 2, 0 < (I_H c).g22 w := fun c w hw =>
    (hS c).g22_pos (projH4 w) (projH4_mem_cylH4.mpr hw)
  have hdet0_pos : ∀ (c : Bool), ∀ w ∈ cylH4 0 2,
      0 < (I_H c).g22 w * (I_H c).g33 w - ((I_H c).g23 w) ^ 2 := fun c w hw =>
    (hS c).det0_pos (projH4 w) (projH4_mem_cylH4.mpr hw)
  have hRay : ∀ (c : Bool), ∀ w ∈ cylH4 0 2, w 0 = 0 →
      ricci4 (jetDoubleNullMetric4 (solveVacuumStage0 (I_H c))) w 1 1 = 0 := by
    intro c w hw hw0
    have hJe_2 : JetDataContDiffOn4 2 0 2 (J_out c) := (hcd c).2.1.of_le (by omega)
    have hst0_eq : solveVacuumStage0 (I_H c) = (J_out c).toStage0 := by
      dsimp [solveVacuumStage0, stage0JetData4, I_H, J_out, doubleNullCubicCollarJet4,
        DoubleNullJetData4.toStage0]
      congr <;> ext z <;> try simp [collarG22, collarG23, collarG33, projH4_idem]
    have hw1_3 : ContDiffOn ℝ (((3 + 11 : ℕ) : ℕ∞) : WithTop ℕ∞) (w1_init c) (cylH4 0 2) :=
      (hw1_cd c).of_le (by norm_cast)
    rw [hst0_eq, ricci4_toStage0_one_one_eq hJe_2 (hΩ0_pos c) (hg220_pos c) (hdet0_pos c) hw hw0]
    change ricci4 (jetDoubleNullMetric4
        (doubleNullCubicCollarJet4 (r := 20) (hS c) (hw1_cd c) (fun _ => 0))) w 1 1 = 0
    rw [doubleNullCubicCollarJet4_r_irrel (hS c) (hS c) (hw1_cd c) hw1_3 (fun _ => 0)]
    exact doubleNullCubicCollarJet4_ricci_zero_on_H (hS c)
      hw1_3 (w2_init := fun _ => 0) contDiffOn_const hw hw0 1 1
  have hvac_ex : ∃ J_vac : Bool → DoubleNullJetData4,
      (∀ c : Bool, JetDataContDiffOn4 3 0 2 (J_vac c)) ∧
      (∀ (c : Bool), ∀ w ∈ cylH4 0 2, 0 < (J_vac c).Ω₀ w) ∧
      (∀ (c : Bool), ∀ w ∈ cylH4 0 2, 0 < (J_vac c).g22 w) ∧
      (∀ (c : Bool), ∀ w ∈ cylH4 0 2,
        0 < (J_vac c).g22 w * (J_vac c).g33 w - ((J_vac c).g23 w) ^ 2) ∧
      (∀ c : Bool, JetDataProjInvOn4 (cylH4 0 2) (J_vac c)) ∧
      (∀ (c : Bool), ∀ z ∈ cylH4 0 2, z 0 = 0 →
        ∀ μ ν : Fin 4, ricci4 (jetDoubleNullMetric4 (J_vac c)) z μ ν = 0) ∧
      (∀ (c : Bool), ∀ z ∈ cylH4 0 2, z 0 = 0 →
        ∀ μ ν : Fin 4, pderiv4 0 (fun u => ricci4 (jetDoubleNullMetric4 (J_vac c)) u μ ν) z = 0) ∧
      (∀ (c : Bool), ∀ w ∈ cylH4 0 2,
        (J_vac c).Ω₀ w = (J_out c).Ω₀ w ∧ (J_vac c).g22 w = (J_out c).g22 w ∧
        (J_vac c).g23 w = (J_out c).g23 w ∧ (J_vac c).g33 w = (J_out c).g33 w) ∧
      (∀ (c : Bool), ∀ w ∈ cylH4 0 2, w 0 = 0 → w 1 = 1 →
        (J_vac c).b12 w = (J_out c).b12 w ∧ (J_vac c).b13 w = (J_out c).b13 w ∧
        (J_vac c).k22 w = (J_out c).k22 w ∧ (J_vac c).k23 w = (J_out c).k23 w ∧
        (J_vac c).k33 w = (J_out c).k33 w ∧ (J_vac c).w1 w = (J_out c).w1 w ∧
        (J_vac c).h22 w = (J_out c).h22 w ∧ (J_vac c).h23 w = (J_out c).h23 w ∧
        (J_vac c).w2 w = (J_out c).w2 w) := by
    refine ⟨fun c => solveDoubleNullVacuumJet hv₁_mem (I_H c) (hI_cd c)
      (hΩ0_pos c) (hg220_pos c) (hdet0_pos c), ?_⟩
    have hs := fun c => solveDoubleNullVacuumJet_spec (r := 3) (by omega) hv₁_mem
      (I_H c) (hI_cd c) (hΩ0_pos c) (hg220_pos c) (hdet0_pos c) (hRay c)
    refine ⟨fun c => (hs c).1,
      fun c w hw => by rw [((hs c).2.1 w).1]; exact hΩ0_pos c _ (projH4_mem_cylH4.mpr hw),
      fun c w hw => by rw [((hs c).2.1 w).2.1]; exact hg220_pos c _ (projH4_mem_cylH4.mpr hw),
      fun c w hw => by
        obtain ⟨_, e2, e3, e4⟩ := (hs c).2.1 w
        rw [e2, e3, e4]; exact hdet0_pos c _ (projH4_mem_cylH4.mpr hw),
      fun c w _ => by
        obtain ⟨e1, e2, e3, e4⟩ := (hs c).2.1 w
        obtain ⟨e1', e2', e3', e4'⟩ := (hs c).2.1 (projH4 w)
        rw [projH4_idem] at e1' e2' e3' e4'
        obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15⟩ :=
          (hs c).2.2.1 w
        exact ⟨e1'.trans e1.symm, e2'.trans e2.symm, e3'.trans e3.symm, e4'.trans e4.symm,
          f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15⟩,
      fun c => (hs c).2.2.2.2.1,
      fun c z hz hz0 μ ν => by
        have hc := (hs c).2.2.2.2.2 z hz hz0 0 μ ν
        unfold covDerivRicci4 at hc
        simp only [(hs c).2.2.2.2.1 z hz hz0, mul_zero, Finset.sum_const_zero, sub_zero] at hc
        exact hc,
      fun c w hw => by
        obtain ⟨e1, e2, e3, e4⟩ := (hs c).2.1 w
        obtain ⟨p1, p2, p3, p4, _⟩ := (hcd c).2.2 w hw
        exact ⟨e1.trans p1, e2.trans p2, e3.trans p3, e4.trans p4⟩,
      fun c w hw hw0 hw1 => (hs c).2.2.2.1 w hw hw0 hw1⟩
  rcases hvac_ex with ⟨J_vac, hJ_3, hΩ_v, hg22_v, hdet_v, hproj_v, hRic_v, hdRic_v,
    hst0_agree, hinit_agree⟩
  have heq6 : ∀ c : Bool,
      JetDataEqOnStage6_4 (cylH4 ((1 : ℝ) - 1 / 2) (1 + 1 / 2)) (J_vac c) (J_out c) :=
    fun c =>
      (doubleNullCubicCollar_twoJet_match (k := 20) (by omega)
        hδ hlo hhi hlo hhi (hS c)
        (hw1_cd c) (w2_init := fun _ => 0) contDiffOn_const
        (hJ_3 c) (hΩ_v c) (hg22_v c) (hdet_v c) (hproj_v c)
        (hRic_v c)
        (fun w hw hw0 => ⟨hdRic_v c w hw hw0 2 2, hdRic_v c w hw hw0 2 3, hdRic_v c w hw hw0 0 1⟩)
        (fun w hw => hst0_agree c w (hsub_half hw))
        (fun w hw hw0 hw1 => hinit_agree c w (hsub_half hw) hw0 hw1)).2.1
  have hproj_out : ∀ c : Bool, JetDataProjInvOn4 (cylH4 0 2) (J_out c) := fun c => (hcd c).2.2
  have hb32_out : ∀ c : Bool, (J_out c).b32 = fun _ => 0 := fun _ => rfl
  have hb33_out : ∀ c : Bool, (J_out c).b33 = fun _ => 0 := fun _ => rfl
  have htau3_out : ∀ c : Bool, (J_out c).tau3 = fun _ => 0 := fun _ => rfl
  clear I_H hI_cd hΩ0_pos hg220_pos hdet0_pos hRay hcd
  have hht_vac : ∀ c : Bool, JetDataEqOn4 (cylH4 0 2) (halfTurnJetData4 (J_vac c)) (J_vac c) :=
    fun c =>
      (halfTurnPolar4_invariant_of_vacuum_jet hv₁_mem (hJ_3 c) (hΩ_v c) (hg22_v c) (hdet_v c)
        (hproj_v c)
        (fun w hw => by
          have hw' := halfTurnPolar4_mem_cylH4.mpr hw
          obtain ⟨a1, a2, a3, a4⟩ := hst0_agree c w hw
          obtain ⟨b1, b2, b3, b4⟩ := hst0_agree c (halfTurnPolar4 w) hw'
          obtain ⟨c1, c2, c3, c4⟩ := (hht c).1 w hw
          exact ⟨b1.trans (c1.trans a1.symm), b2.trans (c2.trans a2.symm),
            b3.trans (c3.trans a3.symm), b4.trans (c4.trans a4.symm)⟩)
        (fun w hw hw0 hw1 => by
          have hw' := halfTurnPolar4_mem_cylH4.mpr hw
          have hw'0 : (halfTurnPolar4 w) 0 = 0 := by simp [halfTurnPolar4, hw0]
          have hw'1 : (halfTurnPolar4 w) 1 = 1 := by simp [halfTurnPolar4, hw1]
          obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9⟩ := hinit_agree c w hw hw0 hw1
          obtain ⟨j1, j2, j3, j4, j5, j6, j7, j8, j9⟩ :=
            hinit_agree c (halfTurnPolar4 w) hw' hw'0 hw'1
          obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9⟩ := (hht c).2 w hw hw0 hw1
          exact ⟨by linarith only [i1, j1, t1], by linarith only [i2, j2, t2],
            j3.trans (t3.trans i3.symm), j4.trans (t4.trans i4.symm), j5.trans (t5.trans i5.symm),
            j6.trans (t6.trans i6.symm), j7.trans (t7.trans i7.symm), j8.trans (t8.trans i8.symm),
            j9.trans (t9.trans i9.symm)⟩)
        (hRic_v c) (hdRic_v c)).1
  have hst_vac : JetDataEqOn4 (annulusCylH4 0 2 (1 / 4 : ℝ))
      (J_vac true) (stereoPullbackJetData4 (J_vac false)) :=
    (stereoTransition4_compat_of_vacuum_jets hv₁_mem (hJ_3 true) (hJ_3 false)
      (hΩ_v true) (hg22_v true) (hdet_v true) (hΩ_v false) (hg22_v false) (hdet_v false)
      (hproj_v true) (hproj_v false)
      (fun w hw => by
        have hw_c := hw.1
        have hSw_c := (stereoTransition4_mem_cylH4_of_annulus hw).1
        obtain ⟨a1, a2, a3, a4⟩ := hst0_agree true w hw_c
        obtain ⟨b1, b2, b3, b4⟩ := hst0_agree false (stereoTransition4 w) hSw_c
        obtain ⟨c1, c2, c3, c4⟩ := hst.1 w hw
        dsimp [stereoPullbackJetData4, stereoPullSym22, stereoPullSym23, stereoPullSym33]
          at c1 c2 c3 c4 ⊢
        exact ⟨a1.trans (c1.trans b1.symm),
          a2.trans (c2.trans (by rw [← b2, ← b3, ← b4])),
          a3.trans (c3.trans (by rw [← b2, ← b3, ← b4])),
          a4.trans (c4.trans (by rw [← b2, ← b3, ← b4]))⟩)
      (fun w hw hw0 hw1 => by
        have hw_c := hw.1
        have hSw_c := (stereoTransition4_mem_cylH4_of_annulus hw).1
        have hSw_δ : stereoTransition4 w ∈ cylH4 ((1 : ℝ) - 1 / 2) (1 + 1 / 2) :=
          ⟨⟨by simp [stereoTransition4, hw1], by simp [stereoTransition4, hw1]⟩, hSw_c.2⟩
        obtain ⟨iN1, iN2, iN3, iN4, iN5, iN6, iN7, iN8, iN9⟩ := hinit_agree true w hw_c hw0 hw1
        obtain ⟨iS1, iS2, iS3, iS4, iS5, iS6, iS7, iS8, iS9⟩ :=
          hinit_agree false (stereoTransition4 w) hSw_c
            (by simp [stereoTransition4, hw0]) (by simp [stereoTransition4, hw1])
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, e15, _⟩ :=
          heq6 false (stereoTransition4 w) hSw_δ
        obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9⟩ := hst.2 w hw hw0 hw1
        dsimp [stereoPullbackJetData4, stereoPullSym22, stereoPullSym23, stereoPullSym33,
          stereoPullVec2, stereoPullVec3] at s1 s2 s3 s4 s5 s6 s7 s8 s9 ⊢
        exact ⟨iN1.trans (s1.trans (by rw [← iS1, ← iS2])),
          iN2.trans (s2.trans (by rw [← iS1, ← iS2])),
          iN3.trans (s3.trans (by rw [← iS3, ← iS4, ← iS5])),
          iN4.trans (s4.trans (by rw [← iS3, ← iS4, ← iS5])),
          iN5.trans (s5.trans (by rw [← iS3, ← iS4, ← iS5])),
          iN6.trans (s6.trans iS6.symm),
          iN7.trans (s7.trans (by rw [← iS7, ← iS8, ← e15])),
          iN8.trans (s8.trans (by rw [← iS7, ← iS8, ← e15])),
          iN9.trans (s9.trans iS9.symm)⟩)
      (hRic_v true) (hRic_v false) (hdRic_v true) (hdRic_v false)).1
  have hdom_eq : cylH4 ((1 : ℝ) - 1 / 2) (1 + 1 / 2) = cylH4 (1 / 2 : ℝ) (3 / 2 : ℝ) := by
    norm_num
  refine ⟨fun c => ⟨hproj_out c, ?_⟩, ?_⟩
  · intro z hz
    have hz' : z ∈ cylH4 ((1 : ℝ) - 1 / 2) (1 + 1 / 2) := by rwa [hdom_eq]
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩ :=
      heq6 c z hz'
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16⟩ :=
      heq6 c (halfTurnPolar4 z) (halfTurnPolar4_mem_cylH4.mpr hz')
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, _, _, _⟩ :=
      hht_vac c z (hsub_half hz')
    dsimp [halfTurnJetData4] at c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 ⊢
    exact ⟨a1.symm.trans (c1.symm.trans b1),
      a2.symm.trans (c2.symm.trans b2),
      a3.symm.trans (c3.symm.trans b3),
      a4.symm.trans (c4.symm.trans b4),
      by linarith only [a5, b5, c5],
      by linarith only [a6, b6, c6],
      a7.symm.trans (c7.symm.trans b7),
      a8.symm.trans (c8.symm.trans b8),
      a9.symm.trans (c9.symm.trans b9),
      a10.symm.trans (c10.symm.trans b10),
      by linarith only [a11, b11, c11],
      by linarith only [a12, b12, c12],
      a13.symm.trans (c13.symm.trans b13),
      a14.symm.trans (c14.symm.trans b14),
      a15.symm.trans (c15.symm.trans b15),
      a16.symm.trans (c16.symm.trans b16),
      by simp [hb32_out c], by simp [hb33_out c], by simp [htau3_out c]⟩
  · intro z hz
    have hz_ann : z ∈ annulusCylH4 ((1 : ℝ) - 1 / 2) (1 + 1 / 2) (1 / 4 : ℝ) :=
      ⟨by rw [hdom_eq]; exact hz.1, hz.2⟩
    have hsz_cyl := (stereoTransition4_mem_cylH4_of_annulus hz_ann).1
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩ :=
      heq6 true z hz_ann.1
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16⟩ :=
      heq6 false (stereoTransition4 z) hsz_cyl
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, _, _, _⟩ :=
      hst_vac z ⟨hsub_half hz_ann.1, hz.2⟩
    dsimp [stereoPullbackJetData4, stereoPullSym22, stereoPullSym23, stereoPullSym33,
      stereoPullVec2, stereoPullVec3] at c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 ⊢
    exact ⟨a1.symm.trans (c1.trans b1),
      a2.symm.trans (c2.trans (by rw [b2, b3, b4])),
      a3.symm.trans (c3.trans (by rw [b2, b3, b4])),
      a4.symm.trans (c4.trans (by rw [b2, b3, b4])),
      a5.symm.trans (c5.trans (by rw [b5, b6])),
      a6.symm.trans (c6.trans (by rw [b5, b6])),
      a7.symm.trans (c7.trans (by rw [b7, b8, b9])),
      a8.symm.trans (c8.trans (by rw [b7, b8, b9])),
      a9.symm.trans (c9.trans (by rw [b7, b8, b9])),
      a10.symm.trans (c10.trans b10),
      a11.symm.trans (c11.trans (by rw [b11, b12])),
      a12.symm.trans (c12.trans (by rw [b11, b12])),
      a13.symm.trans (c13.trans (by rw [b13, b14, b15])),
      a14.symm.trans (c14.trans (by rw [b13, b14, b15])),
      a15.symm.trans (c15.trans (by rw [b13, b14, b15])),
      a16.symm.trans (c16.trans b16),
      by simp [hb32_out false, hb33_out false, hb32_out true],
      by simp [hb32_out false, hb33_out false, hb33_out true],
      by simp [htau3_out false, htau3_out true]⟩

private lemma jetDataEqOn4_toStage2_halfTurn {W : Set Vec4} {J : DoubleNullJetData4}
    (h : JetDataEqOn4 W J (halfTurnJetData4 J)) :
    JetDataEqOn4 W J.toStage2 (halfTurnJetData4 J.toStage2) := by
  intro z hz
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, _⟩ := h z hz
  exact ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9,
    rfl, by simp [DoubleNullJetData4.toStage2, halfTurnJetData4],
    by simp [DoubleNullJetData4.toStage2, halfTurnJetData4], rfl, rfl, rfl, rfl,
    by simp [DoubleNullJetData4.toStage2, halfTurnJetData4],
    by simp [DoubleNullJetData4.toStage2, halfTurnJetData4], rfl⟩

lemma jetDataEqOn4_toStage2_stereoPullback {W : Set Vec4} {J_N J_S : DoubleNullJetData4}
    (h : JetDataEqOn4 W J_N (stereoPullbackJetData4 J_S)) :
    JetDataEqOn4 W J_N.toStage2 (stereoPullbackJetData4 J_S.toStage2) := by
  intro z hz
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, _⟩ := h z hz
  exact ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9,
    rfl, by simp [DoubleNullJetData4.toStage2, stereoPullbackJetData4, stereoPullVec2],
    by simp [DoubleNullJetData4.toStage2, stereoPullbackJetData4, stereoPullVec3],
    by simp [DoubleNullJetData4.toStage2, stereoPullbackJetData4, stereoPullSym22],
    by simp [DoubleNullJetData4.toStage2, stereoPullbackJetData4, stereoPullSym23],
    by simp [DoubleNullJetData4.toStage2, stereoPullbackJetData4, stereoPullSym33],
    rfl, by simp [DoubleNullJetData4.toStage2, stereoPullbackJetData4, stereoPullVec2],
    by simp [DoubleNullJetData4.toStage2, stereoPullbackJetData4, stereoPullVec3], rfl⟩

/-- Exact `halfTurnPolar4` invariance and `stereoTransition4` North-South compatibility of
`unitKerrVacJet b hb c` across `cylH4 (1 / 2) (3 / 2)`. -/
theorem unitKerrVacJet_compat (b : ℝ) (hb : |b| < 1) :
    (∀ c : Bool,
      JetDataProjInvOn4 (cylH4 0 2) (unitKerrVacJet b hb c) ∧
      JetDataEqOn4 (cylH4 (1 / 2 : ℝ) (3 / 2 : ℝ))
        (unitKerrVacJet b hb c) (halfTurnJetData4 (unitKerrVacJet b hb c))) ∧
    JetDataEqOn4 (annulusCylH4 (1 / 2 : ℝ) (3 / 2 : ℝ) (1 / 4 : ℝ))
      (unitKerrVacJet b hb true) (stereoPullbackJetData4 (unitKerrVacJet b hb false)) := by
  obtain ⟨h0_ht, h0_st⟩ := unitKerrCubicCollarJet_compat b hb
    (w1_init := fun _ _ => 0) (fun _ => contDiffOn_const)
    (fun _ _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
  dsimp only at h0_ht h0_st
  have h0_eq : ∀ c : Bool,
      doubleNullCubicCollarJet4 (r := 20)
        (horizonOutgoingSliceData4 (by norm_num : (1 : ℝ) ∈ Ioo (0 : ℝ) 2) zero_lt_one
          (le_of_lt (abs_unitKerrSpin_lt_one hb)) c)
        (w1_init := fun _ => 0) contDiffOn_const (fun _ => 0) = unitKerrZeroWJet b hb c :=
    fun c => doubleNullCubicCollarJet4_r_irrel _ _ _ _ _
  simp_rw [h0_eq] at h0_ht h0_st
  -- Deduce `halfTurn` invariance and `stereoTransition` compatibility of `unitKerrStatW1Init` at `v = 1`:
  have hw1_ht : ∀ (c : Bool), ∀ w ∈ cylH4 0 2, w 0 = 0 → w 1 = 1 →
      unitKerrStatW1Init b hb c (halfTurnPolar4 w) = unitKerrStatW1Init b hb c w := by
    intro c w hw hw0 hw1
    let Wc := cylH4 (1 / 2 : ℝ) (3 / 2 : ℝ)
    have hWc_open : IsOpen Wc := isOpen_cylH4 _ _
    have hw_Wc : w ∈ Wc := ⟨⟨by rw [hw1]; norm_num, by rw [hw1]; norm_num⟩, hw.2⟩
    let J₀c := (unitKerrZeroWJet b hb c).toStage2
    obtain ⟨hU_open, hH_mem, hM_cd, hM_det⟩ := contDiffOn_unitKerrZeroWJet_toStage2 b hb c
    let U' := Wc ∩ jetDoubleNullDomain4 0 2 J₀c
    have hU'_open : IsOpen U' := hWc_open.inter hU_open
    have hw_U' : w ∈ U' := ⟨hw_Wc, hH_mem w hw hw0⟩
    have hpb : ∀ y ∈ U',
        jetDoubleNullMetric4 J₀c y =
          pullbackSym2_4 halfTurnPolar4 (jetDoubleNullMetric4 J₀c) y := by
      intro y hy
      rw [pullback_halfTurnPolar4_jetDoubleNullMetric4_eq]
      exact jetDoubleNullMetric4_eq_on_of_jetDataEqOn4 (W := Wc)
        (fun z hz => by simpa [Wc, cylH4, projH4_eq_mkVec4] using hz)
        (jetDataEqOn4_toStage2_halfTurn (h0_ht c).2) y hy.1
    let U'' := {y ∈ U' | halfTurnPolar4 y ∈ jetDoubleNullDomain4 0 2 J₀c}
    have hht_cd3 : ContDiff ℝ 3 halfTurnPolar4 := contDiff_halfTurnPolar4
    have h2_le_sm : (2 : WithTop ℕ∞) ≤ smoothOrder := WithTop.coe_le_coe.mpr le_top
    have hU''_open : IsOpen U'' :=
      hU'_open.inter (hU_open.preimage hht_cd3.continuous)
    have hw_U'' : w ∈ U'' :=
      ⟨hw_U', hH_mem (halfTurnPolar4 w) (halfTurnPolar4_mem_cylH4.mpr hw)
        (by simp [halfTurnPolar4, hw0])⟩
    have hric_eq : ricci4 (jetDoubleNullMetric4 J₀c) w 0 1 =
        ricci4 (jetDoubleNullMetric4 J₀c) (halfTurnPolar4 w) 0 1 := by
      have hp1 := (ricci4_and_pderiv4_eq_on_open hU''_open
        (fun y hy => hpb y hy.1)).1 w hw_U'' 0 1
      rw [hp1, ricci4_pullback_on hU''_open hU_open (fun _ hy => hy.2)
        hht_cd3.contDiffOn
        (fun p q => ((hM_cd p q).of_le h2_le_sm).mono fun _ hz => hz.1)
        (fun z hz => (isLorentzian_jetDoubleNullMetric4
          (fun _ _ => collarOmega0_pos _ _ _) z hz).isSymm)
        hw_U''
        (by rw [det_jacobianMat4_halfTurnPolar4]; exact isUnit_one)
        (isUnit_iff_ne_zero.mpr (hM_det _ hw_U''.2)) 0 1]
      rw [jacobianMat4_halfTurnPolar4 w]
      simp [Fin.sum_univ_four]; rfl
    unfold unitKerrStatW1Init
    have his_w : collarInitSlice4 1 w = w := collarInitSlice4_eq_self hw0 hw1
    have his_hw : collarInitSlice4 1 (halfTurnPolar4 w) = halfTurnPolar4 w :=
      collarInitSlice4_eq_self (by simp [halfTurnPolar4, hw0]) (by simp [halfTurnPolar4, hw1])
    rw [his_w, his_hw, hric_eq]
  have hw1_st : ∀ w ∈ annulusCylH4 0 2 (1 / 4 : ℝ), w 0 = 0 → w 1 = 1 →
      unitKerrStatW1Init b hb true w = unitKerrStatW1Init b hb false (stereoTransition4 w) := by
    intro w hw hw0 hw1
    let Wa := annulusCylH4 (1 / 2 : ℝ) (3 / 2 : ℝ) (1 / 4 : ℝ)
    have hWa_open : IsOpen Wa := isOpen_annulusCylH4 _ _ _
    have hw_Wa : w ∈ Wa := ⟨⟨⟨by rw [hw1]; norm_num, by rw [hw1]; norm_num⟩, hw.1.2⟩, hw.2⟩
    let J₀N := (unitKerrZeroWJet b hb true).toStage2
    let J₀S := (unitKerrZeroWJet b hb false).toStage2
    obtain ⟨hUN_open, hHN_mem, hMN_cd, hMN_det⟩ := contDiffOn_unitKerrZeroWJet_toStage2 b hb true
    obtain ⟨hUS_open, hHS_mem, hMS_cd, hMS_det⟩ := contDiffOn_unitKerrZeroWJet_toStage2 b hb false
    have hρ_ne : ∀ y ∈ Wa, (y 2) ^ 2 + (y 3) ^ 2 ≠ 0 := fun y hy => ne_of_gt (by linarith [hy.2])
    let U' := {y ∈ Wa ∩ jetDoubleNullDomain4 0 2 J₀N |
      stereoTransition4 y ∈ jetDoubleNullDomain4 0 2 J₀S}
    have hU'_open : IsOpen U' := by
      rw [isOpen_iff_mem_nhds]
      rintro y ⟨⟨hyWa, hyN⟩, hyS⟩
      have hst_cont : ContinuousAt stereoTransition4 y :=
        (contDiffOn_stereoTransition4 (r := (1 : WithTop ℕ∞)).continuousOn).continuousAt
          ((isOpen_ne_fun (((coordCLM4 2).continuous.pow 2).add ((coordCLM4 3).continuous.pow 2))
            continuous_const).mem_nhds (hρ_ne y hyWa))
      exact Filter.inter_mem
        (Filter.inter_mem (hWa_open.mem_nhds hyWa) (hUN_open.mem_nhds hyN))
        (hst_cont.preimage_mem_nhds (hUS_open.mem_nhds hyS))
    have hsw_cyl : stereoTransition4 w ∈ cylH4 0 2 :=
      (stereoTransition4_mem_cylH4_of_annulus hw).1
    have hw_U' : w ∈ U' :=
      ⟨⟨hw_Wa, hHN_mem w hw.1 hw0⟩,
       hHS_mem (stereoTransition4 w) hsw_cyl (by simp [stereoTransition4, hw0])⟩
    have hpb : ∀ y ∈ U',
        jetDoubleNullMetric4 J₀N y =
          pullbackSym2_4 stereoTransition4 (jetDoubleNullMetric4 J₀S) y := by
      intro y hy
      rw [pullback_stereoTransition4_jetDoubleNullMetric4_eq _ (hρ_ne y hy.1.1)]
      exact jetDoubleNullMetric4_eq_on_of_jetDataEqOn4 (W := Wa)
        (fun z hz => ⟨by simpa [cylH4, projH4_eq_mkVec4] using hz.1,
          by simpa [projH4_eq_mkVec4] using hz.2⟩)
        (jetDataEqOn4_toStage2_stereoPullback h0_st) y hy.1.1
    have h2_le_sm : (2 : WithTop ℕ∞) ≤ smoothOrder := WithTop.coe_le_coe.mpr le_top
    have hric_eq : ricci4 (jetDoubleNullMetric4 J₀N) w 0 1 =
        ricci4 (jetDoubleNullMetric4 J₀S) (stereoTransition4 w) 0 1 := by
      have hp1 := (ricci4_and_pderiv4_eq_on_open hU'_open hpb).1 w hw_U' 0 1
      rw [hp1, ricci4_pullback_on hU'_open hUS_open (fun _ hy => hy.2)
        ((contDiffOn_stereoTransition4 (r := (3 : WithTop ℕ∞))).mono
          fun y (hy : y ∈ U') => hρ_ne y hy.1.1)
        (fun p q => ((hMS_cd p q).of_le h2_le_sm).mono fun _ hz => hz.1)
        (fun z hz => (isLorentzian_jetDoubleNullMetric4
          (fun _ _ => collarOmega0_pos _ _ _) z hz).isSymm)
        hw_U'
        (isUnit_iff_ne_zero.mpr (by
          rw [det_jacobianMat4_stereoTransition4 (hρ_ne w hw_Wa)]
          exact div_ne_zero (by norm_num) (pow_ne_zero 2 (hρ_ne w hw_Wa))))
        (isUnit_iff_ne_zero.mpr (hMS_det _ hw_U'.2)) 0 1]
      rw [jacobianMat4_stereoTransition4 (hρ_ne w hw_Wa)]
      simp [Fin.sum_univ_four]; rfl
    unfold unitKerrStatW1Init
    have his_w : collarInitSlice4 1 w = w := collarInitSlice4_eq_self hw0 hw1
    have his_sw : collarInitSlice4 1 (stereoTransition4 w) = stereoTransition4 w :=
      collarInitSlice4_eq_self (by simp [stereoTransition4, hw0])
        (by simp [stereoTransition4, hw1])
    rw [his_w, his_sw, hric_eq]
  have hw1_cd20 : ∀ c : Bool,
      ContDiffOn ℝ (((20 + 11 : ℕ) : ℕ∞) : WithTop ℕ∞) (unitKerrStatW1Init b hb c) (cylH4 0 2) :=
    fun c => (contDiffOn_unitKerrStatW1Init b hb c).of_le (WithTop.coe_le_coe.mpr le_top)
  have hres := unitKerrCubicCollarJet_compat b hb hw1_cd20 hw1_ht hw1_st
  dsimp only at hres
  have h_eq : ∀ c : Bool,
      doubleNullCubicCollarJet4 (r := 20)
        (horizonOutgoingSliceData4 (by norm_num : (1 : ℝ) ∈ Ioo (0 : ℝ) 2) zero_lt_one
          (le_of_lt (abs_unitKerrSpin_lt_one hb)) c)
        (hw1_cd20 c) (fun _ => 0) = unitKerrVacJet b hb c :=
    fun c => doubleNullCubicCollarJet4_r_irrel _ _ _ _ _
  simp_rw [h_eq] at hres
  exact hres

/-- 9-scalar `Sym2Killing` synthesis `F(L_a, L_d)` from planar covariant symmetric 2-tensor
components `(F22, F23, F33)` in stereographic chart `c`. -/
def killingChartOfPlanar (c : Bool) (F22 F23 F33 : Pt2 → ℝ) (a d : Fin 3) (p : Pt2) : ℝ :=
  killVecX c a p * killVecX c d p * F22 p +
    (killVecX c a p * killVecY c d p + killVecY c a p * killVecX c d p) * F23 p +
    killVecY c a p * killVecY c d p * F33 p

/-- Planar `(2, 2)` component extraction from a 9-scalar `Sym2Killing` chart family `T`. -/
def planar22OfKilling (c : Bool) (T : Fin 3 → Fin 3 → Pt2 → ℝ) (p : Pt2) : ℝ :=
  (16 / (1 + normSq2 p) ^ 4) *
    ∑ a : Fin 3, ∑ d : Fin 3, killVecX c a p * killVecX c d p * T a d p

/-- Planar `(2, 3)` component extraction from a 9-scalar `Sym2Killing` chart family `T`. -/
def planar23OfKilling (c : Bool) (T : Fin 3 → Fin 3 → Pt2 → ℝ) (p : Pt2) : ℝ :=
  (16 / (1 + normSq2 p) ^ 4) *
    ∑ a : Fin 3, ∑ d : Fin 3,
      (1 / 2 : ℝ) * (killVecX c a p * killVecY c d p + killVecY c a p * killVecX c d p) * T a d p

/-- Planar `(3, 3)` component extraction from a 9-scalar `Sym2Killing` chart family `T`. -/
def planar33OfKilling (c : Bool) (T : Fin 3 → Fin 3 → Pt2 → ℝ) (p : Pt2) : ℝ :=
  (16 / (1 + normSq2 p) ^ 4) *
    ∑ a : Fin 3, ∑ d : Fin 3, killVecY c a p * killVecY c d p * T a d p

lemma planarOfKilling_killingChartOfPlanar (c : Bool) (F22 F23 F33 : Pt2 → ℝ) (p : Pt2) :
    planar22OfKilling c (killingChartOfPlanar c F22 F23 F33) p = F22 p ∧
    planar23OfKilling c (killingChartOfPlanar c F22 F23 F33) p = F23 p ∧
    planar33OfKilling c (killingChartOfPlanar c F22 F23 F33) p = F33 p := by
  obtain ⟨hXX, hXY, hYY⟩ := sum_killVec_orthog c p
  have h1p : 1 + normSq2 p ≠ 0 := one_add_normSq2_ne_zero p
  unfold planar22OfKilling planar23OfKilling planar33OfKilling killingChartOfPlanar
  simp only [Fin.sum_univ_three] at hXX hXY hYY ⊢
  refine ⟨?_, ?_, ?_⟩
  · have h :
        killVecX c 0 p * killVecX c 0 p * (killVecX c 0 p * killVecX c 0 p * F22 p + (killVecX c 0 p * killVecY c 0 p + killVecY c 0 p * killVecX c 0 p) * F23 p + killVecY c 0 p * killVecY c 0 p * F33 p) +
        killVecX c 0 p * killVecX c 1 p * (killVecX c 0 p * killVecX c 1 p * F22 p + (killVecX c 0 p * killVecY c 1 p + killVecY c 0 p * killVecX c 1 p) * F23 p + killVecY c 0 p * killVecY c 1 p * F33 p) +
        killVecX c 0 p * killVecX c 2 p * (killVecX c 0 p * killVecX c 2 p * F22 p + (killVecX c 0 p * killVecY c 2 p + killVecY c 0 p * killVecX c 2 p) * F23 p + killVecY c 0 p * killVecY c 2 p * F33 p) +
        (killVecX c 1 p * killVecX c 0 p * (killVecX c 1 p * killVecX c 0 p * F22 p + (killVecX c 1 p * killVecY c 0 p + killVecY c 1 p * killVecX c 0 p) * F23 p + killVecY c 1 p * killVecY c 0 p * F33 p) +
         killVecX c 1 p * killVecX c 1 p * (killVecX c 1 p * killVecX c 1 p * F22 p + (killVecX c 1 p * killVecY c 1 p + killVecY c 1 p * killVecX c 1 p) * F23 p + killVecY c 1 p * killVecY c 1 p * F33 p) +
         killVecX c 1 p * killVecX c 2 p * (killVecX c 1 p * killVecX c 2 p * F22 p + (killVecX c 1 p * killVecY c 2 p + killVecY c 1 p * killVecX c 2 p) * F23 p + killVecY c 1 p * killVecY c 2 p * F33 p)) +
        (killVecX c 2 p * killVecX c 0 p * (killVecX c 2 p * killVecX c 0 p * F22 p + (killVecX c 2 p * killVecY c 0 p + killVecY c 2 p * killVecX c 0 p) * F23 p + killVecY c 2 p * killVecY c 0 p * F33 p) +
         killVecX c 2 p * killVecX c 1 p * (killVecX c 2 p * killVecX c 1 p * F22 p + (killVecX c 2 p * killVecY c 1 p + killVecY c 2 p * killVecX c 1 p) * F23 p + killVecY c 2 p * killVecY c 1 p * F33 p) +
         killVecX c 2 p * killVecX c 2 p * (killVecX c 2 p * killVecX c 2 p * F22 p + (killVecX c 2 p * killVecY c 2 p + killVecY c 2 p * killVecX c 2 p) * F23 p + killVecY c 2 p * killVecY c 2 p * F33 p)) =
        ((killVecX c 0 p) ^ 2 + (killVecX c 1 p) ^ 2 + (killVecX c 2 p) ^ 2) ^ 2 * F22 p +
        2 * ((killVecX c 0 p) ^ 2 + (killVecX c 1 p) ^ 2 + (killVecX c 2 p) ^ 2) *
          (killVecX c 0 p * killVecY c 0 p + killVecX c 1 p * killVecY c 1 p + killVecX c 2 p * killVecY c 2 p) * F23 p +
        (killVecX c 0 p * killVecY c 0 p + killVecX c 1 p * killVecY c 1 p + killVecX c 2 p * killVecY c 2 p) ^ 2 * F33 p := by ring
    rw [h, hXX, hXY]; field_simp [h1p]; ring
  · have h :
        1 / 2 * (killVecX c 0 p * killVecY c 0 p + killVecY c 0 p * killVecX c 0 p) * (killVecX c 0 p * killVecX c 0 p * F22 p + (killVecX c 0 p * killVecY c 0 p + killVecY c 0 p * killVecX c 0 p) * F23 p + killVecY c 0 p * killVecY c 0 p * F33 p) +
        1 / 2 * (killVecX c 0 p * killVecY c 1 p + killVecY c 0 p * killVecX c 1 p) * (killVecX c 0 p * killVecX c 1 p * F22 p + (killVecX c 0 p * killVecY c 1 p + killVecY c 0 p * killVecX c 1 p) * F23 p + killVecY c 0 p * killVecY c 1 p * F33 p) +
        1 / 2 * (killVecX c 0 p * killVecY c 2 p + killVecY c 0 p * killVecX c 2 p) * (killVecX c 0 p * killVecX c 2 p * F22 p + (killVecX c 0 p * killVecY c 2 p + killVecY c 0 p * killVecX c 2 p) * F23 p + killVecY c 0 p * killVecY c 2 p * F33 p) +
        (1 / 2 * (killVecX c 1 p * killVecY c 0 p + killVecY c 1 p * killVecX c 0 p) * (killVecX c 1 p * killVecX c 0 p * F22 p + (killVecX c 1 p * killVecY c 0 p + killVecY c 1 p * killVecX c 0 p) * F23 p + killVecY c 1 p * killVecY c 0 p * F33 p) +
         1 / 2 * (killVecX c 1 p * killVecY c 1 p + killVecY c 1 p * killVecX c 1 p) * (killVecX c 1 p * killVecX c 1 p * F22 p + (killVecX c 1 p * killVecY c 1 p + killVecY c 1 p * killVecX c 1 p) * F23 p + killVecY c 1 p * killVecY c 1 p * F33 p) +
         1 / 2 * (killVecX c 1 p * killVecY c 2 p + killVecY c 1 p * killVecX c 2 p) * (killVecX c 1 p * killVecX c 2 p * F22 p + (killVecX c 1 p * killVecY c 2 p + killVecY c 1 p * killVecX c 2 p) * F23 p + killVecY c 1 p * killVecY c 2 p * F33 p)) +
        (1 / 2 * (killVecX c 2 p * killVecY c 0 p + killVecY c 2 p * killVecX c 0 p) * (killVecX c 2 p * killVecX c 0 p * F22 p + (killVecX c 2 p * killVecY c 0 p + killVecY c 2 p * killVecX c 0 p) * F23 p + killVecY c 2 p * killVecY c 0 p * F33 p) +
         1 / 2 * (killVecX c 2 p * killVecY c 1 p + killVecY c 2 p * killVecX c 1 p) * (killVecX c 2 p * killVecX c 1 p * F22 p + (killVecX c 2 p * killVecY c 1 p + killVecY c 2 p * killVecX c 1 p) * F23 p + killVecY c 2 p * killVecY c 1 p * F33 p) +
         1 / 2 * (killVecX c 2 p * killVecY c 2 p + killVecY c 2 p * killVecX c 2 p) * (killVecX c 2 p * killVecX c 2 p * F22 p + (killVecX c 2 p * killVecY c 2 p + killVecY c 2 p * killVecX c 2 p) * F23 p + killVecY c 2 p * killVecY c 2 p * F33 p)) =
        ((killVecX c 0 p) ^ 2 + (killVecX c 1 p) ^ 2 + (killVecX c 2 p) ^ 2) *
          (killVecX c 0 p * killVecY c 0 p + killVecX c 1 p * killVecY c 1 p + killVecX c 2 p * killVecY c 2 p) * F22 p +
        (((killVecX c 0 p) ^ 2 + (killVecX c 1 p) ^ 2 + (killVecX c 2 p) ^ 2) *
          ((killVecY c 0 p) ^ 2 + (killVecY c 1 p) ^ 2 + (killVecY c 2 p) ^ 2) +
         (killVecX c 0 p * killVecY c 0 p + killVecX c 1 p * killVecY c 1 p + killVecX c 2 p * killVecY c 2 p) ^ 2) * F23 p +
        ((killVecY c 0 p) ^ 2 + (killVecY c 1 p) ^ 2 + (killVecY c 2 p) ^ 2) *
          (killVecX c 0 p * killVecY c 0 p + killVecX c 1 p * killVecY c 1 p + killVecX c 2 p * killVecY c 2 p) * F33 p := by ring
    rw [h, hXX, hXY, hYY]; field_simp [h1p]; ring
  · have h :
        killVecY c 0 p * killVecY c 0 p * (killVecX c 0 p * killVecX c 0 p * F22 p + (killVecX c 0 p * killVecY c 0 p + killVecY c 0 p * killVecX c 0 p) * F23 p + killVecY c 0 p * killVecY c 0 p * F33 p) +
        killVecY c 0 p * killVecY c 1 p * (killVecX c 0 p * killVecX c 1 p * F22 p + (killVecX c 0 p * killVecY c 1 p + killVecY c 0 p * killVecX c 1 p) * F23 p + killVecY c 0 p * killVecY c 1 p * F33 p) +
        killVecY c 0 p * killVecY c 2 p * (killVecX c 0 p * killVecX c 2 p * F22 p + (killVecX c 0 p * killVecY c 2 p + killVecY c 0 p * killVecX c 2 p) * F23 p + killVecY c 0 p * killVecY c 2 p * F33 p) +
        (killVecY c 1 p * killVecY c 0 p * (killVecX c 1 p * killVecX c 0 p * F22 p + (killVecX c 1 p * killVecY c 0 p + killVecY c 1 p * killVecX c 0 p) * F23 p + killVecY c 1 p * killVecY c 0 p * F33 p) +
         killVecY c 1 p * killVecY c 1 p * (killVecX c 1 p * killVecX c 1 p * F22 p + (killVecX c 1 p * killVecY c 1 p + killVecY c 1 p * killVecX c 1 p) * F23 p + killVecY c 1 p * killVecY c 1 p * F33 p) +
         killVecY c 1 p * killVecY c 2 p * (killVecX c 1 p * killVecX c 2 p * F22 p + (killVecX c 1 p * killVecY c 2 p + killVecY c 1 p * killVecX c 2 p) * F23 p + killVecY c 1 p * killVecY c 2 p * F33 p)) +
        (killVecY c 2 p * killVecY c 0 p * (killVecX c 2 p * killVecX c 0 p * F22 p + (killVecX c 2 p * killVecY c 0 p + killVecY c 2 p * killVecX c 0 p) * F23 p + killVecY c 2 p * killVecY c 0 p * F33 p) +
         killVecY c 2 p * killVecY c 1 p * (killVecX c 2 p * killVecX c 1 p * F22 p + (killVecX c 2 p * killVecY c 1 p + killVecY c 2 p * killVecX c 1 p) * F23 p + killVecY c 2 p * killVecY c 1 p * F33 p) +
         killVecY c 2 p * killVecY c 2 p * (killVecX c 2 p * killVecX c 2 p * F22 p + (killVecX c 2 p * killVecY c 2 p + killVecY c 2 p * killVecX c 2 p) * F23 p + killVecY c 2 p * killVecY c 2 p * F33 p)) =
        (killVecX c 0 p * killVecY c 0 p + killVecX c 1 p * killVecY c 1 p + killVecX c 2 p * killVecY c 2 p) ^ 2 * F22 p +
        2 * ((killVecY c 0 p) ^ 2 + (killVecY c 1 p) ^ 2 + (killVecY c 2 p) ^ 2) *
          (killVecX c 0 p * killVecY c 0 p + killVecX c 1 p * killVecY c 1 p + killVecX c 2 p * killVecY c 2 p) * F23 p +
        ((killVecY c 0 p) ^ 2 + (killVecY c 1 p) ^ 2 + (killVecY c 2 p) ^ 2) ^ 2 * F33 p := by ring
    rw [h, hXY, hYY]; field_simp [h1p]; ring

lemma kerrHorTrace_killingChartOfPlanar (b : ℝ) (c : Bool) (F22 F23 F33 : Pt2 → ℝ) (p : Pt2) :
    (∑ a : Fin 3, ∑ d : Fin 3,
      kerrHorTraceCoeffChart b a d c p * killingChartOfPlanar c F22 F23 F33 a d p) =
    unitKerrHorInv22 b p * F22 p + 2 * unitKerrHorInv23 b p * F23 p +
      unitKerrHorInv33 b p * F33 p := by
  obtain ⟨h1, h2, h3⟩ := planarOfKilling_killingChartOfPlanar c F22 F23 F33 p
  have hexp : (∑ a : Fin 3, ∑ d : Fin 3,
      kerrHorTraceCoeffChart b a d c p * killingChartOfPlanar c F22 F23 F33 a d p) =
      unitKerrHorInv22 b p * planar22OfKilling c (killingChartOfPlanar c F22 F23 F33) p +
      2 * unitKerrHorInv23 b p * planar23OfKilling c (killingChartOfPlanar c F22 F23 F33) p +
      unitKerrHorInv33 b p * planar33OfKilling c (killingChartOfPlanar c F22 F23 F33) p := by
    unfold kerrHorTraceCoeffChart planar22OfKilling planar23OfKilling planar33OfKilling
    simp only [Fin.sum_univ_three]; ring
  rw [hexp, h1, h2, h3]

lemma planarOfKilling_stereoTransition2 (T : Sym2KillingL) {p : Pt2} (hp : normSq2 p ≠ 0) :
    let T_c := fun (c : Bool) (a d : Fin 3) => (T a d).chart c
    let p' := stereoTransition2 p
    let j11 := stereoJac2D11 p
    let j12 := stereoJac2D12 p
    j11 ^ 2 * planar22OfKilling false (T_c false) p' +
      2 * j11 * j12 * planar23OfKilling false (T_c false) p' +
      j12 ^ 2 * planar33OfKilling false (T_c false) p' =
      planar22OfKilling true (T_c true) p ∧
    j11 * j12 * planar22OfKilling false (T_c false) p' +
      (j12 ^ 2 - j11 ^ 2) * planar23OfKilling false (T_c false) p' -
      j11 * j12 * planar33OfKilling false (T_c false) p' =
      planar23OfKilling true (T_c true) p ∧
    j12 ^ 2 * planar22OfKilling false (T_c false) p' -
      2 * j11 * j12 * planar23OfKilling false (T_c false) p' +
      j11 ^ 2 * planar33OfKilling false (T_c false) p' =
      planar33OfKilling true (T_c true) p := by
  intro T_c p' j11 j12
  obtain ⟨horth, hconf2⟩ := stereoJac2D_orthog hp
  have h1p : 1 + normSq2 p ≠ 0 := one_add_normSq2_ne_zero p
  have h1p' : 1 + normSq2 p' ≠ 0 := one_add_normSq2_ne_zero p'
  have hconf4 : (16 / (1 + normSq2 p') ^ 4) * (j11 ^ 2 + j12 ^ 2) ^ 2 =
      16 / (1 + normSq2 p) ^ 4 := by
    rw [horth]
    have hsq := congrArg (fun x => x ^ 2) hconf2
    calc (16 / (1 + normSq2 p') ^ 4) * (1 / (normSq2 p) ^ 2) ^ 2
        = ((4 / (1 + normSq2 p') ^ 2) * (1 / (normSq2 p) ^ 2)) ^ 2 := by field_simp [h1p', hp]; ring
      _ = (4 / (1 + normSq2 p) ^ 2) ^ 2 := hsq
      _ = 16 / (1 + normSq2 p) ^ 4 := by field_simp [h1p]; ring
  have hk : ∀ a : Fin 3,
      killVecX false a p' = j11 * killVecX true a p + j12 * killVecY true a p ∧
      killVecY false a p' = j12 * killVecX true a p - j11 * killVecY true a p :=
    fun a => killVec_stereoTransition2 a hp
  have htr : ∀ a d : Fin 3, T_c false a d p' = T_c true a d p :=
    fun a d => (T a d).transition p hp
  unfold planar22OfKilling planar23OfKilling planar33OfKilling
  simp_rw [htr, (hk _).1, (hk _).2]
  refine ⟨?_, ?_, ?_⟩
  · calc j11 ^ 2 * ((16 / (1 + normSq2 p') ^ 4) * ∑ a : Fin 3, ∑ d : Fin 3,
            (j11 * killVecX true a p + j12 * killVecY true a p) *
              (j11 * killVecX true d p + j12 * killVecY true d p) * T_c true a d p) +
          2 * j11 * j12 * ((16 / (1 + normSq2 p') ^ 4) * ∑ a : Fin 3, ∑ d : Fin 3,
            (1 / 2 : ℝ) * ((j11 * killVecX true a p + j12 * killVecY true a p) *
              (j12 * killVecX true d p - j11 * killVecY true d p) +
              (j12 * killVecX true a p - j11 * killVecY true a p) *
              (j11 * killVecX true d p + j12 * killVecY true d p)) * T_c true a d p) +
          j12 ^ 2 * ((16 / (1 + normSq2 p') ^ 4) * ∑ a : Fin 3, ∑ d : Fin 3,
            (j12 * killVecX true a p - j11 * killVecY true a p) *
              (j12 * killVecX true d p - j11 * killVecY true d p) * T_c true a d p)
        = ((16 / (1 + normSq2 p') ^ 4) * (j11 ^ 2 + j12 ^ 2) ^ 2) *
            ∑ a : Fin 3, ∑ d : Fin 3, killVecX true a p * killVecX true d p * T_c true a d p := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => by ring
      _ = _ := by rw [hconf4]
  · calc j11 * j12 * ((16 / (1 + normSq2 p') ^ 4) * ∑ a : Fin 3, ∑ d : Fin 3,
            (j11 * killVecX true a p + j12 * killVecY true a p) *
              (j11 * killVecX true d p + j12 * killVecY true d p) * T_c true a d p) +
          (j12 ^ 2 - j11 ^ 2) * ((16 / (1 + normSq2 p') ^ 4) * ∑ a : Fin 3, ∑ d : Fin 3,
            (1 / 2 : ℝ) * ((j11 * killVecX true a p + j12 * killVecY true a p) *
              (j12 * killVecX true d p - j11 * killVecY true d p) +
              (j12 * killVecX true a p - j11 * killVecY true a p) *
              (j11 * killVecX true d p + j12 * killVecY true d p)) * T_c true a d p) -
          j11 * j12 * ((16 / (1 + normSq2 p') ^ 4) * ∑ a : Fin 3, ∑ d : Fin 3,
            (j12 * killVecX true a p - j11 * killVecY true a p) *
              (j12 * killVecX true d p - j11 * killVecY true d p) * T_c true a d p)
        = ((16 / (1 + normSq2 p') ^ 4) * (j11 ^ 2 + j12 ^ 2) ^ 2) *
            ∑ a : Fin 3, ∑ d : Fin 3,
              (1 / 2 : ℝ) * (killVecX true a p * killVecY true d p +
                killVecY true a p * killVecX true d p) * T_c true a d p := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => by ring
      _ = _ := by rw [hconf4]
  · calc j12 ^ 2 * ((16 / (1 + normSq2 p') ^ 4) * ∑ a : Fin 3, ∑ d : Fin 3,
            (j11 * killVecX true a p + j12 * killVecY true a p) *
              (j11 * killVecX true d p + j12 * killVecY true d p) * T_c true a d p) -
          2 * j11 * j12 * ((16 / (1 + normSq2 p') ^ 4) * ∑ a : Fin 3, ∑ d : Fin 3,
            (1 / 2 : ℝ) * ((j11 * killVecX true a p + j12 * killVecY true a p) *
              (j12 * killVecX true d p - j11 * killVecY true d p) +
              (j12 * killVecX true a p - j11 * killVecY true a p) *
              (j11 * killVecX true d p + j12 * killVecY true d p)) * T_c true a d p) +
          j11 ^ 2 * ((16 / (1 + normSq2 p') ^ 4) * ∑ a : Fin 3, ∑ d : Fin 3,
            (j12 * killVecX true a p - j11 * killVecY true a p) *
              (j12 * killVecX true d p - j11 * killVecY true d p) * T_c true a d p)
        = ((16 / (1 + normSq2 p') ^ 4) * (j11 ^ 2 + j12 ^ 2) ^ 2) *
            ∑ a : Fin 3, ∑ d : Fin 3, killVecY true a p * killVecY true d p * T_c true a d p := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => by ring
      _ = _ := by rw [hconf4]

lemma killingChartOfPlanar_stereoTransition2
    (F22 F23 F33 : Bool → Pt2 → ℝ) (a d : Fin 3) {p : Pt2} (hp : normSq2 p ≠ 0)
    (h22 : F22 true p =
      (stereoJac2D11 p) ^ 2 * F22 false (stereoTransition2 p) +
        2 * stereoJac2D11 p * stereoJac2D12 p * F23 false (stereoTransition2 p) +
        (stereoJac2D12 p) ^ 2 * F33 false (stereoTransition2 p))
    (h23 : F23 true p =
      stereoJac2D11 p * stereoJac2D12 p * F22 false (stereoTransition2 p) +
        ((stereoJac2D12 p) ^ 2 - (stereoJac2D11 p) ^ 2) * F23 false (stereoTransition2 p) -
        stereoJac2D11 p * stereoJac2D12 p * F33 false (stereoTransition2 p))
    (h33 : F33 true p =
      (stereoJac2D12 p) ^ 2 * F22 false (stereoTransition2 p) -
        2 * stereoJac2D11 p * stereoJac2D12 p * F23 false (stereoTransition2 p) +
        (stereoJac2D11 p) ^ 2 * F33 false (stereoTransition2 p)) :
    killingChartOfPlanar false (F22 false) (F23 false) (F33 false) a d (stereoTransition2 p) =
      killingChartOfPlanar true (F22 true) (F23 true) (F33 true) a d p := by
  unfold killingChartOfPlanar
  rw [(killVec_stereoTransition2 a hp).1, (killVec_stereoTransition2 a hp).2,
      (killVec_stereoTransition2 d hp).1, (killVec_stereoTransition2 d hp).2,
      h22, h23, h33]
  ring

lemma planarOfKilling_halfTurn2 (c : Bool) (T : Sym2KillingL)
    (hT : ∀ a d : Fin 3, SmoothSphereFn.halfTurnLinear (T a d) =
      (killHalfTurnSign a * killHalfTurnSign d) • T a d) (p : Pt2) :
    let T_c := fun a d => (T a d).chart c
    planar22OfKilling c T_c (halfTurn2 p) = planar22OfKilling c T_c p ∧
    planar23OfKilling c T_c (halfTurn2 p) = planar23OfKilling c T_c p ∧
    planar33OfKilling c T_c (halfTurn2 p) = planar33OfKilling c T_c p := by
  intro T_c
  have hn : normSq2 (halfTurn2 p) = normSq2 p := by
    unfold halfTurn2 normSq2; dsimp; ring
  have hTp : ∀ a d : Fin 3, T_c a d (halfTurn2 p) =
      (killHalfTurnSign a * killHalfTurnSign d) * T_c a d p := fun a d => by
    have h := congrFun (congrArg (fun f => f.chart c) (hT a d)) p
    simpa [T_c] using h
  have hsign2 : ∀ j : Fin 3, (killHalfTurnSign j) ^ 2 = 1 := fun j => by
    fin_cases j <;> simp [killHalfTurnSign]
  unfold planar22OfKilling planar23OfKilling planar33OfKilling
  rw [hn]
  simp_rw [hTp, (killVec_halfTurn2 c _ p).1, (killVec_halfTurn2 c _ p).2]
  refine ⟨?_, ?_, ?_⟩ <;>
    (congr 1; refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_)
  · linear_combination (killHalfTurnSign d ^ 2 * killVecX c a p * killVecX c d p * T_c a d p) * hsign2 a +
      (killVecX c a p * killVecX c d p * T_c a d p) * hsign2 d
  · linear_combination
      ((1 / 2 : ℝ) * killHalfTurnSign d ^ 2 *
        (killVecX c a p * killVecY c d p + killVecY c a p * killVecX c d p) * T_c a d p) * hsign2 a +
      ((1 / 2 : ℝ) * (killVecX c a p * killVecY c d p + killVecY c a p * killVecX c d p) * T_c a d p) * hsign2 d
  · linear_combination (killHalfTurnSign d ^ 2 * killVecY c a p * killVecY c d p * T_c a d p) * hsign2 a +
      (killVecY c a p * killVecY c d p * T_c a d p) * hsign2 d

lemma killingChartOfPlanar_halfTurn2 (c : Bool) (F22 F23 F33 : Pt2 → ℝ) (a d : Fin 3) (p : Pt2)
    (h22 : F22 (halfTurn2 p) = F22 p) (h23 : F23 (halfTurn2 p) = F23 p)
    (h33 : F33 (halfTurn2 p) = F33 p) :
    killingChartOfPlanar c F22 F23 F33 a d (halfTurn2 p) =
      (killHalfTurnSign a * killHalfTurnSign d) * killingChartOfPlanar c F22 F23 F33 a d p := by
  unfold killingChartOfPlanar
  rw [(killVec_halfTurn2 c a p).1, (killVec_halfTurn2 c a p).2,
      (killVec_halfTurn2 c d p).1, (killVec_halfTurn2 c d p).2, h22, h23, h33]
  ring

/-! ### 4C-2b. Pointwise Linearized Stage 1–5 Cascade, Jet-Locality, and Global Operators -/

/-- Zero `DoubleNullJetData4`. -/
def zeroJetData4 : DoubleNullJetData4 where
  Ω₀   _ := 0
  g22  _ := 0
  g23  _ := 0
  g33  _ := 0
  b12  _ := 0
  b13  _ := 0
  k22  _ := 0
  k23  _ := 0
  k33  _ := 0
  w1   _ := 0
  b22  _ := 0
  b23  _ := 0
  h22  _ := 0
  h23  _ := 0
  h33  _ := 0
  w2   _ := 0
  b32  _ := 0
  b33  _ := 0
  tau3 _ := 0

lemma linJetMetric4_add (J₀ δJ₁ δJ₂ : DoubleNullJetData4) (z : Vec4) :
    linJetMetric4 J₀ (addJetData4 δJ₁ δJ₂) z =
      linJetMetric4 J₀ δJ₁ z + linJetMetric4 J₀ δJ₂ z := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    (simp only [linJetMetric4, addJetData4, jetBeta2, jetBeta3,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Matrix.add_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]; ring)

lemma linJetMetric4_smul (J₀ : DoubleNullJetData4) (c : ℝ) (δJ : DoubleNullJetData4) (z : Vec4) :
    linJetMetric4 J₀ (smulJetData4 c δJ) z = c • linJetMetric4 J₀ δJ z := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    (simp only [linJetMetric4, smulJetData4, jetBeta2, jetBeta3,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]; ring)

lemma linJetMetric4_zero (J₀ : DoubleNullJetData4) (z : Vec4) :
    linJetMetric4 J₀ zeroJetData4 z = 0 := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    (simp only [linJetMetric4, zeroJetData4, jetBeta2, jetBeta3,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Matrix.zero_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]; try ring)

/-- Linearity of `linRicci4 g₀ ·` and `pderiv4 α (linRicci4 g₀ ·)` on an open domain `U`. -/
lemma linRicci4_and_pderiv4_linear_on {U : Set Vec4} (hU : IsOpen U)
    {g₀ g₁ g₂ : Sym2Field4}
    (hg₀ : ∀ a b : Fin 4, ContDiffOn ℝ 4 (fun z => g₀ z a b) U)
    (hdet₀ : ∀ z ∈ U, (g₀ z).det ≠ 0)
    (hg₁ : ∀ a b : Fin 4, ContDiffOn ℝ 4 (fun z => g₁ z a b) U)
    (hg₂ : ∀ a b : Fin 4, ContDiffOn ℝ 4 (fun z => g₂ z a b) U) :
    (∀ z ∈ U, ∀ μ ν : Fin 4,
      linRicci4 g₀ (fun w => g₁ w + g₂ w) z μ ν =
        linRicci4 g₀ g₁ z μ ν + linRicci4 g₀ g₂ z μ ν) ∧
    (∀ (c : ℝ), ∀ z ∈ U, ∀ μ ν : Fin 4,
      linRicci4 g₀ (fun w => c • g₁ w) z μ ν = c * linRicci4 g₀ g₁ z μ ν) ∧
    (∀ z ∈ U, ∀ α μ ν : Fin 4,
      pderiv4 α (fun w => linRicci4 g₀ (fun y => g₁ y + g₂ y) w μ ν) z =
        pderiv4 α (fun w => linRicci4 g₀ g₁ w μ ν) z +
        pderiv4 α (fun w => linRicci4 g₀ g₂ w μ ν) z) ∧
    (∀ (c : ℝ), ∀ z ∈ U, ∀ α μ ν : Fin 4,
      pderiv4 α (fun w => linRicci4 g₀ (fun y => c • g₁ y) w μ ν) z =
        c * pderiv4 α (fun w => linRicci4 g₀ g₁ w μ ν) z) := by
  have hdet_cd : ∀ M : Vec4 → Matrix (Fin 4) (Fin 4) ℝ,
      (∀ i j : Fin 4, ContDiffOn ℝ 4 (fun w => M w i j) U) →
      ContDiffOn ℝ 4 (fun w => (M w).det) U := by
    intro M hM
    have hfn : (fun w => (M w).det) =
        fun w => ∑ σ : Equiv.Perm (Fin 4),
          (Equiv.Perm.sign σ : ℝ) * (M w (σ 0) 0 * M w (σ 1) 1 * M w (σ 2) 2 * M w (σ 3) 3) := by
      ext w; rw [Matrix.det_apply']
      refine Finset.sum_congr rfl fun σ _ => ?_
      simp [Fin.prod_univ_four, Int.cast_smul_eq_zsmul, zsmul_eq_mul]
    rw [hfn]
    exact ContDiffOn.sum fun σ _ =>
      contDiffOn_const.mul ((((hM (σ 0) 0).mul (hM (σ 1) 1)).mul (hM (σ 2) 2)).mul (hM (σ 3) 3))
  have hinv₀ : ∀ i j : Fin 4, ContDiffOn ℝ 4 (fun w => (g₀ w)⁻¹ i j) U := by
    intro i j
    have heq : (fun w => (g₀ w)⁻¹ i j) =
        fun w => ((g₀ w).det)⁻¹ * ((g₀ w).updateRow j (Pi.single i 1)).det := by
      ext w; simp [Matrix.inv_def, Matrix.adjugate_apply]
    rw [heq]
    refine ((hdet_cd g₀ hg₀).inv hdet₀).mul (hdet_cd _ fun r s => ?_)
    by_cases hr : r = j
    · subst hr; simp only [Matrix.updateRow_self]; exact contDiffOn_const
    · simp only [Matrix.updateRow_ne hr]; exact hg₀ r s
  have h4 : (4 : WithTop ℕ∞) = (((3 + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) := rfl
  have h3 : (3 : WithTop ℕ∞) = (((2 + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) := rfl
  have hB₀ : ∀ ρ r s : Fin 4, ContDiffOn ℝ 3 (fun w => christoffelB4 g₀ w ρ r s) U :=
    fun ρ r s =>
      ((contDiffOn_pderiv4_of_open 3 r hU (h4 ▸ hg₀ s ρ)).add
        (contDiffOn_pderiv4_of_open 3 s hU (h4 ▸ hg₀ r ρ))).sub
        (contDiffOn_pderiv4_of_open 3 ρ hU (h4 ▸ hg₀ r s))
  have hGam₀ : ∀ σ r s : Fin 4, ContDiffOn ℝ 3 (fun w => christoffel4 g₀ w σ r s) U :=
    fun σ r s =>
      contDiffOn_const.mul (ContDiffOn.sum fun ρ _ =>
        (((hinv₀ σ ρ).of_le (by norm_num)).mul (hB₀ ρ r s)))
  have hlin_cd : ∀ {h : Sym2Field4},
      (∀ i j : Fin 4, ContDiffOn ℝ 4 (fun w => h w i j) U) →
      (∀ σ r s : Fin 4, ContDiffOn ℝ 3 (fun w => linChristoffel4 g₀ h w σ r s) U) ∧
      (∀ p q : Fin 4, ContDiffOn ℝ 2 (fun w => linRicci4 g₀ h w p q) U) := by
    intro h hh
    have hBh : ∀ ρ r s : Fin 4, ContDiffOn ℝ 3 (fun w => christoffelB4 h w ρ r s) U :=
      fun ρ r s =>
        ((contDiffOn_pderiv4_of_open 3 r hU (h4 ▸ hh s ρ)).add
          (contDiffOn_pderiv4_of_open 3 s hU (h4 ▸ hh r ρ))).sub
          (contDiffOn_pderiv4_of_open 3 ρ hU (h4 ▸ hh r s))
    have hlinInvh : ∀ σ ρ : Fin 4, ContDiffOn ℝ 3 (fun w => linInv4 g₀ h w σ ρ) U := by
      intro σ ρ
      have hexp : (fun w => linInv4 g₀ h w σ ρ) =
          fun w => -∑ k : Fin 4, (∑ i : Fin 4, (g₀ w)⁻¹ σ i * h w i k) * (g₀ w)⁻¹ k ρ := by
        ext w; simp [linInv4, Matrix.mul_apply]
      rw [hexp]
      exact ((ContDiffOn.sum fun k _ =>
        (ContDiffOn.sum fun i _ => (hinv₀ σ i).mul (hh i k)).mul (hinv₀ k ρ)).neg).of_le
        (by norm_num)
    have hlinGamh : ∀ σ r s : Fin 4, ContDiffOn ℝ 3 (fun w => linChristoffel4 g₀ h w σ r s) U :=
      fun σ r s =>
        contDiffOn_const.mul (ContDiffOn.sum fun ρ _ =>
          ((((hinv₀ σ ρ).of_le (by norm_num)).mul (hBh ρ r s)).add
            ((hlinInvh σ ρ).mul (hB₀ ρ r s))))
    refine ⟨hlinGamh, fun p q => ?_⟩
    unfold linRicci4 linRiemann4
    exact ContDiffOn.sum fun σ _ =>
      ((contDiffOn_pderiv4_of_open 2 σ hU (h3 ▸ hlinGamh σ q p)).sub
        (contDiffOn_pderiv4_of_open 2 q hU (h3 ▸ hlinGamh σ σ p))).add
        (ContDiffOn.sum fun lam _ =>
          ((((((hlinGamh σ σ lam).of_le (by norm_num)).mul ((hGam₀ lam q p).of_le (by norm_num))).add
            (((hGam₀ σ σ lam).of_le (by norm_num)).mul ((hlinGamh lam q p).of_le (by norm_num)))).sub
            (((hlinGamh σ q lam).of_le (by norm_num)).mul ((hGam₀ lam σ p).of_le (by norm_num)))).sub
            (((hGam₀ σ q lam).of_le (by norm_num)).mul ((hlinGamh lam σ p).of_le (by norm_num)))))
  obtain ⟨hGam₁, hRic₁⟩ := hlin_cd hg₁
  obtain ⟨hGam₂, hRic₂⟩ := hlin_cd hg₂
  have hGam_add : ∀ w ∈ U, ∀ σ r s : Fin 4,
      linChristoffel4 g₀ (fun y => g₁ y + g₂ y) w σ r s =
        linChristoffel4 g₀ g₁ w σ r s + linChristoffel4 g₀ g₂ w σ r s := by
    intro w hw σ r s
    have hd1 : ∀ a b : Fin 4, DifferentiableAt ℝ (fun y => g₁ y a b) w :=
      fun a b => ((hg₁ a b).contDiffAt (hU.mem_nhds hw)).differentiableAt (by decide)
    have hd2 : ∀ a b : Fin 4, DifferentiableAt ℝ (fun y => g₂ y a b) w :=
      fun a b => ((hg₂ a b).contDiffAt (hU.mem_nhds hw)).differentiableAt (by decide)
    have hB_add : ∀ ρ : Fin 4,
        christoffelB4 (fun y => g₁ y + g₂ y) w ρ r s =
          christoffelB4 g₁ w ρ r s + christoffelB4 g₂ w ρ r s := by
      intro ρ
      unfold christoffelB4
      change pderiv4 r (fun y => g₁ y s ρ + g₂ y s ρ) w +
          pderiv4 s (fun y => g₁ y r ρ + g₂ y r ρ) w -
          pderiv4 ρ (fun y => g₁ y r s + g₂ y r s) w = _
      rw [pderiv4_add (hd1 s ρ) (hd2 s ρ) r,
          pderiv4_add (hd1 r ρ) (hd2 r ρ) s,
          pderiv4_add (hd1 r s) (hd2 r s) ρ]
      ring
    have hI_add : ∀ ρ : Fin 4,
        linInv4 g₀ (fun y => g₁ y + g₂ y) w σ ρ =
          linInv4 g₀ g₁ w σ ρ + linInv4 g₀ g₂ w σ ρ := by
      intro ρ
      simp only [linInv4, Matrix.neg_apply, Matrix.mul_apply, Matrix.add_apply,
        Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
    unfold linChristoffel4
    simp_rw [hB_add, hI_add]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun ρ _ => by ring
  have hGam_smul : ∀ (c : ℝ), ∀ w ∈ U, ∀ σ r s : Fin 4,
      linChristoffel4 g₀ (fun y => c • g₁ y) w σ r s =
        c * linChristoffel4 g₀ g₁ w σ r s := by
    intro c w hw σ r s
    have hd1 : ∀ a b : Fin 4, DifferentiableAt ℝ (fun y => g₁ y a b) w :=
      fun a b => ((hg₁ a b).contDiffAt (hU.mem_nhds hw)).differentiableAt (by decide)
    have hB_sm : ∀ ρ : Fin 4,
        christoffelB4 (fun y => c • g₁ y) w ρ r s = c * christoffelB4 g₁ w ρ r s := by
      intro ρ
      unfold christoffelB4
      change pderiv4 r (fun y => c * g₁ y s ρ) w +
          pderiv4 s (fun y => c * g₁ y r ρ) w -
          pderiv4 ρ (fun y => c * g₁ y r s) w = _
      rw [pderiv4_const_mul (hd1 s ρ) c r,
          pderiv4_const_mul (hd1 r ρ) c s,
          pderiv4_const_mul (hd1 r s) c ρ]
      ring
    have hI_sm : ∀ ρ : Fin 4,
        linInv4 g₀ (fun y => c • g₁ y) w σ ρ = c * linInv4 g₀ g₁ w σ ρ := by
      intro ρ
      simp only [linInv4, Matrix.neg_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.mul_sum, Finset.sum_mul, mul_neg]
      congr 1
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
    unfold linChristoffel4
    simp_rw [hB_sm, hI_sm]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun ρ _ => by ring
  have hRic_add : ∀ z ∈ U, ∀ μ ν : Fin 4,
      linRicci4 g₀ (fun w => g₁ w + g₂ w) z μ ν =
        linRicci4 g₀ g₁ z μ ν + linRicci4 g₀ g₂ z μ ν := by
    intro z hz μ ν
    unfold linRicci4 linRiemann4
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hev1 : (fun w => linChristoffel4 g₀ (fun y => g₁ y + g₂ y) w σ ν μ) =ᶠ[𝓝 z]
        fun w => linChristoffel4 g₀ g₁ w σ ν μ + linChristoffel4 g₀ g₂ w σ ν μ := by
      filter_upwards [hU.mem_nhds hz] with w hw using hGam_add w hw σ ν μ
    have hev2 : (fun w => linChristoffel4 g₀ (fun y => g₁ y + g₂ y) w σ σ μ) =ᶠ[𝓝 z]
        fun w => linChristoffel4 g₀ g₁ w σ σ μ + linChristoffel4 g₀ g₂ w σ σ μ := by
      filter_upwards [hU.mem_nhds hz] with w hw using hGam_add w hw σ σ μ
    rw [pderiv4_eq_of_eventuallyEq hev1 σ, pderiv4_eq_of_eventuallyEq hev2 ν,
        pderiv4_add (((hGam₁ σ ν μ).contDiffAt (hU.mem_nhds hz)).differentiableAt (by decide))
          (((hGam₂ σ ν μ).contDiffAt (hU.mem_nhds hz)).differentiableAt (by decide)) σ,
        pderiv4_add (((hGam₁ σ σ μ).contDiffAt (hU.mem_nhds hz)).differentiableAt (by decide))
          (((hGam₂ σ σ μ).contDiffAt (hU.mem_nhds hz)).differentiableAt (by decide)) ν]
    simp_rw [hGam_add z hz]
    have hq :
        (∑ lam : Fin 4,
          ((linChristoffel4 g₀ g₁ z σ σ lam + linChristoffel4 g₀ g₂ z σ σ lam) * christoffel4 g₀ z lam ν μ +
           christoffel4 g₀ z σ σ lam * (linChristoffel4 g₀ g₁ z lam ν μ + linChristoffel4 g₀ g₂ z lam ν μ) -
           (linChristoffel4 g₀ g₁ z σ ν lam + linChristoffel4 g₀ g₂ z σ ν lam) * christoffel4 g₀ z lam σ μ -
           christoffel4 g₀ z σ ν lam * (linChristoffel4 g₀ g₁ z lam σ μ + linChristoffel4 g₀ g₂ z lam σ μ))) =
        (∑ lam : Fin 4,
          (linChristoffel4 g₀ g₁ z σ σ lam * christoffel4 g₀ z lam ν μ +
           christoffel4 g₀ z σ σ lam * linChristoffel4 g₀ g₁ z lam ν μ -
           linChristoffel4 g₀ g₁ z σ ν lam * christoffel4 g₀ z lam σ μ -
           christoffel4 g₀ z σ ν lam * linChristoffel4 g₀ g₁ z lam σ μ)) +
        (∑ lam : Fin 4,
          (linChristoffel4 g₀ g₂ z σ σ lam * christoffel4 g₀ z lam ν μ +
           christoffel4 g₀ z σ σ lam * linChristoffel4 g₀ g₂ z lam ν μ -
           linChristoffel4 g₀ g₂ z σ ν lam * christoffel4 g₀ z lam σ μ -
           christoffel4 g₀ z σ ν lam * linChristoffel4 g₀ g₂ z lam σ μ)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun lam _ => by ring
    rw [hq]; ring
  have hRic_smul : ∀ (c : ℝ), ∀ z ∈ U, ∀ μ ν : Fin 4,
      linRicci4 g₀ (fun w => c • g₁ w) z μ ν = c * linRicci4 g₀ g₁ z μ ν := by
    intro c z hz μ ν
    unfold linRicci4 linRiemann4
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hev1 : (fun w => linChristoffel4 g₀ (fun y => c • g₁ y) w σ ν μ) =ᶠ[𝓝 z]
        fun w => c * linChristoffel4 g₀ g₁ w σ ν μ := by
      filter_upwards [hU.mem_nhds hz] with w hw using hGam_smul c w hw σ ν μ
    have hev2 : (fun w => linChristoffel4 g₀ (fun y => c • g₁ y) w σ σ μ) =ᶠ[𝓝 z]
        fun w => c * linChristoffel4 g₀ g₁ w σ σ μ := by
      filter_upwards [hU.mem_nhds hz] with w hw using hGam_smul c w hw σ σ μ
    rw [pderiv4_eq_of_eventuallyEq hev1 σ, pderiv4_eq_of_eventuallyEq hev2 ν,
        pderiv4_const_mul (((hGam₁ σ ν μ).contDiffAt (hU.mem_nhds hz)).differentiableAt (by decide)) c σ,
        pderiv4_const_mul (((hGam₁ σ σ μ).contDiffAt (hU.mem_nhds hz)).differentiableAt (by decide)) c ν]
    simp_rw [hGam_smul c z hz]
    have hq :
        (∑ lam : Fin 4,
          (c * linChristoffel4 g₀ g₁ z σ σ lam * christoffel4 g₀ z lam ν μ +
           christoffel4 g₀ z σ σ lam * (c * linChristoffel4 g₀ g₁ z lam ν μ) -
           c * linChristoffel4 g₀ g₁ z σ ν lam * christoffel4 g₀ z lam σ μ -
           christoffel4 g₀ z σ ν lam * (c * linChristoffel4 g₀ g₁ z lam σ μ))) =
        c * ∑ lam : Fin 4,
          (linChristoffel4 g₀ g₁ z σ σ lam * christoffel4 g₀ z lam ν μ +
           christoffel4 g₀ z σ σ lam * linChristoffel4 g₀ g₁ z lam ν μ -
           linChristoffel4 g₀ g₁ z σ ν lam * christoffel4 g₀ z lam σ μ -
           christoffel4 g₀ z σ ν lam * linChristoffel4 g₀ g₁ z lam σ μ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun lam _ => by ring
    rw [hq]; ring
  refine ⟨hRic_add, hRic_smul, ?_, ?_⟩
  · intro z hz α μ ν
    have hev : (fun w => linRicci4 g₀ (fun y => g₁ y + g₂ y) w μ ν) =ᶠ[𝓝 z]
        fun w => linRicci4 g₀ g₁ w μ ν + linRicci4 g₀ g₂ w μ ν := by
      filter_upwards [hU.mem_nhds hz] with w hw using hRic_add w hw μ ν
    rw [pderiv4_eq_of_eventuallyEq hev α,
        pderiv4_add (((hRic₁ μ ν).contDiffAt (hU.mem_nhds hz)).differentiableAt (by decide))
          (((hRic₂ μ ν).contDiffAt (hU.mem_nhds hz)).differentiableAt (by decide)) α]
  · intro c z hz α μ ν
    have hev : (fun w => linRicci4 g₀ (fun y => c • g₁ y) w μ ν) =ᶠ[𝓝 z]
        fun w => c * linRicci4 g₀ g₁ w μ ν := by
      filter_upwards [hU.mem_nhds hz] with w hw using hRic_smul c w hw μ ν
    rw [pderiv4_eq_of_eventuallyEq hev α,
        pderiv4_const_mul (((hRic₁ μ ν).contDiffAt (hU.mem_nhds hz)).differentiableAt (by decide)) c α]

/-- `C^∞` smoothness of all 19 fields of `unitKerrVacJet b hb c` on `cylH4 0 2`. -/
lemma contDiffOn_unitKerrVacJet_fields (b : ℝ) (hb : |b| < 1) (c : Bool) :
    let J := unitKerrVacJet b hb c
    ContDiffOn ℝ smoothOrder J.Ω₀ (cylH4 0 2) ∧
    ContDiffOn ℝ smoothOrder J.g22 (cylH4 0 2) ∧
    ContDiffOn ℝ smoothOrder J.g23 (cylH4 0 2) ∧
    ContDiffOn ℝ smoothOrder J.g33 (cylH4 0 2) ∧
    ContDiffOn ℝ smoothOrder J.b12 (cylH4 0 2) ∧
    ContDiffOn ℝ smoothOrder J.b13 (cylH4 0 2) ∧
    ContDiffOn ℝ smoothOrder J.k22 (cylH4 0 2) ∧
    ContDiffOn ℝ smoothOrder J.k23 (cylH4 0 2) ∧
    ContDiffOn ℝ smoothOrder J.k33 (cylH4 0 2) ∧
    ContDiffOn ℝ smoothOrder J.w1 (cylH4 0 2) ∧
    ContDiffOn ℝ smoothOrder J.b22 (cylH4 0 2) ∧
    ContDiffOn ℝ smoothOrder J.b23 (cylH4 0 2) ∧
    ContDiffOn ℝ smoothOrder J.h22 (cylH4 0 2) ∧
    ContDiffOn ℝ smoothOrder J.h23 (cylH4 0 2) ∧
    ContDiffOn ℝ smoothOrder J.h33 (cylH4 0 2) ∧
    ContDiffOn ℝ smoothOrder J.w2 (cylH4 0 2) := by
  have hm := unitKerrVacJet_forall_nat_cd b hb c
  have hle : ∀ m : ℕ, ((m : ℕ∞) : WithTop ℕ∞) ≤ (((m + 4 : ℕ) : ℕ∞) : WithTop ℕ∞) :=
    fun m => by norm_cast; omega
  exact ⟨contDiffOn_smooth_of_forall_nat fun m => (hm m).hΩ₀.of_le (hle m),
    contDiffOn_smooth_of_forall_nat fun m => (hm m).hg22.of_le (hle m),
    contDiffOn_smooth_of_forall_nat fun m => (hm m).hg23.of_le (hle m),
    contDiffOn_smooth_of_forall_nat fun m => (hm m).hg33.of_le (hle m),
    contDiffOn_smooth_of_forall_nat fun m => (hm m).hb12.of_le (hle m),
    contDiffOn_smooth_of_forall_nat fun m => (hm m).hb13.of_le (hle m),
    contDiffOn_smooth_of_forall_nat fun m => (hm m).hk22.of_le (hle m),
    contDiffOn_smooth_of_forall_nat fun m => (hm m).hk23.of_le (hle m),
    contDiffOn_smooth_of_forall_nat fun m => (hm m).hk33.of_le (hle m),
    contDiffOn_smooth_of_forall_nat fun m => (hm m).hw1.of_le (hle m),
    contDiffOn_smooth_of_forall_nat fun m => (hm m).hb22.of_le (hle m),
    contDiffOn_smooth_of_forall_nat fun m => (hm m).hb23.of_le (hle m),
    contDiffOn_smooth_of_forall_nat fun m => (hm m).hh22.of_le (hle m),
    contDiffOn_smooth_of_forall_nat fun m => (hm m).hh23.of_le (hle m),
    contDiffOn_smooth_of_forall_nat fun m => (hm m).hh33.of_le (hle m),
    contDiffOn_smooth_of_forall_nat fun m => (hm m).hw2.of_le (hle m)⟩

/-- Domain openness, horizon inclusion, `C^∞` metric smoothness, and Lorentzian nondegeneracy for
any stage truncation `J` of `unitKerrVacJet b hb c` sharing its Stage-0 fields and `JetDataContDiffOn4`. -/
lemma unitKerrStage_domain_and_smooth (b : ℝ) (hb : |b| < 1) (c : Bool)
    (J : DoubleNullJetData4)
    (hJ_m : ∀ m : ℕ, JetDataContDiffOn4 (m + 4) 0 2 J)
    (hJ_st0 : J.toStage0 = (unitKerrVacJet b hb c).toStage0) :
    IsOpen (jetDoubleNullDomain4 0 2 J) ∧
    (∀ z ∈ cylH4 0 2, z 0 = 0 → z ∈ jetDoubleNullDomain4 0 2 J) ∧
    (∀ μ ν : Fin 4, ContDiffOn ℝ smoothOrder (fun z => jetDoubleNullMetric4 J z μ ν) (cylH4 0 2)) ∧
    (∀ z ∈ jetDoubleNullDomain4 0 2 J, (jetDoubleNullMetric4 J z).det ≠ 0) ∧
    (∀ z ∈ jetDoubleNullDomain4 0 2 J, (jetDoubleNullMetric4 J z).IsSymm) := by
  have hΩ_eq : J.Ω₀ = (unitKerrVacJet b hb c).Ω₀ := by
    simpa [DoubleNullJetData4.toStage0] using congrArg DoubleNullJetData4.Ω₀ hJ_st0
  have hg22_eq : J.g22 = (unitKerrVacJet b hb c).g22 := by
    simpa [DoubleNullJetData4.toStage0] using congrArg DoubleNullJetData4.g22 hJ_st0
  have hg23_eq : J.g23 = (unitKerrVacJet b hb c).g23 := by
    simpa [DoubleNullJetData4.toStage0] using congrArg DoubleNullJetData4.g23 hJ_st0
  have hg33_eq : J.g33 = (unitKerrVacJet b hb c).g33 := by
    simpa [DoubleNullJetData4.toStage0] using congrArg DoubleNullJetData4.g33 hJ_st0
  have hΩ : ∀ w ∈ cylH4 0 2, 0 < J.Ω₀ w := fun w _ => by
    rw [hΩ_eq]; exact collarOmega0_pos _ _ _
  have hg_eq : ∀ w : Vec4,
      J.g22 w = unitKerrHorG22 b (w 2, w 3) ∧
      J.g23 w = unitKerrHorG23 b (w 2, w 3) ∧
      J.g33 w = unitKerrHorG33 b (w 2, w 3) := fun w => by
    rw [hg22_eq, hg23_eq, hg33_eq]
    exact unitKerrSlice_collarG_eq b (le_of_lt hb) c w
  refine ⟨isOpen_jetDoubleNullDomain4 (hJ_m 0), ?_, ?_,
    fun _ hdom => det_jetDoubleNullMetric4_ne_zero hΩ hdom,
    fun z hz => (isLorentzian_jetDoubleNullMetric4 hΩ z hz).isSymm⟩
  · intro z hz hz0
    obtain ⟨h22, h23, h33⟩ := hg_eq (projH4 z)
    refine ⟨hz, ?_, ?_⟩
    · simp only [jetGamma22, hz0, zero_mul, zero_pow (by decide : 2 ≠ 0),
        zero_pow (by decide : 3 ≠ 0), mul_zero, add_zero, h22]
      exact unitKerrHorG22_pos b _
    · simp only [jetGamma22, jetGamma23, jetGamma33, hz0, zero_mul,
        zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 3 ≠ 0), mul_zero, add_zero,
        h22, h23, h33, unitKerrHor_det_eq]
      exact unitKerrHorDet_pos b _
  · exact fun μ ν => contDiffOn_smooth_of_forall_nat fun m =>
      (contDiffOn_jetDoubleNullMetric4 (hJ_m m) μ ν).of_le (by norm_cast; omega)

/-- Slice embedding `p = (X, Y) ↦ (0, 1, X, Y)` onto `{u = 0, v = 1}`. -/
def slicePt4 (p : Pt2) : Vec4 :=
  mkVec4 0 1 p.1 p.2

@[simp] lemma slicePt4_zero (p : Pt2) : slicePt4 p 0 = 0 := by simp [slicePt4]
@[simp] lemma slicePt4_one (p : Pt2) : slicePt4 p 1 = 1 := by simp [slicePt4]
@[simp] lemma slicePt4_two (p : Pt2) : slicePt4 p 2 = p.1 := by simp [slicePt4]
@[simp] lemma slicePt4_three (p : Pt2) : slicePt4 p 3 = p.2 := by simp [slicePt4]

@[simp] lemma projH4_slicePt4 (p : Pt2) : projH4 (slicePt4 p) = slicePt4 p :=
  projH4_eq_self (slicePt4_zero p)

lemma contDiff_slicePt4 : ContDiff ℝ smoothOrder slicePt4 := by
  have hfn : slicePt4 = fun p : Pt2 =>
      mkVec4 0 1 0 0 + p.1 • basisVec4 2 + p.2 • basisVec4 3 := by
    ext p i; fin_cases i <;> simp [slicePt4, basisVec4_apply]
  rw [hfn]
  exact (contDiff_const.add (contDiff_fst.smul contDiff_const)).add
    (contDiff_snd.smul contDiff_const)

lemma slicePt4_mem_cylH4_of_disk4 {p : Pt2} (hp : p ∈ stereoDisk2 4) :
    slicePt4 p ∈ cylH4 0 2 ∧ slicePt4 p ∈ cylH4 (1 / 2 : ℝ) (3 / 2 : ℝ) := by
  have hρ : (slicePt4 p 2) ^ 2 + (slicePt4 p 3) ^ 2 < 4 := by
    simpa [slicePt4, stereoDisk2, normSq2] using hp
  exact ⟨⟨⟨by simp [slicePt4], by simp [slicePt4]⟩, hρ⟩,
    ⟨⟨by simp [slicePt4]; norm_num, by simp [slicePt4]; norm_num⟩, hρ⟩⟩

/-- Exponential `v`-eigenmode weight `exp(α * κ_ℋ(b) * (z₁ - 1))`. -/
def kerrExpWeight (b α : ℝ) (z : Vec4) : ℝ :=
  Real.exp (α * unitKerrKappa b * (z 1 - 1))

@[simp] lemma kerrExpWeight_projH4 (b α : ℝ) (z : Vec4) :
    kerrExpWeight b α (projH4 z) = kerrExpWeight b α z := by
  simp [kerrExpWeight]

@[simp] lemma kerrExpWeight_slicePt4 (b α : ℝ) (p : Pt2) :
    kerrExpWeight b α (slicePt4 p) = 1 := by
  simp [kerrExpWeight, slicePt4]

lemma contDiff_kerrExpWeight (b α : ℝ) : ContDiff ℝ smoothOrder (kerrExpWeight b α) :=
  Real.contDiff_exp.comp (contDiff_const.mul ((coordCLM4 1).contDiff.sub contDiff_const))

lemma pderiv4_one_kerrExpWeight (b α : ℝ) (z : Vec4) :
    pderiv4 1 (kerrExpWeight b α) z = (α * unitKerrKappa b) * kerrExpWeight b α z := by
  have hline : HasDerivAt (fun s : ℝ => kerrExpWeight b α (z + s • basisVec4 1))
      ((α * unitKerrKappa b) * kerrExpWeight b α z) 0 := by
    have hfn : (fun s : ℝ => kerrExpWeight b α (z + s • basisVec4 1)) =
        fun s : ℝ => Real.exp (α * unitKerrKappa b * ((z 1 + id s) - 1)) := by
      ext s; simp [kerrExpWeight, basisVec4_apply, id]
    rw [hfn]
    have h1 : HasDerivAt (fun s : ℝ => α * unitKerrKappa b * ((z 1 + id s) - 1))
        (α * unitKerrKappa b) 0 := by
      have h2 : HasDerivAt (fun s : ℝ => (z 1 + id s) - 1) 1 0 :=
        (((hasDerivAt_id (0 : ℝ)).const_add (z 1)).sub_const 1).congr_deriv (by ring)
      exact (h2.const_mul (α * unitKerrKappa b)).congr_deriv (by ring)
    exact h1.exp.congr_deriv (by simp [kerrExpWeight, id]; ring)
  exact pderiv4_eq_of_hasDerivAt
    ((contDiff_kerrExpWeight b α).differentiable (by simp [smoothOrder]) z) hline

/-- Linearized `stage2ODE_Mat4` (and symmetric `stage5` drift matrix) evaluated on background 2-metric
`(g22, g23, g33)` and metric `v`-derivative perturbation `(dg22, dg23, dg33)`. -/
def linStage2MatEntry (g22 g23 g33 dg22 dg23 dg33 : ℝ) (i j : Fin 3) : ℝ :=
  let Δ₀ := g22 * g33 - g23 ^ 2
  match i.val, j.val with
  | 0, 0 => -(g22 * dg33 + 2 * g23 * dg23 - 2 * g33 * dg22) / (4 * Δ₀)
  | 0, 1 => -(-4 * g22 * dg23 + 2 * g23 * dg22) / (4 * Δ₀)
  | 0, 2 => -(g22 * dg22) / (4 * Δ₀)
  | 1, 0 => -(2 * g23 * dg33 - g33 * dg23) / (4 * Δ₀)
  | 1, 1 => -(-g22 * dg33 - g33 * dg22) / (4 * Δ₀)
  | 1, 2 => -(-g22 * dg23 + 2 * g23 * dg22) / (4 * Δ₀)
  | 2, 0 => -(g33 * dg33) / (4 * Δ₀)
  | 2, 1 => -(2 * g23 * dg33 - 4 * g33 * dg23) / (4 * Δ₀)
  | 2, 2 => -(-2 * g22 * dg33 + 2 * g23 * dg23 + g33 * dg22) / (4 * Δ₀)
  | _, _ => 0

def linStage2Mat4 (g22 g23 g33 δg22 δg23 δg33 : Vec4 → ℝ) (i j : Fin 3) (z : Vec4) : ℝ :=
  let p := projH4 z
  linStage2MatEntry (g22 p) (g23 p) (g33 p)
    (pderiv4 1 δg22 p) (pderiv4 1 δg23 p) (pderiv4 1 δg33 p) i j

/-- Tangential index pair `(2,2), (2,3), (3,3)` indexed by `i : Fin 3`. -/
def tanPairA : Fin 3 → Fin 4
  | 0 => 2
  | 1 => 2
  | 2 => 3

def tanPairB : Fin 3 → Fin 4
  | 0 => 2
  | 1 => 3
  | 2 => 3

/-- Pointwise linearized Stage-1 solver around `J_bg = unitKerrVacJet b hb c` with exponential
eigenmode divisor `μ_div` (`-κ` for weight `E^0`, `-2 κ` for weight `E⁻¹`). -/
def linStage1Step (μ_div b : ℝ) (hb : |b| < 1) (c : Bool)
    (δJ₀ : DoubleNullJetData4) : DoubleNullJetData4 :=
  let J_bg := unitKerrVacJet b hb c
  let J₀ := J_bg.toStage0
  let P2_bg := fun z : Vec4 => -(J_bg.g22 z * J_bg.b12 z + J_bg.g23 z * J_bg.b13 z)
  let P3_bg := fun z : Vec4 => -(J_bg.g23 z * J_bg.b12 z + J_bg.g33 z * J_bg.b13 z)
  let Δ₀ := fun z : Vec4 => J_bg.g22 z * J_bg.g33 z - (J_bg.g23 z) ^ 2
  let δdrift := fun z : Vec4 =>
    let p := projH4 z
    pderiv4 1 (fun w => 2 * δJ₀.Ω₀ w / J_bg.Ω₀ w) p -
      (J_bg.g33 p * pderiv4 1 δJ₀.g22 p + J_bg.g22 p * pderiv4 1 δJ₀.g33 p -
        2 * J_bg.g23 p * pderiv4 1 δJ₀.g23 p) / (2 * Δ₀ p)
  let δP2 := fun z : Vec4 =>
    let p := projH4 z
    (δdrift z * P2_bg p -
      4 * (J_bg.Ω₀ p) ^ 2 *
        linRicci4 (jetDoubleNullMetric4 J₀) (linJetMetric4 J₀ δJ₀) p 1 2 -
      8 * J_bg.Ω₀ p * δJ₀.Ω₀ p * ricci4 (jetDoubleNullMetric4 J₀) p 1 2) / μ_div
  let δP3 := fun z : Vec4 =>
    let p := projH4 z
    (δdrift z * P3_bg p -
      4 * (J_bg.Ω₀ p) ^ 2 *
        linRicci4 (jetDoubleNullMetric4 J₀) (linJetMetric4 J₀ δJ₀) p 1 3 -
      8 * J_bg.Ω₀ p * δJ₀.Ω₀ p * ricci4 (jetDoubleNullMetric4 J₀) p 1 3) / μ_div
  let q2 := fun z : Vec4 =>
    let p := projH4 z
    δP2 z + δJ₀.g22 p * J_bg.b12 p + δJ₀.g23 p * J_bg.b13 p
  let q3 := fun z : Vec4 =>
    let p := projH4 z
    δP3 z + δJ₀.g23 p * J_bg.b12 p + δJ₀.g33 p * J_bg.b13 p
  { Ω₀   := δJ₀.Ω₀
    g22  := δJ₀.g22
    g23  := δJ₀.g23
    g33  := δJ₀.g33
    b12  := fun z => -(J_bg.g33 (projH4 z) * q2 z - J_bg.g23 (projH4 z) * q3 z) / Δ₀ (projH4 z)
    b13  := fun z => -(-J_bg.g23 (projH4 z) * q2 z + J_bg.g22 (projH4 z) * q3 z) / Δ₀ (projH4 z)
    k22  := fun _ => 0
    k23  := fun _ => 0
    k33  := fun _ => 0
    w1   := fun _ => 0
    b22  := fun _ => 0
    b23  := fun _ => 0
    h22  := fun _ => 0
    h23  := fun _ => 0
    h33  := fun _ => 0
    w2   := fun _ => 0
    b32  := fun _ => 0
    b33  := fun _ => 0
    tau3 := fun _ => 0 }

/-- Pointwise linearized Stage-2 RHS around `J_bg = unitKerrVacJet b hb c`. -/
def linStage2RHS (b : ℝ) (hb : |b| < 1) (c : Bool)
    (δJ₁ : DoubleNullJetData4) (z : Vec4) (i : Fin 3) : ℝ :=
  let J_bg := unitKerrVacJet b hb c
  let J₁ := J_bg.toStage1
  let p := projH4 z
  let k_bg : Fin 3 → ℝ := ![J_bg.k22 p, J_bg.k23 p, J_bg.k33 p]
  (∑ j : Fin 3, linStage2Mat4 J_bg.g22 J_bg.g23 J_bg.g33 δJ₁.g22 δJ₁.g23 δJ₁.g33 i j p * k_bg j) -
    2 * (J_bg.Ω₀ p) ^ 2 *
      linRicci4 (jetDoubleNullMetric4 J₁) (linJetMetric4 J₁ δJ₁) p (tanPairA i) (tanPairB i) -
    4 * J_bg.Ω₀ p * δJ₁.Ω₀ p *
      ricci4 (jetDoubleNullMetric4 J₁) p (tanPairA i) (tanPairB i)

/-- Pointwise linearized Stage-2 solver (weight `E⁻¹`, divisor `-κ_ℋ(b)`). -/
def linStage2Step (b : ℝ) (hb : |b| < 1) (c : Bool)
    (δJ₁ : DoubleNullJetData4) : DoubleNullJetData4 where
  Ω₀   := δJ₁.Ω₀
  g22  := δJ₁.g22
  g23  := δJ₁.g23
  g33  := δJ₁.g33
  b12  := δJ₁.b12
  b13  := δJ₁.b13
  k22  := fun z => linStage2RHS b hb c δJ₁ z 0 / (-unitKerrKappa b)
  k23  := fun z => linStage2RHS b hb c δJ₁ z 1 / (-unitKerrKappa b)
  k33  := fun z => linStage2RHS b hb c δJ₁ z 2 / (-unitKerrKappa b)
  w1   := fun _ => 0
  b22  := fun _ => 0
  b23  := fun _ => 0
  h22  := fun _ => 0
  h23  := fun _ => 0
  h33  := fun _ => 0
  w2   := fun _ => 0
  b32  := fun _ => 0
  b33  := fun _ => 0
  tau3 := fun _ => 0

/-- Pointwise linearized Stage-3 solver (weight `E⁻¹`, divisor `-κ_ℋ(b)`). -/
def linStage3Step (b : ℝ) (hb : |b| < 1) (c : Bool)
    (δJ₂ : DoubleNullJetData4) : DoubleNullJetData4 :=
  let J_bg := unitKerrVacJet b hb c
  let J₂ := J_bg.toStage2
  { Ω₀   := δJ₂.Ω₀
    g22  := δJ₂.g22
    g23  := δJ₂.g23
    g33  := δJ₂.g33
    b12  := δJ₂.b12
    b13  := δJ₂.b13
    k22  := δJ₂.k22
    k23  := δJ₂.k23
    k33  := δJ₂.k33
    w1   := fun z =>
      ((1 / 2 : ℝ) *
        linRicci4 (jetDoubleNullMetric4 J₂) (linJetMetric4 J₂ δJ₂) (projH4 z) 0 1 -
        0 * δJ₂.Ω₀ (projH4 z)) / (-unitKerrKappa b)
    b22  := fun _ => 0
    b23  := fun _ => 0
    h22  := fun _ => 0
    h23  := fun _ => 0
    h33  := fun _ => 0
    w2   := fun _ => 0
    b32  := fun _ => 0
    b33  := fun _ => 0
    tau3 := fun _ => 0 }

/-- Pointwise algebraic linearized Stage-4 solver (`δΩ₀ = 0`). -/
def linStage4Step (b : ℝ) (hb : |b| < 1) (c : Bool)
    (δJ₃ : DoubleNullJetData4) : DoubleNullJetData4 :=
  let J_bg := unitKerrVacJet b hb c
  let J₃ := J_bg.toStage3
  let Δ₀ := fun z : Vec4 => J_bg.g22 z * J_bg.g33 z - (J_bg.g23 z) ^ 2
  let q2 := fun z : Vec4 =>
    let p := projH4 z
    4 * (J_bg.Ω₀ p) ^ 2 *
      linRicci4 (jetDoubleNullMetric4 J₃) (linJetMetric4 J₃ δJ₃) p 0 2 +
      δJ₃.g22 p * J_bg.b22 p + δJ₃.g23 p * J_bg.b23 p
  let q3 := fun z : Vec4 =>
    let p := projH4 z
    4 * (J_bg.Ω₀ p) ^ 2 *
      linRicci4 (jetDoubleNullMetric4 J₃) (linJetMetric4 J₃ δJ₃) p 0 3 +
      δJ₃.g23 p * J_bg.b22 p + δJ₃.g33 p * J_bg.b23 p
  { Ω₀   := δJ₃.Ω₀
    g22  := δJ₃.g22
    g23  := δJ₃.g23
    g33  := δJ₃.g33
    b12  := δJ₃.b12
    b13  := δJ₃.b13
    k22  := δJ₃.k22
    k23  := δJ₃.k23
    k33  := δJ₃.k33
    w1   := δJ₃.w1
    b22  := fun z => -(J_bg.g33 (projH4 z) * q2 z - J_bg.g23 (projH4 z) * q3 z) / Δ₀ (projH4 z)
    b23  := fun z => -(-J_bg.g23 (projH4 z) * q2 z + J_bg.g22 (projH4 z) * q3 z) / Δ₀ (projH4 z)
    h22  := fun _ => 0
    h23  := fun _ => 0
    h33  := fun _ => 0
    w2   := fun _ => 0
    b32  := fun _ => 0
    b33  := fun _ => 0
    tau3 := fun _ => 0 }

/-- Symmetric covariant linearized Stage-5 RHS (`i ∈ {0, 1, 2}` for `(2,2), (2,3), (3,3)`). -/
def linStage5SymRHS (b : ℝ) (hb : |b| < 1) (c : Bool)
    (δJ₄ : DoubleNullJetData4) (z : Vec4) (i : Fin 3) : ℝ :=
  let J_bg := unitKerrVacJet b hb c
  let J₄ := J_bg.toStage4
  let p := projH4 z
  let h_bg : Fin 3 → ℝ := ![J_bg.h22 p, J_bg.h23 p, J_bg.h33 p]
  (∑ j : Fin 3, linStage2Mat4 J_bg.g22 J_bg.g23 J_bg.g33 δJ₄.g22 δJ₄.g23 δJ₄.g33 i j p * h_bg j) -
    2 * (J_bg.Ω₀ p) ^ 2 *
      pderiv4 0
        (fun w => linRicci4 (jetDoubleNullMetric4 J₄) (linJetMetric4 J₄ δJ₄) w
          (tanPairA i) (tanPairB i)) p

/-- Stage-0 eigenmode jet perturbation `δg_{AB}(z) = E(z)⁻¹ H_{AB}(z₂, z₃)` (`δΩ₀ = 0`) for `𝒬_shear`. -/
def qShearSym2InitJet (b : ℝ) (H22 H23 H33 : Pt2 → ℝ) : DoubleNullJetData4 :=
  { zeroJetData4 with
    g22 := fun z => kerrExpWeight b (-1) z * H22 (z 2, z 3)
    g23 := fun z => kerrExpWeight b (-1) z * H23 (z 2, z 3)
    g33 := fun z => kerrExpWeight b (-1) z * H33 (z 2, z 3) }

/-- Stage-0 eigenmode lapse perturbation `δΩ₀(z) = (1/2) E(z)^{-1/2} ω_in(z₂, z₃)` (`δg = 0`) for `𝒬_shear`. -/
def qShearOmegaInitJet (b : ℝ) (ω_in : Pt2 → ℝ) : DoubleNullJetData4 :=
  { zeroJetData4 with
    Ω₀ := fun z => (1 / 2 : ℝ) * kerrExpWeight b (-1 / 2) z * ω_in (z 2, z 3) }

/-- Stage-0 eigenmode shear perturbation `δg_{AB}(z) = κ_ℋ(b) E(z)⁻² H_{AB}(z₂, z₃)` (`δΩ₀ = 0`) for `𝒫_sub`. -/
def pSubInitJet (b : ℝ) (H22 H23 H33 : Pt2 → ℝ) : DoubleNullJetData4 :=
  { zeroJetData4 with
    g22 := fun z => unitKerrKappa b * kerrExpWeight b (-2) z * H22 (z 2, z 3)
    g23 := fun z => unitKerrKappa b * kerrExpWeight b (-2) z * H23 (z 2, z 3)
    g33 := fun z => unitKerrKappa b * kerrExpWeight b (-2) z * H33 (z 2, z 3) }

/-- Stage-3 pure-`K` eigenmode perturbation `δk_{AB}(z) = E(z)⁻¹ K_{AB}(z₂, z₃)` (`δg = δb₁ = δw₁ = 0`). -/
def pSubKOnlyJet3 (b : ℝ) (K22 K23 K33 : Pt2 → ℝ) : DoubleNullJetData4 :=
  { zeroJetData4 with
    k22 := fun z => kerrExpWeight b (-1) z * K22 (z 2, z 3)
    k23 := fun z => kerrExpWeight b (-1) z * K23 (z 2, z 3)
    k33 := fun z => kerrExpWeight b (-1) z * K33 (z 2, z 3) }

/-- Stage-3 pure-`W₁` eigenmode perturbation `δw₁(z) = E(z)⁻¹ W₁(z₂, z₃)` (`δg = δb₁ = δk = 0`). -/
def pSubW1OnlyJet3 (b : ℝ) (W1 : Pt2 → ℝ) : DoubleNullJetData4 :=
  { zeroJetData4 with
    w1 := fun z => kerrExpWeight b (-1) z * W1 (z 2, z 3) }

/-- Pointwise single-slice (`v = 1`) symmetric-tensor block of `𝒬_shear` (order `≤ 2`). -/
def kerrF2Sym2Pointwise (b : ℝ) (hb : |b| < 1) (c : Bool)
    (H22 H23 H33 : Pt2 → ℝ) (i : Fin 3) (p : Pt2) : ℝ :=
  linStage2RHS b hb c
    (linStage1Step (-unitKerrKappa b) b hb c (qShearSym2InitJet b H22 H23 H33))
    (slicePt4 p) i

/-- Pointwise single-slice (`v = 1`) lapse-scalar block of `𝒬_shear` (order `≤ 2`). -/
def kerrF2OmegaPointwise (b : ℝ) (hb : |b| < 1) (c : Bool)
    (ω_in : Pt2 → ℝ) (i : Fin 3) (p : Pt2) : ℝ :=
  linStage2RHS b hb c
    (linStage1Step (-unitKerrKappa b) b hb c (qShearOmegaInitJet b ω_in))
    (slicePt4 p) i

/-- Pointwise single-slice (`v = 1`) Stage-2 `K` extractor of `𝒫_sub` (order `≤ 2`). -/
def kerrKFullPointwise (b : ℝ) (hb : |b| < 1) (c : Bool)
    (H22 H23 H33 : Pt2 → ℝ) (i : Fin 3) (p : Pt2) : ℝ :=
  let δJ₂ := linStage2Step b hb c
    (linStage1Step (-2 * unitKerrKappa b) b hb c (pSubInitJet b H22 H23 H33))
  match i with
  | 0 => δJ₂.k22 (slicePt4 p)
  | 1 => δJ₂.k23 (slicePt4 p)
  | 2 => δJ₂.k33 (slicePt4 p)

/-- Pointwise single-slice (`v = 1`) Stage-3 `W₁` extractor of `𝒫_sub` (order `≤ 2`). -/
def kerrW1RawPointwise (b : ℝ) (hb : |b| < 1) (c : Bool)
    (H22 H23 H33 : Pt2 → ℝ) (p : Pt2) : ℝ :=
  let δJ₃ := linStage3Step b hb c
    (linStage2Step b hb c
      (linStage1Step (-2 * unitKerrKappa b) b hb c (pSubInitJet b H22 H23 H33)))
  δJ₃.w1 (slicePt4 p)

/-- Pointwise single-slice (`v = 1`) Stage 4–5 pure-`K` sub-operator of `𝒫_sub` (order `≤ 2`). -/
def kerrBSubKOnlyPointwise (b : ℝ) (hb : |b| < 1) (c : Bool)
    (K22 K23 K33 : Pt2 → ℝ) (i : Fin 3) (p : Pt2) : ℝ :=
  linStage5SymRHS b hb c
    (linStage4Step b hb c (pSubKOnlyJet3 b K22 K23 K33))
    (slicePt4 p) i

/-- Pointwise single-slice (`v = 1`) Stage 4–5 pure-`W₁` sub-operator of `𝒫_sub` (order `≤ 2`, top symbol `0`). -/
def kerrBSubW1Pointwise (b : ℝ) (hb : |b| < 1) (c : Bool)
    (W1 : Pt2 → ℝ) (i : Fin 3) (p : Pt2) : ℝ :=
  linStage5SymRHS b hb c
    (linStage4Step b hb c (pSubW1OnlyJet3 b W1))
    (slicePt4 p) i

/-- Pointwise single-slice (`v = 1`) full Stage 1–5 cascade of `𝒫_sub` (order `≤ 4`). -/
def kerrF5Pointwise (b : ℝ) (hb : |b| < 1) (c : Bool)
    (H22 H23 H33 : Pt2 → ℝ) (i : Fin 3) (p : Pt2) : ℝ :=
  linStage5SymRHS b hb c
    (linStage4Step b hb c
      (linStage3Step b hb c
        (linStage2Step b hb c
          (linStage1Step (-2 * unitKerrKappa b) b hb c (pSubInitJet b H22 H23 H33)))))
    (slicePt4 p) i

/-- Pointwise single-slice (`v = 1`) lower-order remainder of `𝒫_sub` (genuinely order `≤ 3`!). -/
def kerrRSub3Pointwise (b : ℝ) (hb : |b| < 1) (c : Bool)
    (H22 H23 H33 : Pt2 → ℝ) (i : Fin 3) (p : Pt2) : ℝ :=
  kerrF5Pointwise b hb c H22 H23 H33 i p -
    kerrBSubKOnlyPointwise b hb c
      (kerrKFullPointwise b hb c H22 H23 H33 0)
      (kerrKFullPointwise b hb c H22 H23 H33 1)
      (kerrKFullPointwise b hb c H22 H23 H33 2) i p -
    kerrBSubW1Pointwise b hb c (kerrW1RawPointwise b hb c H22 H23 H33) i p

/-- Joint `C^∞` smoothness on `Set.univ ×ˢ cylH4 0 2` of a `Pt2`-parameterized `DoubleNullJetData4`
family `δJ : Pt2 → DoubleNullJetData4`. -/
structure JetFamilySmoothOn4 (δJ : Pt2 → DoubleNullJetData4) : Prop where
  hΩ₀   : ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => (δJ q.1).Ω₀ q.2) (Set.univ ×ˢ cylH4 0 2)
  hg22  : ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => (δJ q.1).g22 q.2) (Set.univ ×ˢ cylH4 0 2)
  hg23  : ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => (δJ q.1).g23 q.2) (Set.univ ×ˢ cylH4 0 2)
  hg33  : ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => (δJ q.1).g33 q.2) (Set.univ ×ˢ cylH4 0 2)
  hb12  : ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => (δJ q.1).b12 q.2) (Set.univ ×ˢ cylH4 0 2)
  hb13  : ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => (δJ q.1).b13 q.2) (Set.univ ×ˢ cylH4 0 2)
  hk22  : ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => (δJ q.1).k22 q.2) (Set.univ ×ˢ cylH4 0 2)
  hk23  : ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => (δJ q.1).k23 q.2) (Set.univ ×ˢ cylH4 0 2)
  hk33  : ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => (δJ q.1).k33 q.2) (Set.univ ×ˢ cylH4 0 2)
  hw1   : ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => (δJ q.1).w1 q.2) (Set.univ ×ˢ cylH4 0 2)
  hb22  : ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => (δJ q.1).b22 q.2) (Set.univ ×ˢ cylH4 0 2)
  hb23  : ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => (δJ q.1).b23 q.2) (Set.univ ×ˢ cylH4 0 2)
  hh22  : ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => (δJ q.1).h22 q.2) (Set.univ ×ˢ cylH4 0 2)
  hh23  : ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => (δJ q.1).h23 q.2) (Set.univ ×ˢ cylH4 0 2)
  hh33  : ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => (δJ q.1).h33 q.2) (Set.univ ×ˢ cylH4 0 2)
  hw2   : ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => (δJ q.1).w2 q.2) (Set.univ ×ˢ cylH4 0 2)
  hb32  : ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => (δJ q.1).b32 q.2) (Set.univ ×ˢ cylH4 0 2)
  hb33  : ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => (δJ q.1).b33 q.2) (Set.univ ×ˢ cylH4 0 2)
  htau3 : ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => (δJ q.1).tau3 q.2) (Set.univ ×ˢ cylH4 0 2)

lemma JetFamilySmoothOn4.add {δJ₁ δJ₂ : Pt2 → DoubleNullJetData4}
    (h₁ : JetFamilySmoothOn4 δJ₁) (h₂ : JetFamilySmoothOn4 δJ₂) :
    JetFamilySmoothOn4 (fun p => addJetData4 (δJ₁ p) (δJ₂ p)) :=
  ⟨h₁.hΩ₀.add h₂.hΩ₀, h₁.hg22.add h₂.hg22, h₁.hg23.add h₂.hg23, h₁.hg33.add h₂.hg33,
   h₁.hb12.add h₂.hb12, h₁.hb13.add h₂.hb13, h₁.hk22.add h₂.hk22, h₁.hk23.add h₂.hk23,
   h₁.hk33.add h₂.hk33, h₁.hw1.add h₂.hw1, h₁.hb22.add h₂.hb22, h₁.hb23.add h₂.hb23,
   h₁.hh22.add h₂.hh22, h₁.hh23.add h₂.hh23, h₁.hh33.add h₂.hh33, h₁.hw2.add h₂.hw2,
   h₁.hb32.add h₂.hb32, h₁.hb33.add h₂.hb33, h₁.htau3.add h₂.htau3⟩

lemma JetFamilySmoothOn4.smul (c : ℝ) {δJ : Pt2 → DoubleNullJetData4}
    (h : JetFamilySmoothOn4 δJ) :
    JetFamilySmoothOn4 (fun p => smulJetData4 c (δJ p)) :=
  ⟨contDiffOn_const.mul h.hΩ₀, contDiffOn_const.mul h.hg22, contDiffOn_const.mul h.hg23,
   contDiffOn_const.mul h.hg33, contDiffOn_const.mul h.hb12, contDiffOn_const.mul h.hb13,
   contDiffOn_const.mul h.hk22, contDiffOn_const.mul h.hk23, contDiffOn_const.mul h.hk33,
   contDiffOn_const.mul h.hw1, contDiffOn_const.mul h.hb22, contDiffOn_const.mul h.hb23,
   contDiffOn_const.mul h.hh22, contDiffOn_const.mul h.hh23, contDiffOn_const.mul h.hh33,
   contDiffOn_const.mul h.hw2, contDiffOn_const.mul h.hb32, contDiffOn_const.mul h.hb33,
   contDiffOn_const.mul h.htau3⟩

private lemma contDiff_prodProjH4 :
    ContDiff ℝ smoothOrder (fun q : Pt2 × Vec4 => (q.1, projH4 q.2)) :=
  contDiff_fst.prodMk (contDiff_projH4.comp contDiff_snd)

private lemma mapsTo_prodProjH4 :
    MapsTo (fun q : Pt2 × Vec4 => (q.1, projH4 q.2))
      (Set.univ ×ˢ cylH4 0 2) (Set.univ ×ˢ cylH4 0 2) :=
  fun _ hq => ⟨trivial, projH4_mem_cylH4.mpr hq.2⟩

private lemma contDiff_pt2PairOfProd :
    ContDiff ℝ smoothOrder (fun q : Pt2 × Vec4 => (q.1, (q.2 2, q.2 3))) :=
  contDiff_fst.prodMk
    (((coordCLM4 2).contDiff.comp contDiff_snd).prodMk
      ((coordCLM4 3).contDiff.comp contDiff_snd))

lemma contDiff_uncurry_shiftedMon2D (c : ℝ) (m n : ℕ) :
    ContDiff ℝ smoothOrder (fun q : Pt2 × Pt2 => shiftedMon2D c m n q.1 q.2) := by
  unfold shiftedMon2D
  exact (contDiff_const.mul
    (((contDiff_fst.comp contDiff_snd).sub (contDiff_fst.comp contDiff_fst)).pow m)).mul
    (((contDiff_snd.comp contDiff_snd).sub (contDiff_snd.comp contDiff_fst)).pow n)

lemma contDiff_uncurry_taylorMon2 (i : Fin 6) :
    ContDiff ℝ smoothOrder (fun q : Pt2 × Pt2 => taylorMon2 i q.1 q.2) := by
  fin_cases i <;> exact contDiff_uncurry_shiftedMon2D _ _ _

lemma contDiff_uncurry_taylorMon3 (i : Fin 10) :
    ContDiff ℝ smoothOrder (fun q : Pt2 × Pt2 => taylorMon3 i q.1 q.2) := by
  fin_cases i <;> exact contDiff_uncurry_shiftedMon2D _ _ _

lemma jetFamilySmoothOn4_qShearSym2 (b : ℝ) {F22 F23 F33 : Pt2 → Pt2 → ℝ}
    (h22 : ContDiff ℝ smoothOrder (Function.uncurry F22))
    (h23 : ContDiff ℝ smoothOrder (Function.uncurry F23))
    (h33 : ContDiff ℝ smoothOrder (Function.uncurry F33)) :
    JetFamilySmoothOn4 (fun p => qShearSym2InitJet b (F22 p) (F23 p) (F33 p)) := by
  have hw : ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => kerrExpWeight b (-1) q.2)
      (Set.univ ×ˢ cylH4 0 2) := ((contDiff_kerrExpWeight b (-1)).comp contDiff_snd).contDiffOn
  exact ⟨contDiffOn_const,
    hw.mul (h22.comp contDiff_pt2PairOfProd).contDiffOn,
    hw.mul (h23.comp contDiff_pt2PairOfProd).contDiffOn,
    hw.mul (h33.comp contDiff_pt2PairOfProd).contDiffOn,
    contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const,
    contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const,
    contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const⟩

lemma jetFamilySmoothOn4_qShearOmega (b : ℝ) {Fω : Pt2 → Pt2 → ℝ}
    (hω : ContDiff ℝ smoothOrder (Function.uncurry Fω)) :
    JetFamilySmoothOn4 (fun p => qShearOmegaInitJet b (Fω p)) := by
  have hw : ContDiffOn ℝ smoothOrder
      (fun q : Pt2 × Vec4 => (1 / 2 : ℝ) * kerrExpWeight b (-1 / 2) q.2)
      (Set.univ ×ˢ cylH4 0 2) :=
    contDiffOn_const.mul ((contDiff_kerrExpWeight b (-1 / 2)).comp contDiff_snd).contDiffOn
  exact ⟨hw.mul (hω.comp contDiff_pt2PairOfProd).contDiffOn,
    contDiffOn_const, contDiffOn_const, contDiffOn_const,
    contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const,
    contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const,
    contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const⟩

lemma jetFamilySmoothOn4_pSub (b : ℝ) {F22 F23 F33 : Pt2 → Pt2 → ℝ}
    (h22 : ContDiff ℝ smoothOrder (Function.uncurry F22))
    (h23 : ContDiff ℝ smoothOrder (Function.uncurry F23))
    (h33 : ContDiff ℝ smoothOrder (Function.uncurry F33)) :
    JetFamilySmoothOn4 (fun p => pSubInitJet b (F22 p) (F23 p) (F33 p)) := by
  have hw : ContDiffOn ℝ smoothOrder
      (fun q : Pt2 × Vec4 => unitKerrKappa b * kerrExpWeight b (-2) q.2)
      (Set.univ ×ˢ cylH4 0 2) :=
    contDiffOn_const.mul ((contDiff_kerrExpWeight b (-2)).comp contDiff_snd).contDiffOn
  exact ⟨contDiffOn_const,
    hw.mul (h22.comp contDiff_pt2PairOfProd).contDiffOn,
    hw.mul (h23.comp contDiff_pt2PairOfProd).contDiffOn,
    hw.mul (h33.comp contDiff_pt2PairOfProd).contDiffOn,
    contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const,
    contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const,
    contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const⟩

lemma jetFamilySmoothOn4_pSubKOnly (b : ℝ) {F22 F23 F33 : Pt2 → Pt2 → ℝ}
    (h22 : ContDiff ℝ smoothOrder (Function.uncurry F22))
    (h23 : ContDiff ℝ smoothOrder (Function.uncurry F23))
    (h33 : ContDiff ℝ smoothOrder (Function.uncurry F33)) :
    JetFamilySmoothOn4 (fun p => pSubKOnlyJet3 b (F22 p) (F23 p) (F33 p)) := by
  have hw : ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => kerrExpWeight b (-1) q.2)
      (Set.univ ×ˢ cylH4 0 2) := ((contDiff_kerrExpWeight b (-1)).comp contDiff_snd).contDiffOn
  exact ⟨contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const,
    contDiffOn_const, contDiffOn_const,
    hw.mul (h22.comp contDiff_pt2PairOfProd).contDiffOn,
    hw.mul (h23.comp contDiff_pt2PairOfProd).contDiffOn,
    hw.mul (h33.comp contDiff_pt2PairOfProd).contDiffOn,
    contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const,
    contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const⟩

lemma jetFamilySmoothOn4_pSubW1Only (b : ℝ) {FW : Pt2 → Pt2 → ℝ}
    (hW : ContDiff ℝ smoothOrder (Function.uncurry FW)) :
    JetFamilySmoothOn4 (fun p => pSubW1OnlyJet3 b (FW p)) := by
  have hw : ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => kerrExpWeight b (-1) q.2)
      (Set.univ ×ˢ cylH4 0 2) := ((contDiff_kerrExpWeight b (-1)).comp contDiff_snd).contDiffOn
  exact ⟨contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const,
    contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const,
    hw.mul (hW.comp contDiff_pt2PairOfProd).contDiffOn,
    contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const,
    contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const⟩

lemma contDiffOn_uncurry_linJetMetric4
    {J₀ : DoubleNullJetData4}
    (hJ₀ : JetFamilySmoothOn4 (fun _ => J₀))
    {δJ : Pt2 → DoubleNullJetData4} (hδJ : JetFamilySmoothOn4 δJ)
    (a d : Fin 4) :
    ContDiffOn ℝ smoothOrder
      (fun q : Pt2 × Vec4 => linJetMetric4 J₀ (δJ q.1) q.2 a d)
      (Set.univ ×ˢ cylH4 0 2) := by
  let W : Set (Pt2 × Vec4) := Set.univ ×ˢ cylH4 0 2
  have hp : ∀ {f : Pt2 × Vec4 → ℝ}, ContDiffOn ℝ smoothOrder f W →
      ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => f (q.1, projH4 q.2)) W :=
    fun hf => hf.comp contDiff_prodProjH4.contDiffOn mapsTo_prodProjH4
  have hu : ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => q.2 0) W :=
    ((coordCLM4 0).contDiff.comp contDiff_snd).contDiffOn
  have hew : ContDiffOn ℝ smoothOrder
      (fun q : Pt2 × Vec4 =>
        Real.exp (q.2 0 * J₀.w1 (projH4 q.2) + (1 / 2 : ℝ) * (q.2 0) ^ 2 * J₀.w2 (projH4 q.2))) W :=
    Real.contDiff_exp.comp_contDiffOn
      ((hu.mul (hp hJ₀.hw1)).add ((contDiffOn_const.mul (hu.pow 2)).mul (hp hJ₀.hw2)))
  have hΩ : ContDiffOn ℝ smoothOrder
      (fun q : Pt2 × Vec4 =>
        J₀.Ω₀ (projH4 q.2) *
          Real.exp (q.2 0 * J₀.w1 (projH4 q.2) + (1 / 2 : ℝ) * (q.2 0) ^ 2 * J₀.w2 (projH4 q.2))) W :=
    (hp hJ₀.hΩ₀).mul hew
  have hdΩ : ContDiffOn ℝ smoothOrder
      (fun q : Pt2 × Vec4 =>
        (δJ q.1).Ω₀ (projH4 q.2) *
          Real.exp (q.2 0 * J₀.w1 (projH4 q.2) + (1 / 2 : ℝ) * (q.2 0) ^ 2 * J₀.w2 (projH4 q.2)) +
        (J₀.Ω₀ (projH4 q.2) *
          Real.exp (q.2 0 * J₀.w1 (projH4 q.2) + (1 / 2 : ℝ) * (q.2 0) ^ 2 * J₀.w2 (projH4 q.2))) *
          (q.2 0 * (δJ q.1).w1 (projH4 q.2) + (1 / 2 : ℝ) * (q.2 0) ^ 2 * (δJ q.1).w2 (projH4 q.2))) W :=
    ((hp hδJ.hΩ₀).mul hew).add
      (hΩ.mul ((hu.mul (hp hδJ.hw1)).add ((contDiffOn_const.mul (hu.pow 2)).mul (hp hδJ.hw2))))
  have hdom : ContDiffOn ℝ smoothOrder
      (fun q : Pt2 × Vec4 =>
        -4 * (J₀.Ω₀ (projH4 q.2) *
          Real.exp (q.2 0 * J₀.w1 (projH4 q.2) + (1 / 2 : ℝ) * (q.2 0) ^ 2 * J₀.w2 (projH4 q.2))) *
        ((δJ q.1).Ω₀ (projH4 q.2) *
          Real.exp (q.2 0 * J₀.w1 (projH4 q.2) + (1 / 2 : ℝ) * (q.2 0) ^ 2 * J₀.w2 (projH4 q.2)) +
        (J₀.Ω₀ (projH4 q.2) *
          Real.exp (q.2 0 * J₀.w1 (projH4 q.2) + (1 / 2 : ℝ) * (q.2 0) ^ 2 * J₀.w2 (projH4 q.2))) *
          (q.2 0 * (δJ q.1).w1 (projH4 q.2) + (1 / 2 : ℝ) * (q.2 0) ^ 2 * (δJ q.1).w2 (projH4 q.2)))) W :=
    (contDiffOn_const.mul hΩ).mul hdΩ
  have hb2 : ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => jetBeta2 J₀ q.2) W :=
    ((hu.mul (hp hJ₀.hb12)).add ((contDiffOn_const.mul (hu.pow 2)).mul (hp hJ₀.hb22))).add
      ((contDiffOn_const.mul (hu.pow 3)).mul (hp hJ₀.hb32))
  have hb3 : ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => jetBeta3 J₀ q.2) W :=
    ((hu.mul (hp hJ₀.hb13)).add ((contDiffOn_const.mul (hu.pow 2)).mul (hp hJ₀.hb23))).add
      ((contDiffOn_const.mul (hu.pow 3)).mul (hp hJ₀.hb33))
  have hdb2 : ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => jetBeta2 (δJ q.1) q.2) W :=
    ((hu.mul (hp hδJ.hb12)).add ((contDiffOn_const.mul (hu.pow 2)).mul (hp hδJ.hb22))).add
      ((contDiffOn_const.mul (hu.pow 3)).mul (hp hδJ.hb32))
  have hdb3 : ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => jetBeta3 (δJ q.1) q.2) W :=
    ((hu.mul (hp hδJ.hb13)).add ((contDiffOn_const.mul (hu.pow 2)).mul (hp hδJ.hb23))).add
      ((contDiffOn_const.mul (hu.pow 3)).mul (hp hδJ.hb33))
  have hg22 : ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => jetGamma22 J₀ q.2) W :=
    (((hp hJ₀.hg22).add (hu.mul (hp hJ₀.hk22))).add
      ((contDiffOn_const.mul (hu.pow 2)).mul (hp hJ₀.hh22))).add
      (((contDiffOn_const.mul (hu.pow 3)).mul (hp hJ₀.htau3)).mul (hp hJ₀.hg22))
  have hg23 : ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => jetGamma23 J₀ q.2) W :=
    (((hp hJ₀.hg23).add (hu.mul (hp hJ₀.hk23))).add
      ((contDiffOn_const.mul (hu.pow 2)).mul (hp hJ₀.hh23))).add
      (((contDiffOn_const.mul (hu.pow 3)).mul (hp hJ₀.htau3)).mul (hp hJ₀.hg23))
  have hg33 : ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => jetGamma33 J₀ q.2) W :=
    (((hp hJ₀.hg33).add (hu.mul (hp hJ₀.hk33))).add
      ((contDiffOn_const.mul (hu.pow 2)).mul (hp hJ₀.hh33))).add
      (((contDiffOn_const.mul (hu.pow 3)).mul (hp hJ₀.htau3)).mul (hp hJ₀.hg33))
  have hdg22 : ContDiffOn ℝ smoothOrder
      (fun q : Pt2 × Vec4 =>
        (δJ q.1).g22 (projH4 q.2) + q.2 0 * (δJ q.1).k22 (projH4 q.2) +
        (1 / 2 : ℝ) * (q.2 0) ^ 2 * (δJ q.1).h22 (projH4 q.2) +
        (1 / 12 : ℝ) * (q.2 0) ^ 3 *
          ((δJ q.1).tau3 (projH4 q.2) * J₀.g22 (projH4 q.2) +
           J₀.tau3 (projH4 q.2) * (δJ q.1).g22 (projH4 q.2))) W :=
    (((hp hδJ.hg22).add (hu.mul (hp hδJ.hk22))).add
      ((contDiffOn_const.mul (hu.pow 2)).mul (hp hδJ.hh22))).add
      ((contDiffOn_const.mul (hu.pow 3)).mul
        (((hp hδJ.htau3).mul (hp hJ₀.hg22)).add ((hp hJ₀.htau3).mul (hp hδJ.hg22))))
  have hdg23 : ContDiffOn ℝ smoothOrder
      (fun q : Pt2 × Vec4 =>
        (δJ q.1).g23 (projH4 q.2) + q.2 0 * (δJ q.1).k23 (projH4 q.2) +
        (1 / 2 : ℝ) * (q.2 0) ^ 2 * (δJ q.1).h23 (projH4 q.2) +
        (1 / 12 : ℝ) * (q.2 0) ^ 3 *
          ((δJ q.1).tau3 (projH4 q.2) * J₀.g23 (projH4 q.2) +
           J₀.tau3 (projH4 q.2) * (δJ q.1).g23 (projH4 q.2))) W :=
    (((hp hδJ.hg23).add (hu.mul (hp hδJ.hk23))).add
      ((contDiffOn_const.mul (hu.pow 2)).mul (hp hδJ.hh23))).add
      ((contDiffOn_const.mul (hu.pow 3)).mul
        (((hp hδJ.htau3).mul (hp hJ₀.hg23)).add ((hp hJ₀.htau3).mul (hp hδJ.hg23))))
  have hdg33 : ContDiffOn ℝ smoothOrder
      (fun q : Pt2 × Vec4 =>
        (δJ q.1).g33 (projH4 q.2) + q.2 0 * (δJ q.1).k33 (projH4 q.2) +
        (1 / 2 : ℝ) * (q.2 0) ^ 2 * (δJ q.1).h33 (projH4 q.2) +
        (1 / 12 : ℝ) * (q.2 0) ^ 3 *
          ((δJ q.1).tau3 (projH4 q.2) * J₀.g33 (projH4 q.2) +
           J₀.tau3 (projH4 q.2) * (δJ q.1).g33 (projH4 q.2))) W :=
    (((hp hδJ.hg33).add (hu.mul (hp hδJ.hk33))).add
      ((contDiffOn_const.mul (hu.pow 2)).mul (hp hδJ.hh33))).add
      ((contDiffOn_const.mul (hu.pow 3)).mul
        (((hp hδJ.htau3).mul (hp hJ₀.hg33)).add ((hp hJ₀.htau3).mul (hp hδJ.hg33))))
  have hds2 := ((((hdg22.mul hb2).add (hg22.mul hdb2)).add (hdg23.mul hb3)).add (hg23.mul hdb3)).neg
  have hds3 := ((((hdg23.mul hb2).add (hg23.mul hdb2)).add (hdg33.mul hb3)).add (hg33.mul hdb3)).neg
  have hc2 : ContDiffOn ℝ smoothOrder (fun _ : Pt2 × Vec4 => (2 : ℝ)) W := contDiffOn_const
  have hdg11 :=
    ((((((hdg22.mul (hb2.pow 2)).add (((hc2.mul hg22).mul hb2).mul hdb2)).add
      (((hc2.mul hdg23).mul hb2).mul hb3)).add
      (((hc2.mul hg23).mul hdb2).mul hb3)).add
      (((hc2.mul hg23).mul hb2).mul hdb3)).add
      (hdg33.mul (hb3.pow 2))).add
      (((hc2.mul hg33).mul hb3).mul hdb3)
  fin_cases a <;> fin_cases d <;>
    simp only [linJetMetric4, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  all_goals
    first
    | exact contDiffOn_const
    | exact hdom
    | exact hdg11
    | exact hds2
    | exact hds3
    | exact hdg22
    | exact hdg23
    | exact hdg33

lemma jetFamilySmoothOn4_unitKerrVacJet (b : ℝ) (hb : |b| < 1) (c : Bool) :
    JetFamilySmoothOn4 (fun _ => unitKerrVacJet b hb c) ∧
    JetFamilySmoothOn4 (fun _ => (unitKerrVacJet b hb c).toStage0) ∧
    JetFamilySmoothOn4 (fun _ => (unitKerrVacJet b hb c).toStage1) ∧
    JetFamilySmoothOn4 (fun _ => (unitKerrVacJet b hb c).toStage2) ∧
    JetFamilySmoothOn4 (fun _ => (unitKerrVacJet b hb c).toStage3) ∧
    JetFamilySmoothOn4 (fun _ => (unitKerrVacJet b hb c).toStage4) := by
  obtain ⟨hΩ, h22, h23, h33, hb12, hb13, hk22, hk23, hk33, hw1, hb22, hb23, hh22, hh23, hh33, hw2⟩ :=
    contDiffOn_unitKerrVacJet_fields b hb c
  have lift : ∀ {f : Vec4 → ℝ}, ContDiffOn ℝ smoothOrder f (cylH4 0 2) →
      ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => f q.2) (Set.univ ×ˢ cylH4 0 2) :=
    fun hf => hf.comp contDiff_snd.contDiffOn fun _ hq => hq.2
  refine ⟨⟨lift hΩ, lift h22, lift h23, lift h33, lift hb12, lift hb13,
      lift hk22, lift hk23, lift hk33, lift hw1, lift hb22, lift hb23,
      lift hh22, lift hh23, lift hh33, lift hw2,
      contDiffOn_const, contDiffOn_const, contDiffOn_const⟩,
    ⟨lift hΩ, lift h22, lift h23, lift h33,
      contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const,
      contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const,
      contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const⟩,
    ⟨lift hΩ, lift h22, lift h23, lift h33, lift hb12, lift hb13,
      contDiffOn_const, contDiffOn_const, contDiffOn_const,
      contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const,
      contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const⟩,
    ⟨lift hΩ, lift h22, lift h23, lift h33, lift hb12, lift hb13,
      lift hk22, lift hk23, lift hk33,
      contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const,
      contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const⟩,
    ⟨lift hΩ, lift h22, lift h23, lift h33, lift hb12, lift hb13,
      lift hk22, lift hk23, lift hk33, lift hw1,
      contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const,
      contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const⟩,
    ⟨lift hΩ, lift h22, lift h23, lift h33, lift hb12, lift hb13,
      lift hk22, lift hk23, lift hk33, lift hw1, lift hb22, lift hb23,
      contDiffOn_const, contDiffOn_const,
      contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const⟩⟩

private lemma contDiffOn_uncurry_stage_linRicci_projH4
    (b : ℝ) (hb : |b| < 1) (c : Bool)
    (J : DoubleNullJetData4)
    (hJ_m : ∀ m : ℕ, JetDataContDiffOn4 (m + 4) 0 2 J)
    (hJ_st0 : J.toStage0 = (unitKerrVacJet b hb c).toStage0)
    (hJ_fam : JetFamilySmoothOn4 (fun _ => J))
    {δJ : Pt2 → DoubleNullJetData4} (hδJ : JetFamilySmoothOn4 δJ) :
    (∀ μ ν : Fin 4,
      ContDiffOn ℝ smoothOrder
        (fun q : Pt2 × Vec4 =>
          linRicci4 (jetDoubleNullMetric4 J) (linJetMetric4 J (δJ q.1)) (projH4 q.2) μ ν)
        (Set.univ ×ˢ cylH4 0 2)) ∧
    (∀ α μ ν : Fin 4,
      ContDiffOn ℝ smoothOrder
        (fun q : Pt2 × Vec4 =>
          pderiv4 α
            (fun w => linRicci4 (jetDoubleNullMetric4 J) (linJetMetric4 J (δJ q.1)) w μ ν)
            (projH4 q.2))
        (Set.univ ×ˢ cylH4 0 2)) ∧
    (∀ μ ν : Fin 4,
      ContDiffOn ℝ smoothOrder
        (fun q : Pt2 × Vec4 => ricci4 (jetDoubleNullMetric4 J) (projH4 q.2) μ ν)
        (Set.univ ×ˢ cylH4 0 2)) := by
  obtain ⟨hU_open, hH_mem, hM_cd, hM_det, _⟩ := unitKerrStage_domain_and_smooth b hb c J hJ_m hJ_st0
  let W_dom : Set (Pt2 × Vec4) := Set.univ ×ˢ jetDoubleNullDomain4 0 2 J
  have hW_open : IsOpen W_dom := isOpen_univ.prod hU_open
  have hW_sub : W_dom ⊆ Set.univ ×ˢ cylH4 0 2 := fun _ hq => ⟨trivial, hq.2.1⟩
  have hg₀_W : ∀ r s : Fin 4,
      ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => jetDoubleNullMetric4 J q.2 r s) W_dom :=
    fun r s => (hM_cd r s).comp contDiff_snd.contDiffOn fun _ hq => hq.2.1
  have hdet₀_W : ∀ q ∈ W_dom, (jetDoubleNullMetric4 J q.2).det ≠ 0 :=
    fun _ hq => hM_det _ hq.2
  have hg₁_W : ∀ r s : Fin 4,
      ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => linJetMetric4 J (δJ q.1) q.2 r s) W_dom :=
    fun r s => (contDiffOn_uncurry_linJetMetric4 hJ_fam hδJ r s).mono hW_sub
  obtain ⟨hlin, hplin⟩ :=
    contDiffOn_uncurry_linRicci4 (g₁ := fun p => linJetMetric4 J (δJ p))
      hW_open hg₀_W hdet₀_W hg₁_W
  have hmaps_dom : MapsTo (fun q : Pt2 × Vec4 => (q.1, projH4 q.2))
      (Set.univ ×ˢ cylH4 0 2) W_dom :=
    fun q hq => ⟨trivial, hH_mem (projH4 q.2) (projH4_mem_cylH4.mpr hq.2) (projH4_zero q.2)⟩
  have hΩ : ∀ w ∈ cylH4 0 2, 0 < J.Ω₀ w := fun w _ => by
    have hΩ_eq : J.Ω₀ = (unitKerrVacJet b hb c).Ω₀ := by
      simpa [DoubleNullJetData4.toStage0] using congrArg DoubleNullJetData4.Ω₀ hJ_st0
    rw [hΩ_eq]; exact collarOmega0_pos _ _ _
  have hg22 : ∀ w ∈ cylH4 0 2, 0 < J.g22 w := fun w _ => by
    have hg_eq : J.g22 = (unitKerrVacJet b hb c).g22 := by
      simpa [DoubleNullJetData4.toStage0] using congrArg DoubleNullJetData4.g22 hJ_st0
    rw [hg_eq]; dsimp [unitKerrVacJet, doubleNullCubicCollarJet4]
    rw [(unitKerrSlice_collarG_eq b (le_of_lt hb) c w).1]
    exact unitKerrHorG22_pos b _
  have hdet0 : ∀ w ∈ cylH4 0 2, 0 < J.g22 w * J.g33 w - (J.g23 w) ^ 2 := fun w _ => by
    have h22 : J.g22 = (unitKerrVacJet b hb c).g22 := by
      simpa [DoubleNullJetData4.toStage0] using congrArg DoubleNullJetData4.g22 hJ_st0
    have h23 : J.g23 = (unitKerrVacJet b hb c).g23 := by
      simpa [DoubleNullJetData4.toStage0] using congrArg DoubleNullJetData4.g23 hJ_st0
    have h33 : J.g33 = (unitKerrVacJet b hb c).g33 := by
      simpa [DoubleNullJetData4.toStage0] using congrArg DoubleNullJetData4.g33 hJ_st0
    obtain ⟨e1, e2, e3⟩ := unitKerrSlice_collarG_eq b (le_of_lt hb) c w
    rw [h22, h23, h33]; dsimp [unitKerrVacJet, doubleNullCubicCollarJet4]
    rw [e1, e2, e3, unitKerrHor_det_eq]
    exact unitKerrHorDet_pos b _
  refine ⟨fun μ ν => (hlin μ ν).comp contDiff_prodProjH4.contDiffOn hmaps_dom,
    fun α μ ν => (hplin α μ ν).comp contDiff_prodProjH4.contDiffOn hmaps_dom,
    fun μ ν => ?_⟩
  have hric_cyl : ContDiffOn ℝ smoothOrder
      (fun z => ricci4 (jetDoubleNullMetric4 J) (projH4 z) μ ν) (cylH4 0 2) :=
    contDiffOn_smooth_of_forall_nat fun m =>
      contDiffOn_ricci4_jet_projH4 m ((hJ_m m).of_le (by omega)) hΩ hg22 hdet0 μ ν
  exact hric_cyl.comp contDiff_snd.contDiffOn fun _ hq => hq.2

lemma jetFamilySmoothOn4_linStage1Step (μ_div b : ℝ) (hb : |b| < 1) (c : Bool)
    {δJ₀ : Pt2 → DoubleNullJetData4} (hδJ₀ : JetFamilySmoothOn4 δJ₀) :
    JetFamilySmoothOn4 (fun p => linStage1Step μ_div b hb c (δJ₀ p)) := by
  let W : Set (Pt2 × Vec4) := Set.univ ×ˢ cylH4 0 2
  have hW_open : IsOpen W := isOpen_univ.prod (isOpen_cylH4 0 2)
  obtain ⟨hbg, hst0, _⟩ := jetFamilySmoothOn4_unitKerrVacJet b hb c
  obtain ⟨hlin, _, hric⟩ := contDiffOn_uncurry_stage_linRicci_projH4 b hb c
    (unitKerrVacJet b hb c).toStage0
    (fun m => (unitKerrVacJet_forall_nat_cd b hb c m).toStage0) rfl hst0 hδJ₀
  have hp : ∀ {f : Pt2 × Vec4 → ℝ}, ContDiffOn ℝ smoothOrder f W →
      ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => f (q.1, projH4 q.2)) W :=
    fun hf => hf.comp contDiff_prodProjH4.contDiffOn mapsTo_prodProjH4
  let J_bg := unitKerrVacJet b hb c
  have hΩ_ne : ∀ q ∈ W, J_bg.Ω₀ q.2 ≠ 0 :=
    fun _ _ => ne_of_gt (collarOmega0_pos _ _ _)
  have hΔ_cd : ContDiffOn ℝ smoothOrder
      (fun q : Pt2 × Vec4 => J_bg.g22 q.2 * J_bg.g33 q.2 - (J_bg.g23 q.2) ^ 2) W :=
    (hbg.hg22.mul hbg.hg33).sub (hbg.hg23.pow 2)
  have hΔ_ne : ∀ q ∈ W, J_bg.g22 q.2 * J_bg.g33 q.2 - (J_bg.g23 q.2) ^ 2 ≠ 0 := by
    intro q _
    obtain ⟨e1, e2, e3⟩ := unitKerrSlice_collarG_eq b (le_of_lt hb) c q.2
    dsimp [J_bg, unitKerrVacJet, doubleNullCubicCollarJet4]
    rw [e1, e2, e3, unitKerrHor_det_eq]
    exact ne_of_gt (unitKerrHorDet_pos b _)
  have hΔp_cd := hp hΔ_cd
  have hΔp_ne : ∀ q ∈ W,
      J_bg.g22 (projH4 q.2) * J_bg.g33 (projH4 q.2) - (J_bg.g23 (projH4 q.2)) ^ 2 ≠ 0 :=
    fun q hq => hΔ_ne (q.1, projH4 q.2) (mapsTo_prodProjH4 hq)
  have hquot_Ω : ContDiffOn ℝ smoothOrder
      (fun q : Pt2 × Vec4 => 2 * (δJ₀ q.1).Ω₀ q.2 / J_bg.Ω₀ q.2) W :=
    (contDiffOn_const.mul hδJ₀.hΩ₀).div hbg.hΩ₀ hΩ_ne
  have hd_Ω := hp (contDiffOn_uncurry_pderiv4 1 hW_open hquot_Ω)
  have hdg22 := hp (contDiffOn_uncurry_pderiv4 1 hW_open hδJ₀.hg22)
  have hdg23 := hp (contDiffOn_uncurry_pderiv4 1 hW_open hδJ₀.hg23)
  have hdg33 := hp (contDiffOn_uncurry_pderiv4 1 hW_open hδJ₀.hg33)
  have hdrift : ContDiffOn ℝ smoothOrder
      (fun q : Pt2 × Vec4 =>
        let p := projH4 q.2
        pderiv4 1 (fun w => 2 * (δJ₀ q.1).Ω₀ w / J_bg.Ω₀ w) p -
          (J_bg.g33 p * pderiv4 1 (δJ₀ q.1).g22 p + J_bg.g22 p * pderiv4 1 (δJ₀ q.1).g33 p -
            2 * J_bg.g23 p * pderiv4 1 (δJ₀ q.1).g23 p) /
          (2 * (J_bg.g22 p * J_bg.g33 p - (J_bg.g23 p) ^ 2))) W :=
    hd_Ω.sub
      (((((hp hbg.hg33).mul hdg22).add ((hp hbg.hg22).mul hdg33)).sub
        ((contDiffOn_const.mul (hp hbg.hg23)).mul hdg23)).div
        (contDiffOn_const.mul hΔp_cd) fun q hq => mul_ne_zero two_ne_zero (hΔp_ne q hq))
  have hP2_bg := (((hp hbg.hg22).mul (hp hbg.hb12)).add ((hp hbg.hg23).mul (hp hbg.hb13))).neg
  have hP3_bg := (((hp hbg.hg23).mul (hp hbg.hb12)).add ((hp hbg.hg33).mul (hp hbg.hb13))).neg
  have hc4 : ContDiffOn ℝ smoothOrder (fun _ : Pt2 × Vec4 => (4 : ℝ)) W := contDiffOn_const
  have hc8 : ContDiffOn ℝ smoothOrder (fun _ : Pt2 × Vec4 => (8 : ℝ)) W := contDiffOn_const
  have hδP2 :=
    ((((hdrift.mul hP2_bg).sub
      ((hc4.mul ((hp hbg.hΩ₀).pow 2)).mul (hlin 1 2))).sub
      (((hc8.mul (hp hbg.hΩ₀)).mul (hp hδJ₀.hΩ₀)).mul (hric 1 2)))).div_const μ_div
  have hδP3 :=
    ((((hdrift.mul hP3_bg).sub
      ((hc4.mul ((hp hbg.hΩ₀).pow 2)).mul (hlin 1 3))).sub
      (((hc8.mul (hp hbg.hΩ₀)).mul (hp hδJ₀.hΩ₀)).mul (hric 1 3)))).div_const μ_div
  have hq2 := (hδP2.add ((hp hδJ₀.hg22).mul (hp hbg.hb12))).add ((hp hδJ₀.hg23).mul (hp hbg.hb13))
  have hq3 := (hδP3.add ((hp hδJ₀.hg23).mul (hp hbg.hb12))).add ((hp hδJ₀.hg33).mul (hp hbg.hb13))
  have hb12 := ((((hp hbg.hg33).mul hq2).sub ((hp hbg.hg23).mul hq3)).neg).div hΔp_cd hΔp_ne
  have hb13 := (((((hp hbg.hg23).neg).mul hq2).add ((hp hbg.hg22).mul hq3)).neg).div hΔp_cd hΔp_ne
  exact ⟨hδJ₀.hΩ₀, hδJ₀.hg22, hδJ₀.hg23, hδJ₀.hg33, hb12, hb13,
    contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const,
    contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const,
    contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const⟩

lemma contDiffOn_uncurry_linStage2Mat4 (b : ℝ) (hb : |b| < 1) (c : Bool)
    {δJ : Pt2 → DoubleNullJetData4} (hδJ : JetFamilySmoothOn4 δJ) (i j : Fin 3) :
    let J_bg := unitKerrVacJet b hb c
    ContDiffOn ℝ smoothOrder
      (fun q : Pt2 × Vec4 =>
        linStage2Mat4 J_bg.g22 J_bg.g23 J_bg.g33 (δJ q.1).g22 (δJ q.1).g23 (δJ q.1).g33 i j
          (projH4 q.2))
      (Set.univ ×ˢ cylH4 0 2) := by
  let W : Set (Pt2 × Vec4) := Set.univ ×ˢ cylH4 0 2
  have hW_open : IsOpen W := isOpen_univ.prod (isOpen_cylH4 0 2)
  obtain ⟨hbg, _⟩ := jetFamilySmoothOn4_unitKerrVacJet b hb c
  have hp : ∀ {f : Pt2 × Vec4 → ℝ}, ContDiffOn ℝ smoothOrder f W →
      ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => f (q.1, projH4 q.2)) W :=
    fun hf => hf.comp contDiff_prodProjH4.contDiffOn mapsTo_prodProjH4
  let J_bg := unitKerrVacJet b hb c
  have hg22 := hp (hp hbg.hg22)
  have hg23 := hp (hp hbg.hg23)
  have hg33 := hp (hp hbg.hg33)
  have hdg22 := hp (hp (contDiffOn_uncurry_pderiv4 1 hW_open hδJ.hg22))
  have hdg23 := hp (hp (contDiffOn_uncurry_pderiv4 1 hW_open hδJ.hg23))
  have hdg33 := hp (hp (contDiffOn_uncurry_pderiv4 1 hW_open hδJ.hg33))
  have h4Δ : ContDiffOn ℝ smoothOrder
      (fun q : Pt2 × Vec4 =>
        4 * (J_bg.g22 (projH4 (projH4 q.2)) * J_bg.g33 (projH4 (projH4 q.2)) -
          (J_bg.g23 (projH4 (projH4 q.2))) ^ 2)) W :=
    contDiffOn_const.mul ((hg22.mul hg33).sub (hg23.pow 2))
  have h4Δ_ne : ∀ q ∈ W,
      4 * (J_bg.g22 (projH4 (projH4 q.2)) * J_bg.g33 (projH4 (projH4 q.2)) -
        (J_bg.g23 (projH4 (projH4 q.2))) ^ 2) ≠ 0 := by
    intro q _
    obtain ⟨e1, e2, e3⟩ := unitKerrSlice_collarG_eq b (le_of_lt hb) c (projH4 (projH4 q.2))
    dsimp [J_bg, unitKerrVacJet, doubleNullCubicCollarJet4]
    rw [e1, e2, e3, unitKerrHor_det_eq]
    exact mul_ne_zero (by norm_num) (ne_of_gt (unitKerrHorDet_pos b _))
  fin_cases i <;> fin_cases j <;>
    dsimp only [linStage2Mat4, linStage2MatEntry, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.val_zero, Fin.val_one]
  · exact ((((hg22.mul hdg33).add ((contDiffOn_const.mul hg23).mul hdg23)).sub
      ((contDiffOn_const.mul hg33).mul hdg22)).neg).div h4Δ h4Δ_ne
  · exact (((((contDiffOn_const.mul hg22).mul hdg23).add
      ((contDiffOn_const.mul hg23).mul hdg22)).neg)).div h4Δ h4Δ_ne
  · exact ((hg22.mul hdg22).neg).div h4Δ h4Δ_ne
  · exact (((((contDiffOn_const.mul hg23).mul hdg33).sub
      (hg33.mul hdg23)).neg)).div h4Δ h4Δ_ne
  · exact ((((hg22.neg.mul hdg33).sub (hg33.mul hdg22)).neg)).div h4Δ h4Δ_ne
  · exact ((((hg22.neg.mul hdg23).add
      ((contDiffOn_const.mul hg23).mul hdg22)).neg)).div h4Δ h4Δ_ne
  · exact ((hg33.mul hdg33).neg).div h4Δ h4Δ_ne
  · exact (((((contDiffOn_const.mul hg23).mul hdg33).sub
      ((contDiffOn_const.mul hg33).mul hdg23)).neg)).div h4Δ h4Δ_ne
  · exact ((((((contDiffOn_const.mul hg22).mul hdg33).add
      ((contDiffOn_const.mul hg23).mul hdg23)).add (hg33.mul hdg22)).neg)).div h4Δ h4Δ_ne

lemma contDiffOn_uncurry_linStage2RHS (b : ℝ) (hb : |b| < 1) (c : Bool)
    {δJ₁ : Pt2 → DoubleNullJetData4} (hδJ₁ : JetFamilySmoothOn4 δJ₁) (i : Fin 3) :
    ContDiffOn ℝ smoothOrder
      (fun q : Pt2 × Vec4 => linStage2RHS b hb c (δJ₁ q.1) q.2 i)
      (Set.univ ×ˢ cylH4 0 2) := by
  let W : Set (Pt2 × Vec4) := Set.univ ×ˢ cylH4 0 2
  obtain ⟨hbg, _, hst1, _⟩ := jetFamilySmoothOn4_unitKerrVacJet b hb c
  obtain ⟨hlin, _, hric⟩ := contDiffOn_uncurry_stage_linRicci_projH4 b hb c
    (unitKerrVacJet b hb c).toStage1
    (fun m => (unitKerrVacJet_forall_nat_cd b hb c m).toStage1) rfl hst1 hδJ₁
  have hp : ∀ {f : Pt2 × Vec4 → ℝ}, ContDiffOn ℝ smoothOrder f W →
      ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => f (q.1, projH4 q.2)) W :=
    fun hf => hf.comp contDiff_prodProjH4.contDiffOn mapsTo_prodProjH4
  have hk_bg : ∀ j : Fin 3, ContDiffOn ℝ smoothOrder
      (fun q : Pt2 × Vec4 =>
        (![(unitKerrVacJet b hb c).k22 (projH4 q.2),
           (unitKerrVacJet b hb c).k23 (projH4 q.2),
           (unitKerrVacJet b hb c).k33 (projH4 q.2)] : Fin 3 → ℝ) j) W := by
    intro j
    fin_cases j
    · exact hp hbg.hk22
    · exact hp hbg.hk23
    · exact hp hbg.hk33
  unfold linStage2RHS
  exact ((ContDiffOn.sum fun j _ =>
      (contDiffOn_uncurry_linStage2Mat4 b hb c hδJ₁ i j).mul (hk_bg j)).sub
      ((contDiffOn_const.mul ((hp hbg.hΩ₀).pow 2)).mul (hlin (tanPairA i) (tanPairB i)))).sub
      (((contDiffOn_const.mul (hp hbg.hΩ₀)).mul (hp hδJ₁.hΩ₀)).mul
        (hric (tanPairA i) (tanPairB i)))

lemma jetFamilySmoothOn4_linStage2Step (b : ℝ) (hb : |b| < 1) (c : Bool)
    {δJ₁ : Pt2 → DoubleNullJetData4} (hδJ₁ : JetFamilySmoothOn4 δJ₁) :
    JetFamilySmoothOn4 (fun p => linStage2Step b hb c (δJ₁ p)) :=
  ⟨hδJ₁.hΩ₀, hδJ₁.hg22, hδJ₁.hg23, hδJ₁.hg33, hδJ₁.hb12, hδJ₁.hb13,
   (contDiffOn_uncurry_linStage2RHS b hb c hδJ₁ 0).div_const (-unitKerrKappa b),
   (contDiffOn_uncurry_linStage2RHS b hb c hδJ₁ 1).div_const (-unitKerrKappa b),
   (contDiffOn_uncurry_linStage2RHS b hb c hδJ₁ 2).div_const (-unitKerrKappa b),
   contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const,
   contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const,
   contDiffOn_const, contDiffOn_const⟩

lemma jetFamilySmoothOn4_linStage3Step (b : ℝ) (hb : |b| < 1) (c : Bool)
    {δJ₂ : Pt2 → DoubleNullJetData4} (hδJ₂ : JetFamilySmoothOn4 δJ₂) :
    JetFamilySmoothOn4 (fun p => linStage3Step b hb c (δJ₂ p)) := by
  let W : Set (Pt2 × Vec4) := Set.univ ×ˢ cylH4 0 2
  obtain ⟨_, _, _, hst2, _⟩ := jetFamilySmoothOn4_unitKerrVacJet b hb c
  obtain ⟨hlin, _, _⟩ := contDiffOn_uncurry_stage_linRicci_projH4 b hb c
    (unitKerrVacJet b hb c).toStage2
    (fun m => (unitKerrVacJet_forall_nat_cd b hb c m).toStage2) rfl hst2 hδJ₂
  have hp : ∀ {f : Pt2 × Vec4 → ℝ}, ContDiffOn ℝ smoothOrder f W →
      ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => f (q.1, projH4 q.2)) W :=
    fun hf => hf.comp contDiff_prodProjH4.contDiffOn mapsTo_prodProjH4
  exact ⟨hδJ₂.hΩ₀, hδJ₂.hg22, hδJ₂.hg23, hδJ₂.hg33, hδJ₂.hb12, hδJ₂.hb13,
    hδJ₂.hk22, hδJ₂.hk23, hδJ₂.hk33,
    (((contDiffOn_const.mul (hlin 0 1)).sub
      (contDiffOn_const.mul (hp hδJ₂.hΩ₀)))).div_const (-unitKerrKappa b),
    contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const,
    contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const⟩

lemma jetFamilySmoothOn4_linStage4Step (b : ℝ) (hb : |b| < 1) (c : Bool)
    {δJ₃ : Pt2 → DoubleNullJetData4} (hδJ₃ : JetFamilySmoothOn4 δJ₃) :
    JetFamilySmoothOn4 (fun p => linStage4Step b hb c (δJ₃ p)) := by
  let W : Set (Pt2 × Vec4) := Set.univ ×ˢ cylH4 0 2
  obtain ⟨hbg, _, _, _, hst3, _⟩ := jetFamilySmoothOn4_unitKerrVacJet b hb c
  obtain ⟨hlin, _, _⟩ := contDiffOn_uncurry_stage_linRicci_projH4 b hb c
    (unitKerrVacJet b hb c).toStage3
    (fun m => (unitKerrVacJet_forall_nat_cd b hb c m).toStage3) rfl hst3 hδJ₃
  have hp : ∀ {f : Pt2 × Vec4 → ℝ}, ContDiffOn ℝ smoothOrder f W →
      ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => f (q.1, projH4 q.2)) W :=
    fun hf => hf.comp contDiff_prodProjH4.contDiffOn mapsTo_prodProjH4
  let J_bg := unitKerrVacJet b hb c
  have hΔp_cd : ContDiffOn ℝ smoothOrder
      (fun q : Pt2 × Vec4 =>
        J_bg.g22 (projH4 q.2) * J_bg.g33 (projH4 q.2) - (J_bg.g23 (projH4 q.2)) ^ 2) W :=
    ((hp hbg.hg22).mul (hp hbg.hg33)).sub ((hp hbg.hg23).pow 2)
  have hΔp_ne : ∀ q ∈ W,
      J_bg.g22 (projH4 q.2) * J_bg.g33 (projH4 q.2) - (J_bg.g23 (projH4 q.2)) ^ 2 ≠ 0 := by
    intro q _
    obtain ⟨e1, e2, e3⟩ := unitKerrSlice_collarG_eq b (le_of_lt hb) c (projH4 q.2)
    dsimp [J_bg, unitKerrVacJet, doubleNullCubicCollarJet4]
    rw [e1, e2, e3, unitKerrHor_det_eq]
    exact ne_of_gt (unitKerrHorDet_pos b _)
  have hc4 : ContDiffOn ℝ smoothOrder (fun _ : Pt2 × Vec4 => (4 : ℝ)) W := contDiffOn_const
  have hq2 := (((hc4.mul ((hp hbg.hΩ₀).pow 2)).mul (hlin 0 2)).add
    ((hp hδJ₃.hg22).mul (hp hbg.hb22))).add ((hp hδJ₃.hg23).mul (hp hbg.hb23))
  have hq3 := (((hc4.mul ((hp hbg.hΩ₀).pow 2)).mul (hlin 0 3)).add
    ((hp hδJ₃.hg23).mul (hp hbg.hb22))).add ((hp hδJ₃.hg33).mul (hp hbg.hb23))
  have hb22 := ((((hp hbg.hg33).mul hq2).sub ((hp hbg.hg23).mul hq3)).neg).div hΔp_cd hΔp_ne
  have hb23 := (((((hp hbg.hg23).neg).mul hq2).add ((hp hbg.hg22).mul hq3)).neg).div hΔp_cd hΔp_ne
  exact ⟨hδJ₃.hΩ₀, hδJ₃.hg22, hδJ₃.hg23, hδJ₃.hg33, hδJ₃.hb12, hδJ₃.hb13,
    hδJ₃.hk22, hδJ₃.hk23, hδJ₃.hk33, hδJ₃.hw1, hb22, hb23,
    contDiffOn_const, contDiffOn_const, contDiffOn_const,
    contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const⟩

lemma contDiffOn_uncurry_linStage5SymRHS (b : ℝ) (hb : |b| < 1) (c : Bool)
    {δJ₄ : Pt2 → DoubleNullJetData4} (hδJ₄ : JetFamilySmoothOn4 δJ₄) (i : Fin 3) :
    ContDiffOn ℝ smoothOrder
      (fun q : Pt2 × Vec4 => linStage5SymRHS b hb c (δJ₄ q.1) q.2 i)
      (Set.univ ×ˢ cylH4 0 2) := by
  let W : Set (Pt2 × Vec4) := Set.univ ×ˢ cylH4 0 2
  obtain ⟨hbg, _, _, _, _, hst4⟩ := jetFamilySmoothOn4_unitKerrVacJet b hb c
  obtain ⟨_, hplin, _⟩ := contDiffOn_uncurry_stage_linRicci_projH4 b hb c
    (unitKerrVacJet b hb c).toStage4
    (fun m => (unitKerrVacJet_forall_nat_cd b hb c m).toStage4) rfl hst4 hδJ₄
  have hp : ∀ {f : Pt2 × Vec4 → ℝ}, ContDiffOn ℝ smoothOrder f W →
      ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => f (q.1, projH4 q.2)) W :=
    fun hf => hf.comp contDiff_prodProjH4.contDiffOn mapsTo_prodProjH4
  have hh_bg : ∀ j : Fin 3, ContDiffOn ℝ smoothOrder
      (fun q : Pt2 × Vec4 =>
        (![(unitKerrVacJet b hb c).h22 (projH4 q.2),
           (unitKerrVacJet b hb c).h23 (projH4 q.2),
           (unitKerrVacJet b hb c).h33 (projH4 q.2)] : Fin 3 → ℝ) j) W := by
    intro j
    fin_cases j
    · exact hp hbg.hh22
    · exact hp hbg.hh23
    · exact hp hbg.hh33
  unfold linStage5SymRHS
  exact (ContDiffOn.sum fun j _ =>
      (contDiffOn_uncurry_linStage2Mat4 b hb c hδJ₄ i j).mul (hh_bg j)).sub
      ((contDiffOn_const.mul ((hp hbg.hΩ₀).pow 2)).mul (hplin 0 (tanPairA i) (tanPairB i)))

/-- Single-jet `C^∞` smoothness on `cylH4 0 2` (as a constant `Pt2`-family). -/
abbrev JetSmoothOn4 (δJ : DoubleNullJetData4) : Prop :=
  JetFamilySmoothOn4 (fun _ => δJ)

private lemma mapsTo_pt2PairOfProd :
    MapsTo (fun q : Pt2 × Vec4 => (q.1, (q.2 2, q.2 3)))
      (Set.univ ×ˢ cylH4 0 2) (Set.univ ×ˢ stereoDisk2 4) :=
  fun _ hq => ⟨trivial, by simpa [stereoDisk2, normSq2] using hq.2.2⟩

private lemma contDiff_prodSlicePt4 :
    ContDiff ℝ smoothOrder (fun q : Pt2 × Pt2 => (q.1, slicePt4 q.2)) :=
  contDiff_fst.prodMk (contDiff_slicePt4.comp contDiff_snd)

private lemma mapsTo_prodSlicePt4 :
    MapsTo (fun q : Pt2 × Pt2 => (q.1, slicePt4 q.2))
      (Set.univ ×ˢ stereoDisk2 4) (Set.univ ×ˢ cylH4 0 2) :=
  fun _ hq => ⟨trivial, (slicePt4_mem_cylH4_of_disk4 hq.2).1⟩

lemma contDiffOn_uncurry_slicePt4_eval {F : Pt2 × Vec4 → ℝ}
    (hF : ContDiffOn ℝ smoothOrder F (Set.univ ×ˢ cylH4 0 2)) :
    ContDiffOn ℝ smoothOrder (fun q : Pt2 × Pt2 => F (q.1, slicePt4 q.2))
      (Set.univ ×ˢ stereoDisk2 4) ∧
    ContDiffOn ℝ smoothOrder (fun p : Pt2 => F (p, slicePt4 p)) (stereoDisk2 4) :=
  ⟨hF.comp contDiff_prodSlicePt4.contDiffOn mapsTo_prodSlicePt4,
   hF.comp (contDiff_id.prodMk contDiff_slicePt4).contDiffOn
     fun _ hp => ⟨trivial, (slicePt4_mem_cylH4_of_disk4 hp).1⟩⟩

lemma jetFamilySmoothOn4_pSubKOnly_on (b : ℝ) {F22 F23 F33 : Pt2 → Pt2 → ℝ}
    (h22 : ContDiffOn ℝ smoothOrder (fun q : Pt2 × Pt2 => F22 q.1 q.2) (Set.univ ×ˢ stereoDisk2 4))
    (h23 : ContDiffOn ℝ smoothOrder (fun q : Pt2 × Pt2 => F23 q.1 q.2) (Set.univ ×ˢ stereoDisk2 4))
    (h33 : ContDiffOn ℝ smoothOrder (fun q : Pt2 × Pt2 => F33 q.1 q.2) (Set.univ ×ˢ stereoDisk2 4)) :
    JetFamilySmoothOn4 (fun p => pSubKOnlyJet3 b (F22 p) (F23 p) (F33 p)) := by
  have hw : ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => kerrExpWeight b (-1) q.2)
      (Set.univ ×ˢ cylH4 0 2) := ((contDiff_kerrExpWeight b (-1)).comp contDiff_snd).contDiffOn
  exact ⟨contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const,
    contDiffOn_const, contDiffOn_const,
    hw.mul (h22.comp contDiff_pt2PairOfProd.contDiffOn mapsTo_pt2PairOfProd),
    hw.mul (h23.comp contDiff_pt2PairOfProd.contDiffOn mapsTo_pt2PairOfProd),
    hw.mul (h33.comp contDiff_pt2PairOfProd.contDiffOn mapsTo_pt2PairOfProd),
    contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const,
    contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const⟩

lemma jetFamilySmoothOn4_pSubW1Only_on (b : ℝ) {FW : Pt2 → Pt2 → ℝ}
    (hW : ContDiffOn ℝ smoothOrder (fun q : Pt2 × Pt2 => FW q.1 q.2) (Set.univ ×ˢ stereoDisk2 4)) :
    JetFamilySmoothOn4 (fun p => pSubW1OnlyJet3 b (FW p)) := by
  have hw : ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => kerrExpWeight b (-1) q.2)
      (Set.univ ×ˢ cylH4 0 2) := ((contDiff_kerrExpWeight b (-1)).comp contDiff_snd).contDiffOn
  exact ⟨contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const,
    contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const,
    hw.mul (hW.comp contDiff_pt2PairOfProd.contDiffOn mapsTo_pt2PairOfProd),
    contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const,
    contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const⟩
lemma contDiffOn_cylH4_of_jetSmoothOn4 {δJ : DoubleNullJetData4} (h : JetSmoothOn4 δJ) :
    ContDiffOn ℝ smoothOrder δJ.Ω₀ (cylH4 0 2) ∧
    ContDiffOn ℝ smoothOrder δJ.g22 (cylH4 0 2) ∧
    ContDiffOn ℝ smoothOrder δJ.g23 (cylH4 0 2) ∧
    ContDiffOn ℝ smoothOrder δJ.g33 (cylH4 0 2) ∧
    ContDiffOn ℝ smoothOrder δJ.b12 (cylH4 0 2) ∧
    ContDiffOn ℝ smoothOrder δJ.b13 (cylH4 0 2) ∧
    ContDiffOn ℝ smoothOrder δJ.k22 (cylH4 0 2) ∧
    ContDiffOn ℝ smoothOrder δJ.k23 (cylH4 0 2) ∧
    ContDiffOn ℝ smoothOrder δJ.k33 (cylH4 0 2) ∧
    ContDiffOn ℝ smoothOrder δJ.w1 (cylH4 0 2) ∧
    ContDiffOn ℝ smoothOrder δJ.b22 (cylH4 0 2) ∧
    ContDiffOn ℝ smoothOrder δJ.b23 (cylH4 0 2) ∧
    ContDiffOn ℝ smoothOrder δJ.h22 (cylH4 0 2) ∧
    ContDiffOn ℝ smoothOrder δJ.h23 (cylH4 0 2) ∧
    ContDiffOn ℝ smoothOrder δJ.h33 (cylH4 0 2) ∧
    ContDiffOn ℝ smoothOrder δJ.w2 (cylH4 0 2) ∧
    ContDiffOn ℝ smoothOrder δJ.b32 (cylH4 0 2) ∧
    ContDiffOn ℝ smoothOrder δJ.b33 (cylH4 0 2) ∧
    ContDiffOn ℝ smoothOrder δJ.tau3 (cylH4 0 2) := by
  have pull : ∀ {f : Vec4 → ℝ},
      ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => f q.2) (Set.univ ×ˢ cylH4 0 2) →
      ContDiffOn ℝ smoothOrder f (cylH4 0 2) := fun hf =>
    hf.comp ((contDiff_const (c := ((0 : ℝ), (0 : ℝ)))).prodMk contDiff_id).contDiffOn
      fun _ hz => ⟨trivial, hz⟩
  exact ⟨pull h.hΩ₀, pull h.hg22, pull h.hg23, pull h.hg33, pull h.hb12, pull h.hb13,
    pull h.hk22, pull h.hk23, pull h.hk33, pull h.hw1, pull h.hb22, pull h.hb23,
    pull h.hh22, pull h.hh23, pull h.hh33, pull h.hw2, pull h.hb32, pull h.hb33, pull h.htau3⟩

private lemma contDiffOn_pull_pt2_zero_on {U : Set Vec4} {F : Pt2 × Vec4 → ℝ}
    (hF : ContDiffOn ℝ smoothOrder F (Set.univ ×ˢ U)) :
    ContDiffOn ℝ smoothOrder (fun z : Vec4 => F ((0, 0), z)) U :=
  hF.comp ((contDiff_const (c := ((0 : ℝ), (0 : ℝ)))).prodMk contDiff_id).contDiffOn
    fun _ hz => ⟨trivial, hz⟩

lemma contDiffOn_linJetMetric4_of_jetSmoothOn4
    {J₀ δJ : DoubleNullJetData4} (hJ₀ : JetSmoothOn4 J₀) (hδJ : JetSmoothOn4 δJ)
    (a d : Fin 4) :
    ContDiffOn ℝ smoothOrder (fun z => linJetMetric4 J₀ δJ z a d) (cylH4 0 2) :=
  contDiffOn_pull_pt2_zero_on
    (contDiffOn_uncurry_linJetMetric4 (J₀ := J₀) (δJ := fun _ => δJ) hJ₀ hδJ a d)

lemma JetSmoothOn4.add {δJ₁ δJ₂ : DoubleNullJetData4}
    (h₁ : JetSmoothOn4 δJ₁) (h₂ : JetSmoothOn4 δJ₂) :
    JetSmoothOn4 (addJetData4 δJ₁ δJ₂) :=
  JetFamilySmoothOn4.add (δJ₁ := fun _ => δJ₁) (δJ₂ := fun _ => δJ₂) h₁ h₂

lemma JetSmoothOn4.smul (a : ℝ) {δJ : DoubleNullJetData4}
    (h : JetSmoothOn4 δJ) :
    JetSmoothOn4 (smulJetData4 a δJ) :=
  JetFamilySmoothOn4.smul a (δJ := fun _ => δJ) h

lemma jetSmoothOn4_linStage1Step (μ_div b : ℝ) (hb : |b| < 1) (c : Bool)
    {δJ₀ : DoubleNullJetData4} (hδJ₀ : JetSmoothOn4 δJ₀) :
    JetSmoothOn4 (linStage1Step μ_div b hb c δJ₀) :=
  jetFamilySmoothOn4_linStage1Step μ_div b hb c (δJ₀ := fun _ => δJ₀) hδJ₀

lemma jetSmoothOn4_linStage2Step (b : ℝ) (hb : |b| < 1) (c : Bool)
    {δJ₁ : DoubleNullJetData4} (hδJ₁ : JetSmoothOn4 δJ₁) :
    JetSmoothOn4 (linStage2Step b hb c δJ₁) :=
  jetFamilySmoothOn4_linStage2Step b hb c (δJ₁ := fun _ => δJ₁) hδJ₁

lemma jetSmoothOn4_linStage3Step (b : ℝ) (hb : |b| < 1) (c : Bool)
    {δJ₂ : DoubleNullJetData4} (hδJ₂ : JetSmoothOn4 δJ₂) :
    JetSmoothOn4 (linStage3Step b hb c δJ₂) :=
  jetFamilySmoothOn4_linStage3Step b hb c (δJ₂ := fun _ => δJ₂) hδJ₂

lemma jetSmoothOn4_linStage4Step (b : ℝ) (hb : |b| < 1) (c : Bool)
    {δJ₃ : DoubleNullJetData4} (hδJ₃ : JetSmoothOn4 δJ₃) :
    JetSmoothOn4 (linStage4Step b hb c δJ₃) :=
  jetFamilySmoothOn4_linStage4Step b hb c (δJ₃ := fun _ => δJ₃) hδJ₃

lemma contDiffOn_linStage2Mat4_of_jetSmoothOn4 (b : ℝ) (hb : |b| < 1) (c : Bool)
    {δJ : DoubleNullJetData4} (hδJ : JetSmoothOn4 δJ) (i j : Fin 3) :
    let J_bg := unitKerrVacJet b hb c
    ContDiffOn ℝ smoothOrder
      (fun z : Vec4 =>
        linStage2Mat4 J_bg.g22 J_bg.g23 J_bg.g33 δJ.g22 δJ.g23 δJ.g33 i j (projH4 z))
      (cylH4 0 2) :=
  contDiffOn_pull_pt2_zero_on
    (contDiffOn_uncurry_linStage2Mat4 b hb c (δJ := fun _ => δJ) hδJ i j)

lemma contDiffOn_linStage2RHS_of_jetSmoothOn4 (b : ℝ) (hb : |b| < 1) (c : Bool)
    {δJ₁ : DoubleNullJetData4} (hδJ₁ : JetSmoothOn4 δJ₁) (i : Fin 3) :
    ContDiffOn ℝ smoothOrder (fun z : Vec4 => linStage2RHS b hb c δJ₁ z i) (cylH4 0 2) :=
  contDiffOn_pull_pt2_zero_on
    (contDiffOn_uncurry_linStage2RHS b hb c (δJ₁ := fun _ => δJ₁) hδJ₁ i)

private lemma contDiffOn_stage_linRicci_projH4_of_jetSmoothOn4
    (b : ℝ) (hb : |b| < 1) (c : Bool)
    (J : DoubleNullJetData4)
    (hJ_m : ∀ m : ℕ, JetDataContDiffOn4 (m + 4) 0 2 J)
    (hJ_st0 : J.toStage0 = (unitKerrVacJet b hb c).toStage0)
    (hJ_fam : JetSmoothOn4 J)
    {δJ : DoubleNullJetData4} (hδJ : JetSmoothOn4 δJ) :
    (∀ μ ν : Fin 4,
      ContDiffOn ℝ smoothOrder
        (fun z : Vec4 =>
          linRicci4 (jetDoubleNullMetric4 J) (linJetMetric4 J δJ) (projH4 z) μ ν)
        (cylH4 0 2)) ∧
    (∀ μ ν : Fin 4,
      ContDiffOn ℝ smoothOrder
        (fun z : Vec4 => ricci4 (jetDoubleNullMetric4 J) (projH4 z) μ ν)
        (cylH4 0 2)) := by
  obtain ⟨hlin, _, hric⟩ := contDiffOn_uncurry_stage_linRicci_projH4 b hb c J hJ_m hJ_st0 hJ_fam
    (δJ := fun _ => δJ) hδJ
  have pull : ∀ {F : Pt2 × Vec4 → ℝ},
      ContDiffOn ℝ smoothOrder F (Set.univ ×ˢ cylH4 0 2) →
      ContDiffOn ℝ smoothOrder (fun z : Vec4 => F ((0, 0), z)) (cylH4 0 2) := fun hF =>
    hF.comp ((contDiff_const (c := ((0 : ℝ), (0 : ℝ)))).prodMk contDiff_id).contDiffOn
      fun _ hz => ⟨trivial, hz⟩
  exact ⟨fun μ ν => pull (hlin μ ν), fun μ ν => pull (hric μ ν)⟩

/-- Joint `C^∞` smoothness on `Set.univ ×ˢ stereoDisk2 4` (and diagonal `stereoDisk2 4` smoothness)
of all 8 pointwise planar operators on smooth `Pt2`-parameterized input families. -/
lemma contDiffOn_uncurry_kerrPlanarOps (b : ℝ) (hb : |b| < 1) (c : Bool) :
    (∀ {F22 F23 F33 : Pt2 → Pt2 → ℝ},
      ContDiff ℝ smoothOrder (Function.uncurry F22) →
      ContDiff ℝ smoothOrder (Function.uncurry F23) →
      ContDiff ℝ smoothOrder (Function.uncurry F33) →
      (∀ i : Fin 3,
        ContDiffOn ℝ smoothOrder
          (fun q : Pt2 × Pt2 => kerrF2Sym2Pointwise b hb c (F22 q.1) (F23 q.1) (F33 q.1) i q.2)
          (Set.univ ×ˢ stereoDisk2 4) ∧
        ContDiffOn ℝ smoothOrder
          (fun p : Pt2 => kerrF2Sym2Pointwise b hb c (F22 p) (F23 p) (F33 p) i p)
          (stereoDisk2 4)) ∧
      (∀ i : Fin 3,
        ContDiffOn ℝ smoothOrder
          (fun q : Pt2 × Pt2 => kerrKFullPointwise b hb c (F22 q.1) (F23 q.1) (F33 q.1) i q.2)
          (Set.univ ×ˢ stereoDisk2 4) ∧
        ContDiffOn ℝ smoothOrder
          (fun p : Pt2 => kerrKFullPointwise b hb c (F22 p) (F23 p) (F33 p) i p)
          (stereoDisk2 4)) ∧
      (ContDiffOn ℝ smoothOrder
        (fun q : Pt2 × Pt2 => kerrW1RawPointwise b hb c (F22 q.1) (F23 q.1) (F33 q.1) q.2)
        (Set.univ ×ˢ stereoDisk2 4) ∧
       ContDiffOn ℝ smoothOrder
        (fun p : Pt2 => kerrW1RawPointwise b hb c (F22 p) (F23 p) (F33 p) p)
        (stereoDisk2 4)) ∧
      (∀ i : Fin 3,
        ContDiffOn ℝ smoothOrder
          (fun q : Pt2 × Pt2 => kerrBSubKOnlyPointwise b hb c (F22 q.1) (F23 q.1) (F33 q.1) i q.2)
          (Set.univ ×ˢ stereoDisk2 4) ∧
        ContDiffOn ℝ smoothOrder
          (fun p : Pt2 => kerrBSubKOnlyPointwise b hb c (F22 p) (F23 p) (F33 p) i p)
          (stereoDisk2 4)) ∧
      (∀ i : Fin 3,
        ContDiffOn ℝ smoothOrder
          (fun q : Pt2 × Pt2 => kerrRSub3Pointwise b hb c (F22 q.1) (F23 q.1) (F33 q.1) i q.2)
          (Set.univ ×ˢ stereoDisk2 4) ∧
        ContDiffOn ℝ smoothOrder
          (fun p : Pt2 => kerrRSub3Pointwise b hb c (F22 p) (F23 p) (F33 p) i p)
          (stereoDisk2 4))) ∧
    (∀ {Fω : Pt2 → Pt2 → ℝ},
      ContDiff ℝ smoothOrder (Function.uncurry Fω) →
      (∀ i : Fin 3,
        ContDiffOn ℝ smoothOrder
          (fun q : Pt2 × Pt2 => kerrF2OmegaPointwise b hb c (Fω q.1) i q.2)
          (Set.univ ×ˢ stereoDisk2 4) ∧
        ContDiffOn ℝ smoothOrder
          (fun p : Pt2 => kerrF2OmegaPointwise b hb c (Fω p) i p)
          (stereoDisk2 4)) ∧
      (∀ i : Fin 3,
        ContDiffOn ℝ smoothOrder
          (fun q : Pt2 × Pt2 => kerrBSubW1Pointwise b hb c (Fω q.1) i q.2)
          (Set.univ ×ˢ stereoDisk2 4) ∧
        ContDiffOn ℝ smoothOrder
          (fun p : Pt2 => kerrBSubW1Pointwise b hb c (Fω p) i p)
          (stereoDisk2 4))) := by
  refine ⟨fun {F22 F23 F33} h22 h23 h33 => ?_, fun {Fω} hω => ?_⟩
  · have hJ1_q := jetFamilySmoothOn4_linStage1Step (-unitKerrKappa b) b hb c
      (jetFamilySmoothOn4_qShearSym2 b h22 h23 h33)
    have hJ1_p := jetFamilySmoothOn4_linStage1Step (-2 * unitKerrKappa b) b hb c
      (jetFamilySmoothOn4_pSub b h22 h23 h33)
    have hJ2_p := jetFamilySmoothOn4_linStage2Step b hb c hJ1_p
    have hJ3_p := jetFamilySmoothOn4_linStage3Step b hb c hJ2_p
    have hJ4_p := jetFamilySmoothOn4_linStage4Step b hb c hJ3_p
    have hK : ∀ i : Fin 3,
        ContDiffOn ℝ smoothOrder
          (fun q : Pt2 × Pt2 => kerrKFullPointwise b hb c (F22 q.1) (F23 q.1) (F33 q.1) i q.2)
          (Set.univ ×ˢ stereoDisk2 4) ∧
        ContDiffOn ℝ smoothOrder
          (fun p : Pt2 => kerrKFullPointwise b hb c (F22 p) (F23 p) (F33 p) i p)
          (stereoDisk2 4) := by
      intro i
      fin_cases i
      · exact contDiffOn_uncurry_slicePt4_eval hJ2_p.hk22
      · exact contDiffOn_uncurry_slicePt4_eval hJ2_p.hk23
      · exact contDiffOn_uncurry_slicePt4_eval hJ2_p.hk33
    have hW := contDiffOn_uncurry_slicePt4_eval hJ3_p.hw1
    have hJ4_Konly := jetFamilySmoothOn4_linStage4Step b hb c
      (jetFamilySmoothOn4_pSubKOnly b h22 h23 h33)
    have hJ4_Kcomp := jetFamilySmoothOn4_linStage4Step b hb c
      (jetFamilySmoothOn4_pSubKOnly_on b
        (F22 := fun p q => kerrKFullPointwise b hb c (F22 p) (F23 p) (F33 p) 0 q)
        (F23 := fun p q => kerrKFullPointwise b hb c (F22 p) (F23 p) (F33 p) 1 q)
        (F33 := fun p q => kerrKFullPointwise b hb c (F22 p) (F23 p) (F33 p) 2 q)
        (hK 0).1 (hK 1).1 (hK 2).1)
    have hJ4_Wcomp := jetFamilySmoothOn4_linStage4Step b hb c
      (jetFamilySmoothOn4_pSubW1Only_on b
        (FW := fun p q => kerrW1RawPointwise b hb c (F22 p) (F23 p) (F33 p) q) hW.1)
    refine ⟨fun i => contDiffOn_uncurry_slicePt4_eval (contDiffOn_uncurry_linStage2RHS b hb c hJ1_q i),
      hK, hW,
      fun i => contDiffOn_uncurry_slicePt4_eval (contDiffOn_uncurry_linStage5SymRHS b hb c hJ4_Konly i),
      fun i => ?_⟩
    obtain ⟨h5_u, h5_d⟩ := contDiffOn_uncurry_slicePt4_eval
      (contDiffOn_uncurry_linStage5SymRHS b hb c hJ4_p i)
    obtain ⟨hBK_u, hBK_d⟩ := contDiffOn_uncurry_slicePt4_eval
      (contDiffOn_uncurry_linStage5SymRHS b hb c hJ4_Kcomp i)
    obtain ⟨hBW_u, hBW_d⟩ := contDiffOn_uncurry_slicePt4_eval
      (contDiffOn_uncurry_linStage5SymRHS b hb c hJ4_Wcomp i)
    exact ⟨(h5_u.sub hBK_u).sub hBW_u, (h5_d.sub hBK_d).sub hBW_d⟩
  · have hJ1_ω := jetFamilySmoothOn4_linStage1Step (-unitKerrKappa b) b hb c
      (jetFamilySmoothOn4_qShearOmega b hω)
    have hJ4_W := jetFamilySmoothOn4_linStage4Step b hb c
      (jetFamilySmoothOn4_pSubW1Only b hω)
    exact ⟨fun i => contDiffOn_uncurry_slicePt4_eval (contDiffOn_uncurry_linStage2RHS b hb c hJ1_ω i),
      fun i => contDiffOn_uncurry_slicePt4_eval (contDiffOn_uncurry_linStage5SymRHS b hb c hJ4_W i)⟩

/-- Explicit inverse matrix of `jetDoubleNullMetric4 J z` whenever `z 0 = 0` (or `J.toStage0 = J`). -/
def invStage0Mat4 (J : DoubleNullJetData4) (z : Vec4) : Matrix (Fin 4) (Fin 4) ℝ :=
  let p := projH4 z
  let c01 := -(2 * (J.Ω₀ p) ^ 2)⁻¹
  let Δ := J.g22 p * J.g33 p - (J.g23 p) ^ 2
  !![0,   c01, 0,             0;
     c01, 0,   0,             0;
     0,   0,   J.g33 p / Δ,  -J.g23 p / Δ;
     0,   0,  -J.g23 p / Δ,   J.g22 p / Δ]

lemma inv_jetDoubleNullMetric4_eq_invStage0Mat4 (J : DoubleNullJetData4) (z : Vec4)
    (hΩ : J.Ω₀ (projH4 z) ≠ 0)
    (hΔ : J.g22 (projH4 z) * J.g33 (projH4 z) - (J.g23 (projH4 z)) ^ 2 ≠ 0)
    (h0 : z 0 = 0 ∨ J.toStage0 = J) :
    (jetDoubleNullMetric4 J z)⁻¹ = invStage0Mat4 J z := by
  have hmat : jetDoubleNullMetric4 J z =
      let p := projH4 z
      !![0, -2 * (J.Ω₀ p) ^ 2, 0, 0;
         -2 * (J.Ω₀ p) ^ 2, 0, 0, 0;
         0, 0, J.g22 p, J.g23 p;
         0, 0, J.g23 p, J.g33 p] := by
    rcases h0 with hz0 | hst0
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [jetDoubleNullMetric4, doubleNullMetric4, jetOmega4, jetBeta2, jetBeta3,
          jetGamma22, jetGamma23, jetGamma33, hz0]
    · rw [← hst0]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [DoubleNullJetData4.toStage0, jetDoubleNullMetric4, doubleNullMetric4,
          jetOmega4, jetBeta2, jetBeta3, jetGamma22, jetGamma23, jetGamma33]
  apply Matrix.inv_eq_right_inv
  rw [hmat]
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [invStage0Mat4, Matrix.mul_apply, Fin.sum_univ_four,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Matrix.one_apply, Fin.reduceEq, ↓reduceIte]
     field_simp [hΩ, hΔ]; try ring)

/-- Open-neighborhood congruence for `linRicci4` and `pderiv4 α (linRicci4)`. -/
lemma linRicci4_congr_of_open {V : Set Vec4} (hV : IsOpen V) {g₀ g₁ g₂ : Sym2Field4}
    (heq : ∀ w ∈ V, g₁ w = g₂ w) :
    (∀ w ∈ V, ∀ μ ν : Fin 4, linRicci4 g₀ g₁ w μ ν = linRicci4 g₀ g₂ w μ ν) ∧
    (∀ w ∈ V, ∀ α μ ν : Fin 4,
      pderiv4 α (fun z => linRicci4 g₀ g₁ z μ ν) w =
        pderiv4 α (fun z => linRicci4 g₀ g₂ z μ ν) w) := by
  have hGam : ∀ w ∈ V, ∀ σ r s : Fin 4,
      linChristoffel4 g₀ g₁ w σ r s = linChristoffel4 g₀ g₂ w σ r s := by
    intro w hw σ r s
    have hp : ∀ k a d : Fin 4,
        pderiv4 k (fun z => g₁ z a d) w = pderiv4 k (fun z => g₂ z a d) w := fun k a d =>
      pderiv4_eq_of_eventuallyEq
        (Filter.eventually_of_mem (hV.mem_nhds hw) fun z hz => by rw [heq z hz]) k
    have hB : ∀ ρ : Fin 4, christoffelB4 g₁ w ρ r s = christoffelB4 g₂ w ρ r s := fun ρ => by
      unfold christoffelB4; rw [hp r s ρ, hp s r ρ, hp ρ r s]
    have hI : ∀ ρ : Fin 4, linInv4 g₀ g₁ w σ ρ = linInv4 g₀ g₂ w σ ρ := fun ρ => by
      unfold linInv4; rw [heq w hw]
    unfold linChristoffel4; simp_rw [hB, hI]
  have hRic : ∀ w ∈ V, ∀ μ ν : Fin 4, linRicci4 g₀ g₁ w μ ν = linRicci4 g₀ g₂ w μ ν := by
    intro w hw μ ν
    unfold linRicci4 linRiemann4
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hp1 : pderiv4 σ (fun z => linChristoffel4 g₀ g₁ z σ ν μ) w =
        pderiv4 σ (fun z => linChristoffel4 g₀ g₂ z σ ν μ) w :=
      pderiv4_eq_of_eventuallyEq
        (Filter.eventually_of_mem (hV.mem_nhds hw) fun z hz => hGam z hz σ ν μ) σ
    have hp2 : pderiv4 ν (fun z => linChristoffel4 g₀ g₁ z σ σ μ) w =
        pderiv4 ν (fun z => linChristoffel4 g₀ g₂ z σ σ μ) w :=
      pderiv4_eq_of_eventuallyEq
        (Filter.eventually_of_mem (hV.mem_nhds hw) fun z hz => hGam z hz σ σ μ) ν
    rw [hp1, hp2]; simp_rw [hGam w hw]
  exact ⟨hRic, fun w hw α μ ν =>
    pderiv4_eq_of_eventuallyEq
      (Filter.eventually_of_mem (hV.mem_nhds hw) fun z hz => hRic z hz μ ν) α⟩

lemma linJetMetric4_eq_on_of_jetDataEqOn4 {V : Set Vec4}
    (hV_proj : ∀ w ∈ V, projH4 w ∈ V)
    (J₀ : DoubleNullJetData4) {δJ₁ δJ₂ : DoubleNullJetData4}
    (heq : JetDataEqOn4 V δJ₁ δJ₂) :
    ∀ w ∈ V, linJetMetric4 J₀ δJ₁ w = linJetMetric4 J₀ δJ₂ w := by
  intro w hw
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19⟩ :=
    heq (projH4 w) (hV_proj w hw)
  ext a d
  unfold linJetMetric4 jetBeta2 jetBeta3
  dsimp only
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19]

/-- Open-domain congruence across `linStage1Step..linStage5SymRHS` whenever `δJ₁` and `δJ₂` agree on
an open `projH4`-invariant set `V`. -/
lemma linStages_congr_on {V : Set Vec4} (hV : IsOpen V) (hV_proj : ∀ w ∈ V, projH4 w ∈ V)
    (μ_div b : ℝ) (hb : |b| < 1) (c : Bool)
    {δJ₁ δJ₂ : DoubleNullJetData4} (heq : JetDataEqOn4 V δJ₁ δJ₂) :
    JetDataEqOn4 V (linStage1Step μ_div b hb c δJ₁) (linStage1Step μ_div b hb c δJ₂) ∧
    (∀ z ∈ V, ∀ i : Fin 3, linStage2RHS b hb c δJ₁ z i = linStage2RHS b hb c δJ₂ z i) ∧
    JetDataEqOn4 V (linStage2Step b hb c δJ₁) (linStage2Step b hb c δJ₂) ∧
    JetDataEqOn4 V (linStage3Step b hb c δJ₁) (linStage3Step b hb c δJ₂) ∧
    JetDataEqOn4 V (linStage4Step b hb c δJ₁) (linStage4Step b hb c δJ₂) ∧
    (∀ z ∈ V, ∀ i : Fin 3, linStage5SymRHS b hb c δJ₁ z i = linStage5SymRHS b hb c δJ₂ z i) := by
  have hp_eq : ∀ (f₁ f₂ : Vec4 → ℝ), (∀ w ∈ V, f₁ w = f₂ w) →
      ∀ z ∈ V, pderiv4 1 f₁ (projH4 z) = pderiv4 1 f₂ (projH4 z) := fun f₁ f₂ hf z hz =>
    pderiv4_eq_of_eventuallyEq
      (Filter.eventually_of_mem (hV.mem_nhds (hV_proj z hz)) hf) 1
  have hmat_eq : ∀ z ∈ V, ∀ i j : Fin 3,
      linStage2Mat4 (unitKerrVacJet b hb c).g22 (unitKerrVacJet b hb c).g23
        (unitKerrVacJet b hb c).g33 δJ₁.g22 δJ₁.g23 δJ₁.g33 i j (projH4 z) =
      linStage2Mat4 (unitKerrVacJet b hb c).g22 (unitKerrVacJet b hb c).g23
        (unitKerrVacJet b hb c).g33 δJ₂.g22 δJ₂.g23 δJ₂.g33 i j (projH4 z) := by
    intro z hz i j
    have hpz : projH4 (projH4 z) = projH4 z := projH4_idem z
    unfold linStage2Mat4
    dsimp only
    rw [hpz, hp_eq _ _ (fun w hw => (heq w hw).2.1) z hz,
        hp_eq _ _ (fun w hw => (heq w hw).2.2.1) z hz,
        hp_eq _ _ (fun w hw => (heq w hw).2.2.2.1) z hz]
  have hric_J : ∀ (J : DoubleNullJetData4) (z : Vec4), z ∈ V →
      (∀ μ ν : Fin 4,
        linRicci4 (jetDoubleNullMetric4 J) (linJetMetric4 J δJ₁) (projH4 z) μ ν =
          linRicci4 (jetDoubleNullMetric4 J) (linJetMetric4 J δJ₂) (projH4 z) μ ν) ∧
      (∀ α μ ν : Fin 4,
        pderiv4 α (fun w => linRicci4 (jetDoubleNullMetric4 J) (linJetMetric4 J δJ₁) w μ ν) (projH4 z) =
          pderiv4 α (fun w => linRicci4 (jetDoubleNullMetric4 J) (linJetMetric4 J δJ₂) w μ ν) (projH4 z)) := by
    intro J z hz
    have hc := linRicci4_congr_of_open hV (g₀ := jetDoubleNullMetric4 J)
      (linJetMetric4_eq_on_of_jetDataEqOn4 hV_proj J heq)
    exact ⟨hc.1 (projH4 z) (hV_proj z hz), hc.2 (projH4 z) (hV_proj z hz)⟩
  have hst1 : JetDataEqOn4 V (linStage1Step μ_div b hb c δJ₁) (linStage1Step μ_div b hb c δJ₂) := by
    intro z hz
    obtain ⟨e1, e2, e3, e4, _⟩ := heq z hz
    obtain ⟨ep1, ep2, ep3, ep4, _⟩ := heq (projH4 z) (hV_proj z hz)
    have hr := (hric_J (unitKerrVacJet b hb c).toStage0 z hz).1
    have hdΩ : pderiv4 1 (fun w => 2 * δJ₁.Ω₀ w / (unitKerrVacJet b hb c).Ω₀ w) (projH4 z) =
        pderiv4 1 (fun w => 2 * δJ₂.Ω₀ w / (unitKerrVacJet b hb c).Ω₀ w) (projH4 z) :=
      hp_eq _ _ (fun w hw => by rw [(heq w hw).1]) z hz
    refine ⟨e1, e2, e3, e4, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · unfold linStage1Step; dsimp only
      rw [hdΩ, hp_eq _ _ (fun w hw => (heq w hw).2.1) z hz,
          hp_eq _ _ (fun w hw => (heq w hw).2.2.1) z hz,
          hp_eq _ _ (fun w hw => (heq w hw).2.2.2.1) z hz,
          hr 1 2, hr 1 3, ep1, ep2, ep3, ep4]
    · unfold linStage1Step; dsimp only
      rw [hdΩ, hp_eq _ _ (fun w hw => (heq w hw).2.1) z hz,
          hp_eq _ _ (fun w hw => (heq w hw).2.2.1) z hz,
          hp_eq _ _ (fun w hw => (heq w hw).2.2.2.1) z hz,
          hr 1 2, hr 1 3, ep1, ep2, ep3, ep4]
  have hrhs2 : ∀ z ∈ V, ∀ i : Fin 3, linStage2RHS b hb c δJ₁ z i = linStage2RHS b hb c δJ₂ z i := by
    intro z hz i
    unfold linStage2RHS; dsimp only
    rw [(hric_J (unitKerrVacJet b hb c).toStage1 z hz).1 (tanPairA i) (tanPairB i),
        (heq (projH4 z) (hV_proj z hz)).1]
    congr 2; refine Finset.sum_congr rfl fun j _ => by rw [hmat_eq z hz i j]
  have hst2 : JetDataEqOn4 V (linStage2Step b hb c δJ₁) (linStage2Step b hb c δJ₂) := by
    intro z hz
    obtain ⟨e1, e2, e3, e4, e5, e6, _⟩ := heq z hz
    exact ⟨e1, e2, e3, e4, e5, e6,
      by dsimp [linStage2Step]; rw [hrhs2 z hz 0],
      by dsimp [linStage2Step]; rw [hrhs2 z hz 1],
      by dsimp [linStage2Step]; rw [hrhs2 z hz 2],
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hst3 : JetDataEqOn4 V (linStage3Step b hb c δJ₁) (linStage3Step b hb c δJ₂) := by
    intro z hz
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, _⟩ := heq z hz
    refine ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    unfold linStage3Step; dsimp only
    rw [(hric_J (unitKerrVacJet b hb c).toStage2 z hz).1 0 1,
        (heq (projH4 z) (hV_proj z hz)).1]
  have hst4 : JetDataEqOn4 V (linStage4Step b hb c δJ₁) (linStage4Step b hb c δJ₂) := by
    intro z hz
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, _⟩ := heq z hz
    obtain ⟨_, ep2, ep3, ep4, _⟩ := heq (projH4 z) (hV_proj z hz)
    have hr := (hric_J (unitKerrVacJet b hb c).toStage3 z hz).1
    refine ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ <;>
      (unfold linStage4Step; dsimp only; rw [hr 0 2, hr 0 3, ep2, ep3, ep4])
  have hrhs5 : ∀ z ∈ V, ∀ i : Fin 3,
      linStage5SymRHS b hb c δJ₁ z i = linStage5SymRHS b hb c δJ₂ z i := by
    intro z hz i
    unfold linStage5SymRHS; dsimp only
    rw [(hric_J (unitKerrVacJet b hb c).toStage4 z hz).2 0 (tanPairA i) (tanPairB i)]
    congr 1; refine Finset.sum_congr rfl fun j _ => by rw [hmat_eq z hz i j]
  exact ⟨hst1, hrhs2, hst2, hst3, hst4, hrhs5⟩
private lemma linStage_ric_linear_on_cylH4 (b : ℝ) (hb : |b| < 1) (c : Bool)
    {δJ₁ δJ₂ : DoubleNullJetData4}
    (h₁ : JetSmoothOn4 δJ₁) (h₂ : JetSmoothOn4 δJ₂)
    (J : DoubleNullJetData4)
    (hJ_m : ∀ m : ℕ, JetDataContDiffOn4 (m + 4) 0 2 J)
    (hJ_st0 : J.toStage0 = (unitKerrVacJet b hb c).toStage0)
    (hJ_sm : JetSmoothOn4 J) :
    ∀ z ∈ cylH4 0 2,
      (∀ μ ν : Fin 4,
        linRicci4 (jetDoubleNullMetric4 J) (linJetMetric4 J (addJetData4 δJ₁ δJ₂)) (projH4 z) μ ν =
          linRicci4 (jetDoubleNullMetric4 J) (linJetMetric4 J δJ₁) (projH4 z) μ ν +
          linRicci4 (jetDoubleNullMetric4 J) (linJetMetric4 J δJ₂) (projH4 z) μ ν) ∧
      (∀ (a : ℝ) (μ ν : Fin 4),
        linRicci4 (jetDoubleNullMetric4 J) (linJetMetric4 J (smulJetData4 a δJ₁)) (projH4 z) μ ν =
          a * linRicci4 (jetDoubleNullMetric4 J) (linJetMetric4 J δJ₁) (projH4 z) μ ν) ∧
      (∀ α μ ν : Fin 4,
        pderiv4 α (fun w => linRicci4 (jetDoubleNullMetric4 J)
          (linJetMetric4 J (addJetData4 δJ₁ δJ₂)) w μ ν) (projH4 z) =
          pderiv4 α (fun w => linRicci4 (jetDoubleNullMetric4 J) (linJetMetric4 J δJ₁) w μ ν) (projH4 z) +
          pderiv4 α (fun w => linRicci4 (jetDoubleNullMetric4 J) (linJetMetric4 J δJ₂) w μ ν) (projH4 z)) ∧
      (∀ (a : ℝ) (α μ ν : Fin 4),
        pderiv4 α (fun w => linRicci4 (jetDoubleNullMetric4 J)
          (linJetMetric4 J (smulJetData4 a δJ₁)) w μ ν) (projH4 z) =
          a * pderiv4 α (fun w => linRicci4 (jetDoubleNullMetric4 J)
            (linJetMetric4 J δJ₁) w μ ν) (projH4 z)) := by
  intro z hz
  obtain ⟨hU_open, hH_mem, hM_cd, hM_det, _⟩ := unitKerrStage_domain_and_smooth b hb c J hJ_m hJ_st0
  have hsub : jetDoubleNullDomain4 0 2 J ⊆ cylH4 0 2 := fun _ hw => hw.1
  have h4le : (4 : WithTop ℕ∞) ≤ smoothOrder := WithTop.coe_le_coe.mpr le_top
  have hlin := linRicci4_and_pderiv4_linear_on hU_open
    (fun r s => ((hM_cd r s).of_le h4le).mono hsub)
    hM_det
    (fun r s => ((contDiffOn_linJetMetric4_of_jetSmoothOn4 hJ_sm h₁ r s).of_le h4le).mono hsub)
    (fun r s => ((contDiffOn_linJetMetric4_of_jetSmoothOn4 hJ_sm h₂ r s).of_le h4le).mono hsub)
  have hp_dom : projH4 z ∈ jetDoubleNullDomain4 0 2 J :=
    hH_mem (projH4 z) (projH4_mem_cylH4.mpr hz) (projH4_zero z)
  have hadd_fn : linJetMetric4 J (addJetData4 δJ₁ δJ₂) =
      fun w => linJetMetric4 J δJ₁ w + linJetMetric4 J δJ₂ w := by
    ext w r s; exact congrFun (congrFun (linJetMetric4_add J δJ₁ δJ₂ w) r) s
  have hsm_fn : ∀ a : ℝ, linJetMetric4 J (smulJetData4 a δJ₁) =
      fun w => a • linJetMetric4 J δJ₁ w := fun a => by
    ext w r s; exact congrFun (congrFun (linJetMetric4_smul J a δJ₁ w) r) s
  refine ⟨fun μ ν => by rw [hadd_fn]; exact hlin.1 (projH4 z) hp_dom μ ν,
    fun a μ ν => by rw [hsm_fn a]; exact hlin.2.1 a (projH4 z) hp_dom μ ν,
    fun α μ ν => by rw [hadd_fn]; exact hlin.2.2.1 (projH4 z) hp_dom α μ ν,
    fun a α μ ν => by rw [hsm_fn a]; exact hlin.2.2.2 a (projH4 z) hp_dom α μ ν⟩

private lemma linStage2Mat4_linear_on_cylH4 (b : ℝ) (hb : |b| < 1) (c : Bool)
    {δJ₁ δJ₂ : DoubleNullJetData4}
    (h₁ : JetSmoothOn4 δJ₁) (h₂ : JetSmoothOn4 δJ₂) :
    (∀ z ∈ cylH4 0 2, ∀ i j : Fin 3,
      linStage2Mat4 (unitKerrVacJet b hb c).g22 (unitKerrVacJet b hb c).g23
        (unitKerrVacJet b hb c).g33
        (addJetData4 δJ₁ δJ₂).g22 (addJetData4 δJ₁ δJ₂).g23 (addJetData4 δJ₁ δJ₂).g33
        i j (projH4 z) =
      linStage2Mat4 (unitKerrVacJet b hb c).g22 (unitKerrVacJet b hb c).g23
        (unitKerrVacJet b hb c).g33 δJ₁.g22 δJ₁.g23 δJ₁.g33 i j (projH4 z) +
      linStage2Mat4 (unitKerrVacJet b hb c).g22 (unitKerrVacJet b hb c).g23
        (unitKerrVacJet b hb c).g33 δJ₂.g22 δJ₂.g23 δJ₂.g33 i j (projH4 z)) ∧
    (∀ (a : ℝ), ∀ z ∈ cylH4 0 2, ∀ i j : Fin 3,
      linStage2Mat4 (unitKerrVacJet b hb c).g22 (unitKerrVacJet b hb c).g23
        (unitKerrVacJet b hb c).g33
        (smulJetData4 a δJ₁).g22 (smulJetData4 a δJ₁).g23 (smulJetData4 a δJ₁).g33
        i j (projH4 z) =
      a * linStage2Mat4 (unitKerrVacJet b hb c).g22 (unitKerrVacJet b hb c).g23
        (unitKerrVacJet b hb c).g33 δJ₁.g22 δJ₁.g23 δJ₁.g33 i j (projH4 z)) := by
  have hopen_cyl : IsOpen (cylH4 0 2) := isOpen_cylH4 0 2
  obtain ⟨_, h1_22, h1_23, h1_33, _⟩ := contDiffOn_cylH4_of_jetSmoothOn4 h₁
  obtain ⟨_, h2_22, h2_23, h2_33, _⟩ := contDiffOn_cylH4_of_jetSmoothOn4 h₂
  have hdiff_at : ∀ {f : Vec4 → ℝ}, ContDiffOn ℝ smoothOrder f (cylH4 0 2) →
      ∀ z ∈ cylH4 0 2, DifferentiableAt ℝ f (projH4 z) := fun hf z hz =>
    (hf.contDiffAt (hopen_cyl.mem_nhds (projH4_mem_cylH4.mpr hz))).differentiableAt
      (by simp [smoothOrder])
  refine ⟨fun z hz i j => ?_, fun a z hz i j => ?_⟩
  · unfold linStage2Mat4
    dsimp only [addJetData4]
    rw [projH4_idem,
        pderiv4_add (hdiff_at h1_22 z hz) (hdiff_at h2_22 z hz) 1,
        pderiv4_add (hdiff_at h1_23 z hz) (hdiff_at h2_23 z hz) 1,
        pderiv4_add (hdiff_at h1_33 z hz) (hdiff_at h2_33 z hz) 1]
    fin_cases i <;> fin_cases j <;>
      (simp only [linStage2MatEntry, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Fin.val_zero, Fin.val_one]; ring)
  · unfold linStage2Mat4
    dsimp only [smulJetData4]
    rw [projH4_idem,
        pderiv4_const_mul (hdiff_at h1_22 z hz) a 1,
        pderiv4_const_mul (hdiff_at h1_23 z hz) a 1,
        pderiv4_const_mul (hdiff_at h1_33 z hz) a 1]
    fin_cases i <;> fin_cases j <;>
      (simp only [linStage2MatEntry, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Fin.val_zero, Fin.val_one]; ring)

private lemma linStages_add_on_cylH4 (μ_div b : ℝ) (hb : |b| < 1) (c : Bool)
    {δJ₁ δJ₂ : DoubleNullJetData4}
    (h₁ : JetSmoothOn4 δJ₁) (h₂ : JetSmoothOn4 δJ₂) :
    JetDataEqOn4 (cylH4 0 2)
      (linStage1Step μ_div b hb c (addJetData4 δJ₁ δJ₂))
      (addJetData4 (linStage1Step μ_div b hb c δJ₁) (linStage1Step μ_div b hb c δJ₂)) ∧
    (∀ z ∈ cylH4 0 2, ∀ i : Fin 3,
      linStage2RHS b hb c (addJetData4 δJ₁ δJ₂) z i =
        linStage2RHS b hb c δJ₁ z i + linStage2RHS b hb c δJ₂ z i) ∧
    JetDataEqOn4 (cylH4 0 2)
      (linStage2Step b hb c (addJetData4 δJ₁ δJ₂))
      (addJetData4 (linStage2Step b hb c δJ₁) (linStage2Step b hb c δJ₂)) ∧
    JetDataEqOn4 (cylH4 0 2)
      (linStage3Step b hb c (addJetData4 δJ₁ δJ₂))
      (addJetData4 (linStage3Step b hb c δJ₁) (linStage3Step b hb c δJ₂)) ∧
    JetDataEqOn4 (cylH4 0 2)
      (linStage4Step b hb c (addJetData4 δJ₁ δJ₂))
      (addJetData4 (linStage4Step b hb c δJ₁) (linStage4Step b hb c δJ₂)) ∧
    (∀ z ∈ cylH4 0 2, ∀ i : Fin 3,
      linStage5SymRHS b hb c (addJetData4 δJ₁ δJ₂) z i =
        linStage5SymRHS b hb c δJ₁ z i + linStage5SymRHS b hb c δJ₂ z i) := by
  have hopen_cyl : IsOpen (cylH4 0 2) := isOpen_cylH4 0 2
  obtain ⟨h1_Ω, h1_22, h1_23, h1_33, _⟩ := contDiffOn_cylH4_of_jetSmoothOn4 h₁
  obtain ⟨h2_Ω, h2_22, h2_23, h2_33, _⟩ := contDiffOn_cylH4_of_jetSmoothOn4 h₂
  obtain ⟨hbg_Ω, _⟩ := contDiffOn_unitKerrVacJet_fields b hb c
  obtain ⟨_, hst0_f, hst1_f, hst2_f, hst3_f, hst4_f⟩ := jetFamilySmoothOn4_unitKerrVacJet b hb c
  have hdiff_at : ∀ {f : Vec4 → ℝ}, ContDiffOn ℝ smoothOrder f (cylH4 0 2) →
      ∀ z ∈ cylH4 0 2, DifferentiableAt ℝ f (projH4 z) := fun hf z hz =>
    (hf.contDiffAt (hopen_cyl.mem_nhds (projH4_mem_cylH4.mpr hz))).differentiableAt
      (by simp [smoothOrder])
  have hmat_lin := (linStage2Mat4_linear_on_cylH4 b hb c h₁ h₂).1
  have hΩ1_cd : ContDiffOn ℝ smoothOrder
      (fun w => 2 * δJ₁.Ω₀ w / (unitKerrVacJet b hb c).Ω₀ w) (cylH4 0 2) :=
    (contDiffOn_const.mul h1_Ω).div hbg_Ω fun _ _ => ne_of_gt (collarOmega0_pos _ _ _)
  have hΩ2_cd : ContDiffOn ℝ smoothOrder
      (fun w => 2 * δJ₂.Ω₀ w / (unitKerrVacJet b hb c).Ω₀ w) (cylH4 0 2) :=
    (contDiffOn_const.mul h2_Ω).div hbg_Ω fun _ _ => ne_of_gt (collarOmega0_pos _ _ _)
  have hr0 := linStage_ric_linear_on_cylH4 b hb c h₁ h₂ (unitKerrVacJet b hb c).toStage0
    (fun m => (unitKerrVacJet_forall_nat_cd b hb c m).toStage0) rfl hst0_f
  have hr1 := linStage_ric_linear_on_cylH4 b hb c h₁ h₂ (unitKerrVacJet b hb c).toStage1
    (fun m => (unitKerrVacJet_forall_nat_cd b hb c m).toStage1) rfl hst1_f
  have hr2 := linStage_ric_linear_on_cylH4 b hb c h₁ h₂ (unitKerrVacJet b hb c).toStage2
    (fun m => (unitKerrVacJet_forall_nat_cd b hb c m).toStage2) rfl hst2_f
  have hr3 := linStage_ric_linear_on_cylH4 b hb c h₁ h₂ (unitKerrVacJet b hb c).toStage3
    (fun m => (unitKerrVacJet_forall_nat_cd b hb c m).toStage3) rfl hst3_f
  have hr4 := linStage_ric_linear_on_cylH4 b hb c h₁ h₂ (unitKerrVacJet b hb c).toStage4
    (fun m => (unitKerrVacJet_forall_nat_cd b hb c m).toStage4) rfl hst4_f
  have hst1_add : JetDataEqOn4 (cylH4 0 2)
      (linStage1Step μ_div b hb c (addJetData4 δJ₁ δJ₂))
      (addJetData4 (linStage1Step μ_div b hb c δJ₁) (linStage1Step μ_div b hb c δJ₂)) := by
    intro z hz
    have hdΩ : pderiv4 1 (fun w => 2 * (δJ₁.Ω₀ w + δJ₂.Ω₀ w) / (unitKerrVacJet b hb c).Ω₀ w) (projH4 z) =
        pderiv4 1 (fun w => 2 * δJ₁.Ω₀ w / (unitKerrVacJet b hb c).Ω₀ w) (projH4 z) +
        pderiv4 1 (fun w => 2 * δJ₂.Ω₀ w / (unitKerrVacJet b hb c).Ω₀ w) (projH4 z) := by
      have hfn : (fun w => 2 * (δJ₁.Ω₀ w + δJ₂.Ω₀ w) / (unitKerrVacJet b hb c).Ω₀ w) =
          fun w => 2 * δJ₁.Ω₀ w / (unitKerrVacJet b hb c).Ω₀ w +
            2 * δJ₂.Ω₀ w / (unitKerrVacJet b hb c).Ω₀ w := by ext w; ring
      rw [hfn, pderiv4_add (hdiff_at hΩ1_cd z hz) (hdiff_at hΩ2_cd z hz) 1]
    refine ⟨rfl, rfl, rfl, rfl, ?_, ?_,
      by dsimp only [linStage1Step, addJetData4]; ring, by dsimp only [linStage1Step, addJetData4]; ring,
      by dsimp only [linStage1Step, addJetData4]; ring, by dsimp only [linStage1Step, addJetData4]; ring,
      by dsimp only [linStage1Step, addJetData4]; ring, by dsimp only [linStage1Step, addJetData4]; ring,
      by dsimp only [linStage1Step, addJetData4]; ring, by dsimp only [linStage1Step, addJetData4]; ring,
      by dsimp only [linStage1Step, addJetData4]; ring, by dsimp only [linStage1Step, addJetData4]; ring,
      by dsimp only [linStage1Step, addJetData4]; ring, by dsimp only [linStage1Step, addJetData4]; ring,
      by dsimp only [linStage1Step, addJetData4]; ring⟩ <;>
    · unfold linStage1Step; dsimp only
      rw [(hr0 z hz).1 1 2, (hr0 z hz).1 1 3]
      dsimp only [addJetData4]
      rw [hdΩ,
          pderiv4_add (hdiff_at h1_22 z hz) (hdiff_at h2_22 z hz) 1,
          pderiv4_add (hdiff_at h1_23 z hz) (hdiff_at h2_23 z hz) 1,
          pderiv4_add (hdiff_at h1_33 z hz) (hdiff_at h2_33 z hz) 1]
      ring
  have hrhs2_add : ∀ z ∈ cylH4 0 2, ∀ i : Fin 3,
      linStage2RHS b hb c (addJetData4 δJ₁ δJ₂) z i =
        linStage2RHS b hb c δJ₁ z i + linStage2RHS b hb c δJ₂ z i := by
    intro z hz i
    unfold linStage2RHS; simp_rw [hmat_lin z hz i]
    rw [(hr1 z hz).1 (tanPairA i) (tanPairB i)]
    dsimp [addJetData4]; simp only [Fin.sum_univ_three]; ring
  have hst2_add : JetDataEqOn4 (cylH4 0 2)
      (linStage2Step b hb c (addJetData4 δJ₁ δJ₂))
      (addJetData4 (linStage2Step b hb c δJ₁) (linStage2Step b hb c δJ₂)) := by
    intro z hz
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl,
      by change linStage2RHS b hb c (addJetData4 δJ₁ δJ₂) z 0 / (-unitKerrKappa b) =
           linStage2RHS b hb c δJ₁ z 0 / (-unitKerrKappa b) + linStage2RHS b hb c δJ₂ z 0 / (-unitKerrKappa b)
         rw [hrhs2_add z hz 0]; ring,
      by change linStage2RHS b hb c (addJetData4 δJ₁ δJ₂) z 1 / (-unitKerrKappa b) =
           linStage2RHS b hb c δJ₁ z 1 / (-unitKerrKappa b) + linStage2RHS b hb c δJ₂ z 1 / (-unitKerrKappa b)
         rw [hrhs2_add z hz 1]; ring,
      by change linStage2RHS b hb c (addJetData4 δJ₁ δJ₂) z 2 / (-unitKerrKappa b) =
           linStage2RHS b hb c δJ₁ z 2 / (-unitKerrKappa b) + linStage2RHS b hb c δJ₂ z 2 / (-unitKerrKappa b)
         rw [hrhs2_add z hz 2]; ring,
      by dsimp only [linStage2Step, addJetData4]; ring, by dsimp only [linStage2Step, addJetData4]; ring,
      by dsimp only [linStage2Step, addJetData4]; ring, by dsimp only [linStage2Step, addJetData4]; ring,
      by dsimp only [linStage2Step, addJetData4]; ring, by dsimp only [linStage2Step, addJetData4]; ring,
      by dsimp only [linStage2Step, addJetData4]; ring, by dsimp only [linStage2Step, addJetData4]; ring,
      by dsimp only [linStage2Step, addJetData4]; ring, by dsimp only [linStage2Step, addJetData4]; ring⟩
  have hst3_add : JetDataEqOn4 (cylH4 0 2)
      (linStage3Step b hb c (addJetData4 δJ₁ δJ₂))
      (addJetData4 (linStage3Step b hb c δJ₁) (linStage3Step b hb c δJ₂)) := by
    intro z hz
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_,
      by dsimp only [linStage3Step, addJetData4]; ring, by dsimp only [linStage3Step, addJetData4]; ring,
      by dsimp only [linStage3Step, addJetData4]; ring, by dsimp only [linStage3Step, addJetData4]; ring,
      by dsimp only [linStage3Step, addJetData4]; ring, by dsimp only [linStage3Step, addJetData4]; ring,
      by dsimp only [linStage3Step, addJetData4]; ring, by dsimp only [linStage3Step, addJetData4]; ring,
      by dsimp only [linStage3Step, addJetData4]; ring⟩
    unfold linStage3Step; dsimp only; rw [(hr2 z hz).1 0 1]; dsimp only [addJetData4]; ring
  have hst4_add : JetDataEqOn4 (cylH4 0 2)
      (linStage4Step b hb c (addJetData4 δJ₁ δJ₂))
      (addJetData4 (linStage4Step b hb c δJ₁) (linStage4Step b hb c δJ₂)) := by
    intro z hz
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_,
      by dsimp only [linStage4Step, addJetData4]; ring, by dsimp only [linStage4Step, addJetData4]; ring,
      by dsimp only [linStage4Step, addJetData4]; ring, by dsimp only [linStage4Step, addJetData4]; ring,
      by dsimp only [linStage4Step, addJetData4]; ring, by dsimp only [linStage4Step, addJetData4]; ring,
      by dsimp only [linStage4Step, addJetData4]; ring⟩ <;>
    · unfold linStage4Step; dsimp only
      rw [(hr3 z hz).1 0 2, (hr3 z hz).1 0 3]; dsimp only [addJetData4]; ring
  have hrhs5_add : ∀ z ∈ cylH4 0 2, ∀ i : Fin 3,
      linStage5SymRHS b hb c (addJetData4 δJ₁ δJ₂) z i =
        linStage5SymRHS b hb c δJ₁ z i + linStage5SymRHS b hb c δJ₂ z i := by
    intro z hz i
    unfold linStage5SymRHS; simp_rw [hmat_lin z hz i]
    rw [(hr4 z hz).2.2.1 0 (tanPairA i) (tanPairB i)]
    simp only [Fin.sum_univ_three]; ring
  exact ⟨hst1_add, hrhs2_add, hst2_add, hst3_add, hst4_add, hrhs5_add⟩

private lemma linStages_smul_on_cylH4 (μ_div b : ℝ) (hb : |b| < 1) (c : Bool)
    {δJ₁ : DoubleNullJetData4} (h₁ : JetSmoothOn4 δJ₁) :
    (∀ a : ℝ, JetDataEqOn4 (cylH4 0 2)
      (linStage1Step μ_div b hb c (smulJetData4 a δJ₁))
      (smulJetData4 a (linStage1Step μ_div b hb c δJ₁))) ∧
    (∀ (a : ℝ), ∀ z ∈ cylH4 0 2, ∀ i : Fin 3,
      linStage2RHS b hb c (smulJetData4 a δJ₁) z i = a * linStage2RHS b hb c δJ₁ z i) ∧
    (∀ a : ℝ, JetDataEqOn4 (cylH4 0 2)
      (linStage2Step b hb c (smulJetData4 a δJ₁))
      (smulJetData4 a (linStage2Step b hb c δJ₁))) ∧
    (∀ a : ℝ, JetDataEqOn4 (cylH4 0 2)
      (linStage3Step b hb c (smulJetData4 a δJ₁))
      (smulJetData4 a (linStage3Step b hb c δJ₁))) ∧
    (∀ a : ℝ, JetDataEqOn4 (cylH4 0 2)
      (linStage4Step b hb c (smulJetData4 a δJ₁))
      (smulJetData4 a (linStage4Step b hb c δJ₁))) ∧
    (∀ (a : ℝ), ∀ z ∈ cylH4 0 2, ∀ i : Fin 3,
      linStage5SymRHS b hb c (smulJetData4 a δJ₁) z i = a * linStage5SymRHS b hb c δJ₁ z i) := by
  have hopen_cyl : IsOpen (cylH4 0 2) := isOpen_cylH4 0 2
  obtain ⟨h1_Ω, h1_22, h1_23, h1_33, _⟩ := contDiffOn_cylH4_of_jetSmoothOn4 h₁
  obtain ⟨hbg_Ω, _⟩ := contDiffOn_unitKerrVacJet_fields b hb c
  obtain ⟨_, hst0_f, hst1_f, hst2_f, hst3_f, hst4_f⟩ := jetFamilySmoothOn4_unitKerrVacJet b hb c
  have hdiff_at : ∀ {f : Vec4 → ℝ}, ContDiffOn ℝ smoothOrder f (cylH4 0 2) →
      ∀ z ∈ cylH4 0 2, DifferentiableAt ℝ f (projH4 z) := fun hf z hz =>
    (hf.contDiffAt (hopen_cyl.mem_nhds (projH4_mem_cylH4.mpr hz))).differentiableAt
      (by simp [smoothOrder])
  have hmat_sm := (linStage2Mat4_linear_on_cylH4 b hb c h₁ h₁).2
  have hΩ1_cd : ContDiffOn ℝ smoothOrder
      (fun w => 2 * δJ₁.Ω₀ w / (unitKerrVacJet b hb c).Ω₀ w) (cylH4 0 2) :=
    (contDiffOn_const.mul h1_Ω).div hbg_Ω fun _ _ => ne_of_gt (collarOmega0_pos _ _ _)
  have hr0 := linStage_ric_linear_on_cylH4 b hb c h₁ h₁ (unitKerrVacJet b hb c).toStage0
    (fun m => (unitKerrVacJet_forall_nat_cd b hb c m).toStage0) rfl hst0_f
  have hr1 := linStage_ric_linear_on_cylH4 b hb c h₁ h₁ (unitKerrVacJet b hb c).toStage1
    (fun m => (unitKerrVacJet_forall_nat_cd b hb c m).toStage1) rfl hst1_f
  have hr2 := linStage_ric_linear_on_cylH4 b hb c h₁ h₁ (unitKerrVacJet b hb c).toStage2
    (fun m => (unitKerrVacJet_forall_nat_cd b hb c m).toStage2) rfl hst2_f
  have hr3 := linStage_ric_linear_on_cylH4 b hb c h₁ h₁ (unitKerrVacJet b hb c).toStage3
    (fun m => (unitKerrVacJet_forall_nat_cd b hb c m).toStage3) rfl hst3_f
  have hr4 := linStage_ric_linear_on_cylH4 b hb c h₁ h₁ (unitKerrVacJet b hb c).toStage4
    (fun m => (unitKerrVacJet_forall_nat_cd b hb c m).toStage4) rfl hst4_f
  have hst1_sm : ∀ a : ℝ, JetDataEqOn4 (cylH4 0 2)
      (linStage1Step μ_div b hb c (smulJetData4 a δJ₁))
      (smulJetData4 a (linStage1Step μ_div b hb c δJ₁)) := by
    intro a z hz
    have hdΩ : pderiv4 1 (fun w => 2 * (a * δJ₁.Ω₀ w) / (unitKerrVacJet b hb c).Ω₀ w) (projH4 z) =
        a * pderiv4 1 (fun w => 2 * δJ₁.Ω₀ w / (unitKerrVacJet b hb c).Ω₀ w) (projH4 z) := by
      have hfn : (fun w => 2 * (a * δJ₁.Ω₀ w) / (unitKerrVacJet b hb c).Ω₀ w) =
          fun w => a * (2 * δJ₁.Ω₀ w / (unitKerrVacJet b hb c).Ω₀ w) := by ext w; ring
      rw [hfn, pderiv4_const_mul (hdiff_at hΩ1_cd z hz) a 1]
    refine ⟨rfl, rfl, rfl, rfl, ?_, ?_,
      by dsimp only [linStage1Step, smulJetData4]; ring, by dsimp only [linStage1Step, smulJetData4]; ring,
      by dsimp only [linStage1Step, smulJetData4]; ring, by dsimp only [linStage1Step, smulJetData4]; ring,
      by dsimp only [linStage1Step, smulJetData4]; ring, by dsimp only [linStage1Step, smulJetData4]; ring,
      by dsimp only [linStage1Step, smulJetData4]; ring, by dsimp only [linStage1Step, smulJetData4]; ring,
      by dsimp only [linStage1Step, smulJetData4]; ring, by dsimp only [linStage1Step, smulJetData4]; ring,
      by dsimp only [linStage1Step, smulJetData4]; ring, by dsimp only [linStage1Step, smulJetData4]; ring,
      by dsimp only [linStage1Step, smulJetData4]; ring⟩ <;>
    · unfold linStage1Step; dsimp only
      rw [(hr0 z hz).2.1 a 1 2, (hr0 z hz).2.1 a 1 3]
      dsimp only [smulJetData4]
      rw [hdΩ,
          pderiv4_const_mul (hdiff_at h1_22 z hz) a 1,
          pderiv4_const_mul (hdiff_at h1_23 z hz) a 1,
          pderiv4_const_mul (hdiff_at h1_33 z hz) a 1]
      ring
  have hrhs2_sm : ∀ (a : ℝ), ∀ z ∈ cylH4 0 2, ∀ i : Fin 3,
      linStage2RHS b hb c (smulJetData4 a δJ₁) z i = a * linStage2RHS b hb c δJ₁ z i := by
    intro a z hz i
    unfold linStage2RHS; simp_rw [hmat_sm a z hz i]
    rw [(hr1 z hz).2.1 a (tanPairA i) (tanPairB i)]
    dsimp [smulJetData4]; simp only [Fin.sum_univ_three]; ring
  have hst2_sm : ∀ a : ℝ, JetDataEqOn4 (cylH4 0 2)
      (linStage2Step b hb c (smulJetData4 a δJ₁))
      (smulJetData4 a (linStage2Step b hb c δJ₁)) := by
    intro a z hz
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl,
      by change linStage2RHS b hb c (smulJetData4 a δJ₁) z 0 / (-unitKerrKappa b) =
           a * (linStage2RHS b hb c δJ₁ z 0 / (-unitKerrKappa b))
         rw [hrhs2_sm a z hz 0]; ring,
      by change linStage2RHS b hb c (smulJetData4 a δJ₁) z 1 / (-unitKerrKappa b) =
           a * (linStage2RHS b hb c δJ₁ z 1 / (-unitKerrKappa b))
         rw [hrhs2_sm a z hz 1]; ring,
      by change linStage2RHS b hb c (smulJetData4 a δJ₁) z 2 / (-unitKerrKappa b) =
           a * (linStage2RHS b hb c δJ₁ z 2 / (-unitKerrKappa b))
         rw [hrhs2_sm a z hz 2]; ring,
      by dsimp only [linStage2Step, smulJetData4]; ring, by dsimp only [linStage2Step, smulJetData4]; ring,
      by dsimp only [linStage2Step, smulJetData4]; ring, by dsimp only [linStage2Step, smulJetData4]; ring,
      by dsimp only [linStage2Step, smulJetData4]; ring, by dsimp only [linStage2Step, smulJetData4]; ring,
      by dsimp only [linStage2Step, smulJetData4]; ring, by dsimp only [linStage2Step, smulJetData4]; ring,
      by dsimp only [linStage2Step, smulJetData4]; ring, by dsimp only [linStage2Step, smulJetData4]; ring⟩
  have hst3_sm : ∀ a : ℝ, JetDataEqOn4 (cylH4 0 2)
      (linStage3Step b hb c (smulJetData4 a δJ₁))
      (smulJetData4 a (linStage3Step b hb c δJ₁)) := by
    intro a z hz
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_,
      by dsimp only [linStage3Step, smulJetData4]; ring, by dsimp only [linStage3Step, smulJetData4]; ring,
      by dsimp only [linStage3Step, smulJetData4]; ring, by dsimp only [linStage3Step, smulJetData4]; ring,
      by dsimp only [linStage3Step, smulJetData4]; ring, by dsimp only [linStage3Step, smulJetData4]; ring,
      by dsimp only [linStage3Step, smulJetData4]; ring, by dsimp only [linStage3Step, smulJetData4]; ring,
      by dsimp only [linStage3Step, smulJetData4]; ring⟩
    unfold linStage3Step; dsimp only; rw [(hr2 z hz).2.1 a 0 1]; dsimp only [smulJetData4]; ring
  have hst4_sm : ∀ a : ℝ, JetDataEqOn4 (cylH4 0 2)
      (linStage4Step b hb c (smulJetData4 a δJ₁))
      (smulJetData4 a (linStage4Step b hb c δJ₁)) := by
    intro a z hz
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_,
      by dsimp only [linStage4Step, smulJetData4]; ring, by dsimp only [linStage4Step, smulJetData4]; ring,
      by dsimp only [linStage4Step, smulJetData4]; ring, by dsimp only [linStage4Step, smulJetData4]; ring,
      by dsimp only [linStage4Step, smulJetData4]; ring, by dsimp only [linStage4Step, smulJetData4]; ring,
      by dsimp only [linStage4Step, smulJetData4]; ring⟩ <;>
    · unfold linStage4Step; dsimp only
      rw [(hr3 z hz).2.1 a 0 2, (hr3 z hz).2.1 a 0 3]; dsimp only [smulJetData4]; ring
  have hrhs5_sm : ∀ (a : ℝ), ∀ z ∈ cylH4 0 2, ∀ i : Fin 3,
      linStage5SymRHS b hb c (smulJetData4 a δJ₁) z i = a * linStage5SymRHS b hb c δJ₁ z i := by
    intro a z hz i
    unfold linStage5SymRHS; simp_rw [hmat_sm a z hz i]
    rw [(hr4 z hz).2.2.2 a 0 (tanPairA i) (tanPairB i)]
    simp only [Fin.sum_univ_three]; ring
  exact ⟨hst1_sm, hrhs2_sm, hst2_sm, hst3_sm, hst4_sm, hrhs5_sm⟩

/-- Exact `ℝ`-linearity on `cylH4 0 2` of `linStage1Step..linStage5SymRHS` for `C^∞` jet perturbations. -/
lemma linStages_linear_on_cylH4 (μ_div b : ℝ) (hb : |b| < 1) (c : Bool)
    {δJ₁ δJ₂ : DoubleNullJetData4}
    (h₁ : JetSmoothOn4 δJ₁) (h₂ : JetSmoothOn4 δJ₂) :
    JetDataEqOn4 (cylH4 0 2)
      (linStage1Step μ_div b hb c (addJetData4 δJ₁ δJ₂))
      (addJetData4 (linStage1Step μ_div b hb c δJ₁) (linStage1Step μ_div b hb c δJ₂)) ∧
    (∀ a : ℝ, JetDataEqOn4 (cylH4 0 2)
      (linStage1Step μ_div b hb c (smulJetData4 a δJ₁))
      (smulJetData4 a (linStage1Step μ_div b hb c δJ₁))) ∧
    (∀ z ∈ cylH4 0 2, ∀ i : Fin 3,
      linStage2RHS b hb c (addJetData4 δJ₁ δJ₂) z i =
        linStage2RHS b hb c δJ₁ z i + linStage2RHS b hb c δJ₂ z i) ∧
    (∀ (a : ℝ), ∀ z ∈ cylH4 0 2, ∀ i : Fin 3,
      linStage2RHS b hb c (smulJetData4 a δJ₁) z i = a * linStage2RHS b hb c δJ₁ z i) ∧
    JetDataEqOn4 (cylH4 0 2)
      (linStage2Step b hb c (addJetData4 δJ₁ δJ₂))
      (addJetData4 (linStage2Step b hb c δJ₁) (linStage2Step b hb c δJ₂)) ∧
    (∀ a : ℝ, JetDataEqOn4 (cylH4 0 2)
      (linStage2Step b hb c (smulJetData4 a δJ₁))
      (smulJetData4 a (linStage2Step b hb c δJ₁))) ∧
    JetDataEqOn4 (cylH4 0 2)
      (linStage3Step b hb c (addJetData4 δJ₁ δJ₂))
      (addJetData4 (linStage3Step b hb c δJ₁) (linStage3Step b hb c δJ₂)) ∧
    (∀ a : ℝ, JetDataEqOn4 (cylH4 0 2)
      (linStage3Step b hb c (smulJetData4 a δJ₁))
      (smulJetData4 a (linStage3Step b hb c δJ₁))) ∧
    JetDataEqOn4 (cylH4 0 2)
      (linStage4Step b hb c (addJetData4 δJ₁ δJ₂))
      (addJetData4 (linStage4Step b hb c δJ₁) (linStage4Step b hb c δJ₂)) ∧
    (∀ a : ℝ, JetDataEqOn4 (cylH4 0 2)
      (linStage4Step b hb c (smulJetData4 a δJ₁))
      (smulJetData4 a (linStage4Step b hb c δJ₁))) ∧
    (∀ z ∈ cylH4 0 2, ∀ i : Fin 3,
      linStage5SymRHS b hb c (addJetData4 δJ₁ δJ₂) z i =
        linStage5SymRHS b hb c δJ₁ z i + linStage5SymRHS b hb c δJ₂ z i) ∧
    (∀ (a : ℝ), ∀ z ∈ cylH4 0 2, ∀ i : Fin 3,
      linStage5SymRHS b hb c (smulJetData4 a δJ₁) z i = a * linStage5SymRHS b hb c δJ₁ z i) := by
  obtain ⟨a1, a2r, a2, a3, a4, a5r⟩ := linStages_add_on_cylH4 μ_div b hb c h₁ h₂
  obtain ⟨s1, s2r, s2, s3, s4, s5r⟩ := linStages_smul_on_cylH4 μ_div b hb c h₁
  exact ⟨a1, s1, a2r, s2r, a2, s2, a3, s3, a4, s4, a5r, s5r⟩

lemma contDiffOn_smooth_pderiv4 {U : Set Vec4} (hU : IsOpen U) (μ : Fin 4)
    {f : Vec4 → ℝ} (hf : ContDiffOn ℝ smoothOrder f U) :
    ContDiffOn ℝ smoothOrder (pderiv4 μ f) U :=
  contDiffOn_smooth_of_forall_nat fun m =>
    contDiffOn_pderiv4_of_open m μ hU (hf.of_le (WithTop.coe_le_coe.mpr le_top))

lemma mkVec4_zero_mem_cylH4 {p₀ : Pt2} (hp₀ : p₀ ∈ stereoDisk2 4)
    {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 2) :
    mkVec4 0 v p₀.1 p₀.2 ∈ cylH4 0 2 :=
  ⟨⟨by simpa using hv.1, by simpa using hv.2⟩,
   by simpa [stereoDisk2, normSq2] using hp₀⟩

/-- Tangential `(X, Y)`-jet vanishing up to order `m` along the vertical generator
`{(0, v, p₀.1, p₀.2) | v ∈ (0, 2)}`. -/
def XYJetZeroAt : ℕ → Pt2 → (Vec4 → ℝ) → Prop
  | 0, p₀, f => ∀ v ∈ Ioo (0 : ℝ) 2, f (mkVec4 0 v p₀.1 p₀.2) = 0
  | m + 1, p₀, f =>
      XYJetZeroAt m p₀ f ∧
      XYJetZeroAt m p₀ (pderiv4 2 f) ∧
      XYJetZeroAt m p₀ (pderiv4 3 f)

lemma XYJetZeroAt.of_le {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) {p₀ : Pt2} {f : Vec4 → ℝ}
    (hf : XYJetZeroAt m₂ p₀ f) : XYJetZeroAt m₁ p₀ f := by
  induction m₂ generalizing m₁ with
  | zero =>
    have hm : m₁ = 0 := Nat.eq_zero_of_le_zero h
    subst hm; exact hf
  | succ m₂ ih =>
    rcases Nat.of_le_succ h with hle | rfl
    · exact ih hle hf.1
    · exact hf

lemma XYJetZeroAt.congr_on {m : ℕ} {p₀ : Pt2} (hp₀ : p₀ ∈ stereoDisk2 4)
    {f₁ f₂ : Vec4 → ℝ} (heq : EqOn f₁ f₂ (cylH4 0 2))
    (h₁ : XYJetZeroAt m p₀ f₁) : XYJetZeroAt m p₀ f₂ := by
  induction m generalizing f₁ f₂ with
  | zero =>
    intro v hv
    rw [← heq (mkVec4_zero_mem_cylH4 hp₀ hv)]
    exact h₁ v hv
  | succ m ih =>
    have hopen := isOpen_cylH4 0 2
    have hp_eq : ∀ k : Fin 4, EqOn (pderiv4 k f₁) (pderiv4 k f₂) (cylH4 0 2) :=
      fun k w hw => pderiv4_eq_of_eventuallyEq
        (Filter.eventually_of_mem (hopen.mem_nhds hw) fun z hz => heq hz) k
    exact ⟨ih heq h₁.1, ih (hp_eq 2) h₁.2.1, ih (hp_eq 3) h₁.2.2⟩

lemma XYJetZeroAt.zero (m : ℕ) (p₀ : Pt2) : XYJetZeroAt m p₀ (fun _ => 0) := by
  induction m with
  | zero => intro _ _; rfl
  | succ m ih =>
    have hp : ∀ k : Fin 4, pderiv4 k (fun _ : Vec4 => (0 : ℝ)) = fun _ => 0 :=
      fun k => by ext z; exact pderiv4_const k 0 z
    exact ⟨ih, by rw [hp 2]; exact ih, by rw [hp 3]; exact ih⟩

lemma XYJetZeroAt.add {m : ℕ} {p₀ : Pt2} (hp₀ : p₀ ∈ stereoDisk2 4)
    {f g : Vec4 → ℝ}
    (hf_cd : ContDiffOn ℝ smoothOrder f (cylH4 0 2))
    (hg_cd : ContDiffOn ℝ smoothOrder g (cylH4 0 2))
    (hf : XYJetZeroAt m p₀ f) (hg : XYJetZeroAt m p₀ g) :
    XYJetZeroAt m p₀ (fun z => f z + g z) := by
  have hopen := isOpen_cylH4 0 2
  induction m generalizing f g with
  | zero => intro v hv; simp [hf v hv, hg v hv]
  | succ m ih =>
    have heq : ∀ k : Fin 4,
        EqOn (fun z => pderiv4 k f z + pderiv4 k g z)
          (pderiv4 k (fun z => f z + g z)) (cylH4 0 2) := fun k w hw =>
      (pderiv4_add
        ((hf_cd.contDiffAt (hopen.mem_nhds hw)).differentiableAt (by simp [smoothOrder]))
        ((hg_cd.contDiffAt (hopen.mem_nhds hw)).differentiableAt (by simp [smoothOrder])) k).symm
    exact ⟨ih hf_cd hg_cd hf.1 hg.1,
      (ih (contDiffOn_smooth_pderiv4 hopen 2 hf_cd)
        (contDiffOn_smooth_pderiv4 hopen 2 hg_cd) hf.2.1 hg.2.1).congr_on hp₀ (heq 2),
      (ih (contDiffOn_smooth_pderiv4 hopen 3 hf_cd)
        (contDiffOn_smooth_pderiv4 hopen 3 hg_cd) hf.2.2 hg.2.2).congr_on hp₀ (heq 3)⟩

lemma XYJetZeroAt.mul {m : ℕ} {p₀ : Pt2} (hp₀ : p₀ ∈ stereoDisk2 4)
    {a g : Vec4 → ℝ}
    (ha_cd : ContDiffOn ℝ smoothOrder a (cylH4 0 2))
    (hg_cd : ContDiffOn ℝ smoothOrder g (cylH4 0 2))
    (hg : XYJetZeroAt m p₀ g) :
    XYJetZeroAt m p₀ (fun z => a z * g z) := by
  have hopen := isOpen_cylH4 0 2
  induction m generalizing a g with
  | zero => intro v hv; simp [hg v hv]
  | succ m ih =>
    have hstep : ∀ k : Fin 4, XYJetZeroAt m p₀ (fun z => g z) →
        XYJetZeroAt m p₀ (pderiv4 k g) →
        XYJetZeroAt m p₀ (pderiv4 k (fun z => a z * g z)) := by
      intro k hg0 hgk
      have hda := contDiffOn_smooth_pderiv4 hopen k ha_cd
      have hdg := contDiffOn_smooth_pderiv4 hopen k hg_cd
      have hsum := (ih hda hg_cd hg0).add hp₀ (hda.mul hg_cd) (ha_cd.mul hdg) (ih ha_cd hdg hgk)
      refine hsum.congr_on hp₀ fun w hw => ?_
      exact (pderiv4_mul
        ((ha_cd.contDiffAt (hopen.mem_nhds hw)).differentiableAt (by simp [smoothOrder]))
        ((hg_cd.contDiffAt (hopen.mem_nhds hw)).differentiableAt (by simp [smoothOrder])) k).symm
    exact ⟨ih ha_cd hg_cd hg.1, hstep 2 hg.1 hg.2.1, hstep 3 hg.1 hg.2.2⟩

lemma XYJetZeroAt.const_mul {m : ℕ} {p₀ : Pt2} (hp₀ : p₀ ∈ stereoDisk2 4)
    (c : ℝ) {g : Vec4 → ℝ} (hg_cd : ContDiffOn ℝ smoothOrder g (cylH4 0 2))
    (hg : XYJetZeroAt m p₀ g) :
    XYJetZeroAt m p₀ (fun z => c * g z) :=
  XYJetZeroAt.mul hp₀ contDiffOn_const hg_cd hg

lemma XYJetZeroAt.sub {m : ℕ} {p₀ : Pt2} (hp₀ : p₀ ∈ stereoDisk2 4)
    {f g : Vec4 → ℝ}
    (hf_cd : ContDiffOn ℝ smoothOrder f (cylH4 0 2))
    (hg_cd : ContDiffOn ℝ smoothOrder g (cylH4 0 2))
    (hf : XYJetZeroAt m p₀ f) (hg : XYJetZeroAt m p₀ g) :
    XYJetZeroAt m p₀ (fun z => f z - g z) := by
  have hrew : (fun z => f z - g z) = fun z => f z + (-1 : ℝ) * g z := by ext z; ring
  rw [hrew]
  exact hf.add hp₀ hf_cd (contDiffOn_const.mul hg_cd) (hg.const_mul hp₀ (-1) hg_cd)

lemma XYJetZeroAt.pderiv4_one {m : ℕ} {p₀ : Pt2} (hp₀ : p₀ ∈ stereoDisk2 4)
    {f : Vec4 → ℝ} (hf_cd : ContDiffOn ℝ smoothOrder f (cylH4 0 2))
    (hf : XYJetZeroAt m p₀ f) :
    XYJetZeroAt m p₀ (pderiv4 1 f) := by
  have hopen := isOpen_cylH4 0 2
  induction m generalizing f with
  | zero =>
    intro v hv
    let z₀ := mkVec4 0 v p₀.1 p₀.2
    have hz₀ : z₀ ∈ cylH4 0 2 := mkVec4_zero_mem_cylH4 hp₀ hv
    have hdf : DifferentiableAt ℝ f z₀ :=
      (hf_cd.contDiffAt (hopen.mem_nhds hz₀)).differentiableAt (by simp [smoothOrder])
    have hev : (fun s : ℝ => f (z₀ + s • basisVec4 1)) =ᶠ[𝓝 (0 : ℝ)] fun _ => (0 : ℝ) := by
      have hmem : Ioo (-v) (2 - v) ∈ 𝓝 (0 : ℝ) :=
        isOpen_Ioo.mem_nhds ⟨by linarith [hv.1], by linarith [hv.2]⟩
      filter_upwards [hmem] with s hs
      have hsh : z₀ + s • basisVec4 1 = mkVec4 0 (v + s) p₀.1 p₀.2 := by
        ext i; fin_cases i <;> simp [z₀, basisVec4_apply]
      rw [hsh]
      exact hf (v + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
    exact pderiv4_eq_of_hasDerivAt hdf ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev)
  | succ m ih =>
    have hcomm : ∀ k : Fin 4,
        EqOn (pderiv4 1 (pderiv4 k f)) (pderiv4 k (pderiv4 1 f)) (cylH4 0 2) := fun k w hw =>
      pderiv4_comm 1 k ((hf_cd.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt (hopen.mem_nhds hw))
    exact ⟨ih hf_cd hf.1,
      (ih (contDiffOn_smooth_pderiv4 hopen 2 hf_cd) hf.2.1).congr_on hp₀ (hcomm 2),
      (ih (contDiffOn_smooth_pderiv4 hopen 3 hf_cd) hf.2.2).congr_on hp₀ (hcomm 3)⟩

lemma XYJetZeroAt.comp_projH4 {m : ℕ} {p₀ : Pt2} (hp₀ : p₀ ∈ stereoDisk2 4)
    {f : Vec4 → ℝ} (hf_cd : ContDiffOn ℝ smoothOrder f (cylH4 0 2))
    (hf : XYJetZeroAt m p₀ f) :
    XYJetZeroAt m p₀ (fun z => f (projH4 z)) := by
  have hopen := isOpen_cylH4 0 2
  induction m generalizing f with
  | zero =>
    intro v hv
    dsimp only
    have hp : projH4 (mkVec4 0 v p₀.1 p₀.2) = mkVec4 0 v p₀.1 p₀.2 :=
      projH4_eq_self (by simp)
    rw [hp]; exact hf v hv
  | succ m ih =>
    have hp_eq : ∀ (k : Fin 4), k ≠ 0 →
        EqOn (fun z => pderiv4 k f (projH4 z))
          (pderiv4 k (fun z => f (projH4 z))) (cylH4 0 2) := fun k hk w hw =>
      (pderiv4_comp_projH4_ne_zero
        ((hf_cd.contDiffAt (hopen.mem_nhds (projH4_mem_cylH4.mpr hw))).differentiableAt
          (by simp [smoothOrder])) hk).symm
    exact ⟨ih hf_cd hf.1,
      (ih (contDiffOn_smooth_pderiv4 hopen 2 hf_cd) hf.2.1).congr_on hp₀ (hp_eq 2 (by decide)),
      (ih (contDiffOn_smooth_pderiv4 hopen 3 hf_cd) hf.2.2).congr_on hp₀ (hp_eq 3 (by decide))⟩

lemma pderiv4_two_three_liftPt2 {g : Pt2 → ℝ} (hg : ContDiff ℝ smoothOrder g) (z : Vec4) :
    pderiv4 2 (fun w : Vec4 => g (w 2, w 3)) z = pderivX g (z 2, z 3) ∧
    pderiv4 3 (fun w : Vec4 => g (w 2, w 3)) z = pderivY g (z 2, z 3) := by
  have hdg : Differentiable ℝ g := hg.differentiable (by simp [smoothOrder])
  have hdl : Differentiable ℝ (fun w : Vec4 => g (w 2, w 3)) :=
    hdg.comp (((coordCLM4 2).differentiable).prodMk ((coordCLM4 3).differentiable))
  constructor
  · have hsh : HasDerivAt (fun s : ℝ => z 2 + s) 1 (0 : ℝ) := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (z 2)
    have h0 : z 2 + (0 : ℝ) = z 2 := add_zero _
    have h1 := HasDerivAt.comp (0 : ℝ) (h0.symm ▸ hasDerivAt_pderivX (hdg (z 2, z 3))) hsh
    have hfn : ((fun t : ℝ => g (t, z 3)) ∘ fun s : ℝ => z 2 + s) =
        fun s : ℝ => g ((z + s • basisVec4 2) 2, (z + s • basisVec4 2) 3) := by
      ext s; simp [basisVec4_apply]
    rw [hfn, mul_one, h0] at h1
    exact pderiv4_eq_of_hasDerivAt (hdl z) h1
  · have hsh : HasDerivAt (fun s : ℝ => z 3 + s) 1 (0 : ℝ) := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (z 3)
    have h0 : z 3 + (0 : ℝ) = z 3 := add_zero _
    have h1 := HasDerivAt.comp (0 : ℝ) (h0.symm ▸ hasDerivAt_pderivY (hdg (z 2, z 3))) hsh
    have hfn : ((fun t : ℝ => g (z 2, t)) ∘ fun s : ℝ => z 3 + s) =
        fun s : ℝ => g ((z + s • basisVec4 3) 2, (z + s • basisVec4 3) 3) := by
      ext s; simp [basisVec4_apply]
    rw [hfn, mul_one, h0] at h1
    exact pderiv4_eq_of_hasDerivAt (hdl z) h1

lemma xyJetZeroAt_of_dirs2_zero {p₀ : Pt2} {H : Pt2 → ℝ}
    (hH : ContDiff ℝ smoothOrder H)
    (hz : ∀ i : Fin 6, iterPDeriv (dirs2 i) H p₀ = 0) :
    XYJetZeroAt 2 p₀ (fun z : Vec4 => H (z 2, z 3)) := by
  have h0 : H p₀ = 0 := hz 0
  have hX : pderivX H p₀ = 0 := hz 1
  have hY : pderivY H p₀ = 0 := hz 2
  have hXX : pderivX (pderivX H) p₀ = 0 := hz 3
  have hXY : pderivX (pderivY H) p₀ = 0 := hz 4
  have hYX : pderivY (pderivX H) p₀ = 0 := (pderivX_pderivY_comm hH p₀).symm.trans hXY
  have hYY : pderivY (pderivY H) p₀ = 0 := hz 5
  have hd2 : pderiv4 2 (fun z : Vec4 => H (z 2, z 3)) = fun z => pderivX H (z 2, z 3) := by
    ext z; exact (pderiv4_two_three_liftPt2 hH z).1
  have hd3 : pderiv4 3 (fun z : Vec4 => H (z 2, z 3)) = fun z => pderivY H (z 2, z 3) := by
    ext z; exact (pderiv4_two_three_liftPt2 hH z).2
  have hd22 : pderiv4 2 (fun z : Vec4 => pderivX H (z 2, z 3)) =
      fun z => pderivX (pderivX H) (z 2, z 3) := by
    ext z; exact (pderiv4_two_three_liftPt2 (contDiff_smooth_pderivX hH) z).1
  have hd32 : pderiv4 3 (fun z : Vec4 => pderivX H (z 2, z 3)) =
      fun z => pderivY (pderivX H) (z 2, z 3) := by
    ext z; exact (pderiv4_two_three_liftPt2 (contDiff_smooth_pderivX hH) z).2
  have hd23 : pderiv4 2 (fun z : Vec4 => pderivY H (z 2, z 3)) =
      fun z => pderivX (pderivY H) (z 2, z 3) := by
    ext z; exact (pderiv4_two_three_liftPt2 (contDiff_smooth_pderivY hH) z).1
  have hd33 : pderiv4 3 (fun z : Vec4 => pderivY H (z 2, z 3)) =
      fun z => pderivY (pderivY H) (z 2, z 3) := by
    ext z; exact (pderiv4_two_three_liftPt2 (contDiff_smooth_pderivY hH) z).2
  refine ⟨⟨fun v _ => by simpa using h0, ?_, ?_⟩, ?_, ?_⟩
  · rw [hd2]; intro v _; simpa using hX
  · rw [hd3]; intro v _; simpa using hY
  · rw [hd2]; refine ⟨fun v _ => by simpa using hX, ?_, ?_⟩
    · rw [hd22]; intro v _; simpa using hXX
    · rw [hd32]; intro v _; simpa using hYX
  · rw [hd3]; refine ⟨fun v _ => by simpa using hY, ?_, ?_⟩
    · rw [hd23]; intro v _; simpa using hXY
    · rw [hd33]; intro v _; simpa using hYY

lemma xyJetZeroAt_of_dirs3_zero {p₀ : Pt2} {H : Pt2 → ℝ}
    (hH : ContDiff ℝ smoothOrder H)
    (hz : ∀ i : Fin 10, iterPDeriv (dirs3 i) H p₀ = 0) :
    XYJetZeroAt 3 p₀ (fun z : Vec4 => H (z 2, z 3)) := by
  have hz2 : ∀ i : Fin 6, iterPDeriv (dirs2 i) H p₀ = 0 := by
    intro i; fin_cases i
    · exact hz 0
    · exact hz 1
    · exact hz 2
    · exact hz 3
    · exact hz 4
    · exact hz 5
  have hX_sm := contDiff_smooth_pderivX hH
  have hY_sm := contDiff_smooth_pderivY hH
  have hc_H : pderivX (pderivY H) = pderivY (pderivX H) := by
    ext q; exact pderivX_pderivY_comm hH q
  have hz2_X : ∀ i : Fin 6, iterPDeriv (dirs2 i) (pderivX H) p₀ = 0 := by
    intro i
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
    · exact hz 1
    · exact hz 3
    · exact (pderivX_pderivY_comm hH p₀).symm.trans (hz 4)
    · exact hz 6
    · change pderivX (pderivY (pderivX H)) p₀ = 0
      rw [← hc_H]; exact hz 7
    · change pderivY (pderivY (pderivX H)) p₀ = 0
      rw [← hc_H, ← pderivX_pderivY_comm hY_sm p₀]; exact hz 8
  have hz2_Y : ∀ i : Fin 6, iterPDeriv (dirs2 i) (pderivY H) p₀ = 0 := by
    intro i
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
    · exact hz 2
    · exact hz 4
    · exact hz 5
    · exact hz 7
    · exact hz 8
    · exact hz 9
  have hd2 : pderiv4 2 (fun z : Vec4 => H (z 2, z 3)) = fun z => pderivX H (z 2, z 3) := by
    ext z; exact (pderiv4_two_three_liftPt2 hH z).1
  have hd3 : pderiv4 3 (fun z : Vec4 => H (z 2, z 3)) = fun z => pderivY H (z 2, z 3) := by
    ext z; exact (pderiv4_two_three_liftPt2 hH z).2
  refine ⟨xyJetZeroAt_of_dirs2_zero hH hz2, ?_, ?_⟩
  · rw [hd2]; exact xyJetZeroAt_of_dirs2_zero hX_sm hz2_X
  · rw [hd3]; exact xyJetZeroAt_of_dirs2_zero hY_sm hz2_Y

/-- Full 4D jet vanishing up to order `m` at a single spacetime point `z₀ ∈ Vec4`. -/
def Jet4ZeroAt : ℕ → Vec4 → (Vec4 → ℝ) → Prop
  | 0, z₀, f => f z₀ = 0
  | m + 1, z₀, f => Jet4ZeroAt m z₀ f ∧ ∀ μ : Fin 4, Jet4ZeroAt m z₀ (pderiv4 μ f)

lemma Jet4ZeroAt.of_le {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) {z₀ : Vec4} {f : Vec4 → ℝ}
    (hf : Jet4ZeroAt m₂ z₀ f) : Jet4ZeroAt m₁ z₀ f := by
  induction m₂ generalizing m₁ with
  | zero =>
    have hm : m₁ = 0 := Nat.eq_zero_of_le_zero h
    subst hm; exact hf
  | succ m₂ ih =>
    rcases Nat.of_le_succ h with hle | rfl
    · exact ih hle hf.1
    · exact hf

lemma Jet4ZeroAt.congr_on {U : Set Vec4} (hU : IsOpen U) {z₀ : Vec4} (hz₀ : z₀ ∈ U)
    {m : ℕ} {f₁ f₂ : Vec4 → ℝ} (heq : EqOn f₁ f₂ U)
    (h₁ : Jet4ZeroAt m z₀ f₁) : Jet4ZeroAt m z₀ f₂ := by
  induction m generalizing f₁ f₂ with
  | zero => dsimp only [Jet4ZeroAt] at h₁ ⊢; rw [← heq hz₀]; exact h₁
  | succ m ih =>
    refine ⟨ih heq h₁.1, fun μ => ih (fun w hw => ?_) (h₁.2 μ)⟩
    exact pderiv4_eq_of_eventuallyEq
      (Filter.eventually_of_mem (hU.mem_nhds hw) fun z hz => heq hz) μ

lemma Jet4ZeroAt.zero (m : ℕ) (z₀ : Vec4) : Jet4ZeroAt m z₀ (fun _ => 0) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    refine ⟨ih, fun μ => ?_⟩
    have hp : pderiv4 μ (fun _ : Vec4 => (0 : ℝ)) = fun _ => 0 := by
      ext z; exact pderiv4_const μ 0 z
    rw [hp]; exact ih

lemma Jet4ZeroAt.add {U : Set Vec4} (hU : IsOpen U) {z₀ : Vec4} (hz₀ : z₀ ∈ U)
    {m : ℕ} {f g : Vec4 → ℝ}
    (hf_cd : ContDiffOn ℝ smoothOrder f U) (hg_cd : ContDiffOn ℝ smoothOrder g U)
    (hf : Jet4ZeroAt m z₀ f) (hg : Jet4ZeroAt m z₀ g) :
    Jet4ZeroAt m z₀ (fun z => f z + g z) := by
  induction m generalizing f g with
  | zero => dsimp only [Jet4ZeroAt] at hf hg ⊢; rw [hf, hg, add_zero]
  | succ m ih =>
    refine ⟨ih hf_cd hg_cd hf.1 hg.1, fun μ => ?_⟩
    refine (ih (contDiffOn_smooth_pderiv4 hU μ hf_cd) (contDiffOn_smooth_pderiv4 hU μ hg_cd)
      (hf.2 μ) (hg.2 μ)).congr_on hU hz₀ fun w hw => ?_
    exact (pderiv4_add
      ((hf_cd.contDiffAt (hU.mem_nhds hw)).differentiableAt (by simp [smoothOrder]))
      ((hg_cd.contDiffAt (hU.mem_nhds hw)).differentiableAt (by simp [smoothOrder])) μ).symm

lemma Jet4ZeroAt.mul {U : Set Vec4} (hU : IsOpen U) {z₀ : Vec4} (hz₀ : z₀ ∈ U)
    {m : ℕ} {a g : Vec4 → ℝ}
    (ha_cd : ContDiffOn ℝ smoothOrder a U) (hg_cd : ContDiffOn ℝ smoothOrder g U)
    (hg : Jet4ZeroAt m z₀ g) :
    Jet4ZeroAt m z₀ (fun z => a z * g z) := by
  induction m generalizing a g with
  | zero => dsimp only [Jet4ZeroAt] at hg ⊢; rw [hg, mul_zero]
  | succ m ih =>
    refine ⟨ih ha_cd hg_cd hg.1, fun μ => ?_⟩
    have hda := contDiffOn_smooth_pderiv4 hU μ ha_cd
    have hdg := contDiffOn_smooth_pderiv4 hU μ hg_cd
    refine ((ih hda hg_cd hg.1).add hU hz₀ (hda.mul hg_cd) (ha_cd.mul hdg)
      (ih ha_cd hdg (hg.2 μ))).congr_on hU hz₀ fun w hw => ?_
    exact (pderiv4_mul
      ((ha_cd.contDiffAt (hU.mem_nhds hw)).differentiableAt (by simp [smoothOrder]))
      ((hg_cd.contDiffAt (hU.mem_nhds hw)).differentiableAt (by simp [smoothOrder])) μ).symm

lemma Jet4ZeroAt.const_mul {U : Set Vec4} (hU : IsOpen U) {z₀ : Vec4} (hz₀ : z₀ ∈ U)
    {m : ℕ} (c : ℝ) {g : Vec4 → ℝ} (hg_cd : ContDiffOn ℝ smoothOrder g U)
    (hg : Jet4ZeroAt m z₀ g) :
    Jet4ZeroAt m z₀ (fun z => c * g z) :=
  Jet4ZeroAt.mul hU hz₀ contDiffOn_const hg_cd hg

lemma Jet4ZeroAt.neg {U : Set Vec4} (hU : IsOpen U) {z₀ : Vec4} (hz₀ : z₀ ∈ U)
    {m : ℕ} {g : Vec4 → ℝ} (hg_cd : ContDiffOn ℝ smoothOrder g U)
    (hg : Jet4ZeroAt m z₀ g) :
    Jet4ZeroAt m z₀ (fun z => -g z) := by
  have hrew : (fun z => -g z) = fun z => (-1 : ℝ) * g z := by ext z; ring
  rw [hrew]; exact hg.const_mul hU hz₀ (-1) hg_cd

lemma Jet4ZeroAt.sub {U : Set Vec4} (hU : IsOpen U) {z₀ : Vec4} (hz₀ : z₀ ∈ U)
    {m : ℕ} {f g : Vec4 → ℝ}
    (hf_cd : ContDiffOn ℝ smoothOrder f U) (hg_cd : ContDiffOn ℝ smoothOrder g U)
    (hf : Jet4ZeroAt m z₀ f) (hg : Jet4ZeroAt m z₀ g) :
    Jet4ZeroAt m z₀ (fun z => f z - g z) := by
  have hrew : (fun z => f z - g z) = fun z => f z + -g z := by ext z; ring
  rw [hrew]; exact hf.add hU hz₀ hf_cd hg_cd.neg (hg.neg hU hz₀ hg_cd)

lemma Jet4ZeroAt.finset_sum {ι : Type*} {U : Set Vec4} (hU : IsOpen U)
    {z₀ : Vec4} (hz₀ : z₀ ∈ U) {m : ℕ} (S : Finset ι) {F : ι → Vec4 → ℝ}
    (hcd : ∀ i ∈ S, ContDiffOn ℝ smoothOrder (F i) U)
    (hz : ∀ i ∈ S, Jet4ZeroAt m z₀ (F i)) :
    Jet4ZeroAt m z₀ (fun z => ∑ i ∈ S, F i z) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using Jet4ZeroAt.zero m z₀
  | @insert a S ha ih =>
    have hrew : (fun z => ∑ i ∈ insert a S, F i z) =
        fun z => F a z + ∑ i ∈ S, F i z := by
      ext z; exact Finset.sum_insert ha
    rw [hrew]
    exact (hz a (Finset.mem_insert_self a S)).add hU hz₀
      (hcd a (Finset.mem_insert_self a S))
      (ContDiffOn.sum fun i hi => hcd i (Finset.mem_insert_of_mem hi))
      (ih (fun i hi => hcd i (Finset.mem_insert_of_mem hi))
          (fun i hi => hz i (Finset.mem_insert_of_mem hi)))

lemma Jet4ZeroAt.linRicci4 {U : Set Vec4} (hU : IsOpen U) {z₀ : Vec4} (hz₀ : z₀ ∈ U)
    {g₀ g₁ : Sym2Field4}
    (hg₀ : ∀ a d : Fin 4, ContDiffOn ℝ smoothOrder (fun z => g₀ z a d) U)
    (hdet₀ : ∀ z ∈ U, (g₀ z).det ≠ 0)
    (hg₁ : ∀ a d : Fin 4, ContDiffOn ℝ smoothOrder (fun z => g₁ z a d) U)
    {m : ℕ} (hjet : ∀ a d : Fin 4, Jet4ZeroAt (m + 2) z₀ (fun z => g₁ z a d))
    (μ ν : Fin 4) :
    Jet4ZeroAt m z₀ (fun z => linRicci4 g₀ g₁ z μ ν) := by
  have hdet_cd : ∀ M : Vec4 → Matrix (Fin 4) (Fin 4) ℝ,
      (∀ i j : Fin 4, ContDiffOn ℝ smoothOrder (fun w => M w i j) U) →
      ContDiffOn ℝ smoothOrder (fun w => (M w).det) U := by
    intro M hM
    have hfn : (fun w => (M w).det) =
        fun w => ∑ σ : Equiv.Perm (Fin 4),
          (Equiv.Perm.sign σ : ℝ) * (M w (σ 0) 0 * M w (σ 1) 1 * M w (σ 2) 2 * M w (σ 3) 3) := by
      ext w; rw [Matrix.det_apply']
      refine Finset.sum_congr rfl fun σ _ => ?_
      simp [Fin.prod_univ_four, Int.cast_smul_eq_zsmul, zsmul_eq_mul]
    rw [hfn]
    exact ContDiffOn.sum fun σ _ =>
      contDiffOn_const.mul ((((hM (σ 0) 0).mul (hM (σ 1) 1)).mul (hM (σ 2) 2)).mul (hM (σ 3) 3))
  have hinv₀ : ∀ i j : Fin 4, ContDiffOn ℝ smoothOrder (fun w => (g₀ w)⁻¹ i j) U := by
    intro i j
    have heq : (fun w => (g₀ w)⁻¹ i j) =
        fun w => ((g₀ w).det)⁻¹ * ((g₀ w).updateRow j (Pi.single i 1)).det := by
      ext w; simp [Matrix.inv_def, Matrix.adjugate_apply]
    rw [heq]
    refine ((hdet_cd g₀ hg₀).inv hdet₀).mul (hdet_cd _ fun r s => ?_)
    by_cases hr : r = j
    · subst hr; simp only [Matrix.updateRow_self]; exact contDiffOn_const
    · simp only [Matrix.updateRow_ne hr]; exact hg₀ r s
  have hB₀_cd : ∀ ρ r s : Fin 4, ContDiffOn ℝ smoothOrder (fun w => christoffelB4 g₀ w ρ r s) U :=
    fun ρ r s =>
      ((contDiffOn_smooth_pderiv4 hU r (hg₀ s ρ)).add
        (contDiffOn_smooth_pderiv4 hU s (hg₀ r ρ))).sub
        (contDiffOn_smooth_pderiv4 hU ρ (hg₀ r s))
  have hGam₀_cd : ∀ σ r s : Fin 4, ContDiffOn ℝ smoothOrder (fun w => christoffel4 g₀ w σ r s) U :=
    fun σ r s =>
      contDiffOn_const.mul (ContDiffOn.sum fun ρ _ => (hinv₀ σ ρ).mul (hB₀_cd ρ r s))
  have hB₁_cd : ∀ ρ r s : Fin 4, ContDiffOn ℝ smoothOrder (fun w => christoffelB4 g₁ w ρ r s) U :=
    fun ρ r s =>
      ((contDiffOn_smooth_pderiv4 hU r (hg₁ s ρ)).add
        (contDiffOn_smooth_pderiv4 hU s (hg₁ r ρ))).sub
        (contDiffOn_smooth_pderiv4 hU ρ (hg₁ r s))
  have hB₁_jet : ∀ ρ r s : Fin 4, Jet4ZeroAt (m + 1) z₀ (fun w => christoffelB4 g₁ w ρ r s) :=
    fun ρ r s =>
      (((hjet s ρ).2 r).add hU hz₀
        (contDiffOn_smooth_pderiv4 hU r (hg₁ s ρ))
        (contDiffOn_smooth_pderiv4 hU s (hg₁ r ρ))
        ((hjet r ρ).2 s)).sub hU hz₀
        ((contDiffOn_smooth_pderiv4 hU r (hg₁ s ρ)).add (contDiffOn_smooth_pderiv4 hU s (hg₁ r ρ)))
        (contDiffOn_smooth_pderiv4 hU ρ (hg₁ r s))
        ((hjet r s).2 ρ)
  have hlinInv_cd : ∀ σ ρ : Fin 4, ContDiffOn ℝ smoothOrder (fun w => linInv4 g₀ g₁ w σ ρ) U := by
    intro σ ρ
    have hexp : (fun w => linInv4 g₀ g₁ w σ ρ) =
        fun w => -∑ k : Fin 4, ∑ i : Fin 4, ((g₀ w)⁻¹ σ i * (g₀ w)⁻¹ k ρ) * g₁ w i k := by
      ext w; simp [linInv4, Matrix.mul_apply, Finset.sum_mul]; congr 1
      ext k; exact Finset.sum_congr rfl fun i _ => by ring
    rw [hexp]
    exact (ContDiffOn.sum fun k _ => ContDiffOn.sum fun i _ =>
      ((hinv₀ σ i).mul (hinv₀ k ρ)).mul (hg₁ i k)).neg
  have hlinInv_jet : ∀ σ ρ : Fin 4, Jet4ZeroAt (m + 1) z₀ (fun w => linInv4 g₀ g₁ w σ ρ) := by
    intro σ ρ
    have hexp : (fun w => linInv4 g₀ g₁ w σ ρ) =
        fun w => -∑ k : Fin 4, ∑ i : Fin 4, ((g₀ w)⁻¹ σ i * (g₀ w)⁻¹ k ρ) * g₁ w i k := by
      ext w; simp [linInv4, Matrix.mul_apply, Finset.sum_mul]; congr 1
      ext k; exact Finset.sum_congr rfl fun i _ => by ring
    rw [hexp]
    exact (Jet4ZeroAt.finset_sum hU hz₀ Finset.univ
      (fun k _ => ContDiffOn.sum fun i _ => ((hinv₀ σ i).mul (hinv₀ k ρ)).mul (hg₁ i k))
      fun k _ => Jet4ZeroAt.finset_sum hU hz₀ Finset.univ
        (fun i _ => ((hinv₀ σ i).mul (hinv₀ k ρ)).mul (hg₁ i k))
        fun i _ => Jet4ZeroAt.mul hU hz₀ ((hinv₀ σ i).mul (hinv₀ k ρ)) (hg₁ i k)
          ((hjet i k).of_le (by omega))).neg hU hz₀
      (ContDiffOn.sum fun k _ => ContDiffOn.sum fun i _ =>
        ((hinv₀ σ i).mul (hinv₀ k ρ)).mul (hg₁ i k))
  have hlinGam_cd : ∀ σ r s : Fin 4,
      ContDiffOn ℝ smoothOrder (fun w => linChristoffel4 g₀ g₁ w σ r s) U :=
    fun σ r s =>
      contDiffOn_const.mul (ContDiffOn.sum fun ρ _ =>
        ((hinv₀ σ ρ).mul (hB₁_cd ρ r s)).add ((hlinInv_cd σ ρ).mul (hB₀_cd ρ r s)))
  have hlinGam_jet : ∀ σ r s : Fin 4,
      Jet4ZeroAt (m + 1) z₀ (fun w => linChristoffel4 g₀ g₁ w σ r s) := by
    intro σ r s
    unfold linChristoffel4
    exact (Jet4ZeroAt.finset_sum hU hz₀ Finset.univ
      (fun ρ _ => ((hinv₀ σ ρ).mul (hB₁_cd ρ r s)).add ((hlinInv_cd σ ρ).mul (hB₀_cd ρ r s)))
      fun ρ _ =>
        (Jet4ZeroAt.mul hU hz₀ (hinv₀ σ ρ) (hB₁_cd ρ r s) (hB₁_jet ρ r s)).add hU hz₀
          ((hinv₀ σ ρ).mul (hB₁_cd ρ r s)) ((hlinInv_cd σ ρ).mul (hB₀_cd ρ r s))
          (by
            have hc : (fun w => linInv4 g₀ g₁ w σ ρ * christoffelB4 g₀ w ρ r s) =
                fun w => christoffelB4 g₀ w ρ r s * linInv4 g₀ g₁ w σ ρ := by ext w; ring
            rw [hc]
            exact Jet4ZeroAt.mul hU hz₀ (hB₀_cd ρ r s) (hlinInv_cd σ ρ)
              (hlinInv_jet σ ρ))).const_mul hU hz₀ (1 / 2 : ℝ)
      (ContDiffOn.sum fun ρ _ =>
        ((hinv₀ σ ρ).mul (hB₁_cd ρ r s)).add ((hlinInv_cd σ ρ).mul (hB₀_cd ρ r s)))
  unfold TruthMines.SubextremalKerrHorizonGluing.linRicci4 linRiemann4
  refine Jet4ZeroAt.finset_sum hU hz₀ Finset.univ (fun σ _ =>
    ((contDiffOn_smooth_pderiv4 hU σ (hlinGam_cd σ ν μ)).sub
      (contDiffOn_smooth_pderiv4 hU ν (hlinGam_cd σ σ μ))).add
      (ContDiffOn.sum fun lam _ =>
        ((((hlinGam_cd σ σ lam).mul (hGam₀_cd lam ν μ)).add
          ((hGam₀_cd σ σ lam).mul (hlinGam_cd lam ν μ))).sub
          ((hlinGam_cd σ ν lam).mul (hGam₀_cd lam σ μ))).sub
          ((hGam₀_cd σ ν lam).mul (hlinGam_cd lam σ μ)))) fun σ _ => ?_
  have hd_part := ((hlinGam_jet σ ν μ).2 σ).sub hU hz₀
    (contDiffOn_smooth_pderiv4 hU σ (hlinGam_cd σ ν μ))
    (contDiffOn_smooth_pderiv4 hU ν (hlinGam_cd σ σ μ))
    ((hlinGam_jet σ σ μ).2 ν)
  refine hd_part.add hU hz₀
    ((contDiffOn_smooth_pderiv4 hU σ (hlinGam_cd σ ν μ)).sub
      (contDiffOn_smooth_pderiv4 hU ν (hlinGam_cd σ σ μ)))
    (ContDiffOn.sum fun lam _ =>
      ((((hlinGam_cd σ σ lam).mul (hGam₀_cd lam ν μ)).add
        ((hGam₀_cd σ σ lam).mul (hlinGam_cd lam ν μ))).sub
        ((hlinGam_cd σ ν lam).mul (hGam₀_cd lam σ μ))).sub
        ((hGam₀_cd σ ν lam).mul (hlinGam_cd lam σ μ)))
    (Jet4ZeroAt.finset_sum hU hz₀ Finset.univ
      (fun lam _ =>
        ((((hlinGam_cd σ σ lam).mul (hGam₀_cd lam ν μ)).add
          ((hGam₀_cd σ σ lam).mul (hlinGam_cd lam ν μ))).sub
          ((hlinGam_cd σ ν lam).mul (hGam₀_cd lam σ μ))).sub
          ((hGam₀_cd σ ν lam).mul (hlinGam_cd lam σ μ))) fun lam _ => ?_)
  have mul_r : ∀ {A B : Vec4 → ℝ}, ContDiffOn ℝ smoothOrder A U → ContDiffOn ℝ smoothOrder B U →
      Jet4ZeroAt m z₀ A → Jet4ZeroAt m z₀ (fun w => A w * B w) := fun {A B} hA hB hAz => by
    have hc : (fun w => A w * B w) = fun w => B w * A w := by ext w; ring
    rw [hc]; exact Jet4ZeroAt.mul hU hz₀ hB hA hAz
  have j1 := mul_r (hlinGam_cd σ σ lam) (hGam₀_cd lam ν μ) ((hlinGam_jet σ σ lam).of_le (Nat.le_succ m))
  have j2 := Jet4ZeroAt.mul hU hz₀ (hGam₀_cd σ σ lam) (hlinGam_cd lam ν μ)
    ((hlinGam_jet lam ν μ).of_le (Nat.le_succ m))
  have j3 := mul_r (hlinGam_cd σ ν lam) (hGam₀_cd lam σ μ) ((hlinGam_jet σ ν lam).of_le (Nat.le_succ m))
  have j4 := Jet4ZeroAt.mul hU hz₀ (hGam₀_cd σ ν lam) (hlinGam_cd lam σ μ)
    ((hlinGam_jet lam σ μ).of_le (Nat.le_succ m))
  exact ((j1.add hU hz₀ ((hlinGam_cd σ σ lam).mul (hGam₀_cd lam ν μ))
    ((hGam₀_cd σ σ lam).mul (hlinGam_cd lam ν μ)) j2).sub hU hz₀
    (((hlinGam_cd σ σ lam).mul (hGam₀_cd lam ν μ)).add ((hGam₀_cd σ σ lam).mul (hlinGam_cd lam ν μ)))
    ((hlinGam_cd σ ν lam).mul (hGam₀_cd lam σ μ)) j3).sub hU hz₀
    ((((hlinGam_cd σ σ lam).mul (hGam₀_cd lam ν μ)).add
      ((hGam₀_cd σ σ lam).mul (hlinGam_cd lam ν μ))).sub
      ((hlinGam_cd σ ν lam).mul (hGam₀_cd lam σ μ)))
    ((hGam₀_cd σ ν lam).mul (hlinGam_cd lam σ μ)) j4

lemma Jet4ZeroAt.of_xyJetZeroAt_projH4 {m : ℕ} {p₀ : Pt2} (hp₀ : p₀ ∈ stereoDisk2 4)
    {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 2)
    {f : Vec4 → ℝ} (hf_cd : ContDiffOn ℝ smoothOrder f (cylH4 0 2))
    (hf : XYJetZeroAt m p₀ f) :
    Jet4ZeroAt m (mkVec4 0 v p₀.1 p₀.2) (fun z => f (projH4 z)) := by
  have hopen := isOpen_cylH4 0 2
  let z₀ := mkVec4 0 v p₀.1 p₀.2
  have hz₀ : z₀ ∈ cylH4 0 2 := mkVec4_zero_mem_cylH4 hp₀ hv
  induction m generalizing f with
  | zero =>
    change f (projH4 z₀) = 0
    rw [projH4_eq_self (by simp [z₀])]; exact hf v hv
  | succ m ih =>
    refine ⟨ih hf_cd hf.1, fun μ => ?_⟩
    fin_cases μ <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
    · have hp0 : pderiv4 0 (fun z => f (projH4 z)) = fun _ => 0 := by
        ext z; exact pderiv4_comp_projH4_zero f z
      rw [hp0]; exact Jet4ZeroAt.zero m z₀
    · refine (ih (contDiffOn_smooth_pderiv4 hopen 1 hf_cd)
        ((hf.of_le (Nat.le_succ m)).pderiv4_one hp₀ hf_cd)).congr_on hopen hz₀ fun w hw => ?_
      exact (pderiv4_comp_projH4_ne_zero
        ((hf_cd.contDiffAt (hopen.mem_nhds (projH4_mem_cylH4.mpr hw))).differentiableAt
          (by simp [smoothOrder])) (by decide)).symm
    · refine (ih (contDiffOn_smooth_pderiv4 hopen 2 hf_cd) hf.2.1).congr_on hopen hz₀ fun w hw => ?_
      exact (pderiv4_comp_projH4_ne_zero
        ((hf_cd.contDiffAt (hopen.mem_nhds (projH4_mem_cylH4.mpr hw))).differentiableAt
          (by simp [smoothOrder])) (by decide)).symm
    · refine (ih (contDiffOn_smooth_pderiv4 hopen 3 hf_cd) hf.2.2).congr_on hopen hz₀ fun w hw => ?_
      exact (pderiv4_comp_projH4_ne_zero
        ((hf_cd.contDiffAt (hopen.mem_nhds (projH4_mem_cylH4.mpr hw))).differentiableAt
          (by simp [smoothOrder])) (by decide)).symm

lemma xyJetZeroAt_one_of_forall_jet4ZeroAt_one {p₀ : Pt2} {F : Vec4 → ℝ}
    (h : ∀ v ∈ Ioo (0 : ℝ) 2, Jet4ZeroAt 1 (mkVec4 0 v p₀.1 p₀.2) F) :
    XYJetZeroAt 1 p₀ F :=
  ⟨fun v hv => (h v hv).1, fun v hv => (h v hv).2 2, fun v hv => (h v hv).2 3⟩

lemma Jet4ZeroAt.coord0_mul {U : Set Vec4} (hU : IsOpen U) {z₀ : Vec4} (hz₀ : z₀ ∈ U)
    (hz0_u : z₀ 0 = 0) {m : ℕ} {F : Vec4 → ℝ}
    (hF_cd : ContDiffOn ℝ smoothOrder F U) (hF : Jet4ZeroAt m z₀ F) :
    Jet4ZeroAt (m + 1) z₀ (fun z => z 0 * F z) := by
  have hd_u : ∀ w : Vec4, DifferentiableAt ℝ (fun z : Vec4 => z 0) w :=
    (coordCLM4 0).differentiable
  induction m generalizing F with
  | zero =>
    have hFz₀ : F z₀ = 0 := hF
    refine ⟨by change z₀ 0 * F z₀ = 0; rw [hz0_u, zero_mul], fun μ => ?_⟩
    change pderiv4 μ (fun z => z 0 * F z) z₀ = 0
    rw [pderiv4_mul (hd_u z₀)
      ((hF_cd.contDiffAt (hU.mem_nhds hz₀)).differentiableAt (by simp [smoothOrder])) μ,
      hFz₀, hz0_u, mul_zero, zero_mul, add_zero]
  | succ m ih =>
    refine ⟨ih hF_cd hF.1, fun μ => ?_⟩
    have hdF := contDiffOn_smooth_pderiv4 hU μ hF_cd
    have hu : ContDiffOn ℝ smoothOrder (fun z : Vec4 => z 0) U := (coordCLM4 0).contDiff.contDiffOn
    have hterm1 : Jet4ZeroAt (m + 1) z₀ (fun z => (if μ = 0 then (1 : ℝ) else 0) * F z) :=
      hF.const_mul hU hz₀ _ hF_cd
    have hterm2 : Jet4ZeroAt (m + 1) z₀ (fun z => z 0 * pderiv4 μ F z) :=
      ih hdF (hF.2 μ)
    refine (hterm1.add hU hz₀ (contDiffOn_const.mul hF_cd) (hu.mul hdF) hterm2).congr_on
      hU hz₀ fun w hw => ?_
    rw [pderiv4_mul (hd_u w)
      ((hF_cd.contDiffAt (hU.mem_nhds hw)).differentiableAt (by simp [smoothOrder])) μ]
    have hpc : pderiv4 μ (fun z : Vec4 => z 0) w = if μ = 0 then 1 else 0 := by
      have h := pderiv4_coord μ 0 w
      fin_cases μ <;> simpa using h
    rw [hpc]

lemma Jet4ZeroAt.comp_projH4_one {U : Set Vec4} (hU : IsOpen U)
    {z₀ : Vec4} (hz₀ : z₀ ∈ U) (hz0_u : z₀ 0 = 0)
    {F : Vec4 → ℝ} (hF_cd : ContDiffOn ℝ smoothOrder F U)
    (hF : Jet4ZeroAt 1 z₀ F) :
    Jet4ZeroAt 1 z₀ (fun z => F (projH4 z)) := by
  have hpz₀ : projH4 z₀ = z₀ := projH4_eq_self hz0_u
  refine ⟨by change F (projH4 z₀) = 0; rw [hpz₀]; exact hF.1, fun μ => ?_⟩
  change pderiv4 μ (fun z => F (projH4 z)) z₀ = 0
  by_cases hμ : μ = 0
  · subst hμ; exact pderiv4_comp_projH4_zero F z₀
  · rw [pderiv4_comp_projH4_ne_zero
      ((hF_cd.contDiffAt (hU.mem_nhds (by rw [hpz₀]; exact hz₀))).differentiableAt
        (by simp [smoothOrder])) hμ, hpz₀]
    exact hF.2 μ

lemma Jet4ZeroAt.of_xyJetZeroAt_one_and_slice_zero
    {p₀ : Pt2} (hp₀ : p₀ ∈ stereoDisk2 4)
    {f : Vec4 → ℝ} (hf_cd : ContDiffOn ℝ smoothOrder f (cylH4 0 2))
    (hxy : XYJetZeroAt 1 p₀ f)
    (hslice : ∀ q ∈ stereoDisk2 4, f (slicePt4 q) = 0) :
    Jet4ZeroAt 2 (slicePt4 p₀) (fun z => f (projH4 z)) := by
  have hopen := isOpen_cylH4 0 2
  have hopen_d4 : IsOpen (stereoDisk2 4) := isOpen_lt differentiable_normSq2.continuous continuous_const
  let z₀ := slicePt4 p₀
  have hz₀_eq : z₀ = mkVec4 0 1 p₀.1 p₀.2 := rfl
  have hv1 : (1 : ℝ) ∈ Ioo (0 : ℝ) 2 := by norm_num
  have hz₀ : z₀ ∈ cylH4 0 2 := (slicePt4_mem_cylH4_of_disk4 hp₀).1
  let g : Vec4 → ℝ := fun z => f (projH4 z)
  have hg_cd : ContDiffOn ℝ smoothOrder g (cylH4 0 2) :=
    hf_cd.comp contDiff_projH4.contDiffOn fun _ hw => projH4_mem_cylH4.mpr hw
  have hg_j1 : Jet4ZeroAt 1 z₀ g := by
    rw [hz₀_eq]; exact Jet4ZeroAt.of_xyJetZeroAt_projH4 hp₀ hv1 hf_cd hxy
  have hd1_j1 : Jet4ZeroAt 1 z₀ (pderiv4 1 g) := by
    have hd1_eq : EqOn (fun z => pderiv4 1 f (projH4 z)) (pderiv4 1 g) (cylH4 0 2) :=
      fun w hw => (pderiv4_comp_projH4_ne_zero
        ((hf_cd.contDiffAt (hopen.mem_nhds (projH4_mem_cylH4.mpr hw))).differentiableAt
          (by simp [smoothOrder])) (by decide)).symm
    have h1 : Jet4ZeroAt 1 z₀ (fun z => pderiv4 1 f (projH4 z)) := by
      rw [hz₀_eq]
      exact Jet4ZeroAt.of_xyJetZeroAt_projH4 hp₀ hv1
        (contDiffOn_smooth_pderiv4 hopen 1 hf_cd) (hxy.pderiv4_one hp₀ hf_cd)
    exact h1.congr_on hopen hz₀ hd1_eq
  have hline_zero : ∀ {h : Vec4 → ℝ}, ContDiffOn ℝ smoothOrder h (cylH4 0 2) →
      (∀ q ∈ stereoDisk2 4, h (slicePt4 q) = 0) →
      ∀ q ∈ stereoDisk2 4, pderiv4 2 h (slicePt4 q) = 0 ∧ pderiv4 3 h (slicePt4 q) = 0 := by
    intro h hh_cd hh_z q hq
    have hdh : DifferentiableAt ℝ h (slicePt4 q) :=
      (hh_cd.contDiffAt (hopen.mem_nhds (slicePt4_mem_cylH4_of_disk4 hq).1)).differentiableAt
        (by simp [smoothOrder])
    constructor
    · have hev : (fun s : ℝ => h (slicePt4 q + s • basisVec4 2)) =ᶠ[𝓝 (0 : ℝ)] fun _ => 0 := by
        have hcont : ContinuousAt (fun s : ℝ => (q.1 + s, q.2)) 0 :=
          ((continuous_const.add continuous_id).prodMk continuous_const).continuousAt
        filter_upwards [hcont.preimage_mem_nhds (hopen_d4.mem_nhds (by simpa using hq))] with s hs
        have hsh : slicePt4 q + s • basisVec4 2 = slicePt4 (q.1 + s, q.2) := by
          ext i; fin_cases i <;> simp [slicePt4, basisVec4_apply]
        rw [hsh]; exact hh_z _ hs
      exact pderiv4_eq_of_hasDerivAt hdh ((hasDerivAt_const 0 0).congr_of_eventuallyEq hev)
    · have hev : (fun s : ℝ => h (slicePt4 q + s • basisVec4 3)) =ᶠ[𝓝 (0 : ℝ)] fun _ => 0 := by
        have hcont : ContinuousAt (fun s : ℝ => (q.1, q.2 + s)) 0 :=
          (continuous_const.prodMk (continuous_const.add continuous_id)).continuousAt
        filter_upwards [hcont.preimage_mem_nhds (hopen_d4.mem_nhds (by simpa using hq))] with s hs
        have hsh : slicePt4 q + s • basisVec4 3 = slicePt4 (q.1, q.2 + s) := by
          ext i; fin_cases i <;> simp [slicePt4, basisVec4_apply]
        rw [hsh]; exact hh_z _ hs
      exact pderiv4_eq_of_hasDerivAt hdh ((hasDerivAt_const 0 0).congr_of_eventuallyEq hev)
  have hg_slice : ∀ q ∈ stereoDisk2 4, g (slicePt4 q) = 0 := fun q hq => by
    dsimp [g]; rw [projH4_slicePt4]; exact hslice q hq
  have hp1_slice := hline_zero hg_cd hg_slice
  have hp22 := hline_zero (contDiffOn_smooth_pderiv4 hopen 2 hg_cd)
    (fun q hq => (hp1_slice q hq).1) p₀ hp₀
  have hp33 := hline_zero (contDiffOn_smooth_pderiv4 hopen 3 hg_cd)
    (fun q hq => (hp1_slice q hq).2) p₀ hp₀
  have hcomm_z₀ : ∀ μ ν : Fin 4, pderiv4 μ (pderiv4 ν g) z₀ = pderiv4 ν (pderiv4 μ g) z₀ :=
    fun μ ν => pderiv4_comm μ ν
      ((hg_cd.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt (hopen.mem_nhds hz₀))
  have hp0_zero : pderiv4 0 g = fun _ => 0 := by ext w; exact pderiv4_comp_projH4_zero f w
  refine ⟨hg_j1, fun ν => ⟨hg_j1.2 ν, fun μ => ?_⟩⟩
  change pderiv4 μ (pderiv4 ν g) z₀ = 0
  fin_cases ν <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
  · rw [hp0_zero, pderiv4_const]
  · exact hd1_j1.2 μ
  · fin_cases μ <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
    · rw [hcomm_z₀ 0 2, hp0_zero, pderiv4_const]
    · rw [hcomm_z₀ 1 2]; exact hd1_j1.2 2
    · exact hp22.1
    · exact hp22.2
  · fin_cases μ <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
    · rw [hcomm_z₀ 0 3, hp0_zero, pderiv4_const]
    · rw [hcomm_z₀ 1 3]; exact hd1_j1.2 3
    · exact hp33.1
    · exact hp33.2

/-- Master `Jet4ZeroAt` lifting lemma for `linJetMetric4 J₀ δJ`: if `(Ω₀, g)` vanish to order `m + 1`,
`(b1, k, w1)` vanish to order `m`, `(b2)` vanish to order `m - 1`, and `(h, w2, b3, tau3) = 0`, then
every component of `linJetMetric4 J₀ δJ` vanishes to order `m + 1` at `z₀ ∈ cylH4 0 2` (`z₀ 0 = 0`). -/
lemma jet4ZeroAt_linJetMetric4_of_fields
    {J₀ δJ : DoubleNullJetData4} (hJ₀ : JetSmoothOn4 J₀) (hδJ : JetSmoothOn4 δJ)
    (hh_zero : δJ.h22 = (fun _ => 0) ∧ δJ.h23 = (fun _ => 0) ∧ δJ.h33 = (fun _ => 0) ∧
      δJ.w2 = (fun _ => 0) ∧ δJ.b32 = (fun _ => 0) ∧ δJ.b33 = (fun _ => 0) ∧ δJ.tau3 = (fun _ => 0))
    {z₀ : Vec4} (hz₀ : z₀ ∈ cylH4 0 2) (hz0_u : z₀ 0 = 0)
    {m : ℕ} (hm : 1 ≤ m)
    (h_st0 : Jet4ZeroAt (m + 1) z₀ (fun z => δJ.Ω₀ (projH4 z)) ∧
             Jet4ZeroAt (m + 1) z₀ (fun z => δJ.g22 (projH4 z)) ∧
             Jet4ZeroAt (m + 1) z₀ (fun z => δJ.g23 (projH4 z)) ∧
             Jet4ZeroAt (m + 1) z₀ (fun z => δJ.g33 (projH4 z)))
    (h_st13 : Jet4ZeroAt m z₀ (fun z => δJ.b12 (projH4 z)) ∧
              Jet4ZeroAt m z₀ (fun z => δJ.b13 (projH4 z)) ∧
              Jet4ZeroAt m z₀ (fun z => δJ.k22 (projH4 z)) ∧
              Jet4ZeroAt m z₀ (fun z => δJ.k23 (projH4 z)) ∧
              Jet4ZeroAt m z₀ (fun z => δJ.k33 (projH4 z)) ∧
              Jet4ZeroAt m z₀ (fun z => δJ.w1 (projH4 z)))
    (h_b2 : Jet4ZeroAt (m - 1) z₀ (fun z => δJ.b22 (projH4 z)) ∧
            Jet4ZeroAt (m - 1) z₀ (fun z => δJ.b23 (projH4 z)))
    (a d : Fin 4) :
    Jet4ZeroAt (m + 1) z₀ (fun z => linJetMetric4 J₀ δJ z a d) := by
  have hopen := isOpen_cylH4 0 2
  obtain ⟨hJ_Ω, hJ_22, hJ_23, hJ_33, hJ_b12, hJ_b13, hJ_k22, hJ_k23, hJ_k33, hJ_w1,
    hJ_b22, hJ_b23, hJ_h22, hJ_h23, hJ_h33, hJ_w2, hJ_b32, hJ_b33, hJ_tau3⟩ :=
    contDiffOn_cylH4_of_jetSmoothOn4 hJ₀
  obtain ⟨hδ_Ω, hδ_22, hδ_23, hδ_33, hδ_b12, hδ_b13, hδ_k22, hδ_k23, hδ_k33, hδ_w1,
    hδ_b22, hδ_b23, _⟩ := contDiffOn_cylH4_of_jetSmoothOn4 hδJ
  have hp : ∀ {f : Vec4 → ℝ}, ContDiffOn ℝ smoothOrder f (cylH4 0 2) →
      ContDiffOn ℝ smoothOrder (fun z => f (projH4 z)) (cylH4 0 2) :=
    fun hf => hf.comp contDiff_projH4.contDiffOn fun _ hw => projH4_mem_cylH4.mpr hw
  have hu : ContDiffOn ℝ smoothOrder (fun z : Vec4 => z 0) (cylH4 0 2) :=
    (coordCLM4 0).contDiff.contDiffOn
  have hm_sub : m - 1 + 1 = m := Nat.sub_add_cancel hm
  have u2_lift : ∀ {F : Vec4 → ℝ}, ContDiffOn ℝ smoothOrder F (cylH4 0 2) →
      Jet4ZeroAt (m - 1) z₀ F →
      Jet4ZeroAt (m + 1) z₀ (fun z => (1 / 2 : ℝ) * (z 0) ^ 2 * F z) := by
    intro F hF hFz
    have h1 : Jet4ZeroAt m z₀ (fun z => z 0 * F z) :=
      hm_sub ▸ hFz.coord0_mul hopen hz₀ hz0_u hF
    have h2 : Jet4ZeroAt (m + 1) z₀ (fun z => z 0 * (z 0 * F z)) :=
      h1.coord0_mul hopen hz₀ hz0_u (hu.mul hF)
    have hrew : (fun z => (1 / 2 : ℝ) * (z 0) ^ 2 * F z) =
        fun z => (1 / 2 : ℝ) * (z 0 * (z 0 * F z)) := by ext z; ring
    rw [hrew]; exact h2.const_mul hopen hz₀ (1 / 2 : ℝ) (hu.mul (hu.mul hF))
  obtain ⟨eh22, eh23, eh33, ew2, eb32, eb33, etau3⟩ := hh_zero
  have hew : ContDiffOn ℝ smoothOrder
      (fun z => Real.exp (z 0 * J₀.w1 (projH4 z) + (1 / 2 : ℝ) * (z 0) ^ 2 * J₀.w2 (projH4 z)))
      (cylH4 0 2) :=
    Real.contDiff_exp.comp_contDiffOn
      ((hu.mul (hp hJ_w1)).add ((contDiffOn_const.mul (hu.pow 2)).mul (hp hJ_w2)))
  have hΩ_cd := (hp hJ_Ω).mul hew
  have hb2_cd : ContDiffOn ℝ smoothOrder (jetBeta2 J₀) (cylH4 0 2) :=
    ((hu.mul (hp hJ_b12)).add ((contDiffOn_const.mul (hu.pow 2)).mul (hp hJ_b22))).add
      ((contDiffOn_const.mul (hu.pow 3)).mul (hp hJ_b32))
  have hb3_cd : ContDiffOn ℝ smoothOrder (jetBeta3 J₀) (cylH4 0 2) :=
    ((hu.mul (hp hJ_b13)).add ((contDiffOn_const.mul (hu.pow 2)).mul (hp hJ_b23))).add
      ((contDiffOn_const.mul (hu.pow 3)).mul (hp hJ_b33))
  have hg22_cd : ContDiffOn ℝ smoothOrder (jetGamma22 J₀) (cylH4 0 2) :=
    (((hp hJ_22).add (hu.mul (hp hJ_k22))).add
      ((contDiffOn_const.mul (hu.pow 2)).mul (hp hJ_h22))).add
      (((contDiffOn_const.mul (hu.pow 3)).mul (hp hJ_tau3)).mul (hp hJ_22))
  have hg23_cd : ContDiffOn ℝ smoothOrder (jetGamma23 J₀) (cylH4 0 2) :=
    (((hp hJ_23).add (hu.mul (hp hJ_k23))).add
      ((contDiffOn_const.mul (hu.pow 2)).mul (hp hJ_h23))).add
      (((contDiffOn_const.mul (hu.pow 3)).mul (hp hJ_tau3)).mul (hp hJ_23))
  have hg33_cd : ContDiffOn ℝ smoothOrder (jetGamma33 J₀) (cylH4 0 2) :=
    (((hp hJ_33).add (hu.mul (hp hJ_k33))).add
      ((contDiffOn_const.mul (hu.pow 2)).mul (hp hJ_h33))).add
      (((contDiffOn_const.mul (hu.pow 3)).mul (hp hJ_tau3)).mul (hp hJ_33))
  have mul_r : ∀ {A B : Vec4 → ℝ},
      ContDiffOn ℝ smoothOrder A (cylH4 0 2) → ContDiffOn ℝ smoothOrder B (cylH4 0 2) →
      Jet4ZeroAt (m + 1) z₀ A → Jet4ZeroAt (m + 1) z₀ (fun z => A z * B z) := fun {A B} hA hB hAz => by
    have hc : (fun z => A z * B z) = fun z => B z * A z := by ext z; ring
    rw [hc]; exact Jet4ZeroAt.mul hopen hz₀ hB hA hAz
  have hdΩ_jet : Jet4ZeroAt (m + 1) z₀
      (fun z => δJ.Ω₀ (projH4 z) *
          Real.exp (z 0 * J₀.w1 (projH4 z) + (1 / 2 : ℝ) * (z 0) ^ 2 * J₀.w2 (projH4 z)) +
        (J₀.Ω₀ (projH4 z) *
          Real.exp (z 0 * J₀.w1 (projH4 z) + (1 / 2 : ℝ) * (z 0) ^ 2 * J₀.w2 (projH4 z))) *
          (z 0 * δJ.w1 (projH4 z) + (1 / 2 : ℝ) * (z 0) ^ 2 * δJ.w2 (projH4 z))) := by
    simp only [ew2, mul_zero, add_zero]
    exact (mul_r (hp hδ_Ω) hew h_st0.1).add hopen hz₀ ((hp hδ_Ω).mul hew)
      (hΩ_cd.mul (hu.mul (hp hδ_w1)))
      (Jet4ZeroAt.mul hopen hz₀ hΩ_cd (hu.mul (hp hδ_w1))
        (h_st13.2.2.2.2.2.coord0_mul hopen hz₀ hz0_u (hp hδ_w1)))
  have hdom_jet : Jet4ZeroAt (m + 1) z₀ (fun z => linJetMetric4 J₀ δJ z 0 1) := by
    have hfn : (fun z => linJetMetric4 J₀ δJ z 0 1) =
        fun z => (-4 * (J₀.Ω₀ (projH4 z) *
          Real.exp (z 0 * J₀.w1 (projH4 z) + (1 / 2 : ℝ) * (z 0) ^ 2 * J₀.w2 (projH4 z)))) *
          (δJ.Ω₀ (projH4 z) *
            Real.exp (z 0 * J₀.w1 (projH4 z) + (1 / 2 : ℝ) * (z 0) ^ 2 * J₀.w2 (projH4 z)) +
          (J₀.Ω₀ (projH4 z) *
            Real.exp (z 0 * J₀.w1 (projH4 z) + (1 / 2 : ℝ) * (z 0) ^ 2 * J₀.w2 (projH4 z))) *
            (z 0 * δJ.w1 (projH4 z) + (1 / 2 : ℝ) * (z 0) ^ 2 * δJ.w2 (projH4 z))) := by
      ext z; simp [linJetMetric4]
    rw [hfn]
    have hdΩ_cd : ContDiffOn ℝ smoothOrder
        (fun z => δJ.Ω₀ (projH4 z) *
            Real.exp (z 0 * J₀.w1 (projH4 z) + (1 / 2 : ℝ) * (z 0) ^ 2 * J₀.w2 (projH4 z)) +
          (J₀.Ω₀ (projH4 z) *
            Real.exp (z 0 * J₀.w1 (projH4 z) + (1 / 2 : ℝ) * (z 0) ^ 2 * J₀.w2 (projH4 z))) *
            (z 0 * δJ.w1 (projH4 z) + (1 / 2 : ℝ) * (z 0) ^ 2 * δJ.w2 (projH4 z))) (cylH4 0 2) := by
      simp only [ew2, mul_zero, add_zero]
      exact ((hp hδ_Ω).mul hew).add (hΩ_cd.mul (hu.mul (hp hδ_w1)))
    exact Jet4ZeroAt.mul hopen hz₀ (contDiffOn_const.mul hΩ_cd) hdΩ_cd hdΩ_jet
  have hdb2_cd : ContDiffOn ℝ smoothOrder (jetBeta2 δJ) (cylH4 0 2) := by
    have hr : jetBeta2 δJ = fun z => z 0 * δJ.b12 (projH4 z) + (1 / 2 : ℝ) * (z 0) ^ 2 * δJ.b22 (projH4 z) := by
      ext z; simp [jetBeta2, eb32]
    rw [hr]; exact (hu.mul (hp hδ_b12)).add ((contDiffOn_const.mul (hu.pow 2)).mul (hp hδ_b22))
  have hdb3_cd : ContDiffOn ℝ smoothOrder (jetBeta3 δJ) (cylH4 0 2) := by
    have hr : jetBeta3 δJ = fun z => z 0 * δJ.b13 (projH4 z) + (1 / 2 : ℝ) * (z 0) ^ 2 * δJ.b23 (projH4 z) := by
      ext z; simp [jetBeta3, eb33]
    rw [hr]; exact (hu.mul (hp hδ_b13)).add ((contDiffOn_const.mul (hu.pow 2)).mul (hp hδ_b23))
  have hdb2_jet : Jet4ZeroAt (m + 1) z₀ (jetBeta2 δJ) := by
    have hr : jetBeta2 δJ = fun z => z 0 * δJ.b12 (projH4 z) + (1 / 2 : ℝ) * (z 0) ^ 2 * δJ.b22 (projH4 z) := by
      ext z; simp [jetBeta2, eb32]
    rw [hr]
    exact (h_st13.1.coord0_mul hopen hz₀ hz0_u (hp hδ_b12)).add hopen hz₀
      (hu.mul (hp hδ_b12)) ((contDiffOn_const.mul (hu.pow 2)).mul (hp hδ_b22))
      (u2_lift (hp hδ_b22) h_b2.1)
  have hdb3_jet : Jet4ZeroAt (m + 1) z₀ (jetBeta3 δJ) := by
    have hr : jetBeta3 δJ = fun z => z 0 * δJ.b13 (projH4 z) + (1 / 2 : ℝ) * (z 0) ^ 2 * δJ.b23 (projH4 z) := by
      ext z; simp [jetBeta3, eb33]
    rw [hr]
    exact (h_st13.2.1.coord0_mul hopen hz₀ hz0_u (hp hδ_b13)).add hopen hz₀
      (hu.mul (hp hδ_b13)) ((contDiffOn_const.mul (hu.pow 2)).mul (hp hδ_b23))
      (u2_lift (hp hδ_b23) h_b2.2)
  have hdg_mk : ∀ {δg δk Jtau : Vec4 → ℝ},
      ContDiffOn ℝ smoothOrder δg (cylH4 0 2) →
      ContDiffOn ℝ smoothOrder δk (cylH4 0 2) →
      ContDiffOn ℝ smoothOrder Jtau (cylH4 0 2) →
      Jet4ZeroAt (m + 1) z₀ (fun z => δg (projH4 z)) →
      Jet4ZeroAt m z₀ (fun z => δk (projH4 z)) →
      ContDiffOn ℝ smoothOrder
        (fun z => δg (projH4 z) + z 0 * δk (projH4 z) +
          (1 / 12 : ℝ) * (z 0) ^ 3 * (Jtau (projH4 z) * δg (projH4 z))) (cylH4 0 2) ∧
      Jet4ZeroAt (m + 1) z₀
        (fun z => δg (projH4 z) + z 0 * δk (projH4 z) +
          (1 / 12 : ℝ) * (z 0) ^ 3 * (Jtau (projH4 z) * δg (projH4 z))) := by
    intro δg δk Jtau hδg hδk hJt hjg hjk
    have hc1 := (hp hδg).add (hu.mul (hp hδk))
    have hc2 := (((contDiffOn_const (c := (1 / 12 : ℝ))).mul (hu.pow 3)).mul (hp hJt))
    have hj1 := hjg.add hopen hz₀ (hp hδg) (hu.mul (hp hδk))
      (hjk.coord0_mul hopen hz₀ hz0_u (hp hδk))
    have hr : (fun z => (1 / 12 : ℝ) * (z 0) ^ 3 * (Jtau (projH4 z) * δg (projH4 z))) =
        fun z => ((1 / 12 : ℝ) * (z 0) ^ 3 * Jtau (projH4 z)) * δg (projH4 z) := by ext z; ring
    refine ⟨hc1.add (hr ▸ hc2.mul (hp hδg)), ?_⟩
    rw [show (fun z => δg (projH4 z) + z 0 * δk (projH4 z) +
          (1 / 12 : ℝ) * (z 0) ^ 3 * (Jtau (projH4 z) * δg (projH4 z))) =
        fun z => (δg (projH4 z) + z 0 * δk (projH4 z)) +
          ((1 / 12 : ℝ) * (z 0) ^ 3 * Jtau (projH4 z)) * δg (projH4 z) by ext z; ring]
    exact hj1.add hopen hz₀ hc1 (hc2.mul (hp hδg)) (Jet4ZeroAt.mul hopen hz₀ hc2 (hp hδg) hjg)
  obtain ⟨hdg22_cd, hdg22_jet⟩ := hdg_mk hδ_22 hδ_k22 hJ_tau3 h_st0.2.1 h_st13.2.2.1
  obtain ⟨hdg23_cd, hdg23_jet⟩ := hdg_mk hδ_23 hδ_k23 hJ_tau3 h_st0.2.2.1 h_st13.2.2.2.1
  obtain ⟨hdg33_cd, hdg33_jet⟩ := hdg_mk hδ_33 hδ_k33 hJ_tau3 h_st0.2.2.2 h_st13.2.2.2.2.1
  have h22_eq : (fun z => linJetMetric4 J₀ δJ z 2 2) =
      fun z => δJ.g22 (projH4 z) + z 0 * δJ.k22 (projH4 z) +
        (1 / 12 : ℝ) * (z 0) ^ 3 * (J₀.tau3 (projH4 z) * δJ.g22 (projH4 z)) := by
    ext z; simp [linJetMetric4, eh22, etau3]
  have h23_eq : (fun z => linJetMetric4 J₀ δJ z 2 3) =
      fun z => δJ.g23 (projH4 z) + z 0 * δJ.k23 (projH4 z) +
        (1 / 12 : ℝ) * (z 0) ^ 3 * (J₀.tau3 (projH4 z) * δJ.g23 (projH4 z)) := by
    ext z; simp [linJetMetric4, eh23, etau3]
  have h33_eq : (fun z => linJetMetric4 J₀ δJ z 3 3) =
      fun z => δJ.g33 (projH4 z) + z 0 * δJ.k33 (projH4 z) +
        (1 / 12 : ℝ) * (z 0) ^ 3 * (J₀.tau3 (projH4 z) * δJ.g33 (projH4 z)) := by
    ext z; simp [linJetMetric4, eh33, etau3]
  have hds2_jet : Jet4ZeroAt (m + 1) z₀ (fun z => linJetMetric4 J₀ δJ z 1 2) := by
    have heq : (fun z => linJetMetric4 J₀ δJ z 1 2) =
        fun z => -((linJetMetric4 J₀ δJ z 2 2 * jetBeta2 J₀ z + jetGamma22 J₀ z * jetBeta2 δJ z) +
          (linJetMetric4 J₀ δJ z 2 3 * jetBeta3 J₀ z + jetGamma23 J₀ z * jetBeta3 δJ z)) := by
      ext z; simp [linJetMetric4]; ring
    rw [heq]; simp only [congrFun h22_eq, congrFun h23_eq]
    have c1 := (hdg22_cd.mul hb2_cd).add (hg22_cd.mul hdb2_cd)
    have c2 := (hdg23_cd.mul hb3_cd).add (hg23_cd.mul hdb3_cd)
    have j1 := (mul_r hdg22_cd hb2_cd hdg22_jet).add hopen hz₀ (hdg22_cd.mul hb2_cd)
      (hg22_cd.mul hdb2_cd) (Jet4ZeroAt.mul hopen hz₀ hg22_cd hdb2_cd hdb2_jet)
    have j2 := (mul_r hdg23_cd hb3_cd hdg23_jet).add hopen hz₀ (hdg23_cd.mul hb3_cd)
      (hg23_cd.mul hdb3_cd) (Jet4ZeroAt.mul hopen hz₀ hg23_cd hdb3_cd hdb3_jet)
    exact (j1.add hopen hz₀ c1 c2 j2).neg hopen hz₀ (c1.add c2)
  have hds3_jet : Jet4ZeroAt (m + 1) z₀ (fun z => linJetMetric4 J₀ δJ z 1 3) := by
    have heq : (fun z => linJetMetric4 J₀ δJ z 1 3) =
        fun z => -((linJetMetric4 J₀ δJ z 2 3 * jetBeta2 J₀ z + jetGamma23 J₀ z * jetBeta2 δJ z) +
          (linJetMetric4 J₀ δJ z 3 3 * jetBeta3 J₀ z + jetGamma33 J₀ z * jetBeta3 δJ z)) := by
      ext z; simp [linJetMetric4]; ring
    rw [heq]; simp only [congrFun h23_eq, congrFun h33_eq]
    have c1 := (hdg23_cd.mul hb2_cd).add (hg23_cd.mul hdb2_cd)
    have c2 := (hdg33_cd.mul hb3_cd).add (hg33_cd.mul hdb3_cd)
    have j1 := (mul_r hdg23_cd hb2_cd hdg23_jet).add hopen hz₀ (hdg23_cd.mul hb2_cd)
      (hg23_cd.mul hdb2_cd) (Jet4ZeroAt.mul hopen hz₀ hg23_cd hdb2_cd hdb2_jet)
    have j2 := (mul_r hdg33_cd hb3_cd hdg33_jet).add hopen hz₀ (hdg33_cd.mul hb3_cd)
      (hg33_cd.mul hdb3_cd) (Jet4ZeroAt.mul hopen hz₀ hg33_cd hdb3_cd hdb3_jet)
    exact (j1.add hopen hz₀ c1 c2 j2).neg hopen hz₀ (c1.add c2)
  have hdg11_jet : Jet4ZeroAt (m + 1) z₀ (fun z => linJetMetric4 J₀ δJ z 1 1) := by
    have heq : (fun z => linJetMetric4 J₀ δJ z 1 1) =
        fun z => ((jetBeta2 J₀ z) ^ 2 * linJetMetric4 J₀ δJ z 2 2 +
            (2 * jetGamma22 J₀ z * jetBeta2 J₀ z + 2 * jetGamma23 J₀ z * jetBeta3 J₀ z) * jetBeta2 δJ z) +
          ((2 * jetBeta2 J₀ z * jetBeta3 J₀ z) * linJetMetric4 J₀ δJ z 2 3 +
            ((jetBeta3 J₀ z) ^ 2 * linJetMetric4 J₀ δJ z 3 3 +
              (2 * jetGamma23 J₀ z * jetBeta2 J₀ z + 2 * jetGamma33 J₀ z * jetBeta3 J₀ z) * jetBeta3 δJ z)) := by
      ext z; simp [linJetMetric4]; ring
    rw [heq]; simp only [congrFun h22_eq, congrFun h23_eq, congrFun h33_eq]
    have hc2 : ContDiffOn ℝ smoothOrder (fun _ : Vec4 => (2 : ℝ)) (cylH4 0 2) := contDiffOn_const
    have ca := ((hc2.mul hg22_cd).mul hb2_cd).add ((hc2.mul hg23_cd).mul hb3_cd)
    have cb := ((hc2.mul hg23_cd).mul hb2_cd).add ((hc2.mul hg33_cd).mul hb3_cd)
    have c23 := (hc2.mul hb2_cd).mul hb3_cd
    have jA := (Jet4ZeroAt.mul hopen hz₀ (hb2_cd.pow 2) hdg22_cd hdg22_jet).add hopen hz₀
      ((hb2_cd.pow 2).mul hdg22_cd) (ca.mul hdb2_cd)
      (Jet4ZeroAt.mul hopen hz₀ ca hdb2_cd hdb2_jet)
    have jC := (Jet4ZeroAt.mul hopen hz₀ (hb3_cd.pow 2) hdg33_cd hdg33_jet).add hopen hz₀
      ((hb3_cd.pow 2).mul hdg33_cd) (cb.mul hdb3_cd)
      (Jet4ZeroAt.mul hopen hz₀ cb hdb3_cd hdb3_jet)
    have jB := (Jet4ZeroAt.mul hopen hz₀ c23 hdg23_cd hdg23_jet).add hopen hz₀
      (c23.mul hdg23_cd) (((hb3_cd.pow 2).mul hdg33_cd).add (cb.mul hdb3_cd)) jC
    exact jA.add hopen hz₀ (((hb2_cd.pow 2).mul hdg22_cd).add (ca.mul hdb2_cd))
      ((c23.mul hdg23_cd).add (((hb3_cd.pow 2).mul hdg33_cd).add (cb.mul hdb3_cd))) jB
  have hsym : ∀ r s : Fin 4,
      (fun z => linJetMetric4 J₀ δJ z r s) = (fun z => linJetMetric4 J₀ δJ z s r) := by
    intro r s; ext z; exact (isSymm_linJetMetric4 J₀ δJ z).apply s r
  fin_cases a <;> fin_cases d <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
  · exact Jet4ZeroAt.zero _ _
  · exact hdom_jet
  · exact Jet4ZeroAt.zero _ _
  · exact Jet4ZeroAt.zero _ _
  · rw [hsym 1 0]; exact hdom_jet
  · exact hdg11_jet
  · exact hds2_jet
  · exact hds3_jet
  · exact Jet4ZeroAt.zero _ _
  · rw [hsym 2 1]; exact hds2_jet
  · rw [h22_eq]; exact hdg22_jet
  · rw [h23_eq]; exact hdg23_jet
  · exact Jet4ZeroAt.zero _ _
  · rw [hsym 3 1]; exact hds3_jet
  · rw [hsym 3 2, h23_eq]; exact hdg23_jet
  · rw [h33_eq]; exact hdg33_jet

/-- **Fact A (Stage-1 Tangential Jet Locality)**: On a pure Stage-0 perturbation `δJ₀`
(`δJ₀.toStage0 = δJ₀`), `linRicci4 J₀ δJ₀ · 1 A` (`A ∈ {2, 3}`) differentiates `δJ₀` at most once
in `(X, Y)`, so `XYJetZeroAt (m + 1) p₀` on `(Ω₀, g)` implies `XYJetZeroAt m p₀` on `(b12, b13)`. -/
lemma xyJetZeroAt_linStage1Step (μ_div b : ℝ) (hb : |b| < 1) (c : Bool)
    {p₀ : Pt2} (hp₀ : p₀ ∈ stereoDisk2 4)
    {δJ₀ : DoubleNullJetData4} (hδJ₀ : JetSmoothOn4 δJ₀) (hst0_δ : δJ₀.toStage0 = δJ₀)
    {m : ℕ}
    (hΩ : XYJetZeroAt (m + 1) p₀ δJ₀.Ω₀)
    (hg22 : XYJetZeroAt (m + 1) p₀ δJ₀.g22)
    (hg23 : XYJetZeroAt (m + 1) p₀ δJ₀.g23)
    (hg33 : XYJetZeroAt (m + 1) p₀ δJ₀.g33) :
    XYJetZeroAt m p₀ (linStage1Step μ_div b hb c δJ₀).b12 ∧
    XYJetZeroAt m p₀ (linStage1Step μ_div b hb c δJ₀).b13 := by
  have hopen := isOpen_cylH4 0 2
  let J_bg := unitKerrVacJet b hb c
  let J₀ := J_bg.toStage0
  let g₀ := jetDoubleNullMetric4 J₀
  let g₁ := linJetMetric4 J₀ δJ₀
  obtain ⟨hbg_f, hst0_f, _⟩ := jetFamilySmoothOn4_unitKerrVacJet b hb c
  obtain ⟨hbg_Ω, hbg_22, hbg_23, hbg_33, hbg_b12, hbg_b13, _⟩ :=
    contDiffOn_unitKerrVacJet_fields b hb c
  obtain ⟨hδ_Ω, hδ_22, hδ_23, hδ_33, _⟩ := contDiffOn_cylH4_of_jetSmoothOn4 hδJ₀
  obtain ⟨_, _, hg₀_cd_raw, _, _⟩ := unitKerrStage_domain_and_smooth b hb c J₀
    (fun k => (unitKerrVacJet_forall_nat_cd b hb c k).toStage0) rfl
  have hg₀_cd : ∀ r s : Fin 4, ContDiffOn ℝ smoothOrder (fun z => g₀ z r s) (cylH4 0 2) := hg₀_cd_raw
  have hg₁_cd : ∀ r s : Fin 4, ContDiffOn ℝ smoothOrder (fun z => g₁ z r s) (cylH4 0 2) :=
    fun r s => contDiffOn_linJetMetric4_of_jetSmoothOn4 hst0_f hδJ₀ r s
  have hp : ∀ {f : Vec4 → ℝ}, ContDiffOn ℝ smoothOrder f (cylH4 0 2) →
      ContDiffOn ℝ smoothOrder (fun z => f (projH4 z)) (cylH4 0 2) :=
    fun hf => hf.comp contDiff_projH4.contDiffOn fun _ hw => projH4_mem_cylH4.mpr hw
  have hJ₀_Ω_ne : ∀ z : Vec4, J₀.Ω₀ (projH4 z) ≠ 0 :=
    fun _ => ne_of_gt (collarOmega0_pos _ _ _)
  have hJ₀_Δ_ne : ∀ z : Vec4,
      J₀.g22 (projH4 z) * J₀.g33 (projH4 z) - (J₀.g23 (projH4 z)) ^ 2 ≠ 0 := by
    intro z
    obtain ⟨e1, e2, e3⟩ := unitKerrSlice_collarG_eq b (le_of_lt hb) c (projH4 z)
    dsimp [J₀, J_bg, DoubleNullJetData4.toStage0, unitKerrVacJet, doubleNullCubicCollarJet4]
    rw [e1, e2, e3, unitKerrHor_det_eq]
    exact ne_of_gt (unitKerrHorDet_pos b _)
  have hinv₀_eq : ∀ z : Vec4, (g₀ z)⁻¹ = invStage0Mat4 J₀ z := fun z =>
    inv_jetDoubleNullMetric4_eq_invStage0Mat4 J₀ z (hJ₀_Ω_ne z) (hJ₀_Δ_ne z) (Or.inr rfl)
  have hinv₀_cd : ∀ r s : Fin 4, ContDiffOn ℝ smoothOrder (fun z => (g₀ z)⁻¹ r s) (cylH4 0 2) := by
    intro r s
    have hfn : (fun z => (g₀ z)⁻¹ r s) = fun z => invStage0Mat4 J₀ z r s := by
      ext z; rw [hinv₀_eq z]
    rw [hfn]
    have hΔ0_cd : ContDiffOn ℝ smoothOrder
        (fun z => J₀.g22 (projH4 z) * J₀.g33 (projH4 z) - (J₀.g23 (projH4 z)) ^ 2) (cylH4 0 2) :=
      ((hp hbg_22).mul (hp hbg_33)).sub ((hp hbg_23).pow 2)
    have hc01 : ContDiffOn ℝ smoothOrder
        (fun z => -(2 * (J₀.Ω₀ (projH4 z)) ^ 2)⁻¹) (cylH4 0 2) :=
      ((contDiffOn_const.mul ((hp hbg_Ω).pow 2)).inv fun z _ =>
        mul_ne_zero two_ne_zero (pow_ne_zero 2 (hJ₀_Ω_ne z))).neg
    fin_cases r <;> fin_cases s <;>
      simp only [invStage0Mat4, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    all_goals
      first
      | exact contDiffOn_const
      | exact hc01
      | exact (hp hbg_33).div hΔ0_cd fun z _ => hJ₀_Δ_ne z
      | exact (hp hbg_23).neg.div hΔ0_cd fun z _ => hJ₀_Δ_ne z
      | exact (hp hbg_22).div hΔ0_cd fun z _ => hJ₀_Δ_ne z
  have hg₁_mat : ∀ z : Vec4,
      g₁ z =
        let p := projH4 z
        !![0, -4 * J₀.Ω₀ p * δJ₀.Ω₀ p, 0, 0;
           -4 * J₀.Ω₀ p * δJ₀.Ω₀ p, 0, 0, 0;
           0, 0, δJ₀.g22 p, δJ₀.g23 p;
           0, 0, δJ₀.g23 p, δJ₀.g33 p] := by
    intro z
    dsimp only [g₁]
    rw [← hst0_δ]
    ext r s
    fin_cases r <;> fin_cases s <;>
      simp [DoubleNullJetData4.toStage0, J₀, linJetMetric4, jetBeta2, jetBeta3,
        jetGamma22, jetGamma23, jetGamma33]
  have hg₀_proj : ∀ (z : Vec4) (r s : Fin 4), g₀ (projH4 z) r s = g₀ z r s := by
    intro z r s
    fin_cases r <;> fin_cases s <;>
      simp [g₀, J₀, DoubleNullJetData4.toStage0, jetDoubleNullMetric4, doubleNullMetric4,
        jetOmega4, jetBeta2, jetBeta3, jetGamma22, jetGamma23, jetGamma33, projH4_idem]
  have hg₁_proj : ∀ (z : Vec4) (r s : Fin 4), g₁ (projH4 z) r s = g₁ z r s := by
    intro z r s
    rw [hg₁_mat (projH4 z), hg₁_mat z]; dsimp only; rw [projH4_idem]
  have hg₁_xy : ∀ r s : Fin 4, XYJetZeroAt (m + 1) p₀ (fun z => g₁ z r s) := by
    intro r s
    have hfn : (fun z => g₁ z r s) = fun z =>
        (!![0, -4 * J₀.Ω₀ (projH4 z) * δJ₀.Ω₀ (projH4 z), 0, 0;
            -4 * J₀.Ω₀ (projH4 z) * δJ₀.Ω₀ (projH4 z), 0, 0, 0;
            0, 0, δJ₀.g22 (projH4 z), δJ₀.g23 (projH4 z);
            0, 0, δJ₀.g23 (projH4 z), δJ₀.g33 (projH4 z)] : Matrix (Fin 4) (Fin 4) ℝ) r s := by
      ext z; rw [hg₁_mat z]
    rw [hfn]
    have hdom_xy : XYJetZeroAt (m + 1) p₀ (fun z => -4 * J₀.Ω₀ (projH4 z) * δJ₀.Ω₀ (projH4 z)) :=
      (hΩ.comp_projH4 hp₀ hδ_Ω).mul hp₀ (contDiffOn_const.mul (hp hbg_Ω)) (hp hδ_Ω)
    fin_cases r <;> fin_cases s <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    all_goals
      first
      | exact XYJetZeroAt.zero _ _
      | exact hdom_xy
      | exact hg22.comp_projH4 hp₀ hδ_22
      | exact hg23.comp_projH4 hp₀ hδ_23
      | exact hg33.comp_projH4 hp₀ hδ_33
  have hp_g₁ : ∀ k r s : Fin 4, XYJetZeroAt m p₀ (pderiv4 k (fun z => g₁ z r s)) := by
    intro k r s
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
    · have h0 : pderiv4 0 (fun z => g₁ z r s) = fun _ => 0 := by
        have hfn : (fun z => g₁ z r s) = fun z => g₁ (projH4 z) r s := by
          ext z; exact (hg₁_proj z r s).symm
        rw [hfn]; ext z; exact pderiv4_comp_projH4_zero (fun w => g₁ w r s) z
      rw [h0]; exact XYJetZeroAt.zero _ _
    · exact ((hg₁_xy r s).of_le (Nat.le_succ m)).pderiv4_one hp₀ (hg₁_cd r s)
    · exact (hg₁_xy r s).2.1
    · exact (hg₁_xy r s).2.2
  have hB₀_cd : ∀ ρ r s : Fin 4, ContDiffOn ℝ smoothOrder (fun z => christoffelB4 g₀ z ρ r s) (cylH4 0 2) :=
    fun ρ r s =>
      ((contDiffOn_smooth_pderiv4 hopen r (hg₀_cd s ρ)).add
        (contDiffOn_smooth_pderiv4 hopen s (hg₀_cd r ρ))).sub
        (contDiffOn_smooth_pderiv4 hopen ρ (hg₀_cd r s))
  have hGam₀_cd : ∀ σ r s : Fin 4, ContDiffOn ℝ smoothOrder (fun z => christoffel4 g₀ z σ r s) (cylH4 0 2) :=
    fun σ r s =>
      contDiffOn_const.mul (ContDiffOn.sum fun ρ _ => (hinv₀_cd σ ρ).mul (hB₀_cd ρ r s))
  have hB₁_cd : ∀ ρ r s : Fin 4, ContDiffOn ℝ smoothOrder (fun z => christoffelB4 g₁ z ρ r s) (cylH4 0 2) :=
    fun ρ r s =>
      ((contDiffOn_smooth_pderiv4 hopen r (hg₁_cd s ρ)).add
        (contDiffOn_smooth_pderiv4 hopen s (hg₁_cd r ρ))).sub
        (contDiffOn_smooth_pderiv4 hopen ρ (hg₁_cd r s))
  have hB₁_xy : ∀ ρ r s : Fin 4, XYJetZeroAt m p₀ (fun z => christoffelB4 g₁ z ρ r s) :=
    fun ρ r s =>
      (((hp_g₁ r s ρ).add hp₀
        (contDiffOn_smooth_pderiv4 hopen r (hg₁_cd s ρ))
        (contDiffOn_smooth_pderiv4 hopen s (hg₁_cd r ρ))
        (hp_g₁ s r ρ)).sub hp₀
        ((contDiffOn_smooth_pderiv4 hopen r (hg₁_cd s ρ)).add
          (contDiffOn_smooth_pderiv4 hopen s (hg₁_cd r ρ)))
        (contDiffOn_smooth_pderiv4 hopen ρ (hg₁_cd r s))
        (hp_g₁ ρ r s))
  have hxy_sum4 : ∀ {l : ℕ} (F : Fin 4 → Vec4 → ℝ),
      (∀ i : Fin 4, ContDiffOn ℝ smoothOrder (F i) (cylH4 0 2)) →
      (∀ i : Fin 4, XYJetZeroAt l p₀ (F i)) →
      XYJetZeroAt l p₀ (fun z => ∑ i : Fin 4, F i z) := by
    intro l F hFcd hFxy
    have hrew : (fun z => ∑ i : Fin 4, F i z) =
        fun z => ((F 0 z + F 1 z) + F 2 z) + F 3 z := by
      ext z; simp [Fin.sum_univ_four]
    rw [hrew]
    exact (((hFxy 0).add hp₀ (hFcd 0) (hFcd 1) (hFxy 1)).add hp₀
      ((hFcd 0).add (hFcd 1)) (hFcd 2) (hFxy 2)).add hp₀
      (((hFcd 0).add (hFcd 1)).add (hFcd 2)) (hFcd 3) (hFxy 3)
  have hlinInv_cd : ∀ σ ρ : Fin 4,
      ContDiffOn ℝ smoothOrder (fun z => linInv4 g₀ g₁ z σ ρ) (cylH4 0 2) := by
    intro σ ρ
    have hexp : (fun z => linInv4 g₀ g₁ z σ ρ) =
        fun z => -∑ k : Fin 4, ∑ i : Fin 4, ((g₀ z)⁻¹ σ i * (g₀ z)⁻¹ k ρ) * g₁ z i k := by
      ext z; simp [linInv4, Matrix.mul_apply, Finset.sum_mul]; congr 1
      ext k; exact Finset.sum_congr rfl fun i _ => by ring
    rw [hexp]
    exact (ContDiffOn.sum fun k _ => ContDiffOn.sum fun i _ =>
      ((hinv₀_cd σ i).mul (hinv₀_cd k ρ)).mul (hg₁_cd i k)).neg
  have hlinInv_xy : ∀ σ ρ : Fin 4,
      XYJetZeroAt (m + 1) p₀ (fun z => linInv4 g₀ g₁ z σ ρ) := by
    intro σ ρ
    have hexp : (fun z => linInv4 g₀ g₁ z σ ρ) =
        fun z => (-1 : ℝ) * ∑ k : Fin 4, ∑ i : Fin 4, ((g₀ z)⁻¹ σ i * (g₀ z)⁻¹ k ρ) * g₁ z i k := by
      ext z; simp [linInv4, Matrix.mul_apply, Fin.sum_univ_four]; ring
    rw [hexp]
    exact (hxy_sum4 _ (fun k => ContDiffOn.sum fun i _ => ((hinv₀_cd σ i).mul (hinv₀_cd k ρ)).mul (hg₁_cd i k))
      fun k => hxy_sum4 _ (fun i => ((hinv₀_cd σ i).mul (hinv₀_cd k ρ)).mul (hg₁_cd i k))
        fun i => (hg₁_xy i k).mul hp₀ ((hinv₀_cd σ i).mul (hinv₀_cd k ρ)) (hg₁_cd i k)).const_mul
      hp₀ (-1) (ContDiffOn.sum fun k _ => ContDiffOn.sum fun i _ =>
        ((hinv₀_cd σ i).mul (hinv₀_cd k ρ)).mul (hg₁_cd i k))
  have hlinGam_cd : ∀ σ r s : Fin 4,
      ContDiffOn ℝ smoothOrder (fun z => linChristoffel4 g₀ g₁ z σ r s) (cylH4 0 2) :=
    fun σ r s =>
      contDiffOn_const.mul (ContDiffOn.sum fun ρ _ =>
        ((hinv₀_cd σ ρ).mul (hB₁_cd ρ r s)).add ((hlinInv_cd σ ρ).mul (hB₀_cd ρ r s)))
  have hlinGam_xy : ∀ σ r s : Fin 4,
      XYJetZeroAt m p₀ (fun z => linChristoffel4 g₀ g₁ z σ r s) := by
    intro σ r s
    unfold linChristoffel4
    refine (hxy_sum4 _ (fun ρ =>
        ((hinv₀_cd σ ρ).mul (hB₁_cd ρ r s)).add ((hlinInv_cd σ ρ).mul (hB₀_cd ρ r s)))
      fun ρ => ?_).const_mul hp₀ (1 / 2 : ℝ)
      (ContDiffOn.sum fun ρ _ =>
        ((hinv₀_cd σ ρ).mul (hB₁_cd ρ r s)).add ((hlinInv_cd σ ρ).mul (hB₀_cd ρ r s)))
    have h2 : (fun z => linInv4 g₀ g₁ z σ ρ * christoffelB4 g₀ z ρ r s) =
        fun z => christoffelB4 g₀ z ρ r s * linInv4 g₀ g₁ z σ ρ := by ext z; ring
    exact ((hB₁_xy ρ r s).mul hp₀ (hinv₀_cd σ ρ) (hB₁_cd ρ r s)).add hp₀
      ((hinv₀_cd σ ρ).mul (hB₁_cd ρ r s)) ((hlinInv_cd σ ρ).mul (hB₀_cd ρ r s))
      (h2 ▸ ((hlinInv_xy σ ρ).of_le (Nat.le_succ m)).mul hp₀ (hB₀_cd ρ r s) (hlinInv_cd σ ρ))
  -- Block-diagonal vanishing of `(g₀ z)⁻¹` and `linInv4 g₀ g₁ z`, giving `XYJetZeroAt (m + 1)`
  -- for `linChristoffel4 g₀ g₁ · σ r 1` whenever `(σ, r) ∈ {(0,0), (1,1)} ∪ {2,3} × {2,3}`!
  have hblock_zero : ∀ z : Vec4,
      ((g₀ z)⁻¹ 0 0 = 0 ∧ (g₀ z)⁻¹ 0 2 = 0 ∧ (g₀ z)⁻¹ 0 3 = 0) ∧
      ((g₀ z)⁻¹ 1 1 = 0 ∧ (g₀ z)⁻¹ 1 2 = 0 ∧ (g₀ z)⁻¹ 1 3 = 0) ∧
      ((g₀ z)⁻¹ 2 0 = 0 ∧ (g₀ z)⁻¹ 2 1 = 0 ∧ (g₀ z)⁻¹ 3 0 = 0 ∧ (g₀ z)⁻¹ 3 1 = 0) ∧
      (linInv4 g₀ g₁ z 0 0 = 0 ∧ linInv4 g₀ g₁ z 0 2 = 0 ∧ linInv4 g₀ g₁ z 0 3 = 0) ∧
      (linInv4 g₀ g₁ z 1 1 = 0 ∧ linInv4 g₀ g₁ z 1 2 = 0 ∧ linInv4 g₀ g₁ z 1 3 = 0) ∧
      (linInv4 g₀ g₁ z 2 0 = 0 ∧ linInv4 g₀ g₁ z 2 1 = 0 ∧
       linInv4 g₀ g₁ z 3 0 = 0 ∧ linInv4 g₀ g₁ z 3 1 = 0) := by
    intro z
    have hi := hinv₀_eq z
    have hm1 := hg₁_mat z
    unfold linInv4
    rw [hi, hm1]
    simp [invStage0Mat4, Matrix.mul_apply, Fin.sum_univ_four]
  have hB₁_1_up : ∀ (ρ r : Fin 4),
      ((ρ = 1 ∧ r = 0) ∨ (ρ = 0 ∧ r = 1) ∨ ((ρ = 2 ∨ ρ = 3) ∧ (r = 2 ∨ r = 3))) →
      XYJetZeroAt (m + 1) p₀ (fun z => christoffelB4 g₁ z ρ r 1) := by
    intro ρ r hcase
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hρ, hr⟩
    · have h0 : (fun z => christoffelB4 g₁ z 1 0 1) = fun _ => 0 := by
        ext z; unfold christoffelB4
        have h11 : (fun w => g₁ w 1 1) = fun _ => 0 := by ext w; rw [hg₁_mat w]; rfl
        rw [h11, pderiv4_const]; ring
      rw [h0]; exact XYJetZeroAt.zero _ _
    · have heq : (fun z => christoffelB4 g₁ z 0 1 1) =
          fun z => 2 * pderiv4 1 (fun w => g₁ w 1 0) z := by
        ext z; unfold christoffelB4
        have h11 : (fun w => g₁ w 1 1) = fun _ => 0 := by ext w; rw [hg₁_mat w]; rfl
        rw [h11, pderiv4_const]; ring
      rw [heq]
      exact ((hg₁_xy 1 0).pderiv4_one hp₀ (hg₁_cd 1 0)).const_mul hp₀ 2
        (contDiffOn_smooth_pderiv4 hopen 1 (hg₁_cd 1 0))
    · have heq : (fun z => christoffelB4 g₁ z ρ r 1) =
          fun z => pderiv4 1 (fun w => g₁ w r ρ) z := by
        ext z; unfold christoffelB4
        have h1ρ : (fun w => g₁ w 1 ρ) = fun _ => 0 := by
          rcases hρ with rfl | rfl <;> (ext w; rw [hg₁_mat w]; rfl)
        have hr1 : (fun w => g₁ w r 1) = fun _ => 0 := by
          rcases hr with rfl | rfl <;> (ext w; rw [hg₁_mat w]; rfl)
        rw [h1ρ, hr1, pderiv4_const, pderiv4_const]; ring
      rw [heq]
      exact (hg₁_xy r ρ).pderiv4_one hp₀ (hg₁_cd r ρ)
  have hlinGam_1_up : ∀ (σ r : Fin 4),
      ((σ = 0 ∧ r = 0) ∨ (σ = 1 ∧ r = 1) ∨ ((σ = 2 ∨ σ = 3) ∧ (r = 2 ∨ r = 3))) →
      XYJetZeroAt (m + 1) p₀ (fun z => linChristoffel4 g₀ g₁ z σ r 1) := by
    intro σ r hcase
    unfold linChristoffel4
    refine (hxy_sum4 _ (fun ρ =>
        ((hinv₀_cd σ ρ).mul (hB₁_cd ρ r 1)).add ((hlinInv_cd σ ρ).mul (hB₀_cd ρ r 1)))
      fun ρ => ?_).const_mul hp₀ (1 / 2 : ℝ)
      (ContDiffOn.sum fun ρ _ =>
        ((hinv₀_cd σ ρ).mul (hB₁_cd ρ r 1)).add ((hlinInv_cd σ ρ).mul (hB₀_cd ρ r 1)))
    have h2 : (fun z => linInv4 g₀ g₁ z σ ρ * christoffelB4 g₀ z ρ r 1) =
        fun z => christoffelB4 g₀ z ρ r 1 * linInv4 g₀ g₁ z σ ρ := by ext z; ring
    have hterm2 := h2 ▸ (hlinInv_xy σ ρ).mul hp₀ (hB₀_cd ρ r 1) (hlinInv_cd σ ρ)
    have hterm1 : XYJetZeroAt (m + 1) p₀ (fun z => (g₀ z)⁻¹ σ ρ * christoffelB4 g₁ z ρ r 1) := by
      rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hσ, hr⟩
      · fin_cases ρ <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
        · have hz : (fun z => (g₀ z)⁻¹ 0 0 * christoffelB4 g₁ z 0 0 1) = fun _ => 0 := by
            ext z; simp [(hblock_zero z).1.1]
          rw [hz]; exact XYJetZeroAt.zero _ _
        · exact (hB₁_1_up 1 0 (Or.inl ⟨rfl, rfl⟩)).mul hp₀ (hinv₀_cd 0 1) (hB₁_cd 1 0 1)
        · have hz : (fun z => (g₀ z)⁻¹ 0 2 * christoffelB4 g₁ z 2 0 1) = fun _ => 0 := by
            ext z; simp [(hblock_zero z).1.2.1]
          rw [hz]; exact XYJetZeroAt.zero _ _
        · have hz : (fun z => (g₀ z)⁻¹ 0 3 * christoffelB4 g₁ z 3 0 1) = fun _ => 0 := by
            ext z; simp [(hblock_zero z).1.2.2]
          rw [hz]; exact XYJetZeroAt.zero _ _
      · fin_cases ρ <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
        · exact (hB₁_1_up 0 1 (Or.inr (Or.inl ⟨rfl, rfl⟩))).mul hp₀ (hinv₀_cd 1 0) (hB₁_cd 0 1 1)
        · have hz : (fun z => (g₀ z)⁻¹ 1 1 * christoffelB4 g₁ z 1 1 1) = fun _ => 0 := by
            ext z; simp [(hblock_zero z).2.1.1]
          rw [hz]; exact XYJetZeroAt.zero _ _
        · have hz : (fun z => (g₀ z)⁻¹ 1 2 * christoffelB4 g₁ z 2 1 1) = fun _ => 0 := by
            ext z; simp [(hblock_zero z).2.1.2.1]
          rw [hz]; exact XYJetZeroAt.zero _ _
        · have hz : (fun z => (g₀ z)⁻¹ 1 3 * christoffelB4 g₁ z 3 1 1) = fun _ => 0 := by
            ext z; simp [(hblock_zero z).2.1.2.2]
          rw [hz]; exact XYJetZeroAt.zero _ _
      · fin_cases ρ <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
        · have hz : (fun z => (g₀ z)⁻¹ σ 0 * christoffelB4 g₁ z 0 r 1) = fun _ => 0 := by
            rcases hσ with rfl | rfl <;> (ext z; simp [(hblock_zero z).2.2.1])
          rw [hz]; exact XYJetZeroAt.zero _ _
        · have hz : (fun z => (g₀ z)⁻¹ σ 1 * christoffelB4 g₁ z 1 r 1) = fun _ => 0 := by
            rcases hσ with rfl | rfl <;> (ext z; simp [(hblock_zero z).2.2.1])
          rw [hz]; exact XYJetZeroAt.zero _ _
        · exact (hB₁_1_up 2 r (Or.inr (Or.inr ⟨Or.inl rfl, hr⟩))).mul hp₀ (hinv₀_cd σ 2) (hB₁_cd 2 r 1)
        · exact (hB₁_1_up 3 r (Or.inr (Or.inr ⟨Or.inr rfl, hr⟩))).mul hp₀ (hinv₀_cd σ 3) (hB₁_cd 3 r 1)
    exact hterm1.add hp₀ ((hinv₀_cd σ ρ).mul (hB₁_cd ρ r 1)) ((hlinInv_cd σ ρ).mul (hB₀_cd ρ r 1)) hterm2
  have hlinGam_indep0 : ∀ (σ r s : Fin 4),
      EqOn (pderiv4 0 (fun z => linChristoffel4 g₀ g₁ z σ r s)) (fun _ => 0) (cylH4 0 2) := by
    intro σ r s w hw
    have hp_indep : ∀ {f : Vec4 → ℝ}, ContDiffOn ℝ smoothOrder f (cylH4 0 2) →
        (∀ y : Vec4, f (projH4 y) = f y) →
        ∀ k : Fin 4, ∀ z ∈ cylH4 0 2, pderiv4 k f (projH4 z) = pderiv4 k f z := by
      intro f hf hfp k z hz
      have hfn : f = fun y => f (projH4 y) := by ext y; exact (hfp y).symm
      by_cases hk : k = 0
      · subst hk; rw [hfn, pderiv4_comp_projH4_zero, pderiv4_comp_projH4_zero]
      · conv_rhs => rw [hfn]
        rw [pderiv4_comp_projH4_ne_zero
          ((hf.contDiffAt (hopen.mem_nhds (projH4_mem_cylH4.mpr hz))).differentiableAt
            (by simp [smoothOrder])) hk]
    have hLG_eq : ∀ z ∈ cylH4 0 2,
        linChristoffel4 g₀ g₁ (projH4 z) σ r s = linChristoffel4 g₀ g₁ z σ r s := by
      intro z hz
      have hB0_eq : ∀ ρ : Fin 4, christoffelB4 g₀ (projH4 z) ρ r s = christoffelB4 g₀ z ρ r s := by
        intro ρ; unfold christoffelB4
        rw [hp_indep (hg₀_cd s ρ) (fun y => hg₀_proj y s ρ) r z hz,
            hp_indep (hg₀_cd r ρ) (fun y => hg₀_proj y r ρ) s z hz,
            hp_indep (hg₀_cd r s) (fun y => hg₀_proj y r s) ρ z hz]
      have hB1_eq : ∀ ρ : Fin 4, christoffelB4 g₁ (projH4 z) ρ r s = christoffelB4 g₁ z ρ r s := by
        intro ρ; unfold christoffelB4
        rw [hp_indep (hg₁_cd s ρ) (fun y => hg₁_proj y s ρ) r z hz,
            hp_indep (hg₁_cd r ρ) (fun y => hg₁_proj y r ρ) s z hz,
            hp_indep (hg₁_cd r s) (fun y => hg₁_proj y r s) ρ z hz]
      have hinv_p : ∀ ρ : Fin 4, (g₀ (projH4 z))⁻¹ σ ρ = (g₀ z)⁻¹ σ ρ := by
        intro ρ; rw [hinv₀_eq (projH4 z), hinv₀_eq z]; simp only [invStage0Mat4, projH4_idem]
      have hlinI_p : ∀ ρ : Fin 4, linInv4 g₀ g₁ (projH4 z) σ ρ = linInv4 g₀ g₁ z σ ρ := by
        intro ρ; unfold linInv4
        rw [hinv₀_eq (projH4 z), hinv₀_eq z, hg₁_mat (projH4 z), hg₁_mat z]
        simp only [invStage0Mat4, projH4_idem]
      unfold linChristoffel4; simp_rw [hinv_p, hB1_eq, hlinI_p, hB0_eq]
    have hev : (fun z => linChristoffel4 g₀ g₁ z σ r s) =ᶠ[𝓝 w]
        fun z => linChristoffel4 g₀ g₁ (projH4 z) σ r s :=
      Filter.eventually_of_mem (hopen.mem_nhds hw) fun z hz => (hLG_eq z hz).symm
    rw [pderiv4_eq_of_eventuallyEq hev 0,
        pderiv4_comp_projH4_zero (fun y => linChristoffel4 g₀ g₁ y σ r s) w]
  have hRic_1A : ∀ (A : Fin 4), (A = 2 ∨ A = 3) →
      ContDiffOn ℝ smoothOrder (fun z => linRicci4 g₀ g₁ z 1 A) (cylH4 0 2) ∧
      XYJetZeroAt m p₀ (fun z => linRicci4 g₀ g₁ z 1 A) := by
    intro A hA
    have hcd : ContDiffOn ℝ smoothOrder (fun z => linRicci4 g₀ g₁ z 1 A) (cylH4 0 2) := by
      unfold linRicci4 linRiemann4
      exact ContDiffOn.sum fun σ _ =>
        ((contDiffOn_smooth_pderiv4 hopen σ (hlinGam_cd σ A 1)).sub
          (contDiffOn_smooth_pderiv4 hopen A (hlinGam_cd σ σ 1))).add
          (ContDiffOn.sum fun lam _ =>
            ((((hlinGam_cd σ σ lam).mul (hGam₀_cd lam A 1)).add
              ((hGam₀_cd σ σ lam).mul (hlinGam_cd lam A 1))).sub
              ((hlinGam_cd σ A lam).mul (hGam₀_cd lam σ 1))).sub
              ((hGam₀_cd σ A lam).mul (hlinGam_cd lam σ 1)))
    refine ⟨hcd, ?_⟩
    unfold linRicci4 linRiemann4
    refine hxy_sum4 _ (fun σ =>
      ((contDiffOn_smooth_pderiv4 hopen σ (hlinGam_cd σ A 1)).sub
        (contDiffOn_smooth_pderiv4 hopen A (hlinGam_cd σ σ 1))).add
        (ContDiffOn.sum fun lam _ =>
          ((((hlinGam_cd σ σ lam).mul (hGam₀_cd lam A 1)).add
            ((hGam₀_cd σ σ lam).mul (hlinGam_cd lam A 1))).sub
            ((hlinGam_cd σ A lam).mul (hGam₀_cd lam σ 1))).sub
            ((hGam₀_cd σ A lam).mul (hlinGam_cd lam σ 1)))) fun σ => ?_
    have hp1 : XYJetZeroAt m p₀ (pderiv4 σ (fun z => linChristoffel4 g₀ g₁ z σ A 1)) := by
      fin_cases σ <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
      · exact (XYJetZeroAt.zero m p₀).congr_on hp₀ fun w hw => (hlinGam_indep0 0 A 1 hw).symm
      · exact (hlinGam_xy 1 A 1).pderiv4_one hp₀ (hlinGam_cd 1 A 1)
      · exact (hlinGam_1_up 2 A (Or.inr (Or.inr ⟨Or.inl rfl, hA⟩))).2.1
      · exact (hlinGam_1_up 3 A (Or.inr (Or.inr ⟨Or.inr rfl, hA⟩))).2.2
    have hp2 : XYJetZeroAt m p₀ (pderiv4 A (fun z => linChristoffel4 g₀ g₁ z σ σ 1)) := by
      have hup : XYJetZeroAt (m + 1) p₀ (fun z => linChristoffel4 g₀ g₁ z σ σ 1) := by
        fin_cases σ <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
        · exact hlinGam_1_up 0 0 (Or.inl ⟨rfl, rfl⟩)
        · exact hlinGam_1_up 1 1 (Or.inr (Or.inl ⟨rfl, rfl⟩))
        · exact hlinGam_1_up 2 2 (Or.inr (Or.inr ⟨Or.inl rfl, Or.inl rfl⟩))
        · exact hlinGam_1_up 3 3 (Or.inr (Or.inr ⟨Or.inr rfl, Or.inr rfl⟩))
      rcases hA with rfl | rfl
      · exact hup.2.1
      · exact hup.2.2
    have hd_sub := hp1.sub hp₀
      (contDiffOn_smooth_pderiv4 hopen σ (hlinGam_cd σ A 1))
      (contDiffOn_smooth_pderiv4 hopen A (hlinGam_cd σ σ 1)) hp2
    have mul_r : ∀ {F G : Vec4 → ℝ},
        ContDiffOn ℝ smoothOrder F (cylH4 0 2) → ContDiffOn ℝ smoothOrder G (cylH4 0 2) →
        XYJetZeroAt m p₀ F → XYJetZeroAt m p₀ (fun z => F z * G z) := by
      intro F G hF hG hFz
      have hc : (fun z => F z * G z) = fun z => G z * F z := by ext z; ring
      rw [hc]; exact hFz.mul hp₀ hG hF
    have hquad := hxy_sum4 _ (fun lam =>
        ((((hlinGam_cd σ σ lam).mul (hGam₀_cd lam A 1)).add
          ((hGam₀_cd σ σ lam).mul (hlinGam_cd lam A 1))).sub
          ((hlinGam_cd σ A lam).mul (hGam₀_cd lam σ 1))).sub
          ((hGam₀_cd σ A lam).mul (hlinGam_cd lam σ 1))) fun lam =>
      (((mul_r (hlinGam_cd σ σ lam) (hGam₀_cd lam A 1) (hlinGam_xy σ σ lam)).add hp₀
        ((hlinGam_cd σ σ lam).mul (hGam₀_cd lam A 1))
        ((hGam₀_cd σ σ lam).mul (hlinGam_cd lam A 1))
        ((hlinGam_xy lam A 1).mul hp₀ (hGam₀_cd σ σ lam) (hlinGam_cd lam A 1))).sub hp₀
        (((hlinGam_cd σ σ lam).mul (hGam₀_cd lam A 1)).add
          ((hGam₀_cd σ σ lam).mul (hlinGam_cd lam A 1)))
        ((hlinGam_cd σ A lam).mul (hGam₀_cd lam σ 1))
        (mul_r (hlinGam_cd σ A lam) (hGam₀_cd lam σ 1) (hlinGam_xy σ A lam))).sub hp₀
        ((((hlinGam_cd σ σ lam).mul (hGam₀_cd lam A 1)).add
          ((hGam₀_cd σ σ lam).mul (hlinGam_cd lam A 1))).sub
          ((hlinGam_cd σ A lam).mul (hGam₀_cd lam σ 1)))
        ((hGam₀_cd σ A lam).mul (hlinGam_cd lam σ 1))
        ((hlinGam_xy lam σ 1).mul hp₀ (hGam₀_cd σ A lam) (hlinGam_cd lam σ 1))
    exact hd_sub.add hp₀
      ((contDiffOn_smooth_pderiv4 hopen σ (hlinGam_cd σ A 1)).sub
        (contDiffOn_smooth_pderiv4 hopen A (hlinGam_cd σ σ 1)))
      (ContDiffOn.sum fun lam _ =>
        ((((hlinGam_cd σ σ lam).mul (hGam₀_cd lam A 1)).add
          ((hGam₀_cd σ σ lam).mul (hlinGam_cd lam A 1))).sub
          ((hlinGam_cd σ A lam).mul (hGam₀_cd lam σ 1))).sub
          ((hGam₀_cd σ A lam).mul (hlinGam_cd lam σ 1))) hquad
  -- Assemble `(linStage1Step μ_div b hb c δJ₀).b12` and `.b13`:
  have hΩ_ne : ∀ z ∈ cylH4 0 2, J_bg.Ω₀ z ≠ 0 := fun _ _ => ne_of_gt (collarOmega0_pos _ _ _)
  have hΔ_cd : ContDiffOn ℝ smoothOrder
      (fun z => J_bg.g22 z * J_bg.g33 z - (J_bg.g23 z) ^ 2) (cylH4 0 2) :=
    (hbg_22.mul hbg_33).sub (hbg_23.pow 2)
  have hΔp_ne : ∀ z ∈ cylH4 0 2,
      J_bg.g22 (projH4 z) * J_bg.g33 (projH4 z) - (J_bg.g23 (projH4 z)) ^ 2 ≠ 0 :=
    fun z _ => hJ₀_Δ_ne z
  have hquot_cd : ContDiffOn ℝ smoothOrder (fun w => 2 * δJ₀.Ω₀ w / J_bg.Ω₀ w) (cylH4 0 2) :=
    (contDiffOn_const.mul hδ_Ω).div hbg_Ω hΩ_ne
  have hquot_xy : XYJetZeroAt m p₀
      (fun z => pderiv4 1 (fun w => 2 * δJ₀.Ω₀ w / J_bg.Ω₀ w) (projH4 z)) := by
    have hrew : (fun w => 2 * δJ₀.Ω₀ w / J_bg.Ω₀ w) =
        fun w => (2 / J_bg.Ω₀ w) * δJ₀.Ω₀ w := by ext w; ring
    have hq_xy : XYJetZeroAt m p₀ (fun w => 2 * δJ₀.Ω₀ w / J_bg.Ω₀ w) := by
      rw [hrew]
      exact (hΩ.of_le (Nat.le_succ m)).mul hp₀ (contDiffOn_const.div hbg_Ω hΩ_ne) hδ_Ω
    exact (hq_xy.pderiv4_one hp₀ hquot_cd).comp_projH4 hp₀
      (contDiffOn_smooth_pderiv4 hopen 1 hquot_cd)
  have hdg22_xy := ((hg22.of_le (Nat.le_succ m)).pderiv4_one hp₀ hδ_22).comp_projH4 hp₀
    (contDiffOn_smooth_pderiv4 hopen 1 hδ_22)
  have hdg23_xy := ((hg23.of_le (Nat.le_succ m)).pderiv4_one hp₀ hδ_23).comp_projH4 hp₀
    (contDiffOn_smooth_pderiv4 hopen 1 hδ_23)
  have hdg33_xy := ((hg33.of_le (Nat.le_succ m)).pderiv4_one hp₀ hδ_33).comp_projH4 hp₀
    (contDiffOn_smooth_pderiv4 hopen 1 hδ_33)
  have hdg22_cd := hp (contDiffOn_smooth_pderiv4 hopen 1 hδ_22)
  have hdg23_cd := hp (contDiffOn_smooth_pderiv4 hopen 1 hδ_23)
  have hdg33_cd := hp (contDiffOn_smooth_pderiv4 hopen 1 hδ_33)
  have hc2 : ContDiffOn ℝ smoothOrder (fun _ : Vec4 => (2 : ℝ)) (cylH4 0 2) := contDiffOn_const
  have hc4 : ContDiffOn ℝ smoothOrder (fun _ : Vec4 => (4 : ℝ)) (cylH4 0 2) := contDiffOn_const
  have hc8 : ContDiffOn ℝ smoothOrder (fun _ : Vec4 => (8 : ℝ)) (cylH4 0 2) := contDiffOn_const
  have htr_num_cd := (((hp hbg_33).mul hdg22_cd).add ((hp hbg_22).mul hdg33_cd)).sub
    ((hc2.mul (hp hbg_23)).mul hdg23_cd)
  have htr_num_xy :=
    (((hdg22_xy.mul hp₀ (hp hbg_33) hdg22_cd).add hp₀
      ((hp hbg_33).mul hdg22_cd) ((hp hbg_22).mul hdg33_cd)
      (hdg33_xy.mul hp₀ (hp hbg_22) hdg33_cd)).sub hp₀
      (((hp hbg_33).mul hdg22_cd).add ((hp hbg_22).mul hdg33_cd))
      ((hc2.mul (hp hbg_23)).mul hdg23_cd)
      (hdg23_xy.mul hp₀ (hc2.mul (hp hbg_23)) hdg23_cd))
  have hinv2Δ_cd : ContDiffOn ℝ smoothOrder
      (fun z => (2 * (J_bg.g22 (projH4 z) * J_bg.g33 (projH4 z) - (J_bg.g23 (projH4 z)) ^ 2))⁻¹)
      (cylH4 0 2) :=
    (hc2.mul (hp hΔ_cd)).inv fun z hz => mul_ne_zero two_ne_zero (hΔp_ne z hz)
  have hdrift_cd := (hp (contDiffOn_smooth_pderiv4 hopen 1 hquot_cd)).sub
    (hinv2Δ_cd.mul htr_num_cd)
  have hdrift_xy := hquot_xy.sub hp₀ (hp (contDiffOn_smooth_pderiv4 hopen 1 hquot_cd))
    (hinv2Δ_cd.mul htr_num_cd) (htr_num_xy.mul hp₀ hinv2Δ_cd htr_num_cd)
  have hric0_cd : ∀ A : Fin 4,
      ContDiffOn ℝ smoothOrder (fun z => ricci4 g₀ (projH4 z) 1 A) (cylH4 0 2) := fun A =>
    contDiffOn_smooth_of_forall_nat fun k =>
      contDiffOn_ricci4_jet_projH4 k
        (((unitKerrVacJet_forall_nat_cd b hb c k).toStage0).of_le (by omega))
        (fun _ _ => collarOmega0_pos _ _ _)
        (fun w _ => by
          dsimp [J₀, J_bg, DoubleNullJetData4.toStage0, unitKerrVacJet, doubleNullCubicCollarJet4]
          rw [(unitKerrSlice_collarG_eq b (le_of_lt hb) c w).1]
          exact unitKerrHorG22_pos b _)
        (fun w _ => by
          obtain ⟨e1, e2, e3⟩ := unitKerrSlice_collarG_eq b (le_of_lt hb) c w
          dsimp [J₀, J_bg, DoubleNullJetData4.toStage0, unitKerrVacJet, doubleNullCubicCollarJet4]
          rw [e1, e2, e3, unitKerrHor_det_eq]; exact unitKerrHorDet_pos b _) 1 A
  have hq_mk : ∀ (A : Fin 4), (A = 2 ∨ A = 3) →
      ∀ {P_bg b1a b1b : Vec4 → ℝ} {δga δgb : Vec4 → ℝ},
        ContDiffOn ℝ smoothOrder P_bg (cylH4 0 2) →
        ContDiffOn ℝ smoothOrder b1a (cylH4 0 2) →
        ContDiffOn ℝ smoothOrder b1b (cylH4 0 2) →
        ContDiffOn ℝ smoothOrder δga (cylH4 0 2) →
        ContDiffOn ℝ smoothOrder δgb (cylH4 0 2) →
        XYJetZeroAt m p₀ δga → XYJetZeroAt m p₀ δgb →
        ContDiffOn ℝ smoothOrder
          (fun z =>
            let p := projH4 z
            ((pderiv4 1 (fun w => 2 * δJ₀.Ω₀ w / J_bg.Ω₀ w) p -
                (J_bg.g33 p * pderiv4 1 δJ₀.g22 p + J_bg.g22 p * pderiv4 1 δJ₀.g33 p -
                  2 * J_bg.g23 p * pderiv4 1 δJ₀.g23 p) /
                (2 * (J_bg.g22 p * J_bg.g33 p - (J_bg.g23 p) ^ 2))) * P_bg p -
              4 * (J_bg.Ω₀ p) ^ 2 * linRicci4 g₀ g₁ p 1 A -
              8 * J_bg.Ω₀ p * δJ₀.Ω₀ p * ricci4 g₀ p 1 A) / μ_div +
            δga p * b1a p + δgb p * b1b p) (cylH4 0 2) ∧
        XYJetZeroAt m p₀
          (fun z =>
            let p := projH4 z
            ((pderiv4 1 (fun w => 2 * δJ₀.Ω₀ w / J_bg.Ω₀ w) p -
                (J_bg.g33 p * pderiv4 1 δJ₀.g22 p + J_bg.g22 p * pderiv4 1 δJ₀.g33 p -
                  2 * J_bg.g23 p * pderiv4 1 δJ₀.g23 p) /
                (2 * (J_bg.g22 p * J_bg.g33 p - (J_bg.g23 p) ^ 2))) * P_bg p -
              4 * (J_bg.Ω₀ p) ^ 2 * linRicci4 g₀ g₁ p 1 A -
              8 * J_bg.Ω₀ p * δJ₀.Ω₀ p * ricci4 g₀ p 1 A) / μ_div +
            δga p * b1a p + δgb p * b1b p) := by
    intro A hA P_bg b1a b1b δga δgb hP hb1a hb1b hδga hδgb hxy_a hxy_b
    obtain ⟨hR_cd, hR_xy⟩ := hRic_1A A hA
    have hRp_cd := hp hR_cd
    have hRp_xy := hR_xy.comp_projH4 hp₀ hR_cd
    have h1_cd := (hp hP).mul hdrift_cd
    have h1_xy := hdrift_xy.mul hp₀ (hp hP) hdrift_cd
    have h2_cd := (hc4.mul ((hp hbg_Ω).pow 2)).mul hRp_cd
    have h2_xy := hRp_xy.mul hp₀ (hc4.mul ((hp hbg_Ω).pow 2)) hRp_cd
    have h3_cd := ((hc8.mul (hp hbg_Ω)).mul (hric0_cd A)).mul (hp hδ_Ω)
    have h3_xy := ((hΩ.of_le (Nat.le_succ m)).comp_projH4 hp₀ hδ_Ω).mul hp₀
      ((hc8.mul (hp hbg_Ω)).mul (hric0_cd A)) (hp hδ_Ω)
    have hnum_cd := (h1_cd.sub h2_cd).sub h3_cd
    have hnum_xy := (h1_xy.sub hp₀ h1_cd h2_cd h2_xy).sub hp₀ (h1_cd.sub h2_cd) h3_cd h3_xy
    have hP_part_cd := contDiffOn_const (c := μ_div⁻¹).mul hnum_cd
    have hP_part_xy := hnum_xy.const_mul hp₀ μ_div⁻¹ hnum_cd
    have ha_cd := (hp hb1a).mul (hp hδga)
    have ha_xy := (hxy_a.comp_projH4 hp₀ hδga).mul hp₀ (hp hb1a) (hp hδga)
    have hb_cd := (hp hb1b).mul (hp hδgb)
    have hb_xy := (hxy_b.comp_projH4 hp₀ hδgb).mul hp₀ (hp hb1b) (hp hδgb)
    have htot_cd := (hP_part_cd.add ha_cd).add hb_cd
    have htot_xy := (hP_part_xy.add hp₀ hP_part_cd ha_cd ha_xy).add hp₀
      (hP_part_cd.add ha_cd) hb_cd hb_xy
    have hrew : (fun z =>
          let p := projH4 z
          ((pderiv4 1 (fun w => 2 * δJ₀.Ω₀ w / J_bg.Ω₀ w) p -
              (J_bg.g33 p * pderiv4 1 δJ₀.g22 p + J_bg.g22 p * pderiv4 1 δJ₀.g33 p -
                2 * J_bg.g23 p * pderiv4 1 δJ₀.g23 p) /
              (2 * (J_bg.g22 p * J_bg.g33 p - (J_bg.g23 p) ^ 2))) * P_bg p -
            4 * (J_bg.Ω₀ p) ^ 2 * linRicci4 g₀ g₁ p 1 A -
            8 * J_bg.Ω₀ p * δJ₀.Ω₀ p * ricci4 g₀ p 1 A) / μ_div +
          δga p * b1a p + δgb p * b1b p) =
        fun z =>
          let p := projH4 z
          μ_div⁻¹ * ((P_bg p *
            (pderiv4 1 (fun w => 2 * δJ₀.Ω₀ w / J_bg.Ω₀ w) p -
              (2 * (J_bg.g22 p * J_bg.g33 p - (J_bg.g23 p) ^ 2))⁻¹ *
                (J_bg.g33 p * pderiv4 1 δJ₀.g22 p + J_bg.g22 p * pderiv4 1 δJ₀.g33 p -
                  2 * J_bg.g23 p * pderiv4 1 δJ₀.g23 p)) -
            (4 * (J_bg.Ω₀ p) ^ 2) * linRicci4 g₀ g₁ p 1 A) -
            (8 * J_bg.Ω₀ p * ricci4 g₀ p 1 A) * δJ₀.Ω₀ p) +
          b1a p * δga p + b1b p * δgb p := by
      ext z; dsimp only; ring
    rw [hrew]; exact ⟨htot_cd, htot_xy⟩
  have hP2_bg_cd := ((hbg_22.mul hbg_b12).add (hbg_23.mul hbg_b13)).neg
  have hP3_bg_cd := ((hbg_23.mul hbg_b12).add (hbg_33.mul hbg_b13)).neg
  obtain ⟨hq2_cd, hq2_xy⟩ := hq_mk 2 (Or.inl rfl) hP2_bg_cd hbg_b12 hbg_b13 hδ_22 hδ_23
    (hg22.of_le (Nat.le_succ m)) (hg23.of_le (Nat.le_succ m))
  obtain ⟨hq3_cd, hq3_xy⟩ := hq_mk 3 (Or.inr rfl) hP3_bg_cd hbg_b12 hbg_b13 hδ_23 hδ_33
    (hg23.of_le (Nat.le_succ m)) (hg33.of_le (Nat.le_succ m))
  have hinvΔ_cd : ContDiffOn ℝ smoothOrder
      (fun z => -(J_bg.g22 (projH4 z) * J_bg.g33 (projH4 z) - (J_bg.g23 (projH4 z)) ^ 2)⁻¹)
      (cylH4 0 2) :=
    ((hp hΔ_cd).inv hΔp_ne).neg
  constructor
  · refine (((hq2_xy.mul hp₀ (hp hbg_33) hq2_cd).sub hp₀
      ((hp hbg_33).mul hq2_cd) ((hp hbg_23).mul hq3_cd)
      (hq3_xy.mul hp₀ (hp hbg_23) hq3_cd)).mul hp₀ hinvΔ_cd
      (((hp hbg_33).mul hq2_cd).sub ((hp hbg_23).mul hq3_cd))).congr_on hp₀ fun z _ => ?_
    unfold linStage1Step; dsimp only; ring
  · refine (((hq2_xy.mul hp₀ (hp hbg_23).neg hq2_cd).add hp₀
      ((hp hbg_23).neg.mul hq2_cd) ((hp hbg_22).mul hq3_cd)
      (hq3_xy.mul hp₀ (hp hbg_22) hq3_cd)).mul hp₀ hinvΔ_cd
      (((hp hbg_23).neg.mul hq2_cd).add ((hp hbg_22).mul hq3_cd))).congr_on hp₀ fun z _ => ?_
    unfold linStage1Step; dsimp only; ring

/-- **Fact B (Stage-3 Pure-`K` Jet Locality)**: On a pure-`k` perturbation `δJ_k`
(all fields except `k22, k23, k33` vanish), `linRicci4 J₂ δJ_k · 0 1` differentiates `δJ_k` zero
times in `(X, Y)` along `{u = 0}`, preserving `XYJetZeroAt 0 p₀` and `XYJetZeroAt 1 p₀`. -/
lemma xyJetZeroAt_linStage3Step_kOnly (b : ℝ) (hb : |b| < 1) (c : Bool)
    {p₀ : Pt2} (hp₀ : p₀ ∈ stereoDisk2 4)
    {δJ_k : DoubleNullJetData4} (hδJ_k : JetSmoothOn4 δJ_k)
    (hk_only : δJ_k.Ω₀ = (fun _ => 0) ∧ δJ_k.g22 = (fun _ => 0) ∧ δJ_k.g23 = (fun _ => 0) ∧
      δJ_k.g33 = (fun _ => 0) ∧ δJ_k.b12 = (fun _ => 0) ∧ δJ_k.b13 = (fun _ => 0) ∧
      δJ_k.w1 = (fun _ => 0) ∧ δJ_k.b22 = (fun _ => 0) ∧ δJ_k.b23 = (fun _ => 0) ∧
      δJ_k.h22 = (fun _ => 0) ∧ δJ_k.h23 = (fun _ => 0) ∧ δJ_k.h33 = (fun _ => 0) ∧
      δJ_k.w2 = (fun _ => 0) ∧ δJ_k.b32 = (fun _ => 0) ∧ δJ_k.b33 = (fun _ => 0) ∧
      δJ_k.tau3 = (fun _ => 0)) :
    (XYJetZeroAt 0 p₀ δJ_k.k22 → XYJetZeroAt 0 p₀ δJ_k.k23 → XYJetZeroAt 0 p₀ δJ_k.k33 →
      XYJetZeroAt 0 p₀ (linStage3Step b hb c δJ_k).w1) ∧
    (XYJetZeroAt 1 p₀ δJ_k.k22 → XYJetZeroAt 1 p₀ δJ_k.k23 → XYJetZeroAt 1 p₀ δJ_k.k33 →
      XYJetZeroAt 1 p₀ (linStage3Step b hb c δJ_k).w1) := by
  have hopen := isOpen_cylH4 0 2
  let J₂ := (unitKerrVacJet b hb c).toStage2
  let g₀ := jetDoubleNullMetric4 J₂
  obtain ⟨_, _, _, hst2_f, _⟩ := jetFamilySmoothOn4_unitKerrVacJet b hb c
  obtain ⟨_, _, _, _, hbg_b12, hbg_b13, _⟩ := contDiffOn_unitKerrVacJet_fields b hb c
  obtain ⟨_, _, _, _, _, _, hk22_cd, hk23_cd, hk33_cd, _⟩ := contDiffOn_cylH4_of_jetSmoothOn4 hδJ_k
  obtain ⟨hU_open, hH_mem, hg₀_cd_cyl, hg₀_det, _⟩ := unitKerrStage_domain_and_smooth b hb c J₂
    (fun k => (unitKerrVacJet_forall_nat_cd b hb c k).toStage2) rfl
  have hsub : jetDoubleNullDomain4 0 2 J₂ ⊆ cylH4 0 2 := fun _ hw => hw.1
  have hp : ∀ {f : Vec4 → ℝ}, ContDiffOn ℝ smoothOrder f (cylH4 0 2) →
      ContDiffOn ℝ smoothOrder (fun z => f (projH4 z)) (cylH4 0 2) :=
    fun hf => hf.comp contDiff_projH4.contDiffOn fun _ hw => projH4_mem_cylH4.mpr hw
  have hu : ContDiffOn ℝ smoothOrder (fun z : Vec4 => z 0) (cylH4 0 2) :=
    (coordCLM4 0).contDiff.contDiffOn
  let K_mat : Vec4 → Matrix (Fin 4) (Fin 4) ℝ := fun z =>
    !![0, 0, 0, 0;
       0, 0, 0, 0;
       0, 0, δJ_k.k22 (projH4 z), δJ_k.k23 (projH4 z);
       0, 0, δJ_k.k23 (projH4 z), δJ_k.k33 (projH4 z)]
  let h_k : Sym2Field4 := fun z => (z 0) • K_mat z
  let h_rem : Sym2Field4 := fun z => linJetMetric4 J₂ δJ_k z - h_k z
  have hh_k_cd : ∀ r s : Fin 4, ContDiffOn ℝ smoothOrder (fun z => h_k z r s) (cylH4 0 2) := by
    intro r s
    fin_cases r <;> fin_cases s <;>
      simp only [h_k, K_mat, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, mul_zero]
    all_goals
      first
      | exact contDiffOn_const
      | exact hu.mul (hp hk22_cd)
      | exact hu.mul (hp hk23_cd)
      | exact hu.mul (hp hk33_cd)
  have hh_rem_cd : ∀ r s : Fin 4, ContDiffOn ℝ smoothOrder (fun z => h_rem z r s) (cylH4 0 2) :=
    fun r s => (contDiffOn_linJetMetric4_of_jetSmoothOn4 hst2_f hδJ_k r s).sub (hh_k_cd r s)
  obtain ⟨eΩ, eg22, eg23, eg33, eb12, eb13, ew1, eb22, eb23, eh22, eh23, eh33, ew2, eb32, eb33, etau3⟩ :=
    hk_only
  have hh_rem_jet : ∀ (m : ℕ),
      XYJetZeroAt m p₀ δJ_k.k22 → XYJetZeroAt m p₀ δJ_k.k23 → XYJetZeroAt m p₀ δJ_k.k33 →
      ∀ {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 2) (r s : Fin 4),
        Jet4ZeroAt (m + 2) (mkVec4 0 v p₀.1 p₀.2) (fun z => h_rem z r s) := by
    intro m hk22 hk23 hk33 v hv r s
    let z₀ := mkVec4 0 v p₀.1 p₀.2
    have hz₀ : z₀ ∈ cylH4 0 2 := mkVec4_zero_mem_cylH4 hp₀ hv
    have hz0_u : z₀ 0 = 0 := by simp [z₀]
    have j22 := Jet4ZeroAt.of_xyJetZeroAt_projH4 hp₀ hv hk22_cd hk22
    have j23 := Jet4ZeroAt.of_xyJetZeroAt_projH4 hp₀ hv hk23_cd hk23
    have j33 := Jet4ZeroAt.of_xyJetZeroAt_projH4 hp₀ hv hk33_cd hk33
    have u2_mul : ∀ {A : Vec4 → ℝ}, ContDiffOn ℝ smoothOrder A (cylH4 0 2) →
        Jet4ZeroAt m z₀ A → Jet4ZeroAt (m + 2) z₀ (fun z => z 0 * (z 0 * A z)) :=
      fun hA hjA => (hjA.coord0_mul hopen hz₀ hz0_u hA).coord0_mul hopen hz₀ hz0_u (hu.mul hA)
    have hds2 : (fun z => h_rem z 1 2) =
        fun z => z 0 * (z 0 * (-J₂.b12 (projH4 z) * δJ_k.k22 (projH4 z) +
          (-J₂.b13 (projH4 z)) * δJ_k.k23 (projH4 z))) := by
      ext z; dsimp [h_rem, h_k, K_mat, J₂, DoubleNullJetData4.toStage2, linJetMetric4, jetBeta2, jetBeta3]
      simp [eΩ, eg22, eg23, eg33, eb12, eb13, ew1, eb22, eb23, eh22, eh23, eh33, ew2, eb32, eb33, etau3]
      ring
    have hds3 : (fun z => h_rem z 1 3) =
        fun z => z 0 * (z 0 * (-J₂.b12 (projH4 z) * δJ_k.k23 (projH4 z) +
          (-J₂.b13 (projH4 z)) * δJ_k.k33 (projH4 z))) := by
      ext z; dsimp [h_rem, h_k, K_mat, J₂, DoubleNullJetData4.toStage2, linJetMetric4, jetBeta2, jetBeta3]
      simp [eΩ, eg22, eg23, eg33, eb12, eb13, ew1, eb22, eb23, eh22, eh23, eh33, ew2, eb32, eb33, etau3]
      ring
    have hdg11 : (fun z => h_rem z 1 1) =
        fun z => z 0 * (z 0 * ((z 0 * (J₂.b12 (projH4 z)) ^ 2) * δJ_k.k22 (projH4 z) +
          ((2 * z 0 * J₂.b12 (projH4 z) * J₂.b13 (projH4 z)) * δJ_k.k23 (projH4 z) +
           (z 0 * (J₂.b13 (projH4 z)) ^ 2) * δJ_k.k33 (projH4 z)))) := by
      ext z; dsimp [h_rem, h_k, K_mat, J₂, DoubleNullJetData4.toStage2, linJetMetric4, jetBeta2, jetBeta3]
      simp [eΩ, eg22, eg23, eg33, eb12, eb13, ew1, eb22, eb23, eh22, eh23, eh33, ew2, eb32, eb33, etau3]
      ring
    have hsym_rem : ∀ a d : Fin 4, (fun z => h_rem z a d) = (fun z => h_rem z d a) := by
      intro a d; ext z
      have hs1 := (isSymm_linJetMetric4 J₂ δJ_k z).apply d a
      have hs2 : h_k z a d = h_k z d a := by fin_cases a <;> fin_cases d <;> rfl
      dsimp [h_rem]; rw [hs1, hs2]
    have hzero_other : ∀ a d : Fin 4,
        (a ≠ 1 ∧ d ≠ 1) → (fun z => h_rem z a d) = fun _ => 0 := by
      intro a d ⟨ha, hd⟩; ext z
      fin_cases a <;> fin_cases d <;> try contradiction
      all_goals
        dsimp [h_rem, h_k, K_mat, linJetMetric4, jetBeta2, jetBeta3]
        simp [eΩ, eg22, eg23, eg33, eb12, eb13, ew1, eb22, eb23, eh22, eh23, eh33, ew2, eb32, eb33, etau3]
    have hds2_j : Jet4ZeroAt (m + 2) z₀ (fun z => h_rem z 1 2) := by
      rw [hds2]
      exact u2_mul (((hp hbg_b12).neg.mul (hp hk22_cd)).add ((hp hbg_b13).neg.mul (hp hk23_cd)))
        ((Jet4ZeroAt.mul hopen hz₀ (hp hbg_b12).neg (hp hk22_cd) j22).add hopen hz₀
          ((hp hbg_b12).neg.mul (hp hk22_cd)) ((hp hbg_b13).neg.mul (hp hk23_cd))
          (Jet4ZeroAt.mul hopen hz₀ (hp hbg_b13).neg (hp hk23_cd) j23))
    have hds3_j : Jet4ZeroAt (m + 2) z₀ (fun z => h_rem z 1 3) := by
      rw [hds3]
      exact u2_mul (((hp hbg_b12).neg.mul (hp hk23_cd)).add ((hp hbg_b13).neg.mul (hp hk33_cd)))
        ((Jet4ZeroAt.mul hopen hz₀ (hp hbg_b12).neg (hp hk23_cd) j23).add hopen hz₀
          ((hp hbg_b12).neg.mul (hp hk23_cd)) ((hp hbg_b13).neg.mul (hp hk33_cd))
          (Jet4ZeroAt.mul hopen hz₀ (hp hbg_b13).neg (hp hk33_cd) j33))
    have hdg11_j : Jet4ZeroAt (m + 2) z₀ (fun z => h_rem z 1 1) := by
      rw [hdg11]
      have hc2 : ContDiffOn ℝ smoothOrder (fun _ : Vec4 => (2 : ℝ)) (cylH4 0 2) := contDiffOn_const
      have c1 := hu.mul ((hp hbg_b12).pow 2)
      have c2 := ((hc2.mul hu).mul (hp hbg_b12)).mul (hp hbg_b13)
      have c3 := hu.mul ((hp hbg_b13).pow 2)
      exact u2_mul ((c1.mul (hp hk22_cd)).add ((c2.mul (hp hk23_cd)).add (c3.mul (hp hk33_cd))))
        ((Jet4ZeroAt.mul hopen hz₀ c1 (hp hk22_cd) j22).add hopen hz₀ (c1.mul (hp hk22_cd))
          ((c2.mul (hp hk23_cd)).add (c3.mul (hp hk33_cd)))
          ((Jet4ZeroAt.mul hopen hz₀ c2 (hp hk23_cd) j23).add hopen hz₀
            (c2.mul (hp hk23_cd)) (c3.mul (hp hk33_cd))
            (Jet4ZeroAt.mul hopen hz₀ c3 (hp hk33_cd) j33)))
    fin_cases r <;> fin_cases s <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
    · rw [hzero_other 0 0 ⟨by decide, by decide⟩]; exact Jet4ZeroAt.zero _ _
    · rw [hsym_rem 0 1, show (fun z => h_rem z 1 0) = fun _ => 0 by
        ext z; dsimp [h_rem, h_k, K_mat, linJetMetric4]; simp [eΩ, ew1, ew2]]
      exact Jet4ZeroAt.zero _ _
    · rw [hzero_other 0 2 ⟨by decide, by decide⟩]; exact Jet4ZeroAt.zero _ _
    · rw [hzero_other 0 3 ⟨by decide, by decide⟩]; exact Jet4ZeroAt.zero _ _
    · rw [show (fun z => h_rem z 1 0) = fun _ => 0 by
        ext z; dsimp [h_rem, h_k, K_mat, linJetMetric4]; simp [eΩ, ew1, ew2]]
      exact Jet4ZeroAt.zero _ _
    · exact hdg11_j
    · exact hds2_j
    · exact hds3_j
    · rw [hzero_other 2 0 ⟨by decide, by decide⟩]; exact Jet4ZeroAt.zero _ _
    · rw [hsym_rem 2 1]; exact hds2_j
    · rw [hzero_other 2 2 ⟨by decide, by decide⟩]; exact Jet4ZeroAt.zero _ _
    · rw [hzero_other 2 3 ⟨by decide, by decide⟩]; exact Jet4ZeroAt.zero _ _
    · rw [hzero_other 3 0 ⟨by decide, by decide⟩]; exact Jet4ZeroAt.zero _ _
    · rw [hsym_rem 3 1]; exact hds3_j
    · rw [hzero_other 3 2 ⟨by decide, by decide⟩]; exact Jet4ZeroAt.zero _ _
    · rw [hzero_other 3 3 ⟨by decide, by decide⟩]; exact Jet4ZeroAt.zero _ _
  -- Exact `christoffelB4 h_k` formulas along `0`:
  have hB_hk_10 : ∀ ρ : Fin 4, (fun z => christoffelB4 h_k z ρ 1 0) = fun _ => 0 := by
    intro ρ; ext z; unfold christoffelB4
    have h0ρ : (fun y => h_k y 0 ρ) = fun _ => 0 := by fin_cases ρ <;> (ext y; simp [h_k, K_mat])
    have h1ρ : (fun y => h_k y 1 ρ) = fun _ => 0 := by fin_cases ρ <;> (ext y; simp [h_k, K_mat])
    have h10 : (fun y => h_k y 1 0) = fun _ => 0 := by ext y; simp [h_k, K_mat]
    rw [h0ρ, h1ρ, h10, pderiv4_const, pderiv4_const, pderiv4_const]; ring
  have hB_hk_σ0 : ∀ σ ρ : Fin 4,
      EqOn (fun z => christoffelB4 h_k z ρ σ 0) (fun z => K_mat z σ ρ) (cylH4 0 2) := by
    intro σ ρ z hz; dsimp only; unfold christoffelB4
    have h0ρ : (fun y => h_k y 0 ρ) = fun _ => 0 := by fin_cases ρ <;> (ext y; simp [h_k, K_mat])
    have hσ0 : (fun y => h_k y σ 0) = fun _ => 0 := by fin_cases σ <;> (ext y; simp [h_k, K_mat])
    rw [h0ρ, hσ0, pderiv4_const, pderiv4_const, zero_add, sub_zero]
    have hline : HasDerivAt (fun s : ℝ => h_k (z + s • basisVec4 0) σ ρ) (K_mat z σ ρ) 0 := by
      have hfn_s : (fun s : ℝ => h_k (z + s • basisVec4 0) σ ρ) =
          fun s : ℝ => (z 0 + id s) * K_mat z σ ρ := by
        ext s
        have hp_s : projH4 (z + s • basisVec4 0) = projH4 z := by
          ext i; fin_cases i <;> simp [projH4_eq_mkVec4, basisVec4_apply]
        dsimp [h_k, K_mat, id]; rw [hp_s]; simp [basisVec4_apply]
      rw [hfn_s]
      exact ((((hasDerivAt_id (0 : ℝ)).const_add (z 0)).mul_const (K_mat z σ ρ))).congr_deriv
        (by ring)
    exact pderiv4_eq_of_hasDerivAt
      (((hh_k_cd σ ρ).contDiffAt (hopen.mem_nhds hz)).differentiableAt (by simp [smoothOrder])) hline
  have hK_cd : ∀ σ ρ : Fin 4, ContDiffOn ℝ smoothOrder (fun z => K_mat z σ ρ) (cylH4 0 2) := by
    intro σ ρ
    fin_cases σ <;> fin_cases ρ <;>
      simp only [K_mat, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    all_goals
      first | exact contDiffOn_const | exact hp hk22_cd | exact hp hk23_cd | exact hp hk33_cd
  have hK_xy : ∀ (m : ℕ),
      XYJetZeroAt m p₀ δJ_k.k22 → XYJetZeroAt m p₀ δJ_k.k23 → XYJetZeroAt m p₀ δJ_k.k33 →
      ∀ σ ρ : Fin 4, XYJetZeroAt m p₀ (fun z => K_mat z σ ρ) := by
    intro m hk22 hk23 hk33 σ ρ
    fin_cases σ <;> fin_cases ρ <;>
      simp only [K_mat, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    all_goals
      first
      | exact XYJetZeroAt.zero _ _
      | exact hk22.comp_projH4 hp₀ hk22_cd
      | exact hk23.comp_projH4 hp₀ hk23_cd
      | exact hk33.comp_projH4 hp₀ hk33_cd
  have hsplit_fn : linJetMetric4 J₂ δJ_k = fun w => h_k w + h_rem w := by
    ext w r s; dsimp [h_rem]; ring
  have h4le : (4 : WithTop ℕ∞) ≤ smoothOrder := WithTop.coe_le_coe.mpr le_top
  have h3le : (3 : WithTop ℕ∞) ≤ smoothOrder := WithTop.coe_le_coe.mpr le_top
  have h2le : (2 : WithTop ℕ∞) ≤ smoothOrder := WithTop.coe_le_coe.mpr le_top
  have hric_split := (linRicci4_and_pderiv4_linear_on hU_open
    (fun r s => ((hg₀_cd_cyl r s).of_le h4le).mono hsub) hg₀_det
    (fun r s => ((hh_k_cd r s).of_le h4le).mono hsub)
    (fun r s => ((hh_rem_cd r s).of_le h4le).mono hsub))
  have hhk_zero_v : ∀ {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 2),
      XYJetZeroAt 0 p₀ δJ_k.k22 → XYJetZeroAt 0 p₀ δJ_k.k23 → XYJetZeroAt 0 p₀ δJ_k.k33 →
      linRicci4 g₀ h_k (mkVec4 0 v p₀.1 p₀.2) 0 1 = 0 := by
    intro v hv hk22 hk23 hk33
    let z₀ := mkVec4 0 v p₀.1 p₀.2
    have hz₀_cyl : z₀ ∈ cylH4 0 2 := mkVec4_zero_mem_cylH4 hp₀ hv
    have hz₀_dom : z₀ ∈ jetDoubleNullDomain4 0 2 J₂ := hH_mem z₀ hz₀_cyl (by simp [z₀])
    have hjet1 : ∀ r s : Fin 4, Jet4ZeroAt 1 z₀ (fun z => h_k z r s) := fun r s =>
      (Jet4ZeroAt.of_xyJetZeroAt_projH4 hp₀ hv (hK_cd r s)
        (hK_xy 0 hk22 hk23 hk33 r s)).congr_on hopen hz₀_cyl
        (fun w _ => by dsimp [K_mat]; rw [projH4_idem])
        |>.coord0_mul hopen hz₀_cyl (by simp [z₀]) (hK_cd r s)
    rw [linRicci4_of_jet1_zero
      (fun r s => ((hg₀_cd_cyl r s).of_le h2le).contDiffAt (hopen.mem_nhds hz₀_cyl))
      (isUnit_iff_ne_zero.mpr (hg₀_det z₀ hz₀_dom))
      (fun r s => ((hh_k_cd r s).of_le h2le).contDiffAt (hopen.mem_nhds hz₀_cyl))
      (fun r s => (hjet1 r s).1) (fun k r s => (hjet1 r s).2 k) 0 1]
    suffices hs0 : (∑ σ : Fin 4, ∑ ρ : Fin 4, (g₀ z₀)⁻¹ σ ρ *
        (pderiv4 σ (fun z => christoffelB4 h_k z ρ 1 0) z₀ -
         pderiv4 1 (fun z => christoffelB4 h_k z ρ σ 0) z₀)) = 0 by rw [hs0, mul_zero]
    refine Finset.sum_eq_zero fun σ _ => Finset.sum_eq_zero fun ρ _ => ?_
    rw [hB_hk_10 ρ, pderiv4_const,
        pderiv4_eq_of_eventuallyEq
          (Filter.eventually_of_mem (hopen.mem_nhds hz₀_cyl) fun w hw => hB_hk_σ0 σ ρ hw) 1,
        ((hK_xy 0 hk22 hk23 hk33 σ ρ).pderiv4_one hp₀ (hK_cd σ ρ)) v hv]
    ring
  refine ⟨fun hk22 hk23 hk33 v hv => ?_, fun hk22 hk23 hk33 => ?_⟩
  · let z₀ := mkVec4 0 v p₀.1 p₀.2
    have hz₀_cyl : z₀ ∈ cylH4 0 2 := mkVec4_zero_mem_cylH4 hp₀ hv
    have hz₀_dom : z₀ ∈ jetDoubleNullDomain4 0 2 J₂ := hH_mem z₀ hz₀_cyl (by simp [z₀])
    have hpz₀ : projH4 z₀ = z₀ := projH4_eq_self (by simp [z₀])
    have hrem0 : linRicci4 g₀ h_rem z₀ 0 1 = 0 :=
      Jet4ZeroAt.linRicci4 hU_open hz₀_dom
        (fun r s => (hg₀_cd_cyl r s).mono hsub) hg₀_det
        (fun r s => (hh_rem_cd r s).mono hsub)
        (hh_rem_jet 0 hk22 hk23 hk33 hv) 0 1
    change ((1 / 2 : ℝ) * linRicci4 g₀ (linJetMetric4 J₂ δJ_k) (projH4 z₀) 0 1 -
        0 * δJ_k.Ω₀ (projH4 z₀)) / (-unitKerrKappa b) = 0
    rw [hpz₀, eΩ, mul_zero, sub_zero, hsplit_fn, hric_split.1 z₀ hz₀_dom 0 1,
        hhk_zero_v hv hk22 hk23 hk33, hrem0]
    ring
  · have hw1_eq : EqOn (linStage3Step b hb c δJ_k).w1
        (fun z => ((1 / 2 : ℝ) / (-unitKerrKappa b)) * linRicci4 g₀ (linJetMetric4 J₂ δJ_k) (projH4 z) 0 1)
        (cylH4 0 2) := fun z _ => by
      unfold linStage3Step; dsimp only; rw [eΩ]; ring
    refine (xyJetZeroAt_one_of_forall_jet4ZeroAt_one fun v hv => ?_).congr_on hp₀ fun w hw =>
      (hw1_eq hw).symm
    let z₀ := mkVec4 0 v p₀.1 p₀.2
    have hz₀_cyl : z₀ ∈ cylH4 0 2 := mkVec4_zero_mem_cylH4 hp₀ hv
    have hz₀_dom : z₀ ∈ jetDoubleNullDomain4 0 2 J₂ := hH_mem z₀ hz₀_cyl (by simp [z₀])
    have hrem1 : Jet4ZeroAt 1 z₀ (fun z => linRicci4 g₀ h_rem z 0 1) :=
      Jet4ZeroAt.linRicci4 hU_open hz₀_dom
        (fun r s => (hg₀_cd_cyl r s).mono hsub) hg₀_det
        (fun r s => (hh_rem_cd r s).mono hsub)
        (hh_rem_jet 1 hk22 hk23 hk33 hv) 0 1
    have hjet2_hk : ∀ r s : Fin 4, Jet4ZeroAt 2 z₀ (fun z => h_k z r s) := fun r s =>
      (Jet4ZeroAt.of_xyJetZeroAt_projH4 hp₀ hv (hK_cd r s)
        (hK_xy 1 hk22 hk23 hk33 r s)).congr_on hopen hz₀_cyl
        (fun w _ => by dsimp [K_mat]; rw [projH4_idem])
        |>.coord0_mul hopen hz₀_cyl (by simp [z₀]) (hK_cd r s)
    have hhk_pderiv : ∀ k : Fin 4, k ≠ 0 →
        pderiv4 k (fun z => linRicci4 g₀ h_k z 0 1) z₀ = 0 := by
      intro k hk_ne
      rw [pderiv4_linRicci4_of_jet2_zero
        (fun r s => ((hg₀_cd_cyl r s).of_le h3le).contDiffAt (hopen.mem_nhds hz₀_cyl))
        (isUnit_iff_ne_zero.mpr (hg₀_det z₀ hz₀_dom))
        (fun r s => ((hh_k_cd r s).of_le h3le).contDiffAt (hopen.mem_nhds hz₀_cyl))
        (fun r s => (hjet2_hk r s).1.1)
        (fun m r s => (hjet2_hk r s).1.2 m)
        (fun l m r s => ((hjet2_hk r s).2 m).2 l) k 0 1]
      suffices hs0 : (∑ σ : Fin 4, ∑ ρ : Fin 4, (g₀ z₀)⁻¹ σ ρ *
          (pderiv4 k (pderiv4 σ (fun z => christoffelB4 h_k z ρ 1 0)) z₀ -
           pderiv4 k (pderiv4 1 (fun z => christoffelB4 h_k z ρ σ 0)) z₀)) = 0 by rw [hs0, mul_zero]
      refine Finset.sum_eq_zero fun σ _ => Finset.sum_eq_zero fun ρ _ => ?_
      have h0_10 : pderiv4 σ (fun z => christoffelB4 h_k z ρ 1 0) = fun _ => 0 := by
        rw [hB_hk_10 ρ]; ext w; exact pderiv4_const σ 0 w
      have hev_p1 : pderiv4 1 (fun z => christoffelB4 h_k z ρ σ 0) =ᶠ[𝓝 z₀]
          pderiv4 1 (fun z => K_mat z σ ρ) := by
        filter_upwards [hopen.mem_nhds hz₀_cyl] with w hw
        exact pderiv4_eq_of_eventuallyEq
          (Filter.eventually_of_mem (hopen.mem_nhds hw) fun y hy => hB_hk_σ0 σ ρ hy) 1
      have hK1_xy : XYJetZeroAt 1 p₀ (pderiv4 1 (fun z => K_mat z σ ρ)) :=
        (hK_xy 1 hk22 hk23 hk33 σ ρ).pderiv4_one hp₀ (hK_cd σ ρ)
      have hK1_k0 : pderiv4 k (pderiv4 1 (fun z => K_mat z σ ρ)) z₀ = 0 := by
        fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
        · exact absurd rfl hk_ne
        · exact (hK1_xy.pderiv4_one hp₀ (contDiffOn_smooth_pderiv4 hopen 1 (hK_cd σ ρ))).1 v hv
        · exact hK1_xy.2.1 v hv
        · exact hK1_xy.2.2 v hv
      rw [h0_10, pderiv4_const, pderiv4_eq_of_eventuallyEq hev_p1 k, hK1_k0]; ring
    have hsum_val : linRicci4 g₀ (linJetMetric4 J₂ δJ_k) z₀ 0 1 = 0 := by
      have hrem1_0 : linRicci4 (jetDoubleNullMetric4 J₂) h_rem z₀ 0 1 = 0 := hrem1.1
      rw [hsplit_fn, hric_split.1 z₀ hz₀_dom 0 1,
          hhk_zero_v hv (hk22.of_le (by omega)) (hk23.of_le (by omega)) (hk33.of_le (by omega)),
          hrem1_0, add_zero]
    have hsum_pk : ∀ k : Fin 4, k ≠ 0 →
        pderiv4 k (fun z => linRicci4 g₀ (linJetMetric4 J₂ δJ_k) z 0 1) z₀ = 0 := by
      intro k hk_ne
      rw [hsplit_fn, hric_split.2.2.1 z₀ hz₀_dom k 0 1, hhk_pderiv k hk_ne, hrem1.2 k, add_zero]
    have hRp_cd : ContDiffOn ℝ smoothOrder
        (fun z => linRicci4 g₀ (linJetMetric4 J₂ δJ_k) (projH4 z) 0 1) (cylH4 0 2) :=
      (contDiffOn_stage_linRicci_projH4_of_jetSmoothOn4 b hb c J₂
        (fun k => (unitKerrVacJet_forall_nat_cd b hb c k).toStage2) rfl hst2_f hδJ_k).1 0 1
    -- Differentiability of `linRicci4 g₀ (linJetMetric4 J₂ δJ_k) · 0 1` at `z₀ = projH4 z₀`:
    have hR_diff : DifferentiableAt ℝ
        (fun z => linRicci4 g₀ (linJetMetric4 J₂ δJ_k) z 0 1) (projH4 z₀) := by
      have hpz₀ : projH4 z₀ = z₀ := projH4_eq_self (by simp [z₀])
      rw [hpz₀]
      -- `linRicci4` is `C^∞` on `U_open`:
      have hW_dom : IsOpen ((Set.univ : Set Pt2) ×ˢ jetDoubleNullDomain4 0 2 J₂) :=
        isOpen_univ.prod hU_open
      have h1 := (contDiffOn_uncurry_linRicci4 (W := Set.univ ×ˢ jetDoubleNullDomain4 0 2 J₂)
        (g₀ := g₀) (g₁ := fun (_ : Pt2) => linJetMetric4 J₂ δJ_k) hW_dom
        (fun r s => (hg₀_cd_cyl r s).comp contDiff_snd.contDiffOn fun _ hq => hq.2.1)
        (fun _ hq => hg₀_det _ hq.2)
        (fun r s => (contDiffOn_uncurry_linJetMetric4 (J₀ := J₂) (δJ := fun _ => δJ_k) hst2_f hδJ_k r s).mono
          fun _ hq => ⟨trivial, hq.2.1⟩)).1 0 1
      have h2 : ContDiffOn ℝ smoothOrder
          (fun z => linRicci4 g₀ (linJetMetric4 J₂ δJ_k) z 0 1)
          (jetDoubleNullDomain4 0 2 J₂) :=
        contDiffOn_pull_pt2_zero_on h1
      exact (h2.contDiffAt (hU_open.mem_nhds hz₀_dom)).differentiableAt (by simp [smoothOrder])
    have hpz₀ : projH4 z₀ = z₀ := projH4_eq_self (by simp [z₀])
    have hRp_j1 : Jet4ZeroAt 1 z₀ (fun z => linRicci4 g₀ (linJetMetric4 J₂ δJ_k) (projH4 z) 0 1) := by
      refine ⟨by dsimp only [Jet4ZeroAt]; rw [hpz₀]; exact hsum_val, fun μ => ?_⟩
      change pderiv4 μ (fun z => linRicci4 g₀ (linJetMetric4 J₂ δJ_k) (projH4 z) 0 1) z₀ = 0
      by_cases hμ : μ = 0
      · subst hμ; exact pderiv4_comp_projH4_zero
          (fun w => linRicci4 g₀ (linJetMetric4 J₂ δJ_k) w 0 1) z₀
      · rw [pderiv4_comp_projH4_ne_zero hR_diff hμ, hpz₀]; exact hsum_pk μ hμ
    exact hRp_j1.const_mul hopen hz₀_cyl ((1 / 2 : ℝ) / (-unitKerrKappa b)) hRp_cd

private lemma linStage2RHS_xyJetZeroAt_of_stage0 (μ_div b : ℝ) (hb : |b| < 1) (c : Bool)
    {p₀ : Pt2} (hp₀ : p₀ ∈ stereoDisk2 4)
    {δJ₀ : DoubleNullJetData4} (hδJ₀ : JetSmoothOn4 δJ₀) (hst0_δ : δJ₀.toStage0 = δJ₀)
    {m : ℕ}
    (hΩ : XYJetZeroAt (m + 2) p₀ δJ₀.Ω₀)
    (hg22 : XYJetZeroAt (m + 2) p₀ δJ₀.g22)
    (hg23 : XYJetZeroAt (m + 2) p₀ δJ₀.g23)
    (hg33 : XYJetZeroAt (m + 2) p₀ δJ₀.g33) :
    (m = 0 → ∀ i : Fin 3, XYJetZeroAt 0 p₀ (fun z => linStage2RHS b hb c
      (linStage1Step μ_div b hb c δJ₀) z i)) ∧
    (m = 1 → ∀ i : Fin 3, XYJetZeroAt 1 p₀ (fun z => linStage2RHS b hb c
      (linStage1Step μ_div b hb c δJ₀) z i)) := by
  have hopen := isOpen_cylH4 0 2
  let δJ₁ := linStage1Step μ_div b hb c δJ₀
  have hδJ₁ : JetSmoothOn4 δJ₁ := jetSmoothOn4_linStage1Step μ_div b hb c hδJ₀
  obtain ⟨hb12_xy, hb13_xy⟩ := xyJetZeroAt_linStage1Step μ_div b hb c hp₀ hδJ₀ hst0_δ
    hΩ hg22 hg23 hg33
  let J₁ := (unitKerrVacJet b hb c).toStage1
  obtain ⟨hbg_f, _, hst1_f, _⟩ := jetFamilySmoothOn4_unitKerrVacJet b hb c
  obtain ⟨hbg_Ω, hbg_22, hbg_23, hbg_33, _, _, hbg_k22, hbg_k23, hbg_k33, _⟩ :=
    contDiffOn_unitKerrVacJet_fields b hb c
  obtain ⟨h1_Ω, h1_22, h1_23, h1_33, h1_b12, h1_b13, _⟩ := contDiffOn_cylH4_of_jetSmoothOn4 hδJ₁
  obtain ⟨hU_open, hH_mem, hg₀_cd_cyl, hg₀_det, _⟩ := unitKerrStage_domain_and_smooth b hb c J₁
    (fun k => (unitKerrVacJet_forall_nat_cd b hb c k).toStage1) rfl
  have hsub : jetDoubleNullDomain4 0 2 J₁ ⊆ cylH4 0 2 := fun _ hw => hw.1
  have hp : ∀ {f : Vec4 → ℝ}, ContDiffOn ℝ smoothOrder f (cylH4 0 2) →
      ContDiffOn ℝ smoothOrder (fun z => f (projH4 z)) (cylH4 0 2) :=
    fun hf => hf.comp contDiff_projH4.contDiffOn fun _ hw => projH4_mem_cylH4.mpr hw
  have hric_jet : ∀ {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 2) (μ ν : Fin 4),
      Jet4ZeroAt m (mkVec4 0 v p₀.1 p₀.2)
        (fun z => linRicci4 (jetDoubleNullMetric4 J₁) (linJetMetric4 J₁ δJ₁) z μ ν) := by
    intro v hv μ ν
    let z₀ := mkVec4 0 v p₀.1 p₀.2
    have hz₀_cyl : z₀ ∈ cylH4 0 2 := mkVec4_zero_mem_cylH4 hp₀ hv
    have hz₀_dom : z₀ ∈ jetDoubleNullDomain4 0 2 J₁ := hH_mem z₀ hz₀_cyl (by simp [z₀])
    refine Jet4ZeroAt.linRicci4 hU_open hz₀_dom
      (fun r s => (hg₀_cd_cyl r s).mono hsub) hg₀_det
      (fun r s => (contDiffOn_linJetMetric4_of_jetSmoothOn4 hst1_f hδJ₁ r s).mono hsub)
      (fun r s => (jet4ZeroAt_linJetMetric4_of_fields hst1_f hδJ₁
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hz₀_cyl (by simp [z₀]) (m := m + 1) (by omega)
        ⟨Jet4ZeroAt.of_xyJetZeroAt_projH4 hp₀ hv h1_Ω hΩ,
         Jet4ZeroAt.of_xyJetZeroAt_projH4 hp₀ hv h1_22 hg22,
         Jet4ZeroAt.of_xyJetZeroAt_projH4 hp₀ hv h1_23 hg23,
         Jet4ZeroAt.of_xyJetZeroAt_projH4 hp₀ hv h1_33 hg33⟩
        ⟨Jet4ZeroAt.of_xyJetZeroAt_projH4 hp₀ hv h1_b12 hb12_xy,
         Jet4ZeroAt.of_xyJetZeroAt_projH4 hp₀ hv h1_b13 hb13_xy,
         Jet4ZeroAt.zero _ _, Jet4ZeroAt.zero _ _, Jet4ZeroAt.zero _ _, Jet4ZeroAt.zero _ _⟩
        ⟨Jet4ZeroAt.zero _ _, Jet4ZeroAt.zero _ _⟩ r s).congr_on hU_open hz₀_dom
          fun _ _ => rfl) μ ν
  have hmat_xy : ∀ i j : Fin 3,
      ContDiffOn ℝ smoothOrder
        (fun z => linStage2Mat4 (unitKerrVacJet b hb c).g22 (unitKerrVacJet b hb c).g23
          (unitKerrVacJet b hb c).g33 δJ₁.g22 δJ₁.g23 δJ₁.g33 i j (projH4 z)) (cylH4 0 2) ∧
      XYJetZeroAt (m + 2) p₀
        (fun z => linStage2Mat4 (unitKerrVacJet b hb c).g22 (unitKerrVacJet b hb c).g23
          (unitKerrVacJet b hb c).g33 δJ₁.g22 δJ₁.g23 δJ₁.g33 i j (projH4 z)) := by
    intro i j
    have hcd := contDiffOn_linStage2Mat4_of_jetSmoothOn4 b hb c hδJ₁ i j
    refine ⟨hcd, ?_⟩
    have hdg22 := (hg22.pderiv4_one hp₀ h1_22).comp_projH4 hp₀
      (contDiffOn_smooth_pderiv4 hopen 1 h1_22)
    have hdg23 := (hg23.pderiv4_one hp₀ h1_23).comp_projH4 hp₀
      (contDiffOn_smooth_pderiv4 hopen 1 h1_23)
    have hdg33 := (hg33.pderiv4_one hp₀ h1_33).comp_projH4 hp₀
      (contDiffOn_smooth_pderiv4 hopen 1 h1_33)
    have cd22 := hp (contDiffOn_smooth_pderiv4 hopen 1 h1_22)
    have cd23 := hp (contDiffOn_smooth_pderiv4 hopen 1 h1_23)
    have cd33 := hp (contDiffOn_smooth_pderiv4 hopen 1 h1_33)
    let J_bg := unitKerrVacJet b hb c
    have h4Δ_cd : ContDiffOn ℝ smoothOrder
        (fun z => (4 * (J_bg.g22 (projH4 z) * J_bg.g33 (projH4 z) - (J_bg.g23 (projH4 z)) ^ 2))⁻¹)
        (cylH4 0 2) :=
      ((contDiffOn_const (c := (4 : ℝ))).mul
        (((hp hbg_22).mul (hp hbg_33)).sub ((hp hbg_23).pow 2))).inv fun z _ => by
        obtain ⟨e1, e2, e3⟩ := unitKerrSlice_collarG_eq b (le_of_lt hb) c (projH4 z)
        dsimp [J_bg, unitKerrVacJet, doubleNullCubicCollarJet4]
        rw [e1, e2, e3, unitKerrHor_det_eq]
        exact mul_ne_zero (by norm_num) (ne_of_gt (unitKerrHorDet_pos b _))
    have hlin3 : ∀ (a₁ a₂ a₃ : Vec4 → ℝ),
        ContDiffOn ℝ smoothOrder a₁ (cylH4 0 2) →
        ContDiffOn ℝ smoothOrder a₂ (cylH4 0 2) →
        ContDiffOn ℝ smoothOrder a₃ (cylH4 0 2) →
        XYJetZeroAt (m + 2) p₀
          (fun z => (4 * (J_bg.g22 (projH4 z) * J_bg.g33 (projH4 z) - (J_bg.g23 (projH4 z)) ^ 2))⁻¹ *
            ((a₁ z * pderiv4 1 δJ₁.g22 (projH4 z) + a₂ z * pderiv4 1 δJ₁.g23 (projH4 z)) +
             a₃ z * pderiv4 1 δJ₁.g33 (projH4 z))) := fun a₁ a₂ a₃ ha₁ ha₂ ha₃ =>
      (((hdg22.mul hp₀ ha₁ cd22).add hp₀ (ha₁.mul cd22) (ha₂.mul cd23)
        (hdg23.mul hp₀ ha₂ cd23)).add hp₀ ((ha₁.mul cd22).add (ha₂.mul cd23)) (ha₃.mul cd33)
        (hdg33.mul hp₀ ha₃ cd33)).mul hp₀ h4Δ_cd
        (((ha₁.mul cd22).add (ha₂.mul cd23)).add (ha₃.mul cd33))
    have hc0 : ContDiffOn ℝ smoothOrder (fun _ : Vec4 => (0 : ℝ)) (cylH4 0 2) := contDiffOn_const
    have hc2 : ContDiffOn ℝ smoothOrder (fun _ : Vec4 => (2 : ℝ)) (cylH4 0 2) := contDiffOn_const
    have hmc2 : ContDiffOn ℝ smoothOrder (fun _ : Vec4 => (-2 : ℝ)) (cylH4 0 2) := contDiffOn_const
    have hc4 : ContDiffOn ℝ smoothOrder (fun _ : Vec4 => (4 : ℝ)) (cylH4 0 2) := contDiffOn_const
    fin_cases i <;> fin_cases j
    · refine (hlin3 (fun z => 2 * J_bg.g33 (projH4 z)) (fun z => -2 * J_bg.g23 (projH4 z))
        (fun z => -J_bg.g22 (projH4 z)) (hc2.mul (hp hbg_33)) (hmc2.mul (hp hbg_23))
        (hp hbg_22).neg).congr_on hp₀ fun z _ => ?_
      simp only [linStage2Mat4, linStage2MatEntry, projH4_idem, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.val_zero, Fin.val_one]; ring
    · refine (hlin3 (fun z => -2 * J_bg.g23 (projH4 z)) (fun z => 4 * J_bg.g22 (projH4 z))
        (fun _ => 0) (hmc2.mul (hp hbg_23)) (hc4.mul (hp hbg_22)) hc0).congr_on hp₀ fun z _ => ?_
      simp only [linStage2Mat4, linStage2MatEntry, projH4_idem, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.val_zero, Fin.val_one]; ring
    · refine (hlin3 (fun z => -J_bg.g22 (projH4 z)) (fun _ => 0) (fun _ => 0)
        (hp hbg_22).neg hc0 hc0).congr_on hp₀ fun z _ => ?_
      simp only [linStage2Mat4, linStage2MatEntry, projH4_idem, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.val_zero, Fin.val_one]; ring
    · refine (hlin3 (fun _ => 0) (fun z => J_bg.g33 (projH4 z))
        (fun z => -2 * J_bg.g23 (projH4 z)) hc0 (hp hbg_33) (hmc2.mul (hp hbg_23))).congr_on
        hp₀ fun z _ => ?_
      simp only [linStage2Mat4, linStage2MatEntry, projH4_idem, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.val_zero, Fin.val_one]; ring
    · refine (hlin3 (fun z => J_bg.g33 (projH4 z)) (fun _ => 0) (fun z => J_bg.g22 (projH4 z))
        (hp hbg_33) hc0 (hp hbg_22)).congr_on hp₀ fun z _ => ?_
      simp only [linStage2Mat4, linStage2MatEntry, projH4_idem, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.val_zero, Fin.val_one]; ring
    · refine (hlin3 (fun z => -2 * J_bg.g23 (projH4 z)) (fun z => J_bg.g22 (projH4 z)) (fun _ => 0)
        (hmc2.mul (hp hbg_23)) (hp hbg_22) hc0).congr_on hp₀ fun z _ => ?_
      simp only [linStage2Mat4, linStage2MatEntry, projH4_idem, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.val_zero, Fin.val_one]; ring
    · refine (hlin3 (fun _ => 0) (fun _ => 0) (fun z => -J_bg.g33 (projH4 z))
        hc0 hc0 (hp hbg_33).neg).congr_on hp₀ fun z _ => ?_
      simp only [linStage2Mat4, linStage2MatEntry, projH4_idem, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.val_zero, Fin.val_one]; ring
    · refine (hlin3 (fun _ => 0) (fun z => 4 * J_bg.g33 (projH4 z))
        (fun z => -2 * J_bg.g23 (projH4 z)) hc0 (hc4.mul (hp hbg_33))
        (hmc2.mul (hp hbg_23))).congr_on hp₀ fun z _ => ?_
      simp only [linStage2Mat4, linStage2MatEntry, projH4_idem, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.val_zero, Fin.val_one]; ring
    · refine (hlin3 (fun z => -J_bg.g33 (projH4 z)) (fun z => -2 * J_bg.g23 (projH4 z))
        (fun z => 2 * J_bg.g22 (projH4 z)) (hp hbg_33).neg (hmc2.mul (hp hbg_23))
        (hc2.mul (hp hbg_22))).congr_on hp₀ fun z _ => ?_
      simp only [linStage2Mat4, linStage2MatEntry, projH4_idem, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.val_zero, Fin.val_one]; ring
  obtain ⟨hlin1_raw, hric1_raw⟩ := contDiffOn_stage_linRicci_projH4_of_jetSmoothOn4 b hb c J₁
    (fun k => (unitKerrVacJet_forall_nat_cd b hb c k).toStage1) rfl hst1_f hδJ₁
  have hric1_cd : ∀ i : Fin 3, ContDiffOn ℝ smoothOrder
      (fun z => ricci4 (jetDoubleNullMetric4 J₁) (projH4 z) (tanPairA i) (tanPairB i)) (cylH4 0 2) :=
    fun i => hric1_raw (tanPairA i) (tanPairB i)
  have hlin1_cd : ∀ i : Fin 3, ContDiffOn ℝ smoothOrder
      (fun z => linRicci4 (jetDoubleNullMetric4 J₁) (linJetMetric4 J₁ δJ₁) (projH4 z)
        (tanPairA i) (tanPairB i)) (cylH4 0 2) :=
    fun i => hlin1_raw (tanPairA i) (tanPairB i)
  have hsum_mat_xy : ∀ i : Fin 3,
      ContDiffOn ℝ smoothOrder
        (fun z => ∑ j : Fin 3,
          linStage2Mat4 (unitKerrVacJet b hb c).g22 (unitKerrVacJet b hb c).g23
            (unitKerrVacJet b hb c).g33 δJ₁.g22 δJ₁.g23 δJ₁.g33 i j (projH4 z) *
          (![(unitKerrVacJet b hb c).k22 (projH4 z),
             (unitKerrVacJet b hb c).k23 (projH4 z),
             (unitKerrVacJet b hb c).k33 (projH4 z)] : Fin 3 → ℝ) j -
          4 * (unitKerrVacJet b hb c).Ω₀ (projH4 z) * δJ₁.Ω₀ (projH4 z) *
            ricci4 (jetDoubleNullMetric4 J₁) (projH4 z) (tanPairA i) (tanPairB i)) (cylH4 0 2) ∧
      XYJetZeroAt (m + 2) p₀
        (fun z => ∑ j : Fin 3,
          linStage2Mat4 (unitKerrVacJet b hb c).g22 (unitKerrVacJet b hb c).g23
            (unitKerrVacJet b hb c).g33 δJ₁.g22 δJ₁.g23 δJ₁.g33 i j (projH4 z) *
          (![(unitKerrVacJet b hb c).k22 (projH4 z),
             (unitKerrVacJet b hb c).k23 (projH4 z),
             (unitKerrVacJet b hb c).k33 (projH4 z)] : Fin 3 → ℝ) j -
          4 * (unitKerrVacJet b hb c).Ω₀ (projH4 z) * δJ₁.Ω₀ (projH4 z) *
            ricci4 (jetDoubleNullMetric4 J₁) (projH4 z) (tanPairA i) (tanPairB i)) := by
    intro i
    have t0_cd := (hp hbg_k22).mul (hmat_xy i 0).1
    have t1_cd := (hp hbg_k23).mul (hmat_xy i 1).1
    have t2_cd := (hp hbg_k33).mul (hmat_xy i 2).1
    have t0_xy := (hmat_xy i 0).2.mul hp₀ (hp hbg_k22) (hmat_xy i 0).1
    have t1_xy := (hmat_xy i 1).2.mul hp₀ (hp hbg_k23) (hmat_xy i 1).1
    have t2_xy := (hmat_xy i 2).2.mul hp₀ (hp hbg_k33) (hmat_xy i 2).1
    have hc4 : ContDiffOn ℝ smoothOrder (fun _ : Vec4 => (4 : ℝ)) (cylH4 0 2) := contDiffOn_const
    have tr_cd := ((hc4.mul (hp hbg_Ω)).mul (hric1_cd i)).mul (hp h1_Ω)
    have tr_xy := (hΩ.comp_projH4 hp₀ h1_Ω).mul hp₀ ((hc4.mul (hp hbg_Ω)).mul (hric1_cd i)) (hp h1_Ω)
    have hs_cd := ((t0_cd.add t1_cd).add t2_cd).sub tr_cd
    have hs_xy := ((t0_xy.add hp₀ t0_cd t1_cd t1_xy).add hp₀ (t0_cd.add t1_cd) t2_cd t2_xy).sub
      hp₀ ((t0_cd.add t1_cd).add t2_cd) tr_cd tr_xy
    have hrew : (fun z => ∑ j : Fin 3,
          linStage2Mat4 (unitKerrVacJet b hb c).g22 (unitKerrVacJet b hb c).g23
            (unitKerrVacJet b hb c).g33 δJ₁.g22 δJ₁.g23 δJ₁.g33 i j (projH4 z) *
          (![(unitKerrVacJet b hb c).k22 (projH4 z),
             (unitKerrVacJet b hb c).k23 (projH4 z),
             (unitKerrVacJet b hb c).k33 (projH4 z)] : Fin 3 → ℝ) j -
          4 * (unitKerrVacJet b hb c).Ω₀ (projH4 z) * δJ₁.Ω₀ (projH4 z) *
            ricci4 (jetDoubleNullMetric4 J₁) (projH4 z) (tanPairA i) (tanPairB i)) =
        fun z => (((unitKerrVacJet b hb c).k22 (projH4 z) *
            linStage2Mat4 (unitKerrVacJet b hb c).g22 (unitKerrVacJet b hb c).g23
              (unitKerrVacJet b hb c).g33 δJ₁.g22 δJ₁.g23 δJ₁.g33 i 0 (projH4 z) +
          (unitKerrVacJet b hb c).k23 (projH4 z) *
            linStage2Mat4 (unitKerrVacJet b hb c).g22 (unitKerrVacJet b hb c).g23
              (unitKerrVacJet b hb c).g33 δJ₁.g22 δJ₁.g23 δJ₁.g33 i 1 (projH4 z)) +
          (unitKerrVacJet b hb c).k33 (projH4 z) *
            linStage2Mat4 (unitKerrVacJet b hb c).g22 (unitKerrVacJet b hb c).g23
              (unitKerrVacJet b hb c).g33 δJ₁.g22 δJ₁.g23 δJ₁.g33 i 2 (projH4 z)) -
          (4 * (unitKerrVacJet b hb c).Ω₀ (projH4 z) *
            ricci4 (jetDoubleNullMetric4 J₁) (projH4 z) (tanPairA i) (tanPairB i)) * δJ₁.Ω₀ (projH4 z) := by
      ext z; simp only [Fin.sum_univ_three]; dsimp; ring
    rw [hrew]; exact ⟨hs_cd, hs_xy⟩
  refine ⟨fun hm0 i => ?_, fun hm1 i => ?_⟩
  · subst hm0
    intro v hv
    let z₀ := mkVec4 0 v p₀.1 p₀.2
    have hpz₀ : projH4 z₀ = z₀ := projH4_eq_self (by simp [z₀])
    have hr0 : linRicci4 (jetDoubleNullMetric4 J₁) (linJetMetric4 J₁ δJ₁) z₀
        (tanPairA i) (tanPairB i) = 0 := hric_jet hv (tanPairA i) (tanPairB i)
    have hm_z : (∑ j : Fin 3,
          linStage2Mat4 (unitKerrVacJet b hb c).g22 (unitKerrVacJet b hb c).g23
            (unitKerrVacJet b hb c).g33 δJ₁.g22 δJ₁.g23 δJ₁.g33 i j (projH4 z₀) *
          (![(unitKerrVacJet b hb c).k22 (projH4 z₀),
             (unitKerrVacJet b hb c).k23 (projH4 z₀),
             (unitKerrVacJet b hb c).k33 (projH4 z₀)] : Fin 3 → ℝ) j -
          4 * (unitKerrVacJet b hb c).Ω₀ (projH4 z₀) * δJ₁.Ω₀ (projH4 z₀) *
            ricci4 (jetDoubleNullMetric4 J₁) (projH4 z₀) (tanPairA i) (tanPairB i)) = 0 :=
      ((hsum_mat_xy i).2.of_le (by omega : 0 ≤ 2)) v hv
    have hrhs_eq : linStage2RHS b hb c δJ₁ z₀ i =
        (∑ j : Fin 3,
          linStage2Mat4 (unitKerrVacJet b hb c).g22 (unitKerrVacJet b hb c).g23
            (unitKerrVacJet b hb c).g33 δJ₁.g22 δJ₁.g23 δJ₁.g33 i j (projH4 z₀) *
          (![(unitKerrVacJet b hb c).k22 (projH4 z₀),
             (unitKerrVacJet b hb c).k23 (projH4 z₀),
             (unitKerrVacJet b hb c).k33 (projH4 z₀)] : Fin 3 → ℝ) j -
          4 * (unitKerrVacJet b hb c).Ω₀ (projH4 z₀) * δJ₁.Ω₀ (projH4 z₀) *
            ricci4 (jetDoubleNullMetric4 J₁) (projH4 z₀) (tanPairA i) (tanPairB i)) -
        2 * ((unitKerrVacJet b hb c).Ω₀ (projH4 z₀)) ^ 2 *
          linRicci4 (jetDoubleNullMetric4 J₁) (linJetMetric4 J₁ δJ₁) (projH4 z₀)
            (tanPairA i) (tanPairB i) := by
      unfold linStage2RHS; dsimp only; ring
    change linStage2RHS b hb c δJ₁ z₀ i = 0
    rw [hrhs_eq, hm_z, hpz₀, hr0]; ring
  · subst hm1
    have hRic_unproj_cd : ContDiffOn ℝ smoothOrder
        (fun z => linRicci4 (jetDoubleNullMetric4 J₁) (linJetMetric4 J₁ δJ₁) z
          (tanPairA i) (tanPairB i)) (jetDoubleNullDomain4 0 2 J₁) :=
      contDiffOn_pull_pt2_zero_on
        ((contDiffOn_uncurry_linRicci4 (W := Set.univ ×ˢ jetDoubleNullDomain4 0 2 J₁)
          (g₀ := jetDoubleNullMetric4 J₁) (g₁ := fun (_ : Pt2) => linJetMetric4 J₁ δJ₁)
          (isOpen_univ.prod hU_open)
          (fun r s => (hg₀_cd_cyl r s).comp contDiff_snd.contDiffOn fun _ hq => hq.2.1)
          (fun _ hq => hg₀_det _ hq.2)
          (fun r s => (contDiffOn_uncurry_linJetMetric4 (J₀ := J₁) (δJ := fun _ => δJ₁) hst1_f hδJ₁ r s).mono
            fun _ hq => ⟨trivial, hq.2.1⟩)).1 (tanPairA i) (tanPairB i))
    have hRp_xy : XYJetZeroAt 1 p₀
        (fun z => linRicci4 (jetDoubleNullMetric4 J₁) (linJetMetric4 J₁ δJ₁) (projH4 z)
          (tanPairA i) (tanPairB i)) :=
      xyJetZeroAt_one_of_forall_jet4ZeroAt_one fun v hv =>
        (hric_jet hv (tanPairA i) (tanPairB i)).comp_projH4_one hU_open
          (hH_mem _ (mkVec4_zero_mem_cylH4 hp₀ hv) (by simp)) (by simp) hRic_unproj_cd
    have hc2 : ContDiffOn ℝ smoothOrder (fun _ : Vec4 => (2 : ℝ)) (cylH4 0 2) := contDiffOn_const
    have hrew : (fun z => linStage2RHS b hb c δJ₁ z i) =
        fun z => (∑ j : Fin 3,
          linStage2Mat4 (unitKerrVacJet b hb c).g22 (unitKerrVacJet b hb c).g23
            (unitKerrVacJet b hb c).g33 δJ₁.g22 δJ₁.g23 δJ₁.g33 i j (projH4 z) *
          (![(unitKerrVacJet b hb c).k22 (projH4 z),
             (unitKerrVacJet b hb c).k23 (projH4 z),
             (unitKerrVacJet b hb c).k33 (projH4 z)] : Fin 3 → ℝ) j -
          4 * (unitKerrVacJet b hb c).Ω₀ (projH4 z) * δJ₁.Ω₀ (projH4 z) *
            ricci4 (jetDoubleNullMetric4 J₁) (projH4 z) (tanPairA i) (tanPairB i)) -
        (2 * ((unitKerrVacJet b hb c).Ω₀ (projH4 z)) ^ 2) *
          linRicci4 (jetDoubleNullMetric4 J₁) (linJetMetric4 J₁ δJ₁) (projH4 z)
            (tanPairA i) (tanPairB i) := by
      ext z; unfold linStage2RHS; dsimp only; ring
    rw [hrew]
    exact ((hsum_mat_xy i).2.of_le (by omega : 1 ≤ 3)).sub hp₀
      (hsum_mat_xy i).1 ((hc2.mul ((hp hbg_Ω).pow 2)).mul (hlin1_cd i))
      (hRp_xy.mul hp₀ (hc2.mul ((hp hbg_Ω).pow 2)) (hlin1_cd i))

private lemma linStage5SymRHS_zero_of_stage3_jet (b : ℝ) (hb : |b| < 1) (c : Bool)
    {p₀ : Pt2} (hp₀ : p₀ ∈ stereoDisk2 4)
    {δJ₃ : DoubleNullJetData4} (hδJ₃ : JetSmoothOn4 δJ₃)
    (hh_zero : δJ₃.b22 = (fun _ => 0) ∧ δJ₃.b23 = (fun _ => 0) ∧
      δJ₃.h22 = (fun _ => 0) ∧ δJ₃.h23 = (fun _ => 0) ∧ δJ₃.h33 = (fun _ => 0) ∧
      δJ₃.w2 = (fun _ => 0) ∧ δJ₃.b32 = (fun _ => 0) ∧ δJ₃.b33 = (fun _ => 0) ∧
      δJ₃.tau3 = (fun _ => 0))
    (h_st0 : Jet4ZeroAt 3 (slicePt4 p₀) (fun z => δJ₃.Ω₀ (projH4 z)) ∧
             Jet4ZeroAt 3 (slicePt4 p₀) (fun z => δJ₃.g22 (projH4 z)) ∧
             Jet4ZeroAt 3 (slicePt4 p₀) (fun z => δJ₃.g23 (projH4 z)) ∧
             Jet4ZeroAt 3 (slicePt4 p₀) (fun z => δJ₃.g33 (projH4 z)))
    (h_st13 : Jet4ZeroAt 2 (slicePt4 p₀) (fun z => δJ₃.b12 (projH4 z)) ∧
              Jet4ZeroAt 2 (slicePt4 p₀) (fun z => δJ₃.b13 (projH4 z)) ∧
              Jet4ZeroAt 2 (slicePt4 p₀) (fun z => δJ₃.k22 (projH4 z)) ∧
              Jet4ZeroAt 2 (slicePt4 p₀) (fun z => δJ₃.k23 (projH4 z)) ∧
              Jet4ZeroAt 2 (slicePt4 p₀) (fun z => δJ₃.k33 (projH4 z)) ∧
              Jet4ZeroAt 2 (slicePt4 p₀) (fun z => δJ₃.w1 (projH4 z)))
    (hdg1 : pderiv4 1 δJ₃.g22 (slicePt4 p₀) = 0 ∧
            pderiv4 1 δJ₃.g23 (slicePt4 p₀) = 0 ∧
            pderiv4 1 δJ₃.g33 (slicePt4 p₀) = 0)
    (i : Fin 3) :
    linStage5SymRHS b hb c (linStage4Step b hb c δJ₃) (slicePt4 p₀) i = 0 := by
  have hopen := isOpen_cylH4 0 2
  let z₀ := slicePt4 p₀
  have hz₀_cyl : z₀ ∈ cylH4 0 2 := (slicePt4_mem_cylH4_of_disk4 hp₀).1
  have hz0_u : z₀ 0 = 0 := slicePt4_zero p₀
  have hpz₀ : projH4 z₀ = z₀ := projH4_slicePt4 p₀
  let J₃ := (unitKerrVacJet b hb c).toStage3
  let J₄ := (unitKerrVacJet b hb c).toStage4
  let δJ₄ := linStage4Step b hb c δJ₃
  have hδJ₄ : JetSmoothOn4 δJ₄ := jetSmoothOn4_linStage4Step b hb c hδJ₃
  obtain ⟨_, _, _, _, hst3_f, hst4_f⟩ := jetFamilySmoothOn4_unitKerrVacJet b hb c
  obtain ⟨hbg_Ω, hbg_22, hbg_23, hbg_33, _, _, _, _, _, _, hbg_b22, hbg_b23, _⟩ :=
    contDiffOn_unitKerrVacJet_fields b hb c
  obtain ⟨_, h3_22, h3_23, h3_33, _⟩ := contDiffOn_cylH4_of_jetSmoothOn4 hδJ₃
  obtain ⟨hU3_open, hH3_mem, hg3_cd_cyl, hg3_det, _⟩ := unitKerrStage_domain_and_smooth b hb c J₃
    (fun k => (unitKerrVacJet_forall_nat_cd b hb c k).toStage3) rfl
  obtain ⟨hU4_open, hH4_mem, hg4_cd_cyl, hg4_det, _⟩ := unitKerrStage_domain_and_smooth b hb c J₄
    (fun k => (unitKerrVacJet_forall_nat_cd b hb c k).toStage4) rfl
  have hz₀_dom3 : z₀ ∈ jetDoubleNullDomain4 0 2 J₃ := hH3_mem z₀ hz₀_cyl hz0_u
  have hz₀_dom4 : z₀ ∈ jetDoubleNullDomain4 0 2 J₄ := hH4_mem z₀ hz₀_cyl hz0_u
  have hric3_j1 : ∀ A : Fin 4,
      Jet4ZeroAt 1 z₀ (fun z => linRicci4 (jetDoubleNullMetric4 J₃) (linJetMetric4 J₃ δJ₃) z 0 A) :=
    fun A => Jet4ZeroAt.linRicci4 hU3_open hz₀_dom3
      (fun r s => (hg3_cd_cyl r s).mono fun _ hw => hw.1) hg3_det
      (fun r s => (contDiffOn_linJetMetric4_of_jetSmoothOn4 hst3_f hδJ₃ r s).mono fun _ hw => hw.1)
      (fun r s => (jet4ZeroAt_linJetMetric4_of_fields hst3_f hδJ₃
        ⟨hh_zero.2.2.1, hh_zero.2.2.2.1, hh_zero.2.2.2.2.1, hh_zero.2.2.2.2.2.1,
         hh_zero.2.2.2.2.2.2.1, hh_zero.2.2.2.2.2.2.2.1, hh_zero.2.2.2.2.2.2.2.2⟩
        hz₀_cyl hz0_u (m := 2) (by omega) h_st0 h_st13
        ⟨by rw [hh_zero.1]; exact Jet4ZeroAt.zero _ _,
         by rw [hh_zero.2.1]; exact Jet4ZeroAt.zero _ _⟩ r s).congr_on hU3_open hz₀_dom3
          fun _ _ => rfl) 0 A
  have hric3_unproj_cd : ∀ A : Fin 4,
      ContDiffOn ℝ smoothOrder
        (fun z => linRicci4 (jetDoubleNullMetric4 J₃) (linJetMetric4 J₃ δJ₃) z 0 A)
        (jetDoubleNullDomain4 0 2 J₃) := fun A =>
    contDiffOn_pull_pt2_zero_on
      ((contDiffOn_uncurry_linRicci4 (W := Set.univ ×ˢ jetDoubleNullDomain4 0 2 J₃)
        (g₀ := jetDoubleNullMetric4 J₃) (g₁ := fun (_ : Pt2) => linJetMetric4 J₃ δJ₃)
        (isOpen_univ.prod hU3_open)
        (fun r s => (hg3_cd_cyl r s).comp contDiff_snd.contDiffOn fun _ hq => hq.2.1)
        (fun _ hq => hg3_det _ hq.2)
        (fun r s => (contDiffOn_uncurry_linJetMetric4 (J₀ := J₃) (δJ := fun _ => δJ₃) hst3_f hδJ₃ r s).mono
          fun _ hq => ⟨trivial, hq.2.1⟩)).1 0 A)
  have hric3_p_cd : ∀ A : Fin 4,
      ContDiffOn ℝ smoothOrder
        (fun z => linRicci4 (jetDoubleNullMetric4 J₃) (linJetMetric4 J₃ δJ₃) (projH4 z) 0 A)
        (cylH4 0 2) := fun A =>
    (contDiffOn_stage_linRicci_projH4_of_jetSmoothOn4 b hb c J₃
      (fun k => (unitKerrVacJet_forall_nat_cd b hb c k).toStage3) rfl hst3_f hδJ₃).1 0 A
  have hric3_p_j1 : ∀ A : Fin 4,
      Jet4ZeroAt 1 z₀
        (fun z => linRicci4 (jetDoubleNullMetric4 J₃) (linJetMetric4 J₃ δJ₃) (projH4 z) 0 A) :=
    fun A => (hric3_j1 A).comp_projH4_one hU3_open hz₀_dom3 hz0_u (hric3_unproj_cd A)
  have hp : ∀ {f : Vec4 → ℝ}, ContDiffOn ℝ smoothOrder f (cylH4 0 2) →
      ContDiffOn ℝ smoothOrder (fun z => f (projH4 z)) (cylH4 0 2) :=
    fun hf => hf.comp contDiff_projH4.contDiffOn fun _ hw => projH4_mem_cylH4.mpr hw
  -- `δJ₄.b22 ∘ projH4` and `δJ₄.b23 ∘ projH4` equal `δJ₄.b22` and `δJ₄.b23` and have `Jet4ZeroAt 1 z₀`:
  let J_bg := unitKerrVacJet b hb c
  have hc4 : ContDiffOn ℝ smoothOrder (fun _ : Vec4 => (4 : ℝ)) (cylH4 0 2) := contDiffOn_const
  have hq2_cd := (((hc4.mul ((hp hbg_Ω).pow 2)).mul (hric3_p_cd 2)).add
    ((hp hbg_b22).mul (hp h3_22))).add ((hp hbg_b23).mul (hp h3_23))
  have hq3_cd := (((hc4.mul ((hp hbg_Ω).pow 2)).mul (hric3_p_cd 3)).add
    ((hp hbg_b22).mul (hp h3_23))).add ((hp hbg_b23).mul (hp h3_33))
  have hq2_j1 :=
    ((Jet4ZeroAt.mul hopen hz₀_cyl (hc4.mul ((hp hbg_Ω).pow 2)) (hric3_p_cd 2) (hric3_p_j1 2)).add
      hopen hz₀_cyl ((hc4.mul ((hp hbg_Ω).pow 2)).mul (hric3_p_cd 2))
      ((hp hbg_b22).mul (hp h3_22))
      (Jet4ZeroAt.mul hopen hz₀_cyl (hp hbg_b22) (hp h3_22) (h_st0.2.1.of_le (by omega)))).add
      hopen hz₀_cyl (((hc4.mul ((hp hbg_Ω).pow 2)).mul (hric3_p_cd 2)).add
        ((hp hbg_b22).mul (hp h3_22))) ((hp hbg_b23).mul (hp h3_23))
      (Jet4ZeroAt.mul hopen hz₀_cyl (hp hbg_b23) (hp h3_23) (h_st0.2.2.1.of_le (by omega)))
  have hq3_j1 :=
    ((Jet4ZeroAt.mul hopen hz₀_cyl (hc4.mul ((hp hbg_Ω).pow 2)) (hric3_p_cd 3) (hric3_p_j1 3)).add
      hopen hz₀_cyl ((hc4.mul ((hp hbg_Ω).pow 2)).mul (hric3_p_cd 3))
      ((hp hbg_b22).mul (hp h3_23))
      (Jet4ZeroAt.mul hopen hz₀_cyl (hp hbg_b22) (hp h3_23) (h_st0.2.2.1.of_le (by omega)))).add
      hopen hz₀_cyl (((hc4.mul ((hp hbg_Ω).pow 2)).mul (hric3_p_cd 3)).add
        ((hp hbg_b22).mul (hp h3_23))) ((hp hbg_b23).mul (hp h3_33))
      (Jet4ZeroAt.mul hopen hz₀_cyl (hp hbg_b23) (hp h3_33) (h_st0.2.2.2.of_le (by omega)))
  have hinvΔ_cd : ContDiffOn ℝ smoothOrder
      (fun z => -(J_bg.g22 (projH4 z) * J_bg.g33 (projH4 z) - (J_bg.g23 (projH4 z)) ^ 2)⁻¹)
      (cylH4 0 2) :=
    ((((hp hbg_22).mul (hp hbg_33)).sub ((hp hbg_23).pow 2)).inv fun z _ => by
      obtain ⟨e1, e2, e3⟩ := unitKerrSlice_collarG_eq b (le_of_lt hb) c (projH4 z)
      dsimp [J_bg, unitKerrVacJet, doubleNullCubicCollarJet4]
      rw [e1, e2, e3, unitKerrHor_det_eq]; exact ne_of_gt (unitKerrHorDet_pos b _)).neg
  have hb22_j1 : Jet4ZeroAt 1 z₀ (fun z => δJ₄.b22 (projH4 z)) := by
    refine ((Jet4ZeroAt.mul hopen hz₀_cyl hinvΔ_cd
      (((hp hbg_33).mul hq2_cd).sub ((hp hbg_23).mul hq3_cd))
      ((Jet4ZeroAt.mul hopen hz₀_cyl (hp hbg_33) hq2_cd hq2_j1).sub hopen hz₀_cyl
        ((hp hbg_33).mul hq2_cd) ((hp hbg_23).mul hq3_cd)
        (Jet4ZeroAt.mul hopen hz₀_cyl (hp hbg_23) hq3_cd hq3_j1)))).congr_on hopen hz₀_cyl
      fun z _ => ?_
    dsimp [δJ₄, linStage4Step, J_bg]; rw [projH4_idem]; ring
  have hb23_j1 : Jet4ZeroAt 1 z₀ (fun z => δJ₄.b23 (projH4 z)) := by
    refine ((Jet4ZeroAt.mul hopen hz₀_cyl hinvΔ_cd
      (((hp hbg_23).neg.mul hq2_cd).add ((hp hbg_22).mul hq3_cd))
      ((Jet4ZeroAt.mul hopen hz₀_cyl (hp hbg_23).neg hq2_cd hq2_j1).add hopen hz₀_cyl
        ((hp hbg_23).neg.mul hq2_cd) ((hp hbg_22).mul hq3_cd)
        (Jet4ZeroAt.mul hopen hz₀_cyl (hp hbg_22) hq3_cd hq3_j1)))).congr_on hopen hz₀_cyl
      fun z _ => ?_
    dsimp [δJ₄, linStage4Step, J_bg]; rw [projH4_idem]; ring
  have hric4_j1 : Jet4ZeroAt 1 z₀
      (fun z => linRicci4 (jetDoubleNullMetric4 J₄) (linJetMetric4 J₄ δJ₄) z
        (tanPairA i) (tanPairB i)) :=
    Jet4ZeroAt.linRicci4 hU4_open hz₀_dom4
      (fun r s => (hg4_cd_cyl r s).mono fun _ hw => hw.1) hg4_det
      (fun r s => (contDiffOn_linJetMetric4_of_jetSmoothOn4 hst4_f hδJ₄ r s).mono fun _ hw => hw.1)
      (fun r s => (jet4ZeroAt_linJetMetric4_of_fields hst4_f hδJ₄
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hz₀_cyl hz0_u (m := 2) (by omega)
        h_st0 h_st13 ⟨hb22_j1, hb23_j1⟩ r s).congr_on hU4_open hz₀_dom4 fun _ _ => rfl)
      (tanPairA i) (tanPairB i)
  have hmat_z : ∀ j : Fin 3,
      linStage2Mat4 J_bg.g22 J_bg.g23 J_bg.g33 δJ₄.g22 δJ₄.g23 δJ₄.g33 i j z₀ = 0 := by
    intro j
    unfold linStage2Mat4
    dsimp [δJ₄, linStage4Step]
    rw [hpz₀, hdg1.1, hdg1.2.1, hdg1.2.2]
    fin_cases i <;> fin_cases j <;>
      (simp only [linStage2MatEntry, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Fin.val_zero, Fin.val_one]; ring)
  have hpr4_0 : pderiv4 0
      (fun w => linRicci4 (jetDoubleNullMetric4 J₄) (linJetMetric4 J₄ δJ₄) w
        (tanPairA i) (tanPairB i)) z₀ = 0 := hric4_j1.2 0
  unfold linStage5SymRHS
  dsimp only
  rw [hpz₀, Finset.sum_eq_zero fun j _ => by rw [hmat_z j, zero_mul], hpr4_0]
  ring
private lemma kerrPlanarOps_jet_zero_dirs2_sym2 (b : ℝ) (hb : |b| < 1) (c : Bool)
    {p₀ : Pt2} (hp₀ : p₀ ∈ stereoDisk2 4)
    {H22 H23 H33 : Pt2 → ℝ}
    (h22 : ContDiff ℝ smoothOrder H22) (h23 : ContDiff ℝ smoothOrder H23)
    (h33 : ContDiff ℝ smoothOrder H33)
    (hz22 : ∀ l : Fin 6, iterPDeriv (dirs2 l) H22 p₀ = 0)
    (hz23 : ∀ l : Fin 6, iterPDeriv (dirs2 l) H23 p₀ = 0)
    (hz33 : ∀ l : Fin 6, iterPDeriv (dirs2 l) H33 p₀ = 0) :
    (∀ i : Fin 3, kerrF2Sym2Pointwise b hb c H22 H23 H33 i p₀ = 0) ∧
    (∀ i : Fin 3, kerrKFullPointwise b hb c H22 H23 H33 i p₀ = 0) ∧
    kerrW1RawPointwise b hb c H22 H23 H33 p₀ = 0 ∧
    (∀ i : Fin 3, kerrBSubKOnlyPointwise b hb c H22 H23 H33 i p₀ = 0) := by
  have hopen := isOpen_cylH4 0 2
  have hv1 : (1 : ℝ) ∈ Ioo (0 : ℝ) 2 := by norm_num
  have hsl_eq : slicePt4 p₀ = mkVec4 0 1 p₀.1 p₀.2 := rfl
  have lift_sm : ∀ {H : Pt2 → ℝ}, ContDiff ℝ smoothOrder H →
      ContDiff ℝ smoothOrder (Function.uncurry fun (_ : Pt2) (q : Pt2) => H q) :=
    fun hH => hH.comp contDiff_snd
  have lift_cd : ∀ {H : Pt2 → ℝ}, ContDiff ℝ smoothOrder H →
      ContDiffOn ℝ smoothOrder (fun z : Vec4 => H (z 2, z 3)) (cylH4 0 2) :=
    fun hH => (hH.comp (((coordCLM4 2).contDiff).prodMk ((coordCLM4 3).contDiff))).contDiffOn
  have xy22 := xyJetZeroAt_of_dirs2_zero h22 hz22
  have xy23 := xyJetZeroAt_of_dirs2_zero h23 hz23
  have xy33 := xyJetZeroAt_of_dirs2_zero h33 hz33
  have ew1 : ContDiffOn ℝ smoothOrder (kerrExpWeight b (-1)) (cylH4 0 2) :=
    (contDiff_kerrExpWeight b (-1)).contDiffOn
  have ew2 : ContDiffOn ℝ smoothOrder (fun z => unitKerrKappa b * kerrExpWeight b (-2) z) (cylH4 0 2) :=
    contDiffOn_const.mul (contDiff_kerrExpWeight b (-2)).contDiffOn
  have hJq_sm : JetSmoothOn4 (qShearSym2InitJet b H22 H23 H33) :=
    jetFamilySmoothOn4_qShearSym2 b (lift_sm h22) (lift_sm h23) (lift_sm h33)
  have hJp_sm : JetSmoothOn4 (pSubInitJet b H22 H23 H33) :=
    jetFamilySmoothOn4_pSub b (lift_sm h22) (lift_sm h23) (lift_sm h33)
  have hrhs_q := (linStage2RHS_xyJetZeroAt_of_stage0 (-unitKerrKappa b) b hb c hp₀ hJq_sm rfl
    (m := 0) (XYJetZeroAt.zero 2 p₀)
    (xy22.mul hp₀ ew1 (lift_cd h22))
    (xy23.mul hp₀ ew1 (lift_cd h23))
    (xy33.mul hp₀ ew1 (lift_cd h33))).1 rfl
  have hrhs_p := (linStage2RHS_xyJetZeroAt_of_stage0 (-2 * unitKerrKappa b) b hb c hp₀ hJp_sm rfl
    (m := 0) (XYJetZeroAt.zero 2 p₀)
    (xy22.mul hp₀ ew2 (lift_cd h22))
    (xy23.mul hp₀ ew2 (lift_cd h23))
    (xy33.mul hp₀ ew2 (lift_cd h33))).1 rfl
  have hF2 : ∀ i : Fin 3, kerrF2Sym2Pointwise b hb c H22 H23 H33 i p₀ = 0 := fun i => by
    unfold kerrF2Sym2Pointwise; rw [hsl_eq]; exact hrhs_q i 1 hv1
  have hK : ∀ i : Fin 3, kerrKFullPointwise b hb c H22 H23 H33 i p₀ = 0 := by
    intro i
    fin_cases i <;>
      (unfold kerrKFullPointwise; dsimp [linStage2Step]; rw [hsl_eq]
       exact div_eq_zero_iff.mpr (Or.inl (hrhs_p _ 1 hv1)))
  let δJ₁_p := linStage1Step (-2 * unitKerrKappa b) b hb c (pSubInitJet b H22 H23 H33)
  let δJ₂_p := linStage2Step b hb c δJ₁_p
  let δJ_k : DoubleNullJetData4 :=
    { zeroJetData4 with k22 := δJ₂_p.k22, k23 := δJ₂_p.k23, k33 := δJ₂_p.k33 }
  have hδJ₁_sm : JetSmoothOn4 δJ₁_p :=
    jetSmoothOn4_linStage1Step (-2 * unitKerrKappa b) b hb c hJp_sm
  have hδJ₂_sm : JetSmoothOn4 δJ₂_p := jetSmoothOn4_linStage2Step b hb c hδJ₁_sm
  have hδJk_sm : JetSmoothOn4 δJ_k :=
    ⟨contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const,
     contDiffOn_const, contDiffOn_const, hδJ₂_sm.hk22, hδJ₂_sm.hk23, hδJ₂_sm.hk33,
     contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const,
     contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const⟩
  have hW1 : kerrW1RawPointwise b hb c H22 H23 H33 p₀ = 0 := by
    have heq2 : JetDataEqOn4 (cylH4 0 2) δJ₂_p (addJetData4 δJ₁_p δJ_k) := fun z _ =>
      ⟨by dsimp only [δJ₂_p, linStage2Step, addJetData4, δJ_k, zeroJetData4]; ring,
       by dsimp only [δJ₂_p, linStage2Step, addJetData4, δJ_k, zeroJetData4]; ring,
       by dsimp only [δJ₂_p, linStage2Step, addJetData4, δJ_k, zeroJetData4]; ring,
       by dsimp only [δJ₂_p, linStage2Step, addJetData4, δJ_k, zeroJetData4]; ring,
       by dsimp only [δJ₂_p, linStage2Step, addJetData4, δJ_k, zeroJetData4]; ring,
       by dsimp only [δJ₂_p, linStage2Step, addJetData4, δJ_k, zeroJetData4]; ring,
       by dsimp only [δJ_k, addJetData4, δJ₁_p, linStage1Step]; ring,
       by dsimp only [δJ_k, addJetData4, δJ₁_p, linStage1Step]; ring,
       by dsimp only [δJ_k, addJetData4, δJ₁_p, linStage1Step]; ring,
       by dsimp only [δJ₂_p, linStage2Step, addJetData4, δJ_k, zeroJetData4, δJ₁_p, linStage1Step]; ring,
       by dsimp only [δJ₂_p, linStage2Step, addJetData4, δJ_k, zeroJetData4, δJ₁_p, linStage1Step]; ring,
       by dsimp only [δJ₂_p, linStage2Step, addJetData4, δJ_k, zeroJetData4, δJ₁_p, linStage1Step]; ring,
       by dsimp only [δJ₂_p, linStage2Step, addJetData4, δJ_k, zeroJetData4, δJ₁_p, linStage1Step]; ring,
       by dsimp only [δJ₂_p, linStage2Step, addJetData4, δJ_k, zeroJetData4, δJ₁_p, linStage1Step]; ring,
       by dsimp only [δJ₂_p, linStage2Step, addJetData4, δJ_k, zeroJetData4, δJ₁_p, linStage1Step]; ring,
       by dsimp only [δJ₂_p, linStage2Step, addJetData4, δJ_k, zeroJetData4, δJ₁_p, linStage1Step]; ring,
       by dsimp only [δJ₂_p, linStage2Step, addJetData4, δJ_k, zeroJetData4, δJ₁_p, linStage1Step]; ring,
       by dsimp only [δJ₂_p, linStage2Step, addJetData4, δJ_k, zeroJetData4, δJ₁_p, linStage1Step]; ring,
       by dsimp only [δJ₂_p, linStage2Step, addJetData4, δJ_k, zeroJetData4, δJ₁_p, linStage1Step]; ring⟩
    have hcongr := (linStages_congr_on hopen (fun _ hw => projH4_mem_cylH4.mpr hw)
      (-unitKerrKappa b) b hb c heq2).2.2.2.1 (slicePt4 p₀) (slicePt4_mem_cylH4_of_disk4 hp₀).1
    have hlin3 := (linStages_linear_on_cylH4 (-unitKerrKappa b) b hb c hδJ₁_sm hδJk_sm).2.2.2.2.2.2.1
      (slicePt4 p₀) (slicePt4_mem_cylH4_of_disk4 hp₀).1
    obtain ⟨hb12_p, hb13_p⟩ := xyJetZeroAt_linStage1Step (-2 * unitKerrKappa b) b hb c hp₀
      hJp_sm rfl (XYJetZeroAt.zero 2 p₀)
      (xy22.mul hp₀ ew2 (lift_cd h22))
      (xy23.mul hp₀ ew2 (lift_cd h23))
      (xy33.mul hp₀ ew2 (lift_cd h33))
    obtain ⟨_, h1p_22, h1p_23, h1p_33, h1p_b12, h1p_b13, _⟩ :=
      contDiffOn_cylH4_of_jetSmoothOn4 hδJ₁_sm
    obtain ⟨_, _, _, hst2_f, _⟩ := jetFamilySmoothOn4_unitKerrVacJet b hb c
    let J₂ := (unitKerrVacJet b hb c).toStage2
    obtain ⟨hU2_open, hH2_mem, hg2_cd, hg2_det, _⟩ := unitKerrStage_domain_and_smooth b hb c J₂
      (fun k => (unitKerrVacJet_forall_nat_cd b hb c k).toStage2) rfl
    have hz₀_dom2 : slicePt4 p₀ ∈ jetDoubleNullDomain4 0 2 J₂ :=
      hH2_mem _ (slicePt4_mem_cylH4_of_disk4 hp₀).1 (slicePt4_zero p₀)
    have hw1_1 : (linStage3Step b hb c δJ₁_p).w1 (slicePt4 p₀) = 0 := by
      have hr0 : linRicci4 (jetDoubleNullMetric4 J₂) (linJetMetric4 J₂ δJ₁_p) (slicePt4 p₀) 0 1 = 0 :=
        Jet4ZeroAt.linRicci4 hU2_open hz₀_dom2
          (fun r s => (hg2_cd r s).mono fun _ hw => hw.1) hg2_det
          (fun r s => (contDiffOn_linJetMetric4_of_jetSmoothOn4 hst2_f hδJ₁_sm r s).mono
            fun _ hw => hw.1)
          (fun r s => (jet4ZeroAt_linJetMetric4_of_fields hst2_f hδJ₁_sm
            ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
            (slicePt4_mem_cylH4_of_disk4 hp₀).1 (slicePt4_zero p₀) (m := 1) (by omega)
            ⟨Jet4ZeroAt.zero _ _,
             by rw [hsl_eq]; exact Jet4ZeroAt.of_xyJetZeroAt_projH4 hp₀ hv1 h1p_22
                  (xy22.mul hp₀ ew2 (lift_cd h22)),
             by rw [hsl_eq]; exact Jet4ZeroAt.of_xyJetZeroAt_projH4 hp₀ hv1 h1p_23
                  (xy23.mul hp₀ ew2 (lift_cd h23)),
             by rw [hsl_eq]; exact Jet4ZeroAt.of_xyJetZeroAt_projH4 hp₀ hv1 h1p_33
                  (xy33.mul hp₀ ew2 (lift_cd h33))⟩
            ⟨by rw [hsl_eq]; exact Jet4ZeroAt.of_xyJetZeroAt_projH4 hp₀ hv1 h1p_b12 hb12_p,
             by rw [hsl_eq]; exact Jet4ZeroAt.of_xyJetZeroAt_projH4 hp₀ hv1 h1p_b13 hb13_p,
             Jet4ZeroAt.zero _ _, Jet4ZeroAt.zero _ _, Jet4ZeroAt.zero _ _, Jet4ZeroAt.zero _ _⟩
            ⟨Jet4ZeroAt.zero _ _, Jet4ZeroAt.zero _ _⟩ r s).congr_on hU2_open hz₀_dom2
              fun _ _ => rfl) 0 1
      unfold linStage3Step; dsimp only
      rw [projH4_slicePt4, hr0]; simp [δJ₁_p, linStage1Step, pSubInitJet, zeroJetData4]
    have hk_xy0 : ∀ j : Fin 3, XYJetZeroAt 0 p₀
        (fun z => linStage2RHS b hb c δJ₁_p z j / (-unitKerrKappa b)) := fun j v hv =>
      div_eq_zero_iff.mpr (Or.inl (hrhs_p j v hv))
    have hw1_k : (linStage3Step b hb c δJ_k).w1 (slicePt4 p₀) = 0 := by
      rw [hsl_eq]
      exact ((xyJetZeroAt_linStage3Step_kOnly b hb c hp₀ hδJk_sm
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩).1
        (hk_xy0 0) (hk_xy0 1) (hk_xy0 2)) 1 hv1
    unfold kerrW1RawPointwise
    change (linStage3Step b hb c δJ₂_p).w1 (slicePt4 p₀) = 0
    rw [hcongr.2.2.2.2.2.2.2.2.2.1, hlin3.2.2.2.2.2.2.2.2.2.1]
    dsimp [addJetData4]; rw [hw1_1, hw1_k, add_zero]
  have hBK : ∀ i : Fin 3, kerrBSubKOnlyPointwise b hb c H22 H23 H33 i p₀ = 0 := fun i => by
    have hJK_sm : JetSmoothOn4 (pSubKOnlyJet3 b H22 H23 H33) :=
      jetFamilySmoothOn4_pSubKOnly b (lift_sm h22) (lift_sm h23) (lift_sm h33)
    obtain ⟨_, _, _, _, _, _, hk22_cd, hk23_cd, hk33_cd, _⟩ :=
      contDiffOn_cylH4_of_jetSmoothOn4 hJK_sm
    exact linStage5SymRHS_zero_of_stage3_jet b hb c hp₀ hJK_sm
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      ⟨Jet4ZeroAt.zero _ _, Jet4ZeroAt.zero _ _, Jet4ZeroAt.zero _ _, Jet4ZeroAt.zero _ _⟩
      ⟨Jet4ZeroAt.zero _ _, Jet4ZeroAt.zero _ _,
       by rw [hsl_eq]; exact Jet4ZeroAt.of_xyJetZeroAt_projH4 hp₀ hv1 hk22_cd
            (xy22.mul hp₀ ew1 (lift_cd h22)),
       by rw [hsl_eq]; exact Jet4ZeroAt.of_xyJetZeroAt_projH4 hp₀ hv1 hk23_cd
            (xy23.mul hp₀ ew1 (lift_cd h23)),
       by rw [hsl_eq]; exact Jet4ZeroAt.of_xyJetZeroAt_projH4 hp₀ hv1 hk33_cd
            (xy33.mul hp₀ ew1 (lift_cd h33)),
       Jet4ZeroAt.zero _ _⟩
      ⟨by simp [pSubKOnlyJet3, zeroJetData4, pderiv4_const],
       by simp [pSubKOnlyJet3, zeroJetData4, pderiv4_const],
       by simp [pSubKOnlyJet3, zeroJetData4, pderiv4_const]⟩ i
  exact ⟨hF2, hK, hW1, hBK⟩

private lemma kerrPlanarOps_jet_zero_dirs2_omega (b : ℝ) (hb : |b| < 1) (c : Bool)
    {p₀ : Pt2} (hp₀ : p₀ ∈ stereoDisk2 4)
    {ω_in : Pt2 → ℝ}
    (hω : ContDiff ℝ smoothOrder ω_in)
    (hzω : ∀ l : Fin 6, iterPDeriv (dirs2 l) ω_in p₀ = 0) :
    (∀ i : Fin 3, kerrF2OmegaPointwise b hb c ω_in i p₀ = 0) ∧
    (∀ i : Fin 3, kerrBSubW1Pointwise b hb c ω_in i p₀ = 0) := by
  have hv1 : (1 : ℝ) ∈ Ioo (0 : ℝ) 2 := by norm_num
  have hsl_eq : slicePt4 p₀ = mkVec4 0 1 p₀.1 p₀.2 := rfl
  have lift_sm : ∀ {H : Pt2 → ℝ}, ContDiff ℝ smoothOrder H →
      ContDiff ℝ smoothOrder (Function.uncurry fun (_ : Pt2) (q : Pt2) => H q) :=
    fun hH => hH.comp contDiff_snd
  have lift_cd : ∀ {H : Pt2 → ℝ}, ContDiff ℝ smoothOrder H →
      ContDiffOn ℝ smoothOrder (fun z : Vec4 => H (z 2, z 3)) (cylH4 0 2) :=
    fun hH => (hH.comp (((coordCLM4 2).contDiff).prodMk ((coordCLM4 3).contDiff))).contDiffOn
  have xyω := xyJetZeroAt_of_dirs2_zero hω hzω
  have ewh : ContDiffOn ℝ smoothOrder (fun z => (1 / 2 : ℝ) * kerrExpWeight b (-1 / 2) z) (cylH4 0 2) :=
    contDiffOn_const.mul (contDiff_kerrExpWeight b (-1 / 2)).contDiffOn
  have ew1 : ContDiffOn ℝ smoothOrder (kerrExpWeight b (-1)) (cylH4 0 2) :=
    (contDiff_kerrExpWeight b (-1)).contDiffOn
  have hJω_sm : JetSmoothOn4 (qShearOmegaInitJet b ω_in) :=
    jetFamilySmoothOn4_qShearOmega b (lift_sm hω)
  have hrhs_ω := (linStage2RHS_xyJetZeroAt_of_stage0 (-unitKerrKappa b) b hb c hp₀ hJω_sm rfl
    (m := 0) (xyω.mul hp₀ ewh (lift_cd hω))
    (XYJetZeroAt.zero 2 p₀) (XYJetZeroAt.zero 2 p₀) (XYJetZeroAt.zero 2 p₀)).1 rfl
  refine ⟨fun i => by unfold kerrF2OmegaPointwise; rw [hsl_eq]; exact hrhs_ω i 1 hv1, fun i => ?_⟩
  have hJW_sm : JetSmoothOn4 (pSubW1OnlyJet3 b ω_in) :=
    jetFamilySmoothOn4_pSubW1Only b (lift_sm hω)
  obtain ⟨_, _, _, _, _, _, _, _, _, hw1_cd, _⟩ := contDiffOn_cylH4_of_jetSmoothOn4 hJW_sm
  exact linStage5SymRHS_zero_of_stage3_jet b hb c hp₀ hJW_sm
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    ⟨Jet4ZeroAt.zero _ _, Jet4ZeroAt.zero _ _, Jet4ZeroAt.zero _ _, Jet4ZeroAt.zero _ _⟩
    ⟨Jet4ZeroAt.zero _ _, Jet4ZeroAt.zero _ _,
     Jet4ZeroAt.zero _ _, Jet4ZeroAt.zero _ _, Jet4ZeroAt.zero _ _,
     by rw [hsl_eq]; exact Jet4ZeroAt.of_xyJetZeroAt_projH4 hp₀ hv1 hw1_cd
          (xyω.mul hp₀ ew1 (lift_cd hω))⟩
    ⟨by simp [pSubW1OnlyJet3, zeroJetData4, pderiv4_const],
     by simp [pSubW1OnlyJet3, zeroJetData4, pderiv4_const],
     by simp [pSubW1OnlyJet3, zeroJetData4, pderiv4_const]⟩ i

private def pSubStage3RemJet (b : ℝ) (hb : |b| < 1) (c : Bool) (H22 H23 H33 : Pt2 → ℝ) :
    DoubleNullJetData4 :=
  let δJ₁ := linStage1Step (-2 * unitKerrKappa b) b hb c (pSubInitJet b H22 H23 H33)
  let δJ₂ := linStage2Step b hb c δJ₁
  let δJ₃_full := linStage3Step b hb c δJ₂
  let K0 := kerrKFullPointwise b hb c H22 H23 H33 0
  let K1 := kerrKFullPointwise b hb c H22 H23 H33 1
  let K2 := kerrKFullPointwise b hb c H22 H23 H33 2
  let W1 := kerrW1RawPointwise b hb c H22 H23 H33
  addJetData4 δJ₃_full (smulJetData4 (-1) (addJetData4 (pSubKOnlyJet3 b K0 K1 K2) (pSubW1OnlyJet3 b W1)))

private lemma kerrRSub3_eq_stage5_rem (b : ℝ) (hb : |b| < 1) (c : Bool)
    {p₀ : Pt2} (hp₀ : p₀ ∈ stereoDisk2 4)
    {H22 H23 H33 : Pt2 → ℝ}
    (h22 : ContDiff ℝ smoothOrder H22) (h23 : ContDiff ℝ smoothOrder H23)
    (h33 : ContDiff ℝ smoothOrder H33) (i : Fin 3) :
    JetSmoothOn4 (pSubStage3RemJet b hb c H22 H23 H33) ∧
    kerrRSub3Pointwise b hb c H22 H23 H33 i p₀ =
      linStage5SymRHS b hb c (linStage4Step b hb c (pSubStage3RemJet b hb c H22 H23 H33))
        (slicePt4 p₀) i := by
  have hopen := isOpen_cylH4 0 2
  have lift_sm : ∀ {H : Pt2 → ℝ}, ContDiff ℝ smoothOrder H →
      ContDiff ℝ smoothOrder (Function.uncurry fun (_ : Pt2) (q : Pt2) => H q) :=
    fun hH => hH.comp contDiff_snd
  have hJ0_sm : JetSmoothOn4 (pSubInitJet b H22 H23 H33) :=
    jetFamilySmoothOn4_pSub b (lift_sm h22) (lift_sm h23) (lift_sm h33)
  let δJ₁ := linStage1Step (-2 * unitKerrKappa b) b hb c (pSubInitJet b H22 H23 H33)
  let δJ₂ := linStage2Step b hb c δJ₁
  let δJ₃_full := linStage3Step b hb c δJ₂
  let K0 := kerrKFullPointwise b hb c H22 H23 H33 0
  let K1 := kerrKFullPointwise b hb c H22 H23 H33 1
  let K2 := kerrKFullPointwise b hb c H22 H23 H33 2
  let W1 := kerrW1RawPointwise b hb c H22 H23 H33
  let δJ₃_K := pSubKOnlyJet3 b K0 K1 K2
  let δJ₃_W := pSubW1OnlyJet3 b W1
  have hJ1_sm : JetSmoothOn4 δJ₁ :=
    jetSmoothOn4_linStage1Step (-2 * unitKerrKappa b) b hb c hJ0_sm
  have hJ2_sm : JetSmoothOn4 δJ₂ := jetSmoothOn4_linStage2Step b hb c hJ1_sm
  have hJ3_sm : JetSmoothOn4 δJ₃_full := jetSmoothOn4_linStage3Step b hb c hJ2_sm
  obtain ⟨hops_3, _⟩ := contDiffOn_uncurry_kerrPlanarOps b hb c
  obtain ⟨_, hK_cd_all, hW_cd_all, _, _⟩ := hops_3 (lift_sm h22) (lift_sm h23) (lift_sm h33)
  have hJK_sm : JetSmoothOn4 δJ₃_K :=
    jetFamilySmoothOn4_pSubKOnly_on b
      (F22 := fun _ q => K0 q) (F23 := fun _ q => K1 q) (F33 := fun _ q => K2 q)
      (hK_cd_all 0).1 (hK_cd_all 1).1 (hK_cd_all 2).1
  have hJW_sm : JetSmoothOn4 δJ₃_W :=
    jetFamilySmoothOn4_pSubW1Only_on b (FW := fun _ q => W1 q) hW_cd_all.1
  have hJKW_sm : JetSmoothOn4 (addJetData4 δJ₃_K δJ₃_W) :=
    JetSmoothOn4.add hJK_sm hJW_sm
  have hJrem_sm : JetSmoothOn4 (pSubStage3RemJet b hb c H22 H23 H33) :=
    JetSmoothOn4.add hJ3_sm (JetSmoothOn4.smul (-1) hJKW_sm)
  refine ⟨hJrem_sm, ?_⟩
  have hz₀_cyl := (slicePt4_mem_cylH4_of_disk4 hp₀).1
  have hlin_KW := linStages_linear_on_cylH4 (-unitKerrKappa b) b hb c hJK_sm hJW_sm
  have hlin_m1 := linStages_linear_on_cylH4 (-unitKerrKappa b) b hb c hJKW_sm hJKW_sm
  have hlin_rem := linStages_linear_on_cylH4 (-unitKerrKappa b) b hb c hJ3_sm
    (JetSmoothOn4.smul (-1) hJKW_sm)
  have hcomb : ∀ (A B C D E F : DoubleNullJetData4),
      JetDataEqOn4 (cylH4 0 2) A (addJetData4 B C) →
      JetDataEqOn4 (cylH4 0 2) C (smulJetData4 (-1) D) →
      JetDataEqOn4 (cylH4 0 2) D (addJetData4 E F) →
      JetDataEqOn4 (cylH4 0 2) A (addJetData4 B (smulJetData4 (-1) (addJetData4 E F))) := by
    intro A B C D E F h1 h2 h3 z hz
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19⟩ := h1 z hz
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19⟩ := h2 z hz
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19⟩ := h3 z hz
    dsimp only [addJetData4, smulJetData4] at *
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith, by linarith, by linarith⟩
  have hst4_rem : JetDataEqOn4 (cylH4 0 2)
      (linStage4Step b hb c (pSubStage3RemJet b hb c H22 H23 H33))
      (addJetData4 (linStage4Step b hb c δJ₃_full)
        (smulJetData4 (-1) (addJetData4 (linStage4Step b hb c δJ₃_K)
          (linStage4Step b hb c δJ₃_W)))) :=
    hcomb _ _ _ _ _ _ hlin_rem.2.2.2.2.2.2.2.2.1 (hlin_m1.2.2.2.2.2.2.2.2.2.1 (-1))
      hlin_KW.2.2.2.2.2.2.2.2.1
  have hc5 := (linStages_congr_on hopen (fun _ hw => projH4_mem_cylH4.mpr hw)
    (-unitKerrKappa b) b hb c hst4_rem).2.2.2.2.2 (slicePt4 p₀) hz₀_cyl i
  have h4_3 : JetSmoothOn4 (linStage4Step b hb c δJ₃_full) :=
    jetSmoothOn4_linStage4Step b hb c hJ3_sm
  have h4_K : JetSmoothOn4 (linStage4Step b hb c δJ₃_K) :=
    jetSmoothOn4_linStage4Step b hb c hJK_sm
  have h4_W : JetSmoothOn4 (linStage4Step b hb c δJ₃_W) :=
    jetSmoothOn4_linStage4Step b hb c hJW_sm
  have h4_KW : JetSmoothOn4 (addJetData4 (linStage4Step b hb c δJ₃_K) (linStage4Step b hb c δJ₃_W)) :=
    JetSmoothOn4.add h4_K h4_W
  have hl5_1 := (linStages_linear_on_cylH4 (-unitKerrKappa b) b hb c h4_3
    (JetSmoothOn4.smul (-1) h4_KW)).2.2.2.2.2.2.2.2.2.2.1 (slicePt4 p₀) hz₀_cyl i
  have hl5_2 := (linStages_linear_on_cylH4 (-unitKerrKappa b) b hb c h4_KW
    h4_KW).2.2.2.2.2.2.2.2.2.2.2 (-1) (slicePt4 p₀) hz₀_cyl i
  have hl5_3 := (linStages_linear_on_cylH4 (-unitKerrKappa b) b hb c h4_K h4_W).2.2.2.2.2.2.2.2.2.2.1
    (slicePt4 p₀) hz₀_cyl i
  rw [hc5, hl5_1, hl5_2, hl5_3]
  unfold kerrRSub3Pointwise kerrF5Pointwise kerrBSubKOnlyPointwise kerrBSubW1Pointwise
  dsimp only [δJ₃_full, δJ₂, δJ₁, δJ₃_K, δJ₃_W, K0, K1, K2, W1]; ring

private lemma kerrPlanarOps_jet_zero_dirs3_rSub3 (b : ℝ) (hb : |b| < 1) (c : Bool)
    {p₀ : Pt2} (hp₀ : p₀ ∈ stereoDisk2 4)
    {H22 H23 H33 : Pt2 → ℝ}
    (h22 : ContDiff ℝ smoothOrder H22) (h23 : ContDiff ℝ smoothOrder H23)
    (h33 : ContDiff ℝ smoothOrder H33)
    (hz22 : ∀ l : Fin 10, iterPDeriv (dirs3 l) H22 p₀ = 0)
    (hz23 : ∀ l : Fin 10, iterPDeriv (dirs3 l) H23 p₀ = 0)
    (hz33 : ∀ l : Fin 10, iterPDeriv (dirs3 l) H33 p₀ = 0)
    (i : Fin 3) :
    kerrRSub3Pointwise b hb c H22 H23 H33 i p₀ = 0 := by
  have hopen := isOpen_cylH4 0 2
  have hv1 : (1 : ℝ) ∈ Ioo (0 : ℝ) 2 := by norm_num
  have hsl_eq : slicePt4 p₀ = mkVec4 0 1 p₀.1 p₀.2 := rfl
  have lift_sm : ∀ {H : Pt2 → ℝ}, ContDiff ℝ smoothOrder H →
      ContDiff ℝ smoothOrder (Function.uncurry fun (_ : Pt2) (q : Pt2) => H q) :=
    fun hH => hH.comp contDiff_snd
  have lift_cd : ∀ {H : Pt2 → ℝ}, ContDiff ℝ smoothOrder H →
      ContDiffOn ℝ smoothOrder (fun z : Vec4 => H (z 2, z 3)) (cylH4 0 2) :=
    fun hH => (hH.comp (((coordCLM4 2).contDiff).prodMk ((coordCLM4 3).contDiff))).contDiffOn
  have xy22 := xyJetZeroAt_of_dirs3_zero h22 hz22
  have xy23 := xyJetZeroAt_of_dirs3_zero h23 hz23
  have xy33 := xyJetZeroAt_of_dirs3_zero h33 hz33
  have ew1 : ContDiffOn ℝ smoothOrder (kerrExpWeight b (-1)) (cylH4 0 2) :=
    (contDiff_kerrExpWeight b (-1)).contDiffOn
  have ew2 : ContDiffOn ℝ smoothOrder (fun z => unitKerrKappa b * kerrExpWeight b (-2) z) (cylH4 0 2) :=
    contDiffOn_const.mul (contDiff_kerrExpWeight b (-2)).contDiffOn
  have hJ0_sm : JetSmoothOn4 (pSubInitJet b H22 H23 H33) :=
    jetFamilySmoothOn4_pSub b (lift_sm h22) (lift_sm h23) (lift_sm h33)
  let δJ₁ := linStage1Step (-2 * unitKerrKappa b) b hb c (pSubInitJet b H22 H23 H33)
  let δJ₂ := linStage2Step b hb c δJ₁
  let δJ₃_full := linStage3Step b hb c δJ₂
  let K0 := kerrKFullPointwise b hb c H22 H23 H33 0
  let K1 := kerrKFullPointwise b hb c H22 H23 H33 1
  let K2 := kerrKFullPointwise b hb c H22 H23 H33 2
  let W1 := kerrW1RawPointwise b hb c H22 H23 H33
  let δJ₃_K := pSubKOnlyJet3 b K0 K1 K2
  let δJ₃_W := pSubW1OnlyJet3 b W1
  let δJ₃_rem := pSubStage3RemJet b hb c H22 H23 H33
  have hJ1_sm : JetSmoothOn4 δJ₁ :=
    jetSmoothOn4_linStage1Step (-2 * unitKerrKappa b) b hb c hJ0_sm
  have hJ2_sm : JetSmoothOn4 δJ₂ := jetSmoothOn4_linStage2Step b hb c hJ1_sm
  have hJ3_sm : JetSmoothOn4 δJ₃_full := jetSmoothOn4_linStage3Step b hb c hJ2_sm
  obtain ⟨hops_3, _⟩ := contDiffOn_uncurry_kerrPlanarOps b hb c
  obtain ⟨_, hK_cd_all, hW_cd_all, _, _⟩ := hops_3 (lift_sm h22) (lift_sm h23) (lift_sm h33)
  have hJK_sm : JetSmoothOn4 δJ₃_K :=
    jetFamilySmoothOn4_pSubKOnly_on b
      (F22 := fun _ q => K0 q) (F23 := fun _ q => K1 q) (F33 := fun _ q => K2 q)
      (hK_cd_all 0).1 (hK_cd_all 1).1 (hK_cd_all 2).1
  have hJW_sm : JetSmoothOn4 δJ₃_W :=
    jetFamilySmoothOn4_pSubW1Only_on b (FW := fun _ q => W1 q) hW_cd_all.1
  obtain ⟨hJrem_sm, hR_eq⟩ := kerrRSub3_eq_stage5_rem b hb c hp₀ h22 h23 h33 i
  rw [hR_eq]
  have hg22_xy := xy22.mul hp₀ ew2 (lift_cd h22)
  have hg23_xy := xy23.mul hp₀ ew2 (lift_cd h23)
  have hg33_xy := xy33.mul hp₀ ew2 (lift_cd h33)
  obtain ⟨hb12_xy, hb13_xy⟩ := xyJetZeroAt_linStage1Step (-2 * unitKerrKappa b) b hb c hp₀
    hJ0_sm rfl (XYJetZeroAt.zero 3 p₀) hg22_xy hg23_xy hg33_xy
  have hrhs2_xy1 := (linStage2RHS_xyJetZeroAt_of_stage0 (-2 * unitKerrKappa b) b hb c hp₀
    hJ0_sm rfl (m := 1) (XYJetZeroAt.zero 3 p₀) hg22_xy hg23_xy hg33_xy).2 rfl
  obtain ⟨_, hrem_22, hrem_23, hrem_33, hrem_b12, hrem_b13,
    hrem_k22, hrem_k23, hrem_k33, hrem_w1, _⟩ := contDiffOn_cylH4_of_jetSmoothOn4 hJrem_sm
  obtain ⟨_, _, _, _, _, _, h2_k22, h2_k23, h2_k33, _⟩ := contDiffOn_cylH4_of_jetSmoothOn4 hJ2_sm
  obtain ⟨_, _, _, _, _, _, _, _, _, h3_w1, _⟩ := contDiffOn_cylH4_of_jetSmoothOn4 hJ3_sm
  obtain ⟨_, _, _, _, _, _, hK_k22, hK_k23, hK_k33, _⟩ := contDiffOn_cylH4_of_jetSmoothOn4 hJK_sm
  obtain ⟨_, _, _, _, _, _, _, _, _, hW_w1, _⟩ := contDiffOn_cylH4_of_jetSmoothOn4 hJW_sm
  have hk22_xy1 : XYJetZeroAt 1 p₀ δJ₂.k22 := by
    have hrew : δJ₂.k22 = fun z => (-unitKerrKappa b)⁻¹ * linStage2RHS b hb c δJ₁ z 0 := by
      ext z; dsimp [δJ₂, linStage2Step]; ring
    rw [hrew]; exact (hrhs2_xy1 0).const_mul hp₀ (-unitKerrKappa b)⁻¹
      (contDiffOn_linStage2RHS_of_jetSmoothOn4 b hb c hJ1_sm 0)
  have hk23_xy1 : XYJetZeroAt 1 p₀ δJ₂.k23 := by
    have hrew : δJ₂.k23 = fun z => (-unitKerrKappa b)⁻¹ * linStage2RHS b hb c δJ₁ z 1 := by
      ext z; dsimp [δJ₂, linStage2Step]; ring
    rw [hrew]; exact (hrhs2_xy1 1).const_mul hp₀ (-unitKerrKappa b)⁻¹
      (contDiffOn_linStage2RHS_of_jetSmoothOn4 b hb c hJ1_sm 1)
  have hk33_xy1 : XYJetZeroAt 1 p₀ δJ₂.k33 := by
    have hrew : δJ₂.k33 = fun z => (-unitKerrKappa b)⁻¹ * linStage2RHS b hb c δJ₁ z 2 := by
      ext z; dsimp [δJ₂, linStage2Step]; ring
    rw [hrew]; exact (hrhs2_xy1 2).const_mul hp₀ (-unitKerrKappa b)⁻¹
      (contDiffOn_linStage2RHS_of_jetSmoothOn4 b hb c hJ1_sm 2)
  have slice_lift_xy1 : ∀ {f : Vec4 → ℝ}, ContDiffOn ℝ smoothOrder f (cylH4 0 2) →
      XYJetZeroAt 1 p₀ f → XYJetZeroAt 1 p₀ (fun z => f (slicePt4 (z 2, z 3))) := by
    intro f hf hxy
    have hmap : MapsTo (fun z : Vec4 => slicePt4 (z 2, z 3)) (cylH4 0 2) (cylH4 0 2) :=
      fun z hz => (slicePt4_mem_cylH4_of_disk4 (by simpa [stereoDisk2, normSq2] using hz.2)).1
    have hsm_sl : ContDiff ℝ smoothOrder (fun z : Vec4 => slicePt4 (z 2, z 3)) :=
      contDiff_slicePt4.comp (((coordCLM4 2).contDiff).prodMk ((coordCLM4 3).contDiff))
    have hd_sl : ∀ (k : Fin 4), (k = 2 ∨ k = 3) →
        EqOn (fun z => pderiv4 k f (slicePt4 (z 2, z 3)))
          (pderiv4 k (fun z => f (slicePt4 (z 2, z 3)))) (cylH4 0 2) := by
      intro k hk z hz
      have hdf_sl : DifferentiableAt ℝ f (slicePt4 (z 2, z 3)) :=
        (hf.contDiffAt (hopen.mem_nhds (hmap hz))).differentiableAt (by simp [smoothOrder])
      have hd_comp : DifferentiableAt ℝ (fun w => f (slicePt4 (w 2, w 3))) z :=
        hdf_sl.comp z (hsm_sl.differentiable (by simp [smoothOrder]) z)
      have hsh : ∀ s : ℝ, slicePt4 ((z + s • basisVec4 k) 2, (z + s • basisVec4 k) 3) =
          slicePt4 (z 2, z 3) + s • basisVec4 k := by
        intro s; rcases hk with rfl | rfl <;>
          (ext m; fin_cases m <;> simp [slicePt4, basisVec4_apply])
      have hline : HasDerivAt (fun s : ℝ => f (slicePt4 ((z + s • basisVec4 k) 2, (z + s • basisVec4 k) 3)))
          (pderiv4 k f (slicePt4 (z 2, z 3))) 0 := by
        simp_rw [hsh]
        have hfd : HasFDerivAt f (fderiv ℝ f (slicePt4 (z 2, z 3)))
            (slicePt4 (z 2, z 3) + (0 : ℝ) • basisVec4 k) := by simpa using hdf_sl.hasFDerivAt
        exact hfd.comp_hasDerivAt 0 (hasDerivAt_shift_basisVec4 (slicePt4 (z 2, z 3)) k 0)
      exact (pderiv4_eq_of_hasDerivAt hd_comp hline).symm
    refine ⟨fun _ _ => by change f (mkVec4 0 1 p₀.1 p₀.2) = 0; exact hxy.1 1 hv1,
      (XYJetZeroAt.congr_on hp₀ (hd_sl 2 (Or.inl rfl))
        fun _ _ => by change pderiv4 2 f (mkVec4 0 1 p₀.1 p₀.2) = 0; exact hxy.2.1 1 hv1),
      (XYJetZeroAt.congr_on hp₀ (hd_sl 3 (Or.inr rfl))
        fun _ _ => by change pderiv4 3 f (mkVec4 0 1 p₀.1 p₀.2) = 0; exact hxy.2.2 1 hv1)⟩
  have hw1_xy1 : XYJetZeroAt 1 p₀ δJ₃_full.w1 := by
    let δJ_k : DoubleNullJetData4 :=
      { zeroJetData4 with k22 := δJ₂.k22, k23 := δJ₂.k23, k33 := δJ₂.k33 }
    have hδJk_sm : JetSmoothOn4 δJ_k :=
      ⟨contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const,
       contDiffOn_const, contDiffOn_const, hJ2_sm.hk22, hJ2_sm.hk23, hJ2_sm.hk33,
       contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const,
       contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const⟩
    have heq2 : JetDataEqOn4 (cylH4 0 2) δJ₂ (addJetData4 δJ₁ δJ_k) := fun z _ =>
      ⟨by dsimp only [δJ₂, linStage2Step, addJetData4, δJ_k, zeroJetData4]; ring,
       by dsimp only [δJ₂, linStage2Step, addJetData4, δJ_k, zeroJetData4]; ring,
       by dsimp only [δJ₂, linStage2Step, addJetData4, δJ_k, zeroJetData4]; ring,
       by dsimp only [δJ₂, linStage2Step, addJetData4, δJ_k, zeroJetData4]; ring,
       by dsimp only [δJ₂, linStage2Step, addJetData4, δJ_k, zeroJetData4]; ring,
       by dsimp only [δJ₂, linStage2Step, addJetData4, δJ_k, zeroJetData4]; ring,
       by dsimp only [δJ_k, addJetData4, δJ₁, linStage1Step]; ring,
       by dsimp only [δJ_k, addJetData4, δJ₁, linStage1Step]; ring,
       by dsimp only [δJ_k, addJetData4, δJ₁, linStage1Step]; ring,
       by dsimp only [δJ₂, linStage2Step, addJetData4, δJ_k, zeroJetData4, δJ₁, linStage1Step]; ring,
       by dsimp only [δJ₂, linStage2Step, addJetData4, δJ_k, zeroJetData4, δJ₁, linStage1Step]; ring,
       by dsimp only [δJ₂, linStage2Step, addJetData4, δJ_k, zeroJetData4, δJ₁, linStage1Step]; ring,
       by dsimp only [δJ₂, linStage2Step, addJetData4, δJ_k, zeroJetData4, δJ₁, linStage1Step]; ring,
       by dsimp only [δJ₂, linStage2Step, addJetData4, δJ_k, zeroJetData4, δJ₁, linStage1Step]; ring,
       by dsimp only [δJ₂, linStage2Step, addJetData4, δJ_k, zeroJetData4, δJ₁, linStage1Step]; ring,
       by dsimp only [δJ₂, linStage2Step, addJetData4, δJ_k, zeroJetData4, δJ₁, linStage1Step]; ring,
       by dsimp only [δJ₂, linStage2Step, addJetData4, δJ_k, zeroJetData4, δJ₁, linStage1Step]; ring,
       by dsimp only [δJ₂, linStage2Step, addJetData4, δJ_k, zeroJetData4, δJ₁, linStage1Step]; ring,
       by dsimp only [δJ₂, linStage2Step, addJetData4, δJ_k, zeroJetData4, δJ₁, linStage1Step]; ring⟩
    have hcongr := (linStages_congr_on hopen (fun _ hw => projH4_mem_cylH4.mpr hw)
      (-unitKerrKappa b) b hb c heq2).2.2.2.1
    have hlin3 := (linStages_linear_on_cylH4 (-unitKerrKappa b) b hb c hJ1_sm hδJk_sm).2.2.2.2.2.2.1
    have hw1_sum_eq : EqOn (fun z => (linStage3Step b hb c δJ₁).w1 z + (linStage3Step b hb c δJ_k).w1 z)
        δJ₃_full.w1 (cylH4 0 2) := fun z hz =>
      ((hlin3 z hz).2.2.2.2.2.2.2.2.2.1).symm.trans (hcongr z hz).2.2.2.2.2.2.2.2.2.1.symm
    obtain ⟨_, h1_22, h1_23, h1_33, h1_b12, h1_b13, _⟩ := contDiffOn_cylH4_of_jetSmoothOn4 hJ1_sm
    obtain ⟨_, _, _, hst2_f, _⟩ := jetFamilySmoothOn4_unitKerrVacJet b hb c
    let J₂ := (unitKerrVacJet b hb c).toStage2
    obtain ⟨hU2_open, hH2_mem, hg2_cd, hg2_det, _⟩ := unitKerrStage_domain_and_smooth b hb c J₂
      (fun k => (unitKerrVacJet_forall_nat_cd b hb c k).toStage2) rfl
    have hR2_unproj_cd : ContDiffOn ℝ smoothOrder
        (fun z => linRicci4 (jetDoubleNullMetric4 J₂) (linJetMetric4 J₂ δJ₁) z 0 1)
        (jetDoubleNullDomain4 0 2 J₂) :=
      contDiffOn_pull_pt2_zero_on
        ((contDiffOn_uncurry_linRicci4 (W := Set.univ ×ˢ jetDoubleNullDomain4 0 2 J₂)
          (g₀ := jetDoubleNullMetric4 J₂) (g₁ := fun (_ : Pt2) => linJetMetric4 J₂ δJ₁)
          (isOpen_univ.prod hU2_open)
          (fun r s => (hg2_cd r s).comp contDiff_snd.contDiffOn fun _ hq => hq.2.1)
          (fun _ hq => hg2_det _ hq.2)
          (fun r s => (contDiffOn_uncurry_linJetMetric4 (J₀ := J₂) (δJ := fun _ => δJ₁) hst2_f hJ1_sm r s).mono
            fun _ hq => ⟨trivial, hq.2.1⟩)).1 0 1)
    have hR2_p_cd : ContDiffOn ℝ smoothOrder
        (fun z => linRicci4 (jetDoubleNullMetric4 J₂) (linJetMetric4 J₂ δJ₁) (projH4 z) 0 1)
        (cylH4 0 2) :=
      (contDiffOn_stage_linRicci_projH4_of_jetSmoothOn4 b hb c J₂
        (fun k => (unitKerrVacJet_forall_nat_cd b hb c k).toStage2) rfl hst2_f hJ1_sm).1 0 1
    have hw1_1_xy : XYJetZeroAt 1 p₀ (linStage3Step b hb c δJ₁).w1 := by
      have hRp_xy : XYJetZeroAt 1 p₀
          (fun z => linRicci4 (jetDoubleNullMetric4 J₂) (linJetMetric4 J₂ δJ₁) (projH4 z) 0 1) :=
        xyJetZeroAt_one_of_forall_jet4ZeroAt_one fun v hv => by
          let z₀ := mkVec4 0 v p₀.1 p₀.2
          have hz₀_cyl := mkVec4_zero_mem_cylH4 hp₀ hv
          have hz₀_dom := hH2_mem z₀ hz₀_cyl (by simp [z₀])
          exact (Jet4ZeroAt.linRicci4 hU2_open hz₀_dom
            (fun r s => (hg2_cd r s).mono fun _ hw => hw.1) hg2_det
            (fun r s => (contDiffOn_linJetMetric4_of_jetSmoothOn4 hst2_f hJ1_sm r s).mono
              fun _ hw => hw.1)
            (fun r s => (jet4ZeroAt_linJetMetric4_of_fields hst2_f hJ1_sm
              ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hz₀_cyl (by simp [z₀]) (m := 2) (by omega)
              ⟨Jet4ZeroAt.zero _ _,
               Jet4ZeroAt.of_xyJetZeroAt_projH4 hp₀ hv h1_22 hg22_xy,
               Jet4ZeroAt.of_xyJetZeroAt_projH4 hp₀ hv h1_23 hg23_xy,
               Jet4ZeroAt.of_xyJetZeroAt_projH4 hp₀ hv h1_33 hg33_xy⟩
              ⟨Jet4ZeroAt.of_xyJetZeroAt_projH4 hp₀ hv h1_b12 hb12_xy,
               Jet4ZeroAt.of_xyJetZeroAt_projH4 hp₀ hv h1_b13 hb13_xy,
               Jet4ZeroAt.zero _ _, Jet4ZeroAt.zero _ _, Jet4ZeroAt.zero _ _, Jet4ZeroAt.zero _ _⟩
              ⟨Jet4ZeroAt.zero _ _, Jet4ZeroAt.zero _ _⟩ r s).congr_on hU2_open hz₀_dom
                fun _ _ => rfl) 0 1).comp_projH4_one hU2_open hz₀_dom (by simp [z₀]) hR2_unproj_cd
      refine (hRp_xy.const_mul hp₀ ((1 / 2 : ℝ) / (-unitKerrKappa b)) hR2_p_cd).congr_on hp₀
        fun z _ => ?_
      unfold linStage3Step; dsimp only [δJ₁, linStage1Step, pSubInitJet, zeroJetData4]; ring
    have hw1_k_xy : XYJetZeroAt 1 p₀ (linStage3Step b hb c δJ_k).w1 :=
      (xyJetZeroAt_linStage3Step_kOnly b hb c hp₀ hδJk_sm
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩).2
        hk22_xy1 hk23_xy1 hk33_xy1
    have hw1_1_cd := (contDiffOn_cylH4_of_jetSmoothOn4 (jetSmoothOn4_linStage3Step b hb c hJ1_sm)).2.2.2.2.2.2.2.2.2.1
    have hw1_k_cd := (contDiffOn_cylH4_of_jetSmoothOn4 (jetSmoothOn4_linStage3Step b hb c hδJk_sm)).2.2.2.2.2.2.2.2.2.1
    exact (hw1_1_xy.add hp₀ hw1_1_cd hw1_k_cd hw1_k_xy).congr_on hp₀ hw1_sum_eq
  have hK0_eq : ∀ q : Pt2, kerrKFullPointwise b hb c H22 H23 H33 0 q =
      (linStage2Step b hb c (linStage1Step (-2 * unitKerrKappa b) b hb c (pSubInitJet b H22 H23 H33))).k22 (slicePt4 q) :=
    fun _ => rfl
  have hK1_eq : ∀ q : Pt2, kerrKFullPointwise b hb c H22 H23 H33 1 q =
      (linStage2Step b hb c (linStage1Step (-2 * unitKerrKappa b) b hb c (pSubInitJet b H22 H23 H33))).k23 (slicePt4 q) :=
    fun _ => rfl
  have hK2_eq : ∀ q : Pt2, kerrKFullPointwise b hb c H22 H23 H33 2 q =
      (linStage2Step b hb c (linStage1Step (-2 * unitKerrKappa b) b hb c (pSubInitJet b H22 H23 H33))).k33 (slicePt4 q) :=
    fun _ => rfl
  have hW1_eq : ∀ q : Pt2, kerrW1RawPointwise b hb c H22 H23 H33 q =
      (linStage3Step b hb c (linStage2Step b hb c (linStage1Step (-2 * unitKerrKappa b) b hb c (pSubInitJet b H22 H23 H33)))).w1 (slicePt4 q) :=
    fun _ => rfl
  have hsq_sl : ∀ q : Pt2, slicePt4 ((slicePt4 q) 2, (slicePt4 q) 3) = slicePt4 q := fun q => by
    ext m; fin_cases m <;> simp [slicePt4]
  have hk22_rem_j2 : Jet4ZeroAt 2 (slicePt4 p₀) (fun z => δJ₃_rem.k22 (projH4 z)) := by
    refine Jet4ZeroAt.of_xyJetZeroAt_one_and_slice_zero hp₀ hrem_k22 ?_ fun q _ => ?_
    · have hrew : δJ₃_rem.k22 = fun z => δJ₂.k22 z - kerrExpWeight b (-1) z * δJ₂.k22 (slicePt4 (z 2, z 3)) := by
        ext z; dsimp only [δJ₃_rem, pSubStage3RemJet, δJ₃_full, δJ₂, δJ₁, linStage3Step, addJetData4, smulJetData4,
          pSubKOnlyJet3, pSubW1OnlyJet3, zeroJetData4]; rw [hK0_eq]; ring
      rw [hrew]
      exact hk22_xy1.sub hp₀ h2_k22 hK_k22 ((slice_lift_xy1 h2_k22 hk22_xy1).mul hp₀ ew1
        (h2_k22.comp (contDiff_slicePt4.comp (((coordCLM4 2).contDiff).prodMk ((coordCLM4 3).contDiff))).contDiffOn
          fun z hz => (slicePt4_mem_cylH4_of_disk4 (by simpa [stereoDisk2, normSq2] using hz.2)).1))
    · dsimp only [δJ₃_rem, pSubStage3RemJet, δJ₃_full, δJ₂, δJ₁, linStage3Step, addJetData4, smulJetData4,
        pSubKOnlyJet3, pSubW1OnlyJet3, zeroJetData4]
      rw [hK0_eq, kerrExpWeight_slicePt4, hsq_sl]; ring
  have hk23_rem_j2 : Jet4ZeroAt 2 (slicePt4 p₀) (fun z => δJ₃_rem.k23 (projH4 z)) := by
    refine Jet4ZeroAt.of_xyJetZeroAt_one_and_slice_zero hp₀ hrem_k23 ?_ fun q _ => ?_
    · have hrew : δJ₃_rem.k23 = fun z => δJ₂.k23 z - kerrExpWeight b (-1) z * δJ₂.k23 (slicePt4 (z 2, z 3)) := by
        ext z; dsimp only [δJ₃_rem, pSubStage3RemJet, δJ₃_full, δJ₂, δJ₁, linStage3Step, addJetData4, smulJetData4,
          pSubKOnlyJet3, pSubW1OnlyJet3, zeroJetData4]; rw [hK1_eq]; ring
      rw [hrew]
      exact hk23_xy1.sub hp₀ h2_k23 hK_k23 ((slice_lift_xy1 h2_k23 hk23_xy1).mul hp₀ ew1
        (h2_k23.comp (contDiff_slicePt4.comp (((coordCLM4 2).contDiff).prodMk ((coordCLM4 3).contDiff))).contDiffOn
          fun z hz => (slicePt4_mem_cylH4_of_disk4 (by simpa [stereoDisk2, normSq2] using hz.2)).1))
    · dsimp only [δJ₃_rem, pSubStage3RemJet, δJ₃_full, δJ₂, δJ₁, linStage3Step, addJetData4, smulJetData4,
        pSubKOnlyJet3, pSubW1OnlyJet3, zeroJetData4]
      rw [hK1_eq, kerrExpWeight_slicePt4, hsq_sl]; ring
  have hk33_rem_j2 : Jet4ZeroAt 2 (slicePt4 p₀) (fun z => δJ₃_rem.k33 (projH4 z)) := by
    refine Jet4ZeroAt.of_xyJetZeroAt_one_and_slice_zero hp₀ hrem_k33 ?_ fun q _ => ?_
    · have hrew : δJ₃_rem.k33 = fun z => δJ₂.k33 z - kerrExpWeight b (-1) z * δJ₂.k33 (slicePt4 (z 2, z 3)) := by
        ext z; dsimp only [δJ₃_rem, pSubStage3RemJet, δJ₃_full, δJ₂, δJ₁, linStage3Step, addJetData4, smulJetData4,
          pSubKOnlyJet3, pSubW1OnlyJet3, zeroJetData4]; rw [hK2_eq]; ring
      rw [hrew]
      exact hk33_xy1.sub hp₀ h2_k33 hK_k33 ((slice_lift_xy1 h2_k33 hk33_xy1).mul hp₀ ew1
        (h2_k33.comp (contDiff_slicePt4.comp (((coordCLM4 2).contDiff).prodMk ((coordCLM4 3).contDiff))).contDiffOn
          fun z hz => (slicePt4_mem_cylH4_of_disk4 (by simpa [stereoDisk2, normSq2] using hz.2)).1))
    · dsimp only [δJ₃_rem, pSubStage3RemJet, δJ₃_full, δJ₂, δJ₁, linStage3Step, addJetData4, smulJetData4,
        pSubKOnlyJet3, pSubW1OnlyJet3, zeroJetData4]
      rw [hK2_eq, kerrExpWeight_slicePt4, hsq_sl]; ring
  have hw1_rem_j2 : Jet4ZeroAt 2 (slicePt4 p₀) (fun z => δJ₃_rem.w1 (projH4 z)) := by
    refine Jet4ZeroAt.of_xyJetZeroAt_one_and_slice_zero hp₀ hrem_w1 ?_ fun q _ => ?_
    · have hrew : δJ₃_rem.w1 = fun z => δJ₃_full.w1 z - kerrExpWeight b (-1) z * δJ₃_full.w1 (slicePt4 (z 2, z 3)) := by
        ext z; dsimp only [δJ₃_rem, pSubStage3RemJet, δJ₃_full, δJ₂, δJ₁, addJetData4, smulJetData4,
          pSubKOnlyJet3, pSubW1OnlyJet3, zeroJetData4]; rw [hW1_eq]; ring
      rw [hrew]
      exact hw1_xy1.sub hp₀ h3_w1 hW_w1 ((slice_lift_xy1 h3_w1 hw1_xy1).mul hp₀ ew1
        (h3_w1.comp (contDiff_slicePt4.comp (((coordCLM4 2).contDiff).prodMk ((coordCLM4 3).contDiff))).contDiffOn
          fun z hz => (slicePt4_mem_cylH4_of_disk4 (by simpa [stereoDisk2, normSq2] using hz.2)).1))
    · dsimp only [δJ₃_rem, pSubStage3RemJet, δJ₃_full, δJ₂, δJ₁, addJetData4, smulJetData4,
        pSubKOnlyJet3, pSubW1OnlyJet3, zeroJetData4]
      rw [hW1_eq, kerrExpWeight_slicePt4, hsq_sl]; ring
  have h3_Ω : δJ₃_full.Ω₀ = fun _ => 0 := rfl
  have h3_g22 : δJ₃_full.g22 = (pSubInitJet b H22 H23 H33).g22 := rfl
  have h3_g23 : δJ₃_full.g23 = (pSubInitJet b H22 H23 H33).g23 := rfl
  have h3_g33 : δJ₃_full.g33 = (pSubInitJet b H22 H23 H33).g33 := rfl
  have h3_b12 : δJ₃_full.b12 = δJ₁.b12 := rfl
  have h3_b13 : δJ₃_full.b13 = δJ₁.b13 := rfl
  have h3_b22 : δJ₃_full.b22 = fun _ => 0 := rfl
  have h3_b23 : δJ₃_full.b23 = fun _ => 0 := rfl
  have h3_h22 : δJ₃_full.h22 = fun _ => 0 := rfl
  have h3_h23 : δJ₃_full.h23 = fun _ => 0 := rfl
  have h3_h33 : δJ₃_full.h33 = fun _ => 0 := rfl
  have h3_w2 : δJ₃_full.w2 = fun _ => 0 := rfl
  have h3_b32 : δJ₃_full.b32 = fun _ => 0 := rfl
  have h3_b33 : δJ₃_full.b33 = fun _ => 0 := rfl
  have h3_tau3 : δJ₃_full.tau3 = fun _ => 0 := rfl
  have hrem_g_eq : δJ₃_rem.Ω₀ = (fun _ => 0) ∧
      δJ₃_rem.g22 = (pSubInitJet b H22 H23 H33).g22 ∧
      δJ₃_rem.g23 = (pSubInitJet b H22 H23 H33).g23 ∧
      δJ₃_rem.g33 = (pSubInitJet b H22 H23 H33).g33 ∧
      δJ₃_rem.b12 = δJ₁.b12 ∧ δJ₃_rem.b13 = δJ₁.b13 :=
    ⟨by ext z; dsimp only [δJ₃_rem, pSubStage3RemJet, addJetData4, smulJetData4,
          pSubKOnlyJet3, pSubW1OnlyJet3, zeroJetData4]; rw [h3_Ω]; ring,
     by ext z; dsimp only [δJ₃_rem, pSubStage3RemJet, addJetData4, smulJetData4,
          pSubKOnlyJet3, pSubW1OnlyJet3, zeroJetData4]; rw [h3_g22]; ring,
     by ext z; dsimp only [δJ₃_rem, pSubStage3RemJet, addJetData4, smulJetData4,
          pSubKOnlyJet3, pSubW1OnlyJet3, zeroJetData4]; rw [h3_g23]; ring,
     by ext z; dsimp only [δJ₃_rem, pSubStage3RemJet, addJetData4, smulJetData4,
          pSubKOnlyJet3, pSubW1OnlyJet3, zeroJetData4]; rw [h3_g33]; ring,
     by ext z; dsimp only [δJ₃_rem, pSubStage3RemJet, addJetData4, smulJetData4,
          pSubKOnlyJet3, pSubW1OnlyJet3, zeroJetData4]; rw [h3_b12]; ring,
     by ext z; dsimp only [δJ₃_rem, pSubStage3RemJet, addJetData4, smulJetData4,
          pSubKOnlyJet3, pSubW1OnlyJet3, zeroJetData4]; rw [h3_b13]; ring⟩
  exact linStage5SymRHS_zero_of_stage3_jet b hb c hp₀ hJrem_sm
    ⟨by ext z; dsimp only [δJ₃_rem, pSubStage3RemJet, addJetData4, smulJetData4,
          pSubKOnlyJet3, pSubW1OnlyJet3, zeroJetData4]; rw [h3_b22]; ring,
     by ext z; dsimp only [δJ₃_rem, pSubStage3RemJet, addJetData4, smulJetData4,
          pSubKOnlyJet3, pSubW1OnlyJet3, zeroJetData4]; rw [h3_b23]; ring,
     by ext z; dsimp only [δJ₃_rem, pSubStage3RemJet, addJetData4, smulJetData4,
          pSubKOnlyJet3, pSubW1OnlyJet3, zeroJetData4]; rw [h3_h22]; ring,
     by ext z; dsimp only [δJ₃_rem, pSubStage3RemJet, addJetData4, smulJetData4,
          pSubKOnlyJet3, pSubW1OnlyJet3, zeroJetData4]; rw [h3_h23]; ring,
     by ext z; dsimp only [δJ₃_rem, pSubStage3RemJet, addJetData4, smulJetData4,
          pSubKOnlyJet3, pSubW1OnlyJet3, zeroJetData4]; rw [h3_h33]; ring,
     by ext z; dsimp only [δJ₃_rem, pSubStage3RemJet, addJetData4, smulJetData4,
          pSubKOnlyJet3, pSubW1OnlyJet3, zeroJetData4]; rw [h3_w2]; ring,
     by ext z; dsimp only [δJ₃_rem, pSubStage3RemJet, addJetData4, smulJetData4,
          pSubKOnlyJet3, pSubW1OnlyJet3, zeroJetData4]; rw [h3_b32]; ring,
     by ext z; dsimp only [δJ₃_rem, pSubStage3RemJet, addJetData4, smulJetData4,
          pSubKOnlyJet3, pSubW1OnlyJet3, zeroJetData4]; rw [h3_b33]; ring,
     by ext z; dsimp only [δJ₃_rem, pSubStage3RemJet, addJetData4, smulJetData4,
          pSubKOnlyJet3, pSubW1OnlyJet3, zeroJetData4]; rw [h3_tau3]; ring⟩
    ⟨by rw [hrem_g_eq.1]; exact Jet4ZeroAt.zero _ _,
     by rw [hsl_eq]; exact Jet4ZeroAt.of_xyJetZeroAt_projH4 hp₀ hv1 hrem_22
          (hrem_g_eq.2.1 ▸ hg22_xy),
     by rw [hsl_eq]; exact Jet4ZeroAt.of_xyJetZeroAt_projH4 hp₀ hv1 hrem_23
          (hrem_g_eq.2.2.1 ▸ hg23_xy),
     by rw [hsl_eq]; exact Jet4ZeroAt.of_xyJetZeroAt_projH4 hp₀ hv1 hrem_33
          (hrem_g_eq.2.2.2.1 ▸ hg33_xy)⟩
    ⟨by rw [hsl_eq]; exact Jet4ZeroAt.of_xyJetZeroAt_projH4 hp₀ hv1 hrem_b12
          (hrem_g_eq.2.2.2.2.1 ▸ hb12_xy),
     by rw [hsl_eq]; exact Jet4ZeroAt.of_xyJetZeroAt_projH4 hp₀ hv1 hrem_b13
          (hrem_g_eq.2.2.2.2.2 ▸ hb13_xy),
     hk22_rem_j2, hk23_rem_j2, hk33_rem_j2, hw1_rem_j2⟩
    ⟨by rw [hsl_eq, hrem_g_eq.2.1]; exact ((hg22_xy.of_le (by omega : 0 ≤ 3)).pderiv4_one hp₀
          (ew2.mul (lift_cd h22))) 1 hv1,
     by rw [hsl_eq, hrem_g_eq.2.2.1]; exact ((hg23_xy.of_le (by omega : 0 ≤ 3)).pderiv4_one hp₀
          (ew2.mul (lift_cd h23))) 1 hv1,
     by rw [hsl_eq, hrem_g_eq.2.2.2.1]; exact ((hg33_xy.of_le (by omega : 0 ≤ 3)).pderiv4_one hp₀
          (ew2.mul (lift_cd h33))) 1 hv1⟩ i

/-- **All 7 Pointwise Jet-Locality Vanishing Theorems on `stereoDisk2 4`**:
- `dirs2` (`≤ 2`) vanishing at `p₀` annihilates `kerrF2Sym2Pointwise`, `kerrF2OmegaPointwise`,
  `kerrKFullPointwise`, `kerrW1RawPointwise`, `kerrBSubKOnlyPointwise`, and `kerrBSubW1Pointwise`;
- `dirs3` (`≤ 3`) vanishing at `p₀` annihilates `kerrRSub3Pointwise`. -/
theorem kerrPlanarOps_jet_zero (b : ℝ) (hb : |b| < 1) (c : Bool)
    {p₀ : Pt2} (hp₀ : p₀ ∈ stereoDisk2 4) :
    (∀ {H22 H23 H33 : Pt2 → ℝ},
      ContDiff ℝ smoothOrder H22 → ContDiff ℝ smoothOrder H23 → ContDiff ℝ smoothOrder H33 →
      (∀ l : Fin 6, iterPDeriv (dirs2 l) H22 p₀ = 0) →
      (∀ l : Fin 6, iterPDeriv (dirs2 l) H23 p₀ = 0) →
      (∀ l : Fin 6, iterPDeriv (dirs2 l) H33 p₀ = 0) →
      (∀ i : Fin 3, kerrF2Sym2Pointwise b hb c H22 H23 H33 i p₀ = 0) ∧
      (∀ i : Fin 3, kerrKFullPointwise b hb c H22 H23 H33 i p₀ = 0) ∧
      kerrW1RawPointwise b hb c H22 H23 H33 p₀ = 0 ∧
      (∀ i : Fin 3, kerrBSubKOnlyPointwise b hb c H22 H23 H33 i p₀ = 0)) ∧
    (∀ {ω_in : Pt2 → ℝ},
      ContDiff ℝ smoothOrder ω_in →
      (∀ l : Fin 6, iterPDeriv (dirs2 l) ω_in p₀ = 0) →
      (∀ i : Fin 3, kerrF2OmegaPointwise b hb c ω_in i p₀ = 0) ∧
      (∀ i : Fin 3, kerrBSubW1Pointwise b hb c ω_in i p₀ = 0)) ∧
    (∀ {H22 H23 H33 : Pt2 → ℝ},
      ContDiff ℝ smoothOrder H22 → ContDiff ℝ smoothOrder H23 → ContDiff ℝ smoothOrder H33 →
      (∀ l : Fin 10, iterPDeriv (dirs3 l) H22 p₀ = 0) →
      (∀ l : Fin 10, iterPDeriv (dirs3 l) H23 p₀ = 0) →
      (∀ l : Fin 10, iterPDeriv (dirs3 l) H33 p₀ = 0) →
      ∀ i : Fin 3, kerrRSub3Pointwise b hb c H22 H23 H33 i p₀ = 0) :=
  ⟨fun h22 h23 h33 hz22 hz23 hz33 =>
    kerrPlanarOps_jet_zero_dirs2_sym2 b hb c hp₀ h22 h23 h33 hz22 hz23 hz33,
   fun hω hzω =>
    kerrPlanarOps_jet_zero_dirs2_omega b hb c hp₀ hω hzω,
   fun h22 h23 h33 hz22 hz23 hz33 i =>
    kerrPlanarOps_jet_zero_dirs3_rSub3 b hb c hp₀ h22 h23 h33 hz22 hz23 hz33 i⟩

end TruthMines.SubextremalKerrHorizonGluing
