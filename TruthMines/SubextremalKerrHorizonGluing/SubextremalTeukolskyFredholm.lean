module

public import TruthMines.SubextremalKerrHorizonGluing.SubextremalTeukolskyInvert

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

end TruthMines.SubextremalKerrHorizonGluing
