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

private lemma jetDataEqOn4_toStage2_stereoPullback {W : Set Vec4} {J_N J_S : DoubleNullJetData4}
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

end TruthMines.SubextremalKerrHorizonGluing
