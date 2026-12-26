module

public import TruthMines.Results.SubextremalKerrHorizonGluing.SubextremalTeukolskyInvert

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

end TruthMines.SubextremalKerrHorizonGluing
